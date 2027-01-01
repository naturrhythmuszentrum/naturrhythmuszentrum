// SPDX-License-Identifier: AGPL-3.0-only
//! One CAS store supplies original parsing, syntax ownership and equality proofs.

use std::cell::{Ref, RefCell, RefMut};

use nrz_cas::domain::{AmbientDomain, ContextDraft, HeaderDraft, RegionDraft, RegionExpr};
use nrz_cas::limits::{Budget, Limits, LimitsOverride};
use nrz_cas::request::Outcome;
use nrz_cas::source::{OriginalForm, ParseError, ParseFailure, parse_original};
use nrz_cas::syntax::{AtomicSort, Declaration, Draft, Environment, Field, Sort};
use nrz_cas::{Cas, Fault, Handle, InvalidCode, Location as CasLocation, Reference};

use crate::exact::budget;
use crate::{CheckedExpression, Context, Diagnostic, Expectation, Failure, Location, Registry};

impl Context {
    /// Create real scalar mathematical declarations without constructing a CAS header.
    ///
    /// Each key has the same display name and the real scalar value sort. Standard
    /// scalar functions are supplied by `Context::new`; physical declarations must
    /// still be added with `Context::declare` before checking or freezing.
    ///
    /// # Errors
    /// Refuses invalid or duplicate mathematical keys, builtin name collisions,
    /// invalid limits and exhausted store admission through `Context::new`.
    pub fn with_real_symbols(
        registry: Registry,
        limits: Limits,
        keys: &[&str],
    ) -> Result<Self, Fault> {
        let environment = Environment {
            declarations: keys
                .iter()
                .map(|key| Declaration {
                    key: (*key).into(),
                    display_name: (*key).into(),
                    sort: Sort::Value(AtomicSort::Scalar(Field::Real)),
                })
                .collect(),
            ..Environment::default()
        };
        Self::new(registry, limits, environment)
    }

    /// Create physical rules over explicit mathematical declaration keys.
    ///
    /// Forward references belong in `environment` before their physical declarations.
    /// Standard scalar function signatures are added to the mathematical header.
    /// Parsing uses the store defaults; `limits` govern each physical check.
    ///
    /// # Errors
    /// Refuses invalid mathematical declarations or exhausted store admission.
    pub fn new(
        registry: Registry,
        limits: Limits,
        environment: Environment,
    ) -> Result<Self, Fault> {
        Self::with_cas_limits(registry, limits, environment, Limits::default())
    }

    /// Create a context with explicit permanent CAS ceilings and separate physical limits.
    ///
    /// `cas_limits` bounds the store and every symbolic request. Request overrides
    /// must also explicitly select any work allowance above the CAS defaults;
    /// they can never exceed this store ceiling. Sensitivity construction resolves
    /// the same explicit policy into its separate ledger. Parsing and physical checks keep
    /// their existing ledgers. This constructor does not change any global default.
    ///
    /// # Errors
    /// Refuses invalid limits, mathematical declarations or exhausted store admission.
    pub fn with_cas_limits(
        registry: Registry,
        limits: Limits,
        environment: Environment,
        cas_limits: Limits,
    ) -> Result<Self, Fault> {
        Self::with_cas_limits_cumulative(registry, limits, environment, cas_limits, &mut budget()?)
    }

    /// Admit the builtins and original semantic context on the enclosing ledger.
    pub(crate) fn with_cas_limits_cumulative(
        registry: Registry,
        limits: Limits,
        mut environment: Environment,
        cas_limits: Limits,
        ledger: &mut Budget,
    ) -> Result<Self, Fault> {
        limits.validate()?;
        for (key, arity) in [
            ("sin", 1),
            ("cos", 1),
            ("tan", 1),
            ("asin", 1),
            ("acos", 1),
            ("atan", 1),
            ("exp", 1),
            ("log", 1),
            ("sqrt", 1),
            ("count_ratio", 2),
        ] {
            environment.declarations.push(Declaration {
                key: key.into(),
                display_name: key.into(),
                sort: Sort::Function {
                    inputs: vec![AtomicSort::Scalar(Field::Real); arity],
                    output: AtomicSort::Scalar(Field::Real),
                },
            });
        }
        let mut cas = Cas::new(cas_limits.clone())?;
        let semantic = semantic_context(&mut cas, environment, ledger)?;
        Ok(Self {
            cas: RefCell::new(cas),
            semantic,
            registry,
            limits,
            cas_limits,
            revision: 0,
            declarations: std::collections::BTreeMap::new(),
            functions: std::collections::BTreeMap::new(),
        })
    }

    /// Construct the closed quantity proof owner on its original caller ledger.
    pub(crate) fn quantity_context(
        registry: Registry,
        keys: &[&str],
        ledger: &mut Budget,
    ) -> Result<Self, Fault> {
        Self::quantity_environment(registry, keys, false, ledger)
    }

    /// Root proofs add only their one named scalar function to the exact environment.
    pub(crate) fn quantity_root_context(
        registry: Registry,
        ledger: &mut Budget,
    ) -> Result<Self, Fault> {
        Self::quantity_environment(registry, &["x", "t"], true, ledger)
    }

    /// Admit the minimal fixed declarations without unrelated standard functions.
    fn quantity_environment(
        registry: Registry,
        keys: &[&str],
        root: bool,
        ledger: &mut Budget,
    ) -> Result<Self, Fault> {
        let mut environment = Environment::default();
        if root {
            environment.declarations.push(Declaration {
                key: "sqrt".into(),
                display_name: "sqrt".into(),
                sort: Sort::Function {
                    inputs: vec![AtomicSort::Scalar(Field::Real)],
                    output: AtomicSort::Scalar(Field::Real),
                },
            });
        }
        for key in keys {
            environment.declarations.push(Declaration {
                key: (*key).into(),
                display_name: (*key).into(),
                sort: Sort::Value(AtomicSort::Scalar(Field::Real)),
            });
        }
        let limits = ledger.limits().clone();
        let mut cas = Cas::new(limits.clone())?;
        let semantic = semantic_context(&mut cas, environment, ledger)?;
        Ok(Self {
            cas: RefCell::new(cas),
            semantic,
            registry,
            limits: limits.clone(),
            cas_limits: limits,
            revision: 0,
            declarations: std::collections::BTreeMap::new(),
            functions: std::collections::BTreeMap::new(),
        })
    }

    /// Parse a quantity proof original without creating a new independent allowance.
    pub(crate) fn parse_cumulative(
        &self,
        key: &str,
        text: &str,
        ledger: &mut Budget,
    ) -> Result<OriginalForm, Diagnostic> {
        let mut cas = self
            .engine()
            .map_err(|error| Diagnostic::declaration(error.into()))?;
        let header = cas
            .context_header(&self.semantic, ledger)
            .map_err(|error| Diagnostic::declaration(error.into()))?;
        parse_original(&mut cas, key, text, &header, ledger)
            .map_err(|error| parse_diagnostic(error, text))
    }

    /// Borrow the owning CAS for read-only witness and original-syntax inspection.
    ///
    /// # Errors
    /// Refuses a conflicting active borrow instead of panicking.
    pub fn cas(&self) -> Result<Ref<'_, Cas>, Fault> {
        self.cas.try_borrow().map_err(|_| borrow_fault())
    }

    /// Mutate the owning store only while no inspection borrow is live.
    pub(super) fn engine(&self) -> Result<RefMut<'_, Cas>, Fault> {
        self.cas.try_borrow_mut().map_err(|_| borrow_fault())
    }

    /// Parse text against this context's actual semantic header, without normalization.
    ///
    /// # Errors
    /// Retains parser byte spans for syntax, declaration and resource refusals.
    pub fn parse(&self, key: &str, text: &str) -> Result<OriginalForm, Diagnostic> {
        let setup = || {
            let cas = self.engine()?;
            let mut ledger = budget()?;
            let header = cas.context_header(&self.semantic, &mut ledger)?;
            Ok::<_, Fault>((cas, header, ledger))
        };
        let (mut cas, header, mut ledger) =
            setup().map_err(|error| Diagnostic::declaration(error.into()))?;
        parse_original(&mut cas, key, text, &header, &mut ledger)
            .map_err(|error| parse_diagnostic(error, text))
    }

    /// Request a proved equality of checked coherent coordinates and an explicit target.
    ///
    /// Conditional outcomes retain the CAS's nonzero and other domain residuals.
    /// Physical declarations supply no additional mathematical assumptions.
    ///
    /// # Errors
    /// Refuses foreign or stale checks, incomplete coverage or exhausted request construction.
    pub fn prove_equal(
        &self,
        checked: &CheckedExpression,
        target: &OriginalForm,
        limits: LimitsOverride,
    ) -> Result<Outcome, Fault> {
        self.validate_checked(checked).map_err(|_| {
            Fault::invalid(
                InvalidCode::Context,
                CasLocation::new("bindings checking snapshot"),
            )
        })?;
        let mut cas = self.engine()?;
        let request = checked.equality_request(&mut cas, &self.semantic, target, limits)?;
        Ok(cas.run(&request))
    }
}

/// Admit a single root context, its ambient region and its semantic header atomically.
fn semantic_context(
    cas: &mut Cas,
    environment: Environment,
    ledger: &mut Budget,
) -> Result<Handle, Fault> {
    let handles = cas.admit(
        &[
            Draft::Header(HeaderDraft::Core(environment)),
            Draft::Region(RegionDraft {
                header: Reference::Local(0),
                scope: Vec::new(),
                ambient: AmbientDomain::Assignments,
                expression: RegionExpr::Ambient,
            }),
            Draft::Context(ContextDraft::Root {
                header: Reference::Local(0),
                admissible: Reference::Local(1),
                assumptions: Vec::new(),
            }),
        ],
        ledger,
    )?;
    handles
        .get(2)
        .cloned()
        .ok_or_else(|| Fault::invalid(InvalidCode::Reference, CasLocation::new("bindings context")))
}

/// Store borrowing failures remain ordinary errors at the public boundary.
const fn borrow_fault() -> Fault {
    Fault::invalid(
        InvalidCode::Context,
        CasLocation::new("bindings store borrow"),
    )
}

/// Own borrowed parser diagnostics while keeping their original byte intervals.
fn parse_diagnostic(error: ParseError<'_>, text: &str) -> Diagnostic {
    let failure = match error.failure {
        ParseFailure::Fault(fault) => fault.into(),
        ParseFailure::Syntax(code) => Failure::Syntax(code),
        ParseFailure::Arity {
            expected, actual, ..
        } => Failure::Arity {
            expected,
            derived: actual,
        },
        ParseFailure::NotCallable { name } => Failure::UnknownFunction(name.into()),
        ParseFailure::UnknownName { name } => {
            let tail = usize::try_from(error.span.end)
                .ok()
                .and_then(|end| text.get(end..));
            if tail.is_some_and(|tail| tail.trim_start().starts_with('(')) {
                Failure::UnknownFunction(name.into())
            } else {
                Failure::UnknownSymbol(name.into())
            }
        }
    };
    Diagnostic {
        location: Box::new(Location {
            path: Vec::new(),
            span: Some(error.span),
            definitions: Vec::new(),
        }),
        expected: Expectation::Rule("declared original expression syntax"),
        derived: Vec::new(),
        failure,
    }
}
