// SPDX-License-Identifier: AGPL-3.0-only
//! Two independent stationary-law component calculations with a common gradient.

use super::{AssumptionDraft, ContextDraft, Draft, Fixture, Handle, Operator, Rational, Reference};
use super::{TestResult, build, default_budget, term};
use crate::budget::Budget;
use crate::calculus::Deriver;
use crate::proof_model::{ApplicationDraft, Certificate, DomainContract, Statement};
use crate::rule::Primitive;

/// Original subjects and the two exact scalar coefficients.
struct Law {
    polynomial: bool,
    f: Fixture,
    sigma: Handle,
    omega: Handle,
    d: Handle,
    ratio: Handle,
    argument: Handle,
    density: Handle,
    zero: Handle,
}

impl Law {
    fn new(symbolic: bool, slots: &[&str]) -> TestResult<Self> {
        let (mut f, sigma, _) = build(slots, symbolic)?;
        let sigma = if slots.is_empty() {
            polynomial_subject(&mut f)?
        } else {
            sigma
        };
        let mut coefficient = |name: &str, literal: &str| {
            let op = if symbolic {
                Operator::Free(name.to_owned())
            } else {
                Operator::Rational(Rational::parse(literal, &mut default_budget()?)?)
            };
            term(&mut f.cas, &f.header, op, &[])
        };
        let omega = coefficient("w", "2")?;
        let d = coefficient("d", "3")?;
        let ratio = term(
            &mut f.cas,
            &f.header,
            Operator::Div,
            &[omega.clone(), d.clone()],
        )?;
        let argument = term(
            &mut f.cas,
            &f.header,
            Operator::Mul,
            &[ratio.clone(), sigma.clone()],
        )?;
        let density = term(
            &mut f.cas,
            &f.header,
            Operator::Exponential,
            std::slice::from_ref(&argument),
        )?;
        let zero = term(
            &mut f.cas,
            &f.header,
            Operator::Rational(Rational::zero()),
            &[],
        )?;
        Ok(Self {
            polynomial: slots.is_empty(),
            f,
            sigma,
            omega,
            d,
            ratio,
            argument,
            density,
            zero,
        })
    }

    fn component(&mut self, axis: &str) -> TestResult<(Handle, Handle)> {
        let v = if self.polynomial {
            polynomial_partial(&mut self.f, axis)?
        } else {
            term(
                &mut self.f.cas,
                &self.f.header,
                Operator::Derivative(axis.into()),
                std::slice::from_ref(&self.sigma),
            )?
        };
        let scaled = term(
            &mut self.f.cas,
            &self.f.header,
            Operator::Mul,
            &[self.ratio.clone(), v.clone()],
        )?;
        let scaled = if self.polynomial {
            let value = crate::polynomial::normalize_derivative(
                &mut self.f.cas,
                scaled.logical_id(),
                &mut default_budget()?,
            )?;
            self.f.cas.handle(value)
        } else {
            scaled
        };
        let result = term(
            &mut self.f.cas,
            &self.f.header,
            Operator::Mul,
            &[self.density.clone(), scaled],
        )?;
        Ok((v, result))
    }

    fn partial(&mut self, axis: &str, budget: &mut Budget) -> TestResult<Vec<ApplicationDraft>> {
        let mut generator = Deriver::default();
        let context = self.f.context.logical_id();
        let input = self.density.logical_id();
        let (_, root) = generator.derive(&mut self.f.cas, context, input, axis, budget)?;
        let proof = generator.plan.selected(root, budget)?;
        let drafts = proof.lower(&mut self.f.cas, &self.f.context, budget)?;
        let (_, expected) = self.component(axis)?;
        let result = self.f.cas.check_proof(&self.f.context, &drafts, budget)?;
        let Statement::DerivativeOn { derivative, .. } = &result.judgment().statement else {
            return Err("density partial".into());
        };
        assert_eq!(*derivative, expected);
        assert!(result.is_discharged());
        let inner = drafts
            .iter()
            .rposition(|draft| {
                matches!(&draft.conclusion, Statement::DerivativeOn { function, .. }
                    if *function == self.argument)
                    && draft.rule == Primitive::DerivativeTransport
            })
            .ok_or("inner derivative")?;
        Ok(drafts.into_iter().take(inner + 1).collect())
    }
}

/// A finite ordered field calculation. All equalities are untrusted drafts.
struct FieldSteps<'a> {
    f: &'a mut Fixture,
    steps: Vec<ApplicationDraft>,
}

impl FieldSteps<'_> {
    fn mul(&mut self, a: &Handle, b: &Handle) -> TestResult<Handle> {
        term(
            &mut self.f.cas,
            &self.f.header,
            Operator::Mul,
            &[a.clone(), b.clone()],
        )
    }

    fn equality(
        &mut self,
        rule: Primitive,
        left: &Handle,
        right: &Handle,
        premises: &[u32],
        path: &[u32],
    ) -> TestResult<u32> {
        let index = u32::try_from(self.steps.len())?;
        let certificate = if rule == Primitive::Congruence {
            Certificate::Congruence(path.to_vec())
        } else {
            Certificate::None
        };
        self.steps.push(ApplicationDraft {
            rule,
            context: self.f.context.clone(),
            conclusion: Statement::Equality {
                left: left.clone(),
                right: right.clone(),
                domain: self.f.domain.clone(),
                domain_contract: DomainContract::DefinedAndEqual,
            },
            premises: premises.to_vec(),
            substitutions: Vec::new(),
            certificate,
        });
        Ok(index)
    }
}

/// Move d through p and apply the checked coefficient identity under the partial.
fn field_steps(law: &mut Law, axis: &str) -> TestResult<Vec<ApplicationDraft>> {
    let (partial, dp) = law.component(axis)?;
    let mut field = FieldSteps {
        f: &mut law.f,
        steps: Vec::new(),
    };
    let density = &law.density;
    let coefficient = &law.ratio;
    let diffusion = &law.d;
    let drift = &law.omega;
    let dp_left = field.mul(diffusion, density)?;
    let pd = field.mul(density, diffusion)?;
    let da = field.mul(diffusion, coefficient)?;
    let av = field.mul(coefficient, &partial)?;
    let wp = field.mul(drift, density)?;
    let pw = field.mul(density, drift)?;
    let lhs = field.mul(&wp, &partial)?;
    let raw = field.mul(density, &av)?;
    let rhs = field.mul(diffusion, &raw)?;
    let middle = field.mul(&dp_left, &av)?;
    let ordered = field.mul(&pd, &av)?;
    let factor = field.mul(&pd, coefficient)?;
    let expanded = field.mul(&factor, &partial)?;
    let nested = field.mul(density, &da)?;
    let combined = field.mul(&nested, &partial)?;
    let scaled = field.mul(&pw, &partial)?;
    let commute = field.equality(Primitive::MulCommute, &dp_left, &pd, &[], &[])?;
    let group = field.equality(Primitive::MulAssociate, &middle, &rhs, &[], &[])?;
    let first = field.equality(Primitive::Symmetry, &rhs, &middle, &[group], &[])?;
    let swap = field.equality(Primitive::Congruence, &middle, &ordered, &[commute], &[0])?;
    let regroup = field.equality(Primitive::MulAssociate, &expanded, &ordered, &[], &[])?;
    let split = field.equality(Primitive::Symmetry, &ordered, &expanded, &[regroup], &[])?;
    let pair = field.equality(Primitive::MulAssociate, &factor, &nested, &[], &[])?;
    let join = field.equality(Primitive::Congruence, &expanded, &combined, &[pair], &[0])?;
    let ratio = field.equality(Primitive::RationalIdentity, &da, drift, &[], &[])?;
    let reduce = field.equality(Primitive::Congruence, &combined, &scaled, &[ratio], &[0, 1])?;
    let order = field.equality(Primitive::MulCommute, &pw, &wp, &[], &[])?;
    let finish = field.equality(Primitive::Congruence, &scaled, &lhs, &[order], &[0])?;
    let mut previous = first;
    for (next, right) in [
        (swap, ordered),
        (split, expanded),
        (join, combined),
        (reduce, scaled),
        (finish, lhs.clone()),
    ] {
        previous = field.equality(
            Primitive::Transitivity,
            &rhs,
            &right,
            &[previous, next],
            &[],
        )?;
    }
    let rhs = if dp == raw {
        rhs
    } else {
        let target = field.mul(diffusion, &dp)?;
        let value = field
            .f
            .cas
            .state
            .expression(dp.logical_id(), &mut default_budget()?)?;
        let reduced = value.operands.get(1).ok_or("chain factor")?;
        let normal = field.f.cas.handle(*reduced);
        let normalize = field.equality(Primitive::RationalIdentity, &av, &normal, &[], &[])?;
        let lift = field.equality(Primitive::Congruence, &rhs, &target, &[normalize], &[1, 1])?;
        let back = field.equality(Primitive::Symmetry, &target, &rhs, &[lift], &[])?;
        previous = field.equality(
            Primitive::Transitivity,
            &target,
            &lhs,
            &[back, previous],
            &[],
        )?;
        target
    };
    cancel(field, lhs, rhs, previous, &law.zero)
}

/// Cancel the two equal contributions under the original subtraction.
fn cancel(
    mut field: FieldSteps<'_>,
    lhs: Handle,
    rhs: Handle,
    previous: u32,
    zero_term: &Handle,
) -> TestResult<Vec<ApplicationDraft>> {
    let negate = |f: &mut Fixture, value| term(&mut f.cas, &f.header, Operator::Neg, &[value]);
    let negative = negate(field.f, rhs)?;
    let opposite = negate(field.f, lhs.clone())?;
    let start = term(
        &mut field.f.cas,
        &field.f.header,
        Operator::Add,
        &[lhs.clone(), negative],
    )?;
    let end = term(
        &mut field.f.cas,
        &field.f.header,
        Operator::Add,
        &[lhs, opposite],
    )?;
    let rewrite = field.equality(Primitive::Congruence, &start, &end, &[previous], &[1, 0])?;
    let zero = field.equality(Primitive::AddInverse, &end, zero_term, &[], &[])?;
    field.equality(
        Primitive::Transitivity,
        &start,
        zero_term,
        &[rewrite, zero],
        &[],
    )?;
    Ok(field.steps)
}

/// The child keeps its canonical singleton intersection as its judgment domain.
fn local_density(
    f: &mut Fixture,
    predicate: Handle,
    budget: &mut Budget,
) -> TestResult<(Handle, Handle)> {
    let local = Draft::Context(ContextDraft::Local {
        parent: Reference::Existing(f.context.clone()),
        region: Reference::Existing(f.domain.clone()),
        hypotheses: vec![AssumptionDraft {
            key: "density".into(),
            condition: Reference::Existing(predicate),
        }],
    });
    let frame = f
        .cas
        .admit(&[local], budget)?
        .pop()
        .ok_or("density frame")?;
    let region = f.cas.admissible_region(&frame, budget)?;
    Ok((frame, region))
}

/// Introduce the density guard locally, then discharge it with exponential
/// totality projected from the already checked inner derivative.
fn close(
    law: &mut Law,
    mut steps: Vec<ApplicationDraft>,
    mut balance: Vec<ApplicationDraft>,
    budget: &mut Budget,
) -> TestResult<crate::proof_model::VerifiedWitness> {
    let f = &mut law.f;
    let subject = steps.len().checked_sub(1).ok_or("inner chain")?;
    let predicate = crate::trig::defined::predicate(&mut f.cas, &law.density, budget)?;
    let (frame, region) = local_density(f, predicate.clone(), budget)?;
    let guard = u32::try_from(steps.len())?;
    let defined = ApplicationDraft {
        rule: Primitive::ExpDefined,
        context: f.context.clone(),
        conclusion: Statement::PredicateFact {
            region: region.clone(),
            predicate,
        },
        premises: vec![u32::try_from(subject)?],
        substitutions: Vec::new(),
        certificate: Certificate::None,
    };
    let membership = ApplicationDraft {
        rule: Primitive::RegionConstruct,
        conclusion: Statement::Constructor {
            region: region.clone(),
            law: crate::proof_model::ConstructorLaw::Membership,
        },
        premises: Vec::new(),
        ..defined.clone()
    };
    super::controls::foreign_guards(f, &mut steps, &defined, budget)?;
    steps.push(defined);
    steps.push(membership);
    let offset = u32::try_from(steps.len())?;
    for draft in &mut balance {
        draft.context.clone_from(&frame);
        let Statement::Equality { domain, .. } = &mut draft.conclusion else {
            return Err("field judgment".into());
        };
        domain.clone_from(&region);
        for position in &mut draft.premises {
            *position = position.checked_add(offset).ok_or("index")?;
        }
    }
    steps.extend(balance);
    let last = steps.last().ok_or("balance")?;
    let conclusion = last.conclusion.clone();
    let index = u32::try_from(steps.len())?
        .checked_sub(1)
        .ok_or("balance")?;
    steps.push(ApplicationDraft {
        rule: Primitive::ContextClose,
        context: f.context.clone(),
        conclusion,
        premises: vec![index, guard + 1, guard],
        substitutions: Vec::new(),
        certificate: Certificate::Close { frame },
    });
    Ok(f.cas.check_proof(&f.context, &steps, budget)?)
}

/// ´test:crate:opaque-ordered-gradient´
#[test]
fn opaque_ordered_gradient() -> TestResult {
    use crate::model::{AtomicSort, Extent, Field, Sort};

    for (symbolic, keys) in [
        (false, &["x", "y"][..]),
        (true, &["x", "y"][..]),
        (false, &[][..]),
    ] {
        let mut law = Law::new(symbolic, keys)?;
        let mut budget = default_budget()?;
        let mut producer = Deriver::default();
        let context = law.f.context.logical_id();
        let inputs = [law.density.logical_id()];
        let order = ["x".to_owned(), "y".to_owned()];
        let root = producer.jacobian(&mut law.f.cas, context, &inputs, &order, &mut budget)?;
        let plan = producer.plan.selected(root, &mut budget)?;
        let witness = plan.verify_derivative(&mut law.f.cas, context, &mut budget)?;
        assert_eq!(
            witness.hypotheses().len(),
            keys.len() + usize::from(symbolic)
        );
        assert!(witness.is_discharged());
        let mut other = Law::new(symbolic, keys)?;
        let (_, first) = other.component("x")?;
        let (_, second) = other.component("y")?;
        let input = other.density.logical_id();
        let frame = other.f.context.logical_id();
        let mut row = |cells: &[crate::graph::LogicalId]| -> TestResult<Handle> {
            let columns = u32::try_from(cells.len())?;
            let sort = Sort::Value(AtomicSort::Matrix {
                field: Field::Real,
                rows: Extent::Literal(1),
                columns: Extent::Literal(columns),
            });
            let id = other.f.cas.generated(
                frame,
                Operator::Matrix { rows: 1, columns },
                sort,
                cells,
                &mut budget,
            )?;
            Ok(other.f.cas.handle(id))
        };
        let expected = crate::proof_model::Judgment {
            context: other.f.context.clone(),
            layer: crate::domain_model::Layer::Pointwise,
            space: None,
            statement: Statement::Jacobian {
                input: row(&[input])?,
                output: row(&[first.logical_id(), second.logical_id()])?,
                variables: order.to_vec(),
                domain: other.f.domain.clone(),
            },
            residuals: Vec::new(),
        };
        let fresh = other.f.cas.replay(&witness.bytes, &expected, &mut budget)?;
        assert_eq!(fresh.hypotheses().len(), keys.len() + usize::from(symbolic));
        if keys.is_empty() {
            assert!(fresh.is_unconditional());
        } else {
            super::absent_replay(&mut other.f, &witness.bytes, &expected, "y")?;
        }
    }
    Ok(())
}

/// ´test:crate:opaque-stationary-law´
#[test]
fn opaque_stationary_law() -> TestResult {
    for (symbolic, polynomial) in [(false, false), (true, false), (false, true)] {
        let mut ledger = default_budget()?;
        for key in ["x", "y"] {
            let slots = [key];
            let keys = if polynomial { &[][..] } else { &slots[..] };
            let mut law = Law::new(symbolic, keys)?;
            if polynomial {
                plain_partial(&mut law, key, &mut ledger)?;
            }
            let steps = law.partial(key, &mut ledger)?;
            let balance = field_steps(&mut law, key)?;
            let witness = close(&mut law, steps, balance, &mut ledger)?;
            assert_eq!(
                witness.hypotheses().len(),
                usize::from(!polynomial) + usize::from(symbolic)
            );
            assert_eq!(witness.judgment().residuals, Vec::new());
            let mut receiver = Law::new(symbolic, keys)?;
            let predicate = crate::trig::defined::predicate(
                &mut receiver.f.cas,
                &receiver.density,
                &mut ledger,
            )?;
            let (_, region) = local_density(&mut receiver.f, predicate, &mut ledger)?;
            receiver.f.domain = region;
            let target = field_steps(&mut receiver, key)?;
            let expected = crate::proof_model::Judgment {
                context: receiver.f.context.clone(),
                layer: crate::domain_model::Layer::Pointwise,
                space: None,
                statement: target.last().ok_or("balance")?.conclusion.clone(),
                residuals: Vec::new(),
            };
            let checked = receiver
                .f
                .cas
                .replay(&witness.bytes, &expected, &mut ledger)?;
            assert_eq!(checked.is_unconditional(), polynomial);
            assert_eq!(
                checked.hypotheses().len(),
                usize::from(!polynomial) + usize::from(symbolic)
            );
            if !polynomial {
                let root = witness.proof().logical_id();
                let mut altered = crate::proof_view::application(&law.f.cas, root, &mut ledger)?;
                let owner = law
                    .f
                    .cas
                    .state
                    .context(law.f.context.logical_id(), &mut ledger)?;
                let position = owner
                    .assumptions
                    .iter()
                    .position(|(name, _)| name == key)
                    .ok_or("axis")?;
                let slot = u32::try_from(position)?;
                altered
                    .conditions
                    .hypotheses
                    .retain(|used| used.slot != slot);
                let forged = law.f.cas.publish_scoped(altered, &mut ledger)?;
                let stripped = law.f.cas.seal_scoped(&forged, &mut ledger)?;
                let fault = receiver
                    .f
                    .cas
                    .replay(&stripped.bytes, &expected, &mut ledger)
                    .err()
                    .ok_or("stripped slot")?;
                assert!(matches!(fault.kind, crate::FaultKind::Invalid(_)));
                super::absent_replay(&mut receiver.f, &witness.bytes, &expected, key)?;
            }
        }
    }
    Ok(())
}

fn polynomial_subject(f: &mut Fixture) -> TestResult<Handle> {
    let x = term(&mut f.cas, &f.header, Operator::Free("x".into()), &[])?;
    let y = term(&mut f.cas, &f.header, Operator::Free("y".into()), &[])?;
    let square = term(&mut f.cas, &f.header, Operator::Mul, &[x.clone(), x])?;
    term(&mut f.cas, &f.header, Operator::Add, &[square, y])
}

fn polynomial_partial(f: &mut Fixture, key: &str) -> TestResult<Handle> {
    let literal = if key == "x" { "2" } else { "1" };
    let number = term(
        &mut f.cas,
        &f.header,
        Operator::Rational(Rational::parse(literal, &mut default_budget()?)?),
        &[],
    )?;
    if key == "y" {
        return Ok(number);
    }
    let x = term(&mut f.cas, &f.header, Operator::Free("x".into()), &[])?;
    term(&mut f.cas, &f.header, Operator::Mul, &[number, x])
}

fn plain_partial(law: &mut Law, key: &str, budget: &mut Budget) -> TestResult {
    let expected = polynomial_partial(&mut law.f, key)?;
    let mut producer = Deriver::default();
    let frame = law.f.context.logical_id();
    let (value, root) =
        producer.derive(&mut law.f.cas, frame, law.sigma.logical_id(), key, budget)?;
    assert_eq!(law.f.cas.handle(value), expected);
    let plan = producer.plan.selected(root, budget)?;
    assert!(
        plan.verify_derivative(&mut law.f.cas, frame, budget)?
            .is_unconditional()
    );
    Ok(())
}
