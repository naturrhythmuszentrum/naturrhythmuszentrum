// SPDX-License-Identifier: AGPL-3.0-only
//! Every additional sine/cosine use prepays its own header and retaining edge.

use super::{Binding, PreparedSincosUseRecord, RetainedSincos, admission::Plan};
use crate::{
    Heap,
    loan::{
        ExecutionAccount, LoanError, charge, rc_bytes,
        registry::{AllocationKind, CleanupReceipt, Debit, DebitOwner, Token},
    },
};
use std::rc::Rc;

/// Authenticate exact heap/account, immutable seal and both live debit witnesses.
pub(super) fn authenticate(heap: &Heap, law: &RetainedSincos) -> Result<(), LoanError> {
    let owner = law.owner()?;
    if owner.identity.scope != heap.scope {
        return Err(LoanError::ForeignOwner);
    }
    let frozen = law.frozen()?;
    if frozen.seal != law.record.binding.seal || frozen.seal != frozen.native.seal() {
        return Err(LoanError::WrongLoan);
    }
    let (graph, lowering) = match &frozen.native {
        super::NativeLaw::Binary32(native) => (native.retained_graph(), native.originals().0),
        super::NativeLaw::Binary64(native) => (native.retained_graph(), native.originals().0),
    };
    if !Rc::ptr_eq(graph, lowering.owner())
        || frozen.support.argument != *lowering.coordinate()
        || frozen.critical.rows().len() > super::CRITICAL_ROWS
    {
        return Err(LoanError::WrongLoan);
    }
    let record = &law.record;
    if Binding::of(law)? != record.binding {
        return Err(LoanError::WrongLoan);
    }
    let owner_debit = heap
        .loans
        .debits
        .get(owner.token.slot)
        .and_then(Option::as_ref)
        .ok_or(LoanError::WrongLoan)?;
    let use_debit = heap
        .loans
        .debits
        .get(record.token.slot)
        .and_then(Option::as_ref)
        .ok_or(LoanError::WrongLoan)?;
    let exact_owner = owner_debit.owner == DebitOwner::Sincos(owner.identity)
        && owner_debit.key == owner.token.key
        && owner.token.key == owner.identity.owner;
    let exact_use =
        use_debit.owner == DebitOwner::Sincos(owner.identity) && use_debit.key == record.token.key;
    let receipts = owner.token.receipt == owner.cleanup.identity
        && record.token.receipt == record.cleanup.identity;
    if !exact_owner || !exact_use || !receipts {
        return Err(LoanError::WrongLoan);
    }
    let AllocationKind::SincosOwner { witness, allowance } = &owner_debit.kind else {
        return Err(LoanError::WrongLoan);
    };
    if *allowance != owner.evidence {
        return Err(LoanError::WrongLoan);
    }
    let owner_edge = record.owner.as_ref().ok_or(LoanError::WrongLoan)?;
    if !witness.ptr_eq(&Rc::downgrade(owner_edge)) {
        return Err(LoanError::WrongLoan);
    }
    let AllocationKind::SincosUse(witness) = &use_debit.kind else {
        return Err(LoanError::WrongLoan);
    };
    if !witness.ptr_eq(&Rc::downgrade(record)) {
        return Err(LoanError::WrongLoan);
    }
    Ok(())
}

impl Heap {
    /// Acquire one independently funded use of the original immutable owner.
    /// # Errors
    /// Refuses foreign account, resource exhaustion or stale owner/use witnesses.
    pub fn retain_retained_sincos(
        &mut self,
        law: &RetainedSincos,
        account: &mut ExecutionAccount,
    ) -> Result<RetainedSincos, LoanError> {
        let owner = law.owner()?;
        account.authenticate(owner.identity.account)?;
        account
            .ledger
            .with_work_phase(crate::loan::FAMILY, "retain sine cosine law", |budget| {
                acquire(self, law, account.identity, budget)
            })
    }

    /// Consume exactly one use, returning it unchanged on authentication refusal.
    /// # Errors
    /// A rejected release keeps the funded use and its spent authentication prefix.
    pub fn release_retained_sincos(
        &mut self,
        law: RetainedSincos,
        account: &mut ExecutionAccount,
    ) -> Result<(), (LoanError, RetainedSincos)> {
        let result = law.owner().and_then(|owner| {
            account.authenticate(owner.identity.account)?;
            authenticate(self, &law)
        });
        if let Err(error) = result {
            let charged = account.ledger.with_work_phase(
                crate::loan::FAMILY,
                "rejected sine cosine release",
                |budget| charge(budget, 1),
            );
            return Err((charged.err().unwrap_or(error), law));
        }
        let result = account.ledger.with_work_phase(
            crate::loan::FAMILY,
            "prepaid sine cosine release",
            |_| {
                drop(law);
                Ok::<(), std::convert::Infallible>(())
            },
        );
        match result {
            Ok(()) => Ok(()),
            Err(never) => match never {},
        }
    }
}

/// Further-use admission adds only a use header and possible table growth.
fn acquire(
    heap: &mut Heap,
    law: &RetainedSincos,
    account: u64,
    budget: &mut nrz_bindings::Budget,
) -> Result<RetainedSincos, LoanError> {
    let owner = law.owner()?;
    if owner.identity.account != account {
        return Err(LoanError::ForeignAccount);
    }
    charge(budget, 4)?;
    authenticate(heap, law)?;
    let key = super::identity()?;
    let receipt = super::identity()?;
    let plan = Plan::new(heap, account, None, receipt, budget)?;
    let (mut guard, slots, revision) = plan.allocate(heap, account)?;
    #[cfg(test)]
    crate::loan::fault::before()?;
    let mut record = Rc::new(PreparedSincosUseRecord {
        owner: None,
        binding: Binding {
            identity: owner.identity,
            use_identity: key,
            seal: law.frozen()?.seal,
        },
        token: Token {
            slot: slots[0],
            key,
            receipt,
        },
        cleanup: CleanupReceipt::empty(receipt),
    });
    guard.acquired(false)?;
    let cleanup = guard.finish()?;
    let shell = Rc::get_mut(&mut record).ok_or(LoanError::WrongLoan)?;
    shell.cleanup = cleanup;
    shell.owner = Some(Rc::clone(
        law.record.owner.as_ref().ok_or(LoanError::WrongLoan)?,
    ));
    install_use(heap, &record, owner.identity);
    heap.loans.revision = revision;
    Ok(RetainedSincos { record })
}

/// A use debit owns only its non-upgradeable expiration witness.
pub(super) fn install_use(
    heap: &mut Heap,
    record: &Rc<PreparedSincosUseRecord>,
    identity: super::super::retained_expm1::LawIdentity,
) {
    heap.loans.install(
        record.token.slot,
        Debit {
            kind: AllocationKind::SincosUse(Rc::downgrade(record)),
            owner: DebitOwner::Sincos(identity),
            key: record.token.key,
            elements: 0,
            bytes: rc_bytes::<PreparedSincosUseRecord>(),
        },
    );
}
