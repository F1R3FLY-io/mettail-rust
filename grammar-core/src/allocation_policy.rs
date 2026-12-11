//! How a checked worker obtains memory for its outputs.
//!
//! A checked worker reserves every output before it writes it. A runtime caller wants an
//! allocation failure back as a refusal value; a static caller (macro expansion, a
//! generated table) allocates as the standard collections do, which abort the process on
//! exhaustion, and so has no allocation failure to handle. The worker is generic over the
//! failure type, which is also the policy: `AllocationFailure` reserves fallibly, and
//! `Infallible` reserves through the aborting standard methods. A static instantiation's
//! allocation error is therefore uninhabited and is discharged with `match never {}`.

use std::collections::HashMap;
use std::convert::Infallible;
use std::hash::{BuildHasher, Hash};

/// A failed reservation, observed by the fallible policy.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AllocationFailure;

/// Reservation policy, implemented by the failure type it reports. Each method has the
/// semantics of the standard method it names.
pub trait AllocationPolicy: Sized {
    /// `Vec::try_reserve` or `Vec::reserve`.
    fn reserve<T>(values: &mut Vec<T>, additional: usize) -> Result<(), Self>;
    /// `Vec::try_reserve_exact` or `Vec::reserve_exact`.
    fn reserve_exact<T>(values: &mut Vec<T>, additional: usize) -> Result<(), Self>;
    /// `String::try_reserve_exact` or `String::reserve_exact`.
    fn reserve_text_exact(text: &mut String, additional: usize) -> Result<(), Self>;
    /// `HashMap::try_reserve` or `HashMap::reserve`.
    fn reserve_map<K: Eq + Hash, V, S: BuildHasher>(
        map: &mut HashMap<K, V, S>,
        additional: usize,
    ) -> Result<(), Self>;
}

impl AllocationPolicy for AllocationFailure {
    fn reserve<T>(values: &mut Vec<T>, additional: usize) -> Result<(), Self> {
        values
            .try_reserve(additional)
            .map_err(|_| AllocationFailure)
    }

    fn reserve_exact<T>(values: &mut Vec<T>, additional: usize) -> Result<(), Self> {
        values
            .try_reserve_exact(additional)
            .map_err(|_| AllocationFailure)
    }

    fn reserve_text_exact(text: &mut String, additional: usize) -> Result<(), Self> {
        text.try_reserve_exact(additional)
            .map_err(|_| AllocationFailure)
    }

    fn reserve_map<K: Eq + Hash, V, S: BuildHasher>(
        map: &mut HashMap<K, V, S>,
        additional: usize,
    ) -> Result<(), Self> {
        map.try_reserve(additional).map_err(|_| AllocationFailure)
    }
}

impl AllocationPolicy for Infallible {
    fn reserve<T>(values: &mut Vec<T>, additional: usize) -> Result<(), Self> {
        values.reserve(additional);
        Ok(())
    }

    fn reserve_exact<T>(values: &mut Vec<T>, additional: usize) -> Result<(), Self> {
        values.reserve_exact(additional);
        Ok(())
    }

    fn reserve_text_exact(text: &mut String, additional: usize) -> Result<(), Self> {
        text.reserve_exact(additional);
        Ok(())
    }

    fn reserve_map<K: Eq + Hash, V, S: BuildHasher>(
        map: &mut HashMap<K, V, S>,
        additional: usize,
    ) -> Result<(), Self> {
        map.reserve(additional);
        Ok(())
    }
}
