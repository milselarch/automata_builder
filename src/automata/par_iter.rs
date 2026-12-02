//! Sequential / parallel iteration shim.
//!
//! The compiler pipeline parallelises a handful of pure `map`/`reduce`s over
//! `Vec`s with [`rayon`]. The results of the parallel and sequential versions
//! are identical (`map` is pure, `reduce`/`fold` are associative here and
//! `collect` preserves order), but Aeneas cannot translate rayon's parallel
//! iterators (mutually recursive trait definitions, opaque iterator adapters),
//! so every function that calls `par_iter` directly used to be emitted as an
//! *axiom* in the Lean formalization.
//!
//! Routing the call sites through this module keeps the source code free of
//! rayon when the `parallel` feature is disabled:
//!
//! ```shell
//! cargo build --lib                      # default: rayon-backed
//! cargo build --lib --no-default-features # sequential, Aeneas-translatable
//! ```
//!
//! `scripts/generate_lean.sh` builds the translated variant with
//! `--no-default-features`, so the formalization contains the *sequential*
//! implementation of these functions instead of an axiom. Everything proved
//! about the sequential code then applies to the parallel build as well, by
//! the semantic equivalence of `par_iter().map(f)` and `iter().map(f)` for the
//! pure closures used here.

/// `items.iter().map(f).collect()`, in parallel when the `parallel` feature is
/// enabled.
#[cfg(feature = "parallel")]
pub(crate) fn map_collect<T, U>(
    items: &[T],
    f: impl Fn(&T) -> U + Sync + Send,
) -> Vec<U>
where
    T: Sync,
    U: Send,
{
    use rayon::prelude::*;
    items.par_iter().map(f).collect()
}

/// `items.iter().map(f).collect()`.
#[cfg(not(feature = "parallel"))]
pub(crate) fn map_collect<T, U>(
    items: &[T],
    f: impl Fn(&T) -> U + Sync + Send,
) -> Vec<U>
where
    T: Sync,
    U: Send,
{
    items.iter().map(f).collect()
}

/// `items.iter().map(f).fold(identity(), combine)`, in parallel when the
/// `parallel` feature is enabled.
#[cfg(feature = "parallel")]
pub(crate) fn map_reduce<T, U>(
    items: &[T],
    f: impl Fn(&T) -> U + Sync + Send,
    identity: impl Fn() -> U + Sync + Send,
    combine: impl Fn(U, U) -> U + Sync + Send,
) -> U
where
    T: Sync,
    U: Send,
{
    use rayon::prelude::*;
    items.par_iter().map(f).reduce(identity, combine)
}

/// `items.iter().map(f).fold(identity(), combine)`.
#[cfg(not(feature = "parallel"))]
pub(crate) fn map_reduce<T, U>(
    items: &[T],
    f: impl Fn(&T) -> U + Sync + Send,
    identity: impl Fn() -> U + Sync + Send,
    combine: impl Fn(U, U) -> U + Sync + Send,
) -> U
where
    T: Sync,
    U: Send,
{
    items.iter().map(f).fold(identity(), combine)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn map_collect_preserves_order() {
        let items = vec![1u32, 2, 3, 4, 5];
        let doubled = map_collect(&items, |item| item * 2);
        assert_eq!(doubled, vec![2, 4, 6, 8, 10]);
    }

    #[test]
    fn map_reduce_combines_all_items() {
        let items = vec![1u32, 2, 3, 4, 5];
        let sum = map_reduce(&items, |item| item * 10, || 0, |a, b| a + b);
        assert_eq!(sum, 150);
    }

    #[test]
    fn map_reduce_of_empty_slice_is_the_identity() {
        let items: Vec<u32> = vec![];
        let sum = map_reduce(&items, |item| item * 10, || 7, |a, b| a + b);
        assert_eq!(sum, 7);
    }
}
