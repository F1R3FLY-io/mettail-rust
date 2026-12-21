# Review of L-5-checker-collections at 0a28c8f1 (Session D)

Read: `Sorter::scalar` and the `Compare` arm of `Sorter::condition` in
`oslf-image/src/sorting.rs`; the `Compare` arm of `Run::check`, `Verdict::not`
and `both` in `oslf-image/src/check.rs`; `oslf-image/src/collection.rs`;
`condition.rs`, `compile.rs` as far as the comparison touches them.

Run: `cargo test -p mettail-oslf-image` at `0a28c8f1`: check 9,
collections 8, comparisons 7, conditions 9, logic_image 13, written 5, all
pass. Nothing else was run.

## Must change

1. **The error arm, now ruled (TD-51, 14:48).** `Comparison::Error` gives
   `Undecided(ComparisonError)`. The ruling is that the guard does not
   hold, with a cause a trace can tell from false. Do not map it to plain
   `DoesNotHold` inside `Run::check`: `Verdict::not` turns `DoesNotHold`
   into `Holds`, so `not (x < y)` with an erroring comparison would hold
   and the COMM would fire. The ruling is about the guard. Two ways that
   are safe under negation:
   - keep the errored comparison a verdict negation does not flip (what
     the interim arm does), and let the guard read it as "does not hold,
     cause ComparisonError"; or
   - add a verdict for it with `not` leaving it alone.
   Either way `an_error_of_the_engine_is_a_distinct_answer_interim` gets a
   second case: the negation of an errored comparison does not hold.

2. **A capture that is not a scalar.** `Sorter::scalar` accepts any
   variable the receive binds. TD-48 says a variable bound to a scalar.
   The capture's sort is in `self.captures`; a capture at a collection or
   map sort can be refused here by its sort alone, and is not. A capture
   at a theory's own sort cannot be told from an alias of a ground sort
   in the image, so that half is the node's (S). Until one side refuses
   it, `Run::check` passes a constructor application to
   `CostSchedule::comparison` and `Engine::compare`, whose contracts say
   two closed scalars. Say in the trait what an engine answers then
   (`Error`), and pin it with a test.

## Needs a ruling or a named owner

3. **Short circuit against TD-51.** `both` stops at a side that does not
   hold, so in `not (A and (x < y))` with A false the comparison is never
   asked and the condition holds. Rholang evaluates both sides; there the
   comparison would error. Whether "a guard whose comparison errors does
   not hold" covers a comparison the checker never reached is not ruled.
   B's log raises the same point from the cost side. It also decides
   whether the charge matches rholang's for the same formula.

4. **Two spellings of one scalar reach the engine.** A side written in
   the condition is a `Term::Literal`; a captured value is a
   `(^scalar/Kind "..")` leaf. The engine and the schedule get one of
   each for `x == 7`. The kind of the bare literal is "as rholang reads
   it" (Int for `7`), which nothing in the checker states. R and S need
   to agree where the literal becomes a leaf, or the engine must accept
   both.

5. **The element sort and its constructors in the image.** At a position
   of sort `F1r3langTerm`, `collection::children` refuses a collection
   node ("is a list and is used at sort F1r3langTerm"). A nested
   collection is therefore only reachable through the element sort's own
   constructor (`F1r3langList` and the rest, G-6-predeclare-2). Those are
   added when the grammar core is built and are not in the stored theory.
   I did not check what `generate.rs` builds the signature from; if it is
   the stored value, the image has no `F1r3langTerm` and no such
   constructor. To be checked when G-6 is on trunk.

## Sound as read

- A variable bound only in a pattern, a `^process` leaf, a constructor
  application and a collection are refused as a side.
- The comparison is charged on the resolved values before the engine is
  asked, and a budget that does not cover it stops without asking.
- A missing capture is `Undecided(Input)`.
- A comparison is tier M and is never compiled to a pattern.
- `collection::children`: the label must be the one the position's sort
  names; list, set and bag elements are sorted at the element sort; a map
  takes only `^kv` entries, key and value sorted separately; `^kv` alone
  and a path map spelled out are refused.

## Smaller

6. `collection::leaf` accepts `(^scalar/Anything "..")` at any named sort.
   A leaf of kind Int at sort String sorts. No verdict is wrong by it (the
   engine matches), but with the ground names fixed
   (`mettail_grammar_core::GroundSort::of_name`) a position whose sort is
   a ground scalar by name can require the leaf's kind to be that name.
7. Sets, bags and maps are compared in the order written, and a map's
   keys are not checked for duplicates. The log says the writer makes the
   order canonical; R should confirm that in writing.

## The consensus texts

Read, not yet recorded in `L-1.md`: that waits on S's check, as ordered.
One remark for S: the cause name `ComparisonError` is marked interim in
the log; it is final only once item 1 is settled.
