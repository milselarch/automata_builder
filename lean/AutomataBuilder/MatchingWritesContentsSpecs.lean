/-
**The combo step's write residue, restated over the trie's contents.**

`ComboStepTotalSpecs.MatchingWritesCovered` — the last hypothesis the two top-level theorems carry
about the matching load (sessions 98, 99) — quantifies over the *answer* of
`load_matching_products`:

    every product that load returns has a write table in `pwm`, and each of its bindings is
    already a binding of this product's own write table `pw` with the same value.

That is not a statement a caller can check: the answer is a six-function recursion over the trie
(`create_group_path`, `IndexSet::iter`, the `end_products` loop, `split_first`, the `next_groups`
loop, `satisfiable_with`).  `LoadProductsContentsSpecs` writes down which products that recursion
answers with — `LoadsTo pre (queryPath product)`, the trie's stored products at a position the
product's group path reaches — so the residue can be stated over the trie's *stored* products
instead:

| statement | quantifies over |
|---|---|
| `MatchingWritesCovered` | `mp ∈ mps.elems` for the `mps` the load answers with |
| `ReachableWritesCovered` (this module) | `LoadsTo pre (queryPath val) mp`, i.e. the trie's own `end_products`/`next_groups` structure |

`matchingWritesCovered_of_reachable` is the reduction: the load's answer is contained in the
trie's contents (`LoadProductsContentsSpecs.loadsTo_of_matching_products`), so a statement about
the contents implies the residue.  What the *converse* needs — and what a swap of the two
hypotheses in the top-level theorems would therefore still have to pay for — is that the answer
contains every reached product *and* that `pwm`'s key comparison agrees with
`MultiTapeProduct`'s `Eq` (a product reached only through an `Eq`-equal representative is not
literally in the answer; `LoadProductsContentsSpecs.MemEq` is the up-to-`Eq` form of membership).
Neither is a hypothesis here; nothing below is stronger than what it replaces.
-/
import AutomataBuilder.ComboStepTotalSpecs
import AutomataBuilder.LoadProductsContentsSpecs
import AutomataBuilder.InsertProductContentsSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder

namespace AutomataBuilder.MatchingWritesContentsSpecs

abbrev MTP := automata.terms_multitape.MultiTapeProduct
abbrev MTPT := automata.multi_tape_product_trie.MultiTapeProductTrie
abbrev PWM := automata.product_writes_map.ProductWritesMap
abbrev WriteMap := alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global
abbrev TermSlice := Slice automata.terms.Term
abbrev RemapC := automata.multi_tape_builder.MultiTapeStatePathRemap

/-- **The residue, over the trie's stored products.**  Every product stored in the trie at a
position the query's group path reaches writes only bindings this product already has.  The
matching position is what keeps this from being a claim about *unrelated* preexisting products:
a product is reached exactly when the groups along its path are `satisfiable_with` the query's. -/
def ReachableWritesCovered
    (pre : MTPT) (pwm : PWM) (self : RemapC) (pw : WriteMap) (ts : TermSlice) : Prop :=
  ∀ (ps : List MTP) (val : MTP),
    AutomataBuilder.RemapTermsSpecs.remapTermsRes self ts.val = .Ok ps →
    val._terms.val = AutomataBuilder.RemapTermsSpecs.mergeTerms ps →
    val._optimized = AutomataBuilder.RemapTermsSpecs.mergeOpt ps →
    val._annotation = "" →
    ∀ mp, AutomataBuilder.LoadProductsContentsSpecs.LoadsTo pre (AutomataBuilder.LoadProductsContentsSpecs.queryPath val) mp →
      ∃ w, automata.product_writes_map.ProductWritesMap.get pwm mp = Result.ok (some w) ∧
        ∀ k v, (k, v) ∈ w.entries →
          AutomataBuilder.MapSpecs.lookupBy AutomataBuilder.MapSpecs.eqU16 k pw.entries
            = some v

/-- **`MatchingWritesCovered` follows from the trie's contents**: the load answers only products
that are stored at a reached position, so a claim about the stored ones is a claim about its
answer. -/
theorem matchingWritesCovered_of_reachable
    (pre : MTPT) (pwm : PWM) (self : RemapC) (pw : WriteMap) (ts : TermSlice)
    (h : ReachableWritesCovered pre pwm self pw ts) :
    AutomataBuilder.ComboStepTotalSpecs.MatchingWritesCovered pre pwm self pw ts := by
  intro ps val hps hterms hopt hann mps hmps mp hmp
  exact h ps val hps hterms hopt hann mp
    (AutomataBuilder.LoadProductsContentsSpecs.loadsTo_of_matching_products pre val mps hmps mp hmp)

/-- The residue `WritesOk`, reached from the trie's contents in one step (the two existing
reductions composed, so that the new restatement meets the old one where it is consumed). -/
theorem writesOk_of_reachable
    (pre : MTPT) (pwm : PWM) (self : RemapC) (pw : WriteMap) (ts : TermSlice)
    (htrie : AutomataBuilder.CompileTapesRefinement.LoadProductsTotal pre)
    (h : ReachableWritesCovered pre pwm self pw ts) :
    AutomataBuilder.CompileTapesRefinement.WritesOk pre pwm self pw ts :=
  AutomataBuilder.ComboStepTotalSpecs.writesOk_of_matchingWritesCovered pre pwm self pw ts htrie
    (matchingWritesCovered_of_reachable pre pwm self pw ts h)

/-! ## §2 The residue over the trie's contents, with the insert side supplied

`ReachableWritesCovered` above is `LoadsTo`-shaped: it quantifies over the products the *load*
reaches.  The residue can be stated one notch lower — over every product the trie *stores*
(`LoadProductsContentsSpecs.StoredIn`) — and that form is the one a caller can discharge from the
list of products it inserted:

* `matchingWritesCovered_of_stored`: `StoredWritesCovered → MatchingWritesCovered`, literal, no
  hypothesis (the load's answer is contained in the contents, session 99's
  `storedIn_of_mem_load`).  Note this needs no `Eq` transport: unlike `ReachableWritesCovered`,
  it does not ask about a product that is only reachable through an `Eq`-equal representative;
* `storedWritesCovered_of_inserts`: the caller's per-product facts plus
  `InsertProductContentsSpecs.InsertsFrom` (its loop inserts `L`) give it — because insertion adds
  nothing but its own product.

So the trie side of the residue is closed: what is left of it is the caller's own list. -/

/-- The caller's per-product fact: the writes map has a table for `p`, and every one of its
bindings is already a binding of this product's write table with the same value. -/
def WritesIn (pwm : PWM) (pw : WriteMap) (p : MTP) : Prop :=
  ∃ w, automata.product_writes_map.ProductWritesMap.get pwm p = Result.ok (some w) ∧
    ∀ k v, (k, v) ∈ w.entries →
      AutomataBuilder.MapSpecs.lookupBy AutomataBuilder.MapSpecs.eqU16 k pw.entries = some v

/-- **The residue, over the trie's stored products.**  Every product the trie stores has a write
table in `pwm`, and that table is contained in this product's own write table. -/
def StoredWritesCovered (pre : MTPT) (pwm : PWM) (pw : WriteMap) : Prop :=
  ∀ mp, AutomataBuilder.LoadProductsContentsSpecs.StoredIn pre mp → WritesIn pwm pw mp

/-- **`MatchingWritesCovered` follows from the trie's contents.**  Every product the load answers
with is stored (`storedIn_of_mem_load`), literally — no `MemEq`. -/
theorem matchingWritesCovered_of_stored
    (pre : MTPT) (pwm : PWM) (self : RemapC) (pw : WriteMap) (ts : TermSlice)
    (h : StoredWritesCovered pre pwm pw) :
    AutomataBuilder.ComboStepTotalSpecs.MatchingWritesCovered pre pwm self pw ts := by
  intro ps val hps hterms hopt hann mps hmps mp hmp
  exact h mp
    (AutomataBuilder.LoadProductsContentsSpecs.storedIn_of_mem_load pre val mps hmps mp hmp)

/-- **The residue `WritesOk`, from the trie's contents.** -/
theorem writesOk_of_stored
    (pre : MTPT) (pwm : PWM) (self : RemapC) (pw : WriteMap) (ts : TermSlice)
    (htrie : AutomataBuilder.CompileTapesRefinement.LoadProductsTotal pre)
    (h : StoredWritesCovered pre pwm pw) :
    AutomataBuilder.CompileTapesRefinement.WritesOk pre pwm self pw ts :=
  AutomataBuilder.ComboStepTotalSpecs.writesOk_of_matchingWritesCovered pre pwm self pw ts htrie
    (matchingWritesCovered_of_stored pre pwm self pw ts h)

/-- **The contents residue from the caller's product list**: if every stored product is one of
`L`, the per-product facts for `L` cover the trie. -/
theorem storedWritesCovered_of_list
    (pre : MTPT) (pwm : PWM) (pw : WriteMap) (L : List MTP)
    (hL : ∀ p, p ∈ L → WritesIn pwm pw p)
    (hcont : ∀ mp, AutomataBuilder.LoadProductsContentsSpecs.StoredIn pre mp → mp ∈ L) :
    StoredWritesCovered pre pwm pw :=
  fun mp hmp => hL mp (hcont mp hmp)

/-- **The contents residue from a chain of insertions**: `pre` is `t0` with `L` inserted
(`InsertProductContentsSpecs.InsertsFrom`), `t0` holds nothing, and the caller has the per-product
facts for `L`.  This is the form a caller's `propagate_to_prod_to_fsm_states` loop produces: each
iteration is one `insert_product`, and the per-product facts come from the writes map it keeps
beside the trie. -/
theorem storedWritesCovered_of_inserts
    (pre : MTPT) (pwm : PWM) (pw : WriteMap) (t0 : MTPT) (L : List MTP)
    (hins : AutomataBuilder.InsertProductContentsSpecs.InsertsFrom t0 L pre)
    (hempty : ∀ mp, ¬ AutomataBuilder.LoadProductsContentsSpecs.StoredIn t0 mp)
    (hL : ∀ p, p ∈ L → WritesIn pwm pw p) :
    StoredWritesCovered pre pwm pw :=
  storedWritesCovered_of_list pre pwm pw L hL fun mp hmp =>
    (AutomataBuilder.InsertProductContentsSpecs.mem_or_storedIn_of_insertsFrom hins hmp).resolve_right
      (hempty mp)

end AutomataBuilder.MatchingWritesContentsSpecs
