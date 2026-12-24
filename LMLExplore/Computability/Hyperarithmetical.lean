/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Computability.Reduce
public import TauCeti.Computability.Hierarchy.Basic
public import TauCeti.SetTheory.Descriptive.Tree
import TauCeti.Computability.Hierarchy.One
import TauCeti.Computability.RE
import TauCeti.Computability.SingleOracle.Primrec

/-!
# `Σ¹₁` and hyperarithmetical predicates

A predicate `p` on a `Primcodable` type is `Σ¹₁` if, for some family of trees `T a` of finite
sequences of natural numbers that depends computably on `a`, `p a` holds exactly when `T a` has an
infinite branch, a function `b : ℕ → ℕ` all of whose initial segments are in `T a`. It is
*hyperarithmetical*, or `Δ¹₁`, if both `p` and its negation are `Σ¹₁`.

Both classes are closed under computable preimages, conjunctions, disjunctions and quantification
over a `Primcodable` type, in particular over `ℕ`, and the hyperarithmetical predicates under
negation. A predicate computable from a hyperarithmetical oracle is hyperarithmetical, and so are
the predicates of the arithmetical hierarchy relative to a hyperarithmetical set. By a theorem of
Kleene, the set of the indices of the computable trees with an infinite branch is not
hyperarithmetical, although it is `Σ¹₁`, and complete for the `Σ¹₁` predicates.

## Main definitions

* `LMLExplore.IsSigmaOneOne p`: the predicate `p` is `Σ¹₁`.
* `LMLExplore.IsHyperarithmetical p`: `p` and its negation are `Σ¹₁`.
* `Nat.Partrec.Code.DecidesIllFoundedTree c`: the program `c` is an index of a computable tree with
  an infinite branch.

## Main statements

* `LMLExplore.isSigmaOneOne_iff_exists_branch`: `p` is `Σ¹₁` exactly when `p a` is the existence of
  a `b : ℕ → ℕ` all of whose initial segments satisfy a computable condition that depends on `a`.
* `LMLExplore.IsSigmaOneOne.and`, `LMLExplore.IsSigmaOneOne.or`, `LMLExplore.IsSigmaOneOne.exists`,
  `LMLExplore.IsSigmaOneOne.forall`, `LMLExplore.IsSigmaOneOne.exists_branch`, and the first four
  for `LMLExplore.IsHyperarithmetical`: closure properties.
* `LMLExplore.IsSigmaOneOne.isHyperarithmetical_graph`: the graph of a total function is
  hyperarithmetical if it is `Σ¹₁`.
* `ComputablePred.isHyperarithmetical`, `REPred.isHyperarithmetical`: computable and recursively
  enumerable predicates are hyperarithmetical.
* `LMLExplore.isSigmaOneOne_graph_of_recursiveIn`: the graph of a partial function recursive in a
  partial function with a `Σ¹₁` graph is `Σ¹₁`.
* `LMLExplore.isHyperarithmetical_of_computableIn`: a predicate computable from an oracle with a
  `Σ¹₁` graph, in particular from a hyperarithmetical one, is hyperarithmetical.
* `TauCeti.ArithmeticalHierarchy.IsSigma.isHyperarithmetical`,
  `TauCeti.ArithmeticalHierarchy.IsPi.isHyperarithmetical`: the predicates of the arithmetical
  hierarchy relative to a hyperarithmetical set are hyperarithmetical.
* `LMLExplore.isSigmaOneOne_iff_manyOneReducible_decidesIllFoundedTree`: the set of the indices of
  the computable trees with an infinite branch is `Σ¹₁`-complete.
* `LMLExplore.not_isHyperarithmetical_decidesIllFoundedTree`: Kleene's theorem, this set is not
  hyperarithmetical.
* `LMLExplore.exists_tree_not_isHyperarithmetical`: there is a computable sequence of trees for
  which the set of the `n` such that the `n`-th tree has an infinite branch is not
  hyperarithmetical.

## Implementation notes

The trees are Mathlib's `Descriptive.tree ℕ`, the sets of finite sequences closed under prefixes,
and "has an infinite branch" is the negation of Tau Ceti's `Descriptive.Tree.IsWellFounded`
(`Descriptive.Tree.not_isWellFounded_iff`). A computable condition on finite sequences that is not
closed under prefixes defines a `Σ¹₁` predicate too (`LMLExplore.isSigmaOneOne_iff_exists_branch`),
and the closure properties are proved in this form.

The hyperarithmetical sets are also those computable from an iterate of the jump along a computable
well-order, by another theorem of Kleene, which this file does not prove or use.

An oracle is a single partial function `ℕ →. ℕ`, as in Tau Ceti's `TauCeti.Oracle.Single`. A run of
an oracle program reads finitely many answers, so its result is the existence of a finite table of
correct answers and of a run against this table, which is a computable condition on the table.

This file is adapted from `EValuesResearch/ForLMLExplore/Computability/Hyperarithmetical.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, restated with the trees of Mathlib and Tau Ceti
and with other proofs of the results on oracles and of Kleene's theorem.

## References

* [Rog67] H. Rogers, *Theory of Recursive Functions and Effective Computability*, McGraw-Hill, 1967,
  Chapter 16.
-/

public section

open Encodable Descriptive

namespace LMLExplore

variable {α β σ : Type*} [Primcodable α] [Primcodable β] [Primcodable σ] {p q : α → Prop}

/-! ### Definitions -/

/-- A predicate `p` on a `Primcodable` type is `Σ¹₁` if there is a family of trees `T a` of finite
sequences of natural numbers, with `s ∈ T a` a computable predicate of `(a, s)`, such that `p a`
holds exactly when `T a` is not well-founded, that is, when `T a` has an infinite branch
(`isSigmaOneOne_iff_exists_branch`). -/
def IsSigmaOneOne (p : α → Prop) : Prop :=
  ∃ T : α → tree ℕ, ComputablePred (fun x : α × List ℕ ↦ x.2 ∈ T x.1) ∧
    ∀ a, p a ↔ ¬ Tree.IsWellFounded (T a)

/-- A predicate on a `Primcodable` type is *hyperarithmetical*, or `Δ¹₁`, if it and its negation are
`Σ¹₁`. -/
def IsHyperarithmetical (p : α → Prop) : Prop :=
  IsSigmaOneOne p ∧ IsSigmaOneOne fun a ↦ ¬ p a

/-- A predicate is `Σ¹₁` exactly when it is the ill-foundedness of a tree of finite sequences of
natural numbers that depends computably on the argument. -/
lemma isSigmaOneOne_iff : IsSigmaOneOne p ↔
    ∃ T : α → tree ℕ, ComputablePred (fun x : α × List ℕ ↦ x.2 ∈ T x.1) ∧
      ∀ a, p a ↔ ¬ Tree.IsWellFounded (T a) := Iff.rfl

/-- A predicate is hyperarithmetical exactly when it and its negation are `Σ¹₁`. -/
lemma isHyperarithmetical_iff :
    IsHyperarithmetical p ↔ IsSigmaOneOne p ∧ IsSigmaOneOne fun a ↦ ¬ p a := Iff.rfl

/-- **`Σ¹₁` predicates in terms of branches.** A predicate `p` is `Σ¹₁` exactly when, for some
computable predicate `R` of `a` and of a finite sequence of natural numbers, `p a` holds if and only
if some `b : ℕ → ℕ` has all its initial segments `s = [b 0, …, b (n - 1)]` satisfying `R (a, s)`.
The sequences satisfying `R (a, ·)` need not form a tree. -/
theorem isSigmaOneOne_iff_exists_branch : IsSigmaOneOne p ↔
    ∃ R : α × List ℕ → Prop, ComputablePred R ∧
      ∀ a, p a ↔ ∃ b : ℕ → ℕ, ∀ n, R (a, List.ofFn fun i : Fin n ↦ b i) := by
  refine ⟨fun ⟨T, hT, hp⟩ ↦ ⟨_, hT, fun a ↦ (hp a).trans Tree.not_isWellFounded_iff⟩, ?_⟩
  rintro ⟨R, hR, hp⟩
  -- the tree of the sequences all of whose prefixes satisfy `R`, and its membership predicate
  let T (a : α) : tree ℕ := ⟨{s | ∀ t, t <+: s → R (a, t)},
    fun s m hs t ht ↦ hs t (ht.trans (s.prefix_append [m]))⟩
  have hT (a : α) (s : List ℕ) : s ∈ T a ↔ ∀ t, t <+: s → R (a, t) := Iff.rfl
  refine ⟨T, ?_, fun a ↦ (hp a).trans (.trans ?_ Tree.not_isWellFounded_iff.symm)⟩
  · have h1 : ComputablePred fun x : (α × List ℕ) × ℕ ↦ ¬ R (x.1.1, x.1.2.take x.2) :=
      (ComputablePred.computable_of_manyOneReducible (.mk R
        ((Primrec.fst.comp Primrec.fst).pair
          (Primrec.list_take.comp Primrec.snd (Primrec.snd.comp Primrec.fst))).to_comp) hR).not
    refine (ComputablePred.computable_of_manyOneReducible (.mk _
      (Primrec.id.pair (Primrec.succ.comp (Primrec.list_length.comp Primrec.snd))).to_comp)
      (h1.exists_lt (p := fun x n ↦ ¬ R (x.1, x.2.take n)))).not.of_eq fun x ↦ ?_
    simp only [hT, not_exists, not_and, not_not, id, Nat.lt_succ_iff]
    refine ⟨fun h t ht ↦ ?_, fun h n _ ↦ h _ (x.2.take_prefix n)⟩
    rw [List.prefix_iff_eq_take.1 ht]
    exact h _ ht.length_le
  · refine exists_congr fun b ↦ ⟨fun h n t ht ↦ ?_, fun h n ↦ h n _ List.prefix_rfl⟩
    have : t = List.ofFn fun i : Fin t.length ↦ b i :=
      List.ext_getElem (by simp) fun i hi _ ↦ by simp [ht.getElem hi]
    rw [this]
    exact h t.length

/-! ### Closure properties of the `Σ¹₁` predicates -/

/-- Being `Σ¹₁` depends only on the extension of the predicate. -/
lemma IsSigmaOneOne.of_eq (hp : IsSigmaOneOne p) (hpq : ∀ a, p a ↔ q a) : IsSigmaOneOne q := by
  obtain rfl : p = q := funext fun a ↦ propext (hpq a)
  exact hp

/-- The preimage of a `Σ¹₁` predicate under a computable function is `Σ¹₁`. -/
lemma IsSigmaOneOne.preimage (hp : IsSigmaOneOne p) {f : β → α} (hf : Computable f) :
    IsSigmaOneOne fun b ↦ p (f b) := by
  obtain ⟨T, hT, hp⟩ := hp
  exact ⟨fun b ↦ T (f b), ComputablePred.computable_of_manyOneReducible
    (.mk (fun x : α × List ℕ ↦ x.2 ∈ T x.1) ((hf.comp .fst).pair .snd)) hT, fun b ↦ hp (f b)⟩

/-- A computable predicate is `Σ¹₁`. -/
lemma _root_.ComputablePred.isSigmaOneOne (hp : ComputablePred p) : IsSigmaOneOne p :=
  isSigmaOneOne_iff_exists_branch.2 ⟨fun x ↦ p x.1,
    ComputablePred.computable_of_manyOneReducible (.mk p .fst) hp, fun a ↦ by simp⟩

/-- If `p` is `Σ¹₁` and `f` is a computable function with optional values, then "`p (a, c)` holds
for the value `c` of `f a`, if there is one" is `Σ¹₁`. -/
private lemma IsSigmaOneOne.forall_mem_option {p : α × β → Prop} (hp : IsSigmaOneOne p)
    {f : α → Option β} (hf : Computable f) : IsSigmaOneOne fun a ↦ ∀ c ∈ f a, p (a, c) := by
  obtain ⟨R, hR, hp⟩ := isSigmaOneOne_iff_exists_branch.1 hp
  refine isSigmaOneOne_iff_exists_branch.2 ⟨fun x ↦ ∀ c ∈ f x.1, R ((x.1, c), x.2), ?_, fun a ↦ ?_⟩
  · refine (ComputablePred.exists_eq_some_and (f := fun x : α × List ℕ ↦ f x.1)
      (q := fun x c ↦ ¬ R ((x.1, c), x.2)) (hf.comp .fst) ?_).not.of_eq fun x ↦ by simp
    exact (ComputablePred.computable_of_manyOneReducible (.mk R (((Primrec.fst.comp
      Primrec.fst).pair Primrec.snd).pair (Primrec.snd.comp Primrec.fst)).to_comp) hR).not
  · cases h : f a with
    | none => simp [h]
    | some c => simpa [h] using hp (a, c)

/-- **Existential quantification over the functions `ℕ → ℕ`.** If `p` is a `Σ¹₁` predicate of `a`
and of a finite sequence, then "some `b : ℕ → ℕ` has all its initial segments `s` satisfying
`p (a, s)`" is a `Σ¹₁` predicate of `a`. -/
theorem IsSigmaOneOne.exists_branch {p : α × List ℕ → Prop} (hp : IsSigmaOneOne p) :
    IsSigmaOneOne fun a ↦ ∃ b : ℕ → ℕ, ∀ n, p (a, List.ofFn fun i : Fin n ↦ b i) := by
  obtain ⟨R, hR, hp⟩ := isSigmaOneOne_iff_exists_branch.1 hp
  -- One function `f` codes `b` and a branch `c n` for each `n`: `f m` is the pair of `b m` and
  -- `c n k`, for `m = Nat.pair n k`. Its first `Nat.pair n k` values determine the first `n`
  -- values of `b` and the first `k` values of `c n`.
  let u (n : ℕ) (s : List ℕ) : List ℕ := (s.take n).map fun m ↦ m.unpair.1
  let v (n k : ℕ) (s : List ℕ) : List ℕ :=
    (List.range k).map fun i ↦ (s.getD (Nat.pair n i) 0).unpair.2
  have hu (f : ℕ → ℕ) (n k : ℕ) : u n (List.ofFn fun i : Fin (Nat.pair n k) ↦ f i) =
      List.ofFn fun i : Fin n ↦ (f i).unpair.1 :=
    List.ext_getElem (by simp [u, Nat.left_le_pair]) (by simp [u])
  have hv (f : ℕ → ℕ) (n k : ℕ) : v n k (List.ofFn fun i : Fin (Nat.pair n k) ↦ f i) =
      List.ofFn fun i : Fin k ↦ (f (Nat.pair n i)).unpair.2 := by
    refine List.ext_getElem (by simp [v]) fun i hi _ ↦ ?_
    have : Nat.pair n i < Nat.pair n k := Nat.pair_lt_pair_right n (by simpa [v] using hi)
    simp [v, List.getD_eq_getElem?_getD, this]
  refine isSigmaOneOne_iff_exists_branch.2 ⟨fun x ↦ R ((x.1, u x.2.length.unpair.1 x.2),
    v x.2.length.unpair.1 x.2.length.unpair.2 x.2), ?_, fun a ↦ ?_⟩
  · have h1 : Primrec fun x : α × List ℕ ↦ x.2.length.unpair :=
      Primrec.unpair.comp (Primrec.list_length.comp Primrec.snd)
    refine ComputablePred.computable_of_manyOneReducible (.mk R (Primrec.to_comp
      ((Primrec.fst.pair (Primrec.list_map (Primrec.list_take.comp (Primrec.fst.comp h1)
        Primrec.snd) (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)).to₂)).pair
        (Primrec.list_map (Primrec.list_range.comp (Primrec.snd.comp h1)) ?_)))) hR
    exact Primrec.snd.comp (Primrec.unpair.comp ((Primrec.list_getD 0).comp
      (Primrec.snd.comp Primrec.fst)
      (Primrec₂.natPair.comp (Primrec.fst.comp (h1.comp Primrec.fst)) Primrec.snd)))
  · simp only [hp, List.length_ofFn]
    constructor
    · rintro ⟨b, hb⟩
      choose c hc using hb
      let f (m : ℕ) : ℕ := Nat.pair (b m) (c m.unpair.1 m.unpair.2)
      refine ⟨f, fun m ↦ ?_⟩
      obtain ⟨n, k, rfl⟩ : ∃ n k, m = Nat.pair n k := ⟨_, _, (Nat.pair_unpair m).symm⟩
      rw [Nat.unpair_pair, hu, hv]
      simpa [f] using hc n k
    · rintro ⟨f, hf⟩
      refine ⟨fun i ↦ (f i).unpair.1, fun n ↦ ⟨fun i ↦ (f (Nat.pair n i)).unpair.2, fun k ↦ ?_⟩⟩
      simpa only [Nat.unpair_pair, hu, hv] using hf (Nat.pair n k)

/-- `Σ¹₁` predicates are closed under universal quantification over a `Primcodable` type, in
particular over `ℕ`. -/
theorem IsSigmaOneOne.forall {p : α × β → Prop} (hp : IsSigmaOneOne p) :
    IsSigmaOneOne fun a ↦ ∀ c, p (a, c) := by
  -- the quantifier over the lengths of the initial segments of a function
  refine ((hp.preimage (Computable.pair (Computable.fst.comp .fst) .snd)).forall_mem_option
    (α := α × List ℕ) (f := fun x ↦ decode x.2.length) (Computable.decode.comp
      (Computable.list_length.comp .snd))).exists_branch.of_eq fun a ↦ ?_
  simp only [List.length_ofFn, exists_const]
  exact ⟨fun h c ↦ h (encode c) c (encodek c), fun h _ c _ ↦ h c⟩

/-- A predicate of `a` and of a Boolean is `Σ¹₁` if it is at each of the two Booleans. -/
private lemma IsSigmaOneOne.ite_snd (hp : IsSigmaOneOne p) (hq : IsSigmaOneOne q) :
    IsSigmaOneOne fun x : α × Bool ↦ if x.2 = true then p x.1 else q x.1 := by
  classical
  obtain ⟨T, hT, hp⟩ := hp
  obtain ⟨U, hU, hq⟩ := hq
  have hf : Computable fun x : (α × Bool) × List ℕ ↦ (x.1.1, x.2) :=
    (Computable.fst.comp .fst).pair .snd
  refine ⟨fun x ↦ if x.2 = true then T x.1 else U x.1, Computable.computablePred <|
    ((Computable.snd.comp .fst).cond (hT.decide.comp hf) (hU.decide.comp hf)).of_eq ?_, ?_⟩
  · rintro ⟨⟨a, _ | _⟩, s⟩ <;> simp
  · rintro ⟨a, _ | _⟩ <;> simp [hp, hq]

/-- `Σ¹₁` predicates are closed under conjunction. -/
theorem IsSigmaOneOne.and (hp : IsSigmaOneOne p) (hq : IsSigmaOneOne q) :
    IsSigmaOneOne fun a ↦ p a ∧ q a :=
  (hp.ite_snd hq).forall.of_eq fun a ↦ by simp [and_comm]

/-- `Σ¹₁` predicates are closed under existential quantification over a `Primcodable` type, in
particular over `ℕ`. -/
theorem IsSigmaOneOne.exists {p : α × β → Prop} (hp : IsSigmaOneOne p) :
    IsSigmaOneOne fun a ↦ ∃ c, p (a, c) := by
  -- the first value of a function codes the witness
  have h0 : ComputablePred fun x : α × List ℕ ↦
      x.2 = [] ∨ (decode x.2.headI : Option β).isSome = true :=
    ((Primrec.eq.comp Primrec.snd (Primrec.const [])).or (Primrec.primrecPred
      (Primrec.option_isSome.comp (Primrec.decode.comp
        (Primrec.list_headI.comp Primrec.snd))))).computablePred
  have h1 : IsSigmaOneOne fun x : α × List ℕ ↦
      ∀ c ∈ x.2.head?.bind (decode : ℕ → Option β), p (x.1, c) :=
    (hp.preimage (Computable.pair (Computable.fst.comp .fst) .snd)).forall_mem_option
      (Primrec.option_bind (Primrec.list_head?.comp .snd) (Primrec.decode.comp .snd).to₂).to_comp
  refine (h0.isSigmaOneOne.and h1).exists_branch.of_eq fun a ↦ ⟨fun ⟨b, hb⟩ ↦ ?_, fun ⟨c, hc⟩ ↦
    ⟨fun _ ↦ encode c, fun n ↦ ?_⟩⟩
  · obtain ⟨h2, h3⟩ := hb 1
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (by simpa using h2)
    exact ⟨c, h3 c (by simpa using hc)⟩
  · cases n <;> simp [hc]

/-- `Σ¹₁` predicates are closed under disjunction. -/
theorem IsSigmaOneOne.or (hp : IsSigmaOneOne p) (hq : IsSigmaOneOne q) :
    IsSigmaOneOne fun a ↦ p a ∨ q a :=
  (hp.ite_snd hq).exists.of_eq fun a ↦ by simp [or_comm]

/-- If the graph of a total function is `Σ¹₁`, it is hyperarithmetical. -/
theorem IsSigmaOneOne.isHyperarithmetical_graph {f : α → σ}
    (hf : IsSigmaOneOne fun x : α × σ ↦ f x.1 = x.2) :
    IsHyperarithmetical fun x : α × σ ↦ f x.1 = x.2 := by
  have h : ComputablePred fun x : (α × σ) × σ ↦ x.2 ≠ x.1.2 :=
    (Primrec.eq.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).not.computablePred
  exact ⟨hf, ((hf.preimage ((Computable.fst.comp .fst).pair .snd)).and
    h.isSigmaOneOne).exists.of_eq fun x ↦ by simp⟩

/-! ### Closure properties of the hyperarithmetical predicates -/

/-- A predicate is hyperarithmetical exactly when its negation is. -/
@[simp]
theorem isHyperarithmetical_not_iff :
    IsHyperarithmetical (fun a ↦ ¬ p a) ↔ IsHyperarithmetical p := by
  simp [isHyperarithmetical_iff, and_comm]

/-- A computable predicate is hyperarithmetical. -/
theorem _root_.ComputablePred.isHyperarithmetical (hp : ComputablePred p) :
    IsHyperarithmetical p :=
  ⟨hp.isSigmaOneOne, hp.not.isSigmaOneOne⟩

/-- Being hyperarithmetical depends only on the extension of the predicate. -/
lemma IsHyperarithmetical.of_eq (hp : IsHyperarithmetical p) (hpq : ∀ a, p a ↔ q a) :
    IsHyperarithmetical q :=
  ⟨hp.1.of_eq hpq, hp.2.of_eq fun a ↦ (hpq a).not⟩

/-- The preimage of a hyperarithmetical predicate under a computable function is
hyperarithmetical. -/
lemma IsHyperarithmetical.preimage (hp : IsHyperarithmetical p) {f : β → α} (hf : Computable f) :
    IsHyperarithmetical fun b ↦ p (f b) :=
  ⟨hp.1.preimage hf, hp.2.preimage hf⟩

/-- Hyperarithmetical predicates are closed under conjunction. -/
theorem IsHyperarithmetical.and (hp : IsHyperarithmetical p) (hq : IsHyperarithmetical q) :
    IsHyperarithmetical fun a ↦ p a ∧ q a :=
  ⟨hp.1.and hq.1, (hp.2.or hq.2).of_eq fun _ ↦ not_and_or.symm⟩

/-- Hyperarithmetical predicates are closed under disjunction. -/
theorem IsHyperarithmetical.or (hp : IsHyperarithmetical p) (hq : IsHyperarithmetical q) :
    IsHyperarithmetical fun a ↦ p a ∨ q a :=
  ⟨hp.1.or hq.1, (hp.2.and hq.2).of_eq fun _ ↦ not_or.symm⟩

/-- Hyperarithmetical predicates are closed under existential quantification over a `Primcodable`
type, in particular over `ℕ`. -/
theorem IsHyperarithmetical.exists {p : α × β → Prop} (hp : IsHyperarithmetical p) :
    IsHyperarithmetical fun a ↦ ∃ c, p (a, c) :=
  ⟨hp.1.exists, hp.2.forall.of_eq fun _ ↦ not_exists.symm⟩

/-- Hyperarithmetical predicates are closed under universal quantification over a `Primcodable`
type, in particular over `ℕ`. -/
theorem IsHyperarithmetical.forall {p : α × β → Prop} (hp : IsHyperarithmetical p) :
    IsHyperarithmetical fun a ↦ ∀ c, p (a, c) :=
  ⟨hp.1.forall, hp.2.exists.of_eq fun _ ↦ not_forall.symm⟩

/-! ### Computability from a hyperarithmetical oracle -/

section Oracle

open TauCeti.Oracle.Single

/-- The values of a program relative to an oracle `O` are the outputs of its bounded runs against
the finite tables of optional answers in which every answer is a value of `O`. -/
private lemma mem_eval_iff_exists_table {O : ℕ →. ℕ} {c : Code} {n y : ℕ} :
    y ∈ Code.eval O c n ↔ ∃ t : List (Option ℕ) × ℕ,
      (∀ w : ℕ × ℕ, t.1.getD w.1 none = some w.2 → w.2 ∈ O w.1) ∧
        (Code.evaln (fun z ↦ t.1.getD z none) t.2 c n).map Code.Halt.output = some y := by
  classical
  simp only [Option.map_eq_some_iff]
  constructor
  · intro h
    obtain ⟨k, d, hd, hdy⟩ := Code.exists_evaln_eq_some_of_mem_eval
      (σ := fun z ↦ (O z).toOption) (fun z y ↦ Part.mem_toOption.2) h
    have hget {z : ℕ} (hz : z < k) :
        ((List.range k).map fun z ↦ (O z).toOption).getD z none = (O z).toOption := by
      simp [List.getD_eq_getElem?_getD, hz]
    refine ⟨((List.range k).map fun z ↦ (O z).toOption, k), fun w hw ↦ ?_, d,
      Code.evaln_eq_some_of_eqOn hd fun z hz ↦ ?_, hdy⟩
    · have hk : w.1 < k := by
        by_contra hk
        simp [List.getD_eq_getElem?_getD, hk] at hw
      rw [hget hk] at hw
      exact Part.mem_toOption.1 hw
    · exact (hget ((Set.mem_Iio.1 hz).trans_le (Code.evaln_use_le hd))).symm
  · rintro ⟨t, ht, d, hd, rfl⟩
    exact Code.evaln_sound hd fun z _ y hy ↦ ht (z, y) hy

/-- **Computability from a `Σ¹₁` oracle.** If the graph of the partial function `g` is `Σ¹₁`, the
graph of every partial function recursive in `g` is `Σ¹₁`. -/
theorem isSigmaOneOne_graph_of_recursiveIn {g : ℕ →. ℕ}
    (hg : IsSigmaOneOne fun x : ℕ × ℕ ↦ x.2 ∈ g x.1) {f : α →. σ} (hf : RecursiveIn {g} f) :
    IsSigmaOneOne fun x : α × σ ↦ x.2 ∈ f x.1 := by
  obtain ⟨c, hc⟩ := Code.exists_code.1 hf
  have hget : Primrec₂ fun (l : List (Option ℕ)) z ↦ l.getD z none := Primrec.list_getD none
  have h : ComputablePred fun x : ((α × σ) × List (Option ℕ) × ℕ) × ℕ × ℕ ↦
      ¬ x.1.2.1.getD x.2.1 none = some x.2.2 :=
    (Primrec.eq.comp (hget.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.fst.comp Primrec.snd)) (Primrec.option_some.comp
        (Primrec.snd.comp Primrec.snd))).not.computablePred
  have h1 : IsSigmaOneOne fun x : (α × σ) × List (Option ℕ) × ℕ ↦
      ∀ w : ℕ × ℕ, x.2.1.getD w.1 none = some w.2 → w.2 ∈ g w.1 :=
    (h.isSigmaOneOne.or (hg.preimage .snd)).forall.of_eq fun x ↦
      forall_congr' fun w ↦ imp_iff_not_or.symm
  have h2 : ComputablePred fun x : (α × σ) × List (Option ℕ) × ℕ ↦
      (Code.evaln (fun z ↦ x.2.1.getD z none) x.2.2 c (encode x.1.1)).map Code.Halt.output =
        some (encode x.1.2) := by
    refine (Primrec.eq.comp (Primrec.option_map ((Code.primrec_evaln hget).comp
      ((Primrec.fst.comp Primrec.snd).pair ((Primrec.snd.comp Primrec.snd).pair
        ((Primrec.const c).pair (Primrec.encode.comp (Primrec.fst.comp Primrec.fst))))))
      (Code.Halt.primrec_output.comp Primrec.snd).to₂) (Primrec.option_some.comp
        (Primrec.encode.comp (Primrec.snd.comp Primrec.fst)))).computablePred
  refine (h1.and h2.isSigmaOneOne).exists.of_eq fun x ↦
    (mem_eval_iff_exists_table (n := encode x.1) (y := encode x.2)).symm.trans ?_
  simp [hc]

/-- **A predicate computable from a hyperarithmetical oracle is hyperarithmetical.** The oracle is a
partial function `g` with a `Σ¹₁` graph. For a total `g` this asks that the graph is
hyperarithmetical (`IsSigmaOneOne.isHyperarithmetical_graph`). -/
theorem isHyperarithmetical_of_computableIn {g : ℕ →. ℕ}
    (hg : IsSigmaOneOne fun x : ℕ × ℕ ↦ x.2 ∈ g x.1) [DecidablePred p]
    (hp : ComputableIn {g} fun a ↦ decide (p a)) : IsHyperarithmetical p := by
  have h : IsSigmaOneOne fun x : α × Bool ↦ decide (p x.1) = x.2 :=
    (isSigmaOneOne_graph_of_recursiveIn hg hp).of_eq fun x ↦ by simp [eq_comm]
  exact (h.isHyperarithmetical_graph (f := fun a ↦ decide (p a)).preimage
    (Computable.id.pair (.const true))).of_eq fun a ↦ by simp

end Oracle

section ArithmeticalHierarchy

open TauCeti.ArithmeticalHierarchy

/-- **The arithmetical hierarchy relative to a hyperarithmetical set.** The `Σ⁰ₙ` predicates
relative to a hyperarithmetical set `Z` are hyperarithmetical. -/
theorem _root_.TauCeti.ArithmeticalHierarchy.IsSigma.isHyperarithmetical {Z : Set ℕ} {n : ℕ}
    (hp : IsSigma Z n p) (hZ : IsHyperarithmetical (· ∈ Z)) : IsHyperarithmetical p := by
  classical
  induction n generalizing α with
  | zero =>
    obtain ⟨b, hb, hbp⟩ := isSigma_zero_iff.1 hp
    have hval (k : ℕ) : ComputablePred fun x : ℕ × ℕ ↦ x.2 = k :=
      (Primrec.eq.comp Primrec.snd (Primrec.const k)).computablePred
    have hmem : IsHyperarithmetical fun x : ℕ × ℕ ↦ x.1 ∈ Z := hZ.preimage .fst
    -- the graph of the characteristic function of `Z`
    have hg : IsSigmaOneOne fun x : ℕ × ℕ ↦ x.2 ∈ Z.oracle x.1 := by
      refine ((hmem.1.and (hval 1).isSigmaOneOne).or
        (hmem.2.and (hval 0).isSigmaOneOne)).of_eq fun x ↦ ?_
      by_cases hx : x.1 ∈ Z <;> simp [hx]
    exact (isHyperarithmetical_of_computableIn (p := fun a ↦ b a = true) hg
      (by simpa using hb)).of_eq hbp
  | succ n ih =>
    obtain ⟨q, hq, hqp⟩ := isSigma_succ_iff.1 hp
    exact (isHyperarithmetical_not_iff.1 (ih (isSigma_not_iff.2 hq))).exists.of_eq
      fun a ↦ (hqp a).symm

/-- The `Π⁰ₙ` predicates relative to a hyperarithmetical set `Z` are hyperarithmetical. -/
theorem _root_.TauCeti.ArithmeticalHierarchy.IsPi.isHyperarithmetical {Z : Set ℕ} {n : ℕ}
    (hp : IsPi Z n p) (hZ : IsHyperarithmetical (· ∈ Z)) : IsHyperarithmetical p :=
  isHyperarithmetical_not_iff.1 ((isSigma_not_iff.2 hp).isHyperarithmetical hZ)

/-- A recursively enumerable predicate is hyperarithmetical. -/
theorem _root_.REPred.isHyperarithmetical (hp : REPred p) : IsHyperarithmetical p :=
  (isSigma_one_empty_iff_rePred.2 hp).isHyperarithmetical
    (Set.finite_empty.computablePred.isHyperarithmetical)

end ArithmeticalHierarchy

/-! ### Kleene's theorem -/

section Kleene

open Nat.Partrec (Code)

/-- The program `c` *decides an ill-founded tree* if, for some tree `T` of finite sequences of
natural numbers that is not well-founded, the program `c` returns `1` on the codes of the sequences
in `T` and `0` on the codes of the others. Equivalently, `c` is an index of a computable tree with
an infinite branch. -/
def _root_.Nat.Partrec.Code.DecidesIllFoundedTree (c : Code) : Prop :=
  ∃ T : tree ℕ, (∀ s, (T : Set (List ℕ)).indicator 1 s ∈ c.eval (encode s)) ∧
    ¬ Tree.IsWellFounded T

/-- A program decides an ill-founded tree exactly when, for some tree `T` that is not well-founded,
it returns `1` on the codes of the sequences in `T` and `0` on the codes of the others. -/
lemma _root_.Nat.Partrec.Code.decidesIllFoundedTree_def {c : Code} : c.DecidesIllFoundedTree ↔
    ∃ T : tree ℕ, (∀ s, (T : Set (List ℕ)).indicator 1 s ∈ c.eval (encode s)) ∧
      ¬ Tree.IsWellFounded T := Iff.rfl

/-- A program that decides a tree `T` decides an ill-founded tree exactly when `T` is not
well-founded. -/
theorem _root_.Nat.Partrec.Code.decidesIllFoundedTree_iff {c : Code} {T : tree ℕ}
    (hc : ∀ s, (T : Set (List ℕ)).indicator 1 s ∈ c.eval (encode s)) :
    c.DecidesIllFoundedTree ↔ ¬ Tree.IsWellFounded T := by
  refine ⟨fun ⟨U, hU, h⟩ ↦ ?_, fun h ↦ ⟨T, hc, h⟩⟩
  have : T = U := SetLike.coe_injective <|
    Set.indicator_one_inj ℕ <| funext fun s ↦ Part.mem_unique (hc s) (hU s)
  rwa [this]

/-- "The program `c` returns `v` on the input `n`" is a hyperarithmetical predicate of `(c, n)`. -/
private lemma isHyperarithmetical_mem_eval (v : ℕ) :
    IsHyperarithmetical fun x : Code × ℕ ↦ v ∈ x.1.eval x.2 := by
  have h : ComputablePred fun x : (Code × ℕ) × ℕ ↦ Code.evaln x.2 x.1.1 x.1.2 = some v :=
    (Primrec.eq.comp (Code.primrec_evaln.comp ((Primrec.snd.pair (Primrec.fst.comp
      Primrec.fst)).pair (Primrec.snd.comp Primrec.fst))) (Primrec.const _)).computablePred
  exact h.isHyperarithmetical.exists.of_eq fun x ↦ by simp [Code.evaln_complete]

/-- "The program `c` decides an ill-founded tree" is a `Σ¹₁` predicate of `c`. -/
theorem isSigmaOneOne_decidesIllFoundedTree : IsSigmaOneOne Code.DecidesIllFoundedTree := by
  have heval (v : ℕ) : IsHyperarithmetical fun x : Code × List ℕ ↦ v ∈ x.1.eval (encode x.2) :=
    (isHyperarithmetical_mem_eval v).preimage (Computable.fst.pair (Computable.encode.comp .snd))
  have htotal := ((heval 1).or (heval 0)).forall
  have htree : IsHyperarithmetical fun c : Code ↦ ∀ x : List ℕ × ℕ,
      1 ∉ c.eval (encode (x.1 ++ [x.2])) ∨ 1 ∈ c.eval (encode x.1) := by
    refine ((isHyperarithmetical_not_iff.2 ((heval 1).preimage (f := fun x : Code × List ℕ × ℕ ↦
      (x.1, x.2.1 ++ [x.2.2])) ?_)).or ((heval 1).preimage (f := fun x : Code × List ℕ × ℕ ↦
        (x.1, x.2.1)) (Computable.fst.pair (Computable.fst.comp .snd)))).forall
    exact (Primrec.fst.pair (Primrec.list_concat.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd))).to_comp
  refine ((htotal.and htree).1.and (heval 1).1.exists_branch).of_eq fun c ↦ ⟨?_, ?_⟩
  · rintro ⟨⟨h01, hT⟩, hb⟩
    -- the tree of the sequences accepted by `c`, and its membership predicate
    let T : tree ℕ := ⟨{s | 1 ∈ c.eval (encode s)}, fun s m hs ↦ (hT (s, m)).resolve_left
      fun h ↦ h hs⟩
    have hmem (s : List ℕ) : s ∈ T ↔ 1 ∈ c.eval (encode s) := Iff.rfl
    refine ⟨T, fun s ↦ ?_, Tree.not_isWellFounded_iff.2 hb⟩
    by_cases hs : s ∈ T
    · simpa [hs] using (hmem s).1 hs
    · simpa [hs] using (h01 s).resolve_left hs
  · rintro ⟨T, hT, h⟩
    have hmem (s : List ℕ) : 1 ∈ c.eval (encode s) ↔ s ∈ T := by
      refine ⟨fun h1 ↦ ?_, fun hs ↦ by simpa [hs] using hT s⟩
      by_contra hs
      simpa [hs] using Part.mem_unique h1 (hT s)
    simp only [hmem]
    refine ⟨⟨fun s ↦ ?_, fun x ↦ ?_⟩, Tree.not_isWellFounded_iff.1 h⟩
    · by_cases hs : s ∈ T
      · exact .inl hs
      · exact .inr (by simpa [hs] using hT s)
    · exact not_or_of_imp Tree.mem_of_append

/-- For every `Σ¹₁` predicate `p`, there is a program `c` such that `p a` holds exactly when the
program `c`, with its first argument fixed to the code of `a`, decides an ill-founded tree. -/
private lemma IsSigmaOneOne.exists_code (hp : IsSigmaOneOne p) :
    ∃ c : Code, ∀ a, p a ↔ (c.curry (encode a)).DecidesIllFoundedTree := by
  classical
  obtain ⟨T, hT, hp⟩ := hp
  have hf : Computable fun x : α × List ℕ ↦ if x.2 ∈ T x.1 then 1 else 0 :=
    (hT.decide.cond (.const 1) (.const 0)).of_eq fun x ↦ by simp
  obtain ⟨c, hc⟩ := Code.exists_code.1 hf
  refine ⟨c, fun a ↦ (hp a).trans (Code.decidesIllFoundedTree_iff fun s ↦ ?_).symm⟩
  have h := congrFun hc (encode (a, s))
  rw [encode_prod_val] at h
  rw [Code.eval_curry, h]
  simp [Set.indicator_apply]

/-- Every `Σ¹₁` predicate is one-one reducible to the set of the programs that decide an ill-founded
tree. -/
theorem IsSigmaOneOne.oneOneReducible_decidesIllFoundedTree (hp : IsSigmaOneOne p) :
    OneOneReducible p Code.DecidesIllFoundedTree := by
  obtain ⟨c, hc⟩ := hp.exists_code
  exact ⟨fun a ↦ c.curry (encode a),
    (Code.primrec₂_curry.comp (Primrec.const c) Primrec.encode).to_comp,
    fun _ _ h ↦ encode_injective (Code.curry_inj h).2, hc⟩

/-- **The set of the programs that decide an ill-founded tree is `Σ¹₁`-complete**: a predicate is
`Σ¹₁` exactly when it is many-one reducible to this set. -/
theorem isSigmaOneOne_iff_manyOneReducible_decidesIllFoundedTree :
    IsSigmaOneOne p ↔ ManyOneReducible p Code.DecidesIllFoundedTree :=
  ⟨fun hp ↦ hp.oneOneReducible_decidesIllFoundedTree.to_many_one, fun ⟨_, hf, h⟩ ↦
    (isSigmaOneOne_decidesIllFoundedTree.preimage hf).of_eq fun a ↦ (h a).symm⟩

/-- **Kleene's theorem** [Rog67, Chapter 16]: the set of the indices of the computable trees with an
infinite branch, that is, of the programs that decide an ill-founded tree, is not
hyperarithmetical. -/
theorem not_isHyperarithmetical_decidesIllFoundedTree :
    ¬ IsHyperarithmetical Code.DecidesIllFoundedTree := by
  intro h
  -- the diagonal predicate "the program `c`, given its own code, does not decide an ill-founded
  -- tree" is `Σ¹₁`, and contradicts itself at its own program
  obtain ⟨c, hc⟩ := IsSigmaOneOne.exists_code <| h.2.preimage (f := fun c : Code ↦
    c.curry (encode c)) (Code.primrec₂_curry.comp Primrec.id Primrec.encode).to_comp
  exact iff_not_self (hc c).symm

/-- There is a computable sequence of trees `T n` of finite sequences of natural numbers for which
the set of the `n` such that `T n` is not well-founded, that is, has an infinite branch, is not
hyperarithmetical. -/
theorem exists_tree_not_isHyperarithmetical : ∃ T : ℕ → tree ℕ,
    ComputablePred (fun x : ℕ × List ℕ ↦ x.2 ∈ T x.1) ∧
      ¬ IsHyperarithmetical fun n ↦ ¬ Tree.IsWellFounded (T n) := by
  obtain ⟨T, hT, h⟩ := isSigmaOneOne_decidesIllFoundedTree.preimage (Computable.ofNat Code)
  refine ⟨T, hT, fun hT' ↦ not_isHyperarithmetical_decidesIllFoundedTree ?_⟩
  exact (hT'.preimage Computable.encode).of_eq fun c ↦ by simp [← h]

end Kleene

end LMLExplore
