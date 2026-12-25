/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.InformationTheory.KullbackLeibler.CondMarginals
import LMLExplore.Basic.ENNReal.BigOperators
import LMLExplore.Probability.Exchangeability.Classes
import Statlib.Divergence.KullbackLeibler.Basic

/-!
# The past of a law that is exchangeable within classes

Let `V` be a law on the tables `Fin N × β → 𝓧` of `N` blocks of entries indexed by `β`, and let
`c b` be the class of the entry `b` of each block. For example a block contains `r a` observations
from each source `a`, and the class of an observation is its source. Suppose that `V` is invariant
under the permutations of the entries of the table that preserve the classes, and compare it with
the product law under which each entry has the law `lam a` of its class `a`.

The relative entropy of the block `i` given the blocks before it, summed over its entries, is
nondecreasing in `i`, and the sum of these `N` quantities is at most the relative entropy `K` of
`V`. So there is a block `i` among the first ones at which this quantity is at most about `K / N`,
and does not increase much in the next `m` blocks. Given the blocks before such an `i`, the entries
of the blocks from `i` to `i + m - 1` are close to independent: the relative entropy of their joint
law, which is the sum of those of the entries when they are independent given the past, is at most
this sum up to a small error. The errors are explicit and the measurable space is arbitrary.

This is a part of the proof that the bipolar rate is the smallest relative entropy to the saturation
of the null [EVR26, Note 58, Section 4]. There `V` is close to the product law of the alternative
and has a bounded density with respect to a product law of the null, and the minimizer is a limit of
the conditional laws of the entries given such a past.

## Main statements

* `InformationTheory.condKLEval_eq_of_class_eq`: under a law that is exchangeable within classes,
  two entries of the same class have the same relative entropy given a set of other entries.
* `InformationTheory.monotone_sum_condKLEval_lt`: the relative entropy of a block given the
  previous ones, summed over its entries, is nondecreasing.
* `InformationTheory.exists_sum_condKLEval_lt_le`: there is a block at which this sum is at most
  `K / L` and increases by at most `m * K / (J * L)` in the next `m` blocks, if `J + m + L ≤ N` with
  `J` and `L` positive.
* `InformationTheory.exists_klDiv_map_domRestrict_prodMk_le`: given the blocks before it, the
  relative entropy of `m` blocks is at most the sum of those of their entries plus
  `m ^ 2 * K / (J * L)`.

## Implementation notes

The statements are adapted from `EValuesResearch/Results/SingleLetterRate/MainStep/Blocks.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the blocks are the copies of a design, the
relative entropies are finite and real, and the bounds hold for `N` large enough. No conditional law
is used: the relative entropy of an entry given others is `InformationTheory.condKLEval`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 58, *The bipolar rate is a single-letter relative entropy, on every measurable
  space*, Section 4.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace InformationTheory

variable {α 𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧}

/-- Let `V` be a measure on `ι → 𝓧` that is invariant under the permutations of the coordinates that
preserve the classes given by `c`. Two coordinates of the same class, neither of which is in `s`,
have the same relative entropy given the coordinates in `s`, with respect to the same law. -/
lemma condKLEval_eq_of_class_eq {ι : Type*} {c : ι → α} {V : Measure (ι → 𝓧)}
    (hV : ∀ σ : Equiv.Perm ι, c ∘ σ = c → V.map (fun y ↦ y ∘ σ) = V) {ν : ι → Measure 𝓧}
    {s : Set ι} {i j : ι} (hi : i ∉ s) (hj : j ∉ s) (h : c i = c j) (hν : ν i = ν j) :
    condKLEval V ν s i = condKLEval V ν s j := by
  rw [condKLEval_def, condKLEval_def, map_domRestrict_prodMk_eval_eq hV hi hj h, hν]

section Blocks

variable {β : Type*} [Fintype β] {c : β → α} {N : ℕ} {V : Measure (Fin N × β → 𝓧)}
  [IsFiniteMeasure V] (lam : α → Measure 𝓧) [∀ a, IsProbabilityMeasure (lam a)]

/-- **The relative entropy of a block given the previous ones is nondecreasing.** Let `V` be a
finite measure on tables of `N` blocks that is invariant under the permutations of the entries that
preserve their classes, and `lam a` probability measures. The sum over the entries of the block `j`
of their relative entropies given the blocks before `j`, with respect to the laws `lam a` of their
classes, is nondecreasing in `j`. -/
lemma monotone_sum_condKLEval_lt
    (hV : ∀ σ : Equiv.Perm (Fin N × β), (c ∘ Prod.snd) ∘ σ = c ∘ Prod.snd →
      V.map (fun y ↦ y ∘ σ) = V) :
    Monotone fun j : Fin N ↦ ∑ b, condKLEval V (fun p ↦ lam (c p.2)) {p | p.1 < j} (j, b) := by
  intro i j hij
  refine Finset.sum_le_sum fun b _ ↦ ?_
  calc condKLEval V (fun p ↦ lam (c p.2)) {p | p.1 < i} (i, b)
      = condKLEval V (fun p ↦ lam (c p.2)) {p | p.1 < i} (j, b) :=
        condKLEval_eq_of_class_eq hV (by simp) (by simpa using hij) rfl rfl
  _ ≤ condKLEval V (fun p ↦ lam (c p.2)) {p | p.1 < j} (j, b) :=
        condKLEval_mono _ _ (ofPred_subset_ofPred.2 fun _ hp ↦ hp.trans_le hij)

/-- **A past after which the relative entropy of a block is almost constant.** Let `V` be a finite
measure on tables of `N` blocks that is invariant under the permutations of the entries that
preserve their classes, and `K` its relative entropy with respect to the product law of
probability measures `lam a`, `a` the class of the entry. If `J + m + L ≤ N` with `J` and `L`
positive, there is a block `i < J` such that the sum over the entries of the block `i` of their
relative entropies given the blocks before `i` is at most `K / L`, and such that the same sum for
the block `j = i + m` is larger by at most `m * K / (J * L)`. -/
theorem exists_sum_condKLEval_lt_le
    (hV : ∀ σ : Equiv.Perm (Fin N × β), (c ∘ Prod.snd) ∘ σ = c ∘ Prod.snd →
      V.map (fun y ↦ y ∘ σ) = V) {J m L : ℕ} (hN : J + m + L ≤ N) (hJ : J ≠ 0) (hL : L ≠ 0) :
    ∃ i j : Fin N, (i : ℕ) < J ∧ (j : ℕ) = i + m ∧
      ∑ b, condKLEval V (fun p ↦ lam (c p.2)) {p | p.1 < i} (i, b) ≤
        klDiv V (Measure.pi fun p ↦ lam (c p.2)) / L ∧
      ∑ b, condKLEval V (fun p ↦ lam (c p.2)) {p | p.1 < j} (j, b) ≤
        ∑ b, condKLEval V (fun p ↦ lam (c p.2)) {p | p.1 < i} (i, b) +
          m * (klDiv V (Measure.pi fun p ↦ lam (c p.2)) / (J * L)) := by
  set w : Fin N → ℝ≥0∞ := fun j ↦
    ∑ b, condKLEval V (fun p ↦ lam (c p.2)) {p | p.1 < j} (j, b) with hw
  have hw_mono : Monotone w := monotone_sum_condKLEval_lt lam hV
  have hw_sum : ∑ j, w j ≤ klDiv V (Measure.pi fun p ↦ lam (c p.2)) := by
    rw [hw, ← Fintype.sum_prod_type']
    exact sum_condKLEval_lt_le_klDiv V (fun p ↦ lam (c p.2)) Prod.fst
  -- extend the increments by `0` to all the natural numbers
  let w' (j : ℕ) : ℝ≥0∞ := if h : j < N then w ⟨j, h⟩ else 0
  have hw' (j : Fin N) : w' j = w j := by simp [w']
  obtain ⟨i, hi, h1, h2⟩ := ENNReal.exists_lt_le_div_and_add_le (w := w') (N := N)
    (fun i hi j hj hij ↦ by
      rw [hw' ⟨i, hi⟩, hw' ⟨j, hj⟩]
      exact hw_mono hij)
    ((Fin.sum_univ_eq_sum_range w' N).symm.trans_le (by simpa only [hw'] using hw_sum))
    hN hJ hL
  rw [hw' ⟨i, by lia⟩] at h1 h2
  rw [hw' ⟨i + m, by lia⟩] at h2
  exact ⟨⟨i, by lia⟩, ⟨i + m, by lia⟩, hi, rfl, h1, h2⟩

/-- If the relative entropy of a block given the previous ones, summed over its entries, increases
by at most `δ` from the block `i` to the block `i + m`, then the relative entropies of the entries
`t p` of the blocks from `i` to `i + m - 1`, each given the blocks before `i` and all the other
entries `t q`, sum to at most the sum of their relative entropies given the blocks before `i`, plus
`m * δ`. -/
private lemma sum_condKLEval_next_le
    (hV : ∀ σ : Equiv.Perm (Fin N × β), (c ∘ Prod.snd) ∘ σ = c ∘ Prod.snd →
      V.map (fun y ↦ y ∘ σ) = V) {m : ℕ} {i j : Fin N} (hij : (j : ℕ) = i + m) {δ : ℝ≥0∞}
    (hδ : ∑ b, condKLEval V (fun p ↦ lam (c p.2)) {p | p.1 < j} (j, b) ≤
      ∑ b, condKLEval V (fun p ↦ lam (c p.2)) {p | p.1 < i} (i, b) + δ)
    {t : Fin m × β → Fin N × β} (ht₁ : ∀ p, ((t p).1 : ℕ) = i + p.1) (ht₂ : ∀ p, (t p).2 = p.2) :
    ∑ p, condKLEval V (fun p ↦ lam (c p.2)) ({p | p.1 < i} ∪ (range t \ {t p})) (t p) ≤
      ∑ p, condKLEval V (fun p ↦ lam (c p.2)) {p | p.1 < i} (t p) + m * δ := by
  set ν : Fin N × β → Measure 𝓧 := fun p ↦ lam (c p.2)
  calc ∑ p, condKLEval V ν ({p | p.1 < i} ∪ (range t \ {t p})) (t p)
      ≤ ∑ p : Fin m × β, condKLEval V ν {p | p.1 < j} (j, p.2) := by
        refine Finset.sum_le_sum fun p _ ↦ ?_
        have hsub : {p | p.1 < i} ∪ (range t \ {t p}) ⊆ {p | p.1 < j} := by
          rintro q (hq | ⟨⟨r, rfl⟩, -⟩)
          · simp only [mem_ofPred_eq, Fin.lt_def] at hq ⊢
            lia
          · simp only [mem_ofPred_eq, Fin.lt_def, ht₁]
            lia
        refine (condKLEval_eq_of_class_eq hV ?_ (notMem_subset hsub (by simp)) ?_ ?_).trans_le
          (condKLEval_mono V ν hsub)
        · simp [Fin.le_def, ht₁]
        all_goals simp [ν, ht₂]
  _ = m * ∑ b, condKLEval V ν {p | p.1 < j} (j, b) := by simp [Fintype.sum_prod_type]
  _ ≤ m * (∑ b, condKLEval V ν {p | p.1 < i} (i, b) + δ) := by gcongr
  _ = ∑ p : Fin m × β, condKLEval V ν {p | p.1 < i} (i, p.2) + m * δ := by
        simp [Fintype.sum_prod_type, mul_add]
  _ = ∑ p, condKLEval V ν {p | p.1 < i} (t p) + m * δ := by
        congr 1
        refine Finset.sum_congr rfl fun p _ ↦ condKLEval_eq_of_class_eq hV (by simp) ?_ ?_ ?_
        · simp [Fin.le_def, ht₁]
        all_goals simp [ν, ht₂]

/-- **A past given which the next blocks are close to independent**, in relative entropy. Let `V` be
a finite measure on tables of `N` blocks that is invariant under the permutations of the entries
that preserve their classes, and `K` its relative entropy with respect to the product law of
probability measures `lam a`, `a` the class of the entry. If `J + m + L ≤ N` with `J` and `L`
positive, there is a block `i < J` such that, given the blocks before `i`:
* the relative entropies of the entries of the block `i` sum to at most `K / L`;
* the relative entropy of the joint law of the `m` blocks from `i` on is at most the sum of the
  relative entropies of their entries plus `m ^ 2 * K / (J * L)`. -/
theorem exists_klDiv_map_domRestrict_prodMk_le
    (hV : ∀ σ : Equiv.Perm (Fin N × β), (c ∘ Prod.snd) ∘ σ = c ∘ Prod.snd →
      V.map (fun y ↦ y ∘ σ) = V) {J m L : ℕ} (hN : J + m + L ≤ N) (hJ : J ≠ 0) (hL : L ≠ 0) :
    ∃ (i : Fin N) (hi : i + m < N), (i : ℕ) < J ∧
      ∑ b, condKLEval V (fun p ↦ lam (c p.2)) {p | p.1 < i} (i, b) ≤
        klDiv V (Measure.pi fun p ↦ lam (c p.2)) / L ∧
      klDiv (V.map fun y ↦ ({p | p.1 < i}.domRestrict y,
          fun p : Fin m × β ↦ y (⟨i + p.1, by lia⟩, p.2)))
          ((V.map {p | p.1 < i}.domRestrict).prod (Measure.pi fun p ↦ lam (c p.2))) ≤
        ∑ p : Fin m × β, condKLEval V (fun p ↦ lam (c p.2)) {p | p.1 < i}
            (⟨i + p.1, by lia⟩, p.2) +
          m * (m * (klDiv V (Measure.pi fun p ↦ lam (c p.2)) / (J * L))) := by
  obtain ⟨i, j, hiJ, hij, hi, hj⟩ := exists_sum_condKLEval_lt_le lam hV hN hJ hL
  refine ⟨i, by lia, hiJ, hi, ?_⟩
  set ν : Fin N × β → Measure 𝓧 := fun p ↦ lam (c p.2)
  let t (p : Fin m × β) : Fin N × β := (⟨i + p.1, by lia⟩, p.2)
  have ht : t.Injective := fun p q h ↦ by
    simp only [t, Prod.mk.injEq, Fin.mk.injEq, Nat.add_left_cancel_iff] at h
    exact Prod.ext (Fin.ext h.1) h.2
  by_cases hK : klDiv V (Measure.pi ν) = ∞
  · obtain rfl | hm := eq_or_ne m 0
    · -- there are no observations: the two measures are equal
      rw [Measure.pi_of_empty, Measure.prod_dirac, Measure.map_map (by fun_prop) (by fun_prop)]
      refine (le_of_eq ?_).trans zero_le
      convert klDiv_self (V.map fun y ↦ ({p | p.1 < i}.domRestrict y,
        fun p : Fin 0 × β ↦ y (⟨i + p.1, by lia⟩, p.2))) using 3
      exact funext fun y ↦ Prod.ext rfl (Subsingleton.elim _ _)
    · simp [hK, ENNReal.top_div, ENNReal.mul_eq_top, hm]
  refine (klDiv_map_prodMk_comp_le_sum_condKLEval V ν (t := t) ht (by simp [t, Fin.le_def])
    ?_).trans (sum_condKLEval_next_le lam hV hij hj (fun _ ↦ rfl) fun _ ↦ rfl)
  rw [← Measure.infinitePi_map_restrict' ν]
  exact ((klDiv_map_le _ _ (measurable_restrict _)).trans_lt
    (by rwa [Measure.infinitePi_eq_pi, lt_top_iff_ne_top])).ne

end Blocks

end InformationTheory
