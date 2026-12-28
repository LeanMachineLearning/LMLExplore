/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Computability.Hyperarithmetical.ENNReal
public import LMLExplore.EValues.BipolarRate.AttainsRate
public import LMLExplore.MeasureTheory.Measure.TotalVariation.Basic
public import TauCeti.MeasureTheory.MeasurableSpace.List
import LMLExplore.Probability.Distributions.Geometric

/-!
# A null for which no process at the bipolar rate can be computed

Let `T n`, `n ∈ ℕ`, be trees of finite sequences of natural numbers. The null `treeNull T` is a set
of probability measures on the countable alphabet `List ℕ` of the finite sequences. It contains

* the law `treeRootLaw`, with mass `1/2` at `[]` and `2^{-n-2}` at `[n]`, for `n ∈ ℕ`;
* for every `n` and every infinite branch `b` of `T n`, the law with mass `2^{-k-1}` at the
  sequence `[n, b 0, …, b (k - 1)]`, for `k ∈ ℕ`, that is, mass `1/2` at `[n]`, `1/4` at `[n, b 0]`,
  and so on.

This null is closed in total variation, for every sequence of trees. Its bipolar rate at the point
mass at `[n]` is `log 2` if the tree `T n` has an infinite branch, and `(n + 2) log 2` otherwise. So
a process that attains the bipolar rate at these point masses tells, in the limit, which of the
trees have an infinite branch: if its values on the constant words `[n], …, [n]` are
hyperarithmetical, so is the set of the `n` such that `T n` has an infinite branch.

There is a computable sequence of trees for which this set is not hyperarithmetical, by a theorem of
Kleene [Rog67, Chapter 16] (`LMLExplore.exists_tree_not_isHyperarithmetical`). For the null of these
trees, no process that attains the bipolar rate at the point masses at the `[n]` has
hyperarithmetical values on the constant words (`LMLExplore.IsHyperarithmeticalENNReal`). In
particular no such process is computable: no algorithm decides whether its value after `t`
observations equal to `[n]` is less than `m / (k + 1)`, for `n t m k : ℕ`, even with a
hyperarithmetical oracle (`LMLExplore.isHyperarithmetical_of_computableIn`). Some e-process attains
the rate at these point masses, which are countably many
(`ProbabilityTheory.exists_isEProcess_attainsBipolarRate_of_countable`).

## Main definitions

* `ProbabilityTheory.treeRootLaw`, `ProbabilityTheory.treeBranchLaw`: the laws of the null.
* `ProbabilityTheory.treeNull T`: the null of a sequence `T` of trees.

## Main statements

* `ProbabilityTheory.mem_treeNull_of_forall_exists_etvDist_lt`: the null of a sequence of trees is
  closed in total variation.
* `ProbabilityTheory.bipolarRate_dirac_treeNull_of_isWellFounded`,
  `ProbabilityTheory.bipolarRate_dirac_treeNull_of_not_isWellFounded`: the bipolar rate at the point
  mass at `[n]` is `(n + 2) log 2` if `T n` is well-founded, and `log 2` otherwise.
* `ProbabilityTheory.isHyperarithmetical_not_isWellFounded_of_tendsto_log_div`: if a
  hyperarithmetical function `F` has `(1/t) log F (n, t)` tending to the bipolar rate at the point
  mass at `[n]` for every `n`, the set of the `n` such that `T n` is not well-founded is
  hyperarithmetical.
* `ProbabilityTheory.exists_tree_forall_attainsBipolarRate_not_isHyperarithmeticalENNReal`: there is
  a computable sequence of trees for which no process that attains the bipolar rate of the null at
  the point masses at the `[n]` has hyperarithmetical values on the constant words.

## Implementation notes

A tree is an element of Mathlib's `Descriptive.tree ℕ`, and it has an infinite branch exactly when
it is not well-founded (`Descriptive.Tree.not_isWellFounded_iff`). A sequence `b : ℕ → ℕ` stands for
the index `b 0` of a tree followed by the branch `b 1, b 2, …` of this tree, and `treeBranchLaw b`
is the image of the geometric law with success probability `1/2` under the map
`k ↦ [b 0, …, b k]`.

The file is adapted from `EValuesResearch/Results/ExplicitEProcesses/NotComputable.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, with another coding of the branches.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, Note 71, and the
  Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents.
* [Rog67] H. Rogers, *Theory of Recursive Functions and Effective Computability*, McGraw-Hill, 1967.
-/

public section

open Descriptive Filter LMLExplore MeasureTheory
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### The laws of the null -/

/-- The law on `List ℕ` with mass `1/2` at `[]` and `2^{-n-2}` at `[n]`, for `n ∈ ℕ`. -/
noncomputable def treeRootLaw : Measure (List ℕ) :=
  (geometricMeasure ⟨2⁻¹, by norm_num, by norm_num⟩).map fun
    | 0 => []
    | n + 1 => [n]

/-- The law on `List ℕ` with mass `2^{-k-1}` at the initial segment `[b 0, …, b k]` of the sequence
`b`, for `k ∈ ℕ`. -/
noncomputable def treeBranchLaw (b : ℕ → ℕ) : Measure (List ℕ) :=
  (geometricMeasure ⟨2⁻¹, by norm_num, by norm_num⟩).map fun k ↦
    List.ofFn fun i : Fin (k + 1) ↦ b i

/-- The law `treeRootLaw` is a probability measure. -/
instance : IsProbabilityMeasure treeRootLaw :=
  inferInstanceAs (IsProbabilityMeasure (Measure.map _ _))

/-- The laws `treeBranchLaw b` are probability measures. -/
instance (b : ℕ → ℕ) : IsProbabilityMeasure (treeBranchLaw b) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.map _ _))

/-- The law `treeRootLaw` gives mass `1/2` to `[]`. -/
@[simp]
lemma treeRootLaw_singleton_nil : treeRootLaw {[]} = 2⁻¹ := by
  have h := geometricMeasure_two_inv_singleton 0
  rw [zero_add, pow_one] at h
  rw [treeRootLaw, Measure.map_apply .of_discrete (measurableSet_singleton _), ← h]
  congr 1
  ext (_ | k) <;> simp

/-- The law `treeRootLaw` gives mass `2^{-n-2}` to `[n]`. -/
@[simp]
lemma treeRootLaw_singleton_singleton (n : ℕ) : treeRootLaw {[n]} = 2⁻¹ ^ (n + 2) := by
  rw [treeRootLaw, Measure.map_apply .of_discrete (measurableSet_singleton _),
    ← geometricMeasure_two_inv_singleton]
  congr 1
  ext (_ | k) <;> simp

/-- The law `treeBranchLaw b` gives mass `2^{-m}` to the initial segment of `b` of length `m ≥ 1`,
and mass `0` to the other sequences. -/
lemma treeBranchLaw_singleton (b : ℕ → ℕ) (s : List ℕ) : treeBranchLaw b {s} =
    if s ≠ [] ∧ s = List.ofFn (fun i : Fin s.length ↦ b i) then 2⁻¹ ^ s.length else 0 := by
  rw [treeBranchLaw, Measure.map_apply .of_discrete (measurableSet_singleton _)]
  split_ifs with h
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_one.2 (List.length_pos_iff.2 h.1)
    rw [hk, ← geometricMeasure_two_inv_singleton]
    congr 1
    ext j
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    refine ⟨fun hj ↦ by simpa [hk] using congrArg List.length hj, ?_⟩
    rintro rfl
    rw [h.2]
    simp [hk]
  · convert measure_empty (μ := geometricMeasure _)
    refine Set.eq_empty_of_forall_notMem fun k hk ↦ h ?_
    obtain rfl := Set.mem_singleton_iff.1 hk
    simp

/-- The law `treeBranchLaw b` gives mass `1/2` to `[b 0]` and mass `0` to `[n]` for `n ≠ b 0`. -/
@[simp]
lemma treeBranchLaw_singleton_singleton (b : ℕ → ℕ) (n : ℕ) :
    treeBranchLaw b {[n]} = if b 0 = n then 2⁻¹ else 0 := by
  simp [treeBranchLaw_singleton, eq_comm]

/-- If the laws of `b` and `b'` are at distance less than `2^{-k-1}` in total variation, then `b`
and `b'` have the same values up to `k`. -/
lemma apply_eq_of_etvDist_treeBranchLaw_lt {b b' : ℕ → ℕ} {k : ℕ}
    (h : etvDist (treeBranchLaw b) (treeBranchLaw b') < 2⁻¹ ^ (k + 1)) {i : ℕ} (hi : i ≤ k) :
    b i = b' i := by
  by_contra hne
  have h1 := measure_le_add_etvDist (treeBranchLaw b) (treeBranchLaw b')
    (measurableSet_singleton (List.ofFn fun i : Fin (k + 1) ↦ b i))
  simp only [treeBranchLaw_singleton, List.length_ofFn] at h1
  rw [ite_eq_left (by simp), ite_eq_right, zero_add] at h1
  · exact h1.not_gt h
  · exact fun h2 ↦ hne (congrFun (List.ofFn_injective h2.2) ⟨i, Nat.lt_succ_of_le hi⟩)

/-! ### The null -/

/-- **The null of a sequence of trees** `T n` of finite sequences of natural numbers
[EVR26, Note 71, Theorem 12]. It contains the law `treeRootLaw` and, for every sequence `b` such
that `b 1, b 2, …` is an infinite branch of the tree `T (b 0)`, the law `treeBranchLaw b`. -/
noncomputable def treeNull (T : ℕ → tree ℕ) : Set (Measure (List ℕ)) :=
  insert treeRootLaw
    (treeBranchLaw '' {b | ∀ k, (List.ofFn fun i : Fin k ↦ b (i + 1)) ∈ T (b 0)})

variable {T : ℕ → tree ℕ} {P R : Measure (List ℕ)} {n : ℕ}

/-- The members of the null of `T` are `treeRootLaw` and the laws `treeBranchLaw b` of the sequences
`b` such that `b 1, b 2, …` is an infinite branch of `T (b 0)`. -/
lemma mem_treeNull_iff : P ∈ treeNull T ↔ P = treeRootLaw ∨
    ∃ b : ℕ → ℕ, (∀ k, (List.ofFn fun i : Fin k ↦ b (i + 1)) ∈ T (b 0)) ∧ treeBranchLaw b = P :=
  Iff.rfl

/-- The members of the null of a sequence of trees are probability measures. -/
lemma isProbabilityMeasure_of_mem_treeNull (hP : P ∈ treeNull T) : IsProbabilityMeasure P := by
  rcases mem_treeNull_iff.1 hP with rfl | ⟨b, -, rfl⟩ <;> infer_instance

/-- **The null of a sequence of trees is closed in total variation** [EVR26, Note 71, Theorem 12]: a
measure that is a limit in total variation of members of the null belongs to it. -/
theorem mem_treeNull_of_forall_exists_etvDist_lt
    (hR : ∀ ε > 0, ∃ P ∈ treeNull T, etvDist P R < ε) : R ∈ treeNull T := by
  have : IsProbabilityMeasure R := isProbabilityMeasure_of_forall_exists_etvDist_lt
    (fun P hP ↦ isProbabilityMeasure_of_mem_treeNull hP) hR
  by_cases h0 : etvDist treeRootLaw R = 0
  · exact mem_treeNull_iff.2 (.inl (etvDist_eq_zero_iff.1 h0).symm)
  -- a sequence of laws `treeBranchLaw (b k)` that converges fast to `R`
  have hR' (k : ℕ) : ∃ b : ℕ → ℕ, (∀ k, (List.ofFn fun i : Fin k ↦ b (i + 1)) ∈ T (b 0)) ∧
      etvDist (treeBranchLaw b) R < 2⁻¹ ^ (k + 2) := by
    obtain ⟨P, hP, hPR⟩ := hR (min (etvDist treeRootLaw R) (2⁻¹ ^ (k + 2)))
      (lt_min (pos_iff_ne_zero.2 h0) (ENNReal.pow_pos (by simp) _))
    rcases mem_treeNull_iff.1 hP with rfl | ⟨b, hb, rfl⟩
    · exact absurd (hPR.trans_le (min_le_left _ _)) (lt_irrefl _)
    · exact ⟨b, hb, hPR.trans_le (min_le_right _ _)⟩
  choose b hb hbR using hR'
  -- `b m` and the sequence `i ↦ b i i` have the same values up to `m`
  have hbi {i m : ℕ} (him : i ≤ m) : b m i = b i i := by
    refine (apply_eq_of_etvDist_treeBranchLaw_lt ?_ le_rfl).symm
    refine (etvDist_triangle _ R _).trans_lt ?_
    have h2 : (2⁻¹ : ℝ≥0∞) ^ (i + 1) = 2⁻¹ ^ (i + 2) + 2⁻¹ ^ (i + 2) := by
      rw [pow_succ _ (i + 1), ← mul_add, ENNReal.inv_two_add_inv_two, mul_one]
    rw [etvDist_comm R, h2]
    exact ENNReal.add_lt_add (hbR i)
      ((hbR m).trans_le (pow_le_pow_of_le_one (by simp) (by simp) (by lia)))
  refine mem_treeNull_iff.2 (.inr ⟨fun i ↦ b i i, fun k ↦ ?_, ?_⟩)
  · have h := hb k k
    rwa [hbi k.zero_le, funext fun i : Fin k ↦ hbi i.isLt] at h
  -- the masses of `treeBranchLaw (b m)` tend to those of `R`, and are eventually constant
  have hlim : Tendsto (fun m ↦ etvDist (treeBranchLaw (b m)) R) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 2⁻¹) (by simp)).comp
        (tendsto_add_atTop_nat 2)) (fun _ ↦ zero_le) fun m ↦ (hbR m).le
  refine Measure.ext_of_singleton fun s ↦ tendsto_nhds_unique (tendsto_const_nhds.congr' ?_)
    (tendsto_measure_of_tendsto_etvDist hlim (measurableSet_singleton s))
  filter_upwards [eventually_ge_atTop s.length] with m hm
  rw [treeBranchLaw_singleton, treeBranchLaw_singleton,
    funext fun i : Fin s.length ↦ hbi (i.isLt.le.trans hm)]

/-! ### The bipolar rate at the point masses -/

/-- If the largest mass of `[n]` under the null is `2^{-m}`, the bipolar rate at the point mass at
`[n]` is `m log 2`. -/
private lemma bipolarRate_dirac_treeNull_of_iSup_eq {m : ℕ}
    (h : ⨆ P ∈ treeNull T, P {[n]} = 2⁻¹ ^ m) :
    bipolarRate (Measure.dirac [n]) (treeNull T) = ((m * Real.log 2 : ℝ) : EReal) := by
  rw [bipolarRate_dirac _ fun P hP ↦
    have := isProbabilityMeasure_of_mem_treeNull hP; inferInstance, h]
  rw [← ENNReal.inv_pow, inv_inv, ENNReal.log_pow,
    ENNReal.log_pos_real two_ne_zero ENNReal.ofNat_ne_top]
  norm_cast

/-- **The bipolar rate at the point mass at `[n]`, for a well-founded tree** `T n`, is
`(n + 2) log 2` [EVR26, Note 71, Theorem 12]. -/
theorem bipolarRate_dirac_treeNull_of_isWellFounded (h : Tree.IsWellFounded (T n)) :
    bipolarRate (Measure.dirac [n]) (treeNull T) = (((n + 2) * Real.log 2 : ℝ) : EReal) := by
  rw [bipolarRate_dirac_treeNull_of_iSup_eq (m := n + 2), Nat.cast_add, Nat.cast_two]
  refine le_antisymm (iSup₂_le fun P hP ↦ ?_) (le_iSup₂_of_le treeRootLaw
    (mem_treeNull_iff.2 (.inl rfl)) (treeRootLaw_singleton_singleton n).ge)
  rcases mem_treeNull_iff.1 hP with rfl | ⟨b, hb, rfl⟩
  · exact (treeRootLaw_singleton_singleton n).le
  · have hbn : b 0 ≠ n := by
      rintro rfl
      exact Tree.not_isWellFounded_iff.2 ⟨fun i ↦ b (i + 1), hb⟩ h
    simp [hbn]

/-- **The bipolar rate at the point mass at `[n]`, for a tree `T n` with an infinite branch**, that
is, a tree that is not well-founded, is `log 2` [EVR26, Note 71, Theorem 12]. -/
theorem bipolarRate_dirac_treeNull_of_not_isWellFounded (h : ¬ Tree.IsWellFounded (T n)) :
    bipolarRate (Measure.dirac [n]) (treeNull T) = (Real.log 2 : EReal) := by
  obtain ⟨b, hb⟩ := Tree.not_isWellFounded_iff.1 h
  rw [bipolarRate_dirac_treeNull_of_iSup_eq (m := 1), Nat.cast_one, one_mul]
  refine le_antisymm (iSup₂_le fun P hP ↦ ?_) ?_
  · rcases mem_treeNull_iff.1 hP with rfl | ⟨b, -, rfl⟩
    · rw [treeRootLaw_singleton_singleton]
      exact pow_le_pow_of_le_one (by simp) (by simp) (by lia)
    · rw [treeBranchLaw_singleton_singleton]
      split_ifs <;> simp
  · -- the law of the sequence `n, b 0, b 1, …`
    refine le_iSup₂_of_le (treeBranchLaw fun i ↦ i.casesOn n b)
      (mem_treeNull_iff.2 (.inr ⟨_, hb, rfl⟩)) ?_
    simp

/-! ### Computability -/

/-- **The growth rates decide which trees have an infinite branch** [EVR26, Note 71, Theorem 12]. If
`F` is a hyperarithmetical function with values in `[0, ∞]` such that, for every `n`,
`(1/t) log F (n, t)` tends to the bipolar rate at the point mass at `[n]`, then the set of the `n`
such that `T n` has an infinite branch, that is, is not well-founded, is hyperarithmetical. -/
theorem isHyperarithmetical_not_isWellFounded_of_tendsto_log_div {F : ℕ × ℕ → ℝ≥0∞}
    (hF : IsHyperarithmeticalENNReal F)
    (hlim : ∀ n, Tendsto (fun t : ℕ ↦ ENNReal.log (F (n, t)) / (t : EReal)) atTop
      (𝓝 (bipolarRate (Measure.dirac [n]) (treeNull T)))) :
    IsHyperarithmetical fun n ↦ ¬ Tree.IsWellFounded (T n) := by
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine hF.isHyperarithmetical_of_tendsto_log_div hlim (r₁ := (Real.log 2 : ℝ))
    (r₂ := (2 * Real.log 2 : ℝ)) (EReal.coe_lt_coe_iff.2 (by linarith))
    (fun n hn ↦ (bipolarRate_dirac_treeNull_of_not_isWellFounded hn).le) fun n hn ↦ ?_
  rw [bipolarRate_dirac_treeNull_of_isWellFounded (not_not.1 hn), EReal.coe_le_coe_iff]
  gcongr
  simp

/-- **No process that attains the bipolar rate can be computed** [EVR26, Note 71, Theorem 12]. There
is a computable sequence of trees `T` for which no process `E` that attains the bipolar rate of the
null `treeNull T` at the point masses at the letters `[n]` has hyperarithmetical values
`E t ([n], [n], …)`, as a function of `(n, t)`. -/
theorem exists_tree_forall_attainsBipolarRate_not_isHyperarithmeticalENNReal :
    ∃ T : ℕ → tree ℕ, ComputablePred (fun x : ℕ × List ℕ ↦ x.2 ∈ T x.1) ∧
      ∀ E : ℕ → (ℕ → List ℕ) → ℝ≥0∞,
        AttainsBipolarRate E (treeNull T) (Set.range fun n : ℕ ↦ Measure.dirac [n]) →
          ¬ IsHyperarithmeticalENNReal fun x : ℕ × ℕ ↦ E x.2 fun _ ↦ [x.1] := by
  obtain ⟨T, hT, hT'⟩ := exists_tree_not_isHyperarithmetical
  exact ⟨T, hT, fun E hE h ↦ hT' <| isHyperarithmetical_not_isWellFounded_of_tendsto_log_div h
    fun n ↦ hE.tendsto_dirac ⟨n, rfl⟩⟩

end ProbabilityTheory
