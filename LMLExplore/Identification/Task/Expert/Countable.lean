/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Identification.Task.Expert.Basic
import LMLExplore.EValues.EVariable

/-!
# Experts that determine `D*` at countably many models

For an identification task, write `D*(θ, ¬i)` for the rate of the designs of the laws of the arms
at the model `θ` against the laws of the arms at the alternatives to the answer `i`. For every
countable set of pairs `(θ, i)` of a model and an answer, some sequence of experts determines `D*`
at `θ` for `i` for every pair of the set
(`LMLExplore.Identification.IdentTask.DeterminesDesignRate`), with no condition on the observation
space and no domination [EVR26, Note 55, Section 2]. `D*` is
the supremum over the designs `n` of the value of `n` per observation, and in the value of each
design bounded e-variables suffice: if `q` is below the value of the design `n ≠ 0` at `θ` against
the alternatives to `i`, some expert `(i, n, g)` has `q < ∫ g dθ^(n)`, the truncated logarithm of
the mixture of an e-variable with the constant `1`
(`ProbabilityTheory.IsEVar.exists_bounded_lt_integral_of_lt_eintegral_log`). Taking one such
expert for each pair, each design and each rational `q` gives countably many experts, a sequence
of experts by `LMLExplore.Identification.IdentTask.exists_isExpert_range_eq_insert`.

## Main statements

* `LMLExplore.Identification.IdentTask.exists_isExpert_lt_integral_of_lt_designValue`: bounded
  e-variables suffice in the value of a design.
* `IdentTask.exists_isExpert_determinesDesignRate_of_forall_lt_designValue`, in the namespace
  `LMLExplore.Identification`: one sequence of experts determines `D*` at the pairs of a set `T`
  when a countable family of experts beats every rational level below the value of every design
  at the pairs of `T`.
* `LMLExplore.Identification.IdentTask.exists_isExpert_determinesDesignRate_of_countable`: one
  sequence of experts determines `D*` at the pairs of a countable set.
* `LMLExplore.Identification.IdentTask.exists_isExpert_determinesDesignRate`: one sequence of
  experts determines `D*` at one model for one answer.
* `LMLExplore.Identification.IdentTask.exists_isExpert_expertValue_eq`: every real below
  `D*(θ, ¬i)` is the value at `θ` of an expert of the answer `i`.

## Implementation notes

The statements and proofs are adapted from `EValuesResearch/Results/DesignExpertsExist.lean`
(commit `cb8238f`) in the paper project `RemyDegenne/evalues_research`, rewritten on the API of
LMLExplore.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 55 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 55, *Classes that are not dominated: attaining the rate and `D*`
  with one procedure*, Section 2, "For a single instance, and for countable sets".
-/

public section

open MeasureTheory ProbabilityTheory

namespace LMLExplore.Identification.IdentTask

variable {α Θ ℐ 𝓨 : Type*} [Fintype α] {mα : MeasurableSpace α} {m𝓨 : MeasurableSpace 𝓨}
  (task : IdentTask α Θ ℐ 𝓨)

/-- **Bounded e-variables suffice in the value of a design** [EVR26, Note 55, Section 2]. If `q`
is below the value of a design `n ≠ 0` at the model `θ` against the alternatives to the answer
`i`, some expert `(i, n, g)` has mean `∫ g dθ^(n)` above `q`. -/
theorem exists_isExpert_lt_integral_of_lt_designValue {θ : Θ} {i : ℐ} {n : α → ℕ} (hn : n ≠ 0)
    {q : ℝ} (hq : (q : EReal) <
      designValue (fun a ↦ task.ν θ a) ((fun θ' a ↦ task.ν θ' a) '' task.alt i) n) :
    ∃ g, task.IsExpert i n g ∧ q < ∫ y, g y ∂designLaw (fun a ↦ task.ν θ a) n := by
  rw [designValue_def, lt_maxEPower_iff] at hq
  obtain ⟨X, hX, hqX⟩ := hq
  obtain ⟨N, f, hfm, hfN, hfS, hfq⟩ := hX.exists_bounded_lt_integral_of_lt_eintegral_log _
    (task.designLaw_univ_le_one_of_mem_image _ n) hqX
  exact ⟨f, ⟨hn, hfm, ⟨N, hfN⟩, fun θ' hθ' ↦ hfS _ ⟨_, ⟨θ', hθ', rfl⟩, rfl⟩⟩, hfq⟩

/-- **Experts that beat every level below the value of a design** [EVR26, Note 55, Section 2].
Let `(jj k, SS k, gg k)` be a countable family of experts and `T` a set of pairs of a model and an
answer. If for every `(θ, i) ∈ T`, every design `n ≠ 0` and every rational `q` below the value of
`n` at `θ` against the alternatives to `i`, some expert `(i, n, gg k)` of the family has mean
`∫ gg k dθ^(n)` above `q`, then some sequence of experts determines `D*` at `θ` for `i` for every
`(θ, i) ∈ T`. -/
theorem exists_isExpert_determinesDesignRate_of_forall_lt_designValue [Nonempty α] [Nonempty ℐ]
    {ι : Type*} [Countable ι] {jj : ι → ℐ} {SS : ι → α → ℕ}
    {gg : (k : ι) → ((Σ a, Fin (SS k a)) → 𝓨) → ℝ} (hgg : ∀ k, task.IsExpert (jj k) (SS k) (gg k))
    {T : Set (Θ × ℐ)} (hT : ∀ p ∈ T, ∀ n ≠ 0, ∀ q : ℚ, ((q : ℝ) : EReal) <
      designValue (fun a ↦ task.ν p.1 a) ((fun θ' a ↦ task.ν θ' a) '' task.alt p.2) n →
        ∃ k, jj k = p.2 ∧ SS k = n ∧
          (q : ℝ) < ∫ y, gg k y ∂designLaw (fun a ↦ task.ν p.1 a) (SS k)) :
    ∃ (j : ℕ → ℐ) (S : ℕ → α → ℕ) (g : (e : ℕ) → ((Σ a, Fin (S e a)) → 𝓨) → ℝ),
      (∀ e, task.IsExpert (j e) (S e) (g e)) ∧
        ∀ p ∈ T, task.DeterminesDesignRate j S g p.1 p.2 := by
  obtain ⟨j, S, g, hg, hrange⟩ := exists_isExpert_range_eq_insert (Classical.arbitrary ℐ) hgg
  refine ⟨j, S, g, hg, fun p hp ↦ (task.determinesDesignRate_iff_forall_lt hg).2 fun t ht ↦ ?_⟩
  -- a design `n ≠ 0` and a rational `q` above `t |n|` and below the value of `n`
  obtain ⟨n, hn, htn⟩ := (lt_designRate_iff fun ν hν a ↦
    have := task.isProbabilityMeasure_of_mem_image _ ν hν a; prob_le_one).1 ht
  obtain ⟨q, htq, hq⟩ := EReal.lt_iff_exists_rat_btwn.1 htn
  obtain ⟨k, hjk, rfl, hk⟩ := hT p hp n hn q hq
  have hN : (0 : ℝ) < (∑ a, SS k a : ℕ) := by
    exact_mod_cast Fintype.sum_pos (pos_iff_ne_zero.2 hn)
  obtain ⟨e, hje, he⟩ := exists_eq_expertValue_of_range_eq_insert hrange k
  refine ⟨e, hje.trans hjk, ?_⟩
  rw [he, expertValue_def, lt_div_iff₀ hN, mul_comm]
  exact_mod_cast (EReal.coe_lt_coe_iff.1 htq).trans hk

/-- **Experts for countably many models** [EVR26, Note 55, Section 2]. For every countable set `T`
of pairs of a model and an answer, some sequence of experts determines `D*` at `θ` for `i` for
every `(θ, i) ∈ T`. The observation space is any measurable space, and the laws of the arms need
not be dominated. -/
theorem exists_isExpert_determinesDesignRate_of_countable [Nonempty α] [Nonempty ℐ]
    {T : Set (Θ × ℐ)} (hT : T.Countable) :
    ∃ (j : ℕ → ℐ) (S : ℕ → α → ℕ) (g : (e : ℕ) → ((Σ a, Fin (S e a)) → 𝓨) → ℝ),
      (∀ e, task.IsExpert (j e) (S e) (g e)) ∧
        ∀ p ∈ T, task.DeterminesDesignRate j S g p.1 p.2 := by
  have : Countable T := hT.to_subtype
  -- for each pair, each design `n ≠ 0` and each rational `q` below its value, an expert above `q`
  have key (p : Θ × ℐ) (n : α → ℕ) (hn : n ≠ 0) (q : ℚ) : ∃ f, task.IsExpert p.2 n f ∧
      (((q : ℝ) : EReal) <
          designValue (fun a ↦ task.ν p.1 a) ((fun θ' a ↦ task.ν θ' a) '' task.alt p.2) n →
        (q : ℝ) < ∫ y, f y ∂designLaw (fun a ↦ task.ν p.1 a) n) := by
    by_cases hq : ((q : ℝ) : EReal) <
      designValue (fun a ↦ task.ν p.1 a) ((fun θ' a ↦ task.ν θ' a) '' task.alt p.2) n
    · obtain ⟨f, hf, hfq⟩ := task.exists_isExpert_lt_integral_of_lt_designValue hn hq
      exact ⟨f, hf, fun _ ↦ hfq⟩
    · exact ⟨0, task.isExpert_zero _ hn, fun h ↦ absurd h hq⟩
  choose G hG hGq using key
  exact task.exists_isExpert_determinesDesignRate_of_forall_lt_designValue
    (fun k : T × {n : α → ℕ // n ≠ 0} × ℚ ↦ hG k.1.val k.2.1.val k.2.1.property k.2.2)
    fun p hp n hn q hq ↦ ⟨(⟨p, hp⟩, ⟨n, hn⟩, q), rfl, rfl, hGq _ _ _ _ hq⟩

/-- **Experts for one model** [EVR26, Note 55, Section 2]. For every model `θ` and every answer
`i`, some sequence of experts determines `D*` at `θ` for `i`. The observation space is any
measurable space. -/
theorem exists_isExpert_determinesDesignRate [Nonempty α] (θ : Θ) (i : ℐ) :
    ∃ (j : ℕ → ℐ) (S : ℕ → α → ℕ) (g : (e : ℕ) → ((Σ a, Fin (S e a)) → 𝓨) → ℝ),
      (∀ e, task.IsExpert (j e) (S e) (g e)) ∧ task.DeterminesDesignRate j S g θ i := by
  have : Nonempty ℐ := ⟨i⟩
  obtain ⟨j, S, g, hg, h⟩ :=
    task.exists_isExpert_determinesDesignRate_of_countable (Set.countable_singleton (θ, i))
  exact ⟨j, S, g, hg, h _ rfl⟩

/-- **Every value below `D*` is the value of an expert.** For every model `θ`, every answer `i` and
every real `t` below the rate `D*(θ, ¬i)` of the designs against the alternatives to `i`, some
expert of the answer `i` has the value `t` at `θ`. -/
theorem exists_isExpert_expertValue_eq [Nonempty α] {θ : Θ} {i : ℐ} {t : ℝ} (ht : (t : EReal) <
      designRate (fun a ↦ task.ν θ a) ((fun θ' a ↦ task.ν θ' a) '' task.alt i)) :
    ∃ (S : α → ℕ) (g : ((Σ a, Fin (S a)) → 𝓨) → ℝ),
      task.IsExpert i S g ∧ task.expertValue S g θ = t := by
  obtain ⟨j, S, g, hg, hdet⟩ := task.exists_isExpert_determinesDesignRate θ i
  obtain ⟨e, rfl, he⟩ := (determinesDesignRate_iff_forall_lt hg).1 hdet t ht
  -- subtract a constant from an expert of value above `t`
  have hN : (0 : ℝ) < (∑ a, S e a : ℕ) := by
    exact_mod_cast Fintype.sum_pos (pos_iff_ne_zero.2 (hg e).shape_ne_zero)
  refine ⟨S e, _, (hg e).sub_const (mul_nonneg hN.le (sub_nonneg.2 he.le)), ?_⟩
  rw [task.expertValue_sub_const ((hg e).integrable θ), mul_div_cancel_left₀ _ hN.ne',
    sub_sub_cancel]

end LMLExplore.Identification.IdentTask
