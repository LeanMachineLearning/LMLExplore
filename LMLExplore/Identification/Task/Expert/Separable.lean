/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Identification.Task.Expert.Basic
public import LMLExplore.MeasureTheory.Measure.TotalVariation.Separable
import LMLExplore.Identification.Task.Expert.Countable
import LMLExplore.MeasureTheory.Measure.TotalVariation.Basic
import LMLExplore.MeasureTheory.Measure.TotalVariation.Pi

/-!
# Experts that determine `D*` at the models separable in total variation

For an identification task, write `D*(θ, ¬i)` for the rate of the designs of the laws of the arms
at the model `θ` against the laws of the arms at the alternatives to the answer `i`. Let `M'` be a
set of models and `D` a countable set of instances `κ : α → Measure 𝓨` such that every model of
`M'` has, for every `ε > 0`, a member of `D` whose laws are all within `ε` of its laws of the arms
for the total variation distance `etvDist`. Then one sequence of experts determines `D*` at every
model of `M'`, for every answer (`LMLExplore.Identification.IdentTask.DeterminesDesignRate`), on
any observation space and with no domination. This is the argument of [Ram26, Proposition 3.25(a)]
for one stream, written for experts.

The mean of a function `f` of the tables of a design `n`, bounded by `c`, is continuous in total
variation: the tables of `n` under two instances `μ` and `ν` of probability measures are at
distance at most `∑ a, n a * etvDist (μ a) (ν a)`, so the means of `f` differ by at most `c`
times that distance (`MeasureTheory.norm_integral_sub_integral_le_mul_tvDist`). For an answer `i`,
a centre `κ ∈ D`, a rational radius `r`, a design `n ≠ 0` and a rational level `q`, keep one expert
`(i, n, f)` whose mean `∫ f dθ'^(n)` exceeds `q` at every model `θ'` whose laws are within `r` of
`κ`, when there is one. These countably many experts form a sequence of experts. At a model `θ` of
`M'`, every rational `q` below the value of a design `n` at `θ` is below the mean at `θ` of an
expert `(i, n, f)`, and that mean stays above `q` on a neighbourhood of `θ` in total variation,
which contains the ball of radius `r` around some `κ ∈ D` that contains `θ`: the expert kept for
that ball has a mean above `q` at `θ`.

When for every arm the laws of the arm at the models of `M'` form a set separable in total
variation (`MeasureTheory.IsTVSeparable`), the instances whose laws are members of countable dense
subsets of these sets form such a set `D`.

## Main statements

In the namespace `LMLExplore.Identification`:

* `IdentTask.exists_isExpert_determinesDesignRate_of_forall_exists_etvDist_lt`: one sequence of
  experts determines `D*` at every model of `M'`, for every answer, when a countable set of
  instances is dense in the laws of the arms at the models of `M'`.
* `IdentTask.exists_isExpert_determinesDesignRate_of_isTVSeparable`: the same when the laws of
  each arm at the models of `M'` form a set separable in total variation.

## Implementation notes

The statements and proofs are adapted from `EValuesResearch/Results/DesignExpertsSeparable.lean`
(commit `ac37ef5`) in the paper project `RemyDegenne/evalues_research` [EVR26], rewritten on the
API of LMLExplore, with `etvDist` in place of the real distance `tvDist`.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 55 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace LMLExplore.Identification.IdentTask

variable {α Θ ℐ 𝓨 : Type*} [Fintype α] {mα : MeasurableSpace α} {m𝓨 : MeasurableSpace 𝓨}
  (task : IdentTask α Θ ℐ 𝓨)

/-- The tables of the design `n` under two instances of probability measures `μ` and `ν` are at
total variation distance at most `∑ a, n a * etvDist (μ a) (ν a)`. -/
private lemma etvDist_designLaw_le (μ ν : α → Measure 𝓨) [∀ a, IsProbabilityMeasure (μ a)]
    [∀ a, IsProbabilityMeasure (ν a)] (n : α → ℕ) :
    etvDist (designLaw μ n) (designLaw ν n) ≤ ∑ a, n a * etvDist (μ a) (ν a) := by
  rw [designLaw_def, designLaw_def]
  refine (etvDist_pi_le_sum _ _).trans_eq ?_
  rw [Fintype.sum_sigma]
  simp

/-- **Experts for the models separable in total variation** [Ram26, Proposition 3.25(a), for one
stream]. Let `M'` be a set of models and `D` a countable set of instances such that every model
`θ ∈ M'` has, for every `ε > 0`, some `κ ∈ D` with `etvDist (task.ν θ a) (κ a) < ε` for every
arm `a`. Some sequence of experts determines `D*` at every model of `M'`, admissible or not, for
every answer. The observation space is any measurable space, and the laws of the arms need not be
dominated. -/
theorem exists_isExpert_determinesDesignRate_of_forall_exists_etvDist_lt [Nonempty α]
    [Countable ℐ] [Nonempty ℐ] {M' : Set Θ} {D : Set (α → Measure 𝓨)} (hD : D.Countable)
    (hdense : ∀ θ ∈ M', ∀ ε > 0, ∃ κ ∈ D, ∀ a, etvDist (task.ν θ a) (κ a) < ε) :
    ∃ (j : ℕ → ℐ) (S : ℕ → α → ℕ) (g : (e : ℕ) → ((Σ a, Fin (S e a)) → 𝓨) → ℝ),
      (∀ e, task.IsExpert (j e) (S e) (g e)) ∧
        ∀ θ ∈ M', ∀ i, task.DeterminesDesignRate j S g θ i := by
  have : Countable D := hD.to_subtype
  -- `f` is good for a centre `κ`, a radius `r` and a level `q` when its mean exceeds `q` at every
  -- model whose laws of the arms are within `r` of `κ`
  let Good (κ : α → Measure 𝓨) (r : ℚ) (n : α → ℕ) (q : ℚ) (f : ((Σ a, Fin (n a)) → 𝓨) → ℝ) :
      Prop := ∀ θ', (∀ a, etvDist (task.ν θ' a) (κ a) < ENNReal.ofReal r) →
        (q : ℝ) < ∫ y, f y ∂designLaw (fun a ↦ task.ν θ' a) n
  -- for an answer `i`, a centre, a radius, a design `n ≠ 0` and a level, a good expert `(i, n, f)`
  -- when there is one
  have key (i : ℐ) (κ : α → Measure 𝓨) (r : ℚ) (n : α → ℕ) (hn : n ≠ 0) (q : ℚ) :
      ∃ f, task.IsExpert i n f ∧
        ((∃ f', task.IsExpert i n f' ∧ Good κ r n q f') → Good κ r n q f) := by
    by_cases h : ∃ f', task.IsExpert i n f' ∧ Good κ r n q f'
    · obtain ⟨f, hf, hfq⟩ := h
      exact ⟨f, hf, fun _ ↦ hfq⟩
    · exact ⟨0, task.isExpert_zero i hn, fun h' ↦ absurd h' h⟩
  choose G hG hGq using key
  obtain ⟨j, S, g, hg, hrange⟩ := exists_isExpert_range_eq_insert (Classical.arbitrary ℐ)
    (fun k : ℐ × D × ℚ × {n : α → ℕ // n ≠ 0} × ℚ ↦
      hG k.1 k.2.1.val k.2.2.1 k.2.2.2.1.val k.2.2.2.1.property k.2.2.2.2)
  refine ⟨j, S, g, hg, fun θ hθ i ↦ (task.determinesDesignRate_iff_forall_lt hg).2 fun t ht ↦ ?_⟩
  -- a design `n ≠ 0` and a rational `q` above `t |n|` and below the value of `n`
  obtain ⟨n, hn, htn⟩ := (lt_designRate_iff fun ν hν a ↦
    have := task.isProbabilityMeasure_of_mem_image _ ν hν a; prob_le_one).1 ht
  obtain ⟨q, htq, hq⟩ := EReal.lt_iff_exists_rat_btwn.1 htn
  -- an expert `(i, n, f)`, bounded by `c ≥ 0`, whose mean at `θ` exceeds `q`
  obtain ⟨f, hf, hfq⟩ := task.exists_isExpert_lt_integral_of_lt_designValue hn hq
  obtain ⟨c, hc⟩ := hf.bounded
  have hc' (y : (Σ a, Fin (n a)) → 𝓨) : ‖f y‖ ≤ max c 0 := (hc y).trans (le_max_left _ _)
  have hN : (0 : ℝ) < (∑ a, n a : ℕ) := by exact_mod_cast Fintype.sum_pos (pos_iff_ne_zero.2 hn)
  -- a radius `r` small enough for the mean of `f` to stay above `q` within `2 r` of `θ`
  obtain ⟨r, hr0, hr⟩ := exists_rat_btwn (show (0 : ℝ) <
      (∫ y, f y ∂designLaw (fun a ↦ task.ν θ a) n - q) / (2 * (max c 0 * (∑ a, n a : ℕ) + 1)) by
    have := sub_pos.2 hfq
    positivity)
  rw [lt_div_iff₀ (by positivity)] at hr
  obtain ⟨κ, hκD, hκ⟩ := hdense θ hθ (ENNReal.ofReal r) (ENNReal.ofReal_pos.2 hr0)
  have hgood : Good κ r n q f := by
    intro θ' hθ'
    -- the laws of the arms at `θ'` are within `2 r` of those at `θ`
    have hclose (a : α) : etvDist (task.ν θ' a) (task.ν θ a) ≤ ENNReal.ofReal (2 * r) := by
      calc etvDist (task.ν θ' a) (task.ν θ a)
          ≤ etvDist (task.ν θ' a) (κ a) + etvDist (κ a) (task.ν θ a) := etvDist_triangle _ _ _
        _ ≤ ENNReal.ofReal r + ENNReal.ofReal r := by
          rw [etvDist_comm (κ a)]
          exact add_le_add (hθ' a).le (hκ a).le
        _ = ENNReal.ofReal (2 * r) := by rw [← ENNReal.ofReal_add hr0.le hr0.le, two_mul]
    -- so the tables of `n` at `θ'` and at `θ` are within `2 r |n|`
    have htv : tvDist (designLaw (fun a ↦ task.ν θ' a) n) (designLaw (fun a ↦ task.ν θ a) n) ≤
        (∑ a, n a : ℕ) * (2 * r) := by
      refine ENNReal.toReal_le_of_le_ofReal (by positivity)
        ((etvDist_designLaw_le _ _ n).trans ?_)
      calc ∑ a, (n a : ℝ≥0∞) * etvDist (task.ν θ' a) (task.ν θ a)
          ≤ ∑ a, (n a : ℝ≥0∞) * ENNReal.ofReal (2 * r) := by
            gcongr with a
            exact hclose a
        _ = ENNReal.ofReal ((∑ a, n a : ℕ) * (2 * r)) := by
          rw [← Finset.sum_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
            Nat.cast_sum]
    -- and the means of `f` at `θ'` and at `θ` differ by at most `2 r |n| max c 0`
    have habs := norm_integral_sub_integral_le_mul_tvDist (μ := designLaw (fun a ↦ task.ν θ' a) n)
      (ν := designLaw (fun a ↦ task.ν θ a) n) hf.measurable.aestronglyMeasurable
      hf.measurable.aestronglyMeasurable (ae_of_all _ hc') (ae_of_all _ hc')
    rw [Real.norm_eq_abs] at habs
    have hlow := (abs_le.1 (habs.trans (mul_le_mul_of_nonneg_left htv (le_max_right _ _)))).1
    linarith
  obtain ⟨e, hje, he⟩ := exists_eq_expertValue_of_range_eq_insert hrange
    ((i, ⟨κ, hκD⟩, r, ⟨n, hn⟩, q) : ℐ × D × ℚ × {n : α → ℕ // n ≠ 0} × ℚ)
  refine ⟨e, hje, ?_⟩
  rw [he, expertValue_def, lt_div_iff₀ hN, mul_comm]
  exact_mod_cast (EReal.coe_lt_coe_iff.1 htq).trans (hGq i κ r n hn q ⟨f, hf, hgood⟩ θ hκ)

/-- **Experts for the models whose laws are separable in total variation** [Ram26,
Proposition 3.25(a), for one stream]. Let `M'` be a set of models such that, for every arm `a`,
the laws of the arm `a` at the models of `M'` form a set separable in total variation. Some
sequence of experts determines `D*` at every model of `M'`, admissible or not, for every
answer. -/
theorem exists_isExpert_determinesDesignRate_of_isTVSeparable [Nonempty α] [Countable ℐ]
    [Nonempty ℐ] {M' : Set Θ} (hM' : ∀ a, IsTVSeparable ((fun θ ↦ task.ν θ a) '' M')) :
    ∃ (j : ℕ → ℐ) (S : ℕ → α → ℕ) (g : (e : ℕ) → ((Σ a, Fin (S e a)) → 𝓨) → ℝ),
      (∀ e, task.IsExpert (j e) (S e) (g e)) ∧
        ∀ θ ∈ M', ∀ i, task.DeterminesDesignRate j S g θ i := by
  -- the instances whose laws are members of countable dense subsets, one for each arm
  choose C _ hC hdense using fun a ↦ isTVSeparable_iff.1 (hM' a)
  refine task.exists_isExpert_determinesDesignRate_of_forall_exists_etvDist_lt
    (Set.countable_univ_pi hC) fun θ hθ ε hε ↦ ?_
  choose κ hκC hκ using fun a ↦ hdense a (task.ν θ a) ⟨θ, hθ, rfl⟩ ε hε
  exact ⟨κ, fun a _ ↦ hκC a, hκ⟩

end LMLExplore.Identification.IdentTask
