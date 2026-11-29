/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.Basic
public import LMLExplore.EValues.EProcess.Basic
public import LMLExplore.Probability.Process.Filtration
public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
public import Mathlib.Probability.Process.HittingTime
public import Mathlib.Probability.ProductMeasure
import LMLExplore.EValues.BipolarRate.AttainsRate
import LMLExplore.MeasureTheory.Integral.BoundedMeasurable
import LMLExplore.MeasureTheory.MeasurableSpace.CountablyGenerated
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# One e-process at the bipolar rate for every dominated alternative

Let `S₁` be a set of probability measures on a countably generated measurable space `𝓧` (the
null), and `ρ` an s-finite measure on `𝓧`. The observations are the coordinates of `ℕ → 𝓧`, with
the i.i.d. laws `Measure.infinitePi fun _ ↦ P` and the filtration `Filtration.piLT` of the
observations, whose time `n` has seen `n` observations. There is a single e-process `E` for the
i.i.d. null, nondecreasing in time, such
that for every probability measure `Q₁ ≪ ρ`, almost surely under the i.i.d. law of `Q₁`,
`(1/n) log (E n)` tends to the bipolar rate `bipolarRate Q₁ S₁` of Ram and Ramdas [RR26], the
optimal growth rate of e-processes against the i.i.d. null. No e-process grows faster
(`ProbabilityTheory.IsEProcess.ae_limsup_log_div_le_bipolarRate`), so this one is asymptotically
optimal against all the alternatives dominated by `ρ` at once: a countable family of laws, the
laws with a density with respect to a given σ-finite measure, or all laws on a countable space.
Nothing is assumed on the null beyond its members being probability measures.

The tests that threshold such an e-process are at the rate too. The first time `τ α` at which
it reaches `α⁻¹` is a sequential test of level `α`
(`ProbabilityTheory.IsEProcess.isLevelStoppingTime_hittingAfter`), and for every probability
measure `Q₁ ≪ ρ`, under the i.i.d. law of `Q₁`, `τ α / log (1/α)` tends to
`1 / bipolarRate Q₁ S₁` as `α → 0`, almost surely and in expectation. No sequential test of level
`α` makes fewer than `log (1/α) / bipolarRate Q₁ S₁` observations in expectation
(`ProbabilityTheory.toENNReal_log_inv_div_bipolarRate_le_lintegral`), so these tests are
first-order optimal at every alternative dominated by `ρ` at once. The limits are in `ℝ≥0∞`, with
`1 / 0 = ∞` and `1 / ∞ = 0`, so they hold also where the bipolar rate is `0` or `∞`.

The first step is a statement of its own: countably many bounded functions `g i` of blocks of
`len i` observations, each the logarithm of an e-variable for the `len i`-sample null, determine
the bipolar rate of every probability measure `Q ≪ ρ` as the supremum of their normalized means
`(∫ g i ∂Q ^ len i) / len i`. It holds for every null of measures of mass at most one.

## Main statements

* `ProbabilityTheory.exists_iSup_integral_div_eq_bipolarRate`: countably many bounded block bets
  whose normalized means have supremum the bipolar rate of every alternative `Q ≪ ρ`.
* `ProbabilityTheory.exists_isEProcess_ae_tendsto_log_div_bipolarRate`: one nondecreasing
  e-process for the i.i.d. null grows at the bipolar rate of every alternative `Q₁ ≪ ρ`, almost
  surely.
* `ProbabilityTheory.exists_isEProcess_tendsto_hittingAfter_div_log`: one nondecreasing e-process
  for the i.i.d. null whose tests `τ α` have `τ α / log (1/α)` tending to `1 / bipolarRate Q₁ S₁`,
  almost surely and in expectation, for every alternative `Q₁ ≪ ρ`.

## Implementation notes

The growth and the tests share the first step.

* **A countable family that determines the bipolar rate.** For `m` observations and `N : ℕ`,
  consider the measurable functions `f` of `m` observations with `|f| ≤ N` and
  `∫ exp f ∂P ^ m ≤ 1` for every `P ∈ S₁`: the logarithms of bounded e-variables. A sequence of
  them that is dense in `L¹` of the finite measure `ρ.toFinite ^ m`, which is separable since `𝓧`
  is countably generated, approximates the mean under `Q₁ ^ m` of each of them, for every
  `Q₁ ≪ ρ`, by dominated convergence. Mixing an e-variable with a constant and truncating its
  logarithm shows that these means determine the bipolar rate: for every `t < bipolarRate Q₁ S₁`,
  one member `g` of the countable family, on `m` observations, has `t m < ∫ g ∂Q₁ ^ m`.
  Conversely `∫ g ∂Q₁ ^ m` is the expected logarithm of the e-variable `exp g`, at most
  `maxLogGrowth Q₁ S₁ m`, so the supremum of the normalized means is the bipolar rate
  (`ProbabilityTheory.exists_iSup_integral_div_eq_bipolarRate`).
* **The growth and the tests.** The time mixture built from such a family in
  `ProbabilityTheory.exists_isEProcess_attainsBipolarRate_of_le_iSup` attains the rate on the
  class of the probability measures `Q₁ ≪ ρ`, and its tests are at the rate on that class
  (`ProbabilityTheory.exists_isEProcess_tendsto_hittingAfter_div_log_of_le_iSup`).

The statements on the e-process are the theorem of [EVR26, Note 13]
(`results/13-universal-eprocess.md` there), which states the limits of the tests when
`0 < bipolarRate Q₁ S₁ < ∞`. The note builds the e-process from the running maxima of the block
products, passed through an adjuster, and Ville's inequality; the proofs here use the time
mixture instead, which needs neither. The statement of the growth is adapted from
`EValuesResearch/Results/UniversalEProcess.lean` (commit `a1002bc`) in the paper project
`RemyDegenne/evalues_research`, rewritten on the API of LMLExplore. The statement of the
first step, with the supremum and for nulls of measures of mass at most one, and the statement of
the tests, are adapted from `EValuesResearch/Results/UniversalTests.lean` (commit `83205cb`) in
the same project, rewritten on the API of LMLExplore.

## References

* [RR26] A. Ram and A. Ramdas, *The optimal betting wealth growth rate*, arXiv:2604.25280v1.
* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 34 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 13, *One e-process at the bipolar rate for every dominated
  alternative*, Theorem and the first step of its proof.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {S₁ : Set (Measure 𝓧)}

/-! ### A countable family of bounded log-e-variables that determines the bipolar rate -/

/-- The logarithms of the `m`-sample e-variables for the i.i.d. laws of `S₁` that are bounded by
`N` in absolute value. -/
private def boundedLogEVarSet (S₁ : Set (Measure 𝓧)) (m N : ℕ) : Set ((Fin m → 𝓧) → ℝ) :=
  {f | Measurable f ∧ (∀ x, |f x| ≤ N) ∧
    ∀ P ∈ S₁, ∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂Measure.pi (fun _ : Fin m ↦ P) ≤ 1}

/-- The constant `0` is the logarithm of the e-variable `1`. -/
private lemma zero_mem_boundedLogEVarSet (hS₁ : ∀ P ∈ S₁, P Set.univ ≤ 1) (m N : ℕ) :
    (0 : (Fin m → 𝓧) → ℝ) ∈ boundedLogEVarSet S₁ m N := by
  refine ⟨measurable_const, fun _ ↦ by simp, fun P hP ↦ ?_⟩
  simpa using measure_univ_le_one_of_mem_sampleNull hS₁ m _ (pi_mem_sampleNull hP)

/-- **A countable dense family.** On a countably generated space, for an s-finite `ρ`, a sequence
in `boundedLogEVarSet S₁ m N` approximates the mean under `Q ^ m` of every member, for every
probability measure `Q ≪ ρ`. It is dense in `L¹` of the finite measure `ρ.toFinite ^ m`, which is
separable. -/
private lemma exists_seq_boundedLogEVarSet [MeasurableSpace.CountablyGenerated 𝓧]
    (hS₁ : ∀ P ∈ S₁, P Set.univ ≤ 1) (ρ : Measure 𝓧) [SFinite ρ] (m N : ℕ) :
    ∃ u : ℕ → (Fin m → 𝓧) → ℝ, (∀ j, u j ∈ boundedLogEVarSet S₁ m N) ∧
      ∀ Q : Measure 𝓧, IsProbabilityMeasure Q → Q ≪ ρ →
        ∀ f ∈ boundedLogEVarSet S₁ m N, ∀ c : ℝ, c < ∫ x, f x ∂Measure.pi (fun _ : Fin m ↦ Q) →
          ∃ j, c < ∫ x, u j x ∂Measure.pi (fun _ : Fin m ↦ Q) := by
  set ν := Measure.pi (fun _ : Fin m ↦ ρ.toFinite)
  set T := boundedLogEVarSet S₁ m N
  set A : Set (Lp ℝ 1 ν) := {v | ∃ f ∈ T, (v : (Fin m → 𝓧) → ℝ) =ᵐ[ν] f}
  have hA : Nonempty A := ⟨⟨0, 0, zero_mem_boundedLogEVarSet hS₁ m N, Lp.coeFn_zero _ _ _⟩⟩
  have : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  obtain ⟨v, hv⟩ := TopologicalSpace.exists_dense_seq A
  choose u hu hvu using fun j ↦ (v j).property
  refine ⟨u, hu, fun Q hQ hQρ f hf c hc ↦ ?_⟩
  have hfm : MemLp f 1 ν := MemLp.of_bound hf.1.aestronglyMeasurable N
    (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hf.2.1 x)
  set a : A := ⟨hfm.toLp f, f, hf, hfm.coeFn_toLp⟩
  choose js hjs using fun l : ℕ ↦ hv.exists_dist_lt a (Nat.one_div_pos_of_nat (n := l))
  have hlim : Tendsto (fun l ↦ ((v (js l) : A) : Lp ℝ 1 ν)) atTop (𝓝 (a : Lp ℝ 1 ν)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun l ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [dist_comm, ← Subtype.dist_eq]
    exact (hjs l).le
  obtain ⟨ns, -, hns⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  have hae : ∀ᵐ x ∂ν, Tendsto (fun i ↦ u (js (ns i)) x) atTop (𝓝 (f x)) := by
    filter_upwards [hns, ae_all_iff.2 hvu, hfm.coeFn_toLp] with x hx hxu hxf
    simp only [a] at hx
    rw [hxf] at hx
    simpa only [hxu] using hx
  have hac : Measure.pi (fun _ : Fin m ↦ Q) ≪ ν :=
    Measure.AbsolutelyContinuous.pi fun _ ↦ hQρ.trans (absolutelyContinuous_toFinite ρ)
  have hint := tendsto_integral_of_dominated_convergence (μ := Measure.pi fun _ : Fin m ↦ Q)
    (fun _ ↦ (N : ℝ)) (fun i ↦ (hu _).1.aestronglyMeasurable) (integrable_const _)
    (fun i ↦ ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using (hu _).2.1 x)
    (hac.ae_le hae)
  obtain ⟨i, hi⟩ := (hint.eventually (lt_mem_nhds hc)).exists
  exact ⟨_, hi⟩

/-- **Truncation.** If an `m`-sample e-variable has expected logarithm larger than `c` under
`Q ^ m`, so has a member of `boundedLogEVarSet S₁ m N` for some `N`, by
`IsEVar.exists_bounded_lt_integral_of_lt_eintegral_log`. -/
private lemma exists_mem_boundedLogEVarSet_lt_integral (Q : Measure 𝓧) [IsProbabilityMeasure Q]
    (hS₁ : ∀ P ∈ S₁, P Set.univ ≤ 1) {m : ℕ}
    {E : (Fin m → 𝓧) → ℝ≥0∞} (hE : IsEVar E (sampleNull S₁ m))
    {c : ℝ} (hc : (c : EReal) < ∫ᵉ x, ENNReal.log (E x) ∂Measure.pi (fun _ : Fin m ↦ Q)) :
    ∃ N : ℕ, ∃ f ∈ boundedLogEVarSet S₁ m N, c < ∫ x, f x ∂Measure.pi (fun _ : Fin m ↦ Q) := by
  obtain ⟨N, f, hfm, hfN, hfP, hcf⟩ := hE.exists_bounded_lt_integral_of_lt_eintegral_log _
    (measure_univ_le_one_of_mem_sampleNull hS₁ m) hc
  exact ⟨⌈N⌉₊, f, ⟨hfm, fun x ↦ (hfN x).trans (Nat.le_ceil N),
    fun P hP ↦ hfP _ (pi_mem_sampleNull hP)⟩, hcf⟩

/-- An exponent below the bipolar rate is beaten by the expected logarithm of an e-variable of
some number of observations. -/
private lemma exists_isEVar_lt_eintegral_of_lt_bipolarRate {Q : Measure 𝓧} {t : ℝ}
    (ht : (t : EReal) < bipolarRate Q S₁) :
    ∃ m : ℕ, ∃ E : (Fin (m + 1) → 𝓧) → ℝ≥0∞,
      IsEVar E (sampleNull S₁ (m + 1)) ∧
      ((t * (m + 1) : ℝ) : EReal) <
        ∫ᵉ x, ENNReal.log (E x) ∂Measure.pi (fun _ : Fin (m + 1) ↦ Q) := by
  rw [bipolarRate_def] at ht
  obtain ⟨m, hm⟩ := lt_iSup_iff.1 ht
  have hm0 : (0 : EReal) < ((m + 1 : ℕ) : EReal) := by exact_mod_cast Nat.succ_pos m
  rw [EReal.lt_div_iff hm0 (EReal.natCast_ne_top _)] at hm
  rw [maxLogGrowth_def] at hm
  obtain ⟨E, hEv, hE'⟩ := lt_maxEPower_iff.1 hm
  refine ⟨m, E, hEv, ?_⟩
  have h1 : ((t * (m + 1) : ℝ) : EReal) = (t : EReal) * ((m + 1 : ℕ) : EReal) := by
    rw [EReal.coe_mul]
    norm_cast
  rw [h1]
  exact hE'

/-- **Block bets that determine the bipolar rate.** On a countably generated space, for a null
`S₁` of measures of mass at most one and an s-finite measure `ρ`, there are bounded measurable
functions `g i` of blocks of `len i ≥ 1` observations, with `∫ exp (g i) ∂P ^ len i ≤ 1` for every
`P ∈ S₁` (that is, `exp (g i)` is an e-variable for the `len i`-sample null), such that for every
probability measure `Q ≪ ρ` the supremum over `i` of the normalized means
`(∫ g i ∂Q ^ len i) / len i` is the bipolar rate `bipolarRate Q S₁`. Each normalized mean is at
most the rate by the definition of `maxLogGrowth`; the family, chosen without `Q`, reaches it at
every `Q ≪ ρ` at once. This is the first step of the proof of the theorem of [EVR26, Note 13]. -/
theorem exists_iSup_integral_div_eq_bipolarRate [MeasurableSpace.CountablyGenerated 𝓧]
    (hS₁ : ∀ P ∈ S₁, P Set.univ ≤ 1) (ρ : Measure 𝓧) [SFinite ρ] :
    ∃ (len : ℕ → ℕ) (g : (i : ℕ) → (Fin (len i) → 𝓧) → ℝ), (∀ i, 1 ≤ len i) ∧
      (∀ i, Measurable (g i)) ∧ (∀ i, ∃ C, ∀ x, |g i x| ≤ C) ∧
      (∀ i, IsEVar (fun x ↦ ENNReal.ofReal (Real.exp (g i x))) (sampleNull S₁ (len i))) ∧
      ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q], Q ≪ ρ →
        ⨆ i, (((∫ x, g i x ∂Measure.pi (fun _ : Fin (len i) ↦ Q)) / len i : ℝ) : EReal) =
          bipolarRate Q S₁ := by
  choose u hu hdense using fun p : ℕ × ℕ ↦ exists_seq_boundedLogEVarSet hS₁ ρ (p.1 + 1) p.2
  let e : ℕ ≃ (ℕ × ℕ) × ℕ := (Denumerable.eqv _).symm
  have hge (i : ℕ) : IsEVar (fun x ↦ ENNReal.ofReal (Real.exp (u (e i).1 (e i).2 x)))
      (sampleNull S₁ ((e i).1.1 + 1)) :=
    ⟨ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (hu _ _).1),
      forall_mem_sampleNull.2 (hu _ _).2.2⟩
  refine ⟨fun i ↦ (e i).1.1 + 1, fun i ↦ u (e i).1 (e i).2, fun i ↦ Nat.le_add_left 1 _,
    fun i ↦ (hu _ _).1, fun i ↦ ⟨_, (hu _ _).2.1⟩, hge, fun Q _ hQρ ↦
      le_antisymm (iSup_le fun i ↦ integral_div_le_bipolarRate (Nat.succ_ne_zero _)
        (.of_bound (hu _ _).1.aestronglyMeasurable _ (ae_of_all _ fun x ↦ by
          simpa [Real.norm_eq_abs] using (hu _ _).2.1 x)) (hge i)) ?_⟩
  -- every exponent `t` below the bipolar rate is beaten by a member of the family
  refine EReal.ge_of_forall_gt_iff_ge.1 fun t ht ↦ ?_
  obtain ⟨m, E, hE, hEt⟩ := exists_isEVar_lt_eintegral_of_lt_bipolarRate ht
  obtain ⟨N, f, hf, hft⟩ := exists_mem_boundedLogEVarSet_lt_integral Q hS₁ hE hEt
  obtain ⟨j, hj⟩ := hdense (m, N) Q inferInstance hQρ f hf _ hft
  refine le_iSup_of_le (e.symm ((m, N), j)) ?_
  -- `e (e.symm ((m, N), j))` occurs both in the integrand and in the type `Fin (_ + 1) → 𝓧` of
  -- its argument, so rewriting it with `Equiv.apply_symm_apply` gives an ill-typed motive; we
  -- generalize it to a variable and substitute instead.
  beta_reduce
  generalize hp : e (e.symm ((m, N), j)) = p
  rw [Equiv.apply_symm_apply] at hp
  subst hp
  rw [EReal.coe_le_coe_iff, le_div_iff₀ (by positivity)]
  push_cast
  exact hj.le

/-! ### The universal e-process -/

/-- **One e-process at the bipolar rate for every dominated alternative.** For a countably
generated space, a null `S₁` of probability measures and an s-finite measure `ρ`, there is one
e-process `E` for the i.i.d. laws of the members of `S₁`, in the filtration `Filtration.piLT` of
the observations, nondecreasing in time, such that for every probability measure `Q₁ ≪ ρ`,
almost surely under the i.i.d. law of `Q₁`, `(1/n) log (E n)` tends to the bipolar rate
`bipolarRate Q₁ S₁`; at time `n`, `E n` is a function of the first `n` observations. This is the
theorem of [EVR26, Note 13]. -/
theorem exists_isEProcess_ae_tendsto_log_div_bipolarRate [MeasurableSpace.CountablyGenerated 𝓧]
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) (ρ : Measure 𝓧) [SFinite ρ] :
    ∃ E : ℕ → (ℕ → 𝓧) → ℝ≥0∞,
      IsEProcess E (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull S₁) ∧ Monotone E ∧
      ∀ (Q₁ : Measure 𝓧) [IsProbabilityMeasure Q₁], Q₁ ≪ ρ →
        ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q₁),
          Tendsto (fun n : ℕ ↦ ENNReal.log (E n ω) / (n : EReal)) atTop
            (𝓝 (bipolarRate Q₁ S₁)) := by
  obtain ⟨len, g, -, hgm, hgb, hge, hsup⟩ :=
    exists_iSup_integral_div_eq_bipolarRate (fun P hP ↦ (hS₁ P hP).measure_univ.le) ρ
  obtain ⟨E, hE, hmono, -, hatt, -⟩ :=
    exists_isEProcess_attainsBipolarRate_of_le_iSup (𝒬 := {Q | Q ≪ ρ}) hS₁ hge
      (fun Q _ _ i ↦ LMLExplore.integrable_of_abs_le (hgm i) (hgb i).choose_spec _)
      fun Q _ hQ ↦ (hsup Q hQ).ge
  exact ⟨E, hE, hmono, fun Q₁ _ hQ₁ρ ↦ hatt.ae_tendsto Q₁ hQ₁ρ⟩

/-! ### The tests at the bipolar rate -/

/-- **Tests at the bipolar rate for every dominated alternative.** For a countably generated
space, a null `S₁` of probability measures and an s-finite measure `ρ`, there is one e-process
`E` for the i.i.d. laws of the members of `S₁`, in the filtration `Filtration.piLT` of the
observations, nondecreasing in time, whose tests are at the rate of every alternative dominated by
`ρ`. The first time `τ α = hittingAfter E (Set.Ici α⁻¹) 0` at which `E` reaches `α⁻¹` is a
sequential test of level `α` (`IsEProcess.isLevelStoppingTime_hittingAfter`), and for every
probability measure `Q₁ ≪ ρ`, under the i.i.d. law of `Q₁`, `τ α / log (1/α)` tends to
`1 / bipolarRate Q₁ S₁` as `α → 0`, almost surely and in expectation. No sequential test of level
`α` makes fewer than `log (1/α) / bipolarRate Q₁ S₁` observations in expectation
(`toENNReal_log_inv_div_bipolarRate_le_lintegral`), so these tests are first-order optimal at
every `Q₁ ≪ ρ` at once. This is the theorem of [EVR26, Note 13], which states the limits when
`0 < bipolarRate Q₁ S₁ < ∞`; in `ℝ≥0∞`, with `1 / 0 = ∞` and `1 / ∞ = 0`, they hold at every
`Q₁ ≪ ρ`. -/
theorem exists_isEProcess_tendsto_hittingAfter_div_log [MeasurableSpace.CountablyGenerated 𝓧]
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) (ρ : Measure 𝓧) [SFinite ρ] :
    ∃ E : ℕ → (ℕ → 𝓧) → ℝ≥0∞,
      IsEProcess E (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull S₁) ∧ Monotone E ∧
      ∀ (Q₁ : Measure 𝓧) [IsProbabilityMeasure Q₁], Q₁ ≪ ρ →
        (∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q₁),
          Tendsto (fun α : ℝ≥0∞ ↦ ENat.toENNReal (hittingAfter E (Set.Ici α⁻¹) 0 ω) /
              (ENNReal.log α⁻¹).toENNReal) (𝓝[>] 0)
            (𝓝 (bipolarRate Q₁ S₁).toENNReal⁻¹)) ∧
        Tendsto (fun α : ℝ≥0∞ ↦
            (∫⁻ ω, ENat.toENNReal (hittingAfter E (Set.Ici α⁻¹) 0 ω)
              ∂Measure.infinitePi (fun _ : ℕ ↦ Q₁)) / (ENNReal.log α⁻¹).toENNReal)
          (𝓝[>] 0) (𝓝 (bipolarRate Q₁ S₁).toENNReal⁻¹) := by
  obtain ⟨len, g, -, hgm, hgb, hge, hsup⟩ :=
    exists_iSup_integral_div_eq_bipolarRate (fun P hP ↦ (hS₁ P hP).measure_univ.le) ρ
  obtain ⟨E, hE, hmono, htest⟩ :=
    exists_isEProcess_tendsto_hittingAfter_div_log_of_le_iSup (𝒬 := {Q | Q ≪ ρ}) hS₁ hge
      (fun Q _ _ i ↦ LMLExplore.integrable_of_abs_le (hgm i) (hgb i).choose_spec _)
      fun Q _ hQ ↦ (hsup Q hQ).ge
  exact ⟨E, hE, hmono, fun Q₁ _ hQ₁ρ ↦ htest Q₁ hQ₁ρ⟩

end ProbabilityTheory
