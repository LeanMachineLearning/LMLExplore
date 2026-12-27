/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Basic.ENNReal.Action
public import Mathlib.Dynamics.BirkhoffSum.Average
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants
import LMLExplore.Dynamics.BirkhoffSum.Average
import LMLExplore.Dynamics.BirkhoffSum.Basic
import LMLExplore.Dynamics.Ergodic.ConditionalExpectation
import LMLExplore.MeasureTheory.Function.ConditionalLExpectation
import LMLExplore.Probability.HasLaw
import Mathlib.Dynamics.BirkhoffSum.Maximal
import Mathlib.Dynamics.BirkhoffSum.QuasiMeasurePreserving
import Mathlib.MeasureTheory.Function.ConditionalExpectation.LebesgueBochner
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.IdentDistrib

/-!
# Birkhoff's pointwise ergodic theorem

Let `T` be a map that preserves a measure `μ`, and let `f` be an integrable real function. The
averages `(1/n) ∑ k < n, f (T^k x)` along the orbit of `x` (Mathlib's `birkhoffAverage`) converge
for almost every `x` to the conditional expectation of `f` given the σ-algebra of the invariant
sets (Mathlib's `MeasurableSpace.invariants T`). For a finite measure and a function of `Lᵖ`,
`1 ≤ p < ∞`, the convergence also holds in `Lᵖ`, in particular in `L¹` for an integrable function.
The almost everywhere convergence holds for every almost everywhere measurable function with values
in `ℝ≥0∞`, of finite or infinite integral, with Mathlib's conditional Lebesgue expectation as the
limit.

If `T` is ergodic for a finite measure, the limits are the averages `⨍ x, f x ∂μ` and
`⨍⁻ x, f x ∂μ`, which are the integrals of `f` when `μ` is a probability measure
(`MeasureTheory.average_eq_integral`, `MeasureTheory.laverage_eq_lintegral`), and are infinite when
the integral is.

The almost everywhere statements ask that the restriction of `μ` to the invariant sets be σ-finite
(`[SigmaFinite (μ.trim (MeasurableSpace.invariants_le T))]`). This holds for every finite measure,
and is what the conditional expectation given the invariant sets needs to be defined.

## Main statements

* `MeasureTheory.MeasurePreserving.ae_tendsto_birkhoffAverage_condExp`: the pointwise ergodic
  theorem for an integrable real function [Bir31].
* `MeasureTheory.MeasurePreserving.tendsto_eLpNorm_birkhoffAverage_sub_condExp`: the convergence in
  `Lᵖ`, `1 ≤ p < ∞`, for a finite measure.
* `MeasureTheory.MeasurePreserving.ae_tendsto_birkhoffAverage_condLExp`: the pointwise ergodic
  theorem for a function with values in `ℝ≥0∞`.
* `Ergodic.ae_tendsto_birkhoffAverage_average`,
  `Ergodic.tendsto_eLpNorm_birkhoffAverage_sub_average`,
  `Ergodic.ae_tendsto_birkhoffAverage_laverage`: the same theorems for a map ergodic for a finite
  measure, with a constant limit.
* `Ergodic.ae_tendsto_birkhoffAverage_atTop`: for a map ergodic for a finite measure, the averages
  of a real function whose positive part has an infinite integral and whose negative part has a
  finite one tend to `+∞` almost everywhere.
* `Ergodic.ae_forall_tendsto_birkhoffAverage_comp_laverage`: for a map ergodic for a finite measure
  and an almost everywhere measurable map `g` with values in a finite space with measurable
  singletons, almost everywhere the averages of all the functions of `g` with values in `[0, ∞]`
  converge, with one null set, and
  `Ergodic.ae_forall_eventually_forall_mul_laverage_comp_le_birkhoffAverage`: for `r < 1`, they are
  for large `n` at least `r` times their limits, uniformly over these functions.
* `MeasureTheory.MeasurePreserving.ae_bddAbove_birkhoffSum`: if the integral of `f` over every
  invariant set that is not null is negative, the Birkhoff sums of `f` are bounded above almost
  everywhere.

## Implementation notes

The proof goes through the maximal ergodic theorem of Mathlib
(`setIntegral_birkhoffSumSup_nonneg`), applied to the restriction of
`f - μ[f | invariants T] - ε` to the set where its Birkhoff sums are not bounded above. That set is
invariant and the integral of the function over it is `-ε` times its measure, so it is null. The
convergence in `Lᵖ` follows by uniform integrability, since the functions `f ∘ T^[k]` have the same
law. A function `f` with values in `ℝ≥0∞` is treated on the invariant sets where its conditional
expectation is bounded, and as a supremum of functions of finite integral elsewhere.

Tau Ceti has the convergence in `L²`, and in `L¹` for a function of `L²`, from the mean ergodic
theorem (`TauCeti.Probability.tendsto_eLpNorm_birkhoffAverage_sub_condExp`,
`TauCeti.Probability.tendsto_integral_abs_birkhoffAverage_sub_condExp`).

The real case and its ergodic version are adapted from
`EValuesResearch/ForLMLExplore/Dynamics/BirkhoffSum/Pointwise.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`. The two statements on all the functions of a
finite-valued map are adapted from
`EValuesResearch/ForLMLExplore/InformationTheory/StepCount.lean` and
`EValuesResearch/ForLMLExplore/InformationTheory/TypicalSequence.lean` of that project, at the same
commit.

## References

* [Bir31] G. D. Birkhoff, *Proof of the ergodic theorem*, Proc. Nat. Acad. Sci. 17 (1931).
-/

public section

open Filter LMLExplore Set
open scoped ENNReal NNReal Topology

variable {α : Type*} {mα : MeasurableSpace α} {μ : MeasureTheory.Measure α} {T : α → α}

namespace MeasureTheory.MeasurePreserving

/-! ### Integrable real functions -/

section Real

variable {f : α → ℝ}

/-- If the integral of an integrable function `f` over every measurable invariant set that is not
null is negative, the Birkhoff sums of `f` are bounded above along almost every orbit. -/
theorem ae_bddAbove_birkhoffSum (hT : MeasurePreserving T μ μ) (hf : Integrable f μ)
    (hneg : ∀ s, MeasurableSet s → T ⁻¹' s = s → μ s ≠ 0 → ∫ x in s, f x ∂μ < 0) :
    ∀ᵐ x ∂μ, BddAbove (range fun n ↦ birkhoffSum T f n x) := by
  -- Reduction to a measurable function.
  obtain ⟨f', hfm, hff'⟩ := hf.aestronglyMeasurable
  suffices h : ∀ᵐ x ∂μ, BddAbove (range fun n ↦ birkhoffSum T f' n x) by
    filter_upwards [h, ae_all_iff.2 (hT.quasiMeasurePreserving.birkhoffSum_ae_eq_of_ae_eq hff')]
      with x hx hx'
    simpa only [hx'] using hx
  -- The set `s` of the points with unbounded sums is invariant.
  set s := {x | BddAbove (range fun n ↦ birkhoffSum T f' n x)}ᶜ with hs_def
  have hsm : MeasurableSet s := (measurableSet_bddAbove_range fun n ↦
    measurable_birkhoffSum hT.measurable hfm.measurable).compl
  have hs : T ⁻¹' s = s := by
    ext x
    simp [hs_def, bddAbove_range_birkhoffSum_apply_iff]
  -- By the maximal ergodic theorem, the integral of `f'` over `s` is nonnegative.
  have hset : {x | 0 < birkhoffSumSup T (s.indicator f') x} = s := by
    ext x
    simp only [birkhoffSumSup, birkhoffSum_indicator hs, mem_ofPred_eq, lt_iSup_iff,
      EReal.coe_pos]
    by_cases hx : x ∈ s
    · have hx' : ¬ BddAbove (range fun n ↦ birkhoffSum T f' n x) := by simpa [hs_def] using hx
      simp only [indicator_of_mem hx, hx, iff_true]
      by_contra! hle
      exact hx' ⟨0, forall_mem_range.2 hle⟩
    · simp [hx]
  have h := setIntegral_birkhoffSumSup_nonneg μ hT ((hf.congr hff').indicator hsm)
  rw [hset, setIntegral_indicator hsm, inter_self,
    ← integral_congr_ae (ae_restrict_of_ae hff')] at h
  rw [ae_iff, ← compl_ofPred, ← hs_def]
  by_contra h0
  exact (hneg s hsm hs h0).not_ge h

/-- For a finite measure, if the integral of `f` over every invariant set is nonpositive, the
Birkhoff averages of `f` are almost everywhere eventually below every `ε > 0`. -/
private lemma ae_eventually_birkhoffAverage_lt_of_isFiniteMeasure [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) (hf : Integrable f μ)
    (hneg : ∀ s, MeasurableSet s → T ⁻¹' s = s → ∫ x in s, f x ∂μ ≤ 0) :
    ∀ᵐ x ∂μ, ∀ ε > 0, ∀ᶠ n in atTop, birkhoffAverage ℝ T f n x < ε := by
  have hbdd (k : ℕ) : ∀ᵐ x ∂μ,
      BddAbove (range fun n ↦ birkhoffSum T (f - fun _ ↦ 1 / ((k : ℝ) + 1)) n x) := by
    refine hT.ae_bddAbove_birkhoffSum (hf.sub (integrable_const _)) fun s hsm hs h0 ↦ ?_
    have hpos : 0 < μ.real s * (1 / ((k : ℝ) + 1)) :=
      mul_pos (ENNReal.toReal_pos h0 (measure_ne_top _ _)) (by positivity)
    simp only [Pi.sub_apply]
    rw [integral_sub hf.integrableOn (integrable_const _).integrableOn, setIntegral_const,
      smul_eq_mul]
    linarith [hneg s hsm hs]
  filter_upwards [ae_all_iff.2 hbdd] with x hx ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
  obtain ⟨C, hC⟩ := hx k
  filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat C).eventually_lt_const (half_pos hε),
    eventually_ne_atTop 0] with n hn hn0
  have hle : birkhoffAverage ℝ T (f - fun _ ↦ 1 / ((k : ℝ) + 1)) n x ≤ C / n := by
    rw [birkhoffAverage, smul_eq_mul, inv_mul_eq_div]
    gcongr
    exact hC (mem_range_self n)
  rw [birkhoffAverage_sub_apply, birkhoffAverage_const ℝ T _ (Nat.cast_ne_zero.2 hn0)] at hle
  linarith

variable [SigmaFinite (μ.trim (MeasurableSpace.invariants_le T))]

/-- If the integral of `f` over every invariant set is nonpositive, the Birkhoff averages of `f` are
almost everywhere eventually below every `ε > 0`. -/
private lemma ae_eventually_birkhoffAverage_lt (hT : MeasurePreserving T μ μ)
    (hf : Integrable f μ) (hneg : ∀ s, MeasurableSet s → T ⁻¹' s = s → ∫ x in s, f x ∂μ ≤ 0) :
    ∀ᵐ x ∂μ, ∀ ε > 0, ∀ᶠ n in atTop, birkhoffAverage ℝ T f n x < ε := by
  -- The space is covered by the invariant sets `S i`, of finite measure.
  have hle := MeasurableSpace.invariants_le T
  set S := spanningSets (μ.trim hle)
  have hSm (i : ℕ) := MeasurableSpace.measurableSet_invariants.1
    (measurableSet_spanningSets (μ.trim hle) i)
  have h (i : ℕ) :
      ∀ᵐ x ∂μ.restrict (S i), ∀ ε > 0, ∀ᶠ n in atTop, birkhoffAverage ℝ T f n x < ε := by
    have hT' := hT.restrict_preimage (hSm i).1
    rw [(hSm i).2] at hT'
    refine hT'.ae_eventually_birkhoffAverage_lt_of_isFiniteMeasure hf.integrableOn fun s hsm hs ↦ ?_
    rw [Measure.restrict_restrict hsm]
    exact hneg _ (hsm.inter (hSm i).1) (by rw [preimage_inter, hs, (hSm i).2])
  rwa [← ae_restrict_iUnion_iff, iUnion_spanningSets, Measure.restrict_univ] at h

/-- The Birkhoff averages of `f` are almost everywhere eventually below its conditional expectation
given the invariant sets plus `ε`, for every `ε > 0`. -/
private lemma ae_eventually_birkhoffAverage_lt_condExp_add (hT : MeasurePreserving T μ μ)
    (hf : Integrable f μ) :
    ∀ᵐ x ∂μ, ∀ ε > 0, ∀ᶠ n in atTop,
      birkhoffAverage ℝ T f n x < μ[f | MeasurableSpace.invariants T] x + ε := by
  have hE : μ[f | MeasurableSpace.invariants T] ∘ T = μ[f | MeasurableSpace.invariants T] :=
    MeasurableSpace.comp_eq_of_measurable_invariants stronglyMeasurable_condExp.measurable
  filter_upwards [hT.ae_eventually_birkhoffAverage_lt (hf.sub integrable_condExp) fun s hsm hs ↦ by
    simp only [Pi.sub_apply]
    rw [integral_sub hf.integrableOn integrable_condExp.integrableOn,
      setIntegral_condExp (MeasurableSpace.invariants_le T) hf
        (MeasurableSpace.measurableSet_invariants.2 ⟨hsm, hs⟩), sub_self]] with x hx ε hε
  filter_upwards [hx ε hε, eventually_ne_atTop 0] with n hn hn0
  rw [birkhoffAverage_sub_apply,
    birkhoffAverage_apply_of_comp_eq ℝ hE (Nat.cast_ne_zero.2 hn0)] at hn
  linarith

/-- **Birkhoff's pointwise ergodic theorem** [Bir31]. For a map `T` that preserves a measure `μ`
whose restriction to the invariant sets is σ-finite, in particular a finite measure, and an
integrable real function `f`, the averages of `f` along almost every orbit of `T` converge to the
conditional expectation of `f` given the invariant sets. -/
theorem ae_tendsto_birkhoffAverage_condExp (hT : MeasurePreserving T μ μ) (hf : Integrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ birkhoffAverage ℝ T f n x) atTop
      (𝓝 (μ[f | MeasurableSpace.invariants T] x)) := by
  filter_upwards [hT.ae_eventually_birkhoffAverage_lt_condExp_add hf,
    hT.ae_eventually_birkhoffAverage_lt_condExp_add hf.neg,
    condExp_neg f (MeasurableSpace.invariants T)] with x hx1 hx2 hx3
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  filter_upwards [hx1 ε hε, hx2 ε hε] with n hn1 hn2
  rw [birkhoffAverage_neg_apply, hx3, Pi.neg_apply] at hn2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

omit [SigmaFinite (μ.trim (MeasurableSpace.invariants_le T))] in
/-- **The ergodic theorem in `Lᵖ`.** For a map `T` that preserves a finite measure and a real
function `f` of `Lᵖ`, `1 ≤ p < ∞`, the Birkhoff averages of `f` converge in `Lᵖ` to the conditional
expectation of `f` given the invariant sets. The case `p = 1` is that of an integrable function. -/
theorem tendsto_eLpNorm_birkhoffAverage_sub_condExp [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) (hf : MemLp f p μ) :
    Tendsto (fun n ↦ eLpNorm (birkhoffAverage ℝ T f n - μ[f | MeasurableSpace.invariants T]) p μ)
      atTop (𝓝 0) := by
  have hident (k : ℕ) : ProbabilityTheory.IdentDistrib (f ∘ T^[k]) (f ∘ T^[0]) μ μ :=
    (hT.iterate k).hasLaw.identDistrib_comp hf.aemeasurable
  have hui : UniformIntegrable (birkhoffAverage ℝ T f) p μ := by
    convert uniformIntegrable_average hp
      (ProbabilityTheory.MemLp.uniformIntegrable_of_identDistrib (j := 0) hp hp' hf hident)
      using 2 with n
    ext x
    simp [birkhoffAverage, birkhoffSum]
  exact tendsto_Lp_finite_of_tendsto_ae hp hp' hui.aestronglyMeasurable (hf.condExp hp)
    hui.unifIntegrable (hT.ae_tendsto_birkhoffAverage_condExp (hf.integrable hp))

end Real

/-! ### Functions with values in `[0, ∞]` -/

section ENNReal

variable [SigmaFinite (μ.trim (MeasurableSpace.invariants_le T))] {f : α → ℝ≥0∞}

/-- The pointwise ergodic theorem for a function with values in `ℝ≥0∞` and of finite integral. -/
private lemma ae_tendsto_birkhoffAverage_condLExp_of_lintegral_ne_top
    (hT : MeasurePreserving T μ μ) (hf : AEMeasurable f μ) (hfi : ∫⁻ x, f x ∂μ ≠ ∞) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ birkhoffAverage ℝ≥0 T f n x) atTop
      (𝓝 (μ⁻[f | MeasurableSpace.invariants T] x)) := by
  have hfin : ∀ᵐ x ∂μ, f x ≠ ∞ := (ae_lt_top' hf hfi).mono fun x hx ↦ hx.ne
  filter_upwards [ae_all_iff.2 fun k ↦ (hT.iterate k).quasiMeasurePreserving.ae hfin,
    hT.ae_tendsto_birkhoffAverage_condExp ((integrable_toReal_iff hf hfin).2 hfi),
    toReal_condLExp (MeasurableSpace.invariants T) hf hfi, condLExp_ne_top hfi]
    with x hx1 hx2 hx3 hx4
  simp only [birkhoffAverage_nnreal_eq_ofReal_toReal fun k _ ↦ hx1 k]
  rw [← ENNReal.ofReal_toReal hx4, hx3]
  exact ENNReal.tendsto_ofReal hx2

/-- The conditional expectation given the invariant sets is almost everywhere at most the limit
inferior of the Birkhoff averages. -/
private lemma ae_condLExp_le_liminf_birkhoffAverage (hT : MeasurePreserving T μ μ)
    (hf : AEMeasurable f μ) :
    ∀ᵐ x ∂μ, μ⁻[f | MeasurableSpace.invariants T] x ≤
      liminf (fun n ↦ birkhoffAverage ℝ≥0 T f n x) atTop := by
  have hle := MeasurableSpace.invariants_le T
  set S := spanningSets (μ.trim hle)
  have hSm (k : ℕ) : MeasurableSet (S k) := hle _ (measurableSet_spanningSets _ k)
  -- `f` is the supremum of the functions `h k`, of finite integral.
  set h : ℕ → α → ℝ≥0∞ := fun k ↦ (S k).indicator fun x ↦ min (f x) k
  have hhm (k : ℕ) : AEMeasurable (h k) μ := (hf.min aemeasurable_const).indicator (hSm k)
  have hhi (k : ℕ) : ∫⁻ x, h k x ∂μ ≠ ∞ := by
    have hS : μ (S k) ≠ ∞ := (measure_spanningSets_trim_lt_top hle μ k).ne
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top k) hS) ?_
    rw [lintegral_indicator (hSm k), ← setLIntegral_const]
    exact lintegral_mono fun x ↦ min_le_right _ _
  have hhmono (x : α) : Monotone fun k ↦ h k x := fun i j hij ↦
    (indicator_le_indicator_of_subset (monotone_spanningSets _ hij) (fun _ ↦ zero_le) x).trans
      (indicator_le_indicator (by gcongr))
  have hhle (k : ℕ) (x : α) : h k x ≤ f x := indicator_apply_le fun _ ↦ min_le_left _ _
  have hhsup (x : α) : ⨆ k, h k x = f x := by
    refine le_antisymm (iSup_le fun k ↦ hhle k x) (le_of_forall_lt fun c hc ↦ ?_)
    obtain ⟨i, hi⟩ := ENNReal.exists_nat_gt hc.ne_top
    set k := max i (spanningSetsIndex (μ.trim hle) x)
    have hx : x ∈ S k := mem_spanningSets_of_index_le _ x (le_max_right _ _)
    refine (lt_min hc (hi.trans_le ?_)).trans_le
      ((indicator_of_mem hx _).symm.trans_le (le_iSup (h · x) k))
    exact_mod_cast le_max_left _ _
  have hcond := condLExp_iSup (m := MeasurableSpace.invariants T) hhm (ae_of_all _ hhmono)
  simp only [hhsup] at hcond
  filter_upwards [hcond, ae_all_iff.2 fun k ↦
    hT.ae_tendsto_birkhoffAverage_condLExp_of_lintegral_ne_top (hhm k) (hhi k)] with x hx1 hx2
  rw [hx1]
  refine iSup_le fun k ↦ (hx2 k).liminf_eq.symm.trans_le
    (liminf_le_liminf (.of_forall fun n ↦ ?_))
  simp only [birkhoffAverage, birkhoffSum]
  gcongr with i
  exact hhle k _

/-- **Birkhoff's pointwise ergodic theorem for functions with values in `[0, ∞]`.** For a map `T`
that preserves a measure `μ` whose restriction to the invariant sets is σ-finite, in particular a
finite measure, and an almost everywhere measurable `f` with values in `ℝ≥0∞`, of finite or infinite
integral, the averages of `f` along almost every orbit of `T` converge in `[0, ∞]` to the
conditional Lebesgue expectation of `f` given the invariant sets. -/
theorem ae_tendsto_birkhoffAverage_condLExp (hT : MeasurePreserving T μ μ)
    (hf : AEMeasurable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ birkhoffAverage ℝ≥0 T f n x) atTop
      (𝓝 (μ⁻[f | MeasurableSpace.invariants T] x)) := by
  classical
  have hle := MeasurableSpace.invariants_le T
  set E := μ⁻[f | MeasurableSpace.invariants T]
  -- The integral of `f` over the invariant set `S i`, on which `E ≤ i`, is finite.
  set S : ℕ → Set α := fun i ↦ spanningSets (μ.trim hle) i ∩ E ⁻¹' Iic (i : ℝ≥0∞)
  have hSm (i : ℕ) : MeasurableSet[MeasurableSpace.invariants T] (S i) :=
    (measurableSet_spanningSets _ i).inter (measurable_condLExp _ μ f measurableSet_Iic)
  have hSi (i : ℕ) : ∫⁻ x, (S i).indicator f x ∂μ ≠ ∞ := by
    have hS : μ (S i) ≠ ∞ :=
      ((measure_mono inter_subset_left).trans_lt (measure_spanningSets_trim_lt_top hle μ i)).ne
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top i) hS) ?_
    rw [lintegral_indicator (hle _ (hSm i)), ← setLIntegral_condLExp hle μ f (hSm i),
      ← setLIntegral_const]
    exact setLIntegral_mono measurable_const fun x hx ↦ mem_Iic.1 (mem_preimage.1 hx.2)
  have hcond (i : ℕ) :
      μ⁻[(S i).indicator f | MeasurableSpace.invariants T] =ᵐ[μ] (S i).indicator E := by
    simpa [piecewise_eq_indicator] using condLExp_piecewise hle (P := μ) (hSm i) f 0
  filter_upwards [hT.ae_condLExp_le_liminf_birkhoffAverage hf, ae_all_iff.2 fun i ↦
    hT.ae_tendsto_birkhoffAverage_condLExp_of_lintegral_ne_top (hf.indicator (hle _ (hSm i)))
      (hSi i), ae_all_iff.2 hcond] with x hx1 hx2 hx3
  rcases eq_or_ne (E x) ∞ with hE | hE
  · exact tendsto_of_le_liminf_of_limsup_le hx1 (le_top.trans_eq hE.symm)
  · obtain ⟨j, hj⟩ := ENNReal.exists_nat_gt hE
    set i := max j (spanningSetsIndex (μ.trim hle) x)
    have hji : (j : ℝ≥0∞) ≤ i := by exact_mod_cast le_max_left _ _
    have hi : x ∈ S i := ⟨mem_spanningSets_of_index_le _ x (le_max_right _ _),
      mem_preimage.2 (mem_Iic.2 (hj.le.trans hji))⟩
    have hTi : T ⁻¹' S i = S i := (MeasurableSpace.measurableSet_invariants.1 (hSm i)).2
    simpa only [birkhoffAverage_indicator ℝ≥0 hTi, hx3 i, indicator_of_mem hi] using hx2 i

end ENNReal

end MeasureTheory.MeasurePreserving

/-! ### Ergodic maps -/

namespace Ergodic

open MeasureTheory

variable [IsFiniteMeasure μ] {f : α → ℝ}

/-- **Birkhoff's pointwise ergodic theorem for an ergodic map** [Bir31]. For a map `T` that is
ergodic for a finite measure `μ` and an integrable real function `f`, the averages of `f` along
almost every orbit of `T` converge to `⨍ y, f y ∂μ`, the integral of `f` if `μ` is a probability
measure. -/
theorem ae_tendsto_birkhoffAverage_average (hT : Ergodic T μ) (hf : Integrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ birkhoffAverage ℝ T f n x) atTop (𝓝 (⨍ y, f y ∂μ)) := by
  filter_upwards [hT.toMeasurePreserving.ae_tendsto_birkhoffAverage_condExp hf,
    hT.toPreErgodic.condExp_invariants_ae_eq_average f] with x hx hfx
  rwa [← hfx]

/-- **The ergodic theorem in `Lᵖ` for an ergodic map.** For a map `T` that is ergodic for a finite
measure `μ` and a real function `f` of `Lᵖ`, `1 ≤ p < ∞`, the Birkhoff averages of `f` converge in
`Lᵖ` to the constant `⨍ y, f y ∂μ`. -/
theorem tendsto_eLpNorm_birkhoffAverage_sub_average (hT : Ergodic T μ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp' : p ≠ ∞) (hf : MemLp f p μ) :
    Tendsto (fun n ↦ eLpNorm (birkhoffAverage ℝ T f n - fun _ ↦ ⨍ y, f y ∂μ) p μ) atTop (𝓝 0) :=
  (hT.toMeasurePreserving.tendsto_eLpNorm_birkhoffAverage_sub_condExp hp hp' hf).congr fun _ ↦
    eLpNorm_congr_ae
      ((EventuallyEq.refl _ _).sub (hT.toPreErgodic.condExp_invariants_ae_eq_average f))

/-- **Birkhoff's pointwise ergodic theorem for an ergodic map and functions with values in
`[0, ∞]`.** For a map `T` that is ergodic for a finite measure `μ` and an almost everywhere
measurable `f` with values in `ℝ≥0∞`, the averages of `f` along almost every orbit of `T` converge
to `⨍⁻ y, f y ∂μ`. This constant is the integral of `f` for a probability measure, and it is
infinite if the integral of `f` is. -/
theorem ae_tendsto_birkhoffAverage_laverage (hT : Ergodic T μ) {f : α → ℝ≥0∞}
    (hf : AEMeasurable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ birkhoffAverage ℝ≥0 T f n x) atTop (𝓝 (⨍⁻ y, f y ∂μ)) := by
  filter_upwards [hT.toMeasurePreserving.ae_tendsto_birkhoffAverage_condLExp hf,
    hT.toPreErgodic.condLExp_invariants_ae_eq_laverage f] with x hx hfx
  rwa [← hfx]

/-- For a map `T` that is ergodic for a finite measure and an almost everywhere measurable real
function `f` whose positive part has an infinite integral and whose negative part has a finite one,
the averages of `f` along almost every orbit of `T` tend to `+∞`. -/
theorem ae_tendsto_birkhoffAverage_atTop (hT : Ergodic T μ) (hf : AEMeasurable f μ)
    (hneg : ∫⁻ x, ENNReal.ofReal (-f x) ∂μ ≠ ∞) (hpos : ∫⁻ x, ENNReal.ofReal (f x) ∂μ = ∞) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ birkhoffAverage ℝ T f n x) atTop atTop := by
  have hint : Integrable (fun x ↦ max (-f x) 0) μ := by
    refine (lintegral_ofReal_ne_top_iff_integrable (f := fun x ↦ max (-f x) 0) (by fun_prop)
      (ae_of_all _ fun x ↦ le_max_right _ _)).1 ?_
    simpa using hneg
  have hconv := hT.ae_tendsto_birkhoffAverage_laverage hf.ennreal_ofReal
  rw [laverage_eq, hpos, ENNReal.top_div_of_ne_top (measure_ne_top μ _)] at hconv
  filter_upwards [hconv, hT.ae_tendsto_birkhoffAverage_average hint] with x hx1 hx2
  simp only [birkhoffAverage_nnreal_eq_ofReal_toReal (f := fun y ↦ ENNReal.ofReal (f y))
    fun _ _ ↦ ENNReal.ofReal_ne_top, ENNReal.tendsto_ofReal_nhds_top, ENNReal.toReal_ofReal'] at hx1
  -- `f` is the difference of its positive part and of its negative part.
  refine (hx1.atTop_add hx2.neg).congr fun n ↦ ?_
  rw [← birkhoffAverage_neg_apply, ← birkhoffAverage_add_apply]
  congr 1
  ext y
  simp only [Pi.add_apply, Pi.neg_apply]
  grind

/-! ### All the functions of a finite-valued map at once -/

section FiniteValued

variable {E : Type*} [Finite E] [MeasurableSpace E] [MeasurableSingletonClass E] {g : α → E}

omit [IsFiniteMeasure μ] in
/-- The average of a function of a finite-valued map `g`, as a sum over the values of `g` weighted
by their masses under the law of `g` for the normalized measure. -/
private lemma laverage_comp_eq_sum [Fintype E] (hg : AEMeasurable g μ) (c : E → ℝ≥0∞) :
    ⨍⁻ y, c (g y) ∂μ = ∑ e, c e * ((μ univ)⁻¹ • μ).map g {e} := by
  rw [laverage_eq', ← lintegral_map' (measurable_of_finite c).aemeasurable (hg.smul_measure _),
    lintegral_fintype]

/-- Almost everywhere, for every value `e` of a finite-valued map `g`, the frequency of `e` among
the values of `g` along the orbit converges to the mass of `e` under the law of `g` for the
normalized measure, and it is `0` at all times if this mass is `0`. -/
private lemma ae_forall_tendsto_birkhoffAverage_indicator (hT : Ergodic T μ)
    (hg : AEMeasurable g μ) :
    ∀ᵐ x ∂μ, ∀ e, Tendsto
        (fun n ↦ birkhoffAverage ℝ≥0 T (fun y ↦ ({e} : Set E).indicator (1 : E → ℝ≥0∞) (g y)) n x)
        atTop (𝓝 (((μ univ)⁻¹ • μ).map g {e})) ∧
      (((μ univ)⁻¹ • μ).map g {e} = 0 → ∀ n,
        birkhoffAverage ℝ≥0 T (fun y ↦ ({e} : Set E).indicator (1 : E → ℝ≥0∞) (g y)) n x = 0) := by
  classical
  have := Fintype.ofFinite E
  refine ae_all_iff.2 fun e ↦ ?_
  have hm : AEMeasurable (fun y ↦ ({e} : Set E).indicator (1 : E → ℝ≥0∞) (g y)) μ :=
    (measurable_of_finite (({e} : Set E).indicator 1)).comp_aemeasurable hg
  have h_avg : ⨍⁻ y, ({e} : Set E).indicator (1 : E → ℝ≥0∞) (g y) ∂μ =
      ((μ univ)⁻¹ • μ).map g {e} := by
    rw [laverage_comp_eq_sum hg]
    simp [indicator_apply]
  rw [← h_avg]
  refine (hT.ae_tendsto_birkhoffAverage_laverage hm).and ?_
  by_cases he : ⨍⁻ y, ({e} : Set E).indicator (1 : E → ℝ≥0∞) (g y) ∂μ = 0
  · rw [laverage_eq, ENNReal.div_eq_zero_iff, or_iff_left (measure_ne_top μ _),
      lintegral_eq_zero_iff' hm] at he
    filter_upwards [ae_all_iff.2 fun n ↦ hT.quasiMeasurePreserving.birkhoffAverage_ae_eq_of_ae_eq
      ℝ≥0 he n] with x hx _ n
    rw [hx n]
    simp [birkhoffAverage, birkhoffSum]
  · exact .of_forall fun x h ↦ absurd h he

/-- **Birkhoff's theorem for all the functions of a finite-valued map at once.** For a map `T` that
is ergodic for a finite measure `μ` and an almost everywhere measurable map `g` with values in a
finite space `E` with measurable singletons, for almost every `x`, the averages of `c ∘ g` along the
orbit of `x` converge to `⨍⁻ y, c (g y) ∂μ` for all the functions `c : E → ℝ≥0∞`. The null set does
not depend on `c`, whose values can be infinite. -/
theorem ae_forall_tendsto_birkhoffAverage_comp_laverage (hT : Ergodic T μ)
    (hg : AEMeasurable g μ) :
    ∀ᵐ x ∂μ, ∀ c : E → ℝ≥0∞, Tendsto (fun n ↦ birkhoffAverage ℝ≥0 T (fun y ↦ c (g y)) n x) atTop
      (𝓝 (⨍⁻ y, c (g y) ∂μ)) := by
  have := Fintype.ofFinite E
  filter_upwards [hT.ae_forall_tendsto_birkhoffAverage_indicator hg] with x hx c
  simp only [birkhoffAverage_comp_eq_sum ℝ≥0 g c, laverage_comp_eq_sum hg c]
  refine tendsto_finsetSum _ fun e _ ↦ ?_
  by_cases he : ((μ univ)⁻¹ • μ).map g {e} = 0
  · simp [he, (hx e).2 he]
  · exact ENNReal.Tendsto.const_mul (hx e).1 (.inl he)

/-- **A lower bound on the averages, uniform over the functions of a finite-valued map.** For a map
`T` that is ergodic for a finite measure `μ` and an almost everywhere measurable map `g` with values
in a finite space `E` with measurable singletons, for almost every `x` and every `r < 1`, the
averages of `c ∘ g` along the first `n` points of the orbit of `x` are at least
`r * ⨍⁻ y, c (g y) ∂μ` for all large `n`, uniformly over the functions `c : E → ℝ≥0∞`. -/
theorem ae_forall_eventually_forall_mul_laverage_comp_le_birkhoffAverage (hT : Ergodic T μ)
    (hg : AEMeasurable g μ) :
    ∀ᵐ x ∂μ, ∀ r < (1 : ℝ≥0∞), ∀ᶠ n in atTop, ∀ c : E → ℝ≥0∞,
      r * ⨍⁻ y, c (g y) ∂μ ≤ birkhoffAverage ℝ≥0 T (fun y ↦ c (g y)) n x := by
  have := Fintype.ofFinite E
  filter_upwards [hT.ae_forall_tendsto_birkhoffAverage_indicator hg] with x hx r hr
  have h (e : E) : ∀ᶠ n in atTop, r * ((μ univ)⁻¹ • μ).map g {e} ≤
      birkhoffAverage ℝ≥0 T (fun y ↦ ({e} : Set E).indicator (1 : E → ℝ≥0∞) (g y)) n x := by
    by_cases he : ((μ univ)⁻¹ • μ).map g {e} = 0
    · simp [he]
    · refine ((hx e).1.eventually_const_lt ?_).mono fun n hn ↦ hn.le
      simpa using ENNReal.mul_lt_mul_left he (measure_ne_top _ _) hr
  filter_upwards [eventually_all.2 h] with n hn c
  rw [birkhoffAverage_comp_eq_sum ℝ≥0 g c, laverage_comp_eq_sum hg c, Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  rw [mul_left_comm]
  gcongr
  exact hn e

end FiniteValued

end Ergodic
