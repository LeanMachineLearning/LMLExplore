/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.KLInf.Basic
import LMLExplore.Analysis.Convex.ENNReal
import LMLExplore.Data.EReal.Basic
import LMLExplore.InformationTheory.KullbackLeibler.Convex
import LMLExplore.InformationTheory.KullbackLeibler.KLIntegral.Basic
import LMLExplore.InformationTheory.KullbackLeibler.RNDeriv
import LMLExplore.Topology.Instances.EReal.Lemmas

/-!
# The smallest relative entropy to a convex null

For a convex null `S` whose members have bounded masses, the smallest relative entropy `klInf Q S`
is a convex function of the finite measure `Q`. For a convex null of finite measures, with no bound
on the masses, the convexity inequality holds for the finite mixtures of finite measures `Q i` such
that the values `klInf (Q i) S` do not include both `⊥` and `⊤`. Indeed, a mixture of members of `S`
that are almost optimal for the components is a member of `S`, and the relative entropy is jointly
convex.

For a probability measure `Q` at a finite smallest relative entropy from a convex null `S` of
measures of mass at most one, the bound `klInf Q S ≤ klIntegral Q ν` holds not only for the members
`ν` of `S`, but also for the measures `ν` of mass at most one that are limits of measures below
members of `S`.

## Main statements

* `ProbabilityTheory.klInf_finsetSum_smul_le`: for a convex null `S` of finite measures and weights
  of sum `1`, `klInf (∑ i ∈ s, c i • Q i) S ≤ ∑ i ∈ s, c i * klInf (Q i) S`, provided that the
  values `klInf (Q i) S` do not include both `⊥` and `⊤`.
* `ProbabilityTheory.convexOn_klInf`: if in addition the masses of the members of `S` are bounded,
  then `Q ↦ klInf Q S` is convex on the finite measures, in the sense of Mathlib's `ConvexOn`.
* `ProbabilityTheory.klInf_le_klIntegral_of_tendsto`: for a convex null `S` of measures of mass at
  most one, a probability measure `Q` with `klInf Q S < ∞` and a measure `ν` of mass at most one, if
  the measures `ν.withDensity (c i)`, for measurable densities `c i ≤ 1` that tend to `1`
  `Q`-almost surely, are at most members of `S`, then `klInf Q S ≤ klIntegral Q ν`.

## Implementation notes

`klInf` takes values in `EReal`, where `⊤ + ⊥ = ⊥`, and the inequality can fail if both values
occur. If `S` is the null of the finite multiples of a probability measure `P`, then
`klInf P S = ⊥`, and for a probability measure `Q` singular to `P`, the smallest relative entropies
from `Q` and from `(P + Q) / 2` to `S` are `⊤`. The two values do not both occur if the members of
`S` have bounded masses (`ProbabilityTheory.klInf_ne_bot`), in particular for a null of measures of
mass at most one.

`ProbabilityTheory.klInf_finsetSum_smul_le` is adapted from `iInf_klDiv_sum_smul_le` of
`EValuesResearch/ForLMLExplore/InformationTheory/KullbackLeibler/Mixture.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, stated there for `klDiv`.

In `ProbabilityTheory.klInf_le_klIntegral_of_tendsto`, the integrals of `log (c i)⁻¹` may be
infinite. The members of `S` above the `ν.withDensity (c i)` are mixed with `θ R`, for a member `R`
of `S` at finite relative entropy: this bounds the logarithms of the densities by an integrable
function, and `θ` tends to `0` after the densities tend to `1`. The argument is adapted from
`klInf_eq_maxEPower_of_forall_exists_restrict_ripr_le` of
`EValuesResearch/ForLMLExplore/EValues/KLInf/Truncation.lean` in the same project, at the same
commit, where `ν` is the reverse information projection, restricted to a sequence of sets.
-/

public section

open MeasureTheory InformationTheory Set Filter
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q ν : Measure Ω} {S : Set (Measure Ω)} {C : ℝ≥0∞}

/-- **Convexity of the smallest relative entropy to a convex null, for finite mixtures.** Let `S` be
a convex null of finite measures. For finite measures `Q i` and weights `c i ≥ 0` of sum `1`, the
smallest relative entropy from the mixture `∑ i ∈ s, c i • Q i` to `S` is at most the mean
`∑ i ∈ s, c i * klInf (Q i) S` of the smallest relative entropies from the components, provided that
the values `klInf (Q i) S` do not include both `⊥` and `⊤`. -/
theorem klInf_finsetSum_smul_le (hS : ∀ P ∈ S, IsFiniteMeasure P) (hS_conv : Convex ℝ≥0∞ S)
    {ι : Type*} {Q : ι → Measure Ω} [∀ i, IsFiniteMeasure (Q i)] {s : Finset ι} {c : ι → ℝ≥0}
    (hc : ∑ i ∈ s, c i = 1)
    (h : (∀ i ∈ s, klInf (Q i) S ≠ ⊥) ∨ ∀ i ∈ s, klInf (Q i) S ≠ ⊤) :
    klInf (∑ i ∈ s, (c i : ℝ≥0∞) • Q i) S ≤
      ∑ i ∈ s, ((c i : ℝ≥0∞) : EReal) * klInf (Q i) S := by
  refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
  have hc0 (i : ι) : 0 ≤ ((c i : ℝ≥0∞) : EReal) := EReal.coe_ennreal_nonneg _
  have hc_top (i : ι) : ((c i : ℝ≥0∞) : EReal) ≠ ⊤ := by simp
  -- Step 1: reals `g i` above the terms of the mean, whose sum is still below `b`
  obtain ⟨g, hg, hgb⟩ := EReal.exists_forall_gt_and_sum_lt (h.imp
    (fun h i hi ↦ (EReal.mul_ne_bot _ _).2 (by simp [h i hi, hc0 i, hc_top i]))
    fun h i hi ↦ (EReal.mul_ne_top _ _).2 (by simp [h i hi, hc0 i, hc_top i])) hb
  have hS_ne : S.Nonempty := by
    obtain ⟨i, hi, hci⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hc.trans_ne one_ne_zero)
    by_contra! hS0
    refine (hg i hi).ne_top ?_
    rw [hS0, klInf_empty, EReal.mul_top_of_pos (by simpa [pos_iff_ne_zero] using hci)]
  -- Step 2: members `R i` of `S` whose weighted relative entropies are at most `g i`
  have hR (i : ι) : ∃ P ∈ S, i ∈ s → ((c i : ℝ≥0∞) : EReal) * klIntegral (Q i) P ≤ g i := by
    by_cases hi : i ∈ s
    swap
    · exact ⟨hS_ne.some, hS_ne.some_mem, fun h ↦ absurd h hi⟩
    rcases (hc0 i).eq_or_lt with h0 | h0
    · refine ⟨hS_ne.some, hS_ne.some_mem, fun _ ↦ ?_⟩
      simpa [← h0] using (hg i hi).le
    have h_lt := hg i hi
    rw [mul_comm, ← EReal.lt_div_iff h0 (hc_top i), klInf_def] at h_lt
    simp only [iInf_lt_iff, exists_prop] at h_lt
    obtain ⟨P, hP, h_lt⟩ := h_lt
    rw [EReal.lt_div_iff h0 (hc_top i), mul_comm] at h_lt
    exact ⟨P, hP, fun _ ↦ h_lt.le⟩
  choose R hRS hR using hR
  have hR_fin (i : ι) : IsFiniteMeasure (R i) := hS _ (hRS i)
  -- Step 3: the mixture of the `R i` is a member of `S`, and `klIntegral` is jointly convex
  calc klInf (∑ i ∈ s, (c i : ℝ≥0∞) • Q i) S
  _ ≤ klIntegral (∑ i ∈ s, (c i : ℝ≥0∞) • Q i) (∑ i ∈ s, (c i : ℝ≥0∞) • R i) :=
    klInf_le_klIntegral (hS_conv.sum_nnreal_smul_mem hc fun i _ ↦ hRS i)
  _ ≤ ∑ i ∈ s, ((c i : ℝ≥0∞) : EReal) * klIntegral (Q i) (R i) := klIntegral_finsetSum_smul_le s c
  _ ≤ ∑ i ∈ s, (g i : EReal) := Finset.sum_le_sum hR
  _ ≤ b := by
    rw [← EReal.coe_finsetSum]
    exact hgb.le

/-- **Convexity of the smallest relative entropy to a convex null.** For a convex null `S` whose
members have bounded masses, for example probability measures, the smallest relative entropy
`klInf Q S` is a convex function of the finite measure `Q`. -/
theorem convexOn_klInf (hC : C ≠ ∞) (hS : ∀ P ∈ S, P univ ≤ C) (hS_conv : Convex ℝ≥0∞ S) :
    ConvexOn ℝ≥0∞ {Q | IsFiniteMeasure Q} fun Q ↦ klInf Q S := by
  have hS_fin (P : Measure Ω) (hP : P ∈ S) : IsFiniteMeasure P := ⟨(hS P hP).trans_lt hC.lt_top⟩
  refine ⟨fun Q₀ hQ₀ Q₁ hQ₁ a b _ _ hab ↦ ?_, fun Q₀ hQ₀ Q₁ hQ₁ a b _ _ hab ↦ ?_⟩
  all_goals
    rw [Set.mem_ofPred_eq] at hQ₀ hQ₁
    lift a to ℝ≥0 using ne_top_of_le_ne_top ENNReal.one_ne_top (hab ▸ le_self_add)
    lift b to ℝ≥0 using ne_top_of_le_ne_top ENNReal.one_ne_top (hab ▸ le_add_self)
  · have := Q₀.smul_finite (ENNReal.coe_ne_top (r := a))
    have := Q₁.smul_finite (ENNReal.coe_ne_top (r := b))
    rw [Set.mem_ofPred_eq]
    infer_instance
  · have (i : Fin 2) : IsFiniteMeasure (![Q₀, Q₁] i) := by fin_cases i <;> assumption
    simpa using klInf_finsetSum_smul_le hS_fin hS_conv (Q := ![Q₀, Q₁]) (s := .univ)
      (c := ![a, b]) (by simpa using mod_cast hab) (.inl fun _ _ ↦ klInf_ne_bot hC hS)

/-! ### Members of a convex null above measures with densities -/

/-- The density with respect to `ν` of the mixture `(1 - θ) (ν.withDensity c) + θ (ν ⊓ R)`. -/
private noncomputable def mixDensity (ν R : Measure Ω) (θ : ℝ≥0∞) (c : Ω → ℝ≥0∞) (ω : Ω) : ℝ≥0∞ :=
  (1 - θ) * c ω + θ * min 1 (R.rnDeriv ν ω)

private lemma measurable_mixDensity {R : Measure Ω} {θ : ℝ≥0∞} {c : Ω → ℝ≥0∞} (hc : Measurable c) :
    Measurable (mixDensity ν R θ c) := by
  unfold mixDensity
  fun_prop

/-- For a convex null `S` with members `P ≥ ν.withDensity c` and `R`, the smallest relative
entropy is bounded through the density of a mixture of `ν.withDensity c` and `R`. -/
private lemma klInf_le_klIntegral_add_lintegral_log_inv_mixDensity [IsProbabilityMeasure Q]
    (hS : ∀ P ∈ S, P univ ≤ 1) (hSc : Convex ℝ≥0∞ S) (hν : ν univ ≤ 1) {R : Measure Ω}
    (hR : R ∈ S) {c : Ω → ℝ≥0∞} (hc : Measurable c) (hc1 : ∀ ω, c ω ≤ 1)
    (hP : ∃ P ∈ S, ν.withDensity c ≤ P) {θ : ℝ≥0∞} (hθ : θ ≤ 1) :
    klInf Q S ≤ klIntegral Q ν +
      ((∫⁻ ω, (ENNReal.log (mixDensity ν R θ c ω)⁻¹).toENNReal ∂Q : ℝ≥0∞) : EReal) := by
  obtain ⟨P, hPS, hPle⟩ := hP
  have hθ1 : 1 - θ + θ = 1 := tsub_add_cancel_of_le hθ
  have hd1 (ω : Ω) : mixDensity ν R θ c ω ≤ 1 :=
    calc (1 - θ) * c ω + θ * min 1 (R.rnDeriv ν ω) ≤ (1 - θ) * 1 + θ * 1 := by
          gcongr
          exacts [hc1 ω, min_le_left _ _]
      _ = 1 := by rw [mul_one, mul_one, hθ1]
  rw [← eintegral_eq_lintegral_of_nonneg fun ω ↦
    ENNReal.zero_le_log_iff.2 (ENNReal.one_le_inv.2 (hd1 ω))]
  have hmix := hSc hPS hR zero_le zero_le hθ1
  refine klInf_le_klIntegral_add_eintegral_log_inv hν (measurable_mixDensity hc) hd1 hmix
    (hS _ hmix) ?_
  calc ν.withDensity (mixDensity ν R θ c)
      = (1 - θ) • ν.withDensity c + θ • ν.withDensity fun ω ↦ min 1 (R.rnDeriv ν ω) := by
        rw [← withDensity_smul _ hc, ← withDensity_smul _ (by fun_prop)]
        exact withDensity_add_left (hc.const_mul (1 - θ)) _
    _ ≤ (1 - θ) • P + θ • R := by
        gcongr
        exact (withDensity_mono (ae_of_all _ fun ω ↦ min_le_right _ _)).trans
          (Measure.withDensity_rnDeriv_le R ν)

/-- The bound of `klInf_le_klIntegral_of_tendsto`, up to a mixture weight `θ`. -/
private lemma klInf_le_klIntegral_add_log_inv_one_sub [IsProbabilityMeasure Q]
    (hS : ∀ P ∈ S, P univ ≤ 1) (hSc : Convex ℝ≥0∞ S) (hQ : klInf Q S ≠ ⊤) (hν : ν univ ≤ 1)
    (hQν : klIntegral Q ν ≠ ⊤) {ι : Type*} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {c : ι → Ω → ℝ≥0∞} (hc : ∀ i, Measurable (c i)) (hc1 : ∀ᶠ i in l, ∀ ω, c i ω ≤ 1)
    (hlim : ∀ᵐ ω ∂Q, Tendsto (fun i ↦ c i ω) l (𝓝 1))
    (hP : ∀ᶠ i in l, ∃ P ∈ S, ν.withDensity (c i) ≤ P) {θ : ℝ≥0∞} (hθ0 : θ ≠ 0) (hθ : θ < 1) :
    klInf Q S ≤ klIntegral Q ν + ENNReal.log (1 - θ)⁻¹ := by
  obtain ⟨R, hR, hQR⟩ := klInf_lt_top_iff.1 hQ.lt_top
  have : IsFiniteMeasure R := ⟨(hS R hR).trans_lt ENNReal.one_lt_top⟩
  have : IsFiniteMeasure ν := ⟨hν.trans_lt ENNReal.one_lt_top⟩
  -- Step 1: the error terms converge, by dominated convergence
  have hdom : Tendsto (fun i ↦ ∫⁻ ω, (ENNReal.log (mixDensity ν R θ (c i) ω)⁻¹).toENNReal ∂Q) l
      (𝓝 (∫⁻ ω, (ENNReal.log (mixDensity ν R θ 1 ω)⁻¹).toENNReal ∂Q)) := by
    have hm (i : ι) := measurable_mixDensity (ν := ν) (R := R) (θ := θ) (hc i)
    refine tendsto_lintegral_filter_of_dominated_convergence
      (fun ω ↦ (ENNReal.log θ⁻¹).toENNReal + (ENNReal.log (min 1 (R.rnDeriv ν ω))⁻¹).toENNReal)
      (.of_forall fun i ↦ by fun_prop) (.of_forall fun i ↦ ae_of_all _ fun ω ↦ ?_) ?_ ?_
    · refine le_trans (EReal.toENNReal_le_toENNReal ?_) EReal.toENNReal_add_le
      rw [← ENNReal.log_mul_add, ← ENNReal.mul_inv (.inl hθ0) (.inl hθ.ne_top)]
      exact ENNReal.log_le_log (ENNReal.inv_le_inv.2 le_add_self)
    · rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      exact ENNReal.add_ne_top.2 ⟨by simpa using hθ0,
        lintegral_toENNReal_log_inv_min_one_rnDeriv_ne_top hQν hQR.ne⟩
    · filter_upwards [hlim] with ω hω
      have h : Tendsto (fun i ↦ mixDensity ν R θ (c i) ω) l (𝓝 (mixDensity ν R θ 1 ω)) :=
        (ENNReal.Tendsto.const_mul hω (.inl one_ne_zero)).add_const _
      exact (EReal.continuous_toENNReal.tendsto _).comp
        ((ENNReal.continuous_log.tendsto _).comp ((continuous_inv.tendsto _).comp h))
  -- Step 2: the limit is at most `log (1 - θ)⁻¹`
  have hbound : ((∫⁻ ω, (ENNReal.log (mixDensity ν R θ 1 ω)⁻¹).toENNReal ∂Q : ℝ≥0∞) : EReal) ≤
      ENNReal.log (1 - θ)⁻¹ := by
    rw [← EReal.coe_toENNReal (ENNReal.zero_le_log_iff.2 (ENNReal.one_le_inv.2 tsub_le_self)),
      EReal.coe_ennreal_le_coe_ennreal_iff]
    refine (lintegral_mono (g := fun _ ↦ (ENNReal.log (1 - θ)⁻¹).toENNReal) fun ω ↦ ?_).trans
      (by simp)
    refine EReal.toENNReal_le_toENNReal (ENNReal.log_le_log (ENNReal.inv_le_inv.2 ?_))
    simp [mixDensity]
  have hsum := EReal.Tendsto.add tendsto_const_nhds
    ((continuous_coe_ennreal_ereal.tendsto _).comp hdom) (.inl hQν) (.inl (klIntegral_ne_bot Q ν))
  refine (ge_of_tendsto hsum ?_).trans (by gcongr)
  filter_upwards [hP, hc1] with i hi hi1
  exact klInf_le_klIntegral_add_lintegral_log_inv_mixDensity hS hSc hν hR (hc i) hi1 hi hθ.le

/-- **Limits of measures below the null**: let `S` be a convex null of measures of mass at most
one, with a finite smallest relative entropy from the probability measure `Q`, and `ν` a measure
of mass at most one. If the measures of densities `c i ≤ 1` with respect to `ν` are at most members
of `S`, and `c i` tends to `1` almost surely under `Q`, then the smallest relative entropy from
`Q` to `S` is at most the relative entropy to `ν`. -/
theorem klInf_le_klIntegral_of_tendsto [IsProbabilityMeasure Q]
    (hS : ∀ P ∈ S, P univ ≤ 1) (hSc : Convex ℝ≥0∞ S) (hQ : klInf Q S ≠ ⊤) (hν : ν univ ≤ 1)
    {ι : Type*} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {c : ι → Ω → ℝ≥0∞} (hc : ∀ i, Measurable (c i)) (hc1 : ∀ᶠ i in l, ∀ ω, c i ω ≤ 1)
    (hlim : ∀ᵐ ω ∂Q, Tendsto (fun i ↦ c i ω) l (𝓝 1))
    (hP : ∀ᶠ i in l, ∃ P ∈ S, ν.withDensity (c i) ≤ P) :
    klInf Q S ≤ klIntegral Q ν := by
  rcases eq_or_ne (klIntegral Q ν) ⊤ with hQν | hQν
  · rw [hQν]
    exact le_top
  have hlog : Tendsto (fun θ : ℝ≥0∞ ↦ ENNReal.log (1 - θ)⁻¹) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun θ : ℝ≥0∞ ↦ ENNReal.log (1 - θ)⁻¹) (𝓝 0) (𝓝 (ENNReal.log (1 - 0)⁻¹)) :=
      (ENNReal.continuous_log.tendsto _).comp ((continuous_inv.tendsto _).comp
        ((ENNReal.continuous_sub_left ENNReal.one_ne_top).tendsto 0))
    rw [tsub_zero, inv_one, ENNReal.log_one] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hsum := EReal.Tendsto.add (tendsto_const_nhds (x := klIntegral Q ν)) hlog
    (.inl hQν) (.inl (klIntegral_ne_bot Q ν))
  rw [add_zero] at hsum
  refine ge_of_tendsto hsum ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with θ hθ
  exact klInf_le_klIntegral_add_log_inv_one_sub hS hSc hQ hν hQν hc hc1 hlim hP hθ.1.ne' hθ.2

end ProbabilityTheory
