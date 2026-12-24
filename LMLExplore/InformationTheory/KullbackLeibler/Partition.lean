/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
import LMLExplore.MeasureTheory.Function.EssSup
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.InformationTheory.KullbackLeibler.Projection
import TauCeti.Probability.Moments.Azuma

/-!
# The relative entropy lost along a partition or a map

The relative entropy decreases along a measurable map `g`:
`klDiv (μ.map g) (ν.map g) ≤ klDiv μ ν` (`InformationTheory.klDiv_map_le`). This file bounds the
loss when the log-density of `μ` with respect to `ν` varies little on the fibers of `g`. If it stays
within `Δ (g x) / 2` of a measurable function of `g x`, then
`klDiv μ ν ≤ klDiv (μ.map g) (ν.map g) + ∫ Δ (g x) ^ 2 / 8 ∂μ`,
for finite measures that are absolutely continuous with respect to each other, on any measurable
space, infinite values included. A measurable map to a countable type with measurable singletons is
a countable measurable partition, on the cells of which it is enough to bound the oscillation of the
log-density by `Δ`.

## Main statements

* `InformationTheory.klDiv_le_klDiv_map_add_lintegral_of_abs_llr_sub_le`: the bound for a measurable
  map to any measurable space.
* `InformationTheory.klDiv_le_klDiv_map_add_lintegral_of_abs_llr_sub_llr_le`: the bound for a
  countable partition, with a bound on the oscillation that depends on the cell.
* `InformationTheory.klDiv_le_klDiv_map_add_of_abs_sub_le`: for a probability measure `μ` with
  density `exp ∘ G` with respect to `ν`, a countable partition on the cells of which `G` has
  oscillation at most `Δ` loses at most `Δ ^ 2 / 8`.

## Implementation notes

The loss is the relative entropy from `μ` to Tau Ceti's `ν.fitLaw g (μ.map g)`, the measure `ν`
reweighted along `g` so that `g` has the same law as under `μ`
(`TauCeti.klDiv_eq_klDiv_map_add_klDiv_fitLaw`) [Csi75]. This reduces the bound to two measures
under which `g` has the same law. Conditionally on `g`, it would then be Hoeffding's lemma for the
log-density. To use no regular conditional law, we bound the integrand `klFun (exp l)` of the
relative entropy at a log-density `l ∈ [c - a, c + a]` by `exp l * a ^ 2 / 2 + b * (exp l - 1)`,
where `b` depends on `a` and `c` only. With `a` and `c` functions of `g x`, so is `b`, and the
integral of the second term is zero. A suitable `b` comes from the chord of the exponential, and the
constant `a ^ 2 / 2 = (2 * a) ^ 2 / 8` from Hoeffding's lemma for a law on two points, in the form
of Tau Ceti's `TauCeti.Probability.chord_le_exp`.

Two hypotheses cannot be dropped.
* `ν ≪ μ`: for probability measures with `ν = (1 - ε) • μ + ε • ρ`, `0 < ε < 1` and `ρ` singular
  to `μ`, the function `llr μ ν` is `μ`-almost everywhere constant, but a constant map `g` loses
  `log (1 / (1 - ε))`.
* For a map `g` to an uncountable space, the log-density has to be close to a *measurable* function
  of `g x`. A bound on its oscillation on every fiber is not enough: on a nonmeasurable subset of
  `[0, 1] × {0, 1}` with the traces of the product σ-algebra and of a product law, the first
  coordinate can be both injective and independent of the second one. A log-density that is a
  function of the second coordinate then has oscillation zero on the fibers of the first one, which
  loses all the relative entropy.

The file is adapted from
`EValuesResearch/ForLMLExplore/InformationTheory/KullbackLeibler/Partition.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, which has the case of a finite partition,
probability measures and a constant `Δ`, with a proof cell by cell.

## References

* [Csi75] I. Csiszár, *I-divergence geometry of probability distributions and minimization
  problems*, Ann. Probab. 3 (1975), 146–158.
* W. Hoeffding, *Probability inequalities for sums of bounded random variables*, Journal of the
  American Statistical Association 58 (1963), 13–30.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace InformationTheory

/-! ### The pointwise inequality -/

/-- Hoeffding's lemma for the two-point laws on an interval of length `2 * a`, at the law for which
it is the tightest: `r * cosh a ≤ 1 + log r + a ^ 2 / 2` for `r = a / sinh a` and `0 < a`. -/
private lemma div_sinh_mul_cosh_le {a : ℝ} (ha : 0 < a) :
    a / Real.sinh a * Real.cosh a ≤ 1 + Real.log (a / Real.sinh a) + a ^ 2 / 2 := by
  have hs : 0 < Real.sinh a := Real.sinh_pos_iff.2 ha
  have hr : 0 < a / Real.sinh a := div_pos ha hs
  have hrs : a / Real.sinh a * Real.sinh a = a := div_mul_cancel₀ a hs.ne'
  generalize a / Real.sinh a = r at hr hrs ⊢
  obtain ⟨t, ht⟩ : ∃ t, t = r * Real.cosh a - 1 := ⟨_, rfl⟩
  -- The interval `[-a + t, a + t]` contains `0`: this is the inequality `h` at `a` and at `-a`.
  have h (x : ℝ) : x * (Real.cosh x - Real.sinh x) ≤ Real.sinh x := by
    have h' := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2 * x)) (Real.exp_pos (-x)).le
    rw [← Real.exp_add, show 2 * x + -x = x by ring] at h'
    rw [Real.cosh_sub_sinh, Real.sinh_eq]
    linarith
  have ht₁ := mul_le_mul_of_nonneg_left (h a) hr.le
  have ht₂ := mul_le_mul_of_nonneg_left (h (-a)) hr.le
  rw [Real.cosh_neg, Real.sinh_neg] at ht₂
  have hchord := TauCeti.Probability.chord_le_exp (a := -a + t) (b := a + t) (by nlinarith)
    (by nlinarith) (by linarith) 1
  -- The chord of the exponential over this interval has the value `exp t / r` at `0`.
  have hl : ((a + t) * Real.exp (1 * (-a + t)) - (-a + t) * Real.exp (1 * (a + t))) /
      (a + t - (-a + t)) = Real.exp (t - Real.log r) := by
    rw [Real.exp_sub, Real.exp_log hr, div_eq_div_iff (by linarith) hr.ne']
    simp only [one_mul, Real.exp_add, ← Real.cosh_add_sinh a, ← Real.cosh_sub_sinh a]
    linear_combination -(2 * a * Real.exp t) * ht - 2 * t * Real.exp t * hrs
  have hr' : (‖a + t - (-a + t)‖₊ / 2 : ℝ) ^ 2 * 1 ^ 2 / 2 = a ^ 2 / 2 := by
    rw [coe_nnNorm, Real.norm_eq_abs, div_pow, sq_abs]
    ring
  rw [hl, hr', Real.exp_le_exp] at hchord
  linarith

/-- There is a measurable `r : ℝ → ℝ`, with values in `(0, 1]` on `[0, ∞)`, such that
`x + r a * exp (-x) ≤ 1 + log (r a) + a ^ 2 / 2` for all `x ∈ [-a, a]`. -/
private lemma exists_measurable_add_mul_exp_le : ∃ r : ℝ → ℝ, Measurable r ∧
    ∀ a, 0 ≤ a → 0 < r a ∧ r a ≤ 1 ∧
      ∀ x, |x| ≤ a → x + r a * Real.exp (-x) ≤ 1 + Real.log (r a) + a ^ 2 / 2 := by
  refine ⟨fun a ↦ if a = 0 then 1 else a / Real.sinh a,
    .ite (measurableSet_singleton 0) measurable_const
      (measurable_id.div Real.measurable_sinh), fun a ha ↦ ?_⟩
  rcases ha.eq_or_lt with rfl | ha
  · simp +contextual
  simp only [ha.ne', ite_false]
  have hs : 0 < Real.sinh a := Real.sinh_pos_iff.2 ha
  refine ⟨div_pos ha hs, (div_le_one hs).2 (Real.self_le_sinh_iff.2 ha.le), fun x hx ↦ ?_⟩
  have h := Real.exp_mul_le_cosh_add_mul_sinh (t := -x / a)
    (by rwa [abs_div, abs_neg, abs_of_pos ha, div_le_one ha]) a
  rw [div_mul_cancel₀ _ ha.ne'] at h
  calc x + a / Real.sinh a * Real.exp (-x)
  _ ≤ x + a / Real.sinh a * (Real.cosh a + -x / a * Real.sinh a) := by gcongr
  _ = a / Real.sinh a * Real.cosh a := by field_simp; ring
  _ ≤ _ := div_sinh_mul_cosh_le ha

/-- There is a measurable `k ≥ 0` such that, for all `l ∈ [c - a, c + a]`,
`klFun (exp l) ≤ exp l * a ^ 2 / 2 + (k (a, c) - 1) * (exp l - 1)`, written here without
subtraction, and `k (a, c) ≤ exp l * (2 + a ^ 2)`. -/
private lemma exists_measurable_klFun_exp_add_le_real : ∃ k : ℝ × ℝ → ℝ, Measurable k ∧
    ∀ a c l, |l - c| ≤ a → 0 ≤ k (a, c) ∧
      klFun (Real.exp l) + (k (a, c) + Real.exp l) ≤
        Real.exp l * (a ^ 2 / 2 + k (a, c)) + 1 ∧
      k (a, c) ≤ Real.exp l * (2 * (1 + a ^ 2 / 2)) := by
  obtain ⟨r, hrm, hr⟩ := exists_measurable_add_mul_exp_le
  refine ⟨fun p ↦ r p.1 * Real.exp p.2, by fun_prop, fun a c l hl ↦ ?_⟩
  obtain ⟨hr₀, hr₁, h⟩ := hr a ((abs_nonneg _).trans hl)
  have h₁ := h _ hl
  have h₂ := Real.add_one_le_exp (Real.log (r a) + c)
  rw [Real.exp_add, Real.exp_log hr₀] at h₂
  have h₃ : Real.exp l * Real.exp (-(l - c)) = Real.exp c := by
    rw [← Real.exp_add]
    ring_nf
  -- The sum of `h₁` and `h₂`, multiplied by `exp l`.
  have h₄ : Real.exp l * (l + r a * Real.exp (-(l - c))) ≤
      Real.exp l * (a ^ 2 / 2 + r a * Real.exp c) :=
    mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos l).le
  refine ⟨by positivity, ?_, ?_⟩
  · rw [klFun_apply, Real.log_exp]
    linear_combination h₄ - r a * h₃
  · have h₅ : r a * Real.exp (-(l - c)) ≤ 2 * (1 + a ^ 2 / 2) := by
      nlinarith [Real.log_nonpos hr₀.le hr₁, (abs_le.1 hl).1, sq_nonneg (a - 1)]
    calc r a * Real.exp c
    _ = Real.exp l * (r a * Real.exp (-(l - c))) := by rw [← h₃]; ring
    _ ≤ _ := by gcongr

/-- The inequalities of `exists_measurable_klFun_exp_add_le_real` in `ℝ≥0∞`. -/
private lemma exists_measurable_klFun_exp_add_le : ∃ k : ℝ × ℝ → ℝ≥0∞, Measurable k ∧
    ∀ a c l, |l - c| ≤ a →
      ENNReal.ofReal (klFun (Real.exp l)) + (k (a, c) + ENNReal.ofReal (Real.exp l)) ≤
        ENNReal.ofReal (Real.exp l) * (ENNReal.ofReal (a ^ 2 / 2) + k (a, c)) + 1 ∧
      k (a, c) ≤ ENNReal.ofReal (Real.exp l) * (2 * (1 + ENNReal.ofReal (a ^ 2 / 2))) := by
  obtain ⟨k, hkm, hk⟩ := exists_measurable_klFun_exp_add_le_real
  refine ⟨fun p ↦ ENNReal.ofReal (k p), by fun_prop, fun a c l hl ↦ ?_⟩
  obtain ⟨hk₀, h₁, h₂⟩ := hk a c l hl
  have hkl : 0 ≤ klFun (Real.exp l) := klFun_nonneg (Real.exp_pos l).le
  constructor
  · simpa (disch := positivity) only [ENNReal.ofReal_add, ENNReal.ofReal_mul,
      ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal h₁
  · simpa (disch := positivity) only [ENNReal.ofReal_add, ENNReal.ofReal_mul,
      ENNReal.ofReal_one, ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal h₂

/-! ### The loss of relative entropy -/

variable {Ω 𝓨 ι : Type*} {mΩ : MeasurableSpace Ω} {m𝓨 : MeasurableSpace 𝓨} {μ ν : Measure Ω}

/-- The case of two measures under which `g` has the same law: if `llr μ ν` is within `a (g x)` of
`c (g x)`, then `klDiv μ ν` is at most the integral of `a (g x) ^ 2 / 2`. -/
private lemma klDiv_le_lintegral_of_map_eq [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ ≪ ν)
    (hνμ : ν ≪ μ) {g : Ω → 𝓨} (hg : Measurable g) (hmap : μ.map g = ν.map g)
    {c a : 𝓨 → ℝ} (hc : AEMeasurable c (ν.map g)) (ha : AEMeasurable a (ν.map g))
    (h : ∀ᵐ x ∂ν, |llr μ ν x - c (g x)| ≤ a (g x)) :
    klDiv μ ν ≤ ∫⁻ x, ENNReal.ofReal (a (g x) ^ 2 / 2) ∂μ := by
  rcases eq_or_ne (∫⁻ x, ENNReal.ofReal (a (g x) ^ 2 / 2) ∂μ) ∞ with htop | htop
  · exact htop ▸ le_top
  obtain ⟨k, hkm, hk⟩ := exists_measurable_klFun_exp_add_le
  have hkm' : AEMeasurable (fun y ↦ k (a y, c y)) (ν.map g) := by fun_prop
  have hkg : AEMeasurable (fun x ↦ k (a (g x), c (g x))) ν := hkm'.comp_measurable hg
  have hag : AEMeasurable (fun x ↦ a (g x)) ν := ha.comp_measurable hg
  -- Step 1: the pointwise inequalities, for the density `exp (llr μ ν)`.
  have hpt : ∀ᵐ x ∂ν,
      ENNReal.ofReal (klFun (μ.rnDeriv ν x).toReal) + (k (a (g x), c (g x)) + μ.rnDeriv ν x) ≤
        μ.rnDeriv ν x * (ENNReal.ofReal (a (g x) ^ 2 / 2) + k (a (g x), c (g x))) + 1 ∧
      k (a (g x), c (g x)) ≤
        μ.rnDeriv ν x * (2 * (1 + ENNReal.ofReal (a (g x) ^ 2 / 2))) := by
    filter_upwards [h, exp_llr_of_ac' μ ν hνμ, μ.rnDeriv_lt_top ν] with x hx hexp hlt
    simpa only [hexp, ENNReal.ofReal_toReal hlt.ne] using hk _ _ _ hx
  -- Step 2: the correction `k` has the same finite integral under the two measures.
  have hkμ : ∫⁻ x, k (a (g x), c (g x)) ∂ν = ∫⁻ x, k (a (g x), c (g x)) ∂μ := by
    rw [← lintegral_map' hkm' hg.aemeasurable, ← hmap,
      lintegral_map' (hmap ▸ hkm') hg.aemeasurable]
  have hk_top : ∫⁻ x, k (a (g x), c (g x)) ∂μ ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (hkμ ▸ lintegral_mono_ae (hpt.mono fun x hx ↦ hx.2))
    rw [lintegral_rnDeriv_mul hμν (by fun_prop), lintegral_const_mul' _ _ (by simp),
      lintegral_add_left measurable_const, lintegral_one]
    finiteness
  -- Step 3: integrate the first inequality and subtract the finite terms.
  have huniv : μ univ = ν univ := by
    simpa [Measure.map_apply hg .univ] using congr($hmap univ)
  have hle := lintegral_mono_ae (hpt.mono fun x hx ↦ hx.1)
  rw [lintegral_add_right' _ (by fun_prop), lintegral_add_left' hkg,
    lintegral_add_right' _ (by fun_prop), lintegral_rnDeriv_mul hμν (by fun_prop)] at hle
  rw [lintegral_add_right' _ (hkg.mono_ac hμν), Measure.lintegral_rnDeriv hμν,
    lintegral_one] at hle
  rw [hkμ, ← huniv, add_assoc] at hle
  rw [klDiv_eq_lintegral_klFun_of_ac hμν]
  exact (ENNReal.add_le_add_iff_right (by finiteness)).1 hle

/-- **The relative entropy lost along a measurable map.** Let `μ` and `ν` be finite measures,
absolutely continuous with respect to each other, and let `g` be a measurable map to any measurable
space. If the log-likelihood ratio `llr μ ν x` is `μ`-almost everywhere within `Δ (g x) / 2` of
`c (g x)`, for almost everywhere measurable functions `c` and `Δ`, then `klDiv μ ν` exceeds the
relative entropy `klDiv (μ.map g) (ν.map g)` of the images by at most the integral under `μ` of
`Δ (g x) ^ 2 / 8`. -/
theorem klDiv_le_klDiv_map_add_lintegral_of_abs_llr_sub_le [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμν : μ ≪ ν) (hνμ : ν ≪ μ) {g : Ω → 𝓨} (hg : Measurable g) {c Δ : 𝓨 → ℝ}
    (hc : AEMeasurable c (μ.map g)) (hΔ : AEMeasurable Δ (μ.map g))
    (h : ∀ᵐ x ∂μ, |llr μ ν x - c (g x)| ≤ Δ (g x) / 2) :
    klDiv μ ν ≤ klDiv (μ.map g) (ν.map g) + ∫⁻ x, ENNReal.ofReal (Δ (g x) ^ 2 / 8) ∂μ := by
  have := ν.isFiniteMeasure_fitLaw (μ := μ.map g) hg
  have hμ : μ ≪ ν.fitLaw g (μ.map g) := (Measure.absolutelyContinuous_fitLaw_iff hg rfl).2 hμν
  have hν : ν.fitLaw g (μ.map g) ≪ μ := Measure.fitLaw_absolutelyContinuous.trans hνμ
  have hmap : μ.map g = (ν.fitLaw g (μ.map g)).map g :=
    (Measure.map_fitLaw_of_absolutelyContinuous hg (hμν.map hg)).symm
  rw [TauCeti.klDiv_eq_klDiv_map_add_klDiv_fitLaw hg rfl]
  gcongr
  -- The reweighting along `g` subtracts a function of `g x` from the log-likelihood ratio.
  have hllr : ∀ᵐ x ∂μ, |llr μ (ν.fitLaw g (μ.map g)) x -
      (c (g x) - llr (μ.map g) (ν.map g) (g x))| ≤ Δ (g x) / 2 := by
    filter_upwards [h, TauCeti.llr_add_llr hμ hμν,
      hμν.ae_le (Measure.rnDeriv_fitLaw (π := ν) (μ := μ.map g) hg)] with x hx h₁ h₂
    have h₃ : llr (ν.fitLaw g (μ.map g)) ν x = llr (μ.map g) (ν.map g) (g x) := by
      simp only [llr_def, h₂]
    rw [Pi.add_apply, h₃] at h₁
    convert hx using 2
    linarith
  refine (klDiv_le_lintegral_of_map_eq hμ hν hg hmap (a := fun y ↦ Δ y / 2)
    (c := fun y ↦ c y - llr (μ.map g) (ν.map g) y) (hmap ▸ hc.sub (measurable_llr _ _).aemeasurable)
    (hmap ▸ hΔ.div_const 2) (hν.ae_le hllr)).trans_eq ?_
  congr! 3 with x
  ring

/-- **The relative entropy lost along a countable partition.** Let `μ` and `ν` be finite measures,
absolutely continuous with respect to each other, and let `f` be a measurable map to a countable
type with measurable singletons, the cells of the partition being the sets `f ⁻¹' {i}`. If the
log-likelihood ratio `llr μ ν` has oscillation at most `Δ i` on the cell of `i`, up to `μ`-null
sets, then `klDiv μ ν` exceeds the relative entropy `klDiv (μ.map f) (ν.map f)` of the laws of the
cells by at most the integral under `μ` of `Δ (f x) ^ 2 / 8`. -/
theorem klDiv_le_klDiv_map_add_lintegral_of_abs_llr_sub_llr_le [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ ≪ ν)
    (hνμ : ν ≪ μ) {f : Ω → ι} (hf : Measurable f) {Δ : ι → ℝ}
    (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, f x = f y → |llr μ ν x - llr μ ν y| ≤ Δ (f x)) :
    klDiv μ ν ≤ klDiv (μ.map f) (ν.map f) + ∫⁻ x, ENNReal.ofReal (Δ (f x) ^ 2 / 8) ∂μ := by
  have hcell (i : ι) : ∃ c, ∀ᵐ x ∂μ, f x = i → |llr μ ν x - c| ≤ Δ i / 2 := by
    have hi : MeasurableSet {x | f x = i} := hf (measurableSet_singleton i)
    have hosc : ∀ᵐ x ∂μ.restrict {x | f x = i}, ∀ᵐ y ∂μ.restrict {x | f x = i},
        |llr μ ν x - llr μ ν y| ≤ Δ i := by
      refine (ae_restrict_iff' hi).2 (h.mono fun x hx hxi ↦ ?_)
      refine (ae_restrict_iff' hi).2 (hx.mono fun y hy hyi ↦ ?_)
      rw [mem_ofPred_eq] at hxi hyi
      exact hxi ▸ hy (hxi.trans hyi.symm)
    exact (exists_ae_abs_sub_le_div_two hosc).imp fun c hc ↦ (ae_restrict_iff' hi).1 hc
  choose c hc using hcell
  refine klDiv_le_klDiv_map_add_lintegral_of_abs_llr_sub_le hμν hνμ hf (c := c)
    (measurable_of_countable _).aemeasurable (measurable_of_countable _).aemeasurable ?_
  filter_upwards [ae_all_iff.2 hc] with x hx using hx (f x) rfl

/-- **The relative entropy lost along a countable partition**, for a bounded oscillation of the
log-density. Let `μ` be a probability measure with density `exp ∘ G` with respect to a finite
measure `ν`, where `G` is almost everywhere measurable, and let `f` be a measurable map to a
countable type with measurable singletons. If `G` has oscillation at most `Δ` on each cell
`f ⁻¹' {i}`, up to `ν`-null sets, then `klDiv μ ν` exceeds the relative entropy
`klDiv (μ.map f) (ν.map f)` of the laws of the cells by at most `Δ ^ 2 / 8`. -/
theorem klDiv_le_klDiv_map_add_of_abs_sub_le [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [IsProbabilityMeasure μ] [IsFiniteMeasure ν] {G : Ω → ℝ}
    (hG : AEMeasurable G ν) (hμ : μ = ν.withDensity fun x ↦ ENNReal.ofReal (Real.exp (G x)))
    {f : Ω → ι} (hf : Measurable f) {Δ : ℝ}
    (hΔ : ∀ᵐ x ∂ν, ∀ᵐ y ∂ν, f x = f y → |G x - G y| ≤ Δ) :
    klDiv μ ν ≤ klDiv (μ.map f) (ν.map f) + ENNReal.ofReal (Δ ^ 2 / 8) := by
  have hμν : μ ≪ ν := hμ ▸ withDensity_absolutelyContinuous _ _
  have hνμ : ν ≪ μ := hμ ▸ withDensity_absolutelyContinuous' (by fun_prop)
    (.of_forall fun x ↦ by simp [Real.exp_pos])
  have hllr : llr μ ν =ᵐ[μ] G := hμν.ae_le (hμ ▸ TauCeti.llr_withDensity_exp hG)
  refine (klDiv_le_klDiv_map_add_lintegral_of_abs_llr_sub_llr_le hμν hνμ hf (Δ := fun _ ↦ Δ)
    ?_).trans_eq (by simp)
  filter_upwards [hllr, hμν.ae_le hΔ] with x hx hxΔ
  filter_upwards [hllr, hμν.ae_le hxΔ] with y hy hxy
  rwa [hx, hy]

end InformationTheory
