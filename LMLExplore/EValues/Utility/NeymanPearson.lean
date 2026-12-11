/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Statlib.EValues.RIPr
import LMLExplore.EValues.EffectiveSet.Density
import LMLExplore.MeasureTheory.Function.L2Selector
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Composite Neyman–Pearson lemma

A level-`α` randomized test is an e-variable bounded by `α⁻¹`, after division by `α`.
Against a single alternative, a likelihood-ratio threshold relative to an effective null,
with complementary slackness, certifies that a capped e-variable maximizes power.

## References

* Nick W. Koning, *How e-values generalize hypothesis testing: a Neyman–Pearson lemma for
  the e-value*, arXiv:2409.05654v10, Corollary 6.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {S : Set (Measure Ω)}
  {Q P : Measure Ω} {X Y : Ω → ℝ≥0∞}

private lemma add_mul_le_add_mul_of_threshold {c d x y : ℝ≥0∞} (hc : c ≠ ⊤) (hd : d ≠ ⊤)
    (hx : x ≤ c) (hy : y ≤ c) (h_lt : d < 1 → x = c) (h_gt : 1 < d → x = 0) :
    y + d * x ≤ x + d * y := by
  have hx_fin := ne_top_of_le_ne_top hc hx
  have hy_fin := ne_top_of_le_ne_top hc hy
  have hdx_fin := ENNReal.mul_ne_top hd hx_fin
  have hdy_fin := ENNReal.mul_ne_top hd hy_fin
  apply (ENNReal.toReal_le_toReal
    (ENNReal.add_ne_top.mpr ⟨hy_fin, hdx_fin⟩) (ENNReal.add_ne_top.mpr ⟨hx_fin, hdy_fin⟩)).mp
  rw [ENNReal.toReal_add hy_fin hdx_fin, ENNReal.toReal_add hx_fin hdy_fin]
  simp only [ENNReal.toReal_mul]
  rcases lt_trichotomy d 1 with h | rfl | h
  · have h_d : d.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top h.le
    rw [h_lt h]
    nlinarith only [mul_nonneg (sub_nonneg.mpr h_d)
      (sub_nonneg.mpr (ENNReal.toReal_mono hc hy))]
  · simp [add_comm]
  · have h_d : 1 ≤ d.toReal := by simpa using ENNReal.toReal_mono hd h.le
    rw [h_gt h]
    simp only [ENNReal.toReal_zero, mul_zero, add_zero, zero_add]
    nlinarith only [mul_nonneg (sub_nonneg.mpr h_d) (ENNReal.toReal_nonneg (a := y))]

private lemma lintegral_mul_rnDeriv [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hPQ : P ≪ Q) (hY : Measurable Y) (lam : ℝ≥0) :
    (∫⁻ ω, ((lam : ℝ≥0∞) * P.rnDeriv Q ω) * Y ω ∂Q) = lam * ∫⁻ ω, Y ω ∂P := by
  simp_rw [mul_assoc]
  have hm : Measurable (fun ω ↦ P.rnDeriv Q ω * Y ω) :=
    (P.measurable_rnDeriv Q).mul hY
  rw [lintegral_const_mul _ hm, lintegral_rnDeriv_mul hPQ hY.aemeasurable]

/-- An effective-null likelihood-ratio threshold with complementary slackness certifies maximum
capped power. The test can take any value between zero and the cap on the tie set, subject to
validity. -/
theorem IsEVar.lintegral_min_le_of_threshold [IsFiniteMeasure Q]
    (hS : ∀ μ ∈ S, μ univ ≤ 1) (hX : IsEVar X S) (hY : IsEVar Y S)
    {c : ℝ≥0∞} (hc : c ≠ ⊤) (hcap : ∀ ω, X ω ≤ c)
    (hP : P ∈ effectiveSet S) (hPQ : P ≪ Q) (lam : ℝ≥0)
    (hslack : lam = 0 ∨ (∫⁻ ω, X ω ∂P) = 1)
    (hthreshold : ∀ᵐ ω ∂Q,
      ((lam : ℝ≥0∞) * P.rnDeriv Q ω < 1 → X ω = c) ∧
        (1 < (lam : ℝ≥0∞) * P.rnDeriv Q ω → X ω = 0)) :
    (∫⁻ ω, min (Y ω) c ∂Q) ≤ ∫⁻ ω, X ω ∂Q := by
  let := isFiniteMeasure_of_mem_effectiveSet hS hP
  let d (ω : Ω) : ℝ≥0∞ := (lam : ℝ≥0∞) * P.rnDeriv Q ω
  let Z (ω : Ω) : ℝ≥0∞ := min (Y ω) c
  have hZ : IsEVar Z S := hY.mono (hY.measurable.min measurable_const) fun ω ↦ min_le_left _ _
  have hZbudget := mem_effectiveSet_iff.mp hP _ hZ
  have hXbudget := mem_effectiveSet_iff.mp hP _ hX
  have hd : Measurable d := (P.measurable_rnDeriv Q).const_mul _
  have hcost : (∫⁻ ω, d ω * Z ω ∂Q) ≤ ∫⁻ ω, d ω * X ω ∂Q := by
    rw [lintegral_mul_rnDeriv hPQ hZ.measurable, lintegral_mul_rnDeriv hPQ hX.measurable]
    rcases hslack with rfl | h
    · simp
    · rw [h]
      gcongr
  have hcost_fin : (∫⁻ ω, d ω * X ω ∂Q) ≠ ⊤ := by
    rw [lintegral_mul_rnDeriv hPQ hX.measurable]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top hXbudget)
  have hpoint : (fun ω ↦ Z ω + d ω * X ω) ≤ᵐ[Q] fun ω ↦ X ω + d ω * Z ω := by
    filter_upwards [hthreshold, P.rnDeriv_ne_top Q] with ω hω hdω
    exact add_mul_le_add_mul_of_threshold hc (ENNReal.mul_ne_top ENNReal.coe_ne_top hdω)
      (hcap ω) (min_le_right _ _) hω.1 hω.2
  have hint := lintegral_mono_ae hpoint
  rw [lintegral_add_left hZ.measurable, lintegral_add_left hX.measurable] at hint
  exact (ENNReal.add_le_add_iff_right hcost_fin).mp
    (hint.trans (add_le_add_right hcost _))

private lemma integral_direction_nonpos [IsFiniteMeasure Q]
    (hX : IsEVar X S) (hY : IsEVar Y S) {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hcap : ∀ ω, X ω ≤ c) {n : ℕ} (hYcap : ∀ ω, Y ω ≤ n)
    (hOpt : ∀ Z, IsEVar Z S → (∫⁻ ω, min (Z ω) c ∂Q) ≤ ∫⁻ ω, X ω ∂Q) :
    (∫ ω, if X ω < c then (Y ω).toReal - (X ω).toReal
      else min ((Y ω).toReal - (X ω).toReal) 0 ∂Q) ≤ 0 := by
  -- Step 1: Rewrite the capped difference quotient as a minimum and find its right limit.
  let d (ω : Ω) : ℝ := (Y ω).toReal - (X ω).toReal
  let f (t : ℝ) (ω : Ω) : ℝ := min (d ω) ((c.toReal - (X ω).toReal) / t)
  let g (ω : Ω) : ℝ := if X ω < c then d ω else min (d ω) 0
  let l := 𝓝[Set.Ioi (0 : ℝ)] 0
  have hd : Measurable d := hY.measurable.ennreal_toReal.sub hX.measurable.ennreal_toReal
  have hf (t : ℝ) : Measurable (f t) :=
    hd.min ((measurable_const.sub hX.measurable.ennreal_toReal).div_const t)
  have hXfin (ω : Ω) : X ω ≠ ⊤ := ne_top_of_le_ne_top hc (hcap ω)
  have hYfin (ω : Ω) : Y ω ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (hYcap ω)
  have hnonneg (ω : Ω) : 0 ≤ c.toReal - (X ω).toReal :=
    sub_nonneg.mpr (ENNReal.toReal_mono hc (hcap ω))
  have hpos : ∀ᶠ t : ℝ in l, 0 < t := self_mem_nhdsWithin
  have ht_one : ∀ᶠ t : ℝ in l, t ≤ 1 :=
    (eventually_le_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  have hdom : ∀ᶠ t : ℝ in l, ∀ᵐ ω ∂Q, ‖f t ω‖ ≤ (n : ℝ) + c.toReal := by
    filter_upwards [hpos] with t ht
    refine ae_of_all _ fun ω ↦ ?_
    have hXle := ENNReal.toReal_mono hc (hcap ω)
    have hYle : (Y ω).toReal ≤ n := by
      simpa using ENNReal.toReal_mono (ENNReal.natCast_ne_top n) (hYcap ω)
    have hf' : -(n + c.toReal) ≤ f t ω := le_min
      (by
        dsimp [d]
        linarith only [hXle, ENNReal.toReal_nonneg (a := Y ω), Nat.cast_nonneg (α := ℝ) n])
      (le_trans (neg_nonpos.mpr (by positivity : 0 ≤ (n : ℝ) + c.toReal))
        (div_nonneg (hnonneg ω) ht.le))
    have hf'' : f t ω ≤ n + c.toReal := (min_le_left _ _).trans (by
      dsimp [d]
      linarith only [hYle, ENNReal.toReal_nonneg (a := X ω), ENNReal.toReal_nonneg (a := c)])
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨hf', hf''⟩
  have hlim : ∀ᵐ ω ∂Q, Tendsto (fun t ↦ f t ω) l (𝓝 (g ω)) := by
    refine ae_of_all _ fun ω ↦ ?_
    by_cases hw : X ω < c
    · have hδ : 0 < c.toReal - (X ω).toReal :=
        sub_pos.mpr ((ENNReal.toReal_lt_toReal (hXfin ω) hc).mpr hw)
      have hd' : 0 < max (d ω) 1 := zero_lt_one.trans_le (le_max_right _ _)
      have hte : ∀ᶠ t : ℝ in l, t ≤ (c.toReal - (X ω).toReal) / max (d ω) 1 :=
        (eventually_le_nhds (div_pos hδ hd')).filter_mono nhdsWithin_le_nhds
      have hh : g ω = d ω := ite_eq_left hw
      rw [hh]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hpos, hte] with t ht hp
      have hm := (le_div_iff₀ hd').mp hp
      have hle : d ω ≤ (c.toReal - (X ω).toReal) / t := by
        apply (le_div_iff₀ ht).mpr
        rw [mul_comm]
        exact (mul_le_mul_of_nonneg_left (le_max_left _ _) ht.le).trans hm
      exact (min_eq_left hle).symm
    · have heq : X ω = c := (hcap ω).antisymm (le_of_not_gt hw)
      have hg : g ω = min (d ω) 0 := ite_eq_right hw
      rw [hg]
      refine tendsto_const_nhds.congr' (Eventually.of_forall fun t ↦ ?_)
      simp only [f, heq, sub_self, zero_div]
  -- Step 2: Exchange the right limit and the integral by dominated convergence.
  have hconv := tendsto_integral_filter_of_dominated_convergence (μ := Q)
    (fun _ ↦ (n : ℝ) + c.toReal)
    (Eventually.of_forall fun t ↦ (hf t).aestronglyMeasurable) hdom
    (integrable_const _) hlim
  -- Step 3: Optimality bounds the integrated quotient above by zero.
  have hCapInt : (∫⁻ _ : Ω, c ∂Q) ≠ ⊤ := by
    rw [lintegral_const]
    exact ENNReal.mul_ne_top hc (measure_ne_top Q univ)
  have hXInt := ne_top_of_le_ne_top hCapInt (lintegral_mono hcap)
  have hle : ∀ᶠ t : ℝ in l, (∫ ω, f t ω ∂Q) ≤ 0 := by
    filter_upwards [hpos, ht_one, hdom] with t ht ht1 hdom_t
    let a := ENNReal.ofReal (1 - t)
    let b := ENNReal.ofReal t
    let Z (ω : Ω) : ℝ≥0∞ := a * X ω + b * Y ω
    have hab : a + b = 1 := by
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr ht1) ht.le]
      simp
    have hZ : IsEVar Z S :=
      convex_isEVar S hX hY (a := a) (b := b) zero_le zero_le hab
    have hZfin (ω : Ω) : Z ω ≠ ⊤ := ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hXfin ω),
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hYfin ω)⟩
    have hZreal (ω : Ω) : (Z ω).toReal = (X ω).toReal + t * d ω := by
      rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hXfin ω))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hYfin ω))]
      simp only [ENNReal.toReal_mul]
      simp only [d, ENNReal.toReal_ofReal (sub_nonneg.mpr ht1), ENNReal.toReal_ofReal ht.le]
      ring
    let W (ω : Ω) : ℝ≥0∞ := min (Z ω) c
    have hWm : Measurable W := hZ.measurable.min measurable_const
    have hWfin (ω : Ω) : W ω ≠ ⊤ := ne_top_of_le_ne_top hc (min_le_right _ _)
    have hWreal (ω : Ω) : (W ω).toReal = (X ω).toReal + t * f t ω := by
      rw [ENNReal.toReal_min (hZfin ω) hc, hZreal]
      dsimp [f]
      rw [mul_min_of_nonneg _ _ ht.le, add_min, mul_div_cancel₀ _ ht.ne']
      congr 1
      ring
    have hWI : Integrable (fun ω ↦ (W ω).toReal) Q :=
      integrable_toReal_of_lintegral_ne_top hWm.aemeasurable
        (ne_top_of_le_ne_top hCapInt (lintegral_mono fun _ ↦ min_le_right _ c))
    have hXI : Integrable (fun ω ↦ (X ω).toReal) Q :=
      integrable_toReal_of_lintegral_ne_top hX.measurable.aemeasurable
        hXInt
    have hF : Integrable (f t) Q := Integrable.mono' (integrable_const ((n : ℝ) + c.toReal))
      (hf t).aestronglyMeasurable hdom_t
    have hWO : (∫ ω, (W ω).toReal ∂Q) ≤ ∫ ω, (X ω).toReal ∂Q := by
      rw [integral_toReal hWm.aemeasurable (ae_of_all _ fun ω ↦ (hWfin ω).lt_top),
        integral_toReal hX.measurable.aemeasurable (ae_of_all _ fun ω ↦ (hXfin ω).lt_top)]
      exact ENNReal.toReal_mono hXInt (hOpt Z hZ)
    have heq : (∫ ω, (W ω).toReal ∂Q) =
        (∫ ω, (X ω).toReal ∂Q) + t * ∫ ω, f t ω ∂Q := by
      simp_rw [hWreal]
      rw [integral_add hXI (hF.const_mul _), integral_const_mul]
    rw [heq] at hWO
    exact nonpos_of_mul_nonpos_right (by linarith only [hWO]) ht
  exact le_of_tendsto hconv hle

/-- Convex combinations of bounded e-variables stay bounded and convert to real pointwise
convex combinations. -/
private lemma exists_isEVar_toReal_convexCombination
    (hX : IsEVar X S) (hY : IsEVar Y S) {m n : ℕ}
    (hXb : ∀ ω, X ω ≤ m) (hYb : ∀ ω, Y ω ≤ n) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ∃ Z, IsEVar Z S ∧ (∀ ω, Z ω ≤ (m + n : ℕ)) ∧
      ∀ ω, (Z ω).toReal = a * (X ω).toReal + b * (Y ω).toReal := by
  let Z (ω : Ω) : ℝ≥0∞ := ENNReal.ofReal a * X ω + ENNReal.ofReal b * Y ω
  have ha' : ENNReal.ofReal a ≤ 1 := ENNReal.ofReal_le_one.mpr (by linarith only [hb, hab])
  have hb' : ENNReal.ofReal b ≤ 1 := ENNReal.ofReal_le_one.mpr (by linarith only [ha, hab])
  have hab' : ENNReal.ofReal a + ENNReal.ofReal b = 1 := by
    rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]
  refine ⟨Z, convex_isEVar S hX hY zero_le zero_le hab', ?_, fun ω ↦ ?_⟩
  · intro ω
    calc
      Z ω ≤ 1 * X ω + 1 * Y ω := by dsimp [Z]; gcongr
      _ ≤ (m + n : ℕ) := by simpa only [one_mul, Nat.cast_add] using add_le_add (hXb ω) (hYb ω)
  · have hx := ne_top_of_le_ne_top (ENNReal.natCast_ne_top m) (hXb ω)
    have hy := ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (hYb ω)
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hx)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hy)]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]

/-- Every capped directional inequality for bounded competitors can be satisfied by one
measurable slope between zero and one, equal to one where the proposed optimum is below
the cap. -/
private lemma exists_measurable_cappedSlope [IsFiniteMeasure Q]
    (hX : IsEVar X S) {c : ℝ≥0∞} (hc : c ≠ ⊤) (hcap : ∀ ω, X ω ≤ c)
    (hDirection : ∀ Y, IsEVar Y S → (∃ n : ℕ, ∀ ω, Y ω ≤ n) →
      (∫ ω, if X ω < c then (Y ω).toReal - (X ω).toReal
        else min ((Y ω).toReal - (X ω).toReal) 0 ∂Q) ≤ 0) :
    ∃ r : Ω → ℝ, Measurable r ∧ (∀ ω, r ω ∈ Icc (0 : ℝ) 1) ∧
      (∀ ω, X ω < c → r ω = 1) ∧
      ∀ Y, IsEVar Y S → (∃ n : ℕ, ∀ ω, Y ω ≤ n) →
        (∫ ω, r ω * ((Y ω).toReal - (X ω).toReal) ∂Q) ≤ 0 := by
  let Δ (Z : Ω → ℝ≥0∞) (ω : Ω) := (Z ω).toReal - (X ω).toReal
  let D : Set (Lp ℝ 2 Q) :=
    {v | ∃ Z, IsEVar Z S ∧ (∃ n : ℕ, ∀ ω, Z ω ≤ n) ∧ v =ᵐ[Q] Δ Z}
  have hD : Convex ℝ D := by
    rintro u ⟨U, hU, ⟨m, hm⟩, hu⟩ v ⟨V, hV, ⟨n, hn⟩, hv⟩ a b ha hb hab
    obtain ⟨Z, hZ, hzBound, hz⟩ := exists_isEVar_toReal_convexCombination hU hV hm hn ha hb hab
    refine ⟨Z, hZ, ⟨m + n, hzBound⟩, ?_⟩
    filter_upwards [Lp.coeFn_add (a • u) (b • v), Lp.coeFn_smul a u, Lp.coeFn_smul b v, hu, hv]
      with ω h₁ h₂ h₃ h₄ h₅
    simp only [h₁, h₂, h₃, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h₄, h₅, Δ, hz]
    nlinarith only [congrArg (· * (X ω).toReal) hab]
  let low (ω : Ω) : ℝ := if X ω < c then 1 else 0
  have hLow : Measurable low := measurable_const.ite
    (measurableSet_lt hX.measurable measurable_const) measurable_const
  have hLowBounds (ω : Ω) : low ω ∈ Icc (0 : ℝ) 1 := by
    unfold low
    split <;> simp
  have hInd (v : Lp ℝ 2 Q) (hv : v ∈ D) :
      (∫ ω, (if 0 ≤ v ω then low ω else 1) * v ω ∂Q) ≤ 0 := by
    obtain ⟨Z, hZ, hB, hEq⟩ := hv
    refine le_trans (le_of_eq (integral_congr_ae ?_)) (hDirection Z hZ hB)
    filter_upwards [hEq] with ω hw
    by_cases hlt : X ω < c
    · simp [hw, Δ, low, hlt]
    · by_cases hδ : 0 ≤ Δ Z ω
      · simp [hw, low, hlt, hδ, Δ]
      · simp [hw, low, hlt, hδ, min_eq_left (le_of_not_ge hδ), Δ]
  obtain ⟨r, hrMeas, hrBounds, hrAll⟩ :=
    MeasureTheory.exists_measurable_mem_Icc_integral_mul_nonpos hLow hLowBounds hD hInd
  refine ⟨r, hrMeas, fun ω ↦ ⟨(hLowBounds ω).1.trans (hrBounds ω).1, (hrBounds ω).2⟩, ?_, ?_⟩
  · intro ω hw
    exact (hrBounds ω).2.antisymm (by simpa [low, hw] using (hrBounds ω).1)
  · rintro Z hZ ⟨n, hn⟩
    have hm : Measurable (Δ Z) := hZ.measurable.ennreal_toReal.sub hX.measurable.ennreal_toReal
    have hB (ω : Ω) : Δ Z ω ∈ Icc (-(c.toReal + n)) (c.toReal + n) := by
      have hU := ENNReal.toReal_mono hc (hcap ω)
      have hV : (Z ω).toReal ≤ n := by
        simpa using ENNReal.toReal_mono (ENNReal.natCast_ne_top n) (hn ω)
      have (ω : Ω) : 0 ≤ (X ω).toReal := ENNReal.toReal_nonneg
      constructor
      · dsimp [Δ]
        linarith only [hU, ENNReal.toReal_nonneg (a := Z ω), Nat.cast_nonneg (α := ℝ) n]
      · dsimp [Δ]
        linarith only [this ω, hV, ENNReal.toReal_nonneg (a := c)]
    let hLp : MemLp (Δ Z) 2 Q := memLp_of_bounded (ae_of_all _ hB) hm.aestronglyMeasurable _
    let v := hLp.toLp (Δ Z)
    have hv : v ∈ D := ⟨Z, hZ, ⟨n, hn⟩, hLp.coeFn_toLp⟩
    refine le_trans (le_of_eq (integral_congr_ae ?_)) (hrAll v hv)
    filter_upwards [hLp.coeFn_toLp] with ω hω
    exact congrArg (r ω * ·) hω.symm

/-- A measurable weight between zero and one supports a bounded e-variable against all e-variables
if its expected weighted gain is nonpositive against bounded e-variables. -/
private theorem lintegral_ofReal_mul_le_of_bounded_comparison
    {S : Set (Measure Ω)} {Q : Measure Ω} [IsFiniteMeasure Q]
    {X : Ω → ℝ≥0∞} (hX : IsEVar X S) {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hcap : ∀ ω, X ω ≤ c) {r : Ω → ℝ} (hr : Measurable r)
    (hrRange : ∀ ω, r ω ∈ Icc 0 1)
    (hComparison : ∀ Y, IsEVar Y S → (∃ n : ℕ, ∀ ω, Y ω ≤ n) →
      (∫ ω, r ω * ((Y ω).toReal - (X ω).toReal) ∂Q) ≤ 0) :
    let s (ω : Ω) : ℝ≥0∞ := ENNReal.ofReal (r ω)
    (∫⁻ ω, s ω * X ω ∂Q) ≠ ⊤ ∧
      ∀ Y, IsEVar Y S → (∫⁻ ω, s ω * Y ω ∂Q) ≤ ∫⁻ ω, s ω * X ω ∂Q := by
  let s (ω : Ω) : ℝ≥0∞ := ENNReal.ofReal (r ω)
  have hs : Measurable s := ENNReal.measurable_ofReal.comp hr
  have hs_le (ω : Ω) : s ω ≤ 1 := ENNReal.ofReal_le_one.2 (hrRange ω).2
  have h_le {Z : Ω → ℝ≥0∞} {b : ℝ≥0∞} (hZ : ∀ ω, Z ω ≤ b) (ω : Ω) : s ω * Z ω ≤ b := by
    simpa only [one_mul] using mul_le_mul' (hs_le ω) (hZ ω)
  have h_bound {Z : Ω → ℝ≥0∞} {b : ℝ≥0∞} (hb : b ≠ ⊤) (hZ : ∀ ω, Z ω ≤ b) :
      (∫⁻ ω, s ω * Z ω ∂Q) ≠ ⊤ := by
    apply ne_top_of_le_ne_top _ (lintegral_mono (h_le hZ))
    rw [lintegral_const]
    exact ENNReal.mul_ne_top hb (measure_ne_top _ _)
  have hFin := h_bound hc hcap
  have h_toReal (Z : Ω → ℝ≥0∞) (ω : Ω) : (s ω * Z ω).toReal = r ω * (Z ω).toReal :=
    (ENNReal.toReal_mul ..).trans
      (congrArg (· * (Z ω).toReal) (ENNReal.toReal_ofReal (hrRange ω).1))
  have h_integrable {Z : Ω → ℝ≥0∞} (hZ : Measurable Z)
      (hZFin : (∫⁻ ω, s ω * Z ω ∂Q) ≠ ⊤) :
      Integrable (fun ω ↦ r ω * (Z ω).toReal) Q := by
    simpa only [Pi.mul_apply, h_toReal] using integrable_toReal_of_lintegral_ne_top
      (hs.mul hZ).aemeasurable hZFin
  have h_integral {Z : Ω → ℝ≥0∞} (hZ : Measurable Z) {b : ℝ≥0∞} (hb : b ≠ ⊤)
      (hZ_le : ∀ ω, Z ω ≤ b) :
      (∫ ω, r ω * (Z ω).toReal ∂Q) = (∫⁻ ω, s ω * Z ω ∂Q).toReal := by
    simpa only [Pi.mul_apply, h_toReal] using integral_toReal (hs.mul hZ).aemeasurable
      (ae_of_all Q fun ω ↦ (h_le hZ_le ω).trans_lt hb.lt_top)
  refine ⟨hFin, fun Y hY ↦ ?_⟩
  let Z (n : ℕ) (ω : Ω) : ℝ≥0∞ := min (Y ω) n
  have hZ_valid (n : ℕ) : IsEVar (Z n) S :=
    hY.mono (hY.measurable.min measurable_const) (fun _ ↦ min_le_left _ _)
  have hZ_le (n : ℕ) (ω : Ω) : Z n ω ≤ n := min_le_right _ _
  have hYZ : (∫⁻ ω, s ω * Y ω ∂Q) = ⨆ n, ∫⁻ ω, s ω * Z n ω ∂Q := by
    rw [← lintegral_iSup (f := fun n ω ↦ s ω * Z n ω) (fun n ↦ hs.mul (hZ_valid n).measurable)]
    · congr 1 with ω
      rw [← ENNReal.mul_iSup]
      simp only [Z, ← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
    · intro n m hnm ω
      dsimp only [Z]
      gcongr
  rw [hYZ]
  refine iSup_le fun n ↦ ?_
  have hZ_fin := h_bound (ENNReal.natCast_ne_top n) (hZ_le n)
  have hComp := hComparison (Z n) (hZ_valid n) ⟨n, hZ_le n⟩
  simp_rw [mul_sub] at hComp
  rw [integral_sub (h_integrable (hZ_valid n).measurable hZ_fin) (h_integrable hX.measurable hFin),
    sub_nonpos, h_integral (hZ_valid n).measurable (ENNReal.natCast_ne_top n) (hZ_le n),
    h_integral hX.measurable hc hcap] at hComp
  exact (ENNReal.toReal_le_toReal hZ_fin hFin).mp hComp

/-- For a capped e-variable, maximizing capped power over a composite null is equivalent
to a threshold certificate from an effective null measure. Where the density times the
multiplier equals one, validity and complementary slackness govern the choice of evidence.
Taking the cap to be `α⁻¹` gives the level-`α` randomized-test characterization. -/
theorem IsEVar.isMaxOn_lintegral_min_iff [IsFiniteMeasure Q]
    (hS : ∀ μ ∈ S, μ univ ≤ 1) (hX : IsEVar X S)
    {c : ℝ≥0∞} (hc : c ≠ ⊤) (hcap : ∀ ω, X ω ≤ c) :
    IsMaxOn (fun Y ↦ ∫⁻ ω, min (Y ω) c ∂Q) {Y | IsEVar Y S} X ↔
      ∃ (P : Measure Ω) (lam : ℝ≥0), P ∈ effectiveSet S ∧ P ≪ Q ∧
        (lam = 0 ∨ (∫⁻ ω, X ω ∂P) = 1) ∧
        ∀ᵐ ω ∂Q, ((lam : ℝ≥0∞) * P.rnDeriv Q ω < 1 → X ω = c) ∧
          (1 < (lam : ℝ≥0∞) * P.rnDeriv Q ω → X ω = 0) := by
  constructor
  · intro hmax
    have hOpt (Y : Ω → ℝ≥0∞) (hY : IsEVar Y S) :
        (∫⁻ ω, min (Y ω) c ∂Q) ≤ ∫⁻ ω, X ω ∂Q := by
      simpa only [min_eq_left (hcap _)] using isMaxOn_iff.mp hmax Y hY
    -- Step 1: Choose one measurable slope that pairs nonpositively with every bounded direction.
    obtain ⟨r, hrMeas, hrBounds, hrBelow, hrOpt⟩ :=
      exists_measurable_cappedSlope hX hc hcap fun Y hY ⟨_, hBound⟩ ↦
        integral_direction_nonpos hX hY hc hcap hBound hOpt
    -- Step 2: Extend the slope budget to all e-variables and normalize it to a measure.
    obtain ⟨hFin, hBudget⟩ := lintegral_ofReal_mul_le_of_bounded_comparison
      hX hc hcap hrMeas hrBounds hrOpt
    obtain ⟨P, lam, hP, hPQ, hSlack, hEq⟩ :=
      exists_mem_effectiveSet_mul_rnDeriv_ae_eq_of_lintegral_mul_le hS hX.measurable
        (ENNReal.measurable_ofReal.comp hrMeas) hFin hBudget
    -- Step 3: Below the cap the slope is one. The slope never exceeds one.
    refine ⟨P, lam, hP, hPQ, hSlack, ?_⟩
    filter_upwards [hEq] with ω hω
    constructor
    · intro hlt
      refine (hcap ω).antisymm (le_of_not_gt fun h ↦ ?_)
      rw [hω, Function.comp_apply, hrBelow ω h, ENNReal.ofReal_one] at hlt
      exact (lt_irrefl _ hlt)
    · intro hgt
      rw [hω] at hgt
      exact ((not_lt_of_ge (ENNReal.ofReal_le_one.mpr (hrBounds ω).2)) hgt).elim
  · rintro ⟨P, lam, hP, hPQ, hSlack, hThreshold⟩
    apply isMaxOn_iff.mpr
    intro Y hY
    simpa only [min_eq_left (hcap _)] using
      hX.lintegral_min_le_of_threshold hS hY hc hcap hP hPQ lam hSlack hThreshold

end ProbabilityTheory
