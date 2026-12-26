/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Topology.Semicontinuity.Defs
import LMLExplore.MeasureTheory.Integral.Layercake
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Lebesgue integrals of sums, weighted truncations and mixtures, and lower semicontinuity

## Main statements

* `MeasureTheory.lintegral_finsetSum_indicator_one`: the Lebesgue integral of a finite sum of
  indicators of measurable sets is the sum of their measures, and
  `MeasureTheory.lintegral_finsetSum_indicator_one₀`, its version for null measurable sets.
* `MeasureTheory.sum_range_lintegral_indicator_setOf_eq`: the integrals of a function on the level
  sets `{T = t}`, `t ≤ N`, of a function `T` with values in `ℕ` sum to its integral on `{T ≤ N}`.
* `MeasureTheory.lintegral_div_const`: the Lebesgue integral of a function divided by a nonzero
  constant is its integral divided by the constant, with no measurability assumption.
* `MeasureTheory.lintegral_finsetSum_div`: the Lebesgue integral of a finite sum of almost
  everywhere measurable functions divided by a constant is the sum of their integrals divided by
  the constant.
* `MeasureTheory.lintegral_tsum_const_mul`: the Lebesgue integral of a countable weighted sum
  `∑' i, w i * f i` of almost everywhere measurable functions is the weighted sum of their
  integrals.
* `MeasureTheory.lintegral_tsum_mul_le`: the Lebesgue integral of a countable weighted sum
  `∑' i, w i * f i`, with `∑' i, w i ≤ 1`, is at most every common bound of the integrals of the
  `f i`.
* `MeasureTheory.lintegral_mul_eq_iSup_lintegral_mul_min_natCast`: for an almost everywhere
  measurable weight `g`, the integral of `g * f` is the supremum of the integrals of
  `g * min f n` over `n : ℕ`, with no measurability assumption on `f`.
* `MeasureTheory.lintegral_eq_iSup_lintegral_min_natCast`: the lower integral of any `f` is the
  supremum of the lower integrals of its truncations `min f n` over `n : ℕ`.
* `MeasureTheory.lintegral_min_const_eq_add`: for a measurable `f`, the integral of `min f c` is
  the integral of `f` on `{f ≤ c}` plus `c * μ {c < f}`.
* `MeasureTheory.lintegral_ofReal_smul_add_smul_ne_top` and
  `MeasureTheory.toReal_lintegral_ofReal_smul_add_smul`: against the mixture
  `ofReal a • μ + ofReal b • ν` of two measures, a function with finite integrals against `μ` and
  `ν` has finite integral, and for `a, b ≥ 0` its real value is
  `a * (∫⁻ g ∂μ).toReal + b * (∫⁻ g ∂ν).toReal`.
* `MeasureTheory.lintegral_eq_top_of_le_add`: against a finite measure, if `f ≤ g + C` almost
  everywhere with `C` finite and `∫⁻ f = ∞`, then `∫⁻ g = ∞`.
* `MeasureTheory.lintegral_le_of_tendsto_of_eventually_le`: **Fatou's lemma** as a bound: the
  integral of an almost everywhere limit of functions is at most every eventual bound of their
  integrals.
* `MeasureTheory.lowerSemicontinuous_lintegral`: **Fatou's lemma** as lower semicontinuity: the
  integral of a family of functions that is lower semicontinuous in a parameter of a
  first-countable space is lower semicontinuous in the parameter.
* `MeasureTheory.SimpleFunc.tendsto_lintegral_of_tendsto_measure`: the integral of a simple function
  with finite values is continuous for the setwise convergence of measures.
* `MeasureTheory.lintegral_le_liminf_lintegral_of_forall_measure_lt_le_liminf_measure`:
  **Fatou's lemma from the tails**: if `μ' {t < g} ≤ liminf (μ i {t < f i})` along a filter for
  every level `t`, then `∫⁻ g ∂μ' ≤ liminf (∫⁻ f i ∂μ i)`. The functions `f i` and `g` may be
  defined on different spaces.
* `MeasureTheory.lintegral_le_liminf_lintegral_of_forall_measurableSet_measure_le_liminf_measure`:
  if `μ s ≤ liminf (μs i s)` along a filter for every measurable set `s`, then
  `∫⁻ f ∂μ ≤ liminf (∫⁻ f ∂μs i)` for every measurable `f`; in particular the Lebesgue integral
  is lower semicontinuous for the setwise convergence of measures. This is the measurable-set
  counterpart of the portmanteau inequality
  `MeasureTheory.lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure`.

## Implementation notes

Fatou's lemma from the tails is adapted from `lintegral_ofReal_le_liminf_of_measure_lt` in
`EValuesResearch/ForLMLExplore/MeasureTheory/Function/ConvergenceInDistributionTail.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, which has it for real functions on one space and
countably generated filters.
-/

public section

open Filter

open scoped ENNReal Topology

namespace MeasureTheory

variable {α ι : Type*} {mα : MeasurableSpace α} {μ : Measure α} {s : Finset ι} {S : ι → Set α}

/-- The Lebesgue integral of a finite sum of indicators of null measurable sets is the sum of their
measures. -/
lemma lintegral_finsetSum_indicator_one₀ (hS : ∀ i ∈ s, NullMeasurableSet (S i) μ) :
    ∫⁻ a, ∑ i ∈ s, (S i).indicator 1 a ∂μ = ∑ i ∈ s, μ (S i) := by
  rw [lintegral_finsetSum' (f := fun i ↦ (S i).indicator 1) _
    fun i hi ↦ measurable_one.aemeasurable.indicator₀ (hS i hi)]
  exact Finset.sum_congr rfl fun i hi ↦ lintegral_indicator_one₀ (hS i hi)

/-- The Lebesgue integral of a finite sum of indicators of measurable sets is the sum of their
measures. -/
lemma lintegral_finsetSum_indicator_one (hS : ∀ i ∈ s, MeasurableSet (S i)) :
    ∫⁻ a, ∑ i ∈ s, (S i).indicator 1 a ∂μ = ∑ i ∈ s, μ (S i) :=
  lintegral_finsetSum_indicator_one₀ fun i hi ↦ (hS i hi).nullMeasurableSet

/-- For an almost everywhere measurable function `T` with values in `ℕ`, the integrals of an almost
everywhere measurable `f` on the sets `{T = t}`, `t ≤ N`, sum to its integral on `{T ≤ N}`. -/
lemma sum_range_lintegral_indicator_setOf_eq {T : α → ℕ} (hT : AEMeasurable T μ) {f : α → ℝ≥0∞}
    (hf : AEMeasurable f μ) (N : ℕ) :
    ∑ t ∈ Finset.range (N + 1), ∫⁻ a, {a | T a = t}.indicator f a ∂μ =
      ∫⁻ a, {a | T a ≤ N}.indicator f a ∂μ := by
  rw [← lintegral_finsetSum' (f := fun t ↦ {a | T a = t}.indicator f) _ fun t _ ↦
    hf.indicator₀ (hT.nullMeasurableSet_preimage (measurableSet_singleton t))]
  simp [Set.indicator_apply]

/-- The Lebesgue integral of a function divided by a nonzero constant is its integral divided by the
constant. The function need not be measurable. -/
lemma lintegral_div_const (f : α → ℝ≥0∞) {c : ℝ≥0∞} (hc : c ≠ 0) :
    ∫⁻ a, f a / c ∂μ = (∫⁻ a, f a ∂μ) / c := by
  simp only [div_eq_mul_inv]
  exact lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hc)

/-- The Lebesgue integral of a finite sum of almost everywhere measurable functions divided by a
constant is the sum of their integrals divided by the constant. -/
lemma lintegral_finsetSum_div {f : ι → α → ℝ≥0∞} (hf : ∀ i ∈ s, AEMeasurable (f i) μ)
    (c : ℝ≥0∞) : ∫⁻ a, ∑ i ∈ s, f i a / c ∂μ = (∑ i ∈ s, ∫⁻ a, f i a ∂μ) / c := by
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
  rw [lintegral_mul_const'' _ (Finset.aemeasurable_fun_sum s hf), lintegral_finsetSum' s hf]

/-- The Lebesgue integral of a countable weighted sum `∑' i, w i * f i` of almost everywhere
measurable functions is the weighted sum `∑' i, w i * ∫⁻ a, f i a ∂μ` of their integrals. -/
lemma lintegral_tsum_const_mul [Countable ι] (w : ι → ℝ≥0∞) {f : ι → α → ℝ≥0∞}
    (hf : ∀ i, AEMeasurable (f i) μ) :
    ∫⁻ a, ∑' i, w i * f i a ∂μ = ∑' i, w i * ∫⁻ a, f i a ∂μ := by
  rw [lintegral_tsum fun i ↦ (hf i).const_mul (w i)]
  exact tsum_congr fun i ↦ lintegral_const_mul'' _ (hf i)

/-- The Lebesgue integral of a countable weighted sum `∑' i, w i * f i` of almost everywhere
measurable functions, with weights of sum at most `1`, is at most every common bound `c` of the
integrals of the `f i`. -/
lemma lintegral_tsum_mul_le [Countable ι] {f : ι → α → ℝ≥0∞} (hf : ∀ i, AEMeasurable (f i) μ)
    {c : ℝ≥0∞} (hfc : ∀ i, ∫⁻ a, f i a ∂μ ≤ c) {w : ι → ℝ≥0∞} (hw : ∑' i, w i ≤ 1) :
    ∫⁻ a, ∑' i, w i * f i a ∂μ ≤ c := by
  rw [lintegral_tsum_const_mul w hf]
  calc ∑' i, w i * ∫⁻ a, f i a ∂μ
  _ ≤ ∑' i, w i * c := by gcongr with i; exact hfc i
  _ = (∑' i, w i) * c := ENNReal.tsum_mul_right
  _ ≤ c := mul_le_of_le_one_left' hw

/-- For an almost everywhere measurable weight `g`, the integral of `g * f` is the supremum of
the integrals of `g * min f n` over `n : ℕ`. The function `f` need not be measurable. -/
lemma lintegral_mul_eq_iSup_lintegral_mul_min_natCast {g : α → ℝ≥0∞}
    (hg : AEMeasurable g μ) (f : α → ℝ≥0∞) :
    ∫⁻ x, g x * f x ∂μ = ⨆ n : ℕ, ∫⁻ x, g x * min (f x) n ∂μ := by
  refine le_antisymm ?_ (iSup_le fun n ↦ lintegral_mono fun x ↦
    mul_le_mul_right (min_le_left _ _) _)
  -- Truncate a measurable minorant of the product at the levels `g x * n`.
  obtain ⟨h, hm, hle, heq⟩ := exists_measurable_le_lintegral_eq μ (fun x ↦ g x * f x)
  calc ∫⁻ x, g x * f x ∂μ = ∫⁻ x, ⨆ n : ℕ, min (h x) (g x * n) ∂μ := by
        rw [heq]
        congr with x
        rw [← inf_iSup_eq, ← ENNReal.mul_iSup, ENNReal.iSup_natCast,
          inf_eq_left.mpr ((hle x).trans (mul_le_mul_right le_top _))]
    _ = ⨆ n : ℕ, ∫⁻ x, min (h x) (g x * n) ∂μ :=
        lintegral_iSup' (fun n ↦ hm.aemeasurable.min (hg.fun_mul aemeasurable_const))
          (ae_of_all _ fun x m n hmn ↦ by dsimp only; gcongr)
    _ ≤ _ := iSup_mono fun n ↦ lintegral_mono fun x ↦ by
      rw [mul_min]
      exact min_le_min_right _ (hle x)

/-- The lower integral of `f` is the supremum of the lower integrals of its truncations at
natural numbers. No measurability assumption on `f` is needed. -/
lemma lintegral_eq_iSup_lintegral_min_natCast (f : α → ℝ≥0∞) :
    ∫⁻ x, f x ∂μ = ⨆ n : ℕ, ∫⁻ x, min (f x) n ∂μ := by
  simpa only [one_mul] using lintegral_mul_eq_iSup_lintegral_mul_min_natCast
    (μ := μ) (g := fun _ ↦ 1) aemeasurable_const f

/-- The integral of the truncation `min f c` of a measurable `f` is the integral of `f` on
`{f ≤ c}`, plus `c` times the measure of `{c < f}`. -/
lemma lintegral_min_const_eq_add {f : α → ℝ≥0∞} (hf : Measurable f) (c : ℝ≥0∞) :
    ∫⁻ x, min (f x) c ∂μ = ∫⁻ x in {x | f x ≤ c}, f x ∂μ + c * μ {x | c < f x} := by
  have hs : MeasurableSet {x | f x ≤ c} := measurableSet_le hf measurable_const
  have hc : {x | f x ≤ c}ᶜ = {x | c < f x} := by
    ext x
    simp
  rw [← lintegral_add_compl _ hs, ← setLIntegral_const, hc]
  congr 1
  · exact setLIntegral_congr_fun hs fun x hx ↦ min_eq_left hx
  · exact setLIntegral_congr_fun (measurableSet_lt measurable_const hf) fun x hx ↦
      min_eq_right (le_of_lt hx)

section Mixture

variable {ν : Measure α} {a b : ℝ} {g : α → ℝ≥0∞}

/-- Against the mixture `ofReal a • μ + ofReal b • ν` of two measures, a function with finite
integrals against `μ` and `ν` has finite integral. -/
lemma lintegral_ofReal_smul_add_smul_ne_top (hμ : ∫⁻ x, g x ∂μ ≠ ∞) (hν : ∫⁻ x, g x ∂ν ≠ ∞) :
    ∫⁻ x, g x ∂(ENNReal.ofReal a • μ + ENNReal.ofReal b • ν) ≠ ∞ := by
  simp only [lintegral_add_measure, lintegral_smul_measure, smul_eq_mul]
  exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμ,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hν⟩

/-- Against the mixture `ofReal a • μ + ofReal b • ν` of two measures, for `a, b ≥ 0`, the real
value of the integral of a function with finite integrals against `μ` and `ν` is the mixture
`a * (∫⁻ g ∂μ).toReal + b * (∫⁻ g ∂ν).toReal`. -/
lemma toReal_lintegral_ofReal_smul_add_smul (ha : 0 ≤ a) (hb : 0 ≤ b) (hμ : ∫⁻ x, g x ∂μ ≠ ∞)
    (hν : ∫⁻ x, g x ∂ν ≠ ∞) :
    (∫⁻ x, g x ∂(ENNReal.ofReal a • μ + ENNReal.ofReal b • ν)).toReal =
      a * (∫⁻ x, g x ∂μ).toReal + b * (∫⁻ x, g x ∂ν).toReal := by
  simp only [lintegral_add_measure, lintegral_smul_measure, smul_eq_mul]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμ)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hν), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]

end Mixture

/-- If `f ≤ g + C` almost everywhere with `C` finite and `f` has an infinite integral against a
finite measure, so does `g`. -/
lemma lintegral_eq_top_of_le_add [IsFiniteMeasure μ] {f g : α → ℝ≥0∞} {C : ℝ≥0∞}
    (hC : C ≠ ∞) (hfg : ∀ᵐ x ∂μ, f x ≤ g x + C) (hf : ∫⁻ x, f x ∂μ = ∞) :
    ∫⁻ x, g x ∂μ = ∞ := by
  have h := (lintegral_mono_ae hfg).trans_eq (lintegral_add_right g measurable_const)
  rw [hf, lintegral_const, top_le_iff, ENNReal.add_eq_top] at h
  exact h.resolve_right (ENNReal.mul_ne_top hC (measure_ne_top _ _))

/-- **Fatou's lemma**, as a bound. If the functions `f i` converge almost everywhere to `g` along a
countably generated filter and their integrals are eventually at most `c`, then the integral of
`g` is at most `c`. -/
theorem lintegral_le_of_tendsto_of_eventually_le {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot]
    {f : ι → α → ℝ≥0∞} {g : α → ℝ≥0∞} {c : ℝ≥0∞} (hf : ∀ i, AEMeasurable (f i) μ)
    (hfg : ∀ᵐ a ∂μ, Tendsto (fun i ↦ f i a) l (𝓝 (g a)))
    (hc : ∀ᶠ i in l, ∫⁻ a, f i a ∂μ ≤ c) : ∫⁻ a, g a ∂μ ≤ c :=
  calc ∫⁻ a, g a ∂μ = ∫⁻ a, liminf (fun i ↦ f i a) l ∂μ :=
        lintegral_congr_ae (hfg.mono fun _ h ↦ h.liminf_eq.symm)
    _ ≤ liminf (fun i ↦ ∫⁻ a, f i a ∂μ) l := lintegral_liminf_le' hf
    _ ≤ c := liminf_le_of_frequently_le' hc.frequently

/-- **Fatou's lemma** as lower semicontinuity: on a first-countable space of parameters, if every
`f p` is almost everywhere measurable and `p ↦ f p a` is lower semicontinuous for every `a`, then
`p ↦ ∫⁻ a, f p a ∂μ` is lower semicontinuous. -/
theorem lowerSemicontinuous_lintegral {P : Type*} [TopologicalSpace P]
    [FirstCountableTopology P] {f : P → α → ℝ≥0∞} (hf : ∀ p, AEMeasurable (f p) μ)
    (hfa : ∀ a, LowerSemicontinuous fun p ↦ f p a) :
    LowerSemicontinuous fun p ↦ ∫⁻ a, f p a ∂μ := by
  refine lowerSemicontinuous_iff_le_liminf.2 fun p ↦ ?_
  calc ∫⁻ a, f p a ∂μ ≤ ∫⁻ a, liminf (fun q ↦ f q a) (𝓝 p) ∂μ :=
        lintegral_mono fun a ↦ lowerSemicontinuous_iff_le_liminf.1 (hfa a) p
    _ ≤ liminf (fun q ↦ ∫⁻ a, f q a ∂μ) (𝓝 p) := lintegral_liminf_le' hf

section Tails

/-- **Fatou's lemma from the tails.** Let `g` and the `f i` be almost everywhere measurable
functions with values in `ℝ≥0∞`, on measure spaces that may differ. If
`μ' {t < g} ≤ liminf (μ i {t < f i})` along a filter for every level `t`, then
`∫⁻ g ∂μ' ≤ liminf (∫⁻ f i ∂μ i)`. The filter is arbitrary. -/
theorem lintegral_le_liminf_lintegral_of_forall_measure_lt_le_liminf_measure
    {ι Ω' : Type*} {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)} {μ : ∀ i, Measure (Ω i)}
    {m' : MeasurableSpace Ω'} {μ' : Measure Ω'} {l : Filter ι} {f : ∀ i, Ω i → ℝ≥0∞}
    {g : Ω' → ℝ≥0∞} (hf : ∀ i, AEMeasurable (f i) (μ i)) (hg : AEMeasurable g μ')
    (h : ∀ t, μ' {ω | t < g ω} ≤ liminf (fun i ↦ μ i {ω | t < f i ω}) l) :
    ∫⁻ ω, g ω ∂μ' ≤ liminf (fun i ↦ ∫⁻ ω, f i ω ∂μ i) l := by
  -- the bounds hold at the levels of a countable dense set `s` along a countably generated filter
  -- `l'`, coarser than `l`
  obtain ⟨s, hs, hsd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0∞
  have := hs.to_subtype
  let l' : Filter ι := ⨅ q : s,
    comap (fun i ↦ min (μ' {ω | q < g ω}) (μ i {ω | q < f i ω})) (𝓝 (μ' {ω | q < g ω}))
  have hl : l ≤ l' := le_iInf fun q ↦ tendsto_iff_comap.1 <| tendsto_order.2
    ⟨fun a ha ↦ (eventually_lt_of_lt_liminf (ha.trans_le (h _))).mono fun i hi ↦ lt_min ha hi,
      fun a ha ↦ .of_forall fun i ↦ (min_le_left _ _).trans_lt ha⟩
  have hq (q : s) : μ' {ω | q < g ω} ≤ liminf (fun i ↦ μ i {ω | q < f i ω}) l' := by
    refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ le_liminf_of_le (by isBoundedDefault) ?_
    have hlim : Tendsto (fun i ↦ min (μ' {ω | q < g ω}) (μ i {ω | q < f i ω})) l'
        (𝓝 (μ' {ω | q < g ω})) := tendsto_iff_comap.2 (iInf_le _ q)
    exact (hlim.eventually (lt_mem_nhds ha)).mono fun i hi ↦ (hi.trans_le (min_le_right _ _)).le
  -- then they hold along `l'` at every level
  have ht (t : ℝ≥0∞) : μ' {ω | t < g ω} ≤ liminf (fun i ↦ μ i {ω | t < f i ω}) l' := by
    have hU : {ω | t < g ω} = ⋃ q : {q : s // t < q}, {ω | (q : ℝ≥0∞) < g ω} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists, exists_prop]
      refine ⟨fun hω ↦ ?_, fun ⟨q, _, htq, hqω⟩ ↦ htq.trans hqω⟩
      obtain ⟨q, hqs, htq, hqω⟩ := hsd.exists_between hω
      exact ⟨q, hqs, htq, hqω⟩
    have hd : Directed (· ⊆ ·) fun q : {q : s // t < q} ↦ {ω | (q : ℝ≥0∞) < g ω} :=
      directed_of_isDirected_ge fun q r hqr ω hω ↦ lt_of_le_of_lt (α := ℝ≥0∞) hqr hω
    rw [hU, hd.measure_iUnion]
    exact iSup_le fun q ↦ (hq q).trans <| liminf_le_liminf <| .of_forall fun i ↦
      measure_mono fun ω hω ↦ q.property.trans hω
  calc ∫⁻ ω, g ω ∂μ'
  _ = ∫⁻ t in Set.Ioi 0, μ' {ω | .ofReal t < g ω} := lintegral_eq_lintegral_measure_ofReal_lt μ' hg
  _ ≤ ∫⁻ t in Set.Ioi 0, liminf (fun i ↦ μ i {ω | .ofReal t < f i ω}) l' :=
    lintegral_mono fun t ↦ ht _
  _ ≤ liminf (fun i ↦ ∫⁻ t in Set.Ioi 0, μ i {ω | .ofReal t < f i ω}) l' :=
    lintegral_liminf_le fun i ↦ Antitone.measurable fun s t hst ↦
      measure_mono fun ω hω ↦ (ENNReal.ofReal_le_ofReal hst).trans_lt hω
  _ = liminf (fun i ↦ ∫⁻ ω, f i ω ∂μ i) l' := by
    simp only [← lintegral_eq_lintegral_measure_ofReal_lt _ (hf _)]
  _ ≤ liminf (fun i ↦ ∫⁻ ω, f i ω ∂μ i) l := liminf_le_liminf_of_le hl

end Tails

section Setwise

variable {ι : Type*} {l : Filter ι} {μs : ι → Measure α}

/-- The integral of a simple function with finite values is continuous for the setwise convergence
of measures. -/
theorem SimpleFunc.tendsto_lintegral_of_tendsto_measure (f : SimpleFunc α ℝ≥0∞)
    (hf : ∀ y ∈ f.range, y ≠ ∞)
    (h : ∀ s, MeasurableSet s → Tendsto (fun i ↦ μs i s) l (𝓝 (μ s))) :
    Tendsto (fun i ↦ f.lintegral (μs i)) l (𝓝 (f.lintegral μ)) := by
  unfold SimpleFunc.lintegral
  exact tendsto_finsetSum _ fun y hy ↦
    ENNReal.Tendsto.const_mul (h _ (f.measurableSet_preimage _)) (.inr (hf y hy))

/-- **Lower semicontinuity of the Lebesgue integral.** If `μ s ≤ liminf (μs i s)` along a filter
for every measurable set `s`, then `∫⁻ f ∂μ ≤ liminf (∫⁻ f ∂μs i)` for every measurable `f`. This
covers the setwise convergence of measures along any filter, so it holds for nets of measures and
not only for sequences. -/
theorem lintegral_le_liminf_lintegral_of_forall_measurableSet_measure_le_liminf_measure
    {f : α → ℝ≥0∞} (hf : Measurable f)
    (h : ∀ s, MeasurableSet s → μ s ≤ liminf (fun i ↦ μs i s) l) :
    ∫⁻ x, f x ∂μ ≤ liminf (fun i ↦ ∫⁻ x, f x ∂μs i) l :=
  lintegral_le_liminf_lintegral_of_forall_measure_lt_le_liminf_measure
    (fun _ ↦ hf.aemeasurable) hf.aemeasurable fun _ ↦ h _ (measurableSet_lt measurable_const hf)

end Setwise

end MeasureTheory
