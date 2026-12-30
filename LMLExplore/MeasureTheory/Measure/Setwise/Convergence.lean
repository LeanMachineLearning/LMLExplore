/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LMLExplore.MeasureTheory.Constructions.Pi
import LMLExplore.MeasureTheory.Function.ConvergenceInMeasure
import LMLExplore.MeasureTheory.Integral.Bochner.Basic
import LMLExplore.MeasureTheory.Integral.Layercake
import LMLExplore.MeasureTheory.Measure.AddContent.Ultrafilter
import LMLExplore.MeasureTheory.Measure.Singletons
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Setwise convergence of measures

Measures `μs i` converge *setwise* to `μ` along a filter `l` when `μs i s → μ s` for every
measurable set `s`. This file proves the convergence theorems of integration along a setwise
convergent family of measures, and that setwise convergence passes to finite products.

Fatou's lemma holds along measures `μs i` with `μ s ≤ liminf (μs i s)` for every measurable `s`:
`∫⁻ liminf f i ∂μ ≤ liminf ∫⁻ f i ∂μs i`. Applied to `f i` and to `C - f i`, it gives a dominated
convergence theorem along a setwise convergent family with a finite limit `μ`: if measurable
functions `f i`, bounded by a constant, converge `μ`-almost everywhere to `g`, then
`∫ f i ∂μs i → ∫ g ∂μ`. No uniform absolute continuity of the `μs i` (the conclusion of the
Vitali–Hahn–Saks theorem) is needed. For a fixed bounded measurable function, the integrals
converge along any filter.

On a space with finitely many measurable sets, for instance a finite space, the same lower bounds
imply that `μs i` is eventually at least `c • μ`, for every `c < 1`.

Random measures may converge almost surely on each measurable set, on an event that depends on the
set, and converge setwise on no event of positive probability: the empirical measures of an i.i.d.
sample of a law without atoms, on a space with measurable singletons, are an example. The integrals
of each bounded strongly measurable function with values in a Banach space converge almost surely
for such measures too.

With Fubini's theorem, the dominated convergence theorem shows that setwise convergence passes to
products: if `μs i → μ` and `νs i → ν` setwise, with finite limits, then
`(μs i).prod (νs i) → μ.prod ν` setwise, and by induction the finite products
`Measure.pi (μs i)` converge setwise to `Measure.pi μ`. More generally, the bounds
`μ s ≤ liminf (μs i s)` on measurable sets pass to products, along countably generated filters, and
setwise convergence to a finite measure `μ` is this bound together with the convergence of the
masses `μs i univ`.

Along an arbitrary filter, setwise convergence passes to finite products when the factors are below
measures whose products converge setwise to a finite measure: along an ultrafilter, the products
then have a limit which is a measure, and it is determined by its values on the boxes.

On a countable space, setwise continuity of a family of probability measures follows from the lower
semicontinuity of the masses of the points: the masses of all sets are then lower semicontinuous,
which gives the bounds `κ x s ≤ liminf (κ y s)` as `y → x`, and the mass of the whole space is
constant.

On a finite space with measurable singletons, setwise convergence is the convergence of the masses
of the points. On a finite space, if these masses converge for `μs i`, and if every point of mass
`0` under the limit has eventually mass `0` under `νs i`, then eventually `νs i ≪ μs i`.

## Main statements

* `MeasureTheory.lintegral_le_liminf_lintegral_of_forall_measurableSet_measure_le_liminf_measure`:
  if `μ s ≤ liminf (μs i s)` along a filter for every measurable set `s`, then
  `∫⁻ f ∂μ ≤ liminf (∫⁻ f ∂μs i)` for every measurable `f`; in particular the Lebesgue integral
  is lower semicontinuous for the setwise convergence of measures. This is the measurable-set
  counterpart of the portmanteau inequality
  `MeasureTheory.lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure`.
* `MeasureTheory.lintegral_liminf_le_of_forall_measurableSet_measure_le_liminf_measure`: Fatou's
  lemma along measures whose values on measurable sets are lower semicontinuous.
* `MeasureTheory.eventually_smul_le_of_measure_le_liminf`: on a space with finitely many measurable
  sets, if `μ` is finite and `μ s ≤ liminf (μs i s)` for every measurable `s`, then eventually
  `c • μ ≤ μs i`, for every `c < 1`.
* `MeasureTheory.tendsto_lintegral_of_tendsto_measure`,
  `MeasureTheory.tendsto_integral_of_tendsto_measure`: setwise convergence gives the convergence of
  the integrals of a bounded measurable function, along any filter.
* `MeasureTheory.SimpleFunc.tendsto_integral_of_tendsto_measure_preimage_singleton`: the integrals
  of an integrable simple function converge, along any filter, when the masses of the fibres of its
  nonzero values do.
* `MeasureTheory.ae_tendsto_integral_of_forall_ae_tendsto_measure`: if random measures converge
  almost surely on each measurable set, the integrals of each bounded strongly measurable function
  with values in a Banach space converge almost surely.
* `MeasureTheory.lintegral_le_of_tendsto_measure`: setwise convergence preserves the upper bounds on
  the integral of a nonnegative measurable function.
* `MeasureTheory.setLIntegral_le_setLIntegral_of_tendsto_measure`: setwise convergence preserves
  the comparison of the set integrals of two nonnegative measurable functions.
* `MeasureTheory.tendsto_lintegral_of_tendsto_measure_of_tendsto`,
  `MeasureTheory.tendsto_integral_of_tendsto_measure_of_tendsto`: the dominated convergence
  theorem along a setwise convergent family of measures.
* `MeasureTheory.measure_le_liminf_of_tendsto_measure`: if `μs i` converges setwise to `μ`, then
  `μ s ≤ liminf (μs i s)` for every measurable set `s`.
* `MeasureTheory.tendsto_measure_of_measure_le_liminf`: conversely, if `μ` is finite,
  `μ s ≤ liminf (μs i s)` for every measurable set `s`, and the masses `μs i univ` tend to `μ univ`,
  then `μs i` converges setwise to `μ`.
* `MeasureTheory.eventually_isFiniteMeasure_of_tendsto_measure_univ`: measures whose total masses
  tend to that of a finite measure are eventually finite.
* `MeasureTheory.measure_prod_le_liminf_measure_prod`,
  `MeasureTheory.measure_pi_le_liminf_measure_pi`: the bounds `μ s ≤ liminf (μs i s)` on measurable
  sets pass to the products of two families and to finite products.
* `MeasureTheory.tendsto_measure_prod_of_tendsto_measure`: setwise convergence of the products of
  two families.
* `MeasureTheory.tendsto_measure_pi_of_tendsto_measure`: setwise convergence of finite products.
* `MeasureTheory.tendsto_measure_pi_of_le_of_tendsto`: along any filter, finite products of σ-finite
  measures that converge setwise to finite measures converge setwise, if the factors are below
  measures whose products converge setwise to a finite measure.
* `MeasureTheory.continuous_measure_of_lowerSemicontinuous_singleton`: on a countable space, a
  family of probability measures is continuous for setwise convergence as soon as the masses of the
  points are lower semicontinuous.
* `MeasureTheory.tendsto_measure_of_tendsto_measure_singleton`: on a finite space with measurable
  singletons, the convergence of the masses of the points gives setwise convergence.
* `MeasureTheory.eventually_absolutelyContinuous_of_tendsto_measure_singleton`: on a finite space,
  if the masses of the points under `μs i` tend to those under `μ`, and if every point of mass `0`
  under `μ` has eventually mass `0` under `νs i`, then eventually `νs i ≪ μs i`.

## Implementation notes

`MeasureTheory.eventually_absolutelyContinuous_of_tendsto_measure_singleton` is adapted from a step
of the proof of `eventually_klDiv_le_of_tendsto_measureReal_singleton` in
`EValuesResearch/ForLMLExplore/InformationTheory/KullbackLeibler/FiniteTilt.lean` (commit `6db2ef6`)
of the paper project `RemyDegenne/evalues_research`.

Except for the statements on countable and on finite spaces, and for
`MeasureTheory.tendsto_measureReal_of_tendsto_measure`,
`MeasureTheory.eventually_isFiniteMeasure_of_tendsto_measure_univ` and
`MeasureTheory.tendsto_measure_pi_of_le_of_tendsto`, the other statements and proofs
are adapted from
`EValuesResearch/ForLMLExplore/MeasureTheory/Measure/SetwiseConvergence.lean` (commit `83205cb`)
in the paper project `RemyDegenne/evalues_research`, stated there for sequences of probability
measures, functions converging everywhere and the powers `Measure.pi fun _ : Fin n ↦ μs k`, and
rewritten here on the API of LMLExplore: the proofs go through Fatou's lemma along varying
measures, built on the lower semicontinuity of the Lebesgue integral
`MeasureTheory.lintegral_le_liminf_lintegral_of_forall_measurableSet_measure_le_liminf_measure`,
instead of a uniform approximation by functions with finitely many values. The section on random
measures is not adapted from that file. The statement on spaces with finitely many measurable sets
is adapted from a step of the proof of `cellRate_le_neg_log_of_forall_exists` in
`EValuesResearch/Results/ExplicitEProcesses/BlocksLemmas.lean` (commit `6db2ef6`) in the same
project.

`MeasureTheory.measure_prod_le_liminf_measure_prod` and
`MeasureTheory.measure_pi_le_liminf_measure_pi` are adapted from the same file at commit `6db2ef6`,
where the second one is stated for `Fin n`. Setwise convergence along a general filter does not pass
to products, even for probability measures. Let `μ` be the uniform measure on the circle and `H` an
infinite cyclic subgroup, which acts ergodically by rotations. Finitely many measurable sets
generate a finite partition, and almost every coset of `H` meets each of its cells of positive
measure, so a probability measure carried by finitely many points of one coset gives to these sets
their masses under `μ`. Along the directed set of the finite families of measurable sets, these
measures converge setwise to `μ`, but their squares are carried by `{(x, y) | x - y ∈ H}`, which is
`μ.prod μ`-null.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, Note 19, and the
  Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026.
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace MeasureTheory

variable {α β ι : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {l : Filter ι}
  {μ : Measure α} {μs : ι → Measure α}

section Setwise

/-- If `μs i` converges setwise to `μ`, then `μ s ≤ liminf (μs i s)` for every measurable set `s`,
which is the hypothesis of Fatou's lemma along varying measures. -/
lemma measure_le_liminf_of_tendsto_measure [l.NeBot]
    (hμ : ∀ s, MeasurableSet s → Tendsto (fun i ↦ μs i s) l (𝓝 (μ s))) :
    ∀ s, MeasurableSet s → μ s ≤ liminf (fun i ↦ μs i s) l :=
  fun s hs ↦ (hμ s hs).liminf_eq.ge

/-- Along a nontrivial filter, if `μs i s` tends to `μ s` and `μs i s = 0` eventually, then
`μ s = 0`. The set `s` need not be measurable. -/
lemma measure_eq_zero_of_tendsto_measure [l.NeBot] {s : Set α}
    (hμ : Tendsto (fun i ↦ μs i s) l (𝓝 (μ s))) (h : ∀ᶠ i in l, μs i s = 0) : μ s = 0 :=
  tendsto_nhds_unique hμ (tendsto_const_nhds.congr' (h.mono fun _ hi ↦ hi.symm))

/-- If the masses `μs i s` of a set tend to a finite mass `μ s`, then the real numbers
`(μs i).real s` tend to `μ.real s`. -/
lemma tendsto_measureReal_of_tendsto_measure {s : Set α} (hs : μ s ≠ ∞)
    (hμ : Tendsto (fun i ↦ μs i s) l (𝓝 (μ s))) :
    Tendsto (fun i ↦ (μs i).real s) l (𝓝 (μ.real s)) :=
  (ENNReal.tendsto_toReal hs).comp hμ

/-- If the total masses `μs i univ` tend to that of a finite measure `μ`, then the measures `μs i`
are eventually finite. -/
lemma eventually_isFiniteMeasure_of_tendsto_measure_univ [IsFiniteMeasure μ]
    (hμ : Tendsto (fun i ↦ μs i univ) l (𝓝 (μ univ))) : ∀ᶠ i in l, IsFiniteMeasure (μs i) :=
  (hμ.eventually_lt_const (measure_lt_top μ univ)).mono fun _ hi ↦ ⟨hi⟩

/-- If `μs i univ → μ univ < ∞`, then eventually `μs i univ < μ univ + 1`. -/
private lemma eventually_measure_univ_lt [IsFiniteMeasure μ]
    (hμ : Tendsto (fun i ↦ μs i univ) l (𝓝 (μ univ))) : ∀ᶠ i in l, μs i univ < μ univ + 1 :=
  hμ.eventually (gt_mem_nhds (ENNReal.lt_add_right (measure_ne_top μ univ) one_ne_zero))

/-- **Lower setwise limits on a space with finitely many measurable sets.** Let `μ` be a finite
measure with `μ s ≤ liminf (μs i s)` along a filter for every measurable set `s`. If there are
finitely many measurable sets, in particular on a finite space, then eventually `c • μ ≤ μs i`, for
every `c < 1`. -/
theorem eventually_smul_le_of_measure_le_liminf [IsFiniteMeasure μ]
    (hα : {s : Set α | MeasurableSet s}.Finite)
    (h : ∀ s, MeasurableSet s → μ s ≤ liminf (fun i ↦ μs i s) l) {c : ℝ≥0∞} (hc : c < 1) :
    ∀ᶠ i in l, c • μ ≤ μs i := by
  simp only [Measure.le_iff, smul_apply, smul_eq_mul]
  refine (eventually_all_finite hα).2 fun s hs ↦ ?_
  rcases eq_or_ne (μ s) 0 with h0 | h0
  · simp [h0]
  have hlt : c * μ s < μ s := by
    simpa using ENNReal.mul_lt_mul_left h0 (measure_ne_top μ s) hc
  exact (eventually_lt_of_lt_liminf (hlt.trans_le (h s hs))).mono fun _ ↦ le_of_lt

/-- A bound `‖f i x‖ ≤ C` gives the bound `ofReal (f i x) ≤ ofReal C` of the positive part. -/
private lemma eventually_ae_ofReal_le {f : ι → α → ℝ} {C : ℝ}
    (hfC : ∀ᶠ i in l, ∀ᵐ x ∂μs i, ‖f i x‖ ≤ C) :
    ∀ᶠ i in l, ∀ᵐ x ∂μs i, ENNReal.ofReal (f i x) ≤ ENNReal.ofReal C :=
  hfC.mono fun _ hi ↦ hi.mono fun _ hx ↦ ENNReal.ofReal_le_ofReal ((le_abs_self _).trans hx)

end Setwise

section FiniteSpace

variable [Finite α]

/-- **Setwise convergence on a finite space.** On a finite space with measurable singletons, if the
masses `μs i {x}` tend to `μ {x}` along a filter for every point `x`, then `μs i s` tends to `μ s`
for every set `s`. -/
theorem tendsto_measure_of_tendsto_measure_singleton [MeasurableSingletonClass α]
    (hμ : ∀ x, Tendsto (fun i ↦ μs i {x}) l (𝓝 (μ {x}))) (s : Set α) :
    Tendsto (fun i ↦ μs i s) l (𝓝 (μ s)) := by
  simpa using tendsto_finsetSum s.toFinite.toFinset fun x _ ↦ hμ x

/-- **Absolute continuity along measures on a finite space whose masses converge.** Let the masses
`μs i {x}` tend to `μ {x}` along a filter for every point `x` of a finite space. If every point of
mass `0` under the limit `μ` has eventually mass `0` under `νs i`, then eventually `νs i ≪ μs i`.
The singletons need not be measurable. -/
theorem eventually_absolutelyContinuous_of_tendsto_measure_singleton {νs : ι → Measure α}
    (hμ : ∀ x, Tendsto (fun i ↦ μs i {x}) l (𝓝 (μ {x})))
    (h : ∀ x, μ {x} = 0 → ∀ᶠ i in l, νs i {x} = 0) : ∀ᶠ i in l, νs i ≪ μs i := by
  have h' (x : α) : ∀ᶠ i in l, μs i {x} = 0 → νs i {x} = 0 := by
    rcases eq_or_ne (μ {x}) 0 with hx | hx
    · exact (h x hx).mono fun i hi _ ↦ hi
    · exact ((hμ x).eventually_ne hx).mono fun i hi h0 ↦ absurd h0 hi
  exact (eventually_all.2 h').mono fun i hi ↦
    Measure.absolutelyContinuous_iff_forall_singleton.2 hi

end FiniteSpace

section Fatou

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

/-- Fatou's lemma along a sequence of measures whose values on measurable sets are lower
semicontinuous. -/
private lemma lintegral_liminf_le_nat {μs : ℕ → Measure α}
    (h : ∀ s, MeasurableSet s → μ s ≤ liminf (fun n ↦ μs n s) atTop) {f : ℕ → α → ℝ≥0∞}
    (hf : ∀ n, Measurable (f n)) :
    ∫⁻ x, liminf (fun n ↦ f n x) atTop ∂μ ≤ liminf (fun n ↦ ∫⁻ x, f n x ∂μs n) atTop := by
  have hinf (n : ℕ) : Measurable fun x ↦ ⨅ k ≥ n, f k x :=
    .biInf {k | k ≥ n} (to_countable _) fun k _ ↦ hf k
  simp_rw [liminf_eq_iSup_iInf_of_nat]
  rw [lintegral_iSup hinf fun n m hnm x ↦ biInf_mono fun k hk ↦ hnm.trans hk]
  refine iSup_le fun n ↦ ?_
  refine (lintegral_le_liminf_lintegral_of_forall_measurableSet_measure_le_liminf_measure
    (hinf n) h).trans ?_
  rw [← liminf_eq_iSup_iInf_of_nat]
  exact liminf_le_liminf ((eventually_ge_atTop n).mono fun k hk ↦
    lintegral_mono fun x ↦ iInf₂_le k hk)

/-- **Fatou's lemma along varying measures.** If `μ s ≤ liminf (μs i s)` along a countably
generated filter for every measurable set `s`, then
`∫⁻ liminf f i ∂μ ≤ liminf ∫⁻ f i ∂μs i` for measurable functions `f i`. With `μs i = μ` this is
`MeasureTheory.lintegral_liminf_le`; it applies to setwise convergent measures. -/
theorem lintegral_liminf_le_of_forall_measurableSet_measure_le_liminf_measure
    [l.IsCountablyGenerated] (h : ∀ s, MeasurableSet s → μ s ≤ liminf (fun i ↦ μs i s) l)
    {f : ι → α → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x, liminf (fun i ↦ f i x) l ∂μ ≤ liminf (fun i ↦ ∫⁻ x, f i x ∂μs i) l := by
  rcases l.eq_or_neBot with rfl | hl
  · simp
  obtain ⟨u, hu, hul⟩ := exists_seq_tendsto_liminf (f := l) (u := fun i ↦ ∫⁻ x, f i x ∂μs i)
  calc ∫⁻ x, liminf (fun i ↦ f i x) l ∂μ
  _ ≤ ∫⁻ x, liminf (fun n ↦ f (u n) x) atTop ∂μ := lintegral_mono fun x ↦ hul.liminf_le_liminf_comp
  _ ≤ liminf (fun n ↦ ∫⁻ x, f (u n) x ∂μs (u n)) atTop :=
    lintegral_liminf_le_nat (fun s hs ↦ (h s hs).trans hul.liminf_le_liminf_comp) fun n ↦ hf (u n)
  _ = liminf (fun i ↦ ∫⁻ x, f i x ∂μs i) l := hu.liminf_eq

end Fatou

section Convergence

/-- The common step of the convergence theorems: if the integrals of `f i ≤ C` and of `C - f i`
against `μs i` have liminfs at least `a` and `b`, and `C * μ univ ≤ a + b` where
`μs i univ → μ univ < ∞`, then the integrals of `f i` tend to `a`. -/
private lemma tendsto_lintegral_of_le_liminf [IsFiniteMeasure μ]
    (hμ : Tendsto (fun i ↦ μs i univ) l (𝓝 (μ univ))) {f : ι → α → ℝ≥0∞}
    (hf : ∀ i, Measurable (f i)) {C : ℝ≥0∞} (hC : C ≠ ∞) (hfC : ∀ᶠ i in l, ∀ᵐ x ∂μs i, f i x ≤ C)
    {a b : ℝ≥0∞} (ha : a ≤ liminf (fun i ↦ ∫⁻ x, f i x ∂μs i) l)
    (hb : b ≤ liminf (fun i ↦ ∫⁻ x, C - f i x ∂μs i) l) (hab : C * μ univ ≤ a + b) :
    Tendsto (fun i ↦ ∫⁻ x, f i x ∂μs i) l (𝓝 a) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  -- the two integrals add up to `C * μs i univ`, which tends to `C * μ univ`
  have hsum : Tendsto (fun i ↦ ∫⁻ x, f i x ∂μs i + ∫⁻ x, C - f i x ∂μs i) l
      (𝓝 (C * μ univ)) := by
    refine (ENNReal.Tendsto.const_mul hμ (.inr hC)).congr' ?_
    filter_upwards [hfC] with i hi
    rw [← lintegral_add_left (hf i), ← lintegral_const]
    exact lintegral_congr_ae (hi.mono fun x hx ↦ (add_tsub_cancel_of_le hx).symm)
  have hb' : b ≠ ∞ := by
    refine ((hb.trans ?_).trans_lt (ENNReal.mul_lt_top hC.lt_top (measure_lt_top μ univ))).ne
    exact (liminf_le_liminf (.of_forall fun i ↦ le_add_self)).trans_eq hsum.liminf_eq
  refine tendsto_order.2 ⟨fun a' ha' ↦ eventually_lt_of_lt_liminf (ha'.trans_le ha),
    fun a' ha' ↦ ?_⟩
  have hlt : C * μ univ < a' + b := hab.trans_lt (ENNReal.add_lt_add_right hb' ha')
  rcases eq_or_ne b 0 with rfl | hb0
  · rw [add_zero] at hlt
    filter_upwards [hsum.eventually (gt_mem_nhds hlt)] with i hi
    exact le_self_add.trans_lt hi
  obtain ⟨a'', ha'', b', hb'b, hlt'⟩ :=
    ENNReal.exists_lt_add_of_lt_add hlt (zero_le.trans_lt ha').ne' hb0
  filter_upwards [hsum.eventually (gt_mem_nhds hlt'),
    eventually_lt_of_lt_liminf (hb'b.trans_le hb)] with i h₁ h₂
  exact lt_of_add_lt_add_right (h₁.trans_le (add_le_add ha''.le h₂.le))

/-- **A lower setwise limit of the same mass is a setwise limit.** Let `μ` be a finite measure with
`μ s ≤ liminf (μs i s)` along a filter for every measurable set `s`. If the masses `μs i univ` tend
to `μ univ`, then `μs i s` tends to `μ s` for every measurable set `s`. -/
theorem tendsto_measure_of_measure_le_liminf [IsFiniteMeasure μ]
    (huniv : Tendsto (fun i ↦ μs i univ) l (𝓝 (μ univ)))
    (h : ∀ s, MeasurableSet s → μ s ≤ liminf (fun i ↦ μs i s) l) {s : Set α}
    (hs : MeasurableSet s) : Tendsto (fun i ↦ μs i s) l (𝓝 (μ s)) := by
  -- the bounds for `s` and for its complement are the bounds for the indicators of the two sets
  have hcompl (ν : Measure α) : ∫⁻ x, 1 - s.indicator 1 x ∂ν = ν sᶜ := by
    rw [← lintegral_indicator_one hs.compl]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ s <;> simp [hx]
  have hlim := tendsto_lintegral_of_le_liminf (f := fun _ ↦ s.indicator 1) (C := 1) (a := μ s)
    (b := μ sᶜ) huniv (fun _ ↦ measurable_one.indicator hs) ENNReal.one_ne_top
    (.of_forall fun i ↦ ae_of_all _ fun x ↦ indicator_le_self' (fun _ _ ↦ zero_le) x)
    (by simpa only [lintegral_indicator_one hs] using h s hs)
    (by simpa only [hcompl] using h _ hs.compl) (by rw [one_mul, measure_add_measure_compl hs])
  simpa only [lintegral_indicator_one hs] using hlim

/-- **Setwise convergence gives the convergence of the integrals of a bounded measurable
function.** If measures `μs i` converge setwise to a finite measure `μ` along any filter, and a
measurable `f` is eventually at most a finite constant `μs i`-almost everywhere, then
`∫⁻ f ∂μs i → ∫⁻ f ∂μ`. -/
theorem tendsto_lintegral_of_tendsto_measure [IsFiniteMeasure μ]
    (hμ : ∀ s, MeasurableSet s → Tendsto (fun i ↦ μs i s) l (𝓝 (μ s))) {f : α → ℝ≥0∞}
    (hf : Measurable f) {C : ℝ≥0∞} (hC : C ≠ ∞) (hfC : ∀ᶠ i in l, ∀ᵐ x ∂μs i, f x ≤ C) :
    Tendsto (fun i ↦ ∫⁻ x, f x ∂μs i) l (𝓝 (∫⁻ x, f x ∂μ)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hle := measure_le_liminf_of_tendsto_measure hμ
  refine tendsto_lintegral_of_le_liminf (hμ _ .univ) (fun _ ↦ hf) hC hfC
    (lintegral_le_liminf_lintegral_of_forall_measurableSet_measure_le_liminf_measure hf hle)
    (lintegral_le_liminf_lintegral_of_forall_measurableSet_measure_le_liminf_measure
      (measurable_const.sub hf) hle) ?_
  rw [← lintegral_const, ← lintegral_add_left hf]
  exact lintegral_mono fun x ↦ le_add_tsub

/-- **Setwise convergence preserves bounds on integrals.** Let measures `μs i` converge to `μ` on
every set of a sub-σ-algebra `m`. If the integral of an `m`-measurable function `f` is frequently at
most `c` under `μs i`, then it is at most `c` under `μ`. -/
theorem lintegral_le_of_tendsto_measure {m : MeasurableSpace α} (hm : m ≤ mα)
    (hμ : ∀ s, MeasurableSet[m] s → Tendsto (fun i ↦ μs i s) l (𝓝 (μ s))) {f : α → ℝ≥0∞}
    (hf : Measurable[m] f) {c : ℝ≥0∞} (hc : ∃ᶠ i in l, ∫⁻ x, f x ∂μs i ≤ c) :
    ∫⁻ x, f x ∂μ ≤ c := by
  have : l.NeBot := ⟨fun h ↦ by simp [h] at hc⟩
  rw [← lintegral_trim hm hf]
  refine (lintegral_le_liminf_lintegral_of_forall_measurableSet_measure_le_liminf_measure hf
    (measure_le_liminf_of_tendsto_measure (μs := fun i ↦ (μs i).trim hm) fun s hs ↦ by
      simpa only [trim_measurableSet_eq hm hs] using hμ s hs)).trans ?_
  exact liminf_le_of_frequently_le' (hc.mono fun i hi ↦ (lintegral_trim hm hf).trans_le hi)

/-- **Setwise convergence preserves comparisons of set integrals.** Let measures `μs i` converge
setwise to a finite measure `μ`. If, for every `c : ℕ`, the integral of `f` over the part of `s`
where `g ≤ c` is eventually at most that of `g` for `μs i`, then the integral of `f` over `s` is at
most that of `g` for `μ`. Neither function need be bounded or integrable. -/
theorem setLIntegral_le_setLIntegral_of_tendsto_measure [l.NeBot] [IsFiniteMeasure μ]
    (hμ : ∀ s, MeasurableSet s → Tendsto (fun i ↦ μs i s) l (𝓝 (μ s))) {f g : α → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) {s : Set α} (hs : MeasurableSet s)
    (h : ∀ c : ℕ, ∀ᶠ i in l,
      ∫⁻ x in s ∩ {x | g x ≤ c}, f x ∂μs i ≤ ∫⁻ x in s ∩ {x | g x ≤ c}, g x ∂μs i) :
    ∫⁻ x in s, f x ∂μ ≤ ∫⁻ x in s, g x ∂μ := by
  by_cases h_top : ∫⁻ x in s, g x ∂μ = ∞
  · exact h_top ▸ le_top
  have hsc (c : ℕ) : MeasurableSet (s ∩ {x | g x ≤ c}) :=
    hs.inter (measurableSet_le hg measurable_const)
  -- `s` is, up to a null set, the increasing union of its parts where `g ≤ c`
  have h_union : (⋃ c : ℕ, s ∩ {x | g x ≤ c}) =ᵐ[μ] s := by
    have h_le : (⋃ c : ℕ, s ∩ {x | g x ≤ c}) ≤ᵐ[μ] s :=
      .of_forall (iUnion_subset fun _ ↦ inter_subset_left)
    refine h_le.antisymm ?_
    filter_upwards [(ae_restrict_iff' hs).1 (ae_lt_top hg h_top)] with x hx hxs
    obtain ⟨c, hc⟩ := ENNReal.exists_nat_gt (hx hxs).ne
    exact mem_iUnion.2 ⟨c, hxs, hc.le⟩
  have h_mono : Monotone fun c : ℕ ↦ s ∩ {x | g x ≤ c} := fun c d hcd ↦
    inter_subset_inter_right s (ofPred_subset_ofPred.2 fun x hx ↦ hx.trans (by gcongr))
  rw [← setLIntegral_congr h_union, setLIntegral_iUnion_of_directed _ h_mono.directed_le]
  refine iSup_le fun c ↦ ?_
  have h_lim : Tendsto (fun i ↦ ∫⁻ x in s ∩ {x | g x ≤ c}, g x ∂μs i) l
      (𝓝 (∫⁻ x in s ∩ {x | g x ≤ c}, g x ∂μ)) := by
    simp only [← lintegral_indicator (hsc c)]
    refine tendsto_lintegral_of_tendsto_measure hμ (hg.indicator (hsc c))
      (ENNReal.natCast_ne_top c) (.of_forall fun i ↦ ae_of_all _ fun x ↦ ?_)
    exact indicator_apply_le' (fun hx ↦ hx.2) fun _ ↦ zero_le
  calc ∫⁻ x in s ∩ {x | g x ≤ c}, f x ∂μ
      ≤ liminf (fun i ↦ ∫⁻ x in s ∩ {x | g x ≤ c}, f x ∂μs i) l := by
        simp only [← lintegral_indicator (hsc c)]
        exact lintegral_le_liminf_lintegral_of_forall_measurableSet_measure_le_liminf_measure
          (hf.indicator (hsc c)) (measure_le_liminf_of_tendsto_measure hμ)
    _ ≤ liminf (fun i ↦ ∫⁻ x in s ∩ {x | g x ≤ c}, g x ∂μs i) l := liminf_le_liminf (h c)
    _ = ∫⁻ x in s ∩ {x | g x ≤ c}, g x ∂μ := h_lim.liminf_eq
    _ ≤ ∫⁻ x in s, g x ∂μ := lintegral_mono_set inter_subset_left

/-- **Dominated convergence along setwise convergent measures.** If measures `μs i` converge
setwise to a finite measure `μ` along a countably generated filter, and measurable functions
`f i`, eventually at most a finite constant `μs i`-almost everywhere, converge `μ`-almost
everywhere to `g`, then `∫⁻ f i ∂μs i → ∫⁻ g ∂μ`. -/
theorem tendsto_lintegral_of_tendsto_measure_of_tendsto [l.IsCountablyGenerated]
    [IsFiniteMeasure μ] (hμ : ∀ s, MeasurableSet s → Tendsto (fun i ↦ μs i s) l (𝓝 (μ s)))
    {f : ι → α → ℝ≥0∞} {g : α → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hfC : ∀ᶠ i in l, ∀ᵐ x ∂μs i, f i x ≤ C)
    (hfg : ∀ᵐ x ∂μ, Tendsto (fun i ↦ f i x) l (𝓝 (g x))) :
    Tendsto (fun i ↦ ∫⁻ x, f i x ∂μs i) l (𝓝 (∫⁻ x, g x ∂μ)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hle := measure_le_liminf_of_tendsto_measure hμ
  have hga : ∫⁻ x, g x ∂μ ≤ liminf (fun i ↦ ∫⁻ x, f i x ∂μs i) l :=
    (lintegral_congr_ae (hfg.mono fun x hx ↦ hx.liminf_eq.symm)).trans_le
      (lintegral_liminf_le_of_forall_measurableSet_measure_le_liminf_measure hle hf)
  have hgb : ∫⁻ x, C - g x ∂μ ≤ liminf (fun i ↦ ∫⁻ x, C - f i x ∂μs i) l :=
    (lintegral_congr_ae (hfg.mono fun x hx ↦
      (ENNReal.Tendsto.sub tendsto_const_nhds hx (.inl hC)).liminf_eq.symm)).trans_le
      (lintegral_liminf_le_of_forall_measurableSet_measure_le_liminf_measure hle
        fun i ↦ measurable_const.sub (hf i))
  refine tendsto_lintegral_of_le_liminf (hμ _ .univ) hf hC hfC hga hgb ?_
  rw [← lintegral_const, ← lintegral_add_left' (aemeasurable_of_tendsto_metrizable_ae l
    (fun i ↦ (hf i).aemeasurable) hfg)]
  exact lintegral_mono fun x ↦ le_add_tsub

/-- The Bochner integrals of `f i` against `μs i` converge to that of `g` against `μ` when the
Lebesgue integrals of their positive and negative parts do. -/
private lemma tendsto_integral_of_tendsto_lintegral_ofReal [IsFiniteMeasure μ]
    (hμ : Tendsto (fun i ↦ μs i univ) l (𝓝 (μ univ))) {f : ι → α → ℝ} {g : α → ℝ}
    (hf : ∀ i, Measurable (f i)) {C : ℝ} (hfC : ∀ᶠ i in l, ∀ᵐ x ∂μs i, ‖f i x‖ ≤ C)
    (hg : Integrable g μ)
    (h₁ : Tendsto (fun i ↦ ∫⁻ x, .ofReal (f i x) ∂μs i) l (𝓝 (∫⁻ x, .ofReal (g x) ∂μ)))
    (h₂ : Tendsto (fun i ↦ ∫⁻ x, .ofReal (-f i x) ∂μs i) l (𝓝 (∫⁻ x, .ofReal (-g x) ∂μ))) :
    Tendsto (fun i ↦ ∫ x, f i x ∂μs i) l (𝓝 (∫ x, g x ∂μ)) := by
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hg]
  refine (((ENNReal.tendsto_toReal hg.lintegral_lt_top.ne).comp h₁).sub
    ((ENNReal.tendsto_toReal hg.neg.lintegral_lt_top.ne).comp h₂)).congr' ?_
  filter_upwards [hfC, eventually_isFiniteMeasure_of_tendsto_measure_univ hμ] with i hi _
  exact (integral_eq_lintegral_pos_part_sub_lintegral_neg_part
    (.of_bound (hf i).aestronglyMeasurable C hi)).symm

/-- **Setwise convergence gives the convergence of the integrals of a bounded measurable
function.** If measures `μs i` converge setwise to a finite measure `μ` along any filter, and a
measurable real function `f` is eventually bounded by a constant `μs i`-almost everywhere, then
`∫ f ∂μs i → ∫ f ∂μ`. -/
theorem tendsto_integral_of_tendsto_measure [IsFiniteMeasure μ]
    (hμ : ∀ s, MeasurableSet s → Tendsto (fun i ↦ μs i s) l (𝓝 (μ s))) {f : α → ℝ}
    (hf : Measurable f) {C : ℝ} (hfC : ∀ᶠ i in l, ∀ᵐ x ∂μs i, ‖f x‖ ≤ C) :
    Tendsto (fun i ↦ ∫ x, f x ∂μs i) l (𝓝 (∫ x, f x ∂μ)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  -- the bound holds `μ`-almost everywhere, since `μs i` tends to `μ` on the set where it fails
  have hfμ : ∀ᵐ x ∂μ, ‖f x‖ ≤ C := by
    have hs : MeasurableSet {x | ¬‖f x‖ ≤ C} := (measurableSet_le hf.norm measurable_const).compl
    rw [ae_iff]
    exact measure_eq_zero_of_tendsto_measure (hμ _ hs) (hfC.mono fun _ hi ↦ ae_iff.1 hi)
  refine tendsto_integral_of_tendsto_lintegral_ofReal (hμ _ .univ) (fun _ ↦ hf) hfC
    (.of_bound hf.aestronglyMeasurable C hfμ) ?_ ?_
  · exact tendsto_lintegral_of_tendsto_measure hμ hf.ennreal_ofReal ENNReal.ofReal_ne_top
      (eventually_ae_ofReal_le (f := fun _ ↦ f) hfC)
  · exact tendsto_lintegral_of_tendsto_measure hμ hf.neg.ennreal_ofReal ENNReal.ofReal_ne_top
      (eventually_ae_ofReal_le (f := fun _ x ↦ -f x) (by simpa only [norm_neg] using hfC))

/-- **Convergence of the masses of the fibres gives the convergence of the integrals of a simple
function.** If a simple function `g` with values in a Banach space is integrable for `μ`, and the
masses `μs i (g ⁻¹' {y})` tend to `μ (g ⁻¹' {y})` along a filter for every nonzero value `y` of `g`,
then `∫ g ∂μs i → ∫ g ∂μ`. -/
theorem SimpleFunc.tendsto_integral_of_tendsto_measure_preimage_singleton {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (g : SimpleFunc α E)
    (hg : Integrable g μ)
    (h : ∀ y ∈ g.range, y ≠ 0 → Tendsto (fun i ↦ μs i (g ⁻¹' {y})) l (𝓝 (μ (g ⁻¹' {y})))) :
    Tendsto (fun i ↦ ∫ x, g x ∂μs i) l (𝓝 (∫ x, g x ∂μ)) := by
  have hμ := SimpleFunc.integrable_iff.1 hg
  -- the fibres of the nonzero values eventually have finite mass, so `g` is integrable
  have hgs : ∀ᶠ i in l, Integrable g (μs i) := by
    have h' : ∀ᶠ i in l, ∀ y ∈ g.range, y ≠ 0 → μs i (g ⁻¹' {y}) < ∞ :=
      (Finset.eventually_all _).2 fun y hy ↦ eventually_imp_distrib_left.2 fun h0 ↦
        (h y hy h0).eventually_lt_const (hμ y h0)
    filter_upwards [h'] with i hi
    refine SimpleFunc.integrable_iff.2 fun y h0 ↦ ?_
    by_cases hy : y ∈ g.range
    · exact hi y hy h0
    · simp [(g.preimage_eq_empty_iff y).2 hy]
  rw [g.integral_eq_sum hg]
  refine (tendsto_finsetSum _ fun y hy ↦ ?_).congr' (hgs.mono fun i hi ↦
    (g.integral_eq_sum hi).symm)
  rcases eq_or_ne y 0 with rfl | h0
  · simp [tendsto_const_nhds]
  · exact (tendsto_measureReal_of_tendsto_measure (hμ y h0).ne (h y hy h0)).smul_const y

/-- The almost everywhere limit `g` of measurable real functions `f i`, eventually bounded by a
constant `μs i`-almost everywhere, is `μ`-integrable when `μs i → μ` setwise, by Fatou's lemma for
`‖f i‖ₑ`. -/
private lemma integrable_of_tendsto_measure_of_tendsto [l.IsCountablyGenerated] [l.NeBot]
    [IsFiniteMeasure μ] (hμ : ∀ s, MeasurableSet s → Tendsto (fun i ↦ μs i s) l (𝓝 (μ s)))
    {f : ι → α → ℝ} {g : α → ℝ} (hf : ∀ i, Measurable (f i)) {C : ℝ}
    (hfC : ∀ᶠ i in l, ∀ᵐ x ∂μs i, ‖f i x‖ ≤ C)
    (hfg : ∀ᵐ x ∂μ, Tendsto (fun i ↦ f i x) l (𝓝 (g x))) : Integrable g μ := by
  refine ⟨aestronglyMeasurable_of_tendsto_ae l (fun i ↦ (hf i).aestronglyMeasurable) hfg, ?_⟩
  have hbd : ∀ᶠ i in l, ∫⁻ x, ‖f i x‖ₑ ∂μs i ≤ ENNReal.ofReal C * (μ univ + 1) := by
    filter_upwards [hfC, eventually_measure_univ_lt (hμ _ .univ)] with i hi hμi
    calc ∫⁻ x, ‖f i x‖ₑ ∂μs i
    _ ≤ ∫⁻ _, ENNReal.ofReal C ∂μs i := lintegral_mono_ae (hi.mono fun x hx ↦ by
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal hx)
    _ ≤ ENNReal.ofReal C * (μ univ + 1) := by
      rw [lintegral_const]
      gcongr
  calc ∫⁻ x, ‖g x‖ₑ ∂μ
  _ = ∫⁻ x, liminf (fun i ↦ ‖f i x‖ₑ) l ∂μ :=
    lintegral_congr_ae (hfg.mono fun x hx ↦ hx.eNorm.liminf_eq.symm)
  _ ≤ liminf (fun i ↦ ∫⁻ x, ‖f i x‖ₑ ∂μs i) l :=
    lintegral_liminf_le_of_forall_measurableSet_measure_le_liminf_measure
      (measure_le_liminf_of_tendsto_measure hμ) fun i ↦ (hf i).eNorm
  _ ≤ ENNReal.ofReal C * (μ univ + 1) := liminf_le_of_frequently_le' hbd.frequently
  _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.add_lt_top.2 ⟨measure_lt_top μ univ, ENNReal.one_lt_top⟩)

/-- **Dominated convergence along setwise convergent measures.** If measures `μs i` converge
setwise to a finite measure `μ` along a countably generated filter, and measurable real functions
`f i`, eventually bounded by a constant `μs i`-almost everywhere, converge `μ`-almost everywhere
to `g`, then `∫ f i ∂μs i → ∫ g ∂μ`. -/
theorem tendsto_integral_of_tendsto_measure_of_tendsto [l.IsCountablyGenerated]
    [IsFiniteMeasure μ] (hμ : ∀ s, MeasurableSet s → Tendsto (fun i ↦ μs i s) l (𝓝 (μ s)))
    {f : ι → α → ℝ} {g : α → ℝ} (hf : ∀ i, Measurable (f i)) {C : ℝ}
    (hfC : ∀ᶠ i in l, ∀ᵐ x ∂μs i, ‖f i x‖ ≤ C)
    (hfg : ∀ᵐ x ∂μ, Tendsto (fun i ↦ f i x) l (𝓝 (g x))) :
    Tendsto (fun i ↦ ∫ x, f i x ∂μs i) l (𝓝 (∫ x, g x ∂μ)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hg := integrable_of_tendsto_measure_of_tendsto hμ hf hfC hfg
  refine tendsto_integral_of_tendsto_lintegral_ofReal (hμ _ .univ) hf hfC hg ?_ ?_
  · exact tendsto_lintegral_of_tendsto_measure_of_tendsto hμ (fun i ↦ (hf i).ennreal_ofReal)
      ENNReal.ofReal_ne_top (eventually_ae_ofReal_le hfC)
      (hfg.mono fun x hx ↦ ENNReal.tendsto_ofReal hx)
  · exact tendsto_lintegral_of_tendsto_measure_of_tendsto hμ (fun i ↦ (hf i).neg.ennreal_ofReal)
      ENNReal.ofReal_ne_top
      (eventually_ae_ofReal_le (f := fun i x ↦ -f i x) (by simpa only [norm_neg] using hfC))
      (hfg.mono fun x hx ↦ ENNReal.tendsto_ofReal hx.neg)

end Convergence

section RandomMeasures

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Random measures that converge almost surely on each measurable set.** Let `νs i` be random
measures and `μ` a finite measure such that, for every measurable set `s`, almost surely,
`νs i s` tends to `μ s` along a filter. Then, for every bounded strongly measurable function `f`
with values in a Banach space, almost surely, `∫ f ∂νs i` tends to `∫ f ∂μ`. The event may depend on
`s`, and on `f`: in general the `νs i` do not converge setwise on one almost sure event. -/
theorem ae_tendsto_integral_of_forall_ae_tendsto_measure [CompleteSpace E] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure μ] {νs : ι → Ω → Measure α}
    (hν : ∀ s, MeasurableSet s → ∀ᵐ ω ∂P, Tendsto (fun i ↦ νs i ω s) l (𝓝 (μ s))) {f : α → E}
    (hf : StronglyMeasurable f) {C : ℝ} (hfC : ∀ x, ‖f x‖ ≤ C) :
    ∀ᵐ ω ∂P, Tendsto (fun i ↦ ∫ x, f x ∂νs i ω) l (𝓝 (∫ x, f x ∂μ)) := by
  rcases isEmpty_or_nonempty α with hα | ⟨⟨x₀⟩⟩
  · simp [integral_of_isEmpty, tendsto_const_nhds]
  have hC : 0 ≤ C := (norm_nonneg _).trans (hfC x₀)
  set ε : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 1)
  have hε (m : ℕ) : 0 < ε m := by positivity
  choose g hgC hg using fun m ↦
    (hf.aestronglyMeasurable (μ := μ)).exists_simpleFunc_measureReal_lt hC (.of_forall hfC) (hε m)
      (hε m)
  set B : ℕ → Set α := fun m ↦ {x | ε m ≤ ‖f x - g m x‖}
  have hB (m : ℕ) : MeasurableSet (B m) :=
    measurableSet_le measurable_const (hf.sub (g m).stronglyMeasurable).norm.measurable
  -- almost surely, the measures converge on the sets `B m` and on the fibres of the `g m`
  have hgν : ∀ᵐ ω ∂P, ∀ m, ∀ y ∈ (g m).range,
      Tendsto (fun i ↦ νs i ω (g m ⁻¹' {y})) l (𝓝 (μ (g m ⁻¹' {y}))) :=
    ae_all_iff.2 fun m ↦ (ae_ball_iff (g m).range.countable_toSet).2 fun y _ ↦
      hν _ ((g m).measurableSet_fiber y)
  filter_upwards [hν _ .univ, ae_all_iff.2 fun m ↦ hν _ (hB m), hgν] with ω hu hBω hgω
  refine Metric.tendsto_nhds.2 fun δ hδ ↦ ?_
  obtain ⟨m, hm⟩ : ∃ m, ε m * (2 * (μ.real univ + 2 * C)) < δ := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const
      (2 * (μ.real univ + 2 * C))
    rw [zero_mul] at h
    exact (h.eventually (gt_mem_nhds hδ)).exists
  -- the distance between the integrals of `f` is at most the sum of three terms with a small limit
  set c := ε m * μ.real univ + 2 * C * μ.real (B m)
  have hc : c + 0 + c < δ := by
    have h : 2 * C * μ.real (B m) ≤ 2 * C * ε m := by gcongr; exact (hg m).le
    linarith
  have hlim : Tendsto (fun i ↦ (ε m * (νs i ω).real univ + 2 * C * (νs i ω).real (B m)) +
      dist (∫ x, g m x ∂νs i ω) (∫ x, g m x ∂μ) + c) l (𝓝 (c + 0 + c)) :=
    ((((tendsto_measureReal_of_tendsto_measure (measure_ne_top μ _) hu).const_mul _).add
      ((tendsto_measureReal_of_tendsto_measure (measure_ne_top μ _) (hBω m)).const_mul _)).add
      (tendsto_iff_dist_tendsto_zero.1
        ((g m).tendsto_integral_of_tendsto_measure_preimage_singleton
          (g m).integrable_of_isFiniteMeasure fun y hy _ ↦ hgω m y hy))).add_const c
  filter_upwards [hlim.eventually (gt_mem_nhds hc),
    eventually_isFiniteMeasure_of_tendsto_measure_univ hu] with i hi _
  refine ((dist_triangle4 _ (∫ x, g m x ∂νs i ω) (∫ x, g m x ∂μ) _).trans ?_).trans_lt hi
  rw [dist_eq_norm (∫ x, f x ∂νs i ω), dist_comm (∫ x, g m x ∂μ) (∫ x, f x ∂μ),
    dist_eq_norm (∫ x, f x ∂μ)]
  gcongr <;> exact norm_integral_sub_integral_le_add hf.aestronglyMeasurable
    (g m).stronglyMeasurable.aestronglyMeasurable (.of_forall hfC) (.of_forall (hgC m)) (hε m).le

end RandomMeasures

section Products

/-- **Lower setwise limits pass to products.** If `μ s ≤ liminf (μs i s)` and
`ν t ≤ liminf (νs i t)` along a countably generated filter for all measurable sets `s` and `t`,
where `ν` and the `νs i` are s-finite, then the products satisfy the same inequality on every
measurable set. -/
theorem measure_prod_le_liminf_measure_prod [l.IsCountablyGenerated] {νs : ι → Measure β}
    {ν : Measure β} [SFinite ν] [∀ i, SFinite (νs i)]
    (hμ : ∀ s, MeasurableSet s → μ s ≤ liminf (fun i ↦ μs i s) l)
    (hν : ∀ s, MeasurableSet s → ν s ≤ liminf (fun i ↦ νs i s) l) {s : Set (α × β)}
    (hs : MeasurableSet s) : μ.prod ν s ≤ liminf (fun i ↦ (μs i).prod (νs i) s) l := by
  simp_rw [Measure.prod_apply hs]
  exact (lintegral_mono fun x ↦ hν _ (measurable_prodMk_left hs)).trans
    (lintegral_liminf_le_of_forall_measurableSet_measure_le_liminf_measure hμ
      fun i ↦ measurable_measure_prodMk_left hs)

/-- Lower setwise limits of the products indexed by `Fin n`. -/
private lemma measure_pi_fin_le_liminf [l.IsCountablyGenerated] (n : ℕ) :
    ∀ {γ : Fin n → Type*} [∀ j, MeasurableSpace (γ j)] {μs : ι → (j : Fin n) → Measure (γ j)}
      {μ : (j : Fin n) → Measure (γ j)} [∀ i j, SigmaFinite (μs i j)] [∀ j, SigmaFinite (μ j)],
      (∀ j s, MeasurableSet s → μ j s ≤ liminf (fun i ↦ μs i j s) l) →
      ∀ {s : Set ((j : Fin n) → γ j)}, MeasurableSet s →
        Measure.pi μ s ≤ liminf (fun i ↦ Measure.pi (μs i) s) l := by
  induction n with
  | zero =>
    intro γ _ μs μ _ _ _ s _
    have h (ν : (j : Fin 0) → Measure (γ j)) : Measure.pi ν s = Measure.dirac isEmptyElim s := by
      rw [Measure.pi_of_empty]
    simp_rw [h]
    exact le_liminf_of_le (by isBoundedDefault) (.of_forall fun _ ↦ le_rfl)
  | succ n ih =>
    intro γ _ μs μ _ _ hμ s hs
    have h (ν : (j : Fin (n + 1)) → Measure (γ j)) [∀ j, SigmaFinite (ν j)] :
        Measure.pi ν s = ((ν 0).prod (Measure.pi fun j ↦ ν (Fin.succAbove 0 j)))
          ((MeasurableEquiv.piFinSuccAbove γ 0).symm ⁻¹' s) :=
      ((measurePreserving_piFinSuccAbove ν 0).symm.measure_preimage_equiv s).symm
    simp_rw [h]
    exact measure_prod_le_liminf_measure_prod (hμ 0)
      (fun t ht ↦ ih (fun j ↦ hμ (Fin.succAbove 0 j)) ht)
      ((MeasurableEquiv.piFinSuccAbove γ 0).symm.measurable hs)

/-- **Lower setwise limits pass to finite products.** If, for each `j` of a finite type, σ-finite
measures satisfy `μ j s ≤ liminf (μs i j s)` along a countably generated filter for every
measurable set `s`, then their products satisfy
`Measure.pi μ s ≤ liminf (Measure.pi (μs i) s)` for every measurable set `s`. -/
theorem measure_pi_le_liminf_measure_pi [l.IsCountablyGenerated] {κ : Type*} [Fintype κ]
    {γ : κ → Type*} [∀ j, MeasurableSpace (γ j)] {μs : ι → (j : κ) → Measure (γ j)}
    {μ : (j : κ) → Measure (γ j)} [∀ i j, SigmaFinite (μs i j)] [∀ j, SigmaFinite (μ j)]
    (hμ : ∀ j s, MeasurableSet s → μ j s ≤ liminf (fun i ↦ μs i j s) l)
    {s : Set ((j : κ) → γ j)} (hs : MeasurableSet s) :
    Measure.pi μ s ≤ liminf (fun i ↦ Measure.pi (μs i) s) l := by
  classical
  set e := (Fintype.equivFin κ).symm
  have h (ν : (j : κ) → Measure (γ j)) [∀ j, SigmaFinite (ν j)] :
      Measure.pi ν s = Measure.pi (fun j ↦ ν (e j)) (MeasurableEquiv.piCongrLeft γ e ⁻¹' s) :=
    ((measurePreserving_piCongrLeft ν e).measure_preimage_equiv s).symm
  simp_rw [h]
  exact measure_pi_fin_le_liminf _ (fun j ↦ hμ (e j))
    ((MeasurableEquiv.piCongrLeft γ e).measurable hs)

/-- **Setwise convergence of products.** If measures `μs i` and `νs i` converge setwise to
finite measures `μ` and `ν` along a countably generated filter, the products `(μs i).prod (νs i)`
converge setwise to `μ.prod ν`. -/
theorem tendsto_measure_prod_of_tendsto_measure [l.IsCountablyGenerated] {νs : ι → Measure β}
    {ν : Measure β} [∀ i, SFinite (νs i)] [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ s, MeasurableSet s → Tendsto (fun i ↦ μs i s) l (𝓝 (μ s)))
    (hν : ∀ s, MeasurableSet s → Tendsto (fun i ↦ νs i s) l (𝓝 (ν s))) {s : Set (α × β)}
    (hs : MeasurableSet s) : Tendsto (fun i ↦ (μs i).prod (νs i) s) l (𝓝 (μ.prod ν s)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  refine tendsto_measure_of_measure_le_liminf ?_ (fun t ht ↦ measure_prod_le_liminf_measure_prod
    (measure_le_liminf_of_tendsto_measure hμ) (measure_le_liminf_of_tendsto_measure hν) ht) hs
  simp_rw [← univ_prod_univ, Measure.prod_prod]
  exact ENNReal.Tendsto.mul (hμ _ .univ) (.inr (measure_ne_top ν _)) (hν _ .univ)
    (.inr (measure_ne_top μ _))

/-- **Setwise convergence of finite products.** If, for each `j` of a finite type, measures
`μs i j` converge setwise to a finite measure `μ j` along a countably generated filter, the
products `Measure.pi (μs i)` converge setwise to `Measure.pi μ`. For the powers
`Measure.pi fun _ : Fin n ↦ μs i` of setwise convergent probability measures, this is a step of
[EVR26, Note 19]. -/
theorem tendsto_measure_pi_of_tendsto_measure [l.IsCountablyGenerated] {κ : Type*} [Fintype κ]
    {γ : κ → Type*} [∀ j, MeasurableSpace (γ j)] {μs : ι → (j : κ) → Measure (γ j)}
    {μ : (j : κ) → Measure (γ j)} [∀ i j, SigmaFinite (μs i j)] [∀ j, IsFiniteMeasure (μ j)]
    (hμ : ∀ j s, MeasurableSet s → Tendsto (fun i ↦ μs i j s) l (𝓝 (μ j s)))
    {s : Set ((j : κ) → γ j)} (hs : MeasurableSet s) :
    Tendsto (fun i ↦ Measure.pi (μs i) s) l (𝓝 (Measure.pi μ s)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  refine tendsto_measure_of_measure_le_liminf ?_ (fun t ht ↦ measure_pi_le_liminf_measure_pi
    (fun j ↦ measure_le_liminf_of_tendsto_measure (hμ j)) ht) hs
  simp_rw [Measure.pi_univ]
  exact ENNReal.tendsto_finsetProd_of_ne_top _ (fun j _ ↦ hμ j _ .univ)
    fun j _ ↦ measure_ne_top _ _

/-- **Setwise convergence of finite products along an arbitrary filter.** Let the σ-finite measures
`μs i j` tend to a finite measure `μ j` on every measurable set, for every `j` in a finite type. If
`μs i j ≤ νs i j` for measures `νs i j` whose product over `j` tends to a finite measure `ξ` on
every measurable set, then the product over `j` of the `μs i j` tends to the product of the `μ j` on
every measurable set. For a countably generated filter, the measures `νs i j` are not needed: see
`MeasureTheory.tendsto_measure_pi_of_tendsto_measure`. -/
theorem tendsto_measure_pi_of_le_of_tendsto {κ : Type*} [Fintype κ]
    {γ : κ → Type*} [∀ j, MeasurableSpace (γ j)] {μs νs : ι → (j : κ) → Measure (γ j)}
    {μ : (j : κ) → Measure (γ j)} {ξ : Measure ((j : κ) → γ j)} [IsFiniteMeasure ξ]
    [∀ i j, SigmaFinite (μs i j)] [∀ j, IsFiniteMeasure (μ j)] (hle : ∀ i j, μs i j ≤ νs i j)
    (hμ : ∀ j s, MeasurableSet s → Tendsto (fun i ↦ μs i j s) l (𝓝 (μ j s)))
    (hν : ∀ s, MeasurableSet s → Tendsto (fun i ↦ Measure.pi (νs i) s) l (𝓝 (ξ s)))
    {s : Set ((j : κ) → γ j)} (hs : MeasurableSet s) :
    Tendsto (fun i ↦ Measure.pi (μs i) s) l (𝓝 (Measure.pi μ s)) := by
  refine (tendsto_iff_ultrafilter _ _ _).2 fun 𝒰 h𝒰 ↦ ?_
  -- along an ultrafilter, the products have a limit, which is a measure below `ξ`
  obtain ⟨π, -, hπ⟩ := exists_measure_le_forall_tendsto_ultrafilter 𝒰 (ξ := ξ)
    (P := fun i ↦ Measure.pi (μs i)) fun t ht ↦ le_of_tendsto_of_tendsto
      (tendsto_ultrafilterContent 𝒰 _ t) ((hν t ht).mono_left h𝒰)
      (.of_forall fun i ↦ Measure.pi_mono (hle i) t)
  -- on the boxes, this limit is the product of the limits
  have hμπ : Measure.pi μ = π := by
    refine Measure.pi_eq fun t ht ↦ tendsto_nhds_unique (hπ _ (.univ_pi ht)) ?_
    simp only [Measure.pi_pi]
    exact ENNReal.tendsto_finsetProd_of_ne_top _ (fun j _ ↦ (hμ j _ (ht j)).mono_left h𝒰)
      fun j _ ↦ measure_ne_top _ _
  rw [hμπ]
  exact hπ s hs

end Products

/-! ### Countable spaces -/

/-- On a countable space, if the masses of the points under a family `κ x` of probability measures
are lower semicontinuous in `x`, then the masses of all sets are continuous in `x`. -/
theorem continuous_measure_of_lowerSemicontinuous_singleton {X : Type*} [TopologicalSpace X]
    [Countable α] [MeasurableSingletonClass α] {κ : X → Measure α}
    [∀ x, IsProbabilityMeasure (κ x)] (h : ∀ a, LowerSemicontinuous fun x ↦ κ x {a}) (s : Set α) :
    Continuous fun x ↦ κ x s := by
  have hlsc (t : Set α) : LowerSemicontinuous fun x ↦ κ x t := by
    simp_rw [← Measure.tsum_indicator_apply_singleton _ t t.to_countable.measurableSet]
    refine lowerSemicontinuous_tsum fun a ↦ ?_
    by_cases ha : a ∈ t
    · simpa [ha] using h a
    · simpa [ha] using lowerSemicontinuous_const
  exact continuous_iff_continuousAt.2 fun x ↦ tendsto_measure_of_measure_le_liminf (by simp)
    (fun t _ ↦ (hlsc t).le_liminf x) s.to_countable.measurableSet

end MeasureTheory
