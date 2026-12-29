/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.MeasureTheory.Measure.ProbabilityMeasure.Mixture
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Statlib.EValues.RIPr
public import Statlib.ForMathlib.MeasureTheory.Integral.EReal.EIntegral
import LMLExplore.InformationTheory.KullbackLeibler.KLIntegral.Basic
import LMLExplore.MeasureTheory.Integral.BoundedMeasurable
import LMLExplore.MeasureTheory.Integral.EReal
import LMLExplore.MeasureTheory.Measure.Setwise.Convergence
import LMLExplore.MeasureTheory.Measure.TotalVariation.Basic
import LMLExplore.Topology.Semicontinuity.ENNReal
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Consequences of the variational formulas of the relative entropy

For probability measures `μ ≪ ν` and a nonnegative function `f`,
`∫ log f dμ ≤ log ∫ f dν + KL(μ ‖ ν)`, with the expected logarithm in `EReal` and the integral of
`f` a lower integral. This is the Donsker–Varadhan (Gibbs) inequality written for `f = exp g`, with
no integrability: both sides may be infinite. It bounds an expected logarithm under `μ` by an
expectation under a reference law `ν`, at the price of the relative entropy.

The proof uses Statlib's variational form of the relative entropy, the largest expected logarithm
of an e-variable for the simple null `{ν}` (`ProbabilityTheory.maxUtility_singleton_eq_klDiv`):
when `0 < ∫ f dν < ∞`, the function `f / ∫ f dν` is such an e-variable.

The linearized form `∫ g dμ - ∫ (exp g - 1) dν ≤ KL(μ ‖ ν)` of the inequality, without the
logarithm (`TauCeti.ofReal_integral_sub_integral_exp_sub_one_le_klDiv`), at `g = f - m` for a
number `m`, bounds `∫ f dμ` by `KL(μ ‖ ν) + exp (-m) ∫ exp f dν` up to an explicit constant. It is
linear in `∫ exp f dν`, so that it can be averaged over a parameter of `f` or of `ν`.

For a set `s`, the entropy inequality `t μ(s) - (exp t - 1) ν(s) ≤ KL(μ ‖ ν)`
(`TauCeti.ofReal_mul_measureReal_sub_le_klDiv`) at `t = log (1 / ν(s))` is a change of measure:
a set of positive `μ`-probability has `ν`-probability at least `exp (- (KL(μ ‖ ν) + 1) / μ(s))`.
For a set that carries `μ`, the first inequality at the indicator of `s` gives the sharp form
`log (1 / ν(s)) ≤ KL(μ ‖ ν)`.

Applied to the logarithm of the likelihood ratio on a finite set `F` of atoms charged by both
laws, Tau Ceti's real form of the Donsker–Varadhan inequality
(`TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv`) bounds the relative entropy from below
by the contribution of these atoms: `∑_{j ∈ F} Q {j} log (Q {j} / P {j}) - log 2 ≤ KL(Q ‖ P)`.

As a supremum of weakly continuous functions, the relative entropy is jointly lower semicontinuous
for the convergence in distribution (`TauCeti.lowerSemicontinuous_klDiv_probabilityMeasure`), and so
are the weighted sums of relative entropies of families of probability measures. The relative
entropy from a fixed law to the mixture of a weakly continuous family of laws is a lower
semicontinuous function of the mixing law.

On an arbitrary measurable space, Statlib's `klIntegral` is in the same way a supremum of functions
that are continuous for the setwise convergence of finite measures, since the integrals of bounded
measurable functions are. So it is jointly lower semicontinuous for setwise convergence, hence for
the total variation distance, on finite measures of any masses.

## Main statements

* `InformationTheory.ofReal_integral_add_sub_le_klDiv_add_mul_lintegral_exp`: for finite measures
  `μ` and `ν`, a `μ`-integrable `f`, almost everywhere measurable under `ν`, and a real `m`,
  `∫ f dμ + ν(univ) - m μ(univ) ≤ KL(μ ‖ ν) + exp (-m) ∫⁻ exp f dν`.
* `InformationTheory.eintegral_log_le_log_lintegral_add_klDiv`: for `μ ≪ ν`,
  `∫ᵉ log f dμ ≤ log (∫⁻ f dν) + klDiv μ ν`.
* `InformationTheory.log_inv_measureReal_le_toReal_klDiv_add_one_div`: the change of measure
  `log (1 / ν(s)) ≤ (KL(μ ‖ ν) + 1) / μ(s)` for finite measures with `KL(μ ‖ ν) < ∞`.
* `InformationTheory.log_inv_measure_le_klDiv_of_measure_compl_eq_zero`: for probability measures
  and a set `s` with `μ sᶜ = 0`, `log (1 / ν(s)) ≤ KL(μ ‖ ν)`.
* `InformationTheory.ofReal_sum_mul_log_sub_log_two_le_klDiv`: for probability measures `Q` and
  `P` and a finite set `F` of points charged by both,
  `∑_{j ∈ F} Q {j} log (Q {j} / P {j}) - log 2 ≤ KL(Q ‖ P)`.
* `InformationTheory.lowerSemicontinuous_sum_mul_klDiv`: on pseudo-metrizable spaces with their
  Borel σ-algebras, `(μ, ν) ↦ ∑ i ∈ s, w i * KL(μ i ‖ ν i)` is jointly lower semicontinuous on
  families of probability measures, for weights `w i : ℝ≥0`.
* `ProbabilityTheory.klIntegral_le_liminf_of_tendsto_measure`: if `μs i → μ` and `νs i → ν` setwise,
  with `μ` and `ν` finite, then `klIntegral μ ν ≤ liminf klIntegral (μs i) (νs i)`.
* `ProbabilityTheory.klIntegral_le_liminf_of_tendsto_etvDist`: the same for the convergence in total
  variation, with no hypothesis on the measures.
* `ProbabilityTheory.lowerSemicontinuous_klIntegral_mixture`: for a weakly continuous family `p` of
  laws, the relative entropy from a law `Q` to the mixture `∫ p y ∂π(y)` is a lower semicontinuous
  function of the mixing law `π`.

## Implementation notes

The statement of `eintegral_log_le_log_lintegral_add_klDiv` is adapted from the lemma of the same
name in `EValuesResearch/Results/Numeraire.lean` (commit `9eee1f2`) of the paper project
`RemyDegenne/evalues_research`, which assumes `klDiv μ ν ≠ ∞` and a measurable `f` and proves it
through the density `dμ/dν` for the regret of the mixture numeraires [EVR26, Note 14]; here it
assumes `μ ≪ ν` and an almost everywhere measurable `f`. The lower semicontinuity
`lowerSemicontinuous_sum_mul_klDiv` is adapted from a step of
`EValuesResearch/Results/DesignWeak.lean` (commit `cb8238f`) of the same project
[EVR26, Note 55], for finite sums over any index type and a space for each index.
The lower semicontinuity of `klIntegral` in total variation is adapted from
`ProbabilityTheory.klIntegral_le_of_tendsto_etvDist` of
`EValuesResearch/ForLMLExplore/EValues/KLInf/Compact.lean` (commit `6db2ef6`) of the same project,
where the first measure is fixed; here it is deduced from the joint lower semicontinuity for setwise
convergence. The lower semicontinuity `lowerSemicontinuous_klIntegral_mixture` is adapted from
`EValuesResearch/ForLMLExplore/EValues/EffectiveSet/SmoothedNull.lean` (commit `6db2ef6`) of the
same project.

## References

* M. D. Donsker and S. R. S. Varadhan, *Asymptotic evaluation of certain Markov process
  expectations for large time. IV*, Comm. Pure Appl. Math. 36 (1983), 183–212.
* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 55 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 14, *Asymptotic log-optimality of the mixture numeraire*; Note 55,
  *Classes that are not dominated: attaining the rate and `D*` with one procedure*.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace InformationTheory

variable {α : Type*} {mα : MeasurableSpace α}

/-- **The linearized Donsker–Varadhan inequality.** Let `μ` and `ν` be finite measures, `f` a real
function integrable under `μ` and almost everywhere measurable under `ν`, and `m` a real number.
Then `∫ f dμ + ν(univ) - m μ(univ) ≤ KL(μ ‖ ν) + exp (-m) ∫⁻ exp f dν`. The right side may be
infinite. -/
theorem ofReal_integral_add_sub_le_klDiv_add_mul_lintegral_exp {μ ν : Measure α} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {f : α → ℝ} (hf : Integrable f μ) (hfν : AEMeasurable f ν) (m : ℝ) :
    ENNReal.ofReal (∫ x, f x ∂μ + ν.real Set.univ - m * μ.real Set.univ) ≤
      klDiv μ ν + ENNReal.ofReal (Real.exp (-m)) * ∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂ν := by
  by_cases htop : ∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂ν = ∞
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne', add_top]
    exact le_top
  have hexp : Integrable (fun x ↦ Real.exp (f x)) ν :=
    (lintegral_ofReal_ne_top_iff_integrable hfν.exp.aestronglyMeasurable
      (ae_of_all _ fun x ↦ (Real.exp_pos _).le)).1 htop
  have hsub (x : α) : Real.exp (f x - m) = Real.exp (-m) * Real.exp (f x) := by
    rw [← Real.exp_add, neg_add_eq_sub]
  have hDV := TauCeti.ofReal_integral_sub_integral_exp_sub_one_le_klDiv (μ := μ) (ν := ν)
    (f := fun x ↦ f x - m) (hf.sub (integrable_const m))
    (by simpa only [Function.comp_def, hsub] using hexp.const_mul (Real.exp (-m)))
  simp_rw [hsub] at hDV
  rw [integral_sub hf (integrable_const m), integral_sub (hexp.const_mul _) (integrable_const 1),
    integral_const_mul] at hDV
  rw [← ofReal_integral_eq_lintegral_ofReal hexp (ae_of_all _ fun x ↦ (Real.exp_pos _).le),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine le_trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    (ENNReal.ofReal_add_le.trans (add_le_add_left hDV _))
  simp only [integral_const, smul_eq_mul]
  ring

/-- **The Donsker–Varadhan inequality** for the logarithm of a nonnegative function: for
probability measures `μ ≪ ν` and an almost everywhere measurable `f`,
`∫ log f dμ ≤ log ∫ f dν + KL(μ ‖ ν)`. Both sides may be infinite. Without `μ ≪ ν`, the relative
entropy is infinite and so is the right side, unless `f = 0` almost everywhere under `ν`, where
the bound may fail. -/
theorem eintegral_log_le_log_lintegral_add_klDiv {μ ν : Measure α} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμν : μ ≪ ν) {f : α → ℝ≥0∞} (hf : AEMeasurable f ν) :
    ∫ᵉ x, ENNReal.log (f x) ∂μ ≤ ENNReal.log (∫⁻ x, f x ∂ν) + klDiv μ ν := by
  -- replace `f` by a measurable version
  rw [eintegral_congr_ae ((hμν.ae_eq hf.ae_eq_mk).mono fun x hx ↦ by rw [hx]),
    lintegral_congr_ae hf.ae_eq_mk]
  set g := hf.mk f
  have hg : Measurable g := hf.measurable_mk
  set c := ∫⁻ x, g x ∂ν
  rcases eq_or_ne c 0 with h0 | h0
  · -- `g = 0` almost everywhere under `ν`, hence under `μ`
    have h : ∀ᵐ x ∂μ, ENNReal.log (g x) = ⊥ :=
      (hμν.ae_eq ((lintegral_eq_zero_iff hg).1 h0)).mono fun x hx ↦ by simp [hx]
    rw [eintegral_congr_ae h, eintegral_const, measure_univ]
    simp
  rcases eq_or_ne c ∞ with htop | htop
  · rw [htop, ENNReal.log_top, EReal.top_add_of_ne_bot (EReal.coe_ennreal_ne_bot _)]
    exact le_top
  -- `g / c` is an e-variable for `{ν}`, whose largest expected logarithm is `klDiv μ ν`
  have hX : IsEVar (fun x ↦ g x / c) {ν} := ⟨hg.div_const c, fun P hP ↦ by
    simp_rw [Set.mem_singleton_iff.1 hP, div_eq_mul_inv]
    rw [lintegral_mul_const _ hg, ENNReal.mul_inv_cancel h0 htop]⟩
  have hKL : ∫ᵉ x, ENNReal.log (g x / c) ∂μ ≤ klDiv μ ν := by
    simpa [logUtility_apply, maxUtility_singleton_eq_klDiv] using
      hX.eintegral_le_maxUtility μ logUtility
  calc ∫ᵉ x, ENNReal.log (g x) ∂μ
  _ = ∫ᵉ x, ENNReal.log (c * (g x / c)) ∂μ :=
    eintegral_congr fun x ↦ by rw [ENNReal.mul_div_cancel h0 htop]
  _ = ∫ᵉ x, ENNReal.log (g x / c) ∂μ + ENNReal.log c :=
    eintegral_log_const_mul h0 htop (by fun_prop)
  _ ≤ klDiv μ ν + ENNReal.log c := by gcongr
  _ = ENNReal.log c + klDiv μ ν := add_comm _ _

/-- **A set that carries `μ`.** For probability measures `μ` and `ν` and a set `s` with `μ sᶜ = 0`,
`log (1 / ν(s)) ≤ KL(μ ‖ ν)`. Both sides may be infinite, and `s` need not be measurable. -/
lemma log_inv_measure_le_klDiv_of_measure_compl_eq_zero {μ ν : Measure α} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {s : Set α} (hμs : μ sᶜ = 0) :
    ENNReal.log (ν s)⁻¹ ≤ (klDiv μ ν : EReal) := by
  by_cases hμν : μ ≪ ν
  swap
  · simp [klDiv_of_not_ac hμν]
  -- a measurable subset `tᶜ` of `s` that also carries `μ`
  obtain ⟨t, hst, ht, hμt⟩ := exists_measurable_superset_of_null hμs
  refine (ENNReal.log_monotone (ENNReal.inv_le_inv.2
    (measure_mono (Set.compl_subset_comm.1 hst)))).trans ?_
  have h := eintegral_log_le_log_lintegral_add_klDiv hμν
    (measurable_one.indicator ht.compl).aemeasurable
  -- the logarithm of the indicator of `tᶜ` is `0` almost everywhere under `μ`
  have h0 : ∫ᵉ x, ENNReal.log (tᶜ.indicator 1 x) ∂μ = 0 := by
    rw [eintegral_congr_ae (g := fun _ ↦ 0), eintegral_const, zero_mul]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hμt] with x hx
    simp [hx]
  rw [h0, lintegral_indicator_one ht.compl] at h
  rw [ENNReal.log_inv, ← zero_sub]
  exact EReal.sub_le_of_le_add' h

/-- **Change of measure for a set.** For finite measures `μ`, `ν` with `KL(μ ‖ ν) < ∞` and a set
`s` of positive `μ`-measure, `log (1 / ν(s)) ≤ (KL(μ ‖ ν) + 1) / μ(s)`. -/
lemma log_inv_measureReal_le_toReal_klDiv_add_one_div {μ ν : Measure α} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hμν : klDiv μ ν ≠ ⊤) {s : Set α} (hs : 0 < μ.real s) :
    Real.log (ν.real s)⁻¹ ≤ ((klDiv μ ν).toReal + 1) / μ.real s := by
  rw [le_div_iff₀ hs]
  rcases (measureReal_nonneg : 0 ≤ ν.real s).eq_or_lt with h0 | hp0
  · rw [← h0, inv_zero, Real.log_zero, zero_mul]
    positivity
  -- the entropy inequality `t μ(s) - (exp t - 1) ν(s) ≤ KL(μ ‖ ν)` at `t = log (1 / ν(s))`
  have hent := TauCeti.ofReal_mul_measureReal_sub_le_klDiv (μ := μ) (ν := ν) (s := s)
    (Real.log (ν.real s)⁻¹)
  rw [Real.exp_log (inv_pos.2 hp0), ← ENNReal.ofReal_toReal hμν,
    ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, sub_mul, inv_mul_cancel₀ hp0.ne',
    one_mul] at hent
  linarith

/-- **The Donsker–Varadhan bound on a finite block of atoms.** For probability measures `Q` and
`P` on a measurable space with measurable singletons and a finite set `F` of points charged by both,
`∑_{j ∈ F} Q {j} log (Q {j} / P {j}) - log 2 ≤ KL(Q ‖ P)`. -/
theorem ofReal_sum_mul_log_sub_log_two_le_klDiv [MeasurableSingletonClass α]
    (Q P : Measure α) [IsProbabilityMeasure Q] [IsProbabilityMeasure P] (F : Finset α)
    (hQ : ∀ j ∈ F, 0 < Q.real {j}) (hP : ∀ j ∈ F, 0 < P.real {j}) :
    ENNReal.ofReal (∑ j ∈ F, Q.real {j} * Real.log (Q.real {j} / P.real {j}) - Real.log 2) ≤
      klDiv Q P := by
  classical
  set q : α → ℝ := fun j ↦ Q.real {j} with hq_def
  set p : α → ℝ := fun j ↦ P.real {j} with hp_def
  -- the logarithm of the likelihood ratio on the points of `F`
  set f : α → ℝ := fun x ↦ ∑ j ∈ F, ({j} : Set α).indicator (fun _ ↦ Real.log (q j / p j)) x
    with hf_def
  have hsingle (c : α → ℝ) (x : α) :
      ∑ j ∈ F, ({j} : Set α).indicator (fun _ ↦ c j) x = if x ∈ F then c x else 0 := by
    split_ifs with hx
    · rw [Finset.sum_eq_single x (fun j _ hj ↦ Set.indicator_of_notMem
        (by simpa using Ne.symm hj) _) (fun h ↦ absurd hx h)]
      simp
    · exact Finset.sum_eq_zero fun j hj ↦ Set.indicator_of_notMem
        (by rintro rfl; exact hx hj) _
  have hint_ind (μ : Measure α) [IsFiniteMeasure μ] (c : α → ℝ) :
      Integrable (fun x ↦ ∑ j ∈ F, ({j} : Set α).indicator (fun _ ↦ c j) x) μ :=
    integrable_finsetSum _ fun j _ ↦ (integrable_const _).indicator (measurableSet_singleton j)
  have hexpf (x : α) : Real.exp (f x) =
      1 + ∑ j ∈ F, ({j} : Set α).indicator (fun _ ↦ q j / p j - 1) x := by
    simp only [hf_def]
    rw [hsingle, hsingle]
    split_ifs with hx
    · rw [Real.exp_log (div_pos (hQ x hx) (hP x hx))]; ring
    · simp
  have hexpi : Integrable (fun x ↦ Real.exp (f x)) P := by
    simp_rw [hexpf]
    exact (integrable_const 1).add (hint_ind _ _)
  have hDV := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv (μ := Q) (ν := P)
    (hint_ind _ _) hexpi
  have hIf : ∫ x, f x ∂Q = ∑ j ∈ F, q j * Real.log (q j / p j) := by
    rw [hf_def, integral_finsetSum _ fun j _ ↦
      (integrable_const _).indicator (measurableSet_singleton j)]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [integral_indicator_const _ (measurableSet_singleton j), smul_eq_mul]
  have hIe : ∫ x, Real.exp (f x) ∂P ≤ 2 := by
    simp_rw [hexpf]
    rw [integral_add (integrable_const 1) (hint_ind _ _), integral_const, probReal_univ,
      one_smul, integral_finsetSum _ fun j _ ↦
        (integrable_const _).indicator (measurableSet_singleton j)]
    have hsum : ∑ j ∈ F, ∫ x, ({j} : Set α).indicator (fun _ ↦ q j / p j - 1) x ∂P
        ≤ ∑ j ∈ F, Q.real {j} := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rw [integral_indicator_const _ (measurableSet_singleton j), smul_eq_mul, mul_sub,
        mul_div_cancel₀ _ (hP j hj).ne', mul_one]
      linarith [hP j hj]
    have hF : ∑ j ∈ F, Q.real {j} ≤ 1 := by
      rw [← measureReal_biUnion_finset (fun i _ j _ hij ↦ Set.disjoint_singleton.2 hij)
        (fun j _ ↦ measurableSet_singleton j)]
      exact measureReal_le_one
    linarith
  have hIe0 : 0 < ∫ x, Real.exp (f x) ∂P := integral_exp_pos hexpi
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hDV
  rw [hIf]
  have := Real.log_le_log hIe0 hIe
  linarith

/-- **Lower semicontinuity of the weighted relative entropy.** On pseudo-metrizable spaces `𝓧 i`
with their Borel σ-algebras, for a finite set `s` of indices and weights `w i : ℝ≥0`, the weighted
relative entropy `∑ i ∈ s, w i * KL(μ i ‖ ν i)` of two families of probability measures is jointly
lower semicontinuous in `(μ, ν)`, for the product of the topologies of convergence in
distribution. -/
theorem lowerSemicontinuous_sum_mul_klDiv {ι : Type*} {𝓧 : ι → Type*}
    [∀ i, MeasurableSpace (𝓧 i)] [∀ i, TopologicalSpace (𝓧 i)]
    [∀ i, TopologicalSpace.PseudoMetrizableSpace (𝓧 i)] [∀ i, BorelSpace (𝓧 i)]
    (s : Finset ι) (w : ι → ℝ≥0) :
    LowerSemicontinuous
      fun p : (∀ i, ProbabilityMeasure (𝓧 i)) × (∀ i, ProbabilityMeasure (𝓧 i)) ↦
        ∑ i ∈ s, (w i : ℝ≥0∞) * klDiv (p.1 i : Measure (𝓧 i)) (p.2 i : Measure (𝓧 i)) :=
  lowerSemicontinuous_sum fun i _ ↦ LowerSemicontinuous.ennreal_const_mul
    (TauCeti.lowerSemicontinuous_klDiv_probabilityMeasure.comp
      (by fun_prop : Continuous
        fun p : (∀ i, ProbabilityMeasure (𝓧 i)) × (∀ i, ProbabilityMeasure (𝓧 i)) ↦
          (p.1 i, p.2 i))) ENNReal.coe_ne_top

end InformationTheory

namespace ProbabilityTheory

open Filter Topology

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ ν : Measure Ω} {μs νs : ι → Measure Ω}
  {l : Filter ι}

/-- **`klIntegral` is jointly lower semicontinuous for setwise convergence.** On any measurable
space, if the measures `μs i` and `νs i` converge along a filter to finite measures `μ` and `ν` on
every measurable set, then `klIntegral μ ν ≤ liminf klIntegral (μs i) (νs i)`. -/
theorem klIntegral_le_liminf_of_tendsto_measure [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ s, MeasurableSet s → Tendsto (fun i ↦ μs i s) l (𝓝 (μ s)))
    (hν : ∀ s, MeasurableSet s → Tendsto (fun i ↦ νs i s) l (𝓝 (ν s))) :
    klIntegral μ ν ≤ liminf (fun i ↦ klIntegral (μs i) (νs i)) l := by
  rcases l.eq_or_neBot with rfl | hl
  · simp
  -- `klIntegral μ ν` is the supremum over the bounded measurable `f` of
  -- `∫ f dμ - ∫ exp f dν + μ univ`, and each of these terms converges
  rw [klIntegral_eq_iSup_integral_sub_integral_exp_add]
  refine iSup₂_le fun f hf ↦ iSup_le fun ⟨C, hC⟩ ↦ ?_
  have hexp (x : Ω) : ‖Real.exp (f x)‖ ≤ Real.exp C := by
    rw [Real.norm_eq_abs, Real.abs_exp]
    exact Real.exp_le_exp.2 ((le_abs_self _).trans (hC x))
  have hlim : Tendsto (fun i ↦ ∫ x, f x ∂μs i - ∫ x, Real.exp (f x) ∂νs i + (μs i).real Set.univ) l
      (𝓝 (∫ x, f x ∂μ - ∫ x, Real.exp (f x) ∂ν + μ.real Set.univ)) :=
    ((tendsto_integral_of_tendsto_measure hμ hf (.of_forall fun _ ↦ .of_forall hC)).sub
      (tendsto_integral_of_tendsto_measure hν hf.exp (.of_forall fun _ ↦ .of_forall hexp))).add
      (tendsto_measureReal_of_tendsto_measure (measure_ne_top μ _) (hμ _ .univ))
  rw [← (EReal.tendsto_coe.2 hlim).liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [eventually_isFiniteMeasure_of_tendsto_measure_univ (hμ _ .univ),
    eventually_isFiniteMeasure_of_tendsto_measure_univ (hν _ .univ)] with i _ _
  exact integral_sub_integral_exp_add_le_klIntegral (LMLExplore.integrable_of_abs_le hf hC _)
    (LMLExplore.integrable_exp_of_abs_le hf hC _)

/-- **`klIntegral` is jointly lower semicontinuous for the total variation distance.** On any
measurable space, if `μs i` tends to `μ` and `νs i` tends to `ν` in total variation along a filter,
then `klIntegral μ ν ≤ liminf klIntegral (μs i) (νs i)`. For `μs i = μ` a finite measure, this is
the lower semicontinuity in the second argument. -/
theorem klIntegral_le_liminf_of_tendsto_etvDist
    (hμ : Tendsto (fun i ↦ etvDist (μs i) μ) l (𝓝 0))
    (hν : Tendsto (fun i ↦ etvDist (νs i) ν) l (𝓝 0)) :
    klIntegral μ ν ≤ liminf (fun i ↦ klIntegral (μs i) (νs i)) l := by
  rcases l.eq_or_neBot with rfl | hl
  · simp
  -- the distance is finite for some `i`, so that `μ` and `ν` are finite measures
  obtain ⟨i, hμi, hνi⟩ := ((hμ.eventually (gt_mem_nhds ENNReal.zero_lt_top)).and
    (hν.eventually (gt_mem_nhds ENNReal.zero_lt_top))).exists
  have := (etvDist_lt_top_iff.1 hμi).2
  have := (etvDist_lt_top_iff.1 hνi).2
  exact klIntegral_le_liminf_of_tendsto_measure
    (fun _ hs ↦ tendsto_measure_of_tendsto_etvDist hμ hs)
    fun _ hs ↦ tendsto_measure_of_tendsto_etvDist hν hs

/-- The relative entropy from a probability measure `Q` to the mixture of a weakly continuous family
of laws on a pseudo-metrizable space is a lower semicontinuous function of the mixing law. -/
theorem lowerSemicontinuous_klIntegral_mixture {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace.PseudoMetrizableSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] {p : Y → ProbabilityMeasure X}
    {Q : Measure X} [IsProbabilityMeasure Q] (hp : Continuous p) :
    LowerSemicontinuous fun π ↦ klIntegral Q
      (ProbabilityMeasure.mixture p hp.measurable_probabilityMeasure_toMeasure π : Measure X) := by
  have h (P : ProbabilityMeasure X) : klIntegral Q P = InformationTheory.klDiv Q P :=
    klIntegral_eq_klDiv (by simp)
  simp_rw [h]
  exact continuous_coe_ennreal_ereal.comp_lowerSemicontinuous
    (TauCeti.lowerSemicontinuous_klDiv_probabilityMeasure.comp
      ((continuous_const (y := Q.toProbabilityMeasure)).prodMk
        (ProbabilityMeasure.continuous_mixture hp)))
    fun _ _ ↦ EReal.coe_ennreal_le_coe_ennreal_iff.2

end ProbabilityTheory
