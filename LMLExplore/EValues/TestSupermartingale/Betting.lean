/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.EProcess.Basic
public import LMLExplore.EValues.TestSupermartingale.SequentialNull
import LMLExplore.MeasureTheory.Measure.Bool
import LMLExplore.MeasureTheory.Measure.Convex
import LMLExplore.MeasureTheory.Measure.Singletons
import LMLExplore.MeasureTheory.Measure.Typeclasses.Probability
import LMLExplore.Probability.ProductMeasure
import LMLExplore.Probability.ProductMeasure.VisitAt

/-!
# The supermartingales of an i.i.d. null are betting supermartingales

Let `S₁` be a set of probability measures on `𝓧`, and consider a nonnegative process `M` adapted
to the strict past `Filtration.piLT` of the coordinates of `ℕ → 𝓧`, so that `M (n + 1) ω` is a
function of the first `n + 1` observations. Its *one-step condition* at a past `ω` of length `n`
is that, for every `ν ∈ S₁`,
`∫⁻ y, M (n + 1) (Function.update ω n y) ∂ν ≤ M n ω`: whatever the next observation `y` and its
law in `S₁`, the process does not grow in expectation. A process with this property at every past
is a *betting supermartingale*: its one-step ratios `M (n + 1) (Function.update ω n ·) / M n ω`
are e-variables for `S₁`, chosen from the past.

A supermartingale under a law `P` satisfies the one-step condition for the conditional law of the
next observation, at `P`-almost every past, on every measurable space. For independent observations
of laws `μ i`, the condition for `μ n` then holds at almost every past of length `n` under the law
of independent observations of laws `ν i ≪ μ i`. For the Dirac masses `ν i` at the `ω i`, this is
the condition at a past `ω` whose observations are atoms of the `μ i`. Conversely, an adapted
process with `M 0 ≤ 1` that satisfies the one-step condition at almost every past under a measure
`Q` is `Q`-almost surely equal to a test supermartingale. The laws in the condition need not be
related to `Q`.

The one-step condition is pointwise, at every past, and it makes `M` a supermartingale under every
law under which each observation, given the past, has a conditional law in `S₁`: the sequential
null of `S₁` (`ProbabilityTheory.isENNSupermartingale_sequentialNull_of_lintegral_update_le`).
This null is much larger than the i.i.d. null `iidNull S₁`, and a supermartingale under the i.i.d.
laws only sees the pasts that these laws charge. Still, for a convex `S₁` in which every point is
an atom of some member, the two nulls have the same supermartingales [EVR26, Note 31, Theorem 1 and
its corollary]: at a past `ω`, take `ρ ∈ S₁` charging the observations of `ω`. For `a < 1`, these
observations are atoms of `(1 - a) • ρ + a • ν ∈ S₁`, so that the one-step condition holds at `ω`
for this law, hence `a * ∫⁻ y, M (n + 1) (Function.update ω n y) ∂ν ≤ M n ω`. Compare the
fork-convexity principle of [RRLK22, Theorem 13]
(`ProbabilityTheory.isENNSupermartingale_closedForkConvexHull_iff`), which carries the
supermartingales of a null to its closed fork-convex hull: here the convexity and atom hypotheses
reach the larger sequential null. Under these hypotheses, an e-process of the i.i.d. null that is
not an e-process of the sequential null is never a test supermartingale.

For a convex `S₁` containing every Dirac mass, as the set of all laws on `𝓧`, the one-step
condition at the Dirac mass of the actual observation gives `M (n + 1) ω ≤ M n ω`: every
supermartingale of the i.i.d. null is nonincreasing along every sequence, and every test
supermartingale is at most `1` everywhere [RRLK22, Theorem 17], so that no test supermartingale
has any power. For the i.i.d. coins, the e-processes are not so limited: the process equal to
`1` at time `0`, to `𝟙{ω 0 = false}` at time `1`, and to `4 • 𝟙{ω 0 = false, ω 1 = true}` from
time `2` on (`ProbabilityTheory.coinEProcess`) is an e-process, which reaches `4` and so is not a
supermartingale [EVR26, Note 31, Theorem 5 (3)].

## Main definitions

* `ProbabilityTheory.coinEProcess`: the e-process
  `1, 𝟙{ω 0 = false}, 4 • 𝟙{ω 0 = false, ω 1 = true}` on binary sequences.

## Main statements

* `ProbabilityTheory.isENNSupermartingale_sequentialNull_of_lintegral_update_le`: a process with
  the one-step condition is a supermartingale for the sequential null.
* `ProbabilityTheory.IsENNSupermartingale.ae_lintegral_update_le_of_hasCondLaw`,
  `ProbabilityTheory.IsTestMartingale.ae_lintegral_update_eq_of_hasCondLaw`: the one-step condition
  at almost every past for the conditional law of the next observation, with equality for a test
  martingale.
* `ProbabilityTheory.IsENNSupermartingale.ae_lintegral_update_le_of_infinitePi`,
  `ProbabilityTheory.IsTestMartingale.ae_lintegral_update_eq_of_infinitePi`: the case of independent
  observations, with `ProbabilityTheory.IsTestSupermartingale.ae_ne_top_of_infinitePi`: a test
  supermartingale is finite at almost every past.
* `ProbabilityTheory.IsENNSupermartingale.lintegral_update_le_of_infinitePi`: a supermartingale
  under the law of independent observations of laws `μ i` satisfies the one-step condition for `μ n`
  at every past of length `n` charged by the `μ i`.
* `ProbabilityTheory.exists_isTestSupermartingale_ae_eq_of_ae_lintegral_update_le`,
  `ProbabilityTheory.exists_isTestSupermartingale_infinitePi_ae_eq_of_ae_lintegral_update_le`: an
  adapted process with `M 0 ≤ 1` and the one-step condition at almost every past is almost surely
  equal to a test supermartingale.
* `ProbabilityTheory.IsENNSupermartingale.lintegral_update_le_of_iidNull`: for a convex null in
  which every point is an atom of a member, a supermartingale for the i.i.d. null satisfies the
  one-step condition at every past.
* `ProbabilityTheory.isENNSupermartingale_iidNull_iff`,
  `ProbabilityTheory.isENNSupermartingale_iidNull_iff_sequentialNull`,
  `ProbabilityTheory.isTestSupermartingale_iidNull_iff_sequentialNull`: under these hypotheses,
  the supermartingales and the test supermartingales of the i.i.d. null are those of the
  sequential null, and are characterized by the one-step condition.
* `ProbabilityTheory.IsENNSupermartingale.isEVar_div_update_of_iidNull`: their one-step ratios
  are e-variables for the one-step null.
* `ProbabilityTheory.IsENNSupermartingale.antitone_of_iidNull`,
  `ProbabilityTheory.IsTestSupermartingale.le_one_of_iidNull`: for a convex null containing the
  Dirac masses, the supermartingales of the i.i.d. null are nonincreasing, and its test
  supermartingales are at most `1`.
* `ProbabilityTheory.IsTestSupermartingale.apply_zero_le_one`: the initial value of a test
  supermartingale of a null that contains a probability measure is at most `1` everywhere.
* `ProbabilityTheory.isEProcess_coinEProcess`,
  `ProbabilityTheory.not_isENNSupermartingale_coinEProcess`: an e-process for the i.i.d. coins
  that reaches `4`, and so is not a supermartingale.

## Implementation notes

The one-step condition at almost every past, and the test supermartingale that it gives, are adapted
from `EValuesResearch/ForLMLExplore/EValues/TestSupermartingale/OneStep.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the observations have the same law. This
test supermartingale is the process set to `0` from the first past at which the condition fails.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, the notes and the
  Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026, Note 31,
  *E-processes for i.i.d. nulls: what supermartingales cannot see, and an exact admissibility
  criterion*, Theorems 1 and 5 (`results/31-iid-eprocesses.md`).
* [RRLK22] A. Ramdas, J. Ruf, M. Larsson and W. M. Koolen, *Testing exchangeability: fork-convexity,
  supermartingales and e-processes*, Int. J. Approx. Reason. 141 (2022), arXiv:2102.00630.
-/

public section

open MeasureTheory Set Function
open scoped ENNReal

namespace ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {M : ℕ → (ℕ → 𝓧) → ℝ≥0∞}
  {P Q : Measure (ℕ → 𝓧)} {S₁ : Set (Measure 𝓧)}

/-- The initial value of a test supermartingale for `Filtration.piLT` and a null that contains a
probability measure is at most `1` everywhere, and not only on average under that measure. -/
lemma IsTestSupermartingale.apply_zero_le_one {S : Set (Measure (ℕ → 𝓧))}
    [IsProbabilityMeasure P] (hM : IsTestSupermartingale M Filtration.piLT S) (hP : P ∈ S)
    (ω : ℕ → 𝓧) : M 0 ω ≤ 1 := by
  have h := hM.lintegral_zero_le P hP
  simpa [fun ω' ↦ (hM.adapted 0).apply_eq_of_piLT_zero ω' ω] using h

/-! ### Sufficiency: the one-step condition -/

/-- **Betting supermartingales are supermartingales for the sequential null.** Let `M` be
adapted to `Filtration.piLT` and satisfy the one-step condition at every past `ω` of length `n`:
`∫⁻ y, M (n + 1) (update ω n y) ∂ν ≤ M n ω` for every `ν` in the one-step null `S₁ n ω`. Then
`M` is a supermartingale under every law under which each observation has, given the past, a
conditional law in the one-step null: the sequential null of `S₁`. -/
theorem isENNSupermartingale_sequentialNull_of_lintegral_update_le
    {S₁ : ℕ → (ℕ → 𝓧) → Set (Measure 𝓧)} (hM : Adapted Filtration.piLT M)
    (h : ∀ n ω, ∀ ν ∈ S₁ n ω, ∫⁻ y, M (n + 1) (update ω n y) ∂ν ≤ M n ω) :
    IsENNSupermartingale M Filtration.piLT
      (sequentialNull S₁ (fun k ω ↦ ω k) Filtration.piLT) := by
  refine ⟨hM, fun P hP n s hs ↦ ?_⟩
  obtain ⟨κ, hκ, hκS⟩ := exists_hasCondLaw_of_mem_sequentialNull hP n
  rw [hM.setLIntegral_succ_eq_of_hasCondLaw hκ hs]
  exact lintegral_mono_ae (ae_restrict_of_ae (hκS.mono fun ω hω ↦ h n ω _ hω))

/-! ### Necessity at almost every past -/

/-- **The one-step condition at almost every past.** Let `M` be a supermartingale for
`Filtration.piLT` under `P`, a measure that is σ-finite on the σ-algebra of the first `n`
observations, as every probability measure is. Let the s-finite kernel `κ` from the past be a
conditional law of the observation `n` given the past. Then
`∫⁻ y, M (n + 1) (update ω n y) ∂(κ ω) ≤ M n ω` for `Q`-almost every `ω`, for every measure `Q`
which is absolutely continuous with respect to `P` on the first `n` observations. -/
theorem IsENNSupermartingale.ae_lintegral_update_le_of_hasCondLaw {S : Set (Measure (ℕ → 𝓧))}
    (hM : IsENNSupermartingale M Filtration.piLT S) (hP : P ∈ S) {n : ℕ}
    [SigmaFinite (P.trim (Filtration.piLT.le n))] {κ : @Kernel (ℕ → 𝓧) 𝓧 (Filtration.piLT n) m𝓧}
    [IsSFiniteKernel κ] (hκ : HasCondLaw (fun ω ↦ ω n) κ (Filtration.piLT n) P)
    (hQ : Q.trim (Filtration.piLT.le n) ≪ P.trim (Filtration.piLT.le n)) :
    ∀ᵐ ω ∂Q, ∫⁻ y, M (n + 1) (update ω n y) ∂(κ ω) ≤ M n ω := by
  have hm := hM.adapted.measurable_lintegral_update_piLT κ
  refine ae_of_ae_trim (Filtration.piLT.le n)
    (hQ.ae_le (ae_le_of_forall_setLIntegral_le_of_sigmaFinite hm fun s hs _ ↦ ?_))
  rw [setLIntegral_trim _ hm hs, setLIntegral_trim _ (hM.adapted n) hs,
    ← hM.adapted.setLIntegral_succ_eq_of_hasCondLaw hκ hs]
  exact hM.setLIntegral_succ_le P hP n s hs

/-- **The one-step equality at almost every past.** Let `M` be a test martingale for
`Filtration.piLT` under `P`, a measure that is σ-finite on the σ-algebra of the first `n`
observations, as every probability measure is. Let the s-finite kernel `κ` from the past be a
conditional law of the observation `n` given the past. Then
`∫⁻ y, M (n + 1) (update ω n y) ∂(κ ω) = M n ω` for `Q`-almost every `ω`, for every measure `Q`
which is absolutely continuous with respect to `P` on the first `n` observations. -/
theorem IsTestMartingale.ae_lintegral_update_eq_of_hasCondLaw {S : Set (Measure (ℕ → 𝓧))}
    (hM : IsTestMartingale M Filtration.piLT S) (hP : P ∈ S) {n : ℕ}
    [SigmaFinite (P.trim (Filtration.piLT.le n))] {κ : @Kernel (ℕ → 𝓧) 𝓧 (Filtration.piLT n) m𝓧}
    [IsSFiniteKernel κ] (hκ : HasCondLaw (fun ω ↦ ω n) κ (Filtration.piLT n) P)
    (hQ : Q.trim (Filtration.piLT.le n) ≪ P.trim (Filtration.piLT.le n)) :
    ∀ᵐ ω ∂Q, ∫⁻ y, M (n + 1) (update ω n y) ∂(κ ω) = M n ω := by
  have hm := hM.adapted.measurable_lintegral_update_piLT κ
  refine ae_of_ae_trim (Filtration.piLT.le n)
    (hQ.ae_le (ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hm (hM.adapted n) fun s hs _ ↦ ?_))
  rw [setLIntegral_trim _ hm hs, setLIntegral_trim _ (hM.adapted n) hs,
    ← hM.adapted.setLIntegral_succ_eq_of_hasCondLaw hκ hs]
  exact hM.setLIntegral_succ_eq P hP n s hs

section Product

variable {μ ν : ℕ → Measure 𝓧} [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
  {n : ℕ}

/-- **The one-step condition at almost every past, for independent observations.** Let `M` be a
supermartingale for `Filtration.piLT` under the law of independent observations of laws `μ i`. Then
`∫⁻ y, M (n + 1) (update ω n y) ∂(μ n) ≤ M n ω` for almost every `ω` under the law of independent
observations of laws `ν i`, as soon as `ν i ≪ μ i` for every `i < n`. -/
theorem IsENNSupermartingale.ae_lintegral_update_le_of_infinitePi
    (hM : IsENNSupermartingale M Filtration.piLT {Measure.infinitePi μ})
    (hν : ∀ i < n, ν i ≪ μ i) :
    ∀ᵐ ω ∂(Measure.infinitePi ν), ∫⁻ y, M (n + 1) (update ω n y) ∂(μ n) ≤ M n ω :=
  hM.ae_lintegral_update_le_of_hasCondLaw (mem_singleton _)
    (κ := @Kernel.const _ _ (Filtration.piLT n) _ (μ n))
    ((hasCondLaws_infinitePi μ).hasCondLaw n)
    (Measure.absolutelyContinuous_trim_piLT_infinitePi hν)

/-- **The one-step equality at almost every past, for independent observations.** Let `M` be a test
martingale for `Filtration.piLT` under the law of independent observations of laws `μ i`. Then
`∫⁻ y, M (n + 1) (update ω n y) ∂(μ n) = M n ω` for almost every `ω` under the law of independent
observations of laws `ν i`, as soon as `ν i ≪ μ i` for every `i < n`. -/
theorem IsTestMartingale.ae_lintegral_update_eq_of_infinitePi
    (hM : IsTestMartingale M Filtration.piLT {Measure.infinitePi μ})
    (hν : ∀ i < n, ν i ≪ μ i) :
    ∀ᵐ ω ∂(Measure.infinitePi ν), ∫⁻ y, M (n + 1) (update ω n y) ∂(μ n) = M n ω :=
  hM.ae_lintegral_update_eq_of_hasCondLaw (mem_singleton _)
    (κ := @Kernel.const _ _ (Filtration.piLT n) _ (μ n))
    ((hasCondLaws_infinitePi μ).hasCondLaw n)
    (Measure.absolutelyContinuous_trim_piLT_infinitePi hν)

/-- **Finiteness at almost every past, for independent observations.** Let `M` be a test
supermartingale for `Filtration.piLT` under the law of independent observations of laws `μ i`. Then
`M n` is finite almost surely under the law of independent observations of laws `ν i`, as soon as
`ν i ≪ μ i` for every `i < n`. -/
theorem IsTestSupermartingale.ae_ne_top_of_infinitePi
    (hM : IsTestSupermartingale M Filtration.piLT {Measure.infinitePi μ})
    (hν : ∀ i < n, ν i ≪ μ i) : ∀ᵐ ω ∂(Measure.infinitePi ν), M n ω ≠ ∞ := by
  have hs : MeasurableSet[Filtration.piLT n] {ω | M n ω = ∞} :=
    hM.adapted n (measurableSet_singleton ∞)
  have h0 : (Measure.infinitePi μ) {ω | M n ω = ∞} = 0 :=
    measure_eq_zero_iff_ae_notMem.2
      ((hM.ae_lt_top (mem_singleton _)).mono fun ω hω ↦ (hω n).ne)
  have h1 : (Measure.infinitePi ν) {ω | M n ω = ∞} = 0 :=
    measure_eq_zero_of_trim_eq_zero (Filtration.piLT.le n)
      (Measure.absolutelyContinuous_trim_piLT_infinitePi hν
        ((trim_measurableSet_eq _ hs).trans h0))
  exact measure_eq_zero_iff_ae_notMem.1 h1

/-- **The one-step condition at a charged past.** A supermartingale for `Filtration.piLT` under the
law of independent observations of laws `μ i` satisfies the one-step condition for `μ n` at every
past `ω` of length `n` whose observations `ω i` are atoms of the `μ i`:
`∫⁻ y, M (n + 1) (update ω n y) ∂(μ n) ≤ M n ω`. -/
theorem IsENNSupermartingale.lintegral_update_le_of_infinitePi
    (hM : IsENNSupermartingale M Filtration.piLT {Measure.infinitePi μ}) {ω : ℕ → 𝓧}
    (hω : ∀ i < n, μ i {ω i} ≠ 0) :
    ∫⁻ y, M (n + 1) (update ω n y) ∂(μ n) ≤ M n ω := by
  -- the condition holds at almost every past under the Dirac mass at `ω`
  have h := hM.ae_lintegral_update_le_of_infinitePi (ν := fun i ↦ Measure.dirac (ω i))
    fun i hi ↦ Measure.dirac_absolutelyContinuous_iff.2 (hω i hi)
  rw [Measure.infinitePi_dirac, ae_dirac_iff] at h
  · exact h
  · exact measurableSet_le (((hM.adapted.measurable_lintegral_update_piLT
      (@Kernel.const _ _ (Filtration.piLT n) _ (μ n))).mono (Filtration.piLT.le n) le_rfl))
      (hM.measurable n)

end Product

/-! ### A test supermartingale from the one-step condition at almost every past -/

open Classical in
/-- **A test supermartingale from the one-step condition at almost every past.** Let `κ n` be
s-finite kernels from the past of length `n`, and let `M` be an adapted process with `M 0 ≤ 1`, such
that `∫⁻ y, M (n + 1) (update ω n y) ∂(κ n ω) ≤ M n ω` for every `n`, for `Q`-almost every `ω`. Then
there is a test supermartingale for the laws under which the observations have the conditional laws
`κ n` that is `Q`-almost surely equal to `M` at all times. Here `Q` is any measure on the
sequences. -/
theorem exists_isTestSupermartingale_ae_eq_of_ae_lintegral_update_le
    {κ : ∀ n, @Kernel (ℕ → 𝓧) 𝓧 (Filtration.piLT n) m𝓧} [∀ n, IsSFiniteKernel (κ n)]
    (hM : Adapted Filtration.piLT M) (h0 : ∀ ω, M 0 ω ≤ 1)
    (h : ∀ n, ∀ᵐ ω ∂Q, ∫⁻ y, M (n + 1) (update ω n y) ∂(κ n ω) ≤ M n ω) :
    ∃ M' : ℕ → (ℕ → 𝓧) → ℝ≥0∞, IsTestSupermartingale M' Filtration.piLT
      (sequentialNull (fun n ω ↦ {κ n ω}) (fun n ω ↦ ω n) Filtration.piLT) ∧
      ∀ᵐ ω ∂Q, ∀ n, M' n ω = M n ω := by
  -- `M'` is `M` set to `0` from the first past at which the one-step condition fails, where `G k`
  -- is the condition at the pasts of length `k`
  let G : ℕ → (ℕ → 𝓧) → Prop := fun k ω ↦ ∫⁻ y, M (k + 1) (update ω k y) ∂(κ k ω) ≤ M k ω
  have hG (k : ℕ) : MeasurableSet[Filtration.piLT k] {ω | G k ω} :=
    measurableSet_le (mδ := Filtration.piLT k) (hM.measurable_lintegral_update_piLT (κ k)) (hM k)
  have hGdep {k n : ℕ} (hk : k ≤ n) (ω : ℕ → 𝓧) (y : 𝓧) : G k (update ω n y) ↔ G k ω :=
    (hG k).dependsOn_of_piLT fun i hi ↦ update_of_ne (hi.trans_le hk).ne _ _
  let M' : ℕ → (ℕ → 𝓧) → ℝ≥0∞ := fun n ω ↦ if ∀ k < n, G k ω then M n ω else 0
  have hM' : Adapted Filtration.piLT M' := fun n ↦ by
    refine Measurable.ite (m := Filtration.piLT n) ?_ (hM n) measurable_const
    simp only [ofPred_forall]
    exact .iInter fun k ↦ .iInter fun hk ↦ Filtration.piLT.mono hk.le _ (hG k)
  have hM'M (n : ℕ) (ω : ℕ → 𝓧) : M' n ω ≤ M n ω := by
    simp only [M']
    split_ifs <;> simp
  refine ⟨M', ⟨isENNSupermartingale_sequentialNull_of_lintegral_update_le hM' ?_, fun P hP ↦ ?_⟩,
    (ae_all_iff.2 h).mono fun ω hω n ↦ ite_eq_left fun k _ ↦ hω k⟩
  · rintro n ω _ rfl
    by_cases hω : ∀ k < n + 1, G k ω
    · calc ∫⁻ y, M' (n + 1) (update ω n y) ∂(κ n ω)
          ≤ ∫⁻ y, M (n + 1) (update ω n y) ∂(κ n ω) := lintegral_mono fun y ↦ hM'M _ _
        _ ≤ M n ω := hω n (by omega)
        _ = M' n ω := (ite_eq_left fun k hk ↦ hω k (by omega)).symm
    · have h1 (y : 𝓧) : M' (n + 1) (update ω n y) = 0 :=
        ite_eq_right fun h' ↦ hω fun k hk ↦ (hGdep (by omega) ω y).1 (h' k hk)
      simp [h1]
  · have := isProbabilityMeasure_of_mem_sequentialNull hP
    calc ∫⁻ ω, M' 0 ω ∂P ≤ ∫⁻ _, 1 ∂P := lintegral_mono fun ω ↦ (hM'M 0 ω).trans (h0 ω)
      _ = 1 := by simp

/-- **A test supermartingale for independent observations from the one-step condition at almost
every past.** Let `M` be an adapted process with `M 0 ≤ 1`, such that
`∫⁻ y, M (n + 1) (update ω n y) ∂(ν n) ≤ M n ω` for every `n`, for `Q`-almost every `ω`. Then `M` is
`Q`-almost surely equal, at all times, to a test supermartingale for the law of independent
observations of laws `ν n`. The laws `ν n` need not be related to `Q`. -/
theorem exists_isTestSupermartingale_infinitePi_ae_eq_of_ae_lintegral_update_le
    {ν : ℕ → Measure 𝓧} [∀ n, IsProbabilityMeasure (ν n)] (hM : Adapted Filtration.piLT M)
    (h0 : ∀ ω, M 0 ω ≤ 1) (h : ∀ n, ∀ᵐ ω ∂Q, ∫⁻ y, M (n + 1) (update ω n y) ∂(ν n) ≤ M n ω) :
    ∃ M' : ℕ → (ℕ → 𝓧) → ℝ≥0∞,
      IsTestSupermartingale M' Filtration.piLT {Measure.infinitePi ν} ∧
        ∀ᵐ ω ∂Q, ∀ n, M' n ω = M n ω := by
  let κ (n : ℕ) : @Kernel (ℕ → 𝓧) 𝓧 (Filtration.piLT n) m𝓧 :=
    @Kernel.const _ _ (Filtration.piLT n) _ (ν n)
  have (n : ℕ) : IsSFiniteKernel (κ n) :=
    @Kernel.const.instIsSFiniteKernel _ _ (Filtration.piLT n) _ _ _
  obtain ⟨M', hM', h'⟩ :=
    exists_isTestSupermartingale_ae_eq_of_ae_lintegral_update_le (κ := κ) hM h0 h
  exact ⟨M', hM'.anti_set (singleton_subset_iff.2
    (infinitePi_mem_sequentialNull fun n ↦ .of_forall fun _ ↦ rfl)), h'⟩

/-! ### The supermartingales of an i.i.d. null -/

/-- **The supermartingales of an i.i.d. null are betting supermartingales**
[EVR26, Note 31, Theorem 1 and its corollary]. Let `S₁` be a convex set of probability measures
in which every point of `𝓧` is an atom of some member. A supermartingale for `Filtration.piLT`
under the i.i.d. law of every member of `S₁` satisfies the one-step condition at every past `ω` of
length `n` and for every `ν ∈ S₁`: `∫⁻ y, M (n + 1) (update ω n y) ∂ν ≤ M n ω`. -/
theorem IsENNSupermartingale.lintegral_update_le_of_iidNull (hconv : Convex ℝ≥0∞ S₁)
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) (hatom : ∀ x, ∃ P ∈ S₁, P {x} ≠ 0)
    (hM : IsENNSupermartingale M Filtration.piLT (iidNull S₁)) (n : ℕ) (ω : ℕ → 𝓧)
    {ν : Measure 𝓧} (hν : ν ∈ S₁) :
    ∫⁻ y, M (n + 1) (update ω n y) ∂ν ≤ M n ω := by
  classical
  obtain ⟨ρ, hρ, hρω⟩ := hconv.exists_mem_forall_measure_ne_zero ⟨ν, hν⟩
    (s := Finset.range n) (A := fun i ↦ {ω i}) fun i _ ↦ hatom (ω i)
  refine ENNReal.le_of_forall_lt_one_mul_le fun a ha ↦ ?_
  -- the mixture `μ = (1 - a) • ρ + a • ν` charges the past and puts the weight `a` on `ν`
  have ha' : 1 - a ≠ 0 := (tsub_pos_of_lt ha).ne'
  have hμ : (1 - a) • ρ + a • ν ∈ S₁ := hconv hρ hν zero_le zero_le (tsub_add_cancel_of_le ha.le)
  have := hS₁ _ hμ
  have hμω : ∀ i < n, ((1 - a) • ρ + a • ν) {ω i} ≠ 0 := fun i hi ↦ by
    simp only [add_apply, smul_apply, smul_eq_mul, ne_eq, add_eq_zero,
      mul_eq_zero, not_and, not_or]
    exact fun h ↦ absurd h (by
      simpa [ha'] using hρω i (Finset.mem_range.2 hi))
  have h := lintegral_update_le_of_infinitePi
    (hM.anti_set (singleton_subset_iff.2 (infinitePi_mem_iidNull hμ))) hμω
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure] at h
  exact le_add_self.trans h

/-- **The supermartingales of an i.i.d. null are the betting supermartingales**
[EVR26, Note 31, Theorem 1 and its corollary]. For a convex set `S₁` of probability measures in
which every point of `𝓧` is an atom of some member, an adapted process is a supermartingale for
`Filtration.piLT` under the i.i.d. law of every member of `S₁` exactly when it satisfies the
one-step condition `∫⁻ y, M (n + 1) (update ω n y) ∂ν ≤ M n ω` at every past `ω` and for every
`ν ∈ S₁`. -/
theorem isENNSupermartingale_iidNull_iff (hconv : Convex ℝ≥0∞ S₁)
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) (hatom : ∀ x, ∃ P ∈ S₁, P {x} ≠ 0)
    (hM : Adapted Filtration.piLT M) :
    IsENNSupermartingale M Filtration.piLT (iidNull S₁) ↔
      ∀ n ω, ∀ ν ∈ S₁, ∫⁻ y, M (n + 1) (update ω n y) ∂ν ≤ M n ω :=
  ⟨fun h n ω _ hν ↦ h.lintegral_update_le_of_iidNull hconv hS₁ hatom n ω hν, fun h ↦
    (isENNSupermartingale_sequentialNull_of_lintegral_update_le (S₁ := fun _ _ ↦ S₁) hM
      h).anti_set (iidNull_subset_sequentialNull hS₁)⟩

/-- **An i.i.d. null and its sequential null have the same supermartingales**
[EVR26, Note 31, Theorem 1 and its corollary]. For a convex set `S₁` of
probability measures in which every point of `𝓧` is an atom of some member, a process is a
supermartingale for `Filtration.piLT` under the i.i.d. laws of the members of `S₁` exactly when
it is one under every law whose observations have, given the past, conditional laws in `S₁`. -/
theorem isENNSupermartingale_iidNull_iff_sequentialNull (hconv : Convex ℝ≥0∞ S₁)
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) (hatom : ∀ x, ∃ P ∈ S₁, P {x} ≠ 0) :
    IsENNSupermartingale M Filtration.piLT (iidNull S₁) ↔
      IsENNSupermartingale M Filtration.piLT
        (sequentialNull (fun _ _ ↦ S₁) (fun k ω ↦ ω k) Filtration.piLT) :=
  ⟨fun h ↦ isENNSupermartingale_sequentialNull_of_lintegral_update_le h.adapted fun n ω _ hν ↦
    h.lintegral_update_le_of_iidNull hconv hS₁ hatom n ω hν,
    fun h ↦ h.anti_set (iidNull_subset_sequentialNull hS₁)⟩

/-- **An i.i.d. null and its sequential null have the same test supermartingales**
[EVR26, Note 31, Theorem 1 and its corollary]. For a convex set `S₁` of
probability measures in which every point of `𝓧` is an atom of some member, the test
supermartingales for `Filtration.piLT` of the i.i.d. null of `S₁` are those of its sequential
null. -/
theorem isTestSupermartingale_iidNull_iff_sequentialNull (hconv : Convex ℝ≥0∞ S₁)
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) (hatom : ∀ x, ∃ P ∈ S₁, P {x} ≠ 0) :
    IsTestSupermartingale M Filtration.piLT (iidNull S₁) ↔
      IsTestSupermartingale M Filtration.piLT
        (sequentialNull (fun _ _ ↦ S₁) (fun k ω ↦ ω k) Filtration.piLT) := by
  refine ⟨fun h ↦ ⟨(isENNSupermartingale_iidNull_iff_sequentialNull hconv hS₁ hatom).1
    h.toIsENNSupermartingale, fun P hP ↦ ?_⟩,
    fun h ↦ h.anti_set (iidNull_subset_sequentialNull hS₁)⟩
  -- the initial value is a constant, which is at most `1` under an i.i.d. law
  have := isProbabilityMeasure_of_mem_sequentialNull hP
  obtain ⟨κ, -, hκS⟩ := exists_hasCondLaw_of_mem_sequentialNull hP 0
  obtain ⟨ω₀, hω₀⟩ := hκS.exists
  have hS₁' := hS₁ _ hω₀
  exact (lintegral_mono (h.apply_zero_le_one (infinitePi_mem_iidNull hω₀))).trans (by simp)

/-- **The one-step ratios of a supermartingale of an i.i.d. null are e-variables**
[EVR26, Note 31, corollary of Theorem 1]. For a convex set `S₁` of probability measures in which
every point of `𝓧` is an atom of some member, and a supermartingale `M` for `Filtration.piLT`
under the i.i.d. laws of the members of `S₁`, the ratio
`y ↦ M (n + 1) (update ω n y) / M n ω`, with `0 / 0 = 0` and `x / ∞ = 0`, is an e-variable for
`S₁` at every past `ω` of length `n`: `M` bets on each observation an e-variable for `S₁` chosen
from the past. -/
theorem IsENNSupermartingale.isEVar_div_update_of_iidNull (hconv : Convex ℝ≥0∞ S₁)
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) (hatom : ∀ x, ∃ P ∈ S₁, P {x} ≠ 0)
    (hM : IsENNSupermartingale M Filtration.piLT (iidNull S₁)) (n : ℕ) (ω : ℕ → 𝓧) :
    IsEVar (fun y ↦ M (n + 1) (update ω n y) / M n ω) S₁ := by
  have hmeas : Measurable fun y ↦ M (n + 1) (update ω n y) :=
    (hM.measurable (n + 1)).comp (measurable_update ω)
  refine ⟨hmeas.div_const _, fun ν hν ↦ ?_⟩
  simp only [div_eq_mul_inv]
  rw [lintegral_mul_const _ hmeas]
  calc (∫⁻ y, M (n + 1) (update ω n y) ∂ν) * (M n ω)⁻¹ ≤ M n ω * (M n ω)⁻¹ := by
        gcongr
        exact hM.lintegral_update_le_of_iidNull hconv hS₁ hatom n ω hν
    _ ≤ 1 := ENNReal.mul_inv_le_one _

/-! ### Nulls containing the Dirac masses -/

/-- **The supermartingales of an i.i.d. null containing the Dirac masses are nonincreasing**
[RRLK22, Theorem 17; EVR26, Note 31, Theorem 5 (1)]. For a convex set `S₁` of probability
measures that contains the Dirac mass of every point of `𝓧`, for instance the set of all
probability measures on `𝓧`, every supermartingale for `Filtration.piLT` under the i.i.d. laws of
the members of `S₁` is nonincreasing along every sequence. -/
theorem IsENNSupermartingale.antitone_of_iidNull (hconv : Convex ℝ≥0∞ S₁)
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) (hdirac : ∀ x, Measure.dirac x ∈ S₁)
    (hM : IsENNSupermartingale M Filtration.piLT (iidNull S₁)) : Antitone M := by
  refine antitone_nat_of_succ_le fun n ω ↦ ?_
  have h := hM.lintegral_update_le_of_iidNull hconv hS₁
    (fun x ↦ ⟨_, hdirac x, by simp⟩) n ω (hdirac (ω n))
  rwa [lintegral_dirac' (f := fun y ↦ M (n + 1) (update ω n y)) _
    ((hM.measurable (n + 1)).comp (measurable_update ω)), update_eq_self] at h

/-- **The test supermartingales of an i.i.d. null containing the Dirac masses are powerless**
[RRLK22, Theorem 17; EVR26, Note 31, Theorem 5 (1)]. For a convex set `S₁` of probability
measures that contains the Dirac mass of every point of `𝓧`, for instance the set of all
probability measures on `𝓧`, every test supermartingale for `Filtration.piLT` and the i.i.d. null
of `S₁` is at most `1` everywhere: the sequential test that rejects when it reaches a level above
`1` never rejects. -/
theorem IsTestSupermartingale.le_one_of_iidNull (hconv : Convex ℝ≥0∞ S₁)
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) (hdirac : ∀ x, Measure.dirac x ∈ S₁)
    (hM : IsTestSupermartingale M Filtration.piLT (iidNull S₁)) (n : ℕ) (ω : ℕ → 𝓧) :
    M n ω ≤ 1 :=
  (hM.antitone_of_iidNull hconv hS₁ hdirac (Nat.zero_le n) ω).trans
    (hM.apply_zero_le_one (infinitePi_mem_iidNull (hdirac (ω 0))) ω)

/-! ### An e-process for the i.i.d. coins -/

/-- **The e-process of the i.i.d. coins** [EVR26, Note 31, Theorem 5 (3)]: on binary sequences,
the process equal to `1` at time `0`, to `𝟙{ω 0 = false}` at time `1` and to
`4 • 𝟙{ω 0 = false, ω 1 = true}` from time `2` on. -/
noncomputable def coinEProcess (n : ℕ) (ω : ℕ → Bool) : ℝ≥0∞ :=
  if n = 0 then 1 else if n = 1 then (if ω 0 = false then 1 else 0)
  else if ω 0 = false ∧ ω 1 = true then 4 else 0

@[simp]
lemma coinEProcess_zero (ω : ℕ → Bool) : coinEProcess 0 ω = 1 := by
  simp [coinEProcess]

@[simp]
lemma coinEProcess_one (ω : ℕ → Bool) : coinEProcess 1 ω = if ω 0 = false then 1 else 0 := by
  simp [coinEProcess]

@[simp]
lemma coinEProcess_add_two (n : ℕ) (ω : ℕ → Bool) :
    coinEProcess (n + 2) ω = if ω 0 = false ∧ ω 1 = true then 4 else 0 := by
  simp [coinEProcess]

/-- A bounded stopping time of `Filtration.piLT` either stops `coinEProcess` at a value at most `1`
on every binary sequence, or at a value at most its value `4 • 𝟙{ω 0 = false, ω 1 = true}` at
time `2` on every binary sequence. -/
private lemma stoppedValue_coinEProcess_le {τ : (ℕ → Bool) → WithTop ℕ}
    (hτ : IsStoppingTime Filtration.piLT τ) {N : ℕ} (hτN : ∀ ω, τ ω ≤ N) :
    (∀ ω, stoppedValue coinEProcess τ ω ≤ 1) ∨
      ∀ ω, stoppedValue coinEProcess τ ω ≤ coinEProcess 2 ω := by
  -- every bounded stopping time is finite, at a time `k` with `coinEProcess k ω` its stopped value
  have hk : ∀ ω, ∃ k : ℕ, τ ω = k ∧ stoppedValue coinEProcess τ ω = coinEProcess k ω := fun ω ↦ by
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.1
      (ne_top_of_le_ne_top (WithTop.natCast_ne_top N) (hτN ω))
    exact ⟨k, hk.symm, stoppedValue_of_eq_natCast hk.symm⟩
  by_cases hτ0 : ∃ ω, τ ω = ((0 : ℕ) : WithTop ℕ)
  · -- a time that stops at `0` somewhere stops at `0` everywhere
    obtain ⟨ω₀, hω₀⟩ := hτ0
    refine .inl fun ω ↦ ?_
    rw [stoppedValue_of_eq_natCast (hτ.eq_of_forall_lt hω₀ fun i hi ↦ absurd hi (by omega)),
      coinEProcess_zero]
  have hτ0' : ∀ ω (k : ℕ), τ ω = k → k ≠ 0 := fun ω k h hk0 ↦ hτ0 ⟨ω, by rw [h, hk0]⟩
  by_cases hτ1 : ∃ ω, ω 0 = false ∧ τ ω = ((1 : ℕ) : WithTop ℕ)
  · -- the time stops at `1` on every sequence starting with `false`
    obtain ⟨ω₀, hω₀f, hω₀⟩ := hτ1
    refine .inl fun ω ↦ ?_
    obtain ⟨k, hτk, hk⟩ := hk ω
    rw [hk]
    have := hτ0' ω k hτk
    rcases (by omega : k = 1 ∨ 2 ≤ k) with rfl | h2
    · rw [coinEProcess_one]
      split_ifs <;> simp
    · have hω0 : ω 0 = true := by
        by_contra hω0
        have h1 := hτ.eq_of_forall_lt hω₀ fun i hi ↦ by
          obtain rfl : i = 0 := by omega
          simpa [hω₀f] using hω0
        rw [hτk] at h1
        have : k = 1 := by exact_mod_cast h1
        omega
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h2
      simp [hω0]
  · push Not at hτ1
    refine .inr fun ω ↦ ?_
    obtain ⟨k, hτk, hk⟩ := hk ω
    rw [hk]
    have := hτ0' ω k hτk
    rcases (by omega : k = 1 ∨ 2 ≤ k) with rfl | h2
    · cases hω0 : ω 0
      · exact absurd hτk (hτ1 ω hω0)
      · simp [hω0]
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h2
      simp

/-- Under the i.i.d. law of a coin `μ`, the value `4 • 𝟙{ω 0 = false, ω 1 = true}` of
`coinEProcess` at time `2` has expectation `4 * (μ {false} * μ {true})`. -/
private lemma lintegral_coinEProcess_two (μ : Measure Bool) [IsProbabilityMeasure μ] :
    ∫⁻ ω, coinEProcess 2 ω ∂Measure.infinitePi (fun _ : ℕ ↦ μ) = 4 * (μ {false} * μ {true}) := by
  have hA : {ω : ℕ → Bool | ω 0 = false ∧ ω 1 = true} = visitAt {false} {true} 0 2 := by
    ext ω
    simp [Nat.le_one_iff_eq_zero_or_eq_one]
  have hF : coinEProcess 2 = {ω : ℕ → Bool | ω 0 = false ∧ ω 1 = true}.indicator fun _ ↦ 4 := by
    ext ω
    simp only [coinEProcess_add_two 0 ω, indicator, mem_ofPred_eq]
  have hf := measurableSet_singleton false
  have ht := measurableSet_singleton true
  rw [hF, hA, lintegral_indicator_const
      (Filtration.piLT.le 2 _ (measurableSet_visitAt hf ht zero_lt_two)),
    infinitePi_visitAt μ hf ht zero_lt_two]
  simp

/-- **An e-process for the i.i.d. coins that no test supermartingale matches**
[EVR26, Note 31, Theorem 5 (3)]. The process `coinEProcess`, equal on binary sequences to `1` at
time `0`, to `𝟙{ω 0 = false}` at time `1` and to `4 • 𝟙{ω 0 = false, ω 1 = true}` from time `2`
on, is an e-process for `Filtration.piLT` and the i.i.d. laws of all the coins. It reaches `4`,
while every test supermartingale of this null is at most `1`
(`ProbabilityTheory.IsTestSupermartingale.le_one_of_iidNull`). -/
theorem isEProcess_coinEProcess :
    IsEProcess coinEProcess Filtration.piLT
      (iidNull {P : Measure Bool | IsProbabilityMeasure P}) := by
  have h0 : MeasurableSet[Filtration.piLT 1] {ω : ℕ → Bool | ω 0 = false} :=
    Filtration.measurable_piLT_apply (X := fun _ : ℕ ↦ Bool) zero_lt_one
      (measurableSet_singleton false)
  have hA : ∀ n, MeasurableSet[Filtration.piLT (n + 2)]
      {ω : ℕ → Bool | ω 0 = false ∧ ω 1 = true} := fun n ↦
    (Filtration.measurable_piLT_apply (X := fun _ : ℕ ↦ Bool) (by omega)
      (measurableSet_singleton false)).inter
      (Filtration.measurable_piLT_apply (X := fun _ : ℕ ↦ Bool) (by omega)
        (measurableSet_singleton true))
  refine IsEProcess.of_lintegral_le_one (fun n ↦ ?_) fun τ hτ N hτN P hP ↦ ?_
  · unfold coinEProcess
    rcases n with _ | _ | n
    · simp
    · simpa using Measurable.ite h0 measurable_const measurable_const
    · simpa using Measurable.ite (hA n) measurable_const measurable_const
  obtain ⟨μ, hμ, rfl⟩ := mem_iidNull.1 hP
  have : IsProbabilityMeasure μ := hμ
  rcases stoppedValue_coinEProcess_le hτ hτN with h | h
  · exact (lintegral_mono h).trans (by simp)
  · exact (lintegral_mono h).trans ((lintegral_coinEProcess_two μ).trans_le
      (Measure.four_mul_prob_false_mul_prob_true_le_one μ))

/-- **The e-process of the i.i.d. coins is not a supermartingale** [EVR26, Note 31,
Theorem 5 (3)]: `coinEProcess` is not a supermartingale for `Filtration.piLT` under the i.i.d.
laws of all the coins, since it increases from `1` to `4` on the sequences starting with
`false, true`. -/
theorem not_isENNSupermartingale_coinEProcess :
    ¬ IsENNSupermartingale coinEProcess Filtration.piLT
      (iidNull {P : Measure Bool | IsProbabilityMeasure P}) := by
  intro h
  have := h.antitone_of_iidNull convex_setOfPred_isProbabilityMeasure (fun _ h ↦ h)
    (fun x ↦ (inferInstance : IsProbabilityMeasure (Measure.dirac x))) (by omega : 1 ≤ 2)
    fun i ↦ if i = 0 then false else true
  norm_num at this

end ProbabilityTheory
