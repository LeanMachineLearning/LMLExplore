/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.Null.Basic
public import LMLExplore.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Statlib.ForMathlib.MeasureTheory.Integral.EReal.EIntegral
import LMLExplore.Analysis.SpecialFunctions.Log.ENNRealLog
import LMLExplore.MeasureTheory.Integral.Pi.Basic
import LMLExplore.MeasureTheory.MeasurableSpace.CountablyGenerated
import LMLExplore.Probability.HasLaw
import Mathlib.Probability.Kernel.Representation
import Statlib.ForMathlib.MeasureTheory.Constructions.Pi
import Statlib.ForMathlib.MeasureTheory.Integral.EReal.Bochner
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Guessing schemes and the best rate of a bet chosen after a guess

Let `Q` be a law and `S₁` a set of laws of one observation. A guessing scheme for `Q` against `S₁`
[EVR26, Note 61, Definition 2] looks at `t` observations and at a seed `s` of law `π`, independent
of them, and then chooses a bet on the next `m` observations: a function `E h : (Fin m → 𝓧) → ℝ≥0∞`
of these observations, with `h = (s, x)`, `x : Fin t → 𝓧`. All the bets have values in one interval
`[δ, B]` with `0 < δ` and `B < ∞`.

* The **rate** of the scheme is at least `r` if every bet has expected logarithm at least `m r`
  under `Q ^ m`, whatever the seed and the `t` observations.
* The **confidence** of the scheme is at least `c > 0` if, for every `P ∈ S₁`, the bet is valid for
  `P`, that is `∫⁻ x, E h x ∂P ^ m ≤ 1`, with probability at least `c` under `π ⊗ P ^ t`.

A bet need not be an e-variable for all the laws of `S₁`: it is only asked to be valid for the law
that produced the `t` observations, with probability at least `c`. The supremum of the rates of the
guessing schemes, `0` if there is none or if it is negative, is the constant `Δ(Q, S₁)` of
[EVR26, Note 61], here `ProbabilityTheory.guessRate Q S₁`. It is defined with seeds uniform on
`[0, 1]`. If `Q` is a probability measure and the measures in `S₁` are σ-finite, a scheme with a
seed of any law, in any measurable space, gives a scheme with a uniform seed and the same parameters
(`ProbabilityTheory.IsGuessingScheme.exists_unitInterval`).

That the confidence can be raised to any level below `1`, at the cost of an arbitrarily small loss
of rate, is in `LMLExplore.EValues.GuessingScheme.SeveralGuesses`. The comparison of
`guessRate Q S₁` with the bipolar rate and with the smallest relative entropy to `S₁` is in
`LMLExplore.EValues.GuessingScheme.BipolarRate`, and its value for a union of two nulls in
`LMLExplore.EValues.GuessingScheme.Union`. The alarms of large average run length that guessing
schemes give, and their detection delay, are in `LMLExplore.EValues.GuessingScheme.DetectionDelay`.

## Main definitions

* `ProbabilityTheory.IsGuessingScheme π Q S₁ t m c r E`: the bets `E` are a guessing scheme for `Q`
  against `S₁` with a seed of law `π`, `t` observations before the guess, bets on `m` observations,
  confidence `c` and rate `r`.
* `ProbabilityTheory.guessRate Q S₁`: the supremum of the rates of the guessing schemes with a
  uniform seed, and `0` if they are all negative or if there is no scheme.

## Main statements

* `ProbabilityTheory.IsGuessingScheme.isEVar_sampleNull_singleton_iff`: a bet is valid for `P`
  exactly when it is an e-variable for `m` independent observations of law `P`.
* `ProbabilityTheory.IsGuessingScheme.mono`: a scheme for `S₁` is a scheme for a smaller null, a
  smaller confidence and a smaller rate.
* `ProbabilityTheory.isGuessingScheme_ofReal_exp`,
  `ProbabilityTheory.IsGuessingScheme.exists_eq_ofReal_exp`: guessing schemes are the exponentials
  of bounded real functions, whose integrals under `Q ^ m` are at least `m r`.
* `ProbabilityTheory.IsGuessingScheme.comp`: the seed and the `t` observations of a scheme can be
  replaced by a function of another seed and of other observations, with the same law under every
  member of the null, for a null of σ-finite measures.
* `ProbabilityTheory.IsGuessingScheme.comp_seed`: a seed can be replaced by a seed of which it is a
  function.
* `ProbabilityTheory.IsGuessingScheme.comp_observations`: a scheme that looks at `t` observations
  can look at any `t` distinct observations among `t'`, for a null of probability measures.
* `ProbabilityTheory.IsGuessingScheme.exists_unitInterval`: a seed uniform on `[0, 1]` is enough.
* `ProbabilityTheory.IsGuessingScheme.prod_blocks`: a bet on `m` observations can be replaced by the
  product of the same bet on `M` blocks of `m` observations.
* `ProbabilityTheory.IsGuessingScheme.le_guessRate`: the rate of a scheme, with a seed of any law,
  is at most `guessRate Q S₁`, for a probability measure `Q` and σ-finite measures in `S₁`.
* `ProbabilityTheory.guessRate_le_iff`, `ProbabilityTheory.lt_guessRate_iff`: the comparisons of
  `guessRate Q S₁` with a nonnegative number.
* `ProbabilityTheory.guessRate_anti`: `guessRate Q S₁` is antitone in `S₁`.

## Implementation notes

The definitions and the statements are adapted from `Basic.lean` and `GuessingScheme.lean` in
`EValuesResearch/Results/DetectionDelay/` in `RemyDegenne/evalues_research` at commit `6db2ef6`.
There, the bets are real-valued, the seed is uniform on `[0, 1]` in the definition, and the rate is
positive. Here a bet has values in `ℝ≥0∞`, its expected logarithm is the extended integral `∫ᵉ`, and
no sign is asked of the rate: `guessRate` is a supremum with `0`, so it does not depend on this.

The number `m` of observations of a bet is not `0`, since the bet `1` on no observation would have
every rate. For a nonempty set `S₁` of probability measures and a probability measure `π`, the
confidence is at most `1`; this is not part of the definition.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 72 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 61.
-/

public section

open MeasureTheory Set unitInterval
open scoped ENNReal

namespace ProbabilityTheory

variable {𝓢 𝓧 : Type*} {m𝓢 : MeasurableSpace 𝓢} {m𝓧 : MeasurableSpace 𝓧} {π : Measure 𝓢}
  {Q : Measure 𝓧} {S₁ T₁ : Set (Measure 𝓧)} {t m : ℕ} {c c' : ℝ≥0∞} {r r' : ℝ}
  {E : 𝓢 × (Fin t → 𝓧) → (Fin m → 𝓧) → ℝ≥0∞}

/-- **Guessing schemes** [EVR26, Note 61, Definition 2]. For a seed of law `π` and `t` observations
`x`, the scheme chooses the bet `E (s, x) : (Fin m → 𝓧) → ℝ≥0∞` on the next `m` observations. It has
rate `r` if all the bets have expected logarithm at least `m r` under `Q ^ m`, and confidence `c`
if, for every `P ∈ S₁`, the bet has mean at most `1` under `P ^ m` with probability at least `c` for
the seed and `t` independent observations of law `P`. -/
structure IsGuessingScheme (π : Measure 𝓢) (Q : Measure 𝓧) (S₁ : Set (Measure 𝓧)) (t m : ℕ)
    (c : ℝ≥0∞) (r : ℝ) (E : 𝓢 × (Fin t → 𝓧) → (Fin m → 𝓧) → ℝ≥0∞) : Prop where
  /-- The bets are on at least one observation. -/
  length_ne_zero : m ≠ 0
  /-- The confidence is positive. -/
  confidence_ne_zero : c ≠ 0
  /-- The bets are jointly measurable in the seed and in all the observations. -/
  measurable : Measurable (Function.uncurry E)
  /-- The bets have values in a common interval `[δ, B]` with `0 < δ` and `B < ∞`. -/
  exists_bounds : ∃ δ B : ℝ≥0∞, δ ≠ 0 ∧ B ≠ ∞ ∧ ∀ h x, E h x ∈ Icc δ B
  /-- Every bet has expected logarithm at least `m r` under `Q ^ m`. -/
  rate_le : ∀ h, ((m * r : ℝ) : EReal) ≤
    ∫ᵉ x, ENNReal.log (E h x) ∂Measure.pi fun _ : Fin m ↦ Q
  /-- For every `P ∈ S₁`, the bet is valid for `P` with probability at least `c`. -/
  confidence_le : ∀ P ∈ S₁, c ≤ (π.prod (Measure.pi fun _ : Fin t ↦ P))
    {h | ∫⁻ x, E h x ∂(Measure.pi fun _ : Fin m ↦ P) ≤ 1}

/-- The best rate of a bet chosen after a guess, `Δ(Q, S₁)` in [EVR26, Note 61, Definition 2]: the
supremum of the rates `r` of the guessing schemes for `Q` against `S₁` with a seed uniform on
`[0, 1]`, over all numbers of observations `t` and `m` and all confidences `c > 0`, or `0` if this
supremum is negative. If `Q` is a probability measure and the measures in `S₁` are σ-finite, a
guessing scheme with a seed of any other law does not have a larger rate
(`ProbabilityTheory.IsGuessingScheme.le_guessRate`). -/
noncomputable def guessRate (Q : Measure 𝓧) (S₁ : Set (Measure 𝓧)) : EReal :=
  0 ⊔ ⨆ (t : ℕ) (m : ℕ) (c : ℝ≥0∞) (r : ℝ) (E : I × (Fin t → 𝓧) → (Fin m → 𝓧) → ℝ≥0∞)
    (_ : IsGuessingScheme volume Q S₁ t m c r E), (r : EReal)

/-- **A guessing scheme from the logarithms of its bets.** Let `v` be a jointly measurable function
with values in `[a, b]`, `Q` a finite measure, `m ≠ 0` and `c ≠ 0`. If every `v h` has integral at
least `m r` under `Q ^ m`, and if, for every `P ∈ S₁`, the function `exp (v h)` has mean at most `1`
under `P ^ m` with probability at least `c`, then the functions `exp (v h)` are the bets of a
guessing scheme of confidence `c` and rate `r`. -/
theorem isGuessingScheme_ofReal_exp [IsFiniteMeasure Q]
    {v : 𝓢 × (Fin t → 𝓧) → (Fin m → 𝓧) → ℝ} (hm : m ≠ 0) (hc : c ≠ 0)
    (hv : Measurable (Function.uncurry v)) {a b : ℝ} (hbd : ∀ h x, v h x ∈ Icc a b)
    (hr : ∀ h, m * r ≤ ∫ x, v h x ∂Measure.pi fun _ : Fin m ↦ Q)
    (hP : ∀ P ∈ S₁, c ≤ (π.prod (Measure.pi fun _ : Fin t ↦ P))
      {h | ∫⁻ x, ENNReal.ofReal (Real.exp (v h x)) ∂(Measure.pi fun _ : Fin m ↦ P) ≤ 1}) :
    IsGuessingScheme π Q S₁ t m c r fun h x ↦ ENNReal.ofReal (Real.exp (v h x)) where
  length_ne_zero := hm
  confidence_ne_zero := hc
  measurable := by
    simp only [Function.uncurry_def] at hv ⊢
    fun_prop
  exists_bounds := ⟨ENNReal.ofReal (Real.exp a), ENNReal.ofReal (Real.exp b),
    by simp [Real.exp_pos], ENNReal.ofReal_ne_top, fun h x ↦ by
      constructor <;> gcongr
      exacts [(hbd h x).1, (hbd h x).2]⟩
  rate_le h := by
    have hint : Integrable (v h) (Measure.pi fun _ : Fin m ↦ Q) :=
      .of_mem_Icc a b hv.of_uncurry_left.aemeasurable (ae_of_all _ (hbd h))
    simp_rw [ENNReal.log_ofReal_exp]
    rw [eintegral_eq_integral hint]
    exact_mod_cast hr h
  confidence_le := hP

namespace IsGuessingScheme

/-- The bet chosen for one seed and one tuple of observations is measurable. -/
lemma measurable_bet (hE : IsGuessingScheme π Q S₁ t m c r E) (h : 𝓢 × (Fin t → 𝓧)) :
    Measurable (E h) :=
  hE.measurable.of_uncurry_left

/-- The bet chosen for `h` is valid for `P`, in the sense of the confidence of a guessing scheme,
exactly when it is an e-variable for `m` independent observations of law `P`. -/
lemma isEVar_sampleNull_singleton_iff (hE : IsGuessingScheme π Q S₁ t m c r E) (P : Measure 𝓧)
    (h : 𝓢 × (Fin t → 𝓧)) :
    IsEVar (E h) (sampleNull {P} m) ↔ ∫⁻ x, E h x ∂(Measure.pi fun _ : Fin m ↦ P) ≤ 1 := by
  rw [sampleNull_singleton]
  exact ⟨fun hP ↦ hP.lintegral_le_one (mem_singleton _),
    fun hP ↦ ⟨hE.measurable_bet h, by simpa using hP⟩⟩

/-- The set of the seeds and observations for which the bet is valid for `P`, a σ-finite measure, is
measurable. -/
lemma measurableSet_valid (hE : IsGuessingScheme π Q S₁ t m c r E) (P : Measure 𝓧)
    [SigmaFinite P] : MeasurableSet {h | ∫⁻ x, E h x ∂(Measure.pi fun _ : Fin m ↦ P) ≤ 1} :=
  measurableSet_le hE.measurable.lintegral_prod_right measurable_const

/-- A guessing scheme of confidence `c` and rate `r` against `S₁` is one of confidence `c'` and rate
`r'` against `T₁`, for `T₁ ⊆ S₁`, `0 < c' ≤ c` and `r' ≤ r`. -/
lemma mono (hE : IsGuessingScheme π Q S₁ t m c r E) (hS : T₁ ⊆ S₁) (hc0 : c' ≠ 0) (hc : c' ≤ c)
    (hr : r' ≤ r) : IsGuessingScheme π Q T₁ t m c' r' E where
  length_ne_zero := hE.length_ne_zero
  confidence_ne_zero := hc0
  measurable := hE.measurable
  exists_bounds := hE.exists_bounds
  rate_le h := by
    refine le_trans ?_ (hE.rate_le h)
    gcongr
  confidence_le P hP := hc.trans (hE.confidence_le P (hS hP))

/-- The bets of a guessing scheme have values in an interval `[exp a, exp b]`, for reals `a ≤ b`. -/
lemma exists_exp_bounds (hE : IsGuessingScheme π Q S₁ t m c r E) :
    ∃ a b : ℝ, a ≤ b ∧
      ∀ h x, E h x ∈ Icc (ENNReal.ofReal (Real.exp a)) (ENNReal.ofReal (Real.exp b)) := by
  obtain ⟨δ, B, hδ, hB, hbd⟩ := hE.exists_bounds
  have hδ' : min δ 1 ≠ 0 := by simp [hδ]
  have hB' : max B 1 ≠ ∞ := by simp [hB]
  have hδt : min δ 1 ≠ ∞ := ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne
  have hB0 : max B 1 ≠ 0 := (zero_lt_one.trans_le (le_max_right _ _)).ne'
  refine ⟨(ENNReal.log (min δ 1)).toReal, (ENNReal.log (max B 1)).toReal, ?_, fun h x ↦ ?_⟩
  · refine EReal.toReal_le_toReal ?_ (by simpa using hδ') (by simpa using hB')
    exact ENNReal.log_le_log ((min_le_right _ _).trans (le_max_right _ _))
  · rw [ENNReal.ofReal_exp_toReal_log hδ' hδt, ENNReal.ofReal_exp_toReal_log hB0 hB']
    exact ⟨(min_le_left _ _).trans (hbd h x).1, (hbd h x).2.trans (le_max_left _ _)⟩

/-- **The logarithms of the bets of a guessing scheme.** The bets of a guessing scheme for a finite
measure `Q` are the functions `exp (v h)` for a jointly measurable function `v` with values in some
interval `[a, b]`, and every `v h` has integral at least `m r` under `Q ^ m`. This is the converse
of `ProbabilityTheory.isGuessingScheme_ofReal_exp`. -/
theorem exists_eq_ofReal_exp [IsFiniteMeasure Q] (hE : IsGuessingScheme π Q S₁ t m c r E) :
    ∃ (v : 𝓢 × (Fin t → 𝓧) → (Fin m → 𝓧) → ℝ) (a b : ℝ), a ≤ b ∧
      Measurable (Function.uncurry v) ∧ (∀ h x, v h x ∈ Icc a b) ∧
      (∀ h x, E h x = ENNReal.ofReal (Real.exp (v h x))) ∧
      ∀ h, m * r ≤ ∫ x, v h x ∂Measure.pi fun _ : Fin m ↦ Q := by
  obtain ⟨a, b, hab, hbd⟩ := hE.exists_exp_bounds
  have h0 (h) (x) : E h x ≠ 0 :=
    ((ENNReal.ofReal_pos.2 (Real.exp_pos a)).trans_le (hbd h x).1).ne'
  have htop (h) (x) : E h x ≠ ∞ := ((hbd h x).2.trans_lt ENNReal.ofReal_lt_top).ne
  have hexp (h) (x) := ENNReal.ofReal_exp_toReal_log (h0 h x) (htop h x)
  have hmeas : Measurable fun p ↦ (ENNReal.log (Function.uncurry E p)).toReal :=
    hE.measurable.ennreal_log.ereal_toReal
  have hbd' (h) (x) : (ENNReal.log (E h x)).toReal ∈ Icc a b := by
    have := hbd h x
    rw [← hexp h x] at this
    simpa [ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le] using this
  refine ⟨fun h x ↦ (ENNReal.log (E h x)).toReal, a, b, hab, hmeas, hbd',
    fun h x ↦ (hexp h x).symm, fun h ↦ ?_⟩
  have hint : Integrable (fun x ↦ (ENNReal.log (E h x)).toReal) (Measure.pi fun _ : Fin m ↦ Q) :=
    .of_mem_Icc a b (hE.measurable_bet h).ennreal_log.ereal_toReal.aemeasurable
      (ae_of_all _ (hbd' h))
  have hlog (x) : ENNReal.log (E h x) = ((ENNReal.log (E h x)).toReal : EReal) :=
    (EReal.coe_toReal (by simpa using htop h x) (by simpa using h0 h x)).symm
  have := hE.rate_le h
  rw [eintegral_congr hlog, eintegral_eq_integral hint] at this
  exact_mod_cast this

/-- **A guess from other data.** If, for every `P ∈ S₁`, a measurable function `φ` maps a seed of
law `π'` and `t'` observations of law `P` to a pair with the law of the seed and of the `t`
observations of a guessing scheme, then choosing the bets of the scheme from the values of `φ` gives
a guessing scheme that looks at `t'` observations, with the same `m`, `c` and `r`. Here the measures
in `S₁` are σ-finite. -/
theorem comp {𝓢' : Type*} {m𝓢' : MeasurableSpace 𝓢'} {π' : Measure 𝓢'} {t' : ℕ}
    (hS₁ : ∀ P ∈ S₁, SigmaFinite P) (hE : IsGuessingScheme π Q S₁ t m c r E)
    {φ : 𝓢' × (Fin t' → 𝓧) → 𝓢 × (Fin t → 𝓧)} (hφ : Measurable φ)
    (hφP : ∀ P ∈ S₁, (π'.prod (Measure.pi fun _ : Fin t' ↦ P)).map φ =
      π.prod (Measure.pi fun _ : Fin t ↦ P)) :
    IsGuessingScheme π' Q S₁ t' m c r fun h ↦ E (φ h) where
  length_ne_zero := hE.length_ne_zero
  confidence_ne_zero := hE.confidence_ne_zero
  measurable := hE.measurable.comp (hφ.prodMap measurable_id)
  exists_bounds := by
    obtain ⟨δ, B, hδ, hB, hbd⟩ := hE.exists_bounds
    exact ⟨δ, B, hδ, hB, fun h ↦ hbd _⟩
  rate_le h := hE.rate_le _
  confidence_le P hP := by
    have := hS₁ P hP
    have hφ' : MeasurePreserving φ (π'.prod (Measure.pi fun _ ↦ P))
        (π.prod (Measure.pi fun _ ↦ P)) := ⟨hφ, hφP P hP⟩
    exact (hE.confidence_le P hP).trans_eq
      (hφ'.measure_preimage (hE.measurableSet_valid P).nullMeasurableSet).symm

/-- **A seed that is a function of another seed.** If the seed `s` of a guessing scheme has the law
of `φ s'`, for a seed `s'` of law `π'`, then reading `φ s'` gives a guessing scheme with the seed
`s'` and the same parameters. Here `π'` is s-finite and the measures in `S₁` are σ-finite. -/
theorem comp_seed {𝓢' : Type*} {m𝓢' : MeasurableSpace 𝓢'} {π' : Measure 𝓢'} [SFinite π']
    (hS₁ : ∀ P ∈ S₁, SigmaFinite P) (hE : IsGuessingScheme π Q S₁ t m c r E) {φ : 𝓢' → 𝓢}
    (hφ : MeasurePreserving φ π' π) :
    IsGuessingScheme π' Q S₁ t m c r fun h ↦ E (Prod.map φ id h) :=
  hE.comp hS₁ (hφ.measurable.prodMap measurable_id) fun P hP ↦
    have := hS₁ P hP
    (hφ.prod (.id _)).map_eq

/-- **More observations than needed.** A guessing scheme that looks at `t` observations gives one
that looks at `t'` observations and reads `t` of them, at the distinct places `f i`, with the same
`m`, `c` and `r`. Here the measures in `S₁` are probability measures. -/
theorem comp_observations (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    (hE : IsGuessingScheme π Q S₁ t m c r E) {t' : ℕ} {f : Fin t → Fin t'}
    (hf : Function.Injective f) :
    IsGuessingScheme π Q S₁ t' m c r fun h ↦ E (h.1, fun i ↦ h.2 (f i)) :=
  hE.comp (φ := Prod.map id fun x i ↦ x (f i)) (fun P hP ↦ have := hS₁ P hP; inferInstance)
    (by fun_prop) fun P hP ↦ by
      have := hS₁ P hP
      rw [← Measure.map_prod_map _ _ measurable_id (by fun_prop), Measure.map_id,
        Measure.pi_map_comp_of_injective (fun _ ↦ P) hf]

/-- **One uniform seed is enough.** For a guessing scheme with a seed of law `π`, a probability
measure on any measurable space, there is a guessing scheme with a seed uniform on `[0, 1]` and the
same parameters `t`, `m`, `c` and `r`. Here `Q` is a probability measure and the measures in `S₁`
are σ-finite. -/
theorem exists_unitInterval [IsProbabilityMeasure π] [IsProbabilityMeasure Q]
    (hS₁ : ∀ P ∈ S₁, SigmaFinite P) (hE : IsGuessingScheme π Q S₁ t m c r E) :
    ∃ E' : I × (Fin t → 𝓧) → (Fin m → 𝓧) → ℝ≥0∞, IsGuessingScheme volume Q S₁ t m c r E' := by
  classical
  -- Step 1: the logarithms of the bets read the seed through Boolean functions `q`, by a function
  -- `g` with the same bounds
  obtain ⟨v, a, b, hab, hv, hbd, hEv, hrate⟩ := hE.exists_eq_ofReal_exp
  have hv' : Measurable fun p : 𝓢 × ((Fin t → 𝓧) × (Fin m → 𝓧)) ↦ v (p.1, p.2.1) p.2.2 :=
    hv.comp (g := Function.uncurry v) (by fun_prop :
      Measurable fun p : 𝓢 × ((Fin t → 𝓧) × (Fin m → 𝓧)) ↦ ((p.1, p.2.1), p.2.2))
  obtain ⟨q, g, hq, hg, hgbd, hgv⟩ := hv'.exists_eq_measurable_comp_prodMap_id_of_mem
    measurableSet_Icc (nonempty_Icc.2 hab) fun p ↦ hbd (p.1, p.2.1) p.2.2
  set w : (ℕ → Bool) × (Fin t → 𝓧) → (Fin m → 𝓧) → ℝ := fun h x ↦ g (h.1, (h.2, x))
  have hw : Measurable (Function.uncurry w) := by
    simp only [w, Function.uncurry_def]
    fun_prop
  have hwv (s) (y) (x) : w (q s, y) x = v (s, y) x := (congrFun hgv (s, (y, x))).symm
  -- Step 2: `w` is replaced by the constant `m r` where its integral is less than `m r`
  set G : Set ((ℕ → Bool) × (Fin t → 𝓧)) :=
    {h | m * r ≤ ∫ x, w h x ∂Measure.pi fun _ : Fin m ↦ Q}
  have hG : MeasurableSet G :=
    measurableSet_le measurable_const hw.stronglyMeasurable.integral_prod_right.measurable
  set w' : (ℕ → Bool) × (Fin t → 𝓧) → (Fin m → 𝓧) → ℝ := fun h x ↦ if h ∈ G then w h x else m * r
  have hw' : Measurable (Function.uncurry w') :=
    Measurable.ite (measurable_fst hG) hw measurable_const
  have hw'v (s) (y) : w' (q s, y) = v (s, y) := by
    ext x
    have : (q s, y) ∈ G := by simpa only [G, mem_ofPred_eq, hwv] using hrate (s, y)
    simp only [w', ite_eq_left this, hwv]
  -- Step 3: the exponentials of `w'` are a guessing scheme with a seed of the law of `q`
  have h_bool : IsGuessingScheme (π.map q) Q S₁ t m c r
      fun h x ↦ ENNReal.ofReal (Real.exp (w' h x)) := by
    refine isGuessingScheme_ofReal_exp hE.length_ne_zero hE.confidence_ne_zero hw'
      (a := min a (m * r)) (b := max b (m * r)) (fun h x ↦ ?_) (fun h ↦ ?_) fun P hP ↦ ?_
    · simp only [w']
      split_ifs
      · exact ⟨(min_le_left _ _).trans (hgbd _).1, (hgbd _).2.trans (le_max_left _ _)⟩
      · exact ⟨min_le_right _ _, le_max_right _ _⟩
    · by_cases h' : h ∈ G
      · simp only [w', ite_eq_left h']
        exact mem_ofPred_eq.mp h'
      · simp [w', ite_eq_right h']
    · have := hS₁ P hP
      have hw'e : Measurable fun p : ((ℕ → Bool) × (Fin t → 𝓧)) × (Fin m → 𝓧) ↦
        ENNReal.ofReal (Real.exp (Function.uncurry w' p)) := by fun_prop
      rw [← ((hq.measurePreserving π).prod (.id _)).measure_preimage
        (measurableSet_le hw'e.lintegral_prod_right measurable_const).nullMeasurableSet]
      refine (hE.confidence_le P hP).trans_eq (congrArg _ ?_)
      ext ⟨s, y⟩
      simp [hEv, hw'v]
  -- Step 4: a function of a uniform variable has the law of `q`
  obtain ⟨φ, hφ, hφq⟩ := (π.map q).exists_measurable_map_eq
  exact ⟨_, h_bool.comp_seed hS₁ ⟨hφ, hφq⟩⟩

/-- **Bets on several blocks.** For a guessing scheme with bets on `m` observations, the product of
the bets on `M ≠ 0` consecutive blocks of `m` observations, for one guess, is a guessing scheme with
bets on `M m` observations and the same `t`, `c` and `r`. Here `Q` is a probability measure and the
measures in `S₁` are σ-finite. In particular, two schemes can be given bets on the same number of
observations. -/
theorem prod_blocks [IsProbabilityMeasure Q] (hS₁ : ∀ P ∈ S₁, SigmaFinite P)
    (hE : IsGuessingScheme π Q S₁ t m c r E) {M : ℕ} (hM : M ≠ 0) :
    IsGuessingScheme π Q S₁ t (M * m) c r
      fun h x ↦ ∏ l, E h ((MeasurableEquiv.piFinProdFin 𝓧 M m).symm x l) where
  length_ne_zero := mul_ne_zero hM hE.length_ne_zero
  confidence_ne_zero := hE.confidence_ne_zero
  measurable := by
    have h (l : Fin M) : Measurable fun p : (𝓢 × (Fin t → 𝓧)) × (Fin (M * m) → 𝓧) ↦
        E p.1 ((MeasurableEquiv.piFinProdFin 𝓧 M m).symm p.2 l) :=
      hE.measurable.comp (g := Function.uncurry E) (measurable_fst.prodMk
        ((measurable_pi_apply l).comp ((MeasurableEquiv.measurable _).comp measurable_snd)))
    exact Finset.measurable_fun_prod Finset.univ fun l _ ↦ h l
  exists_bounds := by
    obtain ⟨δ, B, hδ, hB, hbd⟩ := hE.exists_bounds
    refine ⟨δ ^ M, B ^ M, pow_ne_zero _ hδ, ENNReal.pow_ne_top hB, fun h x ↦ ⟨?_, ?_⟩⟩
    · simpa using Finset.pow_card_le_prod Finset.univ _ _ fun l _ ↦
        (hbd h ((MeasurableEquiv.piFinProdFin 𝓧 M m).symm x l)).1
    · simpa using Finset.prod_le_pow_card Finset.univ _ _ fun l _ ↦
        (hbd h ((MeasurableEquiv.piFinProdFin 𝓧 M m).symm x l)).2
  rate_le h := by
    have hbot : ∫ᵉ x, ENNReal.log (E h x) ∂(Measure.pi fun _ : Fin m ↦ Q) ≠ ⊥ :=
      ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (hE.rate_le h)
    have h_prod : Measurable fun y : Fin M → Fin m → 𝓧 ↦ ENNReal.log (∏ l, E h (y l)) :=
      (Finset.measurable_fun_prod _ fun l _ ↦
        (hE.measurable_bet h).comp (measurable_pi_apply l)).ennreal_log
    rw [(measurePreserving_piFinProdFin Q M m).symm.hasLaw.eintegral_comp h_prod.aemeasurable]
    rw [eintegral_pi_const_log_prod _ _ (hE.measurable_bet h).aemeasurable hbot, Fintype.card_fin,
      show (((M * m : ℕ) * r : ℝ) : EReal) = (M : EReal) * ((m * r : ℝ) : EReal) by
        rw [Nat.cast_mul, mul_assoc, EReal.coe_mul, EReal.coe_natCast]]
    gcongr
    exact hE.rate_le h
  confidence_le P hP := by
    have := hS₁ P hP
    refine (hE.confidence_le P hP).trans (measure_mono fun h hh ↦ ?_)
    rw [mem_ofPred_eq] at hh ⊢
    rw [(measurePreserving_piFinProdFin P M m).symm.lintegral_comp_emb
      (MeasurableEquiv.measurableEmbedding _) fun y ↦ ∏ l, E h (y l),
      TauCeti.lintegral_fintype_prod_eq_prod _ fun _ ↦ hE.measurable_bet h]
    exact Finset.prod_le_one fun _ _ ↦ hh

end IsGuessingScheme

/-! ### The supremum of the rates -/

/-- The value `guessRate Q S₁` is the supremum of `0` and of the rates of the guessing schemes. -/
lemma guessRate_def (Q : Measure 𝓧) (S₁ : Set (Measure 𝓧)) :
    guessRate Q S₁ = 0 ⊔ ⨆ (t : ℕ) (m : ℕ) (c : ℝ≥0∞) (r : ℝ)
      (E : I × (Fin t → 𝓧) → (Fin m → 𝓧) → ℝ≥0∞) (_ : IsGuessingScheme volume Q S₁ t m c r E),
      (r : EReal) :=
  (rfl)

/-- The best rate of a bet chosen after a guess is nonnegative. -/
lemma guessRate_nonneg (Q : Measure 𝓧) (S₁ : Set (Measure 𝓧)) : 0 ≤ guessRate Q S₁ :=
  le_sup_left

/-- A nonnegative `x` is an upper bound of `guessRate Q S₁` exactly when it is an upper bound of the
rates of the guessing schemes with a uniform seed. -/
lemma guessRate_le_iff {x : EReal} (hx : 0 ≤ x) :
    guessRate Q S₁ ≤ x ↔ ∀ (t m : ℕ) (c : ℝ≥0∞) (r : ℝ)
      (E : I × (Fin t → 𝓧) → (Fin m → 𝓧) → ℝ≥0∞),
      IsGuessingScheme volume Q S₁ t m c r E → (r : EReal) ≤ x := by
  simp only [guessRate_def, sup_le_iff, hx, true_and, iSup_le_iff]

/-- A nonnegative `x` is less than `guessRate Q S₁` exactly when some guessing scheme with a uniform
seed has a rate larger than `x`. -/
lemma lt_guessRate_iff {x : EReal} (hx : 0 ≤ x) :
    x < guessRate Q S₁ ↔ ∃ (t m : ℕ) (c : ℝ≥0∞) (r : ℝ)
      (E : I × (Fin t → 𝓧) → (Fin m → 𝓧) → ℝ≥0∞),
      IsGuessingScheme volume Q S₁ t m c r E ∧ x < r := by
  simpa only [not_le, not_forall, exists_prop] using (guessRate_le_iff (Q := Q) (S₁ := S₁) hx).not

/-- The rate of a guessing scheme with a seed of any law `π`, a probability measure on any
measurable space, is at most `guessRate Q S₁`. Here `Q` is a probability measure and the measures in
`S₁` are σ-finite. -/
theorem IsGuessingScheme.le_guessRate [IsProbabilityMeasure π] [IsProbabilityMeasure Q]
    (hS₁ : ∀ P ∈ S₁, SigmaFinite P) (hE : IsGuessingScheme π Q S₁ t m c r E) :
    (r : EReal) ≤ guessRate Q S₁ := by
  obtain ⟨E', hE'⟩ := hE.exists_unitInterval hS₁
  exact (guessRate_le_iff (guessRate_nonneg Q S₁)).1 le_rfl t m c r E' hE'

/-- The best rate of a bet chosen after a guess is antitone in the null. -/
@[gcongr]
lemma guessRate_anti (hS : T₁ ⊆ S₁) : guessRate Q S₁ ≤ guessRate Q T₁ :=
  (guessRate_le_iff (guessRate_nonneg Q T₁)).2 fun t m c r E hE ↦
    (guessRate_le_iff (guessRate_nonneg Q T₁)).1 le_rfl t m c r E
      (hE.mono hS hE.confidence_ne_zero le_rfl le_rfl)

/-- For a probability measure `Q`, the best rate of a bet against the empty null is infinite. -/
@[simp]
lemma guessRate_empty (Q : Measure 𝓧) [IsProbabilityMeasure Q] : guessRate Q ∅ = ⊤ := by
  refine EReal.eq_top_iff_forall_lt _ |>.2 fun r ↦ ?_
  have : IsGuessingScheme (volume : Measure I) Q ∅ 0 1 1 (r + 1)
      fun _ _ ↦ ENNReal.ofReal (Real.exp (r + 1)) :=
    isGuessingScheme_ofReal_exp one_ne_zero one_ne_zero (v := fun _ _ ↦ r + 1) measurable_const
      (a := r + 1) (b := r + 1) (by simp) (by simp) (by simp)
  exact lt_of_lt_of_le (by exact_mod_cast lt_add_one r) (this.le_guessRate (by simp))

end ProbabilityTheory
