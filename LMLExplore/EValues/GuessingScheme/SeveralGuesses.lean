/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.GuessingScheme.Basic
import LMLExplore.Analysis.Real.Sqrt
import LMLExplore.Analysis.SpecialFunctions.Log.ENNRealLog
import Mathlib.Data.EReal.BigOperators
import LMLExplore.MeasureTheory.Integral.Bochner.Basic
import LMLExplore.Probability.HasLaw
import LMLExplore.Probability.Moments.SubGaussian.Maximum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Independence.Basic
import Statlib.ForMathlib.MeasureTheory.Integral.EReal.Bochner
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Several guesses, and the confidence of a guessing scheme

The confidence of a guessing scheme `ProbabilityTheory.IsGuessingScheme` can be raised to any level
below `1`, at an arbitrarily small cost in the rate [EVR26, Note 61, Proposition 3]. Make `K`
guesses with independent seeds and disjoint sets of `t` observations, and bet on `M` further blocks
of `m` observations with the smallest of the `K` products of the bets,
`min_k ∏ i, E (h k) (y i)`.

* If one of the guesses is valid for the law `P` of the observations, the smallest product is at
  most the product of the bets of this guess, which has mean at most `1`. For a scheme of confidence
  `c`, this happens with probability at least `1 - (1 - c) ^ K`.
* Under `Q`, the logarithm of every product is a sum of `M` independent variables with means at
  least `m r` and values in an interval `[a, b]`. The mean of the smallest of the `K` sums is at
  least `M m r - (b - a) √(M log K / 2)`. The loss is of order `√M`, so the loss of rate tends to
  `0` when `M` tends to infinity.

So, for probability measures, the constant `ProbabilityTheory.guessRate Q S₁` is also the supremum
of `0` and of the rates of the guessing schemes of confidence `c`, for any fixed `c` with
`0 < c < 1`.

## Main definitions

* `ProbabilityTheory.guessesBet E y`: the smallest over `k` of the products `∏ i, E k (y i)`, for
  bets `E k` and blocks `y i`.

## Main statements

* `ProbabilityTheory.lintegral_guessesBet_le_one`: if one of the bets `E k` is measurable and has
  mean at most `1` under a σ-finite measure `μ`, then `guessesBet E` has mean at most `1` under the
  product of copies of `μ`.
* `ProbabilityTheory.le_eintegral_log_guessesBet`: a lower bound on the expected logarithm of
  `guessesBet E` under a product of copies of `μ`.
* `ProbabilityTheory.IsGuessingScheme.guessesBet`: the scheme that makes `K` guesses and bets on `M`
  blocks, with its confidence and its rate.
* `ProbabilityTheory.IsGuessingScheme.exists_confidence`: from a scheme of rate `r`, a scheme of any
  confidence below `1` and any rate below `r`.
* `ProbabilityTheory.lt_guessRate_iff_of_lt_one`: every confidence in `(0, 1)` is available at every
  rate below `guessRate Q S₁`.

## Implementation notes

The definition and the statements are adapted from `SeveralGuesses.lean` and `GuessRate.lean` in
`EValuesResearch/Results/DetectionDelay/` in `RemyDegenne/evalues_research` at commit `6db2ef6`.
There, the logarithm of the bet of several guesses is bounded with Hoeffding's inequality for each
guess and a union bound. The loss `(b - a) √(log K / (2 M)) / m` of
`ProbabilityTheory.IsGuessingScheme.guessesBet` comes instead from the mean of the maximum of
`K` sub-Gaussian variables, `ProbabilityTheory.iIndepFun.card_mul_sub_le_integral_iInf_sum`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 72 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 61.
-/

public section

open Filter MeasureTheory Set unitInterval
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### The bet of several guesses -/

section GuessesBet

variable {κ ι 𝓨 : Type*} [Fintype ι] {m𝓨 : MeasurableSpace 𝓨} {μ : Measure 𝓨} {E : κ → 𝓨 → ℝ≥0∞}

/-- **The bet of several guesses.** For bets `E k` on one block, indexed by the guesses `k`, and
blocks `y i`, the smallest over the guesses of the products `∏ i, E k (y i)`. It is `∞` if there is
no guess. -/
noncomputable def guessesBet (E : κ → 𝓨 → ℝ≥0∞) (y : ι → 𝓨) : ℝ≥0∞ := ⨅ k, ∏ i, E k (y i)

/-- The bet of several guesses is the infimum of the products of the bets of each guess. -/
lemma guessesBet_apply (E : κ → 𝓨 → ℝ≥0∞) (y : ι → 𝓨) : guessesBet E y = ⨅ k, ∏ i, E k (y i) :=
  (rfl)

/-- The bet of several guesses is at most the product of the bets of each guess. -/
lemma guessesBet_le_prod (E : κ → 𝓨 → ℝ≥0∞) (y : ι → 𝓨) (k : κ) :
    guessesBet E y ≤ ∏ i, E k (y i) :=
  iInf_le _ k

/-- The bet of countably many guesses is measurable in a parameter `z` on which the bets and the
blocks depend measurably. -/
lemma measurable_guessesBet [Countable κ] {𝓩 : Type*} {m𝓩 : MeasurableSpace 𝓩}
    {F : 𝓩 → κ → 𝓨 → ℝ≥0∞} (hF : ∀ k, Measurable fun p : 𝓩 × 𝓨 ↦ F p.1 k p.2) {y : 𝓩 → ι → 𝓨}
    (hy : Measurable y) : Measurable fun z ↦ guessesBet (F z) (y z) :=
  Measurable.iInf fun k ↦ Finset.measurable_fun_prod _ fun i _ ↦
    (hF k).comp (measurable_id.prodMk ((measurable_pi_apply i).comp hy))

/-- For at least one guess, if all the bets on one block have values in `[δ, B]`, the bet of several
guesses on `n` blocks has values in `[δ ^ n, B ^ n]`. -/
lemma guessesBet_mem_Icc [Nonempty κ] {δ B : ℝ≥0∞} (hE : ∀ k y, E k y ∈ Icc δ B) (y : ι → 𝓨) :
    guessesBet E y ∈ Icc (δ ^ Fintype.card ι) (B ^ Fintype.card ι) := by
  refine ⟨le_iInf fun k ↦ ?_, (guessesBet_le_prod E y (Classical.arbitrary κ)).trans ?_⟩
  · simpa using Finset.pow_card_le_prod Finset.univ _ _ fun i _ ↦ (hE k (y i)).1
  · simpa using Finset.prod_le_pow_card Finset.univ _ _ fun i _ ↦
      (hE (Classical.arbitrary κ) (y i)).2

/-- **One valid guess is enough.** If the bet of one guess `k` is measurable and has mean at most
`1` under a σ-finite measure `μ`, then the bet of several guesses has mean at most `1` under the
product of copies of `μ`, one for each block. -/
lemma lintegral_guessesBet_le_one [SigmaFinite μ] {k : κ} (hE : Measurable (E k))
    (h : ∫⁻ y, E k y ∂μ ≤ 1) : ∫⁻ y, guessesBet E y ∂Measure.pi (fun _ : ι ↦ μ) ≤ 1 := by
  refine (lintegral_mono fun y ↦ guessesBet_le_prod E y k).trans ?_
  rw [TauCeti.lintegral_fintype_prod_eq_prod _ fun _ ↦ hE]
  exact Finset.prod_le_one fun _ _ ↦ h

/-- For bets `exp (v k y)`, with finitely many guesses `k` and at least one, the logarithm of the
bet of several guesses is the smallest of the sums `∑ i, v k (y i)`. -/
lemma log_guessesBet_ofReal_exp [Finite κ] [Nonempty κ] (v : κ → 𝓨 → ℝ) (y : ι → 𝓨) :
    ENNReal.log (guessesBet (fun k y ↦ ENNReal.ofReal (Real.exp (v k y))) y) =
      ((⨅ k, ∑ i, v k (y i) : ℝ) : EReal) := by
  rw [guessesBet_apply, ← ENNReal.logOrderIso_apply, OrderIso.map_iInf,
    EReal.coe_strictMono.monotone.map_ciInf_of_continuousAt
      continuous_coe_real_ereal.continuousAt (Finite.bddBelow_range _)]
  refine iInf_congr fun k ↦ ?_
  rw [ENNReal.logOrderIso_apply, ENNReal.log_prod, EReal.coe_finsetSum]
  simp_rw [ENNReal.log_ofReal_exp]

/-- **The expected logarithm of the bet of several guesses.** Let the bets `exp (v k y)`, with
finitely many guesses `k` and at least one, have logarithms `v k` that are almost everywhere
measurable and in `[a, b]`, with means at least `m`, under a probability measure `μ`. For `n`
independent blocks of law `μ`, the bet of the `K` guesses has expected logarithm at least
`n m - (b - a) √(n log K / 2)`. -/
theorem le_eintegral_log_guessesBet [Fintype κ] [Nonempty κ] [IsProbabilityMeasure μ]
    {v : κ → 𝓨 → ℝ} (hv : ∀ k, AEMeasurable (v k) μ) {a b m : ℝ}
    (hbd : ∀ k, ∀ᵐ y ∂μ, v k y ∈ Icc a b) (hm : ∀ k, m ≤ ∫ y, v k y ∂μ) :
    ((Fintype.card ι * m - (b - a) *
        √(Fintype.card ι * Real.log (Fintype.card κ) / 2) : ℝ) : EReal) ≤
      ∫ᵉ y, ENNReal.log (guessesBet (fun k y ↦ ENNReal.ofReal (Real.exp (v k y))) y)
        ∂Measure.pi fun _ : ι ↦ μ := by
  have h_eval (i : ι) := Measure.quasiMeasurePreserving_eval (fun _ : ι ↦ μ) i
  have hbd' (k : κ) (i : ι) : ∀ᵐ y ∂(Measure.pi fun _ : ι ↦ μ), v k (y i) ∈ Icc a b :=
    (h_eval i).ae (hbd k)
  have hint (k : κ) (i : ι) : Integrable (fun y : ι → 𝓨 ↦ v k (y i)) (Measure.pi fun _ ↦ μ) :=
    .of_mem_Icc a b ((hv k).comp_quasiMeasurePreserving (h_eval i)) (hbd' k i)
  simp_rw [log_guessesBet_ofReal_exp]
  rw [eintegral_eq_integral (Integrable.iInf fun k ↦ integrable_finsetSum _ fun i _ ↦ hint k i)]
  exact_mod_cast iIndepFun.card_mul_sub_le_integral_iInf_sum (s := Finset.univ)
    (X := fun k i (y : ι → 𝓨) ↦ v k (y i))
    (fun k ↦ iIndepFun_pi (X := fun _ ↦ v k) fun _ ↦ hv k)
    (fun k i _ ↦ (hint k i).aemeasurable) (fun k i _ ↦ hbd' k i)
    fun k i _ ↦ by
      rw [integral_comp_eval (μ := fun _ : ι ↦ μ) (hv k).aestronglyMeasurable]
      exact hm k

end GuessesBet

/-! ### Several guesses of a scheme -/

variable {𝓢 𝓧 : Type*} {m𝓢 : MeasurableSpace 𝓢} {m𝓧 : MeasurableSpace 𝓧} {π : Measure 𝓢}
  {Q : Measure 𝓧} {S₁ : Set (Measure 𝓧)} {t m : ℕ} {c c' : ℝ≥0∞} {r r' : ℝ}
  {E : 𝓢 × (Fin t → 𝓧) → (Fin m → 𝓧) → ℝ≥0∞}

namespace IsGuessingScheme

/-- **Several guesses.** From a guessing scheme of confidence `c` and rate `r` whose bets have
values in `[exp a, exp b]`, make `K ≠ 0` guesses with independent seeds and disjoint sets of `t`
observations, and bet on `M ≠ 0` blocks of `m` observations with the smallest of the `K` products of
bets. This is a guessing scheme with `K t` observations before the guess, bets on `M m`
observations, confidence `1 - (1 - c) ^ K` and rate `r - (b - a) √(log K / (2 M)) / m`. Here `Q`,
the law `π` of the seed and the measures in `S₁` are probability measures. -/
protected theorem guessesBet [IsProbabilityMeasure π] [IsProbabilityMeasure Q]
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) (hE : IsGuessingScheme π Q S₁ t m c r E) {a b : ℝ}
    (hbd : ∀ h x, E h x ∈ Icc (ENNReal.ofReal (Real.exp a)) (ENNReal.ofReal (Real.exp b)))
    {K M : ℕ} (hK : K ≠ 0) (hM : M ≠ 0) :
    IsGuessingScheme (Measure.pi fun _ : Fin K ↦ π) Q S₁ (K * t) (M * m) (1 - (1 - c) ^ K)
      (r - (b - a) * √(Real.log K / (2 * M)) / m) fun h x ↦
        guessesBet (fun k ↦ E (h.1 k, (MeasurableEquiv.piFinProdFin 𝓧 K t).symm h.2 k))
          ((MeasurableEquiv.piFinProdFin 𝓧 M m).symm x) where
  length_ne_zero := mul_ne_zero hM hE.length_ne_zero
  confidence_ne_zero := by
    refine (tsub_pos_iff_lt.2 (pow_lt_one' ?_ hK)).ne'
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hE.confidence_ne_zero
  measurable := by
    -- the bet of the guess `k` on one block is measurable in the seeds, the guesses and the block
    have h_guess (k : Fin K) : Measurable fun p : (((Fin K → 𝓢) × (Fin (K * t) → 𝓧)) ×
        (Fin (M * m) → 𝓧)) × (Fin m → 𝓧) ↦
          E (p.1.1.1 k, (MeasurableEquiv.piFinProdFin 𝓧 K t).symm p.1.1.2 k) p.2 := by
      have h_obs : Measurable fun y : Fin (K * t) → 𝓧 ↦
          (MeasurableEquiv.piFinProdFin 𝓧 K t).symm y k :=
        (measurable_pi_apply k).comp (MeasurableEquiv.measurable _)
      have h_read : Measurable fun p : (((Fin K → 𝓢) × (Fin (K * t) → 𝓧)) ×
          (Fin (M * m) → 𝓧)) × (Fin m → 𝓧) ↦
            ((p.1.1.1 k, (MeasurableEquiv.piFinProdFin 𝓧 K t).symm p.1.1.2 k), p.2) := by fun_prop
      exact hE.measurable.comp h_read
    exact measurable_guessesBet (F := fun p : ((Fin K → 𝓢) × (Fin (K * t) → 𝓧)) ×
      (Fin (M * m) → 𝓧) ↦ fun k ↦ E (p.1.1 k, (MeasurableEquiv.piFinProdFin 𝓧 K t).symm p.1.2 k))
      h_guess ((MeasurableEquiv.measurable _).comp measurable_snd)
  exists_bounds := by
    have : Nonempty (Fin K) := ⟨⟨0, Nat.pos_of_ne_zero hK⟩⟩
    refine ⟨ENNReal.ofReal (Real.exp a) ^ M, ENNReal.ofReal (Real.exp b) ^ M,
      pow_ne_zero _ (by simp [Real.exp_pos]), ENNReal.pow_ne_top ENNReal.ofReal_ne_top,
      fun h x ↦ ?_⟩
    simpa using guessesBet_mem_Icc (fun k ↦ hbd _)
      ((MeasurableEquiv.piFinProdFin 𝓧 M m).symm x)
  rate_le h := by
    have : Nonempty (Fin K) := ⟨⟨0, Nat.pos_of_ne_zero hK⟩⟩
    obtain ⟨v, -, -, -, hv, -, hEv, hrate⟩ := hE.exists_eq_ofReal_exp
    have hvbd (h) (x) : v h x ∈ Icc a b := by
      simpa [hEv, ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le] using hbd h x
    have h_exp : (fun k ↦ E (h.1 k, (MeasurableEquiv.piFinProdFin 𝓧 K t).symm h.2 k)) =
        fun k x ↦ ENNReal.ofReal (Real.exp
          (v (h.1 k, (MeasurableEquiv.piFinProdFin 𝓧 K t).symm h.2 k) x)) := by
      ext k x
      exact hEv _ x
    have h_bet : Measurable fun y : Fin M → Fin m → 𝓧 ↦
        guessesBet (fun k ↦ E (h.1 k, (MeasurableEquiv.piFinProdFin 𝓧 K t).symm h.2 k)) y :=
      measurable_guessesBet (F := fun (_ : Fin M → Fin m → 𝓧) k ↦
        E (h.1 k, (MeasurableEquiv.piFinProdFin 𝓧 K t).symm h.2 k))
        (fun k ↦ (hE.measurable_bet _).comp measurable_snd) measurable_id
    rw [(measurePreserving_piFinProdFin Q M m).symm.hasLaw.eintegral_comp
      h_bet.ennreal_log.aemeasurable, h_exp]
    refine le_trans (le_of_eq ?_) (le_eintegral_log_guessesBet
      (fun k ↦ hv.of_uncurry_left.aemeasurable) (fun k ↦ ae_of_all _ (hvbd _)) fun k ↦ hrate _)
    have hm : (m : ℝ) ≠ 0 := by exact_mod_cast hE.length_ne_zero
    have hM' : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero hM
    have h_sqrt : (M : ℝ) * √(Real.log K / (2 * M)) = √(M * Real.log K / 2) := by
      rw [← div_div, Real.mul_sqrt_div_eq_sqrt_mul _ hM'.le]
      ring_nf
    rw [Fintype.card_fin, Fintype.card_fin, ← h_sqrt]
    congr 1
    push_cast
    field_simp
  confidence_le P hP := by
    have := hS₁ P hP
    set V : Set (𝓢 × (Fin t → 𝓧)) := {h | ∫⁻ x, E h x ∂(Measure.pi fun _ : Fin m ↦ P) ≤ 1}
    have hV : MeasurableSet V := hE.measurableSet_valid P
    -- the `K` guesses are independent
    have hΦ := (measurePreserving_arrowProdEquivProdArrow 𝓢 (Fin t → 𝓧) (Fin K) (fun _ ↦ π)
      fun _ ↦ Measure.pi fun _ ↦ P).symm.comp
        ((MeasurePreserving.id (Measure.pi fun _ : Fin K ↦ π)).prod
          (measurePreserving_piFinProdFin P K t).symm)
    have hW : MeasurableSet {z : Fin K → 𝓢 × (Fin t → 𝓧) | ∃ k, z k ∈ V} := by
      simp only [ofPred_exists]
      exact .iUnion fun k ↦ measurable_pi_apply k hV
    calc 1 - (1 - c) ^ K
    _ ≤ 1 - ∏ _k : Fin K, (1 - (π.prod (Measure.pi fun _ : Fin t ↦ P)) V) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      gcongr
      exact hE.confidence_le P hP
    _ = (Measure.pi fun _ : Fin K ↦ π.prod (Measure.pi fun _ : Fin t ↦ P))
        {z | ∃ k, z k ∈ V} := (Measure.pi_setOf_exists_mem _ fun _ ↦ hV).symm
    _ ≤ _ := by
      rw [← hΦ.measure_preimage hW.nullMeasurableSet]
      refine measure_mono fun h hh ↦ ?_
      obtain ⟨k, hk⟩ := hh
      rw [mem_ofPred_eq, (measurePreserving_piFinProdFin P M m).symm.lintegral_comp_emb
        (MeasurableEquiv.measurableEmbedding _)]
      exact lintegral_guessesBet_le_one (k := k) (hE.measurable_bet _) hk

/-- **The confidence is free** [EVR26, Note 61, Proposition 3]. From a guessing scheme of rate `r`,
of any confidence and with a seed of any law `π`, there is, for every confidence `c'` with
`0 < c' < 1` and every rate `r' < r`, a guessing scheme with a uniform seed, confidence `c'` and
rate `r'`. Here `Q`, `π` and the measures in `S₁` are probability measures. -/
theorem exists_confidence [IsProbabilityMeasure π] [IsProbabilityMeasure Q]
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) (hE : IsGuessingScheme π Q S₁ t m c r E)
    (hc0 : c' ≠ 0) (hc : c' < 1) (hr : r' < r) :
    ∃ (t' m' : ℕ) (E' : I × (Fin t' → 𝓧) → (Fin m' → 𝓧) → ℝ≥0∞),
      IsGuessingScheme volume Q S₁ t' m' c' r' E' := by
  obtain ⟨a, b, -, hbd⟩ := hE.exists_exp_bounds
  -- enough guesses for the confidence `c'`
  obtain ⟨K, hK, hK0⟩ : ∃ K : ℕ, (1 - c) ^ K < 1 - c' ∧ K ≠ 0 := by
    have h1 : 1 - c < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hE.confidence_ne_zero
    exact (((ENNReal.tendsto_pow_atTop_nhds_zero_iff.2 h1).eventually_lt_const
      (tsub_pos_iff_lt.2 hc)).and (eventually_ne_atTop 0)).exists
  -- enough blocks for the rate `r'`
  obtain ⟨M, hM, hM0⟩ : ∃ M : ℕ, r' < r - (b - a) * √(Real.log K / (2 * M)) / m ∧ M ≠ 0 := by
    have h_lim : Tendsto (fun M : ℕ ↦ r - (b - a) * √(Real.log K / (2 * M)) / m) atTop (𝓝 r) := by
      have h := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop two_pos
      simpa using (((h.const_div_atTop (Real.log K)).sqrt.const_mul (b - a)).div_const
        (m : ℝ)).const_sub r
    exact ((h_lim.eventually_const_lt hr).and (eventually_ne_atTop 0)).exists
  have h_conf : c' ≤ 1 - (1 - c) ^ K := by
    refine ENNReal.le_sub_of_add_le_left (hK.trans_le tsub_le_self).ne_top ?_
    exact (add_le_add_left hK.le c').trans_eq (tsub_add_cancel_of_le hc.le)
  have hS₁' (P) (hP : P ∈ S₁) : SigmaFinite P := have := hS₁ P hP; inferInstance
  obtain ⟨E', hE'⟩ := ((hE.guessesBet hS₁ hbd hK0 hM0).mono subset_rfl hc0 h_conf
    hM.le).exists_unitInterval hS₁'
  exact ⟨_, _, E', hE'⟩

end IsGuessingScheme

/-- **Every confidence below `1` is available at every rate below `guessRate Q S₁`.** For a
probability measure `Q`, a set `S₁` of probability measures and a fixed confidence `c` with
`0 < c < 1`, a nonnegative `x` is less than `guessRate Q S₁` exactly when some guessing scheme with
a uniform seed and confidence `c` has a rate larger than `x`. -/
theorem lt_guessRate_iff_of_lt_one [IsProbabilityMeasure Q]
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) (hc0 : c ≠ 0) (hc : c < 1) {x : EReal} (hx : 0 ≤ x) :
    x < guessRate Q S₁ ↔ ∃ (t m : ℕ) (r : ℝ) (E : I × (Fin t → 𝓧) → (Fin m → 𝓧) → ℝ≥0∞),
      IsGuessingScheme volume Q S₁ t m c r E ∧ x < r := by
  refine (lt_guessRate_iff hx).trans ⟨fun ⟨t, m, c₀, r, E, hE, hxr⟩ ↦ ?_,
    fun ⟨t, m, r, E, hE, hxr⟩ ↦ ⟨t, m, c, r, E, hE, hxr⟩⟩
  obtain ⟨r', hxr', hr'⟩ := EReal.lt_iff_exists_real_btwn.1 hxr
  obtain ⟨t', m', E', hE'⟩ := hE.exists_confidence hS₁ hc0 hc (EReal.coe_lt_coe_iff.1 hr')
  exact ⟨t', m', r', E', hE', hxr'⟩

end ProbabilityTheory
