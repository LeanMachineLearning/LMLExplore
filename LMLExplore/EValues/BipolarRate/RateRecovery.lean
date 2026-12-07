/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.AttainsRate
public import LMLExplore.MeasureTheory.Measure.TotalVariation.Separable
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import LMLExplore.EValues.BipolarRate.Semicontinuity
import LMLExplore.EValues.BipolarRate.WeakSemicontinuity
import LMLExplore.MeasureTheory.Integral.BoundedMeasurable
import LMLExplore.MeasureTheory.Measure.ProbabilityMeasure.Separable
import LMLExplore.MeasureTheory.Measure.TotalVariation.Pi

/-!
# Rate recovery for classes separable in total variation or under weak semicontinuity

Let `S₁` be a null of probability measures on a measurable space `𝓧` and `𝒬` a class of
alternatives. Some e-process for the i.i.d. null, in the filtration `Filtration.piLT`, attains the
bipolar rate on `𝒬` (`ProbabilityTheory.AttainsBipolarRate`) exactly when countably many bounded
block bets recover the rate at every probability measure of `𝒬`
(`ProbabilityTheory.exists_attainsBipolarRate_tfae`), the *countable rate recovery* of [Ram26].
LMLExplore proves it for countable classes, and for the classes dominated by an s-finite measure on
a countably generated space. This file proves it in two more cases [Ram26, Proposition 3.25], with
no further condition on the null:

* the class `𝒬` is separable in total variation (`MeasureTheory.IsTVSeparable`), on any measurable
  space;
* on a separable pseudo-metrizable space whose σ-algebra contains the open sets,
  `R ↦ klInf R S₁` is lower semicontinuous for the topology of weak convergence at every
  probability measure of `𝒬`; on such a space with its Borel σ-algebra, this holds at every
  probability measure when the members of the null form a weakly compact set. There the rate is
  `klInf Q S₁`
  (`ProbabilityTheory.bipolarRate_eq_klInf_of_lowerSemicontinuousAt`), so the e-process grows at
  the smallest relative entropy to the null.

## Main statements

* `ProbabilityTheory.exists_isEProcess_attainsBipolarRate_of_isTVSeparable`: one e-process attains
  the rate on every class separable in total variation.
* `ProbabilityTheory.exists_isEProcess_attainsBipolarRate_of_lowerSemicontinuousAt`: the same
  when `R ↦ klInf R S₁` is weakly lower semicontinuous at every alternative.
* `ProbabilityTheory.exists_isEProcess_attainsBipolarRate_of_isCompact`: on a separable
  pseudo-metrizable space with its Borel σ-algebra, the same on every class, for a weakly compact
  null.

## Implementation notes

For a separable class, the expected logarithm of a bounded block bet of `m` observations, divided
by `m`, moves by at most a constant times the total variation distance between two alternatives
(`MeasureTheory.lt_integral_pi_div_of_lt_of_etvDist_lt`). The family is indexed by the
centers of a countable dense set, the radii `1 / (k + 1)` and the rational levels: for each, a bet
whose normalized expected logarithm exceeds the level on the ball, if there is one. The bets that
recover the rate at one alternative come from the countable case on its singleton.

Under weak lower semicontinuity, around each alternative and below each rational level `c` under
`klInf Q S₁`, a box of finitely many bounded continuous functions has `klInf R S₁ > c` on it
(`ProbabilityTheory.exists_forall_lt_klInf_of_lowerSemicontinuousAt`), and the weak topology is
second countable, so countably many boxes of half width cover the alternatives above `c`. The
event that the empirical averages of `n` observations lie in a box has probability at most
`exp (- n c)` under the null, and, by the weak law of large numbers, probability tending to one
under the alternatives of the half box; the bet `1/2 + (1/2) exp (n c) 𝟙_A` of that event grows at
the rate `c` (`ProbabilityTheory.exists_isEVar_exp_and_le_iSup_integral_div`).

The statements and proofs are adapted from `Ramdas2026Complete/Ram2026/Proposition3_25.lean` in the
paper project `RemyDegenne/Ramdas2026Complete` at commit `2f4e03d`, rewritten on the API of
LMLExplore: the conclusions are the e-processes of `ProbabilityTheory.AttainsBipolarRate`, built
by `ProbabilityTheory.exists_isEProcess_attainsBipolarRate_of_le_iSup`, and the weak condition is
assumed on any separable pseudo-metrizable space rather than a Polish one.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology BoundedContinuousFunction

namespace ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {S₁ 𝒬 : Set (Measure 𝓧)}

/-! ### Classes separable in total variation -/

/-- **Rate recovery on a class separable in total variation** [Ram26, Proposition 3.25 (a)]. For a
null `S₁` of probability measures on any measurable space and a class `𝒬` separable in total
variation, some e-process for the i.i.d. null, in the filtration `Filtration.piLT`, attains the
bipolar rate on `𝒬`. -/
theorem exists_isEProcess_attainsBipolarRate_of_isTVSeparable
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) (h𝒬 : IsTVSeparable 𝒬) :
    ∃ E : ℕ → (ℕ → 𝓧) → ℝ≥0∞,
      IsEProcess E (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull S₁) ∧
        AttainsBipolarRate E S₁ 𝒬 := by
  classical
  obtain ⟨D, -, hDc, hdense⟩ := isTVSeparable_iff.1 h𝒬
  have : Countable D := hDc.to_subtype
  -- the bets of `m` observations: bounded measurable `g` with `exp g` an e-variable
  set IsBet : (m : ℕ) → ((Fin m → 𝓧) → ℝ) → Prop := fun m g ↦ Measurable g ∧
    (∃ C, ∀ x, |g x| ≤ C) ∧ IsEVar (fun x ↦ ENNReal.ofReal (Real.exp (g x))) (sampleNull S₁ m)
  -- a bet is good for the center `R`, the radius `1 / (k + 1)` and the level `r` if its
  -- normalized expected logarithm exceeds `r` on the ball
  set Good : D × ℕ × ℚ → (m : ℕ) → ((Fin m → 𝓧) → ℝ) → Prop := fun p m g ↦
    ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q], Q ∈ 𝒬 →
      etvDist Q p.1 < ENNReal.ofReal (1 / (p.2.1 + 1)) →
        (p.2.2 : ℝ) < (∫ x, g x ∂Measure.pi (fun _ : Fin m ↦ Q)) / m
  -- Step 1: for each center, radius and level, a good bet if there is one
  have hex (p : D × ℕ × ℚ) : ∃ (m : ℕ) (g : (Fin m → 𝓧) → ℝ), IsBet m g ∧
      ((∃ (m' : ℕ) (g' : (Fin m' → 𝓧) → ℝ), IsBet m' g' ∧ Good p m' g') → Good p m g) := by
    by_cases h : ∃ (m' : ℕ) (g' : (Fin m' → 𝓧) → ℝ), IsBet m' g' ∧ Good p m' g'
    · obtain ⟨m', g', hb, hg⟩ := h
      exact ⟨m', g', hb, fun _ ↦ hg⟩
    · refine ⟨0, fun _ ↦ 0, ⟨measurable_const, ⟨0, by simp⟩, ?_⟩, fun h' ↦ (h h').elim⟩
      simpa [Pi.one_def] using isEVar_one
        (measure_univ_le_one_of_mem_sampleNull (fun P hP ↦ (hS₁ P hP).measure_univ.le) 0)
  choose m g hb hgood using hex
  refine (exists_isEProcess_attainsBipolarRate_of_le_iSup hS₁ (fun p ↦ (hb p).2.2)
    (fun Q _ _ p ↦ ?_) fun Q _ hQ ↦ le_of_forall_lt_imp_le_of_dense fun x hx ↦ ?_).imp
    fun E ⟨hE, _, _, hatt, _⟩ ↦ ⟨hE, hatt⟩
  · obtain ⟨C, hC⟩ := (hb p).2.1
    exact LMLExplore.integrable_of_abs_le (hb p).1 hC _
  -- Step 2: rational levels `x < r < r'` below the rate at `Q`, and a bet `g₁ j` of `len j`
  -- observations that beats `r'` at `Q`, from the countable class `{Q}`
  obtain ⟨r, hxr, hrΓ⟩ := EReal.exists_rat_btwn_of_lt hx
  obtain ⟨r', hrr', hr'Γ⟩ := EReal.exists_rat_btwn_of_lt hrΓ
  have h13 := (exists_attainsBipolarRate_tfae hS₁ {Q}).out 1 3
  obtain ⟨len, g₁, -, hg₁m, hg₁b, hg₁e, hsup₁⟩ :=
    h13.1 (exists_isEProcess_attainsBipolarRate_of_countable hS₁ (countable_singleton Q))
  rw [← hsup₁ Q rfl, lt_iSup_iff] at hr'Γ
  obtain ⟨j, hj⟩ := hr'Γ
  rw [EReal.coe_lt_coe_iff] at hj
  have hrr'' : (r : ℝ) < r' := by exact_mod_cast hrr'
  -- Step 3: its normalized expected logarithm moves by at most `C` times the distance in total
  -- variation; a radius `1 / (k + 1)` with `C * (2 / (k + 1)) < r' - r`
  obtain ⟨C, hC⟩ := hg₁b j
  set C' := max C 0
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * C' / (r' - r))
  have hk' : C' * (1 / (k + 1) + 1 / (k + 1)) < r' - r := by
    rw [div_lt_iff₀ (sub_pos.2 hrr'')] at hk
    calc C' * (1 / (k + 1) + 1 / (k + 1)) = 2 * C' / (k + 1) := by ring
    _ < r' - r := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [le_max_right C 0]
  obtain ⟨R, hRD, hQR⟩ := hdense Q hQ (ENNReal.ofReal (1 / (k + 1)))
    (ENNReal.ofReal_pos.2 (by positivity))
  -- Step 4: the bet `g₁ j` is good for the center `R`, the radius `1 / (k + 1)` and the level `r`,
  -- so the chosen bet of these parameters beats `r` at `Q`
  have hgood_j : Good (⟨R, hRD⟩, k, r) (len j) (g₁ j) := fun Q' _ _ hQ'R ↦
    lt_integral_pi_div_of_lt_of_etvDist_lt (hg₁m j).aestronglyMeasurable
      (hg₁m j).aestronglyMeasurable (fun x ↦ (hC x).trans (le_max_left _ _)) hQR
      hQ'R hk'.le hj
  have hr := hgood (⟨R, hRD⟩, k, r) ⟨len j, g₁ j, ⟨hg₁m j, hg₁b j, hg₁e j⟩, hgood_j⟩ Q hQ hQR
  exact hxr.le.trans ((EReal.coe_lt_coe_iff.2 hr).le.trans
    (le_iSup_of_le (⟨R, hRD⟩, k, r) le_rfl))

/-! ### Weakly lower semicontinuous smallest relative entropy -/

/-- **Rate recovery under weak lower semicontinuity** [Ram26, Proposition 3.25 (b)]. On a
separable pseudo-metrizable space whose σ-algebra contains the open sets, for a null `S₁` of
probability measures and a class `𝒬` such that `R ↦ klInf R S₁` is lower semicontinuous for the
topology of weak convergence at every probability measure of `𝒬`, some e-process for the i.i.d.
null, in the filtration `Filtration.piLT`, attains the bipolar rate on `𝒬`. -/
theorem exists_isEProcess_attainsBipolarRate_of_lowerSemicontinuousAt [TopologicalSpace 𝓧]
    [TopologicalSpace.PseudoMetrizableSpace 𝓧] [TopologicalSpace.SeparableSpace 𝓧]
    [OpensMeasurableSpace 𝓧] (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    (h𝒬 : ∀ Q : ProbabilityMeasure 𝓧, (Q : Measure 𝓧) ∈ 𝒬 →
      LowerSemicontinuousAt (fun R : ProbabilityMeasure 𝓧 ↦ klInf (R : Measure 𝓧) S₁) Q) :
    ∃ E : ℕ → (ℕ → 𝓧) → ℝ≥0∞,
      IsEProcess E (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull S₁) ∧
        AttainsBipolarRate E S₁ 𝒬 := by
  classical
  -- Step 1: the alternatives above a rational level `c`, a box of bounded continuous functions
  -- around each on which `klInf · S₁ > c`, and countably many of them whose boxes of half width
  -- cover the alternatives above `c`
  set I : ℚ → Set (ProbabilityMeasure 𝓧) := fun c ↦
    {Q | (Q : Measure 𝓧) ∈ 𝒬 ∧ ((c : ℝ) : EReal) < klInf (Q : Measure 𝓧) S₁}
  choose! k f ε hε hbox using fun (c : ℚ) (Q : ProbabilityMeasure 𝓧) (hQ : Q ∈ I c) ↦
    exists_forall_lt_klInf_of_lowerSemicontinuousAt (h𝒬 Q hQ.1) hQ.2
  have hopen (c : ℚ) (Q : ProbabilityMeasure 𝓧) : IsOpen {R : ProbabilityMeasure 𝓧 |
      ∀ i, |∫ x, f c Q i x ∂(R : Measure 𝓧) - ∫ x, f c Q i x ∂(Q : Measure 𝓧)| < ε c Q / 2} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt
      ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction _).sub
        continuous_const).abs continuous_const
  choose T hTI hTc hcover using fun c ↦ TopologicalSpace.countable_cover_nhdsWithin (s := I c)
    fun Q hQ ↦ mem_nhdsWithin_of_mem_nhds ((hopen c Q).mem_nhds fun i ↦ by
      simpa using half_pos (hε c Q hQ))
  have : ∀ c, Countable (T c) := fun c ↦ (hTc c).to_subtype
  -- Step 2: for a level `c` and a center `Q`, the bets `g ⟨c, Q⟩ n` on the event that the
  -- empirical averages of `n + 1` observations lie in the box of `Q`
  choose g hgm hgb hge hg using fun p : (c : ℚ) × T c ↦
    exists_isEVar_exp_and_le_iSup_integral_div (fun i ↦ (f p.1 p.2 i).continuous.measurable)
      (fun i x ↦ by simpa [Real.norm_eq_abs] using (f p.1 p.2 i).norm_coe_le_norm x) hS₁
      (fun R hR hRf ↦ (hbox p.1 p.2 (hTI p.1 p.2.property) ⟨R, hR⟩ hRf).le)
  refine (exists_isEProcess_attainsBipolarRate_of_le_iSup
    (len := fun p : ((c : ℚ) × T c) × ℕ ↦ p.2 + 1) (g := fun p ↦ g p.1 p.2)
    hS₁ (fun p ↦ hge p.1 p.2) (fun Q' _ _ p ↦ ?_)
    fun Q' hQ'P hQ' ↦ ?_).imp fun E ⟨hE, _, _, hatt, _⟩ ↦ ⟨hE, hatt⟩
  · obtain ⟨C, hC⟩ := hgb p.1 p.2
    exact LMLExplore.integrable_of_abs_le (hgm p.1 p.2) hC _
  -- Step 3: at an alternative `Q'`, a rational level `c` below `klInf Q' S₁ = bipolarRate Q' S₁`,
  -- and a center `Q` whose box of half width contains `Q'`
  have hΓ : bipolarRate Q' S₁ = klInf Q' S₁ :=
    bipolarRate_eq_klInf_of_lowerSemicontinuousAt ⟨Q', hQ'P⟩ S₁ hS₁ (h𝒬 ⟨Q', hQ'P⟩ hQ')
  refine le_of_forall_lt_imp_le_of_dense fun x hx ↦ ?_
  rw [hΓ] at hx
  obtain ⟨c, hxc, hc⟩ := EReal.exists_rat_btwn_of_lt hx
  -- `⟨Q', hQ'P⟩ ∈ I c` unfolds to the conjunction `Q' ∈ 𝒬 ∧ c < klInf Q' S₁`
  obtain ⟨Q, hQT, hQ'U⟩ := mem_iUnion₂.1 (hcover c (show ⟨Q', hQ'P⟩ ∈ I c from ⟨hQ', hc⟩))
  -- Step 4: the bets of the center `Q` grow at least at the rate `c` under `Q'`
  exact hxc.le.trans ((hg ⟨c, ⟨Q, hQT⟩⟩ Q' (half_lt_self (hε c Q (hTI c hQT)))
    fun i ↦ (hQ'U i).le).trans (iSup_le fun n ↦ le_iSup_of_le ⟨⟨c, ⟨Q, hQT⟩⟩, n⟩ le_rfl))

/-- **Rate recovery against a weakly compact null** [Ram26, Proposition 3.25 (b)]. On a separable
pseudo-metrizable space with its Borel σ-algebra, if the members of a null `S₁` of probability
measures form a compact set of `ProbabilityMeasure 𝓧`, then for every class `𝒬` some e-process for
the i.i.d. null, in the filtration `Filtration.piLT`, attains the bipolar rate on `𝒬`. -/
theorem exists_isEProcess_attainsBipolarRate_of_isCompact [TopologicalSpace 𝓧]
    [TopologicalSpace.PseudoMetrizableSpace 𝓧] [TopologicalSpace.SeparableSpace 𝓧] [BorelSpace 𝓧]
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    (hcpt : IsCompact {P : ProbabilityMeasure 𝓧 | (P : Measure 𝓧) ∈ S₁}) (𝒬 : Set (Measure 𝓧)) :
    ∃ E : ℕ → (ℕ → 𝓧) → ℝ≥0∞,
      IsEProcess E (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull S₁) ∧
        AttainsBipolarRate E S₁ 𝒬 :=
  exists_isEProcess_attainsBipolarRate_of_lowerSemicontinuousAt hS₁
    fun Q _ ↦ lowerSemicontinuous_klInf_of_isCompact S₁ hS₁ hcpt Q

end ProbabilityTheory
