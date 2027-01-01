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
LMLExplore proves it for countable classes
(`ProbabilityTheory.exists_isEProcess_attainsBipolarRate_of_countable`). This file proves it in two
more cases [Ram26, Proposition 3.25], with no further condition on the null:

* the class `𝒬` is separable in total variation (`MeasureTheory.IsTVSeparable`), on any measurable
  space; on a countably generated space, the finite measures dominated by an s-finite measure form
  such a class (`MeasureTheory.isTVSeparable_setOf_absolutelyContinuous`);
* on a separable pseudo-metrizable space whose σ-algebra contains the open sets,
  `R ↦ klInf R S₁` is lower semicontinuous for the topology of weak convergence at every
  probability measure of `𝒬`; on such a space with its Borel σ-algebra, this holds at every
  probability measure when the members of the null form a weakly compact set. There the rate is
  `klInf Q S₁`
  (`ProbabilityTheory.bipolarRate_eq_klInf_of_lowerSemicontinuousAt`), so the e-process grows at
  the smallest relative entropy to the null.

## Main statements

* `ProbabilityTheory.exists_iSup_integral_div_eq_bipolarRate_of_isTVSeparable`: countably many
  bounded block bets recover the rate on every class separable in total variation, for a null of
  measures of mass at most one.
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
whose normalized expected logarithm exceeds the level on the ball, if there is one. At one
alternative, a bet that beats a level below the rate is the truncated logarithm of an e-variable
whose expected logarithm beats it
(`ProbabilityTheory.IsEVar.exists_bounded_lt_integral_of_lt_eintegral_log`).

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
by `ProbabilityTheory.exists_isEProcess_attainsBipolarRate_of_le_iSup`, and for a class separable
in total variation also the family of block bets, for a null of measures of mass at most one; the
weak condition is assumed on any separable pseudo-metrizable space rather than a Polish one.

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
null `S₁` of measures of mass at most one on any measurable space and a class `𝒬` separable in
total variation, there are bounded measurable functions `g i` of blocks of `len i ≥ 1`
observations, with `exp (g i)` an e-variable for the `len i`-sample null, such that for every
probability measure `Q ∈ 𝒬` the supremum over `i` of the normalized means
`(∫ g i ∂Q ^ len i) / len i` is the bipolar rate `bipolarRate Q S₁`. -/
theorem exists_iSup_integral_div_eq_bipolarRate_of_isTVSeparable
    (hS₁ : ∀ P ∈ S₁, P Set.univ ≤ 1) (h𝒬 : IsTVSeparable 𝒬) :
    ∃ (len : ℕ → ℕ) (g : (i : ℕ) → (Fin (len i) → 𝓧) → ℝ), (∀ i, 1 ≤ len i) ∧
      (∀ i, Measurable (g i)) ∧ (∀ i, ∃ C, ∀ x, |g i x| ≤ C) ∧
      (∀ i, IsEVar (fun x ↦ ENNReal.ofReal (Real.exp (g i x))) (sampleNull S₁ (len i))) ∧
      ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q], Q ∈ 𝒬 →
        ⨆ i, (((∫ x, g i x ∂Measure.pi (fun _ : Fin (len i) ↦ Q)) / len i : ℝ) : EReal) =
          bipolarRate Q S₁ := by
  -- the centers: a sequence `R` whose range contains a countable subset dense in `𝒬`
  obtain ⟨D, -, hDc, hdense⟩ := isTVSeparable_iff.1 h𝒬
  obtain ⟨R, hR⟩ := countable_iff_exists_subset_range.1 hDc
  -- the bets of `m ≥ 1` observations: bounded measurable `g` with `exp g` an e-variable
  set IsBet : (m : ℕ) → ((Fin m → 𝓧) → ℝ) → Prop := fun m g ↦ 1 ≤ m ∧ Measurable g ∧
    (∃ C, ∀ x, |g x| ≤ C) ∧ IsEVar (fun x ↦ ENNReal.ofReal (Real.exp (g x))) (sampleNull S₁ m)
  -- a bet is good for the center `R j`, the radius `1 / (k + 1)` and the level `r` if its
  -- normalized expected logarithm exceeds `r` on the ball
  set Good : ℕ × ℕ × ℚ → (m : ℕ) → ((Fin m → 𝓧) → ℝ) → Prop := fun p m g ↦
    ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q], Q ∈ 𝒬 →
      etvDist Q (R p.1) < ENNReal.ofReal (1 / (p.2.1 + 1)) →
        (p.2.2 : ℝ) < (∫ x, g x ∂Measure.pi (fun _ : Fin m ↦ Q)) / m
  -- Step 1: for each center, radius and level, a good bet if there is one
  have hex (p : ℕ × ℕ × ℚ) : ∃ (m : ℕ) (g : (Fin m → 𝓧) → ℝ), IsBet m g ∧
      ((∃ (m' : ℕ) (g' : (Fin m' → 𝓧) → ℝ), IsBet m' g' ∧ Good p m' g') → Good p m g) := by
    by_cases h : ∃ (m' : ℕ) (g' : (Fin m' → 𝓧) → ℝ), IsBet m' g' ∧ Good p m' g'
    · obtain ⟨m', g', hb, hg⟩ := h
      exact ⟨m', g', hb, fun _ ↦ hg⟩
    · refine ⟨1, fun _ ↦ 0, ⟨le_rfl, measurable_const, ⟨0, by simp⟩, ?_⟩, fun h' ↦ (h h').elim⟩
      simpa [Pi.one_def] using isEVar_one (measure_univ_le_one_of_mem_sampleNull hS₁ 1)
  choose m g hb hgood using hex
  obtain ⟨e, he⟩ := exists_surjective_nat (ℕ × ℕ × ℚ)
  refine ⟨fun i ↦ m (e i), fun i ↦ g (e i), fun i ↦ (hb _).1, fun i ↦ (hb _).2.1,
    fun i ↦ (hb _).2.2.1, fun i ↦ (hb _).2.2.2, fun Q _ hQ ↦ le_antisymm ?_ ?_⟩
  · -- each normalized mean is at most the rate
    refine iSup_le fun i ↦ integral_div_le_bipolarRate (Nat.one_le_iff_ne_zero.1 (hb _).1) ?_
      (hb _).2.2.2
    obtain ⟨C, hC⟩ := (hb (e i)).2.2.1
    exact LMLExplore.integrable_of_abs_le (hb _).2.1 hC _
  rw [he.iSup_comp fun p ↦
    (((∫ x, g p x ∂Measure.pi (fun _ : Fin (m p) ↦ Q)) / m p : ℝ) : EReal)]
  refine le_of_forall_lt_imp_le_of_dense fun x hx ↦ ?_
  -- Step 2: rational levels `x < r < r'` below the rate at `Q`, and a bounded bet `f` of `n + 1`
  -- observations whose normalized expected logarithm beats `r'` at `Q`
  obtain ⟨r, hxr, hrΓ⟩ := EReal.exists_rat_btwn_of_lt hx
  obtain ⟨r', hrr', hr'Γ⟩ := EReal.exists_rat_btwn_of_lt hrΓ
  obtain ⟨n, E, hE, hEr'⟩ := exists_isEVar_lt_eintegral_of_lt_bipolarRate hr'Γ
  rw [← EReal.coe_natCast, ← EReal.coe_mul] at hEr'
  obtain ⟨N, f, hfm, hfN, hfP, hf⟩ := hE.exists_bounded_lt_integral_of_lt_eintegral_log _
    (measure_univ_le_one_of_mem_sampleNull hS₁ _) hEr'
  have hfr' : (r' : ℝ) < (∫ x, f x ∂Measure.pi (fun _ : Fin (n + 1) ↦ Q)) / (n + 1 : ℕ) := by
    rwa [lt_div_iff₀ (by positivity)]
  have hrr'' : (r : ℝ) < r' := by exact_mod_cast hrr'
  -- Step 3: its normalized expected logarithm moves by at most `N` times the distance in total
  -- variation; a radius `1 / (k + 1)` with `N * (2 / (k + 1)) < r' - r`
  set C' := max N 0
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * C' / (r' - r))
  have hk' : C' * (1 / (k + 1) + 1 / (k + 1)) < r' - r := by
    rw [div_lt_iff₀ (sub_pos.2 hrr'')] at hk
    calc C' * (1 / (k + 1) + 1 / (k + 1)) = 2 * C' / (k + 1) := by ring
    _ < r' - r := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [le_max_right N 0]
  obtain ⟨_, hRD, hQR⟩ := hdense Q hQ (ENNReal.ofReal (1 / (k + 1)))
    (ENNReal.ofReal_pos.2 (by positivity))
  obtain ⟨j, rfl⟩ := hR hRD
  -- Step 4: the bet `f` is good for the center `R j`, the radius `1 / (k + 1)` and the level `r`,
  -- so the chosen bet of these parameters beats `r` at `Q`
  have hgood_f : Good (j, k, r) (n + 1) f := fun Q' _ _ hQ'R ↦
    lt_integral_pi_div_of_lt_of_etvDist_lt hfm.aestronglyMeasurable hfm.aestronglyMeasurable
      (fun x ↦ (hfN x).trans (le_max_left _ _)) hQR hQ'R hk'.le hfr'
  have hr := hgood (j, k, r) ⟨n + 1, f, ⟨Nat.le_add_left 1 n, hfm, ⟨N, hfN⟩,
    ⟨ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hfm), hfP⟩⟩, hgood_f⟩ Q hQ hQR
  exact hxr.le.trans ((EReal.coe_lt_coe_iff.2 hr).le.trans (le_iSup_of_le (j, k, r) le_rfl))

/-- **One e-process at the rate on a class separable in total variation.** For a null `S₁` of
probability measures on any measurable space and a class `𝒬` separable in total variation, some
e-process for the i.i.d. null, in the filtration `Filtration.piLT`, attains the bipolar rate on
`𝒬`. This is [Ram26, Proposition 3.25 (a)] in the form of the first of the equivalent conditions of
`ProbabilityTheory.exists_attainsBipolarRate_tfae`. -/
theorem exists_isEProcess_attainsBipolarRate_of_isTVSeparable
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) (h𝒬 : IsTVSeparable 𝒬) :
    ∃ E : ℕ → (ℕ → 𝓧) → ℝ≥0∞,
      IsEProcess E (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull S₁) ∧
        AttainsBipolarRate E S₁ 𝒬 :=
  ((exists_attainsBipolarRate_tfae hS₁ 𝒬).out 3 1).1
    (exists_iSup_integral_div_eq_bipolarRate_of_isTVSeparable
      (fun P hP ↦ (hS₁ P hP).measure_univ.le) h𝒬)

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
      ((ProbabilityMeasure.continuous_integral _).sub
        continuous_const).abs continuous_const
  choose T hTI hTc hcover using fun c ↦ TopologicalSpace.countable_cover_nhdsWithin (s := I c)
    fun Q hQ ↦ mem_nhdsWithin_of_mem_nhds ((hopen c Q).mem_nhds fun i ↦ by
      simpa using half_pos (hε c Q hQ))
  have : ∀ c, Countable (T c) := fun c ↦ (hTc c).to_subtype
  -- Step 2: for a level `c` and a center `Q`, the bets `g ⟨c, Q⟩ n` on the event that the
  -- empirical averages of `n + 1` observations lie in the box of `Q`
  choose g hgm hgb hge hg using fun p : (c : ℚ) × T c ↦
    exists_isEVar_exp_and_le_iSup_integral_div (fun i ↦ (f p.1 p.2 i).continuous.measurable)
      (fun i x ↦ by simpa [Real.norm_eq_abs] using (f p.1 p.2 i).norm_coe_le_norm x)
      (fun P hP ↦ (hS₁ P hP).measure_univ.le)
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
    bipolarRate_eq_klInf_of_lowerSemicontinuousAt ⟨Q', hQ'P⟩ S₁
      (fun P hP ↦ (hS₁ P hP).measure_univ.le) (h𝒬 ⟨Q', hQ'P⟩ hQ')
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
