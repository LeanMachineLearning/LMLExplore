/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.EffectiveSet.Basic
import LMLExplore.Analysis.SpecialFunctions.Log.ENNRealLog
import LMLExplore.MeasureTheory.Integral.EReal
import LMLExplore.Topology.Instances.EReal.Lemmas
import Statlib.EValues.NumeraireExistence

/-!
# The largest e-power along increasing nulls

The largest e-power `maxEPower Q S` decreases when the null `S` grows. For an increasing sequence of
nulls `S n`, with no measurability, topology or domination, it is continuous: the largest e-power of
`⋃ n, S n` is the infimum of those of the `S n`, as soon as a positive multiple of `Q` is in the
effective set of `S 0`, so that the e-variables have bounded means under `Q`. This is the continuity
of a capacity along increasing sets, for the opposite of the largest e-power.

## Main statements

* `ProbabilityTheory.maxEPower_iUnion_eq_iInf`: continuity along increasing nulls.

## Implementation notes

Near-optimal e-variables `E n` of the nulls `S n` have convex combinations `F n` of
`E n, E (n + 1), …` that converge almost surely under `Q`, by a lemma of Komlós type. The limit
inferior of the `F n`, at every point and not only almost surely, is an e-variable of the union by
Fatou's lemma. The expected logarithms pass to the limit for the bounded approximations
`boundedLogUtility` of the logarithm, which are concave, and the bound on the means under `Q` makes
their error uniform.

The hypothesis on `Q` cannot be dropped: on `ℕ`, with `S n` the set of the point masses at
`0, …, n` and `Q` a probability measure that charges every point, the e-variables of `S n` can be
infinite after `n`, so that every `maxEPower Q (S n)` is `⊤`, while those of the union are at most
`1`.

Adapted from `EValuesResearch/ForLMLExplore/EValues/EffectiveSet/IncreasingNull.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, stated there for a probability measure `Q`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 72, *The dual formula for KL_inf with infinitely many constraints*.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The logarithm is above its bounded approximation at level `N` by at most `z / N`. -/
private lemma log_le_boundedLogUtility_add {N : ℝ} (hN : 0 < N) (z : ℝ≥0∞) :
    ENNReal.log z ≤ boundedLogUtility hN z + ((z / ENNReal.ofReal N : ℝ≥0∞) : EReal) := by
  have hN0 : ENNReal.ofReal N ≠ 0 := (ENNReal.ofReal_pos.2 hN).ne'
  rcases eq_or_ne z 0 with rfl | hz0
  · simp
  rcases eq_or_ne z ∞ with rfl | hz
  · rw [ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top, EReal.coe_ennreal_top,
      boundedLogUtility_apply, harmonicTrunc_top, ENNReal.log_ofReal_of_pos hN, EReal.coe_add_top]
    exact le_top
  have hmul : z = harmonicTrunc (ENNReal.ofReal N) z * (1 + z / ENNReal.ofReal N) := by
    have h : 1 + z / ENNReal.ofReal N = z * (z⁻¹ + (ENNReal.ofReal N)⁻¹) := by
      rw [mul_add, ENNReal.mul_inv_cancel hz0 hz, div_eq_mul_inv]
    rw [h, harmonicTrunc, mul_left_comm, ENNReal.inv_mul_cancel (by simp [hz]) (by simp [hz0, hN]),
      mul_one]
  calc ENNReal.log z = boundedLogUtility hN z + ENNReal.log (1 + z / ENNReal.ofReal N) := by
        rw [boundedLogUtility_apply, ← ENNReal.log_mul_add, ← hmul]
    _ ≤ _ := add_le_add le_rfl (ENNReal.log_one_add_le _)

/-- For a function `f` of mean at most `C < ∞`, the expected logarithm is above the mean of the
bounded approximation of the logarithm at level `N` by at most `C / N`. -/
private lemma eintegral_log_le_eintegral_boundedLogUtility_add {Q : Measure Ω}
    [IsFiniteMeasure Q] {f : Ω → ℝ≥0∞} {C : ℝ≥0∞} (hf : Measurable f) (hC : C ≠ ∞)
    (hfC : ∫⁻ ω, f ω ∂Q ≤ C) {N : ℝ} (hN : 0 < N) :
    ∫ᵉ ω, ENNReal.log (f ω) ∂Q ≤
      ∫ᵉ ω, boundedLogUtility hN (f ω) ∂Q + ((C / ENNReal.ofReal N : ℝ≥0∞) : EReal) := by
  have hfin : C / ENNReal.ofReal N ≠ ∞ := ENNReal.div_ne_top hC (ENNReal.ofReal_pos.2 hN).ne'
  have hbound : ∫⁻ ω, f ω / ENNReal.ofReal N ∂Q ≤ C / ENNReal.ofReal N := by
    simp_rw [div_eq_mul_inv]
    rw [lintegral_mul_const _ hf]
    exact mul_le_mul_left hfC _
  calc ∫ᵉ ω, ENNReal.log (f ω) ∂Q
  _ ≤ ∫ᵉ ω, (boundedLogUtility hN (f ω) + ((f ω / ENNReal.ofReal N : ℝ≥0∞) : EReal)) ∂Q :=
    eintegral_mono fun ω ↦ log_le_boundedLogUtility_add hN _
  _ = ∫ᵉ ω, boundedLogUtility hN (f ω) ∂Q +
      ((∫⁻ ω, f ω / ENNReal.ofReal N ∂Q : ℝ≥0∞) : EReal) := by
    refine (eintegral_add (by fun_prop) (by fun_prop) ?_ ?_ ?_).trans
      (by rw [eintegral_coe_ennreal])
    · exact eintegrable_of_ge (b := 0) (fun ω ↦ EReal.coe_ennreal_nonneg _) EReal.zero_ne_bot Q
    · rw [eintegral_coe_ennreal]
      exact .inr (by simpa using ne_top_of_le_ne_top hfin hbound)
    · rw [eintegral_coe_ennreal]
      exact .inr (EReal.coe_ennreal_ne_bot _)
  _ ≤ _ := add_le_add le_rfl (EReal.coe_ennreal_le_coe_ennreal_iff.2 hbound)

/-- **Expected logarithms and convex combinations of the tails of a sequence.** Let `E n` be
functions with values in `[0, ∞]` whose means under a finite measure `Q` are at most `C < ∞` and
whose expected logarithms are at least `a`. If convex combinations `F n` of `E n, E (n + 1), …`
converge almost surely, the expected logarithm of their limit inferior is at least `a`. -/
private lemma le_eintegral_log_liminf_of_mem_convexHull {Q : Measure Ω} [IsFiniteMeasure Q]
    {E F : ℕ → Ω → ℝ≥0∞} {Flim : Ω → ℝ≥0∞} {C : ℝ≥0∞} {a : ℝ} (hE : ∀ n, Measurable (E n))
    (hC : C ≠ ∞) (hEC : ∀ n, ∫⁻ ω, E n ω ∂Q ≤ C)
    (hEa : ∀ n, (a : EReal) ≤ ∫ᵉ ω, ENNReal.log (E n ω) ∂Q) (hF : ∀ n, Measurable (F n))
    (hF_mem : ∀ n, F n ∈ convexHull ℝ≥0∞ (range fun m ↦ E (n + m)))
    (hF_tendsto : ∀ᵐ ω ∂Q, Tendsto (F · ω) atTop (𝓝 (Flim ω))) :
    (a : EReal) ≤ ∫ᵉ ω, ENNReal.log (liminf (fun n ↦ F n ω) atTop) ∂Q := by
  set G : Ω → ℝ≥0∞ := fun ω ↦ liminf (fun n ↦ F n ω) atTop
  -- it is enough to bound the bounded approximations of the logarithm
  have key (N : ℕ) (hN : (0 : ℝ) < N) :
      (a : EReal) - ((C / ENNReal.ofReal N : ℝ≥0∞) : EReal) ≤ ∫ᵉ ω, ENNReal.log (G ω) ∂Q := by
    set U := boundedLogUtility hN
    set u : EReal := (a : EReal) - ((C / ENNReal.ofReal N : ℝ≥0∞) : EReal)
    have hUB (z : ℝ≥0∞) : U z ≤ (Real.log N : EReal) := boundedLogUtility_le hN z
    have hUE (n : ℕ) : u ≤ ∫ᵉ ω, U (E n ω) ∂Q := EReal.sub_le_of_le_add ((hEa n).trans
      (eintegral_log_le_eintegral_boundedLogUtility_add (hE n) hC (hEC n) hN))
    -- the bounded approximations are concave, so the bound passes to convex combinations
    have hUF (n : ℕ) : u ≤ ∫ᵉ ω, U (F n ω) ∂Q := by
      refine (convexHull_min (t := {Z | Measurable Z ∧ u ≤ ∫ᵉ ω, U (Z ω) ∂Q}) ?_
        (convex_eintegral_utility_ge u U.concave U.measurable hUB (EReal.coe_ne_top _))
        (hF_mem n)).2
      rintro _ ⟨m, rfl⟩
      exact ⟨hE _, hUE _⟩
    calc u ≤ limsup (fun n ↦ ∫ᵉ ω, U (F n ω) ∂Q) atTop :=
          le_limsup_of_frequently_le (Eventually.of_forall hUF).frequently (by isBoundedDefault)
      _ ≤ ∫ᵉ ω, limsup (fun n ↦ U (F n ω)) atTop ∂Q := by
          have hb (z : ℝ≥0∞) : (U z).toENNReal ≤ ENNReal.ofReal (Real.log N) := by
            have h : ENNReal.ofReal (Real.log N) = ((Real.log N : ℝ) : EReal).toENNReal := by simp
            rw [h]
            exact EReal.toENNReal_le_toENNReal (hUB z)
          have h_top : ∫⁻ _, ENNReal.ofReal (Real.log N) ∂Q ≠ ∞ := by
            rw [lintegral_const]
            exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
          refine limsup_eintegral_le (g := fun _ ↦ ENNReal.ofReal (Real.log N)) (fun n ↦ ?_)
            (fun n ↦ ae_of_all _ fun ω ↦ hb _) h_top (.inl ?_)
          · have := hF n
            fun_prop
          · refine ne_top_of_le_ne_top
              (b := ((∫⁻ _, ENNReal.ofReal (Real.log N) ∂Q : ℝ≥0∞) : EReal))
              (by rwa [Ne, EReal.coe_ennreal_eq_top_iff])
              (limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n ↦ ?_))
            exact EReal.coe_ennreal_le_coe_ennreal_iff.2 (lintegral_mono fun ω ↦ hb _)
      _ = ∫ᵉ ω, U (G ω) ∂Q := by
          refine eintegral_congr_ae ?_
          filter_upwards [hF_tendsto] with ω hω
          have : G ω = Flim ω := hω.liminf_eq
          rw [this]
          exact ((U.continuous.tendsto _).comp hω).limsup_eq
      _ ≤ ∫ᵉ ω, ENNReal.log (G ω) ∂Q :=
          eintegral_mono fun ω ↦ ENNReal.log_monotone (harmonicTrunc_le_left _ _)
  -- let the level `N` tend to infinity
  have hlim : Tendsto (fun N : ℕ ↦ (a : EReal) - ((C / ENNReal.ofReal N : ℝ≥0∞) : EReal)) atTop
      (𝓝 a) := by
    have h1 : Tendsto (fun N : ℕ ↦ C / ENNReal.ofReal N) atTop (𝓝 0) := by
      simp_rw [ENNReal.ofReal_natCast]
      exact ENNReal.Tendsto.const_div ENNReal.tendsto_nat_nhds_top (.inr hC)
        |>.trans_eq (by simp)
    have h2 : Tendsto (fun N : ℕ ↦ -((C / ENNReal.ofReal N : ℝ≥0∞) : EReal)) atTop (𝓝 0) := by
      simpa using ((continuous_coe_ennreal_ereal.tendsto 0).comp h1).neg
    simpa [sub_eq_add_neg] using EReal.Tendsto.add (tendsto_const_nhds (x := (a : EReal))) h2
      (.inl (EReal.coe_ne_top a)) (.inl (EReal.coe_ne_bot a))
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  exact key N (by exact_mod_cast hN)

/-- **The largest e-power is continuous along increasing nulls**
[EVR26, Note 72, proof of Theorem 3, Step 2]. Let `S n` be an increasing sequence of sets of
measures and `Q` a finite measure such that `c • Q`, for some `c > 0`, is in the effective set of
`S 0`. The largest e-power under `Q` of the union of the `S n` is the infimum of those of the
`S n`. -/
theorem maxEPower_iUnion_eq_iInf {S : ℕ → Set (Measure Ω)} (hS : Monotone S) {Q : Measure Ω}
    [IsFiniteMeasure Q] {c : ℝ≥0∞} (hc : c ≠ 0) (hcQ : c • Q ∈ effectiveSet (S 0)) :
    maxEPower Q (⋃ n, S n) = ⨅ n, maxEPower Q (S n) := by
  refine le_antisymm (le_iInf fun n ↦ maxEPower_anti (subset_iUnion S n))
    (EReal.ge_of_forall_gt_iff_ge.1 fun a ha ↦ ?_)
  -- e-variables of the nulls `S n` with expected logarithms above `a`
  have hEex (n : ℕ) : ∃ E, IsEVar E (S n) ∧ (a : EReal) < ∫ᵉ ω, ENNReal.log (E ω) ∂Q :=
    lt_maxEPower_iff.1 (ha.trans_le (iInf_le _ n))
  choose E hE hEa using hEex
  -- their means under `Q` are bounded
  have hEc (n : ℕ) : ∫⁻ ω, E n ω ∂Q ≤ c⁻¹ := by
    have h := hcQ (E n) ((hE n).anti_set (hS n.zero_le))
    rw [lintegral_smul_measure, smul_eq_mul, mul_comm] at h
    exact ENNReal.le_inv_iff_mul_le.2 h
  -- convex combinations that converge almost everywhere, and their limit inferior
  obtain ⟨F, Flim, hF_mem, -, hF_tendsto⟩ := komlos_ennreal (fun n ↦ (hE n).measurable) Q
  have hF (n : ℕ) : IsEVar (F n) (S n) :=
    convexHull_min (by
      rintro _ ⟨m, rfl⟩
      exact (hE (n + m)).anti_set (hS (Nat.le_add_right n m))) (convex_isEVar (S n)) (hF_mem n)
  have hG_evar : IsEVar (fun ω ↦ liminf (fun n ↦ F n ω) atTop) (⋃ n, S n) := by
    refine ⟨Measurable.liminf fun n ↦ (hF n).measurable, fun P hP ↦ ?_⟩
    obtain ⟨n₀, hn₀⟩ := mem_iUnion.1 hP
    refine (lintegral_liminf_le fun n ↦ (hF n).measurable).trans ?_
    refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
    filter_upwards [eventually_ge_atTop n₀] with n hn
    exact (hF n).lintegral_le_one (hS hn hn₀)
  exact (le_eintegral_log_liminf_of_mem_convexHull (fun n ↦ (hE n).measurable)
    (ENNReal.inv_ne_top.2 hc) hEc (fun n ↦ (hEa n).le) (fun n ↦ (hF n).measurable) hF_mem
    hF_tendsto).trans (hG_evar.eintegral_log_le_maxEPower Q)

end ProbabilityTheory
