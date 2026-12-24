/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Identification.ForcedExploration
public import LMLExplore.Identification.TopTwo.Basic
import LMLExplore.Analysis.Asymptotics.Lemmas
import LMLExplore.Analysis.SpecialFunctions.Pow.Asymptotics
import LMLExplore.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Sufficient exploration of Top Two sampling rules

The analysis of a Top Two sampling rule (`LMLExplore.Identification.TopTwoRule`) needs every arm to
be pulled often enough for the empirical means to converge. A Top Two rule has no forced
exploration: this has to follow from the choices of the leader and of the challenger. For
`β ∈ (0, 1)`, this file proves that every arm is pulled often enough, on *good events* `G T` with
`∑ T, P((G T)ᶜ) < ∞`, under a condition on the leader and the challenger. It verifies this
condition, with linearly many pulls of every arm, for the empirical best leader with a
transportation cost challenger, when the rewards are dominated by an exponential family with
pairwise distinct means.

**The generic argument** [JDBdHK22, Lemma 7]. Suppose that as long as some arm is under-sampled, the
leader or its challenger is, with a probability bounded from below, an arm with at most `δ T` pulls.
Then such arms are played at a linear number of rounds, which is impossible if `δ` is small, since
there are at most about `K δ T` pulls of arms with at most `δ T` pulls. So after `ε T` rounds no
arm is under-sampled. The version for any algorithm is
`Learning.IsAlgEnvSeq.exists_tsum_measure_compl_ne_top_le_pullCount`.

**The empirical best leader and the transportation cost challengers.** Let the rewards be dominated
by members of an exponential family with divergence `d`, with pairwise distinct means `μ`. Suppose
that the arm `a` has less than `c T` pulls, and that the empirical best arm `b` has more than `δ T`.
* The empirical means of the arms with more than `δ T` pulls are close to their means, which are
  distinct, so the transportation cost from `b` to any other such arm is at least `κ δ T` for a
  constant `κ > 0`.
* The cost from `b` to `a` is at most `N_a dbar(μ̂_a, μ̂_b)`, where `dbar` is the divergence
  extended to every level (`MeasureTheory.Measure.expFamilyRate`). Up to a constant factor, this is
  at most `N_a dbar(μ̂_a, μ_a) + N_a`, which is at most `O(log T) + c T` on good events, however far
  the empirical mean of `a` is from `μ_a`.

For `c` small, the challenger of `b` thus has at most `δ T` pulls.

## Main statements

* `TopTwoRule.exists_tsum_measure_compl_ne_top_le_pullCount`: sufficient exploration of any Top Two
  rule whose leader or challenger is a rarely pulled arm as long as some arm is under-sampled
  [JDBdHK22, Lemma 7].
* `TopTwoRule.exists_tsum_measure_compl_ne_top_mul_le_pullCount_ofIndexCost`: the Top Two rules with
  the empirical best leader and a transportation cost challenger pull every arm at least `c T` times
  in the first `ε T` rounds, when the means of the arms are pairwise distinct.

## Implementation notes

In [JDBdHK22, Lemma 7], every arm has at least `√(n / K)` pulls after `n` rounds, from a random
round of finite expectation on. Here the exploration is linear, and it holds on good events, the
form that the sample complexity bounds use (`Identification/TopTwo/SampleComplexity.lean`). The
under-sampled arms are compared with the arms with `δ T` pulls, rather than with a power of the
number of pulls of the under-sampled arms.

The means are pairwise distinct as in [JDBdHK22]. If two arms are tied for the largest mean among
the arms pulled often, the transportation cost between them does not grow, and they can remain the
leader and the challenger for a long time while another arm is under-sampled.

## References

* [JDBdHK22] M. Jourdan, R. Degenne, D. Baudry, R. de Heide and E. Kaufmann, *Top two algorithms
  revisited*, NeurIPS 2022. Lemmas in the numbering of arXiv:2206.05979v2.
-/

public section

open MeasureTheory ProbabilityTheory Learning Finset Real Filter

open scoped ENNReal NNReal Topology

namespace LMLExplore.Identification

namespace TopTwoRule

/-! ### Exploration from the properties of the leader and of the challenger -/

section Generic

variable {α 𝓨 Ω : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α]
  [MeasurableSingletonClass α] [MeasurableSpace 𝓨] {R : TopTwoRule α 𝓨} {β : ℝ}
  {hβ : β ∈ Set.Icc 0 1} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {O : ℕ → Ω → Unit} {A : ℕ → Ω → α} {Y : ℕ → Ω → 𝓨} {env : Environment Unit α 𝓨}

/-- **Sufficient exploration of a Top Two rule** [JDBdHK22, Lemma 7]. Along a run of a Top Two rule
with parameter `β ∈ (0, 1)` against any environment, let `K` be the number of arms, `p > 0` and
`K δ < min (β p) ((1 - β) p²) ε`. Suppose that on events `G T` with `∑ T, P((G T)ᶜ) < ∞`, for all
large `T`, at every round `t < T` at which some arm has less than `m T` pulls, there is an arm `b`
which is the leader with probability at least `p`, and either `b` has at most `δ T` pulls, or some
arm with at most `δ T` pulls is the challenger of `b` with probability at least `p`. Then there are
events `E T` with `∑ T, P((E T)ᶜ) < ∞` on which, for all large `T`, every arm has at least `m T`
pulls at every round `t ∈ [ε T, T]`. -/
theorem exists_tsum_measure_compl_ne_top_le_pullCount
    (h : IsAlgEnvSeq O A Y (R.toAlgorithm hβ) env P) (hβ0 : 0 < β) (hβ1 : β < 1) {p δ ε : ℝ}
    {m : ℕ → ℝ} (hp : 0 < p) (hδ : 0 ≤ δ)
    (hδε : Fintype.card α * δ < min (β * p) ((1 - β) * p ^ 2) * ε) {G : ℕ → Set Ω}
    (hG_sum : ∑' T, P (G T)ᶜ ≠ ∞)
    (hG : ∀ᶠ T : ℕ in atTop, ∀ ω ∈ G T, ∀ t < T, (∃ c, pullCount A c t ω < m T) →
      ∃ b, p ≤ R.leader t (history O A Y t ω) b ∧ (pullCount A b t ω ≤ δ * T ∨
        ∃ i, pullCount A i t ω ≤ δ * T ∧ p ≤ R.challenger t (history O A Y t ω) b i)) :
    ∃ E : ℕ → Set Ω, ∑' T, P (E T)ᶜ ≠ ∞ ∧ ∀ᶠ T : ℕ in atTop, ∀ ω ∈ E T, ∀ t ≤ T, ε * T ≤ t →
      ∀ c, m T ≤ pullCount A c t ω := by
  have hβ1' : 0 < 1 - β := sub_pos.2 hβ1
  refine h.exists_tsum_measure_compl_ne_top_le_pullCount
    (lt_min (by positivity) (by positivity)) hδ hδε hG_sum ?_
  filter_upwards [hG] with T hGT ω hω t ht hc
  have hℓ := (mem_simplex_iff.1 (R.leader_mem_simplex t (history O A Y t ω))).1
  have hC (b : α) := (mem_simplex_iff.1 (R.challenger_mem_simplex t (history O A Y t ω) b)).1
  obtain ⟨b, hpb, hb | ⟨i, hi, hpi⟩⟩ := hGT ω hω t ht hc
  · refine ⟨b, hb, (min_le_left _ _).trans ?_⟩
    rw [measureReal_policy_toAlgorithm_singleton, weights_def]
    exact le_trans (by gcongr) (mul_le_topTwoWeights hβ.2 hℓ (hC · b))
  · refine ⟨i, hi, (min_le_right _ _).trans ?_⟩
    rw [measureReal_policy_toAlgorithm_singleton, weights_def]
    refine le_trans ?_ (mul_mul_le_topTwoWeights (b := b) hβ hℓ (hC · i))
    rw [sq]
    gcongr
    exact hℓ b

end Generic

/-! ### The empirical best leader and the transportation cost challengers -/

section ExpFamily

variable {α 𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {ρ : Measure 𝓧} {T : 𝓧 → ℝ} {μ : α → ℝ}

/-- For pairwise distinct means `μ` of the family, the cost of moving the means of two arms to their
average is bounded from below, uniformly over the pairs of arms and over the means in small
intervals around `μ`. -/
private lemma exists_pos_forall_le_expFamilyPairCost [Finite α] (hT : ∀ c, ¬ T =ᵐ[ρ] fun _ ↦ c)
    (hμ : ∀ c, μ c ∈ ρ.expFamilyMeans T) (hμ_inj : Function.Injective μ) :
    ∃ κ > (0 : ℝ), ∃ r > (0 : ℝ),
      (∀ c, μ c - r ∈ ρ.expFamilyMeans T ∧ μ c + r ∈ ρ.expFamilyMeans T) ∧
      ∀ b j, b ≠ j → ∀ x ∈ Set.Ioo (μ b - r) (μ b + r), ∀ y ∈ Set.Ioo (μ j - r) (μ j + r),
        κ ≤ ρ.expFamilyPairCost T x y 1 1 := by
  -- the cost at the true means is larger than some `κ > 0`
  obtain ⟨κ, hκ_lt, hκ⟩ : ∃ κ : ℝ, (∀ b j, b ≠ j → κ < ρ.expFamilyPairCost T (μ b) (μ j) 1 1) ∧
      0 < κ := by
    refine ((eventually_all.2 fun b ↦ eventually_all.2 fun j ↦ ?_).and
      (self_mem_nhdsWithin (s := Set.Ioi 0))).exists (f := 𝓝[>] (0 : ℝ))
    rcases eq_or_ne b j with rfl | hbj
    · simp
    · filter_upwards [Ioo_mem_nhdsGT (Measure.expFamilyPairCost_pos (hμ b) (hμ j)
        (hμ_inj.ne hbj) one_pos one_pos)] with κ hκ _ using hκ.2
  -- and it stays so in balls around them, by continuity
  have h_cont (b j : α) : ContinuousAt (fun q : ℝ × ℝ ↦ ρ.expFamilyPairCost T q.1 q.2 1 1)
      (μ b, μ j) := by
    have h := (Measure.continuousOn_expFamilyPairCost hT).continuousAt
      (x := ((μ b, μ j), ((1 : ℝ), (1 : ℝ)))) (prod_mem_nhds
        (prod_mem_nhds (Measure.expFamilyMeans_mem_nhds hT (hμ b))
          (Measure.expFamilyMeans_mem_nhds hT (hμ j)))
        (prod_mem_nhds (Ici_mem_nhds one_pos) (Ici_mem_nhds one_pos)))
    exact h.comp (f := fun q : ℝ × ℝ ↦ (q, ((1 : ℝ), (1 : ℝ)))) (by fun_prop)
  have h_mem (c : α) : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      μ c - r ∈ ρ.expFamilyMeans T ∧ μ c + r ∈ ρ.expFamilyMeans T := by
    have h_nhds := Measure.expFamilyMeans_mem_nhds hT (hμ c)
    have h_sub : Tendsto (fun r ↦ μ c - r) (𝓝 0) (𝓝 (μ c)) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    have h_add : Tendsto (fun r ↦ μ c + r) (𝓝 0) (𝓝 (μ c)) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    exact ((h_sub.eventually h_nhds).and (h_add.eventually h_nhds)).filter_mono nhdsWithin_le_nhds
  have h_cost (b j : α) : ∀ᶠ r in 𝓝[>] (0 : ℝ), b ≠ j → ∀ x ∈ Set.Ioo (μ b - r) (μ b + r),
      ∀ y ∈ Set.Ioo (μ j - r) (μ j + r), κ ≤ ρ.expFamilyPairCost T x y 1 1 := by
    by_cases hbj : b = j
    · simp [hbj]
    obtain ⟨r₀, hr₀, h_ball⟩ := Metric.eventually_nhds_iff_ball.1
      ((h_cont b j).eventually (lt_mem_nhds (hκ_lt b j hbj)))
    filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr _ x hx y hy
    refine (h_ball (x, y) ?_).le
    rw [← ball_prod_same, Real.ball_eq_Ioo, Real.ball_eq_Ioo]
    exact ⟨⟨by linarith [hx.1, hr.2], by linarith [hx.2, hr.2]⟩,
      ⟨by linarith [hy.1, hr.2], by linarith [hy.2, hr.2]⟩⟩
  obtain ⟨r, ⟨hr_mem, hr_cost⟩, hr⟩ := (((eventually_all.2 h_mem).and
    (eventually_all.2 fun b ↦ eventually_all.2 (h_cost b))).and
      (self_mem_nhdsWithin (s := Set.Ioi 0))).exists
  exact ⟨κ, hκ, r, hr, hr_mem, hr_cost⟩

/-- The comparison `dbar(x, y) ≤ C dbar(x, μ a) + C` of the extended divergences to two means, with
the same constant for all the arms `a` and all the means `y` in segments `[l b, u b]`. -/
private lemma exists_forall_expFamilyRate_le_mul_add_of_mem_Icc [Finite α]
    (hμ : ∀ c, μ c ∈ ρ.expFamilyMeans T) {l u : α → ℝ} (hl : ∀ c, l c ∈ ρ.expFamilyMeans T)
    (hu : ∀ c, u c ∈ ρ.expFamilyMeans T) :
    ∃ C : ℝ≥0, ∀ a b, ∀ y ∈ Set.Icc (l b) (u b), ∀ x,
      ρ.expFamilyRate T x y ≤ C * ρ.expFamilyRate T x (μ a) + C := by
  have := Fintype.ofFinite α
  choose Cl hCl using fun q : α × α ↦
    Measure.exists_forall_expFamilyRate_le_mul_add (hμ q.1) (hl q.2)
  choose Cu hCu using fun q : α × α ↦
    Measure.exists_forall_expFamilyRate_le_mul_add (hμ q.1) (hu q.2)
  refine ⟨∑ q, (Cl q + Cu q), fun a b y hy x ↦ ?_⟩
  have h_le : Cl (a, b) + Cu (a, b) ≤ ∑ q, (Cl q + Cu q) :=
    single_le_sum (f := fun q ↦ Cl q + Cu q) (fun _ _ ↦ zero_le) (mem_univ (a, b))
  calc ρ.expFamilyRate T x y
  _ ≤ ρ.expFamilyRate T x (l b) + ρ.expFamilyRate T x (u b) :=
    Measure.expFamilyRate_le_add_of_mem_Icc (hl b) (hu b) hy x
  _ ≤ (Cl (a, b) * ρ.expFamilyRate T x (μ a) + Cl (a, b)) +
      (Cu (a, b) * ρ.expFamilyRate T x (μ a) + Cu (a, b)) :=
    add_le_add (hCl (a, b) x) (hCu (a, b) x)
  _ = (Cl (a, b) + Cu (a, b) : ℝ≥0) * ρ.expFamilyRate T x (μ a) +
      (Cl (a, b) + Cu (a, b) : ℝ≥0) := by push_cast; ring
  _ ≤ _ := by gcongr

variable [Fintype α] [DecidableEq α] [Nontrivial α] {mα : MeasurableSpace α}
  {cost : (n : ℕ) → Hist Unit α ℝ n → α → α → ℝ≥0∞} {g : ℕ → ℝ}

/-- **The challenger of a well-sampled leader is not well-sampled, as long as some arm is
under-sampled.** Let `h` be a history in which the arms with more than `v` pulls have empirical
means close to `μ`, and `N_c dbar(μ̂_c, μ c) ≤ s` for every arm `c`. If an arm `a` has less than `u`
pulls, with `C s + C u + (g n)⁺ < κ v`, and the empirical best arm `b` has more than `v`, then the
challenger of `b` has at most `v` pulls. -/
private lemma pullCount'_costChallenger_le {κ r s v u : ℝ} {C : ℝ≥0}
    (hr : ∀ c, μ c - r ∈ ρ.expFamilyMeans T ∧ μ c + r ∈ ρ.expFamilyMeans T)
    (hκ : ∀ b j, b ≠ j → ∀ x ∈ Set.Ioo (μ b - r) (μ b + r), ∀ y ∈ Set.Ioo (μ j - r) (μ j + r),
      κ ≤ ρ.expFamilyPairCost T x y 1 1)
    (hC : ∀ a b, ∀ y ∈ Set.Icc (μ b - r) (μ b + r), ∀ x,
      ρ.expFamilyRate T x y ≤ C * ρ.expFamilyRate T x (μ a) + C)
    (hcost_ge : ∀ n h b, (∀ c, empMean' n h c ≤ empMean' n h b) →
      empMean' n h b ∈ ρ.expFamilyMeans T → ∀ j ≠ b, empMean' n h j ∈ ρ.expFamilyMeans T →
        ENNReal.ofReal (ρ.expFamilyPairCost T (empMean' n h b) (empMean' n h j)
          (pullCount' n h b) (pullCount' n h j)) ≤ cost n h b j)
    (hcost_le : ∀ n h b, (∀ c, empMean' n h c ≤ empMean' n h b) →
      empMean' n h b ∈ ρ.expFamilyMeans T → ∀ j ≠ b, cost n h b j ≤
        pullCount' n h j * ρ.expFamilyRate T (empMean' n h j) (empMean' n h b) +
          ENNReal.ofReal (g n))
    {n : ℕ} {h : Hist Unit α ℝ n} (hv : 0 ≤ v) (hs : 0 ≤ s) (huv : u ≤ v)
    (h_mean : ∀ c, v < pullCount' n h c → empMean' n h c ∈ Set.Ioo (μ c - r) (μ c + r))
    (h_rate : ∀ c, pullCount' n h c * ρ.expFamilyRate T (empMean' n h c) (μ c) ≤ ENNReal.ofReal s)
    (h_small : C * s + C * u + max (g n) 0 < κ * v) {a b : α} (ha : pullCount' n h a < u)
    (hb : ∀ c, empMean' n h c ≤ empMean' n h b) (hvb : v < pullCount' n h b) :
    pullCount' n h (costChallenger (cost n h) b) ≤ v := by
  by_contra! hi
  set i := costChallenger (cost n h) b
  have hib : i ≠ b := costChallenger_ne _ _
  have hab : a ≠ b := by rintro rfl; linarith
  have h_mem {c : α} (hc : v < pullCount' n h c) : empMean' n h c ∈ ρ.expFamilyMeans T :=
    Measure.Icc_subset_expFamilyMeans (hr c).1 (hr c).2 (Set.Ioo_subset_Icc_self (h_mean c hc))
  have hu : 0 ≤ u := (Nat.cast_nonneg _).trans ha.le
  -- the cost of the challenger `i` is at least `κ v`
  have h_lower : κ * v ≤ ρ.expFamilyPairCost T (empMean' n h b) (empMean' n h i)
      (pullCount' n h b) (pullCount' n h i) := by
    calc κ * v
    _ ≤ v * ρ.expFamilyPairCost T (empMean' n h b) (empMean' n h i) 1 1 := by
      rw [mul_comm]
      gcongr
      exact hκ b i hib.symm _ (h_mean b hvb) _ (h_mean i hi)
    _ = ρ.expFamilyPairCost T (empMean' n h b) (empMean' n h i) v v := by
      rw [← Measure.expFamilyPairCost_mul, mul_one]
    _ ≤ _ := Measure.expFamilyPairCost_mono (h_mem hvb) (h_mem hi) hv hv hvb.le hi.le
  -- and the cost of the arm `a` is smaller
  have h_upper : cost n h b a ≤ ENNReal.ofReal (C * s + C * u + max (g n) 0) := by
    calc cost n h b a
    _ ≤ pullCount' n h a * ρ.expFamilyRate T (empMean' n h a) (empMean' n h b) +
        ENNReal.ofReal (g n) := hcost_le n h b hb (h_mem hvb) a hab
    _ ≤ pullCount' n h a * (C * ρ.expFamilyRate T (empMean' n h a) (μ a) + C) +
        ENNReal.ofReal (max (g n) 0) := by
      gcongr
      exacts [hC a b _ (Set.Ioo_subset_Icc_self (h_mean b hvb)) _, le_max_left _ _]
    _ = C * (pullCount' n h a * ρ.expFamilyRate T (empMean' n h a) (μ a)) +
        C * ENNReal.ofReal (pullCount' n h a) + ENNReal.ofReal (max (g n) 0) := by
      rw [ENNReal.ofReal_natCast]
      ring
    _ ≤ C * ENNReal.ofReal s + C * ENNReal.ofReal u + ENNReal.ofReal (max (g n) 0) := by
      gcongr
      exact h_rate a
    _ = _ := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul C.coe_nonneg,
        ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  have h_le := (hcost_ge n h b hb (h_mem hvb) i hib (h_mem hi)).trans
    ((cost_costChallenger_le _ hab).trans h_upper)
  exact absurd ((ENNReal.ofReal_le_ofReal h_lower).trans h_le)
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity) |>.2 h_small).not_ge

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSingletonClass α] {ν : Kernel α ℝ} [IsMarkovKernel ν] {O : ℕ → Ω → Unit}
  {A : ℕ → Ω → α} {Y : ℕ → Ω → ℝ}

omit [Fintype α] [Nontrivial α] in
/-- **The good events of the exploration.** In a run of any algorithm against the stochastic bandit
`Environment.bandit ν`, with rewards dominated by the members of means `μ c` of an exponential
family, there are events `G n` with `∑ n, P((G n)ᶜ) < ∞` on which the arms with more than `δ n`
pulls have empirical means in `(μ c - r, μ c + r)`, and `N_c dbar(μ̂_c, μ c) ≤ h⁻¹(2 log n)` for
every arm `c` at every round `t ≤ n`, with `h(u) = u - log u`. -/
private lemma exists_tsum_measure_compl_ne_top_empMean'_mem_Ioo_and_mul_expFamilyRate_le [Finite α]
    {alg : Algorithm Unit α ℝ} (h : IsAlgEnvSeq O A Y alg (Environment.bandit ν) P)
    (hμ : ∀ c, μ c ∈ ρ.expFamilyMeans T)
    (hν : ∀ c, MGFDominatedOn id (ν c) T (ρ.expFamily T (ρ.natParam T (μ c))) Set.univ)
    {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hr_mem : ∀ c, μ c - r ∈ ρ.expFamilyMeans T ∧ μ c + r ∈ ρ.expFamilyMeans T) :
    ∃ G : ℕ → Set Ω, ∑' n, P (G n)ᶜ ≠ ∞ ∧ ∀ n, ∀ ω ∈ G n, ∀ c, ∀ t ≤ n,
      (δ * n < pullCount' t (history O A Y t ω) c →
        empMean' t (history O A Y t ω) c ∈ Set.Ioo (μ c - r) (μ c + r)) ∧
      pullCount' t (history O A Y t ω) c *
        ρ.expFamilyRate T (empMean' t (history O A Y t ω) c) (μ c) ≤
          ENNReal.ofReal (subLogInv ((1 + 1) * log n)) := by
  have := Fintype.ofFinite α
  have hE₁ := tsum_measure_exists_exists_le_pullCount_and_empMean_notMem_Ioo_ne_top
    (m := fun n ↦ ⌈δ * n⌉₊) h measurable_id (fun c ↦ hν c) hμ (fun c ↦ (hr_mem c).1)
    (fun c ↦ (hr_mem c).2) (fun c ↦ sub_lt_self _ hr) (fun c ↦ lt_add_of_pos_right _ hr)
    (tendsto_natCeil_mul_div_log hδ)
  have hE₂ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (tsum_measure_exists_mem_exists_subLogInv_le_pullCount_mul_expFamilyRate_le h univ
      (fun c _ ↦ hμ c) (fun c _ ↦ hν c) one_pos)
  -- the good events are those on which none of these deviations occurs
  refine ⟨fun n ↦ {ω | ∀ c, ∀ t ≤ n, _}, ne_top_of_le_ne_top (tsum_measure_union_ne_top hE₁ hE₂)
    (tsum_le_tsum fun n ↦ measure_mono fun ω hω ↦ ?_), fun n ω hω ↦ hω⟩
  simp only [← pullCount_eq_pullCount' (O := O) (R' := Y), ← empMean_eq_empMean' (O := O),
    Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hω
  obtain ⟨c, t, ht, hω⟩ := hω
  rcases not_and_or.1 hω with hω | hω
  · obtain ⟨hc, h_notMem⟩ := Classical.not_imp.1 hω
    exact Or.inl ⟨c, t, Nat.ceil_le.2 hc.le, h_notMem⟩
  · exact Or.inr ⟨c, mem_univ c, t, ht, (not_le.1 hω).le⟩

variable {β : ℝ} {hβ : β ∈ Set.Icc 0 1}
  {hidx : ∀ n b, Measurable fun h : Hist Unit α ℝ n ↦ empMean' n h b}
  {hcost : ∀ n b j, Measurable fun h ↦ cost n h b j}

/-- **Sufficient exploration of the empirical best leader with a transportation cost challenger.**
In a run of the rule against the stochastic bandit `Environment.bandit ν`, let the rewards of each
arm `c` be dominated on `Set.univ` by the member of mean `μ c` of a nondegenerate exponential family
`(ρ, T)` with extended divergence `dbar`, with pairwise distinct means `μ c`, and let `β ∈ (0, 1)`.
Let the leader be the empirical best arm and let the challenger of the leader `b` minimize a cost
over the arms `j ≠ b`. For every history whose empirical means are largest at `b` and in the family
at `b`, let the cost of `j` be at least the transportation cost `W(b, j)` if the empirical mean of
`j` is in the family, and at most `N_j dbar(μ̂_j, μ̂_b) + g n` in every case, with `g n ≤ ε n`
eventually for every `ε > 0`. Then for every `ε > 0` there are `c > 0` and events `E T` with
`∑ T, P((E T)ᶜ) < ∞` on which, for all large `T`, every arm has at least `c T` pulls at every round
`t ∈ [ε T, T]`. -/
theorem exists_tsum_measure_compl_ne_top_mul_le_pullCount_ofIndexCost
    (hT : ∀ c, ¬ T =ᵐ[ρ] fun _ ↦ c) (hμ : ∀ c, μ c ∈ ρ.expFamilyMeans T)
    (hμ_inj : Function.Injective μ)
    (hν : ∀ c, MGFDominatedOn id (ν c) T (ρ.expFamily T (ρ.natParam T (μ c))) Set.univ)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hg : ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, g n ≤ ε * n)
    (hcost_ge : ∀ n h b, (∀ c, empMean' n h c ≤ empMean' n h b) →
      empMean' n h b ∈ ρ.expFamilyMeans T → ∀ j ≠ b, empMean' n h j ∈ ρ.expFamilyMeans T →
        ENNReal.ofReal (ρ.expFamilyPairCost T (empMean' n h b) (empMean' n h j)
          (pullCount' n h b) (pullCount' n h j)) ≤ cost n h b j)
    (hcost_le : ∀ n h b, (∀ c, empMean' n h c ≤ empMean' n h b) →
      empMean' n h b ∈ ρ.expFamilyMeans T → ∀ j ≠ b, cost n h b j ≤
        pullCount' n h j * ρ.expFamilyRate T (empMean' n h j) (empMean' n h b) +
          ENNReal.ofReal (g n))
    (h : IsAlgEnvSeq O A Y ((ofIndexCost empMean' cost hidx hcost).toAlgorithm hβ)
      (Environment.bandit ν) P)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c > (0 : ℝ), ∃ E : ℕ → Set Ω, ∑' T, P (E T)ᶜ ≠ ∞ ∧ ∀ᶠ T : ℕ in atTop, ∀ ω ∈ E T, ∀ t ≤ T,
      ε * T ≤ t → ∀ a, c * T ≤ pullCount A a t ω := by
  -- Step 1: the constants.
  obtain ⟨κ, hκ, r, hr, hr_mem, hr_cost⟩ := exists_pos_forall_le_expFamilyPairCost hT hμ hμ_inj
  obtain ⟨C, hC⟩ := exists_forall_expFamilyRate_le_mul_add_of_mem_Icc hμ (fun c ↦ (hr_mem c).1)
    (fun c ↦ (hr_mem c).2)
  have hK : (0 : ℝ) < Fintype.card α := Nat.cast_pos.2 Fintype.card_pos
  have hβ1' : 0 < 1 - β := sub_pos.2 hβ1
  set q := min (β * 1) ((1 - β) * 1 ^ 2)
  have hq : 0 < q := lt_min (by positivity) (by positivity)
  set δ := q * ε / (2 * Fintype.card α)
  have hδ : 0 < δ := by positivity
  have hδε : Fintype.card α * δ < q * ε := by
    have : Fintype.card α * δ = q * ε / 2 := by simp only [δ]; field_simp
    linarith [mul_pos hq hε]
  set θ := κ * δ / 4
  have hθ : 0 < θ := by positivity
  set η := θ / (C + 1)
  have hη : 0 < η := by positivity
  have hCη : C * η ≤ θ := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  -- Step 2: on the good events, as long as an arm is under-sampled, the leader or its challenger
  -- has at most `δ T` pulls.
  obtain ⟨G, hG_sum, hG⟩ :=
    exists_tsum_measure_compl_ne_top_empMean'_mem_Ioo_and_mul_expFamilyRate_le h hμ hν hr hδ hr_mem
  refine ⟨min δ η, lt_min hδ hη, exists_tsum_measure_compl_ne_top_le_pullCount h hβ0 hβ1 one_pos
    hδ.le hδε hG_sum ?_⟩
  have h_log : (fun T : ℕ ↦ subLogInv ((1 + 1) * log T)) =o[atTop] fun T : ℕ ↦ (T : ℝ) :=
    ((isBigO_subLogInv_mul_log _).trans_isLittleO isLittleO_log_natCast_sqrt_natCast).trans
      isLittleO_sqrt_natCast_natCast
  filter_upwards [eventually_gt_atTop 0, h_log.bound hη,
    Asymptotics.eventually_forall_le_le_mul hθ (hg _ hθ)] with T hT0 hsT hgT ω hω t ht ⟨a, ha⟩
  have hT0' : (0 : ℝ) < T := Nat.cast_pos.2 hT0
  rw [norm_of_nonneg (subLogInv_pos _).le, norm_of_nonneg hT0'.le] at hsT
  simp only [pullCount_eq_pullCount' (O := O) (R' := Y)] at ha ⊢
  set hist := history O A Y t ω
  set b := argmax (empMean' t hist)
  have hb (c : α) : empMean' t hist c ≤ empMean' t hist b := isMaxOn_univ_iff.1 (isMaxOn_argmax _) c
  refine ⟨b, by simp [b], ?_⟩
  rcases le_or_gt (pullCount' t hist b : ℝ) (δ * T) with hbT | hbT
  · exact Or.inl hbT
  refine Or.inr ⟨costChallenger (cost t hist) b, ?_, by simp⟩
  refine pullCount'_costChallenger_le hr_mem hr_cost hC hcost_ge hcost_le (by positivity)
    (subLogInv_pos ((1 + 1) * log T)).le (by gcongr; exact min_le_left _ _)
    (fun c ↦ (hG T ω hω c t ht.le).1) (fun c ↦ (hG T ω hω c t ht.le).2) ?_ ha hb hbT
  -- each of the three terms is at most a quarter of `κ δ T`
  have h_bound {x : ℝ} (hx : x ≤ η * T) : C * x ≤ θ * T :=
    (mul_le_mul_of_nonneg_left hx C.coe_nonneg).trans (by rw [← mul_assoc]; gcongr)
  have h₁ := h_bound hsT
  have h₂ : C * (min δ η * T) ≤ θ * T := h_bound (by gcongr; exact min_le_right _ _)
  have h₃ : max (g t) 0 ≤ θ * T := max_le (hgT t ht.le) (by positivity)
  have h₄ : κ * (δ * T) = 4 * (θ * T) := by simp only [θ]; ring
  linarith [mul_pos hθ hT0']

end ExpFamily

end TopTwoRule

end LMLExplore.Identification
