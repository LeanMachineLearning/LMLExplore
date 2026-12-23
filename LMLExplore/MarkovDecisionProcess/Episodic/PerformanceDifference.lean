/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.MarkovDecisionProcess.Episodic.Occupancy

/-!
# The extended value-difference identity in an episodic MDP

Let `M : EpisodicMDP 𝓢 𝓐` be an episodic MDP with bounded rewards, `π : ℕ → Kernel 𝓢 𝓐` a Markov
policy, `μ` a probability measure on the states, `H` a horizon, and write `μ_h` and `d^π_h` for
the state marginals and the occupancy measures of `π` from `μ`. Let `V̂_h` and `Q̂_h` be bounded
measurable estimates of the values and action values. The value of `π` and the integral of `V̂_0`
differ by two sums along the episodes of `π` and a terminal term
(`Learning.MDP.Episodic.EpisodicMDP.integral_sub_integral_value`):

`∫ V̂_0 dμ - ∫ V^π_0 dμ = ∑_{h < H} ∫ (V̂_h s - ∫ Q̂_h (s, a) dπ_h(a | s)) dμ_h
  + ∑_{h < H} ∫ (Q̂_h - r_h - P_h V̂_{h+1}) dd^π_h + ∫ V̂_H dμ_H`.

The first sum measures how far `V̂` is from the averages of `Q̂` under `π`, the second sum is
made of the Bellman errors of `Q̂` with respect to `V̂`. This identity is the starting point of the
analyses of planning with estimated models, of optimistic exploration and of pessimistic offline
learning. It specializes to:
* **the extended value-difference identity** [JYW21, Lemma A.1]: for `V̂_h s = ∫ Q̂_h (s, a)
  dπ'_h(a | s)` with a second Markov policy `π'` and `Q̂_H = 0`, the first sum is the
  policy-mismatch term `∑_h ∫ (∫ Q̂_h (s, ·) dπ'_h s - ∫ Q̂_h (s, ·) dπ_h s) dμ_h`;
* **the performance difference lemma**, the episodic form of [AJKS, Lemma 1.16]: for
  `V̂ = V^π'` and `Q̂ = Q^π'`, the Bellman errors vanish and `∫ V^π_0 dμ - ∫ V^π'_0 dμ` is the sum
  over the steps of the integrals of the advantages `Q^π'_h (s, a) - V^π'_h s` against `d^π_h`;
* **the optimistic decomposition**: if `V̂_H = 0`, `V̂_h s ≤ ∫ Q̂_h (s, a) dπ_h(a | s)` and
  `Q̂_h ≤ r_h + b_h + P̂_h V̂_{h+1}` for bonuses `b_h` and estimated transition kernels `P̂_h`,
  then `∫ V̂_0 dμ - ∫ V^π_0 dμ ≤ ∑_h ∫ (b_h + P̂_h V̂_{h+1} - P_h V̂_{h+1}) dd^π_h`.

[JYW21, Lemma A.1] is stated for an initial state `s`; here the initial state has an arbitrary
law `μ`, the state and action spaces are general measurable spaces, and the expectations along
the episodes of `π` are integrals against its occupancy measures. Along every run of `π` in the
augmented MDP, these integrals are the expectations of the corresponding sums
(`Learning.MDP.Episodic.EpisodicMDP.integral_sum_eq_sum_integral_occupancy`). The discounted form
of the extended value-difference identity is `Learning.MDP.integral_integral_sub_integral_value`.

## Main statements

* `Learning.MDP.Episodic.EpisodicMDP.integral_sub_integral_value`: the value difference for
  arbitrary bounded measurable estimates `V̂` and `Q̂`.
* `Learning.MDP.Episodic.EpisodicMDP.integral_integral_sub_integral_value`: the extended
  value-difference identity [JYW21, Lemma A.1].
* `Learning.MDP.Episodic.EpisodicMDP.integral_value_sub_integral_value`: the episodic performance
  difference lemma.
* `Learning.MDP.Episodic.EpisodicMDP.integral_sub_integral_value_le`: the optimistic
  decomposition.

## References

* [Y. Jin, Z. Yang and Z. Wang, *Is pessimism provably efficient for offline RL?*, ICML 2021,
  arXiv:2012.15085][JYW21], Lemma A.1
* [A. Agarwal, N. Jiang, S. M. Kakade and W. Sun, *Reinforcement Learning: Theory and
  Algorithms*, 2022][AJKS], Lemma 1.16
-/

public section

open MeasureTheory ProbabilityTheory Learning Finset LMLExplore

namespace Learning.MDP.Episodic.EpisodicMDP

variable {𝓢 𝓐 : Type*} {m𝓢 : MeasurableSpace 𝓢} {m𝓐 : MeasurableSpace 𝓐}
  {M : EpisodicMDP 𝓢 𝓐} {π : ℕ → Kernel 𝓢 𝓐} [∀ h, IsMarkovKernel (π h)] {μ : Measure 𝓢}
  [IsProbabilityMeasure μ] {H : ℕ} {C B B' : ℝ} {V : ℕ → 𝓢 → ℝ} {Q : ℕ → 𝓢 → 𝓐 → ℝ}

/-- **Value difference along the occupancy measures**: for rewards in `[-C, C]`, a Markov policy
`π` and an initial probability measure `μ`, let `V h` and `Q h` be measurable estimates of the
values and the action values, bounded up to the horizon `H`. Then `∫ V 0 dμ - ∫ V^π_0 dμ` is the
sum of
* the mismatch terms `∫ (V h s - ∫ Q h s a dπ_h(a | s)) dμ_h` for `h < H`, against the laws `μ_h`
  of the state;
* the Bellman errors `∫ (Q h - r_h - ∫ V (h + 1) dP_h) dd^π_h` for `h < H`, against the occupancy
  measures `d^π_h`;
* the terminal term `∫ V H dμ_H`. -/
theorem integral_sub_integral_value (hM : M.RewardsIn (Set.Icc (-C) C))
    (hV : ∀ h ≤ H, Measurable (V h)) (hVB : ∀ h ≤ H, ∀ s, |V h s| ≤ B)
    (hQ : ∀ h < H, Measurable fun p : 𝓢 × 𝓐 ↦ Q h p.1 p.2)
    (hQB : ∀ h < H, ∀ s a, |Q h s a| ≤ B') :
    ∫ s, V 0 s ∂μ - ∫ s, M.value H π 0 s ∂μ =
      ∑ h ∈ range H, ∫ s, (V h s - ∫ a, Q h s a ∂(π h s)) ∂(stateMarginal M.trans π μ h) +
        ∑ h ∈ range H, ∫ p, (Q h p.1 p.2 - M.meanReward h p.1 p.2 -
          ∫ s', V (h + 1) s' ∂(M.trans h p)) ∂(M.occupancy π μ h) +
        ∫ s, V H s ∂(stateMarginal M.trans π μ H) := by
  -- extend `V` by zero beyond the horizon, to apply the telescoping identity
  set W : ℕ → 𝓢 → ℝ := fun h ↦ if h ≤ H then V h else 0
  have hWV {h : ℕ} (hh : h ≤ H) : W h = V h := by simp [W, hh]
  have hWm (h : ℕ) : Measurable (W h) := by
    by_cases hh : h ≤ H
    · exact hWV hh ▸ hV h hh
    · simp only [W, hh, ↓reduceIte]
      exact measurable_const
  have hWB (h : ℕ) (s : 𝓢) : |W h s| ≤ |B| := by
    by_cases hh : h ≤ H
    · exact hWV hh ▸ (hVB h hh s).trans (le_abs_self B)
    · simp [W, hh]
  have htel := integral_eq_sum_integral_occupancy_add (M := M) (π := π) (μ := μ) hWm hWB H
  rw [hWV le_rfl, hWV (Nat.zero_le H)] at htel
  rw [htel, integral_value_eq_sum_integral_occupancy hM H, add_sub_right_comm,
    ← sum_sub_distrib, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun h hh ↦ ?_
  have hh : h < H := mem_range.1 hh
  -- all the integrands are bounded and measurable
  have iQ : Integrable (fun p : 𝓢 × 𝓐 ↦ Q h p.1 p.2) (M.occupancy π μ h) :=
    integrable_of_abs_le (hQ h hh) (fun p ↦ hQB h hh p.1 p.2) _
  rw [hWV hh.le, hWV (h := h + 1) hh, integral_sub_integral_stateMarginal
    (integrable_of_abs_le (hV h hh.le) (hVB h hh.le) _) iQ]
  have iV : Integrable (fun p : 𝓢 × 𝓐 ↦ V h p.1) (M.occupancy π μ h) :=
    integrable_of_abs_le ((hV h hh.le).comp measurable_fst) (fun p ↦ hVB h hh.le p.1) _
  have iPV : Integrable (fun p ↦ ∫ s', V (h + 1) s' ∂(M.trans h p)) (M.occupancy π μ h) :=
    integrable_integral_kernel_of_abs_le (hV (h + 1) hh) (hVB (h + 1) hh) _ _
  have ir : Integrable (fun p : 𝓢 × 𝓐 ↦ M.meanReward h p.1 p.2) (M.occupancy π μ h) :=
    integrable_meanReward hM h
  have iQr : Integrable (fun p : 𝓢 × 𝓐 ↦ Q h p.1 p.2 - M.meanReward h p.1 p.2)
      (M.occupancy π μ h) :=
    iQ.sub ir
  rw [integral_sub iV iPV, integral_sub iV iQ, integral_sub iQr iPV, integral_sub iQ ir]
  ring

/-- The values `V h s = ∫ Q h s a dπ'_h(a | s)` induced by measurable action values `Q h` before
the horizon `H`, with `V H = 0`, are measurable up to the horizon. -/
theorem measurable_of_eq_integral {π' : ℕ → Kernel 𝓢 𝓐} [∀ h, IsSFiniteKernel (π' h)]
    (hQ : ∀ h < H, Measurable fun p : 𝓢 × 𝓐 ↦ Q h p.1 p.2) (hVH : ∀ s, V H s = 0)
    (hVQ : ∀ h < H, ∀ s, V h s = ∫ a, Q h s a ∂(π' h s)) {h : ℕ} (hh : h ≤ H) :
    Measurable (V h) := by
  obtain hh | rfl := hh.lt_or_eq
  · rw [funext (hVQ h hh)]
    exact ((hQ h hh).stronglyMeasurable.integral_kernel_prod_right' (κ := π' h)).measurable
  · rw [funext hVH]
    exact measurable_const

/-- The values `V h s = ∫ Q h s a dπ'_h(a | s)` induced by action values `Q h` bounded by `B` in
absolute value before the horizon `H`, with `V H = 0`, are bounded by `|B|` in absolute value up
to the horizon. -/
theorem abs_le_abs_of_eq_integral {π' : ℕ → Kernel 𝓢 𝓐} [∀ h, IsMarkovKernel (π' h)]
    (hQB : ∀ h < H, ∀ s a, |Q h s a| ≤ B) (hVH : ∀ s, V H s = 0)
    (hVQ : ∀ h < H, ∀ s, V h s = ∫ a, Q h s a ∂(π' h s)) {h : ℕ} (hh : h ≤ H) (s : 𝓢) :
    |V h s| ≤ |B| := by
  obtain hh | rfl := hh.lt_or_eq
  · rw [hVQ h hh]
    exact abs_integral_le_of_abs_le fun a ↦ (hQB h hh s a).trans (le_abs_self B)
  · simp [hVH]

/-- **Extended value-difference identity** [JYW21, Lemma A.1]: for rewards in `[-C, C]`, Markov
policies `π` and `π'` and an initial probability measure `μ`, let `Q h` be measurable estimates of
the action values, bounded before the horizon `H`, with `Q H = 0`, and let
`V̂_h s = ∫ Q h s a dπ'_h(a | s)`. Then `∫ V̂_0 dμ - ∫ V^π_0 dμ` is the sum of
* the policy-mismatch terms `∫ (∫ Q h s a dπ'_h(a | s) - ∫ Q h s a dπ_h(a | s)) dμ_h` for
  `h < H`, against the laws `μ_h` of the state under `π`;
* the Bellman errors `∫ (Q h - r_h - P_h V̂_{h+1}) dd^π_h` for `h < H`, against the occupancy
  measures `d^π_h` of `π`. -/
theorem integral_integral_sub_integral_value (hM : M.RewardsIn (Set.Icc (-C) C))
    {π' : ℕ → Kernel 𝓢 𝓐} [∀ h, IsMarkovKernel (π' h)]
    (hQ : ∀ h < H, Measurable fun p : 𝓢 × 𝓐 ↦ Q h p.1 p.2)
    (hQB : ∀ h < H, ∀ s a, |Q h s a| ≤ B) (hQH : ∀ s a, Q H s a = 0) :
    ∫ s, ∫ a, Q 0 s a ∂(π' 0 s) ∂μ - ∫ s, M.value H π 0 s ∂μ =
      ∑ h ∈ range H, ∫ s, (∫ a, Q h s a ∂(π' h s) - ∫ a, Q h s a ∂(π h s))
          ∂(stateMarginal M.trans π μ h) +
        ∑ h ∈ range H, ∫ p, (Q h p.1 p.2 - M.meanReward h p.1 p.2 -
          ∫ s', ∫ a, Q (h + 1) s' a ∂(π' (h + 1) s') ∂(M.trans h p)) ∂(M.occupancy π μ h) := by
  have hVH (s : 𝓢) : ∫ a, Q H s a ∂(π' H s) = 0 := by simp [hQH]
  have hVQ (h : ℕ) (_ : h < H) (s : 𝓢) : ∫ a, Q h s a ∂(π' h s) = ∫ a, Q h s a ∂(π' h s) := rfl
  simpa [hQH] using integral_sub_integral_value (V := fun h s ↦ ∫ a, Q h s a ∂(π' h s)) (μ := μ)
    (π := π) hM (fun _ ↦ measurable_of_eq_integral hQ hVH hVQ)
    (fun _ ↦ abs_le_abs_of_eq_integral hQB hVH hVQ) hQ hQB

/-- **Performance difference lemma**, the episodic form of [AJKS, Lemma 1.16]: for rewards in
`[-C, C]`, Markov policies `π` and `π'` and an initial probability measure `μ`, the value of `π`
exceeds the value of `π'` by the sum over the steps `h < H` of the integrals of the advantages
`Q^π'_h (s, a) - V^π'_h s` of `π'` against the occupancy measures `d^π_h` of `π`. -/
theorem integral_value_sub_integral_value (hM : M.RewardsIn (Set.Icc (-C) C))
    (π' : ℕ → Kernel 𝓢 𝓐) [∀ h, IsMarkovKernel (π' h)] :
    ∫ s, M.value H π 0 s ∂μ - ∫ s, M.value H π' 0 s ∂μ =
      ∑ h ∈ range H, ∫ p, (M.qValue H π' h p.1 p.2 - M.value H π' h p.1)
        ∂(M.occupancy π μ h) := by
  have h := integral_sub_integral_value (V := M.value H π') (Q := M.qValue H π') (μ := μ)
    (π := π) hM (fun h _ ↦ measurable_value h) (fun h _ ↦ abs_value_le_mul_abs hM h)
    (fun h _ ↦ measurable_qValue h) (fun _ hh ↦ abs_qValue_le_mul_abs hM hh)
  -- the Bellman errors of `Q^π'` with respect to `V^π'` vanish
  have h_bellman (h : ℕ) (p : 𝓢 × 𝓐) : M.qValue H π' h p.1 p.2 - M.meanReward h p.1 p.2 -
      ∫ s', M.value H π' (h + 1) s' ∂(M.trans h p) = 0 := by
    simp [qValue_def]
  simp only [h_bellman, integral_zero, sum_const_zero, add_zero, value_self] at h
  rw [← neg_sub, h, ← sum_neg_distrib]
  refine sum_congr rfl fun k hk ↦ ?_
  have hk : k < H := mem_range.1 hk
  rw [integral_sub_integral_stateMarginal (integrable_value hM k) (integrable_of_abs_le
    (measurable_qValue k) (fun p ↦ abs_qValue_le_mul_abs hM hk p.1 p.2) _), ← integral_neg]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  dsimp only
  ring

/-- **Optimistic decomposition**: for rewards in `[-C, C]`, a Markov policy `π` and an initial
probability measure `μ`, let `V h` and `Q h` be measurable estimates of the values and the action
values, bounded up to the horizon `H`, with `V H = 0`. Let `P' h` be Markov kernels (estimated
transition kernels) and `b h` bounded measurable bonuses. If, before the horizon,
* `V h s ≤ ∫ Q h s a dπ_h(a | s)`, and
* `Q h s a ≤ r_h (s, a) + b h s a + ∫ V (h + 1) dP' h (s, a)`,

then `∫ V 0 dμ - ∫ V^π_0 dμ` is at most the sum over the steps `h < H` of the integrals of
`b h + ∫ V (h + 1) dP' h - ∫ V (h + 1) dP_h` against the occupancy measures `d^π_h` of `π`. -/
theorem integral_sub_integral_value_le (hM : M.RewardsIn (Set.Icc (-C) C))
    (hV : ∀ h ≤ H, Measurable (V h)) (hVB : ∀ h ≤ H, ∀ s, |V h s| ≤ B) (hVH : ∀ s, V H s = 0)
    (hQ : ∀ h < H, Measurable fun p : 𝓢 × 𝓐 ↦ Q h p.1 p.2)
    (hQB : ∀ h < H, ∀ s a, |Q h s a| ≤ B') {P' : ℕ → Kernel (𝓢 × 𝓐) 𝓢}
    [∀ h, IsMarkovKernel (P' h)] {b : ℕ → 𝓢 → 𝓐 → ℝ} {B'' : ℝ}
    (hb : ∀ h < H, Measurable fun p : 𝓢 × 𝓐 ↦ b h p.1 p.2)
    (hbB : ∀ h < H, ∀ s a, |b h s a| ≤ B'')
    (hVQ : ∀ h < H, ∀ s, V h s ≤ ∫ a, Q h s a ∂(π h s))
    (hQV : ∀ h < H, ∀ s a,
      Q h s a ≤ M.meanReward h s a + b h s a + ∫ s', V (h + 1) s' ∂(P' h (s, a))) :
    ∫ s, V 0 s ∂μ - ∫ s, M.value H π 0 s ∂μ ≤
      ∑ h ∈ range H, ∫ p, (b h p.1 p.2 + ∫ s', V (h + 1) s' ∂(P' h p) -
        ∫ s', V (h + 1) s' ∂(M.trans h p)) ∂(M.occupancy π μ h) := by
  have hVi (h : ℕ) (hh : h ≤ H) (ν : Measure 𝓢) [IsFiniteMeasure ν] : Integrable (V h) ν :=
    integrable_of_abs_le (hV h hh) (hVB h hh) ν
  have hc (h : ℕ) (hh : h < H) (ν : Measure (𝓢 × 𝓐)) [IsFiniteMeasure ν] :
      Integrable (fun p : 𝓢 × 𝓐 ↦ b h p.1 p.2 + ∫ s', V (h + 1) s' ∂(P' h p) -
        ∫ s', V (h + 1) s' ∂(M.trans h p)) ν :=
    have hPV (κ : Kernel (𝓢 × 𝓐) 𝓢) [IsMarkovKernel κ] :=
      integrable_integral_kernel_of_abs_le (hV (h + 1) hh) (hVB (h + 1) hh) κ ν
    ((integrable_of_abs_le (hb h hh) (fun p ↦ hbB h hh p.1 p.2) ν).add (hPV (P' h))).sub
      (hPV (M.trans h))
  rw [← integral_sub (hVi 0 H.zero_le μ) (integrable_value hM 0)]
  -- the gap between `V` and the values of `π` satisfies a backward recursion with factor `1`
  have h_main := integral_le_sum_pow_mul_integral_occupancy (M := M) (π := π) (μ := μ) (H := H)
    (D := fun h s ↦ V h s - M.value H π h s)
    (c := fun h s a ↦ b h s a + ∫ s', V (h + 1) s' ∂(P' h (s, a)) -
      ∫ s', V (h + 1) s' ∂(M.trans h (s, a))) zero_le_one
    (fun h hh ↦ (hVi h hh _).sub (integrable_value hM h)) (fun h hh ↦ hc h hh _)
    (fun h hh ↦ .of_forall fun s ↦ ?_) (by simp [hVH])
  · simpa only [one_pow, one_mul] using h_main
  have hs : Measurable fun a : 𝓐 ↦ (s, a) := measurable_prodMk_left
  have iQ : Integrable (Q h s) (π h s) :=
    integrable_of_abs_le ((hQ h hh).comp hs) (hQB h hh s) _
  have iQπ : Integrable (M.qValue H π h s) (π h s) :=
    integrable_of_abs_le ((measurable_qValue h).comp hs) (abs_qValue_le_mul_abs hM hh s) _
  have iD : Integrable (fun p ↦ 1 * ∫ s', (V (h + 1) s' - M.value H π (h + 1) s') ∂(M.trans h p))
      ((π h s).map fun a ↦ (s, a)) :=
    (integrable_integral_kernel_of_abs_le ((hV (h + 1) hh).sub (measurable_value (h + 1)))
      (fun s' ↦ (abs_sub _ _).trans
        (add_le_add (hVB (h + 1) hh s') (abs_value_le_mul_abs hM (h + 1) s'))) _ _).const_mul 1
  calc V h s - M.value H π h s ≤ ∫ a, (Q h s a - M.qValue H π h s a) ∂(π h s) := by
        rw [integral_sub iQ iQπ, ← value_of_lt hh]
        exact sub_le_sub_right (hVQ h hh s) _
    _ ≤ _ := by
        refine integral_mono (iQ.sub iQπ) (((hc h hh _).add iD).comp_measurable hs) fun a ↦ ?_
        dsimp only [Function.comp_apply, Pi.add_apply]
        rw [integral_sub (hVi (h + 1) hh _) (integrable_value hM (h + 1)), qValue_def]
        linarith [hQV h hh s a]

end Learning.MDP.Episodic.EpisodicMDP
