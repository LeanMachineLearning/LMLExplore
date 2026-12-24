/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.MarkovDecisionProcess.Concentrability
public import LMLExplore.MarkovDecisionProcess.Optimality
import LMLExplore.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Approximate value iteration on action values

Let `M : MDP 𝓢 𝓐 ℝ` be an MDP with bounded rewards, finitely many actions and mean reward `r`, let
`0 ≤ γ < 1`, and let `T Q = r + γ P (s ↦ ⨆ a, Q (s, a))` be the optimality operator on action
values, that is, `M.lookahead γ fun s ↦ ⨆ a, Q (s, a)`, whose fixed point is `Q* = M.optQValue γ`.
*Approximate value iteration* computes functions `f 0, f 1, …` with `f (j + 1)` close to
`T (f j)`, and returns a policy greedy for the last one, `f K`. This file bounds the suboptimality
of that policy when the errors `f (j + 1) - T (f j)` are small only on average, in `L²(ν)` for a law
`ν` on the state-action pairs, as they are when `f (j + 1)` is a regression from data of law `ν`.

If `‖f (j + 1) - T (f j)‖²_{2, ν} ≤ ε` for `j < K`, and `-b₁ ≤ f 0 - Q* ≤ b₂`, then the greedy
policy `d` for `f K` satisfies, from every initial law `μ`,

`∫ v* dμ - ∫ v^d dμ ≤ 2 √(C_conc ε) / (1 - γ) ^ 2 + γ ^ K (b₁ + b₂) / (1 - γ)`,

where `C_conc = M.concentrability μ ν` is the concentrability coefficient of `ν`. This is the error
propagation of fitted Q-iteration, a variant of [AJKS, Lemma 4.4].

For a finite class of functions `f i`, the errors cannot be made smaller than the **inherent Bellman
error** `max_j min_i ‖f i - T (f j)‖²_{2, ν}` of the class, `M.inherentBellmanError γ ν f`
[AJKS, Assumption 4.2]. It vanishes for a class stable under `T`.

## Main definitions

* `Learning.MDP.inherentBellmanError M γ ν f`: the inherent Bellman error of the class `f` for the
  law `ν`.

## Main statements

* `Learning.MDP.exists_integral_sq_sub_lookahead_le_inherentBellmanError`: a finite class contains,
  for each of its functions `f j`, an `f i` with `‖f i - T (f j)‖²_{2, ν}` at most its inherent
  Bellman error; `Learning.MDP.inherentBellmanError_eq_zero`: the inherent Bellman error of a class
  stable under `T` is zero.
* `Learning.MDP.integral_optValue_sub_integral_value_le_of_integral_sq_le`: the error propagation of
  approximate value iteration.

## Implementation notes

The suboptimality of the greedy policy `d` for `f K` is bounded round by round: in a state `s`, the
loss `v* s - Q* (s, d s)` is at most `(Q* - f K) (s, d* s) + (f K - Q*) (s, d s)`, for `d*` greedy
for `Q*`. Each of `Q* - f (j + 1)` and `f (j + 1) - Q*` is at most `|f (j + 1) - T (f j)|` plus `γ`
times its expected value for `f j` at the next state, for the action of a deterministic policy:
`d*` for the first one, and the greedy policy for `f j` for the second one. Unrolling `K` steps
evaluates the errors along Markov policies, at single rounds, which is where the concentrability
coefficient enters. The two one-sided bounds are kept apart, so that only the sum `b₁ + b₂`
appears: for rewards in `[0, 1]` and `f 0 = 0`, it is `1 / (1 - γ)`.

The bound is stated with a bound on the laws of single rounds, [CJ19, Assumption 1], where
[AJKS, Assumption 4.1] bounds the discounted occupancy measures; see
`LMLExplore.MarkovDecisionProcess.Concentrability`.

## References

* [AJKS] A. Agarwal, N. Jiang, S. M. Kakade and W. Sun, *Reinforcement Learning: Theory and
  Algorithms*, version of 31 January 2022, Assumptions 4.1–4.2, Lemma 4.4.
* [CJ19] J. Chen and N. Jiang, *Information-theoretic considerations in batch reinforcement
  learning*, ICML 2019, arXiv:1905.00360v1, Assumption 1.
-/

public section

open MeasureTheory ProbabilityTheory Learning Set Finset LMLExplore
open scoped NNReal ENNReal

namespace Learning.MDP

variable {𝓢 𝓐 : Type*} {m𝓢 : MeasurableSpace 𝓢} {m𝓐 : MeasurableSpace 𝓐}
  {M : MDP 𝓢 𝓐 ℝ} {γ : ℝ≥0}

/-! ### The inherent Bellman error -/

section InherentBellmanError

variable {ι : Type*} {ν : Measure (𝓢 × 𝓐)} {f : ι → 𝓢 × 𝓐 → ℝ}

variable (M γ ν f) in
/-- The **inherent Bellman error** `max_j min_i ‖f i - T (f j)‖²_{2, ν}` of the class of functions
`f i` for the law `ν` [AJKS, Assumption 4.2], where `T Q = r + γ P (s ↦ ⨆ a, Q (s, a))` is the
optimality operator on action values: the largest squared distance from the class to the image by
`T` of one of its functions. It is meant for a finite nonempty class. -/
noncomputable def inherentBellmanError : ℝ :=
  ⨆ j, ⨅ i, ∫ p, (f i p - M.lookahead γ (fun s ↦ ⨆ a, f j (s, a)) p) ^ 2 ∂ν

variable (M γ ν f) in
lemma inherentBellmanError_def :
    M.inherentBellmanError γ ν f =
      ⨆ j, ⨅ i, ∫ p, (f i p - M.lookahead γ (fun s ↦ ⨆ a, f j (s, a)) p) ^ 2 ∂ν :=
  (rfl)

lemma inherentBellmanError_nonneg : 0 ≤ M.inherentBellmanError γ ν f :=
  Real.iSup_nonneg fun _ ↦ Real.iInf_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

variable [Finite ι]

/-- A finite nonempty class contains, for each of its functions `f j`, a function `f i` whose
squared distance `‖f i - T (f j)‖²_{2, ν}` to its image is at most the inherent Bellman error. -/
lemma exists_integral_sq_sub_lookahead_le_inherentBellmanError [Nonempty ι] (j : ι) :
    ∃ i, ∫ p, (f i p - M.lookahead γ (fun s ↦ ⨆ a, f j (s, a)) p) ^ 2 ∂ν ≤
      M.inherentBellmanError γ ν f := by
  obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite
    (f := fun i ↦ ∫ p, (f i p - M.lookahead γ (fun s ↦ ⨆ a, f j (s, a)) p) ^ 2 ∂ν)
  exact ⟨i, hi.trans_le (le_ciSup (f := fun j ↦ ⨅ i,
    ∫ p, (f i p - M.lookahead γ (fun s ↦ ⨆ a, f j (s, a)) p) ^ 2 ∂ν)
    (Set.finite_range _).bddAbove j)⟩

/-- The inherent Bellman error of a finite class stable under the optimality operator
`T Q = r + γ P (s ↦ ⨆ a, Q (s, a))` is zero. -/
lemma inherentBellmanError_eq_zero
    (h : ∀ j, ∃ i, f i = M.lookahead γ fun s ↦ ⨆ a, f j (s, a)) :
    M.inherentBellmanError γ ν f = 0 := by
  refine le_antisymm (Real.iSup_le (fun j ↦ ?_) le_rfl) inherentBellmanError_nonneg
  obtain ⟨i, hi⟩ := h j
  exact (ciInf_le (Set.finite_range _).bddBelow i).trans_eq (by simp [hi])

end InherentBellmanError

/-! ### Propagation of errors along Markov policies -/

variable {C B : ℝ} {μ : Measure 𝓢} [IsProbabilityMeasure μ]

/-- A bound on the integrals of `u` against the laws of the state-action pairs of all rounds of all
Markov policies extends to the last action being chosen by any deterministic policy `e` instead. -/
private lemma integral_stateMarginal_le_of_forall {P : ℕ → Kernel (𝓢 × 𝓐) 𝓢}
    [∀ n, IsMarkovKernel (P n)] {u : 𝓢 × 𝓐 → ℝ} {W : ℝ} (hu : Measurable u)
    (h : ∀ π : ℕ → Kernel 𝓢 𝓐, (∀ n, IsMarkovKernel (π n)) → ∀ n,
      ∫ p, u p ∂(stateMarginal P π μ n ⊗ₘ π n) ≤ W)
    {e : 𝓢 → 𝓐} (he : Measurable e) (π : ℕ → Kernel 𝓢 𝓐) [∀ n, IsMarkovKernel (π n)] (n : ℕ) :
    ∫ s, u (s, e s) ∂(stateMarginal P π μ n) ≤ W := by
  -- the policy following `π` before round `n`, then `e`
  have h_markov (m : ℕ) : IsMarkovKernel (if m < n then π m else Kernel.deterministic e he) := by
    split_ifs <;> infer_instance
  have h' := h _ h_markov n
  rwa [stateMarginal_congr (π' := π) fun m hm ↦ ite_eq_left hm, ite_eq_right (lt_irrefl n),
    Measure.compProd_deterministic, integral_map (by fun_prop) hu.aestronglyMeasurable] at h'

/-- **Unrolling a one-step recursion along Markov policies**: if `u 0 ≤ b` and, for `j < K`,
`u (j + 1) (s, a) ≤ g j (s, a) + γ * ∫ u j (s', d j s') dP(s, a) (s')` for deterministic policies
`d j`, and if `g j` has integral at most `G` against the law of the state-action pair of every
round of every Markov policy, then `u j` has integral at most `(∑ i < j, γ ^ i) * G + γ ^ j * b`
against these laws, for `j ≤ K`. -/
private lemma integral_stateMarginal_compProd_le_sum_add {u g : ℕ → 𝓢 × 𝓐 → ℝ} {d : ℕ → 𝓢 → 𝓐}
    {K : ℕ} {G D b : ℝ} (hu : ∀ j, Measurable (u j)) (huB : ∀ j p, |u j p| ≤ B)
    (hg : ∀ j, Measurable (g j)) (hgB : ∀ j p, |g j p| ≤ D) (hd : ∀ j, Measurable (d j))
    (h0 : ∀ p, u 0 p ≤ b)
    (hstep : ∀ j < K, ∀ p, u (j + 1) p ≤ g j p + γ * ∫ s, u j (s, d j s) ∂(M.P p))
    (hG : ∀ j < K, ∀ π : ℕ → Kernel 𝓢 𝓐, (∀ n, IsMarkovKernel (π n)) → ∀ n,
      ∫ p, g j p ∂(stateMarginal (fun _ ↦ M.P) π μ n ⊗ₘ π n) ≤ G)
    {j : ℕ} (hj : j ≤ K) (π : ℕ → Kernel 𝓢 𝓐) (hπ : ∀ n, IsMarkovKernel (π n)) (n : ℕ) :
    ∫ p, u j p ∂(stateMarginal (fun _ ↦ M.P) π μ n ⊗ₘ π n) ≤
      (∑ i ∈ range j, (γ : ℝ) ^ i) * G + γ ^ j * b := by
  induction j generalizing π n with
  | zero => simpa using integral_le_const (integrable_of_abs_le (hu 0) (huB 0) _) (ae_of_all _ h0)
  | succ j ih =>
    set β := stateMarginal (fun _ ↦ M.P) π μ n ⊗ₘ π n with hβ
    have hud : Measurable fun s ↦ u j (s, d j s) := by fun_prop
    have hudB (s : 𝓢) : |u j (s, d j s)| ≤ B := huB j _
    have hint : Integrable (fun p ↦ ∫ s, u j (s, d j s) ∂(M.P p)) β :=
      integrable_of_abs_le hud.stronglyMeasurable.integral_kernel.measurable
        (fun p ↦ abs_integral_le_of_abs_le hudB) _
    have hgint : Integrable (g j) β := integrable_of_abs_le (hg j) (hgB j) _
    -- after a round of `π`, the next state has the law of the state of the next round
    have h_next : ∫ p, ∫ s, u j (s, d j s) ∂(M.P p) ∂β ≤
        (∑ i ∈ range j, (γ : ℝ) ^ i) * G + γ ^ j * b := by
      rw [← Measure.integral_bind M.P.aemeasurable (integrable_of_abs_le hud hudB _), hβ,
        ← stateMarginal_add_one (fun _ ↦ M.P)]
      exact integral_stateMarginal_le_of_forall (hu j) (ih (by lia)) (hd j) π (n + 1)
    calc ∫ p, u (j + 1) p ∂β
        ≤ ∫ p, (g j p + γ * ∫ s, u j (s, d j s) ∂(M.P p)) ∂β :=
          integral_mono (integrable_of_abs_le (hu _) (huB _) _) (hgint.add (hint.const_mul _))
            (hstep j (by lia))
      _ = ∫ p, g j p ∂β + γ * ∫ p, ∫ s, u j (s, d j s) ∂(M.P p) ∂β := by
          rw [integral_add hgint (hint.const_mul _), integral_const_mul]
      _ ≤ G + γ * ((∑ i ∈ range j, (γ : ℝ) ^ i) * G + γ ^ j * b) := by
          gcongr
          exact hG j (by lia) π hπ n
      _ = (∑ i ∈ range (j + 1), (γ : ℝ) ^ i) * G + γ ^ (j + 1) * b := by
          rw [geom_sum_succ]
          ring

section Finite

variable [Nonempty 𝓢] [Finite 𝓐] [Nonempty 𝓐] {ν : Measure (𝓢 × 𝓐)} [IsFiniteMeasure ν]
  {f : ℕ → 𝓢 × 𝓐 → ℝ} {K : ℕ} {ε b₁ b₂ : ℝ} {d : 𝓢 → 𝓐}

omit [Nonempty 𝓢] in
/-- The optimality operator `Q ↦ r + γ P (s ↦ ⨆ a, Q (s, a))` on action values increases by at most
`γ` times the expected increase at the next state and an action `d` greedy for the larger
argument. -/
private lemma lookahead_iSup_sub_lookahead_iSup_le {Q Q' : 𝓢 × 𝓐 → ℝ} (hQ : Measurable Q)
    (hQB : ∀ p, |Q p| ≤ B) (hQ' : Measurable Q') (hQB' : ∀ p, |Q' p| ≤ B)
    (hd : Measurable d) (hdQ : ∀ s a, Q (s, a) ≤ Q (s, d s)) (p : 𝓢 × 𝓐) :
    M.lookahead γ (fun s ↦ ⨆ a, Q (s, a)) p - M.lookahead γ (fun s ↦ ⨆ a, Q' (s, a)) p ≤
      γ * ∫ s, (Q (s, d s) - Q' (s, d s)) ∂(M.P p) := by
  have hint {q : 𝓢 × 𝓐 → ℝ} (hq : Measurable q) (hqB : ∀ p, |q p| ≤ B) :
      Integrable (fun s ↦ ⨆ a, q (s, a)) (M.P p) :=
    integrable_of_abs_le (.iSup fun _ ↦ hq.comp measurable_prodMk_right)
      (fun s ↦ abs_ciSup_le fun a ↦ hqB (s, a)) _
  rw [lookahead_def, lookahead_def, add_sub_add_left_eq_sub, ← mul_sub,
    ← integral_sub (hint hQ hQB) (hint hQ' hQB')]
  have hsub : Measurable fun s ↦ Q (s, d s) - Q' (s, d s) := by fun_prop
  refine mul_le_mul_of_nonneg_left (integral_mono ((hint hQ hQB).sub (hint hQ' hQB'))
    (integrable_of_abs_le (B := B + B) hsub
      (fun s ↦ (abs_sub _ _).trans (add_le_add (hQB _) (hQB' _))) _) fun s ↦ ?_) γ.coe_nonneg
  exact sub_le_sub (ciSup_le (hdQ s))
    (le_ciSup (f := fun a ↦ Q' (s, a)) (finite_range _).bddAbove _)

omit [Nonempty 𝓢] [Nonempty 𝓐] in
/-- The Bellman error of an action value `Q` for the target `Q'` is measurable. -/
private lemma measurable_sub_lookahead_iSup {Q Q' : 𝓢 × 𝓐 → ℝ} (hQ : Measurable Q)
    (hQ' : Measurable Q') : Measurable fun p ↦ Q p - M.lookahead γ (fun s ↦ ⨆ a, Q' (s, a)) p :=
  hQ.sub (measurable_lookahead (.iSup fun _ ↦ hQ'.comp measurable_prodMk_right))

omit [Nonempty 𝓢] [Finite 𝓐] in
/-- With bounded rewards, the Bellman error of a bounded action value `Q` for a bounded target `Q'`
is bounded. -/
private lemma abs_sub_lookahead_iSup_le (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) {Q Q' : 𝓢 × 𝓐 → ℝ}
    (hQB : ∀ p, |Q p| ≤ B) (hQB' : ∀ p, |Q' p| ≤ B) (p : 𝓢 × 𝓐) :
    |Q p - M.lookahead γ (fun s ↦ ⨆ a, Q' (s, a)) p| ≤ B + (C + γ * B) :=
  (abs_sub _ _).trans (add_le_add (hQB p)
    (abs_lookahead_le hR (fun s ↦ abs_ciSup_le fun a ↦ hQB' (s, a)) p))

/-- **One-sided errors of approximate value iteration along Markov policies**: for iterates `f j`
with `‖f (j + 1) - T (f j)‖²_{2, ν} ≤ ε` for `j < K`, a sign `σ = ± 1` and a deterministic policy
`e`, if `σ * (f 0 - Q*) ≤ b`, then `s ↦ σ * (f K - Q*) (s, e s)` has integral at most
`(∑ i < K, γ ^ i) * √(C_conc * ε) + γ ^ K * b` against the law of the state of every round of every
Markov policy. -/
private lemma integral_mul_sub_optQValue_le (hγ : γ < 1) (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C)
    (hc : M.concentrability μ ν ≠ ∞) (hf : ∀ j, Measurable (f j)) (hfB : ∀ j p, |f j p| ≤ B)
    (hε : ∀ j < K,
      ∫ p, (f (j + 1) p - M.lookahead γ (fun s ↦ ⨆ a, f j (s, a)) p) ^ 2 ∂ν ≤ ε)
    {σ b : ℝ} (hσ : σ = 1 ∨ σ = -1) (hb : ∀ p, σ * (f 0 p - M.optQValue γ p) ≤ b)
    {e : 𝓢 → 𝓐} (he : Measurable e) (π : ℕ → Kernel 𝓢 𝓐) [∀ n, IsMarkovKernel (π n)] (n : ℕ) :
    ∫ s, σ * (f K (s, e s) - M.optQValue γ (s, e s)) ∂(stateMarginal (fun _ ↦ M.P) π μ n) ≤
      (∑ i ∈ range K, (γ : ℝ) ^ i) * √((M.concentrability μ ν).toReal * ε) + γ ^ K * b := by
  have := Fintype.ofFinite 𝓐
  -- Step 1: a common bound `D` of the iterates and of `Q*`, and the Bellman errors `g j`
  set Q := M.optQValue γ
  have hQ : Measurable Q := measurable_optQValue hγ hR
  set D := max B (C / (1 - γ))
  have hfD (j : ℕ) (p : 𝓢 × 𝓐) : |f j p| ≤ D := (hfB j p).trans (le_max_left _ _)
  have hQD (p : 𝓢 × 𝓐) : |Q p| ≤ D := (abs_optQValue_le hγ hR p).trans (le_max_right _ _)
  set g : ℕ → 𝓢 × 𝓐 → ℝ := fun j p ↦ f (j + 1) p - M.lookahead γ (fun s ↦ ⨆ a, f j (s, a)) p
  have hg (j : ℕ) : Measurable (g j) := measurable_sub_lookahead_iSup (hf _) (hf j)
  have hgB (j : ℕ) (p : 𝓢 × 𝓐) : |g j p| ≤ D + (C + γ * D) :=
    abs_sub_lookahead_iSup_le hR (hfD _) (hfD j) p
  -- Step 2: the policy `d j` greedy for `q j`, which is `f j` for `σ = 1` and `Q*` for `σ = -1`
  set q : ℕ → 𝓢 × 𝓐 → ℝ := fun j ↦ if σ = 1 then f j else Q with hq
  have hqm (j : ℕ) : Measurable (q j) := by simp only [hq]; split_ifs <;> [exact hf j; exact hQ]
  set d : ℕ → 𝓢 → 𝓐 := fun j s ↦ argmax fun a ↦ q j (s, a)
  have hd (j : ℕ) : Measurable (d j) :=
    measurable_argmax.comp (measurable_pi_iff.2 fun _ ↦ (hqm j).comp measurable_prodMk_right)
  have hdq (j : ℕ) (s : 𝓢) (a : 𝓐) : q j (s, a) ≤ q j (s, d j s) :=
    isMaxOn_argmax (fun a ↦ q j (s, a)) (mem_univ a)
  -- Step 3: one iteration, `f (j + 1) - Q* = g j + (T (f j) - T Q*)`
  have hstep (j : ℕ) (p : 𝓢 × 𝓐) : σ * (f (j + 1) p - Q p) ≤
      |g j p| + γ * ∫ s, σ * (f j (s, d j s) - Q (s, d j s)) ∂(M.P p) := by
    have hT : M.lookahead γ (fun s ↦ ⨆ a, Q (s, a)) p = Q p :=
      congrFun (lookahead_iSup_optQValue hγ hR) p
    rcases hσ with rfl | rfl
    · have h := lookahead_iSup_sub_lookahead_iSup_le (M := M) (γ := γ) (hf j) (hfD j) hQ hQD
        (hd j) (by simpa [hq] using hdq j) p
      have := le_abs_self (g j p)
      simp only [one_mul]
      linarith
    · have h := lookahead_iSup_sub_lookahead_iSup_le (M := M) (γ := γ) hQ hQD (hf j) (hfD j)
        (hd j) (by simpa [hq, show (-1 : ℝ) ≠ 1 by norm_num] using hdq j) p
      have := neg_abs_le (g j p)
      simp only [neg_one_mul, neg_sub]
      linarith
  -- Step 4: unroll the iterations, with the means of the Bellman errors bounded by `√(C_conc * ε)`
  have hu (j : ℕ) (p : 𝓢 × 𝓐) : |σ * (f j p - Q p)| ≤ D + D := by
    rw [abs_mul, show |σ| = 1 by rcases hσ with rfl | rfl <;> simp, one_mul]
    exact (abs_sub _ _).trans (add_le_add (hfD j p) (hQD p))
  refine integral_stateMarginal_le_of_forall (u := fun p ↦ σ * (f K p - Q p)) (by fun_prop)
    (fun π hπ n ↦ integral_stateMarginal_compProd_le_sum_add (K := K)
      (u := fun j p ↦ σ * (f j p - Q p)) (g := fun j p ↦ |g j p|) (d := d) (by fun_prop) hu
      (fun j ↦ continuous_abs.measurable.comp (hg j)) (fun j p ↦ (abs_abs _).trans_le (hgB j p))
      hd hb (fun j _ p ↦ hstep j p) (fun j hj π hπ n ↦ ?_) le_rfl π hπ n) he π n
  refine (integral_abs_le_sqrt_concentrability_mul hc π n
    (.of_bound (hg j).aestronglyMeasurable _ (ae_of_all _ (hgB j)))).trans ?_
  gcongr
  exact hε j hj

/-- **Loss of the greedy policy at one round**: for iterates `f j` of approximate value iteration as
in `integral_optValue_sub_integral_value_le_of_integral_sq_le`, and `d` greedy for `f K`, the loss
`v* s - Q* (s, d s)` has integral at most
`2 (∑ i < K, γ ^ i) √(C_conc * ε) + γ ^ K * (b₁ + b₂)` against the law of the state of every round
of every Markov policy. -/
private lemma integral_optValue_sub_optQValue_le (hγ : γ < 1) (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C)
    (hc : M.concentrability μ ν ≠ ∞) (hf : ∀ j, Measurable (f j)) (hfB : ∀ j p, |f j p| ≤ B)
    (hε : ∀ j < K,
      ∫ p, (f (j + 1) p - M.lookahead γ (fun s ↦ ⨆ a, f j (s, a)) p) ^ 2 ∂ν ≤ ε)
    (hb₁ : ∀ p, M.optQValue γ p - f 0 p ≤ b₁) (hb₂ : ∀ p, f 0 p - M.optQValue γ p ≤ b₂)
    (hd : Measurable d) (hdf : ∀ s a, f K (s, a) ≤ f K (s, d s))
    (π : ℕ → Kernel 𝓢 𝓐) [∀ n, IsMarkovKernel (π n)] (n : ℕ) :
    ∫ s, (M.optValue γ s - M.optQValue γ (s, d s)) ∂(stateMarginal (fun _ ↦ M.P) π μ n) ≤
      2 * ((∑ i ∈ range K, (γ : ℝ) ^ i) * √((M.concentrability μ ν).toReal * ε)) +
        γ ^ K * (b₁ + b₂) := by
  have := Fintype.ofFinite 𝓐
  set m := stateMarginal (fun _ ↦ M.P) π μ n
  set e := M.greedy γ (M.optValue γ)
  have he : Measurable e := measurable_greedy (measurable_optValue hγ hR)
  have hQ := measurable_optQValue hγ hR
  have h₁ := integral_mul_sub_optQValue_le hγ hR hc hf hfB hε (σ := -1) (.inr rfl)
    (by simpa using hb₁) he π n
  have h₂ := integral_mul_sub_optQValue_le hγ hR hc hf hfB hε (σ := 1) (.inl rfl)
    (by simpa using hb₂) hd π n
  have hintQ {e : 𝓢 → 𝓐} (he : Measurable e) : Integrable (fun s ↦ M.optQValue γ (s, e s)) m :=
    integrable_of_abs_le (by fun_prop) (fun s ↦ abs_optQValue_le hγ hR (s, e s)) m
  have hint {σ : ℝ} {e : 𝓢 → 𝓐} (he : Measurable e) :
      Integrable (fun s ↦ σ * (f K (s, e s) - M.optQValue γ (s, e s))) m :=
    ((integrable_of_abs_le (by fun_prop) (fun s ↦ hfB K (s, e s)) m).sub (hintQ he)).const_mul σ
  have hle : ∫ s, (M.optValue γ s - M.optQValue γ (s, d s)) ∂m ≤
      ∫ s, (-1 * (f K (s, e s) - M.optQValue γ (s, e s)) +
        1 * (f K (s, d s) - M.optQValue γ (s, d s))) ∂m := by
    refine integral_mono ((integrable_optValue hγ hR _).sub (hintQ hd))
      ((hint he).add (hint hd)) fun s ↦ ?_
    have hes : M.optQValue γ (s, e s) = M.optValue γ s := optQValue_greedy_optValue hγ hR s
    have := hdf s (e s)
    linarith
  rw [integral_add (hint he) (hint hd)] at hle
  linarith

/-- **Error propagation of approximate value iteration**, a variant of [AJKS, Lemma 4.4] with a
bound on the laws of single rounds: let `M` have rewards bounded by `C` and finitely many actions,
`γ < 1`, and let `ν` be a finite measure on the state-action pairs with finite concentrability
coefficient `C_conc = M.concentrability μ ν` from the probability measure `μ`. Let the `f j` be
measurable and bounded by `B`, with `‖f (j + 1) - T (f j)‖²_{2, ν} ≤ ε` for `j < K`, where
`T Q = r + γ P (s ↦ ⨆ a, Q (s, a))`, and `-b₁ ≤ f 0 - Q* ≤ b₂`. Then every measurable deterministic
policy `d` greedy for `f K` satisfies
`∫ v* dμ - ∫ v^d dμ ≤ 2 √(C_conc * ε) / (1 - γ) ^ 2 + γ ^ K * (b₁ + b₂) / (1 - γ)`. -/
theorem integral_optValue_sub_integral_value_le_of_integral_sq_le (hγ : γ < 1)
    (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (hc : M.concentrability μ ν ≠ ∞)
    (hf : ∀ j, Measurable (f j)) (hfB : ∀ j p, |f j p| ≤ B)
    (hε : ∀ j < K,
      ∫ p, (f (j + 1) p - M.lookahead γ (fun s ↦ ⨆ a, f j (s, a)) p) ^ 2 ∂ν ≤ ε)
    (hb₁ : ∀ p, M.optQValue γ p - f 0 p ≤ b₁) (hb₂ : ∀ p, f 0 p - M.optQValue γ p ≤ b₂)
    (hd : Measurable d) (hdf : ∀ s a, f K (s, a) ≤ f K (s, d s)) :
    ∫ s, M.optValue γ s ∂μ - ∫ s, M.value γ (Kernel.deterministic d hd) s ∂μ ≤
      2 * √((M.concentrability μ ν).toReal * ε) / (1 - γ) ^ 2 +
        γ ^ K * (b₁ + b₂) / (1 - γ) := by
  set G := √((M.concentrability μ ν).toReal * ε)
  have h1γ : (0 : ℝ) < 1 - γ := one_sub_coe_pos hγ
  have hv := measurable_optValue hγ hR
  have h_geom : ∑ i ∈ range K, (γ : ℝ) ^ i ≤ (1 - γ : ℝ)⁻¹ :=
    sum_le_hasSum _ (fun _ _ ↦ by positivity)
      (hasSum_geometric_of_lt_one γ.coe_nonneg (NNReal.coe_lt_one.2 hγ))
  refine (integral_sub_integral_value_le_of_forall_integral_le hγ hR hv (abs_optValue_le hγ hR)
    (W := 2 * ((1 - γ : ℝ)⁻¹ * G) + γ ^ K * (b₁ + b₂)) fun n ↦ ?_).trans_eq (by field_simp)
  simp_rw [bellmanEval_deterministic hv, ← optQValue_eq_lookahead]
  rw [← stateMarginal_const]
  refine (integral_optValue_sub_optQValue_le hγ hR hc hf hfB hε hb₁ hb₂ hd hdf _ n).trans ?_
  gcongr

end Finite

end Learning.MDP
