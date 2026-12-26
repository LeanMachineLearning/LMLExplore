/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.Deriv.Basic
import TauCeti.Analysis.Analytic.Inverse

/-!
# Analytic solutions of equations with a common level

Let `𝕜` be a complete nontrivially normed field and `E` a complete normed space over `𝕜`, the space
of the parameters `x`. Tau Ceti's analytic implicit root theorem
(`AnalyticAt.exists_analyticAt_eventually_eq_zero_iff`) gives the analytic solution `t` of one
scalar equation `F (x, t) = 0`. This file applies it twice, to a system in the unknowns `y i`,
`i ∈ s`, and `S`:

* `G i (x, y i) = S` for all `i ∈ s`: the functions `G i (x, ·)` take the same value `S`;
* `∑ i ∈ s, R i (x, y i) = c`.

If the functions `G i` and `R i` are analytic, a continuous solution `y` is analytic, when the
derivatives of the `G i` in the last variable are not zero and the sum over `i ∈ s` of the ratios of
the derivatives of `R i` and `G i` is not zero. This sum is the derivative of the left-hand side of
the last equation in the common level `S`. Over the real numbers, it is positive if `s` is nonempty
and all the `G i` and `R i` have positive derivatives, and no determinant has to be computed.

The systems of this form are the optimality conditions of max-min problems, in which the optimum
equalizes the costs `G i`: the optimal allocations of best arm identification are an example
(`LMLExplore/Identification/Task/BestArm/Regularity.lean`).

## Main statements

* `AnalyticAt.exists_analyticAt_hasDerivAt_eventually_eq`: if `G` is analytic at `(x, t)` with a
  nonzero derivative in `t`, then `t` is an analytic function of `x` and of the level `G (x, t)`.
* `LMLExplore.analyticAt_of_forall_eq_of_sum_eq`: a continuous solution of the system above is
  analytic.
-/

public section

open Filter
open scoped Topology

namespace LMLExplore

variable {𝕜 E ι : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [CompleteSpace E]

/-- **Analytic inverse in the last variable.** Let `G : E × 𝕜 → 𝕜` be analytic at `(x, t)`, with a
nonzero derivative in the last variable there. There is a function `g`, analytic at
`(x, G (x, t))`, such that `g (x', G (x', t')) = t'` for all `(x', t')` near `(x, t)`. The
derivative of `g` in the last variable at `(x, G (x, t))` is the inverse of that of `G`. -/
theorem _root_.AnalyticAt.exists_analyticAt_hasDerivAt_eventually_eq {G : E × 𝕜 → 𝕜} {x : E} {t : 𝕜}
    (hG : AnalyticAt 𝕜 G (x, t)) (hG' : deriv (fun t ↦ G (x, t)) t ≠ 0) :
    ∃ g : E × 𝕜 → 𝕜, AnalyticAt 𝕜 g (x, G (x, t)) ∧
      HasDerivAt (fun σ ↦ g (x, σ)) (deriv (fun t ↦ G (x, t)) t)⁻¹ (G (x, t)) ∧
      ∀ᶠ p in 𝓝 (x, t), g (p.1, G p) = p.2 := by
  -- The zeros of `((x', σ), t') ↦ G (x', t') - σ` near `((x, G (x, t)), t)` are the graph of `g`.
  have hF : AnalyticAt 𝕜 (fun q : (E × 𝕜) × 𝕜 ↦ G (q.1.1, q.2) - q.1.2) ((x, G (x, t)), t) :=
    (hG.comp_of_eq (f := fun q : (E × 𝕜) × 𝕜 ↦ (q.1.1, q.2))
      ((analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd) rfl).sub
      (analyticAt_snd.comp analyticAt_fst)
  obtain ⟨g, hg, hgx, hg0, hg_iff⟩ := hF.exists_analyticAt_eventually_eq_zero_iff (sub_self _)
    (by simpa using hG')
  have hdG : HasDerivAt (fun t ↦ G (x, t)) (deriv (fun t ↦ G (x, t)) t) t :=
    (hG.comp_of_eq (f := fun t ↦ (x, t)) (by fun_prop) rfl).differentiableAt.hasDerivAt
  have hcg : ContinuousAt (fun σ ↦ g (x, σ)) (G (x, t)) :=
    (hg.comp_of_eq (f := fun σ ↦ (x, σ)) (by fun_prop) rfl).continuousAt
  refine ⟨g, hg, ?_, ?_⟩
  · refine HasDerivAt.of_local_left_inverse hcg (by rwa [hgx]) hG' ?_
    have : Tendsto (fun σ ↦ (x, σ)) (𝓝 (G (x, t))) (𝓝 (x, G (x, t))) :=
      (Continuous.prodMk_right x).tendsto _
    filter_upwards [this.eventually hg0] with σ hσ using sub_eq_zero.1 hσ
  · have : Tendsto (fun p : E × 𝕜 ↦ ((p.1, G p), p.2)) (𝓝 (x, t)) (𝓝 ((x, G (x, t)), t)) :=
      (continuousAt_fst.prodMk hG.continuousAt).prodMk continuousAt_snd
    filter_upwards [this.eventually hg_iff] with p hp using hp.1 (sub_self _)

/-- **Continuous solutions of equations with a common level are analytic.** For `i` in a finite set
`s`, let `y i` be functions continuous at `x` which solve, near `x`, the equations
`G i (x', y i x') = S x'` for all `i ∈ s`, with an unknown common level `S x'`, and
`∑ i ∈ s, R i (x', y i x') = c`. If all the `G i` and `R i` are analytic at `(x, y i x)`, the
derivatives of the `G i` in the last variable are not zero there, and the sum over `i ∈ s` of the
ratios of the derivatives of `R i` and `G i` in the last variable is not zero, then all the `y i`
are analytic at `x`. -/
theorem analyticAt_of_forall_eq_of_sum_eq {s : Finset ι} {G R : ι → E × 𝕜 → 𝕜} {y : ι → E → 𝕜}
    {S : E → 𝕜} {c : 𝕜} {x : E} (hG : ∀ i ∈ s, AnalyticAt 𝕜 (G i) (x, y i x))
    (hR : ∀ i ∈ s, AnalyticAt 𝕜 (R i) (x, y i x))
    (hG' : ∀ i ∈ s, deriv (fun t ↦ G i (x, t)) (y i x) ≠ 0)
    (hR' : ∑ i ∈ s, deriv (fun t ↦ R i (x, t)) (y i x) / deriv (fun t ↦ G i (x, t)) (y i x) ≠ 0)
    (hy : ∀ i ∈ s, ContinuousAt (y i) x) (h_eq : ∀ᶠ x' in 𝓝 x, ∀ i ∈ s, G i (x', y i x') = S x')
    (h_sum : ∀ᶠ x' in 𝓝 x, ∑ i ∈ s, R i (x', y i x') = c) :
    ∀ i ∈ s, AnalyticAt 𝕜 (y i) x := by
  have hSx (i) (hi : i ∈ s) : G i (x, y i x) = S x := h_eq.self_of_nhds i hi
  -- The equation `G i (x', t) = σ` near `((x, S x), y i x)` has the solution `t = g i (x', σ)`.
  choose! g hg hg' hg_iff using fun i (hi : i ∈ s) ↦
    (hG i hi).exists_analyticAt_hasDerivAt_eventually_eq (hG' i hi)
  replace hg (i) (hi : i ∈ s) : AnalyticAt 𝕜 (g i) (x, S x) := by
    simpa only [hSx i hi] using hg i hi
  have h_mk (i) (hi : i ∈ s) : ContinuousAt (fun x' ↦ (x', y i x')) x :=
    continuousAt_id.prodMk (hy i hi)
  have hyg (i) (hi : i ∈ s) : ∀ᶠ x' in 𝓝 x, g i (x', S x') = y i x' := by
    filter_upwards [(h_mk i hi).eventually (hg_iff i hi), h_eq] with x' h1 h2
    rwa [h2 i hi] at h1
  -- So `S x'` solves the scalar equation `∑ i ∈ s, R i (x', g i (x', σ)) = c` in `σ`.
  have hF : AnalyticAt 𝕜 (fun p : E × 𝕜 ↦ ∑ i ∈ s, R i (p.1, g i p) - c) (x, S x) := by
    refine (Finset.analyticAt_fun_sum _ fun i hi ↦ ?_).sub analyticAt_const
    exact (hR i hi).comp_of_eq (analyticAt_fst.prod (hg i hi)) (by rw [(hyg i hi).self_of_nhds])
  have hF' : HasDerivAt (fun σ ↦ ∑ i ∈ s, R i (x, g i (x, σ)) - c)
      (∑ i ∈ s, deriv (fun t ↦ R i (x, t)) (y i x) / deriv (fun t ↦ G i (x, t)) (y i x)) (S x) := by
    refine (HasDerivAt.fun_sum fun i hi ↦ ?_).sub_const c
    have hdR : HasDerivAt (fun t ↦ R i (x, t)) (deriv (fun t ↦ R i (x, t)) (y i x))
        (g i (x, S x)) := by
      rw [(hyg i hi).self_of_nhds]
      exact ((hR i hi).comp_of_eq (f := fun t ↦ (x, t)) (by fun_prop)
        rfl).differentiableAt.hasDerivAt
    rw [div_eq_mul_inv]
    exact hdR.comp (S x) (by simpa only [hSx i hi] using hg' i hi)
  have h_zero : ∀ᶠ x' in 𝓝 x, ∑ i ∈ s, R i (x', g i (x', S x')) - c = 0 := by
    filter_upwards [h_sum, (Finset.eventually_all s).2 hyg] with x' h1 h2
    rw [← h1, sub_eq_zero]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [h2 i hi]
  obtain ⟨h, hh, -, -, hh_iff⟩ := hF.exists_analyticAt_eventually_eq_zero_iff (u := (x, S x))
    h_zero.self_of_nhds (hF'.deriv.trans_ne hR')
  have hS : ContinuousAt S x := by
    obtain ⟨i, hi, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hR'
    exact ((hG i hi).continuousAt.comp_of_eq (h_mk i hi) rfl).congr
      (h_eq.mono fun x' hx' ↦ hx' i hi)
  have hSa : AnalyticAt 𝕜 S x := hh.congr <| by
    filter_upwards [(continuousAt_id.prodMk hS).eventually hh_iff, h_zero] with x' h1 h2
      using h1.1 h2
  intro i hi
  exact ((hg i hi).comp_of_eq (analyticAt_id.prod hSa) rfl).congr (hyg i hi)

end LMLExplore
