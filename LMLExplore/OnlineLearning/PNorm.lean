/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Analysis.Normed.Lp.DualityMap
public import LMLExplore.OnlineLearning.FTRL.Learner
public import LMLExplore.OnlineLearning.MirrorDescent.Learner
import LMLExplore.Analysis.Convex.PNorm
import LMLExplore.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Convex.StrictConvexSpace

/-!
# `p`-norm algorithms

The **`p`-norm algorithms** [Ora, Section 6.7] are mirror descent and follow the regularized leader
(FTRL) on `PiLp p (fun _ : α ↦ ℝ)`, for a finite type `α` and `1 < p ≤ 2`, with the potential
`‖x‖ ^ 2 / 2`. This potential is `(p - 1)`-strongly convex for the `p`-norm
(`PiLp.strongConvexOn_norm_sq_div_two`), so the regret bounds measure the linear losses `y t` in the
dual norm, the `q`-norm of their coefficients for the Hölder conjugate exponent `q`.

The derivative of the potential is the duality map `PiLp.dualityMap p q`, with inverse
`PiLp.dualityMap q p`. Without constraints, mirror descent thus adds up the losses and maps the
result back: with `g t` the vector of the coefficients of `y t`, its play is
`x t = dualityMap q p (-∑ s < t, η s • g s)`.

For a constant learning rate, mirror descent started at `0` has regret at most
`‖u‖ ^ 2 / (2 η) + η / (2 (p - 1)) * ∑ t < n, ‖y t‖ ^ 2` on every closed convex set that contains
`0`. FTRL has an anytime bound with nonincreasing learning rates on every closed convex set, bounded
or not.

The exponent `q` interpolates between the Euclidean geometry (`q = 2`) and that of the `ℓ¹` norm.
With `k` the cardinality of `α`, `k ≥ 3` and `q = 2 log k`, the `q`-norm of a loss is at most `√e`
times the largest absolute value `L` of its coefficients, and `1 / (p - 1) = q - 1 ≤ 2 log k`. The
regret is then at most `√(2 e n log k) / 2 * L (‖u‖₁ ^ 2 / c + c)`, where `c > 0` is a guess of the
`ℓ¹` norm `‖u‖₁ = ∑ a, |u a|` of the comparator: the dimension enters through `√(log k)` only, as
for exponential weights, but the comparators are not restricted to the simplex.

## Main definitions

* `LMLExplore.OnlineLearning.OnlineLearner.pNorm p q K η`: the `p`-norm mirror descent learner on
  `K`, started at `0`.

## Main statements

* `isMirrorDescentStep_univ_norm_sq_div_two_iff`, `isFTRLPlay_univ_norm_sq_div_two_iff`: without
  constraints, the steps of mirror descent and the plays of FTRL in closed form.
* `OnlineLearner.run_pNorm_univ`: the plays of the unconstrained learner in closed form.
* `OnlineLearner.hasRegretBound_pNorm`: the regret bound of mirror descent with a constant learning
  rate.
* `OnlineLearner.hasRegretBound_ftrl_norm_sq_div_two`,
  `OnlineLearner.hasRegretBound_ftrl_norm_sq_div_two_inv_sqrt`: the anytime regret bounds of FTRL
  with nonincreasing learning rates, and with learning rates of order `1 / √(t + 1)`.
* `OnlineLearner.regret_run_pNorm_le_sqrt_log_card`: for `q = 2 log k` and a known horizon `n`, the
  regret of mirror descent is at most `√(2 e n log k) / 2 * L (‖u‖₁ ^ 2 / c + c)`.
* `OnlineLearner.hasRegretBound_ftrl_norm_sq_div_two_sqrt_log_card`: for `q = 2 log k`, the regret
  of FTRL is at most `√(e n log k) * L (‖u‖₁ ^ 2 / c + c)` at every horizon `n`.

## References

* [Ora] F. Orabona, *Online Learning: A Modern Introduction Using Convex Optimization*,
  arXiv:1912.13213v10, 2026.
-/

public section

open Finset Real
open scoped ENNReal

namespace LMLExplore.OnlineLearning

variable {α : Type*} [Fintype α] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-! ### The unconstrained steps -/

section Unconstrained

variable [p.HolderConjugate q] {η : ℝ}

omit [Fact (1 ≤ q)] [p.HolderConjugate q] in
private lemma convexOn_univ_norm_sq_div_two :
    ConvexOn ℝ Set.univ fun x : PiLp p (fun _ : α ↦ ℝ) ↦ ‖x‖ ^ 2 / 2 := by
  simpa [div_eq_inv_mul] using TauCeti.convexOn_mul_norm_sq_add convex_univ zero_le_one 0

/-- A linear form is the derivative of `‖·‖ ^ 2 / 2` at `x` if and only if `x` is the image of its
vector of coefficients under the duality map of `PiLp q`. -/
private lemma dualEquiv_dualityMap_eq_iff (hp : p ≠ ∞) (hq : q ≠ ∞) {x : PiLp p fun _ : α ↦ ℝ}
    {f : PiLp p (fun _ : α ↦ ℝ) →L[ℝ] ℝ} :
    PiLp.dualEquiv ℝ α q p (PiLp.dualityMap p q x) = f ↔
      x = PiLp.dualityMap q p ((PiLp.dualEquiv ℝ α q p).symm f) := by
  have : q.HolderConjugate p := .symm
  rw [← LinearIsometryEquiv.eq_symm_apply]
  constructor
  · intro h
    rw [← h, PiLp.dualityMap_dualityMap hp hq]
  · rintro rfl
    rw [PiLp.dualityMap_dualityMap hq hp]

/-- **The unconstrained step of the `p`-norm algorithm** [Ora, Section 6.7]. For Hölder conjugate
`p, q ≠ ∞`, the mirror descent step on `PiLp p (fun _ : α ↦ ℝ)` from `a`, with the potential
`‖·‖ ^ 2 / 2`, learning rate `η` and loss `y`, is unique: it is
`dualityMap q p (dualityMap p q a - η • g)`, where `g` is the vector of the coefficients of `y`. -/
theorem isMirrorDescentStep_univ_norm_sq_div_two_iff (hp : p ≠ ∞) (hq : q ≠ ∞)
    {y : PiLp p (fun _ : α ↦ ℝ) →L[ℝ] ℝ} {a x : PiLp p fun _ : α ↦ ℝ} :
    IsMirrorDescentStep Set.univ (fun x ↦ ‖x‖ ^ 2 / 2) η y a
        (PiLp.dualEquiv ℝ α q p (PiLp.dualityMap p q a)) x ↔
      x = PiLp.dualityMap q p
        (PiLp.dualityMap p q a - η • (PiLp.dualEquiv ℝ α q p).symm y) := by
  rw [isMirrorDescentStep_iff_eq_of_mem_nhds convexOn_univ_norm_sq_div_two Filter.univ_mem
    (PiLp.hasFDerivAt_norm_sq_div_two hp hq x), dualEquiv_dualityMap_eq_iff hp hq]
  simp

/-- **The unconstrained play of FTRL with the potential `‖·‖ ^ 2 / 2`** on
`PiLp p (fun _ : α ↦ ℝ)`, for Hölder conjugate `p, q ≠ ∞`: it is unique, and it is
`dualityMap q p (-(η • ∑ s < t, g s))`, where `g s` is the vector of the coefficients of the loss
`y s`. -/
theorem isFTRLPlay_univ_norm_sq_div_two_iff (hp : p ≠ ∞) (hq : q ≠ ∞)
    {y : ℕ → PiLp p (fun _ : α ↦ ℝ) →L[ℝ] ℝ} {t : ℕ} {x : PiLp p fun _ : α ↦ ℝ} :
    IsFTRLPlay Set.univ (fun x ↦ ‖x‖ ^ 2 / 2) η y t x ↔
      x = PiLp.dualityMap q p (-(η • ∑ s ∈ range t, (PiLp.dualEquiv ℝ α q p).symm (y s))) := by
  rw [isFTRLPlay_iff_eq_of_mem_nhds convexOn_univ_norm_sq_div_two Filter.univ_mem
    (PiLp.hasFDerivAt_norm_sq_div_two hp hq x), dualEquiv_dualityMap_eq_iff hp hq]
  simp

end Unconstrained

namespace OnlineLearner

variable {C : Type*} {K : Set (PiLp p fun _ : α ↦ ℝ)} {η : ℕ → ℝ}

/-! ### The mirror descent learner -/

section MirrorDescent

variable [p.HolderConjugate q]

variable (p q) in
/-- The **`p`-norm mirror descent learner** on `K ⊆ PiLp p (fun _ : α ↦ ℝ)` with learning rates `η`
[Ora, Section 6.7]: mirror descent with the potential `‖·‖ ^ 2 / 2`, whose derivative at `x` is the
linear form with the vector of coefficients `dualityMap p q x`, started at `0`. It is intended for
Hölder conjugate exponents `p, q ≠ ∞`. -/
noncomputable def pNorm (K : Set (PiLp p fun _ : α ↦ ℝ)) (η : ℕ → ℝ) :
    OnlineLearner C (PiLp p (fun _ : α ↦ ℝ) →L[ℝ] ℝ) (PiLp p fun _ : α ↦ ℝ) :=
  mirrorDescent K (fun x ↦ ‖x‖ ^ 2 / 2)
    (fun x ↦ PiLp.dualEquiv ℝ α q p (PiLp.dualityMap p q x)) η 0

lemma pNorm_def : pNorm (C := C) p q K η = mirrorDescent K (fun x ↦ ‖x‖ ^ 2 / 2)
    (fun x ↦ PiLp.dualEquiv ℝ α q p (PiLp.dualityMap p q x)) η 0 := (rfl)

/-- The first play of the `p`-norm mirror descent learner is `0`. -/
@[simp]
lemma run_pNorm_zero (ctx : ℕ → C) (y : ℕ → PiLp p (fun _ : α ↦ ℝ) →L[ℝ] ℝ) :
    (pNorm p q K η).run ctx y 0 = 0 := by
  rw [pNorm_def, run_mirrorDescent_zero]

/-- The plays of the `p`-norm mirror descent learner on a set `K` that contains `0` lie in `K`. -/
lemma run_pNorm_mem (h0 : 0 ∈ K) (ctx : ℕ → C) (y : ℕ → PiLp p (fun _ : α ↦ ℝ) →L[ℝ] ℝ)
    (t : ℕ) : (pNorm p q K η).run ctx y t ∈ K := by
  rw [pNorm_def]
  exact run_mirrorDescent_mem h0 ctx y t

omit [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] in
private lemma toReal_sub_one_pos (hp : 1 < p) (hp₂ : p ≤ 2) : 0 < p.toReal - 1 := by
  rw [sub_pos, ← ENNReal.toReal_one]
  exact ENNReal.toReal_strict_mono (ne_top_of_le_ne_top ENNReal.ofNat_ne_top hp₂) hp

omit [Fact (1 ≤ q)] [p.HolderConjugate q] in
private lemma lowerSemicontinuousOn_norm_sq_div_two :
    LowerSemicontinuousOn (fun x : PiLp p (fun _ : α ↦ ℝ) ↦ ‖x‖ ^ 2 / 2) K :=
  (Continuous.continuousOn (by fun_prop)).lowerSemicontinuousOn

omit [Fact (1 ≤ q)] [p.HolderConjugate q] in
/-- On a closed convex set, the mirror descent steps for the potential `‖·‖ ^ 2 / 2` exist. -/
private lemma exists_isMirrorDescentStep_norm_sq_div_two_pNorm (hK : IsClosed K) (hKc : Convex ℝ K)
    (hK_ne : K.Nonempty) (hp : 1 < p) (hp₂ : p ≤ 2) (η : ℝ)
    (y : PiLp p (fun _ : α ↦ ℝ) →L[ℝ] ℝ) (a : PiLp p fun _ : α ↦ ℝ)
    (F' : PiLp p (fun _ : α ↦ ℝ) →L[ℝ] ℝ) :
    ∃ x, IsMirrorDescentStep K (fun x ↦ ‖x‖ ^ 2 / 2) η y a F' x :=
  exists_isMirrorDescentStep_of_strongConvexOn hK hK_ne
    (PiLp.strongConvexOn_norm_sq_div_two hp₂ hKc) (toReal_sub_one_pos hp hp₂)
    lowerSemicontinuousOn_norm_sq_div_two η y a F'

/-- **The `p`-norm mirror descent learner plays mirror descent.** Let `1 < p ≤ 2` and let `K` be a
closed convex set that contains `0`. Then each play of the learner is a mirror descent step on `K`
from the previous one, with the potential `‖·‖ ^ 2 / 2`. -/
theorem isMirrorDescentStep_run_pNorm (hK : IsClosed K) (hKc : Convex ℝ K) (h0 : 0 ∈ K)
    (hp : 1 < p) (hp₂ : p ≤ 2) (ctx : ℕ → C) (y : ℕ → PiLp p (fun _ : α ↦ ℝ) →L[ℝ] ℝ) (t : ℕ) :
    IsMirrorDescentStep K (fun x ↦ ‖x‖ ^ 2 / 2) (η t) (y t) ((pNorm p q K η).run ctx y t)
      (PiLp.dualEquiv ℝ α q p (PiLp.dualityMap p q ((pNorm p q K η).run ctx y t)))
      ((pNorm p q K η).run ctx y (t + 1)) := by
  rw [pNorm_def]
  exact isMirrorDescentStep_run_mirrorDescent ctx y
    (exists_isMirrorDescentStep_norm_sq_div_two_pNorm hK hKc ⟨0, h0⟩ hp hp₂ _ _ _ _)

/-- **The unconstrained `p`-norm algorithm in closed form** [Ora, Section 6.7]. For Hölder conjugate
`p, q ≠ ∞`, the play of round `t` of the `p`-norm mirror descent learner on the whole space is
`dualityMap q p (-∑ s < t, η s • g s)`, where `g s` is the vector of the coefficients of the loss
`y s`. -/
theorem run_pNorm_univ (hp : p ≠ ∞) (hq : q ≠ ∞) (ctx : ℕ → C)
    (y : ℕ → PiLp p (fun _ : α ↦ ℝ) →L[ℝ] ℝ) (t : ℕ) :
    (pNorm p q Set.univ η).run ctx y t =
      PiLp.dualityMap q p (-∑ s ∈ range t, η s • (PiLp.dualEquiv ℝ α q p).symm (y s)) := by
  have : q.HolderConjugate p := .symm
  induction t with
  | zero => simp
  | succ t ih =>
    -- the unconstrained step exists, so the learner plays it
    have h_ex := (isMirrorDescentStep_univ_norm_sq_div_two_iff hp hq (η := η t) (y := y t)
      (a := (pNorm p q Set.univ η).run ctx y t)).2 rfl
    rw [pNorm_def] at ih h_ex ⊢
    have h_step := isMirrorDescentStep_run_mirrorDescent ctx y ⟨_, h_ex⟩
    rw [(isMirrorDescentStep_univ_norm_sq_div_two_iff hp hq).1 h_step, ih,
      PiLp.dualityMap_dualityMap hq hp, sum_range_succ, neg_add, sub_eq_add_neg]

/-- **Regret of the `p`-norm algorithm** [Ora, Section 6.7]. Let `1 < p ≤ 2`, let `K` be a closed
convex set that contains `0`, bounded or not, and let `η > 0`. For every sequence of linear losses
`y`, every horizon `n` and every `u ∈ K`, the plays `x` of the `p`-norm mirror descent learner with
the constant learning rate `η` satisfy
`∑ t < n, y t (x t - u) ≤ ‖u‖ ^ 2 / (2 η) + η / (2 (p - 1)) * ∑ t < n, ‖y t‖ ^ 2`,
where `‖y t‖` is the dual norm, the `q`-norm of the coefficients of `y t`
(`PiLp.norm_sum_smul_proj`). -/
theorem hasRegretBound_pNorm (hK : IsClosed K) (hKc : Convex ℝ K) (h0 : 0 ∈ K) (hp : 1 < p)
    (hp₂ : p ≤ 2) {η : ℝ} (hη : 0 < η) :
    (pNorm (C := C) p q K fun _ ↦ η).HasRegretBound (fun y x ↦ y x) (fun _ _ ↦ True) K
      (fun n _ y u ↦ ‖u‖ ^ 2 / (2 * η) +
        η / (2 * (p.toReal - 1)) * ∑ t ∈ range n, ‖y t‖ ^ 2) := by
  have hq_top : q ≠ ∞ :=
    have : q.HolderConjugate p := .symm
    ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).2 hp).ne
  have hp_top : p ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofNat_ne_top hp₂
  rw [pNorm_def]
  refine (hasRegretBound_mirrorDescent_of_strongConvexOn
    (PiLp.strongConvexOn_norm_sq_div_two hp₂ hKc) (toReal_sub_one_pos hp hp₂)
    (fun x _ ↦ (PiLp.hasFDerivAt_norm_sq_div_two hp_top hq_top x).hasFDerivWithinAt)
    (fun η y a _ ↦ exists_isMirrorDescentStep_norm_sq_div_two_pNorm hK hKc ⟨0, h0⟩ hp hp₂ η y a _)
    h0 hη).mono (fun _ _ ↦ id) subset_rfl fun n _ y u _ _ ↦ le_of_eq ?_
  -- the divergence from `0` is `‖u‖ ^ 2 / 2`
  simp [bregDiv, div_div]

end MirrorDescent

/-! ### Anytime bounds of FTRL -/

section FTRL

variable {x₀ : PiLp p fun _ : α ↦ ℝ}

omit [Fact (1 ≤ q)] in
/-- On a closed convex set, the plays of FTRL with the potential `‖·‖ ^ 2 / 2` exist. -/
private lemma exists_isFTRLPlay_norm_sq_div_two (hK : IsClosed K) (hKc : Convex ℝ K) (hp : 1 < p)
    (hp₂ : p ≤ 2) (hK_ne : K.Nonempty) (η : ℝ) (y : ℕ → PiLp p (fun _ : α ↦ ℝ) →L[ℝ] ℝ) (t : ℕ) :
    ∃ x, IsFTRLPlay K (fun x ↦ ‖x‖ ^ 2 / 2) η y t x := by
  obtain ⟨a, ha⟩ := exists_ftrl_of_strongConvexOn hK hK_ne
    (PiLp.strongConvexOn_norm_sq_div_two hp₂ hKc) (toReal_sub_one_pos hp hp₂)
    lowerSemicontinuousOn_norm_sq_div_two η y
  exact ⟨a t, ha t⟩

/-- **Anytime regret of FTRL with the `p`-norm potential.** Let `1 < p ≤ 2`, let `K` be a closed
convex set, bounded or not, and let the learning rates `η t > 0` be nonincreasing. For every
sequence of linear losses `y`, every horizon `n` and every `u ∈ K`, the plays `x` of the FTRL
learner on `K` with the potential `‖·‖ ^ 2 / 2` satisfy
`∑ t < n, y t (x t - u) ≤ ‖u‖ ^ 2 / (2 η (n - 1)) + ∑ t < n, η t / (2 (p - 1)) * ‖y t‖ ^ 2`,
where `‖y t‖` is the dual norm. -/
theorem hasRegretBound_ftrl_norm_sq_div_two (hK : IsClosed K) (hKc : Convex ℝ K) (hp : 1 < p)
    (hp₂ : p ≤ 2) (hη : ∀ t, 0 < η t) (hη_anti : Antitone η) :
    (ftrl (C := C) K (fun x ↦ ‖x‖ ^ 2 / 2) η x₀).HasRegretBound (fun y x ↦ y x) (fun _ _ ↦ True) K
      (fun n _ y u ↦ ‖u‖ ^ 2 / (2 * η (n - 1)) +
        ∑ t ∈ range n, η t / (2 * (p.toReal - 1)) * ‖y t‖ ^ 2) := by
  refine (hasRegretBound_ftrl_of_strongConvexOn_of_isClosed hK
    lowerSemicontinuousOn_norm_sq_div_two (PiLp.strongConvexOn_norm_sq_div_two hp₂ hKc)
    (toReal_sub_one_pos hp hp₂) hη hη_anti).mono (fun _ _ ↦ id) subset_rfl fun n _ y u _ _ ↦ ?_
  have := hη (n - 1)
  rw [← div_div]
  gcongr
  exact sub_le_self _ (by positivity)

/-- The bound of `hasRegretBound_ftrl_norm_sq_div_two_inv_sqrt` with any `m ∈ (0, p - 1]` in place
of `p - 1`, in the learning rates and in the bound. -/
private lemma hasRegretBound_ftrl_norm_sq_div_two_of_le (hK : IsClosed K) (hKc : Convex ℝ K)
    (hp : 1 < p) (hp₂ : p ≤ 2) {m L c : ℝ} (hm : 0 < m) (hmp : m ≤ p.toReal - 1) (hL : 0 < L)
    (hc : 0 < c) :
    (ftrl (C := C) K (fun x ↦ ‖x‖ ^ 2 / 2)
      (fun t ↦ c * √(m / 2) / (L * √((t : ℝ) + 1))) x₀).HasRegretBound (fun y x ↦ y x)
      (fun _ y ↦ ‖y‖ ≤ L) K (fun n _ _ u ↦ L * √(n / (2 * m)) * (‖u‖ ^ 2 / c + c)) := by
  have h_rate : c * √(m / 2) = √(m * (c ^ 2 / 2)) := by
    rw [mul_div_left_comm, Real.sqrt_mul (by positivity), Real.sqrt_sq hc.le]
  rw [h_rate]
  refine (hasRegretBound_ftrl_of_strongConvexOn_inv_sqrt
    ((PiLp.strongConvexOn_norm_sq_div_two hp₂ hKc).mono hmp) hm (by positivity) hL
    (exists_isFTRLPlay_norm_sq_div_two hK hKc hp hp₂)).mono (fun _ _ ↦ id) subset_rfl
    fun n _ y u _ _ ↦ ?_
  calc L * √(n / m) * ((‖u‖ ^ 2 / 2 - _) / √(c ^ 2 / 2) + √(c ^ 2 / 2))
    _ ≤ L * √(n / m) * (‖u‖ ^ 2 / 2 / √(c ^ 2 / 2) + √(c ^ 2 / 2)) := by
      gcongr
      exact sub_le_self _ (by positivity)
    _ = L * √(n / (2 * m)) * (‖u‖ ^ 2 / c + c) := by
      rw [Real.sqrt_div' _ zero_le_two, Real.sqrt_sq hc.le, mul_comm 2 m, ← div_div,
        Real.sqrt_div' _ zero_le_two]
      field_simp
      rw [Real.sq_sqrt zero_le_two]
      ring

/-- **Anytime regret of FTRL with the `p`-norm potential for bounded losses.** Let `1 < p ≤ 2`, let
`K` be a closed convex set, bounded or not, and let `L, c > 0`. With the learning rates
`η t = c √((p - 1) / 2) / (L √(t + 1))`, for every sequence of linear losses `y` of dual norm at
most `L`, every horizon `n` and every `u ∈ K`, the plays `x` of the FTRL learner on `K` with the
potential `‖·‖ ^ 2 / 2` satisfy
`∑ t < n, y t (x t - u) ≤ L √(n / (2 (p - 1))) (‖u‖ ^ 2 / c + c)`.
On the closed ball of radius `c`, this is at most `√2 c L √(n / (p - 1))`. -/
theorem hasRegretBound_ftrl_norm_sq_div_two_inv_sqrt (hK : IsClosed K) (hKc : Convex ℝ K)
    (hp : 1 < p) (hp₂ : p ≤ 2) {L c : ℝ} (hL : 0 < L) (hc : 0 < c) :
    (ftrl (C := C) K (fun x ↦ ‖x‖ ^ 2 / 2)
      (fun t ↦ c * √((p.toReal - 1) / 2) / (L * √((t : ℝ) + 1))) x₀).HasRegretBound
      (fun y x ↦ y x) (fun _ y ↦ ‖y‖ ≤ L) K
      (fun n _ _ u ↦ L * √(n / (2 * (p.toReal - 1))) * (‖u‖ ^ 2 / c + c)) :=
  hasRegretBound_ftrl_norm_sq_div_two_of_le hK hKc hp hp₂ (toReal_sub_one_pos hp hp₂) le_rfl hL hc

end FTRL

/-! ### Logarithmic dependence on the dimension -/

section LogCard

variable [p.HolderConjugate q]

omit [Fact (1 ≤ p)] [Fact (1 ≤ q)] in
/-- The exponent `p` conjugate to `q = 2 log k` satisfies `1 < p ≤ 2` and
`1 / (2 log k) ≤ p - 1`. -/
private lemma exponent_bounds (hk : 3 ≤ Fintype.card α)
    (hq : q.toReal = 2 * log (Fintype.card α)) :
    1 < p ∧ p ≤ 2 ∧ (2 * log (Fintype.card α))⁻¹ ≤ p.toReal - 1 := by
  have hlog := one_le_log_natCast_of_three_le hk
  have : q.HolderConjugate p := .symm
  have hq_top : q ≠ ∞ := fun h ↦ by
    rw [h, ENNReal.toReal_top] at hq
    linarith
  have hp : 1 < p := (ENNReal.HolderConjugate.lt_top_iff_one_lt q p).1 hq_top.lt_top
  have hp_top : p ≠ ∞ := (ENNReal.HolderConjugate.lt_top_iff_one_lt p q).2 (by
    rw [← ENNReal.toReal_lt_toReal ENNReal.one_ne_top hq_top, ENNReal.toReal_one]
    linarith) |>.ne
  have h := ENNReal.HolderConjugate.toReal_of_ne_top (p := p) (q := q) hp_top hq_top
  -- `p - 1 = p / q`
  have h_eq : p.toReal - 1 = p.toReal * (2 * log (Fintype.card α))⁻¹ := by
    rw [← hq, ← div_eq_mul_inv, h.div_conj_eq_sub_one]
  have h_inv : (2 * log (Fintype.card α))⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    gcongr
    linarith
  have h_inv_pos : 0 < (2 * log (Fintype.card α))⁻¹ := by positivity
  refine ⟨hp, ?_, ?_⟩
  · rw [← ENNReal.toReal_le_toReal hp_top ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat]
    nlinarith [h.pos]
  · rw [h_eq]
    exact le_mul_of_one_le_left h_inv_pos.le h.lt.le

omit [Fact (1 ≤ q)] in
/-- For `q = 2 log k`, a linear loss whose coefficients are bounded by `L` has dual norm at most
`√e L`, since `k ^ (1 / q) = √e`. -/
private lemma opNorm_le_sqrt_exp_one_mul [DecidableEq α] (hk : 3 ≤ Fintype.card α)
    (hq : q.toReal = 2 * log (Fintype.card α)) {L : ℝ} (hL : 0 ≤ L)
    {y : PiLp p (fun _ : α ↦ ℝ) →L[ℝ] ℝ} (hy : ∀ a, |y (PiLp.single p a 1)| ≤ L) :
    ‖y‖ ≤ √(exp 1) * L := by
  have hlog := one_le_log_natCast_of_three_le hk
  have : q.HolderConjugate p := .symm
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  refine (PiLp.opNorm_le_card_rpow_mul q y hL hy).trans_eq ?_
  rw [one_div, ENNReal.toReal_inv, hq, rpow_def_of_pos (by positivity), ← exp_half]
  congr 2
  field_simp

/-- **The `p`-norm algorithm with `q = 2 log k`** [Ora, Section 6.7]. Let `k ≥ 3` be the cardinality
of `α`, let `p` be the Hölder conjugate of `q = 2 log k`, let `K` be a closed convex set that
contains `0`, and let `L, c > 0`. For linear losses `y t` with coefficients bounded by `L` in
absolute value, the regret after `n` rounds of `p`-norm mirror descent with the learning rate
`η = c / (L √(2 e n log k))` against every `u ∈ K` is at most
`√(2 e n log k) / 2 * L (‖u‖₁ ^ 2 / c + c)`, with `‖u‖₁ = ∑ a, |u a|`. -/
theorem regret_run_pNorm_le_sqrt_log_card [DecidableEq α] (hK : IsClosed K) (hKc : Convex ℝ K)
    (h0 : 0 ∈ K) (hk : 3 ≤ Fintype.card α) (hq : q.toReal = 2 * log (Fintype.card α)) {L c : ℝ}
    (hL : 0 < L) (hc : 0 < c) {n : ℕ} (ctx : ℕ → C) {y : ℕ → PiLp p (fun _ : α ↦ ℝ) →L[ℝ] ℝ}
    (hy : ∀ t < n, ∀ a, |y t (PiLp.single p a 1)| ≤ L) {u : PiLp p fun _ : α ↦ ℝ} (hu : u ∈ K) :
    regret (fun t x ↦ y t x) ((pNorm p q K
        fun _ ↦ c / (L * √(2 * exp 1 * n * log (Fintype.card α)))).run ctx y) u n ≤
      √(2 * exp 1 * n * log (Fintype.card α)) / 2 * L * ((∑ a, |u a|) ^ 2 / c + c) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [regret_zero]
  obtain ⟨hp, hp₂, hpq⟩ := exponent_bounds (p := p) hk hq
  have hlog := one_le_log_natCast_of_three_le hk
  set l := log (Fintype.card α)
  set S := √(2 * exp 1 * n * l) with hS_def
  have hS : 0 < S := by positivity
  have hS_sq : S ^ 2 = 2 * exp 1 * n * l := Real.sq_sqrt (by positivity)
  have hu_norm : ‖u‖ ≤ ∑ a, |u a| := PiLp.norm_le_sum_norm u
  have h_sum : ∑ t ∈ range n, ‖y t‖ ^ 2 ≤ n * (exp 1 * L ^ 2) := by
    calc ∑ t ∈ range n, ‖y t‖ ^ 2
    _ ≤ ∑ t ∈ range n, (√(exp 1) * L) ^ 2 := by
      gcongr with t ht
      exact opNorm_le_sqrt_exp_one_mul hk hq hL.le (hy t (mem_range.1 ht))
    _ = n * (exp 1 * L ^ 2) := by
      rw [sum_const, card_range, nsmul_eq_mul, mul_pow, Real.sq_sqrt (exp_pos 1).le]
  have h_inv : (p.toReal - 1)⁻¹ ≤ 2 * l := inv_le_of_inv_le₀ (by positivity) hpq
  calc regret (fun t x ↦ y t x) ((pNorm p q K fun _ ↦ c / (L * S)).run ctx y) u n
    _ ≤ ‖u‖ ^ 2 / (2 * (c / (L * S))) +
        c / (L * S) / (2 * (p.toReal - 1)) * ∑ t ∈ range n, ‖y t‖ ^ 2 :=
      (hasRegretBound_pNorm hK hKc h0 hp hp₂ (by positivity)).regret_le (fun _ _ ↦ trivial) hu
    _ = ‖u‖ ^ 2 / (2 * (c / (L * S))) +
        c / (L * S) / 2 * ((p.toReal - 1)⁻¹ * ∑ t ∈ range n, ‖y t‖ ^ 2) := by
      rw [div_mul_eq_div_div (c / (L * S)), div_eq_mul_inv _ (p.toReal - 1), mul_assoc]
    _ ≤ (∑ a, |u a|) ^ 2 / (2 * (c / (L * S))) +
        c / (L * S) / 2 * (2 * l * (n * (exp 1 * L ^ 2))) := by gcongr
    _ = (∑ a, |u a|) ^ 2 / (2 * (c / (L * S))) + c / (L * S) / 2 * (S ^ 2 * L ^ 2) := by
      rw [hS_sq]
      ring
    _ = S / 2 * L * ((∑ a, |u a|) ^ 2 / c + c) := by
      field_simp

omit [Fact (1 ≤ q)] in
/-- **Anytime regret of FTRL with the `p`-norm potential and `q = 2 log k`.** Let `k ≥ 3` be the
cardinality of `α`, let `p` be the Hölder conjugate of `q = 2 log k`, let `K` be a closed convex
set, and let `L, c > 0`. With the learning rates `η t = c / (2 L √(e (t + 1) log k))`, for every
sequence of linear losses `y` with coefficients bounded by `L` in absolute value, every horizon `n`
and every `u ∈ K`, the regret of the FTRL learner on `K` with the potential `‖·‖ ^ 2 / 2` is at most
`√(e n log k) * L (‖u‖₁ ^ 2 / c + c)`, with `‖u‖₁ = ∑ a, |u a|`. This is `√2` times the bound of
`regret_run_pNorm_le_sqrt_log_card`, whose learning rate depends on the horizon. -/
theorem hasRegretBound_ftrl_norm_sq_div_two_sqrt_log_card [DecidableEq α] (hK : IsClosed K)
    (hKc : Convex ℝ K) (hk : 3 ≤ Fintype.card α) (hq : q.toReal = 2 * log (Fintype.card α))
    {L c : ℝ} (hL : 0 < L) (hc : 0 < c) {x₀ : PiLp p fun _ : α ↦ ℝ} :
    (ftrl (C := C) K (fun x ↦ ‖x‖ ^ 2 / 2)
      (fun t ↦ c / (2 * L * √(exp 1 * (t + 1) * log (Fintype.card α)))) x₀).HasRegretBound
      (fun y x ↦ y x) (fun _ y ↦ ∀ a, |y (PiLp.single p a 1)| ≤ L) K
      (fun n _ _ u ↦ √(exp 1 * n * log (Fintype.card α)) * L * ((∑ a, |u a|) ^ 2 / c + c)) := by
  obtain ⟨hp, hp₂, hpq⟩ := exponent_bounds (p := p) hk hq
  have hlog := one_le_log_natCast_of_three_le hk
  set l := log (Fintype.card α)
  have hl : 0 < √l := Real.sqrt_pos.2 (by positivity)
  -- the learning rates are those of the modulus `1 / (2 log k)` and of losses of norm `√e L`
  have h_rate : (fun t : ℕ ↦ c / (2 * L * √(exp 1 * (t + 1) * l))) =
      fun t : ℕ ↦ c * √((2 * l)⁻¹ / 2) / (√(exp 1) * L * √((t : ℝ) + 1)) := by
    ext t
    have h_sqrt : √((2 * l)⁻¹ / 2) = (2 * √l)⁻¹ := by
      rw [show (2 * l)⁻¹ / 2 = (2 ^ 2 * l)⁻¹ by ring, Real.sqrt_inv, Real.sqrt_mul (by positivity),
        Real.sqrt_sq zero_le_two]
    rw [h_sqrt, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    field_simp
  rw [h_rate]
  refine (hasRegretBound_ftrl_norm_sq_div_two_of_le hK hKc hp hp₂ (by positivity) hpq
    (by positivity) hc).mono (fun _ _ ↦ opNorm_le_sqrt_exp_one_mul hk hq hL.le) subset_rfl
    fun n _ _ u _ _ ↦ ?_
  have h_sqrt : √(exp 1) * L * √(n / (2 * (2 * l)⁻¹)) = √(exp 1 * n * l) * L := by
    rw [show (n : ℝ) / (2 * (2 * l)⁻¹) = n * l by field_simp, mul_assoc (exp 1),
      Real.sqrt_mul (exp_pos 1).le (n * l)]
    ring
  rw [h_sqrt]
  gcongr
  exact PiLp.norm_le_sum_norm u

end LogCard

end OnlineLearner

end LMLExplore.OnlineLearning
