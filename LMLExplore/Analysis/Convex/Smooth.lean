/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Convex.Bregman.Basic
public import LeanMachineLearning.ForMathlib.Analysis.Convex.Subgradient.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
import LMLExplore.Analysis.Convex.Subgradient
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Affine.AddTorsor

/-!
# Smooth functions, the descent lemma and self-bounded functions

A function `f : E → F` on a real normed space is `s`-smooth on a set `V`, in the sense of convex
optimization [Ora, Definition 4.22], if it is differentiable on an open set containing `V` and its
derivative is `s`-Lipschitz on `V` for the operator norm: `‖f' x - f' y‖ ≤ s * ‖x - y‖`. This is
not smoothness in the sense of `ContDiff`.

On a convex set, the first-order Taylor expansion of such a function is accurate up to a quadratic
term: the Bregman divergence `D_f(y, x) = f y - f x - f' x (y - x)` satisfies
`‖D_f(y, x)‖ ≤ s / 2 * ‖y - x‖ ^ 2` [Nes18, Lemma 1.2.3]. For a real function its upper half,
`f y ≤ f x + f' x (y - x) + s / 2 * ‖y - x‖ ^ 2`, is the **descent lemma** of smooth optimization.

The bound is first proved for a derivative within the set at its points, with no open set around
it. This covers sets with empty interior, such as the simplex in `α → ℝ`, on which the inexact
mirror descent analysis of [SSKM26, Lemma 22, Theorem 2] uses it.

A function bounded below that is `s`-smooth on the whole space has small gradients near its
infimum: `‖f' x‖ ^ 2 ≤ 2 * s * (f x - inf f)`. Only the upper half of the descent lemma is used,
so the bound holds for every function bounded below with a quadratic upper bound
`f y ≤ f x + d (y - x) + s / 2 * ‖y - x‖ ^ 2` at `x`, with `d` in place of `f' x`, even where it is
not differentiable.
Functions with this property for all their subgradients within a set are called **self-bounded**
[Ora, Definition 4.26]; for nonnegative losses it bounds the squared gradients by the losses
themselves, which turns regret bounds in `∑ t, ‖g t‖ ^ 2` into `L⋆` bounds in the losses of the
best comparator [Ora, Theorem 4.30].

The proof of `Convex.norm_bregDiv_le_mul_norm_sub_sq` and its within-set form are adapted from the
formalization in the paper project RemyDegenne/Schlisselberg2026Hidden
(<https://github.com/RemyDegenne/Schlisselberg2026Hidden>, file
`Schlisselberg2026Hidden/ForLMLExplore/Analysis/Convex/Smooth.lean`, commit
`b08c8189133af6a5a8578c04ff6ae061acbdec60`, Apache-2.0).

## Main definitions

* `LMLExplore.SmoothOn V s f`: `f` is differentiable on an open set containing `V` and
  `fderiv ℝ f` is `s`-Lipschitz on `V`.
* `LMLExplore.SelfBoundedOn V s f`: `f` is bounded below on `V` and every subgradient `g` within
  `V` at `x ∈ V` satisfies `‖g‖ ^ 2 ≤ 2 * s * (f x - inf_V f)`.

## Main statements

* `Convex.norm_bregDiv_le_mul_norm_sub_sq`: for a family `f'` of derivatives of `f` within a
  convex set `K`, `s`-Lipschitz on `K`, `‖D_f(y, x)‖ ≤ s / 2 * ‖y - x‖ ^ 2` for `x, y ∈ K`.
* `Convex.bregDiv_le_mul_norm_sub_sq`: the descent lemma in that setting, for a real function.
* `LMLExplore.SmoothOn.norm_bregDiv_le_mul_norm_sub_sq`: `‖D_f(y, x)‖ ≤ s / 2 * ‖y - x‖ ^ 2` for an
  `s`-smooth function on a convex set, with `fderiv`. For `F = ℝ` this is the two-sided bound
  `|D_f(y, x)| ≤ s / 2 * ‖y - x‖ ^ 2`.
* `LMLExplore.SmoothOn.bregDiv_le_mul_norm_sub_sq`: the descent lemma for an `s`-smooth real
  function on a convex set.
* `LMLExplore.norm_sq_le_of_forall_le_add_sq`: for `f` bounded below with
  `f y ≤ f x + d (y - x) + s / 2 * ‖y - x‖ ^ 2` for all `y`,
  `‖d‖ ^ 2 ≤ 2 * s * (f x - ⨅ y, f y)`.
* `LMLExplore.SmoothOn.le_add_fderiv_add_sq`: the descent lemma in the form
  `f y ≤ f x + fderiv ℝ f x (y - x) + s / 2 * ‖y - x‖ ^ 2`.
* `LMLExplore.SmoothOn.norm_fderiv_sq_le`: for `f` `s`-smooth on the whole space and bounded
  below, `‖fderiv ℝ f x‖ ^ 2 ≤ 2 * s * (f x - ⨅ y, f y)`.
* `LMLExplore.selfBoundedOn_univ_of_forall_le_add_sq`: a function bounded below with such a
  quadratic upper bound at every point is `s`-self-bounded, with no differentiability.
* `LMLExplore.selfBoundedOn_univ_comp_mul_of_forall_le_add_sq`: for `ψ : ℝ → ℝ` bounded below
  with such quadratic upper bounds, `w ↦ ψ (y * w)` is `s`-self-bounded for `|y| ≤ 1`.
* `LMLExplore.SmoothOn.selfBoundedOn_univ`: an `s`-smooth function bounded below is
  `s`-self-bounded.
* `LMLExplore.SelfBoundedOn.norm_sq_le_of_nonneg`: a nonnegative `s`-self-bounded function has
  `‖g‖ ^ 2 ≤ 2 * s * f x` for its subgradients `g` at `x`.

## References

* [Nes18] Y. Nesterov, *Lectures on Convex Optimization*, 2nd ed., Springer, 2018.
* [Ora] F. Orabona, *Online learning: a modern introduction using convex optimization*,
  arXiv:1912.13213v10, 2026.
* [SSKM26] O. Schlisselberg, U. Sherman, T. Koren and Y. Mansour, *The hidden cost of
  approximation in online mirror descent*, arXiv:2511.22283v2, 2026.
-/

public section

open Set AffineMap

open scoped NNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {K V W : Set E} {s t : ℝ≥0} {x y : E}

namespace Convex

/-- **Quadratic bound on the first-order Taylor remainder** [Nes18, Lemma 1.2.3]. Let `K` be
convex and let `f` have a derivative `f' z` within `K` at every `z ∈ K`, with `f'` `s`-Lipschitz
on `K`. Then for `x, y ∈ K`, the Bregman divergence `D_f(y, x) = f y - f x - f' x (y - x)`
satisfies `‖D_f(y, x)‖ ≤ s / 2 * ‖y - x‖ ^ 2`. -/
theorem norm_bregDiv_le_mul_norm_sub_sq (hK : Convex ℝ K) {f : E → F} {f' : E → E →L[ℝ] F}
    (hf : ∀ z ∈ K, HasFDerivWithinAt f (f' z) K z) (hf' : LipschitzOnWith s f' K) (hx : x ∈ K)
    (hy : y ∈ K) :
    ‖bregDiv f y x (f' x)‖ ≤ s / 2 * ‖y - x‖ ^ 2 := by
  -- restrict `f` to the segment `t ↦ lineMap x y t`, `t ∈ [0, 1]`, which `K` contains
  have hmaps : MapsTo (lineMap x y) (Icc (0 : ℝ) 1) K := fun t ht ↦ hK.lineMap_mem hx hy ht
  -- the remainder `g t = f (lineMap x y t) - f x - t • f' x (y - x)` has derivative
  -- `f' (lineMap x y t) (y - x) - f' x (y - x)`, and `g 1 = D_f(y, x)`
  set g : ℝ → F := fun t ↦ f (lineMap x y t) - f x - t • f' x (y - x) with hg_def
  have hg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt g (f' (lineMap x y t) (y - x) - f' x (y - x)) (Icc 0 1) t := by
    have h1 : HasDerivWithinAt (f ∘ lineMap x y) (f' (lineMap x y t) (y - x)) (Icc 0 1) t :=
      (hf _ (hmaps ht)).comp_hasDerivWithinAt t hasDerivWithinAt_lineMap hmaps
    have h2 := ((hasDerivAt_id t).smul_const (f' x (y - x))).hasDerivWithinAt (s := Icc 0 1)
    rw [one_smul] at h2
    exact (h1.sub_const (f x)).fun_sub h2
  have hg_right (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
      HasDerivWithinAt g (f' (lineMap x y t) (y - x) - f' x (y - x)) (Ici t) t :=
    (hg t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1))
  -- the derivative of the remainder is at most `s t ‖y - x‖²` in norm, the derivative of the
  -- bound `s / 2 * t ^ 2 * ‖y - x‖ ^ 2`
  have h_bound (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
      ‖f' (lineMap x y t) (y - x) - f' x (y - x)‖ ≤ s * t * ‖y - x‖ ^ 2 := by
    rw [← sub_apply]
    calc ‖(f' (lineMap x y t) - f' x) (y - x)‖
    _ ≤ ‖f' (lineMap x y t) - f' x‖ * ‖y - x‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ s * dist (lineMap x y t) x * ‖y - x‖ := by
      rw [← dist_eq_norm]
      gcongr
      exact hf'.dist_le_mul _ (hmaps (Ico_subset_Icc_self ht)) _ hx
    _ = s * t * ‖y - x‖ ^ 2 := by
      rw [dist_lineMap_left, Real.norm_of_nonneg ht.1, dist_eq_norm']
      ring
  have hB (t : ℝ) : HasDerivAt (fun t ↦ s / 2 * t ^ 2 * ‖y - x‖ ^ 2) (s * t * ‖y - x‖ ^ 2) t := by
    convert ((hasDerivAt_pow 2 t).const_mul ((s : ℝ) / 2)).mul_const (‖y - x‖ ^ 2) using 1
    ring
  have h_main := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun t ht ↦ (hg t ht).continuousWithinAt) hg_right (by simp [hg_def]) hB h_bound
    (right_mem_Icc.mpr zero_le_one)
  have h_one : g 1 = bregDiv f y x (f' x) := by
    simp [hg_def, bregDiv]
  rwa [h_one, one_pow, mul_one] at h_main

/-- **The descent lemma** [Nes18, Lemma 1.2.3]. Let `K` be convex and let `f` have a derivative
`f' z` within `K` at every `z ∈ K`, with `f'` `s`-Lipschitz on `K`. Then for `x, y ∈ K`,
`f y ≤ f x + f' x (y - x) + s / 2 * ‖y - x‖ ^ 2`, in the form
`D_f(y, x) ≤ s / 2 * ‖y - x‖ ^ 2` of the Bregman divergence. -/
theorem bregDiv_le_mul_norm_sub_sq (hK : Convex ℝ K) {f : E → ℝ} {f' : E → E →L[ℝ] ℝ}
    (hf : ∀ z ∈ K, HasFDerivWithinAt f (f' z) K z) (hf' : LipschitzOnWith s f' K) (hx : x ∈ K)
    (hy : y ∈ K) :
    bregDiv f y x (f' x) ≤ s / 2 * ‖y - x‖ ^ 2 :=
  (le_abs_self _).trans (hK.norm_bregDiv_le_mul_norm_sub_sq hf hf' hx hy)

end Convex

namespace LMLExplore

/-- A function `f : E → F` is **`s`-smooth on `V`** [Ora, Definition 4.22] if it is
differentiable on an open set containing `V` and its derivative `fderiv ℝ f` is `s`-Lipschitz on
`V`, for the operator norm: `‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ s * ‖x - y‖` for `x, y ∈ V`. This is
smoothness in the sense of convex optimization, not `ContDiff`. -/
structure SmoothOn (V : Set E) (s : ℝ≥0) (f : E → F) : Prop where
  /-- `f` is differentiable on an open set containing `V`. -/
  exists_isOpen_differentiableOn : ∃ U, IsOpen U ∧ V ⊆ U ∧ DifferentiableOn ℝ f U
  /-- The derivative of `f` is `s`-Lipschitz on `V`. -/
  lipschitzOnWith : LipschitzOnWith s (fderiv ℝ f) V

namespace SmoothOn

variable {f : E → F}

/-- An `s`-smooth function on `V` is differentiable at every point of `V`. -/
theorem differentiableAt (hf : SmoothOn V s f) (hx : x ∈ V) : DifferentiableAt ℝ f x := by
  obtain ⟨U, hU, hVU, hfU⟩ := hf.exists_isOpen_differentiableOn
  exact hfU.differentiableAt (hU.mem_nhds (hVU hx))

/-- An `s`-smooth function on `V` is differentiable on `V`. -/
theorem differentiableOn (hf : SmoothOn V s f) : DifferentiableOn ℝ f V :=
  fun _ hx ↦ (hf.differentiableAt hx).differentiableWithinAt

/-- An `s`-smooth function on `V` is `s`-smooth on every subset of `V`. -/
theorem mono (hf : SmoothOn V s f) (hWV : W ⊆ V) : SmoothOn W s f where
  exists_isOpen_differentiableOn := by
    obtain ⟨U, hU, hVU, hfU⟩ := hf.exists_isOpen_differentiableOn
    exact ⟨U, hU, hWV.trans hVU, hfU⟩
  lipschitzOnWith := hf.lipschitzOnWith.mono hWV

/-- An `s`-smooth function is `t`-smooth for every `t ≥ s`. -/
protected theorem weaken (hf : SmoothOn V s f) (hst : s ≤ t) : SmoothOn V t f where
  exists_isOpen_differentiableOn := hf.exists_isOpen_differentiableOn
  lipschitzOnWith := hf.lipschitzOnWith.weaken hst

/-- **Quadratic bound on the first-order Taylor remainder** [Nes18, Lemma 1.2.3]. If `f` is
`s`-smooth on a convex set `V`, then for `x, y ∈ V`, the Bregman divergence
`D_f(y, x) = f y - f x - fderiv ℝ f x (y - x)` satisfies `‖D_f(y, x)‖ ≤ s / 2 * ‖y - x‖ ^ 2`. -/
theorem norm_bregDiv_le_mul_norm_sub_sq (hf : SmoothOn V s f) (hV : Convex ℝ V) (hx : x ∈ V)
    (hy : y ∈ V) :
    ‖bregDiv f y x (fderiv ℝ f x)‖ ≤ s / 2 * ‖y - x‖ ^ 2 :=
  hV.norm_bregDiv_le_mul_norm_sub_sq
    (fun _ hz ↦ (hf.differentiableAt hz).hasFDerivAt.hasFDerivWithinAt) hf.lipschitzOnWith hx hy

/-- **The descent lemma** [Nes18, Lemma 1.2.3]. If `f` is `s`-smooth on a convex set `V`, then for
`x, y ∈ V`, `f y ≤ f x + fderiv ℝ f x (y - x) + s / 2 * ‖y - x‖ ^ 2`, in the form
`D_f(y, x) ≤ s / 2 * ‖y - x‖ ^ 2` of the Bregman divergence. -/
theorem bregDiv_le_mul_norm_sub_sq {f : E → ℝ} (hf : SmoothOn V s f) (hV : Convex ℝ V)
    (hx : x ∈ V) (hy : y ∈ V) :
    bregDiv f y x (fderiv ℝ f x) ≤ s / 2 * ‖y - x‖ ^ 2 :=
  (le_abs_self _).trans (hf.norm_bregDiv_le_mul_norm_sub_sq hV hx hy)

/-- **The descent lemma** [Nes18, Lemma 1.2.3]. If `f` is `s`-smooth on a convex set `V`, then for
`x, y ∈ V`, `f y ≤ f x + fderiv ℝ f x (y - x) + s / 2 * ‖y - x‖ ^ 2`. -/
theorem le_add_fderiv_add_sq {f : E → ℝ} (hf : SmoothOn V s f) (hV : Convex ℝ V) (hx : x ∈ V)
    (hy : y ∈ V) : f y ≤ f x + fderiv ℝ f x (y - x) + s / 2 * ‖y - x‖ ^ 2 := by
  -- unfold the Bregman divergence `D_f(y, x) = f y - f x - fderiv ℝ f x (y - x)`
  have h := hf.bregDiv_le_mul_norm_sub_sq hV hx hy
  rw [bregDiv] at h
  linarith

end SmoothOn

/-- A function is `s`-smooth on the whole space if and only if it is differentiable and its
derivative is `s`-Lipschitz. -/
@[simp]
theorem smoothOn_univ {f : E → F} :
    SmoothOn univ s f ↔ Differentiable ℝ f ∧ LipschitzWith s (fderiv ℝ f) := by
  refine ⟨fun hf ↦ ⟨fun x ↦ hf.differentiableAt (mem_univ x),
    lipschitzOnWith_univ.mp hf.lipschitzOnWith⟩, fun ⟨hd, hl⟩ ↦ ⟨?_, hl.lipschitzOnWith⟩⟩
  exact ⟨univ, isOpen_univ, subset_rfl, hd.differentiableOn⟩

/-- **The slope of a function under a quadratic upper bound.** If `f` is bounded below and, at
`x`, `f y ≤ f x + d (y - x) + s / 2 * ‖y - x‖ ^ 2` for every `y`, then
`‖d‖ ^ 2 ≤ 2 * s * (f x - ⨅ y, f y)`, where `‖d‖` is the dual norm. No differentiability is
assumed. -/
theorem norm_sq_le_of_forall_le_add_sq {f : E → ℝ} {d : E →L[ℝ] ℝ} (hbdd : BddBelow (range f))
    (hf : ∀ y, f y ≤ f x + d (y - x) + s / 2 * ‖y - x‖ ^ 2) :
    ‖d‖ ^ 2 ≤ 2 * s * (f x - ⨅ y, f y) := by
  set c := 2 * s * (f x - ⨅ y, f y)
  have hc : 0 ≤ c := by positivity [sub_nonneg.mpr (ciInf_le hbdd x)]
  -- along each direction `v`, `f` is bounded above by a quadratic in the step `r`, which stays
  -- above the infimum of `f`: its discriminant is nonpositive
  have h_dir (v : E) : (d v) ^ 2 ≤ c * ‖v‖ ^ 2 := by
    have h_quad (r : ℝ) : 0 ≤ s / 2 * ‖v‖ ^ 2 * (r * r) + d v * r + (f x - ⨅ y, f y) := by
      have h_up := hf (x + r • v)
      have h_inf := ciInf_le hbdd (x + r • v)
      simp only [add_sub_cancel_left, map_smul, smul_eq_mul, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs] at h_up
      nlinarith
    have := discrim_le_zero h_quad
    simp only [discrim, c] at this ⊢
    linarith
  -- hence `|d v| ≤ √c * ‖v‖` for every `v`, which bounds the operator norm
  have h_norm : ‖d‖ ≤ √c := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg c) fun v ↦ ?_
    rw [Real.norm_eq_abs, ← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_mul hc]
    exact Real.abs_le_sqrt (h_dir v)
  exact (Real.le_sqrt (norm_nonneg _) hc).mp h_norm

/-- **The gradient of a smooth function bounded below.** If `f` is `s`-smooth
on the whole space and bounded below, then `‖fderiv ℝ f x‖ ^ 2 ≤ 2 * s * (f x - ⨅ y, f y)` at
every `x`, where `‖fderiv ℝ f x‖` is the dual norm. -/
theorem SmoothOn.norm_fderiv_sq_le {f : E → ℝ} (hf : SmoothOn univ s f)
    (hbdd : BddBelow (range f)) (x : E) :
    ‖fderiv ℝ f x‖ ^ 2 ≤ 2 * s * (f x - ⨅ y, f y) :=
  norm_sq_le_of_forall_le_add_sq hbdd fun y ↦
    hf.le_add_fderiv_add_sq convex_univ (mem_univ x) (mem_univ y)

/-- A function `f : E → ℝ` is **`s`-self-bounded within `V`** [Ora, Definition 4.26] if it is
bounded below on `V` and every subgradient `g` of `f` within `V` at a point `x ∈ V` satisfies
`‖g‖ ^ 2 ≤ 2 * s * (f x - inf_V f)`, where `‖g‖` is the dual norm and `inf_V f = sInf (f '' V)`.
Subgradients are those of LML's `HasSubgradientWithinAt`. For a nonnegative function the bound
gives `‖g‖ ^ 2 ≤ 2 * s * f x` (`SelfBoundedOn.norm_sq_le_of_nonneg`), which is how it enters the
`L⋆` regret bounds of online learning [Ora, Theorem 4.30]. -/
structure SelfBoundedOn (V : Set E) (s : ℝ≥0) (f : E → ℝ) : Prop where
  /-- `f` is bounded below on `V`. -/
  bddBelow : BddBelow (f '' V)
  /-- The squared dual norm of every subgradient within `V` at `x ∈ V` is at most
  `2 * s * (f x - inf_V f)`. -/
  norm_sq_le : ∀ x ∈ V, ∀ g : E →L[ℝ] ℝ, HasSubgradientWithinAt f g V x →
    ‖g‖ ^ 2 ≤ 2 * s * (f x - sInf (f '' V))

namespace SelfBoundedOn

variable {f : E → ℝ}

/-- An `s`-self-bounded function within `V` is `t`-self-bounded for every `t ≥ s`. -/
protected theorem weaken (hf : SelfBoundedOn V s f) (hst : s ≤ t) : SelfBoundedOn V t f where
  bddBelow := hf.bddBelow
  norm_sq_le x hx g hg := by
    have h_inf : sInf (f '' V) ≤ f x := csInf_le hf.bddBelow (mem_image_of_mem f hx)
    calc ‖g‖ ^ 2 ≤ 2 * s * (f x - sInf (f '' V)) := hf.norm_sq_le x hx g hg
      _ ≤ 2 * t * (f x - sInf (f '' V)) := by gcongr

/-- For an `s`-self-bounded function within `V` that is nonnegative on `V`, every subgradient `g`
within `V` at `x ∈ V` satisfies `‖g‖ ^ 2 ≤ 2 * s * f x`. -/
theorem norm_sq_le_of_nonneg (hf : SelfBoundedOn V s f) (hf0 : ∀ y ∈ V, 0 ≤ f y) (hx : x ∈ V)
    {g : E →L[ℝ] ℝ} (hg : HasSubgradientWithinAt f g V x) : ‖g‖ ^ 2 ≤ 2 * s * f x := by
  have h_inf : 0 ≤ sInf (f '' V) :=
    le_csInf (image_nonempty.mpr ⟨x, hx⟩) (forall_mem_image.mpr hf0)
  nlinarith [hf.norm_sq_le x hx g hg, mul_nonneg (NNReal.coe_nonneg s) h_inf]

end SelfBoundedOn

/-- **Self-bounded functions from quadratic upper bounds.** Let `f` be bounded below and let
`f' x` satisfy `f y ≤ f x + f' x (y - x) + s / 2 * ‖y - x‖ ^ 2` for all `x` and `y`. Then `f` is
`s`-self-bounded within the whole space: its only subgradient at `x` is `f' x`, whose squared
norm is at most `2 * s * (f x - ⨅ y, f y)`. Neither convexity nor differentiability is assumed. -/
theorem selfBoundedOn_univ_of_forall_le_add_sq {f : E → ℝ} {f' : E → E →L[ℝ] ℝ}
    (hbdd : BddBelow (range f)) (hf : ∀ x y, f y ≤ f x + f' x (y - x) + s / 2 * ‖y - x‖ ^ 2) :
    SelfBoundedOn univ s f where
  bddBelow := by rwa [image_univ]
  norm_sq_le x _ g hg := by
    -- along each direction `v`, the upper bound gives `g v ≤ f' x v`, so `g = f' x`
    have h_le (v : E) : g v ≤ f' x v := by
      have h := hg.apply_sub_le_of_le_add_mul_add_sq convex_univ (mem_univ x)
        (mem_univ (x + v)) (c := f' x v) (C := s / 2 * ‖v‖ ^ 2) fun τ _ ↦ by
          have h_up := hf x (x + τ • (x + v - x))
          simp only [add_sub_cancel_left, map_smul, smul_eq_mul, norm_smul, Real.norm_eq_abs,
            mul_pow, sq_abs] at h_up ⊢
          linarith
      rwa [add_sub_cancel_left] at h
    have hg_eq : g = f' x :=
      ContinuousLinearMap.ext fun v ↦ le_antisymm (h_le v) (by simpa using h_le (-v))
    rw [hg_eq, image_univ, sInf_range]
    exact norm_sq_le_of_forall_le_add_sq hbdd (hf x)

/-- **Self-bounded functions of a scaled argument.** Let `ψ : ℝ → ℝ` be bounded below and let
`ψ' a` satisfy `ψ b ≤ ψ a + ψ' a * (b - a) + s / 2 * (b - a) ^ 2` for all `a` and `b`. Then for
every `y` with `|y| ≤ 1`, the function `w ↦ ψ (y * w)` is `s`-self-bounded within `ℝ`. -/
theorem selfBoundedOn_univ_comp_mul_of_forall_le_add_sq {ψ ψ' : ℝ → ℝ} {y : ℝ}
    (hbdd : BddBelow (range ψ))
    (hψ : ∀ a b, ψ b ≤ ψ a + ψ' a * (b - a) + s / 2 * (b - a) ^ 2) (hy : |y| ≤ 1) :
    SelfBoundedOn univ s (fun w ↦ ψ (y * w)) := by
  refine selfBoundedOn_univ_of_forall_le_add_sq
    (f' := fun m ↦ ContinuousLinearMap.toSpanSingleton ℝ (y * ψ' (y * m)))
    (hbdd.mono (range_comp_subset_range (y * ·) ψ)) fun m w ↦ ?_
  have h := hψ (y * m) (y * w)
  -- `|y| ≤ 1` shrinks the quadratic term
  have hy2 : s / 2 * (y ^ 2 * (w - m) ^ 2) ≤ s / 2 * (w - m) ^ 2 := by
    gcongr
    exact mul_le_of_le_one_left (sq_nonneg _) (sq_le_one_iff_abs_le_one y |>.mpr hy)
  rw [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]
  linear_combination h + hy2

/-- **Smooth functions are self-bounded** [Ora, Remark 4.27]. If `f` is `s`-smooth
on the whole space and bounded below, then it is `s`-self-bounded within the whole space: its only
subgradient at `x` is its derivative, whose squared norm is at most `2 * s * (f x - ⨅ y, f y)`.
No convexity is needed. -/
theorem SmoothOn.selfBoundedOn_univ {f : E → ℝ} (hf : SmoothOn univ s f)
    (hbdd : BddBelow (range f)) : SelfBoundedOn univ s f :=
  selfBoundedOn_univ_of_forall_le_add_sq (f' := fderiv ℝ f) hbdd fun x y ↦
    hf.le_add_fderiv_add_sq convex_univ (mem_univ x) (mem_univ y)

end LMLExplore

/-- On an open set `V`, a function is `s`-smooth if and only if it is differentiable on `V` and its
derivative is `s`-Lipschitz on `V`. -/
theorem IsOpen.smoothOn_iff (hV : IsOpen V) {f : E → F} :
    LMLExplore.SmoothOn V s f ↔ DifferentiableOn ℝ f V ∧ LipschitzOnWith s (fderiv ℝ f) V :=
  ⟨fun hf ↦ ⟨hf.differentiableOn, hf.lipschitzOnWith⟩,
    fun ⟨hd, hl⟩ ↦ ⟨⟨V, hV, subset_rfl, hd⟩, hl⟩⟩
