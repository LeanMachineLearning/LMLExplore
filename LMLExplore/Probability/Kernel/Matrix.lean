/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import TauCeti.Probability.Kernel.ClosedClass.Basic
public import TauCeti.Probability.Kernel.Matrix.Basic

import LMLExplore.Analysis.Matrix.LimitingMatrix

/-!
# The real transition matrix of a kernel on a finite space

A finite kernel `κ` on a finite space `α` with measurable singletons has the transition matrix
`κ.toMatrix : Matrix α α ℝ≥0` of Tau Ceti, with entries `κ a {b}`. Linear algebra over `ℝ`
(limiting and deviation matrices, resolvents `(1 - γ P)⁻¹`) works with its real image
`κ.toMatrix.map (↑)`. This file relates that real matrix to the kernel: its entries are the real
masses `(κ a).real {b}`, its `mulVec` is integration against `κ`, the matrix of `κ ^ n` is its
`n`-th power, and it is row-stochastic for a Markov kernel.

It also proves two facts on the *harmonic* functions of a Markov kernel, the functions `h` with
`κ h = h`, where `κ h` is the function `x ↦ ∫ y, h y ∂κ x`. The kernel can have several closed
communicating classes, and any period.
* Every function `f` is `h + (u - κ u)` for a harmonic function `h` and some function `u`. This is
  the Poisson equation `u - κ u = f - h`, with a harmonic function in place of a constant.
* The *maximum principle*: a harmonic function that is maximal at a state of a closed set, among the
  states of this set, takes the same value at the states reached from it. It is thus constant on
  every closed communicating class. In particular a kernel under which every state reaches every
  other state (an irreducible kernel, by Tau Ceti's
  `ProbabilityTheory.Kernel.isIrreducible_count_iff_forall_reaches`) has only constant harmonic
  functions.

## Main statements

* `ProbabilityTheory.Kernel.toMatrix_map_coe_mulVec`: `(P f) a = ∫ x, f x ∂(κ a)`.
* `ProbabilityTheory.Kernel.toMatrix_map_coe_pow`: the real matrix of `κ ^ n` is `P ^ n`.
* `ProbabilityTheory.Kernel.pow_add_apply_real_singleton`: the Chapman–Kolmogorov equation for the
  real masses `((κ ^ (m + n)) a).real {b}`.
* `ProbabilityTheory.Kernel.toMatrix_map_coe_mem_rowStochastic`: `P` is row-stochastic.
* `ProbabilityTheory.Kernel.exists_eq_harmonic_add_sub`: every function on the space is
  `h + (u - κ u)` with `κ h = h`.
* `ProbabilityTheory.Kernel.eq_of_reaches_of_isMaxOn`: the maximum principle on a closed set.
* `ProbabilityTheory.Kernel.eq_of_integral_eq_of_mem_communicatingClass`: a harmonic function is
  constant on each closed communicating class, and
  `ProbabilityTheory.Kernel.eq_of_integral_eq_of_forall_reaches`: it is constant when every state
  reaches every other state.

## Implementation notes

The function `h` of `ProbabilityTheory.Kernel.exists_eq_harmonic_add_sub` is `P* f`, with `P*` the
limiting matrix of `P`, and `u` is `D f`, with `D` the deviation matrix (`Matrix.limitingMatrix`,
`Matrix.deviationMatrix`). The statement, with a different proof, is adapted from
`EValuesResearch/ForLMLExplore/Probability/MarkovChain/FiniteChain.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.

## References

* [D. A. Levin, Y. Peres and E. L. Wilmer, *Markov Chains and Mixing Times*, 2017][LPW17],
  Lemma 1.16
* [M. L. Puterman, *Markov Decision Processes*, 1994][P], Appendix A.2
-/

public section

open MeasureTheory Finset Matrix
open scoped NNReal

namespace ProbabilityTheory.Kernel

section Fintype

variable {α : Type*} [MeasurableSpace α] [Fintype α] [MeasurableSingletonClass α]
  (κ : Kernel α α)

omit [Fintype α] [MeasurableSingletonClass α] in
/-- The entries of the real transition matrix of a kernel are its real masses. -/
theorem toMatrix_map_coe_apply (a b : α) :
    κ.toMatrix.map ((↑) : ℝ≥0 → ℝ) a b = (κ a).real {b} := by
  rw [Matrix.map_apply, toMatrix_apply, ENNReal.coe_toNNReal_eq_toReal, measureReal_def]

/-- The real transition matrix of a finite kernel acts on functions by integration:
`(P f) a = ∫ x, f x ∂(κ a)`. -/
theorem toMatrix_map_coe_mulVec [IsFiniteKernel κ] (f : α → ℝ) (a : α) :
    (κ.toMatrix.map ((↑) : ℝ≥0 → ℝ) *ᵥ f) a = ∫ x, f x ∂(κ a) := by
  simp only [integral_fintype (.of_finite), mulVec, dotProduct, toMatrix_map_coe_apply,
    smul_eq_mul]

/-- `(1 - P) g = 0` is the harmonicity `∫ y, g y ∂κ x = g x` of `g`. -/
theorem one_sub_toMatrix_map_coe_mulVec_eq_zero_iff [DecidableEq α] [IsFiniteKernel κ]
    {g : α → ℝ} :
    (1 - κ.toMatrix.map ((↑) : ℝ≥0 → ℝ)) *ᵥ g = 0 ↔ ∀ x, ∫ y, g y ∂κ x = g x := by
  simp only [sub_mulVec, one_mulVec, sub_eq_zero, funext_iff, toMatrix_map_coe_mulVec, eq_comm]

/-- `g + (1 - P) h = r` is the pointwise equation `g x + h x = r x + ∫ y, h y ∂κ x`. -/
theorem add_one_sub_toMatrix_map_coe_mulVec_eq_iff [DecidableEq α] [IsFiniteKernel κ]
    {g h r : α → ℝ} :
    g + (1 - κ.toMatrix.map ((↑) : ℝ≥0 → ℝ)) *ᵥ h = r ↔
      ∀ x, g x + h x = r x + ∫ y, h y ∂κ x := by
  simp only [sub_mulVec, one_mulVec, ← add_sub_assoc, sub_eq_iff_eq_add, funext_iff, Pi.add_apply,
    toMatrix_map_coe_mulVec]

/-- The real transition matrix of `κ ^ n` is the `n`-th power of that of `κ`. -/
theorem toMatrix_map_coe_pow [DecidableEq α] [IsFiniteKernel κ] (n : ℕ) :
    (κ ^ n).toMatrix.map ((↑) : ℝ≥0 → ℝ) = κ.toMatrix.map (↑) ^ n := by
  simpa [toMatrix_pow] using map_pow (NNReal.toRealHom.mapMatrix (m := α)) κ.toMatrix n

/-- **The Chapman–Kolmogorov equation on a finite space**, for the real masses of the points: a sum
over the intermediate state. -/
theorem pow_add_apply_real_singleton [IsFiniteKernel κ] (m n : ℕ) (a b : α) :
    ((κ ^ (m + n)) a).real {b} = ∑ c, ((κ ^ m) a).real {c} * ((κ ^ n) c).real {b} := by
  classical
  rw [← toMatrix_map_coe_apply, toMatrix_map_coe_pow, _root_.pow_add, Matrix.mul_apply]
  simp only [← toMatrix_map_coe_pow, toMatrix_map_coe_apply]

/-- The real transition matrix of a Markov kernel is row-stochastic. -/
theorem toMatrix_map_coe_mem_rowStochastic [DecidableEq α] [IsMarkovKernel κ] :
    κ.toMatrix.map ((↑) : ℝ≥0 → ℝ) ∈ Matrix.rowStochastic ℝ α := by
  refine Matrix.mem_rowStochastic.2 ⟨fun a b ↦ by simp, ?_⟩
  ext a
  simpa using toMatrix_map_coe_mulVec κ 1 a

variable {κ}

/-- A function harmonic for `κ` is harmonic for every power of `κ`. -/
theorem toMatrix_map_coe_pow_mulVec_eq [IsFiniteKernel κ] {g : α → ℝ}
    (hg : κ.toMatrix.map ((↑) : ℝ≥0 → ℝ) *ᵥ g = g) (n : ℕ) :
    (κ ^ n).toMatrix.map ((↑) : ℝ≥0 → ℝ) *ᵥ g = g := by
  classical
  rw [toMatrix_map_coe_pow]
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ← Matrix.mulVec_mulVec, hg, ih]

end Fintype

/-! ### Harmonic functions -/

section Harmonic

variable {α : Type*} [MeasurableSpace α] [Finite α] [MeasurableSingletonClass α]

/-- **The decomposition of a function into a harmonic function and a coboundary.** For a Markov
kernel `κ` on a finite space, with any communicating classes and any period, every function `f` is
`h + (u - κ u)` with `κ h = h`. -/
theorem exists_eq_harmonic_add_sub (κ : Kernel α α) [IsMarkovKernel κ] (f : α → ℝ) :
    ∃ h u : α → ℝ, (∀ x, ∫ y, h y ∂κ x = h x) ∧ ∀ x, f x = h x + (u x - ∫ y, u y ∂κ x) := by
  classical
  have := Fintype.ofFinite α
  -- the evaluation equations for `h = P* f` and `u = D f`
  obtain ⟨hh, hu, -⟩ := (eq_limitingMatrix_mulVec_and_eq_deviationMatrix_mulVec_iff
    (toMatrix_map_coe_mem_rowStochastic κ) (r := f)).1 ⟨rfl, rfl⟩
  rw [one_sub_toMatrix_map_coe_mulVec_eq_zero_iff] at hh
  rw [add_one_sub_toMatrix_map_coe_mulVec_eq_iff] at hu
  exact ⟨_, _, hh, fun x ↦ (eq_sub_of_add_eq (hu x).symm).trans (add_sub_assoc ..)⟩

variable {κ : Kernel α α} [IsMarkovKernel κ] {g : α → ℝ}

/-- **The maximum principle**: if a function `g` harmonic for a Markov kernel on a finite space,
`κ g = g`, is maximal on a closed set `s` at `z ∈ s`, then it takes the value `g z` at every state
reachable from `z`. -/
theorem eq_of_reaches_of_isMaxOn (hg : ∀ x, ∫ y, g y ∂κ x = g x) {s : Set α}
    (hs : κ.IsClosedSet s) {z w : α} (hz : z ∈ s) (hmax : IsMaxOn g s z) (hzw : κ.Reaches z w) :
    g w = g z := by
  have := Fintype.ofFinite α
  replace hg : κ.toMatrix.map ((↑) : ℝ≥0 → ℝ) *ᵥ g = g :=
    funext fun x ↦ (toMatrix_map_coe_mulVec κ g x).trans (hg x)
  obtain ⟨n, hn⟩ := (reaches_def z w).1 hzw
  -- `g z` is the `κ ^ n z`-average of `g`, whose terms are at most `g z`
  have havg : ∑ t, ((κ ^ n) z).real {t} * (g z - g t) = 0 := by
    have h := congrFun (toMatrix_map_coe_pow_mulVec_eq hg n) z
    rw [toMatrix_map_coe_mulVec, integral_fintype (.of_finite)] at h
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, smul_eq_mul] at h ⊢
    rw [sum_measureReal_singleton, coe_univ, probReal_univ, one_mul, h, sub_self]
  have hterm (t : α) : 0 ≤ ((κ ^ n) z).real {t} * (g z - g t) := by
    by_cases ht : (κ ^ n) z {t} = 0
    · simp [measureReal_def, ht]
    · exact mul_nonneg measureReal_nonneg <| sub_nonneg.2 <| hmax <|
        hs.mem_of_reaches (Set.toFinite s).measurableSet hz ((reaches_def z t).2
          ⟨n, pos_iff_ne_zero.2 ht⟩)
  have hw := (sum_eq_zero_iff_of_nonneg fun t _ ↦ hterm t).1 havg w (mem_univ w)
  have hpos : 0 < ((κ ^ n) z).real {w} := ENNReal.toReal_pos hn.ne' (measure_ne_top _ _)
  rw [mul_eq_zero, or_iff_right hpos.ne', sub_eq_zero] at hw
  exact hw.symm

/-- **The maximum principle on closed classes**: a function harmonic for a Markov kernel on a
finite space, `κ g = g`, is constant on every closed communicating class. -/
theorem eq_of_integral_eq_of_mem_communicatingClass (hg : ∀ x, ∫ y, g y ∂κ x = g x) {x y : α}
    (hx : κ.IsClosedSet (κ.communicatingClass x)) (hy : y ∈ κ.communicatingClass x) :
    g y = g x := by
  obtain ⟨z, hz, hmax⟩ := Set.exists_max_image _ g (Set.toFinite (κ.communicatingClass x))
    ⟨x, (mem_communicatingClass_iff x x).2 (Communicates.refl x)⟩
  have hz' : κ.Communicates z x := ((mem_communicatingClass_iff x z).1 hz).symm
  have hzy : κ.Communicates z y := hz'.trans ((mem_communicatingClass_iff x y).1 hy)
  rw [eq_of_reaches_of_isMaxOn hg hx hz hmax ((communicates_def z y).1 hzy).1,
    eq_of_reaches_of_isMaxOn hg hx hz hmax ((communicates_def z x).1 hz').1]

/-- **The maximum principle**: a function harmonic for a Markov kernel on a finite space in which
every state reaches every other state is constant. -/
theorem eq_of_integral_eq_of_forall_reaches (hg : ∀ x, ∫ y, g y ∂κ x = g x)
    (hκ : ∀ x y, κ.Reaches x y) (x y : α) : g y = g x := by
  have huniv : κ.communicatingClass x = Set.univ :=
    Set.eq_univ_of_forall fun w ↦ (mem_communicatingClass_iff x w).2 <|
      (communicates_def x w).2 ⟨hκ x w, hκ w x⟩
  refine eq_of_integral_eq_of_mem_communicatingClass hg ?_ (huniv ▸ Set.mem_univ y)
  rw [isClosedSet_def, huniv]
  simp

end Harmonic

end ProbabilityTheory.Kernel
