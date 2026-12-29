/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Probability.Process.Filtration
import LMLExplore.Analysis.InnerProductSpace.Orthonormal.Basis
import LMLExplore.Analysis.SpecialFunctions.Exp
import LMLExplore.MeasureTheory.Integral.Layercake

/-!
# Processes whose increments have Bernstein tails given the past

Let `M` be a process with values in a seminormed group and `ℱ` a filtration. The increments of `M`
have *Bernstein tails* given the past, with the constants `A` and `c`, if for all times `u` and `N`
and every `v ≥ 0`, the probability given `ℱ u` that `‖M (u + n) - M u‖ ≥ v` for some `n ≤ N` is at
most `A exp (-c min (v ² / N, v))`. The tail is Gaussian, with a variance of order `N`, for the
deviations `v ≤ N`, and exponential for the larger ones, as in Bernstein's inequality. The bound is
stated on the events `F` of `ℱ u`, as a bound of the measure of `F ∩ {∃ n ≤ N, …}` by a multiple of
the measure of `F`, so that it needs no conditional probability and makes sense for any measure.

Real processes with conditionally sub-exponential increments, in particular those with conditionally
sub-Gaussian increments, have this property (`LMLExplore.hasBernsteinIncrements_of_isCondSubPsi`,
`LMLExplore.hasBernsteinIncrements_of_isCondSubgaussian`). It passes to the processes whose
increments are controlled by those of `M`, in particular to the images of `M` by a Lipschitz
function, and from the coordinates of a vector, or of finitely many vectors, to the vector.

## Main definitions

* `LMLExplore.HasBernsteinIncrements ℱ M A c μ`: the increments of `M` have Bernstein tails given
  the past, with the constants `A` and `c`.

## Main statements

* `LMLExplore.HasBernsteinIncrements.measure_inter_mul_le_norm_sub_le`,
  `LMLExplore.HasBernsteinIncrements.tsum_measure_inter_mul_le_norm_sub_le`: given the past of `u`,
  the deviations `‖M (u + n) - M u‖ ≥ η x` with `x ≥ n` have probability at most
  `A exp (-c min η (η ^ 2) x)`, and the expected number of times `n` with `‖M (u + n) - M u‖ ≥ η n`
  is at most `A (1 + 1 / (c min η (η ^ 2)))`, for `c, η > 0`.
* `LMLExplore.HasBernsteinIncrements.measure_inter_exists_mul_sqrt_le_norm_sub_le`: given the past
  of `u`, there is a deviation `‖M (u + n) - M u‖ ≥ η √(k N)`, `n ≤ N`, with probability at most
  `A exp (-c min η (η ^ 2) √k)`, for `c, η ≥ 0` and `N ≠ 0`.
* `LMLExplore.HasBernsteinIncrements.one_le`: the constant `A` is at least `1` if the measure is
  finite and nonzero.
* `LMLExplore.HasBernsteinIncrements.mono`: the property holds for a larger `A` and a smaller `c`.
* `LMLExplore.HasBernsteinIncrements.of_norm_sub_le`: the property for `M`, with a constant `c ≥ 0`,
  gives it for a process `X` with `‖X t - X u‖ ≤ Θ ‖M t - M u‖`, `Θ > 0`, with the constants `A` and
  `c * min Θ⁻¹ (Θ⁻¹ ^ 2)`.
* `LMLExplore.HasBernsteinIncrements.pi`: the property for every coordinate of a process with values
  in a finite product, with the constants `A` and `c`, gives it for the process, with the constants
  `max 1 (card ι * A)` and `c`.
* `LMLExplore.HasBernsteinIncrements.of_forall_inner`: the property for the `d` coordinates, in
  orthonormal bases, of a finite family of vectors, with the constants `A ≥ 1` and `c ≥ 0`, gives it
  for the family, with the constants `D * A` and `c / D`, `D = max 1 d`.
* `LMLExplore.HasBernsteinIncrements.setLIntegral_ofReal_norm_sub_sub_le`: for `c > 0` and
  increments of measurable norm, the mean excess of the increment `‖M (u + 1) - M u‖` over
  `k : ℕ`, on an event `F` of `ℱ u`, is at most `A (1 + c⁻¹) exp (-c k) μ F`.

## Implementation notes

Adapted from `EValuesResearch/Results/SecondOrderIdentification/PassageExcess.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the property is a field of the predicate
`IsDriftNoise` on a pair of processes. The passage from the coordinates of the vectors to the
vectors is a step of a proof of `ExpFamilyNoise.lean` in the same folder.

## References

* [BLM13] S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University
  Press, 2013, Section 2.4 (sub-gamma tails).
-/

public section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace LMLExplore

variable {Ω V W : Type*} {mΩ : MeasurableSpace Ω} [SeminormedAddCommGroup V]
  [SeminormedAddCommGroup W] {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} {M : ℕ → Ω → V}
  {X : ℕ → Ω → W} {A A' c c' Θ : ℝ}

/-- The increments of the process `M` have **Bernstein tails given the past**, with the constants
`A` and `c`: for all times `u` and `N`, every event `F` of `ℱ u` and every `v ≥ 0`,
`μ (F ∩ {∃ n ≤ N, v ≤ ‖M (u + n) - M u‖}) ≤ A exp (-c min (v ² / N, v)) μ F`.
The tail is that of a Gaussian of variance of order `N` for `v ≤ N`, and exponential beyond. For
`N = 0`, where `v ² / 0 = 0`, the bound is `A * μ F`. -/
def HasBernsteinIncrements (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → V) (A c : ℝ) (μ : Measure Ω) :
    Prop :=
  ∀ u N F, MeasurableSet[ℱ u] F → ∀ v, 0 ≤ v →
    μ (F ∩ {ω | ∃ n ≤ N, v ≤ ‖M (u + n) ω - M u ω‖}) ≤
      ENNReal.ofReal (A * Real.exp (-(c * min (v ^ 2 / N) v))) * μ F

/-- The defining property of `HasBernsteinIncrements`. -/
theorem hasBernsteinIncrements_iff :
    HasBernsteinIncrements ℱ M A c μ ↔ ∀ u N F, MeasurableSet[ℱ u] F → ∀ v, 0 ≤ v →
      μ (F ∩ {ω | ∃ n ≤ N, v ≤ ‖M (u + n) ω - M u ω‖}) ≤
        ENNReal.ofReal (A * Real.exp (-(c * min (v ^ 2 / N) v))) * μ F :=
  (Iff.rfl)

namespace HasBernsteinIncrements

/-- The maximal inequality after a time `u`, on an event `F` of the past of `u`. -/
theorem measure_inter_exists_le (h : HasBernsteinIncrements ℱ M A c μ) {u : ℕ} (N : ℕ) {F : Set Ω}
    (hF : MeasurableSet[ℱ u] F) {v : ℝ} (hv : 0 ≤ v) :
    μ (F ∩ {ω | ∃ n ≤ N, v ≤ ‖M (u + n) ω - M u ω‖}) ≤
      ENNReal.ofReal (A * Real.exp (-(c * min (v ^ 2 / N) v))) * μ F :=
  h u N F hF v hv

/-- The tail of the increment between the times `u` and `u + n`, on an event `F` of the past
of `u`, with any lower bound `x` of `min (v ^ 2 / n) v` in place of it. -/
theorem measure_inter_le (h : HasBernsteinIncrements ℱ M A c μ) (hc : 0 ≤ c) {u n : ℕ} {F : Set Ω}
    (hF : MeasurableSet[ℱ u] F) {v x : ℝ} (hv : 0 ≤ v) (hxn : x ≤ v ^ 2 / n) (hxv : x ≤ v) :
    μ (F ∩ {ω | v ≤ ‖M (u + n) ω - M u ω‖}) ≤
      ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-(c * x))) * μ F := by
  refine (measure_mono (inter_subset_inter_right F (ofPred_subset_ofPred.2 fun ω hω ↦
    ⟨n, le_rfl, hω⟩))).trans ((h.measure_inter_exists_le n hF hv).trans ?_)
  rw [ENNReal.ofReal_mul' (Real.exp_pos _).le]
  gcongr
  exact le_min hxn hxv

/-- **Deviations at least linear in time.** If the increments of `M` have Bernstein tails given the
past, with a constant `c ≥ 0`, then on an event `F` of `ℱ u`, for `η ≥ 0` and `x ≥ n`, the measure
of the event that `‖M (u + n) - M u‖ ≥ η x` is at most `A exp (-c min η (η ^ 2) x) μ F`. -/
theorem measure_inter_mul_le_norm_sub_le (h : HasBernsteinIncrements ℱ M A c μ) (hc : 0 ≤ c)
    {u n : ℕ} {F : Set Ω} (hF : MeasurableSet[ℱ u] F) {η x : ℝ} (hη : 0 ≤ η) (hx : n ≤ x) :
    μ (F ∩ {ω | η * x ≤ ‖M (u + n) ω - M u ω‖}) ≤
      ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-(c * min η (η ^ 2) * x))) * μ F := by
  have hx0 : 0 ≤ x := n.cast_nonneg.trans hx
  have hle : min η (η ^ 2) * x ≤ η * x := by gcongr; exact min_le_left _ _
  rcases n.eq_zero_or_pos with rfl | hn
  · -- without time, there is a deviation only if `η * x = 0`
    rcases (mul_nonneg hη hx0).eq_or_lt with h0 | h0
    · rw [mul_assoc c]
      exact h.measure_inter_le hc hF h0.le (by simpa [← h0] using hle) hle
    · simp [h0.not_ge]
  · rw [mul_assoc c]
    refine h.measure_inter_le hc hF (by positivity) ?_ hle
    rw [le_div_iff₀ (Nat.cast_pos.2 hn)]
    calc min η (η ^ 2) * x * n
    _ ≤ η ^ 2 * x * x := by gcongr; exact min_le_right _ _
    _ = (η * x) ^ 2 := by ring

/-- **Expected number of deviations linear in time.** If the increments of `M` have Bernstein tails
given the past, with a constant `c > 0`, then on an event `F` of `ℱ u`, for `η > 0`, the expected
number of times `n` with `‖M (u + n) - M u‖ ≥ η n` is at most
`A (1 + 1 / (c min η (η ^ 2))) μ F`. -/
theorem tsum_measure_inter_mul_le_norm_sub_le (h : HasBernsteinIncrements ℱ M A c μ) (hc : 0 < c)
    {u : ℕ} {F : Set Ω} (hF : MeasurableSet[ℱ u] F) {η : ℝ} (hη : 0 < η) :
    ∑' n : ℕ, μ (F ∩ {ω | η * n ≤ ‖M (u + n) ω - M u ω‖}) ≤
      ENNReal.ofReal A * ENNReal.ofReal (1 + (c * min η (η ^ 2))⁻¹) * μ F := by
  refine (tsum_le_tsum fun n ↦
    h.measure_inter_mul_le_norm_sub_le hc.le hF hη.le le_rfl).trans ?_
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
  gcongr
  exact ENNReal.tsum_ofReal_exp_neg_mul_natCast_le (by positivity)

/-- **Deviations at the diffusive scale.** If the increments of `M` have Bernstein tails given the
past, with a constant `c ≥ 0`, then on an event `F` of `ℱ u`, for `η ≥ 0`, `N ≠ 0` and `k : ℕ`, the
measure of the event that `‖M (u + n) - M u‖ ≥ η √(k N)` for some `n ≤ N` is at most
`A exp (-c min η (η ^ 2) √k) μ F`. -/
theorem measure_inter_exists_mul_sqrt_le_norm_sub_le (h : HasBernsteinIncrements ℱ M A c μ)
    (hc : 0 ≤ c) {u N : ℕ} (hN : N ≠ 0) {F : Set Ω} (hF : MeasurableSet[ℱ u] F) {η : ℝ}
    (hη : 0 ≤ η) (k : ℕ) :
    μ (F ∩ {ω | ∃ n ≤ N, η * √(k * N) ≤ ‖M (u + n) ω - M u ω‖}) ≤
      ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-(c * min η (η ^ 2) * √k))) * μ F := by
  refine (h.measure_inter_exists_le N hF (by positivity)).trans ?_
  rw [ENNReal.ofReal_mul' (Real.exp_pos _).le, mul_assoc c]
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 hN)
  gcongr
  refine le_min ?_ ?_
  · have hk : √(k : ℝ) ≤ k := Real.sqrt_le_self_iff.2 (by exact_mod_cast k.eq_zero_or_pos)
    calc min η (η ^ 2) * √k
    _ ≤ η ^ 2 * k := by gcongr; exact min_le_right _ _
    _ = (η * √(k * N)) ^ 2 / N := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      field_simp
  · gcongr
    · exact min_le_left _ _
    · exact le_mul_of_one_le_right k.cast_nonneg hN1

/-- The constant `A` of a process whose increments have Bernstein tails is at least `1`, under a
finite and nonzero measure. -/
theorem one_le [IsFiniteMeasure μ] [NeZero μ] (h : HasBernsteinIncrements ℱ M A c μ) : 1 ≤ A := by
  -- the bound for `F = univ` and `v = 0` reads `μ univ ≤ A * μ univ`
  have h1 : 1 * μ univ ≤ ENNReal.ofReal A * μ univ := by
    simpa using h.measure_inter_exists_le (u := 0) 0 MeasurableSet.univ le_rfl
  exact ENNReal.one_le_ofReal.1 ((ENNReal.mul_le_mul_iff_left (NeZero.ne _) (measure_ne_top μ _)).1
    h1)

/-- The property holds for a larger constant `A` and a smaller constant `c`. -/
theorem mono (h : HasBernsteinIncrements ℱ M A c μ) (hA : A ≤ A') (hc : c' ≤ c) :
    HasBernsteinIncrements ℱ M A' c' μ := by
  refine hasBernsteinIncrements_iff.2 fun u N F hF v hv ↦
    (h.measure_inter_exists_le N hF hv).trans ?_
  rw [ENNReal.ofReal_mul' (Real.exp_pos _).le, ENNReal.ofReal_mul' (Real.exp_pos _).le]
  gcongr

/-- If the increments of `X` are at most `Θ > 0` times those of `M` and those of `M` have Bernstein
tails given the past with the constants `A` and `c ≥ 0`, then the increments of `X` have such tails
with the constants `A` and `c * min Θ⁻¹ (Θ⁻¹ ^ 2)`. -/
theorem of_norm_sub_le (h : HasBernsteinIncrements ℱ M A c μ) (hc : 0 ≤ c) (hΘ : 0 < Θ)
    (hX : ∀ u t ω, ‖X t ω - X u ω‖ ≤ Θ * ‖M t ω - M u ω‖) :
    HasBernsteinIncrements ℱ X A (c * min Θ⁻¹ (Θ⁻¹ ^ 2)) μ := by
  refine hasBernsteinIncrements_iff.2 fun u N F hF v hv ↦ ?_
  have hsub : F ∩ {ω | ∃ n ≤ N, v ≤ ‖X (u + n) ω - X u ω‖} ⊆
      F ∩ {ω | ∃ n ≤ N, Θ⁻¹ * v ≤ ‖M (u + n) ω - M u ω‖} := by
    refine inter_subset_inter_right F (ofPred_subset_ofPred.2 fun ω ⟨n, hn, hω⟩ ↦ ⟨n, hn, ?_⟩)
    exact (inv_mul_le_iff₀ hΘ).2 (hω.trans (hX u (u + n) ω))
  refine (measure_mono hsub).trans ((h.measure_inter_exists_le N hF (by positivity)).trans ?_)
  rw [ENNReal.ofReal_mul' (Real.exp_pos _).le, ENNReal.ofReal_mul' (Real.exp_pos _).le, mul_assoc c]
  gcongr
  refine le_min ?_ ?_
  · calc min Θ⁻¹ (Θ⁻¹ ^ 2) * min (v ^ 2 / N) v
    _ ≤ Θ⁻¹ ^ 2 * (v ^ 2 / N) := by gcongr <;> simp
    _ = (Θ⁻¹ * v) ^ 2 / N := by ring
  · gcongr <;> simp

/-- **Finite products.** If the increments of each coordinate of a process `M` with values in a
finite product have Bernstein tails given the past with the constants `A` and `c`, then the
increments of `M`, in the norm of the maximum, have such tails with the constants
`max 1 (card ι * A)` and `c`. -/
theorem pi {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, SeminormedAddCommGroup (E i)]
    {M : ℕ → Ω → (i : ι) → E i}
    (h : ∀ i, HasBernsteinIncrements ℱ (fun n ω ↦ M n ω i) A c μ) :
    HasBernsteinIncrements ℱ M (max 1 (Fintype.card ι * A)) c μ := by
  refine hasBernsteinIncrements_iff.2 fun u N F hF v hv ↦ ?_
  rcases hv.eq_or_lt with rfl | hv
  · -- at `v = 0` the bound is at least `μ F`
    refine (measure_mono inter_subset_left).trans (le_mul_of_one_le_left' ?_)
    simp
  -- one of the coordinates moves by at least `v`
  have hsub : F ∩ {ω | ∃ n ≤ N, v ≤ ‖M (u + n) ω - M u ω‖} ⊆
      ⋃ i, F ∩ {ω | ∃ n ≤ N, v ≤ ‖M (u + n) ω i - M u ω i‖} := by
    rintro ω ⟨hωF, n, hn, hω⟩
    obtain ⟨i, hi⟩ : ∃ i, v ≤ ‖(M (u + n) ω - M u ω) i‖ := by
      contrapose! hω
      exact (pi_norm_lt_iff hv).2 hω
    exact mem_iUnion.2 ⟨i, hωF, n, hn, hi⟩
  calc μ (F ∩ {ω | ∃ n ≤ N, v ≤ ‖M (u + n) ω - M u ω‖})
  _ ≤ ∑ i, μ (F ∩ {ω | ∃ n ≤ N, v ≤ ‖M (u + n) ω i - M u ω i‖}) :=
    (measure_mono hsub).trans (measure_iUnion_fintype_le μ _)
  _ ≤ ∑ _i : ι, ENNReal.ofReal (A * Real.exp (-(c * min (v ^ 2 / N) v))) * μ F :=
    Finset.sum_le_sum fun i _ ↦ (h i).measure_inter_exists_le N hF hv.le
  _ = ENNReal.ofReal (Fintype.card ι * A * Real.exp (-(c * min (v ^ 2 / N) v))) * μ F := by
    simp [mul_assoc, ENNReal.ofReal_mul]
  _ ≤ _ := by
    gcongr
    exact le_max_right _ _

/-- **From the coordinates of finitely many vectors to the vectors.** Let `M` be a process whose
values are families of vectors `M n a` of real inner product spaces `E a`, with `d` coordinates in
total in the finite orthonormal bases `b a`. If the increments of each coordinate `⟪b a i, M n a⟫`
have Bernstein tails given the past with the constants `A ≥ 1` and `c ≥ 0`, then the increments of
`M`, in the maximum of the norms of the vectors, have such tails with the constants `D * A` and
`c / D`, where `D = max 1 d`. -/
theorem of_forall_inner {α : Type*} [Fintype α] {ι : α → Type*} [∀ a, Fintype (ι a)]
    {E : α → Type*} [∀ a, NormedAddCommGroup (E a)] [∀ a, InnerProductSpace ℝ (E a)]
    {M : ℕ → Ω → (a : α) → E a} (b : (a : α) → OrthonormalBasis (ι a) ℝ (E a)) (hA : 1 ≤ A)
    (hc : 0 ≤ c) (h : ∀ a i, HasBernsteinIncrements ℱ (fun n ω ↦ ⟪b a i, M n ω a⟫) A c μ) :
    HasBernsteinIncrements ℱ M ((max 1 (∑ a, Fintype.card (ι a)) : ℕ) * A)
      (c / (max 1 (∑ a, Fintype.card (ι a)) : ℕ)) μ := by
  set d := ∑ a, Fintype.card (ι a) with hd
  set D : ℝ := ((max 1 d : ℕ) : ℝ)
  have hD1 : 1 ≤ D := Nat.one_le_cast.2 (le_max_left _ _)
  have hdD : (d : ℝ) ≤ D := Nat.cast_le.2 (le_max_right _ _)
  -- the process of all the coordinates
  have hJ := pi (M := fun n ω (j : (a : α) × ι a) ↦ ⟪b j.1 j.2, M n ω j.1⟫) fun j ↦ h j.1 j.2
  rw [Fintype.card_sigma, ← hd] at hJ
  refine (hJ.of_norm_sub_le hc (by positivity : 0 < √D) fun u t ω ↦ ?_).mono
    (max_le (one_le_mul_of_one_le_of_one_le hD1 hA) (by gcongr)) (le_of_eq ?_)
  · calc ‖M t ω - M u ω‖
    _ ≤ √d * ‖fun j : (a : α) × ι a ↦ ⟪b j.1 j.2, (M t ω - M u ω) j.1⟫‖ :=
      OrthonormalBasis.pi_norm_le_sqrt_card_mul_norm_inner b _
    _ ≤ √D * ‖fun j : (a : α) × ι a ↦ ⟪b j.1 j.2, (M t ω - M u ω) j.1⟫‖ := by gcongr
    _ = _ := by
      congr 2
      ext j
      simp [inner_sub_right]
  · have h1 : (√D)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 hD1)
    rw [min_eq_right (pow_le_of_le_one (by positivity) h1 two_ne_zero), inv_pow,
      Real.sq_sqrt (by positivity), div_eq_mul_inv]

/-- **Mean excess of one increment.** If the increments of `M` have Bernstein tails given the past
with a constant `c > 0`, then on an event `F` of `ℱ u`, the integral of the excess of
`‖M (u + 1) - M u‖` over `k : ℕ` is at most `A (1 + c⁻¹) exp (-c k) μ F`. -/
theorem setLIntegral_ofReal_norm_sub_sub_le (h : HasBernsteinIncrements ℱ M A c μ) (hc : 0 < c)
    {u : ℕ} (hM : AEMeasurable (fun ω ↦ ‖M (u + 1) ω - M u ω‖) μ) {F : Set Ω}
    (hF : MeasurableSet[ℱ u] F) (k : ℕ) :
    ∫⁻ ω in F, ENNReal.ofReal (‖M (u + 1) ω - M u ω‖ - k) ∂μ ≤
      ENNReal.ofReal A * ENNReal.ofReal (1 + c⁻¹) * ENNReal.ofReal (Real.exp (-(c * k))) * μ F := by
  set f : Ω → ℝ := fun ω ↦ max (‖M (u + 1) ω - M u ω‖ - k) 0
  have hf : AEStronglyMeasurable f (μ.restrict F) :=
    ((hM.sub_const _).max aemeasurable_const).aestronglyMeasurable.restrict
  -- at integers, `min (v ^ 2) v = v`
  have htail (n : ℕ) : μ.restrict F {ω | (n : ℝ) < ‖f ω‖} ≤ ENNReal.ofReal A *
      (ENNReal.ofReal (Real.exp (-(c * k))) * ENNReal.ofReal (Real.exp (-(c * n)))) * μ F := by
    have hsub : {ω | (n : ℝ) < ‖f ω‖} ∩ F ⊆
        F ∩ {ω | ((k + n : ℕ) : ℝ) ≤ ‖M (u + 1) ω - M u ω‖} := by
      rintro ω ⟨hω, hωF⟩
      refine ⟨hωF, ?_⟩
      simp only [f, mem_ofPred_eq, Real.norm_of_nonneg (le_max_right _ _), lt_max_iff,
        (Nat.cast_nonneg n).not_gt, or_false] at hω
      rw [mem_ofPred_eq, Nat.cast_add]
      linarith
    rw [Measure.restrict_apply' (ℱ.le u F hF), ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add, ← neg_add, ← mul_add, ← Nat.cast_add]
    refine (measure_mono hsub).trans (h.measure_inter_le hc.le hF (Nat.cast_nonneg _) ?_ le_rfl)
    rw [Nat.cast_one, div_one]
    exact_mod_cast Nat.le_self_pow two_ne_zero (k + n)
  calc ∫⁻ ω in F, ENNReal.ofReal (‖M (u + 1) ω - M u ω‖ - k) ∂μ
  _ ≤ ∫⁻ ω in F, ‖f ω‖ₑ ∂μ := by
    refine lintegral_mono fun ω ↦ ?_
    rw [Real.eNorm_of_nonneg (le_max_right _ _)]
    exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  _ ≤ ∑' n : ℕ, ENNReal.ofReal A *
      (ENNReal.ofReal (Real.exp (-(c * k))) * ENNReal.ofReal (Real.exp (-(c * n)))) * μ F :=
    (lintegral_enorm_le_tsum_measure_lt hf).trans (tsum_le_tsum htail)
  _ = ENNReal.ofReal A * (ENNReal.ofReal (Real.exp (-(c * k))) *
      ∑' n : ℕ, ENNReal.ofReal (Real.exp (-(c * n)))) * μ F := by
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
  _ ≤ ENNReal.ofReal A * (ENNReal.ofReal (Real.exp (-(c * k))) * ENNReal.ofReal (1 + c⁻¹)) *
      μ F := by
    gcongr
    exact ENNReal.tsum_ofReal_exp_neg_mul_natCast_le hc
  _ = _ := by ring

end HasBernsteinIncrements

end LMLExplore
