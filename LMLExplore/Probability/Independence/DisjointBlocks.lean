/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
import Mathlib.Order.SuccPred.IntervalSucc
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Process.Basic
import TauCeti.Probability.Independence.ConvolutionPower

/-!
# Disjoint blocks of an independent family

Mathlib's `ProbabilityTheory.iIndepFun.indepFun_set₀` states that two disjoint blocks of an
independent family of random variables are independent. This file has the same for any family of
pairwise disjoint blocks, and its consequences for the sums over the blocks: they are independent,
and for i.i.d. variables the law of the sum over a block depends only on the number of its terms.
The random variables are almost everywhere measurable.

## Main statements

* `ProbabilityTheory.iIndepFun.iIndepFun_set₀`: pairwise disjoint blocks of an independent family
  are independent.
* `ProbabilityTheory.iIndepFun.iIndepFun_finsetSum₀`: the sums over pairwise disjoint finite blocks
  of an independent family are independent.
* `ProbabilityTheory.iIndepFun.identDistrib_finsetSum_of_card_eq`: the sums of i.i.d. variables over
  two finite sets with the same number of elements are identically distributed.
* `ProbabilityTheory.iIndepFun.measure_lt_sum_range_pow_le`: for i.i.d. real variables, the sum of
  `M * L` terms exceeds `M * v` with a probability at least the `M`-th power of the probability that
  the sum of `L` terms exceeds `v`, for `M ≠ 0`.

## Implementation notes

`ProbabilityTheory.iIndepFun.measure_lt_sum_range_pow_le` is adapted from
`EValuesResearch/ForLMLExplore/Probability/Independence/IteratedLogarithm.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`. See
`LMLExplore/Probability/ProductMeasure/Blocks.lean` for the blocks of a fixed length `m` of the
coordinates of an infinite product.
-/

public section

open MeasureTheory Finset Function

namespace ProbabilityTheory

variable {Ω ι κ : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **Disjoint blocks of an independent family are independent.** If the almost everywhere
measurable random variables `X i` are independent and the sets of indices `S k` are pairwise
disjoint, then the families `(X i)_{i ∈ S k}` are independent. -/
theorem iIndepFun.iIndepFun_set₀ {𝓧 : ι → Type*} [∀ i, MeasurableSpace (𝓧 i)] {X : ∀ i, Ω → 𝓧 i}
    {S : κ → Set ι} (hS : Pairwise (Disjoint on S)) (hX : iIndepFun X P)
    (mX : ∀ i, AEMeasurable (X i) P) :
    iIndepFun (fun k ω (i : S k) ↦ X i ω) P := by
  have := hX.isProbabilityMeasure
  -- the measurable versions `Y i` of the variables
  set Y : ∀ i, Ω → 𝓧 i := fun i ↦ (mX i).mk (X i)
  have hXY (i : ι) : X i =ᵐ[P] Y i := (mX i).ae_eq_mk
  have mY (i : ι) : Measurable (Y i) := (mX i).measurable_mk
  have hY : iIndepFun Y P := hX.congr hXY
  suffices h : iIndepFun (fun k ω (i : S k) ↦ Y i ω) P from
    h.process_congr fun _ i ↦ (hXY i).symm
  -- the family of the blocks is the currying of the reindexing `(k, i) ↦ i`, which is injective
  have hinj : Injective fun p : (k : κ) × S k ↦ (p.2 : ι) := by
    rintro ⟨k, i, hi⟩ ⟨l, j, hj⟩ (rfl : i = j)
    obtain rfl : k = l := by_contra fun h ↦ Set.disjoint_left.1 (hS h) hi hj
    rfl
  have hmY : Measurable fun ω (p : (k : κ) × S k) ↦ Y p.2 ω := by fun_prop
  have hcurry : (fun ω k (i : S k) ↦ Y i ω) =
      MeasurableEquiv.piCurry (fun k (i : S k) ↦ 𝓧 i) ∘ fun ω p ↦ Y p.2 ω := by
    ext
    simp [Sigma.curry]
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (by fun_prop), hcurry,
    ← Measure.map_map (by fun_prop) hmY,
    (hY.precomp hinj).map_fun_eq_infinitePi_map fun p ↦ mY p.2]
  rw [Measure.infinitePi_map_piCurry fun k (i : S k) ↦ P.map (Y i)]
  congr with k : 1
  exact ((hY.precomp Subtype.val_injective).map_fun_eq_infinitePi_map fun i : S k ↦ mY i).symm

variable {E : Type*} [MeasurableSpace E] [AddCommMonoid E] [MeasurableAdd₂ E] {X : ι → Ω → E}

/-- If the almost everywhere measurable random variables `X i` are independent and the finite sets
`S k` are pairwise disjoint, then the sums `∑ i ∈ S k, X i` are independent. -/
theorem iIndepFun.iIndepFun_finsetSum₀ {S : κ → Finset ι} (hS : Pairwise (Disjoint on S))
    (hX : iIndepFun X P) (mX : ∀ i, AEMeasurable (X i) P) :
    iIndepFun (fun k ω ↦ ∑ i ∈ S k, X i ω) P := by
  have h := hX.iIndepFun_set₀ (S := fun k ↦ (S k : Set ι))
    (fun _ _ h ↦ disjoint_coe.2 (hS h)) mX
  convert h.comp (fun k x ↦ ∑ i, x i) fun k ↦ by fun_prop using 2 with k
  ext ω
  exact (sum_finset_coe (X · ω) (S k)).symm

/-- For independent and identically distributed random variables `X i`, the sums over two finite
sets with the same number of elements are identically distributed. -/
theorem iIndepFun.identDistrib_finsetSum_of_card_eq (hX : iIndepFun X P) {i₀ : ι}
    (hid : ∀ i, IdentDistrib (X i) (X i₀) P P) {s t : Finset ι} (hst : #s = #t) :
    IdentDistrib (fun ω ↦ ∑ i ∈ s, X i ω) (fun ω ↦ ∑ i ∈ t, X i ω) P P := by
  have hlaw (i : ι) : HasLaw (X i) (P.map (X i₀)) P := ⟨(hid i).aemeasurable_fst, (hid i).map_eq⟩
  have h (s : Finset ι) := hX.hasLaw_finset_sum_convolutionPower hlaw s
  simp only [sum_fn] at h
  exact (h s).identDistrib (hst ▸ h t)

/-- For independent and identically distributed real random variables, if the sum of `L` terms
exceeds `v` with probability `p`, then the sum of `M * L` terms exceeds `M * v` with probability at
least `p ^ M`, for `M ≠ 0`. -/
theorem iIndepFun.measure_lt_sum_range_pow_le {X : ℕ → Ω → ℝ} (hX : iIndepFun X P)
    (hid : ∀ i, IdentDistrib (X i) (X 0) P P) (L : ℕ) (v : ℝ) {M : ℕ} (hM : M ≠ 0) :
    P {ω | v < ∑ i ∈ range L, X i ω} ^ M ≤ P {ω | M * v < ∑ i ∈ range (M * L), X i ω} := by
  -- the blocks of `L` consecutive terms
  set S : ℕ → Finset ℕ := fun j ↦ Ico (j * L) ((j + 1) * L)
  have hS : Pairwise (Disjoint on S) := fun j k hjk ↦ by
    have hmono : Monotone fun j ↦ j * L := fun _ _ h ↦ Nat.mul_le_mul_right L h
    simpa [S, onFun, ← disjoint_coe] using hmono.pairwise_disjoint_on_Ico_succ hjk
  have hsum (x : ℕ → ℝ) (n : ℕ) : ∑ j ∈ range n, ∑ i ∈ S j, x i = ∑ i ∈ range (n * L), x i := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih, sum_range_add_sum_Ico _ (by gcongr; omega)]
  have hblock (j : ℕ) :
      P ((fun ω ↦ ∑ i ∈ S j, X i ω) ⁻¹' Set.Ioi v) = P {ω | v < ∑ i ∈ range L, X i ω} :=
    (hX.identDistrib_finsetSum_of_card_eq hid (by simp [S, add_one_mul])).measure_mem_eq
      measurableSet_Ioi
  have hind := hX.iIndepFun_finsetSum₀ hS fun i ↦ (hid i).aemeasurable_fst
  calc P {ω | v < ∑ i ∈ range L, X i ω} ^ M
      = ∏ j ∈ range M, P ((fun ω ↦ ∑ i ∈ S j, X i ω) ⁻¹' Set.Ioi v) := by simp [hblock]
    _ = P (⋂ j ∈ range M, (fun ω ↦ ∑ i ∈ S j, X i ω) ⁻¹' Set.Ioi v) :=
        (hind.measure_inter_preimage_eq_mul _ fun _ _ ↦ measurableSet_Ioi).symm
    _ ≤ P {ω | M * v < ∑ i ∈ range (M * L), X i ω} := by
        refine measure_mono fun ω hω ↦ ?_
        simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_Ioi] at hω
        rw [Set.mem_ofPred_eq, ← hsum]
        simpa using sum_lt_sum_of_nonempty (nonempty_range_iff.2 hM) hω

end ProbabilityTheory
