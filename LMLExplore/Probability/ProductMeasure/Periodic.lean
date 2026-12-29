/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Process.PathLaw.Basic
import LMLExplore.Data.Nat.Mod
import LMLExplore.Probability.ProductMeasure
import Mathlib.Probability.Independence.InfinitePi

/-!
# The law of a repeated block of independent letters

Let `μ` be a probability measure on a measurable space `𝓧` and `j` a natural number. The law
`μ.periodicLaw j` on the sequences of `𝓧` is the law of the sequence
`ω 0, …, ω (j - 1), ω 0, …, ω (j - 1), ω 0, …` that repeats a block of `j` independent letters of
law `μ`. For `j = 0` nothing is repeated, and it is the law of a sequence of independent letters.

The first `n ≤ j` letters of this sequence are independent: they have the same law as the first `n`
letters of a sequence of independent letters. The sequence has the period `j`: for a measurable set
`s`, almost surely the letters `t` and `t + j` are both in `s` or both outside `s`. The law is
invariant by the shift of the sequences.

## Main definitions

* `MeasureTheory.Measure.periodicLaw μ j`: the law of the sequence that repeats a block of `j`
  independent letters of law `μ`.

## Main statements

* `MeasureTheory.Measure.ae_periodicLaw_add_mem_iff`: for a measurable set `s`, almost surely the
  letter `t + j` is in `s` exactly when the letter `t` is.
* `MeasureTheory.Measure.periodicLaw_inter_preimage_compl_eq_zero`: for a measurable set `s`, the
  event that the letter `t` is in `s` and that the letter `t + j` is not has probability zero.
* `MeasureTheory.Measure.map_initSeg_periodicLaw`: for a probability measure `μ`, the law of the
  first `n ≤ j` letters is the product law.
* `MeasureTheory.Measure.measurePreserving_shift_periodicLaw`: for a probability measure `μ`, the
  law is invariant by the shift.

## Implementation notes

`EValuesResearch/Results/DependentNulls/PeriodicLaws.lean` in `RemyDegenne/evalues_research` at
commit `6db2ef6` builds the mixtures of this law and of the law of a constant sequence, for fair
bits, as laws of the outputs of a hidden Markov chain with possible jumps. The statements of this
file are adapted from the statements of that file without jumps, for any letters, and the proofs are
different.
-/

public section

open TauCeti.Probability

namespace MeasureTheory.Measure

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧}

/-- The law of the sequence that repeats a block of `j` independent letters of law `μ`: its letter
`t` is the letter `t % j` of a sequence of independent letters of law `μ`. For `j = 0` the letters
are independent. -/
noncomputable def periodicLaw (μ : Measure 𝓧) (j : ℕ) : Measure (ℕ → 𝓧) :=
  (infinitePi fun _ ↦ μ).map fun ω t ↦ ω (t % j)

lemma periodicLaw_def (μ : Measure 𝓧) (j : ℕ) :
    μ.periodicLaw j = (infinitePi fun _ ↦ μ).map fun ω t ↦ ω (t % j) := (rfl)

/-- A block of length `0` is not repeated: the letters are independent. -/
@[simp]
lemma periodicLaw_zero (μ : Measure 𝓧) : μ.periodicLaw 0 = infinitePi fun _ ↦ μ := by
  simp [periodicLaw_def]

/-- The sequence that repeats a block of `j` letters has the period `j`: for a measurable set `s`,
almost surely the letter `t + j` is in `s` exactly when the letter `t` is. -/
lemma ae_periodicLaw_add_mem_iff (μ : Measure 𝓧) (j : ℕ) {s : Set 𝓧} (hs : MeasurableSet s)
    (t : ℕ) : ∀ᵐ ω ∂μ.periodicLaw j, ω (t + j) ∈ s ↔ ω t ∈ s := by
  rw [periodicLaw_def, ae_map_iff (Measurable.aemeasurable (by fun_prop))
    ((measurable_pi_apply (t + j) hs).iff (measurable_pi_apply t hs))]
  simp

/-- For the sequence that repeats a block of `j` letters and a measurable set `s`, the event that
the letter `t` is in `s` and that the letter `t + j` is not has probability zero. -/
lemma periodicLaw_inter_preimage_compl_eq_zero (μ : Measure 𝓧) (j : ℕ) {s : Set 𝓧}
    (hs : MeasurableSet s) (t : ℕ) :
    μ.periodicLaw j (Function.eval t ⁻¹' s ∩ Function.eval (t + j) ⁻¹' sᶜ) = 0 := by
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [μ.ae_periodicLaw_add_mem_iff j hs t] with ω hω
  simp_all

variable (μ : Measure 𝓧) [IsProbabilityMeasure μ] (j : ℕ)

instance : IsProbabilityMeasure (μ.periodicLaw j) := by
  rw [periodicLaw_def]
  infer_instance

variable {j} in
/-- The first `n ≤ j` letters of the sequence that repeats a block of `j` independent letters are
independent. -/
lemma map_initSeg_periodicLaw {n : ℕ} (hn : n ≤ j) :
    (μ.periodicLaw j).map (initSeg n) = Measure.pi fun _ ↦ μ := by
  have h : initSeg n ∘ (fun (ω : ℕ → 𝓧) t ↦ ω (t % j)) = initSeg n := by
    ext ω i
    simp [Nat.mod_eq_of_lt (i.isLt.trans_le hn)]
  rw [periodicLaw_def, map_map (measurable_initSeg n) (by fun_prop), h,
    (measurePreserving_initSeg (fun _ ↦ μ) n).map_eq]

/-- The law of the sequence that repeats a block of `j` independent letters is invariant by the
shift. -/
lemma measurePreserving_shift_periodicLaw :
    MeasurePreserving (shift 𝓧) (μ.periodicLaw j) (μ.periodicLaw j) := by
  refine ⟨measurable_shift, ?_⟩
  -- the shift of the periodic sequence reads the block after a cyclic permutation of `0, …, j - 1`,
  -- extended to an injective map of the natural numbers
  let σ : ℕ → ℕ := fun t ↦ if t + 1 = j then 0 else t + 1
  have hσ : σ.Injective := fun s t h ↦ by grind
  have h : shift 𝓧 ∘ (fun (ω : ℕ → 𝓧) t ↦ ω (t % j)) =
      (fun ω t ↦ ω (t % j)) ∘ fun ω t ↦ ω (σ t) := by
    ext ω t
    simp [σ, Nat.add_one_mod_eq_ite]
  rw [periodicLaw_def, map_map measurable_shift (by fun_prop), h,
    ← map_map (by fun_prop) (by fun_prop), map_infinitePi_infinitePi_of_inj hσ]

end MeasureTheory.Measure
