/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.Probability.HasCondDistrib
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj

import LMLExplore.MeasureTheory.MeasurableSpace.Embedding
import LMLExplore.Probability.HasCondDistrib
import TauCeti.Probability.Process.PathLaw.FiniteMarginals

/-!
# Laws of sequences with given conditional laws from a time on

The Ionescu-Tulcea theorem gives the law of a sequence from the law of its first term and the
conditional law of each term given the previous ones. This file has the version for a sequence that
starts with a random word: for a law `μ` of the first `k` terms and Markov kernels `κ n`, `n ≥ k`,
from the words of length `n`, there is one law of sequences for which the first `k` terms have law
`μ` and, for every `n ≥ k`, the term `n` has conditional law `κ n` given the first `n` terms. The
measurable space of the terms is arbitrary, and nothing is assumed on the conditional laws of the
first `k` terms, which may not exist.

LML's `ProbabilityTheory.Kernel.trajMeasureFin` is the case `k = 0`, for terms in spaces that may
depend on the time.

## Main statements

* `ProbabilityTheory.Kernel.hasCondDistrib_traj_comp`: when the terms up to time `a` have the
  s-finite law `μ`, the sequence of law `Kernel.traj κ a ∘ₘ μ` has the conditional law `κ b` at time
  `b + 1`, for `b ≥ a`.
* `MeasureTheory.Measure.ext_of_hasCondDistrib_initSeg`: a finite law of sequences is determined by
  the law of the first `k` terms and the conditional laws of the next ones.
* `ProbabilityTheory.exists_hasCondDistrib_initSeg`: a measure on sequences with a given s-finite
  law of the first `k` terms and given conditional laws of the next ones, Markov kernels, exists.
* `ProbabilityTheory.existsUnique_hasCondDistrib_initSeg`: if the law of the first `k` terms is
  finite, there is exactly one.

## Implementation notes

`hasCondDistrib_traj_comp` generalizes Tau Ceti's
`Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure_of_sFinite`, which is the case
`a = 0`, with the same proof. The existence theorem starts Mathlib's `Kernel.traj` at time `k`, from
the law `μ ⊗ₘ κ k` of the first `k + 1` terms.
-/

public section

open Finset MeasureTheory Preorder ProbabilityTheory

/-- **The conditional laws of a trajectory after a random past.** Let `κ n` be Markov kernels from
the trajectories up to time `n` to the terms of time `n + 1`. If the terms up to time `a` are drawn
from an s-finite measure `μ` and the next ones from the kernels `κ`, then for every `b ≥ a` the term
of time `b + 1` has conditional law `κ b` given the terms up to time `b`. -/
theorem ProbabilityTheory.Kernel.hasCondDistrib_traj_comp {X : ℕ → Type*}
    [∀ n, MeasurableSpace (X n)] {κ : (n : ℕ) → Kernel (Π i : Iic n, X i) (X (n + 1))}
    [∀ n, IsMarkovKernel (κ n)] {a b : ℕ} (hab : a ≤ b) (μ : Measure (Π i : Iic a, X i))
    [SFinite μ] :
    HasCondDistrib (fun x : Π n, X n ↦ x (b + 1)) (frestrictLe b) (κ b) (traj κ a ∘ₘ μ) := by
  have h_meas : Measurable fun x : Π n, X n ↦ (frestrictLe (π := X) b x, x (b + 1)) := by fun_prop
  -- the identity for a fixed past
  have h_step : (Kernel.id ×ₖ κ b) ∘ₖ partialTraj κ a b =
      (traj κ a).map fun x ↦ (frestrictLe b x, x (b + 1)) := by
    ext x₀ : 1
    simpa [comp_apply, ← Measure.compProd_eq_comp_prod, map_apply _ h_meas] using
      partialTraj_compProd_eq_map_traj (κ := κ) (x₀ := x₀) hab
  refine ⟨h_meas.aemeasurable, ?_⟩
  simp [Measure.compProd_eq_comp_prod, Measure.map_comp _ _ h_meas,
    Measure.map_comp _ _ (measurable_frestrictLe b), traj_map_frestrictLe, Measure.comp_assoc,
    h_step]

variable {A : Type*} [MeasurableSpace A] {k : ℕ} {κ : (n : ℕ) → Kernel (Fin n → A) A}

/-- **Uniqueness of the law of a sequence with given conditional laws.** If, under the finite
measure `P` and under `Q`, the first `k` terms of a sequence have the same law and, for every
`n ≥ k`, the term `n` has the same conditional law `κ n` given the first `n` terms, then
`P = Q`. -/
theorem MeasureTheory.Measure.ext_of_hasCondDistrib_initSeg {P Q : Measure (ℕ → A)}
    [IsFiniteMeasure P] (h : P.map (initSeg k) = Q.map (initSeg k))
    (hP : ∀ n ≥ k, HasCondDistrib (fun ω ↦ ω n) (initSeg n) (κ n) P)
    (hQ : ∀ n ≥ k, HasCondDistrib (fun ω ↦ ω n) (initSeg n) (κ n) Q) : P = Q := by
  have h_initSeg (n : ℕ) (hn : k ≤ n) : P.map (initSeg n) = Q.map (initSeg n) := by
    induction n, hn using Nat.le_induction with
    | base => exact h
    | succ n hn ih =>
      have h_snoc : initSeg (𝓧 := A) (n + 1) =
          (MeasurableEquiv.finSuccProd A n).symm ∘ fun ω ↦ (initSeg n ω, ω n) :=
        funext fun ω ↦ (MeasurableEquiv.eq_symm_apply _).2 (MeasurableEquiv.finSuccProd_initSeg n ω)
      rw [h_snoc, ← Measure.map_map (by fun_prop) (by fun_prop), (hP n hn).map_eq, ih,
        ← (hQ n hn).map_eq, Measure.map_map (by fun_prop) (by fun_prop)]
  refine TauCeti.Probability.measure_eq_of_prefixProj_map_eq fun n ↦ ?_
  have h_proj : TauCeti.Probability.prefixProj A n =
      (fun w i ↦ w (Fin.castLE (Nat.le_add_right n k) i)) ∘ initSeg (n + k) := by
    ext ω i
    simp
  rw [h_proj, ← Measure.map_map (by fun_prop) (by fun_prop), h_initSeg _ (Nat.le_add_left k n),
    Measure.map_map (by fun_prop) (by fun_prop)]

namespace ProbabilityTheory

/-- **Existence of the law of a sequence with given conditional laws.** For an s-finite measure `μ`
on the words of length `k` and Markov kernels `κ n`, `n ≥ k`, there is a measure on sequences for
which the first `k` terms have law `μ` and, for every `n ≥ k`, the term `n` has conditional law
`κ n` given the first `n` terms. -/
theorem exists_hasCondDistrib_initSeg (μ : Measure (Fin k → A)) [SFinite μ]
    (hκ : ∀ n ≥ k, IsMarkovKernel (κ n)) :
    ∃ P : Measure (ℕ → A), P.map (initSeg k) = μ ∧
      ∀ n ≥ k, HasCondDistrib (fun ω ↦ ω n) (initSeg n) (κ n) P := by
  have := hκ k le_rfl
  -- the kernels of Mathlib's `Kernel.traj`, given by `κ` from time `k` on, and arbitrary before
  let η (n : ℕ) : Kernel (Iic n → A) A := if k ≤ n + 1 then
    (κ (n + 1)).comap (MeasurableEquiv.finSuccPiIic (fun _ ↦ A) n).symm (by fun_prop) else
    Kernel.deterministic (fun w ↦ w ⟨n, mem_Iic.2 le_rfl⟩) (by fun_prop)
  have hη (n : ℕ) : IsMarkovKernel (η n) := by
    by_cases hn : k ≤ n + 1
    · have := hκ _ hn
      simp only [η, hn, ite_true]
      infer_instance
    · simp only [η, hn, ite_false]
      infer_instance
  -- the first `k + 1` terms have law `μ ⊗ₘ κ k`, and the next ones are drawn from the kernels
  let e : (Fin k → A) × A ≃ᵐ (Iic k → A) :=
    (MeasurableEquiv.finSuccProd A k).symm.trans (MeasurableEquiv.finSuccPiIic (fun _ ↦ A) k)
  let P : Measure (ℕ → A) := Kernel.traj (X := fun _ ↦ A) η k ∘ₘ (μ ⊗ₘ κ k).map e
  have h_law : HasLaw (fun ω ↦ (initSeg k ω, ω k)) (μ ⊗ₘ κ k) P := by
    have h_restrict : P.map (frestrictLe k) = (μ ⊗ₘ κ k).map e := by
      rw [Measure.map_comp _ _ (measurable_frestrictLe k), Kernel.traj_map_frestrictLe,
        Kernel.partialTraj_self, Measure.id_comp]
    have h_symm : (fun ω : ℕ → A ↦ (initSeg k ω, ω k)) = e.symm ∘ frestrictLe k := by
      ext <;> simp [e]
    refine ⟨by fun_prop, ?_⟩
    rw [h_symm, ← Measure.map_map (by fun_prop) (by fun_prop), h_restrict,
      MeasurableEquiv.map_symm_map]
  refine ⟨P, h_law.fst_of_compProd.map_eq, fun n hn ↦ ?_⟩
  rcases hn.eq_or_lt with rfl | hn
  · exact h_law.hasCondDistrib_of_compProd
  · obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have := hκ _ hn.le
    have h := Kernel.hasCondDistrib_traj_comp (X := fun _ ↦ A) (κ := η) (Nat.le_of_lt_succ hn)
      ((μ ⊗ₘ κ k).map e)
    simp only [η, hn.le, ite_true] at h
    rw [initSeg_def, ← MeasurableEquiv.finSuccPiIic_symm_comp_frestrictLe (X := fun _ ↦ A)]
    exact h.comp_right

/-- **Existence and uniqueness of the law of a sequence with given conditional laws.** For a finite
measure `μ` on the words of length `k` and Markov kernels `κ n`, `n ≥ k`, there is exactly one
measure on sequences for which the first `k` terms have law `μ` and, for every `n ≥ k`, the term `n`
has conditional law `κ n` given the first `n` terms. -/
theorem existsUnique_hasCondDistrib_initSeg (μ : Measure (Fin k → A)) [IsFiniteMeasure μ]
    (hκ : ∀ n ≥ k, IsMarkovKernel (κ n)) :
    ∃! P : Measure (ℕ → A), P.map (initSeg k) = μ ∧
      ∀ n ≥ k, HasCondDistrib (fun ω ↦ ω n) (initSeg n) (κ n) P := by
  obtain ⟨P, hPμ, hP⟩ := exists_hasCondDistrib_initSeg μ hκ
  have : IsFiniteMeasure (P.map (initSeg k)) := by rwa [hPμ]
  have : IsFiniteMeasure P := Measure.isFiniteMeasure_of_map (measurable_initSeg k).aemeasurable
  exact ⟨P, ⟨hPμ, hP⟩, fun Q hQ ↦
    (Measure.ext_of_hasCondDistrib_initSeg (hPμ.trans hQ.1.symm) hP hQ.2).symm⟩

end ProbabilityTheory
