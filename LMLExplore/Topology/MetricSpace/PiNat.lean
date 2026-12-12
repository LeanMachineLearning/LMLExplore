/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Topology.MetricSpace.PiNat

/-!
# Cylinders of sequence spaces, and bar induction on them

Mathlib's `PiNat.cylinder x n` is the set of the sequences of `∀ n, E n` that agree with `x` at the
indices below `n`. For discrete spaces `E n`, the cylinders around `x` are a basis of its
neighbourhoods. This file records that fact, and the induction principle that descriptive set theory
draws from cylinders: a property of sets that holds for a cylinder as soon as it holds for its
subcylinders of the next length, and that holds for some cylinder around each sequence, holds for
the whole space. Lusin's and Novikov's separation theorems can be proved in this way.

## Main statements

* `PiNat.exists_cylinder_subset`: in a product of discrete spaces, each neighbourhood of a sequence
  contains a cylinder around it.
* `PiNat.cylinder_induction`: bar induction on the cylinders of `∀ n, E n`.
-/

public section

open Function Set Topology

namespace PiNat

variable {E : ℕ → Type*}

/-- In a product of discrete spaces, each neighbourhood of a sequence contains a cylinder around
it. -/
theorem exists_cylinder_subset [∀ n, TopologicalSpace (E n)] [∀ n, DiscreteTopology (E n)]
    {x : ∀ n, E n} {s : Set (∀ n, E n)} (hs : s ∈ 𝓝 x) : ∃ n, cylinder x n ⊆ s := by
  obtain ⟨_, ⟨y, n, rfl⟩, hx, hys⟩ := (isTopologicalBasis_cylinders E).mem_nhds_iff.1 hs
  exact ⟨n, by rwa [mem_cylinder_iff_eq.1 hx]⟩

/-- **Bar induction on cylinders.** Let `P` be a property of sets of sequences such that
`P (cylinder x n)` holds whenever `P` holds for each of the cylinders of length `n + 1` that
partition `cylinder x n`, and such that each sequence `x` has a cylinder `cylinder x n` for which
`P` holds. Then `P` holds for the whole space, when it is nonempty. -/
theorem cylinder_induction [Nonempty (∀ n, E n)] {P : Set (∀ n, E n) → Prop}
    (step : ∀ x n, (∀ y, P (cylinder (update x n y) (n + 1))) → P (cylinder x n))
    (bar : ∀ x, ∃ n, P (cylinder x n)) : P univ := by
  by_contra h
  -- If `P` fails for a cylinder, it fails for a cylinder one step longer.
  have next (n : ℕ) (x : {x // ¬P (cylinder x n)}) :
      ∃ y : {y // ¬P (cylinder y (n + 1))}, y.val ∈ cylinder x.val n := by
    obtain ⟨y, hy⟩ := not_forall.1 (mt (step x.val n) x.property)
    exact ⟨⟨_, hy⟩, update_mem_cylinder _ _ _⟩
  choose F hF using next
  -- This gives a decreasing sequence of cylinders `cylinder (s n) n` for which `P` fails.
  let s : ∀ n, {x // ¬P (cylinder x n)} := fun n ↦
    n.rec ⟨Classical.arbitrary _, by rwa [cylinder_zero]⟩ F
  have hs {i n : ℕ} (hin : i < n) : (s n).val i = (s (i + 1)).val i := by
    induction n, hin using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact (mem_cylinder_iff.1 (hF n (s n)) i hn).trans ih
  -- `P` fails for every cylinder around the limit `z` of the sequence `s`.
  obtain ⟨n, hn⟩ := bar fun i ↦ (s (i + 1)).val i
  refine (s n).property ?_
  rwa [mem_cylinder_iff_eq.1 (mem_cylinder_iff.2 fun i hi ↦ hs hi)]

end PiNat
