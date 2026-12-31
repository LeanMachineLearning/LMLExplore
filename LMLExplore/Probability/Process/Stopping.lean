/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Probability.Process.Stopping
public import LMLExplore.Data.ENat.Basic
public import TauCeti.Probability.Process.Filtration.Comp
import Mathlib.MeasureTheory.Function.FactorsThrough

/-!
# Stopping times valued in `WithTop ℕ` and stopped adapted processes

A stopping time of a filtration indexed by `ℕ` takes values in `WithTop ℕ`, which Mathlib equips
with its Borel σ-algebra, and `IsStoppingTime.measurable'` is measurability for that σ-algebra.
This file restates Mathlib's stopping-time API for `WithTop ℕ`-valued times at the cast
`(n : WithTop ℕ)` of a natural number.

A process that is adapted, in the sense of measurability, to a filtration indexed by a discrete
order stays adapted when it is stopped at a stopping time; Mathlib states this for strongly adapted
processes. Finally, two stopping times can be glued along an event known at an earlier stopping
time, which is how a statistician switches between two stopping rules after seeing the data.
A statistician can also wait until time `n`, and then apply to the data that come after `n` a
stopping time chosen from the information at `n`: this is again a stopping time.

For a strictly increasing sequence `t` of block ends, a process `E` of the reduced filtration
`ℱ.comp ht.monotone` (Tau Ceti's `MeasureTheory.Filtration.comp`), whose time `k` is `ℱ (t k)`, is
lifted to `ℱ` by setting it to `0` off the block ends: `Function.extend t E 0`. The index of the
first block end at or after a stopping time of `ℱ` is a stopping time of the reduced filtration, at
which the process dominates its lift.

## Main statements

* `MeasureTheory.IsStoppingTime.comp`, `MeasureTheory.IsStoppingTime.measurable_comp`: composed
  with a map that is measurable between two filtrations at every time, a stopping time is a stopping
  time, and the map is measurable between the σ-algebras of the two stopping times;
  `MeasureTheory.IsStoppingTime.measurableSpace_comp_eq_comap`: if a filtration indexed by `ℕ` is
  the inverse image of the other one by the map, so is the σ-algebra of the composed stopping time.
* `MeasureTheory.IsStoppingTime.measurableSet_le_natCast`,
  `MeasureTheory.IsStoppingTime.measurableSet_natCast_lt`, `MeasureTheory.isStoppingTime_natCast`,
  `MeasureTheory.IsStoppingTime.min_natCast`: Mathlib's stopping-time API for `WithTop ℕ`-valued
  times, stated at the cast `(n : WithTop ℕ)` rather than the coercion `WithTop.some n`.
* `MeasureTheory.IsStoppingTime.measurable_toNat`: the natural number `ENat.toNat (τ ω)` is
  measurable.
* `MeasureTheory.iUnion_setOf_le_natCast`: a time `τ : Ω → WithTop ℕ` is finite exactly on the
  union of the sets `{τ ≤ n}` over `n : ℕ`.
* `MeasureTheory.IsStoppingTime.measurableSet_le_and_lt_top`: for stopping times `τ` and `σ`, the
  event `{τ ≤ σ, τ < ⊤}` is measurable.
* `MeasureTheory.isStoppingTime_add_one_iff`: for filtrations with `𝒢 (n + 1) = ℱ n`, a time `τ`
  is a stopping time of `ℱ` exactly when `τ + 1` is one of `𝒢`.
* `MeasureTheory.IsStoppingTime.comp_sub_natCast`: if `φ` completes a past of length `k`, in the
  sense that `φ` is measurable from `𝒢 n` to `ℱ (k + n)` for every `n`, then the time `τ (φ ω) - k`
  that a stopping time `τ` of `ℱ` takes after this past is a stopping time of `𝒢`.
* `MeasureTheory.IsStoppingTime.sub_one`, `MeasureTheory.IsStoppingTime.measurableSpace_le_sub_one`:
  for filtrations with `𝒢 (n + 1) = ℱ n`, `τ - 1` is a stopping time of `ℱ` if `τ` is one of `𝒢`,
  and what is known of `𝒢` at time `τ` is known of `ℱ` at time `τ - 1`.
* `MeasureTheory.isStoppingTime_natCast_add_comp`: if `Y` is what comes after time `n` and `Z` is
  known at time `n`, then `n + σ (Z ω) (Y ω)` is a stopping time, for random times `σ z` such that
  the events `σ z ω' ≤ k` are jointly measurable;
  `MeasureTheory.isStoppingTime_natCast_add_comp_of_countable`: for countably many stopping times
  `σ z`.
* `MeasureTheory.IsStoppingTime.eq_zero_or_one_le`: if `𝒢 0 = ⊥`, a stopping time of `𝒢` is `0`
  everywhere or at least `1` everywhere.
* `MeasureTheory.IsStoppingTime.one_le_of_measure_le_zero_lt`: if `𝒢 0 = ⊥`, a stopping time of `𝒢`
  is at least `1` everywhere if, under some measure, it is not almost surely `0`.
* `MeasureTheory.IsStoppingTime.one_le_of_mul_measure_le_one`: if `𝒢 0 = ⊥`, a stopping time of `𝒢`
  is at least `1` everywhere if, for some `c > 1`, some `n` and some probability measure, the
  probability that it is at most `n`, multiplied by `c`, is at most `1`.
* `MeasureTheory.IsStoppingTime.eq_zero_or_exists_eq_add_one`: if moreover `𝒢 (n + 1) = ℱ n`, a
  stopping time of `𝒢` is `0` everywhere or `σ + 1` for a stopping time `σ` of `ℱ`.
* `MeasureTheory.Adapted.shift`, `MeasureTheory.adapted_shift_iff`: for filtrations with
  `𝒢 (n + 1) = ℱ n`, a process `M` with `M 0` measurable at time `0` is adapted to `𝒢` exactly
  when its shift `fun n ↦ M (n + 1)` is adapted to `ℱ`.
* `MeasureTheory.IsStoppingTime.eq_of_forall_le`: a stopping time of the coordinate filtration
  `Filtration.piLE` is determined, where it is finite, by the coordinates up to it.
* `MeasureTheory.Adapted.stoppedProcess_of_discrete`: a stopped adapted process is adapted.
* `MeasureTheory.IsStoppingTime.iInf_nat`: the infimum of countably many stopping times of a
  filtration indexed by `ℕ` is a stopping time.
* `MeasureTheory.IsStoppingTime.piecewise_of_stoppingTime_le`: two stopping times at least a
  stopping time `ρ`, glued along a set of the σ-algebra at `ρ`, form a stopping time.
* `MeasureTheory.exists_isStoppingTime_forall_mem_finset_eq`: finitely many stopping times with
  values in `[k, N]`, one for each value of a variable known at time `k` in a space with measurable
  singletons, glue into a stopping time.
* `MeasureTheory.exists_isStoppingTime_forall_mem_eq`: for finitely many disjoint events `A k`, each
  known at the time `t k`, some bounded stopping time is `t k` on `A k`.
* `MeasureTheory.Adapted.extend`: the lift of a process adapted to the reduced filtration is
  adapted.
* `MeasureTheory.IsStoppingTime.exists_isStoppingTime_comp_stoppedValue_extend_le`: the first block
  end after a stopping time, at which a nonnegative process dominates its lift.

## Implementation notes

`MeasureTheory.isStoppingTime_natCast_add_comp` is adapted from
`EValuesResearch/ForLMLExplore/Probability/ProductMeasure/Restart.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, which has the case of the coordinates of a
sequence and of an integer `Z`. `MeasureTheory.exists_isStoppingTime_forall_mem_eq` is adapted from
`EValuesResearch/Results/Atlas/PriceLowerBound.lean` in the same repository at commit `7eebb86`.
-/

public section

open TopologicalSpace
open scoped ENNReal

namespace MeasureTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- If the indexing order has the discrete topology, then the stopped process of an adapted
process with values in a second-countable pseudo-metrizable Borel space is adapted. This is the
measurable form of Mathlib's `StronglyAdapted.stoppedProcess_of_discrete`. -/
theorem Adapted.stoppedProcess_of_discrete {ι γ : Type*} [Nonempty ι] [LinearOrder ι]
    [TopologicalSpace ι] [SecondCountableTopology ι] [OrderTopology ι] [MeasurableSpace ι]
    [BorelSpace ι] [DiscreteTopology ι] [TopologicalSpace γ] [PseudoMetrizableSpace γ]
    [SecondCountableTopology γ] [MeasurableSpace γ] [BorelSpace γ] {f : Filtration ι mΩ}
    {u : ι → Ω → γ} (hu : Adapted f u) {τ : Ω → WithTop ι} (hτ : IsStoppingTime f τ) :
    Adapted f (stoppedProcess u τ) :=
  (hu.stronglyAdapted.stoppedProcess_of_discrete hτ).adapted

/-! ### Stopping times composed with a map -/

section Comp

variable {ι Ω' : Type*} [Preorder ι] {mΩ' : MeasurableSpace Ω'} {f : Filtration ι mΩ}
  {g : Filtration ι mΩ'} {τ : Ω → WithTop ι} {φ : Ω' → Ω}

/-- A stopping time composed with a map that is measurable between two filtrations at every time is
a stopping time. -/
theorem IsStoppingTime.comp (hτ : IsStoppingTime f τ) (hφ : ∀ i, Measurable[g i, f i] φ) :
    IsStoppingTime g fun ω ↦ τ (φ ω) :=
  fun i ↦ hφ i (hτ i)

/-- A map that is measurable between two filtrations at every time is measurable between the
σ-algebras of a stopping time `τ` and of its composition with the map: a variable known at `τ`,
composed with the map, is known at the composed stopping time. -/
theorem IsStoppingTime.measurable_comp (hτ : IsStoppingTime f τ)
    (hφ : ∀ i, Measurable[g i, f i] φ) :
    Measurable[(hτ.comp hφ).measurableSpace, hτ.measurableSpace] φ := by
  have hφ_iSup : Measurable[⨆ i, g i, ⨆ i, f i] φ := by
    rw [measurable_iff_comap_le, MeasurableSpace.comap_iSup]
    exact iSup_mono fun i ↦ (hφ i).comap_le
  intro s hs
  have h := (hτ.measurableSet s).1 hs
  exact ((hτ.comp hφ).measurableSet _).2 ⟨hφ_iSup h.1, fun i ↦ hφ i (h.2 i)⟩

/-- Let the filtration `𝒢` be the inverse image by `φ` of the filtration `ℱ`, both indexed by `ℕ`.
The σ-algebra of the composition of a stopping time `σ` of `ℱ` with `φ` is the inverse image by `φ`
of the σ-algebra of `σ`. -/
theorem IsStoppingTime.measurableSpace_comp_eq_comap {ℱ : Filtration ℕ mΩ} {𝒢 : Filtration ℕ mΩ'}
    {σ : Ω → WithTop ℕ} (hσ : IsStoppingTime ℱ σ) (h𝒢 : ∀ n, 𝒢 n = (ℱ n).comap φ) :
    (hσ.comp fun n ↦ measurable_iff_comap_le.2 (h𝒢 n).ge).measurableSpace =
      hσ.measurableSpace.comap φ := by
  have hφ (n : ℕ) : Measurable[𝒢 n, ℱ n] φ := measurable_iff_comap_le.2 (h𝒢 n).ge
  refine le_antisymm (fun s hs ↦ ?_) (hσ.measurable_comp hφ).comap_le
  -- the trace of `s` on each event `{σ ∘ φ = n}`, and `s` itself, are inverse images by `φ`
  have hn (n : ℕ) : ∃ t, MeasurableSet[ℱ n] t ∧ φ ⁻¹' t = s ∩ {ω | σ (φ ω) = n} := by
    rw [← MeasurableSpace.measurableSet_comap, ← h𝒢 n]
    exact ((hσ.comp hφ).measurableSet_inter_eq_iff s n).1
      (hs.inter ((hσ.comp hφ).measurableSet_eq' n))
  obtain ⟨t, ht, htφ⟩ : ∃ t, MeasurableSet[⨆ n, ℱ n] t ∧ φ ⁻¹' t = s := by
    rw [← MeasurableSpace.measurableSet_comap, MeasurableSpace.comap_iSup,
      ← iSup_congr h𝒢]
    exact (((hσ.comp hφ).measurableSet s).1 hs).1
  choose u hu huφ using hn
  refine MeasurableSpace.measurableSet_comap.2
    ⟨(⋃ n : ℕ, u n ∩ {ω | σ ω = n}) ∪ t ∩ {ω | σ ω = ⊤}, ?_, ?_⟩
  · refine (MeasurableSet.iUnion fun n ↦ (hσ.measurableSet_inter_eq_iff _ n).2
      ((hu n).inter (hσ.measurableSet_eq n))).union ((hσ.measurableSet _).2
        ⟨ht.inter hσ.measurableSet_eq_top', fun n ↦ ?_⟩)
    convert MeasurableSet.empty using 1
    ext ω
    simp +contextual
  · ext ω
    have h (n : ℕ) : φ ω ∈ u n ↔ ω ∈ s ∧ σ (φ ω) = n := Set.ext_iff.1 (huφ n) ω
    have h' : φ ω ∈ t ↔ ω ∈ s := Set.ext_iff.1 htφ ω
    cases hω : σ (φ ω) <;> simp [h, h', hω]

end Comp

/-! ### Stopping times in `WithTop ℕ` at the cast of a natural number

Mathlib's stopping-time API is stated at the coercion `WithTop.some n`, while statements about
`WithTop ℕ`-valued times use the cast `(n : WithTop ℕ)`; the following lemmas convert between them
by `Nat.cast_withTop`. -/

section NatCast

variable {ℱ : Filtration ℕ mΩ} {τ : Ω → WithTop ℕ}

/-- For a stopping time with values in `WithTop ℕ`, `{ω | τ ω ≤ n}` is `ℱ n`-measurable, at the
cast `(n : WithTop ℕ)`. -/
theorem IsStoppingTime.measurableSet_le_natCast (hτ : IsStoppingTime ℱ τ) (n : ℕ) :
    MeasurableSet[ℱ n] {ω | τ ω ≤ n} := by
  rw [Nat.cast_withTop]
  exact hτ n

/-- For a stopping time with values in `WithTop ℕ`, `{ω | n < τ ω}` is `ℱ n`-measurable, at the
cast `(n : WithTop ℕ)`. -/
theorem IsStoppingTime.measurableSet_natCast_lt (hτ : IsStoppingTime ℱ τ) (n : ℕ) :
    MeasurableSet[ℱ n] {ω | (n : WithTop ℕ) < τ ω} := by
  rw [Nat.cast_withTop]
  exact hτ.measurableSet_gt n

/-- For a stopping time `τ` with values in `WithTop ℕ`, the natural number `ENat.toNat (τ ω)`, which
is `τ ω` when it is finite, is measurable. -/
theorem IsStoppingTime.measurable_toNat (hτ : IsStoppingTime ℱ τ) :
    Measurable fun ω ↦ ENat.toNat (τ ω) :=
  (measurable_of_countable fun n : WithTop ℕ ↦ ENat.toNat n).comp hτ.measurable'

/-- The constant time `(n : WithTop ℕ)` is a stopping time. -/
theorem isStoppingTime_natCast (n : ℕ) : IsStoppingTime ℱ fun _ ↦ (n : WithTop ℕ) := by
  rw [Nat.cast_withTop]
  exact isStoppingTime_const ℱ n

/-- The minimum of a stopping time with values in `WithTop ℕ` and the cast `(n : WithTop ℕ)` is a
stopping time. -/
theorem IsStoppingTime.min_natCast (hτ : IsStoppingTime ℱ τ) (n : ℕ) :
    IsStoppingTime ℱ fun ω ↦ min (τ ω) n := by
  rw [Nat.cast_withTop]
  exact hτ.min_const n

/-- A time with values in `WithTop ℕ` is finite exactly where it is at most some `n : ℕ`. -/
theorem iUnion_setOf_le_natCast (τ : Ω → WithTop ℕ) :
    ⋃ n : ℕ, {ω | τ ω ≤ n} = {ω | τ ω < ⊤} := by
  ext ω
  cases h : τ ω
  · simp [h]
  · simpa [h] using ⟨_, le_rfl⟩

/-- For stopping times `τ` and `σ` with values in `WithTop ℕ`, the event `{τ ≤ σ, τ < ⊤}` that `τ`
is finite and comes no later than `σ` is measurable. -/
theorem IsStoppingTime.measurableSet_le_and_lt_top (hτ : IsStoppingTime ℱ τ) {σ : Ω → WithTop ℕ}
    (hσ : IsStoppingTime ℱ σ) : MeasurableSet {ω | τ ω ≤ σ ω ∧ τ ω < ⊤} :=
  -- the preimage under `(τ, σ)` of a set of pairs of times, all of which are measurable
  (hτ.measurable'.prodMk hσ.measurable')
    (.of_discrete (s := {p : WithTop ℕ × WithTop ℕ | p.1 ≤ p.2 ∧ p.1 < ⊤}))

end NatCast

/-! ### Stopping times of filtrations indexed by `ℕ` -/

section Nat

variable {ℱ : Filtration ℕ mΩ} {τ : Ω → WithTop ℕ}

/-- A stopping time of the coordinate filtration `Filtration.piLE` is determined by the
coordinates up to it: if `τ ω = n` and `ω'` agrees with `ω` up to `n`, then `τ ω' = n`. -/
theorem IsStoppingTime.eq_of_forall_le {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    {τ : (∀ i, X i) → WithTop ℕ} (hτ : IsStoppingTime Filtration.piLE τ) {ω ω' : ∀ i, X i}
    {n : ℕ} (hn : τ ω = n) (h : ∀ i ≤ n, ω i = ω' i) : τ ω' = n := by
  have hm : MeasurableSet[Filtration.piLE n] {ω' | τ ω' = n} := by
    simpa using hτ.measurableSet_eq n
  have hd : DependsOn ({ω' | τ ω' = n}.indicator fun _ ↦ (1 : ℕ)) (Set.Iic n) :=
    (measurable_const.indicator hm).dependsOn_of_piLE
  have h1 := hd fun i hi ↦ h i hi
  by_contra hne
  simp [Set.indicator, hne, hn] at h1

/-- For filtrations with `𝒢 (n + 1) = ℱ n`, such as `Filtration.piLT` and `Filtration.piLE`, a
random time `τ` is a stopping time of `ℱ` exactly when `τ + 1` is a stopping time of `𝒢`. -/
theorem isStoppingTime_add_one_iff {𝒢 : Filtration ℕ mΩ} (h : ∀ n, 𝒢 (n + 1) = ℱ n) :
    IsStoppingTime 𝒢 (fun ω ↦ τ ω + 1) ↔ IsStoppingTime ℱ τ := by
  have hset (n : ℕ) : {ω | τ ω + 1 ≤ ((n + 1 : ℕ) : WithTop ℕ)} = {ω | τ ω ≤ n} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Nat.cast_add, Nat.cast_one]
    exact WithTop.add_le_add_iff_right WithTop.one_ne_top
  refine ⟨fun hτ n ↦ ?_, fun hτ n ↦ ?_⟩
  · rw [← Nat.cast_withTop, ← h, ← hset]
    exact hτ.measurableSet_le_natCast (n + 1)
  · rcases n with _ | n
    · convert @MeasurableSet.empty _ (𝒢 0) using 1
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le (by simp) le_add_self
    · rw [← Nat.cast_withTop, h, hset]
      exact hτ.measurableSet_le_natCast n

/-- **A stopping time after a given past.** Let `φ` be a map that is measurable from `𝒢 n` to
`ℱ (k + n)` for every `n`, such as the map that puts `k` given observations before a sequence. If
`τ` is a stopping time of `ℱ`, the time `τ (φ ω) - k` that it takes after the past of length `k` is
a stopping time of `𝒢`. -/
theorem IsStoppingTime.comp_sub_natCast {Ω' : Type*} {mΩ' : MeasurableSpace Ω'}
    {𝒢 : Filtration ℕ mΩ'} {φ : Ω' → Ω} {k : ℕ} (hτ : IsStoppingTime ℱ τ)
    (hφ : ∀ n, Measurable[𝒢 n, ℱ (k + n)] φ) :
    IsStoppingTime 𝒢 fun ω ↦ τ (φ ω) - (k : WithTop ℕ) := by
  intro n
  rw [← Nat.cast_withTop]
  simpa only [tsub_le_iff_left, Nat.cast_add, Set.preimage_ofPred_eq] using
    hφ n (hτ.measurableSet_le_natCast (k + n))

/-- For filtrations with `𝒢 (n + 1) = ℱ n`, such as `Filtration.piLT` and `Filtration.piLE`, if
`τ` is a stopping time of `𝒢`, then `τ - 1`, which is `0` where `τ = 0`, is a stopping time of
`ℱ`. -/
theorem IsStoppingTime.sub_one {𝒢 : Filtration ℕ mΩ} (h : ∀ n, 𝒢 (n + 1) = ℱ n)
    (hτ : IsStoppingTime 𝒢 τ) : IsStoppingTime ℱ fun ω ↦ τ ω - 1 := by
  simpa using hτ.comp_sub_natCast (φ := id) (k := 1) fun n ↦ by
    rw [Nat.add_comm, h]
    exact measurable_id

/-- For filtrations with `𝒢 (n + 1) = ℱ n`, such as `Filtration.piLT` and `Filtration.piLE`, and a
stopping time `τ` of `𝒢`, an event known of `𝒢` at time `τ` is known of `ℱ` at time `τ - 1`. -/
theorem IsStoppingTime.measurableSpace_le_sub_one {𝒢 : Filtration ℕ mΩ}
    (h : ∀ n, 𝒢 (n + 1) = ℱ n) (hτ : IsStoppingTime 𝒢 τ) :
    hτ.measurableSpace ≤ (hτ.sub_one h).measurableSpace := by
  refine fun s hs ↦ ((hτ.sub_one h).measurableSet s).2 ⟨?_, fun n ↦ ?_⟩
  · exact iSup_mono' (fun n ↦ ⟨n, (𝒢.mono n.le_succ).trans_eq (h n)⟩) s hs.1
  · have h1 := hs.2 (n + 1)
    rw [h, ← Nat.cast_withTop] at h1
    simpa only [← Nat.cast_withTop, tsub_le_iff_right, Nat.cast_add, Nat.cast_one] using h1

/-- **Waiting for `n` steps, and then stopping at a time chosen from the information at `n`.** Let
`ℱ` and `𝒢` be filtrations indexed by `ℕ`, and let `Y` be a map such that what `𝒢` knows of `Y` at
time `k` is known by `ℱ` at time `k + n`. Let `Z` be known by `ℱ` at time `n`, and let `σ z` be
random times on the space of `𝒢`, for `z` in the space of `Z`, such that the event `σ z ω' ≤ k` is
jointly measurable in `z` and, for `𝒢 k`, in `ω'`. Then `n + σ (Z ω) (Y ω)` is a stopping time of
`ℱ`. -/
theorem isStoppingTime_natCast_add_comp {Ω' α : Type*} {mΩ' : MeasurableSpace Ω'}
    {mα : MeasurableSpace α} {𝒢 : Filtration ℕ mΩ'} {n : ℕ} {Y : Ω → Ω'}
    (hY : ∀ k, Measurable[ℱ (k + n), 𝒢 k] Y) {Z : Ω → α} (hZ : Measurable[ℱ n] Z)
    {σ : α → Ω' → WithTop ℕ}
    (hσ : ∀ k : ℕ, MeasurableSet[mα.prod (𝒢 k)] {p : α × Ω' | σ p.1 p.2 ≤ k}) :
    IsStoppingTime ℱ fun ω ↦ n + σ (Z ω) (Y ω) := by
  intro i
  rcases lt_or_ge i n with hi | hi
  · -- before time `n` the random time has not stopped yet
    convert @MeasurableSet.empty _ (ℱ i) using 1
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    exact (WithTop.coe_lt_coe.2 hi).trans_le le_self_add
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
    have hZY : Measurable[ℱ (k + n), mα.prod (𝒢 k)] fun ω ↦ (Z ω, Y ω) :=
      (hZ.mono (ℱ.mono (Nat.le_add_left n k)) le_rfl).prodMk (hY k)
    convert hZY (hσ k) using 1
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    rw [Nat.add_comm k n, ← Nat.cast_withTop, Nat.cast_add]
    exact WithTop.add_le_add_iff_left (WithTop.natCast_ne_top n)

/-- **Waiting for `n` steps, and then stopping at one of countably many stopping times.** Let `ℱ`
and `𝒢` be filtrations indexed by `ℕ`, and let `Y` be a map such that what `𝒢` knows of `Y` at time
`k` is known by `ℱ` at time `k + n`. If `Z`, with values in a countable space with measurable
singletons, is known by `ℱ` at time `n`, and every `σ z` is a stopping time of `𝒢`, then
`n + σ (Z ω) (Y ω)` is a stopping time of `ℱ`. -/
theorem isStoppingTime_natCast_add_comp_of_countable {Ω' α : Type*} {mΩ' : MeasurableSpace Ω'}
    [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α] {𝒢 : Filtration ℕ mΩ'} {n : ℕ}
    {Y : Ω → Ω'} (hY : ∀ k, Measurable[ℱ (k + n), 𝒢 k] Y) {Z : Ω → α} (hZ : Measurable[ℱ n] Z)
    {σ : α → Ω' → WithTop ℕ} (hσ : ∀ z, IsStoppingTime 𝒢 (σ z)) :
    IsStoppingTime ℱ fun ω ↦ n + σ (Z ω) (Y ω) := by
  refine isStoppingTime_natCast_add_comp hY hZ fun k ↦ ?_
  let : MeasurableSpace Ω' := 𝒢 k
  exact measurableSet_setOfPred.2 <| measurable_from_prod_countable_right fun z ↦
    measurableSet_setOfPred.1 ((hσ z).measurableSet_le_natCast k)

/-- For a filtration with `𝒢 0 = ⊥`, such as `Filtration.piLT`, a stopping time `τ` of `𝒢` is `0`
everywhere or at least `1` everywhere: the event `{τ = 0}` is known at time `0`, so it is empty or
everything. -/
theorem IsStoppingTime.eq_zero_or_one_le {𝒢 : Filtration ℕ mΩ} (h₀ : 𝒢 0 = ⊥)
    (hτ : IsStoppingTime 𝒢 τ) : τ = 0 ∨ ∀ ω, 1 ≤ τ ω := by
  have h0 := hτ.measurableSet_le_natCast 0
  rw [h₀, MeasurableSpace.measurableSet_bot_iff] at h0
  rcases h0 with h0 | h0
  · refine .inr fun ω ↦ ?_
    have hω : ω ∉ {ω | τ ω ≤ (0 : ℕ)} := by rw [h0]; exact Set.notMem_empty ω
    simp only [Set.mem_ofPred_eq, Nat.cast_zero, nonpos_iff_eq_zero] at hω
    exact WithTop.one_le_iff_ne_zero.2 hω
  · refine .inl (funext fun ω ↦ ?_)
    have hω : ω ∈ {ω | τ ω ≤ (0 : ℕ)} := by rw [h0]; exact Set.mem_univ ω
    simpa using hω

/-- For a filtration with `𝒢 0 = ⊥`, such as `Filtration.piLT`, a stopping time `τ` of `𝒢` is at
least `1` everywhere if some measure gives the event `{τ ≤ 0}` less than its total mass. -/
theorem IsStoppingTime.one_le_of_measure_le_zero_lt {𝒢 : Filtration ℕ mΩ} (h₀ : 𝒢 0 = ⊥)
    (hτ : IsStoppingTime 𝒢 τ) {μ : Measure Ω} (hμ : μ {ω | τ ω ≤ (0 : ℕ)} < μ Set.univ) (ω : Ω) :
    1 ≤ τ ω :=
  (hτ.eq_zero_or_one_le h₀).resolve_left (fun h ↦ hμ.ne (by simp [h])) ω

/-- For a filtration with `𝒢 0 = ⊥`, such as `Filtration.piLT`, a stopping time `τ` of `𝒢` is at
least `1` everywhere if `c μ(τ ≤ n) ≤ 1` for a number `c > 1`, a natural number `n` and a
probability measure `μ`. -/
theorem IsStoppingTime.one_le_of_mul_measure_le_one {𝒢 : Filtration ℕ mΩ} (h₀ : 𝒢 0 = ⊥)
    (hτ : IsStoppingTime 𝒢 τ) {μ : Measure Ω} [IsProbabilityMeasure μ] {c : ℝ≥0∞} (hc : 1 < c)
    {n : ℕ} (h : c * μ {ω | τ ω ≤ n} ≤ 1) (ω : Ω) : 1 ≤ τ ω := by
  have h0 : {ω | τ ω ≤ (0 : ℕ)} ⊆ {ω | τ ω ≤ n} := fun ω hω ↦
    (Set.mem_ofPred_eq.mp hω).trans (Nat.cast_le.2 n.zero_le)
  refine hτ.one_le_of_measure_le_zero_lt h₀ (μ := μ) ?_ ω
  rw [measure_univ]
  refine (measure_mono h0).trans_lt (lt_of_not_ge fun h1 ↦ ?_)
  exact ((le_mul_of_one_le_right' h1).trans h).not_gt hc

/-- For filtrations with `𝒢 0 = ⊥` and `𝒢 (n + 1) = ℱ n`, such as `Filtration.piLT` and
`Filtration.piLE`, a stopping time `τ` of `𝒢` is `0` everywhere or the time `σ + 1` for a stopping
time `σ` of `ℱ`: the event `{τ = 0}` is known at time `0`, so it is empty or everything. -/
theorem IsStoppingTime.eq_zero_or_exists_eq_add_one {𝒢 : Filtration ℕ mΩ} (h₀ : 𝒢 0 = ⊥)
    (h : ∀ n, 𝒢 (n + 1) = ℱ n) (hτ : IsStoppingTime 𝒢 τ) :
    τ = 0 ∨ ∃ σ : Ω → WithTop ℕ, IsStoppingTime ℱ σ ∧ τ = fun ω ↦ σ ω + 1 := by
  refine (hτ.eq_zero_or_one_le h₀).imp_right fun h1 ↦ ?_
  exact ⟨fun ω ↦ τ ω - 1, hτ.sub_one h, funext fun ω ↦ (tsub_add_cancel_of_le (h1 ω)).symm⟩

/-- The shift `fun n ↦ M (n + 1)` of a process adapted to `𝒢` is adapted to any filtration `ℱ`
with `𝒢 (n + 1) = ℱ n`. -/
theorem Adapted.shift {β : Type*} [MeasurableSpace β] {𝒢 : Filtration ℕ mΩ} {M : ℕ → Ω → β}
    (hM : Adapted 𝒢 M) (h : ∀ n, 𝒢 (n + 1) = ℱ n) : Adapted ℱ fun n ↦ M (n + 1) :=
  fun n ↦ h n ▸ hM (n + 1)

/-- For filtrations with `𝒢 (n + 1) = ℱ n`, such as `Filtration.piLT` and `Filtration.piLE`, a
process `M` whose value `M 0` is `𝒢 0`-measurable is adapted to `𝒢` exactly when its shift
`fun n ↦ M (n + 1)` is adapted to `ℱ`. -/
theorem adapted_shift_iff {β : Type*} [MeasurableSpace β] {𝒢 : Filtration ℕ mΩ}
    {M : ℕ → Ω → β} (h : ∀ n, 𝒢 (n + 1) = ℱ n) (hM₀ : Measurable[𝒢 0] (M 0)) :
    Adapted ℱ (fun n ↦ M (n + 1)) ↔ Adapted 𝒢 M := by
  refine ⟨fun hM ↦ ?_, fun hM ↦ hM.shift h⟩
  rintro (_ | n)
  · exact hM₀
  · exact (h n).symm ▸ hM n

end Nat

/-! ### Countable infima of stopping times -/

section iInf

variable {ℱ : Filtration ℕ mΩ}

/-- The infimum of countably many stopping times of a filtration indexed by `ℕ` is a stopping time:
it is at most `n` exactly when one of them is. Mathlib's `IsStoppingTime.iInf` is the version for
right-continuous filtrations indexed by a densely ordered time. -/
theorem IsStoppingTime.iInf_nat {ι : Type*} [Countable ι] {τ : ι → Ω → WithTop ℕ}
    (hτ : ∀ i, IsStoppingTime ℱ (τ i)) : IsStoppingTime ℱ fun ω ↦ ⨅ i, τ i ω := by
  intro n
  -- the event `{⨅ i, τ i ≤ n}` is the union of the events `{τ i ≤ n}`
  convert MeasurableSet.iUnion fun i ↦ hτ i n using 1
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
  refine ⟨fun h ↦ ?_, fun ⟨i, hi⟩ ↦ (iInf_le _ i).trans hi⟩
  -- the infimum is below `n + 1`, hence so is one of the times, which is then at most `n`
  obtain ⟨i, hi⟩ := iInf_lt_iff.1 (h.trans_lt (WithTop.coe_lt_coe.2 (Nat.lt_succ_self n)))
  refine ⟨i, ?_⟩
  cases h : τ i ω with
  | top => simp [h] at hi
  | coe k => exact WithTop.coe_le_coe.2 (Nat.lt_succ_iff.1 (WithTop.coe_lt_coe.1 (h ▸ hi)))

end iInf

/-! ### Piecewise stopping times -/

section Piecewise

variable {ι : Type*} [Preorder ι] {𝒢 : Filtration ι mΩ} {τ η ρ : Ω → WithTop ι} {s : Set Ω}
  [DecidablePred (· ∈ s)]

/-- For stopping times `τ` and `η` that are at least a stopping time `ρ`, and a set `s` of the
σ-algebra at `ρ`, the time equal to `τ` on `s` and to `η` off `s` is a stopping time. Mathlib's
`IsStoppingTime.piecewise_of_le` is the case of a constant `ρ`. -/
theorem IsStoppingTime.piecewise_of_stoppingTime_le (hτ_st : IsStoppingTime 𝒢 τ)
    (hη_st : IsStoppingTime 𝒢 η) (hρ_st : IsStoppingTime 𝒢 ρ) (hτ : ∀ ω, ρ ω ≤ τ ω)
    (hη : ∀ ω, ρ ω ≤ η ω) (hs : MeasurableSet[hρ_st.measurableSpace] s) :
    IsStoppingTime 𝒢 (s.piecewise τ η) := by
  intro n
  have h_eq : {ω | s.piecewise τ η ω ≤ n} =
      (s ∩ {ω | ρ ω ≤ n}) ∩ {ω | τ ω ≤ n} ∪ (sᶜ ∩ {ω | ρ ω ≤ n}) ∩ {ω | η ω ≤ n} := by
    ext ω
    by_cases hω : ω ∈ s
    · simpa [hω] using fun h ↦ (hτ ω).trans h
    · simpa [hω] using fun h ↦ (hη ω).trans h
  rw [h_eq]
  exact ((hs.2 n).inter (hτ_st n)).union ((hs.compl.2 n).inter (hη_st n))

/-- **Selecting a stopping time after an observation.** Let `Z` be a variable known at time `k`,
with values in a space with measurable singletons, and let `τ y`, for `y` in a finite set `s`, be
stopping times with values in `[k, N]`, where `k ≤ N`. Then some stopping time with values in
`[k, N]` is equal to `τ (Z ω) ω` at every `ω` with `Z ω ∈ s`. -/
theorem exists_isStoppingTime_forall_mem_finset_eq {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {Z : Ω → α} {k N : ι} (hZ : Measurable[𝒢 k] Z) (hkN : k ≤ N)
    {s : Finset α} {τ : α → Ω → WithTop ι} (hτ : ∀ y ∈ s, IsStoppingTime 𝒢 (τ y))
    (hkτ : ∀ y ∈ s, ∀ ω, k ≤ τ y ω) (hτN : ∀ y ∈ s, ∀ ω, τ y ω ≤ N) :
    ∃ σ, IsStoppingTime 𝒢 σ ∧ (∀ ω, k ≤ σ ω) ∧ (∀ ω, σ ω ≤ N) ∧
      ∀ ω, Z ω ∈ s → σ ω = τ (Z ω) ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨_, isStoppingTime_const 𝒢 k, fun _ ↦ le_rfl, fun _ ↦ WithTop.coe_le_coe.2 hkN, by simp⟩
  | insert y s _ ih =>
    simp only [Finset.forall_mem_insert] at hτ hkτ hτN
    obtain ⟨σ, hσ, hkσ, hσN, h⟩ := ih hτ.2 hkτ.2 hτN.2
    refine ⟨(Z ⁻¹' {y}).piecewise (τ y) σ, hτ.1.piecewise_of_le hσ hkτ.1 hkσ
      (hZ (measurableSet_singleton y)), fun ω ↦ ?_, fun ω ↦ ?_, fun ω hω ↦ ?_⟩ <;>
    by_cases hy : Z ω = y <;> simp_all [Set.piecewise]

end Piecewise

/-- **Stopping at disjoint events.** For finitely many disjoint events `A k`, each known at the time
`t k` of a filtration indexed by a nonempty directed preorder, some bounded stopping time is equal
to `t k` on `A k` for every `k`. -/
theorem exists_isStoppingTime_forall_mem_eq {ι κ : Type*} [Preorder ι] [IsDirectedOrder ι]
    [Nonempty ι] [Finite κ] {𝒢 : Filtration ι mΩ} {t : κ → ι} {A : κ → Set Ω}
    (hA : ∀ k, MeasurableSet[𝒢 (t k)] (A k)) (hdisj : Pairwise (Function.onFun Disjoint A)) :
    ∃ (τ : Ω → WithTop ι) (N : ι), IsStoppingTime 𝒢 τ ∧ (∀ ω, τ ω ≤ N) ∧
      ∀ k, ∀ ω ∈ A k, τ ω = t k := by
  classical
  obtain ⟨N, hN⟩ := Finite.exists_le t
  -- the time `t k` on the event `A k`, and `N` where no event occurs
  set τ : Ω → WithTop ι := fun ω ↦ if h : ∃ k, ω ∈ A k then (t h.choose : WithTop ι) else N
  have hτA (k : κ) (ω : Ω) (hω : ω ∈ A k) : τ ω = t k := by
    have h : ∃ k, ω ∈ A k := ⟨k, hω⟩
    have hk : h.choose = k := hdisj.eq (Set.not_disjoint_iff.2 ⟨ω, h.choose_spec, hω⟩)
    simp only [τ, h, dite_true, hk]
  have hτ_none (ω : Ω) (hω : ¬ ∃ k, ω ∈ A k) : τ ω = N := by simp only [τ, hω, dite_false]
  have hτN (ω : Ω) : τ ω ≤ N := by
    by_cases h : ∃ k, ω ∈ A k
    · obtain ⟨k, hk⟩ := h
      exact (hτA k ω hk).trans_le (WithTop.coe_le_coe.2 (hN k))
    · exact (hτ_none ω h).le
  refine ⟨τ, N, fun n ↦ ?_, hτN, hτA⟩
  by_cases hn : N ≤ n
  · simp [(hτN _).trans (WithTop.coe_le_coe.2 hn)]
  · have : {ω | τ ω ≤ n} = ⋃ k, ⋃ (_ : t k ≤ n), A k := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
      refine ⟨fun h ↦ ?_, fun ⟨k, hk, hω⟩ ↦ (hτA k ω hω).trans_le (WithTop.coe_le_coe.2 hk)⟩
      by_cases hω : ∃ k, ω ∈ A k
      · obtain ⟨k, hk⟩ := hω
        exact ⟨k, WithTop.coe_le_coe.1 ((hτA k ω hk).symm.trans_le h), hk⟩
      · exact absurd (WithTop.coe_le_coe.1 ((hτ_none ω hω).symm.trans_le h)) hn
    rw [this]
    exact .iUnion fun k ↦ .iUnion fun hk ↦ 𝒢.mono hk _ (hA k)

/-! ### Lifting a process from the block ends -/

section Extend

variable {ℱ : Filtration ℕ mΩ} {t : ℕ → ℕ}

/-- **Lifting an adapted process from the block ends.** For a strictly increasing sequence `t` of
block ends and a process `E` adapted to the reduced filtration `ℱ.comp ht.monotone`, whose time `k`
is `ℱ (t k)`, the lifted process `Function.extend t E 0`, equal to `E k` at the time `t k` and to
`0` at every other time, is adapted to `ℱ`. -/
theorem Adapted.extend {β : Type*} [MeasurableSpace β] [Zero β] {E : ℕ → Ω → β}
    (ht : StrictMono t) (hE : Adapted (ℱ.comp ht.monotone) E) :
    Adapted ℱ (Function.extend t E 0) := fun j ↦ by
  by_cases hj : ∃ k, t k = j
  · obtain ⟨k, rfl⟩ := hj
    rw [ht.injective.extend_apply]
    exact (Filtration.measurable_comp_iff ℱ ht.monotone k).1 (hE k)
  · rw [Function.extend_apply' _ _ _ hj]
    exact measurable_const

/-- **The first block end after a stopping time.** For a strictly increasing sequence `t` of block
ends and a stopping time `τ` of `ℱ` that is finite everywhere, there is a stopping time
`κ ≤ τ - t 0` of the reduced filtration `ℱ.comp ht.monotone`, whose time `k` is `ℱ (t k)`, such that
every process `E` with values in `ℝ≥0∞` is at `κ` at least its lift `Function.extend t E 0` at `τ`.
The subtraction is truncated: `κ = 0` where `τ ≤ t 0`. -/
theorem IsStoppingTime.exists_isStoppingTime_comp_stoppedValue_extend_le (ht : StrictMono t)
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) (hτ_top : ∀ ω, τ ω ≠ ⊤) :
    ∃ κ : Ω → WithTop ℕ, IsStoppingTime (ℱ.comp ht.monotone) κ ∧ (∀ ω, κ ω ≤ τ ω - t 0) ∧
      ∀ (E : ℕ → Ω → ℝ≥0∞) (ω : Ω),
        stoppedValue (Function.extend t E 0) τ ω ≤ stoppedValue E κ ω := by
  -- `κ ω` is the index of the first block end at or after `τ ω`
  have hτ_le (ω : Ω) : τ ω ≤ t (τ ω).untopA :=
    (WithTop.natCast_untopA (hτ_top ω)).symm.trans_le (by exact_mod_cast ht.id_le _)
  have hex (ω : Ω) : ∃ k, τ ω ≤ t k := ⟨_, hτ_le ω⟩
  classical
  set κ : Ω → WithTop ℕ := fun ω ↦ Nat.find (hex ω) with hκ_def
  have hκ_le (ω : Ω) (k : ℕ) : κ ω ≤ k ↔ τ ω ≤ t k := by
    rw [hκ_def, Nat.cast_le, Nat.find_le_iff]
    exact ⟨fun ⟨m, hmk, hm⟩ ↦ hm.trans (Nat.cast_le.2 (ht.monotone hmk)), fun h ↦ ⟨k, le_rfl, h⟩⟩
  refine ⟨κ, fun k ↦ ?_, fun ω ↦ ?_, fun E ω ↦ ?_⟩
  · -- `{κ ≤ k}` is `{τ ≤ t k}`, an event of `ℱ (t k)`
    have h_eq : {ω | κ ω ≤ WithTop.some k} = {ω | τ ω ≤ t k} := by
      ext ω
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← Nat.cast_withTop]
      exact hκ_le ω k
    rw [h_eq]
    exact (Filtration.measurableSet_comp_iff ℱ ht.monotone k).2
      (hτ.measurableSet_le_natCast (t k))
  · -- `τ ω = n` is at most the block end `t (n - t 0)`
    obtain ⟨n, hn⟩ := WithTop.exists_eq_natCast_of_ne_top (hτ_top ω)
    have hsub : ((n - t 0 : ℕ) : WithTop ℕ) = n - t 0 := by
      simp only [Nat.cast_withTop, WithTop.coe_sub]
    rw [hn, ← hsub, hκ_le, hn]
    exact Nat.cast_le.2 (le_tsub_add.trans (ht.add_le_nat (n - t 0) 0))
  · simp only [stoppedValue]
    by_cases hj : ∃ k, t k = (τ ω).untopA
    · obtain ⟨k, hk⟩ := hj
      have hτk : τ ω = t k := by rw [hk, WithTop.natCast_untopA (hτ_top ω)]
      have hκk : Nat.find (hex ω) = k := by
        have h := hτk.symm.trans_le (Nat.find_spec (hex ω))
        rw [Nat.cast_le, ht.le_iff_le] at h
        exact le_antisymm (Nat.find_min' _ hτk.le) h
      rw [← hk, ht.injective.extend_apply, hκ_def]
      simp [hκk]
    · rw [Function.extend_apply' _ _ _ hj]
      exact zero_le

end Extend

end MeasureTheory
