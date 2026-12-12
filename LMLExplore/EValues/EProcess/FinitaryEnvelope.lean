/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.EProcess.Basic
public import LMLExplore.EValues.TestSupermartingale.TreeLaw
import LMLExplore.Basic.ENNReal.BigOperators
import LMLExplore.Logic.Function.DependsOn

/-!
# The finitary envelope of a process, and sequential complete classes from one-step ones

Observe a sequence `ω : ℕ → 𝓧` with the filtration `Filtration.piLT` of the strict past, against a
one-step null `H` of laws on `𝓧`. Let a one-step complete class for `H` be given: a family `h θ` of
finite functions on `𝓧` such that every function whose mean is at most `1` under the finitely
supported members of `H` is below some `h θ`. This file shows that every e-process `E` for the
sequential null of `H` is then dominated, at every time `n` and on every path `ω`, by a product
`∏ k < n, h (θ k ω) (ω k)` whose parameters `θ k ω` depend only on the observations before `k`
(`ProbabilityTheory.IsEProcess.exists_le_prod_of_finitary`). Betting with the one-step class, at
parameters chosen from the past, thus loses nothing.

The envelope below is defined, with its recursion and its universal property, on any measurable
space `𝓧`. Its bound by the means under the tree laws, and the two domination theorems, assume that
the singletons of `𝓧` are measurable (`[MeasurableSingletonClass 𝓧]`).

The proof goes through the *finitary envelope* `ProbabilityTheory.finitaryEnvelope H E n ω` of `E`
after the first `n` terms of `ω`, the finitary version of the envelope of [Cle26b, §4]: the largest
mean that a gambler can reach by stopping at a bounded time, when every further observation is drawn
from a finitely supported law of `H` of the gambler's choice. It satisfies the recursion
`finitaryEnvelope H E n ω = max (E n ω) (sup ∑ y ∈ s, p y * finitaryEnvelope H E (n + 1) (ω, y))`,
over the laws `∑ y ∈ s, p y • δ y` of `H` (`ProbabilityTheory.finitaryEnvelope_eq_sup`), where
`(ω, y)` is `ω` with its term of index `n` replaced by `y`. So the ratio of two consecutive
envelopes has mean at most `1` under the finitely supported laws of `H`, and is below some `h θ`.
At the root, the envelope is at most `1`, since it is at most the largest mean of `E` at a bounded
stopping time under the laws of the finite trees of `H` (`ProbabilityTheory.IsTreeLaw`).

## Main definitions

* `ProbabilityTheory.finitaryEnvelopeWithin H E m n ω`: the envelope over at most `m` more rounds,
  by recursion on `m`.
* `ProbabilityTheory.finitaryEnvelope H E n ω`: the envelope, the supremum over `m`.

## Main statements

* `ProbabilityTheory.finitaryEnvelope_eq_sup`: the recursion of the envelope;
  `ProbabilityTheory.le_finitaryEnvelope` and `ProbabilityTheory.sum_mul_finitaryEnvelope_update_le`
  are its two inequalities.
* `ProbabilityTheory.finitaryEnvelope_le_of_forall_sum_mul_le`: the envelope is the least process
  that satisfies these two inequalities.
* `ProbabilityTheory.dependsOn_finitaryEnvelope`: for a process `E` that only depends at time `n` on
  the observations before `n`, so does the envelope.
* `ProbabilityTheory.finitaryEnvelope_le_of_forall_lintegral_le`: the envelope is at most every
  bound on the means of such a process under the tree laws, at bounded stopping times.
* `ProbabilityTheory.exists_le_prod_of_forall_lintegral_le_one`: the domination of every process
  that is valid at bounded stopping times under the tree laws.
* `ProbabilityTheory.IsEProcess.exists_le_prod_of_finitary`: the domination of every e-process for
  the sequential null.

## Implementation notes

The envelope is taken over finitely supported laws only, as in [EVR26, Note 12], and not over all
the laws of `H` as in [Cle26b, §4]. This is all that the domination uses, and no measurability
question arises: the envelope is defined with finite sums, for any function `E`. It is defined by
recursion on the number of remaining rounds, so that its recursion needs no law on sequences; such
laws only appear in the bound at the root.

The parameters `θ k ω` are chosen by the axiom of choice, as a function of the ratio of two
consecutive envelopes; no measurability in the past observations is asserted.

This file is adapted from `Clerico2025Optimality/ForLMLExplore/EValues/EProcess/Envelope.lean` in
`RemyDegenne/Clerico2025Optimality` at commit `f7d0286826ba7fa71e003c4fc23028230e5e2140`, where the
envelope is a supremum over strategies instead of a recursion.

## References

* [Cle26b] E. Clerico, *Sequential testing of conditionally constrained hypotheses*,
  arXiv:2606.06769v2.
* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 34 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

variable {𝓧 : Type*} [MeasurableSpace 𝓧] {H : Set (Measure 𝓧)} {E : ℕ → (ℕ → 𝓧) → ℝ≥0∞}
  {m n : ℕ} {ω : ℕ → 𝓧} {s : Finset 𝓧} {p : 𝓧 → ℝ≥0∞}

/-! ### The envelope -/

/-- The finitary envelope of a process `E` for a set `H` of measures on `𝓧`, after the first `n`
terms of `ω`, over at most `m` more rounds: `E n ω` for `m = 0`, and for `m + 1` the larger of
`E n ω` and of the largest mean, under a finitely supported law `∑ y ∈ s, p y • δ y` of `H`, of the
envelope over at most `m` more rounds after the observation `y`. -/
noncomputable def finitaryEnvelopeWithin (H : Set (Measure 𝓧)) (E : ℕ → (ℕ → 𝓧) → ℝ≥0∞) :
    ℕ → ℕ → (ℕ → 𝓧) → ℝ≥0∞
  | 0, n, ω => E n ω
  | m + 1, n, ω => E n ω ⊔ ⨆ (s : Finset 𝓧) (p : 𝓧 → ℝ≥0∞)
      (_ : ∑ y ∈ s, p y • Measure.dirac y ∈ H),
      ∑ y ∈ s, p y * finitaryEnvelopeWithin H E m (n + 1) (Function.update ω n y)

@[simp]
lemma finitaryEnvelopeWithin_zero (H : Set (Measure 𝓧)) (E : ℕ → (ℕ → 𝓧) → ℝ≥0∞) :
    finitaryEnvelopeWithin H E 0 = E := by
  ext n ω
  simp [finitaryEnvelopeWithin]

/-- The recursion that defines the envelope over at most `m + 1` more rounds. -/
@[simp]
lemma finitaryEnvelopeWithin_succ (H : Set (Measure 𝓧)) (E : ℕ → (ℕ → 𝓧) → ℝ≥0∞) (m n : ℕ)
    (ω : ℕ → 𝓧) :
    finitaryEnvelopeWithin H E (m + 1) n ω = E n ω ⊔ ⨆ (s : Finset 𝓧) (p : 𝓧 → ℝ≥0∞)
      (_ : ∑ y ∈ s, p y • Measure.dirac y ∈ H),
      ∑ y ∈ s, p y * finitaryEnvelopeWithin H E m (n + 1) (Function.update ω n y) :=
  (rfl)

/-- The envelope over at most `m` more rounds grows with `m`. -/
lemma monotone_finitaryEnvelopeWithin : Monotone (finitaryEnvelopeWithin H E) := by
  refine monotone_nat_of_le_succ fun m ↦ ?_
  induction m with
  | zero => exact fun n ω ↦ by simp [finitaryEnvelopeWithin_succ]
  | succ m ih =>
    intro n ω
    rw [finitaryEnvelopeWithin_succ, finitaryEnvelopeWithin_succ H E (m + 1)]
    gcongr
    exact ih _ _

/-- The envelope over at most `m` more rounds grows with the set of measures and the process. -/
@[gcongr]
lemma finitaryEnvelopeWithin_mono {H' : Set (Measure 𝓧)} {E' : ℕ → (ℕ → 𝓧) → ℝ≥0∞} (hH : H ⊆ H')
    (hE : E ≤ E') (m : ℕ) : finitaryEnvelopeWithin H E m ≤ finitaryEnvelopeWithin H' E' m := by
  induction m with
  | zero => simpa using hE
  | succ m ih =>
    intro n ω
    simp only [finitaryEnvelopeWithin_succ]
    refine sup_le_sup (hE n ω) (iSup₂_mono fun s p ↦ iSup_mono' fun hp ↦ ⟨hH hp, ?_⟩)
    gcongr
    exact ih _ _

/-- For a process that only depends at time `n` on the observations before `n`, so does the envelope
over at most `m` more rounds. -/
lemma dependsOn_finitaryEnvelopeWithin (hE : ∀ n, DependsOn (E n) (Iio n)) (m n : ℕ) :
    DependsOn (finitaryEnvelopeWithin H E m n) (Iio n) := by
  induction m generalizing n with
  | zero => simpa using hE n
  | succ m ih =>
    intro ω ω' h
    simp only [finitaryEnvelopeWithin_succ, hE n h]
    simp only [fun y ↦ (ih (n + 1)).apply_update_eq (i := n) (x := ω) (y := ω') (by grind) y]

/-- The **finitary envelope** of a process `E` for a set `H` of measures on `𝓧`, after the first `n`
terms of `ω`: the supremum over `m` of the envelopes over at most `m` more rounds, that is, the
largest mean of `E` at a bounded time when every further observation is drawn from a finitely
supported law of `H` chosen from the past. It is the finitary version of the envelope of
[Cle26b, §4], which is a supremum over all the laws of the null. -/
noncomputable def finitaryEnvelope (H : Set (Measure 𝓧)) (E : ℕ → (ℕ → 𝓧) → ℝ≥0∞) (n : ℕ)
    (ω : ℕ → 𝓧) : ℝ≥0∞ :=
  ⨆ m, finitaryEnvelopeWithin H E m n ω

/-- The envelope is the supremum of the envelopes over at most `m` more rounds. -/
lemma finitaryEnvelope_def (H : Set (Measure 𝓧)) (E : ℕ → (ℕ → 𝓧) → ℝ≥0∞) (n : ℕ)
    (ω : ℕ → 𝓧) : finitaryEnvelope H E n ω = ⨆ m, finitaryEnvelopeWithin H E m n ω :=
  (rfl)

/-- The envelope grows with the set of measures and the process. -/
@[gcongr]
lemma finitaryEnvelope_mono {H' : Set (Measure 𝓧)} {E' : ℕ → (ℕ → 𝓧) → ℝ≥0∞} (hH : H ⊆ H')
    (hE : E ≤ E') : finitaryEnvelope H E ≤ finitaryEnvelope H' E' := fun n ω ↦ by
  simp only [finitaryEnvelope_def]
  exact iSup_mono fun m ↦ finitaryEnvelopeWithin_mono hH hE m n ω

/-- For a process that only depends at time `n` on the observations before `n`, so does its
envelope. -/
lemma dependsOn_finitaryEnvelope (hE : ∀ n, DependsOn (E n) (Iio n)) (n : ℕ) :
    DependsOn (finitaryEnvelope H E n) (Iio n) := fun _ _ h ↦ by
  simp only [finitaryEnvelope_def, dependsOn_finitaryEnvelopeWithin hE _ n h]

/-- **The recursion of the envelope**: the envelope is the larger of the current value of the
process and of the largest mean of the next envelope under a finitely supported law of `H`. -/
lemma finitaryEnvelope_eq_sup (H : Set (Measure 𝓧)) (E : ℕ → (ℕ → 𝓧) → ℝ≥0∞) (n : ℕ)
    (ω : ℕ → 𝓧) :
    finitaryEnvelope H E n ω = E n ω ⊔ ⨆ (s : Finset 𝓧) (p : 𝓧 → ℝ≥0∞)
      (_ : ∑ y ∈ s, p y • Measure.dirac y ∈ H),
      ∑ y ∈ s, p y * finitaryEnvelope H E (n + 1) (Function.update ω n y) := by
  have hsum (s : Finset 𝓧) (p : 𝓧 → ℝ≥0∞) :
      ∑ y ∈ s, p y * finitaryEnvelope H E (n + 1) (Function.update ω n y) =
        ⨆ m, ∑ y ∈ s, p y * finitaryEnvelopeWithin H E m (n + 1) (Function.update ω n y) := by
    simp_rw [finitaryEnvelope_def, ENNReal.mul_iSup]
    exact ENNReal.finsetSum_iSup_of_monotone fun y _ _ h ↦ by
      gcongr
      exact monotone_finitaryEnvelopeWithin h _ _
  simp_rw [hsum]
  rw [finitaryEnvelope_def, ← sup_iSup_nat_succ, finitaryEnvelopeWithin_zero]
  simp_rw [finitaryEnvelopeWithin_succ, ← sup_iSup, ← sup_assoc, sup_idem]
  congr 1
  rw [iSup_comm]
  refine iSup_congr fun s ↦ ?_
  rw [iSup_comm]
  exact iSup_congr fun p ↦ iSup_comm

/-- The envelope dominates the process. -/
lemma le_finitaryEnvelope (H : Set (Measure 𝓧)) (E : ℕ → (ℕ → 𝓧) → ℝ≥0∞) :
    E ≤ finitaryEnvelope H E := fun n ω ↦ by
  rw [finitaryEnvelope_eq_sup]
  exact le_sup_left

/-- The mean of the envelope after one more observation, under a finitely supported law
`∑ y ∈ s, p y • δ y` of `H`, is at most the current envelope. -/
lemma sum_mul_finitaryEnvelope_update_le (hp : ∑ y ∈ s, p y • Measure.dirac y ∈ H) (n : ℕ)
    (ω : ℕ → 𝓧) :
    ∑ y ∈ s, p y * finitaryEnvelope H E (n + 1) (Function.update ω n y) ≤
      finitaryEnvelope H E n ω := by
  rw [finitaryEnvelope_eq_sup H E n]
  exact le_sup_of_le_right (le_iSup₂_of_le s p (le_iSup_of_le hp le_rfl))

/-- **The universal property of the envelope.** If a process `W` dominates `E` and its mean after
one more observation, under every finitely supported law `∑ y ∈ s, p y • δ y` of `H`, is at most its
current value, then `W` dominates the envelope of `E`. The envelope has these two properties itself
(`le_finitaryEnvelope`, `sum_mul_finitaryEnvelope_update_le`), so it is the least such process. -/
lemma finitaryEnvelope_le_of_forall_sum_mul_le {W : ℕ → (ℕ → 𝓧) → ℝ≥0∞} (hEW : E ≤ W)
    (hW : ∀ n ω (s : Finset 𝓧) (p : 𝓧 → ℝ≥0∞), ∑ y ∈ s, p y • Measure.dirac y ∈ H →
      ∑ y ∈ s, p y * W (n + 1) (Function.update ω n y) ≤ W n ω) :
    finitaryEnvelope H E ≤ W := by
  have hle (m : ℕ) : finitaryEnvelopeWithin H E m ≤ W := by
    induction m with
    | zero => simpa using hEW
    | succ m ih =>
      intro n ω
      rw [finitaryEnvelopeWithin_succ]
      refine sup_le (hEW n ω) (iSup₂_le fun s p ↦ iSup_le fun hp ↦ le_trans ?_ (hW n ω s p hp))
      gcongr
      exact ih _ _
  intro n ω
  rw [finitaryEnvelope_def]
  exact iSup_le fun m ↦ hle m n ω

/-! ### The envelope and the tree laws -/

/-- A tree law after the history `ω` of length `n`, with a stopping time that stops between the
times `n` and `n + m`. -/
private structure IsStoppedTreeLaw (H : Set (Measure 𝓧)) (ν : Measure 𝓧) (m n : ℕ) (ω : ℕ → 𝓧)
    (q : Measure (ℕ → 𝓧) × ((ℕ → 𝓧) → WithTop ℕ)) : Prop where
  /-- The law is a tree law after `ω`. -/
  isTreeLaw : IsTreeLaw H ν n ω q.1
  /-- The time is a stopping time of the strict past. -/
  isStoppingTime : IsStoppingTime Filtration.piLT q.2
  /-- The time does not stop before `n`. -/
  le_time : ∀ ω', n ≤ q.2 ω'
  /-- The time stops at the latest at `n + m`. -/
  time_le : ∀ ω', q.2 ω' ≤ (n + m : ℕ)

/-- Stopping at once under a tree law. -/
private lemma isStoppedTreeLaw_natCast (H : Set (Measure 𝓧)) (ν : Measure 𝓧) (m n : ℕ)
    (ω : ℕ → 𝓧) :
    IsStoppedTreeLaw H ν m n ω
      (Measure.infinitePi fun i ↦ if i < n then Measure.dirac (ω i) else ν, fun _ ↦ n) where
  isTreeLaw := .infinitePi n ω
  isStoppingTime := isStoppingTime_natCast n
  le_time _ := le_rfl
  time_le _ := Nat.cast_le.2 (n.le_add_right m)

variable [MeasurableSingletonClass 𝓧] {ν : Measure 𝓧} [IsProbabilityMeasure ν]

/-- The envelope over at most `m` more rounds is at most the largest mean of the process under a
tree law, at a stopping time between `n` and `n + m`. -/
private lemma finitaryEnvelopeWithin_le_iSup_lintegral (hE : ∀ n, DependsOn (E n) (Iio n))
    (m n : ℕ) (ω : ℕ → 𝓧) :
    finitaryEnvelopeWithin H E m n ω ≤ ⨆ q : {q // IsStoppedTreeLaw H ν m n ω q},
      ∫⁻ ω', stoppedValue E q.val.2 ω' ∂q.val.1 := by
  have hstop (m n : ℕ) (ω : ℕ → 𝓧) : E n ω ≤ ⨆ q : {q // IsStoppedTreeLaw H ν m n ω q},
      ∫⁻ ω', stoppedValue E q.val.2 ω' ∂q.val.1 := by
    have hq := isStoppedTreeLaw_natCast H ν m n ω
    refine le_iSup_of_le ⟨_, hq⟩ (le_of_eq ?_)
    rw [lintegral_congr_ae (g := fun _ ↦ E n ω), lintegral_const, measure_univ, mul_one]
    filter_upwards [hq.isTreeLaw.ae_forall_lt_eq] with ω' h
    exact (stoppedValue_of_eq_natCast (τ := fun _ ↦ (n : WithTop ℕ)) rfl).trans (hE n h)
  induction m generalizing n ω with
  | zero => simpa using hstop 0 n ω
  | succ m ih =>
    rw [finitaryEnvelopeWithin_succ]
    refine sup_le (hstop _ _ _) (iSup₂_le fun s p ↦ iSup_le fun hp ↦ ?_)
    have hne (y : 𝓧) :
        Nonempty {q // IsStoppedTreeLaw H ν m (n + 1) (Function.update ω n y) q} :=
      ⟨_, isStoppedTreeLaw_natCast H ν m (n + 1) _⟩
    -- choose one tree law and one stopping time `g y` after each observation `y ∈ s`
    refine (Finset.sum_le_sum fun y _ ↦ mul_le_mul_right (ih (n + 1) _) _).trans ?_
    simp_rw [ENNReal.mul_iSup]
    rw [ENNReal.finsetSum_iSup_eq_iSup_pi]
    refine iSup_le fun g ↦ ?_
    have hg (y : 𝓧) := (g y).property
    -- graft them: mix the laws, and follow the stopping time of the observation of round `n`
    obtain ⟨σ, hσ, hnσ, hσN, hσg⟩ := exists_isStoppingTime_forall_mem_finset_eq (s := s)
      (Filtration.measurable_piLT_apply (X := fun _ ↦ 𝓧) n.lt_succ_self)
      (Nat.le_add_right _ m) (fun y _ ↦ (hg y).isStoppingTime) (fun y _ ↦ (hg y).le_time)
      fun y _ ↦ (hg y).time_le
    simp only [← Nat.cast_withTop] at hnσ hσN
    refine le_iSup_of_le ⟨(∑ y ∈ s, p y • (g y).val.1, σ),
      .finsetSum_smul hp fun y _ ↦ (hg y).isTreeLaw, hσ,
      fun ω' ↦ (Nat.cast_le.2 n.le_succ).trans (hnσ ω'),
      fun ω' ↦ (hσN ω').trans (Nat.cast_le.2 (by omega))⟩ ?_
    simp only [lintegral_finsetSum_measure, lintegral_smul_measure, smul_eq_mul]
    refine Finset.sum_le_sum fun y hy ↦ mul_le_mul_right (le_of_eq (lintegral_congr_ae ?_)) _
    filter_upwards [(hg y).isTreeLaw.ae_forall_lt_eq] with ω' h
    have hy' : ω' n = y := by rw [h n n.lt_succ_self, Function.update_self]
    simp only [stoppedValue, hσg ω' (hy'.symm ▸ hy)]
    rw [hy']

/-- **Bounding the envelope by means.** Let `𝓧` have measurable singletons, let `ν` be a probability
measure on `𝓧` and let `E` only depend at time `n` on the observations before `n`. If the mean of
`E` under every tree law of `H` after the first `n` terms of `ω`, continued by `ν`, at every bounded
stopping time that is at least `n`, is at most `C`, then so is the envelope. -/
lemma finitaryEnvelope_le_of_forall_lintegral_le {C : ℝ≥0∞} (hE : ∀ n, DependsOn (E n) (Iio n))
    (h : ∀ Q, IsTreeLaw H ν n ω Q → ∀ τ : (ℕ → 𝓧) → WithTop ℕ,
      IsStoppingTime Filtration.piLT τ → (∀ ω', n ≤ τ ω') → ∀ N : ℕ, (∀ ω', τ ω' ≤ N) →
        ∫⁻ ω', stoppedValue E τ ω' ∂Q ≤ C) :
    finitaryEnvelope H E n ω ≤ C := by
  rw [finitaryEnvelope_def]
  exact iSup_le fun m ↦ (finitaryEnvelopeWithin_le_iSup_lintegral (ν := ν) hE m n ω).trans
    (iSup_le fun ⟨q, hq⟩ ↦
      h q.1 hq.isTreeLaw q.2 hq.isStoppingTime hq.le_time _ hq.time_le)

/-! ### Domination by predictable products -/

/-- **Domination by predictable products under the tree laws.** Let `h θ` be finite functions on a
space `𝓧` with measurable singletons, such that every function with mean at most `1` under the
finitely supported members of a set `H` of measures is below some `h θ`. Let `E` be a process on
`ℕ → 𝓧` that only depends at time `n` on the `n` observations before `n`, with no measurability, and
whose mean at every bounded stopping time of `Filtration.piLT` is at most `1` under every tree law
of `H` continued by some probability measure `ν`. Then `E` is dominated, at every time `n` and on
every path `ω`, by a product `∏ k < n, h (θ k ω) (ω k)` whose parameters `θ k ω` depend only on the
observations before `k`.

For a set `H` of probability measures that contains `ν`, the tree laws are members of the sequential
null of `H` (`IsTreeLaw.mem_sequentialNull`). -/
theorem exists_le_prod_of_forall_lintegral_le_one {Θ : Type*} {h : Θ → 𝓧 → ℝ≥0∞}
    (hfin : ∀ θ x, h θ x ≠ ∞)
    (hF : ∀ f : 𝓧 → ℝ≥0∞, (∀ (s : Finset 𝓧) (p : 𝓧 → ℝ≥0∞),
      ∑ y ∈ s, p y • Measure.dirac y ∈ H → ∑ y ∈ s, p y * f y ≤ 1) → ∃ θ, f ≤ h θ)
    (hE : ∀ n, DependsOn (E n) (Iio n))
    (hvalid : ∀ ω Q, IsTreeLaw H ν 0 ω Q → ∀ τ : (ℕ → 𝓧) → WithTop ℕ,
      IsStoppingTime Filtration.piLT τ → ∀ N : ℕ, (∀ ω', τ ω' ≤ N) →
        ∫⁻ ω', stoppedValue E τ ω' ∂Q ≤ 1) :
    ∃ θ : ℕ → (ℕ → 𝓧) → Θ, (∀ k, DependsOn (θ k) (Iio k)) ∧
      ∀ n ω, E n ω ≤ ∏ k ∈ Finset.range n, h (θ k ω) (ω k) := by
  set W := finitaryEnvelope H E with hW
  have hWdep := dependsOn_finitaryEnvelope (H := H) hE
  have : Nonempty Θ := (hF 0 (by simp)).nonempty
  choose! c hc using hF
  -- the ratio of the envelope after one more observation to the current one
  let f (k : ℕ) (ω : ℕ → 𝓧) (y : 𝓧) : ℝ≥0∞ := W (k + 1) (Function.update ω k y) / W k ω
  have hf (k : ℕ) (ω : ℕ → 𝓧) : f k ω ≤ h (c (f k ω)) := hc _ fun s p hp ↦ by
    simp_rw [f, div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]
    exact (mul_le_mul_left (sum_mul_finitaryEnvelope_update_le hp k ω) _).trans
      (ENNReal.mul_inv_le_one _)
  refine ⟨fun k ω ↦ c (f k ω), fun k ω ω' hω ↦ ?_, fun n ω ↦
    (le_finitaryEnvelope H E n ω).trans ?_⟩
  · refine congrArg c (funext fun y ↦ ?_)
    simp only [f]
    congr 1
    · exact (hWdep (k + 1)).apply_update_eq (by grind) y
    · exact hWdep k hω
  · induction n with
    | zero =>
      simpa using finitaryEnvelope_le_of_forall_lintegral_le hE fun Q hQ τ hτ _ ↦
        hvalid ω Q hQ τ hτ
    | succ n ih =>
      have htop : W n ω ≠ ∞ := ne_top_of_le_ne_top (ENNReal.prod_ne_top fun k _ ↦ hfin _ _) ih
      have hn := hf n ω (ω n)
      simp only [f, Function.update_eq_self] at hn
      rw [ENNReal.div_le_iff_le_mul (.inr (hfin _ _)) (.inl htop), mul_comm] at hn
      rw [Finset.prod_range_succ]
      exact hn.trans (mul_le_mul_left ih _)

/-- **From one-step to sequential complete classes.** Let `H` be a one-step null of probability
measures on a space `𝓧` with measurable singletons, and let `h θ` be finite functions on `𝓧` such
that every function with mean at most `1` under the finitely supported members of `H` is below some
`h θ`. Then every e-process for the sequential null of `H` and the filtration `Filtration.piLT` of
the strict past is dominated, at every time `n` and on every path `ω`, by a product
`∏ k < n, h (θ k ω) (ω k)` whose parameters `θ k ω` depend only on the observations before `k`. No
measurability of `θ k` in these observations is asserted.

This is the domination of [EVR26, Note 12, Theorem 1], with no topology on the parameters and no
measurability of `h θ`. -/
theorem IsEProcess.exists_le_prod_of_finitary {Θ : Type*} (hH : ∀ μ ∈ H, IsProbabilityMeasure μ)
    {h : Θ → 𝓧 → ℝ≥0∞} (hfin : ∀ θ x, h θ x ≠ ∞)
    (hF : ∀ f : 𝓧 → ℝ≥0∞, (∀ (s : Finset 𝓧) (p : 𝓧 → ℝ≥0∞),
      ∑ y ∈ s, p y • Measure.dirac y ∈ H → ∑ y ∈ s, p y * f y ≤ 1) → ∃ θ, f ≤ h θ)
    (hE : IsEProcess E Filtration.piLT
      (sequentialNull (fun _ _ ↦ H) (fun k ω ↦ ω k) Filtration.piLT)) :
    ∃ θ : ℕ → (ℕ → 𝓧) → Θ, (∀ k, DependsOn (θ k) (Iio k)) ∧
      ∀ n ω, E n ω ≤ ∏ k ∈ Finset.range n, h (θ k ω) (ω k) := by
  rcases isEmpty_or_nonempty 𝓧 with h𝓧 | ⟨⟨x⟩⟩
  · obtain ⟨θ, -⟩ := hF 0 (by simp)
    exact ⟨fun _ _ ↦ θ, fun _ _ _ _ ↦ rfl, fun _ ω ↦ isEmptyElim (ω 0)⟩
  -- otherwise `∞` would be below a finite function
  obtain ⟨s, p, hp⟩ : ∃ (s : Finset 𝓧) (p : 𝓧 → ℝ≥0∞), ∑ y ∈ s, p y • Measure.dirac y ∈ H := by
    by_contra! hne
    obtain ⟨θ, hθ⟩ := hF ⊤ fun s p hp ↦ absurd hp (hne s p)
    exact hfin θ x (top_le_iff.1 (hθ x))
  have := hH _ hp
  refine exists_le_prod_of_forall_lintegral_le_one (ν := ∑ y ∈ s, p y • Measure.dirac y) hfin hF
    (fun n ↦ (hE.adapted n).dependsOn_of_piLT) fun ω Q hQ τ hτ N hN ↦
      (hE.isEVar_stoppedValue_of_le hτ hN).lintegral_le_one ?_
  simpa using hQ.mem_sequentialNull hH hp

end ProbabilityTheory
