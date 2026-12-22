/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.MultipleTesting.ClosedTesting
public import LMLExplore.EValues.MultipleTesting.DynamicEClosure
public import LMLExplore.Probability.Martingale.TestSupermartingale
import LMLExplore.Probability.Martingale.ExactVille

/-!
# SeqE-Guard: online true-discovery bounds from sequential e-values

Hypotheses `0, 1, 2, …` arrive one at a time, with nulls `H : ℕ → Set (Measure Ω)`, and the
hypothesis `t` comes with an e-value `E t` that is `ℱ (t + 1)`-measurable and a conditional
e-variable given `ℱ t` for `H t` (*sequential* e-values). After seeing `E t`, the statistician
decides whether to query the hypothesis `t`. **SeqE-Guard** [FR25, Algorithm 1] outputs at each
time `t` a lower bound on the number of false nulls among the queried hypotheses `i < t`, and with
probability at least `1 - α` all these bounds hold, at all times and for all ways of querying.

The procedure keeps a set of *active* queried hypotheses, `ProbabilityTheory.seqEGuardActive`. A
new queried hypothesis becomes active. If the product of the e-values of the active hypotheses and
of the unqueried hypotheses with an e-value below `1` then reaches `α⁻¹`, the bound
`ProbabilityTheory.seqEGuard` grows by one and an active hypothesis with the largest e-value stops
being active.

SeqE-Guard computes a closed testing procedure. A finite set `S` of hypotheses is rejected when
one of the products of the e-values of the `i ∈ S`, `i ≤ t`, with `t ∈ S`, reaches `α⁻¹`, that is,
when the largest of these products, `ProbabilityTheory.maxPrefixProd E S`, does. The closed
procedure claims more than `j` true discoveries in `R` when every `S` that leaves at most `j`
members of `R` outside it is rejected, that is, when the discovery e-value
`ProbabilityTheory.discoveryEValue (maxPrefixProd E) R j` reaches `α⁻¹`. For `α ≤ 1`, the bound of
SeqE-Guard at the queried set `R` is exactly the number of these `j`
(`ProbabilityTheory.lt_seqEGuard_iff`). The statistic `maxPrefixProd E S` is not an e-variable:
the level comes from Ville's inequality for the products of the e-values of the true nulls.

## Main definitions

* `ProbabilityTheory.maxPrefixProd E S`: the largest product of the e-values of the `i ∈ S`,
  `i ≤ t`, over `t ∈ S`.
* `ProbabilityTheory.seqEGuardProd e Q t A`: the product of the e-values of `A` and of the unqueried
  hypotheses `i < t` with an e-value below `1`, for the set `Q` of the queried hypotheses.
* `ProbabilityTheory.seqEGuardRemoved e A`: the hypothesis of `A` with the largest e-value.
* `ProbabilityTheory.seqEGuardActive e α Q t`, `ProbabilityTheory.seqEGuard e α Q t`: the active set
  and the true-discovery bound of SeqE-Guard at time `t`.

## Main statements

* `ProbabilityTheory.seqEGuard_le_card_sdiff`: the bound of SeqE-Guard is at most the number of
  queried hypotheses outside `S`, for every set `S` that is not rejected.
* `ProbabilityTheory.lt_seqEGuard_iff`: for `α ≤ 1`, SeqE-Guard is the closed procedure
  [FR25, Theorem 3.1].
* `ProbabilityTheory.measure_exists_inv_le_discoveryEValue_maxPrefixProd_le`: the true-discovery
  bounds of the closed procedure hold simultaneously over all finite sets of hypotheses.
* `ProbabilityTheory.measure_exists_card_sdiff_lt_seqEGuard_le`: the true-discovery bounds of
  SeqE-Guard hold simultaneously over all times and all sets of queried hypotheses
  [FR25, Theorem 3.1, Corollary 3.2].

## Implementation notes

The set `Q : Set ℕ` of all the queried hypotheses is a parameter, and time `t` only uses the
e-values and the decisions of the `i < t` (`ProbabilityTheory.seqEGuard_congr`). The guarantee
holds for all `Q` at once, so that the decisions may depend on the data in any way.

The proof that SeqE-Guard is below the closed procedure is not that of [FR25]. It is the exchange
argument of the Moore–Hodgson scheduling rule: for every set `S` that is not rejected, some subset
of the active set has as many elements as there are queried hypotheses in `S`, and a product of
e-values at most theirs.

The hypothesis `α ≤ 1` of `ProbabilityTheory.lt_seqEGuard_iff` cannot be dropped: for `α⁻¹ = 2 / 3`
and two e-values equal to `3 / 4`, the second one queried and the first one not, the product
`9 / 16` keeps the bound of SeqE-Guard at `0`, while every set containing the second hypothesis is
rejected.

## References

* [FR25] L. Fischer and A. Ramdas, *Admissible online closed testing must employ e-values*,
  arXiv:2407.15733v4.
-/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {E : ℕ → Ω → ℝ≥0∞} {e e' : ℕ → ℝ≥0∞} {α c : ℝ≥0∞}
  {Q Q' : Set ℕ} {S A : Finset ℕ} {ω : Ω} {i j t u : ℕ}

/-! ### The largest prefix product -/

/-- The **largest prefix product** of the e-values of a finite set `S` of hypotheses: the largest,
over `t ∈ S`, of the products of the `E i` for `i ∈ S` with `i ≤ t`, and `0` for the empty set. The
intersection test of SeqE-Guard rejects `S` at level `α` when it reaches `α⁻¹`
[FR25, (11) and (12)]. -/
noncomputable def maxPrefixProd (E : ℕ → Ω → ℝ≥0∞) (S : Finset ℕ) (ω : Ω) : ℝ≥0∞ :=
  S.sup fun t ↦ ∏ i ∈ S with i ≤ t, E i ω

theorem maxPrefixProd_def (E : ℕ → Ω → ℝ≥0∞) (S : Finset ℕ) (ω : Ω) :
    maxPrefixProd E S ω = S.sup fun t ↦ ∏ i ∈ S with i ≤ t, E i ω := (rfl)

@[simp]
theorem maxPrefixProd_empty (E : ℕ → Ω → ℝ≥0∞) (ω : Ω) : maxPrefixProd E ∅ ω = 0 := by
  simp [maxPrefixProd_def]

@[simp]
theorem maxPrefixProd_singleton (E : ℕ → Ω → ℝ≥0∞) (i : ℕ) (ω : Ω) :
    maxPrefixProd E {i} ω = E i ω := by
  simp [maxPrefixProd_def, filter_singleton]

theorem le_maxPrefixProd_iff (hc : 0 < c) :
    c ≤ maxPrefixProd E S ω ↔ ∃ t ∈ S, c ≤ ∏ i ∈ S with i ≤ t, E i ω :=
  Finset.le_sup_iff hc

theorem maxPrefixProd_lt_iff (hc : 0 < c) :
    maxPrefixProd E S ω < c ↔ ∀ t ∈ S, ∏ i ∈ S with i ≤ t, E i ω < c :=
  Finset.sup_lt_iff hc

theorem prod_filter_le_maxPrefixProd (ht : t ∈ S) :
    ∏ i ∈ S with i ≤ t, E i ω ≤ maxPrefixProd E S ω :=
  Finset.le_sup (f := fun t ↦ ∏ i ∈ S with i ≤ t, E i ω) ht

@[fun_prop]
theorem measurable_maxPrefixProd (hE : ∀ i ∈ S, Measurable (E i)) :
    Measurable (maxPrefixProd E S) := by
  simp only [funext (maxPrefixProd_def E S), Finset.sup_eq_iSup]
  exact .iSup fun _ ↦ .iSup fun _ ↦
    Finset.measurable_fun_prod _ fun i hi ↦ hE i (mem_filter.1 hi).1

/-! ### The procedure -/

/-- The hypothesis that SeqE-Guard removes from a set `A` of active hypotheses: the one with the
largest e-value, the last one in case of ties, and `0` if `A` is empty. -/
noncomputable def seqEGuardRemoved (e : ℕ → ℝ≥0∞) (A : Finset ℕ) : ℕ :=
  {i ∈ A | ∀ j ∈ A, e j ≤ e i}.sup id

theorem seqEGuardRemoved_def (e : ℕ → ℝ≥0∞) (A : Finset ℕ) :
    seqEGuardRemoved e A = {i ∈ A | ∀ j ∈ A, e j ≤ e i}.sup id := (rfl)

private theorem seqEGuardRemoved_mem_filter (hA : A.Nonempty) :
    seqEGuardRemoved e A ∈ ({i ∈ A | ∀ j ∈ A, e j ≤ e i} : Finset ℕ) := by
  obtain ⟨m, hm, hmax⟩ := A.exists_max_image e hA
  have hne : ({i ∈ A | ∀ j ∈ A, e j ≤ e i} : Finset ℕ).Nonempty := ⟨m, mem_filter.2 ⟨hm, hmax⟩⟩
  obtain ⟨i, hi, h⟩ := exists_mem_eq_sup _ hne id
  rwa [seqEGuardRemoved_def, h]

theorem seqEGuardRemoved_mem (hA : A.Nonempty) : seqEGuardRemoved e A ∈ A :=
  (mem_filter.1 (seqEGuardRemoved_mem_filter hA)).1

theorem le_apply_seqEGuardRemoved (hi : i ∈ A) : e i ≤ e (seqEGuardRemoved e A) :=
  (mem_filter.1 (seqEGuardRemoved_mem_filter ⟨i, hi⟩)).2 i hi

open scoped Classical in
/-- The product that SeqE-Guard compares with `α⁻¹` when the set of active hypotheses is `A`: the
product of the e-values of `A` and of the hypotheses `i < t` that are not queried and have an
e-value below `1`. The set `Q` is the set of the queried hypotheses. -/
noncomputable def seqEGuardProd (e : ℕ → ℝ≥0∞) (Q : Set ℕ) (t : ℕ) (A : Finset ℕ) : ℝ≥0∞ :=
  (∏ i ∈ A, e i) * ∏ i ∈ range t with i ∉ Q ∧ e i < 1, e i

open scoped Classical in
theorem seqEGuardProd_def (e : ℕ → ℝ≥0∞) (Q : Set ℕ) (t : ℕ) (A : Finset ℕ) :
    seqEGuardProd e Q t A = (∏ i ∈ A, e i) * ∏ i ∈ range t with i ∉ Q ∧ e i < 1, e i := (rfl)

open scoped Classical in
/-- The **active set of SeqE-Guard** [FR25, Algorithm 1] at time `t`, for the e-values `e`, the
level `α` and the set `Q` of the queried hypotheses. A queried hypothesis `t` becomes active at
time `t + 1`; if the product `seqEGuardProd` then reaches `α⁻¹`, the active hypothesis with the
largest e-value, the last one in case of ties, is removed. -/
noncomputable def seqEGuardActive (e : ℕ → ℝ≥0∞) (α : ℝ≥0∞) (Q : Set ℕ) : ℕ → Finset ℕ
  | 0 => ∅
  | t + 1 =>
    if t ∈ Q then
      if α⁻¹ ≤ seqEGuardProd e Q t (insert t (seqEGuardActive e α Q t)) then
        (insert t (seqEGuardActive e α Q t)).erase
          (seqEGuardRemoved e (insert t (seqEGuardActive e α Q t)))
      else insert t (seqEGuardActive e α Q t)
    else seqEGuardActive e α Q t

open scoped Classical in
/-- The **true-discovery bound of SeqE-Guard** [FR25, Algorithm 1] at time `t`, for the e-values
`e`, the level `α` and the set `Q` of the queried hypotheses: the number of times at which the
product `seqEGuardProd` of the active hypotheses reached `α⁻¹`. It bounds from below the number of
false nulls among the queried hypotheses `i < t`
(`measure_exists_card_sdiff_lt_seqEGuard_le`). -/
noncomputable def seqEGuard (e : ℕ → ℝ≥0∞) (α : ℝ≥0∞) (Q : Set ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 =>
    if t ∈ Q ∧ α⁻¹ ≤ seqEGuardProd e Q t (insert t (seqEGuardActive e α Q t)) then
      seqEGuard e α Q t + 1
    else seqEGuard e α Q t

@[simp]
theorem seqEGuardActive_zero : seqEGuardActive e α Q 0 = ∅ :=
  seqEGuardActive.eq_1 e α Q

theorem seqEGuardActive_succ_of_notMem (ht : t ∉ Q) :
    seqEGuardActive e α Q (t + 1) = seqEGuardActive e α Q t := by
  rw [seqEGuardActive.eq_2, ite_eq_right ht]

theorem seqEGuardActive_succ_of_lt (ht : t ∈ Q)
    (h : seqEGuardProd e Q t (insert t (seqEGuardActive e α Q t)) < α⁻¹) :
    seqEGuardActive e α Q (t + 1) = insert t (seqEGuardActive e α Q t) := by
  rw [seqEGuardActive.eq_2, ite_eq_left ht, ite_eq_right h.not_ge]

theorem seqEGuardActive_succ_of_le (ht : t ∈ Q)
    (h : α⁻¹ ≤ seqEGuardProd e Q t (insert t (seqEGuardActive e α Q t))) :
    seqEGuardActive e α Q (t + 1) = (insert t (seqEGuardActive e α Q t)).erase
      (seqEGuardRemoved e (insert t (seqEGuardActive e α Q t))) := by
  rw [seqEGuardActive.eq_2, ite_eq_left ht, ite_eq_left h]

@[simp]
theorem seqEGuard_zero : seqEGuard e α Q 0 = 0 :=
  seqEGuard.eq_1 e α Q

theorem seqEGuard_succ_of_notMem (ht : t ∉ Q) : seqEGuard e α Q (t + 1) = seqEGuard e α Q t := by
  rw [seqEGuard.eq_2, ite_eq_right fun h ↦ ht h.1]

theorem seqEGuard_succ_of_lt
    (h : seqEGuardProd e Q t (insert t (seqEGuardActive e α Q t)) < α⁻¹) :
    seqEGuard e α Q (t + 1) = seqEGuard e α Q t := by
  rw [seqEGuard.eq_2, ite_eq_right fun h' ↦ h.not_ge h'.2]

theorem seqEGuard_succ_of_le (ht : t ∈ Q)
    (h : α⁻¹ ≤ seqEGuardProd e Q t (insert t (seqEGuardActive e α Q t))) :
    seqEGuard e α Q (t + 1) = seqEGuard e α Q t + 1 := by
  rw [seqEGuard.eq_2, ite_eq_left ⟨ht, h⟩]

/-- The bounds of SeqE-Guard are nondecreasing in time. -/
theorem monotone_seqEGuard : Monotone (seqEGuard e α Q) := by
  refine monotone_nat_of_le_succ fun t ↦ ?_
  rw [seqEGuard.eq_2]
  split_ifs
  exacts [Nat.le_succ _, le_rfl]

open scoped Classical in
/-- The active hypotheses are queried hypotheses that have arrived. -/
theorem seqEGuardActive_subset (e : ℕ → ℝ≥0∞) (α : ℝ≥0∞) (Q : Set ℕ) (t : ℕ) :
    seqEGuardActive e α Q t ⊆ {i ∈ range t | i ∈ Q} := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hmono : ({i ∈ range t | i ∈ Q} : Finset ℕ) ⊆ {i ∈ range (t + 1) | i ∈ Q} :=
      filter_subset_filter _ (range_mono t.le_succ)
    by_cases ht : t ∈ Q
    · have hins : insert t (seqEGuardActive e α Q t) ⊆ {i ∈ range (t + 1) | i ∈ Q} :=
        insert_subset (by simp [ht]) (ih.trans hmono)
      rcases lt_or_ge (seqEGuardProd e Q t (insert t (seqEGuardActive e α Q t))) α⁻¹ with h | h
      · rwa [seqEGuardActive_succ_of_lt ht h]
      · rw [seqEGuardActive_succ_of_le ht h]
        exact (erase_subset _ _).trans hins
    · rw [seqEGuardActive_succ_of_notMem ht]
      exact ih.trans hmono

theorem lt_of_mem_seqEGuardActive (hi : i ∈ seqEGuardActive e α Q t) : i < t := by
  classical exact mem_range.1 (mem_filter.1 (seqEGuardActive_subset e α Q t hi)).1

theorem mem_of_mem_seqEGuardActive (hi : i ∈ seqEGuardActive e α Q t) : i ∈ Q := by
  classical exact (mem_filter.1 (seqEGuardActive_subset e α Q t hi)).2

theorem notMem_seqEGuardActive_self : t ∉ seqEGuardActive e α Q t :=
  fun h ↦ (lt_of_mem_seqEGuardActive h).false

open scoped Classical in
/-- The queried hypotheses are the active ones and as many others as the bound of SeqE-Guard. -/
theorem card_seqEGuardActive_add_seqEGuard (e : ℕ → ℝ≥0∞) (α : ℝ≥0∞) (Q : Set ℕ) (t : ℕ) :
    #(seqEGuardActive e α Q t) + seqEGuard e α Q t = #{i ∈ range t | i ∈ Q} := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [range_add_one, filter_insert]
    by_cases ht : t ∈ Q
    · rw [ite_eq_left ht, card_insert_of_notMem (by simp), ← ih]
      have hcard : #(insert t (seqEGuardActive e α Q t)) = #(seqEGuardActive e α Q t) + 1 :=
        card_insert_of_notMem notMem_seqEGuardActive_self
      rcases lt_or_ge (seqEGuardProd e Q t (insert t (seqEGuardActive e α Q t))) α⁻¹ with h | h
      · rw [seqEGuardActive_succ_of_lt ht h, seqEGuard_succ_of_lt h, hcard]
        omega
      · rw [seqEGuardActive_succ_of_le ht h, seqEGuard_succ_of_le ht h,
          card_erase_of_mem (seqEGuardRemoved_mem (insert_nonempty _ _)), hcard]
        omega
    · rw [ite_eq_right ht, seqEGuardActive_succ_of_notMem ht, seqEGuard_succ_of_notMem ht, ih]

/-- The product of SeqE-Guard at time `t` only depends on the e-values of the active hypotheses,
and on the e-values and the decisions of the hypotheses `i < t`. -/
theorem seqEGuardProd_congr (hA : ∀ i ∈ A, e i = e' i) (he : ∀ i < t, e i = e' i)
    (hQ : ∀ i < t, (i ∈ Q ↔ i ∈ Q')) : seqEGuardProd e Q t A = seqEGuardProd e' Q' t A := by
  classical
  have h : ({i ∈ range t | i ∉ Q ∧ e i < 1} : Finset ℕ) = {i ∈ range t | i ∉ Q' ∧ e' i < 1} :=
    filter_congr fun i hi ↦ by rw [hQ i (mem_range.1 hi), he i (mem_range.1 hi)]
  rw [seqEGuardProd_def, seqEGuardProd_def, h, prod_congr rfl hA]
  congr 1
  exact prod_congr rfl fun i hi ↦ he i (mem_range.1 (mem_filter.1 hi).1)

private theorem seqEGuardRemoved_congr (hA : ∀ i ∈ A, e i = e' i) :
    seqEGuardRemoved e A = seqEGuardRemoved e' A := by
  have h : {i ∈ A | ∀ j ∈ A, e j ≤ e i} = {i ∈ A | ∀ j ∈ A, e' j ≤ e' i} :=
    filter_congr fun i hi ↦ forall₂_congr fun j hj ↦ by rw [hA i hi, hA j hj]
  rw [seqEGuardRemoved_def, seqEGuardRemoved_def, h]

/-- **SeqE-Guard is an online procedure**: its active set at time `t` only depends on the e-values
and the decisions of the hypotheses `i < t`. -/
theorem seqEGuardActive_congr (he : ∀ i < t, e i = e' i) (hQ : ∀ i < t, (i ∈ Q ↔ i ∈ Q')) :
    seqEGuardActive e α Q t = seqEGuardActive e' α Q' t := by
  classical
  induction t with
  | zero => rw [seqEGuardActive_zero, seqEGuardActive_zero]
  | succ t ih =>
    have he' : ∀ i < t, e i = e' i := fun i hi ↦ he i (Nat.lt_succ_of_lt hi)
    have hQ' : ∀ i < t, (i ∈ Q ↔ i ∈ Q') := fun i hi ↦ hQ i (Nat.lt_succ_of_lt hi)
    have hA : ∀ i ∈ insert t (seqEGuardActive e' α Q' t), e i = e' i := fun i hi ↦
      (mem_insert.1 hi).elim (fun h ↦ h ▸ he t t.lt_succ_self) fun h ↦
        he' i (lt_of_mem_seqEGuardActive h)
    rw [seqEGuardActive.eq_2, seqEGuardActive.eq_2, ih he' hQ', seqEGuardRemoved_congr hA,
      seqEGuardProd_congr hA he' hQ']
    exact if_congr (hQ t t.lt_succ_self) rfl rfl

/-- **SeqE-Guard is an online procedure**: its bound at time `t` only depends on the e-values and
the decisions of the hypotheses `i < t`. -/
theorem seqEGuard_congr (he : ∀ i < t, e i = e' i) (hQ : ∀ i < t, (i ∈ Q ↔ i ∈ Q')) :
    seqEGuard e α Q t = seqEGuard e' α Q' t := by
  classical
  have h : ({i ∈ range t | i ∈ Q} : Finset ℕ) = {i ∈ range t | i ∈ Q'} :=
    filter_congr fun i hi ↦ hQ i (mem_range.1 hi)
  have h₁ := card_seqEGuardActive_add_seqEGuard e α Q t
  have h₂ := card_seqEGuardActive_add_seqEGuard e' α Q' t
  rw [seqEGuardActive_congr he hQ, h] at h₁
  omega

/-! ### SeqE-Guard is below the closed procedure -/

open scoped Classical in
/-- At a queried hypothesis `t`, if the queried hypotheses `i ≤ t` of `S` have a product of e-values
at least that of `A`, the product of the e-values of the `i ≤ t` in `S` is at least the product of
SeqE-Guard for `A`. -/
private theorem seqEGuardProd_le_prod_filter
    (hA : ∏ i ∈ A, e i ≤ ∏ i ∈ range (t + 1) with i ∈ Q ∧ i ∈ S, e i) (ht : t ∈ Q) :
    seqEGuardProd e Q t A ≤ ∏ i ∈ S with i ≤ t, e i := by
  have hsplit : ∏ i ∈ S with i ≤ t, e i =
      (∏ i ∈ range (t + 1) with i ∈ Q ∧ i ∈ S, e i) * ∏ i ∈ range t with i ∉ Q ∧ i ∈ S, e i := by
    rw [← prod_filter_mul_prod_filter_not {i ∈ S | i ≤ t} (· ∈ Q)]
    congr 1 <;> refine prod_congr (ext fun i ↦ ?_) fun _ _ ↦ rfl
    · simp only [mem_filter, mem_range, Nat.lt_succ_iff]
      tauto
    · have : i ∉ Q → (i ≤ t ↔ i < t) := fun hi ↦
        ⟨fun h ↦ h.lt_of_ne fun h' ↦ hi (h' ▸ ht), le_of_lt⟩
      simp only [mem_filter, mem_range]
      tauto
  rw [seqEGuardProd_def, hsplit]
  refine mul_le_mul' hA ?_
  -- the unqueried e-values below `1` have the smallest product among the sets of unqueried e-values
  simp only [← filter_filter]
  rw [prod_filter, prod_filter (· ∈ S)]
  refine prod_le_prod fun i _ ↦ ?_
  split_ifs with h₁ h₂ h₂
  exacts [le_rfl, h₁.le, not_lt.1 h₁, le_rfl]

open scoped Classical in
/-- **The exchange invariant of SeqE-Guard.** If `S` is not rejected, then at every time some
subset of the active set has as many elements as there are queried hypotheses in `S`, and a
product of e-values at most theirs. -/
private theorem exists_subset_seqEGuardActive (hS : ∀ s ∈ S, ∏ i ∈ S with i ≤ s, e i < α⁻¹)
    (t : ℕ) : ∃ B ⊆ seqEGuardActive e α Q t, #B = #{i ∈ range t | i ∈ Q ∧ i ∈ S} ∧
      ∏ i ∈ B, e i ≤ ∏ i ∈ range t with i ∈ Q ∧ i ∈ S, e i := by
  induction t with
  | zero => exact ⟨∅, by simp⟩
  | succ t ih =>
    obtain ⟨B, hBA, hBc, hBp⟩ := ih
    by_cases ht : t ∈ Q
    swap
    · refine ⟨B, by rwa [seqEGuardActive_succ_of_notMem ht], ?_⟩
      rw [range_add_one, filter_insert, ite_eq_right fun h ↦ ht h.1]
      exact ⟨hBc, hBp⟩
    set A := insert t (seqEGuardActive e α Q t)
    -- Step 1: a set `C ⊆ A` for time `t + 1`, before the possible removal from `A`.
    obtain ⟨C, hCA, hCc, hCp, hCt⟩ : ∃ C ⊆ A, #C = #{i ∈ range (t + 1) | i ∈ Q ∧ i ∈ S} ∧
        ∏ i ∈ C, e i ≤ ∏ i ∈ range (t + 1) with i ∈ Q ∧ i ∈ S, e i ∧ (t ∈ C → t ∈ S) := by
      have htB : t ∉ B := fun h ↦ notMem_seqEGuardActive_self (hBA h)
      by_cases htS : t ∈ S
      · refine ⟨insert t B, insert_subset_insert t hBA, ?_⟩
        rw [range_add_one, filter_insert, ite_eq_left ⟨ht, htS⟩, card_insert_of_notMem htB,
          card_insert_of_notMem (by simp), prod_insert htB, prod_insert (by simp), hBc]
        exact ⟨rfl, by gcongr, fun _ ↦ htS⟩
      · refine ⟨B, hBA.trans (subset_insert _ _), ?_⟩
        rw [range_add_one, filter_insert, ite_eq_right fun h ↦ htS h.2]
        exact ⟨hBc, hBp, fun h ↦ (htB h).elim⟩
    rcases lt_or_ge (seqEGuardProd e Q t A) α⁻¹ with h | h
    · exact ⟨C, by rwa [seqEGuardActive_succ_of_lt ht h], hCc, hCp⟩
    rw [seqEGuardActive_succ_of_le ht h]
    set m := seqEGuardRemoved e A
    by_cases hmC : m ∈ C
    swap
    · exact ⟨C, subset_erase.2 ⟨hCA, hmC⟩, hCc, hCp⟩
    -- Step 2: `C` is not the whole of `A`, whose product would reject `S` at time `t`.
    obtain ⟨a, haA, haC⟩ : ∃ a ∈ A, a ∉ C := by
      by_contra! hAC
      have hCA' : C = A := hCA.antisymm hAC
      exact (hS t (hCt (hAC t (mem_insert_self _ _)))).not_ge
        (h.trans (seqEGuardProd_le_prod_filter (hCA' ▸ hCp) ht))
    -- Step 3: exchange the removed hypothesis `m` for some `a ∈ A` outside `C`.
    have haC' : a ∉ C.erase m := fun h ↦ haC (mem_of_mem_erase h)
    refine ⟨insert a (C.erase m), insert_subset (mem_erase.2 ⟨fun h ↦ haC (h ▸ hmC), haA⟩)
      (erase_subset_erase m hCA), ?_, le_trans ?_ hCp⟩
    · rw [card_insert_of_notMem haC', card_erase_add_one hmC, hCc]
    · rw [prod_insert haC', ← mul_prod_erase C e hmC]
      gcongr
      exact le_apply_seqEGuardRemoved haA

open scoped Classical in
/-- **SeqE-Guard is below the closed procedure**: if a finite set `S` of hypotheses is not
rejected, the bound of SeqE-Guard is at most the number of queried hypotheses outside `S`. -/
theorem seqEGuard_le_card_sdiff (hS : maxPrefixProd E S ω < α⁻¹) (Q : Set ℕ) (t : ℕ) :
    seqEGuard (E · ω) α Q t ≤ #({i ∈ range t | i ∈ Q} \ S) := by
  obtain ⟨B, hBA, hBc, -⟩ := exists_subset_seqEGuardActive (Q := Q)
    ((maxPrefixProd_lt_iff (zero_le.trans_lt hS)).1 hS) t
  have h₁ := card_seqEGuardActive_add_seqEGuard (E · ω) α Q t
  have h₂ := card_sdiff_add_card_inter {i ∈ range t | i ∈ Q} S
  rw [← filter_mem_eq_inter, filter_filter, ← hBc] at h₂
  have h₃ := card_le_card hBA
  omega

/-! ### SeqE-Guard is the closed procedure -/

/-- Adding a last hypothesis to a set that is not rejected gives a set that is not rejected, when
the product of all its e-values is below the threshold. -/
private theorem prod_filter_insert_lt (hS : ∀ s ∈ S, ∏ i ∈ S with i ≤ s, e i < c)
    (ht : ∀ i ∈ S, i < t) (h : ∏ i ∈ insert t S, e i < c) :
    ∀ s ∈ insert t S, ∏ i ∈ insert t S with i ≤ s, e i < c := by
  intro s hs
  rcases mem_insert.1 hs with rfl | hs
  · rwa [filter_true_of_mem fun i hi ↦ (mem_insert.1 hi).elim le_of_eq fun h ↦ (ht i h).le]
  · rw [filter_insert, ite_eq_right (ht s hs).not_ge]
    exact hS s hs

/-- Removing a hypothesis with an e-value at least `1` from a set that is not rejected gives a set
that is not rejected. -/
private theorem prod_filter_erase_lt (hS : ∀ s ∈ S, ∏ i ∈ S with i ≤ s, e i < c) {m : ℕ}
    (hm : 1 ≤ e m) : ∀ s ∈ S.erase m, ∏ i ∈ S.erase m with i ≤ s, e i < c := by
  intro s hs
  refine lt_of_le_of_lt ?_ (hS s (mem_of_mem_erase hs))
  refine prod_le_prod_of_subset_of_one_le (filter_subset_filter _ (erase_subset _ _))
    fun i hi hi' ↦ ?_
  have : i = m := by
    by_contra h
    simp_all
  exact this ▸ hm

/-- The product of the e-values of a nonempty set that is not rejected is below the threshold. -/
private theorem prod_lt_of_forall_prod_filter_lt (hS : ∀ s ∈ S, ∏ i ∈ S with i ≤ s, e i < c)
    (hne : S.Nonempty) : ∏ i ∈ S, e i < c := by
  have h : {i ∈ S | i ≤ S.max' hne} = S := filter_true_of_mem fun i hi ↦ S.le_max' i hi
  simpa only [h] using hS _ (S.max'_mem hne)

/-- Exchanging, in a set that is not rejected, a hypothesis with an e-value at least `1` for a new
last hypothesis with a smaller or equal e-value gives a set that is not rejected. -/
private theorem prod_filter_insert_erase_lt (hS : ∀ s ∈ S, ∏ i ∈ S with i ≤ s, e i < c)
    (ht : ∀ i ∈ S, i < t) {m : ℕ} (hmS : m ∈ S) (hm : 1 ≤ e m) (hle : e t ≤ e m) :
    ∀ s ∈ insert t (S.erase m), ∏ i ∈ insert t (S.erase m) with i ≤ s, e i < c := by
  refine prod_filter_insert_lt (prod_filter_erase_lt hS hm)
    (fun i hi ↦ ht i (mem_of_mem_erase hi)) ?_
  calc ∏ i ∈ insert t (S.erase m), e i = e t * ∏ i ∈ S.erase m, e i :=
        prod_insert fun h ↦ (ht t (mem_of_mem_erase h)).false
    _ ≤ e m * ∏ i ∈ S.erase m, e i := by gcongr
    _ = ∏ i ∈ S, e i := mul_prod_erase _ _ hmS
    _ < c := prod_lt_of_forall_prod_filter_lt hS ⟨m, hmS⟩

open scoped Classical in
/-- For a set `A` of queried hypotheses, the product of SeqE-Guard is the product over one set of
hypotheses. -/
private theorem seqEGuardProd_eq_prod_union (hA : ∀ i ∈ A, i ∈ Q) :
    seqEGuardProd e Q t A = ∏ i ∈ A ∪ {i ∈ range t | i ∉ Q ∧ e i < 1}, e i := by
  rw [seqEGuardProd_def, prod_union]
  exact disjoint_left.2 fun i hi hiU ↦ (mem_filter.1 hiU).2.1 (hA i hi)

open scoped Classical in
/-- **The worst set for SeqE-Guard is not rejected**: for `α ≤ 1`, the active hypotheses and the
unqueried hypotheses with an e-value below `1` form a set that is not rejected. -/
private theorem prod_filter_active_union_lt (hα : α ≤ 1) (t : ℕ) :
    ∀ s ∈ seqEGuardActive e α Q t ∪ {i ∈ range t | i ∉ Q ∧ e i < 1},
      ∏ i ∈ seqEGuardActive e α Q t ∪ {i ∈ range t | i ∉ Q ∧ e i < 1} with i ≤ s, e i < α⁻¹ := by
  have hα' : 1 ≤ α⁻¹ := ENNReal.one_le_inv.2 hα
  induction t with
  | zero => simp
  | succ t ih =>
    set A := seqEGuardActive e α Q t
    set U : Finset ℕ := {i ∈ range t | i ∉ Q ∧ e i < 1}
    have hlt : ∀ i ∈ A ∪ U, i < t := fun i hi ↦ (mem_union.1 hi).elim lt_of_mem_seqEGuardActive
      fun h ↦ mem_range.1 (mem_filter.1 h).1
    have htAU : t ∉ A ∪ U := fun h ↦ (hlt t h).false
    -- A new hypothesis with an e-value below `1` does not lead to a rejection.
    have hsmall (h1 : e t < 1) : ∏ i ∈ insert t (A ∪ U), e i < α⁻¹ := by
      rw [prod_insert htAU]
      rcases (A ∪ U).eq_empty_or_nonempty with h | h
      · simpa [h] using h1.trans_le hα'
      · exact (mul_le_of_le_one_left zero_le h1.le).trans_lt
          (prod_lt_of_forall_prod_filter_lt ih h)
    rw [range_add_one, filter_insert]
    by_cases ht : t ∈ Q
    swap
    · rw [seqEGuardActive_succ_of_notMem ht]
      split_ifs with h
      · rw [union_insert]
        exact prod_filter_insert_lt ih hlt (hsmall h.2)
      · exact ih
    rw [ite_eq_right fun h ↦ h.1 ht]
    have hprod : seqEGuardProd e Q t (insert t A) = ∏ i ∈ insert t (A ∪ U), e i := by
      rw [← insert_union]
      exact seqEGuardProd_eq_prod_union fun i hi ↦
        (mem_insert.1 hi).elim (fun h ↦ h ▸ ht) mem_of_mem_seqEGuardActive
    rcases lt_or_ge (seqEGuardProd e Q t (insert t A)) α⁻¹ with h | h
    · rw [seqEGuardActive_succ_of_lt ht h, insert_union]
      exact prod_filter_insert_lt ih hlt (hprod ▸ h)
    rw [seqEGuardActive_succ_of_le ht h]
    have hmem : seqEGuardRemoved e (insert t A) ∈ insert t A :=
      seqEGuardRemoved_mem (insert_nonempty t A)
    have hle : e t ≤ e (seqEGuardRemoved e (insert t A)) :=
      le_apply_seqEGuardRemoved (mem_insert_self t A)
    generalize seqEGuardRemoved e (insert t A) = m at hmem hle
    rcases mem_insert.1 hmem with rfl | hmA
    · rwa [erase_insert notMem_seqEGuardActive_self]
    -- The removed hypothesis `m` is not the new one: exchange `m` for `t` in `A ∪ U`.
    have hmU : m ∉ U := fun h ↦ (mem_filter.1 h).2.1 (mem_of_mem_seqEGuardActive hmA)
    have hmt : t ≠ m := fun h ↦ notMem_seqEGuardActive_self (h ▸ hmA)
    have h1 : 1 ≤ e m := (not_lt.1 fun h1 ↦ (hprod ▸ h).not_gt (hsmall h1)).trans hle
    have hset : (insert t A).erase m ∪ U = insert t ((A ∪ U).erase m) := by
      rw [erase_insert_of_ne hmt, insert_union, erase_union_distrib, erase_eq_of_notMem hmU]
    rw [hset]
    exact prod_filter_insert_erase_lt ih hlt (mem_union_left U hmA) h1 hle

open scoped Classical in
/-- **SeqE-Guard is the closed procedure** [FR25, Theorem 3.1]: for `α ≤ 1`, the bound of
SeqE-Guard at time `t` exceeds `j` exactly when the closed procedure of the tests that reject `S`
when `maxPrefixProd E S` reaches `α⁻¹` claims more than `j` true discoveries among the queried
hypotheses `i < t`: every finite set `S` that leaves at most `j` of them outside it is rejected. -/
theorem lt_seqEGuard_iff (hα : α ≤ 1) :
    j < seqEGuard (E · ω) α Q t ↔
      α⁻¹ ≤ discoveryEValue (maxPrefixProd E) {i ∈ range t | i ∈ Q} j ω := by
  refine ⟨fun hj ↦ le_discoveryEValue_iff.2 fun S hS ↦ ?_, fun h ↦ ?_⟩
  · by_contra! hlt
    exact (hj.trans_le (seqEGuard_le_card_sdiff hlt Q t)).not_ge hS
  · by_contra! hj
    -- the active hypotheses and the small unqueried e-values form a set that is not rejected
    set A := seqEGuardActive (E · ω) α Q t
    set U : Finset ℕ := {i ∈ range t | i ∉ Q ∧ E i ω < 1}
    have hnot : maxPrefixProd E (A ∪ U) ω < α⁻¹ :=
      (maxPrefixProd_lt_iff (ENNReal.inv_pos.2 (hα.trans_lt ENNReal.one_lt_top).ne)).2
        (prod_filter_active_union_lt hα t)
    refine (h.trans (discoveryEValue_le (le_trans ?_ hj))).not_gt hnot
    have hcard : #A + seqEGuard (E · ω) α Q t = #{i ∈ range t | i ∈ Q} :=
      card_seqEGuardActive_add_seqEGuard (E · ω) α Q t
    have hsub : #({i ∈ range t | i ∈ Q} \ A) + #A = #{i ∈ range t | i ∈ Q} :=
      card_sdiff_add_card_eq_card (seqEGuardActive_subset (E · ω) α Q t)
    have hle := card_le_card (sdiff_subset_sdiff (subset_refl {i ∈ range t | i ∈ Q})
      (subset_union_left (s₁ := A) (s₂ := U)))
    omega

/-! ### The true-discovery guarantee -/

section Guarantee

variable {ℱ : Filtration ℕ mΩ} {H : ℕ → Set (Measure Ω)} {P : Measure Ω}

/-- **The tests of the true nulls** [FR25, (11) and (12)]: for sequential e-values, under a
probability measure `P`, the probability that at some time the set of the true nulls that have
arrived is rejected at level `α` is at most `α`. The e-values of the false nulls are arbitrary. -/
theorem measure_exists_inv_le_maxPrefixProd_activeTrueNulls_le [IsProbabilityMeasure P]
    (hE_meas : ∀ i, P ∈ H i → Measurable[ℱ (i + 1)] (E i))
    (hE : ∀ i, P ∈ H i → IsCondEVar (E i) (ℱ i) {P}) (α : ℝ≥0∞) :
    P {ω | ∃ t, α⁻¹ ≤ maxPrefixProd E (activeTrueNulls H range P t) ω} ≤ α := by
  classical
  rcases eq_or_ne α ∞ with rfl | hα
  · exact le_top
  have hM : IsTestSupermartingale (fun n ω ↦ ∏ i ∈ range n with P ∈ H i, E i ω) ℱ {P} :=
    isTestSupermartingale_prod_filter (by simp) hE_meas hE
  refine (measure_mono fun ω hω ↦ ?_).trans
    (hM.measure_exists_inv_le_le (Set.mem_singleton P) α)
  obtain ⟨t, hω⟩ := hω
  obtain ⟨s, hs, hsω⟩ := (le_maxPrefixProd_iff (ENNReal.inv_pos.2 hα)).1 hω
  refine ⟨s + 1, hsω.trans_eq (prod_congr (ext fun i ↦ ?_) fun _ _ ↦ rfl)⟩
  have hst := mem_range.1 (mem_activeTrueNulls.1 hs).1
  simp only [mem_filter, mem_activeTrueNulls, mem_range]
  grind

/-- **The true-discovery bounds of the closed procedure** [FR25, Theorem 3.1, Corollary 3.2]: for
sequential e-values, under a probability measure `P`, with probability at least `1 - α`, every
finite set `R` of hypotheses that have arrived at some time `t` and whose discovery e-value at `j`
reaches `α⁻¹` contains more than `j` false nulls, simultaneously over all `R`, `t` and `j`. The
e-values of the false nulls are arbitrary. -/
theorem measure_exists_inv_le_discoveryEValue_maxPrefixProd_le [IsProbabilityMeasure P]
    (hE_meas : ∀ i, P ∈ H i → Measurable[ℱ (i + 1)] (E i))
    (hE : ∀ i, P ∈ H i → IsCondEVar (E i) (ℱ i) {P}) (α : ℝ≥0∞) :
    P {ω | ∃ t, ∃ R ⊆ range t, ∃ j, #(R \ activeTrueNulls H range P t) ≤ j ∧
      α⁻¹ ≤ discoveryEValue (maxPrefixProd E) R j ω} ≤ α := by
  refine (measure_mono fun ω hω ↦ ?_).trans
    (measure_exists_inv_le_maxPrefixProd_activeTrueNulls_le hE_meas hE α)
  obtain ⟨t, R, -, j, hj, hω⟩ := hω
  exact ⟨t, hω.trans (discoveryEValue_le hj)⟩

open scoped Classical in
/-- **SeqE-Guard controls the true discoveries uniformly in time** [FR25, Theorem 3.1,
Corollary 3.2]: for sequential e-values, under a probability measure `P`, with probability at least
`1 - α`, the bound of SeqE-Guard is at every time `t` at most the number of false nulls among the
queried hypotheses `i < t`, simultaneously over all the sets `Q` of queried hypotheses. In
particular the decisions to query may depend on the data in any way. The e-values of the false
nulls are arbitrary. -/
theorem measure_exists_card_sdiff_lt_seqEGuard_le [IsProbabilityMeasure P]
    (hE_meas : ∀ i, P ∈ H i → Measurable[ℱ (i + 1)] (E i))
    (hE : ∀ i, P ∈ H i → IsCondEVar (E i) (ℱ i) {P}) (α : ℝ≥0∞) :
    P {ω | ∃ (Q : Set ℕ) (t : ℕ),
      #({i ∈ range t | i ∈ Q} \ activeTrueNulls H range P t) < seqEGuard (E · ω) α Q t} ≤ α := by
  refine (measure_mono fun ω hω ↦ ?_).trans
    (measure_exists_inv_le_maxPrefixProd_activeTrueNulls_le hE_meas hE α)
  obtain ⟨Q, t, hω⟩ := hω
  refine ⟨t, ?_⟩
  by_contra! h
  exact (seqEGuard_le_card_sdiff h Q t).not_gt hω

end Guarantee

end ProbabilityTheory
