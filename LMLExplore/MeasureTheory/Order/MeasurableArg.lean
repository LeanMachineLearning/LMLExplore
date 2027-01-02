/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Order.MeasurableArg

/-!
# The indices with the largest or smallest values

For `x : α → ℝ` on a nonempty finite type `α`, `topArms x k` is a set of `k` indices with the
largest values of `x`, chosen one at a time with LML's `argmax`: `topArms x (k + 1)` adds to
`topArms x k` an index outside it with the largest value. In bandit algorithms such as LUCB, it
is the set of the `k` arms with the largest empirical means. For a finite set `S` of indices,
`Finset.argminOfReal S x` is an index of `S` with the smallest value of `x`, chosen with LML's
`argmin`. In elimination algorithms such as successive rejects, it is the arm removed from the
active set `S`.

## Main definitions

* `Finset.argminOfReal S x`: an index of `S` with the smallest value of `x`.
* `topArms x k`: `k` indices with the largest values of `x`.

## Main statements

* `Finset.argminOfReal_mem`, `Finset.le_of_argminOfReal_mem`: for `S` nonempty,
  `argminOfReal S x` is in `S`; if it is in `S`, its value is at most the value of every index
  of `S`.
* `Finset.measurable_argminOfReal`: `argminOfReal S x` is a measurable function of `(S, x)`.
* `argmax_notMem_and_le`: the index with the largest value outside a set `S` is outside `S` and
  its value is at least the value of every index outside `S`.
* `measurable_argmax_ite_mem`: that index is a measurable function of `(S, x)`.
* `card_topArms`: `topArms x k` has `k` elements for `k` at most the number of indices.
* `le_of_mem_topArms_of_notMem_topArms`: the values of `x` on `topArms x k` are at least its
  values outside `topArms x k`.
* `measurable_topArms`: `topArms x k` is a measurable function of `x`.
-/

public section

open MeasureTheory Finset

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

/-! ### The index of a set with the smallest value -/

namespace Finset

/-- An index of `S` with the smallest value of `x` (an arbitrary index if `S` is empty). -/
noncomputable def argminOfReal (S : Finset α) (x : α → ℝ) : α :=
  argmin fun a ↦ if a ∈ S then (x a : EReal) else ⊤

lemma argminOfReal_def (S : Finset α) (x : α → ℝ) :
    argminOfReal S x = argmin fun a ↦ if a ∈ S then (x a : EReal) else ⊤ := (rfl)

/-- The index `argminOfReal S x` minimizes the values `x`, extended by `⊤` outside `S`. -/
lemma ite_argminOfReal_le (S : Finset α) (x : α → ℝ) (b : α) :
    (if argminOfReal S x ∈ S then (x (argminOfReal S x) : EReal) else ⊤) ≤
      if b ∈ S then (x b : EReal) else ⊤ :=
  isMinOn_univ_iff.1 (isMinOn_argmin fun a ↦ if a ∈ S then (x a : EReal) else ⊤) b

lemma argminOfReal_mem {S : Finset α} (hS : S.Nonempty) (x : α → ℝ) : argminOfReal S x ∈ S := by
  obtain ⟨b, hb⟩ := hS
  by_contra h
  simpa [h, hb] using ite_argminOfReal_le S x b

lemma le_of_argminOfReal_mem {S : Finset α} {x : α → ℝ} (h : argminOfReal S x ∈ S) {b : α}
    (hb : b ∈ S) : x (argminOfReal S x) ≤ x b := by
  simpa [h, hb] using ite_argminOfReal_le S x b

/-- An index of `S` that is not in `S.erase (argminOfReal S x)` has a value at most that of every
index of `S`. -/
lemma le_of_mem_of_notMem_erase_argminOfReal {S : Finset α} {x : α → ℝ} {a b : α} (ha : a ∈ S)
    (ha' : a ∉ S.erase (argminOfReal S x)) (hb : b ∈ S) : x a ≤ x b := by
  rw [mem_erase, not_and_or, not_not] at ha'
  obtain rfl := ha'.resolve_right (not_not.2 ha)
  exact le_of_argminOfReal_mem ha hb

/-- The index `argminOfReal S x` only depends on the values of `x` on `S`. -/
lemma argminOfReal_congr {S : Finset α} {x y : α → ℝ} (h : ∀ a ∈ S, x a = y a) :
    argminOfReal S x = argminOfReal S y := by
  rw [argminOfReal_def, argminOfReal_def]
  congr 1
  funext a
  split_ifs with ha
  · rw [h a ha]
  · rfl

/-- The index `argminOfReal S x` is a measurable function of `(S, x)`. -/
lemma measurable_argminOfReal [MeasurableSpace α] :
    Measurable fun p : Finset α × (α → ℝ) ↦ argminOfReal p.1 p.2 := by
  simp_rw [argminOfReal_def]
  refine (measurable_argmin (ι := α) (α := EReal)).comp (Measurable.of_eval fun a ↦ ?_)
  refine Measurable.ite ((measurableSet_mem_finset a).preimage measurable_fst) ?_ measurable_const
  exact measurable_coe_real_ereal.comp ((measurable_pi_apply a).comp measurable_snd)

end Finset

namespace LMLExplore

/-! ### The indices with the largest values -/

/-- If some index `b` is outside `S`, the index with the largest value of `x` outside `S` is
outside `S` and its value is at least that of `b`. -/
lemma argmax_notMem_and_le {S : Finset α} {x : α → ℝ} {b : α} (hb : b ∉ S) :
    (argmax fun a ↦ if a ∈ S then (⊥ : EReal) else x a) ∉ S ∧
      x b ≤ x (argmax fun a ↦ if a ∈ S then (⊥ : EReal) else x a) := by
  have h := isMaxOn_univ_iff.1 (isMaxOn_argmax fun a ↦ if a ∈ S then (⊥ : EReal) else x a) b
  by_cases hc : (argmax fun a ↦ if a ∈ S then (⊥ : EReal) else x a) ∈ S
  · simp [hb, hc] at h
  · simp only [hb, hc, ↓reduceIte, EReal.coe_le_coe_iff] at h
    exact ⟨hc, h⟩

/-- The index with the largest value of `x` outside `S` is a measurable function of `(S, x)`. -/
lemma measurable_argmax_ite_mem [MeasurableSpace α] :
    Measurable fun p : Finset α × (α → ℝ) ↦
      argmax fun a ↦ if a ∈ p.1 then (⊥ : EReal) else p.2 a := by
  refine (measurable_argmax (ι := α) (α := EReal)).comp (Measurable.of_eval fun a ↦ ?_)
  refine Measurable.ite ((measurableSet_mem_finset a).preimage measurable_fst) measurable_const ?_
  exact measurable_coe_real_ereal.comp ((measurable_pi_apply a).comp measurable_snd)

/-- `k` indices with the largest values of `x`, chosen one at a time: `topArms x (k + 1)` adds to
`topArms x k` an index outside it with the largest value. -/
noncomputable def topArms (x : α → ℝ) : ℕ → Finset α
  | 0 => ∅
  | k + 1 => insert (argmax fun a ↦ if a ∈ topArms x k then (⊥ : EReal) else x a) (topArms x k)

@[simp]
lemma topArms_zero (x : α → ℝ) : topArms x 0 = ∅ := (rfl)

lemma topArms_succ (x : α → ℝ) (k : ℕ) :
    topArms x (k + 1) =
      insert (argmax fun a ↦ if a ∈ topArms x k then (⊥ : EReal) else x a) (topArms x k) := (rfl)

/-- There are `k` indices in `topArms x k` for `k` at most the number of indices. -/
lemma card_topArms (x : α → ℝ) {k : ℕ} (hk : k ≤ Fintype.card α) : #(topArms x k) = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ih := ih (by omega)
    obtain ⟨b, -, hb⟩ := exists_mem_notMem_of_card_lt_card (s := topArms x k) (t := univ)
      (by rw [ih, card_univ]; omega)
    rw [topArms_succ, card_insert_of_notMem (argmax_notMem_and_le hb).1, ih]

/-- The values of `x` on `topArms x k` are at least its values outside `topArms x k`. -/
lemma le_of_mem_topArms_of_notMem_topArms (x : α → ℝ) {k : ℕ} {a b : α}
    (ha : a ∈ topArms x k) (hb : b ∉ topArms x k) : x b ≤ x a := by
  induction k with
  | zero => simp at ha
  | succ k ih =>
    rw [topArms_succ, mem_insert, not_or] at hb
    rw [topArms_succ, mem_insert] at ha
    rcases ha with rfl | ha
    · exact (argmax_notMem_and_le hb.2).2
    · exact ih ha hb.2

variable [MeasurableSpace α] [MeasurableSingletonClass α]

lemma measurable_topArms (k : ℕ) : Measurable fun x : α → ℝ ↦ topArms x k := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have hc : Measurable fun x : α → ℝ ↦
        argmax fun a ↦ if a ∈ topArms x k then (⊥ : EReal) else x a :=
      measurable_argmax_ite_mem.comp (ih.prodMk measurable_id)
    simp_rw [topArms_succ, insert_eq]
    exact ((measurable_of_countable fun a : α ↦ ({a} : Finset α)).comp hc).union_finset ih

end LMLExplore
