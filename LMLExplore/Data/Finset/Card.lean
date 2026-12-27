/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Fin.Basic
import Mathlib.Order.Interval.Finset.Fin

/-!
# Subsets of the largest values and ranks

For a function `f` with values in a linear order and a finite set `s`, every size `j ≤ #s` is the
size of a subset `t ⊆ s` of largest values: `f` is at least as large on `t` as on the rest of `s`.
Such a set is a set of `j` arms with the largest gaps in the analysis of elimination algorithms
for best arm identification. Ties are broken arbitrarily, so the set is not unique.

Comparing a set with such a set of largest values is done by exchanges: `induction_on_exchange`
proves a property of every set `A` of the size of a set `T` by exchanging, one at a time, a member
of `A \ T` for a member of `T \ A`.

A function `g` of finite sets is exchange-monotone for the values `x` (`ExchangeMonotone g x`) when
exchanging a member of a set for an element with a larger value does not decrease `g`, as for
symmetric functions nondecreasing in the values, such as sums and means of the values. Among the
sets of a given size, a set of smallest values then minimizes `g`
(`ExchangeMonotone.le_of_card_eq`).

The number of elements of `s` whose value is at least `v` is the number of those with a larger
value plus the number of those with the value `v` (`card_filter_lt_add_card_filter_eq`).

The rank of `i` in `s` is the number of elements of `s` whose value is at most `f i`. For `j ∈ s`,
the rank of `i` is less than that of `j` if and only if `f i < f j`
(`card_filter_le_lt_card_filter_le_iff`), and an enumeration of `s` is in strictly increasing order
of the values if and only if the ranks of its terms are `1, 2, …`
(`strictMono_comp_iff_forall_card_filter_le_eq`).
-/

public section

namespace Finset

variable {ι β γ : Type*} [DecidableEq ι]

omit [DecidableEq ι] in
/-- The elements of `s` with a value larger than `v` and those with the value `v` are together as
many as the elements with a value at least `v`. -/
theorem card_filter_lt_add_card_filter_eq [LinearOrder β] (f : ι → β) (s : Finset ι) (v : β) :
    #{i ∈ s | v < f i} + #{i ∈ s | f i = v} = #{i ∈ s | v ≤ f i} := by
  classical
  rw [← card_union_of_disjoint (disjoint_filter.2 fun _ _ h h' ↦ h.ne' h'), ← filter_or]
  simp only [le_iff_lt_or_eq, eq_comm]

omit [DecidableEq ι] in
/-- **Ranks compare as values**: for `j ∈ s`, fewer elements of `s` have a value at most `f i` than
at most `f j` if and only if `f i < f j`. -/
theorem card_filter_le_lt_card_filter_le_iff [LinearOrder β] (f : ι → β) {s : Finset ι} (i : ι)
    {j : ι} (hj : j ∈ s) : #{k ∈ s | f k ≤ f i} < #{k ∈ s | f k ≤ f j} ↔ f i < f j := by
  refine ⟨fun h ↦ ?_, fun hij ↦ card_lt_card <| (ssubset_iff_of_subset
    (monotone_filter_right _ fun k _ hk ↦ hk.trans hij.le)).2 ⟨j, by simpa using hj, by simp [hij]⟩⟩
  by_contra! hji
  exact h.not_ge (card_le_card (monotone_filter_right _ fun k _ hk ↦ hk.trans hji))

omit [DecidableEq ι] in
/-- **Orders and ranks**: an enumeration `k 0, …, k (n - 1)` of `s` is in strictly increasing order
of the values of `f` if and only if, for every `i`, exactly `i + 1` elements of `s` have a value at
most `f (k i)`. -/
theorem strictMono_comp_iff_forall_card_filter_le_eq [LinearOrder β] (f : ι → β) {s : Finset ι}
    {n : ℕ} {k : Fin n → ι} (hk : Set.BijOn k Set.univ s) :
    StrictMono (f ∘ k) ↔ ∀ i, #{j ∈ s | f j ≤ f (k i)} = i + 1 := by
  classical
  have hks (i : Fin n) : k i ∈ s := mem_coe.1 (hk.mapsTo (Set.mem_univ i))
  refine ⟨fun h i ↦ ?_, fun h i j hij ↦ ?_⟩
  · have hs : ({j ∈ s | f j ≤ f (k i)} : Finset ι) = (Iic i).image k := by
      ext j
      simp only [mem_filter, mem_image, mem_Iic]
      constructor
      · rintro ⟨hj, hji⟩
        obtain ⟨l, -, rfl⟩ := hk.surjOn (mem_coe.2 hj)
        exact ⟨l, h.le_iff_le.1 hji, rfl⟩
      · rintro ⟨l, hl, rfl⟩
        exact ⟨hks l, h.monotone hl⟩
    rw [hs, card_image_of_injective _ (Set.injOn_univ.1 hk.injOn), Fin.card_Iic]
  · rw [Function.comp_apply, Function.comp_apply,
      ← card_filter_le_lt_card_filter_le_iff f _ (hks j), h, h]
    simpa using hij

/-- For every `j ≤ #s`, the finite set `s` has a subset `t` of size `j` on which `f` is at least
its values on `s \ t`. -/
theorem exists_subset_card_eq_forall_le [LinearOrder β] (f : ι → β) {s : Finset ι} {j : ℕ}
    (hj : j ≤ #s) :
    ∃ t ⊆ s, #t = j ∧ ∀ b ∈ t, ∀ c ∈ s \ t, f c ≤ f b := by
  induction j with
  | zero => exact ⟨∅, empty_subset _, card_empty, by simp⟩
  | succ j ih =>
    obtain ⟨t, hts, htj, ht⟩ := ih (by omega)
    obtain ⟨x, hx, hx_max⟩ := exists_max_image (s \ t) f
      (card_pos.1 (by rw [card_sdiff_of_subset hts]; omega))
    have hxt : x ∉ t := (mem_sdiff.1 hx).2
    refine ⟨insert x t, insert_subset (mem_sdiff.1 hx).1 hts,
      by rw [card_insert_of_notMem hxt, htj], fun b hb c hc ↦ ?_⟩
    rw [mem_sdiff, mem_insert, not_or] at hc
    rcases mem_insert.1 hb with rfl | hb
    · exact hx_max c (mem_sdiff.2 ⟨hc.1, hc.2.2⟩)
    · exact ht b hb c (mem_sdiff.2 ⟨hc.1, hc.2.2⟩)

/-- **Induction by exchanges**: a property `p` holds for every set `A` of the size of `T` if it
holds for `T` and if it holds for `A` whenever it holds for the set `insert j (A.erase i)`
obtained by exchanging a member `i ∈ A \ T` for a member `j ∈ T \ A`, which is one step closer
to `T`. -/
theorem induction_on_exchange {T : Finset ι} {p : Finset ι → Prop} (base : p T)
    (step : ∀ A i j, #A = #T → i ∈ A → i ∉ T → j ∈ T → j ∉ A → p (insert j (A.erase i)) → p A)
    (A : Finset ι) (hA : #A = #T) : p A := by
  -- Induction on the number of members of `A` outside `T`.
  induction hn : #(A \ T) generalizing A with
  | zero => rwa [eq_of_subset_of_card_le (sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 hn)) hA.ge]
  | succ n ih =>
    obtain ⟨i, hi⟩ : (A \ T).Nonempty := card_pos.1 (by omega)
    obtain ⟨j, hj⟩ : (T \ A).Nonempty := card_pos.1 (by rw [card_sdiff_comm hA.symm]; omega)
    rw [mem_sdiff] at hi hj
    have hset : insert j (A.erase i) \ T = (A \ T).erase i := by
      ext l
      simp only [mem_sdiff, mem_insert, mem_erase]
      constructor
      · rintro ⟨rfl | ⟨hli, hlA⟩, hlT⟩
        · exact absurd hj.1 hlT
        · exact ⟨hli, hlA, hlT⟩
      · rintro ⟨hli, hlA, hlT⟩
        exact ⟨Or.inr ⟨hli, hlA⟩, hlT⟩
    refine step A i j hA hi.1 hi.2 hj.1 hj.2 (ih _ ?_ ?_)
    · rw [card_insert_of_notMem fun h ↦ hj.2 (mem_of_mem_erase h), card_erase_add_one hi.1, hA]
    · rw [hset, card_erase_of_mem (mem_sdiff.2 hi), hn, Nat.add_sub_cancel]

section ExchangeMonotone

variable [LE β] {x : ι → β}

/-- A function `g` of finite sets is **exchange-monotone** for the values `x` when exchanging a
member of a set for an element with a larger value does not decrease `g`:
`g (insert i S) ≤ g (insert j S)` whenever `i ∉ S`, `j ∉ S` and `x i ≤ x j`. -/
def ExchangeMonotone [LE γ] (g : Finset ι → γ) (x : ι → β) : Prop :=
  ∀ ⦃S : Finset ι⦄ ⦃i j : ι⦄, i ∉ S → j ∉ S → x i ≤ x j → g (insert i S) ≤ g (insert j S)

theorem exchangeMonotone_iff [LE γ] {g : Finset ι → γ} : ExchangeMonotone g x ↔
    ∀ ⦃S : Finset ι⦄ ⦃i j : ι⦄, i ∉ S → j ∉ S → x i ≤ x j → g (insert i S) ≤ g (insert j S) :=
  Iff.rfl

/-- **A set of smallest values minimizes an exchange-monotone function** among the sets of its
size: if `#T = #A` and the values `x` on `T \ A` are at most those on `A \ T`, then
`g T ≤ g A`. -/
theorem ExchangeMonotone.le_of_card_eq [Preorder γ] {g : Finset ι → γ}
    (hg : ExchangeMonotone g x) {T A : Finset ι} (hT : #T = #A)
    (hTx : ∀ i ∈ T \ A, ∀ j ∈ A \ T, x i ≤ x j) : g T ≤ g A := by
  -- Exchange, one at a time, a member of `A \ T` for a member of `T \ A` with a smaller value;
  -- the comparison of the values holds for the new set, whose differences with `T` are smaller.
  refine induction_on_exchange (p := fun A ↦ (∀ i ∈ T \ A, ∀ j ∈ A \ T, x i ≤ x j) → g T ≤ g A)
    (fun _ ↦ le_rfl) (fun A i j _ hi hiT hjT hjA ih hTx ↦ ?_) A hT.symm hTx
  calc g T ≤ g (insert j (A.erase i)) := ih fun a ha b hb ↦ hTx a (by grind) b (by grind)
    _ ≤ g (insert i (A.erase i)) := hg (fun h ↦ hjA (mem_of_mem_erase h)) (notMem_erase i A)
        (hTx j (mem_sdiff.2 ⟨hjT, hjA⟩) i (mem_sdiff.2 ⟨hi, hiT⟩))
    _ = g A := by rw [insert_erase hi]

end ExchangeMonotone

end Finset
