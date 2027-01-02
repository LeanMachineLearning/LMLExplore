/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Algebra.BigOperators.Perm
public import LMLExplore.Basic.ENNReal.Inv
public import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Sums and products of extended nonnegative reals

## Main statements

* `ENNReal.ofReal_sum_mul_toReal`: a weighted sum `∑ x ∈ s, f x * (g x).toReal` of finite
  extended nonnegative reals `g x` with nonnegative real weights `f x`, mapped back to `ℝ≥0∞`, is
  `∑ x ∈ s, ENNReal.ofReal (f x) * g x`. It moves a real convex combination of finite
  divergences, such as a mixture of the divergence vectors of finitely many models, to `ℝ≥0∞`.
* `ENNReal.sum_perm_apply_div_card`: the average of `w (σ j)` over all permutations `σ` of a
  finite type is the average `(∑ i, w i) / K` of the `w i`, as `Equiv.Perm.sum_apply_div_card`
  says in a semifield of characteristic zero.
* `ENNReal.ofReal_sum_mul_add`: an affine form `∑ x ∈ s, f x * g x + c` with nonnegative real
  coefficients, evaluated at a point with nonnegative real coordinates and mapped to `ℝ≥0∞`, is
  the same affine form of the images in `ℝ≥0∞`.
* `ENNReal.ofReal_sum_add_sum_ofReal_neg`: finitely many reals with a nonnegative sum have positive
  parts adding up to that sum plus their negative parts.
* `ENNReal.mul_iInf_sum_mul_le_iInf_sum_mul`: an infimum `⨅ i ∈ S, ∑ a, w a * k i a` of weighted
  sums is monotone and positively homogeneous in the weights `w`.
* `ENNReal.prod_sub_prod_le_pow_mul_sum_sub`: for `a i ≤ C`,
  `∏ i ∈ s, a i - ∏ i ∈ s, b i ≤ C ^ (#s - 1) * ∑ i ∈ s, (a i - b i)`. For `a = 1` and `C = 1`, this
  is the union bound `1 - ∏ i ∈ s, b i ≤ ∑ i ∈ s, (1 - b i)` for independent events of probabilities
  `1 - b i`.
* `ENNReal.prod_add_add_one_le`: `∏ i ∈ s, (u i + v i) + 1 ≤ ∏ i ∈ s, u i + ∏ i ∈ s, (1 + v i)` for
  `u i ≤ 1`: adding the `v i` to the factors increases the product most at `u = 1`.
* `ENNReal.sum_Ico_div_mul_add_one_add_div`: for `m ≤ n`, the sum of the gaps
  `a / (j * (j + 1))` between the quotients `a / j` for `m ≤ j < n` telescopes:
  `∑ j ∈ Ico m n, a / (j * (j + 1)) + a / n = a / m`.
* `ENNReal.finsetSum_iSup_eq_iSup_pi`: a finite sum of suprema, each over its own index type, is
  the supremum of the sums over the choices of one index for each term.
* `ENNReal.sum_div_card_le_sum_div_card_of_forall_le`,
  `ENNReal.sum_div_card_le_sum_div_card_of_forall_ge`: enlarging a finite set by elements whose
  values are at least the mean `(∑ i ∈ s, f i) / #s` does not decrease the mean, and enlarging it
  by elements whose values are at most the mean does not increase it.
* `ENNReal.exists_lt_le_div_and_add_le`: a nondecreasing sequence of `N` terms with sum at most `K`
  has an index `i < J` at which it is at most `K / L` and increases by at most `m * K / (J * L)` in
  the next `m` steps, if `J + m + L ≤ N` with `J` and `L` positive.

## Implementation notes

`prod_add_add_one_le` is adapted from the lemma of the same name for real numbers in
`EValuesResearch/ForLMLExplore/MeasureTheory/Integral/PiGeometricMixture.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.
-/

public section

open scoped ENNReal NNReal

namespace ENNReal

/-- A sum `∑ x ∈ s, f x * (g x).toReal` of finite extended nonnegative reals `g x` with
nonnegative weights `f x`, mapped back to `ℝ≥0∞`, is `∑ x ∈ s, ENNReal.ofReal (f x) * g x`. -/
lemma ofReal_sum_mul_toReal {ι : Type*} {s : Finset ι} {f : ι → ℝ} {g : ι → ℝ≥0∞}
    (hf : ∀ x ∈ s, 0 ≤ f x) (hg : ∀ x ∈ s, g x ≠ ∞) :
    ENNReal.ofReal (∑ x ∈ s, f x * (g x).toReal) = ∑ x ∈ s, ENNReal.ofReal (f x) * g x := by
  rw [ofReal_sum_of_nonneg fun x hx ↦ mul_nonneg (hf x hx) toReal_nonneg]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [ofReal_mul (hf x hx), ofReal_toReal (hg x hx)]

/-- **Averaging over all permutations** in `ℝ≥0∞`: the average of `w (σ j)` over the
permutations `σ` is the average `(∑ i, w i) / K` of the `w i`, for `K` the cardinality of `ι`. -/
theorem sum_perm_apply_div_card {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℝ≥0∞) (j : ι) :
    (∑ σ : Equiv.Perm ι, w (σ j)) / Fintype.card (Equiv.Perm ι) = (∑ i, w i) / Fintype.card ι := by
  have hK : (Fintype.card ι : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (@Fintype.card_ne_zero ι _ ⟨j⟩)
  rw [ENNReal.div_eq_div_iff hK (by simp) (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (by simp)]
  simpa [nsmul_eq_mul] using Equiv.Perm.card_nsmul_sum_apply w j

/-- An affine form `∑ x ∈ s, f x * g x + c` with nonnegative real coefficients `f x`, `c`,
evaluated at a point with nonnegative real coordinates `g x`, commutes with `ENNReal.ofReal`. -/
lemma ofReal_sum_mul_add {ι : Type*} {s : Finset ι} {f g : ι → ℝ} {c : ℝ}
    (hf : ∀ x ∈ s, 0 ≤ f x) (hg : ∀ x ∈ s, 0 ≤ g x) (hc : 0 ≤ c) :
    ENNReal.ofReal (∑ x ∈ s, f x * g x + c) =
      ∑ x ∈ s, ENNReal.ofReal (f x) * ENNReal.ofReal (g x) + ENNReal.ofReal c := by
  have h : ∀ x ∈ s, 0 ≤ f x * g x := fun x hx ↦ mul_nonneg (hf x hx) (hg x hx)
  rw [ofReal_add (Finset.sum_nonneg h) hc, ofReal_sum_of_nonneg h]
  refine congrArg (· + _) (Finset.sum_congr rfl fun x hx ↦ ?_)
  rw [ofReal_mul (hf x hx)]

/-- Finitely many reals `f i` with a nonnegative sum have positive parts adding up to that sum
plus their negative parts: `(∑ i ∈ s, f i) + ∑ i ∈ s, (f i)⁻ = ∑ i ∈ s, (f i)⁺` in `ℝ≥0∞`. -/
lemma ofReal_sum_add_sum_ofReal_neg {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hf : 0 ≤ ∑ i ∈ s, f i) :
    ENNReal.ofReal (∑ i ∈ s, f i) + ∑ i ∈ s, ENNReal.ofReal (-f i) =
      ∑ i ∈ s, ENNReal.ofReal (f i) := by
  have hA : ∑ i ∈ s, ENNReal.ofReal (f i) ≠ ∞ := sum_ne_top.2 fun _ _ ↦ ofReal_ne_top
  have hC : ∑ i ∈ s, ENNReal.ofReal (-f i) ≠ ∞ := sum_ne_top.2 fun _ _ ↦ ofReal_ne_top
  rw [← ofReal_toReal hC, ← ofReal_add hf toReal_nonneg, ← ofReal_toReal hA,
    toReal_sum fun _ _ ↦ ofReal_ne_top, toReal_sum fun _ _ ↦ ofReal_ne_top,
    ← Finset.sum_add_distrib]
  refine congrArg ENNReal.ofReal (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [toReal_ofReal', toReal_ofReal']
  linarith [max_zero_sub_max_neg_zero_eq_self (f i)]

/-- A bound `⨅ i ∈ S, ∑ a, w a * k i a` that is an infimum of weighted sums is monotone and
positively homogeneous in the weights: if `c * w a ≤ r a` for all `a`, then `c` times the bound at
`w` is at most the bound at `r`. -/
lemma mul_iInf_sum_mul_le_iInf_sum_mul {ι α : Type*} [Fintype α] {S : Set ι}
    {k : ι → α → ℝ≥0∞} {c : ℝ≥0∞} {w r : α → ℝ≥0∞} (h : ∀ a, c * w a ≤ r a) :
    c * ⨅ i ∈ S, ∑ a, w a * k i a ≤ ⨅ i ∈ S, ∑ a, r a * k i a := by
  refine le_iInf₂ fun i hi ↦ (mul_le_mul_right (iInf₂_le i hi) _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  rw [← mul_assoc]
  exact mul_le_mul_left (h a) _

/-- **Telescoping bound for the decrease of a product.** If `a i ≤ C` for every `i ∈ s`, replacing
the factors `a i` by `b i` decreases the product by at most `C ^ (#s - 1)` times the sum of the
decreases of the factors: `∏ i ∈ s, a i - ∏ i ∈ s, b i ≤ C ^ (#s - 1) * ∑ i ∈ s, (a i - b i)`.
Nothing is assumed on the `b i`. -/
lemma prod_sub_prod_le_pow_mul_sum_sub {ι : Type*} (s : Finset ι) {a b : ι → ℝ≥0∞} {C : ℝ≥0∞}
    (ha : ∀ i ∈ s, a i ≤ C) :
    ∏ i ∈ s, a i - ∏ i ∈ s, b i ≤ C ^ (s.card - 1) * ∑ i ∈ s, (a i - b i) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  induction hs using Finset.Nonempty.cons_induction with
  | singleton j => simp
  | cons j s hj hs ih =>
    simp only [Finset.mem_cons, forall_eq_or_imp] at ha
    have hprod : ∏ i ∈ s, a i ≤ C ^ s.card := Finset.prod_le_pow_card s a C ha.2
    have hpow : C ^ s.card = C * C ^ (s.card - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hs.card_pos]
    rw [Finset.prod_cons, Finset.prod_cons, Finset.sum_cons, Finset.card_cons, Nat.add_sub_cancel,
      tsub_le_iff_right]
    -- compare through `min (a j) (b j) * ∏ i ∈ s, a i`
    calc a j * ∏ i ∈ s, a i
    _ = (a j - b j) * ∏ i ∈ s, a i + min (a j) (b j) * ∏ i ∈ s, a i := by
      rw [← add_mul, tsub_add_min]
    _ ≤ (a j - b j) * C ^ s.card +
        min (a j) (b j) * (C ^ (s.card - 1) * ∑ i ∈ s, (a i - b i) + ∏ i ∈ s, b i) := by
      gcongr
      exact tsub_le_iff_right.1 (ih ha.2)
    _ ≤ (a j - b j) * C ^ s.card + (C * (C ^ (s.card - 1) * ∑ i ∈ s, (a i - b i)) +
        b j * ∏ i ∈ s, b i) := by
      rw [mul_add]
      gcongr
      exacts [(min_le_left _ _).trans ha.1, min_le_right _ _]
    _ = C ^ s.card * (a j - b j + ∑ i ∈ s, (a i - b i)) + b j * ∏ i ∈ s, b i := by
      rw [hpow]
      ring

/-- For numbers `u i ≤ 1`, the increase of the product `∏ i ∈ s, u i` when numbers `v i` are added
to its factors is largest at `u = 1`:
`∏ i ∈ s, (u i + v i) + 1 ≤ ∏ i ∈ s, u i + ∏ i ∈ s, (1 + v i)`. -/
lemma prod_add_add_one_le {ι : Type*} (s : Finset ι) {u v : ι → ℝ≥0∞}
    (hu : ∀ i ∈ s, u i ≤ 1) :
    ∏ i ∈ s, (u i + v i) + 1 ≤ ∏ i ∈ s, u i + ∏ i ∈ s, (1 + v i) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have hs (i : ι) (hi : i ∈ s) : i ∈ Finset.cons a s ha := Finset.mem_cons_of_mem hi
    have h := ih fun i hi ↦ hu i (hs i hi)
    have hU : ∏ i ∈ s, u i ≤ 1 := Finset.prod_le_one fun i hi ↦ hu i (hs i hi)
    have hW : 1 ≤ ∏ i ∈ s, (1 + v i) := Finset.one_le_prod fun i _ ↦ le_self_add
    rw [Finset.prod_cons, Finset.prod_cons, Finset.prod_cons]
    obtain ⟨a', ha'⟩ := exists_add_of_le (hu a (Finset.mem_cons_self a s))
    rcases eq_or_ne (v a) ∞ with hv | hv
    · have htop : (1 + v a) * ∏ i ∈ s, (1 + v i) = ∞ := by
        rw [hv, add_top, ENNReal.top_mul (zero_lt_one.trans_le hW).ne']
      rw [htop, add_top]
      exact le_top
    refine (ENNReal.add_le_add_iff_right hv).1 ?_
    calc (u a + v a) * ∏ i ∈ s, (u i + v i) + 1 + v a
    _ = (u a + v a) * ∏ i ∈ s, (u i + v i) + (u a + a') + v a := by rw [← ha']
    _ = (u a + v a) * (∏ i ∈ s, (u i + v i) + 1) + a' * 1 := by ring
    _ ≤ (u a + v a) * (∏ i ∈ s, u i + ∏ i ∈ s, (1 + v i)) + a' * ∏ i ∈ s, (1 + v i) := by gcongr
    _ = u a * ∏ i ∈ s, u i + (u a + a' + v a) * ∏ i ∈ s, (1 + v i) + v a * ∏ i ∈ s, u i := by ring
    _ ≤ _ := by
      rw [← ha']
      gcongr
      exact mul_le_of_le_one_right' hU

/-- For `m ≤ n`, the gaps `a / (j * (j + 1))` between the quotients `a / j` for `m ≤ j < n`
telescope: `∑ j ∈ Ico m n, a / (j * (j + 1)) + a / n = a / m`. -/
lemma sum_Ico_div_mul_add_one_add_div (a : ℝ≥0∞) {m n : ℕ} (hmn : m ≤ n) :
    ∑ j ∈ Finset.Ico m n, a / (j * (j + 1)) + a / n = a / m := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    rw [Finset.sum_Ico_succ_top hmn, add_assoc, Nat.cast_add_one,
      div_mul_add_one_add_div_add_one, ih]

/-- A finite sum of suprema, each over its own nonempty index type `κ i`, is the supremum of the
sums `∑ i ∈ s, f i (g i)` over the choices `g` of one index for each term. -/
lemma finsetSum_iSup_eq_iSup_pi {ι : Type*} {κ : ι → Type*} [∀ i, Nonempty (κ i)]
    (s : Finset ι) (f : (i : ι) → κ i → ℝ≥0∞) :
    ∑ i ∈ s, ⨆ j, f i j = ⨆ g : (i : ι) → κ i, ∑ i ∈ s, f i (g i) := by
  classical
  have h (i : ι) : ⨆ j, f i j = ⨆ g : (i : ι) → κ i, f i (g i) :=
    ((Function.surjective_eval i).iSup_comp (f i)).symm
  simp_rw [h]
  -- the family of choices is directed: take the larger term of two choices at each index
  refine finsetSum_iSup fun g₁ g₂ ↦
    ⟨fun i ↦ if f i (g₁ i) ≤ f i (g₂ i) then g₂ i else g₁ i, fun i ↦ ?_⟩
  dsimp only
  split_ifs with h
  · exact ⟨h, le_rfl⟩
  · exact ⟨le_rfl, (not_le.1 h).le⟩

/-- Adding to a finite set `s` elements whose values are at least the mean of `f` over `s` does not
decrease the mean: `(∑ i ∈ s, f i) / #s ≤ (∑ i ∈ t, f i) / #t`. -/
lemma sum_div_card_le_sum_div_card_of_forall_le {ι : Type*} {s t : Finset ι} {f : ι → ℝ≥0∞}
    (hst : s ⊆ t) (h : ∀ j ∈ t, j ∉ s → (∑ i ∈ s, f i) / s.card ≤ f j) :
    (∑ i ∈ s, f i) / s.card ≤ (∑ i ∈ t, f i) / t.card := by
  classical
  rcases t.eq_empty_or_nonempty with rfl | ht
  · simp [Finset.subset_empty.1 hst]
  rw [ENNReal.le_div_iff_mul_le (by simp [ht.ne_empty]) (by simp),
    ← Finset.card_sdiff_add_card_eq_card hst, ← Finset.sum_sdiff hst, Nat.cast_add, mul_add]
  refine add_le_add ?_ (mul_le_of_le_div le_rfl)
  rw [mul_comm, ← nsmul_eq_mul]
  exact Finset.card_nsmul_le_sum _ _ _ fun j hj ↦
    h j (Finset.mem_sdiff.1 hj).1 (Finset.mem_sdiff.1 hj).2

/-- Adding to a finite set `s` elements whose values are at most the mean of `f` over `s` does not
increase the mean: `(∑ i ∈ t, f i) / #t ≤ (∑ i ∈ s, f i) / #s`. -/
lemma sum_div_card_le_sum_div_card_of_forall_ge {ι : Type*} {s t : Finset ι} {f : ι → ℝ≥0∞}
    (hst : s ⊆ t) (h : ∀ j ∈ t, j ∉ s → f j ≤ (∑ i ∈ s, f i) / s.card) :
    (∑ i ∈ t, f i) / t.card ≤ (∑ i ∈ s, f i) / s.card := by
  classical
  refine div_le_of_le_mul ?_
  rw [← Finset.card_sdiff_add_card_eq_card hst, ← Finset.sum_sdiff hst, Nat.cast_add, mul_add]
  refine add_le_add ?_ (ENNReal.div_mul_cancel' (by simp +contextual) (by simp)).ge
  rw [mul_comm, ← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun j hj ↦
    h j (Finset.mem_sdiff.1 hj).1 (Finset.mem_sdiff.1 hj).2

/-- **An index after which a monotone sequence stays almost constant.** Let `w` be nondecreasing on
the indices less than `N`, with `∑ j ∈ range N, w j ≤ K`. If `J + m + L ≤ N` with `J` and `L`
positive, there is an index `i < J` at which `w i ≤ K / L`, and at which `w` increases by at most
`m * K / (J * L)` in the next `m` steps. -/
lemma exists_lt_le_div_and_add_le {w : ℕ → ℝ≥0∞} {N J m L : ℕ} (hw : MonotoneOn w (Set.Iio N))
    {K : ℝ≥0∞} (hK : ∑ j ∈ Finset.range N, w j ≤ K) (hN : J + m + L ≤ N) (hJ : J ≠ 0)
    (hL : L ≠ 0) :
    ∃ i < J, w i ≤ K / L ∧ w (i + m) ≤ w i + m * (K / (J * L)) := by
  -- each of the first `J + m` terms is at most each of the last `L` terms
  have hle {j : ℕ} (hj : j < J + m) : w j ≤ K / L := by
    rw [ENNReal.le_div_iff_mul_le (by simp [hL]) (by simp), mul_comm]
    calc (L : ℝ≥0∞) * w j = ∑ _k ∈ Finset.Ico (N - L) N, w j := by
          rw [Finset.sum_const, Nat.card_Ico, Nat.sub_sub_self (by lia), nsmul_eq_mul]
    _ ≤ ∑ k ∈ Finset.Ico (N - L) N, w k := Finset.sum_le_sum fun k hk ↦ by
          rw [Finset.mem_Ico] at hk
          exact hw (Set.mem_Iio.2 (by lia)) (Set.mem_Iio.2 hk.2) (by lia)
    _ ≤ ∑ k ∈ Finset.range N, w k := Finset.sum_le_sum_of_subset fun k hk ↦ by simp_all
    _ ≤ K := hK
  by_contra! h
  have hlt : ∑ i ∈ Finset.range J, (w i + m * (K / (J * L))) <
      ∑ i ∈ Finset.range J, w (i + m) :=
    ENNReal.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.2 hJ) fun i hi ↦
      h i (Finset.mem_range.1 hi) (hle (by grind))
  refine hlt.not_ge ?_
  -- the sum of the increments over the first `J` indices telescopes
  calc ∑ i ∈ Finset.range J, w (i + m)
      ≤ ∑ i ∈ Finset.range m, w i + ∑ i ∈ Finset.range J, w (m + i) := by
        simp_rw [add_comm _ m]; exact le_add_self
  _ = ∑ i ∈ Finset.range J, w i + ∑ i ∈ Finset.range m, w (J + i) := by
        rw [← Finset.sum_range_add, ← Finset.sum_range_add, add_comm]
  _ ≤ ∑ i ∈ Finset.range J, w i + ∑ _i ∈ Finset.range m, K / L := by
        gcongr with i hi
        exact hle (by grind)
  _ = ∑ i ∈ Finset.range J, (w i + m * (K / (J * L))) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, Finset.card_range,
          Finset.card_range]
        rw [nsmul_eq_mul, nsmul_eq_mul, mul_left_comm, ← mul_div_assoc (J : ℝ≥0∞) K,
          ENNReal.mul_div_mul_left _ _ (by simpa using hJ) (natCast_ne_top J)]

end ENNReal
