/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Indicator
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Group.Indicator
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.ENNReal.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finsupp.Order
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.Instances.Real.Lemmas
import LMLExplore.Basic.ENNReal.BigOperators
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Finset.CastCard
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# The probability simplex

The probability simplex `simplex α` of a finite type `α` is the set of vectors `w : α → ℝ` with
nonnegative entries summing to `1`: the probability distributions on `α`, as allocations of samples
to arms, mixed strategies, or weights of an online learner.

It is stated directly on `α → ℝ`, with the topology and the order of that space: Mathlib's set
`stdSimplex` is deprecated, and its replacement `Convexity.StdSimplex` is a type of finitely
supported distributions, not a subset of `α → ℝ`.

## Main definitions

* `LMLExplore.simplex α`: the vectors `w : α → ℝ` with nonnegative entries summing to `1`.
* `LMLExplore.truncatedSimplex α c`: the vectors of the simplex with entries at least `c`.

## Main statements

* `LMLExplore.mem_simplex_iff`: membership in the simplex.
* `LMLExplore.add_eq_one_of_mem_simplex`: on a type with two elements `a` and `b`, the entries of
  a vector of the simplex satisfy `w a + w b = 1`.
* `LMLExplore.sum_toNNReal_eq_one_of_mem_simplex`: the entries of a vector of the simplex sum to
  `1` in `ℝ≥0`.
* `LMLExplore.simplex_subset_nonneg`: the simplex consists of nonnegative vectors.
* `LMLExplore.single_mem_simplex`: the vertices `Pi.single a 1` lie in the simplex.
* `LMLExplore.eq_single_of_mem_simplex`: a vector of the simplex with an entry equal to `1` is a
  vertex.
* `LMLExplore.not_convex_image_single`: a set of vertices with two distinct elements is not
  convex.
* `LMLExplore.uniform_mem_simplex`: the uniform distribution lies in the simplex.
* `LMLExplore.inv_iInf_ofReal_uniform`: the inverse of the smallest entry of the uniform
  distribution is the number of elements.
* `LMLExplore.simplex_nonempty`: the simplex of a nonempty type is nonempty.
* `LMLExplore.eq_one_of_mem_simplex`: on a type with at most one element, the simplex is the
  single point `fun _ ↦ 1`.
* `LMLExplore.exists_lt_of_mem_simplex_of_ne`: two distinct vectors `v` and `w` of the simplex have
  an entry with `v a < w a`.
* `LMLExplore.convex_simplex`: the simplex is convex.
* `LMLExplore.convex_truncatedSimplex`, `LMLExplore.isCompact_truncatedSimplex`: the truncated
  simplex is convex and compact.
* `LMLExplore.uniform_mem_truncatedSimplex`: the uniform distribution lies in the truncated simplex
  of every level `c ≤ (card α)⁻¹`.
* `LMLExplore.one_sub_smul_add_smul_uniform_mem_truncatedSimplex`: for `γ ∈ [0, 1]`, mixing a
  vector of the simplex with the uniform distribution with weight `γ` gives a vector of the
  truncated simplex of level `γ / card α`.
* `LMLExplore.infDist_truncatedSimplex_le`: for `c ∈ [0, 1 / k]`, with `k` the cardinality of `α`,
  the sup distance of a vector of the simplex to the truncated simplex of level `c` is at most
  `(k - 1) c`, and `LMLExplore.abs_sub_le_of_infDist_truncatedSimplex_eq_dist`: so is the distance
  between the entries of the vector and those of any of its projections.
* `LMLExplore.sum_ofReal_mul_le_iSup`: an average `∑ a, w a * x a` of extended nonnegative reals
  with weights `w` of the simplex is at most their supremum.
* `LMLExplore.sum_mul_toReal_sub_one_nonpos_of_sum_ofReal_mul_le_one`: the real form of a mean
  at most `1`: for values `e a` in `ℝ≥0∞` and weights `w` of the simplex, if
  `∑ a, ENNReal.ofReal (w a) * e a ≤ 1`, then `∑ a, w a * ((e a).toReal - 1) ≤ 0`, and
  `LMLExplore.sum_ofReal_mul_le_one_of_sum_mul_toReal_sub_one_nonpos`: the converse for finite
  values.
* `LMLExplore.le_sum_mul_of_mem_simplex`: an average `∑ a, w a * c a` with weights `w` of the
  simplex supported on the maximizers of `c` is at least every value of `c`.
* `LMLExplore.smul_sub_single_mem_simplex`: removing a mass `s < 1` from an entry of a vector of
  the simplex and rescaling by `(1 - s)⁻¹` stays in the simplex.
* `LMLExplore.sub_single_add_indicator_mem_simplex`: moving a mass `s ≤ w b` from an entry of a
  vector of the simplex to the entries of a nonempty finset, in equal parts, stays in the simplex.
* `LMLExplore.exists_mem_simplex_apply_eq_and_smul_le`: a vector of the simplex with a prescribed
  entry `v_a = β` dominating a multiple `c w` of a vector of the simplex.
* `LMLExplore.exists_mem_simplex_lt`: on a nonempty type, a nonnegative vector with sum smaller
  than `1` is smaller in every entry than a vector of the simplex.
* `LMLExplore.isCompact_simplex`: the simplex is compact.
* `LMLExplore.exists_mul_le_inv_sum_inv`, `LMLExplore.eq_inv_div_sum_inv_of_le_mul`: for positive
  weights `c`, every vector `w` of the simplex has an entry with
  `w a c a ≤ (∑ b, (c b)⁻¹)⁻¹`, and the vector proportional to `c⁻¹`
  (`LMLExplore.inv_div_sum_inv_mem_simplex`) is the only one with `w a c a` at least this value
  for all `a`: it is the unique maximizer of `w ↦ min_a w a c a` on the simplex.
* `LMLExplore.le_dotProduct_of_mem_simplex`, `LMLExplore.dotProduct_le_of_mem_simplex`: an average
  `w ⬝ᵥ c` with weights `w` of the simplex is at least every lower bound and at most every upper
  bound of the values `c`.
* `LMLExplore.forall_mem_simplex_dotProduct_le_iff`,
  `LMLExplore.forall_mem_simplex_le_dotProduct_iff`: a bound on the averages `w ⬝ᵥ v` over the
  simplex is a bound on the entries of `v`.
* `LMLExplore.one_le_card_mul_of_mem_simplex`: a largest entry of a vector of the simplex is at
  least `1 / k`, with `k` the cardinality of `α`.
* `LMLExplore.abs_one_sub_card_mul_le_of_mem_simplex`: `|1 - k w a| ≤ k - 1` for every entry of a
  vector `w` of the simplex, with `k` the cardinality of `α`.
* `LMLExplore.one_le_card_sub_one_mul_of_mem_simplex`: for a vector of the simplex vanishing at
  `b`, a largest entry among those off `b` is at least `1 / (k - 1)`.
* `LMLExplore.le_sum_ceil_mul_of_mem_simplex`, `LMLExplore.sum_ceil_mul_le_of_mem_simplex`: for
  a vector `w` of the simplex, the rounded-up allocation `⌈m w⌉` of `m` samples has between `m`
  and `m + k` samples in total, with `k` the cardinality of `α`.
* `LMLExplore.sq_dotProduct_le_dotProduct_sq_of_mem_simplex`: Jensen's inequality for the square,
  `(w ⬝ᵥ v) ^ 2 ≤ w ⬝ᵥ v ^ 2` for every vector `w` of the simplex.
* `LMLExplore.dotProduct_mem_Icc_of_mem_simplex`: an average `w ⬝ᵥ v` of values in `[m, M]`
  with weights `w` of the simplex lies in `[m, M]`.
* `LMLExplore.dotProduct_self_le_one_of_mem_simplex`: `w ⬝ᵥ w ≤ 1` for every vector `w` of the
  simplex.
* `LMLExplore.sum_sqrt_mul_one_sub_le_sqrt`: `∑ a, √(w a) * (1 - w a) ≤ √(k - 1)` for every
  vector `w` of the simplex, with `k` the cardinality of `α`.
* `LMLExplore.sum_sqrt_le_sqrt_card`: `∑ a, √(w a) ≤ √k` for every vector `w` of the simplex.
* `LMLExplore.sum_sqrt_sub_one_le_sum_erase`,
  `LMLExplore.sum_sqrt_mul_one_sub_le_two_mul_sum_erase`: for every vector `w` of the simplex and
  every entry `b`, `∑ a, √(w a) - 1` and `∑ a, √(w a) * (1 - w a) / 2` are at most
  `∑ a ≠ b, √(w a)`, which vanishes at the vertex of `b`.
* `LMLExplore.sum_inv_pos`: for positive weights `c` on a nonempty type, `0 < ∑ b, (c b)⁻¹`.
* `LMLExplore.iInf_ofReal_inv_div_sum_inv_mul`: at the vector proportional to `c⁻¹`, the smallest
  weighted entry `min_a w a c a` is `(∑ b, (c b)⁻¹)⁻¹`.
* `LMLExplore.iSup_simplex_iInf_ofReal_mul`: for positive weights `c`,
  `sup_{w ∈ Δ} min_a w a c a = (∑ a, (c a)⁻¹)⁻¹`, in `ℝ≥0∞`.
* `LMLExplore.iSup_iInf_mul_ofReal_le_inv_sum_inv`: for weights `c ∈ [0, ∞]` on a finite set `s`
  of coordinates, `sup_{w ∈ Δ} min_{j ∈ s} c j w j ≤ (∑_{j ∈ s} (c j)⁻¹)⁻¹`, in `ℝ≥0∞`.
* `LMLExplore.iSup_iInf_mul_ofReal_eq_inv_sum_inv`: the equality in this bound, on a nonempty
  type.
* `LMLExplore.abs_div_sum_abs_mem_simplex`, `LMLExplore.sq_sum_abs_lt_sum_sq_div`: for a nonzero
  vector `u`, the vector `|u| / ‖u‖₁` lies in the simplex, and it is the unique minimizer of
  `w ↦ ∑ a, u a² / w a` on the vectors of the simplex that are positive where `u` does not
  vanish, with minimum `‖u‖₁²`.
* `LMLExplore.exists_mem_simplex_eq_smul_toNNReal`: a nonzero vector of nonnegative reals is a
  nonzero multiple of a vector of the simplex.
* `LMLExplore.iSup_simplex_ofReal_dotProduct`: the supremum of `w ↦ w ⬝ᵥ y` over the simplex is
  the supremum of the entries of `y`, in `ℝ≥0∞`.
* `LMLExplore.iSup_simplex_iInf_sum_ofReal_mul_sep_ne_top`: for costs `k i a` in `ℝ≥0∞`, removing
  from a set `T` the elements `i` with an infinite cost `k i a` does not change
  `sup_{w ∈ Δ} inf_{i ∈ T} ∑ a, w a * k i a`.
* `LMLExplore.convex_setOf_nonneg_support_subset_sum_eq_one`: the finitely supported probability
  weights with support in a set form a convex set.
* `LMLExplore.convex_setOf_mem_simplex_apply_eq`, `LMLExplore.isCompact_setOf_mem_simplex_apply_eq`:
  the vectors of the simplex with a prescribed entry `w a = β` form a convex compact set.
* `LMLExplore.exists_rat_mem_simplex_mul_le`: every vector `w` of the simplex is, up to a factor
  `t < 1`, below a vector of the simplex with rational entries.
* `LMLExplore.norm_eq_one_of_ofLp_mem_simplex`, `LMLExplore.norm_sub_le_two_of_ofLp_mem_simplex`:
  in `PiLp 1 (fun _ : α ↦ ℝ)`, the vectors of the simplex have norm `1`, and two of them are at
  distance at most `2`.
-/

public section

namespace LMLExplore

variable {α : Type*} [Fintype α]

variable (α) in
/-- The probability simplex of `α`: vectors `w : α → ℝ` with nonnegative entries summing to `1`. -/
def simplex : Set (α → ℝ) := {w | (∀ a, 0 ≤ w a) ∧ ∑ a, w a = 1}

@[simp]
lemma mem_simplex_iff {w : α → ℝ} : w ∈ simplex α ↔ (∀ a, 0 ≤ w a) ∧ ∑ a, w a = 1 := Iff.rfl

/-- On a type whose only elements are `a ≠ b`, the entries of a vector `w` of the simplex satisfy
`w a + w b = 1`. -/
lemma add_eq_one_of_mem_simplex {w : α → ℝ} {a b : α} (hab : a ≠ b) (h : ∀ c, c = a ∨ c = b)
    (hw : w ∈ simplex α) : w a + w b = 1 :=
  Fintype.sum_eq_add (f := w) a b hab (fun c hc ↦ absurd (h c) (not_or.2 hc)) ▸ hw.2

/-- The entries of a vector of the simplex, as nonnegative reals, sum to `1`. -/
lemma sum_toNNReal_eq_one_of_mem_simplex {w : α → ℝ} (hw : w ∈ simplex α) :
    ∑ a, (w a).toNNReal = 1 := by
  rw [← Real.toNNReal_sum_of_nonneg fun a _ ↦ hw.1 a, hw.2, Real.toNNReal_one]

lemma simplex_subset_nonneg : simplex α ⊆ Set.Ici 0 := fun _ hw ↦ hw.1

/-- The vertex `Pi.single a 1` of the simplex: the distribution concentrated on `a`. -/
lemma single_mem_simplex [DecidableEq α] (a : α) : Pi.single a 1 ∈ simplex α :=
  ⟨fun b ↦ by by_cases h : b = a <;> simp [h], by simp⟩

variable (α) in
/-- The uniform distribution `fun _ ↦ (card α)⁻¹` on a nonempty type lies in the simplex. -/
lemma uniform_mem_simplex [Nonempty α] : (fun _ ↦ (Fintype.card α : ℝ)⁻¹) ∈ simplex α :=
  ⟨fun _ ↦ by positivity, by simp⟩

variable (α) in
/-- The inverse of the smallest entry `(card α)⁻¹` of the uniform distribution, in `ℝ≥0∞`, is the
number `card α` of elements. -/
lemma inv_iInf_ofReal_uniform [Nonempty α] :
    (⨅ _ : α, ENNReal.ofReal (Fintype.card α : ℝ)⁻¹)⁻¹ = Fintype.card α := by
  rw [iInf_const, ENNReal.ofReal_inv_of_pos (by exact_mod_cast Fintype.card_pos),
    ENNReal.ofReal_natCast, inv_inv]

variable (α) in
lemma simplex_nonempty [Nonempty α] : (simplex α).Nonempty :=
  ⟨_, uniform_mem_simplex α⟩

variable (α) in
lemma convex_simplex : Convex ℝ (simplex α) := by
  intro w hw v hv a b ha hb hab
  refine ⟨fun x ↦ ?_, ?_⟩
  · simpa using add_nonneg (mul_nonneg ha (hw.1 x)) (mul_nonneg hb (hv.1 x))
  · simp [Finset.sum_add_distrib, ← Finset.mul_sum, hw.2, hv.2, hab]

variable (α) in
lemma isClosed_simplex : IsClosed (simplex α) := by
  have h : simplex α = (⋂ a, {w | 0 ≤ w a}) ∩ {w | ∑ a, w a = 1} := by ext; simp
  rw [h]
  exact (isClosed_iInter fun a ↦ isClosed_le continuous_const (continuous_apply a)).inter
    (isClosed_eq (by fun_prop) continuous_const)

/-- An average `∑ a, w a * x a` of extended nonnegative reals with weights `w` of the simplex is at
most their supremum. -/
lemma sum_ofReal_mul_le_iSup {w : α → ℝ} (hw : w ∈ simplex α) (x : α → ENNReal) :
    ∑ a, ENNReal.ofReal (w a) * x a ≤ ⨆ a, x a :=
  calc ∑ a, ENNReal.ofReal (w a) * x a ≤ ∑ a, ENNReal.ofReal (w a) * ⨆ b, x b :=
        Finset.sum_le_sum fun a _ ↦ by gcongr; exact le_iSup x a
    _ = ⨆ a, x a := by
        rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ hw.1 a, hw.2,
          ENNReal.ofReal_one, one_mul]

/-- The real form of a mean at most `1`: for weights `w` in the simplex and values `e a`,
if `∑ a, ENNReal.ofReal (w a) * e a ≤ 1`, then `∑ a, w a * ((e a).toReal - 1) ≤ 0`. -/
lemma sum_mul_toReal_sub_one_nonpos_of_sum_ofReal_mul_le_one {w : α → ℝ} {e : α → ENNReal}
    (hw : w ∈ simplex α) (h : ∑ a, ENNReal.ofReal (w a) * e a ≤ 1) :
    ∑ a, w a * ((e a).toReal - 1) ≤ 0 := by
  obtain ⟨hw0, hw1⟩ := mem_simplex_iff.1 hw
  have := ENNReal.toReal_mono ENNReal.one_ne_top h
  rw [ENNReal.toReal_sum fun a _ ↦ ne_top_of_le_ne_top ENNReal.one_ne_top
    ((Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ a)).trans h)] at this
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw0 _), ENNReal.toReal_one] at this
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hw1]
  linarith

/-- The converse of `sum_mul_toReal_sub_one_nonpos_of_sum_ofReal_mul_le_one` for finite values:
for weights `w` in the simplex and finite values `e a`, if `∑ a, w a * ((e a).toReal - 1) ≤ 0`,
then `∑ a, ENNReal.ofReal (w a) * e a ≤ 1`. -/
lemma sum_ofReal_mul_le_one_of_sum_mul_toReal_sub_one_nonpos {w : α → ℝ} {e : α → ENNReal}
    (hw : w ∈ simplex α) (he : ∀ a, e a ≠ ⊤) (h : ∑ a, w a * ((e a).toReal - 1) ≤ 0) :
    ∑ a, ENNReal.ofReal (w a) * e a ≤ 1 := by
  obtain ⟨hw0, hw1⟩ := mem_simplex_iff.1 hw
  have hmul (a : α) : ENNReal.ofReal (w a) * e a = ENNReal.ofReal (w a * (e a).toReal) := by
    rw [ENNReal.ofReal_mul (hw0 a), ENNReal.ofReal_toReal (he a)]
  simp_rw [hmul]
  rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ mul_nonneg (hw0 a) ENNReal.toReal_nonneg]
  refine ENNReal.ofReal_le_one.2 ?_
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hw1] at h
  linarith

/-- A vector of the simplex with an entry equal to `1` is the vertex `Pi.single a 1`. -/
lemma eq_single_of_mem_simplex [DecidableEq α] {w : α → ℝ} (hw : w ∈ simplex α) {a : α}
    (ha : w a = 1) : w = Pi.single a 1 := by
  have h0 : ∑ b ∈ Finset.univ.erase a, w b = 0 := by
    have hsum := (mem_simplex_iff.1 hw).2
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ha] at hsum
    linarith
  ext b
  by_cases hb : b = a
  · simp [hb, ha]
  · simp [hb, (Finset.sum_eq_zero_iff_of_nonneg fun c _ ↦ (mem_simplex_iff.1 hw).1 c).1 h0 b
      (Finset.mem_erase.2 ⟨hb, Finset.mem_univ b⟩)]

omit [Fintype α] in
/-- A set of vertices `Pi.single a 1` of the simplex containing two distinct vertices is not
convex: the midpoint of two distinct vertices is not a vertex. -/
lemma not_convex_image_single [DecidableEq α] {s : Set α} {a b : α} (ha : a ∈ s) (hb : b ∈ s)
    (hab : a ≠ b) : ¬ Convex ℝ ((fun c ↦ Pi.single c (1 : ℝ)) '' s) := by
  intro h
  obtain ⟨c, -, hc⟩ := h ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hca := congrFun hc a
  by_cases hac : a = c
  · subst hac
    simp [hab] at hca
  · simp [Ne.symm hac, hab] at hca

/-- The entries of a vector of the simplex lie in `[0, 1]`. -/
lemma simplex_subset_Icc : simplex α ⊆ Set.Icc 0 1 := by
  refine fun w hw ↦ ⟨hw.1, fun a ↦ ?_⟩
  simpa [hw.2] using Finset.single_le_sum (fun b _ ↦ hw.1 b) (Finset.mem_univ a)

/-- Removing a mass `s < 1` from an entry `w b ≥ s` of a vector `w` of the simplex and rescaling
by `(1 - s)⁻¹` gives a vector of the simplex. -/
lemma smul_sub_single_mem_simplex [DecidableEq α] {w : α → ℝ} (hw : w ∈ simplex α) {b : α}
    {s : ℝ} (hsb : s ≤ w b) (hs1 : s < 1) : (1 - s)⁻¹ • (w - Pi.single b s) ∈ simplex α := by
  refine ⟨fun c ↦ mul_nonneg (inv_nonneg.2 (sub_nonneg.2 hs1.le)) ?_, ?_⟩
  · by_cases hcb : c = b
    · subst hcb
      simpa using hsb
    · simpa [hcb] using hw.1 c
  · simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_pi_single', Finset.mem_univ, ite_true, hw.2]
    field_simp [(sub_pos.2 hs1).ne']

/-- Moving a mass `0 ≤ s ≤ w b` from the entry `b` of a vector `w` of the simplex to the entries
of a nonempty finset `R`, in equal parts `s / #R`, gives a vector of the simplex. -/
lemma sub_single_add_indicator_mem_simplex [DecidableEq α] {w : α → ℝ} (hw : w ∈ simplex α)
    {b : α} {s : ℝ} (hs0 : 0 ≤ s) (hsb : s ≤ w b) {R : Finset α} (hR : R.Nonempty) :
    w - Pi.single b s + (R : Set α).indicator (fun _ ↦ s / R.card) ∈ simplex α := by
  have hr : 0 ≤ s / R.card := div_nonneg hs0 (Nat.cast_nonneg _)
  refine ⟨fun c ↦ add_nonneg ?_ (Set.indicator_nonneg (fun _ _ ↦ hr) c), ?_⟩
  · by_cases hcb : c = b
    · subst hcb
      simpa using hsb
    · simpa [hcb] using hw.1 c
  · simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_pi_single', Finset.mem_univ, ite_true, hw.2,
      Finset.sum_indicator_subset _ R.subset_univ, Finset.sum_const, nsmul_eq_mul]
    field_simp [(Nat.cast_pos.2 hR.card_pos).ne' (α := ℝ)]
    ring

/-- Given a vector `w` of the simplex, an entry `a`, another entry `b ≠ a` and a scalar `c ≥ 0`
with `c w_a ≤ β` and `c (1 - w_a) ≤ 1 - β`, some vector `v` of the simplex has `v_a = β` and
dominates `c w` entrywise: it adds the missing mass `β - c w_a` to the entry `a` and the rest to
the entry `b`. -/
lemma exists_mem_simplex_apply_eq_and_smul_le {w : α → ℝ} (hw : w ∈ simplex α) {a b : α}
    (hab : b ≠ a) {c β : ℝ} (hc : 0 ≤ c) (hca : c * w a ≤ β) (hcb : c * (1 - w a) ≤ 1 - β) :
    ∃ v ∈ simplex α, v a = β ∧ c • w ≤ v := by
  classical
  have h₁ : 0 ≤ β - c * w a := sub_nonneg.2 hca
  have h₂ : 0 ≤ 1 - β - c * (1 - w a) := by linarith
  set v := c • w + Pi.single a (β - c * w a) + Pi.single b (1 - β - c * (1 - w a)) with hv
  have hle : c • w ≤ v := fun x ↦ by
    have h (y : α) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ (Pi.single y r : α → ℝ) x := by
      rw [Pi.single_apply]; split_ifs <;> simp [hr]
    simp only [hv, Pi.add_apply]
    linarith [h a h₁, h b h₂]
  refine ⟨v, ⟨fun x ↦ (mul_nonneg hc (hw.1 x)).trans (hle x), ?_⟩, ?_, hle⟩
  · simp only [hv, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hw.2, Finset.sum_pi_single', Finset.mem_univ, ite_true]
    ring
  · simp [hv, hab.symm]

/-- A nonnegative vector `v` with `∑ a, v a < 1`, on a nonempty type, is smaller in every entry than
a vector of the simplex. -/
lemma exists_mem_simplex_lt [Nonempty α] {v : α → ℝ} (hv : ∀ a, 0 ≤ v a) (h : ∑ a, v a < 1) :
    ∃ w ∈ simplex α, ∀ a, v a < w a := by
  -- the missing mass is shared equally between the entries
  have hε : 0 < (1 - ∑ a, v a) / Fintype.card α :=
    div_pos (sub_pos.2 h) (Nat.cast_pos.2 Fintype.card_pos)
  refine ⟨fun a ↦ v a + (1 - ∑ b, v b) / Fintype.card α,
    mem_simplex_iff.2 ⟨fun a ↦ add_nonneg (hv a) hε.le, ?_⟩, fun a ↦ lt_add_of_pos_right _ hε⟩
  simp [Finset.sum_add_distrib, mul_div_cancel₀]

variable (α) in
lemma isCompact_simplex : IsCompact (simplex α) :=
  isCompact_Icc.of_isClosed_subset (isClosed_simplex α) simplex_subset_Icc

/-- The finitely supported probability weights with support in a set `s`, the weights of the
elements of Mathlib's `Convexity.StdSimplex 𝕜 β` supported in `s`, form a convex set. -/
lemma convex_setOf_nonneg_support_subset_sum_eq_one {𝕜 β : Type*} [Semiring 𝕜] [PartialOrder 𝕜]
    [IsOrderedRing 𝕜] (s : Set β) :
    Convex 𝕜 {q : β →₀ 𝕜 | 0 ≤ q ∧ ↑q.support ⊆ s ∧ q.sum (fun _ r ↦ r) = 1} := by
  classical
  intro q₁ hq₁ q₂ hq₂ b₁ b₂ hb₁ hb₂ hb
  refine ⟨fun x ↦ ?_, fun x hx ↦ ?_, ?_⟩
  · simpa using add_nonneg (mul_nonneg hb₁ (hq₁.1 x)) (mul_nonneg hb₂ (hq₂.1 x))
  · rcases Finset.mem_union.1 (Finsupp.support_add hx) with h | h
    exacts [hq₁.2.1 (Finsupp.support_smul h), hq₂.2.1 (Finsupp.support_smul h)]
  · simp [Finsupp.sum_add_index', Finsupp.sum_smul_index, ← Finsupp.mul_sum, hq₁.2.2, hq₂.2.2, hb]

/-! ### The vectors of the simplex with a prescribed entry -/

/-- The vectors of the simplex with a prescribed entry `w a = β` form a convex set. -/
lemma convex_setOf_mem_simplex_apply_eq (a : α) (β : ℝ) :
    Convex ℝ {w ∈ simplex α | w a = β} :=
  (convex_simplex α).inter (convex_hyperplane (LinearMap.proj a : (α → ℝ) →ₗ[ℝ] ℝ).isLinear β)

lemma isClosed_setOf_mem_simplex_apply_eq (a : α) (β : ℝ) :
    IsClosed {w ∈ simplex α | w a = β} :=
  (isClosed_simplex α).inter (isClosed_eq (continuous_apply a) continuous_const)

/-- The vectors of the simplex with a prescribed entry `w a = β` form a compact set. -/
lemma isCompact_setOf_mem_simplex_apply_eq (a : α) (β : ℝ) :
    IsCompact {w ∈ simplex α | w a = β} :=
  (isCompact_simplex α).of_isClosed_subset (isClosed_setOf_mem_simplex_apply_eq a β)
    (Set.sep_subset _ _)

/-! ### Linear functions and the smallest weighted entry on the simplex -/

variable {w c : α → ℝ}

/-- A type whose simplex has an element is nonempty. -/
lemma nonempty_of_mem_simplex (hw : w ∈ simplex α) : Nonempty α := by
  by_contra h
  rw [not_nonempty_iff] at h
  simpa using hw.2

/-- If the weights `w` of the simplex are supported on the maximizers of `c`, then every value of
`c` is at most the average `∑ a, w a * c a`, which is thus the maximum of `c`. -/
lemma le_sum_mul_of_mem_simplex (hw : w ∈ simplex α) (hc : ∀ a, w a ≠ 0 → ∀ b, c b ≤ c a)
    (b : α) : c b ≤ ∑ a, w a * c a :=
  calc c b = ∑ a, w a * c b := by rw [← Finset.sum_mul, hw.2, one_mul]
    _ ≤ ∑ a, w a * c a := Finset.sum_le_sum fun a _ ↦ by
        rcases eq_or_ne (w a) 0 with ha | ha
        · simp [ha]
        · exact mul_le_mul_of_nonneg_left (hc a ha b) (hw.1 a)

/-- For two distinct vectors `v` and `w` of the simplex, there is an entry `a` with
`v a < w a`. -/
lemma exists_lt_of_mem_simplex_of_ne {v : α → ℝ} (hv : v ∈ simplex α) (hw : w ∈ simplex α)
    (h : v ≠ w) : ∃ a, v a < w a := by
  by_contra! hle
  exact h (funext fun a ↦ ((Finset.sum_eq_sum_iff_of_le fun a _ ↦ hle a).1
    (hw.2.trans hv.2.symm) a (Finset.mem_univ a)).symm)

/-- On a type with at most one element, the only point of the simplex is the constant `1`. -/
lemma eq_one_of_mem_simplex [Subsingleton α] (hw : w ∈ simplex α) : w = fun _ ↦ 1 := by
  funext a
  rw [← hw.2, Fintype.sum_subsingleton _ a]

/-- An average `∑ a, w a * c a` of positive values `c` with weights `w` of the simplex is
positive. -/
lemma sum_mul_pos_of_mem_simplex (hw : w ∈ simplex α) (hc : ∀ a, 0 < c a) :
    0 < ∑ a, w a * c a := by
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hw.2.trans_ne one_ne_zero)
  exact Finset.sum_pos' (fun b _ ↦ mul_nonneg (hw.1 b) (hc b).le)
    ⟨a, Finset.mem_univ a, mul_pos ((hw.1 a).lt_of_ne' ha) (hc a)⟩

/-- An average `w ⬝ᵥ c` with weights `w` of the simplex of values `c` at least `d` is at least
`d`. -/
lemma le_dotProduct_of_mem_simplex (hw : w ∈ simplex α) {d : ℝ} (hc : ∀ a, d ≤ c a) :
    d ≤ w ⬝ᵥ c :=
  calc d = ∑ a, w a * d := by rw [← Finset.sum_mul, hw.2, one_mul]
    _ ≤ w ⬝ᵥ c := by
        rw [dotProduct]
        exact Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hc a) (hw.1 a)

/-- An average `w ⬝ᵥ c` with weights `w` of the simplex of values `c` at most `d` is at most
`d`. -/
lemma dotProduct_le_of_mem_simplex (hw : w ∈ simplex α) {d : ℝ} (hc : ∀ a, c a ≤ d) :
    w ⬝ᵥ c ≤ d := by
  simpa [dotProduct_neg] using le_dotProduct_of_mem_simplex hw (c := -c) fun a ↦ neg_le_neg (hc a)

/-- The averages `w ⬝ᵥ v` over the simplex are all at most `d` if and only if the entries of `v`
are: a linear function is bounded above on the simplex by its values at the vertices. -/
lemma forall_mem_simplex_dotProduct_le_iff {v : α → ℝ} {d : ℝ} :
    (∀ w ∈ simplex α, w ⬝ᵥ v ≤ d) ↔ ∀ a, v a ≤ d := by
  classical
  refine ⟨fun h a ↦ ?_, fun h w hw ↦ dotProduct_le_of_mem_simplex hw h⟩
  simpa [single_one_dotProduct] using h _ (single_mem_simplex a)

/-- The averages `w ⬝ᵥ v` over the simplex are all at least `d` if and only if the entries of `v`
are: a linear function is bounded below on the simplex by its values at the vertices. -/
lemma forall_mem_simplex_le_dotProduct_iff {v : α → ℝ} {d : ℝ} :
    (∀ w ∈ simplex α, d ≤ w ⬝ᵥ v) ↔ ∀ a, d ≤ v a := by
  classical
  refine ⟨fun h a ↦ ?_, fun h w hw ↦ le_dotProduct_of_mem_simplex hw h⟩
  simpa [single_one_dotProduct] using h _ (single_mem_simplex a)

/-- The largest payoff `w ⬝ᵥ y` of a mixed strategy `w` of the simplex is the largest entry of
`y`. -/
lemma iSup_simplex_ofReal_dotProduct (y : α → ℝ) :
    ⨆ w ∈ simplex α, ENNReal.ofReal (w ⬝ᵥ y) = ⨆ a, ENNReal.ofReal (y a) := by
  classical
  rcases isEmpty_or_nonempty α with hα | hα
  · have h : simplex α = ∅ :=
      Set.eq_empty_of_forall_notMem fun w hw ↦ by simpa using (mem_simplex_iff.1 hw).2
    simp [h]
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ y Finset.univ_nonempty
  refine le_antisymm (iSup₂_le fun w hw ↦ ?_) (iSup_le fun a ↦ ?_)
  · exact le_iSup_of_le b (ENNReal.ofReal_le_ofReal
      (dotProduct_le_of_mem_simplex hw fun a ↦ hb a (Finset.mem_univ a)))
  · refine le_iSup₂_of_le (Pi.single a 1) (single_mem_simplex a) ?_
    rw [single_dotProduct, one_mul]

/-- For costs `k i a` in `ℝ≥0∞`, the elements `i` of a set `T` with an infinite cost `k i a` can be
removed from `T` without changing the supremum over the vectors `w` of the simplex of the smallest
average cost `∑ a, w a * k i a`, `i ∈ T`. For a single `w` with a zero entry, removing them can
change the smallest average cost, as `0 * ∞ = 0`. -/
lemma iSup_simplex_iInf_sum_ofReal_mul_sep_ne_top {ι : Type*} (T : Set ι) (k : ι → α → ENNReal) :
    ⨆ w ∈ simplex α, ⨅ i ∈ {i ∈ T | ∀ a, k i a ≠ ⊤}, ∑ a, ENNReal.ofReal (w a) * k i a =
      ⨆ w ∈ simplex α, ⨅ i ∈ T, ∑ a, ENNReal.ofReal (w a) * k i a := by
  refine le_antisymm (iSup₂_le fun w hw ↦ ?_)
    (iSup₂_mono fun w _ ↦ biInf_mono (Set.sep_subset _ _))
  -- Compare `w` with a vector `v` of the simplex with `c w a < v a` for all `a`, where `c < 1`.
  refine ENNReal.le_of_forall_lt_one_mul_le fun c hc ↦ ?_
  lift c to NNReal using hc.ne_top
  have hc1 : (c : ℝ) < 1 := by exact_mod_cast hc
  have := nonempty_of_mem_simplex hw
  have hcw (a : α) : 0 ≤ (c : ℝ) * w a := mul_nonneg c.coe_nonneg (hw.1 a)
  obtain ⟨v, hv, hwv⟩ := exists_mem_simplex_lt hcw (by rwa [← Finset.mul_sum, hw.2, mul_one])
  refine (ENNReal.mul_iInf_sum_mul_le_iInf_sum_mul (r := fun a ↦ ENNReal.ofReal (v a))
    fun a ↦ ?_).trans (le_iSup₂_of_le v hv (le_iInf₂ fun i hi ↦ ?_))
  · rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul c.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal (hwv a).le
  by_cases hfin : ∀ a, k i a ≠ ⊤
  · exact iInf₂_le i ⟨hi, hfin⟩
  -- The entries of `v` are positive, so an infinite cost gives an infinite average.
  obtain ⟨a, ha⟩ := not_forall_not.1 hfin
  have hva : ENNReal.ofReal (v a) ≠ 0 := (ENNReal.ofReal_pos.2 ((hcw a).trans_lt (hwv a))).ne'
  rw [ENNReal.sum_eq_top.2 ⟨a, Finset.mem_univ a, by rw [ha, ENNReal.mul_top hva]⟩]
  exact le_top

/-- A largest entry `w a` of a vector `w` of the simplex is at least `1 / k`: `1 ≤ k w a`, with `k`
the cardinality of `α`. -/
lemma one_le_card_mul_of_mem_simplex (hw : w ∈ simplex α) {a : α} (ha : ∀ b, w b ≤ w a) :
    1 ≤ Fintype.card α * w a := by
  have h := Finset.sum_le_card_nsmul Finset.univ w (w a) fun b _ ↦ ha b
  rwa [hw.2, Finset.card_univ, nsmul_eq_mul] at h

/-- The entries of a vector `w` of the simplex satisfy `|1 - k w a| ≤ k - 1`, with `k` the
cardinality of `α`: they are at distance at most `(k - 1) / k` from the entries `1 / k` of the
uniform distribution. -/
lemma abs_one_sub_card_mul_le_of_mem_simplex (hw : w ∈ simplex α) (a : α) :
    |1 - Fintype.card α * w a| ≤ Fintype.card α - 1 := by
  rcases subsingleton_or_nontrivial α with _ | _
  · have : Fintype.card α = 1 := Fintype.card_eq_one_iff.2 ⟨a, fun _ ↦ Subsingleton.elim _ _⟩
    simp [eq_one_of_mem_simplex hw, this]
  · have hk : (2 : ℝ) ≤ Fintype.card α := by exact_mod_cast Fintype.one_lt_card (α := α)
    have hwa := (simplex_subset_Icc hw).2 a
    rw [Pi.one_apply] at hwa
    rw [abs_le]
    constructor <;> nlinarith [hw.1 a]

/-- If a vector `w` of the simplex vanishes at `b`, then a largest entry `w a` among the other
entries is at least `1 / (k - 1)`: `1 ≤ (k - 1) w a`, with `k` the cardinality of `α`. -/
lemma one_le_card_sub_one_mul_of_mem_simplex (hw : w ∈ simplex α) {a b : α}
    (hb : w b = 0) (ha : ∀ i ≠ b, w i ≤ w a) :
    1 ≤ (Fintype.card α - 1) * w a := by
  classical
  have h := Finset.sum_le_card_nsmul (Finset.univ.erase b) w (w a)
    fun i hi ↦ ha i (Finset.ne_of_mem_erase hi)
  rw [Finset.sum_erase _ hb, nsmul_eq_mul, Finset.cast_card_erase_of_mem (Finset.mem_univ b),
    Finset.card_univ] at h
  linarith [hw.2]

/-- For a vector `w` of the simplex, the rounded-up allocation `⌈m w⌉` of `m` samples has at least
`m` samples in total. -/
lemma le_sum_ceil_mul_of_mem_simplex (hw : w ∈ simplex α) (m : ℕ) :
    m ≤ ∑ a, ⌈(m : ℝ) * w a⌉₊ := by
  have h : (m : ℝ) ≤ ∑ a, (⌈(m : ℝ) * w a⌉₊ : ℝ) :=
    calc (m : ℝ) = ∑ a, (m : ℝ) * w a := by rw [← Finset.mul_sum, hw.2, mul_one]
    _ ≤ ∑ a, (⌈(m : ℝ) * w a⌉₊ : ℝ) := Finset.sum_le_sum fun a _ ↦ Nat.le_ceil _
  exact_mod_cast h

/-- For a vector `w` of the simplex, the rounded-up allocation `⌈m w⌉` of `m` samples has at most
`m + k` samples in total, with `k` the cardinality of `α`. -/
lemma sum_ceil_mul_le_of_mem_simplex (hw : w ∈ simplex α) (m : ℕ) :
    ∑ a, ⌈(m : ℝ) * w a⌉₊ ≤ m + Fintype.card α := by
  have h : ∑ a, (⌈(m : ℝ) * w a⌉₊ : ℝ) ≤ m + Fintype.card α :=
    calc ∑ a, (⌈(m : ℝ) * w a⌉₊ : ℝ) ≤ ∑ a, ((m : ℝ) * w a + 1) := Finset.sum_le_sum fun a _ ↦
          (Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg _) (hw.1 a))).le
    _ = m + Fintype.card α := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hw.2, mul_one, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one]
  exact_mod_cast h

/-- **Jensen's inequality for the square on the simplex**: the square of an average `w ⬝ᵥ v` with
weights `w` of the simplex is at most the average `w ⬝ᵥ v ^ 2` of the squares. -/
lemma sq_dotProduct_le_dotProduct_sq_of_mem_simplex (hw : w ∈ simplex α) (v : α → ℝ) :
    (w ⬝ᵥ v) ^ 2 ≤ w ⬝ᵥ v ^ 2 := by
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ (r := fun a ↦ w a * v a)
    (fun a _ ↦ hw.1 a) (fun a _ ↦ mul_nonneg (hw.1 a) (sq_nonneg (v a)))
    (fun a _ ↦ by rw [mul_pow, sq, mul_assoc])
  rwa [hw.2, one_mul] at h

/-- An average `w ⬝ᵥ v` of values `v a ∈ [m, M]` with weights `w` of the simplex lies in
`[m, M]`. -/
lemma dotProduct_mem_Icc_of_mem_simplex (hw : w ∈ simplex α) {v : α → ℝ} {m M : ℝ}
    (hv : ∀ a, v a ∈ Set.Icc m M) : w ⬝ᵥ v ∈ Set.Icc m M := by
  simpa [dotProduct, smul_eq_mul, mul_comm] using
    (convex_Icc m M).sum_mem (t := Finset.univ) (fun a _ ↦ hw.1 a) hw.2 fun a _ ↦ hv a

/-- A vector `w` of the simplex has `w ⬝ᵥ w ≤ 1`. -/
lemma dotProduct_self_le_one_of_mem_simplex (hw : w ∈ simplex α) : w ⬝ᵥ w ≤ 1 := by
  simpa [dotProduct, ← sq, hw.2] using
    Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) fun a _ ↦ hw.1 a

/-- For every vector `w` of the simplex, `∑ a, √(w a) * (1 - w a) ≤ √(k - 1)`, with `k` the
cardinality of `α`: by the Cauchy–Schwarz inequality, the square of the sum is at most
`(∑ a, w a) * ∑ a, (1 - w a) ^ 2 ≤ k - 1`. -/
lemma sum_sqrt_mul_one_sub_le_sqrt (hw : w ∈ simplex α) :
    ∑ a, √(w a) * (1 - w a) ≤ √((Fintype.card α : ℝ) - 1) := by
  have hw1 := simplex_subset_Icc hw
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun a ↦ √(w a) * (1 - w a)) (g := fun a ↦ (1 - w a) ^ 2) (fun a _ ↦ hw.1 a)
    (fun a _ ↦ sq_nonneg _) (fun a _ ↦ by rw [mul_pow, Real.sq_sqrt (hw.1 a)])
  rw [hw.2, one_mul] at h
  have h2 : ∑ a, (1 - w a) ^ 2 ≤ (Fintype.card α : ℝ) - 1 := by
    calc ∑ a, (1 - w a) ^ 2 ≤ ∑ a, (1 - w a) := Finset.sum_le_sum fun a _ ↦ by
          have h0 : 0 ≤ w a := hw.1 a
          have h1 : w a ≤ 1 := hw1.2 a
          nlinarith [mul_nonneg h0 (sub_nonneg.2 h1)]
    _ = (Fintype.card α : ℝ) - 1 := by simp [Finset.sum_sub_distrib, hw.2]
  exact (le_abs_self _).trans (Real.abs_le_sqrt (h.trans h2))

/-- For every vector `w` of the simplex, `∑ a, √(w a) ≤ √k`, with `k` the cardinality of `α`: by
the Cauchy–Schwarz inequality, the square of the sum is at most `k * ∑ a, w a = k`. -/
lemma sum_sqrt_le_sqrt_card (hw : w ∈ simplex α) : ∑ a, √(w a) ≤ √(Fintype.card α) := by
  simpa [hw.2] using Real.sum_sqrt_mul_sqrt_le Finset.univ hw.1 fun _ ↦ zero_le_one

/-- For every vector `w` of the simplex and every entry `b`,
`∑ a, √(w a) - 1 ≤ ∑ a ≠ b, √(w a)`, since `√(w b) ≤ 1`. -/
lemma sum_sqrt_sub_one_le_sum_erase [DecidableEq α] (hw : w ∈ simplex α) (b : α) :
    ∑ a, √(w a) - 1 ≤ ∑ a ∈ Finset.univ.erase b, √(w a) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b)]
  have : √(w b) ≤ 1 := Real.sqrt_le_one.2 ((simplex_subset_Icc hw).2 b)
  linarith

/-- For every vector `w` of the simplex and every entry `b`,
`∑ a, √(w a) * (1 - w a) ≤ 2 ∑ a ≠ b, √(w a)`: the entries `a ≠ b` contribute at most
`√(w a)`, and the entry `b` at most `1 - w b = ∑ a ≠ b, w a ≤ ∑ a ≠ b, √(w a)`. -/
lemma sum_sqrt_mul_one_sub_le_two_mul_sum_erase [DecidableEq α] (hw : w ∈ simplex α) (b : α) :
    ∑ a, √(w a) * (1 - w a) ≤ 2 * ∑ a ∈ Finset.univ.erase b, √(w a) := by
  have hw1 := simplex_subset_Icc hw
  have h_sum : w b + ∑ a ∈ Finset.univ.erase b, w a = 1 := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ b), hw.2]
  -- the entry `b` contributes at most `1 - w b = ∑ a ≠ b, w a`
  have hb : √(w b) * (1 - w b) ≤ ∑ a ∈ Finset.univ.erase b, √(w a) := by
    calc √(w b) * (1 - w b) ≤ 1 - w b :=
          mul_le_of_le_one_left (sub_nonneg.2 (hw1.2 b)) (Real.sqrt_le_one.2 (hw1.2 b))
    _ = ∑ a ∈ Finset.univ.erase b, w a := by linarith
    _ ≤ ∑ a ∈ Finset.univ.erase b, √(w a) := Finset.sum_le_sum fun a _ ↦
          Real.le_sqrt_self_iff.2 (hw1.2 a)
  -- the entries `a ≠ b` contribute at most `√(w a)`
  have ha : ∑ a ∈ Finset.univ.erase b, √(w a) * (1 - w a) ≤
      ∑ a ∈ Finset.univ.erase b, √(w a) := Finset.sum_le_sum fun a _ ↦
    mul_le_of_le_one_right (Real.sqrt_nonneg _) (by linarith [hw.1 a])
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b)]
  linarith

/-- For positive weights `c` on a nonempty type, the sum of the inverses `∑ b, (c b)⁻¹` is
positive. -/
lemma sum_inv_pos [Nonempty α] (hc : ∀ a, 0 < c a) : 0 < ∑ b, (c b)⁻¹ :=
  Finset.sum_pos (fun b _ ↦ inv_pos.2 (hc b)) Finset.univ_nonempty

/-- For positive weights `c` on a nonempty type, the vector proportional to the inverses `c⁻¹`
belongs to the simplex. -/
lemma inv_div_sum_inv_mem_simplex [Nonempty α] (hc : ∀ a, 0 < c a) :
    (fun a ↦ (c a)⁻¹ / ∑ b, (c b)⁻¹) ∈ simplex α := by
  have hs := sum_inv_pos hc
  exact ⟨fun a ↦ div_nonneg (inv_pos.2 (hc a)).le hs.le, by rw [← Finset.sum_div, div_self hs.ne']⟩

/-- For positive weights `c`, every vector `w` of the simplex has an entry with
`w a c a ≤ (∑ b, (c b)⁻¹)⁻¹`: the smallest weighted entry `min_a w a c a` is at most
`(∑ b, (c b)⁻¹)⁻¹`. -/
lemma exists_mul_le_inv_sum_inv (hw : w ∈ simplex α) (hc : ∀ a, 0 < c a) :
    ∃ a, w a * c a ≤ (∑ b, (c b)⁻¹)⁻¹ := by
  have := nonempty_of_mem_simplex hw
  have hs := sum_inv_pos hc
  -- Since `∑ a, w a = 1 = ∑ a, (c a)⁻¹ / s`, some entry has `w a ≤ (c a)⁻¹ / s`.
  obtain ⟨a, -, ha⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty
    (f := w) (g := fun a ↦ (c a)⁻¹ / ∑ b, (c b)⁻¹)
    (by rw [hw.2, (inv_div_sum_inv_mem_simplex hc).2])
  refine ⟨a, (mul_le_mul_of_nonneg_right ha (hc a).le).trans_eq ?_⟩
  field_simp [(hc a).ne']

/-- For positive weights `c`, the only vector `w` of the simplex with
`(∑ b, (c b)⁻¹)⁻¹ ≤ w a c a` for every `a` is the vector proportional to `c⁻¹`. -/
lemma eq_inv_div_sum_inv_of_le_mul (hw : w ∈ simplex α) (hc : ∀ a, 0 < c a)
    (h : ∀ a, (∑ b, (c b)⁻¹)⁻¹ ≤ w a * c a) : w = fun a ↦ (c a)⁻¹ / ∑ b, (c b)⁻¹ := by
  have := nonempty_of_mem_simplex hw
  have hs := sum_inv_pos hc
  -- Each entry is at least `(c a)⁻¹ / s`, and both vectors sum to `1`.
  have hle (a : α) : (c a)⁻¹ / ∑ b, (c b)⁻¹ ≤ w a := by
    rw [div_eq_inv_mul, ← le_div_iff₀ (inv_pos.2 (hc a)), div_inv_eq_mul]
    exact h a
  by_contra hne
  obtain ⟨a, ha⟩ := exists_lt_of_mem_simplex_of_ne hw (inv_div_sum_inv_mem_simplex hc) hne
  exact (hle a).not_gt ha

/-- For positive weights `c`, at the vector proportional to `c⁻¹` all the weighted entries
`w a c a` equal `(∑ b, (c b)⁻¹)⁻¹`, and so does their infimum, in `ℝ≥0∞`. -/
lemma iInf_ofReal_inv_div_sum_inv_mul [Nonempty α] (hc : ∀ a, 0 < c a) :
    ⨅ a, ENNReal.ofReal ((c a)⁻¹ / (∑ b, (c b)⁻¹) * c a) =
      ENNReal.ofReal (∑ b, (c b)⁻¹)⁻¹ := by
  have h (a : α) : ENNReal.ofReal ((c a)⁻¹ / (∑ b, (c b)⁻¹) * c a) =
      ENNReal.ofReal (∑ b, (c b)⁻¹)⁻¹ := by
    congr 1
    field_simp [(hc a).ne']
  simp_rw [h]
  exact iInf_const

/-- **Upper bound on the maximin of weighted entries over the simplex**: for weights
`c j ∈ [0, ∞]` on a finite set `s` of coordinates, every vector `w` of the simplex has
`min_{j ∈ s} c j w j ≤ (∑_{j ∈ s} (c j)⁻¹)⁻¹`, in `ℝ≥0∞`. On a nonempty type, the supremum over the
simplex is equal to this bound (`iSup_iInf_mul_ofReal_eq_inv_sum_inv`). -/
lemma iSup_iInf_mul_ofReal_le_inv_sum_inv (s : Finset α) (c : α → ENNReal) :
    ⨆ w ∈ simplex α, ⨅ j ∈ s, c j * ENNReal.ofReal (w j) ≤ (∑ j ∈ s, (c j)⁻¹)⁻¹ := by
  refine iSup₂_le fun w hw ↦ ENNReal.le_inv_iff_mul_le.2 ?_
  rw [Finset.mul_sum]
  calc ∑ j ∈ s, (⨅ j ∈ s, c j * ENNReal.ofReal (w j)) * (c j)⁻¹
      ≤ ∑ j ∈ s, ENNReal.ofReal (w j) := Finset.sum_le_sum fun j hj ↦
        calc (⨅ j ∈ s, c j * ENNReal.ofReal (w j)) * (c j)⁻¹
            ≤ c j * ENNReal.ofReal (w j) * (c j)⁻¹ := by gcongr; exact iInf₂_le j hj
          _ = ENNReal.ofReal (w j) * (c j * (c j)⁻¹) := by ring
          _ ≤ ENNReal.ofReal (w j) := mul_le_of_le_one_right' (ENNReal.mul_inv_le_one _)
    _ ≤ ∑ j, ENNReal.ofReal (w j) := Finset.sum_le_sum_of_subset (Finset.subset_univ s)
    _ = 1 := by rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hw.1 j, hw.2, ENNReal.ofReal_one]

/-- **Maximin of weighted entries over the simplex**: on a nonempty type, for weights
`c j ∈ [0, ∞]` on a finite set `s` of coordinates,
`sup_{w ∈ Δ} min_{j ∈ s} c j w j = (∑_{j ∈ s} (c j)⁻¹)⁻¹`, in `ℝ≥0∞`. -/
lemma iSup_iInf_mul_ofReal_eq_inv_sum_inv [Nonempty α] (s : Finset α) (c : α → ENNReal) :
    ⨆ w ∈ simplex α, ⨅ j ∈ s, c j * ENNReal.ofReal (w j) = (∑ j ∈ s, (c j)⁻¹)⁻¹ := by
  refine (iSup_iInf_mul_ofReal_le_inv_sum_inv s c).antisymm
    (le_of_forall_lt_imp_le_of_dense fun t ht ↦ ?_)
  -- for `t` smaller than the right-hand side, `∑ j ∈ s, t / c j < 1`
  have h : ∑ j ∈ s, t / c j < 1 := by
    simp_rw [div_eq_mul_inv, ← Finset.mul_sum]
    exact ENNReal.mul_lt_of_lt_div (by rwa [one_div])
  have hfin (j : α) (hj : j ∈ s) : t / c j ≠ ⊤ := ENNReal.sum_ne_top.1 h.ne_top j hj
  -- thus a vector `w` of the simplex has `t / c j < w j` for every `j ∈ s`
  obtain ⟨w, hw, hwt⟩ := exists_mem_simplex_lt
    (v := (s : Set α).indicator fun j ↦ (t / c j).toReal)
    (Set.indicator_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) (by
      rw [Finset.sum_indicator_subset _ (Finset.subset_univ s), ← ENNReal.toReal_sum hfin]
      exact ENNReal.toReal_lt_of_lt_ofReal (by simpa using h))
  refine le_trans (le_iInf₂ fun j hj ↦ ?_)
    (le_iSup₂ (f := fun (w : α → ℝ) _ ↦ ⨅ j ∈ s, c j * ENNReal.ofReal (w j)) w hw)
  -- since `w j` is positive, `t ≤ c j * w j`, also for `c j = 0` and `c j = ∞`
  have hj' : (t / c j).toReal < w j := by simpa [hj] using hwt j
  have hpos : 0 < w j := ENNReal.toReal_nonneg.trans_lt hj'
  rw [mul_comm, ← ENNReal.div_le_iff_le_mul (.inr ENNReal.ofReal_ne_top)
    (.inr (ENNReal.ofReal_pos.2 hpos).ne'), ENNReal.le_ofReal_iff_toReal_le (hfin j hj) hpos.le]
  exact hj'.le

/-- **Maximin of a weighted minimum over the simplex**: for positive weights `c`,
`max_{w ∈ Δ} min_a w a c a = (∑ a, (c a)⁻¹)⁻¹`, in `ℝ≥0∞`. On a nonempty type the maximum is
attained at the vector proportional to `c⁻¹` (`iInf_ofReal_inv_div_sum_inv_mul`), and only there
(`eq_inv_div_sum_inv_of_le_mul`). -/
lemma iSup_simplex_iInf_ofReal_mul (hc : ∀ a, 0 < c a) :
    ⨆ w ∈ simplex α, ⨅ a, ENNReal.ofReal (w a * c a) = ENNReal.ofReal (∑ a, (c a)⁻¹)⁻¹ := by
  rcases isEmpty_or_nonempty α with hα | hα
  · have h : simplex α = ∅ :=
      Set.eq_empty_of_forall_notMem fun w hw ↦ by simpa using (mem_simplex_iff.1 hw).2
    simp [h]
  rw [ENNReal.ofReal_inv_of_pos (sum_inv_pos hc),
    ENNReal.ofReal_sum_of_nonneg fun a _ ↦ (inv_pos.2 (hc a)).le]
  simpa [ENNReal.ofReal_mul (hc _).le, ENNReal.ofReal_inv_of_pos (hc _), mul_comm] using
    iSup_iInf_mul_ofReal_eq_inv_sum_inv Finset.univ fun a ↦ ENNReal.ofReal (c a)

/-! ### The vector proportional to `|u|` -/

variable {u : α → ℝ}

/-- For a nonzero vector `u`, the `ℓ¹` norm `∑ a, |u a|` is nonzero. -/
lemma sum_abs_ne_zero (hu : u ≠ 0) : ∑ a, |u a| ≠ 0 := fun h ↦
  hu <| funext fun a ↦ abs_eq_zero.1
    ((Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ abs_nonneg (u a)).1 h a (Finset.mem_univ a))

/-- For a nonzero vector `u`, the vector `|u| / ‖u‖₁` proportional to `|u|` belongs to the
simplex. -/
lemma abs_div_sum_abs_mem_simplex (hu : u ≠ 0) :
    (fun a ↦ |u a| / ∑ b, |u b|) ∈ simplex α := by
  refine ⟨fun a ↦ div_nonneg (abs_nonneg _) (Finset.sum_nonneg fun b _ ↦ abs_nonneg _), ?_⟩
  rw [← Finset.sum_div, div_self (sum_abs_ne_zero hu)]

/-- A nonzero vector `x` of nonnegative reals is a nonzero multiple of a vector of the simplex. -/
lemma exists_mem_simplex_eq_smul_toNNReal {x : α → NNReal} (hx : x ≠ 0) :
    ∃ w ∈ simplex α, ∃ t : NNReal, t ≠ 0 ∧ x = t • fun a ↦ (w a).toNNReal := by
  have ht : ∑ a, x a ≠ 0 := fun h ↦ hx <| by simpa [funext_iff] using h
  refine ⟨fun a ↦ (x a / ∑ b, x b : NNReal), mem_simplex_iff.2 ⟨fun a ↦ by positivity, ?_⟩,
    ∑ a, x a, ht, funext fun a ↦ ?_⟩
  · rw [← NNReal.coe_sum, ← Finset.sum_div, div_self ht, NNReal.coe_one]
  · rw [Pi.smul_apply, smul_eq_mul, Real.toNNReal_coe, mul_div_cancel₀ _ ht]

/-- The identity `∑ a, (|u a| - ‖u‖₁ w a)² / w a = ∑ a, u a² / w a - ‖u‖₁²` for a vector `w` of the
simplex that is positive where `u` does not vanish: its left-hand side is nonnegative and, for
`u ≠ 0`, vanishes only at `w = |u| / ‖u‖₁`. -/
lemma sum_sq_abs_sub_mul_div_eq (hw : w ∈ simplex α) (hwu : ∀ a, w a = 0 → u a = 0) :
    ∑ a, (|u a| - (∑ b, |u b|) * w a) ^ 2 / w a =
      ∑ a, u a ^ 2 / w a - (∑ b, |u b|) ^ 2 := by
  set L := ∑ b, |u b|
  have h_term (a : α) :
      (|u a| - L * w a) ^ 2 / w a = u a ^ 2 / w a - 2 * L * |u a| + L ^ 2 * w a := by
    rcases eq_or_ne (w a) 0 with h | h
    · simp [h, hwu a h]
    · rw [sub_sq, sq_abs]
      field_simp
  rw [Finset.sum_congr rfl fun a _ ↦ h_term a, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, (mem_simplex_iff.1 hw).2]
  ring

/-- For a nonzero vector `u` and a vector `w` of the simplex that is positive where `u` does not
vanish, `‖u‖₁² < ∑ a, u a² / w a` unless `w = |u| / ‖u‖₁`: the vector `|u| / ‖u‖₁` is the unique
minimizer of `w ↦ ∑ a, u a² / w a` on the vectors of the simplex that are positive where `u` does
not vanish. -/
lemma sq_sum_abs_lt_sum_sq_div (hu : u ≠ 0) (hw : w ∈ simplex α)
    (hwu : ∀ a, w a = 0 → u a = 0) (hne : w ≠ fun a ↦ |u a| / ∑ b, |u b|) :
    (∑ a, |u a|) ^ 2 < ∑ a, u a ^ 2 / w a := by
  have h_nonneg (a : α) : 0 ≤ (|u a| - (∑ b, |u b|) * w a) ^ 2 / w a :=
    div_nonneg (sq_nonneg _) (hw.1 a)
  rw [← sub_pos, ← sum_sq_abs_sub_mul_div_eq hw hwu]
  refine (Finset.sum_nonneg fun a _ ↦ h_nonneg a).lt_of_ne fun h ↦ hne (funext fun a ↦ ?_)
  have ha := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ h_nonneg a).1 h.symm a
    (Finset.mem_univ a)
  rcases div_eq_zero_iff.1 ha with ha | ha
  · rw [eq_div_iff (sum_abs_ne_zero hu)]
    linarith [pow_eq_zero_iff two_ne_zero |>.1 ha]
  · rw [ha, hwu a ha, abs_zero, zero_div]

/-- Every allocation `w` of the simplex is, up to a factor `t < 1`, below an allocation of the
simplex with rational coordinates. -/
lemma exists_rat_mem_simplex_mul_le {w : α → ℝ} (hw : w ∈ simplex α) {t : ℝ}
    (ht : t < 1) : ∃ w' ∈ simplex α,
      (∀ a, w' a ∈ Set.range ((↑) : ℚ → ℝ)) ∧ ∀ a, t * w a ≤ w' a := by
  classical
  obtain ⟨hw0, hw1⟩ := mem_simplex_iff.1 hw
  have hne : Nonempty α := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hw1
  obtain ⟨a₀⟩ := hne
  -- rational coordinates `r a` between `max (t w a) 0` and `w a`
  have hr (a : α) : ∃ r : ℚ, t * w a ≤ r ∧ (r : ℝ) ≤ w a ∧ 0 ≤ (r : ℝ) := by
    rcases (hw0 a).eq_or_lt with h | h
    · exact ⟨0, by simp [← h], by simp [← h], by simp⟩
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (max_lt (mul_lt_of_lt_one_left h ht) h)
    exact ⟨r, (le_max_left _ _).trans hr1.le, hr2.le, (le_max_right _ _).trans hr1.le⟩
  choose r hr using hr
  set s : ℚ := ∑ a, r a
  have hs : (s : ℝ) ≤ 1 := by
    rw [← hw1]
    push_cast [s]
    exact Finset.sum_le_sum fun a _ ↦ (hr a).2.1
  -- the missing mass `1 - s` goes to the source `a₀`
  refine ⟨fun a ↦ (r a : ℝ) + if a = a₀ then 1 - (s : ℝ) else 0,
    mem_simplex_iff.2 ⟨fun a ↦ ?_, ?_⟩, fun a ↦ ?_, fun a ↦ ?_⟩
  · have := (hr a).2.2
    split_ifs <;> linarith
  · simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    push_cast [s]
    ring
  · exact ⟨r a + if a = a₀ then 1 - s else 0, by dsimp only; split_ifs <;> push_cast <;> ring⟩
  · have := (hr a).1
    dsimp only
    split_ifs <;> linarith

section Truncated

variable (α) in
/-- The **truncated simplex** of level `c`: the vectors of the simplex whose entries are all at
least `c`. For `c > 0`, its vectors are bounded away from the boundary of the simplex, where the
negative entropy has no derivative. -/
def truncatedSimplex (c : ℝ) : Set (α → ℝ) := {w | w ∈ simplex α ∧ ∀ a, c ≤ w a}

@[simp]
lemma mem_truncatedSimplex_iff {c : ℝ} :
    w ∈ truncatedSimplex α c ↔ w ∈ simplex α ∧ ∀ a, c ≤ w a := Iff.rfl

variable (α) in
lemma truncatedSimplex_subset_simplex (c : ℝ) : truncatedSimplex α c ⊆ simplex α :=
  fun _ hw ↦ hw.1

variable (α) in
/-- At level `0`, the truncated simplex is the simplex. -/
@[simp]
lemma truncatedSimplex_zero : truncatedSimplex α 0 = simplex α :=
  Set.ext fun _ ↦ ⟨fun hw ↦ hw.1, fun hw ↦ ⟨hw, hw.1⟩⟩

variable (α) in
lemma convex_truncatedSimplex (c : ℝ) : Convex ℝ (truncatedSimplex α c) := by
  intro w hw v hv a b ha hb hab
  refine ⟨convex_simplex α hw.1 hv.1 ha hb hab, fun x ↦ ?_⟩
  have h := add_le_add (mul_le_mul_of_nonneg_left (hw.2 x) ha)
    (mul_le_mul_of_nonneg_left (hv.2 x) hb)
  rw [← add_mul, hab, one_mul] at h
  simpa using h

variable (α) in
/-- The truncated simplex shrinks as its level grows. -/
lemma truncatedSimplex_anti : Antitone (truncatedSimplex α) :=
  fun _ _ hcc' _ hw ↦ ⟨hw.1, fun a ↦ hcc'.trans (hw.2 a)⟩

variable (α) in
lemma isClosed_truncatedSimplex (c : ℝ) : IsClosed (truncatedSimplex α c) := by
  have h : truncatedSimplex α c = simplex α ∩ ⋂ a, {w | c ≤ w a} := by ext; simp
  rw [h]
  exact (isClosed_simplex α).inter
    (isClosed_iInter fun a ↦ isClosed_le continuous_const (continuous_apply a))

variable (α) in
lemma isCompact_truncatedSimplex (c : ℝ) : IsCompact (truncatedSimplex α c) :=
  (isCompact_simplex α).of_isClosed_subset (isClosed_truncatedSimplex α c)
    (truncatedSimplex_subset_simplex α c)

variable (α) in
/-- The uniform distribution lies in the truncated simplex of every level `c ≤ (card α)⁻¹`. -/
lemma uniform_mem_truncatedSimplex [Nonempty α] {c : ℝ} (hc : c ≤ (Fintype.card α : ℝ)⁻¹) :
    (fun _ ↦ (Fintype.card α : ℝ)⁻¹) ∈ truncatedSimplex α c :=
  ⟨uniform_mem_simplex α, fun _ ↦ hc⟩

/-- **Mixing with the uniform distribution truncates the simplex.** For `w` in the simplex and
`γ ∈ [0, 1]`, the mixture `(1 - γ) • w + γ • (fun _ ↦ (card α)⁻¹)` lies in the truncated simplex
of level `γ / card α`. -/
lemma one_sub_smul_add_smul_uniform_mem_truncatedSimplex (hw : w ∈ simplex α)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    (1 - γ) • w + γ • (fun _ ↦ (Fintype.card α : ℝ)⁻¹) ∈
      truncatedSimplex α (γ / Fintype.card α) := by
  have := nonempty_of_mem_simplex hw
  refine ⟨convex_simplex α hw (uniform_mem_simplex α) (sub_nonneg.mpr hγ1) hγ0 (by ring),
    fun a ↦ ?_⟩
  have := mul_nonneg (sub_nonneg.mpr hγ1) (hw.1 a)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
  linarith

/-- For `c ∈ [0, 1 / k]`, with `k` the cardinality of `α`, the distance for the sup norm of a vector
of the simplex to the truncated simplex of level `c` is at most `(k - 1) c`. -/
lemma infDist_truncatedSimplex_le (hw : w ∈ simplex α) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : Fintype.card α * c ≤ 1) :
    Metric.infDist w (truncatedSimplex α c) ≤ (Fintype.card α - 1) * c := by
  have := nonempty_of_mem_simplex hw
  have hk1 : (1 : ℝ) ≤ Fintype.card α := Nat.one_le_cast.2 Fintype.card_pos
  have hk : (0 : ℝ) < Fintype.card α := zero_lt_one.trans_le hk1
  -- The mixture of `w` with the uniform distribution with weight `k c` is close to `w`.
  have hmix := one_sub_smul_add_smul_uniform_mem_truncatedSimplex hw (by positivity) hc
  rw [mul_div_cancel_left₀ c hk.ne'] at hmix
  refine (Metric.infDist_le_dist_of_mem hmix).trans ?_
  refine (dist_pi_le_iff (mul_nonneg (sub_nonneg.2 hk1) hc0)).2 fun a ↦ ?_
  calc dist (w a) _ = |(1 - Fintype.card α * w a) * c| := by
        rw [dist_comm, Real.dist_eq]
        congr 1
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        field_simp
        ring
    _ = |1 - Fintype.card α * w a| * c := by rw [abs_mul, abs_of_nonneg hc0]
    _ ≤ (Fintype.card α - 1) * c := by
        gcongr
        exact abs_one_sub_card_mul_le_of_mem_simplex hw a

/-- For `c ∈ [0, 1 / k]`, with `k` the cardinality of `α`, a projection `p` for the sup norm of a
vector `w` of the simplex on the truncated simplex of level `c` satisfies
`|p a - w a| ≤ (k - 1) c` for every entry `a`. -/
lemma abs_sub_le_of_infDist_truncatedSimplex_eq_dist (hw : w ∈ simplex α) {p : α → ℝ} {c : ℝ}
    (hc0 : 0 ≤ c) (hc : Fintype.card α * c ≤ 1)
    (hp : Metric.infDist w (truncatedSimplex α c) = dist w p) (a : α) :
    |p a - w a| ≤ (Fintype.card α - 1) * c := by
  rw [abs_sub_comm, ← Real.dist_eq]
  exact (dist_le_pi_dist w p a).trans (hp ▸ infDist_truncatedSimplex_le hw hc0 hc)

end Truncated

section PiLpOne

open WithLp

/-- The vectors of the simplex have `ℓ¹` norm `1`. -/
theorem norm_eq_one_of_ofLp_mem_simplex {x : PiLp 1 fun _ : α ↦ ℝ} (hx : ofLp x ∈ simplex α) :
    ‖x‖ = 1 := by
  obtain ⟨hx0, hx1⟩ := mem_simplex_iff.1 hx
  rw [PiLp.norm_eq_of_L1, ← hx1]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hx0 i)]

/-- Two vectors of the simplex are at `ℓ¹` distance at most `2`. -/
theorem norm_sub_le_two_of_ofLp_mem_simplex {x z : PiLp 1 fun _ : α ↦ ℝ}
    (hx : ofLp x ∈ simplex α) (hz : ofLp z ∈ simplex α) : ‖x - z‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_eq_one_of_ofLp_mem_simplex hx, norm_eq_one_of_ofLp_mem_simplex hz]
  norm_num

end PiLpOne

end LMLExplore
