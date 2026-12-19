/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.ConstraintNull.Finitary.Basic
import LMLExplore.Algebra.QuadraticDiscriminant
import LMLExplore.EValues.ConstraintNull.Finitary.Bipolar
import LMLExplore.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Finitary complete classes of intersections with a common Slater point

Let `G i` be sets of constraints on a set `X`, so that `⋃ i, G i` generates the intersection of
the nulls of the `G i`, with the finitely supported laws `finSuppConstraintLaws (⋃ i, G i)` and the
finitary bets `finitaryBets (⋃ i, G i)` of `LMLExplore.EValues.ConstraintNull.Finitary.Basic`.
Assume (C) for `⋃ i, G i`: every point is charged by one of its laws. Let every constraint of `G i`
be `ℓ + c • s` with `ℓ` in a vector space `L i` of functions, `c ≥ 0` and `s` in a set `S i` of
functions, where the functions of `⋃ i, S i` are bounded at every point. Let `p` and `q'` be
finitely supported probability laws under which the members of every `L i` have mean zero, with
`∑ x, p x * s x ≤ -1` for every `s` in every `S i` (a common uniform Slater point) and `⨆ i, L i`
restricting injectively to the support of `q'`.

Then the normalized generators of [EVR26, Note 56, Theorem 4] apply to `⋃ i, G i`, with the
compensators `⨆ i, L i` and the parameter space `T` the closure of `⋃ i, S i` for the topology of
pointwise convergence: `T` is compact by Tychonoff's theorem, and the evaluations `s ↦ s x` are
continuous on it. So every finitary bet of the intersection is at most `1 + ℓ + ∫ s ∂ν(s)` at every
point, for some `ℓ ∈ ⨆ i, L i` and some finite measure `ν` on `T` of mass at most `1` that make
this function nonnegative [EVR26, Note 56, Corollary 8]: the parameter space of the intersection is
the closure of the union of the parameter spaces. When moreover the members of every `L i` have
mean zero and those of every `S i` a nonpositive mean under the laws of the intersection, the
finitary bets are exactly the functions below one of these.

For the mean-zero laws on `ℝ` with second moment at most `σ2 > 0` (the constraints `x`, `-x` and
`x ^ 2 - σ2`), the class consists of the functions `1 + a x + b (x ^ 2 / σ2 - 1)` with `b ∈ [0, 1]`
and `σ2 a ^ 2 ≤ 4 b (1 - b)`; for `σ2 = 1` this is the first example after
[EVR26, Note 56, Corollary 8].

## Main statements

* `ProbabilityTheory.exists_le_ofReal_generatorMixture_of_mem_finitaryBets_iUnion`:
  **intersections with a common Slater point** [EVR26, Note 56, Corollary 8].
* `ProbabilityTheory.mem_finitaryBets_iUnion_iff_exists_le_ofReal_generatorMixture`: when the
  members of the `L i` have mean zero and those of the `S i` a nonpositive mean under the laws of
  the intersection, its finitary bets are the functions below the class.
* `ProbabilityTheory.mem_finitaryBets_id_neg_id_union_sq_sub_iff`: the finitary bets of the
  mean-zero laws with second moment at most `σ2`.

## Implementation notes

The parameter space is the subtype `closure (⋃ i, S i)` of `X → ℝ`, with the topology of pointwise
convergence. Its measurable structure is passed as an instance argument together with
`BorelSpace`: the σ-algebra that the subtype inherits from the product σ-algebra of `X → ℝ` is not
the Borel one when `X` is uncountable, and the compactness of the finite measures on `T` used by
[EVR26, Note 56, Theorem 4] needs the Borel one.

The hypotheses on `p` and `q'` are those of `exists_le_ofReal_generatorMixture_of_mem_finitaryBets`:
that the members of every `L i` have mean zero under them, rather than that they are laws of the
intersection under which the members of every `L i` have mean zero, as in [EVR26, Note 56,
Corollary 8]. The latter implies the former. The finite dimension of `⨆ i, L i`, assumed there,
follows from the injectivity on the support of `q'`.

The example is stated for a second moment at most `σ2 > 0`, rather than `1` as in
[EVR26, Note 56]. It is the intersection of the nulls of `{x, -x}` and `{x ^ 2 - σ2}`, both with
the compensators `ℝ ∙ id`, which have mean zero under the laws of the intersection, and with the
normalized generator `x ^ 2 / σ2 - 1`, the Slater point `δ 0` and the law `(δ 1 + δ (-1)) / 2`.
The closure of `{x ^ 2 / σ2 - 1}` is itself, so `∫ s ∂ν(s)` is `ν.mass (x ^ 2 / σ2 - 1)`. The
function `1 + a x + b (x ^ 2 / σ2 - 1)` is the quadratic `(b / σ2) x ^ 2 + a x + (1 - b)`, which
for `b ∈ [0, 1]` is nonnegative exactly when its discriminant is nonpositive (`discrim_le_zero`
and `LMLExplore.quadratic_nonneg_of_discrim_le_zero`).

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 56 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 56, *Finitary complete classes for constraint nulls*.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {X : Type*} {ι : Sort*}

/-! ### Intersections with a common Slater point -/

section Intersection

variable {G : ι → Set (X → ℝ)} {L : ι → Submodule ℝ (X → ℝ)} {S : ι → Set (X → ℝ)}
  {p q' : X →₀ ℝ} {f : X → ℝ≥0∞}

/-- The closure of `⋃ i, S i`, for the topology of pointwise convergence, is compact when the
functions of `⋃ i, S i` are bounded at every point (Tychonoff's theorem). -/
private lemma compactSpace_closure_iUnion
    (hS : ∀ x, Bornology.IsBounded ((fun s : X → ℝ ↦ s x) '' ⋃ i, S i)) :
    CompactSpace (closure (⋃ i, S i)) :=
  isCompact_iff_compactSpace.1 <| Pi.isCompact_closure_iff.2 (hS · |>.isCompact_closure)

/-- When the functions of `⋃ i, S i` are bounded at every point, the evaluations `t ↦ t x` are
integrable under every finite measure on the closure of `⋃ i, S i`. -/
private lemma integrable_eval_closure_iUnion [MeasurableSpace (closure (⋃ i, S i))]
    [BorelSpace (closure (⋃ i, S i))]
    (hS : ∀ x, Bornology.IsBounded ((fun s : X → ℝ ↦ s x) '' ⋃ i, S i))
    (ν : FiniteMeasure (closure (⋃ i, S i))) (x : X) :
    Integrable (fun t : closure (⋃ i, S i) ↦ (t : X → ℝ) x) (ν : Measure _) :=
  have := compactSpace_closure_iUnion hS
  ((continuous_apply x).comp continuous_subtypeVal).integrable_of_hasCompactSupport
    (.of_compactSpace _)

/-- **Intersections with a common Slater point** [EVR26, Note 56, Corollary 8]. Let every point be
charged by a law of `finSuppConstraintLaws (⋃ i, G i)`, the laws of the intersection of the nulls
of the `G i`. Let every constraint of `G i` be `ℓ + c • s` with `ℓ` in a vector space `L i` of
functions, `c ≥ 0` and `s ∈ S i`, where the functions of `⋃ i, S i` are bounded at every point. Let
`p` and `q'` be laws of `finSuppConstraintLaws (⋃ i, L i)`, that is finitely supported probability
laws under which the members of every `L i` have nonpositive, hence zero, means, with
`∑ x, p x * s x ≤ -1` for every `s ∈ S i` and every `i` (a common uniform Slater point) and
`⨆ i, L i` restricting injectively to the support of `q'`. Equip the closure of `⋃ i, S i`, for
the topology of pointwise convergence, with its Borel σ-algebra. Then every finitary bet `f` of
`⋃ i, G i` is at most `1 + ℓ + ∫ s ∂ν(s)` at every point, for some parameter `(ℓ, ν)` of
`generatorParams (⨆ i, L i)` on this closure, with `ν` of mass at most `1`. -/
theorem exists_le_ofReal_generatorMixture_of_mem_finitaryBets_iUnion
    [MeasurableSpace (closure (⋃ i, S i))] [BorelSpace (closure (⋃ i, S i))]
    (hC : ∀ x, ∃ q ∈ finSuppConstraintLaws (⋃ i, G i), 0 < q x)
    (hG : ∀ i, ∀ g ∈ G i, ∃ ℓ ∈ L i, ∃ c : ℝ≥0, ∃ s ∈ S i, g = ℓ + c • s)
    (hS : ∀ x, Bornology.IsBounded ((fun s : X → ℝ ↦ s x) '' ⋃ i, S i))
    (hp : p ∈ finSuppConstraintLaws (⋃ i, (L i : Set (X → ℝ))))
    (hps : ∀ i, ∀ s ∈ S i, (p.sum fun x a ↦ a * s x) ≤ -1)
    (hq' : q' ∈ finSuppConstraintLaws (⋃ i, (L i : Set (X → ℝ))))
    (hLq' : ∀ ℓ ∈ ⨆ i, L i, (∀ x ∈ q'.support, ℓ x = 0) → ℓ = 0)
    (hf : f ∈ finitaryBets (⋃ i, G i)) :
    ∃ θ ∈ generatorParams (⨆ i, L i) ((↑) : closure (⋃ i, S i) → X → ℝ), θ.2.mass ≤ 1 ∧
      ∀ x, f x ≤
        ENNReal.ofReal (generatorMixture ((↑) : closure (⋃ i, S i) → X → ℝ) θ.1 θ.2 x) := by
  -- the closure is compact by Tychonoff's theorem, and the evaluations are continuous on it
  have := compactSpace_closure_iUnion hS
  have hs (x : X) : Continuous fun t : closure (⋃ i, S i) ↦ (t : X → ℝ) x :=
    (continuous_apply x).comp continuous_subtypeVal
  -- the Slater inequality passes to the closure
  have hps' (t : closure (⋃ i, S i)) : (p.sum fun x a ↦ a * (t : X → ℝ) x) ≤ -1 :=
    le_on_closure (fun s hs ↦ let ⟨i, hi⟩ := mem_iUnion.1 hs; hps i s hi)
      (continuous_finsetSum _ fun x _ ↦ continuous_const.mul (continuous_apply x)).continuousOn
      continuousOn_const t.property
  -- every constraint is `ℓ + c • s` with `ℓ ∈ ⨆ i, L i` and `s` in the closure
  have hG' (g : X → ℝ) (hg : g ∈ ⋃ i, G i) : ∃ ℓ ∈ ⨆ i, L i, ∃ (c : ℝ≥0)
      (t : closure (⋃ i, S i)), g = ℓ + c • (t : X → ℝ) := by
    obtain ⟨i, hg⟩ := mem_iUnion.1 hg
    obtain ⟨ℓ, hℓ, c, s, hsS, rfl⟩ := hG i g hg
    exact ⟨ℓ, Submodule.mem_iSup_of_mem i hℓ, c, ⟨s, subset_closure (mem_iUnion.2 ⟨i, hsS⟩)⟩,
      rfl⟩
  rw [← finSuppConstraintLaws_coe_iSup] at hp hq'
  obtain ⟨θ, hθ, hθf⟩ :=
    exists_le_ofReal_generatorMixture_of_mem_finitaryBets hC hs hG' hp hps' hq' hLq' hf
  exact ⟨θ, hθ, mass_le_one_of_mem_generatorParams hp hps' hθ
    (integrable_eval_closure_iUnion hS θ.2), hθf⟩

/-- **The finitary bets of an intersection with a common Slater point**, the form of
[EVR26, Note 56, Theorem 4 (iii)] given by [EVR26, Note 56, Corollary 8]. Under the hypotheses of
`exists_le_ofReal_generatorMixture_of_mem_finitaryBets_iUnion`, if moreover the members of every
`L i` have mean zero and those of every `S i` a nonpositive mean under the laws of
`finSuppConstraintLaws (⋃ i, G i)`, a function `f : X → ℝ≥0∞` is a finitary bet of `⋃ i, G i` if
and only if it is at most `1 + ℓ + ∫ s ∂ν(s)` at every point, for some parameter `(ℓ, ν)` of
`generatorParams (⨆ i, L i)` on the closure of `⋃ i, S i`. -/
theorem mem_finitaryBets_iUnion_iff_exists_le_ofReal_generatorMixture
    [MeasurableSpace (closure (⋃ i, S i))] [BorelSpace (closure (⋃ i, S i))]
    (hC : ∀ x, ∃ q ∈ finSuppConstraintLaws (⋃ i, G i), 0 < q x)
    (hG : ∀ i, ∀ g ∈ G i, ∃ ℓ ∈ L i, ∃ c : ℝ≥0, ∃ s ∈ S i, g = ℓ + c • s)
    (hS : ∀ x, Bornology.IsBounded ((fun s : X → ℝ ↦ s x) '' ⋃ i, S i))
    (hL : ∀ i, ∀ ℓ ∈ L i, ∀ q ∈ finSuppConstraintLaws (⋃ i, G i), (q.sum fun x a ↦ a * ℓ x) = 0)
    (hsG : ∀ i, ∀ s ∈ S i, ∀ q ∈ finSuppConstraintLaws (⋃ i, G i),
      (q.sum fun x a ↦ a * s x) ≤ 0)
    (hp : p ∈ finSuppConstraintLaws (⋃ i, (L i : Set (X → ℝ))))
    (hps : ∀ i, ∀ s ∈ S i, (p.sum fun x a ↦ a * s x) ≤ -1)
    (hq' : q' ∈ finSuppConstraintLaws (⋃ i, (L i : Set (X → ℝ))))
    (hLq' : ∀ ℓ ∈ ⨆ i, L i, (∀ x ∈ q'.support, ℓ x = 0) → ℓ = 0) :
    f ∈ finitaryBets (⋃ i, G i) ↔
      ∃ θ ∈ generatorParams (⨆ i, L i) ((↑) : closure (⋃ i, S i) → X → ℝ), ∀ x, f x ≤
        ENNReal.ofReal (generatorMixture ((↑) : closure (⋃ i, S i) → X → ℝ) θ.1 θ.2 x) := by
  refine ⟨fun hf ↦ ?_, fun ⟨θ, hθ, hfθ⟩ ↦ mem_finitaryBets_of_le hfθ
    (ofReal_generatorMixture_mem_finitaryBets (fun ℓ hℓ q hq ↦ ?_) (fun t q hq ↦ ?_) hθ fun x ↦ ?_)⟩
  · obtain ⟨θ, hθ, -, hθf⟩ :=
      exists_le_ofReal_generatorMixture_of_mem_finitaryBets_iUnion hC hG hS hp hps hq' hLq' hf
    exact ⟨θ, hθ, hθf⟩
  · -- the members of `⨆ i, L i` have mean zero, as sums of members of the `L i`
    have hqL : q ∈ finSuppConstraintLaws ((⨆ i, L i : Submodule ℝ (X → ℝ)) : Set (X → ℝ)) := by
      rw [finSuppConstraintLaws_coe_iSup]
      obtain ⟨hq0, hq1, -⟩ := mem_finSuppConstraintLaws_iff.1 hq
      exact mem_finSuppConstraintLaws_iff.2
        ⟨hq0, hq1, fun ℓ hℓ ↦ let ⟨i, hi⟩ := mem_iUnion.1 hℓ; (hL i ℓ hi q hq).le⟩
    exact sum_mul_eq_zero_of_mem_finSuppConstraintLaws hqL hℓ (neg_mem hℓ)
  · -- the valid cone is closed, so it contains the closure of `⋃ i, S i`
    refine mem_finitaryValidCone_iff.1 ((finitaryValidCone (⋃ i, G i)).isClosed.closure_subset_iff.2
      (iUnion_subset fun i s hs ↦ mem_finitaryValidCone_iff.2 (hsG i s hs)) t.property) q hq
  · exact integrable_eval_closure_iUnion hS θ.2 x

end Intersection

/-! ### Mean zero and second moment at most `σ2` -/

section MeanZeroSecondMoment

variable {σ2 : ℝ}

/-- Every point of `ℝ` is charged by a finitely supported law with mean `0` and second moment at
most `σ2 > 0`. -/
private lemma exists_mem_finSuppConstraintLaws_id_neg_id_union_sq_sub (hσ2 : 0 < σ2) (x : ℝ) :
    ∃ q ∈ finSuppConstraintLaws (({id, -id} : Set (ℝ → ℝ)) ∪ {fun x ↦ x ^ 2 - σ2}), 0 < q x := by
  rcases eq_or_ne x 0 with rfl | hx
  · -- the Dirac mass at `0`
    obtain ⟨q, hq, hq0, -⟩ := exists_mem_finSuppConstraintLaws_of_sum
      (G := ({id, -id} : Set (ℝ → ℝ)) ∪ {fun x ↦ x ^ 2 - σ2}) (A := {(0 : ℝ)}) (w := 1)
      (by simp) (by simp) fun g hg ↦ by rcases hg with (rfl | rfl) | rfl <;> simp [hσ2.le]
    exact ⟨q, hq, by simp [hq0 0 (Finset.mem_singleton_self 0)]⟩
  -- the law with masses `σ2 / (σ2 + x ^ 2)` at `x` and `x ^ 2 / (σ2 + x ^ 2)` at `-σ2 / x`
  have hd : 0 < σ2 + x ^ 2 := by positivity
  have hxy : x ≠ -σ2 / x := fun h ↦ by
    rw [eq_div_iff hx] at h
    nlinarith [sq_nonneg x]
  set w : ℝ → ℝ := fun z ↦ if z = x then σ2 / (σ2 + x ^ 2) else x ^ 2 / (σ2 + x ^ 2)
  have hwx : w x = σ2 / (σ2 + x ^ 2) := by simp [w]
  have hwy : w (-σ2 / x) = x ^ 2 / (σ2 + x ^ 2) := by simp [w, hxy.symm]
  obtain ⟨q, hq, hqw, -⟩ := exists_mem_finSuppConstraintLaws_of_sum
    (G := ({id, -id} : Set (ℝ → ℝ)) ∪ {fun x ↦ x ^ 2 - σ2}) (A := {x, -σ2 / x}) (w := w)
    (fun z _ ↦ by simp only [w]; split_ifs <;> positivity)
    (by rw [Finset.sum_pair hxy, hwx, hwy]; field_simp)
    fun g hg ↦ by
      rw [Finset.sum_pair hxy, hwx, hwy]
      -- the means of `x`, `-x` and `x ^ 2 - σ2` are `0`
      refine le_of_eq ?_
      rcases hg with (rfl | rfl) | rfl <;> simp only [id_eq, Pi.neg_apply] <;> field_simp <;> ring
  exact ⟨q, hq, by rw [hqw x (Finset.mem_insert_self _ _), hwx]; positivity⟩

/-- The constraints `x`, `-x` and `x ^ 2 - σ2`, for `σ2 > 0`, are `ℓ + c • (x ^ 2 / σ2 - 1)` with
`ℓ ∈ ℝ ∙ id` and `c ≥ 0`. -/
private lemma exists_eq_add_smul_sq_div_sub_one (hσ2 : 0 < σ2) {g : ℝ → ℝ}
    (hg : g ∈ ({id, -id} : Set (ℝ → ℝ)) ∪ {fun x ↦ x ^ 2 - σ2}) :
    ∃ ℓ ∈ ℝ ∙ (id : ℝ → ℝ), ∃ c : ℝ≥0, g = ℓ + c • fun x ↦ x ^ 2 / σ2 - 1 := by
  rcases hg with (rfl | rfl) | rfl
  · exact ⟨id, Submodule.mem_span_singleton_self _, 0, by simp⟩
  · exact ⟨-id, neg_mem (Submodule.mem_span_singleton_self _), 0, by simp⟩
  · -- `x ^ 2 - σ2 = σ2 • (x ^ 2 / σ2 - 1)`
    refine ⟨0, zero_mem _, σ2.toNNReal, funext fun x ↦ ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, NNReal.smul_def, Real.coe_toNNReal _ hσ2.le,
      Pi.zero_apply, zero_add, smul_eq_mul]
    field_simp

/-- Under a finitely supported law with mean zero and second moment at most `σ2`, the members of
`ℝ ∙ id` have mean zero. -/
private lemma sum_mul_eq_zero_of_mem_span_id {q : ℝ →₀ ℝ}
    (hq : q ∈ finSuppConstraintLaws (({id, -id} : Set (ℝ → ℝ)) ∪ {fun x ↦ x ^ 2 - σ2}))
    {ℓ : ℝ → ℝ} (hℓ : ℓ ∈ ℝ ∙ (id : ℝ → ℝ)) : (q.sum fun x a ↦ a * ℓ x) = 0 := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hℓ
  have h := sum_mul_eq_zero_of_mem_finSuppConstraintLaws (g := id) hq (by simp) (by simp)
  simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← Finsupp.mul_sum, h, mul_zero]

/-- Under a finitely supported law with second moment at most `σ2 > 0`, the function
`x ^ 2 / σ2 - 1` has a nonpositive mean. -/
private lemma sum_mul_sq_div_sub_one_nonpos (hσ2 : 0 < σ2) {q : ℝ →₀ ℝ}
    (hq : q ∈ finSuppConstraintLaws (({id, -id} : Set (ℝ → ℝ)) ∪ {fun x ↦ x ^ 2 - σ2})) :
    (q.sum fun x a ↦ a * (x ^ 2 / σ2 - 1)) ≤ 0 := by
  -- `x ^ 2 / σ2 - 1 = σ2⁻¹ (x ^ 2 - σ2)`
  have h : (fun x a ↦ a * (x ^ 2 / σ2 - 1)) = fun x a ↦ σ2⁻¹ * (a * (x ^ 2 - σ2)) := by
    ext
    field_simp
  rw [h, ← Finsupp.mul_sum]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hσ2.le)
    ((mem_finSuppConstraintLaws_iff.1 hq).2.2 _ (mem_union_right _ rfl))

/-- The Dirac mass at `0` is a law under which the members of `ℝ ∙ id` have mean zero, and
`x ^ 2 / σ2 - 1` has mean `-1`. -/
private lemma exists_mem_finSuppConstraintLaws_span_id_sum_eq_neg_one :
    ∃ p ∈ finSuppConstraintLaws ((ℝ ∙ (id : ℝ → ℝ) : Submodule ℝ (ℝ → ℝ)) : Set (ℝ → ℝ)),
      (p.sum fun x a ↦ a * (x ^ 2 / σ2 - 1)) = -1 := by
  obtain ⟨p, hp, -, hpκ, -⟩ := exists_mem_finSuppConstraintLaws_of_sum
    (G := ((ℝ ∙ (id : ℝ → ℝ) : Submodule ℝ (ℝ → ℝ)) : Set (ℝ → ℝ)))
    (A := {(0 : ℝ)}) (w := 1) (by simp) (by simp) fun g hg ↦ by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hg
      simp
  exact ⟨p, hp, by rw [hpκ]; simp⟩

/-- The law `(δ 1 + δ (-1)) / 2` is a law under which the members of `ℝ ∙ id` have mean zero, and
`ℝ ∙ id` restricts injectively to its support. -/
private lemma exists_mem_finSuppConstraintLaws_span_id_eq_zero :
    ∃ q' ∈ finSuppConstraintLaws ((ℝ ∙ (id : ℝ → ℝ) : Submodule ℝ (ℝ → ℝ)) : Set (ℝ → ℝ)),
      ∀ ℓ ∈ ℝ ∙ (id : ℝ → ℝ), (∀ x ∈ q'.support, ℓ x = 0) → ℓ = 0 := by
  obtain ⟨q', hq', hq'w, -, -⟩ := exists_mem_finSuppConstraintLaws_of_sum
    (G := ((ℝ ∙ (id : ℝ → ℝ) : Submodule ℝ (ℝ → ℝ)) : Set (ℝ → ℝ)))
    (A := {1, -1}) (w := fun _ ↦ 1 / 2) (by norm_num) (by norm_num [Finset.sum_pair])
    fun g hg ↦ by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hg
      norm_num [Finset.sum_pair]
  refine ⟨q', hq', fun ℓ hℓ h0 ↦ ?_⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hℓ
  have h1 := h0 1 (Finsupp.mem_support_iff.2 (by rw [hq'w 1 (by simp)]; norm_num))
  simp only [Pi.smul_apply, id_eq, smul_eq_mul, mul_one] at h1
  rw [h1, zero_smul]

/-- **The mean-zero laws with second moment at most `σ2`** (the first example after
[EVR26, Note 56, Corollary 8], there for `σ2 = 1`). On `ℝ`, for `σ2 > 0`, a function
`f : ℝ → ℝ≥0∞` is a finitary bet of the constraints `x`, `-x` (mean zero) and `x ^ 2 - σ2` (second
moment at most `σ2`) if and only if it is at most `1 + a x + b (x ^ 2 / σ2 - 1)` at every point,
for some `b ∈ [0, 1]` and some `a` with `σ2 a ^ 2 ≤ 4 b (1 - b)`. -/
theorem mem_finitaryBets_id_neg_id_union_sq_sub_iff (hσ2 : 0 < σ2) {f : ℝ → ℝ≥0∞} :
    f ∈ finitaryBets (({id, -id} : Set (ℝ → ℝ)) ∪ {fun x ↦ x ^ 2 - σ2}) ↔
      ∃ a b : ℝ, b ∈ Icc 0 1 ∧ σ2 * a ^ 2 ≤ 4 * b * (1 - b) ∧
        ∀ x, f x ≤ ENNReal.ofReal (1 + a * x + b * (x ^ 2 / σ2 - 1)) := by
  -- Step 1: the intersection of the nulls of `{x, -x}` and `{x ^ 2 - σ2}`, with the compensators
  -- `ℝ ∙ id` and the normalized generator `s₀ = x ^ 2 / σ2 - 1` for both, the Slater point `δ 0`
  -- and the law `(δ 1 + δ (-1)) / 2`, on which `ℝ ∙ id` is injective
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℝ → ℝ, s₀ = fun x ↦ x ^ 2 / σ2 - 1 := ⟨_, rfl⟩
  set G : Bool → Set (ℝ → ℝ) := fun b ↦ bif b then {id, -id} else {fun x ↦ x ^ 2 - σ2}
  have hGU : ⋃ b, G b = ({id, -id} : Set (ℝ → ℝ)) ∪ {fun x ↦ x ^ 2 - σ2} := union_eq_iUnion.symm
  have hG (b : Bool) (g : ℝ → ℝ) (hg : g ∈ G b) : ∃ ℓ ∈ ℝ ∙ (id : ℝ → ℝ), ∃ c : ℝ≥0,
      ∃ s ∈ ({s₀} : Set (ℝ → ℝ)), g = ℓ + c • s := by
    obtain ⟨ℓ, hℓ, c, h⟩ := exists_eq_add_smul_sq_div_sub_one hσ2 (g := g)
      (by rw [← hGU]; exact mem_iUnion.2 ⟨b, hg⟩)
    exact ⟨ℓ, hℓ, c, s₀, mem_singleton s₀, by rw [hs₀]; exact h⟩
  have hS (x : ℝ) : Bornology.IsBounded ((fun s : ℝ → ℝ ↦ s x) '' ⋃ _ : Bool, {s₀}) := by
    simp
  have hsG (_ : Bool) (s : ℝ → ℝ) (hs : s ∈ ({s₀} : Set (ℝ → ℝ))) (q : ℝ →₀ ℝ)
      (hq : q ∈ finSuppConstraintLaws (⋃ b, G b)) : (q.sum fun x a ↦ a * s x) ≤ 0 := by
    rw [hGU] at hq
    rw [mem_singleton_iff.1 hs, hs₀]
    exact sum_mul_sq_div_sub_one_nonpos hσ2 hq
  obtain ⟨p, hp, hpκ⟩ := exists_mem_finSuppConstraintLaws_span_id_sum_eq_neg_one (σ2 := σ2)
  have hps (_ : Bool) (s : ℝ → ℝ) (hs : s ∈ ({s₀} : Set (ℝ → ℝ))) :
      (p.sum fun x a ↦ a * s x) ≤ -1 := by
    rw [mem_singleton_iff.1 hs, hs₀]
    exact hpκ.le
  obtain ⟨q', hq', hLq'⟩ := exists_mem_finSuppConstraintLaws_span_id_eq_zero
  -- Step 2: the class of [EVR26, Note 56, Corollary 8], on the closure of `{s₀}`
  let : MeasurableSpace (closure (⋃ _ : Bool, ({s₀} : Set (ℝ → ℝ)))) := borel _
  have : BorelSpace (closure (⋃ _ : Bool, ({s₀} : Set (ℝ → ℝ)))) := ⟨rfl⟩
  rw [← hGU, mem_finitaryBets_iUnion_iff_exists_le_ofReal_generatorMixture (L := fun _ ↦ _)
    (S := fun _ ↦ _)
    (fun x ↦ by rw [hGU]; exact exists_mem_finSuppConstraintLaws_id_neg_id_union_sq_sub hσ2 x)
    hG hS (fun _ ℓ hℓ q hq ↦ sum_mul_eq_zero_of_mem_span_id (by rwa [hGU] at hq) hℓ) hsG
    (by rwa [iUnion_const]) hps (by rwa [iUnion_const])
    fun ℓ hℓ ↦ hLq' ℓ (by rwa [iSup_const] at hℓ)]
  -- Step 3: its members are `1 + a x + b s₀ x`, with `b` the mass of the measure
  have hT (x : ℝ) (t : closure (⋃ _ : Bool, ({s₀} : Set (ℝ → ℝ)))) : (t : ℝ → ℝ) x = s₀ x := by
    have h : (t : ℝ → ℝ) ∈ ({s₀} : Set (ℝ → ℝ)) := by
      simpa only [iUnion_const, closure_singleton] using t.property
    rw [mem_singleton_iff.1 h]
  -- Step 4: the members are nonnegative when the discriminant of `(b / σ2) x ^ 2 + a x + (1 - b)`
  -- is nonpositive, that is `σ2 a ^ 2 ≤ 4 b (1 - b)`
  have hquad (a b x : ℝ) :
      1 + a * x + b * (x ^ 2 / σ2 - 1) = b / σ2 * (x * x) + a * x + (1 - b) := by
    ring
  have hdisc (a b : ℝ) : discrim (b / σ2) a (1 - b) ≤ 0 ↔ σ2 * a ^ 2 ≤ 4 * b * (1 - b) := by
    have h4 : 4 * (b / σ2) * (1 - b) = 4 * b * (1 - b) / σ2 := by ring
    rw [discrim, sub_nonpos, h4, le_div_iff₀' hσ2]
  refine ⟨fun ⟨θ, hθ, hfθ⟩ ↦ ?_, fun ⟨a, b, ⟨hb0, hb1⟩, hab, hf⟩ ↦ ?_⟩
  · -- Step 5: a parameter `(a • id, ν)` of the class gives `a` and `b = ν.mass`
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 ((iSup_const_le :
      ⨆ _ : Bool, (ℝ ∙ (id : ℝ → ℝ) : Submodule ℝ (ℝ → ℝ)) ≤ ℝ ∙ id) θ.1.property)
    have hx (x : ℝ) :
        generatorMixture ((↑) : closure (⋃ _ : Bool, ({s₀} : Set (ℝ → ℝ))) → ℝ → ℝ) θ.1 θ.2 x =
          1 + a * x + θ.2.mass * (x ^ 2 / σ2 - 1) := by
      rw [generatorMixture_apply_of_forall_eq (hT x), ← ha, congrFun hs₀ x]
      simp only [Pi.smul_apply, id_eq, smul_eq_mul]
    have hab := (hdisc a θ.2.mass).1 (discrim_le_zero fun x ↦
      (mem_generatorParams_iff.1 hθ x).trans_eq (by rw [hx, hquad]))
    refine ⟨a, θ.2.mass, ⟨θ.2.mass.coe_nonneg, ?_⟩, hab, fun x ↦ (hfθ x).trans_eq (by rw [hx])⟩
    nlinarith [mul_nonneg hσ2.le (sq_nonneg a), θ.2.mass.coe_nonneg]
  -- Step 6: the parameter `(a • id, b • δ s₀)` gives `1 + a x + b (x ^ 2 / σ2 - 1)`
  have hℓ : a • (id : ℝ → ℝ) ∈ ⨆ _ : Bool, (ℝ ∙ (id : ℝ → ℝ) : Submodule ℝ (ℝ → ℝ)) := by
    rw [iSup_const]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  let t₀ : closure (⋃ _ : Bool, ({s₀} : Set (ℝ → ℝ))) :=
    ⟨s₀, subset_closure (mem_iUnion.2 ⟨true, mem_singleton s₀⟩)⟩
  let ν : FiniteMeasure (closure (⋃ _ : Bool, ({s₀} : Set (ℝ → ℝ)))) :=
    ⟨b.toNNReal • Measure.dirac t₀, inferInstance⟩
  have hν : (ν.mass : ℝ) = b := by
    have h : ν.mass = b.toNNReal := by
      rw [← ENNReal.coe_inj, FiniteMeasure.ennreal_mass]
      simp [ν]
    rw [h, Real.coe_toNNReal _ hb0]
  have hx (x : ℝ) :
      generatorMixture ((↑) : closure (⋃ _ : Bool, ({s₀} : Set (ℝ → ℝ))) → ℝ → ℝ) (a • id) ν x =
        1 + a * x + b * (x ^ 2 / σ2 - 1) := by
    rw [generatorMixture_apply_of_forall_eq (hT x), hν, congrFun hs₀ x]
    simp only [Pi.smul_apply, id_eq, smul_eq_mul]
  refine ⟨(⟨a • id, hℓ⟩, ν), mem_generatorParams_iff.2 fun x ↦ ?_,
    fun x ↦ (hf x).trans_eq (by rw [hx])⟩
  rw [hx, hquad]
  exact LMLExplore.quadratic_nonneg_of_discrim_le_zero (div_nonneg hb0 hσ2.le) (sub_nonneg.2 hb1)
    ((hdisc a b).2 hab) x

end MeanZeroSecondMoment

end ProbabilityTheory
