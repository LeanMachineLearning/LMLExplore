/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.ConstraintNull.Finitary.CompleteClass
public import LMLExplore.EValues.Numeraire.Completion
import LMLExplore.MeasureTheory.Measure.Weighted

/-!
# Compact families of constraints: the largest e-power, and completions into the null

Let `X` be a measurable space, `s t`, `t ∈ T`, a family of real functions on `X` (the normalized
generators) that is continuous in the parameter `t` of a compact space `T`, and `L` a vector space
of functions on `X` (the compensators), in the setting of
`LMLExplore.EValues.ConstraintNull.Finitary.CompleteClass`. In that setting every e-variable for
the null that the constraints generate is at most a member `1 + ℓ + ∫ s t ∂ν ≥ 0`, with `ℓ ∈ L` and
`ν` a finite measure on `T`, of the class `ProbabilityTheory.generatorMixture s ℓ ν`. This file
proves two parts of the dual formula for that null.

* The largest e-power is attained in the class, for every finite measure `Q`.
* The null of the constraints `L ∪ {s t | t ∈ T}` has *completions*
  (`ProbabilityTheory.HasCompletions`): a finite measure `μ` under which the means of the
  e-variables are at most some `a < 1`, and that integrates a function `H` that bounds the
  constraints, is at most a member of the null. This is the hypothesis of the dual formula
  `klInf = maxEPower` of `LMLExplore.EValues.Numeraire.Completion`.

## Main statements

* `ProbabilityTheory.isGreatest_maxEPower_generatorMixture`: the largest e-power of the null is the
  maximum of the e-powers of the members of the class (part of [EVR26, Note 72, Theorem 5]).
* `ProbabilityTheory.exists_mem_constraintNull_le_of_forall_lintegral_lt_one`: a finite measure that
  integrates the constraints, with integrals of the `s t` continuous in `t` and `(t, x) ↦ s t x`
  integrable under its products with the finite measures on `T`, and under which every member of the
  class has a mean less than `1`, is at most a member of the null.
* `ProbabilityTheory.hasCompletions_constraintNull_union_range`: for `T` metrizable, the null has
  completions of the measures that integrate a function `H` with `|s t| ≤ H` for every `t`, and
  `|ℓ| ≤ C H`, for some `C`, for every `ℓ ∈ L`.

## Implementation notes

*Completion.* The measure `μ` is added to `X` as one more point: a function `f` on `X` is extended
to `Option X` by the value `∫ f ∂μ` at `none`. If no finitely supported measure of mass less than
`1 - μ X` corrected the means of the constraints under `μ`, the function equal to `1 - μ X` at
`none` and to `-1` on `X` would have nonpositive means under the finitely supported laws of the
extended constraints. By `ProbabilityTheory.exists_le_add_integral_of_forall_sum_mul_nonpos` on
`Option X`, the extension of some `ℓ + ∫ s t ∂ν` would then be above it, and `1 + ℓ + ∫ s t ∂ν`
would be a member of the class with mean at least `1` under `μ`. The mass that the correction leaves
is given to the Slater point `p`, under which the constraints have nonpositive means.

The file is adapted from
`EValuesResearch/ForLMLExplore/EValues/ConstraintNull/Finitary/Completion.lean` and
`EValuesResearch/Results/InfiniteConstraints/Compact.lean` in `RemyDegenne/evalues_research` at
commit `6db2ef6`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 72, *The dual formula for KL_inf with infinitely many constraints*.
-/

public section

open MeasureTheory Set Function
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {X T : Type*} [MeasurableSpace X] {s : T → X → ℝ} {L : Submodule ℝ (X → ℝ)}
  {p q' : X →₀ ℝ} {μ : Measure X}

/-! ### Extension of the constraints by their integrals -/

/-- The extension of a function `f` on `X` to `Option X` by its integral under `μ`. -/
private noncomputable def extend (μ : Measure X) (f : X → ℝ) (o : Option X) : ℝ :=
  o.elim (∫ x, f x ∂μ) f

private lemma extend_none (f : X → ℝ) : extend μ f none = ∫ x, f x ∂μ := rfl

private lemma extend_some (f : X → ℝ) (x : X) : extend μ f (some x) = f x := rfl

/-- The extension by the integral, as a linear map on a space of integrable functions. -/
private noncomputable def extendₗ (hLμ : ∀ ℓ ∈ L, Integrable ℓ μ) : L →ₗ[ℝ] (Option X → ℝ) where
  toFun ℓ := extend μ ℓ
  map_add' ℓ₁ ℓ₂ := by
    ext (_ | x)
    · simp only [extend_none, Submodule.coe_add, Pi.add_apply]
      exact integral_add (hLμ _ ℓ₁.property) (hLμ _ ℓ₂.property)
    · rfl
  map_smul' c ℓ := by
    ext (_ | x)
    · simp only [extend_none, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      exact integral_const_mul c _
    · rfl

private lemma extendₗ_apply (hLμ : ∀ ℓ ∈ L, Integrable ℓ μ) (ℓ : L) :
    extendₗ hLμ ℓ = extend μ ℓ := rfl

/-- A law of `finSuppConstraintLaws L`, seen on `Option X`. -/
private lemma embDomain_some_mem_finSuppConstraintLaws (hLμ : ∀ ℓ ∈ L, Integrable ℓ μ)
    (hp : p ∈ finSuppConstraintLaws (L : Set (X → ℝ))) :
    p.embDomain Embedding.some ∈
      finSuppConstraintLaws (LinearMap.range (extendₗ hLμ) : Set (Option X → ℝ)) := by
  obtain ⟨hp0, hp1, hpL⟩ := mem_finSuppConstraintLaws_iff.1 hp
  refine mem_finSuppConstraintLaws_iff.2 ⟨?_, by rwa [Finsupp.sum_embDomain], ?_⟩
  · rintro (_ | x)
    · rw [Finsupp.embDomain_of_notMem_range _ _ _ (by simp)]
    · exact (hp0 x).trans_eq (Finsupp.embDomain_apply_self Embedding.some p x).symm
  · rintro _ ⟨ℓ, rfl⟩
    rw [Finsupp.sum_embDomain]
    exact hpL ℓ ℓ.property

variable [MeasurableSpace T] [TopologicalSpace T] [CompactSpace T] [BorelSpace T]

/-! ### Completion into the null -/

/-- **Separation step of the completion.** Some law on `Option X`, under which the extensions of the
members of `L` and of the `s t` have nonpositive means, gives a mass to `X` that is less than
`1 - μ X` times its mass at `none`. -/
private lemma exists_mem_finSuppConstraintLaws_extend [T2Space T] [IsFiniteMeasure μ]
    (hs : ∀ x, Continuous fun t ↦ s t x) (hp : p ∈ finSuppConstraintLaws (L : Set (X → ℝ)))
    (hps : ∀ t, (p.sum fun x a ↦ a * s t x) ≤ -1)
    (hq' : q' ∈ finSuppConstraintLaws (L : Set (X → ℝ)))
    (hLq' : ∀ ℓ ∈ L, (∀ x ∈ q'.support, ℓ x = 0) → ℓ = 0)
    (hLμ : ∀ ℓ ∈ L, Integrable ℓ μ) (hsμ : Continuous fun t ↦ ∫ x, s t x ∂μ)
    (hint : ∀ ν : FiniteMeasure T, Integrable (uncurry s) ((ν : Measure T).prod μ))
    (hμ : ∀ θ ∈ generatorParams L s,
      ∫⁻ x, ENNReal.ofReal (generatorMixture s θ.1 θ.2 x) ∂μ < 1) :
    ∃ q ∈ finSuppConstraintLaws ((LinearMap.range (extendₗ hLμ) : Set (Option X → ℝ)) ∪
        range fun t ↦ extend μ (s t)),
      0 < q.sum fun o a ↦ a * o.elim (1 - μ.real univ) fun _ ↦ -1 := by
  classical
  by_contra! h
  -- otherwise the extension of some `ℓ + ∫ s t ∂ν` is at least `1 - μ X` at `none` and `-1` on `X`
  obtain ⟨_, ⟨ℓ, rfl⟩, ν, hν⟩ := exists_le_add_integral_of_forall_sum_mul_nonpos
    (p := p.embDomain Embedding.some) (q' := q'.embDomain Embedding.some)
    (by rintro (_ | x); exacts [hsμ, hs x]) (embDomain_some_mem_finSuppConstraintLaws hLμ hp)
    (fun t ↦ by rw [Finsupp.sum_embDomain]; exact hps t)
    (embDomain_some_mem_finSuppConstraintLaws hLμ hq')
    (by
      rintro _ ⟨ℓ, rfl⟩ hℓ
      have : ℓ = 0 := Subtype.ext <| hLq' ℓ ℓ.property fun x hx ↦
        hℓ (some x) (by simpa [Finsupp.support_embDomain] using hx)
      rw [this, map_zero]) h
  -- and `1 + ℓ + ∫ s t ∂ν` is a member of the class with mean at least `1`
  have hθ : ((ℓ, ν) : L × FiniteMeasure T) ∈ generatorParams L s :=
    mem_generatorParams_iff.2 fun x ↦ by
      have hx : -1 ≤ (ℓ : X → ℝ) x + ∫ t, s t x ∂(ν : Measure T) := by
        simpa only [Option.elim_some, extendₗ_apply, extend_some] using hν (some x)
      rw [generatorMixture_apply]
      linarith
  have h0 : 1 - μ.real univ ≤ ∫ x, (ℓ : X → ℝ) x ∂μ + ∫ t, ∫ x, s t x ∂μ ∂(ν : Measure T) := by
    simpa only [Option.elim_none, extendₗ_apply, extend_none] using hν none
  have hℓ := hLμ _ ℓ.property
  refine (hμ _ hθ).not_ge ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_generatorMixture hℓ (hint ν))
    (ae_of_all _ (mem_generatorParams_iff.1 hθ)), ENNReal.one_le_ofReal,
    integral_generatorMixture hℓ (hint ν)]
  linarith

/-- Some finitely supported measure, of weights `b` and of mass less than `1 - μ X`, corrects the
means of the members of `L` and of the `s t` under `μ`. -/
private lemma exists_finsupp_integral_add_sum_nonpos [T2Space T] [IsFiniteMeasure μ]
    (hs : ∀ x, Continuous fun t ↦ s t x) (hp : p ∈ finSuppConstraintLaws (L : Set (X → ℝ)))
    (hps : ∀ t, (p.sum fun x a ↦ a * s t x) ≤ -1)
    (hq' : q' ∈ finSuppConstraintLaws (L : Set (X → ℝ)))
    (hLq' : ∀ ℓ ∈ L, (∀ x ∈ q'.support, ℓ x = 0) → ℓ = 0)
    (hLμ : ∀ ℓ ∈ L, Integrable ℓ μ) (hsμ : Continuous fun t ↦ ∫ x, s t x ∂μ)
    (hint : ∀ ν : FiniteMeasure T, Integrable (uncurry s) ((ν : Measure T).prod μ))
    (hμ : ∀ θ ∈ generatorParams L s,
      ∫⁻ x, ENNReal.ofReal (generatorMixture s θ.1 θ.2 x) ∂μ < 1) :
    ∃ b : X →₀ ℝ, (∀ x, 0 ≤ b x) ∧ (b.sum fun _ a ↦ a) < 1 - μ.real univ ∧
      ∀ g ∈ (L : Set (X → ℝ)) ∪ range s, ∫ x, g x ∂μ + (b.sum fun x a ↦ a * g x) ≤ 0 := by
  obtain ⟨q, hq, hpos⟩ :=
    exists_mem_finSuppConstraintLaws_extend hs hp hps hq' hLq' hLμ hsμ hint hμ
  obtain ⟨hq0, -, hqG⟩ := mem_finSuppConstraintLaws_iff.1 hq
  have hsum (F : Option X → ℝ) : (q.sum fun o a ↦ a * F o) =
      q none * F none + q.some.sum fun x a ↦ a * F (some x) :=
    Finsupp.sum_option_index q _ (by simp) (by intros; ring)
  have hb0 : 0 ≤ q.some.sum fun _ a ↦ a := Finset.sum_nonneg fun x _ ↦ hq0 (some x)
  rw [hsum] at hpos
  simp only [Option.elim_none, Option.elim_some, mul_neg, mul_one, Finsupp.sum_neg] at hpos
  have ha : 0 < q none := (hq0 none).lt_of_ne fun h ↦ by rw [← h] at hpos; linarith
  -- the weights on `X`, divided by the weight of `none`
  have hbsum (F : X → ℝ) : (((q none)⁻¹ • q.some).sum fun x a ↦ a * F x) =
      (q none)⁻¹ * q.some.sum fun x a ↦ a * F x := by
    rw [Finsupp.sum_smul_index (by simp), Finsupp.mul_sum]
    simp only [mul_assoc]
  refine ⟨(q none)⁻¹ • q.some, fun x ↦ ?_, ?_, fun g hg ↦ ?_⟩
  · rw [Finsupp.smul_apply, Finsupp.some_apply, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 ha.le) (hq0 _)
  · have h1 := hbsum fun _ ↦ 1
    simp only [mul_one] at h1
    rw [h1, inv_mul_lt_iff₀ ha]
    linarith
  · have hg' : extend μ g ∈ (LinearMap.range (extendₗ hLμ) : Set (Option X → ℝ)) ∪
        range fun t ↦ extend μ (s t) := by
      rcases hg with hg | ⟨t, rfl⟩
      exacts [.inl ⟨⟨g, hg⟩, extendₗ_apply hLμ _⟩, .inr ⟨t, rfl⟩]
    have h := hqG _ hg'
    rw [hsum] at h
    simp only [extend_none, extend_some] at h
    rw [hbsum, ← mul_le_mul_iff_right₀ ha, mul_add, mul_inv_cancel_left₀ ha.ne', mul_zero]
    exact h

/-- **Completion of a measure into a member of the null.** Let `L`, `s`, `p` and `q'` be as in
`isCompact_setOf_neg_one_le_add_integral`, with measurable `s t` and measurable members of `L`, on
a compact Hausdorff space `T`. Let `μ` be a finite measure that integrates the members of `L` and
the `s t`, with `t ↦ ∫ s t ∂μ` continuous and `(t, x) ↦ s t x` integrable under `ν.prod μ` for every
finite measure `ν` on `T`, and under which every member `1 + ℓ + ∫ s t ∂ν` of the class of the
normalized generators has a mean less than `1`. Then `μ` is at most a member of the null generated
by the members of `L` and the `s t`. -/
theorem exists_mem_constraintNull_le_of_forall_lintegral_lt_one [T2Space T] [IsFiniteMeasure μ]
    (hs : ∀ x, Continuous fun t ↦ s t x) (hsm : ∀ t, Measurable (s t))
    (hLm : ∀ ℓ ∈ L, Measurable ℓ) (hp : p ∈ finSuppConstraintLaws (L : Set (X → ℝ)))
    (hps : ∀ t, (p.sum fun x a ↦ a * s t x) ≤ -1)
    (hq' : q' ∈ finSuppConstraintLaws (L : Set (X → ℝ)))
    (hLq' : ∀ ℓ ∈ L, (∀ x ∈ q'.support, ℓ x = 0) → ℓ = 0)
    (hLμ : ∀ ℓ ∈ L, Integrable ℓ μ) (hsμ : ∀ t, Integrable (s t) μ)
    (hsμc : Continuous fun t ↦ ∫ x, s t x ∂μ)
    (hint : ∀ ν : FiniteMeasure T, Integrable (uncurry s) ((ν : Measure T).prod μ))
    (hμ : ∀ θ ∈ generatorParams L s,
      ∫⁻ x, ENNReal.ofReal (generatorMixture s θ.1 θ.2 x) ∂μ < 1) :
    ∃ P ∈ constraintNull ((L : Set (X → ℝ)) ∪ range s), μ ≤ P := by
  obtain ⟨b, hb0, hb1, hbG⟩ :=
    exists_finsupp_integral_add_sum_nonpos hs hp hps hq' hLq' hLμ hsμc hint hμ
  obtain ⟨hp0, hp1, hpL⟩ := mem_finSuppConstraintLaws_iff.1 hp
  -- the missing mass is given to `p`
  set c : ℝ := 1 - μ.real univ - b.sum fun _ a ↦ a with hc
  have hc0 : 0 ≤ c := by linarith
  set w : X →₀ ℝ := b + c • p
  have hsum (F : X → ℝ) : (w.sum fun x a ↦ a * F x) =
      (b.sum fun x a ↦ a * F x) + c * p.sum fun x a ↦ a * F x := by
    rw [Finsupp.sum_add_index' (by simp) (by intros; ring), Finsupp.sum_smul_index (by simp),
      Finsupp.mul_sum]
    simp only [mul_assoc]
  set ρ : Measure X := ∑ x : w.support, ENNReal.ofReal (w x) • Measure.dirac (x : X)
  have hρ {f : X → ℝ} (hf : Measurable f) : Integrable f ρ ∧
      ∫ x, f x ∂ρ = (b.sum fun x a ↦ a * f x) + c * p.sum fun x a ↦ a * f x := by
    refine ⟨LMLExplore.integrable_sum_smul_dirac hf.stronglyMeasurable
      (fun x : w.support ↦ w x) _, ?_⟩
    rw [LMLExplore.integral_sum_smul_dirac (w := fun x : w.support ↦ w x)
      (fun x ↦ add_nonneg (hb0 x) (mul_nonneg hc0 (hp0 x))) hf.stronglyMeasurable, ← hsum,
      Finsupp.sum]
    exact Finset.sum_coe_sort w.support fun x ↦ w x * f x
  have hρf : IsFiniteMeasure ρ :=
    (integrable_const_iff_isFiniteMeasure (one_ne_zero (α := ℝ))).1 (hρ measurable_const).1
  refine ⟨μ + ρ, mem_constraintNull_iff.2 ⟨⟨?_⟩, fun g hg ↦ ?_⟩, Measure.le_add_right le_rfl⟩
  · have h1 := (hρ (measurable_const (a := (1 : ℝ)))).2
    simp only [integral_const, smul_eq_mul, mul_one, hp1] at h1
    rw [← ENNReal.toReal_eq_one_iff, ← measureReal_def, measureReal_add_apply, h1, hc]
    ring
  · have hgm : Measurable g ∧ Integrable g μ ∧ (p.sum fun x a ↦ a * g x) ≤ 0 := by
      rcases hg with hg | ⟨t, rfl⟩
      exacts [⟨hLm g hg, hLμ g hg, hpL g hg⟩, ⟨hsm t, hsμ t, (hps t).trans (by norm_num)⟩]
    obtain ⟨hgm, hgμ, hgp⟩ := hgm
    refine ⟨hgμ.add_measure (hρ hgm).1, ?_⟩
    rw [integral_add_measure hgμ (hρ hgm).1, (hρ hgm).2, ← add_assoc]
    exact add_nonpos (hbG g hg) (mul_nonpos_of_nonneg_of_nonpos hc0 hgp)

/-- **The null of a compact family of constraints has completions.** Let `L`, `s`, `p` and `q'` be
as in `isCompact_setOf_neg_one_le_add_integral`, on a compact metrizable space `T`, with
`(t, x) ↦ s t x` measurable and bounded below by `m`, and measurable members of `L`. Let `H` be a
function with `|s t| ≤ H` for every `t`, and with a multiple above `|ℓ|` for every `ℓ ∈ L`. Then the
null generated by the members of `L` and the `s t` completes the measures integrating `H`, for every
measure `Q`. -/
theorem hasCompletions_constraintNull_union_range [TopologicalSpace.MetrizableSpace T] {m : ℝ}
    (hs : ∀ x, Continuous fun t ↦ s t x) (hsm : Measurable (uncurry s)) (hm : ∀ t x, m ≤ s t x)
    (hLm : ∀ ℓ ∈ L, Measurable ℓ) (hp : p ∈ finSuppConstraintLaws (L : Set (X → ℝ)))
    (hps : ∀ t, (p.sum fun x a ↦ a * s t x) ≤ -1)
    (hq' : q' ∈ finSuppConstraintLaws (L : Set (X → ℝ)))
    (hLq' : ∀ ℓ ∈ L, (∀ x ∈ q'.support, ℓ x = 0) → ℓ = 0) {H : X → ℝ}
    (hsH : ∀ t x, |s t x| ≤ H x) (hLH : ∀ ℓ ∈ L, ∃ C, ∀ x, |ℓ x| ≤ C * H x) (Q : Measure X) :
    HasCompletions Q (constraintNull ((L : Set (X → ℝ)) ∪ range s)) H := by
  refine hasCompletions_iff.2 fun μ _ _ hH ⟨a, ha, hμ⟩ ↦ ?_
  have hsm' (t : T) : Measurable (s t) := hsm.of_uncurry_left
  refine exists_mem_constraintNull_le_of_forall_lintegral_lt_one hs hsm' hLm hp hps hq' hLq'
    (fun ℓ hℓ ↦ ?_) (fun t ↦ hH.mono' (hsm' t).aestronglyMeasurable (ae_of_all _ (hsH t)))
    (continuous_of_dominated (fun t ↦ (hsm' t).aestronglyMeasurable)
      (fun t ↦ ae_of_all _ (hsH t)) hH (ae_of_all _ hs))
    (fun ν ↦ (hH.comp_snd (ν : Measure T)).mono' hsm.aestronglyMeasurable
      (ae_of_all _ fun z ↦ hsH z.1 z.2))
    fun θ hθ ↦ (hμ _ (isEVar_ofReal_generatorMixture hsm hm hLm
      (constraintNull_anti subset_union_left) (constraintNull_anti subset_union_right) hθ)).trans_lt
      ha
  obtain ⟨C, hC⟩ := hLH ℓ hℓ
  exact (hH.const_mul C).mono' (hLm ℓ hℓ).aestronglyMeasurable (ae_of_all _ hC)

/-! ### The largest e-power -/

/-- **The largest e-power is attained in the class of the normalized generators** (part of
[EVR26, Note 72, Theorem 5]). Under the hypotheses of
`isEVar_constraintNull_iff_measurable_and_exists_le_ofReal_generatorMixture`, for every finite
measure `Q`, the largest e-power of the null under `Q` is the maximum of the expected logarithms of
the functions `1 + ℓ + ∫ s t ∂ν`, over the parameters `(ℓ, ν)` of `generatorParams L s`. No
integrability under `Q` is assumed, and the value may be `⊤`. -/
theorem isGreatest_maxEPower_generatorMixture [T2Space T] {G : Set (X → ℝ)} {m : ℝ}
    (hC : ∀ x, ∃ q ∈ finSuppConstraintLaws G, 0 < q x) (hs : ∀ x, Continuous fun t ↦ s t x)
    (hsm : Measurable (uncurry s)) (hm : ∀ t x, m ≤ s t x) (hLm : ∀ ℓ ∈ L, Measurable ℓ)
    (hL : constraintNull G ⊆ constraintNull (L : Set (X → ℝ)))
    (hG : ∀ g ∈ G, ∃ ℓ ∈ L, ∃ (c : ℝ≥0) (t : T), g = ℓ + c • s t)
    (hsG : constraintNull G ⊆ constraintNull (range s))
    (hp : p ∈ finSuppConstraintLaws (L : Set (X → ℝ)))
    (hps : ∀ t, (p.sum fun x a ↦ a * s t x) ≤ -1)
    (hq' : q' ∈ finSuppConstraintLaws (L : Set (X → ℝ)))
    (hLq' : ∀ ℓ ∈ L, (∀ x ∈ q'.support, ℓ x = 0) → ℓ = 0) (Q : Measure X) [IsFiniteMeasure Q] :
    IsGreatest ((fun θ : L × FiniteMeasure T ↦
        ∫ᵉ x, ENNReal.log (ENNReal.ofReal (generatorMixture s θ.1 θ.2 x)) ∂Q) ''
        generatorParams L s)
      (maxEPower Q (constraintNull G)) := by
  have h𝓒 : (ae Q).IsCompleteClass {E | IsEVar E (constraintNull G)}
      ((fun (θ : L × FiniteMeasure T) x ↦ ENNReal.ofReal (generatorMixture s θ.1 θ.2 x)) ''
        generatorParams L s) := by
    refine ⟨?_, fun E hE ↦ ?_⟩
    · rintro _ ⟨θ, hθ, rfl⟩
      exact isEVar_ofReal_generatorMixture hsm hm hLm hL hsG hθ
    · obtain ⟨θ, hθ, hle⟩ :=
        ((isEVar_constraintNull_iff_measurable_and_exists_le_ofReal_generatorMixture hC hs hsm hm
          hLm hL hG hsG hp hps hq' hLq').1 hE).2
      exact ⟨_, mem_image_of_mem _ hθ, ae_of_all _ hle⟩
  simpa only [image_image] using isGreatest_maxEPower_of_isCompleteClass
    (fun _ hμ ↦ (isProbabilityMeasure_of_mem_constraintNull hμ).measure_univ.le) h𝓒

end ProbabilityTheory
