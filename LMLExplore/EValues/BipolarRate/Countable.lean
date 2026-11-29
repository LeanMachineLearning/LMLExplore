/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.Saturation
public import LMLExplore.EValues.Null.PointwiseClosure
import LMLExplore.EValues.BipolarRate.Finite
import LMLExplore.MeasureTheory.Integral.Bochner.SumMeasure
import LMLExplore.MeasureTheory.Integral.BoundedMeasurable
import LMLExplore.MeasureTheory.MeasurableSpace.Sum

/-!
# The bipolar rate on a countable alphabet

Let `𝓧` be a countable space with measurable singletons, `Q₁` a probability measure on `𝓧` (the
alternative) and `S₁` a set of probability measures on `𝓧` (the null). The bipolar rate
`d = bipolarRate Q₁ S₁` is the smallest divergence `klIntegral Q₁ R` from `Q₁` to the pointwise
closure of `S₁`, the measures `R` whose masses of points are pointwise limits of those of members
of `S₁`, and the smallest divergence is attained when `S₁` is nonempty [EVR26, Note 43,
Theorem 2]. The members of the pointwise closure have mass at most one, and can have mass less
than one: mass may escape to infinity. The divergence is Statlib's `klIntegral`, with no
correction for the mass of `R`. Nothing else is asked of `S₁`, and `d` may be infinite. With the
probability measures of the pointwise closure only, the statement is false, for the weakly closed
null on `ℕ` of `LMLExplore.EValues.Examples.BipolarRate.ClosedNull.Basic`
(`ProbabilityTheory.bipolarRate_cond_dirac_mixtures_lt_klInf`). It is false with Mathlib's
`klDiv`, smaller than `klIntegral` by the missing mass `1 - R univ`, too: for that null and its
alternative `Q`, the smallest divergence to the pointwise closure is attained at `Q / 2`, where
`klIntegral Q` is the bipolar rate `log 2` and `klDiv Q` is `log 2 - 1 / 2` [EVR26, Note 43,
Section 1].

* **Upper bound.** The `n`-fold products of a member `R` of the pointwise closure are in the
  effective null of the `n`-sample null, by Fatou's lemma for sums, so `R` is in the i.i.d.
  saturation of `S₁` (`ProbabilityTheory.pointwiseClosure_subset_iidSaturation`) and
  `d ≤ klIntegral Q₁ R` (`ProbabilityTheory.bipolarRate_le_klIntegral_of_mem_iidSaturation`).
* **Lower bound.** For a finite set `F`, collapse the complement of `F` to one point. Collapsing
  does not increase the bipolar rate (`ProbabilityTheory.bipolarRate_map_le`), and on the finite
  image the bipolar rate is the smallest relative entropy
  (`ProbabilityTheory.bipolarRate_eq_klInf_of_finite`). The relative entropy between the collapses
  of `Q₁` and of `P` is at least the variational expression `∫ g dQ₁ - ∫ exp g dP + 1` at every
  step function `g`, equal to `h` on `F` and to `s` off `F`, an expression that depends
  continuously on the masses of the points of `F` under `P`. By compactness of the closure of the
  masses of the null, some masses `r` in it make all these expressions at most `d`, for every `F`;
  letting `F` grow and then `s` tend to `-∞`, the variational formula
  (`ProbabilityTheory.klIntegral_eq_iSup_integral_sub_integral_exp_add`) bounds `klIntegral Q₁ R`
  by `d` for the measure `R` with the masses `r`.

## Main statements

* `ProbabilityTheory.bipolarRate_eq_klInf_pointwiseClosure`: the bipolar rate is the smallest
  divergence from the alternative to the pointwise closure of the null [EVR26, Note 43,
  Theorem 2].
* `ProbabilityTheory.exists_mem_pointwiseClosure_bipolarRate_eq_klIntegral`: for a nonempty null,
  the smallest divergence is attained [EVR26, Note 43, Theorem 2].
* `ProbabilityTheory.bipolarRate_eq_klInf_iidSaturation`: the bipolar rate is the smallest
  divergence from the alternative to the i.i.d. saturation of the null [EVR26, Note 43, Theorem 2].
* `ProbabilityTheory.mem_iidSaturation_iff_mem_pointwiseClosure`: a probability measure is in the
  i.i.d. saturation of the null exactly when it is in its pointwise closure.

## Implementation notes

[EVR26, Note 43] states the result with the divergence written informally as the series
`∑ x, Q₁ {x} log (Q₁ {x} / R {x})`, read as `+∞` when `R {x} = 0 < Q₁ {x}` for some `x`; the
statements here use `klIntegral Q₁ R` instead, and the series form is neither proved nor used.
The lower bound takes, by compactness, one limit `r` of masses of members of the null at which
the variational expressions of all the collapses are at most `d`; the note takes a convergent
subsequence of minimizers instead. The statements and proofs are adapted from
`EValuesResearch/Results/CountableAlphabetRate.lean` (commit `83205cb`) in the paper project
`RemyDegenne/evalues_research`, rewritten on the API of LMLExplore, with the upper bound through
the i.i.d. saturation.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 55 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 43, *Is the bipolar rate `KL_inf` to the i.i.d. saturation?*,
  Theorem 2.
-/

public section

open MeasureTheory InformationTheory Filter Set
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} [Countable 𝓧] [MeasurableSingletonClass 𝓧]
  {S₁ : Set (Measure 𝓧)}

/-! ### Collapsing a countable alphabet onto a finite set -/

/-- The collapse of `𝓧` onto a finite set `F` and one more point, which receives the complement
of `F`. -/
private def collapse [DecidableEq 𝓧] (F : Finset 𝓧) (x : 𝓧) : F ⊕ Unit :=
  if h : x ∈ F then .inl ⟨x, h⟩ else .inr ()

omit [Countable 𝓧] [MeasurableSingletonClass 𝓧] in
/-- The collapse sends only `x` to the point `x` of `F`. -/
private lemma collapse_preimage_inl [DecidableEq 𝓧] (F : Finset 𝓧) (x : F) :
    collapse F ⁻¹' {Sum.inl x} = {(x : 𝓧)} := by
  ext y
  by_cases hy : y ∈ F
  · simp [collapse, hy, Subtype.ext_iff, eq_comm]
  · simp only [collapse, hy, dite_false, mem_preimage, mem_singleton_iff, reduceCtorEq, false_iff]
    exact fun h ↦ hy (h ▸ x.property)

omit [Countable 𝓧] [MeasurableSingletonClass 𝓧] in
/-- The collapse sends the complement of `F` to the extra point. -/
private lemma collapse_preimage_inr [DecidableEq 𝓧] (F : Finset 𝓧) :
    collapse F ⁻¹' {Sum.inr ()} = (F : Set 𝓧)ᶜ := by
  ext y
  by_cases hy : y ∈ F <;> simp [collapse, hy]

/-- The variational expression `∫ g dQ - ∫ exp g dP + 1` at the step function `g` equal to `h` on
a finite set `F` and to `s` off `F`, for a probability measure `P` whose masses of the points of
`F` are the `r x`, so that `P` gives the mass `1 - ∑ x ∈ F, r x` to the complement of `F`. -/
private noncomputable def stepValue (Q : Measure 𝓧) (F : Finset 𝓧) (h : 𝓧 → ℝ) (s : ℝ)
    (r : 𝓧 → ℝ) : ℝ :=
  (s + ∑ x ∈ F, Q.real {x} * (h x - s)) -
    (Real.exp s + ∑ x ∈ F, r x * (Real.exp (h x) - Real.exp s)) + 1

omit [Countable 𝓧] [MeasurableSingletonClass 𝓧] in
/-- The variational expression depends continuously on the masses. -/
private lemma continuous_stepValue (Q : Measure 𝓧) (F : Finset 𝓧) (h : 𝓧 → ℝ) (s : ℝ) :
    Continuous (stepValue Q F h s) := by
  unfold stepValue
  fun_prop

omit [Countable 𝓧] [MeasurableSingletonClass 𝓧] in
/-- Extending `h` by `s` off a smaller set `F` does not change the variational expression. -/
private lemma stepValue_ite [DecidableEq 𝓧] (Q : Measure 𝓧) {F G : Finset 𝓧} (hFG : F ⊆ G)
    (h : 𝓧 → ℝ) (s : ℝ) (r : 𝓧 → ℝ) :
    stepValue Q G (fun x ↦ if x ∈ F then h x else s) s r = stepValue Q F h s r := by
  have e (b : 𝓧 → ℝ → ℝ) (hb : ∀ x, b x s = 0) :
      ∑ x ∈ G, b x (if x ∈ F then h x else s) = ∑ x ∈ F, b x (h x) := by
    rw [← Finset.sum_subset hFG fun x _ hxF ↦ by simp [hxF, hb]]
    exact Finset.sum_congr rfl fun x hx ↦ by simp [hx]
  unfold stepValue
  rw [e (fun x t ↦ Q.real {x} * (t - s)) (by simp),
    e (fun x t ↦ r x * (Real.exp t - Real.exp s)) (by simp)]

/-- The variational expression at the masses of a probability measure `P` is at most the
divergence between the collapses of `Q` and of `P`. -/
private lemma stepValue_le_klIntegral_map_collapse [DecidableEq 𝓧] (Q P : Measure 𝓧)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P] (F : Finset 𝓧) (h : 𝓧 → ℝ) (s : ℝ) :
    (stepValue Q F h s (fun x ↦ P.real {x}) : EReal) ≤
      klIntegral (Q.map (collapse F)) (P.map (collapse F)) := by
  have hφ : Measurable (collapse F) := measurable_of_countable _
  -- the integral of a function on the collapse, under the collapse of a probability measure
  have hint (μ : Measure 𝓧) [IsProbabilityMeasure μ] (a : 𝓧 → ℝ) (b : ℝ) :
      ∫ y, Sum.elim (fun x : F ↦ a x) (fun _ ↦ b) y ∂(μ.map (collapse F)) =
        b + ∑ x ∈ F, μ.real {x} * (a x - b) := by
    rw [integral_fintype .of_finite]
    simp only [Fintype.sum_sum_type, Fintype.univ_punit,
      Finset.sum_singleton, map_measureReal_apply hφ (measurableSet_singleton _),
      collapse_preimage_inl, collapse_preimage_inr, probReal_compl_eq_one_sub F.measurableSet,
      Sum.elim_inl, Sum.elim_inr, smul_eq_mul, ← sum_measureReal_singleton,
      Finset.sum_coe_sort F (fun x ↦ μ.real {x} * a x), mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul]
    ring
  have h1 := integral_sub_integral_exp_add_le_klIntegral (μ := Q.map (collapse F))
    (ν := P.map (collapse F)) (f := Sum.elim (fun x : F ↦ h x) fun _ ↦ s) (.of_finite)
    (.of_finite)
  have hexp : (fun y : F ⊕ Unit ↦ Real.exp (Sum.elim (fun x : F ↦ h x) (fun _ ↦ s) y)) =
      fun y ↦ Sum.elim (fun x : F ↦ Real.exp (h x)) (fun _ ↦ Real.exp s) y := by
    ext y
    cases y <;> rfl
  rwa [hexp, hint Q h s, hint P (fun x ↦ Real.exp (h x)) (Real.exp s), probReal_univ] at h1

/-- As `F` grows, the variational expression at the masses of a finite measure `R` and a bounded
function `f` tends to `∫ f dQ - ∫ exp f dR - exp s * (1 - R univ) + 1`. -/
private lemma tendsto_stepValue (Q R : Measure 𝓧) [IsProbabilityMeasure Q] [IsFiniteMeasure R]
    {f : 𝓧 → ℝ} {M : ℝ} (hM : ∀ x, |f x| ≤ M) (s : ℝ) :
    Tendsto (fun F ↦ stepValue Q F f s fun x ↦ R.real {x}) atTop
      (𝓝 (∫ x, f x ∂Q - ∫ x, Real.exp (f x) ∂R - Real.exp s * (1 - R.real univ) + 1)) := by
  have hf : Measurable f := measurable_of_countable f
  have hQ := hasSum_integral_countable
    ((LMLExplore.integrable_of_abs_le hf hM Q).sub (integrable_const s))
  have hR := hasSum_integral_countable
    ((LMLExplore.integrable_exp_of_abs_le hf hM R).sub (integrable_const (Real.exp s)))
  simp only [smul_eq_mul, Pi.sub_apply] at hQ hR
  rw [integral_sub (LMLExplore.integrable_of_abs_le hf hM Q) (integrable_const s),
    integral_const, probReal_univ, smul_eq_mul] at hQ
  rw [integral_sub (LMLExplore.integrable_exp_of_abs_le hf hM R) (integrable_const _),
    integral_const, smul_eq_mul] at hR
  have e : ∫ x, f x ∂Q - ∫ x, Real.exp (f x) ∂R - Real.exp s * (1 - R.real univ) + 1 =
      s + (∫ x, f x ∂Q - 1 * s) -
        (Real.exp s + (∫ x, Real.exp (f x) ∂R - R.real univ * Real.exp s)) + 1 := by
    ring
  rw [e]
  exact ((tendsto_const_nhds.add hQ).sub (tendsto_const_nhds.add hR)).add_const 1

/-- **Masses at which every variational expression is at most the rate.** For a probability
measure `Q₁` and a null `S₁` of probability measures whose bipolar rate is the real number `D`,
some `r` in the closure of the real masses of points of the members of `S₁`, with values in
`[0, 1]`, makes the variational expression of every collapse at most `D`. It is a common point of
the compact sets `K (F, n)` of the masses in that closure at which the expressions of the collapse
onto `F` are at most `D + 1 / (n + 1)`, which are directed and contain the masses of a member of
the null. -/
private lemma exists_mem_closure_forall_stepValue_le (Q₁ : Measure 𝓧) [IsProbabilityMeasure Q₁]
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) {D : ℝ} (hdD : bipolarRate Q₁ S₁ = D) :
    ∃ r ∈ closure ((fun P x ↦ P.real {x}) '' S₁),
      (∀ x, r x ∈ Icc 0 1) ∧ ∀ F h s, stepValue Q₁ F h s r ≤ D := by
  classical
  -- the closure of the masses of the points under the members of the null, a compact set
  set C := closure ((fun P x ↦ P.real {x}) '' S₁)
  have hC01 : C ⊆ univ.pi fun _ : 𝓧 ↦ Icc (0 : ℝ) 1 := by
    refine closure_minimal ?_ (isClosed_set_pi fun _ _ ↦ isClosed_Icc)
    rintro _ ⟨P, hP, rfl⟩ x -
    have := hS₁ P hP
    exact ⟨measureReal_nonneg, measureReal_le_one⟩
  have hCcompact : IsCompact C :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset isClosed_closure hC01
  -- the masses in `C` at which the variational expressions of the collapse onto `F` are at most
  -- `D + 1 / (n + 1)`
  set K : Finset 𝓧 × ℕ → Set (𝓧 → ℝ) := fun p ↦
    C ∩ ⋂ (h : 𝓧 → ℝ) (s : ℝ), {r | stepValue Q₁ p.1 h s r ≤ D + 1 / (p.2 + 1)}
  have hKclosed (p : Finset 𝓧 × ℕ) : IsClosed (K p) :=
    isClosed_closure.inter (isClosed_iInter fun h ↦ isClosed_iInter fun s ↦
      isClosed_le (continuous_stepValue Q₁ p.1 h s) continuous_const)
  have hKcompact (p : Finset 𝓧 × ℕ) : IsCompact (K p) :=
    hCcompact.of_isClosed_subset (hKclosed p) inter_subset_left
  have hKanti : Antitone K := by
    rintro ⟨F, n⟩ ⟨G, m⟩ ⟨hFG, hnm⟩ r ⟨hrC, hr⟩
    refine ⟨hrC, mem_iInter₂.2 fun h s ↦ ?_⟩
    have h1 := mem_iInter₂.1 hr (fun x ↦ if x ∈ F then h x else s) s
    rw [mem_ofPred_eq, stepValue_ite Q₁ hFG] at h1
    refine h1.trans ?_
    dsimp only
    gcongr
  -- `K p` contains the masses of a member of the null
  have hKne (p : Finset 𝓧 × ℕ) : (K p).Nonempty := by
    obtain ⟨F, n⟩ := p
    have hφ : Measurable (collapse F) := measurable_of_countable _
    have hB := bipolarRate_map_le Q₁ (fun P hP ↦ have := hS₁ P hP; inferInstance) hφ
    rw [bipolarRate_eq_klInf_of_finite _ _ (isProbabilityMeasure_of_mem_mapNull hS₁), hdD]
      at hB
    have hlt : klInf (Q₁.map (collapse F)) (mapNull (collapse F) S₁) <
        ((D + 1 / (n + 1) : ℝ) : EReal) :=
      hB.trans_lt (EReal.coe_lt_coe_iff.2 (lt_add_of_pos_right _ (by positivity)))
    rw [klInf_def] at hlt
    obtain ⟨ν, hlt⟩ := iInf_lt_iff.1 hlt
    obtain ⟨hν, hlt⟩ := iInf_lt_iff.1 hlt
    obtain ⟨P, hP, rfl⟩ := mem_mapNull.1 hν
    have := hS₁ P hP
    refine ⟨fun x ↦ P.real {x}, subset_closure ⟨P, hP, rfl⟩, mem_iInter₂.2 fun h s ↦ ?_⟩
    exact EReal.coe_le_coe_iff.1
      ((stepValue_le_klIntegral_map_collapse Q₁ P F h s).trans hlt.le)
  -- masses in all the sets `K p`
  obtain ⟨r, hr⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed K
    hKanti.directed_ge hKne hKcompact hKclosed
  rw [mem_iInter] at hr
  refine ⟨r, (hr (∅, 0)).1, fun x ↦ hC01 (hr (∅, 0)).1 x (mem_univ x),
    fun F h s ↦ le_of_forall_pos_lt_add fun ε hε ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  exact (mem_iInter₂.1 (hr (F, n)).2 h s).trans_lt (by linarith)

/-! ### The bipolar rate on a countable alphabet -/

/-- **The smallest divergence to the pointwise closure is attained at the bipolar rate**
[EVR26, Note 43, Theorem 2]. On a countable space with measurable singletons, for a probability
measure `Q₁` and a nonempty null `S₁` of probability measures, some member `R` of the pointwise
closure of `S₁` has `klIntegral Q₁ R` equal to the bipolar rate. The measure `R` has mass at most
one, and can have mass less than one. -/
theorem exists_mem_pointwiseClosure_bipolarRate_eq_klIntegral (Q₁ : Measure 𝓧)
    [IsProbabilityMeasure Q₁] (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) (hne : S₁.Nonempty) :
    ∃ R ∈ pointwiseClosure S₁, bipolarRate Q₁ S₁ = klIntegral Q₁ R := by
  have hS₁' : ∀ P ∈ S₁, P univ ≤ 1 := fun P hP ↦ (hS₁ P hP).measure_univ.le
  -- the bipolar rate is at most the divergence to every member of the pointwise closure
  suffices ∃ R ∈ pointwiseClosure S₁, klIntegral Q₁ R ≤ bipolarRate Q₁ S₁ by
    obtain ⟨R, hR, hle⟩ := this
    exact ⟨R, hR, le_antisymm (bipolarRate_le_klIntegral_of_mem_iidSaturation Q₁ hS₁'
      (pointwiseClosure_subset_iidSaturation hS₁' hR)) hle⟩
  rcases eq_or_ne (bipolarRate Q₁ S₁) ⊤ with hd | hd
  · obtain ⟨P, hP⟩ := hne
    exact ⟨P, subset_pointwiseClosure hP, hd ▸ le_top⟩
  set D := (bipolarRate Q₁ S₁).toReal
  have hdD : bipolarRate Q₁ S₁ = D := (coe_toReal_bipolarRate hS₁' hd).symm
  obtain ⟨r, hrC, hr01, hrD⟩ := exists_mem_closure_forall_stepValue_le Q₁ hS₁ hdD
  -- the measure with the masses `r`
  set R : Measure 𝓧 := Measure.sum fun x ↦ ENNReal.ofReal (r x) • Measure.dirac x
  have hRmem : R ∈ pointwiseClosure S₁ :=
    sum_smul_dirac_mem_pointwiseClosure (fun P hP ↦ have := hS₁ P hP; inferInstance) hrC
  have : IsFiniteMeasure R :=
    isFiniteMeasure_of_mem_pointwiseClosure hS₁' ENNReal.one_ne_top hRmem
  have hRr : (fun x ↦ R.real {x}) = r := funext fun x ↦ by
    rw [measureReal_def, Measure.sum_smul_dirac_singleton, ENNReal.toReal_ofReal (hr01 x).1]
  refine ⟨R, hRmem, ?_⟩
  -- the variational formula for `klIntegral Q₁ R`
  rw [klIntegral_eq_iSup_integral_sub_integral_exp_add, hdD, probReal_univ]
  refine iSup₂_le fun f _ ↦ iSup_le fun ⟨M, hM⟩ ↦ EReal.coe_le_coe_iff.2 ?_
  have hs (s : ℝ) : ∫ x, f x ∂Q₁ - ∫ x, Real.exp (f x) ∂R -
      Real.exp s * (1 - R.real univ) + 1 ≤ D :=
    le_of_tendsto' (hRr ▸ tendsto_stepValue Q₁ R hM s) fun F ↦ hrD F f s
  -- let `s` tend to `-∞`
  have htend : Tendsto (fun s ↦ ∫ x, f x ∂Q₁ - ∫ x, Real.exp (f x) ∂R -
      Real.exp s * (1 - R.real univ) + 1) atBot
      (𝓝 (∫ x, f x ∂Q₁ - ∫ x, Real.exp (f x) ∂R - 0 * (1 - R.real univ) + 1)) :=
    ((tendsto_const_nhds.sub (Real.tendsto_exp_atBot.mul_const _)).add_const 1)
  have h := le_of_tendsto' htend hs
  simpa using h

/-- **The bipolar rate on a countable alphabet** [EVR26, Note 43, Theorem 2]. On a countable space
with measurable singletons, the bipolar rate of a probability measure `Q₁` against the i.i.d. null
generated by a set `S₁` of probability measures is the smallest divergence `klIntegral Q₁ R` from
`Q₁` to the pointwise closure of `S₁`, whose members are measures of mass at most one. Nothing
else is asked of `S₁`, and the common value may be infinite; the smallest divergence is attained
when `S₁` is nonempty (`exists_mem_pointwiseClosure_bipolarRate_eq_klIntegral`). -/
theorem bipolarRate_eq_klInf_pointwiseClosure (Q₁ : Measure 𝓧) [IsProbabilityMeasure Q₁]
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) :
    bipolarRate Q₁ S₁ = klInf Q₁ (pointwiseClosure S₁) := by
  rcases S₁.eq_empty_or_nonempty with rfl | hne
  · simp [klInf_empty]
  have hS₁' : ∀ P ∈ S₁, P univ ≤ 1 := fun P hP ↦ (hS₁ P hP).measure_univ.le
  obtain ⟨R, hR, hRd⟩ := exists_mem_pointwiseClosure_bipolarRate_eq_klIntegral Q₁ hS₁ hne
  exact le_antisymm ((bipolarRate_le_klInf_iidSaturation Q₁ hS₁').trans
    (klInf_anti (pointwiseClosure_subset_iidSaturation hS₁'))) (hRd ▸ klInf_le_klIntegral hR)

/-! ### The i.i.d. saturation on a countable alphabet -/

/-- **The bipolar rate on a countable alphabet is the smallest divergence to the saturation**
[EVR26, Note 43, Theorem 2]. On a countable space with measurable singletons, the bipolar rate of
a probability measure `Q₁` against the i.i.d. null generated by a set `S₁` of probability measures
is the smallest divergence `klIntegral Q₁ R` from `Q₁` to the i.i.d. saturation of `S₁`. -/
theorem bipolarRate_eq_klInf_iidSaturation (Q₁ : Measure 𝓧) [IsProbabilityMeasure Q₁]
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) :
    bipolarRate Q₁ S₁ = klInf Q₁ (iidSaturation S₁) := by
  have hS₁' : ∀ P ∈ S₁, P univ ≤ 1 := fun P hP ↦ (hS₁ P hP).measure_univ.le
  refine le_antisymm (bipolarRate_le_klInf_iidSaturation Q₁ hS₁') ?_
  rw [bipolarRate_eq_klInf_pointwiseClosure Q₁ hS₁]
  exact klInf_anti (pointwiseClosure_subset_iidSaturation hS₁')

omit [Countable 𝓧] [MeasurableSingletonClass 𝓧] in
/-- For finite measures with `ν univ ≤ μ univ`, a zero divergence `klIntegral μ ν` forces
`μ = ν`. -/
private lemma eq_of_klIntegral_eq_zero {μ ν : Measure 𝓧} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ν univ ≤ μ univ) (h0 : klIntegral μ ν = 0) : μ = ν := by
  refine klDiv_eq_zero_iff.1 ?_
  -- `klDiv μ ν` is the difference of the masses, which is not positive
  have h1 := coe_klDiv_eq_klIntegral_add_sub (μ := μ) (ν := ν)
  rw [h0, zero_add, ← EReal.coe_sub] at h1
  have h2 : (klDiv μ ν : EReal) ≤ 0 := by
    rw [h1, EReal.coe_nonpos, sub_nonpos]
    exact ENNReal.toReal_mono (measure_ne_top μ univ) h
  exact_mod_cast le_antisymm h2 (EReal.coe_ennreal_nonneg _)

/-- **The probability measures of the saturation are those of the pointwise closure.** On a
countable space with measurable singletons, for a null `S₁` of probability measures, a probability
measure `R` is in the i.i.d. saturation of `S₁` exactly when it is in the pointwise closure of
`S₁`. -/
theorem mem_iidSaturation_iff_mem_pointwiseClosure (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    {R : Measure 𝓧} [IsProbabilityMeasure R] :
    R ∈ iidSaturation S₁ ↔ R ∈ pointwiseClosure S₁ := by
  have hS₁' : ∀ P ∈ S₁, P univ ≤ 1 := fun P hP ↦ (hS₁ P hP).measure_univ.le
  refine ⟨fun hR ↦ ?_, fun hR ↦ pointwiseClosure_subset_iidSaturation hS₁' hR⟩
  -- the bipolar rate of `R` is zero, and it is the divergence to a member of the pointwise
  -- closure, which is then `R`
  have hd := (bipolarRate_eq_zero_iff_mem_iidSaturation R hS₁').2 hR
  rcases S₁.eq_empty_or_nonempty with rfl | hne
  · simp [bipolarRate_empty] at hd
  obtain ⟨T, hT, hRT⟩ := exists_mem_pointwiseClosure_bipolarRate_eq_klIntegral R hS₁ hne
  rw [hRT] at hd
  have : IsFiniteMeasure T := isFiniteMeasure_of_mem_pointwiseClosure hS₁' ENNReal.one_ne_top hT
  rwa [eq_of_klIntegral_eq_zero ((measure_univ_le_of_mem_pointwiseClosure hS₁' hT).trans_eq
    measure_univ.symm) hd]

end ProbabilityTheory
