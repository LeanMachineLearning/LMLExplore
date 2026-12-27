/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Independent random vectors are linearly independent

Let `k` be a number, and let `X i` be `k` independent random vectors of a separable normed space
over a complete field, of any laws, possibly different. If none of the laws charges a subspace of
dimension less than `k`, then the vectors `X i` are almost surely linearly independent. More
generally, `k` independent vectors and a fixed linearly independent family of `l` vectors are almost
surely linearly independent, if none of the laws charges a subspace of dimension less than `l + k`.

For `k` independent vectors with the same law, the condition is necessary: if the common law gives
the mass `p` to a subspace of dimension less than `k`, then the `k` vectors are all in this subspace
with probability `p ^ k`.

## Main statements

* `ProbabilityTheory.iIndepFun.ae_linearIndependent_sumElim`: a fixed linearly independent family
  and independent random vectors are almost surely linearly independent.
* `ProbabilityTheory.iIndepFun.ae_linearIndependent`: independent random vectors are almost surely
  linearly independent.

## Implementation notes

Adapted from
`EValuesResearch/ForLMLExplore/Probability/Distributions/Gaussian/LinearIndependent.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, which has one fixed vector and vectors with a
common law on a Euclidean space.
-/

public section

open MeasureTheory Module

namespace ProbabilityTheory

variable {𝕜 E Ω : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- Let `Y` be a random vector whose law does not charge the subspaces of dimension at most `n`. If
`n` random vectors, jointly independent of `Y`, are linearly independent, then `Y` is almost surely
not in their span. -/
private lemma IndepFun.ae_notMem_span_range [IsFiniteMeasure P] {α : Type*} [Fintype α]
    {Z : Ω → α → E} {Y : Ω → E} (h : IndepFun Z Y P) (hZ : AEMeasurable Z P)
    (hY : AEMeasurable Y P)
    (hP : ∀ W : Submodule 𝕜 E, FiniteDimensional 𝕜 W → finrank 𝕜 W ≤ Fintype.card α →
      ∀ᵐ ω ∂P, Y ω ∉ W) :
    ∀ᵐ ω ∂P, LinearIndependent 𝕜 (Z ω) → Y ω ∉ Submodule.span 𝕜 (Set.range (Z ω)) := by
  -- the condition on the values of `(Z, Y)` is measurable: two sets of families are open
  have hmeas : MeasurableSet {p : (α → E) × E |
      LinearIndependent 𝕜 p.1 → p.2 ∉ Submodule.span 𝕜 (Set.range p.1)} := by
    have h1 := (isOpen_setOfPred_linearIndependent (𝕜 := 𝕜) (ι := α) (E := E)).preimage
      (continuous_fst (Y := E))
    have h2 := (isOpen_setOfPred_linearIndependent (𝕜 := 𝕜) (ι := Option α) (E := E)).preimage
      (f := fun (p : (α → E) × E) o ↦ o.casesOn' p.2 p.1)
      (continuous_pi fun o ↦ by cases o <;> simp only [Option.casesOn'] <;> fun_prop)
    convert h1.measurableSet.compl.union h2.measurableSet using 1
    ext p
    simp only [linearIndependent_option', Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff,
      Set.mem_preimage]
    tauto
  refine ae_of_ae_map (hZ.prodMk hY) (p := fun p : (α → E) × E ↦
    LinearIndependent 𝕜 p.1 → p.2 ∉ Submodule.span 𝕜 (Set.range p.1)) ?_
  rw [(indepFun_iff_map_prod_eq_prod_map_map hZ hY).1 h, Measure.ae_prod_iff_ae_ae hmeas]
  refine ae_of_all _ fun z ↦ ?_
  have hfin : FiniteDimensional 𝕜 (Submodule.span 𝕜 (Set.range z)) :=
    .span_of_finite 𝕜 (Set.finite_range z)
  have hz : ∀ᵐ y ∂P.map Y, y ∉ Submodule.span 𝕜 (Set.range z) :=
    (ae_map_iff hY (Submodule.isClosed_of_finiteDimensional _).measurableSet.compl).2
      (hP _ hfin (finrank_range_le_card z))
  filter_upwards [hz] with y hy _ using hy

namespace iIndepFun

variable {ι κ : Type*} {X : ι → Ω → E}

/-- **Independent random vectors are linearly independent, with a fixed family.** Let `e` be a
finite linearly independent family and `X` a finite family of independent random vectors, with laws
that do not charge the subspaces of dimension less than the total number of vectors. Then the
vectors of `e` and of `X` together are almost surely linearly independent. -/
theorem ae_linearIndependent_sumElim [Fintype ι] [Fintype κ] {e : κ → E}
    (he : LinearIndependent 𝕜 e) (hX : iIndepFun X P) (hm : ∀ i, AEMeasurable (X i) P)
    (hP : ∀ i (W : Submodule 𝕜 E), FiniteDimensional 𝕜 W →
      finrank 𝕜 W < Fintype.card κ + Fintype.card ι → ∀ᵐ ω ∂P, X i ω ∉ W) :
    ∀ᵐ ω ∂P, LinearIndependent 𝕜 (Sum.elim e (X · ω)) := by
  classical
  have := hX.isProbabilityMeasure
  -- by induction on the finite set `s`, for the family `e` and the vectors `X i` with `i ∈ s`
  let f (s : Finset ι) : κ ⊕ s → κ ⊕ ι := Sum.map id (↑)
  have hf (s : Finset ι) : (f s).Injective := Function.injective_id.sumMap Subtype.val_injective
  have hfX (s : Finset ι) (ω : Ω) : Sum.elim e (X · ω) ∘ f s = Sum.elim e fun i : s ↦ X i ω :=
    Sum.elim_comp_map
  suffices h : ∀ s, ∀ᵐ ω ∂P, LinearIndepOn 𝕜 (Sum.elim e (X · ω)) (Set.range (f s)) by
    have huniv : Set.range (f Finset.univ) = Set.univ := by ext (j | i) <;> simp [f]
    filter_upwards [h Finset.univ] with ω hω
    rwa [huniv, linearIndepOn_univ_iff] at hω
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have hinl : Set.range (f ∅) = Set.range Sum.inl := by ext (j | i) <;> simp [f]
    refine ae_of_all _ fun ω ↦ ?_
    rwa [hinl, linearIndepOn_range_iff Sum.inl_injective, Sum.elim_comp_inl]
  | insert a s ha ih =>
    have haS : Sum.inr a ∉ Set.range (f s) := by simpa [f] using ha
    have hins : Set.range (f (insert a s)) = insert (Sum.inr a) (Set.range (f s)) := by
      ext (j | i) <;> simp [f, eq_comm]
    have he' : Measurable fun z : s → E ↦ Sum.elim e z := .of_eval fun
      | .inl _ => measurable_const
      | .inr i => measurable_pi_apply i
    have hind : IndepFun (fun ω ↦ Sum.elim e fun i : s ↦ X i ω) (X a) P :=
      (hX.indepFun_finset₀ s {a} (by simpa using ha) hm).comp he'
        (measurable_pi_apply (⟨a, by simp⟩ : ({a} : Finset ι)))
    have hspan := hind.ae_notMem_span_range (𝕜 := 𝕜)
      (he'.comp_aemeasurable (.of_eval fun i : s ↦ hm i)) (hm a) fun W hW hWs ↦ hP a W hW ?_
    · filter_upwards [ih, hspan] with ω hω hωa
      rw [hins, linearIndepOn_insert haS, ← Set.range_comp, hfX]
      exact ⟨hω, hωa (by rwa [linearIndepOn_range_iff (hf s), hfX] at hω)⟩
    · have := Finset.card_lt_univ_of_notMem ha
      simp only [Fintype.card_sum, Fintype.card_coe] at hWs
      lia

/-- **Independent random vectors are linearly independent.** If the laws of finitely many
independent random vectors do not charge the subspaces of dimension less than the number of vectors,
then these vectors are almost surely linearly independent. -/
theorem ae_linearIndependent [Fintype ι] (hX : iIndepFun X P) (hm : ∀ i, AEMeasurable (X i) P)
    (hP : ∀ i (W : Submodule 𝕜 E), FiniteDimensional 𝕜 W → finrank 𝕜 W < Fintype.card ι →
      ∀ᵐ ω ∂P, X i ω ∉ W) :
    ∀ᵐ ω ∂P, LinearIndependent 𝕜 (X · ω) := by
  have h := ae_linearIndependent_sumElim (linearIndependent_empty_type (R := 𝕜) (v := Empty.elim))
    hX hm (by simpa using hP)
  filter_upwards [h] with ω hω
  exact hω.comp Sum.inr Sum.inr_injective

end iIndepFun

end ProbabilityTheory
