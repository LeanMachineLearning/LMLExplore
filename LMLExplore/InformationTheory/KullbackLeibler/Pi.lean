/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.ProductMeasure
public import Statlib.EValues.Product
public import Statlib.EValues.RIPr
public import Statlib.ForMathlib.InformationTheory.KullbackLeibler.DataProcessing
import LMLExplore.MeasureTheory.Constructions.Pi
import LMLExplore.MeasureTheory.Measure.Typeclasses.Probability
import LMLExplore.Probability.ProductMeasure
import Statlib.Divergence.KullbackLeibler.CondKL
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# The relative entropy over the marginals, the blocks and one factor of a product

The relative entropy from a law to a product law is at least the sum of the relative entropies of
its marginals to the factors. For two factors, this is the value of Statlib's
`maxUtility_fst_add_maxUtility_snd_le` for singleton nulls, where the maximal expected logarithm
of an e-variable is the relative entropy (`maxUtility_singleton_eq_klDiv`); for finitely many
factors, it follows by induction on the number of coordinates, after enumerating them.

Between i.i.d. laws, the relative entropy of the images of `L` consecutive blocks of `n`
observations under one map is `L` times the relative entropy of the image of one block, and so is
at most the relative entropy of the images under any finer map. This is adapted from the proof of
[DS26, Theorem 4.16] in `EValuesResearch/Results/Saturation.lean` and
`EValuesResearch/Results/SaturationAux.lean` (commit `83205cb`) in the paper project
`RemyDegenne/evalues_research`.

The relative entropy between two products of probability measures that differ by one factor, over
any index type, is the relative entropy between these factors. This is adapted from
`EValuesResearch/ForLMLExplore/Probability/ProductMeasure/Update.lean` (commit `6db2ef6`) in the
same paper project.

## Main statements

* `InformationTheory.klDiv_fst_add_klDiv_snd_le`: the relative entropy to a product law is at
  least the sum of the relative entropies of the two marginals.
* `InformationTheory.sum_klDiv_map_eval_le`: the relative entropy from a law on a finite product
  `∀ i, 𝓧 i` to a product law `Measure.pi P` is at least the sum of the relative entropies of its
  marginals to the factors `P i`.
* `InformationTheory.mul_klDiv_map_le_klDiv_map`: between i.i.d. laws, `L` times the relative
  entropy of the image of a block of `n` observations under `f` is at most the relative entropy of
  the image of `L * n` observations under a map that determines `f` on each of the `L` blocks.
* `InformationTheory.klDiv_infinitePi_update_update`: the relative entropy between two products
  that differ by one factor is that between these factors.

## References

* [DS26] R. Degenne and G. Serré, *The optimal rates of sequential testing and bandit
  identification*, arXiv:2612.05673v1.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace InformationTheory

variable {𝓧 𝓨 : Type*} {m𝓧 : MeasurableSpace 𝓧} {m𝓨 : MeasurableSpace 𝓨}

/-- The relative entropy to a product law is at least the sum of the relative entropies of the
two marginals. -/
lemma klDiv_fst_add_klDiv_snd_le (R : Measure (𝓧 × 𝓨)) [IsProbabilityMeasure R] (P : Measure 𝓧)
    (P' : Measure 𝓨) [IsProbabilityMeasure P] [IsProbabilityMeasure P'] :
    klDiv R.fst P + klDiv R.snd P' ≤ klDiv R (P.prod P') := by
  have h := maxUtility_fst_add_maxUtility_snd_le R (S := {P}) (T := {P'}) (by simp) (by simp)
  rwa [Set.image2_singleton, maxUtility_singleton_eq_klDiv, maxUtility_singleton_eq_klDiv,
    maxUtility_singleton_eq_klDiv, ← EReal.coe_ennreal_add,
    EReal.coe_ennreal_le_coe_ennreal_iff] at h

/-- The case of `Fin n` of `sum_klDiv_map_eval_le`, by induction on `n`. -/
private lemma sum_klDiv_map_eval_le_fin {n : ℕ} {𝓧 : Fin n → Type*} [∀ j, MeasurableSpace (𝓧 j)]
    (P : ∀ j, Measure (𝓧 j)) [∀ j, IsProbabilityMeasure (P j)] (μ : Measure (∀ j, 𝓧 j))
    [IsProbabilityMeasure μ] :
    ∑ j, klDiv (μ.map fun x ↦ x j) (P j) ≤ klDiv μ (Measure.pi P) := by
  induction n with
  | zero => simp
  | succ n ih =>
    set e := MeasurableEquiv.piFinSuccAbove 𝓧 0
    set R := μ.map e
    set P' := Measure.pi fun j : Fin n ↦ P ((0 : Fin (n + 1)).succAbove j)
    -- `e` splits off the first coordinate and carries `Measure.pi P` to a product law
    have hKL : klDiv R ((P 0).prod P') = klDiv μ (Measure.pi P) := by
      rw [← (measurePreserving_piFinSuccAbove P 0).map_eq]
      exact klDiv_map_measurableEmbedding _ _ e.measurableEmbedding
    have hfst : R.fst = μ.map fun x ↦ x 0 := by
      -- the first component of `e x` is `x 0` by definition of `piFinSuccAbove`
      have h : Prod.fst ∘ e = fun x ↦ x 0 := rfl
      rw [Measure.fst, Measure.map_map measurable_fst e.measurable, h]
    have hmarg (j : Fin n) :
        R.snd.map (fun x ↦ x j) = μ.map fun x ↦ x ((0 : Fin (n + 1)).succAbove j) := by
      -- the second component of `e x` is `x ∘ succAbove 0` by definition of `piFinSuccAbove`
      have h : ((fun x ↦ x j) ∘ Prod.snd) ∘ e = fun x ↦ x ((0 : Fin (n + 1)).succAbove j) := rfl
      rw [Measure.snd, Measure.map_map (measurable_pi_apply j) measurable_snd,
        Measure.map_map ((measurable_pi_apply j).comp measurable_snd) e.measurable, h]
    calc ∑ j, klDiv (μ.map fun x ↦ x j) (P j)
    _ = klDiv R.fst (P 0) +
        ∑ j : Fin n, klDiv (R.snd.map fun x ↦ x j) (P ((0 : Fin (n + 1)).succAbove j)) := by
      rw [Fin.sum_univ_succAbove _ 0, hfst]
      simp_rw [hmarg]
    _ ≤ klDiv R.fst (P 0) + klDiv R.snd P' := by
      gcongr
      exact ih _ R.snd
    _ ≤ klDiv R ((P 0).prod P') := klDiv_fst_add_klDiv_snd_le R _ _
    _ = klDiv μ (Measure.pi P) := hKL

/-- The relative entropy from a law on a finite product `∀ i, 𝓧 i` to a product law
`Measure.pi P` is at least the sum of the relative entropies of its marginals to the factors
`P i`. -/
lemma sum_klDiv_map_eval_le {ι : Type*} [Fintype ι] {𝓧 : ι → Type*}
    [∀ i, MeasurableSpace (𝓧 i)] (P : ∀ i, Measure (𝓧 i)) [∀ i, IsProbabilityMeasure (P i)]
    (μ : Measure (∀ i, 𝓧 i)) [IsProbabilityMeasure μ] :
    ∑ i, klDiv (μ.map fun x ↦ x i) (P i) ≤ klDiv μ (Measure.pi P) := by
  -- transport to `Fin n` along an enumeration of `ι`
  set e := (Fintype.equivFin ι).symm
  set ψ := MeasurableEquiv.piCongrLeft 𝓧 e
  set ν := μ.map ψ.symm
  have hν : ν.map ψ = μ := by
    rw [Measure.map_map ψ.measurable ψ.symm.measurable, ψ.self_comp_symm, Measure.map_id]
  have hKL : klDiv ν (Measure.pi fun a ↦ P (e a)) = klDiv μ (Measure.pi P) := by
    rw [← (measurePreserving_piCongrLeft P e).map_eq, ← klDiv_map_measurableEmbedding _ _
      ψ.measurableEmbedding, hν]
  have hmarg (a : Fin (Fintype.card ι)) : ν.map (fun x ↦ x a) = μ.map fun x ↦ x (e a) := by
    -- `ψ.symm x a = x (e a)` by definition of `piCongrLeft`
    have h : (fun x ↦ x a) ∘ ψ.symm = fun x ↦ x (e a) := rfl
    rw [Measure.map_map (measurable_pi_apply a) ψ.symm.measurable, h]
  calc ∑ i, klDiv (μ.map fun x ↦ x i) (P i)
  _ = ∑ a, klDiv (ν.map fun x ↦ x a) (P (e a)) := by
    rw [← e.sum_comp]
    simp_rw [hmarg]
  _ ≤ klDiv ν (Measure.pi fun a ↦ P (e a)) := sum_klDiv_map_eval_le_fin _ ν
  _ = klDiv μ (Measure.pi P) := hKL

/-- For `L * n = K`, if a measurable map `G` of `K` observations determines, through a measurable
map `c`, the images under `f` of the `L` consecutive blocks of `n` observations, then between the
i.i.d. laws of two probability measures `Q` and `P`, the relative entropy of the images under `G`
is at least `L` times the relative entropy of the images under `f` of `n` observations. -/
lemma mul_klDiv_map_le_klDiv_map (Q P : Measure 𝓧) [IsProbabilityMeasure Q]
    [IsProbabilityMeasure P] {L n K : ℕ} (hK : L * n = K) {f : (Fin n → 𝓧) → 𝓨}
    (hf : Measurable f) {𝓩 : Type*} [MeasurableSpace 𝓩] {G : (Fin K → 𝓧) → 𝓩} (hG : Measurable G)
    {c : 𝓩 → Fin L → 𝓨} (hc_meas : Measurable c)
    (hc : ∀ x, c (G x) = fun l ↦ f fun r ↦ x (Fin.cast hK (finProdFinEquiv (l, r)))) :
    (L : ℝ≥0∞) * klDiv ((Measure.pi fun _ : Fin n ↦ Q).map f)
        ((Measure.pi fun _ : Fin n ↦ P).map f) ≤
      klDiv ((Measure.pi fun _ : Fin K ↦ Q).map G) ((Measure.pi fun _ : Fin K ↦ P).map G) := by
  have h (μ : Measure 𝓧) [IsProbabilityMeasure μ] :
      ((Measure.pi fun _ : Fin K ↦ μ).map G).map c =
        Measure.pi fun _ : Fin L ↦ (Measure.pi fun _ : Fin n ↦ μ).map f := by
    have hcG : c ∘ G = fun x l ↦ f fun r ↦ x (Fin.cast hK (finProdFinEquiv (l, r))) := funext hc
    rw [Measure.map_map hc_meas hG, hcG, map_pi_finProdFin_blocks μ hK hf]
  calc (L : ℝ≥0∞) * klDiv ((Measure.pi fun _ : Fin n ↦ Q).map f)
        ((Measure.pi fun _ : Fin n ↦ P).map f)
      = klDiv (((Measure.pi fun _ : Fin K ↦ Q).map G).map c)
          (((Measure.pi fun _ : Fin K ↦ P).map G).map c) := by
        rw [h Q, h P, klDiv_pi_const, Fintype.card_fin]
    _ ≤ _ := klDiv_map_le _ _ hc_meas

/-- **Relative entropy between two products that differ by one factor.** The relative entropy
between the products of the probability measures `μ i`, `i` in any index type, in which the factor
`j` is replaced by `ν` and by `ν'`, is the relative entropy between `ν` and `ν'`, also when it is
infinite. For `ν = μ j` the first product is `Measure.infinitePi μ`, by `Function.update_eq_self`,
and similarly for `ν'`. -/
@[simp]
theorem klDiv_infinitePi_update_update {ι : Type*} [DecidableEq ι] {𝓧 : ι → Type*}
    [∀ i, MeasurableSpace (𝓧 i)] (μ : (i : ι) → Measure (𝓧 i)) [∀ i, IsProbabilityMeasure (μ i)]
    (j : ι) (ν ν' : Measure (𝓧 j)) [IsProbabilityMeasure ν] [IsProbabilityMeasure ν'] :
    klDiv (Measure.infinitePi (Function.update μ j ν))
      (Measure.infinitePi (Function.update μ j ν')) = klDiv ν ν' := by
  refine le_antisymm ?_ ?_
  · rw [Measure.infinitePi_update, Measure.infinitePi_update]
    exact (klDiv_map_le _ _ measurable_update').trans_eq (by simp)
  · simpa [Measure.infinitePi_map_eval] using
      klDiv_map_le (Measure.infinitePi (Function.update μ j ν))
        (Measure.infinitePi (Function.update μ j ν')) (measurable_pi_apply j)

end InformationTheory
