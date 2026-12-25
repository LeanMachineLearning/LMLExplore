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
import LMLExplore.InformationTheory.KullbackLeibler.Marginals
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
factors, it follows from the compensation identity
`InformationTheory.klDiv_infinitePi_eq_tsum_klDiv_map_eval_add`, in which the difference is a
relative entropy.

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

/-- The relative entropy from a law on a finite product `∀ i, 𝓧 i` to a product law
`Measure.pi P` is at least the sum of the relative entropies of its marginals to the factors
`P i`. -/
lemma sum_klDiv_map_eval_le {ι : Type*} [Fintype ι] {𝓧 : ι → Type*}
    [∀ i, MeasurableSpace (𝓧 i)] (P : ∀ i, Measure (𝓧 i)) [∀ i, IsProbabilityMeasure (P i)]
    (μ : Measure (∀ i, 𝓧 i)) [IsProbabilityMeasure μ] :
    ∑ i, klDiv (μ.map fun x ↦ x i) (P i) ≤ klDiv μ (Measure.pi P) := by
  rw [← Measure.infinitePi_eq_pi, klDiv_infinitePi_eq_tsum_klDiv_map_eval_add μ P, tsum_fintype]
  exact le_self_add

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
