/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Probability.Distributions.Uniform.RandomFunction
public import LMLExplore.RingTheory.Polynomial.DegreeLT
import LMLExplore.Probability.Distributions.Uniform.Finite
import Mathlib.MeasureTheory.Integral.Average

/-!
# Samples on the graph of a random polynomial over a finite field

Let `K` be a finite field. By interpolation, the values at `d` distinct points of a uniform
polynomial of degree less than `d` are independent and uniform. This file applies the results of
`LMLExplore.Probability.Distributions.Uniform.RandomFunction` to the functions given by these
polynomials. Let `Q` be a probability measure and `D` a measurable map with values in `K × K`, whose
law under `Q` is uniform, and let `Q.condGraph D f` be the law `Q` conditioned on the event that `D`
is on the graph of `f`.

* At most `d` observations hardly distinguish the laws `Q.condGraph D f` of the polynomials `f` of
  degree less than `d` from `Q`. For any partition of the samples in finitely many cells, one of
  these laws gives to all the cells almost their probabilities under `Q`, if `K` is large and the
  cells are almost independent of the points `D (x i)`.
* More than `d` observations distinguish them: the points `D (x i)` of a sample of `Q` are on the
  graph of a polynomial of degree less than `d` with probability at most `1 / card K`.

These laws are used in the construction of nulls against which `Q` is not detected by the finite
partitions of the blocks of `d` observations, but is by one partition of the blocks of `d + 1`
observations [EVR26, Note 71, proof of Theorem 6].

## Main statements

* `ProbabilityTheory.map_uniformOn_functionsDegreeLT`: the values at distinct points `s i`, at most
  `d` of them, of a uniform function among those given by the polynomials of degree less than `d`
  are independent and uniform.
* `MeasureTheory.MeasurePreserving.tvDist_bind_uniformOn_functionsDegreeLT_le`: for `card ι ≤ d`,
  the mixture over these functions of the laws of the samples of `Q.condGraph D f` indexed by `ι`
  is at total variation distance at most `2 * ((card ι).choose 2 / card K)` from the law of a sample
  of `Q`.
* `MeasureTheory.MeasurePreserving.exists_mem_degreeLT_sum_abs_measureReal_pi_condGraph_sub_le`: for
  `card ι ≤ d` and finitely many sets `A a` of samples, a bound on the sum over `a` of the
  differences between the probabilities of `A a` for a sample of `Q.condGraph D f` and for a sample
  of `Q`, for one polynomial `f` of degree less than `d`.
* `MeasureTheory.MeasurePreserving.measure_pi_exists_mem_degreeLT_forall_mem_graphOn_le`: for
  `d < card ι`, the points of a sample of `Q` are on the graph of a polynomial of degree less than
  `d` with probability at most `1 / card K`.

## Implementation notes

The statements are adapted from `EValuesResearch/Results/ExplicitEProcesses/BlocksLemmas.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, Note 71, and the
  Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents.
-/

public section

open MeasureTheory Polynomial
open scoped ENNReal

namespace ProbabilityTheory

variable {K ι : Type*} [Field K] [Finite K] [MeasurableSpace K] [MeasurableSingletonClass K]
  [Fintype ι] {d : ℕ}

/-- **The values of a uniform polynomial are independent and uniform.** Over a finite field `K`, let
`f` be uniform among the functions given by the polynomials of degree less than `d`. Then the values
of `f` at distinct points `s i`, `i ∈ ι`, are independent and uniform on `K`, if `card ι ≤ d`. -/
theorem map_uniformOn_functionsDegreeLT (hd : Fintype.card ι ≤ d) {s : ι → K}
    (hs : Function.Injective s) :
    (uniformOn (functionsDegreeLT K d : Set (K → K))).map (fun f i ↦ f (s i)) =
      uniformOn Set.univ := by
  have h := (LinearMap.funLeft K K s).toAddMonoidHom.map_uniformOn_coe_addSubgroup
    (functionsDegreeLT K d).toAddSubgroup
  have hmap : (functionsDegreeLT K d).toAddSubgroup.map
      (LinearMap.funLeft K K s).toAddMonoidHom = ⊤ := by
    refine (AddSubgroup.eq_top_iff' _).2 fun r ↦ ?_
    obtain ⟨p, hp, hpr⟩ := exists_mem_degreeLT_forall_eval_eq hd hs r
    exact ⟨fun x ↦ p.eval x, mem_functionsDegreeLT.2 ⟨p, hp, rfl⟩, funext hpr⟩
  have hs' : ⇑(LinearMap.funLeft K K s).toAddMonoidHom = fun f i ↦ f (s i) := by
    ext f i
    simp
  rwa [hmap, AddSubgroup.coe_top, hs'] at h

end ProbabilityTheory

namespace MeasureTheory.MeasurePreserving

open ProbabilityTheory

variable {𝓧 K ι : Type*} {m𝓧 : MeasurableSpace 𝓧} [Field K] [MeasurableSpace K]
  [MeasurableSingletonClass K] [Fintype ι] {d : ℕ} {Q : Measure 𝓧} [IsProbabilityMeasure Q]
  {D : 𝓧 → K × K}

/-- **At most `d` observations hardly show that the points are on the graph of a polynomial of
degree less than `d`.** Let the law of `D` under `Q` be uniform on `K × K`, for a finite field `K`.
If `card ι ≤ d`, the total variation distance `tvDist` between the mixture of the laws of the
samples of `Q.condGraph D f`, for `f` uniform among the functions given by the polynomials of degree
less than `d`, and the law of a sample of `Q` is at most `2 * ((card ι).choose 2 / card K)`. The
factor `2` comes from the normalization of `tvDist`. -/
theorem tvDist_bind_uniformOn_functionsDegreeLT_le [Finite K]
    (hD : MeasurePreserving D Q (uniformOn Set.univ)) (hd : Fintype.card ι ≤ d) :
    tvDist ((uniformOn (functionsDegreeLT K d : Set (K → K))).bind fun f ↦
        Measure.pi fun _ : ι ↦ Q.condGraph D f) (Measure.pi fun _ : ι ↦ Q) ≤
      2 * ((Fintype.card ι).choose 2 / Nat.card K) := by
  have : IsProbabilityMeasure (uniformOn (functionsDegreeLT K d : Set (K → K))) :=
    isProbabilityMeasure_uniformOn (Set.toFinite _) ⟨0, zero_mem _⟩
  exact hD.tvDist_bind_pi_condGraph_le fun s hs ↦ map_uniformOn_functionsDegreeLT hd hs

/-- **The polynomials of degree less than `d` hide the uniform law from `d` observations.** Let the
law of `D` under `Q` be uniform on `K × K`, for a finite field `K`, and let `A a`, `a ∈ α`, be
finitely many sets of samples indexed by `ι`, with `card ι ≤ d`. For some polynomial `p` of degree
less than `d`, the sum over `a` of the absolute differences between the probabilities of `A a` for a
sample of `Q.condGraph D p` and for a sample of `Q` is at most the sum over `a` of the error
`(card ι).choose 2 / card K` and of the absolute differences, summed over the values `y` of the
family of the points `D (x i)`, between the probability of the intersection of `A a` and of the
event that the family is `y`, and the product of their probabilities. -/
theorem exists_mem_degreeLT_sum_abs_measureReal_pi_condGraph_sub_le [Fintype K] [DecidableEq ι]
    (hD : MeasurePreserving D Q (uniformOn Set.univ)) (hd : Fintype.card ι ≤ d)
    {α : Type*} [Fintype α] (A : α → Set (ι → 𝓧)) :
    ∃ p ∈ degreeLT K d, ∑ a, |(Measure.pi fun _ : ι ↦ Q.condGraph D fun s ↦ p.eval s).real (A a) -
        (Measure.pi fun _ : ι ↦ Q).real (A a)| ≤
      ∑ a, (∑ y : ι → K × K, |(Measure.pi fun _ : ι ↦ Q).real (A a ∩ (fun x i ↦ D (x i)) ⁻¹' {y}) -
        (Measure.pi fun _ : ι ↦ Q).real (A a) *
          (Measure.pi fun _ : ι ↦ Q).real ((fun x i ↦ D (x i)) ⁻¹' {y})| +
        (Fintype.card ι).choose 2 / Nat.card K) := by
  have : IsProbabilityMeasure (uniformOn (functionsDegreeLT K d : Set (K → K))) :=
    isProbabilityMeasure_uniformOn (Set.toFinite _) ⟨0, zero_mem _⟩
  have hF : ∀ᵐ f ∂uniformOn (functionsDegreeLT K d : Set (K → K)), f ∈ functionsDegreeLT K d := by
    rw [uniformOn]
    exact ae_cond_mem (Set.toFinite (functionsDegreeLT K d : Set (K → K))).measurableSet
  obtain ⟨f, hf, h⟩ := exists_notMem_null_le_integral .of_finite (ae_iff.1 hF)
    (f := fun f ↦ ∑ a, |(Measure.pi fun _ : ι ↦ Q.condGraph D f).real (A a) -
      (Measure.pi fun _ : ι ↦ Q).real (A a)|)
  obtain ⟨p, hp, rfl⟩ := mem_functionsDegreeLT.1 (not_not.1 hf)
  refine ⟨p, hp, h.trans ?_⟩
  rw [integral_finsetSum _ fun a _ ↦ .of_finite]
  exact Finset.sum_le_sum fun a _ ↦ hD.integral_abs_measureReal_pi_condGraph_sub_le
    (fun s hs ↦ map_uniformOn_functionsDegreeLT hd hs) (A a)

/-- **More than `d` observations are seldom on the graph of a polynomial of degree less than `d`.**
Let the law of `D` under `Q` be uniform on `K × K`, for a finite field `K`. If `d < card ι`, the
points `D (x i)` of a sample of `Q` are all on the graph of one polynomial of degree less than `d`
with probability at most `1 / card K`. -/
theorem measure_pi_exists_mem_degreeLT_forall_mem_graphOn_le [Finite K]
    (hD : MeasurePreserving D Q (uniformOn Set.univ)) (hd : d < Fintype.card ι) :
    Measure.pi (fun _ : ι ↦ Q)
        {x | ∃ p ∈ degreeLT K d, ∀ i, D (x i) ∈ Set.univ.graphOn fun s ↦ p.eval s} ≤
      (Nat.card K : ℝ≥0∞)⁻¹ := by
  have hset : {x : ι → 𝓧 | ∃ p ∈ degreeLT K d,
        ∀ i, D (x i) ∈ Set.univ.graphOn fun s ↦ p.eval s} =
      {x | ∃ f ∈ (functionsDegreeLT K d : Set (K → K)), ∀ i, D (x i) ∈ Set.univ.graphOn f} := by
    ext x
    simp
  have hK0 : (Nat.card K : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have hK1 : (Nat.card K : ℝ≥0∞)⁻¹ ≤ 1 :=
    ENNReal.inv_le_one.2 (by exact_mod_cast Nat.card_pos)
  rw [hset]
  refine (hD.measure_pi_exists_forall_mem_graphOn_le _).trans ?_
  calc ((functionsDegreeLT K d : Set (K → K)).ncard : ℝ≥0∞) *
        (Nat.card K : ℝ≥0∞)⁻¹ ^ Fintype.card ι
      ≤ (Nat.card K : ℝ≥0∞) ^ d * (Nat.card K : ℝ≥0∞)⁻¹ ^ (d + 1) := by
        gcongr ?_ * ?_
        · exact_mod_cast ncard_functionsDegreeLT_le K d
        · exact pow_le_pow_right_of_le_one' hK1 hd
    _ = (Nat.card K : ℝ≥0∞)⁻¹ := by
        rw [pow_succ, ← mul_assoc, ← mul_pow, ENNReal.mul_inv_cancel hK0 (by simp), one_pow,
          one_mul]

end MeasureTheory.MeasurePreserving
