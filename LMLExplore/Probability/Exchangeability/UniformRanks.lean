/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Probability.Process.RankSigma
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Exchangeability.Family
import LMLExplore.Data.Finset.Card
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.Probability.Process.FiniteDimensionalLaws
import TauCeti.Data.Fin.Tuple.Sort
import TauCeti.MeasureTheory.MeasurableSpace.StrictMono
import TauCeti.Probability.Exchangeability.IID
import TauCeti.Probability.Independence.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# Uniformly random ranks

A family `X : ι → Ω → α` of random variables with values in a linear order has uniformly random
ranks if, for all distinct indices `k 0, …, k (n - 1)`, the event `X (k 0) < ⋯ < X (k (n - 1))` has
probability `1 / n!`. For a sequence, this says that the ranks of the first `n` terms are a
uniformly random permutation, for every `n`. This is the case for exchangeable variables that are
almost surely distinct, and in particular for i.i.d. variables whose law has no atoms.

The property determines the law of the comparisons `X i < X j` of all the members of the family: two
families with uniformly random ranks, on any probability spaces and with values in any ordered
spaces, have comparisons with the same law, and two laws with this property agree on the σ-algebra
`rankSigma X` of the ranks. Two events that are the same function of the order of finitely many
members, one for each family, have the same probability. A statement on ranks can thus be proved for
one i.i.d. sequence.

The variables have values in a linear order with a second countable topology for which the order is
closed, and open sets are measurable: for instance `ℝ` or `[-∞, ∞]`.

## Main definitions

* `ProbabilityTheory.HasUniformRanks X P`: the family `X` has uniformly random ranks under `P`.

## Main statements

* `TauCeti.Probability.ExchangeableFamily.hasUniformRanks`: exchangeable variables that are almost
  surely distinct have uniformly random ranks.
* `ProbabilityTheory.iIndepFun.hasUniformRanks`, `ProbabilityTheory.hasUniformRanks_infinitePi`:
  i.i.d. variables whose law has no atoms have uniformly random ranks.
* `ProbabilityTheory.hasUniformRanks_nat_iff`,
  `ProbabilityTheory.hasUniformRanks_nat_iff_card_filter_le`: a sequence has uniformly random ranks
  if and only if, for every `n`, each of the `n!` strict orders of its first `n` terms has
  probability `1 / n!`, or equivalently the ranks of these terms are equal to each permutation of
  `1, …, n` with probability `1 / n!`.
* `ProbabilityTheory.HasUniformRanks.map_comparisons_eq`: the comparisons of the members of two
  families with uniformly random ranks have the same law.
* `ProbabilityTheory.HasUniformRanks.measure_eq_of_measurableSet_rankSigma`: two laws under which
  `X` has uniformly random ranks agree on the σ-algebra of the ranks of `X`.
* `ProbabilityTheory.HasUniformRanks.measure_eq_of_forall_lt_iff`: let `X` and `Y` have uniformly
  random ranks, on two probability spaces and with values in two ordered spaces. If two events are
  the same function of the strict order of the same finitely many members, of `X` for the first
  event and of `Y` for the second one, they have the same probability.

## Implementation notes

The definition speaks of all the finite families of distinct indices, so that it makes sense for any
type of indices and passes to subfamilies. For the first `n` terms of a sequence, it is equivalent
to the property for the orders of all these `n` terms only: these orders determine the law of the
comparisons, which is that of i.i.d. uniform variables on `[0, 1]`.

This file is adapted from
`EValuesResearch/ForLMLExplore/Probability/Exchangeability/UniformRanks.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`. The equality of the probabilities of two events
is adapted from `EValuesResearch/Results/DistributionBands/Width.lean`, in the same repository at
commit `d64e10e`.
-/

public section

open Function MeasureTheory TauCeti TauCeti.Probability
open scoped ENNReal Finset Nat

namespace ProbabilityTheory

variable {ι κ Ω Ω' α β : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
  {P : Measure Ω} {P' : Measure Ω'}

/-! ### Definition and first properties -/

section Definition

variable [Preorder α] {X Y : ι → Ω → α}

/-- The family `X` has **uniformly random ranks** under `P` if, for all distinct indices
`k 0, …, k (n - 1)`, the event `X (k 0) < ⋯ < X (k (n - 1))` has probability `1 / n!`. -/
def HasUniformRanks (X : ι → Ω → α) (P : Measure Ω) : Prop :=
  ∀ (n : ℕ) (k : Fin n → ι), Injective k →
    P {ω | StrictMono fun i ↦ X (k i) ω} = (n ! : ℝ≥0∞)⁻¹

/-- The family `X` has uniformly random ranks if and only if each strict order of finitely many of
its members, `n` of them, has probability `1 / n!`. -/
lemma hasUniformRanks_iff : HasUniformRanks X P ↔ ∀ (n : ℕ) (k : Fin n → ι), Injective k →
    P {ω | StrictMono fun i ↦ X (k i) ω} = (n ! : ℝ≥0∞)⁻¹ := Iff.rfl

namespace HasUniformRanks

/-- If the ranks are uniformly random, each strict order of `n` members has probability
`1 / n!`. -/
lemma measure_setOf_strictMono (h : HasUniformRanks X P) {n : ℕ} {k : Fin n → ι}
    (hk : Injective k) : P {ω | StrictMono fun i ↦ X (k i) ω} = (n ! : ℝ≥0∞)⁻¹ :=
  hasUniformRanks_iff.1 h n k hk

/-- A measure under which a family has uniformly random ranks is a probability measure. -/
lemma isProbabilityMeasure (h : HasUniformRanks X P) : IsProbabilityMeasure P :=
  ⟨by simpa [Subsingleton.strictMono] using
    h.measure_setOf_strictMono (k := Fin.elim0) (injective_of_subsingleton _)⟩

/-- A subfamily of a family with uniformly random ranks has uniformly random ranks. -/
lemma comp_injective (h : HasUniformRanks X P) {f : κ → ι} (hf : Injective f) :
    HasUniformRanks (fun i ↦ X (f i)) P :=
  hasUniformRanks_iff.2 fun _ _ hk ↦ h.measure_setOf_strictMono (hf.comp hk)

/-- The property of having uniformly random ranks is unchanged if each member of the family is
modified on a null set. -/
lemma congr (h : HasUniformRanks X P) (hXY : ∀ i, X i =ᵐ[P] Y i) : HasUniformRanks Y P := by
  refine hasUniformRanks_iff.2 fun n k hk ↦ (measure_congr ?_).trans (h.measure_setOf_strictMono hk)
  filter_upwards [ae_all_iff.2 fun i ↦ hXY (k i)] with ω hω
  simp [hω]

/-- If the ranks are uniformly random, each of two distinct members is less than the other one with
probability `1 / 2`. -/
lemma measure_setOf_lt (h : HasUniformRanks X P) {i j : ι} (hij : i ≠ j) :
    P {ω | X i ω < X j ω} = 2⁻¹ := by
  simpa [Fin.strictMono_iff_lt_succ] using
    h.measure_setOf_strictMono (Matrix.injective_pair_iff_ne.2 hij)

end HasUniformRanks

end Definition

/-! ### The strict orders of a tuple -/

/-- Different strict orders of the entries of a tuple exclude each other. -/
lemma pairwise_disjoint_setOf_strictMono_perm [PartialOrder α] {n : ℕ} (X : Fin n → Ω → α) :
    Pairwise (Disjoint on fun σ : Equiv.Perm (Fin n) ↦ {ω | StrictMono fun i ↦ X (σ i) ω}) := by
  intro σ τ hστ
  refine Set.disjoint_left.2 fun ω hσ hτ ↦ hστ ?_
  rw [Set.mem_ofPred_eq] at hσ hτ
  have hinj : Injective (X · ω) := hσ.injective.of_comp_right σ.surjective
  have h := Tuple.unique_monotone (f := (X · ω)) hσ.monotone hτ.monotone
  exact DFunLike.ext _ _ fun i ↦ hinj (congrFun h i)

variable [LinearOrder α] [TopologicalSpace α] [OrderClosedTopology α] [SecondCountableTopology α]
  [MeasurableSpace α] [OpensMeasurableSpace α]

/-- The event that the entries of a tuple of random variables are strictly increasing is
null-measurable. -/
lemma nullMeasurableSet_setOf_strictMono {n : ℕ} {X : Fin n → Ω → α}
    (hX : ∀ i, AEMeasurable (X i) P) : NullMeasurableSet {ω | StrictMono fun i ↦ X i ω} P :=
  (AEMeasurable.of_eval hX : AEMeasurable (fun ω i ↦ X i ω) P).nullMeasurable
    measurableSet_setOf_strictMono

/-- For a tuple of random variables that are almost surely distinct, the law of the comparisons is
the sum over the permutations `σ` of the Dirac mass at the comparisons of the values of `σ⁻¹`, with
the probability of the strict order `X (σ 0) < X (σ 1) < ⋯` as its weight. -/
theorem map_comparisons_eq_sum_smul_dirac {n : ℕ} {X : Fin n → Ω → α}
    (hX : ∀ i, AEMeasurable (X i) P) (hinj : ∀ᵐ ω ∂P, Injective fun i ↦ X i ω) :
    P.map (comparisons X) =
      ∑ σ : Equiv.Perm (Fin n), P {ω | StrictMono fun i ↦ X (σ i) ω} •
        Measure.dirac fun p ↦ σ.symm p.1 < σ.symm p.2 := by
  let C (σ : Equiv.Perm (Fin n)) : Set Ω := {ω | StrictMono fun i ↦ X (σ i) ω}
  have hC (σ) : NullMeasurableSet (C σ) P := nullMeasurableSet_setOf_strictMono fun i ↦ hX (σ i)
  -- The events `C σ` are a partition of `Ω`, up to a null set.
  have hcover : ∀ᵐ ω ∂P, ω ∈ ⋃ σ, C σ := by
    filter_upwards [hinj] with ω hω
    exact Set.mem_iUnion.2 ⟨Tuple.sort (X · ω), Tuple.strictMono_comp_sort hω⟩
  have hsum : P = Measure.sum fun σ ↦ P.restrict (C σ) := by
    rw [← Measure.restrict_iUnion_ae
      (fun σ τ h ↦ (pairwise_disjoint_setOf_strictMono_perm X h).aedisjoint) hC,
      Measure.restrict_eq_self_of_ae_mem hcover]
  -- On `C σ`, the comparisons are those of the values of `σ⁻¹`.
  have hmap (σ : Equiv.Perm (Fin n)) : (P.restrict (C σ)).map (comparisons X) =
      P (C σ) • Measure.dirac fun p ↦ σ.symm p.1 < σ.symm p.2 := by
    rw [← Measure.restrict_apply_univ, ← Measure.map_const]
    refine Measure.map_congr ?_
    filter_upwards [ae_restrict_mem₀ (hC σ)] with ω hω
    ext p
    rw [Set.mem_ofPred_eq] at hω
    simpa using hω.lt_iff_lt (a := σ.symm p.1) (b := σ.symm p.2)
  have hmeas := aemeasurable_comparisons (.of_eval hX : AEMeasurable (fun ω i ↦ X i ω) P)
  rw [hsum] at hmeas
  conv_lhs => rw [hsum, Measure.map_sum hmeas, Measure.sum_fintype]
  exact Finset.sum_congr rfl fun σ _ ↦ hmap σ

/-! ### Exchangeable and i.i.d. variables -/

/-- **Exchangeable variables without ties have uniformly random ranks**: this holds for an
exchangeable family of random variables of which any two members are almost surely different. -/
theorem _root_.TauCeti.Probability.ExchangeableFamily.hasUniformRanks [IsProbabilityMeasure P]
    {X : ι → Ω → α} (h : ExchangeableFamily P X) (hX : ∀ i, AEMeasurable (X i) P)
    (hne : Pairwise fun i j ↦ ∀ᵐ ω ∂P, X i ω ≠ X j ω) : HasUniformRanks X P := by
  refine hasUniformRanks_iff.2 fun n k hk ↦ ?_
  have hinj : ∀ᵐ ω ∂P, Injective fun i ↦ X (k i) ω := by
    have h' : ∀ᵐ ω ∂P, ∀ i j, i ≠ j → X (k i) ω ≠ X (k j) ω := by
      simp only [ae_all_iff]
      exact fun i j hij ↦ hne (hk.ne hij)
    filter_upwards [h'] with ω hω
    exact injective_iff_pairwise_ne.2 hω
  -- All the strict orders of the `X (k i)` have the same probability.
  have hlaw (l : Fin n → ι) :
      P {ω | StrictMono fun i ↦ X (l i) ω} = blockLaw P X l {x | StrictMono x} := by
    rw [blockLaw_def, Measure.map_apply_of_aemeasurable (.of_eval fun i ↦ hX (l i))
      measurableSet_setOf_strictMono, Set.preimage_ofPred_eq]
  have hperm (σ : Equiv.Perm (Fin n)) : P {ω | StrictMono fun i ↦ X (k (σ i)) ω} =
      P {ω | StrictMono fun i ↦ X (k i) ω} := by
    rw [hlaw, hlaw, h.blockLaw_eq (fun i ↦ k (σ i)) k (hk.comp σ.injective) hk]
  -- The sum of these `n!` probabilities is `1`.
  have hmeas := aemeasurable_comparisons
    (.of_eval fun i ↦ hX (k i) : AEMeasurable (fun ω i ↦ X (k i) ω) P)
  have huniv := congrArg (· Set.univ)
    (map_comparisons_eq_sum_smul_dirac (fun i ↦ hX (k i)) hinj)
  simp only [Measure.map_apply_of_aemeasurable hmeas .univ, Set.preimage_univ, measure_univ, hperm,
    sum_apply, smul_apply, smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul] at huniv
  exact ENNReal.eq_inv_of_mul_eq_one_left (by rw [mul_comm, huniv])

/-- **The ranks of i.i.d. variables are uniformly random** if their law has no atoms. For a
sequence, the reference index `i₀` is `0`. -/
theorem iIndepFun.hasUniformRanks {X : ι → Ω → α} {i₀ : ι} (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X i₀) P P) [NullSingletonClass (P.map (X i₀))] :
    HasUniformRanks X P := by
  have := hindep.isProbabilityMeasure
  refine (MixedIIDWith.of_iIndepFun_identDistrib_at i₀ hindep hident).exchangeableFamily
    |>.hasUniformRanks (fun i ↦ (hident i).aemeasurable_fst) fun i j hij ↦ ?_
  have : NullSingletonClass (P.map (X j)) := by rwa [(hident j).map_eq]
  exact (hindep.indepFun hij).ae_ne (hident i).aemeasurable_fst (hident j).aemeasurable_fst

/-- Under a product of copies of a probability measure `μ` without atoms, the ranks of the
coordinates are uniformly random. -/
theorem hasUniformRanks_infinitePi (μ : Measure α) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] :
    HasUniformRanks (fun i (x : ι → α) ↦ x i) (Measure.infinitePi fun _ : ι ↦ μ) := by
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i₀⟩⟩
  · refine hasUniformRanks_iff.2 fun n k _ ↦ ?_
    cases n with
    | zero => simp [Subsingleton.strictMono]
    | succ n => exact isEmptyElim (k 0)
  · have : NullSingletonClass ((Measure.infinitePi fun _ : ι ↦ μ).map fun x ↦ x i₀) := by
      rwa [Measure.infinitePi_map_eval]
    exact (iIndepFun_eval_infinitePi _).hasUniformRanks
      fun i ↦ Measure.identDistrib_eval_infinitePi μ i i₀

/-! ### The law of the comparisons of finitely many variables -/

/-- If each strict order of `n` random variables has probability `1 / n!`, they are almost surely
distinct. -/
private lemma ae_injective_of_forall_perm [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → α}
    (hX : ∀ i, AEMeasurable (X i) P)
    (h : ∀ σ : Equiv.Perm (Fin n), P {ω | StrictMono fun i ↦ X (σ i) ω} = (n ! : ℝ≥0∞)⁻¹) :
    ∀ᵐ ω ∂P, Injective fun i ↦ X i ω := by
  have hC (σ : Equiv.Perm (Fin n)) : NullMeasurableSet {ω | StrictMono fun i ↦ X (σ i) ω} P :=
    nullMeasurableSet_setOf_strictMono fun i ↦ hX (σ i)
  have h1 : P (⋃ σ : Equiv.Perm (Fin n), {ω | StrictMono fun i ↦ X (σ i) ω}) = 1 := by
    rw [measure_iUnion₀
      (fun σ τ hστ ↦ (pairwise_disjoint_setOf_strictMono_perm X hστ).aedisjoint) hC]
    simp [h, Fintype.card_perm, ENNReal.mul_inv_cancel, Nat.factorial_ne_zero]
  filter_upwards [(mem_ae_iff_prob_eq_one₀ (.iUnion hC)).2 h1] with ω hω
  obtain ⟨σ, hσ⟩ := Set.mem_iUnion.1 hω
  rw [Set.mem_ofPred_eq] at hσ
  exact hσ.injective.of_comp_right σ.surjective

/-- If each strict order of `n` random variables has probability `1 / n!`, the law of their
comparisons is that of the comparisons of the values of a uniformly random permutation. -/
private lemma map_comparisons_eq_sum_dirac_of_forall_perm [IsProbabilityMeasure P] {n : ℕ}
    {X : Fin n → Ω → α} (hX : ∀ i, AEMeasurable (X i) P)
    (h : ∀ σ : Equiv.Perm (Fin n), P {ω | StrictMono fun i ↦ X (σ i) ω} = (n ! : ℝ≥0∞)⁻¹) :
    P.map (comparisons X) = ∑ σ : Equiv.Perm (Fin n), (n ! : ℝ≥0∞)⁻¹ •
      Measure.dirac fun p ↦ σ.symm p.1 < σ.symm p.2 := by
  simp_rw [map_comparisons_eq_sum_smul_dirac hX (ae_injective_of_forall_perm hX h), h]

namespace HasUniformRanks

/-- Two distinct members of a family of random variables with uniformly random ranks are almost
surely different. -/
lemma ae_ne {X : ι → Ω → α} (h : HasUniformRanks X P) {i j : ι} (hij : i ≠ j)
    (hi : AEMeasurable (X i) P) (hj : AEMeasurable (X j) P) : ∀ᵐ ω ∂P, X i ω ≠ X j ω := by
  have := h.isProbabilityMeasure
  have hk : Injective ![i, j] := Matrix.injective_pair_iff_ne.2 hij
  filter_upwards [ae_injective_of_forall_perm (X := fun a ↦ X (![i, j] a))
    (by simp [Fin.forall_fin_two, hi, hj])
    fun σ ↦ h.measure_setOf_strictMono (hk.comp σ.injective)] with ω hω
  exact hω.ne zero_ne_one

/-- The law of the comparisons of `n` random variables with uniformly random ranks is that of the
comparisons of the values of a uniformly random permutation. -/
theorem map_comparisons_eq_sum_dirac {n : ℕ} {X : Fin n → Ω → α} (h : HasUniformRanks X P)
    (hX : ∀ i, AEMeasurable (X i) P) :
    P.map (comparisons X) = ∑ σ : Equiv.Perm (Fin n), (n ! : ℝ≥0∞)⁻¹ •
      Measure.dirac fun p ↦ σ.symm p.1 < σ.symm p.2 :=
  have := h.isProbabilityMeasure
  map_comparisons_eq_sum_dirac_of_forall_perm hX fun σ ↦ h.measure_setOf_strictMono σ.injective

variable [LinearOrder β] [TopologicalSpace β] [OrderClosedTopology β] [SecondCountableTopology β]
  [MeasurableSpace β] [OpensMeasurableSpace β]

/-- A family whose comparisons have the same law as those of a family with uniformly random ranks
has uniformly random ranks. -/
lemma of_map_comparisons_eq {X : ι → Ω → α} {Y : ι → Ω' → β} (hY : HasUniformRanks Y P')
    (hXm : AEMeasurable (fun ω i ↦ X i ω) P) (hYm : AEMeasurable (fun ω i ↦ Y i ω) P')
    (h : P.map (comparisons X) = P'.map (comparisons Y)) : HasUniformRanks X P := by
  refine hasUniformRanks_iff.2 fun n k hk ↦ ?_
  have hB : MeasurableSet {q : ι × ι → Prop | ∀ i j, i < j → q (k i, k j)} := by
    simp only [Set.ofPred_forall]
    exact .iInter fun i ↦ .iInter fun j ↦ .iInter fun _ ↦
      measurableSet_setOfPred.2 (measurable_pi_apply (k i, k j))
  have hBX := Measure.map_apply_of_aemeasurable (aemeasurable_comparisons hXm) hB
  rw [h, Measure.map_apply_of_aemeasurable (aemeasurable_comparisons hYm) hB] at hBX
  simpa only [Set.preimage_ofPred_eq, comparisons_apply, ← StrictMono.eq_def,
    hY.measure_setOf_strictMono hk] using hBX.symm

end HasUniformRanks

/-- **Uniformly random ranks of `n` random variables**: the ranks of `n` random variables are
uniformly random under a probability measure if and only if each of the `n!` strict orders of the
`n` variables has probability `1 / n!`. -/
theorem hasUniformRanks_fin_iff [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → α}
    (hX : ∀ i, AEMeasurable (X i) P) : HasUniformRanks X P ↔
      ∀ σ : Equiv.Perm (Fin n), P {ω | StrictMono fun i ↦ X (σ i) ω} = (n ! : ℝ≥0∞)⁻¹ := by
  refine ⟨fun h σ ↦ h.measure_setOf_strictMono σ.injective, fun h ↦ ?_⟩
  -- The comparisons have the same law as those of i.i.d. uniform variables on `[0, 1]`.
  have hY := hasUniformRanks_infinitePi (ι := Fin n) (volume : Measure unitInterval)
  refine hY.of_map_comparisons_eq (.of_eval hX) aemeasurable_id ?_
  rw [map_comparisons_eq_sum_dirac_of_forall_perm hX h,
    hY.map_comparisons_eq_sum_dirac fun i ↦ (measurable_pi_apply i).aemeasurable]

/-- **Uniformly random ranks of a sequence**: the ranks of a sequence of random variables are
uniformly random if and only if, for every `n`, each of the `n!` strict orders of its first `n`
terms has probability `1 / n!`. -/
theorem hasUniformRanks_nat_iff {X : ℕ → Ω → α} (hX : ∀ i, AEMeasurable (X i) P) :
    HasUniformRanks X P ↔ ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
      P {ω | StrictMono fun i ↦ X (σ i) ω} = (n ! : ℝ≥0∞)⁻¹ := by
  refine ⟨fun h n σ ↦ h.measure_setOf_strictMono (Fin.val_injective.comp σ.injective),
    fun h ↦ hasUniformRanks_iff.2 fun m k hk ↦ ?_⟩
  have : IsProbabilityMeasure P := ⟨by simpa [Subsingleton.strictMono] using h 0 1⟩
  obtain ⟨n, hn⟩ := (Set.finite_range k).bddAbove
  have hkn (i : Fin m) : k i < n + 1 := Nat.lt_succ_of_le (hn ⟨i, rfl⟩)
  exact ((hasUniformRanks_fin_iff fun i : Fin (n + 1) ↦ hX i).2
    (h (n + 1))).measure_setOf_strictMono (k := fun i ↦ ⟨k i, hkn i⟩)
      fun i j hij ↦ hk (Fin.mk.inj_iff.1 hij)

/-- **Uniformly random ranks of a sequence, in terms of ranks**: the ranks of a sequence of random
variables are uniformly random if and only if, for every `n`, the ranks
`#{j ∈ range n | X j ≤ X i}`, `i < n`, of the first `n` terms are equal to each permutation of
`1, …, n` with probability `1 / n!`. -/
theorem hasUniformRanks_nat_iff_card_filter_le {X : ℕ → Ω → α} (hX : ∀ i, AEMeasurable (X i) P) :
    HasUniformRanks X P ↔ ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
      P {ω | ∀ i : Fin n, #{j ∈ Finset.range n | X j ω ≤ X i ω} = σ i + 1} =
        (n ! : ℝ≥0∞)⁻¹ := by
  rw [hasUniformRanks_nat_iff hX]
  refine forall_congr' fun n ↦ Equiv.symm_bijective.surjective.forall.trans <|
    forall_congr' fun σ ↦ ?_
  have hσ : Set.BijOn (fun i : Fin n ↦ (σ.symm i : ℕ)) Set.univ (Finset.range n) :=
    ⟨fun i _ ↦ by simp, (Fin.val_injective.comp σ.symm.injective).injOn, fun j hj ↦
      ⟨σ ⟨j, by simpa using hj⟩, by simp⟩⟩
  have hset (ω : Ω) : StrictMono (fun i ↦ X (σ.symm i) ω) ↔
      ∀ i : Fin n, #{j ∈ Finset.range n | X j ω ≤ X i ω} = σ i + 1 :=
    (Finset.strictMono_comp_iff_forall_card_filter_le_eq (X · ω) hσ).trans
      (σ.forall_congr (by simp)).symm
  simp_rw [hset]

/-! ### Two laws with uniformly random ranks -/

/-- A family of random variables has uniformly random ranks if and only if the coordinates have
uniformly random ranks under its law. -/
lemma hasUniformRanks_map_iff {X : ι → Ω → α} (hX : AEMeasurable (fun ω i ↦ X i ω) P) :
    HasUniformRanks (fun i (x : ι → α) ↦ x i) (P.map fun ω i ↦ X i ω) ↔ HasUniformRanks X P := by
  simp only [hasUniformRanks_iff]
  refine forall_congr' fun n ↦ forall₂_congr fun k _ ↦ ?_
  have hk : MeasurableSet {x : ι → α | StrictMono fun i ↦ x (k i)} :=
    measurableSet_setOf_strictMono.preimage (by fun_prop : Measurable fun (x : ι → α) i ↦ x (k i))
  rw [Measure.map_apply_of_aemeasurable hX hk, Set.preimage_ofPred_eq]

namespace HasUniformRanks

/-- **Uniformly random ranks determine the law of the comparisons**: if the families `X` and `Y`,
with the same indices, have uniformly random ranks, then the relations `X i < X j` and `Y i < Y j`
between the indices have the same law. The two families can be defined on different probability
spaces and have values in different ordered spaces. -/
theorem map_comparisons_eq [LinearOrder β] [TopologicalSpace β] [OrderClosedTopology β]
    [SecondCountableTopology β] [MeasurableSpace β] [OpensMeasurableSpace β]
    {X : ι → Ω → α} {Y : ι → Ω' → β} (hX : HasUniformRanks X P) (hY : HasUniformRanks Y P')
    (hXm : AEMeasurable (fun ω i ↦ X i ω) P) (hYm : AEMeasurable (fun ω i ↦ Y i ω) P') :
    P.map (comparisons X) = P'.map (comparisons Y) := by
  classical
  have := hX.isProbabilityMeasure
  refine (isProjectiveLimit_map (X := fun p ω ↦ comparisons X ω p)
    (aemeasurable_comparisons hXm)).unique fun I ↦ ?_
  rw [isProjectiveLimit_map (X := fun p ω ↦ comparisons Y ω p) (aemeasurable_comparisons hYm) I]
  -- The comparisons with index in `I` only involve a finite set `s` of indices, enumerated by `k`.
  let s : Finset ι := I.image Prod.fst ∪ I.image Prod.snd
  let k (a : Fin #s) : ι := s.equivFin.symm a
  have hk : Injective k := Subtype.val_injective.comp s.equivFin.symm.injective
  have hks (i : ι) (hi : i ∈ s) : ∃ a, k a = i := ⟨s.equivFin ⟨i, hi⟩, by simp [k]⟩
  have hkI (p : I) : ∃ q : Fin #s × Fin #s, k q.1 = p.val.1 ∧ k q.2 = p.val.2 := by
    obtain ⟨a, ha⟩ := hks _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ p.property))
    obtain ⟨b, hb⟩ := hks _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ p.property))
    exact ⟨(a, b), ha, hb⟩
  choose r hr1 hr2 using hkI
  -- They are a function of the comparisons of the terms with index in `s`, whose law is known.
  have hXk : AEMeasurable (fun ω a ↦ X (k a) ω) P := .of_eval fun a ↦ hXm.eval (k a)
  have hYk : AEMeasurable (fun ω a ↦ Y (k a) ω) P' := .of_eval fun a ↦ hYm.eval (k a)
  have hlaw : P'.map (comparisons fun a ↦ Y (k a)) = P.map (comparisons fun a ↦ X (k a)) := by
    rw [(hX.comp_injective hk).map_comparisons_eq_sum_dirac hXk.eval,
      (hY.comp_injective hk).map_comparisons_eq_sum_dirac hYk.eval]
  have hg : Measurable fun (q : Fin #s × Fin #s → Prop) (p : I) ↦ q (r p) := by fun_prop
  have h := congrArg (Measure.map fun (q : Fin #s × Fin #s → Prop) (p : I) ↦ q (r p)) hlaw
  rw [AEMeasurable.map_map_of_aemeasurable hg.aemeasurable (aemeasurable_comparisons hXk),
    AEMeasurable.map_map_of_aemeasurable hg.aemeasurable (aemeasurable_comparisons hYk)] at h
  simpa only [comp_def, comparisons_apply, hr1, hr2, Finset.restrict_def] using h

/-- **Two laws with uniformly random ranks agree on the σ-algebra of the ranks**: if the family `X`
has uniformly random ranks under `P` and under `Q`, then `P E = Q E` for every event `E` of the
σ-algebra `rankSigma X`. For two laws of sequences, `X i` is the coordinate `i`. By
`measurableSet_rankSigma_of_forall_lt_iff`, this applies to every event that only depends on the
order of finitely many members of the family. -/
theorem measure_eq_of_measurableSet_rankSigma {Q : Measure Ω} {X : ι → Ω → α}
    (hP : HasUniformRanks X P) (hQ : HasUniformRanks X Q)
    (hXP : AEMeasurable (fun ω i ↦ X i ω) P) (hXQ : AEMeasurable (fun ω i ↦ X i ω) Q)
    {E : Set Ω} (hE : MeasurableSet[rankSigma X] E) : P E = Q E := by
  rw [rankSigma_eq_comap_comparisons] at hE
  obtain ⟨B, hB, rfl⟩ := hE
  rw [← Measure.map_apply_of_aemeasurable (aemeasurable_comparisons hXP) hB,
    ← Measure.map_apply_of_aemeasurable (aemeasurable_comparisons hXQ) hB,
    hP.map_comparisons_eq hQ hXP hXQ]

/-- **Uniformly random ranks determine the probabilities of the events on the order**: let the
families `X` and `Y`, with the same indices, have uniformly random ranks, possibly on different
probability spaces and with values in different ordered spaces. If two events `E` and `E'` are the
same function of the strict order of the finitely many members of index in `s`, then they have the
same probability. They are not assumed to be measurable. -/
theorem measure_eq_of_forall_lt_iff [LinearOrder β] [TopologicalSpace β] [OrderClosedTopology β]
    [SecondCountableTopology β] [MeasurableSpace β] [OpensMeasurableSpace β]
    {X : ι → Ω → α} {Y : ι → Ω' → β} (hX : HasUniformRanks X P) (hY : HasUniformRanks Y P')
    (s : Finset ι) (hXm : ∀ i ∈ s, AEMeasurable (X i) P) (hYm : ∀ i ∈ s, AEMeasurable (Y i) P')
    {E : Set Ω} {E' : Set Ω'}
    (hE : ∀ ω ω', (∀ i ∈ s, ∀ j ∈ s, X i ω < X j ω ↔ Y i ω' < Y j ω') → (ω ∈ E ↔ ω' ∈ E')) :
    P E = P' E' := by
  -- the comparisons of the members of index in `s`
  let CX : Ω → s × s → Prop := comparisons fun i : s ↦ X i
  let CY : Ω' → s × s → Prop := comparisons fun i : s ↦ Y i
  have hXs : AEMeasurable (fun ω (i : s) ↦ X i ω) P := .of_eval fun i ↦ hXm i i.property
  have hYs : AEMeasurable (fun ω (i : s) ↦ Y i ω) P' := .of_eval fun i ↦ hYm i i.property
  have hCX : AEMeasurable CX P := aemeasurable_comparisons hXs
  have hCY : AEMeasurable CY P' := aemeasurable_comparisons hYs
  have hlaw : P.map CX = P'.map CY := (hX.comp_injective Subtype.val_injective).map_comparisons_eq
    (hY.comp_injective Subtype.val_injective) hXs hYs
  have happly (B : Set (s × s → Prop)) : P (CX ⁻¹' B) = P' (CY ⁻¹' B) := by
    rw [← Measure.map_apply_of_aemeasurable hCX .of_discrete, hlaw,
      Measure.map_apply_of_aemeasurable hCY .of_discrete]
  have hiff {ω : Ω} {ω' : Ω'} (h : CX ω = CY ω') : ω ∈ E ↔ ω' ∈ E' :=
    hE ω ω' fun i hi j hj ↦ by
      simpa only [CX, CY, comparisons_apply] using iff_of_eq (congrFun h (⟨i, hi⟩, ⟨j, hj⟩))
  -- almost surely, the order of each family is one of those of the other family
  have hrX : ∀ᵐ ω ∂P, CX ω ∈ Set.range CY :=
    (happly (Set.range CY)ᶜ).trans (by simp [Set.preimage_compl])
  have hrY : ∀ᵐ ω' ∂P', CY ω' ∈ Set.range CX :=
    (happly (Set.range CX)ᶜ).symm.trans (by simp [Set.preimage_compl])
  have hEX : E =ᵐ[P] CX ⁻¹' (CY '' E') := by
    filter_upwards [hrX] with ω ⟨ω', hω'⟩
    refine ⟨fun hω ↦ ⟨ω', (hiff hω'.symm).1 hω, hω'⟩, fun ⟨ω'', hω'', h⟩ ↦ ?_⟩
    exact (hiff h.symm).2 hω''
  have hEY : E' =ᵐ[P'] CY ⁻¹' (CY '' E') := by
    filter_upwards [hrY] with ω' ⟨ω, hω⟩
    refine ⟨fun hω' ↦ ⟨ω', hω', rfl⟩, fun ⟨ω'', hω'', h⟩ ↦ ?_⟩
    exact (hiff hω).1 ((hiff (hω.trans h.symm)).2 hω'')
  rw [measure_congr hEX, happly, measure_congr hEY]

end HasUniformRanks

end ProbabilityTheory
