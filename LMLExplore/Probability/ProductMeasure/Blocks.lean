/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.MeasureTheory.MeasurableSpace.Constructions
public import LMLExplore.Probability.Process.ConditionalLaws
public import LMLExplore.Probability.Process.Filtration
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Process.HittingTime
public import Mathlib.Probability.ProductMeasure
public import Statlib.ForMathlib.MeasureTheory.Integral.EReal.EIntegral
public import TauCeti.Probability.Process.PathLaw.Shift
import LMLExplore.Analysis.SpecialFunctions.Log.ENNRealLog
import LMLExplore.Analysis.SpecificLimits.Basic
import LMLExplore.MeasureTheory.Integral.Lebesgue.ENat
import LMLExplore.Probability.Independence.Wald
import LMLExplore.Probability.Independence.LastExit
import LMLExplore.Probability.Martingale.SubGaussian
import LMLExplore.Probability.Process.HittingTime
import LMLExplore.Probability.ProductMeasure
import LMLExplore.Topology.Algebra.InfiniteSum.NatInt
import LMLExplore.Topology.Instances.EReal.Lemmas
import Mathlib.Probability.Independence.Integration
import Statlib.ForMathlib.MeasureTheory.Integral.EReal.Bochner
import TauCeti.Probability.Process.PathLaw.Filtration
import TauCeti.Probability.StrongLaw

/-!
# Blocks of a sequence, and the blocks of an i.i.d. sequence

The `j`-th block of `m` terms of a sequence `ω : ℕ → 𝓧` is `seqBlock m j ω : Fin m → 𝓧`, the terms
`j * m, …, j * m + m - 1`; the first block is the initial segment `initSeg m ω`, and the block
`j` is the initial segment of the sequence shifted by `j * m` terms. The product of a function
`V` of `m` terms over the first `k` blocks is `seqBlockProd m V k ω`, a function of the first
`k * m` terms.

Under a product `Measure.infinitePi μ` of probability measures, the blocks of `m` terms are
independent, the block `j` with the law `Measure.pi fun i : Fin m ↦ μ (j * m + i)`: the blocks read
the terms at the indices `j * m + i`, which are distinct. Under the i.i.d. law
`Measure.infinitePi fun _ ↦ P` of a probability measure `P`, the blocks are therefore i.i.d. with
law the `m`-fold product `Measure.pi fun _ ↦ P`, the expectation of a product over `k` blocks is
the `k`-th power of the expectation of one factor, the strong law of large numbers holds along the
blocks, and so do Hoeffding's inequality, Wald's bound on first passage times and the summability
of the lower deviations of the sums over the blocks of a bounded function. Since the shifts
preserve the i.i.d. law, the same holds for the blocks after the first `s` terms, for every offset
`s`. A random time that is at most `k m` once the sum of a function over the first `k` blocks
reaches a level then satisfies Wald's bound, and a process that is at least such a sum up to `o(n)`
grows in expectation at least at the mean of the function per term.

## Main definitions

* `MeasureTheory.seqBlock m j ω`: the `j`-th block of `m` terms of `ω`.
* `MeasureTheory.seqBlockProd m V k ω`: the product of `V` over the first `k` blocks of `m` terms.

## Main statements

* `MeasureTheory.seqBlockProd_ofReal_exp`: the product of the bets `exp v` over the first `k`
  blocks is the exponential of the sum of `v` over these blocks;
  `MeasureTheory.le_seqBlockProd_ofReal_exp_iff`: it reaches `c` exactly when the sum reaches
  `log c`.
* `MeasureTheory.measurable_seqBlock_comp`: the block `j` of a random sequence whose term `n` is
  known at time `n + 1` of a filtration is known at time `(j + 1) * m`.
* `MeasureTheory.measurable_piLT_seqBlock`, `MeasureTheory.measurable_piLT_seqBlockProd`: the block
  `j` is measurable at time `(j + 1) * m` of `Filtration.piLT`, and the product of a measurable
  function over the first `k` blocks at every time `n ≥ k * m`;
  `MeasureTheory.measurable_prod_piLT_seqBlockProd`: this product is jointly measurable in a
  parameter of the function and in the terms known at time `n`.
* `MeasureTheory.measurePreserving_seqBlock_infinitePi`: the blocks of `m` terms of an independent
  sequence form an independent sequence, of the `m`-fold products of the laws of their terms.
* `MeasureTheory.measurePreserving_seqBlock`: the law of one block;
  `MeasureTheory.integral_comp_seqBlock`: the integral of a function of one block.
* `ProbabilityTheory.iIndepFun_seqBlock`: the blocks are independent.
* `ProbabilityTheory.HasCondLaws.seqBlock_of_const`: for a sequence whose conditional laws `μ n`
  given a filtration `ℱ` do not depend on the past, the conditional law of the `j`-th block given
  `ℱ (j * m)` is the product of the laws of its terms.
* `ProbabilityTheory.lintegral_seqBlockProd`: the expectation of a product over `k` blocks is the
  product of the expectations of its factors; `ProbabilityTheory.lintegral_seqBlockProd_const`:
  under an i.i.d. law, it is the `k`-th power of the expectation of one factor.
* `ProbabilityTheory.strong_law_ae_seqBlock`, `ProbabilityTheory.strong_law_ae_seqBlock_nat_div`:
  the strong law of large numbers along the blocks, averaged over the blocks and over the
  observations; `ProbabilityTheory.ae_tendsto_sum_seqBlock_shift_iterate_mod_div`: the same along
  the blocks that end at each time, after the first `n % m` terms.
* `ProbabilityTheory.integral_sum_seqBlock_shift_iterate`: the expectation of the sum of a function
  over the first `k` blocks of a shifted i.i.d. sequence;
  `ProbabilityTheory.le_liminf_eintegral_div_of_le_sum_seqBlock`: under an i.i.d. law, a process
  that is, for all large `n`, almost surely at least the sum of an integrable `u` over the first
  `n / m` blocks of the sequence shifted by `s n` terms, up to `o(n)`, has
  `liminf (1/n) 𝔼[X n] ≥ (∫ u) / m`.
* `ProbabilityTheory.measure_sum_seqBlock_sub_ge_le`: Hoeffding's inequality along the blocks.
* `ProbabilityTheory.lintegral_hittingAfter_sum_seqBlock_le`: Wald's bound on the expected number
  of blocks over which the sum of a function bounded above reaches a level;
  `ProbabilityTheory.lintegral_toENNReal_le_of_le_sum_seqBlock`: for `m ≠ 0`, `m` times that bound
  for a random time that is at most `k m` whenever the sum over the first `k` blocks reaches the
  level;
  `ProbabilityTheory.lintegral_hittingAfter_seqBlockProd_le`: under an i.i.d. law, the same bound
  for the number of blocks over which the product of the bets `exp v` reaches a level `c`.
* `ProbabilityTheory.lintegral_hittingAfter_eval_add_one`: under the i.i.d. law of `P`, the expected
  number of terms until the first one in `s`, this term included, is `(P s)⁻¹`;
  `ProbabilityTheory.lintegral_toENNReal_le_div_of_seqBlock_mem`: for `m ≠ 0`, a random time that is
  at most `(j + 1) * m` whenever the block `j` of `m` terms is in `B` has expectation at most
  `m / P ^ m (B)`.
* `ProbabilityTheory.tsum_measure_sum_seqBlock_lt_mul_ne_top`: the probabilities that the sum of
  a bounded `v` over the complete blocks of `m` terms among the first `n` falls below `n θ`, when
  `m θ` is below the expectation of `v` on one block, have a finite sum over `n`.

## Implementation notes

The definitions and their first lemmas are adapted from
`EValuesResearch/Results/NumeraireAux.lean` (commit `dd4072f`) in the paper project
`RemyDegenne/evalues_research`; the laws of the blocks are proved here through
`MeasureTheory.Measure.infinitePi_map_rows_of_inj`.
-/

public section

open Filter
open TauCeti.Probability (measurable_hittingAfter_coord shift shift_iterate_apply)
open scoped ENNReal Topology

namespace MeasureTheory

variable {𝓧 : Type*}

/-! ### Blocks of a sequence -/

/-- The `j`-th block of `m` terms of a sequence: the terms `j * m, …, j * m + m - 1`. -/
def seqBlock (m j : ℕ) (ω : ℕ → 𝓧) : Fin m → 𝓧 := fun i ↦ ω (j * m + i)

/-- The terms of the `j`-th block of `m` terms. -/
@[simp]
lemma seqBlock_apply (m j : ℕ) (ω : ℕ → 𝓧) (i : Fin m) : seqBlock m j ω i = ω (j * m + i) :=
  (rfl)

/-- The `j`-th block of `m` terms is the initial segment of the sequence shifted by `j * m`
terms. -/
lemma seqBlock_eq_initSeg_shift_iterate (m j : ℕ) (ω : ℕ → 𝓧) :
    seqBlock m j ω = initSeg m ((shift 𝓧)^[j * m] ω) :=
  funext fun i ↦ by rw [seqBlock_apply, initSeg_apply, shift_iterate_apply, Nat.add_comm]

/-- The block `k` of `m` terms of the sequence shifted by `s` terms is the initial segment of length
`m` of the sequence shifted by `s + k * m` terms. -/
lemma seqBlock_shift_iterate (m s k : ℕ) (ω : ℕ → 𝓧) :
    seqBlock m k ((shift 𝓧)^[s] ω) = initSeg m ((shift 𝓧)^[s + k * m] ω) := by
  rw [seqBlock_eq_initSeg_shift_iterate, ← Function.iterate_add_apply, Nat.add_comm]

/-- The first block of `m` terms is the initial segment of length `m`. -/
@[simp]
lemma seqBlock_zero (m : ℕ) (ω : ℕ → 𝓧) : seqBlock m 0 ω = initSeg m ω :=
  funext fun i ↦ by rw [seqBlock_apply, initSeg_apply, Nat.zero_mul, Nat.zero_add]

/-- The block `j + 1` is the block `j` of the sequence shifted by one block. -/
lemma seqBlock_succ (m j : ℕ) (ω : ℕ → 𝓧) :
    seqBlock m (j + 1) ω = seqBlock m j ((shift 𝓧)^[m] ω) :=
  funext fun i ↦ by
    rw [seqBlock_apply, seqBlock_apply, shift_iterate_apply, Nat.succ_mul]
    congr 1
    omega

/-- A block is measurable. -/
@[fun_prop]
lemma measurable_seqBlock [MeasurableSpace 𝓧] (m j : ℕ) :
    Measurable (seqBlock (𝓧 := 𝓧) m j) :=
  Measurable.of_eval fun _ ↦ measurable_pi_apply _

/-- If every term `X n` of a random sequence is known at time `n + 1` of a filtration `ℱ`, then its
`j`-th block of `m` terms is known at the end `(j + 1) * m` of this block. -/
lemma measurable_seqBlock_comp [MeasurableSpace 𝓧] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → 𝓧} (hX : ∀ n, Measurable[ℱ (n + 1)] (X n)) (m j : ℕ) :
    Measurable[ℱ ((j + 1) * m)] fun ω ↦ seqBlock m j fun n ↦ X n ω := by
  refine @Measurable.of_eval _ _ _ (ℱ ((j + 1) * m)) _ _ fun i ↦ ?_
  simp only [seqBlock_apply]
  refine (hX (j * m + i)).mono (ℱ.mono ?_) le_rfl
  rw [add_one_mul]
  omega

/-- The `j`-th block of `m` terms is a function of the first `(j + 1) * m` terms, measurable at that
time of `Filtration.piLT`. -/
lemma measurable_piLT_seqBlock [MeasurableSpace 𝓧] (m j : ℕ) :
    Measurable[Filtration.piLT ((j + 1) * m)] (seqBlock (𝓧 := 𝓧) m j) :=
  measurable_seqBlock_comp (X := fun n (ω : ℕ → 𝓧) ↦ ω n)
    (fun n ↦ Filtration.measurable_piLT_apply n.lt_succ_self) m j

/-! ### Products over blocks -/

section Prod

variable {M : Type*} [CommMonoid M] {m : ℕ} {V : (Fin m → 𝓧) → M}

variable (m V) in
/-- The product of `V` over the first `k` blocks of `m` terms of a sequence. -/
def seqBlockProd (k : ℕ) (ω : ℕ → 𝓧) : M := ∏ j ∈ Finset.range k, V (seqBlock m j ω)

variable (m V) in
/-- The definition of the product over blocks. -/
lemma seqBlockProd_def (k : ℕ) (ω : ℕ → 𝓧) :
    seqBlockProd m V k ω = ∏ j ∈ Finset.range k, V (seqBlock m j ω) :=
  (rfl)

variable (m V) in
/-- The product over no block is `1`. -/
@[simp]
lemma seqBlockProd_zero (ω : ℕ → 𝓧) : seqBlockProd m V 0 ω = 1 :=
  Finset.prod_range_zero _

variable (m V) in
/-- The product over `k + 1` blocks is the product over the first `k` blocks times the factor of
the block `k`. -/
lemma seqBlockProd_succ (k : ℕ) (ω : ℕ → 𝓧) :
    seqBlockProd m V (k + 1) ω = seqBlockProd m V k ω * V (seqBlock m k ω) :=
  Finset.prod_range_succ _ _

/-- The product of a measurable function over blocks is measurable. -/
@[fun_prop]
lemma measurable_seqBlockProd [MeasurableSpace 𝓧] [MeasurableSpace M] [MeasurableMul₂ M]
    (hV : Measurable V) (k : ℕ) : Measurable (seqBlockProd m V k) :=
  Finset.measurable_prod _ fun j _ ↦ hV.comp (measurable_seqBlock m j)

/-- For functions `E h` of `m` terms that are jointly measurable in a parameter `h` and in the
terms, the product of `E h` over the first `k` blocks is jointly measurable in `h` and in the first
`n` terms, those known at time `n` of `Filtration.piLT`, for every `n ≥ k * m`. -/
lemma measurable_prod_piLT_seqBlockProd [MeasurableSpace 𝓧] [MeasurableSpace M] [MeasurableMul₂ M]
    {𝓗 : Type*} [m𝓗 : MeasurableSpace 𝓗] {E : 𝓗 → (Fin m → 𝓧) → M}
    (hE : Measurable (Function.uncurry E)) {k n : ℕ} (hn : k * m ≤ n) :
    Measurable[m𝓗.prod (Filtration.piLT n)]
      fun p : 𝓗 × (ℕ → 𝓧) ↦ seqBlockProd m (E p.1) k p.2 := by
  simp only [seqBlockProd_def]
  refine Finset.measurable_prod _ fun j hj ↦ hE.comp (measurable_fst.prodMk ?_)
  exact ((measurable_piLT_seqBlock m j).mono (Filtration.mono _
    ((Nat.mul_le_mul_right m (Finset.mem_range.1 hj)).trans hn)) le_rfl).comp measurable_snd

/-- The product of a measurable function over the first `k` blocks of `m` terms is a function of the
first `n` terms, measurable at time `n` of `Filtration.piLT`, for every `n ≥ k * m`. -/
lemma measurable_piLT_seqBlockProd [MeasurableSpace 𝓧] [MeasurableSpace M] [MeasurableMul₂ M]
    (hV : Measurable V) {k n : ℕ} (hn : k * m ≤ n) :
    Measurable[Filtration.piLT n] (seqBlockProd m V k) :=
  (measurable_prod_piLT_seqBlockProd (E := fun _ : Unit ↦ V) (hV.comp measurable_snd) hn).comp
    (measurable_prodMk_left (x := ()))

end Prod

/-- The product of the bets `exp v` over `k` blocks is the exponential of the sum of `v` over
these blocks. -/
lemma seqBlockProd_ofReal_exp {m : ℕ} (v : (Fin m → 𝓧) → ℝ) (k : ℕ) (ω : ℕ → 𝓧) :
    seqBlockProd m (fun x ↦ ENNReal.ofReal (Real.exp (v x))) k ω =
      ENNReal.ofReal (Real.exp (∑ j ∈ Finset.range k, v (seqBlock m j ω))) := by
  rw [seqBlockProd_def, ENNReal.ofReal_exp_sum]

/-- The product of the bets `exp v` over `k` blocks reaches `c` exactly when the sum of `v` over
these blocks reaches `b = log c`. -/
lemma le_seqBlockProd_ofReal_exp_iff {m : ℕ} {v : (Fin m → 𝓧) → ℝ} {c : ℝ≥0∞} {b : ℝ}
    (hcb : ENNReal.log c = b) {k : ℕ} {ω : ℕ → 𝓧} :
    c ≤ seqBlockProd m (fun x ↦ ENNReal.ofReal (Real.exp (v x))) k ω ↔
      b ≤ ∑ j ∈ Finset.range k, v (seqBlock m j ω) := by
  rw [← ENNReal.log_le_log_iff, seqBlockProd_ofReal_exp, ENNReal.log_ofReal_exp, hcb]
  exact EReal.coe_le_coe_iff

/-! ### The blocks of an independent sequence -/

variable {m𝓧 : MeasurableSpace 𝓧}

/-- **The blocks of an independent sequence are independent.** Under the product
`Measure.infinitePi μ` of probability measures, the sequence of the blocks of `m` terms has the
product law of the `m`-fold products `Measure.pi fun i : Fin m ↦ μ (j * m + i)`. For an i.i.d.
sequence of law `P`, the blocks are i.i.d. of law `Measure.pi fun _ : Fin m ↦ P`. -/
theorem measurePreserving_seqBlock_infinitePi (μ : ℕ → Measure 𝓧)
    [∀ i, IsProbabilityMeasure (μ i)] (m : ℕ) :
    MeasurePreserving (fun ω j ↦ seqBlock m j ω) (Measure.infinitePi μ)
      (Measure.infinitePi fun j ↦ Measure.pi fun i : Fin m ↦ μ (j * m + i)) := by
  refine ⟨Measurable.of_eval (measurable_seqBlock m), ?_⟩
  -- the blocks read the terms at the distinct indices `j * m + i`
  have hinj : Function.Injective fun p : ℕ × Fin m ↦ p.1 * m + (p.2 : ℕ) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact fun p ↦ p.2.elim0
    · have : NeZero m := ⟨hm.ne'⟩
      exact (Nat.divModEquiv m).symm.injective
  have h : (fun (ω : ℕ → 𝓧) j ↦ seqBlock m j ω) = fun ω j i ↦ ω (j * m + i) := by
    ext ω j i
    rw [seqBlock_apply]
  rw [h, Measure.infinitePi_map_rows_of_inj μ (g := fun j (i : Fin m) ↦ j * m + i) hinj]
  simp only [Measure.infinitePi_eq_pi]

/-- Under the product `Measure.infinitePi μ` of probability measures, the `j`-th block of `m`
terms has the law `Measure.pi fun i : Fin m ↦ μ (j * m + i)`. -/
theorem measurePreserving_seqBlock (μ : ℕ → Measure 𝓧) [∀ i, IsProbabilityMeasure (μ i)]
    (m j : ℕ) :
    MeasurePreserving (seqBlock m j) (Measure.infinitePi μ)
      (Measure.pi fun i : Fin m ↦ μ (j * m + i)) :=
  (measurePreserving_eval_infinitePi _ j).comp (measurePreserving_seqBlock_infinitePi μ m)

/-- Under the product `Measure.infinitePi μ` of probability measures, the integral of a function
of the `j`-th block of `m` terms is its integral under the law
`Measure.pi fun i : Fin m ↦ μ (j * m + i)` of the block. -/
theorem integral_comp_seqBlock {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : ℕ → Measure 𝓧) [∀ i, IsProbabilityMeasure (μ i)] (m j : ℕ) {f : (Fin m → 𝓧) → E}
    (hf : AEStronglyMeasurable f (Measure.pi fun i : Fin m ↦ μ (j * m + i))) :
    ∫ ω, f (seqBlock m j ω) ∂Measure.infinitePi μ =
      ∫ x, f x ∂Measure.pi fun i : Fin m ↦ μ (j * m + i) := by
  rw [← (measurePreserving_seqBlock μ m j).map_eq] at hf ⊢
  exact (integral_map (measurable_seqBlock m j).aemeasurable hf).symm

end MeasureTheory

namespace ProbabilityTheory

open MeasureTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧}

/-- Under a product `Measure.infinitePi μ` of probability measures, the blocks of `m` terms are
independent. -/
theorem iIndepFun_seqBlock (μ : ℕ → Measure 𝓧) [∀ i, IsProbabilityMeasure (μ i)] (m : ℕ) :
    iIndepFun (fun j ↦ seqBlock m j) (Measure.infinitePi μ) := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (measurable_seqBlock m),
    (measurePreserving_seqBlock_infinitePi μ m).map_eq]
  simp_rw [(measurePreserving_seqBlock μ m _).map_eq]

/-- **The conditional laws of the blocks.** If the conditional law of `X n` given `ℱ n` is a measure
`μ n` that does not depend on the past, then the conditional law of the `j`-th block of `m` terms
given `ℱ (j * m)`, the information at the start of the block, is
`Measure.pi fun i : Fin m ↦ μ (j * m + i)`. -/
theorem HasCondLaws.seqBlock_of_const {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → 𝓧} {μ : ℕ → Measure 𝓧}
    (h : HasCondLaws X (fun n _ ↦ μ n) ℱ P) (m : ℕ) :
    HasCondLaws (fun j ω ↦ seqBlock m j fun n ↦ X n ω)
      (fun j _ ↦ Measure.pi fun i : Fin m ↦ μ (j * m + i)) (ℱ.comp (mul_left_mono (a := m))) P := by
  have := h.isProbabilityMeasure
  have (n : ℕ) : IsProbabilityMeasure (μ n) :=
    (h.hasLaw_of_const n).isProbabilityMeasure_iff.1 this
  refine hasCondLaws_of_indep
    (fun j ↦ (Filtration.measurable_comp_iff ..).2 (measurable_seqBlock_comp h.measurable m j))
    (fun j ↦ ?_) fun j ↦
      (measurePreserving_seqBlock μ m j).hasLaw.comp h.hasLaw_infinitePi_of_const
  -- the block `j` is a function of the terms after time `j * m`
  rw [Filtration.comp_apply]
  refine indep_of_indep_of_le_left (h.indep_const_add_of_const (j * m)) ?_
  have h_eq : (fun ω ↦ seqBlock m j fun n ↦ X n ω) = initSeg m ∘ fun ω n ↦ X (j * m + n) ω := by
    ext ω i
    rw [seqBlock_apply, Function.comp_apply, initSeg_apply]
  rw [h_eq, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_initSeg m).comap_le

/-- Under a product `Measure.infinitePi μ` of probability measures, the expectation of the
product of `V` over `k` blocks of `m` terms is the product of the expectations of `V` under the
laws `Measure.pi fun i ↦ μ (j * m + i)` of the blocks. -/
theorem lintegral_seqBlockProd (μ : ℕ → Measure 𝓧) [∀ i, IsProbabilityMeasure (μ i)] {m : ℕ}
    {V : (Fin m → 𝓧) → ℝ≥0∞} (hV : Measurable V) (k : ℕ) :
    ∫⁻ ω, seqBlockProd m V k ω ∂Measure.infinitePi μ =
      ∏ j ∈ Finset.range k, ∫⁻ x, V x ∂Measure.pi fun i : Fin m ↦ μ (j * m + i) := by
  simp_rw [seqBlockProd_def]
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ (fun j ω ↦ V (seqBlock m j ω))
    ((iIndepFun_seqBlock μ m).comp _ fun _ ↦ hV) fun j ↦ hV.comp (measurable_seqBlock m j)]
  simp_rw [(measurePreserving_seqBlock μ m _).lintegral_comp hV]

/-- Under the i.i.d. law of `P`, the expectation of the product of `V` over `k` blocks of `m`
terms is the `k`-th power of the expectation of `V` under the `m`-fold product of `P`. -/
theorem lintegral_seqBlockProd_const (P : Measure 𝓧) [IsProbabilityMeasure P] {m : ℕ}
    {V : (Fin m → 𝓧) → ℝ≥0∞} (hV : Measurable V) (k : ℕ) :
    ∫⁻ ω, seqBlockProd m V k ω ∂Measure.infinitePi (fun _ : ℕ ↦ P) =
      (∫⁻ x, V x ∂Measure.pi fun _ : Fin m ↦ P) ^ k := by
  rw [lintegral_seqBlockProd _ hV, Finset.prod_const, Finset.card_range]

/-- **Wald's bound along blocks.** Let `v` be a measurable function of `m` terms, bounded above by
`C`, whose means under the laws `Measure.pi fun i ↦ μ (j * m + i)` of the blocks are at least
`a > 0`. Under the product `Measure.infinitePi μ` of probability measures, the first time at which
the sum of the values of `v` over the blocks of `m` terms reaches `b` has expectation at most
`(b + C) / a`: the values of `v` on the blocks are independent
(`ProbabilityTheory.iIndepFun.lintegral_hittingAfter_sum_le`). -/
theorem lintegral_hittingAfter_sum_seqBlock_le (μ : ℕ → Measure 𝓧)
    [∀ i, IsProbabilityMeasure (μ i)] {m : ℕ} {v : (Fin m → 𝓧) → ℝ} (hv : Measurable v)
    {C : ℝ} (hvC : ∀ x, v x ≤ C) {a : ℝ} (ha : 0 < a)
    (hva : ∀ j, a ≤ ∫ x, v x ∂Measure.pi fun i : Fin m ↦ μ (j * m + i)) (b : ℝ) :
    ∫⁻ ω, ENat.toENNReal (Function.hittingAfter (fun k ↦ ∑ j ∈ Finset.range k, v (seqBlock m j ω))
      (Set.Ici b) 0) ∂Measure.infinitePi μ ≤
      ENNReal.ofReal ((b + C) / a) :=
  ((iIndepFun_seqBlock μ m).comp (fun _ ↦ v) fun _ ↦ hv).lintegral_hittingAfter_sum_le
    (fun j ↦ hv.comp (measurable_seqBlock m j)) ha
    (fun j ↦ (hva j).trans_eq (integral_comp_seqBlock μ m j hv.aestronglyMeasurable).symm)
    (fun _ ↦ ae_of_all _ fun _ ↦ hvC _) b

/-- **Wald's bound for a random time dominated by the walk along blocks.** Let `v` be a measurable
function of `m ≠ 0` terms, bounded above by `C`, whose means under the laws
`Measure.pi fun i ↦ μ (j * m + i)` of the blocks are at least `a > 0`, and let `τ` be a random time
with `τ ω ≤ k m` whenever the sum of the values of `v` over the first `k` blocks of `m` terms of `ω`
reaches `b`. Under the product `Measure.infinitePi μ` of probability measures, the expectation of
`τ` is at most `m (b + C) / a`. -/
theorem lintegral_toENNReal_le_of_le_sum_seqBlock (μ : ℕ → Measure 𝓧)
    [∀ i, IsProbabilityMeasure (μ i)] {m : ℕ} (hm : m ≠ 0) {v : (Fin m → 𝓧) → ℝ}
    (hv : Measurable v) {C : ℝ} (hvC : ∀ x, v x ≤ C) {a : ℝ} (ha : 0 < a)
    (hva : ∀ j, a ≤ ∫ x, v x ∂Measure.pi fun i : Fin m ↦ μ (j * m + i)) {b : ℝ}
    {τ : (ℕ → 𝓧) → WithTop ℕ}
    (hτ : ∀ k ω, b ≤ ∑ j ∈ Finset.range k, v (seqBlock m j ω) → τ ω ≤ (k * m : ℕ)) :
    ∫⁻ ω, ENat.toENNReal (τ ω) ∂Measure.infinitePi μ ≤ ENNReal.ofReal (m * (b + C) / a) := by
  -- `τ` is at most `m` times the number of blocks over which the sum of `v` reaches `b`
  calc ∫⁻ ω, ENat.toENNReal (τ ω) ∂Measure.infinitePi μ
  _ ≤ ∫⁻ ω, m * ENat.toENNReal
        (Function.hittingAfter (fun k ↦ ∑ j ∈ Finset.range k, v (seqBlock m j ω)) (Set.Ici b) 0)
        ∂Measure.infinitePi μ :=
    lintegral_mono fun ω ↦
      Function.toENNReal_le_mul_toENNReal_hittingAfter hm fun k _ hk ↦ hτ k ω hk
  _ = m * ∫⁻ ω, ENat.toENNReal
        (Function.hittingAfter (fun k ↦ ∑ j ∈ Finset.range k, v (seqBlock m j ω)) (Set.Ici b) 0)
        ∂Measure.infinitePi μ :=
    lintegral_const_mul' _ _ (ENNReal.natCast_ne_top m)
  _ ≤ m * ENNReal.ofReal ((b + C) / a) := by
    gcongr
    exact lintegral_hittingAfter_sum_seqBlock_le μ hv hvC ha hva b
  _ = ENNReal.ofReal (m * (b + C) / a) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_div_assoc]

/-- **Expected number of blocks of a block test.** Let `v` be a measurable function on `m`
observations, bounded above by `C`, of mean `a > 0` under `Q₁ ^ m`. Under the i.i.d. law of
`Q₁`, the first number of blocks of `m` observations over which the product of the bets `exp v`
reaches `c`, with `log c = b`, has expectation at most `(b + C) / a`. -/
theorem lintegral_hittingAfter_seqBlockProd_le (Q₁ : Measure 𝓧) [IsProbabilityMeasure Q₁]
    {m : ℕ} {v : (Fin m → 𝓧) → ℝ} (hv : Measurable v) {C : ℝ} (hvC : ∀ x, v x ≤ C)
    (ha : 0 < ∫ x, v x ∂Measure.pi fun _ : Fin m ↦ Q₁) {c : ℝ≥0∞} {b : ℝ}
    (hcb : ENNReal.log c = b) :
    ∫⁻ ω, ENat.toENNReal (Function.hittingAfter
      (seqBlockProd m (fun x ↦ ENNReal.ofReal (Real.exp (v x))) · ω) (Set.Ici c) 0)
        ∂Measure.infinitePi (fun _ : ℕ ↦ Q₁) ≤
      ENNReal.ofReal ((b + C) / ∫ x, v x ∂Measure.pi fun _ : Fin m ↦ Q₁) := by
  -- the sums of the values of `v` over blocks
  set S : ℕ → (ℕ → 𝓧) → ℝ := fun k ω ↦ ∑ j ∈ Finset.range k, v (seqBlock m j ω)
  -- the product of the bets over `k` blocks reaches `c` when the sum of `v` reaches `b`
  have hN (ω : ℕ → 𝓧) :
      Function.hittingAfter (seqBlockProd m (fun x ↦ ENNReal.ofReal (Real.exp (v x))) · ω)
        (Set.Ici c) 0 = Function.hittingAfter (S · ω) (Set.Ici b) 0 := by
    refine Function.hittingAfter_congr fun k _ ↦ ?_
    rw [Set.mem_Ici, Set.mem_Ici]
    exact le_seqBlockProd_ofReal_exp_iff hcb
  -- Wald's bound for the number of blocks over which the sum of `v` reaches `b`
  simp_rw [hN]
  exact lintegral_hittingAfter_sum_seqBlock_le (fun _ ↦ Q₁) hv hvC ha (fun _ ↦ le_rfl) b

/-- **Expected waiting time of an event in an i.i.d. sequence.** Under the i.i.d. law of `P`, the
number of terms until the first one in a measurable set `s`, this term included, has expectation
`(P s)⁻¹`, which is infinite when `P s = 0`. -/
theorem lintegral_hittingAfter_eval_add_one (P : Measure 𝓧) [IsProbabilityMeasure P] {s : Set 𝓧}
    (hs : MeasurableSet s) :
    ∫⁻ ω, (ENat.toENNReal (Function.hittingAfter ω s 0) + 1)
      ∂Measure.infinitePi (fun _ : ℕ ↦ P) = (P s)⁻¹ := by
  -- the first index of a term in `s` exceeds `n` when none of the first `n + 1` terms is in `s`
  have hset (n : ℕ) : {ω : ℕ → 𝓧 | (n : WithTop ℕ) < Function.hittingAfter ω s 0} =
      (Finset.range (n + 1) : Set ℕ).pi fun _ ↦ sᶜ := by
    ext ω
    rw [Set.mem_ofPred_eq, ← not_le, Nat.cast_withTop, Function.hittingAfter_le_iff]
    simp [Set.mem_pi]
  rw [lintegral_add_right _ measurable_const,
    lintegral_toENNReal_eq_tsum_measure_lt
      (measurable_hittingAfter_coord hs 0).aemeasurable,
    lintegral_const, measure_univ, one_mul]
  simp_rw [hset, Measure.infinitePi_pi _ fun _ _ ↦ hs.compl, Finset.prod_const, Finset.card_range]
  -- with the term `1` in front, the sum is the geometric series of ratio `P sᶜ`
  have h := tsum_eq_zero_add' (f := fun n ↦ P sᶜ ^ n) CompleteLattice.summable
  rw [pow_zero, add_comm] at h
  rw [← h, ENNReal.tsum_geometric, ← prob_compl_eq_one_sub hs.compl, compl_compl]

/-- **Expected waiting time of an event of one block.** Let `B` be a measurable set of `m ≠ 0`
terms, and let `τ` be a random time that is at most `(j + 1) * m` whenever the block `j` of `m`
terms is in `B`. Under the i.i.d. law of `P`, the expectation of `τ` is at most `m / P ^ m (B)`. -/
theorem lintegral_toENNReal_le_div_of_seqBlock_mem (P : Measure 𝓧) [IsProbabilityMeasure P]
    {m : ℕ} (hm : m ≠ 0) {B : Set (Fin m → 𝓧)} (hB : MeasurableSet B) {τ : (ℕ → 𝓧) → WithTop ℕ}
    (hτ : ∀ j ω, seqBlock m j ω ∈ B → τ ω ≤ ((j + 1) * m : ℕ)) :
    ∫⁻ ω, ENat.toENNReal (τ ω) ∂Measure.infinitePi (fun _ : ℕ ↦ P) ≤
      m / Measure.pi (fun _ : Fin m ↦ P) B := by
  set σ : (ℕ → Fin m → 𝓧) → WithTop ℕ := fun ω ↦ Function.hittingAfter ω B 0
  have hσ : Measurable fun z ↦ ENat.toENNReal (σ z) + 1 :=
    ((Measurable.of_discrete (f := fun t : WithTop ℕ ↦ ENat.toENNReal t)).comp
      (measurable_hittingAfter_coord hB 0)).add_const 1
  -- pathwise, `τ` is at most `m` times the number of blocks until the first one in `B`
  have hle (ω : ℕ → 𝓧) :
      ENat.toENNReal (τ ω) ≤ m * (ENat.toENNReal (σ fun j ↦ seqBlock m j ω) + 1) := by
    rcases eq_or_ne (σ fun j ↦ seqBlock m j ω) ⊤ with htop | htop
    · rw [ENat.toENNReal_eq_top.2 htop, top_add, ENNReal.mul_top (mod_cast hm)]
      exact le_top
    · obtain ⟨j, hj⟩ := WithTop.exists_eq_natCast_of_ne_top htop
      have hjB : seqBlock m (σ fun j ↦ seqBlock m j ω).untopA ω ∈ B :=
        Function.hittingAfter_mem_of_ne_top htop
      rw [hj, WithTop.untopA_natCast] at hjB
      calc ENat.toENNReal (τ ω)
      _ ≤ ENat.toENNReal (((j + 1) * m : ℕ) : WithTop ℕ) := ENat.toENNReal_le.2 (hτ j ω hjB)
      _ = m * (ENat.toENNReal (σ fun j ↦ seqBlock m j ω) + 1) := by
        rw [hj, ENat.toENNReal_withTop_natCast, ENat.toENNReal_withTop_natCast]
        push_cast
        ring
  calc ∫⁻ ω, ENat.toENNReal (τ ω) ∂Measure.infinitePi (fun _ : ℕ ↦ P)
  _ ≤ ∫⁻ ω, m * (ENat.toENNReal (σ fun j ↦ seqBlock m j ω) + 1)
      ∂Measure.infinitePi (fun _ : ℕ ↦ P) := lintegral_mono hle
  _ = m * ∫⁻ z, (ENat.toENNReal (σ z) + 1)
      ∂Measure.infinitePi (fun _ : ℕ ↦ Measure.pi fun _ : Fin m ↦ P) := by
    have h := (measurePreserving_seqBlock_infinitePi (fun _ ↦ P) m).lintegral_comp hσ
    rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top m), h]
  _ = m / Measure.pi (fun _ : Fin m ↦ P) B := by
    rw [lintegral_hittingAfter_eval_add_one _ hB, div_eq_mul_inv]

/-- **Lower deviations along blocks are summable.** Let `v` be a measurable bounded function of
`m ≠ 0` terms whose mean under the `m`-fold product of `Q` exceeds `m θ`. Under the i.i.d. law of
`Q`, the probabilities that the sum of `v` over the complete blocks of `m` terms among the first
`n` is below `n θ` have a finite sum over `n`. -/
theorem tsum_measure_sum_seqBlock_lt_mul_ne_top (Q : Measure 𝓧) [IsProbabilityMeasure Q]
    {m : ℕ} (hm : m ≠ 0) {v : (Fin m → 𝓧) → ℝ} (hv : Measurable v) {B : ℝ}
    (hvB : ∀ x, |v x| ≤ B) {θ : ℝ} (hθ : m * θ < ∫ x, v x ∂Measure.pi fun _ : Fin m ↦ Q) :
    ∑' n : ℕ, Measure.infinitePi (fun _ : ℕ ↦ Q)
      {ω | ∑ j ∈ Finset.range (n / m), v (seqBlock m j ω) < n * θ} ≠ ∞ := by
  have : NeZero m := ⟨hm⟩
  set P := Measure.infinitePi (fun _ : ℕ ↦ Q)
  set μ := ∫ x, v x ∂Measure.pi fun _ : Fin m ↦ Q
  -- Step 1: the sums over the blocks are rarely below the line of slope `c`, `m θ < c < μ`
  set c := (m * θ + μ) / 2 with hc
  set E : ℕ → Set (ℕ → 𝓧) := fun k ↦ {ω | ∑ j ∈ Finset.range k, v (seqBlock m j ω) < c * k}
  have hE : ∑' k : ℕ, ((k : ℝ≥0∞) + 1) * P (E k) ≠ ∞ :=
    tsum_mul_measure_sum_lt_mul_ne_top (X := fun j ω ↦ v (seqBlock m j ω))
      ((iIndepFun_seqBlock (fun _ ↦ Q) m).comp (fun _ ↦ v) fun _ ↦ hv)
      (fun j ↦ (hv.comp (measurable_seqBlock m j)).aemeasurable)
      (fun j ↦ ae_of_all _ fun ω ↦ abs_le.1 (hvB _))
      (fun j ↦ (integral_comp_seqBlock (fun _ ↦ Q) m j hv.aestronglyMeasurable).ge)
      (by rw [hc]; linarith : c < μ)
  -- Step 2: from `K₀` complete blocks on, the line `n θ` is below the line `c (n / m)`
  obtain ⟨K₀, hK₀⟩ := exists_nat_ge (m * |θ| / (c - m * θ))
  have hcθ : 0 < c - m * θ := by rw [hc]; linarith
  set g : ℕ → ℝ≥0∞ := fun k ↦ if k < K₀ then 1 else P (E k)
  have hle (n : ℕ) : P {ω | ∑ j ∈ Finset.range (n / m), v (seqBlock m j ω) < n * θ} ≤
      g (n / m) := by
    by_cases hn : n / m < K₀
    · simpa [g, hn] using prob_le_one
    simp only [g, hn, ite_false]
    refine measure_mono fun ω hω ↦ ?_
    rw [Set.mem_ofPred_eq] at hω ⊢
    have hK : m * |θ| ≤ (n / m : ℕ) * (c - m * θ) :=
      (div_le_iff₀ hcθ).1 (hK₀.trans (by exact_mod_cast not_lt.1 hn))
    have hmod : ((n % m : ℕ) : ℝ) * θ ≤ m * |θ| :=
      (le_abs_self _).trans (by
        rw [abs_mul, Nat.abs_cast]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.mod_lt n (NeZero.pos m)).le)
          (abs_nonneg θ))
    have hn' : (n : ℝ) = m * (n / m : ℕ) + (n % m : ℕ) := by
      exact_mod_cast (Nat.div_add_mod n m).symm
    rw [hn'] at hω
    nlinarith
  -- Step 3: each number of blocks `k` comes from `m` values of `n`
  have hg : ∑' n : ℕ, g (n / m) = m * ∑' k, g k := by
    rw [(CompleteLattice.summable.hasSum.comp_nat_div hm).tsum_eq, nsmul_eq_mul]
  have hgK : ∑' k, g k ≠ ∞ := by
    have h1 : ∑' k : ℕ, (if k < K₀ then (1 : ℝ≥0∞) else 0) ≠ ∞ := by
      rw [tsum_eq_sum (s := Finset.range K₀) fun k hk ↦ by simpa using hk]
      exact ENNReal.sum_ne_top.2 fun k _ ↦ by split_ifs <;> simp
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h1, hE⟩) ?_
    rw [← tsum_add]
    refine tsum_le_tsum fun k ↦ ?_
    by_cases hk : k < K₀
    · simp [g, hk]
    · simpa [g, hk] using le_mul_of_one_le_left zero_le le_add_self
  refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle)
  rw [hg]
  exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top m) hgK

section StrongLaw

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **The strong law of large numbers along blocks.** Under the i.i.d. law of `Q`, the averages
of an integrable function over the first `k` blocks of `m` terms tend almost surely to its
expectation under the `m`-fold product of `Q`. -/
theorem strong_law_ae_seqBlock (Q : Measure 𝓧) [IsProbabilityMeasure Q] {m : ℕ}
    {g : (Fin m → 𝓧) → E} (hg : Integrable g (Measure.pi fun _ : Fin m ↦ Q)) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q),
      Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹ • ∑ j ∈ Finset.range k, g (seqBlock m j ω)) atTop
        (𝓝 (∫ x, g x ∂Measure.pi fun _ : Fin m ↦ Q)) :=
  (measurePreserving_seqBlock_infinitePi (fun _ ↦ Q) m).quasiMeasurePreserving.ae
    (TauCeti.Probability.strong_law_ae_infinitePi _ hg)

/-- **The strong law of large numbers along blocks, per observation.** Under the i.i.d. law of
`Q`, the sum of an integrable function over the complete blocks of `m` terms among the first `n`,
divided by `n`, tends almost surely to its expectation under the `m`-fold product of `Q` divided
by `m`. For `m = 0` both sides are `0`. -/
theorem strong_law_ae_seqBlock_nat_div (Q : Measure 𝓧) [IsProbabilityMeasure Q] {m : ℕ}
    {g : (Fin m → 𝓧) → E} (hg : Integrable g (Measure.pi fun _ : Fin m ↦ Q)) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q),
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ j ∈ Finset.range (n / m), g (seqBlock m j ω)) atTop
        (𝓝 ((m : ℝ)⁻¹ • ∫ x, g x ∂Measure.pi fun _ : Fin m ↦ Q)) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  filter_upwards [strong_law_ae_seqBlock Q hg] with ω hω
  refine ((LMLExplore.tendsto_nat_div_div_atTop (m := m)).smul
    (hω.comp (Nat.tendsto_div_const_atTop hm))).congr' ?_
  filter_upwards [eventually_ge_atTop m] with n hn
  have hnm : ((n / m : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.div_pos hn (Nat.pos_of_ne_zero hm)).ne'
  rw [Function.comp_apply, smul_smul]
  congr 1
  field_simp

end StrongLaw

/-- **The strong law of large numbers along the offsets.** Under the i.i.d. law of `Q`, the sum of
an integrable function `u` of `m ≥ 1` terms over the `⌊n / m⌋` blocks that end at time `n`, after
the first `n % m` terms, divided by `n`, tends almost surely to the expectation of `u` under the
`m`-fold product of `Q` divided by `m`. -/
theorem ae_tendsto_sum_seqBlock_shift_iterate_mod_div (Q : Measure 𝓧) [IsProbabilityMeasure Q]
    {m : ℕ} (hm : m ≠ 0) {u : (Fin m → 𝓧) → ℝ} (hu : Integrable u (Measure.pi fun _ : Fin m ↦ Q)) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q),
      Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range (n / m), u (seqBlock m i ((shift 𝓧)^[n % m] ω))) /
        n) atTop (𝓝 ((∫ x, u x ∂Measure.pi fun _ : Fin m ↦ Q) / m)) := by
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm
  have hae : ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q), ∀ s : Fin m,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range (n / m),
        u (seqBlock m i ((shift 𝓧)^[s] ω))) atTop
        (𝓝 ((m : ℝ)⁻¹ • ∫ x, u x ∂Measure.pi fun _ : Fin m ↦ Q)) := by
    rw [ae_all_iff]
    intro s
    exact (measurePreserving_shift_iterate Q s).quasiMeasurePreserving.ae
      (strong_law_ae_seqBlock_nat_div Q hu)
  filter_upwards [hae] with ω hω
  refine tendsto_iff_forall_eventually_mem.2 fun U hU ↦ ?_
  have hU' : U ∈ 𝓝 ((m : ℝ)⁻¹ • ∫ x, u x ∂Measure.pi fun _ : Fin m ↦ Q) := by
    rwa [smul_eq_mul, ← div_eq_inv_mul]
  filter_upwards [eventually_all.2 fun s ↦ tendsto_iff_forall_eventually_mem.1 (hω s) U hU']
    with n hn
  have h := hn ⟨n % m, Nat.mod_lt n hmpos⟩
  rwa [smul_eq_mul, ← div_eq_inv_mul] at h

/-! ### Sums over the blocks of a shifted i.i.d. sequence -/

/-- Under the i.i.d. law of `Q`, a function of the block `i` of `m` terms of the sequence shifted
by `s` terms is integrable when the function is integrable under the `m`-fold product of `Q`. -/
theorem integrable_comp_seqBlock_shift_iterate (Q : Measure 𝓧) [IsProbabilityMeasure Q] {m : ℕ}
    {E : Type*} [NormedAddCommGroup E] {u : (Fin m → 𝓧) → E}
    (hu : Integrable u (Measure.pi fun _ : Fin m ↦ Q)) (i s : ℕ) :
    Integrable (fun ω ↦ u (seqBlock m i ((shift 𝓧)^[s] ω))) (Measure.infinitePi fun _ : ℕ ↦ Q) :=
  (measurePreserving_shift_iterate Q s).integrable_comp_of_integrable
    ((measurePreserving_seqBlock (fun _ ↦ Q) m i).integrable_comp_of_integrable hu)

/-- Under the i.i.d. law of `Q`, the sum of an integrable function `u` of `m` terms over the first
`k` blocks of the sequence shifted by `s` terms has expectation `k` times the expectation of `u`
under the `m`-fold product of `Q`. -/
theorem integral_sum_seqBlock_shift_iterate (Q : Measure 𝓧) [IsProbabilityMeasure Q] {m : ℕ}
    {u : (Fin m → 𝓧) → ℝ} (hu : Integrable u (Measure.pi fun _ : Fin m ↦ Q)) (k s : ℕ) :
    ∫ ω, ∑ i ∈ Finset.range k, u (seqBlock m i ((shift 𝓧)^[s] ω))
      ∂Measure.infinitePi (fun _ : ℕ ↦ Q) = k * ∫ x, u x ∂Measure.pi fun _ : Fin m ↦ Q := by
  have hmp := measurePreserving_shift_iterate Q s
  rw [integral_finsetSum _ fun i _ ↦ integrable_comp_seqBlock_shift_iterate Q hu i s]
  have h (i : ℕ) : ∫ ω, u (seqBlock m i ((shift 𝓧)^[s] ω)) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) =
      ∫ x, u x ∂Measure.pi fun _ : Fin m ↦ Q := by
    have hi := (measurePreserving_seqBlock (fun _ ↦ Q) m i).integrable_comp_of_integrable hu
    calc ∫ ω, u (seqBlock m i ((shift 𝓧)^[s] ω)) ∂Measure.infinitePi (fun _ : ℕ ↦ Q)
    _ = ∫ ω, u (seqBlock m i ω) ∂Measure.map ((shift 𝓧)^[s])
          (Measure.infinitePi (fun _ : ℕ ↦ Q)) :=
        (integral_map (f := fun ω ↦ u (seqBlock m i ω)) hmp.measurable.aemeasurable (by
          rw [hmp.map_eq]
          exact hi.aestronglyMeasurable)).symm
    _ = ∫ x, u x ∂Measure.pi fun _ : Fin m ↦ Q := by
        rw [hmp.map_eq]
        exact integral_comp_seqBlock (fun _ ↦ Q) m i hu.aestronglyMeasurable
  simp [h]

/-- **Growth in expectation of a process above the walk along the blocks.** Let `u` be a function
of `m` terms, integrable under the `m`-fold product of `Q`, and let `X n` be functions of the
sequence with values in `EReal` such that, for all large `n`, almost surely, `X n` is at least
`c n` plus the sum of `u` over the first `n / m` blocks of `m` terms of the sequence shifted by
`s n` terms, where `c n / n → 0`. Under the i.i.d. law of `Q`, `(1/n) 𝔼[X n]` has `liminf` at
least the normalized mean `(∫ u ∂Q ^ m) / m`. -/
theorem le_liminf_eintegral_div_of_le_sum_seqBlock (Q : Measure 𝓧) [IsProbabilityMeasure Q]
    {m : ℕ} {u : (Fin m → 𝓧) → ℝ} (hu : Integrable u (Measure.pi fun _ : Fin m ↦ Q))
    {c : ℕ → ℝ} (hc : Tendsto (fun n : ℕ ↦ c n / n) atTop (𝓝 0)) {s : ℕ → ℕ}
    {X : ℕ → (ℕ → 𝓧) → EReal}
    (hX : ∀ᶠ n in atTop, ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q),
      ((c n + ∑ i ∈ Finset.range (n / m), u (seqBlock m i ((shift 𝓧)^[s n] ω)) : ℝ) : EReal) ≤
        X n ω) :
    (((∫ x, u x ∂Measure.pi fun _ : Fin m ↦ Q) / m : ℝ) : EReal) ≤
      liminf (fun n : ℕ ↦ (∫ᵉ ω, X n ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q)) / (n : EReal))
        atTop := by
  set μ := ∫ x, u x ∂Measure.pi fun _ : Fin m ↦ Q
  have hsum (n : ℕ) : Integrable (fun ω ↦ ∑ i ∈ Finset.range (n / m),
      u (seqBlock m i ((shift 𝓧)^[s n] ω))) (Measure.infinitePi (fun _ : ℕ ↦ Q)) :=
    integrable_finsetSum _ fun i _ ↦ integrable_comp_seqBlock_shift_iterate Q hu i _
  -- the expectation of the lower bound at time `n` is `c n + (n / m) μ`
  have hval (n : ℕ) : ∫ ω, (c n + ∑ i ∈ Finset.range (n / m),
      u (seqBlock m i ((shift 𝓧)^[s n] ω))) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) =
        c n + (n / m : ℕ) * μ := by
    rw [integral_add (integrable_const _) (hsum n), integral_sum_seqBlock_shift_iterate Q hu]
    simp [μ]
  have hlim : Tendsto (fun n : ℕ ↦ (c n + (n / m : ℕ) * μ) / n) atTop (𝓝 (μ / m)) := by
    have h := hc.add ((LMLExplore.tendsto_nat_div_div_atTop (m := m)).mul_const μ)
    rw [zero_add, inv_mul_eq_div] at h
    refine h.congr fun n ↦ ?_
    rw [add_div, div_mul_eq_mul_div]
  refine EReal.le_liminf_div_natCast_of_le hlim (hX.mono fun n hn ↦ ?_)
  have hcsum : Integrable (fun ω ↦ c n + ∑ i ∈ Finset.range (n / m),
      u (seqBlock m i ((shift 𝓧)^[s n] ω))) (Measure.infinitePi (fun _ : ℕ ↦ Q)) :=
    (integrable_const _).add (hsum n)
  rw [← hval n, ← eintegral_eq_integral hcsum]
  exact eintegral_mono_ae hn

/-- **Hoeffding's inequality along the blocks.** Under the i.i.d. law of `Q`, for a measurable
function `u` of `m` terms with values in `[a, b]`, the probability that the sum of `u` minus its
expectation under the `m`-fold product of `Q` over the first `k` blocks of `m` terms is at least
`t ≥ 0` is at most `exp (-2 t² / (k (b - a)²))`. -/
theorem measure_sum_seqBlock_sub_ge_le (Q : Measure 𝓧) [IsProbabilityMeasure Q] {m : ℕ}
    {u : (Fin m → 𝓧) → ℝ} (hu : Measurable u) {a b : ℝ} (hab : ∀ x, u x ∈ Set.Icc a b)
    (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Measure.infinitePi (fun _ : ℕ ↦ Q) {ω | t ≤ ∑ i ∈ Finset.range k,
      (u (seqBlock m i ω) - ∫ x, u x ∂Measure.pi fun _ : Fin m ↦ Q)} ≤
      ENNReal.ofReal (Real.exp (-(2 * t ^ 2 / (k * (b - a) ^ 2)))) := by
  -- Hoeffding's maximal inequality for the negated block values `-u (seqBlock m i ·)`, which are
  -- independent with values in `[-b, -a]`, at the horizon `k`
  have hX (i : ℕ) : ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q),
      -u (seqBlock m i ω) ∈ Set.Icc (-b) (-a) :=
    ae_of_all _ fun ω ↦ ⟨neg_le_neg (hab _).2, neg_le_neg (hab _).1⟩
  have h := LMLExplore.measure_exists_le_sum_integral_sub_le_of_iIndepFun
    ((iIndepFun_seqBlock (fun _ ↦ Q) m).comp (fun _ x ↦ -u x) fun _ ↦ hu.neg)
    (fun i ↦ (hu.comp (measurable_seqBlock m i)).neg.aemeasurable) hX ht k
  rw [neg_sub_neg] at h
  refine (measure_mono fun ω hω ↦ ?_).trans h
  refine ⟨k, le_rfl, ?_⟩
  simpa only [Function.comp_apply, integral_neg,
    integral_comp_seqBlock (fun _ ↦ Q) m _ hu.aestronglyMeasurable, neg_sub_neg,
    Set.mem_ofPred_eq] using hω

end ProbabilityTheory
