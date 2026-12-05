/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.OffsetBlockBet
public import LMLExplore.EValues.EDetector.Basic

/-!
# The restarted block-bet e-detector

Observations are i.i.d. on a measurable space `𝓧`, under a null `S₁` of probability measures. A
*block bet* is an e-variable `G` for the null `sampleNull S₁ m` of `m ≥ 1` observations. Restarted
after the first `j` observations, the product of `G` over the consecutive blocks of `m` observations
is kept at the block ends `j + k m` and set to `0` at the other times: this restarted product is an
e-process from time `j`, the change time at which it starts betting. The Shiryaev–Roberts processes
of the restarted products of countably many bets `G i`, on blocks of `m i` observations, mixed with
weights `w i` of sum at most `1`, form an e-detector for the i.i.d. null
(`ProbabilityTheory.blockRestartDetector`). After every change time `j`, it is at least the weight
`w i` times the product of `G i` over the blocks after `j` [Ram26, proof of Theorem 4.6]: a bet
that grows under a post-change law makes the e-detector large soon after the change.

## Main definitions

* `ProbabilityTheory.blockRestartDetector m G w`: the mixture with weights `w i` of the
  Shiryaev–Roberts processes of the restarted products of the bets `G i` [Ram26, (4.14)].

## Main statements

* `ProbabilityTheory.isEProcessFrom_extend_seqBlockProd_shift_iterate`: the product of a block bet
  over the blocks after the first `j` observations, `0` off the block ends, is an e-process from
  time `j`.
* `ProbabilityTheory.isEDetector_blockRestartDetector`: the restarted block-bet process is an
  e-detector [Ram26, proof of Theorem 4.6].
* `ProbabilityTheory.le_blockRestartDetector`: at the end of the block `q ≥ 1` after a change time
  `j`, it is at least `w i` times the product of `G i` over the first `q` blocks after `j`.

## Implementation notes

[Ram26, (4.14)] sums over the change times the mixtures of the restarted products; the definition
here mixes the Shiryaev–Roberts processes of each bet, the same sum in the other order, so that the
e-detector property comes from that of each Shiryaev–Roberts process
(`ProbabilityTheory.isEDetector_shiryaevRoberts`) and of countable mixtures of e-detectors
(`ProbabilityTheory.isEDetector_tsum_mul`). The restarted product is an e-process from its change
time because it is the lift (`ProbabilityTheory.IsEProcessFrom.extend`) of the product over the
blocks, a test supermartingale for the filtration sampled at the block ends
(`ProbabilityTheory.isTestSupermartingale_seqBlockProd_shift_iterate`).

The construction is adapted from
`Ramdas2026Complete/ForLMLExplore/EValues/Detection/BlockRestart.lean` in
`RemyDegenne/Ramdas2026Complete` at commit `9770e47`, whose telescoping argument along the block
grid is replaced here by optional stopping for the sampled filtration.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

public section

open MeasureTheory
open TauCeti.Probability (shift)
open scoped ENNReal

namespace ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {S₁ : Set (Measure 𝓧)}

/-- **The restarted product of a block bet is an e-process from its change time**
[Ram26, proof of Theorem 4.6]. For a null `S₁` of probability measures and a bet `G` on `m ≥ 1`
observations, an e-variable for the `m`-sample null, the product of `G` over the first `k` blocks of
`m` observations after the first `j`, at the time `j + k * m`, and `0` at the times that are not
block ends, is an e-process from time `j` for the i.i.d. null in the filtration of the
observations. -/
theorem isEProcessFrom_extend_seqBlockProd_shift_iterate (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    {m : ℕ} (hm : m ≠ 0) {G : (Fin m → 𝓧) → ℝ≥0∞} (hG : IsEVar G (sampleNull S₁ m)) (j : ℕ) :
    IsEProcessFrom (Function.extend (fun k : ℕ ↦ j + k * m)
      (fun k ω ↦ seqBlockProd m G k ((shift 𝓧)^[j] ω)) 0) j
      (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull S₁) := by
  -- the product over the blocks is a test supermartingale for the filtration sampled at the block
  -- ends, and it is `1` at the change time
  have h := ((isTestSupermartingale_seqBlockProd_shift_iterate hS₁ hm hG j).isEProcessFrom
    (j := 0) ?_).extend ((strictMono_mul_right_of_pos (Nat.pos_of_ne_zero hm)).const_add j)
  · simpa only [zero_mul, add_zero] using h
  · simpa only [seqBlockProd_zero, Pi.one_def] using isCondEVar_one

/-- **The restarted block-bet e-detector** [Ram26, (4.14)]: for bets `G i` on blocks of `m i`
observations and weights `w i`, the mixture `n ↦ ∑' i, w i * R_i n` of the Shiryaev–Roberts
processes `R_i n = ∑ j < n, Π_{i,j} n`, where `Π_{i,j}` is the product of `G i` over the blocks of
`m i` observations after the first `j`, at the block ends `j + k * m i`, and `0` at the other
times. -/
noncomputable def blockRestartDetector (m : ℕ → ℕ) (G : (i : ℕ) → (Fin (m i) → 𝓧) → ℝ≥0∞)
    (w : ℕ → ℝ≥0∞) (n : ℕ) (ω : ℕ → 𝓧) : ℝ≥0∞ :=
  ∑' i, w i * shiryaevRoberts (fun j ↦ Function.extend (fun k : ℕ ↦ j + k * m i)
    (fun k ω ↦ seqBlockProd (m i) (G i) k ((shift 𝓧)^[j] ω)) 0) n ω

variable {m : ℕ → ℕ} {G : (i : ℕ) → (Fin (m i) → 𝓧) → ℝ≥0∞} {w : ℕ → ℝ≥0∞}

lemma blockRestartDetector_def (m : ℕ → ℕ) (G : (i : ℕ) → (Fin (m i) → 𝓧) → ℝ≥0∞)
    (w : ℕ → ℝ≥0∞) (n : ℕ) (ω : ℕ → 𝓧) :
    blockRestartDetector m G w n ω =
      ∑' i, w i * shiryaevRoberts (fun j ↦ Function.extend (fun k : ℕ ↦ j + k * m i)
        (fun k ω ↦ seqBlockProd (m i) (G i) k ((shift 𝓧)^[j] ω)) 0) n ω :=
  (rfl)

/-- The restarted block-bet e-detector vanishes at time `0`. -/
@[simp]
lemma blockRestartDetector_zero (m : ℕ → ℕ) (G : (i : ℕ) → (Fin (m i) → 𝓧) → ℝ≥0∞)
    (w : ℕ → ℝ≥0∞) (ω : ℕ → 𝓧) : blockRestartDetector m G w 0 ω = 0 := by
  simp [blockRestartDetector_def]

/-- **The restarted block-bet process is an e-detector** [Ram26, proof of Theorem 4.6]: for a null
`S₁` of probability measures, bets `G i` on `m i ≥ 1` observations that are e-variables for the
`m i`-sample null, and weights `w i` of sum at most `1`, it is an e-detector for the i.i.d. null in
the filtration of the observations. -/
theorem isEDetector_blockRestartDetector (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    (hm : ∀ i, m i ≠ 0) (hG : ∀ i, IsEVar (G i) (sampleNull S₁ (m i))) (hw : ∑' i, w i ≤ 1) :
    IsEDetector (blockRestartDetector m G w) (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧))
      (iidNull S₁) := by
  have h := isEDetector_tsum_mul (fun i ↦ isEDetector_shiryaevRoberts fun j ↦
    isEProcessFrom_extend_seqBlockProd_shift_iterate hS₁ (hm i) (hG i) j) hw
  have h_eq : blockRestartDetector m G w = fun n ω ↦ ∑' i, w i * shiryaevRoberts
      (fun j ↦ Function.extend (fun k : ℕ ↦ j + k * m i)
        (fun k ω ↦ seqBlockProd (m i) (G i) k ((shift 𝓧)^[j] ω)) 0) n ω := by
    ext n ω
    exact blockRestartDetector_def m G w n ω
  rw [h_eq]
  exact h

/-- **The e-detector dominates each bet after each change time** [Ram26, proof of Theorem 4.6]: at
the end `j + q * m i` of the block `q ≥ 1` after the change time `j`, the restarted block-bet
e-detector is at least `w i` times the product of `G i` over the first `q` blocks of `m i`
observations after the first `j`. -/
lemma le_blockRestartDetector {i : ℕ} (hm : m i ≠ 0) (j : ℕ) {q : ℕ} (hq : q ≠ 0) (ω : ℕ → 𝓧) :
    w i * seqBlockProd (m i) (G i) q ((shift 𝓧)^[j] ω) ≤
      blockRestartDetector m G w (j + q * m i) ω := by
  have hj : j ∈ Finset.range (j + q * m i) := by
    have := Nat.mul_pos (Nat.pos_of_ne_zero hq) (Nat.pos_of_ne_zero hm)
    rw [Finset.mem_range]
    omega
  -- at the block end `j + q * m i`, the restarted product is the product over `q` blocks
  have hext := ((strictMono_mul_right_of_pos (Nat.pos_of_ne_zero hm)).const_add j).injective
    |>.extend_apply (fun k ω ↦ seqBlockProd (m i) (G i) k ((shift 𝓧)^[j] ω)) 0 q
  rw [blockRestartDetector_def]
  refine le_trans ?_ (le_tsum _ i)
  rw [shiryaevRoberts_apply]
  refine mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ (Finset.single_le_sum
    (f := fun j' ↦ Function.extend (fun k : ℕ ↦ j' + k * m i)
      (fun k ω ↦ seqBlockProd (m i) (G i) k ((shift 𝓧)^[j'] ω)) 0 (j + q * m i) ω)
    (fun _ _ ↦ zero_le) hj)) zero_le
  exact (congrFun hext ω).symm

end ProbabilityTheory
