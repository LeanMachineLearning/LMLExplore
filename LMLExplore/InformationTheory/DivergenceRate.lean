/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.InformationTheory.KullbackLeibler.KLIntegral.Basic
public import LMLExplore.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.Probability.HasCondDistrib
public import Mathlib.Probability.Kernel.Invariance
public import TauCeti.Probability.Process.MarkovChain
public import TauCeti.Probability.Process.PathLaw.Basic
import LMLExplore.InformationTheory.KullbackLeibler.KLIntegral.Cond
import LMLExplore.InformationTheory.KullbackLeibler.KLIntegral.Limit
import LMLExplore.Probability.MarkovChain.MarkovProperty
import TauCeti.Probability.Kernel.Composition.MeasureCompProd
import TauCeti.Probability.Kernel.Composition.Power

/-!
# The relative entropy rate of a law of sequences from a transition kernel

Let `Q` be a finite measure on the sequences of letters of an alphabet `A`, and let `κ` be a kernel
from `A` to `A`, seen as the transition matrix `κ x {y}`. The rows `κ x` may have a mass less than
one. The rate `klRate Q κ`, written `D(Q | κ)`, is the mean under `Q` of the relative entropy of the
conditional law of a letter given the past with respect to `κ X`, for `X` the last letter of the
past [EVR26, Note 62].

A sequence `ω : ℕ → A` has no infinite past. The definition uses the pasts of finite length:
`klStep Q κ n` is the conditional relative entropy of the letter `ω (n + 1)` given the `n + 1`
letters before it, with respect to the kernel `κ` applied to the last one, `ω n`, and `klRate Q κ`
is the supremum of the `klStep Q κ n`. If `Q` is stationary, these increase with `n`, and
`klRate Q κ` is their limit (`ProbabilityTheory.tendsto_klStep_klRate`). If a letter `Y` after an
infinite past `Z` is such that the last letters of `Z` followed by `Y` have the law of the first
letters under `Q`, then `klRate Q κ` is the conditional relative entropy of `Y` given the whole
of `Z`.

## Main definitions

* `ProbabilityTheory.klStep Q κ n`: the conditional relative entropy with a past of `n + 1` letters.
* `ProbabilityTheory.klRate Q κ`: the relative entropy rate `D(Q | κ)`, the supremum over `n`.

## Main statements

The measure `Q` and the kernel `κ` are finite.

* `ProbabilityTheory.klStep_eq_eintegral`: `klStep Q κ n` is the mean of the relative entropy of the
  conditional law of the letter `ω (n + 1)` given the past with respect to `κ (ω n)`, on an
  alphabet with a countably generated σ-algebra.
* `ProbabilityTheory.klStep_eq_iSup_integral`: `klStep Q κ n` is the supremum of the means of the
  bounded bets on the next letter, the functions `g` of the `n + 1` letters of the past and of the
  next one, with `∫ exp (g (w, y)) dκ(w_n)(y) ≤ 1` for every past `w`.
* `ProbabilityTheory.monotone_klStep`: `klStep Q κ n` increases with `n` if `Q` is stationary,
  and `ProbabilityTheory.tendsto_klStep_klRate`: it then tends to `klRate Q κ`.
* `ProbabilityTheory.klRate_eq_klIntegral_of_map_eq`,
  `ProbabilityTheory.klRate_eq_eintegral_of_map_eq`: `klRate Q κ` as the conditional relative
  entropy of a letter given an infinite past, the second one as a mean, on an alphabet with a
  countably generated σ-algebra.
* `ProbabilityTheory.klRate_markovChainLaw`: for the chain of a Markov kernel `η` and of an
  invariant finite initial measure `π`, on an alphabet with a countably generated σ-algebra,
  `klRate Q κ = ∫ᵉ x, klIntegral (η x) (κ x) ∂π`.

## Implementation notes

* The matrix is a kernel, and not a function `A → A → ℝ≥0∞`: the definition and the statements of
  this file then hold on any measurable alphabet. On a countable alphabet with measurable singletons
  every matrix with summable rows is a kernel, by `ProbabilityTheory.Kernel.ofFunOfCountable`.
* The divergence is Statlib's `ProbabilityTheory.klIntegral`, in `EReal`, and not Mathlib's
  `InformationTheory.klDiv`, which subtracts the missing mass `1 - κ x univ` of the rows. The
  definition compares the joint law of the past and of the next letter with the law `Q.map _ ⊗ₘ κ`.
  It uses no regular conditional law, whose existence needs hypotheses on `A`.
* The file is adapted from `EValuesResearch/Results/DependentNulls/CountableBasic.lean` in
  `RemyDegenne/evalues_research` at commit `6db2ef6`, where the alphabet is countable, the matrices
  are functions and the conditional laws are ratios of probabilities of words.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 62, *The rate for Markov, hidden Markov and ergodic nulls*, Section 7.
-/

public section

open Filter MeasureTheory Set TauCeti.Probability
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {A : Type*} [MeasurableSpace A] {Q : Measure (ℕ → A)} {κ κ' : Kernel A A} {n : ℕ}

/-! ### A past of finite length -/

/-- **The relative entropy of a letter given a past of `n + 1` letters.** For a measure `Q` on the
sequences of letters and a kernel `κ`, seen as a transition matrix, it is the divergence of the
joint law under `Q` of the first `n + 1` letters and of the next one from the law in which the next
letter has the conditional law `κ (ω n)`, for `ω n` the last letter of the past. -/
noncomputable def klStep (Q : Measure (ℕ → A)) (κ : Kernel A A) (n : ℕ) : EReal :=
  klIntegral (Q.map fun ω ↦ (initSeg (n + 1) ω, ω (n + 1)))
    (Q.map (initSeg (n + 1)) ⊗ₘ κ.comap (fun w ↦ w (Fin.last n)) (measurable_pi_apply _))

/-- Unfolding lemma for `klStep`. -/
lemma klStep_def (Q : Measure (ℕ → A)) (κ : Kernel A A) (n : ℕ) :
    klStep Q κ n = klIntegral (Q.map fun ω ↦ (initSeg (n + 1) ω, ω (n + 1)))
      (Q.map (initSeg (n + 1)) ⊗ₘ κ.comap (fun w ↦ w (Fin.last n)) (measurable_pi_apply _)) :=
  (rfl)

/-- The first `n + 1` letters and the next one are a measurable function of the sequence. -/
private lemma measurable_initSeg_prodMk (n : ℕ) :
    Measurable fun ω : ℕ → A ↦ (initSeg (n + 1) ω, ω (n + 1)) := by
  fun_prop

/-- The first marginal of the joint law of the first `n + 1` letters and of the next one. -/
private lemma fst_map_initSeg_prodMk (Q : Measure (ℕ → A)) (n : ℕ) :
    (Q.map fun ω ↦ (initSeg (n + 1) ω, ω (n + 1))).fst = Q.map (initSeg (n + 1)) :=
  Measure.fst_map_prodMk (measurable_initSeg _) (measurable_pi_apply _)

/-- The relative entropy of a letter given the past is never `⊥`. -/
lemma klStep_ne_bot (Q : Measure (ℕ → A)) (κ : Kernel A A) (n : ℕ) : klStep Q κ n ≠ ⊥ :=
  klIntegral_ne_bot _ _

/-- If the rows of `κ` have mass at most `1` and `Q` is finite, the relative entropy of a letter
given the past is nonnegative. -/
lemma klStep_nonneg [IsFiniteMeasure Q] (hκ : ∀ x, κ x univ ≤ 1) (n : ℕ) : 0 ≤ klStep Q κ n := by
  have : IsFiniteKernel κ := ⟨1, ENNReal.one_lt_top, hκ⟩
  refine klIntegral_nonneg ?_
  rw [Measure.compProd_apply .univ, Measure.map_apply (measurable_initSeg_prodMk n) .univ]
  calc _ ≤ ∫⁻ _, 1 ∂Q.map (initSeg (n + 1)) := lintegral_mono fun w ↦ hκ _
    _ = _ := by simp [Measure.map_apply (measurable_initSeg (𝓧 := A) (n + 1)) .univ]

/-- For a finite measure `Q` and a finite kernel `κ'`, the relative entropy of a letter given the
past is antitone in the kernel. -/
@[gcongr]
lemma klStep_anti_right [IsFiniteMeasure Q] [IsFiniteKernel κ'] (h : κ ≤ κ') :
    klStep Q κ' n ≤ klStep Q κ n := by
  have : IsFiniteKernel κ := isFiniteKernel_of_le h
  refine klIntegral_anti_right (Measure.le_iff.2 fun s hs ↦ ?_)
  rw [Measure.compProd_apply hs, Measure.compProd_apply hs]
  exact lintegral_mono fun w ↦ h _ _

/-- **The relative entropy given the past as an integral.** If `q` is the conditional law under a
finite measure `Q` of the letter `ω (n + 1)` given the `n + 1` letters before it, then
`klStep Q κ n` is the mean under `Q` of the relative entropy of `q` with respect to `κ (ω n)`, for
finite kernels `q` and `κ` and an alphabet with a countably generated σ-algebra. -/
theorem klStep_eq_eintegral [MeasurableSpace.CountablyGenerated A] [IsFiniteMeasure Q]
    [IsFiniteKernel κ] {q : Kernel (Fin (n + 1) → A) A} [IsFiniteKernel q]
    (hq : HasCondDistrib (fun ω : ℕ → A ↦ ω (n + 1)) (initSeg (n + 1)) q Q) :
    klStep Q κ n = ∫ᵉ ω, klIntegral (q (initSeg (n + 1) ω)) (κ (ω n)) ∂Q := by
  rw [klStep, hq.map_eq, klIntegral_compProd_eq_eintegral,
    eintegral_map (measurable_klIntegral _ _) (measurable_initSeg _)]
  simp only [Kernel.comap_apply, initSeg_apply, Fin.val_last]

/-- **The relative entropy given the past as a supremum over bets.** For a finite measure
`Q` and a finite kernel `κ`, `klStep Q κ n` is the supremum of the means under `Q` of the bounded
measurable functions `g` of the `n + 1` letters `w` of the past and of the next letter `y`, such
that `exp (g (w, y))` has integral at most `1` in `y` under `κ w_n`, for every past `w`, with `w_n`
its last letter. -/
theorem klStep_eq_iSup_integral (Q : Measure (ℕ → A)) [IsFiniteMeasure Q] (κ : Kernel A A)
    [IsFiniteKernel κ] (n : ℕ) :
    klStep Q κ n = ⨆ (g : (Fin (n + 1) → A) × A → ℝ) (_ : Measurable g) (_ : ∃ C, ∀ p, |g p| ≤ C)
      (_ : ∀ w, ∫⁻ y, ENNReal.ofReal (Real.exp (g (w, y))) ∂κ (w (Fin.last n)) ≤ 1),
      ((∫ ω, g (initSeg (n + 1) ω, ω (n + 1)) ∂Q : ℝ) : EReal) := by
  rw [klStep, ← fst_map_initSeg_prodMk, klIntegral_fst_compProd_eq_iSup_integral]
  refine iSup_congr fun g ↦ iSup_congr fun hg ↦ ?_
  rw [integral_map (measurable_initSeg_prodMk n).aemeasurable hg.aestronglyMeasurable]
  simp only [Kernel.comap_apply]

/-- **A longer past increases the relative entropy.** For a finite measure `Q` on the sequences that
is stationary, that is, preserved by the shift, and a finite kernel `κ`, the relative entropy of a
letter given a past of `n + 1` letters increases with `n`. -/
theorem monotone_klStep [IsFiniteMeasure Q] [IsFiniteKernel κ]
    (hQ : MeasurePreserving (shift A) Q Q) : Monotone (klStep Q κ) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  -- without the first one, the first `n + 2` letters are the first `n + 1` letters of the shift
  let t (w : Fin (n + 2) → A) (i : Fin (n + 1)) : A := w i.succ
  have ht : Measurable t := by fun_prop
  have hω (ω : ℕ → A) : t (initSeg (n + 2) ω) = initSeg (n + 1) (shift A ω) := by
    ext i
    simp [t]
  have hfst : Q.map (fun ω ↦ (initSeg (n + 1) ω, ω (n + 1))) =
      (Q.map fun ω ↦ (initSeg (n + 2) ω, ω (n + 2))).map (Prod.map t id) := by
    rw [Measure.map_map (ht.prodMap measurable_id) (measurable_initSeg_prodMk _)]
    conv_lhs => rw [← hQ.map_eq, Measure.map_map (measurable_initSeg_prodMk _) hQ.measurable]
    congr 1 with ω : 1
    simp [hω]
  have hsnd : Q.map (initSeg (n + 1)) = (Q.map (initSeg (n + 2))).map t := by
    rw [Measure.map_map ht (measurable_initSeg _)]
    conv_lhs => rw [← hQ.map_eq, Measure.map_map (measurable_initSeg _) hQ.measurable]
    congr 1 with ω : 1
    simp [hω]
  rw [klStep, klStep, hfst, hsnd, ← Measure.map_prodMap_compProd_comap _ _ ht]
  exact klIntegral_map_le (ht.prodMap measurable_id)

/-! ### The rate -/

/-- **The relative entropy rate** `D(Q | κ)` of a measure `Q` on the sequences of letters from a
kernel `κ`, seen as a transition matrix [EVR26, Note 62]: the supremum over `n` of the relative
entropies `klStep Q κ n` of a letter given a past of `n + 1` letters. For a stationary `Q` it is
their limit (`tendsto_klStep_klRate`). -/
noncomputable def klRate (Q : Measure (ℕ → A)) (κ : Kernel A A) : EReal := ⨆ n, klStep Q κ n

/-- Unfolding lemma for `klRate`. -/
lemma klRate_def (Q : Measure (ℕ → A)) (κ : Kernel A A) : klRate Q κ = ⨆ n, klStep Q κ n := (rfl)

/-- The relative entropy given a past of `n + 1` letters is at most the relative entropy rate. -/
lemma klStep_le_klRate (Q : Measure (ℕ → A)) (κ : Kernel A A) (n : ℕ) : klStep Q κ n ≤ klRate Q κ :=
  le_iSup (klStep Q κ) n

/-- **The relative entropy rate as a limit.** For a finite measure `Q` on the sequences that is
stationary, that is, preserved by the shift, and a finite kernel `κ`, the relative entropy of a
letter given a past of `n + 1` letters tends to `klRate Q κ` as `n` tends to infinity. -/
theorem tendsto_klStep_klRate [IsFiniteMeasure Q] [IsFiniteKernel κ]
    (hQ : MeasurePreserving (shift A) Q Q) : Tendsto (klStep Q κ) atTop (𝓝 (klRate Q κ)) :=
  tendsto_atTop_iSup (monotone_klStep hQ)

/-- The relative entropy rate is never `⊥`. -/
lemma klRate_ne_bot (Q : Measure (ℕ → A)) (κ : Kernel A A) : klRate Q κ ≠ ⊥ :=
  ne_bot_of_le_ne_bot (klStep_ne_bot Q κ 0) (klStep_le_klRate Q κ 0)

/-- If the rows of `κ` have mass at most `1` and `Q` is finite, the relative entropy rate is
nonnegative. -/
lemma klRate_nonneg [IsFiniteMeasure Q] (hκ : ∀ x, κ x univ ≤ 1) : 0 ≤ klRate Q κ :=
  (klStep_nonneg hκ 0).trans (klStep_le_klRate Q κ 0)

/-- For a finite measure `Q` and a finite kernel `κ'`, the relative entropy rate is antitone in the
kernel. -/
@[gcongr]
lemma klRate_anti_right [IsFiniteMeasure Q] [IsFiniteKernel κ'] (h : κ ≤ κ') :
    klRate Q κ' ≤ klRate Q κ :=
  iSup_mono fun _ ↦ klStep_anti_right h

/-! ### An infinite past -/

/-- The σ-algebra of the `n + 1` last letters of a past `z`, where `z i` is the letter `i + 1` steps
back, and of the next letter increases with `n`. -/
private lemma monotone_comap_prodMap_rev :
    Monotone fun n : ℕ ↦ MeasurableSpace.comap
      (Prod.map (fun (z : ℕ → A) (i : Fin (n + 1)) ↦ z i.rev) (id : A → A)) inferInstance := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  have h : Prod.map (fun (z : ℕ → A) (i : Fin (n + 1)) ↦ z i.rev) (id : A → A) =
      Prod.map (fun (w : Fin (n + 2) → A) (i : Fin (n + 1)) ↦ w i.succ) id ∘
        Prod.map (fun (z : ℕ → A) (i : Fin (n + 2)) ↦ z i.rev) id := by
    ext p i <;> simp
  rw [h, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (Measurable.comap_le (by fun_prop))

/-- The σ-algebras of the `n + 1` last letters of a past and of the next letter generate the product
σ-algebra of the pasts and of the next letters. -/
private lemma iSup_comap_prodMap_rev :
    ⨆ n : ℕ, MeasurableSpace.comap
      (Prod.map (fun (z : ℕ → A) (i : Fin (n + 1)) ↦ z i.rev) (id : A → A)) inferInstance =
        Prod.instMeasurableSpace := by
  refine le_antisymm (iSup_le fun n ↦ Measurable.comap_le (by fun_prop)) ?_
  -- a measurable function of the last letters of the past and of the next one
  have hle (n : ℕ) {f : (Fin (n + 1) → A) × A → A} (hf : Measurable f) :
      MeasurableSpace.comap (f ∘ Prod.map (fun (z : ℕ → A) (i : Fin (n + 1)) ↦ z i.rev) id)
        inferInstance ≤ ⨆ n : ℕ, MeasurableSpace.comap
          (Prod.map (fun (z : ℕ → A) (i : Fin (n + 1)) ↦ z i.rev) (id : A → A)) inferInstance := by
    rw [← MeasurableSpace.comap_comp]
    exact le_iSup_of_le n (MeasurableSpace.comap_mono hf.comap_le)
  refine sup_le ?_ (hle 0 measurable_snd)
  rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
  refine iSup_le fun i ↦ ?_
  rw [MeasurableSpace.comap_comp]
  convert hle i (f := fun p ↦ p.1 0) (by fun_prop) using 2
  ext p
  simp

/-- **The relative entropy rate as a divergence given an infinite past.** Let `Z` be an infinite
past, with `Z ω i` the letter `i + 1` steps before the letter `Y ω`, under a finite measure `P` for
which `Z` and `Y` are almost everywhere measurable, and suppose that for every `n` the `n + 1` last
letters of `Z`, in the order of time, followed by `Y` have the law of the first `n + 2` letters
under `Q`. Then, for a finite kernel `κ`, `klRate Q κ` is the divergence of the joint law of `Z` and
`Y` from the law in which `Y` has the conditional law `κ (Z ω 0)` given the past. -/
theorem klRate_eq_klIntegral_of_map_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] [IsFiniteKernel κ] {Z : Ω → ℕ → A} {Y : Ω → A} (hZ : AEMeasurable Z P)
    (hY : AEMeasurable Y P)
    (hQ : ∀ n, P.map (fun ω ↦ (fun i : Fin (n + 1) ↦ Z ω i.rev, Y ω)) =
      Q.map fun ω ↦ (initSeg (n + 1) ω, ω (n + 1))) :
    klRate Q κ = klIntegral (P.map fun ω ↦ (Z ω, Y ω))
      (P.map Z ⊗ₘ κ.comap (fun z ↦ z 0) (measurable_pi_apply 0)) := by
  -- `r n z` is the word of the `n + 1` last letters of the past `z`, in the order of time
  let r (n : ℕ) (z : ℕ → A) (i : Fin (n + 1)) : A := z i.rev
  have hr (n : ℕ) : Measurable (r n) := by fun_prop
  have hQ1 (n : ℕ) : Q.map (initSeg (n + 1)) = (P.map Z).map (r n) := by
    rw [← fst_map_initSeg_prodMk, ← hQ, (hr n).aemeasurable.map_map_of_aemeasurable hZ]
    exact Measure.fst_map_prodMk₀ ((hr n).comp_aemeasurable hZ) hY
  rw [klIntegral_eq_iSup_map (fun n ↦ (hr n).prodMap measurable_id) monotone_comap_prodMap_rev
    iSup_comap_prodMap_rev, klRate]
  refine iSup_congr fun n ↦ ?_
  have hκ : κ.comap (fun z : ℕ → A ↦ z 0) (measurable_pi_apply 0) =
      (κ.comap (fun w : Fin (n + 1) → A ↦ w (Fin.last n)) (measurable_pi_apply _)).comap
        (r n) (hr n) := by
    ext z : 1
    simp [r, Kernel.comap_apply]
  rw [klStep, ← hQ, hQ1, hκ, ((hr n).prodMap measurable_id).aemeasurable.map_map_of_aemeasurable
    (hZ.prodMk hY), Measure.map_prodMap_compProd_comap]
  -- the two maps to the words and the next letter are equal by unfolding `r`, `∘` and `Prod.map`
  rfl

/-- **The relative entropy rate is the mean relative entropy given an infinite past**: it is
`E_P[∑ y, q {y} * log (q {y} / κ X {y})]` on a countable alphabet, for `q` the conditional law of a
letter given the past and `X` the last letter of the past. Here the past `Z` and the next letter `Y`
are as in `klRate_eq_klIntegral_of_map_eq`, the measure `P` and the kernels `κ` and `q` are finite,
and the σ-algebra of the alphabet is countably generated. -/
theorem klRate_eq_eintegral_of_map_eq [MeasurableSpace.CountablyGenerated A] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] [IsFiniteKernel κ]
    {Z : Ω → ℕ → A} {Y : Ω → A} {q : Kernel (ℕ → A) A} [IsFiniteKernel q]
    (hq : HasCondDistrib Y Z q P)
    (hQ : ∀ n, P.map (fun ω ↦ (fun i : Fin (n + 1) ↦ Z ω i.rev, Y ω)) =
      Q.map fun ω ↦ (initSeg (n + 1) ω, ω (n + 1))) :
    klRate Q κ = ∫ᵉ ω, klIntegral (q (Z ω)) (κ (Z ω 0)) ∂P := by
  rw [klRate_eq_klIntegral_of_map_eq hq.aemeasurable_fst hq.aemeasurable_snd hQ, hq.map_eq,
    klIntegral_compProd_eq_eintegral,
    eintegral_map' (measurable_klIntegral _ _).aemeasurable hq.aemeasurable_fst]
  simp only [Kernel.comap_apply]

/-! ### Markov chains -/

/-- For the chain of a Markov kernel `η` with any finite initial measure `ν`, on an alphabet with a
countably generated σ-algebra, the relative entropy of the letter `ω (n + 1)` given the past with
respect to a finite kernel `κ` is that of `η` with respect to `κ`, given the letter `ω n`. -/
theorem klStep_markovChainLaw [MeasurableSpace.CountablyGenerated A] (ν : Measure A)
    [IsFiniteMeasure ν] (η : Kernel A A) [IsMarkovKernel η] (κ : Kernel A A) [IsFiniteKernel κ]
    (n : ℕ) :
    klStep (markovChainLaw ν η) κ n =
      ∫ᵉ x, klIntegral (η x) (κ x) ∂(markovChainLaw ν η).map fun ω ↦ ω n := by
  have hq : HasCondDistrib (fun ω : ℕ → A ↦ ω (n + 1)) (initSeg (n + 1))
      (η.comap (fun w ↦ w (Fin.last n)) (measurable_pi_apply _)) (markovChainLaw ν η) := by
    simpa only [initSeg_def] using Measure.hasCondDistrib_eval_succ_markovChainLaw ν n
  rw [klStep_eq_eintegral hq, eintegral_map (measurable_klIntegral _ _) (measurable_pi_apply n)]
  simp only [Kernel.comap_apply, initSeg_apply, Fin.val_last]

/-- **The relative entropy rate of a stationary Markov chain.** For a Markov kernel `η` with an
invariant finite measure `π`, on an alphabet with a countably generated σ-algebra, the relative
entropy rate of the chain from a finite kernel `κ` is the mean under `π` of the relative entropies
of the rows of `η` with respect to those of `κ`. -/
theorem klRate_markovChainLaw [MeasurableSpace.CountablyGenerated A] {π : Measure A}
    [IsFiniteMeasure π] {η : Kernel A A} [IsMarkovKernel η] (hπ : η.Invariant π) (κ : Kernel A A)
    [IsFiniteKernel κ] :
    klRate (markovChainLaw π η) κ = ∫ᵉ x, klIntegral (η x) (κ x) ∂π := by
  have h (n : ℕ) : (markovChainLaw π η).map (fun ω ↦ ω n) = π := by
    rw [Measure.markovChainLaw_map_eval]
    exact (hπ.pow n).def
  simp_rw [klRate, klStep_markovChainLaw, h, iSup_const]

end ProbabilityTheory
