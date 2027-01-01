/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Analysis.Subadditive
public import LMLExplore.EValues.KLInf.Basic
public import LMLExplore.EValues.Null.Basic
public import LMLExplore.InformationTheory.KullbackLeibler.Bernoulli
public import Statlib.Divergence.KullbackLeibler.CondKL
public import Statlib.EValues.Product
public import Statlib.EValues.RIPr
import LMLExplore.Analysis.SpecialFunctions.Log.ENNRealLog
import LMLExplore.EValues.EffectiveSet.Basic
import LMLExplore.EValues.KLInf.Map
import LMLExplore.EValues.TestBet
import LMLExplore.InformationTheory.KullbackLeibler.KLIntegral.Basic
import LMLExplore.MeasureTheory.Constructions.Pi
import LMLExplore.MeasureTheory.Integral.BoundedMeasurable
import TauCeti.MeasureTheory.MeasurableSpace.Embedding

/-!
# The optimal growth rate of e-variables against an i.i.d. null

For a law `Q₁` on `𝓧` (the alternative) and a set `S₁` of laws on `𝓧` (the null), the
`n`-sample e-variables are the e-variables for the `n`-fold products `P ^ n` of the members `P`
of `S₁`. Their maximal expected logarithm under `Q₁ ^ n`,
`maxLogGrowth Q₁ S₁ n`, is the largest e-power `maxEPower` of the `n`-sample null, which the
duality (`maxEPower_eq_klInf_effectiveSet`) writes as the smallest relative entropy from `Q₁ ^ n`
to the effective null of the `n`-sample null. It is superadditive in `n`, so that
`maxLogGrowth Q₁ S₁ n / n` converges to its supremum, the bipolar rate `bipolarRate Q₁ S₁`: the
optimal growth rate of the evidence against the i.i.d. null, per observation. It is at most the
smallest relative entropy `klInf Q₁ S₁` from `Q₁` to the null, and can be smaller
(Ram and Ramdas, Proposition 5.4).

The statements assume that `Q₁` is a probability measure and that the members of the null have
mass at most `1` (finite measures for the comparison with the relative entropy), and nothing
else: no domination, convexity or compactness.

## Main definitions

* `ProbabilityTheory.maxLogGrowth Q₁ S₁ n`: the maximal expected logarithm, under the `n`-fold
  product of `Q₁`, of the e-variables for the `n`-fold products of the members of `S₁`.
* `ProbabilityTheory.bipolarRate Q₁ S₁`: the supremum over `n ≥ 1` of `maxLogGrowth Q₁ S₁ n / n`.

## Main statements

* `ProbabilityTheory.maxLogGrowth_add_eq_maxEPower_prod`: the growth of `m + n` observations is
  the largest e-power, under `Q₁ ^ m ⊗ Q₁ ^ n`, of the products `P ^ m ⊗ P ^ n`, `P ∈ S₁`.
* `ProbabilityTheory.maxLogGrowth_eq_zero_iff_pi_mem_effectiveSet_sampleNull`:
  `maxLogGrowth Q₁ S₁ n` vanishes exactly when `Q₁ ^ n` is in the effective null of the
  `n`-sample null.
* `ProbabilityTheory.maxLogGrowth_add_le`: `maxLogGrowth Q₁ S₁` is superadditive [RR26, Lemma 3.2].
* `ProbabilityTheory.monotone_maxLogGrowth`: `maxLogGrowth Q₁ S₁` is monotone.
* `ProbabilityTheory.tendsto_maxLogGrowth_div_bipolarRate`: `maxLogGrowth Q₁ S₁ n / n` tends to
  the bipolar rate [RR26, Lemma 3.2].
* `ProbabilityTheory.maxLogGrowth_le_mul_bipolarRate`:
  `maxLogGrowth Q₁ S₁ n ≤ n * bipolarRate Q₁ S₁` for `n ≠ 0`.
* `ProbabilityTheory.maxLogGrowth_ne_top_of_bipolarRate_ne_top`: against a null of measures of mass
  at most `1`, `maxLogGrowth Q₁ S₁ n` is finite for every `n` when the bipolar rate is.
* `ProbabilityTheory.mul_maxLogGrowth_one_le`: `n * maxLogGrowth Q₁ S₁ 1 ≤ maxLogGrowth Q₁ S₁ n`.
* `ProbabilityTheory.IsEVar.integral_le_maxLogGrowth`,
  `ProbabilityTheory.integral_div_le_bipolarRate`: a function `f` with `exp f` an `n`-sample
  e-variable has mean at most `maxLogGrowth Q₁ S₁ n`, and normalized mean at most the bipolar rate.
* `ProbabilityTheory.klBer_max_div_le_bipolarRate`: under a null of measures of mass at most `1`,
  a measurable event `A` of `m` observations has
  `klBer (max (Q ^ m (A)) a) a / m ≤ bipolarRate Q S₁` for every probability measure `Q` and every
  level `a` bounding its probability under the null [Ram26, (3.8)].
* `ProbabilityTheory.exists_isEVar_lt_eintegral_of_lt_bipolarRate`: a level `t` below the bipolar
  rate is beaten by an e-variable of some number `m + 1` of observations, with expected logarithm
  above `t * (m + 1)`.
* `ProbabilityTheory.maxLogGrowth_one_le_bipolarRate`: the growth of one observation is at most
  the bipolar rate.
* `ProbabilityTheory.absolutelyContinuousSet_of_bipolarRate_ne_top`: if the bipolar rate of `Q₁`
  against a null of measures of mass at most `1` is finite, then `Q₁` is absolutely continuous with
  respect to the null, `Q₁.AbsolutelyContinuousSet S₁`.
* `ProbabilityTheory.maxLogGrowth_zero`: for a nonempty null, with no observation, `maxLogGrowth`
  vanishes.
* `ProbabilityTheory.maxLogGrowth_anti`, `ProbabilityTheory.bipolarRate_anti`: both are antitone
  in the null.
* `ProbabilityTheory.maxLogGrowth_map_le`, `ProbabilityTheory.bipolarRate_map_le`,
  `ProbabilityTheory.bipolarRate_trim_le`: data processing, along a measurable map or a
  sub-σ-algebra.
* `MeasurableEmbedding.maxLogGrowth_map_left`, `MeasurableEmbedding.bipolarRate_map_left`: for a
  measurable embedding `φ`, the values of `Q₁.map φ` against a null `S` are those of `Q₁` against
  the restrictions `P.comap φ`, `P ∈ S`, for any alternative and any null.
* `MeasurableEmbedding.bipolarRate_map_eq`: the bipolar rate does not change when the alternative
  and the null are pushed forward along a measurable embedding.
* `MeasurableEquiv.maxLogGrowth_map_eq`, `MeasurableEquiv.bipolarRate_map_eq`: both are invariant
  under a measurable equivalence, for any alternative and any null.
* `ProbabilityTheory.maxLogGrowth_prod_eq_add`, `ProbabilityTheory.bipolarRate_prod_eq_add`: on
  independent pairs, against the products of the members of two nulls of measures of mass at most
  `1`, both are the sums of the values for the two coordinates.
* `ProbabilityTheory.bipolarRate_prod_left`: the bipolar rate does not change when an independent
  variable of a known law is added to each observation, for a null of measures of mass at most `1`
  [EVR26, Notes 60, 61 and 71].
* `ProbabilityTheory.maxLogGrowth_map_eq_maxEPower_map`: the growth of `n` observations of the
  images by a measurable map `φ` is the largest e-power of the images of the `n`-sample laws by
  `φ` applied to each coordinate.
* `ProbabilityTheory.IsEVar.eintegral_log_le_maxLogGrowth_map`: an `n`-sample e-variable that is a
  function of the images of the observations by `φ` has expected logarithm at most the growth of
  the images.
* `ProbabilityTheory.maxLogGrowth_le_mul_klIntegral`,
  `ProbabilityTheory.bipolarRate_le_klIntegral`, `ProbabilityTheory.bipolarRate_le_klInf`: for a
  null of finite measures, the growth of `n` observations is at most `n` times the relative entropy
  from `Q₁` to any member, and the bipolar rate is at most the smallest relative entropy from `Q₁`
  to the null [RR26, proof of Theorem 4.1].
* `ProbabilityTheory.maxLogGrowth_pi_sampleNull`, `ProbabilityTheory.bipolarRate_pi_sampleNull`:
  `n` observations of blocks of `k` observations are `n * k` observations, so the bipolar rate of
  the blocks is `k` times the bipolar rate.
* `ProbabilityTheory.maxLogGrowth_singleton`: the growth of `n` observations against the simple
  null `{P}` of a measure of mass at most one is `n * klIntegral Q₁ P`.
* `ProbabilityTheory.bipolarRate_singleton`,
  `ProbabilityTheory.bipolarRate_singleton_eq_klDiv`: for a simple null `{P}`, the bipolar rate is
  `klIntegral Q₁ P` for a measure `P` of mass at most one, and `klDiv Q₁ P` for a probability
  measure `P`.
* `ProbabilityTheory.bipolarRate_dirac`: at the point mass at `x`, on a space with measurable
  singletons and against a null of σ-finite measures, the bipolar rate is
  `log (1 / ⨆ P ∈ S₁, P {x})`.
* `ProbabilityTheory.le_bipolarRate_of_tendsto`: a lower bound on the bipolar rate from real lower
  bounds on `maxLogGrowth Q₁ S₁ (n + 1)` whose quotients by `n + 1` converge.
* `ProbabilityTheory.log_inv_le_bipolarRate_of_forall_le_maxLogGrowth`: for `ε ≤ 1`, the lower
  bound `log (1 / ε)` on the bipolar rate from the lower bounds `log (1 / (n ε ^ (n - 1)))` on
  `maxLogGrowth Q₁ S₁ n`.
* `ProbabilityTheory.isEVar_inv_two_add_inv_two_mul_indicator`: if `e ^ t P (A) ≤ 1` for every
  member `P` of a set of measures of mass at most one, `1/2 + (1/2) e ^ t 1_A` is an e-variable
  for it; `ProbabilityTheory.sub_log_two_le_eintegral_log_inv_two_add_inv_two_mul_indicator`: its
  expected logarithm under a probability measure `Q` is at least `t Q (A) - log 2`.
* `ProbabilityTheory.exists_isEVar_exp_and_sub_log_two_le_integral`: the same bet as a bounded
  measurable logarithm `g`, with `exp g` an e-variable and mean at least `t Q (A) - log 2`.
* `ProbabilityTheory.mul_measureReal_sub_log_two_le_mul_bipolarRate`: an event `A` of `n ≠ 0`
  observations and of an independent variable of a known law, with probability at most `exp (-s)`
  under a null of measures of mass at most `1`, has `s Q (A) - log 2 ≤ n * bipolarRate Q₁ S₁`, where
  `Q (A)` is its probability under the alternative [EVR26, Notes 60, 61 and 71].

## Implementation notes

The block lemmas `ProbabilityTheory.maxLogGrowth_pi_sampleNull` and
`ProbabilityTheory.bipolarRate_pi_sampleNull` are adapted from `maxLogGrowth_pi_sampleNull` and
`bipolarRate_pi_sampleNull_le` of `EValuesResearch/Results/PartitionRate.lean`, and are used as in
`EValuesResearch/Results/Envelopes.lean` (both at commit `83205cb`), in the paper project
`RemyDegenne/evalues_research`; they serve the comparison of the bipolar rate with the envelopes of
the smallest relative entropy [EVR26, Note 15].

The statements along a measurable embedding and a measurable equivalence are adapted from
`EValuesResearch/ForLMLExplore/EValues/BipolarRate/MeasurableEmbedding.lean` and
`EValuesResearch/ForLMLExplore/EValues/BipolarRate/Basic.lean` in the same project at commit
`6db2ef6`, where the measures are finite. They have no hypothesis on the masses, since `Measure.pi`
commutes with images and restrictions along measurable embeddings for all measures
(`MeasureTheory.Measure.pi_map_piMap`, `MeasureTheory.Measure.pi_comap_piMap`).

`ProbabilityTheory.klBer_max_div_le_bipolarRate` is adapted from
`Ramdas2026Complete/Ram2026/BoundedBet.lean` and `Ramdas2026Complete/Ram2026/Theorem3_23.lean`
(commit `14042ee`) in the paper project `RemyDegenne/Ramdas2026Complete`, rewritten on the API of
LMLExplore.

`ProbabilityTheory.bipolarRate_prod_left` and
`ProbabilityTheory.mul_measureReal_sub_log_two_le_mul_bipolarRate` are adapted from
`EValuesResearch/ForLMLExplore/EValues/BipolarRate/Basic.lean` in `RemyDegenne/evalues_research` at
commit `6db2ef6`, where the null is a set of probability measures. Here the first one is the case of
a simple null in the additivity on independent pairs, `ProbabilityTheory.bipolarRate_prod_eq_add`.

## References

* [RR26] A. Ram and A. Ramdas, *The optimal betting wealth growth rate*, arXiv:2604.25280v1.
* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 15, *When does the bipolar rate equal KL_inf? A variational formula*, and Notes
  60, 61 and 71.
-/

public section

open MeasureTheory Filter InformationTheory LMLExplore
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {Q₁ P : Measure 𝓧} {S₁ T₁ : Set (Measure 𝓧)}
  {n : ℕ}

/-- The maximal expected logarithm of an `n`-sample e-variable for the i.i.d. laws of `S₁`, under
the `n`-fold product of `Q₁`: the supremum of `∫ᵉ x, log (E x) ∂Q₁ ^ n` over the functions
`E : (Fin n → 𝓧) → ℝ≥0∞` that are e-variables for `{P ^ n | P ∈ S₁}`. -/
noncomputable def maxLogGrowth (Q₁ : Measure 𝓧) (S₁ : Set (Measure 𝓧)) (n : ℕ) : EReal :=
  maxEPower (Measure.pi fun _ : Fin n ↦ Q₁) (sampleNull S₁ n)

/-- The bipolar rate of `Q₁` against the i.i.d. null generated by `S₁`: the supremum over `n ≥ 1`
of the maximal expected logarithm of an `n`-sample e-variable, divided by `n`. It is also the limit
of these normalized values [RR26, Lemma 3.2] (`tendsto_maxLogGrowth_div_bipolarRate`), and Ram
and Ramdas show that it is the optimal growth rate of e-processes against the null. -/
noncomputable def bipolarRate (Q₁ : Measure 𝓧) (S₁ : Set (Measure 𝓧)) : EReal :=
  ⨆ n : ℕ, maxLogGrowth Q₁ S₁ (n + 1) / ((n + 1 : ℕ) : EReal)

lemma maxLogGrowth_def (Q₁ : Measure 𝓧) (S₁ : Set (Measure 𝓧)) (n : ℕ) :
    maxLogGrowth Q₁ S₁ n = maxEPower (Measure.pi fun _ : Fin n ↦ Q₁)
      (sampleNull S₁ n) :=
  (rfl)

lemma bipolarRate_def (Q₁ : Measure 𝓧) (S₁ : Set (Measure 𝓧)) :
    bipolarRate Q₁ S₁ = ⨆ n : ℕ, maxLogGrowth Q₁ S₁ (n + 1) / ((n + 1 : ℕ) : EReal) :=
  (rfl)

/-- The maximal expected logarithm of an `n`-sample e-variable, for a null of measures of mass at
most `1`, is nonnegative, as the constant `1` is an e-variable. -/
lemma maxLogGrowth_nonneg (Q₁ : Measure 𝓧) (hS₁ : ∀ P ∈ S₁, P Set.univ ≤ 1) (n : ℕ) :
    0 ≤ maxLogGrowth Q₁ S₁ n :=
  maxEPower_nonneg _ (measure_univ_le_one_of_mem_sampleNull hS₁ n)

/-- For a probability measure `Q₁` and a null of measures of mass at most `1`, the maximal expected
logarithm of an `n`-sample e-variable vanishes exactly when `Q₁ ^ n` is in the effective null of
the `n`-sample null. -/
theorem maxLogGrowth_eq_zero_iff_pi_mem_effectiveSet_sampleNull (Q₁ : Measure 𝓧)
    [IsProbabilityMeasure Q₁] (hS₁ : ∀ P ∈ S₁, P Set.univ ≤ 1) (n : ℕ) :
    maxLogGrowth Q₁ S₁ n = 0 ↔
      (Measure.pi fun _ : Fin n ↦ Q₁) ∈ effectiveSet (sampleNull S₁ n) := by
  rw [maxLogGrowth_def]
  exact maxEPower_eq_zero_iff_mem_effectiveSet (measure_univ_le_one_of_mem_sampleNull hS₁ n)

/-- The normalized maximal expected logarithm of an `n`-sample e-variable is at most the bipolar
rate, for `n ≠ 0`. -/
lemma maxLogGrowth_div_le_bipolarRate (Q₁ : Measure 𝓧) (S₁ : Set (Measure 𝓧)) (hn : n ≠ 0) :
    maxLogGrowth Q₁ S₁ n / n ≤ bipolarRate Q₁ S₁ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  exact le_iSup (fun k : ℕ ↦ maxLogGrowth Q₁ S₁ (k + 1) / ((k + 1 : ℕ) : EReal)) k

/-- A function `f` of `n` observations, integrable under `Q₁ ^ n`, with `exp f` an e-variable for
the `n`-sample null, has mean `∫ f ∂Q₁ ^ n` at most `maxLogGrowth Q₁ S₁ n`: its mean is the
expected logarithm of `exp f`. -/
lemma IsEVar.integral_le_maxLogGrowth {f : (Fin n → 𝓧) → ℝ}
    (hfe : IsEVar (fun x ↦ ENNReal.ofReal (Real.exp (f x))) (sampleNull S₁ n))
    (hf : Integrable f (Measure.pi fun _ : Fin n ↦ Q₁)) :
    ((∫ x, f x ∂Measure.pi (fun _ : Fin n ↦ Q₁) : ℝ) : EReal) ≤ maxLogGrowth Q₁ S₁ n := by
  rw [← eintegral_eq_integral hf, maxLogGrowth_def]
  simpa only [ENNReal.log_ofReal_exp] using hfe.eintegral_log_le_maxEPower _

/-- A function `f` of `n ≠ 0` observations, integrable under `Q₁ ^ n`, with `exp f` an e-variable
for the `n`-sample null, has normalized mean `(∫ f ∂Q₁ ^ n) / n` at most the bipolar rate. -/
lemma integral_div_le_bipolarRate (hn : n ≠ 0) {f : (Fin n → 𝓧) → ℝ}
    (hf : Integrable f (Measure.pi fun _ : Fin n ↦ Q₁))
    (hfe : IsEVar (fun x ↦ ENNReal.ofReal (Real.exp (f x))) (sampleNull S₁ n)) :
    (((∫ x, f x ∂Measure.pi (fun _ : Fin n ↦ Q₁)) / n : ℝ) : EReal) ≤ bipolarRate Q₁ S₁ := by
  rw [EReal.coe_div, EReal.coe_natCast]
  exact (EReal.div_le_div_right_of_nonneg (Nat.cast_nonneg' n)
    (hfe.integral_le_maxLogGrowth hf)).trans (maxLogGrowth_div_le_bipolarRate Q₁ S₁ hn)

/-- The bipolar rate is at most `c` if and only if `maxLogGrowth Q₁ S₁ n ≤ n * c` for every
`n ≠ 0`. -/
lemma bipolarRate_le_iff {c : EReal} :
    bipolarRate Q₁ S₁ ≤ c ↔ ∀ n ≠ 0, maxLogGrowth Q₁ S₁ n ≤ n * c := by
  have h (n : ℕ) (hn : n ≠ 0) : maxLogGrowth Q₁ S₁ n / n ≤ c ↔ maxLogGrowth Q₁ S₁ n ≤ n * c :=
    EReal.div_le_iff_le_mul (by exact_mod_cast Nat.pos_of_ne_zero hn) (EReal.natCast_ne_top _)
  refine ⟨fun hc n hn ↦ (h n hn).1 ((maxLogGrowth_div_le_bipolarRate Q₁ S₁ hn).trans hc),
    fun hc ↦ ?_⟩
  exact iSup_le fun n ↦ (h _ n.succ_ne_zero).2 (hc _ n.succ_ne_zero)

/-- A level `t` below the bipolar rate is beaten by an e-variable of some number `m + 1` of
observations: its expected logarithm under `Q₁ ^ (m + 1)` exceeds `t * (m + 1)`. -/
lemma exists_isEVar_lt_eintegral_of_lt_bipolarRate {t : EReal} (ht : t < bipolarRate Q₁ S₁) :
    ∃ (m : ℕ) (E : (Fin (m + 1) → 𝓧) → ℝ≥0∞), IsEVar E (sampleNull S₁ (m + 1)) ∧
      t * ((m + 1 : ℕ) : EReal) <
        ∫ᵉ x, ENNReal.log (E x) ∂Measure.pi (fun _ : Fin (m + 1) ↦ Q₁) := by
  rw [bipolarRate_def] at ht
  obtain ⟨m, hm⟩ := lt_iSup_iff.1 ht
  rw [EReal.lt_div_iff (by exact_mod_cast m.succ_pos) (EReal.natCast_ne_top _),
    maxLogGrowth_def] at hm
  obtain ⟨E, hE, hlt⟩ := lt_maxEPower_iff.1 hm
  exact ⟨m, E, hE, hlt⟩

/-- The maximal expected logarithm of an `n`-sample e-variable is antitone in the null. -/
@[gcongr]
lemma maxLogGrowth_anti (h : S₁ ⊆ T₁) : maxLogGrowth Q₁ T₁ n ≤ maxLogGrowth Q₁ S₁ n :=
  maxEPower_anti (sampleNull_mono h n)

/-- With one observation, `maxLogGrowth` is the largest e-power of the null. -/
@[simp]
lemma maxLogGrowth_one (Q₁ : Measure 𝓧) (S₁ : Set (Measure 𝓧)) :
    maxLogGrowth Q₁ S₁ 1 = maxEPower Q₁ S₁ := by
  rw [maxLogGrowth_def]
  set e := (MeasurableEquiv.funUnique (Fin 1) 𝓧).symm
  have h_map (P : Measure 𝓧) : P.map e = Measure.pi fun _ : Fin 1 ↦ P :=
    (measurePreserving_funUnique P (Fin 1)).symm.map_eq
  rw [← e.maxEPower_map_eq, h_map]
  congr 1
  ext μ
  simp only [mem_sampleNull, mem_mapNull, h_map]

/-- With no observation, `maxLogGrowth` vanishes for a nonempty null: every `0`-sample law is the
Dirac mass at the empty sample. -/
@[simp]
lemma maxLogGrowth_zero (Q₁ : Measure 𝓧) (hS₁ : S₁.Nonempty) : maxLogGrowth Q₁ S₁ 0 = 0 := by
  have h_pi (P : Measure 𝓧) : (Measure.pi fun _ : Fin 0 ↦ P) = Measure.dirac isEmptyElim :=
    Measure.pi_of_empty _
  have h_null : sampleNull S₁ 0 = {Measure.dirac isEmptyElim} := by
    ext P
    simp only [sampleNull_def, Set.mem_image, h_pi, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨_, hS₁.some_mem, h.symm⟩⟩
  rw [maxLogGrowth_def, h_pi, h_null, maxEPower_singleton_eq_klDiv, klDiv_self,
    EReal.coe_ennreal_zero]

/-- **Splitting the observations**: sending the first `m + n` observations to the pair of the
first `m` and the last `n` carries `Q₁ ^ (m + n)` to `Q₁ ^ m ⊗ Q₁ ^ n` and the `(m + n)`-sample
null to the null of the products `P ^ m ⊗ P ^ n`, `P ∈ S₁`, so that the growth of `m + n`
observations is the largest e-power of that null. -/
theorem maxLogGrowth_add_eq_maxEPower_prod (Q₁ : Measure 𝓧) [SigmaFinite Q₁]
    (hS₁ : ∀ P ∈ S₁, SigmaFinite P) (m n : ℕ) :
    maxLogGrowth Q₁ S₁ (m + n) =
      maxEPower ((Measure.pi fun _ : Fin m ↦ Q₁).prod (Measure.pi fun _ : Fin n ↦ Q₁))
        ((fun P ↦ (Measure.pi fun _ : Fin m ↦ P).prod (Measure.pi fun _ : Fin n ↦ P)) '' S₁) := by
  let e := (MeasurableEquiv.piFinAppend 𝓧 m n).symm
  have h_map (P : Measure 𝓧) [SigmaFinite P] :
      (Measure.pi fun _ : Fin (m + n) ↦ P).map e =
        (Measure.pi fun _ : Fin m ↦ P).prod (Measure.pi fun _ : Fin n ↦ P) :=
    ((measurePreserving_piFinAppend P m n).symm _).map_eq
  rw [maxLogGrowth_def, sampleNull_def, ← e.maxEPower_map_eq]
  rw [h_map, mapNull_image fun P hP ↦ have := hS₁ P hP; h_map P]

/-- **Superadditivity** of the maximal expected logarithm of e-variables for an i.i.d. null
[RR26, Lemma 3.2]: the product of an `m`-sample e-variable and an `n`-sample e-variable, on
disjoint blocks of observations, is an `m + n`-sample e-variable (Statlib's `IsEVar.prod`, through
`maxEPower_prod_eq_add`). -/
theorem maxLogGrowth_add_le (Q₁ : Measure 𝓧) [IsProbabilityMeasure Q₁]
    (hS₁ : ∀ P ∈ S₁, P Set.univ ≤ 1) (m n : ℕ) :
    maxLogGrowth Q₁ S₁ m + maxLogGrowth Q₁ S₁ n ≤ maxLogGrowth Q₁ S₁ (m + n) := by
  rw [maxLogGrowth_def, maxLogGrowth_def, ← maxEPower_prod_eq_add
    (measure_univ_le_one_of_mem_sampleNull hS₁ m) (measure_univ_le_one_of_mem_sampleNull hS₁ n),
    maxLogGrowth_add_eq_maxEPower_prod Q₁
      (fun P hP ↦ have : IsFiniteMeasure P := ⟨(hS₁ P hP).trans_lt ENNReal.one_lt_top⟩
        inferInstance) m n]
  exact maxEPower_anti (Set.image_subset_iff.2 fun P hP ↦
    Set.mem_image2_of_mem (pi_mem_sampleNull hP) (pi_mem_sampleNull hP))

/-- For a probability measure `Q₁` and a null of measures of mass at most `1`, the maximal expected
logarithm `maxLogGrowth Q₁ S₁ n` of an `n`-sample e-variable is monotone in `n`. -/
theorem monotone_maxLogGrowth (Q₁ : Measure 𝓧) [IsProbabilityMeasure Q₁]
    (hS₁ : ∀ P ∈ S₁, P Set.univ ≤ 1) : Monotone (maxLogGrowth Q₁ S₁) := fun m n hmn ↦ by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  exact (le_add_of_nonneg_right (maxLogGrowth_nonneg Q₁ hS₁ k)).trans
    (maxLogGrowth_add_le Q₁ hS₁ m k)

/-- The maximal expected logarithm of an `n`-sample e-variable is at most `n` times the bipolar
rate, for `n ≠ 0`. -/
lemma maxLogGrowth_le_mul_bipolarRate (Q₁ : Measure 𝓧) (S₁ : Set (Measure 𝓧)) (hn : n ≠ 0) :
    maxLogGrowth Q₁ S₁ n ≤ n * bipolarRate Q₁ S₁ :=
  bipolarRate_le_iff.1 le_rfl n hn

/-- The maximal expected logarithm of an `n`-sample e-variable is at least `n` times that of one
observation: superadditivity, iterated. -/
theorem mul_maxLogGrowth_one_le (Q₁ : Measure 𝓧) [IsProbabilityMeasure Q₁]
    (hS₁ : ∀ P ∈ S₁, P Set.univ ≤ 1) (n : ℕ) :
    n * maxLogGrowth Q₁ S₁ 1 ≤ maxLogGrowth Q₁ S₁ n := by
  cases n with
  | zero => simpa using maxLogGrowth_nonneg Q₁ hS₁ 0
  | succ q =>
    simpa [EReal.nsmul_eq_mul] using
      EReal.nsmul_le_of_superadditive (maxLogGrowth_add_le Q₁ hS₁) 1 q

/-- The maximal expected logarithm of a one-observation e-variable is at most the bipolar
rate. -/
theorem maxLogGrowth_one_le_bipolarRate (Q₁ : Measure 𝓧) (S₁ : Set (Measure 𝓧)) :
    maxLogGrowth Q₁ S₁ 1 ≤ bipolarRate Q₁ S₁ := by
  simpa using maxLogGrowth_div_le_bipolarRate Q₁ S₁ one_ne_zero

/-- The bipolar rate of a null of measures of mass at most `1` is nonnegative. -/
lemma bipolarRate_nonneg (Q₁ : Measure 𝓧) (hS₁ : ∀ P ∈ S₁, P Set.univ ≤ 1) :
    0 ≤ bipolarRate Q₁ S₁ :=
  (EReal.div_nonneg (maxLogGrowth_nonneg _ hS₁ _) (by positivity)).trans
    (maxLogGrowth_div_le_bipolarRate Q₁ S₁ one_ne_zero)

/-- A finite bipolar rate, of a null of measures of mass at most `1`, is the coercion of its real
value. -/
lemma coe_toReal_bipolarRate (hS₁ : ∀ P ∈ S₁, P Set.univ ≤ 1) (hd : bipolarRate Q₁ S₁ ≠ ⊤) :
    ((bipolarRate Q₁ S₁).toReal : EReal) = bipolarRate Q₁ S₁ :=
  EReal.coe_toReal hd (ne_bot_of_le_ne_bot EReal.zero_ne_bot (bipolarRate_nonneg Q₁ hS₁))

/-- **The rate of an event** [Ram26, (3.8)]. Let `A` be a measurable event of `m` observations
with probability at most `p` under the `m`-fold product of every member of a null `S₁` of measures
of mass at most one. Under every probability measure `Q`, the one-sided binary relative entropy
`klBer (max (Q ^ m (A)) p) p`, divided by `m`, is at most the bipolar rate. -/
theorem klBer_max_div_le_bipolarRate (hS₁ : ∀ P ∈ S₁, P Set.univ ≤ 1) {m : ℕ}
    {A : Set (Fin m → 𝓧)} (hA : MeasurableSet A) {p : ℝ}
    (hAp : ∀ P ∈ S₁, Measure.pi (fun _ : Fin m ↦ P) A ≤ ENNReal.ofReal p)
    (Q : Measure 𝓧) [IsProbabilityMeasure Q] :
    (klBer (max ((Measure.pi fun _ : Fin m ↦ Q).real A) p) p : EReal) / m ≤ bipolarRate Q S₁ := by
  rcases eq_or_ne m 0 with rfl | hm
  · -- with no observation, the quotient is `0`
    rw [Nat.cast_zero, EReal.div_zero]
    exact bipolarRate_nonneg Q hS₁
  refine (EReal.div_le_div_right_of_nonneg (Nat.cast_nonneg' m) ?_).trans
    (maxLogGrowth_div_le_bipolarRate Q S₁ hm)
  rw [maxLogGrowth_def]
  exact klBer_max_le_maxEPower (measure_univ_le_one_of_mem_sampleNull hS₁ m) hA
    (forall_mem_sampleNull.2 hAp) _

/-- The bipolar rate is antitone in the null. -/
@[gcongr]
lemma bipolarRate_anti (h : S₁ ⊆ T₁) : bipolarRate Q₁ T₁ ≤ bipolarRate Q₁ S₁ :=
  bipolarRate_le_iff.2 fun _ hn ↦ (maxLogGrowth_anti h).trans
    (maxLogGrowth_le_mul_bipolarRate Q₁ S₁ hn)

/-- The growth of `n` observations of the images by a measurable map `φ` is the largest e-power,
under the image of `Q₁ ^ n` by `φ` applied to each coordinate, of the images of the `n`-sample
laws of the null. -/
theorem maxLogGrowth_map_eq_maxEPower_map {𝓨 : Type*} {m𝓨 : MeasurableSpace 𝓨}
    (Q₁ : Measure 𝓧) [IsFiniteMeasure Q₁] (hS₁ : ∀ P ∈ S₁, IsFiniteMeasure P) {φ : 𝓧 → 𝓨}
    (hφ : Measurable φ) (n : ℕ) :
    maxLogGrowth (Q₁.map φ) (mapNull φ S₁) n =
      maxEPower ((Measure.pi fun _ : Fin n ↦ Q₁).map fun x i ↦ φ (x i))
        (mapNull (fun x i ↦ φ (x i)) (sampleNull S₁ n)) := by
  have h_map (P : Measure 𝓧) [IsFiniteMeasure P] :
      (Measure.pi fun _ : Fin n ↦ P).map (fun x i ↦ φ (x i)) =
        Measure.pi fun _ : Fin n ↦ P.map φ :=
    Measure.pi_map_pi fun _ ↦ hφ.aemeasurable
  rw [maxLogGrowth_def, h_map Q₁, sampleNull_mapNull fun P hP ↦ have := hS₁ P hP; h_map P]

/-- **Data processing** for the growth of `n` observations: pushing the alternative and the null
forward along a measurable map `φ` does not increase `maxLogGrowth`. An `n`-sample e-variable of
the images, composed with `φ` in each coordinate, is an `n`-sample e-variable with the same
expected logarithm. -/
theorem maxLogGrowth_map_le {𝓨 : Type*} {m𝓨 : MeasurableSpace 𝓨} (Q₁ : Measure 𝓧)
    [IsFiniteMeasure Q₁] (hS₁ : ∀ P ∈ S₁, IsFiniteMeasure P) {φ : 𝓧 → 𝓨} (hφ : Measurable φ)
    (n : ℕ) : maxLogGrowth (Q₁.map φ) (mapNull φ S₁) n ≤ maxLogGrowth Q₁ S₁ n :=
  (maxLogGrowth_map_eq_maxEPower_map Q₁ hS₁ hφ n).trans_le (maxEPower_map_le _ (by fun_prop))

/-- **An e-variable that reads images.** An `n`-sample e-variable that is a measurable function
`E` of the images `φ (x i)` of the observations by a measurable map `φ` is an `n`-sample
e-variable of the images: its expected logarithm under `Q₁ ^ n` is at most the growth
`maxLogGrowth (Q₁.map φ) (mapNull φ S₁) n` of the images. -/
theorem IsEVar.eintegral_log_le_maxLogGrowth_map {𝓨 : Type*} {m𝓨 : MeasurableSpace 𝓨}
    (Q₁ : Measure 𝓧) [IsFiniteMeasure Q₁] (hS₁ : ∀ P ∈ S₁, IsFiniteMeasure P) {φ : 𝓧 → 𝓨}
    (hφ : Measurable φ) {E : (Fin n → 𝓨) → ℝ≥0∞} (hEm : Measurable E)
    (hE : IsEVar (fun x ↦ E fun i ↦ φ (x i)) (sampleNull S₁ n)) :
    ∫ᵉ x, ENNReal.log (E fun i ↦ φ (x i)) ∂Measure.pi (fun _ : Fin n ↦ Q₁) ≤
      maxLogGrowth (Q₁.map φ) (mapNull φ S₁) n := by
  have hΦ : Measurable fun (x : Fin n → 𝓧) i ↦ φ (x i) := by fun_prop
  rw [maxLogGrowth_map_eq_maxEPower_map Q₁ hS₁ hφ n,
    ← eintegral_map (f := fun y ↦ ENNReal.log (E y)) (by fun_prop) hΦ]
  exact ((isEVar_mapNull_iff hΦ hEm).2 hE).eintegral_log_le_maxEPower _

/-- **Data processing** for the bipolar rate: pushing the alternative and the null forward along a
measurable map does not increase the bipolar rate. -/
theorem bipolarRate_map_le {𝓨 : Type*} {m𝓨 : MeasurableSpace 𝓨} (Q₁ : Measure 𝓧)
    [IsFiniteMeasure Q₁] (hS₁ : ∀ P ∈ S₁, IsFiniteMeasure P) {φ : 𝓧 → 𝓨}
    (hφ : Measurable φ) : bipolarRate (Q₁.map φ) (mapNull φ S₁) ≤ bipolarRate Q₁ S₁ :=
  iSup_mono fun _ ↦ EReal.div_le_div_right_of_nonneg (by positivity)
    (maxLogGrowth_map_le Q₁ hS₁ hφ _)

/-- For a measurable embedding `φ`, the maximal expected logarithm under the image `Q₁.map φ` of an
`n`-sample e-variable for a null `S` is that under `Q₁` of an `n`-sample e-variable for the
restrictions `P.comap φ` of the members `P` of `S`. -/
theorem _root_.MeasurableEmbedding.maxLogGrowth_map_left {𝓨 : Type*} {m𝓨 : MeasurableSpace 𝓨}
    {φ : 𝓧 → 𝓨} (hφ : MeasurableEmbedding φ) (Q₁ : Measure 𝓧) (S : Set (Measure 𝓨)) (n : ℕ) :
    maxLogGrowth (Q₁.map φ) S n = maxLogGrowth Q₁ (Measure.comap φ '' S) n := by
  rw [maxLogGrowth_def, maxLogGrowth_def, ← Measure.pi_map_piMap _ fun _ ↦ hφ,
    hφ.sampleNull_image_comap,
    (MeasurableEmbedding.piMap (fun _ ↦ hφ) (Set.to_countable _)).maxEPower_map_left]

/-- **The bipolar rate of a measure carried by the range of a measurable embedding** `φ` against a
null `S` is the rate against the restrictions `P.comap φ` of the members `P` of `S` to this
range. -/
theorem _root_.MeasurableEmbedding.bipolarRate_map_left {𝓨 : Type*} {m𝓨 : MeasurableSpace 𝓨}
    {φ : 𝓧 → 𝓨} (hφ : MeasurableEmbedding φ) (Q₁ : Measure 𝓧) (S : Set (Measure 𝓨)) :
    bipolarRate (Q₁.map φ) S = bipolarRate Q₁ (Measure.comap φ '' S) := by
  simp_rw [bipolarRate_def, hφ.maxLogGrowth_map_left]

/-- **The bipolar rate does not change along a measurable embedding** of the observations. -/
theorem _root_.MeasurableEmbedding.bipolarRate_map_eq {𝓨 : Type*} {m𝓨 : MeasurableSpace 𝓨}
    {φ : 𝓧 → 𝓨} (hφ : MeasurableEmbedding φ) (Q₁ : Measure 𝓧) (S₁ : Set (Measure 𝓧)) :
    bipolarRate (Q₁.map φ) (mapNull φ S₁) = bipolarRate Q₁ S₁ := by
  rw [hφ.bipolarRate_map_left, hφ.image_comap_mapNull]

/-- The maximal expected logarithm of an `n`-sample e-variable does not change along a measurable
equivalence. -/
theorem _root_.MeasurableEquiv.maxLogGrowth_map_eq {𝓨 : Type*} {m𝓨 : MeasurableSpace 𝓨}
    (e : 𝓧 ≃ᵐ 𝓨) (Q₁ : Measure 𝓧) (S₁ : Set (Measure 𝓧)) (n : ℕ) :
    maxLogGrowth (Q₁.map e) (mapNull e S₁) n = maxLogGrowth Q₁ S₁ n := by
  rw [e.measurableEmbedding.maxLogGrowth_map_left, e.measurableEmbedding.image_comap_mapNull]

/-- **The bipolar rate does not change along a measurable equivalence.** -/
theorem _root_.MeasurableEquiv.bipolarRate_map_eq {𝓨 : Type*} {m𝓨 : MeasurableSpace 𝓨}
    (e : 𝓧 ≃ᵐ 𝓨) (Q₁ : Measure 𝓧) (S₁ : Set (Measure 𝓧)) :
    bipolarRate (Q₁.map e) (mapNull e S₁) = bipolarRate Q₁ S₁ :=
  e.measurableEmbedding.bipolarRate_map_eq Q₁ S₁

/-- **Additivity on independent pairs** of the growth of `n` observations: for probability measures
`Q₁` and `Q₂` and two nulls of measures of mass at most `1`, the maximal expected logarithm, under
the `n`-fold product of `Q₁.prod Q₂`, of the `n`-sample e-variables for the products `P.prod R`,
`P ∈ S₁` and `R ∈ S₂`, is the sum of those for `Q₁` and `S₁` and for `Q₂` and `S₂`. -/
theorem maxLogGrowth_prod_eq_add {𝓨 : Type*} {m𝓨 : MeasurableSpace 𝓨} (Q₁ : Measure 𝓧)
    [IsProbabilityMeasure Q₁] (Q₂ : Measure 𝓨) [IsProbabilityMeasure Q₂] {S₂ : Set (Measure 𝓨)}
    (hS₁ : ∀ P ∈ S₁, P Set.univ ≤ 1) (hS₂ : ∀ R ∈ S₂, R Set.univ ≤ 1) (n : ℕ) :
    maxLogGrowth (Q₁.prod Q₂) (Set.image2 Measure.prod S₁ S₂) n =
      maxLogGrowth Q₁ S₁ n + maxLogGrowth Q₂ S₂ n := by
  have hσ₁ (P : Measure 𝓧) (hP : P ∈ S₁) : SigmaFinite P :=
    have : IsFiniteMeasure P := ⟨(hS₁ P hP).trans_lt ENNReal.one_lt_top⟩
    inferInstance
  have hσ₂ (R : Measure 𝓨) (hR : R ∈ S₂) : SigmaFinite R :=
    have : IsFiniteMeasure R := ⟨(hS₂ R hR).trans_lt ENNReal.one_lt_top⟩
    inferInstance
  simp only [maxLogGrowth_def]
  rw [← (MeasurableEquiv.arrowProdEquivProdArrow 𝓧 𝓨 (Fin n)).maxEPower_map_eq,
    mapNull_arrowProdEquivProdArrow_sampleNull hσ₁ hσ₂,
    (measurePreserving_arrowProdEquivProdArrow 𝓧 𝓨 (Fin n) (fun _ ↦ Q₁) fun _ ↦ Q₂).map_eq,
    maxEPower_prod_eq_add (measure_univ_le_one_of_mem_sampleNull hS₁ n)
      (measure_univ_le_one_of_mem_sampleNull hS₂ n)]

/-- **Data processing** for the bipolar rate along a sub-σ-algebra: restricting the alternative and
the null to a sub-σ-algebra `m` does not increase the bipolar rate. -/
theorem bipolarRate_trim_le (Q₁ : Measure 𝓧) [IsFiniteMeasure Q₁]
    (hS₁ : ∀ P ∈ S₁, IsFiniteMeasure P) {m : MeasurableSpace 𝓧} (hm : m ≤ m𝓧) :
    bipolarRate (Q₁.trim hm) ((fun P ↦ P.trim hm) '' S₁) ≤ bipolarRate Q₁ S₁ := by
  have h := bipolarRate_map_le (m𝓨 := m) Q₁ hS₁ (measurable_id'' hm)
  rw [mapNull_def] at h
  simp_rw [trim_eq_map hm]
  exact h

/-- The bipolar rate against the empty null is `⊤`: every measurable function, `∞` included, is
an e-variable for it. -/
@[simp]
lemma bipolarRate_empty (Q₁ : Measure 𝓧) [IsProbabilityMeasure Q₁] : bipolarRate Q₁ ∅ = ⊤ :=
  eq_top_iff.2 (le_of_eq_of_le (by simp [maxLogGrowth_def, sampleNull_empty])
    (maxLogGrowth_one_le_bipolarRate Q₁ ∅))

/-- A null against which the bipolar rate of a probability measure is finite is nonempty. -/
lemma nonempty_of_bipolarRate_ne_top [IsProbabilityMeasure Q₁] (hd : bipolarRate Q₁ S₁ ≠ ⊤) :
    S₁.Nonempty :=
  Set.ne_empty_iff_nonempty.1 <| by
    rintro rfl
    exact hd (bipolarRate_empty Q₁)

/-- If the bipolar rate of `Q₁` against a null of measures of mass at most `1` is finite, then `Q₁`
is absolutely continuous with respect to the null: every measurable set of mass `0` under all the
members of the null has mass `0` under `Q₁`. -/
theorem absolutelyContinuousSet_of_bipolarRate_ne_top (hS₁ : ∀ P ∈ S₁, P Set.univ ≤ 1)
    (hd : bipolarRate Q₁ S₁ ≠ ⊤) : Q₁.AbsolutelyContinuousSet S₁ :=
  absolutelyContinuousSet_of_maxEPower_ne_top hS₁ <| ne_top_of_le_ne_top hd <| by
    simpa using maxLogGrowth_one_le_bipolarRate Q₁ S₁

/-- The maximal expected logarithm of `n`-sample e-variables, against a null of measures of mass at
most `1`, is finite when the bipolar rate is. -/
lemma maxLogGrowth_ne_top_of_bipolarRate_ne_top [IsProbabilityMeasure Q₁]
    (hS₁ : ∀ P ∈ S₁, P Set.univ ≤ 1) (hd : bipolarRate Q₁ S₁ ≠ ⊤) (n : ℕ) :
    maxLogGrowth Q₁ S₁ n ≠ ⊤ := by
  obtain rfl | hn := eq_or_ne n 0
  · simp [maxLogGrowth_zero Q₁ (nonempty_of_bipolarRate_ne_top hd)]
  refine ne_top_of_le_ne_top ?_ (maxLogGrowth_le_mul_bipolarRate Q₁ S₁ hn)
  rw [← coe_toReal_bipolarRate hS₁ hd]
  exact_mod_cast EReal.coe_ne_top (n * (bipolarRate Q₁ S₁).toReal)

/-- **Fekete's lemma** for the maximal expected logarithm of e-variables for an i.i.d. null:
`maxLogGrowth Q₁ S₁ n / n` tends to its supremum, the bipolar rate [RR26, Lemma 3.2]. The limit
may be `⊤`. -/
theorem tendsto_maxLogGrowth_div_bipolarRate (Q₁ : Measure 𝓧) [IsProbabilityMeasure Q₁]
    (hS₁ : ∀ P ∈ S₁, P Set.univ ≤ 1) :
    Tendsto (fun n : ℕ ↦ maxLogGrowth Q₁ S₁ n / n) atTop (𝓝 (bipolarRate Q₁ S₁)) :=
  bipolarRate_def Q₁ S₁ ▸ EReal.tendsto_div_iSup_of_superadditive
    (fun _ _ ↦ ne_bot_of_le_ne_bot EReal.zero_ne_bot (maxLogGrowth_nonneg _ hS₁ _))
    (maxLogGrowth_add_le Q₁ hS₁)

/-- **Additivity on independent pairs** of the bipolar rate: for probability measures `Q₁` and `Q₂`
and two nulls of measures of mass at most `1`, the bipolar rate of `Q₁.prod Q₂` against the products
`P.prod R`, `P ∈ S₁` and `R ∈ S₂`, is the sum of the bipolar rate of `Q₁` against `S₁` and of that
of `Q₂` against `S₂`. The sum may be `⊤`. -/
theorem bipolarRate_prod_eq_add {𝓨 : Type*} {m𝓨 : MeasurableSpace 𝓨} (Q₁ : Measure 𝓧)
    [IsProbabilityMeasure Q₁] (Q₂ : Measure 𝓨) [IsProbabilityMeasure Q₂] {S₂ : Set (Measure 𝓨)}
    (hS₁ : ∀ P ∈ S₁, P Set.univ ≤ 1) (hS₂ : ∀ R ∈ S₂, R Set.univ ≤ 1) :
    bipolarRate (Q₁.prod Q₂) (Set.image2 Measure.prod S₁ S₂) =
      bipolarRate Q₁ S₁ + bipolarRate Q₂ S₂ := by
  -- both sides are the limit of the growth of `n` observations divided by `n`
  refine tendsto_nhds_unique (tendsto_maxLogGrowth_div_bipolarRate _
    (measure_univ_le_one_of_mem_image2_prod hS₁ hS₂)) ?_
  -- the addition of `EReal` is continuous at two values different from `⊥`
  have h := (EReal.continuousAt_add (p := (bipolarRate Q₁ S₁, bipolarRate Q₂ S₂))
    (.inr (EReal.ne_bot_of_nonneg (bipolarRate_nonneg Q₂ hS₂)))
    (.inl (EReal.ne_bot_of_nonneg (bipolarRate_nonneg Q₁ hS₁)))).tendsto.comp
    ((tendsto_maxLogGrowth_div_bipolarRate Q₁ hS₁).prodMk_nhds
      (tendsto_maxLogGrowth_div_bipolarRate Q₂ hS₂))
  refine h.congr fun n ↦ ?_
  simp only [Function.comp_apply, maxLogGrowth_prod_eq_add Q₁ Q₂ hS₁ hS₂]
  exact (EReal.right_distrib_of_nonneg (maxLogGrowth_nonneg _ hS₁ n)
    (maxLogGrowth_nonneg _ hS₂ n)).symm

/-- **Blocks.** For σ-finite measures, `n` observations of blocks of `k` observations are `n * k`
observations: the largest expected logarithm of an `n`-sample e-variable for the `k`-fold
products of the alternative and of the members of the null is `maxLogGrowth Q₁ S₁ (n * k)`. -/
theorem maxLogGrowth_pi_sampleNull (Q₁ : Measure 𝓧) [SigmaFinite Q₁]
    (hS₁ : ∀ P ∈ S₁, SigmaFinite P) (n k : ℕ) :
    maxLogGrowth (Measure.pi fun _ : Fin k ↦ Q₁) (sampleNull S₁ k) n =
      maxLogGrowth Q₁ S₁ (n * k) := by
  rw [maxLogGrowth_def, maxLogGrowth_def, ← (MeasurableEquiv.piFinProdFin 𝓧 n k).maxEPower_map_eq,
    (measurePreserving_piFinProdFin Q₁ n k).map_eq, sampleNull_def S₁ k,
    sampleNull_def S₁ (n * k)]
  congr 1
  exact mapNull_sampleNull_image fun P hP ↦
    have := hS₁ P hP
    (measurePreserving_piFinProdFin P n k).map_eq

/-- **The bipolar rate of blocks.** For a null of measures of mass at most one and `k ≠ 0`, the
bipolar rate of the `k`-fold product of the alternative against the i.i.d. null of the `k`-fold
products of the members of the null is `k` times the bipolar rate: the evidence of blocks of `k`
observations grows `k` times faster per block. -/
theorem bipolarRate_pi_sampleNull (Q₁ : Measure 𝓧) [IsProbabilityMeasure Q₁]
    (hS₁ : ∀ P ∈ S₁, P Set.univ ≤ 1) {k : ℕ} (hk : k ≠ 0) :
    bipolarRate (Measure.pi fun _ : Fin k ↦ Q₁) (sampleNull S₁ k) = k * bipolarRate Q₁ S₁ := by
  -- the rate of the blocks is the limit of `maxLogGrowth Q₁ S₁ (n * k) / n`
  have h1 := tendsto_maxLogGrowth_div_bipolarRate (Measure.pi fun _ : Fin k ↦ Q₁)
    (measure_univ_le_one_of_mem_sampleNull hS₁ k)
  simp_rw [maxLogGrowth_pi_sampleNull Q₁ (fun P hP ↦
    have : IsFiniteMeasure P := ⟨(hS₁ P hP).trans_lt ENNReal.one_lt_top⟩
    inferInstance)] at h1
  -- and `maxLogGrowth Q₁ S₁ (n * k) / (n * k)` tends to the bipolar rate
  have hk' : Tendsto (fun n : ℕ ↦ n * k) atTop atTop :=
    tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun n hn ↦ hn.trans (Nat.le_mul_of_pos_right n
      (Nat.pos_of_ne_zero hk))⟩
  have h2 := EReal.Tendsto.const_mul (a := (k : EReal))
    ((tendsto_maxLogGrowth_div_bipolarRate Q₁ hS₁).comp hk') (.inl (EReal.natCast_ne_bot k))
    (.inl (EReal.natCast_ne_top k))
  refine tendsto_nhds_unique h1 (h2.congr fun n ↦ ?_)
  simp only [Function.comp_apply]
  rw [mul_comm, EReal.mul_div_right, EReal.natCast_mul, EReal.mul_div_mul_cancel
    (EReal.natCast_ne_bot k) (EReal.natCast_ne_top k) (by exact_mod_cast hk)]

/-- The maximal expected logarithm of an `n`-sample e-variable is at most `n` times the relative
entropy `klIntegral Q₁ P` from `Q₁` to any finite measure `P` of the null
[RR26, proof of Theorem 4.1]. -/
lemma maxLogGrowth_le_mul_klIntegral (Q₁ : Measure 𝓧) [IsProbabilityMeasure Q₁] (hP : P ∈ S₁)
    [IsFiniteMeasure P] (n : ℕ) :
    maxLogGrowth Q₁ S₁ n ≤ n * klIntegral Q₁ P := by
  calc maxLogGrowth Q₁ S₁ n
  _ ≤ maxEPower (Measure.pi fun _ : Fin n ↦ Q₁) {Measure.pi fun _ : Fin n ↦ P} :=
    maxEPower_anti (Set.singleton_subset_iff.2 (pi_mem_sampleNull hP))
  _ ≤ klIntegral (Measure.pi fun _ : Fin n ↦ Q₁) (Measure.pi fun _ : Fin n ↦ P) :=
    (maxEPower_le_klInf (by rintro _ rfl; infer_instance)).trans_eq klInf_singleton
  _ = n * klIntegral Q₁ P := by rw [klIntegral_pi_const, Fintype.card_fin]

/-- For a probability measure `Q₁` and a measure `P` of mass at most one, the largest expected
logarithm of an `n`-sample e-variable for the simple null `{P}` is `n * klIntegral Q₁ P`. -/
theorem maxLogGrowth_singleton (Q₁ : Measure 𝓧) [IsProbabilityMeasure Q₁] (hP : P Set.univ ≤ 1)
    (n : ℕ) : maxLogGrowth Q₁ {P} n = n * klIntegral Q₁ P := by
  have : IsFiniteMeasure P := ⟨hP.trans_lt ENNReal.one_lt_top⟩
  have hPn : (Measure.pi fun _ : Fin n ↦ P) Set.univ ≤ 1 :=
    measure_univ_le_one_of_mem_sampleNull (S₁ := {P}) (by simpa using hP) n _
      (pi_mem_sampleNull (Set.mem_singleton P))
  rw [maxLogGrowth_def, sampleNull_singleton, maxEPower_singleton hPn, klIntegral_pi_const,
    Fintype.card_fin]

/-- The bipolar rate is at most the relative entropy `klIntegral Q₁ P` from `Q₁` to any finite
measure `P` of the null. -/
lemma bipolarRate_le_klIntegral (Q₁ : Measure 𝓧) [IsProbabilityMeasure Q₁] (hP : P ∈ S₁)
    [IsFiniteMeasure P] :
    bipolarRate Q₁ S₁ ≤ klIntegral Q₁ P :=
  bipolarRate_le_iff.2 fun n _ ↦ maxLogGrowth_le_mul_klIntegral Q₁ hP n

/-- For a null of finite measures, the bipolar rate is at most the smallest relative entropy from
`Q₁` to the null, $\mathrm{KL}_{\inf}(Q_1,\mathcal P_1)$ [RR26, proof of Theorem 4.1]. The
inequality can be strict. -/
theorem bipolarRate_le_klInf (Q₁ : Measure 𝓧) [IsProbabilityMeasure Q₁]
    (hS₁ : ∀ P ∈ S₁, IsFiniteMeasure P) :
    bipolarRate Q₁ S₁ ≤ klInf Q₁ S₁ :=
  le_klInf_iff.2 fun P hP ↦
    have := hS₁ P hP
    bipolarRate_le_klIntegral Q₁ hP

/-- The bipolar rate against a simple null `{P}`, for a measure `P` of mass at most one, is the
relative entropy `klIntegral Q₁ P`. -/
theorem bipolarRate_singleton (Q₁ : Measure 𝓧) [IsProbabilityMeasure Q₁] (hP : P Set.univ ≤ 1) :
    bipolarRate Q₁ {P} = klIntegral Q₁ P := by
  have : IsFiniteMeasure P := ⟨hP.trans_lt ENNReal.one_lt_top⟩
  refine le_antisymm (bipolarRate_le_klIntegral Q₁ (Set.mem_singleton P)) ?_
  rw [← maxEPower_singleton hP, ← maxLogGrowth_one]
  exact maxLogGrowth_one_le_bipolarRate Q₁ {P}

/-- The bipolar rate against a simple null `{P}`, for a probability measure `P`, is the relative
entropy `klDiv Q₁ P`. -/
@[simp]
theorem bipolarRate_singleton_eq_klDiv (Q₁ P : Measure 𝓧) [IsProbabilityMeasure Q₁]
    [IsProbabilityMeasure P] :
    bipolarRate Q₁ {P} = klDiv Q₁ P := by
  rw [bipolarRate_singleton Q₁ prob_le_one, klIntegral_eq_klDiv (by simp)]

/-- **The bipolar rate does not change when an independent variable of a known law `π` is added to
each observation** [EVR26, Notes 60, 61 and 71]: for probability measures `π` and `Q₁` and a null
`S₁` of measures of mass at most `1`, the bipolar rate of `π.prod Q₁` against the products
`π.prod P`, `P ∈ S₁`, is that of `Q₁` against `S₁`. -/
theorem bipolarRate_prod_left {𝓢 : Type*} {m𝓢 : MeasurableSpace 𝓢} (π : Measure 𝓢)
    [IsProbabilityMeasure π] (Q₁ : Measure 𝓧) [IsProbabilityMeasure Q₁]
    (hS₁ : ∀ P ∈ S₁, P Set.univ ≤ 1) :
    bipolarRate (π.prod Q₁) (Set.image2 Measure.prod {π} S₁) = bipolarRate Q₁ S₁ := by
  rw [bipolarRate_prod_eq_add π Q₁ (by simp) hS₁, bipolarRate_singleton_eq_klDiv, klDiv_self,
    EReal.coe_ennreal_zero, zero_add]

/-- **The bipolar rate at a point mass** at `x`, on a space with measurable singletons and against a
null of σ-finite measures, is `log (1 / c)`, where `c` is the supremum of the masses that the
members of the null give to `x`. -/
theorem bipolarRate_dirac [MeasurableSingletonClass 𝓧] (x : 𝓧) (hS₁ : ∀ P ∈ S₁, SigmaFinite P) :
    bipolarRate (Measure.dirac x) S₁ = ENNReal.log (⨆ P ∈ S₁, P {x})⁻¹ := by
  refine le_antisymm ?_ ?_
  · simp_rw [ENNReal.inv_iSup, ← ENNReal.logOrderIso_apply, OrderIso.map_iInf]
    refine le_iInf₂ fun P hP ↦ ?_
    have := hS₁ P hP
    -- against the simple null `{P}`, the growth of `n` observations is `n * log (P {x})⁻¹`
    refine (bipolarRate_anti (Set.singleton_subset_iff.2 hP)).trans
      (bipolarRate_le_iff.2 fun n _ ↦ ?_)
    rw [maxLogGrowth_def, sampleNull_singleton, ← Measure.infinitePi_eq_pi,
      Measure.infinitePi_dirac, maxEPower_dirac]
    simp [ENNReal.logOrderIso_apply, ENNReal.log_inv, ENNReal.log_pow]
  · rw [← maxEPower_dirac, ← maxLogGrowth_one]
    exact maxLogGrowth_one_le_bipolarRate _ S₁

/-- A real lower bound on the growth of `n + 1` observations, divided by `n + 1`, that converges
to `L` gives the lower bound `L` on the bipolar rate. -/
lemma le_bipolarRate_of_tendsto {r : ℕ → ℝ} {L : ℝ}
    (hr : ∀ n, (r n : EReal) ≤ maxLogGrowth Q₁ S₁ (n + 1))
    (hlim : Tendsto (fun n : ℕ ↦ r n / (n + 1)) atTop (𝓝 L)) :
    (L : EReal) ≤ bipolarRate Q₁ S₁ := by
  refine le_of_tendsto' (EReal.tendsto_coe.2 hlim) fun n ↦ ?_
  have h : ((r n / (n + 1) : ℝ) : EReal) = (r n : EReal) / ((n + 1 : ℕ) : EReal) := by
    rw [EReal.coe_div]
    norm_cast
  rw [h]
  exact (EReal.div_le_div_right_of_nonneg (by positivity) (hr n)).trans
    (maxLogGrowth_div_le_bipolarRate Q₁ S₁ n.succ_ne_zero)

/-- If the growth of `n` observations is at least `log (1 / (n ε ^ (n - 1)))` for every `n ≠ 0`,
the bipolar rate is at least `log (1 / ε)`: the term `log n` is negligible against `n`. For
`ε = 0`, two observations already give infinite growth. -/
lemma log_inv_le_bipolarRate_of_forall_le_maxLogGrowth {ε : ℝ≥0∞} (hε : ε ≤ 1)
    (h : ∀ n : ℕ, n ≠ 0 → ENNReal.log (((n : ℝ≥0∞) * ε ^ (n - 1))⁻¹) ≤ maxLogGrowth Q₁ S₁ n) :
    ENNReal.log ε⁻¹ ≤ bipolarRate Q₁ S₁ := by
  rcases eq_or_ne ε 0 with rfl | hε0
  · have h2 := h 2 two_ne_zero
    simp only [Nat.add_one_sub_one, pow_one, mul_zero, ENNReal.inv_zero, ENNReal.log_top,
      top_le_iff] at h2
    refine le_trans ?_ (maxLogGrowth_div_le_bipolarRate _ _ two_ne_zero)
    rw [h2, ENNReal.inv_zero, ENNReal.log_top,
      EReal.top_div_of_pos_ne_top (by norm_num) (EReal.natCast_ne_top 2)]
  -- for `ε > 0`, the growth of `n + 1` observations is at least `n log (1 / ε) - log (n + 1)`
  set e := ε.toReal
  have hε_top : ε ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hε
  have he0 : 0 < e := ENNReal.toReal_pos hε0 hε_top
  have hεe : ε = ENNReal.ofReal e := (ENNReal.ofReal_toReal hε_top).symm
  have hlog : ENNReal.log ε⁻¹ = (Real.log e⁻¹ : EReal) := by
    rw [hεe, ← ENNReal.ofReal_inv_of_pos he0, ENNReal.log_ofReal_of_pos (inv_pos.2 he0)]
  rw [hlog]
  refine le_bipolarRate_of_tendsto (r := fun n ↦ n * Real.log e⁻¹ - Real.log (n + 1))
    (fun n ↦ le_trans (le_of_eq ?_) (h (n + 1) n.succ_ne_zero)) ?_
  · -- move to `ℝ`, where the identity is `Real.log` of a product
    have hpos : 0 < ((n : ℝ) + 1) * e ^ n := by positivity
    have hcast : ((n + 1 : ℕ) : ℝ≥0∞) * ε ^ (n + 1 - 1) =
        ENNReal.ofReal (((n : ℝ) + 1) * e ^ n) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow he0.le, ← hεe]
      norm_cast
    rw [hcast, ← ENNReal.ofReal_inv_of_pos hpos, ENNReal.log_ofReal_of_pos (inv_pos.2 hpos),
      EReal.coe_eq_coe_iff]
    simp only [Real.log_inv]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    ring
  · have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) / (n + 1)) atTop (𝓝 1) :=
      tendsto_natCast_div_add_atTop 1
    have h2 : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      have := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
      simpa [Function.comp_def] using this
    convert (h1.const_mul (Real.log e⁻¹)).sub h2 using 2 with n
    · field_simp
    · simp

section EVariable

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **The e-variable of an event.** If `e^t P(A) ≤ 1` for every member `P` of a set `S` of
measures of mass at most `1`, then `1/2 + (1/2) e^t 𝟙_A` is an e-variable for `S`. -/
lemma isEVar_inv_two_add_inv_two_mul_indicator {S : Set (Measure Ω)}
    (hS : ∀ P ∈ S, P Set.univ ≤ 1) {A : Set Ω} (hA : MeasurableSet A) {t : ℝ}
    (hP : ∀ P ∈ S, ENNReal.ofReal (Real.exp t) * P A ≤ 1) :
    IsEVar (fun ω ↦ 2⁻¹ + 2⁻¹ * A.indicator (fun _ ↦ ENNReal.ofReal (Real.exp t)) ω) S := by
  refine ⟨measurable_const.add (measurable_const.mul (measurable_const.indicator hA)),
    fun P hPS ↦ ?_⟩
  calc ∫⁻ ω, 2⁻¹ + 2⁻¹ * A.indicator (fun _ ↦ ENNReal.ofReal (Real.exp t)) ω ∂P
  _ = 2⁻¹ * P Set.univ + 2⁻¹ * (ENNReal.ofReal (Real.exp t) * P A) := by
    simp [lintegral_add_right _ ((measurable_const.indicator hA).const_mul _),
      lintegral_const_mul _ (measurable_const.indicator hA), lintegral_indicator_const hA]
  _ ≤ 2⁻¹ * 1 + 2⁻¹ * 1 := by gcongr; exacts [hS P hPS, hP P hPS]
  _ = 1 := by rw [mul_one, ENNReal.inv_two_add_inv_two]

/-- The expected logarithm of `1/2 + (1/2) e^t 𝟙_A` under a probability measure `Q` is at least
`t Q(A) - log 2`. -/
lemma sub_log_two_le_eintegral_log_inv_two_add_inv_two_mul_indicator (Q : Measure Ω)
    [IsProbabilityMeasure Q] {A : Set Ω} (hA : MeasurableSet A) (t : ℝ) :
    ((t * Q.real A - Real.log 2 : ℝ) : EReal) ≤
      ∫ᵉ ω, ENNReal.log (2⁻¹ + 2⁻¹ * A.indicator (fun _ ↦ ENNReal.ofReal (Real.exp t)) ω) ∂Q := by
  set g : Ω → ℝ := fun ω ↦ A.indicator (fun _ ↦ t) ω - Real.log 2
  have hg (ω : Ω) : ENNReal.ofReal (Real.exp (g ω)) ≤
      2⁻¹ + 2⁻¹ * A.indicator (fun _ ↦ ENNReal.ofReal (Real.exp t)) ω := by
    by_cases hω : ω ∈ A
    · simp only [g, Set.indicator_of_mem hω]
      rw [Real.exp_sub, Real.exp_log two_pos, ENNReal.ofReal_div_of_pos two_pos,
        ENNReal.ofReal_ofNat, div_eq_mul_inv, mul_comm]
      exact le_add_self
    · simp only [g, Set.indicator_of_notMem hω, zero_sub, Real.exp_neg, Real.exp_log two_pos,
        mul_zero, add_zero]
      rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  have hgi : Integrable g Q := ((integrable_const t).indicator hA).sub (integrable_const _)
  calc ((t * Q.real A - Real.log 2 : ℝ) : EReal)
  _ = ∫ᵉ ω, (g ω : EReal) ∂Q := by
    rw [eintegral_eq_integral hgi]
    simp [g, integral_sub ((integrable_const t).indicator hA) (integrable_const _),
      integral_indicator_const _ hA, mul_comm]
  _ ≤ _ := eintegral_mono fun ω ↦ by
    calc (g ω : EReal)
    _ = ENNReal.log (ENNReal.ofReal (Real.exp (g ω))) := by rw [ENNReal.log_ofReal_exp]
    _ ≤ _ := ENNReal.log_monotone (hg ω)

/-- **The bounded bet of an event.** If `e^t P(A) ≤ 1` for every member `P` of a set `S` of
measures of mass at most `1`, there is a bounded measurable function `g`, the logarithm of
`1/2 + (1/2) e^t 𝟙_A`, such that `exp g` is an e-variable for `S` and the mean of `g` under every
probability measure `Q` is at least `t Q(A) - log 2`. -/
lemma exists_isEVar_exp_and_sub_log_two_le_integral {S : Set (Measure Ω)}
    (hS : ∀ P ∈ S, P Set.univ ≤ 1) {A : Set Ω} (hA : MeasurableSet A) {t : ℝ}
    (hP : ∀ P ∈ S, ENNReal.ofReal (Real.exp t) * P A ≤ 1) :
    ∃ g : Ω → ℝ, Measurable g ∧ (∃ C, ∀ ω, |g ω| ≤ C) ∧
      IsEVar (fun ω ↦ ENNReal.ofReal (Real.exp (g ω))) S ∧
      ∀ (Q : Measure Ω) [IsProbabilityMeasure Q], t * Q.real A - Real.log 2 ≤ ∫ ω, g ω ∂Q := by
  set g : Ω → ℝ := fun ω ↦ Real.log (2⁻¹ + 2⁻¹ * A.indicator (fun _ ↦ Real.exp t) ω)
  -- `exp g` is the bet `1/2 + (1/2) e^t 𝟙_A`, and `g` takes two values
  have hexp (ω : Ω) : ENNReal.ofReal (Real.exp (g ω)) =
      2⁻¹ + 2⁻¹ * A.indicator (fun _ ↦ ENNReal.ofReal (Real.exp t)) ω := by
    by_cases hω : ω ∈ A
    · simp only [g, Set.indicator_of_mem hω]
      rw [Real.exp_log (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos two_pos,
        ENNReal.ofReal_ofNat]
    · simp [g, hω, Real.exp_neg, Real.exp_log two_pos, ENNReal.ofReal_inv_of_pos two_pos]
  have hgm : Measurable g := by fun_prop (disch := exact hA)
  have hgC (ω : Ω) : |g ω| ≤ |Real.log 2⁻¹| + |Real.log (2⁻¹ + 2⁻¹ * Real.exp t)| := by
    by_cases hω : ω ∈ A <;> simp [g, hω]
  refine ⟨g, hgm, ⟨_, hgC⟩, ?_, fun Q _ ↦ ?_⟩
  · simpa only [hexp] using isEVar_inv_two_add_inv_two_mul_indicator hS hA hP
  have h := sub_log_two_le_eintegral_log_inv_two_add_inv_two_mul_indicator Q hA t
  simp only [← hexp, ENNReal.log_ofReal_exp] at h
  exact EReal.coe_le_coe_iff.1
    (h.trans_eq (eintegral_eq_integral (LMLExplore.integrable_of_abs_le hgm hgC Q)))

/-- **An event of `n` observations and of an auxiliary variable** [EVR26, Notes 60, 61 and 71]. Let
`A` be a measurable set of pairs of an auxiliary variable, of law `π`, and of `n ≠ 0` independent
observations. If its probability is at most `exp (-s)` when the law of the observations is any
member of a null `S₁` of measures of mass at most `1`, then its probability `p` when this law is a
probability measure `Q₁` has `s p - log 2 ≤ n * bipolarRate Q₁ S₁`. -/
theorem mul_measureReal_sub_log_two_le_mul_bipolarRate (π : Measure Ω) [IsProbabilityMeasure π]
    (Q₁ : Measure 𝓧) [IsProbabilityMeasure Q₁] (hS₁ : ∀ P ∈ S₁, P Set.univ ≤ 1) (hn : n ≠ 0)
    {A : Set (Ω × (Fin n → 𝓧))} (hA : MeasurableSet A) {s : ℝ}
    (hP : ∀ P ∈ S₁, ENNReal.ofReal (Real.exp s) * π.prod (Measure.pi fun _ ↦ P) A ≤ 1) :
    ((s * (π.prod (Measure.pi fun _ ↦ Q₁)).real A - Real.log 2 : ℝ) : EReal) ≤
      n * bipolarRate Q₁ S₁ := by
  have hS := measure_univ_le_one_of_mem_sampleNull hS₁ n
  -- the bet on `A` is an e-variable for the null of the pairs
  have hE := isEVar_inv_two_add_inv_two_mul_indicator (t := s)
    (measure_univ_le_one_of_mem_image2_prod (S := {π}) (by simp) hS) hA <| by
      rwa [Set.image2_singleton_left, Set.forall_mem_image, forall_mem_sampleNull]
  calc ((s * (π.prod (Measure.pi fun _ ↦ Q₁)).real A - Real.log 2 : ℝ) : EReal)
  _ ≤ maxEPower (π.prod (Measure.pi fun _ ↦ Q₁))
        (Set.image2 Measure.prod {π} (sampleNull S₁ n)) :=
    (sub_log_two_le_eintegral_log_inv_two_add_inv_two_mul_indicator _ hA s).trans
      (hE.eintegral_log_le_maxEPower _)
  _ = maxLogGrowth Q₁ S₁ n := by rw [maxEPower_prod_left π _ hS, maxLogGrowth_def]
  _ ≤ n * bipolarRate Q₁ S₁ := maxLogGrowth_le_mul_bipolarRate Q₁ S₁ hn

end EVariable

end ProbabilityTheory
