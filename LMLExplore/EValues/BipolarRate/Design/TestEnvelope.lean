/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.Design.Growth
import LMLExplore.InformationTheory.KullbackLeibler.Pi
import LMLExplore.Probability.ConditionalProbability
import LMLExplore.Probability.LargeDeviations.EmpiricalAverage

/-!
# The growth of the designs from boxes of test functions

Finitely many sources `a : α` produce observations in a measurable space `𝓧`, and an instance is
a family `κ : α → Measure 𝓧` of laws. For every source `a`, let `G a` be a set of measurable real
functions on `𝓧`, bounded or not, the *test functions* of `a`. A *box* is a set of instances of
probability measures of the form

  `V = {κ | ∀ a, ∀ g ∈ F a, g is κ a-integrable and |∫ g dκ a - q a g| ≤ ε}`

(`ProbabilityTheory.testBox F q ε`), for finite sets `F a` of functions, centres `q a g` and a
radius `ε`, with no condition that `κ` belong to a model. The box is *around* the instance `μ` if
its inequalities are strict at `μ` (`ProbabilityTheory.IsTestBoxAround`).

For a set `Λ` of instances and weights `x : α → ℝ≥0`, the weighted smallest relative entropy
`Ψ_x(κ) = ⨅ ν ∈ Λ, ∑ a, x a * KL(κ a, ν a)` (`ProbabilityTheory.weightedKLInf`) and its envelope
on the boxes around `μ` with test functions in the `G a`,
`Ψ^G_x(μ) = ⨆ (V around μ), ⨅ κ ∈ V, Ψ_x(κ)` (`ProbabilityTheory.testEnvelope`), bound the
growth `D(x)` of the designs proportional to `x` (`ProbabilityTheory.designGrowth`) when the test
functions are integrable under the instances of `Λ`:

  `Ψ^G_x(μ) ≤ D(x) ≤ Ψ_x(μ)`, and so `⨆ w ∈ Δ, Ψ^G_w(μ) ≤ D* ≤ ⨆ w ∈ Δ, Ψ_w(μ)`

for the rate `D*` of the designs (`ProbabilityTheory.designRate`) [DS26, Proposition 6.18].
The equality `Ψ^G_x(μ) = Ψ_x(μ)` is a lower semicontinuity of `Ψ_x` at `μ` for the topology of the
test functions; under it `D(x) = Ψ_x(μ)`, and under it at the allocations with rational
coordinates `D* = ⨆ w ∈ Δ, Ψ_w(μ)`. The upper bounds are the entropy bounds
`ProbabilityTheory.designGrowth_le_weightedKLInf` and
`ProbabilityTheory.designRate_le_iSup_weightedKLInf`.

The lower bound is a Sanov-type argument on the tables of the designs. For a box `V` and a design
`n`, the event `A_n(V)` that the empirical measures of the rows of the table satisfy the
inequalities of `V` (`ProbabilityTheory.testBoxEvent`) has probability at most `exp (- c)` under
every instance of `Λ`, for `c` at most the cost `⨅ κ ∈ V, ∑ a, n a * KL(κ a, ν a)` of the box
[Csi84], also for unbounded test functions; so `1/2 + (1/2) e^c 𝟙_A` is an e-variable for the
laws of the table under `Λ`. When `V` is around `μ`, the law of large numbers at `μ` gives
`P_μ(A_n(V)) → 1` along the designs `n = k • r` made of `k` tables of a design `r`, so the bipolar
rate of the tables of `r` is at least the cost `⨅ κ ∈ V, Ψ_r(κ)` of the box. The lower bound on the
growth follows from these bipolar rates
(`ProbabilityTheory.le_designGrowth_of_eventually_mul_le_bipolarRate_designLaw`), as on a finite
alphabet.

## Main definitions

* `ProbabilityTheory.testBox F q ε`: the box of the test functions `F a`, centres `q a g` and
  radius `ε`.
* `ProbabilityTheory.IsTestBoxAround F q ε μ`: that box is around the instance `μ`.
* `ProbabilityTheory.testEnvelope G μ Λ x`: the envelope `Ψ^G_x(μ)`.
* `ProbabilityTheory.testBoxEvent F q ε n`: the event of the table of the design `n` that the
  empirical measures of its rows satisfy the inequalities of the box.

## Main statements

* `ProbabilityTheory.testEnvelope_le_designGrowth`: `Ψ^G_x(μ) ≤ D(x)`.
* `ProbabilityTheory.testEnvelope_eq_weightedKLInf_of_forall_mul_klDiv_le`: `Ψ^G_x(μ) = Ψ_x(μ)` for
  every `x` if, at each `μ a`, the relative entropies to the laws `ν a`, `ν ∈ Λ`, are lower
  semicontinuous for the topology of the test functions, uniformly in `ν`.
* `ProbabilityTheory.iSup_testEnvelope_le_designRate`: `⨆ w ∈ Δ, Ψ^G_w(μ) ≤ D*`.
* `ProbabilityTheory.designGrowth_eq_weightedKLInf_of_testEnvelope_eq`,
  `ProbabilityTheory.designRate_eq_iSup_weightedKLInf_of_testEnvelope_eq`: the equality cases.
* `ProbabilityTheory.iInf_weightedKLInf_le_bipolarRate_designLaw`: if the test functions of a box
  `V` around `μ` are measurable and integrable under the instances of `Λ`, the bipolar rate of the
  tables of a design `r` is at least the cost `⨅ κ ∈ V, Ψ_r(κ)` of `V`.
* `ProbabilityTheory.ofReal_exp_mul_designLaw_testBoxEvent_le_one`: the Sanov-type bound on the
  table of a design [Csi84]; the bound for one source is
  `ProbabilityTheory.ofReal_exp_mul_measure_pi_le_one`.
* `ProbabilityTheory.isEVar_inv_two_add_inv_two_mul_indicator_testBoxEvent`: the e-variable
  `1/2 + (1/2) e^c 𝟙_A` of the event of a box on the table of a design, from
  `ProbabilityTheory.isEVar_inv_two_add_inv_two_mul_indicator`.
* `ProbabilityTheory.tendsto_designLaw_testBoxEvent`: the law of large numbers on the tables;
  `ProbabilityTheory.tendsto_designLaw_testBoxEvent_proportionalDesign`: along the designs
  proportional to a vector.
* `ProbabilityTheory.IsTestBoxAround.exists_rat`: a box around `μ` contains a box around `μ` with
  rational centres and radius.

## Implementation notes

The statements and proofs are adapted from `EValuesResearch/Results/DesignTestFunctions.lean` and
`EValuesResearch/Results/DesignTestFunctionsAux.lean` (commit `cb8238f`) in the paper project
`RemyDegenne/evalues_research`, rewritten on the API of LMLExplore. The Sanov-type bound conditions
the law of the whole table on the event and uses the superadditivity of the relative entropy over
all the entries at once, rather than the independence of the rows; the law of large numbers for
integrable test functions comes from the strong law. A box contains only instances of
probability measures, whose test functions are integrable: an integral that does not exist does
not satisfy a constraint.

## References

* [Csi84] I. Csiszár, *Sanov property, generalized I-projection and a conditional limit theorem*,
  Ann. Probab. 12 (1984), 768–793.
* [DS26] R. Degenne and G. Serré, *The optimal rates of sequential testing and bandit
  identification*, arXiv:2612.05673v1.
* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 55 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 55, *Classes that are not dominated: attaining the rate and `D*`
  with one procedure*, Proposition 8.
-/

public section

open MeasureTheory InformationTheory Filter
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

variable {α 𝓧 : Type*}

/-! ### Boxes of test functions -/

/-- The box of the test functions `F a`, the centres `q a g` and the radius `ε`: the instances `κ`
of probability measures under which, for every source `a` and every `g ∈ F a`, `g` is
`κ a`-integrable and `|∫ g dκ a - q a g| ≤ ε` [EVR26, Note 55, Section 2]. -/
def testBox [MeasurableSpace 𝓧] (F : α → Finset (𝓧 → ℝ)) (q : α → (𝓧 → ℝ) → ℝ) (ε : ℝ) :
    Set (α → Measure 𝓧) :=
  {κ | ∀ a, IsProbabilityMeasure (κ a) ∧
    ∀ g ∈ F a, Integrable g (κ a) ∧ |∫ y, g y ∂(κ a) - q a g| ≤ ε}

variable {m𝓧 : MeasurableSpace 𝓧} {μ κ ν : α → Measure 𝓧}
  {Λ : Set (α → Measure 𝓧)} {x y : α → ℝ≥0} {G : α → Set (𝓧 → ℝ)} {F : α → Finset (𝓧 → ℝ)}
  {q : α → (𝓧 → ℝ) → ℝ} {ε : ℝ}

/-- The instances of a box are the instances of probability measures that satisfy its
inequalities. -/
@[simp]
lemma mem_testBox :
    κ ∈ testBox F q ε ↔ ∀ a, IsProbabilityMeasure (κ a) ∧
      ∀ g ∈ F a, Integrable g (κ a) ∧ |∫ y, g y ∂(κ a) - q a g| ≤ ε :=
  Iff.rfl

/-- The box of the test functions `F a`, the centres `q a g` and the radius `ε` is around the
instance `μ`: `μ` is an instance of probability measures under which the test functions are
integrable and the inequalities of the box are strict [EVR26, Note 55, Section 2]. The radius is
then positive as soon as some `F a` is not empty; when all are empty, the box is the set of all
the instances of probability measures, whatever `ε`. -/
structure IsTestBoxAround (F : α → Finset (𝓧 → ℝ)) (q : α → (𝓧 → ℝ) → ℝ) (ε : ℝ)
    (μ : α → Measure 𝓧) : Prop where
  /-- The laws of `μ` are probability measures. -/
  isProbabilityMeasure (a : α) : IsProbabilityMeasure (μ a)
  /-- The test functions of the box are integrable under `μ`. -/
  integrable ⦃a : α⦄ ⦃g : 𝓧 → ℝ⦄ (hg : g ∈ F a) : Integrable g (μ a)
  /-- The inequalities of the box are strict at `μ`. -/
  abs_sub_lt ⦃a : α⦄ ⦃g : 𝓧 → ℝ⦄ (hg : g ∈ F a) : |∫ y, g y ∂(μ a) - q a g| < ε

/-- An instance is in every box around it. -/
lemma IsTestBoxAround.mem_testBox (hV : IsTestBoxAround F q ε μ) : μ ∈ testBox F q ε :=
  fun a ↦ ⟨hV.isProbabilityMeasure a, fun _ hg ↦ ⟨hV.integrable hg, (hV.abs_sub_lt hg).le⟩⟩

/-- **Boxes with rational centres and radius.** A box around `μ` contains a box around `μ` with
the same test functions, rational centres and a rational radius. -/
theorem IsTestBoxAround.exists_rat [Finite α] (hV : IsTestBoxAround F q ε μ) :
    ∃ (r : α → (𝓧 → ℝ) → ℚ) (δ : ℚ), IsTestBoxAround F (fun a g ↦ r a g) δ μ ∧
      testBox F (fun a g ↦ r a g) δ ⊆ testBox F q ε := by
  -- a positive rational radius `δ` below half the slack of every inequality of the box at `μ`
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ a, ∀ g ∈ F a, 2 * δ < ε - |∫ y, g y ∂(μ a) - q a g| := by
    have h : Tendsto (fun δ : ℝ ↦ 2 * δ) (𝓝[>] 0) (𝓝 0) := by
      simpa using tendsto_nhdsWithin_of_tendsto_nhds ((continuous_const_mul (2 : ℝ)).tendsto 0)
    exact eventually_all.2 fun a ↦ (eventually_all_finset _).2 fun g hg ↦
      h.eventually (gt_mem_nhds (sub_pos.2 (hV.abs_sub_lt hg)))
  obtain ⟨u, hu, hus⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  obtain ⟨δ, hδ0, hδu⟩ := exists_rat_btwn hu
  have hδ := hus ⟨hδ0, hδu⟩
  -- rational centres within `δ` of the integrals under `μ`
  have hr (a : α) (g : 𝓧 → ℝ) : ∃ r : ℚ, |∫ y, g y ∂(μ a) - r| < δ := by
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn
      (by linarith : ∫ y, g y ∂(μ a) - δ < ∫ y, g y ∂(μ a) + δ)
    exact ⟨r, abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩⟩
  choose r hr using hr
  refine ⟨r, δ, ⟨hV.isProbabilityMeasure, hV.integrable, fun a g _ ↦ hr a g⟩, fun κ hκ ↦ ?_⟩
  rw [ProbabilityTheory.mem_testBox] at hκ ⊢
  refine fun a ↦ ⟨(hκ a).1, fun g hg ↦ ⟨((hκ a).2 g hg).1, ?_⟩⟩
  -- the triangle inequality through the integral under `μ`
  have h1 := ((hκ a).2 g hg).2
  have h2 := abs_sub_le (∫ y, g y ∂(κ a)) (r a g) (∫ y, g y ∂(μ a))
  have h3 := abs_sub_le (∫ y, g y ∂(κ a)) (∫ y, g y ∂(μ a)) (q a g)
  rw [abs_sub_comm (r a g : ℝ)] at h2
  linarith [hr a g, hδ a g hg]

/-- The event of the table of the design `n` that, for every source `a` that `n` observes, the
empirical averages of the test functions `g ∈ F a` on the row of `a` are within `ε` of the centres
`q a g`: the empirical measures of the rows satisfy the inequalities of the box
`testBox F q ε` [DS26, Proposition 6.18]. -/
def testBoxEvent (F : α → Finset (𝓧 → ℝ)) (q : α → (𝓧 → ℝ) → ℝ) (ε : ℝ) (n : α → ℕ) :
    Set ((Σ a, Fin (n a)) → 𝓧) :=
  {y | ∀ a, n a ≠ 0 → ∀ g ∈ F a, |(∑ i : Fin (n a), g (y ⟨a, i⟩)) / n a - q a g| ≤ ε}

/-- The tables in the event of a box are those whose rows satisfy the inequalities of the box. -/
@[simp]
lemma mem_testBoxEvent {n : α → ℕ} {y : (Σ a, Fin (n a)) → 𝓧} :
    y ∈ testBoxEvent F q ε n ↔
      ∀ a, n a ≠ 0 → ∀ g ∈ F a, |(∑ i : Fin (n a), g (y ⟨a, i⟩)) / n a - q a g| ≤ ε :=
  Iff.rfl

/-- The event of a box of measurable test functions on the table of a design is measurable. -/
lemma measurableSet_testBoxEvent [Countable α] (hFm : ∀ a, ∀ g ∈ F a, Measurable g)
    (n : α → ℕ) : MeasurableSet (testBoxEvent F q ε n) := by
  have h : testBoxEvent F q ε n = ⋂ a, ⋂ (_ : n a ≠ 0), ⋂ g ∈ F a,
      {y : (Σ a, Fin (n a)) → 𝓧 | |(∑ i : Fin (n a), g (y ⟨a, i⟩)) / n a - q a g| ≤ ε} := by
    ext y
    simp [testBoxEvent]
  rw [h]
  refine MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun _ ↦
    Finset.measurableSet_biInter _ fun g hg ↦ measurableSet_le ?_ measurable_const
  have := hFm a g hg
  fun_prop

/-! ### The envelope of the weighted smallest relative entropy -/

section Envelope

variable [Fintype α]

/-- The envelope `Ψ^G_x(μ) = ⨆ (V around μ), ⨅ κ ∈ V, Ψ_x(κ)` of `Ψ_x` at the instance `μ`, over
the boxes `V` around `μ` whose test functions of every source `a` are in `G a`
[EVR26, Note 55, Section 2]. It is at most `Ψ_x(μ)` (`testEnvelope_le_weightedKLInf`), and the
equality is a lower semicontinuity of `Ψ_x` at `μ` for the topology of the test functions. -/
noncomputable def testEnvelope (G : α → Set (𝓧 → ℝ)) (μ : α → Measure 𝓧)
    (Λ : Set (α → Measure 𝓧)) (x : α → ℝ≥0) : ℝ≥0∞ :=
  ⨆ (F : α → Finset (𝓧 → ℝ)) (q : α → (𝓧 → ℝ) → ℝ) (ε : ℝ) (_ : ∀ a, ↑(F a) ⊆ G a)
    (_ : IsTestBoxAround F q ε μ), ⨅ κ ∈ testBox F q ε, weightedKLInf κ Λ x

/-- The definition of the envelope `Ψ^G_x(μ)`, for use outside this file. -/
lemma testEnvelope_def (G : α → Set (𝓧 → ℝ)) (μ : α → Measure 𝓧) (Λ : Set (α → Measure 𝓧))
    (x : α → ℝ≥0) :
    testEnvelope G μ Λ x = ⨆ (F : α → Finset (𝓧 → ℝ)) (q : α → (𝓧 → ℝ) → ℝ) (ε : ℝ)
      (_ : ∀ a, ↑(F a) ⊆ G a) (_ : IsTestBoxAround F q ε μ),
        ⨅ κ ∈ testBox F q ε, weightedKLInf κ Λ x :=
  (rfl)

/-- The envelope is at most `Ψ_x(μ)`: `μ` is in every box around `μ`. -/
theorem testEnvelope_le_weightedKLInf (G : α → Set (𝓧 → ℝ)) (μ : α → Measure 𝓧)
    (Λ : Set (α → Measure 𝓧)) (x : α → ℝ≥0) : testEnvelope G μ Λ x ≤ weightedKLInf μ Λ x :=
  iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun hV ↦
    iInf₂_le μ hV.mem_testBox

/-- Every box `V` around `μ` whose test functions are in the `G a` bounds the envelope from below:
`⨅ κ ∈ V, Ψ_x(κ) ≤ Ψ^G_x(μ)`. -/
lemma iInf_weightedKLInf_le_testEnvelope (hFG : ∀ a, ↑(F a) ⊆ G a)
    (hV : IsTestBoxAround F q ε μ) :
    ⨅ κ ∈ testBox F q ε, weightedKLInf κ Λ x ≤ testEnvelope G μ Λ x := by
  rw [testEnvelope_def]
  exact le_iSup_of_le F <| le_iSup_of_le q <| le_iSup_of_le ε <| le_iSup_of_le hFG <|
    le_iSup_of_le hV le_rfl

/-- A value is below the envelope `Ψ^G_x(μ)` exactly when it is below `⨅ κ ∈ V, Ψ_x(κ)` for some box
`V` around `μ` whose test functions are in the `G a`. -/
lemma lt_testEnvelope_iff {b : ℝ≥0∞} :
    b < testEnvelope G μ Λ x ↔ ∃ (F : α → Finset (𝓧 → ℝ)) (q : α → (𝓧 → ℝ) → ℝ) (ε : ℝ),
      (∀ a, ↑(F a) ⊆ G a) ∧ IsTestBoxAround F q ε μ ∧
        b < ⨅ κ ∈ testBox F q ε, weightedKLInf κ Λ x := by
  simp only [testEnvelope_def, lt_iSup_iff, exists_prop]

/-- The envelope `Ψ^G_x(μ)` is antitone in the set of instances. -/
@[gcongr]
lemma testEnvelope_anti {Λ' : Set (α → Measure 𝓧)} (h : Λ ⊆ Λ') :
    testEnvelope G μ Λ' x ≤ testEnvelope G μ Λ x := by
  simp only [testEnvelope_def]
  gcongr

/-- To bound the envelope `Ψ^G_x(μ)` from above by a nonnegative `b`, it suffices to bound
`⨅ κ ∈ V, Ψ_x(κ)` by `b` for every box `V` around `μ` whose test functions are in the `G a`. -/
lemma testEnvelope_le_of_forall {b : EReal} (hb : 0 ≤ b)
    (h : ∀ (F : α → Finset (𝓧 → ℝ)) (q : α → (𝓧 → ℝ) → ℝ) (ε : ℝ), (∀ a, ↑(F a) ⊆ G a) →
      IsTestBoxAround F q ε μ → ((⨅ κ ∈ testBox F q ε, weightedKLInf κ Λ x : ℝ≥0∞) : EReal) ≤ b) :
    (testEnvelope G μ Λ x : EReal) ≤ b := by
  rw [← EReal.coe_toENNReal hb, EReal.coe_ennreal_le_coe_ennreal_iff, testEnvelope_def]
  refine iSup_le fun F ↦ iSup_le fun q ↦ iSup_le fun ε ↦ iSup_le fun hFG ↦ iSup_le fun hV ↦ ?_
  rw [← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_toENNReal hb]
  exact h F q ε hFG hV

/-- **The envelope is `Ψ_x(μ)` where the relative entropies are semicontinuous, uniformly in the
instance.** Let `μ` be an instance of probability measures. Suppose that, for every source `a` and
every `ε > 0`, there are finitely many `μ a`-integrable test functions in `G a` such that
`(1 - ε) KL(μ a, ν a) ≤ KL(R, ν a) + ε` for all `ν ∈ Λ` at once and every probability measure `R`
that gives to these functions integrals close enough to those under `μ a`. Then
`Ψ^G_x(μ) = Ψ_x(μ)` for every `x`. -/
theorem testEnvelope_eq_weightedKLInf_of_forall_mul_klDiv_le [∀ a, IsProbabilityMeasure (μ a)]
    (h : ∀ a, ∀ ε > (0 : ℝ), ∃ D : Finset (𝓧 → ℝ), ↑D ⊆ G a ∧ (∀ g ∈ D, Integrable g (μ a)) ∧
      ∃ r > (0 : ℝ), ∀ R : Measure 𝓧, IsProbabilityMeasure R →
        (∀ g ∈ D, Integrable g R ∧ |∫ y, g y ∂R - ∫ y, g y ∂(μ a)| ≤ r) → ∀ ν ∈ Λ,
          ENNReal.ofReal (1 - ε) * klDiv (μ a) (ν a) ≤ klDiv R (ν a) + ENNReal.ofReal ε)
    (x : α → ℝ≥0) : testEnvelope G μ Λ x = weightedKLInf μ Λ x := by
  refine le_antisymm (testEnvelope_le_weightedKLInf G μ Λ x) ?_
  have key (ε : ℝ) (hε : 0 < ε) : ENNReal.ofReal (1 - ε) * weightedKLInf μ Λ x ≤
      testEnvelope G μ Λ x + ENNReal.ofReal ε * ∑ a, (x a : ℝ≥0∞) := by
    choose D hDG hDi r hr hD using fun a ↦ h a ε hε
    -- a common radius for all the sources
    obtain ⟨δ, hδr, hδ⟩ : ∃ δ, (∀ a, δ < r a) ∧ 0 < δ :=
      ((eventually_all.2 fun a ↦ nhdsWithin_le_nhds (eventually_lt_nhds (hr a))).and
        (eventually_mem_nhdsWithin (s := Set.Ioi 0))).exists
    have hV : IsTestBoxAround D (fun a g ↦ ∫ y, g y ∂(μ a)) δ μ :=
      ⟨fun a ↦ inferInstance, fun a g hg ↦ hDi a g hg, fun a g _ ↦ by simpa using hδ⟩
    refine le_trans ?_ (add_le_add_left (iInf_weightedKLInf_le_testEnvelope hDG hV) _)
    rw [← tsub_le_iff_right]
    refine le_iInf₂ fun κ hκ ↦ ?_
    rw [ProbabilityTheory.mem_testBox] at hκ
    rw [weightedKLInf_def κ]
    refine le_iInf₂ fun ν hν ↦ ?_
    rw [tsub_le_iff_right]
    refine (mul_le_mul_right (weightedKLInf_le_sum hν) _).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    calc ENNReal.ofReal (1 - ε) * (x a * klDiv (μ a) (ν a))
    _ = x a * (ENNReal.ofReal (1 - ε) * klDiv (μ a) (ν a)) := mul_left_comm _ _ _
    _ ≤ x a * (klDiv (κ a) (ν a) + ENNReal.ofReal ε) := by
      gcongr
      exact hD a (κ a) (hκ a).1 (fun g hg ↦ ⟨((hκ a).2 g hg).1, ((hκ a).2 g hg).2.trans
        (hδr a).le⟩) ν hν
    _ = x a * klDiv (κ a) (ν a) + ENNReal.ofReal ε * x a := by ring
  -- let `ε` tend to `0`
  have h0 : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h₁ : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (1 - ε) * weightedKLInf μ Λ x) (𝓝[>] 0)
      (𝓝 (weightedKLInf μ Λ x)) := by
    simpa using ENNReal.Tendsto.mul_const (b := weightedKLInf μ Λ x)
      (ENNReal.tendsto_ofReal (h0.const_sub 1)) (.inl (by simp))
  have h₂ : Tendsto (fun ε : ℝ ↦ testEnvelope G μ Λ x + ENNReal.ofReal ε * ∑ a, (x a : ℝ≥0∞))
      (𝓝[>] 0) (𝓝 (testEnvelope G μ Λ x)) := by
    simpa using (ENNReal.Tendsto.mul_const (b := ∑ a, (x a : ℝ≥0∞)) (ENNReal.tendsto_ofReal h0)
      (.inr (ENNReal.sum_ne_top.2 fun _ _ ↦ ENNReal.coe_ne_top))).const_add (testEnvelope G μ Λ x)
  exact le_of_tendsto_of_tendsto h₁ h₂ (eventually_mem_nhdsWithin.mono key)

end Envelope

/-! ### The Sanov-type bound on a table -/

/-- **A Sanov-type bound on the table of a design** [Csi84; DS26, Proposition 6.18]. Let
the test functions `F a` be measurable and integrable under the instance `ν` of probability
measures, and let the box `testBox F q ε` be nonempty. If every instance `κ` of the box has
`c ≤ ∑ a, n a * KL(κ a, ν a)`, then the event of the box on the table of the design `n` has
probability at most `exp (- c)` under `ν`. The test functions need not be bounded. -/
theorem ofReal_exp_mul_designLaw_testBoxEvent_le_one [Fintype α]
    [∀ a, IsProbabilityMeasure (ν a)] (hFm : ∀ a, ∀ g ∈ F a, Measurable g)
    (hFν : ∀ a, ∀ g ∈ F a, Integrable g (ν a)) (hne : (testBox F q ε).Nonempty) {n : α → ℕ}
    {c : ℝ} (hU : ∀ κ ∈ testBox F q ε, ENNReal.ofReal c ≤ ∑ a, (n a : ℝ≥0∞) * klDiv (κ a) (ν a)) :
    ENNReal.ofReal (Real.exp c) * designLaw ν n (testBoxEvent F q ε n) ≤ 1 := by
  set A := testBoxEvent F q ε n
  set P := designLaw ν n
  rcases eq_or_ne (P A) 0 with h0 | h0
  · simp [h0]
  have hA : MeasurableSet A := measurableSet_testBoxEvent hFm n
  -- the law `μ` of the table conditioned on the event, and its rows
  set μ := P[|A]
  have : IsProbabilityMeasure μ := cond_isProbabilityMeasure h0
  set row : (a : α) → ((Σ a, Fin (n a)) → 𝓧) → Fin (n a) → 𝓧 := fun a y i ↦ y ⟨a, i⟩
  have hrow (a : α) : Measurable (row a) := by fun_prop
  -- the test functions along the entries of the rows are integrable under `μ`
  have hint (a : α) {g : 𝓧 → ℝ} (hg : g ∈ F a) (i : Fin (n a)) :
      Integrable (fun x : Fin (n a) → 𝓧 ↦ g (x i)) (μ.map (row a)) := by
    have h1 : Integrable (fun y : (Σ a, Fin (n a)) → 𝓧 ↦ g (y ⟨a, i⟩)) P :=
      (measurePreserving_designLaw_eval ν ⟨a, i⟩).integrable_comp_of_integrable (hFν a g hg)
    exact (integrable_map_measure ((hFm a g hg).comp (measurable_pi_apply i)).aestronglyMeasurable
      (hrow a).aemeasurable).2 (h1.cond A)
  -- the instance `R`: the average of the marginals of each observed row, a point of the box
  -- for the other sources
  obtain ⟨κ₀, hκ₀⟩ := hne
  set R : α → Measure 𝓧 := fun a ↦ if n a = 0 then κ₀ a else
    ∑ j : Fin (n a), (((n a : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) • (μ.map (row a)).map fun x ↦ x j
  have hR : R ∈ testBox F q ε := by
    intro a
    by_cases hna : n a = 0
    · simpa [R, hna] using hκ₀ a
    simp only [R, hna, ↓reduceIte]
    refine ⟨isProbabilityMeasure_sum_smul_map_eval hna _, fun g hg ↦
      ⟨integrable_sum_smul_map_eval _ (hFm a g hg) (hint a hg),
        abs_integral_sum_smul_map_eval_sub_le _ (hFm a g hg) (hint a hg) ?_⟩⟩
    have hms : MeasurableSet {x : Fin (n a) → 𝓧 | |(∑ j, g (x j)) / (n a) - q a g| ≤ ε} := by
      have := hFm a g hg
      exact measurableSet_le (by fun_prop) measurable_const
    refine (ae_map_iff (hrow a).aemeasurable hms).2 ?_
    filter_upwards [ae_cond_mem hA] with y hy
    exact hy a hna g hg
  -- the relative entropy from `μ` to `P` is at least `c`, by convexity on each row and
  -- superadditivity over the entries of the table
  refine ofReal_exp_mul_le_one_of_ofReal_le_klDiv_cond h0 ((hU R hR).trans ?_)
  calc ∑ a, (n a : ℝ≥0∞) * klDiv (R a) (ν a)
  _ ≤ ∑ a, ∑ i : Fin (n a), klDiv (μ.map fun y ↦ y ⟨a, i⟩) (ν a) := by
    refine Finset.sum_le_sum fun a _ ↦ ?_
    by_cases hna : n a = 0
    · simp [hna]
    simp only [R, hna, ↓reduceIte]
    refine (mul_klDiv_sum_smul_map_eval_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [Measure.map_map (measurable_pi_apply i) (hrow a)]
    rfl
  _ = ∑ p : Σ a, Fin (n a), klDiv (μ.map fun y ↦ y p) (ν p.1) :=
    (Fintype.sum_sigma fun p : Σ a, Fin (n a) ↦ klDiv (μ.map fun y ↦ y p) (ν p.1)).symm
  _ ≤ klDiv μ P := by
    rw [show P = Measure.pi fun p : Σ a, Fin (n a) ↦ ν p.1 from designLaw_def ν n]
    exact sum_klDiv_map_eval_le (fun p : Σ a, Fin (n a) ↦ ν p.1) μ

/-! ### The law of large numbers on the tables -/

/-- **The law of large numbers on the tables of designs.** Let the box `testBox F q ε` of
measurable test functions be around the instance `μ`, and let the designs `N m` observe every
source never or, in the limit, infinitely often. Then the probability under `μ` of the event of
the box on the table of `N m` tends to `1`. The test functions need only be `μ`-integrable. -/
theorem tendsto_designLaw_testBoxEvent [Fintype α] (hFm : ∀ a, ∀ g ∈ F a, Measurable g)
    (hV : IsTestBoxAround F q ε μ) {N : ℕ → α → ℕ}
    (hN : ∀ a, (∀ m, N m a = 0) ∨ Tendsto (fun m ↦ N m a) atTop atTop) :
    Tendsto (fun m ↦ designLaw μ (N m) (testBoxEvent F q ε (N m))) atTop (𝓝 1) := by
  have := hV.isProbabilityMeasure
  -- the probability that a row violates the inequality of a test function
  set f : α → (𝓧 → ℝ) → ℕ → ℝ≥0∞ := fun a g M ↦
    (Measure.pi fun _ : Fin M ↦ μ a) {z | ε < |(∑ i, g (z i)) / M - q a g|}
  have hf (a : α) {g : 𝓧 → ℝ} (hg : g ∈ F a) :
      Tendsto (fun m ↦ if N m a = 0 then 0 else f a g (N m a)) atTop (𝓝 0) := by
    rcases hN a with h | h
    · simp [h]
    refine ((tendsto_measure_pi_lt_abs_sum_div_sub (hFm a g hg) (hV.integrable hg)
      (hV.abs_sub_lt hg)).comp h).congr' ?_
    filter_upwards [h.eventually_ne_atTop 0] with m hm
    simp [hm, f]
  have hcompl (m : ℕ) : designLaw μ (N m) (testBoxEvent F q ε (N m))ᶜ ≤
      ∑ a, ∑ g ∈ F a, if N m a = 0 then 0 else f a g (N m a) := by
    have hsub : (testBoxEvent F q ε (N m))ᶜ ⊆ ⋃ a, ⋃ g ∈ F a,
        {y : (Σ a, Fin (N m a)) → 𝓧 | N m a ≠ 0 ∧
          ε < |(∑ i : Fin (N m a), g (y ⟨a, i⟩)) / N m a - q a g|} := by
      intro y hy
      simp only [testBoxEvent, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le,
        exists_prop] at hy
      obtain ⟨a, ha, g, hg, hlt⟩ := hy
      exact Set.mem_iUnion₂.2 ⟨a, g, Set.mem_iUnion.2 ⟨hg, ha, hlt⟩⟩
    refine (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans
      (Finset.sum_le_sum fun a _ ↦ (measure_biUnion_finset_le _ _).trans
        (Finset.sum_le_sum fun g hg ↦ ?_)))
    by_cases ha : N m a = 0
    · simp [ha]
    simp only [ha, ne_eq, not_false_eq_true, true_and, ↓reduceIte, f]
    have := hFm a g hg
    have hs : NullMeasurableSet {z : Fin (N m a) → 𝓧 | ε < |(∑ i, g (z i)) / (N m a) - q a g|}
        (Measure.pi fun _ : Fin (N m a) ↦ μ a) :=
      (measurableSet_lt measurable_const (by fun_prop)).nullMeasurableSet
    exact ((measurePreserving_designLaw_row μ (N m) a).measure_preimage hs).le
  have h0 : Tendsto (fun m ↦ designLaw μ (N m) (testBoxEvent F q ε (N m))ᶜ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ bot_le)
      hcompl
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum (Finset.univ : Finset α)
      fun a _ ↦ tendsto_finsetSum (F a) fun g hg ↦ hf a hg
  have h1 := ENNReal.Tendsto.sub tendsto_const_nhds h0 (Or.inl ENNReal.one_ne_top)
  rw [tsub_zero] at h1
  refine h1.congr fun m ↦ ?_
  rw [prob_compl_eq_one_sub (measurableSet_testBoxEvent hFm (N m)),
    ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]

/-- **The e-variable of a box on the table of a design** [DS26, Proposition 6.18]. Let
the box `V = testBox F q ε` be nonempty, with measurable test functions integrable under the
instances of `Λ`, instances of probability measures. For a design `n` and a real `c` at most the
cost `⨅ κ ∈ V, Ψ_n(κ)` of the box against `Λ`, the function `1/2 + (1/2) e^c 𝟙_A` of the table of
`n`, for the event `A` of the box, is an e-variable for the laws of the table under the instances
of `Λ`. -/
theorem isEVar_inv_two_add_inv_two_mul_indicator_testBoxEvent [Fintype α]
    (hΛ : ∀ ν ∈ Λ, ∀ a, IsProbabilityMeasure (ν a)) (hFm : ∀ a, ∀ g ∈ F a, Measurable g)
    (hFΛ : ∀ ν ∈ Λ, ∀ a, ∀ g ∈ F a, Integrable g (ν a)) (hne : (testBox F q ε).Nonempty)
    {n : α → ℕ} {c : ℝ}
    (hc : ENNReal.ofReal c ≤ ⨅ κ ∈ testBox F q ε, weightedKLInf κ Λ fun a ↦ (n a : ℝ≥0)) :
    IsEVar (fun y ↦ 2⁻¹ + 2⁻¹ *
        (testBoxEvent F q ε n).indicator (fun _ ↦ ENNReal.ofReal (Real.exp c)) y)
      ((fun ν ↦ designLaw ν n) '' Λ) := by
  refine isEVar_inv_two_add_inv_two_mul_indicator ?_ (measurableSet_testBoxEvent hFm n) ?_
  · rintro _ ⟨ν, hν, rfl⟩
    exact designLaw_univ_le_one (fun a ↦ (hΛ ν hν a).measure_univ.le) n
  · rintro _ ⟨ν, hν, rfl⟩
    have := hΛ ν hν
    refine ofReal_exp_mul_designLaw_testBoxEvent_le_one hFm (hFΛ ν hν) hne fun κ hκ ↦ ?_
    exact (hc.trans (iInf₂_le κ hκ)).trans ((weightedKLInf_le_sum hν).trans_eq (by simp))

/-! ### The bipolar rates of the tables -/

/-- **The bipolar rate of the tables of a design from a box.** If the box `V = testBox F q ε` of
measurable test functions, integrable under the instances of `Λ`, instances of probability
measures, is around `μ`, then for every design `r` the bipolar rate of the tables of `r` under `μ`
against the tables of `r` under the instances of `Λ` is at least the cost `⨅ κ ∈ V, Ψ_r(κ)` of the
box. -/
theorem iInf_weightedKLInf_le_bipolarRate_designLaw [Fintype α]
    (hΛ : ∀ ν ∈ Λ, ∀ a, IsProbabilityMeasure (ν a)) (hFm : ∀ a, ∀ g ∈ F a, Measurable g)
    (hFΛ : ∀ ν ∈ Λ, ∀ a, ∀ g ∈ F a, Integrable g (ν a)) (hV : IsTestBoxAround F q ε μ)
    (r : α → ℕ) :
    ((⨅ κ ∈ testBox F q ε, weightedKLInf κ Λ (fun a ↦ (r a : ℝ≥0)) : ℝ≥0∞) : EReal) ≤
      bipolarRate (designLaw μ r) ((fun ν ↦ designLaw ν r) '' Λ) := by
  have := hV.isProbabilityMeasure
  -- the law of large numbers on the tables of the designs `(k + 1) • r`, of `k + 1` blocks
  set p : ℕ → ℝ := fun k ↦ (designLaw μ ((k + 1) • r)).real (testBoxEvent F q ε ((k + 1) • r))
  have hp : Tendsto p atTop (𝓝 1) := by
    refine (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp
      (tendsto_designLaw_testBoxEvent hFm hV fun a ↦ ?_)
    rcases eq_or_ne (r a) 0 with h | h
    · exact .inl fun k ↦ by simp [h]
    refine .inr (tendsto_atTop_mono (fun k ↦ ?_) (tendsto_add_atTop_nat 1))
    simpa using Nat.le_mul_of_pos_right (k + 1) (Nat.pos_of_ne_zero h)
  refine EReal.ge_of_forall_gt_iff_ge.1 fun c hc ↦ ?_
  have hcV : ENNReal.ofReal c ≤ ⨅ κ ∈ testBox F q ε, weightedKLInf κ Λ (fun a ↦ (r a : ℝ≥0)) := by
    rw [← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_ennreal_ofReal]
    exact max_le hc.le (EReal.coe_ennreal_nonneg _)
  -- the bet `1/2 + (1/2) e^((k + 1) c) 𝟙_A` on the event `A` of the box on `k + 1` tables of `r`
  refine le_bipolarRate_of_tendsto (r := fun k ↦ (k + 1) * c * p k - Real.log 2) (fun k ↦ ?_) ?_
  · have hcost : ENNReal.ofReal ((k + 1) * c) ≤
        ⨅ κ ∈ testBox F q ε, weightedKLInf κ Λ fun a ↦ (((k + 1) • r) a : ℝ≥0) := by
      rw [ENNReal.ofReal_mul (by positivity), ← Nat.cast_succ, ENNReal.ofReal_natCast]
      exact (mul_le_mul_right hcV _).trans
        (mul_iInf_weightedKLInf_le_of_forall_mul_le fun a ↦ by simp)
    rw [maxLogGrowth_designLaw μ (fun ν hν a ↦ have := hΛ ν hν a; inferInstance) r,
      designValue_def]
    exact (sub_log_two_le_eintegral_log_inv_two_add_inv_two_mul_indicator _
      (measurableSet_testBoxEvent hFm _) _).trans
      ((isEVar_inv_two_add_inv_two_mul_indicator_testBoxEvent hΛ hFm hFΛ ⟨μ, hV.mem_testBox⟩
        hcost).eintegral_log_le_maxEPower _)
  · -- `((k + 1) c p_k - log 2) / (k + 1) = c p_k - log 2 / (k + 1) → c`
    have h := (hp.const_mul c).sub
      ((tendsto_const_div_atTop_nhds_zero_nat (Real.log 2)).comp (tendsto_add_atTop_nat 1))
    rw [mul_one, sub_zero] at h
    refine h.congr fun k ↦ ?_
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
    field_simp

/-! ### The lower bound on the growth of the designs -/

section Growth

variable [Fintype α]

/-- **The law of large numbers along the designs proportional to `x`.** If the box `testBox F q ε`
of measurable test functions is around the instance `μ`, the probability under `μ` of the event of
the box on the table of the design proportional to `x` with `m` observations tends to `1`. -/
theorem tendsto_designLaw_testBoxEvent_proportionalDesign (hFm : ∀ a, ∀ g ∈ F a, Measurable g)
    (hV : IsTestBoxAround F q ε μ) (x : α → ℝ≥0) (η : ℝ≥0) :
    Tendsto (fun m ↦ designLaw μ (proportionalDesign x η m)
      (testBoxEvent F q ε (proportionalDesign x η m))) atTop (𝓝 1) :=
  tendsto_designLaw_testBoxEvent hFm hV fun a ↦ if hx : x a = 0 then
    .inl fun _ ↦ proportionalDesign_of_eq_zero hx else .inr (tendsto_proportionalDesign_atTop hx η)

/-- The cost of a set `V` of instances for the design proportional to `x` with `m` observations is
at least `m` times its cost at `x`: `Ψ` is monotone and positively homogeneous in the weights. -/
lemma natCast_mul_iInf_weightedKLInf_le_proportionalDesign (V Λ : Set (α → Measure 𝓧))
    (x : α → ℝ≥0) (η : ℝ≥0) (m : ℕ) :
    (m : ℝ≥0∞) * ⨅ κ ∈ V, weightedKLInf κ Λ x ≤
      ⨅ κ ∈ V, weightedKLInf κ Λ fun a ↦ (proportionalDesign x η m a : ℝ≥0) :=
  mul_iInf_weightedKLInf_le_of_forall_mul_le fun a ↦ by
    exact_mod_cast mul_le_proportionalDesign x η m a

/-- If the cost of a set `V` of instances at `x` is at least `ℓ`, then its cost for the design
proportional to `x` with `m` observations is at least `m ℓ`. -/
lemma ofReal_mul_le_iInf_weightedKLInf_proportionalDesign {V Λ : Set (α → Measure 𝓧)}
    {x : α → ℝ≥0} {ℓ : ℝ} (h : ENNReal.ofReal ℓ ≤ ⨅ κ ∈ V, weightedKLInf κ Λ x) (η : ℝ≥0)
    (m : ℕ) :
    ENNReal.ofReal (m * ℓ) ≤
      ⨅ κ ∈ V, weightedKLInf κ Λ fun a ↦ (proportionalDesign x η m a : ℝ≥0) := by
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  exact (mul_le_mul_right h _).trans
    (natCast_mul_iInf_weightedKLInf_le_proportionalDesign V Λ x η m)

/-- The lower bound on the growth of the designs for one box: if the box `testBox F q ε` of
measurable test functions, integrable under the instances of `Λ`, is around `μ`, then
`⨅ κ ∈ V, Ψ_x(κ) ≤ D(x)` for that box `V`. -/
private lemma iInf_weightedKLInf_le_designGrowth
    (hΛ : ∀ ν ∈ Λ, ∀ a, IsProbabilityMeasure (ν a)) (hFm : ∀ a, ∀ g ∈ F a, Measurable g)
    (hFΛ : ∀ ν ∈ Λ, ∀ a, ∀ g ∈ F a, Integrable g (ν a)) (hV : IsTestBoxAround F q ε μ)
    (x : α → ℝ≥0) :
    ((⨅ κ ∈ testBox F q ε, weightedKLInf κ Λ x : ℝ≥0∞) : EReal) ≤ designGrowth μ Λ x := by
  have := hV.isProbabilityMeasure
  -- `q` times the cost of the box at `x` is at most its cost at the design `⌈q x⌉`, hence at most
  -- the bipolar rate of the tables of `⌈q x⌉`
  exact le_designGrowth_of_eventually_mul_le_bipolarRate_designLaw hΛ (.of_forall fun q ↦
    (EReal.coe_ennreal_le_coe_ennreal_iff.2
      (natCast_mul_iInf_weightedKLInf_le_proportionalDesign _ Λ x 0 q)).trans
    (iInf_weightedKLInf_le_bipolarRate_designLaw hΛ hFm hFΛ hV _))

/-- **The lower bound on the growth of the designs** [DS26, Proposition 6.18]. If the test
functions are measurable and integrable under every instance of `Λ`, an instance of probability
measures, then `Ψ^G_x(μ) ≤ D(x)` for every `x`. Nothing is assumed on `μ`: a box around `μ`
makes `μ` an instance of probability measures under which its test functions are integrable. -/
theorem testEnvelope_le_designGrowth (hΛ : ∀ ν ∈ Λ, ∀ a, IsProbabilityMeasure (ν a))
    (hGm : ∀ a, ∀ g ∈ G a, Measurable g) (hGΛ : ∀ ν ∈ Λ, ∀ a, ∀ g ∈ G a, Integrable g (ν a))
    (x : α → ℝ≥0) :
    (testEnvelope G μ Λ x : EReal) ≤ designGrowth μ Λ x :=
  testEnvelope_le_of_forall (designGrowth_nonneg μ (fun ν hν a ↦ (hΛ ν hν a).measure_univ.le) x)
    fun _ _ _ hFG hV ↦ iInf_weightedKLInf_le_designGrowth hΛ (fun a g hg ↦ hGm a g (hFG a hg))
      (fun ν hν a g hg ↦ hGΛ ν hν a g (hFG a hg)) hV x

/-- **The growth of the designs in the equality case** [DS26, Proposition 6.18]: if the
test functions are measurable and integrable under the instances of `Λ` and
`Ψ^G_x(μ) = Ψ_x(μ)`, then `D(x) = Ψ_x(μ)`. -/
theorem designGrowth_eq_weightedKLInf_of_testEnvelope_eq [∀ a, IsProbabilityMeasure (μ a)]
    (hΛ : ∀ ν ∈ Λ, ∀ a, IsProbabilityMeasure (ν a)) (hGm : ∀ a, ∀ g ∈ G a, Measurable g)
    (hGΛ : ∀ ν ∈ Λ, ∀ a, ∀ g ∈ G a, Integrable g (ν a))
    (h : testEnvelope G μ Λ x = weightedKLInf μ Λ x) :
    designGrowth μ Λ x = weightedKLInf μ Λ x :=
  le_antisymm (designGrowth_le_weightedKLInf hΛ x)
    (h ▸ testEnvelope_le_designGrowth hΛ hGm hGΛ x)

end Growth

/-! ### The rate of the designs -/

section Rate

variable [Fintype α]

/-- **The lower bound on the rate of the designs** [DS26, Proposition 6.18]: if the test
functions are measurable and integrable under the instances of `Λ`, then
`⨆ w ∈ Δ, Ψ^G_w(μ) ≤ D*`. -/
theorem iSup_testEnvelope_le_designRate (hΛ : ∀ ν ∈ Λ, ∀ a, IsProbabilityMeasure (ν a))
    (hGm : ∀ a, ∀ g ∈ G a, Measurable g) (hGΛ : ∀ ν ∈ Λ, ∀ a, ∀ g ∈ G a, Integrable g (ν a)) :
    ⨆ w ∈ LMLExplore.simplex α, (testEnvelope G μ Λ (fun a ↦ (w a).toNNReal) : EReal) ≤
      designRate μ Λ := by
  refine iSup₂_le fun w hw ↦ ?_
  have hw1 : ∑ a, (w a).toNNReal = 1 := by
    rw [← NNReal.coe_inj, NNReal.coe_sum, NNReal.coe_one,
      ← (LMLExplore.mem_simplex_iff.1 hw).2]
    exact Finset.sum_congr rfl fun a _ ↦ Real.coe_toNNReal _ ((LMLExplore.mem_simplex_iff.1 hw).1 a)
  refine testEnvelope_le_of_forall (designRate_nonneg μ Λ) fun _ _ _ hFG hV ↦ ?_
  have := hV.isProbabilityMeasure
  exact (iInf_weightedKLInf_le_designGrowth hΛ (fun a g hg ↦ hGm a g (hFG a hg))
    (fun ν hν a g hg ↦ hGΛ ν hν a g (hFG a hg)) hV _).trans
    (designGrowth_le_designRate_of_sum_eq_one hw1)

/-- **The rate of the designs in the equality case** [DS26, Proposition 6.18]: if the test
functions are measurable and integrable under the instances of `Λ` and `Ψ^G_w(μ) = Ψ_w(μ)` for
every allocation `w` of the simplex with rational coordinates, then `D* = ⨆ w ∈ Δ, Ψ_w(μ)`. -/
theorem designRate_eq_iSup_weightedKLInf_of_testEnvelope_eq [∀ a, IsProbabilityMeasure (μ a)]
    (hΛ : ∀ ν ∈ Λ, ∀ a, IsProbabilityMeasure (ν a)) (hGm : ∀ a, ∀ g ∈ G a, Measurable g)
    (hGΛ : ∀ ν ∈ Λ, ∀ a, ∀ g ∈ G a, Integrable g (ν a))
    (h : ∀ w ∈ LMLExplore.simplex α, (∀ a, w a ∈ Set.range ((↑) : ℚ → ℝ)) →
      testEnvelope G μ Λ (fun a ↦ (w a).toNNReal) = weightedKLInf μ Λ (fun a ↦ (w a).toNNReal)) :
    designRate μ Λ = ((⨆ w ∈ LMLExplore.simplex α,
      weightedKLInf μ Λ (fun a ↦ (w a).toNNReal) : ℝ≥0∞) : EReal) := by
  refine le_antisymm (designRate_le_iSup_weightedKLInf hΛ) ?_
  have hD0 := designRate_nonneg μ Λ
  rw [← EReal.coe_toENNReal hD0, EReal.coe_ennreal_le_coe_ennreal_iff]
  refine (iSup_weightedKLInf_le_iSup_rat μ Λ).trans (iSup₂_le fun w hw ↦ iSup_le fun hwq ↦ ?_)
  rw [← h w hw hwq, ← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_toENNReal hD0]
  exact le_trans (le_iSup₂_of_le w hw le_rfl) (iSup_testEnvelope_le_designRate hΛ hGm hGΛ)

end Rate

end ProbabilityTheory
