/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.Design.TestEnvelope
public import LMLExplore.Identification.Task.Expert.Basic
import Mathlib.Data.Finsupp.Encodable

/-!
# Experts from countably many test functions

For an identification task, write `D*(θ, ¬i)` for the rate of the designs of the laws of the arms
at the model `θ` against the laws of the arms at the alternatives to the answer `i`. For every arm
`a`, let `G a` be a countable set of measurable real functions on the observations, bounded or
not, the *test functions*, integrable under the laws of the arms at every alternative of every
answer. A *box* `V = testBox F q ε` is given by finite sets `F a ⊆ G a`, centres `q a g` and a
radius `ε` (`ProbabilityTheory.testBox`). At the laws `μ` of the arms at `θ`, against the laws of
the arms at the alternatives to `i`, write `Ψ_w = ⨅ λ ∈ ¬i, ∑ a, w a KL(ν_a(θ), ν_a(λ))` and
`Ψ^G_w ≤ Ψ_w` for its envelope on the boxes around `μ` (`ProbabilityTheory.testEnvelope`).

One sequence of experts, depending on the task and the `G a` only, determines `D*` at every model
`θ` for the answer `i` at which `Ψ^G_w = Ψ_w` for every allocation `w` with rational coordinates
(`LMLExplore.Identification.IdentTask.DeterminesDesignRate`) [EVR26, Note 55, Proposition 8]. Its
experts are those of the boxes with rational centres and radius: for an answer `j`, a design
`n ≠ 0`, a nonempty box `V` and a rational level `c > 0` at most the cost
`⨅ κ ∈ V, ∑ a, n a KL(κ a, λ a)` of `V` against the laws at the alternatives `λ` to `j`, the
logarithm of the e-variable `1/2 + (1/2) e^c 𝟙_A` of the event `A` that the empirical measures of
the rows of the table of `n` satisfy the inequalities of `V`
(`ProbabilityTheory.isEVar_inv_two_add_inv_two_mul_indicator_testBoxEvent`). There are countably
many such boxes, designs and levels.

At such a model, `D* ≤ ⨆ w ∈ Δ, Ψ_w` is the supremum of `Ψ^G_w` over the rational allocations
`w`, hence of the costs `⨅ κ ∈ V, Ψ_w(κ)` of the boxes `V` around `μ`. Each box around `μ`
contains a box around `μ` with rational centres and radius
(`ProbabilityTheory.IsTestBoxAround.exists_rat`). For a rational level `ℓ` below its cost at `w`,
the expert of the design `n_m` proportional to `w` with `m` observations and the level `m ℓ` has
value at least `(m ℓ P(A_m) - log 2) / |n_m|`, which tends to `ℓ`, since `P(A_m) → 1` by the law of
large numbers at `μ`. At such a model, `D* = 1 / T*(θ)` when `i` is the single correct answer of
`θ` (`LMLExplore.Identification.IdentTask.designRate_eq_inv_charTime_of_testEnvelope_eq`).

## Main statements

In the namespace `LMLExplore.Identification`:

* `IdentTask.exists_isExpert_sub_log_two_le_integral`: the expert of a nonempty box and a level at
  most its cost, whose mean is at least `c P(A) - log 2`.
* `IdentTask.exists_isExpert_determinesDesignRate_of_testEnvelope_eq`: one sequence of experts
  determines `D*` at every model `θ` for the answer `i` at which `Ψ^G_w = Ψ_w` for every
  allocation `w` with rational coordinates.

## Implementation notes

The statements and proofs are adapted from `EValuesResearch/Results/DesignTestFunctions.lean` and
`EValuesResearch/Results/DesignTestFunctionsAux.lean` (commit `cb8238f`) in the paper project
`RemyDegenne/evalues_research`, rewritten on the API of LMLExplore. A box of rational centres is
described by finite sets `D a` of test functions of `G a` and a finitely supported function
`r a : G a →₀ ℚ` of centres, so that these descriptions form a countable type. Below `0`, the zero
experts of the levels `c = 0` have the value `0`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 55 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 55, *Classes that are not dominated: attaining the rate and `D*`
  with one procedure*, Proposition 8.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace LMLExplore.Identification.IdentTask

/-! ### Rational descriptions of boxes -/

section Rational

variable {α 𝓨 : Type*} {m𝓨 : MeasurableSpace 𝓨} {G : α → Set (𝓨 → ℝ)}

/-- The test functions of a rational description of a box: the finite sets `D a` of test
functions of `G a`, as finite sets of functions. -/
private def ratTestFun (D : (a : α) → Finset (G a)) (a : α) : Finset (𝓨 → ℝ) :=
  (D a).map (Function.Embedding.subtype _)

/-- The test functions of a rational description of a box are in the `G a`. -/
private lemma ratTestFun_subset (D : (a : α) → Finset (G a)) (a : α) :
    ↑(ratTestFun D a) ⊆ G a := by
  intro g hg
  obtain ⟨g, -, rfl⟩ := Finset.mem_map.1 hg
  exact g.property

/-- The centres of a rational description of a box: the rational centre `r a g` of every test
function `g ∈ G a`, and `0` outside `G a`. -/
private noncomputable def ratCentre (r : (a : α) → G a →₀ ℚ) (a : α) : (𝓨 → ℝ) → ℝ :=
  Function.extend Subtype.val (fun g ↦ (r a g : ℝ)) 0

/-- The centre of a test function of `G a` in a rational description is its rational centre. -/
private lemma ratCentre_coe (r : (a : α) → G a →₀ ℚ) (a : α) (g : G a) :
    ratCentre r a g = r a g :=
  Subtype.val_injective.extend_apply _ _ g

/-- Every box around `μ` whose test functions are in the `G a` contains a box around `μ` of a
rational description. -/
private lemma exists_ratTestFun_ratCentre [Finite α] {F : α → Finset (𝓨 → ℝ)}
    {q : α → (𝓨 → ℝ) → ℝ} {ε : ℝ} {μ : α → Measure 𝓨} (hFG : ∀ a, ↑(F a) ⊆ G a)
    (hV : IsTestBoxAround F q ε μ) :
    ∃ (D : (a : α) → Finset (G a)) (r : (a : α) → G a →₀ ℚ) (δ : ℚ),
      IsTestBoxAround (ratTestFun D) (ratCentre r) δ μ ∧
        testBox (ratTestFun D) (ratCentre r) δ ⊆ testBox F q ε := by
  classical
  obtain ⟨r, δ, hrV, hr⟩ := hV.exists_rat
  -- the test functions of `F a` as a finite set of `G a`, with their rational centres
  set D : (a : α) → Finset (G a) := fun a ↦ (F a).subtype (· ∈ G a)
  set r' : (a : α) → G a →₀ ℚ := fun a ↦ Finsupp.indicator (D a) fun g _ ↦ r a g
  have hD (a : α) : ratTestFun D a = F a := Finset.subtype_map_of_mem fun _ hg ↦ hFG a hg
  have hr' (a : α) {g : 𝓨 → ℝ} (hg : g ∈ F a) : ratCentre r' a g = r a g := by
    rw [ratCentre_coe r' a ⟨g, hFG a hg⟩, Finsupp.indicator_of_mem (Finset.mem_subtype.2 hg)]
  have hbox : testBox (ratTestFun D) (ratCentre r') δ = testBox F (fun a g ↦ r a g) δ := by
    ext κ
    simp only [mem_testBox, hD]
    exact forall_congr' fun a ↦ and_congr_right' <| forall₂_congr fun g hg ↦ by rw [hr' a hg]
  refine ⟨D, r', δ, ⟨hV.isProbabilityMeasure, fun a g hg ↦ ?_, fun a g hg ↦ ?_⟩,
    hbox.subset.trans hr⟩
  · rw [hD] at hg
    exact hV.integrable hg
  · rw [hD] at hg
    rw [hr' a hg]
    exact hrV.abs_sub_lt hg

end Rational

variable {α Θ ℐ 𝓨 : Type*} [Fintype α] {mα : MeasurableSpace α} {m𝓨 : MeasurableSpace 𝓨}
  (task : IdentTask α Θ ℐ 𝓨)

/-! ### The expert of a box -/

/-- **The expert of a box** [EVR26, Note 55, Proposition 8]. Let the box `V = testBox F q ε` be
nonempty, with measurable test functions integrable under the laws of the arms at the alternatives
to `j`, let `n ≠ 0` be a design and `c` a real at most the cost `⨅ κ ∈ V, Ψ_n(κ)` of the box
against these laws. There is an expert `(j, n, g)` whose mean at every model `θ` is at least
`c θ^(n)(A) - log 2`, for the event `A` of the box on the table of `n`. -/
theorem exists_isExpert_sub_log_two_le_integral {j : ℐ} {n : α → ℕ} (hn : n ≠ 0)
    {F : α → Finset (𝓨 → ℝ)} {q : α → (𝓨 → ℝ) → ℝ} {ε : ℝ}
    (hFm : ∀ a, ∀ g ∈ F a, Measurable g)
    (hFi : ∀ θ ∈ task.alt j, ∀ a, ∀ g ∈ F a, Integrable g (task.ν θ a))
    (hne : (testBox F q ε).Nonempty) {c : ℝ}
    (hc : ENNReal.ofReal c ≤ ⨅ κ ∈ testBox F q ε,
      weightedKLInf κ ((fun θ' a ↦ task.ν θ' a) '' task.alt j) fun a ↦ (n a : ℝ≥0)) :
    ∃ g, task.IsExpert j n g ∧ ∀ θ,
      c * (designLaw (fun a ↦ task.ν θ a) n).real (testBoxEvent F q ε n) - Real.log 2 ≤
        ∫ y, g y ∂designLaw (fun a ↦ task.ν θ a) n := by
  -- the logarithm of the e-variable `X = 1/2 + (1/2) e^c 𝟙_A`, between `1/2` and
  -- `1/2 + (1/2) e^c`
  set X : ((Σ a, Fin (n a)) → 𝓨) → ℝ≥0∞ := fun y ↦
    2⁻¹ + 2⁻¹ * (testBoxEvent F q ε n).indicator (fun _ ↦ ENNReal.ofReal (Real.exp c)) y
  have hX0 (y : (Σ a, Fin (n a)) → 𝓨) : 2⁻¹ ≤ X y := le_self_add
  have hXC (y : (Σ a, Fin (n a)) → 𝓨) : X y ≤ 2⁻¹ + 2⁻¹ * ENNReal.ofReal (Real.exp c) :=
    add_le_add_right (mul_le_mul_right (Set.indicator_le_self _ _ y) _) _
  have hC : 2⁻¹ + 2⁻¹ * ENNReal.ofReal (Real.exp c) ≠ ∞ :=
    ENNReal.add_ne_top.2 ⟨by simp, ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top⟩
  have hg := isExpert_toReal_log hn (isEVar_inv_two_add_inv_two_mul_indicator_testBoxEvent
    (task.isProbabilityMeasure_of_mem_image _) hFm (by
      rintro _ ⟨θ, hθ, rfl⟩ a g hg
      exact hFi θ hθ a g hg) hne hc) (by simp) hC hX0 hXC
  refine ⟨_, hg, fun θ ↦ ?_⟩
  -- the mean of `log X` is the expected logarithm of `X`, at least `c P(A) - log 2`
  rw [← EReal.coe_le_coe_iff, ← eintegral_eq_integral (hg.integrable θ)]
  refine (sub_log_two_le_eintegral_log_inv_two_add_inv_two_mul_indicator _
    (measurableSet_testBoxEvent hFm n) c).trans_eq ?_
  congr 1
  funext y
  refine (EReal.coe_toReal (fun h ↦ ((hXC y).trans_lt hC.lt_top).ne (ENNReal.log_eq_top_iff.1 h))
    (fun h ↦ (lt_of_lt_of_le (by simp) (hX0 y)).ne' (ENNReal.log_eq_bot_iff.1 h))).symm

/-- Along the designs `n_m` proportional to weights `x` of sum `1`, with no margin, if `p_m → 1`
and `0 ≤ t < ℓ`, then for every large `m` the design `n_m` is not zero and
`t < (m ℓ p_m - log 2) / |n_m|`. -/
private lemma eventually_ne_zero_and_lt_div {x : α → ℝ≥0} (hx : ∑ a, x a = 1) {p : ℕ → ℝ}
    (hp : Tendsto p atTop (𝓝 1)) {t ℓ : ℝ} (ht : 0 ≤ t) (htℓ : t < ℓ) :
    ∀ᶠ m in atTop, proportionalDesign x 0 m ≠ 0 ∧
      t < (m * ℓ * p m - Real.log 2) / (∑ a, proportionalDesign x 0 m a : ℕ) := by
  set N : ℕ → ℕ := fun m ↦ ∑ a, proportionalDesign x 0 m a
  -- `m ≤ |n_m| ≤ m + K` for the number `K` of arms
  have hN_ge (m : ℕ) : (m : ℝ) ≤ N m := by
    have h := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦ mul_le_proportionalDesign x 0 m a
    rw [← Finset.mul_sum, hx, mul_one] at h
    exact_mod_cast h
  have hN_le (m : ℕ) : (N m : ℝ) ≤ m + Fintype.card α := by
    have h := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦ proportionalDesign_le x 0 m a
    simp only [add_zero, Finset.sum_add_distrib, ← Finset.mul_sum, hx, mul_one, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul] at h
    exact_mod_cast h
  -- `(m ℓ p_m - log 2) / (m + K) → ℓ`
  have hlim : Tendsto (fun m : ℕ ↦ (m * ℓ * p m - Real.log 2) / (m + Fintype.card α)) atTop
      (𝓝 ℓ) := by
    have h : Tendsto (fun m : ℕ ↦ (ℓ * p m - Real.log 2 / m) * (m / (m + Fintype.card α))) atTop
        (𝓝 ((ℓ * 1 - 0) * 1)) :=
      ((hp.const_mul _).sub (tendsto_const_div_atTop_nhds_zero_nat _)).mul
        (tendsto_natCast_div_add_atTop (Fintype.card α : ℝ))
    rw [mul_one, sub_zero, mul_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    have hK : (m : ℝ) + Fintype.card α ≠ 0 := by positivity
    field_simp
  filter_upwards [hlim.eventually (lt_mem_nhds htℓ), eventually_gt_atTop 0] with m hm hm0
  have hNpos : (0 : ℝ) < N m := (Nat.cast_pos.2 hm0).trans_le (hN_ge m)
  refine ⟨fun h ↦ ?_, ?_⟩
  · simp [N, h] at hNpos
  have hnum : 0 ≤ m * ℓ * p m - Real.log 2 :=
    ((div_pos_iff_of_pos_right (by positivity)).1 (ht.trans_lt hm)).le
  exact hm.trans_le (div_le_div_of_nonneg_left hnum hNpos (hN_le m))

/-- Below `D*(θ, ¬i)`, at a model `θ` at which `Ψ^G_w = Ψ_w` for the allocations `w` with rational
coordinates, at the laws `μ` of the arms at `θ` and against the laws of the arms at the
alternatives to `i`: for every real `t ≥ 0` below `D*`, there are an allocation `w`, a rational
description of a box around `μ`, and a rational `ℓ > t` below the cost `⨅ κ ∈ V, Ψ_w(κ)` of that
box `V`. -/
private lemma exists_ratTestFun_lt_iInf_weightedKLInf {θ : Θ} {i : ℐ} {G : α → Set (𝓨 → ℝ)}
    (hθ : ∀ w ∈ LMLExplore.simplex α, (∀ a, w a ∈ Set.range ((↑) : ℚ → ℝ)) →
      testEnvelope G (fun a ↦ task.ν θ a) ((fun θ' a ↦ task.ν θ' a) '' task.alt i)
          (fun a ↦ (w a).toNNReal) =
        weightedKLInf (fun a ↦ task.ν θ a) ((fun θ' a ↦ task.ν θ' a) '' task.alt i)
          (fun a ↦ (w a).toNNReal))
    {t : ℝ} (ht0 : 0 ≤ t)
    (ht : (t : EReal) < designRate (fun a ↦ task.ν θ a) ((fun θ' a ↦ task.ν θ' a) '' task.alt i)) :
    ∃ w ∈ LMLExplore.simplex α, ∃ (D : (a : α) → Finset (G a)) (r : (a : α) → G a →₀ ℚ) (δ : ℚ),
      IsTestBoxAround (ratTestFun D) (ratCentre r) δ (fun a ↦ task.ν θ a) ∧ ∃ ℓ : ℚ, t < ℓ ∧
        ENNReal.ofReal ℓ < ⨅ κ ∈ testBox (ratTestFun D) (ratCentre r) δ,
          weightedKLInf κ ((fun θ' a ↦ task.ν θ' a) '' task.alt i) fun a ↦ (w a).toNNReal := by
  set μ : α → Measure 𝓨 := fun a ↦ task.ν θ a
  set Λ := (fun θ' a ↦ task.ν θ' a) '' task.alt i
  -- `D* ≤ ⨆ w ∈ Δ, Ψ_w(μ) ≤ ⨆ w rational, Ψ_w(μ) = ⨆ w rational, Ψ^G_w(μ)`
  have hD : designRate μ Λ ≤ ((⨆ w ∈ LMLExplore.simplex α,
      ⨆ (_ : ∀ a, w a ∈ Set.range ((↑) : ℚ → ℝ)),
        testEnvelope G μ Λ (fun a ↦ (w a).toNNReal) : ℝ≥0∞) : EReal) := by
    refine (designRate_le_iSup_weightedKLInf (task.isProbabilityMeasure_of_mem_image _)).trans ?_
    refine EReal.coe_ennreal_le_coe_ennreal_iff.2
      ((iSup_weightedKLInf_le_iSup_rat μ Λ).trans_eq ?_)
    exact iSup_congr fun w ↦ iSup_congr fun hw ↦ iSup_congr fun hwq ↦ (hθ w hw hwq).symm
  have htD := ht.trans_le hD
  have htt : (t : EReal) = ((ENNReal.ofReal t : ℝ≥0∞) : EReal) := by
    rw [EReal.coe_ennreal_ofReal, max_eq_left ht0]
  rw [htt, EReal.coe_ennreal_lt_coe_ennreal_iff] at htD
  -- a rational allocation `w` and a box `V` around `μ` whose cost at `w` exceeds `t`
  obtain ⟨w, htD⟩ := lt_iSup_iff.1 htD
  obtain ⟨hw, htD⟩ := lt_iSup_iff.1 htD
  obtain ⟨-, htD⟩ := lt_iSup_iff.1 htD
  obtain ⟨F, q, ε, hFG, hV, htV⟩ := lt_testEnvelope_iff.1 htD
  -- a rational box around `μ` inside `V`, of larger cost, and a rational level in between
  obtain ⟨D, r, δ, hDV, hsub⟩ := exists_ratTestFun_ratCentre hFG hV
  obtain ⟨ℓ, -, htℓ, hℓV⟩ := ENNReal.lt_iff_exists_rat_btwn.1
    (htV.trans_le (biInf_mono hsub : ⨅ κ ∈ testBox F q ε, weightedKLInf κ Λ _ ≤
      ⨅ κ ∈ testBox (ratTestFun D) (ratCentre r) δ, weightedKLInf κ Λ _))
  rw [ENNReal.ofNNReal_toNNReal] at htℓ hℓV
  exact ⟨w, hw, D, r, δ, hDV, ℓ, (ENNReal.ofReal_lt_ofReal_iff'.1 htℓ).1, hℓV⟩

/-- The expert of a rational description of a box: for an answer `j`, a design `n ≠ 0`, a rational
description of a box `V` and a rational level `c`, an expert `(j, n, f)` whose mean at every model
`θ` is at least `c θ^(n)(A) - log 2` when `V` is nonempty and `0 < c` is at most the cost of `V`,
for the event `A` of `V` on the table of `n`, and which is the zero expert when `c = 0`. -/
private lemma exists_isExpert_ratTestFun {G : α → Set (𝓨 → ℝ)}
    (hGm : ∀ a, ∀ g ∈ G a, Measurable g)
    (hGi : ∀ j, ∀ θ ∈ task.alt j, ∀ a, ∀ g ∈ G a, Integrable g (task.ν θ a))
    (j : ℐ) (n : α → ℕ) (hn : n ≠ 0) (D : (a : α) → Finset (G a)) (r : (a : α) → G a →₀ ℚ)
    (δ c : ℚ) : ∃ f, task.IsExpert j n f ∧
      ((testBox (ratTestFun D) (ratCentre r) δ).Nonempty → (0 : ℝ) < c →
        ENNReal.ofReal c ≤ ⨅ κ ∈ testBox (ratTestFun D) (ratCentre r) δ,
          weightedKLInf κ ((fun θ' a ↦ task.ν θ' a) '' task.alt j) (fun a ↦ (n a : ℝ≥0)) →
        ∀ θ, c * (designLaw (fun a ↦ task.ν θ a) n).real
            (testBoxEvent (ratTestFun D) (ratCentre r) δ n) - Real.log 2 ≤
          ∫ y, f y ∂designLaw (fun a ↦ task.ν θ a) n) ∧ (c = 0 → f = 0) := by
  by_cases h : (testBox (ratTestFun D) (ratCentre r) δ).Nonempty ∧ (0 : ℝ) < c ∧
      ENNReal.ofReal c ≤ ⨅ κ ∈ testBox (ratTestFun D) (ratCentre r) δ,
        weightedKLInf κ ((fun θ' a ↦ task.ν θ' a) '' task.alt j) (fun a ↦ (n a : ℝ≥0))
  · obtain ⟨f, hf, hfθ⟩ := task.exists_isExpert_sub_log_two_le_integral hn
      (fun a g hg ↦ hGm a g (ratTestFun_subset D a hg))
      (fun θ hθ a g hg ↦ hGi j θ hθ a g (ratTestFun_subset D a hg)) h.1 h.2.2
    refine ⟨f, hf, fun _ _ _ ↦ hfθ, fun hc ↦ absurd h.2.1 ?_⟩
    simp [hc]
  · exact ⟨0, task.isExpert_zero j hn, fun h1 h2 h3 ↦ absurd ⟨h1, h2, h3⟩ h, fun _ ↦ rfl⟩

/-! ### The experts of the rational boxes -/

/-- **Experts from countably many test functions** [EVR26, Note 55, Proposition 8]. For every arm
`a`, let `G a` be a countable set of measurable real functions on the observations, integrable
under the laws of the arms at every alternative of every answer. Some sequence of experts,
depending on the task and the `G a` only, determines `D*` at every model `θ` for the answer `i`
such that, at the laws of the arms at `θ` and against the laws of the arms at the alternatives to
`i`, the envelope `Ψ^G_w` on the boxes of the test functions is `Ψ_w` for every allocation `w` with
rational coordinates. The test functions need not be bounded. -/
theorem exists_isExpert_determinesDesignRate_of_testEnvelope_eq [Nonempty α] [Countable ℐ]
    [Nonempty ℐ] {G : α → Set (𝓨 → ℝ)} (hGc : ∀ a, (G a).Countable)
    (hGm : ∀ a, ∀ g ∈ G a, Measurable g)
    (hGi : ∀ j, ∀ θ ∈ task.alt j, ∀ a, ∀ g ∈ G a, Integrable g (task.ν θ a)) :
    ∃ (j : ℕ → ℐ) (S : ℕ → α → ℕ) (g : (e : ℕ) → ((Σ a, Fin (S e a)) → 𝓨) → ℝ),
      (∀ e, task.IsExpert (j e) (S e) (g e)) ∧ ∀ θ i,
        (∀ w ∈ LMLExplore.simplex α, (∀ a, w a ∈ Set.range ((↑) : ℚ → ℝ)) →
          testEnvelope G (fun a ↦ task.ν θ a) ((fun θ' a ↦ task.ν θ' a) '' task.alt i)
              (fun a ↦ (w a).toNNReal) =
            weightedKLInf (fun a ↦ task.ν θ a) ((fun θ' a ↦ task.ν θ' a) '' task.alt i)
              (fun a ↦ (w a).toNNReal)) →
        task.DeterminesDesignRate j S g θ i := by
  have : ∀ a, Countable (G a) := fun a ↦ (hGc a).to_subtype
  -- Step 1: the experts of the rational descriptions, with the zero experts of the level `0`
  choose E hE hEbox hEzero using task.exists_isExpert_ratTestFun hGm hGi
  obtain ⟨j, S, g, hg, hrange⟩ := task.exists_isExpert_range_eq_insert (Classical.arbitrary ℐ)
    (fun k : ℐ × {n : α → ℕ // n ≠ 0} × ((a : α) → Finset (G a)) × ((a : α) → G a →₀ ℚ) × ℚ × ℚ ↦
      hE k.1 k.2.1.val k.2.1.property k.2.2.1 k.2.2.2.1 k.2.2.2.2.1 k.2.2.2.2.2)
  refine ⟨j, S, g, hg, fun θ i hθ ↦ (task.determinesDesignRate_iff_forall_lt hg).2 fun t ht ↦ ?_⟩
  -- Step 2: an expert of the family of answer `i` and value above `t` is one of the sequence
  suffices ∃ (n : α → ℕ) (hn : n ≠ 0) (D : (a : α) → Finset (G a)) (r : (a : α) → G a →₀ ℚ)
      (δ c : ℚ), t < task.expertValue n (E i n hn D r δ c) θ by
    obtain ⟨n, hn, D, r, δ, c, hlt⟩ := this
    obtain ⟨e, hje, he⟩ :=
      exists_eq_expertValue_of_range_eq_insert hrange (i, ⟨n, hn⟩, D, r, δ, c)
    refine ⟨e, hje, ?_⟩
    rw [congrFun he θ]
    exact hlt
  rcases lt_or_ge t 0 with ht0 | ht0
  · -- Step 3: below `0`, a zero expert of the answer `i`
    refine ⟨1, one_ne_zero, fun _ ↦ ∅, 0, 0, 0, ?_⟩
    rwa [hEzero i 1 one_ne_zero _ _ _ _ rfl, expertValue_zero]
  set μ : α → Measure 𝓨 := fun a ↦ task.ν θ a
  set Λ := (fun θ' a ↦ task.ν θ' a) '' task.alt i
  -- Step 4: an allocation `w`, a rational box around `μ` and a rational `ℓ ∈ (t, cost)`
  obtain ⟨w, hw, D, r, δ, hDV, ℓ, htℓ, hℓV⟩ :=
    task.exists_ratTestFun_lt_iInf_weightedKLInf hθ ht0 ht
  set x : α → ℝ≥0 := fun a ↦ (w a).toNNReal
  -- Step 5: the expert of the design `n_m` proportional to `w` and the level `m ℓ`, for `m` large
  have hx : ∑ a, x a = 1 := by
    rw [← Real.toNNReal_sum_of_nonneg fun a _ ↦ (LMLExplore.mem_simplex_iff.1 hw).1 a,
      (LMLExplore.mem_simplex_iff.1 hw).2, Real.toNNReal_one]
  have hP : Tendsto (fun m ↦ (designLaw μ (proportionalDesign x 0 m)).real
      (testBoxEvent (ratTestFun D) (ratCentre r) δ (proportionalDesign x 0 m))) atTop (𝓝 1) :=
    (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp
      (tendsto_designLaw_testBoxEvent_proportionalDesign
        (fun a g hg ↦ hGm a g (ratTestFun_subset D a hg)) hDV x 0)
  obtain ⟨m, hm0, hnm, hm⟩ :=
    ((eventually_gt_atTop 0).and (eventually_ne_zero_and_lt_div hx hP ht0 htℓ)).exists
  set n := proportionalDesign x 0 m
  refine ⟨n, hnm, D, r, δ, m * ℓ, hm.trans_le ?_⟩
  have hcost : ENNReal.ofReal ((m * ℓ : ℚ) : ℝ) ≤ ⨅ κ ∈ testBox (ratTestFun D) (ratCentre r) δ,
      weightedKLInf κ Λ (fun a ↦ (n a : ℝ≥0)) := by
    calc ENNReal.ofReal ((m * ℓ : ℚ) : ℝ)
    _ = m * ENNReal.ofReal ℓ := by
      push_cast
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ m * ⨅ κ ∈ testBox (ratTestFun D) (ratCentre r) δ, weightedKLInf κ Λ x :=
      mul_le_mul_right hℓV.le _
    _ ≤ _ := natCast_mul_iInf_weightedKLInf_le_proportionalDesign _ Λ x 0 m
  have hval := hEbox i n hnm D r δ (m * ℓ) ⟨μ, hDV.mem_testBox⟩ (by
    push_cast
    exact mul_pos (Nat.cast_pos.2 hm0) (ht0.trans_lt htℓ)) hcost θ
  rw [expertValue_def]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  push_cast at hval
  exact hval

end LMLExplore.Identification.IdentTask
