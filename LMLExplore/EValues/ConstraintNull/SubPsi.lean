/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.ConstraintNull.Finitary
public import LMLExplore.EValues.SubPsi
public import Mathlib.Topology.ExtendFrom
public import Mathlib.Topology.Instances.EReal.Lemmas
import LMLExplore.Analysis.Convex.Deriv
import LMLExplore.Analysis.Convex.Quasiconvex
import LMLExplore.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The complete class of one-sided sub-ψ nulls

Let `Λ ⊆ [0, ∞)` be a convex set containing `0`, and `ψ : ℝ → ℝ` convex, continuous and
nonnegative on `Λ`, with `ψ 0 = 0`. This is the setting of [LRR26, §4], where `ψ` is a closed
convex function whose effective domain `Λ` is `[0, λ_max)` or `[0, λ_max]`; here `ψ` matters on
`Λ` only, and `Λ = {0}` is allowed. The (one-sided) *sub-ψ null* is the set of probability
measures on the line under which every exponential `x ↦ exp (t x - ψ t)`, `t ∈ Λ`, has mean at
most `1`, that is `polarNull (subPsiBets ψ Λ) ∩ {μ | IsProbabilityMeasure μ}`: the null generated
by the constraints `exp (t x - ψ t) - 1`. Its members are carried by the domain of the convex
conjugate of `ψ`, the points `x` at which `t ↦ t x - ψ t` is bounded above on `Λ`
[LRR26, Lemma 4.1].

The exponentials extend continuously in the parameter to the closure of `Λ` in `EReal`, the
interval from `0` to the supremum of `Λ`: `ProbabilityTheory.subPsiExp ψ Λ l x` is the exponential
at `l ∈ Λ` and, at the right end of `Λ` when it is not in `Λ`, the limit of the exponentials,
which exists because `t ↦ t x - ψ t` is concave. The mixtures `x ↦ ∫ subPsiExp ψ Λ l x ∂π(l)`, for
probability measures `π` on this closure, form a complete class: they are e-variables for the
sub-ψ null, and every e-variable is dominated by one of them at every point of the domain of the
convex conjugate [LRR26, Theorem 4.3 (ii)]. The domination holds for every function, measurable
or not, whose mean is at most `1` under the finitely supported members of the null. The one-sided
`1`-sub-Gaussian case, `ψ t = t ^ 2 / 2` and `Λ = [0, ∞)`, is
`ProbabilityTheory.exists_le_lintegral_exp_of_forall_lintegral_le_one`
(`LMLExplore.EValues.SubGaussian.SequentialCompleteClass`).

## Main definitions

* `ProbabilityTheory.subPsiExp ψ Λ l x`: the exponential `exp (l x - ψ l)` at a parameter `l` of
  the closure of `Λ` in `EReal`, extended by continuity.

## Main statements

* `ProbabilityTheory.subPsiExp_coe`, `ProbabilityTheory.continuousOn_subPsiExp`: the extension is
  the exponential on `Λ` and is continuous in the parameter on the closure of `Λ`.
* `ProbabilityTheory.lintegral_subPsiExp_le_one`: under the members of the null, every
  `subPsiExp ψ Λ l` has mean at most `1`.
* `ProbabilityTheory.isEVar_lintegral_subPsiExp`: the mixtures of the exponentials against
  measures of mass at most `1` are e-variables for the sub-ψ null.
* `ProbabilityTheory.measure_setOf_not_bddAbove_eq_zero`: the members of the null are carried by
  the domain of the convex conjugate of `ψ` [LRR26, Lemma 4.1].
* `ProbabilityTheory.exists_le_lintegral_subPsiExp_of_forall_lintegral_le_one`: every function
  whose mean is at most `1` under the finitely supported members of the null is dominated by a
  mixture of the exponentials on the domain of the convex conjugate.
* `ProbabilityTheory.isEVar_iff_exists_le_lintegral_subPsiExp`: **the complete class**
  [LRR26, Theorem 4.3 (ii)].

## Implementation notes

The proof of the domination follows [EVR26, Note 56, §6], through the finitary complete classes
of `LMLExplore.EValues.ConstraintNull.Finitary`, instead of the Krein–Šmulian argument of
[LRR26]. On the domain of the convex conjugate, the *normalized generators*
`(exp (l x - ψ l) - 1) / (1 - exp (-l - ψ l))`, at the nonzero parameters `l` of the closure of
`Λ`, extended at `l = 0` by `(x - d) / (1 + d)` for the right derivative `d` of `ψ` at `0`, are
continuous in `l`. The constraints are nonnegative multiples of them, the point mass at `-1` is a
uniform Slater point, at which every normalized generator is `-1`, and every point of the domain
is charged by a law with at most two atoms. So every function as above is at most
`1 + ∫ s l x ∂ν(l)` for a finite measure `ν` of the normalized generators `s l`
(`ProbabilityTheory.exists_le_one_add_integral_of_mem_finitaryBets`). As `x → -∞`, the normalized
generator at `l = 0` tends to `-∞` and the others to `-1 / (1 - exp (-l - ψ l))`; by Fatou's lemma,
`ν` gives no mass to `0` and `∫ 1 / (1 - exp (-l - ψ l)) ∂ν(l) ≤ 1`. Then `1 + ∫ s l x ∂ν(l)` is the
mixture of the exponentials against `ν / (1 - exp (-l - ψ l))`, completed into a probability
measure by a mass at `0`, where the exponential is `1`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 56 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 56, *Finitary complete classes for constraint nulls*.
* [LRR26] M. Larsson, A. Ramdas and J. Ruf, *Testing hypotheses generated by constraints*, Math.
  Oper. Res. (2026), arXiv:2504.02974v5.
-/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {ψ : ℝ → ℝ} {Λ : Set ℝ}

/-! ### The exponentials at the closure of the parameters -/

/-- The exponential `x ↦ exp (l x - ψ l)` of the sub-ψ bets at a parameter `l` of the closure of
`Λ` in `EReal`: at `l ∈ Λ` it is the limit of these exponentials at the parameters of `Λ` tending
to `l` (the value at `l` when `ψ` is continuous on `Λ`), and at the right end of `Λ`, when it is
not in `Λ`, it is their limit `lim_{t ↑ λ_max} exp (t x - ψ t)` [LRR26, §4]. -/
noncomputable def subPsiExp (ψ : ℝ → ℝ) (Λ : Set ℝ) (l : EReal) (x : ℝ) : ℝ≥0∞ :=
  extendFrom ((↑) '' Λ) (fun t : EReal ↦ ENNReal.ofReal (Real.exp (t.toReal * x - ψ t.toReal))) l

theorem subPsiExp_def (l : EReal) (x : ℝ) :
    subPsiExp ψ Λ l x =
      extendFrom ((↑) '' Λ) (fun t : EReal ↦ ENNReal.ofReal (Real.exp (t.toReal * x - ψ t.toReal)))
        l :=
  (rfl)

/-- A parameter of `EReal` between two parameters of a convex set `Λ` of the line is in `Λ`. -/
private lemma mem_image_coe_of_le_of_le (hΛ : Convex ℝ Λ) {a b : ℝ} (ha : a ∈ Λ) (hb : b ∈ Λ)
    {u : EReal} (hau : (a : EReal) ≤ u) (hub : u ≤ b) : u ∈ ((↑) '' Λ : Set EReal) := by
  have hu_top : u ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top b) hub
  have hu_bot : u ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot a) hau
  refine ⟨u.toReal, hΛ.ordConnected.out ha hb ⟨?_, ?_⟩, EReal.coe_toReal hu_top hu_bot⟩
  · rwa [← EReal.coe_le_coe_iff, EReal.coe_toReal hu_top hu_bot]
  · rwa [← EReal.coe_le_coe_iff, EReal.coe_toReal hu_top hu_bot]

/-- The closure of a set `Λ ⊆ [0, ∞)` in `EReal` lies in `[0, sup Λ]`. -/
private lemma mem_Icc_of_mem_closure (hΛ0 : Λ ⊆ Ici 0) {l : EReal}
    (hl : l ∈ closure ((↑) '' Λ)) : l ∈ Icc 0 (sSup ((↑) '' Λ)) := by
  have hsub : ((↑) '' Λ : Set EReal) ⊆ Icc 0 (sSup ((↑) '' Λ)) := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨EReal.coe_nonneg.2 (hΛ0 ht), le_sSup ⟨t, ht, rfl⟩⟩
  exact closure_minimal hsub isClosed_Icc hl

/-- For a convex set `Λ ⊆ [0, ∞)` containing `0`, the only point of the closure of `Λ` in `EReal`
that is not in `Λ` is the supremum of `Λ`. -/
private lemma eq_sSup_of_mem_closure (hΛ : Convex ℝ Λ) (h0 : 0 ∈ Λ) (hΛ0 : Λ ⊆ Ici 0) {l : EReal}
    (hl : l ∈ closure ((↑) '' Λ)) (hlΛ : l ∉ ((↑) '' Λ : Set EReal)) :
    l = sSup ((↑) '' Λ) := by
  obtain ⟨hl0, hle⟩ := mem_Icc_of_mem_closure hΛ0 hl
  refine hle.antisymm (not_lt.1 fun hlt ↦ hlΛ ?_)
  obtain ⟨_, ⟨b, hb, rfl⟩, hlb⟩ := lt_sSup_iff.1 hlt
  exact mem_image_coe_of_le_of_le hΛ h0 hb (by simpa using hl0) hlb.le

/-- When the supremum of a set `Λ` containing `0` is not in `Λ`, it is positive. -/
private lemma zero_lt_sSup (h0 : 0 ∈ Λ) (he : sSup ((↑) '' Λ) ∉ ((↑) '' Λ : Set EReal)) :
    (0 : EReal) < sSup ((↑) '' Λ) := by
  have h0Λ : (0 : EReal) ∈ ((↑) '' Λ : Set EReal) := ⟨0, h0, EReal.coe_zero⟩
  exact lt_of_le_of_ne (le_sSup h0Λ) (ne_of_mem_of_not_mem h0Λ he)

/-- The parameters of `EReal` between `0` and the supremum of a convex set `Λ` containing `0` are
in `Λ`. -/
private lemma Ioo_subset_image_coe (hΛ : Convex ℝ Λ) (h0 : 0 ∈ Λ) :
    Ioo 0 (sSup ((↑) '' Λ)) ⊆ ((↑) '' Λ : Set EReal) := fun u hu ↦ by
  obtain ⟨_, ⟨b, hb, rfl⟩, hub⟩ := lt_sSup_iff.1 hu.2
  exact mem_image_coe_of_le_of_le hΛ h0 hb (by simpa using hu.1.le) hub.le

/-- When the supremum of a convex set `Λ` containing `0` is not in `Λ`, the parameters of `Λ`
approach it from the left only. -/
private lemma nhdsWithin_image_coe_sSup (hΛ : Convex ℝ Λ) (h0 : 0 ∈ Λ)
    (he : sSup ((↑) '' Λ) ∉ ((↑) '' Λ : Set EReal)) :
    𝓝[(↑) '' Λ] sSup ((↑) '' Λ : Set EReal) = 𝓝[<] sSup ((↑) '' Λ : Set EReal) := by
  have hsup : ((↑) '' Λ : Set EReal) ⊆ Iio (sSup ((↑) '' Λ)) := fun u hu ↦
    lt_of_le_of_ne (le_sSup hu) (ne_of_mem_of_not_mem hu he)
  refine le_antisymm (nhdsWithin_mono _ hsup) ?_
  rw [← nhdsWithin_Ioo_eq_nhdsLT (zero_lt_sSup h0 he)]
  exact nhdsWithin_mono _ (Ioo_subset_image_coe hΛ h0)

/-- At a parameter of `Λ`, the exponentials at the parameters of `Λ` tend to the exponential at that
parameter. -/
private lemma tendsto_ofReal_exp_coe (hψc : ContinuousOn ψ Λ) (x : ℝ) {t : ℝ} (ht : t ∈ Λ) :
    Tendsto (fun s : EReal ↦ ENNReal.ofReal (Real.exp (s.toReal * x - ψ s.toReal)))
      (𝓝[(↑) '' Λ] (t : EReal)) (𝓝 (ENNReal.ofReal (Real.exp (t * x - ψ t)))) := by
  rw [← EReal.isEmbedding_coe.map_nhdsWithin_eq, tendsto_map'_iff]
  have h : ContinuousWithinAt (fun s : ℝ ↦ ENNReal.ofReal (Real.exp (s * x - ψ s))) Λ t :=
    (ENNReal.continuous_ofReal.comp Real.continuous_exp).continuousAt.comp_continuousWithinAt
      ((continuousWithinAt_id.mul continuousWithinAt_const).sub (hψc t ht))
  simpa [Function.comp_def] using h.tendsto

/-- At the supremum of `Λ`, when it is not in `Λ`, the exponentials at the parameters of `Λ` have a
limit: `t ↦ t x - ψ t` is concave, hence monotone near the right end of `Λ`. -/
private lemma exists_tendsto_ofReal_exp_sSup (hψ : ConvexOn ℝ Λ ψ) (h0 : 0 ∈ Λ)
    (hΛ0 : Λ ⊆ Ici 0) (he : sSup ((↑) '' Λ) ∉ ((↑) '' Λ : Set EReal)) (x : ℝ) :
    ∃ y, Tendsto (fun s : EReal ↦ ENNReal.ofReal (Real.exp (s.toReal * x - ψ s.toReal)))
      (𝓝[(↑) '' Λ] sSup ((↑) '' Λ : Set EReal)) (𝓝 y) := by
  set e := sSup ((↑) '' Λ : Set EReal)
  set F : EReal → ℝ≥0∞ := fun s ↦ ENNReal.ofReal (Real.exp (s.toReal * x - ψ s.toReal))
  rw [nhdsWithin_image_coe_sSup hψ.1 h0 he]
  have h0e : (0 : EReal) < e := zero_lt_sSup h0 he
  have hmem : ∀ u ∈ Ioo (0 : EReal) e, u.toReal ∈ Λ ∧ (u.toReal : EReal) = u := fun u hu ↦ by
    obtain ⟨t, ht, rfl⟩ := Ioo_subset_image_coe hψ.1 h0 hu
    simpa using ht
  -- the monotonicity of `F` near `e` follows from that of `t ↦ t x - ψ t`
  have hF : ∀ {a b : EReal}, a.toReal * x - ψ a.toReal ≤ b.toReal * x - ψ b.toReal →
      F a ≤ F b := fun h ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 h)
  have hg : QuasiconcaveOn ℝ Λ (fun t ↦ t * x - ψ t) :=
    (((LinearMap.mulRight ℝ x).concaveOn hψ.1).sub hψ).quasiconcaveOn
  rcases hg.monotoneOn_or_exists_antitoneOn with hmono | ⟨b, hb, hanti⟩
  · refine ⟨_, MonotoneOn.tendsto_nhdsWithin_Ioo_left (nonempty_Ioo.2 h0e) ?_
      (OrderTop.bddAbove _)⟩
    intro u hu v hv huv
    refine hF (hmono (hmem u hu).1 (hmem v hv).1 ?_)
    rw [← EReal.coe_le_coe_iff, (hmem u hu).2, (hmem v hv).2]
    exact huv
  · have hbΛ : (b : EReal) ∈ ((↑) '' Λ : Set EReal) := ⟨b, hb, rfl⟩
    have hbe : (b : EReal) < e := lt_of_le_of_ne (le_sSup hbΛ) (ne_of_mem_of_not_mem hbΛ he)
    have hb0 : (0 : EReal) ≤ b := EReal.coe_nonneg.2 (hΛ0 hb)
    have hmem' : ∀ u ∈ Ioo (b : EReal) e, u ∈ Ioo (0 : EReal) e ∧ b ≤ u.toReal := fun u hu ↦ by
      have hu0 : u ∈ Ioo (0 : EReal) e := ⟨hb0.trans_lt hu.1, hu.2⟩
      refine ⟨hu0, ?_⟩
      rw [← EReal.coe_le_coe_iff, (hmem u hu0).2]
      exact hu.1.le
    refine ⟨_, AntitoneOn.tendsto_nhdsWithin_Ioo_left (nonempty_Ioo.2 hbe) ?_
      (OrderBot.bddBelow _)⟩
    intro u hu v hv huv
    obtain ⟨hu0, hbu⟩ := hmem' u hu
    obtain ⟨hv0, hbv⟩ := hmem' v hv
    refine hF (hanti ⟨(hmem u hu0).1, hbu⟩ ⟨(hmem v hv0).1, hbv⟩ ?_)
    rw [← EReal.coe_le_coe_iff, (hmem u hu0).2, (hmem v hv0).2]
    exact huv

/-- At every parameter of the closure of `Λ` in `EReal`, the exponentials at the parameters of `Λ`
have a limit. -/
private lemma exists_tendsto_ofReal_exp (hψ : ConvexOn ℝ Λ ψ) (hψc : ContinuousOn ψ Λ)
    (h0 : 0 ∈ Λ) (hΛ0 : Λ ⊆ Ici 0) (x : ℝ) {l : EReal} (hl : l ∈ closure ((↑) '' Λ)) :
    ∃ y, Tendsto (fun s : EReal ↦ ENNReal.ofReal (Real.exp (s.toReal * x - ψ s.toReal)))
      (𝓝[(↑) '' Λ] l) (𝓝 y) := by
  by_cases hlΛ : l ∈ ((↑) '' Λ : Set EReal)
  · obtain ⟨t, ht, rfl⟩ := hlΛ
    exact ⟨_, tendsto_ofReal_exp_coe hψc x ht⟩
  · obtain rfl := eq_sSup_of_mem_closure hψ.1 h0 hΛ0 hl hlΛ
    exact exists_tendsto_ofReal_exp_sSup hψ h0 hΛ0 hlΛ x

/-- At a parameter `t ∈ Λ`, for `ψ` continuous on `Λ`, `subPsiExp ψ Λ t x` is the exponential
`exp (t x - ψ t)`. -/
theorem subPsiExp_coe (hψc : ContinuousOn ψ Λ) {t : ℝ} (ht : t ∈ Λ) (x : ℝ) :
    subPsiExp ψ Λ t x = ENNReal.ofReal (Real.exp (t * x - ψ t)) :=
  extendFrom_eq (subset_closure ⟨t, ht, rfl⟩) (tendsto_ofReal_exp_coe hψc x ht)

/-- At the parameter `0 ∈ Λ`, for `ψ` continuous on `Λ` with `ψ 0 = 0`, `subPsiExp ψ Λ 0 x = 1`. -/
theorem subPsiExp_zero (hψc : ContinuousOn ψ Λ) (h0 : 0 ∈ Λ) (hψ0 : ψ 0 = 0) (x : ℝ) :
    subPsiExp ψ Λ 0 x = 1 := by
  rw [← EReal.coe_zero, subPsiExp_coe hψc h0, hψ0]
  simp

/-- **Continuity in the parameter.** For a convex `ψ`, continuous on a convex set `Λ ⊆ [0, ∞)`
containing `0`, `l ↦ subPsiExp ψ Λ l x` is continuous on the closure of `Λ` in `EReal`, for every
`x`. -/
theorem continuousOn_subPsiExp (hψ : ConvexOn ℝ Λ ψ) (hψc : ContinuousOn ψ Λ) (h0 : 0 ∈ Λ)
    (hΛ0 : Λ ⊆ Ici 0) (x : ℝ) :
    ContinuousOn (fun l ↦ subPsiExp ψ Λ l x) (closure ((↑) '' Λ)) :=
  continuousOn_extendFrom subset_rfl fun _ hl ↦ exists_tendsto_ofReal_exp hψ hψc h0 hΛ0 x hl

/-- The exponentials at the parameters of `Λ` tend to `subPsiExp ψ Λ l x` at every parameter `l`
of the closure of `Λ` in `EReal`. -/
theorem tendsto_subPsiExp (hψ : ConvexOn ℝ Λ ψ) (hψc : ContinuousOn ψ Λ) (h0 : 0 ∈ Λ)
    (hΛ0 : Λ ⊆ Ici 0) (x : ℝ) {l : EReal} (hl : l ∈ closure ((↑) '' Λ)) :
    Tendsto (fun s ↦ subPsiExp ψ Λ s x) (𝓝[(↑) '' Λ] l) (𝓝 (subPsiExp ψ Λ l x)) :=
  ((continuousOn_subPsiExp hψ hψc h0 hΛ0 x) l hl).mono subset_closure

/-- A bound on the exponentials `exp (t x - ψ t)`, `t ∈ Λ`, bounds `subPsiExp ψ Λ l x` at every
parameter `l` of the closure. -/
theorem subPsiExp_le_ofReal_exp (hψ : ConvexOn ℝ Λ ψ) (hψc : ContinuousOn ψ Λ) (h0 : 0 ∈ Λ)
    (hΛ0 : Λ ⊆ Ici 0) {x M : ℝ} (hM : ∀ t ∈ Λ, t * x - ψ t ≤ M) {l : EReal}
    (hl : l ∈ closure ((↑) '' Λ)) : subPsiExp ψ Λ l x ≤ ENNReal.ofReal (Real.exp M) := by
  have := mem_closure_iff_nhdsWithin_neBot.1 hl
  refine le_of_tendsto (tendsto_subPsiExp hψ hψc h0 hΛ0 x hl)
    (eventually_nhdsWithin_of_forall ?_)
  rintro _ ⟨t, ht, rfl⟩
  rw [subPsiExp_coe hψc ht]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hM t ht))

/-- `subPsiExp ψ Λ l x` is monotone in `x`, at every parameter `l` of the closure of `Λ`. -/
theorem subPsiExp_mono (hψ : ConvexOn ℝ Λ ψ) (hψc : ContinuousOn ψ Λ) (h0 : 0 ∈ Λ)
    (hΛ0 : Λ ⊆ Ici 0) {l : EReal} (hl : l ∈ closure ((↑) '' Λ)) {x y : ℝ} (hxy : x ≤ y) :
    subPsiExp ψ Λ l x ≤ subPsiExp ψ Λ l y := by
  have := mem_closure_iff_nhdsWithin_neBot.1 hl
  refine le_of_tendsto_of_tendsto (tendsto_subPsiExp hψ hψc h0 hΛ0 x hl)
    (tendsto_subPsiExp hψ hψc h0 hΛ0 y hl) (eventually_nhdsWithin_of_forall ?_)
  rintro _ ⟨t, ht, rfl⟩
  dsimp only
  rw [subPsiExp_coe hψc ht, subPsiExp_coe hψc ht]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by nlinarith [mem_Ici.1 (hΛ0 ht)]))

/-- At a parameter `l ≥ c` of the closure of `Λ`, for `c ∈ Λ` and `x ≤ 0`, and a nonnegative `ψ`,
`subPsiExp ψ Λ l x ≤ exp (c x)`. -/
theorem subPsiExp_le_ofReal_exp_mul (hψ : ConvexOn ℝ Λ ψ) (hψc : ContinuousOn ψ Λ) (h0 : 0 ∈ Λ)
    (hΛ0 : Λ ⊆ Ici 0) (hψnn : ∀ t ∈ Λ, 0 ≤ ψ t) {l : EReal} (hl : l ∈ closure ((↑) '' Λ))
    {c : ℝ} (hc : c ∈ Λ) (hcl : (c : EReal) ≤ l) {x : ℝ} (hx : x ≤ 0) :
    subPsiExp ψ Λ l x ≤ ENNReal.ofReal (Real.exp (c * x)) := by
  have hbound : ∀ t ∈ Λ, c ≤ t → ENNReal.ofReal (Real.exp (t * x - ψ t)) ≤
      ENNReal.ofReal (Real.exp (c * x)) := fun t ht hct ↦
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by nlinarith [hψnn t ht]))
  rcases hcl.lt_or_eq with hcl | rfl
  · have := mem_closure_iff_nhdsWithin_neBot.1 hl
    refine le_of_tendsto (tendsto_subPsiExp hψ hψc h0 hΛ0 x hl) ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hcl)] with s hs hcs
    obtain ⟨t, ht, rfl⟩ := hs
    rw [subPsiExp_coe hψc ht]
    exact hbound t ht (EReal.coe_lt_coe_iff.1 hcs).le
  · rw [subPsiExp_coe hψc hc]
    exact hbound c hc le_rfl

/-- A sequence of parameters of `Λ` tending to a parameter `l` of the closure, along which the
exponentials tend to `subPsiExp ψ Λ l x` at every `x`. -/
private lemma exists_seq_tendsto_subPsiExp (hψ : ConvexOn ℝ Λ ψ) (hψc : ContinuousOn ψ Λ)
    (h0 : 0 ∈ Λ) (hΛ0 : Λ ⊆ Ici 0) {l : EReal} (hl : l ∈ closure ((↑) '' Λ)) :
    ∃ u : ℕ → ℝ, (∀ n, u n ∈ Λ) ∧ ∀ x,
      Tendsto (fun n ↦ ENNReal.ofReal (Real.exp (u n * x - ψ (u n)))) atTop
        (𝓝 (subPsiExp ψ Λ l x)) := by
  obtain ⟨v, hv, hvl⟩ := mem_closure_iff_seq_limit.1 hl
  choose u hu huv using hv
  refine ⟨u, hu, fun x ↦ ?_⟩
  have hv' : Tendsto v atTop (𝓝[(↑) '' Λ] l) :=
    tendsto_nhdsWithin_iff.2 ⟨hvl, Eventually.of_forall fun n ↦ ⟨u n, hu n, huv n⟩⟩
  refine ((tendsto_subPsiExp hψ hψc h0 hΛ0 x hl).comp hv').congr fun n ↦ ?_
  simp only [Function.comp_apply, ← huv n, subPsiExp_coe hψc (hu n)]

/-- At every parameter `l` of the closure of `Λ`, `x ↦ subPsiExp ψ Λ l x` is measurable. -/
theorem measurable_subPsiExp (hψ : ConvexOn ℝ Λ ψ) (hψc : ContinuousOn ψ Λ) (h0 : 0 ∈ Λ)
    (hΛ0 : Λ ⊆ Ici 0) {l : EReal} (hl : l ∈ closure ((↑) '' Λ)) :
    Measurable (subPsiExp ψ Λ l) := by
  obtain ⟨u, -, hu⟩ := exists_seq_tendsto_subPsiExp hψ hψc h0 hΛ0 hl
  exact measurable_of_tendsto_metrizable (fun n ↦ by fun_prop) (tendsto_pi_nhds.2 hu)

/-- Under a measure with exponential means `∫ exp (t x - ψ t)` at most `1` for `t ∈ Λ`,
`subPsiExp ψ Λ l` has mean at most `1` at every parameter `l` of the closure of `Λ`. -/
theorem lintegral_subPsiExp_le_one (hψ : ConvexOn ℝ Λ ψ) (hψc : ContinuousOn ψ Λ) (h0 : 0 ∈ Λ)
    (hΛ0 : Λ ⊆ Ici 0) {μ : Measure ℝ} (hμ : μ ∈ polarNull (subPsiBets ψ Λ)) {l : EReal}
    (hl : l ∈ closure ((↑) '' Λ)) : ∫⁻ x, subPsiExp ψ Λ l x ∂μ ≤ 1 := by
  obtain ⟨u, huΛ, hu⟩ := exists_seq_tendsto_subPsiExp hψ hψc h0 hΛ0 hl
  -- Fatou's lemma along the parameters `u n`
  calc ∫⁻ x, subPsiExp ψ Λ l x ∂μ
      = ∫⁻ x, liminf (fun n ↦ ENNReal.ofReal (Real.exp (u n * x - ψ (u n)))) atTop ∂μ :=
        lintegral_congr fun x ↦ (hu x).liminf_eq.symm
    _ ≤ liminf (fun n ↦ ∫⁻ x, ENNReal.ofReal (Real.exp (u n * x - ψ (u n))) ∂μ) atTop :=
        lintegral_liminf_le fun n ↦ by fun_prop
    _ ≤ 1 := liminf_le_of_frequently_le' (.of_forall fun n ↦
        lintegral_le_one_of_mem_polarNull hμ (exp_mem_subPsiBets (huΛ n)))

/-- The exponentials are continuous in the parameter, as functions on the closure of `Λ`. -/
private lemma continuous_subPsiExp_subtype (hψ : ConvexOn ℝ Λ ψ) (hψc : ContinuousOn ψ Λ)
    (h0 : 0 ∈ Λ) (hΛ0 : Λ ⊆ Ici 0) (x : ℝ) :
    Continuous fun l : closure ((↑) '' Λ : Set EReal) ↦ subPsiExp ψ Λ l x :=
  (continuousOn_subPsiExp hψ hψc h0 hΛ0 x).comp_continuous continuous_subtypeVal
    fun l ↦ l.property

/-- The joint measurability of the exponentials on the closure of `Λ`. -/
private lemma measurable_subPsiExp_uncurry (hψ : ConvexOn ℝ Λ ψ) (hψc : ContinuousOn ψ Λ)
    (h0 : 0 ∈ Λ) (hΛ0 : Λ ⊆ Ici 0) :
    Measurable fun p : closure ((↑) '' Λ : Set EReal) × ℝ ↦ subPsiExp ψ Λ p.1 p.2 :=
  measurable_uncurry_of_continuous_of_measurable (u := fun (l : closure ((↑) '' Λ : Set EReal))
      (x : ℝ) ↦ subPsiExp ψ Λ l x) (continuous_subPsiExp_subtype hψ hψc h0 hΛ0)
    fun l ↦ measurable_subPsiExp hψ hψc h0 hΛ0 l.property

/-- The weights `1 / (1 - exp (-l - ψ l))` are measurable on the closure of `Λ`. -/
private lemma measurable_weight (hψ : ConvexOn ℝ Λ ψ) (hψc : ContinuousOn ψ Λ) (h0 : 0 ∈ Λ)
    (hΛ0 : Λ ⊆ Ici 0) :
    Measurable fun l : closure ((↑) '' Λ : Set EReal) ↦ 1 / (1 - (subPsiExp ψ Λ l (-1)).toReal) :=
  measurable_const.div (measurable_const.sub
    (continuous_subPsiExp_subtype hψ hψc h0 hΛ0 (-1)).measurable.ennreal_toReal)

/-- A mixture against a measure carried by the closure of `Λ` is a mixture against a measure on
the closure. -/
private lemma lintegral_subPsiExp_eq_lintegral_comap {π : Measure EReal}
    (hπΛ : π (closure ((↑) '' Λ))ᶜ = 0) (x : ℝ) :
    ∫⁻ l, subPsiExp ψ Λ l x ∂π =
      ∫⁻ l : closure ((↑) '' Λ : Set EReal), subPsiExp ψ Λ l x ∂(π.comap (↑)) := by
  have hC : MeasurableSet (closure ((↑) '' Λ : Set EReal)) := isClosed_closure.measurableSet
  have hπ : (π.comap ((↑) : closure ((↑) '' Λ : Set EReal) → EReal)).map (↑) = π := by
    rw [map_comap_subtypeVal hC, Measure.restrict_eq_self_of_ae_mem
      (measure_eq_zero_iff_ae_notMem.1 hπΛ |>.mono fun _ h ↦ not_not.1 h)]
  conv_lhs => rw [← hπ]
  exact (MeasurableEmbedding.subtypeVal hC).lintegral_map _

/-- **Mixtures of the exponentials are e-variables**, one direction of [LRR26, Theorem 4.3 (ii)].
For a convex `ψ` with `ψ 0 = 0`, continuous on a convex set `Λ ⊆ [0, ∞)` containing `0`, and a
measure `π` of mass at most `1` carried by the closure of `Λ` in `EReal`, the mixture
`x ↦ ∫ subPsiExp ψ Λ l x ∂π(l)` is an e-variable for the sub-ψ null. -/
theorem isEVar_lintegral_subPsiExp (hψ : ConvexOn ℝ Λ ψ) (hψc : ContinuousOn ψ Λ) (h0 : 0 ∈ Λ)
    (hΛ0 : Λ ⊆ Ici 0) {π : Measure EReal} (hπ : π univ ≤ 1)
    (hπΛ : π (closure ((↑) '' Λ))ᶜ = 0) :
    IsEVar (fun x ↦ ∫⁻ l, subPsiExp ψ Λ l x ∂π)
      (polarNull (subPsiBets ψ Λ) ∩ {μ | IsProbabilityMeasure μ}) := by
  set C := closure ((↑) '' Λ : Set EReal)
  have hC : MeasurableSet C := isClosed_closure.measurableSet
  have hm := measurable_subPsiExp_uncurry hψ hψc h0 hΛ0
  have hπC : π.comap ((↑) : C → EReal) univ ≤ 1 := by
    rw [comap_subtypeVal_apply hC, image_univ, Subtype.range_coe]
    exact (measure_mono (subset_univ _)).trans hπ
  have : IsFiniteMeasure (π.comap ((↑) : C → EReal)) := ⟨hπC.trans_lt ENNReal.one_lt_top⟩
  simp_rw [lintegral_subPsiExp_eq_lintegral_comap hπΛ]
  refine ⟨hm.lintegral_prod_left', fun μ ⟨hμ, hμ1⟩ ↦ ?_⟩
  rw [mem_ofPred_eq] at hμ1
  rw [lintegral_lintegral_swap (f := fun x (l : C) ↦ subPsiExp ψ Λ l x)
    (hm.comp measurable_swap).aemeasurable]
  calc ∫⁻ l : C, ∫⁻ x, subPsiExp ψ Λ l x ∂μ ∂(π.comap (↑))
      ≤ ∫⁻ _ : C, 1 ∂(π.comap (↑)) :=
        lintegral_mono fun l ↦ lintegral_subPsiExp_le_one hψ hψc h0 hΛ0 hμ l.property
    _ ≤ 1 := by rwa [lintegral_one]

/-- **Chernoff's bound.** Under a measure with exponential means `∫ exp (t x - ψ t)` at most `1`
for `t ∈ Λ ⊆ [0, ∞)`, the half-line to the right of a point `y` at which `t ↦ t y - ψ t` is not
bounded above on `Λ` has measure `0`. -/
private lemma measure_Ici_eq_zero (hΛ0 : Λ ⊆ Ici 0) {μ : Measure ℝ}
    (hμ : μ ∈ polarNull (subPsiBets ψ Λ)) {y : ℝ} (hy : ¬ BddAbove ((fun t ↦ t * y - ψ t) '' Λ)) :
    μ (Ici y) = 0 := by
  have hlim : Tendsto (fun M : ℝ ↦ ENNReal.ofReal (Real.exp (-M))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal Real.tendsto_exp_neg_atTop_nhds_zero
  -- the measure is at most `exp (-M)` for every `M`
  refine le_antisymm (ge_of_tendsto' hlim fun M ↦ ?_) zero_le
  obtain ⟨_, ⟨t, ht, rfl⟩, hMt⟩ := not_bddAbove_iff.1 hy M
  have ht0 : 0 ≤ t := hΛ0 ht
  calc μ (Ici y) = ∫⁻ _ in Ici y, 1 ∂μ := (setLIntegral_one _).symm
    _ ≤ ∫⁻ x in Ici y, ENNReal.ofReal (Real.exp (t * x - ψ t)) *
        ENNReal.ofReal (Real.exp (ψ t - t * y)) ∂μ := by
      refine setLIntegral_mono (by fun_prop) fun x hx ↦ ?_
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      exact ENNReal.one_le_ofReal.2 (Real.one_le_exp (by nlinarith [mem_Ici.1 hx]))
    _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (t * x - ψ t)) *
        ENNReal.ofReal (Real.exp (ψ t - t * y)) ∂μ := setLIntegral_le_lintegral _ _
    _ = (∫⁻ x, ENNReal.ofReal (Real.exp (t * x - ψ t)) ∂μ) *
        ENNReal.ofReal (Real.exp (ψ t - t * y)) := lintegral_mul_const _ (by fun_prop)
    _ ≤ 1 * ENNReal.ofReal (Real.exp (ψ t - t * y)) :=
      mul_le_mul_left (lintegral_le_one_of_mem_polarNull hμ (exp_mem_subPsiBets ht)) _
    _ ≤ ENNReal.ofReal (Real.exp (-M)) := by
      rw [one_mul]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith))

/-- **Sub-ψ laws are carried by the domain of the convex conjugate of `ψ`** [LRR26, Lemma 4.1].
For `Λ ⊆ [0, ∞)` and `ψ ≥ 0` on `Λ`, a measure under which every exponential `exp (t x - ψ t)`,
`t ∈ Λ`, has mean at most `1` gives no mass to the points `x` at which `t ↦ t x - ψ t` is not
bounded above on `Λ`. -/
theorem measure_setOf_not_bddAbove_eq_zero (hΛ0 : Λ ⊆ Ici 0) (hψnn : ∀ t ∈ Λ, 0 ≤ ψ t)
    {μ : Measure ℝ} (hμ : μ ∈ polarNull (subPsiBets ψ Λ)) :
    μ {x | ¬ BddAbove ((fun t ↦ t * x - ψ t) '' Λ)} = 0 := by
  set N := {x : ℝ | ¬ BddAbove ((fun t ↦ t * x - ψ t) '' Λ)}
  have hIci : ∀ y ∈ N, μ (Ici y) = 0 := fun y hy ↦ measure_Ici_eq_zero hΛ0 hμ hy
  -- `N` is an upper set of positive numbers
  have hup : ∀ x ∈ N, ∀ y, x ≤ y → y ∈ N := fun x hx y hxy ⟨M, hM⟩ ↦ hx ⟨M, by
    rintro _ ⟨t, ht, rfl⟩
    exact le_trans (by nlinarith [mem_Ici.1 (hΛ0 ht)]) (hM ⟨t, ht, rfl⟩)⟩
  have hpos : ∀ x ∈ N, 0 < x := fun x hx ↦ not_le.1 fun hx0 ↦ hx ⟨0, by
    rintro _ ⟨t, ht, rfl⟩
    nlinarith [mem_Ici.1 (hΛ0 ht), hψnn t ht]⟩
  rcases N.eq_empty_or_nonempty with hN | hN
  · rw [hN, measure_empty]
  -- `N` is covered by its infimum and the half-lines `[c + 1 / (n + 1), ∞)`
  set c := sInf N
  have hbdd : BddBelow N := ⟨0, fun x hx ↦ (hpos x hx).le⟩
  have hcover : N ⊆ (N ∩ {c}) ∪ ⋃ n : ℕ, Ici (c + 1 / (n + 1)) := by
    intro y hy
    rcases (csInf_le hbdd hy).lt_or_eq with hcy | hcy
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hcy)
      exact Or.inr (mem_iUnion.2 ⟨n, by rw [mem_Ici]; linarith⟩)
    · exact Or.inl ⟨hy, hcy.symm⟩
  refine measure_mono_null hcover (measure_union_null ?_ (measure_iUnion_null fun n ↦ ?_))
  · by_cases hc : c ∈ N
    · exact measure_mono_null (fun y hy ↦ by rw [mem_Ici, hy.2]) (hIci c hc)
    · refine measure_mono_null (fun y hy ↦ hc ?_) measure_empty
      rw [← mem_singleton_iff.1 hy.2]
      exact hy.1
  · have hn : c < c + 1 / (n + 1) := by have := Nat.one_div_pos_of_nat (α := ℝ) (n := n); linarith
    obtain ⟨z, hz, hzc⟩ := exists_lt_of_csInf_lt hN hn
    exact hIci _ (hup z hz _ hzc.le)

/-! ### The finitary setting -/

variable (ψ Λ) in
/-- The sample space of the sub-ψ null: the points `x` at which `t ↦ t x - ψ t` is bounded above
on `Λ`, the domain of the convex conjugate of `ψ`. -/
private def sampleSpace : Set ℝ := {x | BddAbove ((fun t ↦ t * x - ψ t) '' Λ)}

private lemma mem_sampleSpace_of_nonpos (hΛ0 : Λ ⊆ Ici 0) (hψnn : ∀ t ∈ Λ, 0 ≤ ψ t) {x : ℝ}
    (hx : x ≤ 0) : x ∈ sampleSpace ψ Λ :=
  ⟨0, by
    rintro _ ⟨t, ht, rfl⟩
    nlinarith [mem_Ici.1 (hΛ0 ht), hψnn t ht]⟩

private lemma exists_le_of_mem_sampleSpace {x : ℝ} (hx : x ∈ sampleSpace ψ Λ) :
    ∃ M, ∀ t ∈ Λ, t * x - ψ t ≤ M := by
  obtain ⟨M, hM⟩ := hx
  exact ⟨M, fun t ht ↦ hM ⟨t, ht, rfl⟩⟩

variable (ψ Λ) in
/-- The constraints `exp (t x - ψ t) - 1`, `t ∈ Λ`, on the sample space. -/
private noncomputable def generators : Set (sampleSpace ψ Λ → ℝ) :=
  range fun t : Λ ↦ fun x : sampleSpace ψ Λ ↦ Real.exp (t * x - ψ t) - 1

/-- A function whose mean is at most `1` under the finitely supported members of the sub-ψ null
is, on the sample space, a finitary bet of the constraints. -/
private lemma mem_finitaryBets_generators {f : ℝ → ℝ≥0∞}
    (hf : ∀ μ ∈ polarNull (subPsiBets ψ Λ) ∩ {μ | IsProbabilityMeasure μ},
      (∃ s : Finset ℝ, μ (↑s)ᶜ = 0) → ∫⁻ x, f x ∂μ ≤ 1) :
    (fun x : sampleSpace ψ Λ ↦ f x) ∈ finitaryBets (generators ψ Λ) := by
  refine mem_finitaryBets_iff.2 fun q hq ↦ ?_
  obtain ⟨hq0, hq1, hqG⟩ := mem_finSuppConstraintLaws_iff.1 hq
  simp only [Finsupp.sum] at hq1 ⊢
  set μ : Measure ℝ := ∑ x ∈ q.support, ENNReal.ofReal (q x) • Measure.dirac (x : ℝ) with hμ
  have hint (e : ℝ → ℝ≥0∞) : ∫⁻ y, e y ∂μ = ∑ x ∈ q.support, ENNReal.ofReal (q x) * e x := by
    rw [hμ, lintegral_finsetSum_measure]
    simp [lintegral_smul_measure, lintegral_dirac]
  have hsum (u : sampleSpace ψ Λ → ℝ) (hu : ∀ x, 0 ≤ u x) :
      ∑ x ∈ q.support, ENNReal.ofReal (q x) * ENNReal.ofReal (u x) =
        ENNReal.ofReal (∑ x ∈ q.support, q x * u x) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun x _ ↦ mul_nonneg (hq0 x) (hu x)]
    exact Finset.sum_congr rfl fun x _ ↦ (ENNReal.ofReal_mul (hq0 x)).symm
  have hmem : μ ∈ polarNull (subPsiBets ψ Λ) ∩ {μ | IsProbabilityMeasure μ} := by
    refine ⟨mem_polarNull_iff.2 fun e he ↦ ?_, ⟨?_⟩⟩
    · obtain ⟨t, ht, rfl⟩ := mem_subPsiBets_iff.1 he
      have hg := hqG _ ⟨⟨t, ht⟩, rfl⟩
      simp only [Finsupp.sum] at hg
      rw [hint, hsum (fun x : sampleSpace ψ Λ ↦ Real.exp (t * x - ψ t)) fun _ ↦ (Real.exp_pos _).le,
        ENNReal.ofReal_le_one]
      have : ∑ x ∈ q.support, q x * Real.exp (t * x - ψ t) =
          ∑ x ∈ q.support, q x * (Real.exp (t * x - ψ t) - 1) + ∑ x ∈ q.support, q x := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ ↦ by ring
      linarith
    · rw [← lintegral_one, hint]
      simpa [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hq0 x] using hq1
  have hfin : μ (↑(q.support.image Subtype.val))ᶜ = 0 := by
    rw [← lintegral_indicator_one (Finset.measurableSet _).compl, hint]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [indicator_of_notMem (by
      rw [mem_compl_iff, not_not]
      exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ hx)), mul_zero]
  have := hf μ hmem ⟨_, hfin⟩
  rwa [hint] at this

/-- **A two-point law with exponential means at most `1`.** For `c > 0`, a mass `p` at a point
`x` with `t x - ψ t ≤ M` on `Λ ⊆ [0, ∞)`, with `p exp M ≤ 1 / 2` and `p exp (c x) ≤ 1 / 2`, and
the mass `1 - p` at a point `z < 0` with `exp (c z) = 1 / 2` give exponential means at most `1`,
for a nonnegative `ψ`. -/
private lemma exp_two_point_le_one (hΛ0 : Λ ⊆ Ici 0) (hψnn : ∀ t ∈ Λ, 0 ≤ ψ t) {c x z M p : ℝ}
    (hc0 : 0 < c) (hM : ∀ t ∈ Λ, t * x - ψ t ≤ M) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hpM : p * Real.exp M ≤ 1 / 2) (hpc : p * Real.exp (c * x) ≤ 1 / 2) (hz0 : z < 0)
    (hcz : Real.exp (c * z) = 1 / 2) {t : ℝ} (ht : t ∈ Λ) :
    p * Real.exp (t * x - ψ t) + (1 - p) * Real.exp (t * z - ψ t) ≤ 1 := by
  have ht0 : 0 ≤ t := hΛ0 ht
  have hψt := hψnn t ht
  rcases le_total c t with hct | htc
  · have e1 : p * Real.exp (t * x - ψ t) ≤ p * Real.exp M :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (hM t ht)) hp0
    have e2 : (1 - p) * Real.exp (t * z - ψ t) ≤ 1 * Real.exp (c * z) :=
      mul_le_mul (by linarith) (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le zero_le_one
    linarith
  · -- for `t ≤ c`, the exponentials are convex in `t`
    set θ := t / c
    have hθ0 : 0 ≤ θ := div_nonneg ht0 hc0.le
    have hθ1 : θ ≤ 1 := div_le_one_of_le₀ htc hc0.le
    have hconv : ∀ b : ℝ, Real.exp (t * b) ≤ θ * Real.exp (c * b) + (1 - θ) := fun b ↦ by
      have h := convexOn_exp.2 (mem_univ (c * b)) (mem_univ 0) hθ0 (by linarith : 0 ≤ 1 - θ)
        (by ring)
      simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at h
      have hθc : θ * (c * b) = t * b := by rw [← mul_assoc, div_mul_cancel₀ t hc0.ne']
      rwa [hθc] at h
    have e1 : p * Real.exp (t * x - ψ t) ≤ p * (θ * Real.exp (c * x) + (1 - θ)) :=
      mul_le_mul_of_nonneg_left ((Real.exp_le_exp.2 (by linarith)).trans (hconv x)) hp0
    have e2 : (1 - p) * Real.exp (t * z - ψ t) ≤ (1 - p) * (θ * Real.exp (c * z) + (1 - θ)) :=
      mul_le_mul_of_nonneg_left ((Real.exp_le_exp.2 (by linarith)).trans (hconv z))
        (by linarith)
    rw [hcz] at e2
    nlinarith

/-- **Every point of the sample space is charged** by a finitely supported law of the constraints,
as in the proof of [LRR26, Lemma 4.6]. -/
private lemma exists_mem_finSuppConstraintLaws_pos (hΛ0 : Λ ⊆ Ici 0) (hψnn : ∀ t ∈ Λ, 0 ≤ ψ t)
    {c : ℝ} (hc0 : 0 < c) (x : sampleSpace ψ Λ) :
    ∃ q ∈ finSuppConstraintLaws (generators ψ Λ), 0 < q x := by
  classical
  -- the point mass at `x ≤ 0`, and at `x > 0` a small mass at `x` with the rest far to the left
  by_cases hx : (x : ℝ) ≤ 0
  · obtain ⟨q, hq, hqx, -⟩ := exists_mem_finSuppConstraintLaws_of_sum (G := generators ψ Λ)
      (A := {x}) (w := fun _ ↦ 1) (fun _ _ ↦ zero_le_one) (by simp) (by
        rintro _ ⟨t, rfl⟩
        simp only [Finset.sum_singleton, one_mul, sub_nonpos, Real.exp_le_one_iff]
        nlinarith [mem_Ici.1 (hΛ0 t.property), hψnn t t.property])
    exact ⟨q, hq, by rw [hqx x (Finset.mem_singleton_self x)]; exact one_pos⟩
  push Not at hx
  obtain ⟨M, hM⟩ := exists_le_of_mem_sampleSpace x.property
  -- a mass `p` at `x` and `1 - p` at a point `z < 0` with `exp (c z) = 1 / 2`
  set m := min (Real.exp (-M)) (Real.exp (-(c * x)))
  set p : ℝ := m / 2 with hp
  have hm0 : 0 < m := lt_min (Real.exp_pos _) (Real.exp_pos _)
  have hp0 : 0 < p := by positivity
  have hp1 : p ≤ 1 / 2 := by
    have : m ≤ 1 := (min_le_right _ _).trans (Real.exp_le_one_iff.2 (by nlinarith))
    linarith
  have hpM : p * Real.exp M ≤ 1 / 2 := by
    have : m * Real.exp M ≤ 1 := by
      calc m * Real.exp M ≤ Real.exp (-M) * Real.exp M :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [hp]
    linarith
  have hpc : p * Real.exp (c * x) ≤ 1 / 2 := by
    have : m * Real.exp (c * x) ≤ 1 := by
      calc m * Real.exp (c * x) ≤ Real.exp (-(c * x)) * Real.exp (c * x) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [hp]
    linarith
  set z : ℝ := -(Real.log 2 / c) with hz
  have hz0 : z < 0 := neg_neg_of_pos (div_pos (Real.log_pos one_lt_two) hc0)
  have hcz : Real.exp (c * z) = 1 / 2 := by
    simp [hz, mul_div_cancel₀ _ hc0.ne', Real.exp_neg, Real.exp_log two_pos]
  set z' : sampleSpace ψ Λ := ⟨z, mem_sampleSpace_of_nonpos hΛ0 hψnn hz0.le⟩
  have hxz : x ≠ z' := fun h ↦ by
    have : (x : ℝ) = z := congrArg Subtype.val h
    linarith
  obtain ⟨q, hq, hqx, -⟩ := exists_mem_finSuppConstraintLaws_of_sum (G := generators ψ Λ)
    (A := {x, z'}) (w := fun y ↦ if y = x then p else 1 - p)
    (fun y _ ↦ by split_ifs <;> linarith) (by rw [Finset.sum_pair hxz]; simp [hxz.symm]) (by
      rintro _ ⟨⟨t, ht⟩, rfl⟩
      rw [Finset.sum_pair hxz]
      simp only [↓reduceIte, hxz.symm]
      linarith [exp_two_point_le_one hΛ0 hψnn hc0 hM hp0.le (by linarith) hpM hpc hz0 hcz ht])
  exact ⟨q, hq, by rw [hqx x (by simp)]; simpa using hp0⟩

/-! ### The normalized generators -/

/-- The right derivative of `ψ` at `0`: the slopes `ψ t / t` tend to some `d ≥ 0` as `t → 0⁺`. -/
private lemma exists_tendsto_div (hψ : ConvexOn ℝ Λ ψ) (h0 : 0 ∈ Λ) (hψ0 : ψ 0 = 0)
    (hψnn : ∀ t ∈ Λ, 0 ≤ ψ t) {c : ℝ} (hc : c ∈ Λ) (hc0 : 0 < c) :
    ∃ d, 0 ≤ d ∧ Tendsto (fun t ↦ ψ t / t) (𝓝[>] 0) (𝓝 d) := by
  have hsub : Ico 0 c ⊆ Λ := fun t ht ↦ hψ.1.ordConnected.out h0 hc (Ico_subset_Icc_self ht)
  have hslope : ∀ t, slope ψ 0 t = ψ t / t := fun t ↦ by
    rw [slope_def_field, hψ0, sub_zero, sub_zero]
  have hbdd : BddBelow (slope ψ 0 '' Ioo 0 c) := ⟨0, by
    rintro _ ⟨t, ht, rfl⟩
    rw [hslope]
    exact div_nonneg (hψnn t (hsub (Ioo_subset_Ico_self ht))) ht.1.le⟩
  have h := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl 0)).1
    (hψ.hasDerivWithinAt_sInf_slope_of_bddBelow hc0 hsub hbdd)
  have hfun : slope ψ 0 = fun t ↦ ψ t / t := funext hslope
  rw [hfun] at h
  refine ⟨_, ge_of_tendsto h ?_, h⟩
  filter_upwards [Ioo_mem_nhdsGT hc0] with t ht
  exact div_nonneg (hψnn t (hsub (Ioo_subset_Ico_self ht))) ht.1.le

/-- The normalized generators near `0`: if `ψ t / t → d`, then
`(exp (t x - ψ t) - 1) / (1 - exp (-t - ψ t)) → (x - d) / (1 + d)` as `t → 0⁺`. -/
private lemma tendsto_normalized_zero {d : ℝ} (hd : Tendsto (fun t ↦ ψ t / t) (𝓝[>] 0) (𝓝 d))
    (hd1 : 1 + d ≠ 0) (x : ℝ) :
    Tendsto (fun t ↦ (Real.exp (t * x - ψ t) - 1) / (1 - Real.exp (t * (-1) - ψ t))) (𝓝[>] 0)
      (𝓝 ((x - d) / (1 + d))) := by
  have hl : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono _ fun t ht ↦ ne_of_gt ht
  have hne : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ≠ 0 := eventually_nhdsWithin_of_forall fun t ht ↦ ne_of_gt ht
  have hexp (y : ℝ) : Tendsto (fun t ↦ (Real.exp (t * y - ψ t) - 1) / t) (𝓝[>] 0)
      (𝓝 (y - d)) := by
    refine Real.tendsto_exp_sub_one_div_of_tendsto_div hl ((tendsto_const_nhds.sub hd).congr' ?_)
    filter_upwards [hne] with t ht
    field_simp
  have h := (hexp x).div (hexp (-1)).neg (by rw [neg_sub, sub_neg_eq_add, add_comm]; exact hd1)
  rw [neg_sub, sub_neg_eq_add, add_comm d] at h
  refine h.congr' ?_
  filter_upwards [hne] with t ht
  have : (1 - Real.exp (t * (-1) - ψ t)) = -(Real.exp (t * (-1) - ψ t) - 1) := by ring
  rw [Pi.div_apply, this, ← neg_div, div_div_div_cancel_right₀ ht]

variable (ψ Λ) in
/-- The normalized generators `(exp (l x - ψ l) - 1) / (1 - exp (-l - ψ l))` at the parameters
`l ≠ 0` of the closure of `Λ`, extended at `l = 0` by `(x - d) / (1 + d)`, for the right derivative
`d` of `ψ` at `0` [EVR26, Note 56, §6], with the point `z = -1`. -/
private noncomputable def normExp (d : ℝ) (l : EReal) (x : ℝ) : ℝ :=
  if l = 0 then (x - d) / (1 + d)
  else ((subPsiExp ψ Λ l x).toReal - 1) / (1 - (subPsiExp ψ Λ l (-1)).toReal)

private lemma normExp_zero (d : ℝ) (x : ℝ) : normExp ψ Λ d 0 x = (x - d) / (1 + d) := by
  simp [normExp]

private lemma normExp_of_ne_zero (d : ℝ) {l : EReal} (hl : l ≠ 0) (x : ℝ) :
    normExp ψ Λ d l x =
      ((subPsiExp ψ Λ l x).toReal - 1) / (1 - (subPsiExp ψ Λ l (-1)).toReal) := by
  simp [normExp, hl]

/-- A nonzero parameter of the closure of `Λ` is at least some positive parameter of `Λ`. -/
private lemma exists_pos_le_of_mem_closure (hψ : ConvexOn ℝ Λ ψ) (h0 : 0 ∈ Λ) (hΛ0 : Λ ⊆ Ici 0)
    {c : ℝ} (hc : c ∈ Λ) (hc0 : 0 < c) {l : EReal} (hl : l ∈ closure ((↑) '' Λ)) (hl0 : l ≠ 0) :
    ∃ b ∈ Λ, 0 < b ∧ (b : EReal) ≤ l := by
  by_cases hlΛ : l ∈ ((↑) '' Λ : Set EReal)
  · obtain ⟨b, hb, rfl⟩ := hlΛ
    exact ⟨b, hb, lt_of_le_of_ne (hΛ0 hb) (fun h ↦ hl0 (by rw [← h, EReal.coe_zero])), le_rfl⟩
  · rw [eq_sSup_of_mem_closure hψ.1 h0 hΛ0 hl hlΛ]
    exact ⟨c, hc, hc0, le_sSup ⟨c, hc, rfl⟩⟩

/-- At a nonzero parameter of the closure, `exp (-l - ψ l) < 1`. -/
private lemma toReal_subPsiExp_neg_one_lt_one (hψ : ConvexOn ℝ Λ ψ) (hψc : ContinuousOn ψ Λ)
    (h0 : 0 ∈ Λ) (hΛ0 : Λ ⊆ Ici 0) (hψnn : ∀ t ∈ Λ, 0 ≤ ψ t) {c : ℝ} (hc : c ∈ Λ)
    (hc0 : 0 < c) {l : EReal} (hl : l ∈ closure ((↑) '' Λ)) (hl0 : l ≠ 0) :
    (subPsiExp ψ Λ l (-1)).toReal < 1 := by
  obtain ⟨b, hb, hb0, hbl⟩ := exists_pos_le_of_mem_closure hψ h0 hΛ0 hc hc0 hl hl0
  have h := subPsiExp_le_ofReal_exp_mul hψ hψc h0 hΛ0 hψnn hl hb hbl (by norm_num : (-1 : ℝ) ≤ 0)
  calc (subPsiExp ψ Λ l (-1)).toReal ≤ Real.exp (b * -1) :=
        ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le h
    _ < 1 := Real.exp_lt_one_iff.2 (by linarith)

/-- The normalized generators are `-1` at the point `-1`. -/
private lemma normExp_neg_one (hψ : ConvexOn ℝ Λ ψ) (hψc : ContinuousOn ψ Λ) (h0 : 0 ∈ Λ)
    (hΛ0 : Λ ⊆ Ici 0) (hψnn : ∀ t ∈ Λ, 0 ≤ ψ t) {c : ℝ} (hc : c ∈ Λ) (hc0 : 0 < c) {d : ℝ}
    (hd : 0 ≤ d) {l : EReal} (hl : l ∈ closure ((↑) '' Λ)) : normExp ψ Λ d l (-1) = -1 := by
  by_cases hl0 : l = 0
  · rw [hl0, normExp_zero, ← neg_add', neg_div, div_self (by linarith)]
  · have h := toReal_subPsiExp_neg_one_lt_one hψ hψc h0 hΛ0 hψnn hc hc0 hl hl0
    rw [normExp_of_ne_zero d hl0, ← neg_sub, neg_div, div_self (by linarith)]

/-- At the points of the sample space, the exponentials are finite on the closure of `Λ`. -/
private lemma subPsiExp_ne_top (hψ : ConvexOn ℝ Λ ψ) (hψc : ContinuousOn ψ Λ) (h0 : 0 ∈ Λ)
    (hΛ0 : Λ ⊆ Ici 0) {x : ℝ} (hx : x ∈ sampleSpace ψ Λ) {l : EReal}
    (hl : l ∈ closure ((↑) '' Λ)) : subPsiExp ψ Λ l x ≠ ⊤ := by
  obtain ⟨M, hM⟩ := exists_le_of_mem_sampleSpace hx
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (subPsiExp_le_ofReal_exp hψ hψc h0 hΛ0 hM hl)

/-- At a parameter `l` of the closure and a point `x ≤ 0`, `exp (l x - ψ l) ≤ 1`. -/
private lemma toReal_subPsiExp_le_one (hψ : ConvexOn ℝ Λ ψ) (hψc : ContinuousOn ψ Λ)
    (h0 : 0 ∈ Λ) (hΛ0 : Λ ⊆ Ici 0) (hψnn : ∀ t ∈ Λ, 0 ≤ ψ t) {x : ℝ} (hx : x ≤ 0) {l : EReal}
    (hl : l ∈ closure ((↑) '' Λ)) : (subPsiExp ψ Λ l x).toReal ≤ 1 := by
  have := subPsiExp_le_ofReal_exp hψ hψc h0 hΛ0 (x := x) (M := 0) (fun t ht ↦ by
    nlinarith [mem_Ici.1 (hΛ0 ht), hψnn t ht]) hl
  rw [Real.exp_zero, ENNReal.ofReal_one] at this
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)

/-- The normalized generators are continuous in the parameter on the closure of `Λ`, at every point
of the sample space. -/
private lemma continuousOn_normExp (hψ : ConvexOn ℝ Λ ψ) (hψc : ContinuousOn ψ Λ) (h0 : 0 ∈ Λ)
    (hΛ0 : Λ ⊆ Ici 0) (hψnn : ∀ t ∈ Λ, 0 ≤ ψ t) {c : ℝ} (hc : c ∈ Λ) (hc0 : 0 < c) {d : ℝ}
    (hd0 : 0 ≤ d) (hd : Tendsto (fun t ↦ ψ t / t) (𝓝[>] 0) (𝓝 d)) {x : ℝ}
    (hx : x ∈ sampleSpace ψ Λ) :
    ContinuousOn (fun l ↦ normExp ψ Λ d l x) (closure ((↑) '' Λ)) := by
  intro l hl
  by_cases hl0 : l = 0
  · subst hl0
    rw [← continuousWithinAt_sdiff_self]
    -- near `0`, the points of the closure of `Λ` other than `0` are positive parameters of `Λ`
    have hle : 𝓝[closure ((↑) '' Λ) \ {0}] (0 : EReal) ≤ map (↑) (𝓝[>] (0 : ℝ)) := by
      rw [EReal.isEmbedding_coe.map_nhdsWithin_eq, EReal.image_coe_Ioi, EReal.coe_zero,
        nhdsWithin_Ioo_eq_nhdsGT EReal.zero_lt_top]
      exact nhdsWithin_mono _ fun l hl ↦
        lt_of_le_of_ne (mem_Icc_of_mem_closure hΛ0 hl.1).1 (Ne.symm hl.2)
    refine Tendsto.mono_left ?_ hle
    rw [tendsto_map'_iff]
    simp only [Function.comp_def, normExp_zero]
    refine (tendsto_normalized_zero hd (by linarith) x).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hc0] with t ht
    have htΛ : t ∈ Λ := hψ.1.ordConnected.out h0 hc (Ioo_subset_Icc_self ht)
    simp only [normExp_of_ne_zero d (by exact_mod_cast ht.1.ne' : (t : EReal) ≠ 0),
      subPsiExp_coe hψc htΛ, ENNReal.toReal_ofReal, Real.exp_nonneg]
  · -- away from `0`, the normalized generators are a quotient of continuous functions
    have hfin := subPsiExp_ne_top hψ hψc h0 hΛ0 hx hl
    have hfin' := subPsiExp_ne_top hψ hψc h0 hΛ0
      (mem_sampleSpace_of_nonpos hΛ0 hψnn (by norm_num : (-1 : ℝ) ≤ 0)) hl
    have hden := toReal_subPsiExp_neg_one_lt_one hψ hψc h0 hΛ0 hψnn hc hc0 hl hl0
    have h1 : ContinuousWithinAt (fun l ↦ (subPsiExp ψ Λ l x).toReal) (closure ((↑) '' Λ)) l :=
      ContinuousAt.comp_continuousWithinAt (f := fun l ↦ subPsiExp ψ Λ l x)
        (ENNReal.continuousAt_toReal hfin) (continuousOn_subPsiExp hψ hψc h0 hΛ0 x l hl)
    have h2 : ContinuousWithinAt (fun l ↦ (subPsiExp ψ Λ l (-1)).toReal)
        (closure ((↑) '' Λ)) l :=
      ContinuousAt.comp_continuousWithinAt (f := fun l ↦ subPsiExp ψ Λ l (-1))
        (ENNReal.continuousAt_toReal hfin') (continuousOn_subPsiExp hψ hψc h0 hΛ0 (-1) l hl)
    have hcont : ContinuousWithinAt (fun l ↦ ((subPsiExp ψ Λ l x).toReal - 1) /
        (1 - (subPsiExp ψ Λ l (-1)).toReal)) (closure ((↑) '' Λ)) l :=
      (h1.sub continuousWithinAt_const).div (continuousWithinAt_const.sub h2) (by linarith)
    refine hcont.congr_of_eventuallyEq ?_ (normExp_of_ne_zero d hl0 x)
    filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hl0)] with l' hl'
    exact normExp_of_ne_zero d hl' x

/-- The normalized generators are continuous on the closure of `Λ`, as functions on the subtype, at
every point of the sample space. -/
private lemma continuous_normExp (hψ : ConvexOn ℝ Λ ψ) (hψc : ContinuousOn ψ Λ) (h0 : 0 ∈ Λ)
    (hΛ0 : Λ ⊆ Ici 0) (hψnn : ∀ t ∈ Λ, 0 ≤ ψ t) {c : ℝ} (hc : c ∈ Λ) (hc0 : 0 < c) {d : ℝ}
    (hd0 : 0 ≤ d) (hd : Tendsto (fun t ↦ ψ t / t) (𝓝[>] 0) (𝓝 d)) {x : ℝ}
    (hx : x ∈ sampleSpace ψ Λ) :
    Continuous fun l : closure ((↑) '' Λ : Set EReal) ↦ normExp ψ Λ d l x :=
  (continuousOn_normExp hψ hψc h0 hΛ0 hψnn hc hc0 hd0 hd hx).comp_continuous
    continuous_subtypeVal fun l ↦ l.property

/-- Every constraint `exp (t x - ψ t) - 1` is a nonnegative multiple of a normalized generator. -/
private lemma exists_smul_normExp (hψ : ConvexOn ℝ Λ ψ) (hψc : ContinuousOn ψ Λ) (h0 : 0 ∈ Λ)
    (hΛ0 : Λ ⊆ Ici 0) (hψ0 : ψ 0 = 0) (hψnn : ∀ t ∈ Λ, 0 ≤ ψ t) {c : ℝ} (hc : c ∈ Λ)
    (hc0 : 0 < c) (d : ℝ) :
    ∀ g ∈ generators ψ Λ, ∃ (b : ℝ≥0) (l : closure ((↑) '' Λ : Set EReal)),
      g = b • fun x : sampleSpace ψ Λ ↦ normExp ψ Λ d l x := by
  rintro _ ⟨⟨t, ht⟩, rfl⟩
  rcases (hΛ0 ht).eq_or_lt with ht0 | ht0
  · subst ht0
    refine ⟨0, ⟨0, subset_closure ⟨0, h0, EReal.coe_zero⟩⟩, funext fun x ↦ ?_⟩
    simp [hψ0]
  · have hw := toReal_subPsiExp_neg_one_lt_one hψ hψc h0 hΛ0 hψnn hc hc0
      (subset_closure ⟨t, ht, rfl⟩) (by exact_mod_cast ht0.ne')
    have hw' : 0 < 1 - (subPsiExp ψ Λ t (-1)).toReal := by linarith
    refine ⟨(1 - (subPsiExp ψ Λ t (-1)).toReal).toNNReal, ⟨t, subset_closure ⟨t, ht, rfl⟩⟩,
      funext fun x ↦ ?_⟩
    simp only [Pi.smul_apply, NNReal.smul_def, Real.coe_toNNReal _ hw'.le, smul_eq_mul]
    rw [normExp_of_ne_zero d (by simpa using ht0.ne'), mul_div_cancel₀ _ hw'.ne',
      subPsiExp_coe hψc ht, ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- At the points `-n`, as `n → ∞`, the normalized generators tend to `-∞` at `l = 0` and to
`-1 / (1 - exp (-l - ψ l))` at the other parameters `l` of the closure of `Λ`. -/
private lemma tendsto_ofReal_neg_normExp (hψ : ConvexOn ℝ Λ ψ) (hψc : ContinuousOn ψ Λ)
    (h0 : 0 ∈ Λ) (hΛ0 : Λ ⊆ Ici 0) (hψnn : ∀ t ∈ Λ, 0 ≤ ψ t) {c : ℝ} (hc : c ∈ Λ) (hc0 : 0 < c)
    {d : ℝ} (hd0 : 0 ≤ d) {l : EReal} (hl : l ∈ closure ((↑) '' Λ)) :
    Tendsto (fun n : ℕ ↦ ENNReal.ofReal (-normExp ψ Λ d l (-n))) atTop
      (𝓝 (if l = 0 then ⊤ else ENNReal.ofReal (1 / (1 - (subPsiExp ψ Λ l (-1)).toReal)))) := by
  by_cases hl0 : l = 0
  · simp only [hl0, ite_true, normExp_zero]
    refine ENNReal.tendsto_ofReal_atTop.comp ?_
    have : Tendsto (fun n : ℕ ↦ ((n : ℝ) + d) / (1 + d)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_div_const (by linarith)
    refine this.congr fun n ↦ ?_
    ring
  · obtain ⟨b, hb, hb0, hbl⟩ := exists_pos_le_of_mem_closure hψ h0 hΛ0 hc hc0 hl hl0
    have hexp : Tendsto (fun n : ℕ ↦ Real.exp (b * -n)) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      simp_rw [mul_neg]
      exact tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hb0)
    have h1 : Tendsto (fun n : ℕ ↦ (subPsiExp ψ Λ l (-n)).toReal) atTop (𝓝 0) :=
      squeeze_zero (fun n ↦ ENNReal.toReal_nonneg) (fun n ↦ ENNReal.toReal_le_of_le_ofReal
        (Real.exp_pos _).le (subPsiExp_le_ofReal_exp_mul hψ hψc h0 hΛ0 hψnn hl hb hbl
          (by simp))) hexp
    have h2 := ((h1.sub_const 1).div_const (1 - (subPsiExp ψ Λ l (-1)).toReal)).neg
    rw [zero_sub, neg_div, neg_neg] at h2
    simp only [hl0, ite_false, normExp_of_ne_zero d hl0]
    exact ENNReal.tendsto_ofReal h2

/-- **No mass at `0`.** A finite measure `ν` on the closure of `Λ` under which the normalized
generators at the points `-n` have integrals at least `-1` gives no mass to `0`, and
`∫ 1 / (1 - exp (-l - ψ l)) ∂ν(l) ≤ 1`. -/
private lemma measure_eq_zero_and_lintegral_le_one (hψ : ConvexOn ℝ Λ ψ) (hψc : ContinuousOn ψ Λ)
    (h0 : 0 ∈ Λ) (hΛ0 : Λ ⊆ Ici 0) (hψnn : ∀ t ∈ Λ, 0 ≤ ψ t) {c : ℝ} (hc : c ∈ Λ) (hc0 : 0 < c)
    {d : ℝ} (hd0 : 0 ≤ d) (hd : Tendsto (fun t ↦ ψ t / t) (𝓝[>] 0) (𝓝 d))
    {ν : Measure (closure ((↑) '' Λ : Set EReal))} [IsFiniteMeasure ν]
    (hν : ∀ n : ℕ, -1 ≤ ∫ l, normExp ψ Λ d l (-n) ∂ν) :
    ν {l | (l : EReal) = 0} = 0 ∧
      ∫⁻ l, ENNReal.ofReal (1 / (1 - (subPsiExp ψ Λ l (-1)).toReal)) ∂ν ≤ 1 := by
  have : CompactSpace (closure ((↑) '' Λ : Set EReal)) :=
    isCompact_iff_compactSpace.1 isClosed_closure.isCompact
  have hX (n : ℕ) : (-(n : ℝ)) ∈ sampleSpace ψ Λ :=
    mem_sampleSpace_of_nonpos hΛ0 hψnn (by simp)
  have hcont (n : ℕ) := continuous_normExp hψ hψc h0 hΛ0 hψnn hc hc0 hd0 hd (hX n)
  -- the normalized generators are nonpositive at the points `-n`
  have hneg (n : ℕ) (l : closure ((↑) '' Λ : Set EReal)) : normExp ψ Λ d l (-n) ≤ 0 := by
    by_cases hl0 : (l : EReal) = 0
    · rw [hl0, normExp_zero]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith [n.cast_nonneg (α := ℝ)]) (by linarith)
    · rw [normExp_of_ne_zero d hl0]
      have h1 := toReal_subPsiExp_le_one hψ hψc h0 hΛ0 hψnn (x := -n) (by simp) l.property
      have h2 := toReal_subPsiExp_neg_one_lt_one hψ hψc h0 hΛ0 hψnn hc hc0 l.property hl0
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  set v : ℕ → closure ((↑) '' Λ : Set EReal) → ℝ≥0∞ := fun n l ↦
    ENNReal.ofReal (-normExp ψ Λ d l (-n))
  set L : closure ((↑) '' Λ : Set EReal) → ℝ≥0∞ := fun l ↦ if (l : EReal) = 0 then ⊤
    else ENNReal.ofReal (1 / (1 - (subPsiExp ψ Λ l (-1)).toReal))
  have hv (n : ℕ) : ∫⁻ l, v n l ∂ν ≤ 1 := by
    have hint := integrableOn_univ.1
      ((hcont n).continuousOn.integrableOn_compact (μ := ν) isCompact_univ)
    have h := ofReal_integral_eq_lintegral_ofReal
      (f := fun l : closure ((↑) '' Λ : Set EReal) ↦ -normExp ψ Λ d l (-n)) hint.neg
      (ae_of_all _ fun l ↦ neg_nonneg.2 (hneg n l))
    rw [← h, integral_neg, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith [hν n])
  -- the integrands tend to `L`, infinite at `0`
  have hlim (l : closure ((↑) '' Λ : Set EReal)) : Tendsto (fun n ↦ v n l) atTop (𝓝 (L l)) :=
    tendsto_ofReal_neg_normExp hψ hψc h0 hΛ0 hψnn hc hc0 hd0 l.property
  have hL : ∫⁻ l, L l ∂ν ≤ 1 :=
    calc ∫⁻ l, L l ∂ν = ∫⁻ l, liminf (fun n ↦ v n l) atTop ∂ν :=
          lintegral_congr fun l ↦ (hlim l).liminf_eq.symm
      _ ≤ liminf (fun n ↦ ∫⁻ l, v n l ∂ν) atTop :=
          lintegral_liminf_le fun n ↦ (hcont n).neg.measurable.ennreal_ofReal
      _ ≤ 1 := liminf_le_of_frequently_le' (.of_forall hv)
  have hS : MeasurableSet {l : closure ((↑) '' Λ : Set EReal) | (l : EReal) = 0} :=
    (isClosed_singleton.preimage continuous_subtypeVal).measurableSet
  refine ⟨?_, (lintegral_mono fun l ↦ ?_).trans hL⟩
  · by_contra hpos
    have hset : ∫⁻ l in {l : closure ((↑) '' Λ : Set EReal) | (l : EReal) = 0}, L l ∂ν = ⊤ := by
      rw [setLIntegral_congr_fun (g := fun _ ↦ ⊤) hS (fun l hl ↦ by
        rw [mem_ofPred_eq] at hl
        simp [L, hl]),
        setLIntegral_const, ENNReal.top_mul hpos]
    have := (setLIntegral_le_lintegral {l : closure ((↑) '' Λ : Set EReal) | (l : EReal) = 0}
      L).trans hL
    rw [hset] at this
    exact absurd this (by simp)
  · simp only [L]
    split_ifs <;> simp

/-- **From the normalized generators to a mixture.** For a finite measure `ν` on the closure of
`Λ` with no mass at `0` and `∫ 1 / w ∂ν ≤ 1`, where `w l = 1 - exp (-l - ψ l)`, at every point
`x` of the sample space, `1 + ∫ normExp d l x ∂ν(l)` is at most
`∫ exp (l x - ψ l) / w l ∂ν(l) + (1 - ∫ 1 / w ∂ν)`. -/
private lemma ofReal_one_add_integral_normExp_le (hψ : ConvexOn ℝ Λ ψ) (hψc : ContinuousOn ψ Λ)
    (h0 : 0 ∈ Λ) (hΛ0 : Λ ⊆ Ici 0) (hψnn : ∀ t ∈ Λ, 0 ≤ ψ t) {c : ℝ} (hc : c ∈ Λ) (hc0 : 0 < c)
    {d : ℝ} (hd0 : 0 ≤ d) (hd : Tendsto (fun t ↦ ψ t / t) (𝓝[>] 0) (𝓝 d))
    {ν : Measure (closure ((↑) '' Λ : Set EReal))} [IsFiniteMeasure ν]
    (hν0 : ν {l | (l : EReal) = 0} = 0)
    (hνw : ∫⁻ l, ENNReal.ofReal (1 / (1 - (subPsiExp ψ Λ l (-1)).toReal)) ∂ν ≤ 1) {x : ℝ}
    (hx : x ∈ sampleSpace ψ Λ) :
    ENNReal.ofReal (1 + ∫ l, normExp ψ Λ d l x ∂ν) ≤
      ∫⁻ l, subPsiExp ψ Λ l x * ENNReal.ofReal (1 / (1 - (subPsiExp ψ Λ l (-1)).toReal)) ∂ν +
        (1 - ∫⁻ l, ENNReal.ofReal (1 / (1 - (subPsiExp ψ Λ l (-1)).toReal)) ∂ν) := by
  have : CompactSpace (closure ((↑) '' Λ : Set EReal)) :=
    isCompact_iff_compactSpace.1 isClosed_closure.isCompact
  set W : closure ((↑) '' Λ : Set EReal) → ℝ := fun l ↦ 1 / (1 - (subPsiExp ψ Λ l (-1)).toReal)
  have hW0 (l : closure ((↑) '' Λ : Set EReal)) : 0 ≤ W l := by
    have := toReal_subPsiExp_le_one hψ hψc h0 hΛ0 hψnn (x := -1) (by norm_num) l.property
    exact div_nonneg zero_le_one (by linarith)
  have hWint : Integrable W ν := by
    refine ⟨(measurable_weight hψ hψc h0 hΛ0).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hW0)]
    exact hνw.trans_lt ENNReal.one_lt_top
  have hSint : Integrable (fun l : closure ((↑) '' Λ : Set EReal) ↦ normExp ψ Λ d l x) ν :=
    integrableOn_univ.1 ((continuous_normExp hψ hψc h0 hΛ0 hψnn hc hc0 hd0 hd hx).continuousOn
      |>.integrableOn_compact isCompact_univ)
  -- off `0`, the normalized generator is `(exp (l x - ψ l) - 1) / w l`
  have hae : ∀ᵐ (l : closure ((↑) '' Λ : Set EReal)) ∂ν,
      normExp ψ Λ d l x = (subPsiExp ψ Λ l x).toReal * W l - W l := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hν0] with l hl
    rw [normExp_of_ne_zero d hl]
    ring
  have hhW : Integrable
      (fun l : closure ((↑) '' Λ : Set EReal) ↦ (subPsiExp ψ Λ l x).toReal * W l) ν :=
    (hSint.add hWint).congr (hae.mono fun l hl ↦ by simp only [Pi.add_apply, hl]; ring)
  have hI : ENNReal.ofReal (∫ l, W l ∂ν) = ∫⁻ l, ENNReal.ofReal (W l) ∂ν :=
    ofReal_integral_eq_lintegral_ofReal hWint (ae_of_all _ hW0)
  have hhI : ENNReal.ofReal (∫ l, (subPsiExp ψ Λ l x).toReal * W l ∂ν) =
      ∫⁻ l, subPsiExp ψ Λ l x * ENNReal.ofReal (W l) ∂ν := by
    rw [ofReal_integral_eq_lintegral_ofReal hhW
      (ae_of_all _ fun l ↦ mul_nonneg ENNReal.toReal_nonneg (hW0 l))]
    refine lintegral_congr fun l ↦ ?_
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (subPsiExp_ne_top hψ hψc h0 hΛ0 hx l.property)]
  calc ENNReal.ofReal (1 + ∫ l, normExp ψ Λ d l x ∂ν)
      = ENNReal.ofReal ((1 - ∫ l, W l ∂ν) + ∫ l, (subPsiExp ψ Λ l x).toReal * W l ∂ν) := by
        rw [integral_congr_ae hae, integral_sub hhW hWint]
        ring_nf
    _ ≤ ENNReal.ofReal (1 - ∫ l, W l ∂ν) +
        ENNReal.ofReal (∫ l, (subPsiExp ψ Λ l x).toReal * W l ∂ν) := ENNReal.ofReal_add_le
    _ = _ := by
        rw [ENNReal.ofReal_sub _ (integral_nonneg hW0), ENNReal.ofReal_one, hI, hhI, add_comm]

/-! ### The complete class -/

/-- **Mixtures of the exponentials dominate every finitary bet**: the other direction of
[LRR26, Theorem 4.3 (ii)], in the finitary form of [EVR26, Note 56, §6]. Let `Λ ⊆ [0, ∞)` be
convex with `0 ∈ Λ`, and `ψ` convex, continuous and nonnegative on `Λ` with `ψ 0 = 0`. Every
function `f : ℝ → ℝ≥0∞`, measurable or not, whose mean is at most `1` under every finitely
supported member of the sub-ψ null is dominated, at every point `x` at which `t ↦ t x - ψ t` is
bounded above on `Λ`, by a mixture `∫ subPsiExp ψ Λ l x ∂π(l)` of the exponentials, for a
probability measure `π` carried by the closure of `Λ` in `EReal`. -/
theorem exists_le_lintegral_subPsiExp_of_forall_lintegral_le_one (hψ : ConvexOn ℝ Λ ψ)
    (hψc : ContinuousOn ψ Λ) (h0 : 0 ∈ Λ) (hΛ0 : Λ ⊆ Ici 0) (hψ0 : ψ 0 = 0)
    (hψnn : ∀ t ∈ Λ, 0 ≤ ψ t) {f : ℝ → ℝ≥0∞}
    (hf : ∀ μ ∈ polarNull (subPsiBets ψ Λ) ∩ {μ | IsProbabilityMeasure μ},
      (∃ s : Finset ℝ, μ (↑s)ᶜ = 0) → ∫⁻ x, f x ∂μ ≤ 1) :
    ∃ π : Measure EReal, IsProbabilityMeasure π ∧ π (closure ((↑) '' Λ))ᶜ = 0 ∧
      ∀ x, BddAbove ((fun t ↦ t * x - ψ t) '' Λ) → f x ≤ ∫⁻ l, subPsiExp ψ Λ l x ∂π := by
  classical
  have hC : MeasurableSet (closure ((↑) '' Λ : Set EReal)) := isClosed_closure.measurableSet
  have h0C : (0 : EReal) ∈ closure ((↑) '' Λ) := subset_closure ⟨0, h0, EReal.coe_zero⟩
  -- Step 0: if `Λ = {0}`, every such `f` is at most `1`, the exponential at `0`
  rcases (Λ ∩ Ioi 0).eq_empty_or_nonempty with hΛ | ⟨c, hc, hc0⟩
  · refine ⟨Measure.dirac 0, inferInstance, by simp [Measure.dirac_apply' _ hC.compl, h0C],
      fun x _ ↦ ?_⟩
    rw [lintegral_dirac, subPsiExp_zero hψc h0 hψ0]
    have hmem : Measure.dirac x ∈ polarNull (subPsiBets ψ Λ) ∩ {μ | IsProbabilityMeasure μ} := by
      refine ⟨mem_polarNull_iff.2 fun e he ↦ ?_, inferInstance⟩
      obtain ⟨t, ht, rfl⟩ := mem_subPsiBets_iff.1 he
      have ht0 : t = 0 := le_antisymm (not_lt.1 fun h ↦ hΛ.subset ⟨ht, h⟩) (hΛ0 ht)
      simp [ht0, hψ0]
    simpa [lintegral_dirac] using hf _ hmem ⟨{x}, by simp⟩
  -- Step 1: the right derivative `d` of `ψ` at `0`
  obtain ⟨d, hd0, hd⟩ := exists_tendsto_div hψ h0 hψ0 hψnn hc hc0
  -- Step 2: domination by `1 + ∫ normExp d l x ∂ν(l)` [EVR26, Note 56, Theorem 4 (i)]
  have : CompactSpace (closure ((↑) '' Λ : Set EReal)) :=
    isCompact_iff_compactSpace.1 isClosed_closure.isCompact
  have hm1 : (-1 : ℝ) ∈ sampleSpace ψ Λ := mem_sampleSpace_of_nonpos hΛ0 hψnn (by norm_num)
  obtain ⟨ν, hνfin, -, hνlow, hνf⟩ := exists_le_one_add_integral_of_mem_finitaryBets
    (G := generators ψ Λ) (T := closure ((↑) '' Λ : Set EReal))
    (s := fun l x ↦ normExp ψ Λ d l x)
    (fun x ↦ exists_mem_finSuppConstraintLaws_pos hΛ0 hψnn one_pos x)
    (fun x ↦ continuous_normExp hψ hψc h0 hΛ0 hψnn hc hc0 hd0 hd x.property)
    (exists_smul_normExp hψ hψc h0 hΛ0 hψ0 hψnn hc hc0 d)
    (p := Finsupp.single ⟨-1, hm1⟩ 1)
    (fun x ↦ by rw [Finsupp.single_apply]; split_ifs <;> norm_num)
    (Finsupp.sum_single_index rfl)
    (fun l ↦ by
      rw [Finsupp.sum_single_index (zero_mul _), one_mul,
        normExp_neg_one hψ hψc h0 hΛ0 hψnn hc hc0 hd0 l.property])
    (mem_finitaryBets_generators hf)
  -- Step 3: `ν` has no mass at `0`, and its normalized mass is at most `1`
  obtain ⟨hν0, hνw⟩ := measure_eq_zero_and_lintegral_le_one hψ hψc h0 hΛ0 hψnn hc hc0 hd0 hd
    (ν := ν) fun n ↦ hνlow ⟨-n, mem_sampleSpace_of_nonpos hΛ0 hψnn (by simp)⟩
  -- Step 4: the mixing measure `ν / w` completed by a mass at `0`
  set I := ∫⁻ l, ENNReal.ofReal (1 / (1 - (subPsiExp ψ Λ l (-1)).toReal)) ∂ν
  set πT : Measure (closure ((↑) '' Λ : Set EReal)) :=
    ν.withDensity (fun l ↦ ENNReal.ofReal (1 / (1 - (subPsiExp ψ Λ l (-1)).toReal))) +
      (1 - I) • Measure.dirac ⟨0, h0C⟩
  have hπT : IsProbabilityMeasure πT := ⟨by
    simp only [πT, add_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact add_tsub_cancel_of_le hνw⟩
  refine ⟨πT.map (↑), inferInstance, ?_, fun x hx ↦ ?_⟩
  · rw [Measure.map_apply measurable_subtypeVal hC.compl]
    simp
  rw [(MeasurableEmbedding.subtypeVal hC).lintegral_map]
  refine (hνf ⟨x, hx⟩).trans ((ofReal_one_add_integral_normExp_le hψ hψc h0 hΛ0 hψnn hc hc0 hd0 hd
    hν0 hνw hx).trans (le_of_eq ?_))
  simp only [πT, I, lintegral_add_measure, lintegral_withDensity_eq_lintegral_mul _
    (measurable_weight hψ hψc h0 hΛ0).ennreal_ofReal
    (continuous_subPsiExp_subtype hψ hψc h0 hΛ0 x).measurable, lintegral_smul_measure,
    lintegral_dirac, subPsiExp_zero hψc h0 hψ0, smul_eq_mul, mul_one, Pi.mul_apply,
    mul_comm (ENNReal.ofReal _)]

/-- **Every e-variable of the sub-ψ null is dominated by a mixture of the exponentials**, the
other direction of [LRR26, Theorem 4.3 (ii)]. Under the hypotheses of
`exists_le_lintegral_subPsiExp_of_forall_lintegral_le_one`, every e-variable is dominated, at every
point `x` at which `t ↦ t x - ψ t` is bounded above on `Λ`, by `∫ subPsiExp ψ Λ l x ∂π(l)` for a
probability measure `π` carried by the closure of `Λ` in `EReal`. -/
theorem IsEVar.exists_le_lintegral_subPsiExp (hψ : ConvexOn ℝ Λ ψ) (hψc : ContinuousOn ψ Λ)
    (h0 : 0 ∈ Λ) (hΛ0 : Λ ⊆ Ici 0) (hψ0 : ψ 0 = 0) (hψnn : ∀ t ∈ Λ, 0 ≤ ψ t) {f : ℝ → ℝ≥0∞}
    (hf : IsEVar f (polarNull (subPsiBets ψ Λ) ∩ {μ | IsProbabilityMeasure μ})) :
    ∃ π : Measure EReal, IsProbabilityMeasure π ∧ π (closure ((↑) '' Λ))ᶜ = 0 ∧
      ∀ x, BddAbove ((fun t ↦ t * x - ψ t) '' Λ) → f x ≤ ∫⁻ l, subPsiExp ψ Λ l x ∂π :=
  exists_le_lintegral_subPsiExp_of_forall_lintegral_le_one hψ hψc h0 hΛ0 hψ0 hψnn
    fun _ hμ _ ↦ hf.lintegral_le_one hμ

/-- **The complete class of one-sided sub-ψ nulls** [LRR26, Theorem 4.3 (ii)]. Let `Λ ⊆ [0, ∞)` be
convex with `0 ∈ Λ`, and `ψ` convex, continuous and nonnegative on `Λ` with `ψ 0 = 0`. The
e-variables of the sub-ψ null, the probability measures under which every exponential
`exp (t x - ψ t)`, `t ∈ Λ`, has mean at most `1`, are the measurable functions dominated, at
every point `x` at which `t ↦ t x - ψ t` is bounded above on `Λ`, by a mixture
`∫ subPsiExp ψ Λ l x ∂π(l)` for a probability measure `π` carried by the closure of `Λ` in
`EReal`. -/
theorem isEVar_iff_exists_le_lintegral_subPsiExp (hψ : ConvexOn ℝ Λ ψ) (hψc : ContinuousOn ψ Λ)
    (h0 : 0 ∈ Λ) (hΛ0 : Λ ⊆ Ici 0) (hψ0 : ψ 0 = 0) (hψnn : ∀ t ∈ Λ, 0 ≤ ψ t)
    {f : ℝ → ℝ≥0∞} :
    IsEVar f (polarNull (subPsiBets ψ Λ) ∩ {μ | IsProbabilityMeasure μ}) ↔ Measurable f ∧
      ∃ π : Measure EReal, IsProbabilityMeasure π ∧ π (closure ((↑) '' Λ))ᶜ = 0 ∧
        ∀ x, BddAbove ((fun t ↦ t * x - ψ t) '' Λ) → f x ≤ ∫⁻ l, subPsiExp ψ Λ l x ∂π := by
  refine ⟨fun hf ↦ ⟨hf.measurable, hf.exists_le_lintegral_subPsiExp hψ hψc h0 hΛ0 hψ0 hψnn⟩,
    fun ⟨hfm, π, hπ, hπΛ, hfπ⟩ ↦ ⟨hfm, fun μ hμ ↦ ?_⟩⟩
  have hmix := isEVar_lintegral_subPsiExp hψ hψc h0 hΛ0 prob_le_one hπΛ
  -- the members of the null are carried by the points at which the domination holds
  have hae : ∀ᵐ x ∂μ, f x ≤ ∫⁻ l, subPsiExp ψ Λ l x ∂π := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1
      (measure_setOf_not_bddAbove_eq_zero hΛ0 hψnn hμ.1)] with x hx
    exact hfπ x (not_not.1 hx)
  exact (lintegral_mono_ae hae).trans (hmix.lintegral_le_one hμ)

end ProbabilityTheory
