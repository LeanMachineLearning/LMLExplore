/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Exchangeability.Family

/-!
# Families that are exchangeable given a σ-algebra

A family `X : ι → Ω → α` is **exchangeable given the σ-algebra `m`** under `μ` when permuting its
members does not change their conditional law given `m`. As for conditional e-variables, this is
stated without conditional laws: `X` is exchangeable, in Tau Ceti's sense
(`TauCeti.Probability.ExchangeableFamily`), under the restriction of `μ` to every `m`-measurable
set. No regularity of `α` is needed.

This is the hypothesis on observations that arrive in batches, each of them exchangeable given the
previous ones, while the law of a batch may depend on the past in any way.

## Main definitions

* `ProbabilityTheory.CondExchangeableFamily m μ X`: `X` is exchangeable given `m` under `μ`.

## Main statements

* `ProbabilityTheory.CondExchangeableFamily.map_prodMk_eq_of_injective`,
  `ProbabilityTheory.CondExchangeableFamily.lintegral_comp_eq_of_injective`: under a finite
  measure, a selection of distinct members of the family has the same joint law with the
  information in `m` as any other one, hence the same integrals of functions that depend on both.
* `ProbabilityTheory.condExchangeableFamily_comap_iff`: under a finite measure, a family of almost
  everywhere measurable variables is exchangeable given a measurable `T` exactly when the pairs
  `(T, X i)` are exchangeable.
* `TauCeti.Probability.ExchangeableFamily.condExchangeableFamily_of_indep`: an exchangeable family
  of almost everywhere measurable variables that is independent of `m` is exchangeable given `m`.
-/

public section

open MeasureTheory TauCeti.Probability
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω α β ι κ : Type*} {m m' : MeasurableSpace Ω} {mΩ : MeasurableSpace Ω}
  [MeasurableSpace α] {μ : Measure Ω} {X : ι → Ω → α}

/-- The family `X` is **exchangeable given the σ-algebra `m`** under `μ`: it is exchangeable under
the restriction of `μ` to every `m`-measurable set. -/
def CondExchangeableFamily (m : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    (X : ι → Ω → α) : Prop :=
  ∀ s, MeasurableSet[m] s → ExchangeableFamily (μ.restrict s) X

theorem condExchangeableFamily_iff :
    CondExchangeableFamily m μ X ↔
      ∀ s, MeasurableSet[m] s → ExchangeableFamily (μ.restrict s) X :=
  Iff.rfl

namespace CondExchangeableFamily

/-- A family that is exchangeable given a σ-algebra is exchangeable. -/
theorem exchangeableFamily (h : CondExchangeableFamily m μ X) : ExchangeableFamily μ X := by
  simpa using h Set.univ MeasurableSet.univ

/-- A family that is exchangeable given `m` is exchangeable given every coarser σ-algebra. -/
theorem of_le (hm : m' ≤ m) (h : CondExchangeableFamily m μ X) : CondExchangeableFamily m' μ X :=
  fun s hs ↦ h s (hm s hs)

/-- A family that is exchangeable given `m` under `μ` is so under the restriction of `μ` to every
`m`-measurable set. -/
theorem restrict (hm : m ≤ mΩ) (h : CondExchangeableFamily m μ X) {s : Set Ω}
    (hs : MeasurableSet[m] s) : CondExchangeableFamily m (μ.restrict s) X := fun t ht ↦ by
  rw [Measure.restrict_restrict (hm t ht)]
  exact h _ (ht.inter hs)

/-- Conditional exchangeability is preserved by reindexing a family along an injection. -/
theorem comp_injective (h : CondExchangeableFamily m μ X) {f : κ → ι}
    (hf : Function.Injective f) : CondExchangeableFamily m μ fun j ↦ X (f j) :=
  fun s hs ↦ (h s hs).comp_injective hf

/-- **Joint laws with the information in `m`.** Under a finite measure, two injective selections of
the members of a family that is exchangeable given `m` have the same joint law with every
`m`-measurable `T`. -/
theorem map_prodMk_eq_of_injective [Countable κ] [IsFiniteMeasure μ] [MeasurableSpace β]
    (hm : m ≤ mΩ) (h : CondExchangeableFamily m μ X) (hX : ∀ i, AEMeasurable (X i) μ)
    {T : Ω → β} (hT : Measurable[m] T) {e f : κ → ι} (he : Function.Injective e)
    (hf : Function.Injective f) :
    μ.map (fun ω ↦ (T ω, fun i ↦ X (e i) ω)) = μ.map fun ω ↦ (T ω, fun i ↦ X (f i) ω) := by
  have hT' : AEMeasurable T μ := (hT.mono hm le_rfl).aemeasurable
  have hXc (c : κ → ι) : AEMeasurable (fun ω i ↦ X (c i) ω) μ := .of_eval fun i ↦ hX (c i)
  -- the mass of a rectangle is a mass for the law of the selection under a restriction of `μ`
  have hrect (c : κ → ι) {s : Set β} {t : Set (κ → α)} (hs : MeasurableSet s)
      (ht : MeasurableSet t) :
      μ.map (fun ω ↦ (T ω, fun i ↦ X (c i) ω)) (s ×ˢ t) =
        (μ.restrict (T ⁻¹' s)).map (fun ω i ↦ X (c i) ω) t := by
    rw [Measure.map_apply_of_aemeasurable (hT'.prodMk (hXc c)) (hs.prod ht),
      Measure.map_apply_of_aemeasurable (hXc c).restrict ht,
      Measure.restrict_apply' (hm _ (hT hs)), Set.mk_preimage_prod, Set.inter_comm]
  refine Measure.ext_prod fun {s t} hs ht ↦ ?_
  rw [hrect e hs ht, hrect f hs ht,
    ExchangeableFamily.map_eq_of_injective (h _ (hT hs)) (fun i ↦ (hX i).restrict) he hf]

/-- **Integrals of functions of the family and of the information in `m`.** Under a finite measure,
if `X` is exchangeable given `m` and `g ω x` is measurable for `m` and the σ-algebra of the samples
jointly, then the integral of `g` at an injective selection of the members of `X` does not depend
on the selection. -/
theorem lintegral_comp_eq_of_injective [Countable κ] [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (h : CondExchangeableFamily m μ X) (hX : ∀ i, AEMeasurable (X i) μ)
    {g : Ω → (κ → α) → ℝ≥0∞} (hg : Measurable[m.prod inferInstance] (Function.uncurry g))
    {e f : κ → ι} (he : Function.Injective e) (hf : Function.Injective f) :
    ∫⁻ ω, g ω (fun i ↦ X (e i) ω) ∂μ = ∫⁻ ω, g ω (fun i ↦ X (f i) ω) ∂μ := by
  -- the integral is one for the joint law of a selection and of an `m`-measurable variable `T`,
  -- here the identity of `Ω` into `(Ω, m)`
  have key {β : Type _} [mβ : MeasurableSpace β] {T : Ω → β} (hT : Measurable[m] T)
      {g : β → (κ → α) → ℝ≥0∞} (hg : Measurable (Function.uncurry g)) :
      ∫⁻ ω, g (T ω) (fun i ↦ X (e i) ω) ∂μ = ∫⁻ ω, g (T ω) (fun i ↦ X (f i) ω) ∂μ := by
    have hlaw (c : κ → ι) : ∫⁻ ω, g (T ω) (fun i ↦ X (c i) ω) ∂μ =
        ∫⁻ q, Function.uncurry g q ∂μ.map fun ω ↦ (T ω, fun i ↦ X (c i) ω) := by
      rw [lintegral_map' hg.aemeasurable
        ((hT.mono hm le_rfl).aemeasurable.prodMk (.of_eval fun i ↦ hX (c i)))]
      simp only [Function.uncurry_apply_pair]
    rw [hlaw, hlaw, h.map_prodMk_eq_of_injective hm hX hT he hf]
  -- for `T = id`, `g (T ω)` is `g ω`
  simpa only [id_eq] using key (mβ := m) (T := id) (measurable_id (mα := m)) hg

end CondExchangeableFamily

/-- Exchangeability given the trivial σ-algebra is exchangeability. -/
@[simp]
theorem condExchangeableFamily_bot_iff :
    CondExchangeableFamily ⊥ μ X ↔ ExchangeableFamily μ X := by
  refine ⟨fun h ↦ h.exchangeableFamily, fun h s hs ↦ ?_⟩
  rcases MeasurableSpace.measurableSet_bot_iff.1 hs with rfl | rfl
  · exact .intro fun _ _ _ _ _ ↦ by simp [blockLaw_def]
  · simpa using h

/-- **Exchangeability given a random variable.** Under a finite measure, a family `X` of almost
everywhere measurable variables is exchangeable given a measurable `T` exactly when the pairs
`(T, X i)` are exchangeable. -/
theorem condExchangeableFamily_comap_iff [IsFiniteMeasure μ] [mβ : MeasurableSpace β] {T : Ω → β}
    (hT : Measurable T) (hX : ∀ i, AEMeasurable (X i) μ) :
    CondExchangeableFamily (mβ.comap T) μ X ↔ ExchangeableFamily μ fun i ω ↦ (T ω, X i ω) := by
  refine ⟨fun h ↦ .intro fun n k l hk hl ↦ ?_, ?_⟩
  · -- the law of the pairs is an image of the joint law of `T` and of the selection
    let g : β × (Fin n → α) → Fin n → β × α := fun q j ↦ (q.1, q.2 j)
    have hg : Measurable g := by fun_prop
    have hlaw (c : Fin n → ι) : blockLaw μ (fun i ω ↦ (T ω, X i ω)) c =
        (μ.map fun ω ↦ (T ω, fun j ↦ X (c j) ω)).map g := by
      rw [blockLaw_def, AEMeasurable.map_map_of_aemeasurable hg.aemeasurable
        (hT.aemeasurable.prodMk (.of_eval fun j ↦ hX (c j)))]
      simp only [g, Function.comp_def]
    rw [hlaw, hlaw, h.map_prodMk_eq_of_injective hT.comap_le hX (comap_measurable T) hk hl]
  · rintro h _ ⟨B, hB, rfl⟩
    refine .intro fun n k l hk hl ↦ ?_
    cases n with
    | zero => rw [Subsingleton.elim k l]
    | succ n =>
      -- `T` is read on the first pair
      ext A hA
      let C : Set (Fin (n + 1) → β × α) :=
        (fun v ↦ (v 0).1) ⁻¹' B ∩ (fun v j ↦ (v j).2) ⁻¹' A
      have hC : MeasurableSet C :=
        ((by fun_prop : Measurable fun v : Fin (n + 1) → β × α ↦ (v 0).1) hB).inter
          ((by fun_prop : Measurable fun (v : Fin (n + 1) → β × α) j ↦ (v j).2) hA)
      have hmass (c : Fin (n + 1) → ι) : blockLaw (μ.restrict (T ⁻¹' B)) X c A =
          blockLaw μ (fun i ω ↦ (T ω, X i ω)) c C := by
        have hXc : AEMeasurable (fun ω j ↦ X (c j) ω) μ := .of_eval fun j ↦ hX (c j)
        rw [blockLaw_def, blockLaw_def, Measure.map_apply_of_aemeasurable hXc.restrict hA,
          Measure.map_apply_of_aemeasurable
            (.of_eval fun j ↦ hT.aemeasurable.prodMk (hX (c j))) hC,
          Measure.restrict_apply' (hT hB), Set.inter_comm]
        simp only [C, Set.preimage_inter, ← Set.preimage_comp, Function.comp_def]
      rw [hmass, hmass, h.blockLaw_eq k l hk hl]

/-- **Independence of the past.** An exchangeable family of almost everywhere measurable
variables that is independent of `m` is exchangeable given `m`. -/
theorem _root_.TauCeti.Probability.ExchangeableFamily.condExchangeableFamily_of_indep
    (hm : m ≤ mΩ) (h : ExchangeableFamily μ X) (hX : ∀ i, AEMeasurable (X i) μ)
    (h_indep : Indep m (MeasurableSpace.comap (fun ω i ↦ X i ω) MeasurableSpace.pi) μ) :
    CondExchangeableFamily m μ X := by
  refine fun s hs ↦ .intro fun n k l hk hl ↦ ?_
  -- by independence, the restriction to `s` multiplies the laws of the selections by `μ s`
  have hlaw (c : Fin n → ι) : blockLaw (μ.restrict s) X c = μ s • blockLaw μ X c := by
    ext A hA
    have hXc : AEMeasurable (fun ω j ↦ X (c j) ω) μ := .of_eval fun j ↦ hX (c j)
    rw [smul_apply, blockLaw_def, blockLaw_def, Measure.map_apply_of_aemeasurable hXc.restrict hA,
      Measure.map_apply_of_aemeasurable hXc hA, Measure.restrict_apply' (hm s hs), Set.inter_comm,
      smul_eq_mul]
    exact Indep_iff _ _ _ |>.1 h_indep s _ hs
      ⟨(fun x j ↦ x (c j)) ⁻¹' A, (by fun_prop : Measurable fun (x : ι → α) j ↦ x (c j)) hA, rfl⟩
  rw [hlaw, hlaw, h.blockLaw_eq k l hk hl]

end ProbabilityTheory
