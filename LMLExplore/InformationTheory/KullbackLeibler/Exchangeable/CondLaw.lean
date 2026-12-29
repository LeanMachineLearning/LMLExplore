/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.InformationTheory.KullbackLeibler.CondMarginals
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import LMLExplore.InformationTheory.KullbackLeibler.CondKL
import LMLExplore.InformationTheory.KullbackLeibler.CondProduct
import LMLExplore.InformationTheory.KullbackLeibler.Exchangeable.Basic
import LMLExplore.InformationTheory.KullbackLeibler.Pinsker
import LMLExplore.Probability.Exchangeability.Classes
import Mathlib.MeasureTheory.Integral.Average

/-!
# Conditional laws under a law that is exchangeable within classes

Let `V` be a law on `ι → 𝓧` that is invariant under the permutations of the coordinates that
preserve classes `c i`. Given the coordinates in a set `s`, the other coordinates of a class `a`
with a finite relative entropy with respect to a law `lam a` have the same conditional law. So a
bound on relative entropies given the coordinates in `s`, with the vocabulary of
`InformationTheory.condKLEval`, is a bound on the mean of the relative entropies of these
conditional laws, and holds for at least one value of the coordinates in `s`.

For a law `V` on the tables `Fin N × β → 𝓧` of `N` blocks of entries indexed by `β`, with a finite
relative entropy `K` with respect to the product law under which an entry of class `a` has the law
`lam a`, the set `s` consists of the blocks before a block `i` given by
`InformationTheory.exists_klDiv_map_domRestrict_prodMk_le`. This gives probability measures `θ a`
such that the sum over the entries `b` of a block of the relative entropies of the `θ (c b)` with
respect to the `lam (c b)`, plus the mean of a function `f` of `m` blocks with values in `[0, C]`
under the product law of the `θ a`, is at most `K / L` plus the mean of `f` under `V`, up to an
explicit error. The measurable space `𝓧` is arbitrary.

This is a part of the proof that the bipolar rate is the smallest relative entropy to the saturation
of the null [EVR26, Note 58, Section 4].

## Main statements

* `InformationTheory.exists_kernel_condKLEval_eq_lintegral`: one conditional law for each class,
  given a set of coordinates.
* `InformationTheory.exists_sum_klDiv_add_lintegral_pi_le_of_klDiv_le`: the laws `θ a`, if some
  coordinates are close to independent given those in `s`, in relative entropy.
* `InformationTheory.exists_sum_klDiv_add_lintegral_pi_le`: the laws `θ a` for a table of `N`
  blocks.

## Implementation notes

The statements are adapted from `EValuesResearch/Results/SingleLetterRate/MainStep.lean` and
`EValuesResearch/Results/SingleLetterRate/MainStep/CondLaws.lean` in `RemyDegenne/evalues_research`
at commit `6db2ef6`, where the blocks are the copies of a design, the function `f` is replaced by
finitely many events, and the bounds hold for `N` large enough.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 58, *The bipolar rate is a single-letter relative entropy, on every measurable
  space*, Section 4.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace InformationTheory

variable {α 𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {lam : α → Measure 𝓧}
  [∀ a, IsProbabilityMeasure (lam a)]

section Past

variable {ι : Type*} {c : ι → α} {V : Measure (ι → 𝓧)} {s : Set ι}

/-- **One conditional law for each class.** Let `V` be a finite measure on `ι → 𝓧` that is invariant
under the permutations of the coordinates that preserve the classes given by `c`, let `lam a` be
probability measures and `s` a set of coordinates. There are Markov kernels `κ a`, one for each
class, such that `klDiv (κ a x) (lam a)` is a measurable function of the coordinates `x` in `s`, and
such that for every coordinate `i ∉ s` with a finite relative entropy given the coordinates in `s`,
with respect to `lam (c i)`:
* `κ (c i)` is a conditional law of the coordinate `i` given those in `s` under `V`;
* this relative entropy is the integral of `klDiv (κ (c i) x) (lam (c i))` over the marginal of `V`
  on `s`. -/
theorem exists_kernel_condKLEval_eq_lintegral [IsFiniteMeasure V]
    (hV : ∀ σ : Equiv.Perm ι, c ∘ σ = c → V.map (fun y ↦ y ∘ σ) = V) (s : Set ι) :
    ∃ κ : α → Kernel (s → 𝓧) 𝓧, (∀ a, IsMarkovKernel (κ a)) ∧
      (∀ a, Measurable fun x ↦ klDiv (κ a x) (lam a)) ∧
      ∀ i ∉ s, condKLEval V (fun i ↦ lam (c i)) s i ≠ ∞ →
        V.map (fun y ↦ (s.domRestrict y, y i)) = V.map s.domRestrict ⊗ₘ κ (c i) ∧
        condKLEval V (fun i ↦ lam (c i)) s i =
          ∫⁻ x, klDiv (κ (c i) x) (lam (c i)) ∂V.map s.domRestrict := by
  have h (a : α) : ∃ κ : Kernel (s → 𝓧) 𝓧, IsMarkovKernel κ ∧
      (Measurable fun x ↦ klDiv (κ x) (lam a)) ∧
      ∀ i ∉ s, condKLEval V (fun i ↦ lam (c i)) s i ≠ ∞ → c i = a →
        V.map (fun y ↦ (s.domRestrict y, y i)) = V.map s.domRestrict ⊗ₘ κ ∧
        condKLEval V (fun i ↦ lam (c i)) s i =
          ∫⁻ x, klDiv (κ x) (lam a) ∂V.map s.domRestrict := by
    by_cases ha : ∃ i ∉ s, condKLEval V (fun i ↦ lam (c i)) s i ≠ ∞ ∧ c i = a
    · obtain ⟨i, hi, hfin, rfl⟩ := ha
      set ρ := V.map fun y ↦ (s.domRestrict y, y i)
      have hfst : ρ.fst = V.map s.domRestrict := Measure.fst_map_prodMk (by fun_prop) (by fun_prop)
      rw [condKLEval_def, ← hfst, ← Measure.compProd_const] at hfin
      obtain ⟨κ, hκ, hρ, hm, hκL⟩ := exists_isCondKernel_klDiv_eq_lintegral
        (klDiv_ne_top_iff.1 hfin).1
      refine ⟨κ, hκ, by simpa using hm, fun j hj _ hji ↦ ?_⟩
      rw [map_domRestrict_prodMk_eval_eq hV hj hi hji,
        condKLEval_eq_of_class_eq hV hj hi hji (by rw [hji]), condKLEval_def, ← hfst]
      refine ⟨(ρ.disintegrate κ).symm, ?_⟩
      rw [← Measure.compProd_const, hκL]
      simp [ρ]
    · exact ⟨Kernel.const _ (lam a), inferInstance, by simp,
        fun i hi hfin hia ↦ (ha ⟨i, hi, hfin, hia⟩).elim⟩
  choose κ hκ hm hκV using h
  exact ⟨κ, hκ, hm, fun i hi hfin ↦ hκV (c i) i hi hfin rfl⟩

/-- **Conditional laws given some coordinates.** Let `V` be a probability measure on `ι → 𝓧` that is
invariant under the permutations of the coordinates that preserve the classes given by `c`, and let
`lam a` be probability measures. Let `u b` and `t k` be finite families of coordinates that are not
in `s`. Suppose that the relative entropies of the `t k` given the coordinates in `s`, with respect
to the laws `lam a` of their classes, are finite, and that the relative entropy of their joint law
given the coordinates in `s` is at most the sum of these plus `δ`. For a measurable function `f`
with values in `[0, C]`, there are probability measures `θ a` such that the sum over `b` of the
relative entropies of `θ a` with respect to `lam a`, `a` the class of `u b`, plus the integral of
`f` under the product of the `θ a`, `a` the class of `t k`, is at most the sum of:
* the relative entropies of the `u b` given the coordinates in `s`;
* the integral under `V` of `f` at the coordinates `t k`;
* `C * (δ / 2) ^ (1 / 2)`. -/
theorem exists_sum_klDiv_add_lintegral_pi_le_of_klDiv_le [IsProbabilityMeasure V]
    (hV : ∀ σ : Equiv.Perm ι, c ∘ σ = c → V.map (fun y ↦ y ∘ σ) = V)
    {β γ : Type*} [Fintype β] [Fintype γ] {u : β → ι} (hu : ∀ b, u b ∉ s) {t : γ → ι}
    (hts : ∀ k, t k ∉ s) (hfin : ∀ k, condKLEval V (fun i ↦ lam (c i)) s (t k) ≠ ∞) {δ : ℝ≥0∞}
    (hδ : klDiv (V.map fun y ↦ (s.domRestrict y, fun k ↦ y (t k)))
        ((V.map s.domRestrict).prod (Measure.pi fun k ↦ lam (c (t k)))) ≤
      ∑ k, condKLEval V (fun i ↦ lam (c i)) s (t k) + δ)
    {f : (γ → 𝓧) → ℝ≥0∞} (hf : Measurable f) {C : ℝ≥0∞} (hfC : ∀ y, f y ≤ C) :
    ∃ θ : α → Measure 𝓧, (∀ a, IsProbabilityMeasure (θ a)) ∧
      ∑ b, klDiv (θ (c (u b))) (lam (c (u b))) +
          ∫⁻ y, f y ∂Measure.pi (fun k ↦ θ (c (t k))) ≤
        ∑ b, condKLEval V (fun i ↦ lam (c i)) s (u b) + ∫⁻ y, f (fun k ↦ y (t k)) ∂V +
          C * (δ / 2) ^ (1 / 2 : ℝ) := by
  by_cases hu_top : ∑ b, condKLEval V (fun i ↦ lam (c i)) s (u b) = ∞
  · exact ⟨lam, inferInstance, by simp [hu_top]⟩
  obtain ⟨κ, hκ, hm, hκV⟩ := exists_kernel_condKLEval_eq_lintegral (lam := lam) hV s
  set P := V.map s.domRestrict
  -- the joint law `R` of the past and of the coordinates `t k`
  set R := V.map fun y ↦ (s.domRestrict y, fun k ↦ y (t k))
  have hRfst : R.fst = P := Measure.fst_map_prodMk (by fun_prop) (by fun_prop)
  -- given the past, the coordinates `t k` are close to independent in relative entropy
  have hRδ : klDiv R (P ⊗ₘ Kernel.pi fun k ↦ κ (c (t k))) ≤ δ := by
    have h := klDiv_compProd_pi_eq_sum_condKL_add (ρ := R) (κ := fun k ↦ κ (c (t k)))
      (fun k ↦ Kernel.const _ (lam (c (t k)))) fun k ↦ by
        rw [hRfst, ← (hκV _ (hts k) (hfin k)).1, Measure.map_map (by fun_prop) (by fun_prop)]
        -- both sides are the image of `V` by `y ↦ (s.domRestrict y, y (t k))`
        rfl
    have hcond (k : γ) : condKL (κ (c (t k))) (Kernel.const _ (lam (c (t k)))) P =
        condKLEval V (fun i ↦ lam (c i)) s (t k) := by
      rw [condKL, ← (hκV _ (hts k) (hfin k)).1, Measure.compProd_const, condKLEval_def]
    simp only [hRfst, hcond, Kernel.pi_const, Measure.compProd_const] at h
    rw [h] at hδ
    exact (ENNReal.add_le_add_iff_left (ENNReal.sum_ne_top.2 fun k _ ↦ hfin k)).1 hδ
  have hfR : ∫⁻ x, ∫⁻ y, f y ∂Kernel.pi (fun k ↦ κ (c (t k))) x ∂P ≤
      ∫⁻ y, f (fun k ↦ y (t k)) ∂V + C * (δ / 2) ^ (1 / 2 : ℝ) := by
    have h := LMLExplore.lintegral_le_lintegral_add_mul_klDiv_div_two_rpow (μ := R)
      (ν := P ⊗ₘ Kernel.pi fun k ↦ κ (c (t k))) (f := fun p ↦ f p.2) (.of_forall fun p ↦ hfC p.2)
    have hR : ∫⁻ p, f p.2 ∂R = ∫⁻ y, f (fun k ↦ y (t k)) ∂V :=
      lintegral_map (by fun_prop) (by fun_prop)
    rw [Measure.lintegral_compProd (by fun_prop), hR] at h
    exact h.trans (by gcongr)
  have hfm : Measurable fun x ↦ ∫⁻ y, f y ∂Kernel.pi (fun k ↦ κ (c (t k))) x := hf.lintegral_kernel
  -- choose a past for which the sum is at most its mean
  obtain ⟨x, hx⟩ := exists_le_lintegral (μ := P) (f := fun x ↦
    ∑ b, klDiv (κ (c (u b)) x) (lam (c (u b))) + ∫⁻ y, f y ∂Kernel.pi (fun k ↦ κ (c (t k))) x)
    ((Finset.measurable_sum _ fun b _ ↦ hm (c (u b))).add hfm).aemeasurable
  refine ⟨fun a ↦ κ a x, inferInstance, ?_⟩
  rw [← Kernel.pi_apply fun k ↦ κ (c (t k))]
  refine hx.trans ?_
  rw [lintegral_add_right _ hfm, lintegral_finsetSum _ fun b _ ↦ hm (c (u b)), add_assoc]
  gcongr with b
  exact (hκV _ (hu b) (ENNReal.sum_ne_top.1 hu_top b (Finset.mem_univ b))).2.ge

end Past

/-- **Almost independent observations from an exchangeable law of small relative entropy.** Let `V`
be a probability measure on tables of `N` blocks that is invariant under the permutations of the
entries that preserve their classes, and `K` its relative entropy with respect to the product law of
probability measures `lam a`, `a` the class of the entry. Let `J + m + L ≤ N` with `J` and `L`
positive, and let `f` be a measurable function of `m` blocks with values in `[0, C]`. There are
probability measures `θ a` such that the sum over the entries of a block of the relative entropies
`klDiv (θ a) (lam a)`, `a` the class of the entry, plus the integral of `f` under the product law of
the `θ a` on `m` blocks, is at most `K / L`, plus the integral under `V` of `f` at the first `m`
blocks, plus `C * (m * (K / (J * L) / 2) ^ (1 / 2))`. -/
theorem exists_sum_klDiv_add_lintegral_pi_le {β : Type*} [Fintype β] {c : β → α} {N : ℕ}
    {V : Measure (Fin N × β → 𝓧)} [IsProbabilityMeasure V]
    (hV : ∀ σ : Equiv.Perm (Fin N × β), (c ∘ Prod.snd) ∘ σ = c ∘ Prod.snd →
      V.map (fun y ↦ y ∘ σ) = V) {J m L : ℕ} (hN : J + m + L ≤ N) (hJ : J ≠ 0) (hL : L ≠ 0)
    {f : (Fin m × β → 𝓧) → ℝ≥0∞} (hf : Measurable f) {C : ℝ≥0∞} (hfC : ∀ y, f y ≤ C) :
    ∃ θ : α → Measure 𝓧, (∀ a, IsProbabilityMeasure (θ a)) ∧
      ∑ b, klDiv (θ (c b)) (lam (c b)) + ∫⁻ y, f y ∂Measure.pi (fun p ↦ θ (c p.2)) ≤
        klDiv V (Measure.pi fun p ↦ lam (c p.2)) / L +
          ∫⁻ y, f (fun p ↦ y (p.1.castLE (by lia), p.2)) ∂V +
          C * (m * (klDiv V (Measure.pi fun p ↦ lam (c p.2)) / (J * L) / 2) ^ (1 / 2 : ℝ)) := by
  set K := klDiv V (Measure.pi fun p ↦ lam (c p.2)) with hK
  by_cases hK_top : K = ∞
  · exact ⟨lam, inferInstance, by simp [hK_top, ENNReal.top_div]⟩
  obtain ⟨i, him, -, hi, hδ⟩ := exists_klDiv_map_domRestrict_prodMk_le lam hV hN hJ hL
  -- the entries of the `m` blocks from the block `i` on
  let t : Fin m × β → Fin N × β := Prod.map (fun j ↦ ⟨i + j, by lia⟩) id
  have ht : t.Injective :=
    .prodMap (fun j k h ↦ by simpa [Fin.ext_iff] using h) Function.injective_id
  have hts (p : Fin m × β) : t p ∉ {p | p.1 < i} := by simp [t, Fin.le_def]
  obtain ⟨θ, hθ, h⟩ := exists_sum_klDiv_add_lintegral_pi_le_of_klDiv_le (c := c ∘ Prod.snd)
    hV (u := fun b ↦ (i, b)) (by simp) hts
    (fun p ↦ ((condKLEval_le_klDiv V _ (hts p)).trans_lt
      (by rwa [Measure.infinitePi_eq_pi, lt_top_iff_ne_top])).ne) hδ hf hfC
  refine ⟨θ, hθ, h.trans ?_⟩
  -- by exchangeability, these blocks can be replaced by the first ones
  have hfV : ∫⁻ y, f (fun p ↦ y (t p)) ∂V =
      ∫⁻ y, f (fun p ↦ y (p.1.castLE (by lia), p.2)) ∂V := by
    have h := map_comp_eq_map_comp_of_injective hV ht
      (g := Prod.map (Fin.castLE (by lia)) id)
      (.prodMap (Fin.castLE_injective _) Function.injective_id) rfl
    have h' := congrArg (fun ρ ↦ ∫⁻ y, f y ∂ρ) h
    rwa [lintegral_map hf (by fun_prop), lintegral_map hf (by fun_prop)] at h'
  have hm : (m * (m * (K / (J * L))) / 2) ^ (1 / 2 : ℝ) =
      m * (K / (J * L) / 2) ^ (1 / 2 : ℝ) := by
    have hm2 : ((m : ℝ≥0∞) ^ 2) ^ (1 / 2 : ℝ) = m := by
      rw [one_div]
      exact_mod_cast ENNReal.pow_rpow_inv_natCast two_ne_zero (m : ℝ≥0∞)
    rw [← mul_assoc, ← sq, mul_div_assoc, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), hm2]
  rw [hfV, hm]
  gcongr
  exact hi

end InformationTheory
