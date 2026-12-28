/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.MeasureTheory.Measure.TotalVariation.Basic
public import Mathlib.Order.Closure
public import Mathlib.Probability.Process.Filtration
import LMLExplore.MeasureTheory.Measure.Decomposition.RadonNikodym
import LMLExplore.MeasureTheory.Measure.Trim
import LMLExplore.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Measure.TotalVariation.Map

/-!
# Fork-convex sets of measures

Let `ℱ` be a filtration on `Ω`, and let `P`, `P'` and `P''` be finite measures. A *fork-convex
combination* of them at time `i`, with a weight `h : Ω → [0, 1]` known at time `i`, is the measure
that follows `P` up to time `i`, and then the mixture, with weights `h` and `1 - h`, of the
continuations of `P'` and `P''`. A set of measures is *fork-convex* when it contains these
combinations of its members [RRLK22, Definition 10]. The *fork-convex hull* of a set of measures is
the smallest fork-convex set that contains it, and its *closed fork-convex hull* is the closure of
the hull for the convergence, at every fixed time, of the densities of the measures in mean
[RRLK22, Definition 11].

The continuation of `P'` after time `i` is the change of measure that gives `P'` another law on
`ℱ i`, by an `ℱ i`-measurable density. The part of the combination that follows `P'` has the law
`h · P` on `ℱ i`, hence the density `d(h · P)/dP'` on `ℱ i` with respect to `P'`, and
`ProbabilityTheory.forkConvexComb` is the sum
`(d(h · P)/dP') · P' + (d((1 - h) · P)/dP'') · P''`. No reference measure is needed: the
combination only exists when `P'` dominates `h · P` on `ℱ i` and `P''` dominates `(1 - h) · P`. When
the laws have densities `Z`, `Z'` and `Z''` with respect to a reference measure, the density of the
combination at a later time `j` is `Z i * (h * (Z' j / Z' i) + (1 - h) * (Z'' j / Z'' i))`
(`ProbabilityTheory.rnDeriv_trim_forkConvexComb`), the formula of [RRLK22].

The weights can be left out: the fork-convex combinations of finite measures are the measures
`P'.withDensity g' + P''.withDensity g''` that agree with `P` on `ℱ i`, for `ℱ i`-measurable
densities `g'` and `g''` (`ProbabilityTheory.isForkConvex_iff_withDensity_add_mem`). It is in this
form that a set is shown to be fork-convex, and that members of a hull are built.

## Main definitions

* `ProbabilityTheory.forkConvexComb hm h P P' P''`: the fork-convex combination at the σ-algebra
  `m`, with weight `h`.
* `ProbabilityTheory.IsForkConvex ℱ S`: the set `S` of measures is fork-convex.
* `ProbabilityTheory.forkConvexHull ℱ`: the fork-convex hull, a closure operator.
* `ProbabilityTheory.localTVClosure ℱ S`: the measures that are limits in total variation of
  members of `S` on the σ-algebra of every time.
* `ProbabilityTheory.closedForkConvexHull ℱ S`: the closed fork-convex hull.

## Main statements

* `ProbabilityTheory.trim_forkConvexComb`: a fork-convex combination agrees with `P` on `m`.
* `ProbabilityTheory.rnDeriv_trim_forkConvexComb`: its density at a later time.
* `ProbabilityTheory.isForkConvex_iff_withDensity_add_mem`: fork-convexity without weights.
* `ProbabilityTheory.IsForkConvex.exists_withDensity_eq_restrict`: a fork-convex set of finite
  measures is stable under pasting the continuations of two members along an event known at the time
  of the fork.
* `ProbabilityTheory.isForkConvex_iff_forkConvexComb_self_mem`: for a set of finite measures, it is
  enough to consider the combinations with `P' = P`, those of [RRLK22, Definition 10].
* `ProbabilityTheory.IsForkConvex.convex`: when nothing is known at some time, a fork-convex set of
  probability measures is convex.
* `ProbabilityTheory.isForkConvex_setOf_isFiniteMeasure`,
  `ProbabilityTheory.isForkConvex_setOf_isProbabilityMeasure`,
  `ProbabilityTheory.isForkConvex_setOf_trim_absolutelyContinuous`,
  `ProbabilityTheory.isForkConvex_setOf_measure_eq_zero`: the finite measures, the probability
  measures, the measures locally dominated by a reference measure and the measures for which a given
  set is null form fork-convex sets.
* `ProbabilityTheory.forkConvexHull_min`, `ProbabilityTheory.closedForkConvexHull_min`: the hulls
  lie in every fork-convex set, respectively every fork-convex set closed in total variation at each
  time, that contains the set.
* `ProbabilityTheory.measure_eq_zero_of_mem_closedForkConvexHull`: a set known at some time that is
  null for every member of a set of measures is null for every member of its closed hull.
* `ProbabilityTheory.mem_localTVClosure_iff_exists_seq`: for a filtration indexed by `ℕ`, the
  members of the closure are the limits of sequences.
* `ProbabilityTheory.mem_localTVClosure_iff_lintegral_rnDeriv`: under local domination, the closure
  is that of [RRLK22, Definition 11], for the convergence in mean of the densities at each time.

## Implementation notes

[RRLK22] fixes a reference measure that dominates the set locally, and the closed hull there is a
set of densities. The definitions here are on the measures themselves: the closure is stated with
the total variation distance of the restrictions to `ℱ i`, which under local domination is the
distance in mean of the densities, for every reference measure.

## References

* [RRLK22] A. Ramdas, J. Ruf, M. Larsson and W. M. Koolen, *Testing exchangeability: fork-convexity,
  supermartingales and e-processes*, Int. J. Approx. Reason. 141 (2022), arXiv:2102.00630.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {Ω ι : Type*} {m m' mΩ : MeasurableSpace Ω} {P P' P'' R : Measure Ω} {h g' g'' : Ω → ℝ≥0∞}
  {S T : Set (Measure Ω)}

/-! ### Fork-convex combinations -/

/-- The **fork-convex combination** of the measures `P`, `P'` and `P''` at the sub-σ-algebra `m`,
with weight `h`: the measure that follows `P` on `m`, and then the mixture, with weights
`h` and `1 - h`, of the continuations of `P'` and `P''`. It is the sum of `P'` and `P''` with the
densities on `m` of `h · P` with respect to `P'` and of `(1 - h) · P` with respect to `P''`. It has
this meaning when `h` is `m`-measurable with `h ≤ 1` and these two densities exist. -/
noncomputable def forkConvexComb (hm : m ≤ mΩ) (h : Ω → ℝ≥0∞) (P P' P'' : Measure Ω) :
    Measure Ω :=
  P'.withDensity (((P.trim hm).withDensity h).rnDeriv (P'.trim hm)) +
    P''.withDensity (((P.trim hm).withDensity (1 - h)).rnDeriv (P''.trim hm))

/-- The defining formula of the fork-convex combination. -/
theorem forkConvexComb_def (hm : m ≤ mΩ) (h : Ω → ℝ≥0∞) (P P' P'' : Measure Ω) :
    forkConvexComb hm h P P' P'' =
      P'.withDensity (((P.trim hm).withDensity h).rnDeriv (P'.trim hm)) +
        P''.withDensity (((P.trim hm).withDensity (1 - h)).rnDeriv (P''.trim hm)) :=
  (rfl)

/-- **A fork-convex combination agrees with `P` on `m`**, for an `m`-measurable weight `h ≤ 1` such
that `P'` dominates `h · P` on `m` and `P''` dominates `(1 - h) · P`, and measures whose
restrictions to `m` are σ-finite, s-finite for `P`. -/
theorem trim_forkConvexComb (hm : m ≤ mΩ) [SFinite (P.trim hm)] [SigmaFinite (P'.trim hm)]
    [SigmaFinite (P''.trim hm)] (hh : Measurable[m] h) (hh1 : h ≤ 1)
    (hP' : (P.trim hm).withDensity h ≪ P'.trim hm)
    (hP'' : (P.trim hm).withDensity (1 - h) ≪ P''.trim hm) :
    (forkConvexComb hm h P P' P'').trim hm = P.trim hm := by
  rw [forkConvexComb_def, trim_add, trim_withDensity hm (Measure.measurable_rnDeriv _ _),
    trim_withDensity hm (Measure.measurable_rnDeriv _ _), Measure.withDensity_rnDeriv_eq _ _ hP',
    Measure.withDensity_rnDeriv_eq _ _ hP'',
    withDensity_add_withDensity_one_sub hh (.of_forall hh1)]

/-- **Fork-convex combinations without weights.** Let the restrictions of `P`, `P'` and `P''` to `m`
be σ-finite. If a sum of `P'` and `P''` with `m`-measurable densities agrees with `P` on `m`, then
it is the fork-convex combination of `P`, `P'` and `P''` for some weight. -/
theorem exists_forkConvexComb_eq (hm : m ≤ mΩ) [SigmaFinite (P.trim hm)]
    [SigmaFinite (P'.trim hm)] [SigmaFinite (P''.trim hm)]
    (hg' : Measurable[m] g') (hg'' : Measurable[m] g'')
    (h_trim : (P'.withDensity g' + P''.withDensity g'').trim hm = P.trim hm) :
    ∃ h : Ω → ℝ≥0∞, Measurable[m] h ∧ h ≤ 1 ∧ (P.trim hm).withDensity h ≪ P'.trim hm ∧
      (P.trim hm).withDensity (1 - h) ≪ P''.trim hm ∧
      forkConvexComb hm h P P' P'' = P'.withDensity g' + P''.withDensity g'' := by
  rw [trim_add, trim_withDensity hm hg', trim_withDensity hm hg''] at h_trim
  have : SigmaFinite ((P'.trim hm).withDensity g' + (P''.trim hm).withDensity g'') :=
    h_trim ▸ inferInstance
  -- the weight is the density of the first part with respect to `P` on `m`
  obtain ⟨h, hh, hh1, h1, h2⟩ := Measure.exists_withDensity_eq_and_withDensity_one_sub_eq
    ((P'.trim hm).withDensity g') ((P''.trim hm).withDensity g'')
  rw [h_trim] at h1 h2
  refine ⟨h, hh, hh1, h1 ▸ withDensity_absolutelyContinuous _ _,
    h2 ▸ withDensity_absolutelyContinuous _ _, ?_⟩
  rw [forkConvexComb_def, h1, h2, withDensity_congr_ae
    (ae_eq_of_ae_eq_trim (Measure.rnDeriv_withDensity (P'.trim hm) hg')), withDensity_congr_ae
    (ae_eq_of_ae_eq_trim (Measure.rnDeriv_withDensity (P''.trim hm) hg''))]

/-- The density on `m'` of the part of a fork-convex combination at `m` that continues with `Q`. -/
private lemma rnDeriv_trim_withDensity_rnDeriv_trim {Q : Measure Ω} (hm : m ≤ mΩ) (hm' : m' ≤ mΩ)
    (hmm' : m ≤ m') [IsFiniteMeasure P] [IsFiniteMeasure Q] [SigmaFinite (R.trim hm)]
    [SigmaFinite (R.trim hm')] (hh : Measurable[m] h) (hh1 : h ≤ 1)
    (hQ : Q.trim hm' ≪ R.trim hm') :
    ((Q.withDensity (((P.trim hm).withDensity h).rnDeriv (Q.trim hm))).trim hm').rnDeriv
      (R.trim hm') =ᵐ[R.trim hm'] fun ω ↦ h ω * (P.trim hm).rnDeriv (R.trim hm) ω *
        ((Q.trim hm').rnDeriv (R.trim hm') ω / (Q.trim hm).rnDeriv (R.trim hm) ω) := by
  set f := ((P.trim hm).withDensity h).rnDeriv (Q.trim hm)
  have hf : Measurable[m'] f := (Measure.measurable_rnDeriv _ _).mono hmm' le_rfl
  have hh_top (ω : Ω) : h ω ≠ ∞ := ((hh1 ω).trans_lt ENNReal.one_lt_top).ne
  have := isFiniteMeasure_withDensity_of_le_one (μ := P.trim hm) (.of_forall hh1)
  have hQm : Q.trim hm ≪ R.trim hm := by
    simpa only [trim_trim] using hQ.trim hmm'
  -- on `m`, almost everywhere for `Q`, the density `f` is a ratio of densities for `R`
  have h_ratio : ∀ᵐ ω ∂Q.trim hm, f ω =
      h ω * (P.trim hm).rnDeriv (R.trim hm) ω / (Q.trim hm).rnDeriv (R.trim hm) ω := by
    filter_upwards [Measure.rnDeriv_eq_div' (μ := (P.trim hm).withDensity h) hQm,
      hQm.ae_le (Measure.rnDeriv_withDensity_left (μ := P.trim hm) (ν := R.trim hm)
        hh.aemeasurable (ae_of_all _ hh_top))] with ω h1 h2
    exact h1.trans (by rw [h2])
  have h_ratio' : ∀ᵐ ω ∂R.trim hm', (Q.trim hm').rnDeriv (R.trim hm') ω ≠ 0 → f ω =
      h ω * (P.trim hm).rnDeriv (R.trim hm) ω / (Q.trim hm).rnDeriv (R.trim hm) ω := by
    rw [← ae_withDensity_iff (Measure.measurable_rnDeriv _ _),
      Measure.withDensity_rnDeriv_eq _ _ hQ]
    exact ae_of_ae_trim hmm' (by simpa only [trim_trim] using h_ratio)
  have hf_top : ∀ᵐ ω ∂Q.trim hm', f ω ≠ ∞ :=
    ae_of_ae_trim hmm' (by simpa only [trim_trim] using Measure.rnDeriv_ne_top _ _)
  rw [trim_withDensity hm' hf]
  filter_upwards [Measure.rnDeriv_withDensity_left hf.aemeasurable hf_top, h_ratio'] with ω h1 h2
  rw [h1]
  rcases eq_or_ne ((Q.trim hm').rnDeriv (R.trim hm') ω) 0 with h0 | h0
  · simp [h0]
  · rw [h2 h0]
    simp only [div_eq_mul_inv]
    ring

/-- **The density of a fork-convex combination.** Let `m ≤ m'` be sub-σ-algebras, let `P`, `P'` and
`P''` be finite measures, and let `R` be a reference measure, σ-finite on `m` and `m'`, that
dominates `P'` and `P''` on `m'`. With `Z`, `Z'` and `Z''` the densities of `P`, `P'` and `P''` with
respect to `R`, the density on `m'` of the fork-convex combination at `m` is `Z_m * (h * (Z'_m' /
Z'_m) + (1 - h) * (Z''_m' / Z''_m))`, for an `m`-measurable weight `h ≤ 1` such that `P'` dominates
`h · P` on `m` and `P''` dominates `(1 - h) · P`. -/
theorem rnDeriv_trim_forkConvexComb (hm : m ≤ mΩ) (hm' : m' ≤ mΩ) (hmm' : m ≤ m')
    [IsFiniteMeasure P] [IsFiniteMeasure P'] [IsFiniteMeasure P''] [SigmaFinite (R.trim hm)]
    [SigmaFinite (R.trim hm')]
    (hh : Measurable[m] h) (hh1 : h ≤ 1)
    (hP'h : (P.trim hm).withDensity h ≪ P'.trim hm)
    (hP''h : (P.trim hm).withDensity (1 - h) ≪ P''.trim hm)
    (hP' : P'.trim hm' ≪ R.trim hm')
    (hP'' : P''.trim hm' ≪ R.trim hm') :
    ((forkConvexComb hm h P P' P'').trim hm').rnDeriv (R.trim hm') =ᵐ[R.trim hm'] fun ω ↦
      (P.trim hm).rnDeriv (R.trim hm) ω *
        (h ω * ((P'.trim hm').rnDeriv (R.trim hm') ω / (P'.trim hm).rnDeriv (R.trim hm) ω) +
          (1 - h ω) *
            ((P''.trim hm').rnDeriv (R.trim hm') ω / (P''.trim hm).rnDeriv (R.trim hm) ω)) := by
  set f' := ((P.trim hm).withDensity h).rnDeriv (P'.trim hm)
  set f'' := ((P.trim hm).withDensity (1 - h)).rnDeriv (P''.trim hm)
  have hf' : Measurable[m'] f' := (Measure.measurable_rnDeriv _ _).mono hmm' le_rfl
  have hf'' : Measurable[m'] f'' := (Measure.measurable_rnDeriv _ _).mono hmm' le_rfl
  have hfin : IsFiniteMeasure (P'.withDensity f' + P''.withDensity f'') := by
    rw [← forkConvexComb_def hm h P P' P'', ← isFiniteMeasure_trim_iff hm,
      trim_forkConvexComb hm hh hh1 hP'h hP''h]
    infer_instance
  have : IsFiniteMeasure (P'.withDensity f') :=
    isFiniteMeasure_of_le (P'.withDensity f' + P''.withDensity f'') (Measure.le_add_right le_rfl)
  have : IsFiniteMeasure (P''.withDensity f'') :=
    isFiniteMeasure_of_le (P'.withDensity f' + P''.withDensity f'') (Measure.le_add_left le_rfl)
  have hh' : Measurable[m] (1 - h) := (measurable_const (a := (1 : ℝ≥0∞))).sub hh
  rw [forkConvexComb_def, trim_add]
  filter_upwards [Measure.rnDeriv_add ((P'.withDensity f').trim hm')
      ((P''.withDensity f'').trim hm') (R.trim hm'),
    rnDeriv_trim_withDensity_rnDeriv_trim (P := P) hm hm' hmm' hh hh1 hP',
    rnDeriv_trim_withDensity_rnDeriv_trim (P := P) hm hm' hmm' hh'
      (fun _ ↦ tsub_le_self) hP''] with ω h_add h1 h2
  refine h_add.trans ?_
  rw [Pi.add_apply, h1, h2]
  simp only [Pi.sub_apply, Pi.one_apply]
  ring

/-! ### Fork-convex sets -/

variable [Preorder ι] {ℱ : Filtration ι mΩ}

/-- A set `S` of measures is **fork-convex** for the filtration `ℱ` when it contains the fork-convex
combinations of its members at every time `i`, for every `ℱ i`-measurable weight `h ≤ 1` such that
`P'` dominates `h · P` on `ℱ i` and `P''` dominates `(1 - h) · P` [RRLK22, Definition 10]. -/
def IsForkConvex (ℱ : Filtration ι mΩ) (S : Set (Measure Ω)) : Prop :=
  ∀ P ∈ S, ∀ P' ∈ S, ∀ P'' ∈ S, ∀ i, ∀ h : Ω → ℝ≥0∞, Measurable[ℱ i] h → h ≤ 1 →
    (P.trim (ℱ.le i)).withDensity h ≪ P'.trim (ℱ.le i) →
    (P.trim (ℱ.le i)).withDensity (1 - h) ≪ P''.trim (ℱ.le i) →
    forkConvexComb (ℱ.le i) h P P' P'' ∈ S

/-- The definition of fork-convexity. -/
theorem isForkConvex_iff : IsForkConvex ℱ S ↔ ∀ P ∈ S, ∀ P' ∈ S, ∀ P'' ∈ S, ∀ i, ∀ h : Ω → ℝ≥0∞,
    Measurable[ℱ i] h → h ≤ 1 → (P.trim (ℱ.le i)).withDensity h ≪ P'.trim (ℱ.le i) →
    (P.trim (ℱ.le i)).withDensity (1 - h) ≪ P''.trim (ℱ.le i) →
    forkConvexComb (ℱ.le i) h P P' P'' ∈ S :=
  Iff.rfl

/-- **Fork-convexity without weights.** A set `S` of finite measures is fork-convex exactly when,
for `P`, `P'` and `P''` in `S` and `ℱ i`-measurable densities `g'` and `g''`, it contains the
measure `P'.withDensity g' + P''.withDensity g''` as soon as that measure agrees with `P` on `ℱ i`.
-/
theorem isForkConvex_iff_withDensity_add_mem (hS : ∀ P ∈ S, IsFiniteMeasure P) :
    IsForkConvex ℱ S ↔ ∀ P ∈ S, ∀ P' ∈ S, ∀ P'' ∈ S, ∀ i, ∀ g' g'' : Ω → ℝ≥0∞,
      Measurable[ℱ i] g' → Measurable[ℱ i] g'' →
      (P'.withDensity g' + P''.withDensity g'').trim (ℱ.le i) = P.trim (ℱ.le i) →
      P'.withDensity g' + P''.withDensity g'' ∈ S := by
  refine ⟨fun hS' P hP P' hP' P'' hP'' i g' g'' hg' hg'' h_trim ↦ ?_,
    fun hS' P hP P' hP' P'' hP'' i h hh hh1 hP'h hP''h ↦ ?_⟩
  all_goals have := hS P hP; have := hS P' hP'; have := hS P'' hP''
  · obtain ⟨h, hh, hh1, h', h'', h_eq⟩ := exists_forkConvexComb_eq (ℱ.le i) hg' hg'' h_trim
    exact h_eq ▸ hS' P hP P' hP' P'' hP'' i h hh hh1 h' h''
  · have h_trim := trim_forkConvexComb (ℱ.le i) hh hh1 hP'h hP''h
    rw [forkConvexComb_def] at h_trim ⊢
    exact hS' P hP P' hP' P'' hP'' i _ _ (Measure.measurable_rnDeriv _ _)
      (Measure.measurable_rnDeriv _ _) h_trim

/-- **Fork-convex sets are stable under pasting.** Let `S` be a fork-convex set of finite measures,
let `P₁`, `P₂` and `Q` be in `S`, and let `A` be an event of `ℱ i` such that, on `ℱ i`, `P₁`
dominates `Q` inside `A` and `P₂` dominates `Q` outside `A`. Then `S` contains the measure that
agrees with `Q` on `ℱ i` and continues with `P₁` on `A` and with `P₂` on its complement: its
restrictions to `A` and to `Aᶜ` have `ℱ i`-measurable densities with respect to `P₁` and `P₂`. -/
theorem IsForkConvex.exists_withDensity_eq_restrict (hS : IsForkConvex ℱ S)
    (hfin : ∀ P ∈ S, IsFiniteMeasure P) {P₁ P₂ Q : Measure Ω} (hP₁ : P₁ ∈ S) (hP₂ : P₂ ∈ S)
    (hQ : Q ∈ S) {i : ι} {A : Set Ω} (hA : MeasurableSet[ℱ i] A)
    (h₁ : (Q.trim (ℱ.le i)).restrict A ≪ P₁.trim (ℱ.le i))
    (h₂ : (Q.trim (ℱ.le i)).restrict Aᶜ ≪ P₂.trim (ℱ.le i)) :
    ∃ P ∈ S, P.trim (ℱ.le i) = Q.trim (ℱ.le i) ∧
      (∃ g, Measurable[ℱ i] g ∧ P₁.withDensity g = P.restrict A) ∧
      ∃ g, Measurable[ℱ i] g ∧ P₂.withDensity g = P.restrict Aᶜ := by
  have := hfin P₁ hP₁
  have := hfin P₂ hP₂
  have := hfin Q hQ
  have hm := ℱ.le i
  set g₁ := ((Q.trim hm).restrict A).rnDeriv (P₁.trim hm)
  set g₂ := ((Q.trim hm).restrict Aᶜ).rnDeriv (P₂.trim hm)
  have hg₁ : Measurable[ℱ i] g₁ := Measure.measurable_rnDeriv _ _
  have hg₂ : Measurable[ℱ i] g₂ := Measure.measurable_rnDeriv _ _
  have hν₁ : (P₁.withDensity g₁).trim hm = (Q.trim hm).restrict A := by
    rw [trim_withDensity hm hg₁, Measure.withDensity_rnDeriv_eq _ _ h₁]
  have hν₂ : (P₂.withDensity g₂).trim hm = (Q.trim hm).restrict Aᶜ := by
    rw [trim_withDensity hm hg₂, Measure.withDensity_rnDeriv_eq _ _ h₂]
  have h_trim : (P₁.withDensity g₁ + P₂.withDensity g₂).trim hm = Q.trim hm := by
    rw [trim_add, hν₁, hν₂, Measure.restrict_add_restrict_compl hA]
  -- each part is carried by its side of the event
  have hν₁A : P₁.withDensity g₁ Aᶜ = 0 := by
    rw [← trim_measurableSet_eq hm hA.compl, hν₁, Measure.restrict_apply hA.compl]
    simp
  have hν₂A : P₂.withDensity g₂ A = 0 := by
    rw [← trim_measurableSet_eq hm hA, hν₂, Measure.restrict_apply hA]
    simp
  refine ⟨_, (isForkConvex_iff_withDensity_add_mem hfin).1 hS Q hQ P₁ hP₁ P₂ hP₂ i g₁ g₂ hg₁ hg₂
    h_trim, h_trim, ⟨g₁, hg₁, ?_⟩, g₂, hg₂, ?_⟩
  · rw [Measure.restrict_add, Measure.restrict_eq_zero.2 hν₂A, add_zero,
      Measure.restrict_eq_self_of_ae_mem ((measure_eq_zero_iff_ae_notMem.1 hν₁A).mono
        fun _ ↦ notMem_compl_iff.1)]
  · rw [Measure.restrict_add, Measure.restrict_eq_zero.2 hν₁A, zero_add,
      Measure.restrict_eq_self_of_ae_mem ((measure_eq_zero_iff_ae_notMem.1 hν₂A).mono
        fun _ ↦ mem_compl)]

/-- If the measure of density `h` is dominated by `μ`, so is the restriction to the set where `h`
does not vanish, written with the density `1 - 𝟙{h = 0}`. -/
private lemma absolutelyContinuous_withDensity_one_sub_indicator {μ ν : Measure Ω}
    (hh : Measurable h) (hμ : ν.withDensity h ≪ μ) :
    ν.withDensity (1 - {ω | h ω = 0}.indicator 1) ≪ μ := by
  have hk : Measurable (1 - {ω | h ω = 0}.indicator (1 : Ω → ℝ≥0∞)) :=
    (measurable_const (a := (1 : ℝ≥0∞))).sub
      (measurable_one.indicator (hh (measurableSet_singleton 0)))
  refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
  have h0 := (withDensity_apply_eq_zero hh).1 (hμ hs)
  refine (withDensity_apply_eq_zero hk).2 (measure_mono_null (inter_subset_inter_left s ?_) h0)
  intro ω hω
  rw [mem_ofPred_eq] at hω ⊢
  exact fun h' ↦ hω (by simp [h'])

/-- A fork-convex combination of three measures in two steps, each with two measures: with `Q` the
measure that follows `P` where `h` vanishes and forks to `P'` elsewhere, it is the combination of
`Q`, `Q` and `P''`. -/
private lemma forkConvexComb_forkConvexComb (hm : m ≤ mΩ) [IsFiniteMeasure P] [IsFiniteMeasure P']
    (hh : Measurable[m] h) (hh1 : h ≤ 1) (h' : (P.trim hm).withDensity h ≪ P'.trim hm) :
    forkConvexComb hm h (forkConvexComb hm ({ω | h ω = 0}.indicator 1) P P P')
      (forkConvexComb hm ({ω | h ω = 0}.indicator 1) P P P') P'' =
      forkConvexComb hm h P P' P'' := by
  set k : Ω → ℝ≥0∞ := {ω | h ω = 0}.indicator 1 with hk_def
  have hk : Measurable[m] k :=
    Measurable.indicator (measurable_const : Measurable[m] fun _ ↦ (1 : ℝ≥0∞))
      (hh (measurableSet_singleton 0))
  have hk1 : k ≤ 1 := indicator_le_self _ _
  have hk' : Measurable[m] (1 - k) := (measurable_const (a := (1 : ℝ≥0∞))).sub hk
  have hh_top (ω : Ω) : h ω ≠ ∞ := ((hh1 ω).trans_lt ENNReal.one_lt_top).ne
  have hkP' := absolutelyContinuous_withDensity_one_sub_indicator hh h'
  have := isFiniteMeasure_withDensity_of_le_one (μ := P.trim hm)
    (h := 1 - k) (.of_forall fun _ ↦ tsub_le_self)
  rw [forkConvexComb_def, trim_forkConvexComb hm hk hk1 (withDensity_absolutelyContinuous _ _) hkP',
    forkConvexComb_def hm h P P' P'']
  congr 1
  rw [withDensity_congr_ae (g := h) ?_, forkConvexComb_def, withDensity_add_measure,
    ← withDensity_mul _ ((Measure.measurable_rnDeriv _ _).mono hm le_rfl) (hh.mono hm le_rfl),
    ← withDensity_mul _ ((Measure.measurable_rnDeriv _ _).mono hm le_rfl) (hh.mono hm le_rfl)]
  · have h_zero : (((P.trim hm).withDensity k).rnDeriv (P.trim hm)) * h =ᵐ[P] 0 := by
      filter_upwards [ae_eq_of_ae_eq_trim (Measure.rnDeriv_withDensity (P.trim hm) hk)] with ω hω
      rw [Pi.mul_apply, hω]
      by_cases h0 : h ω = 0 <;> simp [hk_def, h0]
    have h_mul : (1 - k) * h = h := by
      ext ω
      by_cases h0 : h ω = 0 <;> simp [hk_def, h0]
    have h_density := Measure.rnDeriv_withDensity_left (μ := (P.trim hm).withDensity (1 - k))
      (ν := P'.trim hm) hh.aemeasurable (ae_of_all _ hh_top)
    rw [← withDensity_mul _ hk' hh, h_mul] at h_density
    rw [withDensity_congr_ae h_zero, withDensity_zero, zero_add]
    refine withDensity_congr_ae ?_
    filter_upwards [ae_eq_of_ae_eq_trim h_density] with ω hω
    rw [hω, Pi.mul_apply, mul_comm]
  · refine ae_eq_of_ae_eq_trim (hm := hm) ?_
    rw [trim_forkConvexComb hm hk hk1 (withDensity_absolutelyContinuous _ _) hkP']
    exact Measure.rnDeriv_withDensity _ hh

/-- **Fork-convexity with two laws** [RRLK22, Definition 10]. A set of finite measures is
fork-convex exactly when it contains the combinations of `P`, `P` and `Q`, for `P` and `Q` in the
set: the measures that follow `P` up to time `i`, and then `P` with weight `h` and `Q` with weight
`1 - h`. -/
theorem isForkConvex_iff_forkConvexComb_self_mem (hS : ∀ P ∈ S, IsFiniteMeasure P) :
    IsForkConvex ℱ S ↔ ∀ P ∈ S, ∀ Q ∈ S, ∀ i, ∀ h : Ω → ℝ≥0∞, Measurable[ℱ i] h → h ≤ 1 →
      (P.trim (ℱ.le i)).withDensity (1 - h) ≪ Q.trim (ℱ.le i) →
      forkConvexComb (ℱ.le i) h P P Q ∈ S := by
  classical
  refine ⟨fun hS' P hP Q hQ i h hh hh1 hQh ↦ hS' P hP P hP Q hQ i h hh hh1
    (withDensity_absolutelyContinuous _ _) hQh, fun H P hP P' hP' P'' hP'' i h hh hh1 h' h'' ↦ ?_⟩
  have := hS P hP
  have := hS P' hP'
  have := hS P'' hP''
  -- first follow `P'` where `h` does not vanish, then mix with `P''`
  have hs : MeasurableSet[ℱ i] {ω | h ω = 0} := hh (measurableSet_singleton 0)
  have hk : Measurable[ℱ i] ({ω | h ω = 0}.indicator (1 : Ω → ℝ≥0∞)) :=
    Measurable.indicator (measurable_const : Measurable[ℱ i] fun _ ↦ (1 : ℝ≥0∞)) hs
  have hk1 : {ω | h ω = 0}.indicator (1 : Ω → ℝ≥0∞) ≤ 1 := indicator_le_self _ _
  have hkP' := absolutelyContinuous_withDensity_one_sub_indicator hh h'
  have hQ := H P hP P' hP' i _ hk hk1 hkP'
  have hQ_trim := trim_forkConvexComb (ℱ.le i) hk hk1 (withDensity_absolutelyContinuous _ _) hkP'
  rw [← forkConvexComb_forkConvexComb (ℱ.le i) hh hh1]
  · exact H _ hQ P'' hP'' i h hh hh1 (hQ_trim ▸ h'')
  · exact h'

/-- An intersection of fork-convex sets is fork-convex. -/
theorem isForkConvex_sInter {𝒯 : Set (Set (Measure Ω))} (h𝒯 : ∀ T ∈ 𝒯, IsForkConvex ℱ T) :
    IsForkConvex ℱ (⋂₀ 𝒯) :=
  fun P hP P' hP' P'' hP'' i h hh hh1 h' h'' T hT ↦
    h𝒯 T hT P (hP T hT) P' (hP' T hT) P'' (hP'' T hT) i h hh hh1 h' h''

/-- The empty set is fork-convex. -/
@[simp]
theorem isForkConvex_empty : IsForkConvex ℱ ∅ := fun _ hP ↦ absurd hP (notMem_empty _)

/-- The set of all measures is fork-convex. -/
@[simp]
theorem isForkConvex_univ : IsForkConvex ℱ univ := fun _ _ _ _ _ _ _ _ _ _ _ _ ↦ mem_univ _

/-- The set of the finite measures is fork-convex. -/
theorem isForkConvex_setOf_isFiniteMeasure : IsForkConvex ℱ {P | IsFiniteMeasure P} := by
  intro P hP P' hP' P'' hP'' i h hh hh1 h' h''
  rw [mem_ofPred_eq] at hP hP' hP''
  rw [mem_ofPred_eq, ← isFiniteMeasure_trim_iff (ℱ.le i),
    trim_forkConvexComb (ℱ.le i) hh hh1 h' h'']
  infer_instance

/-- The set of the measures locally dominated by `R` along the filtration is fork-convex. -/
theorem isForkConvex_setOf_trim_absolutelyContinuous (R : Measure Ω) :
    IsForkConvex ℱ {P | ∀ i, P.trim (ℱ.le i) ≪ R.trim (ℱ.le i)} := by
  intro P _ P' hP' P'' hP'' i h _ _ _ _ j
  rw [forkConvexComb_def, trim_add]
  exact .add_left (((withDensity_absolutelyContinuous _ _).trim (ℱ.le j)).trans (hP' j))
    (((withDensity_absolutelyContinuous _ _).trim (ℱ.le j)).trans (hP'' j))

/-- The set of the measures for which a given set is null is fork-convex. -/
theorem isForkConvex_setOf_measure_eq_zero (s : Set Ω) :
    IsForkConvex ℱ {P | P s = 0} := by
  intro P _ P' hP' P'' hP'' i h _ _ _ _
  rw [mem_ofPred_eq, forkConvexComb_def, add_apply, withDensity_absolutelyContinuous _ _ hP',
    withDensity_absolutelyContinuous _ _ hP'', add_zero]

/-- The set of the probability measures is fork-convex. -/
theorem isForkConvex_setOf_isProbabilityMeasure :
    IsForkConvex ℱ {P | IsProbabilityMeasure P} := by
  intro P hP P' hP' P'' hP'' i h hh hh1 h' h''
  rw [mem_ofPred_eq] at hP hP' hP''
  rwa [mem_ofPred_eq, ← isProbabilityMeasure_trim_iff (ℱ.le i),
    trim_forkConvexComb (ℱ.le i) hh hh1 h' h'', isProbabilityMeasure_trim_iff]

/-- **Fork-convex sets are convex.** If the σ-algebra of some time `i` is trivial, a fork-convex set
of probability measures is convex. -/
theorem IsForkConvex.convex (hS : ∀ P ∈ S, IsProbabilityMeasure P) {i : ι} (hi : ℱ i = ⊥)
    (h : IsForkConvex ℱ S) : Convex ℝ≥0∞ S := by
  intro P hP Q hQ a b _ _ hab
  have := hS P hP
  have := hS Q hQ
  rw [← withDensity_const, ← withDensity_const]
  have hS' : ∀ P ∈ S, IsFiniteMeasure P := fun P hP ↦ by have := hS P hP; infer_instance
  refine (isForkConvex_iff_withDensity_add_mem hS').1 h P hP P hP Q hQ i _ _ measurable_const
    measurable_const ?_
  refine @Measure.ext Ω (ℱ i) _ _ fun s hs ↦ ?_
  rw [trim_measurableSet_eq _ hs, trim_measurableSet_eq _ hs]
  rw [hi, MeasurableSpace.measurableSet_bot_iff] at hs
  rcases hs with rfl | rfl <;> simp [hab]

/-! ### The fork-convex hull -/

/-- The **fork-convex hull** of a set of measures, the smallest fork-convex set that contains it
[RRLK22, Definition 11], as a closure operator whose closed sets are the fork-convex sets. -/
def forkConvexHull (ℱ : Filtration ι mΩ) : ClosureOperator (Set (Measure Ω)) :=
  .ofCompletePred (IsForkConvex ℱ) fun _ ↦ isForkConvex_sInter

/-- A set lies in its fork-convex hull. -/
theorem subset_forkConvexHull (ℱ : Filtration ι mΩ) (S : Set (Measure Ω)) :
    S ⊆ forkConvexHull ℱ S :=
  (forkConvexHull ℱ).le_closure S

/-- The fork-convex hull is fork-convex. -/
theorem isForkConvex_forkConvexHull (ℱ : Filtration ι mΩ) (S : Set (Measure Ω)) :
    IsForkConvex ℱ (forkConvexHull ℱ S) :=
  (forkConvexHull ℱ).isClosed_closure S

/-- The fork-convex hull of `S` lies in every fork-convex set that contains `S`. -/
theorem forkConvexHull_min (hST : S ⊆ T) (hT : IsForkConvex ℱ T) : forkConvexHull ℱ S ⊆ T :=
  (forkConvexHull ℱ).closure_min hST hT

/-- A measure belongs to the fork-convex hull of `S` exactly when it belongs to every fork-convex
set that contains `S`. -/
theorem mem_forkConvexHull_iff :
    P ∈ forkConvexHull ℱ S ↔ ∀ T, S ⊆ T → IsForkConvex ℱ T → P ∈ T :=
  ⟨fun hP _ hST hT ↦ forkConvexHull_min hST hT hP,
    fun h ↦ h _ (subset_forkConvexHull ℱ S) (isForkConvex_forkConvexHull ℱ S)⟩

/-- The fork-convex hull grows with the set. -/
@[gcongr]
theorem forkConvexHull_mono (hST : S ⊆ T) : forkConvexHull ℱ S ⊆ forkConvexHull ℱ T :=
  (forkConvexHull ℱ).monotone hST

/-- A set is equal to its fork-convex hull exactly when it is fork-convex. -/
theorem forkConvexHull_eq_self_iff : forkConvexHull ℱ S = S ↔ IsForkConvex ℱ S :=
  (forkConvexHull ℱ).isClosed_iff.symm

/-- The members of the fork-convex hull of a set of finite measures are finite measures. -/
theorem isFiniteMeasure_of_mem_forkConvexHull (hS : ∀ P ∈ S, IsFiniteMeasure P) :
    ∀ P ∈ forkConvexHull ℱ S, IsFiniteMeasure P :=
  fun _ hP ↦ forkConvexHull_min (T := {P | IsFiniteMeasure P}) hS
    isForkConvex_setOf_isFiniteMeasure hP

/-- The members of the fork-convex hull of a set of probability measures are probability
measures. -/
theorem isProbabilityMeasure_of_mem_forkConvexHull (hS : ∀ P ∈ S, IsProbabilityMeasure P) :
    ∀ P ∈ forkConvexHull ℱ S, IsProbabilityMeasure P :=
  fun _ hP ↦ forkConvexHull_min (T := {P | IsProbabilityMeasure P}) hS
    isForkConvex_setOf_isProbabilityMeasure hP

/-! ### Local closure in total variation -/

/-- The **local closure in total variation** of a set `S` of measures: the measures `P` such that,
for every time `i` and `ε > 0`, some member of `S` is within `ε` of `P` in total variation on `ℱ i`.
The member may depend on the time. -/
def localTVClosure (ℱ : Filtration ι mΩ) (S : Set (Measure Ω)) : Set (Measure Ω) :=
  {P | ∀ i, ∀ ε > 0, ∃ Q ∈ S, etvDist (Q.trim (ℱ.le i)) (P.trim (ℱ.le i)) < ε}

/-- Membership in the local closure in total variation. -/
theorem mem_localTVClosure_iff : P ∈ localTVClosure ℱ S ↔
    ∀ i, ∀ ε > 0, ∃ Q ∈ S, etvDist (Q.trim (ℱ.le i)) (P.trim (ℱ.le i)) < ε :=
  Iff.rfl

/-- A set of finite measures lies in its local closure in total variation. -/
theorem subset_localTVClosure (hS : ∀ P ∈ S, IsFiniteMeasure P) : S ⊆ localTVClosure ℱ S :=
  fun P hP _ _ hε ↦ ⟨P, hP, by have := hS P hP; rwa [etvDist_self]⟩

/-- The local closure in total variation grows with the set. -/
@[gcongr]
theorem localTVClosure_mono (hST : S ⊆ T) : localTVClosure ℱ S ⊆ localTVClosure ℱ T :=
  fun _ hP i ε hε ↦ (hP i ε hε).imp fun _ hQ ↦ ⟨hST hQ.1, hQ.2⟩

/-- The local closure in total variation is idempotent. -/
@[simp]
theorem localTVClosure_localTVClosure :
    localTVClosure ℱ (localTVClosure ℱ S) = localTVClosure ℱ S := by
  refine Subset.antisymm (fun P hP i ε hε ↦ ?_) fun P hP i ε hε ↦ ?_
  · obtain ⟨Q, hQ, hQP⟩ := hP i (ε / 2) (ENNReal.half_pos hε.ne')
    obtain ⟨R, hR, hRQ⟩ := hQ i (ε / 2) (ENNReal.half_pos hε.ne')
    refine ⟨R, hR, (etvDist_triangle _ (Q.trim (ℱ.le i)) _).trans_lt ?_⟩
    exact (ENNReal.add_lt_add hRQ hQP).trans_eq (ENNReal.add_halves ε)
  · obtain ⟨Q, -, hQ⟩ := hP i ⊤ ENNReal.zero_lt_top
    have := (etvDist_lt_top_iff.1 hQ).2
    exact ⟨P, hP, by rwa [etvDist_self]⟩

/-- The members of a local closure in total variation, for a nonempty set of times, are finite
measures. -/
theorem isFiniteMeasure_of_mem_localTVClosure [Nonempty ι] (hP : P ∈ localTVClosure ℱ S) :
    IsFiniteMeasure P := by
  inhabit ι
  obtain ⟨Q, -, hQ⟩ := hP default ⊤ ENNReal.zero_lt_top
  exact (isFiniteMeasure_trim_iff _).1 (etvDist_lt_top_iff.1 hQ).2

/-- The members of the local closure in total variation of a set of probability measures, for a
nonempty set of times, are probability measures. -/
theorem isProbabilityMeasure_of_mem_localTVClosure [Nonempty ι]
    (hS : ∀ P ∈ S, IsProbabilityMeasure P) : ∀ P ∈ localTVClosure ℱ S, IsProbabilityMeasure P := by
  intro P hP
  inhabit ι
  have := isProbabilityMeasure_of_forall_exists_etvDist_lt
    (S := (fun Q : Measure Ω ↦ Q.trim (ℱ.le default)) '' S) (Q := P.trim (ℱ.le default))
    (by
      rintro _ ⟨Q, hQ, rfl⟩
      exact (isProbabilityMeasure_trim_iff _).2 (hS Q hQ))
    (fun ε hε ↦ by simpa using hP default ε hε)
  exact (isProbabilityMeasure_trim_iff _).1 this

/-- **The local closure through sequences.** For a filtration indexed by `ℕ`, a measure `P` belongs
to the local closure of `S` in total variation exactly when one sequence of members of `S` tends to
`P` in total variation on the σ-algebra of every time. -/
theorem mem_localTVClosure_iff_exists_seq {ℱ : Filtration ℕ mΩ} :
    P ∈ localTVClosure ℱ S ↔ ∃ Q : ℕ → Measure Ω, (∀ k, Q k ∈ S) ∧
      ∀ n, Tendsto (fun k ↦ etvDist ((Q k).trim (ℱ.le n)) (P.trim (ℱ.le n))) atTop (𝓝 0) := by
  refine ⟨fun hP ↦ ?_, fun ⟨Q, hQ, hlim⟩ n ε hε ↦ ?_⟩
  · choose Q hQ hQP using fun k : ℕ ↦ hP k (k : ℝ≥0∞)⁻¹ (by simp)
    refine ⟨Q, hQ, fun n ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ENNReal.tendsto_inv_nat_nhds_zero (.of_forall fun _ ↦ zero_le) ?_⟩
    filter_upwards [eventually_ge_atTop n] with k hk
    refine le_trans ?_ (hQP k).le
    simpa only [trim_trim] using
      etvDist_trim_le ((Q k).trim (ℱ.le k)) (P.trim (ℱ.le k)) (ℱ.mono hk)
  · obtain ⟨k, hk⟩ := ((hlim n).eventually (gt_mem_nhds hε)).exists
    exact ⟨Q k, hQ k, hk⟩

/-- **The members of the local closure as setwise limits.** For a filtration indexed by `ℕ`, a
member of the local closure of `S` in total variation is the limit of a sequence of members of `S`
on every set that belongs to the σ-algebra of some time. -/
theorem exists_seq_tendsto_measure_of_mem_localTVClosure {ℱ : Filtration ℕ mΩ}
    (hP : P ∈ localTVClosure ℱ S) : ∃ Q : ℕ → Measure Ω, (∀ k, Q k ∈ S) ∧
      ∀ n s, MeasurableSet[ℱ n] s → Tendsto (fun k ↦ Q k s) atTop (𝓝 (P s)) := by
  obtain ⟨Q, hQ, hQP⟩ := mem_localTVClosure_iff_exists_seq.1 hP
  refine ⟨Q, hQ, fun n s hs ↦ ?_⟩
  simpa only [trim_measurableSet_eq (ℱ.le n) hs]
    using tendsto_measure_of_tendsto_etvDist (hQP n) hs

/-- A set of `ℱ i` that is null for every member of `S` is null for every member of the local
closure of `S` in total variation. -/
theorem measure_eq_zero_of_mem_localTVClosure (hP : P ∈ localTVClosure ℱ S) {i : ι} {s : Set Ω}
    (hs : MeasurableSet[ℱ i] s) (hS : ∀ Q ∈ S, Q s = 0) : P s = 0 := by
  refine nonpos_iff_eq_zero.1 (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  obtain ⟨Q, hQ, hQP⟩ := hP i ε hε
  simpa [trim_measurableSet_eq _ hs, hS Q hQ] using measure_le_add_of_etvDist_le hs hQP.le

/-- If the members of `S` are dominated by `R` on `ℱ i`, so are the members of the local closure of
`S` in total variation. -/
theorem trim_absolutelyContinuous_of_mem_localTVClosure (hP : P ∈ localTVClosure ℱ S) {i : ι}
    (hS : ∀ Q ∈ S, Q.trim (ℱ.le i) ≪ R.trim (ℱ.le i)) : P.trim (ℱ.le i) ≪ R.trim (ℱ.le i) := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hRs ↦ ?_
  rw [trim_measurableSet_eq _ hs]
  exact measure_eq_zero_of_mem_localTVClosure hP hs fun Q hQ ↦
    (trim_measurableSet_eq _ hs).symm.trans (hS Q hQ hRs)

/-- **The local closure through densities.** Let the finite measure `P` and the members of `S`,
finite measures, be dominated on every `ℱ i` by a measure `R` that is σ-finite there. Then `P`
belongs to the local closure of `S` in total variation exactly when, at every time, its density with
respect to `R` is a limit in mean of densities of members of `S`: the closure of [RRLK22, Definition
11]. -/
theorem mem_localTVClosure_iff_lintegral_rnDeriv [∀ i, SigmaFinite (R.trim (ℱ.le i))]
    [IsFiniteMeasure P] (hS : ∀ Q ∈ S, IsFiniteMeasure Q)
    (hSR : ∀ Q ∈ S, ∀ i, Q.trim (ℱ.le i) ≪ R.trim (ℱ.le i))
    (hPR : ∀ i, P.trim (ℱ.le i) ≪ R.trim (ℱ.le i)) :
    P ∈ localTVClosure ℱ S ↔ ∀ i, ∀ ε > 0, ∃ Q ∈ S,
      ∫⁻ ω, ‖((Q.trim (ℱ.le i)).rnDeriv (R.trim (ℱ.le i)) ω).toReal -
        ((P.trim (ℱ.le i)).rnDeriv (R.trim (ℱ.le i)) ω).toReal‖ₑ ∂R.trim (ℱ.le i) < ε := by
  refine forall₃_congr fun i ε _ ↦ exists_congr fun Q ↦ and_congr_right fun hQ ↦ ?_
  have := hS Q hQ
  rw [etvDist_eq_lintegral_eNorm_toReal_rnDeriv_sub (hSR Q hQ i) (hPR i)]

/-! ### The closed fork-convex hull -/

/-- The **closed fork-convex hull** of a set of measures: the local closure in total variation of
its fork-convex hull [RRLK22, Definition 11]. -/
def closedForkConvexHull (ℱ : Filtration ι mΩ) (S : Set (Measure Ω)) : Set (Measure Ω) :=
  localTVClosure ℱ (forkConvexHull ℱ S)

/-- The closed fork-convex hull is the local closure in total variation of the fork-convex hull. -/
theorem closedForkConvexHull_def (ℱ : Filtration ι mΩ) (S : Set (Measure Ω)) :
    closedForkConvexHull ℱ S = localTVClosure ℱ (forkConvexHull ℱ S) :=
  (rfl)

/-- The fork-convex hull of a set of finite measures lies in the closed hull. -/
theorem forkConvexHull_subset_closedForkConvexHull (hS : ∀ P ∈ S, IsFiniteMeasure P) :
    forkConvexHull ℱ S ⊆ closedForkConvexHull ℱ S :=
  subset_localTVClosure (isFiniteMeasure_of_mem_forkConvexHull hS)

/-- A set of finite measures lies in its closed fork-convex hull. -/
theorem subset_closedForkConvexHull (hS : ∀ P ∈ S, IsFiniteMeasure P) :
    S ⊆ closedForkConvexHull ℱ S :=
  (subset_forkConvexHull ℱ S).trans (forkConvexHull_subset_closedForkConvexHull hS)

/-- The closed fork-convex hull of `S` lies in every fork-convex set that contains `S` and its own
local closure in total variation. -/
theorem closedForkConvexHull_min (hST : S ⊆ T) (hT : IsForkConvex ℱ T)
    (hT' : localTVClosure ℱ T ⊆ T) : closedForkConvexHull ℱ S ⊆ T :=
  (localTVClosure_mono (forkConvexHull_min hST hT)).trans hT'

/-- The closed fork-convex hull grows with the set. -/
@[gcongr]
theorem closedForkConvexHull_mono (hST : S ⊆ T) :
    closedForkConvexHull ℱ S ⊆ closedForkConvexHull ℱ T :=
  localTVClosure_mono (forkConvexHull_mono hST)

/-- The closed fork-convex hull is equal to its local closure in total variation. -/
@[simp]
theorem localTVClosure_closedForkConvexHull :
    localTVClosure ℱ (closedForkConvexHull ℱ S) = closedForkConvexHull ℱ S :=
  localTVClosure_localTVClosure

/-- A set of `ℱ i` that is null for every member of `S` is null for every member of the closed
fork-convex hull of `S`. -/
theorem measure_eq_zero_of_mem_closedForkConvexHull (hP : P ∈ closedForkConvexHull ℱ S) {i : ι}
    {s : Set Ω} (hs : MeasurableSet[ℱ i] s) (hS : ∀ Q ∈ S, Q s = 0) : P s = 0 :=
  measure_eq_zero_of_mem_localTVClosure hP hs fun _ hQ ↦
    forkConvexHull_min (T := {P | P s = 0}) hS (isForkConvex_setOf_measure_eq_zero s) hQ

/-- The members of the closed fork-convex hull of a set of probability measures, for a nonempty set
of times, are probability measures. -/
theorem isProbabilityMeasure_of_mem_closedForkConvexHull [Nonempty ι]
    (hS : ∀ P ∈ S, IsProbabilityMeasure P) :
    ∀ P ∈ closedForkConvexHull ℱ S, IsProbabilityMeasure P :=
  isProbabilityMeasure_of_mem_localTVClosure (isProbabilityMeasure_of_mem_forkConvexHull hS)

end ProbabilityTheory
