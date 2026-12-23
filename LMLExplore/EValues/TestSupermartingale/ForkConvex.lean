/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.TestSupermartingale.SequentialNull
public import LMLExplore.Probability.Martingale.ForkConvex
import LMLExplore.MeasureTheory.Measure.Trim
import LMLExplore.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.UniformOn
import TauCeti.MeasureTheory.Measure.TotalVariation.Map

/-!
# Fork-convexity of sequential nulls, and the closed fork-convex hull of an i.i.d. null

Two results locate the fork-convex hull of the i.i.d. null `iidNull N` of a one-step null `N`, for
the coordinates and the filtration `Filtration.piLT` of the strict past.

A sequential null, the set of the laws under which every observation has a conditional law given the
past in a one-step null, is fork-convex when the one-step nulls are convex and depend measurably on
the past, and each observation is known at the next time. So, for a convex measurable set `N` of
probability measures, the fork-convex hull of `iidNull N` lies in the sequential null of `N`.

The closed fork-convex hull can be much larger than the i.i.d. null. On a finite alphabet, if `N`
contains every law that charges every point, then the closed fork-convex hull of `iidNull N` is the
set of all probability measures on sequences. For the alphabet `Bool` and the Bernoulli laws of
parameters in `(0, 1)`, this is [RRLK22, Theorem 17]. Since a process that is a supermartingale
under the members of a null is one under those of the closed fork-convex hull, and the hull contains
the point masses, every nonnegative supermartingale under these i.i.d. laws is nonincreasing along
every sequence, and every test supermartingale is at most `1` everywhere.

## Main statements

* `ProbabilityTheory.isForkConvex_sequentialNull`: fork-convexity of sequential nulls.
* `ProbabilityTheory.forkConvexHull_iidNull_subset_sequentialNull`: the fork-convex hull of an
  i.i.d. null lies in its sequential null.
* `ProbabilityTheory.closedForkConvexHull_iidNull_eq_setOf_isProbabilityMeasure`: on a finite
  alphabet, the closed fork-convex hull of the i.i.d. laws is the set of all laws, if every law that
  charges every point is in the one-step null.
* `ProbabilityTheory.IsENNSupermartingale.antitone_of_iidNull_of_finite`,
  `ProbabilityTheory.IsTestSupermartingale.le_one_of_iidNull_of_finite`: the nonnegative
  supermartingales for these i.i.d. laws are nonincreasing, and the test supermartingales are at
  most `1`.

## Implementation notes

The measurability of the one-step nulls in `ProbabilityTheory.isForkConvex_sequentialNull` is used
at the times after the fork: the conditional laws under `P'` lie in the one-step null `P'`-almost
surely, and this passes to the fork-convex combination, which on the past is only compared with `P'`
through a density on `ℱ k`, for properties that define a set of `ℱ k`.

`ProbabilityTheory.IsENNSupermartingale.antitone_of_iidNull` has the same conclusion as
`ProbabilityTheory.IsENNSupermartingale.antitone_of_iidNull_of_finite` on any alphabet, for a convex
one-step null that contains the point masses. The one-step null here need not contain any point
mass.

The closed hull is computed as follows. A law `P` that charges every cylinder agrees on the first
`n` terms with a member of the hull, by induction on `n`: after each past of length `n`, one at a
time, fork to the i.i.d. law of the conditional law of the next term under `P`. A mixture with a
small weight on the i.i.d. law of the uniform law approximates every law by one that charges every
cylinder.

## References

* [RRLK22] A. Ramdas, J. Ruf, M. Larsson and W. M. Koolen, *Testing exchangeability: fork-convexity,
  supermartingales and e-processes*, Int. J. Approx. Reason. 141 (2022), arXiv:2102.00630.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Sequential nulls -/

section SequentialNull

variable {Ω 𝓧 : Type*} {mΩ : MeasurableSpace Ω} {m𝓧 : MeasurableSpace 𝓧} {ℱ : Filtration ℕ mΩ}
  {X : ℕ → Ω → 𝓧} {S₁ : ℕ → Ω → Set (Measure 𝓧)} {N : Set (Measure 𝓧)}

/-- **Sequential nulls with convex one-step nulls are fork-convex.** Let the observations `X k` be
`ℱ (k + 1)`-measurable, and let the one-step nulls `S₁ k ω` be convex sets of measures that depend
measurably on the past: `{(ω, μ) | μ ∈ S₁ k ω}` is measurable for `ℱ k` and the σ-algebra of the
measures on `𝓧`. Then the sequential null `sequentialNull S₁ X ℱ` is fork-convex. -/
theorem isForkConvex_sequentialNull (hX : ∀ k, Measurable[ℱ (k + 1)] (X k))
    (hS₁ : ∀ k, MeasurableSet[(ℱ k).prod inferInstance] {p : Ω × Measure 𝓧 | p.2 ∈ S₁ k p.1})
    (hconv : ∀ k ω, Convex ℝ≥0∞ (S₁ k ω)) : IsForkConvex ℱ (sequentialNull S₁ X ℱ) := by
  have hprob : ∀ P ∈ sequentialNull S₁ X ℱ, IsProbabilityMeasure P :=
    fun _ ↦ isProbabilityMeasure_of_mem_sequentialNull
  refine (isForkConvex_iff_withDensity_add_mem fun P hP ↦ have := hprob P hP; inferInstance).2 ?_
  intro P hP P' hP' P'' hP'' n g' g'' hg' hg'' h_trim
  have hP_prob := hprob P hP
  have := hprob P' hP'
  have := hprob P'' hP''
  have hR : IsProbabilityMeasure (P'.withDensity g' + P''.withDensity g'') :=
    (isProbabilityMeasure_trim_iff _).1
      (h_trim ▸ (isProbabilityMeasure_trim_iff (ℱ.le n)).2 hP_prob)
  have hXm (k : ℕ) : Measurable (X k) := (hX k).mono (ℱ.le _) le_rfl
  refine mem_sequentialNull_iff.2 ⟨hR, fun k ↦ ?_⟩
  rcases Nat.lt_or_ge k n with hkn | hnk
  · -- before time `n`, the combination agrees with `P` on the past and the observation
    obtain ⟨κ, hκ, hκS⟩ := exists_hasCondDistrib_of_mem_sequentialNull hP k
    have := hκ.isSFiniteKernel
    have hκm : MeasurableSet[ℱ n] {ω | κ ω ∈ S₁ k ω} :=
      ℱ.mono hkn.le _ (((measurable_id'' le_rfl).prodMk κ.measurable) (hS₁ k))
    refine ⟨κ, (hasCondDistrib_id_iff_hasCondLaw (ℱ.le k) (hXm k).aemeasurable).2
      (hκ.hasCondLaw.of_trim_eq (ℱ.mono hkn.le) (ℱ.le n) ((hX k).mono (ℱ.mono hkn) le_rfl)
        h_trim), ?_⟩
    rwa [← ae_trim_iff (ℱ.le n) hκm, h_trim, ae_trim_iff (ℱ.le n) hκm]
  · -- from time `n` on, the conditional law is a mixture of those under `P'` and `P''`
    have : IsFiniteMeasure (P'.withDensity g') :=
      isFiniteMeasure_of_le _ (Measure.le_add_right (ν' := P''.withDensity g'') le_rfl)
    have : IsFiniteMeasure (P''.withDensity g'') :=
      isFiniteMeasure_of_le _ (Measure.le_add_left (ν' := P'.withDensity g') le_rfl)
    have h_part {Q : Measure Ω} (hQ : Q ∈ sequentialNull S₁ X ℱ) {g : Ω → ℝ≥0∞}
        (hg : Measurable[ℱ n] g) [IsFiniteMeasure (Q.withDensity g)] :
        ∃ κ : Kernel[ℱ k] Ω 𝓧, IsSFiniteKernel κ ∧ HasCondLaw (X k) κ (ℱ k) (Q.withDensity g) ∧
          ∀ᵐ ω ∂Q.withDensity g, κ ω ∈ S₁ k ω := by
      have := hprob Q hQ
      obtain ⟨κ, hκ, hκS⟩ := exists_hasCondDistrib_of_mem_sequentialNull hQ k
      have hg_top : ∫⁻ ω, g ω ∂Q ≠ ∞ := by
        rw [← withDensity_apply_univ]
        exact measure_ne_top _ _
      exact ⟨κ, hκ.isSFiniteKernel, hκ.hasCondLaw.withDensity (ℱ.le k) (hg.mono (ℱ.mono hnk) le_rfl)
        (ae_lt_top (hg.mono (ℱ.le n) le_rfl) hg_top),
        (withDensity_absolutelyContinuous _ _).ae_le hκS⟩
    obtain ⟨κ', _, hκ', hκS'⟩ := h_part hP' hg'
    obtain ⟨κ'', _, hκ'', hκS''⟩ := h_part hP'' hg''
    obtain ⟨η, _, hη, hηS⟩ :=
      hκ'.exists_kernel_add_measure_mem hκ'' (ℱ.le k) (hS₁ k) (hconv k) hκS' hκS''
    exact ⟨η, (hasCondDistrib_id_iff_hasCondLaw (ℱ.le k) (hXm k).aemeasurable).2 hη, hηS⟩

/-- **The fork-convex hull of an i.i.d. null lies in its sequential null.** For a convex measurable
set `N` of probability measures, every member of the fork-convex hull of the i.i.d. laws of the
members of `N` has, given the past, conditional laws of the next observation in `N`. -/
theorem forkConvexHull_iidNull_subset_sequentialNull (hN : ∀ Q ∈ N, IsProbabilityMeasure Q)
    (hNm : MeasurableSet N) (hconv : Convex ℝ≥0∞ N) :
    forkConvexHull Filtration.piLT (iidNull N) ⊆
      sequentialNull (fun _ _ ↦ N) (fun k ω ↦ ω k) Filtration.piLT :=
  forkConvexHull_min (iidNull_subset_sequentialNull hN) (isForkConvex_sequentialNull
    (fun k ↦ Filtration.measurable_piLT_apply k.lt_succ_self) (fun _ ↦ measurable_snd hNm)
    fun _ _ ↦ hconv)

end SequentialNull

/-! ### Laws that charge every cylinder -/

section Cylinder

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} [MeasurableSingletonClass 𝓧]
  {𝒞 : Set (Measure (ℕ → 𝓧))} {P R : Measure (ℕ → 𝓧)} {n : ℕ}

/-- The cylinder of `n + 1` terms is the part of the cylinder of the first `n` where the last term
is as prescribed. -/
private lemma initSeg_succ_preimage_singleton_snoc (c : Fin n → 𝓧) (x : 𝓧) :
    initSeg (n + 1) ⁻¹' {Fin.snoc c x} = initSeg n ⁻¹' {c} ∩ (fun ω : ℕ → 𝓧 ↦ ω n) ⁻¹' {x} := by
  ext ω
  simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, funext_iff, Fin.forall_fin_succ',
    initSeg_apply, Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]

/-- **One fork.** Let `P` charge every cylinder, and let a fork-convex set `𝒞` of probability
measures contain the i.i.d. law of every law that charges every point. If a member `R` of `𝒞`
agrees with `P` on the first `n` terms, then after any one past `c` of length `n` it can be forked
to an i.i.d. law, whose next term has the conditional law of `P` at `c`, without changing its
values after the other pasts. -/
private lemma exists_mem_forall_snoc_eq [Countable 𝓧] (h𝒞 : IsForkConvex Filtration.piLT 𝒞)
    (h𝒞P : ∀ Q ∈ 𝒞, IsProbabilityMeasure Q)
    (h_iid : ∀ q : Measure 𝓧, IsProbabilityMeasure q → (∀ x, q {x} ≠ 0) →
      Measure.infinitePi (fun _ ↦ q) ∈ 𝒞)
    [IsProbabilityMeasure P] (hP : ∀ (m : ℕ) (c : Fin m → 𝓧), P (initSeg m ⁻¹' {c}) ≠ 0)
    (hR : R ∈ 𝒞) (hRP : ∀ c : Fin n → 𝓧, R (initSeg n ⁻¹' {c}) = P (initSeg n ⁻¹' {c}))
    (c : Fin n → 𝓧) :
    ∃ R' ∈ 𝒞, (∀ c' : Fin n → 𝓧, R' (initSeg n ⁻¹' {c'}) = P (initSeg n ⁻¹' {c'})) ∧
      (∀ x, R' (initSeg (n + 1) ⁻¹' {Fin.snoc c x}) = P (initSeg (n + 1) ⁻¹' {Fin.snoc c x})) ∧
      ∀ c' ≠ c, ∀ x, R' (initSeg (n + 1) ⁻¹' {Fin.snoc c' x}) =
        R (initSeg (n + 1) ⁻¹' {Fin.snoc c' x}) := by
  have hcyl (m : ℕ) (d : Fin m → 𝓧) : MeasurableSet (initSeg m ⁻¹' {d}) :=
    measurable_initSeg m (measurableSet_singleton d)
  set C : Set (ℕ → 𝓧) := initSeg n ⁻¹' {c}
  -- Step 1: the i.i.d. law `Q` of the conditional law `q` of the next term under `P`, given `C`
  have hC_meas : MeasurableSet C := hcyl n c
  have hC : P C ≠ 0 := hP n c
  have := cond_isProbabilityMeasure hC
  set q : Measure 𝓧 := P[|C].map fun ω ↦ ω n
  have hq : IsProbabilityMeasure q :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply n).aemeasurable).2 this
  have hq_apply (x : 𝓧) : P C * q {x} = P (initSeg (n + 1) ⁻¹' {Fin.snoc c x}) := by
    rw [Measure.map_apply (measurable_pi_apply n) (measurableSet_singleton x),
      initSeg_succ_preimage_singleton_snoc, mul_comm, cond_mul_eq_inter hC_meas]
  have hq0 (x : 𝓧) : q {x} ≠ 0 := right_ne_zero_of_mul (hq_apply x ▸ hP (n + 1) _)
  set Q : Measure (ℕ → 𝓧) := Measure.infinitePi fun _ ↦ q
  have hQC : Q C ≠ 0 := by
    rw [infinitePi_initSeg_preimage_singleton]
    exact Finset.prod_ne_zero_iff.2 fun i _ ↦ hq0 _
  -- Step 2: the fork `R'`, a multiple of `Q` after the past `c`, and `R` after the other pasts
  set R' := Q.withDensity (C.indicator fun _ ↦ P C / Q C) + R.withDensity (Cᶜ.indicator 1)
  have hR' {s : Set (ℕ → 𝓧)} (hs : MeasurableSet s) :
      R' s = P C / Q C * Q (s ∩ C) + R (s ∩ Cᶜ) := by
    simp only [R', add_apply, withDensity_indicator hC_meas,
      withDensity_indicator hC_meas.compl, withDensity_const, withDensity_one,
      smul_apply, Measure.restrict_apply hs, smul_eq_mul]
  have h_disj {c' : Fin n → 𝓧} (hc' : c' ≠ c) : Disjoint (initSeg n ⁻¹' {c'}) C :=
    (disjoint_singleton.2 hc').preimage _
  have h_cancel : P C / Q C * Q C = P C := ENNReal.div_mul_cancel hQC (measure_ne_top _ _)
  have h_eq (c' : Fin n → 𝓧) : R' (initSeg n ⁻¹' {c'}) = P (initSeg n ⁻¹' {c'}) := by
    rw [hR' (hcyl n c')]
    rcases eq_or_ne c' c with rfl | hc'
    · simp [C, h_cancel]
    · rw [(h_disj hc').inter_eq, inter_eq_left.2 (h_disj hc').subset_compl_right]
      simp [hRP]
  -- Step 3: `R'` is in `𝒞`, and its values on the cylinders of `n + 1` terms
  have hCm : MeasurableSet[Filtration.piLT n] C :=
    Filtration.measurable_piLT_initSeg le_rfl (measurableSet_singleton c)
  refine ⟨R', ?_, h_eq, fun x ↦ ?_, fun c' hc' x ↦ ?_⟩
  · refine (isForkConvex_iff_withDensity_add_mem fun Q hQ ↦ have := h𝒞P Q hQ; inferInstance).1 h𝒞
      R hR Q (h_iid q hq hq0) R hR n _ _ (Measurable.indicator measurable_const hCm)
      (Measurable.indicator measurable_const hCm.compl) ?_
    exact Filtration.trim_piLT_eq_iff.2 fun c' ↦ (h_eq c').trans (hRP c').symm
  · have h_sub : initSeg (n + 1) ⁻¹' {Fin.snoc c x} ⊆ C :=
      initSeg_succ_preimage_singleton_snoc c x ▸ inter_subset_left
    have hQx : Q (initSeg (n + 1) ⁻¹' {Fin.snoc c x}) = Q C * q {x} := by
      simp only [Q, C, infinitePi_initSeg_preimage_singleton, Fin.prod_univ_castSucc,
        Fin.snoc_castSucc, Fin.snoc_last]
    rw [hR' (hcyl _ _), inter_eq_left.2 h_sub, (disjoint_compl_right_iff_subset.2 h_sub).inter_eq]
    simp [hQx, ← mul_assoc, h_cancel, hq_apply]
  · have h_sub : initSeg (n + 1) ⁻¹' {Fin.snoc c' x} ⊆ initSeg n ⁻¹' {c'} :=
      initSeg_succ_preimage_singleton_snoc c' x ▸ inter_subset_left
    have h_disj' := (h_disj hc').mono_left h_sub
    rw [hR' (hcyl _ _), h_disj'.inter_eq, inter_eq_left.2 h_disj'.subset_compl_right]
    simp

/-- **Laws that charge every cylinder, up to a finite time.** On a finite alphabet, let `𝒞` be a
fork-convex set of probability measures that contains the i.i.d. law of every law that charges
every point. Then every probability measure that charges every cylinder agrees, on the first `n`
terms, with a member of `𝒞`. -/
private lemma exists_mem_trim_eq [Finite 𝓧] (h𝒞 : IsForkConvex Filtration.piLT 𝒞)
    (h𝒞P : ∀ Q ∈ 𝒞, IsProbabilityMeasure Q)
    (h_iid : ∀ q : Measure 𝓧, IsProbabilityMeasure q → (∀ x, q {x} ≠ 0) →
      Measure.infinitePi (fun _ ↦ q) ∈ 𝒞)
    [IsProbabilityMeasure P] (hP : ∀ (m : ℕ) (c : Fin m → 𝓧), P (initSeg m ⁻¹' {c}) ≠ 0) (n : ℕ) :
    ∃ R ∈ 𝒞, ∀ c : Fin n → 𝓧, R (initSeg n ⁻¹' {c}) = P (initSeg n ⁻¹' {c}) := by
  classical
  have := Fintype.ofFinite 𝓧
  induction n with
  | zero =>
    -- the law of the first term charges every point
    have hq : IsProbabilityMeasure (P.map fun ω ↦ ω 0) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply 0).aemeasurable).2 inferInstance
    refine ⟨_, h_iid (P.map fun ω ↦ ω 0) hq fun x hx ↦ ?_, fun c ↦ ?_⟩
    · rw [Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton x)] at hx
      refine hP 1 (fun _ ↦ x) (measure_mono_null (fun ω hω ↦ ?_) hx)
      rw [mem_preimage, mem_singleton_iff]
      simpa using congrFun (mem_singleton_iff.1 hω) 0
    · have hc : initSeg 0 ⁻¹' {c} = univ := eq_univ_of_forall fun _ ↦ Subsingleton.elim _ _
      rw [hc, measure_univ, measure_univ]
  | succ n ih =>
    -- fork after the pasts of length `n`, one after the other
    have h_fork (s : Finset (Fin n → 𝓧)) : ∃ R ∈ 𝒞,
        (∀ c : Fin n → 𝓧, R (initSeg n ⁻¹' {c}) = P (initSeg n ⁻¹' {c})) ∧
        ∀ c ∈ s, ∀ x, R (initSeg (n + 1) ⁻¹' {Fin.snoc c x}) =
          P (initSeg (n + 1) ⁻¹' {Fin.snoc c x}) := by
      induction s using Finset.induction_on with
      | empty =>
        obtain ⟨R, hR, hRP⟩ := ih
        exact ⟨R, hR, hRP, by simp⟩
      | insert c s hcs ih_s =>
        obtain ⟨R, hR, hRP, hRs⟩ := ih_s
        obtain ⟨R', hR', hR'P, hR'c, hR's⟩ := exists_mem_forall_snoc_eq h𝒞 h𝒞P h_iid hP hR hRP c
        refine ⟨R', hR', hR'P, fun c' hc' x ↦ ?_⟩
        rcases eq_or_ne c' c with rfl | hne
        · exact hR'c x
        · exact (hR's c' hne x).trans (hRs c' (Finset.mem_of_mem_insert_of_ne hc' hne) x)
    obtain ⟨R, hR, -, hRP⟩ := h_fork Finset.univ
    refine ⟨R, hR, fun c ↦ ?_⟩
    simpa only [Fin.snoc_init_self] using hRP (Fin.init c) (Finset.mem_univ _) (c (Fin.last n))

/-- **Laws that charge every cylinder are dense.** On a finite alphabet, every probability measure
on sequences is close in total variation to a probability measure that charges every cylinder. -/
private lemma exists_etvDist_lt_forall_initSeg_preimage_ne_zero [Finite 𝓧] [Nonempty 𝓧]
    (P : Measure (ℕ → 𝓧)) [IsProbabilityMeasure P] {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ P' : Measure (ℕ → 𝓧), IsProbabilityMeasure P' ∧
      (∀ (m : ℕ) (c : Fin m → 𝓧), P' (initSeg m ⁻¹' {c}) ≠ 0) ∧ etvDist P' P < ε := by
  -- mix `P` with the i.i.d. law of the uniform law
  set U : Measure (ℕ → 𝓧) := Measure.infinitePi fun _ ↦ uniformOn univ
  have hU (m : ℕ) (c : Fin m → 𝓧) : U (initSeg m ⁻¹' {c}) ≠ 0 := by
    have := Fintype.ofFinite 𝓧
    rw [infinitePi_initSeg_preimage_singleton]
    exact Finset.prod_ne_zero_iff.2 fun i _ ↦ by simp [uniformOn_univ]
  have hα (k : ℕ) : (k + 1 : ℝ≥0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by simp)
  have h_prob (k : ℕ) :
      IsProbabilityMeasure ((1 - (k + 1 : ℝ≥0)⁻¹) • P + (k + 1 : ℝ≥0)⁻¹ • U) :=
    ⟨by simp only [add_apply, smul_apply, measure_univ, ← add_smul,
      tsub_add_cancel_of_le (hα k), one_smul]⟩
  have hα0 : Tendsto (fun k : ℕ ↦ (k + 1 : ℝ≥0)⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)
  have h_lim : Tendsto (fun k : ℕ ↦ etvDist ((1 - (k + 1 : ℝ≥0)⁻¹) • P + (k + 1 : ℝ≥0)⁻¹ • U) P)
      atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal_zero_iff fun _ ↦ etvDist_ne_top _ _).1
      (tendsto_tvDist_one_sub_smul_add_smul (ν := fun _ ↦ U) hα0 (.of_forall hα)
        (.of_forall fun _ ↦ inferInstance))
  obtain ⟨k, hk⟩ := (h_lim.eventually (gt_mem_nhds hε)).exists
  refine ⟨_, h_prob k, fun m c ↦ ?_, hk⟩
  rw [add_apply, smul_apply, smul_apply]
  exact fun h ↦ (smul_ne_zero (by positivity) (hU m c)) (add_eq_zero.1 h).2

end Cylinder

/-! ### The closed fork-convex hull of a full i.i.d. null -/

section Full

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} [MeasurableSingletonClass 𝓧] [Finite 𝓧]
  {N : Set (Measure 𝓧)} {M : ℕ → (ℕ → 𝓧) → ℝ≥0∞}

/-- **The closed fork-convex hull of the i.i.d. laws is the set of all laws.** On a finite alphabet
with measurable singletons, let `N` be a set of probability measures that contains every probability
measure that charges every point. Then the closed fork-convex hull of the i.i.d. laws of the members
of `N` is the set of all probability measures on sequences. For the Bernoulli laws with parameters
in `(0, 1)` on `Bool`, this is [RRLK22, Theorem 17]. -/
theorem closedForkConvexHull_iidNull_eq_setOf_isProbabilityMeasure
    (hN : ∀ q ∈ N, IsProbabilityMeasure q)
    (h_full : ∀ q : Measure 𝓧, IsProbabilityMeasure q → (∀ x, q {x} ≠ 0) → q ∈ N) :
    closedForkConvexHull Filtration.piLT (iidNull N) =
      {P : Measure (ℕ → 𝓧) | IsProbabilityMeasure P} := by
  have hN' : ∀ P ∈ iidNull N, IsProbabilityMeasure P :=
    isProbabilityMeasure_of_mem_iidNull hN
  refine Subset.antisymm (isProbabilityMeasure_of_mem_closedForkConvexHull hN') ?_
  intro P hP
  rw [mem_ofPred_eq] at hP
  have : Nonempty 𝓧 := (nonempty_of_isProbabilityMeasure P).map fun ω ↦ ω 0
  -- a law that charges every cylinder is in the closed hull
  have h_cyl (P : Measure (ℕ → 𝓧)) [IsProbabilityMeasure P]
      (hP : ∀ (m : ℕ) (c : Fin m → 𝓧), P (initSeg m ⁻¹' {c}) ≠ 0) :
      P ∈ closedForkConvexHull Filtration.piLT (iidNull N) := by
    rw [closedForkConvexHull_def, mem_localTVClosure_iff]
    intro n ε hε
    obtain ⟨R, hR, hRP⟩ := exists_mem_trim_eq
      (isForkConvex_forkConvexHull Filtration.piLT (iidNull N))
      (isProbabilityMeasure_of_mem_forkConvexHull hN') (fun q hq hq0 ↦ subset_forkConvexHull _ _
        (infinitePi_mem_iidNull (h_full q hq hq0))) hP n
    exact ⟨R, hR, by rwa [Filtration.trim_piLT_eq_iff.2 hRP, etvDist_self]⟩
  -- mixtures of `P` with the i.i.d. uniform law charge every cylinder, and tend to `P`
  rw [← localTVClosure_closedForkConvexHull]
  refine mem_localTVClosure_iff.2 fun n ε hε ↦ ?_
  obtain ⟨P', hP', hP'0, hP'P⟩ := exists_etvDist_lt_forall_initSeg_preimage_ne_zero P hε
  exact ⟨P', h_cyl P' hP'0, (etvDist_trim_le _ _ _).trans_lt hP'P⟩

/-- **The supermartingales of the i.i.d. laws are nonincreasing** [RRLK22, Theorem 17]. On a finite
alphabet with measurable singletons, let `N` be a set of probability measures that contains every
probability measure that charges every point. Then every nonnegative supermartingale for
`Filtration.piLT` under the i.i.d. laws of the members of `N` is nonincreasing along every
sequence. -/
theorem IsENNSupermartingale.antitone_of_iidNull_of_finite (hN : ∀ q ∈ N, IsProbabilityMeasure q)
    (h_full : ∀ q : Measure 𝓧, IsProbabilityMeasure q → (∀ x, q {x} ≠ 0) → q ∈ N)
    (hM : IsENNSupermartingale M Filtration.piLT (iidNull N)) : Antitone M := by
  refine antitone_nat_of_succ_le fun n ω ↦ ?_
  have hM' := (isENNSupermartingale_closedForkConvexHull_iff fun P hP ↦
    have := isProbabilityMeasure_of_mem_iidNull hN P hP
    inferInstance).2 hM
  rw [closedForkConvexHull_iidNull_eq_setOf_isProbabilityMeasure hN h_full] at hM'
  have h := hM'.setLIntegral_succ_le (Measure.dirac ω) Measure.dirac.isProbabilityMeasure n univ
    .univ
  rwa [setLIntegral_univ, setLIntegral_univ, lintegral_dirac' _ (hM.measurable _),
    lintegral_dirac' _ (hM.measurable _)] at h

/-- **The test supermartingales of the i.i.d. laws are powerless** [RRLK22, Theorem 17]. On a finite
alphabet with measurable singletons, let `N` be a set of probability measures that contains every
probability measure that charges every point. Then every test supermartingale for `Filtration.piLT`
and the i.i.d. laws of the members of `N` is at most `1` everywhere. -/
theorem IsTestSupermartingale.le_one_of_iidNull_of_finite
    (hN : ∀ q ∈ N, IsProbabilityMeasure q)
    (h_full : ∀ q : Measure 𝓧, IsProbabilityMeasure q → (∀ x, q {x} ≠ 0) → q ∈ N)
    (hM : IsTestSupermartingale M Filtration.piLT (iidNull N)) (n : ℕ) (ω : ℕ → 𝓧) :
    M n ω ≤ 1 := by
  have hM' := (isTestSupermartingale_closedForkConvexHull_iff fun P hP ↦
    have := isProbabilityMeasure_of_mem_iidNull hN P hP
    inferInstance).2 hM
  rw [closedForkConvexHull_iidNull_eq_setOf_isProbabilityMeasure hN h_full] at hM'
  have h := hM'.lintegral_le_one (P := Measure.dirac ω) Measure.dirac.isProbabilityMeasure n
  rwa [lintegral_dirac' _ (hM.measurable n)] at h

end Full

end ProbabilityTheory
