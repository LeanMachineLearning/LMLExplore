/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Probability.Martingale.TestSupermartingale

/-!
# Demi-supermartingales and Ville's inequality

A demi-supermartingale [NW82; Rao12; MRS+26, Definition 2.1] is a process `M` such that
`𝔼[(M (n + 1) - M n) * g (M 0, …, M n)] ≤ 0` for every nonnegative coordinatewise nonincreasing
`g`. The condition involves the process alone, with no filtration: a supermartingale for any
filtration is one, but a demi-supermartingale need not be a supermartingale even for its natural
filtration [MRS+26, Example 2.4]. The averaged elementary symmetric polynomials of co-valid
e-variables are demi-supermartingales, but need not be supermartingales [MRS+26, Example 2.4]
(`LMLExplore.EValues.Merging.CoValid`).

Values are in `ℝ≥0∞`, as for `ProbabilityTheory.IsENNSupermartingale`, and the condition is stated
without subtraction, as `∫⁻ M (n + 1) * g (M 0, …, M n) ≤ ∫⁻ M n * g (M 0, …, M n)`, with no
integrability condition, for the measurable antitone `g`. It is stated for every member of a set
of measures `S`. A process indexed by `{0, …, n}` is the case of a process constant, or `0`, after
time `n`.

Ville's inequality holds for nonnegative demi-supermartingales [MRS+26, Lemma 2.3]: the measure of
the event that the process ever reaches `c` is at most `(∫⁻ ω, M 0 ω ∂P) / c`. The proof replaces
optional stopping by the demi-supermartingale condition with the antitone indicator of the event
that the process has not yet reached `c` [MRS+26, Lemma 2.2].

## Main definitions

* `ProbabilityTheory.IsDemiSupermartingale M S`: `M : ℕ → Ω → ℝ≥0∞` is a demi-supermartingale under
  every member of `S`.

## Main statements

* `ProbabilityTheory.IsENNSupermartingale.isDemiSupermartingale`: a supermartingale for a
  filtration is a demi-supermartingale.
* `ProbabilityTheory.isDemiSupermartingale_of_forall_le_const`: it suffices to check the condition
  for bounded `g`.
* `ProbabilityTheory.IsDemiSupermartingale.setLIntegral_succ_le_of_forall_lt`: the
  demi-supermartingale condition on the event that the process has not reached `c` yet
  [MRS+26, Lemma 2.2].
* `ProbabilityTheory.IsDemiSupermartingale.mul_measure_exists_le_le`,
  `ProbabilityTheory.IsDemiSupermartingale.measure_exists_le_le`: **Ville's inequality**,
  `c * P {∃ n, c ≤ M n} ≤ ∫⁻ M 0 ∂P`.
* `ProbabilityTheory.IsDemiSupermartingale.mul_measure_le_iSup_le`: the same for the event that
  the supremum of the process reaches `c`, for every level `c`, including `∞` [MRS+26, Lemma 2.3].
* `ProbabilityTheory.IsDemiSupermartingale.measure_inv_le_iSup_le`: for `∫⁻ M 0 ∂P ≤ 1`, the
  inverse of the supremum of the process is a p-value, `P {α⁻¹ ≤ ⨆ n, M n} ≤ α`.

## References

* [NW82] C. M. Newman and A. L. Wright, *Associated random variables and martingale
  inequalities*, Z. Wahrsch. Verw. Gebiete 59 (1982).
* [Rao12] B. L. S. Prakasa Rao, *Associated Sequences, Demimartingales and Nonparametric
  Inference*, Birkhäuser, 2012.
* [MRS+26] W. Ming, A. Ramdas, Y. Shen, R. Wang and I. Waudby-Smith, *Combining e-values using
  demi-supermartingales*, arXiv:2603.10329v4, Section 2.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {S T : Set (Measure Ω)} {P : Measure Ω}
  {M : ℕ → Ω → ℝ≥0∞}

/-- `M : ℕ → Ω → ℝ≥0∞` is a **demi-supermartingale** under every member of `S` [NW82;
MRS+26, Definition 2.1]: it is measurable and `∫⁻ M (n + 1) * g (M 0, …, M n) ≤
∫⁻ M n * g (M 0, …, M n)` under every `P ∈ S`, for every `n` and every measurable antitone
`g : (Fin (n + 1) → ℝ≥0∞) → ℝ≥0∞`. No filtration is involved. -/
structure IsDemiSupermartingale (M : ℕ → Ω → ℝ≥0∞) (S : Set (Measure Ω)) : Prop where
  measurable : ∀ n, Measurable (M n)
  lintegral_mul_le : ∀ P ∈ S, ∀ n (g : (Fin (n + 1) → ℝ≥0∞) → ℝ≥0∞), Measurable g → Antitone g →
    ∫⁻ ω, M (n + 1) ω * g (fun j ↦ M j ω) ∂P ≤ ∫⁻ ω, M n ω * g (fun j ↦ M j ω) ∂P

/-- A demi-supermartingale for `T` is one for every subset of `T`. -/
theorem IsDemiSupermartingale.anti_set (hST : S ⊆ T) (hM : IsDemiSupermartingale M T) :
    IsDemiSupermartingale M S :=
  ⟨hM.measurable, fun P hP ↦ hM.lintegral_mul_le P (hST hP)⟩

/-- **A supermartingale is a demi-supermartingale**: for a supermartingale for any filtration,
`g (M 0, …, M n)` is measurable at time `n`. -/
theorem IsENNSupermartingale.isDemiSupermartingale {ℱ : MeasureTheory.Filtration ℕ mΩ}
    (hM : IsENNSupermartingale M ℱ S) : IsDemiSupermartingale M S := by
  refine ⟨hM.measurable, fun P hP n g hg _ ↦ ?_⟩
  have hf : Measurable[ℱ n] fun ω (j : Fin (n + 1)) ↦ M j ω :=
    @measurable_pi_iff Ω (Fin (n + 1)) (fun _ ↦ ℝ≥0∞) (ℱ n) _ _ |>.2 fun j ↦
      (hM.adapted j).mono (ℱ.mono (Nat.lt_succ_iff.1 j.isLt)) le_rfl
  have hY : Measurable[ℱ n] fun ω ↦ g fun j : Fin (n + 1) ↦ M j ω := fun s hs ↦ hf (hg hs)
  simpa only [mul_comm (M _ _)] using lintegral_mul_le_lintegral_mul_of_forall_setLIntegral_le
    (ℱ.le n) (hM.measurable (n + 1)).aemeasurable (hM.measurable n).aemeasurable
    (fun s hs ↦ hM.setLIntegral_succ_le P hP n s hs) hY

/-- **It suffices to check the demi-supermartingale condition for bounded `g`.** A measurable
process such that `∫⁻ M (n + 1) * g (M 0, …, M n) ≤ ∫⁻ M n * g (M 0, …, M n)` for every measurable
antitone `g` bounded by a finite constant is a demi-supermartingale: the condition passes to the
increasing limit of the truncations `min g m`. -/
theorem isDemiSupermartingale_of_forall_le_const (hM : ∀ n, Measurable (M n))
    (h : ∀ P ∈ S, ∀ n (g : (Fin (n + 1) → ℝ≥0∞) → ℝ≥0∞) (C : ℝ≥0∞), Measurable g → Antitone g →
      C ≠ ∞ → (∀ y, g y ≤ C) →
      ∫⁻ ω, M (n + 1) ω * g (fun j ↦ M j ω) ∂P ≤ ∫⁻ ω, M n ω * g (fun j ↦ M j ω) ∂P) :
    IsDemiSupermartingale M S := by
  refine ⟨hM, fun P hP n g hg hganti ↦ ?_⟩
  have hY : Measurable fun ω ↦ g fun j : Fin (n + 1) ↦ M j ω :=
    hg.comp (measurable_pi_iff.2 fun j ↦ hM j)
  -- the truncations `min g m` increase to `g`
  have hlim : ∀ k, ∫⁻ ω, M k ω * g (fun j ↦ M j ω) ∂P =
      ⨆ m : ℕ, ∫⁻ ω, M k ω * min (g fun j ↦ M j ω) m ∂P := by
    intro k
    rw [← lintegral_iSup (f := fun (m : ℕ) ω ↦ M k ω * min (g fun j ↦ M j ω) (m : ℝ≥0∞))
      (fun m ↦ (hM k).mul (hY.min measurable_const)) fun m m' hmm' ω ↦ by dsimp only; gcongr]
    congr 1 with ω
    rw [← ENNReal.mul_iSup, ← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  rw [hlim, hlim]
  exact iSup_mono fun m ↦ h P hP n (fun y ↦ min (g y) m) m (hg.min measurable_const)
    (fun y y' hyy' ↦ min_le_min_right _ (hganti hyy')) (ENNReal.natCast_ne_top m)
    fun y ↦ min_le_right _ _

namespace IsDemiSupermartingale

/-- The expectation of a demi-supermartingale is nonincreasing in time. -/
theorem lintegral_succ_le (hM : IsDemiSupermartingale M S) (hP : P ∈ S) (n : ℕ) :
    ∫⁻ ω, M (n + 1) ω ∂P ≤ ∫⁻ ω, M n ω ∂P := by
  simpa using hM.lintegral_mul_le P hP n 1 measurable_const fun _ _ _ ↦ le_rfl

/-- The expectation of a demi-supermartingale at time `n` is at most its initial expectation. -/
theorem lintegral_le_lintegral_zero (hM : IsDemiSupermartingale M S) (hP : P ∈ S) (n : ℕ) :
    ∫⁻ ω, M n ω ∂P ≤ ∫⁻ ω, M 0 ω ∂P := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact (hM.lintegral_succ_le hP n).trans ih

/-- The event that the process reaches `c` by time `n` is measurable. -/
private theorem measurableSet_exists_le_le (hM : IsDemiSupermartingale M S) (c : ℝ≥0∞) (n : ℕ) :
    MeasurableSet {ω | ∃ k ≤ n, c ≤ M k ω} := by
  have : {ω | ∃ k ≤ n, c ≤ M k ω} = ⋃ k, ⋃ (_ : k ≤ n), {ω | c ≤ M k ω} := by ext; simp
  rw [this]
  exact .iUnion fun k ↦ .iUnion fun _ ↦ measurableSet_le measurable_const (hM.measurable k)

/-- The event that the process has not reached `c` by time `n` is measurable. -/
private theorem measurableSet_forall_lt (hM : IsDemiSupermartingale M S) (c : ℝ≥0∞) (n : ℕ) :
    MeasurableSet {ω | ∀ k ≤ n, M k ω < c} := by
  have : {ω | ∀ k ≤ n, M k ω < c} = {ω | ∃ k ≤ n, c ≤ M k ω}ᶜ := by ext; simp
  exact this ▸ (hM.measurableSet_exists_le_le c n).compl

/-- **The demi-supermartingale condition before the process reaches `c`** [MRS+26, Lemma 2.2]: on
the event that the process has not reached `c` by time `n`, the integral of `M (n + 1)` is at most
that of `M n`. This is the condition for the antitone indicator of `{y | ∀ j, y j < c}`. -/
theorem setLIntegral_succ_le_of_forall_lt (hM : IsDemiSupermartingale M S) (hP : P ∈ S)
    (c : ℝ≥0∞) (n : ℕ) :
    ∫⁻ ω in {ω | ∀ k ≤ n, M k ω < c}, M (n + 1) ω ∂P ≤
      ∫⁻ ω in {ω | ∀ k ≤ n, M k ω < c}, M n ω ∂P := by
  have hmeas : MeasurableSet {y : Fin (n + 1) → ℝ≥0∞ | ∀ j, y j < c} := by
    simp only [ofPred_forall]
    exact .iInter fun j ↦ measurableSet_lt (measurable_pi_apply j) measurable_const
  have h := hM.lintegral_mul_le P hP n ({y | ∀ j, y j < c}.indicator fun _ ↦ 1)
    (measurable_const.indicator hmeas) fun y y' hyy' ↦ by
      simp only [indicator_apply, mem_ofPred_eq]
      split_ifs with h1 h2
      exacts [le_rfl, absurd (fun j ↦ (hyy' j).trans_lt (h1 j)) h2, zero_le, le_rfl]
  have hset : ∀ m, (fun ω ↦ M m ω * {y : Fin (n + 1) → ℝ≥0∞ | ∀ j, y j < c}.indicator
      (fun _ ↦ 1) fun j ↦ M j ω) = {ω | ∀ k ≤ n, M k ω < c}.indicator (M m) := by
    intro m
    ext ω
    have hiff : (∀ j : Fin (n + 1), M j ω < c) ↔ ∀ k ≤ n, M k ω < c :=
      ⟨fun h k hk ↦ h ⟨k, Nat.lt_succ_iff.2 hk⟩, fun h j ↦ h j (Nat.lt_succ_iff.1 j.isLt)⟩
    simp only [indicator_apply, mem_ofPred_eq, hiff, mul_ite, mul_one, mul_zero]
  rwa [hset, hset, lintegral_indicator (hM.measurableSet_forall_lt c n),
    lintegral_indicator (hM.measurableSet_forall_lt c n)] at h

/-- **Ville's inequality at a finite horizon, with the value at the horizon.** For a
demi-supermartingale, `c` times the measure of the event that the process reaches `c` by time `n`,
plus the expectation of `M n` on the complementary event, is at most `∫⁻ M 0`: this is the bound
`𝔼[M (τ ∧ n)] ≤ 𝔼[M 0]` for the first time `τ` the process reaches `c`. -/
theorem mul_measure_exists_le_add_setLIntegral_le (hM : IsDemiSupermartingale M S) (hP : P ∈ S)
    (c : ℝ≥0∞) (n : ℕ) :
    c * P {ω | ∃ k ≤ n, c ≤ M k ω} + ∫⁻ ω in {ω | ∀ k ≤ n, M k ω < c}, M n ω ∂P ≤
      ∫⁻ ω, M 0 ω ∂P := by
  induction n with
  | zero =>
    have e1 : {ω | ∃ k ≤ 0, c ≤ M k ω} = {ω | c ≤ M 0 ω} := by ext; simp
    have e2 : {ω | ∀ k ≤ 0, M k ω < c} = {ω | c ≤ M 0 ω}ᶜ := by ext; simp
    rw [e1, e2]
    conv_rhs => rw [← lintegral_add_compl (M 0) (measurableSet_le measurable_const
      (hM.measurable 0) : MeasurableSet {ω | c ≤ M 0 ω})]
    gcongr
    rw [← setLIntegral_const]
    exact setLIntegral_mono (hM.measurable 0) fun ω hω ↦ hω
  | succ n ih =>
    -- the event that `c` is first reached at time `n + 1`
    set D := {ω | ∀ k ≤ n, M k ω < c} ∩ {ω | c ≤ M (n + 1) ω}
    have hD : MeasurableSet D := (hM.measurableSet_forall_lt c n).inter
      (measurableSet_le measurable_const (hM.measurable _))
    have hAD : {ω | ∃ k ≤ n + 1, c ≤ M k ω} = {ω | ∃ k ≤ n, c ≤ M k ω} ∪ D := by
      ext ω
      simp only [mem_ofPred_eq, mem_union, mem_inter_iff, D, Nat.le_succ_iff]
      constructor
      · rintro ⟨k, hk | rfl, hck⟩
        · exact .inl ⟨k, hk, hck⟩
        · by_cases h : ∃ k ≤ n, c ≤ M k ω
          · exact .inl h
          · push Not at h; exact .inr ⟨h, hck⟩
      · rintro (⟨k, hk, hck⟩ | ⟨-, hck⟩)
        · exact ⟨k, .inl hk, hck⟩
        · exact ⟨n + 1, .inr rfl, hck⟩
    have hdisj : Disjoint {ω | ∃ k ≤ n, c ≤ M k ω} D := by
      rw [Set.disjoint_left]
      rintro ω ⟨k, hk, hck⟩ ⟨hω, -⟩
      exact (hω k hk).not_ge hck
    have hBD : {ω | ∀ k ≤ n + 1, M k ω < c} =
        {ω | ∀ k ≤ n, M k ω < c} ∩ {ω | c ≤ M (n + 1) ω}ᶜ := by
      ext ω
      simp only [mem_ofPred_eq, mem_inter_iff, mem_compl_iff, not_le, Nat.le_succ_iff]
      exact ⟨fun h ↦ ⟨fun k hk ↦ h k (.inl hk), h _ (.inr rfl)⟩,
        fun h k hk ↦ hk.elim (h.1 k) fun hk ↦ hk ▸ h.2⟩
    calc c * P {ω | ∃ k ≤ n + 1, c ≤ M k ω} + ∫⁻ ω in {ω | ∀ k ≤ n + 1, M k ω < c}, M (n + 1) ω ∂P
        = c * P {ω | ∃ k ≤ n, c ≤ M k ω} +
          (c * P D + ∫⁻ ω in {ω | ∀ k ≤ n + 1, M k ω < c}, M (n + 1) ω ∂P) := by
          rw [hAD, measure_union hdisj hD, mul_add, add_assoc]
      _ ≤ c * P {ω | ∃ k ≤ n, c ≤ M k ω} +
          ∫⁻ ω in {ω | ∀ k ≤ n, M k ω < c}, M (n + 1) ω ∂P := by
          gcongr
          rw [hBD, ← lintegral_inter_add_sdiff (M (n + 1)) {ω | ∀ k ≤ n, M k ω < c}
            (measurableSet_le measurable_const (hM.measurable (n + 1)) :
              MeasurableSet {ω | c ≤ M (n + 1) ω}), Set.sdiff_eq]
          gcongr
          rw [← setLIntegral_const]
          exact setLIntegral_mono (hM.measurable _) fun ω hω ↦ hω.2
      _ ≤ c * P {ω | ∃ k ≤ n, c ≤ M k ω} + ∫⁻ ω in {ω | ∀ k ≤ n, M k ω < c}, M n ω ∂P := by
          gcongr 1
          exact hM.setLIntegral_succ_le_of_forall_lt hP c n
      _ ≤ ∫⁻ ω, M 0 ω ∂P := ih

/-- **Ville's inequality for demi-supermartingales** [MRS+26, Lemma 2.3]: for every level `c`,
`c` times the measure of the event that the process ever reaches `c` is at most `∫⁻ M 0`. -/
theorem mul_measure_exists_le_le (hM : IsDemiSupermartingale M S) (hP : P ∈ S) (c : ℝ≥0∞) :
    c * P {ω | ∃ n, c ≤ M n ω} ≤ ∫⁻ ω, M 0 ω ∂P := by
  have hU : {ω | ∃ n, c ≤ M n ω} = ⋃ n, {ω | ∃ k ≤ n, c ≤ M k ω} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion]
    exact ⟨fun ⟨n, hn⟩ ↦ ⟨n, n, le_rfl, hn⟩, fun ⟨_, k, _, hk⟩ ↦ ⟨k, hk⟩⟩
  have hmono : Monotone fun n ↦ {ω | ∃ k ≤ n, c ≤ M k ω} :=
    fun n n' hnn' ω ⟨k, hk, hck⟩ ↦ ⟨k, hk.trans hnn', hck⟩
  rw [hU, hmono.measure_iUnion, ENNReal.mul_iSup]
  exact iSup_le fun n ↦ le_self_add.trans (hM.mul_measure_exists_le_add_setLIntegral_le hP c n)

/-- **Ville's inequality for demi-supermartingales** [MRS+26, Lemma 2.3]: for every level
`0 < c < ∞`, the measure of the event that the process ever reaches `c` is at most
`(∫⁻ ω, M 0 ω ∂P) / c`. -/
theorem measure_exists_le_le (hM : IsDemiSupermartingale M S) (hP : P ∈ S) {c : ℝ≥0∞}
    (hc0 : c ≠ 0) (hc : c ≠ ∞) :
    P {ω | ∃ n, c ≤ M n ω} ≤ (∫⁻ ω, M 0 ω ∂P) / c := by
  rw [ENNReal.le_div_iff_mul_le (.inl hc0) (.inl hc), mul_comm]
  exact hM.mul_measure_exists_le_le hP c

/-- **Ville's inequality for the supremum of a demi-supermartingale** [MRS+26, Lemma 2.3]: for
every level `c`, `c` times the measure of the event that the supremum of the process is at least
`c` is at most `∫⁻ M 0`. -/
theorem mul_measure_le_iSup_le (hM : IsDemiSupermartingale M S) (hP : P ∈ S) (c : ℝ≥0∞) :
    c * P {ω | c ≤ ⨆ n, M n ω} ≤ ∫⁻ ω, M 0 ω ∂P := by
  have hfin : ∀ c : ℝ≥0∞, c ≠ ∞ → c * P {ω | c ≤ ⨆ n, M n ω} ≤ ∫⁻ ω, M 0 ω ∂P := by
    intro c hc
    rcases eq_or_ne c 0 with rfl | hc0
    · simp
    -- below `c`, the level `a * c` is reached by the process itself
    refine ENNReal.le_of_forall_lt_one_mul_le fun a ha ↦ ?_
    rw [← mul_assoc]
    refine le_trans ?_ (hM.mul_measure_exists_le_le hP (a * c))
    gcongr with ω
    intro hω
    rcases eq_or_ne a 0 with rfl | ha0
    · exact ⟨0, by simp⟩
    have hlt : a * c < ⨆ n, M n ω :=
      (by simpa using ENNReal.mul_lt_mul_left hc0 hc ha : a * c < c).trans_le hω
    obtain ⟨n, hn⟩ := lt_iSup_iff.1 hlt
    exact ⟨n, hn.le⟩
  rcases eq_or_ne c ∞ with rfl | hc
  · -- at level `∞`, the bounds at the finite levels `m` apply to the smaller event
    calc ∞ * P {ω | ∞ ≤ ⨆ n, M n ω} = ⨆ m : ℕ, (m : ℝ≥0∞) * P {ω | ∞ ≤ ⨆ n, M n ω} := by
          rw [← ENNReal.iSup_mul, ENNReal.iSup_natCast]
      _ ≤ ∫⁻ ω, M 0 ω ∂P := iSup_le fun m ↦ (mul_le_mul_right (measure_mono fun _ hω ↦
          mem_ofPred.2 (le_top.trans (mem_ofPred.1 hω))) _).trans
            (hfin m (ENNReal.natCast_ne_top m))
  · exact hfin c hc

/-- **The inverse of the supremum of a demi-supermartingale is a p-value**: when
`∫⁻ M 0 ∂P ≤ 1`, the event that the supremum of the process reaches `α⁻¹` has measure at most `α`,
for every `α`. -/
theorem measure_inv_le_iSup_le (hM : IsDemiSupermartingale M S) (hP : P ∈ S)
    (h0 : ∫⁻ ω, M 0 ω ∂P ≤ 1) (α : ℝ≥0∞) :
    P {ω | α⁻¹ ≤ ⨆ n, M n ω} ≤ α := by
  rw [← inv_inv α, ENNReal.le_inv_iff_mul_le, inv_inv, mul_comm]
  exact (hM.mul_measure_le_iSup_le hP α⁻¹).trans h0

end IsDemiSupermartingale

end ProbabilityTheory
