/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.MeasureTheory.MeasurableSpace.Constructions
public import LMLExplore.Probability.Process.ConditionalLaws
public import LeanMachineLearning.ForMathlib.Probability.Kernel.IonescuTulcea.Traj
import LMLExplore.MeasureTheory.Integral.Lebesgue.Add
import LMLExplore.Probability.Kernel.Randomization

/-!
# Randomized strategies do not do better than deterministic ones

At each round `n`, a player chooses a state `Y n` in a standard Borel space `𝓨`, and then an
observation `X n` is drawn from `γ (Y n)`, for a fixed Markov kernel `γ`. The choice can use all the
past states and observations, and any other information: the conditional law of `X n` given `ℱ n` is
`γ (Y n)`, for a filtration `ℱ` such that `Y n` is `ℱ n`-measurable. A *deterministic strategy* `a`
chooses the state `a n (X 0, …, X (n - 1))`, a measurable function of the past observations. The
law of the observations is then `ProbabilityTheory.Kernel.strategyLaw`, given by the theorem of
Ionescu-Tulcea.

Let `g ≥ 0` be a measurable function of the states and observations of the first `n` rounds. If the
mean of `g` for some choice of the states is finite, some deterministic strategy gives to `g` at
least the same mean. This is a form of Kuhn's theorem [Kuh53] for the games with one player. The
proof is by induction on `n`: given the past, the state of the last round is a function of the past
states and observations and of an independent uniform variable `u`, and some value of `u` is at
least as good as the mean over `u`.

If the mean of `g` is infinite, all the deterministic strategies can give to `g` a finite mean: take
one round, a state in `ℕ` with an infinite mean, and `g` equal to the state. These means are then
unbounded.

## Main definitions

* `ProbabilityTheory.Kernel.strategyLaw γ ha`: the law of the observations for the deterministic
  strategy `a`, with `ha : ∀ n, Measurable (a n)`.

## Main statements

* `ProbabilityTheory.Kernel.hasCondLaws_strategyLaw`: under this law, the conditional law of the
  observation `n` given the previous ones is `γ y`, for the state `y` that the strategy chooses.
* `ProbabilityTheory.HasCondLaws.hasLaw_strategyLaw`: every sequence with these conditional laws has
  this law.
* `ProbabilityTheory.Kernel.strategyLaw_const`: if the strategy always chooses `y`, the
  observations are i.i.d. of law `γ y`.
* `ProbabilityTheory.Kernel.map_initSeg_strategyLaw_congr`: two strategies that agree in the rounds
  before `n` give the same law to the first `n` observations.
* `ProbabilityTheory.HasCondLaws.exists_lintegral_le_lintegral_strategyLaw`: **randomized strategies
  do not do better than deterministic ones**, for a function with a finite mean.
* `ProbabilityTheory.HasCondLaws.exists_lt_lintegral_strategyLaw`: for every `c` smaller than the
  mean of `g`, finite or not, some deterministic strategy gives to `g` a mean larger than `c`.

## Implementation notes

This file is adapted from
`EValuesResearch/ForLMLExplore/Probability/Process/Derandomization.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`. The strategies there are functions of the past
states and observations. The states of a deterministic strategy are functions of the past
observations, and the strategies here are these functions.

## References

* [Kuh53] H. W. Kuhn, *Extensive games and the problem of information*, in Contributions to the
  Theory of Games II, Princeton University Press (1953).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω 𝓨 𝓧 : Type*} {mΩ : MeasurableSpace Ω} {m𝓨 : MeasurableSpace 𝓨}
  {m𝓧 : MeasurableSpace 𝓧} {γ : Kernel 𝓨 𝓧} [IsMarkovKernel γ] {a : (n : ℕ) → (Fin n → 𝓧) → 𝓨}
  {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → 𝓧} {Y : ℕ → Ω → 𝓨}

/-! ### The law of the observations of a deterministic strategy -/

/-- The law of the observations for a deterministic strategy `a`: the observation `n` is drawn from
`γ y`, for the state `y = a n x` that the strategy chooses after the tuple `x` of the previous
observations. -/
noncomputable def Kernel.strategyLaw (γ : Kernel 𝓨 𝓧) [IsMarkovKernel γ]
    (ha : ∀ n, Measurable (a n)) : Measure (ℕ → 𝓧) :=
  Kernel.trajMeasureFin fun n ↦ γ.comap (a n) (ha n)

lemma Kernel.strategyLaw_def (γ : Kernel 𝓨 𝓧) [IsMarkovKernel γ] (ha : ∀ n, Measurable (a n)) :
    γ.strategyLaw ha = Kernel.trajMeasureFin fun n ↦ γ.comap (a n) (ha n) :=
  (rfl)

instance (ha : ∀ n, Measurable (a n)) : IsProbabilityMeasure (γ.strategyLaw ha) := by
  rw [Kernel.strategyLaw_def]
  infer_instance

/-- Under the law of a deterministic strategy `a`, the conditional distribution of the observation
`n` given the previous ones is `γ ∘ a n`. -/
lemma Kernel.hasCondDistrib_strategyLaw (ha : ∀ n, Measurable (a n)) (n : ℕ) :
    HasCondDistrib (fun x : ℕ → 𝓧 ↦ x n) (initSeg n) (γ.comap (a n) (ha n)) (γ.strategyLaw ha) := by
  rw [initSeg_def]
  exact Kernel.hasCondDistrib_trajMeasureFin n

/-- Under the law of a deterministic strategy, the conditional law of the observation `n` given the
previous ones is `γ y`, for the state `y` that the strategy chooses. -/
theorem Kernel.hasCondLaws_strategyLaw (ha : ∀ n, Measurable (a n)) :
    HasCondLaws (fun n (x : ℕ → 𝓧) ↦ x n) (fun n x ↦ γ (a n (initSeg n x))) Filtration.piLT
      (γ.strategyLaw ha) where
  isProbabilityMeasure := inferInstance
  measurable n := Filtration.measurable_piLT_apply n.lt_succ_self
  exists_hasCondDistrib n := ⟨_, (Kernel.hasCondDistrib_strategyLaw ha n).id_of_le_comap
    (Filtration.le _ n) (Filtration.measurable_piLT_initSeg le_rfl)
    (Filtration.piLT_eq_comap_initSeg n).le, .rfl⟩

/-- **Uniqueness of the law of the observations.** If the conditional law of `X n` given `ℱ n` is
`γ y`, for the state `y` that a deterministic strategy chooses after the previous observations, then
the law of the sequence `X` is the law of this strategy. -/
theorem HasCondLaws.hasLaw_strategyLaw (ha : ∀ n, Measurable (a n))
    (h : HasCondLaws X (fun n ω ↦ γ (a n (initSeg n (X · ω)))) ℱ P) :
    HasLaw (fun ω n ↦ X n ω) (γ.strategyLaw ha) P := by
  have := h.isProbabilityMeasure
  refine Kernel.hasLaw_trajMeasureFin h.measurable' fun n ↦ ?_
  simpa only [initSeg_def] using h.hasCondDistrib_initSeg (κ := γ.comap (a n) (ha n)) .rfl

/-- If the strategy always chooses the state `y`, the observations are i.i.d. of law `γ y`. -/
@[simp]
theorem Kernel.strategyLaw_const (y : 𝓨) :
    γ.strategyLaw (a := fun _ _ ↦ y) (fun _ ↦ measurable_const) =
      Measure.infinitePi fun _ ↦ γ y := by
  have h := (Kernel.hasCondLaws_strategyLaw (γ := γ) (a := fun _ _ ↦ y)
    fun _ ↦ measurable_const).hasLaw_infinitePi_of_const
  -- the sequence `fun x n ↦ x n` in `h` is the identity
  exact Measure.map_id.symm.trans h.map_eq

/-- The law of the first `n` observations depends only on the choices of the strategy in the rounds
before `n`: it is the same for two strategies that agree in these rounds. -/
theorem Kernel.map_initSeg_strategyLaw_congr {b : (n : ℕ) → (Fin n → 𝓧) → 𝓨}
    (ha : ∀ n, Measurable (a n)) (hb : ∀ n, Measurable (b n)) {n : ℕ} (hab : ∀ i < n, a i = b i) :
    (γ.strategyLaw ha).map (initSeg n) = (γ.strategyLaw hb).map (initSeg n) := by
  rw [initSeg_def]
  refine Kernel.eq_trajMeasureFin_map (Y := fun k (x : ℕ → 𝓧) ↦ x k)
    (fun k ↦ measurable_pi_apply k) fun i hi ↦ ?_
  have h := Kernel.hasCondDistrib_strategyLaw (γ := γ) ha i
  simp_rw [hab i hi, initSeg_def] at h
  exact h

/-! ### Domination of the randomized strategies -/

/-- The states and observations of the rounds before `n`, for a deterministic strategy, as a
function of the observations of these rounds. -/
private def strategyHistory (a : (n : ℕ) → (Fin n → 𝓧) → 𝓨) (n : ℕ) (x : Fin n → 𝓧) :
    Fin n → 𝓨 × 𝓧 :=
  fun i ↦ (a i fun j ↦ x (j.castLE i.isLt.le), x i)

private lemma measurable_strategyHistory (ha : ∀ n, Measurable (a n)) (n : ℕ) :
    Measurable (strategyHistory a n) :=
  .of_eval fun i ↦ ((ha i).comp (.of_eval fun _ ↦ measurable_pi_apply _)).prodMk
    (measurable_pi_apply i)

private lemma strategyHistory_initSeg (a : (n : ℕ) → (Fin n → 𝓧) → 𝓨) (n : ℕ) (x : ℕ → 𝓧) :
    strategyHistory a n (initSeg n x) = fun i : Fin n ↦ (a i (initSeg i x), x i) := by
  funext i
  simp [strategyHistory, initSeg_def]

omit [IsMarkovKernel γ] in
/-- The mean of a function of the states and observations of the first `n + 1` rounds is the mean of
its integral over the last observation, drawn from `γ (Y n)`. -/
private lemma HasCondLaws.lintegral_history_succ (h : HasCondLaws X (fun n ω ↦ γ (Y n ω)) ℱ P)
    (hY : ∀ n, Measurable[ℱ n] (Y n)) {n : ℕ} {g : (Fin (n + 1) → 𝓨 × 𝓧) → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ ω, g (fun i ↦ (Y i ω, X i ω)) ∂P =
      ∫⁻ ω, ∫⁻ x, g (Fin.snoc (α := fun _ ↦ 𝓨 × 𝓧) (fun i : Fin n ↦ (Y i ω, X i ω)) (Y n ω, x))
        ∂γ (Y n ω) ∂P := by
  have hH := Filtration.measurable_initSeg_comp (u := fun i ω ↦ (Y i ω, X i ω))
    (fun i ↦ ((hY i).mono (ℱ.mono i.le_succ) le_rfl).prodMk (h.measurable i)) (le_refl n)
  have hsucc (ω : Ω) := initSeg_succ n fun i ↦ (Y i ω, X i ω)
  simp only [initSeg_def] at hH hsucc
  simp_rw [hsucc]
  exact (h.hasCondLaw n).lintegral_comp
    (fun ω x ↦ g (Fin.snoc (α := fun _ ↦ 𝓨 × 𝓧) (fun i : Fin n ↦ (Y i ω, X i ω)) (Y n ω, x)))
    (hg.comp ((hH.comp measurable_fst).finSnoc
      (((hY n).comp measurable_fst).prodMk measurable_snd)))

/-- **Randomized strategies do not do better than deterministic ones** [Kuh53]. At each round `n`,
let the state `Y n` be a function of the information `ℱ n`, and let `γ (Y n)` be the conditional law
of the observation `X n` given `ℱ n`. For a measurable function `g ≥ 0` of the states and
observations of the first `n` rounds, with a finite mean, some deterministic strategy gives to `g`
at least the same mean. -/
theorem HasCondLaws.exists_lintegral_le_lintegral_strategyLaw [StandardBorelSpace 𝓨]
    (h : HasCondLaws X (fun n ω ↦ γ (Y n ω)) ℱ P) (hY : ∀ n, Measurable[ℱ n] (Y n)) {n : ℕ}
    {g : (Fin n → 𝓨 × 𝓧) → ℝ≥0∞} (hg : Measurable g)
    (hg_top : ∫⁻ ω, g (fun i ↦ (Y i ω, X i ω)) ∂P ≠ ∞) :
    ∃ (a : (n : ℕ) → (Fin n → 𝓧) → 𝓨) (ha : ∀ n, Measurable (a n)),
      ∫⁻ ω, g (fun i ↦ (Y i ω, X i ω)) ∂P ≤
        ∫⁻ x, g (fun i ↦ (a i (initSeg i x), x i)) ∂γ.strategyLaw ha := by
  have := h.isProbabilityMeasure
  have : Nonempty 𝓨 := (nonempty_of_isProbabilityMeasure P).map (Y 0)
  induction n with
  | zero =>
    refine ⟨fun _ _ ↦ Classical.arbitrary 𝓨, fun _ ↦ measurable_const, ?_⟩
    simp [Subsingleton.elim (α := Fin 0 → 𝓨 × 𝓧) _ Fin.elim0]
  | succ n ih =>
    -- the past states and observations, and the mean `ψ` of `g` over the last observation
    let H : Ω → Fin n → 𝓨 × 𝓧 := fun ω i ↦ (Y i ω, X i ω)
    let ψ : (Fin n → 𝓨 × 𝓧) × 𝓨 → ℝ≥0∞ := fun p ↦
      ∫⁻ x, g (Fin.snoc (α := fun _ ↦ 𝓨 × 𝓧) p.1 (p.2, x)) ∂γ p.2
    have hψ : Measurable ψ := Measurable.lintegral_kernel_prod_right'
      (κ := γ.comap Prod.snd measurable_snd) (hg.comp <|
        measurable_fst.fst.finSnoc (measurable_fst.snd.prodMk measurable_snd))
    have hYm (i : ℕ) : Measurable (Y i) := (hY i).mono (ℱ.le i) le_rfl
    have hH : Measurable H := .of_eval fun i ↦ (hYm i).prodMk (h.measurable' i)
    have hstep : ∫⁻ ω, g (fun i ↦ (Y i ω, X i ω)) ∂P = ∫⁻ ω, ψ (H ω, Y n ω) ∂P :=
      h.lintegral_history_succ hY hg
    -- some choice `φ` of the last state, a function of the past, is at least as good as `Y n`
    rw [hstep] at hg_top
    obtain ⟨φ, hφ, hφ_le, hφ_top⟩ := exists_measurable_lintegral_le_lintegral_comp
      hH.aemeasurable (hYm n).aemeasurable hψ hg_top
    have hg' : Measurable fun h ↦ ψ (h, φ h) := hψ.comp (measurable_id.prodMk hφ)
    obtain ⟨a, ha, hle⟩ := ih (g := fun h ↦ ψ (h, φ h)) hg' hφ_top
    -- the strategy plays as in the induction hypothesis, and then uses `φ`
    let b := Function.update a n fun x ↦ φ (strategyHistory a n x)
    have hba (i : ℕ) (hi : i < n) : b i = a i := Function.update_of_ne hi.ne _ _
    have hbn : b n = fun x ↦ φ (strategyHistory a n x) := Function.update_self _ _ _
    have hb (k : ℕ) : Measurable (b k) := by
      by_cases hk : k = n
      · subst hk
        rw [hbn]
        exact hφ.comp (measurable_strategyHistory ha k)
      · simpa only [b, Function.update_of_ne hk] using ha k
    refine ⟨b, hb, ?_⟩
    calc ∫⁻ ω, g (fun i ↦ (Y i ω, X i ω)) ∂P
    _ ≤ ∫⁻ ω, ψ (H ω, φ (H ω)) ∂P := hstep.trans_le hφ_le
    _ ≤ ∫⁻ x, ψ (strategyHistory a n (initSeg n x), φ (strategyHistory a n (initSeg n x)))
          ∂γ.strategyLaw ha := by simpa only [strategyHistory_initSeg] using hle
    _ = ∫⁻ x, ψ (strategyHistory a n (initSeg n x), b n (initSeg n x)) ∂γ.strategyLaw hb := by
      have hG : Measurable fun x ↦ ψ (strategyHistory a n x, φ (strategyHistory a n x)) :=
        hg'.comp (measurable_strategyHistory ha n)
      rw [hbn, ← lintegral_map hG (measurable_initSeg n), ← lintegral_map hG (measurable_initSeg n),
        Kernel.map_initSeg_strategyLaw_congr hb ha hba]
    _ = ∫⁻ x, g (fun i ↦ (b i (initSeg i x), x i)) ∂γ.strategyLaw hb := by
      have hhist (x : ℕ → 𝓧) : strategyHistory a n (initSeg n x) =
          fun i : Fin n ↦ (b i (initSeg i x), x i) := by
        rw [strategyHistory_initSeg]
        exact funext fun i ↦ by rw [hba i i.isLt]
      simp_rw [(Kernel.hasCondLaws_strategyLaw hb).lintegral_history_succ
        (fun k ↦ (hb k).comp (Filtration.measurable_piLT_initSeg le_rfl)) hg, ψ, hhist]

/-- **The supremum over the deterministic strategies is at least the mean of a randomized one**,
finite or not. In the setting of
`ProbabilityTheory.HasCondLaws.exists_lintegral_le_lintegral_strategyLaw`, for every `c` smaller
than the mean of `g`, which may be infinite, some deterministic strategy gives to `g` a mean larger
than `c`. -/
theorem HasCondLaws.exists_lt_lintegral_strategyLaw [StandardBorelSpace 𝓨]
    (h : HasCondLaws X (fun n ω ↦ γ (Y n ω)) ℱ P) (hY : ∀ n, Measurable[ℱ n] (Y n)) {n : ℕ}
    {g : (Fin n → 𝓨 × 𝓧) → ℝ≥0∞} (hg : Measurable g) {c : ℝ≥0∞}
    (hc : c < ∫⁻ ω, g (fun i ↦ (Y i ω, X i ω)) ∂P) :
    ∃ (a : (n : ℕ) → (Fin n → 𝓧) → 𝓨) (ha : ∀ n, Measurable (a n)),
      c < ∫⁻ x, g (fun i ↦ (a i (initSeg i x), x i)) ∂γ.strategyLaw ha := by
  have := h.isProbabilityMeasure
  -- the means of the functions `min g m` converge to the mean of `g`
  rw [lintegral_eq_iSup_lintegral_min_natCast, lt_iSup_iff] at hc
  obtain ⟨m, hm⟩ := hc
  obtain ⟨a, ha, hle⟩ := h.exists_lintegral_le_lintegral_strategyLaw hY
    (g := fun p ↦ min (g p) m) (hg.min measurable_const)
    ((lintegral_mono fun _ ↦ min_le_right _ _).trans_lt (by simp)).ne
  exact ⟨a, ha, (hm.trans_le hle).trans_le (lintegral_mono fun _ ↦ min_le_left _ _)⟩

end ProbabilityTheory
