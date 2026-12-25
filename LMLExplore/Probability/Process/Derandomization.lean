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
import LMLExplore.Probability.ProductMeasure
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Integral.Average
import TauCeti.Probability.Kernel.Randomization

/-!
# Randomized strategies do not do better than deterministic ones

At each round `n`, a player chooses a state `Y n` in a standard Borel space `𝓨`, and then an
observation `X n` is drawn from `γ (Y n)`, for a fixed Markov kernel `γ`. The choice can use all the
past states and observations, and any other information: the conditional law of `X n` given `ℱ n` is
`γ (Y n)`, for a filtration `ℱ` such that `Y n` is `ℱ n`-measurable. A *deterministic strategy* `a`
chooses the state `a n (X 0, …, X (n - 1))`, a measurable function of the past observations. The
law of the observations is then `ProbabilityTheory.strategyLaw`, given by the theorem of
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

* `ProbabilityTheory.strategyLaw γ ha`: the law of the observations for the deterministic
  strategy `a`, with `ha : ∀ n, Measurable (a n)`.

## Main statements

* `ProbabilityTheory.hasCondLaws_strategyLaw`: under this law, the conditional law of the
  observation `n` given the previous ones is `γ y`, for the state `y` that the strategy chooses.
* `ProbabilityTheory.HasCondLaws.hasLaw_strategyLaw`: every sequence with these conditional laws has
  this law.
* `ProbabilityTheory.strategyLaw_const`: if the strategy always chooses `y`, the observations are
  i.i.d. of law `γ y`.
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
open scoped ENNReal unitInterval

namespace ProbabilityTheory

variable {Ω 𝓨 𝓧 : Type*} {mΩ : MeasurableSpace Ω} {m𝓨 : MeasurableSpace 𝓨}
  {m𝓧 : MeasurableSpace 𝓧} {γ : Kernel 𝓨 𝓧} [IsMarkovKernel γ] {a : (n : ℕ) → (Fin n → 𝓧) → 𝓨}
  {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → 𝓧} {Y : ℕ → Ω → 𝓨}

/-! ### The law of the observations of a deterministic strategy -/

/-- The law of the observations for a deterministic strategy `a`: the observation `n` is drawn from
`γ y`, for the state `y = a n x` that the strategy chooses after the tuple `x` of the previous
observations. -/
noncomputable def strategyLaw (γ : Kernel 𝓨 𝓧) [IsMarkovKernel γ] (ha : ∀ n, Measurable (a n)) :
    Measure (ℕ → 𝓧) :=
  Kernel.trajMeasureFin fun n ↦ γ.comap (a n) (ha n)

lemma strategyLaw_def (γ : Kernel 𝓨 𝓧) [IsMarkovKernel γ] (ha : ∀ n, Measurable (a n)) :
    strategyLaw γ ha = Kernel.trajMeasureFin fun n ↦ γ.comap (a n) (ha n) :=
  (rfl)

instance (ha : ∀ n, Measurable (a n)) : IsProbabilityMeasure (strategyLaw γ ha) := by
  rw [strategyLaw_def]
  infer_instance

/-- Under the law of a deterministic strategy `a`, the conditional distribution of the observation
`n` given the previous ones is `γ ∘ a n`. -/
lemma hasCondDistrib_strategyLaw (ha : ∀ n, Measurable (a n)) (n : ℕ) :
    HasCondDistrib (fun x : ℕ → 𝓧 ↦ x n) (initSeg n) (γ.comap (a n) (ha n)) (strategyLaw γ ha) := by
  rw [initSeg_def]
  exact Kernel.hasCondDistrib_trajMeasureFin n

/-- Under the law of a deterministic strategy, the conditional law of the observation `n` given the
previous ones is `γ y`, for the state `y` that the strategy chooses. -/
theorem hasCondLaws_strategyLaw (ha : ∀ n, Measurable (a n)) :
    HasCondLaws (fun n (x : ℕ → 𝓧) ↦ x n) (fun n x ↦ γ (a n (initSeg n x))) Filtration.piLT
      (strategyLaw γ ha) where
  isProbabilityMeasure := inferInstance
  measurable n := Filtration.measurable_piLT_apply n.lt_succ_self
  exists_hasCondDistrib n := ⟨_, (hasCondDistrib_strategyLaw ha n).id_of_le_comap
    (Filtration.le _ n) (Filtration.measurable_piLT_initSeg le_rfl)
    (Filtration.piLT_eq_comap_initSeg n).le, .rfl⟩

/-- **Uniqueness of the law of the observations.** If the conditional law of `X n` given `ℱ n` is
`γ y`, for the state `y` that a deterministic strategy chooses after the previous observations, then
the law of the sequence `X` is the law of this strategy. -/
theorem HasCondLaws.hasLaw_strategyLaw (ha : ∀ n, Measurable (a n))
    (h : HasCondLaws X (fun n ω ↦ γ (a n (initSeg n (X · ω)))) ℱ P) :
    HasLaw (fun ω n ↦ X n ω) (strategyLaw γ ha) P := by
  have := h.isProbabilityMeasure
  refine Kernel.hasLaw_trajMeasureFin h.measurable' fun n ↦ ?_
  simpa only [initSeg_def] using h.hasCondDistrib_initSeg (κ := γ.comap (a n) (ha n)) .rfl

/-- If the strategy always chooses the state `y`, the observations are i.i.d. of law `γ y`. -/
@[simp]
theorem strategyLaw_const (y : 𝓨) :
    strategyLaw γ (a := fun _ _ ↦ y) (fun _ ↦ measurable_const) =
      Measure.infinitePi fun _ ↦ γ y := by
  have hlaw := Kernel.hasLaw_trajMeasureFin (P := Measure.infinitePi fun _ : ℕ ↦ γ y)
    (Y := fun n x ↦ x n) (κ' := fun n ↦ γ.comap (fun _ : Fin n → 𝓧 ↦ y) measurable_const)
    (fun n ↦ measurable_pi_apply n) fun n ↦ ?_
  · rw [strategyLaw_def, ← hlaw.map_eq]
    exact Measure.map_id
  · have hind := (indepFun_initSeg_shift_iterate (γ y) n).comp measurable_id (measurable_pi_apply 0)
    simp only [Function.comp_def, TauCeti.Probability.shift_iterate_apply, zero_add, id_eq] at hind
    have h := hind.hasCondDistrib_const (measurable_initSeg n).aemeasurable
      (hasLaw_eval_infinitePi (fun _ : ℕ ↦ γ y) n)
    simp only [initSeg_def] at h
    exact h

/-- The laws of the first `n` observations for two strategies that agree before the round `n`. -/
private lemma map_initSeg_strategyLaw_congr {b : (n : ℕ) → (Fin n → 𝓧) → 𝓨}
    (ha : ∀ n, Measurable (a n)) (hb : ∀ n, Measurable (b n)) {n : ℕ} (hab : ∀ i < n, a i = b i) :
    (strategyLaw γ ha).map (initSeg n) = (strategyLaw γ hb).map (initSeg n) := by
  rw [initSeg_def]
  refine Kernel.eq_trajMeasureFin_map (Y := fun k (x : ℕ → 𝓧) ↦ x k)
    (fun k ↦ measurable_pi_apply k) fun i hi ↦ ?_
  have h := hasCondDistrib_strategyLaw (γ := γ) ha i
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

/-- The first `n + 1` terms of a sequence are the first `n` ones, followed by the last one. -/
private lemma eq_snoc {α : Type*} (n : ℕ) (u : ℕ → α) :
    (fun i : Fin (n + 1) ↦ u i) = Fin.snoc (α := fun _ ↦ α) (fun i : Fin n ↦ u i) (u n) := by
  funext i
  induction i using Fin.lastCases with
  | last => simp
  | cast i => simp

/-- A function of a tuple with one more entry is measurable. -/
private lemma measurable_comp_snoc {n : ℕ} {g : (Fin (n + 1) → 𝓨 × 𝓧) → ℝ≥0∞} (hg : Measurable g) :
    Measurable fun p : ((Fin n → 𝓨 × 𝓧) × 𝓨) × 𝓧 ↦
      g (Fin.snoc (α := fun _ ↦ 𝓨 × 𝓧) p.1.1 (p.1.2, p.2)) := by
  have h := hg.comp ((MeasurableEquiv.finSuccProd (𝓨 × 𝓧) n).symm.measurable.comp
    (MeasurableEquiv.prodAssoc (α := Fin n → 𝓨 × 𝓧) (β := 𝓨) (γ := 𝓧)).measurable)
  convert h using 2 with p
  simp [MeasurableEquiv.prodAssoc]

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
        ∫⁻ x, g (fun i ↦ (a i (initSeg i x), x i)) ∂strategyLaw γ ha := by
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
      (κ := γ.comap Prod.snd measurable_snd) (measurable_comp_snoc hg)
    have hHn : Measurable[ℱ n] H := @Measurable.of_eval _ _ _ (ℱ n) _ _ fun i ↦
      ((hY i).mono (ℱ.mono i.isLt.le) le_rfl).prodMk
        ((h.measurable i).mono (ℱ.mono i.isLt) le_rfl)
    have hH : Measurable H := hHn.mono (ℱ.le n) le_rfl
    have hYn : Measurable (Y n) := (hY n).mono (ℱ.le n) le_rfl
    have hstep : ∫⁻ ω, g (fun i ↦ (Y i ω, X i ω)) ∂P = ∫⁻ ω, ψ (H ω, Y n ω) ∂P := by
      simp_rw [fun ω ↦ eq_snoc n fun i ↦ (Y i ω, X i ω)]
      refine (h.hasCondLaw n).lintegral_comp
        (fun ω x ↦ g (Fin.snoc (α := fun _ ↦ 𝓨 × 𝓧) (H ω) (Y n ω, x))) ?_
      exact (measurable_comp_snoc hg).comp
        (((hHn.comp measurable_fst).prodMk ((hY n).comp measurable_fst)).prodMk measurable_snd)
    -- the last state is a function of the past and of an independent uniform variable
    obtain ⟨f, hf, hfeq⟩ :=
      TauCeti.Probability.exists_measurable_map_prod_volume_eq_map_prodMk (μ := P) H (Y n) hH
        hYn.aemeasurable
    have hf' : Measurable fun p : Ω × I ↦ (H p.1, f (H p.1) p.2) :=
      (hH.comp measurable_fst).prodMk (hf.comp ((hH.comp measurable_fst).prodMk measurable_snd))
    have hmean : ∫⁻ ω, ψ (H ω, Y n ω) ∂P = ∫⁻ u : I, ∫⁻ ω, ψ (H ω, f (H ω) u) ∂P := by
      rw [← lintegral_map hψ (hH.prodMk hYn), ← hfeq, lintegral_map hψ hf',
        lintegral_prod_symm (fun p : Ω × I ↦ ψ (H p.1, f (H p.1) p.2)) (hψ.comp hf').aemeasurable]
    -- some value `u` of this variable is at least as good as the mean, and gives a finite mean
    rw [hstep, hmean] at hg_top
    have hae := ae_lt_top (hψ.comp hf').lintegral_prod_left' hg_top
    obtain ⟨u, hu_top, hu⟩ := exists_notMem_null_lintegral_le hg_top (ae_iff.1 hae)
    have hfu : Measurable fun h ↦ f h u := hf.comp measurable_prodMk_right
    have hg' : Measurable fun h ↦ ψ (h, f h u) := hψ.comp (measurable_id.prodMk hfu)
    obtain ⟨a, ha, hle⟩ := ih (g := fun h ↦ ψ (h, f h u)) hg' (not_not.1 hu_top).ne
    -- the strategy plays as in the induction hypothesis, and then uses `u`
    let b := Function.update a n fun x ↦ f (strategyHistory a n x) u
    have hba (i : ℕ) (hi : i < n) : b i = a i := Function.update_of_ne hi.ne _ _
    have hbn : b n = fun x ↦ f (strategyHistory a n x) u := Function.update_self _ _ _
    have hb (k : ℕ) : Measurable (b k) := by
      by_cases hk : k = n
      · subst hk
        rw [hbn]
        exact hfu.comp (measurable_strategyHistory ha k)
      · simpa only [b, Function.update_of_ne hk] using ha k
    refine ⟨b, hb, ?_⟩
    calc ∫⁻ ω, g (fun i ↦ (Y i ω, X i ω)) ∂P
    _ ≤ ∫⁻ ω, ψ (H ω, f (H ω) u) ∂P := by rwa [hstep, hmean]
    _ ≤ ∫⁻ x, ψ (strategyHistory a n (initSeg n x), f (strategyHistory a n (initSeg n x)) u)
          ∂strategyLaw γ ha := by simpa only [strategyHistory_initSeg] using hle
    _ = ∫⁻ x, ψ (strategyHistory a n (initSeg n x), b n (initSeg n x)) ∂strategyLaw γ hb := by
      have hG : Measurable fun x ↦ ψ (strategyHistory a n x, f (strategyHistory a n x) u) :=
        hg'.comp (measurable_strategyHistory ha n)
      rw [hbn, ← lintegral_map hG (measurable_initSeg n), ← lintegral_map hG (measurable_initSeg n),
        map_initSeg_strategyLaw_congr hb ha hba]
    _ = ∫⁻ x, g (fun i ↦ (b i (initSeg i x), x i)) ∂strategyLaw γ hb := by
      have hhist (x : ℕ → 𝓧) : strategyHistory a n (initSeg n x) =
          fun i : Fin n ↦ (b i (initSeg i x), x i) := by
        rw [strategyHistory_initSeg]
        exact funext fun i ↦ by rw [hba i i.isLt]
      simp_rw [fun x : ℕ → 𝓧 ↦ eq_snoc n fun i ↦ (b i (initSeg i x), x i), ← hhist]
      have hF : Measurable fun p : (Fin n → 𝓧) × 𝓧 ↦
          g (Fin.snoc (α := fun _ ↦ 𝓨 × 𝓧) (strategyHistory a n p.1) (b n p.1, p.2)) :=
        (measurable_comp_snoc hg).comp
          ((((measurable_strategyHistory ha n).prodMk (hb n)).comp measurable_fst).prodMk
            measurable_snd)
      exact ((hasCondDistrib_strategyLaw hb n).lintegral_comp_prodMk_eq_lintegral_lintegral hF).symm

/-- **The deterministic strategies have the same supremum as the randomized ones.** In the setting
of `ProbabilityTheory.HasCondLaws.exists_lintegral_le_lintegral_strategyLaw`, for every `c` smaller
than the mean of `g`, which may be infinite, some deterministic strategy gives to `g` a mean larger
than `c`. -/
theorem HasCondLaws.exists_lt_lintegral_strategyLaw [StandardBorelSpace 𝓨]
    (h : HasCondLaws X (fun n ω ↦ γ (Y n ω)) ℱ P) (hY : ∀ n, Measurable[ℱ n] (Y n)) {n : ℕ}
    {g : (Fin n → 𝓨 × 𝓧) → ℝ≥0∞} (hg : Measurable g) {c : ℝ≥0∞}
    (hc : c < ∫⁻ ω, g (fun i ↦ (Y i ω, X i ω)) ∂P) :
    ∃ (a : (n : ℕ) → (Fin n → 𝓧) → 𝓨) (ha : ∀ n, Measurable (a n)),
      c < ∫⁻ x, g (fun i ↦ (a i (initSeg i x), x i)) ∂strategyLaw γ ha := by
  have := h.isProbabilityMeasure
  -- the means of the functions `min g m` converge to the mean of `g`
  rw [lintegral_eq_iSup_lintegral_min_natCast, lt_iSup_iff] at hc
  obtain ⟨m, hm⟩ := hc
  obtain ⟨a, ha, hle⟩ := h.exists_lintegral_le_lintegral_strategyLaw hY
    (g := fun p ↦ min (g p) m) (hg.min measurable_const)
    ((lintegral_mono fun _ ↦ min_le_right _ _).trans_lt (by simp)).ne
  exact ⟨a, ha, (hm.trans_le hle).trans_le (lintegral_mono fun _ ↦ min_le_left _ _)⟩

end ProbabilityTheory
