/-
Copyright (c) 2027 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.EDetector.Seeded.Delay

import TauCeti.MeasureTheory.Constructions.Pi.Append

/-!
# An alarm chosen after a guess

An alarm that reads auxiliary variables `u` of law `π` can use `t` observations `x` to choose which
alarm to run on the next ones [EVR26, Note 61]. The pair `h = (u, x)` is the *guess*, and the alarm
run after it is `T (h, ·)`, for a time `T` of the guess and of a sequence of observations. The
alarm `ProbabilityTheory.guessedAlarm t T` is raised `t` observations after the start, plus the time
at which `T (h, ·)` is raised on the observations after the first `t`. The guess is made once, and
may be made before or after the change, or while it happens.

Without a change, the observations after the first `t` are independent of the guess. So if, under
each law `P` of a null, the chosen alarm has a mean at least `b` with probability at least `c` for
the guess, then the average run length is at least `c * b`: nothing is asked of the other guesses.
With a change from a law of the null to `Q`, if every guess chooses an alarm whose robust Lorden
delay is at most `D`, then the delay of Lorden is at most `t + D`, whatever the guess is.

## Main definitions

* `ProbabilityTheory.guessedAlarm t T`: the alarm that reads `t` observations `x` and the auxiliary
  variables `u`, and then runs the alarm `T ((u, x), ·)` on the next observations.

## Main statements

* `ProbabilityTheory.IsAlarm.guessedAlarm`: it is an alarm, for auxiliary variables known at the
  start.
* `ProbabilityTheory.lintegral_guessedAlarm`: its mean under an i.i.d. law is the mean over the
  guess of `t` plus the mean of the chosen alarm.
* `ProbabilityTheory.mul_le_robustARL_guessedAlarm`: its robust average run length is at least
  `c * b` if, under every member of the null, the mean of the chosen alarm is at least `b` with
  probability at least `c`.
* `ProbabilityTheory.seededLordenDelay_guessedAlarm_le`: for a null of probability measures and a
  probability measure `Q`, its delay of Lorden is at most `t + D` if every chosen alarm has a robust
  Lorden delay at most `D`.

## Implementation notes

The time `T` is a function on `(𝓢 × (Fin t → 𝓧)) × (ℕ → 𝓧)`, so that it is itself an alarm that
reads auxiliary variables, the guess. Its measurability in the guess is then part of the hypothesis
that it is an alarm.

The construction is adapted from `EValuesResearch/Results/DetectionDelay/GuessedAlarm.lean` in
`RemyDegenne/evalues_research` at commit `d64e10e`, where the alarm after the guess is the first
time at which a Shiryaev–Roberts statistic along blocks reaches a level.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 61, `results/61-change-detection-rate.md`.
-/

public section

open MeasureTheory Set
open TauCeti.Probability (shift measurable_shift_iterate)
open scoped ENNReal

namespace ProbabilityTheory

variable {𝓢 𝓧 : Type*} {m𝓢 : MeasurableSpace 𝓢} {m𝓧 : MeasurableSpace 𝓧} {π : Measure 𝓢}
  {S₁ : Set (Measure 𝓧)} {P Q : Measure 𝓧} {t : ℕ}
  {T T' : (𝓢 × (Fin t → 𝓧)) × (ℕ → 𝓧) → WithTop ℕ}

/-- **An alarm chosen after a guess.** The alarm reads the auxiliary variables `u` and the first `t`
observations `x`, and then runs the alarm `T ((u, x), ·)` on the observations after the first
`t`. -/
def guessedAlarm (t : ℕ) (T : (𝓢 × (Fin t → 𝓧)) × (ℕ → 𝓧) → WithTop ℕ) (p : 𝓢 × (ℕ → 𝓧)) :
    WithTop ℕ :=
  t + T ((p.1, initSeg t p.2), (shift 𝓧)^[t] p.2)

/-- The alarm chosen after a guess is raised `t` observations after the start, plus the time at
which the chosen alarm is raised on the observations after the first `t`. -/
lemma guessedAlarm_apply (T : (𝓢 × (Fin t → 𝓧)) × (ℕ → 𝓧) → WithTop ℕ) (p : 𝓢 × (ℕ → 𝓧)) :
    guessedAlarm t T p = t + T ((p.1, initSeg t p.2), (shift 𝓧)^[t] p.2) :=
  (rfl)

/-- The alarm chosen after a guess, on the observations `x` of the guess followed by a sequence
`y`. -/
@[simp]
lemma guessedAlarm_appendSeq (T : (𝓢 × (Fin t → 𝓧)) × (ℕ → 𝓧) → WithTop ℕ) (u : 𝓢)
    (x : Fin t → 𝓧) (y : ℕ → 𝓧) : guessedAlarm t T (u, appendSeq x y) = t + T ((u, x), y) := by
  simp [guessedAlarm_apply]

/-- The alarm chosen after a guess is monotone in the chosen alarms. -/
@[gcongr]
lemma guessedAlarm_mono (h : T ≤ T') : guessedAlarm t T ≤ guessedAlarm t T' := fun p ↦ by
  rw [guessedAlarm_apply, guessedAlarm_apply]
  gcongr
  exact h _

/-- The alarm chosen after a guess is measurable if the chosen alarms are jointly measurable in the
guess and in the observations. -/
@[fun_prop]
lemma measurable_guessedAlarm (hT : Measurable T) : Measurable (guessedAlarm t T) := by
  have h : Measurable fun p : 𝓢 × (ℕ → 𝓧) ↦ T ((p.1, initSeg t p.2), (shift 𝓧)^[t] p.2) :=
    hT.comp ((measurable_fst.prodMk ((measurable_initSeg t).comp measurable_snd)).prodMk
      ((measurable_shift_iterate t).comp measurable_snd))
  exact (Measurable.of_discrete (f := fun n : WithTop ℕ ↦ t + n)).comp h

/-- **The alarm chosen after a guess is an alarm**, for auxiliary variables known at the start, if
the chosen alarm is one when the guess is known at its start. -/
theorem IsAlarm.guessedAlarm (hT : IsAlarm T ((⊤ : Filtration ℕ inferInstance).prod .piLT)) :
    IsAlarm (guessedAlarm t T) ((⊤ : Filtration ℕ m𝓢).prod .piLT) := by
  refine ⟨fun n ↦ ?_, fun p ↦ ?_⟩
  · rcases lt_or_ge n t with hn | hn
    · -- no alarm is raised before the guess
      convert MeasurableSet.empty using 1
      refine eq_empty_of_forall_notMem fun p hp ↦ hn.not_ge (Nat.cast_le (α := WithTop ℕ).1 ?_)
      rw [mem_ofPred_eq, guessedAlarm_apply] at hp
      exact le_self_add.trans hp
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hn
      have h : Measurable[(⊤ : Filtration ℕ m𝓢).prod .piLT (t + n),
          (⊤ : Filtration ℕ inferInstance).prod .piLT n]
          fun p : 𝓢 × (ℕ → 𝓧) ↦ ((p.1, initSeg t p.2), (shift 𝓧)^[t] p.2) := by
        rw [Filtration.prod_apply, Filtration.prod_apply, Filtration.top_apply,
          Filtration.top_apply]
        exact (measurable_fst.prodMk ((Filtration.measurable_piLT_initSeg hn).comp
          measurable_snd)).prodMk ((measurable_piLT_shift_iterate le_rfl).comp measurable_snd)
      convert h (hT.isStoppingTime n) using 1
      ext p
      simp [guessedAlarm_apply]
  · rw [guessedAlarm_apply]
    exact (hT.one_le _).trans le_add_self

/-- **The mean of an alarm chosen after a guess**, under the i.i.d. law of a probability measure `P`
and a law `π` of the auxiliary variables: the mean over the guess of `t` plus the mean of the chosen
alarm. -/
theorem lintegral_guessedAlarm [SFinite π] [IsProbabilityMeasure P] (hT : Measurable T) :
    ∫⁻ p, ENat.toENNReal (guessedAlarm t T p) ∂π.prod (Measure.infinitePi fun _ : ℕ ↦ P) =
      ∫⁻ h, (t + ∫⁻ y, ENat.toENNReal (T (h, y)) ∂Measure.infinitePi fun _ : ℕ ↦ P)
        ∂π.prod (Measure.pi fun _ : Fin t ↦ P) := by
  -- the guess, followed by independent observations of law `P`
  have hmp : MeasurePreserving
      (fun p : (𝓢 × (Fin t → 𝓧)) × (ℕ → 𝓧) ↦ (p.1.1, appendSeq p.1.2 p.2))
      ((π.prod (Measure.pi fun _ : Fin t ↦ P)).prod (Measure.infinitePi fun _ : ℕ ↦ P))
      (π.prod (Measure.infinitePi fun _ : ℕ ↦ P)) :=
    ((MeasurePreserving.id π).prod (measurePreserving_appendSeq (fun _ ↦ P) t)).comp
      (measurePreserving_prodAssoc _ _ _)
  rw [← hmp.lintegral_comp (by fun_prop), lintegral_prod _ (by fun_prop)]
  refine lintegral_congr fun h ↦ ?_
  simp [lintegral_add_left measurable_const]

/-- **The average run length of an alarm chosen after a guess.** If, under every member `P` of a set
`S₁` of probability measures, the chosen alarm has mean at least `b` with probability at least `c`
for the guess, then the robust average run length is at least `c * b`. -/
theorem mul_le_robustARL_guessedAlarm [SFinite π] (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    (hT : Measurable T) {b c : ℝ≥0∞}
    (h : ∀ P ∈ S₁, c ≤ π.prod (Measure.pi fun _ : Fin t ↦ P)
      {h | b ≤ ∫⁻ y, ENat.toENNReal (T (h, y)) ∂Measure.infinitePi fun _ : ℕ ↦ P}) :
    c * b ≤ robustARL (guessedAlarm t T) (image2 Measure.prod {π} (iidNull S₁)) := by
  rw [le_robustARL_iff, image2_singleton_left]
  rintro _ ⟨_, hμ, rfl⟩
  obtain ⟨P, hP, rfl⟩ := mem_iidNull.1 hμ
  have := hS₁ P hP
  have hm : Measurable fun h ↦
      ∫⁻ y, ENat.toENNReal (T (h, y)) ∂Measure.infinitePi fun _ : ℕ ↦ P := by
    fun_prop
  calc c * b
  _ ≤ b * π.prod (Measure.pi fun _ : Fin t ↦ P)
      {h | b ≤ ∫⁻ y, ENat.toENNReal (T (h, y)) ∂Measure.infinitePi fun _ : ℕ ↦ P} := by
    rw [mul_comm]
    gcongr
    exact h P hP
  _ ≤ ∫⁻ h, ∫⁻ y, ENat.toENNReal (T (h, y)) ∂Measure.infinitePi (fun _ : ℕ ↦ P)
      ∂π.prod (Measure.pi fun _ : Fin t ↦ P) := mul_meas_ge_le_lintegral hm b
  _ ≤ _ := by
    rw [lintegral_guessedAlarm hT]
    exact lintegral_mono fun h ↦ le_add_self

/-- **The delay of an alarm chosen after a guess.** If every guess chooses an alarm whose robust
Lorden delay is at most `D`, for a set `S₁` of probability measures before the change and a
probability measure `Q` after it, then the delay of Lorden is at most `t + D`, for auxiliary
variables known at the start. -/
theorem seededLordenDelay_guessedAlarm_le [IsFiniteMeasure π]
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) [IsProbabilityMeasure Q] (hT : Measurable T)
    {D : ℝ≥0∞} (hD : ∀ h, lordenDelay (fun y ↦ T (h, y)) S₁ Q ≤ D) :
    seededLordenDelay (guessedAlarm t T) ⊤ π S₁ Q ≤ t + D := by
  rw [seededLordenDelay_top_le_iff hS₁ (measurable_guessedAlarm hT)]
  intro P hP k
  have := hS₁ P hP
  rcases le_total k t with hk | hk
  · -- the change is during the guess: the guess reads `l` observations after the change
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hk
    refine ae_of_all _ fun ⟨u, x⟩ ↦ ?_
    have hmeas : Measurable fun y ↦
        ENat.toENNReal (guessedAlarm (k + l) T (u, appendSeq x y)) - (k : ℝ≥0∞) := by fun_prop
    rw [← (measurePreserving_appendSeq (fun _ ↦ Q) l).lintegral_comp hmeas,
      lintegral_prod _ (by fun_prop)]
    calc ∫⁻ x', ∫⁻ z, (ENat.toENNReal (guessedAlarm (k + l) T
          (u, appendSeq x (appendSeq x' z))) - k) ∂Measure.infinitePi (fun _ : ℕ ↦ Q)
          ∂Measure.pi fun _ : Fin l ↦ Q
    _ ≤ ∫⁻ x', ((k + l : ℕ) + ∫⁻ z, ENat.toENNReal (T ((u, Fin.append x x'), z))
          ∂Measure.infinitePi (fun _ : ℕ ↦ Q)) ∂Measure.pi fun _ : Fin l ↦ Q := by
      refine lintegral_mono fun x' ↦ ?_
      simp only [← appendSeq_append, guessedAlarm_appendSeq]
      refine (lintegral_mono fun _ ↦ tsub_le_self).trans_eq ?_
      simp [lintegral_add_left measurable_const]
    _ ≤ ∫⁻ x', ((k + l : ℕ) + D) ∂Measure.pi fun _ : Fin l ↦ Q := by
      gcongr with x'
      exact (lintegral_le_lordenDelay hP).trans (hD _)
    _ = (k + l : ℕ) + D := by simp
  · -- the change is `l` observations after the guess
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hmp : MeasurePreserving
        (fun p : (𝓢 × (Fin t → 𝓧)) × (Fin l → 𝓧) ↦ (p.1.1, Fin.append p.1.2 p.2))
        ((π.prod (Measure.pi fun _ : Fin t ↦ P)).prod (Measure.pi fun _ : Fin l ↦ P))
        (π.prod (Measure.pi fun _ : Fin (t + l) ↦ P)) :=
      ((MeasurePreserving.id π).prod (measurePreserving_finAppend fun _ : Fin (t + l) ↦ P)).comp
        (measurePreserving_prodAssoc _ _ _)
    have hmeas : Measurable fun p : 𝓢 × (Fin (t + l) → 𝓧) ↦
        ∫⁻ y, (ENat.toENNReal (guessedAlarm t T (p.1, appendSeq p.2 y)) - (t + l : ℕ))
          ∂Measure.infinitePi fun _ : ℕ ↦ Q := by fun_prop
    have hs := measurableSet_le hmeas (measurable_const (a := (t : ℝ≥0∞) + D))
    rw [← hmp.map_eq, ae_map_iff hmp.measurable.aemeasurable hs]
    refine (Measure.ae_prod_iff_ae_ae (hmp.measurable hs)).2 ?_
    refine ae_of_all _ fun h ↦ ?_
    filter_upwards [ae_lintegral_appendSeq_sub_le_lordenDelay (A := fun y ↦ T (h, y)) (Q := Q)
      hP l] with x hx
    refine le_trans (le_of_eq ?_) ((hx.trans (hD h)).trans le_add_self)
    simp [appendSeq_append, ENNReal.add_sub_add_eq_sub_left]

end ProbabilityTheory
