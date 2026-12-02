/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.CountableCover
public import Mathlib.Probability.Process.PartitionFiltration
import LMLExplore.EValues.BipolarRate.Finite
import LMLExplore.MeasureTheory.MeasurableSpace.CountablyGenerated
import Statlib.Divergence.FDiv.TrimApprox
import Statlib.Divergence.KullbackLeibler.Basic
import Statlib.ForMathlib.MeasureTheory.Measure.Trim

/-!
# The rate along countable covers through countably generated sub-σ-algebras

The bipolar rate `bipolarRate Q S` of a probability measure `Q` against the i.i.d. null of a set
`S` of probability measures can be smaller than the smallest relative entropy `klInf Q S`. This
file shows that the gap disappears once `S` may be cut into countably many pieces, as long as the
σ-algebra is countably generated, and that a countably generated σ-algebra is exactly what the
rate along countable covers sees.

For a countably generated sub-σ-algebra `m` and every `c` below the smallest relative entropy
`klInf (Q.trim hm) ((·.trim hm) '' S)` between the restrictions to `m`, there is a countable cover
`S = ⋃ k, C k` with `c ≤ bipolarRate Q (C k)` for every `k`. Conversely, countably many bipolar
rates are all kept by the restrictions to one countably generated sub-σ-algebra. Together: the
rate `sigmaBipolarRate Q S` along countable covers, the supremum over the countable covers
`S = ⋃ k, C k` of `⨅ k, bipolarRate Q (C k)`, is the largest value of
`klInf (Q.trim hm) ((·.trim hm) '' S)` over the countably generated sub-σ-algebras `m`, and this
largest value is attained [EVR26, Note 47, Theorem 4′]. In particular it is `klInf Q S` on a
countably generated space [EVR26, Note 47, Theorem 4].

## Main statements

* `ProbabilityTheory.exists_iUnion_eq_forall_le_bipolarRate_of_lt_klDiv_trim`: for a countably
  generated sub-σ-algebra `m`, a level `c` below `klDiv (Q.trim hm) (P.trim hm)` for every
  `P ∈ S` is below the bipolar rates of the pieces of a countable cover of `S`.
* `ProbabilityTheory.exists_iUnion_eq_forall_le_bipolarRate_of_lt_klInf_trim`: for a countably
  generated sub-σ-algebra `m`, every level below `klInf (Q.trim hm) ((·.trim hm) '' S)` is below
  the bipolar rates of the pieces of a countable cover of `S`.
* `ProbabilityTheory.klInf_trim_le_sigmaBipolarRate`: for a countably generated sub-σ-algebra `m`,
  `klInf (Q.trim hm) ((·.trim hm) '' S) ≤ sigmaBipolarRate Q S`.
* `ProbabilityTheory.sigmaBipolarRate_eq_klInf`: on a countably generated space, the rate along
  countable covers is the smallest relative entropy, `sigmaBipolarRate Q S = klInf Q S`
  [EVR26, Note 47, Theorem 4].
* `ProbabilityTheory.exists_countablyGenerated_forall_lt_bipolarRate_trim`: for countably many
  levels `t k < bipolarRate Q (S k)`, one countably generated sub-σ-algebra `m` has
  `t k < bipolarRate (Q.trim hm) ((·.trim hm) '' S k)` for every `k`.
* `ProbabilityTheory.exists_sigmaBipolarRate_eq_klInf_trim`,
  `ProbabilityTheory.sigmaBipolarRate_eq_iSup_klInf_trim`: on any measurable space,
  `sigmaBipolarRate Q S` is the supremum of `klInf (Q.trim hm) ((·.trim hm) '' S)` over the
  countably generated sub-σ-algebras `m`, and some `m` attains it [EVR26, Note 47, Theorem 4′].

## Implementation notes

The proofs are the referee's proof of [EVR26, Note 47, Theorem 4′].

For the lower bound on `sigmaBipolarRate Q S`, the countably generated σ-algebra `m` is the union
of the filtration `countableFiltration` of finite σ-algebras, and the relative entropies of the
restrictions to the `k`-th of them increase to the relative entropy of the restrictions to `m`
(Statlib's `tendsto_fDiv_trim_of_iSup_eq`, the theorem of Gel'fand, Yaglom and Perez and of
Dobrushin). The `k`-th piece is the set of the `P ∈ S` whose restriction to the `k`-th σ-algebra
is at relative entropy more than `c` from that of `Q`. A σ-algebra with finitely many measurable
sets is a finite alphabet, on which the bipolar rate is `klInf`
(`ProbabilityTheory.bipolarRate_eq_klInf_of_finite_measurableSet`), and restricting to a
sub-σ-algebra does not increase the bipolar rate (`ProbabilityTheory.bipolarRate_trim_le`).

For the upper bound, each piece of a cover has an e-variable of finitely many observations whose
expected logarithm is close to its bipolar rate. Countably many measurable functions on powers of
`𝓧` are functions of the images of the coordinates by one measurable map `q : 𝓧 → ℕ → Bool`
(`MeasurableSpace.exists_measurable_forall_eq_measurable_comp_piMap`), so they read only the
countably generated σ-algebra `m` pulled back along `q`, and they are e-variables of the
restrictions to `m` (`ProbabilityTheory.IsEVar.eintegral_log_le_maxLogGrowth_map`). The bipolar
rate of the restrictions is at most their relative entropy
(`ProbabilityTheory.bipolarRate_le_klDiv`).
Taking one cover for each rational level below `sigmaBipolarRate Q S` gives a single `m` that
attains the supremum.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 47, *Regret constants for one-sided models*, Theorems 4 and 4′.
-/

public section

open MeasureTheory InformationTheory Filter MeasurableSpace
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {𝓧 : Type*}

/-- **Countable covers along a countably generated sub-σ-algebra** [EVR26, Note 47, proof of
Theorem 4′]. Let `m` be a countably generated sub-σ-algebra. If
`c < klDiv (Q.trim hm) (P.trim hm)` for every `P ∈ S`, then `S` is the union of countably many
pieces `C k` with `c ≤ bipolarRate Q (C k)`. -/
theorem exists_iUnion_eq_forall_le_bipolarRate_of_lt_klDiv_trim {m m𝓧 : MeasurableSpace 𝓧}
    (Q : Measure 𝓧) [IsProbabilityMeasure Q] (S : Set (Measure 𝓧))
    (hS : ∀ P ∈ S, IsProbabilityMeasure P) [hmc : @CountablyGenerated 𝓧 m] (hm : m ≤ m𝓧) {c : ℝ≥0∞}
    (hc : ∀ P ∈ S, c < klDiv (Q.trim hm) (P.trim hm)) :
    ∃ C : ℕ → Set (Measure 𝓧), ⋃ k, C k = S ∧ ∀ k, (c : EReal) ≤ bipolarRate Q (C k) := by
  let ℱ := @countableFiltration 𝓧 m hmc
  have hℱ (k : ℕ) : ℱ k ≤ m𝓧 := (ℱ.le k).trans hm
  refine ⟨fun k ↦ {P ∈ S | c < klDiv (Q.trim (hℱ k)) (P.trim (hℱ k))}, ?_, fun k ↦ ?_⟩
  · refine (Set.iUnion_subset fun k ↦ Set.sep_subset _ _).antisymm fun P hP ↦ ?_
    have := hS P hP
    -- the relative entropies along the countable filtration increase to the one on `m`
    have h := @tendsto_fDiv_trim_of_iSup_eq 𝓧 m (Q.trim hm) (P.trim hm) klDivFun _ _ ℱ
      (@iSup_countableFiltration 𝓧 m hmc)
    simp_rw [trim_trim, ← klDiv_eq_fDiv] at h
    obtain ⟨k, hk⟩ := (h.eventually (lt_mem_nhds (hc P hP))).exists
    exact Set.mem_iUnion.2 ⟨k, hP, hk⟩
  · -- on the finite `k`-th σ-algebra, the bipolar rate of the restrictions is their `klInf`
    set C := {P ∈ S | c < klDiv (Q.trim (hℱ k)) (P.trim (hℱ k))}
    have hC (P : Measure 𝓧) (hP : P ∈ C) : IsProbabilityMeasure P := hS P hP.1
    have hCk : ∀ R ∈ (fun P ↦ P.trim (hℱ k)) '' C, @IsProbabilityMeasure 𝓧 (ℱ k) R :=
      Set.forall_mem_image.2 fun P hP ↦ have := hC P hP; inferInstance
    refine le_trans ?_ (bipolarRate_trim_le Q (fun P hP ↦ have := hC P hP; inferInstance) (hℱ k))
    rw [@bipolarRate_eq_klInf_of_finite_measurableSet 𝓧 (ℱ k) _ _ _ hCk
      (@finite_setOf_measurableSet_countableFiltration 𝓧 m hmc k)]
    refine le_klInf_iff.2 (Set.forall_mem_image.2 fun P hP ↦ ?_)
    have := hC P hP
    rw [@klIntegral_eq_klDiv 𝓧 (ℱ k) _ _ _ _ (by simp)]
    exact EReal.coe_ennreal_le_coe_ennreal_iff.2 hP.2.le

/-- **Countable covers along a countably generated sub-σ-algebra, from `klInf`** [EVR26, Note 47,
proof of Theorem 4′]. Let `m` be a countably generated sub-σ-algebra. For every `c` below the
smallest relative entropy `klInf (Q.trim hm) ((·.trim hm) '' S)` between the restrictions to `m`,
the null `S` of probability measures is the union of countably many pieces `C k` with
`c ≤ bipolarRate Q (C k)`. -/
theorem exists_iUnion_eq_forall_le_bipolarRate_of_lt_klInf_trim {m m𝓧 : MeasurableSpace 𝓧}
    (Q : Measure 𝓧) [IsProbabilityMeasure Q] (S : Set (Measure 𝓧))
    (hS : ∀ P ∈ S, IsProbabilityMeasure P) [@CountablyGenerated 𝓧 m] (hm : m ≤ m𝓧) {c : EReal}
    (hc : c < klInf (Q.trim hm) ((fun P ↦ P.trim hm) '' S)) :
    ∃ C : ℕ → Set (Measure 𝓧), ⋃ k, C k = S ∧ ∀ k, c ≤ bipolarRate Q (C k) := by
  rcases le_or_gt c 0 with hc0 | hc0
  · exact ⟨fun _ ↦ S, Set.iUnion_const S, fun _ ↦
      hc0.trans (bipolarRate_nonneg Q fun P hP ↦ (hS P hP).measure_univ.le)⟩
  rw [← EReal.coe_toENNReal hc0.le]
  refine exists_iUnion_eq_forall_le_bipolarRate_of_lt_klDiv_trim Q S hS hm fun P hP ↦ ?_
  have := hS P hP
  rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, EReal.coe_toENNReal hc0.le,
    ← klIntegral_eq_klDiv (by simp)]
  exact hc.trans_le (klInf_le_klIntegral (Set.mem_image_of_mem _ hP))

/-- The smallest relative entropy between the restrictions to a countably generated sub-σ-algebra
`m`, `klInf (Q.trim hm) ((·.trim hm) '' S)`, is at most the rate `sigmaBipolarRate Q S` along
countable covers [EVR26, Note 47, one direction of Theorem 4′]. -/
theorem klInf_trim_le_sigmaBipolarRate {m m𝓧 : MeasurableSpace 𝓧} (Q : Measure 𝓧)
    [IsProbabilityMeasure Q] {S : Set (Measure 𝓧)} (hS : ∀ P ∈ S, IsProbabilityMeasure P)
    [@CountablyGenerated 𝓧 m] (hm : m ≤ m𝓧) :
    klInf (Q.trim hm) ((fun P ↦ P.trim hm) '' S) ≤ sigmaBipolarRate Q S := by
  refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
  obtain ⟨C, hC, hCc⟩ := exists_iUnion_eq_forall_le_bipolarRate_of_lt_klInf_trim Q S hS hm hc
  exact (le_iInf hCc).trans (iInf_bipolarRate_le_sigmaBipolarRate hC.ge)

/-- **The rate along countable covers on a countably generated space** [EVR26, Note 47,
Theorem 4]. On a countably generated measurable space, for a null `S` of probability measures, the
rate `sigmaBipolarRate Q S` along countable covers of `S` is the smallest relative entropy
`klInf Q S`. -/
theorem sigmaBipolarRate_eq_klInf {m𝓧 : MeasurableSpace 𝓧} [CountablyGenerated 𝓧]
    (Q : Measure 𝓧) [IsProbabilityMeasure Q] {S : Set (Measure 𝓧)}
    (hS : ∀ P ∈ S, IsProbabilityMeasure P) :
    sigmaBipolarRate Q S = klInf Q S := by
  refine le_antisymm (sigmaBipolarRate_le_klInf Q hS) ?_
  simpa only [trim_eq_self, Set.image_id'] using klInf_trim_le_sigmaBipolarRate Q hS le_rfl

/-- **One countably generated sub-σ-algebra for countably many bipolar rates.** For countably
many nulls `S k` of finite measures and levels `t k < bipolarRate Q (S k)`, there is a countably
generated sub-σ-algebra `m` such that `t k < bipolarRate (Q.trim hm) ((·.trim hm) '' S k)` for
every `k`: the restrictions to `m` keep every one of these bipolar rates above its level. -/
theorem exists_countablyGenerated_forall_lt_bipolarRate_trim {κ : Type*} [Countable κ]
    {m𝓧 : MeasurableSpace 𝓧} (Q : Measure 𝓧) [IsFiniteMeasure Q] {S : κ → Set (Measure 𝓧)}
    (hS : ∀ k, ∀ P ∈ S k, IsFiniteMeasure P) {t : κ → EReal}
    (ht : ∀ k, t k < bipolarRate Q (S k)) :
    ∃ (m : MeasurableSpace 𝓧) (hm : m ≤ m𝓧), @CountablyGenerated 𝓧 m ∧
      ∀ k, t k < bipolarRate (Q.trim hm) ((fun P ↦ P.trim hm) '' S k) := by
  -- for each `k`, an e-variable of `n k + 1` observations with expected logarithm above
  -- `t k * (n k + 1)`
  choose n E hE hlt using fun k ↦ exists_isEVar_lt_eintegral_of_lt_bipolarRate (ht k)
  -- all of them are functions of Boolean coordinates `q` of the observations
  obtain ⟨q, hq, g, hg, hEg⟩ :=
    MeasurableSpace.exists_measurable_forall_eq_measurable_comp_piMap fun k ↦ (hE k).measurable
  let m : MeasurableSpace 𝓧 := MeasurableSpace.comap q inferInstance
  have hm : m ≤ m𝓧 := hq.comap_le
  refine ⟨m, hm, .comap q, fun k ↦ ?_⟩
  -- so they are measurable for the products of copies of `m`, the σ-algebra generated by `q`
  have hEm : Measurable[MeasurableSpace.pi (m := fun _ ↦ m)] (E k) := by
    rw [hEg k]
    exact (hg k).comp
      (Measurable.of_eval fun i ↦ (comap_measurable q).comp (measurable_pi_apply i))
  -- `E k` read through the identity of `𝓧` into `(𝓧, m)` is an e-variable of the restrictions;
  -- `fun i ↦ id (x i)` is `x` by definition, so `E k` and `hE k` are passed as they are
  have h_growth := (hE k).eintegral_log_le_maxLogGrowth_map (m𝓨 := m) Q
    (hS k) (measurable_id'' hm) hEm
  rw [mapNull_def] at h_growth
  simp_rw [trim_eq_map hm]
  refine ((EReal.lt_div_iff (by exact_mod_cast (n k).succ_pos) (EReal.natCast_ne_top _)).2
    (hlt k)).trans_le ?_
  exact (EReal.div_le_div_right_of_nonneg (Nat.cast_nonneg' _) h_growth).trans
    (maxLogGrowth_div_le_bipolarRate _ _ (Nat.succ_ne_zero _))

/-- **The rate along countable covers is attained by a countably generated sub-σ-algebra**
[EVR26, Note 47, Theorem 4′]. For a probability measure `Q` and a null `S` of probability measures
on any measurable space, there is a countably generated sub-σ-algebra `m` on which the smallest
relative entropy between the restrictions is the rate along countable covers:
`sigmaBipolarRate Q S = klInf (Q.trim hm) ((·.trim hm) '' S)`. -/
theorem exists_sigmaBipolarRate_eq_klInf_trim {m𝓧 : MeasurableSpace 𝓧} (Q : Measure 𝓧)
    [IsProbabilityMeasure Q] {S : Set (Measure 𝓧)} (hS : ∀ P ∈ S, IsProbabilityMeasure P) :
    ∃ (m : MeasurableSpace 𝓧) (hm : m ≤ m𝓧), @CountablyGenerated 𝓧 m ∧
      sigmaBipolarRate Q S = klInf (Q.trim hm) ((fun P ↦ P.trim hm) '' S) := by
  -- Step 1: for every rational `q < D`, a countable cover whose pieces have bipolar rates above `q`
  have hcover (q : {q : ℚ // ((q : ℝ) : EReal) < sigmaBipolarRate Q S}) :
      ∃ c : ℕ → Set (Measure 𝓧), ⋃ j, c j = S ∧ ∀ j, ((q : ℝ) : EReal) < bipolarRate Q (c j) := by
    obtain ⟨c, hc⟩ := lt_iSup_iff.1 (q.property.trans_eq (sigmaBipolarRate_def Q S))
    obtain ⟨hcS, hqc⟩ := lt_iSup_iff.1 hc
    exact ⟨c, hcS, fun j ↦ hqc.trans_le (iInf_le _ j)⟩
  choose c hcS hc using hcover
  -- Step 2: one countably generated sub-σ-algebra keeps all these bipolar rates
  obtain ⟨m, hm, hmc, hmq⟩ := exists_countablyGenerated_forall_lt_bipolarRate_trim Q
    (S := fun p : {q : ℚ // ((q : ℝ) : EReal) < sigmaBipolarRate Q S} × ℕ ↦ c p.1 p.2)
    (t := fun p ↦ ((p.1 : ℚ) : ℝ)) (fun p P hP ↦
      have := hS P ((hcS p.1).subset (Set.mem_iUnion_of_mem p.2 hP))
      inferInstance)
    fun p ↦ hc p.1 p.2
  refine ⟨m, hm, hmc, le_antisymm ?_ (klInf_trim_le_sigmaBipolarRate Q hS hm)⟩
  -- Step 3: the restriction of a member of the `j`-th piece is at relative entropy at least `q`
  refine le_of_forall_lt_imp_le_of_dense fun x hx ↦ ?_
  obtain ⟨q, hxq, hqD⟩ := EReal.lt_iff_exists_rat_btwn.1 hx
  refine hxq.le.trans (le_klInf_iff.2 (Set.forall_mem_image.2 fun P hP ↦ ?_))
  obtain ⟨j, hj⟩ := Set.mem_iUnion.1 ((hcS ⟨q, hqD⟩).symm.subset hP)
  have := hS P hP
  rw [klIntegral_eq_klDiv (by simp)]
  exact (hmq (⟨q, hqD⟩, j)).le.trans
    (bipolarRate_le_klDiv (m𝓧 := m) (Q.trim hm) (Set.mem_image_of_mem _ hj))

/-- **The rate along countable covers through countably generated sub-σ-algebras** [EVR26,
Note 47, Theorem 4′]. For a probability measure `Q` and a null `S` of probability measures on any
measurable space, the rate `sigmaBipolarRate Q S` along countable covers is the largest smallest
relative entropy between the restrictions to a countably generated sub-σ-algebra `m`: the supremum
of `klInf (Q.trim hm) ((·.trim hm) '' S)` over these `m`, which is attained
(`ProbabilityTheory.exists_sigmaBipolarRate_eq_klInf_trim`). -/
theorem sigmaBipolarRate_eq_iSup_klInf_trim {m𝓧 : MeasurableSpace 𝓧} (Q : Measure 𝓧)
    [IsProbabilityMeasure Q] {S : Set (Measure 𝓧)} (hS : ∀ P ∈ S, IsProbabilityMeasure P) :
    sigmaBipolarRate Q S = ⨆ (m : MeasurableSpace 𝓧) (hm : m ≤ m𝓧)
      (_ : @CountablyGenerated 𝓧 m), klInf (Q.trim hm) ((fun P ↦ P.trim hm) '' S) := by
  obtain ⟨m, hm, hmc, h⟩ := exists_sigmaBipolarRate_eq_klInf_trim Q hS
  exact le_antisymm (h.trans_le (le_iSup₂_of_le m hm (le_iSup_of_le hmc le_rfl)))
    (iSup₂_le fun m hm ↦ iSup_le fun _ ↦ klInf_trim_le_sigmaBipolarRate Q hS hm)

end ProbabilityTheory
