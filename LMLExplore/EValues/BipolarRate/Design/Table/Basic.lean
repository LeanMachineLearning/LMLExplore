/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Probability.ProductMeasure.Table
import LMLExplore.MeasureTheory.Constructions.Pi
import LMLExplore.Probability.ProductMeasure
import Mathlib.Probability.Independence.InfinitePi

/-!
# The laws of the tables of a design

Finitely many sources `a : α` produce observations in a common measurable space `𝓧`, and an
instance is a family `μ : α → Measure 𝓧` of measures, one for each source. A design `n : α → ℕ`
observes the source `a` exactly `n a` times. Its observations form a table indexed by the entries
`⟨a, i⟩` with `i < n a`, a point of `(Σ a, Fin (n a)) → 𝓧`, whose law under the instance `μ` is the
product `designLaw μ n`.

For any measures of the sources, the law of the table is monotone in the instance, a finite factor
`c` for every source gives the factor `c ^ (∑ a, n a)`, and the permutations of the observations of
each source preserve the law. For σ-finite measures, it is the only measure with the given masses of
the boxes, and the laws of one entry and of two entries are the measures of their sources, times the
masses of the other entries.

An infinite table `x : ℕ → α → 𝓧` contains the tables of all designs. For probability measures, the
blocks of a design `r` read in one infinite table at distinct entries are independent, with the law
`designLaw μ r`. The first `m` blocks form the table of the design `m • r`, so `m` independent
tables of `r` have the law of the table of `m • r`.

## Main definitions

* `ProbabilityTheory.designLaw μ n`: the law of the table of the design `n` under the instance
  `μ`, the product of `n a` copies of `μ a` for every source `a`.
* `ProbabilityTheory.designEntryEquiv n`: an enumeration of the `∑ a, n a` entries of the table of
  the design `n`.
* `ProbabilityTheory.designBlockEquiv r m`: `m` tables of the design `r`, as one table of the
  design `m • r`.

## Main statements

* `ProbabilityTheory.designLaw_univ_pi` and `ProbabilityTheory.designLaw_eq`: the masses of the
  boxes, which characterize the law of the table.
* `ProbabilityTheory.designLaw_mono`: the law of the table is monotone in the instance.
* `ProbabilityTheory.designLaw_smul`: finite factors `c a` of the measures of the sources give the
  factor `∏ a, c a ^ n a`; `ProbabilityTheory.designLaw_const_smul` is the case of one factor `c`,
  which gives `c ^ (∑ a, n a)`.
* `ProbabilityTheory.measurePreserving_designLaw_perm`: the invariance under the permutations of the
  observations of each source.
* `ProbabilityTheory.map_designLaw_eval` and `ProbabilityTheory.map_designLaw_eval_prod`: the laws
  of one entry and of two entries; `ProbabilityTheory.measurePreserving_designLaw_eval` and
  `ProbabilityTheory.measurePreserving_designLaw_eval_prod` are the cases of probability measures.
* `ProbabilityTheory.measurePreserving_designLaw_row`: the row of a source `a` in the table of a
  design `n` has the law of `n a` independent observations of `μ a`.
* `ProbabilityTheory.map_infinitePi_designLaw_of_inj`: tables of a design read at distinct entries
  of one infinite table are independent, with law `designLaw μ r`;
  `ProbabilityTheory.map_blocksOfArray` is the case of the consecutive blocks.
* `ProbabilityTheory.measurePreserving_designBlockEquiv`: `m` independent tables of the design `r`
  have the law of the table of the design `m • r`.

## Implementation notes

The measures of the sources are arbitrary where the statement holds for them. The uniqueness of the
measure with given masses of the boxes needs σ-finite measures: for the Lebesgue measure and the
counting measure of `ℝ`, several measures on `ℝ × ℝ` have the masses of the boxes. The factor `c` of
`ProbabilityTheory.designLaw_const_smul` cannot be `∞`: with two observations of the Lebesgue
measure, the multiple by `∞` of the law of the table gives mass `0` to the diagonal, which has
infinite mass for the product of the multiples. The infinite table needs probability measures, as
`MeasureTheory.Measure.infinitePi` does.

The definitions of the table and of its blocks are adapted from the draft
`notes/lean-wip/SeveralArmsAux.lean` of the paper project `RemyDegenne/evalues_research`. The laws
of the table are adapted from
`EValuesResearch/ForLMLExplore/EValues/BipolarRate/Design/Table.lean`, and the blocks of the
infinite table from `EValuesResearch/ForLMLExplore/EValues/BipolarRate/Design/BlockSeq.lean`, in
`RemyDegenne/evalues_research` at commit `6db2ef6`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

variable {α 𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧}

section Table

variable [Fintype α] {μ ν : α → Measure 𝓧} {n n' : α → ℕ}

/-! ### The table of a design -/

/-- The law of the table of the design `n` under the instance `μ`: the source `a` is observed
`n a` times, and the observations are independent, those of the source `a` with law `μ a`. The
table is indexed by the entries `⟨a, i⟩` with `i < n a`. -/
noncomputable def designLaw (μ : α → Measure 𝓧) (n : α → ℕ) :
    Measure ((Σ a, Fin (n a)) → 𝓧) :=
  Measure.pi fun p ↦ μ p.1

lemma designLaw_def (μ : α → Measure 𝓧) (n : α → ℕ) :
    designLaw μ n = Measure.pi fun p : Σ a, Fin (n a) ↦ μ p.1 :=
  (rfl)

instance [∀ a, IsProbabilityMeasure (μ a)] : IsProbabilityMeasure (designLaw μ n) := by
  rw [designLaw_def]
  infer_instance

instance [∀ a, IsFiniteMeasure (μ a)] : IsFiniteMeasure (designLaw μ n) := by
  rw [designLaw_def]
  infer_instance

instance [∀ a, SigmaFinite (μ a)] : SigmaFinite (designLaw μ n) := by
  rw [designLaw_def]
  infer_instance

/-- An enumeration of the entries of the table of the design `n`: the entry `p` is the
`designEntryEquiv n p`-th of the `∑ a, n a` entries. -/
noncomputable def designEntryEquiv (n : α → ℕ) : (Σ a, Fin (n a)) ≃ Fin (∑ a, n a) :=
  Fintype.equivFinOfCardEq (by simp)

/-- The mass of a box under the law of the table of a design. -/
@[simp]
lemma designLaw_univ_pi (μ : α → Measure 𝓧) [∀ a, SigmaFinite (μ a)]
    (s : (Σ a, Fin (n a)) → Set 𝓧) : designLaw μ n (Set.univ.pi s) = ∏ p, μ p.1 (s p) := by
  rw [designLaw_def, Measure.pi_pi]

/-- **The masses of the boxes characterize the law of a table.** For σ-finite measures of the
sources, `designLaw μ n` is the only measure that gives to every measurable box the product of the
masses of its sides. -/
lemma designLaw_eq [∀ a, SigmaFinite (μ a)] {T : Measure ((Σ a, Fin (n a)) → 𝓧)}
    (h : ∀ s : (Σ a, Fin (n a)) → Set 𝓧, (∀ p, MeasurableSet (s p)) →
      T (Set.univ.pi s) = ∏ p, μ p.1 (s p)) :
    designLaw μ n = T := by
  rw [designLaw_def]
  exact Measure.pi_eq h

/-- The table of a design under an instance of measures of mass at most `1` has mass at most
`1`. -/
lemma designLaw_univ_le_one (hν : ∀ a, ν a Set.univ ≤ 1) (n : α → ℕ) :
    designLaw ν n Set.univ ≤ 1 := by
  have (a : α) : IsFiniteMeasure (ν a) := ⟨(hν a).trans_lt ENNReal.one_lt_top⟩
  rw [designLaw_def, Measure.pi_univ]
  exact Finset.prod_le_one fun p _ ↦ hν p.1

/-- The table of the empty design is a point mass. -/
lemma designLaw_zero (ν : α → Measure 𝓧) :
    designLaw ν 0 = Measure.dirac fun p : Σ a, Fin ((0 : α → ℕ) a) ↦ p.2.elim0 := by
  have : IsEmpty (Σ a, Fin ((0 : α → ℕ) a)) := ⟨fun p ↦ p.2.elim0⟩
  rw [designLaw_def]
  exact Measure.pi_of_empty _ _

/-! ### Monotonicity, scaling and permutations -/

/-- The law of the table of a design is monotone in the instance. -/
@[gcongr]
lemma designLaw_mono (h : ∀ a, μ a ≤ ν a) : designLaw μ n ≤ designLaw ν n := by
  rw [designLaw_def, designLaw_def]
  exact Measure.pi_mono fun p ↦ h p.1

/-- Finite factors `c a` of the measures of the sources give the factor `∏ a, c a ^ n a` of the law
of the table of the design `n`. -/
lemma designLaw_smul {c : α → ℝ≥0∞} (hc : ∀ a, c a ≠ ∞) (μ : α → Measure 𝓧) (n : α → ℕ) :
    designLaw (fun a ↦ c a • μ a) n = (∏ a, c a ^ n a) • designLaw μ n := by
  rw [designLaw_def, designLaw_def, Measure.pi_smul fun p : Σ a, Fin (n a) ↦ hc p.1,
    Fintype.prod_sigma]
  simp

/-- A finite factor `c` of the measures of all the sources gives the factor `c ^ (∑ a, n a)` of the
law of the table of the design `n`. -/
lemma designLaw_const_smul {c : ℝ≥0∞} (hc : c ≠ ∞) (μ : α → Measure 𝓧) (n : α → ℕ) :
    designLaw (fun a ↦ c • μ a) n = c ^ (∑ a, n a) • designLaw μ n := by
  rw [designLaw_smul (fun _ ↦ hc), Finset.prod_pow_eq_pow_sum]

/-- **The observations of a source are exchangeable.** The law of the table of a design is invariant
under the permutations of the observations of each source. -/
lemma measurePreserving_designLaw_perm (μ : α → Measure 𝓧) (σ : ∀ a, Equiv.Perm (Fin (n a))) :
    MeasurePreserving (fun (y : (Σ a, Fin (n a)) → 𝓧) p ↦ y ⟨p.1, σ p.1 p.2⟩)
      (designLaw μ n) (designLaw μ n) := by
  rw [designLaw_def]
  exact measurePreserving_pi_comp_equiv (fun p : Σ a, Fin (n a) ↦ μ p.1) (Equiv.sigmaCongrRight σ)

/-! ### The laws of the entries, of the rows and of the smaller tables -/

/-- **The law of one entry of a table** is the measure of its source, times the masses of the other
entries. -/
lemma map_designLaw_eval [DecidableEq α] (μ : α → Measure 𝓧) [∀ a, SigmaFinite (μ a)]
    (p : Σ a, Fin (n a)) :
    (designLaw μ n).map (fun y ↦ y p) = (∏ q ∈ Finset.univ.erase p, μ q.1 Set.univ) • μ p.1 := by
  rw [designLaw_def]
  exact Measure.pi_map_eval (fun q : Σ a, Fin (n a) ↦ μ q.1) p

/-- **The law of two entries of a table** is the product of the measures of their sources, times the
masses of the other entries. -/
lemma map_designLaw_eval_prod [DecidableEq α] (μ : α → Measure 𝓧) [∀ a, SigmaFinite (μ a)]
    {p q : Σ a, Fin (n a)} (hpq : p ≠ q) :
    (designLaw μ n).map (fun y ↦ (y p, y q)) =
      (∏ i ∈ (Finset.univ.erase p).erase q, μ i.1 Set.univ) • (μ p.1).prod (μ q.1) := by
  rw [designLaw_def]
  exact Measure.pi_map_eval_prod (fun i : Σ a, Fin (n a) ↦ μ i.1) hpq

/-- For probability measures, the entry `p` of a table has the law of its source. -/
lemma measurePreserving_designLaw_eval (μ : α → Measure 𝓧) [∀ a, IsProbabilityMeasure (μ a)]
    (p : Σ a, Fin (n a)) :
    MeasurePreserving (fun y : (Σ a, Fin (n a)) → 𝓧 ↦ y p) (designLaw μ n) (μ p.1) := by
  classical
  exact ⟨by fun_prop, by simp [map_designLaw_eval]⟩

/-- For probability measures, two entries of a table are independent, each with the law of its
source. -/
lemma measurePreserving_designLaw_eval_prod (μ : α → Measure 𝓧) [∀ a, IsProbabilityMeasure (μ a)]
    {p q : Σ a, Fin (n a)} (hpq : p ≠ q) :
    MeasurePreserving (fun y : (Σ a, Fin (n a)) → 𝓧 ↦ (y p, y q)) (designLaw μ n)
      ((μ p.1).prod (μ q.1)) := by
  classical
  exact ⟨by fun_prop, by simp [map_designLaw_eval_prod μ hpq]⟩

/-- The first `n a` observations of each source `a`, read in the table of a larger design `n'`,
form the table of the design `n`. -/
lemma map_designLaw_comp_sigmaMap [∀ a, IsProbabilityMeasure (ν a)] (h : n ≤ n') :
    (designLaw ν n').map (fun y : (Σ a, Fin (n' a)) → 𝓧 ↦
        y ∘ Sigma.map id fun a : α ↦ (Fin.castLE (h a) : Fin (n a) → Fin (n' a))) =
      designLaw ν n := by
  rw [designLaw_def, designLaw_def, ← Measure.infinitePi_eq_pi, ← Measure.infinitePi_eq_pi]
  exact Measure.map_infinitePi_infinitePi_of_inj
    (Function.injective_id.sigma_map fun a ↦ Fin.castLE_injective (h a))

/-- The row of the source `a` of the table of a design `n` has the law of `n a` independent
observations of `μ a`. -/
lemma measurePreserving_designLaw_row (μ : α → Measure 𝓧)
    [∀ a, IsProbabilityMeasure (μ a)] (n : α → ℕ) (a : α) :
    MeasurePreserving (fun y : (Σ a, Fin (n a)) → 𝓧 ↦ fun i : Fin (n a) ↦ y ⟨a, i⟩)
      (designLaw μ n) (Measure.pi fun _ : Fin (n a) ↦ μ a) := by
  refine ⟨by fun_prop, ?_⟩
  rw [designLaw_def, ← Measure.infinitePi_eq_pi, ← Measure.infinitePi_eq_pi]
  exact Measure.map_infinitePi_infinitePi_of_inj sigma_mk_injective

end Table

/-! ### Blocks of observations -/

/-- The entries of `m` tables of the design `r` are the entries of the table of the design
`m • r`: the entry `⟨a, i⟩` of the table number `k` is the entry `⟨a, finProdFinEquiv (k, i)⟩`.
-/
def designBlockIndexEquiv (r : α → ℕ) (m : ℕ) :
    Fin m × (Σ a, Fin (r a)) ≃ Σ a, Fin ((m • r) a) :=
  (Equiv.prodComm _ _).trans ((Equiv.sigmaProdDistrib _ _).trans
    (Equiv.sigmaCongrRight fun _ ↦ (Equiv.prodComm _ _).trans finProdFinEquiv))

/-- The entry `p` of the table number `k` is the entry `⟨p.1, finProdFinEquiv (k, p.2)⟩`. -/
@[simp]
lemma designBlockIndexEquiv_apply (r : α → ℕ) (m : ℕ) (k : Fin m) (p : Σ a, Fin (r a)) :
    designBlockIndexEquiv r m (k, p) = ⟨p.1, finProdFinEquiv (k, p.2)⟩ :=
  (rfl)

/-- The entry `q` of the table of `m • r` is an entry of the table number
`(finProdFinEquiv.symm q.2).1`. -/
@[simp]
lemma designBlockIndexEquiv_symm_apply (r : α → ℕ) (m : ℕ) (q : Σ a, Fin ((m • r) a)) :
    (designBlockIndexEquiv r m).symm q =
      ((finProdFinEquiv.symm q.2).1, ⟨q.1, (finProdFinEquiv.symm q.2).2⟩) :=
  (rfl)

/-- `m` tables of the design `r`, as one table of the design `m • r`, through
`designBlockIndexEquiv`. -/
def designBlockEquiv (r : α → ℕ) (m : ℕ) :
    (Fin m → (Σ a, Fin (r a)) → 𝓧) ≃ᵐ ((Σ a, Fin ((m • r) a)) → 𝓧) :=
  (MeasurableEquiv.curry (Fin m) (Σ a, Fin (r a)) 𝓧).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ ↦ 𝓧) (designBlockIndexEquiv r m))

/-- The entry `q` of the table of `m • r` built from `m` tables `x` of `r`. -/
@[simp]
lemma designBlockEquiv_apply (r : α → ℕ) (m : ℕ) (x : Fin m → (Σ a, Fin (r a)) → 𝓧)
    (q : Σ a, Fin ((m • r) a)) :
    designBlockEquiv (m𝓧 := m𝓧) r m x q =
      x (finProdFinEquiv.symm q.2).1 ⟨q.1, (finProdFinEquiv.symm q.2).2⟩ := by
  rw [designBlockEquiv, MeasurableEquiv.trans_apply, MeasurableEquiv.coe_piCongrLeft,
    Equiv.piCongrLeft_apply_eq_cast, cast_eq, designBlockIndexEquiv_symm_apply,
    MeasurableEquiv.coe_curry_symm, Function.uncurry_apply_pair]

/-- The entry `p` of the table number `k` read in a table `y` of `m • r`. -/
@[simp]
lemma designBlockEquiv_symm_apply (r : α → ℕ) (m : ℕ) (y : (Σ a, Fin ((m • r) a)) → 𝓧)
    (k : Fin m) (p : Σ a, Fin (r a)) :
    (designBlockEquiv (m𝓧 := m𝓧) r m).symm y k p = y ⟨p.1, finProdFinEquiv (k, p.2)⟩ :=
  (rfl)

/-- The first `m` blocks of the design `r` in an infinite table form the table of the design
`m • r`. -/
lemma initSeg_blocksOfArray (r : α → ℕ) (m : ℕ) (x : ℕ → α → 𝓧) :
    initSeg m (blocksOfArray r x) = (designBlockEquiv r m).symm (tableOfArray (m • r) x) := by
  ext k p
  -- the observation `p` of the block `k` has the number `k * r p.1 + p.2` of its source
  have h : (k * r p.1 + p.2 : ℕ) = finProdFinEquiv (k, p.2) := by
    rw [finProdFinEquiv_apply_val]
    ring
  simp [h]

variable [Fintype α]

/-- **Tables read in one infinite table.** Let an infinite table have independent entries, those of
the source `a` with law `μ a`. The tables of the design `r` whose entry `p` in the table `k` is the
observation number `g k p` of the source `p.1` are independent, with law `designLaw μ r`, if they
have no common observation. -/
theorem map_infinitePi_designLaw_of_inj (μ : α → Measure 𝓧) [∀ a, IsProbabilityMeasure (μ a)]
    {κ : Type*} {r : α → ℕ} {g : κ → (Σ a, Fin (r a)) → ℕ}
    (hg : Function.Injective fun q : κ × (Σ a, Fin (r a)) ↦ (g q.1 q.2, q.2.1)) :
    (Measure.infinitePi fun _ : ℕ ↦ Measure.infinitePi μ).map (fun x k p ↦ x (g k p) p.1) =
      Measure.infinitePi fun _ : κ ↦ designLaw μ r := by
  simp only [designLaw_def, ← Measure.infinitePi_eq_pi]
  exact Measure.map_infinitePi_infinitePi_table_rows_of_inj (fun _ : ℕ ↦ μ)
    (g := fun k p ↦ (g k p, p.1)) hg

/-- **The blocks of a design in one infinite table are independent**, with law `designLaw μ r`. -/
theorem map_blocksOfArray (μ : α → Measure 𝓧) [∀ a, IsProbabilityMeasure (μ a)] (r : α → ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ Measure.infinitePi μ).map (blocksOfArray r) =
      Measure.infinitePi fun _ : ℕ ↦ designLaw μ r := by
  have h : blocksOfArray r = fun (x : ℕ → α → 𝓧) k (p : Σ a, Fin (r a)) ↦
      x (k * r p.1 + p.2) p.1 := by
    ext x k p
    rw [blocksOfArray_apply]
  rw [h]
  refine map_infinitePi_designLaw_of_inj μ (g := fun k p ↦ k * r p.1 + p.2) ?_
  rintro ⟨k, a, i⟩ ⟨l, b, j⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, rfl⟩ := h
  have : NeZero (r a) := ⟨(Fin.pos i).ne'⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj
    ((Nat.divModEquiv (r a)).symm.injective (a₁ := (k, i)) (a₂ := (l, j)) h1)
  rfl

/-- `m` independent tables of the design `r` have the law of the table of the design `m • r`. -/
theorem measurePreserving_designBlockEquiv (μ : α → Measure 𝓧) [∀ a, IsProbabilityMeasure (μ a)]
    (r : α → ℕ) (m : ℕ) :
    MeasurePreserving (designBlockEquiv (m𝓧 := m𝓧) r m)
      (Measure.pi fun _ : Fin m ↦ designLaw μ r) (designLaw μ (m • r)) := by
  -- both are read in one infinite table, as its first `m` blocks and as its table of `m • r`
  refine MeasurePreserving.symm (designBlockEquiv r m).symm
    ⟨(designBlockEquiv r m).symm.measurable, ?_⟩
  have h : (designBlockEquiv r m).symm ∘ tableOfArray (m • r) =
      initSeg m ∘ blocksOfArray (𝓧 := 𝓧) r :=
    funext fun x ↦ (initSeg_blocksOfArray r m x).symm
  rw [designLaw_def μ (m • r), ← map_tableOfArray μ (m • r),
    Measure.map_map (MeasurableEquiv.measurable _) (measurable_tableOfArray _), h,
    ← Measure.map_map (measurable_initSeg m) (measurable_blocksOfArray r), map_blocksOfArray,
    (measurePreserving_initSeg (fun _ ↦ designLaw μ r) m).map_eq]

end ProbabilityTheory
