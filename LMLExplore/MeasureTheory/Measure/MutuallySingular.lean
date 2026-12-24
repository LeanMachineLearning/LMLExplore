/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.MutuallySingular
import LMLExplore.MeasureTheory.Constructions.Pi
import LMLExplore.MeasureTheory.Measure.AtomlessStandardBorel
import Mathlib.Data.DFinsupp.Encodable
import Mathlib.MeasureTheory.Measure.WithDensityFinite
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.UniformOn
import TauCeti.MeasureTheory.Measure.Haar.InfinitePi
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Topology.MetricSpace.PiNat

/-!
# Singular laws whose powers charge none of countably many null sets of tuples

Let `μ` be a σ-finite measure that gives mass `0` to singletons, on a standard Borel space `X`, and
let `B j` be countably many null sets of tuples of points of `X`, of any finite lengths, for the
powers of `μ`. For every null-measurable set `A` with `μ A ≠ 0`, there is a probability measure `Q`
with `Q Aᶜ = 0`, singular to `μ` and that gives mass `0` to singletons, whose powers give mass `0`
to all the sets `B j`. For instance, `μ` is the Lebesgue measure on `ℝ` and `A` is `[0, 1]`. The
sets `B j` need not be measurable.

The law `Q` is the image of a probability measure with the null sets of the restriction of `μ` to
`A` by a realization of a random map `F` of `X` to itself. The joint law of the values of `F` at any
finitely many distinct points is absolutely continuous, so by Fubini's theorem almost every
realization charges none of the `B j`; but every realization takes almost all its values in a null
set.

## Main statements

* `MeasureTheory.Measure.mutuallySingular_map_of_ae_mem`: the image of a measure by a map that takes
  almost all its values in a `ν`-null set is singular to `ν`.
* `MeasureTheory.ae_map_apply_eq_zero`, `MeasureTheory.ae_pi_map_apply_eq_zero`: a null set has mass
  `0` for almost every image of a measure by a random map with absolutely continuous laws, and
  likewise for a null set of tuples and the powers of the image.
* `MeasureTheory.exists_absolutelyContinuous_ae_mutuallySingular_map`: the random map `F`.
* `MeasureTheory.exists_mutuallySingular_forall_pi_eq_zero`: the singular law `Q`.

## Implementation notes

The random map is built on the product of the finite groups `Fin (4 ^ k)` with their uniform laws,
to which every atomless standard Borel probability space is isomorphic up to null sets. The digit
`k` of the image of a sequence `x : ℕ → Bool` is one of independent uniform variables, chosen by the
first `k` terms of `x`. So the digit `k` of the images takes at most `2 ^ k` of the `4 ^ k` values,
and the images of distinct sequences have independent uniform digits from some `k` on. The first
digits do not matter: the translates of a null set by the sequences with finitely many nonzero
terms, which are countably many, are null.

The same law `Q` could be any atomless law on a perfect null set such that no tuple of distinct
points of this set is in a `B j`. The existence of such a set is the measure form of Mycielski's
theorem. The category form is in Tau Ceti (`TauCeti.mycielski`), and it does not apply here: a null
set is not meagre in general.

The strategy (a random map with absolutely continuous joint laws and a null range, then Fubini's
theorem) is adapted from `EValuesResearch/ForLMLExplore/MeasureTheory/Measure/RandomDyadicMap.lean`
in `RemyDegenne/evalues_research` at commit `6db2ef6`, which treats the Lebesgue measure on `ℝ` with
a random series.
-/

public section

open Set Function Filter ProbabilityTheory
open scoped ENNReal

namespace MeasureTheory

/-! ### Mutual singularity and images -/

/-- The image of `μ` by a map `f` is singular to `ν` if `f` takes `μ`-almost all its values in a
`ν`-null set, measurable or not. -/
lemma Measure.mutuallySingular_map_of_ae_mem {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hf : AEMeasurable f μ) {s : Set β} (hs : ν s = 0)
    (h : ∀ᵐ x ∂μ, f x ∈ s) : μ.map f ⟂ₘ ν := by
  have hT := measurableSet_toMeasurable ν s
  refine .symm ⟨_, hT, (measure_toMeasurable s).trans hs, ?_⟩
  rw [Measure.map_apply_of_aemeasurable hf hT.compl]
  exact mem_ae_iff.1 (h.mono fun x hx ↦ subset_toMeasurable ν s hx)

/-! ### Null sets and random maps -/

section RandomMap

variable {Ω Z X : Type*} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace X]
  {P : Measure Ω} [SFinite P] {ρ : Measure Z} {F : Ω → Z → X}

/-- Let `F` be a jointly measurable random map, whose value at `ρ`-almost every point has a law
absolutely continuous with respect to `μ`. Then a `μ`-null set `B`, measurable or not, has mass `0`
for the image of `ρ` by almost every realization of `F`. -/
theorem ae_map_apply_eq_zero [SFinite ρ] (hF : Measurable (uncurry F)) {μ : Measure X}
    (hac : ∀ᵐ z ∂ρ, P.map (fun ω ↦ F ω z) ≪ μ) {B : Set X} (hB : μ B = 0) :
    ∀ᵐ ω ∂P, ρ.map (F ω) B = 0 := by
  have hT := measurableSet_toMeasurable μ B
  have h : ∀ᵐ ω ∂P, ∀ᵐ z ∂ρ, F ω z ∈ (toMeasurable μ B)ᶜ := by
    rw [Measure.ae_ae_comm (hF hT.compl)]
    filter_upwards [hac] with z hz
    exact ae_of_ae_map hF.of_uncurry_right.aemeasurable
      (hz.ae_le (measure_eq_zero_iff_ae_notMem.1 ((measure_toMeasurable B).trans hB)))
  filter_upwards [h] with ω hω
  refine measure_mono_null (subset_toMeasurable μ B) ?_
  rw [Measure.map_apply hF.of_uncurry_left hT]
  exact measure_eq_zero_iff_ae_notMem.2 hω

/-- Let `F` be a jointly measurable random map, such that the joint law of its values at any
distinct points `z i`, for `i` in the finite type `ι`, is absolutely continuous with respect to `m`.
Let `ρ` be a finite measure that gives mass `0` to singletons. Then an `m`-null set `B` of tuples,
measurable or not, has mass `0` for the power of the image of `ρ` by almost every realization of
`F`. -/
theorem ae_pi_map_apply_eq_zero [MeasurableEq Z] [IsFiniteMeasure ρ] [NullSingletonClass ρ]
    {ι : Type*} [Fintype ι] (hF : Measurable (uncurry F)) {m : Measure (ι → X)}
    (hac : ∀ z : ι → Z, Injective z → P.map (fun ω i ↦ F ω (z i)) ≪ m)
    {B : Set (ι → X)} (hB : m B = 0) :
    ∀ᵐ ω ∂P, Measure.pi (fun _ : ι ↦ ρ.map (F ω)) B = 0 := by
  have hF' : Measurable (uncurry fun ω (z : ι → Z) i ↦ F ω (z i)) := Measurable.of_eval fun i ↦
    hF.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  filter_upwards [ae_map_apply_eq_zero hF' ((Measure.ae_injective_pi fun _ ↦ ρ).mono hac) hB]
    with ω hω
  rwa [← Measure.pi_map_pi fun _ ↦ hF.of_uncurry_left.aemeasurable]

end RandomMap

/-! ### Sequences of random digits -/

/-- The uniform law of the digit `k`, in `Fin (4 ^ k)`. -/
private noncomputable def digitLaw (k : ℕ) : Measure (Fin (4 ^ k)) := uniformOn univ

private instance (k : ℕ) : IsProbabilityMeasure (digitLaw k) := by
  rw [digitLaw]
  infer_instance

private instance (k : ℕ) : (digitLaw k).IsAddLeftInvariant := by
  rw [digitLaw, uniformOn, ProbabilityTheory.cond, Measure.restrict_univ]
  infer_instance

/-- The law of independent uniform digits `ω k n`, for `k` and `n` in `ℕ`. -/
private noncomputable def digitsLaw : Measure (∀ k, ℕ → Fin (4 ^ k)) :=
  Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ digitLaw k

private instance : IsProbabilityMeasure digitsLaw := by
  rw [digitsLaw]
  infer_instance

/-- The sequence of digits chosen among the `ω k n` by the sequence `x`: the digit `k` is `ω k n`,
where `n` codes the first `k` terms of `x`. -/
private noncomputable def randomDigits (ω : ∀ k, ℕ → Fin (4 ^ k)) (x : ℕ → Bool) (k : ℕ) :
    Fin (4 ^ k) :=
  ω k (Encodable.encode fun i : Fin k ↦ x i)

private lemma measurable_uncurry_randomDigits : Measurable (uncurry randomDigits) := by
  refine Measurable.of_eval fun k ↦ ?_
  have hω : Measurable fun q : (∀ k, ℕ → Fin (4 ^ k)) × ℕ ↦ q.1 k q.2 :=
    measurable_from_prod_countable_left fun n ↦
      (measurable_pi_apply n).comp (measurable_pi_apply k)
  have hx : Measurable fun x : ℕ → Bool ↦ Encodable.encode fun i : Fin k ↦ x i :=
    (measurable_of_countable Encodable.encode).comp (by fun_prop)
  exact hω.comp (measurable_fst.prodMk (hx.comp measurable_snd))

/-- The sequences of digits chosen by all the `x : ℕ → Bool` are a null set. -/
private lemma infinitePi_range_randomDigits (ω : ∀ k, ℕ → Fin (4 ^ k)) :
    Measure.infinitePi digitLaw (range (randomDigits ω)) = 0 := by
  -- the digit `k` takes at most `2 ^ k` of the `4 ^ k` values
  have hle (k : ℕ) : Measure.infinitePi digitLaw (range (randomDigits ω)) ≤ (2 / 4) ^ k := by
    let S : Set (Fin (4 ^ k)) := ⋃ w : Fin k → Bool, {ω k (Encodable.encode w)}
    calc Measure.infinitePi digitLaw (range (randomDigits ω))
        ≤ Measure.infinitePi digitLaw (eval k ⁻¹' S) :=
          measure_mono <| range_subset_iff.2 fun x ↦ mem_iUnion.2 ⟨fun i ↦ x i, rfl⟩
      _ = digitLaw k S :=
          (measurePreserving_eval_infinitePi digitLaw k).measure_preimage
            MeasurableSet.of_discrete.nullMeasurableSet
      _ ≤ ∑ w : Fin k → Bool, digitLaw k {ω k (Encodable.encode w)} :=
          measure_iUnion_fintype_le _ _
      _ = (2 / 4) ^ k := by
          simp [digitLaw, uniformOn_univ, div_eq_mul_inv, mul_pow, ENNReal.inv_pow]
  have h : (2 / 4 : ℝ≥0∞) < 1 := ENNReal.div_lt_of_lt_mul' (by norm_num)
  exact nonpos_iff_eq_zero.1 <|
    ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one h) hle

/-- If, for every `k`, the digits `k` of finitely many sequences are distinct members of the family
`ω k`, these sequences are independent and have independent uniform digits. -/
private lemma map_digitsLaw_eq_pi {ι : Type*} [Fintype ι] {c : ι → ℕ → ℕ}
    (hc : ∀ k, Injective fun i ↦ c i k) :
    digitsLaw.map (fun ω i k ↦ ω k (c i k)) =
      Measure.pi fun _ : ι ↦ Measure.infinitePi digitLaw := by
  have hc' : Injective fun p : (_ : ι) × ℕ ↦ (⟨p.2, c p.1 p.2⟩ : (_ : ℕ) × ℕ) := by
    rintro ⟨i, k⟩ ⟨j, l⟩ h
    obtain ⟨rfl, h⟩ : k = l ∧ c i k = c j l := by simpa using h
    rw [hc k h]
  -- in the two steps closed by `rfl`, `piCurry` sends `y` to `fun a b ↦ y ⟨a, b⟩` by definition
  calc digitsLaw.map (fun ω i k ↦ ω k (c i k))
      = (Measure.infinitePi fun p : (_ : ℕ) × ℕ ↦ digitLaw p.1).map
          fun y i k ↦ y ⟨k, c i k⟩ := by
        rw [digitsLaw, ← Measure.infinitePi_map_piCurry fun k (_ : ℕ) ↦ digitLaw k,
          Measure.map_map (by fun_prop) (by fun_prop)]
        rfl
    _ = (Measure.infinitePi fun p : (_ : ι) × ℕ ↦ digitLaw p.2).map
          (MeasurableEquiv.piCurry fun _ k ↦ Fin (4 ^ k)) := by
        rw [← Measure.map_infinitePi_infinitePi_of_inj
            (P := fun p : (_ : ℕ) × ℕ ↦ digitLaw p.1) hc',
          Measure.map_map (by fun_prop) (by fun_prop)]
        rfl
    _ = Measure.pi fun _ : ι ↦ Measure.infinitePi digitLaw := by
        rw [Measure.infinitePi_map_piCurry fun (_ : ι) k ↦ digitLaw k, Measure.infinitePi_eq_pi]

/-- The joint law of the sequences of digits chosen by finitely many distinct sequences is
absolutely continuous with respect to the law of independent uniform digits. -/
private lemma map_randomDigits_absolutelyContinuous {ι : Type*} [Fintype ι] {x : ι → ℕ → Bool}
    (hx : Injective x) :
    digitsLaw.map (fun ω i ↦ randomDigits ω (x i)) ≪
      Measure.pi fun _ : ι ↦ Measure.infinitePi digitLaw := by
  obtain ⟨m, hm⟩ := eventually_atTop.1 (PiNat.eventually_injective_res hx)
  -- `Y` has the digits of the `randomDigits ω (x i)` from `m` on, and others before `m`, so that
  -- all its digits are distinct members of the family `ω`
  let c : ι → ℕ → ℕ := fun i k ↦
    if k < m then Fintype.equivFin ι i else Encodable.encode fun l : Fin k ↦ x i l
  let Y : (∀ k, ℕ → Fin (4 ^ k)) → ι → ∀ k, Fin (4 ^ k) := fun ω i k ↦ ω k (c i k)
  have hc (k : ℕ) : Injective fun i ↦ c i k := by
    intro i j h
    by_cases hk : k < m
    · simpa [c, hk, Fin.val_inj] using h
    · simp only [c, hk, ite_false, Encodable.encode_inj] at h
      exact hm k (not_lt.1 hk) (PiNat.res_eq_res.2 fun l hl ↦ congrFun h ⟨l, hl⟩)
  refine .mk fun S hS hS0 ↦ ?_
  -- almost surely, no translate of `Y` by a sequence with finitely many nonzero terms is in `S`
  have hS' : ∀ᵐ y ∂digitsLaw.map Y, ∀ g : ι → Π₀ k, Fin (4 ^ k), (fun i k ↦ g i k) + y ∉ S := by
    rw [map_digitsLaw_eq_pi hc]
    exact ae_all_iff.2 fun g ↦ measure_eq_zero_iff_ae_notMem.1 <|
      (measure_preimage_add _ (fun i k ↦ g i k) S).trans hS0
  rw [Measure.map_apply (Measurable.of_eval fun i ↦
    measurable_uncurry_randomDigits.of_uncurry_right) hS, measure_eq_zero_iff_ae_notMem]
  filter_upwards [ae_of_ae_map (by fun_prop) hS'] with ω hω hωS
  refine hω (fun i ↦ DFinsupp.mk (Finset.range m) fun k ↦ randomDigits ω (x i) k - Y ω i k) ?_
  convert mem_preimage.1 hωS using 1
  funext i k
  by_cases hk : k < m
  · simp [hk]
  · have h : Y ω i k = randomDigits ω (x i) k := congrArg (ω k) (ite_eq_right hk)
    simp [hk, h]

/-! ### The singular law -/

/-- **A random map with absolutely continuous joint laws and singular images.** Let `μ` be a
probability measure that gives mass `0` to singletons, on a standard Borel space `X`. There is a
jointly measurable random map `F` of `X` to itself, such that for any finitely many distinct points
`x i` the joint law of the values of `F` at the `x i` is absolutely continuous with respect to the
power of `μ`, while the image of `μ` by almost every realization of `F` is singular to `μ`. -/
theorem exists_absolutelyContinuous_ae_mutuallySingular_map {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (F : Ω → X → X),
      IsProbabilityMeasure P ∧ Measurable (uncurry F) ∧
      (∀ (ι : Type*) [Fintype ι] (x : ι → X), Injective x →
        P.map (fun ω i ↦ F ω (x i)) ≪ Measure.pi fun _ : ι ↦ μ) ∧
      ∀ᵐ ω ∂P, μ.map (F ω) ⟂ₘ μ := by
  let ν := Measure.infinitePi digitLaw
  have : NullSingletonClass ν := ⟨fun y ↦ measure_mono_null
    (singleton_subset_iff.2 (mem_range.2 ⟨fun _ ↦ false, rfl⟩))
    (infinitePi_range_randomDigits fun k _ ↦ y k)⟩
  -- an isomorphism of `ν` and `μ` up to null sets, with inverse `ψ`
  obtain ⟨φ, ψ, hφ, hψ, hψφ⟩ : ∃ φ ψ, MeasurePreserving φ ν μ ∧ MeasurePreserving ψ μ ν ∧
      ∀ᵐ y ∂ν, ψ (φ y) = y :=
    let ⟨e⟩ := ν.nonempty_mod0MeasureIso μ
    ⟨e.toFun, e.invFun, e.measurePreserving, e.measurePreserving_invFun, e.left_inv_ae⟩
  obtain ⟨b, hb, hb'⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated X
  have hR : Measurable (uncurry fun ω x ↦ randomDigits ω (b x)) :=
    measurable_uncurry_randomDigits.comp (measurable_fst.prodMk (hb.comp measurable_snd))
  refine ⟨_, _, digitsLaw, fun ω x ↦ φ (randomDigits ω (b x)), inferInstance,
    hφ.measurable.comp hR, fun ι _ x hx ↦ ?_, ?_⟩
  · have hφ' := measurePreserving_pi _ _ fun _ : ι ↦ hφ
    have h := (map_randomDigits_absolutelyContinuous (x := fun i ↦ b (x i)) (hb'.comp hx)).map
      hφ'.measurable
    rwa [hφ'.map_eq, Measure.map_map hφ'.measurable
      (Measurable.of_eval fun i ↦ hR.of_uncurry_right)] at h
  · have hac (x : X) : digitsLaw.map (fun ω ↦ randomDigits ω (b x)) ≪ ν := by
      have h := (map_randomDigits_absolutelyContinuous (x := fun _ : Unit ↦ b x)
        (injective_of_subsingleton _)).map (measurable_pi_apply ())
      rwa [(measurePreserving_eval _ ()).map_eq, Measure.map_map (by fun_prop)
        (Measurable.of_eval fun _ ↦ hR.of_uncurry_right)] at h
    filter_upwards [ae_map_apply_eq_zero hR (ae_of_all μ hac) (ae_iff.1 hψφ)] with ω hω
    have hRω : Measurable fun x ↦ randomDigits ω (b x) := hR.of_uncurry_left
    have hψφR : ∀ᵐ x ∂μ, ψ (φ (randomDigits ω (b x))) = randomDigits ω (b x) :=
      ae_of_ae_map hRω.aemeasurable (ae_iff.2 hω)
    -- the values are in the preimage by `ψ` of the null set of the sequences `randomDigits ω x`
    exact Measure.mutuallySingular_map_of_ae_mem (hφ.measurable.comp hRω).aemeasurable
      (hψ.quasiMeasurePreserving.preimage_null (infinitePi_range_randomDigits ω))
      (hψφR.mono fun x hx ↦ mem_preimage.2 ⟨b x, hx.symm⟩)

/-- **A singular law whose powers charge none of countably many null sets of tuples.** Let `μ` be a
σ-finite measure that gives mass `0` to singletons, on a standard Borel space, and let `B j` be
countably many null sets of tuples for the powers of `μ`, of finite lengths, measurable or not. For
every null-measurable set `A` with `μ A ≠ 0`, there is a probability measure `Q` with `Q Aᶜ = 0`,
singular to `μ` and that gives mass `0` to singletons, whose powers give mass `0` to every `B j`.

For the Lebesgue measure on `ℝ` and `A = [0, 1]`, this is a singular law on `[0, 1]` whose powers
charge none of countably many Lebesgue-null sets of tuples of real numbers. -/
theorem exists_mutuallySingular_forall_pi_eq_zero {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {μ : Measure X} [SigmaFinite μ] [NullSingletonClass μ] {A : Set X}
    (hA : NullMeasurableSet A μ) (hA0 : μ A ≠ 0) {J : Type*} [Countable J] {ι : J → Type*}
    [∀ j, Fintype (ι j)] {B : ∀ j, Set (ι j → X)}
    (hB : ∀ j, Measure.pi (fun _ : ι j ↦ μ) (B j) = 0) :
    ∃ Q : Measure X, IsProbabilityMeasure Q ∧ NullSingletonClass Q ∧ Q ⟂ₘ μ ∧ Q Aᶜ = 0 ∧
      ∀ j, Measure.pi (fun _ : ι j ↦ Q) (B j) = 0 := by
  -- a probability measure `ν` with the null sets of the restriction of `μ` to `A`
  have : NeZero (μ.restrict A) := ⟨by simpa using hA0⟩
  let ν := (μ.restrict A).toFinite
  have hν : ν ≪ μ :=
    (toFinite_absolutelyContinuous _).trans Measure.restrict_le_self.absolutelyContinuous
  have : NullSingletonClass ν := ⟨fun x ↦ hν (measure_singleton x)⟩
  have hνA : ν Aᶜ = 0 := toFinite_absolutelyContinuous _ (ae_restrict_mem₀ hA)
  obtain ⟨Ω, _, P, F, _, hF, hac, hsing⟩ := exists_absolutelyContinuous_ae_mutuallySingular_map ν
  -- almost every image of `ν` charges neither the `B j`, nor `Aᶜ`, nor the pairs of equal points
  have hBF := ae_all_iff.2 fun j ↦ ae_pi_map_apply_eq_zero (ρ := ν) hF (hac (ι j))
    (Measure.AbsolutelyContinuous.pi (fun _ ↦ hν) (hB j))
  have hAF := ae_pi_map_apply_eq_zero (ρ := ν) hF (hac PUnit) (B := univ.pi fun _ ↦ Aᶜ)
    (by simpa [-pi_univ] using hνA)
  have hinj := ae_pi_map_apply_eq_zero (ρ := ν) hF (hac (ULift Bool))
    (Measure.ae_injective_pi fun _ ↦ ν)
  obtain ⟨ω, hBω, hAω, hinjω, hω⟩ := (hBF.and (hAF.and (hinj.and hsing))).exists
  have hQA : ν.map (F ω) Aᶜ = 0 := by simpa using hAω
  refine ⟨ν.map (F ω), inferInstance, ⟨fun x ↦ ?_⟩, ?_, hQA, hBω⟩
  · have h : (univ.pi fun _ : ULift Bool ↦ {x}) ⊆ {y | Injective y}ᶜ := fun y hy hyi ↦ by
      simpa using @hyi ⟨true⟩ ⟨false⟩ ((hy _ trivial).trans (hy _ trivial).symm)
    simpa using measure_mono_null h hinjω
  · rw [← Measure.restrict_add_restrict_compl₀ hA]
    refine (hω.mono_ac .rfl (absolutelyContinuous_toFinite _)).add_right ?_
    exact .mk (s := Aᶜ) (t := A) hQA (by simp [Measure.restrict_apply₀' hA.compl]) (by simp)

end MeasureTheory
