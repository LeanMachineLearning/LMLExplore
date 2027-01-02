/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LeanMachineLearning.Online.Bandit.ArrayProbSpace
public import LMLExplore.Probability.Distributions.ExponentialFamily.Bernoulli
public import LMLExplore.Probability.Distributions.ExponentialFamily.Gaussian
public import LMLExplore.Probability.Distributions.Bernoulli
public import LMLExplore.Probability.Kernel.Basic
public import LMLExplore.Probability.Moments.SubGaussian.Bounded
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.InformationTheory.KullbackLeibler.Gaussian

/-!
# Gaussian and Bernoulli bandits

A stochastic bandit with arms `α` is a Markov kernel `ν : Kernel α ℝ`: pulling arm `a` returns a
reward with law `ν a`, and the mean of arm `a` is `(ν a)[id]`. This file defines the standard
instances [LS, Chapter 4]:

* `LMLExplore.Bandits.gaussianBandit μ σ2`: arm `a` has law `𝒩(μ a, σ2)`;
* `LMLExplore.Bandits.gaussianMeanVarBandit θ`: arm `a` has law `𝒩((θ a).1, (θ a).2)`, with a mean
  and a variance for each arm, the model of Gaussian arms with unknown variances;
* `LMLExplore.Bandits.bernoulliBandit p`: arm `a` has law `Ber((1 : ℝ), 0, p a)` on `{0, 1}`.

We compute their means and show that they satisfy the noise assumptions of the regret analyses: the
arms of `gaussianBandit μ σ2` are `σ2`-sub-Gaussian, and Bernoulli arms are integrable, bounded in
`[0, 1]` and `1 / 4`-sub-Gaussian. They take values in `{0, 1}` almost surely, as do the entries of
the Bernoulli reward tables `x ∼ streamMeasure (bernoulliBandit p)`. We also compute the relative
entropy between the arms of two Gaussian bandits with the same variance [LS, Theorem 14.1], the
quantity that enters the lower bounds, and identify it with the divergence of the exponential family
of `𝒩(0, σ2)` (`LMLExplore.Bandits.klDiv_gaussianBandit_eq_ofReal_expFamilyDiv`, its extended
divergence in `LMLExplore.Bandits.klDiv_gaussianBandit_eq_expFamilyRate`, the membership of its
arms in this family in `LMLExplore.Bandits.mgfDominatedOn_gaussianBandit`, and
`LMLExplore.Bandits.klDiv_eq_ofReal_expFamilyDiv_gaussianReal` for Gaussian arms `𝒩(μ c, v c)` with
arm-dependent variances), and the relative entropy between the arms of two Bernoulli bandits with
means in `(0, 1)` with the divergence of the exponential family of a Bernoulli law
(`LMLExplore.Bandits.klDiv_bernoulliBandit_eq_ofReal_expFamilyDiv`, and
`LMLExplore.Bandits.klDiv_bernoulliBandit_projIcc_eq_ofReal_expFamilyDiv` for bandits indexed by
real means); for bandits indexed by real means, it is at most the extended divergence of that
family at every real level (`LMLExplore.Bandits.klDiv_bernoulliBandit_projIcc_le_expFamilyRate`),
and its arms of means in `(0, 1)` are members of that family
(`LMLExplore.Bandits.bernoulliBandit_projIcc_eq_expFamily_natParam`,
`LMLExplore.Bandits.mgfDominatedOn_bernoulliBandit_projIcc`).
For the Gaussian bandit with unknown variances we compute the mean and the variance of each arm,
and identify `gaussianBandit μ σ2` with `gaussianMeanVarBandit fun a ↦ (μ a, σ2)`
(`LMLExplore.Bandits.gaussianBandit_eq_gaussianMeanVarBandit`).

The arm type only needs to be countable with measurable singletons, so that every function on it
is measurable.

## References

* [LS] T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Bandits

open scoped ENNReal NNReal ProbabilityTheory unitInterval

namespace LMLExplore.Bandits

variable {α : Type*} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]

section Gaussian

variable {μ : α → ℝ} {σ2 : ℝ≥0}

/-- The Gaussian bandit with means `μ` and variance `σ2`: arm `a` has law `𝒩(μ a, σ2)`. -/
noncomputable def gaussianBandit (μ : α → ℝ) (σ2 : ℝ≥0) : Kernel α ℝ :=
  Kernel.ofFunOfCountable fun a ↦ gaussianReal (μ a) σ2

@[simp]
lemma gaussianBandit_apply (μ : α → ℝ) (σ2 : ℝ≥0) (a : α) :
    gaussianBandit μ σ2 a = gaussianReal (μ a) σ2 :=
  (rfl)

instance (μ : α → ℝ) (σ2 : ℝ≥0) : IsMarkovKernel (gaussianBandit μ σ2) :=
  inferInstanceAs (IsMarkovKernel (Kernel.ofFunOfCountable _))

/-- The mean of arm `a` of the Gaussian bandit with means `μ` is `μ a`. -/
lemma integral_id_gaussianBandit (μ : α → ℝ) (σ2 : ℝ≥0) (a : α) :
    (gaussianBandit μ σ2 a)[id] = μ a := by
  simp

/-- The arms of the Gaussian bandit with variance `σ2` are `σ2`-sub-Gaussian. -/
lemma hasSubgaussianMGF_gaussianBandit (μ : α → ℝ) (σ2 : ℝ≥0) (a : α) :
    HasSubgaussianMGF (fun x ↦ x - (gaussianBandit μ σ2 a)[id]) σ2 (gaussianBandit μ σ2 a) := by
  rw [integral_id_gaussianBandit, gaussianBandit_apply]
  exact hasSubgaussianMGF_sub_of_hasLaw_gaussianReal HasLaw.id

/-- The relative entropy between arm `a` of two Gaussian bandits with the same nonzero variance
`σ2` is `(μ a - μ' a) ^ 2 / (2 σ2)` [LS, Theorem 14.1]. -/
lemma klDiv_gaussianBandit (μ μ' : α → ℝ) (hσ2 : σ2 ≠ 0) (a : α) :
    klDiv (gaussianBandit μ σ2 a) (gaussianBandit μ' σ2 a) =
      ENNReal.ofReal ((μ a - μ' a) ^ 2 / (2 * σ2)) := by
  rw [gaussianBandit_apply, gaussianBandit_apply, Real.klDiv_gaussianReal _ _ hσ2]

/-- The arm laws of a Gaussian bandit with variance `σ2 ≠ 0` are members of the exponential family
of `𝒩(0, σ2)`: the relative entropy between arm `a` of two Gaussian bandits is the divergence
`d(μ a, μ' a)` of the family. -/
lemma klDiv_gaussianBandit_eq_ofReal_expFamilyDiv (hσ2 : σ2 ≠ 0) (μ μ' : α → ℝ) (a : α) :
    klDiv (gaussianBandit μ σ2 a) (gaussianBandit μ' σ2 a) =
      ENNReal.ofReal ((gaussianReal 0 σ2).expFamilyDiv id (μ a) (μ' a)) := by
  rw [klDiv_gaussianBandit _ _ hσ2, expFamilyDiv_gaussianReal 0 hσ2]

/-- The relative entropy between arm `a` of two Gaussian bandits with the same variance `σ2 ≠ 0` is
the extended divergence `dbar(μ a, μ' a)` of the exponential family of `𝒩(0, σ2)`, whose means are
all the reals. -/
lemma klDiv_gaussianBandit_eq_expFamilyRate (hσ2 : σ2 ≠ 0) (μ μ' : α → ℝ) (a : α) :
    klDiv (gaussianBandit μ σ2 a) (gaussianBandit μ' σ2 a) =
      (gaussianReal 0 σ2).expFamilyRate id (μ a) (μ' a) := by
  rw [klDiv_gaussianBandit_eq_ofReal_expFamilyDiv hσ2, Measure.expFamilyRate_eq_ofReal_expFamilyDiv
    (mem_expFamilyMeans_gaussianReal 0 hσ2 _) (mem_expFamilyMeans_gaussianReal 0 hσ2 _)]

/-- The arm `a` of a Gaussian bandit with variance `σ2 ≠ 0` is dominated, in moment generating
function and on every parameter, by the member of mean `μ a` of the exponential family of
`𝒩(0, σ2)` with the identity statistic: both have the law `𝒩(μ a, σ2)`. -/
lemma mgfDominatedOn_gaussianBandit (hσ2 : σ2 ≠ 0) (μ : α → ℝ) (a : α) :
    MGFDominatedOn id (gaussianBandit μ σ2 a) id
      ((gaussianReal 0 σ2).expFamily id ((gaussianReal 0 σ2).natParam id (μ a))) Set.univ := by
  rw [expFamily_natParam_gaussianReal 0 hσ2, gaussianBandit_apply]
  exact (IdentDistrib.refl aemeasurable_id).mgfDominatedOn

/-- For Gaussian arms with variances `v c ≠ 0`, the arm `c` has the divergence of the exponential
family of `𝒩(0, v c)`: `KL(ν_c(μ), ν_c(μ')) = d_c(μ c, μ' c)` with
`d_c = (gaussianReal 0 (v c)).expFamilyDiv id`. The Gaussian bandits with arm-dependent known
variances `fun μ ↦ gaussianMeanVarBandit fun a ↦ (μ a, v a)` are such arms; this generalizes
`klDiv_gaussianBandit_eq_ofReal_expFamilyDiv`. -/
lemma klDiv_eq_ofReal_expFamilyDiv_gaussianReal {α : Type*} {mα : MeasurableSpace α}
    {ν : (α → ℝ) → Kernel α ℝ} {v : α → ℝ≥0} (hv : ∀ c, v c ≠ 0)
    (hν : ∀ μ c, ν μ c = gaussianReal (μ c) (v c)) (μ μ' : α → ℝ) (c : α) :
    klDiv (ν μ c) (ν μ' c) =
      ENNReal.ofReal ((gaussianReal 0 (v c)).expFamilyDiv id (μ c) (μ' c)) := by
  rw [hν, hν, Real.klDiv_gaussianReal _ _ (hv c), expFamilyDiv_gaussianReal 0 (hv c)]

end Gaussian

section GaussianMeanVar

/-- The Gaussian bandit with means and variances `θ`: arm `a` has law `𝒩((θ a).1, (θ a).2)`. This
is the model of Gaussian arms with unknown variances, whose parameter `θ a` is the pair of the
mean and the variance of the arm `a`. -/
noncomputable def gaussianMeanVarBandit (θ : α → ℝ × ℝ≥0) : Kernel α ℝ :=
  Kernel.ofFunOfCountable fun a ↦ gaussianReal (θ a).1 (θ a).2

@[simp]
lemma gaussianMeanVarBandit_apply (θ : α → ℝ × ℝ≥0) (a : α) :
    gaussianMeanVarBandit θ a = gaussianReal (θ a).1 (θ a).2 :=
  (rfl)

instance (θ : α → ℝ × ℝ≥0) : IsMarkovKernel (gaussianMeanVarBandit θ) :=
  inferInstanceAs (IsMarkovKernel (Kernel.ofFunOfCountable _))

/-- The mean of arm `a` of the Gaussian bandit with means and variances `θ` is `(θ a).1`. -/
lemma integral_id_gaussianMeanVarBandit (θ : α → ℝ × ℝ≥0) (a : α) :
    (gaussianMeanVarBandit θ a)[id] = (θ a).1 := by
  simp

/-- The variance of arm `a` of the Gaussian bandit with means and variances `θ` is `(θ a).2`. -/
lemma variance_id_gaussianMeanVarBandit (θ : α → ℝ × ℝ≥0) (a : α) :
    Var[id; gaussianMeanVarBandit θ a] = (θ a).2 := by
  simp [variance_id_gaussianReal]

/-- The Gaussian bandit with means `μ` and common variance `σ2` is the Gaussian bandit with means
and variances `(μ a, σ2)`. -/
lemma gaussianBandit_eq_gaussianMeanVarBandit (μ : α → ℝ) (σ2 : ℝ≥0) :
    gaussianBandit μ σ2 = gaussianMeanVarBandit fun a ↦ (μ a, σ2) :=
  Kernel.ext fun a ↦ by simp

end GaussianMeanVar

section Bernoulli

variable {p : α → I}

/-- The Bernoulli bandit with means `p`: arm `a` has law `Ber((1 : ℝ), 0, p a)`, which gives
reward `1` with probability `p a` and reward `0` otherwise. -/
noncomputable def bernoulliBandit (p : α → I) : Kernel α ℝ :=
  Kernel.ofFunOfCountable fun a ↦ Ber((1 : ℝ), 0, p a)

@[simp]
lemma bernoulliBandit_apply (p : α → I) (a : α) : bernoulliBandit p a = Ber((1 : ℝ), 0, p a) :=
  (rfl)

instance (p : α → I) : IsMarkovKernel (bernoulliBandit p) :=
  inferInstanceAs (IsMarkovKernel (Kernel.ofFunOfCountable _))

/-- The mean of arm `a` of the Bernoulli bandit with means `p` is `p a`. -/
lemma integral_id_bernoulliBandit (p : α → I) (a : α) : (bernoulliBandit p a)[id] = (p a : ℝ) := by
  simp

/-- The rewards of the Bernoulli bandit lie in `[0, 1]` almost surely. -/
lemma ae_mem_Icc_bernoulliBandit (p : α → I) (a : α) :
    ∀ᵐ x ∂(bernoulliBandit p a), x ∈ Set.Icc 0 1 := by
  simpa using ae_mem_uIcc_bernoulliMeasure 1 0 (p a)

/-- The rewards of the Bernoulli bandit lie in `{0, 1}` almost surely. -/
lemma ae_mem_zero_one_bernoulliBandit (p : α → I) (a : α) :
    ∀ᵐ x ∂(bernoulliBandit p a), x ∈ ({0, 1} : Set ℝ) := by
  simpa [or_comm] using ae_eq_or_eq_bernoulliMeasure 1 0 (p a)

/-- The arms of the Bernoulli bandit are integrable. -/
lemma integrable_id_bernoulliBandit (p : α → I) (a : α) : Integrable id (bernoulliBandit p a) :=
  Integrable.of_mem_Icc 0 1 aemeasurable_id (ae_mem_Icc_bernoulliBandit p a)

/-- The reward tables `x ∼ streamMeasure (bernoulliBandit p)` of the Bernoulli bandit take values
in `{0, 1}` almost surely. -/
lemma ae_mem_streamMeasure_bernoulliBandit (p : α → I) :
    ∀ᵐ x ∂(streamMeasure (bernoulliBandit p)), ∀ t a, x t a ∈ ({0, 1} : Set ℝ) := by
  refine ae_all_iff.2 fun t ↦ ae_all_iff.2 fun a ↦ ?_
  have h01 := ae_mem_zero_one_bernoulliBandit p a
  rw [← (hasLaw_eval_eval_streamMeasure (bernoulliBandit p) t a).map_eq] at h01
  exact ae_of_ae_map ((measurable_pi_apply a).comp (measurable_pi_apply t)).aemeasurable h01

/-- The arms of the Bernoulli bandit are `1 / 4`-sub-Gaussian. -/
lemma hasSubgaussianMGF_bernoulliBandit (p : α → I) (a : α) :
    HasSubgaussianMGF (fun x ↦ x - (bernoulliBandit p a)[id]) (1 / 4) (bernoulliBandit p a) :=
  hasSubgaussianMGF_of_mem_Icc_zero_one aemeasurable_id (ae_mem_Icc_bernoulliBandit p a)

/-- The arm laws of a Bernoulli bandit with means in `(0, 1)` are members of the exponential family
of `Ber((1 : ℝ), 0, sigmoid η₀)`: the relative entropy between arm `a` of two Bernoulli bandits is
the divergence `d(p a, p' a)` of the family, the binary relative entropy. -/
lemma klDiv_bernoulliBandit_eq_ofReal_expFamilyDiv (η₀ : ℝ) {p p' : α → I} {a : α}
    (hp : (p a : ℝ) ∈ Set.Ioo 0 1) (hp' : (p' a : ℝ) ∈ Set.Ioo 0 1) :
    klDiv (bernoulliBandit p a) (bernoulliBandit p' a) =
      ENNReal.ofReal (Ber((1 : ℝ), 0, unitInterval.sigmoid η₀).expFamilyDiv id (p a) (p' a)) := by
  rw [bernoulliBandit_apply, bernoulliBandit_apply, klDiv_bernoulliMeasure one_ne_zero,
    expFamilyDiv_bernoulliMeasure_sigmoid η₀ hp hp', klBer_eq_ofReal_klBerReal
      (Set.Ioo_subset_Icc_self hp) (Set.Ioo_subset_Icc_self hp') (klBer_ne_top hp')]

/-- `klDiv_bernoulliBandit_eq_ofReal_expFamilyDiv` for Bernoulli bandits indexed by real means
`μ`, with arm `c` of mean `projIcc 0 1 (μ c)`: if `μ a` and `μ' a` lie in `(0, 1)`, the relative
entropy between arm `a` of the bandits of `μ` and `μ'` is the divergence `d(μ a, μ' a)` of the
exponential family of `Ber((1 : ℝ), 0, sigmoid η₀)`. -/
lemma klDiv_bernoulliBandit_projIcc_eq_ofReal_expFamilyDiv (η₀ : ℝ) {μ μ' : α → ℝ} {a : α}
    (hμ : μ a ∈ Set.Ioo 0 1) (hμ' : μ' a ∈ Set.Ioo 0 1) :
    klDiv (bernoulliBandit (fun c ↦ Set.projIcc 0 1 zero_le_one (μ c)) a)
        (bernoulliBandit (fun c ↦ Set.projIcc 0 1 zero_le_one (μ' c)) a) =
      ENNReal.ofReal (Ber((1 : ℝ), 0, unitInterval.sigmoid η₀).expFamilyDiv id (μ a) (μ' a)) := by
  have h_coe {x : ℝ} (hx : x ∈ Set.Ioo 0 1) : ((Set.projIcc 0 1 zero_le_one x : I) : ℝ) = x := by
    rw [Set.projIcc_of_mem _ (Set.Ioo_subset_Icc_self hx)]
  have := klDiv_bernoulliBandit_eq_ofReal_expFamilyDiv η₀
    (p := fun c ↦ Set.projIcc 0 1 zero_le_one (μ c))
    (p' := fun c ↦ Set.projIcc 0 1 zero_le_one (μ' c)) (a := a)
    (by rw [h_coe hμ]; exact hμ) (by rw [h_coe hμ']; exact hμ')
  rwa [h_coe hμ, h_coe hμ'] at this

/-- For Bernoulli bandits indexed by real means `μ`, with arm `c` of mean `projIcc 0 1 (μ c)`, the
relative entropy between arm `a` of the bandits of `μ` and `μ'`, for `μ' a ∈ (0, 1)`, is at most
the extended divergence `dbar(μ a, μ' a)` of the exponential family of
`Ber((1 : ℝ), 0, sigmoid η₀)` at the level `μ a`: both are `klBer (μ a) (μ' a)` for
`μ a ∈ [0, 1]`, and `dbar` is infinite elsewhere. -/
lemma klDiv_bernoulliBandit_projIcc_le_expFamilyRate (η₀ : ℝ) {μ μ' : α → ℝ} {a : α}
    (hμ' : μ' a ∈ Set.Ioo 0 1) :
    klDiv (bernoulliBandit (fun c ↦ Set.projIcc 0 1 zero_le_one (μ c)) a)
        (bernoulliBandit (fun c ↦ Set.projIcc 0 1 zero_le_one (μ' c)) a) ≤
      Ber((1 : ℝ), 0, unitInterval.sigmoid η₀).expFamilyRate id (μ a) (μ' a) := by
  by_cases hμ : μ a ∈ Set.Icc 0 1
  · refine le_of_eq ?_
    rw [bernoulliBandit_apply, bernoulliBandit_apply, klDiv_bernoulliMeasure one_ne_zero,
      expFamilyRate_bernoulliMeasure_sigmoid η₀ hμ hμ', Set.projIcc_of_mem _ hμ,
      Set.projIcc_of_mem _ (Set.Ioo_subset_Icc_self hμ')]
  · rw [expFamilyRate_bernoulliMeasure_sigmoid_of_notMem η₀ hμ hμ']
    exact le_top

/-- For Bernoulli bandits indexed by real means `μ`, with arm `c` of mean `projIcc 0 1 (μ c)`, the
arm `a` with `μ a` a mean of the exponential family of `Ber((1 : ℝ), 0, sigmoid η₀)` (that is,
`μ a ∈ (0, 1)`) is the member of mean `μ a` of that family. -/
lemma bernoulliBandit_projIcc_eq_expFamily_natParam (η₀ : ℝ) (μ : α → ℝ) (a : α)
    (ha : μ a ∈ Ber((1 : ℝ), 0, unitInterval.sigmoid η₀).expFamilyMeans id) :
    bernoulliBandit (fun c ↦ Set.projIcc 0 1 zero_le_one (μ c)) a =
      Ber((1 : ℝ), 0, unitInterval.sigmoid η₀).expFamily id
        (Ber((1 : ℝ), 0, unitInterval.sigmoid η₀).natParam id (μ a)) := by
  rw [expFamilyMeans_bernoulliMeasure_sigmoid] at ha
  rw [bernoulliBandit_apply, expFamily_natParam_bernoulliMeasure_sigmoid η₀ ha,
    Set.projIcc_of_mem _ (Set.Ioo_subset_Icc_self ha)]

/-- For Bernoulli bandits indexed by real means `μ`, with arm `c` of mean `projIcc 0 1 (μ c)`, an
arm `a` with `μ a ∈ (0, 1)` is dominated, in moment generating function and on every parameter, by
the member of mean `μ a` of the exponential family of `Ber((1 : ℝ), 0, sigmoid η₀)` with the
identity statistic: both have the law `Ber((1 : ℝ), 0, μ a)`. -/
lemma mgfDominatedOn_bernoulliBandit_projIcc (η₀ : ℝ) {μ : α → ℝ} {a : α}
    (hμ : μ a ∈ Set.Ioo 0 1) :
    MGFDominatedOn id (bernoulliBandit (fun c ↦ Set.projIcc 0 1 zero_le_one (μ c)) a) id
      (Ber((1 : ℝ), 0, unitInterval.sigmoid η₀).expFamily id
        (Ber((1 : ℝ), 0, unitInterval.sigmoid η₀).natParam id (μ a))) Set.univ := by
  rw [bernoulliBandit_projIcc_eq_expFamily_natParam η₀ μ a
    (by rwa [expFamilyMeans_bernoulliMeasure_sigmoid])]
  exact (IdentDistrib.refl aemeasurable_id).mgfDominatedOn

end Bernoulli

end LMLExplore.Bandits
