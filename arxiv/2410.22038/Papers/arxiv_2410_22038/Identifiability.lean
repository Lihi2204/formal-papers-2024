module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ricardo Fraiman, Leonardo Moreno, Thomas
   Ransford, "A Cramér–Wold theorem for mixtures", arXiv:2410.22038 (arXiv:2410.22038v2),
   https://arxiv.org/abs/2410.22038. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2410_22038.Mixtures
public import TauCeti.Probability.Distributions.StudentT.Basic

import PaperLib.Analysis.Nevanlinna.ExponentialSum
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Probability.Distributions.StudentT.Moments

/-!
# Linear Independence and Identifiability of Probability Distributions

To lift Cramér–Wold projection systems from a base family `calP` of Borel probability measures to
finite convex mixtures from `calP`, one must establish that the projected families of measures are
linearly independent (equivalently, identifiable). This module formalizes in Lean with standard
axioms:

1. **Multivariate identity principle and the Borel–Green exponential sum lemma**: the real-subspace
   inclusion `realToComplexEuclidean d : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin d → ℂ)`, vanishing of
   entire functions on `Fin d → ℂ` from vanishing on `EuclideanSpace ℝ (Fin d)`
   (`eq_zero_of_differentiable_of_eq_zero_on_reals`), and the finite-dimensional Borel–Green theorem
   on vanishing sums of entire exponentials (`borel_green_sum_exp_eq_zero`).
2. **Borel criterion for linear independence of probability measures**: every family of Borel
   probability measures on `EuclideanSpace ℝ (Fin d)` whose characteristic functions extend to
   nowhere-vanishing entire functions on `Fin d → ℂ` is linearly independent and identifiable
   (`isMeasureLinearIndependent_of_holomorphic_zeroFree_charFun`,
   `isIdentifiable_of_holomorphic_zeroFree_charFun`), together with the three-measure discrete
   sharpness witness showing that zero-freeness on `ℂ` cannot be weakened to zero-freeness on `ℝ`
   (`exists_three_measures_holomorphic_charFun_zeroFree_on_reals_linearDependent`) and closure under
   arbitrary affine pushforwards (`affinePushforward`, `charFun_affinePushforward`,
   `isMeasureLinearIndependent_affinePushforward`).
3. **Linear independence of univariate and multivariate Gaussian families**: univariate Gaussian
   densities and measures bridged to `ProbabilityTheory.gaussianPDFReal` and
   `ProbabilityTheory.gaussianReal`, linear independence of all univariate Gaussian laws
   (`isMeasureLinearIndependent_gaussianReal_all`, `isMeasureLinearIndependent_univariateGaussian`),
   and linear independence of all multivariate Gaussian laws on `EuclideanSpace ℝ (Fin d)`
   (`isMeasureLinearIndependent_multivariateGaussian_all`).
4. **Linear independence of univariate Student-$t$ distributions**: location-scale univariate
   Student-$t$ densities and measures bridged to `TauCeti.Probability.studentTPDFReal` and
   `TauCeti.Probability.studentTMeasure`, total mass, mean, and variance formulas, and linear
   independence and parameter identifiability of the full location-scale-degrees-of-freedom family
   (`isMeasureLinearIndependent_univariateT`, `univariateTMeasure_injective`) proved via analytic
   continuation to a preconnected T-shaped slit-plane domain and vertical branch-point blowup.

## Main declarations

All declarations below reside in `namespace Papers.«arxiv-2410.22038»`:
* `realToComplexEuclidean`, `eq_zero_of_differentiable_of_eq_zero_on_reals`,
  `borel_green_sum_exp_eq_zero`
* `isMeasureLinearIndependent_of_holomorphic_zeroFree_charFun`,
  `isIdentifiable_of_holomorphic_zeroFree_charFun`,
  `exists_three_measures_holomorphic_charFun_zeroFree_on_reals_linearDependent`
* `affinePushforward`, `affinePushforward_apply`, `charFun_affinePushforward`,
  `isMeasureLinearIndependent_affinePushforward`
* `univariateGaussianDensity`, `univariateGaussianMeasure`, `univariateGaussianFamily`,
  `isMeasureLinearIndependent_univariateGaussian`, `isMeasureLinearIndependent_gaussianReal_all`,
  `isMeasureLinearIndependent_multivariateGaussian_all`
* `univariateTNormConst`, `univariateTDensity`, `univariateTMeasure`, `univariateTFamily`,
  `isMeasureLinearIndependent_univariateT`, `univariateTMeasure_injective`

## Source correspondence

Corresponds to Section 3 (`\label{S:lindep}`, lines 266–423) of
`arXiv_R1.tex` (`arXiv:2410.22038v2`):
* Section 3.2, Equation `\eqref{E:Gaussdf}` and Theorem 3.1 (`\label{T:normalindep}`, lines
  286–300), together with Remark 3.3(i) (lines 347–350): `univariateGaussianDensity`,
  `univariateGaussianMeasure`, `univariateGaussianFamily`,
  `isMeasureLinearIndependent_univariateGaussian`, `isMeasureLinearIndependent_gaussianReal_all`,
  `isMeasureLinearIndependent_multivariateGaussian_all`.
* Section 3.2, Student-$t$ family and Theorem 3.2 (`\label{T:tlindep}`, lines 302–321):
  `univariateTNormConst`, `univariateTDensity`, `integral_univariateTDensity_eq_one`,
  `univariateTMeasure`, `integral_id_univariateTMeasure`, `variance_id_univariateTMeasure`,
  `univariateTFamily`, `isMeasureLinearIndependent_univariateT`, `univariateTMeasure_injective`.
* Section 3.3, Theorem 3.3 (`\label{T:lindep}`, lines 339–400):
  `isMeasureLinearIndependent_of_holomorphic_zeroFree_charFun`,
  `isIdentifiable_of_holomorphic_zeroFree_charFun`.
* Section 3.3, Remark 3.3(iv) (lines 359–370):
  `exists_three_measures_holomorphic_charFun_zeroFree_on_reals_linearDependent`.
* Section 3.3, Lemma 3.4 (`\label{L:lindep}`, lines 375–381):
  `realToComplexEuclidean`, `eq_zero_of_differentiable_of_eq_zero_on_reals`,
  `borel_green_sum_exp_eq_zero`.
* Section 3.3, Remark and Equation `\eqref{E:affine}` (`\label{E:affine}`, lines 402–422):
  `affinePushforward`, `affinePushforward_apply`, `charFun_affinePushforward`,
  `isMeasureLinearIndependent_affinePushforward`.
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix NNReal Real RealInnerProductSpace Topology

namespace Papers.arxiv_2410_22038

/-! ### 1. Real-to-complex embedding, multivariate identity principle, and Borel–Green lemma -/

/-- Continuous `ℝ`-linear coordinate embedding of `EuclideanSpace ℝ (Fin d)` into `Fin d → ℂ`,
sending `x` to `fun i ↦ (x i : ℂ)`. -/
noncomputable def realToComplexEuclidean (d : ℕ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin d → ℂ) :=
  ContinuousLinearMap.pi fun i ↦ Complex.ofRealCLM.comp (EuclideanSpace.proj i)

/-- Explicit definition of `realToComplexEuclidean`. -/
theorem realToComplexEuclidean_def (d : ℕ) :
    realToComplexEuclidean d =
      ContinuousLinearMap.pi fun i ↦ Complex.ofRealCLM.comp (EuclideanSpace.proj i) := by
  rfl

/-- Coordinate evaluation of `realToComplexEuclidean`. -/
@[simp, grind =]
theorem realToComplexEuclidean_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    realToComplexEuclidean d x i = (x i : ℂ) := by
  rfl

/-- `realToComplexEuclidean d` is injective. -/
theorem realToComplexEuclidean_injective (d : ℕ) :
    Function.Injective (realToComplexEuclidean d) := by
  intro x y hxy
  ext i
  exact Complex.ofReal_injective (congr_fun hxy i)

private theorem tendsto_complex_ofReal {α : Type*} {l : Filter α} {f : α → ℝ} {a : ℝ}
    (h : Tendsto f l (𝓝 a)) :
    Tendsto (fun x ↦ (f x : ℂ)) l (𝓝 (a : ℂ)) :=
  (Complex.continuous_ofReal.tendsto a).comp h

private theorem frequently_eq_zero_of_forall_real {G : ℂ → ℂ} (x₀ : ℝ)
    (hreal : ∀ x : ℝ, G (x : ℂ) = 0) :
    ∃ᶠ z in 𝓝[≠] (x₀ : ℂ), G z = 0 := by
  let u : ℕ → ℂ := fun m ↦ ((x₀ + 1 / ((m : ℝ) + 1) : ℝ) : ℂ)
  have hu_tend : Tendsto u atTop (𝓝 (x₀ : ℂ)) := by
    have h1 : Tendsto (fun m : ℕ ↦ x₀ + (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 (x₀ + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at h1
    exact tendsto_complex_ofReal h1
  have hu_within : Tendsto u atTop (𝓝[≠] (x₀ : ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_tend
      (Eventually.of_forall fun m h_eq ↦ by
        have hreal_eq : x₀ + 1 / ((m : ℝ) + 1) = x₀ := Complex.ofReal_injective h_eq
        have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
        linarith)
  rw [Filter.frequently_iff]
  intro U hU
  obtain ⟨m, hm⟩ := (hu_within.eventually hU).exists
  exact ⟨u m, hm, hreal (x₀ + 1 / ((m : ℝ) + 1))⟩

private theorem eq_zero_of_differentiable_one_var {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hreal : ∀ t : ℝ, f (t : ℂ) = 0) (w : ℂ) :
    f w = 0 :=
  (hf.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_frequently_eq_zero
    isPreconnected_univ (Set.mem_univ (0 : ℂ))
    (by simpa using frequently_eq_zero_of_forall_real 0 hreal) (Set.mem_univ w)

/-- **Multivariate identity principle from the real subspace**: if an entire function
`h : (Fin d → ℂ) → ℂ` vanishes on `realToComplexEuclidean d x` for every
`x : EuclideanSpace ℝ (Fin d)`, then `h` vanishes identically on `Fin d → ℂ`. -/
theorem eq_zero_of_differentiable_of_eq_zero_on_reals {d : ℕ} {h : (Fin d → ℂ) → ℂ}
    (hh : Differentiable ℂ h)
    (hreal : ∀ x : EuclideanSpace ℝ (Fin d), h (realToComplexEuclidean d x) = 0) :
    ∀ z : Fin d → ℂ, h z = 0 := by
  induction d with
  | zero =>
    intro z
    have hz : z = realToComplexEuclidean 0 0 := by ext i; exact Fin.elim0 i
    rw [hz, hreal 0]
  | succ d ih =>
    have hcons_real : ∀ (t : ℝ) (w : Fin d → ℂ), h (Fin.cons (t : ℂ) w) = 0 := by
      intro t w
      have hslice_diff : Differentiable ℂ (fun y : Fin d → ℂ ↦ h (Fin.cons (t : ℂ) y)) := by
        refine hh.comp (differentiable_pi.mpr fun i ↦ ?_)
        refine Fin.cases ?_ (fun k ↦ ?_) i
        · simp
        · simpa using differentiable_apply k
      refine ih hslice_diff (fun x' ↦ ?_) w
      let x : EuclideanSpace ℝ (Fin (d + 1)) :=
        WithLp.toLp 2 (Fin.cons t (WithLp.ofLp x'))
      have hx : Fin.cons (t : ℂ) (realToComplexEuclidean d x') =
          realToComplexEuclidean (d + 1) x := by
        ext i; refine Fin.cases ?_ (fun k ↦ ?_) i <;> rfl
      rw [hx]
      exact hreal x
    intro z
    have h1_diff : Differentiable ℂ (fun ζ : ℂ ↦ h (Fin.cons ζ (Fin.tail z))) := by
      refine hh.comp (differentiable_pi.mpr fun i ↦ ?_)
      refine Fin.cases ?_ (fun k ↦ ?_) i <;> simp
    simpa [Fin.cons_self_tail] using
      eq_zero_of_differentiable_one_var h1_diff (fun t ↦ hcons_real t (Fin.tail z)) (z 0)

/-- **Borel–Green theorem on vanishing sums of entire exponentials on `Fin d → ℂ`**: if `1 ≤ n`
and `g : Fin n → (Fin d → ℂ) → ℂ` consists of complex differentiable functions satisfying
`∑ j, Complex.exp (g j z) = 0` for all `z : Fin d → ℂ`, then `g j - g k` is constant for some
distinct pair of indices `j ≠ k`. -/
theorem borel_green_sum_exp_eq_zero {d n : ℕ} (hn : 1 ≤ n) {g : Fin n → (Fin d → ℂ) → ℂ}
    (hg : ∀ j, Differentiable ℂ (g j))
    (hsum : ∀ z : Fin d → ℂ, ∑ j, Complex.exp (g j z) = 0) :
    ∃ j k : Fin n, j ≠ k ∧ ∃ c : ℂ, ∀ z : Fin d → ℂ, g j z - g k z = c := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact Complex.exists_sub_const_of_sum_cexp_eq_zero_normedSpace hg hsum

/-! ### 2. Borel criterion for linear independence, sharpness witness, and affine pushforwards -/

private theorem isFiniteMeasure_ofReal_smul {α : Type*} [MeasurableSpace α] (r : ℝ)
    (P : Measure α) [IsFiniteMeasure P] :
    IsFiniteMeasure (ENNReal.ofReal r • P) := by
  refine ⟨?_⟩
  rw [smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top P Set.univ)

private theorem isFiniteMeasure_finset_sum {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (ν : ι → Measure α) (hFin : ∀ i ∈ s, IsFiniteMeasure (ν i)) :
    IsFiniteMeasure (∑ i ∈ s, ν i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; infer_instance
  | insert a s ha ih =>
    have : IsFiniteMeasure (ν a) := hFin a (Finset.mem_insert_self a s)
    have : IsFiniteMeasure (∑ i ∈ s, ν i) :=
      ih (fun i hi ↦ hFin i (Finset.mem_insert_of_mem hi))
    rw [Finset.sum_insert ha]; infer_instance

private theorem charFun_sum_ofReal_smul {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (s : Finset ι) (P : ι → Measure E) (w : ι → ℝ)
    (hFin : ∀ i ∈ s, IsFiniteMeasure (P i)) (hw : ∀ i ∈ s, 0 ≤ w i) (ξ : E) :
    MeasureTheory.charFun (∑ i ∈ s, ENNReal.ofReal (w i) • P i) ξ =
      ∑ i ∈ s, (w i : ℂ) * MeasureTheory.charFun (P i) ξ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hFa : IsFiniteMeasure (P a) := hFin a (Finset.mem_insert_self a s)
    have hFa_smul : IsFiniteMeasure (ENNReal.ofReal (w a) • P a) :=
      isFiniteMeasure_ofReal_smul (w a) (P a)
    have hFs_sum : IsFiniteMeasure (∑ i ∈ s, ENNReal.ofReal (w i) • P i) :=
      isFiniteMeasure_finset_sum s _ fun i hi ↦
        @isFiniteMeasure_ofReal_smul _ _ (w i) (P i) (hFin i (Finset.mem_insert_of_mem hi))
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hadd : MeasureTheory.charFun
        (ENNReal.ofReal (w a) • P a + ∑ i ∈ s, ENNReal.ofReal (w i) • P i) ξ =
        MeasureTheory.charFun (ENNReal.ofReal (w a) • P a) ξ +
          MeasureTheory.charFun (∑ i ∈ s, ENNReal.ofReal (w i) • P i) ξ := by
      simp_rw [MeasureTheory.charFun_eq_integral_innerProbChar]
      exact integral_add_measure ((BoundedContinuousFunction.innerProbChar ξ).integrable _)
        ((BoundedContinuousFunction.innerProbChar ξ).integrable _)
    have hsmul : MeasureTheory.charFun (ENNReal.ofReal (w a) • P a) ξ =
        (w a : ℂ) * MeasureTheory.charFun (P a) ξ := by
      rw [MeasureTheory.charFun_apply, MeasureTheory.charFun_apply, integral_smul_measure,
        ENNReal.toReal_ofReal (hw a (Finset.mem_insert_self a s)), Complex.real_smul]
    rw [hadd, hsmul, ih (fun i hi ↦ hFin i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hw i (Finset.mem_insert_of_mem hi))]

private theorem sum_smul_charFun_eq_zero_of_sum_real_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {n : ℕ} {P : Fin n → Measure E} {lam : Fin n → ℝ} (hFin : ∀ j, IsFiniteMeasure (P j))
    (hsum : ∀ B : Set E, MeasurableSet B → ∑ j, lam j * (P j).real B = 0) (ξ : E) :
    ∑ j : Fin n, (lam j : ℂ) * MeasureTheory.charFun (P j) ξ = 0 := by
  let a : Fin n → ℝ := fun j ↦ max (lam j) 0
  let b : Fin n → ℝ := fun j ↦ max (-lam j) 0
  have ha_nn : ∀ j, 0 ≤ a j := fun j ↦ le_max_right _ _
  have hb_nn : ∀ j, 0 ≤ b j := fun j ↦ le_max_right _ _
  have hab : ∀ j, a j - b j = lam j := fun j ↦ by
    simp only [a, b]
    rcases le_total 0 (lam j) with hle | hle
    · rw [max_eq_left hle, max_eq_right (neg_nonpos.mpr hle), sub_zero]
    · rw [max_eq_right hle, max_eq_left (neg_nonneg.mpr hle), zero_sub, neg_neg]
  let μ₁ : Measure E := ∑ j : Fin n, ENNReal.ofReal (a j) • P j
  let μ₂ : Measure E := ∑ j : Fin n, ENNReal.ofReal (b j) • P j
  have hμ₁_fin : IsFiniteMeasure μ₁ := isFiniteMeasure_finset_sum Finset.univ _ fun j _ ↦
    @isFiniteMeasure_ofReal_smul _ _ (a j) (P j) (hFin j)
  have hμ₂_fin : IsFiniteMeasure μ₂ := isFiniteMeasure_finset_sum Finset.univ _ fun j _ ↦
    @isFiniteMeasure_ofReal_smul _ _ (b j) (P j) (hFin j)
  have hμ_eq : μ₁ = μ₂ := by
    ext B hB
    have hreal : μ₁.real B = μ₂.real B := by
      rw [measureReal_sum_ofReal_smul Finset.univ P a (fun j _ ↦ hFin j) (fun j _ ↦ ha_nn j) B,
        measureReal_sum_ofReal_smul Finset.univ P b (fun j _ ↦ hFin j) (fun j _ ↦ hb_nn j) B,
        ← sub_eq_zero, ← Finset.sum_sub_distrib]
      simp_rw [← sub_mul, hab]; exact hsum B hB
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ₁ B),
      ← ENNReal.ofReal_toReal (measure_ne_top μ₂ B)]
    simpa only [Measure.real_def] using congrArg ENNReal.ofReal hreal
  have hcf_eq : MeasureTheory.charFun μ₁ ξ = MeasureTheory.charFun μ₂ ξ := by rw [hμ_eq]
  rw [charFun_sum_ofReal_smul Finset.univ P a (fun j _ ↦ hFin j) (fun j _ ↦ ha_nn j) ξ,
    charFun_sum_ofReal_smul Finset.univ P b (fun j _ ↦ hFin j) (fun j _ ↦ hb_nn j) ξ] at hcf_eq
  calc ∑ j : Fin n, (lam j : ℂ) * MeasureTheory.charFun (P j) ξ
      = ∑ j : Fin n, (((a j : ℂ) - (b j : ℂ)) * MeasureTheory.charFun (P j) ξ) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [← Complex.ofReal_sub, hab j]
    _ = (∑ j : Fin n, (a j : ℂ) * MeasureTheory.charFun (P j) ξ) -
          ∑ j : Fin n, (b j : ℂ) * MeasureTheory.charFun (P j) ξ := by
        simp_rw [sub_mul, Finset.sum_sub_distrib]
    _ = 0 := sub_eq_zero.mpr hcf_eq

/-- **Borel criterion for linear independence of probability measures**: let `calP` be a family of
Borel probability measures on `EuclideanSpace ℝ (Fin d)` such that the characteristic function of
every `P ∈ calP` is the restriction along `realToComplexEuclidean d` of a nowhere-vanishing entire
function `F : (Fin d → ℂ) → ℂ`. Then `calP` is linearly independent. -/
theorem isMeasureLinearIndependent_of_holomorphic_zeroFree_charFun {d : ℕ}
    {calP : Set (Measure (EuclideanSpace ℝ (Fin d)))}
    (hProb : ∀ P ∈ calP, IsProbabilityMeasure P)
    (hChar : ∀ P ∈ calP, ∃ F : (Fin d → ℂ) → ℂ,
      Differentiable ℂ F ∧ (∀ z, F z ≠ 0) ∧
        ∀ ξ : EuclideanSpace ℝ (Fin d),
          MeasureTheory.charFun P ξ = F (realToComplexEuclidean d ξ)) :
    IsMeasureLinearIndependent calP := by
  rw [isMeasureLinearIndependent_iff, isMeasureLinearDependent_iff]
  rintro ⟨n, hn, P, lam, hinj, hP, hlam, hsum⟩
  have hP_prob : ∀ j, IsProbabilityMeasure (P j) := fun j ↦ hProb (P j) (hP j)
  have hP_fin : ∀ j, IsFiniteMeasure (P j) := fun j ↦ by have := hP_prob j; infer_instance
  choose F hF_diff hF_ne hF_char using fun j ↦ hChar (P j) (hP j)
  have hlam_c : ∀ j, (lam j : ℂ) ≠ 0 := fun j ↦ Complex.ofReal_ne_zero.mpr (hlam j)
  choose g hg_diff hg_exp using fun j ↦
    Complex.exists_differentiable_cexp_comp ((hF_diff j).const_mul (lam j : ℂ))
      (fun z ↦ mul_ne_zero (hlam_c j) (hF_ne j z))
  have hsum_real : ∀ ξ : EuclideanSpace ℝ (Fin d),
      (fun z ↦ ∑ j : Fin n, Complex.exp (g j z)) (realToComplexEuclidean d ξ) = 0 := fun ξ ↦ by
    simpa only [hg_exp, ← hF_char] using sum_smul_charFun_eq_zero_of_sum_real_eq_zero hP_fin hsum ξ
  have hsum_all : ∀ z : Fin d → ℂ, ∑ j : Fin n, Complex.exp (g j z) = 0 :=
    eq_zero_of_differentiable_of_eq_zero_on_reals
      (Differentiable.fun_sum fun j _ ↦ (hg_diff j).cexp) hsum_real
  obtain ⟨j, k, hjk, c, hc⟩ := borel_green_sum_exp_eq_zero hn hg_diff hsum_all
  have hgj : ∀ z : Fin d → ℂ, g j z = c + g k z := fun z ↦ eq_add_of_sub_eq (hc z)
  have hratio : ∀ ξ : EuclideanSpace ℝ (Fin d),
      (lam j : ℂ) * MeasureTheory.charFun (P j) ξ =
        Complex.exp c * ((lam k : ℂ) * MeasureTheory.charFun (P k) ξ) := fun ξ ↦ by
    rw [hF_char j ξ, hF_char k ξ, ← hg_exp j, ← hg_exp k, hgj, Complex.exp_add]
  have hcf0 : ∀ i : Fin n, MeasureTheory.charFun (P i) 0 = 1 := fun i ↦ by
    have := hP_prob i; simp
  have hconst_eq : (lam j : ℂ) = Complex.exp c * (lam k : ℂ) := by
    simpa [hcf0 j, hcf0 k] using hratio 0
  have hcf_eq : MeasureTheory.charFun (P j) = MeasureTheory.charFun (P k) := by
    funext ξ
    have hξ := hratio ξ
    rw [hconst_eq, ← mul_assoc] at hξ
    exact mul_left_cancel₀ (mul_ne_zero (Complex.exp_ne_zero c) (hlam_c k)) hξ
  have := hP_fin j; have := hP_fin k
  exact hjk (hinj (Measure.ext_of_charFun hcf_eq))

/-- **Borel criterion for mixture identifiability**: every family of Borel probability measures on
`EuclideanSpace ℝ (Fin d)` whose characteristic functions extend to nowhere-vanishing entire
functions on `Fin d → ℂ` is identifiable. -/
theorem isIdentifiable_of_holomorphic_zeroFree_charFun {d : ℕ}
    {calP : Set (Measure (EuclideanSpace ℝ (Fin d)))}
    (hProb : ∀ P ∈ calP, IsProbabilityMeasure P)
    (hChar : ∀ P ∈ calP, ∃ F : (Fin d → ℂ) → ℂ,
      Differentiable ℂ F ∧ (∀ z, F z ≠ 0) ∧
        ∀ ξ : EuclideanSpace ℝ (Fin d),
          MeasureTheory.charFun P ξ = F (realToComplexEuclidean d ξ)) :
    IsIdentifiable calP :=
  (isIdentifiable_iff_isMeasureLinearIndependent hProb).mpr
    (isMeasureLinearIndependent_of_holomorphic_zeroFree_charFun hProb hChar)

/-- **Sharpness of the complex zero-free hypothesis**: for `P₀ = Measure.dirac (0 : ℝ)`,
`P₁ = Measure.dirac (1 : ℝ)`, and `P₂ = ENNReal.ofReal (1 / 3) • P₀ + ENNReal.ofReal (2 / 3) • P₁`,
all three measures are pairwise distinct Borel probability measures on `ℝ` whose characteristic
functions are nowhere-vanishing on `ℝ` and extend to entire functions `F₀, F₁, F₂ : ℂ → ℂ`, yet
`F₂` vanishes precisely on `{Complex.I * Real.log 2 + (2 * n + 1) * Real.pi | n : ℤ}` and
`{P₀, P₁, P₂}` is linearly dependent. -/
theorem exists_three_measures_holomorphic_charFun_zeroFree_on_reals_linearDependent :
    let P₀ : Measure ℝ := Measure.dirac 0
    let P₁ : Measure ℝ := Measure.dirac 1
    let P₂ : Measure ℝ := ENNReal.ofReal (1 / 3 : ℝ) • P₀ + ENNReal.ofReal (2 / 3 : ℝ) • P₁
    let F₀ : ℂ → ℂ := fun _ ↦ 1
    let F₁ : ℂ → ℂ := fun z ↦ Complex.exp (z * Complex.I)
    let F₂ : ℂ → ℂ := fun z ↦ (1 / 3 : ℂ) * (1 + 2 * Complex.exp (z * Complex.I))
    IsProbabilityMeasure P₀ ∧ IsProbabilityMeasure P₁ ∧ IsProbabilityMeasure P₂ ∧
      P₀ ≠ P₁ ∧ P₀ ≠ P₂ ∧ P₁ ≠ P₂ ∧
      (∀ ξ : ℝ, MeasureTheory.charFun P₀ ξ = F₀ ξ ∧
        MeasureTheory.charFun P₁ ξ = F₁ ξ ∧
        MeasureTheory.charFun P₂ ξ = F₂ ξ) ∧
      (∀ ξ : ℝ, MeasureTheory.charFun P₀ ξ ≠ 0 ∧
        MeasureTheory.charFun P₁ ξ ≠ 0 ∧
        MeasureTheory.charFun P₂ ξ ≠ 0) ∧
      Differentiable ℂ F₀ ∧ Differentiable ℂ F₁ ∧ Differentiable ℂ F₂ ∧
      (∀ z : ℂ, F₂ z = 0 ↔
        ∃ n : ℤ, z = Complex.I * (Real.log 2 : ℂ) + (2 * (n : ℂ) + 1) * (Real.pi : ℂ)) ∧
      IsMeasureLinearDependent {P₀, P₁, P₂} := by
  intro P₀ P₁ P₂ F₀ F₁ F₂
  have hP₀_prob : IsProbabilityMeasure P₀ := inferInstance
  have hP₁_prob : IsProbabilityMeasure P₁ := inferInstance
  have hP₂_prob : IsProbabilityMeasure P₂ := by
    refine ⟨?_⟩
    simp only [P₂, P₀, P₁, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have hP₀_real_one : P₀.real {1} = 0 := by simp [P₀, Measure.real]
  have hP₁_real_one : P₁.real {1} = 1 := by simp [P₁, Measure.real]
  have hP₂_real_one : P₂.real {1} = 2 / 3 := by
    have h2 : P₂ ({1} : Set ℝ) = ENNReal.ofReal (2 / 3 : ℝ) := by simp [P₂, P₀, P₁]
    rw [Measure.real_def, h2, ENNReal.toReal_ofReal (by norm_num)]
  have h01 : P₀ ≠ P₁ := fun h ↦ by
    linarith [congrArg (fun μ : Measure ℝ ↦ μ.real {1}) h, hP₀_real_one, hP₁_real_one]
  have h02 : P₀ ≠ P₂ := fun h ↦ by
    linarith [congrArg (fun μ : Measure ℝ ↦ μ.real {1}) h, hP₀_real_one, hP₂_real_one]
  have h12 : P₁ ≠ P₂ := fun h ↦ by
    linarith [congrArg (fun μ : Measure ℝ ↦ μ.real {1}) h, hP₁_real_one, hP₂_real_one]
  have hpair_fin : ∀ j ∈ (Finset.univ : Finset (Fin 2)), IsFiniteMeasure (![P₀, P₁] j) :=
    fun j _ ↦ by fin_cases j <;> dsimp <;> infer_instance
  have hcf₀ : ∀ ξ : ℝ, MeasureTheory.charFun P₀ ξ = F₀ ξ := fun ξ ↦ by simp [P₀, F₀]
  have hcf₁ : ∀ ξ : ℝ, MeasureTheory.charFun P₁ ξ = F₁ ξ := fun ξ ↦ by simp [P₁, F₁]
  have hcf₂ : ∀ ξ : ℝ, MeasureTheory.charFun P₂ ξ = F₂ ξ := by
    intro ξ
    have hsum_eq : P₂ = ∑ j : Fin 2,
        ENNReal.ofReal (![(1 / 3 : ℝ), 2 / 3] j) • (![P₀, P₁] j) := by
      rw [Fin.sum_univ_two]; rfl
    rw [hsum_eq, charFun_sum_ofReal_smul Finset.univ ![P₀, P₁] ![(1 / 3 : ℝ), 2 / 3]
      hpair_fin (fun j _ ↦ by fin_cases j <;> norm_num) ξ, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hcf₀ ξ, hcf₁ ξ, F₀, F₁, F₂]
    push_cast; ring
  have hnz_real : ∀ ξ : ℝ, MeasureTheory.charFun P₀ ξ ≠ 0 ∧
      MeasureTheory.charFun P₁ ξ ≠ 0 ∧ MeasureTheory.charFun P₂ ξ ≠ 0 := by
    intro ξ
    rw [hcf₀ ξ, hcf₁ ξ, hcf₂ ξ]
    refine ⟨one_ne_zero, Complex.exp_ne_zero _, fun h0 ↦ ?_⟩
    have h2 : 2 * Complex.exp ((ξ : ℂ) * Complex.I) = -1 :=
      eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp h0).resolve_left (by norm_num))
    have hnorm := congrArg Norm.norm h2
    rw [norm_mul, Complex.norm_ofNat, Complex.norm_exp_ofReal_mul_I, mul_one, norm_neg,
      norm_one] at hnorm
    norm_num at hnorm
  have hF₀_diff : Differentiable ℂ F₀ := differentiable_const 1
  have hF₁_diff : Differentiable ℂ F₁ := (differentiable_id.mul_const Complex.I).cexp
  have hF₂_diff : Differentiable ℂ F₂ :=
    ((hF₁_diff.const_mul 2).const_add 1).const_mul (1 / 3 : ℂ)
  have hzeros : ∀ z : ℂ, F₂ z = 0 ↔
      ∃ n : ℤ, z = Complex.I * (Real.log 2 : ℂ) + (2 * (n : ℂ) + 1) * (Real.pi : ℂ) := by
    intro z
    have hbase : Complex.exp (-(Real.log 2 : ℂ) + (Real.pi : ℂ) * Complex.I) = -(1 / 2 : ℂ) := by
      rw [Complex.exp_add, Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log zero_lt_two,
        Complex.exp_pi_mul_I]; norm_num
    constructor
    · intro hz
      have h1 : 1 + 2 * Complex.exp (z * Complex.I) = 0 :=
        (mul_eq_zero.mp hz).resolve_left (by norm_num)
      have hexp : Complex.exp (z * Complex.I) = -(1 / 2 : ℂ) := by
        linear_combination (1 / 2 : ℂ) * h1
      rw [← hbase, Complex.exp_eq_exp_iff_exists_int] at hexp
      obtain ⟨n, hn⟩ := hexp
      refine ⟨n, ?_⟩
      calc z = (z * Complex.I) * (-Complex.I) := by
              rw [mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, mul_one]
        _ = (-(Real.log 2 : ℂ) + (Real.pi : ℂ) * Complex.I +
              (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) * (-Complex.I) := by rw [hn]
        _ = Complex.I * (Real.log 2 : ℂ) + (2 * (n : ℂ) + 1) * (Real.pi : ℂ) := by
              ring_nf; rw [Complex.I_sq]; ring
    · rintro ⟨n, rfl⟩
      dsimp only [F₂]
      have hexp : Complex.exp ((Complex.I * (Real.log 2 : ℂ) +
          (2 * (n : ℂ) + 1) * (Real.pi : ℂ)) * Complex.I) = -(1 / 2 : ℂ) := by
        rw [← hbase, Complex.exp_eq_exp_iff_exists_int]
        refine ⟨n, ?_⟩
        linear_combination (norm := ring_nf) (Real.log 2 : ℂ) * Complex.I_mul_I
      rw [hexp]; norm_num
  have hdep : IsMeasureLinearDependent {P₀, P₁, P₂} := by
    rw [isMeasureLinearDependent_iff]
    refine ⟨3, by omega, ![P₀, P₁, P₂], ![(1 : ℝ), 2, -3], ?_, ?_, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        simp [h01, h02, h12, Ne.symm h01, Ne.symm h02, Ne.symm h12] at hij ⊢
    · intro j; fin_cases j <;> simp
    · intro j; fin_cases j <;> simp
    · intro B _
      have hP₂_B : P₂.real B = (1 / 3 : ℝ) * P₀.real B + (2 / 3 : ℝ) * P₁.real B := by
        have hsum_eq : P₂ = ∑ j : Fin 2,
            ENNReal.ofReal (![(1 / 3 : ℝ), 2 / 3] j) • (![P₀, P₁] j) := by
          rw [Fin.sum_univ_two]; rfl
        rw [hsum_eq, measureReal_sum_ofReal_smul Finset.univ ![P₀, P₁] ![(1 / 3 : ℝ), 2 / 3]
          hpair_fin (fun j _ ↦ by fin_cases j <;> norm_num) B, Fin.sum_univ_two]; rfl
      rw [Fin.sum_univ_three]
      change 1 * P₀.real B + 2 * P₁.real B + (-3) * P₂.real B = 0
      rw [hP₂_B]; ring
  exact ⟨hP₀_prob, hP₁_prob, hP₂_prob, h01, h02, h12,
    fun ξ ↦ ⟨hcf₀ ξ, hcf₁ ξ, hcf₂ ξ⟩, hnz_real,
    hF₀_diff, hF₁_diff, hF₂_diff, hzeros, hdep⟩

private theorem isProbabilityMeasure_map_of_measurable {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (P : Measure α) [IsProbabilityMeasure P] {f : α → β} (hf : Measurable f) :
    IsProbabilityMeasure (P.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

/-- Pushforward $P_{A, b}$ of a Borel measure `P` on `EuclideanSpace ℝ (Fin d)` along the affine
map `x ↦ A.toEuclideanLin x + b`. -/
noncomputable def affinePushforward {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    (A : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d)) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  P.map (fun x ↦ A.toEuclideanLin x + b)

/-- Explicit pushforward unfolding of `affinePushforward`. -/
theorem affinePushforward_def {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    (A : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d)) :
    affinePushforward P A b = P.map (fun x ↦ A.toEuclideanLin x + b) := by
  rfl

private theorem continuous_affineMapEuclidean {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ A.toEuclideanLin x + b) :=
  A.toEuclideanLin.continuous_of_finiteDimensional.add continuous_const

/-- Evaluation of `affinePushforward P A b` on a measurable set `B` as
`P {x | A.toEuclideanLin x + b ∈ B}`. -/
@[simp, grind =]
theorem affinePushforward_apply {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    (A : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d))
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) :
    affinePushforward P A b B = P {x | A.toEuclideanLin x + b ∈ B} :=
  Measure.map_apply (continuous_affineMapEuclidean A b).measurable hB

/-- Any affine pushforward of a Borel probability measure on `EuclideanSpace ℝ (Fin d)` is a
probability measure. -/
instance isProbabilityMeasure_affinePushforward {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] (A : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (affinePushforward P A b) := by
  rw [affinePushforward_def]
  exact isProbabilityMeasure_map_of_measurable P (continuous_affineMapEuclidean A b).measurable

/-- Characteristic function of the affine pushforward `affinePushforward P A b`:
`charFun (affinePushforward P A b) ξ = exp (⟪b, ξ⟫ * I) * charFun P (Aᵀ.toEuclideanLin ξ)`. -/
theorem charFun_affinePushforward {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    (A : Matrix (Fin d) (Fin d) ℝ) (b ξ : EuclideanSpace ℝ (Fin d)) :
    MeasureTheory.charFun (affinePushforward P A b) ξ =
      Complex.exp ((⟪b, ξ⟫ : ℂ) * Complex.I) * MeasureTheory.charFun P (Aᵀ.toEuclideanLin ξ) := by
  rw [affinePushforward_def, MeasureTheory.charFun_apply, MeasureTheory.charFun_apply,
    integral_map (continuous_affineMapEuclidean A b).aemeasurable (by fun_prop),
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  have hadj : ⟪A.toEuclideanLin x, ξ⟫ = ⟪x, Aᵀ.toEuclideanLin ξ⟫ := by
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [inner_add_left, hadj, Complex.ofReal_add, add_mul, add_comm, Complex.exp_add]

/-- **Affine-pushforward strengthening of the Borel linear-independence criterion**: if `calP` is a
family of Borel probability measures on `EuclideanSpace ℝ (Fin d)` whose characteristic functions
extend to nowhere-vanishing entire functions on `Fin d → ℂ`, then the full family of affine
pushforwards `{affinePushforward P A b | P ∈ calP, A, b}` is linearly independent. -/
theorem isMeasureLinearIndependent_affinePushforward {d : ℕ}
    {calP : Set (Measure (EuclideanSpace ℝ (Fin d)))}
    (hProb : ∀ P ∈ calP, IsProbabilityMeasure P)
    (hChar : ∀ P ∈ calP, ∃ F : (Fin d → ℂ) → ℂ,
      Differentiable ℂ F ∧ (∀ z, F z ≠ 0) ∧
        ∀ ξ : EuclideanSpace ℝ (Fin d),
          MeasureTheory.charFun P ξ = F (realToComplexEuclidean d ξ)) :
    IsMeasureLinearIndependent
      {Q | ∃ P ∈ calP, ∃ (A : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d)),
        Q = affinePushforward P A b} := by
  refine isMeasureLinearIndependent_of_holomorphic_zeroFree_charFun ?_ ?_
  · rintro _ ⟨P, hP, A, b, rfl⟩
    have : IsProbabilityMeasure P := hProb P hP
    infer_instance
  · rintro _ ⟨P, hP, A, b, rfl⟩
    obtain ⟨F, hF_diff, hF_ne, hF_char⟩ := hChar P hP
    let L : (Fin d → ℂ) → (Fin d → ℂ) := fun z i ↦ ∑ j : Fin d, (A j i : ℂ) * z j
    let G : (Fin d → ℂ) → ℂ :=
      fun z ↦ Complex.exp ((∑ i : Fin d, (b i : ℂ) * z i) * Complex.I) * F (L z)
    have hL_diff : Differentiable ℂ L :=
      differentiable_pi.mpr fun i ↦
        Differentiable.fun_sum fun j _ ↦ (differentiable_apply j).const_mul (A j i : ℂ)
    have hlin_diff : Differentiable ℂ (fun z : Fin d → ℂ ↦
        (∑ i : Fin d, (b i : ℂ) * z i) * Complex.I) :=
      (Differentiable.fun_sum fun i _ ↦
        (differentiable_apply i).const_mul (b i : ℂ)).mul_const Complex.I
    refine ⟨G, hlin_diff.cexp.mul (hF_diff.comp hL_diff),
      fun z ↦ mul_ne_zero (Complex.exp_ne_zero _) (hF_ne (L z)), fun ξ ↦ ?_⟩
    rw [charFun_affinePushforward, hF_char]
    have hinner : (⟪b, ξ⟫ : ℂ) = ∑ i : Fin d, (b i : ℂ) * (ξ i : ℂ) := by
      rw [PiLp.inner_apply]; push_cast
      exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
    have hAξ : realToComplexEuclidean d (Aᵀ.toEuclideanLin ξ) = L (realToComplexEuclidean d ξ) := by
      ext i; simp [L, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [hinner, hAξ]; rfl

/-! ### 3. Univariate and multivariate Gaussian linear independence -/

/-- Univariate normal density function
$(2\pi\sigma^2)^{-1/2}\exp(-(x - \mu)^2 / (2\sigma^2))$ with mean parameter `μ` and scale parameter
`σ`. -/
noncomputable def univariateGaussianDensity (μ σ x : ℝ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi * σ ^ 2)) * Real.exp (-(x - μ) ^ 2 / (2 * σ ^ 2))

/-- Explicit formula for `univariateGaussianDensity`. -/
theorem univariateGaussianDensity_def (μ σ x : ℝ) :
    univariateGaussianDensity μ σ x =
      (1 / Real.sqrt (2 * Real.pi * σ ^ 2)) * Real.exp (-(x - μ) ^ 2 / (2 * σ ^ 2)) := by rfl

/-- Bridge identifying `univariateGaussianDensity μ σ` with Mathlib's
`ProbabilityTheory.gaussianPDFReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ))`. -/
theorem univariateGaussianDensity_eq_gaussianPDFReal (μ σ x : ℝ) :
    univariateGaussianDensity μ σ x =
      ProbabilityTheory.gaussianPDFReal μ (.mk (σ ^ 2) (sq_nonneg σ)) x := by
  rw [univariateGaussianDensity_def, ProbabilityTheory.gaussianPDFReal_def, one_div]; rfl

/-- Univariate Gaussian Borel measure on `ℝ` with density `univariateGaussianDensity μ σ` with
respect to Lebesgue measure. -/
noncomputable def univariateGaussianMeasure (μ σ : ℝ) : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (univariateGaussianDensity μ σ x))

/-- Explicit `withDensity` unfolding of `univariateGaussianMeasure`. -/
theorem univariateGaussianMeasure_def (μ σ : ℝ) :
    univariateGaussianMeasure μ σ =
      volume.withDensity (fun x ↦ ENNReal.ofReal (univariateGaussianDensity μ σ x)) := by rfl

/-- For `0 < σ`, `univariateGaussianMeasure μ σ` coincides with Mathlib's
`ProbabilityTheory.gaussianReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ))`. -/
theorem univariateGaussianMeasure_eq_gaussianReal {μ σ : ℝ} (hσ : 0 < σ) :
    univariateGaussianMeasure μ σ =
      ProbabilityTheory.gaussianReal μ (.mk (σ ^ 2) (sq_nonneg σ)) := by
  let v : ℝ≥0 := .mk (σ ^ 2) (sq_nonneg σ)
  have hv : v ≠ 0 := fun h0 ↦ pow_ne_zero 2 hσ.ne' (congrArg NNReal.toReal h0)
  change univariateGaussianMeasure μ σ = ProbabilityTheory.gaussianReal μ v
  rw [ProbabilityTheory.gaussianReal_of_var_ne_zero μ hv, univariateGaussianMeasure_def]
  congr 1; funext x
  rw [univariateGaussianDensity_eq_gaussianPDFReal, ProbabilityTheory.gaussianPDF_def]

/-- For `0 < σ`, `univariateGaussianMeasure μ σ` is a Borel probability measure on `ℝ`. -/
theorem isProbabilityMeasure_univariateGaussianMeasure {μ σ : ℝ} (hσ : 0 < σ) :
    IsProbabilityMeasure (univariateGaussianMeasure μ σ) := by
  rw [univariateGaussianMeasure_eq_gaussianReal hσ]
  exact ProbabilityTheory.instIsProbabilityMeasureGaussianReal μ (.mk (σ ^ 2) (sq_nonneg σ))

/-- Parameter identifiability of nondegenerate univariate Gaussian measures: for `0 < σ₁` and
`0 < σ₂`, equality of measures `univariateGaussianMeasure μ₁ σ₁ = univariateGaussianMeasure μ₂ σ₂`
implies `μ₁ = μ₂` and `σ₁ = σ₂`. -/
theorem univariateGaussianMeasure_injective {μ₁ σ₁ μ₂ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (heq : univariateGaussianMeasure μ₁ σ₁ = univariateGaussianMeasure μ₂ σ₂) :
    μ₁ = μ₂ ∧ σ₁ = σ₂ := by
  rw [univariateGaussianMeasure_eq_gaussianReal hσ₁,
    univariateGaussianMeasure_eq_gaussianReal hσ₂,
    ProbabilityTheory.gaussianReal_ext_iff] at heq
  rcases heq with ⟨rfl, hv⟩
  exact ⟨rfl, (sq_eq_sq₀ hσ₁.le hσ₂.le).mp (congrArg NNReal.toReal hv)⟩

/-- The family of nondegenerate univariate Gaussian distributions
`{univariateGaussianMeasure μ σ | μ : ℝ, σ > 0}` on `ℝ`. -/
def univariateGaussianFamily : Set (Measure ℝ) :=
  {P | ∃ (μ σ : ℝ), 0 < σ ∧ P = univariateGaussianMeasure μ σ}

/-- Explicit definition of `univariateGaussianFamily`. -/
theorem univariateGaussianFamily_def :
    univariateGaussianFamily =
      {P | ∃ (μ σ : ℝ), 0 < σ ∧ P = univariateGaussianMeasure μ σ} := by rfl

/-- `univariateGaussianFamily` coincides with the family of nondegenerate
`ProbabilityTheory.gaussianReal μ v` (`v ≠ 0`) measures on `ℝ`. -/
theorem univariateGaussianFamily_eq_gaussianReal :
    univariateGaussianFamily =
      {P | ∃ (μ : ℝ) (v : ℝ≥0), v ≠ 0 ∧ P = ProbabilityTheory.gaussianReal μ v} := by
  ext P; constructor
  · rintro ⟨μ, σ, hσ, rfl⟩
    refine ⟨μ, .mk (σ ^ 2) (sq_nonneg σ), ?_, univariateGaussianMeasure_eq_gaussianReal hσ⟩
    exact fun h0 ↦ pow_ne_zero 2 hσ.ne' (congrArg NNReal.toReal h0)
  · rintro ⟨μ, v, hv, rfl⟩
    have hv_pos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
    refine ⟨μ, Real.sqrt (v : ℝ), Real.sqrt_pos.mpr hv_pos, ?_⟩
    rw [univariateGaussianMeasure_eq_gaussianReal (Real.sqrt_pos.mpr hv_pos)]
    exact congrArg _ (Subtype.ext (Real.sq_sqrt hv_pos.le).symm)

private noncomputable def realEquivEuclideanFinOne : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) :=
  { ({ toFun := fun t ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t)
       invFun := fun y ↦ y 0
       left_inv := fun _ ↦ rfl
       right_inv := fun y ↦ by ext i; rw [Subsingleton.elim i 0]
       map_add' := fun _ _ ↦ by ext i; rfl
       map_smul' := fun _ _ ↦ by ext i; rfl } : ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 1)) with
    norm_map' := fun t ↦ by simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs] }

private theorem charFun_map_realEquivEuclideanFinOne (P : Measure ℝ)
    (ξ : EuclideanSpace ℝ (Fin 1)) :
    MeasureTheory.charFun (P.map realEquivEuclideanFinOne) ξ =
      MeasureTheory.charFun P (ξ 0) := by
  rw [MeasureTheory.charFun_apply, MeasureTheory.charFun_apply_real,
    integral_map realEquivEuclideanFinOne.continuous.aemeasurable (by fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  have hinner : ⟪realEquivEuclideanFinOne x, ξ⟫ = ξ 0 * x := by
    simp [realEquivEuclideanFinOne, PiLp.inner_apply]
  simp [hinner]

private theorem isMeasureLinearIndependent_real_of_holomorphic_zeroFree_charFun
    {calP : Set (Measure ℝ)} (hProb : ∀ P ∈ calP, IsProbabilityMeasure P)
    (hChar : ∀ P ∈ calP, ∃ F : ℂ → ℂ,
      Differentiable ℂ F ∧ (∀ z, F z ≠ 0) ∧
        ∀ ξ : ℝ, MeasureTheory.charFun P ξ = F (ξ : ℂ)) :
    IsMeasureLinearIndependent calP := by
  let e : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) :=
    realEquivEuclideanFinOne.toHomeomorph.toMeasurableEquiv
  rw [← IsMeasureLinearIndependent.image_map_of_measurableEquiv e]
  refine isMeasureLinearIndependent_of_holomorphic_zeroFree_charFun ?_ ?_
  · rintro _ ⟨P, hP, rfl⟩
    have : IsProbabilityMeasure P := hProb P hP
    exact isProbabilityMeasure_map_of_measurable P e.measurable
  · rintro _ ⟨P, hP, rfl⟩
    obtain ⟨F, hF_diff, hF_ne, hF_char⟩ := hChar P hP
    refine ⟨fun z ↦ F (z 0), hF_diff.comp (differentiable_apply 0),
      fun z ↦ hF_ne (z 0), fun ξ ↦ ?_⟩
    change MeasureTheory.charFun (P.map realEquivEuclideanFinOne) ξ =
      F (realToComplexEuclidean 1 ξ 0)
    rw [charFun_map_realEquivEuclideanFinOne, hF_char, realToComplexEuclidean_apply]

/-- **Linear independence of all one-dimensional Gaussian distributions (including degenerate Dirac
laws `v = 0`)**: the full range `Set.range (Function.uncurry ProbabilityTheory.gaussianReal)` is
linearly independent on `ℝ`. -/
theorem isMeasureLinearIndependent_gaussianReal_all :
    IsMeasureLinearIndependent (Set.range (Function.uncurry ProbabilityTheory.gaussianReal)) := by
  refine isMeasureLinearIndependent_real_of_holomorphic_zeroFree_charFun ?_ ?_
  · rintro _ ⟨⟨μ, v⟩, rfl⟩
    exact ProbabilityTheory.instIsProbabilityMeasureGaussianReal μ v
  · rintro _ ⟨⟨μ, v⟩, rfl⟩
    let F : ℂ → ℂ := fun z ↦ Complex.exp (z * (μ : ℂ) * Complex.I - (v : ℂ) * z ^ 2 / (2 : ℂ))
    have hF_diff : Differentiable ℂ F :=
      (((differentiable_id.mul_const (μ : ℂ)).mul_const Complex.I).sub
        (((differentiable_id.pow 2).const_mul (v : ℂ)).div_const (2 : ℂ))).cexp
    refine ⟨F, hF_diff, fun z ↦ Complex.exp_ne_zero _, fun ξ ↦ ?_⟩
    dsimp only [Function.uncurry, F]
    rw [ProbabilityTheory.charFun_gaussianReal]

/-- **Linear independence of univariate Gaussian distributions**: the family
`univariateGaussianFamily` of normal distributions on `ℝ` is linearly independent. -/
theorem isMeasureLinearIndependent_univariateGaussian :
    IsMeasureLinearIndependent univariateGaussianFamily := by
  refine isMeasureLinearIndependent_gaussianReal_all.mono ?_
  rintro _ ⟨μ, σ, hσ, rfl⟩
  exact ⟨(μ, .mk (σ ^ 2) (sq_nonneg σ)), (univariateGaussianMeasure_eq_gaussianReal hσ).symm⟩

/-- Mixture identifiability of `univariateGaussianFamily`. -/
theorem isIdentifiable_univariateGaussian :
    IsIdentifiable univariateGaussianFamily := by
  refine (isIdentifiable_iff_isMeasureLinearIndependent ?_).mpr
    isMeasureLinearIndependent_univariateGaussian
  rintro _ ⟨μ, σ, hσ, rfl⟩
  exact isProbabilityMeasure_univariateGaussianMeasure hσ

/-- **Linear independence of all multivariate Gaussian distributions on
`EuclideanSpace ℝ (Fin d)`**: the family of multivariate Gaussian measures
`ProbabilityTheory.multivariateGaussian m S` (with `S.PosSemidef`) is linearly independent. -/
theorem isMeasureLinearIndependent_multivariateGaussian_all (d : ℕ) :
    IsMeasureLinearIndependent
      {P | ∃ (m : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ),
        S.PosSemidef ∧ P = ProbabilityTheory.multivariateGaussian m S} := by
  refine isMeasureLinearIndependent_of_holomorphic_zeroFree_charFun ?_ ?_
  · rintro _ ⟨m, S, _, rfl⟩
    infer_instance
  · rintro _ ⟨m, S, hS, rfl⟩
    let q : (Fin d → ℂ) → ℂ := fun z ↦
      ((∑ i : Fin d, (m i : ℂ) * z i) * Complex.I) -
        (∑ i : Fin d, z i * ∑ j : Fin d, (S i j : ℂ) * z j) * (2⁻¹ : ℂ)
    have hq_diff : Differentiable ℂ q := by
      have h1 : Differentiable ℂ (fun z : Fin d → ℂ ↦
          (∑ i : Fin d, (m i : ℂ) * z i) * Complex.I) :=
        (Differentiable.fun_sum fun i _ ↦
          (differentiable_apply i).const_mul (m i : ℂ)).mul_const Complex.I
      have h2 : Differentiable ℂ (fun z : Fin d → ℂ ↦
          (∑ i : Fin d, z i * ∑ j : Fin d, (S i j : ℂ) * z j) * (2⁻¹ : ℂ)) :=
        (Differentiable.fun_sum fun i _ ↦
          (differentiable_apply i).mul
            (Differentiable.fun_sum fun j _ ↦
              (differentiable_apply j).const_mul (S i j : ℂ))).mul_const (2⁻¹ : ℂ)
      exact h1.sub h2
    refine ⟨fun z ↦ Complex.exp (q z), hq_diff.cexp, fun z ↦ Complex.exp_ne_zero _, fun ξ ↦ ?_⟩
    rw [ProbabilityTheory.charFun_multivariateGaussian hS ξ]
    congr 1
    have hinner : (⟪ξ, m⟫ : ℂ) = ∑ i : Fin d, (m i : ℂ) * (ξ i : ℂ) := by
      rw [PiLp.inner_apply]; push_cast
      exact Finset.sum_congr rfl fun i _ ↦ by simp
    have hquad : ((dotProduct (WithLp.ofLp ξ) (S.mulVec (WithLp.ofLp ξ)) : ℝ) : ℂ) =
        ∑ i : Fin d, (ξ i : ℂ) * ∑ j : Fin d, (S i j : ℂ) * (ξ j : ℂ) := by
      simp [Matrix.mulVec, dotProduct]
    dsimp only [q]
    rw [hinner, hquad, div_eq_mul_inv]; rfl

/-- Mixture identifiability of the family of multivariate Gaussian distributions on
`EuclideanSpace ℝ (Fin d)`. -/
theorem isIdentifiable_multivariateGaussian_all (d : ℕ) :
    IsIdentifiable
      {P | ∃ (m : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ),
        S.PosSemidef ∧ P = ProbabilityTheory.multivariateGaussian m S} := by
  refine (isIdentifiable_iff_isMeasureLinearIndependent ?_).mpr
    (isMeasureLinearIndependent_multivariateGaussian_all d)
  rintro _ ⟨m, S, _, rfl⟩
  infer_instance

/-! ### 4. Univariate Student-$t$ distributions and linear independence -/

/-- Normalizing constant $\Gamma((\nu + 1)/2) / (\sqrt{\nu\pi}\,\Gamma(\nu/2)\,\sigma)$ of the
location-scale univariate Student-$t$ distribution with `ν` degrees of freedom and scale `σ`. -/
noncomputable def univariateTNormConst (ν : ℕ) (σ : ℝ) : ℝ :=
  Real.Gamma (((ν : ℝ) + 1) / 2) /
    (Real.sqrt ((ν : ℝ) * Real.pi) * Real.Gamma ((ν : ℝ) / 2) * σ)

/-- Explicit formula for `univariateTNormConst`. -/
theorem univariateTNormConst_def (ν : ℕ) (σ : ℝ) :
    univariateTNormConst ν σ =
      Real.Gamma (((ν : ℝ) + 1) / 2) /
        (Real.sqrt ((ν : ℝ) * Real.pi) * Real.Gamma ((ν : ℝ) / 2) * σ) := by rfl

/-- For `1 ≤ ν` and `0 < σ`, the Student-$t$ normalizing constant `univariateTNormConst ν σ` is
strictly positive. -/
theorem univariateTNormConst_pos {ν : ℕ} (hν : 1 ≤ ν) {σ : ℝ} (hσ : 0 < σ) :
    0 < univariateTNormConst ν σ := by
  rw [univariateTNormConst_def, ← div_div]
  exact div_pos (TauCeti.Probability.studentT_const_pos (Nat.cast_pos.mpr hν)) hσ

/-- Location-scale univariate Student-$t$ density function
$c_{\nu,\sigma} (1 + (x - \mu)^2 / (\nu \sigma^2))^{-(\nu + 1)/2}$ on `ℝ`. -/
noncomputable def univariateTDensity (ν : ℕ) (μ σ x : ℝ) : ℝ :=
  univariateTNormConst ν σ *
    (1 + (x - μ) ^ 2 / ((ν : ℝ) * σ ^ 2)) ^ (-(((ν : ℝ) + 1) / 2))

/-- Explicit formula for `univariateTDensity`. -/
theorem univariateTDensity_def (ν : ℕ) (μ σ x : ℝ) :
    univariateTDensity ν μ σ x =
      univariateTNormConst ν σ *
        (1 + (x - μ) ^ 2 / ((ν : ℝ) * σ ^ 2)) ^ (-(((ν : ℝ) + 1) / 2)) := by rfl

/-- Bridge expressing `univariateTDensity ν μ σ x` (for `1 ≤ ν`) as the location-scale transform
`σ⁻¹ * TauCeti.Probability.studentTPDFReal (ν : ℝ) ((x - μ) / σ)`. -/
theorem univariateTDensity_eq_inv_mul_studentTPDFReal {ν : ℕ} (hν : 1 ≤ ν) (μ σ x : ℝ) :
    univariateTDensity ν μ σ x =
      σ⁻¹ * TauCeti.Probability.studentTPDFReal (ν : ℝ) ((x - μ) / σ) := by
  rw [univariateTDensity_def, univariateTNormConst_def,
    TauCeti.Probability.studentTPDFReal_of_pos (Nat.cast_pos.mpr hν)]
  have hsq : ((x - μ) / σ) ^ 2 / (ν : ℝ) = (x - μ) ^ 2 / ((ν : ℝ) * σ ^ 2) := by
    rw [div_pow, div_div, mul_comm (σ ^ 2) (ν : ℝ)]
  rw [hsq]; ring

/-- For `1 ≤ ν` and `0 < σ`, `univariateTDensity ν μ σ` is strictly positive everywhere on `ℝ`. -/
theorem univariateTDensity_pos {ν : ℕ} (hν : 1 ≤ ν) (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    0 < univariateTDensity ν μ σ x := by
  rw [univariateTDensity_eq_inv_mul_studentTPDFReal hν]
  exact mul_pos (inv_pos.mpr hσ) (TauCeti.Probability.studentTPDFReal_pos (Nat.cast_pos.mpr hν) _)

/-- For `1 ≤ ν` and `0 < σ`, `univariateTDensity ν μ σ` is continuous on `ℝ`. -/
theorem continuous_univariateTDensity {ν : ℕ} (hν : 1 ≤ ν) (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Continuous (univariateTDensity ν μ σ) := by
  have hν_pos : (0 : ℝ) < (ν : ℝ) := Nat.cast_pos.mpr hν
  rw [funext (fun x ↦ univariateTDensity_def ν μ σ x)]
  refine continuous_const.mul (Continuous.rpow_const ?_ fun x ↦ Or.inl (by positivity))
  exact continuous_const.add (((continuous_id.sub continuous_const).pow 2).div_const _)

/-- For `1 ≤ ν` and `0 < σ`, `univariateTDensity ν μ σ` is Lebesgue integrable on `ℝ`. -/
theorem integrable_univariateTDensity {ν : ℕ} (hν : 1 ≤ ν) (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Integrable (univariateTDensity ν μ σ) := by
  have hfn : univariateTDensity ν μ σ =
      fun x ↦ σ⁻¹ * TauCeti.Probability.studentTPDFReal (ν : ℝ) (σ⁻¹ * (x - μ)) := by
    funext x; rw [univariateTDensity_eq_inv_mul_studentTPDFReal hν, div_eq_inv_mul]
  rw [hfn]
  have hmul : Integrable (fun y : ℝ ↦ TauCeti.Probability.studentTPDFReal (ν : ℝ) (σ⁻¹ * y)) :=
    (TauCeti.Probability.integrable_studentTPDFReal (ν : ℝ)).comp_mul_left' (inv_ne_zero hσ.ne')
  exact (hmul.comp_sub_right μ).const_mul σ⁻¹

/-- Normalization `∫ x, univariateTDensity ν μ σ x = 1` for `1 ≤ ν` and `0 < σ`. -/
theorem integral_univariateTDensity_eq_one {ν : ℕ} (hν : 1 ≤ ν) (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ x, univariateTDensity ν μ σ x = 1 := by
  have hfn : (fun x ↦ univariateTDensity ν μ σ x) =
      fun x ↦ σ⁻¹ * TauCeti.Probability.studentTPDFReal (ν : ℝ) (σ⁻¹ * (x - μ)) := by
    funext x; rw [univariateTDensity_eq_inv_mul_studentTPDFReal hν, div_eq_inv_mul]
  rw [hfn, integral_const_mul,
    integral_sub_right_eq_self
      (fun y : ℝ ↦ TauCeti.Probability.studentTPDFReal (ν : ℝ) (σ⁻¹ * y)) μ,
    Measure.integral_comp_mul_left _ σ⁻¹, inv_inv, abs_of_pos hσ, smul_eq_mul,
    TauCeti.Probability.integral_studentTPDFReal (Nat.cast_pos.mpr hν),
    mul_one, inv_mul_cancel₀ hσ.ne']

/-- Univariate Student-$t$ Borel measure on `ℝ` with `ν` degrees of freedom, location `μ`, and
scale `σ`. -/
noncomputable def univariateTMeasure (ν : ℕ) (μ σ : ℝ) : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (univariateTDensity ν μ σ x))

/-- Explicit `withDensity` unfolding of `univariateTMeasure`. -/
theorem univariateTMeasure_def (ν : ℕ) (μ σ : ℝ) :
    univariateTMeasure ν μ σ =
      volume.withDensity (fun x ↦ ENNReal.ofReal (univariateTDensity ν μ σ x)) := by rfl

/-- Real-valued set evaluation `(univariateTMeasure ν μ σ).real B = ∫ x in B, univariateTDensity …`
for `1 ≤ ν` and `0 < σ`. -/
theorem univariateTMeasure_real_apply {ν : ℕ} (hν : 1 ≤ ν) (μ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (B : Set ℝ) :
    (univariateTMeasure ν μ σ).real B = ∫ x in B, univariateTDensity ν μ σ x := by
  have hnn : ∀ x, 0 ≤ univariateTDensity ν μ σ x :=
    fun x ↦ (univariateTDensity_pos hν μ hσ x).le
  rw [univariateTMeasure_def, Measure.real_def, withDensity_apply' _ B,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_univariateTDensity hν μ hσ).integrableOn
      (ae_of_all _ hnn),
    ENNReal.toReal_ofReal (integral_nonneg hnn)]

/-- Location-scale pushforward representation: for `1 ≤ ν` and `0 < σ`, `univariateTMeasure ν μ σ`
is the pushforward of `TauCeti.Probability.studentTMeasure (ν : ℝ)` along `z ↦ μ + σ * z`. -/
theorem univariateTMeasure_eq_map_studentTMeasure {ν : ℕ} (hν : 1 ≤ ν) (μ : ℝ)
    {σ : ℝ} (hσ : 0 < σ) :
    univariateTMeasure ν μ σ =
      (TauCeti.Probability.studentTMeasure (ν : ℝ)).map (fun z ↦ μ + σ * z) := by
  have hstd_prob : IsProbabilityMeasure (TauCeti.Probability.studentTMeasure (ν : ℝ)) :=
    TauCeti.Probability.isProbabilityMeasure_studentTMeasure (Nat.cast_pos.mpr hν)
  have haff_meas : Measurable (fun z : ℝ ↦ μ + σ * z) := by fun_prop
  have hlhs_fin : IsFiniteMeasure (univariateTMeasure ν μ σ) := by
    refine ⟨?_⟩
    rw [univariateTMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_univariateTDensity hν μ hσ)
        (ae_of_all _ fun x ↦ (univariateTDensity_pos hν μ hσ x).le),
      integral_univariateTDensity_eq_one hν μ hσ]
    exact ENNReal.ofReal_lt_top
  have hrhs_prob :
      IsProbabilityMeasure
        ((TauCeti.Probability.studentTMeasure (ν : ℝ)).map (fun z ↦ μ + σ * z)) :=
    isProbabilityMeasure_map_of_measurable _ haff_meas
  ext B hB
  let preB : Set ℝ := (fun z : ℝ ↦ μ + σ * z) ⁻¹' B
  let g : ℝ → ℝ := preB.indicator (TauCeti.Probability.studentTPDFReal (ν : ℝ))
  have hind_eq : ∀ x : ℝ,
      B.indicator (univariateTDensity ν μ σ) x = σ⁻¹ * g (σ⁻¹ * (x - μ)) := by
    intro x
    have hmem : σ⁻¹ * (x - μ) ∈ preB ↔ x ∈ B := by
      change μ + σ * (σ⁻¹ * (x - μ)) ∈ B ↔ x ∈ B
      rw [← mul_assoc, mul_inv_cancel₀ hσ.ne', one_mul, add_sub_cancel]
    by_cases hx : x ∈ B
    · simp only [g, Set.indicator_of_mem hx, Set.indicator_of_mem (hmem.mpr hx)]
      rw [univariateTDensity_eq_inv_mul_studentTPDFReal hν, div_eq_inv_mul]
    · simp [g, Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hmem.mp hx)]
  have hreal_eq :
      (univariateTMeasure ν μ σ).real B =
        (((TauCeti.Probability.studentTMeasure (ν : ℝ)).map (fun z ↦ μ + σ * z))).real B := by
    rw [univariateTMeasure_real_apply hν μ hσ B, ← integral_indicator hB,
      Measure.real_def, Measure.map_apply haff_meas hB, ← Measure.real_def,
      TauCeti.Probability.measureReal_studentTMeasure preB, ← integral_indicator (haff_meas hB)]
    simp_rw [hind_eq]
    rw [integral_const_mul, integral_sub_right_eq_self (fun y : ℝ ↦ g (σ⁻¹ * y)) μ,
      Measure.integral_comp_mul_left g σ⁻¹, inv_inv, abs_of_pos hσ, smul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hσ.ne', one_mul]
  rw [← ENNReal.ofReal_toReal (measure_ne_top (univariateTMeasure ν μ σ) B),
    ← ENNReal.ofReal_toReal
      (measure_ne_top ((TauCeti.Probability.studentTMeasure (ν : ℝ)).map (fun z ↦ μ + σ * z)) B)]
  exact congrArg ENNReal.ofReal hreal_eq

/-- For `1 ≤ ν` and `0 < σ`, `univariateTMeasure ν μ σ` is a Borel probability measure on `ℝ`. -/
theorem isProbabilityMeasure_univariateTMeasure {ν : ℕ} (hν : 1 ≤ ν) (μ : ℝ)
    {σ : ℝ} (hσ : 0 < σ) :
    IsProbabilityMeasure (univariateTMeasure ν μ σ) := by
  have : IsProbabilityMeasure (TauCeti.Probability.studentTMeasure (ν : ℝ)) :=
    TauCeti.Probability.isProbabilityMeasure_studentTMeasure (Nat.cast_pos.mpr hν)
  rw [univariateTMeasure_eq_map_studentTMeasure hν μ hσ]
  exact isProbabilityMeasure_map_of_measurable _ (by fun_prop)

/-- For `1 < ν` and `0 < σ`, the identity map on `ℝ` is integrable under
`univariateTMeasure ν μ σ`. -/
theorem integrable_id_univariateTMeasure {ν : ℕ} (hν : 1 < ν) (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Integrable id (univariateTMeasure ν μ σ) := by
  have hν1 : 1 ≤ ν := by omega
  have hν_pos : (0 : ℝ) < (ν : ℝ) := Nat.cast_pos.mpr hν1
  have : IsProbabilityMeasure (TauCeti.Probability.studentTMeasure (ν : ℝ)) :=
    TauCeti.Probability.isProbabilityMeasure_studentTMeasure hν_pos
  rw [univariateTMeasure_eq_map_studentTMeasure hν1 μ hσ,
    integrable_map_measure aestronglyMeasurable_id (by fun_prop)]
  exact (integrable_const μ).add
    (((TauCeti.Probability.integrable_id_studentTMeasure_iff hν_pos).mpr
      (by exact_mod_cast hν)).const_mul σ)

/-- For `1 < ν` and `0 < σ`, the mean of `univariateTMeasure ν μ σ` equals `μ`. -/
theorem integral_id_univariateTMeasure {ν : ℕ} (hν : 1 < ν) (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ x, x ∂univariateTMeasure ν μ σ = μ := by
  have hν1 : 1 ≤ ν := by omega
  have hν_pos : (0 : ℝ) < (ν : ℝ) := Nat.cast_pos.mpr hν1
  have : IsProbabilityMeasure (TauCeti.Probability.studentTMeasure (ν : ℝ)) :=
    TauCeti.Probability.isProbabilityMeasure_studentTMeasure hν_pos
  have hid : Integrable (fun z : ℝ ↦ z) (TauCeti.Probability.studentTMeasure (ν : ℝ)) :=
    (TauCeti.Probability.integrable_id_studentTMeasure_iff hν_pos).mpr (by exact_mod_cast hν)
  rw [univariateTMeasure_eq_map_studentTMeasure hν1 μ hσ,
    integral_map (by fun_prop) (f := fun x : ℝ ↦ x) (by fun_prop),
    integral_add (integrable_const μ) (hid.const_mul σ),
    integral_const, probReal_univ, one_smul, integral_const_mul,
    TauCeti.Probability.integral_id_studentTMeasure, mul_zero, add_zero]

/-- For `2 < ν` and `0 < σ`, the variance of `univariateTMeasure ν μ σ` equals
`σ ^ 2 * ν / (ν - 2)`. -/
theorem variance_id_univariateTMeasure {ν : ℕ} (hν : 2 < ν) (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ProbabilityTheory.variance id (univariateTMeasure ν μ σ) =
      σ ^ 2 * (ν : ℝ) / ((ν : ℝ) - 2) := by
  have hν1 : 1 ≤ ν := by omega
  have : IsProbabilityMeasure (TauCeti.Probability.studentTMeasure (ν : ℝ)) :=
    TauCeti.Probability.isProbabilityMeasure_studentTMeasure (Nat.cast_pos.mpr hν1)
  rw [univariateTMeasure_eq_map_studentTMeasure hν1 μ hσ,
    ProbabilityTheory.variance_map measurable_id.aemeasurable (by fun_prop)]
  change ProbabilityTheory.variance (fun z : ℝ ↦ μ + σ * z)
    (TauCeti.Probability.studentTMeasure (ν : ℝ)) = _
  rw [ProbabilityTheory.variance_const_add (by fun_prop) μ,
    ProbabilityTheory.variance_const_mul σ (fun z : ℝ ↦ z) _,
    show (fun z : ℝ ↦ z) = id from rfl,
    TauCeti.Probability.variance_id_studentTMeasure (by exact_mod_cast hν), mul_div_assoc]

/-- The family of univariate Student-$t$ distributions
`{univariateTMeasure ν μ σ | ν ≥ 1, μ : ℝ, σ > 0}` on `ℝ`. -/
def univariateTFamily : Set (Measure ℝ) :=
  {P | ∃ (ν : ℕ) (μ σ : ℝ), 1 ≤ ν ∧ 0 < σ ∧ P = univariateTMeasure ν μ σ}

/-- Explicit definition of `univariateTFamily`. -/
theorem univariateTFamily_def :
    univariateTFamily =
      {P | ∃ (ν : ℕ) (μ σ : ℝ), 1 ≤ ν ∧ 0 < σ ∧ P = univariateTMeasure ν μ σ} := by
  rfl

private theorem eq_zero_of_continuous_of_forall_setIntegral_eq_zero {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_int : Integrable f)
    (hset : ∀ B : Set ℝ, MeasurableSet B → ∫ x in B, f x = 0) (x₀ : ℝ) :
    f x₀ = 0 := by
  have haux : ∀ {g : ℝ → ℝ}, Continuous g → Integrable g →
      (∀ B : Set ℝ, MeasurableSet B → ∫ x in B, g x = 0) → 0 < g x₀ → False := by
    intro g hg_cont hg_int hg_set hg_pos
    have hev : ∀ᶠ x in 𝓝 x₀, g x₀ / 2 ≤ g x :=
      hg_cont.continuousAt.eventually (Ici_mem_nhds (half_lt_self hg_pos))
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff.mp hev
    let I : Set ℝ := Set.Icc (x₀ - δ / 2) (x₀ + δ / 2)
    have hle_on : ∀ x ∈ I, g x₀ / 2 ≤ g x := fun x hx ↦ by
      apply hball
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ g x₀ / 2) I := by
      refine integrableOn_const (hs := ?_)
      rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
    have hmono := setIntegral_mono_on hconst_int hg_int.integrableOn measurableSet_Icc hle_on
    rw [hg_set I measurableSet_Icc, setIntegral_const, Measure.real_def, Real.volume_Icc,
      show x₀ + δ / 2 - (x₀ - δ / 2) = δ by ring, ENNReal.toReal_ofReal hδ_pos.le,
      smul_eq_mul] at hmono
    linarith [mul_pos hδ_pos (half_pos hg_pos)]
  by_contra hx₀
  rcases lt_or_gt_of_ne hx₀ with hlt | hgt
  · refine haux (g := fun x ↦ -f x) hf_cont.neg hf_int.neg (fun B hB ↦ ?_) (neg_pos.mpr hlt)
    rw [integral_neg, hset B hB, neg_zero]
  · exact haux hf_cont hf_int hset hgt

private theorem forall_sum_smul_univariateTDensity_eq_zero_of_measureReal {n : ℕ}
    {ν : Fin n → ℕ} {μ σ lam : Fin n → ℝ} (hν : ∀ j, 1 ≤ ν j) (hσ : ∀ j, 0 < σ j)
    (hsum : ∀ B : Set ℝ, MeasurableSet B →
      ∑ j, lam j * (univariateTMeasure (ν j) (μ j) (σ j)).real B = 0) :
    ∀ x : ℝ, ∑ j, lam j * univariateTDensity (ν j) (μ j) (σ j) x = 0 := by
  refine eq_zero_of_continuous_of_forall_setIntegral_eq_zero
    (continuous_finsetSum _ fun j _ ↦
      continuous_const.mul (continuous_univariateTDensity (hν j) (μ j) (hσ j)))
    (integrable_finsetSum _ fun j _ ↦
      (integrable_univariateTDensity (hν j) (μ j) (hσ j)).const_mul (lam j))
    fun B hB ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦
    ((integrable_univariateTDensity (hν j) (μ j) (hσ j)).const_mul (lam j)).integrableOn]
  simp_rw [integral_const_mul, ← univariateTMeasure_real_apply (hν _) (μ _) (hσ _) B]
  exact hsum B hB

private noncomputable def tQuadPoly (μ b : ℝ) (z : ℂ) : ℂ :=
  1 + (z - (μ : ℂ)) ^ 2 / ((b : ℂ) ^ 2)

private theorem ofReal_add_ofReal_mul_I_re (a c : ℝ) :
    ((a : ℂ) + (c : ℂ) * Complex.I).re = a := by simp

private theorem ofReal_add_ofReal_mul_I_im (a c : ℝ) :
    ((a : ℂ) + (c : ℂ) * Complex.I).im = c := by simp

private theorem tQuadPoly_eq_re_im (μ b : ℝ) (z : ℂ) :
    tQuadPoly μ b z =
      ((1 + ((z.re - μ) ^ 2 - z.im ^ 2) / b ^ 2 : ℝ) : ℂ) +
        ((2 * (z.re - μ) * z.im / b ^ 2 : ℝ) : ℂ) * Complex.I := by
  have hz : z - (μ : ℂ) = ((z.re - μ : ℝ) : ℂ) + (z.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  have hsq : (z - (μ : ℂ)) ^ 2 =
      (((z.re - μ) ^ 2 - z.im ^ 2 : ℝ) : ℂ) + ((2 * (z.re - μ) * z.im : ℝ) : ℂ) * Complex.I := by
    rw [hz]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  rw [tQuadPoly, hsq, show ((b : ℂ) ^ 2) = ((b ^ 2 : ℝ) : ℂ) by norm_cast]; push_cast; ring

private theorem tQuadPoly_re (μ b : ℝ) (z : ℂ) :
    (tQuadPoly μ b z).re = 1 + ((z.re - μ) ^ 2 - z.im ^ 2) / b ^ 2 := by
  rw [tQuadPoly_eq_re_im, ofReal_add_ofReal_mul_I_re]

private theorem tQuadPoly_im (μ b : ℝ) (z : ℂ) :
    (tQuadPoly μ b z).im = 2 * (z.re - μ) * z.im / b ^ 2 := by
  rw [tQuadPoly_eq_re_im, ofReal_add_ofReal_mul_I_im]

private theorem tQuadPoly_mem_slitPlane_of_abs_im_lt {μ b : ℝ} (hb : 0 < b) {z : ℂ}
    (him : |z.im| < b) :
    tQuadPoly μ b z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]; left
  have him_sq : z.im ^ 2 < b ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hb])
  have hb2 : 0 < b ^ 2 := sq_pos_of_pos hb
  rw [tQuadPoly_re, show 1 + ((z.re - μ) ^ 2 - z.im ^ 2) / b ^ 2 =
      (b ^ 2 + ((z.re - μ) ^ 2 - z.im ^ 2)) / b ^ 2 by field_simp [hb2.ne']]
  exact div_pos (by nlinarith [sq_nonneg (z.re - μ)]) hb2

private theorem tQuadPoly_mem_slitPlane_of_re_ne {μ b : ℝ} (hb : 0 < b) {z : ℂ}
    (hre : z.re ≠ μ) :
    tQuadPoly μ b z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases him0 : z.im = 0
  · left; rw [tQuadPoly_re, him0, zero_pow two_ne_zero, sub_zero]; positivity
  · right; rw [tQuadPoly_im]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (sub_ne_zero.mpr hre)) him0)
      (pow_ne_zero 2 hb.ne')

private theorem tendsto_sum_finset {α ι : Type*} {l : Filter α} (s : Finset ι) (f : ι → α → ℂ)
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 0)) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    simpa using (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem false_of_sum_smul_univariateTDensity_eq_zero {n : ℕ} (hn : 1 ≤ n)
    {ν : Fin n → ℕ} {μ σ lam : Fin n → ℝ}
    (hν : ∀ j, 1 ≤ ν j) (hσ : ∀ j, 0 < σ j)
    (hdist : Function.Injective (fun j ↦ (ν j, μ j, σ j)))
    (hlam : ∀ j, lam j ≠ 0)
    (hsum : ∀ x : ℝ, ∑ j, lam j * univariateTDensity (ν j) (μ j) (σ j) x = 0) :
    False := by
  classical
  let b : Fin n → ℝ := fun j ↦ Real.sqrt (ν j : ℝ) * σ j
  have hb_pos : ∀ j, 0 < b j := fun j ↦
    mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hν j))) (hσ j)
  have hb_sq : ∀ j, (b j) ^ 2 = (ν j : ℝ) * (σ j) ^ 2 := fun j ↦ by
    dsimp only [b]; rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg (ν j))]
  let j₀ : Fin n := ⟨0, hn⟩
  let μs : ℝ := μ j₀
  let S₁ : Finset (Fin n) := Finset.univ.filter fun j ↦ μ j = μs
  obtain ⟨j₁, hj₁_S₁, hj₁_min⟩ := Finset.exists_min_image S₁ b ⟨j₀, by simp [S₁, μs]⟩
  let bs : ℝ := b j₁
  have hbs_pos : 0 < bs := hb_pos j₁
  have hj₁_μ : μ j₁ = μs := (Finset.mem_filter.mp hj₁_S₁).2
  have hbs_le : ∀ j : Fin n, μ j = μs → bs ≤ b j :=
    fun j hj ↦ hj₁_min j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
  let S₂ : Finset (Fin n) := Finset.univ.filter fun j ↦ μ j = μs ∧ b j = bs
  obtain ⟨js, hjs_S₂, hjs_max⟩ :=
    Finset.exists_max_image S₂ ν ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, hj₁_μ, rfl⟩⟩
  have hjs_μ : μ js = μs := (Finset.mem_filter.mp hjs_S₂).2.1
  have hjs_b : b js = bs := (Finset.mem_filter.mp hjs_S₂).2.2
  have hν_lt_of_same : ∀ j : Fin n, j ≠ js → μ j = μs → b j = bs → ν j < ν js := by
    intro j hj hμj hbj
    have hle : ν j ≤ ν js := hjs_max j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hμj, hbj⟩)
    refine lt_of_le_of_ne hle fun hν_eq ↦ hj (hdist ?_)
    have hsqrt_ne : Real.sqrt (ν j : ℝ) ≠ 0 :=
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hν j))).ne'
    have hσ_eq : σ j = σ js := by
      have hbeq : Real.sqrt (ν j : ℝ) * σ j = Real.sqrt (ν js : ℝ) * σ js := hbj.trans hjs_b.symm
      rw [hν_eq] at hbeq
      exact mul_left_cancel₀ (hν_eq ▸ hsqrt_ne) hbeq
    exact Prod.ext hν_eq (Prod.ext (hμj.trans hjs_μ.symm) hσ_eq)
  obtain ⟨jmin, -, hjmin⟩ := Finset.exists_min_image Finset.univ b ⟨j₀, Finset.mem_univ j₀⟩
  let bmin : ℝ := b jmin
  have hbmin_pos : 0 < bmin := hb_pos jmin
  have hbmin_le : ∀ j : Fin n, bmin ≤ b j := fun j ↦ hjmin j (Finset.mem_univ j)
  let D : Finset ℝ :=
    insert 1 ((Finset.univ.filter fun j : Fin n ↦ μ j ≠ μs).image fun j ↦ |μ j - μs|)
  let δ : ℝ := D.min' (Finset.insert_nonempty _ _)
  have hδ_pos : 0 < δ := by
    rw [Finset.lt_min'_iff]
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr_img
    · exact zero_lt_one
    · rcases Finset.mem_image.mp hr_img with ⟨j, hj_f, rfl⟩
      exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hj_f).2)
  have hδ_le : ∀ j : Fin n, μ j ≠ μs → δ ≤ |μ j - μs| := fun j hne ↦
    Finset.min'_le D |μ j - μs| (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩, rfl⟩))
  let W₁ : Set ℂ := {z : ℂ | |z.im| < bmin}
  let W₂ : Set ℂ := {z : ℂ | |z.re - μs| < δ ∧ |z.im| < bs}
  let W : Set ℂ := W₁ ∪ W₂
  have hW_open : IsOpen W :=
    (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const).union
      ((isOpen_lt (continuous_abs.comp (Complex.continuous_re.sub continuous_const))
        continuous_const).inter
        (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const))
  have hW₁_conv : Convex ℝ W₁ := by
    have hpre : W₁ = Complex.imCLM.toLinearMap ⁻¹' Set.Ioo (-bmin) bmin := by
      ext z; simp [W₁, abs_lt]
    rw [hpre]
    exact (convex_Ioo (-bmin) bmin).linear_preimage Complex.imCLM.toLinearMap
  have hW₂_conv : Convex ℝ W₂ := by
    have hpre : W₂ =
        (Complex.reCLM.toLinearMap ⁻¹' Set.Ioo (μs - δ) (μs + δ)) ∩
          (Complex.imCLM.toLinearMap ⁻¹' Set.Ioo (-bs) bs) := by
      ext z
      change (|z.re - μs| < δ ∧ |z.im| < bs) ↔
        (μs - δ < z.re ∧ z.re < μs + δ) ∧ (-bs < z.im ∧ z.im < bs)
      rw [abs_lt, abs_lt]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨by linarith, by linarith⟩, h3⟩,
        fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨by linarith, by linarith⟩, h3⟩⟩
    rw [hpre]
    exact ((convex_Ioo (μs - δ) (μs + δ)).linear_preimage Complex.reCLM.toLinearMap).inter
      ((convex_Ioo (-bs) bs).linear_preimage Complex.imCLM.toLinearMap)
  have hμs_W₁ : (μs : ℂ) ∈ W₁ := by simp [W₁, hbmin_pos]
  have hμs_W₂ : (μs : ℂ) ∈ W₂ := by simp [W₂, hδ_pos, hbs_pos]
  have hW_pre : IsPreconnected W :=
    IsPreconnected.union (μs : ℂ) hμs_W₁ hμs_W₂ hW₁_conv.isPreconnected hW₂_conv.isPreconnected
  have hQ_slit : ∀ (j : Fin n), ∀ z ∈ W, tQuadPoly (μ j) (b j) z ∈ Complex.slitPlane := by
    intro j z hz
    rcases hz with hz₁ | ⟨hz_re, hz_im⟩
    · exact tQuadPoly_mem_slitPlane_of_abs_im_lt (hb_pos j) (lt_of_lt_of_le hz₁ (hbmin_le j))
    · by_cases hμ_eq : μ j = μs
      · exact tQuadPoly_mem_slitPlane_of_abs_im_lt (hb_pos j)
          (lt_of_lt_of_le hz_im (hbs_le j hμ_eq))
      · refine tQuadPoly_mem_slitPlane_of_re_ne (hb_pos j) fun hre_eq ↦ ?_
        have hlt : |μ j - μs| < δ := by simpa [hre_eq] using hz_re
        exact not_lt_of_ge (hδ_le j hμ_eq) hlt
  let p : Fin n → ℝ := fun j ↦ ((ν j : ℝ) + 1) / 2
  let cNorm : Fin n → ℝ := fun j ↦ univariateTNormConst (ν j) (σ j)
  let F : Fin n → ℂ → ℂ := fun j z ↦
    (cNorm j : ℂ) * (tQuadPoly (μ j) (b j) z) ^ (-(p j : ℂ))
  let G : ℂ → ℂ := fun z ↦ ∑ j : Fin n, (lam j : ℂ) * F j z
  have hQ_diff : ∀ j, Differentiable ℂ (tQuadPoly (μ j) (b j)) := fun j ↦
    (((differentiable_id.sub_const (μ j : ℂ)).pow 2).div_const ((b j : ℂ) ^ 2)).const_add 1
  have hF_diffOn : ∀ j, DifferentiableOn ℂ (F j) W := fun j ↦
    (((hQ_diff j).differentiableOn).cpow_const (hQ_slit j)).const_mul (cNorm j : ℂ)
  have hG_an : AnalyticOnNhd ℂ G W :=
    (DifferentiableOn.fun_sum fun j _ ↦ (hF_diffOn j).const_mul (lam j : ℂ)).analyticOnNhd hW_open
  have hG_real : ∀ x : ℝ, G (x : ℂ) = 0 := by
    intro x
    have hF_real : ∀ j : Fin n, F j (x : ℂ) = (univariateTDensity (ν j) (μ j) (σ j) x : ℂ) := by
      intro j
      have hbase_nn : 0 ≤ 1 + (x - μ j) ^ 2 / (b j) ^ 2 := by positivity
      have hQ_real : tQuadPoly (μ j) (b j) (x : ℂ) =
          ((1 + (x - μ j) ^ 2 / (b j) ^ 2 : ℝ) : ℂ) := by simp [tQuadPoly]
      dsimp only [F, cNorm, p]
      rw [hQ_real, show -((((ν j : ℝ) + 1) / 2 : ℝ) : ℂ) = (((-((ν j : ℝ) + 1) / 2) : ℝ) : ℂ) by
          push_cast; ring,
        ← Complex.ofReal_cpow hbase_nn, ← Complex.ofReal_mul]
      congr 1
      rw [univariateTDensity_def, hb_sq j]; ring_nf
    calc G (x : ℂ)
        = ∑ j : Fin n, ((lam j * univariateTDensity (ν j) (μ j) (σ j) x : ℝ) : ℂ) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hF_real j, Complex.ofReal_mul]
      _ = ((∑ j : Fin n, lam j * univariateTDensity (ν j) (μ j) (σ j) x : ℝ) : ℂ) := by
          push_cast; rfl
      _ = 0 := by rw [hsum x, Complex.ofReal_zero]
  have hG_zero_W : ∀ z ∈ W, G z = 0 := fun z hz ↦
    hG_an.eqOn_zero_of_preconnected_of_frequently_eq_zero hW_pre (Or.inl hμs_W₁)
      (frequently_eq_zero_of_forall_real μs hG_real) hz
  let yseq : ℕ → ℝ := fun m ↦ bs - bs / ((m : ℝ) + 2)
  have hy_pos : ∀ m : ℕ, 0 < yseq m := fun m ↦ by
    have hgt1 : (1 : ℝ) < (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    dsimp only [yseq]; linarith [div_lt_self hbs_pos hgt1]
  have hy_lt : ∀ m : ℕ, yseq m < bs := fun m ↦ by
    have hgt0 : (0 : ℝ) < (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    dsimp only [yseq]; linarith [div_pos hbs_pos hgt0]
  have hy_tend : Tendsto yseq atTop (𝓝 bs) := by
    have hshift : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (((m + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat 1).mpr tendsto_one_div_add_atTop_nhds_zero_nat
    have heq_fn : yseq = fun m : ℕ ↦ bs - bs * (1 / (((m + 1 : ℕ) : ℝ) + 1)) := by
      funext m; dsimp only [yseq]; push_cast; ring
    rw [heq_fn]; simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hshift)
  let r : ℝ → ℝ := fun y ↦ 1 - y ^ 2 / bs ^ 2
  have hr_pos : ∀ m : ℕ, 0 < r (yseq m) := fun m ↦ by
    have habs : |yseq m| < |bs| := by
      rw [abs_of_pos (hy_pos m), abs_of_pos hbs_pos]; exact hy_lt m
    have hlt1 : (yseq m) ^ 2 / bs ^ 2 < 1 :=
      (div_lt_one (sq_pos_of_pos hbs_pos)).mpr (sq_lt_sq.mpr habs)
    dsimp only [r]; linarith
  have hr_tend : Tendsto (fun m : ℕ ↦ r (yseq m)) atTop (𝓝 0) := by
    have hcont : Continuous r := continuous_const.sub ((continuous_id.pow 2).div_const (bs ^ 2))
    have hlim := hcont.continuousAt.tendsto.comp hy_tend
    have hr_bs : r bs = 0 := by
      dsimp only [r]; rw [div_self (pow_ne_zero 2 hbs_pos.ne'), sub_self]
    rwa [hr_bs] at hlim
  let φ : ℕ → ℝ := fun m ↦ (r (yseq m)) ^ (p js)
  have hp_pos : ∀ j, 0 < p j := fun j ↦ by
    dsimp only [p]; linarith [Nat.cast_nonneg (α := ℝ) (ν j)]
  have hφ_tend : Tendsto (fun m ↦ (φ m : ℂ)) atTop (𝓝 0) := by
    have hreal_tend : Tendsto φ atTop (𝓝 ((0 : ℝ) ^ (p js))) :=
      (Real.continuousAt_rpow_const 0 (p js) (Or.inr (hp_pos js).le)).tendsto.comp hr_tend
    rw [Real.zero_rpow (hp_pos js).ne'] at hreal_tend
    simpa using tendsto_complex_ofReal hreal_tend
  let zseq : ℕ → ℂ := fun m ↦ (μs : ℂ) + (yseq m : ℂ) * Complex.I
  have hz_mem_W : ∀ m : ℕ, zseq m ∈ W := fun m ↦ Or.inr (by
    change |(zseq m).re - μs| < δ ∧ |(zseq m).im| < bs
    have hre : (zseq m).re = μs := by simp [zseq]
    have him : (zseq m).im = yseq m := by simp [zseq]
    rw [hre, sub_self, abs_zero, him, abs_of_pos (hy_pos m)]
    exact ⟨hδ_pos, hy_lt m⟩)
  have hQ_on_axis : ∀ {j : Fin n}, μ j = μs → b j = bs → ∀ m : ℕ,
      tQuadPoly (μ j) (b j) (zseq m) = (r (yseq m) : ℂ) := by
    intro j hμj hbj m
    dsimp only [tQuadPoly, zseq, r]
    rw [hμj, hbj, show (μs : ℂ) + (yseq m : ℂ) * Complex.I - (μs : ℂ) =
        (yseq m : ℂ) * Complex.I by ring, mul_pow, Complex.I_sq]
    push_cast; ring
  have hterm_js : ∀ m : ℕ,
      (φ m : ℂ) * ((lam js : ℂ) * F js (zseq m)) = ((lam js * cNorm js : ℝ) : ℂ) := by
    intro m
    dsimp only [F, φ]
    rw [hQ_on_axis hjs_μ hjs_b m,
      show -(p js : ℂ) = ((-p js : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (hr_pos m).le]
    have hrpow : (r (yseq m)) ^ (p js) * (r (yseq m)) ^ (-p js) = 1 := by
      rw [← Real.rpow_add (hr_pos m), add_neg_cancel, Real.rpow_zero]
    calc (((r (yseq m)) ^ (p js) : ℝ) : ℂ) *
          ((lam js : ℂ) * ((cNorm js : ℂ) * (((r (yseq m)) ^ (-p js) : ℝ) : ℂ)))
        = ((lam js * cNorm js * ((r (yseq m)) ^ (p js) * (r (yseq m)) ^ (-p js)) : ℝ) : ℂ) := by
          simp only [Complex.ofReal_mul]; ring
      _ = ((lam js * cNorm js : ℝ) : ℂ) := by rw [hrpow, mul_one]
  have hterm_other : ∀ j ∈ Finset.univ.erase js,
      Tendsto (fun m : ℕ ↦ (φ m : ℂ) * ((lam j : ℂ) * F j (zseq m))) atTop (𝓝 0) := by
    intro j hj
    have hj_ne : j ≠ js := Finset.ne_of_mem_erase hj
    by_cases hsame : μ j = μs ∧ b j = bs
    · rcases hsame with ⟨hμj, hbj⟩
      have hν_lt : ν j < ν js := hν_lt_of_same j hj_ne hμj hbj
      let q : ℝ := p js - p j
      have hq_pos : 0 < q := by
        dsimp only [q, p]
        linarith [show (ν j : ℝ) < (ν js : ℝ) by exact_mod_cast hν_lt]
      have hterm_eq : (fun m : ℕ ↦ (φ m : ℂ) * ((lam j : ℂ) * F j (zseq m))) =
          fun m : ℕ ↦ ((lam j * cNorm j * (r (yseq m)) ^ q : ℝ) : ℂ) := by
        funext m
        dsimp only [F, φ, q]
        rw [hQ_on_axis hμj hbj m,
          show -(p j : ℂ) = ((-p j : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_cpow (hr_pos m).le]
        have hrpow : (r (yseq m)) ^ (p js) * (r (yseq m)) ^ (-p j) =
            (r (yseq m)) ^ (p js - p j) := by
          rw [← Real.rpow_add (hr_pos m), sub_eq_add_neg]
        calc (((r (yseq m)) ^ (p js) : ℝ) : ℂ) *
              ((lam j : ℂ) * ((cNorm j : ℂ) * (((r (yseq m)) ^ (-p j) : ℝ) : ℂ)))
            = ((lam j * cNorm j * ((r (yseq m)) ^ (p js) * (r (yseq m)) ^ (-p j)) : ℝ) : ℂ) := by
              simp only [Complex.ofReal_mul]; ring
          _ = ((lam j * cNorm j * (r (yseq m)) ^ (p js - p j) : ℝ) : ℂ) := by rw [hrpow]
      rw [hterm_eq]
      have hq_tend : Tendsto (fun m : ℕ ↦ (r (yseq m)) ^ q) atTop (𝓝 ((0 : ℝ) ^ q)) :=
        (Real.continuousAt_rpow_const 0 q (Or.inr hq_pos.le)).tendsto.comp hr_tend
      rw [Real.zero_rpow hq_pos.ne'] at hq_tend
      have hmul_tend : Tendsto (fun m : ℕ ↦ lam j * cNorm j * (r (yseq m)) ^ q) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := lam j * cNorm j)).mul hq_tend
      simpa using tendsto_complex_ofReal hmul_tend
    · let zs : ℂ := (μs : ℂ) + (bs : ℂ) * Complex.I
      have hQ_zs_slit : tQuadPoly (μ j) (b j) zs ∈ Complex.slitPlane := by
        by_cases hμj : μ j = μs
        · have hb_lt : bs < b j :=
            lt_of_le_of_ne (hbs_le j hμj) (fun hbj ↦ hsame ⟨hμj, hbj.symm⟩)
          refine tQuadPoly_mem_slitPlane_of_abs_im_lt (hb_pos j) ?_
          have hzs_im : zs.im = bs := by simp [zs]
          rw [hzs_im, abs_of_pos hbs_pos]; exact hb_lt
        · refine tQuadPoly_mem_slitPlane_of_re_ne (hb_pos j) ?_
          have hzs_re : zs.re = μs := by simp [zs]
          rw [hzs_re]; exact Ne.symm hμj
      have hzs_tend : Tendsto zseq atTop (𝓝 zs) :=
        tendsto_const_nhds.add ((tendsto_complex_ofReal hy_tend).mul tendsto_const_nhds)
      have hF_contAt : ContinuousAt (F j) zs :=
        continuousAt_const.mul
          (((hQ_diff j).continuous.continuousAt).cpow continuousAt_const hQ_zs_slit)
      have hFj_tend : Tendsto (fun m : ℕ ↦ (lam j : ℂ) * F j (zseq m)) atTop
          (𝓝 ((lam j : ℂ) * F j zs)) :=
        tendsto_const_nhds.mul (hF_contAt.tendsto.comp hzs_tend)
      simpa using hφ_tend.mul hFj_tend
  have hsum_zero_seq : ∀ m : ℕ,
      ∑ j : Fin n, (φ m : ℂ) * ((lam j : ℂ) * F j (zseq m)) = 0 := fun m ↦ by
    rw [← Finset.mul_sum]
    change (φ m : ℂ) * G (zseq m) = 0
    rw [hG_zero_W (zseq m) (hz_mem_W m), mul_zero]
  have hsum_tend_target :
      Tendsto (fun m : ℕ ↦ ∑ j : Fin n, (φ m : ℂ) * ((lam j : ℂ) * F j (zseq m))) atTop
        (𝓝 ((lam js * cNorm js : ℝ) : ℂ)) := by
    have hsplit : (fun m : ℕ ↦ ∑ j : Fin n, (φ m : ℂ) * ((lam j : ℂ) * F j (zseq m))) =
        fun m : ℕ ↦ ((lam js * cNorm js : ℝ) : ℂ) +
          ∑ j ∈ Finset.univ.erase js, (φ m : ℂ) * ((lam j : ℂ) * F j (zseq m)) := by
      funext m
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ js), hterm_js m]
    rw [hsplit]
    simpa using tendsto_const_nhds.add
      (tendsto_sum_finset (Finset.univ.erase js) _ fun j hj ↦ hterm_other j hj)
  have hsum_tend_zero :
      Tendsto (fun m : ℕ ↦ ∑ j : Fin n, (φ m : ℂ) * ((lam j : ℂ) * F j (zseq m))) atTop
        (𝓝 (0 : ℂ)) := by
    simp [hsum_zero_seq]
  have hprod_zero : lam js * cNorm js = 0 :=
    Complex.ofReal_eq_zero.mp (tendsto_nhds_unique hsum_tend_target hsum_tend_zero)
  exact mul_ne_zero (hlam js) (univariateTNormConst_pos (hν js) (hσ js)).ne' hprod_zero

/-- **Linear independence of univariate Student-$t$ distributions**: the family `univariateTFamily`
of location-scale Student-$t$ distributions on `ℝ` with positive integer degrees of freedom is
linearly independent. -/
theorem isMeasureLinearIndependent_univariateT :
    IsMeasureLinearIndependent univariateTFamily := by
  rw [isMeasureLinearIndependent_iff, isMeasureLinearDependent_iff]
  rintro ⟨n, hn, P, lam, hinj, hP, hlam, hsum⟩
  choose ν μ σ hν hσ hP_eq using hP
  have hparam_inj : Function.Injective (fun j : Fin n ↦ (ν j, μ j, σ j)) := by
    intro i j hij
    rcases Prod.mk.inj hij with ⟨hν_eq, hrest⟩
    rcases Prod.mk.inj hrest with ⟨hμ_eq, hσ_eq⟩
    apply hinj; rw [hP_eq i, hP_eq j, hν_eq, hμ_eq, hσ_eq]
  have hsum_t : ∀ B : Set ℝ, MeasurableSet B →
      ∑ j : Fin n, lam j * (univariateTMeasure (ν j) (μ j) (σ j)).real B = 0 := fun B hB ↦ by
    simpa only [← hP_eq] using hsum B hB
  exact false_of_sum_smul_univariateTDensity_eq_zero hn hν hσ hparam_inj hlam
    (forall_sum_smul_univariateTDensity_eq_zero_of_measureReal hν hσ hsum_t)

/-- Mixture identifiability of `univariateTFamily`. -/
theorem isIdentifiable_univariateT :
    IsIdentifiable univariateTFamily := by
  refine (isIdentifiable_iff_isMeasureLinearIndependent ?_).mpr
    isMeasureLinearIndependent_univariateT
  rintro _ ⟨ν, μ, σ, hν, hσ, rfl⟩
  exact isProbabilityMeasure_univariateTMeasure hν μ hσ

/-- **Parameter identifiability of univariate Student-$t$ distributions**: if `1 ≤ ν₁`, `1 ≤ ν₂`,
`0 < σ₁`, `0 < σ₂`, and `univariateTMeasure ν₁ μ₁ σ₁ = univariateTMeasure ν₂ μ₂ σ₂`, then
`ν₁ = ν₂ ∧ μ₁ = μ₂ ∧ σ₁ = σ₂`. -/
theorem univariateTMeasure_injective {ν₁ ν₂ : ℕ} {μ₁ σ₁ μ₂ σ₂ : ℝ}
    (hν₁ : 1 ≤ ν₁) (hν₂ : 1 ≤ ν₂) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (heq : univariateTMeasure ν₁ μ₁ σ₁ = univariateTMeasure ν₂ μ₂ σ₂) :
    ν₁ = ν₂ ∧ μ₁ = μ₂ ∧ σ₁ = σ₂ := by
  by_contra hne_all
  have hpair_ne : (ν₁, μ₁, σ₁) ≠ (ν₂, μ₂, σ₂) := fun h ↦ by
    rcases Prod.mk.inj h with ⟨rfl, h'⟩
    rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
    exact hne_all ⟨rfl, rfl, rfl⟩
  let ν : Fin 2 → ℕ := ![ν₁, ν₂]
  let μ : Fin 2 → ℝ := ![μ₁, μ₂]
  let σ : Fin 2 → ℝ := ![σ₁, σ₂]
  let lam : Fin 2 → ℝ := ![1, -1]
  have hν : ∀ j, 1 ≤ ν j := fun j ↦ by fin_cases j <;> assumption
  have hσ : ∀ j, 0 < σ j := fun j ↦ by fin_cases j <;> assumption
  have hdist : Function.Injective (fun j : Fin 2 ↦ (ν j, μ j, σ j)) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [ν, μ, σ, hpair_ne, Ne.symm hpair_ne] at hij ⊢
  have hlam : ∀ j, lam j ≠ 0 := fun j ↦ by fin_cases j <;> simp [lam]
  have hsum_t : ∀ B : Set ℝ, MeasurableSet B →
      ∑ j : Fin 2, lam j * (univariateTMeasure (ν j) (μ j) (σ j)).real B = 0 := fun B _ ↦ by
    rw [Fin.sum_univ_two]
    simp [ν, μ, σ, lam, heq]
  exact false_of_sum_smul_univariateTDensity_eq_zero (by omega) hν hσ hdist hlam
    (forall_sum_smul_univariateTDensity_eq_zero_of_measureReal hν hσ hsum_t)

end Papers.arxiv_2410_22038
