module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rebecca Maria Kuntz, Heinrich von Campe,
   Tobias Röspel, Maximilian Philipp Herzog, Björn Malte Schäfer, "Partition function approach
   to non-Gaussian likelihoods: information theory and state variables for Bayesian inference",
   arXiv:2411.13625 (v2), https://arxiv.org/abs/2411.13625, DOI:
   https://doi.org/10.33232/001c.131858. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_13625.Defs
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Gaussian Bayes Partition Function and Thermodynamic Potentials

Formalizes Section 3 and the state-variable definitions of Subsection 3.1 (`sect_differential`,
`partition_info_new.tex`, lines 289–441, Eqs. (23)–(43)) of `arXiv:2411.13625v2` under standard
Lean axioms.

## Main declarations

* `linearFisherMatrix`, `det_linearFisherMatrix_eq_leviCivita`,
  `det_linearFisherMatrix_eq_zero_of_lt`, `jeffreysDensity_linearFisherMatrix_eq_zero_of_lt`:
  Fisher information matrix `F = Aᵀ * C * A` of a linear model `y = A θ`, its Levi-Civita
  permutation expansion, and vanishing of `det F` and Jeffreys covolume `√(det F)` when `N < n`.
* `gaussianQuadraticPotential`, `gaussianPartitionVal`, `gaussianBayesPartition_eq`,
  `potentialPartition_gaussian_eq`: quadratic potential `Φ(θ) = (1/2) θᵀ F θ`, exact
  multivariate Gaussian Bayes partition function `Z_G[T, J] = √((2 π T)^n) exp(Jᵀ F⁻¹ J / (2 T))`
  derived via `TauCeti.Probability.multivariateGaussian_eq_withDensity`, and agreement with
  `potentialPartition` under Jeffreys measure.
* `dofConjugatePotential`, `gaussianGibbsFreeEnergy`, `gaussianEnthalpy`,
  `gaussianInternalEnergy`, `gaussianEntropy`, `gaussianEnthalpy_zero`: closed-form Gaussian
  thermodynamic potentials `η(T)`, `G_G`, `H_G`, `U_G`, `S_G`, and `J = 0` recovery
  `H_G(T, 0) = U_G(T)`.
* `hasDerivAt_gaussianGibbsFreeEnergy_source`, `deriv_gaussianGibbsFreeEnergy_source`,
  `gaussianGibbsFreeEnergy_eq_internalEnergy_sub_mul_entropy`,
  `gaussianGibbsFreeEnergy_eq_neg_mul_dofPotential`, `hasDerivAt_gaussianGibbsFreeEnergy_curve`,
  `hasDerivAt_gaussianEnthalpy_curve`, `hasDerivAt_gaussianInternalEnergy`,
  `hasDerivAt_gaussianEntropy`: conjugate source derivative `∂_{J_α} G = -(F⁻¹ J)_α`, sharp
  Legendre/Gibbs relation, and total differentials of `G_G, H_G, U_G, S_G`.

## Source correspondence

* Section 3 (`partition_info_new.tex`, lines 289–404, Eqs. (26)–(34)): linear-model Fisher
  matrix, Levi-Civita determinant expansion, underconstrained determinant vanishing, Gaussian Bayes
  partition function `Z[T, J]`, conjugate variables `∂_{J_α} G = -(F⁻¹ J)_α` and
  `η = (T/2) ln(2 π T)`, and Gibbs identity (see `README.md ## Formalization Notes` for Eq. (34)).
* Subsection 3.1 (`partition_info_new.tex`, lines 405–441, Eqs. (35)–(50)): closed-form
  potentials `H, U, S`, `J → 0` limit, and total differentials `dH, dU, dS`.
-/

open MeasureTheory ProbabilityTheory Set Filter TauCeti.Probability

open scoped BigOperators Topology RealInnerProductSpace

namespace Papers.arxiv_2411_13625

public section

/-! ### 1. Linear-Model Fisher Information and Underconstrained Covolume Vanishing -/

/-- Fisher information matrix `F = Aᵀ * C * A` of a linear model `y = A θ` with `N` data points,
`n` parameters, and data precision/inverse-covariance matrix `C` (Eq. (23)). -/
def linearFisherMatrix {N n : ℕ} (A : Matrix (Fin N) (Fin n) ℝ)
    (C : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  A.transpose * C * A

theorem linearFisherMatrix_def {N n : ℕ} (A : Matrix (Fin N) (Fin n) ℝ)
    (C : Matrix (Fin N) (Fin N) ℝ) :
    linearFisherMatrix A C = A.transpose * C * A := by rfl

@[simp]
theorem linearFisherMatrix_apply {N n : ℕ} (A : Matrix (Fin N) (Fin n) ℝ)
    (C : Matrix (Fin N) (Fin N) ℝ) :
    linearFisherMatrix A C = A.transpose * C * A := by rfl

/-- Index-form expansion `F_{μν} = ∑_{i,j} C_{ij} A^i_μ A^j_ν` of the linear-model Fisher
information matrix (Eq. (23)). -/
theorem linearFisherMatrix_entry {N n : ℕ} (A : Matrix (Fin N) (Fin n) ℝ)
    (C : Matrix (Fin N) (Fin N) ℝ) (μ ν : Fin n) :
    linearFisherMatrix A C μ ν = ∑ i : Fin N, ∑ j : Fin N, C i j * A i μ * A j ν := by
  simp only [linearFisherMatrix_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Levi-Civita permutation expansion of `det (Aᵀ C A)` (Eq. (24)):
`det F = ∑_{σ : Perm (Fin n)} sign σ * ∏_μ ∑_{i,j} C_{ij} A^i_{σ μ} A^j_μ`. -/
theorem det_linearFisherMatrix_eq_leviCivita {N n : ℕ} (A : Matrix (Fin N) (Fin n) ℝ)
    (C : Matrix (Fin N) (Fin N) ℝ) :
    (linearFisherMatrix A C).det =
      ∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : ℝ) *
          ∏ μ : Fin n, ∑ i : Fin N, ∑ j : Fin N, C i j * A i (σ μ) * A j μ := by
  rw [Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Units.smul_def, zsmul_eq_mul]
  refine congrArg ((Equiv.Perm.sign σ : ℝ) * ·) ?_
  refine Finset.prod_congr rfl fun μ _ ↦ ?_
  exact linearFisherMatrix_entry A C (σ μ) μ

/-- For an underconstrained linear model (`N < n`), the Fisher information matrix `F = Aᵀ C A` is
rank-deficient and therefore has zero determinant (lines 321–325). -/
theorem det_linearFisherMatrix_eq_zero_of_lt {N n : ℕ} (hN : N < n)
    (A : Matrix (Fin N) (Fin n) ℝ) (C : Matrix (Fin N) (Fin N) ℝ) :
    (linearFisherMatrix A C).det = 0 := by
  have hrank : (linearFisherMatrix A C).rank < n :=
    (((Matrix.rank_mul_le_left (A.transpose * C) A).trans
      (Matrix.rank_mul_le_left A.transpose C)).trans
      (Matrix.rank_le_width A.transpose)).trans_lt hN
  by_contra hdet
  have hunit : IsUnit (linearFisherMatrix A C) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  have hinj : Function.Injective (linearFisherMatrix A C).mulVec :=
    Matrix.mulVec_injective_of_isUnit hunit
  have hker : LinearMap.ker (linearFisherMatrix A C).mulVecLin = ⊥ :=
    LinearMap.ker_eq_bot.mpr hinj
  have hfr := (linearFisherMatrix A C).mulVecLin.finrank_range_add_finrank_ker
  rw [hker] at hfr
  simp only [finrank_bot, add_zero, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hfr
  rw [Matrix.rank, hfr] at hrank
  exact lt_irrefl n hrank

/-- In an underconstrained linear model (`N < n`), the Jeffreys covolume `√(det F)` vanishes. -/
theorem jeffreysDensity_linearFisherMatrix_eq_zero_of_lt {N n : ℕ} (hN : N < n)
    (A : Matrix (Fin N) (Fin n) ℝ) (C : Matrix (Fin N) (Fin N) ℝ) :
    jeffreysDensity (linearFisherMatrix A C) = 0 := by
  rw [jeffreysDensity_apply, det_linearFisherMatrix_eq_zero_of_lt hN A C, Real.sqrt_zero]

/-! ### 2. Gaussian Bayes Partition Function and Exact Evaluation -/

/-- Quadratic Gaussian potential `Φ(θ) = (1 / 2) (θ ⬝ᵥ F *ᵥ θ)` associated with a Fisher
information matrix `F` (Eq. (25)). -/
noncomputable def gaussianQuadraticPotential {n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ)
    (θ : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (θ ⬝ᵥ F.mulVec θ)

theorem gaussianQuadraticPotential_def {n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ)
    (θ : Fin n → ℝ) :
    gaussianQuadraticPotential F θ = (1 / 2 : ℝ) * (θ ⬝ᵥ F.mulVec θ) := by rfl

@[simp]
theorem gaussianQuadraticPotential_apply {n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ)
    (θ : Fin n → ℝ) :
    gaussianQuadraticPotential F θ = (1 / 2 : ℝ) * (θ ⬝ᵥ F.mulVec θ) := by rfl

/-- Closed-form value `Z_G[T, J] = √((2 π T)^n) exp((1 / (2 T)) (J ⬝ᵥ F⁻¹ *ᵥ J))` of the
multivariate Gaussian Bayes partition function (Eq. (25)). -/
noncomputable def gaussianPartitionVal (n : ℕ) (T : ℝ) (J : Fin n → ℝ)
    (F : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Real.sqrt ((2 * Real.pi * T) ^ n) * Real.exp ((1 / (2 * T)) * (J ⬝ᵥ F⁻¹.mulVec J))

theorem gaussianPartitionVal_def (n : ℕ) (T : ℝ) (J : Fin n → ℝ)
    (F : Matrix (Fin n) (Fin n) ℝ) :
    gaussianPartitionVal n T J F =
      Real.sqrt ((2 * Real.pi * T) ^ n) * Real.exp ((1 / (2 * T)) * (J ⬝ᵥ F⁻¹.mulVec J)) := by
  rfl

@[simp]
theorem gaussianPartitionVal_apply (n : ℕ) (T : ℝ) (J : Fin n → ℝ)
    (F : Matrix (Fin n) (Fin n) ℝ) :
    gaussianPartitionVal n T J F =
      Real.sqrt ((2 * Real.pi * T) ^ n) * Real.exp ((1 / (2 * T)) * (J ⬝ᵥ F⁻¹.mulVec J)) := by
  rfl

/-- For `0 < T`, the Gaussian partition function `Z_G[T, J]` is strictly positive. -/
theorem gaussianPartitionVal_pos (n : ℕ) {T : ℝ} (hT : 0 < T) (J : Fin n → ℝ)
    (F : Matrix (Fin n) (Fin n) ℝ) :
    0 < gaussianPartitionVal n T J F := by
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [gaussianPartitionVal_apply]
  exact mul_pos (Real.sqrt_pos.mpr (pow_pos (by positivity) n)) (Real.exp_pos _)

private lemma gaussian_complete_square_euclid {n : ℕ} {F : Matrix (Fin n) (Fin n) ℝ}
    (hF : F.PosDef) {T : ℝ} (hT : 0 < T) (J : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    -(1 / (2 * T)) * (x.ofLp ⬝ᵥ F.mulVec x.ofLp) + (1 / T) * (J ⬝ᵥ x.ofLp) =
      (1 / (2 * T)) * (J ⬝ᵥ F⁻¹.mulVec J) +
        (-⟪x - WithLp.toLp 2 (F⁻¹.mulVec J),
          (T • F⁻¹)⁻¹.toEuclideanLin (x - WithLp.toLp 2 (F⁻¹.mulVec J))⟫ / 2) := by
  have hTne : T ≠ 0 := hT.ne'
  have hF_symm : F.transpose = F := hF.isHermitian
  have hdetF : IsUnit F.det := (Matrix.isUnit_iff_isUnit_det F).mp hF.isUnit
  have hdetFinv : IsUnit F⁻¹.det := (Matrix.isUnit_iff_isUnit_det F⁻¹).mp hF.inv.isUnit
  have hFFinv : F.mulVec (F⁻¹.mulVec J) = J := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv F hdetF, Matrix.one_mulVec]
  have : Invertible T := invertibleOfNonzero hTne
  have hinv_smul : (T • F⁻¹)⁻¹ = T⁻¹ • F := by
    rw [Matrix.inv_smul F⁻¹ T hdetFinv, Matrix.nonsing_inv_nonsing_inv F hdetF, invOf_eq_inv]
  have hinner :
      ⟪x - WithLp.toLp 2 (F⁻¹.mulVec J),
        (T • F⁻¹)⁻¹.toEuclideanLin (x - WithLp.toLp 2 (F⁻¹.mulVec J))⟫ =
      T⁻¹ * ((x.ofLp - F⁻¹.mulVec J) ⬝ᵥ F.mulVec (x.ofLp - F⁻¹.mulVec J)) := by
    rw [hinv_smul, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, Matrix.smul_mulVec,
      dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsub : (x - WithLp.toLp 2 (F⁻¹.mulVec J)).ofLp = x.ofLp - F⁻¹.mulVec J := rfl
    rw [hsub, Pi.sub_apply]
    ring
  have hquad_sym : x.ofLp ⬝ᵥ F.mulVec (F⁻¹.mulVec J) = J ⬝ᵥ x.ofLp := by
    rw [hFFinv, dotProduct_comm]
  have hquad_sym' : F⁻¹.mulVec J ⬝ᵥ F.mulVec x.ofLp = J ⬝ᵥ x.ofLp := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hF_symm, hFFinv]
  have hquad_expand :
      (x.ofLp - F⁻¹.mulVec J) ⬝ᵥ F.mulVec (x.ofLp - F⁻¹.mulVec J) =
        x.ofLp ⬝ᵥ F.mulVec x.ofLp - 2 * (J ⬝ᵥ x.ofLp) + J ⬝ᵥ F⁻¹.mulVec J := by
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hquad_sym, hquad_sym',
      hFFinv, dotProduct_comm (F⁻¹.mulVec J) J]
    ring
  rw [hinner, hquad_expand]
  field_simp [hTne]
  ring

/-- Exact evaluation of the multivariate Gaussian Bayes partition function (Eq. (25)):
`∫ θ, √(det F) exp(-(1 / (2 T)) θᵀ F θ + (1 / T) Jᵀ θ) d^n θ =`
`√((2 π T)^n) exp((1 / (2 T)) Jᵀ F⁻¹ J)`. -/
theorem gaussianBayesPartition_eq {n : ℕ} {F : Matrix (Fin n) (Fin n) ℝ} (hF : F.PosDef)
    {T : ℝ} (hT : 0 < T) (J : Fin n → ℝ) :
    ∫ θ : Fin n → ℝ,
      jeffreysDensity F * Real.exp (-(1 / (2 * T)) * (θ ⬝ᵥ F.mulVec θ) + (1 / T) * (J ⬝ᵥ θ)) =
    Real.sqrt ((2 * Real.pi * T) ^ n) * Real.exp ((1 / (2 * T)) * (J ⬝ᵥ F⁻¹.mulVec J)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  let S : Matrix (Fin n) (Fin n) ℝ := T • F⁻¹
  let m : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (F⁻¹.mulVec J)
  have hS : S.PosDef := hF.inv.smul hT
  have hprob : (multivariateGaussian m S) Set.univ = 1 := measure_univ
  rw [multivariateGaussian_eq_withDensity hS m, withDensity_apply _ MeasurableSet.univ,
    setLIntegral_univ] at hprob
  have hdens_int : ∫ x : EuclideanSpace ℝ (Fin n), multivariateGaussianPDFReal m S x = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun x ↦ (multivariateGaussianPDFReal_pos hS.det_pos m x).le)
      (measurable_multivariateGaussianPDFReal m S).aestronglyMeasurable]
    have hpdf : (∫⁻ a : EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (multivariateGaussianPDFReal m S a)) =
        ∫⁻ x : EuclideanSpace ℝ (Fin n), multivariateGaussianPDF m S x := by
      simp [multivariateGaussianPDF_def]
    rw [hpdf, hprob, ENNReal.toReal_one]
  have hdetS : S.det = T ^ n * F.det⁻¹ := by
    simp [S, Fintype.card_fin]
  have hcoeff :
      (2 * Real.pi) ^ (-(Fintype.card (Fin n) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) =
        (Real.sqrt ((2 * Real.pi * T) ^ n))⁻¹ * jeffreysDensity F := by
    have hdetF_pos : 0 < F.det := hF.det_pos
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    have h2piT_pos : 0 < 2 * Real.pi * T := by positivity
    rw [Fintype.card_fin, hdetS, jeffreysDensity_apply,
      Real.mul_rpow (pow_nonneg hT.le n) (inv_nonneg.mpr hdetF_pos.le),
      Real.inv_rpow hdetF_pos.le,
      Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_neg (pow_nonneg h2piT_pos.le n),
      ← Real.rpow_neg hdetF_pos.le,
      mul_pow (2 * Real.pi) T n,
      Real.mul_rpow (pow_nonneg h2pi_pos.le n) (pow_nonneg hT.le n),
      ← Real.rpow_natCast (2 * Real.pi) n, ← Real.rpow_natCast T n,
      ← Real.rpow_mul h2pi_pos.le, ← Real.rpow_mul hT.le, ← Real.rpow_mul hT.le]
    have he1 : -(n : ℝ) / 2 = (n : ℝ) * -(1 / 2) := by ring
    have he2 : (n : ℝ) * (-1 / 2) = (n : ℝ) * -(1 / 2) := by ring
    have he3 : -(-1 / 2 : ℝ) = 1 / 2 := by ring
    rw [he1, he2, he3]
    ring
  have hlp :
      (∫ θ : Fin n → ℝ,
        jeffreysDensity F *
          Real.exp (-(1 / (2 * T)) * (θ ⬝ᵥ F.mulVec θ) + (1 / T) * (J ⬝ᵥ θ))) =
      ∫ x : EuclideanSpace ℝ (Fin n),
        jeffreysDensity F *
          Real.exp (-(1 / (2 * T)) * (x.ofLp ⬝ᵥ F.mulVec x.ofLp) + (1 / T) * (J ⬝ᵥ x.ofLp)) := by
    let e : EuclideanSpace ℝ (Fin n) ≃ᵐ (Fin n → ℝ) :=
      { toEquiv := WithLp.equiv 2 (Fin n → ℝ)
        measurable_toFun := (PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ)).measurable
        measurable_invFun := (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).measurable }
    have hmp : MeasurePreserving e := PiLp.volume_preserving_ofLp (Fin n)
    exact (hmp.integral_comp'
      (fun θ : Fin n → ℝ ↦
        jeffreysDensity F *
          Real.exp (-(1 / (2 * T)) * (θ ⬝ᵥ F.mulVec θ) + (1 / T) * (J ⬝ᵥ θ)))).symm
  have hintegrand :
      (fun x : EuclideanSpace ℝ (Fin n) ↦
        jeffreysDensity F *
          Real.exp (-(1 / (2 * T)) * (x.ofLp ⬝ᵥ F.mulVec x.ofLp) + (1 / T) * (J ⬝ᵥ x.ofLp))) =
      fun x : EuclideanSpace ℝ (Fin n) ↦
        (Real.sqrt ((2 * Real.pi * T) ^ n) * Real.exp ((1 / (2 * T)) * (J ⬝ᵥ F⁻¹.mulVec J))) *
          multivariateGaussianPDFReal m S x := by
    ext x
    rw [multivariateGaussianPDFReal_def, gaussian_complete_square_euclid hF hT J x,
      Real.exp_add, hcoeff]
    have hsq_ne : Real.sqrt ((2 * Real.pi * T) ^ n) ≠ 0 :=
      (Real.sqrt_pos.mpr (pow_pos (by positivity) n)).ne'
    calc
      jeffreysDensity F *
          (Real.exp ((1 / (2 * T)) * (J ⬝ᵥ F⁻¹.mulVec J)) *
            Real.exp (-⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ / 2))
        = (Real.sqrt ((2 * Real.pi * T) ^ n) * (Real.sqrt ((2 * Real.pi * T) ^ n))⁻¹) *
            (jeffreysDensity F *
              (Real.exp ((1 / (2 * T)) * (J ⬝ᵥ F⁻¹.mulVec J)) *
                Real.exp (-⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ / 2))) := by
            rw [mul_inv_cancel₀ hsq_ne, one_mul]
      _ = (Real.sqrt ((2 * Real.pi * T) ^ n) * Real.exp ((1 / (2 * T)) * (J ⬝ᵥ F⁻¹.mulVec J))) *
            ((Real.sqrt ((2 * Real.pi * T) ^ n))⁻¹ * jeffreysDensity F *
              Real.exp (-⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ / 2)) := by ring
  rw [hlp, hintegrand, integral_const_mul, hdens_int, mul_one]

/-- Under the invariant Jeffreys measure `dμ(θ) = √(det F) d^n θ`, the potential-form Bayes
partition function `Z_Φ[T, J]` for `Φ(θ) = (1 / 2) θᵀ F θ` equals `gaussianPartitionVal n T J F`.
-/
theorem potentialPartition_gaussian_eq {n : ℕ} {F : Matrix (Fin n) (Fin n) ℝ} (hF : F.PosDef)
    {T : ℝ} (hT : 0 < T) (J : Fin n → ℝ) :
    potentialPartition (jeffreysMeasure (fun _ ↦ F)) (gaussianQuadraticPotential F) T J =
      gaussianPartitionVal n T J F := by
  rw [potentialPartition_def, jeffreysMeasure_def,
    integral_withDensity_eq_integral_toReal_smul measurable_const
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hfun : (fun θ : Fin n → ℝ ↦
      (ENNReal.ofReal (jeffreysDensity F)).toReal •
        Real.exp (-(shiftedPotential (gaussianQuadraticPotential F) J θ) / T)) =
      fun θ : Fin n → ℝ ↦
        jeffreysDensity F *
          Real.exp (-(1 / (2 * T)) * (θ ⬝ᵥ F.mulVec θ) + (1 / T) * (J ⬝ᵥ θ)) := by
    ext θ
    have hnonneg : 0 ≤ jeffreysDensity F := by
      rw [jeffreysDensity_apply]; exact Real.sqrt_nonneg F.det
    rw [ENNReal.toReal_ofReal hnonneg, smul_eq_mul]
    congr 1
    rw [shiftedPotential_apply, gaussianQuadraticPotential_apply]
    congr 1
    simp only [dotProduct]
    ring
  rw [hfun, gaussianBayesPartition_eq hF hT J, gaussianPartitionVal_apply]

/-! ### 3. Gaussian State Variables and Thermodynamic Potentials -/

/-- Intensive chemical-potential-like variable `η(T) = (T / 2) ln(2 π T)` conjugate to the
parameter-space dimension `n` (line 357). -/
noncomputable def dofConjugatePotential (T : ℝ) : ℝ :=
  (T / 2) * Real.log (2 * Real.pi * T)

theorem dofConjugatePotential_def (T : ℝ) :
    dofConjugatePotential T = (T / 2) * Real.log (2 * Real.pi * T) := by rfl

@[simp]
theorem dofConjugatePotential_apply (T : ℝ) :
    dofConjugatePotential T = (T / 2) * Real.log (2 * Real.pi * T) := by rfl

/-- Gaussian Gibbs free energy `G_G(T, J, n) = -T ln Z_G[T, J]` (Eq. (28)). -/
noncomputable def gaussianGibbsFreeEnergy (n : ℕ) (T : ℝ) (J : Fin n → ℝ)
    (F : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  gibbsFreeEnergy (fun t ↦ gaussianPartitionVal n t J F) T

theorem gaussianGibbsFreeEnergy_def (n : ℕ) (T : ℝ) (J : Fin n → ℝ)
    (F : Matrix (Fin n) (Fin n) ℝ) :
    gaussianGibbsFreeEnergy n T J F = gibbsFreeEnergy (fun t ↦ gaussianPartitionVal n t J F) T := by
  rfl

@[simp]
theorem gaussianGibbsFreeEnergy_apply (n : ℕ) (T : ℝ) (J : Fin n → ℝ)
    (F : Matrix (Fin n) (Fin n) ℝ) :
    gaussianGibbsFreeEnergy n T J F = gibbsFreeEnergy (fun t ↦ gaussianPartitionVal n t J F) T := by
  rfl

private lemma log_gaussianPartitionVal_eq (n : ℕ) {T : ℝ} (hT : 0 < T) (J : Fin n → ℝ)
    (F : Matrix (Fin n) (Fin n) ℝ) :
    Real.log (gaussianPartitionVal n T J F) =
      ((n : ℝ) / 2) * Real.log (2 * Real.pi * T) + (1 / (2 * T)) * (J ⬝ᵥ F⁻¹.mulVec J) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [gaussianPartitionVal_apply,
    Real.log_mul (Real.sqrt_ne_zero'.mpr (pow_pos (by positivity) n)) (Real.exp_ne_zero _),
    Real.log_sqrt (pow_nonneg (by positivity) n), Real.log_pow, Real.log_exp]
  ring

/-- Closed-form Gaussian Gibbs free energy
`G_G(T, J, n) = -(n T / 2) ln(2 π T) - (1 / 2) Jᵀ F⁻¹ J` for `0 < T`. -/
theorem gaussianGibbsFreeEnergy_eq (n : ℕ) {T : ℝ} (hT : 0 < T) (J : Fin n → ℝ)
    (F : Matrix (Fin n) (Fin n) ℝ) :
    gaussianGibbsFreeEnergy n T J F =
      -((n : ℝ) * T / 2) * Real.log (2 * Real.pi * T) - (1 / 2) * (J ⬝ᵥ F⁻¹.mulVec J) := by
  rw [gaussianGibbsFreeEnergy_apply, gibbsFreeEnergy_apply, log_gaussianPartitionVal_eq n hT J F]
  have hTne : T ≠ 0 := hT.ne'
  field_simp [hTne]
  ring

/-- Gaussian enthalpy analogue `H_G = n T / 2 - (1 / 2) Jᵀ F⁻¹ J` (Eq. (38)). -/
noncomputable def gaussianEnthalpy (n : ℕ) (T : ℝ) (J : Fin n → ℝ)
    (F : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (n : ℝ) * T / 2 - (1 / 2) * (J ⬝ᵥ F⁻¹.mulVec J)

theorem gaussianEnthalpy_def (n : ℕ) (T : ℝ) (J : Fin n → ℝ) (F : Matrix (Fin n) (Fin n) ℝ) :
    gaussianEnthalpy n T J F = (n : ℝ) * T / 2 - (1 / 2) * (J ⬝ᵥ F⁻¹.mulVec J) := by rfl

@[simp]
theorem gaussianEnthalpy_apply (n : ℕ) (T : ℝ) (J : Fin n → ℝ) (F : Matrix (Fin n) (Fin n) ℝ) :
    gaussianEnthalpy n T J F = (n : ℝ) * T / 2 - (1 / 2) * (J ⬝ᵥ F⁻¹.mulVec J) := by rfl

/-- Gaussian internal energy analogue `U_G = n T / 2` (Eq. (39)). -/
noncomputable def gaussianInternalEnergy (n : ℕ) (T : ℝ) : ℝ :=
  (n : ℝ) * T / 2

theorem gaussianInternalEnergy_def (n : ℕ) (T : ℝ) :
    gaussianInternalEnergy n T = (n : ℝ) * T / 2 := by rfl

@[simp]
theorem gaussianInternalEnergy_apply (n : ℕ) (T : ℝ) :
    gaussianInternalEnergy n T = (n : ℝ) * T / 2 := by rfl

/-- Gaussian information entropy `S_G = (n / 2) (ln(2 π T) + 1)` (Eq. (40)). -/
noncomputable def gaussianEntropy (n : ℕ) (T : ℝ) : ℝ :=
  ((n : ℝ) / 2) * (Real.log (2 * Real.pi * T) + 1)

theorem gaussianEntropy_def (n : ℕ) (T : ℝ) :
    gaussianEntropy n T = ((n : ℝ) / 2) * (Real.log (2 * Real.pi * T) + 1) := by rfl

@[simp]
theorem gaussianEntropy_apply (n : ℕ) (T : ℝ) :
    gaussianEntropy n T = ((n : ℝ) / 2) * (Real.log (2 * Real.pi * T) + 1) := by rfl

/-- Derivation of `H_G = T^2 ∂_T ln Z_G[T, J]` from the Gaussian partition function (Eq. (38)). -/
theorem thermoEnthalpy_gaussianPartitionVal {n : ℕ} {T : ℝ} (hT : 0 < T) (J : Fin n → ℝ)
    (F : Matrix (Fin n) (Fin n) ℝ) :
    thermoEnthalpy (fun t ↦ gaussianPartitionVal n t J F) T = gaussianEnthalpy n T J F := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2piT : 2 * Real.pi * T ≠ 0 := (mul_pos (mul_pos two_pos hpi) hT).ne'
  rw [thermoEnthalpy_apply, gaussianEnthalpy_apply]
  have hev : (fun t ↦ Real.log (gaussianPartitionVal n t J F)) =ᶠ[𝓝 T]
      fun t ↦ ((n : ℝ) / 2) * Real.log (2 * Real.pi * t) +
        ((1 / 2 : ℝ) * (J ⬝ᵥ F⁻¹.mulVec J)) * t⁻¹ := by
    refine eventually_of_mem (Ioi_mem_nhds hT) fun t ht ↦ ?_
    dsimp only
    rw [log_gaussianPartitionVal_eq n ht J F]
    ring
  rw [hev.deriv_eq]
  have hlog : HasDerivAt (fun t ↦ Real.log (2 * Real.pi * t))
      ((2 * Real.pi) / (2 * Real.pi * T)) T := by
    simpa using ((hasDerivAt_id T).const_mul (2 * Real.pi)).log h2piT
  have hlin : HasDerivAt
      (fun t ↦ ((n : ℝ) / 2) * Real.log (2 * Real.pi * t) +
        ((1 / 2 : ℝ) * (J ⬝ᵥ F⁻¹.mulVec J)) * t⁻¹)
      (((n : ℝ) / 2) * ((2 * Real.pi) / (2 * Real.pi * T)) +
        ((1 / 2 : ℝ) * (J ⬝ᵥ F⁻¹.mulVec J)) * -(T ^ 2)⁻¹) T :=
    (hlog.const_mul ((n : ℝ) / 2)).add
      ((hasDerivAt_inv hT.ne').const_mul ((1 / 2 : ℝ) * (J ⬝ᵥ F⁻¹.mulVec J)))
  rw [hlin.deriv]
  have hTne : T ≠ 0 := hT.ne'
  have hpine : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hTne, hpine]
  ring

/-- Legendre relation `U_G = H_G + (1 / 2) Jᵀ F⁻¹ J` between internal energy and enthalpy
(Eqs. (36), (39)). -/
theorem gaussianInternalEnergy_eq_enthalpy_add (n : ℕ) (T : ℝ) (J : Fin n → ℝ)
    (F : Matrix (Fin n) (Fin n) ℝ) :
    gaussianInternalEnergy n T = gaussianEnthalpy n T J F + (1 / 2) * (J ⬝ᵥ F⁻¹.mulVec J) := by
  simp [gaussianInternalEnergy_apply, gaussianEnthalpy_apply]

/-- Derivation of `S_G = ∂_T (T ln Z_G[T, J])` from the Gaussian partition function (Eq. (40)). -/
theorem thermoEntropy_gaussianPartitionVal {n : ℕ} {T : ℝ} (hT : 0 < T) (J : Fin n → ℝ)
    (F : Matrix (Fin n) (Fin n) ℝ) :
    thermoEntropy (fun t ↦ gaussianPartitionVal n t J F) T = gaussianEntropy n T := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2piT : 2 * Real.pi * T ≠ 0 := (mul_pos (mul_pos two_pos hpi) hT).ne'
  rw [thermoEntropy_apply, gaussianEntropy_apply]
  have hev : (fun t ↦ t * Real.log (gaussianPartitionVal n t J F)) =ᶠ[𝓝 T]
      fun t ↦ ((n : ℝ) / 2) * (t * Real.log (2 * Real.pi * t)) +
        (1 / 2 : ℝ) * (J ⬝ᵥ F⁻¹.mulVec J) := by
    refine eventually_of_mem (Ioi_mem_nhds hT) fun t ht ↦ ?_
    dsimp only
    rw [log_gaussianPartitionVal_eq n ht J F]
    have htne : t ≠ 0 := ht.ne'
    field_simp [htne]
  rw [hev.deriv_eq]
  have hlog : HasDerivAt (fun t ↦ Real.log (2 * Real.pi * t))
      ((2 * Real.pi) / (2 * Real.pi * T)) T := by
    simpa using ((hasDerivAt_id T).const_mul (2 * Real.pi)).log h2piT
  have hprod : HasDerivAt (fun t ↦ t * Real.log (2 * Real.pi * t))
      (1 * Real.log (2 * Real.pi * T) + T * ((2 * Real.pi) / (2 * Real.pi * T))) T :=
    (hasDerivAt_id T).mul hlog
  have htot := (hprod.const_mul ((n : ℝ) / 2)).add_const ((1 / 2 : ℝ) * (J ⬝ᵥ F⁻¹.mulVec J))
  rw [htot.deriv]
  have hTne : T ≠ 0 := hT.ne'
  have hpine : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hTne, hpine]

/-- Zero-source limit `H_G(T, 0) = U_G(T)` (line 431). -/
theorem gaussianEnthalpy_zero (n : ℕ) (T : ℝ) (F : Matrix (Fin n) (Fin n) ℝ) :
    gaussianEnthalpy n T 0 F = gaussianInternalEnergy n T := by
  simp [gaussianEnthalpy_apply, gaussianInternalEnergy_apply]

/-! ### 4. Conjugate Derivatives, Sharp Legendre Relation, and Total Differentials -/

private lemma quad_update_eq {n : ℕ} {F : Matrix (Fin n) (Fin n) ℝ} (hF : F.PosDef)
    (J : Fin n → ℝ) (α : Fin n) (j : ℝ) :
    Function.update J α j ⬝ᵥ F⁻¹.mulVec (Function.update J α j) =
      (J ⬝ᵥ F⁻¹.mulVec J) + 2 * (j - J α) * (F⁻¹.mulVec J) α +
        (j - J α) ^ 2 * F⁻¹ α α := by
  have hupd : Function.update J α j = J + (j - J α) • Pi.single α (1 : ℝ) := by
    ext i
    by_cases hi : i = α
    · subst hi; simp
    · simp [hi]
  have hsymm : F⁻¹.transpose = F⁻¹ := hF.inv.isHermitian
  have hcross : J ⬝ᵥ F⁻¹.mulVec (Pi.single α (1 : ℝ)) = (F⁻¹.mulVec J) α := by
    simp only [dotProduct, Matrix.mulVec, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hij : F⁻¹ i α = F⁻¹ α i := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hsymm α) i
    rw [hij, mul_comm]
  have hcross' : (Pi.single α (1 : ℝ)) ⬝ᵥ F⁻¹.mulVec J = (F⁻¹.mulVec J) α := by
    simp [dotProduct, Pi.single_apply]
  have hdiag : (Pi.single α (1 : ℝ)) ⬝ᵥ F⁻¹.mulVec (Pi.single α (1 : ℝ)) = F⁻¹ α α := by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  rw [hupd, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
    dotProduct_add, smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hcross, hcross', hdiag]
  ring

/-- Conjugate source derivative `∂_{J_α} (-T ln Z_G[T, J]) = -(F⁻¹ J)_α` (Eq. (28)). -/
theorem hasDerivAt_gaussianGibbsFreeEnergy_source {n : ℕ} {F : Matrix (Fin n) (Fin n) ℝ}
    (hF : F.PosDef) {T : ℝ} (hT : 0 < T) (J : Fin n → ℝ) (α : Fin n) :
    HasDerivAt (fun j ↦ gaussianGibbsFreeEnergy n T (Function.update J α j) F)
      (-(F⁻¹.mulVec J) α) (J α) := by
  have hlin : HasDerivAt (fun j : ℝ ↦ j - J α) 1 (J α) := (hasDerivAt_id (J α)).sub_const (J α)
  have hterm1 : HasDerivAt (fun j : ℝ ↦ 2 * (j - J α) * (F⁻¹.mulVec J) α)
      (2 * 1 * (F⁻¹.mulVec J) α) (J α) :=
    (hlin.const_mul 2).mul_const ((F⁻¹.mulVec J) α)
  have hterm2 : HasDerivAt (fun j : ℝ ↦ (j - J α) ^ 2 * F⁻¹ α α)
      ((2 * (J α - J α) ^ 1 * 1) * F⁻¹ α α) (J α) :=
    (hlin.pow 2).mul_const (F⁻¹ α α)
  have hquad : HasDerivAt
      (fun j : ℝ ↦ (J ⬝ᵥ F⁻¹.mulVec J) + 2 * (j - J α) * (F⁻¹.mulVec J) α +
        (j - J α) ^ 2 * F⁻¹ α α)
      (2 * (F⁻¹.mulVec J) α) (J α) := by
    convert ((hterm1.const_add (J ⬝ᵥ F⁻¹.mulVec J)).add hterm2) using 1
    ring
  have htot := (hquad.const_mul (1 / 2 : ℝ)).const_sub
    (-((n : ℝ) * T / 2) * Real.log (2 * Real.pi * T))
  have hfun : (fun j : ℝ ↦ -((n : ℝ) * T / 2) * Real.log (2 * Real.pi * T) -
      (1 / 2 : ℝ) * ((J ⬝ᵥ F⁻¹.mulVec J) + 2 * (j - J α) * (F⁻¹.mulVec J) α +
        (j - J α) ^ 2 * F⁻¹ α α)) =
      fun j ↦ gaussianGibbsFreeEnergy n T (Function.update J α j) F := by
    ext j
    rw [gaussianGibbsFreeEnergy_eq n hT (Function.update J α j) F, quad_update_eq hF J α j]
  rw [hfun] at htot
  convert htot using 1
  ring

/-- `deriv`-form statement of the conjugate source relation
`∂_{J_α} G_G(T, J, n) = -(F⁻¹ J)_α` (Eq. (28)). -/
theorem deriv_gaussianGibbsFreeEnergy_source {n : ℕ} {F : Matrix (Fin n) (Fin n) ℝ}
    (hF : F.PosDef) {T : ℝ} (hT : 0 < T) (J : Fin n → ℝ) (α : Fin n) :
    deriv (fun j ↦ gaussianGibbsFreeEnergy n T (Function.update J α j) F) (J α) =
      -(F⁻¹.mulVec J) α :=
  (hasDerivAt_gaussianGibbsFreeEnergy_source hF hT J α).deriv

/-- Fundamental identity `U_G - T S_G = -n η(T)` linking internal energy, entropy, and the
DOF conjugate potential `η(T) = (T / 2) ln(2 π T)`. -/
theorem gaussianInternalEnergy_sub_mul_entropy (n : ℕ) (T : ℝ) :
    gaussianInternalEnergy n T - T * gaussianEntropy n T =
      -(n : ℝ) * dofConjugatePotential T := by
  simp only [gaussianInternalEnergy_apply, gaussianEntropy_apply, dofConjugatePotential_apply]
  ring

/-- Sharp Gaussian Gibbs/Legendre identity
`G_G(T, J, n) = U_G(T) - T S_G(T) - (1 / 2) Jᵀ F⁻¹ J` (sharp Eq. (34)). -/
theorem gaussianGibbsFreeEnergy_eq_internalEnergy_sub_mul_entropy (n : ℕ) {T : ℝ} (hT : 0 < T)
    (J : Fin n → ℝ) (F : Matrix (Fin n) (Fin n) ℝ) :
    gaussianGibbsFreeEnergy n T J F =
      gaussianInternalEnergy n T - T * gaussianEntropy n T - (1 / 2) * (J ⬝ᵥ F⁻¹.mulVec J) := by
  rw [gaussianGibbsFreeEnergy_eq n hT J F, gaussianInternalEnergy_apply, gaussianEntropy_apply]
  ring

/-- Equivalent DOF-potential form `G_G(T, J, n) = -n η(T) - (1 / 2) Jᵀ F⁻¹ J` of Eq. (34). -/
theorem gaussianGibbsFreeEnergy_eq_neg_mul_dofPotential (n : ℕ) {T : ℝ} (hT : 0 < T)
    (J : Fin n → ℝ) (F : Matrix (Fin n) (Fin n) ℝ) :
    gaussianGibbsFreeEnergy n T J F =
      -(n : ℝ) * dofConjugatePotential T - (1 / 2) * (J ⬝ᵥ F⁻¹.mulVec J) := by
  rw [gaussianGibbsFreeEnergy_eq_internalEnergy_sub_mul_entropy n hT J F,
    gaussianInternalEnergy_sub_mul_entropy]

/-- Differential of the Gaussian Gibbs free energy along a smooth curve `(T(t), J(t))`
(Eq. (34)): `dG_G = -S_G dT - (1 / 2) F⁻¹ d(JJ)`. -/
theorem hasDerivAt_gaussianGibbsFreeEnergy_curve {n : ℕ} {F : Matrix (Fin n) (Fin n) ℝ}
    {T : ℝ → ℝ} {J : ℝ → Fin n → ℝ} {t₀ T' q' : ℝ} (hT₀ : 0 < T t₀)
    (hT : HasDerivAt T T' t₀)
    (hq : HasDerivAt (fun t ↦ J t ⬝ᵥ F⁻¹.mulVec (J t)) q' t₀) :
    HasDerivAt (fun t ↦ gaussianGibbsFreeEnergy n (T t) (J t) F)
      (-gaussianEntropy n (T t₀) * T' - (1 / 2) * q') t₀ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2piT : 2 * Real.pi * T t₀ ≠ 0 := (mul_pos (mul_pos two_pos hpi) hT₀).ne'
  have hlog : HasDerivAt (fun t ↦ Real.log (2 * Real.pi * T t))
      ((2 * Real.pi * T') / (2 * Real.pi * T t₀)) t₀ :=
    (hT.const_mul (2 * Real.pi)).log h2piT
  have hprod : HasDerivAt (fun t ↦ T t * Real.log (2 * Real.pi * T t))
      (T' * Real.log (2 * Real.pi * T t₀) +
        T t₀ * ((2 * Real.pi * T') / (2 * Real.pi * T t₀))) t₀ :=
    hT.mul hlog
  have htot := (hprod.const_mul (-((n : ℝ) / 2))).sub (hq.const_mul (1 / 2 : ℝ))
  have hev : (fun t ↦ gaussianGibbsFreeEnergy n (T t) (J t) F) =ᶠ[𝓝 t₀]
      fun t ↦ -((n : ℝ) / 2) * (T t * Real.log (2 * Real.pi * T t)) -
        (1 / 2 : ℝ) * (J t ⬝ᵥ F⁻¹.mulVec (J t)) := by
    refine eventually_of_mem (hT.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hT₀)) fun t ht ↦ ?_
    dsimp only
    rw [gaussianGibbsFreeEnergy_eq n ht (J t) F]
    ring
  convert htot.congr_of_eventuallyEq hev using 1
  rw [gaussianEntropy_apply]
  have hTne : T t₀ ≠ 0 := hT₀.ne'
  have hpine : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hTne, hpine]

/-- Total differential of the Gaussian enthalpy along a curve `(T(t), J(t))` (Eq. (41)):
`dH_G = (n / 2) dT - (1 / 2) F⁻¹ d(JJ)`. -/
theorem hasDerivAt_gaussianEnthalpy_curve {n : ℕ} {F : Matrix (Fin n) (Fin n) ℝ}
    {T : ℝ → ℝ} {J : ℝ → Fin n → ℝ} {t₀ T' q' : ℝ}
    (hT : HasDerivAt T T' t₀)
    (hq : HasDerivAt (fun t ↦ J t ⬝ᵥ F⁻¹.mulVec (J t)) q' t₀) :
    HasDerivAt (fun t ↦ gaussianEnthalpy n (T t) (J t) F)
      (((n : ℝ) / 2) * T' - (1 / 2) * q') t₀ := by
  have heq : (fun t ↦ gaussianEnthalpy n (T t) (J t) F) =
      fun t ↦ ((n : ℝ) / 2) * T t - (1 / 2 : ℝ) * (J t ⬝ᵥ F⁻¹.mulVec (J t)) := by
    ext t; simp [gaussianEnthalpy_apply]; ring
  rw [heq]
  exact (hT.const_mul ((n : ℝ) / 2)).sub (hq.const_mul (1 / 2 : ℝ))

/-- Differential of the Gaussian internal energy `dU_G = (n / 2) dT` (Eqs. (42), (45)). -/
theorem hasDerivAt_gaussianInternalEnergy (n : ℕ) (T : ℝ) :
    HasDerivAt (fun t ↦ gaussianInternalEnergy n t) ((n : ℝ) / 2) T := by
  have heq : (fun t ↦ gaussianInternalEnergy n t) = fun t ↦ ((n : ℝ) / 2) * t := by
    ext t; simp [gaussianInternalEnergy_apply]; ring
  rw [heq]
  simpa using (hasDerivAt_id T).const_mul ((n : ℝ) / 2)

/-- Differential of the Gaussian entropy `dS_G = (n / (2 T)) dT` for `0 < T` (Eq. (43)). -/
theorem hasDerivAt_gaussianEntropy (n : ℕ) {T : ℝ} (hT : 0 < T) :
    HasDerivAt (fun t ↦ gaussianEntropy n t) ((n : ℝ) / (2 * T)) T := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2piT : 2 * Real.pi * T ≠ 0 := (mul_pos (mul_pos two_pos hpi) hT).ne'
  have hlog : HasDerivAt (fun t ↦ Real.log (2 * Real.pi * t))
      ((2 * Real.pi) / (2 * Real.pi * T)) T := by
    simpa using ((hasDerivAt_id T).const_mul (2 * Real.pi)).log h2piT
  have htot := (hlog.add_const 1).const_mul ((n : ℝ) / 2)
  have heq : (fun t ↦ ((n : ℝ) / 2) * (Real.log (2 * Real.pi * t) + 1)) =
      fun t ↦ gaussianEntropy n t := by
    ext t; simp [gaussianEntropy_apply]
  rw [heq] at htot
  convert htot using 1
  have hTne : T ≠ 0 := hT.ne'
  have hpine : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hTne, hpine]

end

end Papers.arxiv_2411_13625
