module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhrubajyoti Ghosh, Tucker McElroy,
   Soumendra Lahiri, "Polyspectral Mean Estimation of General Nonlinear Processes",
   arXiv:2410.15187 (v1, arXiv:2410.15187v1), https://arxiv.org/abs/2410.15187. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/
public import Papers.arxiv_2410_15187.TruncationCLT
public import Papers.arxiv_2410_15187.NullBispectrum
public import TauCeti.Probability.Distributions.ChiSquared.Basic

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Independence.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Theorem 2: Asymptotic Null Distribution of the BLT Statistic (`arXiv:2410.15187v1`)

Formalizes Theorem 2 (`\label{thm:lin-test}`) of `arXiv:2410.15187v1` under standard Lean axioms:
* `posSemidef_bltCovMatrix`, `posSemidef_bltCovMatrix_twoSidedLinearProcess`:
  positive semidefiniteness of the normalized BLT covariance matrix `\mathbb{CV}_{BLT}^{(M)}`;
* `bltEigenval`, `bltEigenval_nonneg`, `bltEigenval_mem_spectrum`: eigenvalues
  `\nu_1, \dots, \nu_{(M+1)^2 - 1}` of `\mathbb{CV}_{BLT}^{(M)}`;
* `hasLaw_norm_sq_multivariateGaussian_eq_sum_eigenvalues`: spectral representation
  `‖Z‖^2 =^d \sum_i \nu_i \zeta_i` for `Z \sim N(0, S)` and i.i.d. `\zeta_i \sim \chi^2_1`;
* `thm_lin_test_of_summable_int_abs_mul` and `thm_lin_test`: weak convergence of
  `\mathcal{T}_{BLT}` to `\sum_{j=1}^{(M+1)^2-1} \nu_j \zeta_j` under `H_0: X_t = ψ(B)ε_t`
  with centered i.i.d. `L^6` innovations, `∑_j |j|^7 |ψ_j| < ∞`, nonvanishing transfer function,
  and positive BLT asymptotic variances.
-/

@[expose] public section
namespace Papers.arxiv_2410_15187
open Complex ComplexConjugate Filter Finset MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal InnerProductSpace MatrixOrder NNReal Topology

section LinearityTest

private noncomputable def bltNormWeight {Ω : Type*} [MeasurableSpace Ω] (M : ℕ)
    (X : ℤ → Ω → ℝ) (P : Measure Ω) (ψ : ℤ → ℝ) (v : bltFreqGrid M) (θ : Fin 2 → ℝ) : ℂ :=
  (((Real.sqrt (asympVar X P (bltWeight ψ v.1.1 v.1.2)))⁻¹ : ℝ) : ℂ) *
    bltWeight ψ v.1.1 v.1.2 θ

private lemma bltNormWeight_eq {Ω : Type*} [MeasurableSpace Ω] (M : ℕ)
    (X : ℤ → Ω → ℝ) (P : Measure Ω) (ψ : ℤ → ℝ) (v : bltFreqGrid M) :
    bltNormWeight M X P ψ v =
      fun θ ↦ (((Real.sqrt (asympVar X P (bltWeight ψ v.1.1 v.1.2)))⁻¹ : ℝ) : ℂ) *
        bltWeight ψ v.1.1 v.1.2 θ := rfl

private lemma bltCovMatrix_eq_asympCovMatrix {Ω : Type*} [MeasurableSpace Ω] {M : ℕ}
    (X : ℤ → Ω → ℝ) (P : Measure Ω) (ψ : ℤ → ℝ)
    (hvar : ∀ v ∈ bltFreqGrid M, 0 < asympVar X P (bltWeight ψ v.1 v.2)) :
    bltCovMatrix M X P ψ = asympCovMatrix X P (bltNormWeight M X P ψ) := by
  ext u v
  rw [bltCovMatrix_apply, asympCovMatrix_apply, bltNormWeight_eq, bltNormWeight_eq,
    asympCov_smul_left, asympCov_smul_right, Complex.conj_ofReal]
  have hu : 0 < asympVar X P (bltWeight ψ u.1.1 u.1.2) := hvar u.1 u.2
  have hv : 0 < asympVar X P (bltWeight ψ v.1.1 v.1.2) := hvar v.1 v.2
  have hmul :
      (((Real.sqrt (asympVar X P (bltWeight ψ u.1.1 u.1.2)))⁻¹ : ℝ) : ℂ) *
        (((Real.sqrt (asympVar X P (bltWeight ψ v.1.1 v.1.2)))⁻¹ : ℝ) : ℂ) *
        asympCov X P (bltWeight ψ u.1.1 u.1.2) (bltWeight ψ v.1.1 v.1.2) =
      (((Real.sqrt (asympVar X P (bltWeight ψ u.1.1 u.1.2) *
          asympVar X P (bltWeight ψ v.1.1 v.1.2)))⁻¹ : ℝ) : ℂ) *
        asympCov X P (bltWeight ψ u.1.1 u.1.2) (bltWeight ψ v.1.1 v.1.2) := by
    congr 1
    norm_cast
    rw [Real.sqrt_mul hu.le, mul_inv]
  rw [← mul_assoc, hmul, Complex.re_ofReal_mul, div_eq_inv_mul]

/-- Positive semidefiniteness of `\mathbb{CV}_{BLT}^{(M)}` under Proposition 2 regularity and
positivity of each diagonal BLT asymptotic variance. -/
theorem posSemidef_bltCovMatrix {Ω : Type*} [MeasurableSpace Ω] {M : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℤ → Ω → ℝ}
    (hmean : IsZeroMean X P) (hX : IsMomentStationaryUpTo 6 X P)
    (hh : ∀ r : ℕ, 2 ≤ r → r ≤ 6 → HasAssumptionA r X P)
    {ψ : ℤ → ℝ} (hψ : Summable fun n : ℤ ↦ |ψ n|)
    (hψ_ne : ∀ θ : ℝ, filterTransferFun ψ θ ≠ 0)
    (hvar : ∀ v ∈ bltFreqGrid M, 0 < asympVar X P (bltWeight ψ v.1 v.2)) :
    (bltCovMatrix M X P ψ).PosSemidef := by
  rw [bltCovMatrix_eq_asympCovMatrix X P ψ hvar]
  exact posSemidef_asympCovMatrix (k := 2) (by omega) hmean hX hh
    (fun v ↦ by
      rw [bltNormWeight_eq]
      exact (isHermitianWeight_bltWeight ψ v.1.1 v.1.2).smul_real _)
    (fun v ↦ (isBoundedOnTorus_bltWeight hψ hψ_ne v.1.1 v.1.2).smul _)
    (fun v ↦ (isAEContinuousOnTorus_bltWeight hψ hψ_ne v.1.1 v.1.2).smul _)

/-- Positive semidefiniteness of `\mathbb{CV}_{BLT}^{(M)}` for a two-sided linear process
driven by centered `L^6` i.i.d. innovations with `∑ |n| |ψ n| < ∞` and nonvanishing transfer
function. -/
theorem posSemidef_bltCovMatrix_twoSidedLinearProcess {Ω : Type*} [MeasurableSpace Ω] {M : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {ψ : ℤ → ℝ} {ε : ℤ → Ω → ℝ}
    (hε : IsTwoSidedIID ε P) (hmean : ∫ ω, ε 0 ω ∂P = 0) (hεLp : MemLp (ε 0) 6 P)
    (hψ1 : Summable fun n : ℤ ↦ |(n : ℝ)| * |ψ n|)
    (hψ_ne : ∀ θ : ℝ, filterTransferFun ψ θ ≠ 0)
    (hvar : ∀ v ∈ bltFreqGrid M,
      0 < asympVar (twoSidedLinearProcess ψ ε) P (bltWeight ψ v.1 v.2)) :
    (bltCovMatrix M (twoSidedLinearProcess ψ ε) P ψ).PosSemidef := by
  have hψ := summable_abs_of_summable_int_abs_mul hψ1
  have hzm : IsZeroMean (twoSidedLinearProcess ψ ε) P := fun t ↦ by
    rw [integral_twoSidedLinearProcess hε (hεLp.mono_exponent (by norm_num)) hψ t, hmean,
      zero_mul]
  have hstat : IsMomentStationaryUpTo 6 (twoSidedLinearProcess ψ ε) P :=
    isMomentStationaryUpTo_twoSidedLinearProcess (by omega) hε hεLp hψ
  have hh : ∀ r : ℕ, 2 ≤ r → r ≤ 6 → HasAssumptionA r (twoSidedLinearProcess ψ ε) P :=
    fun r hr₁ hr₂ ↦ by
      obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
      rw [hasAssumptionA_succ_iff]
      exact hasCumulantFirstMoment_twoSidedLinearProcess hε
        (hεLp.mono_exponent (by exact_mod_cast (by omega : m + 1 ≤ 6))) hψ1
  exact posSemidef_bltCovMatrix hzm hstat hh hψ hψ_ne hvar

/-- Decreasingly ordered eigenvalues `\nu_1, \dots, \nu_{(M+1)^2 - 1}` of `\mathbb{CV}_{BLT}^{(M)}`.
-/
noncomputable def bltEigenval {Ω : Type*} [MeasurableSpace Ω] (M : ℕ)
    (X : ℤ → Ω → ℝ) (P : Measure Ω) (ψ : ℤ → ℝ)
    (hherm : (bltCovMatrix M X P ψ).IsHermitian) (j : Fin ((M + 1) ^ 2 - 1)) : ℝ :=
  hherm.eigenvalues₀ (Fin.cast (by simp [card_bltFreqGrid]) j)

theorem bltEigenval_def {Ω : Type*} [MeasurableSpace Ω] (M : ℕ)
    (X : ℤ → Ω → ℝ) (P : Measure Ω) (ψ : ℤ → ℝ)
    (hherm : (bltCovMatrix M X P ψ).IsHermitian) (j : Fin ((M + 1) ^ 2 - 1)) :
    bltEigenval M X P ψ hherm j =
      hherm.eigenvalues₀ (Fin.cast (by simp [card_bltFreqGrid]) j) := rfl

theorem bltEigenval_nonneg {Ω : Type*} [MeasurableSpace Ω] {M : ℕ}
    {X : ℤ → Ω → ℝ} {P : Measure Ω} {ψ : ℤ → ℝ}
    (hpsd : (bltCovMatrix M X P ψ).PosSemidef) (j : Fin ((M + 1) ^ 2 - 1)) :
    0 ≤ bltEigenval M X P ψ hpsd.isHermitian j :=
  hpsd.eigenvalues₀_nonneg _

theorem bltEigenval_mem_spectrum {Ω : Type*} [MeasurableSpace Ω] {M : ℕ}
    {X : ℤ → Ω → ℝ} {P : Measure Ω} {ψ : ℤ → ℝ}
    (hherm : (bltCovMatrix M X P ψ).IsHermitian) (j : Fin ((M + 1) ^ 2 - 1)) :
    bltEigenval M X P ψ hherm j ∈ spectrum ℝ (bltCovMatrix M X P ψ) := by
  rw [bltEigenval_def, ← hherm.eigenvalues_apply_equivOfCardEq]
  exact hherm.eigenvalues_mem_spectrum_real _

/-- **Spectral chi-squared law of the squared Euclidean norm of a centered Gaussian**:
if `Z ~ N(0, S)` on `EuclideanSpace ℝ ι` (`S.PosSemidef`) and `ζ i ~ χ²_1` are i.i.d., then
`‖Z‖^2` has the same law as `∑ i, λ_i ζ_i`. -/
theorem hasLaw_norm_sq_multivariateGaussian_eq_sum_eigenvalues
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω' Ω'' : Type*} [MeasurableSpace Ω'] [MeasurableSpace Ω'']
    {P' : Measure Ω'} {P'' : Measure Ω''}
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {Z : Ω' → EuclideanSpace ℝ ι} (hZ : HasLaw Z (multivariateGaussian 0 S) P')
    {ζ : ι → Ω'' → ℝ} (hζ_ind : iIndepFun ζ P'')
    (hζ_law : ∀ i, HasLaw (ζ i) (TauCeti.Probability.chiSquaredMeasure 1) P'') :
    P'.map (fun ω' ↦ ‖Z ω'‖ ^ 2) =
      P''.map (fun ω'' ↦ ∑ i : ι, hS.isHermitian.eigenvalues i * ζ i ω'') := by
  let μStd : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  have hL_quad : P'.map (fun ω' ↦ ‖Z ω'‖ ^ 2) =
      μStd.map (fun c : ι → ℝ ↦ ∑ i : ι, hS.isHermitian.eigenvalues i * (c i) ^ 2) := by
    have hcomp_norm : (fun ω' ↦ ‖Z ω'‖ ^ 2) = (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) ∘ Z := rfl
    have hsqrt_map := TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt S
    have hquad_eq (x : EuclideanSpace ℝ ι) :
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) x‖ ^ 2 =
          ⟪x, S.toEuclideanLin x⟫_ℝ := by
      let y := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) x
      have hy1 : (1 : Matrix ι ι ℝ).toEuclideanLin y = y := by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
      have hsq : CFC.sqrt S * (1 : Matrix ι ι ℝ) * CFC.sqrt S = S := by
        rw [Matrix.mul_one, CFC.sqrt_mul_sqrt_self S hS.nonneg]
      calc ‖y‖ ^ 2 = ⟪y, y⟫_ℝ := (inner_self_eq_norm_sq_to_K y).symm
        _ = ⟪y, (1 : Matrix ι ι ℝ).toEuclideanLin y⟫_ℝ := by rw [hy1]
        _ = ⟪x, (CFC.sqrt S * 1 * CFC.sqrt S).toEuclideanLin x⟫_ℝ :=
          Matrix.inner_toEuclideanCLM_sqrt_toEuclideanLin S 1 x
        _ = ⟪x, S.toEuclideanLin x⟫_ℝ := by rw [hsq]
    have hbasis_meas :
        Measurable (fun c : ι → ℝ ↦ ∑ i : ι, c i • hS.isHermitian.eigenvectorBasis i) :=
      Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).smul measurable_const
    have hspec_eq (c : ι → ℝ) :
        ⟪∑ i : ι, c i • hS.isHermitian.eigenvectorBasis i,
            S.toEuclideanLin (∑ i : ι, c i • hS.isHermitian.eigenvectorBasis i)⟫_ℝ =
          ∑ i : ι, hS.isHermitian.eigenvalues i * (c i) ^ 2 := by
      simpa [Real.norm_eq_abs] using
        hS.isHermitian.inner_toEuclideanLin_sum_smul_eigenvectorBasis c
    rw [hcomp_norm,
      ← (by fun_prop : Measurable fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2).aemeasurable
        |>.map_map_of_aemeasurable hZ.aemeasurable,
      hZ.map_eq, hsqrt_map, Measure.map_map (by fun_prop) (by fun_prop)]
    simp_rw [Function.comp_def, hquad_eq]
    rw [ProbabilityTheory.stdGaussian_eq_map_pi_orthonormalBasis hS.isHermitian.eigenvectorBasis,
      Measure.map_map (by fun_prop) hbasis_meas]
    simp_rw [Function.comp_def, hspec_eq]
    rfl
  have hR_quad : P''.map (fun ω'' ↦ ∑ i : ι, hS.isHermitian.eigenvalues i * ζ i ω'') =
      μStd.map (fun c : ι → ℝ ↦ ∑ i : ι, hS.isHermitian.eigenvalues i * (c i) ^ 2) := by
    have hpi_ζ : P''.map (fun ω'' i ↦ ζ i ω'') =
        Measure.pi fun _ : ι ↦ TauCeti.Probability.chiSquaredMeasure 1 := by
      rw [hζ_ind.map_fun_eq_pi_map (fun i ↦ (hζ_law i).aemeasurable)]
      congr 1; funext i; exact (hζ_law i).map_eq
    have h_sq_chi : ∀ _ : ι, SigmaFinite ((gaussianReal 0 1).map (fun x : ℝ ↦ x ^ 2)) :=
      fun _ ↦ by
        rw [TauCeti.Probability.gaussianReal_map_sq]
        have := TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one
        infer_instance
    have hpi_sq : (Measure.pi fun _ : ι ↦ TauCeti.Probability.chiSquaredMeasure 1) =
        μStd.map (fun (c : ι → ℝ) i ↦ (c i) ^ 2) := by
      simp only [← TauCeti.Probability.gaussianReal_map_sq]
      exact (Measure.pi_map_pi fun _ ↦
        (by fun_prop : Measurable fun x : ℝ ↦ x ^ 2).aemeasurable).symm
    have hcomp1 : (fun ω'' ↦ ∑ i : ι, hS.isHermitian.eigenvalues i * ζ i ω'') =
        (fun y : ι → ℝ ↦ ∑ i : ι, hS.isHermitian.eigenvalues i * y i) ∘
          (fun ω'' i ↦ ζ i ω'') := rfl
    have hcomp2 : (fun y : ι → ℝ ↦ ∑ i : ι, hS.isHermitian.eigenvalues i * y i) ∘
          (fun (c : ι → ℝ) i ↦ (c i) ^ 2) =
        fun c : ι → ℝ ↦ ∑ i : ι, hS.isHermitian.eigenvalues i * (c i) ^ 2 := rfl
    rw [hcomp1,
      ← (by fun_prop : Measurable fun y : ι → ℝ ↦
          ∑ i : ι, hS.isHermitian.eigenvalues i * y i).aemeasurable.map_map_of_aemeasurable
        (.of_eval fun i ↦ (hζ_law i).aemeasurable),
      hpi_ζ, hpi_sq, Measure.map_map (by fun_prop) (by fun_prop), hcomp2]
  exact hL_quad.trans hR_quad.symm

lemma summable_int_abs_mul_of_pow_seven {ψ : ℤ → ℝ}
    (hψ7 : Summable fun j : ℤ ↦ |(j : ℝ)| ^ 7 * |ψ j|) :
    Summable fun j : ℤ ↦ |(j : ℝ)| * |ψ j| := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ ?_) hψ7
  by_cases hj : j = 0
  · subst hj; simp
  · have h1 : (1 : ℝ) ≤ |(j : ℝ)| := by
      have : (1 : ℤ) ≤ |j| := Int.one_le_abs hj
      exact_mod_cast this
    have hp : |(j : ℝ)| ≤ |(j : ℝ)| ^ 7 := by
      calc |(j : ℝ)| = |(j : ℝ)| * 1 := (mul_one _).symm
        _ ≤ |(j : ℝ)| * |(j : ℝ)| ^ 6 :=
            mul_le_mul_of_nonneg_left (one_le_pow₀ h1) (abs_nonneg _)
        _ = |(j : ℝ)| ^ 7 := by ring
    exact mul_le_mul_of_nonneg_right hp (abs_nonneg _)

/-- **Theorem 2 (`\label{thm:lin-test}`, sharp first-moment filter hypothesis)**:
under `H_0: X_t = ψ(B)ε_t` with centered i.i.d. `L^6` innovations, `∑_j |j| |ψ_j| < ∞`,
nonvanishing transfer function `ψ(e^{-iθ}) ≠ 0`, and positive BLT asymptotic variances
`0 < V_{g_{j,k}, g_{j,k}}`, the BLT statistic `\mathcal{T}_{BLT}` converges in distribution to
`∑_{j=1}^{(M+1)^2-1} ν_j ζ_j` where `ν_j` are the eigenvalues of `\mathbb{CV}_{BLT}^{(M)}` and
`ζ_j` are i.i.d. `χ²_1`. -/
theorem thm_lin_test_of_summable_int_abs_mul {M : ℕ}
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {ψ : ℤ → ℝ} (hψ1 : Summable fun j : ℤ ↦ |(j : ℝ)| * |ψ j|)
    (hψ_ne : ∀ θ : ℝ, filterTransferFun ψ θ ≠ 0)
    {ε : ℤ → Ω → ℝ} (hε : IsTwoSidedIID ε P) (hmean : ∫ ω, ε 0 ω ∂P = 0)
    (hεLp : MemLp (ε 0) 6 P)
    (hvar_pos : ∀ v ∈ bltFreqGrid M,
      0 < asympVar (twoSidedLinearProcess ψ ε) P (bltWeight ψ v.1 v.2))
    {ζ : Fin ((M + 1) ^ 2 - 1) → Ω' → ℝ} (hζ_ind : iIndepFun ζ P')
    (hζ_law : ∀ j, HasLaw (ζ j) (TauCeti.Probability.chiSquaredMeasure 1) P') :
    TendstoInDistribution (fun (T : ℕ) ω ↦ bltStat M T (twoSidedLinearProcess ψ ε) P ψ ω)
      atTop
      (fun ω' ↦ ∑ j : Fin ((M + 1) ^ 2 - 1),
        bltEigenval M (twoSidedLinearProcess ψ ε) P ψ
          (isHermitian_bltCovMatrix_twoSidedLinearProcess hε hεLp hψ1 hψ_ne) j * ζ j ω')
      (fun _ ↦ P) P' := by
  let X := twoSidedLinearProcess ψ ε
  have hψ := summable_abs_of_summable_int_abs_mul hψ1
  let gNorm : bltFreqGrid M → (Fin 2 → ℝ) → ℂ := bltNormWeight M X P ψ
  have hg : ∀ v, IsHermitianWeight (gNorm v) := fun v ↦ by
    rw [show gNorm v = bltNormWeight M X P ψ v from rfl, bltNormWeight_eq]
    exact (isHermitianWeight_bltWeight ψ v.1.1 v.1.2).smul_real _
  have hb : ∀ v, IsBoundedOnTorus (gNorm v) := fun v ↦
    (isBoundedOnTorus_bltWeight hψ hψ_ne v.1.1 v.1.2).smul _
  have hc : ∀ v, IsAEContinuousOnTorus (gNorm v) := fun v ↦
    (isAEContinuousOnTorus_bltWeight hψ hψ_ne v.1.1 v.1.2).smul _
  have hrate : ∀ v, HasDiscretizationRate (gNorm v) := fun v ↦
    (hasDiscretizationRate_bltWeight hψ1 hψ_ne v.1.1 v.1.2).smul _
  have hcov_eq : asympCovMatrix X P gNorm = bltCovMatrix M X P ψ :=
    (bltCovMatrix_eq_asympCovMatrix X P ψ hvar_pos).symm
  have hpsd := posSemidef_bltCovMatrix_twoSidedLinearProcess hε hmean hεLp hψ1 hψ_ne hvar_pos
  have hclt := covCorr_twoSidedLinearProcess_complex_clt (ι := bltFreqGrid M) (k := 2)
    (by omega) hψ1 hε hmean (by simpa using hεLp) hg hb hc hrate
    (HasLaw.id (μ := multivariateGaussian 0 (asympCovMatrix X P gNorm)))
  let F : (bltFreqGrid M → ℂ) → ℝ := fun y ↦ ∑ v : bltFreqGrid M, ‖y v‖ ^ 2
  have hF_cont : Continuous F := by fun_prop
  have htend := hclt.continuous_comp hF_cont
  dsimp only [Function.comp_def, id_eq] at htend
  have hε3 : MemLp (ε 0) 3 P := hεLp.mono_exponent (by norm_num)
  have hLHS : (fun (T : ℕ) ω ↦ F fun v : bltFreqGrid M ↦ (√(T : ℝ) : ℂ) *
        (polyspectralMeanEst T X (gNorm v) ω - polyspectralMean X P (gNorm v))) =
      fun (T : ℕ) ω ↦ bltStat M T X P ψ ω := by
    ext T ω
    dsimp only [F, gNorm]
    rw [bltStat_apply, ← Finset.sum_coe_sort (bltFreqGrid M)]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hM0 : polyspectralMean X P (bltWeight ψ v.1.1 v.1.2) = 0 :=
      polyspectralMean_bltWeight_eq_zero_of_mem hε hε3 hψ hψ_ne v.2
    rw [bltNormWeight_eq, polyspectralMean_smul, hM0, mul_zero, sub_zero,
      polyspectralMeanEst_smul]
    have hv_pos : 0 < asympVar X P (bltWeight ψ v.1.1 v.1.2) := hvar_pos v.1 v.2
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg T), inv_pow, Real.sq_sqrt hv_pos.le]
    ring
  have hRHS : (fun z : EuclideanSpace ℝ (bltFreqGrid M) ↦ F fun v ↦ (z v : ℂ)) =
      fun z ↦ ‖z‖ ^ 2 := by
    ext z
    dsimp only [F]
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hLHS, hRHS, hcov_eq] at htend
  let e₀ : Fin (Fintype.card (bltFreqGrid M)) ≃ bltFreqGrid M :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (bltFreqGrid M)))
  let c₀ : Fin ((M + 1) ^ 2 - 1) ≃ Fin (Fintype.card (bltFreqGrid M)) :=
    (Fin.castOrderIso (by simp [card_bltFreqGrid])).toEquiv
  let e : Fin ((M + 1) ^ 2 - 1) ≃ bltFreqGrid M := c₀.trans e₀
  let ζ' : bltFreqGrid M → Ω' → ℝ := fun v ω' ↦ ζ (e.symm v) ω'
  have hζ'_ind : iIndepFun ζ' P' := hζ_ind.precomp e.symm.injective
  have hζ'_law : ∀ v : bltFreqGrid M,
      HasLaw (ζ' v) (TauCeti.Probability.chiSquaredMeasure 1) P' := fun v ↦ hζ_law (e.symm v)
  have hlaw_eq := hasLaw_norm_sq_multivariateGaussian_eq_sum_eigenvalues hpsd
    (HasLaw.id (μ := multivariateGaussian 0 (bltCovMatrix M X P ψ))) hζ'_ind hζ'_law
  have hsum_eq : (fun ω' ↦ ∑ v : bltFreqGrid M, hpsd.isHermitian.eigenvalues v * ζ' v ω') =
      fun ω' ↦ ∑ j : Fin ((M + 1) ^ 2 - 1),
        bltEigenval M X P ψ (isHermitian_bltCovMatrix_twoSidedLinearProcess hε hεLp hψ1 hψ_ne) j *
          ζ j ω' := by
    ext ω'
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hζ_eq : ζ' (e j) ω' = ζ j ω' := by simp [ζ']
    rw [hζ_eq]
    congr 1
    simp only [bltEigenval_def, e, c₀, e₀, Equiv.trans_apply, RelIso.coe_fn_toEquiv,
      Fin.castOrderIso_apply, hpsd.isHermitian.eigenvalues_apply_equivOfCardEq]
  rw [hsum_eq] at hlaw_eq
  simp only [id_eq] at hlaw_eq
  have hae_lim : AEMeasurable (fun ω' ↦ ∑ j : Fin ((M + 1) ^ 2 - 1),
      bltEigenval M X P ψ
        (isHermitian_bltCovMatrix_twoSidedLinearProcess hε hεLp hψ1 hψ_ne) j * ζ j ω') P' :=
    Finset.aemeasurable_fun_sum _ fun j _ ↦ (aemeasurable_const.mul (hζ_law j).aemeasurable)
  have hprob :
      (⟨(multivariateGaussian 0 (bltCovMatrix M X P ψ)).map fun z ↦ ‖z‖ ^ 2,
          (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance⟩ :
          ProbabilityMeasure ℝ) =
        ⟨P'.map fun ω' ↦ ∑ j : Fin ((M + 1) ^ 2 - 1),
            bltEigenval M X P ψ
              (isHermitian_bltCovMatrix_twoSidedLinearProcess hε hεLp hψ1 hψ_ne) j * ζ j ω',
          (Measure.isProbabilityMeasure_map_iff hae_lim).mpr inferInstance⟩ :=
    Subtype.ext hlaw_eq
  exact ⟨htend.forall_aemeasurable, hae_lim, by simpa only [hprob] using htend.tendsto⟩

/-- **Theorem 2 (`\label{thm:lin-test}`)**:
under `H_0: X_t = ψ(B)ε_t` with centered i.i.d. innovations satisfying `E[ε_0^6] < ∞`,
`∑_j |j|^7 |ψ_j| < ∞`, nonvanishing transfer function `ψ(e^{-iθ}) ≠ 0`, and positive BLT
asymptotic variances `0 < V_{g_{j,k}, g_{j,k}}`, the BLT statistic `\mathcal{T}_{BLT}` converges
in distribution to `∑_{j=1}^{(M+1)^2-1} ν_j ζ_j`, where `ν_j` are the eigenvalues of
`\mathbb{CV}_{BLT}^{(M)}` and `ζ_j` are i.i.d. `χ²_1`. -/
theorem thm_lin_test {M : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {ψ : ℤ → ℝ} (hψ7 : Summable fun j : ℤ ↦ |(j : ℝ)| ^ 7 * |ψ j|)
    (hψ_ne : ∀ θ : ℝ, filterTransferFun ψ θ ≠ 0)
    {ε : ℤ → Ω → ℝ} (hε : IsTwoSidedIID ε P) (hmean : ∫ ω, ε 0 ω ∂P = 0)
    (hεLp : MemLp (ε 0) 6 P)
    (hvar_pos : ∀ v ∈ bltFreqGrid M,
      0 < asympVar (twoSidedLinearProcess ψ ε) P (bltWeight ψ v.1 v.2))
    {ζ : Fin ((M + 1) ^ 2 - 1) → Ω' → ℝ} (hζ_ind : iIndepFun ζ P')
    (hζ_law : ∀ j, HasLaw (ζ j) (TauCeti.Probability.chiSquaredMeasure 1) P') :
    TendstoInDistribution (fun (T : ℕ) ω ↦ bltStat M T (twoSidedLinearProcess ψ ε) P ψ ω)
      atTop
      (fun ω' ↦ ∑ j : Fin ((M + 1) ^ 2 - 1),
        bltEigenval M (twoSidedLinearProcess ψ ε) P ψ
          (isHermitian_bltCovMatrix_twoSidedLinearProcess hε hεLp
            (summable_int_abs_mul_of_pow_seven hψ7) hψ_ne) j * ζ j ω')
      (fun _ ↦ P) P' :=
  thm_lin_test_of_summable_int_abs_mul (summable_int_abs_mul_of_pow_seven hψ7) hψ_ne hε hmean
    hεLp hvar_pos hζ_ind hζ_law

end LinearityTest

end Papers.arxiv_2410_15187
