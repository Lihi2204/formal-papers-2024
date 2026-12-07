module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahrad Mohammadzadeh, Juan David Guerra,
   Marco Bonizzato, Reihaneh Rabbany, Golnoosh Farnadi, "Hallucination Detox: Sensitivity
   Dropout (SenD) for Large Language Model Training", arXiv:2410.15460 (v5),
   https://arxiv.org/abs/2410.15460, DOI: https://doi.org/10.18653/v1/2025.acl-long.276.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_15460.ChebyshevKPM
public import Papers.arxiv_2410_15460.StochasticAndSenD
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.MeasureTheory.Measure.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# End-to-End Efficient EigenScore (EES) Estimator and Error Bounds

Combines the Chebyshev KPM spectral approximation (`ChebyshevKPM`) and the Gaussian Hutchinson
stochastic DOS moment estimator (`StochasticAndSenD`) to formalize Algorithm 1 (`alg:ees`) of
Mohammadzadeh et al. (`arXiv:2410.15460v5`) end to end under standard Lean axioms:

1. **Deterministic & Stochastic EES estimators**: `kpmApprox` (`∑_{m=0}^M c_m d_m`),
   `eesEstimator` (`∑_{m=0}^M d̂_m c_m`), `eesLogEstimator`
   (using `c_m = chebyshevCoeff logUnit m`), `eesFromEmbedding`, and the positive-definite
   regularized scaled Gram matrix `regularizedScaledGramMatrix`.
2. **Exact unbiasedness**: `integral_eesEstimator_eq_kpmApprox_gaussian`,
   `integral_eesLogEstimator_eq_kpmApprox_gaussian`, and
   `integral_eesFromEmbedding_eq_kpmApprox_gaussian` show that for any `N_z > 0` independent
   standard Gaussian probe vectors, the expectation equals `kpmApprox`.
3. **End-to-end concentration**: `measureReal_abs_eesEstimator_sub_kpmApprox_ge_le_gaussian`,
   `measureReal_abs_eesEstimator_sub_eigenScore_ge_le_gaussian`,
   `measureReal_abs_eesLogEstimator_sub_eigenScore_ge_le_gaussian`, and
   `measureReal_abs_eesEstimator_regularizedScaledGram_sub_eigenScore_ge_le_gaussian` combine the
   uniform-in-degree Hanson-Wright tail bound with the KPM truncation error bound to bound
   `|eesEstimator - eigenScore|` with high probability, instantiated on a standardized `2 × 2`
   embedding matrix in `exists_end_to_end_ees_witness`.

## Main declarations

- `Papers.arxiv_2410_15460.kpmApprox`: Deterministic KPM approximation `∑_{m=0}^M c_m d_m`.
- `Papers.arxiv_2410_15460.eesEstimator`: Stochastic EES estimator `∑_{m=0}^M d̂_m c_m`
  (repaired `alg:ees` line 303 and `equation:final_ees`).
- `Papers.arxiv_2410_15460.eesLogEstimator`, `Papers.arxiv_2410_15460.eesFromEmbedding`,
  `Papers.arxiv_2410_15460.regularizedScaledGramMatrix`: Log-coefficient EES estimator, full
  Algorithm 1 pipeline, and positive-definite regularized scaled Gram matrix.
- `Papers.arxiv_2410_15460.integral_eesEstimator_eq_kpmApprox_gaussian`,
  `Papers.arxiv_2410_15460.integral_eesLogEstimator_eq_kpmApprox_gaussian`,
  `Papers.arxiv_2410_15460.integral_eesFromEmbedding_eq_kpmApprox_gaussian`: Exact unbiasedness.
- `Papers.arxiv_2410_15460.measureReal_abs_eesEstimator_sub_eigenScore_ge_le_gaussian`,
  `Papers.arxiv_2410_15460.measureReal_abs_eesLogEstimator_sub_eigenScore_ge_le_gaussian`,
  `measureReal_abs_eesEstimator_regularizedScaledGram_sub_eigenScore_ge_le_gaussian`:
  End-to-end deterministic-truncation + stochastic-trace concentration bounds around `eigenScore`.
- `Papers.arxiv_2410_15460.exists_end_to_end_ees_witness`: Joint non-vacuity witness.

## Source correspondence

Formalizes the assembled Algorithm 1 (`alg:ees`, `main.tex:272-307`), Section 3.2
(`main.tex:339`), and Appendix B.4 (`equation:final_ees`, `main.tex:788-790`) of
`main.tex` (`arXiv:2410.15460v5`).
-/

public section

namespace Papers.arxiv_2410_15460

open scoped Matrix BigOperators ENNReal InnerProductSpace Polynomial ComplexOrder
open Matrix MeasureTheory ProbabilityTheory

section EESDefinitions

/-- Deterministic KPM spectral approximation `∑_{m=0}^M c_m d_m` with exact DOS moments
`d_m = kpmMoment C hC m` (`main.tex:339`, repaired without the redundant `K⁻¹` factor). -/
noncomputable def kpmApprox {K : ℕ} [NeZero K] {C : Matrix (Fin K) (Fin K) ℝ}
    (hC : C.IsHermitian) (M : ℕ) (c : Fin (M + 1) → ℝ) : ℝ :=
  ∑ m : Fin (M + 1), c m * kpmMoment C hC m.1

lemma kpmApprox_def {K : ℕ} [NeZero K] {C : Matrix (Fin K) (Fin K) ℝ}
    (hC : C.IsHermitian) (M : ℕ) (c : Fin (M + 1) → ℝ) :
    kpmApprox hC M c = ∑ m : Fin (M + 1), c m * kpmMoment C hC m.1 := by
  rfl

/-- Stochastic Efficient EigenScore (EES) estimator `∑_{m=0}^M d̂_m c_m` (`alg:ees`,
`main.tex:303`, and `equation:final_ees`, `main.tex:789`, without the redundant outer `K⁻¹` factor
since `stochasticDosCoeff` already carries `K⁻¹`). -/
noncomputable def eesEstimator {K : ℕ} {Ω : Type*} (C : Matrix (Fin K) (Fin K) ℝ)
    (M N_z : ℕ) (Z : Fin N_z → Fin K → Ω → ℝ) (c : Fin (M + 1) → ℝ) (ω : Ω) : ℝ :=
  ∑ m : Fin (M + 1), stochasticDosCoeff C m.1 N_z Z ω * c m

lemma eesEstimator_def {K : ℕ} {Ω : Type*} (C : Matrix (Fin K) (Fin K) ℝ)
    (M N_z : ℕ) (Z : Fin N_z → Fin K → Ω → ℝ) (c : Fin (M + 1) → ℝ) :
    eesEstimator C M N_z Z c =
      fun ω ↦ ∑ m : Fin (M + 1), stochasticDosCoeff C m.1 N_z Z ω * c m := by
  rfl

@[simp]
lemma eesEstimator_apply {K : ℕ} {Ω : Type*} (C : Matrix (Fin K) (Fin K) ℝ)
    (M N_z : ℕ) (Z : Fin N_z → Fin K → Ω → ℝ) (c : Fin (M + 1) → ℝ) (ω : Ω) :
    eesEstimator C M N_z Z c ω =
      ∑ m : Fin (M + 1), stochasticDosCoeff C m.1 N_z Z ω * c m := by
  rfl

/-- Stochastic EES estimator specialized to the `logUnit` Chebyshev coefficients
`c_m = ∫_0^1 log(λ) T_m^*(λ) dλ` (`equation:ees_main`, `main.tex:299, 782`). -/
noncomputable def eesLogEstimator {K : ℕ} {Ω : Type*} (C : Matrix (Fin K) (Fin K) ℝ)
    (M N_z : ℕ) (Z : Fin N_z → Fin K → Ω → ℝ) (ω : Ω) : ℝ :=
  eesEstimator C M N_z Z (fun m ↦ chebyshevCoeff logUnit m.1) ω

lemma eesLogEstimator_def {K : ℕ} {Ω : Type*} (C : Matrix (Fin K) (Fin K) ℝ)
    (M N_z : ℕ) (Z : Fin N_z → Fin K → Ω → ℝ) :
    eesLogEstimator C M N_z Z =
      eesEstimator C M N_z Z (fun m ↦ chebyshevCoeff logUnit m.1) := by
  rfl

@[simp]
lemma eesLogEstimator_apply {K : ℕ} {Ω : Type*} (C : Matrix (Fin K) (Fin K) ℝ)
    (M N_z : ℕ) (Z : Fin N_z → Fin K → Ω → ℝ) (ω : Ω) :
    eesLogEstimator C M N_z Z ω =
      ∑ m : Fin (M + 1), stochasticDosCoeff C m.1 N_z Z ω * chebyshevCoeff logUnit m.1 := by
  rfl

/-- Complete Algorithm 1 (`alg:ees`, `main.tex:272-307`) pipeline mapping an embedding matrix
`E ∈ ℝ^{d × K}` and singular-value scale `σ` to its stochastic EES estimate on
`C = scaledGramMatrix (standardizeRows E) σ`. -/
noncomputable def eesFromEmbedding {d K : ℕ} {Ω : Type*} (E : Matrix (Fin d) (Fin K) ℝ)
    (σ : ℝ) (M N_z : ℕ) (Z : Fin N_z → Fin K → Ω → ℝ) (ω : Ω) : ℝ :=
  eesLogEstimator (scaledGramMatrix (standardizeRows E) σ) M N_z Z ω

lemma eesFromEmbedding_def {d K : ℕ} {Ω : Type*} (E : Matrix (Fin d) (Fin K) ℝ)
    (σ : ℝ) (M N_z : ℕ) (Z : Fin N_z → Fin K → Ω → ℝ) :
    eesFromEmbedding E σ M N_z Z =
      eesLogEstimator (scaledGramMatrix (standardizeRows E) σ) M N_z Z := by
  rfl

@[simp]
lemma eesFromEmbedding_apply {d K : ℕ} {Ω : Type*} (E : Matrix (Fin d) (Fin K) ℝ)
    (σ : ℝ) (M N_z : ℕ) (Z : Fin N_z → Fin K → Ω → ℝ) (ω : Ω) :
    eesFromEmbedding E σ M N_z Z ω =
      eesLogEstimator (scaledGramMatrix (standardizeRows E) σ) M N_z Z ω := by
  rfl

/-- Regularized and spectrally rescaled Gram matrix
`((1 + α)⁻¹) • regularizedCovariance (scaledGramMatrix (standardizeRows E) σ) α`, whose
eigenvalues lie strictly inside `(0, 1]` whenever `0 < σ`, `0 < α`, and
`euclideanOpNorm (standardizeRows E) ≤ σ`. -/
noncomputable def regularizedScaledGramMatrix {d K : ℕ} (E : Matrix (Fin d) (Fin K) ℝ)
    (σ α : ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  (1 + α)⁻¹ • regularizedCovariance (scaledGramMatrix (standardizeRows E) σ) α

lemma regularizedScaledGramMatrix_def {d K : ℕ} (E : Matrix (Fin d) (Fin K) ℝ) (σ α : ℝ) :
    regularizedScaledGramMatrix E σ α =
      (1 + α)⁻¹ • regularizedCovariance (scaledGramMatrix (standardizeRows E) σ) α := by
  rfl

theorem regularizedScaledGramMatrix_isHermitian {d K : ℕ} (E : Matrix (Fin d) (Fin K) ℝ)
    (σ α : ℝ) :
    (regularizedScaledGramMatrix E σ α).IsHermitian := by
  rw [regularizedScaledGramMatrix_def, regularizedCovariance_def]
  exact ((scaledGramMatrix_isHermitian (standardizeRows E) σ).add
    (Matrix.isHermitian_one.smul (isSelfAdjoint_iff.mpr rfl))).smul
    (isSelfAdjoint_iff.mpr rfl)

theorem regularizedScaledGramMatrix_posDef {d K : ℕ} (E : Matrix (Fin d) (Fin K) ℝ)
    (σ : ℝ) {α : ℝ} (hα : 0 < α) :
    (regularizedScaledGramMatrix E σ α).PosDef := by
  rw [regularizedScaledGramMatrix_def]
  exact (regularizedCovariance_posDef (scaledGramMatrix_posSemidef (standardizeRows E) σ) hα).smul
    (inv_pos.mpr (by linarith))

theorem eigenvalues_regularizedScaledGramMatrix_mem_Ioc {d K : ℕ} (E : Matrix (Fin d) (Fin K) ℝ)
    {σ α : ℝ} (hσ : 0 < σ) (hnorm : euclideanOpNorm (standardizeRows E) ≤ σ) (hα : 0 < α)
    (i : Fin K) :
    (regularizedScaledGramMatrix_isHermitian E σ α).eigenvalues i ∈ Set.Ioc (0 : ℝ) 1 := by
  have hpd := regularizedScaledGramMatrix_posDef E σ hα
  refine ⟨hpd.eigenvalues_pos i, ?_⟩
  set C := scaledGramMatrix (standardizeRows E) σ
  set R := regularizedScaledGramMatrix E σ α
  set hR := regularizedScaledGramMatrix_isHermitian E σ α
  set v : EuclideanSpace ℝ (Fin K) := hR.eigenvectorBasis i
  have hv_inner : ⟪v, v⟫_ℝ = 1 := hR.eigenvectorBasis.inner_eq_one i
  have hv_norm : ‖v‖ = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, hv_inner]
    nlinarith [norm_nonneg v]
  have h_eig : ⟪v, R.toEuclideanLin v⟫_ℝ = hR.eigenvalues i := by
    rw [hR.toEuclideanLin_eigenvectorBasis i, inner_smul_right, hv_inner]
    simp
  have hR_apply :
      R.toEuclideanLin v = (1 + α)⁻¹ • (C.toEuclideanLin v + α • v) := by
    ext r
    simp [R, regularizedScaledGramMatrix_def, regularizedCovariance_def, C,
      Matrix.toLpLin_apply, smul_eq_mul]
  have h_inner_R :
      ⟪v, R.toEuclideanLin v⟫_ℝ = (1 + α)⁻¹ * (⟪v, C.toEuclideanLin v⟫_ℝ + α) := by
    rw [hR_apply, inner_smul_right, inner_add_right, inner_smul_right, hv_inner, mul_one]
  have hC_le : ⟪v, C.toEuclideanLin v⟫_ℝ ≤ 1 := by
    set B := scaleByMaxSingular (standardizeRows E) σ
    have h_one : (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin (B.toEuclideanLin v) =
        B.toEuclideanLin v := by
      ext r
      simp [Matrix.toLpLin_apply]
    have hC_eq : Bᴴ * (1 : Matrix (Fin d) (Fin d) ℝ) * B = C := by
      dsimp [B, C]
      rw [Matrix.mul_one, Matrix.conjTranspose_eq_transpose_of_trivial, scaledGramMatrix_def]
    have h_gram : ⟪v, C.toEuclideanLin v⟫_ℝ = ‖B.toEuclideanLin v‖ ^ 2 := by
      rw [← hC_eq, ← Matrix.inner_toEuclideanLin_toEuclideanLin B 1 v, h_one,
        real_inner_self_eq_norm_sq]
    have hle : ‖B.toEuclideanLin v‖ ≤ euclideanOpNorm B * ‖v‖ := by
      rw [euclideanOpNorm_def]
      exact
        (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin d) (n := Fin K) B).toContinuousLinearMap.le_opNorm
          v
    have hB : euclideanOpNorm B ≤ 1 :=
      euclideanOpNorm_scaleByMaxSingular_le_one (standardizeRows E) hσ hnorm
    have hnorm_Bv : ‖B.toEuclideanLin v‖ ≤ 1 := by
      calc
        ‖B.toEuclideanLin v‖ ≤ euclideanOpNorm B * ‖v‖ := hle
        _ ≤ 1 * 1 := by rw [hv_norm]; exact mul_le_mul_of_nonneg_right hB zero_le_one
        _ = 1 := one_mul 1
    rw [h_gram]
    nlinarith [norm_nonneg (B.toEuclideanLin v)]
  rw [← h_eig, h_inner_R]
  have h1α : 0 < 1 + α := by linarith
  rw [inv_mul_le_iff₀ h1α]
  linarith

end EESDefinitions

section UnbiasednessAndConcentration

/-- Integrability of `stochasticDosCoeff C m N_z Z` under standard Gaussian probes. -/
theorem integrable_stochasticDosCoeff_gaussian {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (C : Matrix (Fin K) (Fin K) ℝ) (m N_z : ℕ)
    {Z : Fin N_z → Fin K → Ω → ℝ}
    (hZ : ∀ j i, HasLaw (Z j i) (gaussianReal 0 1) P) :
    Integrable (stochasticDosCoeff C m N_z Z) P := by
  set A := Polynomial.aeval C (Polynomial.Chebyshev.T ℝ m)
  have hint_single (j : Fin N_z) :
      Integrable (fun ω ↦ ProbabilityTheory.hutchinsonEst A (Z j) ω) P := by
    have hmem (i : Fin K) : MemLp (Z j i) 2 P :=
      (ProbabilityTheory.hasSubgaussianMGF_of_hasLaw_gaussianReal (hZ j i)).memLp 2
    simp_rw [ProbabilityTheory.hutchinsonEst_def, ProbabilityTheory.quadForm_def]
    refine integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦ ?_
    simpa [mul_assoc] using ((hmem i).integrable_mul (hmem k)).const_mul (A i k)
  have hsum :
      Integrable (fun ω ↦ ∑ j : Fin N_z, ProbabilityTheory.hutchinsonEst A (Z j) ω) P :=
    integrable_finsetSum Finset.univ fun j _ ↦ hint_single j
  have hscaled := (hsum.const_mul (N_z : ℝ)⁻¹).const_mul (K : ℝ)⁻¹
  refine hscaled.congr (.of_forall fun ω ↦ ?_)
  simp [stochasticDosCoeff_apply, ProbabilityTheory.hutchinsonSampleEst_def, A]

/-- **Unbiasedness of the Stochastic EES Estimator**: for `N_z > 0` independent standard Gaussian
probes `Z`, `𝔼[eesEstimator C M N_z Z c] = kpmApprox hC M c`. -/
theorem integral_eesEstimator_eq_kpmApprox_gaussian {K : ℕ} [NeZero K] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {C : Matrix (Fin K) (Fin K) ℝ}
    (hC : C.IsHermitian) (M : ℕ) {N_z : ℕ} (hNz : 0 < N_z)
    {Z : Fin N_z → Fin K → Ω → ℝ}
    (hindep : iIndepFun (fun p : Fin N_z × Fin K ↦ Z p.1 p.2) P)
    (hZ : ∀ j i, HasLaw (Z j i) (gaussianReal 0 1) P) (c : Fin (M + 1) → ℝ) :
    ∫ ω, eesEstimator C M N_z Z c ω ∂P = kpmApprox hC M c := by
  simp_rw [eesEstimator_apply]
  rw [integral_finsetSum Finset.univ fun m _ ↦
    (integrable_stochasticDosCoeff_gaussian C m.1 N_z hZ).mul_const (c m)]
  rw [kpmApprox_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [integral_mul_const,
    integral_stochasticDosCoeff_eq_inv_card_trace_gaussian C m.1 hNz hindep hZ,
    kpmMoment_eq_inv_card_mul_trace_aeval C hC m.1, Fintype.card_fin, mul_comm]

/-- For any polynomial `p` of degree `≤ M`, `eesEstimator` with the Chebyshev coefficients of `p`
is an exact unbiased estimator of `∫ x, p.eval x ∂(C.spectralMeasure hC)`. -/
theorem integral_eesEstimator_poly_eq_spectralIntegral_gaussian {K : ℕ} [NeZero K] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {C : Matrix (Fin K) (Fin K) ℝ}
    (hC : C.IsHermitian) {M : ℕ} {p : ℝ[X]} (hp : p ∈ Polynomial.degreeLE ℝ M)
    {N_z : ℕ} (hNz : 0 < N_z) {Z : Fin N_z → Fin K → Ω → ℝ}
    (hindep : iIndepFun (fun p : Fin N_z × Fin K ↦ Z p.1 p.2) P)
    (hZ : ∀ j i, HasLaw (Z j i) (gaussianReal 0 1) P) :
    ∫ ω, eesEstimator C M N_z Z (fun m ↦ chebyshevCoeff (fun x ↦ p.eval x) m.1) ω ∂P =
      ∫ x, p.eval x ∂(C.spectralMeasure hC : Measure ℝ) := by
  rw [integral_eesEstimator_eq_kpmApprox_gaussian hC M hNz hindep hZ, kpmApprox_def,
    integral_spectralMeasure_poly_eq_sum_chebyshevCoeff_mul_kpmMoment C hC hp]

/-- **Concentration of `eesEstimator` around `kpmApprox`**: for any symmetric matrix `C` with
eigenvalues in `[-1, 1]` and nonzero coefficient `ℓ¹` norm `L = ∑ |c_m| > 0`, a union bound over
the `M + 1` Chebyshev moments yields an explicit Hanson-Wright exponential tail bound for
`|eesEstimator C M N_z Z c - kpmApprox hC M c|`. -/
theorem measureReal_abs_eesEstimator_sub_kpmApprox_ge_le_gaussian {K : ℕ} [NeZero K]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {C : Matrix (Fin K) (Fin K) ℝ}
    (hC : C.IsHermitian) (hspec : ∀ i : Fin K, hC.eigenvalues i ∈ Set.Icc (-1 : ℝ) 1)
    (M : ℕ) {N_z : ℕ} (hNz : 0 < N_z) {Z : Fin N_z → Fin K → Ω → ℝ}
    (hindep : iIndepFun (fun p : Fin N_z × Fin K ↦ Z p.1 p.2) P)
    (hZ : ∀ j i, HasLaw (Z j i) (gaussianReal 0 1) P)
    (c : Fin (M + 1) → ℝ) (hc : 0 < ∑ m : Fin (M + 1), |c m|)
    {t : ℝ} (ht : 0 ≤ t) :
    let L : ℝ := ∑ m : Fin (M + 1), |c m|
    P.real {ω | t ≤ |eesEstimator C M N_z Z c ω - kpmApprox hC M c|} ≤
      2 * ((M + 1 : ℕ) : ℝ) *
        Real.exp (-((N_z : ℝ) * ((K : ℝ) * (t / L)) ^ 2) /
          (2 * (32 * (K : ℝ) + 8 * ((K : ℝ) * (t / L))))) := by
  intro L
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hL_pos : 0 < L := hc
  have hsub :
      {ω | t ≤ |eesEstimator C M N_z Z c ω - kpmApprox hC M c|} ⊆
        ⋃ m ∈ (Finset.univ : Finset (Fin (M + 1))),
          {ω | t / L ≤ |stochasticDosCoeff C m.1 N_z Z ω -
            (K : ℝ)⁻¹ * (Polynomial.aeval C (Polynomial.Chebyshev.T ℝ m.1)).trace|} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_const, not_exists, Set.mem_ofPred_eq,
      not_le] at hnot
    have hdiff :
        eesEstimator C M N_z Z c ω - kpmApprox hC M c =
          ∑ m : Fin (M + 1), c m * (stochasticDosCoeff C m.1 N_z Z ω -
            (K : ℝ)⁻¹ * (Polynomial.aeval C (Polynomial.Chebyshev.T ℝ m.1)).trace) := by
      rw [eesEstimator_apply, kpmApprox_def, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [kpmMoment_eq_inv_card_mul_trace_aeval C hC m.1, Fintype.card_fin]
      ring
    have hlt_each :
        ∀ m : Fin (M + 1),
          |c m| * |stochasticDosCoeff C m.1 N_z Z ω -
            (K : ℝ)⁻¹ * (Polynomial.aeval C (Polynomial.Chebyshev.T ℝ m.1)).trace| ≤
          |c m| * (t / L) := fun m ↦
      mul_le_mul_of_nonneg_left (hnot m).le (abs_nonneg _)
    have hexists_pos : ∃ m : Fin (M + 1), 0 < |c m| := by
      by_contra hall
      push Not at hall
      have hzero : L = 0 := Finset.sum_eq_zero fun m _ ↦ le_antisymm (hall m) (abs_nonneg _)
      linarith
    obtain ⟨m₀, hm₀⟩ := hexists_pos
    have hlt_strict :
        ∑ m : Fin (M + 1),
            |c m| * |stochasticDosCoeff C m.1 N_z Z ω -
              (K : ℝ)⁻¹ * (Polynomial.aeval C (Polynomial.Chebyshev.T ℝ m.1)).trace| <
          ∑ m : Fin (M + 1), |c m| * (t / L) :=
      Finset.sum_lt_sum (fun m _ ↦ hlt_each m)
        ⟨m₀, Finset.mem_univ m₀, mul_lt_mul_of_pos_left (hnot m₀) hm₀⟩
    have hsum_eq : ∑ m : Fin (M + 1), |c m| * (t / L) = t := by
      rw [← Finset.sum_mul]
      exact mul_div_cancel₀ t hL_pos.ne'
    have htri :
        |eesEstimator C M N_z Z c ω - kpmApprox hC M c| ≤
          ∑ m : Fin (M + 1),
            |c m| * |stochasticDosCoeff C m.1 N_z Z ω -
              (K : ℝ)⁻¹ * (Polynomial.aeval C (Polynomial.Chebyshev.T ℝ m.1)).trace| := by
      rw [hdiff]
      calc
        |∑ m : Fin (M + 1), c m * (stochasticDosCoeff C m.1 N_z Z ω -
              (K : ℝ)⁻¹ * (Polynomial.aeval C (Polynomial.Chebyshev.T ℝ m.1)).trace)|
            ≤ ∑ m : Fin (M + 1), |c m * (stochasticDosCoeff C m.1 N_z Z ω -
              (K : ℝ)⁻¹ * (Polynomial.aeval C (Polynomial.Chebyshev.T ℝ m.1)).trace)| :=
          Finset.abs_sum_le_sum_abs _ _
        _ = ∑ m : Fin (M + 1), |c m| * |stochasticDosCoeff C m.1 N_z Z ω -
              (K : ℝ)⁻¹ * (Polynomial.aeval C (Polynomial.Chebyshev.T ℝ m.1)).trace| := by
          refine Finset.sum_congr rfl fun m _ ↦ abs_mul _ _
    have hω_le : t ≤ |eesEstimator C M N_z Z c ω - kpmApprox hC M c| := hω
    linarith
  have htL : 0 ≤ t / L := div_nonneg ht hL_pos.le
  calc
    P.real {ω | t ≤ |eesEstimator C M N_z Z c ω - kpmApprox hC M c|}
        ≤ P.real (⋃ m ∈ (Finset.univ : Finset (Fin (M + 1))),
            {ω | t / L ≤ |stochasticDosCoeff C m.1 N_z Z ω -
              (K : ℝ)⁻¹ * (Polynomial.aeval C (Polynomial.Chebyshev.T ℝ m.1)).trace|}) :=
      measureReal_mono hsub (measure_ne_top P _)
    _ ≤ ∑ m : Fin (M + 1),
          P.real {ω | t / L ≤ |stochasticDosCoeff C m.1 N_z Z ω -
            (K : ℝ)⁻¹ * (Polynomial.aeval C (Polynomial.Chebyshev.T ℝ m.1)).trace|} :=
      measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _m : Fin (M + 1),
          2 * Real.exp (-((N_z : ℝ) * ((K : ℝ) * (t / L)) ^ 2) /
            (2 * (32 * (K : ℝ) + 8 * ((K : ℝ) * (t / L))))) :=
      Finset.sum_le_sum fun m _ ↦
        measureReal_abs_stochasticDosCoeff_sub_ge_le_uniform_gaussian
          hC hspec m.1 hNz hindep hZ htL
    _ = 2 * ((M + 1 : ℕ) : ℝ) *
          Real.exp (-((N_z : ℝ) * ((K : ℝ) * (t / L)) ^ 2) /
            (2 * (32 * (K : ℝ) + 8 * ((K : ℝ) * (t / L))))) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

/-- **End-to-End EES Approximation & Concentration Bound**: for any positive definite matrix `C`
with eigenvalues in `(0, 1]`, if `c` approximates `log` to uniform accuracy `η` on the eigenvalues
of `C` with `L = ∑ |c_m| > 0`, and `Z` consists of `N_z > 0` independent standard Gaussian probes,
then `|eesEstimator C M N_z Z c - eigenScore hC|` exceeds `η + t` with exponentially small
probability. -/
theorem measureReal_abs_eesEstimator_sub_eigenScore_ge_le_gaussian {K : ℕ} [NeZero K]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {C : Matrix (Fin K) (Fin K) ℝ}
    (hC : C.PosDef) (hspec : ∀ i : Fin K, hC.isHermitian.eigenvalues i ∈ Set.Ioc (0 : ℝ) 1)
    {M : ℕ} (c : Fin (M + 1) → ℝ) {η : ℝ}
    (happrox : ∀ i : Fin K,
      |Real.log (hC.isHermitian.eigenvalues i) -
        ∑ m : Fin (M + 1),
          c m * (Polynomial.Chebyshev.T ℝ m.1).eval (hC.isHermitian.eigenvalues i)| ≤ η)
    (hc : 0 < ∑ m : Fin (M + 1), |c m|)
    {N_z : ℕ} (hNz : 0 < N_z) {Z : Fin N_z → Fin K → Ω → ℝ}
    (hindep : iIndepFun (fun p : Fin N_z × Fin K ↦ Z p.1 p.2) P)
    (hZ : ∀ j i, HasLaw (Z j i) (gaussianReal 0 1) P)
    {t : ℝ} (ht : 0 ≤ t) :
    let L : ℝ := ∑ m : Fin (M + 1), |c m|
    P.real {ω | η + t ≤ |eesEstimator C M N_z Z c ω - eigenScore hC|} ≤
      2 * ((M + 1 : ℕ) : ℝ) *
        Real.exp (-((N_z : ℝ) * ((K : ℝ) * (t / L)) ^ 2) /
          (2 * (32 * (K : ℝ) + 8 * ((K : ℝ) * (t / L))))) := by
  intro L
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hdet : |eigenScore hC - kpmApprox hC.isHermitian M c| ≤ η :=
    abs_eigenScore_sub_kpmSum_le hC c happrox
  have hsub :
      {ω | η + t ≤ |eesEstimator C M N_z Z c ω - eigenScore hC|} ⊆
        {ω | t ≤ |eesEstimator C M N_z Z c ω - kpmApprox hC.isHermitian M c|} := by
    intro ω hω
    have hω' : η + t ≤ |eesEstimator C M N_z Z c ω - eigenScore hC| := hω
    have htri :
        |eesEstimator C M N_z Z c ω - eigenScore hC| ≤
          |eesEstimator C M N_z Z c ω - kpmApprox hC.isHermitian M c| +
            |eigenScore hC - kpmApprox hC.isHermitian M c| := by
      have heq :
          eesEstimator C M N_z Z c ω - eigenScore hC =
            (eesEstimator C M N_z Z c ω - kpmApprox hC.isHermitian M c) -
              (eigenScore hC - kpmApprox hC.isHermitian M c) := by
        ring
      rw [heq]
      exact abs_sub _ _
    change t ≤ |eesEstimator C M N_z Z c ω - kpmApprox hC.isHermitian M c|
    linarith
  have hspec_Icc : ∀ i : Fin K, hC.isHermitian.eigenvalues i ∈ Set.Icc (-1 : ℝ) 1 :=
    fun i ↦ Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc (by norm_num) le_rfl) (hspec i)
  exact (measureReal_mono hsub).trans
    (measureReal_abs_eesEstimator_sub_kpmApprox_ge_le_gaussian
      hC.isHermitian hspec_Icc M hNz hindep hZ c hc ht)

/-- The zero-th Chebyshev coefficient `chebyshevCoeff logUnit 0` of `logUnit` is strictly
negative, because `log x < 0` on `(0, 1)`. -/
theorem chebyshevCoeff_logUnit_zero_neg : chebyshevCoeff logUnit 0 < 0 := by
  rw [chebyshevCoeff_zero_eq]
  refine mul_neg_of_pos_of_neg (inv_pos.mpr Real.pi_pos) ?_
  have hint_all :
      IntegrableOn (fun x : ℝ ↦ logUnit x * (Real.sqrt (1 - x ^ 2))⁻¹) (Set.Ioc (-1 : ℝ) 1) := by
    have h0 := integrable_logUnit_mul_T_measureT 0
    rw [TauCeti.chebyshevMeasureT_eq_withDensity,
      integrable_withDensity_iff TauCeti.measurable_chebyshevWeight.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at h0
    refine IntegrableOn.congr_fun h0 (fun x _ ↦ ?_) measurableSet_Ioc
    rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Real.sqrt_inv]
    simp
  have hint_left :
      IntervalIntegrable (fun x : ℝ ↦ logUnit x * (Real.sqrt (1 - x ^ 2))⁻¹) volume (-1) 0 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    refine (integrableOn_zero (μ := volume) (s := Set.Ioc (-1 : ℝ) 0)).congr_fun
      (fun x hx ↦ ?_) measurableSet_Ioc
    simp [hx.2]
  have hint_right :
      IntervalIntegrable (fun x : ℝ ↦ logUnit x * (Real.sqrt (1 - x ^ 2))⁻¹) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    exact hint_all.mono_set (Set.Ioc_subset_Ioc (by norm_num) le_rfl)
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_left hint_right]
  have hleft_zero :
      (∫ x in (-1 : ℝ)..0, logUnit x * (Real.sqrt (1 - x ^ 2))⁻¹) = 0 := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    simp [hx.2]
  rw [hleft_zero, zero_add, intervalIntegral.integral_of_le (by norm_num)]
  have hint_pos_fn :
      IntegrableOn (fun x : ℝ ↦ -(logUnit x * (Real.sqrt (1 - x ^ 2))⁻¹)) (Set.Ioc (0 : ℝ) 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hint_right.neg
  have hpos_int :
      0 < ∫ x in Set.Ioc (0 : ℝ) 1, -(logUnit x * (Real.sqrt (1 - x ^ 2))⁻¹) := by
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae]
    · have hsub :
          Set.Ioo (0 : ℝ) 1 ⊆
            Function.support (fun x : ℝ ↦ -(logUnit x * (Real.sqrt (1 - x ^ 2))⁻¹)) := by
        intro x hx
        rw [Function.mem_support, neg_ne_zero, mul_ne_zero_iff]
        refine ⟨?_, inv_ne_zero (Real.sqrt_pos.mpr (by nlinarith [hx.1, hx.2])).ne'⟩
        rw [logUnit_of_pos hx.1]
        exact (Real.log_neg hx.1 hx.2).ne
      have hinter :
          Set.Ioo (0 : ℝ) 1 ⊆
            Function.support (fun x : ℝ ↦ -(logUnit x * (Real.sqrt (1 - x ^ 2))⁻¹)) ∩
              Set.Ioc (0 : ℝ) 1 :=
        Set.subset_inter hsub Set.Ioo_subset_Ioc_self
      have hmeas : (0 : ℝ≥0∞) < volume (Set.Ioo (0 : ℝ) 1) := by
        simp [Real.volume_Ioo]
      exact hmeas.trans_le (measure_mono hinter)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      rw [Pi.zero_apply, Left.nonneg_neg_iff, logUnit_of_pos hx.1]
      exact mul_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hx.1.le hx.2)
        (inv_nonneg.mpr (Real.sqrt_nonneg _))
    · exact hint_pos_fn
  rw [integral_neg] at hpos_int
  linarith

/-- For every truncation degree `M`, the `ℓ¹` norm of the `logUnit` Chebyshev coefficients
`∑_{m=0}^M |chebyshevCoeff logUnit m|` is strictly positive. -/
theorem sum_abs_chebyshevCoeff_logUnit_pos (M : ℕ) :
    0 < ∑ m : Fin (M + 1), |chebyshevCoeff logUnit m.1| := by
  have h0 : 0 < |chebyshevCoeff logUnit 0| := abs_pos.mpr chebyshevCoeff_logUnit_zero_neg.ne
  exact lt_of_lt_of_le h0
    (Finset.single_le_sum (fun m _ ↦ abs_nonneg (chebyshevCoeff logUnit m.1))
      (Finset.mem_univ (0 : Fin (M + 1))))

/-- **Unbiasedness of `eesLogEstimator`**: for `N_z > 0` independent standard Gaussian probes,
`𝔼[eesLogEstimator C M N_z Z] = kpmApprox hC M (fun m ↦ chebyshevCoeff logUnit m.1)`. -/
theorem integral_eesLogEstimator_eq_kpmApprox_gaussian {K : ℕ} [NeZero K] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {C : Matrix (Fin K) (Fin K) ℝ}
    (hC : C.IsHermitian) (M : ℕ) {N_z : ℕ} (hNz : 0 < N_z)
    {Z : Fin N_z → Fin K → Ω → ℝ}
    (hindep : iIndepFun (fun p : Fin N_z × Fin K ↦ Z p.1 p.2) P)
    (hZ : ∀ j i, HasLaw (Z j i) (gaussianReal 0 1) P) :
    ∫ ω, eesLogEstimator C M N_z Z ω ∂P =
      kpmApprox hC M (fun m ↦ chebyshevCoeff logUnit m.1) :=
  integral_eesEstimator_eq_kpmApprox_gaussian hC M hNz hindep hZ
    (fun m ↦ chebyshevCoeff logUnit m.1)

/-- **Concentration of `eesLogEstimator` around `kpmApprox`**: for any symmetric matrix `C` with
eigenvalues in `[-1, 1]`, `eesLogEstimator C M N_z Z` concentrates exponentially around
`kpmApprox hC M (fun m ↦ chebyshevCoeff logUnit m.1)`. -/
theorem measureReal_abs_eesLogEstimator_sub_kpmApprox_ge_le_gaussian {K : ℕ} [NeZero K]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {C : Matrix (Fin K) (Fin K) ℝ}
    (hC : C.IsHermitian) (hspec : ∀ i : Fin K, hC.eigenvalues i ∈ Set.Icc (-1 : ℝ) 1)
    (M : ℕ) {N_z : ℕ} (hNz : 0 < N_z) {Z : Fin N_z → Fin K → Ω → ℝ}
    (hindep : iIndepFun (fun p : Fin N_z × Fin K ↦ Z p.1 p.2) P)
    (hZ : ∀ j i, HasLaw (Z j i) (gaussianReal 0 1) P)
    {t : ℝ} (ht : 0 ≤ t) :
    let c : Fin (M + 1) → ℝ := fun m ↦ chebyshevCoeff logUnit m.1
    let L : ℝ := ∑ m : Fin (M + 1), |c m|
    P.real {ω | t ≤ |eesLogEstimator C M N_z Z ω - kpmApprox hC M c|} ≤
      2 * ((M + 1 : ℕ) : ℝ) *
        Real.exp (-((N_z : ℝ) * ((K : ℝ) * (t / L)) ^ 2) /
          (2 * (32 * (K : ℝ) + 8 * ((K : ℝ) * (t / L))))) :=
  measureReal_abs_eesEstimator_sub_kpmApprox_ge_le_gaussian
    hC hspec M hNz hindep hZ (fun m ↦ chebyshevCoeff logUnit m.1)
    (sum_abs_chebyshevCoeff_logUnit_pos M) ht

/-- **End-to-End Concentration of `eesLogEstimator` around `eigenScore`**: when `C` is positive
definite with eigenvalues in `(0, 1]` and the degree-`M` partial sum of
`hasSum_chebyshevCoeff_smul_chebyshevTLp_logUnit` approximates `log` within `η` on the spectrum
of `C`, `|eesLogEstimator C M N_z Z - eigenScore hC|` exceeds `η + t` with exponentially small
probability. -/
theorem measureReal_abs_eesLogEstimator_sub_eigenScore_ge_le_gaussian {K : ℕ} [NeZero K]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {C : Matrix (Fin K) (Fin K) ℝ}
    (hC : C.PosDef) (hspec : ∀ i : Fin K, hC.isHermitian.eigenvalues i ∈ Set.Ioc (0 : ℝ) 1)
    {M : ℕ} {η : ℝ}
    (happrox : ∀ i : Fin K,
      |Real.log (hC.isHermitian.eigenvalues i) -
        ∑ m : Fin (M + 1),
          chebyshevCoeff logUnit m.1 *
            (Polynomial.Chebyshev.T ℝ m.1).eval (hC.isHermitian.eigenvalues i)| ≤ η)
    {N_z : ℕ} (hNz : 0 < N_z) {Z : Fin N_z → Fin K → Ω → ℝ}
    (hindep : iIndepFun (fun p : Fin N_z × Fin K ↦ Z p.1 p.2) P)
    (hZ : ∀ j i, HasLaw (Z j i) (gaussianReal 0 1) P)
    {t : ℝ} (ht : 0 ≤ t) :
    let L : ℝ := ∑ m : Fin (M + 1), |chebyshevCoeff logUnit m.1|
    P.real {ω | η + t ≤ |eesLogEstimator C M N_z Z ω - eigenScore hC|} ≤
      2 * ((M + 1 : ℕ) : ℝ) *
        Real.exp (-((N_z : ℝ) * ((K : ℝ) * (t / L)) ^ 2) /
          (2 * (32 * (K : ℝ) + 8 * ((K : ℝ) * (t / L))))) :=
  measureReal_abs_eesEstimator_sub_eigenScore_ge_le_gaussian
    hC hspec (fun m ↦ chebyshevCoeff logUnit m.1) happrox
    (sum_abs_chebyshevCoeff_logUnit_pos M) hNz hindep hZ ht

/-- **Repaired Algorithm 1 End-to-End Concentration on Regularized Scaled Gram Matrices**:
since `scaledGramMatrix (standardizeRows E) σ` is always singular (`0` is an eigenvalue by
`scaledGramMatrix_standardizeRows_not_posDef`), adding `+ α • 1` (`0 < α`) and rescaling by
`(1 + α)⁻¹` yields `C = regularizedScaledGramMatrix E σ α` which is strictly positive definite
with spectrum in `(0, 1]`, satisfying the full EES concentration bound around `eigenScore hC`. -/
theorem measureReal_abs_eesEstimator_regularizedScaledGram_sub_eigenScore_ge_le_gaussian
    {d K : ℕ} [NeZero K] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (E : Matrix (Fin d) (Fin K) ℝ) {σ α : ℝ} (hσ : 0 < σ)
    (hnorm : euclideanOpNorm (standardizeRows E) ≤ σ) (hα : 0 < α)
    {M : ℕ} (c : Fin (M + 1) → ℝ) {η : ℝ}
    (happrox : ∀ i : Fin K,
      |Real.log ((regularizedScaledGramMatrix_isHermitian E σ α).eigenvalues i) -
        ∑ m : Fin (M + 1),
          c m * (Polynomial.Chebyshev.T ℝ m.1).eval
            ((regularizedScaledGramMatrix_isHermitian E σ α).eigenvalues i)| ≤ η)
    (hc : 0 < ∑ m : Fin (M + 1), |c m|)
    {N_z : ℕ} (hNz : 0 < N_z) {Z : Fin N_z → Fin K → Ω → ℝ}
    (hindep : iIndepFun (fun p : Fin N_z × Fin K ↦ Z p.1 p.2) P)
    (hZ : ∀ j i, HasLaw (Z j i) (gaussianReal 0 1) P)
    {t : ℝ} (ht : 0 ≤ t) :
    let C := regularizedScaledGramMatrix E σ α
    let hC := regularizedScaledGramMatrix_posDef E σ hα
    let L : ℝ := ∑ m : Fin (M + 1), |c m|
    P.real {ω | η + t ≤ |eesEstimator C M N_z Z c ω - eigenScore hC|} ≤
      2 * ((M + 1 : ℕ) : ℝ) *
        Real.exp (-((N_z : ℝ) * ((K : ℝ) * (t / L)) ^ 2) /
          (2 * (32 * (K : ℝ) + 8 * ((K : ℝ) * (t / L))))) := by
  exact measureReal_abs_eesEstimator_sub_eigenScore_ge_le_gaussian
    (regularizedScaledGramMatrix_posDef E σ hα)
    (eigenvalues_regularizedScaledGramMatrix_mem_Ioc E hσ hnorm hα)
    c happrox hc hNz hindep hZ ht

/-- **Unbiasedness of `eesFromEmbedding`**: for any embedding matrix `E`, scaling `σ > 0` with
`euclideanOpNorm (standardizeRows E) ≤ σ`, and `N_z > 0` independent standard Gaussian probes,
`𝔼[eesFromEmbedding E σ M N_z Z] = kpmApprox hC M (fun m ↦ chebyshevCoeff logUnit m.1)`. -/
theorem integral_eesFromEmbedding_eq_kpmApprox_gaussian {d K : ℕ} [NeZero K] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} (E : Matrix (Fin d) (Fin K) ℝ) (σ : ℝ)
    (M : ℕ) {N_z : ℕ} (hNz : 0 < N_z) {Z : Fin N_z → Fin K → Ω → ℝ}
    (hindep : iIndepFun (fun p : Fin N_z × Fin K ↦ Z p.1 p.2) P)
    (hZ : ∀ j i, HasLaw (Z j i) (gaussianReal 0 1) P) :
    ∫ ω, eesFromEmbedding E σ M N_z Z ω ∂P =
      kpmApprox (scaledGramMatrix_isHermitian (standardizeRows E) σ) M
        (fun m ↦ chebyshevCoeff logUnit m.1) :=
  integral_eesLogEstimator_eq_kpmApprox_gaussian
    (scaledGramMatrix_isHermitian (standardizeRows E) σ) M hNz hindep hZ

/-- **Joint Non-Vacuity Witness** for the end-to-end EES theorem: exhibits a non-degenerate
`2 × 2` embedding matrix `E` with `regularizedScaledGramMatrix E σ α` positive definite and
spectrum in `(0, 1]`, degree-`1` Chebyshev coefficients `c` with `0 < ∑ |c_m|` and explicit
uniform approximation error `η = Real.log 2 + 2`, independent standard Gaussian probes `Z`, exact
expectation `∫ ω, eesEstimator C 1 1 Z c ω = 1 / 2`, and non-trivial `eesLogEstimator`
expectation. -/
theorem exists_end_to_end_ees_witness :
    ∃ (E : Matrix (Fin 2) (Fin 2) ℝ) (σ α : ℝ) (hα : 0 < α)
      (c : Fin 2 → ℝ) (η t : ℝ)
      (P : Measure (Fin 2 → ℝ)) (Z : Fin 1 → Fin 2 → (Fin 2 → ℝ) → ℝ),
      let C := regularizedScaledGramMatrix E σ α
      let hC := regularizedScaledGramMatrix_posDef E σ hα
      0 < σ ∧
      euclideanOpNorm (standardizeRows E) ≤ σ ∧
      (∀ i : Fin 2, hC.isHermitian.eigenvalues i ∈ Set.Ioc (0 : ℝ) 1) ∧
      (∀ i : Fin 2,
        |Real.log (hC.isHermitian.eigenvalues i) -
          ∑ m : Fin 2, c m * (Polynomial.Chebyshev.T ℝ m.1).eval
            (hC.isHermitian.eigenvalues i)| ≤ η) ∧
      0 < ∑ m : Fin 2, |c m| ∧
      0 < t ∧
      IsProbabilityMeasure P ∧
      iIndepFun (fun p : Fin 1 × Fin 2 ↦ Z p.1 p.2) P ∧
      (∀ j i, HasLaw (Z j i) (gaussianReal 0 1) P) ∧
      ∫ ω, eesEstimator C 1 1 Z c ω ∂P = 1 / 2 ∧
      ∫ ω, eesLogEstimator C 1 1 Z ω ∂P =
        kpmApprox hC.isHermitian 1 (fun m ↦ chebyshevCoeff logUnit m.1) := by
  let E : Matrix (Fin 2) (Fin 2) ℝ := !![0, 2; 0, 0]
  have hmean0 : columnMean E 0 = 1 := by
    simp [E, columnMean_apply, Fin.sum_univ_two]
  have hmean1 : columnMean E 1 = 0 := by
    simp [E, columnMean_apply, Fin.sum_univ_two]
  have hstd0 : columnStd E 0 = 1 := by
    rw [columnStd_apply, hmean0]
    simp [E, Fin.sum_univ_two]
    norm_num
  have hstd1 : columnStd E 1 = 0 := by
    rw [columnStd_apply, hmean1]
    simp [E, Fin.sum_univ_two]
  have hS_eq : standardizeRows E = !![-1, 1; 0, 0] := by
    have h00 : standardizeRows E 0 0 = -1 := by
      rw [standardizeRows_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (by rw [hstd0]; norm_num)),
        hmean0, hstd0]
      simp [E]
    have h01 : standardizeRows E 0 1 = 1 := by
      rw [standardizeRows_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (by rw [hstd0]; norm_num)),
        hmean0, hstd0]
      simp [E]
      norm_num
    have h10 : standardizeRows E 1 0 = 0 := by
      rw [standardizeRows_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hstd1 h)]
    have h11 : standardizeRows E 1 1 = 0 := by
      rw [standardizeRows_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hstd1 h)]
    ext r j
    fin_cases r <;> fin_cases j
    · exact h00
    · exact h01
    · exact h10
    · exact h11
  have hStS : (standardizeRows E)ᵀ * standardizeRows E = !![1, -1; -1, 1] := by
    rw [hS_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hnorm_StS :
      @norm (Matrix (Fin 2) (Fin 2) ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm
        ((standardizeRows E)ᵀ * standardizeRows E) = 2 := by
    let _ : NormedAddCommGroup (Matrix (Fin 2) (Fin 2) ℝ) := Matrix.instL2OpNormedAddCommGroup
    have hsym : ((standardizeRows E)ᵀ * standardizeRows E).IsHermitian := by
      rw [hStS]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    have hchar : ((standardizeRows E)ᵀ * standardizeRows E).charpoly =
        (Polynomial.X - Polynomial.C 0) * (Polynomial.X - Polynomial.C 2) := by
      rw [hStS, Matrix.charpoly_fin_two]
      simp only [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have h2 : (1 : ℝ) + 1 = 2 := by norm_num
      have h0 : (1 : ℝ) * 1 - (-1 : ℝ) * (-1 : ℝ) = 0 := by norm_num
      rw [h2, h0, map_zero, add_zero, sub_zero, mul_sub]
      ring
    have hroots : ((standardizeRows E)ᵀ * standardizeRows E).charpoly.roots = {0, 2} := by
      rw [hchar]
      have h1 : (Polynomial.X - Polynomial.C (0 : ℝ)).roots = {0} := Polynomial.roots_X_sub_C 0
      have h2 : (Polynomial.X - Polynomial.C (2 : ℝ)).roots = {2} := Polynomial.roots_X_sub_C 2
      rw [Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero 0)
        (Polynomial.X_sub_C_ne_zero 2)), h1, h2]
      rfl
    have heig_mem : ∀ i : Fin 2, hsym.eigenvalues i = 0 ∨ hsym.eigenvalues i = 2 := by
      intro i
      have hroot : (hsym.eigenvalues i : ℝ) ∈
          ((standardizeRows E)ᵀ * standardizeRows E).charpoly.roots := by
        rw [hsym.roots_charpoly_eq_eigenvalues]
        exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)
      rw [hroots] at hroot
      simpa using hroot
    have hex2 : ∃ i : Fin 2, hsym.eigenvalues i = 2 := by
      have hroot2 : (2 : ℝ) ∈ ((standardizeRows E)ᵀ * standardizeRows E).charpoly.roots := by
        rw [hroots]
        simp
      rw [hsym.roots_charpoly_eq_eigenvalues] at hroot2
      simp only [Multiset.mem_map, Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq] at hroot2
      obtain ⟨i, _, hi⟩ := hroot2
      exact ⟨i, hi⟩
    rw [Matrix.IsHermitian.l2_opNorm_eq_norm_eigenvalues hsym]
    refine le_antisymm ?_ ?_
    · refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_
      rcases heig_mem i with h0 | h2
      · rw [h0]
        norm_num
      · rw [h2]
        norm_num
    · obtain ⟨i, hi⟩ := hex2
      have hle := norm_le_pi_norm hsym.eigenvalues i
      rw [hi] at hle
      simpa using hle
  have hnorm_S : euclideanOpNorm (standardizeRows E) = Real.sqrt 2 := by
    let _ : NormedAddCommGroup (Matrix (Fin 2) (Fin 2) ℝ) := Matrix.instL2OpNormedAddCommGroup
    have h_eq : euclideanOpNorm (standardizeRows E) = ‖standardizeRows E‖ := by
      rw [euclideanOpNorm_def, Matrix.l2_opNorm_def]
      rfl
    have hsq : euclideanOpNorm (standardizeRows E) * euclideanOpNorm (standardizeRows E) = 2 := by
      rw [h_eq, ← Matrix.l2_opNorm_conjTranspose_mul_self (standardizeRows E),
        Matrix.conjTranspose_eq_transpose_of_trivial, hnorm_StS]
    nlinarith [euclideanOpNorm_nonneg (standardizeRows E), Real.sqrt_nonneg 2,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hσ : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hnorm : euclideanOpNorm (standardizeRows E) ≤ Real.sqrt 2 := hnorm_S.le
  have hα : (0 : ℝ) < 1 := zero_lt_one
  let C := regularizedScaledGramMatrix E (Real.sqrt 2) 1
  let hC := regularizedScaledGramMatrix_posDef E (Real.sqrt 2) hα
  have hC_eq : C = !![3 / 4, -1 / 4; -1 / 4, 3 / 4] := by
    dsimp [C]
    rw [regularizedScaledGramMatrix_def, regularizedCovariance_def, scaledGramMatrix_def,
      scaleByMaxSingular_eq_inv_smul (standardizeRows E) hσ, Matrix.transpose_smul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, hStS]
    have hsq2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]
    rw [hsq2]
    have h00 :
        (((1 + (1 : ℝ))⁻¹ • ((1 / 2 : ℝ) • (!![1, -1; -1, 1] : Matrix (Fin 2) (Fin 2) ℝ) +
          (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) 0 0) = 3 / 4 := by
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_eq, smul_eq_mul]
      have hm : (!![1, -1; -1, 1] : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 1 := rfl
      rw [hm]
      ring
    have h01 :
        (((1 + (1 : ℝ))⁻¹ • ((1 / 2 : ℝ) • (!![1, -1; -1, 1] : Matrix (Fin 2) (Fin 2) ℝ) +
          (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) 0 1) = -1 / 4 := by
      simp only [Matrix.smul_apply, Matrix.add_apply,
        Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide), smul_eq_mul]
      have hm : (!![1, -1; -1, 1] : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = -1 := rfl
      rw [hm]
      ring
    have h10 :
        (((1 + (1 : ℝ))⁻¹ • ((1 / 2 : ℝ) • (!![1, -1; -1, 1] : Matrix (Fin 2) (Fin 2) ℝ) +
          (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) 1 0) = -1 / 4 := by
      simp only [Matrix.smul_apply, Matrix.add_apply,
        Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), smul_eq_mul]
      have hm : (!![1, -1; -1, 1] : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = -1 := rfl
      rw [hm]
      ring
    have h11 :
        (((1 + (1 : ℝ))⁻¹ • ((1 / 2 : ℝ) • (!![1, -1; -1, 1] : Matrix (Fin 2) (Fin 2) ℝ) +
          (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) 1 1) = 3 / 4 := by
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_eq, smul_eq_mul]
      have hm : (!![1, -1; -1, 1] : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 1 := rfl
      rw [hm]
      ring
    rw [Matrix.eta_fin_two ((1 + (1 : ℝ))⁻¹ • ((1 / 2 : ℝ) •
      (!![1, -1; -1, 1] : Matrix (Fin 2) (Fin 2) ℝ) + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))),
      h00, h01, h10, h11]
  have hC_trace : C.trace = 3 / 2 := by
    rw [hC_eq, Matrix.trace_fin_two]
    simp
    norm_num
  have hC_spec : ∀ i : Fin 2, hC.isHermitian.eigenvalues i ∈ Set.Ioc (0 : ℝ) 1 :=
    eigenvalues_regularizedScaledGramMatrix_mem_Ioc E hσ hnorm hα
  let c : Fin 2 → ℝ := ![1 / 8, 1 / 2]
  have happrox :
      ∀ i : Fin 2,
        |Real.log (hC.isHermitian.eigenvalues i) -
          ∑ m : Fin 2, c m * (Polynomial.Chebyshev.T ℝ m.1).eval
            (hC.isHermitian.eigenvalues i)| ≤
          Real.log 2 + 2 := by
    intro i
    have hi_lo : (1 / 2 : ℝ) ≤ hC.isHermitian.eigenvalues i := by
      have hchar : C.charpoly =
          (Polynomial.X - Polynomial.C (1 / 2 : ℝ)) *
            (Polynomial.X - Polynomial.C (1 : ℝ)) := by
        rw [hC_eq, Matrix.charpoly_fin_two]
        simp only [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        have htr : (3 / 4 : ℝ) + (3 / 4 : ℝ) = 3 / 2 := by norm_num
        have hdet : (3 / 4 : ℝ) * (3 / 4 : ℝ) - (-1 / 4 : ℝ) * (-1 / 4 : ℝ) = (1 / 2 : ℝ) := by
          norm_num
        rw [htr, hdet, sub_mul, mul_sub, mul_sub]
        have hhalf : Polynomial.C (1 / 2 : ℝ) * Polynomial.C (1 : ℝ) =
            Polynomial.C (1 / 2 : ℝ) := by
          rw [← Polynomial.C_mul]
          norm_num
        have hsum32 : Polynomial.X * Polynomial.C (1 : ℝ) +
            Polynomial.C (1 / 2 : ℝ) * Polynomial.X =
            Polynomial.C (3 / 2 : ℝ) * Polynomial.X := by
          rw [mul_comm Polynomial.X (Polynomial.C (1 : ℝ)), ← add_mul, ← Polynomial.C_add]
          norm_num
        linear_combination -hhalf + hsum32
      have hroot : (hC.isHermitian.eigenvalues i : ℝ) ∈ C.charpoly.roots := by
        rw [hC.isHermitian.roots_charpoly_eq_eigenvalues]
        exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)
      rw [hchar, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
          (Polynomial.X_sub_C_ne_zero _)),
        Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C] at hroot
      simp only [Multiset.mem_add, Multiset.mem_singleton] at hroot
      rcases hroot with h1 | h2
      · rw [h1]
      · rw [h2]
        norm_num
    have hsum :
        (∑ m : Fin 2, c m * (Polynomial.Chebyshev.T ℝ m.1).eval
          (hC.isHermitian.eigenvalues i)) =
          1 / 8 + 1 / 2 * hC.isHermitian.eigenvalues i := by
      simp [c, Fin.sum_univ_two]
    rw [hsum]
    have hi_pos : 0 < hC.isHermitian.eigenvalues i := (hC_spec i).1
    have hi_le1 : hC.isHermitian.eigenvalues i ≤ 1 := (hC_spec i).2
    have hlog_neg : Real.log (hC.isHermitian.eigenvalues i) ≤ 0 := Real.log_nonpos hi_pos.le hi_le1
    have hlog_ge : Real.log (1 / 2 : ℝ) ≤ Real.log (hC.isHermitian.eigenvalues i) :=
      Real.log_le_log (by norm_num) hi_lo
    have hlog_neg_le : -Real.log (hC.isHermitian.eigenvalues i) ≤ Real.log 2 := by
      have hinv : -Real.log (1 / 2 : ℝ) = Real.log 2 := by
        rw [one_div, Real.log_inv, neg_neg]
      linarith
    have habs_log : |Real.log (hC.isHermitian.eigenvalues i)| ≤ Real.log 2 := by
      rw [abs_of_nonpos hlog_neg]
      exact hlog_neg_le
    have habs_val : |1 / 8 + 1 / 2 * hC.isHermitian.eigenvalues i| ≤ 2 := by
      rw [abs_of_nonneg (by positivity)]
      linarith
    calc
      |Real.log (hC.isHermitian.eigenvalues i) -
          (1 / 8 + 1 / 2 * hC.isHermitian.eigenvalues i)|
          ≤ |Real.log (hC.isHermitian.eigenvalues i)| +
              |1 / 8 + 1 / 2 * hC.isHermitian.eigenvalues i| :=
        abs_sub _ _
      _ ≤ Real.log 2 + 2 := add_le_add habs_log habs_val
  have hc_pos : 0 < ∑ m : Fin 2, |c m| := by
    simp [c, Fin.sum_univ_two]
    norm_num
  let P : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1
  let Z : Fin 1 → Fin 2 → (Fin 2 → ℝ) → ℝ := fun _ i ω ↦ ω i
  have hind_pi : iIndepFun (fun i : Fin 2 ↦ fun ω : Fin 2 → ℝ ↦ ω i) P :=
    iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  have hind_Z : iIndepFun (fun p : Fin 1 × Fin 2 ↦ Z p.1 p.2) P := by
    let eIdx : Fin 1 × Fin 2 ≃ Fin 2 :=
      { toFun := fun p ↦ p.2
        invFun := fun i ↦ (0, i)
        left_inv := fun ⟨q, i⟩ ↦ by fin_cases q; rfl
        right_inv := fun _ ↦ rfl }
    simpa [Z, Function.comp_def, eIdx] using
      hind_pi.precomp (g := eIdx) eIdx.injective
  have hlaw_Z : ∀ j i, HasLaw (Z j i) (gaussianReal 0 1) P := fun _ i ↦
    ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩
  have hint : ∫ ω, eesEstimator C 1 1 Z c ω ∂P = 1 / 2 := by
    rw [integral_eesEstimator_eq_kpmApprox_gaussian hC.isHermitian 1 Nat.one_pos hind_Z hlaw_Z c,
      kpmApprox_def, Fin.sum_univ_two]
    simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Fin.val_zero, Fin.val_one]
    rw [kpmMoment_eq_inv_card_mul_trace_aeval C hC.isHermitian 0,
      kpmMoment_eq_inv_card_mul_trace_aeval C hC.isHermitian 1]
    have hT0 : Polynomial.aeval C (Polynomial.Chebyshev.T ℝ (0 : ℕ)) = 1 := by simp
    have hT1 : Polynomial.aeval C (Polynomial.Chebyshev.T ℝ (1 : ℕ)) = C := by simp
    rw [hT0, hT1, Matrix.trace_one, hC_trace]
    simp
    norm_num
  have hint_log :
      ∫ ω, eesLogEstimator C 1 1 Z ω ∂P =
        kpmApprox hC.isHermitian 1 (fun m ↦ chebyshevCoeff logUnit m.1) :=
    integral_eesLogEstimator_eq_kpmApprox_gaussian hC.isHermitian 1 Nat.one_pos hind_Z hlaw_Z
  exact ⟨E, Real.sqrt 2, 1, hα, c, Real.log 2 + 2, 1, P, Z, hσ, hnorm,
    hC_spec, happrox, hc_pos, zero_lt_one, inferInstance, hind_Z, hlaw_Z, hint, hint_log⟩

end UnbiasednessAndConcentration

end Papers.arxiv_2410_15460
