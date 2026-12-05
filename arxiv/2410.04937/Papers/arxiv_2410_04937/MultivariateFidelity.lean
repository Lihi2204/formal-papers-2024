module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Afham, Chris Ferrie,
   "Riemannian-geometric generalizations of quantum fidelities and Bures-Wasserstein distance",
   arXiv:2410.04937, https://arxiv.org/abs/2410.04937, DOI: https://doi.org/10.1063/5.0252803.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04937.Defs

import Papers.arxiv_2410_04937.BasicProperties
import Papers.arxiv_2410_04937.PolarIdentities
import TauCeti.Analysis.Matrix.BuresFixedPoint
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Bures-Wasserstein Barycenters and Generalized Multivariate Fidelities

This module formalizes Section 7 and Appendix A.2 of A. Afham and Chris Ferrie,
*"Riemannian-geometric generalizations of quantum fidelities and Bures-Wasserstein distance"*,
`arXiv:2410.04937` (*Journal of Mathematical Physics*, 2025, DOI: `10.1063/5.0252803`), proving
existence and global optimality of Bures-Wasserstein barycenter fixed points, the polynomial
closed form of two-point Bures-Wasserstein geodesics, the fixed-point characterization and
existence of positive definite total-fidelity maximizers, and the identity relating generalized
multivariate fidelity at the maximizer to optimal total fidelity, under standard Lean axioms on
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

- **Bures-Wasserstein barycenters**:
  `exists_posDef_bwBarycenter_fixedPoint`, `bwBarycenterObjective`,
  `isMinOn_bwBarycenterObjective_of_fixedPoint`, `eq_of_bwBarycenterObjective_le_of_fixedPoint`,
  `existsUnique_isMinOn_bwBarycenterObjective`, `existsUnique_posDef_bwBarycenter_fixedPoint`,
  `isMinOn_bwBarycenterObjective_iff_fixedPoint`, `bwGeodesic_closedForm`,
  `isMinOn_bwBarycenterObjective_fin_two`.
- **Multivariate and total fidelities**:
  `multivariateFidelity`, `generalizedMultivariateFidelity`, `totalFidelity`,
  `isMaxOn_totalFidelity_iff_fixedPoint`, `exists_isMaxOn_totalFidelity_posDef`,
  `existsUnique_isMaxOn_totalFidelity`, `existsUnique_posDef_totalFidelity_fixedPoint`,
  `totalFidelity_sq_eq_sum_generalizedFidelity`, `generalizedMultivariateFidelity_eq_of_isMaxOn`.

## Source correspondence

- `main.tex`, Section 7 (`\label{Sec:Multivariate}`,
  Equations 113–117, Theorem 7.1, lines 1306–1360) and Appendix A.2 (Equations 161–163,
  lines 1675–1697).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_04937

open Matrix
open scoped BigOperators ComplexConjugate InnerProductSpace MatrixOrder ComplexOrder

local instance instMatrixNonUnitalCFCMultivariate {m : Type*} [Fintype m] :
    NonUnitalContinuousFunctionalCalculus ℝ (Matrix m m ℂ) IsSelfAdjoint := by
  classical infer_instance

/-! ### 1. Bures-Wasserstein Barycenter Fixed Points -/

section BarycentersFintype

variable {n : Type*} [Fintype n]

private lemma isHermitian_sqrt (A : Matrix n n ℂ) : (CFC.sqrt A).IsHermitian :=
  (CFC.sqrt_nonneg A).posSemidef.isHermitian

private lemma sqrt_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    CFC.sqrt (c • A) = Real.sqrt c • CFC.sqrt A :=
  CFC.sqrt_unique
    (by rw [smul_mul_smul_comm, Real.mul_self_sqrt hc, CFC.sqrt_mul_sqrt_self A hA.nonneg])
    (smul_nonneg (Real.sqrt_nonneg c) (CFC.sqrt_nonneg A))

private lemma posSemidef_mul_conjTranspose (M : Matrix n n ℂ) : (M * Mᴴ).PosSemidef := by
  simpa using posSemidef_conjTranspose_mul_self Mᴴ

/-- Existence of a positive definite fixed point
$P_\mu = \sum_i \mu_i \sqrt{P_\mu^{1/2} P_i P_\mu^{1/2}}$ for nonnegative weights $\mu$ with at
least one strictly positive weight on a positive definite matrix. -/
theorem exists_posDef_bwBarycenter_fixedPoint {ι : Type*} [Fintype ι]
    {μ : ι → ℝ} {P : ι → Matrix n n ℂ}
    (hμ : ∀ i, 0 ≤ μ i) (hP : ∀ i, (P i).PosSemidef)
    {i₀ : ι} (hμ₀ : 0 < μ i₀) (hP₀ : (P i₀).PosDef) :
    ∃ P_μ : Matrix n n ℂ, P_μ.PosDef ∧
      P_μ = ∑ i, μ i • CFC.sqrt (CFC.sqrt P_μ * P i * CFC.sqrt P_μ) := by
  let w : ι → NNReal := fun i ↦ ⟨μ i, hμ i⟩
  have hw₀ : w i₀ ≠ 0 := fun h ↦ hμ₀.ne' (congrArg NNReal.toReal h)
  exact TauCeti.exists_posDef_eq_sum_smul_sqrt_sqrt_mul_mul_sqrt w hP hw₀ hP₀

end BarycentersFintype

/-! ### 2. Barycenter Optimality and Generalized Multivariate Fidelities -/

section BarycentersAndMultivariate

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Weighted average squared Bures-Wasserstein distance
$\sum_i \mu_i \mathrm{B}^{\mathrm{U}}(P_i, Q)$ defining the Bures-Wasserstein barycenter
objective. -/
def bwBarycenterObjective {ι : Type*} [Fintype ι] (μ : ι → ℝ) (P : ι → Matrix n n ℂ)
    (Q : Matrix n n ℂ) : ℝ :=
  ∑ i, μ i * buresDistSq (P i) Q

theorem bwBarycenterObjective_def {ι : Type*} [Fintype ι] (μ : ι → ℝ)
    (P : ι → Matrix n n ℂ) (Q : Matrix n n ℂ) :
    bwBarycenterObjective μ P Q = ∑ i, μ i * buresDistSq (P i) Q := by rfl

/-- Normalized sum of distinct pairwise Uhlmann fidelities
$\mathrm{F}(\rho_1, \dots, \rho_m) := \frac{1}{m(m-1)} \sum_{i \ne j}
\mathrm{F}^{\mathrm{U}}(\rho_i, \rho_j)$. -/
def multivariateFidelity {m : ℕ} (ρ : Fin m → Matrix n n ℂ) : ℝ :=
  ((m * (m - 1 : ℝ))⁻¹) * ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, uhlmannFidelity (ρ i) (ρ j)

theorem multivariateFidelity_def {m : ℕ} (ρ : Fin m → Matrix n n ℂ) :
    multivariateFidelity ρ =
      ((m * (m - 1 : ℝ))⁻¹) *
        ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, uhlmannFidelity (ρ i) (ρ j) := by rfl

/-- Generalized multivariate fidelity
$\mathrm{F}_\sigma(\rho_1, \dots, \rho_m) := \frac{1}{m(m-1)} \sum_{i \ne j}
\mathrm{F}_\sigma(\rho_i, \rho_j)$ at base $\sigma$. -/
def generalizedMultivariateFidelity {m : ℕ} (σ : Matrix n n ℂ)
    (ρ : Fin m → Matrix n n ℂ) : ℂ :=
  ((m * (m - 1 : ℂ))⁻¹) *
    ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, generalizedFidelity σ (ρ i) (ρ j)

theorem generalizedMultivariateFidelity_def {m : ℕ} (σ : Matrix n n ℂ)
    (ρ : Fin m → Matrix n n ℂ) :
    generalizedMultivariateFidelity σ ρ =
      ((m * (m - 1 : ℂ))⁻¹) *
        ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, generalizedFidelity σ (ρ i) (ρ j) := by rfl

/-- Total Uhlmann fidelity $f(\tau) := \sum_{i=1}^m \mathrm{F}^{\mathrm{U}}(\rho_i, \tau)$ of a
state $\tau$ against an ensemble $\rho_1, \dots, \rho_m$. -/
def totalFidelity {m : ℕ} (ρ : Fin m → Matrix n n ℂ) (τ : Matrix n n ℂ) : ℝ :=
  ∑ i : Fin m, uhlmannFidelity (ρ i) τ

theorem totalFidelity_def {m : ℕ} (ρ : Fin m → Matrix n n ℂ) (τ : Matrix n n ℂ) :
    totalFidelity ρ τ = ∑ i : Fin m, uhlmannFidelity (ρ i) τ := by rfl

private lemma isHermitian_inv_sqrt (A : Matrix n n ℂ) : ((CFC.sqrt A)⁻¹).IsHermitian := by
  rw [IsHermitian, conjTranspose_nonsing_inv, (isHermitian_sqrt A).eq]

private lemma isUnit_sqrt_of_posDef {S : Matrix n n ℂ} (hS : S.PosDef) : IsUnit (CFC.sqrt S) :=
  hS.isStrictlyPositive.isUnit_cfcSqrt S

private lemma uhlmannFidelity_smul_right {c : ℝ} (hc : 0 ≤ c) (P : Matrix n n ℂ)
    {Q : Matrix n n ℂ} (hQ : Q.PosSemidef) :
    uhlmannFidelity P (c • Q) = Real.sqrt c * uhlmannFidelity P Q := by
  have hPconj : (CFC.sqrt P * Q * CFC.sqrt P).PosSemidef := by
    simpa [(isHermitian_sqrt P).eq] using hQ.conjTranspose_mul_mul_same (CFC.sqrt P)
  rw [uhlmannFidelity_def, uhlmannFidelity_def, Matrix.mul_smul, Matrix.smul_mul,
    sqrt_smul_of_nonneg hc hPconj, trace_smul, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private lemma toEuclideanLin_mul_apply (A B : Matrix n n ℂ) (x : EuclideanSpace ℂ n) :
    toEuclideanLin A (toEuclideanLin B x) = toEuclideanLin (A * B) x := by
  simp [toEuclideanLin, toLpLin_apply, mulVec_mulVec]

private lemma exists_unitary_mul_sqrt_conjTranspose_mul (M : Matrix n n ℂ) :
    ∃ W ∈ Matrix.unitaryGroup n ℂ, M = W * CFC.sqrt (Mᴴ * M) := by
  set S := CFC.sqrt (Mᴴ * M)
  have hS : S.PosSemidef := (CFC.sqrt_nonneg _).posSemidef
  have hSS : S * S = Mᴴ * M :=
    CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self M).nonneg
  have hnorm : ∀ x : EuclideanSpace ℂ n, ‖toEuclideanLin S x‖ = ‖toEuclideanLin M x‖ := fun x ↦ by
    have h1 : ⟪toEuclideanLin S x, toEuclideanLin S x⟫_ℂ =
        ⟪toEuclideanLin M x, toEuclideanLin M x⟫_ℂ := by
      rw [← LinearMap.adjoint_inner_right (toEuclideanLin S),
        ← LinearMap.adjoint_inner_right (toEuclideanLin M),
        ← toEuclideanLin_conjTranspose_eq_adjoint, ← toEuclideanLin_conjTranspose_eq_adjoint,
        toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, hS.isHermitian.eq, hSS]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), h1])
  obtain ⟨U, V, hM⟩ := (exists_unitary_mul_mul_unitary_iff_singularValues_eq S M).mpr
    (LinearMap.singularValues_eq_of_norm_apply_eq hnorm)
  let W : unitaryGroup n ℂ := U * V
  let S' : Matrix n n ℂ := (star V : Matrix n n ℂ) * S * (V : Matrix n n ℂ)
  have hWS' : (W : Matrix n n ℂ) * S' = M := by
    calc (W : Matrix n n ℂ) * S'
        = (U : Matrix n n ℂ) * ((V : Matrix n n ℂ) * star (V : Matrix n n ℂ)) * S *
            (V : Matrix n n ℂ) := by simp only [W, S', Submonoid.coe_mul, Matrix.mul_assoc]
      _ = M := by rw [Unitary.mul_star_self_of_mem V.2, Matrix.mul_one, hM]
  have hS'_psd : S'.PosSemidef := by
    simpa [S', star_eq_conjTranspose] using hS.conjTranspose_mul_mul_same (V : Matrix n n ℂ)
  have hS'_sq : S' * S' = Mᴴ * M := by
    have hW : (W : Matrix n n ℂ)ᴴ * (W : Matrix n n ℂ) = 1 := by
      simpa [star_eq_conjTranspose] using Unitary.star_mul_self_of_mem W.2
    calc S' * S' = S'ᴴ * ((W : Matrix n n ℂ)ᴴ * (W : Matrix n n ℂ)) * S' := by
          rw [hW, Matrix.mul_one, hS'_psd.isHermitian.eq]
      _ = Mᴴ * M := by
          rw [← hWS', conjTranspose_mul (W : Matrix n n ℂ) S']; simp only [Matrix.mul_assoc]
  exact ⟨W, W.2, by rw [← hWS', (CFC.sqrt_unique hS'_sq hS'_psd.nonneg).symm]⟩

private lemma exists_sqrt_mul_conjTranspose_mul_unitary (M : Matrix n n ℂ) :
    ∃ W ∈ Matrix.unitaryGroup n ℂ, M = CFC.sqrt (M * Mᴴ) * W := by
  obtain ⟨U, hU, hM⟩ := exists_unitary_mul_sqrt_conjTranspose_mul Mᴴ
  have hUstar : Uᴴ ∈ Matrix.unitaryGroup n ℂ := by
    simpa [star_eq_conjTranspose] using Unitary.star_mem hU
  refine ⟨Uᴴ, hUstar, ?_⟩
  have hadj := congrArg conjTranspose hM
  simpa [conjTranspose_mul, conjTranspose_conjTranspose, (isHermitian_sqrt _).eq] using hadj

private lemma re_trace_conjTranspose_mul_le_uhlmannFidelity (X Y : Matrix n n ℂ) :
    (Xᴴ * Y).trace.re ≤ uhlmannFidelity (X * Xᴴ) (Y * Yᴴ) := by
  obtain ⟨U, hU, hX⟩ := exists_sqrt_mul_conjTranspose_mul_unitary X
  obtain ⟨V, hV, hY⟩ := exists_sqrt_mul_conjTranspose_mul_unitary Y
  have hVU : V * Uᴴ ∈ Matrix.unitaryGroup n ℂ :=
    Submonoid.mul_mem _ hV (by simpa [star_eq_conjTranspose] using Unitary.star_mem hU)
  have htr : (Xᴴ * Y).trace =
      (CFC.sqrt (Y * Yᴴ) * (V * Uᴴ) * CFC.sqrt (X * Xᴴ)).trace := by
    conv_lhs => rw [hX, hY]
    rw [conjTranspose_mul, (isHermitian_sqrt _).eq,
      show (Uᴴ * CFC.sqrt (X * Xᴴ)) * (CFC.sqrt (Y * Yᴴ) * V) =
        (Uᴴ * CFC.sqrt (X * Xᴴ)) * (CFC.sqrt (Y * Yᴴ) * V) from rfl,
      Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  calc (Xᴴ * Y).trace.re
      ≤ ‖(Xᴴ * Y).trace‖ := Complex.re_le_norm _
    _ ≤ uhlmannFidelity (Y * Yᴴ) (X * Xᴴ) := by
        rw [htr]
        exact norm_trace_sqrt_mul_unitary_mul_sqrt_le_uhlmannFidelity (Y * Yᴴ)
          (posSemidef_mul_conjTranspose X) hVU
    _ = uhlmannFidelity (X * Xᴴ) (Y * Yᴴ) :=
        uhlmannFidelity_symm (posSemidef_mul_conjTranspose Y) (posSemidef_mul_conjTranspose X)

private lemma two_mul_uhlmannFidelity_conj_le {S K Q : Matrix n n ℂ}
    (hS : S.PosSemidef) (hK : K.PosSemidef) (hQ : Q.PosSemidef) :
    2 * uhlmannFidelity (K * S * K) Q ≤ (S * K).trace.re + (Q * K).trace.re := by
  set M := CFC.sqrt S * K * CFC.sqrt Q
  have hMM : Mᴴ * M = CFC.sqrt Q * (K * S * K) * CFC.sqrt Q := by
    simp only [M, conjTranspose_mul, (isHermitian_sqrt S).eq, (isHermitian_sqrt Q).eq,
      hK.isHermitian.eq, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (CFC.sqrt S) (CFC.sqrt S), CFC.sqrt_mul_sqrt_self S hS.nonneg]
  obtain ⟨W, hW, hMW⟩ := exists_unitary_mul_sqrt_conjTranspose_mul M
  have hWW' : Wᴴ * W = 1 := by simpa [star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hW
  have hWW : W * Wᴴ = 1 := by simpa [star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hW
  have hWM : Wᴴ * M = CFC.sqrt (CFC.sqrt Q * (K * S * K) * CFC.sqrt Q) := by
    conv_lhs => rw [hMW]
    rw [← Matrix.mul_assoc, hWW', Matrix.one_mul, hMM]
  have hKSK_psd : (K * S * K).PosSemidef := by
    simpa [hK.isHermitian.eq] using hS.conjTranspose_mul_mul_same K
  set A := CFC.sqrt K * CFC.sqrt S * W
  set B := CFC.sqrt K * CFC.sqrt Q
  have hAB : Aᴴ * B = Wᴴ * M := by
    simp only [A, B, M, conjTranspose_mul, (isHermitian_sqrt K).eq, (isHermitian_sqrt S).eq,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (CFC.sqrt K) (CFC.sqrt K), CFC.sqrt_mul_sqrt_self K hK.nonneg]
  have hAA : (Aᴴ * A).trace = (S * K).trace := by
    calc (Aᴴ * A).trace
        = ((Wᴴ * (CFC.sqrt S * (CFC.sqrt K * CFC.sqrt K) * CFC.sqrt S)) * W).trace := by
          simp only [A, conjTranspose_mul, (isHermitian_sqrt K).eq, (isHermitian_sqrt S).eq,
            Matrix.mul_assoc]
      _ = (W * (Wᴴ * (CFC.sqrt S * K * CFC.sqrt S))).trace := by
          rw [CFC.sqrt_mul_sqrt_self K hK.nonneg, Matrix.trace_mul_comm]
      _ = (S * K).trace := by
          rw [← Matrix.mul_assoc W Wᴴ, hWW, Matrix.one_mul, Matrix.trace_mul_comm,
            ← Matrix.mul_assoc, CFC.sqrt_mul_sqrt_self S hS.nonneg]
  have hBB : (Bᴴ * B).trace = (Q * K).trace := by
    calc (Bᴴ * B).trace
        = (CFC.sqrt Q * (CFC.sqrt K * CFC.sqrt K) * CFC.sqrt Q).trace := by
          simp only [B, conjTranspose_mul, (isHermitian_sqrt K).eq, (isHermitian_sqrt Q).eq,
            Matrix.mul_assoc]
      _ = (Q * K).trace := by
          rw [CFC.sqrt_mul_sqrt_self K hK.nonneg, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
            CFC.sqrt_mul_sqrt_self Q hQ.nonneg]
  have hBA_re : (Bᴴ * A).trace.re = (Aᴴ * B).trace.re := by
    have hc : (Bᴴ * A).trace = star (Aᴴ * B).trace := by
      rw [← trace_conjTranspose, conjTranspose_mul Aᴴ B, conjTranspose_conjTranspose]
    rw [hc, Complex.star_def, Complex.conj_re]
  have hexp : (A - B)ᴴ * (A - B) = Aᴴ * A + Bᴴ * B - Aᴴ * B - Bᴴ * A := by
    rw [conjTranspose_sub]; noncomm_ring
  have hnonneg : 0 ≤ ((A - B)ᴴ * (A - B)).trace.re :=
    (RCLike.nonneg_iff.mp (posSemidef_conjTranspose_mul_self (A - B)).trace_nonneg).1
  rw [hexp, trace_sub, trace_sub, trace_add, hAA, hBB] at hnonneg
  simp only [Complex.sub_re, Complex.add_re, hBA_re, hAB, hWM, ← uhlmannFidelity_def,
    uhlmannFidelity_symm hQ hKSK_psd] at hnonneg
  linarith

open scoped Matrix.Norms.Frobenius in
private lemma eq_of_two_mul_uhlmannFidelity_conj_eq {S K Q : Matrix n n ℂ}
    (hS : S.PosDef) (hK : K.PosDef) (hQ : Q.PosSemidef)
    (heq : 2 * uhlmannFidelity (K * S * K) Q = (S * K).trace.re + (Q * K).trace.re) :
    Q = S := by
  set M := CFC.sqrt S * K * CFC.sqrt Q
  have hMM : Mᴴ * M = CFC.sqrt Q * (K * S * K) * CFC.sqrt Q := by
    simp only [M, conjTranspose_mul, (isHermitian_sqrt S).eq, (isHermitian_sqrt Q).eq,
      hK.isHermitian.eq, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (CFC.sqrt S) (CFC.sqrt S),
      CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg]
  obtain ⟨W, hW, hMW⟩ := exists_unitary_mul_sqrt_conjTranspose_mul M
  have hWW' : Wᴴ * W = 1 := by simpa [star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hW
  have hWW : W * Wᴴ = 1 := by simpa [star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hW
  have hWM : Wᴴ * M = CFC.sqrt (CFC.sqrt Q * (K * S * K) * CFC.sqrt Q) := by
    conv_lhs => rw [hMW]
    rw [← Matrix.mul_assoc, hWW', Matrix.one_mul, hMM]
  have hKSK_psd : (K * S * K).PosSemidef := by
    simpa [hK.isHermitian.eq] using hS.posSemidef.conjTranspose_mul_mul_same K
  set A := CFC.sqrt K * CFC.sqrt S * W
  set B := CFC.sqrt K * CFC.sqrt Q
  have hAB : Aᴴ * B = Wᴴ * M := by
    simp only [A, B, M, conjTranspose_mul, (isHermitian_sqrt K).eq, (isHermitian_sqrt S).eq,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (CFC.sqrt K) (CFC.sqrt K),
      CFC.sqrt_mul_sqrt_self K hK.posSemidef.nonneg]
  have hAA : (Aᴴ * A).trace = (S * K).trace := by
    calc (Aᴴ * A).trace
        = ((Wᴴ * (CFC.sqrt S * (CFC.sqrt K * CFC.sqrt K) * CFC.sqrt S)) * W).trace := by
          simp only [A, conjTranspose_mul, (isHermitian_sqrt K).eq, (isHermitian_sqrt S).eq,
            Matrix.mul_assoc]
      _ = (W * (Wᴴ * (CFC.sqrt S * K * CFC.sqrt S))).trace := by
          rw [CFC.sqrt_mul_sqrt_self K hK.posSemidef.nonneg, Matrix.trace_mul_comm]
      _ = (S * K).trace := by
          rw [← Matrix.mul_assoc W Wᴴ, hWW, Matrix.one_mul, Matrix.trace_mul_comm,
            ← Matrix.mul_assoc, CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg]
  have hBB : (Bᴴ * B).trace = (Q * K).trace := by
    calc (Bᴴ * B).trace
        = (CFC.sqrt Q * (CFC.sqrt K * CFC.sqrt K) * CFC.sqrt Q).trace := by
          simp only [B, conjTranspose_mul, (isHermitian_sqrt K).eq, (isHermitian_sqrt Q).eq,
            Matrix.mul_assoc]
      _ = (Q * K).trace := by
          rw [CFC.sqrt_mul_sqrt_self K hK.posSemidef.nonneg, Matrix.trace_mul_comm,
            ← Matrix.mul_assoc, CFC.sqrt_mul_sqrt_self Q hQ.nonneg]
  have hBA_re : (Bᴴ * A).trace.re = (Aᴴ * B).trace.re := by
    have hc : (Bᴴ * A).trace = star (Aᴴ * B).trace := by
      rw [← trace_conjTranspose, conjTranspose_mul Aᴴ B, conjTranspose_conjTranspose]
    rw [hc, Complex.star_def, Complex.conj_re]
  have hexp : (A - B)ᴴ * (A - B) = Aᴴ * A + Bᴴ * B - Aᴴ * B - Bᴴ * A := by
    rw [conjTranspose_sub]; noncomm_ring
  have hnorm_sq : ‖A - B‖ ^ 2 = ((A - B)ᴴ * (A - B)).trace.re := by
    have h1 : ((‖A - B‖ ^ 2 : ℝ) : ℂ) = ((A - B)ᴴ * (A - B)).trace := by
      rw [← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, inner_self_eq_norm_sq_to_K,
        Complex.ofReal_pow]; rfl
    exact (Complex.ofReal_re (‖A - B‖ ^ 2)).symm.trans (congrArg Complex.re h1)
  have htr0 : ((A - B)ᴴ * (A - B)).trace.re = 0 := by
    rw [hexp, trace_sub, trace_sub, trace_add, hAA, hBB]
    simp only [Complex.sub_re, Complex.add_re, hBA_re, hAB, hWM, ← uhlmannFidelity_def,
      uhlmannFidelity_symm hQ hKSK_psd]
    linarith
  have hAB_eq : A = B :=
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (hnorm_sq.trans htr0)))
  let _ : Invertible (CFC.sqrt K) := (isUnit_sqrt_of_posDef hK).invertible
  have hSW : CFC.sqrt S * W = CFC.sqrt Q := by
    calc CFC.sqrt S * W = (CFC.sqrt K)⁻¹ * A := by
          dsimp only [A]
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.one_mul]
      _ = (CFC.sqrt K)⁻¹ * B := by rw [hAB_eq]
      _ = CFC.sqrt Q := by
          dsimp only [B]
          rw [← Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.one_mul]
  calc Q = CFC.sqrt Q * (CFC.sqrt Q)ᴴ := by
        rw [(isHermitian_sqrt Q).eq, CFC.sqrt_mul_sqrt_self Q hQ.nonneg]
    _ = (CFC.sqrt S * W) * (CFC.sqrt S * W)ᴴ := by rw [hSW]
    _ = CFC.sqrt S * (W * Wᴴ) * CFC.sqrt S := by
        simp only [conjTranspose_mul, (isHermitian_sqrt S).eq, Matrix.mul_assoc]
    _ = S := by rw [hWW, Matrix.mul_one, CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg]

/-- Any positive definite solution $P_\mu$ to the Bures-Wasserstein barycenter fixed-point
equation for a probability distribution $\mu$ globally minimizes `bwBarycenterObjective μ P` over
all positive semidefinite matrices $Q$. -/
theorem isMinOn_bwBarycenterObjective_of_fixedPoint {ι : Type*} [Fintype ι]
    {μ : ι → ℝ} {P : ι → Matrix n n ℂ} {P_μ : Matrix n n ℂ}
    (hμ : ∀ i, 0 ≤ μ i) (hμ_sum : ∑ i, μ i = 1) (hP : ∀ i, (P i).PosSemidef)
    (hP_μ : P_μ.PosDef)
    (hfp : P_μ = ∑ i, μ i • CFC.sqrt (CFC.sqrt P_μ * P i * CFC.sqrt P_μ)) :
    IsMinOn (bwBarycenterObjective μ P) {Q : Matrix n n ℂ | Q.PosSemidef} P_μ := by
  intro Q hQ
  set SR := CFC.sqrt P_μ
  let _ : Invertible SR := (isUnit_sqrt_of_posDef hP_μ).invertible
  set K : ι → Matrix n n ℂ := fun i ↦ TauCeti.geometricMean P_μ⁻¹ (P i)
  have hK_eq : ∀ i, K i = SR⁻¹ * CFC.sqrt (SR * P i * SR) * SR⁻¹ := fun i ↦ by
    dsimp only [K, SR]
    rw [Matrix.nonsing_inv_eq_ringInverse, hP_μ.geometricMean_ringInverse_eq_sqrt_mul_mul_sqrt]
  have hK_psd : ∀ i, (K i).PosSemidef := fun i ↦ by
    have heq : K i = (SR⁻¹)ᴴ * CFC.sqrt (SR * P i * SR) * SR⁻¹ := by
      rw [hK_eq i, (isHermitian_inv_sqrt P_μ).eq]
    exact heq ▸ (CFC.sqrt_nonneg (SR * P i * SR)).posSemidef.conjTranspose_mul_mul_same SR⁻¹
  have hK_ric : ∀ i, K i * P_μ * K i = P i := fun i ↦ by
    dsimp only [K]
    rw [Matrix.nonsing_inv_eq_ringInverse]
    exact TauCeti.geometricMean_ringInverse_mul_mul_geometricMean_ringInverse
      hP_μ.isStrictlyPositive (hP i).nonneg
  have hK_sum : ∑ i, μ i • K i = 1 := by
    have hconj := congrArg (fun X ↦ SR⁻¹ * X * SR⁻¹) hfp
    have h1 : SR⁻¹ * P_μ * SR⁻¹ = 1 := by
      conv_lhs => arg 1; arg 2; rw [← CFC.sqrt_mul_sqrt_self P_μ hP_μ.posSemidef.nonneg]
      rw [← Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.one_mul,
        Matrix.mul_inv_of_invertible]
    rw [h1, Finset.mul_sum, Finset.sum_mul] at hconj
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hconj.symm
    rw [Matrix.mul_smul, Matrix.smul_mul, hK_eq i]
  have hfid_self : ∑ i, μ i * uhlmannFidelity (P i) P_μ = P_μ.trace.re := by
    have htr := congrArg (fun X ↦ X.trace.re) hfp
    rw [trace_sum, Complex.re_sum] at htr
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans htr.symm
    rw [trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, ← uhlmannFidelity_def, uhlmannFidelity_symm hP_μ.posSemidef (hP i)]
  have hfid_Q : 2 * ∑ i, μ i * uhlmannFidelity (P i) Q ≤ P_μ.trace.re + Q.trace.re := by
    have hbound : ∑ i, μ i * (2 * uhlmannFidelity (P i) Q) ≤
        ∑ i, μ i * ((P_μ * K i).trace.re + (Q * K i).trace.re) :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
        (by rw [← hK_ric i]; exact two_mul_uhlmannFidelity_conj_le hP_μ.posSemidef (hK_psd i) hQ)
        (hμ i)
    have hlhs : ∑ i, μ i * (2 * uhlmannFidelity (P i) Q) =
        2 * ∑ i, μ i * uhlmannFidelity (P i) Q := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hrhs : ∑ i, μ i * ((P_μ * K i).trace.re + (Q * K i).trace.re) =
        (P_μ * ∑ i, μ i • K i).trace.re + (Q * ∑ i, μ i • K i).trace.re := by
      rw [Matrix.mul_sum, Matrix.mul_sum, trace_sum, trace_sum, Complex.re_sum, Complex.re_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [trace_smul, Complex.real_smul, mul_add]
    rw [hlhs, hrhs, hK_sum, Matrix.mul_one, Matrix.mul_one] at hbound
    exact hbound
  have hexp : ∀ X : Matrix n n ℂ, bwBarycenterObjective μ P X =
      (∑ i, μ i * (P i).trace.re) + X.trace.re - 2 * ∑ i, μ i * uhlmannFidelity (P i) X :=
    fun X ↦ by
      simp only [bwBarycenterObjective_def, buresDistSq_def, trace_add, Complex.add_re]
      have h1 : ∑ i, μ i * ((P i).trace.re + X.trace.re - 2 * uhlmannFidelity (P i) X) =
          (∑ i, μ i * (P i).trace.re) + (∑ i, μ i) * X.trace.re -
            2 * ∑ i, μ i * uhlmannFidelity (P i) X := by
        simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ← Finset.sum_mul, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [h1, hμ_sum, one_mul]
  change bwBarycenterObjective μ P P_μ ≤ bwBarycenterObjective μ P Q
  rw [hexp P_μ, hexp Q, hfid_self]
  linarith

/-- Strict global optimality of a Bures-Wasserstein barycenter fixed point: when at least one
strictly positive weight $\mu_{i_0} > 0$ corresponds to a positive definite matrix $P_{i_0}$, any
positive semidefinite matrix $Q$ achieving objective value at most that of $P_\mu$ equals $P_\mu$.
-/
theorem eq_of_bwBarycenterObjective_le_of_fixedPoint {ι : Type*} [Fintype ι]
    {μ : ι → ℝ} {P : ι → Matrix n n ℂ} {P_μ Q : Matrix n n ℂ}
    (hμ : ∀ i, 0 ≤ μ i) (hμ_sum : ∑ i, μ i = 1) (hP : ∀ i, (P i).PosSemidef)
    {i₀ : ι} (hμ₀ : 0 < μ i₀) (hP₀ : (P i₀).PosDef)
    (hP_μ : P_μ.PosDef)
    (hfp : P_μ = ∑ i, μ i • CFC.sqrt (CFC.sqrt P_μ * P i * CFC.sqrt P_μ))
    (hQ : Q.PosSemidef) (hle : bwBarycenterObjective μ P Q ≤ bwBarycenterObjective μ P P_μ) :
    Q = P_μ := by
  set SR := CFC.sqrt P_μ
  let _ : Invertible SR := (isUnit_sqrt_of_posDef hP_μ).invertible
  set K : ι → Matrix n n ℂ := fun i ↦ TauCeti.geometricMean P_μ⁻¹ (P i)
  have hK_eq : ∀ i, K i = SR⁻¹ * CFC.sqrt (SR * P i * SR) * SR⁻¹ := fun i ↦ by
    dsimp only [K, SR]
    rw [Matrix.nonsing_inv_eq_ringInverse, hP_μ.geometricMean_ringInverse_eq_sqrt_mul_mul_sqrt]
  have hK_psd : ∀ i, (K i).PosSemidef := fun i ↦ by
    have heq : K i = (SR⁻¹)ᴴ * CFC.sqrt (SR * P i * SR) * SR⁻¹ := by
      rw [hK_eq i, (isHermitian_inv_sqrt P_μ).eq]
    exact heq ▸ (CFC.sqrt_nonneg (SR * P i * SR)).posSemidef.conjTranspose_mul_mul_same SR⁻¹
  have hK_ric : ∀ i, K i * P_μ * K i = P i := fun i ↦ by
    dsimp only [K]
    rw [Matrix.nonsing_inv_eq_ringInverse]
    exact TauCeti.geometricMean_ringInverse_mul_mul_geometricMean_ringInverse
      hP_μ.isStrictlyPositive (hP i).nonneg
  have hK_sum : ∑ i, μ i • K i = 1 := by
    have hconj := congrArg (fun X ↦ SR⁻¹ * X * SR⁻¹) hfp
    have h1 : SR⁻¹ * P_μ * SR⁻¹ = 1 := by
      conv_lhs => arg 1; arg 2; rw [← CFC.sqrt_mul_sqrt_self P_μ hP_μ.posSemidef.nonneg]
      rw [← Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.one_mul,
        Matrix.mul_inv_of_invertible]
    rw [h1, Finset.mul_sum, Finset.sum_mul] at hconj
    exact (Finset.sum_congr rfl fun i _ ↦ by
      rw [Matrix.mul_smul, Matrix.smul_mul, hK_eq i]).trans hconj.symm
  have hfid_self : ∑ i, μ i * uhlmannFidelity (P i) P_μ = P_μ.trace.re := by
    have htr := congrArg (fun X ↦ X.trace.re) hfp
    rw [trace_sum, Complex.re_sum] at htr
    exact (Finset.sum_congr rfl fun i _ ↦ by
      rw [trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, ← uhlmannFidelity_def,
        uhlmannFidelity_symm hP_μ.posSemidef (hP i)]).trans htr.symm
  have hexp : ∀ X : Matrix n n ℂ, bwBarycenterObjective μ P X =
      (∑ i, μ i * (P i).trace.re) + X.trace.re - 2 * ∑ i, μ i * uhlmannFidelity (P i) X :=
    fun X ↦ by
      simp only [bwBarycenterObjective_def, buresDistSq_def, trace_add, Complex.add_re]
      have h1 : ∑ i, μ i * ((P i).trace.re + X.trace.re - 2 * uhlmannFidelity (P i) X) =
          (∑ i, μ i * (P i).trace.re) + (∑ i, μ i) * X.trace.re -
            2 * ∑ i, μ i * uhlmannFidelity (P i) X := by
        simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ← Finset.sum_mul, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [h1, hμ_sum, one_mul]
  set d : ι → ℝ := fun i ↦ (P_μ * K i).trace.re + (Q * K i).trace.re -
    2 * uhlmannFidelity (P i) Q
  have hd_nn : ∀ i, 0 ≤ μ i * d i := fun i ↦ mul_nonneg (hμ i) <| by
    dsimp only [d]; rw [← hK_ric i]
    linarith [two_mul_uhlmannFidelity_conj_le hP_μ.posSemidef (hK_psd i) hQ]
  have hsum_d : ∑ i, μ i * d i = bwBarycenterObjective μ P Q - bwBarycenterObjective μ P P_μ := by
    have hPK : ∑ i, μ i * (P_μ * K i).trace.re = P_μ.trace.re := by
      have h1 : (P_μ * ∑ i, μ i • K i).trace.re = P_μ.trace.re := by rw [hK_sum, Matrix.mul_one]
      rw [Matrix.mul_sum, trace_sum, Complex.re_sum] at h1
      exact (Finset.sum_congr rfl fun i _ ↦ by simp [trace_smul, Complex.real_smul]).trans h1
    have hQK : ∑ i, μ i * (Q * K i).trace.re = Q.trace.re := by
      have h1 : (Q * ∑ i, μ i • K i).trace.re = Q.trace.re := by rw [hK_sum, Matrix.mul_one]
      rw [Matrix.mul_sum, trace_sum, Complex.re_sum] at h1
      exact (Finset.sum_congr rfl fun i _ ↦ by simp [trace_smul, Complex.real_smul]).trans h1
    have hsplit : ∑ i, μ i * d i =
        (∑ i, μ i * (P_μ * K i).trace.re) + (∑ i, μ i * (Q * K i).trace.re) -
          2 * ∑ i, μ i * uhlmannFidelity (P i) Q := by
      dsimp only [d]
      simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsplit, hPK, hQK, hexp Q, hexp P_μ, hfid_self]; ring
  have hsum0 : ∑ i, μ i * d i = 0 :=
    le_antisymm (by linarith) (Finset.sum_nonneg fun i _ ↦ hd_nn i)
  have hterm0 : μ i₀ * d i₀ = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hd_nn i).mp hsum0 i₀ (Finset.mem_univ i₀)
  have hd0 : d i₀ = 0 := (mul_eq_zero.mp hterm0).resolve_left hμ₀.ne'
  have hK₀_pd : (K i₀).PosDef := geometricMean_posDef hP_μ.inv hP₀
  refine eq_of_two_mul_uhlmannFidelity_conj_eq hP_μ hK₀_pd hQ ?_
  rw [hK_ric i₀]; dsimp only [d] at hd0; linarith

/-- Existence and uniqueness of the Bures-Wasserstein barycenter minimizing
$\sum_i \mu_i \mathrm{B}^{\mathrm{U}}(P_i, Q)$ over positive semidefinite matrices $Q$. -/
theorem existsUnique_isMinOn_bwBarycenterObjective {ι : Type*} [Fintype ι]
    {μ : ι → ℝ} {P : ι → Matrix n n ℂ}
    (hμ : ∀ i, 0 ≤ μ i) (hμ_sum : ∑ i, μ i = 1) (hP : ∀ i, (P i).PosSemidef)
    {i₀ : ι} (hμ₀ : 0 < μ i₀) (hP₀ : (P i₀).PosDef) :
    ∃! P_μ : Matrix n n ℂ, P_μ.PosSemidef ∧
      IsMinOn (bwBarycenterObjective μ P) {Q : Matrix n n ℂ | Q.PosSemidef} P_μ := by
  obtain ⟨P_μ, hP_μ, hfp⟩ := exists_posDef_bwBarycenter_fixedPoint hμ hP hμ₀ hP₀
  refine ⟨P_μ, ⟨hP_μ.posSemidef,
    isMinOn_bwBarycenterObjective_of_fixedPoint hμ hμ_sum hP hP_μ hfp⟩, ?_⟩
  rintro Q ⟨hQ, hmin⟩
  exact eq_of_bwBarycenterObjective_le_of_fixedPoint hμ hμ_sum hP hμ₀ hP₀ hP_μ hfp hQ
    (hmin hP_μ.posSemidef)

end BarycentersAndMultivariate

/-- Existence and uniqueness of the positive definite solution $P_\mu$ to the Bures-Wasserstein
barycenter fixed-point equation $P_\mu = \sum_i \mu_i \sqrt{P_\mu^{1/2} P_i P_\mu^{1/2}}$. -/
theorem existsUnique_posDef_bwBarycenter_fixedPoint {n ι : Type*} [Fintype n] [Fintype ι]
    {μ : ι → ℝ} {P : ι → Matrix n n ℂ}
    (hμ : ∀ i, 0 ≤ μ i) (hμ_sum : ∑ i, μ i = 1) (hP : ∀ i, (P i).PosSemidef)
    {i₀ : ι} (hμ₀ : 0 < μ i₀) (hP₀ : (P i₀).PosDef) :
    ∃! P_μ : Matrix n n ℂ, P_μ.PosDef ∧
      P_μ = ∑ i, μ i • CFC.sqrt (CFC.sqrt P_μ * P i * CFC.sqrt P_μ) := by
  classical
  obtain ⟨P_μ, hP_μ, hfp⟩ := exists_posDef_bwBarycenter_fixedPoint hμ hP hμ₀ hP₀
  refine ⟨P_μ, ⟨hP_μ, hfp⟩, ?_⟩
  rintro Q ⟨hQ, hQfp⟩
  have hQmin := isMinOn_bwBarycenterObjective_of_fixedPoint hμ hμ_sum hP hQ hQfp
  exact eq_of_bwBarycenterObjective_le_of_fixedPoint hμ hμ_sum hP hμ₀ hP₀ hP_μ hfp hQ.posSemidef
    (hQmin hP_μ.posSemidef)

section BarycentersAndMultivariateCont

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Full equivalence between minimizing the Bures-Wasserstein barycenter objective over positive
semidefinite matrices and being a positive definite fixed point
$Q = \sum_i \mu_i \sqrt{Q^{1/2} P_i Q^{1/2}}$. -/
theorem isMinOn_bwBarycenterObjective_iff_fixedPoint {ι : Type*} [Fintype ι]
    {μ : ι → ℝ} {P : ι → Matrix n n ℂ} {Q : Matrix n n ℂ}
    (hμ : ∀ i, 0 ≤ μ i) (hμ_sum : ∑ i, μ i = 1) (hP : ∀ i, (P i).PosSemidef)
    {i₀ : ι} (hμ₀ : 0 < μ i₀) (hP₀ : (P i₀).PosDef) (hQ : Q.PosSemidef) :
    IsMinOn (bwBarycenterObjective μ P) {X : Matrix n n ℂ | X.PosSemidef} Q ↔
      Q.PosDef ∧ Q = ∑ i, μ i • CFC.sqrt (CFC.sqrt Q * P i * CFC.sqrt Q) := by
  refine ⟨fun hmin ↦ ?_, fun ⟨hQ_pd, hfp⟩ ↦
    isMinOn_bwBarycenterObjective_of_fixedPoint hμ hμ_sum hP hQ_pd hfp⟩
  obtain ⟨P_μ, hP_μ, hfp⟩ := exists_posDef_bwBarycenter_fixedPoint hμ hP hμ₀ hP₀
  have hQP := eq_of_bwBarycenterObjective_le_of_fixedPoint hμ hμ_sum hP hμ₀ hP₀ hP_μ hfp hQ
    (hmin hP_μ.posSemidef)
  exact hQP ▸ ⟨hP_μ, hfp⟩

/-- Closed-form polynomial expansion
$\gamma_{P_0 P_1}^{\mathrm{BW}}(t) = (1 - t)^2 P_0 + t^2 P_1 + t(1 - t) (\sqrt{P_0 P_1} +
\sqrt{P_1 P_0})$ of the two-point Bures-Wasserstein geodesic for positive definite $P_0, P_1$. -/
theorem bwGeodesic_closedForm {P₀ P₁ : Matrix n n ℂ} (hP₀ : P₀.PosDef) (hP₁ : P₁.PosDef)
    (t : ℝ) :
    bwGeodesic P₀ P₁ t =
      (1 - t) ^ 2 • P₀ + t ^ 2 • P₁ +
        (t * (1 - t)) • (posSpecSqrt (P₀ * P₁) + posSpecSqrt (P₁ * P₀)) := by
  set G := TauCeti.geometricMean P₀⁻¹ P₁
  have hric : G * P₀ * G = P₁ := by
    dsimp only [G]
    rw [Matrix.nonsing_inv_eq_ringInverse]
    exact TauCeti.geometricMean_ringInverse_mul_mul_geometricMean_ringInverse
      hP₀.isStrictlyPositive hP₁.posSemidef.nonneg
  have hPG : P₀ * G = posSpecSqrt (P₀ * P₁) := mul_geometricMean_inv_eq_posSpecSqrt hP₀ hP₁
  have hGP : G * P₀ = posSpecSqrt (P₁ * P₀) := geometricMean_inv_mul_eq_posSpecSqrt hP₀ hP₁
  rw [bwGeodesic_def]
  change ((1 - t) • (1 : Matrix n n ℂ) + t • G) * P₀ * ((1 - t) • (1 : Matrix n n ℂ) + t • G) = _
  have hexp : ((1 - t) • (1 : Matrix n n ℂ) + t • G) * P₀ *
      ((1 - t) • (1 : Matrix n n ℂ) + t • G) =
      ((1 - t) * (1 - t)) • P₀ + ((1 - t) * t) • (P₀ * G) +
        (t * (1 - t)) • (G * P₀) + (t * t) • (G * P₀ * G) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, smul_add, smul_smul]
    ext i j; simp [Complex.real_smul]; ring
  rw [hexp, hric, hPG, hGP]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
  push_cast
  ring

/-- For $t \in [0, 1]$ and positive definite $P_0, P_1$, the Bures-Wasserstein geodesic
$\gamma_{P_0 P_1}^{\mathrm{BW}}(t)$ globally minimizes the two-point barycenter objective with
weights $(1 - t, t)$ and admits the closed form $(1 - t)^2 P_0 + t^2 P_1 + t(1 - t)(\sqrt{P_0 P_1}
+ \sqrt{P_1 P_0})$. -/
theorem isMinOn_bwBarycenterObjective_fin_two {P₀ P₁ : Matrix n n ℂ}
    (hP₀ : P₀.PosDef) (hP₁ : P₁.PosDef) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    IsMinOn (bwBarycenterObjective ![1 - t, t] ![P₀, P₁])
        {Q : Matrix n n ℂ | Q.PosSemidef} (bwGeodesic P₀ P₁ t) ∧
      bwGeodesic P₀ P₁ t =
        (1 - t) ^ 2 • P₀ + t ^ 2 • P₁ +
          (t * (1 - t)) • (posSpecSqrt (P₀ * P₁) + posSpecSqrt (P₁ * P₀)) := by
  refine ⟨isMinOn_bwBarycenterObjective_of_fixedPoint ?_ ?_ ?_ (bwGeodesic_posDef hP₀ hP₁ ht) ?_,
    bwGeodesic_closedForm hP₀ hP₁ t⟩
  · intro i; fin_cases i <;> simp [ht.1, ht.2]
  · simp [Fin.sum_univ_two]
  · intro i; fin_cases i <;> simp [hP₀.posSemidef, hP₁.posSemidef]
  · simpa [Fin.sum_univ_two] using bwGeodesic_fixedPoint hP₀ hP₁ ht

private lemma totalFidelity_pos_of_posDef {m : ℕ} (hm : 1 ≤ m) {ρ : Fin m → Matrix n n ℂ}
    {σ : Matrix n n ℂ} (hρ : ∀ i, (ρ i).IsDensityMatrix) (hσ : σ.PosDef) :
    0 < totalFidelity ρ σ := by
  let i₀ : Fin m := ⟨0, hm⟩
  have hρ₀_ne : ρ i₀ ≠ 0 := fun h0 ↦ by
    have htr := (hρ i₀).trace
    rw [h0, trace_zero] at htr
    exact zero_ne_one htr
  let _ : Invertible (CFC.sqrt σ) := (isUnit_sqrt_of_posDef hσ).invertible
  have hconj_psd : (CFC.sqrt σ * ρ i₀ * CFC.sqrt σ).PosSemidef := by
    simpa [(isHermitian_sqrt σ).eq] using
      (hρ i₀).posSemidef.conjTranspose_mul_mul_same (CFC.sqrt σ)
  have hS₀_ne : CFC.sqrt (CFC.sqrt σ * ρ i₀ * CFC.sqrt σ) ≠ 0 := fun h0 ↦ by
    have hsq := CFC.sqrt_mul_sqrt_self _ hconj_psd.nonneg
    rw [h0, Matrix.mul_zero] at hsq
    have hρ0 : ρ i₀ = (CFC.sqrt σ)⁻¹ * (CFC.sqrt σ * ρ i₀ * CFC.sqrt σ) * (CFC.sqrt σ)⁻¹ := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.one_mul,
        Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.mul_one]
    rw [← hsq, Matrix.mul_zero, Matrix.zero_mul] at hρ0
    exact hρ₀_ne hρ0
  have hpos₀ : 0 < uhlmannFidelity (ρ i₀) σ := by
    rw [uhlmannFidelity_symm (hρ i₀).posSemidef hσ.posSemidef, uhlmannFidelity_def]
    exact (CFC.sqrt_nonneg _).posSemidef.re_trace_pos_of_ne_zero hS₀_ne
  rw [totalFidelity_def]
  exact lt_of_lt_of_le hpos₀
    (Finset.single_le_sum (fun i _ ↦ uhlmannFidelity_nonneg (ρ i) σ) (Finset.mem_univ i₀))

/-- Equivalence between maximizing `totalFidelity ρ` over density matrices at a positive definite
density matrix $\sigma$ and satisfying the fixed-point equation
$\sigma = f(\sigma)^{-1} \sum_i \sqrt{\sigma^{1/2} \rho_i \sigma^{1/2}}$. -/
theorem isMaxOn_totalFidelity_iff_fixedPoint {m : ℕ} (hm : 1 ≤ m)
    {ρ : Fin m → Matrix n n ℂ} {σ : Matrix n n ℂ}
    (hρ : ∀ i, (ρ i).IsDensityMatrix) (hσ_dens : σ.IsDensityMatrix) (hσ_pos : σ.PosDef) :
    IsMaxOn (totalFidelity ρ) {τ : Matrix n n ℂ | τ.IsDensityMatrix} σ ↔
      σ = (totalFidelity ρ σ)⁻¹ • ∑ i : Fin m, CFC.sqrt (CFC.sqrt σ * ρ i * CFC.sqrt σ) := by
  set S : Fin m → Matrix n n ℂ := fun i ↦ CFC.sqrt (CFC.sqrt σ * ρ i * CFC.sqrt σ)
  set M : Matrix n n ℂ := ∑ i : Fin m, S i
  set f : ℝ := totalFidelity ρ σ
  have hf_pos : 0 < f := totalFidelity_pos_of_posDef hm hρ hσ_pos
  let _ : Invertible (CFC.sqrt σ) := (isUnit_sqrt_of_posDef hσ_pos).invertible
  have hσ_inv : σ⁻¹ = (CFC.sqrt σ)⁻¹ * (CFC.sqrt σ)⁻¹ := by
    conv_lhs => rw [← CFC.sqrt_mul_sqrt_self σ hσ_pos.posSemidef.nonneg, Matrix.mul_inv_rev]
  have hS_herm : ∀ i, (S i)ᴴ = S i := fun i ↦ (isHermitian_sqrt _).eq
  have hM_psd : M.PosSemidef := by
    refine posSemidef_sum _ fun i _ ↦ (CFC.sqrt_nonneg _).posSemidef
  have hM_tr : M.trace.re = f := by
    simp only [M, S, f, totalFidelity_def, trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← uhlmannFidelity_def, uhlmannFidelity_symm hσ_pos.posSemidef (hρ i).posSemidef]
  have hσ_re : σ.trace.re = 1 := by rw [hσ_dens.trace, Complex.one_re]
  constructor
  · intro hmax
    have hM_ne : M ≠ 0 := fun h0 ↦ by rw [h0, trace_zero, Complex.zero_re] at hM_tr; linarith
    set Y : Matrix n n ℂ := (CFC.sqrt σ)⁻¹ * M
    set N : Matrix n n ℂ := Y * Yᴴ
    have hN_eq : N = (CFC.sqrt σ)⁻¹ * (M * M) * (CFC.sqrt σ)⁻¹ := by
      simp only [N, Y, conjTranspose_mul, (isHermitian_inv_sqrt σ).eq, hM_psd.isHermitian.eq,
        Matrix.mul_assoc]
    have hN_psd : N.PosSemidef := posSemidef_mul_conjTranspose Y
    have hN_ne : N ≠ 0 := fun h0 ↦ hM_ne <| by
      have hMM : M * M = CFC.sqrt σ * N * CFC.sqrt σ := by
        rw [hN_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_inv_of_invertible,
          Matrix.one_mul, Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.mul_one]
      rw [h0, Matrix.mul_zero, Matrix.zero_mul] at hMM
      have hsqrt := CFC.sqrt_mul_self M hM_psd.nonneg
      rw [hMM, CFC.sqrt_zero] at hsqrt
      exact hsqrt.symm
    set c : ℝ := N.trace.re
    have hc_pos : 0 < c := hN_psd.re_trace_pos_of_ne_zero hN_ne
    have hN_tr_eq : N.trace = (M * σ⁻¹ * M).trace := by
      rw [hN_eq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hσ_inv]
      rw [Matrix.trace_mul_comm (σ⁻¹ * M) M, Matrix.mul_assoc]
    have hc_eq : c = (M * σ⁻¹ * M).trace.re := congrArg Complex.re hN_tr_eq
    set τ : Matrix n n ℂ := c⁻¹ • N
    have hτ_dens : τ.IsDensityMatrix := by
      have hconj : star N.trace = N.trace := by rw [← trace_conjTranspose, hN_psd.isHermitian.eq]
      have hNtr : N.trace = (c : ℂ) := Complex.ext rfl (by simp [Complex.conj_eq_iff_im.mp hconj])
      refine Matrix.isDensityMatrix_iff.mpr ⟨hN_psd.smul (inv_nonneg.mpr hc_pos.le), ?_⟩
      rw [trace_smul, hNtr, Complex.real_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hc_pos.ne',
        Complex.ofReal_one]
    have hfid_N : c ≤ totalFidelity ρ N := by
      rw [hc_eq, show M * σ⁻¹ * M = ∑ i : Fin m, S i * σ⁻¹ * M by
        simp only [M, Finset.sum_mul], trace_sum, Complex.re_sum, totalFidelity_def]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      set X : Matrix n n ℂ := (CFC.sqrt σ)⁻¹ * S i
      have hXX : X * Xᴴ = ρ i := by
        have hSS : S i * S i = CFC.sqrt σ * ρ i * CFC.sqrt σ := by
          refine CFC.sqrt_mul_sqrt_self _ ?_
          have hp : (CFC.sqrt σ * ρ i * CFC.sqrt σ).PosSemidef := by
            simpa [(isHermitian_sqrt σ).eq] using
              (hρ i).posSemidef.conjTranspose_mul_mul_same (CFC.sqrt σ)
          exact hp.nonneg
        calc X * Xᴴ
            = (CFC.sqrt σ)⁻¹ * (S i * S i) * (CFC.sqrt σ)⁻¹ := by
              simp only [X, conjTranspose_mul, (isHermitian_inv_sqrt σ).eq, hS_herm i,
                Matrix.mul_assoc]
          _ = ρ i := by
              rw [hSS, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.inv_mul_of_invertible,
                Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.mul_one]
      have hXY : Xᴴ * Y = S i * σ⁻¹ * M := by
        simp only [X, Y, conjTranspose_mul, (isHermitian_inv_sqrt σ).eq, hS_herm i]
        rw [hσ_inv]; simp only [Matrix.mul_assoc]
      simpa only [hXX, hXY] using re_trace_conjTranspose_mul_le_uhlmannFidelity X Y
    have hτ_le : totalFidelity ρ τ ≤ f := hmax hτ_dens
    have hτ_fid : totalFidelity ρ τ = (Real.sqrt c)⁻¹ * totalFidelity ρ N := by
      simp only [totalFidelity_def, τ, uhlmannFidelity_smul_right (inv_nonneg.mpr hc_pos.le) _
        hN_psd, Real.sqrt_inv, Finset.mul_sum]
    have hsqrt_le : Real.sqrt c ≤ f := by
      have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc_pos
      have h1 : Real.sqrt c ≤ (Real.sqrt c)⁻¹ * totalFidelity ρ N := by
        calc Real.sqrt c = (Real.sqrt c)⁻¹ * (Real.sqrt c * Real.sqrt c) := by
              rw [← mul_assoc, inv_mul_cancel₀ hsc.ne', one_mul]
          _ = (Real.sqrt c)⁻¹ * c := by rw [Real.mul_self_sqrt hc_pos.le]
          _ ≤ (Real.sqrt c)⁻¹ * totalFidelity ρ N :=
              mul_le_mul_of_nonneg_left hfid_N (inv_nonneg.mpr hsc.le)
      linarith
    have hc_le_sq : c ≤ f ^ 2 := by
      calc c = Real.sqrt c ^ 2 := (Real.sq_sqrt hc_pos.le).symm
        _ ≤ f ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg c) hsqrt_le 2
    open scoped Matrix.Norms.Frobenius in
    have hD_zero : (M - f • σ) * (CFC.sqrt σ)⁻¹ = 0 := by
      set D : Matrix n n ℂ := (M - f • σ) * (CFC.sqrt σ)⁻¹
      have hσ_mul_inv : σ * σ⁻¹ = 1 :=
        Matrix.mul_nonsing_inv σ ((Matrix.isUnit_iff_isUnit_det σ).mp hσ_pos.isUnit)
      have hinv_mul_σ : σ⁻¹ * σ = 1 :=
        Matrix.nonsing_inv_mul σ ((Matrix.isUnit_iff_isUnit_det σ).mp hσ_pos.isUnit)
      have hDD : D * Dᴴ = M * σ⁻¹ * M - (2 * f) • M + (f ^ 2) • σ := by
        have hadj : Dᴴ = (CFC.sqrt σ)⁻¹ * (M - f • σ) := by
          simp only [D, conjTranspose_mul, conjTranspose_sub, conjTranspose_smul, star_trivial,
            (isHermitian_inv_sqrt σ).eq, hM_psd.isHermitian.eq, hσ_pos.isHermitian.eq]
        rw [hadj]
        calc (M - f • σ) * (CFC.sqrt σ)⁻¹ * ((CFC.sqrt σ)⁻¹ * (M - f • σ))
            = (M - f • σ) * σ⁻¹ * (M - f • σ) := by rw [hσ_inv]; simp only [Matrix.mul_assoc]
          _ = M * σ⁻¹ * M - f • (M * (σ⁻¹ * σ)) - (f • ((σ * σ⁻¹) * M) -
                (f * f) • ((σ * σ⁻¹) * σ)) := by
              rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
              simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
          _ = M * σ⁻¹ * M - (2 * f) • M + (f ^ 2) • σ := by
              rw [hinv_mul_σ, hσ_mul_inv, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, sq]
              ext i j; simp [Complex.real_smul]; ring
      have hnorm_sq : ‖D‖ ^ 2 = (D * Dᴴ).trace.re := by
        have h1 : ((‖D‖ ^ 2 : ℝ) : ℂ) = (Dᴴ * D).trace := by
          rw [← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, inner_self_eq_norm_sq_to_K,
            Complex.ofReal_pow]; rfl
        rw [← Complex.ofReal_re (‖D‖ ^ 2), h1, Matrix.trace_mul_comm]
      have htr_le : (D * Dᴴ).trace.re ≤ 0 := by
        rw [hDD, trace_add, trace_sub, trace_smul, trace_smul]
        simp only [Complex.add_re, Complex.sub_re, Complex.real_smul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, ← hc_eq, hM_tr, hσ_re]
        nlinarith
      have h0 : ‖D‖ ^ 2 ≤ 0 := hnorm_sq ▸ htr_le
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg ‖D‖)))
    have hsub : M - f • σ = 0 := by
      calc M - f • σ = (M - f • σ) * ((CFC.sqrt σ)⁻¹ * CFC.sqrt σ) := by
            rw [Matrix.inv_mul_of_invertible, Matrix.mul_one]
        _ = ((M - f • σ) * (CFC.sqrt σ)⁻¹) * CFC.sqrt σ := (Matrix.mul_assoc _ _ _).symm
        _ = 0 := by rw [hD_zero, Matrix.zero_mul]
    rw [sub_eq_zero.mp hsub, inv_smul_smul₀ hf_pos.ne']
  · intro hfp τ hτ
    have hM_eq : M = f • σ := by
      conv_rhs => rw [hfp]
      rw [smul_smul, mul_inv_cancel₀ hf_pos.ne', one_smul]
    set K : Fin m → Matrix n n ℂ := fun i ↦ (CFC.sqrt σ)⁻¹ * S i * (CFC.sqrt σ)⁻¹
    have hK_psd : ∀ i, (K i).PosSemidef := fun i ↦ by
      have heq : K i = ((CFC.sqrt σ)⁻¹)ᴴ * S i * (CFC.sqrt σ)⁻¹ := by
        simp only [K, (isHermitian_inv_sqrt σ).eq]
      exact heq ▸ (CFC.sqrt_nonneg _).posSemidef.conjTranspose_mul_mul_same (CFC.sqrt σ)⁻¹
    have hK_ric : ∀ i, K i * σ * K i = ρ i := fun i ↦ by
      have hp : (CFC.sqrt σ * ρ i * CFC.sqrt σ).PosSemidef := by
        simpa [(isHermitian_sqrt σ).eq] using
          (hρ i).posSemidef.conjTranspose_mul_mul_same (CFC.sqrt σ)
      have hSS : S i * S i = CFC.sqrt σ * ρ i * CFC.sqrt σ := CFC.sqrt_mul_sqrt_self _ hp.nonneg
      have hmid : (CFC.sqrt σ)⁻¹ * σ * (CFC.sqrt σ)⁻¹ = 1 := by
        conv_lhs => arg 1; arg 2; rw [← CFC.sqrt_mul_sqrt_self σ hσ_pos.posSemidef.nonneg]
        rw [← Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.one_mul,
          Matrix.mul_inv_of_invertible]
      calc K i * σ * K i
          = (CFC.sqrt σ)⁻¹ * S i * ((CFC.sqrt σ)⁻¹ * σ * (CFC.sqrt σ)⁻¹) * S i *
              (CFC.sqrt σ)⁻¹ := by simp only [K, Matrix.mul_assoc]
        _ = (CFC.sqrt σ)⁻¹ * (S i * S i) * (CFC.sqrt σ)⁻¹ := by
            rw [hmid, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = ρ i := by
            rw [hSS, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.inv_mul_of_invertible,
              Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.mul_one]
    have hK_sum : ∑ i : Fin m, K i = f • (1 : Matrix n n ℂ) := by
      have h1 : (CFC.sqrt σ)⁻¹ * σ * (CFC.sqrt σ)⁻¹ = 1 := by
        conv_lhs => arg 1; arg 2; rw [← CFC.sqrt_mul_sqrt_self σ hσ_pos.posSemidef.nonneg]
        rw [← Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.one_mul,
          Matrix.mul_inv_of_invertible]
      calc ∑ i : Fin m, K i
          = (CFC.sqrt σ)⁻¹ * M * (CFC.sqrt σ)⁻¹ := by
            simp only [K, M, Finset.mul_sum, Finset.sum_mul]
        _ = f • ((CFC.sqrt σ)⁻¹ * σ * (CFC.sqrt σ)⁻¹) := by
            rw [hM_eq, Matrix.mul_smul, Matrix.smul_mul]
        _ = f • 1 := by rw [h1]
    have hbound : 2 * totalFidelity ρ τ ≤
        (σ * ∑ i : Fin m, K i).trace.re + (τ * ∑ i : Fin m, K i).trace.re := by
      rw [totalFidelity_def, Finset.mul_sum, Matrix.mul_sum, Matrix.mul_sum, trace_sum, trace_sum,
        Complex.re_sum, Complex.re_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← hK_ric i]
      exact two_mul_uhlmannFidelity_conj_le hσ_pos.posSemidef (hK_psd i) hτ.posSemidef
    have hτ_re : τ.trace.re = 1 := by rw [hτ.trace, Complex.one_re]
    rw [hK_sum, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_one, trace_smul,
      trace_smul] at hbound
    simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, hσ_re, hτ_re, mul_one] at hbound
    change totalFidelity ρ τ ≤ f
    linarith

/-- Existence of a positive definite density matrix maximizing `totalFidelity ρ` when the ensemble
contains at least one positive definite state. -/
theorem exists_isMaxOn_totalFidelity_posDef {m : ℕ} (hm : 1 ≤ m)
    {ρ : Fin m → Matrix n n ℂ} (hρ : ∀ i, (ρ i).IsDensityMatrix)
    (hρ_pos : ∃ i₀ : Fin m, (ρ i₀).PosDef) :
    ∃ σ : Matrix n n ℂ,
      σ.IsDensityMatrix ∧ σ.PosDef ∧
        IsMaxOn (totalFidelity ρ) {τ : Matrix n n ℂ | τ.IsDensityMatrix} σ := by
  rcases hρ_pos with ⟨i₀, hi₀⟩
  obtain ⟨S, hS_pos, hS_fp⟩ := TauCeti.exists_posDef_eq_sum_smul_sqrt_sqrt_mul_mul_sqrt
    (fun _ : Fin m ↦ (1 : NNReal)) (fun i ↦ (hρ i).posSemidef) (j₀ := i₀) one_ne_zero hi₀
  have hS_ne : S ≠ 0 := fun h0 ↦ by
    have : Nonempty n := by
      by_contra hempty
      rw [not_nonempty_iff] at hempty
      have htr1 := (hρ i₀).trace
      simp [Matrix.trace] at htr1
    have hdet := hS_pos.det_pos
    simp [h0] at hdet
  set c : ℝ := S.trace.re
  have hc_pos : 0 < c := hS_pos.posSemidef.re_trace_pos_of_ne_zero hS_ne
  set σ : Matrix n n ℂ := c⁻¹ • S
  have hσ_pos : σ.PosDef := hS_pos.smul (inv_pos.mpr hc_pos)
  have hσ_dens : σ.IsDensityMatrix := by
    have hconj : star S.trace = S.trace := by rw [← trace_conjTranspose, hS_pos.isHermitian.eq]
    have hStr : S.trace = (c : ℂ) := Complex.ext rfl (by simp [Complex.conj_eq_iff_im.mp hconj])
    refine Matrix.isDensityMatrix_iff.mpr ⟨hσ_pos.posSemidef, ?_⟩
    rw [trace_smul, hStr, Complex.real_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hc_pos.ne',
      Complex.ofReal_one]
  have hsum_σ : ∑ i : Fin m, CFC.sqrt (CFC.sqrt σ * ρ i * CFC.sqrt σ) = Real.sqrt c • σ := by
    have hterm : ∀ i : Fin m, CFC.sqrt (CFC.sqrt σ * ρ i * CFC.sqrt σ) =
        (Real.sqrt c)⁻¹ • CFC.sqrt (CFC.sqrt S * ρ i * CFC.sqrt S) := fun i ↦ by
      have hp : (CFC.sqrt S * ρ i * CFC.sqrt S).PosSemidef := by
        simpa [(isHermitian_sqrt S).eq] using
          (hρ i).posSemidef.conjTranspose_mul_mul_same (CFC.sqrt S)
      have hσ_sqrt : CFC.sqrt σ = (Real.sqrt c)⁻¹ • CFC.sqrt S := by
        rw [← Real.sqrt_inv, ← sqrt_smul_of_nonneg (inv_nonneg.mpr hc_pos.le) hS_pos.posSemidef]
      have hprod : CFC.sqrt σ * ρ i * CFC.sqrt σ = c⁻¹ • (CFC.sqrt S * ρ i * CFC.sqrt S) := by
        rw [hσ_sqrt, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
          ← mul_inv, Real.mul_self_sqrt hc_pos.le]
      rw [hprod, sqrt_smul_of_nonneg (inv_nonneg.mpr hc_pos.le) hp, Real.sqrt_inv]
    simp_rw [hterm, ← Finset.smul_sum]
    have hS_fp' : S = ∑ i : Fin m, CFC.sqrt (CFC.sqrt S * ρ i * CFC.sqrt S) := by
      simpa using hS_fp
    rw [← hS_fp', show S = c • σ by rw [smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul],
      smul_smul]
    congr 1
    have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc_pos
    calc (Real.sqrt c)⁻¹ * c
        = (Real.sqrt c)⁻¹ * (Real.sqrt c * Real.sqrt c) := by
          congr 1; exact (Real.mul_self_sqrt hc_pos.le).symm
      _ = Real.sqrt c := by rw [← mul_assoc, inv_mul_cancel₀ hsc.ne', one_mul]
  have hf_eq : totalFidelity ρ σ = Real.sqrt c := by
    have htr := congrArg (fun X ↦ X.trace.re) hsum_σ
    rw [trace_sum, Complex.re_sum, trace_smul, hσ_dens.trace] at htr
    simp only [Complex.real_smul, mul_one, Complex.ofReal_re] at htr
    rw [totalFidelity_def]
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans htr
    rw [uhlmannFidelity_symm (hρ i).posSemidef hσ_pos.posSemidef, uhlmannFidelity_def]
  refine ⟨σ, hσ_dens, hσ_pos,
    (isMaxOn_totalFidelity_iff_fixedPoint hm hρ hσ_dens hσ_pos).mpr ?_⟩
  rw [hsum_σ, hf_eq, inv_smul_smul₀ (Real.sqrt_pos.mpr hc_pos).ne']

private lemma eq_of_totalFidelity_ge_of_fixedPoint {m : ℕ} (hm : 1 ≤ m)
    {ρ : Fin m → Matrix n n ℂ} {σ τ : Matrix n n ℂ}
    (hρ : ∀ i, (ρ i).IsDensityMatrix) {i₀ : Fin m} (hi₀ : (ρ i₀).PosDef)
    (hσ_dens : σ.IsDensityMatrix) (hσ_pos : σ.PosDef)
    (hfp : σ = (totalFidelity ρ σ)⁻¹ • ∑ i : Fin m, CFC.sqrt (CFC.sqrt σ * ρ i * CFC.sqrt σ))
    (hτ : τ.IsDensityMatrix) (hge : totalFidelity ρ σ ≤ totalFidelity ρ τ) :
    τ = σ := by
  set f : ℝ := totalFidelity ρ σ
  have hf_pos : 0 < f := totalFidelity_pos_of_posDef hm hρ hσ_pos
  let _ : Invertible (CFC.sqrt σ) := (isUnit_sqrt_of_posDef hσ_pos).invertible
  set K : Fin m → Matrix n n ℂ := fun i ↦ TauCeti.geometricMean σ⁻¹ (ρ i)
  have hK_eq : ∀ i, K i =
      (CFC.sqrt σ)⁻¹ * CFC.sqrt (CFC.sqrt σ * ρ i * CFC.sqrt σ) * (CFC.sqrt σ)⁻¹ := fun i ↦ by
    dsimp only [K]
    rw [Matrix.nonsing_inv_eq_ringInverse, hσ_pos.geometricMean_ringInverse_eq_sqrt_mul_mul_sqrt]
  have hK_psd : ∀ i, (K i).PosSemidef := fun i ↦ by
    have heq : K i = ((CFC.sqrt σ)⁻¹)ᴴ * CFC.sqrt (CFC.sqrt σ * ρ i * CFC.sqrt σ) *
        (CFC.sqrt σ)⁻¹ := by rw [hK_eq i, (isHermitian_inv_sqrt σ).eq]
    exact heq ▸ (CFC.sqrt_nonneg _).posSemidef.conjTranspose_mul_mul_same (CFC.sqrt σ)⁻¹
  have hK_ric : ∀ i, K i * σ * K i = ρ i := fun i ↦ by
    dsimp only [K]
    rw [Matrix.nonsing_inv_eq_ringInverse]
    exact TauCeti.geometricMean_ringInverse_mul_mul_geometricMean_ringInverse
      hσ_pos.isStrictlyPositive (hρ i).posSemidef.nonneg
  have hM_eq : ∑ i : Fin m, CFC.sqrt (CFC.sqrt σ * ρ i * CFC.sqrt σ) = f • σ := by
    have h := congrArg (fun X ↦ f • X) hfp
    simpa [f, smul_smul, mul_inv_cancel₀ hf_pos.ne'] using h.symm
  have hK_sum : ∑ i : Fin m, K i = f • (1 : Matrix n n ℂ) := by
    have h1 : (CFC.sqrt σ)⁻¹ * σ * (CFC.sqrt σ)⁻¹ = 1 := by
      conv_lhs => arg 1; arg 2; rw [← CFC.sqrt_mul_sqrt_self σ hσ_pos.posSemidef.nonneg]
      rw [← Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.one_mul,
        Matrix.mul_inv_of_invertible]
    calc ∑ i : Fin m, K i
        = (CFC.sqrt σ)⁻¹ * (∑ i : Fin m, CFC.sqrt (CFC.sqrt σ * ρ i * CFC.sqrt σ)) *
            (CFC.sqrt σ)⁻¹ := by
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ hK_eq i
      _ = f • ((CFC.sqrt σ)⁻¹ * σ * (CFC.sqrt σ)⁻¹) := by
          rw [hM_eq, Matrix.mul_smul, Matrix.smul_mul]
      _ = f • 1 := by rw [h1]
  set d : Fin m → ℝ := fun i ↦ (σ * K i).trace.re + (τ * K i).trace.re -
    2 * uhlmannFidelity (ρ i) τ
  have hd_nn : ∀ i, 0 ≤ d i := fun i ↦ by
    dsimp only [d]; rw [← hK_ric i]
    linarith [two_mul_uhlmannFidelity_conj_le hσ_pos.posSemidef (hK_psd i) hτ.posSemidef]
  have hsum_d : ∑ i : Fin m, d i = 2 * f - 2 * totalFidelity ρ τ := by
    have hσK : ∑ i : Fin m, (σ * K i).trace.re = f := by
      have h1 : (σ * ∑ i : Fin m, K i).trace.re = f := by
        rw [hK_sum, Matrix.mul_smul, Matrix.mul_one, trace_smul, hσ_dens.trace,
          Complex.real_smul, mul_one, Complex.ofReal_re]
      rwa [Matrix.mul_sum, trace_sum, Complex.re_sum] at h1
    have hτK : ∑ i : Fin m, (τ * K i).trace.re = f := by
      have h1 : (τ * ∑ i : Fin m, K i).trace.re = f := by
        rw [hK_sum, Matrix.mul_smul, Matrix.mul_one, trace_smul, hτ.trace,
          Complex.real_smul, mul_one, Complex.ofReal_re]
      rwa [Matrix.mul_sum, trace_sum, Complex.re_sum] at h1
    dsimp only [d]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← totalFidelity_def,
      hσK, hτK]; ring
  have hsum0 : ∑ i : Fin m, d i = 0 :=
    le_antisymm (by linarith) (Finset.sum_nonneg fun i _ ↦ hd_nn i)
  have hd0 : d i₀ = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hd_nn i).mp hsum0 i₀ (Finset.mem_univ i₀)
  have hK₀_pd : (K i₀).PosDef := geometricMean_posDef hσ_pos.inv hi₀
  refine eq_of_two_mul_uhlmannFidelity_conj_eq hσ_pos hK₀_pd hτ.posSemidef ?_
  rw [hK_ric i₀]; dsimp only [d] at hd0; linarith

/-- Existence and uniqueness of the density matrix maximizing `totalFidelity ρ` when the ensemble
contains at least one positive definite state. -/
theorem existsUnique_isMaxOn_totalFidelity {m : ℕ} (hm : 1 ≤ m)
    {ρ : Fin m → Matrix n n ℂ} (hρ : ∀ i, (ρ i).IsDensityMatrix)
    (hρ_pos : ∃ i₀ : Fin m, (ρ i₀).PosDef) :
    ∃! σ : Matrix n n ℂ,
      σ.IsDensityMatrix ∧ IsMaxOn (totalFidelity ρ) {τ : Matrix n n ℂ | τ.IsDensityMatrix} σ := by
  obtain ⟨σ, hσ_dens, hσ_pos, hσ_max⟩ := exists_isMaxOn_totalFidelity_posDef hm hρ hρ_pos
  rcases hρ_pos with ⟨i₀, hi₀⟩
  have hfp := (isMaxOn_totalFidelity_iff_fixedPoint hm hρ hσ_dens hσ_pos).mp hσ_max
  refine ⟨σ, ⟨hσ_dens, hσ_max⟩, ?_⟩
  rintro τ ⟨hτ_dens, hτ_max⟩
  exact eq_of_totalFidelity_ge_of_fixedPoint hm hρ hi₀ hσ_dens hσ_pos hfp hτ_dens
    (hτ_max hσ_dens)

/-- Existence and uniqueness of the positive definite density-matrix solution to the normalized
fixed-point equation $\sigma = f(\sigma)^{-1} \sum_i \sqrt{\sigma^{1/2} \rho_i \sigma^{1/2}}$. -/
theorem existsUnique_posDef_totalFidelity_fixedPoint {m : ℕ} (hm : 1 ≤ m)
    {ρ : Fin m → Matrix n n ℂ} (hρ : ∀ i, (ρ i).IsDensityMatrix)
    (hρ_pos : ∃ i₀ : Fin m, (ρ i₀).PosDef) :
    ∃! σ : Matrix n n ℂ, σ.IsDensityMatrix ∧ σ.PosDef ∧
      σ = (totalFidelity ρ σ)⁻¹ • ∑ i : Fin m, CFC.sqrt (CFC.sqrt σ * ρ i * CFC.sqrt σ) := by
  obtain ⟨σ, hσ_dens, hσ_pos, hσ_max⟩ := exists_isMaxOn_totalFidelity_posDef hm hρ hρ_pos
  rcases hρ_pos with ⟨i₀, hi₀⟩
  have hfp := (isMaxOn_totalFidelity_iff_fixedPoint hm hρ hσ_dens hσ_pos).mp hσ_max
  refine ⟨σ, ⟨hσ_dens, hσ_pos, hfp⟩, ?_⟩
  rintro τ ⟨hτ_dens, hτ_pos, hτ_fp⟩
  have hτ_max := (isMaxOn_totalFidelity_iff_fixedPoint hm hρ hτ_dens hτ_pos).mpr hτ_fp
  exact eq_of_totalFidelity_ge_of_fixedPoint hm hρ hi₀ hσ_dens hσ_pos hfp hτ_dens
    (hτ_max hσ_dens)

/-- Squared optimal total fidelity equals the double sum of pairwise generalized fidelities at the
maximizer $\sigma$: $f(\sigma)^2 = \sum_{i, j} \mathrm{F}_\sigma(\rho_i, \rho_j)$. -/
theorem totalFidelity_sq_eq_sum_generalizedFidelity {m : ℕ} (hm : 1 ≤ m)
    {ρ : Fin m → Matrix n n ℂ} {σ : Matrix n n ℂ}
    (hρ : ∀ i, (ρ i).IsDensityMatrix) (hσ_dens : σ.IsDensityMatrix) (hσ_pos : σ.PosDef)
    (hmax : IsMaxOn (totalFidelity ρ) {τ : Matrix n n ℂ | τ.IsDensityMatrix} σ) :
    ((totalFidelity ρ σ) ^ 2 : ℂ) =
      ∑ i : Fin m, ∑ j : Fin m, generalizedFidelity σ (ρ i) (ρ j) := by
  have hfp := (isMaxOn_totalFidelity_iff_fixedPoint hm hρ hσ_dens hσ_pos).mp hmax
  have hf_pos : 0 < totalFidelity ρ σ := totalFidelity_pos_of_posDef hm hρ hσ_pos
  set S : Fin m → Matrix n n ℂ := fun i ↦ CFC.sqrt (CFC.sqrt σ * ρ i * CFC.sqrt σ)
  have hsum_eq : ∑ i : Fin m, S i = totalFidelity ρ σ • σ := by
    have h := congrArg (fun X ↦ totalFidelity ρ σ • X) hfp
    simpa [S, smul_smul, mul_inv_cancel₀ hf_pos.ne'] using h.symm
  have hσ_mul_inv : σ * σ⁻¹ = 1 :=
    Matrix.mul_nonsing_inv σ ((Matrix.isUnit_iff_isUnit_det σ).mp hσ_pos.isUnit)
  calc ((totalFidelity ρ σ) ^ 2 : ℂ)
      = ((totalFidelity ρ σ * totalFidelity ρ σ : ℝ) : ℂ) * σ.trace := by
          rw [hσ_dens.trace, mul_one, sq, Complex.ofReal_mul]
    _ = ((totalFidelity ρ σ • σ) * σ⁻¹ * (totalFidelity ρ σ • σ)).trace := by
          rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hσ_mul_inv,
            Matrix.one_mul, trace_smul, Complex.real_smul]
    _ = ((∑ i : Fin m, S i) * σ⁻¹ * (∑ j : Fin m, S j)).trace := by rw [hsum_eq]
    _ = ∑ i : Fin m, ∑ j : Fin m, generalizedFidelity σ (ρ i) (ρ j) := by
          rw [Finset.sum_mul, Finset.sum_mul, trace_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, trace_sum]
          simp_rw [generalizedFidelity_def, S]

/-- Relation $\mathrm{F}_\sigma(\rho_1, \dots, \rho_m) = \frac{f(\sigma)^2 - m}{m^2 - m}$ between
the generalized multivariate fidelity at the total-fidelity maximizer $\sigma$ and the optimal
total fidelity $f(\sigma)$ for $m \ge 2$. -/
theorem generalizedMultivariateFidelity_eq_of_isMaxOn {m : ℕ} (hm : 2 ≤ m)
    {ρ : Fin m → Matrix n n ℂ} {σ : Matrix n n ℂ}
    (hρ : ∀ i, (ρ i).IsDensityMatrix) (hσ_dens : σ.IsDensityMatrix) (hσ_pos : σ.PosDef)
    (hmax : IsMaxOn (totalFidelity ρ) {τ : Matrix n n ℂ | τ.IsDensityMatrix} σ) :
    generalizedMultivariateFidelity σ ρ =
      (((totalFidelity ρ σ) ^ 2 - (m : ℝ)) / ((m : ℝ) ^ 2 - (m : ℝ)) : ℂ) := by
  have hm1 : 1 ≤ m := by omega
  have hsq := totalFidelity_sq_eq_sum_generalizedFidelity hm1 hρ hσ_dens hσ_pos hmax
  have hsplit : ∑ i : Fin m, ∑ j : Fin m, generalizedFidelity σ (ρ i) (ρ j) =
      (m : ℂ) + ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, generalizedFidelity σ (ρ i) (ρ j) := by
    have hdiag : ∑ i : Fin m, generalizedFidelity σ (ρ i) (ρ i) = (m : ℂ) := by
      simp [generalizedFidelity_self_of_isDensityMatrix hσ_pos (hρ _)]
    rw [← hdiag, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hdenom_eq : (m : ℂ) * ((m : ℂ) - 1) = (((m : ℝ) ^ 2 - (m : ℝ) : ℝ) : ℂ) := by
    push_cast; ring
  rw [generalizedMultivariateFidelity_def]
  have hoff : ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, generalizedFidelity σ (ρ i) (ρ j) =
      (((totalFidelity ρ σ) ^ 2 - (m : ℝ) : ℝ) : ℂ) := by
    push_cast
    linear_combination (hsq.trans hsplit).symm
  rw [hoff, hdenom_eq, inv_mul_eq_div]
  push_cast
  rfl

end BarycentersAndMultivariateCont

end Papers.arxiv_2410_04937
