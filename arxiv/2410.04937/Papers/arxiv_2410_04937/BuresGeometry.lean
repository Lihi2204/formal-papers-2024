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
public import TauCeti.Geometry.Manifold.Instances.PositiveDefiniteMatrix

import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog

/-!
# Riemannian Geometry on Positive Definite Matrices and Generalized Bures Distance

This module formalizes the Riemannian-geometric preliminaries on positive definite complex
matrices (Euclidean, Bures-Wasserstein, and Affine-invariant metrics, tangent pairings,
exponential/logarithmic maps, geodesics, and squared distances) together with the tangent-space
linearization theorem, Frobenius-norm representations, metric axioms, and `MetricSpace` structure
for the generalized Bures(-Wasserstein) distance, under standard Lean axioms on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

- **Manifold cone & tangent metrics**: `mem_posDefOpens_iff`, `eucInner_conjSymm`,
  `bwInner_conjSymm`, `aiInner_conjSymm`, `eucNormSq_nonneg`, `eucNormSq_eq_zero_iff`,
  `bwNormSq_nonneg`, `bwNormSq_eq_zero_iff`, `aiNormSq_nonneg`, `aiNormSq_eq_zero_iff`,
  `bwNormSq_sub`.
- **Geodesics, Exp/Log inverses & log-norm distances**: `eucGeodesic_zero`, `eucGeodesic_one`,
  `bwGeodesic_zero`, `bwGeodesic_one`, `aiGeodesic_zero`, `aiGeodesic_one`,
  `aiGeodesic_eq_sqrt_rpow_symmDiv`, `eucExp_eucLog`, `eucLog_eucExp`, `eucLog_self`,
  `bwLog_self`, `bwLog_isHermitian`, `bwExp_bwLog`, `bwLog_bwExp`, `aiExp_posDef`, `aiLog_self`,
  `aiLog_isHermitian`, `aiExp_aiLog`, `aiLog_aiExp`, `eucDistSq_eq_eucNormSq_eucLog`,
  `buresDistSq_eq_bwNormSq_bwLog`, `uhlmannFidelity_comm`, `buresDist_eq_sqrt_bwNormSq_bwLog`,
  `buresDist_eq_sqrt_bwNormSq_bwLog_symm`, `bwNormSq_bwLog_self_sub`,
  `aiDistSq_eq_aiNormSq_aiLog`, `aiDistSq_symm`, `aiDistSq_eq_aiNormSq_aiLog_left`.
- **Tangent-space linearization & Frobenius forms**: `bwInner_bwLog`,
  `generalizedBuresDistSq_eq_bwNormSq_sub_of_posSemidef`,
  `generalizedBuresDistSq_eq_bwNormSq_sub`, `generalizedBuresDistSq_eq_frobenius_norm_sq`,
  `generalizedBuresDistSq_eq_frobenius_norm_sq_right`, `buresDistSq_eq_frobenius_norm_sq`,
  `buresDistSq_le_frobenius_norm_sq`, `isMinOn_buresDistSq_unitaryGroup`,
  `hellingerDistSq_eq_frobenius_norm_sq`.
- **Metric axioms & `MetricSpace` structure**: `generalizedBuresDist_eq_frobenius_norm`,
  `generalizedBuresDistSq_symm`, `generalizedBuresDist_symm`, `generalizedBuresDistSq_nonneg`,
  `generalizedBuresDist_nonneg`, `generalizedBuresDistSq_self`, `generalizedBuresDist_self`,
  `generalizedBuresDistSq_eq_zero_iff`, `generalizedBuresDist_eq_zero_iff`,
  `generalizedBuresDist_triangle`, `generalizedBuresMetricSpace`,
  `generalizedBuresMetricSpace_dist`.

## Source correspondence

- `main.tex`, Section 1, Equations 5–6 (`main.tex:203-209`).
- Section 2, Table 2, Equations 10–17
  (`main.tex:287-391`), and Section 4 geodesic endpoint convention (`main.tex:691`).
- Section 3.2, Equations 31–36 (`main.tex:483-520`), Theorem 3.3 (`\label{Thm:GBDTangentSpace}`,
  `main.tex:525-571`), Proposition 3.4 (`\label{Thm:GBRAlternativeForm}`, `main.tex:588-606`),
  Remark (`main.tex:608-611`), and Theorem 3.5 (`main.tex:621-676`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_04937

open Matrix
open scoped BigOperators ComplexConjugate MatrixOrder ComplexOrder

/-! ### 1. Open Submanifold Connection and Euclidean Linear Identities -/

section ManifoldAndEuclideanLinear

/-- Membership in `Matrix.posDefOpens n ℂ` is equivalent to positive definiteness. -/
theorem mem_posDefOpens_iff {n : Type*} [Finite n] (A : selfAdjoint (Matrix n n ℂ)) :
    A ∈ Matrix.posDefOpens n ℂ ↔ (A : Matrix n n ℂ).PosDef := by exact Matrix.mem_posDefOpens A

variable {n : Type*}

/-- At $t = 0$, the Euclidean geodesic $\gamma_{PQ}^{\mathrm{Euc}}(t)$ starts at $P$. -/
theorem eucGeodesic_zero (P Q : Matrix n n ℂ) : eucGeodesic P Q 0 = P := by simp

/-- At $t = 1$, the Euclidean geodesic $\gamma_{PQ}^{\mathrm{Euc}}(t)$ reaches $Q$. -/
theorem eucGeodesic_one (P Q : Matrix n n ℂ) : eucGeodesic P Q 1 = Q := by simp

/-- The Euclidean exponential map is a left inverse to the Euclidean logarithmic map. -/
theorem eucExp_eucLog (P Q : Matrix n n ℂ) : eucExp P (eucLog P Q) = Q := by simp

/-- The Euclidean logarithmic map is a left inverse to the Euclidean exponential map. -/
theorem eucLog_eucExp (P V : Matrix n n ℂ) : eucLog P (eucExp P V) = V := by simp

/-- The Euclidean logarithmic map at the base point vanishes. -/
theorem eucLog_self (P : Matrix n n ℂ) : eucLog P P = 0 := by simp

end ManifoldAndEuclideanLinear

/-! ### 2. Euclidean and Bures-Wasserstein Tangent Inner Products -/

section TangentMetricsFintype

open scoped InnerProductSpace Matrix.Norms.Frobenius

variable {n : Type*} [Fintype n]

private lemma frobenius_norm_sq_eq_re_trace (M : Matrix n n ℂ) :
    ‖M‖ ^ 2 = (Mᴴ * M).trace.re := by
  have h : ((‖M‖ ^ 2 : ℝ) : ℂ) = (Mᴴ * M).trace := by
    rw [← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, inner_self_eq_norm_sq_to_K,
      Complex.ofReal_pow]; rfl
  exact (Complex.ofReal_re (‖M‖ ^ 2)).symm.trans (congrArg Complex.re h)

private lemma eucNormSq_eq_frobenius_norm_sq (P : Matrix n n ℂ) {U : Matrix n n ℂ}
    (hU : U.IsHermitian) : eucNormSq P U = ‖U‖ ^ 2 := by
  rw [eucNormSq_def, eucInner_def, frobenius_norm_sq_eq_re_trace, hU.eq]

/-- Conjugate symmetry of the Euclidean tangent inner product on Hermitian tangent vectors. -/
theorem eucInner_conjSymm (P : Matrix n n ℂ) {U V : Matrix n n ℂ}
    (hU : U.IsHermitian) (hV : V.IsHermitian) : eucInner P U V = star (eucInner P V U) := by
  rw [eucInner_def, eucInner_def, ← Matrix.trace_conjTranspose, conjTranspose_mul, hU.eq, hV.eq]

/-- Conjugate symmetry of the Bures-Wasserstein tangent inner product on Hermitian vectors. -/
theorem bwInner_conjSymm {P U V : Matrix n n ℂ} (hP : P.PosDef)
    (hU : U.IsHermitian) (hV : V.IsHermitian) : bwInner P U V = star (bwInner P V U) := by
  have hLU := hP.isHermitian_lyapunovSolve_of_isHermitian hU
  have hLV := hP.isHermitian_lyapunovSolve_of_isHermitian hV
  rw [bwInner_def, bwInner_def, ← Matrix.trace_conjTranspose, conjTranspose_mul,
    conjTranspose_mul, hLU.eq, hP.isHermitian.eq, hLV.eq, Matrix.mul_assoc]

/-- Nonnegativity of the squared Euclidean tangent norm on Hermitian tangent vectors. -/
theorem eucNormSq_nonneg (P : Matrix n n ℂ) {U : Matrix n n ℂ} (hU : U.IsHermitian) :
    0 ≤ eucNormSq P U := by
  rw [eucNormSq_eq_frobenius_norm_sq P hU]; exact sq_nonneg ‖U‖

/-- Strict definiteness of the squared Euclidean tangent norm on Hermitian tangent vectors. -/
theorem eucNormSq_eq_zero_iff (P : Matrix n n ℂ) {U : Matrix n n ℂ} (hU : U.IsHermitian) :
    eucNormSq P U = 0 ↔ U = 0 := by
  rw [eucNormSq_eq_frobenius_norm_sq P hU, sq_eq_zero_iff, norm_eq_zero]

/-- Nonnegativity of the squared Bures-Wasserstein tangent norm on Hermitian tangent vectors. -/
theorem bwNormSq_nonneg {P U : Matrix n n ℂ} (hP : P.PosDef) (hU : U.IsHermitian) :
    0 ≤ bwNormSq P U := by
  have hLU := hP.isHermitian_lyapunovSolve_of_isHermitian hU
  have hpsd := hP.posSemidef.conjTranspose_mul_mul_same (Matrix.lyapunovSolve P U)
  rw [hLU.eq] at hpsd
  rw [bwNormSq_def, bwInner_def]; exact (RCLike.nonneg_iff.mp hpsd.trace_nonneg).1

/-- Strict definiteness of the squared Bures-Wasserstein tangent norm on Hermitian vectors. -/
theorem bwNormSq_eq_zero_iff {P U : Matrix n n ℂ} (hP : P.PosDef) (hU : U.IsHermitian) :
    bwNormSq P U = 0 ↔ U = 0 := by
  classical
  have hLU := hP.isHermitian_lyapunovSolve_of_isHermitian hU
  have hSP := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian
  let _ : Invertible (CFC.sqrt P) := (hP.isStrictlyPositive.isUnit_cfcSqrt P).invertible
  have hmul : (CFC.sqrt P * Matrix.lyapunovSolve P U)ᴴ * (CFC.sqrt P * Matrix.lyapunovSolve P U) =
      Matrix.lyapunovSolve P U * P * Matrix.lyapunovSolve P U := by
    rw [conjTranspose_mul, hLU.eq, hSP.eq, Matrix.mul_assoc,
      ← Matrix.mul_assoc (CFC.sqrt P) (CFC.sqrt P),
      CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg, ← Matrix.mul_assoc]
  rw [bwNormSq_def, bwInner_def, ← hmul, ← frobenius_norm_sq_eq_re_trace, sq_eq_zero_iff,
    norm_eq_zero]
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by simp [h0]⟩
  have hL0 : Matrix.lyapunovSolve P U = 0 := by
    rw [← Matrix.one_mul (Matrix.lyapunovSolve P U), ← Matrix.inv_mul_of_invertible (CFC.sqrt P),
      Matrix.mul_assoc, h0, Matrix.mul_zero]
  have hmap := hP.lyapunovMap_lyapunovSolve U
  rw [hL0, map_zero] at hmap; exact hmap.symm

/-- Polarization expansion of `bwNormSq R (X - Y)` on Hermitian tangent vectors. -/
theorem bwNormSq_sub {R X Y : Matrix n n ℂ} (hR : R.PosDef)
    (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    bwNormSq R (X - Y) = bwNormSq R X + bwNormSq R Y - 2 * (bwInner R X Y).re := by
  have hLsub : Matrix.lyapunovSolve R (X - Y) =
      Matrix.lyapunovSolve R X - Matrix.lyapunovSolve R Y := by
    rw [sub_eq_add_neg, Matrix.lyapunovSolve_add_right, Matrix.lyapunovSolve_neg_right,
      ← sub_eq_add_neg]
  have hring : (Matrix.lyapunovSolve R X - Matrix.lyapunovSolve R Y) * R *
      (Matrix.lyapunovSolve R X - Matrix.lyapunovSolve R Y) =
      Matrix.lyapunovSolve R X * R * Matrix.lyapunovSolve R X +
        Matrix.lyapunovSolve R Y * R * Matrix.lyapunovSolve R Y -
        Matrix.lyapunovSolve R X * R * Matrix.lyapunovSolve R Y -
        Matrix.lyapunovSolve R Y * R * Matrix.lyapunovSolve R X := by noncomm_ring
  have hsymm : (bwInner R Y X).re = (bwInner R X Y).re := by
    rw [bwInner_conjSymm hR hY hX, Complex.star_def, Complex.conj_re]
  rw [bwNormSq_def, bwInner_def, hLsub, hring, Matrix.trace_sub, Matrix.trace_sub,
    Matrix.trace_add]
  simp only [Complex.sub_re, Complex.add_re, ← bwInner_def, ← bwNormSq_def, hsymm]; ring

/-- Squared Euclidean distance equals the squared Euclidean norm of `eucLog P Q`. -/
theorem eucDistSq_eq_eucNormSq_eucLog {P Q : Matrix n n ℂ}
    (hP : P.IsHermitian) (hQ : Q.IsHermitian) : eucDistSq P Q = eucNormSq P (eucLog P Q) := by
  rw [eucDistSq_def, eucLog_def, eucNormSq_eq_frobenius_norm_sq P (hQ.sub hP), norm_sub_rev]

end TangentMetricsFintype

/-! ### 3. Affine-Invariant & Bures-Wasserstein Maps, Geodesics, and Log-Norm Distances -/

section RiemannianCone

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma isUnit_sqrt_of_posDef {S : Matrix n n ℂ} (hS : S.PosDef) : IsUnit (CFC.sqrt S) :=
  hS.isStrictlyPositive.isUnit_cfcSqrt S

private lemma isHermitian_inv_sqrt (S : Matrix n n ℂ) : ((CFC.sqrt S)⁻¹).IsHermitian := by
  have hS := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian
  rw [IsHermitian, Matrix.conjTranspose_nonsing_inv, hS.eq]

private lemma inv_eq_inv_sqrt_mul_inv_sqrt {S : Matrix n n ℂ} (hS : S.PosDef) :
    S⁻¹ = (CFC.sqrt S)⁻¹ * (CFC.sqrt S)⁻¹ := by
  conv_lhs => rw [← CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg, Matrix.mul_inv_rev]

private lemma isHermitian_symmDiv {U P : Matrix n n ℂ} (hU : U.IsHermitian) :
    (symmDiv U P).IsHermitian := by
  simpa only [symmDiv_def, (isHermitian_inv_sqrt P).eq] using
    Matrix.isHermitian_conjTranspose_mul_mul (CFC.sqrt P)⁻¹ hU

private lemma posDef_symmDiv {Q P : Matrix n n ℂ} (hP : P.PosDef) (hQ : Q.PosDef) :
    (symmDiv Q P).PosDef := by
  let _ : Invertible (CFC.sqrt P) := (isUnit_sqrt_of_posDef hP).invertible
  have hinv : IsUnit (CFC.sqrt P)⁻¹ :=
    IsUnit.of_mul_eq_one _ (Matrix.inv_mul_of_invertible (CFC.sqrt P))
  have heq : symmDiv Q P = ((CFC.sqrt P)⁻¹)ᴴ * Q * (CFC.sqrt P)⁻¹ := by
    rw [symmDiv_def, (isHermitian_inv_sqrt P).eq]
  exact heq ▸ hQ.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hinv)

private lemma sqrt_mul_symmDiv_mul_sqrt {P : Matrix n n ℂ} (hP : P.PosDef) (X : Matrix n n ℂ) :
    CFC.sqrt P * symmDiv X P * CFC.sqrt P = X := by
  let _ : Invertible (CFC.sqrt P) := (isUnit_sqrt_of_posDef hP).invertible
  rw [symmDiv_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_inv_of_invertible,
    Matrix.one_mul, Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.mul_one]

private lemma symmDiv_sqrt_mul_mul_sqrt {P : Matrix n n ℂ} (hP : P.PosDef) (X : Matrix n n ℂ) :
    symmDiv (CFC.sqrt P * X * CFC.sqrt P) P = X := by
  let _ : Invertible (CFC.sqrt P) := (isUnit_sqrt_of_posDef hP).invertible
  rw [symmDiv_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.inv_mul_of_invertible,
    Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.mul_one]

private lemma aiInner_eq_trace_symmDiv {P : Matrix n n ℂ} (hP : P.PosDef)
    (U V : Matrix n n ℂ) : aiInner P U V = (symmDiv U P * symmDiv V P).trace := by
  rw [aiInner_def, inv_eq_inv_sqrt_mul_inv_sqrt hP, symmDiv_def, symmDiv_def]
  simp only [Matrix.mul_assoc]; rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]

open scoped Matrix.Norms.Frobenius in
private lemma aiNormSq_eq_frobenius_norm_sq {P U : Matrix n n ℂ} (hP : P.PosDef)
    (hU : U.IsHermitian) : aiNormSq P U = ‖symmDiv U P‖ ^ 2 := by
  rw [aiNormSq_def, aiInner_eq_trace_symmDiv hP, frobenius_norm_sq_eq_re_trace,
    (isHermitian_symmDiv hU).eq]

private lemma polarFactor_conj_mul_self {M : Matrix n n ℂ} (hM : IsUnit M) :
    polarFactor M * (Mᴴ * M) * (polarFactor M)ᴴ = M * Mᴴ := by
  have hpol := polarFactor_mul_sqrt_conjTranspose_mul hM
  have hSM := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Mᴴ * M))).isHermitian
  have hpol_adj : CFC.sqrt (Mᴴ * M) * (polarFactor M)ᴴ = Mᴴ := by
    simpa [conjTranspose_mul, hSM.eq] using congrArg conjTranspose hpol
  have hsq := CFC.sqrt_mul_sqrt_self _ (Matrix.posSemidef_conjTranspose_mul_self M).nonneg
  calc polarFactor M * (Mᴴ * M) * (polarFactor M)ᴴ
    _ = (polarFactor M * CFC.sqrt (Mᴴ * M)) * (CFC.sqrt (Mᴴ * M) * (polarFactor M)ᴴ) := by
      conv_lhs => arg 1; arg 2; rw [← hsq]
      simp only [Matrix.mul_assoc]
    _ = M * Mᴴ := by rw [hpol, hpol_adj]

/-- Conjugate symmetry of the Affine-invariant tangent inner product on Hermitian vectors. -/
theorem aiInner_conjSymm {P U V : Matrix n n ℂ} (hP : P.PosDef)
    (hU : U.IsHermitian) (hV : V.IsHermitian) : aiInner P U V = star (aiInner P V U) := by
  rw [aiInner_eq_trace_symmDiv hP, aiInner_eq_trace_symmDiv hP, ← Matrix.trace_conjTranspose,
    conjTranspose_mul, (isHermitian_symmDiv hU).eq, (isHermitian_symmDiv hV).eq]

/-- Nonnegativity of the squared Affine-invariant tangent norm on Hermitian tangent vectors. -/
theorem aiNormSq_nonneg {P U : Matrix n n ℂ} (hP : P.PosDef) (hU : U.IsHermitian) :
    0 ≤ aiNormSq P U := by
  open scoped Matrix.Norms.Frobenius in
  rw [aiNormSq_eq_frobenius_norm_sq hP hU]; exact sq_nonneg _

/-- Strict definiteness of the squared Affine-invariant tangent norm on Hermitian vectors. -/
theorem aiNormSq_eq_zero_iff {P U : Matrix n n ℂ} (hP : P.PosDef) (hU : U.IsHermitian) :
    aiNormSq P U = 0 ↔ U = 0 := by
  open scoped Matrix.Norms.Frobenius in
  rw [aiNormSq_eq_frobenius_norm_sq hP hU, sq_eq_zero_iff, norm_eq_zero]
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by simp [h0, symmDiv_def]⟩
  rw [← sqrt_mul_symmDiv_mul_sqrt hP U, h0, Matrix.mul_zero, Matrix.zero_mul]

/-- At $t = 0$, the Bures-Wasserstein geodesic $\gamma_{PQ}^{\mathrm{BW}}(t)$ starts at $P$. -/
@[simp, grind =]
theorem bwGeodesic_zero (P Q : Matrix n n ℂ) : bwGeodesic P Q 0 = P := by simp [bwGeodesic_def]

/-- At $t = 1$, the Bures-Wasserstein geodesic $\gamma_{PQ}^{\mathrm{BW}}(t)$ reaches $Q$. -/
@[simp, grind =]
theorem bwGeodesic_one {P Q : Matrix n n ℂ} (hP : P.PosDef) (hQ : Q.PosDef) :
    bwGeodesic P Q 1 = Q := by
  rw [bwGeodesic_def]
  simp only [sub_self, zero_smul, zero_add, one_smul, Matrix.nonsing_inv_eq_ringInverse]
  simpa only [Matrix.isHermitian_geometricMean.eq] using
    hP.mul_mul_conjTranspose_geometricMean hQ.posSemidef

/-- At $t = 0$, the Affine-invariant geodesic $\gamma_{PQ}^{\mathrm{AI}}(t)$ starts at $P$. -/
theorem aiGeodesic_zero {P Q : Matrix n n ℂ} (hP : P.PosDef) (hQ : Q.PosDef) :
    aiGeodesic P Q 0 = P := by
  rw [aiGeodesic_def]; exact hP.posSemidef.weightedGeometricMean_zero hQ.posSemidef

/-- At $t = 1$, the Affine-invariant geodesic $\gamma_{PQ}^{\mathrm{AI}}(t)$ reaches $Q$. -/
theorem aiGeodesic_one {P Q : Matrix n n ℂ} (hP : P.PosDef) (hQ : Q.PosDef) :
    aiGeodesic P Q 1 = Q := by
  rw [aiGeodesic_def]; exact hP.weightedGeometricMean_one hQ.posSemidef

/-- Table 2 symmetrized-division representation
$\gamma_{PQ}^{\mathrm{AI}}(t) = P^{1/2} (Q / P)^t P^{1/2}$ of the Affine-invariant geodesic. -/
theorem aiGeodesic_eq_sqrt_rpow_symmDiv {P Q : Matrix n n ℂ} (hP : P.PosDef) (t : ℝ) :
    aiGeodesic P Q t = CFC.sqrt P * (symmDiv Q P) ^ t * CFC.sqrt P := by
  have hPnh : P ^ (-(1 : ℝ) / 2) = (CFC.sqrt P)⁻¹ := by
    rw [CFC.sqrt_eq_rpow, Matrix.nonsing_inv_eq_ringInverse,
      CFC.inverse_rpow P ((1 : ℝ) / 2) hP.isStrictlyPositive, neg_div]
  rw [aiGeodesic_def, Matrix.weightedGeometricMean_def, ← CFC.sqrt_eq_rpow, hPnh, ← symmDiv_def]

/-- Global tangent-space domain of the Affine-invariant exponential map: for positive definite $P$
and every Hermitian tangent vector $V$, $\mathrm{Exp}_P^{\mathrm{AI}}[V]$ is positive definite. -/
theorem aiExp_posDef {P V : Matrix n n ℂ} (hP : P.PosDef) (hV : V.IsHermitian) :
    (aiExp P V).PosDef := by
  have hSP := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian
  have hexp : (NormedSpace.exp (symmDiv V P)).PosDef := (isHermitian_symmDiv hV).posDef_exp
  have heq : aiExp P V = (CFC.sqrt P)ᴴ * NormedSpace.exp (symmDiv V P) * CFC.sqrt P := by
    rw [aiExp_def, hSP.eq]
  exact heq ▸ hexp.conjTranspose_mul_mul_same
    (Matrix.mulVec_injective_of_isUnit (isUnit_sqrt_of_posDef hP))

/-- The Bures-Wasserstein logarithmic map at the base point vanishes. -/
@[simp, grind =]
theorem bwLog_self {P : Matrix n n ℂ} (hP : P.PosDef) : bwLog P P = 0 := by
  have hgm : TauCeti.geometricMean P⁻¹ P = 1 := by
    rw [Matrix.nonsing_inv_eq_ringInverse]
    exact (TauCeti.eq_geometricMean_ringInverse_of_mul_mul
      (by simp : (1 : Matrix n n ℂ) * P * 1 = P) hP.isStrictlyPositive zero_le_one).symm
  rw [bwLog_def, hgm, sub_self, map_zero]

/-- The Bures-Wasserstein logarithmic map at positive definite $P$ yields Hermitian matrices. -/
theorem bwLog_isHermitian {P Q : Matrix n n ℂ} (hP : P.PosDef) : (bwLog P Q).IsHermitian := by
  rw [bwLog_def]
  exact Matrix.lyapunovMap_isHermitian hP.isHermitian
    (Matrix.isHermitian_geometricMean.sub Matrix.isHermitian_one)

/-- Inverse law $\mathrm{Exp}_P^{\mathrm{BW}}[\mathrm{Log}_P^{\mathrm{BW}}[Q]] = Q$. -/
theorem bwExp_bwLog {P Q : Matrix n n ℂ} (hP : P.PosDef) (hQ : Q.PosSemidef) :
    bwExp P (bwLog P Q) = Q := by
  rw [bwExp_def, bwLog_def, hP.lyapunovSolve_lyapunovMap, add_sub_cancel,
    Matrix.nonsing_inv_eq_ringInverse]
  simpa only [Matrix.isHermitian_geometricMean.eq] using hP.mul_mul_conjTranspose_geometricMean hQ

/-- Inverse law $\mathrm{Log}_P^{\mathrm{BW}}[\mathrm{Exp}_P^{\mathrm{BW}}[V]] = V$. -/
theorem bwLog_bwExp {P V : Matrix n n ℂ} (hP : P.PosDef)
    (hV : (1 + Matrix.lyapunovSolve P V).PosSemidef) : bwLog P (bwExp P V) = V := by
  have hgm : TauCeti.geometricMean P⁻¹ (bwExp P V) = 1 + Matrix.lyapunovSolve P V := by
    rw [Matrix.nonsing_inv_eq_ringInverse]
    exact (TauCeti.eq_geometricMean_ringInverse_of_mul_mul
      (bwExp_def P V).symm hP.isStrictlyPositive hV.nonneg).symm
  rw [bwLog_def, hgm, add_sub_cancel_left, hP.lyapunovMap_lyapunovSolve]

/-- The Affine-invariant logarithmic map at the base point vanishes. -/
@[simp, grind =]
theorem aiLog_self {P : Matrix n n ℂ} (hP : P.PosDef) : aiLog P P = 0 := by
  have hPP : CFC.sqrt P * 1 * CFC.sqrt P = P := by
    rw [Matrix.mul_one, CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg]
  have hdiv : symmDiv P P = 1 :=
    (congrArg (fun X ↦ symmDiv X P) hPP.symm).trans (symmDiv_sqrt_mul_mul_sqrt hP 1)
  have hlog : cfc Real.log (1 : Matrix n n ℂ) = 0 := by simp
  rw [aiLog_def, hdiv, hlog, Matrix.mul_zero, Matrix.zero_mul]

/-- The Affine-invariant logarithmic map takes values in Hermitian tangent vectors. -/
theorem aiLog_isHermitian (P Q : Matrix n n ℂ) : (aiLog P Q).IsHermitian := by
  have hSP := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian
  have hlog := isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log (symmDiv Q P))
  rw [aiLog_def]
  simpa only [hSP.eq] using Matrix.isHermitian_conjTranspose_mul_mul (CFC.sqrt P) hlog

/-- Inverse law $\mathrm{Exp}_P^{\mathrm{AI}}[\mathrm{Log}_P^{\mathrm{AI}}[Q]] = Q$. -/
theorem aiExp_aiLog {P Q : Matrix n n ℂ} (hP : P.PosDef) (hQ : Q.PosDef) :
    aiExp P (aiLog P Q) = Q := by
  rw [aiExp_def, aiLog_def, symmDiv_sqrt_mul_mul_sqrt hP, (posDef_symmDiv hP hQ).exp_cfc_log,
    sqrt_mul_symmDiv_mul_sqrt hP]

/-- Inverse law $\mathrm{Log}_P^{\mathrm{AI}}[\mathrm{Exp}_P^{\mathrm{AI}}[V]] = V$. -/
theorem aiLog_aiExp {P V : Matrix n n ℂ} (hP : P.PosDef) (hV : V.IsHermitian) :
    aiLog P (aiExp P V) = V := by
  rw [aiLog_def, aiExp_def, symmDiv_sqrt_mul_mul_sqrt hP, (isHermitian_symmDiv hV).cfc_log_exp,
    sqrt_mul_symmDiv_mul_sqrt hP]

/-- Squared Bures-Wasserstein distance equals the squared tangent norm of `bwLog P Q`. -/
theorem buresDistSq_eq_bwNormSq_bwLog {P Q : Matrix n n ℂ} (hP : P.PosDef) (hQ : Q.PosSemidef) :
    buresDistSq P Q = bwNormSq P (bwLog P Q) := by
  rw [bwNormSq_def, bwInner_def, bwLog_def, hP.lyapunovSolve_lyapunovMap,
    Matrix.nonsing_inv_eq_ringInverse]
  set G := TauCeti.geometricMean (Ring.inverse P) Q
  have hneg : (G - 1) * P * (G - 1) = (1 - G) * P * (1 - G)ᴴ := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.isHermitian_geometricMean.eq]
    noncomm_ring
  rw [hneg, hP.trace_one_sub_geometricMean_ringInverse_mul_mul_conjTranspose hQ, buresDistSq_def,
    uhlmannFidelity_def]; simp [Matrix.trace_add]

/-- Symmetry of Uhlmann fidelity on positive definite matrices. -/
theorem uhlmannFidelity_comm {P Q : Matrix n n ℂ} (hP : P.PosDef) (hQ : Q.PosDef) :
    uhlmannFidelity P Q = uhlmannFidelity Q P := by
  have hSP := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian
  have hSQ := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q)).isHermitian
  set M := CFC.sqrt P * CFC.sqrt Q
  have hM : IsUnit M := (isUnit_sqrt_of_posDef hP).mul (isUnit_sqrt_of_posDef hQ)
  have hU_mem := polarFactor_mem_unitaryGroup hM
  have hU_star : (polarFactor M)ᴴ * polarFactor M = 1 := by
    simpa [star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hU_mem
  have hMM_l : M * Mᴴ = CFC.sqrt P * Q * CFC.sqrt P := by
    simp only [M, conjTranspose_mul, hSP.eq, hSQ.eq, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (CFC.sqrt Q), CFC.sqrt_mul_sqrt_self Q hQ.posSemidef.nonneg]
  have hMM_r : Mᴴ * M = CFC.sqrt Q * P * CFC.sqrt Q := by
    simp only [M, conjTranspose_mul, hSP.eq, hSQ.eq, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (CFC.sqrt P), CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg]
  have hsqrt : CFC.sqrt (M * Mᴴ) = polarFactor M * CFC.sqrt (Mᴴ * M) * (polarFactor M)ᴴ := by
    rw [← polarFactor_conj_mul_self hM, CFC.sqrt_eq_rpow, CFC.sqrt_eq_rpow,
      (Matrix.posSemidef_conjTranspose_mul_self M).rpow_unitary_conj hU_mem]
  rw [uhlmannFidelity_def, uhlmannFidelity_def, ← hMM_l, ← hMM_r, hsqrt,
    Matrix.trace_conj_of_conjTranspose_mul_self hU_star]

/-- Log-norm identity $\mathrm{b}^{\mathrm{U}}(P, Q) = \|\mathrm{Log}_P^{\mathrm{BW}}[Q]\|_P$. -/
theorem buresDist_eq_sqrt_bwNormSq_bwLog {P Q : Matrix n n ℂ} (hP : P.PosDef)
    (hQ : Q.PosSemidef) : buresDist P Q = Real.sqrt (bwNormSq P (bwLog P Q)) := by
  rw [buresDist_def, buresDistSq_eq_bwNormSq_bwLog hP hQ]

/-- Log-norm symmetry $\mathrm{b}^{\mathrm{U}}(P, Q) = \|\mathrm{Log}_Q^{\mathrm{BW}}[P]\|_Q$. -/
theorem buresDist_eq_sqrt_bwNormSq_bwLog_symm {P Q : Matrix n n ℂ} (hP : P.PosDef)
    (hQ : Q.PosDef) : buresDist P Q = Real.sqrt (bwNormSq Q (bwLog Q P)) := by
  have hcomm : buresDistSq P Q = buresDistSq Q P := by
    rw [buresDistSq_def, buresDistSq_def, add_comm P Q, uhlmannFidelity_comm hP hQ]
  rw [buresDist_def, hcomm, buresDistSq_eq_bwNormSq_bwLog hQ hP.posSemidef]

/-- Tangent-space difference form for the squared Bures-Wasserstein distance at base $P$. -/
theorem bwNormSq_bwLog_self_sub {P Q : Matrix n n ℂ} (hP : P.PosDef) (hQ : Q.PosSemidef) :
    bwNormSq P (bwLog P P - bwLog P Q) = buresDistSq P Q := by
  have hneg : ∀ X : Matrix n n ℂ, (-X) * P * (-X) = X * P * X := fun _ ↦ by noncomm_ring
  rw [bwLog_self hP, zero_sub, bwNormSq_def, bwInner_def, Matrix.lyapunovSolve_neg_right,
    hneg, ← bwInner_def, ← bwNormSq_def, buresDistSq_eq_bwNormSq_bwLog hP hQ]

open scoped Matrix.Norms.L2Operator in
private lemma cfc_log_inv_of_posDef {A : Matrix n n ℂ} (hA : A.PosDef) :
    cfc Real.log A⁻¹ = -cfc Real.log A := by
  let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  have hdet := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hmul := Matrix.mul_nonsing_inv A hdet
  have hcomm : Commute A A⁻¹ := hmul.trans (Matrix.nonsing_inv_mul A hdet).symm
  have hsum : CFC.log A + CFC.log A⁻¹ = 0 := by
    rw [← CFC.log_mul_of_commute hcomm hA.isStrictlyPositive hA.inv.isStrictlyPositive, hmul,
      CFC.log_one]
  simpa only [CFC.log] using eq_neg_of_add_eq_zero_right hsum

/-- Squared Affine-invariant distance equals `aiNormSq Q (aiLog Q P)` at positive definite $Q$. -/
theorem aiDistSq_eq_aiNormSq_aiLog (P : Matrix n n ℂ) {Q : Matrix n n ℂ} (hQ : Q.PosDef) :
    aiDistSq P Q = aiNormSq Q (aiLog Q P) := by
  open scoped Matrix.Norms.Frobenius in
  rw [aiDistSq_def, aiNormSq_eq_frobenius_norm_sq hQ (aiLog_isHermitian Q P), aiLog_def,
    symmDiv_sqrt_mul_mul_sqrt hQ]

/-- Symmetry of the squared Affine-invariant distance on positive definite matrices. -/
theorem aiDistSq_symm {P Q : Matrix n n ℂ} (hP : P.PosDef) (hQ : Q.PosDef) :
    aiDistSq P Q = aiDistSq Q P := by
  open scoped Matrix.Norms.Frobenius in
  let _ : Invertible (CFC.sqrt Q) := (isUnit_sqrt_of_posDef hQ).invertible
  let _ : Invertible (CFC.sqrt P) := (isUnit_sqrt_of_posDef hP).invertible
  have hinvQ := IsUnit.of_mul_eq_one _ (Matrix.inv_mul_of_invertible (CFC.sqrt Q))
  set M := CFC.sqrt P * (CFC.sqrt Q)⁻¹
  have hM := (isUnit_sqrt_of_posDef hP).mul hinvQ
  set U := polarFactor M
  have hU_star_mul : Uᴴ * U = 1 := by
    simpa [U, star_eq_conjTranspose] using
      Unitary.star_mul_self_of_mem (polarFactor_mem_unitaryGroup hM)
  have hU_star_mem : Uᴴ ∈ Matrix.unitaryGroup n ℂ :=
    Matrix.mem_unitaryGroup_iff.mpr (by simpa [star_eq_conjTranspose] using hU_star_mul)
  have hSP := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian
  have hMM_r : Mᴴ * M = symmDiv P Q := by
    simp only [M, conjTranspose_mul, hSP.eq, (isHermitian_inv_sqrt Q).eq, Matrix.mul_assoc,
      symmDiv_def]
    rw [← Matrix.mul_assoc (CFC.sqrt P), CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg]
  have hMM_l : M * Mᴴ = (symmDiv Q P)⁻¹ := by
    have hm : M * Mᴴ = CFC.sqrt P * Q⁻¹ * CFC.sqrt P := by
      simp only [M, conjTranspose_mul, hSP.eq, (isHermitian_inv_sqrt Q).eq, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (CFC.sqrt Q)⁻¹, ← inv_eq_inv_sqrt_mul_inv_sqrt hQ]
    rw [hm]; symm; apply Matrix.inv_eq_right_inv
    have hQinv := Matrix.mul_nonsing_inv Q ((Matrix.isUnit_iff_isUnit_det Q).mp hQ.isUnit)
    rw [symmDiv_def]
    calc (CFC.sqrt P)⁻¹ * Q * (CFC.sqrt P)⁻¹ * (CFC.sqrt P * Q⁻¹ * CFC.sqrt P)
      _ = (CFC.sqrt P)⁻¹ * (Q * ((CFC.sqrt P)⁻¹ * CFC.sqrt P) * Q⁻¹) * CFC.sqrt P := by
        simp only [Matrix.mul_assoc]
      _ = 1 := by
        rw [Matrix.inv_mul_of_invertible, Matrix.mul_one, hQinv, Matrix.mul_one,
          Matrix.inv_mul_of_invertible]
  have hconj : U * symmDiv P Q * Uᴴ = (symmDiv Q P)⁻¹ := by
    rw [← hMM_r, ← hMM_l]; exact polarFactor_conj_mul_self hM
  have hlog : U * cfc Real.log (symmDiv P Q) * Uᴴ = -cfc Real.log (symmDiv Q P) := by
    rw [← Matrix.cfc_conj_of_conjTranspose_mul_self hU_star_mul Real.log_zero, hconj,
      cfc_log_inv_of_posDef (posDef_symmDiv hP hQ)]
  have hunit : ‖U * cfc Real.log (symmDiv P Q) * Uᴴ‖ ^ 2 = ‖cfc Real.log (symmDiv P Q)‖ ^ 2 := by
    simpa using Matrix.frobenius_norm_sq_conj_unitary Uᴴ (cfc Real.log (symmDiv P Q)) hU_star_mem
  rw [aiDistSq_def, aiDistSq_def, ← hunit, hlog, norm_neg]

/-- Squared Affine-invariant distance equals `aiNormSq P (aiLog P Q)` at base $P$. -/
theorem aiDistSq_eq_aiNormSq_aiLog_left {P Q : Matrix n n ℂ} (hP : P.PosDef) (hQ : Q.PosDef) :
    aiDistSq P Q = aiNormSq P (aiLog P Q) := by
  rw [aiDistSq_symm hP hQ, aiDistSq_eq_aiNormSq_aiLog Q hP]

end RiemannianCone

/-! ### 4. Tangent-Space Linearization for Generalized Bures Distance -/

section TangentLinearization

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Cross-term identity for `bwInner R (bwLog R P) (bwLog R Q)` at positive definite base $R$. -/
theorem bwInner_bwLog {R : Matrix n n ℂ} (hR : R.PosDef) (P Q : Matrix n n ℂ) :
    bwInner R (bwLog R P) (bwLog R Q) =
      generalizedFidelity R Q P - (uhlmannFidelity R P : ℂ) - (uhlmannFidelity R Q : ℂ) +
        R.trace := by
  rw [bwInner_def, bwLog_def, bwLog_def, hR.lyapunovSolve_lyapunovMap,
    hR.lyapunovSolve_lyapunovMap]
  set GP := TauCeti.geometricMean R⁻¹ P; set GQ := TauCeti.geometricMean R⁻¹ Q
  have hexp : (GP - 1) * R * (GQ - 1) = GP * R * GQ - GP * R - R * GQ + R := by noncomm_ring
  have hGP_tr : (GP * R).trace = (uhlmannFidelity R P : ℂ) := by
    rw [ofReal_uhlmannFidelity, ← hR.trace_geometricMean_ringInverse_mul,
      ← Matrix.nonsing_inv_eq_ringInverse]
  have hGQ_tr : (R * GQ).trace = (uhlmannFidelity R Q : ℂ) := by
    rw [Matrix.trace_mul_comm, ofReal_uhlmannFidelity, ← hR.trace_geometricMean_ringInverse_mul,
      ← Matrix.nonsing_inv_eq_ringInverse]
  rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, hGP_tr, hGQ_tr,
    generalizedFidelity_eq_trace_geometricMean hR Q P]

private lemma re_generalizedFidelity_symm {R : Matrix n n ℂ} (hR : R.PosDef)
    (P Q : Matrix n n ℂ) : (generalizedFidelity R Q P).re = (generalizedFidelity R P Q).re := by
  have hconj : star (generalizedFidelity R P Q) = generalizedFidelity R Q P := by
    rw [generalizedFidelity_eq_trace_geometricMean hR P Q,
      generalizedFidelity_eq_trace_geometricMean hR Q P, ← Matrix.trace_conjTranspose,
      conjTranspose_mul, conjTranspose_mul, Matrix.isHermitian_geometricMean.eq,
      hR.isHermitian.eq, Matrix.isHermitian_geometricMean.eq, Matrix.mul_assoc]
  rw [← hconj, Complex.star_def, Complex.conj_re]

/-- Tangent-space formula for `generalizedBuresDistSq R P Q` on positive semidefinite $P, Q$. -/
theorem generalizedBuresDistSq_eq_bwNormSq_sub_of_posSemidef {R P Q : Matrix n n ℂ}
    (hR : R.PosDef) (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    generalizedBuresDistSq R P Q = bwNormSq R (bwLog R P - bwLog R Q) := by
  rw [bwNormSq_sub hR (bwLog_isHermitian hR) (bwLog_isHermitian hR),
    ← buresDistSq_eq_bwNormSq_bwLog hR hP, ← buresDistSq_eq_bwNormSq_bwLog hR hQ,
    bwInner_bwLog hR P Q, buresDistSq_def, buresDistSq_def, generalizedBuresDistSq_def]
  simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Matrix.trace_add,
    re_generalizedFidelity_symm hR P Q]; ring

/-- Tangent-space formula for `generalizedBuresDistSq R P Q` on positive definite matrices. -/
theorem generalizedBuresDistSq_eq_bwNormSq_sub {R P Q : Matrix n n ℂ}
    (hR : R.PosDef) (hP : P.PosDef) (hQ : Q.PosDef) :
    generalizedBuresDistSq R P Q = bwNormSq R (bwLog R P - bwLog R Q) := by
  exact generalizedBuresDistSq_eq_bwNormSq_sub_of_posSemidef hR hP.posSemidef hQ.posSemidef

end TangentLinearization

/-! ### 5. Frobenius-Norm and Variational Distance Representations -/

section FrobeniusForms

open scoped Matrix.Norms.Frobenius

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma frobenius_norm_sub_sq (A B : Matrix n n ℂ) :
    ‖A - B‖ ^ 2 = (Aᴴ * A + Bᴴ * B).trace.re - 2 * (Aᴴ * B).trace.re := by
  rw [frobenius_norm_sq_eq_re_trace]
  have hexp : (A - B)ᴴ * (A - B) = (Aᴴ * A + Bᴴ * B) - Aᴴ * B - Bᴴ * A := by
    rw [conjTranspose_sub]; noncomm_ring
  have hconj : (Bᴴ * A).trace.re = (Aᴴ * B).trace.re := by
    have h1 : (Bᴴ * A).trace = star (Aᴴ * B).trace := by
      rw [← Matrix.trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
    rw [h1, Complex.star_def, Complex.conj_re]
  rw [hexp, Matrix.trace_sub, Matrix.trace_sub]; simp only [Complex.sub_re, hconj]; ring

/-- Left polar-factor Frobenius-norm formula $\mathrm{B}_R(P, Q) =
\|U_P^* P^{1/2} - U_Q^* Q^{1/2}\|_2^2$. -/
theorem generalizedBuresDistSq_eq_frobenius_norm_sq {R P Q : Matrix n n ℂ}
    (hR : R.PosDef) (hP : P.PosDef) (hQ : Q.PosDef) :
    generalizedBuresDistSq R P Q =
      ‖(polarFactor (CFC.sqrt P * CFC.sqrt R))ᴴ * CFC.sqrt P -
        (polarFactor (CFC.sqrt Q * CFC.sqrt R))ᴴ * CFC.sqrt Q‖ ^ 2 := by
  have hSP := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian
  have hSQ := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q)).isHermitian
  have hsq : ∀ {S : Matrix n n ℂ}, S.PosDef →
      ((polarFactor (CFC.sqrt S * CFC.sqrt R))ᴴ * CFC.sqrt S)ᴴ *
        ((polarFactor (CFC.sqrt S * CFC.sqrt R))ᴴ * CFC.sqrt S) = S := fun {S} hS ↦ by
    have hSS := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian
    have hUS : polarFactor (CFC.sqrt S * CFC.sqrt R) *
        (polarFactor (CFC.sqrt S * CFC.sqrt R))ᴴ = 1 := by
      simpa [star_eq_conjTranspose] using Unitary.mul_star_self_of_mem
        (polarFactor_mem_unitaryGroup ((isUnit_sqrt_of_posDef hS).mul (isUnit_sqrt_of_posDef hR)))
    rw [conjTranspose_mul, conjTranspose_conjTranspose, hSS.eq, Matrix.mul_assoc,
      ← Matrix.mul_assoc (polarFactor _) (polarFactor _)ᴴ, hUS, Matrix.one_mul,
      CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg]
  have hAB : (((polarFactor (CFC.sqrt P * CFC.sqrt R))ᴴ * CFC.sqrt P)ᴴ *
      ((polarFactor (CFC.sqrt Q * CFC.sqrt R))ᴴ * CFC.sqrt Q)).trace =
      star (generalizedFidelity R P Q) := by
    rw [generalizedFidelity_eq_trace_unitary hR hP hQ, generalizedFidelityUnitary_def,
      ← Matrix.trace_conjTranspose]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, hSP.eq, hSQ.eq, Matrix.mul_assoc]
  rw [frobenius_norm_sub_sq, hsq hP, hsq hQ, hAB, Complex.star_def, Complex.conj_re,
    generalizedBuresDistSq_def]

/-- Right polar-factor Frobenius-norm formula $\mathrm{B}_R(P, Q) =
\|P^{1/2} U_P - Q^{1/2} U_Q\|_2^2$. -/
theorem generalizedBuresDistSq_eq_frobenius_norm_sq_right {R P Q : Matrix n n ℂ}
    (hR : R.PosDef) (hP : P.PosDef) (hQ : Q.PosDef) :
    generalizedBuresDistSq R P Q =
      ‖CFC.sqrt P * polarFactor (CFC.sqrt P * CFC.sqrt R) -
        CFC.sqrt Q * polarFactor (CFC.sqrt Q * CFC.sqrt R)‖ ^ 2 := by
  have hSP := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian
  have hSQ := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q)).isHermitian
  rw [generalizedBuresDistSq_eq_frobenius_norm_sq hR hP hQ,
    ← Matrix.frobenius_norm_conjTranspose]
  simp only [conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose, hSP.eq, hSQ.eq]

private lemma re_trace_mul_unitary_le {S V : Matrix n n ℂ} (hS : S.PosSemidef)
    (hV : V ∈ Matrix.unitaryGroup n ℂ) : (S * V).trace.re ≤ S.trace.re := by
  have hVV : V * Vᴴ = 1 := by simpa [star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hV
  have hnonneg : 0 ≤ ((1 - V)ᴴ * S * (1 - V)).trace.re :=
    (RCLike.nonneg_iff.mp (hS.conjTranspose_mul_mul_same (1 - V)).trace_nonneg).1
  have hexp : (1 - V)ᴴ * S * (1 - V) = S - S * V - Vᴴ * S + Vᴴ * S * V := by
    rw [conjTranspose_sub, conjTranspose_one]; noncomm_ring
  have hVSV : (Vᴴ * S * V).trace = S.trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hVV, Matrix.one_mul]
  have hVS_re : (Vᴴ * S).trace.re = (S * V).trace.re := by
    have h1 : (Vᴴ * S).trace = star (S * V).trace := by
      rw [← Matrix.trace_conjTranspose, conjTranspose_mul, hS.isHermitian.eq]
    rw [h1, Complex.star_def, Complex.conj_re]
  rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, hVSV] at hnonneg
  simp only [Complex.add_re, Complex.sub_re, hVS_re] at hnonneg; linarith

private lemma frobenius_sqrt_sub_mul_unitary {P Q U : Matrix n n ℂ}
    (hP : P.PosDef) (hQ : Q.PosDef) (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    ‖CFC.sqrt P - CFC.sqrt Q * U‖ ^ 2 =
      (P + Q).trace.re - 2 * (CFC.sqrt (CFC.sqrt P * Q * CFC.sqrt P) *
        (polarFactor (CFC.sqrt P * CFC.sqrt Q) * U)).trace.re := by
  have hSP := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian
  have hSQ := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q)).isHermitian
  set M := CFC.sqrt P * CFC.sqrt Q
  have hM : IsUnit M := (isUnit_sqrt_of_posDef hP).mul (isUnit_sqrt_of_posDef hQ)
  have hUU : U * Uᴴ = 1 := by simpa [star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hU
  have hMM : M * Mᴴ = CFC.sqrt P * Q * CFC.sqrt P := by
    simp only [M, conjTranspose_mul, hSP.eq, hSQ.eq, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (CFC.sqrt Q), CFC.sqrt_mul_sqrt_self Q hQ.posSemidef.nonneg]
  have hpol := sqrt_mul_conjTranspose_mul_polarFactor hM
  rw [hMM] at hpol
  have hMU : (CFC.sqrt P)ᴴ * (CFC.sqrt Q * U) =
      CFC.sqrt (CFC.sqrt P * Q * CFC.sqrt P) * (polarFactor M * U) := by
    conv_lhs => rw [hSP.eq, ← Matrix.mul_assoc, show CFC.sqrt P * CFC.sqrt Q = M from rfl, ← hpol]
    rw [Matrix.mul_assoc]
  have hAA : (CFC.sqrt P)ᴴ * CFC.sqrt P = P := by
    rw [hSP.eq, CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg]
  have hBB_tr : ((CFC.sqrt Q * U)ᴴ * (CFC.sqrt Q * U)).trace = Q.trace := by
    rw [conjTranspose_mul, hSQ.eq, Matrix.mul_assoc, ← Matrix.mul_assoc (CFC.sqrt Q),
      CFC.sqrt_mul_sqrt_self Q hQ.posSemidef.nonneg, Matrix.trace_mul_comm, Matrix.mul_assoc,
      hUU, Matrix.mul_one]
  rw [frobenius_norm_sub_sq, hAA, Matrix.trace_add, hBB_tr, ← Matrix.trace_add, hMU]

/-- Closed-form Frobenius minimizer $\mathrm{B}^{\mathrm{U}}(P, Q) =
\|P^{1/2} - Q^{1/2} \mathrm{Pol}(P^{1/2} Q^{1/2})^*\|_2^2$. -/
theorem buresDistSq_eq_frobenius_norm_sq {P Q : Matrix n n ℂ} (hP : P.PosDef) (hQ : Q.PosDef) :
    buresDistSq P Q =
      ‖CFC.sqrt P - CFC.sqrt Q * (polarFactor (CFC.sqrt P * CFC.sqrt Q))ᴴ‖ ^ 2 := by
  have hM := (isUnit_sqrt_of_posDef hP).mul (isUnit_sqrt_of_posDef hQ)
  have hW := polarFactor_mem_unitaryGroup hM
  have hW_star : (polarFactor (CFC.sqrt P * CFC.sqrt Q))ᴴ ∈ Matrix.unitaryGroup n ℂ :=
    Matrix.mem_unitaryGroup_iff.mpr (by
      simpa [star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hW)
  have hWW : polarFactor (CFC.sqrt P * CFC.sqrt Q) *
      (polarFactor (CFC.sqrt P * CFC.sqrt Q))ᴴ = 1 := by
    simpa [star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hW
  rw [frobenius_sqrt_sub_mul_unitary hP hQ hW_star, hWW, Matrix.mul_one, buresDistSq_def,
    uhlmannFidelity_def]

/-- Variational bound $\mathrm{B}^{\mathrm{U}}(P, Q) \le \|P^{1/2} - Q^{1/2} U\|_2^2$ over the
unitary group. -/
theorem buresDistSq_le_frobenius_norm_sq {P Q : Matrix n n ℂ} (hP : P.PosDef) (hQ : Q.PosDef)
    {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    buresDistSq P Q ≤ ‖CFC.sqrt P - CFC.sqrt Q * U‖ ^ 2 := by
  have hM := (isUnit_sqrt_of_posDef hP).mul (isUnit_sqrt_of_posDef hQ)
  have hWU := (Matrix.unitaryGroup n ℂ).mul_mem (polarFactor_mem_unitaryGroup hM) hU
  have hpsd : (CFC.sqrt (CFC.sqrt P * Q * CFC.sqrt P)).PosSemidef :=
    nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (CFC.sqrt P * Q * CFC.sqrt P))
  have hle := re_trace_mul_unitary_le hpsd hWU
  rw [frobenius_sqrt_sub_mul_unitary hP hQ hU, buresDistSq_def, uhlmannFidelity_def]; linarith

/-- Variational characterization $\mathrm{B}^{\mathrm{U}}(P, Q) =
\min_{U \in \mathrm{U}_n} \|P^{1/2} - Q^{1/2} U\|_2^2$, attained at
$U = \mathrm{Pol}(P^{1/2} Q^{1/2})^*$. -/
theorem isMinOn_buresDistSq_unitaryGroup {P Q : Matrix n n ℂ} (hP : P.PosDef) (hQ : Q.PosDef) :
    (polarFactor (CFC.sqrt P * CFC.sqrt Q))ᴴ ∈ Matrix.unitaryGroup n ℂ ∧
      IsMinOn (fun U : Matrix n n ℂ ↦ ‖CFC.sqrt P - CFC.sqrt Q * U‖ ^ 2)
        (Matrix.unitaryGroup n ℂ : Set (Matrix n n ℂ))
        (polarFactor (CFC.sqrt P * CFC.sqrt Q))ᴴ := by
  have hM := (isUnit_sqrt_of_posDef hP).mul (isUnit_sqrt_of_posDef hQ)
  have hW := polarFactor_mem_unitaryGroup hM
  have hW_star : (polarFactor (CFC.sqrt P * CFC.sqrt Q))ᴴ ∈ Matrix.unitaryGroup n ℂ :=
    Matrix.mem_unitaryGroup_iff.mpr
      (by simpa [star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hW)
  refine ⟨hW_star, fun U hU ↦ ?_⟩
  change ‖CFC.sqrt P - CFC.sqrt Q * (polarFactor (CFC.sqrt P * CFC.sqrt Q))ᴴ‖ ^ 2 ≤
    ‖CFC.sqrt P - CFC.sqrt Q * U‖ ^ 2
  rw [← buresDistSq_eq_frobenius_norm_sq hP hQ]
  exact buresDistSq_le_frobenius_norm_sq hP hQ hU

/-- Squared matrix Hellinger distance $d_{\mathrm{H}}^2(P, Q) = \|P^{1/2} - Q^{1/2}\|_2^2$ on
positive semidefinite matrices. -/
theorem hellingerDistSq_eq_frobenius_norm_sq {P Q : Matrix n n ℂ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    hellingerDistSq P Q = ‖CFC.sqrt P - CFC.sqrt Q‖ ^ 2 := by
  have hSP := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian
  have hSQ := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q)).isHermitian
  rw [frobenius_norm_sub_sq, hSP.eq, hSQ.eq, CFC.sqrt_mul_sqrt_self P hP.nonneg,
    CFC.sqrt_mul_sqrt_self Q hQ.nonneg, hellingerDistSq_def, holevoFidelity_def]

end FrobeniusForms

/-! ### 6. Metric Axioms and `MetricSpace` Structure for Generalized Bures Distance -/

section GeneralizedBuresMetric

open scoped Matrix.Norms.Frobenius

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Left polar-factor Frobenius-norm formula $\mathrm{b}_R(P, Q) =
\|U_P^* P^{1/2} - U_Q^* Q^{1/2}\|_2$. -/
theorem generalizedBuresDist_eq_frobenius_norm {R P Q : Matrix n n ℂ}
    (hR : R.PosDef) (hP : P.PosDef) (hQ : Q.PosDef) :
    generalizedBuresDist R P Q =
      ‖(polarFactor (CFC.sqrt P * CFC.sqrt R))ᴴ * CFC.sqrt P -
        (polarFactor (CFC.sqrt Q * CFC.sqrt R))ᴴ * CFC.sqrt Q‖ := by
  rw [generalizedBuresDist_def, generalizedBuresDistSq_eq_frobenius_norm_sq hR hP hQ,
    Real.sqrt_sq (norm_nonneg _)]

/-- Symmetry of the squared generalized Bures distance on positive definite matrices. -/
theorem generalizedBuresDistSq_symm {R P Q : Matrix n n ℂ}
    (hR : R.PosDef) (hP : P.PosDef) (hQ : Q.PosDef) :
    generalizedBuresDistSq R P Q = generalizedBuresDistSq R Q P := by
  rw [generalizedBuresDistSq_eq_frobenius_norm_sq hR hP hQ,
    generalizedBuresDistSq_eq_frobenius_norm_sq hR hQ hP, norm_sub_rev]

/-- Symmetry of the generalized Bures distance: $\mathrm{b}_R(P, Q) = \mathrm{b}_R(Q, P)$. -/
theorem generalizedBuresDist_symm {R P Q : Matrix n n ℂ}
    (hR : R.PosDef) (hP : P.PosDef) (hQ : Q.PosDef) :
    generalizedBuresDist R P Q = generalizedBuresDist R Q P := by
  rw [generalizedBuresDist_def, generalizedBuresDist_def, generalizedBuresDistSq_symm hR hP hQ]

/-- Nonnegativity of the squared generalized Bures distance: $0 \le \mathrm{B}_R(P, Q)$. -/
theorem generalizedBuresDistSq_nonneg {R P Q : Matrix n n ℂ}
    (hR : R.PosDef) (hP : P.PosDef) (hQ : Q.PosDef) : 0 ≤ generalizedBuresDistSq R P Q := by
  rw [generalizedBuresDistSq_eq_frobenius_norm_sq hR hP hQ]; exact sq_nonneg _

/-- Nonnegativity of the generalized Bures distance: $0 \le \mathrm{b}_R(P, Q)$. -/
theorem generalizedBuresDist_nonneg {R P Q : Matrix n n ℂ}
    (hR : R.PosDef) (hP : P.PosDef) (hQ : Q.PosDef) : 0 ≤ generalizedBuresDist R P Q := by
  rw [generalizedBuresDist_eq_frobenius_norm hR hP hQ]; exact norm_nonneg _

/-- Self-distance vanishes for the squared generalized Bures distance. -/
@[simp, grind =]
theorem generalizedBuresDistSq_self {R P : Matrix n n ℂ} (hR : R.PosDef) (hP : P.PosDef) :
    generalizedBuresDistSq R P P = 0 := by
  rw [generalizedBuresDistSq_eq_frobenius_norm_sq hR hP hP, sub_self, norm_zero, sq, mul_zero]

/-- Self-distance vanishes for the generalized Bures distance: $\mathrm{b}_R(P, P) = 0$. -/
@[simp, grind =]
theorem generalizedBuresDist_self {R P : Matrix n n ℂ} (hR : R.PosDef) (hP : P.PosDef) :
    generalizedBuresDist R P P = 0 := by
  rw [generalizedBuresDist_def, generalizedBuresDistSq_self hR hP, Real.sqrt_zero]

/-- Faithfulness of the squared generalized Bures distance:
$\mathrm{B}_R(P, Q) = 0 \iff P = Q$. -/
theorem generalizedBuresDistSq_eq_zero_iff {R P Q : Matrix n n ℂ}
    (hR : R.PosDef) (hP : P.PosDef) (hQ : Q.PosDef) :
    generalizedBuresDistSq R P Q = 0 ↔ P = Q := by
  rw [generalizedBuresDistSq_eq_bwNormSq_sub hR hP hQ,
    bwNormSq_eq_zero_iff hR ((bwLog_isHermitian hR).sub (bwLog_isHermitian hR)), sub_eq_zero]
  exact ⟨fun h ↦ by rw [← bwExp_bwLog hR hP.posSemidef, ← bwExp_bwLog hR hQ.posSemidef, h],
    fun h ↦ by rw [h]⟩

/-- Faithfulness of the generalized Bures distance: $\mathrm{b}_R(P, Q) = 0 \iff P = Q$. -/
theorem generalizedBuresDist_eq_zero_iff {R P Q : Matrix n n ℂ}
    (hR : R.PosDef) (hP : P.PosDef) (hQ : Q.PosDef) :
    generalizedBuresDist R P Q = 0 ↔ P = Q := by
  rw [generalizedBuresDist_def,
    Real.sqrt_eq_zero (generalizedBuresDistSq_nonneg hR hP hQ),
    generalizedBuresDistSq_eq_zero_iff hR hP hQ]

/-- Triangle inequality $\mathrm{b}_R(P, Q) \le \mathrm{b}_R(P, S) + \mathrm{b}_R(S, Q)$ on
positive definite matrices. -/
theorem generalizedBuresDist_triangle {R P Q S : Matrix n n ℂ}
    (hR : R.PosDef) (hP : P.PosDef) (hQ : Q.PosDef) (hS : S.PosDef) :
    generalizedBuresDist R P Q ≤ generalizedBuresDist R P S + generalizedBuresDist R S Q := by
  rw [generalizedBuresDist_eq_frobenius_norm hR hP hQ,
    generalizedBuresDist_eq_frobenius_norm hR hP hS,
    generalizedBuresDist_eq_frobenius_norm hR hS hQ]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

/-- Named `MetricSpace` structure on `{P : Matrix n n ℂ // P.PosDef}` induced by
$\mathrm{b}_R$. -/
@[instance_reducible]
def generalizedBuresMetricSpace {R : Matrix n n ℂ} (hR : R.PosDef) :
    MetricSpace {P : Matrix n n ℂ // P.PosDef} where
  dist P Q := generalizedBuresDist R P.1 Q.1
  dist_self P := generalizedBuresDist_self hR P.2
  dist_comm P Q := generalizedBuresDist_symm hR P.2 Q.2
  dist_triangle P Q S := generalizedBuresDist_triangle hR P.2 S.2 Q.2
  eq_of_dist_eq_zero {P Q} h := Subtype.ext ((generalizedBuresDist_eq_zero_iff hR P.2 Q.2).mp h)

/-- Distance evaluation for `generalizedBuresMetricSpace`. -/
theorem generalizedBuresMetricSpace_dist {R : Matrix n n ℂ} (hR : R.PosDef)
    (P Q : {P : Matrix n n ℂ // P.PosDef}) :
    (generalizedBuresMetricSpace hR).dist P Q = generalizedBuresDist R P.1 Q.1 := by
  rfl

end GeneralizedBuresMetric

end Papers.arxiv_2410_04937
