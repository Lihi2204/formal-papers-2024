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
import PaperLib.Analysis.OperatorIdeal.SchattenHolder
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Papers.arxiv_2410_04937.BuresGeometry
import Papers.arxiv_2410_04937.PolarIdentities
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Rpow
import TauCeti.LinearAlgebra.Matrix.Divisibility

/-!
# Geometric Invariance and Covariance of Generalized Quantum Fidelity Along Geodesic Paths

This module formalizes Section 4 and Appendix D of A. Afham and Chris Ferrie,
*"Riemannian-geometric generalizations of quantum fidelities and Bures-Wasserstein distance"*,
`arXiv:2410.04937` (*Journal of Mathematical Physics*, 2025, DOI: `10.1063/5.0252803`), under
standard Lean axioms on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

For positive definite matrices $P, Q \in \mathbb{P}_d$, we establish how the generalized fidelity
$\mathrm{F}_R(P, Q)$ behaves as $R$ (or $R^{-1}$) traverses eleven geodesic curves of the
Bures-Wasserstein, Affine-invariant, and Euclidean metrics on $\mathbb{P}_d$, together with the
$x$-Polar fidelity family interpolating Uhlmann, Holevo, and Matsumoto fidelities.

## Main declarations

- **Bures-Wasserstein (red) paths**: `generalizedFidelity_bwGeodesic` (Path 2),
  `bwGeodesic_inv_inv_eq`, `generalizedFidelity_bwGeodesic_inv` (Path 1),
  `generalizedFidelity_bwGeodesic_inv_right_eq` (Paths 4 and 7),
  `generalizedFidelity_bwGeodesic_inv_left_inv_eq` (Paths 3 and 8),
  `eq_57_barycenter_typo_counterexample`.
- **Affine-invariant (yellow) paths and $x$-Polar fidelities**: `aiGeodesic_inv_inv`,
  `generalizedFidelity_geometricMean_inv` (Path 9 midpoint), `generalizedFidelity_aiGeodesic_inv`,
  `eqOn_generalizedFidelity_aiGeodesic_inv` (Path 9), `aiGeodesic_self_inv_eq_rpow`,
  `generalizedFidelity_rpow_left_eq_trace_sqrt`,
  `generalizedFidelity_rpow_left_eq_trace_geometricMean`,
  `generalizedFidelity_rpow_right_eq_trace_sqrt`,
  `generalizedFidelity_rpow_right_eq_trace_geometricMean`,
  `im_generalizedFidelity_rpow_left`, `im_generalizedFidelity_rpow_right`,
  `generalizedFidelity_rpow_left_eq_trace_polarFactor`,
  `generalizedFidelity_rpow_right_eq_trace_polarFactor`,
  `generalizedFidelity_rpow_eq_trace_polarFactor` (Paths 5 and 6),
  `generalizedFidelity_rpow_left_one`, `generalizedFidelity_rpow_right_one`,
  `generalizedFidelity_rpow_left_zero`, `generalizedFidelity_rpow_right_zero`,
  `generalizedFidelity_rpow_left_neg_one`, `generalizedFidelity_rpow_right_neg_one`,
  `generalizedFidelity_aiGeodesic_self_inv_recoveries`, `polarFidelity_one`, `polarFidelity_zero`,
  `polarFidelity_neg_one`, `im_polarFidelity`, `matsumotoFidelity_le_holevoFidelity`,
  `holevoFidelity_le_uhlmannFidelity`, `matsumotoFidelity_le_uhlmannFidelity`,
  `matsumotoFidelity_le_holevoFidelity_le_uhlmannFidelity`.
- **Euclidean (blue) paths**: `eucGeodesic_posDef`, `generalizedFidelity_eucGeodesic_inv`
  (Path 10), `generalizedFidelity_eucGeodesic_inv_curve` (Path 11).

## Source correspondence

- `main.tex`, Section 4 (`\label{Sec:GeometricProperties}`,
  lines 684–1044), Figure 2, and Appendix D
  (`\label{App:GeometricProperties}`, lines 2129–2501): Theorems 4.1–4.9 / D.1–D.8 and
  Equations 56–57, 60, 68, 70–75, 80, 82, 85.

## Formalization Notes

- In Section 4.1, Equation 57 (`main.tex`, line 750), the second
  summand of the two-point Bures-Wasserstein barycenter fixed-point equation is printed as
  $t \sqrt{B^{1/2} A B^{1/2}}$ instead of $t \sqrt{C^{1/2} B C^{1/2}}$ (the intended form stated
  in Appendix A.2, Equation 162, and Appendix C, Lemma C.4 / Equation 209, formalized as
  `bwGeodesic_fixedPoint`). On distinct positive definite qubit density matrices at $t = 1$,
  $C = \gamma_{AB}^{\mathrm{BW}}(1) = B$ disagrees with $(1 - t) \sqrt{C^{1/2} A C^{1/2}} +
  t \sqrt{B^{1/2} A B^{1/2}}$ (`eq_57_barycenter_typo_counterexample`).
-/

public section

noncomputable section

namespace Papers.arxiv_2410_04937

open Matrix
open scoped BigOperators ComplexConjugate MatrixOrder ComplexOrder

/-! ### 1. Matrix-Analytic and Commutativity Helpers -/

/-- Convex combinations $\gamma_{AB}^{\mathrm{Euc}}(t) = (1 - t) A + t B$ of positive definite
matrices remain positive definite for all $t \in [0, 1]$. -/
theorem eucGeodesic_posDef {n : Type*} {A B : Matrix n n ℂ} (hA : A.PosDef) (hB : B.PosDef)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : (eucGeodesic A B t).PosDef := by
  rcases ht with ⟨ht0, ht1⟩; rw [eucGeodesic_def]
  by_cases ht0' : t = 0
  · subst ht0'; simpa using hA
  · rw [add_comm]
    exact (hB.smul (lt_of_le_of_ne ht0 (Ne.symm ht0'))).add_posSemidef
      (hA.posSemidef.smul (sub_nonneg.mpr ht1))

private lemma posDef_one_sub_smul_add_smul {n : Type*} [DecidableEq n] {G : Matrix n n ℂ}
    (hG : G.PosDef) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ((1 - t) • (1 : Matrix n n ℂ) + t • G).PosDef := by
  simpa [eucGeodesic_def] using eucGeodesic_posDef Matrix.PosDef.one hG ht

local instance instGeometricPathsNonUnitalCFC {n : Type*} [Fintype n] :
    NonUnitalContinuousFunctionalCalculus ℝ (Matrix n n ℂ) IsSelfAdjoint := by
  classical infer_instance

private lemma posDef_sqrt_of_posDef {n : Type*} [Fintype n] {H : Matrix n n ℂ}
    (hH : H.PosDef) : (CFC.sqrt H).PosDef := by
  classical
  rw [← isStrictlyPositive_iff_posDef] at hH ⊢
  exact (CStarAlgebra.isStrictlyPositive_iff_isStrictlyPositive_sqrt_and_eq_sqrt_mul_sqrt.mp hH).1

private lemma isHermitian_sqrt {n : Type*} [Fintype n] (A : Matrix n n ℂ) :
    (CFC.sqrt A).IsHermitian := by
  classical exact (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian

private lemma posDef_mul_of_commute {n : Type*} [Fintype n] {X Y : Matrix n n ℂ}
    (hX : X.PosDef) (hY : Y.PosDef) (hcomm : Commute X Y) : (X * Y).PosDef := by
  classical
  have hcomm_sqrt : Commute (CFC.sqrt X) Y := by
    rw [CFC.sqrt_eq_cfc]; exact hcomm.cfc_nnreal NNReal.sqrt
  have hrewrite : X * Y = (CFC.sqrt X)ᴴ * Y * CFC.sqrt X := by
    rw [(isHermitian_sqrt X).eq, Matrix.mul_assoc, ← hcomm_sqrt.eq, ← Matrix.mul_assoc,
      CFC.sqrt_mul_sqrt_self X hX.posSemidef.nonneg]
  rw [hrewrite]
  exact hY.conjTranspose_mul_mul_same
    (Matrix.mulVec_injective_of_isUnit (posDef_sqrt_of_posDef hX).isUnit)

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma isHermitian_inv_sqrt (A : Matrix n n ℂ) : ((CFC.sqrt A)⁻¹).IsHermitian := by
  simpa [Matrix.IsHermitian] using (isHermitian_sqrt A).inv

private lemma isUnit_sqrt_of_posDef {S : Matrix n n ℂ} (hS : S.PosDef) : IsUnit (CFC.sqrt S) :=
  (posDef_sqrt_of_posDef hS).isUnit

private lemma mul_nonsing_inv_self {M : Matrix n n ℂ} (hM : IsUnit M) : M * M⁻¹ = 1 := by
  let _ : Invertible M := hM.invertible; exact Matrix.mul_inv_of_invertible M

private lemma nonsing_inv_mul_self {M : Matrix n n ℂ} (hM : IsUnit M) : M⁻¹ * M = 1 := by
  let _ : Invertible M := hM.invertible; exact Matrix.inv_mul_of_invertible M

private lemma nonsing_inv_inv {M : Matrix n n ℂ} (hM : IsUnit M) : M⁻¹⁻¹ = M :=
  inv_eq_left_inv (mul_nonsing_inv_self hM)

private lemma inv_conj_cancel {S : Matrix n n ℂ} (hS : IsUnit S) (X : Matrix n n ℂ) :
    S⁻¹ * (S * X * S) * S⁻¹ = X := by
  calc S⁻¹ * (S * X * S) * S⁻¹ = (S⁻¹ * S) * X * (S * S⁻¹) := by simp only [Matrix.mul_assoc]
    _ = X := by
      rw [nonsing_inv_mul_self hS, mul_nonsing_inv_self hS, Matrix.one_mul, Matrix.mul_one]

private lemma posDef_conj_hermitian_isUnit {Q S : Matrix n n ℂ} (hQ : Q.PosDef)
    (hSherm : S.IsHermitian) (hSunit : IsUnit S) : (S * Q * S).PosDef := by
  simpa [hSherm.eq] using hQ.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hSunit)

private lemma commute_of_one_sub_smul_add_smul_eq_one {X Y : Matrix n n ℂ} {t : ℝ}
    (hsum : (1 - t) • X + t • Y = 1) : Commute X Y := by
  by_cases ht0 : t = 0
  · subst ht0; rw [show X = 1 by simpa using hsum]; exact Commute.one_left Y
  · rw [show Y = t⁻¹ • ((1 : Matrix n n ℂ) - (1 - t) • X) by
      rw [← eq_sub_of_add_eq' hsum, inv_smul_smul₀ ht0]]
    exact ((Commute.one_right X).sub_right ((Commute.refl X).smul_right (1 - t))).smul_right t⁻¹

private lemma commute_inv_of_commute {X Y : Matrix n n ℂ} (hX : IsUnit X) (h : Commute X Y) :
    Commute X⁻¹ Y := by
  rw [commute_iff_eq]
  calc X⁻¹ * Y = X⁻¹ * (Y * X) * X⁻¹ := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv_self hX, Matrix.mul_one]
    _ = Y * X⁻¹ := by rw [← h.eq, ← Matrix.mul_assoc, nonsing_inv_mul_self hX, Matrix.one_mul]

private lemma commute_inv_inv {X Y : Matrix n n ℂ} (hX : IsUnit X) (hY : IsUnit Y)
    (h : Commute X Y) : Commute X⁻¹ Y⁻¹ :=
  (commute_inv_of_commute hY (commute_inv_of_commute hX h).symm).symm

private lemma polarFactor_of_posDef {H : Matrix n n ℂ} (hH : H.PosDef) : polarFactor H = 1 := by
  have hsq : CFC.sqrt (H * H) = H := by
    rw [show H * H = H ^ (2 : ℝ) by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, CFC.rpow_add hH.isUnit,
        CFC.rpow_one H hH.posSemidef.nonneg],
      CFC.sqrt_eq_rpow, CFC.rpow_rpow H 2 _ hH.isStrictlyPositive,
      show (2 : ℝ) * ((1 : ℝ) / 2) = 1 by norm_num, CFC.rpow_one H hH.posSemidef.nonneg]
  rw [polarFactor_def, hH.isHermitian.eq, hsq, mul_nonsing_inv_self hH.isUnit]

/-! ### 2. Bures-Wasserstein (Red) Paths (Paths 2, 1, 4 & 7, and 3 & 8) -/

private lemma polarFactor_mul_conjTranspose_eq_of_commute_geometricMean_inv
    {R P Q : Matrix n n ℂ} (hR : R.PosDef) (hP : P.PosDef) (hQ : Q.PosDef)
    (hcomm : Commute (TauCeti.geometricMean R⁻¹ P) (TauCeti.geometricMean R⁻¹ Q)) :
    polarFactor (CFC.sqrt P * CFC.sqrt R) * (polarFactor (CFC.sqrt Q * CFC.sqrt R))ᴴ =
      polarFactor (CFC.sqrt P * CFC.sqrt Q) := by
  have hYX : (TauCeti.geometricMean R⁻¹ Q * TauCeti.geometricMean R⁻¹ P).PosDef :=
    posDef_mul_of_commute (geometricMean_posDef hR.inv hQ) (geometricMean_posDef hR.inv hP)
      hcomm.symm
  have hSR : IsUnit (CFC.sqrt R) := isUnit_sqrt_of_posDef hR
  have hSQ : IsUnit (CFC.sqrt Q) := isUnit_sqrt_of_posDef hQ
  set UP := polarFactor (CFC.sqrt P * CFC.sqrt R)
  set UQ := polarFactor (CFC.sqrt Q * CFC.sqrt R)
  have hUP_mem := polarFactor_mem_unitaryGroup ((isUnit_sqrt_of_posDef hP).mul hSR)
  have hUQ_mem := polarFactor_mem_unitaryGroup (hSQ.mul hSR)
  have hUQ_mul_star : UQ * UQᴴ = 1 := by
    simpa [star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hUQ_mem
  have hW_mem : UP * UQᴴ ∈ Matrix.unitaryGroup n ℂ :=
    Submonoid.mul_mem _ hUP_mem (by simpa [star_eq_conjTranspose] using Unitary.star_mem hUQ_mem)
  have hRY : CFC.sqrt R * TauCeti.geometricMean R⁻¹ Q = UQᴴ * CFC.sqrt Q := by
    rw [Matrix.nonsing_inv_eq_ringInverse, hR.geometricMean_ringInverse_eq_sqrt_mul_mul_sqrt,
      ← polarFactor_sqrt_conjTranspose_mul_left hQ hR]
    calc CFC.sqrt R * ((CFC.sqrt R)⁻¹ * (UQᴴ * CFC.sqrt Q * CFC.sqrt R) * (CFC.sqrt R)⁻¹) =
          (CFC.sqrt R * (CFC.sqrt R)⁻¹) * UQᴴ * CFC.sqrt Q * (CFC.sqrt R * (CFC.sqrt R)⁻¹) := by
          simp only [UQ, Matrix.mul_assoc]
      _ = UQᴴ * CFC.sqrt Q := by rw [mul_nonsing_inv_self hSR, Matrix.one_mul, Matrix.mul_one]
  have hXR : TauCeti.geometricMean R⁻¹ P * CFC.sqrt R = CFC.sqrt P * UP := by
    rw [Matrix.nonsing_inv_eq_ringInverse, hR.geometricMean_ringInverse_eq_sqrt_mul_mul_sqrt,
      ← polarFactor_sqrt_conjTranspose_mul_right hP hR]
    calc (CFC.sqrt R)⁻¹ * (CFC.sqrt R * CFC.sqrt P * UP) * (CFC.sqrt R)⁻¹ * CFC.sqrt R =
          ((CFC.sqrt R)⁻¹ * CFC.sqrt R) * CFC.sqrt P * UP * ((CFC.sqrt R)⁻¹ * CFC.sqrt R) := by
          simp only [UP, Matrix.mul_assoc]
      _ = CFC.sqrt P * UP := by rw [nonsing_inv_mul_self hSR, Matrix.one_mul, Matrix.mul_one]
  have hK_pos : ((UQᴴ * CFC.sqrt Q) * (CFC.sqrt P * UP)).PosDef := by
    rw [← hRY, ← hXR, show (CFC.sqrt R * TauCeti.geometricMean R⁻¹ Q) *
        (TauCeti.geometricMean R⁻¹ P * CFC.sqrt R) =
      CFC.sqrt R * (TauCeti.geometricMean R⁻¹ Q * TauCeti.geometricMean R⁻¹ P) * CFC.sqrt R by
        simp only [Matrix.mul_assoc]]
    exact posDef_conj_hermitian_isUnit hYX (isHermitian_sqrt R) hSR
  set M := UQᴴ * (CFC.sqrt Q)⁻¹
  have hM_conj : Mᴴ * ((UQᴴ * CFC.sqrt Q) * (CFC.sqrt P * UP)) * M =
      CFC.sqrt P * (UP * UQᴴ) * CFC.sqrt Q⁻¹ := by
    have hMadj : Mᴴ = (CFC.sqrt Q)⁻¹ * UQ := by
      simp only [M, conjTranspose_mul, conjTranspose_conjTranspose, (isHermitian_inv_sqrt Q).eq]
    rw [hMadj, ← hQ.posSemidef.inv_sqrt]
    calc ((CFC.sqrt Q)⁻¹ * UQ) * ((UQᴴ * CFC.sqrt Q) * (CFC.sqrt P * UP)) *
            (UQᴴ * (CFC.sqrt Q)⁻¹) =
          ((CFC.sqrt Q)⁻¹ * (UQ * UQᴴ) * CFC.sqrt Q) * CFC.sqrt P * (UP * UQᴴ) *
            (CFC.sqrt Q)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = CFC.sqrt P * (UP * UQᴴ) * (CFC.sqrt Q)⁻¹ := by
          rw [hUQ_mul_star, Matrix.mul_one, nonsing_inv_mul_self hSQ, Matrix.one_mul]
  have hPSD : (CFC.sqrt P * (UP * UQᴴ) * CFC.sqrt Q⁻¹).PosSemidef := by
    rw [← hM_conj]; exact hK_pos.posSemidef.conjTranspose_mul_mul_same M
  rw [eq_polarFactor_of_unitary_sqrt_mul_posSemidef hP hQ.inv hW_mem hPSD,
    ← hQ.posSemidef.inv_sqrt, ← polarFactor_inv_sqrt hP hQ]

/-- Invariance along the Bures-Wasserstein geodesic $R = \gamma_{PQ}^{\mathrm{BW}}(t)$ for
$t \in [0, 1]$: $\mathrm{F}_R(P, Q) = \mathrm{F}^{\mathrm{U}}(P, Q)$. -/
theorem generalizedFidelity_bwGeodesic {P Q : Matrix n n ℂ}
    (hP : P.PosDef) (hQ : Q.PosDef) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    generalizedFidelity (bwGeodesic P Q t) P Q = (uhlmannFidelity P Q : ℂ) := by
  have hR : (bwGeodesic P Q t).PosDef := bwGeodesic_posDef hP hQ ht
  have hcomm := commute_of_one_sub_smul_add_smul_eq_one (bwGeodesic_geometricMean_sum hP hQ ht)
  exact generalizedFidelity_eq_uhlmann_of_unitary_eq hR hP hQ
    (polarFactor_mul_conjTranspose_eq_of_commute_geometricMean_inv hR hP hQ hcomm)

/-- Explicit sandwich formula $[\gamma_{P^{-1} Q^{-1}}^{\mathrm{BW}}(t)]^{-1} =
[(1 - t) I + t (Q^{-1} \# P)]^{-1} P [(1 - t) I + t (Q^{-1} \# P)]^{-1}$. -/
theorem bwGeodesic_inv_inv_eq {P Q : Matrix n n ℂ} (hP : P.PosDef) (hQ : Q.PosDef) (t : ℝ) :
    (bwGeodesic P⁻¹ Q⁻¹ t)⁻¹ =
      ((1 - t) • (1 : Matrix n n ℂ) + t • TauCeti.geometricMean Q⁻¹ P)⁻¹ * P *
        ((1 - t) • (1 : Matrix n n ℂ) + t • TauCeti.geometricMean Q⁻¹ P)⁻¹ := by
  rw [bwGeodesic_def, nonsing_inv_inv hP.isUnit, geometricMean_symm hP hQ.inv,
    Matrix.mul_inv_rev, Matrix.mul_inv_rev, nonsing_inv_inv hP.isUnit, ← Matrix.mul_assoc]

/-- Invariance along the inverse-inverted Bures-Wasserstein geodesic
$R = [\gamma_{P^{-1} Q^{-1}}^{\mathrm{BW}}(t)]^{-1}$ for $t \in [0, 1]$:
$\mathrm{F}_R(P, Q) = \mathrm{F}^{\mathrm{U}}(P, Q)$. -/
theorem generalizedFidelity_bwGeodesic_inv {P Q : Matrix n n ℂ}
    (hP : P.PosDef) (hQ : Q.PosDef) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    generalizedFidelity (bwGeodesic P⁻¹ Q⁻¹ t)⁻¹ P Q = (uhlmannFidelity P Q : ℂ) := by
  set R := (bwGeodesic P⁻¹ Q⁻¹ t)⁻¹
  have hR : R.PosDef := (bwGeodesic_posDef hP.inv hQ.inv ht).inv
  have hcomm0 : Commute (TauCeti.geometricMean R P⁻¹) (TauCeti.geometricMean R Q⁻¹) :=
    commute_of_one_sub_smul_add_smul_eq_one (bwGeodesic_geometricMean_sum hP.inv hQ.inv ht)
  have hcomm : Commute (TauCeti.geometricMean R⁻¹ P) (TauCeti.geometricMean R⁻¹ Q) := by
    have hinv := commute_inv_inv (geometricMean_posDef hR hP.inv).isUnit
      (geometricMean_posDef hR hQ.inv).isUnit hcomm0
    rwa [geometricMean_inv_inv hR hP.inv, geometricMean_inv_inv hR hQ.inv,
      nonsing_inv_inv hP.isUnit, nonsing_inv_inv hQ.isUnit] at hinv
  exact generalizedFidelity_eq_uhlmann_of_unitary_eq hR hP hQ
    (polarFactor_mul_conjTranspose_eq_of_commute_geometricMean_inv hR hP hQ hcomm)

private lemma similar_posDef_of_posDef_mul {A B : Matrix n n ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    ∃ S H : Matrix n n ℂ, IsUnit S ∧ H.PosDef ∧ A * B = S * H * S⁻¹ := by
  have hSA : IsUnit (CFC.sqrt A) := isUnit_sqrt_of_posDef hA
  refine ⟨CFC.sqrt A, CFC.sqrt A * B * CFC.sqrt A, hSA,
    posDef_conj_hermitian_isUnit hB (isHermitian_sqrt A) hSA, ?_⟩
  calc A * B = (CFC.sqrt A * CFC.sqrt A) * B * (CFC.sqrt A * (CFC.sqrt A)⁻¹) := by
        rw [CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg, mul_nonsing_inv_self hSA,
          Matrix.mul_one]
    _ = CFC.sqrt A * (CFC.sqrt A * B * CFC.sqrt A) * (CFC.sqrt A)⁻¹ := by
        simp only [Matrix.mul_assoc]

private lemma generalizedFidelity_conj_posDef_eq {P Q M : Matrix n n ℂ}
    (hP : P.PosDef) (hQ : Q.PosDef) (hM : M.PosDef) :
    generalizedFidelity (M * P * M) P Q = generalizedFidelity (M * Q * M) P Q := by
  have hR₁ : (M * P * M).PosDef := posDef_conj_hermitian_isUnit hP hM.isHermitian hM.isUnit
  have hR₂ : (M * Q * M).PosDef := posDef_conj_hermitian_isUnit hQ hM.isHermitian hM.isUnit
  have hgm : ∀ {S : Matrix n n ℂ}, S.PosDef → TauCeti.geometricMean (M * S * M)⁻¹ S = M⁻¹ :=
    fun {S} hS ↦ by
      rw [Matrix.nonsing_inv_eq_ringInverse]
      exact (TauCeti.eq_geometricMean_ringInverse_of_mul_mul (inv_conj_cancel hM.isUnit S)
        (isStrictlyPositive_iff_posDef.mpr (posDef_conj_hermitian_isUnit hS hM.isHermitian
          hM.isUnit)) hM.inv.posSemidef.nonneg).symm
  have hQR₁ : Q * (M * P * M) = M⁻¹ * ((M * Q * M) * P) * M := by
    calc Q * (M * P * M) = ((M⁻¹ * M) * Q * M * P) * M := by
          rw [nonsing_inv_mul_self hM.isUnit, Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = M⁻¹ * ((M * Q * M) * P) * M := by simp only [Matrix.mul_assoc]
  have hsqrt_eq : posSpecSqrt (Q * (M * P * M)) * M⁻¹ = M⁻¹ * posSpecSqrt ((M * Q * M) * P) := by
    rw [hQR₁, posSpecSqrt_conj hM.isUnit (similar_posDef_of_posDef_mul hR₂ hP), Matrix.mul_assoc,
      mul_nonsing_inv_self hM.isUnit, Matrix.mul_one]
  rw [generalizedFidelity_eq_trace_geometricMean hR₁ P Q,
    generalizedFidelity_eq_trace_geometricMean hR₂ P Q,
    geometricMean_inv_mul_eq_posSpecSqrt hR₁ hQ, hgm hP, hgm hQ,
    Matrix.mul_assoc M⁻¹ (M * Q * M) _, mul_geometricMean_inv_eq_posSpecSqrt hR₂ hP, hsqrt_eq]

/-- Covariance along $R_1 = \gamma_{P Q^{-1}}^{\mathrm{BW}}(t)$ and
$R_2 = \gamma_{Q P^{-1}}^{\mathrm{BW}}(t)$ for $t \in [0, 1]$:
$\mathrm{F}_{R_1}(P, Q) = \mathrm{F}_{R_2}(P, Q)$. -/
theorem generalizedFidelity_bwGeodesic_inv_right_eq {P Q : Matrix n n ℂ}
    (hP : P.PosDef) (hQ : Q.PosDef) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    generalizedFidelity (bwGeodesic P Q⁻¹ t) P Q =
      generalizedFidelity (bwGeodesic Q P⁻¹ t) P Q := by
  set M := (1 - t) • (1 : Matrix n n ℂ) + t • TauCeti.geometricMean P⁻¹ Q⁻¹
  have hM : M.PosDef := posDef_one_sub_smul_add_smul (geometricMean_posDef hP.inv hQ.inv) ht
  rw [bwGeodesic_def P Q⁻¹ t, bwGeodesic_def Q P⁻¹ t, geometricMean_symm hQ.inv hP.inv]
  exact generalizedFidelity_conj_posDef_eq hP hQ hM

/-- Covariance along $R_1 = [\gamma_{P^{-1} Q}^{\mathrm{BW}}(t)]^{-1}$ and
$R_2 = [\gamma_{Q^{-1} P}^{\mathrm{BW}}(t)]^{-1}$ for $t \in [0, 1]$:
$\mathrm{F}_{R_1}(P, Q) = \mathrm{F}_{R_2}(P, Q)$. -/
theorem generalizedFidelity_bwGeodesic_inv_left_inv_eq {P Q : Matrix n n ℂ}
    (hP : P.PosDef) (hQ : Q.PosDef) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    generalizedFidelity (bwGeodesic P⁻¹ Q t)⁻¹ P Q =
      generalizedFidelity (bwGeodesic Q⁻¹ P t)⁻¹ P Q := by
  set N := (1 - t) • (1 : Matrix n n ℂ) + t • TauCeti.geometricMean P Q
  have hN : N.PosDef := posDef_one_sub_smul_add_smul (geometricMean_posDef hP hQ) ht
  have hR₁ : (bwGeodesic P⁻¹ Q t)⁻¹ = N⁻¹ * P * N⁻¹ := by
    rw [bwGeodesic_def, nonsing_inv_inv hP.isUnit, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
      nonsing_inv_inv hP.isUnit, ← Matrix.mul_assoc]
  have hR₂ : (bwGeodesic Q⁻¹ P t)⁻¹ = N⁻¹ * Q * N⁻¹ := by
    rw [bwGeodesic_def, nonsing_inv_inv hQ.isUnit, geometricMean_symm hQ hP, Matrix.mul_inv_rev,
      Matrix.mul_inv_rev, nonsing_inv_inv hQ.isUnit, ← Matrix.mul_assoc]
  rw [hR₁, hR₂]; exact generalizedFidelity_conj_posDef_eq hP hQ hN.inv

/-! ### 3. Affine-Invariant (Yellow) Paths and $x$-Polar Fidelities -/

private lemma sqrt_rpow_of_posDef {P : Matrix n n ℂ} (hP : P.PosDef) (x : ℝ) :
    CFC.sqrt (P ^ x) = P ^ (x / 2) := by
  rw [CFC.sqrt_eq_rpow, CFC.rpow_rpow P x _ hP.isStrictlyPositive]; congr 1; ring

private lemma inv_rpow_of_posDef {P : Matrix n n ℂ} (hP : P.PosDef) (x : ℝ) :
    (P ^ x)⁻¹ = P ^ (-x) := by
  rw [Matrix.nonsing_inv_eq_ringInverse, CFC.inverse_rpow P x hP.isStrictlyPositive]

private lemma inv_eq_rpow_neg_one_of_posDef {P : Matrix n n ℂ} (hP : P.PosDef) :
    P⁻¹ = P ^ (-1 : ℝ) := by
  calc P⁻¹ = (P ^ (1 : ℝ))⁻¹ := by rw [CFC.rpow_one P hP.posSemidef.nonneg]
    _ = P ^ (-1 : ℝ) := inv_rpow_of_posDef hP 1

private lemma rpow_half_mul_self_mul_rpow_half {P : Matrix n n ℂ} (hP : P.PosDef) (x : ℝ) :
    P ^ (x / 2) * P * P ^ (x / 2) = P ^ (x + 1) := by
  conv_lhs => arg 1; arg 2; rw [← CFC.rpow_one P hP.posSemidef.nonneg]
  rw [← CFC.rpow_add hP.isUnit, ← CFC.rpow_add hP.isUnit]; congr 1; ring

private lemma rpow_neg_half_of_posDef {P : Matrix n n ℂ} (hP : P.PosDef) :
    P ^ ((-1 : ℝ) / 2) = (CFC.sqrt P)⁻¹ := by
  rw [show (-1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, ← inv_rpow_of_posDef hP, ← CFC.sqrt_eq_rpow]

/-- Inversion equivariance $\gamma_{P^{-1} Q^{-1}}^{\mathrm{AI}}(t) =
[\gamma_{PQ}^{\mathrm{AI}}(t)]^{-1}$ of Affine-invariant geodesics. -/
theorem aiGeodesic_inv_inv {P Q : Matrix n n ℂ} (hP : P.PosDef) (hQ : Q.PosDef) (t : ℝ) :
    aiGeodesic P⁻¹ Q⁻¹ t = (aiGeodesic P Q t)⁻¹ := by
  rw [aiGeodesic_def, aiGeodesic_def, hP.weightedGeometricMean_inv hQ t]

/-- At the midpoint base $R = P^{-1} \# Q^{-1}$ of the inverted Affine-invariant geodesic,
$\mathrm{F}_R(P, Q) = \mathrm{F}^{\mathrm{M}}(P, Q)$. -/
theorem generalizedFidelity_geometricMean_inv {P Q : Matrix n n ℂ}
    (hP : P.PosDef) (hQ : Q.PosDef) :
    generalizedFidelity (TauCeti.geometricMean P⁻¹ Q⁻¹) P Q = (matsumotoFidelity P Q : ℂ) := by
  set R := TauCeti.geometricMean P⁻¹ Q⁻¹
  have hR : R.PosDef := geometricMean_posDef hP.inv hQ.inv
  have hSR : IsUnit (CFC.sqrt R) := isUnit_sqrt_of_posDef hR
  have hRR : CFC.sqrt R * CFC.sqrt R = R := CFC.sqrt_mul_sqrt_self R hR.posSemidef.nonneg
  have hRinv : R⁻¹ = TauCeti.geometricMean P Q := by
    rw [geometricMean_inv_inv hP.inv hQ.inv, nonsing_inv_inv hP.isUnit, nonsing_inv_inv hQ.isUnit]
  have hric : R * P * R = Q⁻¹ := by
    have h := geometricMean_riccati hP.inv hQ.inv; rwa [nonsing_inv_inv hP.isUnit] at h
  have hRQ_pos : (CFC.sqrt R * Q * CFC.sqrt R).PosDef :=
    posDef_conj_hermitian_isUnit hQ (isHermitian_sqrt R) hSR
  have hRPR_eq : CFC.sqrt R * P * CFC.sqrt R = (CFC.sqrt R * Q * CFC.sqrt R)⁻¹ := by
    symm; apply inv_eq_left_inv
    calc (CFC.sqrt R * P * CFC.sqrt R) * (CFC.sqrt R * Q * CFC.sqrt R) =
          ((CFC.sqrt R)⁻¹ * CFC.sqrt R) * (CFC.sqrt R * P * (CFC.sqrt R * CFC.sqrt R) * Q) *
            CFC.sqrt R := by
          rw [nonsing_inv_mul_self hSR, Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = (CFC.sqrt R)⁻¹ * ((CFC.sqrt R * CFC.sqrt R) * P * (CFC.sqrt R * CFC.sqrt R) * Q) *
            CFC.sqrt R := by simp only [Matrix.mul_assoc]
      _ = (CFC.sqrt R)⁻¹ * ((R * P * R) * Q) * CFC.sqrt R := by rw [hRR]
      _ = 1 := by
          rw [hric, nonsing_inv_mul_self hQ.isUnit, Matrix.mul_one, nonsing_inv_mul_self hSR]
  rw [generalizedFidelity_def, hRPR_eq, ← hRQ_pos.posSemidef.inv_sqrt, hRinv,
    Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    mul_nonsing_inv_self (isUnit_sqrt_of_posDef hRQ_pos), Matrix.one_mul,
    ofReal_matsumotoFidelity]

/-- Invariance along the inverted Affine-invariant geodesic
$R = \gamma_{P^{-1} Q^{-1}}^{\mathrm{AI}}(t)$:
$\mathrm{F}_R(P, Q) = \mathrm{F}^{\mathrm{M}}(P, Q)$ for all $t \in \mathbb{R}$. -/
theorem generalizedFidelity_aiGeodesic_inv {P Q : Matrix n n ℂ}
    (hP : P.PosDef) (hQ : Q.PosDef) (t : ℝ) :
    generalizedFidelity (aiGeodesic P⁻¹ Q⁻¹ t) P Q = (matsumotoFidelity P Q : ℂ) := by
  set R := aiGeodesic P⁻¹ Q⁻¹ t
  have hR : R.PosDef := by
    dsimp only [R]; rw [aiGeodesic_def]; exact hP.inv.weightedGeometricMean_posDef hQ.inv t
  refine generalizedFidelity_eq_matsumoto_of_mul_eq hP hQ hR ?_
  set Ph := P ^ ((1 : ℝ) / 2); set Pnh := P ^ (-((1 : ℝ) / 2))
  set S := Pnh * Q * Pnh
  have hPnh_pos : Pnh.PosDef := hP.rpow_posDef _
  have hS : S.PosDef := posDef_conj_hermitian_isUnit hQ hPnh_pos.isHermitian hPnh_pos.isUnit
  have hPh_nh : Ph * Pnh = 1 := by
    rw [← CFC.rpow_add hP.isUnit, add_neg_cancel, CFC.rpow_zero P hP.posSemidef.nonneg]
  have hPnh_h : Pnh * Ph = 1 := by
    rw [← CFC.rpow_add hP.isUnit, neg_add_cancel, CFC.rpow_zero P hP.posSemidef.nonneg]
  have hPP : Ph * Ph = P := by
    rw [← CFC.rpow_add hP.isUnit, add_halves, CFC.rpow_one P hP.posSemidef.nonneg]
  have hQ_eq : Ph * S * Ph = Q := by
    calc Ph * (Pnh * Q * Pnh) * Ph = (Ph * Pnh) * Q * (Pnh * Ph) := by
          simp only [Matrix.mul_assoc]
      _ = Q := by rw [hPh_nh, hPnh_h, Matrix.one_mul, Matrix.mul_one]
  have hSinv : S⁻¹ = Ph * Q⁻¹ * Ph := by
    apply inv_eq_right_inv
    calc (Pnh * Q * Pnh) * (Ph * Q⁻¹ * Ph) = Pnh * (Q * (Pnh * Ph) * Q⁻¹) * Ph := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [hPnh_h, Matrix.mul_one, mul_nonsing_inv_self hQ.isUnit, Matrix.mul_one, hPnh_h]
  have hR_eq : R = Pnh * S ^ (-t) * Pnh := by
    dsimp only [R]
    rw [aiGeodesic_def, Matrix.weightedGeometricMean_def,
      show P⁻¹ ^ ((1 : ℝ) / 2) = Pnh by rw [← hP.rpow_neg],
      show P⁻¹ ^ (-(1 : ℝ) / 2) = Ph by rw [← hP.rpow_neg]; congr 1; ring,
      ← hSinv, ← hS.rpow_neg t]
  have hprod : ∀ a b : ℝ, (Ph * S ^ a * Ph) * R * (Ph * S ^ b * Ph) =
      Ph * S ^ (a + -t + b) * Ph := fun a b ↦ by
    rw [hR_eq]
    calc (Ph * S ^ a * Ph) * (Pnh * S ^ (-t) * Pnh) * (Ph * S ^ b * Ph) =
          Ph * S ^ a * (Ph * Pnh) * S ^ (-t) * (Pnh * Ph) * S ^ b * Ph := by
          simp only [Matrix.mul_assoc]
      _ = Ph * S ^ (a + -t + b) * Ph := by
          rw [hPh_nh, hPnh_h, Matrix.mul_one, Matrix.mul_one, Matrix.mul_assoc Ph (S ^ a),
            ← CFC.rpow_add hS.isUnit, Matrix.mul_assoc Ph (S ^ (a + -t)),
            ← CFC.rpow_add hS.isUnit]
  have hP0 : Ph * S ^ (0 : ℝ) * Ph = P := by
    rw [CFC.rpow_zero S hS.posSemidef.nonneg, Matrix.mul_one, hPP]
  have hQ1 : Ph * S ^ (1 : ℝ) * Ph = Q := by rw [CFC.rpow_one S hS.posSemidef.nonneg, hQ_eq]
  rw [← hP0, ← hQ1, hprod 0 1, hprod 1 0, show (0 : ℝ) + -t + 1 = 1 + -t + 0 by ring]

/-- `Set.EqOn` form of invariance along $R = \gamma_{P^{-1} Q^{-1}}^{\mathrm{AI}}(t)$ on the
unit interval $[0, 1]$. -/
theorem eqOn_generalizedFidelity_aiGeodesic_inv {P Q : Matrix n n ℂ}
    (hP : P.PosDef) (hQ : Q.PosDef) :
    Set.EqOn (fun t ↦ generalizedFidelity (aiGeodesic P⁻¹ Q⁻¹ t) P Q)
      (fun _ ↦ (matsumotoFidelity P Q : ℂ)) (Set.Icc (0 : ℝ) 1) :=
  fun t _ ↦ generalizedFidelity_aiGeodesic_inv hP hQ t

/-- Parametrization of the Affine-invariant geodesic between $P$ and $P^{-1}$:
$\gamma_{P P^{-1}}^{\mathrm{AI}}(t) = P^{1 - 2t}$. -/
theorem aiGeodesic_self_inv_eq_rpow {P : Matrix n n ℂ} (hP : P.PosDef) (t : ℝ) :
    aiGeodesic P P⁻¹ t = P ^ (1 - 2 * t) := by
  have hmid : P ^ (-(1 : ℝ) / 2) * P⁻¹ * P ^ (-(1 : ℝ) / 2) = P ^ (-2 : ℝ) := by
    rw [inv_eq_rpow_neg_one_of_posDef hP, ← CFC.rpow_add hP.isUnit, ← CFC.rpow_add hP.isUnit]
    congr 1; ring
  rw [aiGeodesic_def, Matrix.weightedGeometricMean_def, hmid,
    CFC.rpow_rpow P (-2) t hP.isStrictlyPositive, ← CFC.rpow_add hP.isUnit,
    ← CFC.rpow_add hP.isUnit]; congr 1; ring

/-- Trace-square-root formula $\mathrm{F}_{P^x}(P, Q) =
\mathrm{Tr}[P^{(1 - x)/2} \sqrt{P^{x/2} Q P^{x/2}}]$ for base $P^x$. -/
theorem generalizedFidelity_rpow_left_eq_trace_sqrt {P : Matrix n n ℂ} (hP : P.PosDef)
    (Q : Matrix n n ℂ) (x : ℝ) :
    generalizedFidelity (P ^ x) P Q =
      (P ^ ((1 - x) / 2) * CFC.sqrt (P ^ (x / 2) * Q * P ^ (x / 2))).trace := by
  rw [generalizedFidelity_def, sqrt_rpow_of_posDef hP x, inv_rpow_of_posDef hP x,
    rpow_half_mul_self_mul_rpow_half hP x, sqrt_rpow_of_posDef hP (x + 1),
    ← CFC.rpow_add hP.isUnit, show (x + 1) / 2 + -x = (1 - x) / 2 by ring]

/-- Geometric-mean trace formula $\mathrm{F}_{P^x}(P, Q) =
\mathrm{Tr}[P^{(1 - x)/2} \# (P^{(1 + x)/4} Q P^{(1 + x)/4})]$ for base $P^x$. -/
theorem generalizedFidelity_rpow_left_eq_trace_geometricMean {P : Matrix n n ℂ} (hP : P.PosDef)
    (Q : Matrix n n ℂ) (x : ℝ) :
    generalizedFidelity (P ^ x) P Q =
      (TauCeti.geometricMean (P ^ ((1 - x) / 2))
        (P ^ ((1 + x) / 4) * Q * P ^ ((1 + x) / 4))).trace := by
  have hSA : CFC.sqrt (P ^ ((1 - x) / 2)) = P ^ ((1 - x) / 4) := by
    rw [sqrt_rpow_of_posDef hP]; congr 1; ring
  have hinvSA : Ring.inverse (CFC.sqrt (P ^ ((1 - x) / 2))) = P ^ (-(1 - x) / 4) := by
    rw [← Matrix.nonsing_inv_eq_ringInverse, hSA, inv_rpow_of_posDef hP]; congr 1; ring
  have hmid :
      P ^ (-(1 - x) / 4) * (P ^ ((1 + x) / 4) * Q * P ^ ((1 + x) / 4)) * P ^ (-(1 - x) / 4) =
        P ^ (x / 2) * Q * P ^ (x / 2) := by
    calc P ^ (-(1 - x) / 4) * (P ^ ((1 + x) / 4) * Q * P ^ ((1 + x) / 4)) * P ^ (-(1 - x) / 4) =
          (P ^ (-(1 - x) / 4) * P ^ ((1 + x) / 4)) * Q *
            (P ^ ((1 + x) / 4) * P ^ (-(1 - x) / 4)) := by simp only [Matrix.mul_assoc]
      _ = P ^ (x / 2) * Q * P ^ (x / 2) := by
          rw [← CFC.rpow_add hP.isUnit, ← CFC.rpow_add hP.isUnit,
            show -(1 - x) / 4 + (1 + x) / 4 = x / 2 by ring,
            show (1 + x) / 4 + -(1 - x) / 4 = x / 2 by ring]
  rw [generalizedFidelity_rpow_left_eq_trace_sqrt hP Q x, TauCeti.geometricMean_eq_sqrt_mul_mul,
    hinvSA, hSA, hmid,
    Matrix.trace_mul_comm (P ^ ((1 - x) / 4) * CFC.sqrt (P ^ (x / 2) * Q * P ^ (x / 2))),
    ← Matrix.mul_assoc, ← CFC.rpow_add hP.isUnit,
    show (1 - x) / 4 + (1 - x) / 4 = (1 - x) / 2 by ring]

/-- Trace-square-root formula $\mathrm{F}_{Q^x}(P, Q) =
\mathrm{Tr}[Q^{(1 - x)/2} \sqrt{Q^{x/2} P Q^{x/2}}]$ for base $Q^x$. -/
theorem generalizedFidelity_rpow_right_eq_trace_sqrt (P : Matrix n n ℂ) {Q : Matrix n n ℂ}
    (hQ : Q.PosDef) (x : ℝ) :
    generalizedFidelity (Q ^ x) P Q =
      (Q ^ ((1 - x) / 2) * CFC.sqrt (Q ^ (x / 2) * P * Q ^ (x / 2))).trace := by
  rw [generalizedFidelity_def, sqrt_rpow_of_posDef hQ x, inv_rpow_of_posDef hQ x,
    rpow_half_mul_self_mul_rpow_half hQ x, sqrt_rpow_of_posDef hQ (x + 1), Matrix.mul_assoc,
    ← CFC.rpow_add hQ.isUnit, show -x + (x + 1) / 2 = (1 - x) / 2 by ring, Matrix.trace_mul_comm]

/-- Geometric-mean trace formula $\mathrm{F}_{Q^x}(P, Q) =
\mathrm{Tr}[Q^{(1 - x)/2} \# (Q^{(1 + x)/4} P Q^{(1 + x)/4})]$ for base $Q^x$. -/
theorem generalizedFidelity_rpow_right_eq_trace_geometricMean (P : Matrix n n ℂ)
    {Q : Matrix n n ℂ} (hQ : Q.PosDef) (x : ℝ) :
    generalizedFidelity (Q ^ x) P Q =
      (TauCeti.geometricMean (Q ^ ((1 - x) / 2))
        (Q ^ ((1 + x) / 4) * P * Q ^ ((1 + x) / 4))).trace := by
  have hswap := generalizedFidelity_rpow_left_eq_trace_geometricMean hQ P x
  rwa [generalizedFidelity_rpow_left_eq_trace_sqrt hQ P x,
    ← generalizedFidelity_rpow_right_eq_trace_sqrt P hQ x] at hswap

/-- Generalized fidelity $\mathrm{F}_{P^x}(P, Q)$ is real-valued for positive definite $P$. -/
theorem im_generalizedFidelity_rpow_left {P : Matrix n n ℂ} (hP : P.PosDef)
    (Q : Matrix n n ℂ) (x : ℝ) : (generalizedFidelity (P ^ x) P Q).im = 0 := by
  rw [generalizedFidelity_rpow_left_eq_trace_geometricMean hP Q x]
  refine Complex.conj_eq_iff_im.mp ?_
  rw [← Complex.star_def, ← Matrix.trace_conjTranspose, Matrix.isHermitian_geometricMean.eq]

/-- Generalized fidelity $\mathrm{F}_{Q^x}(P, Q)$ is real-valued for positive definite $Q$. -/
theorem im_generalizedFidelity_rpow_right (P : Matrix n n ℂ) {Q : Matrix n n ℂ}
    (hQ : Q.PosDef) (x : ℝ) : (generalizedFidelity (Q ^ x) P Q).im = 0 := by
  rw [generalizedFidelity_rpow_right_eq_trace_geometricMean P hQ x]
  refine Complex.conj_eq_iff_im.mp ?_
  rw [← Complex.star_def, ← Matrix.trace_conjTranspose, Matrix.isHermitian_geometricMean.eq]

/-- Polar-factor representation $\mathrm{F}_{P^x}(P, Q) =
\mathrm{Tr}[P^{1/2} \mathrm{Pol}(P^{x/2} Q^{1/2}) Q^{1/2}]$ for base $P^x$. -/
theorem generalizedFidelity_rpow_left_eq_trace_polarFactor {P Q : Matrix n n ℂ}
    (hP : P.PosDef) (hQ : Q.PosDef) (x : ℝ) :
    generalizedFidelity (P ^ x) P Q =
      (CFC.sqrt P * polarFactor (P ^ (x / 2) * CFC.sqrt Q) * CFC.sqrt Q).trace := by
  have hPx : (P ^ x).PosDef := hP.rpow_posDef x
  have hpol := polarFactor_sqrt_conjTranspose_mul_left hQ hPx
  rw [polarFactor_sqrt_swap hQ hPx, sqrt_rpow_of_posDef hP x] at hpol
  rw [generalizedFidelity_rpow_left_eq_trace_sqrt hP Q x, ← hpol]
  set U := polarFactor (P ^ (x / 2) * CFC.sqrt Q)
  calc (P ^ ((1 - x) / 2) * (U * CFC.sqrt Q * P ^ (x / 2))).trace =
        (P ^ (x / 2) * (P ^ ((1 - x) / 2) * U * CFC.sqrt Q)).trace := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
    _ = (CFC.sqrt P * U * CFC.sqrt Q).trace := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← CFC.rpow_add hP.isUnit,
          show x / 2 + (1 - x) / 2 = (1 : ℝ) / 2 by ring, ← CFC.sqrt_eq_rpow]

/-- Polar-factor representation $\mathrm{F}_{Q^x}(P, Q) =
\mathrm{Tr}[P^{1/2} \mathrm{Pol}(P^{1/2} Q^{x/2}) Q^{1/2}]$ for base $Q^x$. -/
theorem generalizedFidelity_rpow_right_eq_trace_polarFactor {P Q : Matrix n n ℂ}
    (hP : P.PosDef) (hQ : Q.PosDef) (x : ℝ) :
    generalizedFidelity (Q ^ x) P Q =
      (CFC.sqrt P * polarFactor (CFC.sqrt P * Q ^ (x / 2)) * CFC.sqrt Q).trace := by
  have hQx : (Q ^ x).PosDef := hQ.rpow_posDef x
  have hpol := polarFactor_sqrt_conjTranspose_mul_right hP hQx
  rw [sqrt_rpow_of_posDef hQ x] at hpol
  rw [generalizedFidelity_rpow_right_eq_trace_sqrt P hQ x, ← hpol]
  set V := polarFactor (CFC.sqrt P * Q ^ (x / 2))
  calc (Q ^ ((1 - x) / 2) * (Q ^ (x / 2) * CFC.sqrt P * V)).trace =
        ((Q ^ ((1 - x) / 2) * Q ^ (x / 2)) * (CFC.sqrt P * V)).trace := by
          simp only [Matrix.mul_assoc]
    _ = ((CFC.sqrt P * V) * CFC.sqrt Q).trace := by
        rw [← CFC.rpow_add hQ.isUnit, show (1 - x) / 2 + x / 2 = (1 : ℝ) / 2 by ring,
          ← CFC.sqrt_eq_rpow, Matrix.trace_mul_comm]

/-- Combined polar-factor representations of $\mathrm{F}_{P^x}(P, Q)$ and
$\mathrm{F}_{Q^x}(P, Q)$. -/
theorem generalizedFidelity_rpow_eq_trace_polarFactor {P Q : Matrix n n ℂ}
    (hP : P.PosDef) (hQ : Q.PosDef) (x : ℝ) :
    generalizedFidelity (P ^ x) P Q =
        (CFC.sqrt P * polarFactor (P ^ (x / 2) * CFC.sqrt Q) * CFC.sqrt Q).trace ∧
      generalizedFidelity (Q ^ x) P Q =
        (CFC.sqrt P * polarFactor (CFC.sqrt P * Q ^ (x / 2)) * CFC.sqrt Q).trace :=
  ⟨generalizedFidelity_rpow_left_eq_trace_polarFactor hP hQ x,
    generalizedFidelity_rpow_right_eq_trace_polarFactor hP hQ x⟩

/-- At $x = 1$, $\mathrm{F}_{P^1}(P, Q)$ recovers Uhlmann fidelity. -/
theorem generalizedFidelity_rpow_left_one {P Q : Matrix n n ℂ} (hP : P.PosDef) (hQ : Q.PosDef) :
    generalizedFidelity (P ^ (1 : ℝ)) P Q = (uhlmannFidelity P Q : ℂ) := by
  rw [generalizedFidelity_rpow_left_eq_trace_polarFactor hP hQ 1, ← CFC.sqrt_eq_rpow,
    ← uhlmannFidelity_eq_trace_polarFactor hP hQ]

/-- At $x = 1$, $\mathrm{F}_{Q^1}(P, Q)$ recovers Uhlmann fidelity. -/
theorem generalizedFidelity_rpow_right_one {P Q : Matrix n n ℂ} (hP : P.PosDef) (hQ : Q.PosDef) :
    generalizedFidelity (Q ^ (1 : ℝ)) P Q = (uhlmannFidelity P Q : ℂ) := by
  rw [generalizedFidelity_rpow_right_eq_trace_polarFactor hP hQ 1, ← CFC.sqrt_eq_rpow,
    ← uhlmannFidelity_eq_trace_polarFactor hP hQ]

/-- At $x = 0$, $\mathrm{F}_{P^0}(P, Q)$ recovers Holevo fidelity. -/
theorem generalizedFidelity_rpow_left_zero {P Q : Matrix n n ℂ} (hP : P.PosDef) (hQ : Q.PosDef) :
    generalizedFidelity (P ^ (0 : ℝ)) P Q = (holevoFidelity P Q : ℂ) := by
  rw [generalizedFidelity_rpow_left_eq_trace_polarFactor hP hQ 0, zero_div,
    CFC.rpow_zero P hP.posSemidef.nonneg, Matrix.one_mul,
    polarFactor_of_posDef (posDef_sqrt_of_posDef hQ), ← holevoFidelity_eq_trace_one]

/-- At $x = 0$, $\mathrm{F}_{Q^0}(P, Q)$ recovers Holevo fidelity. -/
theorem generalizedFidelity_rpow_right_zero {P Q : Matrix n n ℂ} (hP : P.PosDef) (hQ : Q.PosDef) :
    generalizedFidelity (Q ^ (0 : ℝ)) P Q = (holevoFidelity P Q : ℂ) := by
  rw [generalizedFidelity_rpow_right_eq_trace_polarFactor hP hQ 0, zero_div,
    CFC.rpow_zero Q hQ.posSemidef.nonneg, Matrix.mul_one,
    polarFactor_of_posDef (posDef_sqrt_of_posDef hP), ← holevoFidelity_eq_trace_one]

/-- At $x = -1$, $\mathrm{F}_{P^{-1}}(P, Q)$ recovers Matsumoto fidelity. -/
theorem generalizedFidelity_rpow_left_neg_one {P Q : Matrix n n ℂ} (hP : P.PosDef)
    (hQ : Q.PosDef) : generalizedFidelity (P ^ (-1 : ℝ)) P Q = (matsumotoFidelity P Q : ℂ) := by
  rw [generalizedFidelity_rpow_left_eq_trace_polarFactor hP hQ (-1), rpow_neg_half_of_posDef hP,
    ← matsumotoFidelity_eq_trace_polarFactor hP hQ]

/-- At $x = -1$, $\mathrm{F}_{Q^{-1}}(P, Q)$ recovers Matsumoto fidelity. -/
theorem generalizedFidelity_rpow_right_neg_one {P Q : Matrix n n ℂ} (hP : P.PosDef)
    (hQ : Q.PosDef) : generalizedFidelity (Q ^ (-1 : ℝ)) P Q = (matsumotoFidelity P Q : ℂ) := by
  have hpol : polarFactor (CFC.sqrt P * (CFC.sqrt Q)⁻¹) =
      polarFactor ((CFC.sqrt P)⁻¹ * CFC.sqrt Q) := by
    have h := polarFactor_inv_sqrt hP hQ.inv
    rwa [← hQ.posSemidef.inv_sqrt, nonsing_inv_inv (isUnit_sqrt_of_posDef hQ)] at h
  rw [generalizedFidelity_rpow_right_eq_trace_polarFactor hP hQ (-1), rpow_neg_half_of_posDef hQ,
    hpol, ← matsumotoFidelity_eq_trace_polarFactor hP hQ]

/-- Recovery of Uhlmann, Holevo, and Matsumoto fidelities along $\gamma_{P P^{-1}}^{\mathrm{AI}}$
and $\gamma_{Q Q^{-1}}^{\mathrm{AI}}$ at $t = 0, 1/2, 1$. -/
theorem generalizedFidelity_aiGeodesic_self_inv_recoveries {P Q : Matrix n n ℂ}
    (hP : P.PosDef) (hQ : Q.PosDef) :
    generalizedFidelity (aiGeodesic P P⁻¹ 0) P Q = (uhlmannFidelity P Q : ℂ) ∧
    generalizedFidelity (aiGeodesic Q Q⁻¹ 0) P Q = (uhlmannFidelity P Q : ℂ) ∧
    generalizedFidelity (aiGeodesic P P⁻¹ (1 / 2)) P Q = (holevoFidelity P Q : ℂ) ∧
    generalizedFidelity (aiGeodesic Q Q⁻¹ (1 / 2)) P Q = (holevoFidelity P Q : ℂ) ∧
    generalizedFidelity (aiGeodesic P P⁻¹ 1) P Q = (matsumotoFidelity P Q : ℂ) ∧
    generalizedFidelity (aiGeodesic Q Q⁻¹ 1) P Q = (matsumotoFidelity P Q : ℂ) := by
  simp only [aiGeodesic_self_inv_eq_rpow hP, aiGeodesic_self_inv_eq_rpow hQ]
  norm_num [generalizedFidelity_rpow_left_one hP hQ, generalizedFidelity_rpow_right_one hP hQ,
    generalizedFidelity_rpow_left_zero hP hQ, generalizedFidelity_rpow_right_zero hP hQ,
    generalizedFidelity_rpow_left_neg_one hP hQ, generalizedFidelity_rpow_right_neg_one hP hQ]

/-- At $x = 1$, $\overline{\mathrm{F}}_1(P, Q)$ recovers Uhlmann fidelity. -/
theorem polarFidelity_one {P Q : Matrix n n ℂ} (hP : P.PosDef) (hQ : Q.PosDef) :
    polarFidelity 1 P Q = (uhlmannFidelity P Q : ℂ) := by
  rw [polarFidelity_def, generalizedFidelity_rpow_left_one hP hQ,
    generalizedFidelity_rpow_right_one hP hQ, add_self_div_two]

/-- At $x = 0$, $\overline{\mathrm{F}}_0(P, Q)$ recovers Holevo fidelity. -/
theorem polarFidelity_zero {P Q : Matrix n n ℂ} (hP : P.PosDef) (hQ : Q.PosDef) :
    polarFidelity 0 P Q = (holevoFidelity P Q : ℂ) := by
  rw [polarFidelity_def, generalizedFidelity_rpow_left_zero hP hQ,
    generalizedFidelity_rpow_right_zero hP hQ, add_self_div_two]

/-- At $x = -1$, $\overline{\mathrm{F}}_{-1}(P, Q)$ recovers Matsumoto fidelity. -/
theorem polarFidelity_neg_one {P Q : Matrix n n ℂ} (hP : P.PosDef) (hQ : Q.PosDef) :
    polarFidelity (-1) P Q = (matsumotoFidelity P Q : ℂ) := by
  rw [polarFidelity_def, generalizedFidelity_rpow_left_neg_one hP hQ,
    generalizedFidelity_rpow_right_neg_one hP hQ, add_self_div_two]

/-- The $x$-Polar fidelity $\overline{\mathrm{F}}_x(P, Q)$ is real for $x \in \mathbb{R}$. -/
theorem im_polarFidelity {P Q : Matrix n n ℂ} (hP : P.PosDef) (hQ : Q.PosDef) (x : ℝ) :
    (polarFidelity x P Q).im = 0 := by
  rw [polarFidelity_def]
  simp [im_generalizedFidelity_rpow_left hP Q x, im_generalizedFidelity_rpow_right P hQ x]

open scoped InnerProductSpace Matrix.Norms.Frobenius in
private lemma re_trace_sqrt_mul_unitary_mul_sqrt_le_uhlmann {P Q W : Matrix n n ℂ}
    (hP : P.PosDef) (hQ : Q.PosDef) (hW : W ∈ Matrix.unitaryGroup n ℂ) :
    (CFC.sqrt P * W * CFC.sqrt Q).trace.re ≤ uhlmannFidelity P Q := by
  have hWW : Wᴴ * W = 1 := by simpa [star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hW
  have hW_star : Wᴴ ∈ Matrix.unitaryGroup n ℂ := by
    simpa [star_eq_conjTranspose] using Unitary.star_mem hW
  set X := CFC.sqrt P - CFC.sqrt Q * Wᴴ
  have hnorm : ((‖X‖ ^ 2 : ℝ) : ℂ) = (X * Xᴴ).trace := by
    rw [← Matrix.trace_mul_comm, ← Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
  have hQQ : CFC.sqrt Q * Wᴴ * (W * CFC.sqrt Q) = Q := by
    rw [Matrix.mul_assoc (CFC.sqrt Q), ← Matrix.mul_assoc Wᴴ, hWW, Matrix.one_mul,
      CFC.sqrt_mul_sqrt_self Q hQ.posSemidef.nonneg]
  have hexp : X * Xᴴ =
      P + Q - CFC.sqrt P * W * CFC.sqrt Q - (CFC.sqrt P * W * CFC.sqrt Q)ᴴ := by
    simp only [X, conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose,
      (isHermitian_sqrt P).eq, (isHermitian_sqrt Q).eq]
    calc (CFC.sqrt P - CFC.sqrt Q * Wᴴ) * (CFC.sqrt P - W * CFC.sqrt Q) =
          CFC.sqrt P * CFC.sqrt P + CFC.sqrt Q * Wᴴ * (W * CFC.sqrt Q) -
            CFC.sqrt P * (W * CFC.sqrt Q) - CFC.sqrt Q * (Wᴴ * CFC.sqrt P) := by noncomm_ring
      _ = P + Q - CFC.sqrt P * W * CFC.sqrt Q - CFC.sqrt Q * (Wᴴ * CFC.sqrt P) := by
          rw [CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg, hQQ]; simp only [Matrix.mul_assoc]
  have hle := buresDistSq_le_frobenius_norm_sq hP hQ hW_star
  have hre := (Complex.ofReal_re (‖X‖ ^ 2)).symm.trans (congrArg Complex.re hnorm)
  rw [hexp, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_conjTranspose] at hre
  simp only [Complex.sub_re, Complex.star_def, Complex.conj_re] at hre
  rw [buresDistSq_def, hre] at hle; linarith

/-- Holevo fidelity is bounded above by Uhlmann fidelity:
$\mathrm{F}^{\mathrm{H}}(P, Q) \le \mathrm{F}^{\mathrm{U}}(P, Q)$. -/
theorem holevoFidelity_le_uhlmannFidelity {P Q : Matrix n n ℂ}
    (hP : P.PosDef) (hQ : Q.PosDef) : holevoFidelity P Q ≤ uhlmannFidelity P Q := by
  have h := re_trace_sqrt_mul_unitary_mul_sqrt_le_uhlmann hP hQ (Matrix.unitaryGroup n ℂ).one_mem
  rwa [Matrix.mul_one, ← holevoFidelity_def] at h

private lemma conjugate_le_of_isHermitian {m' : Type*} [Fintype m']
    {A B C : Matrix m' m' ℂ} (hC : C.IsHermitian) (hab : A ≤ B) :
    C * A * C ≤ C * B * C := by
  rw [Matrix.le_iff] at hab ⊢
  have hsub : C * B * C - C * A * C = C * (B - A) * Cᴴ := by
    rw [hC.eq, Matrix.mul_sub, Matrix.sub_mul]
  exact hsub ▸ hab.mul_mul_conjTranspose_same C

private lemma weightedGeometricMean_half_le_one_of_holevoSandwich_le_one
    {m' : Type*} [Fintype m'] [DecidableEq m'] {P Q : Matrix m' m' ℂ}
    (hP : P.PosDef) (hQ : Q.PosDef)
    (hle : P ^ (1 / 4 : ℝ) * Q ^ (1 / 2 : ℝ) * P ^ (1 / 4 : ℝ) ≤ 1) :
    Matrix.weightedGeometricMean (1 / 2) P Q ≤ 1 := by
  have hPn4 := hP.rpow_posDef (-(1 / 4 : ℝ))
  have hc1 := conjugate_le_of_isHermitian hPn4.isHermitian hle
  have hlhs1 : P ^ (-(1 / 4 : ℝ)) * (P ^ (1 / 4 : ℝ) * Q ^ (1 / 2 : ℝ) * P ^ (1 / 4 : ℝ)) *
      P ^ (-(1 / 4 : ℝ)) = Q ^ (1 / 2 : ℝ) := by
    calc _ = (P ^ (-(1 / 4 : ℝ)) * P ^ (1 / 4 : ℝ)) * Q ^ (1 / 2 : ℝ) *
          (P ^ (1 / 4 : ℝ) * P ^ (-(1 / 4 : ℝ))) := by simp only [Matrix.mul_assoc]
      _ = Q ^ (1 / 2 : ℝ) := by
          rw [← CFC.rpow_add hP.isUnit, ← CFC.rpow_add hP.isUnit, neg_add_cancel, add_neg_cancel,
            CFC.rpow_zero P hP.posSemidef.nonneg, Matrix.one_mul, Matrix.mul_one]
  have hrhs1 : P ^ (-(1 / 4 : ℝ)) * 1 * P ^ (-(1 / 4 : ℝ)) = P ^ (-(1 / 2 : ℝ)) := by
    rw [Matrix.mul_one, ← CFC.rpow_add hP.isUnit]; congr 1; ring
  rw [hlhs1, hrhs1] at hc1
  have hfur := (hP.rpow_posDef (-(1 / 2 : ℝ))).furuta_inequality (hQ.rpow_posDef (1 / 2 : ℝ))
    hc1 (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 2)
  have hPnh_1 : (P ^ (-(1 / 2 : ℝ))) ^ ((2 : ℝ) / 2) = P ^ (-(1 / 2 : ℝ)) := by
    rw [show (2 : ℝ) / 2 = 1 by norm_num,
      CFC.rpow_one _ (hP.rpow_posDef (-(1 / 2 : ℝ))).posSemidef.nonneg]
  have hQh_2 : (Q ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = Q := by
    rw [CFC.rpow_rpow Q (1 / 2) 2 hQ.isStrictlyPositive,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, CFC.rpow_one Q hQ.posSemidef.nonneg]
  have hPnh_3 : (P ^ (-(1 / 2 : ℝ))) ^ (1 + (2 : ℝ)) = P ^ (-(3 / 2 : ℝ)) := by
    rw [CFC.rpow_rpow P (-(1 / 2)) (1 + 2) hP.isStrictlyPositive]; congr 1; ring
  rw [hPnh_1, hQh_2, hPnh_3, show (1 + (2 : ℝ)) / (2 + 2) = 3 / 4 by norm_num] at hfur
  have hmid : (P ^ (-(1 / 2 : ℝ)) * Q * P ^ (-(1 / 2 : ℝ))).PosDef :=
    posDef_conj_hermitian_isUnit hQ (hP.rpow_posDef (-(1 / 2 : ℝ))).isHermitian
      (hP.rpow_posDef (-(1 / 2 : ℝ))).isUnit
  have hlh := (hmid.rpow_posDef (3 / 4 : ℝ)).posSemidef.rpow_le_rpow_of_mem_Icc_zero_one
    (⟨by norm_num, by norm_num⟩ : (2 / 3 : ℝ) ∈ Set.Icc (0 : ℝ) 1) hfur
  rw [CFC.rpow_rpow _ (3 / 4) (2 / 3) hmid.isStrictlyPositive,
    CFC.rpow_rpow P (-(3 / 2)) (2 / 3) hP.isStrictlyPositive,
    show (3 / 4 : ℝ) * (2 / 3) = 1 / 2 by norm_num,
    show -(3 / 2 : ℝ) * (2 / 3) = -1 by norm_num] at hlh
  have hc2 := conjugate_le_of_isHermitian (hP.rpow_posDef (1 / 2 : ℝ)).isHermitian hlh
  have hrhs2 : P ^ (1 / 2 : ℝ) * P ^ (-1 : ℝ) * P ^ (1 / 2 : ℝ) = 1 := by
    rw [← CFC.rpow_add hP.isUnit, ← CFC.rpow_add hP.isUnit,
      show (1 / 2 : ℝ) + -1 + 1 / 2 = 0 by ring, CFC.rpow_zero P hP.posSemidef.nonneg]
  rw [hrhs2] at hc2
  simpa only [Matrix.weightedGeometricMean_def, neg_div] using hc2

private def compMat {m : ℕ} (k : ℕ) (A : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin k ↪o Fin m) (Fin k ↪o Fin m) ℂ :=
  Matrix.of fun I J ↦ (A.submatrix I J).det

private lemma compMat_diagonal {m : ℕ} (k : ℕ) [DecidableEq (Fin k ↪o Fin m)] (d : Fin m → ℂ) :
    compMat k (diagonal d) = diagonal (fun I : Fin k ↪o Fin m ↦ ∏ i : Fin k, d (I i)) := by
  ext I J
  change (diagonal d |>.submatrix I J).det = _
  by_cases hIJ : I = J
  · subst hIJ; rw [diagonal_apply_eq, submatrix_diagonal _ _ I.injective, det_diagonal]; rfl
  · rw [diagonal_apply_ne _ hIJ]
    have hne : ∃ i : Fin k, I i ∉ Set.range J := by
      by_contra h; push Not at h
      have hcard : (Finset.univ.image I).card = (Finset.univ.image J).card := by
        rw [Finset.card_image_of_injective _ I.injective,
          Finset.card_image_of_injective _ J.injective]
      have hsub : Finset.univ.image I ⊆ Finset.univ.image J := fun x hx ↦ by
        rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
        rcases h i with ⟨j, hj⟩; exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩
      have heq := Finset.eq_of_subset_of_card_le hsub hcard.ge
      exact hIJ (OrderEmbedding.eq_of_range_eq (by ext x; simpa using congrArg (x ∈ ·) heq))
    rcases hne with ⟨i, hi⟩
    exact det_eq_zero_of_row_eq_zero i fun j ↦ diagonal_apply_ne d fun heq ↦ hi ⟨j, heq.symm⟩

private lemma compMat_one {m : ℕ} (k : ℕ) [DecidableEq (Fin k ↪o Fin m)] :
    compMat k (1 : Matrix (Fin m) (Fin m) ℂ) = 1 := by
  rw [← diagonal_one, compMat_diagonal]
  ext I J
  by_cases h : I = J
  · subst h; simp
  · simp [h]

private lemma compMat_conjTranspose {m : ℕ} (k : ℕ) (A : Matrix (Fin m) (Fin m) ℂ) :
    (compMat k A)ᴴ = compMat k Aᴴ := by
  ext I J
  simp only [compMat, conjTranspose_apply, Matrix.of_apply, ← conjTranspose_submatrix,
    det_conjTranspose]

private lemma compMat_mul {m : ℕ} (k : ℕ) (A B : Matrix (Fin m) (Fin m) ℂ) :
    compMat k (A * B) = compMat k A * compMat k B := by
  ext I J
  rw [show compMat k (A * B) I J = ((A * B).submatrix I J).det from rfl, Matrix.mul_apply,
    submatrix_mul A B I id J Function.bijective_id, det_mul_eq_sum_prod_mul_det_submatrix]
  have hzero : ∀ f : Fin k → Fin m, ¬ Function.Injective f →
      (∏ i, (A.submatrix I id) i (f i)) * ((B.submatrix id J).submatrix f id).det = 0 := by
    intro f hf; obtain ⟨i₁, i₂, hfeq, hne⟩ := Function.not_injective_iff.mp hf
    rw [det_zero_of_row_eq hne (by ext j; simp [hfeq]), mul_zero]
  rw [← Finset.sum_filter_of_ne (p := fun f : Fin k → Fin m ↦ Function.Injective f)
    (fun f _ hne ↦ by by_contra h; exact hne (hzero f h))]
  have hbij : ∑ p : (Fin k ↪o Fin m) × Equiv.Perm (Fin k),
        (∏ i, (A.submatrix I id) i ((p.1 : Fin k → Fin m) (p.2 i))) *
          ((B.submatrix id J).submatrix ((p.1 : Fin k → Fin m) ∘ p.2) id).det =
      ∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin m ↦ Function.Injective f),
        (∏ i, (A.submatrix I id) i (f i)) * ((B.submatrix id J).submatrix f id).det := by
    refine Finset.sum_bij (fun p _ ↦ (p.1 : Fin k → Fin m) ∘ p.2)
      (fun p _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.1.injective.comp p.2.injective⟩)
      ?_ ?_ (fun _ _ ↦ rfl)
    · rintro ⟨K₁, σ₁⟩ _ ⟨K₂, σ₂⟩ _ hfun
      have hrange : Set.range (K₁ : Fin k → Fin m) = Set.range (K₂ : Fin k → Fin m) := by
        have hr : ∀ (K : Fin k ↪o Fin m) (σ : Equiv.Perm (Fin k)),
            Set.range ((K : Fin k → Fin m) ∘ σ) = Set.range (K : Fin k → Fin m) := fun K σ ↦ by
          rw [Set.range_comp, σ.range_eq_univ, Set.image_univ]
        rw [← hr K₁ σ₁, ← hr K₂ σ₂, hfun]
      have hK : K₁ = K₂ := OrderEmbedding.eq_of_range_eq hrange
      subst hK
      exact Prod.ext rfl (Equiv.ext fun i ↦ K₁.injective (congrFun hfun i))
    · intro f hf
      have hfinj : Function.Injective f := (Finset.mem_filter.mp hf).2
      let s : Finset (Fin m) := Finset.univ.image f
      have hs : s.card = k := by rw [Finset.card_image_of_injective _ hfinj, Finset.card_fin]
      let e : Fin k ≃o s := s.orderIsoOfFin hs
      let g : Fin k → Fin k := fun i ↦ e.symm ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩
      have hg_inj : Function.Injective g := fun i j hij ↦ by
        have h1 := congrArg (fun x ↦ (e x : Fin m)) hij
        simp only [g, OrderIso.apply_symm_apply] at h1; exact hfinj h1
      refine ⟨(s.orderEmbOfFin hs, Equiv.ofBijective g ⟨hg_inj,
        Finite.injective_iff_surjective.mp hg_inj⟩), Finset.mem_univ _, ?_⟩
      ext i
      have hi : s.orderEmbOfFin hs (g i) = f i := by
        rw [← Finset.coe_orderIsoOfFin_apply s hs (g i)]
        exact congrArg Subtype.val
          (e.apply_symm_apply ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩)
      exact congrArg Fin.val hi
  rw [← hbij, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  change _ = (A.submatrix I K).det * (B.submatrix K J).det
  rw [← det_transpose (A.submatrix I K), det_apply', Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hsubB : (B.submatrix id J).submatrix (K ∘ σ) id = (B.submatrix K J).submatrix σ id := by
    ext i j; rfl
  rw [hsubB, det_permute]; simp only [submatrix_apply, transpose_apply, id_eq]; ring

private lemma exists_unitary_diag_eigenvalues₀_local {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    (hA : A.IsHermitian) :
    ∃ U : Matrix (Fin m) (Fin m) ℂ, U ∈ unitaryGroup (Fin m) ℂ ∧
      A = U * diagonal (fun i : Fin m ↦
        (hA.eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm i) : ℂ)) * Uᴴ := by
  let e : Fin m ≃ Fin m := (Fin.castOrderIso (Fintype.card_fin m).symm).toEquiv.trans
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m))))
  let P : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j ↦ if i = e j then 1 else 0
  have hP_unit : P ∈ unitaryGroup (Fin m) ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
    ext i j; simp only [Matrix.mul_apply, conjTranspose_apply, P, Matrix.of_apply]
    rw [Finset.sum_eq_single (e.symm j)]
    · by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    · intro b _ hb; simp [show j ≠ e b from fun h ↦ hb (e.symm_apply_eq.mpr h).symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  let U₀ : Matrix (Fin m) (Fin m) ℂ := hA.eigenvectorUnitary
  refine ⟨U₀ * P, Submonoid.mul_mem _ hA.eigenvectorUnitary.2 hP_unit, ?_⟩
  have hP_diag : P * diagonal (fun i : Fin m ↦
        (hA.eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm i) : ℂ)) * Pᴴ =
      diagonal (fun i : Fin m ↦ (hA.eigenvalues i : ℂ)) := by
    ext i j; simp only [Matrix.mul_apply, diagonal_apply, conjTranspose_apply, P, Matrix.of_apply]
    rw [Finset.sum_eq_single (e.symm j)]
    · rw [Finset.sum_eq_single (e.symm i)]
      · by_cases hij : i = j
        · subst hij; simp only [Equiv.apply_symm_apply, ↓reduceIte, mul_one, star_one]
          simpa [e] using (hA.eigenvalues_apply_equivOfCardEq
            (Fin.cast (Fintype.card_fin m).symm (e.symm i))).symm
        · simp [hij, show e.symm i ≠ e.symm j from fun h ↦ hij (e.symm.injective h)]
      · intro a _ ha; simp [show i ≠ e a from fun h ↦ ha (e.symm_apply_eq.mpr h).symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro b _ hb; simp [show j ≠ e b from fun h ↦ hb (e.symm_apply_eq.mpr h).symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hspec : A = U₀ * diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) * U₀ᴴ := by
    have h0 := hA.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at h0; exact h0
  conv_lhs => rw [hspec]
  rw [← hP_diag, conjTranspose_mul]; simp only [Matrix.mul_assoc]

private lemma compMat_mem_unitaryGroup {m : ℕ} (k : ℕ) [DecidableEq (Fin k ↪o Fin m)]
    {U : Matrix (Fin m) (Fin m) ℂ} (hU : U ∈ unitaryGroup (Fin m) ℂ) :
    compMat k U ∈ unitaryGroup (Fin k ↪o Fin m) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, compMat_conjTranspose, ← compMat_mul,
    show U * Uᴴ = 1 by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU, compMat_one]

private lemma compMat_spectral_diag {m : ℕ} (k : ℕ) [DecidableEq (Fin k ↪o Fin m)]
    {A U : Matrix (Fin m) (Fin m) ℂ} (d : Fin m → ℝ)
    (hspec : A = U * diagonal (fun i : Fin m ↦ (d i : ℂ)) * Uᴴ) :
    compMat k A = compMat k U *
      diagonal (fun I : Fin k ↪o Fin m ↦ ((∏ i : Fin k, d (I i) : ℝ) : ℂ)) *
      (compMat k U)ᴴ := by
  conv_lhs => rw [hspec]
  rw [compMat_mul, compMat_mul, ← compMat_conjTranspose, compMat_diagonal]
  have hdiag : diagonal (fun I : Fin k ↪o Fin m ↦ ∏ i : Fin k, (d (I i) : ℂ)) =
      diagonal (fun I : Fin k ↪o Fin m ↦ ((∏ i : Fin k, d (I i) : ℝ) : ℂ)) := by
    congr 1; ext I; exact (Complex.ofReal_prod Finset.univ (fun i ↦ d (I i))).symm
  rw [hdiag]

private lemma compMat_posDef {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ} (hA : A.PosDef) (k : ℕ) :
    (compMat k A).PosDef := by
  classical
  obtain ⟨U, hU, hspec⟩ := exists_unitary_diag_eigenvalues₀_local hA.isHermitian
  rw [compMat_spectral_diag k _ hspec]
  let CU : unitaryGroup (Fin k ↪o Fin m) ℂ := ⟨compMat k U, compMat_mem_unitaryGroup k hU⟩
  have hCU_star : IsUnit (compMat k U)ᴴ := by
    rw [← star_eq_conjTranspose]; exact (Unitary.isUnit_coe (U := CU)).star
  have hdiag : (diagonal (fun I : Fin k ↪o Fin m ↦
      ((∏ i : Fin k, hA.isHermitian.eigenvalues₀
        (Fin.cast (Fintype.card_fin m).symm (I i)) : ℝ) : ℂ))).PosDef :=
    PosDef.diagonal fun I ↦ Complex.pos_iff.mpr ⟨by
      rw [Complex.ofReal_re]
      refine Finset.prod_pos fun i _ ↦ ?_
      have h := hA.eigenvalues_pos (Fintype.equivOfCardEq
        (Fintype.card_fin (Fintype.card (Fin m))) (Fin.cast (Fintype.card_fin m).symm (I i)))
      rwa [hA.isHermitian.eigenvalues_apply_equivOfCardEq] at h, by rw [Complex.ofReal_im]⟩
  have heq : compMat k U * diagonal (fun I : Fin k ↪o Fin m ↦
        ((∏ i : Fin k, hA.isHermitian.eigenvalues₀
          (Fin.cast (Fintype.card_fin m).symm (I i)) : ℝ) : ℂ)) * (compMat k U)ᴴ =
      (compMat k U)ᴴᴴ * diagonal (fun I : Fin k ↪o Fin m ↦
        ((∏ i : Fin k, hA.isHermitian.eigenvalues₀
          (Fin.cast (Fintype.card_fin m).symm (I i)) : ℝ) : ℂ)) * (compMat k U)ᴴ := by
    rw [conjTranspose_conjTranspose]
  rw [heq]
  exact hdiag.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hCU_star)

private lemma compMat_rpow {m : ℕ} (k : ℕ) [DecidableEq (Fin k ↪o Fin m)]
    {A : Matrix (Fin m) (Fin m) ℂ} (hA : A.PosDef) (t : ℝ) :
    compMat k (A ^ t) = (compMat k A) ^ t := by
  obtain ⟨U, hU, hspec⟩ := exists_unitary_diag_eigenvalues₀_local hA.isHermitian
  set d : Fin m → ℝ := fun i ↦ hA.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm i)
  have hd_nn : ∀ i, 0 ≤ d i := fun i ↦ hA.posSemidef.eigenvalues₀_nonneg _
  have hD : (diagonal (fun i ↦ (d i : ℂ))).PosSemidef :=
    PosSemidef.diagonal fun i ↦ Complex.nonneg_iff.mpr ⟨by simpa using hd_nn i, by simp⟩
  have hCD : (diagonal (fun I : Fin k ↪o Fin m ↦ ((∏ i : Fin k, d (I i) : ℝ) : ℂ))).PosSemidef :=
    PosSemidef.diagonal fun I ↦ Complex.nonneg_iff.mpr
      ⟨by rw [Complex.ofReal_re]; exact Finset.prod_nonneg fun i _ ↦ hd_nn _,
        by rw [Complex.ofReal_im]⟩
  have hrpow1 : (diagonal (fun i ↦ (d i : ℂ))) ^ t =
      diagonal (fun i ↦ ((d i ^ t : ℝ) : ℂ)) := by
    simpa using Matrix.rpow_diagonal_ofReal (𝕜 := ℂ) hd_nn t
  have hrpow2 : (diagonal (fun I : Fin k ↪o Fin m ↦ ((∏ i : Fin k, d (I i) : ℝ) : ℂ))) ^ t =
      diagonal (fun I : Fin k ↪o Fin m ↦ (((∏ i : Fin k, d (I i)) ^ t : ℝ) : ℂ)) := by
    simpa using Matrix.rpow_diagonal_ofReal (𝕜 := ℂ)
      (fun I ↦ Finset.prod_nonneg fun i _ ↦ hd_nn _) t
  have hAr : A ^ t = U * diagonal (fun i ↦ ((d i ^ t : ℝ) : ℂ)) * Uᴴ := by
    conv_lhs => rw [hspec]
    rw [hD.rpow_unitary_conj hU, hrpow1]
  rw [compMat_spectral_diag k (fun i ↦ d i ^ t) hAr, compMat_spectral_diag k d hspec,
    hCD.rpow_unitary_conj (compMat_mem_unitaryGroup k hU), hrpow2]
  have hfn : (fun I : Fin k ↪o Fin m ↦ ((∏ i : Fin k, d (I i) ^ t : ℝ) : ℂ)) =
      fun I : Fin k ↪o Fin m ↦ (((∏ i : Fin k, d (I i)) ^ t : ℝ) : ℂ) := by
    ext I; rw [Real.finsetProd_rpow _ _ (fun i _ ↦ hd_nn _)]
  rw [hfn]

open scoped Matrix.Norms.L2Operator in
private lemma l2_opNorm_compMat {m k : ℕ} [DecidableEq (Fin k ↪o Fin m)]
    {A : Matrix (Fin m) (Fin m) ℂ} (hA : A.PosSemidef) (hk : k ≤ m) :
    ‖compMat k A‖ =
      ∏ j : Fin k, hA.isHermitian.eigenvalues₀
        (Fin.castLE (by simpa [Fintype.card_fin] using hk) j) := by
  obtain ⟨U, hU, hspec⟩ := exists_unitary_diag_eigenvalues₀_local hA.isHermitian
  set d : Fin m → ℝ := fun i ↦ hA.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm i)
  have hd_nn : ∀ i, 0 ≤ d i := fun i ↦ hA.eigenvalues₀_nonneg _
  let CU : unitaryGroup (Fin k ↪o Fin m) ℂ := ⟨compMat k U, compMat_mem_unitaryGroup k hU⟩
  rw [compMat_spectral_diag k d hspec, show compMat k U = (CU : Matrix _ _ ℂ) from rfl,
    ← star_eq_conjTranspose, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
    CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]
  change _ = ∏ j : Fin k, d (Fin.castLE hk j)
  refine le_antisymm ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg (Finset.prod_nonneg fun i _ ↦ hd_nn _)).mpr fun I ↦ ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (Finset.prod_nonneg fun i _ ↦ hd_nn _)]
    refine Finset.prod_le_prod₀ (fun i _ ↦ hd_nn (I i)) fun i _ ↦
      hA.isHermitian.eigenvalues₀_antitone ?_
    change (i : ℕ) ≤ (I i : ℕ)
    have hle : ∀ r : ℕ, ∀ (hr : r < k), r ≤ (I ⟨r, hr⟩ : ℕ) := by
      intro r; induction r with
      | zero => intro _; exact Nat.zero_le _
      | succ r ih =>
          intro hr
          have hlt : (I ⟨r, Nat.lt_of_succ_lt hr⟩ : ℕ) < (I ⟨r + 1, hr⟩ : ℕ) :=
            I.lt_iff_lt.mpr (by simp)
          exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (Nat.lt_of_succ_lt hr)) hlt)
    exact hle i.val i.isLt
  · have hle := norm_le_pi_norm (fun I : Fin k ↪o Fin m ↦ ((∏ i : Fin k, d (I i) : ℝ) : ℂ))
      (Fin.castLEOrderEmb hk)
    rwa [Complex.norm_real, Real.norm_of_nonneg (Finset.prod_nonneg fun i _ ↦ hd_nn _)] at hle

open scoped Matrix.Norms.L2Operator in
private lemma re_trace_geometricMean_le_holevoSandwich_fin {m : ℕ}
    {P Q : Matrix (Fin m) (Fin m) ℂ} (hP : P.PosDef) (hQ : Q.PosDef) :
    (Matrix.weightedGeometricMean (1 / 2) P Q).trace.re ≤
      (P ^ (1 / 4 : ℝ) * Q ^ (1 / 2 : ℝ) * P ^ (1 / 4 : ℝ)).trace.re := by
  classical
  set A := Matrix.weightedGeometricMean (1 / 2) P Q
  set B := P ^ (1 / 4 : ℝ) * Q ^ (1 / 2 : ℝ) * P ^ (1 / 4 : ℝ)
  have hA : A.PosDef := hP.weightedGeometricMean_posDef hQ (1 / 2)
  have hB : B.PosDef := posDef_conj_hermitian_isUnit (hQ.rpow_posDef (1 / 2))
    (hP.rpow_posDef (1 / 4)).isHermitian (hP.rpow_posDef (1 / 4)).isUnit
  have hPdet : 0 < P.det.re := (RCLike.pos_iff.mp hP.det_pos).1
  have hdet : A.det = B.det := by
    dsimp only [A, B]
    rw [hP.det_weightedGeometricMean hQ (1 / 2), det_mul, det_mul,
      hP.posSemidef.det_rpow, hQ.posSemidef.det_rpow]
    simp only [RCLike.re_eq_complex_re]
    have hre_eq : P.det.re ^ (1 - 1 / 2 : ℝ) * Q.det.re ^ (1 / 2 : ℝ) =
        P.det.re ^ (1 / 4 : ℝ) * Q.det.re ^ (1 / 2 : ℝ) * P.det.re ^ (1 / 4 : ℝ) := by
      calc P.det.re ^ (1 - 1 / 2 : ℝ) * Q.det.re ^ (1 / 2 : ℝ)
          = (P.det.re ^ (1 / 4 : ℝ) * P.det.re ^ (1 / 4 : ℝ)) * Q.det.re ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_add hPdet]; congr 2; ring
        _ = P.det.re ^ (1 / 4 : ℝ) * Q.det.re ^ (1 / 2 : ℝ) * P.det.re ^ (1 / 4 : ℝ) := by ring
    exact_mod_cast hre_eq
  have hcomp_le : ∀ k, k ≤ m → ‖compMat k A‖ ≤ ‖compMat k B‖ := fun k hk ↦ by
    let Pk := compMat k P
    let Qk := compMat k Q
    have hPk : Pk.PosDef := compMat_posDef hP k
    have hQk : Qk.PosDef := compMat_posDef hQ k
    have hmid_P : (P ^ (-(1 : ℝ) / 2) * Q * P ^ (-(1 : ℝ) / 2)).PosDef :=
      posDef_conj_hermitian_isUnit hQ (hP.rpow_posDef (-(1 : ℝ) / 2)).isHermitian
        (hP.rpow_posDef (-(1 : ℝ) / 2)).isUnit
    have hcompA : compMat k A = Matrix.weightedGeometricMean (1 / 2) Pk Qk := by
      dsimp only [A, Pk, Qk]
      rw [Matrix.weightedGeometricMean_def, Matrix.weightedGeometricMean_def, compMat_mul,
        compMat_mul, compMat_rpow k hP, compMat_rpow k hmid_P, compMat_mul, compMat_mul,
        compMat_rpow k hP]
    have hcompB : compMat k B = Pk ^ (1 / 4 : ℝ) * Qk ^ (1 / 2 : ℝ) * Pk ^ (1 / 4 : ℝ) := by
      dsimp only [B, Pk, Qk]
      rw [compMat_mul, compMat_mul, compMat_rpow k hP, compMat_rpow k hQ]
    rw [hcompA, hcompB]
    set Rk := Pk ^ (1 / 4 : ℝ) * Qk ^ (1 / 2 : ℝ) * Pk ^ (1 / 4 : ℝ)
    have hRk : Rk.PosDef := posDef_conj_hermitian_isUnit (hQk.rpow_posDef (1 / 2))
      (hPk.rpow_posDef (1 / 4)).isHermitian (hPk.rpow_posDef (1 / 4)).isUnit
    have hne : Nonempty (Fin k ↪o Fin m) := ⟨Fin.castLEOrderEmb hk⟩
    have hRk_ne : Rk ≠ 0 := fun h0 ↦ by
      have hmul := Matrix.mul_nonsing_inv Rk ((Matrix.isUnit_iff_isUnit_det Rk).mp hRk.isUnit)
      rw [h0, Matrix.zero_mul] at hmul; exact zero_ne_one hmul
    set α : ℝ := ‖Rk‖
    have hα_pos : 0 < α := norm_pos_iff.mpr hRk_ne
    have hnorm_smul : ∀ {c : ℝ} (hc : 0 ≤ c) (X : Matrix (Fin k ↪o Fin m) (Fin k ↪o Fin m) ℂ),
        ‖c • X‖ = c * ‖X‖ := fun {c} hc X ↦ by
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ), norm_smul, RCLike.norm_ofReal, abs_of_nonneg hc]
    have hRk_scaled : α⁻¹ • Rk ≤ 1 := by
      rw [← (hRk.smul (inv_pos.mpr hα_pos)).posSemidef.l2_opNorm_le_one_iff,
        hnorm_smul (inv_nonneg.mpr hα_pos.le), inv_mul_cancel₀ hα_pos.ne']
    have hc_pow : ((α⁻¹ ^ 2 : ℝ) ^ (1 / 2 : ℝ)) = α⁻¹ := by
      rw [← Real.sqrt_eq_rpow, sq, Real.sqrt_mul_self (inv_nonneg.mpr hα_pos.le)]
    have hsand_scaled :
        Pk ^ (1 / 4 : ℝ) * ((α⁻¹ ^ 2 : ℝ) • Qk) ^ (1 / 2 : ℝ) * Pk ^ (1 / 4 : ℝ) ≤ 1 := by
      rw [hQk.smul_rpow (sq_pos_of_pos (inv_pos.mpr hα_pos)) (1 / 2), hc_pow,
        Matrix.mul_smul, Matrix.smul_mul]
      exact hRk_scaled
    have hstep := weightedGeometricMean_half_le_one_of_holevoSandwich_le_one hPk
      (hQk.smul (sq_pos_of_pos (inv_pos.mpr hα_pos))) hsand_scaled
    have hPk_one : (1 : ℝ) • Pk = Pk := one_smul ℝ Pk
    have hwgm_scaled : Matrix.weightedGeometricMean (1 / 2) Pk ((α⁻¹ ^ 2 : ℝ) • Qk) =
        α⁻¹ • Matrix.weightedGeometricMean (1 / 2) Pk Qk := by
      conv_lhs => rw [← hPk_one]
      rw [hPk.weightedGeometricMean_smul hQk zero_lt_one (sq_pos_of_pos (inv_pos.mpr hα_pos))
        (1 / 2), Real.one_rpow, one_mul, hc_pow]
    rw [hwgm_scaled] at hstep
    have hLk_pd := hPk.weightedGeometricMean_posDef hQk (1 / 2)
    have hnorm_le : ‖α⁻¹ • Matrix.weightedGeometricMean (1 / 2) Pk Qk‖ ≤ 1 :=
      (hLk_pd.smul (inv_pos.mpr hα_pos)).posSemidef.l2_opNorm_le_one_iff.mpr hstep
    rw [hnorm_smul (inv_nonneg.mpr hα_pos.le)] at hnorm_le
    exact (inv_mul_le_one₀ hα_pos).mp hnorm_le
  have hlog : TauCeti.IsLogMajorizedBy hA.isHermitian.eigenvalues₀ hB.isHermitian.eigenvalues₀ := by
    refine TauCeti.isLogMajorizedBy_iff.mpr ⟨hA.isHermitian.eigenvalues₀_antitone,
      hB.isHermitian.eigenvalues₀_antitone, hA.posSemidef.eigenvalues₀_nonneg,
      hB.posSemidef.eigenvalues₀_nonneg, fun k ↦ ?_⟩
    have hprod_eq : ∀ {M : Matrix (Fin m) (Fin m) ℂ} (hM : M.PosSemidef) {k : ℕ} (hk : k ≤ m),
        (∏ j : Fin (Fintype.card (Fin m)) with j.val < k, hM.isHermitian.eigenvalues₀ j) =
          ∏ i : Fin k, hM.isHermitian.eigenvalues₀
            (Fin.castLE (by simpa [Fintype.card_fin] using hk) i) := fun {M} hM {k} hk ↦ by
      have hk' : k ≤ Fintype.card (Fin m) := by simpa [Fintype.card_fin] using hk
      have hmap := Finset.prod_map Finset.univ (Fin.castLEEmb hk') hM.isHermitian.eigenvalues₀
      simp only [Fin.castLEEmb_apply] at hmap; rw [← hmap]; congr 1; ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
      exact ⟨fun hj ↦ ⟨⟨j, hj⟩, rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.isLt⟩
    by_cases hk : k ≤ m
    · rw [hprod_eq hA.posSemidef hk, hprod_eq hB.posSemidef hk,
        ← l2_opNorm_compMat hA.posSemidef hk, ← l2_opNorm_compMat hB.posSemidef hk]
      exact hcomp_le k hk
    · have hfilter : ∀ {M : Matrix (Fin m) (Fin m) ℂ} (hM : M.PosSemidef),
          (∏ j : Fin (Fintype.card (Fin m)) with j.val < k, hM.isHermitian.eigenvalues₀ j) =
            M.det.re := fun {M} hM ↦ by
        rw [Finset.filter_true_of_mem fun j _ ↦ by
          have := j.isLt; simp [Fintype.card_fin] at this; omega]
        change _ = RCLike.re M.det
        rw [hM.isHermitian.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod, RCLike.ofReal_re]
        exact Fintype.prod_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m))))
          _ _ fun i ↦ (hM.isHermitian.eigenvalues_apply_equivOfCardEq i).symm
      rw [hfilter hA.posSemidef, hfilter hB.posSemidef, hdet]
  have htr : ∀ {M : Matrix (Fin m) (Fin m) ℂ} (hM : M.IsHermitian),
      M.trace.re = ∑ i : Fin (Fintype.card (Fin m)), hM.eigenvalues₀ i := fun {M} hM ↦ by
    change RCLike.re M.trace = _
    rw [hM.trace_eq_sum_eigenvalues, map_sum]
    simp only [RCLike.ofReal_re]
    exact (Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))) _ _
      fun i ↦ (hM.eigenvalues_apply_equivOfCardEq i).symm).symm
  rw [htr hA.isHermitian, htr hB.isHermitian]
  exact hlog.sum_map_le (ψ := id) (fun _ _ _ _ huv ↦ huv) convexOn_exp

private lemma submatrix_equiv_rpow_local {m' : Type*} [Fintype m'] [DecidableEq m'] (e : m' ≃ n)
    {A : Matrix n n ℂ} (hA : A.PosSemidef) (t : ℝ) :
    (A ^ t).submatrix e e = (A.submatrix e e) ^ t := by
  let W : Matrix m' n ℂ := Matrix.of fun i j ↦ if e i = j then 1 else 0
  have hWAW : ∀ M : Matrix n n ℂ, M.submatrix e e = W * M * Wᴴ := fun M ↦ by
    ext i j; simp only [submatrix_apply, Matrix.mul_apply, conjTranspose_apply, W, Matrix.of_apply]
    rw [Finset.sum_eq_single (e j)]
    · rw [Finset.sum_eq_single (e i)]
      · simp
      · intro a _ ha; simp [Ne.symm ha]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hW'W : Wᴴ * W = 1 := by
    ext i j; simp only [Matrix.mul_apply, conjTranspose_apply, W, Matrix.of_apply]
    rw [Finset.sum_eq_single (e.symm i)]
    · by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    · intro a _ ha; simp [show e a ≠ i from fun h ↦ ha (e.symm_apply_eq.mpr h.symm).symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hAe : (A.submatrix e e).PosSemidef := hA.submatrix e
  have hcfc := hAe.isHermitian.cfc_mul_eq_mul_cfc hA.isHermitian
    (by rw [hWAW A, Matrix.mul_assoc, Matrix.mul_assoc, hW'W, Matrix.mul_one]) (fun x : ℝ ↦ x ^ t)
  rw [← CFC.rpow_eq_cfc_real hAe.nonneg, ← CFC.rpow_eq_cfc_real hA.nonneg] at hcfc
  have hWW' : W * Wᴴ = 1 := by simpa only [Matrix.mul_one, submatrix_one_equiv] using (hWAW 1).symm
  rw [hWAW (A ^ t), ← hcfc, Matrix.mul_assoc, hWW', Matrix.mul_one]

/-- Matsumoto fidelity is bounded above by Holevo fidelity:
$\mathrm{F}^{\mathrm{M}}(P, Q) \le \mathrm{F}^{\mathrm{H}}(P, Q)$ for positive definite $P, Q$. -/
theorem matsumotoFidelity_le_holevoFidelity {P Q : Matrix n n ℂ}
    (hP : P.PosDef) (hQ : Q.PosDef) : matsumotoFidelity P Q ≤ holevoFidelity P Q := by
  let e : Fin (Fintype.card n) ≃ n := (Fintype.equivFin n).symm
  have hPe : (P.submatrix e e).PosDef := hP.submatrix e.injective
  have hQe : (Q.submatrix e e).PosDef := hQ.submatrix e.injective
  have htr_le := re_trace_geometricMean_le_holevoSandwich_fin hPe hQe
  have htr_eq : ∀ M : Matrix n n ℂ, (M.submatrix e e).trace = M.trace := fun M ↦ by
    simp only [Matrix.trace, Matrix.diag, submatrix_apply]
    exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
  have hmid : (P ^ (-(1 : ℝ) / 2) * Q * P ^ (-(1 : ℝ) / 2)).PosDef :=
    posDef_conj_hermitian_isUnit hQ (hP.rpow_posDef (-(1 : ℝ) / 2)).isHermitian
      (hP.rpow_posDef (-(1 : ℝ) / 2)).isUnit
  have hwgm_sub : Matrix.weightedGeometricMean (1 / 2) (P.submatrix e e) (Q.submatrix e e) =
      (Matrix.weightedGeometricMean (1 / 2) P Q).submatrix e e := by
    rw [Matrix.weightedGeometricMean_def, Matrix.weightedGeometricMean_def,
      submatrix_mul _ _ e e e e.bijective, submatrix_mul _ _ e e e e.bijective,
      submatrix_equiv_rpow_local e hP.posSemidef, submatrix_equiv_rpow_local e hmid.posSemidef,
      submatrix_mul _ _ e e e e.bijective, submatrix_mul _ _ e e e e.bijective,
      submatrix_equiv_rpow_local e hP.posSemidef]
  have hsand_sub : (P.submatrix e e) ^ (1 / 4 : ℝ) * (Q.submatrix e e) ^ (1 / 2 : ℝ) *
      (P.submatrix e e) ^ (1 / 4 : ℝ) =
      (P ^ (1 / 4 : ℝ) * Q ^ (1 / 2 : ℝ) * P ^ (1 / 4 : ℝ)).submatrix e e := by
    rw [submatrix_mul _ _ e e e e.bijective, submatrix_mul _ _ e e e e.bijective,
      submatrix_equiv_rpow_local e hP.posSemidef, submatrix_equiv_rpow_local e hQ.posSemidef]
  have hsand_tr : (P ^ (1 / 4 : ℝ) * Q ^ (1 / 2 : ℝ) * P ^ (1 / 4 : ℝ)).trace =
      (CFC.sqrt P * CFC.sqrt Q).trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← CFC.rpow_add hP.isUnit,
      show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num, ← CFC.sqrt_eq_rpow, ← CFC.sqrt_eq_rpow]
  rw [hwgm_sub, hsand_sub, htr_eq, htr_eq, hP.weightedGeometricMean_half Q, hsand_tr] at htr_le
  simpa only [matsumotoFidelity_def, holevoFidelity_def, RCLike.re_eq_complex_re] using htr_le

/-- Matsumoto fidelity is bounded above by Uhlmann fidelity:
$\mathrm{F}^{\mathrm{M}}(P, Q) \le \mathrm{F}^{\mathrm{U}}(P, Q)$. -/
theorem matsumotoFidelity_le_uhlmannFidelity {P Q : Matrix n n ℂ}
    (hP : P.PosDef) (hQ : Q.PosDef) : matsumotoFidelity P Q ≤ uhlmannFidelity P Q :=
  (matsumotoFidelity_le_holevoFidelity hP hQ).trans (holevoFidelity_le_uhlmannFidelity hP hQ)

/-- Complete ordering chain $\mathrm{F}^{\mathrm{M}}(P, Q) \le \mathrm{F}^{\mathrm{H}}(P, Q) \le
\mathrm{F}^{\mathrm{U}}(P, Q)$ among Matsumoto, Holevo, and Uhlmann fidelities on positive
definite matrices. -/
theorem matsumotoFidelity_le_holevoFidelity_le_uhlmannFidelity {P Q : Matrix n n ℂ}
    (hP : P.PosDef) (hQ : Q.PosDef) :
    matsumotoFidelity P Q ≤ holevoFidelity P Q ∧
      holevoFidelity P Q ≤ uhlmannFidelity P Q :=
  ⟨matsumotoFidelity_le_holevoFidelity hP hQ, holevoFidelity_le_uhlmannFidelity hP hQ⟩

/-! ### 4. Euclidean (Blue) Paths -/

private lemma mul_eucGeodesic_inv_mul {A B : Matrix n n ℂ} (hA : IsUnit A) (hB : IsUnit B)
    (t : ℝ) : A * eucGeodesic A⁻¹ B⁻¹ t * B = B * eucGeodesic A⁻¹ B⁻¹ t * A := by
  rw [eucGeodesic_def]
  calc A * ((1 - t) • A⁻¹ + t • B⁻¹) * B =
        (1 - t) • ((A * A⁻¹) * B) + t • (A * (B⁻¹ * B)) := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_assoc]
    _ = (1 - t) • (B * (A⁻¹ * A)) + t • ((B * B⁻¹) * A) := by
        rw [mul_nonsing_inv_self hA, nonsing_inv_mul_self hB, nonsing_inv_mul_self hA,
          mul_nonsing_inv_self hB, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul]
    _ = B * ((1 - t) • A⁻¹ + t • B⁻¹) * A := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_assoc]

/-- Invariance along the Euclidean geodesic between $P^{-1}$ and $Q^{-1}$: for $t \in [0, 1]$,
$\mathrm{F}_{\gamma_{P^{-1} Q^{-1}}^{\mathrm{Euc}}(t)}(P, Q) = \mathrm{F}^{\mathrm{M}}(P, Q)$. -/
theorem generalizedFidelity_eucGeodesic_inv {P Q : Matrix n n ℂ}
    (hP : P.PosDef) (hQ : Q.PosDef) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    generalizedFidelity (eucGeodesic P⁻¹ Q⁻¹ t) P Q = (matsumotoFidelity P Q : ℂ) :=
  generalizedFidelity_eq_matsumoto_of_mul_eq hP hQ (eucGeodesic_posDef hP.inv hQ.inv ht)
    (mul_eucGeodesic_inv_mul hP.isUnit hQ.isUnit t)

/-- Invariance along the inverted Euclidean geodesic $[\gamma_{PQ}^{\mathrm{Euc}}(t)]^{-1}$:
for $t \in [0, 1]$,
$\mathrm{F}_{[\gamma_{PQ}^{\mathrm{Euc}}(t)]^{-1}}(P, Q) = \mathrm{F}^{\mathrm{M}}(P, Q)$. -/
theorem generalizedFidelity_eucGeodesic_inv_curve {P Q : Matrix n n ℂ}
    (hP : P.PosDef) (hQ : Q.PosDef) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    generalizedFidelity (eucGeodesic P Q t)⁻¹ P Q = (matsumotoFidelity P Q : ℂ) := by
  refine generalizedFidelity_eq_matsumoto_of_mul_eq hP hQ (eucGeodesic_posDef hP hQ ht).inv ?_
  have hinv := mul_eucGeodesic_inv_mul hQ.inv.isUnit hP.inv.isUnit (1 - t)
  have heuc : eucGeodesic Q⁻¹⁻¹ P⁻¹⁻¹ (1 - t) = eucGeodesic P Q t := by
    rw [nonsing_inv_inv hQ.isUnit, nonsing_inv_inv hP.isUnit, eucGeodesic_def, eucGeodesic_def,
      sub_sub_cancel, add_comm]
  rw [heuc] at hinv
  simpa only [Matrix.mul_inv_rev, nonsing_inv_inv hP.isUnit, nonsing_inv_inv hQ.isUnit,
    Matrix.mul_assoc] using congrArg Inv.inv hinv

/-- Concrete `Fin 2` positive definite density matrices $A, B$ and $t = 1 \in [0, 1]$ witnessing
that $C = \gamma_{AB}^{\mathrm{BW}}(t)$ satisfies `bwGeodesic_fixedPoint` with second summand
$t \sqrt{C^{1/2} B C^{1/2}}$ rather than the typographically transposed term
$t \sqrt{B^{1/2} A B^{1/2}}$. -/
theorem eq_57_barycenter_typo_counterexample :
    ∃ (A B : Matrix (Fin 2) (Fin 2) ℂ) (t : ℝ),
      A.PosDef ∧ B.PosDef ∧ A.IsDensityMatrix ∧ B.IsDensityMatrix ∧ t ∈ Set.Icc (0 : ℝ) 1 ∧
      let C := bwGeodesic A B t
      C = (1 - t) • CFC.sqrt (CFC.sqrt C * A * CFC.sqrt C) +
            t • CFC.sqrt (CFC.sqrt C * B * CFC.sqrt C) ∧
      C ≠ (1 - t) • CFC.sqrt (CFC.sqrt C * A * CFC.sqrt C) +
            t • CFC.sqrt (CFC.sqrt B * A * CFC.sqrt B) := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![(16 / 25 : ℂ), (9 / 25 : ℂ)]
  let B : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![(9 / 25 : ℂ), (16 / 25 : ℂ)]
  let SB : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![(3 / 5 : ℂ), (4 / 5 : ℂ)]
  let M : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![(12 / 25 : ℂ), (12 / 25 : ℂ)]
  have hA_pos : A.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> simp
  have hB_pos : B.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> simp
  have hSB_pos : SB.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> simp
  have hM_pos : M.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> simp
  have hA_dens : A.IsDensityMatrix :=
    Matrix.isDensityMatrix_iff.mpr ⟨hA_pos.posSemidef, by norm_num [A, trace_fin_two]⟩
  have hB_dens : B.IsDensityMatrix :=
    Matrix.isDensityMatrix_iff.mpr ⟨hB_pos.posSemidef, by norm_num [B, trace_fin_two]⟩
  have ht : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hSB_sq : SB * SB = B := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [SB, B, diagonal_mul_diagonal]
  have hsqrtB : CFC.sqrt B = SB := hSB_sq ▸ CFC.sqrt_mul_self SB hSB_pos.posSemidef.nonneg
  have hM_sq : M * M = SB * A * SB := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [M, SB, A, diagonal_mul_diagonal]
  have hsqrtM : CFC.sqrt (CFC.sqrt B * A * CFC.sqrt B) = M := by
    rw [hsqrtB, ← hM_sq, CFC.sqrt_mul_self M hM_pos.posSemidef.nonneg]
  refine ⟨A, B, 1, hA_pos, hB_pos, hA_dens, hB_dens, ht, bwGeodesic_fixedPoint hA_pos hB_pos ht,
    ?_⟩
  rw [bwGeodesic_one hA_pos hB_pos, sub_self, zero_smul, zero_add, one_smul, hsqrtM]
  intro heq
  have h00 := congrFun (congrFun heq 0) 0
  norm_num [B, M] at h00

end Papers.arxiv_2410_04937
