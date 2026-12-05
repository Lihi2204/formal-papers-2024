module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samardhi Yadav, Vishal Vaibhav,
   "Transparent boundary condition and its high frequency approximation for the Schr\"odinger
   equation on a rectangular computational domain", arXiv:2405.16291 (v1),
   https://arxiv.org/abs/2405.16291v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16291.Discretization
public import Papers.arxiv_2405_16291.PadeApproximants

/-!
# Conventional Padé Temporal Discretizations (CP-BDF1, CP-BDF2, CP-TR)

Formalizes Section 4.2 of Samardhi Yadav and Vishal Vaibhav, *"Transparent boundary condition and
its high frequency approximation for the Schrödinger equation on a rectangular computational
domain"* (`arXiv:2405.16291v1`), under standard Lean axioms.

## Main declarations

* `cpImplicitLHS` (with `_def`, `_zero`, `_add`, `_smul`), `cpUnelimSpatialRHS`, `cpHistoryPos`,
  `cpHistoryNeg`, `cpAuxZeroLeft`, `cpAuxZeroRight`, `cpAuxPadeLeft`, `cpAuxPadeRight`:
  Section 4.2 conventional Padé implicit operator, uneliminated spatial operator, auxiliary
  updates, and history matrices.
* `cpLinearStep_elimination`, `cpBDF1_elimination`, `cpBDF2_elimination`, `cpTR_elimination`:
  exact algebraic equivalence between the uneliminated CP linear-multistep systems
  (`\eqref{eq:bdf1-main}`, `\eqref{eq:bdf2-main}`, `\eqref{eq:tr-main}`) and the eliminated
  implicit system in `cpImplicitLHS`.
* `cpTR_auxZeroLeft_fullStep`, `cpTR_auxZeroRight_fullStep`, `cpTR_auxPadeLeft_fullStep`,
  `cpTR_auxPadeRight_fullStep`: exact equivalence between the CP-TR half-step auxiliary equations
  `\eqref{eq:tr-aux}` and the full-step grid updates `(81)` via `padeGKEntry_eq_avg_padeHKEntry`.
* `cpSegHistPosLeft`, `cpSegHistPosRight`, `cpSegHistPosBottom`, `cpSegHistPosTop`,
  `cpSegHistNegLeft`, `cpSegHistNegRight`, `cpSegHistNegBottom`, `cpSegHistNegTop`,
  `cpHistoryPos_eq_vecMulVec`, `cpHistoryNeg_eq_vecMulVec`: Remark 3 (`\ref{rem:bdf1-hist}`)
  rank-1 outer-product decompositions of $\mathcal{B}_+^{j+1}$ and $\mathcal{B}_-^{j+1}$ (repairing
  the printed `+` index typo inside $\mathcal{B}_-^{j+1}$ on lines 1669–1675).

## Source correspondence

* `fse2d_sq_lb_v1.tex`, Section 4.2 (lines 1282–1856).

## Formalization Notes

* `README.md#formalization-notes`: Remark 3 (lines 1669–1675) prints
  $\hat{\boldsymbol{\mathcal{B}}}_{*,+}^{j+1}$ inside the outer-product formula for
  $\mathcal{B}_-^{j+1}$; `cpHistoryNeg_eq_vecMulVec` proves the exact identity using the negative
  segment vectors $\hat{\boldsymbol{\mathcal{B}}}_{*,-}^{j+1}$ defined on lines 1648–1653.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators

namespace Papers.arxiv_2405_16291

/-! ### Section 4.2: Conventional Padé Implicit Operator and Auxiliary Elimination -/

/-- Implicit LHS operator for CP-BDF1 / CP-BDF2 / CP-TR:
$L_{\mathrm{CP}}(\alpha_1, \alpha_2, \varpi^{(1/2)}, \varpi^{(-1/2)}) U$. -/
noncomputable def cpImplicitLHS {N1 N2 : ℕ} (α1 α2 : ℂ) (ϖPos ϖNeg : ℝ)
    (U : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) :
    Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ :=
  let M1 := lobattoMassMatrixC N1
  let M2 := lobattoMassMatrixC N2
  let S1 := lobattoStiffnessMatrixC N1
  let S2 := lobattoStiffnessMatrixC N2
  let L1 := lobattoBoundaryProjC N1
  let L2 := lobattoBoundaryProjC N2
  M1 * U * M2 +
    (α1⁻¹ ^ 2) • (S1 * U * M2) + (α2⁻¹ ^ 2) • (M1 * U * S2) +
    (ϖPos : ℂ) • (α1⁻¹ • (L1 * U * M2) + α2⁻¹ • (M1 * U * L2)) +
    ((1 / 2 : ℂ) * (ϖNeg : ℂ)) •
      ((α1⁻¹ * (α2⁻¹ ^ 2)) • (L1 * U * S2) + ((α1⁻¹ ^ 2) * α2⁻¹) • (S1 * U * L2)) +
    ((3 / 4 : ℂ) * (α1⁻¹ * α2⁻¹)) • (L1 * U * L2)

theorem cpImplicitLHS_def {N1 N2 : ℕ} (α1 α2 : ℂ) (ϖPos ϖNeg : ℝ)
    (U : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) :
    cpImplicitLHS α1 α2 ϖPos ϖNeg U =
      lobattoMassMatrixC N1 * U * lobattoMassMatrixC N2 +
        (α1⁻¹ ^ 2) • (lobattoStiffnessMatrixC N1 * U * lobattoMassMatrixC N2) +
        (α2⁻¹ ^ 2) • (lobattoMassMatrixC N1 * U * lobattoStiffnessMatrixC N2) +
        (ϖPos : ℂ) •
          (α1⁻¹ • (lobattoBoundaryProjC N1 * U * lobattoMassMatrixC N2) +
            α2⁻¹ • (lobattoMassMatrixC N1 * U * lobattoBoundaryProjC N2)) +
        ((1 / 2 : ℂ) * (ϖNeg : ℂ)) •
          ((α1⁻¹ * (α2⁻¹ ^ 2)) • (lobattoBoundaryProjC N1 * U * lobattoStiffnessMatrixC N2) +
            ((α1⁻¹ ^ 2) * α2⁻¹) • (lobattoStiffnessMatrixC N1 * U * lobattoBoundaryProjC N2)) +
        ((3 / 4 : ℂ) * (α1⁻¹ * α2⁻¹)) •
          (lobattoBoundaryProjC N1 * U * lobattoBoundaryProjC N2) := rfl

@[simp]
theorem cpImplicitLHS_zero {N1 N2 : ℕ} (α1 α2 : ℂ) (ϖPos ϖNeg : ℝ) :
    cpImplicitLHS (N1 := N1) (N2 := N2) α1 α2 ϖPos ϖNeg 0 = 0 := by
  simp [cpImplicitLHS_def]

theorem cpImplicitLHS_add {N1 N2 : ℕ} (α1 α2 : ℂ) (ϖPos ϖNeg : ℝ)
    (U V : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) :
    cpImplicitLHS α1 α2 ϖPos ϖNeg (U + V) =
      cpImplicitLHS α1 α2 ϖPos ϖNeg U + cpImplicitLHS α1 α2 ϖPos ϖNeg V := by
  simp only [cpImplicitLHS_def, Matrix.add_mul, Matrix.mul_add, smul_add]
  abel

theorem cpImplicitLHS_smul {N1 N2 : ℕ} (α1 α2 : ℂ) (ϖPos ϖNeg : ℝ) (c : ℂ)
    (U : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) :
    cpImplicitLHS α1 α2 ϖPos ϖNeg (c • U) = c • cpImplicitLHS α1 α2 ϖPos ϖNeg U := by
  simp only [cpImplicitLHS_def, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_comm c]

private lemma cp_sum_left_aux {N1 N2 K : ℕ} (c : Fin K → ℝ) (ρ : ℝ)
    (X : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ)
    (H : Fin K → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ)
    (B : Matrix (Fin (N2 + 1)) (Fin (N2 + 1)) ℂ) :
    (∑ k : Fin K, (c k : ℂ) • (((padeGKEntry K ρ k : ℝ) : ℂ) •
        (((1 / ρ : ℝ) : ℂ) • X + H k))) * B =
      (∑ k : Fin K, ((c k * padeGKEntry K ρ k / ρ : ℝ) : ℂ)) • (X * B) +
      (∑ k : Fin K, ((c k * padeGKEntry K ρ k : ℝ) : ℂ) • H k) * B := by
  simp only [smul_add, smul_smul, Finset.sum_add_distrib, ← Finset.sum_smul,
    Matrix.add_mul, Matrix.smul_mul]
  congr 1
  · refine congrArg (· • (X * B)) (Finset.sum_congr rfl fun k _ ↦ ?_)
    push_cast; ring
  · refine congrArg (· * B) (Finset.sum_congr rfl fun k _ ↦ ?_)
    push_cast; rfl

private lemma cp_sum_right_aux {N1 N2 K : ℕ} (c : Fin K → ℝ) (ρ : ℝ)
    (A : Matrix (Fin (N1 + 1)) (Fin (N1 + 1)) ℂ)
    (X : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ)
    (H : Fin K → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) :
    A * (∑ k : Fin K, (c k : ℂ) • (((padeGKEntry K ρ k : ℝ) : ℂ) •
        (((1 / ρ : ℝ) : ℂ) • X + H k))) =
      (∑ k : Fin K, ((c k * padeGKEntry K ρ k / ρ : ℝ) : ℂ)) • (A * X) +
      A * (∑ k : Fin K, ((c k * padeGKEntry K ρ k : ℝ) : ℂ) • H k) := by
  simp only [smul_add, smul_smul, Finset.sum_add_distrib, ← Finset.sum_smul,
    Matrix.mul_add, Matrix.mul_smul]
  congr 1
  · refine congrArg (· • (A * X)) (Finset.sum_congr rfl fun k _ ↦ ?_)
    push_cast; ring
  · refine congrArg (A * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
    push_cast; rfl

private lemma cp_phase_pos_ident {ρ β : ℝ} (hρ : 0 < ρ) (hβ : 0 < β) :
    (Complex.I * (ρ : ℂ))⁻¹ * -(phaseNegPiFour * ((Real.sqrt β : ℝ) : ℂ)) =
      (stepAlpha ρ β)⁻¹ / (Real.sqrt ρ : ℂ) := by
  have hsr : (Real.sqrt ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hρ).ne'
  have hsq : (Real.sqrt ρ : ℂ) ^ 2 = (ρ : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hρ.le]
  have hI : -phaseNegPiFour / Complex.I = phasePosPiFour := by
    rw [div_eq_iff Complex.I_ne_zero, mul_comm, I_mul_phasePosPiFour]
  rw [stepAlpha_inv hρ hβ, Real.sqrt_div hβ.le]
  calc (Complex.I * (ρ : ℂ))⁻¹ * -(phaseNegPiFour * ((Real.sqrt β : ℝ) : ℂ))
      = (-phaseNegPiFour / Complex.I) * ((Real.sqrt β : ℝ) : ℂ) / (ρ : ℂ) := by ring
    _ = phasePosPiFour * ((Real.sqrt β : ℝ) : ℂ) / ((Real.sqrt ρ : ℂ) ^ 2) := by rw [hI, hsq]
    _ = (((Real.sqrt β / Real.sqrt ρ : ℝ) : ℂ) * phasePosPiFour) / (Real.sqrt ρ : ℂ) := by
        push_cast; field_simp [hsr]

private lemma cp_phase_neg_ident {ρ β1 β2 : ℝ} (hρ : 0 < ρ) (hβ1 : 0 < β1) (hβ2 : 0 < β2) :
    (Complex.I * (ρ : ℂ))⁻¹ * -(phasePosPiFour * ((Real.sqrt β1 * β2 : ℝ) : ℂ)) =
      ((stepAlpha ρ β1)⁻¹ * ((stepAlpha ρ β2)⁻¹ ^ 2)) * (Real.sqrt ρ : ℂ) := by
  have hsr : (Real.sqrt ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hρ).ne'
  have hI : -phasePosPiFour / Complex.I = -phaseNegPiFour := by
    rw [div_eq_iff Complex.I_ne_zero, neg_mul, mul_comm, ← neg_mul, neg_I_mul_phaseNegPiFour]
  rw [stepAlpha_inv_mul_inv_sq hρ hβ1 hβ2]
  push_cast
  calc (Complex.I * (ρ : ℂ))⁻¹ * -(phasePosPiFour * ((Real.sqrt β1 : ℂ) * (β2 : ℂ)))
      = (-phasePosPiFour / Complex.I) * ((Real.sqrt β1 : ℂ) * (β2 : ℂ)) / (ρ : ℂ) := by ring
    _ = -phaseNegPiFour * ((Real.sqrt β1 : ℂ) * (β2 : ℂ)) / (ρ : ℂ) := by rw [hI]
    _ = -phaseNegPiFour * (((Real.sqrt β1 : ℂ) * (β2 : ℂ)) /
          ((ρ : ℂ) * (Real.sqrt ρ : ℂ))) * (Real.sqrt ρ : ℂ) := by
        field_simp [hsr]

private lemma cpLinearStep_elim_alg {N1 N2 K : ℕ}
    (M1 S1 L1 : Matrix (Fin (N1 + 1)) (Fin (N1 + 1)) ℂ)
    (M2 S2 L2 : Matrix (Fin (N2 + 1)) (Fin (N2 + 1)) ℂ)
    {ρ β1 β2 : ℝ} (hρ : 0 < ρ) (hβ1 : 0 < β1) (hβ2 : 0 < β2)
    (U_next R_mem H01 H02 : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ)
    (H1 H2 : Fin K → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) :
    let α1 := stepAlpha ρ β1
    let α2 := stepAlpha ρ β2
    let A01_next := ((1 / ρ : ℝ) : ℂ) • (L1 * U_next) + H01
    let A02_next := ((1 / ρ : ℝ) : ℂ) • (U_next * L2) + H02
    let A1_next := fun k : Fin K ↦
      ((padeGKEntry K ρ k : ℝ) : ℂ) • (((1 / ρ : ℝ) : ℂ) • (L1 * U_next) + H1 k)
    let A2_next := fun k : Fin K ↦
      ((padeGKEntry K ρ k : ℝ) : ℂ) • (((1 / ρ : ℝ) : ℂ) • (U_next * L2) + H2 k)
    let B_pos :=
      α1⁻¹ • ((∑ k : Fin K, (cpGammaPos K ρ k : ℂ) • H1 k) * M2) +
      α2⁻¹ • (M1 * (∑ k : Fin K, (cpGammaPos K ρ k : ℂ) • H2 k))
    let B_neg :=
      ((1 / 2 : ℂ) * α1⁻¹ * (α2⁻¹ ^ 2)) •
        (((∑ k : Fin K, (cpGammaNeg K ρ k : ℂ) • H1 k) - (padeBarD0 K ρ : ℂ) • H01) * S2) +
      ((1 / 2 : ℂ) * (α1⁻¹ ^ 2) * α2⁻¹) •
        (S1 * ((∑ k : Fin K, (cpGammaNeg K ρ k : ℂ) • H2 k) - (padeBarD0 K ρ : ℂ) • H02))
    let LHS_cp :=
      M1 * U_next * M2 +
        (α1⁻¹ ^ 2) • (S1 * U_next * M2) + (α2⁻¹ ^ 2) • (M1 * U_next * S2) +
        (cpVarphiPos K ρ : ℂ) • (α1⁻¹ • (L1 * U_next * M2) + α2⁻¹ • (M1 * U_next * L2)) +
        ((1 / 2 : ℂ) * (cpVarphiNeg K ρ : ℂ)) •
          ((α1⁻¹ * (α2⁻¹ ^ 2)) • (L1 * U_next * S2) + ((α1⁻¹ ^ 2) * α2⁻¹) • (S1 * U_next * L2)) +
        ((3 / 4 : ℂ) * (α1⁻¹ * α2⁻¹)) • (L1 * U_next * L2)
    ((Complex.I * (ρ : ℂ)) • (M1 * U_next * M2) - (Complex.I * (ρ : ℂ)) • R_mem =
      (β1 : ℂ) • (S1 * U_next * M2) + (β2 : ℂ) • (M1 * U_next * S2) +
      (phaseNegPiFour * (padeB0 K : ℂ)) •
        (((Real.sqrt β1 : ℝ) : ℂ) • (L1 * U_next * M2) +
         ((Real.sqrt β2 : ℝ) : ℂ) • (M1 * U_next * L2)) +
      (((3 / 4 : ℝ) * Real.sqrt (β1 * β2) : ℝ) : ℂ) • (L1 * U_next * L2) -
      phaseNegPiFour •
        (((Real.sqrt β1 : ℝ) : ℂ) • ((∑ k : Fin K, (padeBk K k : ℂ) • A1_next k) * M2) +
         ((Real.sqrt β2 : ℝ) : ℂ) • (M1 * (∑ k : Fin K, (padeBk K k : ℂ) • A2_next k))) +
      ((padeD0 K : ℂ) * phasePosPiFour * (1 / 2 : ℂ)) •
        (((Real.sqrt β1 * β2 : ℝ) : ℂ) • (A01_next * S2) +
         ((β1 * Real.sqrt β2 : ℝ) : ℂ) • (S1 * A02_next)) -
      (phasePosPiFour * (1 / 2 : ℂ)) •
        (((Real.sqrt β1 * β2 : ℝ) : ℂ) • ((∑ k : Fin K, (padeDk K k : ℂ) • A1_next k) * S2) +
         ((β1 * Real.sqrt β2 : ℝ) : ℂ) • (S1 * (∑ k : Fin K, (padeDk K k : ℂ) • A2_next k)))) ↔
    (LHS_cp = R_mem + B_pos + B_neg) := by
  intro α1 α2 A01_next A02_next A1_next A2_next B_pos B_neg LHS_cp
  have hirho : Complex.I * (ρ : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hρ.ne')
  have hsr : (Real.sqrt ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hρ).ne'
  have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  have hc_pos : (Complex.I * (ρ : ℂ))⁻¹ * (Complex.I * (ρ : ℂ)) = 1 := inv_mul_cancel₀ hirho
  have hc_b1' : (Complex.I * (ρ : ℂ))⁻¹ * (β1 : ℂ) = -(α1⁻¹ ^ 2) := by
    rw [show α1 = stepAlpha ρ β1 from rfl, stepAlpha_inv_sq hρ hβ1]
    push_cast; field_simp [hρc, Complex.I_ne_zero]; rw [Complex.I_sq]; ring
  have hc_b2' : (Complex.I * (ρ : ℂ))⁻¹ * (β2 : ℂ) = -(α2⁻¹ ^ 2) := by
    rw [show α2 = stepAlpha ρ β2 from rfl, stepAlpha_inv_sq hρ hβ2]
    push_cast; field_simp [hρc, Complex.I_ne_zero]; rw [Complex.I_sq]; ring
  have hc_34' : (Complex.I * (ρ : ℂ))⁻¹ * ((3 : ℂ) * (4 : ℂ)⁻¹ * Real.sqrt (β1 * β2)) =
      -((3 : ℂ) * (4 : ℂ)⁻¹ * (α1⁻¹ * α2⁻¹)) := by
    rw [show α1 = stepAlpha ρ β1 from rfl, show α2 = stepAlpha ρ β2 from rfl,
      stepAlpha_inv_mul_inv hρ hβ1 hβ2]
    push_cast; field_simp [hρc, Complex.I_ne_zero]; rw [Complex.I_sq]; ring
  have hc_p1 : (Complex.I * (ρ : ℂ))⁻¹ * -(phaseNegPiFour * ((Real.sqrt β1 : ℝ) : ℂ)) =
      α1⁻¹ / (Real.sqrt ρ : ℂ) := cp_phase_pos_ident hρ hβ1
  have hc_p2 : (Complex.I * (ρ : ℂ))⁻¹ * -(phaseNegPiFour * ((Real.sqrt β2 : ℝ) : ℂ)) =
      α2⁻¹ / (Real.sqrt ρ : ℂ) := cp_phase_pos_ident hρ hβ2
  have hc_p12 : (Complex.I * (ρ : ℂ))⁻¹ * -(phasePosPiFour * ((Real.sqrt β1 * β2 : ℝ) : ℂ)) =
      (α1⁻¹ * (α2⁻¹ ^ 2)) * (Real.sqrt ρ : ℂ) := cp_phase_neg_ident hρ hβ1 hβ2
  have hc_p21 : (Complex.I * (ρ : ℂ))⁻¹ * -(phasePosPiFour * ((β1 * Real.sqrt β2 : ℝ) : ℂ)) =
      ((α1⁻¹ ^ 2) * α2⁻¹) * (Real.sqrt ρ : ℂ) := by
    have h := cp_phase_neg_ident hρ hβ2 hβ1
    simpa only [mul_comm (β1 : ℝ) (Real.sqrt β2), mul_comm (α1⁻¹ ^ 2) α2⁻¹] using h
  have hsum_rel1 : (∑ k : Fin K, ((padeBk K k * padeGKEntry K ρ k / ρ : ℝ) : ℂ)) =
      (Real.sqrt ρ : ℂ) * ((1 / ρ : ℂ) *
        ∑ k : Fin K, ((padeBk K k / Real.sqrt ρ * padeGKEntry K ρ k : ℝ) : ℂ)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by push_cast; field_simp [hsr]
  have hsum_rel2 : ∀ g : Fin K → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ,
      (∑ k : Fin K, ((padeBk K k * padeGKEntry K ρ k : ℝ) : ℂ) • g k) =
      (Real.sqrt ρ : ℂ) •
        (∑ k : Fin K, ((padeBk K k / Real.sqrt ρ * padeGKEntry K ρ k : ℝ) : ℂ) • g k) := by
    intro g; rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_smul]; congr 1; push_cast; field_simp [hsr]
  have hsum_rel3 : (∑ k : Fin K, ((padeDk K k * padeGKEntry K ρ k / ρ : ℝ) : ℂ)) =
      ((1 / (Real.sqrt ρ : ℂ)) * ((1 / ρ : ℂ) *
        ∑ k : Fin K, ((padeDk K k * Real.sqrt ρ * padeGKEntry K ρ k : ℝ) : ℂ))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by push_cast; field_simp [hsr]
  have hsum_rel4 : ∀ g : Fin K → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ,
      (∑ k : Fin K, ((padeDk K k * padeGKEntry K ρ k : ℝ) : ℂ) • g k) =
      (1 / (Real.sqrt ρ : ℂ)) •
        (∑ k : Fin K, ((padeDk K k * Real.sqrt ρ * padeGKEntry K ρ k : ℝ) : ℂ) • g k) := by
    intro g; rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_smul]; congr 1; push_cast; field_simp [hsr]
  have h_equiv : ∀ X : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ,
      (X = 0) ↔ ((Complex.I * (ρ : ℂ))⁻¹ • X = 0) := fun X ↦
    ⟨fun h ↦ by rw [h, smul_zero], fun h ↦ by
      have h' := congrArg ((Complex.I * (ρ : ℂ)) • ·) h
      rwa [smul_zero, smul_smul, mul_inv_cancel₀ hirho, one_smul] at h'⟩
  have h_id_diff :
      (Complex.I * (ρ : ℂ))⁻¹ •
        (((Complex.I * (ρ : ℂ)) • (M1 * U_next * M2) - (Complex.I * (ρ : ℂ)) • R_mem) -
          ((β1 : ℂ) • (S1 * U_next * M2) + (β2 : ℂ) • (M1 * U_next * S2) +
            (phaseNegPiFour * (padeB0 K : ℂ)) •
              (((Real.sqrt β1 : ℝ) : ℂ) • (L1 * U_next * M2) +
               ((Real.sqrt β2 : ℝ) : ℂ) • (M1 * U_next * L2)) +
            (((3 / 4 : ℝ) * Real.sqrt (β1 * β2) : ℝ) : ℂ) • (L1 * U_next * L2) -
            phaseNegPiFour •
              (((Real.sqrt β1 : ℝ) : ℂ) • ((∑ k : Fin K, (padeBk K k : ℂ) • A1_next k) * M2) +
               ((Real.sqrt β2 : ℝ) : ℂ) •
                 (M1 * (∑ k : Fin K, (padeBk K k : ℂ) • A2_next k))) +
            ((padeD0 K : ℂ) * phasePosPiFour * (1 / 2 : ℂ)) •
              (((Real.sqrt β1 * β2 : ℝ) : ℂ) • (A01_next * S2) +
               ((β1 * Real.sqrt β2 : ℝ) : ℂ) • (S1 * A02_next)) -
            (phasePosPiFour * (1 / 2 : ℂ)) •
              (((Real.sqrt β1 * β2 : ℝ) : ℂ) •
                  ((∑ k : Fin K, (padeDk K k : ℂ) • A1_next k) * S2) +
               ((β1 * Real.sqrt β2 : ℝ) : ℂ) •
                 (S1 * (∑ k : Fin K, (padeDk K k : ℂ) • A2_next k))))) =
      LHS_cp - (R_mem + B_pos + B_neg) := by
    simp only [A01_next, A02_next, A1_next, A2_next, cp_sum_left_aux, cp_sum_right_aux,
      hsum_rel1, hsum_rel2, hsum_rel3, hsum_rel4, LHS_cp, B_pos, B_neg, cpVarphiPos_def,
      cpVarphiNeg_def, cpGammaPos_def, cpGammaNeg_def, padeBarB0_def, padeBarBk_def,
      padeBarD0_def, padeBarDk_def]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, smul_add, smul_sub, smul_smul]
    push_cast
    simp only [div_eq_mul_inv, one_mul]
    have hnorm1 : (Complex.I * (ρ : ℂ))⁻¹ *
        (phaseNegPiFour * (padeB0 K : ℂ) * (Real.sqrt β1 : ℂ)) =
        -((padeB0 K : ℂ) * (Real.sqrt ρ : ℂ)⁻¹ * α1⁻¹) := by
      calc _ = -((padeB0 K : ℂ) * ((Complex.I * (ρ : ℂ))⁻¹ *
              -(phaseNegPiFour * ((Real.sqrt β1 : ℝ) : ℂ)))) := by ring
        _ = -((padeB0 K : ℂ) * (α1⁻¹ / (Real.sqrt ρ : ℂ))) := by rw [hc_p1]
        _ = -((padeB0 K : ℂ) * (Real.sqrt ρ : ℂ)⁻¹ * α1⁻¹) := by ring
    have hnorm2 : (Complex.I * (ρ : ℂ))⁻¹ *
        (phaseNegPiFour * (padeB0 K : ℂ) * (Real.sqrt β2 : ℂ)) =
        -((padeB0 K : ℂ) * (Real.sqrt ρ : ℂ)⁻¹ * α2⁻¹) := by
      calc _ = -((padeB0 K : ℂ) * ((Complex.I * (ρ : ℂ))⁻¹ *
              -(phaseNegPiFour * ((Real.sqrt β2 : ℝ) : ℂ)))) := by ring
        _ = -((padeB0 K : ℂ) * (α2⁻¹ / (Real.sqrt ρ : ℂ))) := by rw [hc_p2]
        _ = -((padeB0 K : ℂ) * (Real.sqrt ρ : ℂ)⁻¹ * α2⁻¹) := by ring
    have hnorm3 : ∀ s : ℂ, (Complex.I * (ρ : ℂ))⁻¹ *
        (phaseNegPiFour * ((Real.sqrt β1 : ℂ) * ((Real.sqrt ρ : ℂ) * s))) = -(α1⁻¹ * s) := by
      intro s
      calc _ = -(((Complex.I * (ρ : ℂ))⁻¹ * -(phaseNegPiFour * ((Real.sqrt β1 : ℝ) : ℂ))) *
            ((Real.sqrt ρ : ℂ) * s)) := by ring
        _ = -((α1⁻¹ / (Real.sqrt ρ : ℂ)) * ((Real.sqrt ρ : ℂ) * s)) := by rw [hc_p1]
        _ = -(α1⁻¹ * s) := by field_simp [hsr]
    have hnorm4 : ∀ s : ℂ, (Complex.I * (ρ : ℂ))⁻¹ *
        (phaseNegPiFour * ((Real.sqrt β2 : ℂ) * ((Real.sqrt ρ : ℂ) * s))) = -(α2⁻¹ * s) := by
      intro s
      calc _ = -(((Complex.I * (ρ : ℂ))⁻¹ * -(phaseNegPiFour * ((Real.sqrt β2 : ℝ) : ℂ))) *
            ((Real.sqrt ρ : ℂ) * s)) := by ring
        _ = -((α2⁻¹ / (Real.sqrt ρ : ℂ)) * ((Real.sqrt ρ : ℂ) * s)) := by rw [hc_p2]
        _ = -(α2⁻¹ * s) := by field_simp [hsr]
    have hnorm5 : (Complex.I * (ρ : ℂ))⁻¹ *
        (phaseNegPiFour * ((Real.sqrt β1 : ℂ) * (Real.sqrt ρ : ℂ))) = -α1⁻¹ := by
      simpa only [mul_one] using hnorm3 1
    have hnorm6 : (Complex.I * (ρ : ℂ))⁻¹ *
        (phaseNegPiFour * ((Real.sqrt β2 : ℂ) * (Real.sqrt ρ : ℂ))) = -α2⁻¹ := by
      simpa only [mul_one] using hnorm4 1
    have hnorm7 : (Complex.I * (ρ : ℂ))⁻¹ * ((padeD0 K : ℂ) * phasePosPiFour * (2 : ℂ)⁻¹ *
        ((Real.sqrt β1 : ℂ) * (β2 : ℂ) * (ρ : ℂ)⁻¹)) =
        -((2 : ℂ)⁻¹ * ((padeD0 K : ℂ) * (Real.sqrt ρ : ℂ) * (ρ : ℂ)⁻¹ * (α1⁻¹ * α2⁻¹ ^ 2))) := by
      calc _ = -(((padeD0 K : ℂ) * (2 : ℂ)⁻¹ * (ρ : ℂ)⁻¹) *
            ((Complex.I * (ρ : ℂ))⁻¹ * -(phasePosPiFour * ((Real.sqrt β1 * β2 : ℝ) : ℂ)))) := by
            push_cast; ring
        _ = -(((padeD0 K : ℂ) * (2 : ℂ)⁻¹ * (ρ : ℂ)⁻¹) *
            ((α1⁻¹ * α2⁻¹ ^ 2) * (Real.sqrt ρ : ℂ))) := by rw [hc_p12]
        _ = _ := by ring
    have hnorm8 : (Complex.I * (ρ : ℂ))⁻¹ * ((padeD0 K : ℂ) * phasePosPiFour * (2 : ℂ)⁻¹ *
        ((β1 : ℂ) * (Real.sqrt β2 : ℂ) * (ρ : ℂ)⁻¹)) =
        -((2 : ℂ)⁻¹ * ((padeD0 K : ℂ) * (Real.sqrt ρ : ℂ) * (ρ : ℂ)⁻¹ * (α1⁻¹ ^ 2 * α2⁻¹))) := by
      calc _ = -(((padeD0 K : ℂ) * (2 : ℂ)⁻¹ * (ρ : ℂ)⁻¹) *
            ((Complex.I * (ρ : ℂ))⁻¹ * -(phasePosPiFour * ((β1 * Real.sqrt β2 : ℝ) : ℂ)))) := by
            push_cast; ring
        _ = -(((padeD0 K : ℂ) * (2 : ℂ)⁻¹ * (ρ : ℂ)⁻¹) *
            ((α1⁻¹ ^ 2 * α2⁻¹) * (Real.sqrt ρ : ℂ))) := by rw [hc_p21]
        _ = _ := by ring
    have hnorm9 : (Complex.I * (ρ : ℂ))⁻¹ * ((padeD0 K : ℂ) * phasePosPiFour * (2 : ℂ)⁻¹ *
        ((Real.sqrt β1 : ℂ) * (β2 : ℂ))) =
        -((2 : ℂ)⁻¹ * α1⁻¹ * α2⁻¹ ^ 2 * ((padeD0 K : ℂ) * (Real.sqrt ρ : ℂ))) := by
      calc _ = -(((padeD0 K : ℂ) * (2 : ℂ)⁻¹) *
            ((Complex.I * (ρ : ℂ))⁻¹ * -(phasePosPiFour * ((Real.sqrt β1 * β2 : ℝ) : ℂ)))) := by
            push_cast; ring
        _ = -(((padeD0 K : ℂ) * (2 : ℂ)⁻¹) * ((α1⁻¹ * α2⁻¹ ^ 2) * (Real.sqrt ρ : ℂ))) := by
            rw [hc_p12]
        _ = _ := by ring
    have hnorm10 : (Complex.I * (ρ : ℂ))⁻¹ * ((padeD0 K : ℂ) * phasePosPiFour * (2 : ℂ)⁻¹ *
        ((β1 : ℂ) * (Real.sqrt β2 : ℂ))) =
        -((2 : ℂ)⁻¹ * α1⁻¹ ^ 2 * α2⁻¹ * ((padeD0 K : ℂ) * (Real.sqrt ρ : ℂ))) := by
      calc _ = -(((padeD0 K : ℂ) * (2 : ℂ)⁻¹) *
            ((Complex.I * (ρ : ℂ))⁻¹ * -(phasePosPiFour * ((β1 * Real.sqrt β2 : ℝ) : ℂ)))) := by
            push_cast; ring
        _ = -(((padeD0 K : ℂ) * (2 : ℂ)⁻¹) * ((α1⁻¹ ^ 2 * α2⁻¹) * (Real.sqrt ρ : ℂ))) := by
            rw [hc_p21]
        _ = _ := by ring
    have hnorm11 : ∀ s : ℂ, (Complex.I * (ρ : ℂ))⁻¹ * (phasePosPiFour * (2 : ℂ)⁻¹ *
        ((Real.sqrt β1 : ℂ) * (β2 : ℂ) * ((Real.sqrt ρ : ℂ)⁻¹ * s))) =
        -((2 : ℂ)⁻¹ * s * (α1⁻¹ * α2⁻¹ ^ 2)) := by
      intro s
      calc _ = -(((2 : ℂ)⁻¹ * (Real.sqrt ρ : ℂ)⁻¹ * s) *
            ((Complex.I * (ρ : ℂ))⁻¹ * -(phasePosPiFour * ((Real.sqrt β1 * β2 : ℝ) : ℂ)))) := by
            push_cast; ring
        _ = -(((2 : ℂ)⁻¹ * (Real.sqrt ρ : ℂ)⁻¹ * s) *
            ((α1⁻¹ * α2⁻¹ ^ 2) * (Real.sqrt ρ : ℂ))) := by rw [hc_p12]
        _ = -((2 : ℂ)⁻¹ * s * (α1⁻¹ * α2⁻¹ ^ 2)) := by field_simp [hsr]
    have hnorm12 : ∀ s : ℂ, (Complex.I * (ρ : ℂ))⁻¹ * (phasePosPiFour * (2 : ℂ)⁻¹ *
        ((β1 : ℂ) * (Real.sqrt β2 : ℂ) * ((Real.sqrt ρ : ℂ)⁻¹ * s))) =
        -((2 : ℂ)⁻¹ * s * (α1⁻¹ ^ 2 * α2⁻¹)) := by
      intro s
      calc _ = -(((2 : ℂ)⁻¹ * (Real.sqrt ρ : ℂ)⁻¹ * s) *
            ((Complex.I * (ρ : ℂ))⁻¹ * -(phasePosPiFour * ((β1 * Real.sqrt β2 : ℝ) : ℂ)))) := by
            push_cast; ring
        _ = -(((2 : ℂ)⁻¹ * (Real.sqrt ρ : ℂ)⁻¹ * s) *
            ((α1⁻¹ ^ 2 * α2⁻¹) * (Real.sqrt ρ : ℂ))) := by rw [hc_p21]
        _ = -((2 : ℂ)⁻¹ * s * (α1⁻¹ ^ 2 * α2⁻¹)) := by field_simp [hsr]
    have hnorm13 : (Complex.I * (ρ : ℂ))⁻¹ * (phasePosPiFour * (2 : ℂ)⁻¹ *
        ((Real.sqrt β1 : ℂ) * (β2 : ℂ) * (Real.sqrt ρ : ℂ)⁻¹)) =
        -((2 : ℂ)⁻¹ * α1⁻¹ * α2⁻¹ ^ 2) := by
      simpa only [mul_one, mul_assoc] using hnorm11 1
    have hnorm14 : (Complex.I * (ρ : ℂ))⁻¹ * (phasePosPiFour * (2 : ℂ)⁻¹ *
        ((β1 : ℂ) * (Real.sqrt β2 : ℂ) * (Real.sqrt ρ : ℂ)⁻¹)) =
        -((2 : ℂ)⁻¹ * α1⁻¹ ^ 2 * α2⁻¹) := by
      simpa only [mul_one, mul_assoc] using hnorm12 1
    rw [hc_pos, hc_b1', hc_b2', hc_34', hnorm1, hnorm2, hnorm3, hnorm4, hnorm5, hnorm6,
      hnorm7, hnorm8, hnorm9, hnorm10, hnorm11, hnorm12, hnorm13, hnorm14]
    generalize (∑ x : Fin K, ((padeBk K x : ℂ) * (Real.sqrt ρ : ℂ)⁻¹ *
      (padeGKEntry K ρ x : ℂ)) • H1 x) = sH1p
    generalize (∑ x : Fin K, ((padeBk K x : ℂ) * (Real.sqrt ρ : ℂ)⁻¹ *
      (padeGKEntry K ρ x : ℂ)) • H2 x) = sH2p
    generalize (∑ x : Fin K, ((padeDk K x : ℂ) * (Real.sqrt ρ : ℂ) *
      (padeGKEntry K ρ x : ℂ)) • H1 x) = sH1n
    generalize (∑ x : Fin K, ((padeDk K x : ℂ) * (Real.sqrt ρ : ℂ) *
      (padeGKEntry K ρ x : ℂ)) • H2 x) = sH2n
    generalize (∑ x : Fin K, (padeBk K x : ℂ) * (Real.sqrt ρ : ℂ)⁻¹ *
      (padeGKEntry K ρ x : ℂ)) = sGp
    generalize (∑ x : Fin K, (padeDk K x : ℂ) * (Real.sqrt ρ : ℂ) *
      (padeGKEntry K ρ x : ℂ)) = sGn
    module
  rw [← sub_eq_zero, h_equiv _, h_id_diff, sub_eq_zero]

/-- Uneliminated spatial and Padé boundary operator on the right-hand side of a CP linear-multistep
discretization (`CP-BDF1`, `CP-BDF2`, `CP-TR`) evaluated at $(\hat{U}, \hat{\mathcal{A}}_{0,1},
\hat{\mathcal{A}}_{0,2}, \hat{\mathcal{A}}_1, \hat{\mathcal{A}}_2)$. -/
noncomputable def cpUnelimSpatialRHS {N1 N2 K : ℕ} (d : RectDomain)
    (U A01 A02 : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ)
    (A1 A2 : Fin K → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) :
    Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ :=
  let M1 := lobattoMassMatrixC N1
  let M2 := lobattoMassMatrixC N2
  let S1 := lobattoStiffnessMatrixC N1
  let S2 := lobattoStiffnessMatrixC N2
  let L1 := lobattoBoundaryProjC N1
  let L2 := lobattoBoundaryProjC N2
  let β1 := rectBeta1 d
  let β2 := rectBeta2 d
  (β1 : ℂ) • (S1 * U * M2) + (β2 : ℂ) • (M1 * U * S2) +
    (phaseNegPiFour * (padeB0 K : ℂ)) •
      (((Real.sqrt β1 : ℝ) : ℂ) • (L1 * U * M2) + ((Real.sqrt β2 : ℝ) : ℂ) • (M1 * U * L2)) +
    (((3 / 4 : ℝ) * Real.sqrt (β1 * β2) : ℝ) : ℂ) • (L1 * U * L2) -
    phaseNegPiFour •
      (((Real.sqrt β1 : ℝ) : ℂ) • ((∑ k : Fin K, (padeBk K k : ℂ) • A1 k) * M2) +
       ((Real.sqrt β2 : ℝ) : ℂ) • (M1 * (∑ k : Fin K, (padeBk K k : ℂ) • A2 k))) +
    ((padeD0 K : ℂ) * phasePosPiFour * (1 / 2 : ℂ)) •
      (((Real.sqrt β1 * β2 : ℝ) : ℂ) • (A01 * S2) +
       ((β1 * Real.sqrt β2 : ℝ) : ℂ) • (S1 * A02)) -
    (phasePosPiFour * (1 / 2 : ℂ)) •
      (((Real.sqrt β1 * β2 : ℝ) : ℂ) • ((∑ k : Fin K, (padeDk K k : ℂ) • A1 k) * S2) +
       ((β1 * Real.sqrt β2 : ℝ) : ℂ) • (S1 * (∑ k : Fin K, (padeDk K k : ℂ) • A2 k)))

theorem cpUnelimSpatialRHS_def {N1 N2 K : ℕ} (d : RectDomain)
    (U A01 A02 : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ)
    (A1 A2 : Fin K → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) :
    cpUnelimSpatialRHS d U A01 A02 A1 A2 =
      (rectBeta1 d : ℂ) • (lobattoStiffnessMatrixC N1 * U * lobattoMassMatrixC N2) +
        (rectBeta2 d : ℂ) • (lobattoMassMatrixC N1 * U * lobattoStiffnessMatrixC N2) +
        (phaseNegPiFour * (padeB0 K : ℂ)) •
          (((Real.sqrt (rectBeta1 d) : ℝ) : ℂ) •
              (lobattoBoundaryProjC N1 * U * lobattoMassMatrixC N2) +
            ((Real.sqrt (rectBeta2 d) : ℝ) : ℂ) •
              (lobattoMassMatrixC N1 * U * lobattoBoundaryProjC N2)) +
        (((3 / 4 : ℝ) * Real.sqrt (rectBeta1 d * rectBeta2 d) : ℝ) : ℂ) •
          (lobattoBoundaryProjC N1 * U * lobattoBoundaryProjC N2) -
        phaseNegPiFour •
          (((Real.sqrt (rectBeta1 d) : ℝ) : ℂ) •
              ((∑ k : Fin K, (padeBk K k : ℂ) • A1 k) * lobattoMassMatrixC N2) +
            ((Real.sqrt (rectBeta2 d) : ℝ) : ℂ) •
              (lobattoMassMatrixC N1 * (∑ k : Fin K, (padeBk K k : ℂ) • A2 k))) +
        ((padeD0 K : ℂ) * phasePosPiFour * (1 / 2 : ℂ)) •
          (((Real.sqrt (rectBeta1 d) * rectBeta2 d : ℝ) : ℂ) •
              (A01 * lobattoStiffnessMatrixC N2) +
            ((rectBeta1 d * Real.sqrt (rectBeta2 d) : ℝ) : ℂ) •
              (lobattoStiffnessMatrixC N1 * A02)) -
        (phasePosPiFour * (1 / 2 : ℂ)) •
          (((Real.sqrt (rectBeta1 d) * rectBeta2 d : ℝ) : ℂ) •
              ((∑ k : Fin K, (padeDk K k : ℂ) • A1 k) * lobattoStiffnessMatrixC N2) +
            ((rectBeta1 d * Real.sqrt (rectBeta2 d) : ℝ) : ℂ) •
              (lobattoStiffnessMatrixC N1 * (∑ k : Fin K, (padeDk K k : ℂ) • A2 k))) := rfl

/-- Positive-exponent Padé boundary history contribution $\mathcal{B}_{\mathrm{pos}}$ in the
eliminated CP system. -/
noncomputable def cpHistoryPos {N1 N2 K : ℕ} (d : RectDomain) (ρ : ℝ)
    (H1 H2 : Fin K → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) :
    Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ :=
  let α1 := stepAlpha ρ (rectBeta1 d)
  let α2 := stepAlpha ρ (rectBeta2 d)
  let M1 := lobattoMassMatrixC N1
  let M2 := lobattoMassMatrixC N2
  α1⁻¹ • ((∑ k : Fin K, (cpGammaPos K ρ k : ℂ) • H1 k) * M2) +
    α2⁻¹ • (M1 * (∑ k : Fin K, (cpGammaPos K ρ k : ℂ) • H2 k))

theorem cpHistoryPos_def {N1 N2 K : ℕ} (d : RectDomain) (ρ : ℝ)
    (H1 H2 : Fin K → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) :
    cpHistoryPos d ρ H1 H2 =
      (stepAlpha ρ (rectBeta1 d))⁻¹ •
          ((∑ k : Fin K, (cpGammaPos K ρ k : ℂ) • H1 k) * lobattoMassMatrixC N2) +
        (stepAlpha ρ (rectBeta2 d))⁻¹ •
          (lobattoMassMatrixC N1 * (∑ k : Fin K, (cpGammaPos K ρ k : ℂ) • H2 k)) := rfl

/-- Negative-exponent Padé boundary history contribution $\mathcal{B}_{\mathrm{neg}}$ in the
eliminated CP system. -/
noncomputable def cpHistoryNeg {N1 N2 K : ℕ} (d : RectDomain) (ρ : ℝ)
    (H01 H02 : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ)
    (H1 H2 : Fin K → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) :
    Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ :=
  let α1 := stepAlpha ρ (rectBeta1 d)
  let α2 := stepAlpha ρ (rectBeta2 d)
  let S1 := lobattoStiffnessMatrixC N1
  let S2 := lobattoStiffnessMatrixC N2
  ((1 / 2 : ℂ) * α1⁻¹ * (α2⁻¹ ^ 2)) •
      (((∑ k : Fin K, (cpGammaNeg K ρ k : ℂ) • H1 k) - (padeBarD0 K ρ : ℂ) • H01) * S2) +
    ((1 / 2 : ℂ) * (α1⁻¹ ^ 2) * α2⁻¹) •
      (S1 * ((∑ k : Fin K, (cpGammaNeg K ρ k : ℂ) • H2 k) - (padeBarD0 K ρ : ℂ) • H02))

theorem cpHistoryNeg_def {N1 N2 K : ℕ} (d : RectDomain) (ρ : ℝ)
    (H01 H02 : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ)
    (H1 H2 : Fin K → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) :
    cpHistoryNeg d ρ H01 H02 H1 H2 =
      ((1 / 2 : ℂ) * (stepAlpha ρ (rectBeta1 d))⁻¹ * ((stepAlpha ρ (rectBeta2 d))⁻¹ ^ 2)) •
          (((∑ k : Fin K, (cpGammaNeg K ρ k : ℂ) • H1 k) - (padeBarD0 K ρ : ℂ) • H01) *
            lobattoStiffnessMatrixC N2) +
        ((1 / 2 : ℂ) * ((stepAlpha ρ (rectBeta1 d))⁻¹ ^ 2) * (stepAlpha ρ (rectBeta2 d))⁻¹) •
          (lobattoStiffnessMatrixC N1 *
            ((∑ k : Fin K, (cpGammaNeg K ρ k : ℂ) • H2 k) - (padeBarD0 K ρ : ℂ) • H02)) := rfl

/-- Zero-order auxiliary update
$\hat{\mathcal{A}}_{0,1}^{n} = \rho^{-1}\Lambda_1\hat{U} + H_{0,1}$. -/
noncomputable def cpAuxZeroLeft {N1 N2 : ℕ} (ρ : ℝ)
    (U H01 : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) :
    Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ :=
  ((1 / ρ : ℝ) : ℂ) • (lobattoBoundaryProjC N1 * U) + H01

/-- Zero-order auxiliary update
$\hat{\mathcal{A}}_{0,2}^{n} = \rho^{-1}\hat{U}\Lambda_2 + H_{0,2}$. -/
noncomputable def cpAuxZeroRight {N1 N2 : ℕ} (ρ : ℝ)
    (U H02 : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) :
    Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ :=
  ((1 / ρ : ℝ) : ℂ) • (U * lobattoBoundaryProjC N2) + H02

/-- Padé pole auxiliary update $\hat{\mathcal{A}}_{1,k}^{n} =
\mathcal{G}_{K,k}(\rho)(\rho^{-1}\Lambda_1\hat{U} + H_{1,k})$. -/
noncomputable def cpAuxPadeLeft {N1 N2 K : ℕ} (ρ : ℝ)
    (U : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ)
    (H1 : Fin K → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) (k : Fin K) :
    Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ :=
  ((padeGKEntry K ρ k : ℝ) : ℂ) • (((1 / ρ : ℝ) : ℂ) • (lobattoBoundaryProjC N1 * U) + H1 k)

/-- Padé pole auxiliary update $\hat{\mathcal{A}}_{2,k}^{n} =
\mathcal{G}_{K,k}(\rho)(\rho^{-1}\hat{U}\Lambda_2 + H_{2,k})$. -/
noncomputable def cpAuxPadeRight {N1 N2 K : ℕ} (ρ : ℝ)
    (U : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ)
    (H2 : Fin K → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) (k : Fin K) :
    Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ :=
  ((padeGKEntry K ρ k : ℝ) : ℂ) • (((1 / ρ : ℝ) : ℂ) • (U * lobattoBoundaryProjC N2) + H2 k)

/-- Generic linear-multistep auxiliary elimination for CP schemes (`CP-BDF1`, `CP-BDF2`,
`CP-TR`): given history states $(H_{0,1}, H_{0,2}, H_1, H_2)$ and right-hand memory matrix
$R_{\mathrm{mem}}$, eliminating $\hat{\mathcal{A}}_{0,1}, \hat{\mathcal{A}}_{0,2},
\hat{\mathcal{A}}_1, \hat{\mathcal{A}}_2$ yields `cpImplicitLHS`. -/
theorem cpLinearStep_elimination {N1 N2 K : ℕ} {d : RectDomain} (hd : d.IsNonDegenerate)
    {ρ : ℝ} (hρ : 0 < ρ)
    (U_next R_mem H01 H02 : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ)
    (H1 H2 : Fin K → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) :
    let M1 := lobattoMassMatrixC N1
    let M2 := lobattoMassMatrixC N2
    ((Complex.I * (ρ : ℂ)) • (M1 * U_next * M2) - (Complex.I * (ρ : ℂ)) • R_mem =
      cpUnelimSpatialRHS d U_next (cpAuxZeroLeft ρ U_next H01) (cpAuxZeroRight ρ U_next H02)
        (cpAuxPadeLeft ρ U_next H1) (cpAuxPadeRight ρ U_next H2)) ↔
    (cpImplicitLHS (stepAlpha ρ (rectBeta1 d)) (stepAlpha ρ (rectBeta2 d))
        (cpVarphiPos K ρ) (cpVarphiNeg K ρ) U_next =
      R_mem + cpHistoryPos d ρ H1 H2 + cpHistoryNeg d ρ H01 H02 H1 H2) := by
  simpa only [cpUnelimSpatialRHS, cpHistoryPos, cpHistoryNeg, cpImplicitLHS,
      cpAuxZeroLeft, cpAuxZeroRight, cpAuxPadeLeft, cpAuxPadeRight] using
    cpLinearStep_elim_alg (lobattoMassMatrixC N1) (lobattoStiffnessMatrixC N1)
      (lobattoBoundaryProjC N1) (lobattoMassMatrixC N2) (lobattoStiffnessMatrixC N2)
      (lobattoBoundaryProjC N2) hρ (rectBeta1_pos hd) (rectBeta2_pos hd)
      U_next R_mem H01 H02 H1 H2

/-- CP-BDF1 elimination theorem ($\rho = 1 / \Delta t$, $R_{\mathrm{mem}} = M_1 U^j M_2$). -/
theorem cpBDF1_elimination {N1 N2 K : ℕ} {d : RectDomain} (hd : d.IsNonDegenerate)
    {Δt : ℝ} (hΔt : 0 < Δt)
    (U_next U_curr A01_curr A02_curr : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ)
    (A1_curr A2_curr : Fin K → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) :
    let ρ := 1 / Δt
    let M1 := lobattoMassMatrixC N1
    let M2 := lobattoMassMatrixC N2
    ((Complex.I * (ρ : ℂ)) • (M1 * U_next * M2) - (Complex.I * (ρ : ℂ)) • (M1 * U_curr * M2) =
      cpUnelimSpatialRHS d U_next (cpAuxZeroLeft ρ U_next A01_curr)
        (cpAuxZeroRight ρ U_next A02_curr) (cpAuxPadeLeft ρ U_next A1_curr)
        (cpAuxPadeRight ρ U_next A2_curr)) ↔
    (cpImplicitLHS (stepAlpha ρ (rectBeta1 d)) (stepAlpha ρ (rectBeta2 d))
        (cpVarphiPos K ρ) (cpVarphiNeg K ρ) U_next =
      M1 * U_curr * M2 + cpHistoryPos d ρ A1_curr A2_curr +
        cpHistoryNeg d ρ A01_curr A02_curr A1_curr A2_curr) :=
  cpLinearStep_elimination hd (by positivity) U_next
    (lobattoMassMatrixC N1 * U_curr * lobattoMassMatrixC N2)
    A01_curr A02_curr A1_curr A2_curr

/-- CP-BDF2 elimination theorem ($\rho = 3 / (2\Delta t)$,
$R_{\mathrm{mem}} = M_1(\frac{4}{3} U^{j+1} - \frac{1}{3} U^j) M_2$,
$H = \frac{4}{3} A^{j+1} - \frac{1}{3} A^j$). -/
theorem cpBDF2_elimination {N1 N2 K : ℕ} {d : RectDomain} (hd : d.IsNonDegenerate)
    {Δt : ℝ} (hΔt : 0 < Δt)
    (U_next U_mid U_prev A01_mid A01_prev A02_mid A02_prev :
      Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ)
    (A1_mid A1_prev A2_mid A2_prev : Fin K → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) :
    let ρ := 3 / (2 * Δt)
    let M1 := lobattoMassMatrixC N1
    let M2 := lobattoMassMatrixC N2
    let H01 := (4 / 3 : ℂ) • A01_mid - (1 / 3 : ℂ) • A01_prev
    let H02 := (4 / 3 : ℂ) • A02_mid - (1 / 3 : ℂ) • A02_prev
    let H1 := fun k : Fin K ↦ (4 / 3 : ℂ) • A1_mid k - (1 / 3 : ℂ) • A1_prev k
    let H2 := fun k : Fin K ↦ (4 / 3 : ℂ) • A2_mid k - (1 / 3 : ℂ) • A2_prev k
    let R_mem := M1 * ((4 / 3 : ℂ) • U_mid - (1 / 3 : ℂ) • U_prev) * M2
    ((Complex.I * (ρ : ℂ)) • (M1 * U_next * M2) - (Complex.I * (ρ : ℂ)) • R_mem =
      cpUnelimSpatialRHS d U_next (cpAuxZeroLeft ρ U_next H01) (cpAuxZeroRight ρ U_next H02)
        (cpAuxPadeLeft ρ U_next H1) (cpAuxPadeRight ρ U_next H2)) ↔
    (cpImplicitLHS (stepAlpha ρ (rectBeta1 d)) (stepAlpha ρ (rectBeta2 d))
        (cpVarphiPos K ρ) (cpVarphiNeg K ρ) U_next =
      R_mem + cpHistoryPos d ρ H1 H2 + cpHistoryNeg d ρ H01 H02 H1 H2) :=
  cpLinearStep_elimination hd (by positivity) U_next
    (lobattoMassMatrixC N1 * ((4 / 3 : ℂ) • U_mid - (1 / 3 : ℂ) • U_prev) *
      lobattoMassMatrixC N2)
    ((4 / 3 : ℂ) • A01_mid - (1 / 3 : ℂ) • A01_prev)
    ((4 / 3 : ℂ) • A02_mid - (1 / 3 : ℂ) • A02_prev)
    (fun k : Fin K ↦ (4 / 3 : ℂ) • A1_mid k - (1 / 3 : ℂ) • A1_prev k)
    (fun k : Fin K ↦ (4 / 3 : ℂ) • A2_mid k - (1 / 3 : ℂ) • A2_prev k)

/-- CP-TR elimination theorem ($\rho = 2 / \Delta t$, $U^{j+1/2} = \frac{1}{2}(U^{j+1} + U^j)$). -/
theorem cpTR_elimination {N1 N2 K : ℕ} {d : RectDomain} (hd : d.IsNonDegenerate)
    {Δt : ℝ} (hΔt : 0 < Δt)
    (U_half U_curr A01_curr A02_curr : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ)
    (A1_curr A2_curr : Fin K → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) :
    let ρ := 2 / Δt
    let M1 := lobattoMassMatrixC N1
    let M2 := lobattoMassMatrixC N2
    ((Complex.I * (ρ : ℂ)) • (M1 * U_half * M2) - (Complex.I * (ρ : ℂ)) • (M1 * U_curr * M2) =
      cpUnelimSpatialRHS d U_half (cpAuxZeroLeft ρ U_half A01_curr)
        (cpAuxZeroRight ρ U_half A02_curr) (cpAuxPadeLeft ρ U_half A1_curr)
        (cpAuxPadeRight ρ U_half A2_curr)) ↔
    (cpImplicitLHS (stepAlpha ρ (rectBeta1 d)) (stepAlpha ρ (rectBeta2 d))
        (cpVarphiPos K ρ) (cpVarphiNeg K ρ) U_half =
      M1 * U_curr * M2 + cpHistoryPos d ρ A1_curr A2_curr +
        cpHistoryNeg d ρ A01_curr A02_curr A1_curr A2_curr) :=
  cpLinearStep_elimination hd (by positivity) U_half
    (lobattoMassMatrixC N1 * U_curr * lobattoMassMatrixC N2)
    A01_curr A02_curr A1_curr A2_curr

/-! ### CP-TR Half-Step vs. Full-Step Auxiliary Update Equivalence -/

/-- CP-TR full-step equivalence for $\hat{\mathcal{A}}_{0,1}^{j+1}$ (lines 1791 and 1840):
$\frac{1}{2}(\hat{\mathcal{A}}_{0,1}^{j+1} + \hat{\mathcal{A}}_{0,1}^{j}) =
\frac{1}{\rho}\Lambda_1\hat{U}^{j+1/2} + \hat{\mathcal{A}}_{0,1}^{j} \iff
\hat{\mathcal{A}}_{0,1}^{j+1} = \frac{2}{\rho}\Lambda_1\hat{U}^{j+1/2} +
\hat{\mathcal{A}}_{0,1}^{j}$. -/
theorem cpTR_auxZeroLeft_fullStep {N1 N2 : ℕ} (ρ : ℝ)
    (U_half A01_next A01_curr : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) :
    ((1 / 2 : ℂ) • (A01_next + A01_curr) = cpAuxZeroLeft ρ U_half A01_curr) ↔
      (A01_next = ((2 / ρ : ℝ) : ℂ) • (lobattoBoundaryProjC N1 * U_half) + A01_curr) := by
  rw [cpAuxZeroLeft]
  have h2 : ((2 / ρ : ℝ) : ℂ) = (2 : ℂ) * ((1 / ρ : ℝ) : ℂ) := by push_cast; ring
  rw [h2]
  constructor <;> intro h
  · have h' := congrArg ((2 : ℂ) • ·) h
    simp only [smul_add, smul_smul] at h'
    norm_num at h'
    rw [← sub_eq_zero] at h' ⊢; rw [← h']; module
  · rw [h]; module

/-- CP-TR full-step equivalence for $\hat{\mathcal{A}}_{0,2}^{j+1}$ (lines 1792 and 1841). -/
theorem cpTR_auxZeroRight_fullStep {N1 N2 : ℕ} (ρ : ℝ)
    (U_half A02_next A02_curr : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) :
    ((1 / 2 : ℂ) • (A02_next + A02_curr) = cpAuxZeroRight ρ U_half A02_curr) ↔
      (A02_next = ((2 / ρ : ℝ) : ℂ) • (U_half * lobattoBoundaryProjC N2) + A02_curr) := by
  rw [cpAuxZeroRight]
  have h2 : ((2 / ρ : ℝ) : ℂ) = (2 : ℂ) * ((1 / ρ : ℝ) : ℂ) := by push_cast; ring
  rw [h2]
  constructor <;> intro h
  · have h' := congrArg ((2 : ℂ) • ·) h
    simp only [smul_add, smul_smul] at h'
    norm_num at h'
    rw [← sub_eq_zero] at h' ⊢; rw [← h']; module
  · rw [h]; module

private lemma cpTR_auxPade_fullStep_alg {N1 N2 K : ℕ} (ρ : ℝ)
    (X A_next A_curr : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) (k : Fin K) :
    ((1 / 2 : ℂ) • (A_next + A_curr) =
        ((padeGKEntry K ρ k : ℝ) : ℂ) • (((1 / ρ : ℝ) : ℂ) • X + A_curr)) ↔
      (A_next = (((2 / ρ : ℝ) * padeGKEntry K ρ k : ℝ) : ℂ) • X +
        ((padeHKEntry K ρ k : ℝ) : ℂ) • A_curr) := by
  have hGH : (padeHKEntry K ρ k : ℂ) = (2 : ℂ) * (padeGKEntry K ρ k : ℂ) - 1 := by
    have h := congrArg (Complex.ofReal : ℝ → ℂ) (padeGKEntry_eq_avg_padeHKEntry K ρ k)
    push_cast at h
    linear_combination 2 * h
  have h2 : (((2 / ρ : ℝ) * padeGKEntry K ρ k : ℝ) : ℂ) =
      (2 : ℂ) * ((padeGKEntry K ρ k : ℂ) * ((1 / ρ : ℝ) : ℂ)) := by push_cast; ring
  rw [hGH, h2]
  constructor <;> intro h
  · have h' := congrArg ((2 : ℂ) • ·) h
    simp only [smul_add, smul_smul] at h'
    norm_num at h'
    rw [← sub_eq_zero] at h' ⊢; rw [← h']; module
  · rw [h]; module

/-- CP-TR full-step equivalence for $\hat{\mathcal{A}}_{1,k}^{j+1}$ (lines 1793 and 1842):
$\frac{1}{2}(\hat{\mathcal{A}}_{1,k}^{j+1} + \hat{\mathcal{A}}_{1,k}^{j}) =
\mathcal{G}_{K,k}(\frac{1}{\rho}\Lambda_1\hat{U}^{j+1/2} + \hat{\mathcal{A}}_{1,k}^{j}) \iff
\hat{\mathcal{A}}_{1,k}^{j+1} = \frac{2}{\rho}\mathcal{G}_{K,k}\Lambda_1\hat{U}^{j+1/2} +
\mathcal{H}_{K,k}\hat{\mathcal{A}}_{1,k}^{j}$. -/
theorem cpTR_auxPadeLeft_fullStep {N1 N2 K : ℕ} (ρ : ℝ)
    (U_half : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ)
    (A1_next A1_curr : Fin K → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) (k : Fin K) :
    ((1 / 2 : ℂ) • (A1_next k + A1_curr k) = cpAuxPadeLeft ρ U_half A1_curr k) ↔
      (A1_next k =
        (((2 / ρ : ℝ) * padeGKEntry K ρ k : ℝ) : ℂ) • (lobattoBoundaryProjC N1 * U_half) +
          ((padeHKEntry K ρ k : ℝ) : ℂ) • A1_curr k) :=
  cpTR_auxPade_fullStep_alg ρ (lobattoBoundaryProjC N1 * U_half) (A1_next k) (A1_curr k) k

/-- CP-TR full-step equivalence for $\hat{\mathcal{A}}_{2,k}^{j+1}$ (lines 1795 and 1845). -/
theorem cpTR_auxPadeRight_fullStep {N1 N2 K : ℕ} (ρ : ℝ)
    (U_half : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ)
    (A2_next A2_curr : Fin K → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) (k : Fin K) :
    ((1 / 2 : ℂ) • (A2_next k + A2_curr k) = cpAuxPadeRight ρ U_half A2_curr k) ↔
      (A2_next k =
        (((2 / ρ : ℝ) * padeGKEntry K ρ k : ℝ) : ℂ) • (U_half * lobattoBoundaryProjC N2) +
          ((padeHKEntry K ρ k : ℝ) : ℂ) • A2_curr k) :=
  cpTR_auxPade_fullStep_alg ρ (U_half * lobattoBoundaryProjC N2) (A2_next k) (A2_curr k) k

/-! ### Remark 3: Rank-1 Outer-Product Decompositions of CP History Terms -/

/-- Remark 3 left-segment positive history vector
$\hat{\mathcal{B}}_{l,+}^{j+1} = \sum_{k=1}^K \Gamma_k^{(1/2)} \hat{\varphi}_{k,l}$. -/
noncomputable def cpSegHistPosLeft {N1 N2 K : ℕ} (ρ : ℝ)
    (H1 : Fin K → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) : Fin (N2 + 1) → ℂ :=
  fun q2 ↦ ∑ k : Fin K, (cpGammaPos K ρ k : ℂ) * H1 k 0 q2

/-- Remark 3 right-segment positive history vector
$\hat{\mathcal{B}}_{r,+}^{j+1} = \sum_{k=1}^K \Gamma_k^{(1/2)} \hat{\varphi}_{k,r}$. -/
noncomputable def cpSegHistPosRight {N1 N2 K : ℕ} (hN1 : 1 ≤ N1) (ρ : ℝ)
    (H1 : Fin K → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) : Fin (N2 + 1) → ℂ :=
  fun q2 ↦ ∑ k : Fin K, (cpGammaPos K ρ k : ℂ) * H1 k ⟨1, by omega⟩ q2

/-- Remark 3 bottom-segment positive history vector
$\hat{\mathcal{B}}_{b,+}^{j+1} = \sum_{k=1}^K \Gamma_k^{(1/2)} \hat{\varphi}_{k,b}$. -/
noncomputable def cpSegHistPosBottom {N1 N2 K : ℕ} (ρ : ℝ)
    (H2 : Fin K → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) : Fin (N1 + 1) → ℂ :=
  fun q1 ↦ ∑ k : Fin K, (cpGammaPos K ρ k : ℂ) * H2 k q1 0

/-- Remark 3 top-segment positive history vector
$\hat{\mathcal{B}}_{t,+}^{j+1} = \sum_{k=1}^K \Gamma_k^{(1/2)} \hat{\varphi}_{k,t}$. -/
noncomputable def cpSegHistPosTop {N1 N2 K : ℕ} (hN2 : 1 ≤ N2) (ρ : ℝ)
    (H2 : Fin K → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) : Fin (N1 + 1) → ℂ :=
  fun q1 ↦ ∑ k : Fin K, (cpGammaPos K ρ k : ℂ) * H2 k q1 ⟨1, by omega⟩

/-- Remark 3 left-segment negative history vector
$\hat{\mathcal{B}}_{l,-}^{j+1} = \sum_{k=1}^K \Gamma_k^{(-1/2)} \hat{\varphi}_{k,l} -
\bar{d}_0 \hat{\varphi}_{0,l}$. -/
noncomputable def cpSegHistNegLeft {N1 N2 K : ℕ} (ρ : ℝ)
    (H01 : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ)
    (H1 : Fin K → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) : Fin (N2 + 1) → ℂ :=
  fun q2 ↦ (∑ k : Fin K, (cpGammaNeg K ρ k : ℂ) * H1 k 0 q2) - (padeBarD0 K ρ : ℂ) * H01 0 q2

/-- Remark 3 right-segment negative history vector
$\hat{\mathcal{B}}_{r,-}^{j+1} = \sum_{k=1}^K \Gamma_k^{(-1/2)} \hat{\varphi}_{k,r} -
\bar{d}_0 \hat{\varphi}_{0,r}$. -/
noncomputable def cpSegHistNegRight {N1 N2 K : ℕ} (hN1 : 1 ≤ N1) (ρ : ℝ)
    (H01 : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ)
    (H1 : Fin K → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) : Fin (N2 + 1) → ℂ :=
  fun q2 ↦ (∑ k : Fin K, (cpGammaNeg K ρ k : ℂ) * H1 k ⟨1, by omega⟩ q2) -
    (padeBarD0 K ρ : ℂ) * H01 ⟨1, by omega⟩ q2

/-- Remark 3 bottom-segment negative history vector
$\hat{\mathcal{B}}_{b,-}^{j+1} = \sum_{k=1}^K \Gamma_k^{(-1/2)} \hat{\varphi}_{k,b} -
\bar{d}_0 \hat{\varphi}_{0,b}$. -/
noncomputable def cpSegHistNegBottom {N1 N2 K : ℕ} (ρ : ℝ)
    (H02 : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ)
    (H2 : Fin K → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) : Fin (N1 + 1) → ℂ :=
  fun q1 ↦ (∑ k : Fin K, (cpGammaNeg K ρ k : ℂ) * H2 k q1 0) - (padeBarD0 K ρ : ℂ) * H02 q1 0

/-- Remark 3 top-segment negative history vector
$\hat{\mathcal{B}}_{t,-}^{j+1} = \sum_{k=1}^K \Gamma_k^{(-1/2)} \hat{\varphi}_{k,t} -
\bar{d}_0 \hat{\varphi}_{0,t}$. -/
noncomputable def cpSegHistNegTop {N1 N2 K : ℕ} (hN2 : 1 ≤ N2) (ρ : ℝ)
    (H02 : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ)
    (H2 : Fin K → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) : Fin (N1 + 1) → ℂ :=
  fun q1 ↦ (∑ k : Fin K, (cpGammaNeg K ρ k : ℂ) * H2 k q1 ⟨1, by omega⟩) -
    (padeBarD0 K ρ : ℂ) * H02 q1 ⟨1, by omega⟩

/-- Remark 3 (`\ref{rem:bdf1-hist}`, lines 1660–1667) rank-1 decomposition of
$\mathcal{B}_+^{j+1}$ when the auxiliary matrices are supported on the boundary rows/columns
($\Lambda_1 H_{1,k} = H_{1,k}$ and $H_{2,k}\Lambda_2 = H_{2,k}$). -/
theorem cpHistoryPos_eq_vecMulVec {N1 N2 K : ℕ} (hN1 : 1 ≤ N1) (hN2 : 1 ≤ N2)
    (d : RectDomain) (ρ : ℝ)
    (H1 H2 : Fin K → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ)
    (hH1 : ∀ k, lobattoBoundaryProjC N1 * H1 k = H1 k)
    (hH2 : ∀ k, H2 k * lobattoBoundaryProjC N2 = H2 k) :
    let α1 := stepAlpha ρ (rectBeta1 d)
    let α2 := stepAlpha ρ (rectBeta2 d)
    let M1 := lobattoMassMatrixC N1
    let M2 := lobattoMassMatrixC N2
    cpHistoryPos d ρ H1 H2 =
      α1⁻¹ • Matrix.vecMulVec (Pi.single 0 1) (Matrix.vecMul (cpSegHistPosLeft ρ H1) M2) +
      α1⁻¹ • Matrix.vecMulVec (Pi.single ⟨1, by omega⟩ 1)
        (Matrix.vecMul (cpSegHistPosRight hN1 ρ H1) M2) +
      α2⁻¹ • Matrix.vecMulVec (Matrix.mulVec M1 (cpSegHistPosBottom ρ H2)) (Pi.single 0 1) +
      α2⁻¹ • Matrix.vecMulVec (Matrix.mulVec M1 (cpSegHistPosTop hN2 ρ H2))
        (Pi.single ⟨1, by omega⟩ 1) := by
  intro α1 α2 M1 M2
  let S1 : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ :=
    ∑ k : Fin K, (cpGammaPos K ρ k : ℂ) • H1 k
  let S2 : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ :=
    ∑ k : Fin K, (cpGammaPos K ρ k : ℂ) • H2 k
  have hS1_supp : lobattoBoundaryProjC N1 * S1 = S1 := by
    simp only [S1, Matrix.mul_sum, Matrix.mul_smul, hH1]
  have hS2_supp : S2 * lobattoBoundaryProjC N2 = S2 := by
    simp only [S2, Matrix.sum_mul, Matrix.smul_mul, hH2]
  have hrow0 : (fun q2 ↦ S1 0 q2) = cpSegHistPosLeft ρ H1 := by
    ext q2; simp [S1, cpSegHistPosLeft, Matrix.sum_apply, Matrix.smul_apply]
  have hrow1 : (fun q2 ↦ S1 ⟨1, by omega⟩ q2) = cpSegHistPosRight hN1 ρ H1 := by
    ext q2; simp [S1, cpSegHistPosRight, Matrix.sum_apply, Matrix.smul_apply]
  have hcol0 : (fun q1 ↦ S2 q1 0) = cpSegHistPosBottom ρ H2 := by
    ext q1; simp [S2, cpSegHistPosBottom, Matrix.sum_apply, Matrix.smul_apply]
  have hcol1 : (fun q1 ↦ S2 q1 ⟨1, by omega⟩) = cpSegHistPosTop hN2 ρ H2 := by
    ext q1; simp [S2, cpSegHistPosTop, Matrix.sum_apply, Matrix.smul_apply]
  rw [cpHistoryPos_def]
  change α1⁻¹ • (S1 * M2) + α2⁻¹ • (M1 * S2) = _
  rw [← hS1_supp, lobattoBoundaryProjC_mul_mul_eq_vecMulVec hN1 S1 M2,
    ← hS2_supp, ← Matrix.mul_assoc M1 S2 (lobattoBoundaryProjC N2),
    mul_mul_lobattoBoundaryProjC_eq_vecMulVec hN2 M1 S2,
    hrow0, hrow1, hcol0, hcol1, smul_add, smul_add]
  abel

/-- Remark 3 (`\ref{rem:bdf1-hist}`, lines 1668–1675, repairing the printed `+` subscript typo)
rank-1 decomposition of $\mathcal{B}_-^{j+1}$ when the auxiliary matrices are supported on the
boundary rows/columns ($\Lambda_1 H_{0,1} = H_{0,1}$, $\Lambda_1 H_{1,k} = H_{1,k}$,
$H_{0,2}\Lambda_2 = H_{0,2}$, $H_{2,k}\Lambda_2 = H_{2,k}$). -/
theorem cpHistoryNeg_eq_vecMulVec {N1 N2 K : ℕ} (hN1 : 1 ≤ N1) (hN2 : 1 ≤ N2)
    (d : RectDomain) (ρ : ℝ)
    (H01 H02 : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ)
    (H1 H2 : Fin K → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ)
    (hH01 : lobattoBoundaryProjC N1 * H01 = H01)
    (hH02 : H02 * lobattoBoundaryProjC N2 = H02)
    (hH1 : ∀ k, lobattoBoundaryProjC N1 * H1 k = H1 k)
    (hH2 : ∀ k, H2 k * lobattoBoundaryProjC N2 = H2 k) :
    let α1 := stepAlpha ρ (rectBeta1 d)
    let α2 := stepAlpha ρ (rectBeta2 d)
    let S1 := lobattoStiffnessMatrixC N1
    let S2 := lobattoStiffnessMatrixC N2
    cpHistoryNeg d ρ H01 H02 H1 H2 =
      ((1 / 2 : ℂ) * α1⁻¹ * (α2⁻¹ ^ 2)) •
        (Matrix.vecMulVec (Pi.single 0 1) (Matrix.vecMul (cpSegHistNegLeft ρ H01 H1) S2) +
          Matrix.vecMulVec (Pi.single ⟨1, by omega⟩ 1)
            (Matrix.vecMul (cpSegHistNegRight hN1 ρ H01 H1) S2)) +
      ((1 / 2 : ℂ) * (α1⁻¹ ^ 2) * α2⁻¹) •
        (Matrix.vecMulVec (Matrix.mulVec S1 (cpSegHistNegBottom ρ H02 H2)) (Pi.single 0 1) +
          Matrix.vecMulVec (Matrix.mulVec S1 (cpSegHistNegTop hN2 ρ H02 H2))
            (Pi.single ⟨1, by omega⟩ 1)) := by
  intro α1 α2 S1 S2
  let T1 : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ :=
    (∑ k : Fin K, (cpGammaNeg K ρ k : ℂ) • H1 k) - (padeBarD0 K ρ : ℂ) • H01
  let T2 : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ :=
    (∑ k : Fin K, (cpGammaNeg K ρ k : ℂ) • H2 k) - (padeBarD0 K ρ : ℂ) • H02
  have hT1_supp : lobattoBoundaryProjC N1 * T1 = T1 := by
    simp only [T1, Matrix.mul_sub, Matrix.mul_sum, Matrix.mul_smul, hH1, hH01]
  have hT2_supp : T2 * lobattoBoundaryProjC N2 = T2 := by
    simp only [T2, Matrix.sub_mul, Matrix.sum_mul, Matrix.smul_mul, hH2, hH02]
  have hrow0 : (fun q2 ↦ T1 0 q2) = cpSegHistNegLeft ρ H01 H1 := by
    ext q2; simp [T1, cpSegHistNegLeft, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply]
  have hrow1 : (fun q2 ↦ T1 ⟨1, by omega⟩ q2) = cpSegHistNegRight hN1 ρ H01 H1 := by
    ext q2; simp [T1, cpSegHistNegRight, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply]
  have hcol0 : (fun q1 ↦ T2 q1 0) = cpSegHistNegBottom ρ H02 H2 := by
    ext q1; simp [T2, cpSegHistNegBottom, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply]
  have hcol1 : (fun q1 ↦ T2 q1 ⟨1, by omega⟩) = cpSegHistNegTop hN2 ρ H02 H2 := by
    ext q1; simp [T2, cpSegHistNegTop, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply]
  rw [cpHistoryNeg_def]
  change ((1 / 2 : ℂ) * α1⁻¹ * (α2⁻¹ ^ 2)) • (T1 * S2) +
    ((1 / 2 : ℂ) * (α1⁻¹ ^ 2) * α2⁻¹) • (S1 * T2) = _
  rw [← hT1_supp, lobattoBoundaryProjC_mul_mul_eq_vecMulVec hN1 T1 S2,
    ← hT2_supp, ← Matrix.mul_assoc S1 T2 (lobattoBoundaryProjC N2),
    mul_mul_lobattoBoundaryProjC_eq_vecMulVec hN2 S1 T2,
    hrow0, hrow1, hcol0, hcol1]

end Papers.arxiv_2405_16291
