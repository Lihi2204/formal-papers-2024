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

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2405_16291.NovelPadeSchemes
public import Papers.arxiv_2405_16291.PadeSchemes

import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Autonomous Kronecker System (Appendix A) and TBC Convolution Quadrature Schemes

Formalizes the Section 5.1 TBC convolution-quadrature schemes and the Appendix A autonomous
Kronecker block-matrix ODE system for Samardhi Yadav and Vishal Vaibhav, *"Transparent boundary
condition and its high frequency approximation for the Schrödinger equation on a rectangular
computational domain"* (`arXiv:2405.16291v1`), under standard Lean axioms:

1. **TBC Convolution Quadrature Schemes (Section 5.1)**:
   * `tbcCQBDF1Step`, `tbcCQBDF1Step_equiv`, `tbcCQTRStep`, `tbcCQTRStep_equiv`: nonlocal discrete
     TBC boundary equations (Section 5.1, pp. 16–17) proved algebraically equivalent to the
     eliminated implicit systems on `npImplicitLHS` and `npSegImplicitLeft`/`npSegImplicitRight`.
2. **Autonomous Kronecker Block-Matrix System (Appendix A)**:
   * `hfPadeGamma01`, `hfPadeGamma02`, `hfPadeGammak1M`, `hfPadeGammak1S`, `hfPadeGammak2M`,
     `hfPadeGammak2S`, `hfModifiedStiffness`, `appendixA_kronecker_main_eq`, `appendixAMatrix`,
     `appendixA_ode_equiv`, `appendixAMatrix_norm_bounded`: repaired Kronecker block-matrix
     representation $\partial_t \mathcal{V} = \mathcal{M}\mathcal{V}$ of size
     $(2K + 3)(N_1 + 1)(N_2 + 1)$ equivalent to `\eqref{eq:linear-sys-hf-pade}` and
     `\eqref{eq:odes-auxi-pade}`, together with norm boundedness of $\mathcal{M}$.
   * `erratum_appendixA_dk_kronecker_mismatch` and `erratum_appendixA_block_index_mismatch`:
     verified counterexamples for the two Appendix A typesetting errors.

Coercivity and unique solvability of the 1D/2D implicit step operators are proved in
`Papers.arxiv_2405_16291.ImplicitWellPosedness`.

## Source correspondence

* `fse2d_sq_lb_v1.tex`, Section 5.1 (lines 1997–2081) and Appendix A
  (`\label{app:auto-sys}`, lines 3362–3463).

## Formalization Notes

* `README.md#formalization-notes` documents the Appendix A Kronecker factor mismatch on the
  $d_k$ pole terms (`erratum_appendixA_dk_kronecker_mismatch`) and the block-index collision at
  $K + 1$ (`erratum_appendixA_block_index_mismatch`).
-/

@[expose] public section

namespace Papers.arxiv_2405_16291

open Complex Matrix
open scoped BigOperators Kronecker ComplexOrder Matrix.Norms.Elementwise

/-! ### Section 5.1: Discrete CQ-BDF1 and CQ-TR Equations for Exact TBC Segment IVPs -/

/-- One step of the Section 5.1 CQ-BDF1 discretization (pp. 16–17) for the semi-discrete TBC
system with temporal step $\rho = 1/\Delta t$ and CQ weights `cqWeightBDF1 (1/2)`. -/
def tbcCQBDF1Step {N1 N2 : ℕ} (d : RectDomain) (Δt : ℝ)
    (U : ℕ → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ)
    (Phi1 Phi2 : ℕ → ℕ → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) (j : ℕ) : Prop :=
  let ρ := 1 / Δt
  let M1 := lobattoMassMatrixC N1
  let M2 := lobattoMassMatrixC N2
  let S1 := lobattoStiffnessMatrixC N1
  let S2 := lobattoStiffnessMatrixC N2
  let L1 := lobattoBoundaryProjC N1
  let L2 := lobattoBoundaryProjC N2
  let β1 := rectBeta1 d
  let β2 := rectBeta2 d
  (Complex.I * (ρ : ℂ)) • (M1 * (U (j + 1) - U j) * M2) =
    (β1 : ℂ) • (S1 * U (j + 1) * M2) + (β2 : ℂ) • (M1 * U (j + 1) * S2) +
    phaseNegPiFour •
      (((Real.sqrt β1 : ℝ) : ℂ) •
          (cqFracStep ρ (1 / 2) (cqWeightBDF1 (1 / 2)) (fun s ↦ Phi1 s (j + 1)) j * M2) +
        ((Real.sqrt β2 : ℝ) : ℂ) •
          (M1 * cqFracStep ρ (1 / 2) (cqWeightBDF1 (1 / 2)) (fun s ↦ Phi2 (j + 1) s) j)) ∧
  (Phi1 (j + 1) (j + 1) = L1 * U (j + 1) ∧ Phi2 (j + 1) (j + 1) = U (j + 1) * L2) ∧
  (∀ m ≤ j,
    (Complex.I * (ρ : ℂ)) • (M1 * (Phi2 (j + 1) m - Phi2 j m)) =
      (β1 : ℂ) • (S1 * Phi2 (j + 1) m) +
      (phaseNegPiFour * ((Real.sqrt β1 : ℝ) : ℂ)) •
        cqFracStep ρ (1 / 2) (cqWeightBDF1 (1 / 2)) (fun s ↦ L1 * Phi2 s m) j) ∧
  (∀ m ≤ j,
    (Complex.I * (ρ : ℂ)) • ((Phi1 m (j + 1) - Phi1 m j) * M2) =
      (β2 : ℂ) • (Phi1 m (j + 1) * S2) +
      (phaseNegPiFour * ((Real.sqrt β2 : ℝ) : ℂ)) •
        cqFracStep ρ (1 / 2) (cqWeightBDF1 (1 / 2)) (fun s ↦ Phi1 m s * L2) j)

private lemma eq_iff_inv_irho_smul_sub_eq_zero' {m n : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (A B : Matrix (Fin m) (Fin n) ℂ) :
    A = B ↔ (Complex.I * (ρ : ℂ))⁻¹ • (A - B) = 0 := by
  have hirho : Complex.I * (ρ : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hρ.ne')
  rw [← sub_eq_zero]
  constructor
  · intro h; rw [h, smul_zero]
  · intro h
    have h' := congrArg ((Complex.I * (ρ : ℂ)) • ·) h
    rwa [smul_zero, smul_smul, mul_inv_cancel₀ hirho, one_smul] at h'

private lemma inv_irho_mul_beta {ρ β : ℝ} (hρ : 0 < ρ) (hβ : 0 < β) :
    -((Complex.I * (ρ : ℂ))⁻¹ * (β : ℂ)) = (stepAlpha ρ β)⁻¹ ^ 2 := by
  have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  rw [stepAlpha_inv_sq hρ hβ]
  push_cast
  calc -((Complex.I * (ρ : ℂ))⁻¹ * (β : ℂ))
      = -(β : ℂ) / (Complex.I * (ρ : ℂ)) := by ring
    _ = Complex.I * ((β : ℂ) / (ρ : ℂ)) := by
      rw [div_eq_iff (mul_ne_zero Complex.I_ne_zero hρc)]
      calc -(β : ℂ) = (Complex.I ^ 2) * (β : ℂ) := by rw [Complex.I_sq]; ring
        _ = Complex.I * ((β : ℂ) / (ρ : ℂ)) * (Complex.I * (ρ : ℂ)) := by field_simp [hρc]

private lemma inv_irho_mul_phaseNeg_sqrt {ρ β : ℝ} (hρ : 0 < ρ) (hβ : 0 < β) :
    -((Complex.I * (ρ : ℂ))⁻¹ * (phaseNegPiFour * ((Real.sqrt β : ℝ) : ℂ) *
      ((ρ ^ (1 / 2 : ℝ) : ℝ) : ℂ))) = (stepAlpha ρ β)⁻¹ := by
  have hsr : (Real.sqrt ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hρ).ne'
  have hsq : (Real.sqrt ρ : ℂ) ^ 2 = (ρ : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hρ.le]
  have hpow : ρ ^ (1 / 2 : ℝ) = Real.sqrt ρ := (Real.sqrt_eq_rpow ρ).symm
  have hI : -phaseNegPiFour / Complex.I = phasePosPiFour := by
    rw [div_eq_iff Complex.I_ne_zero, mul_comm, I_mul_phasePosPiFour]
  rw [hpow, stepAlpha_inv hρ hβ, Real.sqrt_div hβ.le]
  calc -((Complex.I * (ρ : ℂ))⁻¹ * (phaseNegPiFour * ((Real.sqrt β : ℝ) : ℂ) *
        ((Real.sqrt ρ : ℝ) : ℂ)))
      = (-phaseNegPiFour / Complex.I) * ((Real.sqrt β : ℝ) : ℂ) *
          ((Real.sqrt ρ : ℝ) : ℂ) / (ρ : ℂ) := by ring
    _ = phasePosPiFour * ((Real.sqrt β : ℝ) : ℂ) * ((Real.sqrt ρ : ℝ) : ℂ) /
          ((Real.sqrt ρ : ℂ) ^ 2) := by rw [hI, hsq]
    _ = ((Real.sqrt β / Real.sqrt ρ : ℝ) : ℂ) * phasePosPiFour := by
          push_cast; field_simp [hsr]

private lemma inv_irho_mul_phaseNeg_sqrt' {ρ β : ℝ} (hρ : 0 < ρ) (hβ : 0 < β) :
    -((Complex.I * (ρ : ℂ))⁻¹ * (phaseNegPiFour * ((Real.sqrt β : ℝ) : ℂ) *
      (Real.sqrt ρ : ℂ))) = (stepAlpha ρ β)⁻¹ := by
  simpa only [← Real.sqrt_eq_rpow ρ] using inv_irho_mul_phaseNeg_sqrt hρ hβ

private lemma cqFracStep_split_top {m n : ℕ} (ρ : ℝ) (ω : ℕ → ℝ) (_hω0 : ω 0 = 1)
    (F : ℕ → Matrix (Fin m) (Fin n) ℂ) (j : ℕ) :
    cqFracStep ρ (1 / 2) ω F j =
      ((ρ ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
        (F (j + 1) + ∑ k ∈ Finset.Icc 1 j, ((ω (j + 1 - k) : ℝ) : ℂ) • F k) :=
  cqFracStep_def ρ (1 / 2) ω F j

/-- Algebraic equivalence between the Section 5.1 uneliminated `tbcCQBDF1Step` equations and
the implicit linear systems (lines 2018–2050) using `npImplicitLHS`, `npSegImplicitLeft`, and
`npSegImplicitRight` with $\varpi = 1$. -/
theorem tbcCQBDF1Step_equiv {N1 N2 : ℕ} {d : RectDomain} (hd : d.IsNonDegenerate)
    {Δt : ℝ} (hΔt : 0 < Δt)
    (U : ℕ → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ)
    (Phi1 Phi2 : ℕ → ℕ → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) (j : ℕ) :
    let ρ := 1 / Δt
    let α1 := stepAlpha ρ (rectBeta1 d)
    let α2 := stepAlpha ρ (rectBeta2 d)
    let M1 := lobattoMassMatrixC N1
    let M2 := lobattoMassMatrixC N2
    let L1 := lobattoBoundaryProjC N1
    let L2 := lobattoBoundaryProjC N2
    let B := ∑ k ∈ Finset.Icc 1 j, ((cqWeightBDF1 (1 / 2) (j + 1 - k) : ℝ) : ℂ) •
      (α1⁻¹ • (Phi1 k (j + 1) * M2) + α2⁻¹ • (M1 * Phi2 (j + 1) k))
    tbcCQBDF1Step d Δt U Phi1 Phi2 j ↔
      (npImplicitLHS α1 α2 1 (U (j + 1)) = M1 * U j * M2 - B) ∧
      (Phi1 (j + 1) (j + 1) = L1 * U (j + 1) ∧ Phi2 (j + 1) (j + 1) = U (j + 1) * L2) ∧
      (∀ m ≤ j,
        npSegImplicitLeft α1 1 (Phi2 (j + 1) m) = M1 * Phi2 j m -
          ∑ k ∈ Finset.Icc 1 j, ((cqWeightBDF1 (1 / 2) (j + 1 - k) : ℝ) : ℂ) •
            (α1⁻¹ • (L1 * Phi2 k m))) ∧
      (∀ m ≤ j,
        npSegImplicitRight α2 1 (Phi1 m (j + 1)) = Phi1 m j * M2 -
          ∑ k ∈ Finset.Icc 1 j, ((cqWeightBDF1 (1 / 2) (j + 1 - k) : ℝ) : ℂ) •
            (α2⁻¹ • (Phi1 m k * L2))) := by
  intro ρ α1 α2 M1 M2 L1 L2 B
  have hρ : 0 < ρ := by positivity
  have hβ1 : 0 < rectBeta1 d := rectBeta1_pos hd
  have hβ2 : 0 < rectBeta2 d := rectBeta2_pos hd
  have hirho : Complex.I * (ρ : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hρ.ne')
  have hω0 : cqWeightBDF1 (1 / 2) 0 = 1 := cqWeightBDF1_zero (1 / 2)
  have hb1 := inv_irho_mul_beta hρ hβ1
  have hb2 := inv_irho_mul_beta hρ hβ2
  have hp1 := inv_irho_mul_phaseNeg_sqrt hρ hβ1
  have hp2 := inv_irho_mul_phaseNeg_sqrt hρ hβ2
  have hmain : ∀ (hdiag : Phi1 (j + 1) (j + 1) = L1 * U (j + 1) ∧
        Phi2 (j + 1) (j + 1) = U (j + 1) * L2),
      ((Complex.I * (ρ : ℂ)) • (M1 * (U (j + 1) - U j) * M2) =
        (rectBeta1 d : ℂ) • (lobattoStiffnessMatrixC N1 * U (j + 1) * M2) +
        (rectBeta2 d : ℂ) • (M1 * U (j + 1) * lobattoStiffnessMatrixC N2) +
        phaseNegPiFour •
          (((Real.sqrt (rectBeta1 d) : ℝ) : ℂ) •
              (cqFracStep ρ (1 / 2) (cqWeightBDF1 (1 / 2)) (fun s ↦ Phi1 s (j + 1)) j * M2) +
            ((Real.sqrt (rectBeta2 d) : ℝ) : ℂ) •
              (M1 * cqFracStep ρ (1 / 2) (cqWeightBDF1 (1 / 2)) (fun s ↦ Phi2 (j + 1) s) j))) ↔
      (npImplicitLHS α1 α2 1 (U (j + 1)) = M1 * U j * M2 - B) := by
    intro hdiag
    rw [eq_iff_inv_irho_smul_sub_eq_zero' hρ,
      cqFracStep_split_top ρ _ hω0 (fun s ↦ Phi1 s (j + 1)) j,
      cqFracStep_split_top ρ _ hω0 (fun s ↦ Phi2 (j + 1) s) j, hdiag.1, hdiag.2]
    have hdiff :
        (Complex.I * (ρ : ℂ))⁻¹ •
          ((Complex.I * (ρ : ℂ)) • (M1 * (U (j + 1) - U j) * M2) -
            ((rectBeta1 d : ℂ) • (lobattoStiffnessMatrixC N1 * U (j + 1) * M2) +
              (rectBeta2 d : ℂ) • (M1 * U (j + 1) * lobattoStiffnessMatrixC N2) +
              phaseNegPiFour •
                (((Real.sqrt (rectBeta1 d) : ℝ) : ℂ) •
                    ((((ρ ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
                      (L1 * U (j + 1) + ∑ k ∈ Finset.Icc 1 j,
                        ((cqWeightBDF1 (1 / 2) (j + 1 - k) : ℝ) : ℂ) • Phi1 k (j + 1))) * M2) +
                  ((Real.sqrt (rectBeta2 d) : ℝ) : ℂ) •
                    (M1 * (((ρ ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
                      (U (j + 1) * L2 + ∑ k ∈ Finset.Icc 1 j,
                        ((cqWeightBDF1 (1 / 2) (j + 1 - k) : ℝ) : ℂ) • Phi2 (j + 1) k)))))) =
          npImplicitLHS α1 α2 1 (U (j + 1)) - (M1 * U j * M2 - B) := by
      have hB1 : α1⁻¹ • ((∑ k ∈ Finset.Icc 1 j,
              ((cqWeightBDF1 (1 / 2) (j + 1 - k) : ℝ) : ℂ) • Phi1 k (j + 1)) * M2) +
            α2⁻¹ • (M1 * (∑ k ∈ Finset.Icc 1 j,
              ((cqWeightBDF1 (1 / 2) (j + 1 - k) : ℝ) : ℂ) • Phi2 (j + 1) k)) = B := by
        simp only [B, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
          Finset.smul_sum, smul_add, Finset.sum_add_distrib]
        congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ smul_comm _ _ _
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.mul_assoc, smul_sub, smul_add, smul_smul, inv_mul_cancel₀ hirho,
        one_smul, npImplicitLHS_def, Complex.ofReal_one]
      have h1 : (Complex.I * (ρ : ℂ))⁻¹ * (rectBeta1 d : ℂ) = -(α1⁻¹ ^ 2) := by
        linear_combination -hb1
      have h2 : (Complex.I * (ρ : ℂ))⁻¹ * (rectBeta2 d : ℂ) = -(α2⁻¹ ^ 2) := by
        linear_combination -hb2
      have h3 : (Complex.I * (ρ : ℂ))⁻¹ * (phaseNegPiFour * (((Real.sqrt (rectBeta1 d) : ℝ) : ℂ) *
          ((ρ ^ (1 / 2 : ℝ) : ℝ) : ℂ))) = -α1⁻¹ := by
        calc _ = (Complex.I * (ρ : ℂ))⁻¹ * (phaseNegPiFour * ((Real.sqrt (rectBeta1 d) : ℝ) : ℂ) *
              ((ρ ^ (1 / 2 : ℝ) : ℝ) : ℂ)) := by ring
          _ = -α1⁻¹ := by linear_combination -hp1
      have h4 : (Complex.I * (ρ : ℂ))⁻¹ * (phaseNegPiFour * (((Real.sqrt (rectBeta2 d) : ℝ) : ℂ) *
          ((ρ ^ (1 / 2 : ℝ) : ℝ) : ℂ))) = -α2⁻¹ := by
        calc _ = (Complex.I * (ρ : ℂ))⁻¹ * (phaseNegPiFour * ((Real.sqrt (rectBeta2 d) : ℝ) : ℂ) *
              ((ρ ^ (1 / 2 : ℝ) : ℝ) : ℂ)) := by ring
          _ = -α2⁻¹ := by linear_combination -hp2
      rw [h1, h2, h3, h4, ← hB1]
      generalize (∑ k ∈ Finset.Icc 1 j,
        ((cqWeightBDF1 (1 / 2) (j + 1 - k) : ℝ) : ℂ) • Phi1 k (j + 1)) * M2 = X1
      generalize M1 * (∑ k ∈ Finset.Icc 1 j,
        ((cqWeightBDF1 (1 / 2) (j + 1 - k) : ℝ) : ℂ) • Phi2 (j + 1) k) = X2
      module
    rw [hdiff, sub_eq_zero]
  have hseg2 : ∀ m,
      ((Complex.I * (ρ : ℂ)) • (M1 * (Phi2 (j + 1) m - Phi2 j m)) =
        (rectBeta1 d : ℂ) • (lobattoStiffnessMatrixC N1 * Phi2 (j + 1) m) +
        (phaseNegPiFour * ((Real.sqrt (rectBeta1 d) : ℝ) : ℂ)) •
          cqFracStep ρ (1 / 2) (cqWeightBDF1 (1 / 2)) (fun s ↦ L1 * Phi2 s m) j) ↔
      (npSegImplicitLeft α1 1 (Phi2 (j + 1) m) = M1 * Phi2 j m -
        ∑ k ∈ Finset.Icc 1 j, ((cqWeightBDF1 (1 / 2) (j + 1 - k) : ℝ) : ℂ) •
          (α1⁻¹ • (L1 * Phi2 k m))) := fun m ↦ by
    rw [eq_iff_inv_irho_smul_sub_eq_zero' hρ,
      cqFracStep_split_top ρ _ hω0 (fun s ↦ L1 * Phi2 s m) j]
    have hdiff :
        (Complex.I * (ρ : ℂ))⁻¹ •
          ((Complex.I * (ρ : ℂ)) • (M1 * (Phi2 (j + 1) m - Phi2 j m)) -
            ((rectBeta1 d : ℂ) • (lobattoStiffnessMatrixC N1 * Phi2 (j + 1) m) +
              (phaseNegPiFour * ((Real.sqrt (rectBeta1 d) : ℝ) : ℂ)) •
                (((ρ ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
                  (L1 * Phi2 (j + 1) m + ∑ k ∈ Finset.Icc 1 j,
                    ((cqWeightBDF1 (1 / 2) (j + 1 - k) : ℝ) : ℂ) • (L1 * Phi2 k m))))) =
          npSegImplicitLeft α1 1 (Phi2 (j + 1) m) - (M1 * Phi2 j m -
            ∑ k ∈ Finset.Icc 1 j, ((cqWeightBDF1 (1 / 2) (j + 1 - k) : ℝ) : ℂ) •
              (α1⁻¹ • (L1 * Phi2 k m))) := by
      have hC : α1⁻¹ • (∑ k ∈ Finset.Icc 1 j,
            ((cqWeightBDF1 (1 / 2) (j + 1 - k) : ℝ) : ℂ) • (L1 * Phi2 k m)) =
          ∑ k ∈ Finset.Icc 1 j, ((cqWeightBDF1 (1 / 2) (j + 1 - k) : ℝ) : ℂ) •
            (α1⁻¹ • (L1 * Phi2 k m)) := by
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ ↦ smul_comm _ _ _
      rw [← hC]
      simp only [Matrix.mul_sub, Matrix.add_mul, Matrix.smul_mul, smul_sub, smul_add, smul_smul,
        inv_mul_cancel₀ hirho, one_smul, npSegImplicitLeft_def, Complex.ofReal_one, one_mul, M1, L1]
      have h1 : (Complex.I * (ρ : ℂ))⁻¹ * (rectBeta1 d : ℂ) = -(α1⁻¹ ^ 2) := by
        linear_combination -hb1
      have h3 : (Complex.I * (ρ : ℂ))⁻¹ * (phaseNegPiFour * ((Real.sqrt (rectBeta1 d) : ℝ) : ℂ) *
          ((ρ ^ (1 / 2 : ℝ) : ℝ) : ℂ)) = -α1⁻¹ := by linear_combination -hp1
      rw [h1, h3]
      generalize ∑ k ∈ Finset.Icc 1 j,
        ((cqWeightBDF1 (1 / 2) (j + 1 - k) : ℝ) : ℂ) •
          (lobattoBoundaryProjC N1 * Phi2 k m) = XC
      module
    rw [hdiff, sub_eq_zero]
  have hseg1 : ∀ m,
      ((Complex.I * (ρ : ℂ)) • ((Phi1 m (j + 1) - Phi1 m j) * M2) =
        (rectBeta2 d : ℂ) • (Phi1 m (j + 1) * lobattoStiffnessMatrixC N2) +
        (phaseNegPiFour * ((Real.sqrt (rectBeta2 d) : ℝ) : ℂ)) •
          cqFracStep ρ (1 / 2) (cqWeightBDF1 (1 / 2)) (fun s ↦ Phi1 m s * L2) j) ↔
      (npSegImplicitRight α2 1 (Phi1 m (j + 1)) = Phi1 m j * M2 -
        ∑ k ∈ Finset.Icc 1 j, ((cqWeightBDF1 (1 / 2) (j + 1 - k) : ℝ) : ℂ) •
          (α2⁻¹ • (Phi1 m k * L2))) := fun m ↦ by
    rw [eq_iff_inv_irho_smul_sub_eq_zero' hρ,
      cqFracStep_split_top ρ _ hω0 (fun s ↦ Phi1 m s * L2) j]
    have hdiff :
        (Complex.I * (ρ : ℂ))⁻¹ •
          ((Complex.I * (ρ : ℂ)) • ((Phi1 m (j + 1) - Phi1 m j) * M2) -
            ((rectBeta2 d : ℂ) • (Phi1 m (j + 1) * lobattoStiffnessMatrixC N2) +
              (phaseNegPiFour * ((Real.sqrt (rectBeta2 d) : ℝ) : ℂ)) •
                (((ρ ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
                  (Phi1 m (j + 1) * L2 + ∑ k ∈ Finset.Icc 1 j,
                    ((cqWeightBDF1 (1 / 2) (j + 1 - k) : ℝ) : ℂ) • (Phi1 m k * L2))))) =
          npSegImplicitRight α2 1 (Phi1 m (j + 1)) - (Phi1 m j * M2 -
            ∑ k ∈ Finset.Icc 1 j, ((cqWeightBDF1 (1 / 2) (j + 1 - k) : ℝ) : ℂ) •
              (α2⁻¹ • (Phi1 m k * L2))) := by
      have hC : α2⁻¹ • (∑ k ∈ Finset.Icc 1 j,
            ((cqWeightBDF1 (1 / 2) (j + 1 - k) : ℝ) : ℂ) • (Phi1 m k * L2)) =
          ∑ k ∈ Finset.Icc 1 j, ((cqWeightBDF1 (1 / 2) (j + 1 - k) : ℝ) : ℂ) •
            (α2⁻¹ • (Phi1 m k * L2)) := by
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ ↦ smul_comm _ _ _
      rw [← hC]
      simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_smul, smul_sub, smul_add, smul_smul,
        inv_mul_cancel₀ hirho, one_smul, npSegImplicitRight_def, Complex.ofReal_one, one_mul,
        M2, L2]
      have h2 : (Complex.I * (ρ : ℂ))⁻¹ * (rectBeta2 d : ℂ) = -(α2⁻¹ ^ 2) := by
        linear_combination -hb2
      have h4 : (Complex.I * (ρ : ℂ))⁻¹ * (phaseNegPiFour * ((Real.sqrt (rectBeta2 d) : ℝ) : ℂ) *
          ((ρ ^ (1 / 2 : ℝ) : ℝ) : ℂ)) = -α2⁻¹ := by linear_combination -hp2
      rw [h2, h4]
      generalize ∑ k ∈ Finset.Icc 1 j,
        ((cqWeightBDF1 (1 / 2) (j + 1 - k) : ℝ) : ℂ) •
          (Phi1 m k * lobattoBoundaryProjC N2) = XC
      module
    rw [hdiff, sub_eq_zero]
  change (_ ∧ _ ∧ _ ∧ _) ↔ _
  constructor
  · rintro ⟨hm, hd', h2, h1⟩
    exact ⟨(hmain hd').mp hm, hd', fun m hmj ↦ (hseg2 m).mp (h2 m hmj),
      fun m hmj ↦ (hseg1 m).mp (h1 m hmj)⟩
  · rintro ⟨hm, hd', h2, h1⟩
    exact ⟨(hmain hd').mpr hm, hd', fun m hmj ↦ (hseg2 m).mpr (h2 m hmj),
      fun m hmj ↦ (hseg1 m).mpr (h1 m hmj)⟩

/-- One step of the Section 5.1 CQ-TR discretization (p. 17) for the semi-discrete TBC system
with temporal step $\rho = 2/\Delta t$, midpoint $U^{j+1/2} = \frac{1}{2}(U^{j+1} + U^j)$,
and TR weights `cqWeightTR (1/2)`. -/
def tbcCQTRStep {N1 N2 : ℕ} (d : RectDomain) (Δt : ℝ)
    (U : ℕ → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ)
    (Phi1 Phi2 : ℕ → ℕ → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) (j : ℕ) : Prop :=
  let ρ := 2 / Δt
  let M1 := lobattoMassMatrixC N1
  let M2 := lobattoMassMatrixC N2
  let S1 := lobattoStiffnessMatrixC N1
  let S2 := lobattoStiffnessMatrixC N2
  let L1 := lobattoBoundaryProjC N1
  let L2 := lobattoBoundaryProjC N2
  let β1 := rectBeta1 d
  let β2 := rectBeta2 d
  let Uhalf := (1 / 2 : ℂ) • (U (j + 1) + U j)
  let b1 : ℕ → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ := fun n ↦
    ∑ k ∈ Finset.Icc 1 n,
      ((cqWeightTR (1 / 2) (n - k) : ℝ) : ℂ) • (Phi1 k (j + 1) * M2)
  let b1Prev : ℕ → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ := fun n ↦
    ∑ k ∈ Finset.Icc 1 n,
      ((cqWeightTR (1 / 2) (n - k) : ℝ) : ℂ) • (Phi1 k j * M2)
  let b2 : ℕ → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ := fun n ↦
    ∑ k ∈ Finset.Icc 1 n,
      ((cqWeightTR (1 / 2) (n - k) : ℝ) : ℂ) • (M1 * Phi2 (j + 1) k)
  let b2Prev : ℕ → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ := fun n ↦
    ∑ k ∈ Finset.Icc 1 n,
      ((cqWeightTR (1 / 2) (n - k) : ℝ) : ℂ) • (M1 * Phi2 j k)
  let D1 := (Real.sqrt ρ : ℂ) • ((1 / 2 : ℂ) • (b1 (j + 1) + if j = 0 then 0 else b1Prev j))
  let D2 := (Real.sqrt ρ : ℂ) • ((1 / 2 : ℂ) • (b2 (j + 1) + if j = 0 then 0 else b2Prev j))
  (Complex.I * (ρ : ℂ)) • (M1 * (Uhalf - U j) * M2) =
    (β1 : ℂ) • (S1 * Uhalf * M2) + (β2 : ℂ) • (M1 * Uhalf * S2) +
    phaseNegPiFour •
      (((Real.sqrt β1 : ℝ) : ℂ) • D1 + ((Real.sqrt β2 : ℝ) : ℂ) • D2) ∧
  (Phi1 (j + 1) (j + 1) = L1 * U (j + 1) ∧ Phi2 (j + 1) (j + 1) = U (j + 1) * L2) ∧
  (∀ m ≤ j,
    let Phi2half := (1 / 2 : ℂ) • (Phi2 (j + 1) m + Phi2 j m)
    let c2 := fun n ↦ ∑ k ∈ Finset.Icc 1 n,
      ((cqWeightTR (1 / 2) (n - k) : ℝ) : ℂ) • (L1 * Phi2 k m)
    let D2m := (Real.sqrt ρ : ℂ) • ((1 / 2 : ℂ) • (c2 (j + 1) + if j = 0 then 0 else c2 j))
    (Complex.I * (ρ : ℂ)) • (M1 * (Phi2half - Phi2 j m)) =
      (β1 : ℂ) • (S1 * Phi2half) +
      (phaseNegPiFour * ((Real.sqrt β1 : ℝ) : ℂ)) • D2m) ∧
  (∀ m ≤ j,
    let Phi1half := (1 / 2 : ℂ) • (Phi1 m (j + 1) + Phi1 m j)
    let c1 := fun n ↦ ∑ k ∈ Finset.Icc 1 n,
      ((cqWeightTR (1 / 2) (n - k) : ℝ) : ℂ) • (Phi1 m k * L2)
    let D1m := (Real.sqrt ρ : ℂ) • ((1 / 2 : ℂ) • (c1 (j + 1) + if j = 0 then 0 else c1 j))
    (Complex.I * (ρ : ℂ)) • ((Phi1half - Phi1 m j) * M2) =
      (β2 : ℂ) • (Phi1half * S2) +
      (phaseNegPiFour * ((Real.sqrt β2 : ℝ) : ℂ)) • D1m)

private lemma tr_cq_split_top {m n : ℕ} (F : ℕ → Matrix (Fin m) (Fin n) ℂ) (j : ℕ) :
    (∑ k ∈ Finset.Icc 1 (j + 1), ((cqWeightTR (1 / 2) (j + 1 - k) : ℝ) : ℂ) • F k) =
      F (j + 1) + ∑ k ∈ Finset.Icc 1 j, ((cqWeightTR (1 / 2) (j + 1 - k) : ℝ) : ℂ) • F k := by
  have hmem : j + 1 ∈ Finset.Icc 1 (j + 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  rw [← Finset.add_sum_erase _ _ hmem, Nat.sub_self, cqWeightTR_zero, Complex.ofReal_one, one_smul]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext k; simp only [Finset.mem_erase, Finset.mem_Icc]; omega

/-- Algebraic equivalence between the Section 5.1 uneliminated `tbcCQTRStep` equations (with
diagonal initial consistency $\Phi_1^{j,j} = \Lambda_1 U^j$, $\Phi_2^{j,j} = U^j \Lambda_2$, and
initial boundary support $\Lambda_1 U^0 = 0$, $U^0 \Lambda_2 = 0$ from
$\mathrm{supp}\, u_0 \subset \Omega_i$ when $j = 0$) and the implicit midpoint systems
(lines 2058–2080) using `npImplicitLHS`, `npSegImplicitLeft`, and `npSegImplicitRight`. -/
theorem tbcCQTRStep_equiv {N1 N2 : ℕ} {d : RectDomain} (hd : d.IsNonDegenerate)
    {Δt : ℝ} (hΔt : 0 < Δt)
    (U : ℕ → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ)
    (Phi1 Phi2 : ℕ → ℕ → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) (j : ℕ)
    (hj0 : j = 0 → lobattoBoundaryProjC N1 * U 0 = 0 ∧ U 0 * lobattoBoundaryProjC N2 = 0)
    (hdiagPrev : Phi1 j j = lobattoBoundaryProjC N1 * U j ∧
      Phi2 j j = U j * lobattoBoundaryProjC N2) :
    let ρ := 2 / Δt
    let α1 := stepAlpha ρ (rectBeta1 d)
    let α2 := stepAlpha ρ (rectBeta2 d)
    let M1 := lobattoMassMatrixC N1
    let M2 := lobattoMassMatrixC N2
    let L1 := lobattoBoundaryProjC N1
    let L2 := lobattoBoundaryProjC N2
    let Uhalf := (1 / 2 : ℂ) • (U (j + 1) + U j)
    let B_next := ∑ k ∈ Finset.Icc 1 j, ((cqWeightTR (1 / 2) (j + 1 - k) : ℝ) : ℂ) •
      (α1⁻¹ • (Phi1 k (j + 1) * M2) + α2⁻¹ • (M1 * Phi2 (j + 1) k))
    let B_prev := ∑ k ∈ Finset.Icc 1 (j - 1), ((cqWeightTR (1 / 2) (j - k) : ℝ) : ℂ) •
      (α1⁻¹ • (Phi1 k j * M2) + α2⁻¹ • (M1 * Phi2 j k))
    let B_half := (1 / 2 : ℂ) • (B_next + B_prev)
    tbcCQTRStep d Δt U Phi1 Phi2 j ↔
      (npImplicitLHS α1 α2 1 Uhalf = M1 * U j * M2 - B_half) ∧
      (Phi1 (j + 1) (j + 1) = L1 * U (j + 1) ∧ Phi2 (j + 1) (j + 1) = U (j + 1) * L2) ∧
      (∀ m ≤ j,
        let Phi2half := (1 / 2 : ℂ) • (Phi2 (j + 1) m + Phi2 j m)
        let C2_next := ∑ k ∈ Finset.Icc 1 j, ((cqWeightTR (1 / 2) (j + 1 - k) : ℝ) : ℂ) •
          (α1⁻¹ • (L1 * Phi2 k m))
        let C2_prev := ∑ k ∈ Finset.Icc 1 (j - 1), ((cqWeightTR (1 / 2) (j - k) : ℝ) : ℂ) •
          (α1⁻¹ • (L1 * Phi2 k m))
        npSegImplicitLeft α1 1 Phi2half = M1 * Phi2 j m - (1 / 2 : ℂ) • (C2_next + C2_prev)) ∧
      (∀ m ≤ j,
        let Phi1half := (1 / 2 : ℂ) • (Phi1 m (j + 1) + Phi1 m j)
        let C1_next := ∑ k ∈ Finset.Icc 1 j, ((cqWeightTR (1 / 2) (j + 1 - k) : ℝ) : ℂ) •
          (α2⁻¹ • (Phi1 m k * L2))
        let C1_prev := ∑ k ∈ Finset.Icc 1 (j - 1), ((cqWeightTR (1 / 2) (j - k) : ℝ) : ℂ) •
          (α2⁻¹ • (Phi1 m k * L2))
        npSegImplicitRight α2 1 Phi1half = Phi1 m j * M2 - (1 / 2 : ℂ) • (C1_next + C1_prev)) := by
  intro ρ α1 α2 M1 M2 L1 L2 Uhalf B_next B_prev B_half
  have hρ : 0 < ρ := by positivity
  have hβ1 : 0 < rectBeta1 d := rectBeta1_pos hd
  have hβ2 : 0 < rectBeta2 d := rectBeta2_pos hd
  have hirho : Complex.I * (ρ : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hρ.ne')
  have hb1 := inv_irho_mul_beta hρ hβ1
  have hb2 := inv_irho_mul_beta hρ hβ2
  have hp1 := inv_irho_mul_phaseNeg_sqrt' hρ hβ1
  have hp2 := inv_irho_mul_phaseNeg_sqrt' hρ hβ2
  have hsplit_prev : ∀ {p q : ℕ} (F : ℕ → Matrix (Fin p) (Fin q) ℂ),
      F 0 = 0 →
      (if j = 0 then 0 else ∑ k ∈ Finset.Icc 1 j, ((cqWeightTR (1 / 2) (j - k) : ℝ) : ℂ) • F k) =
        F j + ∑ k ∈ Finset.Icc 1 (j - 1), ((cqWeightTR (1 / 2) (j - k) : ℝ) : ℂ) • F k := by
    intro p q F hF0
    rcases eq_or_ne j 0 with rfl | hj_ne
    · simp [hF0]
    · obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_iff_ne_zero.mpr hj_ne)
      rw [ite_eq_right fun h ↦ absurd h hj_ne]
      simpa only [Nat.add_sub_cancel] using tr_cq_split_top F j'
  have hmain : ∀ (hdiag : Phi1 (j + 1) (j + 1) = L1 * U (j + 1) ∧
        Phi2 (j + 1) (j + 1) = U (j + 1) * L2),
      ((Complex.I * (ρ : ℂ)) • (M1 * (Uhalf - U j) * M2) =
        (rectBeta1 d : ℂ) • (lobattoStiffnessMatrixC N1 * Uhalf * M2) +
        (rectBeta2 d : ℂ) • (M1 * Uhalf * lobattoStiffnessMatrixC N2) +
        phaseNegPiFour •
          (((Real.sqrt (rectBeta1 d) : ℝ) : ℂ) •
              ((Real.sqrt ρ : ℂ) • ((1 / 2 : ℂ) •
                ((∑ k ∈ Finset.Icc 1 (j + 1),
                    ((cqWeightTR (1 / 2) (j + 1 - k) : ℝ) : ℂ) • (Phi1 k (j + 1) * M2)) +
                  if j = 0 then 0 else
                    ∑ k ∈ Finset.Icc 1 j,
                      ((cqWeightTR (1 / 2) (j - k) : ℝ) : ℂ) • (Phi1 k j * M2)))) +
            ((Real.sqrt (rectBeta2 d) : ℝ) : ℂ) •
              ((Real.sqrt ρ : ℂ) • ((1 / 2 : ℂ) •
                ((∑ k ∈ Finset.Icc 1 (j + 1),
                    ((cqWeightTR (1 / 2) (j + 1 - k) : ℝ) : ℂ) • (M1 * Phi2 (j + 1) k)) +
                  if j = 0 then 0 else
                    ∑ k ∈ Finset.Icc 1 j,
                      ((cqWeightTR (1 / 2) (j - k) : ℝ) : ℂ) • (M1 * Phi2 j k)))))) ↔
      (npImplicitLHS α1 α2 1 Uhalf = M1 * U j * M2 - B_half) := by
    intro hdiag
    have hP10 : (if j = 0 then 0 else
          ∑ k ∈ Finset.Icc 1 j, ((cqWeightTR (1 / 2) (j - k) : ℝ) : ℂ) • (Phi1 k j * M2)) =
        Phi1 j j * M2 + ∑ k ∈ Finset.Icc 1 (j - 1),
          ((cqWeightTR (1 / 2) (j - k) : ℝ) : ℂ) • (Phi1 k j * M2) := by
      rcases eq_or_ne j 0 with rfl | hj_ne
      · have h0 : Phi1 0 0 * M2 = 0 := by rw [hdiagPrev.1, (hj0 rfl).1, Matrix.zero_mul]
        simpa using hsplit_prev (fun k ↦ Phi1 k 0 * M2) h0
      · obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_iff_ne_zero.mpr hj_ne)
        rw [ite_eq_right fun h ↦ absurd h hj_ne]
        simpa only [Nat.add_sub_cancel] using tr_cq_split_top (fun k ↦ Phi1 k (j' + 1) * M2) j'
    have hP20 : (if j = 0 then 0 else
          ∑ k ∈ Finset.Icc 1 j, ((cqWeightTR (1 / 2) (j - k) : ℝ) : ℂ) • (M1 * Phi2 j k)) =
        M1 * Phi2 j j + ∑ k ∈ Finset.Icc 1 (j - 1),
          ((cqWeightTR (1 / 2) (j - k) : ℝ) : ℂ) • (M1 * Phi2 j k) := by
      rcases eq_or_ne j 0 with rfl | hj_ne
      · have h0 : M1 * Phi2 0 0 = 0 := by rw [hdiagPrev.2, (hj0 rfl).2, Matrix.mul_zero]
        simpa using hsplit_prev (fun k ↦ M1 * Phi2 0 k) h0
      · obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_iff_ne_zero.mpr hj_ne)
        rw [ite_eq_right fun h ↦ absurd h hj_ne]
        simpa only [Nat.add_sub_cancel] using tr_cq_split_top (fun k ↦ M1 * Phi2 (j' + 1) k) j'
    rw [eq_iff_inv_irho_smul_sub_eq_zero' hρ,
      tr_cq_split_top (fun k ↦ Phi1 k (j + 1) * M2) j,
      tr_cq_split_top (fun k ↦ M1 * Phi2 (j + 1) k) j,
      hP10, hP20, hdiag.1, hdiag.2, hdiagPrev.1, hdiagPrev.2]
    have hBn : α1⁻¹ • (∑ k ∈ Finset.Icc 1 j,
            ((cqWeightTR (1 / 2) (j + 1 - k) : ℝ) : ℂ) • (Phi1 k (j + 1) * M2)) +
          α2⁻¹ • (∑ k ∈ Finset.Icc 1 j,
            ((cqWeightTR (1 / 2) (j + 1 - k) : ℝ) : ℂ) • (M1 * Phi2 (j + 1) k)) = B_next := by
      simp only [B_next, Finset.smul_sum, smul_add, Finset.sum_add_distrib]
      congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ smul_comm _ _ _
    have hBp : α1⁻¹ • (∑ k ∈ Finset.Icc 1 (j - 1),
            ((cqWeightTR (1 / 2) (j - k) : ℝ) : ℂ) • (Phi1 k j * M2)) +
          α2⁻¹ • (∑ k ∈ Finset.Icc 1 (j - 1),
            ((cqWeightTR (1 / 2) (j - k) : ℝ) : ℂ) • (M1 * Phi2 j k)) = B_prev := by
      simp only [B_prev, Finset.smul_sum, smul_add, Finset.sum_add_distrib]
      congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ smul_comm _ _ _
    have hU1 : (1 / 2 : ℂ) • (L1 * U (j + 1) * M2 + L1 * U j * M2) = L1 * Uhalf * M2 := by
      simp only [Uhalf, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add]
    have hU2 : (1 / 2 : ℂ) • (M1 * (U (j + 1) * L2) + M1 * (U j * L2)) = M1 * Uhalf * L2 := by
      simp only [Uhalf, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
        Matrix.mul_assoc]
    have hdiff :
        (Complex.I * (ρ : ℂ))⁻¹ •
          ((Complex.I * (ρ : ℂ)) • (M1 * (Uhalf - U j) * M2) -
            ((rectBeta1 d : ℂ) • (lobattoStiffnessMatrixC N1 * Uhalf * M2) +
              (rectBeta2 d : ℂ) • (M1 * Uhalf * lobattoStiffnessMatrixC N2) +
              phaseNegPiFour •
                (((Real.sqrt (rectBeta1 d) : ℝ) : ℂ) •
                    ((Real.sqrt ρ : ℂ) • ((1 / 2 : ℂ) •
                      ((L1 * U (j + 1) * M2 + ∑ k ∈ Finset.Icc 1 j,
                          ((cqWeightTR (1 / 2) (j + 1 - k) : ℝ) : ℂ) • (Phi1 k (j + 1) * M2)) +
                        (L1 * U j * M2 + ∑ k ∈ Finset.Icc 1 (j - 1),
                          ((cqWeightTR (1 / 2) (j - k) : ℝ) : ℂ) • (Phi1 k j * M2))))) +
                  ((Real.sqrt (rectBeta2 d) : ℝ) : ℂ) •
                    ((Real.sqrt ρ : ℂ) • ((1 / 2 : ℂ) •
                      ((M1 * (U (j + 1) * L2) + ∑ k ∈ Finset.Icc 1 j,
                          ((cqWeightTR (1 / 2) (j + 1 - k) : ℝ) : ℂ) • (M1 * Phi2 (j + 1) k)) +
                        (M1 * (U j * L2) + ∑ k ∈ Finset.Icc 1 (j - 1),
                          ((cqWeightTR (1 / 2) (j - k) : ℝ) : ℂ) • (M1 * Phi2 j k)))))))) =
          npImplicitLHS α1 α2 1 Uhalf - (M1 * U j * M2 - B_half) := by
      have h1 : (Complex.I * (ρ : ℂ))⁻¹ * (rectBeta1 d : ℂ) = -(α1⁻¹ ^ 2) := by
        linear_combination -hb1
      have h2 : (Complex.I * (ρ : ℂ))⁻¹ * (rectBeta2 d : ℂ) = -(α2⁻¹ ^ 2) := by
        linear_combination -hb2
      have h3 : (Complex.I * (ρ : ℂ))⁻¹ * (phaseNegPiFour * (((Real.sqrt (rectBeta1 d) : ℝ) : ℂ) *
          (Real.sqrt ρ : ℂ))) = -α1⁻¹ := by
        calc _ = (Complex.I * (ρ : ℂ))⁻¹ * (phaseNegPiFour * ((Real.sqrt (rectBeta1 d) : ℝ) : ℂ) *
              (Real.sqrt ρ : ℂ)) := by ring
          _ = -α1⁻¹ := by linear_combination -hp1
      have h4 : (Complex.I * (ρ : ℂ))⁻¹ * (phaseNegPiFour * (((Real.sqrt (rectBeta2 d) : ℝ) : ℂ) *
          (Real.sqrt ρ : ℂ))) = -α2⁻¹ := by
        calc _ = (Complex.I * (ρ : ℂ))⁻¹ * (phaseNegPiFour * ((Real.sqrt (rectBeta2 d) : ℝ) : ℂ) *
              (Real.sqrt ρ : ℂ)) := by ring
          _ = -α2⁻¹ := by linear_combination -hp2
      have hre1 : (1 / 2 : ℂ) •
            ((L1 * U (j + 1) * M2 + ∑ k ∈ Finset.Icc 1 j,
                ((cqWeightTR (1 / 2) (j + 1 - k) : ℝ) : ℂ) • (Phi1 k (j + 1) * M2)) +
              (L1 * U j * M2 + ∑ k ∈ Finset.Icc 1 (j - 1),
                ((cqWeightTR (1 / 2) (j - k) : ℝ) : ℂ) • (Phi1 k j * M2))) =
          L1 * Uhalf * M2 + (1 / 2 : ℂ) •
            ((∑ k ∈ Finset.Icc 1 j,
                ((cqWeightTR (1 / 2) (j + 1 - k) : ℝ) : ℂ) • (Phi1 k (j + 1) * M2)) +
              (∑ k ∈ Finset.Icc 1 (j - 1),
                ((cqWeightTR (1 / 2) (j - k) : ℝ) : ℂ) • (Phi1 k j * M2))) := by
        rw [← hU1]; module
      have hre2 : (1 / 2 : ℂ) •
            ((M1 * (U (j + 1) * L2) + ∑ k ∈ Finset.Icc 1 j,
                ((cqWeightTR (1 / 2) (j + 1 - k) : ℝ) : ℂ) • (M1 * Phi2 (j + 1) k)) +
              (M1 * (U j * L2) + ∑ k ∈ Finset.Icc 1 (j - 1),
                ((cqWeightTR (1 / 2) (j - k) : ℝ) : ℂ) • (M1 * Phi2 j k))) =
          M1 * Uhalf * L2 + (1 / 2 : ℂ) •
            ((∑ k ∈ Finset.Icc 1 j,
                ((cqWeightTR (1 / 2) (j + 1 - k) : ℝ) : ℂ) • (M1 * Phi2 (j + 1) k)) +
              (∑ k ∈ Finset.Icc 1 (j - 1),
                ((cqWeightTR (1 / 2) (j - k) : ℝ) : ℂ) • (M1 * Phi2 j k))) := by
        rw [← hU2]; module
      rw [hre1, hre2]
      simp only [Matrix.sub_mul, Matrix.mul_sub, smul_sub, smul_add, smul_smul,
        inv_mul_cancel₀ hirho, one_smul, npImplicitLHS_def, Complex.ofReal_one, B_half]
      rw [← hBn, ← hBp]
      simp only [smul_add, smul_smul]
      rw [h1, h2]
      have h3' : (Complex.I * (ρ : ℂ))⁻¹ * (phaseNegPiFour * (((Real.sqrt (rectBeta1 d) : ℝ) : ℂ) *
          ((Real.sqrt ρ : ℂ) * (1 / 2 : ℂ)))) = -(α1⁻¹ * (1 / 2 : ℂ)) := by
        calc _ = ((Complex.I * (ρ : ℂ))⁻¹ * (phaseNegPiFour *
              (((Real.sqrt (rectBeta1 d) : ℝ) : ℂ) * (Real.sqrt ρ : ℂ)))) * (1 / 2 : ℂ) := by ring
          _ = -(α1⁻¹ * (1 / 2 : ℂ)) := by rw [h3]; ring
      have h4' : (Complex.I * (ρ : ℂ))⁻¹ * (phaseNegPiFour * (((Real.sqrt (rectBeta2 d) : ℝ) : ℂ) *
          ((Real.sqrt ρ : ℂ) * (1 / 2 : ℂ)))) = -(α2⁻¹ * (1 / 2 : ℂ)) := by
        calc _ = ((Complex.I * (ρ : ℂ))⁻¹ * (phaseNegPiFour *
              (((Real.sqrt (rectBeta2 d) : ℝ) : ℂ) * (Real.sqrt ρ : ℂ)))) * (1 / 2 : ℂ) := by ring
          _ = -(α2⁻¹ * (1 / 2 : ℂ)) := by rw [h4]; ring
      rw [h3, h4, h3', h4']
      generalize ∑ k ∈ Finset.Icc 1 j,
        ((cqWeightTR (1 / 2) (j + 1 - k) : ℝ) : ℂ) • (Phi1 k (j + 1) * M2) = X1n
      generalize ∑ k ∈ Finset.Icc 1 (j - 1),
        ((cqWeightTR (1 / 2) (j - k) : ℝ) : ℂ) • (Phi1 k j * M2) = X1p
      generalize ∑ k ∈ Finset.Icc 1 j,
        ((cqWeightTR (1 / 2) (j + 1 - k) : ℝ) : ℂ) • (M1 * Phi2 (j + 1) k) = X2n
      generalize ∑ k ∈ Finset.Icc 1 (j - 1),
        ((cqWeightTR (1 / 2) (j - k) : ℝ) : ℂ) • (M1 * Phi2 j k) = X2p
      module
    rw [hdiff, sub_eq_zero]
  have hseg2 : ∀ m ≤ j,
      let Phi2half := (1 / 2 : ℂ) • (Phi2 (j + 1) m + Phi2 j m)
      let c2 := fun n ↦ ∑ k ∈ Finset.Icc 1 n,
        ((cqWeightTR (1 / 2) (n - k) : ℝ) : ℂ) • (L1 * Phi2 k m)
      let D2m := (Real.sqrt ρ : ℂ) • ((1 / 2 : ℂ) • (c2 (j + 1) + if j = 0 then 0 else c2 j))
      let C2_next := ∑ k ∈ Finset.Icc 1 j, ((cqWeightTR (1 / 2) (j + 1 - k) : ℝ) : ℂ) •
        (α1⁻¹ • (L1 * Phi2 k m))
      let C2_prev := ∑ k ∈ Finset.Icc 1 (j - 1), ((cqWeightTR (1 / 2) (j - k) : ℝ) : ℂ) •
        (α1⁻¹ • (L1 * Phi2 k m))
      ((Complex.I * (ρ : ℂ)) • (M1 * (Phi2half - Phi2 j m)) =
        (rectBeta1 d : ℂ) • (lobattoStiffnessMatrixC N1 * Phi2half) +
        (phaseNegPiFour * ((Real.sqrt (rectBeta1 d) : ℝ) : ℂ)) • D2m) ↔
      (npSegImplicitLeft α1 1 Phi2half = M1 * Phi2 j m - (1 / 2 : ℂ) • (C2_next + C2_prev)) := by
    intro m hmj Phi2half c2 D2m C2_next C2_prev
    rw [eq_iff_inv_irho_smul_sub_eq_zero' hρ]
    have hc2_prev : (if j = 0 then 0 else c2 j) =
        L1 * Phi2 j m + ∑ k ∈ Finset.Icc 1 (j - 1),
          ((cqWeightTR (1 / 2) (j - k) : ℝ) : ℂ) • (L1 * Phi2 k m) := by
      rcases eq_or_ne j 0 with rfl | hj_ne
      · have hm0 : m = 0 := Nat.eq_zero_of_le_zero hmj
        subst hm0
        have h0 : L1 * Phi2 0 0 = 0 := by
          rw [hdiagPrev.2, ← Matrix.mul_assoc, (hj0 rfl).1, Matrix.zero_mul]
        simpa [c2] using hsplit_prev (fun k ↦ L1 * Phi2 k 0) h0
      · obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_iff_ne_zero.mpr hj_ne)
        rw [ite_eq_right fun h ↦ absurd h hj_ne]
        simpa only [c2, Nat.add_sub_cancel] using tr_cq_split_top (fun k ↦ L1 * Phi2 k m) j'
    have hD2 : D2m = (Real.sqrt ρ : ℂ) • (L1 * Phi2half + (1 / 2 : ℂ) •
        ((∑ k ∈ Finset.Icc 1 j, ((cqWeightTR (1 / 2) (j + 1 - k) : ℝ) : ℂ) • (L1 * Phi2 k m)) +
          (∑ k ∈ Finset.Icc 1 (j - 1), ((cqWeightTR (1 / 2) (j - k) : ℝ) : ℂ) •
            (L1 * Phi2 k m)))) := by
      change (Real.sqrt ρ : ℂ) • ((1 / 2 : ℂ) • (c2 (j + 1) + if j = 0 then 0 else c2 j)) = _
      rw [hc2_prev]
      refine congrArg ((Real.sqrt ρ : ℂ) • ·) ?_
      simp only [c2, tr_cq_split_top (fun k ↦ L1 * Phi2 k m) j, Phi2half, Matrix.mul_smul,
        Matrix.mul_add]
      module
    have hCn : α1⁻¹ • (∑ k ∈ Finset.Icc 1 j,
        ((cqWeightTR (1 / 2) (j + 1 - k) : ℝ) : ℂ) • (L1 * Phi2 k m)) = C2_next := by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ ↦ smul_comm _ _ _
    have hCp : α1⁻¹ • (∑ k ∈ Finset.Icc 1 (j - 1),
        ((cqWeightTR (1 / 2) (j - k) : ℝ) : ℂ) • (L1 * Phi2 k m)) = C2_prev := by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ ↦ smul_comm _ _ _
    rw [hD2]
    have hdiff :
        (Complex.I * (ρ : ℂ))⁻¹ •
          ((Complex.I * (ρ : ℂ)) • (M1 * (Phi2half - Phi2 j m)) -
            ((rectBeta1 d : ℂ) • (lobattoStiffnessMatrixC N1 * Phi2half) +
               (phaseNegPiFour * ((Real.sqrt (rectBeta1 d) : ℝ) : ℂ)) •
                ((Real.sqrt ρ : ℂ) • (L1 * Phi2half + (1 / 2 : ℂ) •
                  ((∑ k ∈ Finset.Icc 1 j,
                      ((cqWeightTR (1 / 2) (j + 1 - k) : ℝ) : ℂ) • (L1 * Phi2 k m)) +
                    (∑ k ∈ Finset.Icc 1 (j - 1),
                      ((cqWeightTR (1 / 2) (j - k) : ℝ) : ℂ) • (L1 * Phi2 k m))))))) =
          npSegImplicitLeft α1 1 Phi2half -
            (M1 * Phi2 j m - (1 / 2 : ℂ) • (C2_next + C2_prev)) := by
      rw [npSegImplicitLeft_def]
      simp only [Matrix.mul_sub, Matrix.add_mul, Matrix.smul_mul, smul_sub, smul_add, smul_smul,
        inv_mul_cancel₀ hirho, one_smul, Complex.ofReal_one, one_mul, M1, L1]
      rw [← hCn, ← hCp]
      simp only [smul_smul, L1]
      have h1 : (Complex.I * (ρ : ℂ))⁻¹ * (rectBeta1 d : ℂ) = -(α1⁻¹ ^ 2) := by
        linear_combination -hb1
      have h3 : (Complex.I * (ρ : ℂ))⁻¹ * (phaseNegPiFour * ((Real.sqrt (rectBeta1 d) : ℝ) : ℂ) *
          (Real.sqrt ρ : ℂ)) = -α1⁻¹ := by linear_combination -hp1
      have h3' : (Complex.I * (ρ : ℂ))⁻¹ * (phaseNegPiFour * ((Real.sqrt (rectBeta1 d) : ℝ) : ℂ) *
          ((Real.sqrt ρ : ℂ) * (1 / 2 : ℂ))) = -(α1⁻¹ * (1 / 2 : ℂ)) := by
        calc _ = ((Complex.I * (ρ : ℂ))⁻¹ * (phaseNegPiFour * ((Real.sqrt (rectBeta1 d) : ℝ) : ℂ) *
              (Real.sqrt ρ : ℂ))) * (1 / 2 : ℂ) := by ring
          _ = -(α1⁻¹ * (1 / 2 : ℂ)) := by rw [h3]; ring
      rw [h1, h3, h3']
      generalize ∑ k ∈ Finset.Icc 1 j,
        ((cqWeightTR (1 / 2) (j + 1 - k) : ℝ) : ℂ) • (lobattoBoundaryProjC N1 * Phi2 k m) = Xn
      generalize ∑ k ∈ Finset.Icc 1 (j - 1),
        ((cqWeightTR (1 / 2) (j - k) : ℝ) : ℂ) • (lobattoBoundaryProjC N1 * Phi2 k m) = Xp
      module
    rw [hdiff, sub_eq_zero]
  have hseg1 : ∀ m ≤ j,
      let Phi1half := (1 / 2 : ℂ) • (Phi1 m (j + 1) + Phi1 m j)
      let c1 := fun n ↦ ∑ k ∈ Finset.Icc 1 n,
        ((cqWeightTR (1 / 2) (n - k) : ℝ) : ℂ) • (Phi1 m k * L2)
      let D1m := (Real.sqrt ρ : ℂ) • ((1 / 2 : ℂ) • (c1 (j + 1) + if j = 0 then 0 else c1 j))
      let C1_next := ∑ k ∈ Finset.Icc 1 j, ((cqWeightTR (1 / 2) (j + 1 - k) : ℝ) : ℂ) •
        (α2⁻¹ • (Phi1 m k * L2))
      let C1_prev := ∑ k ∈ Finset.Icc 1 (j - 1), ((cqWeightTR (1 / 2) (j - k) : ℝ) : ℂ) •
        (α2⁻¹ • (Phi1 m k * L2))
      ((Complex.I * (ρ : ℂ)) • ((Phi1half - Phi1 m j) * M2) =
        (rectBeta2 d : ℂ) • (Phi1half * lobattoStiffnessMatrixC N2) +
        (phaseNegPiFour * ((Real.sqrt (rectBeta2 d) : ℝ) : ℂ)) • D1m) ↔
      (npSegImplicitRight α2 1 Phi1half = Phi1 m j * M2 - (1 / 2 : ℂ) • (C1_next + C1_prev)) := by
    intro m hmj Phi1half c1 D1m C1_next C1_prev
    rw [eq_iff_inv_irho_smul_sub_eq_zero' hρ]
    have hc1_prev : (if j = 0 then 0 else c1 j) =
        Phi1 m j * L2 + ∑ k ∈ Finset.Icc 1 (j - 1),
          ((cqWeightTR (1 / 2) (j - k) : ℝ) : ℂ) • (Phi1 m k * L2) := by
      rcases eq_or_ne j 0 with rfl | hj_ne
      · have hm0 : m = 0 := Nat.eq_zero_of_le_zero hmj
        subst hm0
        have h0 : Phi1 0 0 * L2 = 0 := by
          rw [hdiagPrev.1, Matrix.mul_assoc, (hj0 rfl).2, Matrix.mul_zero]
        simpa [c1] using hsplit_prev (fun k ↦ Phi1 0 k * L2) h0
      · obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_iff_ne_zero.mpr hj_ne)
        rw [ite_eq_right fun h ↦ absurd h hj_ne]
        simpa only [c1, Nat.add_sub_cancel] using tr_cq_split_top (fun k ↦ Phi1 m k * L2) j'
    have hD1 : D1m = (Real.sqrt ρ : ℂ) • (Phi1half * L2 + (1 / 2 : ℂ) •
        ((∑ k ∈ Finset.Icc 1 j, ((cqWeightTR (1 / 2) (j + 1 - k) : ℝ) : ℂ) • (Phi1 m k * L2)) +
          (∑ k ∈ Finset.Icc 1 (j - 1), ((cqWeightTR (1 / 2) (j - k) : ℝ) : ℂ) •
            (Phi1 m k * L2)))) := by
      change (Real.sqrt ρ : ℂ) • ((1 / 2 : ℂ) • (c1 (j + 1) + if j = 0 then 0 else c1 j)) = _
      rw [hc1_prev]
      refine congrArg ((Real.sqrt ρ : ℂ) • ·) ?_
      simp only [c1, tr_cq_split_top (fun k ↦ Phi1 m k * L2) j, Phi1half, Matrix.smul_mul,
        Matrix.add_mul]
      module
    have hCn : α2⁻¹ • (∑ k ∈ Finset.Icc 1 j,
        ((cqWeightTR (1 / 2) (j + 1 - k) : ℝ) : ℂ) • (Phi1 m k * L2)) = C1_next := by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ ↦ smul_comm _ _ _
    have hCp : α2⁻¹ • (∑ k ∈ Finset.Icc 1 (j - 1),
        ((cqWeightTR (1 / 2) (j - k) : ℝ) : ℂ) • (Phi1 m k * L2)) = C1_prev := by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ ↦ smul_comm _ _ _
    rw [hD1]
    have hdiff :
        (Complex.I * (ρ : ℂ))⁻¹ •
          ((Complex.I * (ρ : ℂ)) • ((Phi1half - Phi1 m j) * M2) -
            ((rectBeta2 d : ℂ) • (Phi1half * lobattoStiffnessMatrixC N2) +
              (phaseNegPiFour * ((Real.sqrt (rectBeta2 d) : ℝ) : ℂ)) •
                ((Real.sqrt ρ : ℂ) • (Phi1half * L2 + (1 / 2 : ℂ) •
                  ((∑ k ∈ Finset.Icc 1 j,
                      ((cqWeightTR (1 / 2) (j + 1 - k) : ℝ) : ℂ) • (Phi1 m k * L2)) +
                    (∑ k ∈ Finset.Icc 1 (j - 1),
                      ((cqWeightTR (1 / 2) (j - k) : ℝ) : ℂ) • (Phi1 m k * L2))))))) =
          npSegImplicitRight α2 1 Phi1half -
            (Phi1 m j * M2 - (1 / 2 : ℂ) • (C1_next + C1_prev)) := by
      rw [npSegImplicitRight_def]
      simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_smul, smul_sub, smul_add, smul_smul,
        inv_mul_cancel₀ hirho, one_smul, Complex.ofReal_one, one_mul, M2, L2]
      rw [← hCn, ← hCp]
      simp only [smul_smul, L2]
      have h2 : (Complex.I * (ρ : ℂ))⁻¹ * (rectBeta2 d : ℂ) = -(α2⁻¹ ^ 2) := by
        linear_combination -hb2
      have h4 : (Complex.I * (ρ : ℂ))⁻¹ * (phaseNegPiFour * ((Real.sqrt (rectBeta2 d) : ℝ) : ℂ) *
          (Real.sqrt ρ : ℂ)) = -α2⁻¹ := by linear_combination -hp2
      have h4' : (Complex.I * (ρ : ℂ))⁻¹ * (phaseNegPiFour * ((Real.sqrt (rectBeta2 d) : ℝ) : ℂ) *
          ((Real.sqrt ρ : ℂ) * (1 / 2 : ℂ))) = -(α2⁻¹ * (1 / 2 : ℂ)) := by
        calc _ = ((Complex.I * (ρ : ℂ))⁻¹ * (phaseNegPiFour * ((Real.sqrt (rectBeta2 d) : ℝ) : ℂ) *
              (Real.sqrt ρ : ℂ))) * (1 / 2 : ℂ) := by ring
          _ = -(α2⁻¹ * (1 / 2 : ℂ)) := by rw [h4]; ring
      rw [h2, h4, h4']
      generalize ∑ k ∈ Finset.Icc 1 j,
        ((cqWeightTR (1 / 2) (j + 1 - k) : ℝ) : ℂ) • (Phi1 m k * lobattoBoundaryProjC N2) = Xn
      generalize ∑ k ∈ Finset.Icc 1 (j - 1),
        ((cqWeightTR (1 / 2) (j - k) : ℝ) : ℂ) • (Phi1 m k * lobattoBoundaryProjC N2) = Xp
      module
    rw [hdiff, sub_eq_zero]
  change (_ ∧ _ ∧ _ ∧ _) ↔ _
  constructor
  · rintro ⟨hm, hd', h2, h1⟩
    exact ⟨(hmain hd').mp hm, hd', fun m hmj ↦ (hseg2 m hmj).mp (h2 m hmj),
      fun m hmj ↦ (hseg1 m hmj).mp (h1 m hmj)⟩
  · rintro ⟨hm, hd', h2, h1⟩
    exact ⟨(hmain hd').mpr hm, hd', fun m hmj ↦ (hseg2 m hmj).mpr (h2 m hmj),
      fun m hmj ↦ (hseg1 m hmj).mpr (h1 m hmj)⟩

/-! ### Appendix A: Autonomous Kronecker-Product Dynamical System -/

/-- Appendix A coefficient $\gamma_{0,1} = \frac{1}{2} e^{i\pi/4} d_0 \sqrt{\beta_1}\beta_2$. -/
noncomputable def hfPadeGamma01 (K : ℕ) (d : RectDomain) : ℂ :=
  phasePosPiFour * (1 / 2 : ℂ) * (padeD0 K : ℂ) *
    (((Real.sqrt (rectBeta1 d) * rectBeta2 d : ℝ) : ℂ))

/-- Appendix A coefficient $\gamma_{0,2} = \frac{1}{2} e^{i\pi/4} d_0 \sqrt{\beta_2}\beta_1$. -/
noncomputable def hfPadeGamma02 (K : ℕ) (d : RectDomain) : ℂ :=
  phasePosPiFour * (1 / 2 : ℂ) * (padeD0 K : ℂ) *
    (((Real.sqrt (rectBeta2 d) * rectBeta1 d : ℝ) : ℂ))

/-- Appendix A pole coefficient $\gamma_{k,1}^{\mathrm{seg}} = -e^{-i\pi/4}\sqrt{\beta_1} b_k$
multiplying $(M_2 \otimes I_1)\mathrm{vec}(\mathcal{A}_{k,1})$ in
`\eqref{eq:linear-sys-hf-pade}`. -/
noncomputable def hfPadeGammak1M (K : ℕ) (d : RectDomain) (k : Fin K) : ℂ :=
  -phaseNegPiFour * ((Real.sqrt (rectBeta1 d) : ℝ) : ℂ) * (padeBk K k : ℂ)

/-- Appendix A corner coefficient multiplying
$(S_2 \otimes I_1)\mathrm{vec}(\mathcal{A}_{k,1})$ in `\eqref{eq:linear-sys-hf-pade}`:
$-e^{i\pi/4}\frac{1}{2}\sqrt{\beta_1}\beta_2 d_k$. -/
noncomputable def hfPadeGammak1S (K : ℕ) (d : RectDomain) (k : Fin K) : ℂ :=
  -phasePosPiFour * (1 / 2 : ℂ) *
    (((Real.sqrt (rectBeta1 d) * rectBeta2 d : ℝ) : ℂ)) * (padeDk K k : ℂ)

/-- Appendix A pole coefficient $\gamma_{k,2}^{\mathrm{seg}} = -e^{-i\pi/4}\sqrt{\beta_2} b_k$
multiplying $(I_2 \otimes M_1)\mathrm{vec}(\mathcal{A}_{k,2})$ in
`\eqref{eq:linear-sys-hf-pade}`. -/
noncomputable def hfPadeGammak2M (K : ℕ) (d : RectDomain) (k : Fin K) : ℂ :=
  -phaseNegPiFour * ((Real.sqrt (rectBeta2 d) : ℝ) : ℂ) * (padeBk K k : ℂ)

/-- Appendix A corner coefficient multiplying
$(I_2 \otimes S_1)\mathrm{vec}(\mathcal{A}_{k,2})$ in `\eqref{eq:linear-sys-hf-pade}`:
$-e^{i\pi/4}\frac{1}{2}\beta_1\sqrt{\beta_2} d_k$. -/
noncomputable def hfPadeGammak2S (K : ℕ) (d : RectDomain) (k : Fin K) : ℂ :=
  -phasePosPiFour * (1 / 2 : ℂ) *
    (((rectBeta1 d * Real.sqrt (rectBeta2 d) : ℝ) : ℂ)) * (padeDk K k : ℂ)

/-- The paper's printed Appendix A coefficient $\gamma_{k,1} = -e^{-i\pi/4}\sqrt{\beta_1}(b_k +
i\frac{1}{2}\beta_2 d_k)$ from line 3386. -/
noncomputable def hfPadeGammak1 (K : ℕ) (d : RectDomain) (k : Fin K) : ℂ :=
  -phaseNegPiFour * ((Real.sqrt (rectBeta1 d) : ℝ) : ℂ) *
    ((padeBk K k : ℂ) + Complex.I * (1 / 2 : ℂ) * (rectBeta2 d : ℂ) * (padeDk K k : ℂ))

/-- The paper's printed Appendix A coefficient $\gamma_{k,2} = -e^{-i\pi/4}\sqrt{\beta_2}(b_k +
i\frac{1}{2}\beta_1 d_k)$ from line 3387. -/
noncomputable def hfPadeGammak2 (K : ℕ) (d : RectDomain) (k : Fin K) : ℂ :=
  -phaseNegPiFour * ((Real.sqrt (rectBeta2 d) : ℝ) : ℂ) *
    ((padeBk K k : ℂ) + Complex.I * (1 / 2 : ℂ) * (rectBeta1 d : ℂ) * (padeDk K k : ℂ))

/-- Modified stiffness matrix $S'_p = S_p + e^{-i\pi/4}\frac{b_0}{\sqrt{\beta_p}}\Lambda_p$
from Appendix A. -/
noncomputable def hfModifiedStiffness (N K : ℕ) (β : ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  lobattoStiffnessMatrixC N +
    (phaseNegPiFour * ((padeB0 K / Real.sqrt β : ℝ) : ℂ)) • lobattoBoundaryProjC N

/-- Kronecker-product identity: for $A \in \mathbb{C}^{m\times n}$,
$B \in \mathbb{C}^{p\times q}$, and $X \in \mathbb{C}^{q\times n}$, the matrix product
$B X A^\top$ vectorizes (in column-major order `p = (j, i)`) to
$(A \otimes_K B) \mathrm{vec}(X)$. -/
theorem kronecker_mulVec_eq_vec {m n p q : ℕ}
    (A : Matrix (Fin m) (Fin n) ℂ) (B : Matrix (Fin p) (Fin q) ℂ)
    (X : Matrix (Fin q) (Fin n) ℂ) (i : Fin p) (j : Fin m) :
    ((A ⊗ₖ B) *ᵥ (fun idx : Fin n × Fin q ↦ X idx.2 idx.1)) (j, i) =
      (B * X * Aᵀ) i j := by
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
    Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k2 _ ↦ Finset.sum_congr rfl fun k1 _ ↦ by ring

theorem hfModifiedStiffness_isSymm (N K : ℕ) (β : ℝ) :
    (hfModifiedStiffness N K β).IsSymm := by
  rw [hfModifiedStiffness]
  ext i j
  have hS : (lobattoStiffnessMatrixC N)ᵀ i j = lobattoStiffnessMatrixC N i j :=
    (lobattoStiffnessMatrixC_isSymm N).apply i j
  have hL : (lobattoBoundaryProjC N)ᵀ i j = lobattoBoundaryProjC N i j :=
    (lobattoBoundaryProjC_isSymm N).apply i j
  simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_apply, Matrix.smul_apply,
    hS, hL]

/-- Repaired algebraic equivalence between the matrix-valued semi-discrete Padé main equation
`\eqref{eq:linear-sys-hf-pade}` and the Kronecker-product equation: the $b_k$ pole terms act via
$(M_2 \otimes I_1)$ and $(I_2 \otimes M_1)$, whereas the $d_k$ corner terms act via
$(S_2 \otimes I_1)$ and $(I_2 \otimes S_1)$ (cf. `erratum_appendixA_dk_kronecker_mismatch`). -/
theorem appendixA_kronecker_main_eq {N1 N2 K : ℕ} {d : RectDomain} (hd : d.IsNonDegenerate)
    (U' U A01 A02 : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ)
    (A1 A2 : Fin K → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ)
    (i : Fin (N1 + 1)) (j : Fin (N2 + 1)) :
    let M1 := lobattoMassMatrixC N1
    let M2 := lobattoMassMatrixC N2
    let S1 := lobattoStiffnessMatrixC N1
    let S2 := lobattoStiffnessMatrixC N2
    let S1' := hfModifiedStiffness N1 K (rectBeta1 d)
    let S2' := hfModifiedStiffness N2 K (rectBeta2 d)
    let L1 := lobattoBoundaryProjC N1
    let L2 := lobattoBoundaryProjC N2
    let I1 : Matrix (Fin (N1 + 1)) (Fin (N1 + 1)) ℂ := 1
    let I2 : Matrix (Fin (N2 + 1)) (Fin (N2 + 1)) ℂ := 1
    let β1 := rectBeta1 d
    let β2 := rectBeta2 d
    let vec : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ → (Fin (N2 + 1) × Fin (N1 + 1)) → ℂ :=
      fun X idx ↦ X idx.2 idx.1
    let lhsKron := (((Complex.I • (M2 ⊗ₖ M1)) *ᵥ vec U') (j, i))
    let rhsKron := (((((β1 : ℂ) • (M2 ⊗ₖ S1') + (β2 : ℂ) • (S2' ⊗ₖ M1) +
        (((3 / 4 : ℝ) * Real.sqrt (β1 * β2) : ℝ) : ℂ) • (L2 ⊗ₖ L1)) *ᵥ vec U) +
        (hfPadeGamma01 K d • (S2 ⊗ₖ I1)) *ᵥ vec A01 +
        (hfPadeGamma02 K d • (I2 ⊗ₖ S1)) *ᵥ vec A02 +
        ∑ k : Fin K, ((hfPadeGammak1M K d k • (M2 ⊗ₖ I1) +
            hfPadeGammak1S K d k • (S2 ⊗ₖ I1)) *ᵥ vec (A1 k) +
          (hfPadeGammak2M K d k • (I2 ⊗ₖ M1) +
            hfPadeGammak2S K d k • (I2 ⊗ₖ S1)) *ᵥ vec (A2 k))) (j, i))
    let rhsMat := cpUnelimSpatialRHS d U A01 A02 A1 A2 i j
    (lhsKron = rhsKron) ↔ ((Complex.I • (M1 * U' * M2)) i j = rhsMat) := by
  intro M1 M2 S1 S2 S1' S2' L1 L2 I1 I2 β1 β2 vec lhsKron rhsKron rhsMat
  have hM2 : M2ᵀ = M2 := (lobattoMassMatrixC_isSymm N2).eq
  have hS2 : S2ᵀ = S2 := (lobattoStiffnessMatrixC_isSymm N2).eq
  have hL2 : L2ᵀ = L2 := (lobattoBoundaryProjC_isSymm N2).eq
  have hS2' : S2'ᵀ = S2' := (hfModifiedStiffness_isSymm N2 K β2).eq
  have hI2 : I2ᵀ = 1 := Matrix.transpose_one
  have hl : lhsKron = (Complex.I • (M1 * U' * M2)) i j := by
    simp only [lhsKron, Matrix.smul_mulVec, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
    rw [kronecker_mulVec_eq_vec, hM2]
  have hr1 : (((β1 : ℂ) • (M2 ⊗ₖ S1') + (β2 : ℂ) • (S2' ⊗ₖ M1) +
      (((3 / 4 : ℝ) * Real.sqrt (β1 * β2) : ℝ) : ℂ) • (L2 ⊗ₖ L1)) *ᵥ vec U) (j, i) =
      (β1 : ℂ) * (S1' * U * M2) i j + (β2 : ℂ) * (M1 * U * S2') i j +
      (((3 / 4 : ℝ) * Real.sqrt (β1 * β2) : ℝ) : ℂ) * (L1 * U * L2) i j := by
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [kronecker_mulVec_eq_vec, kronecker_mulVec_eq_vec, kronecker_mulVec_eq_vec, hM2, hS2', hL2]
  have hβ1_pos : 0 < β1 := rectBeta1_pos hd
  have hβ2_pos : 0 < β2 := rectBeta2_pos hd
  have hsb1 : (Real.sqrt β1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hβ1_pos).ne'
  have hsb2 : (Real.sqrt β2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hβ2_pos).ne'
  have hS1'_expand : (β1 : ℂ) • (S1' * U * M2) =
      (β1 : ℂ) • (S1 * U * M2) +
      (phaseNegPiFour * (padeB0 K : ℂ) * ((Real.sqrt β1 : ℝ) : ℂ)) • (L1 * U * M2) := by
    simp only [S1', hfModifiedStiffness, Matrix.add_mul, Matrix.smul_mul, smul_add, smul_smul]
    congr 1; congr 1
    have hsq1 : (β1 : ℂ) = ((Real.sqrt β1 : ℝ) : ℂ) * ((Real.sqrt β1 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ1_pos.le]
    rw [show rectBeta1 d = β1 from rfl, hsq1]; push_cast; field_simp [hsb1]
  have hS2'_expand : (β2 : ℂ) • (M1 * U * S2') =
      (β2 : ℂ) • (M1 * U * S2) +
      (phaseNegPiFour * (padeB0 K : ℂ) * ((Real.sqrt β2 : ℝ) : ℂ)) • (M1 * U * L2) := by
    simp only [S2', hfModifiedStiffness, Matrix.mul_add, Matrix.mul_smul, smul_add, smul_smul]
    congr 1; congr 1
    have hsq2 : (β2 : ℂ) = ((Real.sqrt β2 : ℝ) : ℂ) * ((Real.sqrt β2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ2_pos.le]
    rw [show rectBeta2 d = β2 from rfl, hsq2]; push_cast; field_simp [hsb2]
  have hk1_term : ∀ k : Fin K,
      ((hfPadeGammak1M K d k • (M2 ⊗ₖ I1) +
          hfPadeGammak1S K d k • (S2 ⊗ₖ I1)) *ᵥ vec (A1 k)) (j, i) =
        hfPadeGammak1M K d k * (A1 k * M2) i j +
          hfPadeGammak1S K d k * (A1 k * S2) i j := fun k ↦ by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Pi.add_apply,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      kronecker_mulVec_eq_vec, kronecker_mulVec_eq_vec, hM2, hS2]
    simp [I1]
  have hk2_term : ∀ k : Fin K,
      ((hfPadeGammak2M K d k • (I2 ⊗ₖ M1) +
          hfPadeGammak2S K d k • (I2 ⊗ₖ S1)) *ᵥ vec (A2 k)) (j, i) =
        hfPadeGammak2M K d k * (M1 * A2 k) i j +
          hfPadeGammak2S K d k * (S1 * A2 k) i j := fun k ↦ by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Pi.add_apply,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      kronecker_mulVec_eq_vec, kronecker_mulVec_eq_vec, hI2]
    simp
  have hsplit_sum :
      (∑ k : Fin K, ((hfPadeGammak1M K d k • (M2 ⊗ₖ I1) +
            hfPadeGammak1S K d k • (S2 ⊗ₖ I1)) *ᵥ vec (A1 k) +
          (hfPadeGammak2M K d k • (I2 ⊗ₖ M1) +
            hfPadeGammak2S K d k • (I2 ⊗ₖ S1)) *ᵥ vec (A2 k))) (j, i) =
        (-phaseNegPiFour * ((Real.sqrt β1 : ℝ) : ℂ) *
            ∑ k : Fin K, (padeBk K k : ℂ) * (A1 k * M2) i j) +
        (-(phasePosPiFour * (1 / 2 : ℂ)) * (((Real.sqrt β1 * β2 : ℝ) : ℂ)) *
            ∑ k : Fin K, (padeDk K k : ℂ) * (A1 k * S2) i j) +
        (-phaseNegPiFour * ((Real.sqrt β2 : ℝ) : ℂ) *
            ∑ k : Fin K, (padeBk K k : ℂ) * (M1 * A2 k) i j) +
        (-(phasePosPiFour * (1 / 2 : ℂ)) * (((β1 * Real.sqrt β2 : ℝ) : ℂ)) *
            ∑ k : Fin K, (padeDk K k : ℂ) * (S1 * A2 k) i j) := by
    rw [Finset.sum_apply, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Pi.add_apply, hk1_term k, hk2_term k]
    simp only [hfPadeGammak1M, hfPadeGammak1S, hfPadeGammak2M, hfPadeGammak2S, β1, β2]
    ring
  have hr_eq : rhsKron = rhsMat := by
    change (((((β1 : ℂ) • (M2 ⊗ₖ S1') + (β2 : ℂ) • (S2' ⊗ₖ M1) +
        (((3 / 4 : ℝ) * Real.sqrt (β1 * β2) : ℝ) : ℂ) • (L2 ⊗ₖ L1)) *ᵥ vec U) (j, i)) +
        ((hfPadeGamma01 K d • (S2 ⊗ₖ I1)) *ᵥ vec A01) (j, i) +
        ((hfPadeGamma02 K d • (I2 ⊗ₖ S1)) *ᵥ vec A02) (j, i) +
        (∑ k : Fin K, ((hfPadeGammak1M K d k • (M2 ⊗ₖ I1) +
            hfPadeGammak1S K d k • (S2 ⊗ₖ I1)) *ᵥ vec (A1 k) +
          (hfPadeGammak2M K d k • (I2 ⊗ₖ M1) +
            hfPadeGammak2S K d k • (I2 ⊗ₖ S1)) *ᵥ vec (A2 k))) (j, i)) = rhsMat
    rw [hr1, hsplit_sum]
    simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
    rw [kronecker_mulVec_eq_vec, kronecker_mulVec_eq_vec, hS2, hI2]
    simp only [I1, Matrix.one_mul, Matrix.mul_one]
    have hS1'_ij := congrArg (fun M : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ ↦ M i j) hS1'_expand
    have hS2'_ij := congrArg (fun M : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ ↦ M i j) hS2'_expand
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hS1'_ij hS2'_ij
    rw [hS1'_ij, hS2'_ij]
    simp only [rhsMat, cpUnelimSpatialRHS_def, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.sum_apply, smul_eq_mul, hfPadeGamma01, hfPadeGamma02, M1, M2, S1, S2, L1, L2, β1, β2]
    push_cast; ring
  rw [hl, hr_eq]

/-- Block index for the Appendix A autonomous state vector
$\mathcal{V} = (\mathcal{V}_0, \mathcal{V}_1, \dots, \mathcal{V}_{2K+2})$:
`main` for $\mathrm{vec}(\hat{U})$, `aux01` for $\mathrm{vec}(\hat{\mathcal{A}}_{0,1})$,
`aux1 k` for $\mathrm{vec}(\hat{\mathcal{A}}_{k,1})$, `aux02` for
$\mathrm{vec}(\hat{\mathcal{A}}_{0,2})$, and `aux2 k` for
$\mathrm{vec}(\hat{\mathcal{A}}_{k,2})$ (repairing the off-by-one collision at $K+1$). -/
inductive AppendixABlock (K : ℕ) where
  | main
  | aux01
  | aux1 (k : Fin K)
  | aux02
  | aux2 (k : Fin K)
  deriving DecidableEq

instance (K : ℕ) : Fintype (AppendixABlock K) :=
  Fintype.ofEquiv (Unit ⊕ Unit ⊕ Fin K ⊕ Unit ⊕ Fin K)
    { toFun := fun
        | Sum.inl () => .main
        | Sum.inr (Sum.inl ()) => .aux01
        | Sum.inr (Sum.inr (Sum.inl k)) => .aux1 k
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))) => .aux02
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr k))) => .aux2 k
      invFun := fun
        | .main => Sum.inl ()
        | .aux01 => Sum.inr (Sum.inl ())
        | .aux1 k => Sum.inr (Sum.inr (Sum.inl k))
        | .aux02 => Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))
        | .aux2 k => Sum.inr (Sum.inr (Sum.inr (Sum.inr k)))
      left_inv := by rintro (⟨⟩ | ⟨⟩ | k | ⟨⟩ | k) <;> rfl
      right_inv := by rintro (_ | _ | k | _ | k) <;> rfl }

/-- Exact block cardinality $|\mathrm{AppendixABlock}\;K| = 2K + 3$. -/
theorem card_appendixABlock (K : ℕ) : Fintype.card (AppendixABlock K) = 2 * K + 3 := by
  have h := Fintype.card_congr
    (show AppendixABlock K ≃ Unit ⊕ Unit ⊕ Fin K ⊕ Unit ⊕ Fin K from
      { toFun := fun
          | .main => Sum.inl ()
          | .aux01 => Sum.inr (Sum.inl ())
          | .aux1 k => Sum.inr (Sum.inr (Sum.inl k))
          | .aux02 => Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))
          | .aux2 k => Sum.inr (Sum.inr (Sum.inr (Sum.inr k)))
        invFun := fun
          | Sum.inl () => .main
          | Sum.inr (Sum.inl ()) => .aux01
          | Sum.inr (Sum.inr (Sum.inl k)) => .aux1 k
          | Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))) => .aux02
          | Sum.inr (Sum.inr (Sum.inr (Sum.inr k))) => .aux2 k
        left_inv := by rintro (_ | _ | k | _ | k) <;> rfl
        right_inv := by rintro (⟨⟩ | ⟨⟩ | k | ⟨⟩ | k) <;> rfl })
  simp only [h, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
  omega

/-- Invertibility of the Kronecker mass matrix $M_2 \otimes M_1$. -/
theorem kronecker_lobattoMassMatrixC_isUnit (N1 N2 : ℕ) :
    IsUnit (lobattoMassMatrixC N2 ⊗ₖ lobattoMassMatrixC N1) := by
  obtain ⟨u1, hu1⟩ := lobattoMassMatrixC_isUnit N1
  obtain ⟨u2, hu2⟩ := lobattoMassMatrixC_isUnit N2
  refine ⟨⟨lobattoMassMatrixC N2 ⊗ₖ lobattoMassMatrixC N1,
      (↑u2⁻¹ : Matrix (Fin (N2 + 1)) (Fin (N2 + 1)) ℂ) ⊗ₖ
        (↑u1⁻¹ : Matrix (Fin (N1 + 1)) (Fin (N1 + 1)) ℂ), ?_, ?_⟩, rfl⟩
  · rw [← Matrix.mul_kronecker_mul, ← hu2, ← hu1, Units.mul_inv, Units.mul_inv,
      Matrix.one_kronecker_one]
  · rw [← Matrix.mul_kronecker_mul, ← hu2, ← hu1, Units.inv_mul, Units.inv_mul,
      Matrix.one_kronecker_one]

/-- Block entry $\mathcal{M}_{a,b}$ of the repaired Appendix A autonomous system matrix
$\mathcal{M}$ of size $(2K+3)(N_1+1)(N_2+1)$ from `\eqref{eq:ODE-auto}` (lines 3421–3450). -/
noncomputable def appendixABlockEntry (N1 N2 K : ℕ) (d : RectDomain)
    (a b : AppendixABlock K) :
    Matrix (Fin (N2 + 1) × Fin (N1 + 1)) (Fin (N2 + 1) × Fin (N1 + 1)) ℂ :=
  let M1 := lobattoMassMatrixC N1
  let M2 := lobattoMassMatrixC N2
  let S1 := lobattoStiffnessMatrixC N1
  let S2 := lobattoStiffnessMatrixC N2
  let S1' := hfModifiedStiffness N1 K (rectBeta1 d)
  let S2' := hfModifiedStiffness N2 K (rectBeta2 d)
  let L1 := lobattoBoundaryProjC N1
  let L2 := lobattoBoundaryProjC N2
  let I1 : Matrix (Fin (N1 + 1)) (Fin (N1 + 1)) ℂ := 1
  let I2 : Matrix (Fin (N2 + 1)) (Fin (N2 + 1)) ℂ := 1
  let Minv := (M2 ⊗ₖ M1)⁻¹
  let β1 := rectBeta1 d
  let β2 := rectBeta2 d
  match a, b with
  | .main, .main =>
      (-Complex.I) • (Minv * ((β1 : ℂ) • (M2 ⊗ₖ S1') + (β2 : ℂ) • (S2' ⊗ₖ M1) +
        (((3 / 4 : ℝ) * Real.sqrt (β1 * β2) : ℝ) : ℂ) • (L2 ⊗ₖ L1)))
  | .main, .aux01 => (-Complex.I * hfPadeGamma01 K d) • (Minv * (S2 ⊗ₖ I1))
  | .main, .aux02 => (-Complex.I * hfPadeGamma02 K d) • (Minv * (I2 ⊗ₖ S1))
  | .main, .aux1 k => (-Complex.I) • (Minv *
      (hfPadeGammak1M K d k • (M2 ⊗ₖ I1) + hfPadeGammak1S K d k • (S2 ⊗ₖ I1)))
  | .main, .aux2 k => (-Complex.I) • (Minv *
      (hfPadeGammak2M K d k • (I2 ⊗ₖ M1) + hfPadeGammak2S K d k • (I2 ⊗ₖ S1)))
  | .aux01, .main => I2 ⊗ₖ L1
  | .aux1 _, .main => I2 ⊗ₖ L1
  | .aux02, .main => L2 ⊗ₖ I1
  | .aux2 _, .main => L2 ⊗ₖ I1
  | .aux1 k, .aux1 k' => if k = k' then (-((padeEta K k ^ 2 : ℝ) : ℂ)) • 1 else 0
  | .aux2 k, .aux2 k' => if k = k' then (-((padeEta K k ^ 2 : ℝ) : ℂ)) • 1 else 0
  | _, _ => 0

/-- Full Appendix A autonomous system matrix $\mathcal{M}$ acting on block-vectorized states
`AppendixABlock K × (Fin (N2 + 1) × Fin (N1 + 1)) → ℂ`. -/
noncomputable def appendixAMatrix (N1 N2 K : ℕ) (d : RectDomain) :
    Matrix (AppendixABlock K × (Fin (N2 + 1) × Fin (N1 + 1)))
      (AppendixABlock K × (Fin (N2 + 1) × Fin (N1 + 1))) ℂ :=
  Matrix.of fun p q ↦ appendixABlockEntry N1 N2 K d p.1 q.1 p.2 q.2

/-- Exact equivalence between the Appendix A autonomous ODE system
$\mathcal{V}' = \mathcal{M}\mathcal{V}$ (`\eqref{eq:ODE-auto}`) and the coupled matrix-valued
semi-discrete Padé main system (`\eqref{eq:linear-sys-hf-pade}`) plus auxiliary ODEs
(`\eqref{eq:odes-auxi-pade}`). -/
theorem appendixA_ode_equiv {N1 N2 K : ℕ} {d : RectDomain} (hd : d.IsNonDegenerate)
    (U' U A01' A01 A02' A02 : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ)
    (A1' A1 A2' A2 : Fin K → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) :
    let vec : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ → (Fin (N2 + 1) × Fin (N1 + 1)) → ℂ :=
      fun X idx ↦ X idx.2 idx.1
    let V : AppendixABlock K × (Fin (N2 + 1) × Fin (N1 + 1)) → ℂ := fun p ↦
      match p.1 with
      | .main => vec U p.2
      | .aux01 => vec A01 p.2
      | .aux1 k => vec (A1 k) p.2
      | .aux02 => vec A02 p.2
      | .aux2 k => vec (A2 k) p.2
    let V' : AppendixABlock K × (Fin (N2 + 1) × Fin (N1 + 1)) → ℂ := fun p ↦
      match p.1 with
      | .main => vec U' p.2
      | .aux01 => vec A01' p.2
      | .aux1 k => vec (A1' k) p.2
      | .aux02 => vec A02' p.2
      | .aux2 k => vec (A2' k) p.2
    (V' = appendixAMatrix N1 N2 K d *ᵥ V) ↔
      (Complex.I • (lobattoMassMatrixC N1 * U' * lobattoMassMatrixC N2) =
          cpUnelimSpatialRHS d U A01 A02 A1 A2) ∧
      (A01' = lobattoBoundaryProjC N1 * U) ∧
      (A02' = U * lobattoBoundaryProjC N2) ∧
      (∀ k : Fin K, A1' k = -((padeEta K k ^ 2 : ℝ) : ℂ) • A1 k + lobattoBoundaryProjC N1 * U) ∧
      (∀ k : Fin K,
        A2' k = -((padeEta K k ^ 2 : ℝ) : ℂ) • A2 k + U * lobattoBoundaryProjC N2) := by
  intro vec V V'
  have hsum_block : ∀ (a : AppendixABlock K) (idx : Fin (N2 + 1) × Fin (N1 + 1)),
      (appendixAMatrix N1 N2 K d *ᵥ V) (a, idx) =
        (appendixABlockEntry N1 N2 K d a .main *ᵥ vec U) idx +
        (appendixABlockEntry N1 N2 K d a .aux01 *ᵥ vec A01) idx +
        (∑ k : Fin K, (appendixABlockEntry N1 N2 K d a (.aux1 k) *ᵥ vec (A1 k)) idx) +
        (appendixABlockEntry N1 N2 K d a .aux02 *ᵥ vec A02) idx +
        (∑ k : Fin K, (appendixABlockEntry N1 N2 K d a (.aux2 k) *ᵥ vec (A2 k)) idx) := by
    intro a idx
    let f : AppendixABlock K → ℂ := fun b ↦
      ∑ j : Fin (N2 + 1) × Fin (N1 + 1),
        appendixABlockEntry N1 N2 K d a b idx j * V (b, j)
    have hmv : (appendixAMatrix N1 N2 K d *ᵥ V) (a, idx) = ∑ b : AppendixABlock K, f b := by
      simp only [Matrix.mulVec, dotProduct, appendixAMatrix, Matrix.of_apply, f]
      exact Fintype.sum_prod_type fun p ↦
        appendixABlockEntry N1 N2 K d a p.1 idx p.2 * V p
    have hcard_eq : (∑ b : AppendixABlock K, f b) =
        f .main + f .aux01 + (∑ k : Fin K, f (.aux1 k)) + f .aux02 +
          ∑ k : Fin K, f (.aux2 k) := by
      let e : AppendixABlock K ≃ Unit ⊕ Unit ⊕ Fin K ⊕ Unit ⊕ Fin K :=
        { toFun := fun
            | .main => Sum.inl ()
            | .aux01 => Sum.inr (Sum.inl ())
            | .aux1 k => Sum.inr (Sum.inr (Sum.inl k))
            | .aux02 => Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))
            | .aux2 k => Sum.inr (Sum.inr (Sum.inr (Sum.inr k)))
          invFun := fun
            | Sum.inl () => .main
            | Sum.inr (Sum.inl ()) => .aux01
            | Sum.inr (Sum.inr (Sum.inl k)) => .aux1 k
            | Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))) => .aux02
            | Sum.inr (Sum.inr (Sum.inr (Sum.inr k))) => .aux2 k
          left_inv := by rintro (_ | _ | k | _ | k) <;> rfl
          right_inv := by rintro (⟨⟩ | ⟨⟩ | k | ⟨⟩ | k) <;> rfl }
      rw [← Fintype.sum_equiv e.symm (fun x ↦ f (e.symm x)) f (fun _ ↦ rfl)]
      simp only [Fintype.sum_sum_type, Fintype.sum_unique, e, Equiv.coe_fn_symm_mk]
      ring
    rw [hmv, hcard_eq]; rfl
  have hunit := kronecker_lobattoMassMatrixC_isUnit N1 N2
  have hMinv_mul : (lobattoMassMatrixC N2 ⊗ₖ lobattoMassMatrixC N1) *
      (lobattoMassMatrixC N2 ⊗ₖ lobattoMassMatrixC N1)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hunit)
  have hmul_Minv : (lobattoMassMatrixC N2 ⊗ₖ lobattoMassMatrixC N1)⁻¹ *
      (lobattoMassMatrixC N2 ⊗ₖ lobattoMassMatrixC N1) = 1 :=
    Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hunit)
  have hmain_eq : (∀ idx, V' (.main, idx) = (appendixAMatrix N1 N2 K d *ᵥ V) (.main, idx)) ↔
      (Complex.I • (lobattoMassMatrixC N1 * U' * lobattoMassMatrixC N2) =
        cpUnelimSpatialRHS d U A01 A02 A1 A2) := by
    let M := lobattoMassMatrixC N2 ⊗ₖ lobattoMassMatrixC N1
    let R : (Fin (N2 + 1) × Fin (N1 + 1)) → ℂ :=
      (((rectBeta1 d : ℂ) • (lobattoMassMatrixC N2 ⊗ₖ hfModifiedStiffness N1 K (rectBeta1 d)) +
          (rectBeta2 d : ℂ) • (hfModifiedStiffness N2 K (rectBeta2 d) ⊗ₖ lobattoMassMatrixC N1) +
          (((3 / 4 : ℝ) * Real.sqrt (rectBeta1 d * rectBeta2 d) : ℝ) : ℂ) •
            (lobattoBoundaryProjC N2 ⊗ₖ lobattoBoundaryProjC N1)) *ᵥ vec U) +
        (hfPadeGamma01 K d • (lobattoStiffnessMatrixC N2 ⊗ₖ (1 : Matrix (Fin (N1 + 1)) _ ℂ))) *ᵥ
          vec A01 +
        (hfPadeGamma02 K d • ((1 : Matrix (Fin (N2 + 1)) _ ℂ) ⊗ₖ lobattoStiffnessMatrixC N1)) *ᵥ
          vec A02 +
        ∑ k : Fin K, ((hfPadeGammak1M K d k •
              (lobattoMassMatrixC N2 ⊗ₖ (1 : Matrix (Fin (N1 + 1)) _ ℂ)) +
            hfPadeGammak1S K d k •
              (lobattoStiffnessMatrixC N2 ⊗ₖ (1 : Matrix (Fin (N1 + 1)) _ ℂ))) *ᵥ vec (A1 k) +
          (hfPadeGammak2M K d k •
              ((1 : Matrix (Fin (N2 + 1)) _ ℂ) ⊗ₖ lobattoMassMatrixC N1) +
            hfPadeGammak2S K d k •
              ((1 : Matrix (Fin (N2 + 1)) _ ℂ) ⊗ₖ lobattoStiffnessMatrixC N1)) *ᵥ vec (A2 k))
    have hrow : (fun idx ↦ (appendixAMatrix N1 N2 K d *ᵥ V) (.main, idx)) =
        (-Complex.I) • (M⁻¹ *ᵥ R) := by
      ext idx
      rw [hsum_block .main idx]
      simp only [appendixABlockEntry, R, M, Matrix.mulVec_add, Matrix.mulVec_sum,
        Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Pi.smul_apply, Pi.add_apply,
        Finset.sum_apply, Finset.sum_add_distrib, smul_eq_mul, neg_mul, Finset.sum_neg_distrib,
        ← Finset.mul_sum]
      ring
    have hvec_iff : (∀ idx, vec U' idx = ((-Complex.I) • (M⁻¹ *ᵥ R)) idx) ↔
        ((Complex.I • M) *ᵥ vec U' = R) := by
      rw [← funext_iff]
      constructor
      · intro h
        rw [h, Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hMinv_mul,
          Matrix.one_mulVec, smul_smul]
        have : Complex.I * -Complex.I = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
        rw [this, one_smul]
      · intro h
        have h' := congrArg (fun v ↦ (-Complex.I) • (M⁻¹ *ᵥ v)) h
        rw [Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hmul_Minv,
          Matrix.one_mulVec, smul_smul] at h'
        have : -Complex.I * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
        rw [this, one_smul] at h'
        exact h'
    calc (∀ idx, V' (.main, idx) = (appendixAMatrix N1 N2 K d *ᵥ V) (.main, idx))
        ↔ (∀ idx, vec U' idx = ((-Complex.I) • (M⁻¹ *ᵥ R)) idx) := by
            simp only [V', ← congrFun hrow]
      _ ↔ ((Complex.I • M) *ᵥ vec U' = R) := hvec_iff
      _ ↔ (∀ i j, ((Complex.I • M) *ᵥ vec U') (j, i) = R (j, i)) :=
            ⟨fun h i j ↦ congrFun h (j, i), fun h ↦ funext fun ⟨j, i⟩ ↦ h i j⟩
      _ ↔ (∀ i j, (Complex.I • (lobattoMassMatrixC N1 * U' * lobattoMassMatrixC N2)) i j =
            cpUnelimSpatialRHS d U A01 A02 A1 A2 i j) := by
            refine forall₂_congr fun i j ↦ appendixA_kronecker_main_eq hd U' U A01 A02 A1 A2 i j
      _ ↔ _ := ⟨fun h ↦ Matrix.ext h, fun h i j ↦ congrArg (fun X ↦ X i j) h⟩
  have hI2T : ((1 : Matrix (Fin (N2 + 1)) (Fin (N2 + 1)) ℂ)ᵀ) = 1 := Matrix.transpose_one
  have hL2T : (lobattoBoundaryProjC N2)ᵀ = lobattoBoundaryProjC N2 :=
    (lobattoBoundaryProjC_isSymm N2).eq
  have haux01 : (∀ idx, V' (.aux01, idx) = (appendixAMatrix N1 N2 K d *ᵥ V) (.aux01, idx)) ↔
      (A01' = lobattoBoundaryProjC N1 * U) := by
    constructor
    · intro h; ext i j
      have hi := h (j, i)
      rw [hsum_block .aux01 (j, i)] at hi
      simp only [V', vec, appendixABlockEntry, Matrix.zero_mulVec, Pi.zero_apply,
        Finset.sum_const_zero, add_zero] at hi
      rw [kronecker_mulVec_eq_vec, hI2T, Matrix.mul_one] at hi
      exact hi
    · intro h ⟨j, i⟩
      rw [hsum_block .aux01 (j, i)]
      simp only [V', vec, appendixABlockEntry, Matrix.zero_mulVec, Pi.zero_apply,
        Finset.sum_const_zero, add_zero]
      rw [kronecker_mulVec_eq_vec, hI2T, Matrix.mul_one, h]
  have haux02 : (∀ idx, V' (.aux02, idx) = (appendixAMatrix N1 N2 K d *ᵥ V) (.aux02, idx)) ↔
      (A02' = U * lobattoBoundaryProjC N2) := by
    constructor
    · intro h; ext i j
      have hi := h (j, i)
      rw [hsum_block .aux02 (j, i)] at hi
      simp only [V', vec, appendixABlockEntry, Matrix.zero_mulVec, Pi.zero_apply,
        Finset.sum_const_zero, add_zero] at hi
      rw [kronecker_mulVec_eq_vec, hL2T, Matrix.one_mul] at hi
      exact hi
    · intro h ⟨j, i⟩
      rw [hsum_block .aux02 (j, i)]
      simp only [V', vec, appendixABlockEntry, Matrix.zero_mulVec, Pi.zero_apply,
        Finset.sum_const_zero, add_zero]
      rw [kronecker_mulVec_eq_vec, hL2T, Matrix.one_mul, h]
  have haux1 : ∀ k : Fin K,
      (∀ idx, V' (.aux1 k, idx) = (appendixAMatrix N1 N2 K d *ᵥ V) (.aux1 k, idx)) ↔
        (A1' k = -((padeEta K k ^ 2 : ℝ) : ℂ) • A1 k + lobattoBoundaryProjC N1 * U) := fun k ↦ by
    have hrow : ∀ i j, (appendixAMatrix N1 N2 K d *ᵥ V) (.aux1 k, (j, i)) =
        (lobattoBoundaryProjC N1 * U) i j + (-((padeEta K k ^ 2 : ℝ) : ℂ)) * A1 k i j := by
      intro i j
      rw [hsum_block (.aux1 k) (j, i)]
      simp only [appendixABlockEntry, Matrix.zero_mulVec, Pi.zero_apply, Finset.sum_const_zero,
        add_zero]
      rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k) fun k' _ hne ↦ by
        rw [ite_eq_right fun h ↦ absurd h.symm hne, Matrix.zero_mulVec]; rfl]
      simp only [↓reduceIte, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
      rw [kronecker_mulVec_eq_vec, hI2T, Matrix.mul_one]
    constructor
    · intro h; ext i j
      have hi := h (j, i)
      rw [hrow i j] at hi
      simp only [V', vec, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hi ⊢
      linear_combination hi
    · intro h ⟨j, i⟩
      rw [hrow i j]
      simp only [V', vec, h, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
  have haux2 : ∀ k : Fin K,
      (∀ idx, V' (.aux2 k, idx) = (appendixAMatrix N1 N2 K d *ᵥ V) (.aux2 k, idx)) ↔
        (A2' k = -((padeEta K k ^ 2 : ℝ) : ℂ) • A2 k + U * lobattoBoundaryProjC N2) := fun k ↦ by
    have hrow : ∀ i j, (appendixAMatrix N1 N2 K d *ᵥ V) (.aux2 k, (j, i)) =
        (U * lobattoBoundaryProjC N2) i j + (-((padeEta K k ^ 2 : ℝ) : ℂ)) * A2 k i j := by
      intro i j
      rw [hsum_block (.aux2 k) (j, i)]
      simp only [appendixABlockEntry, Matrix.zero_mulVec, Pi.zero_apply, Finset.sum_const_zero,
        add_zero]
      rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k) fun k' _ hne ↦ by
        rw [ite_eq_right fun h ↦ absurd h.symm hne, Matrix.zero_mulVec]; rfl]
      simp only [↓reduceIte, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
      rw [kronecker_mulVec_eq_vec, hL2T, Matrix.one_mul]
    constructor
    · intro h; ext i j
      have hi := h (j, i)
      rw [hrow i j] at hi
      simp only [V', vec, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hi ⊢
      linear_combination hi
    · intro h ⟨j, i⟩
      rw [hrow i j]
      simp only [V', vec, h, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
  constructor
  · intro h
    refine ⟨hmain_eq.mp fun idx ↦ congrFun h (.main, idx),
      haux01.mp fun idx ↦ congrFun h (.aux01, idx),
      haux02.mp fun idx ↦ congrFun h (.aux02, idx),
      fun k ↦ (haux1 k).mp fun idx ↦ congrFun h (.aux1 k, idx),
      fun k ↦ (haux2 k).mp fun idx ↦ congrFun h (.aux2 k, idx)⟩
  · rintro ⟨hm, h01, h02, h1, h2⟩
    funext ⟨a, idx⟩
    cases a with
    | main => exact hmain_eq.mpr hm idx
    | aux01 => exact haux01.mpr h01 idx
    | aux02 => exact haux02.mpr h02 idx
    | aux1 k => exact (haux1 k).mpr (h1 k) idx
    | aux2 k => exact (haux2 k).mpr (h2 k) idx

/-- Boundedness of the autonomous system matrix $\mathcal{M}$ in the induced operator norm
(Appendix A, lines 3451–3452): there exists $C \ge 0$ such that
$\|\mathcal{M} \mathcal{V}\| \le C \|\mathcal{V}\|$ for all state vectors $\mathcal{V}$. -/
theorem appendixAMatrix_norm_bounded (N1 N2 K : ℕ) (d : RectDomain) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ v : AppendixABlock K × (Fin (N2 + 1) × Fin (N1 + 1)) → ℂ,
        ‖appendixAMatrix N1 N2 K d *ᵥ v‖ ≤ C * ‖v‖ := by
  let L := Matrix.toLin' (appendixAMatrix N1 N2 K d)
  let Lc := L.toContinuousLinearMap
  exact ⟨‖Lc‖, norm_nonneg Lc, fun v ↦ Lc.le_opNorm v⟩

/-- **Erratum witness for Appendix A (`\eqref{eq:vec-main-sys-hf}`, lines 3386–3414)**:
In `\eqref{eq:linear-sys-hf-pade}`, the $d_k$ pole terms multiply $A_{k,1} S_2$ and $S_1 A_{k,2}$,
corresponding to $(S_2 \otimes I_1)$ and $(I_2 \otimes S_1)$, whereas Appendix A folds $d_k$ into
$\gamma_{k,1}(M_2 \otimes I_1)$ and $\gamma_{k,2}(I_2 \otimes M_1)$. -/
theorem erratum_appendixA_dk_kronecker_mismatch :
    let d : RectDomain := ⟨-1, 1, -1, 1⟩
    let M2 := lobattoMassMatrixC 1
    let S2 := lobattoStiffnessMatrixC 1
    (hfPadeGammak1 1 d 0 • (1 * M2)) ≠
      (hfPadeGammak1M 1 d 0 • (1 * M2) + hfPadeGammak1S 1 d 0 • (1 * S2)) := by
  intro d M2 S2 heq
  have h1 : hfPadeGammak1 1 d 0 = hfPadeGammak1M 1 d 0 + hfPadeGammak1S 1 d 0 := by
    rw [hfPadeGammak1, hfPadeGammak1M, hfPadeGammak1S]
    have hmul : -phaseNegPiFour * Complex.I = -phasePosPiFour := by
      calc -phaseNegPiFour * Complex.I = -Complex.I * phaseNegPiFour := by ring
        _ = -phasePosPiFour := neg_I_mul_phaseNegPiFour
    push_cast
    linear_combination ((Real.sqrt (rectBeta1 d) : ℝ) : ℂ) * (1 / 2 : ℂ) *
      ((rectBeta2 d : ℝ) : ℂ) * (padeDk 1 0 : ℂ) * hmul
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) heq
  simp only [Matrix.one_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h00
  rw [h1, add_mul] at h00
  have hdiff : hfPadeGammak1S 1 d 0 * M2 0 0 = hfPadeGammak1S 1 d 0 * S2 0 0 := by
    linear_combination h00
  have hS_ne : hfPadeGammak1S 1 d 0 ≠ 0 := by
    rw [hfPadeGammak1S]
    have hβ1 : rectBeta1 d = 1 := by rw [rectBeta1_def, rectJac1_def]; norm_num [d]
    have hβ2 : rectBeta2 d = 1 := by rw [rectBeta2_def, rectJac2_def]; norm_num [d]
    have hd0 : padeDk 1 0 = -8 / 3 := by rw [padeDk_eq, padeEta_one_sq]; norm_num
    rw [hβ1, hβ2, hd0]
    have hph : phasePosPiFour ≠ 0 := by rw [phasePosPiFour_def]; exact Complex.exp_ne_zero _
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hph) (by norm_num)) (by norm_num))
      (by norm_num)
  have hMS : M2 0 0 = S2 0 0 := mul_left_cancel₀ hS_ne hdiff
  have hM00 : M2 0 0 = ((2 / 3 : ℝ) : ℂ) := by
    rw [show M2 = lobattoMassMatrixC 1 from rfl, lobattoMassMatrixC_apply,
      lobattoMassMatrix_boundary_eq 1 0 0 (by decide) (by decide)]
    norm_num
  have hS00 : S2 0 0 = ((1 / 2 : ℝ) : ℂ) := by
    rw [show S2 = lobattoStiffnessMatrixC 1 from rfl, lobattoStiffnessMatrixC_apply,
      lobattoStiffnessMatrix_eq 1 0 0]
    norm_num
  rw [hM00, hS00] at hMS
  have hreal := congrArg Complex.re hMS
  norm_num at hreal

/-- Canonical Appendix A linear block index (`lines 3371–3377`) mapping `AppendixABlock K` into
`Fin (2 * K + 3)`: `.main ↦ 0` ($\mathcal{V}_0$), `.aux01 ↦ 1` ($\mathcal{V}_1$),
`.aux1 k ↦ k + 2` ($\mathcal{V}_{k+1}$ for $1 \le k+1 \le K$), `.aux02 ↦ K + 2`
($\mathcal{V}_{K+2}$), and `.aux2 k ↦ K + k + 3` ($\mathcal{V}_{K+k+2}$ for $1 \le k+1 \le K$). -/
def AppendixABlock.toFin {K : ℕ} : AppendixABlock K → Fin (2 * K + 3)
  | .main => ⟨0, by omega⟩
  | .aux01 => ⟨1, by omega⟩
  | .aux1 k => ⟨k.val + 2, by omega⟩
  | .aux02 => ⟨K + 2, by omega⟩
  | .aux2 k => ⟨K + k.val + 3, by omega⟩

theorem appendixABlock_toFin_injective (K : ℕ) :
    Function.Injective (AppendixABlock.toFin (K := K)) := by
  intro a b h
  have hv : a.toFin.val = b.toFin.val := congrArg Fin.val h
  cases a <;> cases b <;> simp only [AppendixABlock.toFin] at hv
  all_goals first | rfl | (congr 1; ext; omega) | omega

/-- **Erratum witness for Appendix A block indexing (`lines 3428 and 3448`)**:
Under the paper's state-vector numbering $\mathcal{V}_0, \mathcal{V}_{k+1}, \mathcal{V}_{K+k+2}$
(`AppendixABlock.toFin`, lines 3371–3377), the zero-pole second-family block `.aux02`
($\hat{\mathcal{A}}_{0,2}$) sits at linear index $K + 2$, whereas lines 3428 and 3448 write
$K + k + 1$ for $k = 0, \dots, K$, which at $k = 0$ evaluates to $K + 1$ — the linear index of the
last first-family pole block `.aux1 ⟨K - 1, _⟩` ($\hat{\mathcal{A}}_{K,1}$) whenever $K \ge 1$.
Those two blocks have distinct diagonal subblocks in `appendixABlockEntry` and distinct diagonal
entries in `appendixAMatrix` ($-\eta_K^2 \ne 0$, since $\eta_k > 0$), and for $N_1, N_2 \ge 2$
their column-`.main` coupling blocks $I_2 \otimes \Lambda_1$ and $\Lambda_2 \otimes I_1$ also
disagree. -/
theorem erratum_appendixA_block_index_mismatch {K : ℕ} (hK : 1 ≤ K)
    (N1 N2 : ℕ) (d : RectDomain) :
    let last1 : AppendixABlock K := .aux1 ⟨K - 1, by omega⟩
    (AppendixABlock.aux02 : AppendixABlock K).toFin.val = K + 2 ∧
    last1.toFin.val = K + 0 + 1 ∧
    last1 ≠ .aux02 ∧
    appendixABlockEntry N1 N2 K d last1 last1 ≠
      appendixABlockEntry N1 N2 K d .aux02 .aux02 ∧
    appendixAMatrix N1 N2 K d (last1, ((0 : Fin (N2 + 1)), (0 : Fin (N1 + 1))))
        (last1, ((0 : Fin (N2 + 1)), (0 : Fin (N1 + 1)))) ≠
      appendixAMatrix N1 N2 K d (.aux02, ((0 : Fin (N2 + 1)), (0 : Fin (N1 + 1))))
        (.aux02, ((0 : Fin (N2 + 1)), (0 : Fin (N1 + 1)))) ∧
    appendixABlockEntry 2 2 K d last1 .main ≠
      appendixABlockEntry 2 2 K d .aux02 .main := by
  intro last1
  have h02 : (AppendixABlock.aux02 : AppendixABlock K).toFin.val = K + 2 := rfl
  have hlast : last1.toFin.val = K + 0 + 1 := by simp [last1, AppendixABlock.toFin]; omega
  have hne_blk : last1 ≠ .aux02 := by dsimp [last1]; intro h; injection h
  have hη_pos : 0 < (padeEta K ⟨K - 1, by omega⟩) ^ 2 := padeEta_sq_pos K ⟨K - 1, by omega⟩
  have hdiag_entry :
      appendixAMatrix N1 N2 K d (last1, (0, 0)) (last1, (0, 0)) ≠
        appendixAMatrix N1 N2 K d (.aux02, (0, 0)) (.aux02, (0, 0)) := by
    simp only [appendixAMatrix, Matrix.of_apply, last1, appendixABlockEntry, ↓reduceIte,
      Matrix.smul_apply, Matrix.one_apply_eq, Matrix.zero_apply, smul_eq_mul, mul_one, ne_eq,
      neg_eq_zero]
    exact Complex.ofReal_ne_zero.mpr hη_pos.ne'
  have hdiag_blk :
      appendixABlockEntry N1 N2 K d last1 last1 ≠
        appendixABlockEntry N1 N2 K d .aux02 .aux02 := by
    intro h
    have hev := congrArg (fun M ↦ M (0, 0) (0, 0)) h
    exact hdiag_entry (by simpa only [appendixAMatrix, Matrix.of_apply] using hev)
  have hcol0 :
      appendixABlockEntry 2 2 K d last1 .main ≠
        appendixABlockEntry 2 2 K d .aux02 .main := by
    intro h
    have hev := congrArg (fun M ↦ M ((2 : Fin 3), (0 : Fin 3)) ((2 : Fin 3), (0 : Fin 3))) h
    simp only [last1, appendixABlockEntry, Matrix.kroneckerMap_apply] at hev
    have hI2 : (1 : Matrix (Fin 3) (Fin 3) ℂ) 2 2 = 1 := rfl
    have hI0 : (1 : Matrix (Fin 3) (Fin 3) ℂ) 0 0 = 1 := rfl
    have hL0 : lobattoBoundaryProjC 2 0 0 = 1 := by
      rw [lobattoBoundaryProjC_apply]; norm_num
    have hL2 : lobattoBoundaryProjC 2 2 2 = 0 := by
      rw [lobattoBoundaryProjC_apply]; norm_num
    rw [hI2, hI0, hL0, hL2] at hev
    norm_num at hev
  exact ⟨h02, hlast, hne_blk, hdiag_blk, hdiag_entry, hcol0⟩

end Papers.arxiv_2405_16291
