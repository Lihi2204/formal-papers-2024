module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Massimiliano Berti, Alberto Maspero, Paolo
   Ventura, "First isola of modulational instability of Stokes waves in deep water",
   arXiv:2401.14689, https://arxiv.org/abs/2401.14689. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2401_14689.Defs
public import Papers.arxiv_2401_14689.QuarticBeta3EvalHelpers

import Papers.arxiv_2401_14689.OperatorJets
import Papers.arxiv_2401_14689.EntanglementCoeffs
import Papers.arxiv_2401_14689.EntanglementEvaluation
import Papers.arxiv_2401_14689.ProjectorJets
import Papers.arxiv_2401_14689.QuadraticCoeffsAux
import Papers.arxiv_2401_14689.QuadraticAndCubicCoeffs
import Papers.arxiv_2401_14689.CubicBeta2Aux
import Papers.arxiv_2401_14689.QuarticBeta3Aux

/-!
# Quartic `β₃` Addend Evaluations, Part 1 (`Θ` through `\widehat{Vc}`)

Section 4 of Berti–Maspero–Ventura (`arXiv:2401.14689`, `PD7.tex` L2370–2465):
exact evaluation of the first fifteen named quartic addends (`beta3TermTheta` through
`beta3TermVcHat`) and their weighted sum `beta3Part1Sum` at `p = 2`.

## Formalization notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_14689

open Complex Filter TauCeti
open scoped Topology ComplexConjugate

/-! ### 1. Algebraic helpers and `p = 2` entanglement coefficient specializations -/

private def R01 : ℝ := Real.sqrt (OmegaVal 1 (1 / 4) / 2)

private theorem R01_sq : (R01 : ℂ) ^ 2 = (OmegaVal 1 (1 / 4) : ℂ) / 2 := by
  rw [← Complex.ofReal_pow, R01, Real.sq_sqrt (div_pos OmegaVal_one_quarter_pos two_pos).le]
  push_cast; rfl

private def Rm1 : ℝ := Real.sqrt (Real.sqrt 3 / 4)

private theorem Rm1_sq : (Rm1 : ℂ) ^ 2 = (Real.sqrt 3 : ℂ) / 4 := by
  rw [← Complex.ofReal_pow, Rm1, Real.sq_sqrt (by positivity)]; push_cast; rfl

private theorem sqrt3_sq : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

private theorem sqrt3_cube : (Real.sqrt 3 : ℂ) ^ 3 = 3 * (Real.sqrt 3 : ℂ) := by
  rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, sqrt3_sq]

private theorem sqrt3_pow4 : (Real.sqrt 3 : ℂ) ^ 4 = 9 := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sqrt3_sq]; norm_num

private theorem sqrt3_pow5 : (Real.sqrt 3 : ℂ) ^ 5 = 9 * (Real.sqrt 3 : ℂ) := by
  rw [show (5 : ℕ) = 4 + 1 by rfl, pow_succ, sqrt3_pow4]

private theorem I_cube : (I : ℂ) ^ 3 = -I := by
  rw [pow_succ, I_sq]; ring

private theorem I_pow4 : (I : ℂ) ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, I_sq]; norm_num

private theorem I_pow5 : (I : ℂ) ^ 5 = I := by
  rw [show (5 : ℕ) = 4 + 1 by rfl, pow_succ, I_pow4, one_mul]

private theorem Om1_sq : (OmegaVal 1 (1 / 4) : ℂ) ^ 2 = 5 / 4 := by
  rw [← Complex.ofReal_pow, OmegaVal_one_quarter_sq]; push_cast; rfl

private theorem Om1_pow3 : (OmegaVal 1 (1 / 4) : ℂ) ^ 3 = 5 / 4 * (OmegaVal 1 (1 / 4) : ℂ) := by
  rw [show (OmegaVal 1 (1 / 4) : ℂ) ^ 3 = (OmegaVal 1 (1 / 4) : ℂ) ^ 2 * _ by ring, Om1_sq]

private theorem Om1_pow4 : (OmegaVal 1 (1 / 4) : ℂ) ^ 4 = 25 / 16 := by
  rw [show (OmegaVal 1 (1 / 4) : ℂ) ^ 4 = ((OmegaVal 1 (1 / 4) : ℂ) ^ 2) ^ 2 by ring, Om1_sq]
  norm_num

private theorem Om1_pow5 : (OmegaVal 1 (1 / 4) : ℂ) ^ 5 = 25 / 16 * (OmegaVal 1 (1 / 4) : ℂ) := by
  rw [show (OmegaVal 1 (1 / 4) : ℂ) ^ 5 = (OmegaVal 1 (1 / 4) : ℂ) ^ 4 * _ by ring, Om1_pow4]

private theorem Om1_pow6 : (OmegaVal 1 (1 / 4) : ℂ) ^ 6 = 125 / 64 := by
  rw [show (OmegaVal 1 (1 / 4) : ℂ) ^ 6 = ((OmegaVal 1 (1 / 4) : ℂ) ^ 2) ^ 3 by ring, Om1_sq]
  norm_num

private theorem Om1_pow7 :
    (OmegaVal 1 (1 / 4) : ℂ) ^ 7 = 125 / 64 * (OmegaVal 1 (1 / 4) : ℂ) := by
  rw [show (OmegaVal 1 (1 / 4) : ℂ) ^ 7 = (OmegaVal 1 (1 / 4) : ℂ) ^ 6 * _ by ring, Om1_pow6]

private theorem inv_w0_pos : (((omegaVal 0 .pos (1 / 4) - 3 / 4 : ℝ) : ℂ))⁻¹ = -1 := by
  rw [omegaVal_zero_pos_quarter]; norm_num

private theorem inv_w2_neg : (((omegaVal 2 .neg (1 / 4) - 3 / 4 : ℝ) : ℂ))⁻¹ = 1 / 3 := by
  rw [omegaVal_two_neg_quarter]; norm_num

private theorem inv_w1 (τ : Sign) :
    (((omegaVal 1 τ (1 / 4) - 3 / 4 : ℝ) : ℂ))⁻¹ =
      -(1 / 2 + τ.toComplex * (OmegaVal 1 (1 / 4) : ℂ)) := by
  rw [omegaVal_one_sub_three_fourths]
  apply inv_eq_of_mul_eq_one_right
  cases τ <;> simp only [Sign.toComplex_pos, Sign.toReal_pos, Sign.toComplex_neg,
    Sign.toReal_neg] <;> push_cast <;> linear_combination Om1_sq

private theorem inv_wm1 (τ : Sign) :
    (((omegaVal (-1) τ (1 / 4) - 3 / 4 : ℝ) : ℂ))⁻¹ =
      (-3 + τ.toComplex * (Real.sqrt 3 : ℂ)) / 3 := by
  rw [omegaVal_neg_one_sub_three_fourths]
  apply inv_eq_of_mul_eq_one_right
  cases τ <;> simp only [Sign.toComplex_pos, Sign.toReal_pos, Sign.toComplex_neg,
    Sign.toReal_neg] <;> push_cast <;> linear_combination -sqrt3_sq / 6

private theorem ent_B01_10 (τ σ : Sign) :
    entCoeff 2 (BJetModeOp 2 0 1 1) 1 0 τ σ =
      (1 / 2 : ℂ) * σ.cSqrt * star τ.cSqrt * (R01 : ℂ) *
        (-1 + σ.toComplex * (1 / 2) + τ.toComplex * (OmegaVal 1 (1 / 4) : ℂ)) := by
  have h := entCoeff_BJetModeOp_zero_succ (n := 1) (by norm_num) (by norm_num) 1 0 τ σ
  rw [zero_add] at h; rw [h]
  have hs0 : sgnPlus 0 = 1 := by simp [sgnPlus_def]
  have hs1 : sgnPlus 1 = 1 := by simp [sgnPlus_def]
  have hP : stokesPCoeff 1 1 = -2 := by simp [stokesPCoeff_def]
  have hA : stokesACoeff 1 1 = -2 := by simp [stokesACoeff_def]
  have hR : (Real.sqrt (OmegaVal 1 (1 / 4) * (1 / 2)) : ℂ) = (R01 : ℂ) := by
    congr 1; rw [R01]; ring_nf
  rw [OmegaVal_zero_quarter, hR, hs0, hs1, hP, hA]; push_cast; ring

private theorem ent_B01_21 (σ' τ : Sign) :
    entCoeff 2 (BJetModeOp 2 0 1 1) 2 1 σ' τ =
      (1 / 2 : ℂ) * τ.cSqrt * star σ'.cSqrt * (Real.sqrt 3 : ℂ) * (R01 : ℂ) *
        (-1 + τ.toComplex * (OmegaVal 1 (1 / 4) : ℂ) + σ'.toComplex * (3 / 2)) := by
  rw [show (2 : ℤ) = 1 + 1 by ring,
    entCoeff_BJetModeOp_zero_succ (n := 1) (by norm_num) (by norm_num)]
  have hs1 : sgnPlus 1 = 1 := by simp [sgnPlus_def]
  have hs2 : sgnPlus 2 = 1 := by simp [sgnPlus_def]
  have hP : stokesPCoeff 1 1 = -2 := by simp [stokesPCoeff_def]
  have hA : stokesACoeff 1 1 = -2 := by simp [stokesACoeff_def]
  have hR : (Real.sqrt ((3 / 2) * OmegaVal 1 (1 / 4)) : ℂ) =
      (Real.sqrt 3 : ℂ) * (R01 : ℂ) := by
    rw [← Complex.ofReal_mul]; congr 1
    rw [R01, ← Real.sqrt_mul (by norm_num)]; congr 1; ring
  rw [show (1 : ℤ) + 1 = 2 by ring, OmegaVal_two_quarter, hR, hs1, hs2, hP, hA]; push_cast; ring

private theorem ent_B01_m10 (τ σ : Sign) :
    entCoeff 2 (BJetModeOp 2 0 1 (-1)) (-1) 0 τ σ =
      (1 / 4 : ℂ) * σ.cSqrt * star τ.cSqrt * (Rm1 : ℂ) *
        (-2 + σ.toComplex - τ.toComplex * (Real.sqrt 3 : ℂ)) := by
  have h := entCoeff_BJetModeOp_zero_succ (n := 1) (by norm_num) (by norm_num) (-1) 0 τ σ
  rw [zero_add] at h; rw [h]
  have hs0 : sgnPlus 0 = 1 := by simp [sgnPlus_def]
  have hsm1 : sgnPlus (-1) = -1 := by simp [sgnPlus_def]
  have hP : stokesPCoeff 1 (-1) = -2 := by simp [stokesPCoeff_def]
  have hA : stokesACoeff 1 (-1) = -2 := by simp [stokesACoeff_def]
  have hRm : (Real.sqrt (Real.sqrt 3 / 2 * (1 / 2)) : ℂ) = (Rm1 : ℂ) := by
    congr 1; rw [Rm1]; ring_nf
  rw [OmegaVal_zero_quarter, OmegaVal_neg_one_quarter, hRm, hs0, hsm1, hP, hA]; push_cast; ring

private theorem ent_B02_00 (σ' σ : Sign) :
    entCoeff 2 (BJetModeOp 2 0 2 0) 0 0 σ' σ =
      (1 / 8 : ℂ) * σ.cSqrt * star σ'.cSqrt *
        (4 - (3 / 2 : ℂ) * σ.toComplex - (3 / 2 : ℂ) * σ'.toComplex) := by
  have h := entCoeff_BJetModeOp_zero_succ (n := 2) (by norm_num) (by norm_num) 0 0 σ' σ
  rw [zero_add] at h; rw [h]
  have hs0 : sgnPlus 0 = 1 := by simp [sgnPlus_def]
  have hP : stokesPCoeff 2 0 = 3 := by simp [stokesPCoeff_def]
  have hA : stokesACoeff 2 0 = 4 := by simp [stokesACoeff_def]
  have hsq : (Real.sqrt ((1 / 2 : ℝ) * (1 / 2)) : ℂ) = 1 / 2 := by
    rw [← sq, Real.sqrt_sq (by norm_num)]; push_cast; rfl
  rw [OmegaVal_zero_quarter, hsq, hs0, hP, hA]; push_cast; ring

private theorem ent_B02_11 (τ₂ τ₁ : Sign) :
    entCoeff 2 (BJetModeOp 2 0 2 0) 1 1 τ₂ τ₁ =
      (1 / 4 : ℂ) * τ₁.cSqrt * star τ₂.cSqrt * (OmegaVal 1 (1 / 4) : ℂ) *
        (4 - 3 * (τ₁.toComplex + τ₂.toComplex) * (OmegaVal 1 (1 / 4) : ℂ)) := by
  have h := entCoeff_BJetModeOp_zero_succ (n := 2) (by norm_num) (by norm_num) 0 1 τ₂ τ₁
  rw [add_zero] at h; rw [h]
  have hs1 : sgnPlus 1 = 1 := by simp [sgnPlus_def]
  have hP : stokesPCoeff 2 0 = 3 := by simp [stokesPCoeff_def]
  have hA : stokesACoeff 2 0 = 4 := by simp [stokesACoeff_def]
  have hsq : Real.sqrt (OmegaVal 1 (1 / 4) * OmegaVal 1 (1 / 4)) = OmegaVal 1 (1 / 4) := by
    rw [← sq, Real.sqrt_sq OmegaVal_one_quarter_pos.le]
  rw [hsq, hs1, hP, hA]; push_cast; ring

private theorem ent_B02_20 (σ' σ : Sign) :
    entCoeff 2 (BJetModeOp 2 0 2 2) 2 0 σ' σ =
      (1 / 8 : ℂ) * σ.cSqrt * star σ'.cSqrt * (Real.sqrt 3 : ℂ) *
        (-2 + σ.toComplex + 3 * σ'.toComplex) := by
  have h := entCoeff_BJetModeOp_zero_succ (n := 2) (by norm_num) (by norm_num) 2 0 σ' σ
  rw [zero_add] at h; rw [h]
  have hs0 : sgnPlus 0 = 1 := by simp [sgnPlus_def]
  have hs2 : sgnPlus 2 = 1 := by simp [sgnPlus_def]
  have hP : stokesPCoeff 2 2 = -2 := by simp [stokesPCoeff_def]
  have hA : stokesACoeff 2 2 = -2 := by simp [stokesACoeff_def]
  have hsq : (Real.sqrt ((3 / 2 : ℝ) * (1 / 2)) : ℂ) = (Real.sqrt 3 : ℂ) / 2 := by
    rw [show (3 / 2 : ℝ) * (1 / 2) = 3 / (2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
    push_cast; rfl
  rw [OmegaVal_zero_quarter, OmegaVal_two_quarter, hsq, hs0, hs2, hP, hA]; push_cast; ring

private theorem ent_B02_22_pos_neg :
    entCoeff 2 (BJetModeOp 2 0 2 0) 2 2 .pos .neg = (3 / 2 : ℂ) * I := by
  have h := entCoeff_BJetModeOp_zero_succ (n := 2) (by norm_num) (by norm_num) 0 2 .pos .neg
  rw [add_zero] at h; rw [h]
  have hs2 : sgnPlus 2 = 1 := by simp [sgnPlus_def]
  have hP : stokesPCoeff 2 0 = 3 := by simp [stokesPCoeff_def]
  have hA : stokesACoeff 2 0 = 4 := by simp [stokesACoeff_def]
  have hsq : (Real.sqrt ((3 / 2 : ℝ) * (3 / 2)) : ℂ) = 3 / 2 := by
    rw [← sq, Real.sqrt_sq (by norm_num)]; push_cast; rfl
  rw [OmegaVal_two_quarter, hsq, hs2, hP, hA, Sign.cSqrt_neg, Sign.cSqrt_pos,
    Sign.toComplex_neg, Sign.toComplex_pos]
  simp; ring

private theorem ent_B03_21 (σ' τ : Sign) :
    entCoeff 2 (BJetModeOp 2 0 3 1) 2 1 σ' τ =
      (1 / 4 : ℂ) * τ.cSqrt * star σ'.cSqrt * (Real.sqrt 3 : ℂ) * (R01 : ℂ) *
        (4 - 3 * τ.toComplex * (OmegaVal 1 (1 / 4) : ℂ) - (9 / 2 : ℂ) * σ'.toComplex) := by
  rw [show (2 : ℤ) = 1 + 1 by ring,
    entCoeff_BJetModeOp_zero_succ (n := 3) (by norm_num) (by norm_num)]
  have hs1 : sgnPlus 1 = 1 := by simp [sgnPlus_def]
  have hs2 : sgnPlus 2 = 1 := by simp [sgnPlus_def]
  have hP : stokesPCoeff 3 1 = 3 := by simp [stokesPCoeff_def]
  have hA : stokesACoeff 3 1 = 4 := by simp [stokesACoeff_def]
  have hR : (Real.sqrt ((3 / 2) * OmegaVal 1 (1 / 4)) : ℂ) =
      (Real.sqrt 3 : ℂ) * (R01 : ℂ) := by
    rw [← Complex.ofReal_mul]; congr 1
    rw [R01, ← Real.sqrt_mul (by norm_num)]; congr 1; ring
  rw [show (1 : ℤ) + 1 = 2 by ring, OmegaVal_two_quarter, hR, hs1, hs2, hP, hA]; push_cast; ring

private theorem ent_B03_2m1 (σ' τ : Sign) :
    entCoeff 2 (BJetModeOp 2 0 3 3) 2 (-1) σ' τ =
      (1 / 4 : ℂ) * τ.cSqrt * star σ'.cSqrt * (Real.sqrt 3 : ℂ) * (Rm1 : ℂ) *
        (-3 - (3 / 2 : ℂ) * τ.toComplex * (Real.sqrt 3 : ℂ) + (9 / 2 : ℂ) * σ'.toComplex) := by
  rw [show (2 : ℤ) = (-1 : ℤ) + 3 by ring,
    entCoeff_BJetModeOp_zero_succ (n := 3) (by norm_num) (by norm_num)]
  have hsm1 : sgnPlus (-1) = -1 := by simp [sgnPlus_def]
  have hs2 : sgnPlus 2 = 1 := by simp [sgnPlus_def]
  have hP : stokesPCoeff 3 3 = -3 := by simp [stokesPCoeff_def]
  have hA : stokesACoeff 3 3 = -3 := by simp [stokesACoeff_def]
  have hRm : (Real.sqrt ((3 / 2 : ℝ) * (Real.sqrt 3 / 2)) : ℂ) =
      (Real.sqrt 3 : ℂ) * (Rm1 : ℂ) := by
    rw [← Complex.ofReal_mul]; congr 1
    rw [Rm1, ← Real.sqrt_mul (by norm_num)]; congr 1; ring
  rw [show (-1 : ℤ) + 3 = 2 by ring, OmegaVal_two_quarter, OmegaVal_neg_one_quarter, hRm,
    hsm1, hs2, hP, hA]
  push_cast; ring

private theorem ent_B03_10 (τ σ : Sign) :
    entCoeff 2 (BJetModeOp 2 0 3 1) 1 0 τ σ =
      (1 / 4 : ℂ) * σ.cSqrt * star τ.cSqrt * (R01 : ℂ) *
        (4 - 3 * σ.toComplex * (1 / 2) - 3 * τ.toComplex * (OmegaVal 1 (1 / 4) : ℂ)) := by
  have h := entCoeff_BJetModeOp_zero_succ (n := 3) (by norm_num) (by norm_num) 1 0 τ σ
  rw [zero_add] at h; rw [h]
  have hs0 : sgnPlus 0 = 1 := by simp [sgnPlus_def]
  have hs1 : sgnPlus 1 = 1 := by simp [sgnPlus_def]
  have hP : stokesPCoeff 3 1 = 3 := by simp [stokesPCoeff_def]
  have hA : stokesACoeff 3 1 = 4 := by simp [stokesACoeff_def]
  have hR : (Real.sqrt (OmegaVal 1 (1 / 4) * (1 / 2)) : ℂ) = (R01 : ℂ) := by
    congr 1; rw [R01]; ring_nf
  rw [OmegaVal_zero_quarter, hR, hs0, hs1, hP, hA]; push_cast; ring

private theorem sum_calPJetTerm_one {r : ℝ} {i n : ℕ} {κ j J : ℤ} {σ σLast : Sign}
    (hne : [((i, n), κ)] ≠ []) :
    (∑ τs : Fin ([((i, n), κ)].length - 1) → Sign,
      calPJetTerm r [((i, n), κ)] hne j σ τs σLast • fEig J σLast (1 / 4)) =
    calPJetTerm r [((i, n), κ)] hne j σ Fin.elim0 σLast • fEig J σLast (1 / 4) := by
  have h : (Finset.univ : Finset (Fin ([((i, n), κ)].length - 1) → Sign)) = {Fin.elim0} :=
    Finset.eq_singleton_iff_unique_mem.2
      ⟨Finset.mem_univ _, fun f _ ↦ funext fun x ↦ Fin.elim0 (finCongr rfl x)⟩
  rw [h, Finset.sum_singleton]

private theorem sum_calPJetTerm_two {r : ℝ} {i₂ n₂ : ℕ} {κ₂ : ℤ} {i₃ n₃ : ℕ} {κ₃ : ℤ}
    {j J : ℤ} {σ σLast : Sign} (hne : [((i₂, n₂), κ₂), ((i₃, n₃), κ₃)] ≠ []) :
    (∑ τs : Fin ([((i₂, n₂), κ₂), ((i₃, n₃), κ₃)].length - 1) → Sign,
      calPJetTerm r [((i₂, n₂), κ₂), ((i₃, n₃), κ₃)] hne j σ τs σLast •
        fEig J σLast (1 / 4)) =
    calPJetTerm r [((i₂, n₂), κ₂), ((i₃, n₃), κ₃)] hne j σ (fun _ ↦ .pos) σLast •
        fEig J σLast (1 / 4) +
      calPJetTerm r [((i₂, n₂), κ₂), ((i₃, n₃), κ₃)] hne j σ (fun _ ↦ .neg) σLast •
        fEig J σLast (1 / 4) := by
  let e : (Fin ([((i₂, n₂), κ₂), ((i₃, n₃), κ₃)].length - 1) → Sign) ≃ Sign :=
    (Equiv.piCongrLeft' (fun _ ↦ Sign) (finCongr (rfl : _ = 1))).trans
      (Equiv.funUnique (Fin 1) Sign)
  rw [Fintype.sum_equiv e _
    (fun τ ↦ calPJetTerm r [((i₂, n₂), κ₂), ((i₃, n₃), κ₃)] hne j σ (fun _ ↦ τ) σLast •
      fEig J σLast (1 / 4))
    (fun τs ↦ congrArg (fun g ↦ calPJetTerm r _ hne j σ g σLast • fEig J σLast (1 / 4))
      (funext fun i ↦ by
        rcases i with ⟨i, hi⟩
        have hlen : [((i₂, n₂), κ₂), ((i₃, n₃), κ₃)].length = 2 := rfl
        have : i = 0 := by rw [hlen] at hi; omega
        subst this; rfl)), sum_sign]

private theorem sum_calPJetTerm_two_const {r : ℝ} {i₂ n₂ : ℕ} {κ₂ : ℤ} {i₃ n₃ : ℕ} {κ₃ : ℤ}
    {j J : ℤ} {σ σLast : Sign} (hne : [((i₂, n₂), κ₂), ((i₃, n₃), κ₃)] ≠ []) :
    (∑ τs : Fin ([((i₂, n₂), κ₂), ((i₃, n₃), κ₃)].length - 1) → Sign,
      calPJetTerm r [((i₂, n₂), κ₂), ((i₃, n₃), κ₃)] hne j σ τs σLast •
        fEig J σLast (1 / 4)) =
    (∑ τ : Sign,
      calPJetTerm r [((i₂, n₂), κ₂), ((i₃, n₃), κ₃)] hne j σ (fun _ ↦ τ) σLast) •
      fEig J σLast (1 / 4) := by
  rw [sum_calPJetTerm_two, ← add_smul, sum_sign]

/-! ### 2. Exact evaluations of Part 1 quartic `β₃` addends (`Θ` through `\widehat{Vc}`) -/

/-- Exact value of quartic addend `Θ` (`PD7.tex` L2426). -/
theorem beta3TermTheta_val : beta3TermTheta = 0 := by
  rw [beta3TermTheta_def, sesqForm_BJetModeOp_fEig,
    ite_eq_left_iff.mpr fun h ↦ absurd (by ring : (2 : ℤ) = 0 + 2) h,
    entCoeff_BJetModeOp_zero_succ (n := 4) (by norm_num) (by norm_num), zero_add]
  have hs0 : sgnPlus 0 = 1 := by simp [sgnPlus_def]
  have hs2 : sgnPlus 2 = 1 := by simp [sgnPlus_def]
  have hP : stokesPCoeff 4 2 = 4 := by simp [stokesPCoeff_def]
  have hA : stokesACoeff 4 2 = 4 := by simp [stokesACoeff_def]
  rw [OmegaVal_zero_quarter, OmegaVal_two_quarter, hs0, hs2, hP, hA,
    Sign.toComplex_neg, Sign.toComplex_pos]
  norm_num

/-- Exact value of quartic addend `I` (`PD7.tex` L2429). -/
theorem beta3TermI_val {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    beta3TermI r = (5 : ℂ) * I * (Real.sqrt 3 : ℂ) / 32 := by
  rw [beta3TermI_def, sesqForm_BJetModeOp_calP_single hr]
  simp only [zero_add,
    generalResidue_two_left hr (Or.inl rfl) (by decide : ((1 : ℤ), Sign.pos) ≠ _ ∧ _),
    generalResidue_two_left hr (Or.inl rfl) (by decide : ((1 : ℤ), Sign.neg) ≠ _ ∧ _),
    inv_w1, ent_B03_21, ent_B01_10, Sign.toComplex_pos, Sign.toComplex_neg,
    Sign.cSqrt_pos, Sign.cSqrt_neg, star_one, RCLike.star_def, conj_I]
  have hR2 : (R01 : ℂ) ^ 2 = (OmegaVal 1 (1 / 4) : ℂ) / 2 := R01_sq
  ring_nf; simp only [hR2]; ring_nf; simp only [Om1_pow4, Om1_pow3, Om1_sq, I_cube]; ring

/-- Exact value of quartic addend `II` (`PD7.tex` L2431). -/
theorem beta3TermII_val {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    beta3TermII r = -(9 : ℂ) * I * (Real.sqrt 3 : ℂ) / 32 := by
  rw [beta3TermII_def, sesqForm_BJetModeOp_calP_single hr]
  simp only [zero_add,
    generalResidue_two_left hr (Or.inl rfl) (by decide : ((-1 : ℤ), Sign.pos) ≠ _ ∧ _),
    generalResidue_two_left hr (Or.inl rfl) (by decide : ((-1 : ℤ), Sign.neg) ≠ _ ∧ _),
    inv_wm1, ent_B03_2m1, ent_B01_m10, Sign.toComplex_pos, Sign.toComplex_neg,
    Sign.cSqrt_pos, Sign.cSqrt_neg, star_one, RCLike.star_def, conj_I]
  have hRm2 : (Rm1 : ℂ) ^ 2 = (Real.sqrt 3 : ℂ) / 4 := Rm1_sq
  ring_nf; simp only [hRm2]; ring_nf; simp only [sqrt3_pow5, sqrt3_cube, sqrt3_sq, I_cube]; ring

/-- Exact value of quartic addend `IIIa` (`PD7.tex` L2434). -/
theorem beta3TermIIIa_val {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    beta3TermIIIa r = (3 : ℂ) * I * (Real.sqrt 3 : ℂ) / 8 := by
  have hP := one_sub_P0_Y_calP_BJetModeOp_fEig hr [((0, 2), 2)] (by simp) 0 .neg
  rw [show (0 : ℤ) + ([((0, 2), 2)].map Prod.snd).sum = 2 by decide] at hP
  simp only [show (2 : ℤ) ≠ 0 by decide, ↓reduceIte, List.map_cons, List.map_nil] at hP
  rw [beta3TermIIIa_def, hP, sum_calPJetTerm_one]
  simp only [map_neg, map_smul, sesqForm_neg_left, sesqForm_smul_left, calPJetTerm_single,
    zero_add, sesqForm_BJetModeOp_fEig, add_zero, ↓reduceIte,
    generalResidue_two_left hr (Or.inl rfl) (by decide : ((2 : ℤ), Sign.neg) ≠ _ ∧ _),
    inv_w2_neg, ent_B02_20, ent_B02_22_pos_neg, Sign.toComplex_neg, Sign.cSqrt_neg,
    RCLike.star_def, conj_I]
  ring_nf; rw [I_cube]; ring

/-- Exact value of quartic addend `IIIb` (`PD7.tex` L2436). -/
theorem beta3TermIIIb_val {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    beta3TermIIIb r = (15 : ℂ) * I * (Real.sqrt 3 : ℂ) / 32 := by
  have hP := one_sub_P0_Y_calP_BJetModeOp_fEig hr [((0, 1), 1), ((0, 1), 1)] (by simp) 0 .neg
  rw [show (0 : ℤ) + ([((0, 1), 1), ((0, 1), 1)].map Prod.snd).sum = 2 by decide] at hP
  simp only [show (2 : ℤ) ≠ 0 by decide, ↓reduceIte, List.map_cons, List.map_nil] at hP
  rw [beta3TermIIIb_def, hP, sum_calPJetTerm_two]
  simp only [map_neg, map_add, map_smul, sesqForm_neg_left, sesqForm_add_left,
    sesqForm_smul_left, calPJetTerm_double, show (0 : ℤ) + 1 = 1 by ring,
    show (1 : ℤ) + 1 = 2 by ring, sesqForm_BJetModeOp_fEig, add_zero, ↓reduceIte,
    ent_B02_22_pos_neg]
  have hres (τ : Sign) :
      generalResidue 2 r [(0, .neg), (1, τ), (2, .neg)] =
        -(1 / 2 + τ.toComplex * (OmegaVal 1 (1 / 4) : ℂ)) * (1 / 3) := by
    rw [generalResidue_three_first_pole hr (Or.inl rfl) (by cases τ <;> decide)
      (by decide : ((2 : ℤ), Sign.neg) ≠ _ ∧ _), mul_inv, inv_w1, inv_w2_neg]
  simp only [hres, ent_B01_10, ent_B01_21, Sign.toComplex_pos, Sign.toComplex_neg,
    Sign.cSqrt_pos, Sign.cSqrt_neg, star_one, RCLike.star_def, conj_I]
  have hR2 : (R01 : ℂ) ^ 2 = (OmegaVal 1 (1 / 4) : ℂ) / 2 := R01_sq
  ring_nf; simp only [hR2]; ring_nf
  simp only [Om1_pow4, Om1_pow3, Om1_sq, I_pow5, I_cube]; ring

/-- Exact value of quartic addend `\widehat{IIIb}` (`PD7.tex` L2439). -/
theorem beta3TermIIIbHat_val {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    beta3TermIIIbHat r = -(15 : ℂ) * I * (Real.sqrt 3 : ℂ) / 128 := by
  have hP := P0_Y_calP_BJetModeOp_fEig hr [((0, 1), 1), ((0, 1), 1)] (by simp) 0 .neg
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    show (0 : ℤ) + (1 + 1) = 2 by decide, show (2 : ℤ) ≠ 0 by decide, ↓reduceIte] at hP
  rw [beta3TermIIIbHat_eq hr, beta3TermIIIb_val hr, hP, sum_calPJetTerm_two_const,
    ← beta3Zeta1_def, map_smul, sesqForm_smul_left, ← coeffAa_def, beta3Zeta1_eq hr, coeffAa_eq]
  ring

/-- Exact value of quartic addend `IVa` (`PD7.tex` L2441). -/
theorem beta3TermIVa_val {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    beta3TermIVa r = -I * (Real.sqrt 3 : ℂ) / 8 := by
  have hP := one_sub_P0_Y_calP_BJetModeOp_fEig hr [((0, 2), 0)] (by simp) 0 .neg
  rw [show (0 : ℤ) + ([((0, 2), 0)].map Prod.snd).sum = 0 by decide] at hP
  simp only [↓reduceIte, List.map_cons, List.map_nil] at hP
  rw [beta3TermIVa_def, hP, sum_calPJetTerm_one]
  simp only [map_smul, sesqForm_smul_left, calPJetTerm_single, add_zero, zero_add,
    sesqForm_BJetModeOp_fEig, ↓reduceIte,
    generalResidue_two_left hr (Or.inl rfl) (by decide : ((0 : ℤ), Sign.pos) ≠ _ ∧ _),
    inv_w0_pos, ent_B02_00, ent_B02_20, Sign.toComplex_pos, Sign.toComplex_neg,
    Sign.cSqrt_pos, Sign.cSqrt_neg, star_one]
  ring

/-- Exact value of quartic addend `IVb` (`PD7.tex` L2443–2444). -/
theorem beta3TermIVb_val {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    beta3TermIVb r = (3 : ℂ) * I * (Real.sqrt 3 : ℂ) / 64 := by
  have hP := one_sub_P0_Y_calP_BJetModeOp_fEig hr [((0, 1), 1), ((0, 1), -1)] (by simp) 0 .neg
  rw [show (0 : ℤ) + ([((0, 1), 1), ((0, 1), -1)].map Prod.snd).sum = 0 by decide] at hP
  simp only [↓reduceIte, List.map_cons, List.map_nil] at hP
  rw [beta3TermIVb_def, hP, sum_calPJetTerm_two]
  simp only [map_add, map_smul, sesqForm_add_left, sesqForm_smul_left, calPJetTerm_double,
    show (0 : ℤ) + -1 = -1 by ring, show (-1 : ℤ) + 1 = 0 by ring, zero_add,
    sesqForm_BJetModeOp_fEig, ↓reduceIte]
  have hres (τ : Sign) :
      generalResidue 2 r [(0, .neg), (-1, τ), (0, .pos)] =
        (3 - τ.toComplex * (Real.sqrt 3 : ℂ)) / 3 := by
    rw [generalResidue_three_first_pole hr (Or.inl rfl) (by cases τ <;> decide)
      (by decide : ((0 : ℤ), Sign.pos) ≠ _ ∧ _), mul_inv, inv_wm1, inv_w0_pos]
    ring
  have h0m1 (τ : Sign) : entCoeff 2 (BJetModeOp 2 0 1 1) 0 (-1) .pos τ =
      star (entCoeff 2 (BJetModeOp 2 0 1 (-1)) (-1) 0 τ .pos) := by
    rw [star_entCoeff_BJetModeOp, neg_neg]
  simp only [hres, h0m1, ent_B01_m10, ent_B02_20, Sign.toComplex_pos, Sign.toComplex_neg,
    Sign.cSqrt_pos, Sign.cSqrt_neg, star_one, star_mul, RCLike.star_def, conj_I,
    map_add, map_sub, map_mul, map_div₀, map_neg, map_one, map_ofNat, Complex.conj_ofReal]
  have hRm2 : (Rm1 : ℂ) ^ 2 = (Real.sqrt 3 : ℂ) / 4 := Rm1_sq
  ring_nf; simp only [hRm2]; ring_nf; simp only [sqrt3_pow5, sqrt3_cube, sqrt3_sq, I_cube]; ring

/-- Exact value of quartic addend `\widehat{IVb}` (`PD7.tex` L2447). -/
theorem beta3TermIVbHat_val {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    beta3TermIVbHat r = (3 : ℂ) * I * (Real.sqrt 3 : ℂ) / 64 := by
  have hP := P0_Y_calP_BJetModeOp_fEig hr [((0, 1), 1), ((0, 1), -1)] (by simp) 0 .neg
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    show (0 : ℤ) + (1 + -1) = 0 by decide, ↓reduceIte] at hP
  rw [beta3TermIVbHat_eq hr, beta3TermIVb_val hr, hP, sum_calPJetTerm_two_const,
    map_neg, map_smul, sesqForm_neg_left, sesqForm_smul_left, ← coeffBa_def, coeffBa_eq]
  ring

/-- Exact value of quartic addend `IVc` (`PD7.tex` L2449). -/
theorem beta3TermIVc_val {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    beta3TermIVc r = (5 : ℂ) * I * (Real.sqrt 3 : ℂ) / 64 := by
  have hP := one_sub_P0_Y_calP_BJetModeOp_fEig hr [((0, 1), -1), ((0, 1), 1)] (by simp) 0 .neg
  rw [show (0 : ℤ) + ([((0, 1), -1), ((0, 1), 1)].map Prod.snd).sum = 0 by decide] at hP
  simp only [↓reduceIte, List.map_cons, List.map_nil] at hP
  rw [beta3TermIVc_def, hP, sum_calPJetTerm_two]
  simp only [map_add, map_smul, sesqForm_add_left, sesqForm_smul_left, calPJetTerm_double,
    show (0 : ℤ) + 1 = 1 by ring, show (1 : ℤ) + -1 = 0 by ring, zero_add,
    sesqForm_BJetModeOp_fEig, ↓reduceIte]
  have hres (τ : Sign) :
      generalResidue 2 r [(0, .neg), (1, τ), (0, .pos)] =
        1 / 2 + τ.toComplex * (OmegaVal 1 (1 / 4) : ℂ) := by
    rw [generalResidue_three_first_pole hr (Or.inl rfl) (by cases τ <;> decide)
      (by decide : ((0 : ℤ), Sign.pos) ≠ _ ∧ _), mul_inv, inv_w1, inv_w0_pos]
    ring
  have h01 (τ : Sign) : entCoeff 2 (BJetModeOp 2 0 1 (-1)) 0 1 .pos τ =
      star (entCoeff 2 (BJetModeOp 2 0 1 1) 1 0 τ .pos) := by
    rw [star_entCoeff_BJetModeOp]
  simp only [hres, h01, ent_B01_10, ent_B02_20, Sign.toComplex_pos, Sign.toComplex_neg,
    Sign.cSqrt_pos, Sign.cSqrt_neg, star_one, star_mul, RCLike.star_def, conj_I,
    map_add, map_mul, map_div₀, map_neg, map_one, map_ofNat, Complex.conj_ofReal]
  have hR2 : (R01 : ℂ) ^ 2 = (OmegaVal 1 (1 / 4) : ℂ) / 2 := R01_sq
  ring_nf; simp only [hR2]; ring_nf; simp only [Om1_pow4, Om1_pow3, Om1_sq, I_cube]; ring

/-- Exact value of quartic addend `\widehat{IVc}` (`PD7.tex` L2451). -/
theorem beta3TermIVcHat_val {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    beta3TermIVcHat r = (5 : ℂ) * I * (Real.sqrt 3 : ℂ) / 64 := by
  have hP := P0_Y_calP_BJetModeOp_fEig hr [((0, 1), -1), ((0, 1), 1)] (by simp) 0 .neg
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    show (0 : ℤ) + (-1 + 1) = 0 by decide, ↓reduceIte] at hP
  rw [beta3TermIVcHat_eq hr, beta3TermIVc_val hr, hP, sum_calPJetTerm_two_const,
    map_neg, map_smul, sesqForm_neg_left, sesqForm_smul_left, ← coeffBa_def, coeffBa_eq]
  ring

/-- Exact value of quartic addend `Va` (`PD7.tex` L2453). -/
theorem beta3TermVa_val {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    beta3TermVa r = -(5 : ℂ) * I * (Real.sqrt 3 : ℂ) / 32 := by
  rw [beta3TermVa_def, sesqForm_BJetModeOp_calP_single hr]
  simp only [zero_add,
    generalResidue_two_left hr (Or.inl rfl) (by decide : ((1 : ℤ), Sign.pos) ≠ _ ∧ _),
    generalResidue_two_left hr (Or.inl rfl) (by decide : ((1 : ℤ), Sign.neg) ≠ _ ∧ _),
    inv_w1, ent_B01_21, ent_B03_10, Sign.toComplex_pos, Sign.toComplex_neg,
    Sign.cSqrt_pos, Sign.cSqrt_neg, star_one, RCLike.star_def, conj_I]
  have hR2 : (R01 : ℂ) ^ 2 = (OmegaVal 1 (1 / 4) : ℂ) / 2 := R01_sq
  ring_nf; simp only [hR2]; ring_nf; simp only [Om1_pow4, Om1_pow3, Om1_sq, I_cube]; ring

/-- Exact value of quartic addend `Vb` (`PD7.tex` L2455–2457). -/
theorem beta3TermVb_val {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    beta3TermVb r = -(25 : ℂ) * I * (Real.sqrt 3 : ℂ) / 128 := by
  rw [beta3TermVb_def, sesqForm_BJetModeOp_calP_double hr]
  have hres (τ₁ τ₂ : Sign) :
      generalResidue 2 r [(0, .neg), (1, τ₁), (1, τ₂)] =
        -(1 / 2 + τ₁.toComplex * (OmegaVal 1 (1 / 4) : ℂ)) *
          -(1 / 2 + τ₂.toComplex * (OmegaVal 1 (1 / 4) : ℂ)) := by
    rw [generalResidue_three_first_pole hr (Or.inl rfl)
      (by cases τ₁ <;> decide) (by cases τ₂ <;> decide), mul_inv, inv_w1, inv_w1]
  simp only [show (0 : ℤ) + 1 = 1 by ring, add_zero]
  simp only [hres, sum_sign, ent_B01_21, ent_B02_11, ent_B01_10, Sign.toComplex_pos,
    Sign.toComplex_neg, Sign.cSqrt_pos, Sign.cSqrt_neg, star_one, RCLike.star_def, map_one,
    conj_I]
  have hR2 : (R01 : ℂ) ^ 2 = (OmegaVal 1 (1 / 4) : ℂ) / 2 := R01_sq
  ring_nf; simp only [hR2]; ring_nf
  simp only [Om1_pow7, Om1_pow6, Om1_pow5, Om1_pow4, Om1_pow3, Om1_sq, I_pow5, I_cube]; ring

/-- Exact value of quartic addend `Vc` (`PD7.tex` L2459). -/
theorem beta3TermVc_val {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    beta3TermVc r = (5 : ℂ) * I * (Real.sqrt 3 : ℂ) / 32 := by
  have hP := one_sub_P0_Y_calP_BJetModeOp_fEig hr [((0, 1), -1), ((0, 1), -1)]
    (List.cons_ne_nil _ _) 2 .pos
  rw [show (2 : ℤ) + ([((0, 1), -1), ((0, 1), -1)].map Prod.snd).sum = 0 by decide] at hP
  simp only [↓reduceIte, List.map_cons, List.map_nil] at hP
  rw [beta3TermVc_def, hP, sum_calPJetTerm_two]
  simp only [map_add, map_smul, sesqForm_add_right, sesqForm_smul_right]
  have h00 : sesqForm (BJetModeOp 2 0 2 0 (fEig 0 .neg (1 / 4)))
      (inclYX (fEig 0 .pos (1 / 4))) = I / 2 := by
    rw [sesqForm_BJetModeOp_fEig,
      ite_eq_left_iff.mpr fun h ↦ absurd (by ring : (0 : ℤ) = 0 + 0) h,
      add_zero, ent_B02_00, Sign.cSqrt_neg, Sign.cSqrt_pos,
      Sign.toComplex_neg, Sign.toComplex_pos, star_one]
    ring
  have hres (τ : Sign) :
      generalResidue 2 r [(2, .pos), (1, τ), (0, .pos)] =
        1 / 2 + τ.toComplex * (OmegaVal 1 (1 / 4) : ℂ) := by
    have hp : ([(2, .pos), (1, τ), (0, .pos)] : List (ℤ × Sign)).Perm
        [(2, .pos), (0, .pos), (1, τ)] := List.Perm.cons _ (List.Perm.swap _ _ _)
    rw [generalResidue_perm 2 r hp, generalResidue_three_first_pole hr (Or.inr rfl)
        (by decide : ((0 : ℤ), Sign.pos) ≠ _ ∧ _) (by cases τ <;> decide),
      mul_inv, inv_w0_pos, inv_w1]; ring
  simp only [calPJetTerm_double, h00, show (2 : ℤ) + -1 = 1 by ring,
    show (1 : ℤ) + -1 = 0 by ring, star_mul, star_entCoeff_BJetModeOp, neg_neg]
  simp only [hres, ent_B01_21, ent_B01_10, Sign.toComplex_pos, Sign.toComplex_neg,
    Sign.cSqrt_pos, Sign.cSqrt_neg, star_one, star_neg, RCLike.star_def, conj_I,
    map_add, map_mul, map_neg, map_div₀, map_one, map_ofNat, Complex.conj_ofReal]
  have hR2 : (R01 : ℂ) ^ 2 = (OmegaVal 1 (1 / 4) : ℂ) / 2 := R01_sq
  ring_nf; simp only [hR2]; ring_nf; simp only [Om1_pow4, Om1_sq, I_cube]; ring

/-- Exact value of quartic addend `\widehat{Vc}` (`PD7.tex` L2461). -/
theorem beta3TermVcHat_val {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    beta3TermVcHat r = -(15 : ℂ) * I * (Real.sqrt 3 : ℂ) / 128 := by
  have hP := P0_Y_calP_BJetModeOp_fEig hr [((0, 1), -1), ((0, 1), -1)] (by simp) 2 .pos
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    show (2 : ℤ) + (-1 + -1) = 0 by decide, ↓reduceIte] at hP
  rw [beta3TermVcHat_eq hr, beta3TermVc_val hr, hP, sum_calPJetTerm_two_const,
    ← neg_smul, ← beta3Zeta2_def, map_smul, sesqForm_smul_right, ← coeffCa_def,
    beta3Zeta2_eq hr, coeffCa_eq]
  simp only [star_div₀, star_mul, RCLike.star_def, conj_I, Complex.conj_ofReal, map_ofNat]
  ring

/-- Exact evaluation of the weighted Part 1 quartic `β₃` sum (`Θ .. \widehat{Vc}`). -/
theorem beta3Part1Sum_val {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    beta3Part1Sum r = (3 : ℂ) * I * (Real.sqrt 3 : ℂ) / 32 := by
  rw [beta3Part1Sum_def, beta3TermTheta_val, beta3TermI_val hr, beta3TermII_val hr,
    beta3TermIIIa_val hr, beta3TermIIIb_val hr, beta3TermIIIbHat_val hr,
    beta3TermIVa_val hr, beta3TermIVb_val hr, beta3TermIVbHat_val hr,
    beta3TermIVc_val hr, beta3TermIVcHat_val hr, beta3TermVa_val hr, beta3TermVb_val hr,
    beta3TermVc_val hr, beta3TermVcHat_val hr]
  ring

end Papers.arxiv_2401_14689

end
