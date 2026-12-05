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
public import Papers.arxiv_2401_14689.EntanglementCoeffs
public import Papers.arxiv_2401_14689.QuarticBeta3EvalHelpers

import Papers.arxiv_2401_14689.OperatorJets
import Papers.arxiv_2401_14689.EntanglementEvaluation
import Papers.arxiv_2401_14689.ProjectorJets
import Papers.arxiv_2401_14689.QuadraticCoeffsAux
import Papers.arxiv_2401_14689.QuadraticAndCubicCoeffs
import Papers.arxiv_2401_14689.CubicBeta2Aux
import Papers.arxiv_2401_14689.QuarticBeta3Aux

/-!
# Evaluation of Quartic `β₃` Part 2 Addends (`Vd` through `L`)

Section 4 of Berti–Maspero–Ventura (`arXiv:2401.14689`, `PD7.tex` L2462–2541):
exact closed-form evaluation of the second half of the named quartic addends
`Vd, Ve, \widehat{Ve}, Vf, Vg, Vh, VIa, VIb, VIc, \widehat{VIc}, VId`, the inner-projector
remainder `L`, and their weighted sum `beta3Part2Sum r = -(87 : ℂ) * I * (Real.sqrt 3 : ℂ) / 512`.

## Source notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_14689

open Complex Filter TauCeti
open scoped Topology ComplexConjugate

/-! ### 1. Private algebraic helpers, residues, and entanglement coefficients -/

private theorem I_cube : (I : ℂ) ^ 3 = -I := by rw [pow_succ, I_sq]; ring
private theorem I_pow_four : (I : ℂ) ^ 4 = 1 := by linear_combination I * I_cube - I_sq
private theorem I_pow_five : (I : ℂ) ^ 5 = I := by rw [pow_succ, I_pow_four, one_mul]
private theorem sqrt3_sq : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
private theorem sqrt3_cube : (Real.sqrt 3 : ℂ) ^ 3 = 3 * (Real.sqrt 3 : ℂ) := by
  rw [pow_succ, sqrt3_sq]
private theorem sqrt3_pow_four : (Real.sqrt 3 : ℂ) ^ 4 = 9 := by
  rw [pow_succ, sqrt3_cube]; linear_combination 3 * sqrt3_sq
private theorem sqrt3_pow_five : (Real.sqrt 3 : ℂ) ^ 5 = 9 * (Real.sqrt 3 : ℂ) := by
  rw [pow_succ, sqrt3_pow_four]
private theorem Om1_sq : (OmegaVal 1 (1 / 4) : ℂ) ^ 2 = 5 / 4 := by
  rw [← Complex.ofReal_pow, OmegaVal_one_quarter_sq]; push_cast; rfl
private theorem Om1_cube : (OmegaVal 1 (1 / 4) : ℂ) ^ 3 =
    (5 / 4 : ℂ) * (OmegaVal 1 (1 / 4) : ℂ) := by rw [pow_succ, Om1_sq]
private theorem Om1_pow_four : (OmegaVal 1 (1 / 4) : ℂ) ^ 4 = 25 / 16 := by
  rw [pow_succ, Om1_cube]; linear_combination (5 / 4 : ℂ) * Om1_sq
private theorem Om1_pow_five : (OmegaVal 1 (1 / 4) : ℂ) ^ 5 =
    (25 / 16 : ℂ) * (OmegaVal 1 (1 / 4) : ℂ) := by rw [pow_succ, Om1_pow_four]
private theorem Om3_sq : (OmegaVal 3 (1 / 4) : ℂ) ^ 2 = 13 / 4 := by
  rw [← Complex.ofReal_pow, OmegaVal_three_quarter_sq]; push_cast; rfl
private theorem Om3_cube : (OmegaVal 3 (1 / 4) : ℂ) ^ 3 =
    (13 / 4 : ℂ) * (OmegaVal 3 (1 / 4) : ℂ) := by rw [pow_succ, Om3_sq]
private theorem Om3_pow_four : (OmegaVal 3 (1 / 4) : ℂ) ^ 4 = 169 / 16 := by
  rw [pow_succ, Om3_cube]; linear_combination (13 / 4 : ℂ) * Om3_sq

private def R01 : ℝ := Real.sqrt (OmegaVal 1 (1 / 4) / 2)
private def Rm1 : ℝ := Real.sqrt (Real.sqrt 3 / 4)
private def R03 : ℝ := Real.sqrt (OmegaVal 3 (1 / 4) / 2)

private theorem R01_sq : (R01 : ℂ) ^ 2 = (OmegaVal 1 (1 / 4) : ℂ) / 2 := by
  rw [← Complex.ofReal_pow, R01, Real.sq_sqrt (div_pos OmegaVal_one_quarter_pos two_pos).le]
  push_cast; rfl
private theorem Rm1_sq : (Rm1 : ℂ) ^ 2 = (Real.sqrt 3 : ℂ) / 4 := by
  rw [← Complex.ofReal_pow, Rm1, Real.sq_sqrt (by positivity)]; push_cast; rfl
private theorem R03_sq : (R03 : ℂ) ^ 2 = (OmegaVal 3 (1 / 4) : ℂ) / 2 := by
  rw [← Complex.ofReal_pow, R03, Real.sq_sqrt (div_pos OmegaVal_three_quarter_pos two_pos).le]
  push_cast; rfl
private theorem sqrt_Om1_half : (Real.sqrt (OmegaVal 1 (1 / 4) * (1 / 2)) : ℂ) = (R01 : ℂ) := by
  congr 1; rw [R01]; ring_nf
private theorem sqrt_three_half_Om1 :
    (Real.sqrt ((3 / 2) * OmegaVal 1 (1 / 4)) : ℂ) = (Real.sqrt 3 : ℂ) * (R01 : ℂ) := by
  rw [← Complex.ofReal_mul]; congr 1; rw [R01, ← Real.sqrt_mul (by norm_num)]; congr 1; ring
private theorem sqrt_Rm1 : (Real.sqrt (Real.sqrt 3 / 2 * (1 / 2)) : ℂ) = (Rm1 : ℂ) := by
  congr 1; rw [Rm1]; ring_nf
private theorem sqrt_Om1_Om_m1 :
    (Real.sqrt (OmegaVal 1 (1 / 4) * (Real.sqrt 3 / 2)) : ℂ) = 2 * (R01 : ℂ) * (Rm1 : ℂ) := by
  rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_mul]; congr 1
  rw [← Real.sqrt_sq (x := 2 * R01 * Rm1) (by dsimp only [R01, Rm1]; positivity)]; congr 1
  rw [mul_pow, mul_pow, R01, Rm1, Real.sq_sqrt (div_pos OmegaVal_one_quarter_pos two_pos).le,
    Real.sq_sqrt (by positivity)]; ring
private theorem sqrt_Om3_half : (Real.sqrt (OmegaVal 3 (1 / 4) * (1 / 2)) : ℂ) = (R03 : ℂ) := by
  congr 1; rw [R03]; ring_nf
private theorem sqrt_Om3_three_half :
    (Real.sqrt (OmegaVal 3 (1 / 4) * (3 / 2)) : ℂ) = (Real.sqrt 3 : ℂ) * (R03 : ℂ) := by
  rw [← Complex.ofReal_mul]; congr 1; rw [R03, ← Real.sqrt_mul (by norm_num)]; congr 1; ring
private theorem sqrt_Om3_Om1 :
    (Real.sqrt (OmegaVal 3 (1 / 4) * OmegaVal 1 (1 / 4)) : ℂ) = 2 * (R03 : ℂ) * (R01 : ℂ) := by
  rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_mul]; congr 1
  rw [← Real.sqrt_sq (x := 2 * R03 * R01) (by dsimp only [R03, R01]; positivity)]; congr 1
  rw [mul_pow, mul_pow, R03, R01, Real.sq_sqrt (div_pos OmegaVal_three_quarter_pos two_pos).le,
    Real.sq_sqrt (div_pos OmegaVal_one_quarter_pos two_pos).le]; ring
private theorem sqrt_three_half_half :
    (Real.sqrt ((3 / 2 : ℝ) * (1 / 2)) : ℂ) = (Real.sqrt 3 : ℂ) / 2 := by
  rw [show (3 / 2 : ℝ) * (1 / 2) = 3 / (2 : ℝ) ^ 2 by norm_num,
    Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]; push_cast; rfl

private theorem inv_w0_pos : (((omegaVal 0 .pos (1 / 4) - 3 / 4 : ℝ) : ℂ))⁻¹ = -1 := by
  rw [omegaVal_zero_pos_quarter]; norm_num
private theorem inv_w2_neg : (((omegaVal 2 .neg (1 / 4) - 3 / 4 : ℝ) : ℂ))⁻¹ = 1 / 3 := by
  rw [omegaVal_two_neg_quarter]; norm_num
private theorem inv_w1 (τ : Sign) :
    (((omegaVal 1 τ (1 / 4) - 3 / 4 : ℝ) : ℂ))⁻¹ =
      -(1 / 2 + τ.toComplex * (OmegaVal 1 (1 / 4) : ℂ)) := by
  rw [omegaVal_one_sub_three_fourths]; apply inv_eq_of_mul_eq_one_right
  cases τ <;> simp only [Sign.toComplex_pos, Sign.toReal_pos, Sign.toComplex_neg,
    Sign.toReal_neg] <;> push_cast <;> linear_combination Om1_sq
private theorem inv_wm1 (τ : Sign) :
    (((omegaVal (-1) τ (1 / 4) - 3 / 4 : ℝ) : ℂ))⁻¹ =
      (-3 + τ.toComplex * (Real.sqrt 3 : ℂ)) / 3 := by
  rw [omegaVal_neg_one_sub_three_fourths]; apply inv_eq_of_mul_eq_one_right
  cases τ <;> simp only [Sign.toComplex_pos, Sign.toReal_pos, Sign.toComplex_neg,
    Sign.toReal_neg] <;> push_cast <;> linear_combination -sqrt3_sq / 6
private theorem inv_w3 (τ : Sign) :
    (((omegaVal 3 τ (1 / 4) - 3 / 4 : ℝ) : ℂ))⁻¹ =
      (5 / 2 + τ.toComplex * (OmegaVal 3 (1 / 4) : ℂ)) / 3 := by
  rw [omegaVal_three_sub_three_fourths]; apply inv_eq_of_mul_eq_one_right
  cases τ <;> simp only [Sign.toComplex_pos, Sign.toReal_pos, Sign.toComplex_neg,
    Sign.toReal_neg] <;> push_cast <;> linear_combination -Om3_sq / 3

private theorem generalResidue_four_first_pole {r : ℝ} (hr : IsSeparatingRadius 2 r)
    {q₀ q₁ q₂ q₃ : ℤ × Sign} (hq₀ : q₀ = (0, .neg) ∨ q₀ = (2, .pos))
    (hq₁ : q₁ ≠ (0, .neg) ∧ q₁ ≠ (2, .pos)) (hq₂ : q₂ ≠ (0, .neg) ∧ q₂ ≠ (2, .pos))
    (hq₃ : q₃ ≠ (0, .neg) ∧ q₃ ≠ (2, .pos)) :
    generalResidue 2 r [q₀, q₁, q₂, q₃] =
      (((omegaVal q₁.1 q₁.2 (1 / 4) - 3 / 4 : ℝ) : ℂ))⁻¹ *
        (((omegaVal q₂.1 q₂.2 (1 / 4) - 3 / 4 : ℝ) : ℂ))⁻¹ *
        (((omegaVal q₃.1 q₃.2 (1 / 4) - 3 / 4 : ℝ) : ℂ))⁻¹ := by
  have hpole : omegaVal q₀.1 q₀.2 (muBar 2) = omegaStar 2 := by
    rw [omegaStar_two]; exact omegaVal_two_eq_three_fourths_iff.2 hq₀
  have hrest : ∀ q ∈ [q₁, q₂, q₃], omegaVal q.1 q.2 (muBar 2) ≠ omegaStar 2 :=
    List.forall_mem_cons.2 ⟨omegaVal_ne_three_fourths hq₁.1 hq₁.2,
      List.forall_mem_cons.2 ⟨omegaVal_ne_three_fourths hq₂.1 hq₂.2,
        List.forall_mem_singleton.2 (omegaVal_ne_three_fourths hq₃.1 hq₃.2)⟩⟩
  have hres := generalResidue_single_pole (p := 2) (by norm_num) hr
    (List.Perm.refl [q₀, q₁, q₂, q₃]) hpole hrest
  simp only [muBar_two, omegaStar_two, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, mul_inv] at hres
  rw [hres]; simp only [one_div]; ring

private theorem generalResidue_four_first_third_pole {r : ℝ} (hr : IsSeparatingRadius 2 r)
    {q₀ q₁ q₂ q₃ : ℤ × Sign} (hq₀ : q₀ = (0, .neg) ∨ q₀ = (2, .pos))
    (hq₁ : q₁ ≠ (0, .neg) ∧ q₁ ≠ (2, .pos)) (hq₂ : q₂ = (0, .neg) ∨ q₂ = (2, .pos))
    (hq₃ : q₃ ≠ (0, .neg) ∧ q₃ ≠ (2, .pos)) :
    generalResidue 2 r [q₀, q₁, q₂, q₃] =
      -((((omegaVal q₁.1 q₁.2 (1 / 4) - 3 / 4 : ℝ) : ℂ))⁻¹ +
          (((omegaVal q₃.1 q₃.2 (1 / 4) - 3 / 4 : ℝ) : ℂ))⁻¹) *
        ((((omegaVal q₁.1 q₁.2 (1 / 4) - 3 / 4 : ℝ) : ℂ))⁻¹ *
          (((omegaVal q₃.1 q₃.2 (1 / 4) - 3 / 4 : ℝ) : ℂ))⁻¹) := by
  have hpole₀ : omegaVal q₀.1 q₀.2 (muBar 2) = omegaStar 2 := by
    rw [omegaStar_two]; exact omegaVal_two_eq_three_fourths_iff.2 hq₀
  have hpole₂ : omegaVal q₂.1 q₂.2 (muBar 2) = omegaStar 2 := by
    rw [omegaStar_two]; exact omegaVal_two_eq_three_fourths_iff.2 hq₂
  have hrest : ∀ q ∈ [q₁, q₃], omegaVal q.1 q.2 (muBar 2) ≠ omegaStar 2 :=
    List.forall_mem_cons.2 ⟨omegaVal_ne_three_fourths hq₁.1 hq₁.2,
      List.forall_mem_singleton.2 (omegaVal_ne_three_fourths hq₃.1 hq₃.2)⟩
  have hres := generalResidue_double_pole (p := 2) (by norm_num) hr
    (List.Perm.cons q₀ (List.Perm.swap q₂ q₁ [q₃])) hpole₀ hpole₂ hrest
  simp only [muBar_two, omegaStar_two] at hres
  have hs : (∑ x : Fin [q₁, q₃].length, ((omegaVal [q₁, q₃][x.1].1 [q₁, q₃][x.1].2 (1 / 4) -
      3 / 4 : ℝ) : ℂ)⁻¹) = _ := Fin.sum_univ_two _
  have hp : (∏ x : Fin [q₁, q₃].length, ((omegaVal [q₁, q₃][x.1].1 [q₁, q₃][x.1].2 (1 / 4) -
      3 / 4 : ℝ) : ℂ)⁻¹) = _ := Fin.prod_univ_two _
  rw [hres, hs, hp]; rfl

private theorem calPJetTerm_triple (r : ℝ) (i₂ n₂ : ℕ) (κ₂ : ℤ)
    (i₃ n₃ : ℕ) (κ₃ : ℤ) (i₄ n₄ : ℕ) (κ₄ : ℤ)
    (hne : [((i₂, n₂), κ₂), ((i₃, n₃), κ₃), ((i₄, n₄), κ₄)] ≠ [])
    (j : ℤ) (σ : Sign) (τs : Fin 2 → Sign) (τ₃ : Sign) :
    calPJetTerm r [((i₂, n₂), κ₂), ((i₃, n₃), κ₃), ((i₄, n₄), κ₄)] hne j σ τs τ₃ =
      (τs 0).toComplex * (τs 1).toComplex *
        (entCoeff 2 (BJetModeOp 2 i₄ n₄ κ₄) (j + κ₄) j (τs 0) σ *
          entCoeff 2 (BJetModeOp 2 i₃ n₃ κ₃) ((j + κ₄) + κ₃) (j + κ₄) (τs 1) (τs 0) *
          entCoeff 2 (BJetModeOp 2 i₂ n₂ κ₂) (((j + κ₄) + κ₃) + κ₂) ((j + κ₄) + κ₃)
            τ₃ (τs 1)) *
        generalResidue 2 r [(j, σ), (j + κ₄, τs 0), ((j + κ₄) + κ₃, τs 1),
          (((j + κ₄) + κ₃) + κ₂, τ₃)] := by
  rw [calPJetTerm_def]; dsimp only
  have hsn0 : Fin.snoc (α := fun _ ↦ Sign) τs τ₃ 0 = τs 0 := by
    rw [show (0 : Fin 3) = Fin.castSucc 0 from rfl, Fin.snoc_castSucc]
  have hsn1 : Fin.snoc (α := fun _ ↦ Sign) τs τ₃ 1 = τs 1 := by
    rw [show (1 : Fin 3) = Fin.castSucc 1 from rfl, Fin.snoc_castSucc]
  have hsn2 : Fin.snoc (α := fun _ ↦ Sign) τs τ₃ 2 = τ₃ := by
    rw [show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  let ls := [((i₂, n₂), κ₂), ((i₃, n₃), κ₃), ((i₄, n₄), κ₄)]
  let σs := Equiv.piCongrLeft' (fun _ ↦ Sign) (finCongr (by decide : 2 + 1 = 3))
    (Fin.snoc τs τ₃)
  have hp1 : (∏ m : Fin 2, (τs m).toComplex) = (τs 0).toComplex * (τs 1).toComplex :=
    Fin.prod_univ_two _
  have hp2 : (∏ m : Fin 3, entCoeff 2 (BJetModeOp 2 ls.reverse[m.1].1.1
      ls.reverse[m.1].1.2 ls.reverse[m.1].2) (modeJetPrefix j ls (m.1 + 1))
      (modeJetPrefix j ls m.1) (σs m) (sigAt σ σs m.1)) =
      entCoeff 2 (BJetModeOp 2 i₄ n₄ κ₄) (j + κ₄) j (τs 0) σ *
        entCoeff 2 (BJetModeOp 2 i₃ n₃ κ₃) ((j + κ₄) + κ₃) (j + κ₄) (τs 1) (τs 0) *
        entCoeff 2 (BJetModeOp 2 i₂ n₂ κ₂) (((j + κ₄) + κ₃) + κ₂) ((j + κ₄) + κ₃)
          τ₃ (τs 1) := by
    rw [Fin.prod_univ_three]
    simp [ls, σs, modeJetPrefix_def, sigAt_zero, sigAt_succ_lt, hsn0, hsn1, hsn2, add_assoc]
  have hres : ((j, σ) :: List.ofFn fun m : Fin 3 ↦ (modeJetPrefix j ls (m.1 + 1), σs m)) =
      [(j, σ), (j + κ₄, τs 0), ((j + κ₄) + κ₃, τs 1), (((j + κ₄) + κ₃) + κ₂, τ₃)] := by
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
    simp [ls, σs, modeJetPrefix_def, hsn0, hsn1, hsn2, add_assoc]
  exact congrArg₂ (· * ·) (congrArg₂ (· * ·) hp1 hp2) (congrArg (generalResidue 2 r) hres)

private theorem sesqForm_BJetModeOp_calP_triple {r : ℝ} (hr : IsSeparatingRadius 2 r)
    (i₁ n₁ : ℕ) (κ₁ : ℤ) (i₂ n₂ : ℕ) (κ₂ : ℤ)
    (i₃ n₃ : ℕ) (κ₃ : ℤ) (i₄ n₄ : ℕ) (κ₄ : ℤ) (j j' : ℤ) (σ σ' : Sign) :
    sesqForm (BJetModeOp 2 i₁ n₁ κ₁
        (calP 2 r [BJetModeOp 2 i₂ n₂ κ₂, BJetModeOp 2 i₃ n₃ κ₃, BJetModeOp 2 i₄ n₄ κ₄]
          (inclYX (fEig j σ (1 / 4))))) (inclYX (fEig j' σ' (1 / 4))) =
      ∑ τ₁ : Sign, ∑ τ₂ : Sign, ∑ τ₃ : Sign,
        τ₁.toComplex * τ₂.toComplex * τ₃.toComplex *
          entCoeff 2 (BJetModeOp 2 i₁ n₁ κ₁) j' (((j + κ₄) + κ₃) + κ₂) σ' τ₃ *
          entCoeff 2 (BJetModeOp 2 i₂ n₂ κ₂) (((j + κ₄) + κ₃) + κ₂) ((j + κ₄) + κ₃) τ₃ τ₂ *
          entCoeff 2 (BJetModeOp 2 i₃ n₃ κ₃) ((j + κ₄) + κ₃) (j + κ₄) τ₂ τ₁ *
          entCoeff 2 (BJetModeOp 2 i₄ n₄ κ₄) (j + κ₄) j τ₁ σ *
          generalResidue 2 r [(j, σ), (j + κ₄, τ₁), ((j + κ₄) + κ₃, τ₂),
            (((j + κ₄) + κ₃) + κ₂, τ₃)] := by
  have hne : [((i₂, n₂), κ₂), ((i₃, n₃), κ₃), ((i₄, n₄), κ₄)] ≠ [] := by simp
  have hcal := calP_BJetModeOp_fEig_two hr
    [((i₂, n₂), κ₂), ((i₃, n₃), κ₃), ((i₄, n₄), κ₄)] hne j σ
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hcal
  rw [hcal, map_sum, sesqForm_sum_left]
  let e := piFinTwoEquiv (fun _ ↦ Sign)
  have hterm (τs : Fin 2 → Sign) :
      sesqForm (BJetModeOp 2 i₁ n₁ κ₁ (∑ τ₃ : Sign,
          (τ₃.toComplex * calPJetTerm r [((i₂, n₂), κ₂), ((i₃, n₃), κ₃), ((i₄, n₄), κ₄)]
            hne j σ τs τ₃) • fEig (j + (κ₂ + (κ₃ + κ₄))) τ₃ (1 / 4)))
          (inclYX (fEig j' σ' (1 / 4))) =
        ∑ τ₃ : Sign, τ₃.toComplex * (τs 0).toComplex * (τs 1).toComplex *
          entCoeff 2 (BJetModeOp 2 i₁ n₁ κ₁) j' (((j + κ₄) + κ₃) + κ₂) σ' τ₃ *
          entCoeff 2 (BJetModeOp 2 i₂ n₂ κ₂) (((j + κ₄) + κ₃) + κ₂) ((j + κ₄) + κ₃) τ₃ (τs 1) *
          entCoeff 2 (BJetModeOp 2 i₃ n₃ κ₃) ((j + κ₄) + κ₃) (j + κ₄) (τs 1) (τs 0) *
          entCoeff 2 (BJetModeOp 2 i₄ n₄ κ₄) (j + κ₄) j (τs 0) σ *
          generalResidue 2 r [(j, σ), (j + κ₄, τs 0), ((j + κ₄) + κ₃, τs 1),
            (((j + κ₄) + κ₃) + κ₂, τ₃)] := by
    rw [map_sum, sesqForm_sum_left]
    refine Finset.sum_congr rfl fun τ₃ _ ↦ ?_
    rw [map_smul, sesqForm_smul_left, calPJetTerm_triple]
    have hent : sesqForm (BJetModeOp 2 i₁ n₁ κ₁ (fEig (j + (κ₂ + (κ₃ + κ₄))) τ₃ (1 / 4)))
        (inclYX (fEig j' σ' (1 / 4))) =
        entCoeff 2 (BJetModeOp 2 i₁ n₁ κ₁) j' (((j + κ₄) + κ₃) + κ₂) σ' τ₃ := by
      rw [show j + (κ₂ + (κ₃ + κ₄)) = ((j + κ₄) + κ₃) + κ₂ by ring, entCoeff_def,
        entCoeffAt_def, muBar_two]
    rw [hent]; ring
  refine (Finset.sum_congr rfl fun τs _ ↦ hterm τs).trans ?_
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun τ₁ _ ↦ Finset.sum_congr rfl fun τ₂ _ ↦
    Finset.sum_congr rfl fun τ₃ _ ↦ ?_
  rw [show e.symm (τ₁, τ₂) 0 = τ₁ from rfl, show e.symm (τ₁, τ₂) 1 = τ₂ from rfl]; ring

private theorem ent_B01_10 (τ σ : Sign) :
    entCoeff 2 (BJetModeOp 2 0 1 1) 1 0 τ σ =
      (1 / 2 : ℂ) * σ.cSqrt * star τ.cSqrt * (R01 : ℂ) *
        (-1 + σ.toComplex * (1 / 2) + τ.toComplex * (OmegaVal 1 (1 / 4) : ℂ)) := by
  have h := entCoeff_BJetModeOp_zero_succ (n := 1) (by norm_num) (by norm_num) 1 0 τ σ
  rw [zero_add] at h; rw [h, OmegaVal_zero_quarter, sqrt_Om1_half, RCLike.star_def]
  (conv_lhs => simp [sgnPlus_def, stokesPCoeff_def, stokesACoeff_def]); ring_nf
private theorem ent_B01_21 (σ' τ : Sign) :
    entCoeff 2 (BJetModeOp 2 0 1 1) 2 1 σ' τ =
      (1 / 2 : ℂ) * τ.cSqrt * star σ'.cSqrt * (Real.sqrt 3 : ℂ) * (R01 : ℂ) *
        (-1 + τ.toComplex * (OmegaVal 1 (1 / 4) : ℂ) + σ'.toComplex * (3 / 2)) := by
  have h := entCoeff_BJetModeOp_zero_succ (n := 1) (by norm_num) (by norm_num) 1 1 σ' τ
  rw [show (1 : ℤ) + 1 = 2 by ring] at h
  rw [h, OmegaVal_two_quarter, sqrt_three_half_Om1, RCLike.star_def]
  (conv_lhs => simp [sgnPlus_def, stokesPCoeff_def, stokesACoeff_def]); ring_nf
private theorem ent_B01_m10 (τ σ : Sign) :
    entCoeff 2 (BJetModeOp 2 0 1 (-1)) (-1) 0 τ σ =
      (1 / 4 : ℂ) * σ.cSqrt * star τ.cSqrt * (Rm1 : ℂ) *
        (-2 + σ.toComplex - τ.toComplex * (Real.sqrt 3 : ℂ)) := by
  have h := entCoeff_BJetModeOp_zero_succ (n := 1) (by norm_num) (by norm_num) (-1) 0 τ σ
  rw [zero_add] at h
  rw [h, OmegaVal_zero_quarter, OmegaVal_neg_one_quarter, sqrt_Rm1, RCLike.star_def]
  (conv_lhs => simp [sgnPlus_def, stokesPCoeff_def, stokesACoeff_def]); ring
private theorem ent_B01_32 (τ σ : Sign) :
    entCoeff 2 (BJetModeOp 2 0 1 1) 3 2 τ σ =
      (1 / 4 : ℂ) * σ.cSqrt * star τ.cSqrt * (Real.sqrt 3 : ℂ) * (R03 : ℂ) *
        (-2 + 3 * σ.toComplex + 2 * τ.toComplex * (OmegaVal 3 (1 / 4) : ℂ)) := by
  have h := entCoeff_BJetModeOp_zero_succ (n := 1) (by norm_num) (by norm_num) 1 2 τ σ
  rw [show (2 : ℤ) + 1 = 3 by ring] at h
  rw [h, OmegaVal_two_quarter, sqrt_Om3_three_half, RCLike.star_def]
  (conv_lhs => simp [sgnPlus_def, stokesPCoeff_def, stokesACoeff_def]); ring_nf
private theorem ent_B02_1m1 (τ₂ τ₁ : Sign) :
    entCoeff 2 (BJetModeOp 2 0 2 2) 1 (-1) τ₂ τ₁ =
      (1 / 2 : ℂ) * τ₁.cSqrt * star τ₂.cSqrt * (R01 : ℂ) * (Rm1 : ℂ) *
        (-2 - τ₁.toComplex * (Real.sqrt 3 : ℂ) +
          2 * τ₂.toComplex * (OmegaVal 1 (1 / 4) : ℂ)) := by
  have h := entCoeff_BJetModeOp_zero_succ (n := 2) (by norm_num) (by norm_num) 2 (-1) τ₂ τ₁
  rw [show (-1 : ℤ) + 2 = 1 by ring] at h
  rw [h, OmegaVal_neg_one_quarter, sqrt_Om1_Om_m1, RCLike.star_def]
  (conv_lhs => simp [sgnPlus_def, stokesPCoeff_def, stokesACoeff_def]); ring_nf
private theorem ent_B02_20_neg_neg :
    entCoeff 2 (BJetModeOp 2 0 2 2) 2 0 .neg .neg = -(3 : ℂ) * (Real.sqrt 3 : ℂ) / 4 := by
  have h := entCoeff_BJetModeOp_zero_succ (n := 2) (by norm_num) (by norm_num) 2 0 .neg .neg
  rw [zero_add] at h; rw [h, OmegaVal_zero_quarter, OmegaVal_two_quarter, sqrt_three_half_half]
  conv_lhs => simp [sgnPlus_def, stokesPCoeff_def, stokesACoeff_def]
  ring_nf; rw [I_sq]; ring
private theorem ent_B02_31 (τ₂ τ₁ : Sign) :
    entCoeff 2 (BJetModeOp 2 0 2 2) 3 1 τ₂ τ₁ =
      (R03 : ℂ) * (R01 : ℂ) * τ₁.cSqrt * star τ₂.cSqrt *
        (-1 + τ₁.toComplex * (OmegaVal 1 (1 / 4) : ℂ) +
          τ₂.toComplex * (OmegaVal 3 (1 / 4) : ℂ)) := by
  have h := entCoeff_BJetModeOp_zero_succ (n := 2) (by norm_num) (by norm_num) 2 1 τ₂ τ₁
  rw [show (1 : ℤ) + 2 = 3 by ring] at h; rw [h, sqrt_Om3_Om1, RCLike.star_def]
  (conv_lhs => simp [sgnPlus_def, stokesPCoeff_def, stokesACoeff_def]); ring_nf
private theorem ent_B03_30 (τ : Sign) :
    entCoeff 2 (BJetModeOp 2 0 3 3) 3 0 τ .neg =
      (1 / 4 : ℂ) * I * star τ.cSqrt * (R03 : ℂ) *
        (-9 / 2 + 3 * τ.toComplex * (OmegaVal 3 (1 / 4) : ℂ)) := by
  have h := entCoeff_BJetModeOp_zero_succ (n := 3) (by norm_num) (by norm_num) 3 0 τ .neg
  rw [zero_add] at h; rw [h, OmegaVal_zero_quarter, sqrt_Om3_half, RCLike.star_def]
  (conv_lhs => simp [sgnPlus_def, stokesPCoeff_def, stokesACoeff_def]); ring_nf

private theorem ent_B01_12 (τ σ : Sign) : entCoeff 2 (BJetModeOp 2 0 1 (-1)) 1 2 τ σ =
    star (entCoeff 2 (BJetModeOp 2 0 1 1) 2 1 σ τ) :=
  (star_entCoeff_BJetModeOp 2 0 1 1 2 1 σ τ).symm
private theorem ent_B01_01 (τ σ : Sign) : entCoeff 2 (BJetModeOp 2 0 1 (-1)) 0 1 τ σ =
    star (entCoeff 2 (BJetModeOp 2 0 1 1) 1 0 σ τ) :=
  (star_entCoeff_BJetModeOp 2 0 1 1 1 0 σ τ).symm
private theorem ent_B01_0m1 (τ σ : Sign) : entCoeff 2 (BJetModeOp 2 0 1 1) 0 (-1) τ σ =
    star (entCoeff 2 (BJetModeOp 2 0 1 (-1)) (-1) 0 σ τ) := by
  have h := (star_entCoeff_BJetModeOp 2 0 1 (-1) (-1) 0 σ τ).symm; rwa [neg_neg] at h
private theorem ent_B01_23 (τ σ : Sign) : entCoeff 2 (BJetModeOp 2 0 1 (-1)) 2 3 τ σ =
    star (entCoeff 2 (BJetModeOp 2 0 1 1) 3 2 σ τ) :=
  (star_entCoeff_BJetModeOp 2 0 1 1 3 2 σ τ).symm

/-! ### 2. Private two-edge block sums and `Ve` / `VIc` / triple-pole helpers -/

private theorem calP_two_zero_sum (r : ℝ) (κ₁ κ₂ : ℤ) (σ' : Sign) :
    (∑ τs : Fin ([((0, 1), κ₁), ((0, 1), κ₂)].length - 1) → Sign,
      calPJetTerm r [((0, 1), κ₁), ((0, 1), κ₂)] (by simp) 2 .pos τs σ' • fEig 2 σ' (1 / 4)) =
      (∑ τ : Sign, calPJetTerm r [((0, 1), κ₁), ((0, 1), κ₂)] (by simp)
        2 .pos (fun _ ↦ τ) σ') • fEig 2 σ' (1 / 4) := by
  rw [Finset.sum_smul]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) Sign) _ _ fun τs ↦ ?_
  rw [show τs = fun _ ↦ τs 0 from funext fun i ↦ by fin_cases i; rfl]; rfl

private theorem sesqForm_B02_P0_calP_two_zero {r : ℝ} (hr : IsSeparatingRadius 2 r)
    (κ₁ κ₂ : ℤ) (hκ : κ₁ + κ₂ = 0) :
    sesqForm (BJetModeOp 2 0 2 2 (fEig 0 .neg (1 / 4))) (inclYX (P0_Y 2 r (calP 2 r
      [BJetModeOp 2 0 1 κ₁, BJetModeOp 2 0 1 κ₂] (inclYX (fEig 2 .pos (1 / 4)))))) = 0 := by
  have hP := P0_Y_calP_BJetModeOp_fEig hr [((0, 1), κ₁), ((0, 1), κ₂)] (by simp) 2 .pos
  have hsum : (2 : ℤ) + ([((0, 1), κ₁), ((0, 1), κ₂)].map Prod.snd).sum = 2 := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; omega
  rw [hsum] at hP
  simp only [show (2 : ℤ) ≠ 0 by decide, ↓reduceIte, List.map_cons, List.map_nil] at hP
  rw [hP, calP_two_zero_sum, map_smul, sesqForm_smul_right, ← coeffBa_def, coeffBa_eq, mul_zero]

private theorem sesqForm_B02_one_sub_P0_calP_two_zero {r : ℝ} (hr : IsSeparatingRadius 2 r)
    (κ₁ κ₂ : ℤ) (hκ : κ₁ + κ₂ = 0) :
    sesqForm (BJetModeOp 2 0 2 2 (fEig 0 .neg (1 / 4)))
        (inclYX ((1 - P0_Y 2 r) (calP 2 r [BJetModeOp 2 0 1 κ₁, BJetModeOp 2 0 1 κ₂]
          (inclYX (fEig 2 .pos (1 / 4)))))) =
      -star (∑ τ : Sign, calPJetTerm r [((0, 1), κ₁), ((0, 1), κ₂)] (by simp)
          2 .pos (fun _ ↦ τ) .neg) *
        entCoeff 2 (BJetModeOp 2 0 2 2) 2 0 .neg .neg := by
  have hP := one_sub_P0_Y_calP_BJetModeOp_fEig hr [((0, 1), κ₁), ((0, 1), κ₂)]
    (by simp) 2 .pos
  have hsum : (2 : ℤ) + ([((0, 1), κ₁), ((0, 1), κ₂)].map Prod.snd).sum = 2 := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; omega
  rw [hsum] at hP
  simp only [show (2 : ℤ) ≠ 0 by decide, ↓reduceIte, List.map_cons, List.map_nil] at hP
  rw [hP, calP_two_zero_sum, map_neg, map_smul, sesqForm_neg_right, sesqForm_smul_right,
    sesqForm_BJetModeOp_fEig,
    ite_eq_left_iff.mpr fun h ↦ absurd (by ring : (2 : ℤ) = 0 + 2) h, zero_add]; ring

private def twoEdgeBlk (i₁ n₁ : ℕ) (κ₁ : ℤ) (i₂ n₂ : ℕ) (κ₂ : ℤ)
    (j₂ j₁ j₀ : ℤ) (σ' σ : Sign) (k : ℕ) : ℂ :=
  ∑ τ : Sign, τ.toComplex *
    entCoeff 2 (BJetModeOp 2 i₁ n₁ κ₁) j₂ j₁ σ' τ *
    entCoeff 2 (BJetModeOp 2 i₂ n₂ κ₂) j₁ j₀ τ σ *
    (((omegaVal j₁ τ (1 / 4) - 3 / 4 : ℝ) : ℂ))⁻¹ ^ k

private theorem triple_mid_two_sum {r : ℝ} (hr : IsSeparatingRadius 2 r)
    {i₁ n₁ i₂ n₂ i₃ n₃ i₄ n₄ : ℕ} {κ₁ κ₂ κ₃ κ₄ j₁ j₃ : ℤ}
    (hj₁_val : 0 + κ₄ = j₁) (hj₂_val : j₁ + κ₃ = 2) (hj₃_val : 2 + κ₂ = j₃)
    (hj₁ : ∀ τ : Sign, (j₁, τ) ≠ (0, .neg) ∧ (j₁, τ) ≠ (2, .pos))
    (hj₃ : ∀ τ : Sign, (j₃, τ) ≠ (0, .neg) ∧ (j₃, τ) ≠ (2, .pos)) :
    sesqForm (BJetModeOp 2 i₁ n₁ κ₁
        (calP 2 r [BJetModeOp 2 i₂ n₂ κ₂, BJetModeOp 2 i₃ n₃ κ₃, BJetModeOp 2 i₄ n₄ κ₄]
          (inclYX (fEig 0 .neg (1 / 4))))) (inclYX (fEig 2 .pos (1 / 4))) =
      -(twoEdgeBlk i₃ n₃ κ₃ i₄ n₄ κ₄ 2 j₁ 0 .pos .neg 2 *
          twoEdgeBlk i₁ n₁ κ₁ i₂ n₂ κ₂ 2 j₃ 2 .pos .pos 1 +
        twoEdgeBlk i₃ n₃ κ₃ i₄ n₄ κ₄ 2 j₁ 0 .pos .neg 1 *
          twoEdgeBlk i₁ n₁ κ₁ i₂ n₂ κ₂ 2 j₃ 2 .pos .pos 2) -
        (1 / 3 : ℂ) * twoEdgeBlk i₃ n₃ κ₃ i₄ n₄ κ₄ 2 j₁ 0 .neg .neg 1 *
          twoEdgeBlk i₁ n₁ κ₁ i₂ n₂ κ₂ 2 j₃ 2 .pos .neg 1 := by
  rw [sesqForm_BJetModeOp_calP_triple hr, hj₁_val, hj₂_val, hj₃_val]
  have hrP (τ₁ τ₃ : Sign) := generalResidue_four_first_third_pole hr (Or.inl rfl)
    (hj₁ τ₁) (Or.inr rfl) (hj₃ τ₃)
  have hrN (τ₁ τ₃ : Sign) := generalResidue_four_first_pole hr (Or.inl rfl)
    (hj₁ τ₁) (by decide : ((2 : ℤ), Sign.neg) ≠ _ ∧ _) (hj₃ τ₃)
  simp only [sum_sign, hrP, hrN, inv_w2_neg, twoEdgeBlk, pow_one,
    Sign.toComplex_pos, Sign.toComplex_neg]; ring

private theorem triple_mid_zero_sum {r : ℝ} (hr : IsSeparatingRadius 2 r)
    {i₁ n₁ i₂ n₂ i₃ n₃ i₄ n₄ : ℕ} {κ₁ κ₂ κ₃ κ₄ j₁ j₃ : ℤ}
    (hj₁_val : 0 + κ₄ = j₁) (hj₂_val : j₁ + κ₃ = 0) (hj₃_val : 0 + κ₂ = j₃)
    (hj₁ : ∀ τ : Sign, (j₁, τ) ≠ (0, .neg) ∧ (j₁, τ) ≠ (2, .pos))
    (hj₃ : ∀ τ : Sign, (j₃, τ) ≠ (0, .neg) ∧ (j₃, τ) ≠ (2, .pos)) :
    sesqForm (BJetModeOp 2 i₁ n₁ κ₁
        (calP 2 r [BJetModeOp 2 i₂ n₂ κ₂, BJetModeOp 2 i₃ n₃ κ₃, BJetModeOp 2 i₄ n₄ κ₄]
          (inclYX (fEig 0 .neg (1 / 4))))) (inclYX (fEig 2 .pos (1 / 4))) =
      -(twoEdgeBlk i₃ n₃ κ₃ i₄ n₄ κ₄ 0 j₁ 0 .pos .neg 1 *
          twoEdgeBlk i₁ n₁ κ₁ i₂ n₂ κ₂ 2 j₃ 0 .pos .pos 1) +
        (twoEdgeBlk i₃ n₃ κ₃ i₄ n₄ κ₄ 0 j₁ 0 .neg .neg 2 *
          twoEdgeBlk i₁ n₁ κ₁ i₂ n₂ κ₂ 2 j₃ 0 .pos .neg 1 +
        twoEdgeBlk i₃ n₃ κ₃ i₄ n₄ κ₄ 0 j₁ 0 .neg .neg 1 *
          twoEdgeBlk i₁ n₁ κ₁ i₂ n₂ κ₂ 2 j₃ 0 .pos .neg 2) := by
  rw [sesqForm_BJetModeOp_calP_triple hr, hj₁_val, hj₂_val, hj₃_val]
  have hrP (τ₁ τ₃ : Sign) := generalResidue_four_first_pole hr (Or.inl rfl)
    (hj₁ τ₁) (by decide : ((0 : ℤ), Sign.pos) ≠ _ ∧ _) (hj₃ τ₃)
  have hrN (τ₁ τ₃ : Sign) := generalResidue_four_first_third_pole hr (Or.inl rfl)
    (hj₁ τ₁) (Or.inl rfl) (hj₃ τ₃)
  simp only [sum_sign, hrP, hrN, inv_w0_pos, twoEdgeBlk, pow_one,
    Sign.toComplex_pos, Sign.toComplex_neg]; ring

private theorem blk012_neg_one (σ' : Sign) :
    twoEdgeBlk 0 1 1 0 1 1 2 1 0 σ' .neg 1 =
      match σ' with | .pos => 0 | .neg => -(15 : ℂ) * (Real.sqrt 3 : ℂ) / 16 := by
  rw [twoEdgeBlk, sum_sign]; cases σ' <;>
  · simp only [pow_one, ent_B01_21, ent_B01_10, inv_w1, Sign.toComplex_pos, Sign.toComplex_neg,
      Sign.cSqrt_pos, Sign.cSqrt_neg, star_one, RCLike.star_def, conj_I]
    ring_nf; simp only [R01_sq]; ring_nf; simp only [Om1_pow_four, Om1_cube, Om1_sq]
    first | (rw [I_cube]; ring) | (rw [I_pow_four, I_sq]; ring)
private theorem blk012_pos_neg_two :
    twoEdgeBlk 0 1 1 0 1 1 2 1 0 .pos .neg 2 = -(5 : ℂ) * I * (Real.sqrt 3 : ℂ) / 16 := by
  rw [twoEdgeBlk, sum_sign]
  simp only [ent_B01_21, ent_B01_10, inv_w1, Sign.toComplex_pos, Sign.toComplex_neg,
    Sign.cSqrt_pos, Sign.cSqrt_neg, star_one, RCLike.star_def, conj_I]
  ring_nf; simp only [R01_sq]; ring_nf; simp only [Om1_pow_five, Om1_cube, Om1_sq, I_cube]; ring
private theorem blk012_pos_pos_one :
    twoEdgeBlk 0 1 1 0 1 1 2 1 0 .pos .pos 1 = -(5 : ℂ) * (Real.sqrt 3 : ℂ) / 16 := by
  rw [twoEdgeBlk, sum_sign]
  simp only [pow_one, ent_B01_21, ent_B01_10, inv_w1, Sign.toComplex_pos, Sign.toComplex_neg,
    Sign.cSqrt_pos, Sign.cSqrt_neg, star_one, RCLike.star_def, conj_I]
  ring_nf; simp only [R01_sq]; ring_nf; simp only [Om1_pow_four, Om1_sq, I_sq]; ring
private theorem blk212_val (σ : Sign) :
    twoEdgeBlk 0 1 1 0 1 (-1) 2 1 2 .pos σ 1 =
      match σ with | .pos => (-15 / 8 : ℂ) | .neg => (15 : ℂ) * I / 16 := by
  rw [twoEdgeBlk, sum_sign]; cases σ <;>
  · simp only [pow_one, ent_B01_12, ent_B01_21, inv_w1, Sign.toComplex_pos, Sign.toComplex_neg,
      Sign.cSqrt_pos, Sign.cSqrt_neg, star_one, star_mul, RCLike.star_def, conj_I, map_add,
      map_mul, map_div₀, map_neg, map_one, map_ofNat, Complex.conj_ofReal]
    ring_nf; simp only [R01_sq]; ring_nf; simp only [Om1_pow_four, Om1_cube, Om1_sq, sqrt3_sq]
    first | (rw [I_sq]; ring) | (rw [I_cube]; ring)
private theorem blk010_val (σ' : Sign) :
    twoEdgeBlk 0 1 (-1) 0 1 1 0 1 0 σ' .neg 1 =
      match σ' with | .pos => -(5 : ℂ) * I / 16 | .neg => (-5 / 8 : ℂ) := by
  rw [twoEdgeBlk, sum_sign]; cases σ' <;>
  · simp only [pow_one, ent_B01_01, ent_B01_10, inv_w1, Sign.toComplex_pos, Sign.toComplex_neg,
      Sign.cSqrt_pos, Sign.cSqrt_neg, star_one, star_mul, RCLike.star_def, conj_I, map_add,
      map_mul, map_div₀, map_neg, map_one, map_ofNat, Complex.conj_ofReal]
    ring_nf; simp only [R01_sq]; ring_nf; simp only [Om1_pow_four, Om1_cube, Om1_sq]
    first | (rw [I_cube]; ring) | (rw [I_pow_four, I_sq]; ring)
private theorem blk0m10_val (σ' : Sign) :
    twoEdgeBlk 0 1 1 0 1 (-1) 0 (-1) 0 σ' .neg 1 =
      match σ' with | .pos => -(3 : ℂ) * I / 16 | .neg => (-3 / 16 : ℂ) := by
  rw [twoEdgeBlk, sum_sign]; cases σ' <;>
  · simp only [pow_one, ent_B01_0m1, ent_B01_m10, inv_wm1, Sign.toComplex_pos, Sign.toComplex_neg,
      Sign.cSqrt_pos, Sign.cSqrt_neg, star_one, star_mul, RCLike.star_def, conj_I, map_add,
      map_sub, map_mul, map_div₀, map_neg, map_one, map_ofNat, Complex.conj_ofReal]
    ring_nf; simp only [Rm1_sq]; ring_nf; simp only [sqrt3_pow_four, sqrt3_sq]
    first | (rw [I_cube]; ring) | (rw [sqrt3_cube, I_pow_four, I_sq]; ring)
private theorem blk232_val (σ : Sign) :
    twoEdgeBlk 0 1 (-1) 0 1 1 2 3 2 .pos σ 1 =
      match σ with | .pos => (39 / 8 : ℂ) | .neg => -(39 : ℂ) * I / 16 := by
  rw [twoEdgeBlk, sum_sign]; cases σ <;>
  · simp only [pow_one, ent_B01_23, ent_B01_32, inv_w3, Sign.toComplex_pos, Sign.toComplex_neg,
      Sign.cSqrt_pos, Sign.cSqrt_neg, star_one, star_mul, RCLike.star_def, conj_I, map_add,
      map_mul, map_div₀, map_neg, map_one, map_ofNat, Complex.conj_ofReal]
    ring_nf; simp only [R03_sq]; ring_nf; simp only [Om3_pow_four, Om3_cube, Om3_sq, sqrt3_sq]
    first | (rw [I_sq]; ring) | (rw [I_cube]; ring)

/-! ### 3. Public evaluations of Part 2 addends (`Vd` .. `VId`, `L`) and `beta3Part2Sum` -/

/-- Exact value of `Vd` (`PD7.tex` L2462–2463). -/
theorem beta3TermVd_eq {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    beta3TermVd r = (15 : ℂ) * I * (Real.sqrt 3 : ℂ) / 64 := by
  rw [beta3TermVd_def, sesqForm_BJetModeOp_calP_double hr]
  have hres (τ₁ τ₂ : Sign) :
      generalResidue 2 r [(0, .neg), (-1, τ₁), (1, τ₂)] =
        ((-3 + τ₁.toComplex * (Real.sqrt 3 : ℂ)) / 3) *
          -(1 / 2 + τ₂.toComplex * (OmegaVal 1 (1 / 4) : ℂ)) := by
    rw [generalResidue_three_first_pole hr (Or.inl rfl)
      (by cases τ₁ <;> decide) (by cases τ₂ <;> decide), mul_inv, inv_wm1, inv_w1]
  simp only [sum_sign, show (0 : ℤ) + -1 = -1 by ring, show (-1 : ℤ) + 2 = 1 by ring,
    hres, ent_B01_21, ent_B02_1m1, ent_B01_m10, Sign.toComplex_pos, Sign.toComplex_neg,
    Sign.cSqrt_pos, Sign.cSqrt_neg, star_one, RCLike.star_def, conj_I, map_one]
  ring_nf; simp only [R01_sq, Rm1_sq]; ring_nf
  simp only [Om1_pow_four, Om1_sq, sqrt3_pow_five, sqrt3_pow_four, sqrt3_cube, sqrt3_sq,
    I_pow_five, I_cube]; ring

/-- Exact value of `Ve` (`PD7.tex` L2464). -/
theorem beta3TermVe_eq {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    beta3TermVe r = (15 : ℂ) * I * (Real.sqrt 3 : ℂ) / 64 := by
  rw [beta3TermVe_def, sesqForm_B02_one_sub_P0_calP_two_zero hr 1 (-1) (by decide),
    ent_B02_20_neg_neg]
  have hres (τ : Sign) :
      generalResidue 2 r [(2, .pos), (1, τ), (2, .neg)] =
        -(1 / 2 + τ.toComplex * (OmegaVal 1 (1 / 4) : ℂ)) * (1 / 3) := by
    rw [generalResidue_three_first_pole hr (Or.inr rfl)
      (by cases τ <;> decide) (by decide : ((2 : ℤ), Sign.neg) ≠ _ ∧ _),
      mul_inv, inv_w1, inv_w2_neg]
  simp only [sum_sign, calPJetTerm_double, show (2 : ℤ) + -1 = 1 by ring,
    show (1 : ℤ) + 1 = 2 by ring, hres, ent_B01_12, ent_B01_21, Sign.toComplex_pos,
    Sign.toComplex_neg, Sign.cSqrt_pos, Sign.cSqrt_neg, star_one, star_add, star_mul, star_neg,
    star_div₀, RCLike.star_def, conj_I, map_neg, map_one, map_ofNat, Complex.conj_ofReal]
  ring_nf; simp only [R01_sq]; ring_nf
  simp only [Om1_pow_four, Om1_sq, sqrt3_cube, I_cube]; ring

/-- Exact value of `\widehat{Ve}` (`PD7.tex` L2465). -/
theorem beta3TermVeHat_val {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    beta3TermVeHat r = (15 : ℂ) * I * (Real.sqrt 3 : ℂ) / 64 := by
  rw [beta3TermVeHat_eq hr, sesqForm_B02_P0_calP_two_zero hr 1 (-1) (by decide), add_zero,
    beta3TermVe_eq hr]

/-- Exact value of `Vf` (`PD7.tex` L2466–2470). -/
theorem beta3TermVf_eq {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    beta3TermVf r = -(75 : ℂ) * I * (Real.sqrt 3 : ℂ) / 256 := by
  rw [beta3TermVf_def, triple_mid_two_sum hr (j₁ := 1) (j₃ := 1) (by ring) (by ring) (by ring)
    (fun τ ↦ by cases τ <;> decide) (fun τ ↦ by cases τ <;> decide),
    blk012_neg_one .pos, blk012_pos_neg_two, blk012_neg_one .neg, blk212_val .pos,
    blk212_val .neg]; dsimp only; ring

/-- Exact value of `Vg` (`PD7.tex` L2472–2476). -/
theorem beta3TermVg_eq {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    beta3TermVg r = (25 : ℂ) * I * (Real.sqrt 3 : ℂ) / 256 := by
  rw [beta3TermVg_def, triple_mid_zero_sum hr (j₁ := 1) (j₃ := 1) (by ring) (by ring) (by ring)
    (fun τ ↦ by cases τ <;> decide) (fun τ ↦ by cases τ <;> decide),
    blk010_val .pos, blk012_pos_pos_one, blk012_neg_one .pos, blk010_val .neg,
    blk012_pos_neg_two]; dsimp only; ring

/-- Exact value of `Vh` (`PD7.tex` L2477–2482). -/
theorem beta3TermVh_eq {r : ℝ} (hr : IsSeparatingRadius 2 r) : beta3TermVh r = 0 := by
  rw [beta3TermVh_def, triple_mid_zero_sum hr (j₁ := -1) (j₃ := 1) (by ring) (by ring) (by ring)
    (fun τ ↦ by cases τ <;> decide) (fun τ ↦ by cases τ <;> decide),
    blk0m10_val .pos, blk012_pos_pos_one, blk012_neg_one .pos, blk0m10_val .neg,
    blk012_pos_neg_two]; dsimp only; ring

/-- Exact value of `VIa` (`PD7.tex` L2484). -/
theorem beta3TermVIa_eq {r : ℝ} (hr : IsSeparatingRadius 2 r) : beta3TermVIa r = 0 := by
  rw [beta3TermVIa_def, sesqForm_BJetModeOp_calP_single hr]
  simp only [zero_add,
    generalResidue_two_left hr (Or.inl rfl) (by decide : ((3 : ℤ), Sign.pos) ≠ _ ∧ _),
    generalResidue_two_left hr (Or.inl rfl) (by decide : ((3 : ℤ), Sign.neg) ≠ _ ∧ _),
    ent_B01_23, ent_B01_32, ent_B03_30, inv_w3, Sign.toComplex_pos, Sign.toComplex_neg,
    Sign.cSqrt_pos, Sign.cSqrt_neg, star_one, star_mul, RCLike.star_def, conj_I, map_add,
    map_mul, map_div₀, map_neg, map_one, map_ofNat, Complex.conj_ofReal]
  ring_nf; simp only [R03_sq]; ring_nf; simp only [Om3_pow_four, Om3_cube, Om3_sq, I_cube]; ring

/-- Exact value of `VIb` (`PD7.tex` L2485–2486). -/
theorem beta3TermVIb_eq {r : ℝ} (hr : IsSeparatingRadius 2 r) : beta3TermVIb r = 0 := by
  rw [beta3TermVIb_def, sesqForm_BJetModeOp_calP_double hr]
  have hres (τ₁ τ₂ : Sign) :
      generalResidue 2 r [(0, .neg), (1, τ₁), (3, τ₂)] =
        -(1 / 2 + τ₁.toComplex * (OmegaVal 1 (1 / 4) : ℂ)) *
          ((5 / 2 + τ₂.toComplex * (OmegaVal 3 (1 / 4) : ℂ)) / 3) := by
    rw [generalResidue_three_first_pole hr (Or.inl rfl)
      (by cases τ₁ <;> decide) (by cases τ₂ <;> decide), mul_inv, inv_w1, inv_w3]
  simp only [sum_sign, show (0 : ℤ) + 1 = 1 by ring, show (1 : ℤ) + 2 = 3 by ring,
    hres, ent_B01_23, ent_B01_32, ent_B02_31, ent_B01_10, Sign.toComplex_pos, Sign.toComplex_neg,
    Sign.cSqrt_pos, Sign.cSqrt_neg, star_one, star_mul, RCLike.star_def, conj_I, map_add,
    map_mul, map_div₀, map_neg, map_one, map_ofNat, Complex.conj_ofReal]
  ring_nf; simp only [R01_sq, R03_sq]; ring_nf
  simp only [Om1_pow_four, Om1_cube, Om1_sq, Om3_pow_four, Om3_cube, Om3_sq,
    I_pow_five, I_cube]; ring

/-- Exact value of `VIc` (`PD7.tex` L2488). -/
theorem beta3TermVIc_eq {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    beta3TermVIc r = -(39 : ℂ) * I * (Real.sqrt 3 : ℂ) / 64 := by
  rw [beta3TermVIc_def, sesqForm_B02_one_sub_P0_calP_two_zero hr (-1) 1 (by decide),
    ent_B02_20_neg_neg]
  have hres (τ : Sign) :
      generalResidue 2 r [(2, .pos), (3, τ), (2, .neg)] =
        ((5 / 2 + τ.toComplex * (OmegaVal 3 (1 / 4) : ℂ)) / 3) * (1 / 3) := by
    rw [generalResidue_three_first_pole hr (Or.inr rfl)
      (by cases τ <;> decide) (by decide : ((2 : ℤ), Sign.neg) ≠ _ ∧ _),
      mul_inv, inv_w3, inv_w2_neg]
  simp only [sum_sign, calPJetTerm_double, show (2 : ℤ) + 1 = 3 by ring,
    show (3 : ℤ) + -1 = 2 by ring, hres, ent_B01_23, ent_B01_32, Sign.toComplex_pos,
    Sign.toComplex_neg, Sign.cSqrt_pos, Sign.cSqrt_neg, star_one, star_add, star_mul, star_neg,
    star_div₀, RCLike.star_def, conj_I, map_neg, map_one, map_ofNat, Complex.conj_ofReal]
  ring_nf; simp only [R03_sq]; ring_nf
  simp only [Om3_pow_four, Om3_sq, sqrt3_cube, I_cube]; ring

/-- Exact value of `\widehat{VIc}` (`PD7.tex` L2489). -/
theorem beta3TermVIcHat_val {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    beta3TermVIcHat r = -(39 : ℂ) * I * (Real.sqrt 3 : ℂ) / 64 := by
  rw [beta3TermVIcHat_eq hr, sesqForm_B02_P0_calP_two_zero hr (-1) 1 (by decide), add_zero,
    beta3TermVIc_eq hr]

/-- Exact value of `VId` (`PD7.tex` L2490–2495). -/
theorem beta3TermVId_eq {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    beta3TermVId r = (195 : ℂ) * I * (Real.sqrt 3 : ℂ) / 256 := by
  rw [beta3TermVId_def, triple_mid_two_sum hr (j₁ := 1) (j₃ := 3) (by ring) (by ring) (by ring)
    (fun τ ↦ by cases τ <;> decide) (fun τ ↦ by cases τ <;> decide),
    blk012_neg_one .pos, blk012_pos_neg_two, blk012_neg_one .neg, blk232_val .pos,
    blk232_val .neg]; dsimp only; ring

/-- Exact value of `\mathbf{L}` (`Lfinaleecco`, `PD7.tex` L2541). -/
theorem beta3TermL_val {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    beta3TermL r = -(305 : ℂ) * I * (Real.sqrt 3 : ℂ) / 512 := by
  rw [beta3TermL_eq hr, beta3Zeta1_eq hr, beta3Zeta2_eq hr, beta3Zeta3_eq hr, beta3Zeta4_eq hr,
    coeffAb_eq hr, coeffAc_eq hr, coeffBb_eq hr, coeffCb_eq hr, coeffCc_eq hr]
  simp only [star_div₀, star_mul, RCLike.star_def, conj_I, Complex.conj_ofReal, map_ofNat]; ring

/-- Exact closed-form sum of the Part 2 quartic `β₃` addends (`Vd` through `L`). -/
theorem beta3Part2Sum_eq {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    beta3Part2Sum r = -(87 : ℂ) * I * (Real.sqrt 3 : ℂ) / 512 := by
  rw [beta3Part2Sum_def, beta3TermVd_eq hr, beta3TermVe_eq hr, beta3TermVeHat_val hr,
    beta3TermVf_eq hr, beta3TermVg_eq hr, beta3TermVh_eq hr, beta3TermVIa_eq hr,
    beta3TermVIb_eq hr, beta3TermVIc_eq hr, beta3TermVIcHat_val hr, beta3TermVId_eq hr,
    beta3TermL_val hr]; ring

end Papers.arxiv_2401_14689

end
