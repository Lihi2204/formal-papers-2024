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
public import Papers.arxiv_2401_14689.EntanglementFormulas
public import Papers.arxiv_2401_14689.AnalyticBigOExt
public import Papers.arxiv_2401_14689.CubicBeta2Aux

import Papers.arxiv_2401_14689.EntanglementEvaluation
import Papers.arxiv_2401_14689.OperatorJets
import Papers.arxiv_2401_14689.ProjectorJets
import Papers.arxiv_2401_14689.QuadraticCoeffsAux

/-!
# Cubic Matrix-Entry Coefficient `β₂` at `p = 2` (`lem:beta2`)

Section 4 of Berti–Maspero–Ventura (`arXiv:2401.14689`, `PD7.tex` L2082–2196):
exact evaluation of all ten named cubic addends `Θ, I, II, IIIa, IIIb, IIIc, IIId, IVa, IVb, IVc`
in the `(0, -) ↔ (2, +)` off-diagonal entry of `kBJetOp 2 r 1 2`, yielding `β₂ = -1 / (2 √3)`.

## Source notes

* `PD7.tex` L2189 prints `\ent{1}{+1}{2}{1}{-}{-}` in the first term of `IVb`; mathematically the
  expansion from `kBJetOp 2 r 1 2` (`IVb` in L2116) uses `\mathcal{B}_{0,1}^{[+1]}`
  (`i = 0, n = 1`), which evaluates to `-5 i / (16 √3)` as stated in L2190.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_14689

open Complex Filter TauCeti
open scoped Topology ComplexConjugate

/-- Cubic `δ ε²`-coefficient `β₂ = -1 / (2 √3)` (`lem:beta2`, `PD7.tex` L2196). -/
def beta2Val : ℝ := -1 / (2 * Real.sqrt 3)

theorem beta2Val_def : beta2Val = -1 / (2 * Real.sqrt 3) := by rfl

/-! ### 1. Algebraic helpers and `p = 2` entanglement coefficient specializations -/

private def R01 : ℝ := Real.sqrt (OmegaVal 1 (1 / 4) / 2)

private theorem R01_pos : 0 < R01 :=
  Real.sqrt_pos.2 (div_pos OmegaVal_one_quarter_pos two_pos)

private theorem R01_ne : (R01 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 R01_pos.ne'

private theorem R01_sq : (R01 : ℂ) ^ 2 = (OmegaVal 1 (1 / 4) : ℂ) / 2 := by
  rw [← Complex.ofReal_pow, R01, Real.sq_sqrt (div_pos OmegaVal_one_quarter_pos two_pos).le]
  push_cast; rfl

private theorem sqrt3_sq : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

private theorem sqrt3_ne : (Real.sqrt 3 : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by norm_num)).ne'

private theorem Om1_sq : (OmegaVal 1 (1 / 4) : ℂ) ^ 2 = 5 / 4 := by
  rw [← Complex.ofReal_pow, OmegaVal_one_quarter_sq]; push_cast; rfl

private theorem Om1_ne : (OmegaVal 1 (1 / 4) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.2 OmegaVal_one_quarter_pos.ne'

private theorem sqrt_Om1_half :
    (Real.sqrt (OmegaVal 1 (1 / 4) * (1 / 2)) : ℂ) = (R01 : ℂ) := by
  congr 1; rw [R01]; ring_nf

private theorem sqrt_half_Om1 :
    (Real.sqrt ((1 / 2) * OmegaVal 1 (1 / 4)) : ℂ) = (R01 : ℂ) := by
  congr 1; rw [R01]; ring_nf

private theorem sqrt_three_half_Om1 :
    (Real.sqrt ((3 / 2) * OmegaVal 1 (1 / 4)) : ℂ) = (Real.sqrt 3 : ℂ) * (R01 : ℂ) := by
  rw [← Complex.ofReal_mul]; congr 1
  rw [R01, ← Real.sqrt_mul (by norm_num)]; congr 1; ring

private theorem sqrt_Om1_three_half :
    (Real.sqrt (OmegaVal 1 (1 / 4) * (3 / 2)) : ℂ) = (Real.sqrt 3 : ℂ) * (R01 : ℂ) := by
  rw [mul_comm]; exact sqrt_three_half_Om1

private theorem sqrt_half_three_half :
    (Real.sqrt ((1 / 2 : ℝ) * (3 / 2)) : ℂ) = (Real.sqrt 3 : ℂ) / 2 := by
  rw [show (1 / 2 : ℝ) * (3 / 2) = 3 / (2 : ℝ) ^ 2 by norm_num,
    Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
  push_cast; rfl

private theorem sqrt_three_half_half :
    (Real.sqrt ((3 / 2 : ℝ) * (1 / 2)) : ℂ) = (Real.sqrt 3 : ℂ) / 2 := by
  rw [mul_comm]; exact sqrt_half_three_half

private theorem inv_w0_pos : (((omegaVal 0 .pos (1 / 4) - 3 / 4 : ℝ) : ℂ))⁻¹ = -1 := by
  rw [omegaVal_zero_pos_quarter]; norm_num

private theorem inv_w2_neg : (((omegaVal 2 .neg (1 / 4) - 3 / 4 : ℝ) : ℂ))⁻¹ = 1 / 3 := by
  rw [omegaVal_two_neg_quarter]; norm_num

private theorem inv_w1 (τ : Sign) :
    (((omegaVal 1 τ (1 / 4) - 3 / 4 : ℝ) : ℂ))⁻¹ =
      -(1 / 2 + τ.toComplex * (OmegaVal 1 (1 / 4) : ℂ)) := by
  rw [omegaVal_one_sub_three_fourths]
  apply inv_eq_of_mul_eq_one_right
  cases τ
  · simp only [Sign.toComplex_pos, Sign.toReal_pos]; push_cast; linear_combination Om1_sq
  · simp only [Sign.toComplex_neg, Sign.toReal_neg]; push_cast; linear_combination Om1_sq

private theorem ent_B10_00_pos_neg :
    entCoeff 2 (BJetModeOp 2 1 0 0) 0 0 .pos .neg = -I := by
  rw [entCoeff_BJetModeOp_one_zero, OmegaVal_zero_quarter]
  have hs : sgnPlus 0 = 1 := by simp [sgnPlus_def]
  rw [hs]; simp

private theorem ent_B10_00_neg_neg :
    entCoeff 2 (BJetModeOp 2 1 0 0) 0 0 .neg .neg = 2 := by
  rw [entCoeff_BJetModeOp_one_zero, OmegaVal_zero_quarter]
  have hs : sgnPlus 0 = 1 := by simp [sgnPlus_def]
  rw [hs]; simp; norm_num

private theorem ent_B10_22_pos_neg :
    entCoeff 2 (BJetModeOp 2 1 0 0) 2 2 .pos .neg = -I / 3 := by
  rw [entCoeff_BJetModeOp_one_zero, OmegaVal_two_quarter]
  have hs : sgnPlus 2 = 1 := by simp [sgnPlus_def]
  rw [hs]; simp; ring

private theorem ent_B10_22_pos_pos :
    entCoeff 2 (BJetModeOp 2 1 0 0) 2 2 .pos .pos = -2 / 3 := by
  rw [entCoeff_BJetModeOp_one_zero, OmegaVal_two_quarter]
  have hs : sgnPlus 2 = 1 := by simp [sgnPlus_def]
  rw [hs]; simp; norm_num

private theorem ent_B10_11 (τ₂ τ₁ : Sign) :
    entCoeff 2 (BJetModeOp 2 1 0 0) 1 1 τ₂ τ₁ =
      (τ₁.cSqrt * star τ₂.cSqrt / (2 * (OmegaVal 1 (1 / 4) : ℂ))) *
        (τ₁.toComplex * τ₂.toComplex -
          (τ₁.toComplex + τ₂.toComplex) * (OmegaVal 1 (1 / 4) : ℂ)) := by
  rw [entCoeff_BJetModeOp_one_zero]
  have hs : sgnPlus 1 = 1 := by simp [sgnPlus_def]
  rw [hs]; simp

private theorem ent_B01_10 (τ σ : Sign) :
    entCoeff 2 (BJetModeOp 2 0 1 1) 1 0 τ σ =
      (1 / 2 : ℂ) * σ.cSqrt * star τ.cSqrt * (R01 : ℂ) *
        (-1 + σ.toComplex * (1 / 2) + τ.toComplex * (OmegaVal 1 (1 / 4) : ℂ)) := by
  have h := entCoeff_BJetModeOp_zero_succ (n := 1) (by norm_num) (by norm_num) 1 0 τ σ
  rw [zero_add] at h
  rw [h]
  have hs0 : sgnPlus 0 = 1 := by simp [sgnPlus_def]
  have hs1 : sgnPlus 1 = 1 := by simp [sgnPlus_def]
  have hP : stokesPCoeff 1 1 = -2 := by simp [stokesPCoeff_def]
  have hA : stokesACoeff 1 1 = -2 := by simp [stokesACoeff_def]
  rw [OmegaVal_zero_quarter, sqrt_Om1_half, hs0, hs1, hP, hA]
  push_cast; ring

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
  rw [show (1 : ℤ) + 1 = 2 by ring, OmegaVal_two_quarter, sqrt_three_half_Om1, hs1, hs2, hP, hA]
  push_cast; ring

private theorem ent_B02_20 (σ' σ : Sign) :
    entCoeff 2 (BJetModeOp 2 0 2 2) 2 0 σ' σ =
      (1 / 4 : ℂ) * σ.cSqrt * star σ'.cSqrt * ((Real.sqrt 3 : ℂ) / 2) *
        (-2 + σ.toComplex + 3 * σ'.toComplex) := by
  have h := entCoeff_BJetModeOp_zero_succ (n := 2) (by norm_num) (by norm_num) 2 0 σ' σ
  rw [zero_add] at h
  rw [h]
  have hs0 : sgnPlus 0 = 1 := by simp [sgnPlus_def]
  have hs2 : sgnPlus 2 = 1 := by simp [sgnPlus_def]
  have hP : stokesPCoeff 2 2 = -2 := by simp [stokesPCoeff_def]
  have hA : stokesACoeff 2 2 = -2 := by simp [stokesACoeff_def]
  rw [OmegaVal_zero_quarter, OmegaVal_two_quarter, sqrt_three_half_half, hs0, hs2, hP, hA]
  push_cast; ring

private theorem ent_B11_10 (τ σ : Sign) :
    entCoeff 2 (BJetModeOp 2 1 1 1) 1 0 τ σ =
      (1 / 2 : ℂ) * σ.cSqrt * star τ.cSqrt / (R01 : ℂ) *
        (σ.toComplex * (OmegaVal 1 (1 / 4) : ℂ) + τ.toComplex * (1 / 2)) := by
  have h := entCoeff_BJetModeOp_one_succ (n := 1) (by norm_num) (by norm_num) 1 0 τ σ
  rw [zero_add] at h
  rw [h]
  have hP : stokesPCoeff 1 1 = -2 := by simp [stokesPCoeff_def]
  rw [OmegaVal_zero_quarter, sqrt_half_Om1, hP]
  push_cast; ring

private theorem ent_B11_21 (σ' τ : Sign) :
    entCoeff 2 (BJetModeOp 2 1 1 1) 2 1 σ' τ =
      (1 / 2 : ℂ) * τ.cSqrt * star σ'.cSqrt / ((Real.sqrt 3 : ℂ) * (R01 : ℂ)) *
        (τ.toComplex * (3 / 2) + σ'.toComplex * (OmegaVal 1 (1 / 4) : ℂ)) := by
  rw [show (2 : ℤ) = 1 + 1 by ring,
    entCoeff_BJetModeOp_one_succ (n := 1) (by norm_num) (by norm_num)]
  have hP : stokesPCoeff 1 1 = -2 := by simp [stokesPCoeff_def]
  rw [show (1 : ℤ) + 1 = 2 by ring, OmegaVal_two_quarter, sqrt_Om1_three_half, hP]
  push_cast; ring

private theorem ent_B12_20_pos_neg :
    entCoeff 2 (BJetModeOp 2 1 2 2) 2 0 .pos .neg = -I / (Real.sqrt 3 : ℂ) := by
  have h := entCoeff_BJetModeOp_one_succ (n := 2) (by norm_num) (by norm_num) 2 0 .pos .neg
  rw [zero_add] at h
  rw [h]
  have hP : stokesPCoeff 2 2 = -2 := by simp [stokesPCoeff_def]
  rw [OmegaVal_zero_quarter, OmegaVal_two_quarter, sqrt_half_three_half, hP]
  simp; ring

private theorem I_cube : (I : ℂ) ^ 3 = -I := by
  rw [pow_succ, I_sq]; ring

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

/-! ### 2. Exact evaluations of the ten named `β₂` addends (`PD7.tex` L2165–2195) -/

theorem beta2TermTheta_val : beta2TermTheta = -I / (Real.sqrt 3 : ℂ) := by
  rw [beta2TermTheta_def, sesqForm_BJetModeOp_fEig,
    ite_eq_left_iff.mpr fun h ↦ absurd (by ring : (2 : ℤ) = 0 + 2) h, zero_add,
    ent_B12_20_pos_neg]

theorem beta2TermI_val {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    beta2TermI r = I / (4 * (Real.sqrt 3 : ℂ)) := by
  rw [beta2TermI_def, sesqForm_BJetModeOp_calP_single hr]
  simp only [show (0 : ℤ) + 1 = 1 by ring,
    generalResidue_two_left hr (Or.inl rfl) (by decide : ((1 : ℤ), Sign.pos) ≠ _ ∧ _),
    generalResidue_two_left hr (Or.inl rfl) (by decide : ((1 : ℤ), Sign.neg) ≠ _ ∧ _),
    ent_B11_21, ent_B01_10, inv_w1]
  simp; field_simp [R01_ne, sqrt3_ne]; ring_nf
  simp only [I_sq, Om1_sq]; ring_nf
  simp only [mul_inv_cancel₀ R01_ne]; ring

theorem beta2TermII_val {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    beta2TermII r = I * (Real.sqrt 3 : ℂ) / 4 := by
  rw [beta2TermII_def, sesqForm_BJetModeOp_calP_single hr]
  simp only [add_zero,
    generalResidue_two_left hr (Or.inl rfl) (by decide : ((0 : ℤ), Sign.pos) ≠ _ ∧ _),
    generalResidue_two_both_pole hr (Or.inl rfl) (Or.inl rfl), mul_zero, sub_zero,
    ent_B02_20, ent_B10_00_pos_neg, inv_w0_pos]
  simp; ring

theorem beta2TermIIIa_val {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    beta2TermIIIa r = I * (Real.sqrt 3 : ℂ) / 4 := by
  rw [beta2TermIIIa_def, sesqForm_BJetModeOp_calP_single hr]
  simp only [show (0 : ℤ) + 1 = 1 by ring,
    generalResidue_two_left hr (Or.inl rfl) (by decide : ((1 : ℤ), Sign.pos) ≠ _ ∧ _),
    generalResidue_two_left hr (Or.inl rfl) (by decide : ((1 : ℤ), Sign.neg) ≠ _ ∧ _),
    ent_B01_21, ent_B11_10, inv_w1]
  simp; field_simp [R01_ne]; ring_nf
  simp only [I_sq, Om1_sq]; ring_nf
  simp only [mul_inv_cancel₀ R01_ne]; ring

theorem beta2TermIIIb_val {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    beta2TermIIIb r = I * (Real.sqrt 3 : ℂ) / 2 := by
  rw [beta2TermIIIb_def, sesqForm_BJetModeOp_calP_double hr]
  have hres (τ₁ τ₂ : Sign) :
      generalResidue 2 r [(0, .neg), (1, τ₁), (1, τ₂)] =
        -(1 / 2 + τ₁.toComplex * (OmegaVal 1 (1 / 4) : ℂ)) *
          -(1 / 2 + τ₂.toComplex * (OmegaVal 1 (1 / 4) : ℂ)) := by
    rw [generalResidue_three_first_pole hr (Or.inl rfl)
      (by cases τ₁ <;> decide) (by cases τ₂ <;> decide), mul_inv, inv_w1, inv_w1]
  simp only [show (0 : ℤ) + 1 = 1 by ring, add_zero]
  simp only [hres, sum_sign, ent_B01_21, ent_B10_11, ent_B01_10]
  simp; field_simp [R01_ne, Om1_ne]
  have hR2 : (R01 : ℂ) ^ 2 = (OmegaVal 1 (1 / 4) : ℂ) / 2 := R01_sq
  have hpow3 : (OmegaVal 1 (1 / 4) : ℂ) ^ 3 = 5 / 4 * (OmegaVal 1 (1 / 4) : ℂ) := by
    rw [show (OmegaVal 1 (1 / 4) : ℂ) ^ 3 = (OmegaVal 1 (1 / 4) : ℂ) ^ 2 * _ by ring, Om1_sq]
  have hpow4 : (OmegaVal 1 (1 / 4) : ℂ) ^ 4 = 25 / 16 := by
    rw [show (OmegaVal 1 (1 / 4) : ℂ) ^ 4 = ((OmegaVal 1 (1 / 4) : ℂ) ^ 2) ^ 2 by ring, Om1_sq]
    norm_num
  ring_nf
  simp only [I_sq, hR2, hpow4, hpow3, Om1_sq]; ring_nf
  simp only [mul_inv_cancel₀ Om1_ne]; ring

theorem beta2TermIIIc_val {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    beta2TermIIIc r = -(5 : ℂ) * I * (Real.sqrt 3 : ℂ) / 16 := by
  have hP := one_sub_P0_Y_calP_BJetModeOp_fEig hr [((0, 1), -1), ((0, 1), -1)]
    (List.cons_ne_nil _ _) 2 .pos
  rw [show (2 : ℤ) + ([((0, 1), -1), ((0, 1), -1)].map Prod.snd).sum = 0 by decide] at hP
  simp only [↓reduceIte, List.map_cons, List.map_nil] at hP
  rw [beta2TermIIIc_def, hP, sum_calPJetTerm_two]
  simp only [map_add, map_smul, sesqForm_add_right, sesqForm_smul_right]
  have h10 : sesqForm (BJetModeOp 2 1 0 0 (fEig 0 .neg (1 / 4)))
      (inclYX (fEig 0 .pos (1 / 4))) = -I := by
    rw [sesqForm_BJetModeOp_fEig,
      ite_eq_left_iff.mpr fun h ↦ absurd (by ring : (0 : ℤ) = 0 + 0) h,
      add_zero, ent_B10_00_pos_neg]
  have hres (τ : Sign) :
      generalResidue 2 r [(2, .pos), (1, τ), (0, .pos)] =
        1 / 2 + τ.toComplex * (OmegaVal 1 (1 / 4) : ℂ) := by
    have hp : ([(2, .pos), (1, τ), (0, .pos)] : List (ℤ × Sign)).Perm
        [(2, .pos), (0, .pos), (1, τ)] := List.Perm.cons _ (List.Perm.swap _ _ _)
    rw [generalResidue_perm 2 r hp, generalResidue_three_first_pole hr (Or.inr rfl)
        (by decide : ((0 : ℤ), Sign.pos) ≠ _ ∧ _) (by cases τ <;> decide),
      mul_inv, inv_w0_pos, inv_w1]; ring
  simp only [calPJetTerm_double, h10, show (2 : ℤ) + -1 = 1 by ring,
    show (1 : ℤ) + -1 = 0 by ring, star_mul, star_entCoeff_BJetModeOp, neg_neg]
  simp only [hres, ent_B01_21, ent_B01_10, Sign.toComplex_pos, Sign.toComplex_neg,
    Sign.cSqrt_pos, Sign.cSqrt_neg, star_one, star_neg, RCLike.star_def, conj_I,
    map_add, map_mul, map_neg, map_div₀, map_one, map_ofNat, Complex.conj_ofReal]
  have hpow4 : (OmegaVal 1 (1 / 4) : ℂ) ^ 4 = 25 / 16 := by
    rw [show (OmegaVal 1 (1 / 4) : ℂ) ^ 4 = ((OmegaVal 1 (1 / 4) : ℂ) ^ 2) ^ 2 by ring, Om1_sq]
    norm_num
  have hR2 : (R01 : ℂ) ^ 2 = (OmegaVal 1 (1 / 4) : ℂ) / 2 := R01_sq
  ring_nf; simp only [hR2]; ring_nf; simp only [hpow4, Om1_sq, I_cube]; ring

theorem beta2TermIIId_val {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    beta2TermIIId r = -(15 : ℂ) * I * (Real.sqrt 3 : ℂ) / 16 := by
  rw [beta2TermIIId_def, sesqForm_BJetModeOp_calP_double hr]
  have hresP (τ₂ : Sign) :
      generalResidue 2 r [(0, .neg), (0, .pos), (1, τ₂)] =
        1 / 2 + τ₂.toComplex * (OmegaVal 1 (1 / 4) : ℂ) := by
    rw [generalResidue_three_first_pole hr (Or.inl rfl)
      (by decide : ((0 : ℤ), Sign.pos) ≠ _ ∧ _) (by cases τ₂ <;> decide),
      mul_inv, inv_w0_pos, inv_w1]; ring
  have hresN (τ₂ : Sign) :
      generalResidue 2 r [(0, .neg), (0, .neg), (1, τ₂)] =
        -((1 / 2 + τ₂.toComplex * (OmegaVal 1 (1 / 4) : ℂ)) ^ 2) := by
    have hp : ([(0, .neg), (0, .neg), (1, τ₂)] : List (ℤ × Sign)).Perm
        [(0, .neg), (1, τ₂), (0, .neg)] := List.Perm.cons _ (List.Perm.swap _ _ _)
    rw [generalResidue_perm 2 r hp,
      generalResidue_three_first_third_pole hr (Or.inl rfl) (by cases τ₂ <;> decide)
        (Or.inl rfl), inv_w1, neg_sq]
  simp only [sum_sign, add_zero, zero_add]
  simp only [hresP, hresN, ent_B01_21, ent_B01_10, ent_B10_00_pos_neg, ent_B10_00_neg_neg,
    Sign.toComplex_pos, Sign.toComplex_neg, Sign.cSqrt_pos, Sign.cSqrt_neg,
    star_one, RCLike.star_def, conj_I]
  have hpow3 : (OmegaVal 1 (1 / 4) : ℂ) ^ 3 = 5 / 4 * (OmegaVal 1 (1 / 4) : ℂ) := by
    rw [show (OmegaVal 1 (1 / 4) : ℂ) ^ 3 = (OmegaVal 1 (1 / 4) : ℂ) ^ 2 * _ by ring, Om1_sq]
  have hpow4 : (OmegaVal 1 (1 / 4) : ℂ) ^ 4 = 25 / 16 := by
    rw [show (OmegaVal 1 (1 / 4) : ℂ) ^ 4 = ((OmegaVal 1 (1 / 4) : ℂ) ^ 2) ^ 2 by ring, Om1_sq]
    norm_num
  have hR2 : (R01 : ℂ) ^ 2 = (OmegaVal 1 (1 / 4) : ℂ) / 2 := R01_sq
  ring_nf; simp only [hR2]; ring_nf; simp only [I_cube, hpow4, hpow3, Om1_sq]; ring

theorem beta2TermIVa_val {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    beta2TermIVa r = -I / (4 * (Real.sqrt 3 : ℂ)) := by
  have hP := one_sub_P0_Y_calP_BJetModeOp_fEig hr [((0, 2), 2)] (List.cons_ne_nil _ _) 0 .neg
  rw [show (0 : ℤ) + ([((0, 2), 2)].map Prod.snd).sum = 2 by decide] at hP
  simp only [show (2 : ℤ) ≠ 0 by decide, ↓reduceIte, List.map_cons, List.map_nil] at hP
  rw [beta2TermIVa_def, hP, sum_calPJetTerm_one]
  simp only [map_neg, map_smul, sesqForm_neg_left, sesqForm_smul_left, calPJetTerm_single,
    zero_add, sesqForm_BJetModeOp_fEig, add_zero,
    generalResidue_two_left hr (Or.inl rfl) (by decide : ((2 : ℤ), Sign.neg) ≠ _ ∧ _),
    ent_B02_20, ent_B10_22_pos_neg, inv_w2_neg]
  simp; field_simp [sqrt3_ne]; ring_nf; rw [sqrt3_sq, I_sq]; ring

theorem beta2TermIVb_val {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    beta2TermIVb r = -(5 : ℂ) * I / (16 * (Real.sqrt 3 : ℂ)) := by
  have hP := one_sub_P0_Y_calP_BJetModeOp_fEig hr [((0, 1), 1), ((0, 1), 1)]
    (List.cons_ne_nil _ _) 0 .neg
  rw [show (0 : ℤ) + ([((0, 1), 1), ((0, 1), 1)].map Prod.snd).sum = 2 by decide] at hP
  simp only [show (2 : ℤ) ≠ 0 by decide, ↓reduceIte, List.map_cons, List.map_nil] at hP
  rw [beta2TermIVb_def, hP, sum_calPJetTerm_two]
  simp only [map_neg, map_add, map_smul, sesqForm_neg_left, sesqForm_add_left,
    sesqForm_smul_left]
  have h22 : sesqForm (BJetModeOp 2 1 0 0 (fEig 2 .neg (1 / 4)))
      (inclYX (fEig 2 .pos (1 / 4))) = -I / 3 := by
    rw [sesqForm_BJetModeOp_fEig,
      ite_eq_left_iff.mpr fun h ↦ absurd (by ring : (2 : ℤ) = 2 + 0) h,
      add_zero, ent_B10_22_pos_neg]
  have hres (τ : Sign) :
      generalResidue 2 r [(0, .neg), (1, τ), (2, .neg)] =
        -(1 / 2 + τ.toComplex * (OmegaVal 1 (1 / 4) : ℂ)) * (1 / 3) := by
    rw [generalResidue_three_first_pole hr (Or.inl rfl) (by cases τ <;> decide)
        (by decide : ((2 : ℤ), Sign.neg) ≠ _ ∧ _), mul_inv, inv_w1, inv_w2_neg]
  simp only [calPJetTerm_double, h22, show (0 : ℤ) + 1 = 1 by ring,
    show (1 : ℤ) + 1 = 2 by ring]
  simp only [hres, ent_B01_10, ent_B01_21, Sign.toComplex_pos, Sign.toComplex_neg,
    Sign.cSqrt_pos, Sign.cSqrt_neg, star_one, RCLike.star_def, conj_I]
  field_simp [sqrt3_ne]
  have hpow4 : (OmegaVal 1 (1 / 4) : ℂ) ^ 4 = 25 / 16 := by
    rw [show (OmegaVal 1 (1 / 4) : ℂ) ^ 4 = ((OmegaVal 1 (1 / 4) : ℂ) ^ 2) ^ 2 by ring, Om1_sq]
    norm_num
  have hI4 : (I : ℂ) ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, I_sq]; norm_num
  have hR2 : (R01 : ℂ) ^ 2 = (OmegaVal 1 (1 / 4) : ℂ) / 2 := R01_sq
  ring_nf; simp only [hR2]; ring_nf; simp only [I_sq, hI4, hpow4, Om1_sq, sqrt3_sq]; ring

theorem beta2TermIVc_val {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    beta2TermIVc r = -(5 : ℂ) * I * (Real.sqrt 3 : ℂ) / 16 := by
  have hP := P0_Y_calP_BJetModeOp_fEig hr [((0, 1), 1), ((0, 1), 1)]
    (List.cons_ne_nil _ _) 0 .neg
  rw [show (0 : ℤ) + ([((0, 1), 1), ((0, 1), 1)].map Prod.snd).sum = 2 by decide] at hP
  simp only [show (2 : ℤ) ≠ 0 by decide, ↓reduceIte, List.map_cons, List.map_nil] at hP
  rw [beta2TermIVc_eq hr, beta2TermIVb_val hr, hP, sum_calPJetTerm_two]
  simp only [map_add, map_smul, sesqForm_add_left, sesqForm_smul_left]
  have h22 : sesqForm (BJetModeOp 2 1 0 0 (fEig 2 .pos (1 / 4)))
      (inclYX (fEig 2 .pos (1 / 4))) = -2 / 3 := by
    rw [sesqForm_BJetModeOp_fEig,
      ite_eq_left_iff.mpr fun h ↦ absurd (by ring : (2 : ℤ) = 2 + 0) h,
      add_zero, ent_B10_22_pos_pos]
  have hres (τ : Sign) :
      generalResidue 2 r [(0, .neg), (1, τ), (2, .pos)] =
        -((1 / 2 + τ.toComplex * (OmegaVal 1 (1 / 4) : ℂ)) ^ 2) := by
    rw [generalResidue_three_first_third_pole hr (Or.inl rfl)
        (by cases τ <;> decide) (Or.inr rfl), inv_w1, neg_sq]
  simp only [calPJetTerm_double, h22, show (0 : ℤ) + 1 = 1 by ring,
    show (1 : ℤ) + 1 = 2 by ring]
  simp only [hres, ent_B01_10, ent_B01_21, Sign.toComplex_pos, Sign.toComplex_neg,
    Sign.cSqrt_pos, Sign.cSqrt_neg, star_one, RCLike.star_def, conj_I]
  field_simp [sqrt3_ne]
  have hpow3 : (OmegaVal 1 (1 / 4) : ℂ) ^ 3 = 5 / 4 * (OmegaVal 1 (1 / 4) : ℂ) := by
    rw [show (OmegaVal 1 (1 / 4) : ℂ) ^ 3 = (OmegaVal 1 (1 / 4) : ℂ) ^ 2 * _ by ring, Om1_sq]
  have hR2 : (R01 : ℂ) ^ 2 = (OmegaVal 1 (1 / 4) : ℂ) / 2 := R01_sq
  ring_nf; simp only [hR2]; ring_nf; simp only [hpow3, Om1_sq, sqrt3_sq, I_sq]; ring

/-! ### 3. Headline cubic `β₂` matrix-entry theorems (`lem:beta2`) -/

/-- Cubic `δ ε²` off-diagonal entry `(\mathfrak{B}_{1,2} f₀⁻, f₂⁺) = i β₂` (`β₂ = -1 / (2 √3)`,
`lem:beta2`, `PD7.tex` L2196). -/
theorem sesqForm_kBJetOp_one_two_offdiag {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    sesqForm (kBJetOp 2 r 1 2 (inclYX (fEig 0 .neg (1 / 4))))
      (inclYX (fEig 2 .pos (1 / 4))) = I * (beta2Val : ℂ) := by
  rw [beta2_sum hr, beta2TermTheta_val, beta2TermI_val hr, beta2TermII_val hr,
    beta2TermIIIa_val hr, beta2TermIIIb_val hr, beta2TermIIIc_val hr, beta2TermIIId_val hr,
    beta2TermIVa_val hr, beta2TermIVb_val hr, beta2TermIVc_val hr, beta2Val_def]
  push_cast
  field_simp [sqrt3_ne]
  ring_nf
  rw [sqrt3_sq]
  ring

theorem sesqForm_kBJetOp_one_two_offdiag_re {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    (-I * sesqForm (kBJetOp 2 r 1 2 (inclYX (fEig 0 .neg (1 / 4))))
      (inclYX (fEig 2 .pos (1 / 4)))).re = beta2Val := by
  rw [sesqForm_kBJetOp_one_two_offdiag hr]
  simp

theorem sesqForm_kBJetOp_one_two_offdiag_symm {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    sesqForm (kBJetOp 2 r 1 2 (inclYX (fEig 2 .pos (1 / 4))))
      (inclYX (fEig 0 .neg (1 / 4))) = -I * (beta2Val : ℂ) := by
  have hp0 := P0_Y_fEig_zero_neg hr
  have hp2 := P0_Y_fEig_two_pos hr
  have h1 := sesqForm_symP0_fEig 2 r (kBInnerJetOp 2 r 1 2) hp2 hp0
  have h2 := sesqForm_symP0_fEig 2 r (kBInnerJetOp 2 r 1 2) hp0 hp2
  have hstar : sesqForm (kBJetOp 2 r 1 2 (inclYX (fEig 2 .pos (1 / 4))))
      (inclYX (fEig 0 .neg (1 / 4))) =
      star (sesqForm (kBJetOp 2 r 1 2 (inclYX (fEig 0 .neg (1 / 4))))
        (inclYX (fEig 2 .pos (1 / 4)))) := by
    rw [kBJetOp_def, h1, h2, star_add, star_mul, star_mul,
      show star (1 / 2 : ℂ) = 1 / 2 by norm_num,
      ← sesqForm_symm (kBInnerJetOp 2 r 1 2 (fEig 0 .neg (1 / 4))) (inclYX (fEig 2 .pos (1 / 4))),
      ← sesqForm_symm (inclYX (fEig 0 .neg (1 / 4))) (kBInnerJetOp 2 r 1 2 (fEig 2 .pos (1 / 4)))]
    ring
  rw [hstar, sesqForm_kBJetOp_one_two_offdiag hr]
  simp

/-! ### 4. Specialization at `r0Default = 1 / 8` -/

theorem kBJetOp_r0Default_one_two :
    sesqForm (kBJetOp 2 r0Default 1 2 (inclYX (fEig 0 .neg (1 / 4))))
        (inclYX (fEig 2 .pos (1 / 4))) = I * (beta2Val : ℂ) ∧
    (-I * sesqForm (kBJetOp 2 r0Default 1 2 (inclYX (fEig 0 .neg (1 / 4))))
        (inclYX (fEig 2 .pos (1 / 4)))).re = beta2Val ∧
    sesqForm (kBJetOp 2 r0Default 1 2 (inclYX (fEig 2 .pos (1 / 4))))
        (inclYX (fEig 0 .neg (1 / 4))) = -I * (beta2Val : ℂ) :=
  ⟨sesqForm_kBJetOp_one_two_offdiag isSeparatingRadius_r0Default,
   sesqForm_kBJetOp_one_two_offdiag_re isSeparatingRadius_r0Default,
   sesqForm_kBJetOp_one_two_offdiag_symm isSeparatingRadius_r0Default⟩

end Papers.arxiv_2401_14689

end
