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
public import Papers.arxiv_2401_14689.OperatorJets
public import Papers.arxiv_2401_14689.EntanglementCoeffs
public import Papers.arxiv_2401_14689.ProjectorJets
public import Papers.arxiv_2401_14689.EntanglementFormulas
public import Papers.arxiv_2401_14689.QuadraticCoeffsAux
public import Papers.arxiv_2401_14689.CubicBeta2Aux

import Papers.arxiv_2401_14689.EntanglementEvaluation

/-!
# Auxiliary `β₃` Frequencies, Mode Splits, Projector Identities, and `ζ₁..ζ₄`

Supporting identities for Proposition `expbT` / quartic `β₃` (`PD7.tex` L2200–2543) of
`arXiv:2401.14689`:

1. Explicit `p = 2` frequencies for `j = 4, -2` and colliding frequency equality.
2. Harmonic mode decompositions of `BJetOp 2 0 3`, `BJetOp 2 0 4`, and `PJetXY 2 r 0 3`
   (`nodelta`), plus vanishing of `P₀` on `PJetModeXY 2 r 0 3`.
3. Public mode-support orthogonality lemmas for `calP`, `1 - P₀`, `PJetModeXY 2 r 0 1..3`, and
   `BJetModeOp`.
4. Action of `P₀` on `PJetModeXY 2 r 0 2` (`Lcalc`, `P0P2coeffs`) and exact values of
   `beta3Zeta1`–`beta3Zeta4`.

## Formalization notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_14689

open Complex Filter TauCeti
open scoped Topology ComplexConjugate

/-! ### 1. Frequencies for `j = 4, -2` and colliding frequency equality -/

theorem OmegaVal_four_quarter_pos : 0 < OmegaVal 4 (1 / 4) := OmegaVal_quarter_pos 4

theorem OmegaVal_four_quarter_sq : OmegaVal 4 (1 / 4) ^ 2 = 17 / 4 := by
  rw [OmegaVal_def, Real.sq_sqrt (abs_nonneg _), show (4 : ℤ) = (4 : ℝ) by rfl,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4 + 1 / 4)]
  norm_num

theorem OmegaVal_neg_two_quarter_pos : 0 < OmegaVal (-2) (1 / 4) := OmegaVal_quarter_pos (-2)

theorem OmegaVal_neg_two_quarter_sq : OmegaVal (-2) (1 / 4) ^ 2 = 7 / 4 := by
  rw [OmegaVal_def, Real.sq_sqrt (abs_nonneg _), Int.cast_neg, Int.cast_ofNat,
    abs_of_neg (by norm_num : (-2 : ℝ) + 1 / 4 < 0)]
  norm_num

theorem omegaVal_four_sub_three_fourths (σ : Sign) :
    omegaVal 4 σ (1 / 4) - 3 / 4 = 7 / 2 - σ.toReal * OmegaVal 4 (1 / 4) := by
  rw [omegaVal_def, show ((4 : ℤ) : ℝ) = 4 by norm_num]; ring

theorem omegaVal_neg_two_sub_three_fourths (σ : Sign) :
    omegaVal (-2) σ (1 / 4) - 3 / 4 = -5 / 2 - σ.toReal * OmegaVal (-2) (1 / 4) := by
  rw [omegaVal_def, Int.cast_neg, Int.cast_ofNat]; ring

theorem omegaVal_zero_neg_eq_two_pos :
    omegaVal 0 .neg (muBar 2) = omegaVal 2 .pos (muBar 2) := by
  rw [muBar_two, omegaVal_zero_neg_quarter, omegaVal_two_pos_quarter]

/-! ### 2. Harmonic mode splittings (`nodelta`) of `B_{0,3}`, `B_{0,4}`, and `P_{0,3}` -/

private theorem sum_Icc_neg4_4_aux {M : Type*} [AddCommMonoid M] (f : ℤ → M) :
    ∑ κ ∈ Finset.Icc (-4 : ℤ) 4, f κ =
      f (-4) + f (-3) + f (-2) + f (-1) + f 0 + f 1 + f 2 + f 3 + f 4 := by
  have hS : Finset.Icc (-4 : ℤ) 4 = {-4, -3, -2, -1, 0, 1, 2, 3, 4} := by decide
  rw [hS, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  abel

theorem BJetOp_zero_three_eq :
    BJetOp 2 0 3 =
      BJetModeOp 2 0 3 (-3) + BJetModeOp 2 0 3 (-1) +
        BJetModeOp 2 0 3 1 + BJetModeOp 2 0 3 3 := by
  rw [← sum_BJetModeOp_eq_BJetOp 2 0 3, sum_Icc_neg4_4_aux]
  rw [BJetModeOp_eq_zero_of_parity 2 0 3 (-4) (by right; decide),
    BJetModeOp_eq_zero_of_parity 2 0 3 (-2) (by left; decide),
    BJetModeOp_eq_zero_of_parity 2 0 3 0 (by left; decide),
    BJetModeOp_eq_zero_of_parity 2 0 3 2 (by left; decide),
    BJetModeOp_eq_zero_of_parity 2 0 3 4 (by right; decide)]
  abel

theorem BJetOp_zero_four_eq :
    BJetOp 2 0 4 =
      BJetModeOp 2 0 4 (-4) + BJetModeOp 2 0 4 (-2) + BJetModeOp 2 0 4 0 +
        BJetModeOp 2 0 4 2 + BJetModeOp 2 0 4 4 := by
  rw [← sum_BJetModeOp_eq_BJetOp 2 0 4, sum_Icc_neg4_4_aux]
  rw [BJetModeOp_eq_zero_of_parity 2 0 4 (-3) (by left; decide),
    BJetModeOp_eq_zero_of_parity 2 0 4 (-1) (by left; decide),
    BJetModeOp_eq_zero_of_parity 2 0 4 1 (by left; decide),
    BJetModeOp_eq_zero_of_parity 2 0 4 3 (by left; decide)]
  abel

private theorem calP_two_add_aux {r : ℝ} (hr : IsSeparatingRadius 2 r)
    (A₁ A₂ B₁ B₂ : YSpace →L[ℂ] XSpace) :
    calP 2 r [A₁ + A₂, B₁ + B₂] =
      calP 2 r [A₁, B₁] + calP 2 r [A₁, B₂] + calP 2 r [A₂, B₁] + calP 2 r [A₂, B₂] := by
  have h1 := calP_slot_add hr [] [B₁ + B₂] A₁ A₂
  have h2 := calP_slot_add hr [A₁] [] B₁ B₂
  have h3 := calP_slot_add hr [A₂] [] B₁ B₂
  simp only [List.nil_append, List.cons_append] at h1 h2 h3
  rw [h1, h2, h3]; abel

private theorem calP_three_add_aux {r : ℝ} (hr : IsSeparatingRadius 2 r)
    (A₁ A₂ B₁ B₂ C₁ C₂ : YSpace →L[ℂ] XSpace) :
    calP 2 r [A₁ + A₂, B₁ + B₂, C₁ + C₂] =
      calP 2 r [A₁, B₁, C₁] + calP 2 r [A₁, B₁, C₂] +
      calP 2 r [A₁, B₂, C₁] + calP 2 r [A₁, B₂, C₂] +
      calP 2 r [A₂, B₁, C₁] + calP 2 r [A₂, B₁, C₂] +
      calP 2 r [A₂, B₂, C₁] + calP 2 r [A₂, B₂, C₂] := by
  have hA := calP_slot_add hr [] [B₁ + B₂, C₁ + C₂] A₁ A₂
  have hB1 := calP_slot_add hr [A₁] [C₁ + C₂] B₁ B₂
  have hB2 := calP_slot_add hr [A₂] [C₁ + C₂] B₁ B₂
  have hC11 := calP_slot_add hr [A₁, B₁] [] C₁ C₂
  have hC12 := calP_slot_add hr [A₁, B₂] [] C₁ C₂
  have hC21 := calP_slot_add hr [A₂, B₁] [] C₁ C₂
  have hC22 := calP_slot_add hr [A₂, B₂] [] C₁ C₂
  simp only [List.nil_append, List.cons_append] at hA hB1 hB2 hC11 hC12 hC21 hC22
  rw [hA, hB1, hB2, hC11, hC12, hC21, hC22]; abel

private theorem fourierHarmonicPartXY_calP_one {r : ℝ} (hr : IsSeparatingRadius 2 r)
    (i n : ℕ) (κ₁ κ : ℤ) :
    fourierHarmonicPartXY κ (calP 2 r [BJetModeOp 2 i n κ₁]) =
      if κ₁ = κ then calP 2 r [BJetModeOp 2 i n κ₁] else 0 := by
  simpa using fourierHarmonicPartXY_calP_modeShift hr [(κ₁, BJetModeOp 2 i n κ₁)]
    (by simp [isModeShift_BJetModeOp]) κ

private theorem fourierHarmonicPartXY_calP_two {r : ℝ} (hr : IsSeparatingRadius 2 r)
    (i₁ n₁ : ℕ) (κ₁ : ℤ) (i₂ n₂ : ℕ) (κ₂ κ : ℤ) :
    fourierHarmonicPartXY κ (calP 2 r [BJetModeOp 2 i₁ n₁ κ₁, BJetModeOp 2 i₂ n₂ κ₂]) =
      if κ₁ + κ₂ = κ then calP 2 r [BJetModeOp 2 i₁ n₁ κ₁, BJetModeOp 2 i₂ n₂ κ₂] else 0 := by
  simpa using fourierHarmonicPartXY_calP_modeShift hr
    [(κ₁, BJetModeOp 2 i₁ n₁ κ₁), (κ₂, BJetModeOp 2 i₂ n₂ κ₂)]
    (fun q hq ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> exact isModeShift_BJetModeOp ..) κ

private theorem fourierHarmonicPartXY_calP_three {r : ℝ} (hr : IsSeparatingRadius 2 r)
    (i₁ n₁ : ℕ) (κ₁ : ℤ) (i₂ n₂ : ℕ) (κ₂ : ℤ) (i₃ n₃ : ℕ) (κ₃ κ : ℤ) :
    fourierHarmonicPartXY κ
        (calP 2 r [BJetModeOp 2 i₁ n₁ κ₁, BJetModeOp 2 i₂ n₂ κ₂, BJetModeOp 2 i₃ n₃ κ₃]) =
      if κ₁ + (κ₂ + κ₃) = κ then
        calP 2 r [BJetModeOp 2 i₁ n₁ κ₁, BJetModeOp 2 i₂ n₂ κ₂, BJetModeOp 2 i₃ n₃ κ₃]
      else 0 := by
  simpa using fourierHarmonicPartXY_calP_modeShift hr
    [(κ₁, BJetModeOp 2 i₁ n₁ κ₁), (κ₂, BJetModeOp 2 i₂ n₂ κ₂), (κ₃, BJetModeOp 2 i₃ n₃ κ₃)]
    (fun q hq ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> exact isModeShift_BJetModeOp ..) κ

private theorem PJetXY_zero_three_raw {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    PJetXY 2 r 0 3 =
      (calP 2 r [BJetModeOp 2 0 3 (-3)] +
        calP 2 r [BJetModeOp 2 0 2 (-2), BJetModeOp 2 0 1 (-1)] +
        calP 2 r [BJetModeOp 2 0 1 (-1), BJetModeOp 2 0 2 (-2)] +
        calP 2 r [BJetModeOp 2 0 1 (-1), BJetModeOp 2 0 1 (-1), BJetModeOp 2 0 1 (-1)]) +
      (calP 2 r [BJetModeOp 2 0 3 (-1)] +
        calP 2 r [BJetModeOp 2 0 2 (-2), BJetModeOp 2 0 1 1] +
        calP 2 r [BJetModeOp 2 0 2 0, BJetModeOp 2 0 1 (-1)] +
        calP 2 r [BJetModeOp 2 0 1 (-1), BJetModeOp 2 0 2 0] +
        calP 2 r [BJetModeOp 2 0 1 1, BJetModeOp 2 0 2 (-2)] +
        calP 2 r [BJetModeOp 2 0 1 1, BJetModeOp 2 0 1 (-1), BJetModeOp 2 0 1 (-1)] +
        calP 2 r [BJetModeOp 2 0 1 (-1), BJetModeOp 2 0 1 1, BJetModeOp 2 0 1 (-1)] +
        calP 2 r [BJetModeOp 2 0 1 (-1), BJetModeOp 2 0 1 (-1), BJetModeOp 2 0 1 1]) +
      (calP 2 r [BJetModeOp 2 0 3 1] +
        calP 2 r [BJetModeOp 2 0 2 0, BJetModeOp 2 0 1 1] +
        calP 2 r [BJetModeOp 2 0 2 2, BJetModeOp 2 0 1 (-1)] +
        calP 2 r [BJetModeOp 2 0 1 (-1), BJetModeOp 2 0 2 2] +
        calP 2 r [BJetModeOp 2 0 1 1, BJetModeOp 2 0 2 0] +
        calP 2 r [BJetModeOp 2 0 1 (-1), BJetModeOp 2 0 1 1, BJetModeOp 2 0 1 1] +
        calP 2 r [BJetModeOp 2 0 1 1, BJetModeOp 2 0 1 (-1), BJetModeOp 2 0 1 1] +
        calP 2 r [BJetModeOp 2 0 1 1, BJetModeOp 2 0 1 1, BJetModeOp 2 0 1 (-1)]) +
      (calP 2 r [BJetModeOp 2 0 3 3] +
        calP 2 r [BJetModeOp 2 0 2 2, BJetModeOp 2 0 1 1] +
        calP 2 r [BJetModeOp 2 0 1 1, BJetModeOp 2 0 2 2] +
        calP 2 r [BJetModeOp 2 0 1 1, BJetModeOp 2 0 1 1, BJetModeOp 2 0 1 1]) := by
  have h3a := calP_slot_add hr [] []
    (BJetModeOp 2 0 3 (-3) + BJetModeOp 2 0 3 (-1) + BJetModeOp 2 0 3 1) (BJetModeOp 2 0 3 3)
  have h3b := calP_slot_add hr [] []
    (BJetModeOp 2 0 3 (-3) + BJetModeOp 2 0 3 (-1)) (BJetModeOp 2 0 3 1)
  have h3c := calP_slot_add hr [] [] (BJetModeOp 2 0 3 (-3)) (BJetModeOp 2 0 3 (-1))
  have h21a := calP_slot_add hr [] [BJetModeOp 2 0 1 (-1) + BJetModeOp 2 0 1 1]
    (BJetModeOp 2 0 2 (-2) + BJetModeOp 2 0 2 0) (BJetModeOp 2 0 2 2)
  have h21b := calP_slot_add hr [BJetModeOp 2 0 2 2] []
    (BJetModeOp 2 0 1 (-1)) (BJetModeOp 2 0 1 1)
  have h12a := calP_slot_add hr [BJetModeOp 2 0 1 (-1) + BJetModeOp 2 0 1 1] []
    (BJetModeOp 2 0 2 (-2) + BJetModeOp 2 0 2 0) (BJetModeOp 2 0 2 2)
  have h12b := calP_slot_add hr [] [BJetModeOp 2 0 2 2]
    (BJetModeOp 2 0 1 (-1)) (BJetModeOp 2 0 1 1)
  simp only [List.nil_append, List.cons_append] at h3a h3b h3c h21a h21b h12a h12b
  rw [PJetXY_zero_three, BJetOp_zero_three_eq, BJetOp_zero_two_eq, BJetOp_zero_one_eq,
    h3a, h3b, h3c, h21a, h21b, calP_two_add_aux hr, h12a, h12b, calP_two_add_aux hr,
    calP_three_add_aux hr]
  abel

theorem PJetModeXY_zero_three_neg_three {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    PJetModeXY 2 r 0 3 (-3) =
      calP 2 r [BJetModeOp 2 0 3 (-3)] +
      calP 2 r [BJetModeOp 2 0 2 (-2), BJetModeOp 2 0 1 (-1)] +
      calP 2 r [BJetModeOp 2 0 1 (-1), BJetModeOp 2 0 2 (-2)] +
      calP 2 r [BJetModeOp 2 0 1 (-1), BJetModeOp 2 0 1 (-1), BJetModeOp 2 0 1 (-1)] := by
  rw [PJetModeXY_def, PJetXY_zero_three_raw hr]
  simp [fourierHarmonicPartXY_add, fourierHarmonicPartXY_calP_one hr,
    fourierHarmonicPartXY_calP_two hr, fourierHarmonicPartXY_calP_three hr]

theorem PJetModeXY_zero_three_neg_one {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    PJetModeXY 2 r 0 3 (-1) =
      calP 2 r [BJetModeOp 2 0 3 (-1)] +
      calP 2 r [BJetModeOp 2 0 2 (-2), BJetModeOp 2 0 1 1] +
      calP 2 r [BJetModeOp 2 0 2 0, BJetModeOp 2 0 1 (-1)] +
      calP 2 r [BJetModeOp 2 0 1 (-1), BJetModeOp 2 0 2 0] +
      calP 2 r [BJetModeOp 2 0 1 1, BJetModeOp 2 0 2 (-2)] +
      calP 2 r [BJetModeOp 2 0 1 1, BJetModeOp 2 0 1 (-1), BJetModeOp 2 0 1 (-1)] +
      calP 2 r [BJetModeOp 2 0 1 (-1), BJetModeOp 2 0 1 1, BJetModeOp 2 0 1 (-1)] +
      calP 2 r [BJetModeOp 2 0 1 (-1), BJetModeOp 2 0 1 (-1), BJetModeOp 2 0 1 1] := by
  rw [PJetModeXY_def, PJetXY_zero_three_raw hr]
  simp [fourierHarmonicPartXY_add, fourierHarmonicPartXY_calP_one hr,
    fourierHarmonicPartXY_calP_two hr, fourierHarmonicPartXY_calP_three hr]

theorem PJetModeXY_zero_three_pos_one {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    PJetModeXY 2 r 0 3 1 =
      calP 2 r [BJetModeOp 2 0 3 1] +
      calP 2 r [BJetModeOp 2 0 2 0, BJetModeOp 2 0 1 1] +
      calP 2 r [BJetModeOp 2 0 2 2, BJetModeOp 2 0 1 (-1)] +
      calP 2 r [BJetModeOp 2 0 1 (-1), BJetModeOp 2 0 2 2] +
      calP 2 r [BJetModeOp 2 0 1 1, BJetModeOp 2 0 2 0] +
      calP 2 r [BJetModeOp 2 0 1 (-1), BJetModeOp 2 0 1 1, BJetModeOp 2 0 1 1] +
      calP 2 r [BJetModeOp 2 0 1 1, BJetModeOp 2 0 1 (-1), BJetModeOp 2 0 1 1] +
      calP 2 r [BJetModeOp 2 0 1 1, BJetModeOp 2 0 1 1, BJetModeOp 2 0 1 (-1)] := by
  rw [PJetModeXY_def, PJetXY_zero_three_raw hr]
  simp [fourierHarmonicPartXY_add, fourierHarmonicPartXY_calP_one hr,
    fourierHarmonicPartXY_calP_two hr, fourierHarmonicPartXY_calP_three hr]

theorem PJetModeXY_zero_three_pos_three {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    PJetModeXY 2 r 0 3 3 =
      calP 2 r [BJetModeOp 2 0 3 3] +
      calP 2 r [BJetModeOp 2 0 2 2, BJetModeOp 2 0 1 1] +
      calP 2 r [BJetModeOp 2 0 1 1, BJetModeOp 2 0 2 2] +
      calP 2 r [BJetModeOp 2 0 1 1, BJetModeOp 2 0 1 1, BJetModeOp 2 0 1 1] := by
  rw [PJetModeXY_def, PJetXY_zero_three_raw hr]
  simp [fourierHarmonicPartXY_add, fourierHarmonicPartXY_calP_one hr,
    fourierHarmonicPartXY_calP_two hr, fourierHarmonicPartXY_calP_three hr]

/-- Harmonic splitting (`nodelta`, `PD7.tex` L2309–2313) of `P_{0,3}`. -/
theorem PJetXY_zero_three_eq {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    PJetXY 2 r 0 3 =
      PJetModeXY 2 r 0 3 (-3) + PJetModeXY 2 r 0 3 (-1) +
        PJetModeXY 2 r 0 3 1 + PJetModeXY 2 r 0 3 3 := by
  rw [PJetModeXY_zero_three_neg_three hr, PJetModeXY_zero_three_neg_one hr,
    PJetModeXY_zero_three_pos_one hr, PJetModeXY_zero_three_pos_three hr,
    PJetXY_zero_three_raw hr]

private theorem P0_Y_calP_odd_eq_zero {r : ℝ} (hr : IsSeparatingRadius 2 r)
    (ls : List ((ℕ × ℕ) × ℤ)) (hne : ls ≠ []) {j : ℤ} (hj : j = 0 ∨ j = 2) (σ : Sign)
    (hodd : (ls.map Prod.snd).sum = -3 ∨ (ls.map Prod.snd).sum = -1 ∨
      (ls.map Prod.snd).sum = 1 ∨ (ls.map Prod.snd).sum = 3) :
    P0_Y 2 r (calP 2 r (ls.map fun x ↦ BJetModeOp 2 x.1.1 x.1.2 x.2)
      (inclYX (fEig j σ (1 / 4)))) = 0 := by
  have hne02 : j + (ls.map Prod.snd).sum ≠ 0 ∧ j + (ls.map Prod.snd).sum ≠ 2 := by
    rcases hj with rfl | rfl <;> rcases hodd with h | h | h | h <;> rw [h] <;> decide
  simpa only [hne02.1, hne02.2, ↓reduceIte] using P0_Y_calP_BJetModeOp_fEig hr ls hne j σ

/-- Vanishing of `P₀ P_{0,3}^{[κ]} f_j^σ` for `j ∈ {0, 2}` and `κ ∈ {-3, -1, 1, 3}`
(`PD7.tex` L2315). -/
theorem P0_Y_PJetModeXY_zero_three_eq_zero {r : ℝ} (hr : IsSeparatingRadius 2 r)
    {j : ℤ} (hj : j = 0 ∨ j = 2) (σ : Sign)
    {κ : ℤ} (hκ : κ = -3 ∨ κ = -1 ∨ κ = 1 ∨ κ = 3) :
    P0_Y 2 r (PJetModeXY 2 r 0 3 κ (inclYX (fEig j σ (1 / 4)))) = 0 := by
  have hz1 (i n : ℕ) (κ₁ : ℤ) (hs : κ₁ = κ) :
      P0_Y 2 r (calP 2 r [BJetModeOp 2 i n κ₁] (inclYX (fEig j σ (1 / 4)))) = 0 := by
    simpa using P0_Y_calP_odd_eq_zero hr [((i, n), κ₁)] (by simp) hj σ (by simpa [hs] using hκ)
  have hz2 (i₁ n₁ : ℕ) (κ₁ : ℤ) (i₂ n₂ : ℕ) (κ₂ : ℤ) (hs : κ₁ + κ₂ = κ) :
      P0_Y 2 r (calP 2 r [BJetModeOp 2 i₁ n₁ κ₁, BJetModeOp 2 i₂ n₂ κ₂]
        (inclYX (fEig j σ (1 / 4)))) = 0 := by
    simpa using P0_Y_calP_odd_eq_zero hr [((i₁, n₁), κ₁), ((i₂, n₂), κ₂)] (by simp) hj σ
      (by simpa [hs] using hκ)
  have hz3 (i₁ n₁ : ℕ) (κ₁ : ℤ) (i₂ n₂ : ℕ) (κ₂ : ℤ) (i₃ n₃ : ℕ) (κ₃ : ℤ)
      (hs : κ₁ + κ₂ + κ₃ = κ) :
      P0_Y 2 r (calP 2 r [BJetModeOp 2 i₁ n₁ κ₁, BJetModeOp 2 i₂ n₂ κ₂, BJetModeOp 2 i₃ n₃ κ₃]
        (inclYX (fEig j σ (1 / 4)))) = 0 := by
    simpa using P0_Y_calP_odd_eq_zero hr
      [((i₁, n₁), κ₁), ((i₂, n₂), κ₂), ((i₃, n₃), κ₃)] (by simp) hj σ
      (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        ← add_assoc, hs]; exact hκ)
  rcases hκ with rfl | rfl | rfl | rfl
  · rw [PJetModeXY_zero_three_neg_three hr]
    simp only [add_apply, map_add]
    rw [hz1 0 3 (-3) rfl, hz2 0 2 (-2) 0 1 (-1) (by decide), hz2 0 1 (-1) 0 2 (-2) (by decide),
      hz3 0 1 (-1) 0 1 (-1) 0 1 (-1) (by decide), add_zero, add_zero, add_zero]
  · rw [PJetModeXY_zero_three_neg_one hr]
    simp only [add_apply, map_add]
    rw [hz1 0 3 (-1) rfl, hz2 0 2 (-2) 0 1 1 (by decide), hz2 0 2 0 0 1 (-1) (by decide),
      hz2 0 1 (-1) 0 2 0 (by decide), hz2 0 1 1 0 2 (-2) (by decide),
      hz3 0 1 1 0 1 (-1) 0 1 (-1) (by decide), hz3 0 1 (-1) 0 1 1 0 1 (-1) (by decide),
      hz3 0 1 (-1) 0 1 (-1) 0 1 1 (by decide)]
    simp only [add_zero]
  · rw [PJetModeXY_zero_three_pos_one hr]
    simp only [add_apply, map_add]
    rw [hz1 0 3 1 rfl, hz2 0 2 0 0 1 1 (by decide), hz2 0 2 2 0 1 (-1) (by decide),
      hz2 0 1 (-1) 0 2 2 (by decide), hz2 0 1 1 0 2 0 (by decide),
      hz3 0 1 (-1) 0 1 1 0 1 1 (by decide), hz3 0 1 1 0 1 (-1) 0 1 1 (by decide),
      hz3 0 1 1 0 1 1 0 1 (-1) (by decide)]
    simp only [add_zero]
  · rw [PJetModeXY_zero_three_pos_three hr]
    simp only [add_apply, map_add]
    rw [hz1 0 3 3 rfl, hz2 0 2 2 0 1 1 (by decide), hz2 0 1 1 0 2 2 (by decide),
      hz3 0 1 1 0 1 1 0 1 1 (by decide), add_zero, add_zero, add_zero]

theorem one_sub_P0_Y_PJetModeXY_zero_three {r : ℝ} (hr : IsSeparatingRadius 2 r)
    {j : ℤ} (hj : j = 0 ∨ j = 2) (σ : Sign)
    {κ : ℤ} (hκ : κ = -3 ∨ κ = -1 ∨ κ = 1 ∨ κ = 3) :
    (1 - P0_Y 2 r) (PJetModeXY 2 r 0 3 κ (inclYX (fEig j σ (1 / 4)))) =
      PJetModeXY 2 r 0 3 κ (inclYX (fEig j σ (1 / 4))) := by
  rw [sub_apply, one_apply_eq_self, P0_Y_PJetModeXY_zero_three_eq_zero hr hj σ hκ, sub_zero]

/-! ### 3. Public mode-support orthogonality lemmas -/

theorem coeff_calP_BJetModeOp_ne_zero {r : ℝ} (hr : IsSeparatingRadius 2 r)
    (ls : List ((ℕ × ℕ) × ℤ)) (hne : ls ≠ []) (j m : ℤ) (σ : Sign)
    (hm : m ≠ j + (ls.map Prod.snd).sum) :
    (calP 2 r (ls.map fun x ↦ BJetModeOp 2 x.1.1 x.1.2 x.2)
      (inclYX (fEig j σ (1 / 4)))).coeff m = 0 := by
  rw [calP_BJetModeOp_fEig_two hr ls hne j σ, CircleSobolev.coeff_sum, Finset.sum_apply]
  exact Finset.sum_eq_zero fun _ _ ↦ by
    rw [CircleSobolev.coeff_sum, Finset.sum_apply]
    exact Finset.sum_eq_zero fun _ _ ↦ by simp [CircleSobolev.coeff_smul, Pi.smul_apply, hm]

theorem coeff_calP_one_ne_zero {r : ℝ} (hr : IsSeparatingRadius 2 r)
    (i n : ℕ) (κ j m : ℤ) (σ : Sign) (hm : m ≠ j + κ) :
    (calP 2 r [BJetModeOp 2 i n κ] (inclYX (fEig j σ (1 / 4)))).coeff m = 0 := by
  simpa using coeff_calP_BJetModeOp_ne_zero hr [((i, n), κ)] (by simp) j m σ (by simpa)

theorem coeff_one_sub_P0_Y_calP_ne_zero {r : ℝ} (hr : IsSeparatingRadius 2 r)
    (ls : List ((ℕ × ℕ) × ℤ)) (hne : ls ≠ []) (j m : ℤ) (σ : Sign)
    (hm : m ≠ j + (ls.map Prod.snd).sum) :
    ((1 - P0_Y 2 r) (calP 2 r (ls.map fun x ↦ BJetModeOp 2 x.1.1 x.1.2 x.2)
      (inclYX (fEig j σ (1 / 4))))).coeff m = 0 := by
  rw [one_sub_P0_Y_calP_BJetModeOp_fEig hr ls hne j σ]
  split_ifs with h0 h2
  · simp [CircleSobolev.coeff_sum, CircleSobolev.coeff_smul, Pi.smul_apply, show m ≠ 0 by omega]
  · simp [CircleSobolev.coeff_neg, Pi.neg_apply, CircleSobolev.coeff_sum,
      CircleSobolev.coeff_smul, Pi.smul_apply, show m ≠ 2 by omega]
  · exact coeff_calP_BJetModeOp_ne_zero hr ls hne j m σ hm

theorem coeff_one_sub_P0_Y_PJetModeXY_zero_two {r : ℝ} (hr : IsSeparatingRadius 2 r)
    {κ : ℤ} (hκ : κ = -2 ∨ κ = 0 ∨ κ = 2) (j m : ℤ) (σ : Sign) (hm : m ≠ j + κ) :
    ((1 - P0_Y 2 r) (PJetModeXY 2 r 0 2 κ (inclYX (fEig j σ (1 / 4))))).coeff m = 0 := by
  have hc1 (i n : ℕ) (κ₁ : ℤ) (hs : κ₁ = κ) :
      ((1 - P0_Y 2 r) (calP 2 r [BJetModeOp 2 i n κ₁]
        (inclYX (fEig j σ (1 / 4))))).coeff m = 0 := by
    simpa using coeff_one_sub_P0_Y_calP_ne_zero hr [((i, n), κ₁)] (by simp) j m σ
      (by simpa [hs] using hm)
  have hc2 (i₁ n₁ : ℕ) (κ₁ : ℤ) (i₂ n₂ : ℕ) (κ₂ : ℤ) (hs : κ₁ + κ₂ = κ) :
      ((1 - P0_Y 2 r) (calP 2 r [BJetModeOp 2 i₁ n₁ κ₁, BJetModeOp 2 i₂ n₂ κ₂]
        (inclYX (fEig j σ (1 / 4))))).coeff m = 0 := by
    simpa using coeff_one_sub_P0_Y_calP_ne_zero hr [((i₁, n₁), κ₁), ((i₂, n₂), κ₂)]
      (by simp) j m σ (by simpa [hs] using hm)
  rcases hκ with rfl | rfl | rfl
  · rw [PJetModeXY_zero_two_neg_two hr]
    simp only [add_apply, map_add, CircleSobolev.coeff_add, Pi.add_apply]
    rw [hc1 0 2 (-2) rfl, hc2 0 1 (-1) 0 1 (-1) (by decide), add_zero]
  · rw [PJetModeXY_zero_two_zero hr]
    simp only [add_apply, map_add, CircleSobolev.coeff_add, Pi.add_apply]
    rw [hc1 0 2 0 rfl, hc2 0 1 (-1) 0 1 1 (by decide), hc2 0 1 1 0 1 (-1) (by decide),
      add_zero, add_zero]
  · rw [PJetModeXY_zero_two_two hr]
    simp only [add_apply, map_add, CircleSobolev.coeff_add, Pi.add_apply]
    rw [hc1 0 2 2 rfl, hc2 0 1 1 0 1 1 (by decide), add_zero]

theorem coeff_PJetModeXY_zero_three_ne_zero {r : ℝ} (hr : IsSeparatingRadius 2 r)
    {κ : ℤ} (hκ : κ = -3 ∨ κ = -1 ∨ κ = 1 ∨ κ = 3) (j m : ℤ) (σ : Sign)
    (hm : m ≠ j + κ) :
    (PJetModeXY 2 r 0 3 κ (inclYX (fEig j σ (1 / 4)))).coeff m = 0 := by
  have hc1 (i n : ℕ) (κ₁ : ℤ) (hs : κ₁ = κ) :
      (calP 2 r [BJetModeOp 2 i n κ₁] (inclYX (fEig j σ (1 / 4)))).coeff m = 0 := by
    simpa using coeff_calP_BJetModeOp_ne_zero hr [((i, n), κ₁)] (by simp) j m σ
      (by simpa [hs] using hm)
  have hc2 (i₁ n₁ : ℕ) (κ₁ : ℤ) (i₂ n₂ : ℕ) (κ₂ : ℤ) (hs : κ₁ + κ₂ = κ) :
      (calP 2 r [BJetModeOp 2 i₁ n₁ κ₁, BJetModeOp 2 i₂ n₂ κ₂]
        (inclYX (fEig j σ (1 / 4)))).coeff m = 0 := by
    simpa using coeff_calP_BJetModeOp_ne_zero hr [((i₁, n₁), κ₁), ((i₂, n₂), κ₂)]
      (by simp) j m σ (by simpa [hs] using hm)
  have hc3 (i₁ n₁ : ℕ) (κ₁ : ℤ) (i₂ n₂ : ℕ) (κ₂ : ℤ) (i₃ n₃ : ℕ) (κ₃ : ℤ)
      (hs : κ₁ + κ₂ + κ₃ = κ) :
      (calP 2 r [BJetModeOp 2 i₁ n₁ κ₁, BJetModeOp 2 i₂ n₂ κ₂, BJetModeOp 2 i₃ n₃ κ₃]
        (inclYX (fEig j σ (1 / 4)))).coeff m = 0 := by
    simpa using coeff_calP_BJetModeOp_ne_zero hr
      [((i₁, n₁), κ₁), ((i₂, n₂), κ₂), ((i₃, n₃), κ₃)] (by simp) j m σ
      (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        ← add_assoc, hs]; exact hm)
  rcases hκ with rfl | rfl | rfl | rfl
  · rw [PJetModeXY_zero_three_neg_three hr]
    simp only [add_apply, CircleSobolev.coeff_add, Pi.add_apply]
    rw [hc1 0 3 (-3) rfl, hc2 0 2 (-2) 0 1 (-1) (by decide), hc2 0 1 (-1) 0 2 (-2) (by decide),
      hc3 0 1 (-1) 0 1 (-1) 0 1 (-1) (by decide), add_zero, add_zero, add_zero]
  · rw [PJetModeXY_zero_three_neg_one hr]
    simp only [add_apply, CircleSobolev.coeff_add, Pi.add_apply]
    rw [hc1 0 3 (-1) rfl, hc2 0 2 (-2) 0 1 1 (by decide), hc2 0 2 0 0 1 (-1) (by decide),
      hc2 0 1 (-1) 0 2 0 (by decide), hc2 0 1 1 0 2 (-2) (by decide),
      hc3 0 1 1 0 1 (-1) 0 1 (-1) (by decide), hc3 0 1 (-1) 0 1 1 0 1 (-1) (by decide),
      hc3 0 1 (-1) 0 1 (-1) 0 1 1 (by decide)]
    simp only [add_zero]
  · rw [PJetModeXY_zero_three_pos_one hr]
    simp only [add_apply, CircleSobolev.coeff_add, Pi.add_apply]
    rw [hc1 0 3 1 rfl, hc2 0 2 0 0 1 1 (by decide), hc2 0 2 2 0 1 (-1) (by decide),
      hc2 0 1 (-1) 0 2 2 (by decide), hc2 0 1 1 0 2 0 (by decide),
      hc3 0 1 (-1) 0 1 1 0 1 1 (by decide), hc3 0 1 1 0 1 (-1) 0 1 1 (by decide),
      hc3 0 1 1 0 1 1 0 1 (-1) (by decide)]
    simp only [add_zero]
  · rw [PJetModeXY_zero_three_pos_three hr]
    simp only [add_apply, CircleSobolev.coeff_add, Pi.add_apply]
    rw [hc1 0 3 3 rfl, hc2 0 2 2 0 1 1 (by decide), hc2 0 1 1 0 2 2 (by decide),
      hc3 0 1 1 0 1 1 0 1 1 (by decide), add_zero, add_zero, add_zero]

theorem sesqForm_BJetModeOp_left_mode_eq_zero (i n : ℕ) (κ k j' : ℤ) (σ' : Sign)
    {u : YSpace} (hu : ∀ m : ℤ, m ≠ k → u.coeff m = 0) (hk : j' ≠ k + κ) :
    sesqForm (BJetModeOp 2 i n κ u) (inclYX (fEig j' σ' (1 / 4))) = 0 := by
  have hus : u = CircleSobolev.single k (u.coeff k) :=
    CircleSobolev.ext <| funext fun m ↦ by by_cases hm : m = k <;> simp [hm, hu m]
  rw [hus, sesqForm_eq_tsum, tsum_eq_single j']
  · simp [(isModeShift_BJetModeOp 2 i n κ).coeff_eq_zero _ hk]
  · intro m hm; simp [hm]

theorem sesqForm_BJetModeOp_right_mode_eq_zero (i n : ℕ) (κ j k : ℤ) (σ : Sign)
    {u : YSpace} (hu : ∀ m : ℤ, m ≠ k → u.coeff m = 0) (hk : k ≠ j + κ) :
    sesqForm (BJetModeOp 2 i n κ (fEig j σ (1 / 4))) (inclYX u) = 0 := by
  rw [sesqForm_eq_tsum]; refine (tsum_congr fun m ↦ ?_).trans tsum_zero
  by_cases hm : m = k
  · subst hm
    have h0 := (isModeShift_BJetModeOp 2 i n κ).coeff_eq_zero (fEigVec j σ (1 / 4)) hk
    rw [← fEig_def] at h0; rw [h0]; simp
  · rw [coeff_inclYX, hu m hm]; simp

theorem sesqForm_BJetModeOp_PJetModeXY_zero_one_eq_zero_right
    {r : ℝ} (hr : IsSeparatingRadius 2 r) (i₁ n₁ : ℕ) (κ₁ κ₂ : ℤ) (j j' : ℤ)
    (σ σ' : Sign) (h : j' + κ₂ ≠ j + κ₁) :
    sesqForm (BJetModeOp 2 i₁ n₁ κ₁ (fEig j σ (1 / 4)))
      (inclYX (PJetModeXY 2 r 0 1 κ₂ (inclYX (fEig j' σ' (1 / 4))))) = 0 := by
  rw [PJetModeXY_zero_one hr]
  exact sesqForm_BJetModeOp_right_mode_eq_zero i₁ n₁ κ₁ j (j' + κ₂) σ
    (fun m hm ↦ coeff_calP_one_ne_zero hr 0 1 κ₂ j' m σ' hm) h

/-! ### 4. `Lcalc` / `P0P2coeffs`: `P₀ P₂^{[\kappa]}` and `ζ₁..ζ₄` -/

/-- Coefficient `ζ₁` in `P₀ P₂^{[+2]} f₀⁻ = ζ₁ f₂⁺` (`PD7.tex` L2503, L2516). -/
def beta3Zeta1 (r : ℝ) : ℂ :=
  ∑ τ : Sign, calPJetTerm r [((0, 1), 1), ((0, 1), 1)] (by simp) 0 .neg (fun _ ↦ τ) .pos

theorem beta3Zeta1_def (r : ℝ) :
    beta3Zeta1 r = ∑ τ : Sign,
      calPJetTerm r [((0, 1), 1), ((0, 1), 1)] (by simp) 0 .neg (fun _ ↦ τ) .pos := by rfl

/-- Coefficient `ζ₂` in `P₀ P₂^{[-2]} f₂⁺ = ζ₂ f₀⁻` (`PD7.tex` L2504, L2517). -/
def beta3Zeta2 (r : ℝ) : ℂ :=
  -(∑ τ : Sign, calPJetTerm r [((0, 1), -1), ((0, 1), -1)] (by simp) 2 .pos (fun _ ↦ τ) .neg)

theorem beta3Zeta2_def (r : ℝ) :
    beta3Zeta2 r = -(∑ τ : Sign,
      calPJetTerm r [((0, 1), -1), ((0, 1), -1)] (by simp) 2 .pos (fun _ ↦ τ) .neg) := by rfl

/-- Coefficient `ζ₃` in `P₀ P₂^{[0]} f₀⁻ = ζ₃ f₀⁻` (`PD7.tex` L2505). -/
def beta3Zeta3 (r : ℝ) : ℂ :=
  -(∑ τ : Sign, calPJetTerm r [((0, 1), -1), ((0, 1), 1)] (by simp) 0 .neg (fun _ ↦ τ) .neg +
    ∑ τ : Sign, calPJetTerm r [((0, 1), 1), ((0, 1), -1)] (by simp) 0 .neg (fun _ ↦ τ) .neg)

theorem beta3Zeta3_def (r : ℝ) :
    beta3Zeta3 r =
      -(∑ τ : Sign, calPJetTerm r [((0, 1), -1), ((0, 1), 1)] (by simp) 0 .neg (fun _ ↦ τ) .neg +
        ∑ τ : Sign,
          calPJetTerm r [((0, 1), 1), ((0, 1), -1)] (by simp) 0 .neg (fun _ ↦ τ) .neg) := by
  rfl

/-- Coefficient `ζ₄` in `P₀ P₂^{[0]} f₂⁺ = ζ₄ f₂⁺` (`PD7.tex` L2508). -/
def beta3Zeta4 (r : ℝ) : ℂ :=
  ∑ τ : Sign, calPJetTerm r [((0, 1), -1), ((0, 1), 1)] (by simp) 2 .pos (fun _ ↦ τ) .pos +
    ∑ τ : Sign, calPJetTerm r [((0, 1), 1), ((0, 1), -1)] (by simp) 2 .pos (fun _ ↦ τ) .pos

theorem beta3Zeta4_def (r : ℝ) :
    beta3Zeta4 r =
      ∑ τ : Sign, calPJetTerm r [((0, 1), -1), ((0, 1), 1)] (by simp) 2 .pos (fun _ ↦ τ) .pos +
        ∑ τ : Sign,
          calPJetTerm r [((0, 1), 1), ((0, 1), -1)] (by simp) 2 .pos (fun _ ↦ τ) .pos := by rfl

private theorem sum_calPJetTerm_two_const {r : ℝ} {i₂ n₂ : ℕ} {κ₂ : ℤ} {i₃ n₃ : ℕ} {κ₃ : ℤ}
    {j J : ℤ} {σ σLast : Sign} (hne : [((i₂, n₂), κ₂), ((i₃, n₃), κ₃)] ≠ []) :
    (∑ τs : Fin ([((i₂, n₂), κ₂), ((i₃, n₃), κ₃)].length - 1) → Sign,
      calPJetTerm r [((i₂, n₂), κ₂), ((i₃, n₃), κ₃)] hne j σ τs σLast •
        fEig J σLast (1 / 4)) =
    (∑ τ : Sign,
      calPJetTerm r [((i₂, n₂), κ₂), ((i₃, n₃), κ₃)] hne j σ (fun _ ↦ τ) σLast) •
      fEig J σLast (1 / 4) := by
  let e : (Fin ([((i₂, n₂), κ₂), ((i₃, n₃), κ₃)].length - 1) → Sign) ≃ Sign :=
    (Equiv.piCongrLeft' (fun _ ↦ Sign) (finCongr (rfl : _ = 1))).trans
      (Equiv.funUnique (Fin 1) Sign)
  rw [Finset.sum_smul]
  refine Fintype.sum_equiv e _ _ fun τs ↦ ?_
  refine congrArg (fun g ↦ calPJetTerm r _ hne j σ g σLast • fEig J σLast (1 / 4))
    (funext fun i ↦ ?_)
  rcases i with ⟨i, hi⟩
  have hlen : [((i₂, n₂), κ₂), ((i₃, n₃), κ₃)].length = 2 := rfl
  have : i = 0 := by rw [hlen] at hi; omega
  subst this; rfl

theorem P0_Y_PJetModeXY_zero_two_two_neg {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    P0_Y 2 r (PJetModeXY 2 r 0 2 2 (inclYX (fEig 0 .neg (1 / 4)))) =
      beta3Zeta1 r • fEig 2 .pos (1 / 4) := by
  have hP := P0_Y_calP_BJetModeOp_fEig hr [((0, 1), 1), ((0, 1), 1)] (by simp) 0 .neg
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    show (0 : ℤ) + (1 + 1) = 2 by decide, show (2 : ℤ) ≠ 0 by decide, ↓reduceIte] at hP
  rw [PJetModeXY_zero_two_two hr, add_apply, map_add, (beta2_aux1 hr).2.2.1, zero_add, hP,
    sum_calPJetTerm_two_const, beta3Zeta1_def]

theorem P0_Y_PJetModeXY_zero_two_neg_two_pos {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    P0_Y 2 r (PJetModeXY 2 r 0 2 (-2) (inclYX (fEig 2 .pos (1 / 4)))) =
      beta3Zeta2 r • fEig 0 .neg (1 / 4) := by
  have hP := P0_Y_calP_BJetModeOp_fEig hr [((0, 1), -1), ((0, 1), -1)] (by simp) 2 .pos
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    show (2 : ℤ) + (-1 + -1) = 0 by decide, ↓reduceIte] at hP
  rw [PJetModeXY_zero_two_neg_two hr, add_apply, map_add, (beta2_aux1 hr).1, zero_add, hP,
    sum_calPJetTerm_two_const, ← neg_smul, beta3Zeta2_def]

theorem P0_Y_PJetModeXY_zero_two_zero_neg {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    P0_Y 2 r (PJetModeXY 2 r 0 2 0 (inclYX (fEig 0 .neg (1 / 4)))) =
      beta3Zeta3 r • fEig 0 .neg (1 / 4) := by
  have hP1 := P0_Y_calP_BJetModeOp_fEig hr [((0, 1), -1), ((0, 1), 1)] (by simp) 0 .neg
  have hP2 := P0_Y_calP_BJetModeOp_fEig hr [((0, 1), 1), ((0, 1), -1)] (by simp) 0 .neg
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    show (0 : ℤ) + (-1 + 1) = 0 by decide, show (0 : ℤ) + (1 + -1) = 0 by decide,
    ↓reduceIte] at hP1 hP2
  rw [PJetModeXY_zero_two_zero hr, add_apply, add_apply, map_add, map_add,
    (beta2_aux1 hr).2.2.2, zero_add, hP1, hP2,
    sum_calPJetTerm_two_const, sum_calPJetTerm_two_const, ← neg_add, ← add_smul, ← neg_smul,
    beta3Zeta3_def]

theorem P0_Y_PJetModeXY_zero_two_zero_pos {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    P0_Y 2 r (PJetModeXY 2 r 0 2 0 (inclYX (fEig 2 .pos (1 / 4)))) =
      beta3Zeta4 r • fEig 2 .pos (1 / 4) := by
  have hP1 := P0_Y_calP_BJetModeOp_fEig hr [((0, 1), -1), ((0, 1), 1)] (by simp) 2 .pos
  have hP2 := P0_Y_calP_BJetModeOp_fEig hr [((0, 1), 1), ((0, 1), -1)] (by simp) 2 .pos
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    show (2 : ℤ) + (-1 + 1) = 2 by decide, show (2 : ℤ) + (1 + -1) = 2 by decide,
    show (2 : ℤ) ≠ 0 by decide, ↓reduceIte] at hP1 hP2
  rw [PJetModeXY_zero_two_zero hr, add_apply, add_apply, map_add, map_add,
    (beta2_aux1 hr).2.1, zero_add, hP1, hP2,
    sum_calPJetTerm_two_const, sum_calPJetTerm_two_const, ← add_smul, beta3Zeta4_def]

theorem P0_Y_PJetModeXY_zero_two_neg_two_neg_eq_zero {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    P0_Y 2 r (PJetModeXY 2 r 0 2 (-2) (inclYX (fEig 0 .neg (1 / 4)))) = 0 := by
  have hP1 := P0_Y_calP_BJetModeOp_fEig hr [((0, 2), -2)] (by simp) 0 .neg
  have hP2 := P0_Y_calP_BJetModeOp_fEig hr [((0, 1), -1), ((0, 1), -1)] (by simp) 0 .neg
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    show (0 : ℤ) + (-2) ≠ 0 by decide, show (0 : ℤ) + (-2) ≠ 2 by decide,
    show (0 : ℤ) + (-1 + -1) ≠ 0 by decide, show (0 : ℤ) + (-1 + -1) ≠ 2 by decide,
    ↓reduceIte] at hP1 hP2
  rw [PJetModeXY_zero_two_neg_two hr, add_apply, map_add, hP1, hP2, add_zero]

theorem P0_Y_PJetModeXY_zero_two_two_pos_eq_zero {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    P0_Y 2 r (PJetModeXY 2 r 0 2 2 (inclYX (fEig 2 .pos (1 / 4)))) = 0 := by
  have hP1 := P0_Y_calP_BJetModeOp_fEig hr [((0, 2), 2)] (by simp) 2 .pos
  have hP2 := P0_Y_calP_BJetModeOp_fEig hr [((0, 1), 1), ((0, 1), 1)] (by simp) 2 .pos
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    show (2 : ℤ) + 2 ≠ 0 by decide, show (2 : ℤ) + 2 ≠ 2 by decide,
    show (2 : ℤ) + (1 + 1) ≠ 0 by decide, show (2 : ℤ) + (1 + 1) ≠ 2 by decide,
    ↓reduceIte] at hP1 hP2
  rw [PJetModeXY_zero_two_two hr, add_apply, map_add, hP1, hP2, add_zero]

theorem beta3Zeta1_eq_neg_star_beta3Zeta2 (r : ℝ) :
    beta3Zeta1 r = -star (beta3Zeta2 r) := by
  rw [beta3Zeta1_def, beta3Zeta2_def, star_neg, neg_neg, star_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [calPJetTerm_double, calPJetTerm_double]
  have hs1 : star (τ.toComplex) = τ.toComplex := by cases τ <;> simp
  have hp : ([(2, Sign.pos), (2 + (-1 : ℤ), τ), ((2 + (-1 : ℤ)) + (-1 : ℤ), Sign.neg)] :
      List (ℤ × Sign)).Perm [(0, .neg), (0 + 1, τ), ((0 + 1) + 1, .pos)] := by
    have hperm : ([(2, Sign.pos), (1, τ), (0, Sign.neg)] : List (ℤ × Sign)).Perm
        [(0, .neg), (1, τ), (2, .pos)] :=
      (List.Perm.swap (1, τ) (2, Sign.pos) [(0, Sign.neg)]).trans
        ((List.Perm.cons (1, τ) (List.Perm.swap (0, Sign.neg) (2, Sign.pos) [])).trans
          (List.Perm.swap (0, Sign.neg) (1, τ) [(2, Sign.pos)]))
    simpa only [show (2 : ℤ) + (-1 : ℤ) = 1 by ring, show (1 : ℤ) + (-1 : ℤ) = 0 by ring,
      show (0 : ℤ) + 1 = 1 by ring, show (1 : ℤ) + 1 = 2 by ring] using hperm
  rw [star_mul, star_mul, hs1, star_mul, star_entCoeff_BJetModeOp, star_entCoeff_BJetModeOp,
    star_generalResidue, generalResidue_perm 2 r hp]
  simp only [neg_neg, show (0 : ℤ) + 1 = 1 by ring, show (1 : ℤ) + 1 = 2 by ring,
    show (2 : ℤ) + -1 = 1 by ring, show (1 : ℤ) + -1 = 0 by ring]
  ring

private def R01Aux : ℝ := Real.sqrt (OmegaVal 1 (1 / 4) / 2)

private theorem R01Aux_sq : (R01Aux : ℂ) ^ 2 = (OmegaVal 1 (1 / 4) : ℂ) / 2 := by
  rw [← Complex.ofReal_pow, R01Aux, Real.sq_sqrt (div_pos OmegaVal_one_quarter_pos two_pos).le]
  push_cast; rfl

private theorem Om1Aux_sq : (OmegaVal 1 (1 / 4) : ℂ) ^ 2 = 5 / 4 := by
  rw [← Complex.ofReal_pow, OmegaVal_one_quarter_sq]; push_cast; rfl

private theorem inv_w1Aux (τ : Sign) :
    (((omegaVal 1 τ (1 / 4) - 3 / 4 : ℝ) : ℂ))⁻¹ =
      -(1 / 2 + τ.toComplex * (OmegaVal 1 (1 / 4) : ℂ)) := by
  rw [omegaVal_one_sub_three_fourths]
  apply inv_eq_of_mul_eq_one_right
  cases τ <;> simp only [Sign.toComplex_pos, Sign.toReal_pos, Sign.toComplex_neg,
    Sign.toReal_neg] <;> push_cast <;> linear_combination Om1Aux_sq

private theorem ent_B01_10_aux (τ σ : Sign) :
    entCoeff 2 (BJetModeOp 2 0 1 1) 1 0 τ σ =
      (1 / 2 : ℂ) * σ.cSqrt * star τ.cSqrt * (R01Aux : ℂ) *
        (-1 + σ.toComplex * (1 / 2) + τ.toComplex * (OmegaVal 1 (1 / 4) : ℂ)) := by
  have h := entCoeff_BJetModeOp_zero_succ (n := 1) (by norm_num) (by norm_num) 1 0 τ σ
  rw [zero_add] at h; rw [h]
  have hs0 : sgnPlus 0 = 1 := by simp [sgnPlus_def]
  have hs1 : sgnPlus 1 = 1 := by simp [sgnPlus_def]
  have hP : stokesPCoeff 1 1 = -2 := by simp [stokesPCoeff_def]
  have hA : stokesACoeff 1 1 = -2 := by simp [stokesACoeff_def]
  have hR : (Real.sqrt (OmegaVal 1 (1 / 4) * (1 / 2)) : ℂ) = (R01Aux : ℂ) := by
    congr 1; rw [R01Aux]; ring_nf
  rw [OmegaVal_zero_quarter, hR, hs0, hs1, hP, hA]; push_cast; ring

private theorem ent_B01_21_aux (σ' τ : Sign) :
    entCoeff 2 (BJetModeOp 2 0 1 1) 2 1 σ' τ =
      (1 / 2 : ℂ) * τ.cSqrt * star σ'.cSqrt * (Real.sqrt 3 : ℂ) * (R01Aux : ℂ) *
        (-1 + τ.toComplex * (OmegaVal 1 (1 / 4) : ℂ) + σ'.toComplex * (3 / 2)) := by
  rw [show (2 : ℤ) = 1 + 1 by ring,
    entCoeff_BJetModeOp_zero_succ (n := 1) (by norm_num) (by norm_num)]
  have hs1 : sgnPlus 1 = 1 := by simp [sgnPlus_def]
  have hs2 : sgnPlus 2 = 1 := by simp [sgnPlus_def]
  have hP : stokesPCoeff 1 1 = -2 := by simp [stokesPCoeff_def]
  have hA : stokesACoeff 1 1 = -2 := by simp [stokesACoeff_def]
  have hR : (Real.sqrt ((3 / 2) * OmegaVal 1 (1 / 4)) : ℂ) =
      (Real.sqrt 3 : ℂ) * (R01Aux : ℂ) := by
    rw [← Complex.ofReal_mul]; congr 1
    rw [R01Aux, ← Real.sqrt_mul (by norm_num)]; congr 1; ring
  rw [show (1 : ℤ) + 1 = 2 by ring, OmegaVal_two_quarter, hR, hs1, hs2, hP, hA]
  push_cast; ring

theorem beta3Zeta1_eq {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    beta3Zeta1 r = (5 : ℂ) * I * (Real.sqrt 3 : ℂ) / 16 := by
  rw [beta3Zeta1_def, sum_sign]
  have hres (τ : Sign) :
      generalResidue 2 r [(0, .neg), (1, τ), (2, .pos)] =
        -((1 / 2 + τ.toComplex * (OmegaVal 1 (1 / 4) : ℂ)) ^ 2) := by
    rw [generalResidue_three_first_third_pole hr (Or.inl rfl)
        (by cases τ <;> decide) (Or.inr rfl), inv_w1Aux, neg_sq]
  simp only [calPJetTerm_double, show (0 : ℤ) + 1 = 1 by ring, show (1 : ℤ) + 1 = 2 by ring,
    hres, ent_B01_10_aux, ent_B01_21_aux, Sign.toComplex_pos, Sign.toComplex_neg,
    Sign.cSqrt_pos, Sign.cSqrt_neg, star_one]
  have hI3 : (I : ℂ) ^ 3 = -I := by rw [pow_succ, I_sq]; ring
  have hR2 : (R01Aux : ℂ) ^ 2 = (OmegaVal 1 (1 / 4) : ℂ) / 2 := R01Aux_sq
  ring_nf; simp only [hR2, RCLike.star_def, conj_I]; ring_nf
  simp only [hI3, Om1Aux_sq]; ring

theorem beta3Zeta2_eq {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    beta3Zeta2 r = (5 : ℂ) * I * (Real.sqrt 3 : ℂ) / 16 := by
  have h := congrArg (fun z : ℂ ↦ -star z) (beta3Zeta1_eq_neg_star_beta3Zeta2 r)
  rw [star_neg, star_star, neg_neg] at h
  rw [← h, beta3Zeta1_eq hr]
  simp only [star_div₀, star_mul, RCLike.star_def, conj_I, Complex.conj_ofReal, map_ofNat]
  ring

theorem beta3Zeta3_eq {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    beta3Zeta3 r = (-5 / 16 : ℂ) := by
  have hres1 (τ : Sign) :
      generalResidue 2 r [(0, .neg), (1, τ), (0, .neg)] =
        -((1 / 2 + τ.toComplex * (OmegaVal 1 (1 / 4) : ℂ)) ^ 2) := by
    rw [generalResidue_three_first_third_pole hr (Or.inl rfl)
        (by cases τ <;> decide) (Or.inl rfl), inv_w1Aux, neg_sq]
  have hresm1 (τ : Sign) :
      generalResidue 2 r [(0, .neg), (-1, τ), (0, .neg)] =
        -(((-3 + τ.toComplex * (Real.sqrt 3 : ℂ)) / 3) ^ 2) := by
    rw [generalResidue_three_first_third_pole hr (Or.inl rfl)
        (by cases τ <;> decide) (Or.inl rfl)]
    congr 1; apply congrArg (· ^ 2)
    rw [omegaVal_neg_one_sub_three_fourths]
    apply inv_eq_of_mul_eq_one_right
    have hsq3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    cases τ <;> simp only [Sign.toComplex_pos, Sign.toReal_pos, Sign.toComplex_neg,
      Sign.toReal_neg] <;> push_cast <;> linear_combination -hsq3 / 6
  set Rm1 : ℝ := Real.sqrt (Real.sqrt 3 / 4)
  have hRm1_sq : (Rm1 : ℂ) ^ 2 = (Real.sqrt 3 : ℂ) / 4 := by
    rw [← Complex.ofReal_pow]; dsimp only [Rm1]; rw [Real.sq_sqrt (by positivity)]; push_cast; rfl
  have hm10 (τ : Sign) :
      entCoeff 2 (BJetModeOp 2 0 1 (-1)) (-1) 0 τ .neg =
        (1 / 4 : ℂ) * I * star τ.cSqrt * (Rm1 : ℂ) * (-3 - τ.toComplex * (Real.sqrt 3 : ℂ)) := by
    have h := entCoeff_BJetModeOp_zero_succ (n := 1) (by norm_num) (by norm_num) (-1) 0 τ .neg
    rw [zero_add] at h; rw [h]
    have hs0 : sgnPlus 0 = 1 := by simp [sgnPlus_def]
    have hsm1 : sgnPlus (-1) = -1 := by simp [sgnPlus_def]
    have hP : stokesPCoeff 1 (-1) = -2 := by simp [stokesPCoeff_def]
    have hA : stokesACoeff 1 (-1) = -2 := by simp [stokesACoeff_def]
    have hRm : (Real.sqrt (Real.sqrt 3 / 2 * (1 / 2)) : ℂ) = (Rm1 : ℂ) := by
      congr 1; dsimp only [Rm1]; ring_nf
    rw [OmegaVal_zero_quarter, OmegaVal_neg_one_quarter, hRm, hs0, hsm1, hP, hA,
      Sign.cSqrt_neg, Sign.toComplex_neg]
    push_cast; ring
  have h01 (τ : Sign) : entCoeff 2 (BJetModeOp 2 0 1 (-1)) 0 1 .neg τ =
      star (entCoeff 2 (BJetModeOp 2 0 1 1) 1 0 τ .neg) := by
    rw [star_entCoeff_BJetModeOp]
  have h0m1 (τ : Sign) : entCoeff 2 (BJetModeOp 2 0 1 1) 0 (-1) .neg τ =
      star (entCoeff 2 (BJetModeOp 2 0 1 (-1)) (-1) 0 τ .neg) := by
    rw [star_entCoeff_BJetModeOp, neg_neg]
  rw [beta3Zeta3_def, sum_sign, sum_sign]
  simp only [calPJetTerm_double, show (0 : ℤ) + 1 = 1 by ring, show (1 : ℤ) + -1 = 0 by ring,
    show (0 : ℤ) + -1 = -1 by ring, show (-1 : ℤ) + 1 = 0 by ring,
    hres1, hresm1, h01, h0m1, ent_B01_10_aux, hm10, Sign.toComplex_pos, Sign.toComplex_neg,
    Sign.cSqrt_pos, Sign.cSqrt_neg, star_one, star_mul, RCLike.star_def, conj_I,
    map_add, map_sub, map_mul, map_neg, map_div₀, map_one, map_ofNat, Complex.conj_ofReal]
  have hR2 : (R01Aux : ℂ) ^ 2 = (OmegaVal 1 (1 / 4) : ℂ) / 2 := R01Aux_sq
  have hpow4 : (OmegaVal 1 (1 / 4) : ℂ) ^ 4 = 25 / 16 := by
    rw [show (OmegaVal 1 (1 / 4) : ℂ) ^ 4 = ((OmegaVal 1 (1 / 4) : ℂ) ^ 2) ^ 2 by ring, Om1Aux_sq]
    norm_num
  have hI4 : (I : ℂ) ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, I_sq]; norm_num
  ring_nf; simp only [hR2, hRm1_sq]; ring_nf; simp only [hpow4, Om1Aux_sq, I_sq, hI4]; ring

theorem beta3Zeta4_eq {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    beta3Zeta4 r = (-81 / 8 : ℂ) := by
  have hOm3_sq : (OmegaVal 3 (1 / 4) : ℂ) ^ 2 = 13 / 4 := by
    rw [← Complex.ofReal_pow, OmegaVal_three_quarter_sq]; push_cast; rfl
  have hres1 (τ : Sign) :
      generalResidue 2 r [(2, .pos), (1, τ), (2, .pos)] =
        -((1 / 2 + τ.toComplex * (OmegaVal 1 (1 / 4) : ℂ)) ^ 2) := by
    rw [generalResidue_three_first_third_pole hr (Or.inr rfl)
        (by cases τ <;> decide) (Or.inr rfl), inv_w1Aux, neg_sq]
  have hres3 (τ : Sign) :
      generalResidue 2 r [(2, .pos), (3, τ), (2, .pos)] =
        -(((5 / 2 + τ.toComplex * (OmegaVal 3 (1 / 4) : ℂ)) / 3) ^ 2) := by
    rw [generalResidue_three_first_third_pole hr (Or.inr rfl)
        (by cases τ <;> decide) (Or.inr rfl)]
    congr 1; apply congrArg (· ^ 2)
    rw [omegaVal_three_sub_three_fourths]
    apply inv_eq_of_mul_eq_one_right
    cases τ <;> simp only [Sign.toComplex_pos, Sign.toReal_pos, Sign.toComplex_neg,
      Sign.toReal_neg] <;> push_cast <;> linear_combination -hOm3_sq / 3
  set R23 : ℝ := Real.sqrt (OmegaVal 3 (1 / 4) * (3 / 2))
  have hR23_sq : (R23 : ℂ) ^ 2 = 3 / 2 * (OmegaVal 3 (1 / 4) : ℂ) := by
    rw [← Complex.ofReal_pow]; dsimp only [R23]
    rw [Real.sq_sqrt (mul_pos OmegaVal_three_quarter_pos (by norm_num)).le]; push_cast; ring
  have h32 (τ : Sign) :
      entCoeff 2 (BJetModeOp 2 0 1 1) 3 2 τ .pos =
        (1 / 4 : ℂ) * star τ.cSqrt * (R23 : ℂ) *
          (1 + 2 * τ.toComplex * (OmegaVal 3 (1 / 4) : ℂ)) := by
    rw [show (3 : ℤ) = 2 + 1 by ring,
      entCoeff_BJetModeOp_zero_succ (n := 1) (by norm_num) (by norm_num)]
    have hs2 : sgnPlus 2 = 1 := by simp [sgnPlus_def]
    have hs3 : sgnPlus 3 = 1 := by simp [sgnPlus_def]
    have hP : stokesPCoeff 1 1 = -2 := by simp [stokesPCoeff_def]
    have hA : stokesACoeff 1 1 = -2 := by simp [stokesACoeff_def]
    rw [show (2 : ℤ) + 1 = 3 by ring, OmegaVal_two_quarter, hs2, hs3, hP, hA,
      Sign.cSqrt_pos, Sign.toComplex_pos]
    change _ = (1 / 4 : ℂ) * star τ.cSqrt * (Real.sqrt (OmegaVal 3 (1 / 4) * (3 / 2)) : ℂ) * _
    push_cast; ring
  have h12 (τ : Sign) : entCoeff 2 (BJetModeOp 2 0 1 (-1)) 1 2 τ .pos =
      star (entCoeff 2 (BJetModeOp 2 0 1 1) 2 1 .pos τ) := by
    rw [star_entCoeff_BJetModeOp]
  have h23 (τ : Sign) : entCoeff 2 (BJetModeOp 2 0 1 (-1)) 2 3 .pos τ =
      star (entCoeff 2 (BJetModeOp 2 0 1 1) 3 2 τ .pos) := by
    rw [star_entCoeff_BJetModeOp]
  rw [beta3Zeta4_def, sum_sign, sum_sign]
  simp only [calPJetTerm_double, show (2 : ℤ) + 1 = 3 by ring, show (3 : ℤ) + -1 = 2 by ring,
    show (2 : ℤ) + -1 = 1 by ring, show (1 : ℤ) + 1 = 2 by ring,
    hres1, hres3, h12, h23, ent_B01_21_aux, h32, Sign.toComplex_pos, Sign.toComplex_neg,
    Sign.cSqrt_pos, Sign.cSqrt_neg, star_one, star_mul, RCLike.star_def, conj_I,
    map_add, map_mul, map_neg, map_div₀, map_one, map_ofNat, Complex.conj_ofReal]
  have hR2 : (R01Aux : ℂ) ^ 2 = (OmegaVal 1 (1 / 4) : ℂ) / 2 := R01Aux_sq
  have hOm1_pow4 : (OmegaVal 1 (1 / 4) : ℂ) ^ 4 = 25 / 16 := by
    rw [show (OmegaVal 1 (1 / 4) : ℂ) ^ 4 = ((OmegaVal 1 (1 / 4) : ℂ) ^ 2) ^ 2 by ring, Om1Aux_sq]
    norm_num
  have hOm3_pow4 : (OmegaVal 3 (1 / 4) : ℂ) ^ 4 = 169 / 16 := by
    rw [show (OmegaVal 3 (1 / 4) : ℂ) ^ 4 = ((OmegaVal 3 (1 / 4) : ℂ) ^ 2) ^ 2 by ring, hOm3_sq]
    norm_num
  have hsq3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  ring_nf; simp only [hR2, hR23_sq]; ring_nf
  simp only [hOm1_pow4, Om1Aux_sq, hOm3_pow4, hOm3_sq, hsq3, I_sq]; ring

end Papers.arxiv_2401_14689

end
