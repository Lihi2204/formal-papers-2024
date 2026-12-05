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

import Papers.arxiv_2401_14689.EntanglementEvaluation

/-!
# Auxiliary `p = 2` Frequencies, Harmonic Splits, Residues, and 1-Slot Entanglement Forms

Supporting Section 4 computations for `arXiv:2401.14689` (`PD7.tex` L1927–2196): explicit
frequencies `Ω_j(1/4)` and `ω_j^σ(1/4)`, Fourier mode decompositions of `BJetOp` and `PJetXY` at
`p = 2`, specialized 2- and 3-slot effective contour residues `generalResidue`, 1-slot matrix
elements `sesqForm_BJetModeOp_calP_single`, `psmirabilis_B01`, and rational evaluation of diagonal
`B_{0,1}[-κ] P_{0,1}[κ]` terms.

## Formalization notes

None in this module (uses the repaired `BJetModeOp 2 1 n κ` convention from `OperatorJets` and
`EntanglementEvaluation`).
-/

public section

noncomputable section

namespace Papers.arxiv_2401_14689

open Complex Filter TauCeti
open scoped Topology ComplexConjugate

/-! ### 1. Explicit `p = 2` frequencies and projections -/

theorem muBar_two : muBar 2 = 1 / 4 := by simp [muBar_def]

theorem omegaStar_two : omegaStar 2 = 3 / 4 := by norm_num [omegaStar_def]

theorem muBar_two_not_mem_range_int : muBar 2 ∉ Set.range (Int.cast : ℤ → ℝ) := by
  rintro ⟨n, hn⟩
  rw [muBar_two] at hn
  have h4 : (4 : ℝ) * n = 1 := by linarith
  have h4z : 4 * n = 1 := by exact_mod_cast h4
  omega

theorem OmegaVal_zero_quarter : OmegaVal 0 (1 / 4) = 1 / 2 := by
  rw [OmegaVal_def, Int.cast_zero, show |(0 : ℝ) + 1 / 4| = (1 / 2 : ℝ) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

theorem OmegaVal_two_quarter : OmegaVal 2 (1 / 4) = 3 / 2 := by
  rw [OmegaVal_def, Int.cast_ofNat, show |(2 : ℝ) + 1 / 4| = (3 / 2 : ℝ) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

theorem OmegaVal_neg_one_quarter : OmegaVal (-1) (1 / 4) = Real.sqrt 3 / 2 := by
  rw [OmegaVal_def, Int.cast_neg, Int.cast_one,
    show |(-1 : ℝ) + 1 / 4| = 3 / (2 : ℝ) ^ 2 by norm_num, Real.sqrt_div (by norm_num),
    Real.sqrt_sq (by norm_num)]

theorem OmegaVal_one_quarter_pos : 0 < OmegaVal 1 (1 / 4) := OmegaVal_quarter_pos 1

theorem OmegaVal_one_quarter_sq : OmegaVal 1 (1 / 4) ^ 2 = 5 / 4 := by
  rw [OmegaVal_def, Real.sq_sqrt (abs_nonneg _), Int.cast_one,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 + 1 / 4)]
  norm_num

theorem OmegaVal_three_quarter_pos : 0 < OmegaVal 3 (1 / 4) := OmegaVal_quarter_pos 3

theorem OmegaVal_three_quarter_sq : OmegaVal 3 (1 / 4) ^ 2 = 13 / 4 := by
  rw [OmegaVal_def, Real.sq_sqrt (abs_nonneg _), Int.cast_ofNat,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 + 1 / 4)]
  norm_num

theorem omegaVal_zero_pos_quarter : omegaVal 0 .pos (1 / 4) = -1 / 4 := by
  rw [omegaVal_def, OmegaVal_zero_quarter, Sign.toReal_pos, Int.cast_zero]
  norm_num

theorem omegaVal_zero_neg_quarter : omegaVal 0 .neg (1 / 4) = 3 / 4 := by
  rw [omegaVal_def, OmegaVal_zero_quarter, Sign.toReal_neg, Int.cast_zero]
  norm_num

theorem omegaVal_two_pos_quarter : omegaVal 2 .pos (1 / 4) = 3 / 4 := by
  rw [omegaVal_def, OmegaVal_two_quarter, Sign.toReal_pos, Int.cast_ofNat]
  norm_num

theorem omegaVal_two_neg_quarter : omegaVal 2 .neg (1 / 4) = 15 / 4 := by
  rw [omegaVal_def, OmegaVal_two_quarter, Sign.toReal_neg, Int.cast_ofNat]
  norm_num

theorem omegaVal_one_sub_three_fourths (σ : Sign) :
    omegaVal 1 σ (1 / 4) - 3 / 4 = 1 / 2 - σ.toReal * OmegaVal 1 (1 / 4) := by
  rw [omegaVal_def, Int.cast_one]
  ring

theorem omegaVal_neg_one_sub_three_fourths (σ : Sign) :
    omegaVal (-1) σ (1 / 4) - 3 / 4 = -3 / 2 - σ.toReal * (Real.sqrt 3 / 2) := by
  rw [omegaVal_def, OmegaVal_neg_one_quarter, Int.cast_neg, Int.cast_one]
  ring

theorem omegaVal_three_sub_three_fourths (σ : Sign) :
    omegaVal 3 σ (1 / 4) - 3 / 4 = 5 / 2 - σ.toReal * OmegaVal 3 (1 / 4) := by
  rw [omegaVal_def, Int.cast_ofNat]
  ring

theorem omegaVal_ne_three_fourths {j : ℤ} {σ : Sign}
    (h1 : (j, σ) ≠ (0, .neg)) (h2 : (j, σ) ≠ (2, .pos)) :
    omegaVal j σ (muBar 2) ≠ omegaStar 2 := by
  rw [omegaStar_two]
  intro heq
  rcases omegaVal_two_eq_three_fourths_iff.1 heq with h | h
  · exact h1 h
  · exact h2 h

theorem omegaVal_sub_three_fourths_ne_zero {j : ℤ} {σ : Sign}
    (h1 : (j, σ) ≠ (0, .neg)) (h2 : (j, σ) ≠ (2, .pos)) :
    omegaVal j σ (1 / 4) - 3 / 4 ≠ 0 :=
  sub_ne_zero.2 (by simpa [muBar_two, omegaStar_two] using omegaVal_ne_three_fourths h1 h2)

theorem P0_Y_fEig_two_pos {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    P0_Y 2 r (fEig 2 .pos (1 / 4)) = fEig 2 .pos (1 / 4) := by
  rw [P0_Y_fEig_two hr]
  simp

theorem P0_Y_fEig_zero_neg {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    P0_Y 2 r (fEig 0 .neg (1 / 4)) = fEig 0 .neg (1 / 4) := by
  rw [P0_Y_fEig_two hr]
  simp

theorem projEven_inclYX_fEig_of_even {j : ℤ} (hj : Even j) (σ : Sign) (μ : ℝ) :
    projEven (inclYX (fEig j σ μ)) = inclYX (fEig j σ μ) := by
  refine CircleSobolev.ext <| funext fun n ↦ ?_
  by_cases hn : n = j
  · subst hn; simp [hj]
  · by_cases hne : Even n <;> simp [hn, hne]

theorem sesqForm_BJetModeOp_fEig (i n : ℕ) (κ j j' : ℤ) (σ σ' : Sign) :
    sesqForm (BJetModeOp 2 i n κ (fEig j σ (1 / 4))) (inclYX (fEig j' σ' (1 / 4))) =
      if j' = j + κ then entCoeff 2 (BJetModeOp 2 i n κ) (j + κ) j σ' σ else 0 := by
  by_cases h : j' = j + κ
  · subst h
    simp only [↓reduceIte, entCoeff_def, entCoeffAt_def, muBar_two]
  · simp only [h, ↓reduceIte]
    have h0 := entCoeff_eq_zero_of_ne 2 (isModeShift_BJetModeOp 2 i n κ) h σ' σ
    simpa only [entCoeff_def, entCoeffAt_def, muBar_two] using h0

/-! ### 2. Harmonic mode decompositions of `BJetOp` and `PJetXY` at `p = 2` -/

private theorem sum_Icc_neg4_4 {M : Type*} [AddCommMonoid M] (f : ℤ → M) :
    ∑ κ ∈ Finset.Icc (-4 : ℤ) 4, f κ =
      f (-4) + f (-3) + f (-2) + f (-1) + f 0 + f 1 + f 2 + f 3 + f 4 := by
  have hS : Finset.Icc (-4 : ℤ) 4 = {-4, -3, -2, -1, 0, 1, 2, 3, 4} := by decide
  rw [hS, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  abel

private theorem BJetModeOp_parity_zero (i n : ℕ) (κ : ℤ)
    (h : ¬ ((κ - (n : ℤ)) % 2 = 0) ∨ (n : ℤ) < |κ|) :
    BJetModeOp 2 i n κ = 0 :=
  BJetModeOp_eq_zero_of_parity 2 i n κ h

theorem BJetOp_zero_one_eq :
    BJetOp 2 0 1 = BJetModeOp 2 0 1 (-1) + BJetModeOp 2 0 1 1 := by
  rw [← sum_BJetModeOp_eq_BJetOp 2 0 1, sum_Icc_neg4_4]
  rw [BJetModeOp_parity_zero 0 1 (-4) (by right; decide),
    BJetModeOp_parity_zero 0 1 (-3) (by right; decide),
    BJetModeOp_parity_zero 0 1 (-2) (by right; decide),
    BJetModeOp_parity_zero 0 1 0 (by left; decide),
    BJetModeOp_parity_zero 0 1 2 (by right; decide),
    BJetModeOp_parity_zero 0 1 3 (by right; decide),
    BJetModeOp_parity_zero 0 1 4 (by right; decide)]
  abel

theorem BJetOp_zero_two_eq :
    BJetOp 2 0 2 =
      BJetModeOp 2 0 2 (-2) + BJetModeOp 2 0 2 0 + BJetModeOp 2 0 2 2 := by
  rw [← sum_BJetModeOp_eq_BJetOp 2 0 2, sum_Icc_neg4_4]
  rw [BJetModeOp_parity_zero 0 2 (-4) (by right; decide),
    BJetModeOp_parity_zero 0 2 (-3) (by right; decide),
    BJetModeOp_parity_zero 0 2 (-1) (by left; decide),
    BJetModeOp_parity_zero 0 2 1 (by left; decide),
    BJetModeOp_parity_zero 0 2 3 (by right; decide),
    BJetModeOp_parity_zero 0 2 4 (by right; decide)]
  abel

theorem BJetOp_one_one_eq :
    BJetOp 2 1 1 = BJetModeOp 2 1 1 (-1) + BJetModeOp 2 1 1 1 := by
  rw [← sum_BJetModeOp_eq_BJetOp 2 1 1, sum_Icc_neg4_4]
  rw [BJetModeOp_parity_zero 1 1 (-4) (by right; decide),
    BJetModeOp_parity_zero 1 1 (-3) (by right; decide),
    BJetModeOp_parity_zero 1 1 (-2) (by right; decide),
    BJetModeOp_parity_zero 1 1 0 (by left; decide),
    BJetModeOp_parity_zero 1 1 2 (by right; decide),
    BJetModeOp_parity_zero 1 1 3 (by right; decide),
    BJetModeOp_parity_zero 1 1 4 (by right; decide)]
  abel

theorem BJetOp_one_two_eq :
    BJetOp 2 1 2 =
      BJetModeOp 2 1 2 (-2) + BJetModeOp 2 1 2 0 + BJetModeOp 2 1 2 2 := by
  rw [← sum_BJetModeOp_eq_BJetOp 2 1 2, sum_Icc_neg4_4]
  rw [BJetModeOp_parity_zero 1 2 (-4) (by right; decide),
    BJetModeOp_parity_zero 1 2 (-3) (by right; decide),
    BJetModeOp_parity_zero 1 2 (-1) (by left; decide),
    BJetModeOp_parity_zero 1 2 1 (by left; decide),
    BJetModeOp_parity_zero 1 2 3 (by right; decide),
    BJetModeOp_parity_zero 1 2 4 (by right; decide)]
  abel

theorem PJetXY_zero_one_eq {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    PJetXY 2 r 0 1 = PJetModeXY 2 r 0 1 (-1) + PJetModeXY 2 r 0 1 1 := by
  have hadd := calP_slot_add hr [] [] (BJetModeOp 2 0 1 (-1)) (BJetModeOp 2 0 1 1)
  simp only [List.nil_append] at hadd
  rw [PJetXY_zero_one, BJetOp_zero_one_eq, hadd, PJetModeXY_zero_one hr (-1),
    PJetModeXY_zero_one hr 1]

theorem PJetXY_one_zero_eq {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    PJetXY 2 r 1 0 = PJetModeXY 2 r 1 0 0 := by
  rw [PJetXY_one_zero, ← BJetModeOp_one_zero_zero 2, PJetModeXY_one_zero hr 0]

/-! ### 3. Specialized `p = 2` effective contour residues -/

theorem generalResidue_two_left {r : ℝ} (hr : IsSeparatingRadius 2 r)
    {q₀ q₁ : ℤ × Sign}
    (hq₀ : q₀ = (0, .neg) ∨ q₀ = (2, .pos))
    (hq₁ : q₁ ≠ (0, .neg) ∧ q₁ ≠ (2, .pos)) :
    generalResidue 2 r [q₀, q₁] =
      (((omegaVal q₁.1 q₁.2 (1 / 4) - 3 / 4 : ℝ) : ℂ))⁻¹ := by
  have hpole : omegaVal q₀.1 q₀.2 (muBar 2) = omegaStar 2 := by
    rw [omegaStar_two]
    exact omegaVal_two_eq_three_fourths_iff.2 hq₀
  have hrest : ∀ q ∈ [q₁], omegaVal q.1 q.2 (muBar 2) ≠ omegaStar 2 := by
    intro q hq
    rw [List.mem_singleton.1 hq]
    exact omegaVal_ne_three_fourths hq₁.1 hq₁.2
  have hres := generalResidue_single_pole (p := 2) (by norm_num) hr
    (List.Perm.refl [q₀, q₁]) hpole hrest
  simpa [muBar_two, omegaStar_two] using hres

theorem generalResidue_two_right {r : ℝ} (hr : IsSeparatingRadius 2 r)
    {q₀ q₁ : ℤ × Sign}
    (hq₀ : q₀ ≠ (0, .neg) ∧ q₀ ≠ (2, .pos))
    (hq₁ : q₁ = (0, .neg) ∨ q₁ = (2, .pos)) :
    generalResidue 2 r [q₀, q₁] =
      (((omegaVal q₀.1 q₀.2 (1 / 4) - 3 / 4 : ℝ) : ℂ))⁻¹ := by
  rw [generalResidue_perm 2 r (List.Perm.swap q₁ q₀ [])]
  exact generalResidue_two_left hr hq₁ hq₀

theorem generalResidue_two_both_pole {r : ℝ} (hr : IsSeparatingRadius 2 r)
    {q₀ q₁ : ℤ × Sign}
    (hq₀ : q₀ = (0, .neg) ∨ q₀ = (2, .pos))
    (hq₁ : q₁ = (0, .neg) ∨ q₁ = (2, .pos)) :
    generalResidue 2 r [q₀, q₁] = 0 := by
  refine generalResidue_all_pole hr [q₀, q₁] (by simp) fun q hq ↦ ?_
  rw [omegaStar_two, omegaVal_two_eq_three_fourths_iff]
  rcases List.mem_cons.1 hq with rfl | hq'
  · exact hq₀
  · rw [List.mem_singleton.1 hq']; exact hq₁

theorem generalResidue_three_first_pole {r : ℝ} (hr : IsSeparatingRadius 2 r)
    {q₀ q₁ q₂ : ℤ × Sign}
    (hq₀ : q₀ = (0, .neg) ∨ q₀ = (2, .pos))
    (hq₁ : q₁ ≠ (0, .neg) ∧ q₁ ≠ (2, .pos))
    (hq₂ : q₂ ≠ (0, .neg) ∧ q₂ ≠ (2, .pos)) :
    generalResidue 2 r [q₀, q₁, q₂] =
      (((omegaVal q₁.1 q₁.2 (1 / 4) - 3 / 4 : ℝ) : ℂ) *
        ((omegaVal q₂.1 q₂.2 (1 / 4) - 3 / 4 : ℝ) : ℂ))⁻¹ := by
  have hpole : omegaVal q₀.1 q₀.2 (muBar 2) = omegaStar 2 := by
    rw [omegaStar_two]
    exact omegaVal_two_eq_three_fourths_iff.2 hq₀
  have hrest : ∀ q ∈ [q₁, q₂], omegaVal q.1 q.2 (muBar 2) ≠ omegaStar 2 := by
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq'
    · exact omegaVal_ne_three_fourths hq₁.1 hq₁.2
    · rw [List.mem_singleton.1 hq']
      exact omegaVal_ne_three_fourths hq₂.1 hq₂.2
  have hres := generalResidue_single_pole (p := 2) (by norm_num) hr
    (List.Perm.refl [q₀, q₁, q₂]) hpole hrest
  simpa [muBar_two, omegaStar_two] using hres

theorem generalResidue_three_first_third_pole {r : ℝ} (hr : IsSeparatingRadius 2 r)
    {q₀ q₁ q₂ : ℤ × Sign}
    (hq₀ : q₀ = (0, .neg) ∨ q₀ = (2, .pos))
    (hq₁ : q₁ ≠ (0, .neg) ∧ q₁ ≠ (2, .pos))
    (hq₂ : q₂ = (0, .neg) ∨ q₂ = (2, .pos)) :
    generalResidue 2 r [q₀, q₁, q₂] =
      -((((omegaVal q₁.1 q₁.2 (1 / 4) - 3 / 4 : ℝ) : ℂ))⁻¹ ^ 2) := by
  have hpole₀ : omegaVal q₀.1 q₀.2 (muBar 2) = omegaStar 2 := by
    rw [omegaStar_two]
    exact omegaVal_two_eq_three_fourths_iff.2 hq₀
  have hpole₂ : omegaVal q₂.1 q₂.2 (muBar 2) = omegaStar 2 := by
    rw [omegaStar_two]
    exact omegaVal_two_eq_three_fourths_iff.2 hq₂
  have hrest : ∀ q ∈ [q₁], omegaVal q.1 q.2 (muBar 2) ≠ omegaStar 2 := by
    intro q hq
    rw [List.mem_singleton.1 hq]
    exact omegaVal_ne_three_fourths hq₁.1 hq₁.2
  have hperm : [q₀, q₁, q₂].Perm (q₀ :: q₂ :: [q₁]) :=
    List.Perm.cons q₀ (List.Perm.swap q₂ q₁ [])
  have hres := generalResidue_double_pole (p := 2) (by norm_num) hr hperm hpole₀ hpole₂ hrest
  simpa [muBar_two, omegaStar_two, sq, neg_mul] using hres

theorem generalResidue_three_all_pole {r : ℝ} (hr : IsSeparatingRadius 2 r)
    {q₀ q₁ q₂ : ℤ × Sign}
    (hq₀ : q₀ = (0, .neg) ∨ q₀ = (2, .pos))
    (hq₁ : q₁ = (0, .neg) ∨ q₁ = (2, .pos))
    (hq₂ : q₂ = (0, .neg) ∨ q₂ = (2, .pos)) :
    generalResidue 2 r [q₀, q₁, q₂] = 0 := by
  refine generalResidue_all_pole hr [q₀, q₁, q₂] (by simp) fun q hq ↦ ?_
  rw [omegaStar_two, omegaVal_two_eq_three_fourths_iff]
  rcases List.mem_cons.1 hq with rfl | hq
  · exact hq₀
  · rcases List.mem_cons.1 hq with rfl | hq
    · exact hq₁
    · rw [List.mem_singleton.1 hq]; exact hq₂

/-! ### 4. Single-slot `calP` forms, `psmirabilis_B01`, and rational quadratic cancellation -/

theorem sesqForm_BJetModeOp_calP_single {r : ℝ} (hr : IsSeparatingRadius 2 r)
    (i₁ n₁ : ℕ) (κ₁ : ℤ) (i₂ n₂ : ℕ) (κ₂ : ℤ) (j j' : ℤ) (σ σ' : Sign) :
    sesqForm
        (BJetModeOp 2 i₁ n₁ κ₁
          (calP 2 r [BJetModeOp 2 i₂ n₂ κ₂] (inclYX (fEig j σ (1 / 4)))))
        (inclYX (fEig j' σ' (1 / 4))) =
      entCoeff 2 (BJetModeOp 2 i₁ n₁ κ₁) j' (j + κ₂) σ' .pos *
        entCoeff 2 (BJetModeOp 2 i₂ n₂ κ₂) (j + κ₂) j .pos σ *
        generalResidue 2 r [(j, σ), (j + κ₂, .pos)] -
      entCoeff 2 (BJetModeOp 2 i₁ n₁ κ₁) j' (j + κ₂) σ' .neg *
        entCoeff 2 (BJetModeOp 2 i₂ n₂ κ₂) (j + κ₂) j .neg σ *
        generalResidue 2 r [(j, σ), (j + κ₂, .neg)] := by
  let ops : List (ℤ × (YSpace →L[ℂ] XSpace)) := [(κ₂, BJetModeOp 2 i₂ n₂ κ₂)]
  have hops : ∀ q ∈ ops, IsModeShift q.1 q.2 := fun q hq ↦ by
    rw [List.mem_singleton.1 hq]
    exact isModeShift_BJetModeOp 2 i₂ n₂ κ₂
  have hj : ∀ m ≤ ops.length, (modePrefix j ops.reverse m : ℝ) + muBar 2 ≠ 0 := by
    intro m _
    rw [muBar_two]
    exact add_quarter_ne_zero _
  have hrep := sesqForm_modeShift_calPAt (BJetModeOp 2 i₁ n₁ κ₁) ops hops j j' hj σ σ'
    hr.not_mem_trace
  rw [← muBar_two, calP_def]
  simp only [ops, List.map_singleton] at hrep
  rw [hrep]
  let f : Sign → ℂ := fun τ ↦
    τ.toComplex *
      entCoeffAt (muBar 2) (BJetModeOp 2 i₁ n₁ κ₁) j' (j + κ₂) σ' τ *
      entCoeffAt (muBar 2) (BJetModeOp 2 i₂ n₂ κ₂) (j + κ₂) j τ σ *
      generalResidueAt (muBar 2) (omegaStar 2) r [(j, σ), (j + κ₂, τ)]
  have hsum : (∑ σs : Fin ops.length → Sign,
      (∏ m : Fin ops.length, (σs m).toComplex) *
        entCoeffAt (muBar 2) (BJetModeOp 2 i₁ n₁ κ₁) j'
          (modePrefix j ops.reverse ops.length) σ' (sigAt σ σs ops.length) *
        (∏ m : Fin ops.length,
          entCoeffAt (muBar 2) (ops.reverse[m.1]).2 (modePrefix j ops.reverse (m.1 + 1))
            (modePrefix j ops.reverse m.1) (σs m) (sigAt σ σs m.1)) *
        generalResidueAt (muBar 2) (omegaStar 2) r
          ((j, σ) :: List.ofFn fun m : Fin ops.length ↦
            (modePrefix j ops.reverse (m.1 + 1), σs m))) =
      ∑ τ : Sign, f τ := by
    rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) Sign)]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    simp [ops, modePrefix_def, sigAt_zero, sigAt_succ_lt, f]
  rw [hsum, sum_sign]
  simp only [f, Sign.toComplex_pos, Sign.toComplex_neg, one_mul, neg_mul]
  simp only [entCoeff_def, generalResidue_def]
  ring

theorem sesqForm_BJetModeOp_PJetModeXY_zero_one_eq_zero {r : ℝ} (hr : IsSeparatingRadius 2 r)
    (i₁ n₁ : ℕ) (κ₁ κ₂ : ℤ) (j j' : ℤ) (σ σ' : Sign) (h : j' ≠ (j + κ₂) + κ₁) :
    sesqForm
        (BJetModeOp 2 i₁ n₁ κ₁ (PJetModeXY 2 r 0 1 κ₂ (inclYX (fEig j σ (1 / 4)))))
        (inclYX (fEig j' σ' (1 / 4))) = 0 := by
  rw [PJetModeXY_zero_one hr, sesqForm_BJetModeOp_calP_single hr]
  have ha := entCoeff_eq_zero_of_ne 2 (isModeShift_BJetModeOp 2 i₁ n₁ κ₁) h σ' .pos
  have hb := entCoeff_eq_zero_of_ne 2 (isModeShift_BJetModeOp 2 i₁ n₁ κ₁) h σ' .neg
  rw [ha, hb]
  ring

theorem psmirabilis_B01 {r : ℝ} (hr : IsSeparatingRadius 2 r)
    (κ₁ κ₂ : ℤ) {j j' : ℤ} {σ σ' : Sign}
    (hω : omegaVal j σ (muBar 2) = omegaVal j' σ' (muBar 2)) :
    sesqForm (BJetModeOp 2 0 1 κ₁ (PJetModeXY 2 r 0 1 κ₂ (inclYX (fEig j σ (1 / 4)))))
        (inclYX (fEig j' σ' (1 / 4))) =
      sesqForm (BJetModeOp 2 0 1 κ₂ (fEig j σ (1 / 4)))
        (inclYX (PJetModeXY 2 r 0 1 (-κ₁) (inclYX (fEig j' σ' (1 / 4))))) := by
  have h1 := psmirabilis hr [((0, 1), κ₁), ((0, 1), κ₂)] (by simp) hω
    muBar_two_not_mem_range_int
  simpa only [muBar_two, List.head_cons, List.tail_cons, List.map_cons, List.map_nil,
    List.getLast_cons_cons, List.getLast_singleton, List.dropLast_cons_cons,
    List.dropLast_singleton, List.reverse_singleton, PJetModeXY_zero_one hr] using h1

private theorem cSqrt_conj_norm (σ τ : Sign) :
    star (σ.cSqrt * star τ.cSqrt) * (σ.cSqrt * star τ.cSqrt) = 1 := by
  cases σ <;> cases τ <;> simp

private theorem entCoeff_B01_val (κ : ℤ) (hκ : |κ| = 1) (j : ℤ) (τ σ : Sign) :
    entCoeff 2 (BJetModeOp 2 0 1 κ) (j + κ) j τ σ =
      ((1 / 2 * Real.sqrt (OmegaVal (j + κ) (1 / 4) * OmegaVal j (1 / 4)) *
        (-1 + σ.toReal * OmegaVal j (1 / 4) * sgnPlus j +
          τ.toReal * OmegaVal (j + κ) (1 / 4) * sgnPlus (j + κ)) : ℝ) : ℂ) *
        (σ.cSqrt * star τ.cSqrt) := by
  rw [entCoeff_BJetModeOp_zero_succ (by norm_num) (by norm_num)]
  have hp : stokesPCoeff 1 κ = -2 := by simp [stokesPCoeff_def, hκ]
  have ha : stokesACoeff 1 κ = -2 := by simp [stokesACoeff_def, hκ]
  rw [hp, ha]
  push_cast
  have hσ : (σ.toReal : ℂ) = σ.toComplex := by cases σ <;> simp
  have hτ : (τ.toReal : ℂ) = τ.toComplex := by cases τ <;> simp
  rw [hσ, hτ]
  ring

private theorem entCoeff_B01_prod_real (κ : ℤ) (hκ : |κ| = 1) (j : ℤ) (τ σ : Sign) :
    entCoeff 2 (BJetModeOp 2 0 1 (-κ)) j (j + κ) σ τ *
        entCoeff 2 (BJetModeOp 2 0 1 κ) (j + κ) j τ σ =
      ((OmegaVal (j + κ) (1 / 4) * OmegaVal j (1 / 4) / 4 *
        (-1 + σ.toReal * OmegaVal j (1 / 4) * sgnPlus j +
          τ.toReal * OmegaVal (j + κ) (1 / 4) * sgnPlus (j + κ)) ^ 2 : ℝ) : ℂ) := by
  have hstar := star_entCoeff_BJetModeOp 2 0 1 κ (j + κ) j τ σ
  have hneg : j + κ + -κ = j := by ring
  rw [← hstar, entCoeff_B01_val κ hκ j τ σ, star_mul]
  have hconj : star ((1 / 2 * Real.sqrt (OmegaVal (j + κ) (1 / 4) * OmegaVal j (1 / 4)) *
      (-1 + σ.toReal * OmegaVal j (1 / 4) * sgnPlus j +
        τ.toReal * OmegaVal (j + κ) (1 / 4) * sgnPlus (j + κ)) : ℝ) : ℂ) =
      ((1 / 2 * Real.sqrt (OmegaVal (j + κ) (1 / 4) * OmegaVal j (1 / 4)) *
      (-1 + σ.toReal * OmegaVal j (1 / 4) * sgnPlus j +
        τ.toReal * OmegaVal (j + κ) (1 / 4) * sgnPlus (j + κ)) : ℝ) : ℂ) :=
    Complex.conj_ofReal _
  rw [hconj]
  calc
    (star (σ.cSqrt * star τ.cSqrt) *
        ((1 / 2 * Real.sqrt (OmegaVal (j + κ) (1 / 4) * OmegaVal j (1 / 4)) *
          (-1 + σ.toReal * OmegaVal j (1 / 4) * sgnPlus j +
            τ.toReal * OmegaVal (j + κ) (1 / 4) * sgnPlus (j + κ)) : ℝ) : ℂ)) *
      (((1 / 2 * Real.sqrt (OmegaVal (j + κ) (1 / 4) * OmegaVal j (1 / 4)) *
          (-1 + σ.toReal * OmegaVal j (1 / 4) * sgnPlus j +
            τ.toReal * OmegaVal (j + κ) (1 / 4) * sgnPlus (j + κ)) : ℝ) : ℂ) *
        (σ.cSqrt * star τ.cSqrt))
      = (((1 / 2 * Real.sqrt (OmegaVal (j + κ) (1 / 4) * OmegaVal j (1 / 4)) *
          (-1 + σ.toReal * OmegaVal j (1 / 4) * sgnPlus j +
            τ.toReal * OmegaVal (j + κ) (1 / 4) * sgnPlus (j + κ))) ^ 2 : ℝ) : ℂ) *
          (star (σ.cSqrt * star τ.cSqrt) * (σ.cSqrt * star τ.cSqrt)) := by
            push_cast; ring
    _ = _ := by
      rw [cSqrt_conj_norm, mul_one, mul_pow, mul_pow,
        Real.sq_sqrt (mul_nonneg (OmegaVal_quarter_pos _).le (OmegaVal_quarter_pos _).le)]
      congr 1; ring

theorem sesqForm_B01_P01_diag_formula {r : ℝ} (hr : IsSeparatingRadius 2 r)
    (κ : ℤ) (hκ : |κ| = 1) {j : ℤ} {σ : Sign}
    (hpole : (j, σ) = (0, .neg) ∨ (j, σ) = (2, .pos))
    (hnp1 : (j + κ, Sign.pos) ≠ (0, .neg) ∧ (j + κ, Sign.pos) ≠ (2, .pos))
    (hnp2 : (j + κ, Sign.neg) ≠ (0, .neg) ∧ (j + κ, Sign.neg) ≠ (2, .pos)) :
    sesqForm (BJetModeOp 2 0 1 (-κ) (PJetModeXY 2 r 0 1 κ (inclYX (fEig j σ (1 / 4)))))
        (inclYX (fEig j σ (1 / 4))) =
      ((1 / 2 * OmegaVal j (1 / 4) * OmegaVal (j + κ) (1 / 4) ^ 2 *
        ((-1 + σ.toReal * OmegaVal j (1 / 4) * sgnPlus j) ^ 2 +
          2 * (-1 + σ.toReal * OmegaVal j (1 / 4) * sgnPlus j) * sgnPlus (j + κ) *
            (((j + κ : ℤ) : ℝ) - 1 / 2) +
          OmegaVal (j + κ) (1 / 4) ^ 2) /
        ((((j + κ : ℤ) : ℝ) - 1 / 2) ^ 2 - OmegaVal (j + κ) (1 / 4) ^ 2) : ℝ) : ℂ) := by
  rw [PJetModeXY_zero_one hr, sesqForm_BJetModeOp_calP_single hr,
    entCoeff_B01_prod_real κ hκ, entCoeff_B01_prod_real κ hκ,
    generalResidue_two_left hr hpole hnp1, generalResidue_two_left hr hpole hnp2]
  have hd_pos : omegaVal (j + κ) .pos (1 / 4) - 3 / 4 ≠ 0 :=
    omegaVal_sub_three_fourths_ne_zero hnp1.1 hnp1.2
  have hd_neg : omegaVal (j + κ) .neg (1 / 4) - 3 / 4 ≠ 0 :=
    omegaVal_sub_three_fourths_ne_zero hnp2.1 hnp2.2
  have hsgn2 : sgnPlus (j + κ) ^ 2 = 1 := by
    rw [sgnPlus_def]; split_ifs <;> norm_num
  set y : ℝ := OmegaVal j (1 / 4)
  set x : ℝ := OmegaVal (j + κ) (1 / 4)
  set u : ℝ := -1 + σ.toReal * y * sgnPlus j
  set s : ℝ := sgnPlus (j + κ)
  set d : ℝ := ((j + κ : ℤ) : ℝ) - 1 / 2
  have hsgn2' : s ^ 2 = 1 := hsgn2
  have hwp : omegaVal (j + κ) .pos (1 / 4) - 3 / 4 = d - x := by
    dsimp [d, x]; rw [omegaVal_def, Sign.toReal_pos]; push_cast; ring
  have hwn : omegaVal (j + κ) .neg (1 / 4) - 3 / 4 = d + x := by
    dsimp [d, x]; rw [omegaVal_def, Sign.toReal_neg]; push_cast; ring
  rw [hwp] at hd_pos
  rw [hwn] at hd_neg
  have hreal :
      (x * y / 4 * (u + 1 * x * s) ^ 2) * (d - x)⁻¹ -
        (x * y / 4 * (u + (-1) * x * s) ^ 2) * (d + x)⁻¹ =
      1 / 2 * y * x ^ 2 * (u ^ 2 + 2 * u * s * d + x ^ 2) / (d ^ 2 - x ^ 2) := by
    have hdx2 : d ^ 2 - x ^ 2 ≠ 0 := by
      have : d ^ 2 - x ^ 2 = (d - x) * (d + x) := by ring
      rw [this]; exact mul_ne_zero hd_pos hd_neg
    field_simp [hd_pos, hd_neg, hdx2]
    ring_nf
    rw [hsgn2']
    ring
  dsimp only
  rw [Sign.toReal_pos, Sign.toReal_neg, hwp, hwn]
  change ((x * y / 4 * (u + 1 * x * s) ^ 2 : ℝ) : ℂ) * ((d - x : ℝ) : ℂ)⁻¹ -
      ((x * y / 4 * (u + (-1) * x * s) ^ 2 : ℝ) : ℂ) * ((d + x : ℝ) : ℂ)⁻¹ =
    ((1 / 2 * y * x ^ 2 * (u ^ 2 + 2 * u * s * d + x ^ 2) / (d ^ 2 - x ^ 2) : ℝ) : ℂ)
  rw [← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_sub, hreal]

end Papers.arxiv_2401_14689

end
