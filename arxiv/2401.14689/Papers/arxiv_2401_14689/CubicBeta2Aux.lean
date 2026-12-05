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

import Papers.arxiv_2401_14689.EntanglementEvaluation

/-!
# Auxiliary `β₂` Projector Identities, Mode Splits, Addend Definitions, and `beta2.sum`

Supporting identities for Lemma `lem:beta2` (`PD7.tex` L2082–2161) of `arXiv:2401.14689`:

1. Vanishing of `P₀` on `p = 2` resolvent chains (`beta2.aux1`, `beta2.aux2`).
2. Fourier mode splittings `Psplittano` of `PJetXY 2 r 0 2` and `PJetXY 2 r 1 1`.
3. Two-slot `calPJetTerm` and `calP` matrix elements and mode-support orthogonality helpers.
4. Definitions and `psmirabilis` symmetries of the ten named `β₂` addends `Θ, I, II, IIIa, IIIb,
   IIIc, IIId, IVa, IVb, IVc`, and the decomposition `beta2_sum` of `(kBJetOp 2 r 1 2 f₀⁻, f₂⁺)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_14689

open Complex Filter TauCeti
open scoped Topology ComplexConjugate

/-! ### 1. Projector vanishing identities (`beta2.aux1`, `beta2.aux2`) -/

theorem calPJetTerm_single (r : ℝ) (i n : ℕ) (κ j : ℤ) (σ : Sign) (τs : Fin 0 → Sign)
    (τ₁ : Sign) :
    calPJetTerm r [((i, n), κ)] (by simp) j σ τs τ₁ =
      entCoeff 2 (BJetModeOp 2 i n κ) (j + κ) j τ₁ σ *
        generalResidue 2 r [(j, σ), (j + κ, τ₁)] := by
  rw [calPJetTerm_def]; dsimp only
  have hsn0 : (Fin.snoc (α := fun _ ↦ Sign) τs τ₁) (0 : Fin (0 + 1)) = τ₁ := by
    rw [show (0 : Fin (0 + 1)) = Fin.last 0 from rfl, Fin.snoc_last]
  have hp0 : (∏ m : Fin 0, (τs m).toComplex) = 1 := Fin.prod_univ_zero _
  have hp1 : (∏ m : Fin 1, entCoeff 2
      (BJetModeOp 2 [((i, n), κ)].reverse[m.1].1.1 [((i, n), κ)].reverse[m.1].1.2
        [((i, n), κ)].reverse[m.1].2)
      (modeJetPrefix j [((i, n), κ)] (m.1 + 1)) (modeJetPrefix j [((i, n), κ)] m.1)
      (Equiv.piCongrLeft' (fun _ ↦ Sign) (finCongr (by decide : 0 + 1 = 1)) (Fin.snoc τs τ₁) m)
      (sigAt σ (Equiv.piCongrLeft' (fun _ ↦ Sign) (finCongr (by decide : 0 + 1 = 1))
        (Fin.snoc τs τ₁)) m.1)) = entCoeff 2 (BJetModeOp 2 i n κ) (j + κ) j τ₁ σ := by
    rw [Fin.prod_univ_one]; simp [modeJetPrefix_def, sigAt_zero, hsn0]
  have hres : ((j, σ) :: List.ofFn fun m : Fin 1 ↦
      (modeJetPrefix j [((i, n), κ)] (m.1 + 1),
        Equiv.piCongrLeft' (fun _ ↦ Sign) (finCongr (by decide : 0 + 1 = 1))
          (Fin.snoc τs τ₁) m)) = [(j, σ), (j + κ, τ₁)] := by
    rw [List.ofFn_succ, List.ofFn_zero]; simp [modeJetPrefix_def, hsn0]
  exact congrArg₂ (· * ·) ((congrArg₂ (· * ·) hp0 hp1).trans (one_mul _))
    (congrArg (generalResidue 2 r) hres)

private theorem calPJetTerm_single_eq_zero {r : ℝ} (hr : IsSeparatingRadius 2 r)
    (i n : ℕ) (κ j : ℤ) (σ σLast : Sign)
    (hj : (j, σ) = (0, .neg) ∨ (j, σ) = (2, .pos))
    (hjκ : (j + κ, σLast) = (0, .neg) ∨ (j + κ, σLast) = (2, .pos))
    (τs : Fin 0 → Sign) :
    calPJetTerm r [((i, n), κ)] (by simp) j σ τs σLast = 0 := by
  rw [calPJetTerm_single, generalResidue_two_both_pole hr hj hjκ, mul_zero]

private theorem P0_Y_calP_single_eq_zero {r : ℝ} (hr : IsSeparatingRadius 2 r)
    (i n : ℕ) (κ : ℤ) {j : ℤ} {σ : Sign}
    (hj : (j, σ) = (0, .neg) ∨ (j, σ) = (2, .pos)) :
    P0_Y 2 r (calP 2 r [BJetModeOp 2 i n κ] (inclYX (fEig j σ (1 / 4)))) = 0 := by
  have hP := P0_Y_calP_BJetModeOp_fEig hr [((i, n), κ)] (by simp) j σ
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hP
  rw [hP]; split_ifs with h0 h2
  · rw [neg_eq_zero]
    exact Finset.sum_eq_zero fun τs _ ↦ by
      rw [calPJetTerm_single_eq_zero hr i n κ j σ .neg hj (Or.inl (Prod.ext h0 rfl)), zero_smul]
  · exact Finset.sum_eq_zero fun τs _ ↦ by
      rw [calPJetTerm_single_eq_zero hr i n κ j σ .pos hj (Or.inr (Prod.ext h2 rfl)), zero_smul]
  · rfl

/-- Identity (`beta2.aux1`, `PD7.tex` L2089): `P₀` annihilates single-slot `\mathcal{B}_{0,2}`
resolvent chains on `(2, +)` and `(0, -)`. -/
theorem beta2_aux1 {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    P0_Y 2 r (calP 2 r [BJetModeOp 2 0 2 (-2)] (inclYX (fEig 2 .pos (1 / 4)))) = 0 ∧
    P0_Y 2 r (calP 2 r [BJetModeOp 2 0 2 0] (inclYX (fEig 2 .pos (1 / 4)))) = 0 ∧
    P0_Y 2 r (calP 2 r [BJetModeOp 2 0 2 2] (inclYX (fEig 0 .neg (1 / 4)))) = 0 ∧
    P0_Y 2 r (calP 2 r [BJetModeOp 2 0 2 0] (inclYX (fEig 0 .neg (1 / 4)))) = 0 :=
  ⟨P0_Y_calP_single_eq_zero hr 0 2 (-2) (Or.inr rfl),
   P0_Y_calP_single_eq_zero hr 0 2 0 (Or.inr rfl),
   P0_Y_calP_single_eq_zero hr 0 2 2 (Or.inl rfl),
   P0_Y_calP_single_eq_zero hr 0 2 0 (Or.inl rfl)⟩

/-- Identity (`beta2.aux2`, `PD7.tex` L2091): for `(j, σ) ∈ {(0, -), (2, +)}` and `κ = ±1`,
`P₀` annihilates `\mathcal{P}[\mathcal{B}_{1,1}^{[\kappa]}] f_j^\sigma`,
`\mathcal{P}[\mathcal{B}_{0,1}^{[\kappa]}, \mathcal{B}_{1,0}^{[0]}] f_j^\sigma`, and
`\mathcal{P}[\mathcal{B}_{1,0}^{[0]}, \mathcal{B}_{0,1}^{[\kappa]}] f_j^\sigma`. -/
theorem beta2_aux2 {r : ℝ} (hr : IsSeparatingRadius 2 r) {j : ℤ} {σ : Sign}
    (hj : (j, σ) = (0, .neg) ∨ (j, σ) = (2, .pos)) {κ : ℤ} (hκ : κ = -1 ∨ κ = 1) :
    P0_Y 2 r (calP 2 r [BJetModeOp 2 1 1 κ] (inclYX (fEig j σ (1 / 4)))) = 0 ∧
    P0_Y 2 r (calP 2 r [BJetModeOp 2 0 1 κ, BJetModeOp 2 1 0 0]
      (inclYX (fEig j σ (1 / 4)))) = 0 ∧
    P0_Y 2 r (calP 2 r [BJetModeOp 2 1 0 0, BJetModeOp 2 0 1 κ]
      (inclYX (fEig j σ (1 / 4)))) = 0 := by
  have hne : j + κ ≠ 0 ∧ j + κ ≠ 2 := by
    rcases hj with h | h <;> obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h <;>
      rcases hκ with rfl | rfl <;> decide
  refine ⟨?_, ?_, ?_⟩
  · simpa using (P0_Y_calP_BJetModeOp_fEig hr [((1, 1), κ)] (by simp) j σ).trans
      (by simp [hne.1, hne.2])
  · simpa using (P0_Y_calP_BJetModeOp_fEig hr [((0, 1), κ), ((1, 0), 0)] (by simp) j σ).trans
      (by simp [hne.1, hne.2])
  · simpa using (P0_Y_calP_BJetModeOp_fEig hr [((1, 0), 0), ((0, 1), κ)] (by simp) j σ).trans
      (by simp [hne.1, hne.2])

/-! ### 2. Harmonic mode splittings (`Psplittano`) of `P_{0,2}` and `P_{1,1}` -/

private theorem calP_two_add {r : ℝ} (hr : IsSeparatingRadius 2 r)
    (A₁ A₂ B₁ B₂ : YSpace →L[ℂ] XSpace) :
    calP 2 r [A₁ + A₂, B₁ + B₂] =
      calP 2 r [A₁, B₁] + calP 2 r [A₁, B₂] + calP 2 r [A₂, B₁] + calP 2 r [A₂, B₂] := by
  have h1 := calP_slot_add hr [] [B₁ + B₂] A₁ A₂
  have h2 := calP_slot_add hr [A₁] [] B₁ B₂
  have h3 := calP_slot_add hr [A₂] [] B₁ B₂
  simp only [List.nil_append, List.cons_append] at h1 h2 h3; rw [h1, h2, h3]; abel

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

private theorem PJetXY_zero_two_raw {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    PJetXY 2 r 0 2 =
      (calP 2 r [BJetModeOp 2 0 2 (-2)] +
        calP 2 r [BJetModeOp 2 0 1 (-1), BJetModeOp 2 0 1 (-1)]) +
      (calP 2 r [BJetModeOp 2 0 2 0] +
        calP 2 r [BJetModeOp 2 0 1 (-1), BJetModeOp 2 0 1 1] +
        calP 2 r [BJetModeOp 2 0 1 1, BJetModeOp 2 0 1 (-1)]) +
      (calP 2 r [BJetModeOp 2 0 2 2] +
        calP 2 r [BJetModeOp 2 0 1 1, BJetModeOp 2 0 1 1]) := by
  have h1 := calP_slot_add hr [] [] (BJetModeOp 2 0 2 (-2) + BJetModeOp 2 0 2 0)
    (BJetModeOp 2 0 2 2)
  have h2 := calP_slot_add hr [] [] (BJetModeOp 2 0 2 (-2)) (BJetModeOp 2 0 2 0)
  simp only [List.nil_append] at h1 h2
  rw [PJetXY_zero_two, BJetOp_zero_two_eq, BJetOp_zero_one_eq, h1, h2, calP_two_add hr]; abel

theorem PJetModeXY_zero_two_neg_two {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    PJetModeXY 2 r 0 2 (-2) = calP 2 r [BJetModeOp 2 0 2 (-2)] +
      calP 2 r [BJetModeOp 2 0 1 (-1), BJetModeOp 2 0 1 (-1)] := by
  rw [PJetModeXY_def, PJetXY_zero_two_raw hr]
  simp [fourierHarmonicPartXY_add, fourierHarmonicPartXY_calP_one hr,
    fourierHarmonicPartXY_calP_two hr]

theorem PJetModeXY_zero_two_zero {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    PJetModeXY 2 r 0 2 0 = calP 2 r [BJetModeOp 2 0 2 0] +
      calP 2 r [BJetModeOp 2 0 1 (-1), BJetModeOp 2 0 1 1] +
      calP 2 r [BJetModeOp 2 0 1 1, BJetModeOp 2 0 1 (-1)] := by
  rw [PJetModeXY_def, PJetXY_zero_two_raw hr]
  simp [fourierHarmonicPartXY_add, fourierHarmonicPartXY_calP_one hr,
    fourierHarmonicPartXY_calP_two hr]

theorem PJetModeXY_zero_two_two {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    PJetModeXY 2 r 0 2 2 = calP 2 r [BJetModeOp 2 0 2 2] +
      calP 2 r [BJetModeOp 2 0 1 1, BJetModeOp 2 0 1 1] := by
  rw [PJetModeXY_def, PJetXY_zero_two_raw hr]
  simp [fourierHarmonicPartXY_add, fourierHarmonicPartXY_calP_one hr,
    fourierHarmonicPartXY_calP_two hr]

/-- Harmonic splitting (`Psplittano`, `PD7.tex` L2126) of `P_{0,2}`. -/
theorem PJetXY_zero_two_eq {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    PJetXY 2 r 0 2 = PJetModeXY 2 r 0 2 (-2) + PJetModeXY 2 r 0 2 0 + PJetModeXY 2 r 0 2 2 := by
  rw [PJetModeXY_zero_two_neg_two hr, PJetModeXY_zero_two_zero hr, PJetModeXY_zero_two_two hr,
    PJetXY_zero_two_raw hr]

private theorem PJetXY_one_one_raw {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    PJetXY 2 r 1 1 =
      (calP 2 r [BJetModeOp 2 1 1 (-1)] + calP 2 r [BJetModeOp 2 0 1 (-1), BJetModeOp 2 1 0 0] +
        calP 2 r [BJetModeOp 2 1 0 0, BJetModeOp 2 0 1 (-1)]) +
      (calP 2 r [BJetModeOp 2 1 1 1] + calP 2 r [BJetModeOp 2 0 1 1, BJetModeOp 2 1 0 0] +
        calP 2 r [BJetModeOp 2 1 0 0, BJetModeOp 2 0 1 1]) := by
  have h1 := calP_slot_add hr [] [] (BJetModeOp 2 1 1 (-1)) (BJetModeOp 2 1 1 1)
  have h2 := calP_slot_add hr [BJetModeOp 2 1 0 0] [] (BJetModeOp 2 0 1 (-1)) (BJetModeOp 2 0 1 1)
  have h3 := calP_slot_add hr [] [BJetModeOp 2 1 0 0] (BJetModeOp 2 0 1 (-1)) (BJetModeOp 2 0 1 1)
  simp only [List.nil_append, List.cons_append] at h1 h2 h3
  rw [PJetXY_one_one, BJetOp_one_one_eq, BJetOp_zero_one_eq, ← BJetModeOp_one_zero_zero 2,
    h1, h2, h3]; abel

theorem PJetModeXY_one_one_neg {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    PJetModeXY 2 r 1 1 (-1) = calP 2 r [BJetModeOp 2 1 1 (-1)] +
      calP 2 r [BJetModeOp 2 0 1 (-1), BJetModeOp 2 1 0 0] +
      calP 2 r [BJetModeOp 2 1 0 0, BJetModeOp 2 0 1 (-1)] := by
  rw [PJetModeXY_def, PJetXY_one_one_raw hr]
  simp [fourierHarmonicPartXY_add, fourierHarmonicPartXY_calP_one hr,
    fourierHarmonicPartXY_calP_two hr]

theorem PJetModeXY_one_one_pos {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    PJetModeXY 2 r 1 1 1 = calP 2 r [BJetModeOp 2 1 1 1] +
      calP 2 r [BJetModeOp 2 0 1 1, BJetModeOp 2 1 0 0] +
      calP 2 r [BJetModeOp 2 1 0 0, BJetModeOp 2 0 1 1] := by
  rw [PJetModeXY_def, PJetXY_one_one_raw hr]
  simp [fourierHarmonicPartXY_add, fourierHarmonicPartXY_calP_one hr,
    fourierHarmonicPartXY_calP_two hr]

/-- Harmonic splitting (`Psplittano`, `PD7.tex` L2127) of `P_{1,1}`. -/
theorem PJetXY_one_one_eq {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    PJetXY 2 r 1 1 = PJetModeXY 2 r 1 1 (-1) + PJetModeXY 2 r 1 1 1 := by
  rw [PJetModeXY_one_one_neg hr, PJetModeXY_one_one_pos hr, PJetXY_one_one_raw hr]

/-! ### 3. Two-slot `calPJetTerm` and `calP` forms, and mode-support orthogonality -/

theorem sesqForm_sum_left {ι : Type*} (S : Finset ι) (f : ι → XSpace) (g : XSpace) :
    sesqForm (∑ x ∈ S, f x) g = ∑ x ∈ S, sesqForm (f x) g := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => rw [Finset.sum_insert ha, sesqForm_add_left, ih, Finset.sum_insert ha]

theorem sesqForm_sum_right {ι : Type*} (S : Finset ι) (f : XSpace) (g : ι → XSpace) :
    sesqForm f (∑ x ∈ S, g x) = ∑ x ∈ S, sesqForm f (g x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => rw [Finset.sum_insert ha, sesqForm_add_right, ih, Finset.sum_insert ha]

theorem calPJetTerm_double (r : ℝ) (i₂ n₂ : ℕ) (κ₂ : ℤ) (i₃ n₃ : ℕ) (κ₃ : ℤ)
    (j : ℤ) (σ : Sign) (τs : Fin 1 → Sign) (τ₂ : Sign) :
    calPJetTerm r [((i₂, n₂), κ₂), ((i₃, n₃), κ₃)] (by simp) j σ τs τ₂ =
      (τs 0).toComplex *
        (entCoeff 2 (BJetModeOp 2 i₃ n₃ κ₃) (j + κ₃) j (τs 0) σ *
          entCoeff 2 (BJetModeOp 2 i₂ n₂ κ₂) ((j + κ₃) + κ₂) (j + κ₃) τ₂ (τs 0)) *
        generalResidue 2 r [(j, σ), (j + κ₃, τs 0), ((j + κ₃) + κ₂, τ₂)] := by
  rw [calPJetTerm_def]; dsimp only
  have hsn0 : (Fin.snoc (α := fun _ ↦ Sign) τs τ₂) (0 : Fin (1 + 1)) = τs 0 := by
    rw [show (0 : Fin (1 + 1)) = (0 : Fin 1).castSucc from rfl, Fin.snoc_castSucc]
  have hsn1 : (Fin.snoc (α := fun _ ↦ Sign) τs τ₂) (1 : Fin (1 + 1)) = τ₂ := by
    rw [show (1 : Fin (1 + 1)) = Fin.last 1 from rfl, Fin.snoc_last]
  have hp1 : (∏ m : Fin 1, (τs m).toComplex) = (τs 0).toComplex := Fin.prod_univ_one _
  have hp2 : (∏ m : Fin 2, entCoeff 2
      (BJetModeOp 2 [((i₂, n₂), κ₂), ((i₃, n₃), κ₃)].reverse[m.1].1.1
        [((i₂, n₂), κ₂), ((i₃, n₃), κ₃)].reverse[m.1].1.2
        [((i₂, n₂), κ₂), ((i₃, n₃), κ₃)].reverse[m.1].2)
      (modeJetPrefix j [((i₂, n₂), κ₂), ((i₃, n₃), κ₃)] (m.1 + 1))
      (modeJetPrefix j [((i₂, n₂), κ₂), ((i₃, n₃), κ₃)] m.1)
      (Equiv.piCongrLeft' (fun _ ↦ Sign) (finCongr (by decide : 1 + 1 = 2)) (Fin.snoc τs τ₂) m)
      (sigAt σ (Equiv.piCongrLeft' (fun _ ↦ Sign) (finCongr (by decide : 1 + 1 = 2))
        (Fin.snoc τs τ₂)) m.1)) =
      entCoeff 2 (BJetModeOp 2 i₃ n₃ κ₃) (j + κ₃) j (τs 0) σ *
        entCoeff 2 (BJetModeOp 2 i₂ n₂ κ₂) ((j + κ₃) + κ₂) (j + κ₃) τ₂ (τs 0) := by
    rw [Fin.prod_univ_two]
    simp [modeJetPrefix_def, sigAt_zero, sigAt_succ_lt, hsn0, hsn1, add_assoc]
  have hres : ((j, σ) :: List.ofFn fun m : Fin 2 ↦
      (modeJetPrefix j [((i₂, n₂), κ₂), ((i₃, n₃), κ₃)] (m.1 + 1),
        Equiv.piCongrLeft' (fun _ ↦ Sign) (finCongr (by decide : 1 + 1 = 2))
          (Fin.snoc τs τ₂) m)) = [(j, σ), (j + κ₃, τs 0), ((j + κ₃) + κ₂, τ₂)] := by
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
    simp [modeJetPrefix_def, hsn0, hsn1, add_assoc]
  exact congrArg₂ (· * ·) (congrArg₂ (· * ·) hp1 hp2) (congrArg (generalResidue 2 r) hres)

theorem sesqForm_BJetModeOp_calP_double {r : ℝ} (hr : IsSeparatingRadius 2 r)
    (i₁ n₁ : ℕ) (κ₁ : ℤ) (i₂ n₂ : ℕ) (κ₂ : ℤ) (i₃ n₃ : ℕ) (κ₃ : ℤ)
    (j j' : ℤ) (σ σ' : Sign) :
    sesqForm
        (BJetModeOp 2 i₁ n₁ κ₁
          (calP 2 r [BJetModeOp 2 i₂ n₂ κ₂, BJetModeOp 2 i₃ n₃ κ₃]
            (inclYX (fEig j σ (1 / 4)))))
        (inclYX (fEig j' σ' (1 / 4))) =
      ∑ τ₁ : Sign, ∑ τ₂ : Sign,
        τ₁.toComplex * τ₂.toComplex *
          entCoeff 2 (BJetModeOp 2 i₁ n₁ κ₁) j' ((j + κ₃) + κ₂) σ' τ₂ *
          entCoeff 2 (BJetModeOp 2 i₂ n₂ κ₂) ((j + κ₃) + κ₂) (j + κ₃) τ₂ τ₁ *
          entCoeff 2 (BJetModeOp 2 i₃ n₃ κ₃) (j + κ₃) j τ₁ σ *
          generalResidue 2 r [(j, σ), (j + κ₃, τ₁), ((j + κ₃) + κ₂, τ₂)] := by
  have hcal := calP_BJetModeOp_fEig_two hr [((i₂, n₂), κ₂), ((i₃, n₃), κ₃)] (by simp) j σ
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hcal
  rw [hcal, map_sum, sesqForm_sum_left]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) Sign) _ _ fun τs ↦ ?_
  rw [map_sum, sesqForm_sum_left]
  refine Finset.sum_congr rfl fun τ₂ _ ↦ ?_
  rw [map_smul, sesqForm_smul_left, calPJetTerm_double]
  have hent : sesqForm (BJetModeOp 2 i₁ n₁ κ₁ (fEig (j + (κ₂ + κ₃)) τ₂ (1 / 4)))
      (inclYX (fEig j' σ' (1 / 4))) =
      entCoeff 2 (BJetModeOp 2 i₁ n₁ κ₁) j' ((j + κ₃) + κ₂) σ' τ₂ := by
    rw [show j + (κ₂ + κ₃) = (j + κ₃) + κ₂ by ring, entCoeff_def, entCoeffAt_def, muBar_two]
  rw [hent, show Equiv.funUnique (Fin 1) Sign τs = τs 0 from rfl]; ring

private theorem coeff_calP_one_ne_zero {r : ℝ} (hr : IsSeparatingRadius 2 r)
    (i n : ℕ) (κ j m : ℤ) (σ : Sign) (hm : m ≠ j + κ) :
    (calP 2 r [BJetModeOp 2 i n κ] (inclYX (fEig j σ (1 / 4)))).coeff m = 0 := by
  have h := calP_BJetModeOp_fEig_two hr [((i, n), κ)] (by simp) j σ
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
  rw [h, CircleSobolev.coeff_sum, Finset.sum_apply]
  exact Finset.sum_eq_zero fun _ _ ↦ by
    rw [CircleSobolev.coeff_sum, Finset.sum_apply]
    exact Finset.sum_eq_zero fun _ _ ↦ by simp [CircleSobolev.coeff_smul, Pi.smul_apply, hm]

private theorem coeff_one_sub_P0_Y_calP_ne_zero {r : ℝ}
    (hr : IsSeparatingRadius 2 r) (ls : List ((ℕ × ℕ) × ℤ)) (hne : ls ≠ [])
    (j m : ℤ) (σ : Sign) (hm : m ≠ j + (ls.map Prod.snd).sum) :
    ((1 - P0_Y 2 r) (calP 2 r (ls.map fun x ↦ BJetModeOp 2 x.1.1 x.1.2 x.2)
      (inclYX (fEig j σ (1 / 4))))).coeff m = 0 := by
  rw [one_sub_P0_Y_calP_BJetModeOp_fEig hr ls hne j σ]
  split_ifs with h0 h2
  · simp [CircleSobolev.coeff_sum, CircleSobolev.coeff_smul, Pi.smul_apply, show m ≠ 0 by omega]
  · simp [CircleSobolev.coeff_neg, Pi.neg_apply, CircleSobolev.coeff_sum,
      CircleSobolev.coeff_smul, Pi.smul_apply, show m ≠ 2 by omega]
  · rw [calP_BJetModeOp_fEig_two hr ls hne j σ, CircleSobolev.coeff_sum, Finset.sum_apply]
    exact Finset.sum_eq_zero fun _ _ ↦ by
      rw [CircleSobolev.coeff_sum, Finset.sum_apply]
      exact Finset.sum_eq_zero fun _ _ ↦ by simp [CircleSobolev.coeff_smul, Pi.smul_apply, hm]

private theorem coeff_one_sub_P0_Y_calP_one {r : ℝ} (hr : IsSeparatingRadius 2 r)
    (i₁ n₁ : ℕ) (κ₁ j m : ℤ) (σ : Sign) (hm : m ≠ j + κ₁) :
    ((1 - P0_Y 2 r) (calP 2 r [BJetModeOp 2 i₁ n₁ κ₁]
      (inclYX (fEig j σ (1 / 4))))).coeff m = 0 := by
  simpa using coeff_one_sub_P0_Y_calP_ne_zero hr [((i₁, n₁), κ₁)] (by simp) j m σ (by simpa)

private theorem coeff_one_sub_P0_Y_calP_two {r : ℝ} (hr : IsSeparatingRadius 2 r)
    (i₁ n₁ : ℕ) (κ₁ : ℤ) (i₂ n₂ : ℕ) (κ₂ j m : ℤ) (σ : Sign) (hm : m ≠ j + (κ₁ + κ₂)) :
    ((1 - P0_Y 2 r) (calP 2 r [BJetModeOp 2 i₁ n₁ κ₁, BJetModeOp 2 i₂ n₂ κ₂]
      (inclYX (fEig j σ (1 / 4))))).coeff m = 0 := by
  simpa using coeff_one_sub_P0_Y_calP_ne_zero hr [((i₁, n₁), κ₁), ((i₂, n₂), κ₂)]
    (by simp) j m σ (by simpa)

private theorem sesqForm_BJetModeOp_left_mode_eq_zero (i n : ℕ) (κ k j' : ℤ) (σ' : Sign)
    {u : YSpace} (hu : ∀ m : ℤ, m ≠ k → u.coeff m = 0) (hk : j' ≠ k + κ) :
    sesqForm (BJetModeOp 2 i n κ u) (inclYX (fEig j' σ' (1 / 4))) = 0 := by
  have hus : u = CircleSobolev.single k (u.coeff k) :=
    CircleSobolev.ext <| funext fun m ↦ by by_cases hm : m = k <;> simp [hm, hu m]
  rw [hus, sesqForm_eq_tsum, tsum_eq_single j']
  · simp [(isModeShift_BJetModeOp 2 i n κ).coeff_eq_zero _ hk]
  · intro m hm; simp [hm]

private theorem sesqForm_BJetModeOp_right_mode_eq_zero (i n : ℕ) (κ j k : ℤ) (σ : Sign)
    {u : YSpace} (hu : ∀ m : ℤ, m ≠ k → u.coeff m = 0) (hk : k ≠ j + κ) :
    sesqForm (BJetModeOp 2 i n κ (fEig j σ (1 / 4))) (inclYX u) = 0 := by
  rw [sesqForm_eq_tsum]; refine (tsum_congr fun m ↦ ?_).trans tsum_zero
  by_cases hm : m = k
  · subst hm
    have h0 := (isModeShift_BJetModeOp 2 i n κ).coeff_eq_zero (fEigVec j σ (1 / 4)) hk
    rw [← fEig_def] at h0; rw [h0]; simp
  · rw [coeff_inclYX, hu m hm]; simp

private theorem coeff_one_sub_P0_Y_PJetModeXY_one_one {r : ℝ} (hr : IsSeparatingRadius 2 r)
    {κ : ℤ} (hκ : κ = -1 ∨ κ = 1) (j m : ℤ) (σ : Sign) (hm : m ≠ j + κ) :
    ((1 - P0_Y 2 r) (PJetModeXY 2 r 1 1 κ (inclYX (fEig j σ (1 / 4))))).coeff m = 0 := by
  rcases hκ with rfl | rfl
  · rw [PJetModeXY_one_one_neg hr]
    simp only [add_apply, map_add, CircleSobolev.coeff_add, Pi.add_apply]
    rw [coeff_one_sub_P0_Y_calP_one hr 1 1 (-1) j m σ hm,
      coeff_one_sub_P0_Y_calP_two hr 0 1 (-1) 1 0 0 j m σ (by simpa using hm),
      coeff_one_sub_P0_Y_calP_two hr 1 0 0 0 1 (-1) j m σ (by simpa using hm), add_zero, add_zero]
  · rw [PJetModeXY_one_one_pos hr]
    simp only [add_apply, map_add, CircleSobolev.coeff_add, Pi.add_apply]
    rw [coeff_one_sub_P0_Y_calP_one hr 1 1 1 j m σ hm,
      coeff_one_sub_P0_Y_calP_two hr 0 1 1 1 0 0 j m σ (by simpa using hm),
      coeff_one_sub_P0_Y_calP_two hr 1 0 0 0 1 1 j m σ (by simpa using hm), add_zero, add_zero]

private theorem coeff_one_sub_P0_Y_PJetModeXY_zero_two {r : ℝ} (hr : IsSeparatingRadius 2 r)
    {κ : ℤ} (hκ : κ = -2 ∨ κ = 0 ∨ κ = 2) (j m : ℤ) (σ : Sign) (hm : m ≠ j + κ) :
    ((1 - P0_Y 2 r) (PJetModeXY 2 r 0 2 κ (inclYX (fEig j σ (1 / 4))))).coeff m = 0 := by
  rcases hκ with rfl | rfl | rfl
  · rw [PJetModeXY_zero_two_neg_two hr]
    simp only [add_apply, map_add, CircleSobolev.coeff_add, Pi.add_apply]
    rw [coeff_one_sub_P0_Y_calP_one hr 0 2 (-2) j m σ hm,
      coeff_one_sub_P0_Y_calP_two hr 0 1 (-1) 0 1 (-1) j m σ (by omega), add_zero]
  · rw [PJetModeXY_zero_two_zero hr]
    simp only [add_apply, map_add, CircleSobolev.coeff_add, Pi.add_apply]
    rw [coeff_one_sub_P0_Y_calP_one hr 0 2 0 j m σ hm,
      coeff_one_sub_P0_Y_calP_two hr 0 1 (-1) 0 1 1 j m σ (by omega),
      coeff_one_sub_P0_Y_calP_two hr 0 1 1 0 1 (-1) j m σ (by omega), add_zero, add_zero]
  · rw [PJetModeXY_zero_two_two hr]
    simp only [add_apply, map_add, CircleSobolev.coeff_add, Pi.add_apply]
    rw [coeff_one_sub_P0_Y_calP_one hr 0 2 2 j m σ hm,
      coeff_one_sub_P0_Y_calP_two hr 0 1 1 0 1 1 j m σ (by omega), add_zero]

private theorem one_sub_P0_Y_PJetModeXY_one_one {r : ℝ} (hr : IsSeparatingRadius 2 r)
    {j : ℤ} {σ : Sign} (hj : (j, σ) = (0, .neg) ∨ (j, σ) = (2, .pos))
    {κ : ℤ} (hκ : κ = -1 ∨ κ = 1) :
    (1 - P0_Y 2 r) (PJetModeXY 2 r 1 1 κ (inclYX (fEig j σ (1 / 4)))) =
      PJetModeXY 2 r 1 1 κ (inclYX (fEig j σ (1 / 4))) := by
  have ha := beta2_aux2 hr hj hκ
  rcases hκ with rfl | rfl
  · rw [PJetModeXY_one_one_neg hr, sub_apply, one_apply_eq_self, add_apply, add_apply,
      map_add, map_add, ha.1, ha.2.1, ha.2.2, add_zero, add_zero, sub_zero]
  · rw [PJetModeXY_one_one_pos hr, sub_apply, one_apply_eq_self, add_apply, add_apply,
      map_add, map_add, ha.1, ha.2.1, ha.2.2, add_zero, add_zero, sub_zero]

/-! ### 4. Ten named `β₂` addends (`addendsbeta2`), symmetries, and `beta2.sum` -/

/-- Cubic addend `Θ = (\mathcal{B}_{1,2}^{[+2]} f₀⁻, f₂⁺)` (`PD7.tex` L2102). -/
def beta2TermTheta : ℂ :=
  sesqForm (BJetModeOp 2 1 2 2 (fEig 0 .neg (1 / 4))) (inclYX (fEig 2 .pos (1 / 4)))
theorem beta2TermTheta_def : beta2TermTheta =
    sesqForm (BJetModeOp 2 1 2 2 (fEig 0 .neg (1 / 4))) (inclYX (fEig 2 .pos (1 / 4))) := by rfl

/-- Cubic addend `I = (\mathcal{B}_{1,1}^{[+1]} \mathcal{P}[\mathcal{B}_{0,1}^{[+1]}] f₀⁻,
f₂⁺)` (`PD7.tex` L2103). -/
def beta2TermI (r : ℝ) : ℂ := sesqForm (BJetModeOp 2 1 1 1
  (calP 2 r [BJetModeOp 2 0 1 1] (inclYX (fEig 0 .neg (1 / 4))))) (inclYX (fEig 2 .pos (1 / 4)))
theorem beta2TermI_def (r : ℝ) : beta2TermI r = sesqForm (BJetModeOp 2 1 1 1
  (calP 2 r [BJetModeOp 2 0 1 1] (inclYX (fEig 0 .neg (1 / 4)))))
  (inclYX (fEig 2 .pos (1 / 4))) := by rfl

/-- Cubic addend `II = (\mathcal{B}_{0,2}^{[+2]} \mathcal{P}[\mathcal{B}_{1,0}^{[0]}] f₀⁻,
f₂⁺)` (`PD7.tex` L2104). -/
def beta2TermII (r : ℝ) : ℂ := sesqForm (BJetModeOp 2 0 2 2
  (calP 2 r [BJetModeOp 2 1 0 0] (inclYX (fEig 0 .neg (1 / 4))))) (inclYX (fEig 2 .pos (1 / 4)))
theorem beta2TermII_def (r : ℝ) : beta2TermII r = sesqForm (BJetModeOp 2 0 2 2
  (calP 2 r [BJetModeOp 2 1 0 0] (inclYX (fEig 0 .neg (1 / 4)))))
  (inclYX (fEig 2 .pos (1 / 4))) := by rfl

/-- Cubic addend `IIIa = (\mathcal{B}_{0,1}^{[+1]} \mathcal{P}[\mathcal{B}_{1,1}^{[+1]}] f₀⁻,
f₂⁺)` (`PD7.tex` L2105). -/
def beta2TermIIIa (r : ℝ) : ℂ := sesqForm (BJetModeOp 2 0 1 1
  (calP 2 r [BJetModeOp 2 1 1 1] (inclYX (fEig 0 .neg (1 / 4))))) (inclYX (fEig 2 .pos (1 / 4)))
theorem beta2TermIIIa_def (r : ℝ) : beta2TermIIIa r = sesqForm (BJetModeOp 2 0 1 1
  (calP 2 r [BJetModeOp 2 1 1 1] (inclYX (fEig 0 .neg (1 / 4)))))
  (inclYX (fEig 2 .pos (1 / 4))) := by rfl

/-- Cubic addend `IIIb = (\mathcal{B}_{0,1}^{[+1]} \mathcal{P}[\mathcal{B}_{1,0}^{[0]},
\mathcal{B}_{0,1}^{[+1]}] f₀⁻, f₂⁺)` (`PD7.tex` L2107). -/
def beta2TermIIIb (r : ℝ) : ℂ := sesqForm (BJetModeOp 2 0 1 1 (calP 2 r
  [BJetModeOp 2 1 0 0, BJetModeOp 2 0 1 1] (inclYX (fEig 0 .neg (1 / 4)))))
  (inclYX (fEig 2 .pos (1 / 4)))
theorem beta2TermIIIb_def (r : ℝ) : beta2TermIIIb r = sesqForm (BJetModeOp 2 0 1 1 (calP 2 r
  [BJetModeOp 2 1 0 0, BJetModeOp 2 0 1 1] (inclYX (fEig 0 .neg (1 / 4)))))
  (inclYX (fEig 2 .pos (1 / 4))) := by rfl

/-- Cubic addend `IIIc = (\mathcal{B}_{1,0}^{[0]} f₀⁻, (1 - P₀)
\mathcal{P}[\mathcal{B}_{0,1}^{[-1]}, \mathcal{B}_{0,1}^{[-1]}] f₂⁺)` (`PD7.tex` L2109). -/
def beta2TermIIIc (r : ℝ) : ℂ := sesqForm (BJetModeOp 2 1 0 0 (fEig 0 .neg (1 / 4))) (inclYX
  ((1 - P0_Y 2 r) (calP 2 r [BJetModeOp 2 0 1 (-1), BJetModeOp 2 0 1 (-1)]
    (inclYX (fEig 2 .pos (1 / 4))))))
theorem beta2TermIIIc_def (r : ℝ) : beta2TermIIIc r = sesqForm
  (BJetModeOp 2 1 0 0 (fEig 0 .neg (1 / 4))) (inclYX ((1 - P0_Y 2 r) (calP 2 r
    [BJetModeOp 2 0 1 (-1), BJetModeOp 2 0 1 (-1)] (inclYX (fEig 2 .pos (1 / 4)))))) := by rfl

/-- Cubic addend `IIId = (\mathcal{B}_{0,1}^{[+1]} \mathcal{P}[\mathcal{B}_{0,1}^{[+1]},
\mathcal{B}_{1,0}^{[0]}] f₀⁻, f₂⁺)` (`PD7.tex` L2112). -/
def beta2TermIIId (r : ℝ) : ℂ := sesqForm (BJetModeOp 2 0 1 1 (calP 2 r
  [BJetModeOp 2 0 1 1, BJetModeOp 2 1 0 0] (inclYX (fEig 0 .neg (1 / 4)))))
  (inclYX (fEig 2 .pos (1 / 4)))
theorem beta2TermIIId_def (r : ℝ) : beta2TermIIId r = sesqForm (BJetModeOp 2 0 1 1 (calP 2 r
  [BJetModeOp 2 0 1 1, BJetModeOp 2 1 0 0] (inclYX (fEig 0 .neg (1 / 4)))))
  (inclYX (fEig 2 .pos (1 / 4))) := by rfl

/-- Cubic addend `IVa = (\mathcal{B}_{1,0}^{[0]} (1 - P₀) \mathcal{P}[\mathcal{B}_{0,2}^{[+2]}]
f₀⁻, f₂⁺)` (`PD7.tex` L2115). -/
def beta2TermIVa (r : ℝ) : ℂ := sesqForm (BJetModeOp 2 1 0 0 ((1 - P0_Y 2 r)
  (calP 2 r [BJetModeOp 2 0 2 2] (inclYX (fEig 0 .neg (1 / 4)))))) (inclYX (fEig 2 .pos (1 / 4)))
theorem beta2TermIVa_def (r : ℝ) : beta2TermIVa r = sesqForm (BJetModeOp 2 1 0 0 ((1 - P0_Y 2 r)
  (calP 2 r [BJetModeOp 2 0 2 2] (inclYX (fEig 0 .neg (1 / 4))))))
  (inclYX (fEig 2 .pos (1 / 4))) := by rfl

/-- Cubic addend `IVb = (\mathcal{B}_{1,0}^{[0]} (1 - P₀)
\mathcal{P}[\mathcal{B}_{0,1}^{[+1]}, \mathcal{B}_{0,1}^{[+1]}] f₀⁻, f₂⁺)` (`PD7.tex` L2116). -/
def beta2TermIVb (r : ℝ) : ℂ := sesqForm (BJetModeOp 2 1 0 0 ((1 - P0_Y 2 r) (calP 2 r
  [BJetModeOp 2 0 1 1, BJetModeOp 2 0 1 1] (inclYX (fEig 0 .neg (1 / 4))))))
  (inclYX (fEig 2 .pos (1 / 4)))
theorem beta2TermIVb_def (r : ℝ) : beta2TermIVb r = sesqForm (BJetModeOp 2 1 0 0 ((1 - P0_Y 2 r)
  (calP 2 r [BJetModeOp 2 0 1 1, BJetModeOp 2 0 1 1] (inclYX (fEig 0 .neg (1 / 4))))))
  (inclYX (fEig 2 .pos (1 / 4))) := by rfl

/-- Cubic addend `IVc = (\mathcal{B}_{0,1}^{[+1]} f₀⁻, \mathcal{P}[\mathcal{B}_{0,1}^{[-1]},
\mathcal{B}_{1,0}^{[0]}] f₂⁺)` (`PD7.tex` L2118). -/
def beta2TermIVc (r : ℝ) : ℂ := sesqForm (BJetModeOp 2 0 1 1 (fEig 0 .neg (1 / 4))) (inclYX
  (calP 2 r [BJetModeOp 2 0 1 (-1), BJetModeOp 2 1 0 0] (inclYX (fEig 2 .pos (1 / 4)))))
theorem beta2TermIVc_def (r : ℝ) : beta2TermIVc r = sesqForm
  (BJetModeOp 2 0 1 1 (fEig 0 .neg (1 / 4))) (inclYX (calP 2 r
    [BJetModeOp 2 0 1 (-1), BJetModeOp 2 1 0 0] (inclYX (fEig 2 .pos (1 / 4))))) := by rfl

private theorem omegaVal_zero_neg_eq_two_pos :
    omegaVal 0 .neg (muBar 2) = omegaVal 2 .pos (muBar 2) := by
  rw [muBar_two, omegaVal_zero_neg_quarter, omegaVal_two_pos_quarter]

theorem beta2TermI_right {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    beta2TermI r = sesqForm (BJetModeOp 2 0 1 1 (fEig 0 .neg (1 / 4)))
      (inclYX (calP 2 r [BJetModeOp 2 1 1 (-1)] (inclYX (fEig 2 .pos (1 / 4))))) := by
  have hp := psmirabilis hr [((1, 1), 1), ((0, 1), 1)] (by simp)
    omegaVal_zero_neg_eq_two_pos muBar_two_not_mem_range_int
  simpa only [muBar_two, List.head_cons, List.tail_cons, List.map_cons, List.map_nil,
    List.getLast_cons_cons, List.getLast_singleton, List.dropLast_cons_cons,
    List.dropLast_singleton, List.reverse_singleton, beta2TermI_def] using hp

theorem beta2TermII_right {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    beta2TermII r = sesqForm (BJetModeOp 2 1 0 0 (fEig 0 .neg (1 / 4))) (inclYX ((1 - P0_Y 2 r)
      (calP 2 r [BJetModeOp 2 0 2 (-2)] (inclYX (fEig 2 .pos (1 / 4)))))) := by
  have hp := psmirabilis hr [((0, 2), 2), ((1, 0), 0)] (by simp)
    omegaVal_zero_neg_eq_two_pos muBar_two_not_mem_range_int
  simp only [muBar_two, List.head_cons, List.tail_cons, List.map_cons, List.map_nil,
    List.getLast_cons_cons, List.getLast_singleton, List.dropLast_cons_cons,
    List.dropLast_singleton, List.reverse_singleton] at hp
  rw [sub_apply, one_apply_eq_self, (beta2_aux1 hr).1, sub_zero, beta2TermII_def]; exact hp

theorem beta2TermIIIa_right {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    beta2TermIIIa r = sesqForm (BJetModeOp 2 1 1 1 (fEig 0 .neg (1 / 4)))
      (inclYX (calP 2 r [BJetModeOp 2 0 1 (-1)] (inclYX (fEig 2 .pos (1 / 4))))) := by
  have hp := psmirabilis hr [((0, 1), 1), ((1, 1), 1)] (by simp)
    omegaVal_zero_neg_eq_two_pos muBar_two_not_mem_range_int
  simpa only [muBar_two, List.head_cons, List.tail_cons, List.map_cons, List.map_nil,
    List.getLast_cons_cons, List.getLast_singleton, List.dropLast_cons_cons,
    List.dropLast_singleton, List.reverse_singleton, beta2TermIIIa_def] using hp

theorem beta2TermIIIb_right {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    beta2TermIIIb r = sesqForm (BJetModeOp 2 0 1 1 (fEig 0 .neg (1 / 4))) (inclYX (calP 2 r
      [BJetModeOp 2 1 0 0, BJetModeOp 2 0 1 (-1)] (inclYX (fEig 2 .pos (1 / 4))))) := by
  have hp := psmirabilis hr [((0, 1), 1), ((1, 0), 0), ((0, 1), 1)] (by simp)
    omegaVal_zero_neg_eq_two_pos muBar_two_not_mem_range_int
  simpa only [muBar_two, List.head_cons, List.tail_cons, List.map_cons, List.map_nil,
    List.getLast_cons_cons, List.getLast_singleton, List.dropLast_cons_cons,
    List.dropLast_singleton, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.singleton_append, neg_zero, beta2TermIIIb_def] using hp

theorem beta2TermIIId_eq {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    beta2TermIIId r = beta2TermIIIc r + sesqForm (BJetModeOp 2 1 0 0 (fEig 0 .neg (1 / 4)))
      (inclYX (P0_Y 2 r (calP 2 r [BJetModeOp 2 0 1 (-1), BJetModeOp 2 0 1 (-1)]
        (inclYX (fEig 2 .pos (1 / 4)))))) := by
  have hp := psmirabilis hr [((0, 1), 1), ((0, 1), 1), ((1, 0), 0)] (by simp)
    omegaVal_zero_neg_eq_two_pos muBar_two_not_mem_range_int
  simp only [muBar_two, List.head_cons, List.tail_cons, List.map_cons, List.map_nil,
    List.getLast_cons_cons, List.getLast_singleton, List.dropLast_cons_cons,
    List.dropLast_singleton, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.singleton_append] at hp
  rw [beta2TermIIId_def, hp, beta2TermIIIc_def, sub_apply, one_apply_eq_self,
    ← sesqForm_add_right, ← map_add, sub_add_cancel]

theorem beta2TermIVa_right {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    beta2TermIVa r = sesqForm (BJetModeOp 2 0 2 2 (fEig 0 .neg (1 / 4)))
      (inclYX (calP 2 r [BJetModeOp 2 1 0 0] (inclYX (fEig 2 .pos (1 / 4))))) := by
  have hp := psmirabilis hr [((1, 0), 0), ((0, 2), 2)] (by simp)
    omegaVal_zero_neg_eq_two_pos muBar_two_not_mem_range_int
  simp only [muBar_two, List.head_cons, List.tail_cons, List.map_cons, List.map_nil,
    List.getLast_cons_cons, List.getLast_singleton, List.dropLast_cons_cons,
    List.dropLast_singleton, List.reverse_singleton, neg_zero] at hp
  rw [beta2TermIVa_def, sub_apply, one_apply_eq_self, (beta2_aux1 hr).2.2.1, sub_zero]; exact hp

theorem beta2TermIVc_eq {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    beta2TermIVc r = beta2TermIVb r + sesqForm (BJetModeOp 2 1 0 0 (P0_Y 2 r
      (calP 2 r [BJetModeOp 2 0 1 1, BJetModeOp 2 0 1 1] (inclYX (fEig 0 .neg (1 / 4))))))
      (inclYX (fEig 2 .pos (1 / 4))) := by
  have hp := psmirabilis hr [((1, 0), 0), ((0, 1), 1), ((0, 1), 1)] (by simp)
    omegaVal_zero_neg_eq_two_pos muBar_two_not_mem_range_int
  simp only [muBar_two, List.head_cons, List.tail_cons, List.map_cons, List.map_nil,
    List.getLast_cons_cons, List.getLast_singleton, List.dropLast_cons_cons,
    List.dropLast_singleton, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.singleton_append, neg_zero] at hp
  rw [beta2TermIVc_def, ← hp, beta2TermIVb_def, sub_apply, one_apply_eq_self,
    ← sesqForm_add_left, ← map_add, sub_add_cancel]

/-- Decomposition (`beta2.sum`, `PD7.tex` L2159) of `(kBJetOp 2 r 1 2 f₀⁻, f₂⁺)` into the
ten named cubic addends. -/
theorem beta2_sum {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    sesqForm (kBJetOp 2 r 1 2 (inclYX (fEig 0 .neg (1 / 4)))) (inclYX (fEig 2 .pos (1 / 4))) =
      beta2TermTheta + beta2TermI r + beta2TermII r + beta2TermIIIa r + beta2TermIIIb r +
        (1 / 2 : ℂ) * (beta2TermIIIc r + beta2TermIIId r) + beta2TermIVa r +
        (1 / 2 : ℂ) * (beta2TermIVb r + beta2TermIVc r) := by
  rw [kBJetOp_one_two, sesqForm_symP0_fEig 2 r _ (P0_Y_fEig_zero_neg hr) (P0_Y_fEig_two_pos hr)]
  simp only [add_apply, ContinuousLinearMap.comp_apply, sesqForm_add_left, sesqForm_add_right]
  have hB12L : sesqForm (BJetOp 2 1 2 (fEig 0 .neg (1 / 4)))
      (inclYX (fEig 2 .pos (1 / 4))) = beta2TermTheta := by
    have h0 (κ : ℤ) (hk : κ ≠ 2) : sesqForm (BJetModeOp 2 1 2 κ (fEig 0 .neg (1 / 4)))
        (inclYX (fEig 2 .pos (1 / 4))) = 0 := by rw [sesqForm_BJetModeOp_fEig]; simp [hk.symm]
    rw [BJetOp_one_two_eq, add_apply, add_apply, sesqForm_add_left, sesqForm_add_left,
      h0 (-2) (by decide), h0 0 (by decide), zero_add, zero_add, beta2TermTheta_def]
  have hB12R : sesqForm (inclYX (fEig 0 .neg (1 / 4))) (BJetOp 2 1 2 (fEig 2 .pos (1 / 4))) =
      beta2TermTheta := by rw [← sesqForm_BJetOp 2 1 2, hB12L]
  have hB02P10 : sesqForm (BJetOp 2 0 2 (PJetY 2 r 1 0 (fEig 0 .neg (1 / 4))))
      (inclYX (fEig 2 .pos (1 / 4))) = beta2TermII r := by
    rw [PJetY_def, ContinuousLinearMap.comp_apply, PJetXY_one_zero_eq hr, PJetModeXY_one_zero hr,
      BJetOp_zero_two_eq, add_apply, add_apply, sesqForm_add_left, sesqForm_add_left]
    have hs := fun m hm ↦ coeff_calP_one_ne_zero hr 1 0 0 0 m .neg (by simpa using hm)
    rw [sesqForm_BJetModeOp_left_mode_eq_zero 0 2 (-2) 0 2 .pos hs (by decide),
      sesqForm_BJetModeOp_left_mode_eq_zero 0 2 0 0 2 .pos hs (by decide),
      zero_add, zero_add, beta2TermII_def]
  have hP10B02 : sesqForm (inclYX (fEig 0 .neg (1 / 4)))
      (BJetOp 2 0 2 (PJetY 2 r 1 0 (fEig 2 .pos (1 / 4)))) = beta2TermIVa r := by
    rw [← sesqForm_BJetOp 2 0 2, PJetY_def, ContinuousLinearMap.comp_apply, PJetXY_one_zero_eq hr,
      PJetModeXY_one_zero hr, BJetOp_zero_two_eq, add_apply, add_apply,
      sesqForm_add_left, sesqForm_add_left]
    have hs := fun m hm ↦ coeff_calP_one_ne_zero hr 1 0 0 2 m .pos (by simpa using hm)
    rw [sesqForm_BJetModeOp_right_mode_eq_zero 0 2 (-2) 0 2 .neg hs (by decide),
      sesqForm_BJetModeOp_right_mode_eq_zero 0 2 0 0 2 .neg hs (by decide),
      zero_add, zero_add, ← beta2TermIVa_right hr]
  have hB11P01 : sesqForm (BJetOp 2 1 1 (PJetY 2 r 0 1 (fEig 0 .neg (1 / 4))))
      (inclYX (fEig 2 .pos (1 / 4))) = beta2TermI r := by
    rw [PJetY_def, ContinuousLinearMap.comp_apply, PJetXY_zero_one_eq hr, BJetOp_one_one_eq]
    simp only [PJetModeXY_zero_one hr, add_apply, map_add, sesqForm_add_left]
    have hm := fun m hm ↦ coeff_calP_one_ne_zero hr 0 1 (-1) 0 m .neg (by simpa using hm)
    have hp := fun m hm ↦ coeff_calP_one_ne_zero hr 0 1 1 0 m .neg (by simpa using hm)
    rw [sesqForm_BJetModeOp_left_mode_eq_zero 1 1 (-1) (-1) 2 .pos hm (by decide),
      sesqForm_BJetModeOp_left_mode_eq_zero 1 1 (-1) 1 2 .pos hp (by decide),
      sesqForm_BJetModeOp_left_mode_eq_zero 1 1 1 (-1) 2 .pos hm (by decide), ← beta2TermI_def]
    ring
  have hP01B11 : sesqForm (inclYX (fEig 0 .neg (1 / 4)))
      (BJetOp 2 1 1 (PJetY 2 r 0 1 (fEig 2 .pos (1 / 4)))) = beta2TermIIIa r := by
    rw [← sesqForm_BJetOp 2 1 1, PJetY_def, ContinuousLinearMap.comp_apply, PJetXY_zero_one_eq hr,
      BJetOp_one_one_eq]
    simp only [PJetModeXY_zero_one hr, add_apply, map_add, sesqForm_add_left, sesqForm_add_right]
    have hm := fun m hm ↦ coeff_calP_one_ne_zero hr 0 1 (-1) 2 m .pos (by simpa using hm)
    have hp := fun m hm ↦ coeff_calP_one_ne_zero hr 0 1 1 2 m .pos (by simpa using hm)
    rw [sesqForm_BJetModeOp_right_mode_eq_zero 1 1 (-1) 0 1 .neg hm (by decide),
      sesqForm_BJetModeOp_right_mode_eq_zero 1 1 (-1) 0 3 .neg hp (by decide),
      sesqForm_BJetModeOp_right_mode_eq_zero 1 1 1 0 3 .neg hp (by decide),
      ← beta2TermIIIa_right hr]; ring
  have zL11 (κ₁ κ₂ : ℤ) (hκ : κ₂ = -1 ∨ κ₂ = 1) (hk : 2 ≠ κ₂ + κ₁) :=
    sesqForm_BJetModeOp_left_mode_eq_zero 0 1 κ₁ κ₂ 2 .pos
      (fun m hm ↦ coeff_one_sub_P0_Y_PJetModeXY_one_one hr hκ 0 m .neg (by omega)) hk
  have zR11 (κ₁ κ₂ : ℤ) (hκ : κ₂ = -1 ∨ κ₂ = 1) (hk : 2 + κ₂ ≠ 0 + κ₁) :=
    sesqForm_BJetModeOp_right_mode_eq_zero 0 1 κ₁ 0 (2 + κ₂) .neg
      (fun m hm ↦ coeff_one_sub_P0_Y_PJetModeXY_one_one hr hκ 2 m .pos (by omega)) hk
  have hB01P11 : sesqForm (BJetOp 2 0 1 ((1 - P0_Y 2 r) (PJetY 2 r 1 1 (fEig 0 .neg (1 / 4)))))
      (inclYX (fEig 2 .pos (1 / 4))) = beta2TermIIIa r + beta2TermIIIb r + beta2TermIIId r := by
    rw [PJetY_def, ContinuousLinearMap.comp_apply, PJetXY_one_one_eq hr, BJetOp_zero_one_eq]
    simp only [add_apply, map_add, sesqForm_add_left]
    rw [zL11 (-1) (-1) (Or.inl rfl) (by decide), zL11 (-1) 1 (Or.inr rfl) (by decide),
      zL11 1 (-1) (Or.inl rfl) (by decide),
      one_sub_P0_Y_PJetModeXY_one_one hr (Or.inl rfl) (Or.inr rfl), PJetModeXY_one_one_pos hr]
    simp only [add_apply, map_add, sesqForm_add_left, ← beta2TermIIIa_def, ← beta2TermIIIb_def,
      ← beta2TermIIId_def]; ring
  have hP11B01 : sesqForm (inclYX (fEig 0 .neg (1 / 4)))
      (BJetOp 2 0 1 ((1 - P0_Y 2 r) (PJetY 2 r 1 1 (fEig 2 .pos (1 / 4))))) =
      beta2TermI r + beta2TermIIIb r + beta2TermIVc r := by
    rw [← sesqForm_BJetOp 2 0 1, PJetY_def, ContinuousLinearMap.comp_apply, PJetXY_one_one_eq hr,
      BJetOp_zero_one_eq]
    simp only [add_apply, map_add, sesqForm_add_left, sesqForm_add_right]
    rw [zR11 (-1) (-1) (Or.inl rfl) (by decide), zR11 (-1) 1 (Or.inr rfl) (by decide),
      zR11 1 1 (Or.inr rfl) (by decide),
      one_sub_P0_Y_PJetModeXY_one_one hr (Or.inr rfl) (Or.inl rfl), PJetModeXY_one_one_neg hr]
    simp only [add_apply, map_add, sesqForm_add_right, ← beta2TermI_right hr, ← beta2TermIVc_def,
      ← beta2TermIIIb_right hr]; ring
  have zL02 (κ : ℤ) (hκ : κ = -2 ∨ κ = 0 ∨ κ = 2) (hk : 2 ≠ κ + 0) :=
    sesqForm_BJetModeOp_left_mode_eq_zero 1 0 0 κ 2 .pos
      (fun m hm ↦ coeff_one_sub_P0_Y_PJetModeXY_zero_two hr hκ 0 m .neg (by omega)) hk
  have zR02 (κ : ℤ) (hκ : κ = -2 ∨ κ = 0 ∨ κ = 2) (hk : 2 + κ ≠ 0) :=
    sesqForm_BJetModeOp_right_mode_eq_zero 1 0 0 0 (2 + κ) .neg
      (fun m hm ↦ coeff_one_sub_P0_Y_PJetModeXY_zero_two hr hκ 2 m .pos (by omega)) hk
  have hB10P02 : sesqForm (BJetOp 2 1 0 ((1 - P0_Y 2 r) (PJetY 2 r 0 2 (fEig 0 .neg (1 / 4)))))
      (inclYX (fEig 2 .pos (1 / 4))) = beta2TermIVa r + beta2TermIVb r := by
    rw [PJetY_def, ContinuousLinearMap.comp_apply, PJetXY_zero_two_eq hr,
      ← BJetModeOp_one_zero_zero 2]; simp only [add_apply, map_add, sesqForm_add_left]
    rw [zL02 (-2) (Or.inl rfl) (by decide), zL02 0 (Or.inr (Or.inl rfl)) (by decide),
      zero_add, zero_add, PJetModeXY_zero_two_two hr, add_apply, map_add, map_add,
      sesqForm_add_left, beta2TermIVa_def, beta2TermIVb_def]
  have hP02B10 : sesqForm (inclYX (fEig 0 .neg (1 / 4)))
      (BJetOp 2 1 0 ((1 - P0_Y 2 r) (PJetY 2 r 0 2 (fEig 2 .pos (1 / 4))))) =
      beta2TermII r + beta2TermIIIc r := by
    rw [← sesqForm_BJetOp 2 1 0, PJetY_def, ContinuousLinearMap.comp_apply, PJetXY_zero_two_eq hr,
      ← BJetModeOp_one_zero_zero 2]; simp only [add_apply, map_add, sesqForm_add_right]
    rw [zR02 0 (Or.inr (Or.inl rfl)) (by decide), zR02 2 (Or.inr (Or.inr rfl)) (by decide),
      add_zero, add_zero, PJetModeXY_zero_two_neg_two hr, add_apply, map_add, map_add,
      sesqForm_add_right, ← beta2TermII_right hr, ← beta2TermIIIc_def]
  rw [hB12L, hB12R, hB02P10, hP10B02, hB11P01, hP01B11, hB01P11, hP11B01, hB10P02, hP02B10]; ring

end Papers.arxiv_2401_14689

end
