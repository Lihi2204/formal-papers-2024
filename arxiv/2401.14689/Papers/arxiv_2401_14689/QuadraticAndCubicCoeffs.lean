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
public import Papers.arxiv_2401_14689.AnalyticBigOExt
public import Papers.arxiv_2401_14689.QuadraticCoeffsAux

import Papers.arxiv_2401_14689.EntanglementEvaluation

/-!
# Linear, Odd-Harmonic Vanishing, and Quadratic Matrix-Entry Coefficients at `p = 2`

Section 4 of Berti–Maspero–Ventura (`arXiv:2401.14689`, `PD7.tex` L1927–2080):
explicit evaluation of the reduced matrix-entry Taylor jets `\mathfrak{B}_{i,n}` on the colliding
eigenvectors `f₂⁺ = f_2^+(1/4)` and `f₀⁻ = f_0^-(1/4)`:

1. Odd-`ε` vanishing (`lem:zerocoeff`, `PD7.tex` L1951–1968) for every odd-`n` jet
   `kBJetOp 2 r i n`.
2. Linear `δ`-coefficients (`i = 1, n = 0`): `α₁ = -2/3`, `γ₁ = 2`, `T₁ = 4/3`, off-diagonal `0`.
3. Quadratic `ε²`-coefficients (`i = 0, n = 2`): named addends `Aa = -15/8`, `Ab = -15/8`,
   `Ac = 39/8` (`α₂ = 9/8`), `Ba = 0`, `Bb = 0` (`β₁ = 0`), `Ca = 7/8`, `Cb = -3/16`,
   `Cc = -5/8` (`γ₂ = 1/16`), and splitting trace `T₂ = α₂ + γ₂ = 19/16`.

## Formalization notes

None in this module (uses the repaired `BJetModeOp 2 1 n κ` from `OperatorJets` and
`EntanglementEvaluation`).
-/

public section

noncomputable section

namespace Papers.arxiv_2401_14689

open Complex Filter TauCeti
open scoped Topology ComplexConjugate

/-! ### 1. Odd-`ε` vanishing (`lem:zerocoeff`) -/

/-- Lemma (`zerocoeff`, `PD7.tex` L1951–1968): for any odd `n` and any even-mode eigenvectors
`f_{j₁}^{σ₁}, f_{j₂}^{σ₂}` (such as `f₀⁻` and `f₂⁺`), `(kBJetOp 2 r i n f_{j₁}^{σ₁},
f_{j₂}^{σ₂}) = 0`. -/
theorem sesqForm_kBJetOp_eq_zero_of_odd {r : ℝ} (hr : IsSeparatingRadius 2 r) (i : ℕ)
    {n : ℕ} (hn : Odd n) {j₁ j₂ : ℤ} (hj₁ : Even j₁) (hj₂ : Even j₂) (σ₁ σ₂ : Sign) :
    sesqForm (kBJetOp 2 r i n (inclYX (fEig j₁ σ₁ (1 / 4))))
      (inclYX (fEig j₂ σ₂ (1 / 4))) = 0 := by
  have h1 : projEven (inclYX (fEig j₁ σ₁ (1 / 4))) = inclYX (fEig j₁ σ₁ (1 / 4)) :=
    projEven_inclYX_fEig_of_even hj₁ σ₁ (1 / 4)
  have h2 : projEven (inclYX (fEig j₂ σ₂ (1 / 4))) = inclYX (fEig j₂ σ₂ (1 / 4)) :=
    projEven_inclYX_fEig_of_even hj₂ σ₂ (1 / 4)
  have hcomp := congrArg (fun T : XSpace →L[ℂ] XSpace ↦ T (inclYX (fEig j₁ σ₁ (1 / 4))))
    (projEven_comp_kBJetOp_comp_projEven_of_odd hr i hn)
  simp only [ContinuousLinearMap.comp_apply, zero_apply, h1] at hcomp
  calc sesqForm (kBJetOp 2 r i n (inclYX (fEig j₁ σ₁ (1 / 4)))) (inclYX (fEig j₂ σ₂ (1 / 4)))
      = sesqForm (kBJetOp 2 r i n (inclYX (fEig j₁ σ₁ (1 / 4))))
          (projEven (inclYX (fEig j₂ σ₂ (1 / 4)))) := by rw [h2]
    _ = sesqForm (projEven (kBJetOp 2 r i n (inclYX (fEig j₁ σ₁ (1 / 4)))))
          (inclYX (fEig j₂ σ₂ (1 / 4))) := (sesqForm_projEven_left _ _).symm
    _ = 0 := by rw [hcomp, sesqForm_zero_left]

/-- Vanishing of the eight odd-`ε` matrix entries `\widetilde{\alpha}_1, \widetilde{\alpha}_2,
\widetilde{\beta}_1, \widetilde{\beta}_2, \widetilde{\beta}_3, \widetilde{\beta}_4,
\widetilde{\gamma}_1, \widetilde{\gamma}_2` (`zerocoeff`, `PD7.tex` L1951–1968). -/
theorem kBJetOp_zerocoeff {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    sesqForm (kBJetOp 2 r 0 1 (inclYX (fEig 2 .pos (1 / 4)))) (inclYX (fEig 2 .pos (1 / 4))) = 0 ∧
    sesqForm (kBJetOp 2 r 1 1 (inclYX (fEig 2 .pos (1 / 4)))) (inclYX (fEig 2 .pos (1 / 4))) = 0 ∧
    sesqForm (kBJetOp 2 r 0 1 (inclYX (fEig 0 .neg (1 / 4)))) (inclYX (fEig 2 .pos (1 / 4))) = 0 ∧
    sesqForm (kBJetOp 2 r 1 1 (inclYX (fEig 0 .neg (1 / 4)))) (inclYX (fEig 2 .pos (1 / 4))) = 0 ∧
    sesqForm (kBJetOp 2 r 2 1 (inclYX (fEig 0 .neg (1 / 4)))) (inclYX (fEig 2 .pos (1 / 4))) = 0 ∧
    sesqForm (kBJetOp 2 r 0 3 (inclYX (fEig 0 .neg (1 / 4)))) (inclYX (fEig 2 .pos (1 / 4))) = 0 ∧
    sesqForm (kBJetOp 2 r 0 1 (inclYX (fEig 0 .neg (1 / 4)))) (inclYX (fEig 0 .neg (1 / 4))) = 0 ∧
    sesqForm (kBJetOp 2 r 1 1 (inclYX (fEig 0 .neg (1 / 4))))
      (inclYX (fEig 0 .neg (1 / 4))) = 0 :=
  ⟨sesqForm_kBJetOp_eq_zero_of_odd hr 0 (by decide) (by decide) (by decide) .pos .pos,
   sesqForm_kBJetOp_eq_zero_of_odd hr 1 (by decide) (by decide) (by decide) .pos .pos,
   sesqForm_kBJetOp_eq_zero_of_odd hr 0 (by decide) (by decide) (by decide) .neg .pos,
   sesqForm_kBJetOp_eq_zero_of_odd hr 1 (by decide) (by decide) (by decide) .neg .pos,
   sesqForm_kBJetOp_eq_zero_of_odd hr 2 (by decide) (by decide) (by decide) .neg .pos,
   sesqForm_kBJetOp_eq_zero_of_odd hr 0 (by decide) (by decide) (by decide) .neg .pos,
   sesqForm_kBJetOp_eq_zero_of_odd hr 0 (by decide) (by decide) (by decide) .neg .neg,
   sesqForm_kBJetOp_eq_zero_of_odd hr 1 (by decide) (by decide) (by decide) .neg .neg⟩

/-! ### 2. Linear `δ`-coefficients (`i = 1, n = 0`) -/

/-- Linear `δ`-slope `α₁ = -2/3` (`alpha1gamma1`, `PD7.tex` L1931). -/
def alpha1Val : ℝ := -2 / 3

theorem alpha1Val_def : alpha1Val = -2 / 3 := by rfl

/-- Linear `δ`-slope `γ₁ = 2` (`alpha1gamma1`, `PD7.tex` L1934). -/
def gamma1Val : ℝ := 2

theorem gamma1Val_def : gamma1Val = 2 := by rfl

/-- First-order trace slope `T₁ = α₁ + γ₁ = 4/3` (`PD7.tex` L1937). -/
def T1Val : ℝ := 4 / 3

theorem T1Val_def : T1Val = 4 / 3 := by rfl

theorem alpha1Val_add_gamma1Val : alpha1Val + gamma1Val = T1Val := by
  norm_num [alpha1Val_def, gamma1Val_def, T1Val_def]

theorem sesqForm_kBJetOp_one_zero_fEig {r : ℝ} (hr : IsSeparatingRadius 2 r)
    {j₁ j₂ : ℤ} {σ₁ σ₂ : Sign}
    (h₁ : (j₁, σ₁) = (0, .neg) ∨ (j₁, σ₁) = (2, .pos))
    (h₂ : (j₂, σ₂) = (0, .neg) ∨ (j₂, σ₂) = (2, .pos)) :
    sesqForm (kBJetOp 2 r 1 0 (inclYX (fEig j₁ σ₁ (1 / 4)))) (inclYX (fEig j₂ σ₂ (1 / 4))) =
      sesqForm (BJetModeOp 2 1 0 0 (fEig j₁ σ₁ (1 / 4))) (inclYX (fEig j₂ σ₂ (1 / 4))) := by
  have hp₁ : P0_Y 2 r (fEig j₁ σ₁ (1 / 4)) = fEig j₁ σ₁ (1 / 4) := by
    rw [P0_Y_fEig_two hr, ite_eq_left_iff.mpr fun hc ↦ absurd h₁ hc]
  have hp₂ : P0_Y 2 r (fEig j₂ σ₂ (1 / 4)) = fEig j₂ σ₂ (1 / 4) := by
    rw [P0_Y_fEig_two hr, ite_eq_left_iff.mpr fun hc ↦ absurd h₂ hc]
  rw [kBJetOp_one_zero, sesqForm_symP0_fEig 2 r _ hp₁ hp₂,
    ← sesqForm_BJetOp 2 1 0 (fEig j₁ σ₁ (1 / 4)) (fEig j₂ σ₂ (1 / 4)),
    ← BJetModeOp_one_zero_zero 2]
  ring

theorem sesqForm_kBJetOp_one_zero_pos {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    sesqForm (kBJetOp 2 r 1 0 (inclYX (fEig 2 .pos (1 / 4))))
      (inclYX (fEig 2 .pos (1 / 4))) = (alpha1Val : ℂ) := by
  rw [sesqForm_kBJetOp_one_zero_fEig hr (Or.inr rfl) (Or.inr rfl), sesqForm_BJetModeOp_fEig,
    ite_eq_left_iff.mpr fun h ↦ absurd (by ring : (2 : ℤ) = 2 + 0) h, add_zero,
    entCoeff_BJetModeOp_one_zero, OmegaVal_two_quarter]
  have hs : sgnPlus 2 = 1 := by simp [sgnPlus_def]
  rw [hs, Sign.toComplex_pos, Sign.cSqrt_pos]
  norm_num [alpha1Val_def]

theorem sesqForm_kBJetOp_one_zero_neg {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    sesqForm (kBJetOp 2 r 1 0 (inclYX (fEig 0 .neg (1 / 4))))
      (inclYX (fEig 0 .neg (1 / 4))) = (gamma1Val : ℂ) := by
  rw [sesqForm_kBJetOp_one_zero_fEig hr (Or.inl rfl) (Or.inl rfl), sesqForm_BJetModeOp_fEig,
    ite_eq_left_iff.mpr fun h ↦ absurd (by ring : (0 : ℤ) = 0 + 0) h, add_zero,
    entCoeff_BJetModeOp_one_zero, OmegaVal_zero_quarter]
  have hs : sgnPlus 0 = 1 := by simp [sgnPlus_def]
  rw [hs, Sign.toComplex_neg, Sign.cSqrt_neg]
  norm_num [gamma1Val_def]

theorem sesqForm_kBJetOp_one_zero_offdiag {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    sesqForm (kBJetOp 2 r 1 0 (inclYX (fEig 0 .neg (1 / 4))))
      (inclYX (fEig 2 .pos (1 / 4))) = 0 := by
  rw [sesqForm_kBJetOp_one_zero_fEig hr (Or.inl rfl) (Or.inr rfl), sesqForm_BJetModeOp_fEig]
  simp

theorem sesqForm_kBJetOp_one_zero_offdiag_symm {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    sesqForm (kBJetOp 2 r 1 0 (inclYX (fEig 2 .pos (1 / 4))))
      (inclYX (fEig 0 .neg (1 / 4))) = 0 := by
  rw [sesqForm_kBJetOp_one_zero_fEig hr (Or.inr rfl) (Or.inl rfl), sesqForm_BJetModeOp_fEig]
  simp

/-! ### 3. Quadratic `ε²`-coefficients (`i = 0, n = 2`: `α₂, β₁, γ₂, T₂`) -/

/-- Named quadratic addend `Aa = (\mathcal{B}_{0,2}^{[0]} f₂⁺, f₂⁺)` (`PD7.tex` L1988). -/
def coeffAa : ℂ :=
  sesqForm (BJetModeOp 2 0 2 0 (fEig 2 .pos (1 / 4))) (inclYX (fEig 2 .pos (1 / 4)))

theorem coeffAa_def :
    coeffAa = sesqForm (BJetModeOp 2 0 2 0 (fEig 2 .pos (1 / 4)))
      (inclYX (fEig 2 .pos (1 / 4))) := by rfl

/-- Named quadratic addend `Ab = (\mathcal{B}_{0,1}^{[+1]} P_{0,1}^{[-1]} f₂⁺, f₂⁺)`
(`PD7.tex` L1991). -/
def coeffAb (r : ℝ) : ℂ :=
  sesqForm (BJetModeOp 2 0 1 1 (PJetModeXY 2 r 0 1 (-1) (inclYX (fEig 2 .pos (1 / 4)))))
    (inclYX (fEig 2 .pos (1 / 4)))

theorem coeffAb_def (r : ℝ) :
    coeffAb r = sesqForm
      (BJetModeOp 2 0 1 1 (PJetModeXY 2 r 0 1 (-1) (inclYX (fEig 2 .pos (1 / 4)))))
      (inclYX (fEig 2 .pos (1 / 4))) := by rfl

/-- Named quadratic addend `Ac = (\mathcal{B}_{0,1}^{[-1]} P_{0,1}^{[+1]} f₂⁺, f₂⁺)`
(`PD7.tex` L1994). -/
def coeffAc (r : ℝ) : ℂ :=
  sesqForm (BJetModeOp 2 0 1 (-1) (PJetModeXY 2 r 0 1 1 (inclYX (fEig 2 .pos (1 / 4)))))
    (inclYX (fEig 2 .pos (1 / 4)))

theorem coeffAc_def (r : ℝ) :
    coeffAc r = sesqForm
      (BJetModeOp 2 0 1 (-1) (PJetModeXY 2 r 0 1 1 (inclYX (fEig 2 .pos (1 / 4)))))
      (inclYX (fEig 2 .pos (1 / 4))) := by rfl

/-- Named quadratic addend `Ba = (\mathcal{B}_{0,2}^{[+2]} f₀⁻, f₂⁺)` (`PD7.tex` L2021). -/
def coeffBa : ℂ :=
  sesqForm (BJetModeOp 2 0 2 2 (fEig 0 .neg (1 / 4))) (inclYX (fEig 2 .pos (1 / 4)))

theorem coeffBa_def :
    coeffBa = sesqForm (BJetModeOp 2 0 2 2 (fEig 0 .neg (1 / 4)))
      (inclYX (fEig 2 .pos (1 / 4))) := by rfl

/-- Named quadratic addend `Bb = (\mathcal{B}_{0,1}^{[+1]} P_{0,1}^{[+1]} f₀⁻, f₂⁺)`
(`PD7.tex` L2023). -/
def coeffBb (r : ℝ) : ℂ :=
  sesqForm (BJetModeOp 2 0 1 1 (PJetModeXY 2 r 0 1 1 (inclYX (fEig 0 .neg (1 / 4)))))
    (inclYX (fEig 2 .pos (1 / 4)))

theorem coeffBb_def (r : ℝ) :
    coeffBb r = sesqForm
      (BJetModeOp 2 0 1 1 (PJetModeXY 2 r 0 1 1 (inclYX (fEig 0 .neg (1 / 4)))))
      (inclYX (fEig 2 .pos (1 / 4))) := by rfl

/-- Named quadratic addend `Ca = (\mathcal{B}_{0,2}^{[0]} f₀⁻, f₀⁻)` (`PD7.tex` L2050). -/
def coeffCa : ℂ :=
  sesqForm (BJetModeOp 2 0 2 0 (fEig 0 .neg (1 / 4))) (inclYX (fEig 0 .neg (1 / 4)))

theorem coeffCa_def :
    coeffCa = sesqForm (BJetModeOp 2 0 2 0 (fEig 0 .neg (1 / 4)))
      (inclYX (fEig 0 .neg (1 / 4))) := by rfl

/-- Named quadratic addend `Cb = (\mathcal{B}_{0,1}^{[+1]} P_{0,1}^{[-1]} f₀⁻, f₀⁻)`
(`PD7.tex` L2053). -/
def coeffCb (r : ℝ) : ℂ :=
  sesqForm (BJetModeOp 2 0 1 1 (PJetModeXY 2 r 0 1 (-1) (inclYX (fEig 0 .neg (1 / 4)))))
    (inclYX (fEig 0 .neg (1 / 4)))

theorem coeffCb_def (r : ℝ) :
    coeffCb r = sesqForm
      (BJetModeOp 2 0 1 1 (PJetModeXY 2 r 0 1 (-1) (inclYX (fEig 0 .neg (1 / 4)))))
      (inclYX (fEig 0 .neg (1 / 4))) := by rfl

/-- Named quadratic addend `Cc = (\mathcal{B}_{0,1}^{[-1]} P_{0,1}^{[+1]} f₀⁻, f₀⁻)`
(`PD7.tex` L2056). -/
def coeffCc (r : ℝ) : ℂ :=
  sesqForm (BJetModeOp 2 0 1 (-1) (PJetModeXY 2 r 0 1 1 (inclYX (fEig 0 .neg (1 / 4)))))
    (inclYX (fEig 0 .neg (1 / 4)))

theorem coeffCc_def (r : ℝ) :
    coeffCc r = sesqForm
      (BJetModeOp 2 0 1 (-1) (PJetModeXY 2 r 0 1 1 (inclYX (fEig 0 .neg (1 / 4)))))
      (inclYX (fEig 0 .neg (1 / 4))) := by rfl

/-- Quadratic `ε²`-coefficient `α₂ = 9/8` (`PD7.tex` L2015). -/
def alpha2Val : ℝ := 9 / 8

theorem alpha2Val_def : alpha2Val = 9 / 8 := by rfl

/-- Quadratic `ε²`-coefficient `β₁ = 0` (`PD7.tex` L2038). -/
def beta1Val : ℝ := 0

theorem beta1Val_def : beta1Val = 0 := by rfl

/-- Quadratic `ε²`-coefficient `γ₂ = 1/16` (`PD7.tex` L2079). -/
def gamma2Val : ℝ := 1 / 16

theorem gamma2Val_def : gamma2Val = 1 / 16 := by rfl

/-- Quadratic trace coefficient `T₂ = α₂ + γ₂ = 19/16` (`PD7.tex` L1938). -/
def T2Val : ℝ := 19 / 16

theorem T2Val_def : T2Val = 19 / 16 := by rfl

theorem alpha2Val_add_gamma2Val : alpha2Val + gamma2Val = T2Val := by
  norm_num [alpha2Val_def, gamma2Val_def, T2Val_def]

private theorem sesqForm_B01_P01_diag {r : ℝ} (hr : IsSeparatingRadius 2 r)
    {j : ℤ} {σ : Sign} :
    sesqForm (BJetOp 2 0 1 (PJetY 2 r 0 1 (fEig j σ (1 / 4)))) (inclYX (fEig j σ (1 / 4))) =
      sesqForm (BJetModeOp 2 0 1 1 (PJetModeXY 2 r 0 1 (-1) (inclYX (fEig j σ (1 / 4)))))
          (inclYX (fEig j σ (1 / 4))) +
        sesqForm (BJetModeOp 2 0 1 (-1) (PJetModeXY 2 r 0 1 1 (inclYX (fEig j σ (1 / 4)))))
          (inclYX (fEig j σ (1 / 4))) := by
  have h00 (κ₁ κ₂ : ℤ) (h : κ₁ + κ₂ ≠ 0) :
      sesqForm (BJetModeOp 2 0 1 κ₁ (PJetModeXY 2 r 0 1 κ₂ (inclYX (fEig j σ (1 / 4)))))
        (inclYX (fEig j σ (1 / 4))) = 0 :=
    sesqForm_BJetModeOp_PJetModeXY_zero_one_eq_zero hr 0 1 κ₁ κ₂ j j σ σ (by omega)
  rw [PJetY_def, ContinuousLinearMap.comp_apply, PJetXY_zero_one_eq hr, BJetOp_zero_one_eq]
  simp only [add_apply, map_add, sesqForm_add_left]
  rw [h00 (-1) (-1) (by omega), h00 1 1 (by omega), zero_add, add_zero]

theorem sesqForm_kBJetOp_zero_two_pos_eq {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    sesqForm (kBJetOp 2 r 0 2 (inclYX (fEig 2 .pos (1 / 4))))
        (inclYX (fEig 2 .pos (1 / 4))) =
      coeffAa + coeffAb r + coeffAc r := by
  have hp := P0_Y_fEig_two_pos hr
  rw [kBJetOp_zero_two, sesqForm_symP0_fEig 2 r _ hp hp]
  simp only [add_apply, ContinuousLinearMap.comp_apply, sesqForm_add_left, sesqForm_add_right]
  rw [← sesqForm_BJetOp 2 0 2 (fEig 2 .pos (1 / 4)) (fEig 2 .pos (1 / 4)),
    ← sesqForm_BJetOp 2 0 1 (fEig 2 .pos (1 / 4)) (PJetY 2 r 0 1 (fEig 2 .pos (1 / 4)))]
  have hB02 : sesqForm (BJetOp 2 0 2 (fEig 2 .pos (1 / 4)))
      (inclYX (fEig 2 .pos (1 / 4))) = coeffAa := by
    have hm : sesqForm (BJetModeOp 2 0 2 (-2) (fEig 2 .pos (1 / 4)))
        (inclYX (fEig 2 .pos (1 / 4))) = 0 := by
      rw [sesqForm_BJetModeOp_fEig]; simp
    have hp2 : sesqForm (BJetModeOp 2 0 2 2 (fEig 2 .pos (1 / 4)))
        (inclYX (fEig 2 .pos (1 / 4))) = 0 := by
      rw [sesqForm_BJetModeOp_fEig]; simp
    rw [BJetOp_zero_two_eq]
    simp only [add_apply, sesqForm_add_left, hm, hp2, zero_add, add_zero]
    rw [coeffAa_def]
  have hBP : sesqForm (BJetOp 2 0 1 (PJetY 2 r 0 1 (fEig 2 .pos (1 / 4))))
      (inclYX (fEig 2 .pos (1 / 4))) = coeffAb r + coeffAc r := by
    rw [sesqForm_B01_P01_diag hr, coeffAb_def, coeffAc_def]
  have hPB : sesqForm (BJetOp 2 0 1 (fEig 2 .pos (1 / 4)))
      (inclYX (PJetY 2 r 0 1 (fEig 2 .pos (1 / 4)))) = coeffAb r + coeffAc r := by
    rw [PJetY_def, ContinuousLinearMap.comp_apply, PJetXY_zero_one_eq hr, BJetOp_zero_one_eq]
    simp only [add_apply, map_add, sesqForm_add_left, sesqForm_add_right]
    have hs1 := psmirabilis_B01 hr 1 (-1) (rfl : omegaVal 2 .pos (muBar 2) = _)
    have hs2 := psmirabilis_B01 hr (-1) 1 (rfl : omegaVal 2 .pos (muBar 2) = _)
    have h00 (κ₁ κ₂ : ℤ) (h : κ₁ ≠ κ₂) :
        sesqForm (BJetModeOp 2 0 1 κ₁ (fEig 2 .pos (1 / 4)))
          (inclYX (PJetModeXY 2 r 0 1 κ₂ (inclYX (fEig 2 .pos (1 / 4))))) = 0 := by
      have hps := psmirabilis_B01 hr (-κ₂) κ₁ (rfl : omegaVal 2 .pos (muBar 2) = _)
      simp only [neg_neg] at hps
      rw [← hps]
      exact sesqForm_BJetModeOp_PJetModeXY_zero_one_eq_zero hr 0 1 (-κ₂) κ₁ 2 2 .pos .pos
        (by omega)
    simp only [neg_neg] at hs1 hs2
    rw [h00 (-1) 1 (by omega), h00 1 (-1) (by omega), ← hs1, ← hs2,
      ← coeffAb_def, ← coeffAc_def]
    ring
  rw [hB02, hBP, hPB]
  ring

theorem sesqForm_kBJetOp_zero_two_neg_eq {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    sesqForm (kBJetOp 2 r 0 2 (inclYX (fEig 0 .neg (1 / 4))))
        (inclYX (fEig 0 .neg (1 / 4))) =
      coeffCa + coeffCb r + coeffCc r := by
  have hp := P0_Y_fEig_zero_neg hr
  rw [kBJetOp_zero_two, sesqForm_symP0_fEig 2 r _ hp hp]
  simp only [add_apply, ContinuousLinearMap.comp_apply, sesqForm_add_left, sesqForm_add_right]
  rw [← sesqForm_BJetOp 2 0 2 (fEig 0 .neg (1 / 4)) (fEig 0 .neg (1 / 4)),
    ← sesqForm_BJetOp 2 0 1 (fEig 0 .neg (1 / 4)) (PJetY 2 r 0 1 (fEig 0 .neg (1 / 4)))]
  have hB02 : sesqForm (BJetOp 2 0 2 (fEig 0 .neg (1 / 4)))
      (inclYX (fEig 0 .neg (1 / 4))) = coeffCa := by
    have hm : sesqForm (BJetModeOp 2 0 2 (-2) (fEig 0 .neg (1 / 4)))
        (inclYX (fEig 0 .neg (1 / 4))) = 0 := by
      rw [sesqForm_BJetModeOp_fEig]; simp
    have hp2 : sesqForm (BJetModeOp 2 0 2 2 (fEig 0 .neg (1 / 4)))
        (inclYX (fEig 0 .neg (1 / 4))) = 0 := by
      rw [sesqForm_BJetModeOp_fEig]; simp
    rw [BJetOp_zero_two_eq]
    simp only [add_apply, sesqForm_add_left, hm, hp2, zero_add, add_zero]
    rw [coeffCa_def]
  have hBP : sesqForm (BJetOp 2 0 1 (PJetY 2 r 0 1 (fEig 0 .neg (1 / 4))))
      (inclYX (fEig 0 .neg (1 / 4))) = coeffCb r + coeffCc r := by
    rw [sesqForm_B01_P01_diag hr, coeffCb_def, coeffCc_def]
  have hPB : sesqForm (BJetOp 2 0 1 (fEig 0 .neg (1 / 4)))
      (inclYX (PJetY 2 r 0 1 (fEig 0 .neg (1 / 4)))) = coeffCb r + coeffCc r := by
    rw [PJetY_def, ContinuousLinearMap.comp_apply, PJetXY_zero_one_eq hr, BJetOp_zero_one_eq]
    simp only [add_apply, map_add, sesqForm_add_left, sesqForm_add_right]
    have hs1 := psmirabilis_B01 hr 1 (-1) (rfl : omegaVal 0 .neg (muBar 2) = _)
    have hs2 := psmirabilis_B01 hr (-1) 1 (rfl : omegaVal 0 .neg (muBar 2) = _)
    have h00 (κ₁ κ₂ : ℤ) (h : κ₁ ≠ κ₂) :
        sesqForm (BJetModeOp 2 0 1 κ₁ (fEig 0 .neg (1 / 4)))
          (inclYX (PJetModeXY 2 r 0 1 κ₂ (inclYX (fEig 0 .neg (1 / 4))))) = 0 := by
      have hps := psmirabilis_B01 hr (-κ₂) κ₁ (rfl : omegaVal 0 .neg (muBar 2) = _)
      simp only [neg_neg] at hps
      rw [← hps]
      exact sesqForm_BJetModeOp_PJetModeXY_zero_one_eq_zero hr 0 1 (-κ₂) κ₁ 0 0 .neg .neg
        (by omega)
    simp only [neg_neg] at hs1 hs2
    rw [h00 (-1) 1 (by omega), h00 1 (-1) (by omega), ← hs1, ← hs2,
      ← coeffCb_def, ← coeffCc_def]
    ring
  rw [hB02, hBP, hPB]
  ring

theorem sesqForm_kBJetOp_zero_two_offdiag_eq {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    sesqForm (kBJetOp 2 r 0 2 (inclYX (fEig 0 .neg (1 / 4))))
        (inclYX (fEig 2 .pos (1 / 4))) =
      coeffBa + coeffBb r := by
  have hp0 := P0_Y_fEig_zero_neg hr
  have hp2 := P0_Y_fEig_two_pos hr
  rw [kBJetOp_zero_two, sesqForm_symP0_fEig 2 r _ hp0 hp2]
  simp only [add_apply, ContinuousLinearMap.comp_apply, sesqForm_add_left, sesqForm_add_right]
  rw [← sesqForm_BJetOp 2 0 2 (fEig 0 .neg (1 / 4)) (fEig 2 .pos (1 / 4)),
    ← sesqForm_BJetOp 2 0 1 (fEig 0 .neg (1 / 4)) (PJetY 2 r 0 1 (fEig 2 .pos (1 / 4)))]
  have hB02 : sesqForm (BJetOp 2 0 2 (fEig 0 .neg (1 / 4)))
      (inclYX (fEig 2 .pos (1 / 4))) = coeffBa := by
    have hm : sesqForm (BJetModeOp 2 0 2 (-2) (fEig 0 .neg (1 / 4)))
        (inclYX (fEig 2 .pos (1 / 4))) = 0 := by
      rw [sesqForm_BJetModeOp_fEig]; simp
    have h0 : sesqForm (BJetModeOp 2 0 2 0 (fEig 0 .neg (1 / 4)))
        (inclYX (fEig 2 .pos (1 / 4))) = 0 := by
      rw [sesqForm_BJetModeOp_fEig]; simp
    rw [BJetOp_zero_two_eq]
    simp only [add_apply, sesqForm_add_left, hm, h0, zero_add]
    rw [coeffBa_def]
  have h02 (κ₁ κ₂ : ℤ) (h : κ₁ + κ₂ ≠ 2) :
      sesqForm (BJetModeOp 2 0 1 κ₁ (PJetModeXY 2 r 0 1 κ₂ (inclYX (fEig 0 .neg (1 / 4)))))
        (inclYX (fEig 2 .pos (1 / 4))) = 0 :=
    sesqForm_BJetModeOp_PJetModeXY_zero_one_eq_zero hr 0 1 κ₁ κ₂ 0 2 .neg .pos (by omega)
  have hBP : sesqForm (BJetOp 2 0 1 (PJetY 2 r 0 1 (fEig 0 .neg (1 / 4))))
      (inclYX (fEig 2 .pos (1 / 4))) = coeffBb r := by
    rw [PJetY_def, ContinuousLinearMap.comp_apply, PJetXY_zero_one_eq hr, BJetOp_zero_one_eq]
    simp only [add_apply, map_add, sesqForm_add_left]
    rw [h02 (-1) (-1) (by omega), h02 (-1) 1 (by omega), h02 1 (-1) (by omega), ← coeffBb_def]
    ring
  have hPB : sesqForm (BJetOp 2 0 1 (fEig 0 .neg (1 / 4)))
      (inclYX (PJetY 2 r 0 1 (fEig 2 .pos (1 / 4)))) = coeffBb r := by
    have hω : omegaVal 0 .neg (muBar 2) = omegaVal 2 .pos (muBar 2) := by
      rw [muBar_two, omegaVal_zero_neg_quarter, omegaVal_two_pos_quarter]
    rw [PJetY_def, ContinuousLinearMap.comp_apply, PJetXY_zero_one_eq hr, BJetOp_zero_one_eq]
    simp only [add_apply, map_add, sesqForm_add_left, sesqForm_add_right]
    have hkill (κ₁ κ₂ : ℤ) (h : κ₁ - κ₂ ≠ 2) :
        sesqForm (BJetModeOp 2 0 1 κ₁ (fEig 0 .neg (1 / 4)))
          (inclYX (PJetModeXY 2 r 0 1 κ₂ (inclYX (fEig 2 .pos (1 / 4))))) = 0 := by
      have hps := psmirabilis_B01 hr (-κ₂) κ₁ hω
      simp only [neg_neg] at hps
      rw [← hps]
      exact sesqForm_BJetModeOp_PJetModeXY_zero_one_eq_zero hr 0 1 (-κ₂) κ₁ 0 2 .neg .pos
        (by omega)
    have hmain := (psmirabilis_B01 hr 1 1 hω).symm
    rw [hkill (-1) (-1) (by omega), hkill (-1) 1 (by omega), hkill 1 1 (by omega), hmain,
      ← coeffBb_def]
    ring
  rw [hB02, hBP, hPB]
  ring

theorem coeffAa_eq : coeffAa = (-15 / 8 : ℂ) := by
  rw [coeffAa_def, sesqForm_BJetModeOp_fEig,
    ite_eq_left_iff.mpr fun h ↦ absurd (by ring : (2 : ℤ) = 2 + 0) h,
    entCoeff_BJetModeOp_zero_succ (by norm_num) (by norm_num)]
  have hOm : OmegaVal 2 (1 / 4) = 3 / 2 := OmegaVal_two_quarter
  have hs2 : sgnPlus 2 = 1 := by simp [sgnPlus_def]
  have hsq : Real.sqrt ((3 / 2 : ℝ) * (3 / 2)) = 3 / 2 := by
    rw [← sq, Real.sqrt_sq (by norm_num)]
  have hstP : stokesPCoeff 2 0 = 3 := by simp [stokesPCoeff_def]
  have hstA : stokesACoeff 2 0 = 4 := by simp [stokesACoeff_def]
  rw [add_zero, hOm, hs2, hsq, hstP, hstA, Sign.cSqrt_pos, Sign.toComplex_pos]
  norm_num

theorem coeffAb_eq {r : ℝ} (hr : IsSeparatingRadius 2 r) : coeffAb r = (-15 / 8 : ℂ) := by
  have hs1 : sgnPlus 1 = 1 := by simp [sgnPlus_def]
  have hs2 : sgnPlus 2 = 1 := by simp [sgnPlus_def]
  rw [coeffAb_def, show BJetModeOp 2 0 1 1 = BJetModeOp 2 0 1 (-(-1)) from rfl,
    sesqForm_B01_P01_diag_formula hr (-1) (by decide) (Or.inr rfl) (by decide) (by decide),
    show (2 : ℤ) + (-1 : ℤ) = 1 by ring, OmegaVal_two_quarter, OmegaVal_one_quarter_sq,
    hs1, hs2, Sign.toReal_pos]
  norm_num

theorem coeffAc_eq {r : ℝ} (hr : IsSeparatingRadius 2 r) : coeffAc r = (39 / 8 : ℂ) := by
  have hs2 : sgnPlus 2 = 1 := by simp [sgnPlus_def]
  have hs3 : sgnPlus 3 = 1 := by simp [sgnPlus_def]
  rw [coeffAc_def,
    sesqForm_B01_P01_diag_formula hr 1 (by decide) (Or.inr rfl) (by decide) (by decide),
    show (2 : ℤ) + (1 : ℤ) = 3 by ring, OmegaVal_two_quarter, OmegaVal_three_quarter_sq,
    hs2, hs3, Sign.toReal_pos]
  norm_num

theorem coeffBa_eq : coeffBa = 0 := by
  rw [coeffBa_def, sesqForm_BJetModeOp_fEig,
    ite_eq_left_iff.mpr fun h ↦ absurd (by ring : (2 : ℤ) = 0 + 2) h,
    entCoeff_BJetModeOp_zero_succ (by norm_num) (by norm_num)]
  have hOm0 : OmegaVal 0 (1 / 4) = 1 / 2 := OmegaVal_zero_quarter
  have hOm2 : OmegaVal 2 (1 / 4) = 3 / 2 := OmegaVal_two_quarter
  have hs0 : sgnPlus 0 = 1 := by simp [sgnPlus_def]
  have hs2 : sgnPlus 2 = 1 := by simp [sgnPlus_def]
  have hstP : stokesPCoeff 2 2 = -2 := by simp [stokesPCoeff_def]
  have hstA : stokesACoeff 2 2 = -2 := by simp [stokesACoeff_def]
  rw [zero_add, hOm0, hOm2, hs0, hs2, hstP, hstA, Sign.cSqrt_neg, Sign.cSqrt_pos,
    Sign.toComplex_neg, Sign.toComplex_pos]
  norm_num

theorem coeffBb_eq {r : ℝ} (hr : IsSeparatingRadius 2 r) : coeffBb r = 0 := by
  rw [coeffBb_def, PJetModeXY_zero_one hr, sesqForm_BJetModeOp_calP_single hr]
  have hterm (τ : Sign) :
      entCoeff 2 (BJetModeOp 2 0 1 1) 2 (0 + 1) .pos τ *
          entCoeff 2 (BJetModeOp 2 0 1 1) (0 + 1) 0 τ .neg *
          generalResidue 2 r [(0, .neg), (0 + 1, τ)] =
        (I / 4 : ℂ) *
          ((Real.sqrt (3 / 2 * OmegaVal 1 (1 / 4)) : ℝ) : ℂ) *
          ((Real.sqrt (OmegaVal 1 (1 / 4) * (1 / 2)) : ℝ) : ℂ) := by
    rw [show (2 : ℤ) = (0 + 1) + 1 by ring,
      entCoeff_BJetModeOp_zero_succ (n := 1) (by norm_num) (by norm_num),
      entCoeff_BJetModeOp_zero_succ (n := 1) (by norm_num) (by norm_num),
      show (0 : ℤ) + 1 = 1 by ring, show (1 : ℤ) + 1 = 2 by ring,
      generalResidue_two_left hr (Or.inl rfl) (by cases τ <;> decide),
      omegaVal_one_sub_three_fourths, OmegaVal_zero_quarter, OmegaVal_two_quarter]
    have hs0 : sgnPlus 0 = 1 := by simp [sgnPlus_def]
    have hs1 : sgnPlus 1 = 1 := by simp [sgnPlus_def]
    have hs2 : sgnPlus 2 = 1 := by simp [sgnPlus_def]
    have hstP : stokesPCoeff 1 1 = -2 := by simp [stokesPCoeff_def]
    have hstA : stokesACoeff 1 1 = -2 := by simp [stokesACoeff_def]
    have hx2 : (OmegaVal 1 (1 / 4) : ℂ) ^ 2 = 5 / 4 := by
      rw [← Complex.ofReal_pow, OmegaVal_one_quarter_sq]; push_cast; rfl
    have hden : ((1 / 2 - τ.toReal * OmegaVal 1 (1 / 4) : ℝ) : ℂ) ≠ 0 := by
      rw [← omegaVal_one_sub_three_fourths]
      exact Complex.ofReal_ne_zero.2 (omegaVal_sub_three_fourths_ne_zero
        (by cases τ <;> decide) (by cases τ <;> decide))
    rw [hs0, hs1, hs2, hstP, hstA, Sign.toComplex_pos, Sign.toComplex_neg,
      Sign.cSqrt_pos, Sign.cSqrt_neg, star_one]
    cases τ
    · simp only [Sign.toReal_pos, Sign.toComplex_pos, Sign.cSqrt_pos,
        one_mul, mul_one, star_one] at hden ⊢
      push_cast at hden ⊢
      generalize (OmegaVal 1 (1 / 4) : ℂ) = x at hx2 hden
      have h12 : (1 - 2 * x : ℂ) ≠ 0 := fun h ↦
        hden (by linear_combination (1 / 2 : ℂ) * h)
      rw [show (1 / 2 - x : ℂ) = (1 - 2 * x) / 2 by ring, inv_div]
      field_simp [h12]
      ring_nf
      rw [hx2]
      ring
    · simp only [Sign.toReal_neg, Sign.toComplex_neg, Sign.cSqrt_neg,
        star_def, Complex.conj_I] at hden ⊢
      push_cast at hden ⊢
      generalize (OmegaVal 1 (1 / 4) : ℂ) = x at hx2 hden
      have h12 : (1 + 2 * x : ℂ) ≠ 0 := fun h ↦
        hden (by linear_combination (1 / 2 : ℂ) * h)
      rw [show (1 / 2 - (-1 : ℂ) * x : ℂ) = (1 + 2 * x) / 2 by ring, inv_div]
      field_simp [h12]
      ring_nf
      rw [I_sq, hx2]
      ring
  rw [hterm .pos, hterm .neg, sub_self]

theorem coeffCa_eq : coeffCa = (7 / 8 : ℂ) := by
  rw [coeffCa_def, sesqForm_BJetModeOp_fEig,
    ite_eq_left_iff.mpr fun h ↦ absurd (by ring : (0 : ℤ) = 0 + 0) h,
    entCoeff_BJetModeOp_zero_succ (by norm_num) (by norm_num)]
  have hOm : OmegaVal 0 (1 / 4) = 1 / 2 := OmegaVal_zero_quarter
  have hs0 : sgnPlus 0 = 1 := by simp [sgnPlus_def]
  have hsq : Real.sqrt ((1 / 2 : ℝ) * (1 / 2)) = 1 / 2 := by
    rw [← sq, Real.sqrt_sq (by norm_num)]
  have hstP : stokesPCoeff 2 0 = 3 := by simp [stokesPCoeff_def]
  have hstA : stokesACoeff 2 0 = 4 := by simp [stokesACoeff_def]
  rw [add_zero, hOm, hs0, hsq, hstP, hstA, Sign.cSqrt_neg, Sign.toComplex_neg,
    star_def, Complex.conj_I]
  ring_nf
  rw [I_sq]
  norm_num

theorem coeffCb_eq {r : ℝ} (hr : IsSeparatingRadius 2 r) : coeffCb r = (-3 / 16 : ℂ) := by
  have hs0 : sgnPlus 0 = 1 := by simp [sgnPlus_def]
  have hsm1 : sgnPlus (-1) = -1 := by simp [sgnPlus_def]
  have hsq : OmegaVal (-1) (1 / 4) ^ 2 = 3 / 4 := by
    rw [OmegaVal_neg_one_quarter, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [coeffCb_def, show BJetModeOp 2 0 1 1 = BJetModeOp 2 0 1 (-(-1)) from rfl,
    sesqForm_B01_P01_diag_formula hr (-1) (by decide) (Or.inl rfl) (by decide) (by decide),
    show (0 : ℤ) + (-1 : ℤ) = -1 by ring, OmegaVal_zero_quarter, hsq, hs0, hsm1,
    Sign.toReal_neg]
  norm_num

theorem coeffCc_eq {r : ℝ} (hr : IsSeparatingRadius 2 r) : coeffCc r = (-5 / 8 : ℂ) := by
  have hs0 : sgnPlus 0 = 1 := by simp [sgnPlus_def]
  have hs1 : sgnPlus 1 = 1 := by simp [sgnPlus_def]
  rw [coeffCc_def,
    sesqForm_B01_P01_diag_formula hr 1 (by decide) (Or.inl rfl) (by decide) (by decide),
    show (0 : ℤ) + (1 : ℤ) = 1 by ring, OmegaVal_zero_quarter, OmegaVal_one_quarter_sq,
    hs0, hs1, Sign.toReal_neg]
  norm_num

/-- Quadratic `ε²` diagonal `(2, +)` entry `\mathfrak{B}_{0,2} f₂⁺, f₂⁺ = α₂ = 9/8`. -/
theorem sesqForm_kBJetOp_zero_two_pos {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    sesqForm (kBJetOp 2 r 0 2 (inclYX (fEig 2 .pos (1 / 4))))
      (inclYX (fEig 2 .pos (1 / 4))) = (alpha2Val : ℂ) := by
  rw [sesqForm_kBJetOp_zero_two_pos_eq hr, coeffAa_eq, coeffAb_eq hr, coeffAc_eq hr,
    alpha2Val_def]
  norm_num

/-- Quadratic `ε²` diagonal `(0, -)` entry `\mathfrak{B}_{0,2} f₀⁻, f₀⁻ = γ₂ = 1/16`. -/
theorem sesqForm_kBJetOp_zero_two_neg {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    sesqForm (kBJetOp 2 r 0 2 (inclYX (fEig 0 .neg (1 / 4))))
      (inclYX (fEig 0 .neg (1 / 4))) = (gamma2Val : ℂ) := by
  rw [sesqForm_kBJetOp_zero_two_neg_eq hr, coeffCa_eq, coeffCb_eq hr, coeffCc_eq hr,
    gamma2Val_def]
  norm_num

/-- Quadratic `ε²` off-diagonal entry `(\mathfrak{B}_{0,2} f₀⁻, f₂⁺) = i β₁ = 0`. -/
theorem sesqForm_kBJetOp_zero_two_offdiag {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    sesqForm (kBJetOp 2 r 0 2 (inclYX (fEig 0 .neg (1 / 4))))
      (inclYX (fEig 2 .pos (1 / 4))) = 0 := by
  rw [sesqForm_kBJetOp_zero_two_offdiag_eq hr, coeffBa_eq, coeffBb_eq hr, add_zero]

theorem sesqForm_kBJetOp_zero_two_offdiag_re {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    (-I * sesqForm (kBJetOp 2 r 0 2 (inclYX (fEig 0 .neg (1 / 4))))
      (inclYX (fEig 2 .pos (1 / 4)))).re = beta1Val := by
  rw [sesqForm_kBJetOp_zero_two_offdiag hr, mul_zero, Complex.zero_re, beta1Val_def]

theorem sesqForm_kBJetOp_zero_two_offdiag_symm {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    sesqForm (kBJetOp 2 r 0 2 (inclYX (fEig 2 .pos (1 / 4))))
      (inclYX (fEig 0 .neg (1 / 4))) = 0 := by
  have hp0 := P0_Y_fEig_zero_neg hr
  have hp2 := P0_Y_fEig_two_pos hr
  have h1 := sesqForm_symP0_fEig 2 r (kBInnerJetOp 2 r 0 2) hp2 hp0
  have h2 := sesqForm_symP0_fEig 2 r (kBInnerJetOp 2 r 0 2) hp0 hp2
  have hstar : sesqForm (kBJetOp 2 r 0 2 (inclYX (fEig 2 .pos (1 / 4))))
      (inclYX (fEig 0 .neg (1 / 4))) =
      star (sesqForm (kBJetOp 2 r 0 2 (inclYX (fEig 0 .neg (1 / 4))))
        (inclYX (fEig 2 .pos (1 / 4)))) := by
    rw [kBJetOp_def, h1, h2, star_add, star_mul, star_mul,
      show star (1 / 2 : ℂ) = 1 / 2 by norm_num,
      ← sesqForm_symm (kBInnerJetOp 2 r 0 2 (fEig 0 .neg (1 / 4))) (inclYX (fEig 2 .pos (1 / 4))),
      ← sesqForm_symm (inclYX (fEig 0 .neg (1 / 4))) (kBInnerJetOp 2 r 0 2 (fEig 2 .pos (1 / 4)))]
    ring
  rw [hstar, sesqForm_kBJetOp_zero_two_offdiag hr, star_zero]

/-! ### 4. Specializations at `r0Default = 1 / 8` -/

theorem kBJetOp_r0Default_linear_quadratic :
    sesqForm (kBJetOp 2 r0Default 1 0 (inclYX (fEig 2 .pos (1 / 4))))
        (inclYX (fEig 2 .pos (1 / 4))) = (alpha1Val : ℂ) ∧
    sesqForm (kBJetOp 2 r0Default 1 0 (inclYX (fEig 0 .neg (1 / 4))))
        (inclYX (fEig 0 .neg (1 / 4))) = (gamma1Val : ℂ) ∧
    sesqForm (kBJetOp 2 r0Default 0 2 (inclYX (fEig 2 .pos (1 / 4))))
        (inclYX (fEig 2 .pos (1 / 4))) = (alpha2Val : ℂ) ∧
    sesqForm (kBJetOp 2 r0Default 0 2 (inclYX (fEig 0 .neg (1 / 4))))
        (inclYX (fEig 2 .pos (1 / 4))) = 0 ∧
    sesqForm (kBJetOp 2 r0Default 0 2 (inclYX (fEig 0 .neg (1 / 4))))
        (inclYX (fEig 0 .neg (1 / 4))) = (gamma2Val : ℂ) :=
  ⟨sesqForm_kBJetOp_one_zero_pos isSeparatingRadius_r0Default,
   sesqForm_kBJetOp_one_zero_neg isSeparatingRadius_r0Default,
   sesqForm_kBJetOp_zero_two_pos isSeparatingRadius_r0Default,
   sesqForm_kBJetOp_zero_two_offdiag isSeparatingRadius_r0Default,
   sesqForm_kBJetOp_zero_two_neg isSeparatingRadius_r0Default⟩

end Papers.arxiv_2401_14689

end
