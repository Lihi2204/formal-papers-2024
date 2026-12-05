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
public import Papers.arxiv_2401_14689.EntanglementFormulas
public import Papers.arxiv_2401_14689.QuadraticAndCubicCoeffs
public import Papers.arxiv_2401_14689.QuarticBeta3Aux
public import Papers.arxiv_2401_14689.QuarticBeta3EvalHelpers

import Papers.arxiv_2401_14689.ProjectorJets
import Papers.arxiv_2401_14689.QuadraticCoeffsAux
import Papers.arxiv_2401_14689.CubicBeta2Aux

/-!
# Quartic Off-Diagonal Decomposition of `β₃` (`beta3formula` / `beta3expfin`)

Section 4 of Berti–Maspero–Ventura (`arXiv:2401.14689`, `PD7.tex` L2199–2421, L2498–2543):
Fourier selection rule (`nodelta`, `PD7.tex` L2219–2224) and exact decomposition
`sesqForm_kBJetOp_zero_four_offdiag_eq` of the `(0, -) ↔ (2, +)` matrix entry of
`kBJetOp 2 r 0 4` into `beta3Part1Sum r + beta3Part2Sum r`.

## Formalization notes

None in this module.

## Source notes

* `PD7.tex` L2220 repeats the subscript `\ell_1` instead of `\ell_{p+1}`.
* `PD7.tex` L2224 writes `-\kappa_{p+1}-\kappa_{p+q}` omitting the intermediate ellipsis.
* `PD7.tex` L2226 lists `\mathcal{B}_2 \widehat{P}_2, \widehat{P}_2^* \mathcal{B}_2` twice in
  place of `\mathcal{B}_3 P_1, P_1^* \mathcal{B}_3, \mathcal{B}_1 \widehat{P}_3,
  \widehat{P}_3^* \mathcal{B}_1`.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_14689

open Complex Filter TauCeti
open scoped Topology ComplexConjugate

/-! ### 1. Harmonic selection rule (`nodelta`, `PD7.tex` L2219–2224) -/

private theorem sesqForm_BJetModeOp_mode_mode_eq_zero (i n : ℕ) (κ k₁ k₂ : ℤ)
    {u v : YSpace} (hu : ∀ m : ℤ, m ≠ k₁ → u.coeff m = 0)
    (hv : ∀ m : ℤ, m ≠ k₂ → v.coeff m = 0) (hk : k₂ ≠ k₁ + κ) :
    sesqForm (BJetModeOp 2 i n κ u) (inclYX v) = 0 := by
  have hus : u = CircleSobolev.single k₁ (u.coeff k₁) :=
    CircleSobolev.ext <| funext fun m ↦ by by_cases hm : m = k₁ <;> simp [hm, hu m]
  have hvs : v = CircleSobolev.single k₂ (v.coeff k₂) :=
    CircleSobolev.ext <| funext fun m ↦ by by_cases hm : m = k₂ <;> simp [hm, hv m]
  rw [hus, hvs, sesqForm_eq_tsum, tsum_eq_single k₂]
  · simp [(isModeShift_BJetModeOp 2 i n κ).coeff_eq_zero _ hk]
  · intro m hm; simp [hm]

/-- Fourier selection rule (`nodelta`, `PD7.tex` L2219–2224): a two-sided resolvent matrix
element `(B_{i₀,n₀}^{[κ₀]} \mathcal{P}[...] f_{j₁}^{σ₁}, \mathcal{P}[...] f_{j₂}^{σ₂})`
vanishes unless `j₁ + κ₀ + ∑ κ_left = j₂ + ∑ κ_right`. -/
theorem sesqForm_BJetModeOp_calP_calP_eq_zero_of_ne {r : ℝ} (hr : IsSeparatingRadius 2 r)
    (i₀ n₀ : ℕ) (κ₀ : ℤ) (ls₁ ls₂ : List ((ℕ × ℕ) × ℤ))
    (h₁ : ls₁ ≠ []) (h₂ : ls₂ ≠ []) (j₁ j₂ : ℤ) (σ₁ σ₂ : Sign)
    (hne : j₂ + (ls₂.map Prod.snd).sum ≠ j₁ + (ls₁.map Prod.snd).sum + κ₀) :
    sesqForm
        (BJetModeOp 2 i₀ n₀ κ₀
          (calP 2 r (ls₁.map fun x ↦ BJetModeOp 2 x.1.1 x.1.2 x.2)
            (inclYX (fEig j₁ σ₁ (1 / 4)))))
        (inclYX
          (calP 2 r (ls₂.map fun x ↦ BJetModeOp 2 x.1.1 x.1.2 x.2)
            (inclYX (fEig j₂ σ₂ (1 / 4))))) = 0 :=
  sesqForm_BJetModeOp_mode_mode_eq_zero i₀ n₀ κ₀
    (j₁ + (ls₁.map Prod.snd).sum) (j₂ + (ls₂.map Prod.snd).sum)
    (fun m hm ↦ coeff_calP_BJetModeOp_ne_zero hr ls₁ h₁ j₁ m σ₁ hm)
    (fun m hm ↦ coeff_calP_BJetModeOp_ne_zero hr ls₂ h₂ j₂ m σ₂ hm)
    hne

/-! ### 2. Termwise expansions of the nine operators in `kBJetOp 2 r 0 4` -/

private theorem kB04_B04_left :
    sesqForm (BJetOp 2 0 4 (fEig 0 .neg (1 / 4))) (inclYX (fEig 2 .pos (1 / 4))) =
      beta3TermTheta := by
  have h0 (κ : ℤ) (hk : κ ≠ 2) :
      sesqForm (BJetModeOp 2 0 4 κ (fEig 0 .neg (1 / 4))) (inclYX (fEig 2 .pos (1 / 4))) = 0 := by
    rw [sesqForm_BJetModeOp_fEig]; simp [hk.symm]
  rw [BJetOp_zero_four_eq]
  simp only [add_apply, sesqForm_add_left, h0 (-4) (by decide), h0 (-2) (by decide),
    h0 0 (by decide), h0 4 (by decide), zero_add, add_zero, beta3TermTheta_def]

private theorem kB04_B03_P01_left {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    sesqForm (BJetOp 2 0 3 (PJetY 2 r 0 1 (fEig 0 .neg (1 / 4))))
      (inclYX (fEig 2 .pos (1 / 4))) = beta3TermI r + beta3TermII r := by
  have zL (κ₁ κ₂ : ℤ) (hk : 2 ≠ (0 + κ₂) + κ₁) :=
    sesqForm_BJetModeOp_PJetModeXY_zero_one_eq_zero hr 0 3 κ₁ κ₂ 0 2 .neg .pos hk
  rw [PJetY_def, ContinuousLinearMap.comp_apply, PJetXY_zero_one_eq hr, BJetOp_zero_three_eq]
  simp only [add_apply, map_add, sesqForm_add_left]
  rw [zL (-3) (-1) (by decide), zL (-3) 1 (by decide), zL (-1) (-1) (by decide),
    zL (-1) 1 (by decide), zL 1 (-1) (by decide), zL 3 1 (by decide),
    PJetModeXY_zero_one hr (-1), PJetModeXY_zero_one hr 1, ← beta3TermII_def, ← beta3TermI_def]
  ring

private theorem kB04_B03_P01_right {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    sesqForm (inclYX (fEig 0 .neg (1 / 4)))
      (BJetOp 2 0 3 (PJetY 2 r 0 1 (fEig 2 .pos (1 / 4)))) = beta3TermVa r + beta3TermVIa r := by
  have zR (κ₁ κ₂ : ℤ) (hk : 2 + κ₂ ≠ 0 + κ₁) :=
    sesqForm_BJetModeOp_PJetModeXY_zero_one_eq_zero_right hr 0 3 κ₁ κ₂ 0 2 .neg .pos hk
  rw [← sesqForm_BJetOp 2 0 3, PJetY_def, ContinuousLinearMap.comp_apply, PJetXY_zero_one_eq hr,
    BJetOp_zero_three_eq]
  simp only [add_apply, map_add, sesqForm_add_left, sesqForm_add_right]
  rw [zR (-3) (-1) (by decide), zR (-3) 1 (by decide), zR (-1) (-1) (by decide),
    zR (-1) 1 (by decide), zR 1 1 (by decide), zR 3 (-1) (by decide),
    PJetModeXY_zero_one hr (-1), PJetModeXY_zero_one hr 1,
    ← beta3TermVa_right hr, ← beta3TermVIa_right hr]
  ring

private theorem kB04_B02_Q_P02_left {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    sesqForm (BJetOp 2 0 2 ((1 - P0_Y 2 r) (PJetY 2 r 0 2 (fEig 0 .neg (1 / 4)))))
        (inclYX (fEig 2 .pos (1 / 4))) =
      beta3TermIIIa r + beta3TermIIIb r + beta3TermIVa r + beta3TermIVb r + beta3TermIVc r := by
  have zL (κ₁ κ₂ : ℤ) (hκ₂ : κ₂ = -2 ∨ κ₂ = 0 ∨ κ₂ = 2) (hk : 2 ≠ κ₂ + κ₁) :=
    sesqForm_BJetModeOp_left_mode_eq_zero 0 2 κ₁ κ₂ 2 .pos
      (fun m hm ↦ coeff_one_sub_P0_Y_PJetModeXY_zero_two hr hκ₂ 0 m .neg (by omega)) hk
  rw [PJetY_def, ContinuousLinearMap.comp_apply, PJetXY_zero_two_eq hr, BJetOp_zero_two_eq]
  simp only [add_apply, map_add, sesqForm_add_left]
  rw [zL (-2) (-2) (Or.inl rfl) (by decide), zL (-2) 0 (Or.inr (Or.inl rfl)) (by decide),
    zL (-2) 2 (Or.inr (Or.inr rfl)) (by decide), zL 0 (-2) (Or.inl rfl) (by decide),
    zL 0 0 (Or.inr (Or.inl rfl)) (by decide), zL 2 (-2) (Or.inl rfl) (by decide),
    zL 2 2 (Or.inr (Or.inr rfl)) (by decide),
    PJetModeXY_zero_two_two hr, PJetModeXY_zero_two_zero hr]
  simp only [add_apply, map_add, sesqForm_add_left, ← beta3TermIIIa_def, ← beta3TermIIIb_def,
    ← beta3TermIVa_def, ← beta3TermIVb_def, ← beta3TermIVc_def]
  ring

private theorem kB04_B02_Q_P02_right {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    sesqForm (inclYX (fEig 0 .neg (1 / 4)))
        (BJetOp 2 0 2 ((1 - P0_Y 2 r) (PJetY 2 r 0 2 (fEig 2 .pos (1 / 4))))) =
      beta3TermIIIa r + beta3TermIVa r + beta3TermVc r + beta3TermVe r + beta3TermVIc r := by
  have zR (κ₁ κ₂ : ℤ) (hκ₂ : κ₂ = -2 ∨ κ₂ = 0 ∨ κ₂ = 2) (hk : 2 + κ₂ ≠ 0 + κ₁) :=
    sesqForm_BJetModeOp_right_mode_eq_zero 0 2 κ₁ 0 (2 + κ₂) .neg
      (fun m hm ↦ coeff_one_sub_P0_Y_PJetModeXY_zero_two hr hκ₂ 2 m .pos (by omega)) hk
  rw [← sesqForm_BJetOp 2 0 2, PJetY_def, ContinuousLinearMap.comp_apply, PJetXY_zero_two_eq hr,
    BJetOp_zero_two_eq]
  simp only [add_apply, map_add, sesqForm_add_left, sesqForm_add_right]
  rw [zR (-2) (-2) (Or.inl rfl) (by decide), zR (-2) 0 (Or.inr (Or.inl rfl)) (by decide),
    zR (-2) 2 (Or.inr (Or.inr rfl)) (by decide), zR 0 0 (Or.inr (Or.inl rfl)) (by decide),
    zR 0 2 (Or.inr (Or.inr rfl)) (by decide), zR 2 (-2) (Or.inl rfl) (by decide),
    zR 2 2 (Or.inr (Or.inr rfl)) (by decide),
    PJetModeXY_zero_two_neg_two hr, PJetModeXY_zero_two_zero hr]
  simp only [add_apply, map_add, sesqForm_add_right, ← beta3TermIVa_right hr, ← beta3TermVc_def,
    ← beta3TermIIIa_right hr, ← beta3TermVIc_def, ← beta3TermVe_def]
  ring

private theorem kB04_B01_Q_P03_left {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    sesqForm (BJetOp 2 0 1 ((1 - P0_Y 2 r) (PJetY 2 r 0 3 (fEig 0 .neg (1 / 4)))))
        (inclYX (fEig 2 .pos (1 / 4))) =
      beta3TermVa r + beta3TermVb r + beta3TermVcHat r + beta3TermVd r + beta3TermVeHat r +
        beta3TermVf r + beta3TermVg r + beta3TermVh r + beta3TermVIa r + beta3TermVIb r +
        beta3TermVIcHat r + beta3TermVId r := by
  have zL (κ₁ κ₂ : ℤ) (hκ₂ : κ₂ = -3 ∨ κ₂ = -1 ∨ κ₂ = 1 ∨ κ₂ = 3) (hk : 2 ≠ κ₂ + κ₁) :=
    sesqForm_BJetModeOp_left_mode_eq_zero 0 1 κ₁ κ₂ 2 .pos
      (fun m hm ↦ coeff_PJetModeXY_zero_three_ne_zero hr hκ₂ 0 m .neg (by omega)) hk
  rw [PJetY_def, ContinuousLinearMap.comp_apply, PJetXY_zero_three_eq hr]
  simp only [add_apply, map_add]
  rw [one_sub_P0_Y_PJetModeXY_zero_three hr (Or.inl rfl) .neg (Or.inl rfl),
    one_sub_P0_Y_PJetModeXY_zero_three hr (Or.inl rfl) .neg (Or.inr (Or.inl rfl)),
    one_sub_P0_Y_PJetModeXY_zero_three hr (Or.inl rfl) .neg (Or.inr (Or.inr (Or.inl rfl))),
    one_sub_P0_Y_PJetModeXY_zero_three hr (Or.inl rfl) .neg (Or.inr (Or.inr (Or.inr rfl))),
    BJetOp_zero_one_eq]
  simp only [add_apply, sesqForm_add_left]
  rw [zL (-1) (-3) (Or.inl rfl) (by decide),
    zL (-1) (-1) (Or.inr (Or.inl rfl)) (by decide),
    zL (-1) 1 (Or.inr (Or.inr (Or.inl rfl))) (by decide),
    zL 1 (-3) (Or.inl rfl) (by decide),
    zL 1 (-1) (Or.inr (Or.inl rfl)) (by decide),
    zL 1 3 (Or.inr (Or.inr (Or.inr rfl))) (by decide),
    PJetModeXY_zero_three_pos_one hr, PJetModeXY_zero_three_pos_three hr]
  simp only [add_apply, map_add, sesqForm_add_left, ← beta3TermVa_def, ← beta3TermVb_def,
    ← beta3TermVd_def, ← beta3TermVeHat_def, ← beta3TermVcHat_def, ← beta3TermVf_def,
    ← beta3TermVg_def, ← beta3TermVh_def, ← beta3TermVIa_def, ← beta3TermVIb_def,
    ← beta3TermVIcHat_def, ← beta3TermVId_def]
  ring

private theorem kB04_B01_Q_P03_right {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    sesqForm (inclYX (fEig 0 .neg (1 / 4)))
        (BJetOp 2 0 1 ((1 - P0_Y 2 r) (PJetY 2 r 0 3 (fEig 2 .pos (1 / 4))))) =
      beta3TermI r + beta3TermII r + beta3TermIIIbHat r + beta3TermIVbHat r + beta3TermIVcHat r +
        beta3TermVb r + beta3TermVd r + beta3TermVf r + beta3TermVg r + beta3TermVh r +
        beta3TermVIb r + beta3TermVId r := by
  have zR (κ₁ κ₂ : ℤ) (hκ₂ : κ₂ = -3 ∨ κ₂ = -1 ∨ κ₂ = 1 ∨ κ₂ = 3) (hk : 2 + κ₂ ≠ 0 + κ₁) :=
    sesqForm_BJetModeOp_right_mode_eq_zero 0 1 κ₁ 0 (2 + κ₂) .neg
      (fun m hm ↦ coeff_PJetModeXY_zero_three_ne_zero hr hκ₂ 2 m .pos (by omega)) hk
  rw [← sesqForm_BJetOp 2 0 1, PJetY_def, ContinuousLinearMap.comp_apply, PJetXY_zero_three_eq hr]
  simp only [add_apply, map_add]
  rw [one_sub_P0_Y_PJetModeXY_zero_three hr (Or.inr rfl) .pos (Or.inl rfl),
    one_sub_P0_Y_PJetModeXY_zero_three hr (Or.inr rfl) .pos (Or.inr (Or.inl rfl)),
    one_sub_P0_Y_PJetModeXY_zero_three hr (Or.inr rfl) .pos (Or.inr (Or.inr (Or.inl rfl))),
    one_sub_P0_Y_PJetModeXY_zero_three hr (Or.inr rfl) .pos (Or.inr (Or.inr (Or.inr rfl))),
    BJetOp_zero_one_eq]
  simp only [add_apply, sesqForm_add_left, sesqForm_add_right]
  rw [zR (-1) (-1) (Or.inr (Or.inl rfl)) (by decide),
    zR (-1) 1 (Or.inr (Or.inr (Or.inl rfl))) (by decide),
    zR (-1) 3 (Or.inr (Or.inr (Or.inr rfl))) (by decide),
    zR 1 (-3) (Or.inl rfl) (by decide),
    zR 1 1 (Or.inr (Or.inr (Or.inl rfl))) (by decide),
    zR 1 3 (Or.inr (Or.inr (Or.inr rfl))) (by decide),
    PJetModeXY_zero_three_neg_three hr, PJetModeXY_zero_three_neg_one hr]
  simp only [add_apply, map_add, sesqForm_add_right, ← beta3TermII_right hr,
    ← beta3TermVd_right hr, ← beta3TermIVbHat_def, ← beta3TermVh_right hr,
    ← beta3TermI_right hr, ← beta3TermVIb_right hr, ← beta3TermVb_right hr,
    ← beta3TermIIIbHat_def, ← beta3TermIVcHat_def, ← beta3TermVg_right hr,
    ← beta3TermVf_right hr, ← beta3TermVId_right hr]
  ring

private theorem kB04_L_combined {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    -(1 / 2 : ℂ) *
        (sesqForm (BJetOp 2 0 1 (PJetY 2 r 0 1 (P0_Y 2 r (PJetY 2 r 0 2 (fEig 0 .neg (1 / 4))))))
          (inclYX (fEig 2 .pos (1 / 4))) +
        sesqForm (inclYX (fEig 0 .neg (1 / 4)))
          (BJetOp 2 0 1 (PJetY 2 r 0 1 (P0_Y 2 r (PJetY 2 r 0 2 (fEig 2 .pos (1 / 4))))))) =
      beta3TermL r := by
  have zL (κ₁ κ₂ : ℤ) (j : ℤ) (σ : Sign) (hk : 2 ≠ (j + κ₂) + κ₁) :=
    sesqForm_BJetModeOp_PJetModeXY_zero_one_eq_zero hr 0 1 κ₁ κ₂ j 2 σ .pos hk
  have zR (κ₁ κ₂ : ℤ) (j : ℤ) (σ : Sign) (hk : j + κ₂ ≠ 0 + κ₁) :=
    sesqForm_BJetModeOp_PJetModeXY_zero_one_eq_zero_right hr 0 1 κ₁ κ₂ 0 j .neg σ hk
  have hL :
      sesqForm (BJetOp 2 0 1 (PJetY 2 r 0 1 (P0_Y 2 r (PJetY 2 r 0 2 (fEig 0 .neg (1 / 4))))))
          (inclYX (fEig 2 .pos (1 / 4))) =
        beta3Zeta3 r * coeffBb r + beta3Zeta1 r * coeffAc r + beta3Zeta1 r * coeffAb r := by
    rw [PJetY_def (n := 2), ContinuousLinearMap.comp_apply, PJetXY_zero_two_eq hr]
    simp only [add_apply, map_add, P0_Y_PJetModeXY_zero_two_neg_two_neg_eq_zero hr,
      P0_Y_PJetModeXY_zero_two_zero_neg hr, P0_Y_PJetModeXY_zero_two_two_neg hr, zero_add]
    simp only [PJetY_def, ContinuousLinearMap.comp_apply, PJetXY_zero_one_eq hr,
      BJetOp_zero_one_eq, add_apply, map_add, map_smul, sesqForm_add_left, sesqForm_smul_left]
    rw [zL (-1) (-1) 0 .neg (by decide), zL (-1) 1 0 .neg (by decide),
      zL 1 (-1) 0 .neg (by decide), zL (-1) (-1) 2 .pos (by decide),
      zL 1 1 2 .pos (by decide), ← coeffBb_def, ← coeffAc_def, ← coeffAb_def]
    ring
  have hp4 := psmirabilis_B01 hr 1 1 omegaVal_zero_neg_eq_two_pos
  have hp5 := psmirabilis_B01 hr 1 (-1) (rfl : omegaVal 0 .neg (muBar 2) = _)
  have hp6 := psmirabilis_B01 hr (-1) 1 (rfl : omegaVal 0 .neg (muBar 2) = _)
  rw [neg_neg] at hp6
  have hR :
      sesqForm (inclYX (fEig 0 .neg (1 / 4)))
          (BJetOp 2 0 1 (PJetY 2 r 0 1 (P0_Y 2 r (PJetY 2 r 0 2 (fEig 2 .pos (1 / 4)))))) =
        star (beta3Zeta4 r) * coeffBb r + star (beta3Zeta2 r) * coeffCb r +
          star (beta3Zeta2 r) * coeffCc r := by
    rw [← sesqForm_BJetOp 2 0 1, PJetY_def (n := 2), ContinuousLinearMap.comp_apply,
      PJetXY_zero_two_eq hr]
    simp only [add_apply, map_add, P0_Y_PJetModeXY_zero_two_neg_two_pos hr,
      P0_Y_PJetModeXY_zero_two_zero_pos hr, P0_Y_PJetModeXY_zero_two_two_pos_eq_zero hr, add_zero]
    simp only [PJetY_def, ContinuousLinearMap.comp_apply, PJetXY_zero_one_eq hr,
      BJetOp_zero_one_eq, add_apply, map_add, map_smul,
      sesqForm_add_left, sesqForm_add_right, sesqForm_smul_right]
    rw [zR (-1) 1 0 .neg (by decide), zR 1 (-1) 0 .neg (by decide),
      zR (-1) (-1) 2 .pos (by decide), zR (-1) 1 2 .pos (by decide),
      zR 1 1 2 .pos (by decide), ← hp4, ← hp5, ← hp6,
      ← coeffBb_def, ← coeffCb_def, ← coeffCc_def]
    ring
  rw [hL, hR, beta3TermL_eq hr]; ring

/-! ### 3. Main quartic `β₃` decomposition (`beta3formula` / `beta3expfin`) -/

/-- Exact decomposition (`beta3formula` / `beta3expfin`, `PD7.tex` L2316–2373) of the `(0, -) ↔
(2, +)` off-diagonal entry of `kBJetOp 2 r 0 4` into `beta3Part1Sum r + beta3Part2Sum r`. -/
theorem sesqForm_kBJetOp_zero_four_offdiag_eq {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    sesqForm (kBJetOp 2 r 0 4 (inclYX (fEig 0 .neg (1 / 4)))) (inclYX (fEig 2 .pos (1 / 4))) =
      beta3Part1Sum r + beta3Part2Sum r := by
  rw [kBJetOp_zero_four, symP0_sub, symP0_add, symP0_add, symP0_add,
    sub_eq_add_neg, add_apply, add_apply, add_apply, add_apply, neg_apply,
    sesqForm_add_left, sesqForm_add_left, sesqForm_add_left, sesqForm_add_left,
    sesqForm_neg_left]
  simp only [sesqForm_symP0_fEig 2 r _ (P0_Y_fEig_zero_neg hr) (P0_Y_fEig_two_pos hr),
    ContinuousLinearMap.comp_apply]
  have hB04R : sesqForm (inclYX (fEig 0 .neg (1 / 4))) (BJetOp 2 0 4 (fEig 2 .pos (1 / 4))) =
      beta3TermTheta := by rw [← sesqForm_BJetOp 2 0 4, kB04_B04_left]
  have h1 := kB04_B03_P01_left hr
  have h2 := kB04_B03_P01_right hr
  have h3 := kB04_B02_Q_P02_left hr
  have h4 := kB04_B02_Q_P02_right hr
  have h5 := kB04_B01_Q_P03_left hr
  have h6 := kB04_B01_Q_P03_right hr
  have hL := kB04_L_combined hr
  rw [kB04_B04_left, hB04R, h1, h2, h3, h4, h5, h6, beta3Part1Sum_def, beta3Part2Sum_def, ← hL]
  ring

end Papers.arxiv_2401_14689

end
