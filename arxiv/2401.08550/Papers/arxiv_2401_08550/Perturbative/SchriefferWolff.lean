module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaqi Leng, Joseph Li, Yuxiang Peng, Xiaodi
   Wu, "Expanding Hardware-Efficiently Manipulable Hilbert Space via Hamiltonian Embedding",
   arXiv:2401.08550 (v2), https://arxiv.org/abs/2401.08550, DOI:
   https://doi.org/10.22331/q-2025-09-11-1857. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08550.Perturbative.SpectralGap

import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.InnerProductSpace.Modulus
import TauCeti.Analysis.InnerProductSpace.PointSpectrum
import TauCeti.Analysis.InnerProductSpace.Positive.SquareRoot
import TauCeti.Analysis.InnerProductSpace.Projection.Gap
import TauCeti.Analysis.InnerProductSpace.Projection.Intertwining
import TauCeti.Analysis.InnerProductSpace.Projection.SpectralPerturbation
import TauCeti.Analysis.InnerProductSpace.Sylvester
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Schrieffer-Wolff Direct Rotation Theorem (`thm:dir-rotation`)

Formalizes the Davis direct rotation and Schrieffer-Wolff perturbation theorem (`thm:dir-rotation`,
`appendix.tex:110-133`): for a Hermitian Hamiltonian `H` with block spectral gap `Δ > 0` across
`S = range V` and `κ = ‖(1 - P) * H * P‖ / Δ`, proves the `κ < 1 / 2` intertwining rotation
`‖1 - U‖ ≤ 2 * √2 * κ` (`schriefferWolff_rotation`) and the explicit `c = 5` effective-Hamiltonian
bound `‖Vᴴ * (Uᴴ * H * U) * V - Vᴴ * H * V‖ ≤ 5 * ‖(1 - P) * H * P‖ * κ` when `κ < 1 / 16`
(`schriefferWolff_direct_rotation`, `schriefferWolff_isEmbeddingWith`,
`schriefferWolff_isEmbedding`).

## Main declarations

- `Papers.«arxiv-2401.08550».schriefferWolff_rotation` (`κ < 1 / 2`).
- `Papers.«arxiv-2401.08550».schriefferWolff_direct_rotation` (`κ < 1 / 16`, `c = 5`).
- `Papers.«arxiv-2401.08550».schriefferWolff_isEmbeddingWith`, `schriefferWolff_isEmbedding`.

## Source correspondence

Corresponds to `arXiv:2401.08550v2`:
- `appendix.tex:110-133` (`\label{thm:dir-rotation}`): `schriefferWolff_rotation`,
  `schriefferWolff_direct_rotation`, `schriefferWolff_isEmbeddingWith`,
  `schriefferWolff_isEmbedding`.

## Formalization notes

None. (Note that `appendix.tex:115` writes `\kappa < 16` as a typographical slip for `\kappa < 1/16`
stated in `appendix.tex:111, 130`; our formal statement uses the intended `κ < 1 / 16`.)
-/

public section

namespace Papers.arxiv_2401_08550

open scoped Matrix Kronecker Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

private lemma effective_error_bound_of_intertwiner
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (P_S P_T H_clm U₀ C : E →L[ℂ] E) (hPS_idem : P_S * P_S = P_S)
    (hPT_idem : P_T * P_T = P_T) (hPS_adj : P_S.adjoint = P_S) (hPT_adj : P_T.adjoint = P_T)
    (hH_adj : H_clm.adjoint = H_clm) (hC_adj : C.adjoint = C)
    (hU₀_C : U₀ * C = P_T * P_S + (1 - P_T) * (1 - P_S))
    (hC_sq : C * C = 1 - (P_S - P_T) * (P_S - P_T)) (hC_PS : Commute C P_S)
    (hPT_H : P_T * H_clm = H_clm * P_T) (hPS_norm : ‖P_S‖ ≤ 1) (hPSp_norm : ‖1 - P_S‖ ≤ 1)
    (hC_norm : ‖C‖ ≤ 1) {m : ℝ} (hm_pos : 0 < m) (hm_le : m ≤ 1) (hm_14 : (14 / 15 : ℝ) ≤ m)
    (hC_coercive : ∀ x : E, m * ‖x‖ ^ 2 ≤ RCLike.re ⟪C x, x⟫_ℂ)
    {κ r : ℝ} (hκ_nn : 0 ≤ κ) (hr_nn : 0 ≤ r)
    (hD_le : ‖P_S - P_T‖ ≤ 2 * κ) (hR_norm : ‖(1 - P_S) * H_clm * P_S‖ ≤ r) :
    ‖P_S * U₀.adjoint * H_clm * U₀ * P_S - P_S * H_clm * P_S‖ ≤ 5 * r * κ := by
  have hadj_mul : ∀ X Y : E →L[ℂ] E, (X * Y).adjoint = Y.adjoint * X.adjoint :=
    ContinuousLinearMap.adjoint_comp
  set P_Sperp := (1 : E →L[ℂ] E) - P_S
  set H_S := P_S * H_clm * P_S
  set E_eff := P_S * U₀.adjoint * H_clm * U₀ * P_S
  set R_clm := P_Sperp * H_clm * P_S
  have hSperp_PS : P_Sperp * P_S = 0 := by rw [sub_mul, one_mul, hPS_idem, sub_self]
  have hSperp_idem : P_Sperp * P_Sperp = P_Sperp := by
    calc P_Sperp * P_Sperp = 1 - 2 • P_S + P_S * P_S := by dsimp [P_Sperp]; noncomm_ring
      _ = P_Sperp := by rw [hPS_idem]; dsimp [P_Sperp]; module
  have hPS_Sperp : P_S * P_Sperp = 0 := by rw [mul_sub, mul_one, hPS_idem, sub_self]
  have hU₀C_PS : U₀ * P_S * C = P_T * P_S := by
    calc U₀ * P_S * C = U₀ * (C * P_S) := by rw [mul_assoc, hC_PS.eq]
      _ = (U₀ * C) * P_S := (mul_assoc _ _ _).symm
      _ = P_T * (P_S * P_S) + (1 - P_T) * (P_Sperp * P_S) := by
          rw [hU₀_C, add_mul, mul_assoc, mul_assoc]
      _ = P_T * P_S := by rw [hPS_idem, hSperp_PS, mul_zero, add_zero]
  have hC_PSU₀ : C * P_S * U₀.adjoint = P_S * P_T := by
    have hadj := congrArg ContinuousLinearMap.adjoint hU₀C_PS
    simpa only [hadj_mul, hC_adj, hPS_adj, hPT_adj, mul_assoc] using hadj
  have hC_sq_PS : C * C * P_S = P_S * P_T * P_S := by
    have hsub : (P_S - P_T) * (P_S - P_T) * P_S = P_S - P_S * P_T * P_S := by
      calc (P_S - P_T) * (P_S - P_T) * P_S
          = P_S * (P_S * P_S) - P_S * P_T * P_S - P_T * (P_S * P_S) + P_T * (P_T * P_S) := by
            noncomm_ring
        _ = P_S - P_S * P_T * P_S := by
            rw [hPS_idem, hPS_idem, ← mul_assoc P_T P_T P_S, hPT_idem]; abel
    rw [hC_sq, sub_mul, one_mul, hsub]; abel
  have hPS_C_sq : P_S * C * C = P_S * P_T * P_S := by
    calc P_S * C * C = C * P_S * C := by rw [← hC_PS.eq]
      _ = C * C * P_S := by rw [mul_assoc, ← hC_PS.eq, ← mul_assoc]
      _ = P_S * P_T * P_S := hC_sq_PS
  have hRadj : R_clm.adjoint = P_S * H_clm * P_Sperp := by
    have hPSp_adj : P_Sperp.adjoint = P_Sperp := by
      simp only [P_Sperp, map_sub, ContinuousLinearMap.adjoint_one, hPS_adj]
    rw [hadj_mul, hadj_mul, hPS_adj, hH_adj, hPSp_adj, mul_assoc]
  have hH_split : H_clm * P_S = H_S + R_clm := by
    calc H_clm * P_S = (P_S + P_Sperp) * (H_clm * P_S) := by
          simp only [P_Sperp, add_sub_cancel, one_mul]
      _ = H_S + R_clm := by rw [add_mul]; simp only [H_S, R_clm, mul_assoc]
  have hS_H_split : P_S * H_clm = H_S + R_clm.adjoint := by
    calc P_S * H_clm = (P_S * H_clm) * (P_S + P_Sperp) := by
          simp only [P_Sperp, add_sub_cancel, mul_one]
      _ = H_S + R_clm.adjoint := by rw [mul_add, hRadj]
  have hPS_HS : P_S * H_S = H_S := by simp only [H_S, ← mul_assoc, hPS_idem]
  have hHS_PS : H_S * P_S = H_S := by simp only [H_S, mul_assoc, hPS_idem]
  have hR_idem : P_Sperp * R_clm = R_clm := by simp only [R_clm, ← mul_assoc, hSperp_idem]
  have hRadj_idem : R_clm.adjoint * P_Sperp = R_clm.adjoint := by
    simp only [hRadj, mul_assoc, hSperp_idem]
  have hCE₀ : C * E_eff * C = P_S * P_T * H_clm * P_T * P_S := by
    calc C * E_eff * C = (C * P_S * U₀.adjoint) * H_clm * (U₀ * P_S * C) := by
          simp only [E_eff, mul_assoc]
      _ = P_S * P_T * H_clm * P_T * P_S := by rw [hC_PSU₀, hU₀C_PS]; simp only [mul_assoc]
  have hCE₁ : C * E_eff * C = C * C * H_S + (P_S * P_T * P_Sperp) * R_clm := by
    calc C * E_eff * C = P_S * (P_T * (H_clm * P_T)) * P_S := by
          rw [hCE₀]; simp only [mul_assoc]
      _ = P_S * (P_T * P_T) * (H_clm * P_S) := by rw [← hPT_H]; simp only [mul_assoc]
      _ = P_S * P_T * (H_S + R_clm) := by rw [hPT_idem, hH_split]
      _ = (P_S * P_T * P_S) * H_S + (P_S * P_T * P_Sperp) * R_clm := by
          rw [mul_add]; nth_rw 1 [← hPS_HS]; nth_rw 1 [← hR_idem]; simp only [mul_assoc]
      _ = C * C * H_S + (P_S * P_T * P_Sperp) * R_clm := by
          rw [← hC_sq_PS, mul_assoc, mul_assoc, hPS_HS, ← mul_assoc C C H_S]
  have hCE₂ : C * E_eff * C = H_S * (C * C) + R_clm.adjoint * (P_Sperp * P_T * P_S) := by
    calc C * E_eff * C = (P_S * H_clm) * (P_T * P_T) * P_S := by
          rw [hCE₀]; simp only [mul_assoc, hPT_H]
      _ = (H_S + R_clm.adjoint) * P_T * P_S := by rw [hPT_idem, hS_H_split]
      _ = (H_S * P_S) * P_T * P_S + (R_clm.adjoint * P_Sperp) * P_T * P_S := by
          rw [add_mul, add_mul, hHS_PS, hRadj_idem]
      _ = H_S * (P_S * P_T * P_S) + R_clm.adjoint * (P_Sperp * P_T * P_S) := by
          simp only [mul_assoc]
      _ = H_S * (C * C) + R_clm.adjoint * (P_Sperp * P_T * P_S) := by
          rw [← hPS_C_sq, ← mul_assoc H_S (P_S * C) C, ← mul_assoc H_S P_S C, hHS_PS, mul_assoc]
  set K := C * H_S - H_S * C
  have hSylv_eq : C * K + K * C =
      R_clm.adjoint * (P_Sperp * P_T * P_S) - (P_S * P_T * P_Sperp) * R_clm := by
    have h1 : C * K + K * C = C * C * H_S - H_S * (C * C) := by dsimp [K]; noncomm_ring
    rw [h1]
    exact sub_eq_sub_iff_add_eq_add.mpr (by rw [← hCE₁, hCE₂, add_comm])
  have hB1 : ‖P_S * P_T * P_Sperp‖ ≤ ‖P_S - P_T‖ := by
    have heq : P_S * P_T * P_Sperp = P_S * (P_T - P_S) * P_Sperp := by
      calc P_S * P_T * P_Sperp = P_S * (P_T - P_S) * P_Sperp + (P_S * P_S) * P_Sperp := by
            noncomm_ring
        _ = P_S * (P_T - P_S) * P_Sperp := by rw [hPS_idem, hPS_Sperp, add_zero]
    rw [heq]
    calc ‖P_S * (P_T - P_S) * P_Sperp‖ ≤ ‖P_S‖ * ‖P_T - P_S‖ * ‖P_Sperp‖ :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right
            (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ 1 * ‖P_S - P_T‖ * 1 := by rw [norm_sub_rev P_T P_S]; gcongr
      _ = ‖P_S - P_T‖ := by ring
  have hB2 : ‖P_Sperp * P_T * P_S‖ ≤ ‖P_S - P_T‖ := by
    have heq : P_Sperp * P_T * P_S = P_Sperp * (P_T - P_S) * P_S := by
      calc P_Sperp * P_T * P_S = P_Sperp * (P_T - P_S) * P_S + P_Sperp * (P_S * P_S) := by
            noncomm_ring
        _ = P_Sperp * (P_T - P_S) * P_S := by rw [hPS_idem, hSperp_PS, add_zero]
    rw [heq]
    calc ‖P_Sperp * (P_T - P_S) * P_S‖ ≤ ‖P_Sperp‖ * ‖P_T - P_S‖ * ‖P_S‖ :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right
            (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ 1 * ‖P_S - P_T‖ * 1 := by rw [norm_sub_rev P_T P_S]; gcongr
      _ = ‖P_S - P_T‖ := by ring
  have hSylv_norm : ‖C * K + K * C‖ ≤ 2 * ‖P_S - P_T‖ * r := by
    rw [hSylv_eq]
    have hRadj_norm : ‖R_clm.adjoint‖ ≤ r := by
      simpa only [ContinuousLinearMap.adjoint.norm_map] using hR_norm
    calc ‖R_clm.adjoint * (P_Sperp * P_T * P_S) - (P_S * P_T * P_Sperp) * R_clm‖
        ≤ ‖R_clm.adjoint‖ * ‖P_Sperp * P_T * P_S‖ + ‖P_S * P_T * P_Sperp‖ * ‖R_clm‖ :=
          (norm_sub_le _ _).trans (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
            (ContinuousLinearMap.opNorm_comp_le _ _))
      _ ≤ r * ‖P_S - P_T‖ + ‖P_S - P_T‖ * r := by gcongr
      _ = 2 * ‖P_S - P_T‖ * r := by ring
  have hK_bound : m * ‖K‖ ≤ ‖P_S - P_T‖ * r := by
    have hs := ContinuousLinearMap.add_mul_norm_le_norm_comp_add_comp hC_coercive hC_coercive K
    linarith [hs.trans hSylv_norm]
  have hDiff_eq : C * (E_eff - H_S) * C = C * K + (P_S * P_T * P_Sperp) * R_clm := by
    calc C * (E_eff - H_S) * C = C * E_eff * C - C * H_S * C := by noncomm_ring
      _ = C * C * H_S + (P_S * P_T * P_Sperp) * R_clm - C * H_S * C := by rw [hCE₁]
      _ = C * K + (P_S * P_T * P_Sperp) * R_clm := by dsimp [K]; noncomm_ring
  have hDiff_norm : m * ‖C * (E_eff - H_S) * C‖ ≤ 4 * r * κ := by
    have h1 : ‖C * (E_eff - H_S) * C‖ ≤ ‖K‖ + ‖P_S - P_T‖ * r := by
      rw [hDiff_eq]
      calc ‖C * K + (P_S * P_T * P_Sperp) * R_clm‖
          ≤ ‖C‖ * ‖K‖ + ‖P_S * P_T * P_Sperp‖ * ‖R_clm‖ :=
            (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
              (ContinuousLinearMap.opNorm_comp_le _ _))
        _ ≤ 1 * ‖K‖ + ‖P_S - P_T‖ * r := by gcongr
        _ = ‖K‖ + ‖P_S - P_T‖ * r := by ring
    calc m * ‖C * (E_eff - H_S) * C‖ ≤ m * (‖K‖ + ‖P_S - P_T‖ * r) :=
          mul_le_mul_of_nonneg_left h1 hm_pos.le
      _ = m * ‖K‖ + m * (‖P_S - P_T‖ * r) := by ring
      _ ≤ ‖P_S - P_T‖ * r + m * (‖P_S - P_T‖ * r) := add_le_add hK_bound le_rfl
      _ = (1 + m) * (‖P_S - P_T‖ * r) := by ring
      _ ≤ (1 + 1) * (2 * κ * r) :=
          mul_le_mul (add_le_add le_rfl hm_le) (mul_le_mul_of_nonneg_right hD_le hr_nn)
            (mul_nonneg (norm_nonneg _) hr_nn) (by norm_num)
      _ = 4 * r * κ := by ring
  have hm_vec : ∀ x : E, m * ‖x‖ ≤ ‖C x‖ := fun x ↦ by
    by_cases hx : x = 0
    · simp [hx]
    · have h1 : m * ‖x‖ ^ 2 ≤ RCLike.re ⟪C x, x⟫_ℂ := hC_coercive x
      have h2 : RCLike.re ⟪C x, x⟫_ℂ ≤ ‖⟪C x, x⟫_ℂ‖ :=
        (le_abs_self _).trans (Complex.abs_re_le_norm _)
      have h3 : ‖⟪C x, x⟫_ℂ‖ ≤ ‖C x‖ * ‖x‖ := norm_inner_le_norm _ _
      exact le_of_mul_le_mul_right (by nlinarith) (norm_pos_iff.mpr hx)
  have hm_left : ∀ X : E →L[ℂ] E, m * ‖X‖ ≤ ‖C * X‖ := fun X ↦ by
    have hop : ‖X‖ ≤ ‖C * X‖ / m := ContinuousLinearMap.opNorm_le_bound _
      (div_nonneg (norm_nonneg _) hm_pos.le) fun x ↦ by
      rw [div_mul_eq_mul_div, le_div_iff₀' hm_pos]
      exact (hm_vec (X x)).trans ((C * X).le_opNorm x)
    exact (le_div_iff₀' hm_pos).mp hop
  have hm_right : ∀ X : E →L[ℂ] E, m * ‖X‖ ≤ ‖X * C‖ := fun X ↦ by
    have h1 := hm_left X.adjoint
    rw [ContinuousLinearMap.adjoint.norm_map] at h1
    have h2 : (C * X.adjoint).adjoint = X * C := by
      rw [hadj_mul, ContinuousLinearMap.adjoint_adjoint, hC_adj]
    rwa [← ContinuousLinearMap.adjoint.norm_map (C * X.adjoint), h2] at h1
  have hE_m3 : m ^ 3 * ‖E_eff - H_S‖ ≤ 4 * r * κ := by
    calc m ^ 3 * ‖E_eff - H_S‖ = m * (m * (m * ‖E_eff - H_S‖)) := by ring
      _ ≤ m * (m * ‖(E_eff - H_S) * C‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hm_right _) hm_pos.le) hm_pos.le
      _ ≤ m * ‖C * (E_eff - H_S) * C‖ := by
          rw [mul_assoc C (E_eff - H_S) C]; exact mul_le_mul_of_nonneg_left (hm_left _) hm_pos.le
      _ ≤ 4 * r * κ := hDiff_norm
  have hconst : (4 : ℝ) * r * κ ≤ m ^ 3 * (5 * r * κ) := by
    have hm3 : (14 / 15 : ℝ) ^ 3 ≤ m ^ 3 := pow_le_pow_left₀ (by norm_num) hm_14 3
    have h45 : (4 : ℝ) ≤ 5 * m ^ 3 := by linarith
    nlinarith [mul_nonneg hr_nn hκ_nn]
  exact le_of_mul_le_mul_left (hE_m3.trans hconst) (pow_pos hm_pos 3)

private lemma projection_modulus_identities {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (P_S P_T : E →L[ℂ] E)
    (hPS_idem : P_S * P_S = P_S) (hPT_idem : P_T * P_T = P_T)
    (hPS_adj : P_S.adjoint = P_S) (hPT_adj : P_T.adjoint = P_T) :
    let T_op := P_T * P_S + (1 - P_T) * (1 - P_S)
    let C := T_op.modulus
    T_op + T_op.adjoint = (2 : ℕ) • (1 - (P_S - P_T) * (P_S - P_T)) ∧
      C * C = 1 - (P_S - P_T) * (P_S - P_T) ∧
      Commute C P_S ∧ T_op * C = C * T_op ∧ T_op.adjoint * T_op = C * C := by
  intro T_op C
  have hadj_mul : ∀ X Y : E →L[ℂ] E, (X * Y).adjoint = Y.adjoint * X.adjoint :=
    ContinuousLinearMap.adjoint_comp
  have hDD : (P_S - P_T) * (P_S - P_T) = P_S + P_T - P_S * P_T - P_T * P_S := by
    rw [sub_mul, mul_sub, mul_sub, hPS_idem, hPT_idem]; abel
  have hT_exp : T_op = 1 - P_S - P_T + 2 • (P_T * P_S) := by
    dsimp [T_op]
    rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, two_smul]; abel
  have hT_adj : T_op.adjoint = P_S * P_T + (1 - P_S) * (1 - P_T) := by
    dsimp [T_op]
    rw [map_add, hadj_mul, hadj_mul, map_sub, map_sub, ContinuousLinearMap.adjoint_one,
      hPT_adj, hPS_adj]
  have hT_adj_exp : T_op.adjoint = 1 - P_S - P_T + 2 • (P_S * P_T) := by
    rw [hT_adj, sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, two_smul]; abel
  have hadd : T_op + T_op.adjoint = (2 : ℕ) • (1 - (P_S - P_T) * (P_S - P_T)) := by
    rw [hT_adj_exp, hT_exp, hDD, two_smul, two_smul, two_smul]; abel
  have hprod : ∀ (A B : E →L[ℂ] E), A * A = A → B * B = B →
      (A * B + (1 - A) * (1 - B)) * (B * A + (1 - B) * (1 - A)) =
        1 - (A - B) * (A - B) := fun A B hA hB ↦ by
    have h1B : (1 - B) * (1 - B) = 1 - B := by
      rw [sub_mul, one_mul, mul_sub, mul_one, hB]; abel
    have hB1 : B * (1 - B) = 0 := by rw [mul_sub, mul_one, hB, sub_self]
    have h1Bp : (1 - B) * B = 0 := by rw [sub_mul, one_mul, hB, sub_self]
    have hAB_A : (1 - A) * (1 - B) * (1 - A) =
        1 - A - B + A * B + B * A - A * B * A := by
      have h1 : (1 - A) * (1 - B) = 1 - A - B + A * B := by
        rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul]; abel
      rw [h1, mul_sub, mul_one, add_mul, sub_mul, sub_mul, one_mul, hA, mul_assoc A B A]
      abel
    have hDD' : (A - B) * (A - B) = A + B - A * B - B * A := by
      rw [sub_mul, mul_sub, mul_sub, hA, hB]; abel
    calc (A * B + (1 - A) * (1 - B)) * (B * A + (1 - B) * (1 - A))
        = (A * B) * (B * A) + (A * B) * ((1 - B) * (1 - A)) +
            ((1 - A) * (1 - B)) * (B * A) + ((1 - A) * (1 - B)) * ((1 - B) * (1 - A)) := by
            rw [add_mul, mul_add, mul_add]; abel
      _ = A * B * A + (1 - A) * (1 - B) * (1 - A) := by
            rw [← mul_assoc (A * B) B A, mul_assoc A B B, hB,
              ← mul_assoc (A * B) (1 - B) (1 - A), mul_assoc A B (1 - B), hB1, mul_zero, zero_mul,
              ← mul_assoc ((1 - A) * (1 - B)) B A, mul_assoc (1 - A) (1 - B) B, h1Bp,
              mul_zero, zero_mul,
              ← mul_assoc ((1 - A) * (1 - B)) (1 - B) (1 - A),
              mul_assoc (1 - A) (1 - B) (1 - B), h1B, add_zero, add_zero]
      _ = 1 - (A - B) * (A - B) := by rw [hAB_A, hDD']; abel
  have hT_adj_T : T_op.adjoint * T_op = 1 - (P_S - P_T) * (P_S - P_T) := by
    rw [hT_adj]; exact hprod P_S P_T hPS_idem hPT_idem
  have hT_T_adj : T_op * T_op.adjoint = 1 - (P_S - P_T) * (P_S - P_T) := by
    have h := hprod P_T P_S hPT_idem hPS_idem
    rw [← neg_sub P_S P_T, neg_mul_neg] at h
    rw [hT_adj]; exact h
  have hC_sq : C * C = 1 - (P_S - P_T) * (P_S - P_T) := by
    change C ∘L C = _; rw [ContinuousLinearMap.modulus_comp_modulus]; exact hT_adj_T
  have hC_PS : Commute C P_S := by
    refine (ContinuousLinearMap.commute_modulus_of_commute ?_).symm
    change P_S * (T_op.adjoint * T_op) = (T_op.adjoint * T_op) * P_S
    rw [hT_adj_T, hDD]
    have hL : P_S * (1 - (P_S + P_T - P_S * P_T - P_T * P_S)) = P_S * P_T * P_S := by
      rw [mul_sub, mul_one, mul_sub, mul_sub, mul_add, hPS_idem,
        ← mul_assoc P_S P_S P_T, hPS_idem, mul_assoc P_S P_T P_S]; abel
    have hR : (1 - (P_S + P_T - P_S * P_T - P_T * P_S)) * P_S = P_S * P_T * P_S := by
      rw [sub_mul, one_mul, sub_mul, sub_mul, add_mul, hPS_idem,
        mul_assoc P_T P_S P_S, hPS_idem]; abel
    exact hL.trans hR.symm
  have hT_C : T_op * C = C * T_op := by
    change T_op * T_op.modulus = T_op.modulus * T_op
    exact (ContinuousLinearMap.commute_modulus_of_commute (by
      change T_op * (T_op.adjoint * T_op) = (T_op.adjoint * T_op) * T_op
      rw [← mul_assoc, hT_T_adj, ← hT_adj_T, mul_assoc])).eq
  exact ⟨hadd, hC_sq, hC_PS, hT_C, hT_adj_T.trans hC_sq.symm⟩

private lemma intertwiner_coercivity_and_rotation_norm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [FiniteDimensional ℂ E]
    (P_S P_T U₀ C : E →L[ℂ] E) (hPS_adj : P_S.adjoint = P_S) (hPT_adj : P_T.adjoint = P_T)
    (hC_adj : C.adjoint = C) (hC_symm : (C : E →ₗ[ℂ] E).IsSymmetric)
    (hC_pos : ∀ x : E, 0 ≤ RCLike.re ⟪C x, x⟫_ℂ)
    (hC_sq : C * C = 1 - (P_S - P_T) * (P_S - P_T))
    (hU₀_add_adj : U₀ + U₀.adjoint = (2 : ℕ) • C) (hU₀_norm : ∀ x : E, ‖U₀ x‖ = ‖x‖)
    (hD_lt : ‖P_S - P_T‖ < 1) :
    let m := Real.sqrt (1 - ‖P_S - P_T‖ ^ 2)
    0 < m ∧ m ≤ 1 ∧ ‖C‖ ≤ 1 ∧ (∀ x : E, m * ‖x‖ ^ 2 ≤ RCLike.re ⟪C x, x⟫_ℂ) ∧
      (∀ x : E, ‖(1 - U₀) x‖ ≤ Real.sqrt 2 * ‖P_S - P_T‖ * ‖x‖) := by
  intro m
  have hm_pos : 0 < m := Real.sqrt_pos.mpr (by nlinarith [norm_nonneg (P_S - P_T), hD_lt])
  have hm_le : m ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith [norm_nonneg (P_S - P_T)])
  have hC_sq_norm : ∀ x : E, ‖C x‖ ^ 2 = ‖x‖ ^ 2 - ‖(P_S - P_T) x‖ ^ 2 := fun x ↦ by
    have hD_adj : (P_S - P_T).adjoint = P_S - P_T := by rw [map_sub, hPS_adj, hPT_adj]
    calc ‖C x‖ ^ 2 = RCLike.re ⟪C x, C x⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
      _ = RCLike.re ⟪(C * C) x, x⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_left C, hC_adj]; rfl
      _ = ‖x‖ ^ 2 - ‖(P_S - P_T) x‖ ^ 2 := by
          rw [hC_sq, sub_apply, one_apply_eq_self, inner_sub_left, map_sub,
            inner_self_eq_norm_sq, mul_apply_eq_comp]
          nth_rw 1 [← hD_adj]
          rw [ContinuousLinearMap.adjoint_inner_left (P_S - P_T), inner_self_eq_norm_sq]
  have hC_norm : ‖C‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    exact (pow_le_pow_iff_left₀ (norm_nonneg (C x)) (by positivity) two_ne_zero).mp (by
      rw [hC_sq_norm x, one_mul]; nlinarith [sq_nonneg ‖(P_S - P_T) x‖])
  let b := hC_symm.eigenvectorBasis (rfl : Module.finrank ℂ E = Module.finrank ℂ E)
  let μ := hC_symm.eigenvalues rfl
  have hμ_bounds : ∀ i, m ≤ μ i ∧ μ i ≤ 1 := fun i ↦ by
    have hμ_nn : 0 ≤ μ i := by
      have hpos := hC_pos (b i)
      have hbi : C (b i) = (μ i : ℂ) • b i := hC_symm.apply_eigenvectorBasis rfl i
      rw [hbi, inner_smul_left, Complex.conj_ofReal] at hpos
      change 0 ≤ Complex.re ((μ i : ℂ) * ⟪b i, b i⟫_ℂ) at hpos
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        show Complex.re ⟪b i, b i⟫_ℂ = ‖b i‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) (b i),
        b.orthonormal.1 i, one_pow, mul_one] at hpos
      exact hpos
    have hsq : μ i ^ 2 = 1 - ‖(P_S - P_T) (b i)‖ ^ 2 := by
      have hbi : C (b i) = (μ i : ℂ) • b i := hC_symm.apply_eigenvectorBasis rfl i
      have h1 : ‖C (b i)‖ ^ 2 = μ i ^ 2 := by
        rw [hbi, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hμ_nn,
          b.orthonormal.1 i, mul_one]
      rw [← h1, hC_sq_norm (b i), b.orthonormal.1 i, one_pow]
    have hm_sq : m ^ 2 ≤ μ i ^ 2 := by
      rw [hsq, Real.sq_sqrt (by nlinarith [norm_nonneg (P_S - P_T), hD_lt])]
      have hle : ‖(P_S - P_T) (b i)‖ ≤ ‖P_S - P_T‖ := by
        simpa [b.orthonormal.1 i] using (P_S - P_T).le_opNorm (b i)
      have hle2 : ‖(P_S - P_T) (b i)‖ ^ 2 ≤ ‖P_S - P_T‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle 2
      linarith
    exact ⟨by nlinarith [hm_pos.le, hμ_nn],
      (pow_le_pow_iff_left₀ hμ_nn zero_le_one two_ne_zero).mp
        (by rw [one_pow]; linarith [sq_nonneg ‖(P_S - P_T) (b i)‖])⟩
  have hC_coercive : ∀ x : E, m * ‖x‖ ^ 2 ≤ RCLike.re ⟪C x, x⟫_ℂ := fun x ↦ by
    have hdiag := hC_symm.re_inner_apply_self_eq_sum_eigenvalues_mul_sq rfl x
    change RCLike.re ⟪C x, x⟫_ℂ = ∑ i, μ i * ‖b.repr x i‖ ^ 2 at hdiag
    have hnorm : m * ‖x‖ ^ 2 = ∑ i, m * ‖b.repr x i‖ ^ 2 := by
      rw [← Finset.mul_sum, ← b.repr.norm_map, EuclideanSpace.norm_sq_eq]
    rw [hdiag, hnorm]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hμ_bounds i).1 (sq_nonneg _)
  have hC_sq_le : ∀ x : E, ‖C x‖ ^ 2 ≤ RCLike.re ⟪C x, x⟫_ℂ := fun x ↦ by
    have hdiag := hC_symm.re_inner_apply_self_eq_sum_eigenvalues_mul_sq rfl x
    change RCLike.re ⟪C x, x⟫_ℂ = ∑ i, μ i * ‖b.repr x i‖ ^ 2 at hdiag
    have hCnorm : ‖C x‖ ^ 2 = ∑ i, μ i ^ 2 * ‖b.repr x i‖ ^ 2 := by
      rw [← b.repr.norm_map, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hbi : C (b i) = (μ i : ℂ) • b i := hC_symm.apply_eigenvectorBasis rfl i
      have hrep : b.repr (C x) i = (μ i : ℂ) * b.repr x i := by
        rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply,
          ← ContinuousLinearMap.adjoint_inner_left C, hC_adj, hbi, inner_smul_left,
          Complex.conj_ofReal]
      rw [hrep, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hm_pos.le.trans (hμ_bounds i).1), mul_pow]
    rw [hCnorm, hdiag]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (by
      nlinarith [hm_pos.le.trans (hμ_bounds i).1, (hμ_bounds i).2]) (sq_nonneg _)
  have hU_vec : ∀ x : E, ‖(1 - U₀) x‖ ≤ Real.sqrt 2 * ‖P_S - P_T‖ * ‖x‖ := fun x ↦ by
    have hsq : ‖(1 - U₀) x‖ ^ 2 ≤ (Real.sqrt 2 * ‖P_S - P_T‖ * ‖x‖) ^ 2 := by
      have hinner : ‖(1 - U₀) x‖ ^ 2 = 2 * (‖x‖ ^ 2 - RCLike.re ⟪C x, x⟫_ℂ) := by
        have h1 : ‖(1 - U₀) x‖ ^ 2 = ‖x‖ ^ 2 - RCLike.re ⟪(U₀ + U₀.adjoint) x, x⟫_ℂ +
            ‖U₀ x‖ ^ 2 := by
          rw [sub_apply, one_apply_eq_self, norm_sub_sq (𝕜 := ℂ),
            add_apply, inner_add_left, map_add, ContinuousLinearMap.adjoint_inner_left,
            ← inner_conj_symm x (U₀ x), RCLike.conj_re]
          ring
        rw [h1, hU₀_add_adj, two_smul, add_apply, inner_add_left, map_add, hU₀_norm x]
        ring
      have hDx := (P_S - P_T).le_opNorm x
      calc ‖(1 - U₀) x‖ ^ 2 = 2 * (‖x‖ ^ 2 - RCLike.re ⟪C x, x⟫_ℂ) := hinner
        _ ≤ 2 * (‖x‖ ^ 2 - ‖C x‖ ^ 2) := by linarith [hC_sq_le x]
        _ = 2 * ‖(P_S - P_T) x‖ ^ 2 := by linarith [hC_sq_norm x]
        _ ≤ 2 * (‖P_S - P_T‖ * ‖x‖) ^ 2 := by nlinarith [pow_le_pow_left₀ (norm_nonneg _) hDx 2]
        _ = (Real.sqrt 2 * ‖P_S - P_T‖ * ‖x‖) ^ 2 := by
            rw [mul_pow (Real.sqrt 2 * ‖P_S - P_T‖), mul_pow (Real.sqrt 2),
              Real.sq_sqrt two_pos.le]
            ring
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq
  exact ⟨hm_pos, hm_le, hC_norm, hC_coercive, hU_vec⟩

private lemma intertwiner_polar_and_blockDiag {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [FiniteDimensional ℂ E]
    (P_S P_T H_clm U₀ : E →L[ℂ] E) (hPS_idem : P_S * P_S = P_S)
    (hPT_idem : P_T * P_T = P_T) (hPS_adj : P_S.adjoint = P_S) (hPT_adj : P_T.adjoint = P_T)
    (hU₀_norm : ∀ x : E, ‖U₀ x‖ = ‖x‖)
    (hU₀_C : U₀ * (P_T * P_S + (1 - P_T) * (1 - P_S)).modulus =
      P_T * P_S + (1 - P_T) * (1 - P_S))
    (hU₀_P : U₀ * P_S = P_T * U₀) (hPT_H : P_T * H_clm = H_clm * P_T)
    (hD_lt : ‖P_S - P_T‖ < 1) :
    let T_op := P_T * P_S + (1 - P_T) * (1 - P_S)
    let C := T_op.modulus
    let m := Real.sqrt (1 - ‖P_S - P_T‖ ^ 2)
    C * C = 1 - (P_S - P_T) * (P_S - P_T) ∧ Commute C P_S ∧
      0 < m ∧ m ≤ 1 ∧ ‖C‖ ≤ 1 ∧ (∀ x : E, m * ‖x‖ ^ 2 ≤ RCLike.re ⟪C x, x⟫_ℂ) ∧
      (∀ x : E, ‖(1 - U₀) x‖ ≤ Real.sqrt 2 * ‖P_S - P_T‖ * ‖x‖) ∧
      P_S * (U₀.adjoint * H_clm * U₀) * (1 - P_S) = 0 := by
  intro T_op C m
  have hadj_mul : ∀ X Y : E →L[ℂ] E, (X * Y).adjoint = Y.adjoint * X.adjoint :=
    ContinuousLinearMap.adjoint_comp
  obtain ⟨hT_add_adj, hC_sq, hC_PS, hT_C, _⟩ :=
    projection_modulus_identities P_S P_T hPS_idem hPT_idem hPS_adj hPT_adj
  have hC_inj : Function.Injective C := fun x y hxy ↦ by
    rw [← sub_eq_zero] at hxy ⊢; rw [← map_sub] at hxy
    have hD_adj : (P_S - P_T).adjoint = P_S - P_T := by rw [map_sub, hPS_adj, hPT_adj]
    have hsq : ‖x - y‖ ^ 2 = ‖(P_S - P_T) (x - y)‖ ^ 2 := by
      have h0 : ‖C (x - y)‖ ^ 2 = 0 := by rw [hxy, norm_zero, sq, mul_zero]
      have hc : ‖C (x - y)‖ ^ 2 = RCLike.re ⟪(C * C) (x - y), x - y⟫_ℂ := by
        rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← ContinuousLinearMap.adjoint_inner_left C,
          T_op.adjoint_modulus]; rfl
      rw [h0, hC_sq, sub_apply, one_apply_eq_self, inner_sub_left, map_sub,
        inner_self_eq_norm_sq, mul_apply_eq_comp] at hc
      nth_rw 1 [← hD_adj] at hc
      rw [ContinuousLinearMap.adjoint_inner_left (P_S - P_T), inner_self_eq_norm_sq] at hc
      linarith
    by_contra hne
    have h1 : ‖(P_S - P_T) (x - y)‖ < ‖x - y‖ := ((P_S - P_T).le_opNorm _).trans_lt
      (mul_lt_of_lt_one_left (norm_pos_iff.mpr hne) hD_lt)
    exact absurd hsq (ne_of_gt (pow_lt_pow_left₀ h1 (norm_nonneg _) two_ne_zero))
  have hC_surj : Function.Surjective (C : E →ₗ[ℂ] E) := LinearMap.surjective_of_injective hC_inj
  have hcancel : ∀ X Y : E →L[ℂ] E, X * C = Y * C → X = Y := fun X Y h ↦
    ContinuousLinearMap.coe_injective
      ((LinearMap.cancel_right hC_surj).1 (congrArg ContinuousLinearMap.toLinearMap h))
  have hU₀_C_comm : U₀ * C = C * U₀ := hcancel _ _ (by rw [hU₀_C, mul_assoc, hU₀_C, hT_C])
  have hU₀_add_adj : U₀ + U₀.adjoint = (2 : ℕ) • C := by
    refine hcancel _ _ ?_
    have hadj_C : U₀.adjoint * C = T_op.adjoint := by
      have hadj := congrArg ContinuousLinearMap.adjoint hU₀_C
      rw [hadj_mul, T_op.adjoint_modulus] at hadj
      have hcomm_adj := congrArg ContinuousLinearMap.adjoint hU₀_C_comm
      rw [hadj_mul, hadj_mul, T_op.adjoint_modulus] at hcomm_adj
      exact hcomm_adj.symm.trans hadj
    rw [add_mul, smul_mul_assoc, hU₀_C, hadj_C, hT_add_adj, hC_sq]
  obtain ⟨hm_pos, hm_le, hC_norm, hC_coercive, hU_vec⟩ :=
    intertwiner_coercivity_and_rotation_norm P_S P_T U₀ C hPS_adj hPT_adj T_op.adjoint_modulus
      T_op.isSelfAdjoint_modulus.isSymmetric
      (fun x ↦ T_op.isPositive_modulus.re_inner_nonneg_left x) hC_sq hU₀_add_adj hU₀_norm hD_lt
  have hbd_alg : P_S * (U₀.adjoint * H_clm * U₀) * (1 - P_S) = 0 := by
    have h1 : P_S * U₀.adjoint = U₀.adjoint * P_T := by
      have hadj := congrArg ContinuousLinearMap.adjoint hU₀_P
      rwa [hadj_mul, hadj_mul, hPS_adj, hPT_adj] at hadj
    have h2 : U₀ * (1 - P_S) = (1 - P_T) * U₀ := by
      rw [mul_sub, sub_mul, mul_one, one_mul, hU₀_P]
    have h0 : P_T * (1 - P_T) = 0 := by rw [mul_sub, mul_one, hPT_idem, sub_self]
    calc P_S * (U₀.adjoint * H_clm * U₀) * (1 - P_S)
        = (P_S * U₀.adjoint) * H_clm * (U₀ * (1 - P_S)) := by
            rw [← mul_assoc P_S (U₀.adjoint * H_clm) U₀, ← mul_assoc P_S U₀.adjoint H_clm,
              mul_assoc ((P_S * U₀.adjoint) * H_clm) U₀ (1 - P_S)]
      _ = U₀.adjoint * (P_T * H_clm) * (1 - P_T) * U₀ := by
            rw [h1, h2, mul_assoc U₀.adjoint P_T H_clm,
              ← mul_assoc (U₀.adjoint * (P_T * H_clm)) (1 - P_T) U₀]
      _ = U₀.adjoint * H_clm * (P_T * (1 - P_T)) * U₀ := by
            rw [hPT_H, ← mul_assoc U₀.adjoint H_clm P_T,
              mul_assoc (U₀.adjoint * H_clm) P_T (1 - P_T)]
      _ = 0 := by rw [h0, mul_zero, zero_mul]
  exact ⟨hC_sq, hC_PS, hm_pos, hm_le, hC_norm, hC_coercive, hU_vec, hbd_alg⟩

private lemma schriefferWolff_core {q : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix (QubitBasis q) ι ℂ} (hV : IsIsometry V) {H : QubitOp q} (hH : H.IsHermitian)
    {lamMaxA Δ : ℝ} (hΔ : 0 < Δ)
    (hS_le : ∀ x ∈ LinearMap.range (Matrix.toEuclideanLin (𝕜 := ℂ) V),
      RCLike.re ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) H x, x⟫_ℂ ≤ lamMaxA * ‖x‖ ^ 2)
    (hSperp_ge : ∀ y ∈ (LinearMap.range (Matrix.toEuclideanLin (𝕜 := ℂ) V))ᗮ,
      (lamMaxA + Δ) * ‖y‖ ^ 2 ≤ RCLike.re ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) H y, y⟫_ℂ)
    (hκ : ‖(1 - V * Vᴴ) * H * (V * Vᴴ)‖ / Δ < 1 / 2) :
    let E := EuclideanSpace ℂ (QubitBasis q)
    let P := V * Vᴴ
    let H_clm := Matrix.toEuclideanCLM (𝕜 := ℂ) H
    ∃ (U : QubitOp q) (U₀ P_S P_T C : E →L[ℂ] E) (m : ℝ),
      U ∈ Matrix.unitaryGroup (QubitBasis q) ℂ ∧
      IsBlockDiag P (Uᴴ * H * U) ∧
      ‖(1 : QubitOp q) - U‖ ≤ 2 * Real.sqrt 2 * (‖(1 - P) * H * P‖ / Δ) ∧
      Matrix.toEuclideanCLM (𝕜 := ℂ) U = U₀ ∧
      Matrix.toEuclideanCLM (𝕜 := ℂ) (V * Vᴴ) = P_S ∧
      Matrix.toEuclideanCLM (𝕜 := ℂ) (1 - V * Vᴴ) = 1 - P_S ∧
      P_S * P_S = P_S ∧ P_T * P_T = P_T ∧
      P_S.adjoint = P_S ∧ P_T.adjoint = P_T ∧ C.adjoint = C ∧
      U₀ * C = P_T * P_S + (1 - P_T) * (1 - P_S) ∧
      C * C = 1 - (P_S - P_T) * (P_S - P_T) ∧
      Commute C P_S ∧ P_T * H_clm = H_clm * P_T ∧
      ‖P_S‖ ≤ 1 ∧ ‖1 - P_S‖ ≤ 1 ∧ ‖C‖ ≤ 1 ∧
      ‖P_S - P_T‖ ≤ 2 * (‖(1 - P) * H * P‖ / Δ) ∧
      m = Real.sqrt (1 - ‖P_S - P_T‖ ^ 2) ∧ 0 < m ∧ m ≤ 1 ∧
      (∀ x : E, m * ‖x‖ ^ 2 ≤ RCLike.re ⟪C x, x⟫_ℂ) := by
  intro E P H_clm
  set S := LinearMap.range (Matrix.toEuclideanLin (𝕜 := ℂ) V)
  set T := Module.End.pointSpectralSubspace (H_clm : E →ₗ[ℂ] E) (Set.Iic (lamMaxA + Δ / 2))
  set P_S := S.starProjection
  set P_T := T.starProjection
  set T_op := P_T * P_S + (1 - P_T) * (1 - P_S)
  set C := T_op.modulus
  set m := Real.sqrt (1 - ‖P_S - P_T‖ ^ 2)
  obtain ⟨hPS, hPSperp⟩ := starProjection_range_toEuclideanLin hV
  set H₀ := P * H * P + (1 - P) * H * (1 - P)
  set H₀_clm := Matrix.toEuclideanCLM (𝕜 := ℂ) H₀
  set H_op : E →ₗ[ℂ] E := (H_clm : E →ₗ[ℂ] E)
  set H₀_op : E →ₗ[ℂ] E := (H₀_clm : E →ₗ[ℂ] E)
  obtain ⟨hH₀_herm, hnorm_diff, hS_inv, hH₀_S, hTperp_re, hfinrank⟩ :=
    diagBlock_spectral_data hV hH hΔ hS_le hSperp_ge hκ
  have hH_symm : H_op.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
  have hH₀_symm : H₀_op.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH₀_herm
  have hT_inv : ∀ x ∈ T, H_clm x ∈ T := fun x hx ↦
    Module.End.map_pointSpectralSubspace_le (Submodule.mem_map_of_mem hx)
  have hTperp_inv : ∀ y ∈ Tᗮ, H_clm y ∈ Tᗮ := fun y hy ↦
    (T.mem_orthogonal _).mpr fun x hx ↦ by
      rw [show ⟪x, H_clm y⟫_ℂ = ⟪H_op x, y⟫_ℂ from (hH_symm x y).symm]
      exact (T.mem_orthogonal _).mp hy (H_clm x) (hT_inv x hx)
  have hgap : Module.End.PointIntervalExteriorGap H₀_op S H_op Tᗮ
      (-‖H₀_clm‖) lamMaxA ((lamMaxA + Δ - ‖(1 - P) * H * P‖) - lamMaxA) :=
    Module.End.PointIntervalExteriorGap.of_re_inner_apply_self hH₀_S hTperp_re
  have hDK := Submodule.mul_projectionGap_le_norm_sub_of_pointIntervalExteriorGap
    hH₀_symm hH_symm hS_inv hT_inv hfinrank.symm hgap
  have hdiff_norm : ‖H_clm - H₀_clm‖ = ‖(1 - P) * H * P‖ := by
    rw [← map_sub, Matrix.l2_opNorm_toEuclideanCLM, hnorm_diff]
  rw [Submodule.projectionGap_def, hdiff_norm] at hDK
  have hR_lt : ‖(1 - P) * H * P‖ < Δ / 2 := ((div_lt_iff₀ hΔ).mp hκ).trans_eq (by ring)
  have hD_le : ‖P_S - P_T‖ ≤ 2 * (‖(1 - P) * H * P‖ / Δ) := by
    have h1 : (Δ / 2) * ‖P_S - P_T‖ ≤ ‖(1 - P) * H * P‖ :=
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans hDK
    rw [show 2 * (‖(1 - P) * H * P‖ / Δ) = ‖(1 - P) * H * P‖ / (Δ / 2) by ring]
    exact (le_div_iff₀' (half_pos hΔ)).mpr h1
  have hD_lt : ‖P_S - P_T‖ < 1 :=
    hD_le.trans_lt ((mul_lt_mul_of_pos_left hκ two_pos).trans_eq (by norm_num))
  set P_Sperp := Sᗮ.starProjection
  set P_Tperp := Tᗮ.starProjection
  have hPSp_eq : P_Sperp = 1 - P_S := Submodule.starProjection_orthogonal' S
  have hPTp_eq : P_Tperp = 1 - P_T := Submodule.starProjection_orthogonal' T
  have hPS_1 : Matrix.toEuclideanCLM (𝕜 := ℂ) (1 - V * Vᴴ) = 1 - P_S := hPSperp.symm.trans hPSp_eq
  let pS : Bool → E →ₗ[ℂ] E := fun b ↦ bif b then (P_S : E →ₗ[ℂ] E) else (P_Sperp : E →ₗ[ℂ] E)
  let pT : Bool → E →ₗ[ℂ] E := fun b ↦ bif b then (P_T : E →ₗ[ℂ] E) else (P_Tperp : E →ₗ[ℂ] E)
  have hpS : ∀ j, (pS j).IsSymmetricProjection := by
    rintro ⟨_ | _⟩ <;> [exact Sᗮ.isSymmetricProjection_starProjection;
      exact S.isSymmetricProjection_starProjection]
  have hpT : ∀ j, (pT j).IsSymmetricProjection := by
    rintro ⟨_ | _⟩ <;> [exact Tᗮ.isSymmetricProjection_starProjection;
      exact T.isSymmetricProjection_starProjection]
  have hpS_sum : ∑ j : Bool, pS j = 1 := by
    rw [Fintype.sum_bool]
    exact LinearMap.ext fun x ↦ S.starProjection_add_starProjection_orthogonal x
  have hpT_sum : ∑ j : Bool, pT j = 1 := by
    rw [Fintype.sum_bool]
    exact LinearMap.ext fun x ↦ T.starProjection_add_starProjection_orthogonal x
  have hnd : ∀ j, Disjoint (LinearMap.range (pS j)) (LinearMap.ker (pT j)) := by
    have hdisj1 : Disjoint S Tᗮ := Submodule.disjoint_orthogonal_of_directedProjectionGap_lt_one S T
      ((S.directedProjectionGap_le_projectionGap T).trans_lt
        (by rw [Submodule.projectionGap_def]; exact hD_lt))
    have hdisj2 : Disjoint Sᗮ Tᗮᗮ :=
      Submodule.disjoint_orthogonal_of_directedProjectionGap_lt_one Sᗮ Tᗮ
        ((Sᗮ.directedProjectionGap_le_projectionGap Tᗮ).trans_lt
          (by rw [Submodule.projectionGap_orthogonal, Submodule.projectionGap_def]; exact hD_lt))
    rintro ⟨_ | _⟩
    · simpa only [pS, pT, Bool.cond_false, P_Sperp, P_Tperp, Submodule.range_starProjection,
        Submodule.ker_starProjection] using hdisj2
    · simpa only [pS, pT, Bool.cond_true, P_S, P_T, Submodule.range_starProjection,
        Submodule.ker_starProjection] using hdisj1
  obtain ⟨U₀_iso, hU₀_iso, -⟩ :=
    TauCeti.existsUnique_linearIsometryEquiv_comp_operatorAbs_eq hpS hpS_sum hpT hpT_sum hnd
  let U₀ : E →L[ℂ] E := U₀_iso.toContinuousLinearEquiv
  let U : QubitOp q := (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm U₀
  have hU_clm : Matrix.toEuclideanCLM (𝕜 := ℂ) U = U₀ :=
    (Matrix.toEuclideanCLM (𝕜 := ℂ)).apply_symm_apply U₀
  have hU_mem : U ∈ Matrix.unitaryGroup (QubitBasis q) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff_inner_toEuclideanCLM, hU_clm]
    exact fun x y ↦ U₀_iso.inner_map_map x y
  have hT_op_eq : T_op = P_T * P_S + P_Tperp * P_Sperp := by
    simp only [T_op, hPSp_eq, hPTp_eq]
  have hU₀_C_lin : (U₀ : E →ₗ[ℂ] E) ∘ₗ (T_op : E →ₗ[ℂ] E).operatorAbs = (T_op : E →ₗ[ℂ] E) := by
    have hs := (TauCeti.forall_comp_operatorAbs_eq_iff
      (CompleteOrthogonalIdempotents.of_isSymmetricProjection hpS hpS_sum)
      (CompleteOrthogonalIdempotents.of_isSymmetricProjection hpT hpT_sum).toOrthogonalIdempotents
      (fun j ↦ (hpS j).isSymmetric) (fun j ↦ (hpT j).isSymmetric) (U₀ : E →ₗ[ℂ] E)).mp hU₀_iso
    have hsum_eq : (∑ k : Bool, pT k ∘ₗ pS k) = (T_op : E →ₗ[ℂ] E) := by
      rw [Fintype.sum_bool, hT_op_eq]; rfl
    rwa [hsum_eq] at hs
  have hC_opAbs : (C : E →ₗ[ℂ] E) = (T_op : E →ₗ[ℂ] E).operatorAbs := by
    apply LinearMap.IsPositive.eq_operatorAbs T_op.isPositive_modulus
    refine LinearMap.ext fun x ↦ ext_inner_right (𝕜 := ℂ) fun y ↦ ?_
    change ⟪(C ∘L C) x, y⟫_ℂ = ⟪(T_op : E →ₗ[ℂ] E).adjoint (T_op x), y⟫_ℂ
    rw [ContinuousLinearMap.modulus_comp_modulus, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_left, LinearMap.adjoint_inner_left]
    rfl
  have hU₀_C : U₀ * C = T_op := by
    apply ContinuousLinearMap.coe_injective
    change (U₀ : E →ₗ[ℂ] E) ∘ₗ (C : E →ₗ[ℂ] E) = (T_op : E →ₗ[ℂ] E)
    rw [hC_opAbs]; exact hU₀_C_lin
  have hU₀_P : U₀ * P_S = P_T * U₀ := by
    apply ContinuousLinearMap.coe_injective
    exact TauCeti.comp_eq_comp_of_forall_comp_operatorAbs_eq
      hpS hpS_sum hpT hpT_sum hnd hU₀_iso true
  have hPS_idem : P_S * P_S = P_S := S.isIdempotentElem_starProjection.eq
  have hPT_idem : P_T * P_T = P_T := T.isIdempotentElem_starProjection.eq
  have hPS_adj : P_S.adjoint = P_S := (isSelfAdjoint_starProjection S).adjoint_eq
  have hPT_adj : P_T.adjoint = P_T := (isSelfAdjoint_starProjection T).adjoint_eq
  have hPT_H : P_T * H_clm = H_clm * P_T := by
    apply ContinuousLinearMap.ext; intro x
    have h1 : H_clm (P_T x) ∈ T := hT_inv _ (T.starProjection_apply_mem x)
    have h2 : H_clm (P_Tperp x) ∈ Tᗮ := hTperp_inv _ (Tᗮ.starProjection_apply_mem x)
    calc P_T (H_clm x) = P_T (H_clm (P_T x + P_Tperp x)) := by
          rw [Submodule.starProjection_add_starProjection_orthogonal]
      _ = P_T (H_clm (P_T x)) + P_T (H_clm (P_Tperp x)) := by rw [map_add, map_add]
      _ = H_clm (P_T x) := by
          rw [Submodule.starProjection_eq_self_iff.mpr h1,
            Submodule.starProjection_apply_eq_zero_iff (K := T).mpr h2, add_zero]
  obtain ⟨hC_sq, hC_PS, hm_pos, hm_le, hC_norm, hC_coercive, hU_vec, hbd_alg⟩ :=
    intertwiner_polar_and_blockDiag P_S P_T H_clm U₀ hPS_idem hPT_idem hPS_adj hPT_adj
      (fun x ↦ U₀_iso.norm_map x) hU₀_C hU₀_P hPT_H hD_lt
  have hPS_norm : ‖P_S‖ ≤ 1 := by
    rw [show P_S = S.starProjection from rfl, hPS, Matrix.l2_opNorm_toEuclideanCLM]
    exact l2_opNorm_isometry_proj_le_one hV
  have hPSp_norm : ‖1 - P_S‖ ≤ 1 := by
    rw [← hPS_1, Matrix.l2_opNorm_toEuclideanCLM]
    exact l2_opNorm_one_sub_isometry_proj_le_one hV
  have hU_norm : ‖(1 : QubitOp q) - U‖ ≤ 2 * Real.sqrt 2 * (‖(1 - P) * H * P‖ / Δ) := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM, map_sub, map_one, hU_clm]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    calc ‖(1 - U₀) x‖ ≤ Real.sqrt 2 * ‖P_S - P_T‖ * ‖x‖ := hU_vec x
      _ ≤ Real.sqrt 2 * (2 * (‖(1 - P) * H * P‖ / Δ)) * ‖x‖ := by gcongr
      _ = 2 * Real.sqrt 2 * (‖(1 - P) * H * P‖ / Δ) * ‖x‖ := by ring
  have hbd : IsBlockDiag P (Uᴴ * H * U) := by
    refine isBlockDiag_of_isHermitian (isHermitian_isometry_proj V) ?_ ?_
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hH.eq, Matrix.mul_assoc]
    · suffices h0 : Matrix.toEuclideanCLM (𝕜 := ℂ) (P * (Uᴴ * H * U) * (1 - P)) = 0 by
        have h0' := congrArg (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm h0
        rwa [(Matrix.toEuclideanCLM (𝕜 := ℂ)).symm_apply_apply, map_zero] at h0'
      have hclm_mul : ∀ A B : QubitOp q, Matrix.toEuclideanCLM (𝕜 := ℂ) (A * B) =
          Matrix.toEuclideanCLM (𝕜 := ℂ) A * Matrix.toEuclideanCLM (𝕜 := ℂ) B :=
        fun A B ↦ map_mul (Matrix.toEuclideanCLM (𝕜 := ℂ)) A B
      dsimp only [P]
      rw [hclm_mul, hclm_mul, hclm_mul, hclm_mul, ← hPS, hPS_1,
        (Matrix.adjoint_toEuclideanCLM (𝕜 := ℂ) U).symm, hU_clm]
      exact hbd_alg
  exact ⟨U, U₀, P_S, P_T, C, m, hU_mem, hbd, hU_norm, hU_clm, hPS.symm, hPS_1, hPS_idem,
    hPT_idem, hPS_adj, hPT_adj, T_op.adjoint_modulus, hU₀_C, hC_sq, hC_PS, hPT_H, hPS_norm,
    hPSp_norm, hC_norm, hD_le, rfl, hm_pos, hm_le, hC_coercive⟩

/-- Schrieffer-Wolff intertwining unitary for `κ = ‖(1 - P) * H * P‖ / Δ < 1 / 2`
(`thm:dir-rotation` part 1, `appendix.tex:111`): produces unitary `U` with `‖1 - U‖ ≤ 2 * √2 * κ`
such that `Uᴴ * H * U` is block-diagonal with respect to `P = V * Vᴴ`. -/
theorem schriefferWolff_rotation {q : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix (QubitBasis q) ι ℂ} (hV : IsIsometry V) {H : QubitOp q} (hH : H.IsHermitian)
    {lamMaxA Δ : ℝ} (hΔ : 0 < Δ)
    (hS_le : ∀ x ∈ LinearMap.range (Matrix.toEuclideanLin (𝕜 := ℂ) V),
      RCLike.re ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) H x, x⟫_ℂ ≤ lamMaxA * ‖x‖ ^ 2)
    (hSperp_ge : ∀ y ∈ (LinearMap.range (Matrix.toEuclideanLin (𝕜 := ℂ) V))ᗮ,
      (lamMaxA + Δ) * ‖y‖ ^ 2 ≤ RCLike.re ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) H y, y⟫_ℂ)
    (hκ : ‖(1 - V * Vᴴ) * H * (V * Vᴴ)‖ / Δ < 1 / 2) :
    ∃ U ∈ Matrix.unitaryGroup (QubitBasis q) ℂ,
      IsBlockDiag (V * Vᴴ) (Uᴴ * H * U) ∧
      ‖(1 : QubitOp q) - U‖ ≤ 2 * Real.sqrt 2 * (‖(1 - V * Vᴴ) * H * (V * Vᴴ)‖ / Δ) := by
  rcases schriefferWolff_core hV hH hΔ hS_le hSperp_ge hκ with ⟨U, _, _, _, _, _, hU, hbd, hη, _⟩
  exact ⟨U, hU, hbd, hη⟩

/-- Davis direct rotation / Schrieffer-Wolff theorem (`thm:dir-rotation`, `appendix.tex:110-133`):
for `κ = ‖(1 - P) * H * P‖ / Δ < 1 / 16`, the direct rotation `U` satisfies `‖1 - U‖ ≤ 2 * √2 * κ`,
block-diagonalizes `H` along `P = V * Vᴴ`, and achieves effective Hamiltonian approximation error
`‖Vᴴ * (Uᴴ * H * U) * V - Vᴴ * H * V‖ ≤ 5 * ‖(1 - P) * H * P‖ * κ` (`c = 5`). -/
theorem schriefferWolff_direct_rotation {q : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix (QubitBasis q) ι ℂ} (hV : IsIsometry V) {H : QubitOp q} (hH : H.IsHermitian)
    {lamMaxA Δ : ℝ} (hΔ : 0 < Δ)
    (hS_le : ∀ x ∈ LinearMap.range (Matrix.toEuclideanLin (𝕜 := ℂ) V),
      RCLike.re ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) H x, x⟫_ℂ ≤ lamMaxA * ‖x‖ ^ 2)
    (hSperp_ge : ∀ y ∈ (LinearMap.range (Matrix.toEuclideanLin (𝕜 := ℂ) V))ᗮ,
      (lamMaxA + Δ) * ‖y‖ ^ 2 ≤ RCLike.re ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) H y, y⟫_ℂ)
    (hκ : ‖(1 - V * Vᴴ) * H * (V * Vᴴ)‖ / Δ < 1 / 16) :
    let P := V * Vᴴ
    let R := (1 - P) * H * P
    let κ := ‖R‖ / Δ
    ∃ U ∈ Matrix.unitaryGroup (QubitBasis q) ℂ,
      IsBlockDiag P (Uᴴ * H * U) ∧
      ‖(1 : QubitOp q) - U‖ ≤ 2 * Real.sqrt 2 * κ ∧
      ‖Vᴴ * (Uᴴ * H * U) * V - Vᴴ * H * V‖ ≤ 5 * ‖R‖ * κ := by
  intro P R κ
  set E := EuclideanSpace ℂ (QubitBasis q)
  set H_clm := Matrix.toEuclideanCLM (𝕜 := ℂ) H
  rcases schriefferWolff_core hV hH hΔ hS_le hSperp_ge (hκ.trans (by norm_num)) with
    ⟨U, U₀, P_S, P_T, C, m, hU, hbd, hη, hU_clm, hPS, hPS_1, hPS_idem, hPT_idem, hPS_adj, hPT_adj,
      hC_adj, hU₀_C, hC_sq, hC_PS, hPT_H, hPS_norm, hPSp_norm, hC_norm, hD_le, hm_eq, hm_pos, hm_le,
      hC_coercive⟩
  have hH_adj : H_clm.adjoint = H_clm := by rw [Matrix.adjoint_toEuclideanCLM, hH.eq]
  have hm_14 : (14 / 15 : ℝ) ≤ m := by
    have hD18 : ‖P_S - P_T‖ ≤ 1 / 8 := by linarith
    rw [hm_eq]
    refine Real.le_sqrt_of_sq_le ?_
    have hsq : ‖P_S - P_T‖ ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hD18 2
    nlinarith
  have hclm_mul : ∀ A B : QubitOp q, Matrix.toEuclideanCLM (𝕜 := ℂ) (A * B) =
      Matrix.toEuclideanCLM (𝕜 := ℂ) A * Matrix.toEuclideanCLM (𝕜 := ℂ) B :=
    fun A B ↦ map_mul (Matrix.toEuclideanCLM (𝕜 := ℂ)) A B
  have hclm_sub : ∀ A B : QubitOp q, Matrix.toEuclideanCLM (𝕜 := ℂ) (A - B) =
      Matrix.toEuclideanCLM (𝕜 := ℂ) A - Matrix.toEuclideanCLM (𝕜 := ℂ) B :=
    fun A B ↦ map_sub (Matrix.toEuclideanCLM (𝕜 := ℂ)) A B
  have hR_norm : ‖(1 - P_S) * H_clm * P_S‖ ≤ ‖R‖ := by
    have hR_eq : (1 - P_S) * H_clm * P_S = Matrix.toEuclideanCLM (𝕜 := ℂ) R := by
      dsimp only [R, P, H_clm]
      rw [hclm_mul, hclm_mul, hPS, hPS_1]
    exact le_of_eq (by rw [hR_eq, Matrix.l2_opNorm_toEuclideanCLM])
  have heff := effective_error_bound_of_intertwiner P_S P_T H_clm U₀ C hPS_idem hPT_idem hPS_adj
    hPT_adj hH_adj hC_adj hU₀_C hC_sq hC_PS hPT_H hPS_norm hPSp_norm hC_norm hm_pos
    hm_le hm_14 hC_coercive (div_nonneg (norm_nonneg _) hΔ.le) (norm_nonneg _) hD_le hR_norm
  have hmat_err : ‖Vᴴ * (Uᴴ * H * U) * V - Vᴴ * H * V‖ ≤ 5 * ‖R‖ * κ := by
    rw [← l2_opNorm_proj_sub_conj_eq hV (Uᴴ * H * U) (Vᴴ * H * V),
      ← Matrix.l2_opNorm_toEuclideanCLM]
    have heq : Matrix.toEuclideanCLM (𝕜 := ℂ)
        ((V * Vᴴ) * (Uᴴ * H * U) * (V * Vᴴ) - V * (Vᴴ * H * V) * Vᴴ) =
        P_S * U₀.adjoint * H_clm * U₀ * P_S - P_S * H_clm * P_S := by
      have hVPV : V * (Vᴴ * H * V) * Vᴴ = (V * Vᴴ) * H * (V * Vᴴ) := by
        simp only [Matrix.mul_assoc]
      have hassoc : ∀ (A B C' D : E →L[ℂ] E),
          A * (B * C' * D) * A - A * C' * A = A * B * C' * D * A - A * C' * A := fun A B C' D ↦ by
        rw [← mul_assoc A (B * C') D, ← mul_assoc A B C']
      rw [hVPV, hclm_sub, hclm_mul, hclm_mul, hclm_mul, hclm_mul, hclm_mul, hclm_mul, hPS,
        (Matrix.adjoint_toEuclideanCLM (𝕜 := ℂ) U).symm, hU_clm]
      exact hassoc P_S U₀.adjoint H_clm U₀
    rw [heq]; exact heff
  exact ⟨U, hU, hbd, hη, hmat_err⟩

/-- Witnessed `(q, 2 * √2 * κ, 5 * ‖R‖ * κ)`-Hamiltonian embedding from `thm:dir-rotation`. -/
theorem schriefferWolff_isEmbeddingWith {q : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix (QubitBasis q) ι ℂ} (hV : IsIsometry V) {H : QubitOp q} (hH : H.IsHermitian)
    {A : TargetOp ι} (hVA : Vᴴ * H * V = A) {lamMaxA Δ : ℝ} (hΔ : 0 < Δ)
    (hS_le : ∀ x ∈ LinearMap.range (Matrix.toEuclideanLin (𝕜 := ℂ) V),
      RCLike.re ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) H x, x⟫_ℂ ≤ lamMaxA * ‖x‖ ^ 2)
    (hSperp_ge : ∀ y ∈ (LinearMap.range (Matrix.toEuclideanLin (𝕜 := ℂ) V))ᗮ,
      (lamMaxA + Δ) * ‖y‖ ^ 2 ≤ RCLike.re ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) H y, y⟫_ℂ)
    (hκ : ‖(1 - V * Vᴴ) * H * (V * Vᴴ)‖ / Δ < 1 / 16) :
    let R := (1 - V * Vᴴ) * H * (V * Vᴴ)
    let κ := ‖R‖ / Δ
    ∃ U : QubitOp q, IsEmbeddingWith q (2 * Real.sqrt 2 * κ) (5 * ‖R‖ * κ) H A V U := by
  rcases schriefferWolff_direct_rotation hV hH hΔ hS_le hSperp_ge hκ with
    ⟨U, hU, hbd, hη, hε⟩
  rw [hVA] at hε
  exact ⟨U, hV, hU, hbd, hη, hε⟩

/-- Existential `(q, 2 * √2 * κ, 5 * ‖R‖ * κ)`-Hamiltonian embedding (`thm:dir-rotation`,
`appendix.tex:115`). -/
theorem schriefferWolff_isEmbedding {q : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix (QubitBasis q) ι ℂ} (hV : IsIsometry V) {H : QubitOp q} (hH : H.IsHermitian)
    {A : TargetOp ι} (hVA : Vᴴ * H * V = A) {lamMaxA Δ : ℝ} (hΔ : 0 < Δ)
    (hS_le : ∀ x ∈ LinearMap.range (Matrix.toEuclideanLin (𝕜 := ℂ) V),
      RCLike.re ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) H x, x⟫_ℂ ≤ lamMaxA * ‖x‖ ^ 2)
    (hSperp_ge : ∀ y ∈ (LinearMap.range (Matrix.toEuclideanLin (𝕜 := ℂ) V))ᗮ,
      (lamMaxA + Δ) * ‖y‖ ^ 2 ≤ RCLike.re ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) H y, y⟫_ℂ)
    (hκ : ‖(1 - V * Vᴴ) * H * (V * Vᴴ)‖ / Δ < 1 / 16) :
    let R := (1 - V * Vᴴ) * H * (V * Vᴴ)
    let κ := ‖R‖ / Δ
    IsEmbedding q (2 * Real.sqrt 2 * κ) (5 * ‖R‖ * κ) H A :=
  let ⟨_, hW⟩ := schriefferWolff_isEmbeddingWith hV hH hVA hΔ hS_le hSperp_ge hκ
  hW.toIsEmbedding

end

end Papers.arxiv_2401_08550
