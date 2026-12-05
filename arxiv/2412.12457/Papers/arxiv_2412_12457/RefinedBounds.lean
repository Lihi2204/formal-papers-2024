module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sultan Aitzhan, David M. Ambrose, "Local
   well-posedness of the Benjamin-Ono equation with spatially quasiperiodic data",
   arXiv:2412.12457, https://arxiv.org/abs/2412.12457. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2412_12457.RegularizedData
public import Papers.arxiv_2412_12457.UniformBounds

/-!
# Higher-Regularity Bona–Smith Estimate

This module formalizes the higher-regularity Bona–Smith estimate from
Section 3.3 of Aitzhan–Ambrose (`arXiv:2412.12457v1`): any regularized solution with regularized
initial datum $(u_0)_\delta$ ($\delta \ge 1$) bounded in $H^s_{qp}$ on $[0, T]$ lifts uniquely to
$H^{s + l}_{qp}$ ($l \ge 0$) with quantitative bound
$\|u_{n, \delta}(t)\|_{H^{s + l}_{qp}} \le C(N, s, l, \alpha, B, T)\, \delta^l \|u_0\|_{H^s_{qp}}$.

## Source correspondence

Formalizes Section 3.3 (Proposition `\label{refinedbound}`, lines 911–968) of `arXiv:2412.12457v1`
(2024-12-16).

## Formalization Notes

None.
-/

public section

open Filter Metric Set
open scoped InnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2412_12457

section RefinedBoundedness

variable {N : ℕ}

/-- Grönwall growth rate in Proposition `\label{refinedbound}` for $H^{s + l}_{qp}$ ($l \ge 0$). -/
def refinedBoundRate (N : ℕ) (s l : ℝ) (α : Fin N → ℝ) (B : ℝ) : ℝ :=
  (2 * fracLeibnizConst N (s + l) (s - 1) + (1 / 2 : ℝ) * sobolevConst N (s - 1)) *
    freqNorm α * B * (2 : ℝ) ^ ((s + l) / 2)

lemma refinedBoundRate_def (N : ℕ) (s l : ℝ) (α : Fin N → ℝ) (B : ℝ) :
    refinedBoundRate N s l α B =
      (2 * fracLeibnizConst N (s + l) (s - 1) + (1 / 2 : ℝ) * sobolevConst N (s - 1)) *
        freqNorm α * B * (2 : ℝ) ^ ((s + l) / 2) := by rfl

lemma refinedBoundRate_nonneg {N : ℕ} {s l : ℝ} {α : Fin N → ℝ} {B : ℝ} (hB : 0 ≤ B) :
    0 ≤ refinedBoundRate N s l α B := by
  rw [refinedBoundRate_def]
  have hf : 0 ≤ fracLeibnizConst N (s + l) (s - 1) := fracLeibnizConst_nonneg N (s + l) (s - 1)
  have hs : 0 ≤ sobolevConst N (s - 1) := sobolevConst_nonneg N (s - 1)
  have ha : 0 ≤ freqNorm α := freqNorm_nonneg α
  have h2 : 0 ≤ (2 : ℝ) ^ ((s + l) / 2) := Real.rpow_nonneg zero_le_two _
  positivity

/-- Uniform prefactor in Proposition `\label{refinedbound}`:
$\|u_{n,\delta}(t)\|_{H^{s+l}_{qp}} \le C(N, s, l, \alpha, B, T)\, \delta^l \|u_0\|_{H^s_{qp}}$. -/
def refinedBoundConst (N : ℕ) (s l : ℝ) (α : Fin N → ℝ) (B T : ℝ) : ℝ :=
  (2 : ℝ) ^ ((s + l) / 2) *
    (1 + ((2 : ℝ) ^ (l / 2) +
      2 * fracLeibnizConst N (s + l) (s - 1) * freqNorm α * B * (2 : ℝ) ^ ((s + l) / 2) *
        max T 0) *
      Real.exp (refinedBoundRate N s l α B * max T 0))

lemma refinedBoundConst_def (N : ℕ) (s l : ℝ) (α : Fin N → ℝ) (B T : ℝ) :
    refinedBoundConst N s l α B T =
      (2 : ℝ) ^ ((s + l) / 2) *
        (1 + ((2 : ℝ) ^ (l / 2) +
          2 * fracLeibnizConst N (s + l) (s - 1) * freqNorm α * B * (2 : ℝ) ^ ((s + l) / 2) *
            max T 0) *
          Real.exp (refinedBoundRate N s l α B * max T 0)) := by rfl

lemma refinedBoundConst_pos {N : ℕ} {s l : ℝ} {α : Fin N → ℝ} {B T : ℝ} (hB : 0 ≤ B) :
    0 < refinedBoundConst N s l α B T := by
  rw [refinedBoundConst_def]
  have hf : 0 ≤ fracLeibnizConst N (s + l) (s - 1) := fracLeibnizConst_nonneg N (s + l) (s - 1)
  have h2a : 0 < (2 : ℝ) ^ ((s + l) / 2) := Real.rpow_pos_of_pos zero_lt_two _
  have h2b : 0 ≤ (2 : ℝ) ^ (l / 2) := Real.rpow_nonneg zero_le_two _
  have ha : 0 ≤ freqNorm α := freqNorm_nonneg α
  have hT : 0 ≤ max T 0 := le_max_right T 0
  have hexp : 0 < Real.exp (refinedBoundRate N s l α B * max T 0) := Real.exp_pos _
  positivity

private lemma norm_castLE_congr {s₁ s₁' s₂ : ℝ} (hs : s₁ = s₁')
    (h1 : s₁ ≤ s₂) (h2 : s₁' ≤ s₂) (u : QPSobolev N s₂) :
    ‖QPSobolev.castLE h1 u‖ = ‖QPSobolev.castLE h2 u‖ := by
  subst hs; rfl

private lemma inner_fracDerivL2_regBOVectorField_lift_le {s l : ℝ} (hs : (N : ℝ) / 2 + 1 < s)
    (hl : 0 ≤ l) (α : Fin N → ℝ) (n : ℝ) {B : ℝ} (v : QPSobolev N (s + l))
    (hv_bdd : ‖QPSobolev.castLE (le_add_of_nonneg_right hl) v‖ ≤ B) :
    ⟪QPSobolev.fracDerivL2
        (QPSobolev.nonneg_of_div_two_lt (lt_of_lt_of_le (lt_trans (lt_add_one _) hs)
          (le_add_of_nonneg_right hl))) v,
      QPSobolev.fracDerivL2
        (QPSobolev.nonneg_of_div_two_lt (lt_of_lt_of_le (lt_trans (lt_add_one _) hs)
          (le_add_of_nonneg_right hl)))
        (regBOVectorField (lt_of_lt_of_le (lt_trans (lt_add_one _) hs)
          (le_add_of_nonneg_right hl)) α n v)⟫_ℝ ≤
      refinedBoundRate N s l α B *
        ‖QPSobolev.fracDerivL2
            (QPSobolev.nonneg_of_div_two_lt (lt_of_lt_of_le (lt_trans (lt_add_one _) hs)
              (le_add_of_nonneg_right hl))) v‖ ^ 2 +
        (2 * fracLeibnizConst N (s + l) (s - 1) * freqNorm α * B *
          (2 : ℝ) ^ ((s + l) / 2) *
          ‖QPSobolev.toL2
            (QPSobolev.nonneg_of_div_two_lt (lt_of_lt_of_le (lt_trans (lt_add_one _) hs)
              (le_add_of_nonneg_right hl))) v‖) *
        ‖QPSobolev.fracDerivL2
            (QPSobolev.nonneg_of_div_two_lt (lt_of_lt_of_le (lt_trans (lt_add_one _) hs)
              (le_add_of_nonneg_right hl))) v‖ := by
  let hr_alg : (N : ℝ) / 2 < s + l :=
    lt_of_lt_of_le (lt_trans (lt_add_one _) hs) (le_add_of_nonneg_right hl)
  let hr_nn : 0 ≤ s + l := QPSobolev.nonneg_of_div_two_lt hr_alg
  let hs₁ : (N : ℝ) / 2 < s - 1 := lt_sub_iff_add_lt.mpr hs
  have hr_gt1 : 1 < s + l := by
    have : 1 < s := by linarith [div_nonneg (Nat.cast_nonneg N) (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  let Dv := QPSobolev.fracDerivL2 hr_nn v
  let w := QPSobolev.chiTrunc α n v
  let Dw := QPSobolev.fracDerivL2 hr_nn w
  have hB : 0 ≤ B := (norm_nonneg _).trans hv_bdd
  have hlin : ⟪Dv, QPSobolev.fracDerivL2 hr_nn (QPSobolev.chiHilbertDeriv2Op α n v)⟫_ℝ = 0 := by
    rw [QPSobolev.fracDerivL2_chiHilbertDeriv2Op, real_inner_comm,
      QPSobolev.inner_chiHilbertDeriv2Op_self]
  have hw_Hs : ‖QPSobolev.castLE (le_add_of_nonneg_right hl) w‖ ≤ B := by
    have hcomm : QPSobolev.castLE (le_add_of_nonneg_right hl) w =
        QPSobolev.chiTrunc α n (QPSobolev.castLE (le_add_of_nonneg_right hl) v) := by
      ext k; simp [w]
    rw [hcomm]
    exact (QPSobolev.norm_chiTrunc_le α n _).trans hv_bdd
  have hmax1 : max (s + l) ((s - 1) + 1) = s + l := by
    rw [sub_add_cancel]; exact max_eq_left (le_add_of_nonneg_right hl)
  have hmax2 : max (s - 1) ((s + l) - 1) = (s + l) - 1 := max_eq_right (by linarith)
  let w_in : QPSobolev N (max (s + l) (s - 1 + 1)) := QPSobolev.castLE (by rw [hmax1]) w
  let dw_in : QPSobolev N (max (s - 1) ((s + l) - 1)) :=
    QPSobolev.castLE (by rw [hmax2]) (QPSobolev.derivOp α w)
  have hsplit_eq : QPSobolev.fracDerivL2 hr_nn
        (QPSobolev.algebraMul hr_alg w (QPSobolev.chiDerivOp α n v)) =
      QPSobolev.fracLeibnizComm hr_gt1 hs₁ w_in dw_in +
        QPSobolev.l1L2Mul hs₁ (QPSobolev.castLE (by linarith : s - 1 ≤ s + l) w)
          (QPSobolev.chiDerivOp α n Dw) := by
    have hcomm := QPSobolev.fracLeibnizComm_eq hr_gt1 hs₁ hr_alg w_in dw_in
      (QPSobolev.chiDerivOp α n v)
      (fun k ↦ by
        simp only [QPSobolev.chiDerivOp_coeff, dw_in, QPSobolev.castLE_coeff,
          QPSobolev.derivOp_coeff, w, QPSobolev.chiTrunc_coeff]
        split_ifs <;> ring)
    have hM1 : QPSobolev.algebraMul hr_alg
          (QPSobolev.castLE (le_max_left (s + l) (s - 1 + 1)) w_in)
          (QPSobolev.chiDerivOp α n v) =
        QPSobolev.algebraMul hr_alg w (QPSobolev.chiDerivOp α n v) := by
      ext k; simp [w_in]
    have hM2 : QPSobolev.l1L2Mul hs₁
          (QPSobolev.castLE (le_trans (le_add_of_nonneg_right zero_le_one)
            (le_max_right (s + l) (s - 1 + 1))) w_in)
          (QPSobolev.fracDerivL2 hr_nn (QPSobolev.chiDerivOp α n v)) =
        QPSobolev.l1L2Mul hs₁ (QPSobolev.castLE (by linarith : s - 1 ≤ s + l) w)
          (QPSobolev.chiDerivOp α n Dw) := by
      rw [fracDerivL2_chiDerivOp hr_nn α n v]
      ext k
      simp only [QPSobolev.l1L2Mul_coeff, QPSobolev.castLE_coeff, QPSobolev.chiDerivOp_coeff,
        w_in, Dw, w, QPSobolev.fracDerivL2_coeff, QPSobolev.chiTrunc_coeff]
    rw [hM1, hM2] at hcomm
    exact eq_add_of_sub_eq hcomm.symm
  have hnonlin_inner : ⟪Dv, QPSobolev.fracDerivL2 hr_nn (regBONonlinear hr_alg α n v)⟫_ℝ =
      ⟪Dw, QPSobolev.fracLeibnizComm hr_gt1 hs₁ w_in dw_in⟫_ℝ +
        ⟪Dw, QPSobolev.l1L2Mul hs₁ (QPSobolev.castLE (by linarith : s - 1 ≤ s + l) w)
          (QPSobolev.chiDerivOp α n Dw)⟫_ℝ := by
    rw [regBONonlinear_def, QPSobolev.fracDerivL2_chiTrunc, real_inner_comm,
      QPSobolev.inner_chiTrunc_left, real_inner_comm]
    have hDv_chi : QPSobolev.chiTrunc α n Dv = Dw := by
      ext k; simp [Dv, Dw, w]
    rw [hDv_chi]
    change ⟪Dw, QPSobolev.fracDerivL2 hr_nn
      (QPSobolev.algebraMul hr_alg w (QPSobolev.chiDerivOp α n v))⟫_ℝ = _
    rw [hsplit_eq, inner_add_right]
  have hDw_le_Dv : ‖Dw‖ ≤ ‖Dv‖ := by
    rw [show Dw = QPSobolev.chiTrunc α n Dv from by ext k; simp [Dv, Dw, w]]
    exact QPSobolev.norm_chiTrunc_le α n Dv
  have hw_le_split : ‖w‖ ≤ (2 : ℝ) ^ ((s + l) / 2) * (‖QPSobolev.toL2 hr_nn v‖ + ‖Dv‖) :=
    (QPSobolev.norm_chiTrunc_le α n v).trans (QPSobolev.norm_le_toL2_add_fracDerivL2 hr_nn v)
  have hf_nn : 0 ≤ fracLeibnizConst N (s + l) (s - 1) := fracLeibnizConst_nonneg N (s + l) (s - 1)
  have ha_nn : 0 ≤ freqNorm α := freqNorm_nonneg α
  have hI : ⟪Dw, QPSobolev.fracLeibnizComm hr_gt1 hs₁ w_in dw_in⟫_ℝ ≤
      2 * fracLeibnizConst N (s + l) (s - 1) * freqNorm α * B * (2 : ℝ) ^ ((s + l) / 2) *
        (‖QPSobolev.toL2 hr_nn v‖ + ‖Dv‖) * ‖Dv‖ := by
    have hcs := real_inner_le_norm Dw (QPSobolev.fracLeibnizComm hr_gt1 hs₁ w_in dw_in)
    have hcomm := QPSobolev.norm_fracLeibnizComm_le hr_gt1 hs₁ w_in dw_in
    have h1 : ‖QPSobolev.castLE (le_max_left (s + l) (s - 1 + 1)) w_in‖ = ‖w‖ := by
      have heq : QPSobolev.castLE (le_max_left (s + l) (s - 1 + 1)) w_in = w := by
        ext k; simp [w_in]
      rw [heq]
    have h2 : ‖QPSobolev.castLE (le_max_left (s - 1) (s + l - 1)) dw_in‖ ≤ freqNorm α * B := by
      have heq : QPSobolev.castLE (le_max_left (s - 1) (s + l - 1)) dw_in =
          QPSobolev.derivOp α (QPSobolev.castLE (le_add_of_nonneg_right hl) w) := by
        ext k; simp [dw_in]
      rw [heq]
      exact (QPSobolev.norm_derivOp_le α _).trans
        (mul_le_mul_of_nonneg_left hw_Hs ha_nn)
    have h3 : ‖QPSobolev.castLE (le_max_right (s + l) (s - 1 + 1)) w_in‖ ≤ B := by
      have heq : QPSobolev.castLE (le_max_right (s + l) (s - 1 + 1)) w_in =
          QPSobolev.castLE (by linarith : s - 1 + 1 ≤ s + l) w := by ext k; simp [w_in]
      rw [heq, norm_castLE_congr (sub_add_cancel s 1) _ (le_add_of_nonneg_right hl)]
      exact hw_Hs
    have h4 :
        ‖QPSobolev.castLE (le_max_right (s - 1) (s + l - 1)) dw_in‖ ≤ freqNorm α * ‖w‖ := by
      have heq :
          QPSobolev.castLE (le_max_right (s - 1) (s + l - 1)) dw_in = QPSobolev.derivOp α w := by
        ext k; simp [dw_in]
      rw [heq]; exact QPSobolev.norm_derivOp_le α w
    rw [h1] at hcomm
    have hsum : ‖w‖ * ‖QPSobolev.castLE (le_max_left (s - 1) (s + l - 1)) dw_in‖ +
        ‖QPSobolev.castLE (le_max_right (s + l) (s - 1 + 1)) w_in‖ *
          ‖QPSobolev.castLE (le_max_right (s - 1) (s + l - 1)) dw_in‖ ≤
        2 * freqNorm α * B * ‖w‖ := by
      have ha1 := mul_le_mul_of_nonneg_left h2 (norm_nonneg w)
      have ha2 := mul_le_mul h3 h4 (norm_nonneg _) hB
      linarith
    have hcomm2 : ‖QPSobolev.fracLeibnizComm hr_gt1 hs₁ w_in dw_in‖ ≤
        2 * fracLeibnizConst N (s + l) (s - 1) * freqNorm α * B *
          ((2 : ℝ) ^ ((s + l) / 2) * (‖QPSobolev.toL2 hr_nn v‖ + ‖Dv‖)) := by
      calc ‖QPSobolev.fracLeibnizComm hr_gt1 hs₁ w_in dw_in‖
          ≤ fracLeibnizConst N (s + l) (s - 1) * (2 * freqNorm α * B * ‖w‖) :=
            hcomm.trans (mul_le_mul_of_nonneg_left hsum hf_nn)
        _ = 2 * fracLeibnizConst N (s + l) (s - 1) * freqNorm α * B * ‖w‖ := by ring
        _ ≤ 2 * fracLeibnizConst N (s + l) (s - 1) * freqNorm α * B *
              ((2 : ℝ) ^ ((s + l) / 2) * (‖QPSobolev.toL2 hr_nn v‖ + ‖Dv‖)) :=
            mul_le_mul_of_nonneg_left hw_le_split (by positivity)
    calc ⟪Dw, QPSobolev.fracLeibnizComm hr_gt1 hs₁ w_in dw_in⟫_ℝ
        ≤ ‖Dw‖ * ‖QPSobolev.fracLeibnizComm hr_gt1 hs₁ w_in dw_in‖ := hcs
      _ ≤ ‖Dv‖ * (2 * fracLeibnizConst N (s + l) (s - 1) * freqNorm α * B *
            ((2 : ℝ) ^ ((s + l) / 2) * (‖QPSobolev.toL2 hr_nn v‖ + ‖Dv‖))) :=
          mul_le_mul hDw_le_Dv hcomm2 (norm_nonneg _) (norm_nonneg _)
      _ = 2 * fracLeibnizConst N (s + l) (s - 1) * freqNorm α * B * (2 : ℝ) ^ ((s + l) / 2) *
            (‖QPSobolev.toL2 hr_nn v‖ + ‖Dv‖) * ‖Dv‖ := by ring
  have hs_nn_sob : 0 ≤ sobolevConst N (s - 1) := sobolevConst_nonneg N (s - 1)
  have hII : ⟪Dw, QPSobolev.l1L2Mul hs₁ (QPSobolev.castLE (by linarith : s - 1 ≤ s + l) w)
        (QPSobolev.chiDerivOp α n Dw)⟫_ℝ ≤
      (1 / 2 : ℝ) * sobolevConst N (s - 1) * freqNorm α * B *
        (2 : ℝ) ^ ((s + l) / 2) * ‖Dv‖ ^ 2 := by
    let w_s : QPSobolev N (s - 1 + 1) := QPSobolev.castLE (by linarith : s - 1 + 1 ≤ s + l) w
    have hibp := QPSobolev.inner_l1L2Mul_chiDerivOp_eq hs₁ α n w_s
      (chiTrunc_fracDerivL2_chiTrunc hr_nn α n v)
    have hcast_eq : QPSobolev.castLE (by linarith : s - 1 ≤ s - 1 + 1) w_s =
        QPSobolev.castLE (by linarith : s - 1 ≤ s + l) w := by ext k; simp [w_s]
    rw [hcast_eq, real_inner_comm] at hibp
    change ⟪Dw, QPSobolev.l1L2Mul hs₁ (QPSobolev.castLE (by linarith : s - 1 ≤ s + l) w)
        (QPSobolev.chiDerivOp α n Dw)⟫_ℝ =
      -(1 / 2 : ℝ) * ⟪QPSobolev.l1L2Mul (by linarith : (N : ℝ) / 2 < s - 1 + 1 - 1)
        (QPSobolev.derivOp α w_s) Dw, Dw⟫_ℝ at hibp
    rw [hibp]
    have h1 : -(1 / 2 : ℝ) * ⟪QPSobolev.l1L2Mul (by linarith : (N : ℝ) / 2 < s - 1 + 1 - 1)
          (QPSobolev.derivOp α w_s) Dw, Dw⟫_ℝ ≤
        (1 / 2 : ℝ) * |⟪QPSobolev.l1L2Mul (by linarith : (N : ℝ) / 2 < s - 1 + 1 - 1)
          (QPSobolev.derivOp α w_s) Dw, Dw⟫_ℝ| := by
      simpa [abs_mul, abs_neg] using
        le_abs_self (-(1 / 2 : ℝ) * ⟪QPSobolev.l1L2Mul (by linarith : (N : ℝ) / 2 < s - 1 + 1 - 1)
          (QPSobolev.derivOp α w_s) Dw, Dw⟫_ℝ)
    have hcs := abs_real_inner_le_norm
      (QPSobolev.l1L2Mul (by linarith : (N : ℝ) / 2 < s - 1 + 1 - 1)
        (QPSobolev.derivOp α w_s) Dw) Dw
    have hmul := QPSobolev.norm_l1L2Mul_le (by linarith : (N : ℝ) / 2 < s - 1 + 1 - 1)
      (QPSobolev.derivOp α w_s) Dw
    rw [show sobolevConst N (s - 1 + 1 - 1) = sobolevConst N (s - 1) by
      rw [add_sub_cancel_right]] at hmul
    have hws_le : ‖w_s‖ ≤ B := by
      have heq := norm_castLE_congr (sub_add_cancel s 1)
        (by linarith : s - 1 + 1 ≤ s + l) (le_add_of_nonneg_right hl) w
      exact heq.trans_le hw_Hs
    have hdw_s : ‖QPSobolev.derivOp α w_s‖ ≤ freqNorm α * B :=
      (QPSobolev.norm_derivOp_le α w_s).trans (mul_le_mul_of_nonneg_left hws_le ha_nn)
    have h2_ge : (1 : ℝ) ≤ (2 : ℝ) ^ ((s + l) / 2) :=
      Real.one_le_rpow one_le_two (by positivity)
    have hstep1 : |⟪QPSobolev.l1L2Mul (by linarith : (N : ℝ) / 2 < s - 1 + 1 - 1)
          (QPSobolev.derivOp α w_s) Dw, Dw⟫_ℝ| ≤
        sobolevConst N (s - 1) * freqNorm α * B * ‖Dv‖ ^ 2 := by
      refine hcs.trans ?_
      calc ‖QPSobolev.l1L2Mul _ (QPSobolev.derivOp α w_s) Dw‖ * ‖Dw‖
          ≤ (sobolevConst N (s - 1) * (freqNorm α * B) * ‖Dw‖) * ‖Dw‖ :=
            mul_le_mul_of_nonneg_right (hmul.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hdw_s hs_nn_sob) (norm_nonneg _))) (norm_nonneg _)
        _ = sobolevConst N (s - 1) * freqNorm α * B * ‖Dw‖ ^ 2 := by ring
        _ ≤ sobolevConst N (s - 1) * freqNorm α * B * ‖Dv‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hDw_le_Dv 2)
              (by positivity)
    refine h1.trans ((mul_le_mul_of_nonneg_left hstep1 (by norm_num)).trans ?_)
    have h3 : (1 / 2 : ℝ) * (sobolevConst N (s - 1) * freqNorm α * B * ‖Dv‖ ^ 2) * 1 ≤
        (1 / 2 : ℝ) * (sobolevConst N (s - 1) * freqNorm α * B * ‖Dv‖ ^ 2) *
          (2 : ℝ) ^ ((s + l) / 2) :=
      mul_le_mul_of_nonneg_left h2_ge (by positivity)
    linarith
  rw [regBOVectorField_def, map_add, inner_add_right, hnonlin_inner, hlin, add_zero]
  refine (add_le_add hI hII).trans_eq ?_
  rw [refinedBoundRate_def]
  ring

/-- Proposition `\label{refinedbound}` (`L911–968`): if $s > N / 2 + 1$, $\delta \ge 1$, $l \ge 0$,
and $u$ solves the regularized Benjamin–Ono equation on $[0, T]$ with regularized initial datum
$(u_0)_\delta$ and uniform $H^s_{qp}$ bound $\|u(t)\|_{H^s_{qp}} \le B$, then $u$ lifts uniquely
to a regularized solution $v \in C^1([0, T]; H^{s + l}_{qp})$ starting from $(u_0)_\delta$ such that
$\|v(t)\|_{H^{s + l}_{qp}} \le C(N, s, l, \alpha, B, T)\, \delta^l \|u_0\|_{H^s_{qp}}$
on $[0, T]$. -/
theorem exists_isRegBOSolution_lift_of_bound {s l : ℝ} (hs : (N : ℝ) / 2 + 1 < s) (hl : 0 ≤ l)
    (α : Fin N → ℝ) (n : ℝ) {δ : ℝ} (hδ : 1 ≤ δ) (u₀ : QPSobolev N s) {T B : ℝ} (hT : 0 ≤ T)
    {u : ℝ → QPSobolev N s}
    (hu : IsRegBOSolution (lt_trans (lt_add_one _) hs) α n (QPSobolev.dataReg δ u₀) T u)
    (hbdd : ∀ t ∈ Icc 0 T, ‖u t‖ ≤ B) :
    ∃ v : ℝ → QPSobolev N (s + l),
      IsRegBOSolution (lt_of_lt_of_le (lt_trans (lt_add_one _) hs) (le_add_of_nonneg_right hl))
        α n (QPSobolev.dataRegLift δ hl u₀) T v ∧
      (∀ t ∈ Icc 0 T, QPSobolev.castLE (le_add_of_nonneg_right hl) (v t) = u t) ∧
      (∀ t ∈ Icc 0 T, ‖v t‖ ≤ refinedBoundConst N s l α B T * δ ^ l * ‖u₀‖) := by
  let hs_alg : (N : ℝ) / 2 < s := lt_trans (lt_add_one _) hs
  let hr_alg : (N : ℝ) / 2 < s + l := lt_of_lt_of_le hs_alg (le_add_of_nonneg_right hl)
  let hs_nn : 0 ≤ s := QPSobolev.nonneg_of_div_two_lt hs_alg
  let hr_nn : 0 ≤ s + l := QPSobolev.nonneg_of_div_two_lt hr_alg
  let hle : s ≤ s + l := le_add_of_nonneg_right hl
  have hB : 0 ≤ B := (norm_nonneg (u 0)).trans (hbdd 0 ⟨le_rfl, hT⟩)
  let v₀ : QPSobolev N (s + l) := QPSobolev.dataRegLift δ hl u₀
  let M : ℝ := refinedBoundConst N s l α B T * δ ^ l * ‖u₀‖
  have hM_nn : 0 ≤ M := mul_nonneg (mul_nonneg (refinedBoundConst_pos hB).le
    (Real.rpow_nonneg (zero_le_one.trans hδ) l)) (norm_nonneg u₀)
  have hapriori_cast : ∀ (T' : ℝ) (v : ℝ → QPSobolev N (s + l)), 0 ≤ T' → T' ≤ T →
      IsRegBOSolution hr_alg α n v₀ T' v → ∀ t ∈ Icc 0 T', QPSobolev.castLE hle (v t) = u t := by
    intro T' v _ hT' hv
    have hv_cast := hv.castLE hs_alg hle
    rw [show QPSobolev.castLE hle v₀ = QPSobolev.dataReg δ u₀ from
      QPSobolev.castLE_dataRegLift δ hl u₀] at hv_cast
    exact isRegBOSolution_unique hs_alg α n hv_cast (hu.mono hT')
  have hapriori_norm : ∀ (T' : ℝ) (v : ℝ → QPSobolev N (s + l)), 0 ≤ T' → T' ≤ T →
      IsRegBOSolution hr_alg α n v₀ T' v → ∀ t ∈ Icc 0 T', ‖v t‖ ≤ M := by
    intro T' v hT'_nn hT' hv t ht
    have hcast_t : ∀ τ ∈ Icc 0 T', QPSobolev.castLE hle (v τ) = u τ :=
      hapriori_cast T' v hT'_nn hT' hv
    let D := QPSobolev.fracDerivL2 (N := N) hr_nn
    let L := QPSobolev.toL2 (N := N) hr_nn
    let K : ℝ := refinedBoundRate N s l α B
    let E : ℝ := 2 * fracLeibnizConst N (s + l) (s - 1) * freqNorm α * B *
      (2 : ℝ) ^ ((s + l) / 2) * ‖L v₀‖
    have hK : 0 ≤ K := refinedBoundRate_nonneg hB
    have hE : 0 ≤ E := by
      positivity [fracLeibnizConst_nonneg N (s + l) (s - 1), freqNorm_nonneg α]
    have hDv_deriv : ∀ τ ∈ Icc 0 T',
        HasDerivWithinAt (fun x ↦ D (v x)) (D (regBOVectorField hr_alg α n (v τ)))
          (Icc 0 T') τ :=
      fun τ hτ ↦ D.hasFDerivAt.comp_hasDerivWithinAt τ (hv.hasDerivWithinAt hτ)
    have hDv_inner : ∀ τ ∈ Icc 0 T',
        ⟪D (v τ), D (regBOVectorField hr_alg α n (v τ))⟫_ℝ ≤ K * ‖D (v τ)‖ ^ 2 + E * ‖D (v τ)‖ := by
      intro τ hτ
      have hcast_bd : ‖QPSobolev.castLE hle (v τ)‖ ≤ B := by
        rw [hcast_t τ hτ]; exact hbdd τ ⟨hτ.1, hτ.2.trans hT'⟩
      have hL_eq : ‖L (v τ)‖ = ‖L v₀‖ := norm_toL2_isRegBOSolution_eq hr_alg α n hv τ hτ
      have hin := inner_fracDerivL2_regBOVectorField_lift_le hs hl α n (v τ) hcast_bd
      change ⟪D (v τ), D (regBOVectorField hr_alg α n (v τ))⟫_ℝ ≤ _ at hin
      rwa [hL_eq] at hin
    have hgron := norm_le_add_mul_exp_of_inner_le hK hE hDv_deriv hDv_inner t ht
    rw [hv.init] at hgron
    have hv0_bd : ‖v₀‖ ≤ (2 : ℝ) ^ (l / 2) * δ ^ l * ‖u₀‖ :=
      QPSobolev.norm_dataRegLift_le_rpow_norm hδ hl u₀
    have hDv0_bd : ‖D v₀‖ ≤ (2 : ℝ) ^ (l / 2) * δ ^ l * ‖u₀‖ :=
      (QPSobolev.norm_fracDerivL2_le hr_nn v₀).trans hv0_bd
    have hLv0_bd : ‖L v₀‖ ≤ δ ^ l * ‖u₀‖ := by
      have heq : L v₀ = QPSobolev.toL2 hs_nn (QPSobolev.dataReg δ u₀) := by
        ext k; simp [L, v₀]
      rw [heq]
      calc ‖QPSobolev.toL2 hs_nn (QPSobolev.dataReg δ u₀)‖
          ≤ ‖QPSobolev.dataReg δ u₀‖ := QPSobolev.norm_toL2_le hs_nn _
        _ ≤ ‖u₀‖ := QPSobolev.norm_dataReg_le δ u₀
        _ ≤ δ ^ l * ‖u₀‖ := le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_rpow hδ hl)
    have hLvt_bd : ‖L (v t)‖ ≤ δ ^ l * ‖u₀‖ := by
      rw [norm_toL2_isRegBOSolution_eq hr_alg α n hv t ht]; exact hLv0_bd
    have ht_le_max : t ≤ max T 0 := (ht.2.trans hT').trans (le_max_left T 0)
    have hexp_le : Real.exp (K * t) ≤ Real.exp (K * max T 0) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht_le_max hK)
    have hEt_le : E * t ≤ (2 * fracLeibnizConst N (s + l) (s - 1) * freqNorm α * B *
        (2 : ℝ) ^ ((s + l) / 2) * max T 0) * (δ ^ l * ‖u₀‖) := by
      have h1 : E ≤ 2 * fracLeibnizConst N (s + l) (s - 1) * freqNorm α * B *
          (2 : ℝ) ^ ((s + l) / 2) * (δ ^ l * ‖u₀‖) :=
        mul_le_mul_of_nonneg_left hLv0_bd
          (by positivity [fracLeibnizConst_nonneg N (s + l) (s - 1), freqNorm_nonneg α])
      calc E * t ≤ (2 * fracLeibnizConst N (s + l) (s - 1) * freqNorm α * B *
            (2 : ℝ) ^ ((s + l) / 2) * (δ ^ l * ‖u₀‖)) * max T 0 :=
            mul_le_mul h1 ht_le_max ht.1
              (by positivity [fracLeibnizConst_nonneg N (s + l) (s - 1), freqNorm_nonneg α,
                Real.rpow_nonneg (zero_le_one.trans hδ) l])
        _ = (2 * fracLeibnizConst N (s + l) (s - 1) * freqNorm α * B *
            (2 : ℝ) ^ ((s + l) / 2) * max T 0) * (δ ^ l * ‖u₀‖) := by ring
    have hDvt_le : ‖D (v t)‖ ≤ ((2 : ℝ) ^ (l / 2) + 2 * fracLeibnizConst N (s + l) (s - 1) *
        freqNorm α * B * (2 : ℝ) ^ ((s + l) / 2) * max T 0) *
        Real.exp (K * max T 0) * (δ ^ l * ‖u₀‖) := by
      have hsum : ‖D v₀‖ + E * t ≤ ((2 : ℝ) ^ (l / 2) + 2 * fracLeibnizConst N (s + l) (s - 1) *
          freqNorm α * B * (2 : ℝ) ^ ((s + l) / 2) * max T 0) * (δ ^ l * ‖u₀‖) := by
        linarith [hDv0_bd, hEt_le]
      calc ‖D (v t)‖ ≤ (‖D v₀‖ + E * t) * Real.exp (K * t) := hgron
        _ ≤ (((2 : ℝ) ^ (l / 2) + 2 * fracLeibnizConst N (s + l) (s - 1) *
            freqNorm α * B * (2 : ℝ) ^ ((s + l) / 2) * max T 0) * (δ ^ l * ‖u₀‖)) *
            Real.exp (K * max T 0) :=
          mul_le_mul hsum hexp_le (Real.exp_nonneg _)
            (mul_nonneg (by positivity [fracLeibnizConst_nonneg N (s + l) (s - 1),
              freqNorm_nonneg α]) (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hδ) l)
              (norm_nonneg u₀)))
        _ = _ := by ring
    calc ‖v t‖ ≤ (2 : ℝ) ^ ((s + l) / 2) * (‖L (v t)‖ + ‖D (v t)‖) :=
          QPSobolev.norm_le_toL2_add_fracDerivL2 hr_nn (v t)
      _ ≤ (2 : ℝ) ^ ((s + l) / 2) * (δ ^ l * ‖u₀‖ +
            ((2 : ℝ) ^ (l / 2) + 2 * fracLeibnizConst N (s + l) (s - 1) *
              freqNorm α * B * (2 : ℝ) ^ ((s + l) / 2) * max T 0) *
              Real.exp (K * max T 0) * (δ ^ l * ‖u₀‖)) :=
          mul_le_mul_of_nonneg_left (add_le_add hLvt_bd hDvt_le) (Real.rpow_nonneg zero_le_two _)
      _ = M := by dsimp only [M, K]; rw [refinedBoundConst_def]; ring
  obtain ⟨v, hv⟩ := exists_isRegBOSolution_of_apriori_bound hr_alg α n v₀ hT hM_nn hapriori_norm
  exact ⟨v, hv, hapriori_cast T v hT le_rfl hv, hapriori_norm T v hT le_rfl hv⟩

end RefinedBoundedness

end Papers.arxiv_2412_12457

end
