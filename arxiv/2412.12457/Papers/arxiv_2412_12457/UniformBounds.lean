module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sultan Aitzhan, David M. Ambrose, "Local
   well-posedness of the Benjamin-Ono equation with spatially quasiperiodic data",
   arXiv:2412.12457, https://arxiv.org/abs/2412.12457. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2412_12457.RegularizedExistence

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Uniform A Priori Bounds for Regularized Quasiperiodic Benjamin-Ono Solutions

This module formalizes the uniform $L^2_{qp}$ conservation, the
Riccati a priori estimate on $\|D^s_x u_n\|_{L^2_{qp}}$, the $H^s_{qp}$
uniform bound (`\eqref{UB-prop-est2}`), the global continuation lemma
`exists_isRegBOSolution_of_apriori_bound`, and Corollary `\label{UniformBound}` (uniform existence
time and uniform bound, including for compact subsets of initial data) from Section 3.3 of
Aitzhan–Ambrose (`arXiv:2412.12457v1`).

## Source correspondence

Formalizes Section 3.3 (Proposition `\label{UB-prop-L2}`, Proposition `\label{UB-prop}`,
Corollary `\label{UniformBound}`, and `\eqref{UB-prop-est2}`, lines 705–910) of
`arXiv:2412.12457v1` (2024-12-16).

## Formalization Notes

None (note that the closed-form inverse-difference formula in Proposition `\label{UB-prop}`
requires $u_0 \neq 0$ so that $(\|D^s_x u_0\|_{L^2_{qp}} + \|u_0\|_{L^2_{qp}})^{-1}$ is
defined; we also provide the division-free form $A / (1 - C A t)$ valid for all
$u_0 \in H^s_{qp}$, including $u_0 = 0$).
-/

public section

open Filter Metric Set
open scoped InnerProductSpace NNReal Topology

noncomputable section

namespace Papers.arxiv_2412_12457

section UniformBoundSection

variable {N : ℕ}

/-- Conservation of the $L^2_{qp}$ norm along regularized Benjamin–Ono solutions:
$\|u_n(t)\|_{L^2_{qp}} = \|u_0\|_{L^2_{qp}}$ on $[0, T]$. -/
theorem norm_toL2_isRegBOSolution_eq {s : ℝ} (hs : (N : ℝ) / 2 < s) (α : Fin N → ℝ) (n : ℝ)
    {u₀ : QPSobolev N s} {T : ℝ} {u : ℝ → QPSobolev N s}
    (hu : IsRegBOSolution hs α n u₀ T u) :
    ∀ t ∈ Icc 0 T,
      ‖QPSobolev.toL2 (QPSobolev.nonneg_of_div_two_lt hs) (u t)‖ =
        ‖QPSobolev.toL2 (QPSobolev.nonneg_of_div_two_lt hs) u₀‖ := by
  intro t ht
  let hs0 : 0 ≤ s := QPSobolev.nonneg_of_div_two_lt hs
  let L := QPSobolev.toL2 (N := N) hs0
  let y : ℝ → ℝ := fun τ ↦ ‖L (u τ)‖ ^ 2
  have hy_deriv : ∀ τ ∈ Icc 0 T, HasDerivWithinAt y 0 (Icc 0 T) τ := by
    intro τ hτ
    have hL : HasDerivWithinAt (fun r ↦ L (u r))
        (L (regBOVectorField hs α n (u τ))) (Icc 0 T) τ :=
      L.hasFDerivAt.comp_hasDerivWithinAt τ (hu.hasDerivWithinAt hτ)
    have hnorm := hL.norm_sq
    have hlin : ⟪L (u τ), L (QPSobolev.chiHilbertDeriv2Op α n (u τ))⟫_ℝ = 0 := by
      rw [QPSobolev.toL2_chiHilbertDeriv2Op, real_inner_comm,
        QPSobolev.inner_chiHilbertDeriv2Op_self]
    have hnonlin : ⟪L (u τ), L (regBONonlinear hs α n (u τ))⟫_ℝ = 0 := by
      rw [real_inner_comm, toL2_regBONonlinear]
      exact QPSobolev.inner_algebraMul_self_chiDerivOp_eq_zero hs α n (u τ)
    have hinner : 2 * ⟪L (u τ), L (regBOVectorField hs α n (u τ))⟫_ℝ = 0 := by
      rw [regBOVectorField_def, map_add, inner_add_right, hnonlin, hlin, add_zero, mul_zero]
    rwa [hinner] at hnorm
  have hconst := (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le (f := y)
    (f' := fun _ ↦ (0 : ℝ)) (C := 0) hy_deriv
    (fun _ _ ↦ by norm_num) ⟨le_rfl, ht.1.trans ht.2⟩ ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hconst
  have hsq : ‖L (u t)‖ ^ 2 = ‖L u₀‖ ^ 2 := by
    simpa [y, hu.init] using hconst
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Uniform Riccati constant `C = riccatiConst N s α > 0` in Proposition `\label{UB-prop}` and
Corollary `\label{UniformBound}`, independent of the truncation parameter `n`. -/
def riccatiConst (N : ℕ) (s : ℝ) (α : Fin N → ℝ) : ℝ :=
  2 * fracLeibnizConst N s (s - 1) * freqNorm α * (2 : ℝ) ^ s +
    (1 / 2 : ℝ) * sobolevConst N (s - 1) * freqNorm α * (2 : ℝ) ^ (s / 2) + 1

lemma riccatiConst_def (N : ℕ) (s : ℝ) (α : Fin N → ℝ) :
    riccatiConst N s α =
      2 * fracLeibnizConst N s (s - 1) * freqNorm α * (2 : ℝ) ^ s +
        (1 / 2 : ℝ) * sobolevConst N (s - 1) * freqNorm α * (2 : ℝ) ^ (s / 2) + 1 := by rfl

lemma riccatiConst_pos (N : ℕ) (s : ℝ) (α : Fin N → ℝ) : 0 < riccatiConst N s α := by
  rw [riccatiConst_def]
  have h1 : 0 ≤ 2 * fracLeibnizConst N s (s - 1) * freqNorm α * (2 : ℝ) ^ s :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (fracLeibnizConst_nonneg N s (s - 1)))
      (freqNorm_nonneg α)) (Real.rpow_nonneg zero_le_two s)
  have h2 : 0 ≤ (1 / 2 : ℝ) * sobolevConst N (s - 1) * freqNorm α * (2 : ℝ) ^ (s / 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sobolevConst_nonneg N (s - 1)))
      (freqNorm_nonneg α)) (Real.rpow_nonneg zero_le_two (s / 2))
  linarith

lemma fracDerivL2_chiDerivOp {N : ℕ} {s : ℝ} (hs : 0 ≤ s) (α : Fin N → ℝ) (n : ℝ)
    (u : QPSobolev N s) :
    QPSobolev.fracDerivL2 hs (QPSobolev.chiDerivOp α n u) =
      QPSobolev.chiDerivOp α n (QPSobolev.fracDerivL2 hs (QPSobolev.chiTrunc α n u)) := by
  ext k
  simp only [QPSobolev.fracDerivL2_coeff, QPSobolev.chiDerivOp_coeff, QPSobolev.chiTrunc_coeff]
  split_ifs <;> ring

lemma chiTrunc_fracDerivL2_chiTrunc {N : ℕ} {s : ℝ} (hs : 0 ≤ s) (α : Fin N → ℝ)
    (n : ℝ) (u : QPSobolev N s) :
    QPSobolev.chiTrunc α n (QPSobolev.fracDerivL2 hs (QPSobolev.chiTrunc α n u)) =
      QPSobolev.fracDerivL2 hs (QPSobolev.chiTrunc α n u) := by
  rw [QPSobolev.fracDerivL2_chiTrunc, QPSobolev.chiTrunc_idempotent]

/-- Static homogeneous $H^s_{qp}$ energy inner-product bound for `regBOVectorField`:
$\langle D^s_x u, D^s_x F_n(u) \rangle_{L^2_{qp}} \le
C \|D^s_x u\|_{L^2_{qp}} (\|D^s_x u\|_{L^2_{qp}} + \|u\|_{L^2_{qp}})^2$
uniformly in $n \in \mathbb{R}$. -/
theorem inner_fracDerivL2_regBOVectorField_le {s : ℝ} (hs : (N : ℝ) / 2 + 1 < s)
    (α : Fin N → ℝ) (n : ℝ) (u : QPSobolev N s) :
    ⟪QPSobolev.fracDerivL2
        (QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs)) u,
      QPSobolev.fracDerivL2
        (QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs))
        (regBOVectorField (lt_trans (lt_add_one _) hs) α n u)⟫_ℝ ≤
      riccatiConst N s α *
        ‖QPSobolev.fracDerivL2
            (QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs)) u‖ *
        (‖QPSobolev.fracDerivL2
            (QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs)) u‖ +
          ‖QPSobolev.toL2
            (QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs)) u‖) ^ 2 := by
  let hs_alg : (N : ℝ) / 2 < s := lt_trans (lt_add_one _) hs
  let hs₁ : (N : ℝ) / 2 < s - 1 := lt_sub_iff_add_lt.mpr hs
  let hs_nn : 0 ≤ s := QPSobolev.nonneg_of_div_two_lt hs_alg
  have hs_gt1 : 1 < s := by linarith [div_nonneg (Nat.cast_nonneg N) (by norm_num : (0 : ℝ) ≤ 2)]
  let Du := QPSobolev.fracDerivL2 hs_nn u
  let v := QPSobolev.chiTrunc α n u
  let Dv := QPSobolev.fracDerivL2 hs_nn v
  have hlin : ⟪Du, QPSobolev.fracDerivL2 hs_nn (QPSobolev.chiHilbertDeriv2Op α n u)⟫_ℝ = 0 := by
    rw [QPSobolev.fracDerivL2_chiHilbertDeriv2Op, real_inner_comm,
      QPSobolev.inner_chiHilbertDeriv2Op_self]
  have hsplit_eq : QPSobolev.fracDerivL2 hs_nn
        (QPSobolev.algebraMul hs_alg v (QPSobolev.chiDerivOp α n u)) =
      QPSobolev.fracLeibnizComm_sub_one hs v (QPSobolev.derivOp α v) +
        QPSobolev.l1L2Mul hs₁ (QPSobolev.castLE (sub_le_self s zero_le_one) v)
          (QPSobolev.chiDerivOp α n Dv) := by
    have hcomm := QPSobolev.fracLeibnizComm_eq hs_gt1 hs₁ hs_alg
      (QPSobolev.castLE (by rw [sub_add_cancel, max_self]) v)
      (QPSobolev.castLE (by rw [max_self]) (QPSobolev.derivOp α v))
      (QPSobolev.chiDerivOp α n u)
      (fun k ↦ by
        simp only [QPSobolev.chiDerivOp_coeff, QPSobolev.castLE_coeff,
          QPSobolev.derivOp_coeff, v, QPSobolev.chiTrunc_coeff]
        split_ifs <;> ring)
    have hLHS : QPSobolev.fracLeibnizComm hs_gt1 hs₁
          (QPSobolev.castLE (by rw [sub_add_cancel, max_self]) v)
          (QPSobolev.castLE (by rw [max_self]) (QPSobolev.derivOp α v)) =
        QPSobolev.fracLeibnizComm_sub_one hs v (QPSobolev.derivOp α v) := by
      ext k; simp [QPSobolev.fracLeibnizComm_sub_one_coeff, QPSobolev.fracLeibnizComm_coeff]
    have hM1 : QPSobolev.algebraMul hs_alg
          (QPSobolev.castLE (le_max_left s (s - 1 + 1))
            (QPSobolev.castLE (by rw [sub_add_cancel, max_self]) v))
          (QPSobolev.chiDerivOp α n u) =
        QPSobolev.algebraMul hs_alg v (QPSobolev.chiDerivOp α n u) := by
      ext k; simp [QPSobolev.algebraMul_coeff]
    have hM2 : QPSobolev.l1L2Mul hs₁
          (QPSobolev.castLE (le_trans (le_add_of_nonneg_right zero_le_one)
            (le_max_right s (s - 1 + 1)))
            (QPSobolev.castLE (by rw [sub_add_cancel, max_self]) v))
          (QPSobolev.fracDerivL2 hs_nn (QPSobolev.chiDerivOp α n u)) =
        QPSobolev.l1L2Mul hs₁ (QPSobolev.castLE (sub_le_self s zero_le_one) v)
          (QPSobolev.chiDerivOp α n Dv) := by
      have hd : QPSobolev.fracDerivL2 hs_nn (QPSobolev.chiDerivOp α n u) =
          QPSobolev.chiDerivOp α n Dv := fracDerivL2_chiDerivOp hs_nn α n u
      rw [hd]
      ext k; simp [QPSobolev.l1L2Mul_coeff]
    rw [hLHS, hM1, hM2] at hcomm
    exact eq_add_of_sub_eq hcomm.symm
  have hnonlin_inner : ⟪Du, QPSobolev.fracDerivL2 hs_nn (regBONonlinear hs_alg α n u)⟫_ℝ =
      ⟪Dv, QPSobolev.fracLeibnizComm_sub_one hs v (QPSobolev.derivOp α v)⟫_ℝ +
        ⟪Dv, QPSobolev.l1L2Mul hs₁ (QPSobolev.castLE (sub_le_self s zero_le_one) v)
          (QPSobolev.chiDerivOp α n Dv)⟫_ℝ := by
    rw [regBONonlinear_def, QPSobolev.fracDerivL2_chiTrunc, real_inner_comm,
      QPSobolev.inner_chiTrunc_left, real_inner_comm]
    have hDu_chi : QPSobolev.chiTrunc α n Du = Dv := by
      ext k; simp [Du, Dv, v]
    rw [hDu_chi]
    change ⟪Dv, QPSobolev.fracDerivL2 hs_nn
      (QPSobolev.algebraMul hs_alg v (QPSobolev.chiDerivOp α n u))⟫_ℝ = _
    rw [hsplit_eq, inner_add_right]
  have hDv_le_Du : ‖Dv‖ ≤ ‖Du‖ := by
    rw [show Dv = QPSobolev.chiTrunc α n Du from by ext k; simp [Du, Dv, v]]
    exact QPSobolev.norm_chiTrunc_le α n Du
  let A : ℝ := ‖Du‖ + ‖QPSobolev.toL2 hs_nn u‖
  have hA_nn : 0 ≤ A := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hv_le_A : ‖v‖ ≤ (2 : ℝ) ^ (s / 2) * A := by
    calc ‖v‖ ≤ ‖u‖ := QPSobolev.norm_chiTrunc_le α n u
      _ ≤ (2 : ℝ) ^ (s / 2) * (‖QPSobolev.toL2 hs_nn u‖ + ‖Du‖) :=
          QPSobolev.norm_le_toL2_add_fracDerivL2 hs_nn u
      _ = (2 : ℝ) ^ (s / 2) * A := by simp only [A, add_comm]
  have hI : ⟪Dv, QPSobolev.fracLeibnizComm_sub_one hs v (QPSobolev.derivOp α v)⟫_ℝ ≤
      2 * fracLeibnizConst N s (s - 1) * freqNorm α * (2 : ℝ) ^ s * ‖Du‖ * A ^ 2 := by
    have hcs :=
      real_inner_le_norm Dv (QPSobolev.fracLeibnizComm_sub_one hs v (QPSobolev.derivOp α v))
    have hcomm := QPSobolev.norm_fracLeibnizComm_sub_one_le hs v (QPSobolev.derivOp α v)
    have hdv := QPSobolev.norm_derivOp_le α v
    have h2s : ((2 : ℝ) ^ (s / 2)) ^ 2 = (2 : ℝ) ^ s := by
      rw [← Real.rpow_two, ← Real.rpow_mul zero_le_two]; ring_nf
    have hvsq : ‖v‖ * ‖v‖ ≤ (2 : ℝ) ^ s * A ^ 2 := by
      calc ‖v‖ * ‖v‖ = ‖v‖ ^ 2 := (sq _).symm
        _ ≤ ((2 : ℝ) ^ (s / 2) * A) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv_le_A 2
        _ = (2 : ℝ) ^ s * A ^ 2 := by rw [mul_pow, h2s]
    calc ⟪Dv, QPSobolev.fracLeibnizComm_sub_one hs v (QPSobolev.derivOp α v)⟫_ℝ
        ≤ ‖Dv‖ * ‖QPSobolev.fracLeibnizComm_sub_one hs v (QPSobolev.derivOp α v)‖ := hcs
      _ ≤ ‖Du‖ * (2 * fracLeibnizConst N s (s - 1) * ‖v‖ * (freqNorm α * ‖v‖)) :=
          mul_le_mul hDv_le_Du
            (hcomm.trans (mul_le_mul_of_nonneg_left hdv
              (mul_nonneg (mul_nonneg (by norm_num) (fracLeibnizConst_nonneg N s (s - 1)))
                (norm_nonneg v))))
            (norm_nonneg _) (norm_nonneg _)
      _ = 2 * fracLeibnizConst N s (s - 1) * freqNorm α * ‖Du‖ * (‖v‖ * ‖v‖) := by ring
      _ ≤ 2 * fracLeibnizConst N s (s - 1) * freqNorm α * ‖Du‖ * ((2 : ℝ) ^ s * A ^ 2) :=
          mul_le_mul_of_nonneg_left hvsq
            (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (fracLeibnizConst_nonneg N s (s - 1)))
              (freqNorm_nonneg α)) (norm_nonneg Du))
      _ = 2 * fracLeibnizConst N s (s - 1) * freqNorm α * (2 : ℝ) ^ s * ‖Du‖ * A ^ 2 := by ring
  have hII : ⟪Dv, QPSobolev.l1L2Mul hs₁ (QPSobolev.castLE (sub_le_self s zero_le_one) v)
        (QPSobolev.chiDerivOp α n Dv)⟫_ℝ ≤
      (1 / 2 : ℝ) * sobolevConst N (s - 1) * freqNorm α * (2 : ℝ) ^ (s / 2) * ‖Du‖ * A ^ 2 := by
    let v' : QPSobolev N (s - 1 + 1) := QPSobolev.castLE (by rw [sub_add_cancel]) v
    have hibp := QPSobolev.inner_l1L2Mul_chiDerivOp_eq hs₁ α n v'
      (chiTrunc_fracDerivL2_chiTrunc hs_nn α n u)
    have hcast_eq : QPSobolev.castLE (by linarith : s - 1 ≤ s - 1 + 1) v' =
        QPSobolev.castLE (sub_le_self s zero_le_one) v := by
      ext k; simp [v']
    have hmul_eq : QPSobolev.l1L2Mul (by linarith : (N : ℝ) / 2 < s - 1 + 1 - 1)
          (QPSobolev.derivOp α v') Dv =
        QPSobolev.l1L2Mul hs₁ (QPSobolev.derivOp α v) Dv := by
      ext k; simp [v']
    rw [hcast_eq, hmul_eq, real_inner_comm] at hibp
    rw [hibp]
    have habs : -(1 / 2 : ℝ) * ⟪QPSobolev.l1L2Mul hs₁ (QPSobolev.derivOp α v) Dv, Dv⟫_ℝ ≤
        (1 / 2 : ℝ) * sobolevConst N (s - 1) * (freqNorm α * ‖v‖) * ‖Dv‖ ^ 2 := by
      have h1 : -(1 / 2 : ℝ) * ⟪QPSobolev.l1L2Mul hs₁ (QPSobolev.derivOp α v) Dv, Dv⟫_ℝ ≤
          (1 / 2 : ℝ) * |⟪QPSobolev.l1L2Mul hs₁ (QPSobolev.derivOp α v) Dv, Dv⟫_ℝ| := by
        simpa [abs_mul, abs_neg] using
          le_abs_self (-(1 / 2 : ℝ) * ⟪QPSobolev.l1L2Mul hs₁ (QPSobolev.derivOp α v) Dv, Dv⟫_ℝ)
      have hcs := abs_real_inner_le_norm (QPSobolev.l1L2Mul hs₁ (QPSobolev.derivOp α v) Dv) Dv
      have hmul := QPSobolev.norm_l1L2Mul_le hs₁ (QPSobolev.derivOp α v) Dv
      have hdv := QPSobolev.norm_derivOp_le α v
      have h2 : ‖QPSobolev.l1L2Mul hs₁ (QPSobolev.derivOp α v) Dv‖ * ‖Dv‖ ≤
          sobolevConst N (s - 1) * (freqNorm α * ‖v‖) * ‖Dv‖ ^ 2 := by
        calc ‖QPSobolev.l1L2Mul hs₁ (QPSobolev.derivOp α v) Dv‖ * ‖Dv‖
            ≤ (sobolevConst N (s - 1) * (freqNorm α * ‖v‖) * ‖Dv‖) * ‖Dv‖ :=
              mul_le_mul_of_nonneg_right
                (hmul.trans (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hdv (sobolevConst_nonneg N (s - 1))) (norm_nonneg _)))
                (norm_nonneg _)
          _ = sobolevConst N (s - 1) * (freqNorm α * ‖v‖) * ‖Dv‖ ^ 2 := by ring
      refine h1.trans ((mul_le_mul_of_nonneg_left (hcs.trans h2) (by norm_num)).trans_eq ?_)
      ring
    have hDv_le_A : ‖Dv‖ ≤ A := hDv_le_Du.trans (le_add_of_nonneg_right (norm_nonneg _))
    have hDv_sq : ‖v‖ * ‖Dv‖ ^ 2 ≤ ((2 : ℝ) ^ (s / 2) * A) * (‖Du‖ * A) := by
      have h2 : ‖Dv‖ ^ 2 ≤ ‖Du‖ * A := by
        rw [sq]
        exact mul_le_mul hDv_le_Du hDv_le_A (norm_nonneg _) (norm_nonneg _)
      exact mul_le_mul hv_le_A h2 (sq_nonneg _) (mul_nonneg (Real.rpow_nonneg zero_le_two _) hA_nn)
    calc -(1 / 2 : ℝ) * ⟪QPSobolev.l1L2Mul hs₁ (QPSobolev.derivOp α v) Dv, Dv⟫_ℝ
        ≤ (1 / 2 : ℝ) * sobolevConst N (s - 1) * freqNorm α * (‖v‖ * ‖Dv‖ ^ 2) :=
          habs.trans_eq (by ring)
      _ ≤ (1 / 2 : ℝ) * sobolevConst N (s - 1) * freqNorm α *
            (((2 : ℝ) ^ (s / 2) * A) * (‖Du‖ * A)) :=
          mul_le_mul_of_nonneg_left hDv_sq
            (mul_nonneg (mul_nonneg (by norm_num) (sobolevConst_nonneg N (s - 1)))
              (freqNorm_nonneg α))
      _ = (1 / 2 : ℝ) * sobolevConst N (s - 1) * freqNorm α * (2 : ℝ) ^ (s / 2) *
            ‖Du‖ * A ^ 2 := by ring
  rw [regBOVectorField_def, map_add, inner_add_right, hnonlin_inner, hlin, add_zero]
  have h1_nn : 0 ≤ 1 * ‖Du‖ * A ^ 2 :=
    mul_nonneg (mul_nonneg zero_le_one (norm_nonneg _)) (sq_nonneg _)
  calc ⟪Dv, QPSobolev.fracLeibnizComm_sub_one hs v (QPSobolev.derivOp α v)⟫_ℝ +
        ⟪Dv, QPSobolev.l1L2Mul hs₁ (QPSobolev.castLE (sub_le_self s zero_le_one) v)
          (QPSobolev.chiDerivOp α n Dv)⟫_ℝ
      ≤ 2 * fracLeibnizConst N s (s - 1) * freqNorm α * (2 : ℝ) ^ s * ‖Du‖ * A ^ 2 +
          (1 / 2 : ℝ) * sobolevConst N (s - 1) * freqNorm α * (2 : ℝ) ^ (s / 2) *
            ‖Du‖ * A ^ 2 +
          1 * ‖Du‖ * A ^ 2 := by linarith [hI, hII, h1_nn]
    _ = riccatiConst N s α * ‖Du‖ * A ^ 2 := by rw [riccatiConst_def]; ring

/-- Uniform Riccati a priori bound on $\|D^s_x u_n(t)\|_{L^2_{qp}}$, valid
for all initial data $u_0 \in H^s_{qp}$ (including $u_0 = 0$) whenever $C A T < 1$, where
$A = \|D^s_x u_0\|_{L^2_{qp}} + \|u_0\|_{L^2_{qp}}$ and $C = \mathrm{riccatiConst}(N, s, \alpha)$.
-/
theorem norm_fracDerivL2_isRegBOSolution_le_riccati_div {s : ℝ} (hs : (N : ℝ) / 2 + 1 < s)
    (α : Fin N → ℝ) (n : ℝ) {u₀ : QPSobolev N s} {T : ℝ} {u : ℝ → QPSobolev N s}
    (hu : IsRegBOSolution (lt_trans (lt_add_one _) hs) α n u₀ T u)
    (hT : riccatiConst N s α *
      (‖QPSobolev.fracDerivL2 (QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs)) u₀‖ +
        ‖QPSobolev.toL2 (QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs)) u₀‖) *
      T < 1) :
    ∀ t ∈ Icc 0 T,
      ‖QPSobolev.fracDerivL2
          (QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs)) (u t)‖ ≤
        (‖QPSobolev.fracDerivL2
            (QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs)) u₀‖ +
          ‖QPSobolev.toL2
            (QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs)) u₀‖) /
        (1 - riccatiConst N s α *
          (‖QPSobolev.fracDerivL2
              (QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs)) u₀‖ +
            ‖QPSobolev.toL2
              (QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs)) u₀‖) * t) := by
  intro t ht
  let hs_alg : (N : ℝ) / 2 < s := lt_trans (lt_add_one _) hs
  let hs_nn : 0 ≤ s := QPSobolev.nonneg_of_div_two_lt hs_alg
  let D := QPSobolev.fracDerivL2 (N := N) hs_nn
  let L := QPSobolev.toL2 (N := N) hs_nn
  let C : ℝ := riccatiConst N s α
  let A : ℝ := ‖D u₀‖ + ‖L u₀‖
  have hC : 0 < C := riccatiConst_pos N s α
  have h_eta_bound : ∀ η : ℝ, 0 < η → C * (A + η) * T < 1 →
      ‖D (u t)‖ ≤ (A + η) / (1 - C * (A + η) * t) := by
    intro η hη hTη
    let z : ℝ → ℝ := fun τ ↦ Real.sqrt (‖D (u τ)‖ ^ 2 + η ^ 2)
    let y : ℝ → ℝ := fun τ ↦ z τ + ‖L u₀‖
    let y' : ℝ → ℝ := fun τ ↦ ⟪D (u τ), D (regBOVectorField hs_alg α n (u τ))⟫_ℝ / z τ
    have hz_pos : ∀ τ, 0 < z τ := fun τ ↦ Real.sqrt_pos.mpr (by positivity)
    have hy_pos : ∀ τ ∈ Icc 0 T, 0 < y τ := fun τ _ ↦
      add_pos_of_pos_of_nonneg (hz_pos τ) (norm_nonneg _)
    have hz_ge : ∀ τ, ‖D (u τ)‖ ≤ z τ := fun τ ↦ by
      rw [← Real.sqrt_sq (norm_nonneg (D (u τ)))]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg η])
    have hy0 : y 0 ≤ A + η := by
      dsimp only [y, z]
      rw [hu.init]
      have hsq : ‖D u₀‖ ^ 2 + η ^ 2 ≤ (‖D u₀‖ + η) ^ 2 := by nlinarith [norm_nonneg (D u₀), hη]
      have hsqrt : Real.sqrt (‖D u₀‖ ^ 2 + η ^ 2) ≤ ‖D u₀‖ + η :=
        (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
      dsimp only [A]; linarith
    have hy_deriv : ∀ τ ∈ Icc 0 T, HasDerivWithinAt y (y' τ) (Icc 0 T) τ := by
      intro τ hτ
      have hDu : HasDerivWithinAt (fun r ↦ D (u r))
          (D (regBOVectorField hs_alg α n (u τ))) (Icc 0 T) τ :=
        D.hasFDerivAt.comp_hasDerivWithinAt τ (hu.hasDerivWithinAt hτ)
      have hsq : HasDerivWithinAt (fun r ↦ ‖D (u r)‖ ^ 2 + η ^ 2)
          (2 * ⟪D (u τ), D (regBOVectorField hs_alg α n (u τ))⟫_ℝ) (Icc 0 T) τ :=
        hDu.norm_sq.add_const (η ^ 2)
      have hz_d : HasDerivWithinAt z
          (1 / (2 * Real.sqrt (‖D (u τ)‖ ^ 2 + η ^ 2)) *
            (2 * ⟪D (u τ), D (regBOVectorField hs_alg α n (u τ))⟫_ℝ)) (Icc 0 T) τ :=
        (Real.hasDerivAt_sqrt (by positivity : ‖D (u τ)‖ ^ 2 + η ^ 2 ≠ 0)).comp_hasDerivWithinAt
          τ hsq
      have hy_d := (hz_d.add_const (‖L u₀‖)).congr_deriv (by
        change 1 / (2 * z τ) * (2 * ⟪D (u τ), D (regBOVectorField hs_alg α n (u τ))⟫_ℝ) =
          y' τ
        dsimp only [y']
        field_simp [(hz_pos τ).ne'])
      exact hy_d
    have hy_bound : ∀ τ ∈ Icc 0 T, y' τ ≤ C * y τ ^ 2 := by
      intro τ hτ
      have hL_eq : ‖L (u τ)‖ = ‖L u₀‖ := norm_toL2_isRegBOSolution_eq hs_alg α n hu τ hτ
      have h_in := inner_fracDerivL2_regBOVectorField_le hs α n (u τ)
      change ⟪D (u τ), D (regBOVectorField hs_alg α n (u τ))⟫_ℝ ≤
        C * ‖D (u τ)‖ * (‖D (u τ)‖ + ‖L (u τ)‖) ^ 2 at h_in
      rw [hL_eq] at h_in
      have hy_ge_sum : ‖D (u τ)‖ + ‖L u₀‖ ≤ y τ := add_le_add (hz_ge τ) le_rfl
      have h_in2 : ⟪D (u τ), D (regBOVectorField hs_alg α n (u τ))⟫_ℝ ≤ C * z τ * y τ ^ 2 := by
        refine h_in.trans ?_
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hz_ge τ) hC.le)
          (pow_le_pow_left₀ (add_nonneg (norm_nonneg _) (norm_nonneg _)) hy_ge_sum 2)
          (sq_nonneg _) (mul_nonneg hC.le (hz_pos τ).le)
      dsimp only [y']
      rw [div_le_iff₀ (hz_pos τ)]
      linarith
    have hcomp := le_div_one_sub_of_deriv_le_sq hC.le
      (by positivity [add_nonneg (norm_nonneg (D u₀)) (norm_nonneg (L u₀))])
      hy_pos hy0 hy_deriv hy_bound hTη t ht
    exact (hz_ge t).trans ((le_add_of_nonneg_right (norm_nonneg (L u₀))).trans hcomp)
  have h_num_ten : Tendsto (fun η : ℝ ↦ A + η) (𝓝[>] 0) (𝓝 A) := by
    have hcont : Continuous (fun η : ℝ ↦ A + η) := continuous_const.add continuous_id
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have h_den_ten : Tendsto (fun η : ℝ ↦ 1 - C * (A + η) * t) (𝓝[>] 0) (𝓝 (1 - C * A * t)) := by
    have hcont : Continuous (fun η : ℝ ↦ 1 - C * (A + η) * t) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hCAt : C * A * t < 1 := by
    have hA_nn : 0 ≤ A := add_nonneg (norm_nonneg _) (norm_nonneg _)
    calc C * A * t ≤ C * A * T := mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hC.le hA_nn)
      _ < 1 := hT
  have hden_pos : 0 < 1 - C * A * t := sub_pos.mpr hCAt
  have h_rhs_ten : Tendsto (fun η : ℝ ↦ (A + η) / (1 - C * (A + η) * t)) (𝓝[>] 0)
      (𝓝 (A / (1 - C * A * t))) :=
    h_num_ten.div h_den_ten hden_pos.ne'
  have hev : ∀ᶠ η in 𝓝[>] (0 : ℝ), ‖D (u t)‖ ≤ (A + η) / (1 - C * (A + η) * t) := by
    have hsmall : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η ∧ C * (A + η) * T < 1 := by
      have hpos : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η := eventually_mem_nhdsWithin
      have hlt : ∀ᶠ η in 𝓝[>] (0 : ℝ), C * (A + η) * T < 1 := by
        have hcont : Continuous (fun η : ℝ ↦ C * (A + η) * T) := by fun_prop
        have h0 : C * (A + 0) * T < 1 := by simpa using hT
        exact (hcont.tendsto 0 |>.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds h0)
      exact hpos.and hlt
    filter_upwards [hsmall] with η ⟨hη, hTη⟩ using h_eta_bound η hη hTη
  change ‖D (u t)‖ ≤ A / (1 - C * A * t)
  exact le_of_tendsto_of_tendsto tendsto_const_nhds h_rhs_ten hev

/-- Proposition `\label{UB-prop}` (`L763–770`): for $s > N / 2 + 1$ and nonzero initial datum
$u_0 \neq 0$, every regularized solution $u_n$ satisfies the $n$-independent bound
$\|D^s_x u_n(t)\|_{L^2_{qp}} \le ((\|D^s_x u_0\|_{L^2_{qp}} + \|u_0\|_{L^2_{qp}})^{-1} - C t)^{-1}$
for $t \in [0, T]$ with $t < C^{-1} (\|D^s_x u_0\|_{L^2_{qp}} + \|u_0\|_{L^2_{qp}})^{-1}$. -/
theorem norm_fracDerivL2_isRegBOSolution_le_riccati {s : ℝ} (hs : (N : ℝ) / 2 + 1 < s)
    (α : Fin N → ℝ) (n : ℝ) {u₀ : QPSobolev N s} (hu₀ : u₀ ≠ 0) {T : ℝ}
    {u : ℝ → QPSobolev N s}
    (hu : IsRegBOSolution (lt_trans (lt_add_one _) hs) α n u₀ T u)
    (hT : T < (riccatiConst N s α)⁻¹ *
      (‖QPSobolev.fracDerivL2 (QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs)) u₀‖ +
        ‖QPSobolev.toL2 (QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs)) u₀‖)⁻¹) :
    ∀ t ∈ Icc 0 T,
      ‖QPSobolev.fracDerivL2
          (QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs)) (u t)‖ ≤
        ((‖QPSobolev.fracDerivL2
            (QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs)) u₀‖ +
          ‖QPSobolev.toL2
            (QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs)) u₀‖)⁻¹ -
          riccatiConst N s α * t)⁻¹ := by
  let hs_alg : (N : ℝ) / 2 < s := lt_trans (lt_add_one _) hs
  let hs_nn : 0 ≤ s := QPSobolev.nonneg_of_div_two_lt hs_alg
  let A : ℝ := ‖QPSobolev.fracDerivL2 hs_nn u₀‖ + ‖QPSobolev.toL2 hs_nn u₀‖
  have hL0_pos : 0 < ‖QPSobolev.toL2 hs_nn u₀‖ := by
    refine norm_pos_iff.mpr fun h ↦ hu₀ ?_
    ext k
    simpa [QPSobolev.toL2_coeff] using congrArg (fun w : QPSobolev N 0 ↦ w.coeff k) h
  have hA_pos : 0 < A := add_pos_of_nonneg_of_pos (norm_nonneg _) hL0_pos
  have hC_pos : 0 < riccatiConst N s α := riccatiConst_pos N s α
  have hCAT : riccatiConst N s α * A * T < 1 := by
    have hmul := mul_lt_mul_of_pos_left hT (mul_pos hC_pos hA_pos)
    have hid : riccatiConst N s α * A * ((riccatiConst N s α)⁻¹ * A⁻¹) = 1 := by
      field_simp [hC_pos.ne', hA_pos.ne']
    linarith [hmul, hid]
  intro t ht
  have hdiv := norm_fracDerivL2_isRegBOSolution_le_riccati_div hs α n hu hCAT t ht
  have heq : A / (1 - riccatiConst N s α * A * t) = (A⁻¹ - riccatiConst N s α * t)⁻¹ := by
    field_simp [hA_pos.ne']
  exact hdiv.trans_eq heq

/-- Uniform $H^s_{qp}$ bound (`\eqref{UB-prop-est2}`): any regularized solution $u_n$ on $[0, T]$
satisfies the $n$-independent $H^s_{qp}$ bound in terms of $\|u_0\|_{H^s_{qp}}$ and the Riccati
majorant. -/
theorem norm_isRegBOSolution_le_riccati {s : ℝ} (hs : (N : ℝ) / 2 + 1 < s)
    (α : Fin N → ℝ) (n : ℝ) {u₀ : QPSobolev N s} {T : ℝ} {u : ℝ → QPSobolev N s}
    (hu : IsRegBOSolution (lt_trans (lt_add_one _) hs) α n u₀ T u)
    (hT : riccatiConst N s α *
      (‖QPSobolev.fracDerivL2 (QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs)) u₀‖ +
        ‖QPSobolev.toL2 (QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs)) u₀‖) *
      T < 1) :
    ∀ t ∈ Icc 0 T,
      ‖u t‖ ≤ (2 : ℝ) ^ (s / 2) * (‖u₀‖ +
        (‖QPSobolev.fracDerivL2
            (QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs)) u₀‖ +
          ‖QPSobolev.toL2
            (QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs)) u₀‖) /
        (1 - riccatiConst N s α *
          (‖QPSobolev.fracDerivL2
              (QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs)) u₀‖ +
            ‖QPSobolev.toL2
              (QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs)) u₀‖) * t)) := by
  intro t ht
  let hs_alg : (N : ℝ) / 2 < s := lt_trans (lt_add_one _) hs
  let hs_nn : 0 ≤ s := QPSobolev.nonneg_of_div_two_lt hs_alg
  have h1 := QPSobolev.norm_le_toL2_add_fracDerivL2 hs_nn (u t)
  have hL2 := norm_toL2_isRegBOSolution_eq hs_alg α n hu t ht
  have hDs := norm_fracDerivL2_isRegBOSolution_le_riccati_div hs α n hu hT t ht
  have hL2_u0 : ‖QPSobolev.toL2 hs_nn u₀‖ ≤ ‖u₀‖ := QPSobolev.norm_toL2_le hs_nn u₀
  have hsum : ‖QPSobolev.toL2 hs_nn (u t)‖ + ‖QPSobolev.fracDerivL2 hs_nn (u t)‖ ≤
      ‖u₀‖ + (‖QPSobolev.fracDerivL2 hs_nn u₀‖ + ‖QPSobolev.toL2 hs_nn u₀‖) /
        (1 - riccatiConst N s α *
          (‖QPSobolev.fracDerivL2 hs_nn u₀‖ + ‖QPSobolev.toL2 hs_nn u₀‖) * t) := by
    linarith
  exact h1.trans (mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg zero_le_two _))

/-- Uniform existence time $T(N, s, \alpha, R) = (8 \, C_{\mathrm{Ric}} \max(R, 1))^{-1} > 0$
independent of the cutoff $n \in \mathbb{R}$. -/
def uniformExistTime (N : ℕ) (s : ℝ) (α : Fin N → ℝ) (R : ℝ) : ℝ :=
  1 / (8 * riccatiConst N s α * max R 1)

lemma uniformExistTime_def (N : ℕ) (s : ℝ) (α : Fin N → ℝ) (R : ℝ) :
    uniformExistTime N s α R = 1 / (8 * riccatiConst N s α * max R 1) := by rfl

lemma uniformExistTime_pos (N : ℕ) (s : ℝ) (α : Fin N → ℝ) (R : ℝ) :
    0 < uniformExistTime N s α R := by
  rw [uniformExistTime_def]
  have hC : 0 < riccatiConst N s α := riccatiConst_pos N s α
  have hR : 0 < max R 1 := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  positivity

/-- Uniform $H^s_{qp}$ bound prefactor $5 \cdot 2^{s/2}$ on `[0, uniformExistTime N s α R]`. -/
def uniformHsBound (s : ℝ) : ℝ := 5 * (2 : ℝ) ^ (s / 2)

lemma uniformHsBound_def (s : ℝ) : uniformHsBound s = 5 * (2 : ℝ) ^ (s / 2) := by rfl

lemma uniformHsBound_pos (s : ℝ) : 0 < uniformHsBound s := by
  rw [uniformHsBound_def]; positivity

private lemma isRegBOSolution_norm_bound_on_uniformExistTime {s : ℝ} (hs : (N : ℝ) / 2 + 1 < s)
    (α : Fin N → ℝ) (n : ℝ) {u₀ : QPSobolev N s} {R T : ℝ} (hu₀ : ‖u₀‖ ≤ R)
    (hT_le : T ≤ uniformExistTime N s α R) {u : ℝ → QPSobolev N s}
    (hu : IsRegBOSolution (lt_trans (lt_add_one _) hs) α n u₀ T u) :
    ∀ t ∈ Icc 0 T, ‖u t‖ ≤ uniformHsBound s * ‖u₀‖ := by
  intro t ht
  let hs_alg : (N : ℝ) / 2 < s := lt_trans (lt_add_one _) hs
  let hs_nn : 0 ≤ s := QPSobolev.nonneg_of_div_two_lt hs_alg
  let D := QPSobolev.fracDerivL2 (N := N) hs_nn
  let L := QPSobolev.toL2 (N := N) hs_nn
  let C : ℝ := riccatiConst N s α
  let A : ℝ := ‖D u₀‖ + ‖L u₀‖
  have hC : 0 < C := riccatiConst_pos N s α
  have hA_le : A ≤ 2 * ‖u₀‖ := by
    dsimp [A, D, L]
    linarith [QPSobolev.norm_fracDerivL2_le hs_nn u₀, QPSobolev.norm_toL2_le hs_nn u₀]
  have hA_le_max : A ≤ 2 * max R 1 := hA_le.trans (by linarith [le_max_left R 1])
  have h_prod_eq : C * (2 * max R 1) * uniformExistTime N s α R = 1 / 4 := by
    rw [uniformExistTime_def]
    have hmax : max R 1 ≠ 0 := (lt_of_lt_of_le zero_lt_one (le_max_right R 1)).ne'
    have hCne : C ≠ 0 := hC.ne'
    calc C * (2 * max R 1) * (1 / (8 * C * max R 1))
        = (C * C⁻¹) * (max R 1 * (max R 1)⁻¹) * (1 / 4) := by ring
      _ = 1 * 1 * (1 / 4) := by rw [mul_inv_cancel₀ hCne, mul_inv_cancel₀ hmax]
      _ = 1 / 4 := by ring
  have hT_cond : C * A * T < 1 := by
    have h1 : C * A * T ≤ C * (2 * max R 1) * uniformExistTime N s α R :=
      mul_le_mul (mul_le_mul_of_nonneg_left hA_le_max hC.le) hT_le
        (ht.1.trans ht.2) (mul_nonneg hC.le (by positivity [le_max_right R 1]))
    linarith
  have hDs := norm_fracDerivL2_isRegBOSolution_le_riccati_div hs α n hu hT_cond t ht
  have hCAt_le : C * A * t ≤ 1 / 4 := by
    have h1 : C * A * t ≤ C * (2 * max R 1) * uniformExistTime N s α R :=
      mul_le_mul (mul_le_mul_of_nonneg_left hA_le_max hC.le) (ht.2.trans hT_le) ht.1
        (mul_nonneg hC.le (by positivity [le_max_right R 1]))
    linarith
  have hden_ge : (1 / 2 : ℝ) ≤ 1 - C * A * t := by linarith
  have hDs_le : ‖D (u t)‖ ≤ 4 * ‖u₀‖ := by
    have h1 : A / (1 - C * A * t) ≤ A / (1 / 2 : ℝ) :=
      div_le_div_of_nonneg_left (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by norm_num) hden_ge
    calc ‖D (u t)‖ ≤ A / (1 - C * A * t) := hDs
      _ ≤ A / (1 / 2 : ℝ) := h1
      _ = 2 * A := by ring
      _ ≤ 4 * ‖u₀‖ := by linarith
  have hL2 := norm_toL2_isRegBOSolution_eq hs_alg α n hu t ht
  have hL2_le : ‖L (u t)‖ ≤ ‖u₀‖ := by rw [hL2]; exact QPSobolev.norm_toL2_le hs_nn u₀
  calc ‖u t‖ ≤ (2 : ℝ) ^ (s / 2) * (‖L (u t)‖ + ‖D (u t)‖) :=
        QPSobolev.norm_le_toL2_add_fracDerivL2 hs_nn (u t)
    _ ≤ (2 : ℝ) ^ (s / 2) * (‖u₀‖ + 4 * ‖u₀‖) :=
        mul_le_mul_of_nonneg_left (add_le_add hL2_le hDs_le) (Real.rpow_nonneg zero_le_two _)
    _ = uniformHsBound s * ‖u₀‖ := by rw [uniformHsBound_def]; ring

private lemma hasDerivWithinAt_piecewise_union {B : Type*} [NormedAddCommGroup B]
    [NormedSpace ℝ B] {F : B → B} {u₁ u₂ : ℝ → B} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hu₁ : ∀ t ∈ Icc a b, HasDerivWithinAt u₁ (F (u₁ t)) (Icc a b) t)
    (hu₂ : ∀ t ∈ Icc b c, HasDerivWithinAt u₂ (F (u₂ t)) (Icc b c) t)
    (hglue : u₁ b = u₂ b) :
    let u := fun t ↦ if t ≤ b then u₁ t else u₂ t
    ∀ t ∈ Icc a c, HasDerivWithinAt u (F (u t)) (Icc a c) t := by
  intro u t ht
  rcases lt_trichotomy t b with hlt | hbt | hgt
  · have hu_eq : ∀ τ ∈ Ico a b, u τ = u₁ τ := fun τ hτ ↦ by simp [u, hτ.2.le]
    have hmem : Ico a b ∈ 𝓝[Icc a c] t := by
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      exact ⟨Iio b, isOpen_Iio.mem_nhds hlt, fun τ ⟨hτ1, hτ2⟩ ↦ ⟨hτ2.1, hτ1⟩⟩
    have hderiv := (hu₁ t ⟨ht.1, hlt.le⟩).mono (Ico_subset_Icc_self : Ico a b ⊆ Icc a b)
    have hcongr := hderiv.congr (fun τ hτ ↦ hu_eq τ hτ) (by simp [u, hlt.le])
    rw [show u₁ t = u t from by simp [u, hlt.le]] at hcongr
    exact hcongr.mono_of_mem_nhdsWithin hmem
  · subst hbt
    have hleft : HasDerivWithinAt u (F (u₁ t)) (Icc a t) t := by
      refine (hu₁ t ⟨hab, le_rfl⟩).congr (fun τ hτ ↦ ?_) (by simp [u])
      simp [u, hτ.2]
    have hright : HasDerivWithinAt u (F (u₂ t)) (Icc t c) t := by
      refine (hu₂ t ⟨le_rfl, hbc⟩).congr (fun τ hτ ↦ ?_) ?_
      · rcases eq_or_lt_of_le hτ.1 with rfl | hτ_lt
        · simp [u, hglue]
        · simp [u, not_le.mpr hτ_lt]
      · simp [u, hglue]
    rw [← hglue] at hright
    have hunion := hleft.union hright
    rw [Icc_union_Icc_eq_Icc hab hbc] at hunion
    simpa [u] using hunion
  · have hu_eq : ∀ τ ∈ Ioc b c, u τ = u₂ τ := fun τ hτ ↦ by simp [u, not_le.mpr hτ.1]
    have hmem : Ioc b c ∈ 𝓝[Icc a c] t := by
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      exact ⟨Ioi b, isOpen_Ioi.mem_nhds hgt, fun τ ⟨hτ1, hτ2⟩ ↦ ⟨hτ1, hτ2.2⟩⟩
    have hderiv := (hu₂ t ⟨hgt.le, ht.2⟩).mono (Ioc_subset_Icc_self : Ioc b c ⊆ Icc b c)
    have hcongr := hderiv.congr (fun τ hτ ↦ hu_eq τ hτ) (by simp [u, not_le.mpr hgt])
    rw [show u₂ t = u t from by simp [u, not_le.mpr hgt]] at hcongr
    exact hcongr.mono_of_mem_nhdsWithin hmem

/-- General continuation lemma for `regBOVectorField` on `[0, T]`: if every solution on `[0, T']`
(`T' ≤ T`) satisfies the uniform a priori norm bound `‖u t‖ ≤ M`, then a unique solution exists on
the full interval `[0, T]`. -/
theorem exists_isRegBOSolution_of_apriori_bound {s : ℝ} (hs : (N : ℝ) / 2 < s) (α : Fin N → ℝ)
    (n : ℝ) (u₀ : QPSobolev N s) {T M : ℝ} (hT : 0 ≤ T) (_hM : 0 ≤ M)
    (hapriori : ∀ (T' : ℝ) (u : ℝ → QPSobolev N s), 0 ≤ T' → T' ≤ T →
      IsRegBOSolution hs α n u₀ T' u → ∀ t ∈ Icc 0 T', ‖u t‖ ≤ M) :
    ∃ u : ℝ → QPSobolev N s, IsRegBOSolution hs α n u₀ T u := by
  let L_val : ℝ := algebraConst N s * max n 0 * (M + 1) ^ 2 + max n 0 ^ 2 * (M + 1) + 1
  have hL_pos : 0 < L_val := by positivity [algebraConst_nonneg N s, le_max_right n 0]
  let L : ℝ≥0 := ⟨L_val, hL_pos.le⟩
  let K : ℝ≥0 := ⟨algebraConst N s * max n 0 * (2 * (M + 1)) + max n 0 ^ 2,
    by positivity [algebraConst_nonneg N s, le_max_right n 0]⟩
  let δ : ℝ := 1 / L_val
  have hδ : 0 < δ := one_div_pos.mpr hL_pos
  have hstep : ∀ (t₁ : ℝ) (w : QPSobolev N s), ‖w‖ ≤ M →
      ∃ v : ℝ → QPSobolev N s, v t₁ = w ∧
        ∀ t ∈ Icc t₁ (t₁ + δ),
          HasDerivWithinAt v (regBOVectorField hs α n (v t)) (Icc t₁ (t₁ + δ)) t := by
    intro t₁ w hw
    have hnorm_ball : ∀ x ∈ closedBall w 1, ‖regBOVectorField hs α n x‖ ≤ (L : ℝ) := by
      intro x hx
      rw [mem_closedBall, dist_eq_norm] at hx
      have hx_norm : ‖x‖ ≤ M + 1 := by
        calc ‖x‖ = ‖w + (x - w)‖ := by abel_nf
          _ ≤ ‖w‖ + ‖x - w‖ := norm_add_le _ _
          _ ≤ M + 1 := add_le_add hw hx
      have hbd := norm_regBOVectorField_le hs α n x
      have hsq : ‖x‖ ^ 2 ≤ (M + 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx_norm 2
      have hc : 0 ≤ algebraConst N s * max n 0 :=
        mul_nonneg (algebraConst_nonneg N s) (le_max_right n 0)
      change ‖regBOVectorField hs α n x‖ ≤ L_val
      dsimp only [L_val]
      nlinarith [mul_le_mul_of_nonneg_left hsq hc,
        mul_le_mul_of_nonneg_left hx_norm (sq_nonneg (max n 0))]
    have hLip_ball : LipschitzOnWith K (regBOVectorField hs α n) (closedBall w 1) := by
      have hLip0 := lipschitzOnWith_regBOVectorField_closedBall hs α n w zero_le_one
      refine hLip0.weaken ?_
      change algebraConst N s * max n 0 * (2 * (‖w‖ + 1)) + max n 0 ^ 2 ≤
        algebraConst N s * max n 0 * (2 * (M + 1)) + max n 0 ^ 2
      have hc : 0 ≤ algebraConst N s * max n 0 :=
        mul_nonneg (algebraConst_nonneg N s) (le_max_right n 0)
      nlinarith [mul_le_mul_of_nonneg_left (show 2 * (‖w‖ + 1) ≤ 2 * (M + 1) by linarith) hc]
    have hmul : L * max (t₁ + δ - t₁) (t₁ - t₁) ≤ (1 : ℝ≥0) - 0 := by
      change L_val * max (t₁ + δ - t₁) (t₁ - t₁) ≤ 1 - 0
      rw [add_sub_cancel_left, sub_self, max_eq_left hδ.le, sub_zero]
      dsimp only [δ]
      rw [mul_one_div_cancel hL_pos.ne']
    have hPL : IsPicardLindelof (fun _ ↦ regBOVectorField hs α n) (tmin := t₁) (tmax := t₁ + δ)
        ⟨t₁, ⟨le_rfl, le_add_of_nonneg_right hδ.le⟩⟩ w 1 0 L K :=
      IsPicardLindelof.of_time_independent hnorm_ball hLip_ball hmul
    exact hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hind : ∀ k : ℕ, ∃ u : ℝ → QPSobolev N s, IsRegBOSolution hs α n u₀ (min T (k * δ)) u := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun _ ↦ u₀, IsRegBOSolution.mk rfl fun t ht ↦ ?_⟩
      simp only [Nat.cast_zero, zero_mul, min_eq_right hT] at ht ⊢
      have ht0 : t = 0 := le_antisymm ht.2 ht.1
      subst ht0
      rw [Icc_self, hasDerivWithinAt_iff_tendsto]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x' hx'
      simp [Set.mem_singleton_iff.mp hx']
    | succ k ih =>
      obtain ⟨u₁, hu₁⟩ := ih
      let t₁ : ℝ := k * δ
      by_cases hk : T ≤ t₁
      · have hmin : min T (((k + 1 : ℕ) : ℝ) * δ) = T := by
          refine min_eq_left (hk.trans ?_)
          push_cast; nlinarith [hδ]
        have hmin1 : min T t₁ = T := min_eq_left hk
        rw [hmin1] at hu₁
        rw [hmin]
        exact ⟨u₁, hu₁⟩
      · push Not at hk
        have ht₁_nn : 0 ≤ t₁ := mul_nonneg (Nat.cast_nonneg k) hδ.le
        have hmin1 : min T t₁ = t₁ := min_eq_right hk.le
        rw [hmin1] at hu₁
        have hw_le : ‖u₁ t₁‖ ≤ M := hapriori t₁ u₁ ht₁_nn hk.le hu₁ t₁ ⟨ht₁_nn, le_rfl⟩
        obtain ⟨u₂, hu₂_init, hu₂_deriv⟩ := hstep t₁ (u₁ t₁) hw_le
        let t₂ : ℝ := min T (((k + 1 : ℕ) : ℝ) * δ)
        have ht₁₂ : t₁ ≤ t₂ := by
          refine le_min hk.le ?_
          dsimp only [t₁]; push_cast; nlinarith [hδ]
        have ht₂_le : t₂ ≤ t₁ + δ := by
          refine (min_le_right T _).trans_eq ?_
          dsimp only [t₁]; push_cast; ring
        have hu₂_sub : ∀ t ∈ Icc t₁ t₂,
            HasDerivWithinAt u₂ (regBOVectorField hs α n (u₂ t)) (Icc t₁ t₂) t :=
          fun t ht ↦ (hu₂_deriv t ⟨ht.1, ht.2.trans ht₂_le⟩).mono
            (fun _ hτ ↦ ⟨hτ.1, hτ.2.trans ht₂_le⟩)
        let u : ℝ → QPSobolev N s := fun t ↦ if t ≤ t₁ then u₁ t else u₂ t
        refine ⟨u, IsRegBOSolution.mk ?_ ?_⟩
        · simp only [u, ht₁_nn, ↓reduceIte, hu₁.init]
        · exact hasDerivWithinAt_piecewise_union ht₁_nn ht₁₂
            (fun t ht ↦ hu₁.hasDerivWithinAt ht) hu₂_sub hu₂_init.symm
  obtain ⟨k, hk⟩ := exists_nat_ge (T / δ)
  have hTk : T ≤ (k : ℝ) * δ := by rwa [div_le_iff₀ hδ] at hk
  obtain ⟨u, hu⟩ := hind k
  rw [min_eq_left hTk] at hu
  exact ⟨u, hu⟩

/-- Uniform existence and uniform bound for the regularized Benjamin–Ono problem
(`\label{UniformBound}`, `\eqref{UB-prop-est2}`): for $s > N / 2 + 1$, radius $R \ge 0$, initial
datum $u_0$ with $\|u_0\|_{H^s_{qp}} \le R$, and any cutoff $n \in \mathbb{R}$, a unique solution
$u_n$ exists on the $n$-independent interval $[0, T]$ with
$T = \mathrm{uniformExistTime}(N,s,\alpha,R)$ and obeys
$\|u_n(t)\|_{H^s_{qp}} \le \mathrm{uniformHsBound}(s) \|u_0\|_{H^s_{qp}}$. -/
theorem exists_unique_isRegBOSolution_uniform {s : ℝ} (hs : (N : ℝ) / 2 + 1 < s)
    (α : Fin N → ℝ) (n : ℝ) {u₀ : QPSobolev N s} {R : ℝ} (hu₀ : ‖u₀‖ ≤ R) :
    ∃ u : ℝ → QPSobolev N s,
      IsRegBOSolution (lt_trans (lt_add_one _) hs) α n u₀ (uniformExistTime N s α R) u ∧
      (∀ t ∈ Icc 0 (uniformExistTime N s α R), ‖u t‖ ≤ uniformHsBound s * ‖u₀‖) ∧
      (∀ v : ℝ → QPSobolev N s,
        IsRegBOSolution (lt_trans (lt_add_one _) hs) α n u₀ (uniformExistTime N s α R) v →
        EqOn v u (Icc 0 (uniformExistTime N s α R))) := by
  let hs_alg : (N : ℝ) / 2 < s := lt_trans (lt_add_one _) hs
  let T : ℝ := uniformExistTime N s α R
  have hT_pos : 0 < T := uniformExistTime_pos N s α R
  have hM_nn : 0 ≤ uniformHsBound s * ‖u₀‖ :=
    mul_nonneg (uniformHsBound_pos s).le (norm_nonneg _)
  obtain ⟨u, hu⟩ := exists_isRegBOSolution_of_apriori_bound hs_alg α n u₀ hT_pos.le hM_nn
    (fun _ v _ hT' hv t ht ↦ isRegBOSolution_norm_bound_on_uniformExistTime hs α n hu₀ hT' hv t ht)
  exact ⟨u, hu,
    isRegBOSolution_norm_bound_on_uniformExistTime hs α n hu₀ le_rfl hu,
    fun v hv ↦ isRegBOSolution_unique hs_alg α n hv hu⟩

/-- Compact-data version of Corollary `\label{UniformBound}` (`L863–864`): for any compact
$\mathcal{K} \subseteq H^s_{qp}$ ($s > N/2 + 1$), there exist a common existence time $T > 0$
and uniform $H^s_{qp}$ bound $B \ge 0$, independent of both $n \in \mathbb{R}$ and
$u_0 \in \mathcal{K}$. -/
theorem exists_uniform_bound_of_isCompact {s : ℝ} (hs : (N : ℝ) / 2 + 1 < s)
    (α : Fin N → ℝ) {K : Set (QPSobolev N s)} (hK : IsCompact K) :
    ∃ (T : ℝ) (B : ℝ), 0 < T ∧ 0 ≤ B ∧
      ∀ u₀ ∈ K, ∀ n : ℝ, ∃ u : ℝ → QPSobolev N s,
        IsRegBOSolution (lt_trans (lt_add_one _) hs) α n u₀ T u ∧
        (∀ t ∈ Icc 0 T, ‖u t‖ ≤ B) := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  have hR_nn : 0 ≤ max R 0 := le_max_right R 0
  let T : ℝ := uniformExistTime N s α (max R 0)
  let B : ℝ := uniformHsBound s * max R 0
  refine ⟨T, B, uniformExistTime_pos N s α (max R 0),
    mul_nonneg (uniformHsBound_pos s).le hR_nn, fun u₀ hu₀ n ↦ ?_⟩
  have hu₀_norm : ‖u₀‖ ≤ max R 0 := by
    have hmem := hR hu₀
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    exact hmem.trans (le_max_left R 0)
  obtain ⟨u, hu, hbd, _⟩ := exists_unique_isRegBOSolution_uniform hs α n hu₀_norm
  refine ⟨u, hu, fun t ht ↦ (hbd t ht).trans ?_⟩
  exact mul_le_mul_of_nonneg_left hu₀_norm (uniformHsBound_pos s).le

end UniformBoundSection

end Papers.arxiv_2412_12457

end
