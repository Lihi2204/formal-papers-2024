module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Ioan Boţ, Dang-Khoa Nguyen, Chunxiang
   Zong, "Fast Reflected Forward-Backward algorithm: achieving fast convergence rates for convex
   optimization with linear cone constraints", arXiv:2412.11505,
   https://arxiv.org/abs/2412.11505, DOI: https://doi.org/10.1007/s10915-025-03103-9. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.MaximalMonotone
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2412_11505.Lyapunov

import Mathlib.Analysis.PSeries

/-!
# Lyapunov Energy Convergence, Summability, and $O(1/k)$ Estimates

Quasi-Fejér energy convergence, global summability of pairing and step-difference norms,
boundedness of iterates, and $O(1/k)$ estimates for the Fast Reflected Forward–Backward
algorithm.

## Main declarations

- `Papers.arxiv_2412_11505.fastRFB_tendsto_E_and_G`: convergence of the Lyapunov energy
  sequences $(\mathcal{E}_{\lambda,s,k})$ and $(\mathcal{G}_{\lambda,s,k})$ for admissible
  $(\lambda, s)$ (Proposition 2.7(iii)).
- `Papers.arxiv_2412_11505.fastRFB_summable_inner_and_steps`: summability of
  $\langle z_k - z_*, F(z_k) + \xi_k \rangle$, $k^2 \|v_{k+1} - v_k\|^2$,
  $k \|F(w_k) + \xi_{k+1}\|^2$, and $k \|z_{k+1} - z_k\|^2$ (Proposition 2.7(i)).
- `Papers.arxiv_2412_11505.fastRFB_explicit_bounds_at`: explicit tail bounds
  $C_2, C_3, C_4, C_5$ on $k \|z_k - z_{k-1}\|$, $\|z_k - z_*\|$, $k \|v_k\|$, and
  $k \|v_k - v_{k-1}\|$.
- `Papers.arxiv_2412_11505.fastRFB_bounded_and_bigO_rates`: boundedness of $(z_k)$ and
  $O(1/k)$ bounds on $\|z_k - z_{k-1}\|$, $\|\xi_k + F(w_{k-1})\|$, $\|\xi_k + F(z_k)\|$, and
  $\langle z_k - z_*, \xi_k + F(z_k) \rangle$ (Proposition 2.7(ii)).

## Source correspondence

Anchored to `fastreflectedfb20251016.tex` (`arXiv:2412.11505`):
- `\label{prop:split:lim}` (Proposition 2.7): `fastRFB_tendsto_E_and_G`,
  `fastRFB_summable_inner_and_steps`, `fastRFB_explicit_bounds_at`,
  `fastRFB_bounded_and_bigO_rates`.

## Formalization Notes

None for the declarations in this module.
-/

@[expose] public section

open Filter Finset Real Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2412_11505

section Helpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma fastRFB_inner_zeroSet_nonneg [CompleteSpace H] (M : H → Set H) {F : H → H}
    (p : FastRFBParams) (hM : MonotoneOperator.IsMaximalMonotone M)
    (hF_mono : MonotoneOperator.IsSetMonotone (MonotoneOperator.ofFun F))
    (z₀ y₀ w₀ : H) {zStar : H}
    (hzStar : zStar ∈ MonotoneOperator.zeroSet
      (MonotoneOperator.opAdd M (MonotoneOperator.ofFun F)))
    {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ ⟪fastRFB_z M F p z₀ y₀ w₀ k - zStar,
      F (fastRFB_z M F p z₀ y₀ w₀ k) + fastRFB_xi M F p z₀ y₀ w₀ k⟫_ℝ := by
  rw [MonotoneOperator.mem_zeroSet_iff, MonotoneOperator.mem_opAdd_iff] at hzStar
  obtain ⟨ξStar, hξStar, _, hFStar_eq, hsum_eq⟩ := hzStar
  rw [MonotoneOperator.mem_ofFun_iff] at hFStar_eq
  rw [hFStar_eq] at hsum_eq
  have hM_mono : 0 ≤ ⟪fastRFB_z M F p z₀ y₀ w₀ k - zStar,
      fastRFB_xi M F p z₀ y₀ w₀ k - ξStar⟫_ℝ :=
    hM.isSetMonotone (fastRFB_xi_mem hM F p z₀ y₀ w₀ hk) hξStar
  have hF_m : 0 ≤ ⟪fastRFB_z M F p z₀ y₀ w₀ k - zStar,
      F (fastRFB_z M F p z₀ y₀ w₀ k) - F zStar⟫_ℝ :=
    hF_mono (Set.mem_singleton _) (Set.mem_singleton _)
  have heq : (fastRFB_xi M F p z₀ y₀ w₀ k - ξStar) +
      (F (fastRFB_z M F p z₀ y₀ w₀ k) - F zStar) =
      F (fastRFB_z M F p z₀ y₀ w₀ k) + fastRFB_xi M F p z₀ y₀ w₀ k := by
    calc (fastRFB_xi M F p z₀ y₀ w₀ k - ξStar) +
          (F (fastRFB_z M F p z₀ y₀ w₀ k) - F zStar)
        = F (fastRFB_z M F p z₀ y₀ w₀ k) + fastRFB_xi M F p z₀ y₀ w₀ k -
            (ξStar + F zStar) := by abel
      _ = F (fastRFB_z M F p z₀ y₀ w₀ k) + fastRFB_xi M F p z₀ y₀ w₀ k := by
          rw [hsum_eq, sub_zero]
  rw [← heq, inner_add_right]
  exact add_nonneg hM_mono hF_m

private lemma fastRFB_mu_eventually_ge_quad (p : FastRFBParams) {s : ℝ}
    (hs1 : 1 < s) (hs2 : s < 2) :
    ∃ k₂ : ℕ, 2 ≤ k₂ ∧ ∀ k : ℕ, k₂ ≤ k →
      (1 / 2 : ℝ) * omega₀ s * (1 - 2 * p.gamma * p.L) * (k : ℝ) ^ 2 ≤ fastRFB_mu p s k := by
  have h0 : 0 < omega₀ s := omega₀_pos hs2
  have h5 : 0 < omega₅ p s := omega₅_pos p hs2
  have h6 : 0 < omega₆ p := omega₆_pos p
  have h7 : 0 < omega₇ p s := omega₇_pos p hs1
  let A_lead : ℝ := (1 / 2 : ℝ) * omega₀ s * (1 - 2 * p.gamma * p.L)
  have hA_lead : 0 < A_lead :=
    mul_pos (mul_pos (by positivity) h0) p.one_sub_two_mul_gamma_mul_L_pos
  let D_lin : ℝ := |2 * p.gamma * p.L * (2 * (omega₀ s + 2 * omega₆ p) - s * omega₆ p)|
  let C_const : ℝ := |2 * p.gamma * p.L * ((omega₀ s + 2 * omega₆ p) * (p.alpha + 1 - p.c))|
  let B_rad : ℝ := 2 * omega₅ p s + omega₇ p s
  have hB_rad_nn : 0 ≤ B_rad := by dsimp only [B_rad]; linarith
  let A_rad : ℝ := 2 * omega₀ s + 2 * omega₆ p
  have hA_rad_nn : 0 ≤ A_rad := by dsimp only [A_rad]; linarith
  let C_sqrt : ℝ := 2 * Real.sqrt 2 *
    (1 + B_rad * Real.sqrt B_rad + p.gamma ^ 2 * p.L ^ 2 * p.c * A_rad * Real.sqrt A_rad)
  let K_tot : ℝ := D_lin + C_const + C_sqrt
  have hK_nn : 0 ≤ K_tot := by
    have hc_nn : 0 ≤ C_sqrt :=
      mul_nonneg (mul_nonneg two_pos.le (Real.sqrt_nonneg _))
        (add_nonneg (add_nonneg zero_le_one (mul_nonneg hB_rad_nn (Real.sqrt_nonneg _)))
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) p.c_pos.le)
            hA_rad_nn) (Real.sqrt_nonneg _)))
    exact add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) hc_nn
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((K_tot / A_lead) ^ 2)
  refine ⟨max N₀ 2, le_max_right N₀ 2, fun k hk ↦ ?_⟩
  have hk2 : 2 ≤ k := (le_max_right N₀ 2).trans hk
  have hkN : N₀ ≤ k := (le_max_left N₀ 2).trans hk
  have hk_ge_one : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_trans (by decide : 1 ≤ 2) hk2
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hsqrt_k_ge_one : 1 ≤ Real.sqrt (k : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hk_ge_one
  have hkrt : 1 ≤ (k : ℝ) * Real.sqrt (k : ℝ) :=
    one_le_mul_of_one_le_of_one_le hk_ge_one hsqrt_k_ge_one
  have hK_k : K_tot * (k : ℝ) * Real.sqrt (k : ℝ) ≤ A_lead * (k : ℝ) ^ 2 := by
    have hlt_sq : (K_tot / A_lead) ^ 2 < (k : ℝ) := lt_of_lt_of_le hN₀ (Nat.cast_le.mpr hkN)
    have hsqrt_lt : K_tot / A_lead ≤ Real.sqrt (k : ℝ) := by
      have h1 : Real.sqrt ((K_tot / A_lead) ^ 2) ≤ Real.sqrt (k : ℝ) :=
        Real.sqrt_le_sqrt hlt_sq.le
      rwa [Real.sqrt_sq (div_nonneg hK_nn hA_lead.le)] at h1
    have hKA : K_tot ≤ A_lead * Real.sqrt (k : ℝ) :=
      ((div_le_iff₀ hA_lead).mp hsqrt_lt).trans_eq (mul_comm _ _)
    have hmul := mul_le_mul_of_nonneg_right hKA (mul_nonneg hk_pos.le (Real.sqrt_nonneg (k : ℝ)))
    have hsqrt_sq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = k := Real.mul_self_sqrt hk_pos.le
    have hid : A_lead * Real.sqrt (k : ℝ) * ((k : ℝ) * Real.sqrt (k : ℝ)) =
        A_lead * (k : ℝ) ^ 2 := by
      calc A_lead * Real.sqrt (k : ℝ) * ((k : ℝ) * Real.sqrt (k : ℝ))
          = A_lead * (k : ℝ) * (Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ)) := by ring
        _ = A_lead * (k : ℝ) ^ 2 := by rw [hsqrt_sq]; ring
    linarith
  have hk1_le : (k : ℝ) + 1 ≤ 2 * (k : ℝ) := by linarith
  have hrt_k1 : Real.sqrt ((k : ℝ) + 1) ≤ Real.sqrt 2 * Real.sqrt (k : ℝ) := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt hk1_le
  have hterm_k1 : ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1) ≤
      2 * Real.sqrt 2 * (k : ℝ) * Real.sqrt (k : ℝ) := by
    have h1 := mul_le_mul hk1_le hrt_k1 (Real.sqrt_nonneg _) (by positivity)
    linarith
  have hrt2 : 1 ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have h2rt : 1 ≤ 2 * Real.sqrt 2 := by linarith
  have hterm_B : (omega₅ p s * ((k : ℝ) + 1) + omega₇ p s) *
      Real.sqrt (omega₅ p s * ((k : ℝ) + 1) + omega₇ p s) ≤
      B_rad * Real.sqrt B_rad * (2 * Real.sqrt 2) * (k : ℝ) * Real.sqrt (k : ℝ) := by
    have hle_B : omega₅ p s * ((k : ℝ) + 1) + omega₇ p s ≤ B_rad * (k : ℝ) := by
      have h5_le : omega₅ p s ≤ omega₅ p s * (k : ℝ) := le_mul_of_one_le_right h5.le hk_ge_one
      have h7_le : omega₇ p s ≤ omega₇ p s * (k : ℝ) := le_mul_of_one_le_right h7.le hk_ge_one
      dsimp only [B_rad]; linarith
    have hrt_B : Real.sqrt (omega₅ p s * ((k : ℝ) + 1) + omega₇ p s) ≤
        Real.sqrt B_rad * Real.sqrt (k : ℝ) := by
      rw [← Real.sqrt_mul hB_rad_nn]; exact Real.sqrt_le_sqrt hle_B
    have hmul := mul_le_mul hle_B hrt_B (Real.sqrt_nonneg _) (mul_nonneg hB_rad_nn hk_pos.le)
    have hB_nn : 0 ≤ B_rad * Real.sqrt B_rad * (k : ℝ) * Real.sqrt (k : ℝ) :=
      mul_nonneg (mul_nonneg (mul_nonneg hB_rad_nn (Real.sqrt_nonneg _)) hk_pos.le)
        (Real.sqrt_nonneg _)
    have hmul2 := le_mul_of_one_le_right hB_nn h2rt
    linarith
  have hterm_A : p.gamma ^ 2 * p.L ^ 2 * p.c * (omega₀ s * ((k : ℝ) + 1) + 2 * omega₆ p) *
      Real.sqrt (omega₀ s * ((k : ℝ) + 1) + 2 * omega₆ p) ≤
      p.gamma ^ 2 * p.L ^ 2 * p.c * A_rad * Real.sqrt A_rad * (2 * Real.sqrt 2) *
        (k : ℝ) * Real.sqrt (k : ℝ) := by
    have hle_A : omega₀ s * ((k : ℝ) + 1) + 2 * omega₆ p ≤ A_rad * (k : ℝ) := by
      have h0_le : omega₀ s ≤ omega₀ s * (k : ℝ) := le_mul_of_one_le_right h0.le hk_ge_one
      have h6_le : 2 * omega₆ p ≤ 2 * omega₆ p * (k : ℝ) :=
        le_mul_of_one_le_right (by positivity) hk_ge_one
      dsimp only [A_rad]; linarith
    have hrt_A : Real.sqrt (omega₀ s * ((k : ℝ) + 1) + 2 * omega₆ p) ≤
        Real.sqrt A_rad * Real.sqrt (k : ℝ) := by
      rw [← Real.sqrt_mul hA_rad_nn]; exact Real.sqrt_le_sqrt hle_A
    have hmul := mul_le_mul hle_A hrt_A (Real.sqrt_nonneg _) (mul_nonneg hA_rad_nn hk_pos.le)
    have hfac_nn : 0 ≤ p.gamma ^ 2 * p.L ^ 2 * p.c :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) p.c_pos.le
    have hmul2 := mul_le_mul_of_nonneg_left hmul hfac_nn
    have hA_nn : 0 ≤ p.gamma ^ 2 * p.L ^ 2 * p.c * A_rad * Real.sqrt A_rad *
        (k : ℝ) * Real.sqrt (k : ℝ) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hfac_nn hA_rad_nn) (Real.sqrt_nonneg _))
        hk_pos.le) (Real.sqrt_nonneg _)
    have hmul3 := le_mul_of_one_le_right hA_nn h2rt
    linarith
  have hlin_neg : 2 * p.gamma * p.L * (2 * (omega₀ s + 2 * omega₆ p) - s * omega₆ p) * (k : ℝ) ≤
      D_lin * (k : ℝ) * Real.sqrt (k : ℝ) := by
    have h1 := le_abs_self (2 * p.gamma * p.L * (2 * (omega₀ s + 2 * omega₆ p) - s * omega₆ p))
    have hD_nn : 0 ≤ D_lin * (k : ℝ) := mul_nonneg (abs_nonneg _) hk_pos.le
    have h2 : D_lin * (k : ℝ) ≤ D_lin * (k : ℝ) * Real.sqrt (k : ℝ) :=
      le_mul_of_one_le_right hD_nn hsqrt_k_ge_one
    have h3 := mul_le_mul_of_nonneg_right h1 hk_pos.le
    linarith
  have hconst_neg : 2 * p.gamma * p.L * ((omega₀ s + 2 * omega₆ p) * (p.alpha + 1 - p.c)) ≤
      C_const * (k : ℝ) * Real.sqrt (k : ℝ) := by
    have h1 := le_abs_self (2 * p.gamma * p.L * ((omega₀ s + 2 * omega₆ p) * (p.alpha + 1 - p.c)))
    have h2 : C_const ≤ C_const * ((k : ℝ) * Real.sqrt (k : ℝ)) :=
      le_mul_of_one_le_right (abs_nonneg _) hkrt
    linarith
  have hpos_lin : 0 ≤ (2 * omega₆ p + omega₀ s * p.alpha) * (k : ℝ) + 2 * omega₆ p * p.alpha :=
    add_nonneg (mul_nonneg (add_nonneg (mul_nonneg two_pos.le h6.le)
      (mul_nonneg h0.le p.alpha_pos.le)) hk_pos.le)
      (mul_nonneg (mul_nonneg two_pos.le h6.le) p.alpha_pos.le)
  have hsum_neg :
      2 * p.gamma * p.L *
          ((2 * (omega₀ s + 2 * omega₆ p) - s * omega₆ p) * (k : ℝ) +
            (omega₀ s + 2 * omega₆ p) * (p.alpha + 1 - p.c)) +
        ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1) +
        (omega₅ p s * ((k : ℝ) + 1) + omega₇ p s) *
          Real.sqrt (omega₅ p s * ((k : ℝ) + 1) + omega₇ p s) +
        p.gamma ^ 2 * p.L ^ 2 * p.c * (omega₀ s * ((k : ℝ) + 1) + 2 * omega₆ p) *
          Real.sqrt (omega₀ s * ((k : ℝ) + 1) + 2 * omega₆ p) ≤
      K_tot * (k : ℝ) * Real.sqrt (k : ℝ) := by
    have hC_sqrt_exp : C_sqrt * (k : ℝ) * Real.sqrt (k : ℝ) =
        2 * Real.sqrt 2 * (k : ℝ) * Real.sqrt (k : ℝ) +
          B_rad * Real.sqrt B_rad * (2 * Real.sqrt 2) * (k : ℝ) * Real.sqrt (k : ℝ) +
          p.gamma ^ 2 * p.L ^ 2 * p.c * A_rad * Real.sqrt A_rad * (2 * Real.sqrt 2) *
            (k : ℝ) * Real.sqrt (k : ℝ) := by
      dsimp only [C_sqrt]; ring
    have hK_exp : K_tot * (k : ℝ) * Real.sqrt (k : ℝ) =
        D_lin * (k : ℝ) * Real.sqrt (k : ℝ) + C_const * (k : ℝ) * Real.sqrt (k : ℝ) +
          C_sqrt * (k : ℝ) * Real.sqrt (k : ℝ) := by
      dsimp only [K_tot]; ring
    linarith
  rw [fastRFB_mu_def]
  dsimp only [A_lead] at hK_k
  linarith

private lemma fastRFB_tendsto_mul_zero_of_summable_sq {α : ℕ → ℝ}
    (h_nn : ∀ k, 0 ≤ α k) (h_sum : Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 * (α k) ^ 2)) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) * α k) atTop (𝓝 0) := by
  have h0 : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * (α k) ^ 2) atTop (𝓝 0) :=
    h_sum.tendsto_atTop_zero
  have hsq : Tendsto (fun k : ℕ ↦ Real.sqrt ((k : ℝ) ^ 2 * (α k) ^ 2)) atTop (𝓝 0) := by
    have h1 := (Real.continuous_sqrt.tendsto 0).comp h0
    rw [Real.sqrt_zero] at h1
    exact h1
  refine hsq.congr (fun k ↦ ?_)
  have hprod_nn : 0 ≤ (k : ℝ) * α k := mul_nonneg (Nat.cast_nonneg k) (h_nn k)
  rw [show (k : ℝ) ^ 2 * (α k) ^ 2 = ((k : ℝ) * α k) ^ 2 by ring, Real.sqrt_sq hprod_nn]

end Helpers

/-! ### Summability, Boundedness, $O(1/k)$ Rates, and Energy Convergence -/

section Prop27

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private noncomputable def fastRFB_b (M : H → Set H) (F : H → H) (p : FastRFBParams)
    (z₀ y₀ w₀ zStar : H) (lam s delta : ℝ) (k : ℕ) : ℝ :=
  4 * (p.c - 1) * lam * p.gamma *
      ⟪fastRFB_z M F p z₀ y₀ w₀ (k + 1) - zStar,
        fastRFB_xi M F p z₀ y₀ w₀ (k + 1) + F (fastRFB_z M F p z₀ y₀ w₀ (k + 1))⟫_ℝ +
    fastRFB_mu p s k * p.gamma ^ 2 *
      ‖fastRFB_v M F p z₀ y₀ w₀ (k + 1) - fastRFB_v M F p z₀ y₀ w₀ k‖ ^ 2 -
    (1 / 2 : ℝ) * (1 - delta) * p.gamma ^ 2 * omega₄ p s * (k : ℝ) *
      ‖fastRFB_v M F p z₀ y₀ w₀ (k + 1)‖ ^ 2 -
    (1 - delta) * omega₃ p lam * (k : ℝ) *
      ‖fastRFB_z M F p z₀ y₀ w₀ (k + 1) - fastRFB_z M F p z₀ y₀ w₀ k‖ ^ 2

omit [CompleteSpace H] in
private lemma fastRFB_G_terms_of_le (M : H → Set H) (F : H → H) (p : FastRFBParams)
    (z₀ y₀ w₀ zStar : H) {lam s M_G : ℝ} {k : ℕ} (hs0 : 0 < s) (hs2 : s < 2)
    (hCx_nn : 0 ≤ 2 * lam * (p.alpha - 1 - 4 * (p.alpha - 1) / (s * p.alpha) * lam))
    (hG_bd : omega₀ s / (4 * s) *
        ‖(4 * lam) • (fastRFB_z M F p z₀ y₀ w₀ k - zStar) +
          (2 * (k : ℝ)) • (fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1)) +
          (2 * s * p.gamma * (k : ℝ)) • fastRFB_v M F p z₀ y₀ w₀ k‖ ^ 2 +
        omega₀ s ^ 2 / (4 * s) * (k : ℝ) ^ 2 *
          ‖fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1)‖ ^ 2 +
        2 * lam * (p.alpha - 1 - 4 * (p.alpha - 1) / (s * p.alpha) * lam) *
          ‖fastRFB_z M F p z₀ y₀ w₀ k - zStar‖ ^ 2 ≤
        fastRFB_G M F p z₀ y₀ w₀ zStar lam s k)
    (hM_G : fastRFB_G M F p z₀ y₀ w₀ zStar lam s k ≤ M_G) :
    0 ≤ fastRFB_G M F p z₀ y₀ w₀ zStar lam s k ∧
      ‖(4 * lam) • (fastRFB_z M F p z₀ y₀ w₀ k - zStar) +
        (2 * (k : ℝ)) • (fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1)) +
        (2 * s * p.gamma * (k : ℝ)) • fastRFB_v M F p z₀ y₀ w₀ k‖ ≤
        Real.sqrt (4 * s / omega₀ s * M_G) ∧
      (k : ℝ) * ‖fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1)‖ ≤
        Real.sqrt (4 * s / omega₀ s ^ 2 * M_G) ∧
      2 * lam * (p.alpha - 1 - 4 * (p.alpha - 1) / (s * p.alpha) * lam) *
        ‖fastRFB_z M F p z₀ y₀ w₀ k - zStar‖ ^ 2 ≤ M_G := by
  have h0_pos : 0 < omega₀ s := omega₀_pos hs2
  have ht1 : 0 ≤ omega₀ s / (4 * s) *
      ‖(4 * lam) • (fastRFB_z M F p z₀ y₀ w₀ k - zStar) +
        (2 * (k : ℝ)) • (fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1)) +
        (2 * s * p.gamma * (k : ℝ)) • fastRFB_v M F p z₀ y₀ w₀ k‖ ^ 2 :=
    mul_nonneg (div_nonneg h0_pos.le (mul_nonneg (by positivity) hs0.le)) (sq_nonneg _)
  have ht2 : 0 ≤ omega₀ s ^ 2 / (4 * s) * (k : ℝ) ^ 2 *
      ‖fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1)‖ ^ 2 :=
    mul_nonneg (mul_nonneg (div_nonneg (sq_nonneg _) (mul_nonneg (by positivity) hs0.le))
      (sq_nonneg _)) (sq_nonneg _)
  have ht3 : 0 ≤ 2 * lam * (p.alpha - 1 - 4 * (p.alpha - 1) / (s * p.alpha) * lam) *
      ‖fastRFB_z M F p z₀ y₀ w₀ k - zStar‖ ^ 2 :=
    mul_nonneg hCx_nn (sq_nonneg _)
  have hG_nn : 0 ≤ fastRFB_G M F p z₀ y₀ w₀ zStar lam s k := by linarith only [hG_bd, ht1, ht2, ht3]
  have hb1 : ‖(4 * lam) • (fastRFB_z M F p z₀ y₀ w₀ k - zStar) +
        (2 * (k : ℝ)) • (fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1)) +
        (2 * s * p.gamma * (k : ℝ)) • fastRFB_v M F p z₀ y₀ w₀ k‖ ≤
      Real.sqrt (4 * s / omega₀ s * M_G) := by
    have h1 : omega₀ s / (4 * s) *
        ‖(4 * lam) • (fastRFB_z M F p z₀ y₀ w₀ k - zStar) +
          (2 * (k : ℝ)) • (fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1)) +
          (2 * s * p.gamma * (k : ℝ)) • fastRFB_v M F p z₀ y₀ w₀ k‖ ^ 2 ≤ M_G := by
      linarith only [hG_bd, hM_G, ht2, ht3]
    have hcoef : 0 < omega₀ s / (4 * s) := div_pos h0_pos (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hcoef.le)
    have hs_ne : s ≠ 0 := hs0.ne'
    have h0_ne : omega₀ s ≠ 0 := h0_pos.ne'
    have hsq : ‖(4 * lam) • (fastRFB_z M F p z₀ y₀ w₀ k - zStar) +
          (2 * (k : ℝ)) • (fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1)) +
          (2 * s * p.gamma * (k : ℝ)) • fastRFB_v M F p z₀ y₀ w₀ k‖ ^ 2 ≤
        4 * s / omega₀ s * M_G := by
      field_simp at h2 ⊢; linarith only [h2]
    have hrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _)] at hrt
  have hb2 : (k : ℝ) * ‖fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1)‖ ≤
      Real.sqrt (4 * s / omega₀ s ^ 2 * M_G) := by
    have h1 : omega₀ s ^ 2 / (4 * s) * (k : ℝ) ^ 2 *
        ‖fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1)‖ ^ 2 ≤ M_G := by
      linarith only [hG_bd, hM_G, ht1, ht3]
    have hcoef : 0 < omega₀ s ^ 2 / (4 * s) := div_pos (sq_pos_of_pos h0_pos) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hcoef.le)
    have hs_ne : s ≠ 0 := hs0.ne'
    have h0_ne : omega₀ s ≠ 0 := h0_pos.ne'
    have hsq : (k : ℝ) ^ 2 * ‖fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1)‖ ^ 2 ≤
        4 * s / omega₀ s ^ 2 * M_G := by
      field_simp at h2 ⊢; linarith only [h2]
    have hrt := Real.sqrt_le_sqrt hsq
    rwa [show (k : ℝ) ^ 2 *
          ‖fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1)‖ ^ 2 =
        ((k : ℝ) * ‖fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1)‖) ^ 2 by ring,
      Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg k) (norm_nonneg _))] at hrt
  have hb3 : 2 * lam * (p.alpha - 1 - 4 * (p.alpha - 1) / (s * p.alpha) * lam) *
      ‖fastRFB_z M F p z₀ y₀ w₀ k - zStar‖ ^ 2 ≤ M_G := by linarith only [hG_bd, hM_G, ht1, ht2]
  exact ⟨hG_nn, hb1, hb2, hb3⟩

private lemma fastRFB_step_G_ineq (M : H → Set H) {F : H → H} (p : FastRFBParams)
    (hM : MonotoneOperator.IsMaximalMonotone M)
    (hF_mono : MonotoneOperator.IsSetMonotone (MonotoneOperator.ofFun F))
    (hF_lip : ∀ x y : H, ‖F x - F y‖ ≤ p.L * ‖x - y‖)
    (z₀ y₀ w₀ : H) {zStar : H}
    (hzStar : zStar ∈ MonotoneOperator.zeroSet
      (MonotoneOperator.opAdd M (MonotoneOperator.ofFun F)))
    {s delta lam : ℝ} (hs1 : 1 + p.alpha / (4 * p.c - p.alpha) < s) (hs2 : s < 2)
    (hdelta_lt : delta < 1) (hlam_pos : 0 < lam)
    (hlam_cap : lam < s * p.alpha / 4) (hlam_a1 : lam < p.alpha - 1)
    {k_lam : ℕ} (hk_lam : ∀ k : ℕ, k_lam ≤ k → fastRFB_R M F p z₀ y₀ w₀ lam s delta k ≤ 0)
    {k₁ : ℕ} (hk₁_ge2 : 2 ≤ k₁)
    (hk₁_bd : ∀ k : ℕ, k₁ ≤ k →
      omega₀ s / (4 * s) *
          ‖(4 * lam) • (fastRFB_z M F p z₀ y₀ w₀ k - zStar) +
            (2 * (k : ℝ)) • (fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1)) +
            (2 * s * p.gamma * (k : ℝ)) • fastRFB_v M F p z₀ y₀ w₀ k‖ ^ 2 +
        omega₀ s ^ 2 / (4 * s) * (k : ℝ) ^ 2 *
          ‖fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1)‖ ^ 2 +
        2 * lam * (p.alpha - 1 - 4 * (p.alpha - 1) / (s * p.alpha) * lam) *
          ‖fastRFB_z M F p z₀ y₀ w₀ k - zStar‖ ^ 2 ≤
        fastRFB_G M F p z₀ y₀ w₀ zStar lam s k)
    {k₂ : ℕ} (hk₂_mu : ∀ k : ℕ, k₂ ≤ k →
      (1 / 2 : ℝ) * omega₀ s * (1 - 2 * p.gamma * p.L) * (k : ℝ) ^ 2 ≤ fastRFB_mu p s k) :
    let C_x : ℝ := 2 * lam * (p.alpha - 1 - 4 * (p.alpha - 1) / (s * p.alpha) * lam)
    let C₀ : ℝ := 4 * (p.c - 1) ^ 2 * lam ^ 2 / C_x
    ∃ k₄ : ℕ, k₁ ≤ k₄ ∧ k₂ ≤ k₄ ∧ 2 ≤ k₄ ∧
      ∀ k : ℕ, k₄ ≤ k →
        let d_k := C₀ / (((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1) - C₀)
        0 ≤ fastRFB_G M F p z₀ y₀ w₀ zStar lam s k ∧
          0 ≤ fastRFB_b M F p z₀ y₀ w₀ zStar lam s delta k ∧
          0 ≤ d_k ∧
          d_k ≤ 2 * C₀ / ((k : ℝ) + 1) ^ (3 / 2 : ℝ) ∧
          fastRFB_G M F p z₀ y₀ w₀ zStar lam s (k + 1) ≤
            (1 + d_k) * fastRFB_G M F p z₀ y₀ w₀ zStar lam s k -
              fastRFB_b M F p z₀ y₀ w₀ zStar lam s delta k := by
  have hs0 : 0 < s := by
    have hdiv : 0 < p.alpha / (4 * p.c - p.alpha) := div_pos p.alpha_pos p.four_mul_c_sub_alpha_pos
    linarith
  have hs_gt1 : 1 < s := by
    have hdiv : 0 < p.alpha / (4 * p.c - p.alpha) := div_pos p.alpha_pos p.four_mul_c_sub_alpha_pos
    linarith
  have hw3_neg : omega₃ p lam < 0 := omega₃_neg p hlam_a1
  have hw4_neg : omega₄ p s < 0 := omega₄_neg p hs0
  have h5_pos : 0 < omega₅ p s := omega₅_pos p hs2
  have h6_pos : 0 < omega₆ p := omega₆_pos p
  have h7_pos : 0 < omega₇ p s := omega₇_pos p hs_gt1
  have h0_pos : 0 < omega₀ s := omega₀_pos hs2
  have hw_gap_pos : 0 < p.alpha - 1 - 4 * (p.alpha - 1) / (s * p.alpha) * lam := by
    have hcoef_pos : 0 < 4 * (p.alpha - 1) / (s * p.alpha) :=
      div_pos (mul_pos (by norm_num) p.alpha_sub_one_pos) (mul_pos hs0 p.alpha_pos)
    have hmul : 4 * (p.alpha - 1) / (s * p.alpha) * lam <
        4 * (p.alpha - 1) / (s * p.alpha) * (s * p.alpha / 4) :=
      mul_lt_mul_of_pos_left hlam_cap hcoef_pos
    have hid : 4 * (p.alpha - 1) / (s * p.alpha) * (s * p.alpha / 4) = p.alpha - 1 := by
      have hs_ne : s ≠ 0 := hs0.ne'
      have ha_ne : p.alpha ≠ 0 := p.alpha_ne_zero
      field_simp
    linarith
  let C_x : ℝ := 2 * lam * (p.alpha - 1 - 4 * (p.alpha - 1) / (s * p.alpha) * lam)
  have hC_x_pos : 0 < C_x := mul_pos (mul_pos two_pos hlam_pos) hw_gap_pos
  let C₀ : ℝ := 4 * (p.c - 1) ^ 2 * lam ^ 2 / C_x
  have hC₀_pos : 0 < C₀ :=
    div_pos (mul_pos (mul_pos (by positivity) (sq_pos_of_pos p.c_sub_one_pos))
      (sq_pos_of_pos hlam_pos)) hC_x_pos
  let M_z : ℝ := 2 * omega₅ p s + omega₇ p s
  let M_v : ℝ := p.c * Real.sqrt (omega₀ s + 2 * omega₆ p) + s * omega₆ p
  have hMv_nn : 0 ≤ M_v :=
    add_nonneg (mul_nonneg p.c_pos.le (Real.sqrt_nonneg _)) (mul_nonneg hs0.le h6_pos.le)
  obtain ⟨N_z, hN_z⟩ := exists_nat_gt ((2 * Real.sqrt M_z / (-omega₃ p lam)) ^ 2 + 1)
  obtain ⟨N_v, hN_v⟩ := exists_nat_gt ((2 * M_v / (-omega₄ p s)) ^ 2 + 1)
  obtain ⟨N_c, hN_c⟩ := exists_nat_gt (2 * C₀ + 1)
  let k₄ : ℕ := max (max k_lam (max k₁ k₂)) (max N_c (max N_z N_v))
  have hk₄_lam : k_lam ≤ k₄ := (le_max_left _ _).trans (le_max_left _ _)
  have hk₄_1 : k₁ ≤ k₄ := ((le_max_left k₁ k₂).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hk₄_2 : k₂ ≤ k₄ := ((le_max_right k₁ k₂).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hk₄_c : N_c ≤ k₄ := (le_max_left _ _).trans (le_max_right _ _)
  have hk₄_z : N_z ≤ k₄ := ((le_max_left N_z N_v).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hk₄_v : N_v ≤ k₄ :=
    ((le_max_right N_z N_v).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hk₄_ge2 : 2 ≤ k₄ := hk₁_ge2.trans hk₄_1
  refine ⟨k₄, hk₄_1, hk₄_2, hk₄_ge2, fun k hk ↦ ?_⟩
  have hk₁ : k₁ ≤ k := hk₄_1.trans hk
  have hk₂ : k₂ ≤ k := hk₄_2.trans hk
  have hk_lam_k : k_lam ≤ k := hk₄_lam.trans hk
  have hk_ge2 : 2 ≤ k := hk₄_ge2.trans hk
  have hk_ge1_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_trans (by decide : 1 ≤ 2) hk_ge2
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hsqrt_k_ge1 : 1 ≤ Real.sqrt (k : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hk_ge1_r
  have hG_curr_nn : 0 ≤ fastRFB_G M F p z₀ y₀ w₀ zStar lam s k :=
    (fastRFB_G_terms_of_le M F p z₀ y₀ w₀ zStar hs0 hs2 hC_x_pos.le
      (hk₁_bd k hk₁) le_rfl).1
  have hCx_le_G_next : C_x * ‖fastRFB_z M F p z₀ y₀ w₀ (k + 1) - zStar‖ ^ 2 ≤
      fastRFB_G M F p z₀ y₀ w₀ zStar lam s (k + 1) :=
    (fastRFB_G_terms_of_le M F p z₀ y₀ w₀ zStar hs0 hs2 hC_x_pos.le
      (hk₁_bd (k + 1) (hk₁.trans (Nat.le_succ k))) le_rfl).2.2.2
  have hsub := fastRFB_G_sub_le M p hM hF_mono hF_lip z₀ y₀ w₀ zStar hlam_pos.le hlam_a1.le
    hs_gt1 hs2 hk_ge2
  have hRk_le := hk_lam k hk_lam_k
  have habs_z : omega₃ p lam * (k : ℝ) + Real.sqrt (omega₅ p s * ((k : ℝ) + 1) + omega₇ p s) ≤
      (1 / 2 : ℝ) * omega₃ p lam * (k : ℝ) := by
    have harg_le : omega₅ p s * ((k : ℝ) + 1) + omega₇ p s ≤ M_z * (k : ℝ) := by
      have h5_le : omega₅ p s ≤ omega₅ p s * (k : ℝ) := le_mul_of_one_le_right h5_pos.le hk_ge1_r
      have h7_le : omega₇ p s ≤ omega₇ p s * (k : ℝ) := le_mul_of_one_le_right h7_pos.le hk_ge1_r
      dsimp only [M_z]; linarith
    have hrt_le : Real.sqrt (omega₅ p s * ((k : ℝ) + 1) + omega₇ p s) ≤
        Real.sqrt M_z * Real.sqrt (k : ℝ) := by
      rw [← Real.sqrt_mul (by dsimp only [M_z]; linarith)]
      exact Real.sqrt_le_sqrt harg_le
    have hk_gt : (2 * Real.sqrt M_z / (-omega₃ p lam)) ^ 2 < (k : ℝ) := by
      have hlt := lt_of_lt_of_le hN_z (Nat.cast_le.mpr (hk₄_z.trans hk))
      linarith
    have hrt_gt : 2 * Real.sqrt M_z / (-omega₃ p lam) ≤ Real.sqrt (k : ℝ) := by
      have h1 := Real.sqrt_le_sqrt hk_gt.le
      rwa [Real.sqrt_sq (div_nonneg (by positivity) (neg_pos.mpr hw3_neg).le)] at h1
    have hmul : 2 * Real.sqrt M_z ≤ (-omega₃ p lam) * Real.sqrt (k : ℝ) :=
      ((div_le_iff₀ (neg_pos.mpr hw3_neg)).mp hrt_gt).trans_eq (mul_comm _ _)
    have hmul_k := mul_le_mul_of_nonneg_right hmul (Real.sqrt_nonneg (k : ℝ))
    have hid_k : (-omega₃ p lam) * Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) =
        (-omega₃ p lam) * (k : ℝ) := by
      rw [mul_assoc, Real.mul_self_sqrt hk_pos.le]
    rw [hid_k] at hmul_k
    linarith
  have habs_v : omega₄ p s * (k : ℝ) +
        p.c * Real.sqrt (omega₀ s * (k : ℝ) + 2 * omega₆ p) + s * omega₆ p ≤
      (1 / 2 : ℝ) * omega₄ p s * (k : ℝ) := by
    have harg_le : omega₀ s * (k : ℝ) + 2 * omega₆ p ≤ (omega₀ s + 2 * omega₆ p) * (k : ℝ) := by
      have h6_le : 2 * omega₆ p ≤ 2 * omega₆ p * (k : ℝ) :=
        le_mul_of_one_le_right (by positivity) hk_ge1_r
      linarith
    have hrt_le : Real.sqrt (omega₀ s * (k : ℝ) + 2 * omega₆ p) ≤
        Real.sqrt (omega₀ s + 2 * omega₆ p) * Real.sqrt (k : ℝ) := by
      rw [← Real.sqrt_mul (by linarith)]; exact Real.sqrt_le_sqrt harg_le
    have hs_le : s * omega₆ p ≤ s * omega₆ p * Real.sqrt (k : ℝ) :=
      le_mul_of_one_le_right (mul_nonneg hs0.le h6_pos.le) hsqrt_k_ge1
    have hMv_bound : p.c * Real.sqrt (omega₀ s * (k : ℝ) + 2 * omega₆ p) + s * omega₆ p ≤
        M_v * Real.sqrt (k : ℝ) := by
      dsimp only [M_v]
      have hpc : p.c * Real.sqrt (omega₀ s * (k : ℝ) + 2 * omega₆ p) ≤
          p.c * Real.sqrt (omega₀ s + 2 * omega₆ p) * Real.sqrt (k : ℝ) := by
        have := mul_le_mul_of_nonneg_left hrt_le p.c_pos.le
        linarith
      linarith
    have hk_gt : (2 * M_v / (-omega₄ p s)) ^ 2 < (k : ℝ) := by
      have hlt := lt_of_lt_of_le hN_v (Nat.cast_le.mpr (hk₄_v.trans hk))
      linarith
    have hrt_gt : 2 * M_v / (-omega₄ p s) ≤ Real.sqrt (k : ℝ) := by
      have h1 := Real.sqrt_le_sqrt hk_gt.le
      rwa [Real.sqrt_sq (div_nonneg (mul_nonneg two_pos.le hMv_nn) (neg_pos.mpr hw4_neg).le)] at h1
    have hmul : 2 * M_v ≤ (-omega₄ p s) * Real.sqrt (k : ℝ) :=
      ((div_le_iff₀ (neg_pos.mpr hw4_neg)).mp hrt_gt).trans_eq (mul_comm _ _)
    have hmul_k := mul_le_mul_of_nonneg_right hmul (Real.sqrt_nonneg (k : ℝ))
    have hid_k : (-omega₄ p s) * Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) =
        (-omega₄ p s) * (k : ℝ) := by
      rw [mul_assoc, Real.mul_self_sqrt hk_pos.le]
    rw [hid_k] at hmul_k
    linarith
  have hcomb_GR : fastRFB_G M F p z₀ y₀ w₀ zStar lam s (k + 1) -
        fastRFB_G M F p z₀ y₀ w₀ zStar lam s k ≤
      (4 * (p.c - 1) ^ 2 / (((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1))) * lam ^ 2 *
          ‖fastRFB_z M F p z₀ y₀ w₀ (k + 1) - zStar‖ ^ 2 -
        fastRFB_b M F p z₀ y₀ w₀ zStar lam s delta k := by
    have h1md : 0 ≤ 1 - delta := by linarith
    have hv_bd : (1 - delta) * p.gamma ^ 2 *
          (omega₄ p s * (k : ℝ) + p.c * Real.sqrt (omega₀ s * (k : ℝ) + 2 * omega₆ p) +
            s * omega₆ p) *
          ‖fastRFB_v M F p z₀ y₀ w₀ (k + 1)‖ ^ 2 ≤
        (1 / 2 : ℝ) * (1 - delta) * p.gamma ^ 2 * omega₄ p s * (k : ℝ) *
          ‖fastRFB_v M F p z₀ y₀ w₀ (k + 1)‖ ^ 2 := by
      have h := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left habs_v (mul_nonneg h1md (sq_nonneg p.gamma)))
        (sq_nonneg ‖fastRFB_v M F p z₀ y₀ w₀ (k + 1)‖)
      linarith only [h]
    have hz_bd : 2 * (1 - delta) *
          (omega₃ p lam * (k : ℝ) + Real.sqrt (omega₅ p s * ((k : ℝ) + 1) + omega₇ p s)) *
          ‖fastRFB_z M F p z₀ y₀ w₀ (k + 1) - fastRFB_z M F p z₀ y₀ w₀ k‖ ^ 2 ≤
        (1 - delta) * omega₃ p lam * (k : ℝ) *
          ‖fastRFB_z M F p z₀ y₀ w₀ (k + 1) - fastRFB_z M F p z₀ y₀ w₀ k‖ ^ 2 := by
      have h := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left habs_z (mul_nonneg two_pos.le h1md))
        (sq_nonneg ‖fastRFB_z M F p z₀ y₀ w₀ (k + 1) - fastRFB_z M F p z₀ y₀ w₀ k‖)
      linarith only [h]
    rw [fastRFB_R_def] at hRk_le
    dsimp only [fastRFB_b]
    linarith only [hsub, hRk_le, hv_bd, hz_bd]
  have hquad_k1 : 2 * C₀ < ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1) := by
    have hk1_ge1 : (1 : ℝ) ≤ Real.sqrt ((k : ℝ) + 1) := calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt ((k : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
    have hlt_2C : 2 * C₀ < (k : ℝ) + 1 := by
      have hlt := lt_of_lt_of_le hN_c (Nat.cast_le.mpr (hk₄_c.trans hk))
      linarith
    calc 2 * C₀ < (k : ℝ) + 1 := hlt_2C
      _ ≤ ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1) := le_mul_of_one_le_right hk1_pos.le hk1_ge1
  let den : ℝ := ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1)
  have hden_pos : 0 < den := mul_pos hk1_pos (Real.sqrt_pos.mpr hk1_pos)
  have hden_gt_C₀ : C₀ < den := by dsimp only [den]; linarith
  have hden_sub_pos : 0 < den - C₀ := sub_pos.mpr hden_gt_C₀
  have hhalf_den : den / 2 ≤ den - C₀ := by dsimp only [den] at hquad_k1 ⊢; linarith
  have hd_nn : 0 ≤ C₀ / (den - C₀) := div_nonneg hC₀_pos.le hden_sub_pos.le
  have hrpow : den = ((k : ℝ) + 1) ^ (3 / 2 : ℝ) := by
    dsimp only [den]
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hk1_pos, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hd_le : C₀ / (den - C₀) ≤ 2 * C₀ / ((k : ℝ) + 1) ^ (3 / 2 : ℝ) := by
    rw [← hrpow]
    have h1 : C₀ / (den - C₀) ≤ C₀ / (den / 2) :=
      div_le_div_of_nonneg_left hC₀_pos.le (by positivity) hhalf_den
    have h2 : C₀ / (den / 2) = 2 * C₀ / den := by field_simp
    linarith
  have hC₀_term :
      (4 * (p.c - 1) ^ 2 / den) * lam ^ 2 * ‖fastRFB_z M F p z₀ y₀ w₀ (k + 1) - zStar‖ ^ 2 ≤
        (C₀ / den) * fastRFB_G M F p z₀ y₀ w₀ zStar lam s (k + 1) := by
    have hid : (4 * (p.c - 1) ^ 2 / den) * lam ^ 2 *
          ‖fastRFB_z M F p z₀ y₀ w₀ (k + 1) - zStar‖ ^ 2 =
        (C₀ / den) * (C_x * ‖fastRFB_z M F p z₀ y₀ w₀ (k + 1) - zStar‖ ^ 2) := by
      have hCx_ne : C_x ≠ 0 := hC_x_pos.ne'
      have hden_ne : den ≠ 0 := hden_pos.ne'
      dsimp only [C₀]; field_simp
    rw [hid]
    exact mul_le_mul_of_nonneg_left hCx_le_G_next (div_nonneg hC₀_pos.le hden_pos.le)
  have hmu_ge : 0 ≤ fastRFB_mu p s k := by
    have h1 := hk₂_mu k hk₂
    have h2 : 0 ≤ (1 / 2 : ℝ) * omega₀ s * (1 - 2 * p.gamma * p.L) * (k : ℝ) ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) h0_pos.le)
        p.one_sub_two_mul_gamma_mul_L_pos.le) (sq_nonneg _)
    linarith
  have hb_nn : 0 ≤ fastRFB_b M F p z₀ y₀ w₀ zStar lam s delta k := by
    have hinn := fastRFB_inner_zeroSet_nonneg M p hM hF_mono z₀ y₀ w₀ hzStar
      (k := k + 1) (Nat.le_add_left 1 k)
    rw [add_comm (F _)] at hinn
    have ht1 : 0 ≤ 4 * (p.c - 1) * lam * p.gamma *
        ⟪fastRFB_z M F p z₀ y₀ w₀ (k + 1) - zStar,
          fastRFB_xi M F p z₀ y₀ w₀ (k + 1) + F (fastRFB_z M F p z₀ y₀ w₀ (k + 1))⟫_ℝ :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) p.c_sub_one_pos.le)
        hlam_pos.le) p.gamma_pos.le) hinn
    have ht2 : 0 ≤ fastRFB_mu p s k * p.gamma ^ 2 *
        ‖fastRFB_v M F p z₀ y₀ w₀ (k + 1) - fastRFB_v M F p z₀ y₀ w₀ k‖ ^ 2 :=
      mul_nonneg (mul_nonneg hmu_ge (sq_nonneg _)) (sq_nonneg _)
    have ht3 : 0 ≤ -((1 / 2 : ℝ) * (1 - delta) * p.gamma ^ 2 * omega₄ p s * (k : ℝ) *
        ‖fastRFB_v M F p z₀ y₀ w₀ (k + 1)‖ ^ 2) := by
      have hprod : 0 ≤ (1 / 2 : ℝ) * (1 - delta) * p.gamma ^ 2 * (-omega₄ p s) * (k : ℝ) *
          ‖fastRFB_v M F p z₀ y₀ w₀ (k + 1)‖ ^ 2 :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith))
          (sq_nonneg _)) (by linarith)) hk_pos.le) (sq_nonneg _)
      linarith only [hprod]
    have ht4 : 0 ≤ -((1 - delta) * omega₃ p lam * (k : ℝ) *
        ‖fastRFB_z M F p z₀ y₀ w₀ (k + 1) - fastRFB_z M F p z₀ y₀ w₀ k‖ ^ 2) := by
      have hprod : 0 ≤ (1 - delta) * (-omega₃ p lam) * (k : ℝ) *
          ‖fastRFB_z M F p z₀ y₀ w₀ (k + 1) - fastRFB_z M F p z₀ y₀ w₀ k‖ ^ 2 :=
        mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) hk_pos.le) (sq_nonneg _)
      linarith only [hprod]
    dsimp only [fastRFB_b]
    linarith only [ht1, ht2, ht3, ht4]
  have hfactor : 0 < 1 - C₀ / den := by
    rw [sub_pos, div_lt_one hden_pos]
    exact hden_gt_C₀
  have hinv_id : (1 - C₀ / den)⁻¹ = 1 + C₀ / (den - C₀) := by
    have hden_ne : den ≠ 0 := hden_pos.ne'
    have hsub_ne : den - C₀ ≠ 0 := hden_sub_pos.ne'
    field_simp
    ring
  have hG_rec_pre : (1 - C₀ / den) * fastRFB_G M F p z₀ y₀ w₀ zStar lam s (k + 1) ≤
      fastRFB_G M F p z₀ y₀ w₀ zStar lam s k -
        fastRFB_b M F p z₀ y₀ w₀ zStar lam s delta k := by
    dsimp only [den] at hC₀_term ⊢
    linarith only [hcomb_GR, hC₀_term]
  have hmul_inv := mul_le_mul_of_nonneg_left hG_rec_pre (inv_nonneg.mpr hfactor.le)
  have hleft_eq : (1 - C₀ / den)⁻¹ *
        ((1 - C₀ / den) * fastRFB_G M F p z₀ y₀ w₀ zStar lam s (k + 1)) =
      fastRFB_G M F p z₀ y₀ w₀ zStar lam s (k + 1) := by
    rw [← mul_assoc, inv_mul_cancel₀ hfactor.ne', one_mul]
  rw [hleft_eq, hinv_id] at hmul_inv
  have hright_drop : (1 + C₀ / (den - C₀)) *
        (fastRFB_G M F p z₀ y₀ w₀ zStar lam s k - fastRFB_b M F p z₀ y₀ w₀ zStar lam s delta k) ≤
      (1 + C₀ / (den - C₀)) * fastRFB_G M F p z₀ y₀ w₀ zStar lam s k -
        fastRFB_b M F p z₀ y₀ w₀ zStar lam s delta k := by
    have hb_mul : (1 + C₀ / (den - C₀)) * fastRFB_b M F p z₀ y₀ w₀ zStar lam s delta k ≥
        fastRFB_b M F p z₀ y₀ w₀ zStar lam s delta k :=
      le_mul_of_one_le_left hb_nn (by linarith only [hd_nn])
    linarith only [hb_mul]
  exact ⟨hG_curr_nn, hb_nn, hd_nn, hd_le, hmul_inv.trans hright_drop⟩

private lemma fastRFB_summable_of_quasi_Fej (M : H → Set H) {F : H → H} (p : FastRFBParams)
    (hM : MonotoneOperator.IsMaximalMonotone M)
    (hF_mono : MonotoneOperator.IsSetMonotone (MonotoneOperator.ofFun F))
    (z₀ y₀ w₀ : H) {zStar : H}
    (hzStar : zStar ∈ MonotoneOperator.zeroSet
      (MonotoneOperator.opAdd M (MonotoneOperator.ofFun F)))
    {lam s delta C₀ : ℝ} {k₄ : ℕ}
    (hs0 : 0 < s) (hdelta_lt : delta < 1) (hlam_pos : 0 < lam) (hlam_a1 : lam < p.alpha - 1)
    (h0_pos : 0 < omega₀ s)
    (hk₄_mu : ∀ k : ℕ, k₄ ≤ k →
      (1 / 2 : ℝ) * omega₀ s * (1 - 2 * p.gamma * p.L) * (k : ℝ) ^ 2 ≤ fastRFB_mu p s k)
    (hstep : ∀ k : ℕ, k₄ ≤ k →
      let d_k := C₀ / (((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1) - C₀)
      0 ≤ fastRFB_G M F p z₀ y₀ w₀ zStar lam s k ∧
        0 ≤ fastRFB_b M F p z₀ y₀ w₀ zStar lam s delta k ∧
        0 ≤ d_k ∧
        d_k ≤ 2 * C₀ / ((k : ℝ) + 1) ^ (3 / 2 : ℝ) ∧
        fastRFB_G M F p z₀ y₀ w₀ zStar lam s (k + 1) ≤
          (1 + d_k) * fastRFB_G M F p z₀ y₀ w₀ zStar lam s k -
            fastRFB_b M F p z₀ y₀ w₀ zStar lam s delta k) :
    Summable (fun k : ℕ ↦
        ⟪fastRFB_z M F p z₀ y₀ w₀ k - zStar,
          F (fastRFB_z M F p z₀ y₀ w₀ k) + fastRFB_xi M F p z₀ y₀ w₀ k⟫_ℝ) ∧
      Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 *
        ‖fastRFB_v M F p z₀ y₀ w₀ (k + 1) - fastRFB_v M F p z₀ y₀ w₀ k‖ ^ 2) ∧
      Summable (fun k : ℕ ↦ (k : ℝ) *
        ‖F (fastRFB_w M F p z₀ y₀ w₀ k) + fastRFB_xi M F p z₀ y₀ w₀ (k + 1)‖ ^ 2) ∧
      Summable (fun k : ℕ ↦ (k : ℝ) *
        ‖fastRFB_z M F p z₀ y₀ w₀ (k + 1) - fastRFB_z M F p z₀ y₀ w₀ k‖ ^ 2) ∧
      ∃ l : ℝ, Tendsto (fastRFB_G M F p z₀ y₀ w₀ zStar lam s) atTop (𝓝 l) := by
  have hw3_neg : omega₃ p lam < 0 := omega₃_neg p hlam_a1
  have hw4_neg : omega₄ p s < 0 := omega₄_neg p hs0
  let a_sh : ℕ → ℝ := fun m ↦ fastRFB_G M F p z₀ y₀ w₀ zStar lam s (m + k₄)
  let b_sh : ℕ → ℝ := fun m ↦ fastRFB_b M F p z₀ y₀ w₀ zStar lam s delta (m + k₄)
  let d_sh : ℕ → ℝ := fun m ↦
    C₀ / ((((m + k₄ : ℕ) : ℝ) + 1) * Real.sqrt (((m + k₄ : ℕ) : ℝ) + 1) - C₀)
  have ha_bdd : BddBelow (Set.range a_sh) :=
    ⟨0, by rintro _ ⟨m, rfl⟩; exact (hstep (m + k₄) (Nat.le_add_left k₄ m)).1⟩
  have hb_nn : ∀ m, 0 ≤ b_sh m := fun m ↦ (hstep (m + k₄) (Nat.le_add_left k₄ m)).2.1
  have hd_nn : ∀ m, 0 ≤ d_sh m := fun m ↦ (hstep (m + k₄) (Nat.le_add_left k₄ m)).2.2.1
  have hd_sum : Summable d_sh := by
    have hp_sum : Summable (fun k : ℕ ↦ 1 / ((k : ℝ) ^ (3 / 2 : ℝ))) :=
      Real.summable_one_div_nat_rpow.mpr (by norm_num)
    have hshift : Summable (fun m : ℕ ↦ (2 * C₀) / (((m + k₄ + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))) := by
      have h1 := ((summable_nat_add_iff (k₄ + 1)).mpr hp_sum).mul_left (2 * C₀)
      refine h1.congr fun m ↦ ?_
      have heq : m + (k₄ + 1) = m + k₄ + 1 := by ring
      rw [heq, mul_one_div]
    refine Summable.of_nonneg_of_le hd_nn (fun m ↦ ?_) hshift
    have hle := (hstep (m + k₄) (Nat.le_add_left k₄ m)).2.2.2.1
    have hcast : ((m + k₄ + 1 : ℕ) : ℝ) = ((m + k₄ : ℕ) : ℝ) + 1 := by push_cast; ring
    simpa only [d_sh, hcast] using hle
  have hrec : ∀ m, a_sh (m + 1) ≤ (1 + d_sh m) * a_sh m - b_sh m := fun m ↦ by
    have h := (hstep (m + k₄) (Nat.le_add_left k₄ m)).2.2.2.2
    simpa only [a_sh, b_sh, d_sh, Nat.add_right_comm] using h
  obtain ⟨hb_sum, l, hl_lim⟩ := lem_quasi_Fej ha_bdd hb_nn hd_nn hd_sum hrec
  have hl_G : Tendsto (fastRFB_G M F p z₀ y₀ w₀ zStar lam s) atTop (𝓝 l) := by
    rw [← tendsto_add_atTop_iff_nat k₄]
    exact hl_lim
  have hb_pieces : ∀ m : ℕ,
      let mk := m + k₄
      0 ≤ 4 * (p.c - 1) * lam * p.gamma *
          ⟪fastRFB_z M F p z₀ y₀ w₀ (mk + 1) - zStar,
            F (fastRFB_z M F p z₀ y₀ w₀ (mk + 1)) + fastRFB_xi M F p z₀ y₀ w₀ (mk + 1)⟫_ℝ ∧
      (1 / 2 : ℝ) * omega₀ s * (1 - 2 * p.gamma * p.L) * p.gamma ^ 2 * ((mk : ℝ) ^ 2 *
          ‖fastRFB_v M F p z₀ y₀ w₀ (mk + 1) - fastRFB_v M F p z₀ y₀ w₀ mk‖ ^ 2) ≤
        fastRFB_mu p s mk * p.gamma ^ 2 *
          ‖fastRFB_v M F p z₀ y₀ w₀ (mk + 1) - fastRFB_v M F p z₀ y₀ w₀ mk‖ ^ 2 ∧
      0 ≤ -((1 / 2 : ℝ) * (1 - delta) * p.gamma ^ 2 * omega₄ p s * (mk : ℝ) *
          ‖fastRFB_v M F p z₀ y₀ w₀ (mk + 1)‖ ^ 2) ∧
      0 ≤ -((1 - delta) * omega₃ p lam * (mk : ℝ) *
          ‖fastRFB_z M F p z₀ y₀ w₀ (mk + 1) - fastRFB_z M F p z₀ y₀ w₀ mk‖ ^ 2) := by
    intro m
    have hinn := fastRFB_inner_zeroSet_nonneg M p hM hF_mono z₀ y₀ w₀ hzStar
      (k := m + k₄ + 1) (Nat.le_add_left 1 (m + k₄))
    have ht1 : 0 ≤ 4 * (p.c - 1) * lam * p.gamma *
        ⟪fastRFB_z M F p z₀ y₀ w₀ (m + k₄ + 1) - zStar,
          F (fastRFB_z M F p z₀ y₀ w₀ (m + k₄ + 1)) +
            fastRFB_xi M F p z₀ y₀ w₀ (m + k₄ + 1)⟫_ℝ :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) p.c_sub_one_pos.le)
        hlam_pos.le) p.gamma_pos.le) hinn
    have hmu_bd := hk₄_mu (m + k₄) (Nat.le_add_left k₄ m)
    have ht2 : (1 / 2 : ℝ) * omega₀ s * (1 - 2 * p.gamma * p.L) * p.gamma ^ 2 *
          (((m + k₄ : ℕ) : ℝ) ^ 2 *
            ‖fastRFB_v M F p z₀ y₀ w₀ (m + k₄ + 1) - fastRFB_v M F p z₀ y₀ w₀ (m + k₄)‖ ^ 2) ≤
        fastRFB_mu p s (m + k₄) * p.gamma ^ 2 *
          ‖fastRFB_v M F p z₀ y₀ w₀ (m + k₄ + 1) - fastRFB_v M F p z₀ y₀ w₀ (m + k₄)‖ ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_right hmu_bd (sq_nonneg p.gamma)
      have h2 := mul_le_mul_of_nonneg_right h1
        (sq_nonneg ‖fastRFB_v M F p z₀ y₀ w₀ (m + k₄ + 1) - fastRFB_v M F p z₀ y₀ w₀ (m + k₄)‖)
      linarith only [h2]
    have ht3 : 0 ≤ -((1 / 2 : ℝ) * (1 - delta) * p.gamma ^ 2 * omega₄ p s *
        ((m + k₄ : ℕ) : ℝ) * ‖fastRFB_v M F p z₀ y₀ w₀ (m + k₄ + 1)‖ ^ 2) := by
      have hprod : 0 ≤ (1 / 2 : ℝ) * (1 - delta) * p.gamma ^ 2 * (-omega₄ p s) *
          ((m + k₄ : ℕ) : ℝ) * ‖fastRFB_v M F p z₀ y₀ w₀ (m + k₄ + 1)‖ ^ 2 :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by linarith))
          (sq_nonneg _)) (by linarith)) (Nat.cast_nonneg _)) (sq_nonneg _)
      linarith only [hprod]
    have ht4 : 0 ≤ -((1 - delta) * omega₃ p lam * ((m + k₄ : ℕ) : ℝ) *
        ‖fastRFB_z M F p z₀ y₀ w₀ (m + k₄ + 1) - fastRFB_z M F p z₀ y₀ w₀ (m + k₄)‖ ^ 2) := by
      have hprod : 0 ≤ (1 - delta) * (-omega₃ p lam) * ((m + k₄ : ℕ) : ℝ) *
          ‖fastRFB_z M F p z₀ y₀ w₀ (m + k₄ + 1) - fastRFB_z M F p z₀ y₀ w₀ (m + k₄)‖ ^ 2 :=
        mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith))
          (Nat.cast_nonneg _)) (sq_nonneg _)
      linarith only [hprod]
    exact ⟨ht1, ht2, ht3, ht4⟩
  have hsum_inn : Summable (fun k : ℕ ↦
      ⟪fastRFB_z M F p z₀ y₀ w₀ k - zStar,
        F (fastRFB_z M F p z₀ y₀ w₀ k) + fastRFB_xi M F p z₀ y₀ w₀ k⟫_ℝ) := by
    have hc : 0 < 4 * (p.c - 1) * lam * p.gamma :=
      mul_pos (mul_pos (mul_pos (by positivity) p.c_sub_one_pos) hlam_pos) p.gamma_pos
    have hs_scaled : Summable (fun m : ℕ ↦ 4 * (p.c - 1) * lam * p.gamma *
        ⟪fastRFB_z M F p z₀ y₀ w₀ (m + k₄ + 1) - zStar,
          F (fastRFB_z M F p z₀ y₀ w₀ (m + k₄ + 1)) +
            fastRFB_xi M F p z₀ y₀ w₀ (m + k₄ + 1)⟫_ℝ) := by
      refine Summable.of_nonneg_of_le (fun m ↦ (hb_pieces m).1) (fun m ↦ ?_) hb_sum
      have ⟨_, ht2, ht3, ht4⟩ := hb_pieces m
      have hmu0 : 0 ≤ (1 / 2 : ℝ) * omega₀ s * (1 - 2 * p.gamma * p.L) * p.gamma ^ 2 *
          (((m + k₄ : ℕ) : ℝ) ^ 2 *
            ‖fastRFB_v M F p z₀ y₀ w₀ (m + k₄ + 1) - fastRFB_v M F p z₀ y₀ w₀ (m + k₄)‖ ^ 2) :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) h0_pos.le)
          p.one_sub_two_mul_gamma_mul_L_pos.le) (sq_nonneg _))
          (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      dsimp only [b_sh, fastRFB_b]
      rw [add_comm (fastRFB_xi _ _ _ _ _ _ _)]
      linarith only [ht2, ht3, ht4, hmu0]
    rw [← summable_nat_add_iff (k₄ + 1)]
    have h1 := hs_scaled.mul_left (4 * (p.c - 1) * lam * p.gamma)⁻¹
    simp only [inv_mul_cancel_left₀ hc.ne'] at h1
    exact h1.congr fun m ↦ by simp only [Nat.add_assoc]
  have hsum_dv : Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 *
      ‖fastRFB_v M F p z₀ y₀ w₀ (k + 1) - fastRFB_v M F p z₀ y₀ w₀ k‖ ^ 2) := by
    let c_mu : ℝ := (1 / 2 : ℝ) * omega₀ s * (1 - 2 * p.gamma * p.L) * p.gamma ^ 2
    have hc_mu : 0 < c_mu :=
      mul_pos (mul_pos (mul_pos (by positivity) h0_pos) p.one_sub_two_mul_gamma_mul_L_pos)
        (sq_pos_of_pos p.gamma_pos)
    have hs_scaled : Summable (fun m : ℕ ↦ c_mu * (((m + k₄ : ℕ) : ℝ) ^ 2 *
        ‖fastRFB_v M F p z₀ y₀ w₀ (m + k₄ + 1) - fastRFB_v M F p z₀ y₀ w₀ (m + k₄)‖ ^ 2)) := by
      refine Summable.of_nonneg_of_le
        (fun m ↦ mul_nonneg hc_mu.le (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
        (fun m ↦ ?_) hb_sum
      have ⟨ht1, ht2, ht3, ht4⟩ := hb_pieces m
      dsimp only [b_sh, fastRFB_b, c_mu] at ht2 ⊢
      rw [add_comm (F _)] at ht1
      linarith only [ht1, ht2, ht3, ht4]
    rw [← summable_nat_add_iff k₄]
    simpa only [inv_mul_cancel_left₀ hc_mu.ne'] using hs_scaled.mul_left c_mu⁻¹
  have hsum_v : Summable (fun k : ℕ ↦ (k : ℝ) *
      ‖F (fastRFB_w M F p z₀ y₀ w₀ k) + fastRFB_xi M F p z₀ y₀ w₀ (k + 1)‖ ^ 2) := by
    let c_v : ℝ := -(1 / 2 : ℝ) * (1 - delta) * p.gamma ^ 2 * omega₄ p s
    have hc_v : 0 < c_v := by
      have hcv_eq : c_v = (1 / 2 : ℝ) * (1 - delta) * p.gamma ^ 2 * (-omega₄ p s) := by
        dsimp only [c_v]; ring
      rw [hcv_eq]
      exact mul_pos (mul_pos (mul_pos (by positivity) (by linarith)) (sq_pos_of_pos p.gamma_pos))
        (by linarith)
    have hs_scaled : Summable (fun m : ℕ ↦ c_v * (((m + k₄ : ℕ) : ℝ) *
        ‖fastRFB_v M F p z₀ y₀ w₀ (m + k₄ + 1)‖ ^ 2)) := by
      refine Summable.of_nonneg_of_le
        (fun m ↦ mul_nonneg hc_v.le (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)))
        (fun m ↦ ?_) hb_sum
      have ⟨ht1, ht2, _, ht4⟩ := hb_pieces m
      have hmu0 : 0 ≤ (1 / 2 : ℝ) * omega₀ s * (1 - 2 * p.gamma * p.L) * p.gamma ^ 2 *
          (((m + k₄ : ℕ) : ℝ) ^ 2 *
            ‖fastRFB_v M F p z₀ y₀ w₀ (m + k₄ + 1) - fastRFB_v M F p z₀ y₀ w₀ (m + k₄)‖ ^ 2) :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) h0_pos.le)
          p.one_sub_two_mul_gamma_mul_L_pos.le) (sq_nonneg _))
          (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      dsimp only [b_sh, fastRFB_b, c_v]
      rw [add_comm (F _)] at ht1
      linarith only [ht1, ht2, ht4, hmu0]
    have hsum_v_base : Summable (fun k : ℕ ↦ (k : ℝ) * ‖fastRFB_v M F p z₀ y₀ w₀ (k + 1)‖ ^ 2) := by
      rw [← summable_nat_add_iff k₄]
      simpa only [inv_mul_cancel_left₀ hc_v.ne'] using hs_scaled.mul_left c_v⁻¹
    exact hsum_v_base.congr fun k ↦ by rw [fastRFB_v_succ]
  have hsum_dz : Summable (fun k : ℕ ↦ (k : ℝ) *
      ‖fastRFB_z M F p z₀ y₀ w₀ (k + 1) - fastRFB_z M F p z₀ y₀ w₀ k‖ ^ 2) := by
    let c_z : ℝ := -(1 - delta) * omega₃ p lam
    have hc_z : 0 < c_z := by
      have hcz_eq : c_z = (1 - delta) * (-omega₃ p lam) := by dsimp only [c_z]; ring
      rw [hcz_eq]
      exact mul_pos (by linarith) (by linarith)
    have hs_scaled : Summable (fun m : ℕ ↦ c_z * (((m + k₄ : ℕ) : ℝ) *
        ‖fastRFB_z M F p z₀ y₀ w₀ (m + k₄ + 1) - fastRFB_z M F p z₀ y₀ w₀ (m + k₄)‖ ^ 2)) := by
      refine Summable.of_nonneg_of_le
        (fun m ↦ mul_nonneg hc_z.le (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)))
        (fun m ↦ ?_) hb_sum
      have ⟨ht1, ht2, ht3, _⟩ := hb_pieces m
      have hmu0 : 0 ≤ (1 / 2 : ℝ) * omega₀ s * (1 - 2 * p.gamma * p.L) * p.gamma ^ 2 *
          (((m + k₄ : ℕ) : ℝ) ^ 2 *
            ‖fastRFB_v M F p z₀ y₀ w₀ (m + k₄ + 1) - fastRFB_v M F p z₀ y₀ w₀ (m + k₄)‖ ^ 2) :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) h0_pos.le)
          p.one_sub_two_mul_gamma_mul_L_pos.le) (sq_nonneg _))
          (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      dsimp only [b_sh, fastRFB_b, c_z]
      rw [add_comm (F _)] at ht1
      linarith
    rw [← summable_nat_add_iff k₄]
    simpa only [inv_mul_cancel_left₀ hc_z.ne'] using hs_scaled.mul_left c_z⁻¹
  exact ⟨hsum_inn, hsum_dv, hsum_v, hsum_dz, l, hl_G⟩

omit [CompleteSpace H] in
private lemma fastRFB_tendsto_E_of_G (M : H → Set H) {F : H → H} (p : FastRFBParams)
    (hF_lip : ∀ x y : H, ‖F x - F y‖ ≤ p.L * ‖x - y‖)
    (z₀ y₀ w₀ zStar : H) {lam s l : ℝ} (hlam_pos : 0 < lam) (hlam_cap : lam < s * p.alpha / 4)
    (hs1 : 1 < s) (hs2 : s < 2)
    (hl_G : Tendsto (fastRFB_G M F p z₀ y₀ w₀ zStar lam s) atTop (𝓝 l))
    (hsum_dv : Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 *
      ‖fastRFB_v M F p z₀ y₀ w₀ (k + 1) - fastRFB_v M F p z₀ y₀ w₀ k‖ ^ 2)) :
    Tendsto (fastRFB_E M F p z₀ y₀ w₀ zStar lam s) atTop (𝓝 l) := by
  have hs0 : 0 < s := by linarith
  have h0_pos : 0 < omega₀ s := omega₀_pos hs2
  have hCx_pos : 0 < 2 * lam * (p.alpha - 1 - 4 * (p.alpha - 1) / (s * p.alpha) * lam) := by
    have hcoef_pos : 0 < 4 * (p.alpha - 1) / (s * p.alpha) :=
      div_pos (mul_pos (by norm_num) p.alpha_sub_one_pos) (mul_pos hs0 p.alpha_pos)
    have hmul : 4 * (p.alpha - 1) / (s * p.alpha) * lam <
        4 * (p.alpha - 1) / (s * p.alpha) * (s * p.alpha / 4) :=
      mul_lt_mul_of_pos_left hlam_cap hcoef_pos
    have hid : 4 * (p.alpha - 1) / (s * p.alpha) * (s * p.alpha / 4) = p.alpha - 1 := by
      have hs_ne : s ≠ 0 := hs0.ne'
      have ha_ne : p.alpha ≠ 0 := p.alpha_ne_zero
      field_simp
    exact mul_pos (mul_pos two_pos hlam_pos) (by linarith)
  obtain ⟨k₁, _, hk₁_bd⟩ := fastRFB_G_lower_bound M p hF_lip z₀ y₀ w₀ zStar hlam_pos.le hs1 hs2
  have hbdd_G : ∃ M_G : ℝ, ∀ k, k₁ ≤ k → fastRFB_G M F p z₀ y₀ w₀ zStar lam s k ≤ M_G := by
    have hev := (tendsto_order.mp hl_G).2 (l + 1) (by linarith)
    rw [eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    let M₀ : ℝ := (Finset.range (max k₁ N)).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩
      (fun (k : ℕ) ↦ fastRFB_G M F p z₀ y₀ w₀ zStar lam s k)
    refine ⟨max (l + 1) M₀, fun k _ ↦ ?_⟩
    by_cases hkn : N ≤ k
    · exact le_trans (hN k hkn).le (le_max_left _ _)
    · have hk_lt : k < max k₁ N := lt_of_lt_of_le (Nat.lt_of_not_le hkn) (le_max_right _ _)
      exact le_trans (Finset.le_sup' (fun (j : ℕ) ↦ fastRFB_G M F p z₀ y₀ w₀ zStar lam s j)
        (Finset.mem_range.mpr hk_lt)) (le_max_right _ _)
  obtain ⟨M_G, hM_G⟩ := hbdd_G
  let C₂ : ℝ := Real.sqrt (4 * s / omega₀ s ^ 2 * max M_G 0)
  have hdz_bd : ∀ k : ℕ, k₁ ≤ k →
      (k : ℝ) * ‖fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1)‖ ≤ C₂ := fun k hk ↦
    (fastRFB_G_terms_of_le M F p z₀ y₀ w₀ zStar hs0 hs2 hCx_pos.le (hk₁_bd k hk)
      ((hM_G k hk).trans (le_max_left _ _))).2.2.1
  have hdv_zero : Tendsto (fun k : ℕ ↦ (k : ℝ) *
      ‖fastRFB_v M F p z₀ y₀ w₀ k - fastRFB_v M F p z₀ y₀ w₀ (k - 1)‖) atTop (𝓝 0) := by
    have hdv_base := fastRFB_tendsto_mul_zero_of_summable_sq (fun _ ↦ norm_nonneg _) hsum_dv
    have hdv_succ : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) *
        ‖fastRFB_v M F p z₀ y₀ w₀ (k + 1) - fastRFB_v M F p z₀ y₀ w₀ k‖) atTop (𝓝 0) := by
      have hratio : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) / (k : ℝ)) atTop (𝓝 1) := by
        have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) + 1 / (k : ℝ)) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
        rw [add_zero] at h1
        refine h1.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with k hk
        have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast; field_simp
      have hmul := hratio.mul hdv_base
      rw [one_mul] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
    rw [← tendsto_add_atTop_iff_nat 1]
    exact hdv_succ.congr fun k ↦ by simp only [Nat.add_sub_cancel]
  have hdv_sq_zero : Tendsto (fun k : ℕ ↦
      p.gamma ^ 3 * p.L * ((2 - s) * (k : ℝ) + 2 * (p.alpha - p.c)) *
        ((k : ℝ) + p.alpha - p.c +
          p.c * p.gamma * p.L * Real.sqrt ((2 - s) * (k : ℝ) + 2 * (p.alpha - p.c))) *
        ‖fastRFB_v M F p z₀ y₀ w₀ k - fastRFB_v M F p z₀ y₀ w₀ (k - 1)‖ ^ 2) atTop (𝓝 0) := by
    have hsq_lim : Tendsto (fun k : ℕ ↦ ((k : ℝ) *
        ‖fastRFB_v M F p z₀ y₀ w₀ k - fastRFB_v M F p z₀ y₀ w₀ (k - 1)‖) ^ 2) atTop (𝓝 0) := by
      simpa using hdv_zero.pow 2
    let M_dv : ℝ := p.gamma ^ 3 * p.L * (omega₀ s + 2 * omega₆ p) *
      (1 + p.alpha + p.c * p.gamma * p.L * Real.sqrt (omega₀ s + 2 * omega₆ p))
    have hmul_lim : Tendsto (fun k : ℕ ↦ M_dv * ((k : ℝ) *
        ‖fastRFB_v M F p z₀ y₀ w₀ k - fastRFB_v M F p z₀ y₀ w₀ (k - 1)‖) ^ 2) atTop (𝓝 0) := by
      simpa using hsq_lim.const_mul M_dv
    refine squeeze_zero' (Eventually.of_forall fun k ↦ ?_) ?_ hmul_lim
    · have hpos : 0 ≤ (2 - s) * (k : ℝ) + 2 * (p.alpha - p.c) := by
        rw [← omega₀_def, ← omega₆_def]; exact (omega₀_mul_add_two_omega₆_pos p hs2 k).le
      have hpos2 : 0 ≤ (k : ℝ) + p.alpha - p.c +
          p.c * p.gamma * p.L * Real.sqrt ((2 - s) * (k : ℝ) + 2 * (p.alpha - p.c)) := by
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        have hac : 0 ≤ p.alpha - p.c := p.alpha_sub_c_pos.le
        have hrt : 0 ≤ p.c * p.gamma * p.L *
            Real.sqrt ((2 - s) * (k : ℝ) + 2 * (p.alpha - p.c)) :=
          mul_nonneg (mul_nonneg (mul_nonneg p.c_pos.le p.gamma_pos.le) p.L_pos.le)
            (Real.sqrt_nonneg _)
        linarith
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg p.gamma_pos.le 3)
        p.L_pos.le) hpos) hpos2) (sq_nonneg _)
    · filter_upwards [eventually_ge_atTop 1] with k hk
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have h1 : (2 - s) * (k : ℝ) + 2 * (p.alpha - p.c) ≤
          (omega₀ s + 2 * omega₆ p) * (k : ℝ) := by
        rw [omega₀_def, omega₆_def]
        have h2s_le : 2 - s ≤ (2 - s) * (k : ℝ) := le_mul_of_one_le_right (by linarith) hk1
        have h6_le : 2 * (p.alpha - p.c) ≤ 2 * (p.alpha - p.c) * (k : ℝ) :=
          le_mul_of_one_le_right (by linarith [p.alpha_sub_c_pos]) hk1
        linarith
      have h06_nn : 0 ≤ omega₀ s + 2 * omega₆ p := by linarith [h0_pos, omega₆_pos p]
      have hrt_le : Real.sqrt ((2 - s) * (k : ℝ) + 2 * (p.alpha - p.c)) ≤
          Real.sqrt (omega₀ s + 2 * omega₆ p) * (k : ℝ) := by
        have hrt1 : Real.sqrt ((2 - s) * (k : ℝ) + 2 * (p.alpha - p.c)) ≤
            Real.sqrt (omega₀ s + 2 * omega₆ p) * Real.sqrt (k : ℝ) := by
          rw [← Real.sqrt_mul h06_nn]; exact Real.sqrt_le_sqrt h1
        have hrt_k : Real.sqrt (k : ℝ) ≤ (k : ℝ) := by
          have h' : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k : ℝ) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith)
          rwa [Real.sqrt_sq (Nat.cast_nonneg k)] at h'
        exact hrt1.trans (mul_le_mul_of_nonneg_left hrt_k (Real.sqrt_nonneg _))
      have hcgl : 0 ≤ p.c * p.gamma * p.L :=
        mul_nonneg (mul_nonneg p.c_pos.le p.gamma_pos.le) p.L_pos.le
      have h2 : (k : ℝ) + p.alpha - p.c +
            p.c * p.gamma * p.L * Real.sqrt ((2 - s) * (k : ℝ) + 2 * (p.alpha - p.c)) ≤
          (1 + p.alpha + p.c * p.gamma * p.L * Real.sqrt (omega₀ s + 2 * omega₆ p)) * (k : ℝ) := by
        have ha_le : p.alpha - p.c ≤ p.alpha * (k : ℝ) := by
          have := le_mul_of_one_le_right p.alpha_pos.le hk1
          linarith [p.c_pos]
        have h3 := mul_le_mul_of_nonneg_left hrt_le hcgl
        linarith
      have h2_nn : 0 ≤ (k : ℝ) + p.alpha - p.c +
          p.c * p.gamma * p.L * Real.sqrt ((2 - s) * (k : ℝ) + 2 * (p.alpha - p.c)) :=
        add_nonneg (by linarith [p.alpha_sub_c_pos]) (mul_nonneg hcgl (Real.sqrt_nonneg _))
      have hprod := mul_le_mul h1 h2 h2_nn (mul_nonneg h06_nn (Nat.cast_nonneg k))
      have h3 := mul_le_mul_of_nonneg_left hprod
        (mul_nonneg (pow_nonneg p.gamma_pos.le 3) p.L_pos.le)
      have h4 := mul_le_mul_of_nonneg_right h3
        (sq_nonneg ‖fastRFB_v M F p z₀ y₀ w₀ k - fastRFB_v M F p z₀ y₀ w₀ (k - 1)‖)
      dsimp only [M_dv]
      linarith [show ((k : ℝ) *
          ‖fastRFB_v M F p z₀ y₀ w₀ k - fastRFB_v M F p z₀ y₀ w₀ (k - 1)‖) ^ 2 =
        (k : ℝ) ^ 2 *
          ‖fastRFB_v M F p z₀ y₀ w₀ k - fastRFB_v M F p z₀ y₀ w₀ (k - 1)‖ ^ 2 by ring]
  have hinn_zero : Tendsto (fun k : ℕ ↦
      2 * p.gamma * ((2 - s) * (k : ℝ) + 2 * (p.alpha - p.c)) * (k : ℝ) *
        ⟪fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1),
          F (fastRFB_z M F p z₀ y₀ w₀ k) - F (fastRFB_w M F p z₀ y₀ w₀ (k - 1))⟫_ℝ)
      atTop (𝓝 0) := by
    let M_inn : ℝ := 2 * p.gamma * (omega₀ s + 2 * omega₆ p) * max C₂ 0
    have hmul_lim : Tendsto (fun k : ℕ ↦ M_inn * ((k : ℝ) *
        ‖fastRFB_v M F p z₀ y₀ w₀ k - fastRFB_v M F p z₀ y₀ w₀ (k - 1)‖)) atTop (𝓝 0) := by
      simpa using hdv_zero.const_mul M_inn
    refine squeeze_zero_norm' ?_ hmul_lim
    filter_upwards [eventually_ge_atTop (max k₁ 2)] with k hk
    have hk1 : k₁ ≤ k := (le_max_left k₁ 2).trans hk
    have hk_ge2 : 2 ≤ k := (le_max_right k₁ 2).trans hk
    have hk_ge1_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_trans (by decide : 1 ≤ 2) hk_ge2
    have hlip_prev : ‖F (fastRFB_z M F p z₀ y₀ w₀ k) - F (fastRFB_w M F p z₀ y₀ w₀ (k - 1))‖ ≤
        ‖fastRFB_v M F p z₀ y₀ w₀ k - fastRFB_v M F p z₀ y₀ w₀ (k - 1)‖ := by
      rcases k with _ | _ | m
      · exact absurd hk_ge2 (by omega)
      · exact absurd hk_ge2 (by omega)
      · simpa only [Nat.succ_sub_one, fastRFB_xi_add_F_sub_v] using
          fastRFB_lip_bound M p hF_lip z₀ y₀ w₀ (Nat.le_add_left 1 m)
    have hpos : 0 ≤ (2 - s) * (k : ℝ) + 2 * (p.alpha - p.c) := by
      rw [← omega₀_def, ← omega₆_def]; exact (omega₀_mul_add_two_omega₆_pos p hs2 k).le
    have h1 : (2 - s) * (k : ℝ) + 2 * (p.alpha - p.c) ≤ (omega₀ s + 2 * omega₆ p) * (k : ℝ) := by
      rw [omega₀_def, omega₆_def]
      have h2s_le : 2 - s ≤ (2 - s) * (k : ℝ) := le_mul_of_one_le_right (by linarith) hk_ge1_r
      have h6_le : 2 * (p.alpha - p.c) ≤ 2 * (p.alpha - p.c) * (k : ℝ) :=
        le_mul_of_one_le_right (by linarith [p.alpha_sub_c_pos]) hk_ge1_r
      linarith
    have h06_nn : 0 ≤ omega₀ s + 2 * omega₆ p := by linarith [h0_pos, omega₆_pos p]
    have h2g_nn : 0 ≤ 2 * p.gamma := mul_nonneg two_pos.le p.gamma_pos.le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg h2g_nn hpos)
      (Nat.cast_nonneg k))]
    calc 2 * p.gamma * ((2 - s) * (k : ℝ) + 2 * (p.alpha - p.c)) * (k : ℝ) *
          |⟪fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1),
            F (fastRFB_z M F p z₀ y₀ w₀ k) - F (fastRFB_w M F p z₀ y₀ w₀ (k - 1))⟫_ℝ|
        ≤ 2 * p.gamma * ((omega₀ s + 2 * omega₆ p) * (k : ℝ)) * (k : ℝ) *
            (‖fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1)‖ *
              ‖F (fastRFB_z M F p z₀ y₀ w₀ k) - F (fastRFB_w M F p z₀ y₀ w₀ (k - 1))‖) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h1 h2g_nn) (Nat.cast_nonneg k)
          · exact abs_real_inner_le_norm _ _
          · exact abs_nonneg _
          · exact (mul_nonneg (mul_nonneg (mul_nonneg h2g_nn
              (mul_nonneg h06_nn (Nat.cast_nonneg k))) (Nat.cast_nonneg k)) zero_le_one).trans_eq
              (mul_one _)
      _ ≤ 2 * p.gamma * ((omega₀ s + 2 * omega₆ p) * (k : ℝ)) * (k : ℝ) *
            (‖fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1)‖ *
              ‖fastRFB_v M F p z₀ y₀ w₀ k - fastRFB_v M F p z₀ y₀ w₀ (k - 1)‖) := by
          apply mul_le_mul_of_nonneg_left
          · exact mul_le_mul_of_nonneg_left hlip_prev (norm_nonneg _)
          · exact mul_nonneg (mul_nonneg h2g_nn (mul_nonneg h06_nn (Nat.cast_nonneg k)))
              (Nat.cast_nonneg k)
      _ = 2 * p.gamma * (omega₀ s + 2 * omega₆ p) *
            ((k : ℝ) * ‖fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1)‖) *
            ((k : ℝ) * ‖fastRFB_v M F p z₀ y₀ w₀ k - fastRFB_v M F p z₀ y₀ w₀ (k - 1)‖) := by ring
      _ ≤ 2 * p.gamma * (omega₀ s + 2 * omega₆ p) * max C₂ 0 *
            ((k : ℝ) * ‖fastRFB_v M F p z₀ y₀ w₀ k - fastRFB_v M F p z₀ y₀ w₀ (k - 1)‖) := by
          apply mul_le_mul_of_nonneg_right
          · exact mul_le_mul_of_nonneg_left ((hdz_bd k hk1).trans (le_max_left _ _))
              (mul_nonneg h2g_nn h06_nn)
          · exact mul_nonneg (Nat.cast_nonneg k) (norm_nonneg _)
  have hE_eq : ∀ k : ℕ, fastRFB_E M F p z₀ y₀ w₀ zStar lam s k =
      fastRFB_G M F p z₀ y₀ w₀ zStar lam s k +
        2 * p.gamma * ((2 - s) * (k : ℝ) + 2 * (p.alpha - p.c)) * (k : ℝ) *
          ⟪fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1),
            F (fastRFB_z M F p z₀ y₀ w₀ k) - F (fastRFB_w M F p z₀ y₀ w₀ (k - 1))⟫_ℝ -
        p.gamma ^ 3 * p.L * ((2 - s) * (k : ℝ) + 2 * (p.alpha - p.c)) *
          ((k : ℝ) + p.alpha - p.c +
            p.c * p.gamma * p.L * Real.sqrt ((2 - s) * (k : ℝ) + 2 * (p.alpha - p.c))) *
          ‖fastRFB_v M F p z₀ y₀ w₀ k - fastRFB_v M F p z₀ y₀ w₀ (k - 1)‖ ^ 2 := fun k ↦ by
    rw [fastRFB_G_def]; ring
  simpa only [add_zero, sub_zero] using (hl_G.add hinn_zero).sub hdv_sq_zero |>.congr
    fun k ↦ (hE_eq k).symm

private lemma fastRFB_lyapunov_package (M : H → Set H) {F : H → H} (p : FastRFBParams)
    (hM : MonotoneOperator.IsMaximalMonotone M)
    (hF_mono : MonotoneOperator.IsSetMonotone (MonotoneOperator.ofFun F))
    (hF_lip : ∀ x y : H, ‖F x - F y‖ ≤ p.L * ‖x - y‖)
    (z₀ y₀ w₀ : H) {zStar : H}
    (hzStar : zStar ∈ MonotoneOperator.zeroSet
      (MonotoneOperator.opAdd M (MonotoneOperator.ofFun F)))
    {s : ℝ} (hs1 : 1 + p.alpha / (4 * p.c - p.alpha) < s) (hs2 : s < 2) :
    ∃ lamLo lamHi : ℝ, 0 ≤ lamLo ∧ lamLo < lamHi ∧ lamHi ≤ s * p.alpha / 4 ∧
      lamHi < p.alpha - 1 ∧
      ∀ lam : ℝ, lamLo < lam → lam < lamHi →
        (Summable (fun k : ℕ ↦
            ⟪fastRFB_z M F p z₀ y₀ w₀ k - zStar,
              F (fastRFB_z M F p z₀ y₀ w₀ k) + fastRFB_xi M F p z₀ y₀ w₀ k⟫_ℝ) ∧
          Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 *
            ‖fastRFB_v M F p z₀ y₀ w₀ (k + 1) - fastRFB_v M F p z₀ y₀ w₀ k‖ ^ 2) ∧
          Summable (fun k : ℕ ↦ (k : ℝ) *
            ‖F (fastRFB_w M F p z₀ y₀ w₀ k) + fastRFB_xi M F p z₀ y₀ w₀ (k + 1)‖ ^ 2) ∧
          Summable (fun k : ℕ ↦ (k : ℝ) *
            ‖fastRFB_z M F p z₀ y₀ w₀ (k + 1) - fastRFB_z M F p z₀ y₀ w₀ k‖ ^ 2) ∧
          (∃ l : ℝ,
            Tendsto (fastRFB_G M F p z₀ y₀ w₀ zStar lam s) atTop (𝓝 l) ∧
            Tendsto (fastRFB_E M F p z₀ y₀ w₀ zStar lam s) atTop (𝓝 l)) ∧
          (∃ k₁ : ℕ, 2 ≤ k₁ ∧ ∀ k : ℕ, k₁ ≤ k →
            omega₀ s / (4 * s) *
                ‖(4 * lam) • (fastRFB_z M F p z₀ y₀ w₀ k - zStar) +
                  (2 * (k : ℝ)) •
                    (fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1)) +
                  (2 * s * p.gamma * (k : ℝ)) • fastRFB_v M F p z₀ y₀ w₀ k‖ ^ 2 +
              omega₀ s ^ 2 / (4 * s) * (k : ℝ) ^ 2 *
                ‖fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1)‖ ^ 2 +
              2 * lam * (p.alpha - 1 - 4 * (p.alpha - 1) / (s * p.alpha) * lam) *
                ‖fastRFB_z M F p z₀ y₀ w₀ k - zStar‖ ^ 2 ≤
              fastRFB_G M F p z₀ y₀ w₀ zStar lam s k)) := by
  have hs0 : 0 < s := by
    have hdiv : 0 < p.alpha / (4 * p.c - p.alpha) := div_pos p.alpha_pos p.four_mul_c_sub_alpha_pos
    linarith
  have hs_gt1 : 1 < s := by
    have hdiv : 0 < p.alpha / (4 * p.c - p.alpha) := div_pos p.alpha_pos p.four_mul_c_sub_alpha_pos
    linarith
  obtain ⟨delta, hdelta1, hdelta2, hdelta_lt, hdelta_pos⟩ := fastRFB_exists_delta p hs1 hs2
  obtain ⟨lamLo, lamHi, hlamLo_nn, hlam_lt, hlamHi_cap, hlamHi_a1, hR⟩ :=
    fastRFB_exists_lambda_bounds_and_R_nonpos M F p z₀ y₀ w₀ hs1 hs2 hdelta1 hdelta2 hdelta_lt
  refine ⟨lamLo, lamHi, hlamLo_nn, hlam_lt, hlamHi_cap, hlamHi_a1, fun lam hlam_lo hlam_hi ↦ ?_⟩
  have hlam_pos : 0 < lam := lt_of_le_of_lt hlamLo_nn hlam_lo
  have hlam_lt_a1 : lam < p.alpha - 1 := hlam_hi.trans hlamHi_a1
  have hlam_lt_cap : lam < s * p.alpha / 4 := hlam_hi.trans_le hlamHi_cap
  obtain ⟨k_lam, -, hk_lam⟩ := hR lam hlam_lo hlam_hi
  obtain ⟨k₁, hk₁_ge2, hk₁_bd⟩ := fastRFB_G_lower_bound M p hF_lip z₀ y₀ w₀ zStar hlam_pos.le
    hs_gt1 hs2
  obtain ⟨k₂, _, hk₂_mu⟩ := fastRFB_mu_eventually_ge_quad p hs_gt1 hs2
  obtain ⟨k₄, _, hk₄_2, _, hstep⟩ := fastRFB_step_G_ineq M p hM hF_mono hF_lip z₀ y₀ w₀ hzStar
    hs1 hs2 hdelta_lt hlam_pos hlam_lt_cap hlam_lt_a1 hk_lam hk₁_ge2 hk₁_bd hk₂_mu
  have hk₄_mu : ∀ k : ℕ, k₄ ≤ k →
      (1 / 2 : ℝ) * omega₀ s * (1 - 2 * p.gamma * p.L) * (k : ℝ) ^ 2 ≤ fastRFB_mu p s k :=
    fun k hk ↦ hk₂_mu k (hk₄_2.trans hk)
  obtain ⟨hinn, hdv, hv, hdz, l, hlG⟩ := fastRFB_summable_of_quasi_Fej M p hM hF_mono z₀ y₀ w₀
    hzStar hs0 hdelta_lt hlam_pos hlam_lt_a1 (omega₀_pos hs2) hk₄_mu hstep
  have hlE := fastRFB_tendsto_E_of_G M p hF_lip z₀ y₀ w₀ zStar hlam_pos hlam_lt_cap hs_gt1 hs2
    hlG hdv
  exact ⟨hinn, hdv, hv, hdz, ⟨l, hlG, hlE⟩, k₁, hk₁_ge2, hk₁_bd⟩

/-- Convergence of the Lyapunov energy sequences $(\mathcal{E}_{\lambda,s,k})$ and
$(\mathcal{G}_{\lambda,s,k})$ to a common finite limit for admissible parameters $(\lambda, s)$. -/
theorem fastRFB_tendsto_E_and_G (M : H → Set H) {F : H → H} (p : FastRFBParams)
    (hM : MonotoneOperator.IsMaximalMonotone M)
    (hF_mono : MonotoneOperator.IsSetMonotone (MonotoneOperator.ofFun F))
    (hF_lip : ∀ x y : H, ‖F x - F y‖ ≤ p.L * ‖x - y‖)
    (z₀ y₀ w₀ : H) {zStar : H}
    (hzStar : zStar ∈ MonotoneOperator.zeroSet
      (MonotoneOperator.opAdd M (MonotoneOperator.ofFun F)))
    {s : ℝ} (hs1 : 1 + p.alpha / (4 * p.c - p.alpha) < s) (hs2 : s < 2) :
    ∃ lamLo lamHi : ℝ, 0 ≤ lamLo ∧ lamLo < lamHi ∧ lamHi ≤ s * p.alpha / 4 ∧
      lamHi < p.alpha - 1 ∧
      ∀ lam : ℝ, lamLo < lam → lam < lamHi → ∃ l : ℝ,
        Tendsto (fastRFB_E M F p z₀ y₀ w₀ zStar lam s) atTop (𝓝 l) ∧
        Tendsto (fastRFB_G M F p z₀ y₀ w₀ zStar lam s) atTop (𝓝 l) := by
  obtain ⟨lamLo, lamHi, h0, hlt, hcap, ha1, hpkg⟩ :=
    fastRFB_lyapunov_package M p hM hF_mono hF_lip z₀ y₀ w₀ hzStar hs1 hs2
  refine ⟨lamLo, lamHi, h0, hlt, hcap, ha1, fun lam hlo hhi ↦ ?_⟩
  obtain ⟨-, -, -, -, ⟨l, hlG, hlE⟩, -⟩ := hpkg lam hlo hhi
  exact ⟨l, hlE, hlG⟩

/-- Global summability estimates along the Fast RFB trajectory whenever
$z_* \in \mathrm{zer}(M + F)$: summability of $\langle z_k - z_*, F(z_k) + \xi_k \rangle$,
$k^2 \|v_{k+1} - v_k\|^2$, $k \|F(w_k) + \xi_{k+1}\|^2$, and $k \|z_{k+1} - z_k\|^2$. -/
theorem fastRFB_summable_inner_and_steps (M : H → Set H) {F : H → H} (p : FastRFBParams)
    (hM : MonotoneOperator.IsMaximalMonotone M)
    (hF_mono : MonotoneOperator.IsSetMonotone (MonotoneOperator.ofFun F))
    (hF_lip : ∀ x y : H, ‖F x - F y‖ ≤ p.L * ‖x - y‖)
    (z₀ y₀ w₀ : H) {zStar : H}
    (hzStar : zStar ∈ MonotoneOperator.zeroSet
      (MonotoneOperator.opAdd M (MonotoneOperator.ofFun F))) :
    Summable (fun k : ℕ ↦
        ⟪fastRFB_z M F p z₀ y₀ w₀ k - zStar,
          F (fastRFB_z M F p z₀ y₀ w₀ k) + fastRFB_xi M F p z₀ y₀ w₀ k⟫_ℝ) ∧
      Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 *
        ‖fastRFB_v M F p z₀ y₀ w₀ (k + 1) - fastRFB_v M F p z₀ y₀ w₀ k‖ ^ 2) ∧
      Summable (fun k : ℕ ↦ (k : ℝ) *
        ‖F (fastRFB_w M F p z₀ y₀ w₀ k) + fastRFB_xi M F p z₀ y₀ w₀ (k + 1)‖ ^ 2) ∧
      Summable (fun k : ℕ ↦ (k : ℝ) *
        ‖fastRFB_z M F p z₀ y₀ w₀ (k + 1) - fastRFB_z M F p z₀ y₀ w₀ k‖ ^ 2) := by
  let s : ℝ := (1 + p.alpha / (4 * p.c - p.alpha) + 2) / 2
  have hs1 : 1 + p.alpha / (4 * p.c - p.alpha) < s := by
    dsimp only [s]; linarith [p.one_add_alpha_div_lt_two]
  have hs2 : s < 2 := by dsimp only [s]; linarith [p.one_add_alpha_div_lt_two]
  obtain ⟨lamLo, lamHi, -, hlt, -, -, hpkg⟩ :=
    fastRFB_lyapunov_package M p hM hF_mono hF_lip z₀ y₀ w₀ hzStar hs1 hs2
  obtain ⟨hinn, hdv, hv, hdz, -⟩ :=
    hpkg ((lamLo + lamHi) / 2) (by linarith) (by linarith)
  exact ⟨hinn, hdv, hv, hdz⟩

/-- Explicit quantitative tail bounds on $k \|z_k - z_{k-1}\|$, $\|z_k - z_*\|$, $k \|v_k\|$,
and $k \|v_k - v_{k-1}\|$ along the Fast RFB trajectory whenever $z_* \in \mathrm{zer}(M + F)$. -/
theorem fastRFB_explicit_bounds_at (M : H → Set H) {F : H → H} (p : FastRFBParams)
    (hM : MonotoneOperator.IsMaximalMonotone M)
    (hF_mono : MonotoneOperator.IsSetMonotone (MonotoneOperator.ofFun F))
    (hF_lip : ∀ x y : H, ‖F x - F y‖ ≤ p.L * ‖x - y‖)
    (z₀ y₀ w₀ : H) {zStar : H}
    (hzStar : zStar ∈ MonotoneOperator.zeroSet
      (MonotoneOperator.opAdd M (MonotoneOperator.ofFun F))) :
    ∃ K₀ : ℕ, 2 ≤ K₀ ∧ ∃ C₂ C₃ C₄ C₅ : ℝ,
      0 ≤ C₂ ∧ 0 ≤ C₃ ∧ 0 ≤ C₄ ∧ 0 ≤ C₅ ∧
      (∀ k : ℕ, K₀ ≤ k →
        (k : ℝ) * ‖fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1)‖ ≤ C₂) ∧
      (∀ k : ℕ, K₀ ≤ k → ‖fastRFB_z M F p z₀ y₀ w₀ k - zStar‖ ≤ C₃) ∧
      (∀ k : ℕ, K₀ ≤ k → (k : ℝ) * ‖fastRFB_v M F p z₀ y₀ w₀ k‖ ≤ C₄) ∧
      (∀ k : ℕ, 1 ≤ k →
        (k : ℝ) * ‖fastRFB_v M F p z₀ y₀ w₀ k - fastRFB_v M F p z₀ y₀ w₀ (k - 1)‖ ≤ C₅) := by
  let s : ℝ := (1 + p.alpha / (4 * p.c - p.alpha) + 2) / 2
  have hs0 : 0 < s := by
    have hdiv : 0 < p.alpha / (4 * p.c - p.alpha) := div_pos p.alpha_pos p.four_mul_c_sub_alpha_pos
    dsimp only [s]; linarith
  have hs1 : 1 + p.alpha / (4 * p.c - p.alpha) < s := by
    dsimp only [s]; linarith [p.one_add_alpha_div_lt_two]
  have hs2 : s < 2 := by dsimp only [s]; linarith [p.one_add_alpha_div_lt_two]
  have h0_pos : 0 < omega₀ s := omega₀_pos hs2
  obtain ⟨lamLo, lamHi, hlamLo_nn, hlt, hcap, _, hpkg⟩ :=
    fastRFB_lyapunov_package M p hM hF_mono hF_lip z₀ y₀ w₀ hzStar hs1 hs2
  let lam : ℝ := (lamLo + lamHi) / 2
  have hlam_lo : lamLo < lam := by dsimp only [lam]; linarith
  have hlam_hi : lam < lamHi := by dsimp only [lam]; linarith
  have hlam_pos : 0 < lam := lt_of_le_of_lt hlamLo_nn hlam_lo
  have hlam_lt_cap : lam < s * p.alpha / 4 := hlam_hi.trans_le hcap
  obtain ⟨-, hdv, -, -, ⟨l, hlG, -⟩, k₁, -, hk₁_bd⟩ := hpkg lam hlam_lo hlam_hi
  have hev := (tendsto_order.mp hlG).2 (l + 1) (by linarith)
  rw [eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  let K₀ : ℕ := max k₁ (max N 2)
  have hK₀_1 : k₁ ≤ K₀ := le_max_left _ _
  have hK₀_N : N ≤ K₀ := (le_max_left N 2).trans (le_max_right _ _)
  have hK₀_2 : 2 ≤ K₀ := (le_max_right N 2).trans (le_max_right _ _)
  let M_G : ℝ := max (l + 1) 1
  have hM_G_pos : 0 < M_G := by dsimp only [M_G]; positivity
  have hG_le : ∀ k : ℕ, K₀ ≤ k → fastRFB_G M F p z₀ y₀ w₀ zStar lam s k ≤ M_G := fun k hk ↦
    (hN k (hK₀_N.trans hk)).le.trans (le_max_left _ _)
  have hCx_pos : 0 < 2 * lam * (p.alpha - 1 - 4 * (p.alpha - 1) / (s * p.alpha) * lam) := by
    have hcoef_pos : 0 < 4 * (p.alpha - 1) / (s * p.alpha) :=
      div_pos (mul_pos (by norm_num) p.alpha_sub_one_pos) (mul_pos hs0 p.alpha_pos)
    have hmul : 4 * (p.alpha - 1) / (s * p.alpha) * lam <
        4 * (p.alpha - 1) / (s * p.alpha) * (s * p.alpha / 4) :=
      mul_lt_mul_of_pos_left hlam_lt_cap hcoef_pos
    have hid : 4 * (p.alpha - 1) / (s * p.alpha) * (s * p.alpha / 4) = p.alpha - 1 := by
      have hs_ne : s ≠ 0 := hs0.ne'
      have ha_ne : p.alpha ≠ 0 := p.alpha_ne_zero
      field_simp
    exact mul_pos (mul_pos two_pos hlam_pos) (by linarith)
  let C₁ : ℝ := Real.sqrt (4 * s / omega₀ s * M_G)
  let C₂ : ℝ := Real.sqrt (4 * s / omega₀ s ^ 2 * M_G)
  let C₃ : ℝ :=
    Real.sqrt (M_G / (2 * lam * (p.alpha - 1 - 4 * (p.alpha - 1) / (s * p.alpha) * lam)))
  have hC₁_bd : ∀ k : ℕ, K₀ ≤ k →
      ‖(4 * lam) • (fastRFB_z M F p z₀ y₀ w₀ k - zStar) +
        (2 * (k : ℝ)) • (fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1)) +
        (2 * s * p.gamma * (k : ℝ)) • fastRFB_v M F p z₀ y₀ w₀ k‖ ≤ C₁ := fun k hk ↦
    (fastRFB_G_terms_of_le M F p z₀ y₀ w₀ zStar hs0 hs2 hCx_pos.le
      (hk₁_bd k (hK₀_1.trans hk)) (hG_le k hk)).2.1
  have hC₂_bd : ∀ k : ℕ, K₀ ≤ k →
      (k : ℝ) * ‖fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1)‖ ≤ C₂ := fun k hk ↦
    (fastRFB_G_terms_of_le M F p z₀ y₀ w₀ zStar hs0 hs2 hCx_pos.le
      (hk₁_bd k (hK₀_1.trans hk)) (hG_le k hk)).2.2.1
  have hC₃_bd : ∀ k : ℕ, K₀ ≤ k → ‖fastRFB_z M F p z₀ y₀ w₀ k - zStar‖ ≤ C₃ := fun k hk ↦ by
    have h4 := (fastRFB_G_terms_of_le M F p z₀ y₀ w₀ zStar hs0 hs2 hCx_pos.le
      (hk₁_bd k (hK₀_1.trans hk)) (hG_le k hk)).2.2.2
    have hsq : ‖fastRFB_z M F p z₀ y₀ w₀ k - zStar‖ ^ 2 ≤
        M_G / (2 * lam * (p.alpha - 1 - 4 * (p.alpha - 1) / (s * p.alpha) * lam)) :=
      (le_div_iff₀' hCx_pos).mpr h4
    have hrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _)] at hrt
  let C₄ : ℝ := (C₁ + 2 * C₂ + 4 * lam * C₃) / (2 * s * p.gamma)
  have hC₄_nn : 0 ≤ C₄ := by
    have hc1 : 0 ≤ C₁ := Real.sqrt_nonneg _
    have hc2 : 0 ≤ C₂ := Real.sqrt_nonneg _
    have hc3 : 0 ≤ C₃ := Real.sqrt_nonneg _
    dsimp only [C₄]
    exact div_nonneg (by nlinarith) (mul_nonneg (mul_nonneg two_pos.le hs0.le) p.gamma_pos.le)
  have hC₄_bd : ∀ k : ℕ, K₀ ≤ k → (k : ℝ) * ‖fastRFB_v M F p z₀ y₀ w₀ k‖ ≤ C₄ := by
    intro k hk
    have hk_ge2 : 2 ≤ k := hK₀_2.trans hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hcoeff_pos : 0 < 2 * s * p.gamma * (k : ℝ) :=
      mul_pos (mul_pos (mul_pos two_pos hs0) p.gamma_pos) hk_pos
    let w_sum : H := (4 * lam) • (fastRFB_z M F p z₀ y₀ w₀ k - zStar) +
      (2 * (k : ℝ)) • (fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1)) +
      (2 * s * p.gamma * (k : ℝ)) • fastRFB_v M F p z₀ y₀ w₀ k
    have hid : (2 * s * p.gamma * (k : ℝ)) • fastRFB_v M F p z₀ y₀ w₀ k =
        w_sum - (4 * lam) • (fastRFB_z M F p z₀ y₀ w₀ k - zStar) -
          (2 * (k : ℝ)) • (fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1)) := by
      dsimp only [w_sum]; abel
    have hnorm : 2 * s * p.gamma * (k : ℝ) * ‖fastRFB_v M F p z₀ y₀ w₀ k‖ ≤
        C₁ + 4 * lam * C₃ + 2 * C₂ := by
      have h1 : ‖(2 * s * p.gamma * (k : ℝ)) • fastRFB_v M F p z₀ y₀ w₀ k‖ =
          2 * s * p.gamma * (k : ℝ) * ‖fastRFB_v M F p z₀ y₀ w₀ k‖ := by
        rw [norm_smul, Real.norm_of_nonneg hcoeff_pos.le]
      rw [← h1, hid]
      calc ‖w_sum - (4 * lam) • (fastRFB_z M F p z₀ y₀ w₀ k - zStar) -
            (2 * (k : ℝ)) • (fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1))‖
          ≤ ‖w_sum - (4 * lam) • (fastRFB_z M F p z₀ y₀ w₀ k - zStar)‖ +
              ‖(2 * (k : ℝ)) • (fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1))‖ :=
            norm_sub_le _ _
        _ ≤ (‖w_sum‖ + ‖(4 * lam) • (fastRFB_z M F p z₀ y₀ w₀ k - zStar)‖) +
              ‖(2 * (k : ℝ)) • (fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1))‖ :=
            add_le_add (norm_sub_le _ _) le_rfl
        _ = ‖w_sum‖ + (4 * lam) * ‖fastRFB_z M F p z₀ y₀ w₀ k - zStar‖ +
              2 * ((k : ℝ) * ‖fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1)‖) := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
              Real.norm_of_nonneg (by positivity)]
            ring
        _ ≤ C₁ + 4 * lam * C₃ + 2 * C₂ := by
            have h3' := mul_le_mul_of_nonneg_left (hC₃_bd k hk) (by linarith : 0 ≤ 4 * lam)
            linarith [hC₁_bd k hk, h3', hC₂_bd k hk]
    dsimp only [C₄]
    rw [le_div_iff₀ (mul_pos (mul_pos two_pos hs0) p.gamma_pos)]
    linarith
  have hdv_lim : Tendsto (fun k : ℕ ↦ (k : ℝ) *
      ‖fastRFB_v M F p z₀ y₀ w₀ (k + 1) - fastRFB_v M F p z₀ y₀ w₀ k‖) atTop (𝓝 0) :=
    fastRFB_tendsto_mul_zero_of_summable_sq (fun _ ↦ norm_nonneg _) hdv
  have hev5 := (tendsto_order.mp hdv_lim).2 1 one_pos
  rw [eventually_atTop] at hev5
  obtain ⟨N₅, hN₅⟩ := hev5
  let M₅_fin : ℝ := (Finset.range (N₅ + 1)).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩
    (fun (k : ℕ) ↦ (k : ℝ) * ‖fastRFB_v M F p z₀ y₀ w₀ (k + 1) - fastRFB_v M F p z₀ y₀ w₀ k‖)
  let C₅ : ℝ := max ‖fastRFB_v M F p z₀ y₀ w₀ 1 - fastRFB_v M F p z₀ y₀ w₀ 0‖ (2 * max 1 M₅_fin)
  have hC₅_nn : 0 ≤ C₅ := le_trans (norm_nonneg _) (le_max_left _ _)
  have hC₅_bd : ∀ k : ℕ, 1 ≤ k →
      (k : ℝ) * ‖fastRFB_v M F p z₀ y₀ w₀ k - fastRFB_v M F p z₀ y₀ w₀ (k - 1)‖ ≤ C₅ := by
    intro k hk
    rcases k with _ | m
    · exact absurd hk (by omega)
    · rw [Nat.succ_sub_one]
      rcases eq_or_ne m 0 with rfl | hm
      · simpa only [zero_add, Nat.cast_one, one_mul] using le_max_left
          ‖fastRFB_v M F p z₀ y₀ w₀ 1 - fastRFB_v M F p z₀ y₀ w₀ 0‖ (2 * max 1 M₅_fin)
      · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
        have hm_le : (m : ℝ) * ‖fastRFB_v M F p z₀ y₀ w₀ (m + 1) - fastRFB_v M F p z₀ y₀ w₀ m‖ ≤
            max 1 M₅_fin := by
          by_cases hmn : N₅ ≤ m
          · exact (hN₅ m hmn).le.trans (le_max_left _ _)
          · have hm_lt : m < N₅ + 1 := by omega
            exact (Finset.le_sup' (fun (j : ℕ) ↦ (j : ℝ) *
                ‖fastRFB_v M F p z₀ y₀ w₀ (j + 1) - fastRFB_v M F p z₀ y₀ w₀ j‖)
                (Finset.mem_range.mpr hm_lt)).trans (le_max_right _ _)
        calc ((m + 1 : ℕ) : ℝ) * ‖fastRFB_v M F p z₀ y₀ w₀ (m + 1) - fastRFB_v M F p z₀ y₀ w₀ m‖
            ≤ (2 * (m : ℝ)) *
                ‖fastRFB_v M F p z₀ y₀ w₀ (m + 1) - fastRFB_v M F p z₀ y₀ w₀ m‖ := by
              apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
              push_cast; linarith
          _ = 2 * ((m : ℝ) *
                ‖fastRFB_v M F p z₀ y₀ w₀ (m + 1) - fastRFB_v M F p z₀ y₀ w₀ m‖) := by ring
          _ ≤ 2 * max 1 M₅_fin := by linarith
          _ ≤ C₅ := le_max_right _ _
  exact ⟨K₀, hK₀_2, C₂, C₃, C₄, C₅, Real.sqrt_nonneg _, Real.sqrt_nonneg _, hC₄_nn, hC₅_nn,
    hC₂_bd, hC₃_bd, hC₄_bd, hC₅_bd⟩

/-- Boundedness of the iterates $(z_k)$ and explicit $O(1/k)$ bounds along the Fast RFB trajectory
whenever $z_* \in \mathrm{zer}(M + F)$. -/
theorem fastRFB_bounded_and_bigO_rates (M : H → Set H) {F : H → H} (p : FastRFBParams)
    (hM : MonotoneOperator.IsMaximalMonotone M)
    (hF_mono : MonotoneOperator.IsSetMonotone (MonotoneOperator.ofFun F))
    (hF_lip : ∀ x y : H, ‖F x - F y‖ ≤ p.L * ‖x - y‖)
    (z₀ y₀ w₀ : H) {zStar : H}
    (hzStar : zStar ∈ MonotoneOperator.zeroSet
      (MonotoneOperator.opAdd M (MonotoneOperator.ofFun F))) :
    Bornology.IsBounded (Set.range (fastRFB_z M F p z₀ y₀ w₀)) ∧
      (fun k : ℕ ↦ ‖fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1)‖) =O[atTop]
        (fun k : ℕ ↦ (k : ℝ)⁻¹) ∧
      (fun k : ℕ ↦ ‖fastRFB_xi M F p z₀ y₀ w₀ k + F (fastRFB_w M F p z₀ y₀ w₀ (k - 1))‖) =O[atTop]
        (fun k : ℕ ↦ (k : ℝ)⁻¹) ∧
      (fun k : ℕ ↦ ‖fastRFB_xi M F p z₀ y₀ w₀ k + F (fastRFB_z M F p z₀ y₀ w₀ k)‖) =O[atTop]
        (fun k : ℕ ↦ (k : ℝ)⁻¹) ∧
      (fun k : ℕ ↦
          ⟪fastRFB_z M F p z₀ y₀ w₀ k - zStar,
            fastRFB_xi M F p z₀ y₀ w₀ k + F (fastRFB_z M F p z₀ y₀ w₀ k)⟫_ℝ) =O[atTop]
        (fun k : ℕ ↦ (k : ℝ)⁻¹) := by
  obtain ⟨K₀, hK₀, C₂, C₃, C₄, C₅, _, _, _, _, hC₂, hC₃, hC₄, hC₅⟩ :=
    fastRFB_explicit_bounds_at M p hM hF_mono hF_lip z₀ y₀ w₀ hzStar
  have hbdd : Bornology.IsBounded (Set.range (fastRFB_z M F p z₀ y₀ w₀)) := by
    let R_z : ℝ := max (‖zStar‖ + C₃)
      ((Finset.range K₀).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩
        (fun (k : ℕ) ↦ ‖fastRFB_z M F p z₀ y₀ w₀ k‖))
    rw [isBounded_iff_forall_norm_le]
    refine ⟨R_z, ?_⟩
    rintro _ ⟨k, rfl⟩
    by_cases hk : K₀ ≤ k
    · have h1 : ‖fastRFB_z M F p z₀ y₀ w₀ k‖ ≤ ‖fastRFB_z M F p z₀ y₀ w₀ k - zStar‖ + ‖zStar‖ := by
        simpa only [sub_add_cancel] using norm_add_le (fastRFB_z M F p z₀ y₀ w₀ k - zStar) zStar
      exact (h1.trans (by linarith [hC₃ k hk])).trans (le_max_left _ _)
    · exact (Finset.le_sup' (fun (j : ℕ) ↦ ‖fastRFB_z M F p z₀ y₀ w₀ j‖)
        (Finset.mem_range.mpr (Nat.lt_of_not_le hk))).trans (le_max_right _ _)
  have hO_dz : (fun k : ℕ ↦ ‖fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1)‖)
      =O[atTop] (fun k : ℕ ↦ (k : ℝ)⁻¹) :=
    isBigO_inv_of_mul_le (k₀ := K₀) ⟨C₂, hC₂⟩
  have hO_v : (fun k : ℕ ↦ ‖fastRFB_xi M F p z₀ y₀ w₀ k + F (fastRFB_w M F p z₀ y₀ w₀ (k - 1))‖)
      =O[atTop] (fun k : ℕ ↦ (k : ℝ)⁻¹) := by
    refine isBigO_inv_of_mul_le (k₀ := K₀) ⟨C₄, fun k hk ↦ ?_⟩
    rcases k with _ | m
    · exact absurd (hK₀.trans hk) (by omega)
    · have hv_eq : fastRFB_xi M F p z₀ y₀ w₀ (m + 1) + F (fastRFB_w M F p z₀ y₀ w₀ m) =
          fastRFB_v M F p z₀ y₀ w₀ (m + 1) := by
        rw [fastRFB_v_succ, add_comm]
      simpa only [Nat.succ_sub_one, hv_eq] using hC₄ (m + 1) hk
  have h_res_bd : ∀ k : ℕ, K₀ ≤ k →
      (k : ℝ) * ‖fastRFB_xi M F p z₀ y₀ w₀ k + F (fastRFB_z M F p z₀ y₀ w₀ k)‖ ≤ C₅ + C₄ := by
    intro k hk
    have hk2 : 2 ≤ k := hK₀.trans hk
    rcases k with _ | _ | m
    · exact absurd hk2 (by omega)
    · exact absurd hk2 (by omega)
    · have htri : ‖fastRFB_xi M F p z₀ y₀ w₀ (m + 2) + F (fastRFB_z M F p z₀ y₀ w₀ (m + 2))‖ ≤
          ‖fastRFB_v M F p z₀ y₀ w₀ (m + 2) - fastRFB_v M F p z₀ y₀ w₀ (m + 1)‖ +
            ‖fastRFB_v M F p z₀ y₀ w₀ (m + 2)‖ := by
        have h1 : fastRFB_xi M F p z₀ y₀ w₀ (m + 2) + F (fastRFB_z M F p z₀ y₀ w₀ (m + 2)) =
            (fastRFB_xi M F p z₀ y₀ w₀ (m + 2) + F (fastRFB_z M F p z₀ y₀ w₀ (m + 2)) -
              fastRFB_v M F p z₀ y₀ w₀ (m + 2)) + fastRFB_v M F p z₀ y₀ w₀ (m + 2) := by abel
        have hlip := fastRFB_lip_bound M p hF_lip z₀ y₀ w₀ (Nat.le_add_left 1 m)
        calc ‖fastRFB_xi M F p z₀ y₀ w₀ (m + 2) + F (fastRFB_z M F p z₀ y₀ w₀ (m + 2))‖
            ≤ ‖fastRFB_xi M F p z₀ y₀ w₀ (m + 2) + F (fastRFB_z M F p z₀ y₀ w₀ (m + 2)) -
                  fastRFB_v M F p z₀ y₀ w₀ (m + 2)‖ +
                ‖fastRFB_v M F p z₀ y₀ w₀ (m + 2)‖ := by
              simpa only [← h1] using norm_add_le
                (fastRFB_xi M F p z₀ y₀ w₀ (m + 2) + F (fastRFB_z M F p z₀ y₀ w₀ (m + 2)) -
                  fastRFB_v M F p z₀ y₀ w₀ (m + 2)) (fastRFB_v M F p z₀ y₀ w₀ (m + 2))
          _ ≤ ‖fastRFB_v M F p z₀ y₀ w₀ (m + 2) - fastRFB_v M F p z₀ y₀ w₀ (m + 1)‖ +
                ‖fastRFB_v M F p z₀ y₀ w₀ (m + 2)‖ := add_le_add hlip le_rfl
      have hmul := mul_le_mul_of_nonneg_left htri (Nat.cast_nonneg (m + 2))
      have hC5_m := hC₅ (m + 2) (by omega)
      rw [show m + 2 - 1 = m + 1 from rfl] at hC5_m
      linarith [hC₄ (m + 2) hk]
  have hO_res : (fun k : ℕ ↦ ‖fastRFB_xi M F p z₀ y₀ w₀ k + F (fastRFB_z M F p z₀ y₀ w₀ k)‖)
      =O[atTop] (fun k : ℕ ↦ (k : ℝ)⁻¹) :=
    isBigO_inv_of_mul_le (k₀ := K₀) ⟨C₅ + C₄, h_res_bd⟩
  have hO_inn : (fun k : ℕ ↦
        ⟪fastRFB_z M F p z₀ y₀ w₀ k - zStar,
          fastRFB_xi M F p z₀ y₀ w₀ k + F (fastRFB_z M F p z₀ y₀ w₀ k)⟫_ℝ)
      =O[atTop] (fun k : ℕ ↦ (k : ℝ)⁻¹) := by
    refine Asymptotics.IsBigO.of_bound (C₃ * (C₅ + C₄)) ?_
    filter_upwards [eventually_ge_atTop K₀] with k hk
    have hk1 : 1 ≤ k := le_trans (by omega) hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (inv_nonneg.mpr hk_pos.le),
      le_mul_inv_iff₀ hk_pos, mul_comm _ (k : ℝ)]
    have hcs : |⟪fastRFB_z M F p z₀ y₀ w₀ k - zStar,
        fastRFB_xi M F p z₀ y₀ w₀ k + F (fastRFB_z M F p z₀ y₀ w₀ k)⟫_ℝ| ≤
        ‖fastRFB_z M F p z₀ y₀ w₀ k - zStar‖ *
          ‖fastRFB_xi M F p z₀ y₀ w₀ k + F (fastRFB_z M F p z₀ y₀ w₀ k)‖ :=
      abs_real_inner_le_norm _ _
    calc (k : ℝ) * |⟪fastRFB_z M F p z₀ y₀ w₀ k - zStar,
          fastRFB_xi M F p z₀ y₀ w₀ k + F (fastRFB_z M F p z₀ y₀ w₀ k)⟫_ℝ|
        ≤ (k : ℝ) * (‖fastRFB_z M F p z₀ y₀ w₀ k - zStar‖ *
            ‖fastRFB_xi M F p z₀ y₀ w₀ k + F (fastRFB_z M F p z₀ y₀ w₀ k)‖) :=
          mul_le_mul_of_nonneg_left hcs hk_pos.le
      _ = ‖fastRFB_z M F p z₀ y₀ w₀ k - zStar‖ *
            ((k : ℝ) * ‖fastRFB_xi M F p z₀ y₀ w₀ k + F (fastRFB_z M F p z₀ y₀ w₀ k)‖) := by ring
      _ ≤ C₃ * (C₅ + C₄) := by
          apply mul_le_mul (hC₃ k hk) (h_res_bd k hk) (by positivity)
          exact (norm_nonneg _).trans (hC₃ k hk)
  exact ⟨hbdd, hO_dz, hO_v, hO_res, hO_inn⟩

end Prop27

end Papers.arxiv_2412_11505
