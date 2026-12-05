module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. A. Yurko, "Global Solution of the
   Inverse Spectral Problem for Differential Operators on a Finite Interval with Complex
   Weights", arXiv:2402.05697 (v1), https://arxiv.org/abs/2402.05697. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05697.MainEquationBoundsTail

/-!
# Section 3 Matrix Kernel Bounds (Eq. `(3.4)`) and `HasMainEqKernelBound`

This module proves `scaledALeft_kernel_bound` (Eq. `(3.4)`) and `hasMainEqKernelBound_scaledALeft`
on `[0, b]` for V. A. Yurko, *"Global Solution of the Inverse Spectral Problem for Differential
Operators on a Finite Interval with Complex Weights"* (`arXiv:2402.05697v1`).

## Main declarations

* `scaledALeft_kernel_bound`: off-diagonal kernel bound
  `‖scaledALeft L₀ ... u v x‖ ≤ C * xi v.1 / (|u.1 - v.1| + 1)` on `[0, b]`.
* `hasMainEqKernelBound_scaledALeft`: `HasMainEqKernelBound` certificate for `scaledALeft L₀`.

## Source correspondence

* `main.tex` (`arXiv:2402.05697v1`), lines 360–398: rescaled
  matrix bounds and Eq. `(3.4)` on `[0, b]`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped Interval

namespace Papers.arxiv_2402_05697

private lemma pair_lam_eq' {L Ltilde : JumpSturmLiouville} (P : SpectralPairing L Ltilde) :
    (fun k ↦ P.rho k ^ 2) = P.lam :=
  funext P.rho_sq

private lemma pair_lamt_eq' {L Ltilde : JumpSturmLiouville} (P : SpectralPairing L Ltilde) :
    (fun k ↦ P.rhot k ^ 2) = P.lamt :=
  funext P.rhot_sq

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private lemma scaledALeft_kernel_bound_k_pref {L Ltilde L₀ : JumpSturmLiouville}
    [IsRegularJumpSL L₀]
    {P : SpectralPairing L Ltilde} {K_s : ℕ}
    {C_D C_D_p C_φ M_φ θ_max_p θ_inv_p ξ_max_p ξ_inv_p M_max_p : ℝ}
    (hC_D : 0 ≤ C_D) (hC_D_p : 0 ≤ C_D_p) (hC_φ : 0 ≤ C_φ) (hM_φ : 0 ≤ M_φ)
    (hθ_max : 1 ≤ θ_max_p) (hθ_inv : 0 ≤ θ_inv_p) (hξ_max : 1 ≤ ξ_max_p)
    (hξ_inv : 0 ≤ ξ_inv_p) (hM_max : 0 ≤ M_max_p)
    (hball : ∀ k ≥ K_s, P.rho k ∈ closedBall (P.rhot k) (1 / 4))
    (hD : ∀ (n k : ℕ) {z₁ z₂ : ℂ},
      z₁ ∈ closedBall (P.rhot n) (1 / 2) → z₂ ∈ closedBall (P.rhot k) (1 / 2) →
      ∀ x ∈ Icc 0 L₀.b, ‖greenKernelDEvalLeft L₀ (z₁ ^ 2) (z₂ ^ 2) x‖ ≤
        C_D * P.theta n * P.theta k / (|(n : ℝ) - (k : ℝ)| + 1))
    (hD_p : ∀ n < K_s, ∀ (k : ℕ) {z₂ : ℂ}, z₂ ∈ closedBall (P.rhot k) (1 / 2) →
      ∀ x ∈ Icc 0 L₀.b, ‖greenKernelDEvalLeft L₀ (P.rho n ^ 2) (z₂ ^ 2) x‖ ≤
        C_D_p * P.theta k / (|(n : ℝ) - (k : ℝ)| + 1))
    (hpref_phi : ∀ n < K_s, ∀ x ∈ Icc 0 L₀.b,
      ‖L₀.phiLeft (P.rho n ^ 2) x‖ ≤ M_φ)
    (hphi : ∀ (k : ℕ) {z : ℂ}, z ∈ closedBall (P.rhot k) (1 / 2) →
      ∀ x ∈ Icc 0 L₀.b, ‖L₀.phiLeft (z ^ 2) x‖ ≤ C_φ * P.theta k)
    (hθ_max_lt : ∀ m ≤ K_s, P.theta m ≤ θ_max_p)
    (hθ_inv_lt : ∀ m ≤ K_s, (P.theta m)⁻¹ ≤ θ_inv_p)
    (hξ_max_lt : ∀ m ≤ K_s, xiSeq P.rho P.rhot P.Mseq P.Mtseq P.theta m ≤ ξ_max_p)
    (hξ_inv_lt : ∀ m ≤ K_s, xiSeq P.rho P.rhot P.Mseq P.Mtseq P.theta m ≠ 0 →
      (xiSeq P.rho P.rhot P.Mseq P.Mtseq P.theta m)⁻¹ ≤ ξ_inv_p)
    (hM_lt : ∀ m ≤ K_s, ‖P.Mseq m‖ ≤ M_max_p ∧ ‖P.Mtseq m‖ ≤ M_max_p)
    {n k : ℕ} {i j : Fin 2} {x : ℝ} (hk_pref : k < K_s)
    (hξk : xiSeq P.rho P.rhot P.Mseq P.Mtseq P.theta k ≠ 0) (hx : x ∈ Icc 0 L₀.b) :
    let xi := xiSeq P.rho P.rhot P.Mseq P.Mtseq P.theta
    let D_box := ‖L₀.a₁‖ ^ 2 * L₀.b * (max M_φ (C_φ * θ_max_p)) ^ 2
    let C_mix2 :=
      (4 * C_D_p * M_max_p * θ_max_p + 4 * C_D * θ_max_p ^ 2 * M_max_p) * max 1 ξ_max_p *
        max 1 ξ_inv_p
    let C_box_A := 4 * D_box * M_max_p * ξ_max_p * θ_max_p *
      max θ_inv_p (ξ_inv_p * θ_inv_p) * ((K_s : ℝ) + 1) * ξ_inv_p
    ‖scaledALeft L₀ (fun j ↦ P.rho j ^ 2) (fun j ↦ P.rhot j ^ 2) P.Mseq P.Mtseq
        xi P.theta (n, i) (k, j) x‖ ≤
      max C_mix2 C_box_A * xi k / (|(n : ℝ) - (k : ℝ)| + 1) := by
  intro xi D_box C_mix2 C_box_A
  have hthn_pos := P.theta_pos n
  have hthk_pos := P.theta_pos k
  have hthn := hthn_pos.le
  have hthk := hthk_pos.le
  have hxi_k_pos : 0 < xi k := lt_of_le_of_ne (xiSeq_nonneg _ _ _ _ _ k) (Ne.symm hξk)
  have hden_pos : 0 < |(n : ℝ) - (k : ℝ)| + 1 := by positivity
  have hθ_m0 : 0 ≤ θ_max_p := zero_le_one.trans hθ_max
  have hξ_m0 : 0 ≤ ξ_max_p := zero_le_one.trans hξ_max
  have hξk_inv : (xi k)⁻¹ ≤ ξ_inv_p := hξ_inv_lt k hk_pref.le hξk
  have hk_1 : 1 ≤ ξ_inv_p * xi k := by
    calc
      1 = (xi k)⁻¹ * xi k := (inv_mul_cancel₀ hxi_k_pos.ne').symm
      _ ≤ ξ_inv_p * xi k := mul_le_mul_of_nonneg_right hξk_inv hxi_k_pos.le
  have hMk : ‖P.Mseq k‖ ≤ M_max_p := (hM_lt k hk_pref.le).1
  have hMtk : ‖P.Mtseq k‖ ≤ M_max_p := (hM_lt k hk_pref.le).2
  have hθk_max : P.theta k ≤ θ_max_p := hθ_max_lt k hk_pref.le
  have hξk_max : xi k ≤ ξ_max_p := hξ_max_lt k hk_pref.le
  have hD_box_nn : 0 ≤ D_box := by
    have := L₀.hb_pos.le; have := sq_nonneg ‖L₀.a₁‖; positivity
  have hC_mix2 : 0 ≤ C_mix2 := by dsimp only [C_mix2]; positivity
  have hC_box_A : 0 ≤ C_box_A := by dsimp only [C_box_A]; positivity
  have hk_c := mem_closedBall_self (x := P.rhot k) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hsymm_D : ∀ z₁ : ℂ, z₁ ∈ closedBall (P.rhot n) (1 / 2) →
      ‖greenKernelDEvalLeft L₀ (z₁ ^ 2) (P.rho k ^ 2) x‖ ≤
        C_D_p * P.theta n / (|(n : ℝ) - (k : ℝ)| + 1) := fun z₁ hz₁ ↦ by
    rw [greenKernelDEvalLeft_symm, abs_sub_comm (n : ℝ) (k : ℝ)]
    exact hD_p k hk_pref n hz₁ x hx
  by_cases hn_tail : K_s ≤ n
  · have hn_b := hball n hn_tail
    have hn_c := mem_closedBall_self (x := P.rhot n) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hdiff_k0 : ‖greenKernelDEvalLeft L₀ (P.rho n ^ 2) (P.rho k ^ 2) x -
          greenKernelDEvalLeft L₀ (P.rhot n ^ 2) (P.rho k ^ 2) x‖ ≤
        4 * C_D_p * P.theta n / (|(n : ℝ) - (k : ℝ)| + 1) * xi n := by
      have hM : 0 ≤ C_D_p * P.theta n / (|(n : ℝ) - (k : ℝ)| + 1) := by positivity
      have hsub := norm_sub_le_of_ball_bound
        (g := fun z₁ ↦ greenKernelDEvalLeft L₀ (z₁ ^ 2) (P.rho k ^ 2) x)
        ((differentiable_greenKernelDEvalLeft_fst L₀ (P.rho k ^ 2) hx).comp
          (differentiable_pow 2))
        (w₀ := P.rhot n) (w₁ := P.rho n) (R := 1 / 2)
        (M := C_D_p * P.theta n / (|(n : ℝ) - (k : ℝ)| + 1))
        (by norm_num) hM
        (closedBall_subset_closedBall (by norm_num : (1 / 4 : ℝ) ≤ (1 / 2) / 2) hn_b)
        hsymm_D
      have hρn_ξ : ‖P.rho n - P.rhot n‖ ≤ xi n := by
        dsimp only [xi]; rw [xiSeq_apply]
        linarith only [mul_nonneg (norm_nonneg (P.Mseq n - P.Mtseq n)) (sq_nonneg (P.theta n))]
      calc
        _ ≤ 2 * (C_D_p * P.theta n / (|(n : ℝ) - (k : ℝ)| + 1)) / (1 / 2) *
              ‖P.rho n - P.rhot n‖ := hsub
        _ = (4 * C_D_p * P.theta n / (|(n : ℝ) - (k : ℝ)| + 1)) * ‖P.rho n - P.rhot n‖ := by ring
        _ ≤ (4 * C_D_p * P.theta n / (|(n : ℝ) - (k : ℝ)| + 1)) * xi n :=
              mul_le_mul_of_nonneg_left hρn_ξ (by positivity)
    have hdiff_k1 := greenKernelDEvalLeft_diff_fst hC_D hD hn_b hk_c hx
    rcases fin2_cases i with rfl | rfl
    · by_cases hξn : xi n = 0
      · rcases fin2_cases j with rfl | rfl
        · simp only [scaledALeft_zero_zero, hξn, Complex.ofReal_zero, zero_mul, div_zero,
            norm_zero]
          positivity
        · simp only [scaledALeft_zero_one, hξn, Complex.ofReal_zero, zero_mul, div_zero,
            norm_zero]
          positivity
      · have hξn_pos : 0 < xi n := lt_of_le_of_ne (xiSeq_nonneg _ _ _ _ _ n) (Ne.symm hξn)
        rcases fin2_cases j with rfl | rfl
        · simp only [scaledALeft_zero_zero, kernelBLeft_apply, zPair_zero, zPair_one,
            betaPair_zero, norm_div, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hxi_k_pos.le, Real.norm_of_nonneg hthk,
            Real.norm_of_nonneg hξn_pos.le, Real.norm_of_nonneg hthn]
          rw [show greenKernelDEvalLeft L₀ (P.rho n ^ 2) (P.rho k ^ 2) x * P.Mseq k -
                greenKernelDEvalLeft L₀ (P.rhot n ^ 2) (P.rho k ^ 2) x * P.Mseq k =
              (greenKernelDEvalLeft L₀ (P.rho n ^ 2) (P.rho k ^ 2) x -
                greenKernelDEvalLeft L₀ (P.rhot n ^ 2) (P.rho k ^ 2) x) * P.Mseq k by ring,
            norm_mul]
          have hnum : ‖greenKernelDEvalLeft L₀ (P.rho n ^ 2) (P.rho k ^ 2) x -
                greenKernelDEvalLeft L₀ (P.rhot n ^ 2) (P.rho k ^ 2) x‖ * ‖P.Mseq k‖ *
                (xi k * P.theta k) ≤
              (4 * C_D_p * M_max_p * θ_max_p) * (xi n * P.theta n) * xi k /
                (|(n : ℝ) - (k : ℝ)| + 1) := by
            calc
              _ ≤ (4 * C_D_p * P.theta n / (|(n : ℝ) - (k : ℝ)| + 1) * xi n) * M_max_p *
                    (xi k * θ_max_p) := by gcongr
              _ = (4 * C_D_p * M_max_p * θ_max_p) * (xi n * P.theta n) * xi k /
                    (|(n : ℝ) - (k : ℝ)| + 1) := by ring
          calc
            _ ≤ ((4 * C_D_p * M_max_p * θ_max_p) * (xi n * P.theta n) * xi k /
                  (|(n : ℝ) - (k : ℝ)| + 1)) / (xi n * P.theta n) :=
                div_le_div_of_nonneg_right hnum (mul_pos hξn_pos hthn_pos).le
            _ = (4 * C_D_p * M_max_p * θ_max_p) * xi k / (|(n : ℝ) - (k : ℝ)| + 1) := by
                field_simp [hξn_pos.ne', hthn_pos.ne']
            _ ≤ C_mix2 * xi k / (|(n : ℝ) - (k : ℝ)| + 1) := by
                have hle : 4 * C_D_p * M_max_p * θ_max_p ≤
                    4 * C_D_p * M_max_p * θ_max_p + 4 * C_D * θ_max_p ^ 2 * M_max_p :=
                  le_add_of_nonneg_right (by positivity)
                have hle1 : 4 * C_D_p * M_max_p * θ_max_p ≤ C_mix2 := by
                  calc
                    _ ≤ 4 * C_D_p * M_max_p * θ_max_p + 4 * C_D * θ_max_p ^ 2 * M_max_p := hle
                    _ ≤ (4 * C_D_p * M_max_p * θ_max_p + 4 * C_D * θ_max_p ^ 2 * M_max_p) *
                          max 1 ξ_max_p := le_mul_of_one_le_right (by positivity) (le_max_left _ _)
                    _ ≤ C_mix2 := le_mul_of_one_le_right (by positivity) (le_max_left _ _)
                gcongr
            _ ≤ max C_mix2 C_box_A * xi k / (|(n : ℝ) - (k : ℝ)| + 1) := by
                gcongr; exact le_max_left _ _
        · simp only [scaledALeft_zero_one, kernelBLeft_apply, zPair_zero, zPair_one,
            betaPair_zero, betaPair_one, norm_div, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hthk, Real.norm_of_nonneg hξn_pos.le, Real.norm_of_nonneg hthn]
          rw [show greenKernelDEvalLeft L₀ (P.rho n ^ 2) (P.rho k ^ 2) x * P.Mseq k -
                greenKernelDEvalLeft L₀ (P.rhot n ^ 2) (P.rho k ^ 2) x * P.Mseq k -
                greenKernelDEvalLeft L₀ (P.rho n ^ 2) (P.rhot k ^ 2) x * P.Mtseq k +
                greenKernelDEvalLeft L₀ (P.rhot n ^ 2) (P.rhot k ^ 2) x * P.Mtseq k =
              (greenKernelDEvalLeft L₀ (P.rho n ^ 2) (P.rho k ^ 2) x -
                greenKernelDEvalLeft L₀ (P.rhot n ^ 2) (P.rho k ^ 2) x) * P.Mseq k -
              (greenKernelDEvalLeft L₀ (P.rho n ^ 2) (P.rhot k ^ 2) x -
                greenKernelDEvalLeft L₀ (P.rhot n ^ 2) (P.rhot k ^ 2) x) * P.Mtseq k by ring]
          have h1 : ‖(greenKernelDEvalLeft L₀ (P.rho n ^ 2) (P.rho k ^ 2) x -
                greenKernelDEvalLeft L₀ (P.rhot n ^ 2) (P.rho k ^ 2) x) * P.Mseq k‖ *
                P.theta k ≤
              (4 * C_D_p * M_max_p * θ_max_p) * (xi n * P.theta n) /
                (|(n : ℝ) - (k : ℝ)| + 1) := by
            rw [norm_mul]
            calc
              _ ≤ (4 * C_D_p * P.theta n / (|(n : ℝ) - (k : ℝ)| + 1) * xi n) * M_max_p *
                    θ_max_p := by gcongr
              _ = (4 * C_D_p * M_max_p * θ_max_p) * (xi n * P.theta n) /
                    (|(n : ℝ) - (k : ℝ)| + 1) := by ring
          have h2 : ‖(greenKernelDEvalLeft L₀ (P.rho n ^ 2) (P.rhot k ^ 2) x -
                greenKernelDEvalLeft L₀ (P.rhot n ^ 2) (P.rhot k ^ 2) x) * P.Mtseq k‖ *
                P.theta k ≤
              (4 * C_D * θ_max_p ^ 2 * M_max_p) * (xi n * P.theta n) /
                (|(n : ℝ) - (k : ℝ)| + 1) := by
            rw [norm_mul]
            calc
              _ ≤ ((4 * C_D * P.theta n * P.theta k / (|(n : ℝ) - (k : ℝ)| + 1)) * xi n) *
                    M_max_p * θ_max_p := by gcongr
              _ ≤ ((4 * C_D * P.theta n * θ_max_p / (|(n : ℝ) - (k : ℝ)| + 1)) * xi n) *
                    M_max_p * θ_max_p := by gcongr
              _ = (4 * C_D * θ_max_p ^ 2 * M_max_p) * (xi n * P.theta n) /
                    (|(n : ℝ) - (k : ℝ)| + 1) := by ring
          have hnum : ‖(greenKernelDEvalLeft L₀ (P.rho n ^ 2) (P.rho k ^ 2) x -
                  greenKernelDEvalLeft L₀ (P.rhot n ^ 2) (P.rho k ^ 2) x) * P.Mseq k -
                (greenKernelDEvalLeft L₀ (P.rho n ^ 2) (P.rhot k ^ 2) x -
                  greenKernelDEvalLeft L₀ (P.rhot n ^ 2) (P.rhot k ^ 2) x) * P.Mtseq k‖ *
                P.theta k ≤
              (4 * C_D_p * M_max_p * θ_max_p + 4 * C_D * θ_max_p ^ 2 * M_max_p) *
                (xi n * P.theta n) / (|(n : ℝ) - (k : ℝ)| + 1) := by
            calc
              _ ≤ (‖_‖ + ‖_‖) * P.theta k := mul_le_mul_of_nonneg_right (norm_sub_le _ _) hthk
              _ = ‖_‖ * P.theta k + ‖_‖ * P.theta k := by ring
              _ ≤ _ := add_le_add h1 h2
              _ = _ := by ring
          calc
            _ ≤ ((4 * C_D_p * M_max_p * θ_max_p + 4 * C_D * θ_max_p ^ 2 * M_max_p) *
                  (xi n * P.theta n) / (|(n : ℝ) - (k : ℝ)| + 1)) / (xi n * P.theta n) :=
                div_le_div_of_nonneg_right hnum (mul_pos hξn_pos hthn_pos).le
            _ = (4 * C_D_p * M_max_p * θ_max_p + 4 * C_D * θ_max_p ^ 2 * M_max_p) * 1 /
                  (|(n : ℝ) - (k : ℝ)| + 1) := by
                field_simp [hξn_pos.ne', hthn_pos.ne']
            _ ≤ (4 * C_D_p * M_max_p * θ_max_p + 4 * C_D * θ_max_p ^ 2 * M_max_p) *
                  (ξ_inv_p * xi k) / (|(n : ℝ) - (k : ℝ)| + 1) := by gcongr
            _ ≤ C_mix2 * xi k / (|(n : ℝ) - (k : ℝ)| + 1) := by
                have hle : (4 * C_D_p * M_max_p * θ_max_p + 4 * C_D * θ_max_p ^ 2 * M_max_p) *
                    ξ_inv_p ≤ C_mix2 := by
                  calc
                    _ ≤ (4 * C_D_p * M_max_p * θ_max_p + 4 * C_D * θ_max_p ^ 2 * M_max_p) *
                          max 1 ξ_max_p * ξ_inv_p :=
                        mul_le_mul_of_nonneg_right
                          (le_mul_of_one_le_right (by positivity) (le_max_left _ _)) hξ_inv
                    _ ≤ C_mix2 := by dsimp only [C_mix2]; gcongr; exact le_max_right _ _
                calc
                  _ = (4 * C_D_p * M_max_p * θ_max_p + 4 * C_D * θ_max_p ^ 2 * M_max_p) *
                        ξ_inv_p * xi k / (|(n : ℝ) - (k : ℝ)| + 1) := by ring
                  _ ≤ C_mix2 * xi k / (|(n : ℝ) - (k : ℝ)| + 1) := by gcongr
            _ ≤ max C_mix2 C_box_A * xi k / (|(n : ℝ) - (k : ℝ)| + 1) := by
                gcongr; exact le_max_left _ _
    · rcases fin2_cases j with rfl | rfl
      · simp only [scaledALeft_one_zero, kernelBLeft_apply, zPair_one, zPair_zero, betaPair_zero,
          norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hxi_k_pos.le,
          Real.norm_of_nonneg hthk, Real.norm_of_nonneg hthn]
        have hd1 := hsymm_D (P.rhot n) hn_c
        have hnum : ‖greenKernelDEvalLeft L₀ (P.rhot n ^ 2) (P.rho k ^ 2) x‖ * ‖P.Mseq k‖ *
            (xi k * P.theta k) ≤
            (C_D_p * M_max_p * θ_max_p) * P.theta n * xi k / (|(n : ℝ) - (k : ℝ)| + 1) := by
          calc
            _ ≤ (C_D_p * P.theta n / (|(n : ℝ) - (k : ℝ)| + 1)) * M_max_p *
                  (xi k * θ_max_p) := by gcongr
            _ = (C_D_p * M_max_p * θ_max_p) * P.theta n * xi k / (|(n : ℝ) - (k : ℝ)| + 1) := by
                  ring
        calc
          _ ≤ ((C_D_p * M_max_p * θ_max_p) * P.theta n * xi k / (|(n : ℝ) - (k : ℝ)| + 1)) /
                P.theta n := div_le_div_of_nonneg_right hnum hthn
          _ = (C_D_p * M_max_p * θ_max_p) * xi k / (|(n : ℝ) - (k : ℝ)| + 1) := by
                field_simp [hthn_pos.ne']
          _ ≤ C_mix2 * xi k / (|(n : ℝ) - (k : ℝ)| + 1) := by
                have hle : C_D_p * M_max_p * θ_max_p ≤
                    4 * C_D_p * M_max_p * θ_max_p + 4 * C_D * θ_max_p ^ 2 * M_max_p := by
                  have : 0 ≤ 3 * C_D_p * M_max_p * θ_max_p + 4 * C_D * θ_max_p ^ 2 * M_max_p := by
                    positivity
                  linarith only [this]
                have hle1 : C_D_p * M_max_p * θ_max_p ≤ C_mix2 := by
                  calc
                    _ ≤ 4 * C_D_p * M_max_p * θ_max_p + 4 * C_D * θ_max_p ^ 2 * M_max_p := hle
                    _ ≤ (4 * C_D_p * M_max_p * θ_max_p + 4 * C_D * θ_max_p ^ 2 * M_max_p) *
                          max 1 ξ_max_p := le_mul_of_one_le_right (by positivity) (le_max_left _ _)
                    _ ≤ C_mix2 := le_mul_of_one_le_right (by positivity) (le_max_left _ _)
                gcongr
          _ ≤ max C_mix2 C_box_A * xi k / (|(n : ℝ) - (k : ℝ)| + 1) := by
                gcongr; exact le_max_left _ _
      · simp only [scaledALeft_one_one, kernelBLeft_apply, zPair_zero, zPair_one, betaPair_zero,
          betaPair_one, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hthk,
          Real.norm_of_nonneg hthn]
        have hd10 := hsymm_D (P.rhot n) hn_c
        have hd11 := hD n k hn_c hk_c x hx
        have hnum : ‖greenKernelDEvalLeft L₀ (P.rhot n ^ 2) (P.rho k ^ 2) x * P.Mseq k -
              greenKernelDEvalLeft L₀ (P.rhot n ^ 2) (P.rhot k ^ 2) x * P.Mtseq k‖ *
              P.theta k ≤
            (C_D_p * M_max_p * θ_max_p + C_D * θ_max_p ^ 2 * M_max_p) * P.theta n /
              (|(n : ℝ) - (k : ℝ)| + 1) := by
          have h1 : ‖greenKernelDEvalLeft L₀ (P.rhot n ^ 2) (P.rho k ^ 2) x * P.Mseq k‖ *
                P.theta k ≤
              (C_D_p * M_max_p * θ_max_p) * P.theta n / (|(n : ℝ) - (k : ℝ)| + 1) := by
            rw [norm_mul]
            calc
              _ ≤ (C_D_p * P.theta n / (|(n : ℝ) - (k : ℝ)| + 1)) * M_max_p * θ_max_p := by
                    gcongr
              _ = _ := by ring
          have h2 : ‖greenKernelDEvalLeft L₀ (P.rhot n ^ 2) (P.rhot k ^ 2) x * P.Mtseq k‖ *
                P.theta k ≤
              (C_D * θ_max_p ^ 2 * M_max_p) * P.theta n / (|(n : ℝ) - (k : ℝ)| + 1) := by
            rw [norm_mul]
            calc
              _ ≤ (C_D * P.theta n * P.theta k / (|(n : ℝ) - (k : ℝ)| + 1)) * M_max_p *
                    θ_max_p := by gcongr
              _ ≤ (C_D * P.theta n * θ_max_p / (|(n : ℝ) - (k : ℝ)| + 1)) * M_max_p *
                    θ_max_p := by gcongr
              _ = _ := by ring
          calc
            _ ≤ (‖_‖ + ‖_‖) * P.theta k := mul_le_mul_of_nonneg_right (norm_sub_le _ _) hthk
            _ = ‖_‖ * P.theta k + ‖_‖ * P.theta k := by ring
            _ ≤ _ := add_le_add h1 h2
            _ = _ := by ring
        calc
          _ ≤ ((C_D_p * M_max_p * θ_max_p + C_D * θ_max_p ^ 2 * M_max_p) * P.theta n /
                (|(n : ℝ) - (k : ℝ)| + 1)) / P.theta n := div_le_div_of_nonneg_right hnum hthn
          _ = (C_D_p * M_max_p * θ_max_p + C_D * θ_max_p ^ 2 * M_max_p) * 1 /
                (|(n : ℝ) - (k : ℝ)| + 1) := by field_simp [hthn_pos.ne']
          _ ≤ (C_D_p * M_max_p * θ_max_p + C_D * θ_max_p ^ 2 * M_max_p) * (ξ_inv_p * xi k) /
                (|(n : ℝ) - (k : ℝ)| + 1) := by gcongr
          _ ≤ C_mix2 * xi k / (|(n : ℝ) - (k : ℝ)| + 1) := by
              have hle : (C_D_p * M_max_p * θ_max_p + C_D * θ_max_p ^ 2 * M_max_p) * ξ_inv_p ≤
                  C_mix2 := by
                have h1 : C_D_p * M_max_p * θ_max_p + C_D * θ_max_p ^ 2 * M_max_p ≤
                    4 * C_D_p * M_max_p * θ_max_p + 4 * C_D * θ_max_p ^ 2 * M_max_p := by
                  have h3p :
                      0 ≤ 3 * C_D_p * M_max_p * θ_max_p + 3 * C_D * θ_max_p ^ 2 * M_max_p := by
                    positivity
                  linarith only [h3p]
                calc
                  _ ≤ (4 * C_D_p * M_max_p * θ_max_p + 4 * C_D * θ_max_p ^ 2 * M_max_p) *
                        ξ_inv_p := mul_le_mul_of_nonneg_right h1 hξ_inv
                  _ ≤ (4 * C_D_p * M_max_p * θ_max_p + 4 * C_D * θ_max_p ^ 2 * M_max_p) *
                        max 1 ξ_max_p * ξ_inv_p :=
                      mul_le_mul_of_nonneg_right
                        (le_mul_of_one_le_right (by positivity) (le_max_left _ _)) hξ_inv
                  _ ≤ C_mix2 := by dsimp only [C_mix2]; gcongr; exact le_max_right _ _
              calc
                _ = (C_D_p * M_max_p * θ_max_p + C_D * θ_max_p ^ 2 * M_max_p) * ξ_inv_p * xi k /
                      (|(n : ℝ) - (k : ℝ)| + 1) := by ring
                _ ≤ C_mix2 * xi k / (|(n : ℝ) - (k : ℝ)| + 1) := by gcongr
          _ ≤ max C_mix2 C_box_A * xi k / (|(n : ℝ) - (k : ℝ)| + 1) := by
              gcongr; exact le_max_left _ _
  · push Not at hn_tail
    have hD_pref : ∀ i' j' : Fin 2,
        ‖greenKernelDEvalLeft L₀ (zPair (fun m ↦ P.rho m ^ 2) (fun m ↦ P.rhot m ^ 2) n i')
          (zPair (fun m ↦ P.rho m ^ 2) (fun m ↦ P.rhot m ^ 2) k j') x‖ ≤ D_box := by
      intro i' j'
      rw [greenKernelDEvalLeft_eq_integral L₀ _ _ hx, norm_mul, norm_pow]
      have hsub : Icc 0 x ⊆ Icc 0 L₀.b := Icc_subset_Icc le_rfl hx.2
      have hphi_bd : ∀ {m : ℕ} (hm : m < K_s) (s' : Fin 2) {t : ℝ} (ht : t ∈ Icc 0 L₀.b),
          ‖L₀.phiLeft (zPair (fun q ↦ P.rho q ^ 2) (fun q ↦ P.rhot q ^ 2) m s') t‖ ≤
            max M_φ (C_φ * θ_max_p) := fun {m} hm s' {t} ht ↦ by
        rcases fin2_cases s' with rfl | rfl
        · rw [zPair_zero]; exact (hpref_phi m hm t ht).trans (le_max_left _ _)
        · rw [zPair_one]
          have h1 := hphi m (mem_closedBall_self (by norm_num)) t ht
          have h2 : C_φ * P.theta m ≤ C_φ * θ_max_p :=
            mul_le_mul_of_nonneg_left (hθ_max_lt m hm.le) hC_φ
          exact (h1.trans h2).trans (le_max_right _ _)
      have hcont : ContinuousOn
          (fun t ↦ L₀.phiLeft (zPair (fun m ↦ P.rho m ^ 2) (fun m ↦ P.rhot m ^ 2) n i') t *
            L₀.phiLeft (zPair (fun m ↦ P.rho m ^ 2) (fun m ↦ P.rhot m ^ 2) k j') t)
          (uIcc 0 x) := by
        rw [uIcc_of_le hx.1]
        exact ((L₀.phi_isJumpODESol _).1.1.mono hsub).mul
          ((L₀.phi_isJumpODESol _).1.1.mono hsub)
      have hint_le :
          ‖∫ t in (0 : ℝ)..x,
            L₀.phiLeft (zPair (fun m ↦ P.rho m ^ 2) (fun m ↦ P.rhot m ^ 2) n i') t *
            L₀.phiLeft (zPair (fun m ↦ P.rho m ^ 2) (fun m ↦ P.rhot m ^ 2) k j') t‖ ≤
          ∫ _t in (0 : ℝ)..x, (max M_φ (C_φ * θ_max_p)) ^ 2 := by
        refine (intervalIntegral.norm_integral_le_integral_norm hx.1).trans
          (intervalIntegral.integral_mono_on hx.1 (hcont.norm.intervalIntegrable (μ := volume))
            intervalIntegrable_const fun t ht ↦ ?_)
        rw [norm_mul, sq]
        exact mul_le_mul (hphi_bd hn_tail i' (hsub ht)) (hphi_bd hk_pref j' (hsub ht))
          (norm_nonneg _) (le_trans hM_φ (le_max_left _ _))
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint_le
      calc
        ‖L₀.a₁‖ ^ 2 * ‖∫ t in (0 : ℝ)..x, _‖
            ≤ ‖L₀.a₁‖ ^ 2 * (x * (max M_φ (C_φ * θ_max_p)) ^ 2) :=
              mul_le_mul_of_nonneg_left hint_le (sq_nonneg _)
        _ ≤ ‖L₀.a₁‖ ^ 2 * (L₀.b * (max M_φ (C_φ * θ_max_p)) ^ 2) := by gcongr; exact hx.2
        _ = D_box := by dsimp only [D_box]; ring
    have hB_pref : ∀ i' j' : Fin 2,
        ‖kernelBLeft L₀ (fun m ↦ P.rho m ^ 2) (fun m ↦ P.rhot m ^ 2) P.Mseq P.Mtseq
          n i' k j' x‖ ≤ D_box * M_max_p := fun i' j' ↦ by
      rw [kernelBLeft_apply, norm_mul]
      have hM_j' : ‖betaPair P.Mseq P.Mtseq k j'‖ ≤ M_max_p := by
        rcases fin2_cases j' with rfl | rfl
        · exact hMk
        · exact hMtk
      exact mul_le_mul (hD_pref i' j') hM_j' (norm_nonneg _) hD_box_nn
    have hdiff_le : |(n : ℝ) - (k : ℝ)| + 1 ≤ (K_s : ℝ) + 1 := by
      have hn' : (n : ℝ) ≤ (K_s : ℝ) := by exact_mod_cast hn_tail.le
      have hk' : (k : ℝ) ≤ (K_s : ℝ) := by exact_mod_cast hk_pref.le
      have h1 : |(n : ℝ) - (k : ℝ)| ≤ (K_s : ℝ) := by
        rw [abs_le]; constructor <;> linarith only [hn', hk', Nat.cast_nonneg (α := ℝ) n,
          Nat.cast_nonneg (α := ℝ) k]
      linarith only [h1]
    have hθn_inv : (P.theta n)⁻¹ ≤ θ_inv_p := hθ_inv_lt n hn_tail.le
    have hdm : 0 ≤ D_box * M_max_p * ξ_max_p * θ_max_p := by positivity
    have hA_pt : ‖scaledALeft L₀ (fun j ↦ P.rho j ^ 2) (fun j ↦ P.rhot j ^ 2) P.Mseq P.Mtseq
        xi P.theta (n, i) (k, j) x‖ ≤
        4 * D_box * M_max_p * ξ_max_p * θ_max_p * max θ_inv_p (ξ_inv_p * θ_inv_p) := by
      rcases fin2_cases i with rfl | rfl
      · by_cases hξn : xi n = 0
        · rcases fin2_cases j with rfl | rfl
          · simp only [scaledALeft_zero_zero, hξn, Complex.ofReal_zero, zero_mul, div_zero,
              norm_zero]
            positivity
          · simp only [scaledALeft_zero_one, hξn, Complex.ofReal_zero, zero_mul, div_zero,
              norm_zero]
            positivity
        · have hξn_pos : 0 < xi n := lt_of_le_of_ne (xiSeq_nonneg _ _ _ _ _ n) (Ne.symm hξn)
          have hξn_inv : (xi n)⁻¹ ≤ ξ_inv_p := hξ_inv_lt n hn_tail.le hξn
          rcases fin2_cases j with rfl | rfl
          · rw [scaledALeft_zero_zero, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_real,
              Complex.norm_real, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg hxi_k_pos.le, Real.norm_of_nonneg hthk,
              Real.norm_of_nonneg hξn_pos.le, Real.norm_of_nonneg hthn]
            calc
              _ ≤ (‖kernelBLeft L₀ _ _ P.Mseq P.Mtseq n 0 k 0 x‖ +
                    ‖kernelBLeft L₀ _ _ P.Mseq P.Mtseq n 1 k 0 x‖) * (xi k * P.theta k) *
                    ((xi n)⁻¹ * (P.theta n)⁻¹) := by
                  rw [div_eq_mul_inv, mul_inv]; gcongr; exact norm_sub_le _ _
              _ ≤ (D_box * M_max_p + D_box * M_max_p) * (ξ_max_p * θ_max_p) *
                    (ξ_inv_p * θ_inv_p) :=
                  mul_le_mul (mul_le_mul (add_le_add (hB_pref 0 0) (hB_pref 1 0))
                    (mul_le_mul hξk_max hθk_max hthk hξ_m0) (by positivity) (by positivity))
                    (mul_le_mul hξn_inv hθn_inv (inv_nonneg.mpr hthn) hξ_inv)
                    (by positivity) (by positivity)
              _ ≤ 4 * D_box * M_max_p * ξ_max_p * θ_max_p * max θ_inv_p (ξ_inv_p * θ_inv_p) := by
                  have h1 : 2 * D_box * M_max_p * ξ_max_p * θ_max_p * (ξ_inv_p * θ_inv_p) ≤
                      4 * D_box * M_max_p * ξ_max_p * θ_max_p * max θ_inv_p (ξ_inv_p * θ_inv_p) :=
                    mul_le_mul (by linarith only [hdm]) (le_max_right _ _) (by positivity)
                      (by positivity)
                  linarith only [h1]
          · rw [scaledALeft_zero_one, norm_div, norm_mul, Complex.norm_real, norm_mul,
              Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hthk,
              Real.norm_of_nonneg hξn_pos.le, Real.norm_of_nonneg hthn]
            have htri : ‖kernelBLeft L₀ (fun m ↦ P.rho m ^ 2) (fun m ↦ P.rhot m ^ 2) P.Mseq
                  P.Mtseq n 0 k 0 x -
                kernelBLeft L₀ (fun m ↦ P.rho m ^ 2) (fun m ↦ P.rhot m ^ 2) P.Mseq P.Mtseq
                  n 1 k 0 x -
                kernelBLeft L₀ (fun m ↦ P.rho m ^ 2) (fun m ↦ P.rhot m ^ 2) P.Mseq P.Mtseq
                  n 0 k 1 x +
                kernelBLeft L₀ (fun m ↦ P.rho m ^ 2) (fun m ↦ P.rhot m ^ 2) P.Mseq P.Mtseq
                  n 1 k 1 x‖ ≤ 4 * (D_box * M_max_p) := by
              have h1 := norm_add_le
                (kernelBLeft L₀ (fun m ↦ P.rho m ^ 2) (fun m ↦ P.rhot m ^ 2) P.Mseq P.Mtseq
                    n 0 k 0 x -
                  kernelBLeft L₀ (fun m ↦ P.rho m ^ 2) (fun m ↦ P.rhot m ^ 2) P.Mseq P.Mtseq
                    n 1 k 0 x -
                  kernelBLeft L₀ (fun m ↦ P.rho m ^ 2) (fun m ↦ P.rhot m ^ 2) P.Mseq P.Mtseq
                    n 0 k 1 x)
                (kernelBLeft L₀ (fun m ↦ P.rho m ^ 2) (fun m ↦ P.rhot m ^ 2) P.Mseq P.Mtseq
                  n 1 k 1 x)
              have h2 := norm_sub_le
                (kernelBLeft L₀ (fun m ↦ P.rho m ^ 2) (fun m ↦ P.rhot m ^ 2) P.Mseq P.Mtseq
                    n 0 k 0 x -
                  kernelBLeft L₀ (fun m ↦ P.rho m ^ 2) (fun m ↦ P.rhot m ^ 2) P.Mseq P.Mtseq
                    n 1 k 0 x)
                (kernelBLeft L₀ (fun m ↦ P.rho m ^ 2) (fun m ↦ P.rhot m ^ 2) P.Mseq P.Mtseq
                  n 0 k 1 x)
              have h3 := norm_sub_le
                (kernelBLeft L₀ (fun m ↦ P.rho m ^ 2) (fun m ↦ P.rhot m ^ 2) P.Mseq P.Mtseq
                  n 0 k 0 x)
                (kernelBLeft L₀ (fun m ↦ P.rho m ^ 2) (fun m ↦ P.rhot m ^ 2) P.Mseq P.Mtseq
                  n 1 k 0 x)
              linarith only [h1, h2, h3, hB_pref 0 0, hB_pref 1 0, hB_pref 0 1, hB_pref 1 1]
            calc
              _ ≤ 4 * (D_box * M_max_p) * θ_max_p * (ξ_inv_p * θ_inv_p) := by
                  rw [div_eq_mul_inv, mul_inv]
                  exact mul_le_mul (mul_le_mul htri hθk_max hthk (by positivity))
                    (mul_le_mul hξn_inv hθn_inv (inv_nonneg.mpr hthn) hξ_inv)
                    (by positivity) (by positivity)
              _ ≤ 4 * D_box * M_max_p * ξ_max_p * θ_max_p * max θ_inv_p (ξ_inv_p * θ_inv_p) := by
                  have h1 : 4 * D_box * M_max_p * 1 * θ_max_p * (ξ_inv_p * θ_inv_p) ≤
                      4 * D_box * M_max_p * ξ_max_p * θ_max_p * max θ_inv_p (ξ_inv_p * θ_inv_p) :=
                    mul_le_mul (mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hξ_max (by positivity)) hθ_m0)
                      (le_max_right _ _) (by positivity) (by positivity)
                  linarith only [h1]
      · rcases fin2_cases j with rfl | rfl
        · rw [scaledALeft_one_zero, norm_div, norm_mul, norm_mul, Complex.norm_real,
            Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg hxi_k_pos.le, Real.norm_of_nonneg hthk, Real.norm_of_nonneg hthn]
          calc
            _ ≤ D_box * M_max_p * (ξ_max_p * θ_max_p) * θ_inv_p := by
                rw [div_eq_mul_inv]
                exact mul_le_mul (mul_le_mul (hB_pref 1 0) (mul_le_mul hξk_max hθk_max hthk hξ_m0)
                  (by positivity) (by positivity)) hθn_inv (inv_nonneg.mpr hthn) (by positivity)
            _ ≤ 4 * D_box * M_max_p * ξ_max_p * θ_max_p * max θ_inv_p (ξ_inv_p * θ_inv_p) := by
                have h1 : 1 * D_box * M_max_p * ξ_max_p * θ_max_p * θ_inv_p ≤
                    4 * D_box * M_max_p * ξ_max_p * θ_max_p * max θ_inv_p (ξ_inv_p * θ_inv_p) :=
                  mul_le_mul (by linarith only [hdm]) (le_max_left _ _) (by positivity)
                    (by positivity)
                linarith only [h1]
        · rw [scaledALeft_one_one, norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg hthk, Real.norm_of_nonneg hthn]
          calc
            _ ≤ (‖kernelBLeft L₀ _ _ P.Mseq P.Mtseq n 1 k 0 x‖ +
                  ‖kernelBLeft L₀ _ _ P.Mseq P.Mtseq n 1 k 1 x‖) * P.theta k * (P.theta n)⁻¹ := by
                rw [div_eq_mul_inv]; gcongr; exact norm_sub_le _ _
            _ ≤ (D_box * M_max_p + D_box * M_max_p) * θ_max_p * θ_inv_p :=
                mul_le_mul (mul_le_mul (add_le_add (hB_pref 1 0) (hB_pref 1 1)) hθk_max hthk
                  (by positivity)) hθn_inv (inv_nonneg.mpr hthn) (by positivity)
            _ ≤ 4 * D_box * M_max_p * ξ_max_p * θ_max_p * max θ_inv_p (ξ_inv_p * θ_inv_p) := by
                have hdm' : 0 ≤ D_box * M_max_p := mul_nonneg hD_box_nn hM_max
                have h1 : 2 * D_box * M_max_p * 1 * θ_max_p * θ_inv_p ≤
                    4 * D_box * M_max_p * ξ_max_p * θ_max_p * max θ_inv_p (ξ_inv_p * θ_inv_p) :=
                  mul_le_mul (mul_le_mul_of_nonneg_right
                    (mul_le_mul (by linarith only [hdm']) hξ_max zero_le_one (by positivity)) hθ_m0)
                    (le_max_left _ _) (by positivity) (by positivity)
                linarith only [h1]
    rw [le_div_iff₀ hden_pos]
    calc
      ‖scaledALeft L₀ (fun j ↦ P.rho j ^ 2) (fun j ↦ P.rhot j ^ 2) P.Mseq P.Mtseq xi P.theta
            (n, i) (k, j) x‖ * (|(n : ℝ) - (k : ℝ)| + 1)
          ≤ (4 * D_box * M_max_p * ξ_max_p * θ_max_p * max θ_inv_p (ξ_inv_p * θ_inv_p)) *
              ((K_s : ℝ) + 1) :=
            mul_le_mul hA_pt hdiff_le hden_pos.le (by positivity)
      _ = (4 * D_box * M_max_p * ξ_max_p * θ_max_p * max θ_inv_p (ξ_inv_p * θ_inv_p) *
            ((K_s : ℝ) + 1)) * 1 := by ring
      _ ≤ (4 * D_box * M_max_p * ξ_max_p * θ_max_p * max θ_inv_p (ξ_inv_p * θ_inv_p) *
            ((K_s : ℝ) + 1)) * (ξ_inv_p * xi k) := by gcongr
      _ = C_box_A * xi k := by dsimp only [C_box_A]; ring
      _ ≤ max C_mix2 C_box_A * xi k := mul_le_mul_of_nonneg_right (le_max_right _ _) hxi_k_pos.le

/-- **Eq. `(3.4)` off-diagonal kernel bound on `scaledALeft`** over `[0, b]`. -/
theorem scaledALeft_kernel_bound {L Ltilde L₀ : JumpSturmLiouville}
    [IsRegularJumpSL L] [IsRegularJumpSL Ltilde] [IsRegularJumpSL L₀]
    (hT : L.T = Ltilde.T) (hb : L.b = Ltilde.b) (ha₁ : L.a₁ = Ltilde.a₁)
    (ha₂ : L.a₂ = Ltilde.a₂) (hd₁ : L.d₁ = Ltilde.d₁)
    (hb₀ : L₀.b = L.b) (ha₁₀ : L₀.a₁ = L.a₁)
    (P : SpectralPairing L Ltilde) :
    ∃ C ≥ (0 : ℝ), ∀ u v : SpectralMapIdx, ∀ x ∈ Icc 0 L₀.b,
      ‖scaledALeft L₀ P.lam P.lamt P.Mseq P.Mtseq
          (xiSeq P.rho P.rhot P.Mseq P.Mtseq P.theta) P.theta u v x‖ ≤
        C * xiSeq P.rho P.rhot P.Mseq P.Mtseq P.theta v.1 /
          (|(u.1 : ℝ) - (v.1 : ℝ)| + 1) := by
  let xi := xiSeq P.rho P.rhot P.Mseq P.Mtseq P.theta
  obtain ⟨K_s, hball⟩ := rho_tail_closedBall hT hb ha₁ ha₂ hd₁ P
  obtain ⟨C_D, hC_D, hD⟩ := greenKernelDEvalLeft_ball_bound hT hb ha₁ ha₂ hd₁ hb₀ ha₁₀ P
  obtain ⟨C_D_p, hC_D_p, hD_p⟩ :=
    greenKernelDEvalLeft_rho_pref_ball_bound hT hb ha₁ ha₂ hd₁ hb₀ ha₁₀ P K_s
  obtain ⟨C_φ, hC_φ, hphi⟩ := phiLeft_ball_theta_bound hT hb ha₁ ha₂ hd₁ hb₀ ha₁₀ P
  obtain ⟨M_φ, hM_φ, _, _, hpref_phi⟩ := phi_and_deriv_pref_bound (L₀ := L₀) P K_s
  obtain ⟨C_M, hC_M, hM_bd⟩ := Mseq_mul_theta_sq_bound hT hb ha₁ ha₂ hd₁ P
  set θ_inv_p : ℝ :=
    (Finset.range (K_s + 1)).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩ (fun j ↦ (P.theta j)⁻¹)
  set θ_max_p : ℝ :=
    max 1 ((Finset.range (K_s + 1)).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩ (fun j ↦ P.theta j))
  set ξ_max_p : ℝ :=
    max 1 ((Finset.range (K_s + 1)).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩ (fun j ↦ xi j))
  set ξ_inv_p : ℝ :=
    (Finset.range (K_s + 1)).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩
      (fun j ↦ if xi j = 0 then 0 else (xi j)⁻¹)
  set M_max_p : ℝ :=
    (Finset.range (K_s + 1)).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩
      (fun j ↦ max ‖P.Mseq j‖ ‖P.Mtseq j‖)
  have hθ_inv_p : 0 ≤ θ_inv_p :=
    (inv_nonneg.mpr (P.theta_pos 0).le).trans (Finset.le_sup' (fun j ↦ (P.theta j)⁻¹)
      (Finset.mem_range.mpr (Nat.zero_lt_succ K_s)))
  have hθ_max_p : 1 ≤ θ_max_p := le_max_left _ _
  have hξ_max_p : 1 ≤ ξ_max_p := le_max_left _ _
  have hξ_inv_p : 0 ≤ ξ_inv_p := by
    have h0 : 0 ≤ if xi 0 = 0 then 0 else (xi 0)⁻¹ := by
      split_ifs
      · exact le_rfl
      · exact inv_nonneg.mpr (xiSeq_nonneg P.rho P.rhot P.Mseq P.Mtseq P.theta 0)
    exact h0.trans (Finset.le_sup' (fun j ↦ if xi j = 0 then 0 else (xi j)⁻¹)
      (Finset.mem_range.mpr (Nat.zero_lt_succ K_s)))
  have hM_max_p : 0 ≤ M_max_p :=
    (le_trans (norm_nonneg _) (le_max_left _ _)).trans (Finset.le_sup'
      (fun j ↦ max ‖P.Mseq j‖ ‖P.Mtseq j‖)
      (Finset.mem_range.mpr (Nat.zero_lt_succ K_s)))
  set C_tail : ℝ := max (4 * C_D * C_M + C_D) (16 * C_D * C_M + 4 * C_D)
  set C_mix1 : ℝ := (C_D_p + C_D * θ_max_p) * C_M * ξ_inv_p * θ_inv_p +
    ((4 * C_D_p * C_M + C_D_p) * ξ_inv_p * θ_inv_p + C_tail * θ_max_p * ξ_inv_p)
  set D_box : ℝ := ‖L₀.a₁‖ ^ 2 * L₀.b * (max M_φ (C_φ * θ_max_p)) ^ 2
  set C_mix2 : ℝ :=
    (4 * C_D_p * M_max_p * θ_max_p + 4 * C_D * θ_max_p ^ 2 * M_max_p) * max 1 ξ_max_p *
      max 1 ξ_inv_p
  set C_box_A : ℝ := 4 * D_box * M_max_p * ξ_max_p * θ_max_p *
    max θ_inv_p (ξ_inv_p * θ_inv_p) * ((K_s : ℝ) + 1) * ξ_inv_p
  set C_all : ℝ := max (max C_tail C_mix1) (max C_mix2 C_box_A)
  have hC_tail : 0 ≤ C_tail := le_trans (by positivity) (le_max_left _ _)
  have hC_all : 0 ≤ C_all := le_trans (le_trans hC_tail (le_max_left _ _)) (le_max_left _ _)
  refine ⟨C_all, hC_all, fun ⟨n, i⟩ ⟨k, j⟩ x hx ↦ ?_⟩
  rw [← pair_lam_eq' P, ← pair_lamt_eq' P]
  have hthk_pos := P.theta_pos k
  have hxi_k := xiSeq_nonneg P.rho P.rhot P.Mseq P.Mtseq P.theta k
  have hden_pos : 0 < |(n : ℝ) - (k : ℝ)| + 1 := by positivity
  by_cases hξk : xi k = 0
  · obtain ⟨hrho_k, hM_k⟩ := eq_of_xiSeq_eq_zero hthk_pos hξk
    have hlam_k : P.rho k ^ 2 = P.rhot k ^ 2 := by rw [hrho_k]
    dsimp only [xi] at hξk
    have hA0 : scaledALeft L₀ (fun j ↦ P.rho j ^ 2) (fun j ↦ P.rhot j ^ 2) P.Mseq P.Mtseq
        (xiSeq P.rho P.rhot P.Mseq P.Mtseq P.theta) P.theta (n, i) (k, j) x = 0 := by
      rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
      · simp only [scaledALeft_zero_zero, hξk, Complex.ofReal_zero]; ring
      · simp only [scaledALeft_zero_one, kernelBLeft_apply, zPair_zero, zPair_one, betaPair_zero,
          betaPair_one, hlam_k, hM_k]; ring
      · simp only [scaledALeft_one_zero, hξk, Complex.ofReal_zero]; ring
      · simp only [scaledALeft_one_one, kernelBLeft_apply, zPair_zero, zPair_one, betaPair_zero,
          betaPair_one, hlam_k, hM_k]; ring
    rw [hA0, norm_zero]
    positivity
  · by_cases hk_tail : K_s ≤ k
    · refine (scaledALeft_kernel_bound_k_tail hC_D hC_D_p hC_M hθ_max_p hθ_inv_p hξ_inv_p hball
        hD hD_p hM_bd
        (fun m hm ↦ (Finset.le_sup' (fun q ↦ P.theta q)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))).trans (le_max_right _ _))
        (fun m hm ↦ Finset.le_sup' (fun q ↦ (P.theta q)⁻¹)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)))
        (fun m hm hξm ↦ by
          have h := Finset.le_sup' (fun q ↦ if xi q = 0 then 0 else (xi q)⁻¹)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
          rwa [ite_eq_right_iff.mpr fun h' ↦ absurd h' hξm] at h)
        hk_tail hx).trans ?_
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hxi_k) hden_pos.le
    · push Not at hk_tail
      refine (scaledALeft_kernel_bound_k_pref hC_D hC_D_p hC_φ.le hM_φ hθ_max_p hθ_inv_p
        hξ_max_p hξ_inv_p hM_max_p hball hD hD_p (fun n hn x hx ↦ (hpref_phi n hn x hx).1) hphi
        (fun m hm ↦ (Finset.le_sup' (fun q ↦ P.theta q)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))).trans (le_max_right _ _))
        (fun m hm ↦ Finset.le_sup' (fun q ↦ (P.theta q)⁻¹)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)))
        (fun m hm ↦ (Finset.le_sup' (fun q ↦ xi q)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))).trans (le_max_right _ _))
        (fun m hm hξm ↦ by
          have h := Finset.le_sup' (fun q ↦ if xi q = 0 then 0 else (xi q)⁻¹)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
          rwa [ite_eq_right_iff.mpr fun h' ↦ absurd h' hξm] at h)
        (fun m hm ↦ ⟨le_trans (le_max_left _ _) (Finset.le_sup'
            (fun q ↦ max ‖P.Mseq q‖ ‖P.Mtseq q‖)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))),
          le_trans (le_max_right _ _) (Finset.le_sup' (fun q ↦ max ‖P.Mseq q‖ ‖P.Mtseq q‖)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)))⟩)
        hk_tail hξk hx).trans ?_
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hxi_k) hden_pos.le

/-- `HasMainEqKernelBound` certificate for `scaledALeft L₀` at every `x ∈ Icc 0 L₀.b`. -/
theorem hasMainEqKernelBound_scaledALeft {L Ltilde L₀ : JumpSturmLiouville}
    [IsRegularJumpSL L] [IsRegularJumpSL Ltilde] [IsRegularJumpSL L₀]
    (hT : L.T = Ltilde.T) (hb : L.b = Ltilde.b) (ha₁ : L.a₁ = Ltilde.a₁)
    (ha₂ : L.a₂ = Ltilde.a₂) (hd₁ : L.d₁ = Ltilde.d₁)
    (hb₀ : L₀.b = L.b) (ha₁₀ : L₀.a₁ = L.a₁)
    (P : SpectralPairing L Ltilde) :
    ∀ x ∈ Icc 0 L₀.b,
      HasMainEqKernelBound (xiSeq P.rho P.rhot P.Mseq P.Mtseq P.theta)
        (fun u v ↦ scaledALeft L₀ P.lam P.lamt P.Mseq P.Mtseq
          (xiSeq P.rho P.rhot P.Mseq P.Mtseq P.theta) P.theta u v x) := by
  obtain ⟨C₀, hC₀, hxi⟩ := xiSeq_asymp_bound hT hb ha₁ ha₂ hd₁ P
  obtain ⟨C₁, hC₁, hA⟩ := scaledALeft_kernel_bound hT hb ha₁ ha₂ hd₁ hb₀ ha₁₀ P
  intro x hx
  rw [← pair_lam_eq' P, ← pair_lamt_eq' P]
  exact hasMainEqKernelBound_scaledA_left L₀ P.rho P.rhot P.Mseq P.Mtseq P.theta x
    ⟨C₀, hC₀, hxi⟩ ⟨C₁, hC₁, fun u v ↦ by
      simpa only [pair_lam_eq' P, pair_lamt_eq' P] using hA u v x hx⟩

end Papers.arxiv_2402_05697
