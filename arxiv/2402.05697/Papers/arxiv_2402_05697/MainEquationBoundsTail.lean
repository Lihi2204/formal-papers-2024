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

public import Papers.arxiv_2402_05697.MainEquationFAndPrefBounds

/-!
# Tail Matrix Kernel Bounds for Eq. `(3.4)` (`MainEquationBoundsTail`)

This module proves the tail-column bounds `scaledALeft_one_one_tail` and
`scaledALeft_kernel_bound_k_tail` (when `K_s ≤ k`) on `[0, b]` for V. A. Yurko,
*"Global Solution of the Inverse Spectral Problem for Differential Operators on a Finite Interval
with Complex Weights"* (`arXiv:2402.05697v1`).

## Main declarations

* `scaledALeft_one_one_tail`: `(1, 1)` block bound on `scaledALeft L₀` for
  `P.rho k ∈ B(P.rhot k, 1/4)`.
* `scaledALeft_kernel_bound_k_tail`: full Eq. `(3.4)` bound on `scaledALeft L₀ (n, i) (k, j) x`
  for tail columns `K_s ≤ k`.

## Source correspondence

* `main.tex` (`arXiv:2402.05697v1`), lines 360–398.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped Interval

namespace Papers.arxiv_2402_05697

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

/-- Tail `(1, 1)` block bound on `scaledALeft L₀` when `P.rho k ∈ closedBall (P.rhot k) (1 / 4)`. -/
theorem scaledALeft_one_one_tail {L Ltilde L₀ : JumpSturmLiouville}
    {P : SpectralPairing L Ltilde} {C_D C_M : ℝ} (hC_D : 0 ≤ C_D) (hC_M : 0 ≤ C_M)
    (hD : ∀ (n k : ℕ) {z₁ z₂ : ℂ},
      z₁ ∈ closedBall (P.rhot n) (1 / 2) → z₂ ∈ closedBall (P.rhot k) (1 / 2) →
      ∀ x ∈ Icc 0 L₀.b, ‖greenKernelDEvalLeft L₀ (z₁ ^ 2) (z₂ ^ 2) x‖ ≤
        C_D * P.theta n * P.theta k / (|(n : ℝ) - (k : ℝ)| + 1))
    (hM_bd : ∀ k : ℕ, ‖P.Mseq k‖ * P.theta k ^ 2 ≤ C_M ∧ ‖P.Mtseq k‖ * P.theta k ^ 2 ≤ C_M)
    {n k : ℕ} {x : ℝ} (hk_b : P.rho k ∈ closedBall (P.rhot k) (1 / 4)) (hx : x ∈ Icc 0 L₀.b) :
    ‖scaledALeft L₀ (fun j ↦ P.rho j ^ 2) (fun j ↦ P.rhot j ^ 2) P.Mseq P.Mtseq
        (xiSeq P.rho P.rhot P.Mseq P.Mtseq P.theta) P.theta (n, 1) (k, 1) x‖ ≤
      (4 * C_D * C_M + C_D) * xiSeq P.rho P.rhot P.Mseq P.Mtseq P.theta k /
        (|(n : ℝ) - (k : ℝ)| + 1) := by
  let xi := xiSeq P.rho P.rhot P.Mseq P.Mtseq P.theta
  have hthn := (P.theta_pos n).le
  have hthk := (P.theta_pos k).le
  have hthn_ne : P.theta n ≠ 0 := (P.theta_pos n).ne'
  have hxi_k : 0 ≤ xi k := xiSeq_nonneg P.rho P.rhot P.Mseq P.Mtseq P.theta k
  have hk_b2 : P.rho k ∈ closedBall (P.rhot k) (1 / 2) :=
    closedBall_subset_closedBall (by norm_num) hk_b
  have hn_b2 : P.rhot n ∈ closedBall (P.rhot n) (1 / 2) := mem_closedBall_self (by norm_num)
  have hM_diff : ‖P.Mseq k - P.Mtseq k‖ * P.theta k ^ 2 ≤ xi k := by
    dsimp only [xi]; rw [xiSeq_apply]; linarith only [norm_nonneg (P.rho k - P.rhot k)]
  simp only [scaledALeft_one_one, kernelBLeft_apply, zPair_zero, zPair_one, betaPair_zero,
    betaPair_one, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hthk,
    Real.norm_of_nonneg hthn]
  set D10 := greenKernelDEvalLeft L₀ (P.rhot n ^ 2) (P.rho k ^ 2) x
  set D11 := greenKernelDEvalLeft L₀ (P.rhot n ^ 2) (P.rhot k ^ 2) x
  have hsplit : D10 * P.Mseq k - D11 * P.Mtseq k =
      (D10 - D11) * P.Mtseq k + D10 * (P.Mseq k - P.Mtseq k) := by ring
  have hb_diff := greenKernelDEvalLeft_diff_snd hC_D hD hn_b2 hk_b hx
  have hb_d10 := hD n k hn_b2 hk_b2 x hx
  have h1 : ‖(D10 - D11) * P.Mtseq k‖ * P.theta k ≤
      (4 * C_D * C_M) * P.theta n * xi k / (|(n : ℝ) - (k : ℝ)| + 1) := by
    rw [norm_mul]
    calc
      ‖D10 - D11‖ * ‖P.Mtseq k‖ * P.theta k
          ≤ ((4 * C_D * P.theta n * P.theta k / (|(n : ℝ) - (k : ℝ)| + 1)) * xi k) *
              ‖P.Mtseq k‖ * P.theta k := by gcongr
      _ = (4 * C_D * P.theta n * (‖P.Mtseq k‖ * P.theta k ^ 2) * xi k) /
            (|(n : ℝ) - (k : ℝ)| + 1) := by ring
      _ ≤ (4 * C_D * P.theta n * C_M * xi k) / (|(n : ℝ) - (k : ℝ)| + 1) := by
            gcongr; exact (hM_bd k).2
      _ = (4 * C_D * C_M) * P.theta n * xi k / (|(n : ℝ) - (k : ℝ)| + 1) := by ring
  have h2 : ‖D10 * (P.Mseq k - P.Mtseq k)‖ * P.theta k ≤
      C_D * P.theta n * xi k / (|(n : ℝ) - (k : ℝ)| + 1) := by
    rw [norm_mul]
    calc
      ‖D10‖ * ‖P.Mseq k - P.Mtseq k‖ * P.theta k
          ≤ (C_D * P.theta n * P.theta k / (|(n : ℝ) - (k : ℝ)| + 1)) *
              ‖P.Mseq k - P.Mtseq k‖ * P.theta k := by gcongr
      _ = C_D * P.theta n * (‖P.Mseq k - P.Mtseq k‖ * P.theta k ^ 2) /
            (|(n : ℝ) - (k : ℝ)| + 1) := by ring
      _ ≤ C_D * P.theta n * xi k / (|(n : ℝ) - (k : ℝ)| + 1) := by gcongr
  have hnum : ‖D10 * P.Mseq k - D11 * P.Mtseq k‖ * P.theta k ≤
      (4 * C_D * C_M + C_D) * P.theta n * xi k / (|(n : ℝ) - (k : ℝ)| + 1) := by
    calc
      ‖D10 * P.Mseq k - D11 * P.Mtseq k‖ * P.theta k
          ≤ (‖(D10 - D11) * P.Mtseq k‖ + ‖D10 * (P.Mseq k - P.Mtseq k)‖) * P.theta k := by
            rw [hsplit]; exact mul_le_mul_of_nonneg_right (norm_add_le _ _) hthk
      _ = ‖(D10 - D11) * P.Mtseq k‖ * P.theta k + ‖D10 * (P.Mseq k - P.Mtseq k)‖ * P.theta k := by
            ring
      _ ≤ (4 * C_D * C_M) * P.theta n * xi k / (|(n : ℝ) - (k : ℝ)| + 1) +
            C_D * P.theta n * xi k / (|(n : ℝ) - (k : ℝ)| + 1) := add_le_add h1 h2
      _ = (4 * C_D * C_M + C_D) * P.theta n * xi k / (|(n : ℝ) - (k : ℝ)| + 1) := by ring
  calc
    ‖D10 * P.Mseq k - D11 * P.Mtseq k‖ * P.theta k / P.theta n
        ≤ ((4 * C_D * C_M + C_D) * P.theta n * xi k / (|(n : ℝ) - (k : ℝ)| + 1)) / P.theta n :=
          div_le_div_of_nonneg_right hnum hthn
    _ = (4 * C_D * C_M + C_D) * xi k / (|(n : ℝ) - (k : ℝ)| + 1) := by field_simp [hthn_ne]

/-- Tail-column Eq. `(3.4)` bound on `scaledALeft L₀ (n, i) (k, j) x` when `K_s ≤ k`. -/
theorem scaledALeft_kernel_bound_k_tail {L Ltilde L₀ : JumpSturmLiouville}
    {P : SpectralPairing L Ltilde} {K_s : ℕ}
    {C_D C_D_p C_M θ_max_p θ_inv_p ξ_inv_p : ℝ}
    (hC_D : 0 ≤ C_D) (hC_D_p : 0 ≤ C_D_p) (hC_M : 0 ≤ C_M)
    (hθ_max : 1 ≤ θ_max_p) (hθ_inv : 0 ≤ θ_inv_p) (hξ_inv : 0 ≤ ξ_inv_p)
    (hball : ∀ k ≥ K_s, P.rho k ∈ closedBall (P.rhot k) (1 / 4))
    (hD : ∀ (n k : ℕ) {z₁ z₂ : ℂ},
      z₁ ∈ closedBall (P.rhot n) (1 / 2) → z₂ ∈ closedBall (P.rhot k) (1 / 2) →
      ∀ x ∈ Icc 0 L₀.b, ‖greenKernelDEvalLeft L₀ (z₁ ^ 2) (z₂ ^ 2) x‖ ≤
        C_D * P.theta n * P.theta k / (|(n : ℝ) - (k : ℝ)| + 1))
    (hD_p : ∀ n < K_s, ∀ (k : ℕ) {z₂ : ℂ}, z₂ ∈ closedBall (P.rhot k) (1 / 2) →
      ∀ x ∈ Icc 0 L₀.b, ‖greenKernelDEvalLeft L₀ (P.rho n ^ 2) (z₂ ^ 2) x‖ ≤
        C_D_p * P.theta k / (|(n : ℝ) - (k : ℝ)| + 1))
    (hM_bd : ∀ k : ℕ, ‖P.Mseq k‖ * P.theta k ^ 2 ≤ C_M ∧ ‖P.Mtseq k‖ * P.theta k ^ 2 ≤ C_M)
    (hθ_max_lt : ∀ m ≤ K_s, P.theta m ≤ θ_max_p)
    (hθ_inv_lt : ∀ m ≤ K_s, (P.theta m)⁻¹ ≤ θ_inv_p)
    (hξ_inv_lt : ∀ m ≤ K_s, xiSeq P.rho P.rhot P.Mseq P.Mtseq P.theta m ≠ 0 →
      (xiSeq P.rho P.rhot P.Mseq P.Mtseq P.theta m)⁻¹ ≤ ξ_inv_p)
    {n k : ℕ} {i j : Fin 2} {x : ℝ} (hk_tail : K_s ≤ k) (hx : x ∈ Icc 0 L₀.b) :
    let xi := xiSeq P.rho P.rhot P.Mseq P.Mtseq P.theta
    let C_tail := max (4 * C_D * C_M + C_D) (16 * C_D * C_M + 4 * C_D)
    let C_mix1 := (C_D_p + C_D * θ_max_p) * C_M * ξ_inv_p * θ_inv_p +
      ((4 * C_D_p * C_M + C_D_p) * ξ_inv_p * θ_inv_p + C_tail * θ_max_p * ξ_inv_p)
    ‖scaledALeft L₀ (fun j ↦ P.rho j ^ 2) (fun j ↦ P.rhot j ^ 2) P.Mseq P.Mtseq
        xi P.theta (n, i) (k, j) x‖ ≤
      max C_tail C_mix1 * xi k / (|(n : ℝ) - (k : ℝ)| + 1) := by
  intro xi C_tail C_mix1
  have hthn_pos := P.theta_pos n
  have hthk_pos := P.theta_pos k
  have hthn := hthn_pos.le
  have hthk := hthk_pos.le
  have hxi_k : 0 ≤ xi k := xiSeq_nonneg P.rho P.rhot P.Mseq P.Mtseq P.theta k
  have hden_pos : 0 < |(n : ℝ) - (k : ℝ)| + 1 := by positivity
  have hC_tail : 0 ≤ C_tail := le_trans (by positivity) (le_max_left _ _)
  have hC_mix1 : 0 ≤ C_mix1 := by
    have hθ_m0 : 0 ≤ θ_max_p := zero_le_one.trans hθ_max
    dsimp only [C_mix1]; positivity
  have hk_b := hball k hk_tail
  have hk_b2 : P.rho k ∈ closedBall (P.rhot k) (1 / 2) :=
    closedBall_subset_closedBall (by norm_num) hk_b
  have hn_c : P.rhot n ∈ closedBall (P.rhot n) (1 / 2) := mem_closedBall_self (by norm_num)
  have hM_diff : ‖P.Mseq k - P.Mtseq k‖ * P.theta k ^ 2 ≤ xi k := by
    dsimp only [xi]; rw [xiSeq_apply]; linarith only [norm_nonneg (P.rho k - P.rhot k)]
  have hρ_ξ : ‖P.rho k - P.rhot k‖ ≤ xi k := by
    dsimp only [xi]; rw [xiSeq_apply]
    linarith only [mul_nonneg (norm_nonneg (P.Mseq k - P.Mtseq k)) (sq_nonneg (P.theta k))]
  rcases fin2_cases i with rfl | rfl
  · by_cases hξn : xi n = 0
    · rcases fin2_cases j with rfl | rfl
      · simp only [scaledALeft_zero_zero, hξn, Complex.ofReal_zero, zero_mul, div_zero, norm_zero]
        positivity
      · simp only [scaledALeft_zero_one, hξn, Complex.ofReal_zero, zero_mul, div_zero, norm_zero]
        positivity
    · have hξn_pos : 0 < xi n := lt_of_le_of_ne (xiSeq_nonneg _ _ _ _ _ n) (Ne.symm hξn)
      by_cases hn_tail : K_s ≤ n
      · have hn_b := hball n hn_tail
        rcases fin2_cases j with rfl | rfl
        · simp only [scaledALeft_zero_zero, kernelBLeft_apply, zPair_zero, zPair_one,
            betaPair_zero, norm_div, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hxi_k, Real.norm_of_nonneg hthk,
            Real.norm_of_nonneg hξn_pos.le, Real.norm_of_nonneg hthn]
          rw [show greenKernelDEvalLeft L₀ (P.rho n ^ 2) (P.rho k ^ 2) x * P.Mseq k -
                greenKernelDEvalLeft L₀ (P.rhot n ^ 2) (P.rho k ^ 2) x * P.Mseq k =
              (greenKernelDEvalLeft L₀ (P.rho n ^ 2) (P.rho k ^ 2) x -
                greenKernelDEvalLeft L₀ (P.rhot n ^ 2) (P.rho k ^ 2) x) * P.Mseq k by ring,
            norm_mul]
          have hb1 := greenKernelDEvalLeft_diff_fst hC_D hD hn_b hk_b2 hx
          have hnum : ‖greenKernelDEvalLeft L₀ (P.rho n ^ 2) (P.rho k ^ 2) x -
                greenKernelDEvalLeft L₀ (P.rhot n ^ 2) (P.rho k ^ 2) x‖ * ‖P.Mseq k‖ *
                (xi k * P.theta k) ≤
              (4 * C_D * C_M) * (xi n * P.theta n) * xi k / (|(n : ℝ) - (k : ℝ)| + 1) := by
            calc
              _ ≤ ((4 * C_D * P.theta n * P.theta k / (|(n : ℝ) - (k : ℝ)| + 1)) * xi n) *
                    ‖P.Mseq k‖ * (xi k * P.theta k) := by gcongr
              _ = 4 * C_D * (xi n * P.theta n) * (‖P.Mseq k‖ * P.theta k ^ 2) * xi k /
                    (|(n : ℝ) - (k : ℝ)| + 1) := by ring
              _ ≤ 4 * C_D * (xi n * P.theta n) * C_M * xi k / (|(n : ℝ) - (k : ℝ)| + 1) := by
                    gcongr; exact (hM_bd k).1
              _ = (4 * C_D * C_M) * (xi n * P.theta n) * xi k / (|(n : ℝ) - (k : ℝ)| + 1) := by
                    ring
          calc
            _ ≤ ((4 * C_D * C_M) * (xi n * P.theta n) * xi k / (|(n : ℝ) - (k : ℝ)| + 1)) /
                  (xi n * P.theta n) :=
                div_le_div_of_nonneg_right hnum (mul_pos hξn_pos hthn_pos).le
            _ = (4 * C_D * C_M) * xi k / (|(n : ℝ) - (k : ℝ)| + 1) := by
                field_simp [hξn_pos.ne', hthn_pos.ne']
            _ ≤ max C_tail C_mix1 * xi k / (|(n : ℝ) - (k : ℝ)| + 1) := by
                gcongr
                have : 4 * C_D * C_M ≤ 4 * C_D * C_M + C_D := le_add_of_nonneg_right hC_D
                exact this.trans ((le_max_left _ _).trans (le_max_left _ _))
        · simp only [scaledALeft_zero_one, kernelBLeft_apply, zPair_zero, zPair_one,
            betaPair_zero, betaPair_one, norm_div, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hthk, Real.norm_of_nonneg hξn_pos.le, Real.norm_of_nonneg hthn]
          set D00 := greenKernelDEvalLeft L₀ (P.rho n ^ 2) (P.rho k ^ 2) x
          set D10 := greenKernelDEvalLeft L₀ (P.rhot n ^ 2) (P.rho k ^ 2) x
          set D01 := greenKernelDEvalLeft L₀ (P.rho n ^ 2) (P.rhot k ^ 2) x
          set D11 := greenKernelDEvalLeft L₀ (P.rhot n ^ 2) (P.rhot k ^ 2) x
          have hsplit : D00 * P.Mseq k - D10 * P.Mseq k - D01 * P.Mtseq k + D11 * P.Mtseq k =
              (D00 - D10) * (P.Mseq k - P.Mtseq k) +
                ((D00 - D10) - (D01 - D11)) * P.Mtseq k := by ring
          have hb1 := greenKernelDEvalLeft_diff_fst hC_D hD hn_b hk_b2 hx
          have hb2 := greenKernelDEvalLeft_mixed_diff hC_D hD hn_b hk_b hx
          have h1 : ‖(D00 - D10) * (P.Mseq k - P.Mtseq k)‖ * P.theta k ≤
              (4 * C_D) * (xi n * P.theta n) * xi k / (|(n : ℝ) - (k : ℝ)| + 1) := by
            rw [norm_mul]
            calc
              _ ≤ ((4 * C_D * P.theta n * P.theta k / (|(n : ℝ) - (k : ℝ)| + 1)) * xi n) *
                    ‖P.Mseq k - P.Mtseq k‖ * P.theta k := by gcongr
              _ = 4 * C_D * (xi n * P.theta n) * (‖P.Mseq k - P.Mtseq k‖ * P.theta k ^ 2) /
                    (|(n : ℝ) - (k : ℝ)| + 1) := by ring
              _ ≤ 4 * C_D * (xi n * P.theta n) * xi k / (|(n : ℝ) - (k : ℝ)| + 1) := by gcongr
          have h2 : ‖((D00 - D10) - (D01 - D11)) * P.Mtseq k‖ * P.theta k ≤
              (16 * C_D * C_M) * (xi n * P.theta n) * xi k / (|(n : ℝ) - (k : ℝ)| + 1) := by
            rw [norm_mul]
            calc
              _ ≤ ((16 * C_D * P.theta n * P.theta k / (|(n : ℝ) - (k : ℝ)| + 1)) * xi n *
                    xi k) * ‖P.Mtseq k‖ * P.theta k := by gcongr
              _ = 16 * C_D * (xi n * P.theta n) * (‖P.Mtseq k‖ * P.theta k ^ 2) * xi k /
                    (|(n : ℝ) - (k : ℝ)| + 1) := by ring
              _ ≤ 16 * C_D * (xi n * P.theta n) * C_M * xi k / (|(n : ℝ) - (k : ℝ)| + 1) := by
                    gcongr; exact (hM_bd k).2
              _ = (16 * C_D * C_M) * (xi n * P.theta n) * xi k / (|(n : ℝ) - (k : ℝ)| + 1) := by
                    ring
          have hnum : ‖D00 * P.Mseq k - D10 * P.Mseq k - D01 * P.Mtseq k + D11 * P.Mtseq k‖ *
                P.theta k ≤
              (16 * C_D * C_M + 4 * C_D) * (xi n * P.theta n) * xi k /
                (|(n : ℝ) - (k : ℝ)| + 1) := by
            calc
              _ ≤ (‖(D00 - D10) * (P.Mseq k - P.Mtseq k)‖ +
                    ‖((D00 - D10) - (D01 - D11)) * P.Mtseq k‖) * P.theta k := by
                  rw [hsplit]; exact mul_le_mul_of_nonneg_right (norm_add_le _ _) hthk
              _ = ‖(D00 - D10) * (P.Mseq k - P.Mtseq k)‖ * P.theta k +
                    ‖((D00 - D10) - (D01 - D11)) * P.Mtseq k‖ * P.theta k := by ring
              _ ≤ (4 * C_D) * (xi n * P.theta n) * xi k / (|(n : ℝ) - (k : ℝ)| + 1) +
                    (16 * C_D * C_M) * (xi n * P.theta n) * xi k /
                      (|(n : ℝ) - (k : ℝ)| + 1) := add_le_add h1 h2
              _ = (16 * C_D * C_M + 4 * C_D) * (xi n * P.theta n) * xi k /
                    (|(n : ℝ) - (k : ℝ)| + 1) := by ring
          calc
            _ ≤ ((16 * C_D * C_M + 4 * C_D) * (xi n * P.theta n) * xi k /
                  (|(n : ℝ) - (k : ℝ)| + 1)) / (xi n * P.theta n) :=
                div_le_div_of_nonneg_right hnum (mul_pos hξn_pos hthn_pos).le
            _ = (16 * C_D * C_M + 4 * C_D) * xi k / (|(n : ℝ) - (k : ℝ)| + 1) := by
                field_simp [hξn_pos.ne', hthn_pos.ne']
            _ ≤ max C_tail C_mix1 * xi k / (|(n : ℝ) - (k : ℝ)| + 1) := by
                gcongr; exact (le_max_right _ _).trans (le_max_left _ _)
      · push Not at hn_tail
        have hξn_inv : (xi n)⁻¹ ≤ ξ_inv_p := hξ_inv_lt n hn_tail.le hξn
        have hθn_inv : (P.theta n)⁻¹ ≤ θ_inv_p := hθ_inv_lt n hn_tail.le
        have hθn_max : P.theta n ≤ θ_max_p := hθ_max_lt n hn_tail.le
        have hdp := hD_p n hn_tail k hk_b2 x hx
        rcases fin2_cases j with rfl | rfl
        · simp only [scaledALeft_zero_zero, kernelBLeft_apply, zPair_zero, zPair_one,
            betaPair_zero, norm_div, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hxi_k, Real.norm_of_nonneg hthk,
            Real.norm_of_nonneg hξn_pos.le, Real.norm_of_nonneg hthn]
          have hd10 := hD n k hn_c hk_b2 x hx
          have hdiff_d : ‖greenKernelDEvalLeft L₀ (P.rho n ^ 2) (P.rho k ^ 2) x -
                greenKernelDEvalLeft L₀ (P.rhot n ^ 2) (P.rho k ^ 2) x‖ ≤
              (C_D_p + C_D * θ_max_p) * P.theta k / (|(n : ℝ) - (k : ℝ)| + 1) := by
            calc
              _ ≤ ‖greenKernelDEvalLeft L₀ (P.rho n ^ 2) (P.rho k ^ 2) x‖ +
                    ‖greenKernelDEvalLeft L₀ (P.rhot n ^ 2) (P.rho k ^ 2) x‖ := norm_sub_le _ _
              _ ≤ C_D_p * P.theta k / (|(n : ℝ) - (k : ℝ)| + 1) +
                    C_D * P.theta n * P.theta k / (|(n : ℝ) - (k : ℝ)| + 1) :=
                  add_le_add hdp hd10
              _ ≤ C_D_p * P.theta k / (|(n : ℝ) - (k : ℝ)| + 1) +
                    C_D * θ_max_p * P.theta k / (|(n : ℝ) - (k : ℝ)| + 1) := by gcongr
              _ = (C_D_p + C_D * θ_max_p) * P.theta k / (|(n : ℝ) - (k : ℝ)| + 1) := by ring
          rw [show greenKernelDEvalLeft L₀ (P.rho n ^ 2) (P.rho k ^ 2) x * P.Mseq k -
                greenKernelDEvalLeft L₀ (P.rhot n ^ 2) (P.rho k ^ 2) x * P.Mseq k =
              (greenKernelDEvalLeft L₀ (P.rho n ^ 2) (P.rho k ^ 2) x -
                greenKernelDEvalLeft L₀ (P.rhot n ^ 2) (P.rho k ^ 2) x) * P.Mseq k by ring,
            norm_mul]
          have hnum : ‖greenKernelDEvalLeft L₀ (P.rho n ^ 2) (P.rho k ^ 2) x -
                greenKernelDEvalLeft L₀ (P.rhot n ^ 2) (P.rho k ^ 2) x‖ * ‖P.Mseq k‖ *
                (xi k * P.theta k) ≤
              (C_D_p + C_D * θ_max_p) * C_M * xi k / (|(n : ℝ) - (k : ℝ)| + 1) := by
            calc
              _ ≤ ((C_D_p + C_D * θ_max_p) * P.theta k / (|(n : ℝ) - (k : ℝ)| + 1)) *
                    ‖P.Mseq k‖ * (xi k * P.theta k) := by gcongr
              _ = (C_D_p + C_D * θ_max_p) * (‖P.Mseq k‖ * P.theta k ^ 2) * xi k /
                    (|(n : ℝ) - (k : ℝ)| + 1) := by ring
              _ ≤ (C_D_p + C_D * θ_max_p) * C_M * xi k / (|(n : ℝ) - (k : ℝ)| + 1) := by
                    gcongr; exact (hM_bd k).1
          calc
            _ = (‖greenKernelDEvalLeft L₀ (P.rho n ^ 2) (P.rho k ^ 2) x -
                    greenKernelDEvalLeft L₀ (P.rhot n ^ 2) (P.rho k ^ 2) x‖ * ‖P.Mseq k‖ *
                  (xi k * P.theta k)) * ((xi n)⁻¹ * (P.theta n)⁻¹) := by
                  field_simp [hξn_pos.ne', hthn_pos.ne']
            _ ≤ ((C_D_p + C_D * θ_max_p) * C_M * xi k / (|(n : ℝ) - (k : ℝ)| + 1)) *
                  (ξ_inv_p * θ_inv_p) :=
                mul_le_mul hnum (mul_le_mul hξn_inv hθn_inv (inv_nonneg.mpr hthn) hξ_inv)
                  (by positivity) (by positivity)
            _ = ((C_D_p + C_D * θ_max_p) * C_M * ξ_inv_p * θ_inv_p) * xi k /
                  (|(n : ℝ) - (k : ℝ)| + 1) := by ring
            _ ≤ C_mix1 * xi k / (|(n : ℝ) - (k : ℝ)| + 1) := by
                have hnn : 0 ≤ (4 * C_D_p * C_M + C_D_p) * ξ_inv_p * θ_inv_p +
                    C_tail * θ_max_p * ξ_inv_p := by
                  have hθ0 : 0 ≤ θ_max_p := zero_le_one.trans hθ_max
                  positivity
                gcongr; dsimp only [C_mix1]; linarith only [hnn]
            _ ≤ max C_tail C_mix1 * xi k / (|(n : ℝ) - (k : ℝ)| + 1) := by
                gcongr; exact le_max_right _ _
        · simp only [scaledALeft_zero_one, kernelBLeft_apply, zPair_zero, zPair_one,
            betaPair_zero, betaPair_one, norm_div, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hthk, Real.norm_of_nonneg hξn_pos.le, Real.norm_of_nonneg hthn]
          set D00 := greenKernelDEvalLeft L₀ (P.rho n ^ 2) (P.rho k ^ 2) x
          set D01 := greenKernelDEvalLeft L₀ (P.rho n ^ 2) (P.rhot k ^ 2) x
          set B1 := greenKernelDEvalLeft L₀ (P.rhot n ^ 2) (P.rho k ^ 2) x * P.Mseq k -
            greenKernelDEvalLeft L₀ (P.rhot n ^ 2) (P.rhot k ^ 2) x * P.Mtseq k
          have hsplit : D00 * P.Mseq k - greenKernelDEvalLeft L₀ (P.rhot n ^ 2) (P.rho k ^ 2) x *
                P.Mseq k - D01 * P.Mtseq k +
                greenKernelDEvalLeft L₀ (P.rhot n ^ 2) (P.rhot k ^ 2) x * P.Mtseq k =
              ((D00 - D01) * P.Mtseq k + D00 * (P.Mseq k - P.Mtseq k)) - B1 := by
            dsimp only [B1]; ring
          have hdiff_0 : ‖D00 - D01‖ ≤
              4 * C_D_p * P.theta k / (|(n : ℝ) - (k : ℝ)| + 1) * xi k := by
            have hM : 0 ≤ C_D_p * P.theta k / (|(n : ℝ) - (k : ℝ)| + 1) := by positivity
            have hsub := norm_sub_le_of_ball_bound
              (g := fun z₂ ↦ greenKernelDEvalLeft L₀ (P.rho n ^ 2) (z₂ ^ 2) x)
              ((differentiable_greenKernelDEvalLeft_snd L₀ (P.rho n ^ 2) hx).comp
                (differentiable_pow 2))
              (w₀ := P.rhot k) (w₁ := P.rho k) (R := 1 / 2)
              (M := C_D_p * P.theta k / (|(n : ℝ) - (k : ℝ)| + 1))
              (by norm_num) hM
              (closedBall_subset_closedBall (by norm_num : (1 / 4 : ℝ) ≤ (1 / 2) / 2) hk_b)
              (fun z₂ hz₂ ↦ hD_p n hn_tail k hz₂ x hx)
            calc
              ‖D00 - D01‖ ≤ 2 * (C_D_p * P.theta k / (|(n : ℝ) - (k : ℝ)| + 1)) / (1 / 2) *
                  ‖P.rho k - P.rhot k‖ := hsub
              _ = (4 * C_D_p * P.theta k / (|(n : ℝ) - (k : ℝ)| + 1)) * ‖P.rho k - P.rhot k‖ := by
                    ring
              _ ≤ 4 * C_D_p * P.theta k / (|(n : ℝ) - (k : ℝ)| + 1) * xi k :=
                    mul_le_mul_of_nonneg_left hρ_ξ (by positivity)
          have hterm1 : ‖(D00 - D01) * P.Mtseq k + D00 * (P.Mseq k - P.Mtseq k)‖ * P.theta k *
              ((xi n)⁻¹ * (P.theta n)⁻¹) ≤
              ((4 * C_D_p * C_M + C_D_p) * ξ_inv_p * θ_inv_p) * xi k /
                (|(n : ℝ) - (k : ℝ)| + 1) := by
            have h1 : ‖(D00 - D01) * P.Mtseq k‖ * P.theta k ≤
                4 * C_D_p * C_M * xi k / (|(n : ℝ) - (k : ℝ)| + 1) := by
              rw [norm_mul]
              calc
                _ ≤ (4 * C_D_p * P.theta k / (|(n : ℝ) - (k : ℝ)| + 1) * xi k) *
                      ‖P.Mtseq k‖ * P.theta k := by gcongr
                _ = 4 * C_D_p * (‖P.Mtseq k‖ * P.theta k ^ 2) * xi k /
                      (|(n : ℝ) - (k : ℝ)| + 1) := by ring
                _ ≤ 4 * C_D_p * C_M * xi k / (|(n : ℝ) - (k : ℝ)| + 1) := by
                      gcongr; exact (hM_bd k).2
            have h2 : ‖D00 * (P.Mseq k - P.Mtseq k)‖ * P.theta k ≤
                C_D_p * xi k / (|(n : ℝ) - (k : ℝ)| + 1) := by
              rw [norm_mul]
              calc
                _ ≤ (C_D_p * P.theta k / (|(n : ℝ) - (k : ℝ)| + 1)) *
                      ‖P.Mseq k - P.Mtseq k‖ * P.theta k := by gcongr
                _ = C_D_p * (‖P.Mseq k - P.Mtseq k‖ * P.theta k ^ 2) /
                      (|(n : ℝ) - (k : ℝ)| + 1) := by ring
                _ ≤ C_D_p * xi k / (|(n : ℝ) - (k : ℝ)| + 1) := by gcongr
            have hsum : ‖(D00 - D01) * P.Mtseq k + D00 * (P.Mseq k - P.Mtseq k)‖ * P.theta k ≤
                (4 * C_D_p * C_M + C_D_p) * xi k / (|(n : ℝ) - (k : ℝ)| + 1) := by
              calc
                _ ≤ (‖(D00 - D01) * P.Mtseq k‖ + ‖D00 * (P.Mseq k - P.Mtseq k)‖) * P.theta k :=
                    mul_le_mul_of_nonneg_right (norm_add_le _ _) hthk
                _ = ‖(D00 - D01) * P.Mtseq k‖ * P.theta k +
                      ‖D00 * (P.Mseq k - P.Mtseq k)‖ * P.theta k := by ring
                _ ≤ _ := add_le_add h1 h2
                _ = (4 * C_D_p * C_M + C_D_p) * xi k / (|(n : ℝ) - (k : ℝ)| + 1) := by ring
            calc
              _ ≤ ((4 * C_D_p * C_M + C_D_p) * xi k / (|(n : ℝ) - (k : ℝ)| + 1)) *
                    (ξ_inv_p * θ_inv_p) :=
                  mul_le_mul hsum (mul_le_mul hξn_inv hθn_inv (inv_nonneg.mpr hthn) hξ_inv)
                    (by positivity) (by positivity)
              _ = ((4 * C_D_p * C_M + C_D_p) * ξ_inv_p * θ_inv_p) * xi k /
                    (|(n : ℝ) - (k : ℝ)| + 1) := by ring
          have hterm2 : ‖B1‖ * P.theta k * ((xi n)⁻¹ * (P.theta n)⁻¹) ≤
              (C_tail * θ_max_p * ξ_inv_p) * xi k / (|(n : ℝ) - (k : ℝ)| + 1) := by
            have h11 := scaledALeft_one_one_tail hC_D hC_M hD hM_bd hk_b hx (n := n)
            simp only [scaledALeft_one_one, kernelBLeft_apply, zPair_zero, zPair_one,
              betaPair_zero, betaPair_one, norm_div, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg hthk, Real.norm_of_nonneg hthn] at h11
            change ‖B1‖ * P.theta k / P.theta n ≤ _ at h11
            have h11' : ‖B1‖ * P.theta k * (P.theta n)⁻¹ ≤
                C_tail * xi k / (|(n : ℝ) - (k : ℝ)| + 1) := by
              calc
                ‖B1‖ * P.theta k * (P.theta n)⁻¹ = ‖B1‖ * P.theta k / P.theta n := by
                    rw [div_eq_mul_inv]
                _ ≤ (4 * C_D * C_M + C_D) * xi k / (|(n : ℝ) - (k : ℝ)| + 1) := h11
                _ ≤ C_tail * xi k / (|(n : ℝ) - (k : ℝ)| + 1) := by gcongr; exact le_max_left _ _
            calc
              ‖B1‖ * P.theta k * ((xi n)⁻¹ * (P.theta n)⁻¹)
                  = (‖B1‖ * P.theta k * (P.theta n)⁻¹) * (xi n)⁻¹ := by ring
              _ ≤ (C_tail * xi k / (|(n : ℝ) - (k : ℝ)| + 1)) * ξ_inv_p :=
                  mul_le_mul h11' hξn_inv (inv_nonneg.mpr hξn_pos.le) (by positivity)
              _ = C_tail * 1 * ξ_inv_p * xi k / (|(n : ℝ) - (k : ℝ)| + 1) := by ring
              _ ≤ (C_tail * θ_max_p * ξ_inv_p) * xi k / (|(n : ℝ) - (k : ℝ)| + 1) := by gcongr
          calc
            _ = ‖((D00 - D01) * P.Mtseq k + D00 * (P.Mseq k - P.Mtseq k)) - B1‖ * P.theta k *
                  ((xi n)⁻¹ * (P.theta n)⁻¹) := by
                  rw [hsplit]; field_simp [hξn_pos.ne', hthn_pos.ne']
            _ ≤ (‖(D00 - D01) * P.Mtseq k + D00 * (P.Mseq k - P.Mtseq k)‖ + ‖B1‖) * P.theta k *
                  ((xi n)⁻¹ * (P.theta n)⁻¹) := by gcongr; exact norm_sub_le _ _
            _ = ‖(D00 - D01) * P.Mtseq k + D00 * (P.Mseq k - P.Mtseq k)‖ * P.theta k *
                  ((xi n)⁻¹ * (P.theta n)⁻¹) +
                  ‖B1‖ * P.theta k * ((xi n)⁻¹ * (P.theta n)⁻¹) := by ring
            _ ≤ ((4 * C_D_p * C_M + C_D_p) * ξ_inv_p * θ_inv_p) * xi k /
                  (|(n : ℝ) - (k : ℝ)| + 1) +
                  (C_tail * θ_max_p * ξ_inv_p) * xi k / (|(n : ℝ) - (k : ℝ)| + 1) :=
                add_le_add hterm1 hterm2
            _ ≤ C_mix1 * xi k / (|(n : ℝ) - (k : ℝ)| + 1) := by
                have hθ0 : 0 ≤ θ_max_p := zero_le_one.trans hθ_max
                have hpos_c : 0 ≤ (C_D_p + C_D * θ_max_p) * C_M * ξ_inv_p * θ_inv_p := by
                  positivity
                have hle : (4 * C_D_p * C_M + C_D_p) * ξ_inv_p * θ_inv_p +
                      C_tail * θ_max_p * ξ_inv_p ≤ C_mix1 := by
                  dsimp only [C_mix1]; linarith only [hpos_c]
                calc
                  _ = ((4 * C_D_p * C_M + C_D_p) * ξ_inv_p * θ_inv_p +
                        C_tail * θ_max_p * ξ_inv_p) * xi k / (|(n : ℝ) - (k : ℝ)| + 1) := by ring
                  _ ≤ C_mix1 * xi k / (|(n : ℝ) - (k : ℝ)| + 1) := by gcongr
            _ ≤ max C_tail C_mix1 * xi k / (|(n : ℝ) - (k : ℝ)| + 1) := by
                gcongr; exact le_max_right _ _
  · rcases fin2_cases j with rfl | rfl
    · simp only [scaledALeft_one_zero, kernelBLeft_apply, zPair_one, zPair_zero, betaPair_zero,
        norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hxi_k,
        Real.norm_of_nonneg hthk, Real.norm_of_nonneg hthn]
      have hb_d10 := hD n k hn_c hk_b2 x hx
      have hnum : ‖greenKernelDEvalLeft L₀ (P.rhot n ^ 2) (P.rho k ^ 2) x‖ * ‖P.Mseq k‖ *
          (xi k * P.theta k) ≤
          (C_D * C_M) * P.theta n * xi k / (|(n : ℝ) - (k : ℝ)| + 1) := by
        calc
          _ ≤ (C_D * P.theta n * P.theta k / (|(n : ℝ) - (k : ℝ)| + 1)) * ‖P.Mseq k‖ *
                (xi k * P.theta k) := by gcongr
          _ = C_D * P.theta n * (‖P.Mseq k‖ * P.theta k ^ 2) * xi k /
                (|(n : ℝ) - (k : ℝ)| + 1) := by ring
          _ ≤ C_D * P.theta n * C_M * xi k / (|(n : ℝ) - (k : ℝ)| + 1) := by
                gcongr; exact (hM_bd k).1
          _ = (C_D * C_M) * P.theta n * xi k / (|(n : ℝ) - (k : ℝ)| + 1) := by ring
      calc
        _ ≤ ((C_D * C_M) * P.theta n * xi k / (|(n : ℝ) - (k : ℝ)| + 1)) / P.theta n :=
            div_le_div_of_nonneg_right hnum hthn
        _ = (C_D * C_M) * xi k / (|(n : ℝ) - (k : ℝ)| + 1) := by field_simp [hthn_pos.ne']
        _ ≤ max C_tail C_mix1 * xi k / (|(n : ℝ) - (k : ℝ)| + 1) := by
            gcongr
            have h1 : C_D * C_M ≤ 4 * C_D * C_M + C_D := by
              have : 0 ≤ 3 * C_D * C_M + C_D := by positivity
              linarith only [this]
            exact h1.trans ((le_max_left _ _).trans (le_max_left _ _))
    · exact (scaledALeft_one_one_tail hC_D hC_M hD hM_bd hk_b hx).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          ((le_max_left _ _).trans (le_max_left _ _)) hxi_k) hden_pos.le)

end Papers.arxiv_2402_05697
