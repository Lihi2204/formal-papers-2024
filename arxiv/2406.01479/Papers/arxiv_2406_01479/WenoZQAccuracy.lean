module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nanyi Zheng, Xiaofeng Cai, Jing-Mei Qiu,
   Jianxian Qiu, "Non-splitting Eulerian-Lagrangian WENO schemes for two-dimensional nonlinear
   convection-diffusion equations", arXiv:2406.01479, https://arxiv.org/abs/2406.01479. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_01479.WenoZQApprox

/-!
# Step 2 Bounds, Smoothness Asymptotics, and Remark A.1 Third-Order Accuracy

Completes the analytical proof of third-order accuracy for the 2D WENO-ZQ reconstruction
(`arXiv:2406.01479v1`, Appendix A):
- Step 2 directional linear polynomial ($q_k$) $O(h^2)$ pointwise & derivative estimates;
- Step 5 Jiang–Shu smoothness indicator asymptotics (`β_k`, `τ`) and WENO-Z nonlinear weight
  closeness `|ω_k - γ_k|` (`τ^(5/4)`) for both fixed `ε > 0` and mesh-scaled regimes;
- Remark A.1 third-order $O(h^3)$ pointwise reconstruction error and second-order first-derivative
  error estimates for `wenoZQReconPoly`.

## Main declarations

- Step 2 ($q_k$) $O(h^2)$ pointwise & derivative bounds:
  `Papers.arxiv_2406_01479.abs_dirCoeffs_sub_taylor1Coeffs_le`,
  `Papers.arxiv_2406_01479.abs_wenoZQDirPoly_sub_le`,
  `Papers.arxiv_2406_01479.abs_partialDeriv2D_one_zero_dirPoly_sub_le`,
  `Papers.arxiv_2406_01479.abs_partialDeriv2D_zero_one_dirPoly_sub_le`.
- Step 5 smoothness indicators & WENO-Z weights (`τ^(5/4)`):
  `Papers.arxiv_2406_01479.wenoZQSmoothness_asymptotics`,
  `Papers.arxiv_2406_01479.abs_wenoZQWeight_sub_gamma_le_fixedEps`,
  `Papers.arxiv_2406_01479.abs_wenoZQWeight_sub_gamma_le_scaled`,
  `Papers.arxiv_2406_01479.abs_wenoZQWeight_sub_gamma_le_critical`.
- Remark A.1 (3rd-order pointwise & 2nd-order derivative accuracy of `wenoZQReconPoly`):
  `Papers.arxiv_2406_01479.abs_wenoZQReconPoly_sub_le`,
  `Papers.arxiv_2406_01479.abs_wenoZQReconPoly_sub_le_scaled`,
  `Papers.arxiv_2406_01479.abs_partialDeriv2D_one_zero_reconPoly_sub_le`,
  `Papers.arxiv_2406_01479.abs_partialDeriv2D_zero_one_reconPoly_sub_le`.

## Source correspondence

- `\label{eq:tau}`, `\label{eq:estimate_omega}`: `wenoZQSmoothness_asymptotics`,
  `abs_wenoZQWeight_sub_gamma_le_fixedEps`, `abs_wenoZQWeight_sub_gamma_le_scaled`,
  `abs_wenoZQWeight_sub_gamma_le_critical`.
- `\label{remark:WENO_ZQ_accuracy}`: `abs_wenoZQReconPoly_sub_le`,
  `abs_wenoZQReconPoly_sub_le_scaled`,
  `abs_partialDeriv2D_one_zero_reconPoly_sub_le`,
  `abs_partialDeriv2D_zero_one_reconPoly_sub_le`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set
open NumericalAnalysis.FiniteVolume

namespace Papers.arxiv_2406_01479

/-! ### 1. Step 2: Second-Order $O((dx + dy)^2)$ Directional Linear Estimates -/

section Step2DirectionalErrorBounds

/-- Coefficient error estimates comparing `wenoZQDirCoeffs ubar k` to `taylor1Coeffs`. -/
theorem abs_dirCoeffs_sub_taylor1Coeffs_le {u : ℝ × ℝ → ℝ} (xi yj : ℝ) {dx dy M₂ : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hM₂ : 0 ≤ M₂) (hu : ContDiff ℝ 2 u)
    (hder2 : ∀ l₁ l₂ : ℕ, l₁ + l₂ = 2 → ∀ q : ℝ × ℝ,
      |q.1 - xi| ≤ 3 / 2 * dx → |q.2 - yj| ≤ 3 / 2 * dy → |partialDeriv2D l₁ l₂ u q| ≤ M₂)
    (k : Fin 8) :
    let ubar := wenoZQStencilAvg xi yj dx dy u
    let bT := taylor1Coeffs u xi yj dx dy
    let δ := (9 / 8) * M₂ * (dx + dy) ^ 2
    |wenoZQDirCoeffs ubar k 0 - bT 0| ≤ δ ∧
      |wenoZQDirCoeffs ubar k 1 - bT 1| ≤ 2 * δ ∧
      |wenoZQDirCoeffs ubar k 2 - bT 2| ≤ 2 * δ := by
  intro ubar bT δ
  let vbar := wenoZQStencilAvg xi yj dx dy (wenoZQPolyEval xi yj dx dy bT)
  have hbT_lin : IsWenoZQLinearCoeffs bT := by
    simp only [isWenoZQLinearCoeffs_iff, bT, taylor1Coeffs_three, taylor1Coeffs_four,
      taylor1Coeffs_five, and_self]
  have hv : wenoZQDirCoeffs vbar k = bT :=
    wenoZQDirCoeffs_polyEval_of_linear xi yj hdx hdy hbT_lin k
  have hbd : ∀ s : Fin 9, |ubar s - vbar s| ≤ δ :=
    abs_stencilAvg_sub_taylor1_le xi yj hdx hdy hM₂ hu hder2
  have hsub : ∀ l : Fin 6, wenoZQDirCoeffs ubar k l - bT l = wenoZQDirCoeffs (ubar - vbar) k l := by
    intro l; rw [← hv, wenoZQDirCoeffs_sub]
  simp_rw [hsub]
  have h0 : |wenoZQDirCoeffs (ubar - vbar) k 0| ≤ δ := by
    rw [wenoZQDirCoeffs_zero_idx]; exact hbd 4
  refine ⟨h0, ?_, ?_⟩
  · fin_cases k <;> simp only [wenoZQDirCoeffs_def, Matrix.cons_val_one, Matrix.cons_val_zero,
      Pi.sub_apply]
    all_goals exact (abs_sub _ _).trans (by
      linarith [hbd 0, hbd 1, hbd 2, hbd 3, hbd 4, hbd 5, hbd 6, hbd 7, hbd 8])
  · fin_cases k <;> simp only [wenoZQDirCoeffs_def, Matrix.cons_val, Pi.sub_apply]
    all_goals exact (abs_sub _ _).trans (by
      linarith [hbd 0, hbd 1, hbd 2, hbd 3, hbd 4, hbd 5, hbd 6, hbd 7, hbd 8])

/-- Pointwise second-order $O((dx + dy)^2)$ accuracy of each directional linear polynomial
`wenoZQDirPoly` on `eulerianCellCenterRect xi yj dx dy`. -/
theorem abs_wenoZQDirPoly_sub_le {u : ℝ × ℝ → ℝ} (xi yj : ℝ) {dx dy M₂ : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hM₂ : 0 ≤ M₂) (hu : ContDiff ℝ 2 u)
    (hder2 : ∀ l₁ l₂ : ℕ, l₁ + l₂ = 2 → ∀ q : ℝ × ℝ,
      |q.1 - xi| ≤ 3 / 2 * dx → |q.2 - yj| ≤ 3 / 2 * dy → |partialDeriv2D l₁ l₂ u q| ≤ M₂)
    (k : Fin 8) {p : ℝ × ℝ} (hp : p ∈ eulerianCellCenterRect xi yj dx dy) :
    |wenoZQDirPoly xi yj dx dy (wenoZQStencilAvg xi yj dx dy u) k p - u p| ≤
      4 * M₂ * (dx + dy) ^ 2 := by
  let ubar := wenoZQStencilAvg xi yj dx dy u
  let bT := taylor1Coeffs u xi yj dx dy
  let T₁ := wenoZQPolyEval xi yj dx dy bT
  obtain ⟨h0, h1, h2⟩ := abs_dirCoeffs_sub_taylor1Coeffs_le xi yj hdx hdy hM₂ hu hder2 k
  obtain ⟨hμ, hν, hpx', hpy', hpx, hpy⟩ := mem_eulerianCellCenterRect_bounds hdx hdy hp
  have hb3 : (wenoZQDirCoeffs ubar k - bT) 3 = 0 := by simp [bT]
  have hb4 : (wenoZQDirCoeffs ubar k - bT) 4 = 0 := by simp [bT]
  have hb5 : (wenoZQDirCoeffs ubar k - bT) 5 = 0 := by simp [bT]
  have hdiff_pol : |wenoZQDirPoly xi yj dx dy ubar k p - T₁ p| ≤
      (27 / 8) * M₂ * (dx + dy) ^ 2 := by
    rw [wenoZQDirPoly_def, ← wenoZQPolyEval_sub, wenoZQPolyEval_def, Fin.sum_univ_six]
    simp only [hb3, hb4, hb5, zero_mul, add_zero, Pi.sub_apply, wenoZQBasis_zero,
      wenoZQBasis_one, wenoZQBasis_two, mul_one]
    have h12 : |(wenoZQDirCoeffs ubar k 0 - bT 0) +
        (wenoZQDirCoeffs ubar k 1 - bT 1) * ((p.1 - xi) / dx) +
        (wenoZQDirCoeffs ubar k 2 - bT 2) * ((p.2 - yj) / dy)| ≤
        |wenoZQDirCoeffs ubar k 0 - bT 0| +
        |wenoZQDirCoeffs ubar k 1 - bT 1| * |(p.1 - xi) / dx| +
        |wenoZQDirCoeffs ubar k 2 - bT 2| * |(p.2 - yj) / dy| := by
      have ha := abs_add_le ((wenoZQDirCoeffs ubar k 0 - bT 0) +
        (wenoZQDirCoeffs ubar k 1 - bT 1) * ((p.1 - xi) / dx))
        ((wenoZQDirCoeffs ubar k 2 - bT 2) * ((p.2 - yj) / dy))
      have hb := abs_add_le (wenoZQDirCoeffs ubar k 0 - bT 0)
        ((wenoZQDirCoeffs ubar k 1 - bT 1) * ((p.1 - xi) / dx))
      simp only [abs_mul] at ha hb; linarith
    have h1m : |wenoZQDirCoeffs ubar k 1 - bT 1| * |(p.1 - xi) / dx| ≤
        (2 * ((9 / 8) * M₂ * (dx + dy) ^ 2)) * (1 / 2) :=
      mul_le_mul h1 hμ (abs_nonneg _) (by positivity)
    have h2m : |wenoZQDirCoeffs ubar k 2 - bT 2| * |(p.2 - yj) / dy| ≤
        (2 * ((9 / 8) * M₂ * (dx + dy) ^ 2)) * (1 / 2) :=
      mul_le_mul h2 hν (abs_nonneg _) (by positivity)
    linarith
  have htay : |T₁ p - u p| ≤ M₂ * (dx + dy) ^ 2 / 8 := by
    rw [abs_sub_comm]
    have hrem := taylor_2d_deg1_remainder hM₂ hu hder2 hpx hpy
    rw [← taylor1Poly_eq u xi yj hdx.ne' hdy.ne'] at hrem
    calc
      |u p - T₁ p| ≤ M₂ * (|p.1 - xi| + |p.2 - yj|) ^ 2 / 2 := hrem
      _ ≤ M₂ * (dx / 2 + dy / 2) ^ 2 / 2 := by gcongr
      _ = M₂ * (dx + dy) ^ 2 / 8 := by ring
  have hnz : 0 ≤ M₂ * (dx + dy) ^ 2 := by positivity
  have hsum : (27 / 8) * M₂ * (dx + dy) ^ 2 + M₂ * (dx + dy) ^ 2 / 8 ≤
      4 * M₂ * (dx + dy) ^ 2 := by linarith
  calc
    |wenoZQDirPoly xi yj dx dy ubar k p - u p|
      = |(wenoZQDirPoly xi yj dx dy ubar k p - T₁ p) + (T₁ p - u p)| := by ring_nf
    _ ≤ |wenoZQDirPoly xi yj dx dy ubar k p - T₁ p| + |T₁ p - u p| := abs_add_le _ _
    _ ≤ (27 / 8) * M₂ * (dx + dy) ^ 2 + M₂ * (dx + dy) ^ 2 / 8 := add_le_add hdiff_pol htay
    _ ≤ 4 * M₂ * (dx + dy) ^ 2 := hsum

/-- First-order $x$-partial derivative accuracy $O((dx + dy)^2 / dx)$ of each directional
linear polynomial `wenoZQDirPoly` on `eulerianCellCenterRect xi yj dx dy`. -/
theorem abs_partialDeriv2D_one_zero_dirPoly_sub_le {u : ℝ × ℝ → ℝ} (xi yj : ℝ) {dx dy M₂ : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hM₂ : 0 ≤ M₂) (hu : ContDiff ℝ 2 u)
    (hder2 : ∀ l₁ l₂ : ℕ, l₁ + l₂ = 2 → ∀ q : ℝ × ℝ,
      |q.1 - xi| ≤ 3 / 2 * dx → |q.2 - yj| ≤ 3 / 2 * dy → |partialDeriv2D l₁ l₂ u q| ≤ M₂)
    (k : Fin 8) {p : ℝ × ℝ} (hp : p ∈ eulerianCellCenterRect xi yj dx dy) :
    |partialDeriv2D 1 0 (wenoZQDirPoly xi yj dx dy (wenoZQStencilAvg xi yj dx dy u) k) p -
        partialDeriv2D 1 0 u p| ≤
      3 * M₂ * (dx + dy) ^ 2 / dx := by
  let ubar := wenoZQStencilAvg xi yj dx dy u
  let bT := taylor1Coeffs u xi yj dx dy
  obtain ⟨_, h1, _⟩ := abs_dirCoeffs_sub_taylor1Coeffs_le xi yj hdx hdy hM₂ hu hder2 k
  obtain ⟨_, _, hpx', hpy', hpx, hpy⟩ := mem_eulerianCellCenterRect_bounds hdx hdy hp
  have hpol : |partialDeriv2D 1 0 (wenoZQDirPoly xi yj dx dy ubar k) p -
      partialDeriv2D 1 0 u (xi, yj)| ≤ (9 / 4) * M₂ * (dx + dy) ^ 2 / dx := by
    rw [wenoZQDirPoly_def, partialDeriv2D_one_zero_polyEval xi yj dy hdx.ne',
      wenoZQDirCoeffs_three_idx, wenoZQDirCoeffs_four_idx]
    have hbT1 : bT 1 / dx = partialDeriv2D 1 0 u (xi, yj) := by
      simp only [bT, taylor1Coeffs_one]; field_simp [hdx.ne']
    rw [← hbT1, mul_zero, zero_mul, add_zero, ← sub_div, abs_div, abs_of_pos hdx]
    refine div_le_div_of_nonneg_right ?_ hdx.le
    simpa only [zero_mul, add_zero] using h1.trans_eq (by ring)
  have h10_der : ∀ q : ℝ × ℝ, |q.1 - xi| ≤ 3 / 2 * dx → |q.2 - yj| ≤ 3 / 2 * dy →
      |partialDeriv2D 1 0 (partialDeriv2D 1 0 u) q| ≤ M₂ ∧
        |partialDeriv2D 0 1 (partialDeriv2D 1 0 u) q| ≤ M₂ := fun q hqx hqy ↦ by
    rw [← partialDeriv2D_20_eq, ← partialDeriv2D_symm_one_one hu]
    exact ⟨hder2 2 0 rfl q hqx hqy, hder2 1 1 rfl q hqx hqy⟩
  have hlip : |partialDeriv2D 1 0 u (xi, yj) - partialDeriv2D 1 0 u p| ≤
      (1 / 2) * M₂ * (dx + dy) ^ 2 / dx := by
    rw [abs_sub_comm]
    calc
      |partialDeriv2D 1 0 u p - partialDeriv2D 1 0 u (xi, yj)|
        ≤ M₂ * (|p.1 - xi| + |p.2 - yj|) :=
          abs_partialDeriv2D_lipschitz_box (contDiff_partial_x (n := 1) hu) hM₂ h10_der hpx hpy
      _ ≤ M₂ * (dx / 2 + dy / 2) := by gcongr
      _ = (1 / 2) * M₂ * (dx + dy) * 1 := by ring
      _ ≤ (1 / 2) * M₂ * (dx + dy) * ((dx + dy) / dx) :=
          mul_le_mul_of_nonneg_left ((one_le_div hdx).mpr (by linarith)) (by positivity)
      _ = (1 / 2) * M₂ * (dx + dy) ^ 2 / dx := by ring
  calc
    |partialDeriv2D 1 0 (wenoZQDirPoly xi yj dx dy ubar k) p - partialDeriv2D 1 0 u p|
      = |(partialDeriv2D 1 0 (wenoZQDirPoly xi yj dx dy ubar k) p -
            partialDeriv2D 1 0 u (xi, yj)) +
          (partialDeriv2D 1 0 u (xi, yj) - partialDeriv2D 1 0 u p)| := by ring_nf
    _ ≤ |partialDeriv2D 1 0 (wenoZQDirPoly xi yj dx dy ubar k) p -
            partialDeriv2D 1 0 u (xi, yj)| +
          |partialDeriv2D 1 0 u (xi, yj) - partialDeriv2D 1 0 u p| := abs_add_le _ _
    _ ≤ (9 / 4) * M₂ * (dx + dy) ^ 2 / dx + (1 / 2) * M₂ * (dx + dy) ^ 2 / dx :=
          add_le_add hpol hlip
    _ ≤ 3 * M₂ * (dx + dy) ^ 2 / dx := by
          have hnn : 0 ≤ M₂ * (dx + dy) ^ 2 := by positivity
          have hnum : (9 / 4) * M₂ * (dx + dy) ^ 2 + (1 / 2) * M₂ * (dx + dy) ^ 2 ≤
              3 * M₂ * (dx + dy) ^ 2 := by linarith
          rw [← add_div]; exact div_le_div_of_nonneg_right hnum hdx.le

/-- First-order $y$-partial derivative accuracy $O((dx + dy)^2 / dy)$ of each directional
linear polynomial `wenoZQDirPoly` on `eulerianCellCenterRect xi yj dx dy`. -/
theorem abs_partialDeriv2D_zero_one_dirPoly_sub_le {u : ℝ × ℝ → ℝ} (xi yj : ℝ) {dx dy M₂ : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hM₂ : 0 ≤ M₂) (hu : ContDiff ℝ 2 u)
    (hder2 : ∀ l₁ l₂ : ℕ, l₁ + l₂ = 2 → ∀ q : ℝ × ℝ,
      |q.1 - xi| ≤ 3 / 2 * dx → |q.2 - yj| ≤ 3 / 2 * dy → |partialDeriv2D l₁ l₂ u q| ≤ M₂)
    (k : Fin 8) {p : ℝ × ℝ} (hp : p ∈ eulerianCellCenterRect xi yj dx dy) :
    |partialDeriv2D 0 1 (wenoZQDirPoly xi yj dx dy (wenoZQStencilAvg xi yj dx dy u) k) p -
        partialDeriv2D 0 1 u p| ≤
      3 * M₂ * (dx + dy) ^ 2 / dy := by
  let ubar := wenoZQStencilAvg xi yj dx dy u
  let bT := taylor1Coeffs u xi yj dx dy
  obtain ⟨_, _, h2⟩ := abs_dirCoeffs_sub_taylor1Coeffs_le xi yj hdx hdy hM₂ hu hder2 k
  obtain ⟨_, _, hpx', hpy', hpx, hpy⟩ := mem_eulerianCellCenterRect_bounds hdx hdy hp
  have hpol : |partialDeriv2D 0 1 (wenoZQDirPoly xi yj dx dy ubar k) p -
      partialDeriv2D 0 1 u (xi, yj)| ≤ (9 / 4) * M₂ * (dx + dy) ^ 2 / dy := by
    rw [wenoZQDirPoly_def, partialDeriv2D_zero_one_polyEval xi yj dx hdy.ne',
      wenoZQDirCoeffs_four_idx, wenoZQDirCoeffs_five_idx]
    have hbT2 : bT 2 / dy = partialDeriv2D 0 1 u (xi, yj) := by
      simp only [bT, taylor1Coeffs_two]; field_simp [hdy.ne']
    rw [← hbT2, zero_mul, add_zero, mul_zero, ← sub_div, abs_div, abs_of_pos hdy]
    refine div_le_div_of_nonneg_right ?_ hdy.le
    simpa only [zero_mul, add_zero] using h2.trans_eq (by ring)
  have h01_der : ∀ q : ℝ × ℝ, |q.1 - xi| ≤ 3 / 2 * dx → |q.2 - yj| ≤ 3 / 2 * dy →
      |partialDeriv2D 1 0 (partialDeriv2D 0 1 u) q| ≤ M₂ ∧
        |partialDeriv2D 0 1 (partialDeriv2D 0 1 u) q| ≤ M₂ := fun q hqx hqy ↦ by
    have h1001 : partialDeriv2D 1 0 (partialDeriv2D 0 1 u) q = partialDeriv2D 1 1 u q := by
      simp only [partialDeriv2D_def, iteratedDeriv_zero, iteratedDeriv_one]
    rw [h1001, ← partialDeriv2D_02_eq]
    exact ⟨hder2 1 1 rfl q hqx hqy, hder2 0 2 rfl q hqx hqy⟩
  have hlip : |partialDeriv2D 0 1 u (xi, yj) - partialDeriv2D 0 1 u p| ≤
      (1 / 2) * M₂ * (dx + dy) ^ 2 / dy := by
    rw [abs_sub_comm]
    calc
      |partialDeriv2D 0 1 u p - partialDeriv2D 0 1 u (xi, yj)|
        ≤ M₂ * (|p.1 - xi| + |p.2 - yj|) :=
          abs_partialDeriv2D_lipschitz_box (contDiff_partial_y (n := 1) hu) hM₂ h01_der hpx hpy
      _ ≤ M₂ * (dx / 2 + dy / 2) := by gcongr
      _ = (1 / 2) * M₂ * (dx + dy) * 1 := by ring
      _ ≤ (1 / 2) * M₂ * (dx + dy) * ((dx + dy) / dy) :=
          mul_le_mul_of_nonneg_left ((one_le_div hdy).mpr (by linarith)) (by positivity)
      _ = (1 / 2) * M₂ * (dx + dy) ^ 2 / dy := by ring
  calc
    |partialDeriv2D 0 1 (wenoZQDirPoly xi yj dx dy ubar k) p - partialDeriv2D 0 1 u p|
      = |(partialDeriv2D 0 1 (wenoZQDirPoly xi yj dx dy ubar k) p -
            partialDeriv2D 0 1 u (xi, yj)) +
          (partialDeriv2D 0 1 u (xi, yj) - partialDeriv2D 0 1 u p)| := by ring_nf
    _ ≤ |partialDeriv2D 0 1 (wenoZQDirPoly xi yj dx dy ubar k) p -
            partialDeriv2D 0 1 u (xi, yj)| +
          |partialDeriv2D 0 1 u (xi, yj) - partialDeriv2D 0 1 u p| := abs_add_le _ _
    _ ≤ (9 / 4) * M₂ * (dx + dy) ^ 2 / dy + (1 / 2) * M₂ * (dx + dy) ^ 2 / dy :=
          add_le_add hpol hlip
    _ ≤ 3 * M₂ * (dx + dy) ^ 2 / dy := by
          have hnn : 0 ≤ M₂ * (dx + dy) ^ 2 := by positivity
          have hnum : (9 / 4) * M₂ * (dx + dy) ^ 2 + (1 / 2) * M₂ * (dx + dy) ^ 2 ≤
              3 * M₂ * (dx + dy) ^ 2 := by linarith
          rw [← add_div]; exact div_le_div_of_nonneg_right hnum hdy.le

end Step2DirectionalErrorBounds

/-! ### 2. Step 5 Smoothness Asymptotics and WENO-Z Weight Estimates (`τ^(5/4)`) -/

section SmoothnessAndWeightAsymptotics

private lemma sq_diff_le_sum {a b δ : ℝ} (h : |a - b| ≤ δ) :
    |a ^ 2 - b ^ 2| ≤ δ * (2 * |b| + δ) := by
  have hab : |a + b| ≤ 2 * |b| + δ := by
    calc
      |a + b| = |(a - b) + 2 * b| := by ring_nf
      _ ≤ |a - b| + |2 * b| := abs_add_le _ _
      _ ≤ δ + 2 * |b| := by rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num]; linarith
      _ = 2 * |b| + δ := by ring
  rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring, abs_mul]
  exact mul_le_mul h hab (abs_nonneg _) (le_trans (abs_nonneg _) h)

private lemma wenoZQBeta_sub_grad_sq_le {u : ℝ × ℝ → ℝ} (xi yj : ℝ) {dx dy M₁ M₂ M₃ : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (_hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃)
    (hu : ContDiff ℝ 3 u)
    (hder1 : |partialDeriv2D 1 0 u (xi, yj)| ≤ M₁ ∧ |partialDeriv2D 0 1 u (xi, yj)| ≤ M₁)
    (hder2 : ∀ l₁ l₂ : ℕ, l₁ + l₂ = 2 → ∀ q : ℝ × ℝ,
      |q.1 - xi| ≤ 3 / 2 * dx → |q.2 - yj| ≤ 3 / 2 * dy → |partialDeriv2D l₁ l₂ u q| ≤ M₂)
    (hder3 : ∀ l₁ l₂ : ℕ, l₁ + l₂ = 3 → ∀ q : ℝ × ℝ,
      |q.1 - xi| ≤ 3 / 2 * dx → |q.2 - yj| ≤ 3 / 2 * dy → |partialDeriv2D l₁ l₂ u q| ≤ M₃) :
    let ubar := wenoZQStencilAvg xi yj dx dy u
    let gSq := (dx * partialDeriv2D 1 0 u (xi, yj)) ^ 2 + (dy * partialDeriv2D 0 1 u (xi, yj)) ^ 2
    let h := dx + dy
    |wenoZQBeta0 ubar - gSq| ≤
        (9 / 4) * M₃ * M₁ * h ^ 4 + 28 * M₂ ^ 2 * h ^ 4 +
          48 * M₂ * M₃ * h ^ 5 + 32 * M₃ ^ 2 * h ^ 6 ∧
      ∀ k : Fin 8, |wenoZQBetaDir ubar k - gSq| ≤
        9 * M₂ * M₁ * h ^ 3 + 11 * M₂ ^ 2 * h ^ 4 := by
  intro ubar gSq h
  have hh_nn : 0 ≤ h := (add_pos hdx hdy).le
  have hpx0 : |xi - xi| ≤ 3 / 2 * dx := by simp; linarith
  have hpy0 : |yj - yj| ≤ 3 / 2 * dy := by simp; linarith
  have h20_0 := hder2 2 0 rfl (xi, yj) hpx0 hpy0
  have h11_0 := hder2 1 1 rfl (xi, yj) hpx0 hpy0
  have h02_0 := hder2 0 2 rfl (xi, yj) hpx0 hpy0
  obtain ⟨h10_0, h01_0⟩ := hder1
  let aT := taylor2Coeffs u xi yj dx dy
  obtain ⟨_, ha1, ha2, ha3, ha4, ha5⟩ :=
    abs_optCoeffs_sub_taylor2Coeffs_le xi yj hdx hdy hM₃ hu hder3
  have haT1 : |aT 1| ≤ M₁ * h := by
    simp only [aT, taylor2Coeffs_one, abs_mul, abs_of_pos hdx]
    exact mul_le_mul (by linarith) h10_0 (abs_nonneg _) hh_nn |>.trans_eq (mul_comm _ _)
  have haT2 : |aT 2| ≤ M₁ * h := by
    simp only [aT, taylor2Coeffs_two, abs_mul, abs_of_pos hdy]
    exact mul_le_mul (by linarith) h01_0 (abs_nonneg _) hh_nn |>.trans_eq (mul_comm _ _)
  have haT3 : |aT 3| ≤ M₂ * h ^ 2 / 2 := by
    simp only [aT, taylor2Coeffs_three, abs_mul, abs_div, abs_pow,
      abs_of_pos hdx, show |(2 : ℝ)| = 2 by norm_num]
    calc
      dx ^ 2 / 2 * |partialDeriv2D 2 0 u (xi, yj)|
        ≤ h ^ 2 / 2 * M₂ :=
          mul_le_mul (div_le_div_of_nonneg_right
            (pow_le_pow_left₀ hdx.le (by linarith) 2) (by norm_num)) h20_0
            (abs_nonneg _) (by positivity)
      _ = M₂ * h ^ 2 / 2 := by ring
  have haT4 : |aT 4| ≤ M₂ * h ^ 2 := by
    simp only [aT, taylor2Coeffs_four, abs_mul, abs_of_pos hdx, abs_of_pos hdy]
    calc
      dx * dy * |partialDeriv2D 1 1 u (xi, yj)|
        ≤ (h * h) * M₂ :=
          mul_le_mul (mul_le_mul (by linarith) (by linarith) hdy.le hh_nn)
            h11_0 (abs_nonneg _) (by positivity)
      _ = M₂ * h ^ 2 := by ring
  have haT5 : |aT 5| ≤ M₂ * h ^ 2 / 2 := by
    simp only [aT, taylor2Coeffs_five, abs_mul, abs_div, abs_pow,
      abs_of_pos hdy, show |(2 : ℝ)| = 2 by norm_num]
    calc
      dy ^ 2 / 2 * |partialDeriv2D 0 2 u (xi, yj)|
        ≤ h ^ 2 / 2 * M₂ :=
          mul_le_mul (div_le_div_of_nonneg_right
            (pow_le_pow_left₀ hdy.le (by linarith) 2) (by norm_num)) h02_0
            (abs_nonneg _) (by positivity)
      _ = M₂ * h ^ 2 / 2 := by ring
  let δ3 := (9 / 16) * M₃ * h ^ 3
  have ha1_sq : |wenoZQOptCoeffs ubar 1 ^ 2 - aT 1 ^ 2| ≤ 2 * δ3 * (M₁ * h) + δ3 ^ 2 := by
    calc
      |wenoZQOptCoeffs ubar 1 ^ 2 - aT 1 ^ 2|
        ≤ δ3 * (2 * |aT 1| + δ3) := sq_diff_le_sum ha1
      _ ≤ δ3 * (2 * (M₁ * h) + δ3) := by
          have h1 : 2 * |aT 1| + δ3 ≤ 2 * (M₁ * h) + δ3 := by linarith
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 2 * δ3 * (M₁ * h) + δ3 ^ 2 := by ring
  have ha2_sq : |wenoZQOptCoeffs ubar 2 ^ 2 - aT 2 ^ 2| ≤ 2 * δ3 * (M₁ * h) + δ3 ^ 2 := by
    calc
      |wenoZQOptCoeffs ubar 2 ^ 2 - aT 2 ^ 2|
        ≤ δ3 * (2 * |aT 2| + δ3) := sq_diff_le_sum ha2
      _ ≤ δ3 * (2 * (M₁ * h) + δ3) := by
          have h1 : 2 * |aT 2| + δ3 ≤ 2 * (M₁ * h) + δ3 := by linarith
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 2 * δ3 * (M₁ * h) + δ3 ^ 2 := by ring
  have ha3_abs : |wenoZQOptCoeffs ubar 3| ≤ M₂ * h ^ 2 / 2 + 2 * δ3 := by
    have htri : |wenoZQOptCoeffs ubar 3| ≤ |wenoZQOptCoeffs ubar 3 - aT 3| + |aT 3| := by
      simpa using abs_add_le (wenoZQOptCoeffs ubar 3 - aT 3) (aT 3)
    have h3' : |wenoZQOptCoeffs ubar 3 - aT 3| ≤ 2 * δ3 := ha3
    linarith
  have ha4_abs : |wenoZQOptCoeffs ubar 4| ≤ M₂ * h ^ 2 + δ3 := by
    have htri : |wenoZQOptCoeffs ubar 4| ≤ |wenoZQOptCoeffs ubar 4 - aT 4| + |aT 4| := by
      simpa using abs_add_le (wenoZQOptCoeffs ubar 4 - aT 4) (aT 4)
    have h4' : |wenoZQOptCoeffs ubar 4 - aT 4| ≤ δ3 := ha4
    linarith
  have ha5_abs : |wenoZQOptCoeffs ubar 5| ≤ M₂ * h ^ 2 / 2 + 2 * δ3 := by
    have htri : |wenoZQOptCoeffs ubar 5| ≤ |wenoZQOptCoeffs ubar 5 - aT 5| + |aT 5| := by
      simpa using abs_add_le (wenoZQOptCoeffs ubar 5 - aT 5) (aT 5)
    have h5' : |wenoZQOptCoeffs ubar 5 - aT 5| ≤ 2 * δ3 := ha5
    linarith
  have hβ0 : |wenoZQBeta0 ubar - gSq| ≤
      (9 / 4) * M₃ * M₁ * h ^ 4 + 28 * M₂ ^ 2 * h ^ 4 +
        48 * M₂ * M₃ * h ^ 5 + 32 * M₃ ^ 2 * h ^ 6 := by
    have haT12 : aT 1 ^ 2 + aT 2 ^ 2 = gSq := by
      simp only [aT, taylor2Coeffs_one, taylor2Coeffs_two, gSq]
    rw [wenoZQBeta0_def, wenoZQPolyBeta_def, ← haT12]
    have hsq3 : wenoZQOptCoeffs ubar 3 ^ 2 ≤ (M₂ * h ^ 2 / 2 + 2 * δ3) ^ 2 := by
      rw [← sq_abs (wenoZQOptCoeffs ubar 3)]; exact pow_le_pow_left₀ (abs_nonneg _) ha3_abs 2
    have hsq4 : wenoZQOptCoeffs ubar 4 ^ 2 ≤ (M₂ * h ^ 2 + δ3) ^ 2 := by
      rw [← sq_abs (wenoZQOptCoeffs ubar 4)]; exact pow_le_pow_left₀ (abs_nonneg _) ha4_abs 2
    have hsq5 : wenoZQOptCoeffs ubar 5 ^ 2 ≤ (M₂ * h ^ 2 / 2 + 2 * δ3) ^ 2 := by
      rw [← sq_abs (wenoZQOptCoeffs ubar 5)]; exact pow_le_pow_left₀ (abs_nonneg _) ha5_abs 2
    have hsplit : (wenoZQOptCoeffs ubar 1 ^ 2 + wenoZQOptCoeffs ubar 2 ^ 2 +
          13 / 3 * wenoZQOptCoeffs ubar 3 ^ 2 + 7 / 6 * wenoZQOptCoeffs ubar 4 ^ 2 +
          13 / 3 * wenoZQOptCoeffs ubar 5 ^ 2) - (aT 1 ^ 2 + aT 2 ^ 2) =
        (wenoZQOptCoeffs ubar 1 ^ 2 - aT 1 ^ 2) + (wenoZQOptCoeffs ubar 2 ^ 2 - aT 2 ^ 2) +
          (13 / 3 * wenoZQOptCoeffs ubar 3 ^ 2 + 7 / 6 * wenoZQOptCoeffs ubar 4 ^ 2 +
            13 / 3 * wenoZQOptCoeffs ubar 5 ^ 2) := by ring
    rw [hsplit]
    have htail_nn : 0 ≤ 13 / 3 * wenoZQOptCoeffs ubar 3 ^ 2 + 7 / 6 * wenoZQOptCoeffs ubar 4 ^ 2 +
        13 / 3 * wenoZQOptCoeffs ubar 5 ^ 2 := by positivity
    have htri1 : |(wenoZQOptCoeffs ubar 1 ^ 2 - aT 1 ^ 2) +
          (wenoZQOptCoeffs ubar 2 ^ 2 - aT 2 ^ 2) +
        (13 / 3 * wenoZQOptCoeffs ubar 3 ^ 2 + 7 / 6 * wenoZQOptCoeffs ubar 4 ^ 2 +
          13 / 3 * wenoZQOptCoeffs ubar 5 ^ 2)| ≤
        |wenoZQOptCoeffs ubar 1 ^ 2 - aT 1 ^ 2| + |wenoZQOptCoeffs ubar 2 ^ 2 - aT 2 ^ 2| +
        (13 / 3 * wenoZQOptCoeffs ubar 3 ^ 2 + 7 / 6 * wenoZQOptCoeffs ubar 4 ^ 2 +
          13 / 3 * wenoZQOptCoeffs ubar 5 ^ 2) := by
      have ha := abs_add_le ((wenoZQOptCoeffs ubar 1 ^ 2 - aT 1 ^ 2) +
          (wenoZQOptCoeffs ubar 2 ^ 2 - aT 2 ^ 2))
          (13 / 3 * wenoZQOptCoeffs ubar 3 ^ 2 + 7 / 6 * wenoZQOptCoeffs ubar 4 ^ 2 +
            13 / 3 * wenoZQOptCoeffs ubar 5 ^ 2)
      have hb := abs_add_le (wenoZQOptCoeffs ubar 1 ^ 2 - aT 1 ^ 2)
          (wenoZQOptCoeffs ubar 2 ^ 2 - aT 2 ^ 2)
      rw [abs_of_nonneg htail_nn] at ha; linarith
    have hexp : (2 * δ3 * (M₁ * h) + δ3 ^ 2) + (2 * δ3 * (M₁ * h) + δ3 ^ 2) +
        (13 / 3 * (M₂ * h ^ 2 / 2 + 2 * δ3) ^ 2 + 7 / 6 * (M₂ * h ^ 2 + δ3) ^ 2 +
          13 / 3 * (M₂ * h ^ 2 / 2 + 2 * δ3) ^ 2) =
        (9 / 4) * M₃ * M₁ * h ^ 4 + (10 / 3) * M₂ ^ 2 * h ^ 4 +
          (177 / 16) * M₂ * M₃ * h ^ 5 + (6129 / 512) * M₃ ^ 2 * h ^ 6 := by
      dsimp only [δ3]; ring
    have hpoly : (2 * δ3 * (M₁ * h) + δ3 ^ 2) + (2 * δ3 * (M₁ * h) + δ3 ^ 2) +
          (13 / 3 * (M₂ * h ^ 2 / 2 + 2 * δ3) ^ 2 + 7 / 6 * (M₂ * h ^ 2 + δ3) ^ 2 +
            13 / 3 * (M₂ * h ^ 2 / 2 + 2 * δ3) ^ 2) ≤
        (9 / 4) * M₃ * M₁ * h ^ 4 + 28 * M₂ ^ 2 * h ^ 4 +
          48 * M₂ * M₃ * h ^ 5 + 32 * M₃ ^ 2 * h ^ 6 := by
      have h1 : 0 ≤ M₂ ^ 2 * h ^ 4 := by positivity
      have h2 : 0 ≤ M₂ * M₃ * h ^ 5 := by positivity
      have h3 : 0 ≤ M₃ ^ 2 * h ^ 6 := by positivity
      linarith
    linarith
  refine ⟨hβ0, fun k ↦ ?_⟩
  let bT := taylor1Coeffs u xi yj dx dy
  obtain ⟨_, hb1, hb2⟩ :=
    abs_dirCoeffs_sub_taylor1Coeffs_le xi yj hdx hdy hM₂ (hu.of_le (by norm_num)) hder2 k
  have hbT1 : |bT 1| ≤ M₁ * h := by
    simp only [bT, taylor1Coeffs_one, abs_mul, abs_of_pos hdx]
    exact (mul_le_mul (by linarith) h10_0 (abs_nonneg _) hh_nn).trans_eq (mul_comm _ _)
  have hbT2 : |bT 2| ≤ M₁ * h := by
    simp only [bT, taylor1Coeffs_two, abs_mul, abs_of_pos hdy]
    exact (mul_le_mul (by linarith) h01_0 (abs_nonneg _) hh_nn).trans_eq (mul_comm _ _)
  let δ2 := (9 / 8) * M₂ * h ^ 2
  have hb1_sq : |wenoZQDirCoeffs ubar k 1 ^ 2 - bT 1 ^ 2| ≤
      2 * (2 * δ2) * (M₁ * h) + (2 * δ2) ^ 2 := by
    calc
      |wenoZQDirCoeffs ubar k 1 ^ 2 - bT 1 ^ 2|
        ≤ (2 * δ2) * (2 * |bT 1| + 2 * δ2) := sq_diff_le_sum hb1
      _ ≤ (2 * δ2) * (2 * (M₁ * h) + 2 * δ2) := by
          have h1 : 2 * |bT 1| + 2 * δ2 ≤ 2 * (M₁ * h) + 2 * δ2 := by linarith
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 2 * (2 * δ2) * (M₁ * h) + (2 * δ2) ^ 2 := by ring
  have hb2_sq : |wenoZQDirCoeffs ubar k 2 ^ 2 - bT 2 ^ 2| ≤
      2 * (2 * δ2) * (M₁ * h) + (2 * δ2) ^ 2 := by
    calc
      |wenoZQDirCoeffs ubar k 2 ^ 2 - bT 2 ^ 2|
        ≤ (2 * δ2) * (2 * |bT 2| + 2 * δ2) := sq_diff_le_sum hb2
      _ ≤ (2 * δ2) * (2 * (M₁ * h) + 2 * δ2) := by
          have h1 : 2 * |bT 2| + 2 * δ2 ≤ 2 * (M₁ * h) + 2 * δ2 := by linarith
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 2 * (2 * δ2) * (M₁ * h) + (2 * δ2) ^ 2 := by ring
  have hbT12 : bT 1 ^ 2 + bT 2 ^ 2 = gSq := by
    simp only [bT, taylor1Coeffs_one, taylor1Coeffs_two, gSq]
  rw [wenoZQBetaDir_def, ← hbT12,
    show (wenoZQDirCoeffs ubar k 1 ^ 2 + wenoZQDirCoeffs ubar k 2 ^ 2) - (bT 1 ^ 2 + bT 2 ^ 2) =
      (wenoZQDirCoeffs ubar k 1 ^ 2 - bT 1 ^ 2) + (wenoZQDirCoeffs ubar k 2 ^ 2 - bT 2 ^ 2) by
      ring]
  have h1 : 0 ≤ M₂ ^ 2 * h ^ 4 := by positivity
  have hexp2 : (2 * (2 * δ2) * (M₁ * h) + (2 * δ2) ^ 2) +
      (2 * (2 * δ2) * (M₁ * h) + (2 * δ2) ^ 2) =
      9 * M₂ * M₁ * h ^ 3 + (81 / 8) * M₂ ^ 2 * h ^ 4 := by
    dsimp only [δ2]; ring
  calc
    |(wenoZQDirCoeffs ubar k 1 ^ 2 - bT 1 ^ 2) + (wenoZQDirCoeffs ubar k 2 ^ 2 - bT 2 ^ 2)|
      ≤ |wenoZQDirCoeffs ubar k 1 ^ 2 - bT 1 ^ 2| + |wenoZQDirCoeffs ubar k 2 ^ 2 - bT 2 ^ 2| :=
        abs_add_le _ _
    _ ≤ (2 * (2 * δ2) * (M₁ * h) + (2 * δ2) ^ 2) +
          (2 * (2 * δ2) * (M₁ * h) + (2 * δ2) ^ 2) := add_le_add hb1_sq hb2_sq
    _ ≤ 9 * M₂ * M₁ * h ^ 3 + 11 * M₂ ^ 2 * h ^ 4 := by linarith

/-- Explicit Appendix A smoothness asymptotics (`β_k = ‖∇u‖^2 O(h^2) + O(h^3)`,
`τ = O(h^3)` when `∇u ≠ 0` and `τ = O(h^4)` when `∇u = 0`). -/
theorem wenoZQSmoothness_asymptotics {u : ℝ × ℝ → ℝ} (xi yj : ℝ) {dx dy M₁ M₂ M₃ : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃)
    (hu : ContDiff ℝ 3 u)
    (hder1 : |partialDeriv2D 1 0 u (xi, yj)| ≤ M₁ ∧ |partialDeriv2D 0 1 u (xi, yj)| ≤ M₁)
    (hder2 : ∀ l₁ l₂ : ℕ, l₁ + l₂ = 2 → ∀ q : ℝ × ℝ,
      |q.1 - xi| ≤ 3 / 2 * dx → |q.2 - yj| ≤ 3 / 2 * dy → |partialDeriv2D l₁ l₂ u q| ≤ M₂)
    (hder3 : ∀ l₁ l₂ : ℕ, l₁ + l₂ = 3 → ∀ q : ℝ × ℝ,
      |q.1 - xi| ≤ 3 / 2 * dx → |q.2 - yj| ≤ 3 / 2 * dy → |partialDeriv2D l₁ l₂ u q| ≤ M₃) :
    let ubar := wenoZQStencilAvg xi yj dx dy u
    let gSq := (dx * partialDeriv2D 1 0 u (xi, yj)) ^ 2 + (dy * partialDeriv2D 0 1 u (xi, yj)) ^ 2
    let h := dx + dy
    let Cτ₃ := 9 * M₂ * M₁ + (9 / 4) * M₃ * M₁ * h +
        39 * M₂ ^ 2 * h + 48 * M₂ * M₃ * h ^ 2 + 32 * M₃ ^ 2 * h ^ 3
    wenoZQTau ubar ≤ Cτ₃ * h ^ 3 ∧
      ((partialDeriv2D 1 0 u (xi, yj) = 0 ∧ partialDeriv2D 0 1 u (xi, yj) = 0) →
        wenoZQTau ubar ≤
          (39 * M₂ ^ 2 + 48 * M₂ * M₃ * h + 32 * M₃ ^ 2 * h ^ 2) * h ^ 4) ∧
      ∀ k : Fin 9, |wenoZQBeta ubar k - gSq| ≤ Cτ₃ * h ^ 3 := by
  intro ubar gSq h Cτ₃
  obtain ⟨h0, hk⟩ := wenoZQBeta_sub_grad_sq_le xi yj hdx hdy hM₁ hM₂ hM₃ hu hder1 hder2 hder3
  have hh_nn : 0 ≤ h := (add_pos hdx hdy).le
  have hCτ_exp : Cτ₃ * h ^ 3 = 9 * M₂ * M₁ * h ^ 3 + (9 / 4) * M₃ * M₁ * h ^ 4 +
      39 * M₂ ^ 2 * h ^ 4 + 48 * M₂ * M₃ * h ^ 5 + 32 * M₃ ^ 2 * h ^ 6 := by
    dsimp [Cτ₃]; ring
  have hall : ∀ k : Fin 9, |wenoZQBeta ubar k - gSq| ≤ Cτ₃ * h ^ 3 := by
    intro k
    refine Fin.cases ?_ (fun j ↦ ?_) k
    · rw [wenoZQBeta_zero]
      have h1 : 0 ≤ 9 * M₂ * M₁ * h ^ 3 := by positivity
      have h2 : 0 ≤ 11 * M₂ ^ 2 * h ^ 4 := by positivity
      linarith
    · rw [wenoZQBeta_succ]
      have h1 : 0 ≤ (9 / 4) * M₃ * M₁ * h ^ 4 := by positivity
      have h2 : 0 ≤ 28 * M₂ ^ 2 * h ^ 4 := by positivity
      have h3 : 0 ≤ 48 * M₂ * M₃ * h ^ 5 := by positivity
      have h4 : 0 ≤ 32 * M₃ ^ 2 * h ^ 6 := by positivity
      linarith [hk j]
  have htau1 : wenoZQTau ubar ≤ Cτ₃ * h ^ 3 := by
    rw [wenoZQTau_def, div_le_iff₀ (by norm_num)]
    calc
      ∑ j : Fin 8, |wenoZQBeta0 ubar - wenoZQBetaDir ubar j|
        ≤ ∑ j : Fin 8, (|wenoZQBeta0 ubar - gSq| + |wenoZQBetaDir ubar j - gSq|) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have htr : wenoZQBeta0 ubar - wenoZQBetaDir ubar j =
                (wenoZQBeta0 ubar - gSq) - (wenoZQBetaDir ubar j - gSq) := by ring
            rw [htr]; exact abs_sub _ _
      _ ≤ ∑ _j : Fin 8, Cτ₃ * h ^ 3 := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hB := hk j; linarith
      _ = Cτ₃ * h ^ 3 * 8 := by simp [Finset.sum_const]; ring
  refine ⟨htau1, ?_, hall⟩
  rintro ⟨hx0, hy0⟩
  obtain ⟨h0', hk'⟩ := wenoZQBeta_sub_grad_sq_le xi yj hdx hdy le_rfl hM₂ hM₃ hu
    ⟨by simp [hx0], by simp [hy0]⟩ hder2 hder3
  have hg0 : (dx * partialDeriv2D 1 0 u (xi, yj)) ^ 2 +
      (dy * partialDeriv2D 0 1 u (xi, yj)) ^ 2 = 0 := by simp [hx0, hy0]
  rw [hg0] at h0' hk'
  simp only [sub_zero, mul_zero, zero_mul, zero_add] at h0' hk'
  rw [wenoZQTau_def, div_le_iff₀ (by norm_num)]
  calc
    ∑ j : Fin 8, |wenoZQBeta0 ubar - wenoZQBetaDir ubar j|
      ≤ ∑ j : Fin 8, (|wenoZQBeta0 ubar| + |wenoZQBetaDir ubar j|) :=
          Finset.sum_le_sum fun j _ ↦ abs_sub _ _
    _ ≤ ∑ _j : Fin 8, ((39 * M₂ ^ 2 + 48 * M₂ * M₃ * h + 32 * M₃ ^ 2 * h ^ 2) * h ^ 4) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hkj := hk' j
          linarith
    _ = (39 * M₂ ^ 2 + 48 * M₂ * M₃ * h + 32 * M₃ ^ 2 * h ^ 2) * h ^ 4 * 8 := by
          simp [Finset.sum_const]; ring

/-- Step 5 nonlinear weight closeness `|ω_k - γ_k| = O(h^(15/4))` for fixed `ε > 0`
(`arXiv:2406.01479v1`, Appendix A). -/
theorem abs_wenoZQWeight_sub_gamma_le_fixedEps {ε : ℝ} (hε : 0 < ε) {γ : Fin 9 → ℝ}
    (hγ : ∀ l, 0 ≤ γ l) (hsum : ∑ l : Fin 9, γ l = 1)
    {u : ℝ × ℝ → ℝ} (xi yj : ℝ) {dx dy M₁ M₂ M₃ : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃)
    (hu : ContDiff ℝ 3 u)
    (hder1 : |partialDeriv2D 1 0 u (xi, yj)| ≤ M₁ ∧ |partialDeriv2D 0 1 u (xi, yj)| ≤ M₁)
    (hder2 : ∀ l₁ l₂ : ℕ, l₁ + l₂ = 2 → ∀ q : ℝ × ℝ,
      |q.1 - xi| ≤ 3 / 2 * dx → |q.2 - yj| ≤ 3 / 2 * dy → |partialDeriv2D l₁ l₂ u q| ≤ M₂)
    (hder3 : ∀ l₁ l₂ : ℕ, l₁ + l₂ = 3 → ∀ q : ℝ × ℝ,
      |q.1 - xi| ≤ 3 / 2 * dx → |q.2 - yj| ≤ 3 / 2 * dy → |partialDeriv2D l₁ l₂ u q| ≤ M₃)
    (k : Fin 9) :
    let h := dx + dy
    let Cτ₃ := 9 * M₂ * M₁ + (9 / 4) * M₃ * M₁ * h +
        39 * M₂ ^ 2 * h + 48 * M₂ * M₃ * h ^ 2 + 32 * M₃ ^ 2 * h ^ 3
    |wenoZQWeight ε γ (wenoZQStencilAvg xi yj dx dy u) k - γ k| ≤
      2 * (Cτ₃ ^ ((5 : ℝ) / 4) / ε) * h ^ ((15 : ℝ) / 4) := by
  intro h Cτ₃
  let ubar := wenoZQStencilAvg xi yj dx dy u
  have htau := (wenoZQSmoothness_asymptotics xi yj hdx hdy hM₁ hM₂ hM₃ hu hder1 hder2 hder3).1
  have hCτ_nn : 0 ≤ Cτ₃ := by dsimp [Cτ₃]; positivity
  have hh_nn : 0 ≤ h := (add_pos hdx hdy).le
  have hrpow : wenoZQTau ubar ^ ((5 : ℝ) / 4) ≤ Cτ₃ ^ ((5 : ℝ) / 4) * h ^ ((15 : ℝ) / 4) := by
    calc
      wenoZQTau ubar ^ ((5 : ℝ) / 4)
        ≤ (Cτ₃ * h ^ 3) ^ ((5 : ℝ) / 4) :=
          Real.rpow_le_rpow (wenoZQTau_nonneg ubar) htau (by norm_num)
      _ = Cτ₃ ^ ((5 : ℝ) / 4) * (h ^ (3 : ℝ)) ^ ((5 : ℝ) / 4) := by
          rw [← Real.rpow_natCast h 3]
          exact Real.mul_rpow hCτ_nn (Real.rpow_nonneg hh_nn 3)
      _ = Cτ₃ ^ ((5 : ℝ) / 4) * h ^ ((15 : ℝ) / 4) := by
          rw [← Real.rpow_mul hh_nn, show (3 : ℝ) * (5 / 4 : ℝ) = 15 / 4 by norm_num]
  have hgen := abs_wenoZWeight_sub_linear_le (m := 8) (ε := ε) (τ := wenoZQTau ubar ^ ((5 : ℝ) / 4))
    (lam := γ) (si := wenoZQBeta ubar) hγ hsum (wenoZQTau_rpow_nonneg ubar) hε
    (wenoZQBeta_nonneg ubar) k
  have hγ_le : γ k ≤ 1 := by
    rw [← hsum]; exact Finset.single_le_sum (fun l _ ↦ hγ l) (Finset.mem_univ k)
  calc
    |wenoZQWeight ε γ ubar k - γ k|
      ≤ γ k * (wenoZQTau ubar ^ ((5 : ℝ) / 4) / ε) := hgen
    _ ≤ 1 * (Cτ₃ ^ ((5 : ℝ) / 4) * h ^ ((15 : ℝ) / 4) / ε) :=
        mul_le_mul hγ_le (div_le_div_of_nonneg_right hrpow hε.le)
          (div_nonneg (wenoZQTau_rpow_nonneg ubar) hε.le) (by norm_num)
    _ = (Cτ₃ ^ ((5 : ℝ) / 4) / ε) * h ^ ((15 : ℝ) / 4) := by ring
    _ ≤ 2 * (Cτ₃ ^ ((5 : ℝ) / 4) / ε) * h ^ ((15 : ℝ) / 4) := by
        have hpos : 0 ≤ (Cτ₃ ^ ((5 : ℝ) / 4) / ε) * h ^ ((15 : ℝ) / 4) :=
          mul_nonneg (div_nonneg (Real.rpow_nonneg hCτ_nn _) hε.le) (Real.rpow_nonneg hh_nn _)
        linarith

/-- Step 5 nonlinear weight closeness `|ω_k - γ_k| = O(h^(7/4))` under the non-vanishing
gradient condition `(dx * ∂_x u)^2 + (dy * ∂_y u)^2 ≥ c_g * (dx + dy)^2` (covering uniform /
bounded-aspect-ratio grids with `Du(x_i, y_j) ≠ 0`, `arXiv:2406.01479v1`, Appendix A). -/
theorem abs_wenoZQWeight_sub_gamma_le_scaled {ε : ℝ} (hε : 0 < ε) {γ : Fin 9 → ℝ}
    (hγ : ∀ l, 0 ≤ γ l) (hsum : ∑ l : Fin 9, γ l = 1)
    {u : ℝ × ℝ → ℝ} (xi yj : ℝ) {dx dy M₁ M₂ M₃ c_g : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃) (hc_g : 0 < c_g)
    (hu : ContDiff ℝ 3 u)
    (hgrad_lb : c_g * (dx + dy) ^ 2 ≤
      (dx * partialDeriv2D 1 0 u (xi, yj)) ^ 2 + (dy * partialDeriv2D 0 1 u (xi, yj)) ^ 2)
    (hder1 : |partialDeriv2D 1 0 u (xi, yj)| ≤ M₁ ∧ |partialDeriv2D 0 1 u (xi, yj)| ≤ M₁)
    (hder2 : ∀ l₁ l₂ : ℕ, l₁ + l₂ = 2 → ∀ q : ℝ × ℝ,
      |q.1 - xi| ≤ 3 / 2 * dx → |q.2 - yj| ≤ 3 / 2 * dy → |partialDeriv2D l₁ l₂ u q| ≤ M₂)
    (hder3 : ∀ l₁ l₂ : ℕ, l₁ + l₂ = 3 → ∀ q : ℝ × ℝ,
      |q.1 - xi| ≤ 3 / 2 * dx → |q.2 - yj| ≤ 3 / 2 * dy → |partialDeriv2D l₁ l₂ u q| ≤ M₃)
    (hsmall : (9 * M₂ * M₁ + (9 / 4) * M₃ * M₁ * (dx + dy) + 39 * M₂ ^ 2 * (dx + dy) +
        48 * M₂ * M₃ * (dx + dy) ^ 2 + 32 * M₃ ^ 2 * (dx + dy) ^ 3) * (dx + dy) ≤ c_g / 2)
    (k : Fin 9) :
    let h := dx + dy
    let Cτ₃ := 9 * M₂ * M₁ + (9 / 4) * M₃ * M₁ * h +
        39 * M₂ ^ 2 * h + 48 * M₂ * M₃ * h ^ 2 + 32 * M₃ ^ 2 * h ^ 3
    |wenoZQWeight ε γ (wenoZQStencilAvg xi yj dx dy u) k - γ k| ≤
      2 * (Cτ₃ ^ ((5 : ℝ) / 4) / (c_g / 2)) * h ^ ((7 : ℝ) / 4) := by
  intro h Cτ₃
  let ubar := wenoZQStencilAvg xi yj dx dy u
  have hasym := wenoZQSmoothness_asymptotics xi yj hdx hdy hM₁ hM₂ hM₃ hu hder1 hder2 hder3
  have htau := hasym.1
  have hbeta := hasym.2.2
  have hh_pos : 0 < h := add_pos hdx hdy
  have hCτ_nn : 0 ≤ Cτ₃ := by dsimp [Cτ₃]; positivity
  have hβ_lb : ∀ l : Fin 9, (c_g / 2) * h ^ 2 ≤ wenoZQBeta ubar l := fun l ↦ by
    have hbl := (abs_le.mp (hbeta l)).1
    have hsmall_sq : Cτ₃ * h ^ 3 ≤ (c_g / 2) * h ^ 2 := by
      have : Cτ₃ * h ≤ c_g / 2 := hsmall
      calc
        Cτ₃ * h ^ 3 = (Cτ₃ * h) * h ^ 2 := by ring
        _ ≤ (c_g / 2) * h ^ 2 := mul_le_mul_of_nonneg_right this (sq_nonneg h)
    have hgrad_lb' : c_g * h ^ 2 ≤ (dx * partialDeriv2D 1 0 u (xi, yj)) ^ 2 +
        (dy * partialDeriv2D 0 1 u (xi, yj)) ^ 2 := hgrad_lb
    have hbl' : -(Cτ₃ * h ^ 3) ≤ wenoZQBeta ubar l -
        ((dx * partialDeriv2D 1 0 u (xi, yj)) ^ 2 + (dy * partialDeriv2D 0 1 u (xi, yj)) ^ 2) :=
      hbl
    linarith
  have hgen := abs_wenoZWeight_sub_linear_le_of_le (m := 8) (ε := ε)
    (τ := wenoZQTau ubar ^ ((5 : ℝ) / 4)) (M := (c_g / 2) * h ^ 2) (lam := γ)
    (si := wenoZQBeta ubar) hγ hsum (wenoZQTau_rpow_nonneg ubar) hε (by positivity) hβ_lb k
  have hγ_le : γ k ≤ 1 := by
    rw [← hsum]; exact Finset.single_le_sum (fun l _ ↦ hγ l) (Finset.mem_univ k)
  have hrpow : wenoZQTau ubar ^ ((5 : ℝ) / 4) ≤ Cτ₃ ^ ((5 : ℝ) / 4) * h ^ ((15 : ℝ) / 4) := by
    calc
      wenoZQTau ubar ^ ((5 : ℝ) / 4)
        ≤ (Cτ₃ * h ^ 3) ^ ((5 : ℝ) / 4) :=
          Real.rpow_le_rpow (wenoZQTau_nonneg ubar) htau (by norm_num)
      _ = Cτ₃ ^ ((5 : ℝ) / 4) * (h ^ (3 : ℝ)) ^ ((5 : ℝ) / 4) := by
          rw [← Real.rpow_natCast h 3]
          exact Real.mul_rpow hCτ_nn (Real.rpow_nonneg hh_pos.le 3)
      _ = Cτ₃ ^ ((5 : ℝ) / 4) * h ^ ((15 : ℝ) / 4) := by
          rw [← Real.rpow_mul hh_pos.le, show (3 : ℝ) * (5 / 4 : ℝ) = 15 / 4 by norm_num]
  have hpow_div : h ^ ((15 : ℝ) / 4) / h ^ 2 = h ^ ((7 : ℝ) / 4) := by
    rw [← Real.rpow_natCast h 2, ← Real.rpow_sub hh_pos]; norm_num
  have hden_pos : 0 < (c_g / 2) * h ^ 2 := by positivity
  have hterm_nn : 0 ≤ (Cτ₃ ^ ((5 : ℝ) / 4) / (c_g / 2)) * (h ^ ((15 : ℝ) / 4) / h ^ 2) :=
    mul_nonneg (div_nonneg (Real.rpow_nonneg hCτ_nn _) (by positivity))
      (div_nonneg (Real.rpow_nonneg hh_pos.le _) (sq_nonneg h))
  have htau_div_nn : 0 ≤ wenoZQTau ubar ^ ((5 : ℝ) / 4) / (ε + (c_g / 2) * h ^ 2) :=
    div_nonneg (wenoZQTau_rpow_nonneg ubar) (by positivity)
  have hbound_nn : 0 ≤ Cτ₃ ^ ((5 : ℝ) / 4) * h ^ ((15 : ℝ) / 4) :=
    mul_nonneg (Real.rpow_nonneg hCτ_nn _) (Real.rpow_nonneg hh_pos.le _)
  calc
    |wenoZQWeight ε γ ubar k - γ k|
      ≤ γ k * (wenoZQTau ubar ^ ((5 : ℝ) / 4) / (ε + (c_g / 2) * h ^ 2)) := hgen
    _ ≤ 1 * (Cτ₃ ^ ((5 : ℝ) / 4) * h ^ ((15 : ℝ) / 4) / ((c_g / 2) * h ^ 2)) :=
        mul_le_mul hγ_le (div_le_div₀ hbound_nn hrpow hden_pos (by linarith))
          htau_div_nn (by norm_num)
    _ = (Cτ₃ ^ ((5 : ℝ) / 4) / (c_g / 2)) * (h ^ ((15 : ℝ) / 4) / h ^ 2) := by
          rw [one_mul, div_mul_div_comm, mul_comm (c_g / 2) (h ^ 2), div_eq_mul_inv,
            mul_inv, ← mul_assoc, div_eq_mul_inv, div_eq_mul_inv, mul_assoc]
    _ ≤ 2 * (Cτ₃ ^ ((5 : ℝ) / 4) / (c_g / 2)) * (h ^ ((15 : ℝ) / 4) / h ^ 2) := by linarith
    _ = 2 * (Cτ₃ ^ ((5 : ℝ) / 4) / (c_g / 2)) * h ^ ((7 : ℝ) / 4) := by rw [hpow_div]

/-- Step 5 nonlinear weight closeness `|ω_k - γ_k| = O(h)` at a critical point `∇u = 0` when
`ε ≥ c_e * (dx + dy)^4` (covering `ε = h^2` or `ε = h^4`, `arXiv:2406.01479v1`, Appendix A). -/
theorem abs_wenoZQWeight_sub_gamma_le_critical {ε : ℝ} (hε : 0 < ε) {γ : Fin 9 → ℝ}
    (hγ : ∀ l, 0 ≤ γ l) (hsum : ∑ l : Fin 9, γ l = 1)
    {u : ℝ × ℝ → ℝ} (xi yj : ℝ) {dx dy M₂ M₃ c_e : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃) (hc_e : 0 < c_e)
    (hu : ContDiff ℝ 3 u)
    (hgrad_zero : partialDeriv2D 1 0 u (xi, yj) = 0 ∧ partialDeriv2D 0 1 u (xi, yj) = 0)
    (heps_lb : c_e * (dx + dy) ^ 4 ≤ ε)
    (hder2 : ∀ l₁ l₂ : ℕ, l₁ + l₂ = 2 → ∀ q : ℝ × ℝ,
      |q.1 - xi| ≤ 3 / 2 * dx → |q.2 - yj| ≤ 3 / 2 * dy → |partialDeriv2D l₁ l₂ u q| ≤ M₂)
    (hder3 : ∀ l₁ l₂ : ℕ, l₁ + l₂ = 3 → ∀ q : ℝ × ℝ,
      |q.1 - xi| ≤ 3 / 2 * dx → |q.2 - yj| ≤ 3 / 2 * dy → |partialDeriv2D l₁ l₂ u q| ≤ M₃)
    (k : Fin 9) :
    let h := dx + dy
    let Cτ₄ := 39 * M₂ ^ 2 + 48 * M₂ * M₃ * h + 32 * M₃ ^ 2 * h ^ 2
    |wenoZQWeight ε γ (wenoZQStencilAvg xi yj dx dy u) k - γ k| ≤
      2 * (Cτ₄ ^ ((5 : ℝ) / 4) / c_e) * h := by
  intro h Cτ₄
  let ubar := wenoZQStencilAvg xi yj dx dy u
  have hM₁ : |partialDeriv2D 1 0 u (xi, yj)| ≤ 0 ∧ |partialDeriv2D 0 1 u (xi, yj)| ≤ 0 :=
    ⟨by simp [hgrad_zero.1], by simp [hgrad_zero.2]⟩
  have htau4 := (wenoZQSmoothness_asymptotics xi yj hdx hdy le_rfl hM₂ hM₃ hu hM₁ hder2 hder3).2.1
    hgrad_zero
  have hCτ_nn : 0 ≤ Cτ₄ := by dsimp [Cτ₄]; positivity
  have hh_pos : 0 < h := add_pos hdx hdy
  have hrpow : wenoZQTau ubar ^ ((5 : ℝ) / 4) ≤ Cτ₄ ^ ((5 : ℝ) / 4) * h ^ 5 := by
    calc
      wenoZQTau ubar ^ ((5 : ℝ) / 4)
        ≤ (Cτ₄ * h ^ 4) ^ ((5 : ℝ) / 4) :=
          Real.rpow_le_rpow (wenoZQTau_nonneg ubar) htau4 (by norm_num)
      _ = Cτ₄ ^ ((5 : ℝ) / 4) * (h ^ (4 : ℝ)) ^ ((5 : ℝ) / 4) := by
          rw [← Real.rpow_natCast h 4]
          exact Real.mul_rpow hCτ_nn (Real.rpow_nonneg hh_pos.le 4)
      _ = Cτ₄ ^ ((5 : ℝ) / 4) * h ^ ((5 : ℝ)) := by
          rw [← Real.rpow_mul hh_pos.le, show (4 : ℝ) * (5 / 4 : ℝ) = 5 by norm_num]
      _ = Cτ₄ ^ ((5 : ℝ) / 4) * h ^ 5 := by simp
  have hgen := abs_wenoZWeight_sub_linear_le (m := 8) (ε := ε) (τ := wenoZQTau ubar ^ ((5 : ℝ) / 4))
    (lam := γ) (si := wenoZQBeta ubar) hγ hsum (wenoZQTau_rpow_nonneg ubar) hε
    (wenoZQBeta_nonneg ubar) k
  have hγ_le : γ k ≤ 1 := by
    rw [← hsum]; exact Finset.single_le_sum (fun l _ ↦ hγ l) (Finset.mem_univ k)
  have hden_pos : 0 < c_e * h ^ 4 := by positivity
  have hterm_nn : 0 ≤ (Cτ₄ ^ ((5 : ℝ) / 4) / c_e) * h :=
    mul_nonneg (div_nonneg (Real.rpow_nonneg hCτ_nn _) hc_e.le) hh_pos.le
  have htau_div_nn : 0 ≤ wenoZQTau ubar ^ ((5 : ℝ) / 4) / ε :=
    div_nonneg (wenoZQTau_rpow_nonneg ubar) hε.le
  have hbound_nn : 0 ≤ Cτ₄ ^ ((5 : ℝ) / 4) * h ^ 5 :=
    mul_nonneg (Real.rpow_nonneg hCτ_nn _) (pow_nonneg hh_pos.le 5)
  calc
    |wenoZQWeight ε γ ubar k - γ k|
      ≤ γ k * (wenoZQTau ubar ^ ((5 : ℝ) / 4) / ε) := hgen
    _ ≤ 1 * (Cτ₄ ^ ((5 : ℝ) / 4) * h ^ 5 / (c_e * h ^ 4)) :=
        mul_le_mul hγ_le (div_le_div₀ hbound_nn hrpow hden_pos heps_lb)
          htau_div_nn (by norm_num)
    _ = (Cτ₄ ^ ((5 : ℝ) / 4) / c_e) * h := by field_simp [hc_e.ne', hh_pos.ne']
    _ ≤ 2 * (Cτ₄ ^ ((5 : ℝ) / 4) / c_e) * h := by linarith

end SmoothnessAndWeightAsymptotics

/-! ### 3. Remark A.1: Third-Order Pointwise & Derivative Accuracy of `wenoZQReconPoly` -/

section RemarkA1Accuracy

/-- Common Remark A.1 combination bound given a uniform bound `δw` on `|ω_l - γ_l|`. -/
private lemma abs_recon_err_of_weight_err {ε : ℝ} (hε : 0 < ε) {γ : Fin 9 → ℝ}
    (hγ : ∀ l, 0 ≤ γ l) (hsum : ∑ l : Fin 9, γ l = 1) (hγ0 : 0 < γ 0)
    (ubar : Fin 9 → ℝ) (δw e_opt e_dir : ℝ) (hδw : 0 ≤ δw) (_he_opt : 0 ≤ e_opt)
    (he_dir : 0 ≤ e_dir)
    (hw : ∀ l : Fin 9, |wenoZQWeight ε γ ubar l - γ l| ≤ δw)
    (a_opt : ℝ) (ha_opt : |a_opt| ≤ e_opt)
    (a_dir : Fin 8 → ℝ) (ha_dir : ∀ k : Fin 8, |a_dir k| ≤ e_dir) :
    |a_opt + (wenoZQWeight ε γ ubar 0 - γ 0) *
          ((γ 0)⁻¹ * a_opt - ∑ k : Fin 8, (γ k.succ / γ 0) * a_dir k) +
        ∑ k : Fin 8, (wenoZQWeight ε γ ubar k.succ - γ k.succ) * a_dir k| ≤
      e_opt + δw * ((e_opt + e_dir) / γ 0 + 8 * e_dir) := by
  have hγ_tail_le : ∑ k : Fin 8, γ k.succ ≤ 1 := by
    have : γ 0 + ∑ k : Fin 8, γ k.succ = 1 := by rw [← Fin.sum_univ_succ, hsum]
    linarith [hγ 0]
  have hsum_dir : ∑ k : Fin 8, (γ k.succ / γ 0) * |a_dir k| ≤ e_dir / γ 0 := by
    calc
      ∑ k : Fin 8, (γ k.succ / γ 0) * |a_dir k|
        ≤ ∑ k : Fin 8, (γ k.succ / γ 0) * e_dir :=
            Finset.sum_le_sum fun k _ ↦
              mul_le_mul_of_nonneg_left (ha_dir k) (div_nonneg (hγ k.succ) hγ0.le)
      _ = ((∑ k : Fin 8, γ k.succ) / γ 0) * e_dir := by rw [← Finset.sum_mul, ← Finset.sum_div]
      _ ≤ (1 / γ 0) * e_dir :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hγ_tail_le hγ0.le) he_dir
      _ = e_dir / γ 0 := by ring
  have hcent_bd : |(γ 0)⁻¹ * a_opt - ∑ k : Fin 8, (γ k.succ / γ 0) * a_dir k| ≤
      (e_opt + e_dir) / γ 0 := by
    have htri := abs_sub ((γ 0)⁻¹ * a_opt) (∑ k : Fin 8, (γ k.succ / γ 0) * a_dir k)
    have hsum_abs : |∑ k : Fin 8, (γ k.succ / γ 0) * a_dir k| ≤
        ∑ k : Fin 8, (γ k.succ / γ 0) * |a_dir k| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [abs_mul, abs_of_nonneg (div_nonneg (hγ k.succ) hγ0.le)]
    have h1 : |(γ 0)⁻¹ * a_opt| ≤ e_opt / γ 0 := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hγ0), inv_mul_eq_div]
      exact div_le_div_of_nonneg_right ha_opt hγ0.le
    calc
      |(γ 0)⁻¹ * a_opt - ∑ k : Fin 8, (γ k.succ / γ 0) * a_dir k|
        ≤ e_opt / γ 0 + e_dir / γ 0 := by linarith
      _ = (e_opt + e_dir) / γ 0 := by ring
  have htail_bd : |∑ k : Fin 8, (wenoZQWeight ε γ ubar k.succ - γ k.succ) * a_dir k| ≤
      δw * (8 * e_dir) := by
    calc
      |∑ k : Fin 8, (wenoZQWeight ε γ ubar k.succ - γ k.succ) * a_dir k|
        ≤ ∑ k : Fin 8, |(wenoZQWeight ε γ ubar k.succ - γ k.succ) * a_dir k| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : Fin 8, |wenoZQWeight ε γ ubar k.succ - γ k.succ| * |a_dir k| := by
          refine Finset.sum_congr rfl fun k _ ↦ abs_mul _ _
      _ ≤ ∑ _k : Fin 8, δw * e_dir :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul (hw k.succ) (ha_dir k) (abs_nonneg _) hδw
      _ = δw * (8 * e_dir) := by simp [Finset.sum_const]; ring
  have htri3 : |a_opt + (wenoZQWeight ε γ ubar 0 - γ 0) *
          ((γ 0)⁻¹ * a_opt - ∑ k : Fin 8, (γ k.succ / γ 0) * a_dir k) +
        ∑ k : Fin 8, (wenoZQWeight ε γ ubar k.succ - γ k.succ) * a_dir k| ≤
      |a_opt| + |wenoZQWeight ε γ ubar 0 - γ 0| *
          |(γ 0)⁻¹ * a_opt - ∑ k : Fin 8, (γ k.succ / γ 0) * a_dir k| +
        |∑ k : Fin 8, (wenoZQWeight ε γ ubar k.succ - γ k.succ) * a_dir k| := by
    have ha := abs_add_le
      (a_opt + (wenoZQWeight ε γ ubar 0 - γ 0) *
        ((γ 0)⁻¹ * a_opt - ∑ k : Fin 8, (γ k.succ / γ 0) * a_dir k))
      (∑ k : Fin 8, (wenoZQWeight ε γ ubar k.succ - γ k.succ) * a_dir k)
    have hb := abs_add_le a_opt
      ((wenoZQWeight ε γ ubar 0 - γ 0) *
        ((γ 0)⁻¹ * a_opt - ∑ k : Fin 8, (γ k.succ / γ 0) * a_dir k))
    rw [abs_mul] at hb; linarith
  have hmid : |wenoZQWeight ε γ ubar 0 - γ 0| *
      |(γ 0)⁻¹ * a_opt - ∑ k : Fin 8, (γ k.succ / γ 0) * a_dir k| ≤
      δw * ((e_opt + e_dir) / γ 0) :=
    mul_le_mul (hw 0) hcent_bd (abs_nonneg _) hδw
  have _ := hε
  linarith [show e_opt + δw * ((e_opt + e_dir) / γ 0) + δw * (8 * e_dir) =
    e_opt + δw * ((e_opt + e_dir) / γ 0 + 8 * e_dir) by ring]

/-- Remark A.1 pointwise third-order accuracy `|u_{i,j}^{WENO}(p) - u(p)| ≤ C h^3` for fixed
`ε > 0` (`arXiv:2406.01479v1`, Appendix A). -/
theorem abs_wenoZQReconPoly_sub_le {ε : ℝ} (hε : 0 < ε) {γ : Fin 9 → ℝ}
    (hγ : ∀ l, 0 ≤ γ l) (hsum : ∑ l : Fin 9, γ l = 1) (hγ0 : 0 < γ 0)
    {u : ℝ × ℝ → ℝ} (xi yj : ℝ) {dx dy M₁ M₂ M₃ : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃)
    (hu : ContDiff ℝ 3 u)
    (hder1 : |partialDeriv2D 1 0 u (xi, yj)| ≤ M₁ ∧ |partialDeriv2D 0 1 u (xi, yj)| ≤ M₁)
    (hder2 : ∀ l₁ l₂ : ℕ, l₁ + l₂ = 2 → ∀ q : ℝ × ℝ,
      |q.1 - xi| ≤ 3 / 2 * dx → |q.2 - yj| ≤ 3 / 2 * dy → |partialDeriv2D l₁ l₂ u q| ≤ M₂)
    (hder3 : ∀ l₁ l₂ : ℕ, l₁ + l₂ = 3 → ∀ q : ℝ × ℝ,
      |q.1 - xi| ≤ 3 / 2 * dx → |q.2 - yj| ≤ 3 / 2 * dy → |partialDeriv2D l₁ l₂ u q| ≤ M₃)
    {p : ℝ × ℝ} (hp : p ∈ eulerianCellCenterRect xi yj dx dy) :
    let h := dx + dy
    let Cτ₃ := 9 * M₂ * M₁ + (9 / 4) * M₃ * M₁ * h +
        39 * M₂ ^ 2 * h + 48 * M₂ * M₃ * h ^ 2 + 32 * M₃ ^ 2 * h ^ 3
    let Cω := 2 * (Cτ₃ ^ ((5 : ℝ) / 4) / ε)
    |wenoZQReconPoly xi yj dx dy ε γ (wenoZQStencilAvg xi yj dx dy u) p - u p| ≤
      3 * M₃ * h ^ 3 +
        Cω * h ^ ((15 : ℝ) / 4) * ((3 * M₃ * h ^ 3 + 4 * M₂ * h ^ 2) / γ 0 + 32 * M₂ * h ^ 2) := by
  intro h Cτ₃ Cω
  let ubar := wenoZQStencilAvg xi yj dx dy u
  have hCτ_nn : 0 ≤ Cτ₃ := by dsimp [Cτ₃]; positivity
  have hh_nn : 0 ≤ h := (add_pos hdx hdy).le
  rw [wenoZQReconPoly_sub_exact xi yj dx dy hε hγ hsum hγ0.ne' ubar (u p) p]
  refine (abs_recon_err_of_weight_err hε hγ hsum hγ0 ubar (Cω * h ^ ((15 : ℝ) / 4))
    (3 * M₃ * h ^ 3) (4 * M₂ * h ^ 2)
    (mul_nonneg (by dsimp [Cω]; positivity) (Real.rpow_nonneg hh_nn _)) (by positivity)
    (by positivity)
    (abs_wenoZQWeight_sub_gamma_le_fixedEps hε hγ hsum xi yj hdx hdy hM₁ hM₂ hM₃ hu
      hder1 hder2 hder3)
    (wenoZQOptPoly xi yj dx dy ubar p - u p)
    (abs_wenoZQOptPoly_sub_le xi yj hdx hdy hM₃ hu hder3 hp)
    (fun k ↦ wenoZQDirPoly xi yj dx dy ubar k p - u p)
    (fun k ↦ abs_wenoZQDirPoly_sub_le xi yj hdx hdy hM₂
      (hu.of_le (by norm_num)) hder2 k hp)).trans_eq ?_
  ring

/-- Remark A.1 pointwise third-order accuracy `|u_{i,j}^{WENO}(p) - u(p)| ≤ C h^3` in the
non-vanishing-gradient mesh-scaled regime (`|ω_k - γ_k| = O(h^(7/4))`, `arXiv:2406.01479v1`,
Appendix A). -/
theorem abs_wenoZQReconPoly_sub_le_scaled {ε : ℝ} (hε : 0 < ε) {γ : Fin 9 → ℝ}
    (hγ : ∀ l, 0 ≤ γ l) (hsum : ∑ l : Fin 9, γ l = 1) (hγ0 : 0 < γ 0)
    {u : ℝ × ℝ → ℝ} (xi yj : ℝ) {dx dy M₁ M₂ M₃ c_g : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃) (hc_g : 0 < c_g)
    (hu : ContDiff ℝ 3 u)
    (hgrad_lb : c_g * (dx + dy) ^ 2 ≤
      (dx * partialDeriv2D 1 0 u (xi, yj)) ^ 2 + (dy * partialDeriv2D 0 1 u (xi, yj)) ^ 2)
    (hder1 : |partialDeriv2D 1 0 u (xi, yj)| ≤ M₁ ∧ |partialDeriv2D 0 1 u (xi, yj)| ≤ M₁)
    (hder2 : ∀ l₁ l₂ : ℕ, l₁ + l₂ = 2 → ∀ q : ℝ × ℝ,
      |q.1 - xi| ≤ 3 / 2 * dx → |q.2 - yj| ≤ 3 / 2 * dy → |partialDeriv2D l₁ l₂ u q| ≤ M₂)
    (hder3 : ∀ l₁ l₂ : ℕ, l₁ + l₂ = 3 → ∀ q : ℝ × ℝ,
      |q.1 - xi| ≤ 3 / 2 * dx → |q.2 - yj| ≤ 3 / 2 * dy → |partialDeriv2D l₁ l₂ u q| ≤ M₃)
    (hsmall : (9 * M₂ * M₁ + (9 / 4) * M₃ * M₁ * (dx + dy) + 39 * M₂ ^ 2 * (dx + dy) +
        48 * M₂ * M₃ * (dx + dy) ^ 2 + 32 * M₃ ^ 2 * (dx + dy) ^ 3) * (dx + dy) ≤ c_g / 2)
    {p : ℝ × ℝ} (hp : p ∈ eulerianCellCenterRect xi yj dx dy) :
    let h := dx + dy
    let Cτ₃ := 9 * M₂ * M₁ + (9 / 4) * M₃ * M₁ * h +
        39 * M₂ ^ 2 * h + 48 * M₂ * M₃ * h ^ 2 + 32 * M₃ ^ 2 * h ^ 3
    let Cω := 2 * (Cτ₃ ^ ((5 : ℝ) / 4) / (c_g / 2))
    |wenoZQReconPoly xi yj dx dy ε γ (wenoZQStencilAvg xi yj dx dy u) p - u p| ≤
      3 * M₃ * h ^ 3 +
        Cω * h ^ ((7 : ℝ) / 4) * ((3 * M₃ * h ^ 3 + 4 * M₂ * h ^ 2) / γ 0 + 32 * M₂ * h ^ 2) := by
  intro h Cτ₃ Cω
  let ubar := wenoZQStencilAvg xi yj dx dy u
  have hCτ_nn : 0 ≤ Cτ₃ := by dsimp [Cτ₃]; positivity
  have hh_nn : 0 ≤ h := (add_pos hdx hdy).le
  rw [wenoZQReconPoly_sub_exact xi yj dx dy hε hγ hsum hγ0.ne' ubar (u p) p]
  refine (abs_recon_err_of_weight_err hε hγ hsum hγ0 ubar (Cω * h ^ ((7 : ℝ) / 4))
    (3 * M₃ * h ^ 3) (4 * M₂ * h ^ 2)
    (mul_nonneg (by dsimp [Cω]; positivity) (Real.rpow_nonneg hh_nn _)) (by positivity)
    (by positivity)
    (abs_wenoZQWeight_sub_gamma_le_scaled hε hγ hsum xi yj hdx hdy hM₁ hM₂ hM₃ hc_g hu
      hgrad_lb hder1 hder2 hder3 hsmall)
    (wenoZQOptPoly xi yj dx dy ubar p - u p)
    (abs_wenoZQOptPoly_sub_le xi yj hdx hdy hM₃ hu hder3 hp)
    (fun k ↦ wenoZQDirPoly xi yj dx dy ubar k p - u p)
    (fun k ↦ abs_wenoZQDirPoly_sub_le xi yj hdx hdy hM₂
      (hu.of_le (by norm_num)) hder2 k hp)).trans_eq ?_
  ring

private lemma reconPoly_linear_map_sub_exact (L : (Fin 6 → ℝ) →ₗ[ℝ] ℝ) {ε : ℝ} (hε : 0 < ε)
    {γ : Fin 9 → ℝ} (hγ : ∀ l, 0 ≤ γ l) (hsum : ∑ l : Fin 9, γ l = 1) (hγ0 : γ 0 ≠ 0)
    (ubar : Fin 9 → ℝ) (val : ℝ) :
    L (wenoZQReconCoeffs ε γ ubar) - val =
      (L (wenoZQOptCoeffs ubar) - val) +
        (wenoZQWeight ε γ ubar 0 - γ 0) *
          ((γ 0)⁻¹ * (L (wenoZQOptCoeffs ubar) - val) -
            ∑ k : Fin 8, (γ k.succ / γ 0) * (L (wenoZQDirCoeffs ubar k) - val)) +
        ∑ k : Fin 8, (wenoZQWeight ε γ ubar k.succ - γ k.succ) *
          (L (wenoZQDirCoeffs ubar k) - val) := by
  have hlin : L (wenoZQReconCoeffs ε γ ubar) =
      ∑ k : Fin 9, wenoZQWeight ε γ ubar k *
        L (cwenoStencils γ (wenoZQOptCoeffs ubar) (wenoZQDirCoeffs ubar) k) := by
    rw [wenoZQReconCoeffs_def, cwenoRecon_def, wenoZBlend_def, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, smul_eq_mul, ← wenoZQWeight_def]
  have hcent : L (cwenoStencils γ (wenoZQOptCoeffs ubar) (wenoZQDirCoeffs ubar) 0) =
      (γ 0)⁻¹ * L (wenoZQOptCoeffs ubar) -
        ∑ k : Fin 8, (γ k.succ / γ 0) * L (wenoZQDirCoeffs ubar k) := by
    rw [cwenoStencils_zero, cwenoCentral_def, map_smul, map_sub, map_sum, smul_eq_mul, mul_sub]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, smul_eq_mul]; ring
  have hsum_w := sum_wenoZQWeight_eq_one hε hγ (by linarith) ubar
  have htail_g : (γ 0)⁻¹ - ∑ k : Fin 8, γ k.succ / γ 0 = 1 := by
    have hsplit : γ 0 + ∑ k : Fin 8, γ k.succ = 1 := by rw [← Fin.sum_univ_succ, hsum]
    rw [← Finset.sum_div]; field_simp [hγ0]; linarith
  have hs1 : ∑ k : Fin 8, (γ k.succ / γ 0) * (L (wenoZQDirCoeffs ubar k) - val) =
      ∑ k : Fin 8, (γ k.succ / γ 0) * L (wenoZQDirCoeffs ubar k) -
        (∑ k : Fin 8, γ k.succ / γ 0) * val := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hopt_comb : γ 0 * ((γ 0)⁻¹ * L (wenoZQOptCoeffs ubar) -
        ∑ k : Fin 8, (γ k.succ / γ 0) * L (wenoZQDirCoeffs ubar k)) +
      ∑ k : Fin 8, γ k.succ * L (wenoZQDirCoeffs ubar k) = L (wenoZQOptCoeffs ubar) := by
    rw [mul_sub, mul_inv_cancel_left₀ hγ0, Finset.mul_sum]
    have hs : ∑ k : Fin 8, γ 0 * (γ k.succ / γ 0 * L (wenoZQDirCoeffs ubar k)) =
        ∑ k : Fin 8, γ k.succ * L (wenoZQDirCoeffs ubar k) :=
      Finset.sum_congr rfl fun k _ ↦ by field_simp [hγ0]
    rw [hs]; ring
  rw [hlin, Fin.sum_univ_succ]; simp_rw [cwenoStencils_succ]; rw [hs1]
  have hsum_w' : wenoZQWeight ε γ ubar 0 + ∑ k : Fin 8, wenoZQWeight ε γ ubar k.succ = 1 := by
    rw [← Fin.sum_univ_succ, hsum_w]
  have hsum_g' : γ 0 + ∑ k : Fin 8, γ k.succ = 1 := by rw [← Fin.sum_univ_succ, hsum]
  have hsub_u : ∑ k : Fin 8, (wenoZQWeight ε γ ubar k.succ - γ k.succ) *
        (L (wenoZQDirCoeffs ubar k) - val) =
      ∑ k : Fin 8, wenoZQWeight ε γ ubar k.succ * L (wenoZQDirCoeffs ubar k) -
        ∑ k : Fin 8, γ k.succ * L (wenoZQDirCoeffs ubar k) -
        ((∑ k : Fin 8, wenoZQWeight ε γ ubar k.succ) - ∑ k : Fin 8, γ k.succ) * val := by
    have hsplit : ∀ k : Fin 8, (wenoZQWeight ε γ ubar k.succ - γ k.succ) *
          (L (wenoZQDirCoeffs ubar k) - val) =
        (wenoZQWeight ε γ ubar k.succ * L (wenoZQDirCoeffs ubar k) -
          γ k.succ * L (wenoZQDirCoeffs ubar k)) -
        (wenoZQWeight ε γ ubar k.succ - γ k.succ) * val := fun k ↦ by ring
    simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [Finset.sum_sub_distrib]
  rw [hsub_u, hcent]
  have h_val : (wenoZQWeight ε γ ubar 0 - γ 0) * val +
      ((∑ k : Fin 8, wenoZQWeight ε γ ubar k.succ) - ∑ k : Fin 8, γ k.succ) * val = 0 := by
    have hwg : (wenoZQWeight ε γ ubar 0 + ∑ k : Fin 8, wenoZQWeight ε γ ubar k.succ) -
        (γ 0 + ∑ k : Fin 8, γ k.succ) = 0 := by linarith
    have := congrArg (· * val) hwg
    linarith [show (wenoZQWeight ε γ ubar 0 - γ 0) * val +
        ((∑ k : Fin 8, wenoZQWeight ε γ ubar k.succ) - ∑ k : Fin 8, γ k.succ) * val =
      ((wenoZQWeight ε γ ubar 0 + ∑ k : Fin 8, wenoZQWeight ε γ ubar k.succ) -
        (γ 0 + ∑ k : Fin 8, γ k.succ)) * val by ring]
  have h_opt_eq : (γ 0)⁻¹ * (L (wenoZQOptCoeffs ubar) - val) -
      (∑ k : Fin 8, (γ k.succ / γ 0) * L (wenoZQDirCoeffs ubar k) -
        (∑ k : Fin 8, γ k.succ / γ 0) * val) =
      ((γ 0)⁻¹ * L (wenoZQOptCoeffs ubar) -
        ∑ k : Fin 8, (γ k.succ / γ 0) * L (wenoZQDirCoeffs ubar k)) - val := by
    have := congrArg (· * val) htail_g
    linarith [show ((γ 0)⁻¹ - ∑ k : Fin 8, γ k.succ / γ 0) * val =
        (γ 0)⁻¹ * val - (∑ k : Fin 8, γ k.succ / γ 0) * val by ring,
      show (γ 0)⁻¹ * (L (wenoZQOptCoeffs ubar) - val) =
        (γ 0)⁻¹ * L (wenoZQOptCoeffs ubar) - (γ 0)⁻¹ * val by ring]
  rw [h_opt_eq]
  linarith [h_val, hopt_comb,
    show (wenoZQWeight ε γ ubar 0 - γ 0) *
        ((γ 0)⁻¹ * L (wenoZQOptCoeffs ubar) -
          ∑ k : Fin 8, (γ k.succ / γ 0) * L (wenoZQDirCoeffs ubar k) - val) =
      wenoZQWeight ε γ ubar 0 * ((γ 0)⁻¹ * L (wenoZQOptCoeffs ubar) -
          ∑ k : Fin 8, (γ k.succ / γ 0) * L (wenoZQDirCoeffs ubar k)) -
        γ 0 * ((γ 0)⁻¹ * L (wenoZQOptCoeffs ubar) -
          ∑ k : Fin 8, (γ k.succ / γ 0) * L (wenoZQDirCoeffs ubar k)) -
        (wenoZQWeight ε γ ubar 0 - γ 0) * val by ring]

private lemma partialDeriv2D_one_zero_reconPoly_sub_exact (xi yj : ℝ) {dx dy ε : ℝ} (hdx : dx ≠ 0)
    (hε : 0 < ε) {γ : Fin 9 → ℝ} (hγ : ∀ l, 0 ≤ γ l) (hsum : ∑ l : Fin 9, γ l = 1)
    (hγ0 : γ 0 ≠ 0) (ubar : Fin 9 → ℝ) (ux : ℝ) (p : ℝ × ℝ) :
    partialDeriv2D 1 0 (wenoZQReconPoly xi yj dx dy ε γ ubar) p - ux =
      (partialDeriv2D 1 0 (wenoZQOptPoly xi yj dx dy ubar) p - ux) +
        (wenoZQWeight ε γ ubar 0 - γ 0) *
          ((γ 0)⁻¹ * (partialDeriv2D 1 0 (wenoZQOptPoly xi yj dx dy ubar) p - ux) -
            ∑ k : Fin 8, (γ k.succ / γ 0) *
              (partialDeriv2D 1 0 (wenoZQDirPoly xi yj dx dy ubar k) p - ux)) +
        ∑ k : Fin 8, (wenoZQWeight ε γ ubar k.succ - γ k.succ) *
          (partialDeriv2D 1 0 (wenoZQDirPoly xi yj dx dy ubar k) p - ux) := by
  let L : (Fin 6 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun a ↦ (a 1 + 2 * a 3 * ((p.1 - xi) / dx) + a 4 * ((p.2 - yj) / dy)) / dx
      map_add' := fun a b ↦ by simp only [Pi.add_apply]; ring
      map_smul' := fun c a ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hL_recon : partialDeriv2D 1 0 (wenoZQReconPoly xi yj dx dy ε γ ubar) p =
      L (wenoZQReconCoeffs ε γ ubar) := by
    rw [wenoZQReconPoly_eq_polyEval, partialDeriv2D_one_zero_polyEval xi yj dy hdx]; rfl
  have hL_opt : partialDeriv2D 1 0 (wenoZQOptPoly xi yj dx dy ubar) p =
      L (wenoZQOptCoeffs ubar) := by
    rw [wenoZQOptPoly_def, partialDeriv2D_one_zero_polyEval xi yj dy hdx]; rfl
  have hL_dir : ∀ k : Fin 8, partialDeriv2D 1 0 (wenoZQDirPoly xi yj dx dy ubar k) p =
      L (wenoZQDirCoeffs ubar k) := fun k ↦ by
    rw [wenoZQDirPoly_def, partialDeriv2D_one_zero_polyEval xi yj dy hdx]; rfl
  rw [hL_recon, hL_opt]; simp_rw [hL_dir]
  exact reconPoly_linear_map_sub_exact L hε hγ hsum hγ0 ubar ux

private lemma partialDeriv2D_zero_one_reconPoly_sub_exact (xi yj : ℝ) {dx dy ε : ℝ} (hdy : dy ≠ 0)
    (hε : 0 < ε) {γ : Fin 9 → ℝ} (hγ : ∀ l, 0 ≤ γ l) (hsum : ∑ l : Fin 9, γ l = 1)
    (hγ0 : γ 0 ≠ 0) (ubar : Fin 9 → ℝ) (uy : ℝ) (p : ℝ × ℝ) :
    partialDeriv2D 0 1 (wenoZQReconPoly xi yj dx dy ε γ ubar) p - uy =
      (partialDeriv2D 0 1 (wenoZQOptPoly xi yj dx dy ubar) p - uy) +
        (wenoZQWeight ε γ ubar 0 - γ 0) *
          ((γ 0)⁻¹ * (partialDeriv2D 0 1 (wenoZQOptPoly xi yj dx dy ubar) p - uy) -
            ∑ k : Fin 8, (γ k.succ / γ 0) *
              (partialDeriv2D 0 1 (wenoZQDirPoly xi yj dx dy ubar k) p - uy)) +
        ∑ k : Fin 8, (wenoZQWeight ε γ ubar k.succ - γ k.succ) *
          (partialDeriv2D 0 1 (wenoZQDirPoly xi yj dx dy ubar k) p - uy) := by
  let L : (Fin 6 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun a ↦ (a 2 + a 4 * ((p.1 - xi) / dx) + 2 * a 5 * ((p.2 - yj) / dy)) / dy
      map_add' := fun a b ↦ by simp only [Pi.add_apply]; ring
      map_smul' := fun c a ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hL_recon : partialDeriv2D 0 1 (wenoZQReconPoly xi yj dx dy ε γ ubar) p =
      L (wenoZQReconCoeffs ε γ ubar) := by
    rw [wenoZQReconPoly_eq_polyEval, partialDeriv2D_zero_one_polyEval xi yj dx hdy]; rfl
  have hL_opt : partialDeriv2D 0 1 (wenoZQOptPoly xi yj dx dy ubar) p =
      L (wenoZQOptCoeffs ubar) := by
    rw [wenoZQOptPoly_def, partialDeriv2D_zero_one_polyEval xi yj dx hdy]; rfl
  have hL_dir : ∀ k : Fin 8, partialDeriv2D 0 1 (wenoZQDirPoly xi yj dx dy ubar k) p =
      L (wenoZQDirCoeffs ubar k) := fun k ↦ by
    rw [wenoZQDirPoly_def, partialDeriv2D_zero_one_polyEval xi yj dx hdy]; rfl
  rw [hL_recon, hL_opt]; simp_rw [hL_dir]
  exact reconPoly_linear_map_sub_exact L hε hγ hsum hγ0 ubar uy

/-- Remark A.1 second-order first-$x$-derivative accuracy
`|∂_x u_{i,j}^{WENO}(p) - ∂_x u(p)| ≤ C h^3 / dx + C' h^(15/4) * (h^2 / dx)` for fixed `ε > 0`
(`arXiv:2406.01479v1`, Appendix A). -/
theorem abs_partialDeriv2D_one_zero_reconPoly_sub_le {ε : ℝ} (hε : 0 < ε) {γ : Fin 9 → ℝ}
    (hγ : ∀ l, 0 ≤ γ l) (hsum : ∑ l : Fin 9, γ l = 1) (hγ0 : 0 < γ 0)
    {u : ℝ × ℝ → ℝ} (xi yj : ℝ) {dx dy M₁ M₂ M₃ : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃)
    (hu : ContDiff ℝ 3 u)
    (hder1 : |partialDeriv2D 1 0 u (xi, yj)| ≤ M₁ ∧ |partialDeriv2D 0 1 u (xi, yj)| ≤ M₁)
    (hder2 : ∀ l₁ l₂ : ℕ, l₁ + l₂ = 2 → ∀ q : ℝ × ℝ,
      |q.1 - xi| ≤ 3 / 2 * dx → |q.2 - yj| ≤ 3 / 2 * dy → |partialDeriv2D l₁ l₂ u q| ≤ M₂)
    (hder3 : ∀ l₁ l₂ : ℕ, l₁ + l₂ = 3 → ∀ q : ℝ × ℝ,
      |q.1 - xi| ≤ 3 / 2 * dx → |q.2 - yj| ≤ 3 / 2 * dy → |partialDeriv2D l₁ l₂ u q| ≤ M₃)
    {p : ℝ × ℝ} (hp : p ∈ eulerianCellCenterRect xi yj dx dy) :
    let h := dx + dy
    let Cτ₃ := 9 * M₂ * M₁ + (9 / 4) * M₃ * M₁ * h +
        39 * M₂ ^ 2 * h + 48 * M₂ * M₃ * h ^ 2 + 32 * M₃ ^ 2 * h ^ 3
    let Cω := 2 * (Cτ₃ ^ ((5 : ℝ) / 4) / ε)
    |partialDeriv2D 1 0 (wenoZQReconPoly xi yj dx dy ε γ (wenoZQStencilAvg xi yj dx dy u)) p -
        partialDeriv2D 1 0 u p| ≤
      3 * M₃ * h ^ 3 / dx +
        Cω * h ^ ((15 : ℝ) / 4) *
          ((3 * M₃ * h ^ 3 / dx + 3 * M₂ * h ^ 2 / dx) / γ 0 + 8 * (3 * M₂ * h ^ 2 / dx)) := by
  intro h Cτ₃ Cω
  let ubar := wenoZQStencilAvg xi yj dx dy u
  have hCτ_nn : 0 ≤ Cτ₃ := by dsimp [Cτ₃]; positivity
  have hh_nn : 0 ≤ h := (add_pos hdx hdy).le
  rw [partialDeriv2D_one_zero_reconPoly_sub_exact xi yj hdx.ne' hε hγ hsum hγ0.ne' ubar
    (partialDeriv2D 1 0 u p) p]
  exact abs_recon_err_of_weight_err hε hγ hsum hγ0 ubar (Cω * h ^ ((15 : ℝ) / 4))
    (3 * M₃ * h ^ 3 / dx) (3 * M₂ * h ^ 2 / dx)
    (mul_nonneg (by dsimp [Cω]; positivity) (Real.rpow_nonneg hh_nn _)) (by positivity)
    (by positivity)
    (abs_wenoZQWeight_sub_gamma_le_fixedEps hε hγ hsum xi yj hdx hdy hM₁ hM₂ hM₃ hu
      hder1 hder2 hder3)
    (partialDeriv2D 1 0 (wenoZQOptPoly xi yj dx dy ubar) p - partialDeriv2D 1 0 u p)
    (abs_partialDeriv2D_one_zero_optPoly_sub_le xi yj hdx hdy hM₃ hu hder3 hp)
    (fun k ↦ partialDeriv2D 1 0 (wenoZQDirPoly xi yj dx dy ubar k) p - partialDeriv2D 1 0 u p)
    (fun k ↦ abs_partialDeriv2D_one_zero_dirPoly_sub_le xi yj hdx hdy hM₂
      (hu.of_le (by norm_num)) hder2 k hp)

/-- Remark A.1 second-order first-$y$-derivative accuracy
`|∂_y u_{i,j}^{WENO}(p) - ∂_y u(p)| ≤ C h^3 / dy + C' h^(15/4) * (h^2 / dy)` for fixed `ε > 0`
(`arXiv:2406.01479v1`, Appendix A). -/
theorem abs_partialDeriv2D_zero_one_reconPoly_sub_le {ε : ℝ} (hε : 0 < ε) {γ : Fin 9 → ℝ}
    (hγ : ∀ l, 0 ≤ γ l) (hsum : ∑ l : Fin 9, γ l = 1) (hγ0 : 0 < γ 0)
    {u : ℝ × ℝ → ℝ} (xi yj : ℝ) {dx dy M₁ M₂ M₃ : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃)
    (hu : ContDiff ℝ 3 u)
    (hder1 : |partialDeriv2D 1 0 u (xi, yj)| ≤ M₁ ∧ |partialDeriv2D 0 1 u (xi, yj)| ≤ M₁)
    (hder2 : ∀ l₁ l₂ : ℕ, l₁ + l₂ = 2 → ∀ q : ℝ × ℝ,
      |q.1 - xi| ≤ 3 / 2 * dx → |q.2 - yj| ≤ 3 / 2 * dy → |partialDeriv2D l₁ l₂ u q| ≤ M₂)
    (hder3 : ∀ l₁ l₂ : ℕ, l₁ + l₂ = 3 → ∀ q : ℝ × ℝ,
      |q.1 - xi| ≤ 3 / 2 * dx → |q.2 - yj| ≤ 3 / 2 * dy → |partialDeriv2D l₁ l₂ u q| ≤ M₃)
    {p : ℝ × ℝ} (hp : p ∈ eulerianCellCenterRect xi yj dx dy) :
    let h := dx + dy
    let Cτ₃ := 9 * M₂ * M₁ + (9 / 4) * M₃ * M₁ * h +
        39 * M₂ ^ 2 * h + 48 * M₂ * M₃ * h ^ 2 + 32 * M₃ ^ 2 * h ^ 3
    let Cω := 2 * (Cτ₃ ^ ((5 : ℝ) / 4) / ε)
    |partialDeriv2D 0 1 (wenoZQReconPoly xi yj dx dy ε γ (wenoZQStencilAvg xi yj dx dy u)) p -
        partialDeriv2D 0 1 u p| ≤
      3 * M₃ * h ^ 3 / dy +
        Cω * h ^ ((15 : ℝ) / 4) *
          ((3 * M₃ * h ^ 3 / dy + 3 * M₂ * h ^ 2 / dy) / γ 0 + 8 * (3 * M₂ * h ^ 2 / dy)) := by
  intro h Cτ₃ Cω
  let ubar := wenoZQStencilAvg xi yj dx dy u
  have hCτ_nn : 0 ≤ Cτ₃ := by dsimp [Cτ₃]; positivity
  have hh_nn : 0 ≤ h := (add_pos hdx hdy).le
  rw [partialDeriv2D_zero_one_reconPoly_sub_exact xi yj hdy.ne' hε hγ hsum hγ0.ne' ubar
    (partialDeriv2D 0 1 u p) p]
  exact abs_recon_err_of_weight_err hε hγ hsum hγ0 ubar (Cω * h ^ ((15 : ℝ) / 4))
    (3 * M₃ * h ^ 3 / dy) (3 * M₂ * h ^ 2 / dy)
    (mul_nonneg (by dsimp [Cω]; positivity) (Real.rpow_nonneg hh_nn _)) (by positivity)
    (by positivity)
    (abs_wenoZQWeight_sub_gamma_le_fixedEps hε hγ hsum xi yj hdx hdy hM₁ hM₂ hM₃ hu
      hder1 hder2 hder3)
    (partialDeriv2D 0 1 (wenoZQOptPoly xi yj dx dy ubar) p - partialDeriv2D 0 1 u p)
    (abs_partialDeriv2D_zero_one_optPoly_sub_le xi yj hdx hdy hM₃ hu hder3 hp)
    (fun k ↦ partialDeriv2D 0 1 (wenoZQDirPoly xi yj dx dy ubar k) p - partialDeriv2D 0 1 u p)
    (fun k ↦ abs_partialDeriv2D_zero_one_dirPoly_sub_le xi yj hdx hdy hM₂
      (hu.of_le (by norm_num)) hder2 k hp)

end RemarkA1Accuracy

end Papers.arxiv_2406_01479
