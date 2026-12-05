module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Foivos Alimisis, Bart Vandereycken, "A
   geodesic convexity-like structure for the polar decomposition of a square matrix",
   arXiv:2412.13990, https://arxiv.org/abs/2412.13990. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_13990.CanonicalForm
public import Papers.arxiv_2412_13990.OrthogonalDistanceFormula
public import Papers.arxiv_2412_13990.OrthogonalGeometry
public import Papers.arxiv_2412_13990.OrthogonalLogarithm

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Nonnegative Curvature Comparison and Geodesic Law of Cosines on $\mathbb{O}(n)$

This module formalizes Proposition 2 of Section 3 of Alimisis
and Vandereycken (`arXiv:2412.13990`):
* $\mathrm{dist}^2(X, Y) \le \mathrm{dist}^2(Z, X) + \mathrm{dist}^2(Z, Y)
  - 2 \langle \log_Z(X), \log_Z(Y) \rangle$,
* $\mathrm{dist}(X, Y) \le \|\log_Z(X) - \log_Z(Y)\|_F$.

## Main declarations

* `Papers.arxiv_2412_13990.orthDist_exp_le_norm_sub`: geodesic distance between $\exp(A)$ and
  $\exp(B)$ for skew-symmetric $A, B$ is at most $\|A - B\|_F$.
* `Papers.arxiv_2412_13990.orthDist_le_norm_orthLog_sub` and
  `Papers.arxiv_2412_13990.orthDist_sq_le_law_of_cosines`: Proposition 2.

## Source correspondence

* `main.tex` Section 3: Proposition (`\label{prop:law_of_cosines}`,
  lines 248–266).

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2412_13990

/-! ### Nonnegative Curvature Comparison and Law of Cosines (`prop:law_of_cosines`) -/

section LawOfCosines

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma norm_sub_pow_le_mul_of_orth {u v : Matrix n n ℝ}
    (hu : u ∈ Matrix.orthogonalGroup n ℝ) (hv : v ∈ Matrix.orthogonalGroup n ℝ) :
    ∀ N : ℕ, ‖u ^ N - v ^ N‖ ≤ (N : ℝ) * ‖u - v‖
  | 0 => by simp
  | N + 1 => by
    let uG : Matrix.orthogonalGroup n ℝ := ⟨u, hu⟩
    let vG : Matrix.orthogonalGroup n ℝ := ⟨v, hv⟩
    have hdecomp : u ^ (N + 1) - v ^ (N + 1) =
        (u ^ N - v ^ N) * v + u ^ N * (u - v) := by
      rw [pow_succ, pow_succ]
      noncomm_ring
    have h1 : ‖(u ^ N - v ^ N) * v‖ = ‖u ^ N - v ^ N‖ :=
      frobenius_norm_mul_right_orth vG (u ^ N - v ^ N)
    have h2 : ‖u ^ N * (u - v)‖ = ‖u - v‖ :=
      frobenius_norm_mul_left_orth (uG ^ N) (u - v)
    calc
      ‖u ^ (N + 1) - v ^ (N + 1)‖
        ≤ ‖(u ^ N - v ^ N) * v‖ + ‖u ^ N * (u - v)‖ := by rw [hdecomp]; exact norm_add_le _ _
      _ = ‖u ^ N - v ^ N‖ + ‖u - v‖ := by rw [h1, h2]
      _ ≤ (N : ℝ) * ‖u - v‖ + ‖u - v‖ := by gcongr; exact norm_sub_pow_le_mul_of_orth hu hv N
      _ = ((N + 1 : ℕ) : ℝ) * ‖u - v‖ := by push_cast; ring

private lemma norm_exp_sub_exp_le_of_skew {W₁ W₂ : Matrix n n ℝ}
    (hW₁ : W₁ᵀ = -W₁) (hW₂ : W₂ᵀ = -W₂) :
    ‖NormedSpace.exp W₁ - NormedSpace.exp W₂‖ ≤ ‖W₁ - W₂‖ := by
  have hlim_sub : ∀ W : Matrix n n ℝ,
      Filter.Tendsto
        (fun N : ℕ ↦ ((N : ℝ) • (NormedSpace.exp (((N : ℝ)⁻¹) • W) - 1)))
        Filter.atTop (nhds W) := by
    intro W
    have hd0 : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • W))
        (NormedSpace.exp ((0 : ℝ) • W) * W) (0 : ℝ) :=
      hasDerivAt_exp_smul_const W (0 : ℝ)
    simp only [zero_smul, NormedSpace.exp_zero, one_mul] at hd0
    have hslope := hd0.tendsto_slope_zero
    have hinv_nhds : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) Filter.atTop (nhdsWithin 0 {0}ᶜ) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop, ?_⟩
      filter_upwards [Filter.eventually_gt_atTop 0] with N hN
      exact inv_ne_zero (Nat.cast_ne_zero.mpr hN.ne')
    have hcomp := hslope.comp hinv_nhds
    refine hcomp.congr fun N ↦ ?_
    simp [Function.comp_apply, inv_inv]
  have hlim_norm : Filter.Tendsto
      (fun N : ℕ ↦ (N : ℝ) * ‖NormedSpace.exp (((N : ℝ)⁻¹) • W₁) -
        NormedSpace.exp (((N : ℝ)⁻¹) • W₂)‖)
      Filter.atTop (nhds ‖W₁ - W₂‖) := by
    have hdiff := (hlim_sub W₁).sub (hlim_sub W₂)
    have heq : (fun N : ℕ ↦
        (N : ℝ) * ‖NormedSpace.exp (((N : ℝ)⁻¹) • W₁) - NormedSpace.exp (((N : ℝ)⁻¹) • W₂)‖) =
        fun N : ℕ ↦ ‖((N : ℝ) • (NormedSpace.exp (((N : ℝ)⁻¹) • W₁) - 1)) -
          ((N : ℝ) • (NormedSpace.exp (((N : ℝ)⁻¹) • W₂) - 1))‖ := by
      funext N
      rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_natCast]
    rw [heq]
    exact hdiff.norm
  have hbound : ∀ᶠ N : ℕ in Filter.atTop,
      ‖NormedSpace.exp W₁ - NormedSpace.exp W₂‖ ≤
        (N : ℝ) * ‖NormedSpace.exp (((N : ℝ)⁻¹) • W₁) - NormedSpace.exp (((N : ℝ)⁻¹) • W₂)‖ := by
    filter_upwards [Filter.eventually_gt_atTop 0] with N hN
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hpow1 : NormedSpace.exp W₁ = (NormedSpace.exp (((N : ℝ)⁻¹) • W₁)) ^ N := by
      rw [← Matrix.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hN_ne,
        one_smul]
    have hpow2 : NormedSpace.exp W₂ = (NormedSpace.exp (((N : ℝ)⁻¹) • W₂)) ^ N := by
      rw [← Matrix.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hN_ne,
        one_smul]
    have horth1 : NormedSpace.exp (((N : ℝ)⁻¹) • W₁) ∈ Matrix.orthogonalGroup n ℝ :=
      exp_mem_orthogonalGroup_of_transpose_eq_neg (by rw [Matrix.transpose_smul, hW₁, smul_neg])
    have horth2 : NormedSpace.exp (((N : ℝ)⁻¹) • W₂) ∈ Matrix.orthogonalGroup n ℝ :=
      exp_mem_orthogonalGroup_of_transpose_eq_neg (by rw [Matrix.transpose_smul, hW₂, smul_neg])
    rw [hpow1, hpow2]
    exact norm_sub_pow_le_mul_of_orth horth1 horth2 N
  exact ge_of_tendsto hlim_norm hbound

/-- Geodesic distance between `exp A` and `exp B` for skew-symmetric `A, B` is at most
`‖A - B‖_F`, reflecting the nonnegative sectional curvature of $\mathbb{O}(n)$. -/
theorem orthDist_exp_le_norm_sub {A B : Matrix n n ℝ}
    (hA : Aᵀ = -A) (hB : Bᵀ = -B) :
    orthDist
      ⟨NormedSpace.exp A, exp_mem_orthogonalGroup_of_transpose_eq_neg hA⟩
      ⟨NormedSpace.exp B, exp_mem_orthogonalGroup_of_transpose_eq_neg hB⟩ ≤
      ‖A - B‖ := by
  let M : ℝ → Matrix n n ℝ := fun s ↦ (1 - s) • A + s • B
  have hM_skew : ∀ s : ℝ, (M s)ᵀ = -(M s) := fun s ↦ by
    simp only [M, Matrix.transpose_add, Matrix.transpose_smul, hA, hB, smul_neg, neg_add]
  let γ : ℝ → Matrix n n ℝ := fun s ↦ NormedSpace.exp (M s)
  have hγ_orth : ∀ s : ℝ, γ s ∈ Matrix.orthogonalGroup n ℝ := fun s ↦
    exp_mem_orthogonalGroup_of_transpose_eq_neg (hM_skew s)
  have hM_diff : ContDiff ℝ 1 M :=
    ((contDiff_const.sub contDiff_id).smul contDiff_const).add (contDiff_id.smul contDiff_const)
  have hγ_diff : ContDiff ℝ 1 γ := by
    rw [contDiff_iff_contDiffAt]
    intro s
    change ContDiffAt ℝ 1 (NormedSpace.exp ∘ M) s
    exact (NormedSpace.exp_analytic (𝕂 := ℝ) (M s)).contDiffAt.comp s hM_diff.contDiffAt
  have hγ_smooth : IsOrthSmoothCurve γ := ⟨hγ_orth, hγ_diff⟩
  have hγ_lip : ∀ s h : ℝ, ‖γ (s + h) - γ s‖ ≤ |h| * ‖B - A‖ := by
    intro s h
    have hM_sub : M (s + h) - M s = h • (B - A) := by
      dsimp only [M]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    calc
      ‖γ (s + h) - γ s‖ ≤ ‖M (s + h) - M s‖ :=
        norm_exp_sub_exp_le_of_skew (hM_skew (s + h)) (hM_skew s)
      _ = ‖h • (B - A)‖ := by rw [hM_sub]
      _ = |h| * ‖B - A‖ := by rw [norm_smul, Real.norm_eq_abs]
  have hγ_deriv_le : ∀ s : ℝ, ‖deriv γ s‖ ≤ ‖B - A‖ := by
    intro s
    have hd : HasDerivAt γ (deriv γ s) s :=
      ((hγ_diff.differentiable one_ne_zero).differentiableAt).hasDerivAt
    have hslope := hd.tendsto_slope_zero
    have hev : ∀ᶠ h : ℝ in nhdsWithin 0 {(0 : ℝ)}ᶜ,
        ‖h⁻¹ • (γ (s + h) - γ s)‖ ≤ ‖B - A‖ := by
      refine eventually_nhdsWithin_of_forall fun h hh ↦ ?_
      have hh0 : h ≠ 0 := hh
      rw [norm_smul, Real.norm_eq_abs, abs_inv]
      calc
        |h|⁻¹ * ‖γ (s + h) - γ s‖ ≤ |h|⁻¹ * (|h| * ‖B - A‖) := by
          gcongr
          exact hγ_lip s h
        _ = ‖B - A‖ := inv_mul_cancel_left₀ (abs_ne_zero.mpr hh0) _
    exact le_of_tendsto hslope.norm hev
  have h0 : γ 0 = NormedSpace.exp A := by simp [γ, M]
  have h1 : γ 1 = NormedSpace.exp B := by simp [γ, M]
  have hlen : orthCurveLength γ ≤ ‖A - B‖ := by
    rw [show orthCurveLength γ = ∫ s in (0 : ℝ)..1, ‖deriv γ s‖ from rfl]
    have hintL : IntervalIntegrable (fun s ↦ ‖deriv γ s‖) MeasureTheory.volume 0 1 :=
      ((contDiff_one_iff_deriv.mp hγ_diff).2.norm).intervalIntegrable 0 1
    have hintR : IntervalIntegrable (fun _ : ℝ ↦ ‖B - A‖) MeasureTheory.volume 0 1 :=
      continuous_const.intervalIntegrable 0 1
    calc
      ∫ s in (0 : ℝ)..1, ‖deriv γ s‖
        ≤ ∫ _s in (0 : ℝ)..1, ‖B - A‖ :=
          intervalIntegral.integral_mono_on zero_le_one hintL hintR fun s _ ↦ hγ_deriv_le s
      _ = ‖B - A‖ := by simp
      _ = ‖A - B‖ := norm_sub_rev B A
  exact (orthDist_le_orthCurveLength hγ_smooth h0 h1).trans hlen

/-- Second inequality of Proposition 2: for `X, Y, Z ∈ O(n)`
connected to `Z` by unique geodesics, `orthDist X Y ≤ ‖orthLog Z X - orthLog Z Y‖_F`. -/
theorem orthDist_le_norm_orthLog_sub (X Y Z : Matrix.orthogonalGroup n ℝ)
    (D_X : OrthBlockData n) (P_X : Matrix.orthogonalGroup n ℝ)
    (hdecompX : ((Z⁻¹ * X : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) =
      (P_X : Matrix n n ℝ) * D_X.blockDiag * (P_X : Matrix n n ℝ)ᵀ)
    (hpiX : D_X.n_pi = 0)
    (D_Y : OrthBlockData n) (P_Y : Matrix.orthogonalGroup n ℝ)
    (hdecompY : ((Z⁻¹ * Y : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) =
      (P_Y : Matrix n n ℝ) * D_Y.blockDiag * (P_Y : Matrix n n ℝ)ᵀ)
    (hpiY : D_Y.n_pi = 0) :
    orthDist X Y ≤ ‖orthLog Z X - orthLog Z Y‖ := by
  obtain ⟨hTX, _, hexpX⟩ := orthExp_orthLog Z X D_X P_X hdecompX hpiX
  obtain ⟨hTY, _, hexpY⟩ := orthExp_orthLog Z Y D_Y P_Y hdecompY hpiY
  let A : Matrix n n ℝ := (Z : Matrix n n ℝ)ᵀ * orthLog Z X
  let B : Matrix n n ℝ := (Z : Matrix n n ℝ)ᵀ * orthLog Z Y
  have hA_skew : Aᵀ = -A := hTX
  have hB_skew : Bᵀ = -B := hTY
  let expA : Matrix.orthogonalGroup n ℝ :=
    ⟨NormedSpace.exp A, exp_mem_orthogonalGroup_of_transpose_eq_neg hA_skew⟩
  let expB : Matrix.orthogonalGroup n ℝ :=
    ⟨NormedSpace.exp B, exp_mem_orthogonalGroup_of_transpose_eq_neg hB_skew⟩
  have hX_eq : X = Z * expA := by
    apply Subtype.ext
    exact (congrArg Subtype.val hexpX.symm).trans (coe_orthExp_of_isOrthTangent hTX)
  have hY_eq : Y = Z * expB := by
    apply Subtype.ext
    exact (congrArg Subtype.val hexpY.symm).trans (coe_orthExp_of_isOrthTangent hTY)
  have hnorm_eq : ‖A - B‖ = ‖orthLog Z X - orthLog Z Y‖ := by
    have hZA : (Z : Matrix n n ℝ) * A = orthLog Z X := by
      dsimp only [A]
      rw [← Matrix.mul_assoc, orth_mul_transpose_self Z, Matrix.one_mul]
    have hZB : (Z : Matrix n n ℝ) * B = orthLog Z Y := by
      dsimp only [B]
      rw [← Matrix.mul_assoc, orth_mul_transpose_self Z, Matrix.one_mul]
    calc
      ‖A - B‖ = ‖(Z : Matrix n n ℝ) * (A - B)‖ :=
        (frobenius_norm_mul_left_orth Z (A - B)).symm
      _ = ‖(Z : Matrix n n ℝ) * A - (Z : Matrix n n ℝ) * B‖ := by rw [Matrix.mul_sub]
      _ = ‖orthLog Z X - orthLog Z Y‖ := by rw [hZA, hZB]
  calc
    orthDist X Y = orthDist (Z * expA) (Z * expB) := by rw [hX_eq, hY_eq]
    _ = orthDist expA expB := orthDist_mul_left Z expA expB
    _ ≤ ‖A - B‖ := orthDist_exp_le_norm_sub hA_skew hB_skew
    _ = ‖orthLog Z X - orthLog Z Y‖ := hnorm_eq

/-- First inequality of Proposition 2 (`\label{prop:law_of_cosines}`, Law of Cosines on
$\mathbb{O}(n)$): for `X, Y, Z ∈ O(n)` connected to `Z` by unique geodesics,
`orthDist X Y ^ 2 ≤ orthDist Z X ^ 2 + orthDist Z Y ^ 2 - 2 * ⟪orthLog Z X, orthLog Z Y⟫`. -/
theorem orthDist_sq_le_law_of_cosines (X Y Z : Matrix.orthogonalGroup n ℝ)
    (D_X : OrthBlockData n) (P_X : Matrix.orthogonalGroup n ℝ)
    (hdecompX : ((Z⁻¹ * X : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) =
      (P_X : Matrix n n ℝ) * D_X.blockDiag * (P_X : Matrix n n ℝ)ᵀ)
    (hpiX : D_X.n_pi = 0)
    (D_Y : OrthBlockData n) (P_Y : Matrix.orthogonalGroup n ℝ)
    (hdecompY : ((Z⁻¹ * Y : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) =
      (P_Y : Matrix n n ℝ) * D_Y.blockDiag * (P_Y : Matrix n n ℝ)ᵀ)
    (hpiY : D_Y.n_pi = 0) :
    orthDist X Y ^ 2 ≤
      orthDist Z X ^ 2 + orthDist Z Y ^ 2 - 2 * Inner.inner ℝ (orthLog Z X) (orthLog Z Y) := by
  have h1 : orthDist X Y ^ 2 ≤ ‖orthLog Z X - orthLog Z Y‖ ^ 2 :=
    pow_le_pow_left₀ (orthDist_nonneg X Y)
      (orthDist_le_norm_orthLog_sub X Y Z D_X P_X hdecompX hpiX D_Y P_Y hdecompY hpiY) 2
  rw [@norm_sub_sq_real (Matrix n n ℝ), ← orthDist_eq_norm_orthLog Z X D_X P_X hdecompX hpiX,
    ← orthDist_eq_norm_orthLog Z Y D_Y P_Y hdecompY hpiY] at h1
  linarith

end LawOfCosines

end Papers.arxiv_2412_13990
