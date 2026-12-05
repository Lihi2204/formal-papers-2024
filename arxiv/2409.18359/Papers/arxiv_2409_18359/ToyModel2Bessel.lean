module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Molinaro, Samuel Lanthaler, Bogdan
   Raonić, Tobias Rohner, Victor Armegioiu, Stephan Simonis, Dana Grund, Yannick Ramic, Zhong Yi
   Wan, Fei Sha, Siddhartha Mishra, Leonardo Zepeda-Núñez, "Generative AI for fast and accurate
   statistical computation of fluids", arXiv:2409.18359 (v1), https://arxiv.org/abs/2409.18359.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_18359.ToyModel2

/-!
# Toy Model 2: Exterior Bessel Lipschitz Bounds and Zero-Noise Limit

This module continues `Papers/arxiv_2409_18359/ToyModel2.lean` to formalize the Bessel-ratio
estimates and exterior Lipschitz regularity of the limiting optimal denoiser $D_{\mathrm{opt}}$ for
Toy Model 2 (`Arxiv2/06SL.tex`, SI §2.3.3 and §2.4.5) of
`arXiv:2409.18359v1` in Lean with standard axioms (continued in
`Papers/arxiv_2409_18359/ToyModel2CircleMass.lean` and
`Papers/arxiv_2409_18359/ToyModel2Convergence.lean`):

1. **Exterior radial Lipschitz bound (`lem_spectra_Lip`)**:
   On $A_\delta = \{\|u\| \ge \delta\}$, any radial field $\varphi(\|u\|) \frac{u}{\|u\|}$ with
   $|\varphi| \le M_\varphi$ and Lipschitz constant $L_\varphi$ on $[\delta, \infty)$ satisfies
   $\mathrm{Lip}(D|_{A_\delta}) \le L_\varphi + 2 M_\varphi / \delta$.
2. **Bessel ratio estimates and zero-noise limit (`lem_g_Lip`, `lem_spectral_Dopt_tendsto_zero`)**:
   For $g(z) = I_1(z)/I_0(z)$, we prove $0 \le g(z) \le 1$, $g(z) \le z$, the Riccati identity
   $g'(z) = 1 - g(z)/z - g(z)^2$ with $0 \le g'(z) \le \min(1, 2(1 - g(z))) \le 14/z$, the
   zero-noise projection limit $\lim_{\sigma \to 0^+} D_{\mathrm{opt}}(u; h, \sigma) = u/\|u\|$
   for $u \ne 0$, and global $(3/\sigma^2)$-Lipschitz continuity of
   $D_{\mathrm{opt}}(\cdot; h, \sigma)$.
3. **Exterior optimal-denoiser Lipschitz bound (`cor_g_Lip`)**:
   On $A_\delta$ ($\delta > 0$, $\sigma \ne 0$), $D_{\mathrm{opt}}(\cdot; h, \sigma)$ is Lipschitz
   with constant $16 \min(\delta^{-1}, \sigma^{-2})$.

## Main declarations

* `Papers.arxiv_2409_18359.toy2ExteriorDomain`: exterior domain $A_\delta = \{u \in \mathbb{R}^2
  \mid \|u\| \ge \delta\}$.
* `Papers.arxiv_2409_18359.lem_spectra_Lip`: radial vector field exterior Lipschitz bound.
* `Papers.arxiv_2409_18359.besselRatioG_nonneg`, `Papers.arxiv_2409_18359.besselRatioG_le_one`,
  `Papers.arxiv_2409_18359.hasDerivAt_besselRatioG`,
  `Papers.arxiv_2409_18359.one_sub_besselRatioG_le`,
  `Papers.arxiv_2409_18359.besselRatioG_deriv_bounds`,
  `Papers.arxiv_2409_18359.besselRatioG_le_self`,
  `Papers.arxiv_2409_18359.abs_besselRatioG_sub_le`, `Papers.arxiv_2409_18359.lem_g_Lip`:
  uniform monotonicity, Riccati derivative, decay, and Lipschitz estimates for $g_\sigma(t) =
  I_1(t/\sigma^2)/I_0(t/\sigma^2)$.
* `Papers.arxiv_2409_18359.lem_spectral_Dopt_tendsto_zero`: zero-noise radial projection limit of
  $D_{\mathrm{opt}}(u; h, \sigma)$ as $\sigma \to 0^+$.
* `Papers.arxiv_2409_18359.toy2LimitOptDenoiser_lipschitz_global`,
  `Papers.arxiv_2409_18359.cor_g_Lip`: global $(3/\sigma^2)$ and exterior
  $16\min(\delta^{-1}, \sigma^{-2})$ Lipschitz bounds for $D_{\mathrm{opt}}(\cdot; h, \sigma)$.

## Source correspondence

* SI Lemma 2.22(b): `lem_spectral_Dopt_tendsto_zero`.
* SI Lemma 2.23: `toy2ExteriorDomain`, `lem_spectra_Lip`.
* SI Lemma 2.24: `besselRatioG_nonneg`, `besselRatioG_le_one`,
  `hasDerivAt_besselRatioG`, `one_sub_besselRatioG_le`, `besselRatioG_deriv_bounds`,
  `besselRatioG_le_self`, `abs_besselRatioG_sub_le`, `lem_g_Lip`.
* SI Corollary 2.25: `toy2LimitOptDenoiser_lipschitz_global`, `cor_g_Lip`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped Real Topology ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2409_18359

/-! ### 7. SI Lemmas 2.23 & 2.24 and Corollary 2.25: Bessel & Radial Lipschitz Bounds -/

/-- Exterior domain `A_\delta = \{u \in ℝ² \mid ‖u‖ \ge \delta\}`. -/
def toy2ExteriorDomain (δ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {u | δ ≤ ‖u‖}

theorem toy2ExteriorDomain_def (δ : ℝ) :
    toy2ExteriorDomain δ = {u | δ ≤ ‖u‖} := by rfl

@[simp, grind =]
theorem mem_toy2ExteriorDomain_iff (δ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    u ∈ toy2ExteriorDomain δ ↔ δ ≤ ‖u‖ := Iff.rfl

private theorem norm_inv_norm_smul_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : E} (hu : 0 < ‖u‖) (hv : 0 < ‖v‖) :
    ‖‖u‖⁻¹ • u - ‖v‖⁻¹ • v‖ ≤ (2 / ‖u‖) * ‖u - v‖ := by
  have hsplit : ‖u‖⁻¹ • u - ‖v‖⁻¹ • v = ‖u‖⁻¹ • (u - v) + (‖u‖⁻¹ - ‖v‖⁻¹) • v := by
    rw [smul_sub, sub_smul, sub_add_sub_cancel]
  have hinv_diff : ‖(‖u‖⁻¹ - ‖v‖⁻¹) • v‖ = ‖u‖⁻¹ * |‖v‖ - ‖u‖| := by
    rw [norm_smul, Real.norm_eq_abs,
      show ‖u‖⁻¹ - ‖v‖⁻¹ = (‖v‖ - ‖u‖) / (‖u‖ * ‖v‖) by field_simp,
      abs_div, abs_of_pos (mul_pos hu hv)]
    field_simp
  calc
    ‖‖u‖⁻¹ • u - ‖v‖⁻¹ • v‖ ≤ ‖‖u‖⁻¹ • (u - v)‖ + ‖(‖u‖⁻¹ - ‖v‖⁻¹) • v‖ := by
      rw [hsplit]; exact norm_add_le _ _
    _ = ‖u‖⁻¹ * ‖u - v‖ + ‖u‖⁻¹ * |‖v‖ - ‖u‖| := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu.le), hinv_diff]
    _ ≤ ‖u‖⁻¹ * ‖u - v‖ + ‖u‖⁻¹ * ‖u - v‖ := by
      gcongr; rw [abs_sub_comm]; exact abs_norm_sub_norm_le u v
    _ = (2 / ‖u‖) * ‖u - v‖ := by ring

/-- **SI Lemma 2.23 (`lem:spectra-Lip`)**: For any radial vector field
`D(u) = \phi(‖u‖) (‖u‖⁻¹ • u)` on `A_\delta = \{u \in E \mid ‖u‖ \ge \delta\}` (`\delta > 0`),
where `|\phi(t)| \le M_\phi` and `\phi` has Lipschitz constant `L_\phi` on `[\delta, \infty)`,
`D` is Lipschitz on `A_\delta` with Lipschitz constant `L_\phi + 2 M_\phi / \delta`. -/
theorem lem_spectra_Lip {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {δ L_φ M_φ : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M_φ)
    {φ : ℝ → ℝ} (hφ_bound : ∀ t ≥ δ, |φ t| ≤ M_φ)
    (hφ_lip : ∀ t ≥ δ, ∀ s ≥ δ, |φ t - φ s| ≤ L_φ * |t - s|)
    {u v : E} (hu : δ ≤ ‖u‖) (hv : δ ≤ ‖v‖) :
    ‖φ ‖u‖ • (‖u‖⁻¹ • u) - φ ‖v‖ • (‖v‖⁻¹ • v)‖ ≤
      (L_φ + 2 * M_φ / δ) * ‖u - v‖ := by
  have hu_ge : δ ≤ ‖u‖ := hu
  have hv_ge : δ ≤ ‖v‖ := hv
  have hu_pos : 0 < ‖u‖ := hδ.trans_le hu_ge
  have hv_pos : 0 < ‖v‖ := hδ.trans_le hv_ge
  have hsplit : φ ‖u‖ • (‖u‖⁻¹ • u) - φ ‖v‖ • (‖v‖⁻¹ • v) =
      (φ ‖u‖ - φ ‖v‖) • (‖u‖⁻¹ • u) + φ ‖v‖ • (‖u‖⁻¹ • u - ‖v‖⁻¹ • v) := by
    rw [sub_smul, smul_sub, sub_add_sub_cancel]
  have hunit_u : ‖‖u‖⁻¹ • u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
  have hdir_diff : ‖‖u‖⁻¹ • u - ‖v‖⁻¹ • v‖ ≤ (2 / δ) * ‖u - v‖ :=
    (norm_inv_norm_smul_sub_le hu_pos hv_pos).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left zero_le_two hδ hu_ge) (norm_nonneg _))
  have hL_nonneg : 0 ≤ L_φ := by
    have := hφ_lip δ le_rfl (δ + 1) (by linarith)
    rw [show δ - (δ + 1) = -1 by ring, abs_neg, abs_one, mul_one] at this
    exact (abs_nonneg _).trans this
  calc
    ‖φ ‖u‖ • (‖u‖⁻¹ • u) - φ ‖v‖ • (‖v‖⁻¹ • v)‖
        ≤ ‖(φ ‖u‖ - φ ‖v‖) • (‖u‖⁻¹ • u)‖ + ‖φ ‖v‖ • (‖u‖⁻¹ • u - ‖v‖⁻¹ • v)‖ := by
          rw [hsplit]; exact norm_add_le _ _
    _ = |φ ‖u‖ - φ ‖v‖| + |φ ‖v‖| * ‖‖u‖⁻¹ • u - ‖v‖⁻¹ • v‖ := by
        rw [norm_smul, hunit_u, mul_one, Real.norm_eq_abs, norm_smul, Real.norm_eq_abs]
    _ ≤ L_φ * |‖u‖ - ‖v‖| + M_φ * ((2 / δ) * ‖u - v‖) := by
        gcongr
        · exact hφ_lip ‖u‖ hu_ge ‖v‖ hv_ge
        · exact hφ_bound ‖v‖ hv_ge
    _ ≤ L_φ * ‖u - v‖ + M_φ * ((2 / δ) * ‖u - v‖) := by
        gcongr; exact abs_norm_sub_norm_le u v
    _ = (L_φ + 2 * M_φ / δ) * ‖u - v‖ := by ring

/-- For `z ≥ 0`, `0 ≤ g(z)`. -/
theorem besselRatioG_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 ≤ besselRatioG z := by
  rcases eq_or_lt_of_le hz with rfl | hz_pos
  · simp
  · rw [besselRatioG_def]
    exact div_nonneg (Real.besselI_pos (by norm_num) hz_pos).le
      (Real.besselI_zero_left_pos z).le

/-- For `z ∈ ℝ`, `g(z) ≤ 1` (since `I_1(z) ≤ I_0(z)` by the circle integral representation). -/
theorem besselRatioG_le_one (z : ℝ) : besselRatioG z ≤ 1 := by
  rw [besselRatioG_def, div_le_one (Real.besselI_zero_left_pos z)]
  have hb0 := (Real.integral_exp_mul_cos_mul_cos z 0).symm
  simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one] at hb0
  have hb1 := (Real.integral_exp_mul_cos_mul_cos z 1).symm
  simp only [Nat.cast_one, one_mul] at hb1
  have hle : (∫ θ in -Real.pi..Real.pi, Real.exp (z * Real.cos θ) * Real.cos θ) ≤
      ∫ θ in -Real.pi..Real.pi, Real.exp (z * Real.cos θ) := by
    refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _) fun θ _ ↦
      mul_le_of_le_one_right (Real.exp_pos _).le (Real.cos_le_one θ)
  nlinarith [Real.pi_pos]

/-- Exact Riccati derivative identity `g'(z) = 1 - g(z)/z - g(z)^2` for `z ≠ 0`. -/
theorem hasDerivAt_besselRatioG {z : ℝ} (hz : z ≠ 0) :
    HasDerivAt besselRatioG (1 - besselRatioG z / z - besselRatioG z ^ 2) z := by
  have hI0 := Real.hasDerivAt_besselI 0 hz
  simp only [zero_add, zero_div, zero_mul, add_zero] at hI0
  have hI1 := Real.hasDerivAt_besselI 1 hz
  have hrec := Real.besselI_sub_besselI 1 hz
  norm_num at hI1 hrec
  have hI2 : Real.besselI 2 z = Real.besselI 0 z - 2 / z * Real.besselI 1 z := by linarith
  have hI1' : HasDerivAt (Real.besselI 1) (Real.besselI 0 z - 1 / z * Real.besselI 1 z) z := by
    convert hI1 using 1; rw [hI2]; ring
  have hI0_ne : Real.besselI 0 z ≠ 0 := (Real.besselI_zero_left_pos z).ne'
  rw [besselRatioG_def, show besselRatioG = fun x ↦ Real.besselI 1 x / Real.besselI 0 x from
    funext besselRatioG_def]
  convert hI1'.div hI0 hI0_ne using 1
  field_simp

/-- For every `z > 0`, `0 ≤ 1 - g(z) ≤ 4 / z ≤ 7 / z`. -/
theorem one_sub_besselRatioG_le {z : ℝ} (hz : 0 < z) :
    1 - besselRatioG z ≤ 7 / z := by
  have hb0 := Real.integral_exp_mul_cos_mul_cos z 0
  simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one] at hb0
  have hb1 := Real.integral_exp_mul_cos_mul_cos z 1
  simp only [Nat.cast_one, one_mul] at hb1
  have hb2 := Real.integral_exp_mul_cos_mul_cos z 2
  push_cast at hb2
  have hrec := Real.besselI_sub_besselI 1 hz.ne'
  norm_num at hrec
  have hpt : ∀ θ : ℝ,
      Real.exp (z * Real.cos θ) * (1 - Real.cos θ) ≤
        Real.exp (z * Real.cos θ) * (1 - Real.cos (2 * θ)) + 2 := fun θ ↦ by
    have hcos2 : 1 - Real.cos (2 * θ) = 2 * (1 - Real.cos θ) * (1 + Real.cos θ) := by
      rw [Real.cos_two_mul]; nlinarith [Real.cos_sq_add_sin_sq θ]
    by_cases hcos : 0 ≤ Real.cos θ
    · have h1 : 1 - Real.cos θ ≤ 1 - Real.cos (2 * θ) := by
        rw [hcos2]; nlinarith [Real.cos_le_one θ]
      linarith [mul_le_mul_of_nonneg_left h1 (Real.exp_pos (z * Real.cos θ)).le]
    · push Not at hcos
      have hexp_le : Real.exp (z * Real.cos θ) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hz.le hcos.le)
      have h2 : 0 ≤ Real.exp (z * Real.cos θ) * (1 - Real.cos (2 * θ)) :=
        mul_nonneg (Real.exp_pos _).le (by linarith [Real.cos_le_one (2 * θ)])
      nlinarith [Real.neg_one_le_cos θ, Real.exp_pos (z * Real.cos θ)]
  have hint_le := intervalIntegral.integral_mono_on (μ := volume)
    (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)
    ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _) fun θ _ ↦ hpt θ
  have hlhs : (∫ θ in -Real.pi..Real.pi, Real.exp (z * Real.cos θ) * (1 - Real.cos θ)) =
      2 * Real.pi * (Real.besselI 0 z - Real.besselI 1 z) := by
    rw [show (fun θ : ℝ ↦ Real.exp (z * Real.cos θ) * (1 - Real.cos θ)) =
        fun θ : ℝ ↦ Real.exp (z * Real.cos θ) - Real.exp (z * Real.cos θ) * Real.cos θ by
      funext θ; ring,
      intervalIntegral.integral_sub
        ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _), hb0, hb1]
    ring
  have hrhs : (∫ θ in -Real.pi..Real.pi,
      (Real.exp (z * Real.cos θ) * (1 - Real.cos (2 * θ)) + 2)) =
      2 * Real.pi * ((2 / z) * Real.besselI 1 z + 2) := by
    rw [show (fun θ : ℝ ↦ Real.exp (z * Real.cos θ) * (1 - Real.cos (2 * θ)) + 2) =
        fun θ : ℝ ↦ (Real.exp (z * Real.cos θ) -
          Real.exp (z * Real.cos θ) * Real.cos (2 * θ)) + 2 by funext θ; ring,
      intervalIntegral.integral_add
        ((by fun_prop : Continuous fun θ : ℝ ↦
          Real.exp (z * Real.cos θ) -
            Real.exp (z * Real.cos θ) * Real.cos (2 * θ)).intervalIntegrable _ _)
        (intervalIntegrable_const : IntervalIntegrable _ volume _ _),
      intervalIntegral.integral_sub
        ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      hb0, hb2, intervalIntegral.integral_const, smul_eq_mul,
      show 2 * Real.pi * Real.besselI 0 z - 2 * Real.pi * Real.besselI 2 z +
          (Real.pi - -Real.pi) * 2 =
        2 * Real.pi * ((Real.besselI 0 z - Real.besselI 2 z) + 2) by ring, hrec]
  rw [hlhs, hrhs] at hint_le
  have hI0_pos := Real.besselI_zero_left_pos z
  have hI0_ge_z : z ≤ Real.besselI 0 z := by
    have hle := sum_le_hasSum ({0, 1} : Finset ℕ) (fun j _ ↦ by positivity)
      (Real.hasSum_besselI_natCast 0 z)
    rw [Finset.sum_pair zero_ne_one] at hle
    norm_num at hle
    nlinarith [sq_nonneg (z / 2 - 1)]
  have hI1_le_I0 : Real.besselI 1 z ≤ Real.besselI 0 z := by
    have := besselRatioG_le_one z; rwa [besselRatioG_def, div_le_one hI0_pos] at this
  rw [besselRatioG_def,
    show 1 - Real.besselI 1 z / Real.besselI 0 z =
      (Real.besselI 0 z - Real.besselI 1 z) / Real.besselI 0 z by field_simp,
    div_le_iff₀ hI0_pos]
  calc
    Real.besselI 0 z - Real.besselI 1 z ≤ (2 / z) * Real.besselI 1 z + 2 := by
      nlinarith [Real.pi_pos]
    _ ≤ (2 / z) * Real.besselI 0 z + (2 / z) * Real.besselI 0 z := by
      gcongr; rw [div_mul_eq_mul_div, le_div_iff₀ hz]; linarith
    _ ≤ (7 / z) * Real.besselI 0 z := by
      rw [show (2 / z) * Real.besselI 0 z + (2 / z) * Real.besselI 0 z =
        (4 / z) * Real.besselI 0 z by ring]
      gcongr; norm_num

/-- **SI Lemma 2.24 (`lem:g-Lip`, derivative bounds)**: For every `z > 0`, the derivative
`g'(z) = 1 - g(z)/z - g(z)^2` satisfies:
`0 ≤ g'(z) ≤ 1`, `g'(z) ≤ 2 (1 - g(z))`, and `g'(z) ≤ 14 / z`. -/
theorem besselRatioG_deriv_bounds {z : ℝ} (hz : 0 < z) :
    0 ≤ 1 - besselRatioG z / z - besselRatioG z ^ 2 ∧
      1 - besselRatioG z / z - besselRatioG z ^ 2 ≤ 1 ∧
      1 - besselRatioG z / z - besselRatioG z ^ 2 ≤ 2 * (1 - besselRatioG z) ∧
      1 - besselRatioG z / z - besselRatioG z ^ 2 ≤ 14 / z := by
  have hg_nonneg := besselRatioG_nonneg hz.le
  have hvar_nonneg : 0 ≤ 1 - besselRatioG z / z - besselRatioG z ^ 2 := by
    have hb0 := Real.integral_exp_mul_cos_mul_cos z 0
    simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one] at hb0
    have hb1 := Real.integral_exp_mul_cos_mul_cos z 1
    simp only [Nat.cast_one, one_mul] at hb1
    have hb2 := Real.integral_exp_mul_cos_mul_cos z 2
    push_cast at hb2
    have hrec := Real.besselI_sub_besselI 1 hz.ne'
    norm_num at hrec
    let f₀ : ℝ → ℝ := fun θ ↦ Real.exp (z * Real.cos θ)
    let f₁ : ℝ → ℝ := fun θ ↦ Real.exp (z * Real.cos θ) * Real.cos θ
    let f₂ : ℝ → ℝ := fun θ ↦ Real.exp (z * Real.cos θ) * Real.cos (2 * θ)
    have hf₀ : IntervalIntegrable f₀ volume (-Real.pi) Real.pi :=
      (by fun_prop : Continuous f₀).intervalIntegrable _ _
    have hf₁ : IntervalIntegrable f₁ volume (-Real.pi) Real.pi :=
      (by fun_prop : Continuous f₁).intervalIntegrable _ _
    have hf₂ : IntervalIntegrable f₂ volume (-Real.pi) Real.pi :=
      (by fun_prop : Continuous f₂).intervalIntegrable _ _
    have hsq_int : (∫ θ in -Real.pi..Real.pi,
        Real.exp (z * Real.cos θ) * (Real.cos θ - besselRatioG z) ^ 2) =
        2 * Real.pi * Real.besselI 0 z * (1 - besselRatioG z / z - besselRatioG z ^ 2) := by
      have hexpand : (fun θ : ℝ ↦ Real.exp (z * Real.cos θ) * (Real.cos θ - besselRatioG z) ^ 2) =
          fun θ : ℝ ↦ ((2 : ℝ)⁻¹ * f₀ θ + (2 : ℝ)⁻¹ * f₂ θ) -
            (2 * besselRatioG z * f₁ θ - besselRatioG z ^ 2 * f₀ θ) := by
        funext θ; dsimp only [f₀, f₁, f₂]; rw [Real.cos_two_mul θ]; ring
      rw [hexpand, intervalIntegral.integral_sub
        ((hf₀.const_mul _).add (hf₂.const_mul _))
        ((hf₁.const_mul _).sub (hf₀.const_mul _)),
        intervalIntegral.integral_add (hf₀.const_mul _) (hf₂.const_mul _),
        intervalIntegral.integral_sub (hf₁.const_mul _) (hf₀.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      dsimp only [f₀, f₁, f₂]
      rw [hb0, hb1, hb2,
        show Real.besselI 2 z = Real.besselI 0 z - 2 / z * Real.besselI 1 z by linarith,
        besselRatioG_def]
      have hI0_ne : Real.besselI 0 z ≠ 0 := (Real.besselI_zero_left_pos z).ne'
      field_simp; ring
    have hint_nonneg : 0 ≤ ∫ θ in -Real.pi..Real.pi,
        Real.exp (z * Real.cos θ) * (Real.cos θ - besselRatioG z) ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun θ _ ↦
        mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
    rw [hsq_int] at hint_nonneg
    exact nonneg_of_mul_nonneg_right hint_nonneg
      (mul_pos (by positivity) (Real.besselI_zero_left_pos z))
  have hdiv_nonneg : 0 ≤ besselRatioG z / z := div_nonneg hg_nonneg hz.le
  have hle_two : 1 - besselRatioG z / z - besselRatioG z ^ 2 ≤ 2 * (1 - besselRatioG z) := by
    nlinarith [sq_nonneg (1 - besselRatioG z)]
  refine ⟨hvar_nonneg, by nlinarith [sq_nonneg (besselRatioG z)], hle_two, ?_⟩
  calc
    1 - besselRatioG z / z - besselRatioG z ^ 2 ≤ 2 * (1 - besselRatioG z) := hle_two
    _ ≤ 2 * (7 / z) := mul_le_mul_of_nonneg_left (one_sub_besselRatioG_le hz) zero_le_two
    _ = 14 / z := by ring

/-- For all `z ≥ 0`, `g(z) ≤ z`. -/
theorem besselRatioG_le_self {z : ℝ} (hz : 0 ≤ z) : besselRatioG z ≤ z := by
  rcases eq_or_lt_of_le hz with rfl | hz_pos
  · simp
  · have hle : besselRatioG z / z ≤ 1 := by
      nlinarith [(besselRatioG_deriv_bounds hz_pos).1, sq_nonneg (besselRatioG z)]
    rwa [div_le_one hz_pos] at hle

/-- Global `1`-Lipschitz property of `besselRatioG` on `[0, ∞)`. -/
theorem abs_besselRatioG_sub_le {z₁ z₂ : ℝ} (hz₁ : 0 ≤ z₁) (hz₂ : 0 ≤ z₂) :
    |besselRatioG z₁ - besselRatioG z₂| ≤ |z₁ - z₂| := by
  rcases eq_or_lt_of_le hz₁ with rfl | hz₁_pos
  · simp only [besselRatioG_zero, zero_sub, abs_neg,
      abs_of_nonneg (besselRatioG_nonneg hz₂), abs_of_nonneg hz₂]
    exact besselRatioG_le_self hz₂
  · rcases eq_or_lt_of_le hz₂ with rfl | hz₂_pos
    · simp only [besselRatioG_zero, sub_zero,
        abs_of_nonneg (besselRatioG_nonneg hz₁), abs_of_nonneg hz₁]
      exact besselRatioG_le_self hz₁
    · set a : ℝ := min z₁ z₂
      have ha_pos : 0 < a := lt_min hz₁_pos hz₂_pos
      have hderiv : ∀ x ∈ Set.Ici a,
          HasDerivWithinAt besselRatioG (1 - besselRatioG x / x - besselRatioG x ^ 2)
            (Set.Ici a) x := fun x hx ↦
        (hasDerivAt_besselRatioG (ha_pos.trans_le hx).ne').hasDerivWithinAt
      have hbound : ∀ x ∈ Set.Ici a,
          ‖1 - besselRatioG x / x - besselRatioG x ^ 2‖ ≤ (1 : ℝ) := fun x hx ↦ by
        have hb := besselRatioG_deriv_bounds (ha_pos.trans_le hx)
        rw [Real.norm_eq_abs, abs_of_nonneg hb.1]; exact hb.2.1
      simpa [Real.norm_eq_abs, one_mul] using
        (convex_Ici a).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
          (min_le_right z₁ z₂) (min_le_left z₁ z₂)

/-- **SI Lemma 2.24 (`lem:g-Lip`)**: On `[\delta, \infty)` (`\delta > 0`), the rescaled Bessel
ratio `g_\sigma(t) = g(t / \sigma^2)` (`\sigma ≠ 0`) is Lipschitz with constant
`\min(1 / \sigma^2, 14 / \delta) ≤ 14 / \delta`. -/
theorem lem_g_Lip {δ σ : ℝ} (hδ : 0 < δ) (hσ : σ ≠ 0) {t s : ℝ} (ht : δ ≤ t) (hs : δ ≤ s) :
    |besselRatioGSigma σ t - besselRatioGSigma σ s| ≤
      min (1 / σ ^ 2) (14 / δ) * |t - s| := by
  have hσ2_pos : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have ht_pos : 0 < t / σ ^ 2 := div_pos (hδ.trans_le ht) hσ2_pos
  have hs_pos : 0 < s / σ ^ 2 := div_pos (hδ.trans_le hs) hσ2_pos
  have hdef : besselRatioGSigma σ t - besselRatioGSigma σ s =
      besselRatioG (t / σ ^ 2) - besselRatioG (s / σ ^ 2) := by
    simp [besselRatioGSigma_def, besselRatioG_def]
  have hle_min : |besselRatioGSigma σ t - besselRatioGSigma σ s| ≤ (1 / σ ^ 2) * |t - s| ∧
      |besselRatioGSigma σ t - besselRatioGSigma σ s| ≤ (14 / δ) * |t - s| := by
    constructor
    · rw [hdef]
      refine (abs_besselRatioG_sub_le ht_pos.le hs_pos.le).trans_eq ?_
      rw [← sub_div, abs_div, abs_of_pos hσ2_pos, one_div, inv_mul_eq_div]
    · set a : ℝ := δ / σ ^ 2
      have ha_pos : 0 < a := div_pos hδ hσ2_pos
      have hderiv : ∀ x ∈ Set.Ici a,
          HasDerivWithinAt besselRatioG (1 - besselRatioG x / x - besselRatioG x ^ 2)
            (Set.Ici a) x := fun x hx ↦
        (hasDerivAt_besselRatioG (ha_pos.trans_le hx).ne').hasDerivWithinAt
      have hbound : ∀ x ∈ Set.Ici a,
          ‖1 - besselRatioG x / x - besselRatioG x ^ 2‖ ≤ 14 / a := fun x hx ↦ by
        have hb := besselRatioG_deriv_bounds (ha_pos.trans_le hx)
        rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
        exact hb.2.2.2.trans (div_le_div_of_nonneg_left (by norm_num) ha_pos hx)
      have hmvt := (convex_Ici a).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
        (div_le_div_of_nonneg_right hs hσ2_pos.le)
        (div_le_div_of_nonneg_right ht hσ2_pos.le)
      simp only [Real.norm_eq_abs] at hmvt
      rw [hdef]
      refine hmvt.trans_eq ?_
      dsimp only [a]; rw [← sub_div, abs_div, abs_of_pos hσ2_pos]; field_simp
  rcases min_cases (1 / σ ^ 2) (14 / δ) with ⟨hmin, _⟩ | ⟨hmin, _⟩ <;> rw [hmin]
  · exact hle_min.1
  · exact hle_min.2

/-- **SI Lemma 2.22(b) (`lem:spectral-Dopt`, zero-noise limit)**: For every `u ≠ 0` and `h ∈ ℝ`,
`\lim_{\sigma \to 0^+} D_{\mathrm{opt}}(u; h, \sigma) = \frac{u}{‖u‖}`. -/
theorem lem_spectral_Dopt_tendsto_zero {u : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0) (h : ℝ) :
    Tendsto (fun σ : ℝ ↦ toy2LimitOptDenoiser u h σ) (𝓝[>] 0) (𝓝 (‖u‖⁻¹ • u)) := by
  have hr_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hsub : Tendsto (fun σ : ℝ ↦ 1 - besselRatioGSigma σ ‖u‖) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero' (g := fun σ : ℝ ↦ 7 * σ ^ 2 / ‖u‖)
      (eventually_nhdsWithin_of_forall fun σ (_ : 0 < σ) ↦ by
        rw [besselRatioGSigma_def, ← besselRatioG_def]
        exact sub_nonneg.mpr (besselRatioG_le_one _))
      (eventually_nhdsWithin_of_forall fun σ (hσ : 0 < σ) ↦ ?_) ?_
    · rw [besselRatioGSigma_def, ← besselRatioG_def]
      exact (one_sub_besselRatioG_le (div_pos hr_pos (sq_pos_of_pos hσ))).trans_eq (by field_simp)
    · simpa using ((by fun_prop : Continuous fun σ : ℝ ↦ 7 * σ ^ 2 / ‖u‖).tendsto 0).mono_left
        nhdsWithin_le_nhds
  have hg_tendsto : Tendsto (fun σ : ℝ ↦ besselRatioGSigma σ ‖u‖) (𝓝[>] 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hsub
  have hsmul := hg_tendsto.smul (tendsto_const_nhds (x := ‖u‖⁻¹ • u))
  rw [one_smul] at hsmul
  exact hsmul.congr' (eventually_nhdsWithin_of_forall fun σ (hσ : 0 < σ) ↦
    (lem_spectral_Dopt u h hσ.ne').symm)

/-- Global `(3 / \sigma^2)`-Lipschitz continuity of `D_{\mathrm{opt}}(\cdot; h, \sigma)` on all of
`ℝ²` for fixed `\sigma ≠ 0`. -/
theorem toy2LimitOptDenoiser_lipschitz_global (h : ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (u v : EuclideanSpace ℝ (Fin 2)) :
    ‖toy2LimitOptDenoiser u h σ - toy2LimitOptDenoiser v h σ‖ ≤
      (3 / σ ^ 2) * ‖u - v‖ := by
  have hσ2_pos : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  rw [lem_spectral_Dopt u h hσ, lem_spectral_Dopt v h hσ]
  have hbound : ∀ a b : EuclideanSpace ℝ (Fin 2), ‖b‖ ≤ ‖a‖ →
      ‖besselRatioGSigma σ ‖a‖ • (‖a‖⁻¹ • a) - besselRatioGSigma σ ‖b‖ • (‖b‖⁻¹ • b)‖ ≤
        (3 / σ ^ 2) * ‖a - b‖ := by
    intro a b hab
    by_cases ha : a = 0
    · have hb : b = 0 := norm_le_zero_iff.mp (hab.trans (by simp [ha]))
      simp [ha, hb]
    · have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
      have hga_nonneg : 0 ≤ besselRatioGSigma σ ‖a‖ := by
        rw [besselRatioGSigma_def, ← besselRatioG_def]
        exact besselRatioG_nonneg (div_nonneg ha_pos.le hσ2_pos.le)
      have hga_le : besselRatioGSigma σ ‖a‖ ≤ ‖a‖ / σ ^ 2 := by
        rw [besselRatioGSigma_def, ← besselRatioG_def]
        exact besselRatioG_le_self (div_nonneg ha_pos.le hσ2_pos.le)
      by_cases hb : b = 0
      · subst hb
        simp only [norm_zero, besselRatioGSigma_zero, inv_zero, zero_smul, sub_zero]
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hga_nonneg,
          Real.norm_of_nonneg (inv_nonneg.mpr ha_pos.le), inv_mul_cancel₀ ha_pos.ne', mul_one]
        exact hga_le.trans (by rw [div_eq_inv_mul, div_eq_inv_mul]; nlinarith [inv_pos.mpr hσ2_pos])
      · have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
        have hsplit : besselRatioGSigma σ ‖a‖ • (‖a‖⁻¹ • a) -
            besselRatioGSigma σ ‖b‖ • (‖b‖⁻¹ • b) =
            (besselRatioGSigma σ ‖a‖ - besselRatioGSigma σ ‖b‖) • (‖b‖⁻¹ • b) +
              besselRatioGSigma σ ‖a‖ • (‖a‖⁻¹ • a - ‖b‖⁻¹ • b) := by
          rw [sub_smul, smul_sub, add_comm, sub_add_sub_cancel]
        have hunit_b : ‖‖b‖⁻¹ • b‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hb_pos.le),
            inv_mul_cancel₀ hb_pos.ne']
        have hdir := norm_inv_norm_smul_sub_le ha_pos hb_pos
        have hlip1 : |besselRatioGSigma σ ‖a‖ - besselRatioGSigma σ ‖b‖| ≤
            (1 / σ ^ 2) * ‖a - b‖ := by
          rw [show besselRatioGSigma σ ‖a‖ - besselRatioGSigma σ ‖b‖ =
            besselRatioG (‖a‖ / σ ^ 2) - besselRatioG (‖b‖ / σ ^ 2) by
              simp [besselRatioGSigma_def, besselRatioG_def]]
          refine (abs_besselRatioG_sub_le (div_nonneg ha_pos.le hσ2_pos.le)
            (div_nonneg hb_pos.le hσ2_pos.le)).trans ?_
          rw [← sub_div, abs_div, abs_of_pos hσ2_pos, one_div, inv_mul_eq_div]
          exact div_le_div_of_nonneg_right (abs_norm_sub_norm_le a b) hσ2_pos.le
        calc
          ‖besselRatioGSigma σ ‖a‖ • (‖a‖⁻¹ • a) - besselRatioGSigma σ ‖b‖ • (‖b‖⁻¹ • b)‖
              ≤ ‖(besselRatioGSigma σ ‖a‖ - besselRatioGSigma σ ‖b‖) • (‖b‖⁻¹ • b)‖ +
                ‖besselRatioGSigma σ ‖a‖ • (‖a‖⁻¹ • a - ‖b‖⁻¹ • b)‖ := by
                rw [hsplit]; exact norm_add_le _ _
          _ = |besselRatioGSigma σ ‖a‖ - besselRatioGSigma σ ‖b‖| +
                besselRatioGSigma σ ‖a‖ * ‖‖a‖⁻¹ • a - ‖b‖⁻¹ • b‖ := by
              rw [norm_smul, hunit_b, mul_one, Real.norm_eq_abs, norm_smul,
                Real.norm_of_nonneg hga_nonneg]
          _ ≤ (1 / σ ^ 2) * ‖a - b‖ + (‖a‖ / σ ^ 2) * ((2 / ‖a‖) * ‖a - b‖) := by gcongr
          _ = (3 / σ ^ 2) * ‖a - b‖ := by
              have ha_ne : ‖a‖ ≠ 0 := ha_pos.ne'; field_simp; ring
  rcases le_total ‖v‖ ‖u‖ with hvu | huv
  · exact hbound u v hvu
  · rw [norm_sub_rev, norm_sub_rev u v]; exact hbound v u huv

/-- **SI Corollary 2.25 (`cor:g-Lip`)**: Combining Lemma 2.23 (`lem_spectra_Lip`), Lemma 2.24
(`lem_g_Lip`), and the global bound `toy2LimitOptDenoiser_lipschitz_global`, on
`A_\delta = \{‖u‖ \ge \delta\}` (`\delta > 0`, `\sigma ≠ 0`), `D_{\mathrm{opt}}(\cdot; h, \sigma)`
is Lipschitz with constant `16 \min(1 / \delta, 1 / \sigma^2)`. -/
theorem cor_g_Lip {δ σ : ℝ} (hδ : 0 < δ) (hσ : σ ≠ 0) (h : ℝ)
    {u v : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ toy2ExteriorDomain δ)
    (hv : v ∈ toy2ExteriorDomain δ) :
    ‖toy2LimitOptDenoiser u h σ - toy2LimitOptDenoiser v h σ‖ ≤
      (16 * min (1 / δ) (1 / σ ^ 2)) * ‖u - v‖ := by
  have hσ2_pos : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hdelta_bound : ‖toy2LimitOptDenoiser u h σ - toy2LimitOptDenoiser v h σ‖ ≤
      (16 / δ) * ‖u - v‖ := by
    rw [lem_spectral_Dopt u h hσ, lem_spectral_Dopt v h hσ]
    refine (lem_spectra_Lip (L_φ := 14 / δ) (M_φ := 1) hδ zero_le_one
      (fun t ht ↦ by
        rw [besselRatioGSigma_def, ← besselRatioG_def,
          abs_of_nonneg (besselRatioG_nonneg (div_nonneg (hδ.le.trans ht) hσ2_pos.le))]
        exact besselRatioG_le_one _)
      (fun t ht s hs ↦ (lem_g_Lip hδ hσ ht hs).trans
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)))
      hu hv).trans_eq (by ring)
  have hsigma_bound : ‖toy2LimitOptDenoiser u h σ - toy2LimitOptDenoiser v h σ‖ ≤
      (16 / σ ^ 2) * ‖u - v‖ :=
    (toy2LimitOptDenoiser_lipschitz_global h hσ u v).trans (by gcongr; norm_num)
  rcases min_cases (1 / δ) (1 / σ ^ 2) with ⟨hmin, _⟩ | ⟨hmin, _⟩ <;>
    rw [hmin, mul_one_div]
  · exact hdelta_bound
  · exact hsigma_bound

end Papers.arxiv_2409_18359
