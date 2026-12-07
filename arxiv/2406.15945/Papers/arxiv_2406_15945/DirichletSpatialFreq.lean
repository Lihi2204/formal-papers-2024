module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yumeng Zhang, Xiaodan Shao, Hongyu Li,
   Bruno Clerckx, Rui Zhang, "Full-Space Wireless Sensing Enabled by Multi-Sector Intelligent
   Surfaces", arXiv:2406.15945 (v2), https://arxiv.org/abs/2406.15945. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2406_15945.AsymptoticGammaBeta

/-!
# Cross-Sector Dirichlet Kernel Sum and Sharp Spatial-Frequency Bounds

This module evaluates the exact cross-sector steering inner-product magnitude into its Dirichlet
kernel form, proves the $O(1 / M)$ normalized pattern-weighted cross-sector correlation bound, and
establishes both the regime-specific $3 \le L \le 4$ lower bound
$|\beta_2| \ge \cos(\pi / L) \sin(\pi / L)$ and the sharp universal lower bound
$|\beta_2| \ge \sin^2(\pi / L) > 0$ valid for all $L \ge 3$ alongside a concrete $L = 6$
counterexample to the unquantified $\cos(\pi / L) \sin(\pi / L)$ claim.

## Main declarations

* `Papers.arxiv_2406_15945.star_rxSteeringSector_mul_eq_exp_pow`,
  `norm_sum_star_rxSteeringSector_mul_eq`, `norm_sum_star_patternWeightedRxSector_div_le`:
  Geometric-progression factorization, exact Dirichlet kernel magnitude, and normalized $O(1 / M)$
  cross-sector receive correlation bound.
* `Papers.arxiv_2406_15945.abs_crossSectorBeta2_ge_sin_sq`,
  `abs_crossSectorBeta2_lt_one`, `abs_crossSectorBeta2_ge_cos_mul_sin_of_le_four`,
  `abs_crossSectorBeta2_lt_cos_mul_sin_L6_counterexample`:
  Sharp universal and regime-specific lower/upper bounds on $|\beta_2|$ across co-illuminated
  sectors.

## Source correspondence

* Appendix A.2:
  cross-sector Dirichlet kernel sum and spatial-frequency separation $|\beta_2|$.

## Formalization Notes

* In Appendix A.2 `\label{eq_APPEN_beta2_d}` (arXiv:2406.15945v2, line 708), the cross-sector
  spatial-frequency bound is stated as $|\beta_2| \ge \cos(\pi / L) \sin(\pi / L)$ from the single
  ordering $\phi_{l_2} < \phi_{l_1} \le \theta$. That inequality holds for $3 \le L \le 4$
  (`abs_crossSectorBeta2_ge_cos_mul_sin_of_le_four`), whereas for $L \ge 5$ two illuminated
  adjacent sectors can straddle $\theta$: at $L = 6$, $l_1 = 1$, $l_2 = 2$, $\theta = 13\pi / 12$,
  both sectors lie strictly in the illuminated half-space ($\cos(\theta - \phi_l) > 0$) while
  $|\beta_2| = \cos(\pi / 4)\sin(\pi / 6) < \cos(\pi / 6)\sin(\pi / 6)$
  (`abs_crossSectorBeta2_lt_cos_mul_sin_L6_counterexample`). The sharp universal bound valid for
  all $L \ge 3$ and all distinct illuminated sectors is $|\beta_2| \ge \sin^2(\pi / L) > 0$
  (`abs_crossSectorBeta2_ge_sin_sq`), which preserves the $O(1 / M)$ Dirichlet decay and all
  large-$M$ asymptotic limits.
-/

@[expose] public section

namespace Papers.arxiv_2406_15945

open scoped Matrix ComplexConjugate

/-! ### Private Trigonometric and Geometric-Sum Helpers -/

private theorem mul_geom_sum (z : ℂ) (n : ℕ) :
    (z - 1) * ∑ k ∈ Finset.range n, z ^ k = z ^ n - 1 := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring

private theorem exp_ofReal_mul_I_eq (x : ℝ) :
    Complex.exp ((x : ℂ) * Complex.I) = (Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I := by
  rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

private theorem norm_exp_I_mul_real (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]; simp

private theorem norm_exp_neg_two_I_sub_one (α : ℝ) :
    ‖Complex.exp (-Complex.I * ((2 * α : ℝ) : ℂ)) - 1‖ = 2 * |Real.sin α| := by
  have h_fact :
      Complex.exp (-Complex.I * ((2 * α : ℝ) : ℂ)) - 1 =
        Complex.exp (Complex.I * ((-α : ℝ) : ℂ)) * (-2 * Complex.I * (Real.sin α : ℂ)) := by
    have h1 : -Complex.I * ((2 * α : ℝ) : ℂ) =
        ((-α : ℝ) : ℂ) * Complex.I + ((-α : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have h2 : (1 : ℂ) =
        Complex.exp (((-α : ℝ) : ℂ) * Complex.I) * Complex.exp ((α : ℂ) * Complex.I) := by
      rw [← Complex.exp_add, show ((-α : ℝ) : ℂ) * Complex.I + (α : ℂ) * Complex.I = 0 by
        push_cast; ring, Complex.exp_zero]
    rw [h1, Complex.exp_add, h2, ← mul_sub, mul_comm Complex.I ((-α : ℝ) : ℂ)]
    congr 1; rw [exp_ofReal_mul_I_eq, exp_ofReal_mul_I_eq, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [h_fact, norm_mul, norm_exp_I_mul_real, one_mul, norm_mul, norm_mul, norm_neg,
    Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

private theorem abs_sin_pi_mul_pos {x : ℝ} (hx_pos : 0 < |x|) (hx_lt : |x| < 1) :
    0 < |Real.sin (Real.pi * x)| := by
  have hs : 0 < Real.sin (Real.pi * |x|) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx_pos) (by nlinarith [Real.pi_pos])
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx] at hs; exact abs_pos.mpr hs.ne'
  · rw [show Real.pi * x = -(Real.pi * |x|) by rw [abs_of_neg hx]; ring,
      Real.sin_neg, abs_neg]; exact abs_pos.mpr hs.ne'

/-! ### Exact Cross-Sector Dirichlet Kernel Sum and Sharp $|\beta_2|$ Bounds -/

/-- Geometric-progression factorization of the elementwise cross-sector steering product
$\overline{[\mathbf{a}_{l_1}(\theta)]_m} [\mathbf{a}_{l_2}(\theta)]_m$ in powers of
$\exp(-j 2\pi \beta_2)$. -/
theorem star_rxSteeringSector_mul_eq_exp_pow (L M l₁ l₂ : ℕ) (θ : ℝ) (m : Fin M) :
    star (rxSteeringSector L M l₁ θ m) * rxSteeringSector L M l₂ θ m =
      Complex.exp (Complex.I *
        ((-(Real.pi * (M : ℝ) * crossSectorBeta1 L l₁ l₂ θ) +
          Real.pi * ((M : ℝ) - 1) * crossSectorBeta2 L l₁ l₂ θ : ℝ) : ℂ)) *
        (Complex.exp (-Complex.I * ((2 * (Real.pi * crossSectorBeta2 L l₁ l₂ θ) : ℝ) : ℂ))) ^
          (m : ℕ) := by
  rw [star_rxSteeringSector_mul_rxSteeringSector_eq, localElemY_def, ← Complex.exp_add,
    ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- Exact Dirichlet-kernel evaluation of the cross-sector receive steering inner-product magnitude:
for $0 < |\beta_2| < 1$,
$\left\|\sum_{m=0}^{M-1} \overline{[\mathbf{a}_{l_1}(\theta)]_m}
[\mathbf{a}_{l_2}(\theta)]_m\right\| =
\left|\frac{\sin(M \pi \beta_2)}{\sin(\pi \beta_2)}\right|$. -/
theorem norm_sum_star_rxSteeringSector_mul_eq (L M l₁ l₂ : ℕ) (θ : ℝ)
    (hβ_pos : 0 < |crossSectorBeta2 L l₁ l₂ θ|)
    (hβ_lt : |crossSectorBeta2 L l₁ l₂ θ| < 1) :
    ‖∑ m : Fin M, star (rxSteeringSector L M l₁ θ m) * rxSteeringSector L M l₂ θ m‖ =
      |Real.sin ((M : ℝ) * Real.pi * crossSectorBeta2 L l₁ l₂ θ) /
        Real.sin (Real.pi * crossSectorBeta2 L l₁ l₂ θ)| := by
  set β₂ : ℝ := crossSectorBeta2 L l₁ l₂ θ
  set ω : ℂ := Complex.exp (-Complex.I * ((2 * (Real.pi * β₂) : ℝ) : ℂ))
  simp_rw [star_rxSteeringSector_mul_eq_exp_pow, ← Finset.mul_sum]
  rw [norm_mul, norm_exp_I_mul_real, one_mul, Fin.sum_univ_eq_sum_range (fun k ↦ ω ^ k) M]
  have h_sin_ne : |Real.sin (Real.pi * β₂)| ≠ 0 := (abs_sin_pi_mul_pos hβ_pos hβ_lt).ne'
  have h_geom := congrArg norm (mul_geom_sum ω M)
  rw [norm_mul] at h_geom
  have h_ωM : ω ^ M = Complex.exp (-Complex.I * ((2 * ((M : ℝ) * Real.pi * β₂) : ℝ) : ℂ)) := by
    dsimp [ω]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [norm_exp_neg_two_I_sub_one, h_ωM, norm_exp_neg_two_I_sub_one] at h_geom
  rw [abs_div]
  have h_div : ‖∑ k ∈ Finset.range M, ω ^ k‖ =
      2 * |Real.sin ((M : ℝ) * Real.pi * β₂)| / (2 * |Real.sin (Real.pi * β₂)|) :=
    (eq_div_iff (mul_ne_zero (by norm_num) h_sin_ne)).mpr (by linarith)
  rw [h_div]; field_simp [h_sin_ne]

/-- Normalized cross-sector pattern-weighted receive steering correlation decay bound: when
$F_{\mathrm{S}}(\theta, l_1) \ge F_{\mathrm{S}}(\theta, l_2) \ge 0$ with
$F_{\mathrm{S}}(\theta, l_1) > 0$, $M > 0$, and $0 < |\beta_2| < 1$,
$\frac{\|\mathbf{a}^{\mathrm{p}}_{l_1}(\theta)^H \mathbf{a}^{\mathrm{p}}_{l_2}(\theta)\|}
{\|\mathbf{a}^{\mathrm{p}}_{l_1}(\theta)\|^2} \le \frac{1}{M \sin(\pi |\beta_2|)}$. -/
theorem norm_sum_star_patternWeightedRxSector_div_le (L M l₁ l₂ : ℕ) (hM : 0 < M)
    (F_S : ℝ → ℕ → ℝ) (θ : ℝ) (hF₁_pos : 0 < F_S θ l₁) (hF₂_nn : 0 ≤ F_S θ l₂)
    (hF_le : F_S θ l₂ ≤ F_S θ l₁)
    (hβ_pos : 0 < |crossSectorBeta2 L l₁ l₂ θ|)
    (hβ_lt : |crossSectorBeta2 L l₁ l₂ θ| < 1) :
    ‖∑ m : Fin M,
        star (patternWeightedRxSector L M l₁ F_S θ m) *
          patternWeightedRxSector L M l₂ F_S θ m‖ /
      (∑ m : Fin M, ‖patternWeightedRxSector L M l₁ F_S θ m‖ ^ 2) ≤
      1 / ((M : ℝ) * Real.sin (Real.pi * |crossSectorBeta2 L l₁ l₂ θ|)) := by
  set β₂ : ℝ := crossSectorBeta2 L l₁ l₂ θ
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have h_pull :
      (∑ m : Fin M, star (patternWeightedRxSector L M l₁ F_S θ m) *
          patternWeightedRxSector L M l₂ F_S θ m) =
      ((F_S θ l₁ * F_S θ l₂ : ℝ) : ℂ) *
        ∑ m : Fin M, star (rxSteeringSector L M l₁ θ m) * rxSteeringSector L M l₂ θ m := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [patternWeightedRxSector_def, patternWeightedRxSector_def, star_mul]
    simp only [Complex.star_def, Complex.conj_ofReal]; push_cast; ring
  rw [h_pull, norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hF₁_pos.le hF₂_nn),
    norm_sum_star_rxSteeringSector_mul_eq L M l₁ l₂ θ hβ_pos hβ_lt]
  simp only [norm_patternWeightedRxSector_sq, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  refine le_trans ?_ (abs_sin_mul_div_mul_sin_le M hM β₂ hβ_pos hβ_lt)
  set D : ℝ := |Real.sin ((M : ℝ) * Real.pi * β₂) / Real.sin (Real.pi * β₂)|
  have h_lhs : (F_S θ l₁ * F_S θ l₂) * D / ((M : ℝ) * (F_S θ l₁) ^ 2) =
      (F_S θ l₂ / F_S θ l₁) * (D / (M : ℝ)) := by field_simp [hF₁_pos.ne', hM_pos.ne']
  have h_rhs : |Real.sin ((M : ℝ) * Real.pi * β₂) / ((M : ℝ) * Real.sin (Real.pi * β₂))| =
      D / (M : ℝ) := by
    dsimp [D]; rw [abs_div, abs_div, abs_mul, abs_of_pos hM_pos]; field_simp [hM_pos.ne']
  rw [h_lhs, h_rhs]
  exact mul_le_of_le_one_left (div_nonneg (abs_nonneg _) hM_pos.le) ((div_le_one hF₁_pos).mpr hF_le)

private theorem exists_arcsin_decomp_of_cos_nonneg {L : ℕ} (hL : 3 ≤ L) {l₁ l₂ : ℕ}
    (hl₁ : l₁ ∈ Finset.Icc 1 L) (hl₂ : l₂ ∈ Finset.Icc 1 L) (hne : l₁ ≠ l₂) (θ : ℝ)
    (hcos₁ : 0 ≤ Real.cos (θ - sectorAngle L l₁))
    (hcos₂ : 0 ≤ Real.cos (θ - sectorAngle L l₂)) :
    ∃ (u v : ℝ) (m : ℤ),
      m ≠ 0 ∧ 0 ≤ u ∧ 0 ≤ v ∧ u + v ≤ Real.pi / 2 ∧
      u = (Real.pi / (L : ℝ)) * |(m : ℝ)| ∧
      |crossSectorBeta2 L l₁ l₂ θ| = Real.cos v * Real.sin u := by
  set α₁ : ℝ := θ - sectorAngle L l₁; set α₂ : ℝ := θ - sectorAngle L l₂
  set x₁ : ℝ := Real.arcsin (Real.sin α₁); set x₂ : ℝ := Real.arcsin (Real.sin α₂)
  have hx_shift : ∀ (α : ℝ), 0 ≤ Real.cos α →
      ∃ k : ℤ, Real.arcsin (Real.sin α) = α + 2 * Real.pi * (k : ℝ) := by
    intro α hcos
    have hsin : Real.sin (Real.arcsin (Real.sin α)) = Real.sin α :=
      Real.sin_arcsin (Real.neg_one_le_sin α) (Real.sin_le_one α)
    have hcos_x : Real.cos (Real.arcsin (Real.sin α)) = Real.cos α := by
      rw [Real.cos_arcsin, show 1 - Real.sin α ^ 2 = Real.cos α ^ 2 by
        linarith [Real.sin_sq_add_cos_sq α], Real.sqrt_sq hcos]
    have hcd : Real.cos (Real.arcsin (Real.sin α) - α) = 1 := by
      rw [Real.cos_sub, hcos_x, hsin]; linarith [Real.sin_sq_add_cos_sq α]
    have hs0 : Real.sin ((Real.arcsin (Real.sin α) - α) / 2) ^ 2 = 0 := by
      have h2 : Real.cos (2 * ((Real.arcsin (Real.sin α) - α) / 2)) = 1 := by
        convert hcd using 2; ring
      nlinarith [Real.cos_two_mul ((Real.arcsin (Real.sin α) - α) / 2),
        Real.sin_sq_add_cos_sq ((Real.arcsin (Real.sin α) - α) / 2), h2]
    rcases Real.sin_eq_zero_iff.mp (sq_eq_zero_iff.mp hs0) with ⟨k, hk⟩
    exact ⟨k, by linarith⟩
  rcases hx_shift α₁ hcos₁ with ⟨k₁, hk₁⟩; rcases hx_shift α₂ hcos₂ with ⟨k₂, hk₂⟩
  set m : ℤ := (l₂ : ℤ) - (l₁ : ℤ) + (L : ℤ) * (k₁ - k₂)
  have hm_ne : m ≠ 0 := by
    rcases Finset.mem_Icc.mp hl₁ with ⟨_, _⟩; rcases Finset.mem_Icc.mp hl₂ with ⟨_, _⟩
    intro hz
    have h_eq : (l₂ : ℤ) - (l₁ : ℤ) = -(L : ℤ) * (k₁ - k₂) := by dsimp [m] at hz; linarith
    rcases lt_trichotomy (k₁ - k₂) 0 with h | h | h
    · nlinarith
    · rw [h, mul_zero] at h_eq; exact hne (by omega)
    · nlinarith
  have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
  have hx_diff : x₁ - x₂ = (2 * Real.pi / (L : ℝ)) * (m : ℝ) := by
    change Real.arcsin (Real.sin α₁) - Real.arcsin (Real.sin α₂) = _
    rw [hk₁, hk₂]; dsimp [α₁, α₂, m]; rw [sectorAngle_def, sectorAngle_def]
    push_cast; field_simp [hL_pos.ne']; ring
  set u : ℝ := |x₁ - x₂| / 2; set v : ℝ := |x₁ + x₂| / 2
  have hx₁_lo := Real.neg_pi_div_two_le_arcsin (Real.sin α₁)
  have hx₁_hi := Real.arcsin_le_pi_div_two (Real.sin α₁)
  have hx₂_lo := Real.neg_pi_div_two_le_arcsin (Real.sin α₂)
  have hx₂_hi := Real.arcsin_le_pi_div_two (Real.sin α₂)
  have huv_le : u + v ≤ Real.pi / 2 := by
    dsimp [u, v]
    rcases le_total 0 (x₁ - x₂) with h1 | h1 <;> rcases le_total 0 (x₁ + x₂) with h2 | h2
    · rw [abs_of_nonneg h1, abs_of_nonneg h2]; linarith
    · rw [abs_of_nonneg h1, abs_of_nonpos h2]; linarith
    · rw [abs_of_nonpos h1, abs_of_nonneg h2]; linarith
    · rw [abs_of_nonpos h1, abs_of_nonpos h2]; linarith
  have hu_nn : 0 ≤ u := div_nonneg (abs_nonneg _) (by norm_num)
  have hv_nn : 0 ≤ v := div_nonneg (abs_nonneg _) (by norm_num)
  have hu_eq : u = (Real.pi / (L : ℝ)) * |(m : ℝ)| := by
    dsimp [u]; rw [hx_diff, abs_mul, abs_of_pos (div_pos (by positivity) hL_pos)]; ring
  have hβ_eq : |crossSectorBeta2 L l₁ l₂ θ| = Real.cos v * Real.sin u := by
    have h_prod :
        crossSectorBeta2 L l₁ l₂ θ = Real.cos ((x₁ + x₂) / 2) * Real.sin ((x₁ - x₂) / 2) := by
      have hs₁ := Real.sin_arcsin (Real.neg_one_le_sin α₁) (Real.sin_le_one α₁)
      have hs₂ := Real.sin_arcsin (Real.neg_one_le_sin α₂) (Real.sin_le_one α₂)
      have h1 : Real.sin x₁ = Real.sin ((x₁ + x₂) / 2 + (x₁ - x₂) / 2) := by congr 1; ring
      have h2 : Real.sin x₂ = Real.sin ((x₁ + x₂) / 2 - (x₁ - x₂) / 2) := by congr 1; ring
      rw [crossSectorBeta2_def, ← hs₁, ← hs₂, h1, h2, Real.sin_add, Real.sin_sub]; ring
    rw [h_prod, abs_mul]
    have h_cos_v : |Real.cos ((x₁ + x₂) / 2)| = Real.cos v := by
      rw [← Real.cos_abs ((x₁ + x₂) / 2), show |(x₁ + x₂) / 2| = v by
        dsimp [v]; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]]
      exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩)
    have h_sin_u : |Real.sin ((x₁ - x₂) / 2)| = Real.sin u := by
      have hu_s : 0 ≤ Real.sin u :=
        Real.sin_nonneg_of_nonneg_of_le_pi hu_nn (by linarith [Real.pi_pos])
      rcases le_or_gt 0 (x₁ - x₂) with hd | hd
      · rw [show (x₁ - x₂) / 2 = u by dsimp [u]; rw [abs_of_nonneg hd], abs_of_nonneg hu_s]
      · rw [show (x₁ - x₂) / 2 = -u by dsimp [u]; rw [abs_of_neg hd]; ring,
          Real.sin_neg, abs_neg, abs_of_nonneg hu_s]
    rw [h_cos_v, h_sin_u]
  exact ⟨u, v, m, hm_ne, hu_nn, hv_nn, huv_le, hu_eq, hβ_eq⟩

/-- Universal sharp cross-sector spatial-frequency lower bound valid for all $L \ge 3$ and any pair
of distinct sectors $l_1 \neq l_2$ in $\{1, \dots, L\}$ lying in the illuminated half-space
($\cos(\theta - \phi_{l_i}) \ge 0$): $\sin^2(\pi / L) \le |\beta_2|$. -/
theorem abs_crossSectorBeta2_ge_sin_sq (L : ℕ) (hL : 3 ≤ L) (l₁ l₂ : ℕ)
    (hl₁ : l₁ ∈ Finset.Icc 1 L) (hl₂ : l₂ ∈ Finset.Icc 1 L) (hne : l₁ ≠ l₂) (θ : ℝ)
    (hcos₁ : 0 ≤ Real.cos (θ - sectorAngle L l₁))
    (hcos₂ : 0 ≤ Real.cos (θ - sectorAngle L l₂)) :
    Real.sin (Real.pi / (L : ℝ)) ^ 2 ≤ |crossSectorBeta2 L l₁ l₂ θ| := by
  rcases exists_arcsin_decomp_of_cos_nonneg hL hl₁ hl₂ hne θ hcos₁ hcos₂ with
    ⟨u, v, m, hm_ne, _, hv_nn, huv_le, hu_eq, hβ_eq⟩
  have hm_one : (1 : ℝ) ≤ |(m : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hm_ne
  have hpiL_pos : 0 < Real.pi / (L : ℝ) := div_pos Real.pi_pos (by positivity)
  have hu_ge : Real.pi / (L : ℝ) ≤ u := by rw [hu_eq]; nlinarith
  have h_sin_le : Real.sin (Real.pi / (L : ℝ)) ≤ Real.sin u :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) hu_ge
  have h_cos_le : Real.sin (Real.pi / (L : ℝ)) ≤ Real.cos v := by
    rw [← Real.cos_pi_div_two_sub]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hv_nn (by linarith [Real.pi_pos]) (by linarith)
  have hs_pos : 0 < Real.sin (Real.pi / (L : ℝ)) := sin_pi_div_pos (by omega)
  rw [hβ_eq, sq]
  exact mul_le_mul h_cos_le h_sin_le hs_pos.le (by linarith)

/-- Strict upper bound $|\beta_2| < 1$ whenever at least one of the two sectors lies strictly inside
the illuminated open half-space ($\cos(\theta - \phi_{l_1}) > 0$ or
$\cos(\theta - \phi_{l_2}) > 0$). -/
theorem abs_crossSectorBeta2_lt_one (L l₁ l₂ : ℕ) (θ : ℝ)
    (hcos : 0 < Real.cos (θ - sectorAngle L l₁) ∨ 0 < Real.cos (θ - sectorAngle L l₂)) :
    |crossSectorBeta2 L l₁ l₂ θ| < 1 := by
  set α₁ : ℝ := θ - sectorAngle L l₁; set α₂ : ℝ := θ - sectorAngle L l₂
  have h_tri : |crossSectorBeta2 L l₁ l₂ θ| ≤ (|Real.sin α₁| + |Real.sin α₂|) / 2 := by
    rw [crossSectorBeta2_def, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h_sub : |Real.sin α₁ - Real.sin α₂| ≤ |Real.sin α₁| + |Real.sin α₂| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (Real.sin α₁) (-Real.sin α₂)
    linarith
  have hs_lt : ∀ α : ℝ, 0 < Real.cos α → |Real.sin α| < 1 := fun α h ↦ by
    have hsq : |Real.sin α| ^ 2 < 1 := by
      rw [sq_abs]; nlinarith [Real.sin_sq_add_cos_sq α, sq_pos_of_pos h]
    nlinarith [abs_nonneg (Real.sin α)]
  rcases hcos with h₁ | h₂
  · linarith [hs_lt α₁ h₁, Real.abs_sin_le_one α₂]
  · linarith [Real.abs_sin_le_one α₁, hs_lt α₂ h₂]

/-- For $3 \le L \le 4$, the cross-sector spatial frequency satisfies the stronger inequality
$\cos(\pi / L) \sin(\pi / L) \le |\beta_2|$ across all distinct illuminated sectors. -/
theorem abs_crossSectorBeta2_ge_cos_mul_sin_of_le_four (L : ℕ) (hL_lo : 3 ≤ L) (hL_hi : L ≤ 4)
    (l₁ l₂ : ℕ) (hl₁ : l₁ ∈ Finset.Icc 1 L) (hl₂ : l₂ ∈ Finset.Icc 1 L) (hne : l₁ ≠ l₂)
    (θ : ℝ) (hcos₁ : 0 ≤ Real.cos (θ - sectorAngle L l₁))
    (hcos₂ : 0 ≤ Real.cos (θ - sectorAngle L l₂)) :
    Real.cos (Real.pi / (L : ℝ)) * Real.sin (Real.pi / (L : ℝ)) ≤
      |crossSectorBeta2 L l₁ l₂ θ| := by
  have h_cases : L = 3 ∨ L = 4 := by omega
  rcases h_cases with rfl | rfl
  · rcases exists_arcsin_decomp_of_cos_nonneg hL_lo hl₁ hl₂ hne θ hcos₁ hcos₂ with
      ⟨u, v, m, hm_ne, _, hv_nn, huv_le, hu_eq, hβ_eq⟩
    have hm_lt : |m| < 2 := by
      have hu_le : (Real.pi / ((3 : ℕ) : ℝ)) * |(m : ℝ)| ≤ Real.pi / 2 := by linarith
      push_cast at hu_le
      have h_real : |(m : ℝ)| < 2 := by nlinarith [Real.pi_pos]
      rw [← Int.cast_abs] at h_real; exact_mod_cast h_real
    have hm_one : |m| = 1 := by have := Int.one_le_abs hm_ne; omega
    have hu_val : u = Real.pi / ((3 : ℕ) : ℝ) := by
      rw [hu_eq, ← Int.cast_abs, hm_one, Int.cast_one, mul_one]
    have h_cos_le : Real.cos (Real.pi / ((3 : ℕ) : ℝ)) ≤ Real.cos v :=
      Real.cos_le_cos_of_nonneg_of_le_pi hv_nn (by push_cast; linarith [Real.pi_pos])
        (by push_cast at hu_val ⊢; linarith [Real.pi_pos])
    rw [hβ_eq, hu_val]
    exact mul_le_mul_of_nonneg_right h_cos_le (sin_pi_div_pos (by decide : 2 ≤ 3)).le
  · have h_eq : Real.cos (Real.pi / ((4 : ℕ) : ℝ)) = Real.sin (Real.pi / ((4 : ℕ) : ℝ)) := by
      conv_lhs => rw [show Real.pi / ((4 : ℕ) : ℝ) = Real.pi / 2 - Real.pi / ((4 : ℕ) : ℝ) by
        push_cast; ring, Real.cos_pi_div_two_sub]
    rw [h_eq, ← sq]
    exact abs_crossSectorBeta2_ge_sin_sq 4 hL_lo l₁ l₂ hl₁ hl₂ hne θ hcos₁ hcos₂

/-- Counterexample showing that for $L = 6$, adjacent sectors $l_1 = 1$ and $l_2 = 2$ at target
angle $\theta = 13\pi / 12$ both lie strictly inside the illuminated open half-space while
$|\beta_2| < \cos(\pi / 6) \sin(\pi / 6)$. -/
theorem abs_crossSectorBeta2_lt_cos_mul_sin_L6_counterexample :
    let θ := 13 * Real.pi / 12
    0 < Real.cos (θ - sectorAngle 6 1) ∧
      0 < Real.cos (θ - sectorAngle 6 2) ∧
      |crossSectorBeta2 6 1 2 θ| < Real.cos (Real.pi / 6) * Real.sin (Real.pi / 6) := by
  intro θ
  refine ⟨?_, ?_, ?_⟩
  · rw [show θ - sectorAngle 6 1 = 5 * Real.pi / 12 by
      dsimp [θ]; rw [sectorAngle_def]; push_cast; ring]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  · rw [show θ - sectorAngle 6 2 = Real.pi / 12 by
      dsimp [θ]; rw [sectorAngle_def]; push_cast; ring]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  · rw [crossSectorBeta2_eq_cos_mul_sin,
      show (2 * θ - sectorAngle 6 1 - sectorAngle 6 2) / 2 = Real.pi / 4 by
        dsimp [θ]; rw [sectorAngle_def, sectorAngle_def]; push_cast; ring,
      show (sectorAngle 6 2 - sectorAngle 6 1) / 2 = Real.pi / 6 by
        rw [sectorAngle_def, sectorAngle_def]; push_cast; ring]
    have hc4 : 0 < Real.cos (Real.pi / 4) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hs6 : 0 < Real.sin (Real.pi / 6) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    rw [abs_of_pos (mul_pos hc4 hs6)]
    exact mul_lt_mul_of_pos_right (Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])) hs6

end Papers.arxiv_2406_15945
