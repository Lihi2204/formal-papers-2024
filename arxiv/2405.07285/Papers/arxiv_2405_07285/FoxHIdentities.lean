module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ganbileg Bat-Ochir, Khongorzul Dorjgotov,
   Uuganbayar Zunderiya, "Solutions of time fractional anomalous diffusion equations with
   coefficients depending on both time and space variables", arXiv:2405.07285 (arXiv:2405.07285v1),
   https://arxiv.org/abs/2405.07285v1, DOI: https://doi.org/10.1007/s13540-026-00565-y. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07285.Defs
public import PaperLib.Analysis.SpecialFunctions.FoxH.Identities
public import PaperLib.Analysis.SpecialFunctions.FoxH.Operators

/-!
# Fox $H$-Function Identities, Differential Operators, and Shifted Gamma Products

Establishes under standard Lean axioms the Mellin–Barnes vertical-line convergence and contour
independence properties, the reciprocal, power-scaling, complex power-shift, and Gauss
multiplication transformation laws for `Complex.foxHAuto`, the Riemann–Liouville fractional
derivative and Euler differential shift identities for $H_{p,q}^{m,0}[a z^{-\alpha_p}]$, and the
rising factorial / shifted Gamma step-product identity used in Bat-Ochir, Dorjgotov, and Zunderiya
(`arXiv:2405.07285v1`).

## Main declarations

* `Papers.arxiv_2405_07285.foxHOmega_pos_of_abs_arg_lt`,
  `Papers.arxiv_2405_07285.foxH_vertical_integrable`,
  `Papers.arxiv_2405_07285.foxH_contour_indep`,
  `Papers.arxiv_2405_07285.foxH_eq_contour_of_mem_strip`,
  `Papers.arxiv_2405_07285.foxH_ofReal_integrable_and_eq_contour`,
  `Papers.arxiv_2405_07285.foxH_zero_left_rapid_decay_and_tendsto_zero`: sectorial convergence,
  contour independence, and large-argument vanishing of `Complex.foxHAuto`.
* `Papers.arxiv_2405_07285.foxH_reciprocal_identity`,
  `Papers.arxiv_2405_07285.foxH_power_scaling_identity`,
  `Papers.arxiv_2405_07285.foxH_power_shift_identity`,
  `Papers.arxiv_2405_07285.foxH_gauss_multiplication_identity`,
  `Papers.arxiv_2405_07285.foxH_gauss_multiplication_identity_zero_left`: Fox $H$-function
  transformation laws on $(0, \infty)$.
* `Papers.arxiv_2405_07285.foxH_rlDeriv_rpow_neg`,
  `Papers.arxiv_2405_07285.foxH_euler_shift_rpow_neg`,
  `Papers.arxiv_2405_07285.foxH_euler_shift_rpow_neg_of_pos`: Riemann–Liouville fractional
  derivative and Euler operator shifts for $H_{p,q}^{m,0}[a z^{-\alpha_p}]$.
* `Papers.arxiv_2405_07285.prod_Gamma_step_eq_inv_pow_mul_prod_rising`,
  `Papers.arxiv_2405_07285.prod_rising_mul_Gamma_eq_Gamma_add_nat`,
  `Papers.arxiv_2405_07285.inv_Gamma_mul_prod_Gamma_step`,
  `Papers.arxiv_2405_07285.real_inv_Gamma_mul_prod_Gamma_step`: rising-factorial decomposition
  and shifted Gamma step-product identity.

## Source correspondence

* `main.tex` (`arXiv:2405.07285v1`):
  * `\label{int1}` (`main.tex:58-76`): `foxHOmega_pos_of_abs_arg_lt`, `foxH_vertical_integrable`,
    `foxH_contour_indep`, `foxH_eq_contour_of_mem_strip`, `foxH_ofReal_integrable_and_eq_contour`,
    `foxH_zero_left_rapid_decay_and_tendsto_zero`.
  * `\label{eq9}`–`\label{eq12}` (`main.tex:88-118`): `foxH_reciprocal_identity`,
    `foxH_power_scaling_identity`, `foxH_power_shift_identity`,
    `foxH_gauss_multiplication_identity`, `foxH_gauss_multiplication_identity_zero_left`.
  * `\label{le5}` (`main.tex:215-241`): `foxH_rlDeriv_rpow_neg`, `foxH_euler_shift_rpow_neg`,
    `foxH_euler_shift_rpow_neg_of_pos`.
  * `\label{lem1}`, `\label{lemeq}` (`main.tex:266-277`):
    `prod_Gamma_step_eq_inv_pow_mul_prod_rising`, `prod_rising_mul_Gamma_eq_Gamma_add_nat`,
    `inv_Gamma_mul_prod_Gamma_step`, `real_inv_Gamma_mul_prod_Gamma_step`.

## Formalization Notes

None.
-/

public section

open scoped Real ContDiff
open MeasureTheory

namespace Papers.arxiv_2405_07285

/-! ### 1. Fox $H$-Function Convergence and Contour Independence -/

/-- The sectorial condition $|\arg z| < \pi \omega / 2$ implies positivity of the decay index
$\omega = \mathrm{Real.foxHOmega}\, m\, l\, p\, q\, \alpha\, \beta$. -/
theorem foxHOmega_pos_of_abs_arg_lt {m l p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ} {z : ℂ}
    (harg : |z.arg| < Real.pi * Real.foxHOmega m l p q α β / 2) :
    0 < Real.foxHOmega m l p q α β := by
  have hprod : 0 < Real.pi * Real.foxHOmega m l p q α β := by
    linarith [abs_nonneg z.arg]
  exact pos_of_mul_pos_right hprod Real.pi_pos.le

/-- Bochner integrability of the Mellin–Barnes integrand along any pole-separating vertical line
$\gamma + i t$ when $\alpha_i > 0$, $\beta_j > 0$, $z \ne 0$, and $|\arg z| < \pi \omega / 2$. -/
theorem foxH_vertical_integrable {m l p q : ℕ} {a : Fin p → ℂ} {α : Fin p → ℝ}
    {b : Fin q → ℂ} {β : Fin q → ℝ} {z : ℂ} {γ : ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j) (hz0 : z ≠ 0)
    (harg : |z.arg| < Real.pi * Real.foxHOmega m l p q α β / 2)
    (hγ : γ ∈ Real.foxHStrip m l p q a α b β) :
    Integrable
      (fun t : ℝ ↦ Complex.foxHTheta m l p q a α b β ((γ : ℂ) + (t : ℂ) * Complex.I) *
        z ^ ((γ : ℂ) + (t : ℂ) * Complex.I)) volume :=
  Complex.integrable_foxHTheta_mul_cpow hα hβ hz0 harg hγ

/-- Contour independence of the vertical Mellin–Barnes integral `Complex.foxHContour` across all
abscissas $\gamma_1, \gamma_2$ in the pole-separation strip `Real.foxHStrip`. -/
theorem foxH_contour_indep {m l p q : ℕ} {a : Fin p → ℂ} {α : Fin p → ℝ}
    {b : Fin q → ℂ} {β : Fin q → ℝ} {z : ℂ} {γ₁ γ₂ : ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j) (hz0 : z ≠ 0)
    (harg : |z.arg| < Real.pi * Real.foxHOmega m l p q α β / 2)
    (hγ₁ : γ₁ ∈ Real.foxHStrip m l p q a α b β)
    (hγ₂ : γ₂ ∈ Real.foxHStrip m l p q a α b β) :
    Complex.foxHContour m l p q a α b β γ₁ z = Complex.foxHContour m l p q a α b β γ₂ z :=
  Complex.foxHContour_eq_of_mem_foxHStrip hα hβ hz0 harg hγ₁ hγ₂

/-- Agreement of `Complex.foxHAuto` with `Complex.foxHContour` along any valid abscissa $\gamma$ in
`Real.foxHStrip` inside the convergence sector $|\arg z| < \pi \omega / 2$. -/
theorem foxH_eq_contour_of_mem_strip {m l p q : ℕ} {a : Fin p → ℂ} {α : Fin p → ℝ}
    {b : Fin q → ℂ} {β : Fin q → ℝ} {z : ℂ} {γ : ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j) (hz0 : z ≠ 0)
    (harg : |z.arg| < Real.pi * Real.foxHOmega m l p q α β / 2)
    (hγ : γ ∈ Real.foxHStrip m l p q a α b β) :
    Complex.foxHAuto m l p q a α b β z = Complex.foxHContour m l p q a α b β γ z :=
  Complex.foxH_eq_foxHContour hα hβ hz0 harg hγ

/-- Positive-half-line vertical-line integrability and contour evaluation of `Complex.foxHAuto` when
$\alpha_i > 0$, $\beta_j > 0$, $\omega > 0$, $\gamma \in \mathrm{Real.foxHStrip}$, and $z > 0$. -/
theorem foxH_ofReal_integrable_and_eq_contour {m l p q : ℕ} {a : Fin p → ℂ} {α : Fin p → ℝ}
    {b : Fin q → ℂ} {β : Fin q → ℝ} {γ : ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hω : 0 < Real.foxHOmega m l p q α β)
    (hγ : γ ∈ Real.foxHStrip m l p q a α b β) {z : ℝ} (hz : 0 < z) :
    Integrable
        (fun t : ℝ ↦ Complex.foxHTheta m l p q a α b β ((γ : ℂ) + (t : ℂ) * Complex.I) *
          (z : ℂ) ^ ((γ : ℂ) + (t : ℂ) * Complex.I)) volume ∧
      Complex.foxHAuto m l p q a α b β (z : ℂ) =
        Complex.foxHContour m l p q a α b β γ (z : ℂ) := by
  have hz0 : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz.ne'
  have harg : |(z : ℂ).arg| < Real.pi * Real.foxHOmega m l p q α β / 2 := by
    rw [Complex.arg_ofReal_of_nonneg hz.le, abs_zero]
    exact div_pos (mul_pos Real.pi_pos hω) zero_lt_two
  exact ⟨Complex.integrable_foxHTheta_mul_cpow hα hβ hz0 harg hγ,
    Complex.foxH_eq_foxHContour hα hβ hz0 harg hγ⟩

/-- Rapid polynomial decay on $[1, \infty)$ and vanishing at $+\infty$ of $H_{p,q}^{m,0}[z]$ when
$\alpha_i > 0$, $\beta_j > 0$, and $\nu = \mathrm{Real.foxHOmega}\, m\, 0\, p\, q\, \alpha\, \beta
> 0$: for every $N \in \mathbb{N}$ there exists $C \ge 0$ such that
$\|H_{p,q}^{m,0}[z]\| \le C z^{-(N + 1)}$ for all $z \ge 1$, and in particular
$H_{p,q}^{m,0}[z] \to 0$ as $z \to +\infty$. -/
theorem foxH_zero_left_rapid_decay_and_tendsto_zero {m p q : ℕ} {a : Fin p → ℂ}
    {α : Fin p → ℝ} {b : Fin q → ℂ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hω : 0 < Real.foxHOmega m 0 p q α β) :
    (∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℝ, 1 ≤ z →
      ‖Complex.foxHAuto m 0 p q a α b β (z : ℂ)‖ ≤ C * z ^ (-((N + 1 : ℕ) : ℝ))) ∧
      Filter.Tendsto (fun z : ℝ ↦ Complex.foxHAuto m 0 p q a α b β (z : ℂ))
        Filter.atTop (nhds 0) := by
  have hdecay : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℝ, 1 ≤ z →
      ‖Complex.foxHAuto m 0 p q a α b β (z : ℂ)‖ ≤ C * z ^ (-((N + 1 : ℕ) : ℝ)) := by
    intro N
    obtain ⟨γ₀, hγ₀⟩ : (Real.foxHStrip m 0 p q a α b β).Nonempty := by
      rw [Real.foxHStrip_zero_left]
      by_cases hq : q = 0
      · subst hq; exact ⟨-1, fun j ↦ Fin.elim0 j⟩
      · have hne_univ : (Finset.univ : Finset (Fin q)).Nonempty :=
          Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hq))
        let M := Finset.univ.inf' hne_univ fun j ↦ (b j).re / β j
        refine ⟨M - 1, fun j _ ↦ ?_⟩
        have hle : M ≤ (b j).re / β j := Finset.inf'_le _ (Finset.mem_univ j)
        have hlt : M - 1 < (b j).re / β j := by linarith
        exact (lt_div_iff₀' (hβ j)).mp hlt
    let γ : ℝ := min γ₀ (-((N + 1 : ℕ) : ℝ))
    have hγ_mem : γ ∈ Real.foxHStrip m 0 p q a α b β := by
      rw [Real.foxHStrip_zero_left] at hγ₀ ⊢
      intro j hj
      exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (hβ j).le).trans_lt (hγ₀ j hj)
    refine ⟨(2 * Real.pi)⁻¹ * ∫ t : ℝ,
      ‖Complex.foxHTheta m 0 p q a α b β ((γ : ℂ) + (t : ℂ) * Complex.I)‖,
      mul_nonneg (inv_nonneg.mpr (by positivity))
        (MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _), ?_⟩
    intro z hz1
    have hz : 0 < z := zero_lt_one.trans_le hz1
    have heq := (foxH_ofReal_integrable_and_eq_contour hα hβ hω hγ_mem hz).2
    rw [heq, Complex.foxHContour_def, norm_mul, norm_inv]
    have h2pi : ‖(2 : ℂ) * (Real.pi : ℂ)‖ = 2 * Real.pi := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
    rw [h2pi]
    have hnorm_int :
        ‖∫ t : ℝ, Complex.foxHTheta m 0 p q a α b β ((γ : ℂ) + (t : ℂ) * Complex.I) *
            (z : ℂ) ^ ((γ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          (∫ t : ℝ, ‖Complex.foxHTheta m 0 p q a α b β ((γ : ℂ) + (t : ℂ) * Complex.I)‖) *
            z ^ γ := by
      calc ‖∫ t : ℝ, Complex.foxHTheta m 0 p q a α b β ((γ : ℂ) + (t : ℂ) * Complex.I) *
              (z : ℂ) ^ ((γ : ℂ) + (t : ℂ) * Complex.I)‖
          ≤ ∫ t : ℝ, ‖Complex.foxHTheta m 0 p q a α b β ((γ : ℂ) + (t : ℂ) * Complex.I) *
              (z : ℂ) ^ ((γ : ℂ) + (t : ℂ) * Complex.I)‖ :=
            MeasureTheory.norm_integral_le_integral_norm _
        _ = ∫ t : ℝ, ‖Complex.foxHTheta m 0 p q a α b β ((γ : ℂ) + (t : ℂ) * Complex.I)‖ *
              z ^ γ := by
            refine MeasureTheory.integral_congr_ae (.of_forall fun t ↦ ?_)
            dsimp only
            rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hz]
            simp
        _ = (∫ t : ℝ, ‖Complex.foxHTheta m 0 p q a α b β ((γ : ℂ) + (t : ℂ) * Complex.I)‖) *
              z ^ γ := MeasureTheory.integral_mul_const _ _
    have hrpow : z ^ γ ≤ z ^ (-((N + 1 : ℕ) : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hz1 (min_le_right _ _)
    calc (2 * Real.pi)⁻¹ *
          ‖∫ t : ℝ, Complex.foxHTheta m 0 p q a α b β ((γ : ℂ) + (t : ℂ) * Complex.I) *
            (z : ℂ) ^ ((γ : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ (2 * Real.pi)⁻¹ *
            ((∫ t : ℝ, ‖Complex.foxHTheta m 0 p q a α b β ((γ : ℂ) + (t : ℂ) * Complex.I)‖) *
              z ^ (-((N + 1 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (hnorm_int.trans (mul_le_mul_of_nonneg_left hrpow
              (MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _)))
            (by positivity)
      _ = (2 * Real.pi)⁻¹ *
            (∫ t : ℝ, ‖Complex.foxHTheta m 0 p q a α b β ((γ : ℂ) + (t : ℂ) * Complex.I)‖) *
            z ^ (-((N + 1 : ℕ) : ℝ)) := by ring
  refine ⟨hdecay, tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
  obtain ⟨C, _, hC⟩ := hdecay 0
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((Filter.eventually_ge_atTop (1 : ℝ)).mono fun z hz ↦ by
      simpa using hC z hz) ?_
  simpa using (tendsto_rpow_neg_atTop zero_lt_one).const_mul C

/-! ### 2. Fox $H$-Function Transformation Identities -/

/-- Reciprocal argument transformation $H_{p,q}^{m,l}[z] = H_{q,p}^{l,m}[1 / z]$ for $z > 0$ with
swapped reflected parameters $(1 - B_j, \beta_j)$ and $(1 - A_i, \alpha_i)$. -/
theorem foxH_reciprocal_identity {m l p q : ℕ} {A : Fin p → ℂ} {α : Fin p → ℝ}
    {B : Fin q → ℂ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hω : 0 < Real.foxHOmega m l p q α β)
    (hne : (Real.foxHStrip m l p q A α B β).Nonempty)
    {z : ℝ} (hz : 0 < z) :
    Complex.foxHAuto m l p q A α B β (z : ℂ) =
      Complex.foxHAuto l m q p (fun j ↦ 1 - B j) β (fun i ↦ 1 - A i) α (((1 / z : ℝ) : ℂ)) := by
  rw [one_div]
  exact Complex.foxH_inv_swap hα hβ hω hne hz

/-- Positive power-scaling transformation
$H_{p,q}^{m,l}[z] = k\, H_{p,q}^{m,l}[z^k \mid (A_i, k \alpha_i); (B_j, k \beta_j)]$ for $k > 0$
and $z > 0$. -/
theorem foxH_power_scaling_identity {m l p q : ℕ} {A : Fin p → ℂ} {α : Fin p → ℝ}
    {B : Fin q → ℂ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hω : 0 < Real.foxHOmega m l p q α β)
    (hne : (Real.foxHStrip m l p q A α B β).Nonempty)
    {k : ℝ} (hk : 0 < k) {z : ℝ} (hz : 0 < z) :
    Complex.foxHAuto m l p q A α B β (z : ℂ) =
      (k : ℂ) * Complex.foxHAuto m l p q A (fun i ↦ k * α i) B (fun j ↦ k * β j)
        (((z ^ k : ℝ) : ℂ)) :=
  Complex.foxH_eq_mul_foxH_rpow hα hβ hω hne hk hz

/-- Complex power-shift identity
$z^\sigma H_{p,q}^{m,l}[z] = H_{p,q}^{m,l}[z \mid (A_i + \sigma \alpha_i, \alpha_i);
(B_j + \sigma \beta_j, \beta_j)]$ for $z > 0$ and $\sigma \in \mathbb{C}$. -/
theorem foxH_power_shift_identity {m l p q : ℕ} {A : Fin p → ℂ} {α : Fin p → ℝ}
    {B : Fin q → ℂ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hω : 0 < Real.foxHOmega m l p q α β)
    (hne : (Real.foxHStrip m l p q A α B β).Nonempty)
    {z : ℝ} (hz : 0 < z) (σ : ℂ) :
    (z : ℂ) ^ σ * Complex.foxHAuto m l p q A α B β (z : ℂ) =
      Complex.foxHAuto m l p q (fun i ↦ A i + σ * (α i : ℂ)) α
        (fun j ↦ B j + σ * (β j : ℂ)) β (z : ℂ) :=
  Complex.cpow_mul_foxH hα hβ hω hne hz σ

/-- Gauss multiplication order reduction
$H_{p+1, r+q}^{m+r, l}[z \mid (A_i, \alpha_i), (1, r); (j/r, 1)_{1,r}, (B_j, \beta_j)] =
\frac{(2\pi)^{(r-1)/2}}{\sqrt{r}} H_{p,q}^{m,l}[r^r z]$ for $r \ge 1$, $l \le p$, and $z > 0$ when
the left-hand pole-separation strip is nonempty. -/
theorem foxH_gauss_multiplication_identity {m l p q r : ℕ} {A : Fin p → ℂ} {α : Fin p → ℝ}
    {B : Fin q → ℂ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hω : 0 < Real.foxHOmega m l p q α β)
    (hl : l ≤ p) (hr : 1 ≤ r)
    (hne_lhs : (Real.foxHStrip (m + r) l (p + 1) (r + q) (Fin.snoc A 1) (Fin.snoc α (r : ℝ))
      (Fin.append (fun j : Fin r ↦ ((j.1 + 1 : ℕ) : ℂ) / (r : ℂ)) B)
      (Fin.append (fun _ : Fin r ↦ (1 : ℝ)) β)).Nonempty)
    {z : ℝ} (hz : 0 < z) :
    Complex.foxHAuto (m + r) l (p + 1) (r + q) (Fin.snoc A 1) (Fin.snoc α (r : ℝ))
        (Fin.append (fun j : Fin r ↦ ((j.1 + 1 : ℕ) : ℂ) / (r : ℂ)) B)
        (Fin.append (fun _ : Fin r ↦ (1 : ℝ)) β) (z : ℂ) =
      ((2 * Real.pi : ℝ) : ℂ) ^ (((r : ℂ) - 1) / 2) / ((Real.sqrt r : ℝ) : ℂ) *
        Complex.foxHAuto m l p q A α B β ((((r : ℝ) ^ r * z : ℝ) : ℂ)) :=
  Complex.foxH_gauss_reduction hα hβ hω hl hr hne_lhs hz

/-- Unconditional $l = 0$ Gauss multiplication order reduction for $H_{p+1, r+q}^{m+r, 0}[z]$ on
$(0, \infty)$, requiring no strip nonemptiness hypothesis. -/
theorem foxH_gauss_multiplication_identity_zero_left {m p q r : ℕ} {A : Fin p → ℂ}
    {α : Fin p → ℝ} {B : Fin q → ℂ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hω : 0 < Real.foxHOmega m 0 p q α β)
    (hr : 1 ≤ r) {z : ℝ} (hz : 0 < z) :
    Complex.foxHAuto (m + r) 0 (p + 1) (r + q) (Fin.snoc A 1) (Fin.snoc α (r : ℝ))
        (Fin.append (fun j : Fin r ↦ ((j.1 + 1 : ℕ) : ℂ) / (r : ℂ)) B)
        (Fin.append (fun _ : Fin r ↦ (1 : ℝ)) β) (z : ℂ) =
      ((2 * Real.pi : ℝ) : ℂ) ^ (((r : ℂ) - 1) / 2) / ((Real.sqrt r : ℝ) : ℂ) *
        Complex.foxHAuto m 0 p q A α B β ((((r : ℝ) ^ r * z : ℝ) : ℂ)) :=
  Complex.foxH_gauss_reduction_zero_left hα hβ hω hr hz

/-! ### 3. Fox $H_{p,q}^{m,0}$ Fractional and Euler Differential Operators -/

/-- Left-sided Riemann–Liouville fractional derivative of order $\alpha_{\mathrm{ord}} > 0$ of
$t \mapsto H_{p+1, q}^{m, 0}[a t^{-\alpha_{\mathrm{last}}}]$ on $(0, \infty)$ when
$\alpha_i > 0$, $\beta_j > 0$, $\mu = \mathrm{Real.foxHOmega}\, m\, 0\, (p+1)\, q\, \alpha\, \beta
> 0$, $A_{\mathrm{last}} = 1$, and $a > 0$. -/
theorem foxH_rlDeriv_rpow_neg {m p q : ℕ} (A : Fin (p + 1) → ℂ)
    {α : Fin (p + 1) → ℝ} (B : Fin q → ℂ) {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hμ : 0 < Real.foxHOmega m 0 (p + 1) q α β) (hA_last : A (Fin.last p) = 1)
    {a : ℝ} (ha : 0 < a) {α_ord : ℝ} (hα_ord : 0 < α_ord) {z : ℝ} (hz : 0 < z) :
    MeasureTheory.riemannLiouvilleDerivOrder (⌊α_ord⌋₊ + 1) α_ord 0
        (fun t : ℝ ↦ Complex.foxHAuto m 0 (p + 1) q A α B β
          (((a * t ^ (-α (Fin.last p)) : ℝ) : ℂ))) z =
      ((z ^ (-α_ord) : ℝ) : ℂ) *
        Complex.foxHAuto m 0 (p + 1) q (Function.update A (Fin.last p) ((1 - α_ord : ℝ) : ℂ)) α B β
          (((a * z ^ (-α (Fin.last p)) : ℝ) : ℂ)) :=
  Complex.riemannLiouvilleDerivOrder_floor_foxH_rpow_neg A B hα hβ hμ hA_last ha hα_ord hz

/-- Euler differential operator shift
$(\frac{\beta_0}{\alpha_{\mathrm{last}}} z \frac{\mathrm{d}}{\mathrm{d}z} + B_0)
H_{p+1, q+1}^{m, 0}[a z^{-\alpha_{\mathrm{last}}}] =
H_{p+1, q+1}^{m, 0}[a z^{-\alpha_{\mathrm{last}}} \mid B_0 \mapsto B_0 + 1]$ for $m \ge 1$,
$a \in \mathbb{R} \setminus \{0\}$ inside the Mellin–Barnes convergence sector
$|(a : \mathbb{C}).\mathrm{arg}| < \pi \mu / 2$, and $z > 0$. -/
theorem foxH_euler_shift_rpow_neg {m p q : ℕ} (hm : 1 ≤ m)
    (A : Fin (p + 1) → ℂ) {α : Fin (p + 1) → ℝ}
    (B : Fin (q + 1) → ℂ) {β : Fin (q + 1) → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    {a : ℝ} (ha0 : a ≠ 0)
    (ha_arg : |(a : ℂ).arg| < Real.pi * Real.foxHOmega m 0 (p + 1) (q + 1) α β / 2)
    {z : ℝ} (hz : 0 < z) :
    ((β 0 / α (Fin.last p) : ℝ) : ℂ) * (z : ℂ) *
        deriv (fun t : ℝ ↦ Complex.foxHAuto m 0 (p + 1) (q + 1) A α B β
          (((a * t ^ (-α (Fin.last p)) : ℝ) : ℂ))) z +
      B 0 * Complex.foxHAuto m 0 (p + 1) (q + 1) A α B β
        (((a * z ^ (-α (Fin.last p)) : ℝ) : ℂ)) =
    Complex.foxHAuto m 0 (p + 1) (q + 1) A α (Function.update B 0 (B 0 + 1)) β
      (((a * z ^ (-α (Fin.last p)) : ℝ) : ℂ)) := by
  have hidx : (0 : Fin (q + 1)).1 < m := hm
  simpa only [Complex.ofReal_mul] using
    Complex.eulerShift_foxH_rpow_neg A B hα hβ hidx (Complex.ofReal_ne_zero.mpr ha0) ha_arg hz

/-- Positive-scale specialization of `foxH_euler_shift_rpow_neg` for $a > 0$ and $\mu > 0$, where
$|(a : \mathbb{C}).\mathrm{arg}| = 0 < \pi \mu / 2$ holds automatically. -/
theorem foxH_euler_shift_rpow_neg_of_pos {m p q : ℕ} (hm : 1 ≤ m)
    (A : Fin (p + 1) → ℂ) {α : Fin (p + 1) → ℝ}
    (B : Fin (q + 1) → ℂ) {β : Fin (q + 1) → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hμ : 0 < Real.foxHOmega m 0 (p + 1) (q + 1) α β)
    {a : ℝ} (ha : 0 < a) {z : ℝ} (hz : 0 < z) :
    ((β 0 / α (Fin.last p) : ℝ) : ℂ) * (z : ℂ) *
        deriv (fun t : ℝ ↦ Complex.foxHAuto m 0 (p + 1) (q + 1) A α B β
          (((a * t ^ (-α (Fin.last p)) : ℝ) : ℂ))) z +
      B 0 * Complex.foxHAuto m 0 (p + 1) (q + 1) A α B β
        (((a * z ^ (-α (Fin.last p)) : ℝ) : ℂ)) =
    Complex.foxHAuto m 0 (p + 1) (q + 1) A α (Function.update B 0 (B 0 + 1)) β
      (((a * z ^ (-α (Fin.last p)) : ℝ) : ℂ)) := by
  refine foxH_euler_shift_rpow_neg hm A B hα hβ ha.ne' ?_ hz
  rw [Complex.arg_ofReal_of_nonneg ha.le, abs_zero]
  exact div_pos (mul_pos Real.pi_pos hμ) zero_lt_two

/-! ### 4. Shifted Gamma Step-Product Identity -/

/-- Factoring the shifted Gamma product $\prod_{i=1}^m \Gamma(i / a + b + 1)$ via the functional
equation $\Gamma(w + 1) = w \Gamma(w)$ into $a^{-m} \prod_{i=1}^m (i + a b) \prod_{i=1}^m
\Gamma(i / a + b)$. -/
theorem prod_Gamma_step_eq_inv_pow_mul_prod_rising {a : ℝ} (ha : 0 < a) (m : ℕ) {b : ℂ}
    (hb : ∀ k : ℕ, 1 + (a : ℂ) * b ≠ -(k : ℂ)) :
    (∏ i : Fin m, Complex.Gamma ((((i.1 + 1 : ℕ) : ℝ) : ℂ) / (a : ℂ) + b + 1)) =
      ((a : ℂ) ^ m)⁻¹ *
        (∏ i : Fin m, ((((i.1 + 1 : ℕ) : ℝ) : ℂ) + (a : ℂ) * b)) *
        (∏ i : Fin m, Complex.Gamma ((((i.1 + 1 : ℕ) : ℝ) : ℂ) / (a : ℂ) + b)) := by
  have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hstep : ∀ i : Fin m,
      Complex.Gamma ((((i.1 + 1 : ℕ) : ℝ) : ℂ) / (a : ℂ) + b + 1) =
        ((a : ℂ)⁻¹ * ((((i.1 + 1 : ℕ) : ℝ) : ℂ) + (a : ℂ) * b)) *
          Complex.Gamma ((((i.1 + 1 : ℕ) : ℝ) : ℂ) / (a : ℂ) + b) := by
    intro i
    have hlin : ((((i.1 + 1 : ℕ) : ℝ) : ℂ) / (a : ℂ) + b) =
        (a : ℂ)⁻¹ * ((((i.1 + 1 : ℕ) : ℝ) : ℂ) + (a : ℂ) * b) := by
      field_simp [ha_ne]
    have hnum_ne : ((((i.1 + 1 : ℕ) : ℝ) : ℂ) + (a : ℂ) * b) ≠ 0 := by
      intro h0
      refine hb i.1 ?_
      push_cast at h0 ⊢
      linear_combination h0
    have hw_ne : ((((i.1 + 1 : ℕ) : ℝ) : ℂ) / (a : ℂ) + b) ≠ 0 := by
      rw [hlin]
      exact mul_ne_zero (inv_ne_zero ha_ne) hnum_ne
    rw [Complex.Gamma_add_one _ hw_ne]
    exact congrArg (· * Complex.Gamma ((((i.1 + 1 : ℕ) : ℝ) : ℂ) / (a : ℂ) + b)) hlin
  calc (∏ i : Fin m, Complex.Gamma ((((i.1 + 1 : ℕ) : ℝ) : ℂ) / (a : ℂ) + b + 1))
      = ∏ i : Fin m, (((a : ℂ)⁻¹ * ((((i.1 + 1 : ℕ) : ℝ) : ℂ) + (a : ℂ) * b)) *
          Complex.Gamma ((((i.1 + 1 : ℕ) : ℝ) : ℂ) / (a : ℂ) + b)) :=
        Finset.prod_congr rfl fun i _ ↦ hstep i
    _ = (∏ i : Fin m, ((a : ℂ)⁻¹ * ((((i.1 + 1 : ℕ) : ℝ) : ℂ) + (a : ℂ) * b))) *
          ∏ i : Fin m, Complex.Gamma ((((i.1 + 1 : ℕ) : ℝ) : ℂ) / (a : ℂ) + b) :=
        Finset.prod_mul_distrib
    _ = ((a : ℂ) ^ m)⁻¹ *
          (∏ i : Fin m, ((((i.1 + 1 : ℕ) : ℝ) : ℂ) + (a : ℂ) * b)) *
          ∏ i : Fin m, Complex.Gamma ((((i.1 + 1 : ℕ) : ℝ) : ℂ) / (a : ℂ) + b) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          inv_pow]

/-- Rising-factorial telescoping identity
$(\prod_{i=1}^m (i + a b)) \Gamma(1 + a b) = \Gamma(1 + a b + m)$ away from the poles
$1 + a b \in -\mathbb{N}$. -/
theorem prod_rising_mul_Gamma_eq_Gamma_add_nat (a : ℝ) (m : ℕ) {b : ℂ}
    (hb : ∀ k : ℕ, 1 + (a : ℂ) * b ≠ -(k : ℂ)) :
    (∏ i : Fin m, ((((i.1 + 1 : ℕ) : ℝ) : ℂ) + (a : ℂ) * b)) *
        Complex.Gamma (1 + (a : ℂ) * b) =
      Complex.Gamma (1 + (a : ℂ) * b + (m : ℂ)) := by
  rw [Fin.prod_univ_eq_prod_range (fun i ↦ (((i + 1 : ℕ) : ℝ) : ℂ) + (a : ℂ) * b) m]
  induction m with
  | zero => simp
  | succ m ih =>
    have hw : 1 + (a : ℂ) * b + (m : ℂ) ≠ 0 := fun h0 ↦ hb m (by linear_combination h0)
    have h1 : 1 + (a : ℂ) * b + ((m + 1 : ℕ) : ℂ) = (1 + (a : ℂ) * b + (m : ℂ)) + 1 := by
      push_cast; ring
    rw [Finset.prod_range_succ, mul_right_comm, ih, h1, Complex.Gamma_add_one _ hw]
    push_cast; ring

/-- Shifted Gamma step-product identity: for $a > 0$, $m \in \mathbb{N}$, and $b \in \mathbb{C}$
with $1 + a b \notin -\mathbb{N}$,
$\Gamma(1 + a b + m)^{-1} \prod_{i=1}^m \Gamma(i / a + b + 1) =
(a^m \Gamma(1 + a b))^{-1} \prod_{i=1}^m \Gamma(i / a + b)$. -/
theorem inv_Gamma_mul_prod_Gamma_step {a : ℝ} (ha : 0 < a) (m : ℕ) {b : ℂ}
    (hb : ∀ k : ℕ, 1 + (a : ℂ) * b ≠ -(k : ℂ)) :
    (Complex.Gamma (1 + (a : ℂ) * b + (m : ℂ)))⁻¹ *
        (∏ i : Fin m, Complex.Gamma (((i.1 + 1 : ℕ) : ℂ) / (a : ℂ) + b + 1)) =
      ((a : ℂ) ^ m * Complex.Gamma (1 + (a : ℂ) * b))⁻¹ *
        (∏ i : Fin m, Complex.Gamma (((i.1 + 1 : ℕ) : ℂ) / (a : ℂ) + b)) := by
  have hP_ne : (∏ i : Fin m, ((((i.1 + 1 : ℕ) : ℝ) : ℂ) + (a : ℂ) * b)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ h0 ↦ hb i.1 (by push_cast at h0; linear_combination h0)
  have hstep := prod_Gamma_step_eq_inv_pow_mul_prod_rising ha m hb
  have hrising := prod_rising_mul_Gamma_eq_Gamma_add_nat a m hb
  simp only [Complex.ofReal_natCast] at hstep hrising hP_ne
  rw [hstep, ← hrising, mul_inv, mul_inv]
  have hcancel :
      (∏ i : Fin m, (((i.1 + 1 : ℕ) : ℂ) + (a : ℂ) * b))⁻¹ *
          (Complex.Gamma (1 + (a : ℂ) * b))⁻¹ *
          (((a : ℂ) ^ m)⁻¹ * ∏ i : Fin m, (((i.1 + 1 : ℕ) : ℂ) + (a : ℂ) * b)) =
        ((a : ℂ) ^ m)⁻¹ * (Complex.Gamma (1 + (a : ℂ) * b))⁻¹ := by
    calc (∏ i : Fin m, (((i.1 + 1 : ℕ) : ℂ) + (a : ℂ) * b))⁻¹ *
            (Complex.Gamma (1 + (a : ℂ) * b))⁻¹ *
            (((a : ℂ) ^ m)⁻¹ * ∏ i : Fin m, (((i.1 + 1 : ℕ) : ℂ) + (a : ℂ) * b))
        = ((∏ i : Fin m, (((i.1 + 1 : ℕ) : ℂ) + (a : ℂ) * b))⁻¹ *
            (∏ i : Fin m, (((i.1 + 1 : ℕ) : ℂ) + (a : ℂ) * b))) *
            (((a : ℂ) ^ m)⁻¹ * (Complex.Gamma (1 + (a : ℂ) * b))⁻¹) := by ring
      _ = ((a : ℂ) ^ m)⁻¹ * (Complex.Gamma (1 + (a : ℂ) * b))⁻¹ := by
          rw [inv_mul_cancel₀ hP_ne, one_mul]
  rw [← mul_assoc, hcancel]

/-- Real specialization of `inv_Gamma_mul_prod_Gamma_step` for $a > 0$, $m \in \mathbb{N}$, and
$b \in \mathbb{R}$ with $1 + a b \notin -\mathbb{N}$. -/
theorem real_inv_Gamma_mul_prod_Gamma_step {a : ℝ} (ha : 0 < a) (m : ℕ) {b : ℝ}
    (hb : ∀ k : ℕ, 1 + a * b ≠ -(k : ℝ)) :
    (Real.Gamma (1 + a * b + (m : ℝ)))⁻¹ *
        (∏ i : Fin m, Real.Gamma (((i.1 + 1 : ℕ) : ℝ) / a + b + 1)) =
      (a ^ m * Real.Gamma (1 + a * b))⁻¹ *
        (∏ i : Fin m, Real.Gamma (((i.1 + 1 : ℕ) : ℝ) / a + b)) :=
  Real.inv_Gamma_add_nat_mul_prod_fin_Gamma_add_one ha.ne' m hb

end Papers.arxiv_2405_07285
