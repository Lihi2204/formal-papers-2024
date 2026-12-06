module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Juan Luis González-Santander, Giorgio Spada,
Francesco Mainardi, and Alexander Apelblat, "Calculation of the Relaxation Modulus in the Andrade
Model by Using the Laplace Transform", arXiv:2408.06369 (v1, 2024),
https://arxiv.org/abs/2408.06369 (DOI: 10.3390/fractalfract8080439; Fractal and Fractional 8.8
(2024): 439). Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
public import Mathlib.FieldTheory.Separable
public import Papers.arxiv_2408_06369.MillerRossInversion

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.LinearAlgebra.Lagrange

/-!
# Laplace Inversion in Terms of Rabotnov Functions

Formalizes Section 3 (`\label{Section: Rabotnov Functions}`, Eqs. 38–56) of González-Santander,
Spada, Mainardi, and Apelblat (`arXiv:2408.06369v1`), deriving the time-domain relaxation modulus
$G_{m/n}(t)$ for rational creep exponents $\alpha = m / n \in (0, 1) \cap \mathbb{Q}$ ($0 < m < n$)
in terms of Mittag-Leffler and Rabotnov functions, proving unconditionally that $p_{n,m}(r)$ has
$n$ simple roots in $|\arg(-r_k)| < (1 - \frac{1}{2n})\pi$, and establishing
$G_{1/3}^{\mathrm{MR}}(t) = G_{1/3}^{\mathrm{R}}(t)$ on $(0, \infty)$ via Lerch uniqueness.

## Main declarations

- `Gamma_add_one_lt_one`: strict bound $0 < \Gamma(1 + \alpha) < 1$ for $\alpha \in (0, 1)$.
- `rabotnovPoly`, `monic_rabotnovPoly`, `natDegree_rabotnovPoly`,
  `eval_derivative_rabotnovPoly_ne_zero`, `separable_rabotnovPoly`,
  `abs_arg_neg_lt_of_eval_rabotnovPoly_eq_zero`: characteristic polynomial
  $p_{n,m}(r) = r^n + \Gamma(1 + m/n) r^{n-m} + 1$, root simplicity, and sectorial root bound.
- `IsRootEnumeration`, `rabotnovRoots`, `isRootEnumeration_rabotnovRoots`,
  `inv_eval_eq_sum_of_isRootEnumeration`, `sum_pow_div_derivative_rabotnovPoly_eq_zero`,
  `sum_pow_div_derivative_rabotnovPoly_top`: canonical root enumeration and residue moments.
- `rabotnovLaplaceInR`, `complexAndradeRelaxationLaplace_eq_rabotnovLaplaceInR`,
  `rabotnovLaplaceInR_eq_sum`, `complexAndradeRelaxationLaplace_eq_sum`: partial-fraction expansion
  of $\tilde{G}_{m/n}(s)$.
- `oneSidedLaplace_cpow_mul_mittagLeffler`, `oneSidedLaplace_mittagLeffler_inv_nat`,
  `rabotnovAuxF`, `oneSidedLaplace_rabotnovAuxF`, `oneSidedLaplace_comp_div`,
  `realLaplaceTransform_comp_div`: Mittag-Leffler Laplace transforms and time scaling.
- `relaxationRational`, `continuousOn_relaxationRational`, `tendsto_relaxationRational_zero`,
  `relaxationRational_im_eq_zero`, `oneSidedLaplace_relaxationRational`,
  `realLaplaceTransform_relaxationRational`: rational-order relaxation modulus $G_{m/n}(t)$.
- `rabotnov`, `rabotnov_eq_prabhakarKernel`, `oneSidedLaplace_rabotnov`,
  `relaxationRational_eq_sum_rabotnov`, `relaxationOneThirdR`,
  `relaxationOneThirdR_eq_relaxationRational`, `existsUnique_real_root_rabotnovPoly_three_one`,
  `exists_rabotnovPoly_three_one_root_triple`, `eqOn_relaxationOneThirdMR_relaxationOneThirdR`:
  Rabotnov representation $G_{1/3}^{\mathrm{R}}(t)$ and identity
  $G_{1/3}^{\mathrm{MR}}(t) = G_{1/3}^{\mathrm{R}}(t)$ on $(0, \infty)$.

## Source correspondence

In `ANDRADE_ARXIV.tex`
(`\label{Section: Rabotnov Functions}`, Eqs. 38–56):
- `\label{0<m<n}`–`\label{G_m/n_s}` (Eqs. 38–42): `Gamma_add_one_lt_one`, `rabotnovPoly`,
  `separable_rabotnovPoly`, `abs_arg_neg_lt_of_eval_rabotnovPoly_eq_zero`, `IsRootEnumeration`,
  `rabotnovRoots`, `isRootEnumeration_rabotnovRoots`, `inv_eval_eq_sum_of_isRootEnumeration`,
  `rabotnovLaplaceInR`, `complexAndradeRelaxationLaplace_eq_rabotnovLaplaceInR`,
  `rabotnovLaplaceInR_eq_sum`, `complexAndradeRelaxationLaplace_eq_sum`.
- `\label{f_1/n_def}`–`\label{G_m/n(t)_resultado}` (Eqs. 43–50):
  `oneSidedLaplace_cpow_mul_mittagLeffler`, `oneSidedLaplace_mittagLeffler_inv_nat`,
  `rabotnovAuxF`, `oneSidedLaplace_rabotnovAuxF`, `oneSidedLaplace_comp_div`,
  `realLaplaceTransform_comp_div`, `relaxationRational`,
  `relaxationRational_eq_div_tau_mul_rabotnovAuxF`, `relaxationRational_congr_roots`,
  `continuousOn_relaxationRational`, `tendsto_relaxationRational_zero`,
  `relaxationRational_im_eq_zero`, `oneSidedLaplace_relaxationRational`,
  `realLaplaceTransform_relaxationRational`.
- `\label{p_n,m(r)_def}`, `\label{Rabotnov_def}`–`\label{r_i}` (Eqs. 51–56): `rabotnov`,
  `rabotnov_eq_prabhakarKernel`, `oneSidedLaplace_rabotnov`,
  `relaxationRational_eq_sum_rabotnov`, `relaxationOneThirdR`,
  `relaxationOneThirdR_eq_relaxationRational`, `eval_rabotnovPoly_three_one`,
  `existsUnique_real_root_rabotnovPoly_three_one`,
  `exists_rabotnovPoly_three_one_root_triple`, `eqOn_relaxationOneThirdMR_relaxationOneThirdR`.
-/

@[expose] public section

namespace Papers.arxiv_2408_06369

open Filter MeasureTheory Set
open scoped Polynomial Real Topology

/-! ### 1. Strict Gamma Bound $0 < \Gamma(1 + \alpha) < 1$ on $(0, 1)$ -/

private lemma Gamma_add_one_pos {α : ℝ} (hα : -1 < α) : 0 < Real.Gamma (1 + α) :=
  Real.Gamma_pos_of_pos (by linarith)

private lemma rpow_le_linear_of_mem_Ioo {α t : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (ht : 0 ≤ t) :
    t ^ α ≤ α * t + (1 - α) := by
  simpa using Real.geom_mean_le_arith_mean2_weighted hα.1.le (sub_nonneg.mpr hα.2.le) ht
    zero_le_one (add_sub_cancel α 1)

private lemma two_rpow_lt_one_add {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) : (2 : ℝ) ^ α < 1 + α := by
  have hsc := strictConvexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (Real.log 2))
    (Real.log_pos one_lt_two).ne (sub_pos.mpr hα.2) hα.1 (sub_add_cancel 1 α)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one, Real.exp_log two_pos] at hsc
  rw [Real.rpow_def_of_pos two_pos, mul_comm (Real.log 2) α]; linarith

private lemma rpow_sub_two_rpow_le_mul {α t : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (ht : 2 ≤ t) :
    t ^ α - (2 : ℝ) ^ α ≤ α * (t - 2) := by
  rcases ht.eq_or_lt with rfl | ht2
  · simp
  · have hcont : ContinuousOn (fun x : ℝ ↦ x ^ α) (Icc 2 t) :=
      (continuous_id.rpow_const fun _ ↦ Or.inr hα.1.le).continuousOn
    have hdiff : ∀ x ∈ Ioo 2 t, HasDerivAt (fun s : ℝ ↦ s ^ α) (α * x ^ (α - 1)) x := fun x hx ↦ by
      have hx0 : id x ≠ 0 := ne_of_gt (by simp; linarith [hx.1])
      simpa using (hasDerivAt_id x).rpow_const (p := α) (Or.inl hx0)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ s ^ α)
      (fun x : ℝ ↦ α * x ^ (α - 1)) ht2 hcont hdiff
    have hcpow : c ^ (α - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hc.1]) (sub_nonpos.mpr hα.2.le)
    rw [eq_div_iff (sub_pos.mpr ht2).ne'] at hslope
    calc t ^ α - (2 : ℝ) ^ α = α * c ^ (α - 1) * (t - 2) := hslope.symm
      _ ≤ α * 1 * (t - 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcpow hα.1.le) (sub_nonneg.mpr ht)
      _ = α * (t - 2) := by ring

/-- For every $\alpha \in (0, 1)$, $\Gamma(1 + \alpha) < 1$. -/
theorem Gamma_add_one_lt_one {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) : Real.Gamma (1 + α) < 1 := by
  have h1α : 0 < 1 + α := by linarith [hα.1]
  let f₁ : ℝ → ℝ := fun t ↦ Real.exp (-t) * (α * t + (1 - α))
  let f₂ : ℝ → ℝ := fun t ↦ Real.exp (-t) * t ^ α
  have hint_exp : IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Ioi 0) := integrableOn_exp_neg_Ioi 0
  have hint_id : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * t) (Ioi 0) :=
    (Real.GammaIntegral_convergent (s := 2) two_pos).congr_fun
      (fun t _ ↦ by dsimp only; rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one])
      measurableSet_Ioi
  have hint₁ : IntegrableOn f₁ (Ioi 0) :=
    (IntegrableOn.add (hint_id.const_mul α) (hint_exp.const_mul (1 - α))).congr_fun
      (fun t _ ↦ by dsimp only [f₁, Pi.add_apply]; ring) measurableSet_Ioi
  have hint₂ : IntegrableOn f₂ (Ioi 0) :=
    (Real.GammaIntegral_convergent h1α).congr_fun
      (fun t _ ↦ by dsimp only [f₂]; rw [add_sub_cancel_left]) measurableSet_Ioi
  have hint_id_val : ∫ t in Ioi (0 : ℝ), Real.exp (-t) * t = 1 :=
    (setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]).trans
      ((Real.Gamma_eq_integral (s := 2) two_pos).symm.trans Real.Gamma_two)
  have hint₁_val : ∫ t in Ioi (0 : ℝ), f₁ t = 1 := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun t _ ↦ show f₁ t =
        α * (Real.exp (-t) * t) + (1 - α) * Real.exp (-t) by dsimp only [f₁]; ring),
      integral_add (hint_id.const_mul α) (hint_exp.const_mul (1 - α)),
      integral_const_mul, integral_const_mul, hint_id_val, integral_exp_neg_Ioi_zero]; ring
  have hint₂_val : ∫ t in Ioi (0 : ℝ), f₂ t = Real.Gamma (1 + α) :=
    (setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      dsimp only [f₂]; rw [add_sub_cancel_left]).symm.trans (Real.Gamma_eq_integral h1α).symm
  let g : ℝ → ℝ := fun t ↦ f₁ t - f₂ t
  have hg_int : IntegrableOn g (Ioi 0) := hint₁.sub hint₂
  have hg_nonneg : ∀ᵐ t ∂volume.restrict (Ioi 0), 0 ≤ g t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    dsimp only [g, f₁, f₂]; rw [← mul_sub]
    exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (rpow_le_linear_of_mem_Ioo hα ht.le))
  have hsub : Ioc (2 : ℝ) 3 ⊆ Ioi 0 := fun _ ht ↦ lt_trans two_pos ht.1
  have hmono := setIntegral_mono_set hg_int hg_nonneg (Eventually.of_forall hsub)
  let δ : ℝ := Real.exp (-3) * (1 + α - (2 : ℝ) ^ α)
  have hδ_pos : 0 < δ := mul_pos (Real.exp_pos _) (sub_pos.mpr (two_rpow_lt_one_add hα))
  have hg_Ioc : ∀ t ∈ Ioc (2 : ℝ) 3, δ ≤ g t := fun t ht ↦ by
    dsimp only [δ, g, f₁, f₂]; rw [← mul_sub]
    exact mul_le_mul (Real.exp_le_exp.mpr (by linarith [ht.2]))
      (by linarith [rpow_sub_two_rpow_le_mul hα ht.1.le])
      (sub_pos.mpr (two_rpow_lt_one_add hα)).le (Real.exp_pos _).le
  have h1 := setIntegral_mono_on (integrableOn_const (hs := by simp)) (hg_int.mono_set hsub)
    measurableSet_Ioc hg_Ioc
  rw [setIntegral_const, Real.volume_real_Ioc_of_le (by norm_num : (2 : ℝ) ≤ 3), smul_eq_mul] at h1
  have hdiff : ∫ t in Ioi (0 : ℝ), g t = 1 - Real.Gamma (1 + α) := by
    dsimp only [g]; rw [integral_sub hint₁ hint₂, hint₁_val, hint₂_val]
  linarith

/-! ### 2. Rabotnov Characteristic Polynomial $p_{n,m}(r)$ and Sectorial Simple Roots -/

/-- Characteristic polynomial $p_{n,m}(r) = r^n + \Gamma(1 + m / n) r^{n - m} + 1$ over $\mathbb{C}$
(`\label{G_m/n_def}`, `\label{p_n,m(r)_def}`). -/
noncomputable def rabotnovPoly (n m : ℕ) : ℂ[X] :=
  Polynomial.X ^ n + Polynomial.C (Real.Gamma (1 + (m : ℝ) / n) : ℂ) * Polynomial.X ^ (n - m) + 1

/-- Definitional unfolding of `rabotnovPoly`. -/
lemma rabotnovPoly_def (n m : ℕ) : rabotnovPoly n m = Polynomial.X ^ n +
    Polynomial.C (Real.Gamma (1 + (m : ℝ) / n) : ℂ) * Polynomial.X ^ (n - m) + 1 := rfl

/-- Evaluation of `rabotnovPoly n m` at $z \in \mathbb{C}$. -/
@[simp] theorem eval_rabotnovPoly (n m : ℕ) (z : ℂ) : (rabotnovPoly n m).eval z =
    z ^ n + (Real.Gamma (1 + (m : ℝ) / n) : ℂ) * z ^ (n - m) + 1 := by simp [rabotnovPoly_def]

/-- Complex conjugation symmetry of `rabotnovPoly n m`. -/
theorem eval_rabotnovPoly_conj (n m : ℕ) (z : ℂ) :
    (rabotnovPoly n m).eval (starRingEnd ℂ z) = starRingEnd ℂ ((rabotnovPoly n m).eval z) := by
  simp only [eval_rabotnovPoly, map_add, map_mul, map_pow, map_one, Complex.conj_ofReal]

private lemma degree_tail_rabotnovPoly_lt {n m : ℕ} (hm : 0 < m) (hmn : m < n) :
    (Polynomial.C (Real.Gamma (1 + (m : ℝ) / n) : ℂ) * Polynomial.X ^ (n - m) + 1).degree <
      (n : WithBot ℕ) := by
  refine (Polynomial.degree_add_le _ _).trans_lt (max_lt_iff.mpr ⟨?_, ?_⟩)
  · exact (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt
      (WithBot.coe_lt_coe.mpr (Nat.sub_lt (hm.trans hmn) hm))
  · rw [Polynomial.degree_one]; exact WithBot.coe_lt_coe.mpr (hm.trans hmn)

/-- For $0 < m < n$, `rabotnovPoly n m` is monic. -/
theorem monic_rabotnovPoly {n m : ℕ} (hm : 0 < m) (hmn : m < n) : (rabotnovPoly n m).Monic := by
  rw [rabotnovPoly_def, add_assoc]
  exact Polynomial.monic_X_pow_add (degree_tail_rabotnovPoly_lt hm hmn)

/-- For $0 < m < n$, `rabotnovPoly n m` has degree $n$. -/
theorem natDegree_rabotnovPoly {n m : ℕ} (hm : 0 < m) (hmn : m < n) :
    (rabotnovPoly n m).natDegree = n := by
  apply Polynomial.natDegree_eq_of_degree_eq_some
  rw [rabotnovPoly_def, add_assoc, Polynomial.degree_add_eq_left_of_degree_lt]
  · exact Polynomial.degree_X_pow n
  · rw [Polynomial.degree_X_pow]; exact degree_tail_rabotnovPoly_lt hm hmn

/-- Formal derivative of `rabotnovPoly n m` evaluated at $z \in \mathbb{C}$. -/
theorem eval_derivative_rabotnovPoly (n m : ℕ) (z : ℂ) :
    (Polynomial.derivative (rabotnovPoly n m)).eval z = (n : ℂ) * z ^ (n - 1) +
      (Real.Gamma (1 + (m : ℝ) / n) : ℂ) * ((n - m : ℕ) : ℂ) * z ^ (n - m - 1) := by
  rw [rabotnovPoly_def]
  simp only [Polynomial.derivative_add, Polynomial.derivative_X_pow, Polynomial.derivative_C_mul,
    Polynomial.derivative_one, add_zero, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_assoc]

/-- Complex conjugation symmetry of the derivative of `rabotnovPoly n m`. -/
theorem eval_derivative_rabotnovPoly_conj (n m : ℕ) (z : ℂ) :
    (Polynomial.derivative (rabotnovPoly n m)).eval (starRingEnd ℂ z) =
      starRingEnd ℂ ((Polynomial.derivative (rabotnovPoly n m)).eval z) := by
  simp only [eval_derivative_rabotnovPoly, map_add, map_mul, map_pow, map_natCast,
    Complex.conj_ofReal]

/-- Every complex root of `rabotnovPoly n m` (for $m < n$) is nonzero. -/
theorem ne_zero_of_eval_rabotnovPoly_eq_zero {n m : ℕ} (hmn : m < n) {z : ℂ}
    (hz : (rabotnovPoly n m).eval z = 0) : z ≠ 0 := by
  rintro rfl; simp [(Nat.zero_le m |>.trans_lt hmn).ne', (Nat.sub_pos_of_lt hmn).ne'] at hz

/-- For $0 < m < n$, `rabotnovPoly n m` and its derivative have no common complex root. -/
theorem eval_derivative_rabotnovPoly_ne_zero {n m : ℕ} (hm : 0 < m) (hmn : m < n) {z : ℂ}
    (hz : (rabotnovPoly n m).eval z = 0) :
    (Polynomial.derivative (rabotnovPoly n m)).eval z ≠ 0 := by
  intro hdz
  have hn_pos : 0 < n := hm.trans hmn
  have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hmn_real : (m : ℝ) < n := Nat.cast_lt.mpr hmn
  have hα_mem : (m : ℝ) / n ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos hm_real hn_real, (div_lt_one hn_real).mpr hmn_real⟩
  rw [eval_rabotnovPoly] at hz; rw [eval_derivative_rabotnovPoly] at hdz
  set γ : ℝ := Real.Gamma (1 + (m : ℝ) / n)
  have hγ_pos : 0 < γ := Gamma_add_one_pos (by linarith [hα_mem.1])
  have hγ_lt : γ < 1 := Gamma_add_one_lt_one hα_mem
  have hzderiv : (n : ℂ) * z ^ n + (γ : ℂ) * ((n : ℂ) - m) * z ^ (n - m) = 0 := by
    rw [show z ^ n = z * z ^ (n - 1) by rw [← pow_succ', Nat.sub_add_cancel hn_pos],
      show z ^ (n - m) = z * z ^ (n - m - 1) by
        rw [← pow_succ', Nat.sub_add_cancel (Nat.sub_pos_of_lt hmn)],
      ← Nat.cast_sub hmn.le]; linear_combination z * hdz
  have hm_c_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hn_c_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have hγz_nm : (γ : ℂ) * z ^ (n - m) = -(n : ℂ) / m := by
    rw [eq_div_iff hm_c_ne]; linear_combination (n : ℂ) * hz - hzderiv
  have hnorm_gt : 1 < ‖z‖ := by
    have hnorm_eq := congrArg norm hγz_nm
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hγ_pos.le, norm_pow, norm_div, norm_neg,
      Complex.norm_natCast, Complex.norm_natCast] at hnorm_eq
    have hgt1 : 1 < ‖z‖ ^ (n - m) := (mul_lt_mul_iff_right₀ hγ_pos).mp (by
      rw [hnorm_eq, mul_one]; exact hγ_lt.trans ((one_lt_div hm_real).mpr hmn_real))
    by_contra hle; push Not at hle; exact hgt1.not_ge (pow_le_one₀ (norm_nonneg z) hle)
  have hzm : z ^ m = -(γ : ℂ) * ((n : ℂ) - m) / n := by
    have hzn : z ^ n = ((n : ℂ) - m) / m := by
      rw [show z ^ n = -1 - (γ : ℂ) * z ^ (n - m) by linear_combination hz, hγz_nm]
      field_simp [hm_c_ne]; ring
    have hmul_eq : z ^ m * (-(n : ℂ) / m) = (γ : ℂ) * (((n : ℂ) - m) / m) := by
      rw [← hγz_nm, ← mul_assoc, mul_comm (z ^ m) (γ : ℂ), mul_assoc, ← pow_add,
        Nat.add_sub_cancel' hmn.le, hzn]
    rw [eq_div_iff hn_c_ne]
    have hclear := congrArg (· * (m : ℂ)) hmul_eq
    rw [mul_assoc, div_mul_cancel₀ _ hm_c_ne, mul_assoc, div_mul_cancel₀ _ hm_c_ne] at hclear
    linear_combination -hclear
  have hnorm_lt : ‖z‖ ^ m < 1 := by
    have hnorm_eq := congrArg norm hzm
    rw [norm_pow, show (n : ℂ) - m = (((n : ℝ) - m : ℝ) : ℂ) by push_cast; rfl,
      norm_div, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hγ_pos.le,
      Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hmn_real.le),
      Complex.norm_natCast] at hnorm_eq
    rw [hnorm_eq, div_lt_one hn_real]; nlinarith
  exact hnorm_lt.not_gt (one_lt_pow₀ hnorm_gt hm.ne')

/-- Unconditional separability of `rabotnovPoly n m` ($0 < m < n$). -/
theorem separable_rabotnovPoly {n m : ℕ} (hm : 0 < m) (hmn : m < n) :
    (rabotnovPoly n m).Separable := by
  classical
  by_contra hnsep
  rw [Polynomial.Separable, ← EuclideanDomain.gcd_isUnit_iff,
    Polynomial.isUnit_iff_degree_eq_zero] at hnsep
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root
    (EuclideanDomain.gcd (rabotnovPoly n m) (Polynomial.derivative (rabotnovPoly n m))) hnsep
  exact eval_derivative_rabotnovPoly_ne_zero hm hmn
    (Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (EuclideanDomain.gcd_dvd_left _ _) hz)
    (Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (EuclideanDomain.gcd_dvd_right _ _) hz)

private lemma re_pow_eq_norm_pow_mul_cos (z : ℂ) (k : ℕ) :
    (z ^ k).re = ‖z‖ ^ k * Real.cos ((k : ℝ) * z.arg) := by
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
  rw [mul_pow, ← Complex.ofReal_pow, Complex.re_ofReal_mul, ← Complex.exp_nat_mul,
    show (k : ℂ) * ((z.arg : ℂ) * Complex.I) = (((k : ℝ) * z.arg : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_re,
    Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero]

/-- Sectorial bound $|\arg(-z)| < (1 - \frac{1}{2n})\pi$ on every root of `rabotnovPoly n m`. -/
theorem abs_arg_neg_lt_of_eval_rabotnovPoly_eq_zero {n m : ℕ} (hm : 0 < m) (hmn : m < n)
    {z : ℂ} (hz : (rabotnovPoly n m).eval z = 0) :
    |(-z).arg| < (1 - 1 / (2 * (n : ℝ))) * Real.pi := by
  have hn_pos : 0 < n := hm.trans hmn
  have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn_pos
  have hz_ne : z ≠ 0 := ne_zero_of_eval_rabotnovPoly_eq_zero hmn hz
  by_contra hge; push Not at hge
  have hge' : Real.pi - Real.pi / (2 * n) ≤ |(-z).arg| := by
    linarith [show (1 - 1 / (2 * (n : ℝ))) * Real.pi = Real.pi - Real.pi / (2 * n) by ring]
  have harg_le : |z.arg| ≤ Real.pi / (2 * n) := by
    have hcoeff_pos : 0 < 1 - 1 / (2 * (n : ℝ)) :=
      sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
    rcases lt_trichotomy z.im 0 with him | him | him
    · have habs_neg : |(-z).arg| = z.arg + Real.pi := by
        rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg him,
          abs_of_nonneg (by linarith [Complex.neg_pi_lt_arg z])]
      rw [abs_of_neg (Complex.arg_neg_iff.mpr him)]; linarith
    · have hz_re_eq : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [him])
      rcases lt_trichotomy z.re 0 with hre | hre | hre
      · have hneg_re : -z = ((-z.re : ℝ) : ℂ) := by push_cast; rw [← hz_re_eq]
        rw [hneg_re, Complex.arg_ofReal_of_nonneg (by linarith), abs_zero] at hge
        linarith [mul_pos hcoeff_pos Real.pi_pos]
      · exact False.elim (hz_ne (by rw [hz_re_eq, hre, Complex.ofReal_zero]))
      · rw [hz_re_eq, Complex.arg_ofReal_of_nonneg hre.le, abs_zero]; positivity
    · have habs_neg : |(-z).arg| = Real.pi - z.arg := by
        rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos him,
          abs_of_nonpos (by linarith [Complex.arg_le_pi z])]; ring
      rw [abs_of_nonneg (Complex.arg_nonneg_iff.mpr him.le)]; linarith
  have hre_nonneg : ∀ k : ℕ, k ≤ n → 0 ≤ (z ^ k).re := fun k hk ↦ by
    rw [re_pow_eq_norm_pow_mul_cos]
    refine mul_nonneg (pow_nonneg (norm_nonneg z) k) (Real.cos_nonneg_of_mem_Icc ?_)
    rw [mem_Icc, ← abs_le, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
    exact (mul_le_mul (Nat.cast_le.mpr hk) harg_le (abs_nonneg _) hn_real.le).trans_eq
      (by field_simp [hn_real.ne'])
  have hmn_nn : (0 : ℝ) ≤ (m : ℝ) / n := by positivity
  have hγ_pos := Gamma_add_one_pos (by linarith : -1 < (m : ℝ) / n)
  have hre_eval : 0 = ((rabotnovPoly n m).eval z).re := by rw [hz, Complex.zero_re]
  rw [eval_rabotnovPoly, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul,
    Complex.one_re] at hre_eval
  linarith [hre_nonneg n le_rfl, mul_nonneg hγ_pos.le (hre_nonneg (n - m) (Nat.sub_le n m))]

/-! ### 3. Root Enumerations, Partial Fractions, and Power Moment Identities -/

/-- Injective enumeration $r : \mathrm{Fin}\,n \to \mathbb{C}$ of all $n$ roots of a monic
degree-$n$ polynomial $P \in \mathbb{C}[X]$. -/
def IsRootEnumeration (P : ℂ[X]) (n : ℕ) (r : Fin n → ℂ) : Prop :=
  Function.Injective r ∧ P.Monic ∧ P.natDegree = n ∧ ∀ k, P.eval (r k) = 0

/-- Definitional unfolding of `IsRootEnumeration`. -/
lemma isRootEnumeration_def (P : ℂ[X]) (n : ℕ) (r : Fin n → ℂ) : IsRootEnumeration P n r =
    (Function.Injective r ∧ P.Monic ∧ P.natDegree = n ∧ ∀ k, P.eval (r k) = 0) := rfl

/-- Characterization of `IsRootEnumeration`. -/
@[simp] theorem isRootEnumeration_iff {P : ℂ[X]} {n : ℕ} {r : Fin n → ℂ} :
    IsRootEnumeration P n r ↔
      Function.Injective r ∧ P.Monic ∧ P.natDegree = n ∧ ∀ k, P.eval (r k) = 0 := Iff.rfl

/-- For $0 < m < n$, the distinct root finset of `rabotnovPoly n m` has cardinality $n$. -/
theorem card_roots_toFinset_rabotnovPoly {n m : ℕ} [DecidableEq ℂ] (hm : 0 < m) (hmn : m < n) :
    (rabotnovPoly n m).roots.toFinset.card = n := by
  rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots (separable_rabotnovPoly hm hmn)),
    IsAlgClosed.card_roots_eq_natDegree, natDegree_rabotnovPoly hm hmn]

/-- Canonical enumeration `Fin n → ℂ` of the $n$ distinct complex roots of `rabotnovPoly n m`. -/
noncomputable def rabotnovRoots {n m : ℕ} (hm : 0 < m) (hmn : m < n) : Fin n → ℂ :=
  let _ : DecidableEq ℂ := Classical.decEq ℂ
  fun k ↦ (((rabotnovPoly n m).roots.toFinset.equivFinOfCardEq
    (card_roots_toFinset_rabotnovPoly hm hmn)).symm k : ℂ)

/-- `rabotnovRoots hm hmn` is a valid `IsRootEnumeration` of `rabotnovPoly n m`. -/
theorem isRootEnumeration_rabotnovRoots {n m : ℕ} (hm : 0 < m) (hmn : m < n) :
    IsRootEnumeration (rabotnovPoly n m) n (rabotnovRoots hm hmn) := by
  let _ : DecidableEq ℂ := Classical.decEq ℂ
  refine ⟨fun i j hij ↦ ?_, monic_rabotnovPoly hm hmn, natDegree_rabotnovPoly hm hmn, fun k ↦ ?_⟩
  · exact ((rabotnovPoly n m).roots.toFinset.equivFinOfCardEq
      (card_roots_toFinset_rabotnovPoly hm hmn)).symm.injective (Subtype.ext hij)
  · have hmem : rabotnovRoots hm hmn k ∈ (rabotnovPoly n m).roots.toFinset :=
      (((rabotnovPoly n m).roots.toFinset.equivFinOfCardEq
        (card_roots_toFinset_rabotnovPoly hm hmn)).symm k).2
    rwa [Multiset.mem_toFinset, Polynomial.mem_roots (monic_rabotnovPoly hm hmn).ne_zero] at hmem

/-- Linear-factor product $P(X) = \prod_{k=0}^{n-1} (X - r_k)$ for `IsRootEnumeration P n r`. -/
theorem eq_prod_X_sub_C_of_isRootEnumeration {P : ℂ[X]} {n : ℕ} {r : Fin n → ℂ}
    (hr : IsRootEnumeration P n r) : P = ∏ k : Fin n, (Polynomial.X - Polynomial.C (r k)) := by
  rcases hr with ⟨hinj, hmonic, hdeg, hroots⟩
  let Q : ℂ[X] := ∏ k : Fin n, (Polynomial.X - Polynomial.C (r k))
  have hQ_monic : Q.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  have hdeg_P : P.degree = (n : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hmonic.ne_zero, hdeg]
  have hdeg_Q : Q.degree = (n : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hQ_monic.ne_zero,
      Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]; simp
  refine Polynomial.eq_of_degree_le_of_eval_index_eq Finset.univ hinj.injOn
    (by rw [hdeg_P, Finset.card_univ, Fintype.card_fin])
    (hdeg_P.trans hdeg_Q.symm) (hmonic.leadingCoeff.trans hQ_monic.leadingCoeff.symm) fun k _ ↦ ?_
  rw [hroots k, Polynomial.eval_prod]
  exact (Finset.prod_eq_zero (Finset.mem_univ k) (by simp)).symm

/-- Any two root enumerations of the same polynomial differ by a permutation of `Fin n`. -/
theorem exists_equiv_of_isRootEnumeration {P : ℂ[X]} {n : ℕ} {r r' : Fin n → ℂ}
    (hr : IsRootEnumeration P n r) (hr' : IsRootEnumeration P n r') :
    ∃ σ : Fin n ≃ Fin n, ∀ k, r' k = r (σ k) := by
  have hex : ∀ k : Fin n, ∃ i : Fin n, r' k = r i := fun k ↦ by
    have h0 : (∏ i : Fin n, (Polynomial.X - Polynomial.C (r i))).eval (r' k) = 0 := by
      rw [← eq_prod_X_sub_C_of_isRootEnumeration hr]; exact hr'.2.2.2 k
    rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at h0
    obtain ⟨i, _, hi⟩ := h0; exact ⟨i, sub_eq_zero.mp (by simpa using hi)⟩
  choose f hf using hex
  have hf_inj : Function.Injective f := fun k₁ k₂ hk ↦
    hr'.1 ((hf k₁).trans ((congrArg r hk).trans (hf k₂).symm))
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj), fun k ↦ hf k⟩

/-- Derivative at a root $P'(r_k) = \prod_{j \ne k} (r_k - r_j)$ for `IsRootEnumeration P n r`. -/
theorem eval_derivative_of_isRootEnumeration {P : ℂ[X]} {n : ℕ} {r : Fin n → ℂ}
    (hr : IsRootEnumeration P n r) (k : Fin n) :
    (Polynomial.derivative P).eval (r k) = ∏ j ∈ Finset.univ.erase k, (r k - r j) := by
  have hP := eq_prod_X_sub_C_of_isRootEnumeration hr
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)] at hP
  rw [hP, Polynomial.derivative_mul, Polynomial.derivative_X_sub_C, one_mul, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self,
    zero_mul, add_zero, Polynomial.eval_prod]
  exact Finset.prod_congr rfl fun _ _ ↦ by simp

/-- Every root $r_k$ in an `IsRootEnumeration P n r` is a simple root ($P'(r_k) \ne 0$). -/
theorem eval_derivative_ne_zero_of_isRootEnumeration {P : ℂ[X]} {n : ℕ} {r : Fin n → ℂ}
    (hr : IsRootEnumeration P n r) (k : Fin n) : (Polynomial.derivative P).eval (r k) ≠ 0 := by
  rw [eval_derivative_of_isRootEnumeration hr k, Finset.prod_ne_zero_iff]
  exact fun _ hj ↦ sub_ne_zero.mpr (hr.1.ne (Finset.ne_of_mem_erase hj).symm)

/-- Partial-fraction expansion $\frac{1}{P(z)} = \sum_{k=0}^{n-1} \frac{1}{P'(r_k)(z - r_k)}$
(`\label{1/p_result}`, Eq. 40). -/
theorem inv_eval_eq_sum_of_isRootEnumeration {P : ℂ[X]} {n : ℕ} {r : Fin n → ℂ} (hn : 0 < n)
    (hr : IsRootEnumeration P n r) {z : ℂ} (hz : ∀ k, z ≠ r k) :
    1 / P.eval z = ∑ k : Fin n, 1 / ((Polynomial.derivative P).eval (r k) * (z - r k)) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have heval : (∑ k : Fin n, (Lagrange.basis Finset.univ r k).eval z) = 1 := by
    rw [← Polynomial.eval_finsetSum, Lagrange.sum_basis hr.1.injOn Finset.univ_nonempty,
      Polynomial.eval_one]
  have hPz_prod : P.eval z = ∏ j : Fin n, (z - r j) := by
    conv_lhs => rw [eq_prod_X_sub_C_of_isRootEnumeration hr]
    rw [Polynomial.eval_prod]; exact Finset.prod_congr rfl fun _ _ ↦ by simp
  have hPz_ne : P.eval z ≠ 0 := by
    rw [hPz_prod, Finset.prod_ne_zero_iff]; exact fun j _ ↦ sub_ne_zero.mpr (hz j)
  have hterm : ∀ k : Fin n, (Lagrange.basis Finset.univ r k).eval z =
      P.eval z * (1 / ((Polynomial.derivative P).eval (r k) * (z - r k))) := fun k ↦ by
    have hzk_ne : z - r k ≠ 0 := sub_ne_zero.mpr (hz k)
    have hd_ne := eval_derivative_ne_zero_of_isRootEnumeration hr k
    rw [Lagrange.basis, Polynomial.eval_prod, show P.eval z =
        (z - r k) * ∏ j ∈ Finset.univ.erase k, (z - r j) by
      rw [hPz_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]]
    have hfac : (∏ j ∈ Finset.univ.erase k, (Lagrange.basisDivisor (r k) (r j)).eval z) =
        (∏ j ∈ Finset.univ.erase k, (r k - r j))⁻¹ * ∏ j ∈ Finset.univ.erase k, (z - r j) := by
      rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun _ _ ↦ by simp [Lagrange.basisDivisor]
    rw [hfac, ← eval_derivative_of_isRootEnumeration hr k]; field_simp [hzk_ne, hd_ne]
  simp_rw [hterm, ← Finset.mul_sum] at heval
  rw [div_eq_iff hPz_ne, mul_comm]; exact heval.symm

/-- Euler–Lagrange power moment identity: for $j < n$,
$\sum_{k=0}^{n-1} \frac{r_k^j}{P'(r_k)} = \delta_{j, n-1}$. -/
theorem sum_pow_div_derivative_of_isRootEnumeration {P : ℂ[X]} {n : ℕ} {r : Fin n → ℂ}
    (hr : IsRootEnumeration P n r) {j : ℕ} (hj : j < n) :
    ∑ k : Fin n, (r k) ^ j / (Polynomial.derivative P).eval (r k) =
      if j = n - 1 then 1 else 0 := by
  have hdeg :
      (Polynomial.X ^ j : ℂ[X]).degree < ((Finset.univ : Finset (Fin n)).card : WithBot ℕ) := by
    rw [Polynomial.degree_X_pow, Finset.card_univ, Fintype.card_fin]
    exact WithBot.coe_lt_coe.mpr hj
  have hlag := Lagrange.coeff_eq_sum hr.1.injOn hdeg
  rw [Finset.card_univ, Fintype.card_fin, Polynomial.coeff_X_pow] at hlag
  simp only [eq_comm (a := n - 1) (b := j)] at hlag; rw [hlag]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [Polynomial.eval_X_pow, eval_derivative_of_isRootEnumeration hr k]

/-- Vanishing lower moments $\sum_{k=0}^{n-1} \frac{r_k^j}{P'(r_k)} = 0$ for $j + 1 < n$. -/
theorem sum_pow_div_derivative_eq_zero {P : ℂ[X]} {n : ℕ} {r : Fin n → ℂ}
    (hr : IsRootEnumeration P n r) {j : ℕ} (hj : j + 1 < n) :
    ∑ k : Fin n, (r k) ^ j / (Polynomial.derivative P).eval (r k) = 0 := by
  rw [sum_pow_div_derivative_of_isRootEnumeration hr (by omega)]; simp [show j ≠ n - 1 by omega]

/-- Top sub-degree moment $\sum_{k=0}^{n-1} \frac{r_k^{n - 1}}{P'(r_k)} = 1$ for $0 < n$. -/
theorem sum_pow_pred_div_derivative_eq_one {P : ℂ[X]} {n : ℕ} {r : Fin n → ℂ} (hn : 0 < n)
    (hr : IsRootEnumeration P n r) :
    ∑ k : Fin n, (r k) ^ (n - 1) / (Polynomial.derivative P).eval (r k) = 1 := by
  simp [sum_pow_div_derivative_of_isRootEnumeration hr (Nat.sub_lt hn zero_lt_one)]

/-- Vanishing intermediate moments $\sum_{k=0}^{n-1} \frac{r_k^j}{p_{n,m}'(r_k)} = 0$ for
$n \le j < n + m - 1$ on the roots of `rabotnovPoly n m`. -/
theorem sum_pow_div_derivative_rabotnovPoly_eq_zero {n m : ℕ} {r : Fin n → ℂ} (hmn : m < n)
    (hr : IsRootEnumeration (rabotnovPoly n m) n r) {j : ℕ} (hjn : n ≤ j) (hj : j < n + m - 1) :
    ∑ k : Fin n, (r k) ^ j / (Polynomial.derivative (rabotnovPoly n m)).eval (r k) = 0 := by
  set γ : ℂ := (Real.Gamma (1 + (m : ℝ) / n) : ℂ)
  let d (k : Fin n) : ℂ := (Polynomial.derivative (rabotnovPoly n m)).eval (r k)
  have hterm : ∀ k : Fin n, (r k) ^ j / d k =
      -γ * ((r k) ^ (j - m) / d k) - (r k) ^ (j - n) / d k := fun k ↦ by
    have hroot := hr.2.2.2 k; rw [eval_rabotnovPoly] at hroot
    have hzn : (r k) ^ n = -γ * (r k) ^ (n - m) - 1 := by linear_combination hroot
    have hj_split : (r k) ^ j = (r k) ^ (j - n) * (r k) ^ n := by
      rw [← pow_add, Nat.sub_add_cancel hjn]
    have hjm_split : (r k) ^ (j - n) * (r k) ^ (n - m) = (r k) ^ (j - m) := by
      rw [← pow_add, show j - n + (n - m) = j - m by omega]
    rw [hj_split, hzn]; linear_combination -γ * hjm_split / d k
  change ∑ k : Fin n, (r k) ^ j / d k = 0
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]; dsimp only [d]
  rw [sum_pow_div_derivative_eq_zero hr (j := j - m) (by omega),
    sum_pow_div_derivative_eq_zero hr (j := j - n) (by omega), mul_zero, sub_zero]

/-- First non-vanishing higher moment $\sum_{k=0}^{n-1} \frac{r_k^{n + m - 1}}{p_{n,m}'(r_k)} =
-\Gamma(1 + m/n)$ for $0 < m < n$. -/
theorem sum_pow_div_derivative_rabotnovPoly_top {n m : ℕ} {r : Fin n → ℂ} (hm : 0 < m)
    (hmn : m < n) (hr : IsRootEnumeration (rabotnovPoly n m) n r) :
    ∑ k : Fin n, (r k) ^ (n + m - 1) / (Polynomial.derivative (rabotnovPoly n m)).eval (r k) =
      -(Real.Gamma (1 + (m : ℝ) / n) : ℂ) := by
  set γ : ℂ := (Real.Gamma (1 + (m : ℝ) / n) : ℂ)
  let d (k : Fin n) : ℂ := (Polynomial.derivative (rabotnovPoly n m)).eval (r k)
  have hterm : ∀ k : Fin n, (r k) ^ (n + m - 1) / d k =
      -γ * ((r k) ^ (n - 1) / d k) - (r k) ^ (m - 1) / d k := fun k ↦ by
    have hroot := hr.2.2.2 k; rw [eval_rabotnovPoly] at hroot
    have hzn : (r k) ^ n = -γ * (r k) ^ (n - m) - 1 := by linear_combination hroot
    have hj_split : (r k) ^ (n + m - 1) = (r k) ^ (m - 1) * (r k) ^ n := by
      rw [← pow_add, show m - 1 + n = n + m - 1 by omega]
    have hnm_split : (r k) ^ (m - 1) * (r k) ^ (n - m) = (r k) ^ (n - 1) := by
      rw [← pow_add, show m - 1 + (n - m) = n - 1 by omega]
    rw [hj_split, hzn]; linear_combination -γ * hnm_split / d k
  change ∑ k : Fin n, (r k) ^ (n + m - 1) / d k = -γ
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]; dsimp only [d]
  rw [sum_pow_pred_div_derivative_eq_one (hm.trans hmn) hr,
    sum_pow_div_derivative_eq_zero hr (j := m - 1) (by omega), mul_one, sub_zero]

/-- First negative moment $\sum_{k=0}^{n-1} \frac{r_k^{-1}}{p_{n,m}'(r_k)} = -1$ for $m < n$. -/
theorem sum_inv_div_derivative_rabotnovPoly {n m : ℕ} {r : Fin n → ℂ} (hmn : m < n)
    (hr : IsRootEnumeration (rabotnovPoly n m) n r) :
    ∑ k : Fin n, (r k)⁻¹ / (Polynomial.derivative (rabotnovPoly n m)).eval (r k) = -1 := by
  have hn : 0 < n := (Nat.zero_le m).trans_lt hmn
  have hz0 : ∀ k : Fin n, (0 : ℂ) ≠ r k := fun k hk ↦
    ne_zero_of_eval_rabotnovPoly_eq_zero hmn (hr.2.2.2 k) hk.symm
  have hpf := inv_eval_eq_sum_of_isRootEnumeration hn hr hz0
  rw [show (rabotnovPoly n m).eval 0 = 1 by simp [hn.ne', (Nat.sub_pos_of_lt hmn).ne'],
    div_one] at hpf
  have hterm : ∀ k : Fin n, (r k)⁻¹ / (Polynomial.derivative (rabotnovPoly n m)).eval (r k) =
      -(1 / ((Polynomial.derivative (rabotnovPoly n m)).eval (r k) * (0 - r k))) := fun k ↦ by
    have hrk := ne_zero_of_eval_rabotnovPoly_eq_zero hmn (hr.2.2.2 k)
    field_simp [hrk, eval_derivative_ne_zero_of_isRootEnumeration hr k]; ring
  simp_rw [hterm, Finset.sum_neg_distrib, ← hpf]

/-- Vanishing negative moments $\sum_{k=0}^{n-1} \frac{r_k^{-j}}{p_{n,m}'(r_k)} = 0$ for
$2 \le j \le n - m$. -/
theorem sum_inv_pow_div_derivative_rabotnovPoly_eq_zero {n m : ℕ} {r : Fin n → ℂ} (hmn : m < n)
    (hr : IsRootEnumeration (rabotnovPoly n m) n r) {j : ℕ} (hj2 : 2 ≤ j) (hj : j ≤ n - m) :
    ∑ k : Fin n, ((r k) ^ j)⁻¹ / (Polynomial.derivative (rabotnovPoly n m)).eval (r k) = 0 := by
  set γ : ℂ := (Real.Gamma (1 + (m : ℝ) / n) : ℂ)
  let d (k : Fin n) : ℂ := (Polynomial.derivative (rabotnovPoly n m)).eval (r k)
  have hterm : ∀ k : Fin n, ((r k) ^ j)⁻¹ / d k =
      -((r k) ^ (n - j) / d k) - γ * ((r k) ^ (n - m - j) / d k) := fun k ↦ by
    have hrkj := pow_ne_zero j (ne_zero_of_eval_rabotnovPoly_eq_zero hmn (hr.2.2.2 k))
    have hroot := hr.2.2.2 k; rw [eval_rabotnovPoly] at hroot
    have hinv : ((r k) ^ j)⁻¹ = -(r k) ^ (n - j) - γ * (r k) ^ (n - m - j) := by
      apply mul_right_cancel₀ hrkj
      rw [inv_mul_cancel₀ hrkj, sub_mul, neg_mul, mul_assoc, ← pow_add,
        Nat.sub_add_cancel (by omega), ← pow_add, Nat.sub_add_cancel hj]
      linear_combination hroot
    rw [hinv]; ring
  change ∑ k : Fin n, ((r k) ^ j)⁻¹ / d k = 0
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]; dsimp only [d]
  rw [sum_pow_div_derivative_eq_zero hr (j := n - j) (by omega),
    sum_pow_div_derivative_eq_zero hr (j := n - m - j) (by omega), neg_zero, mul_zero, sub_zero]

/-- Leading asymptotic negative moment
$\sum_{k=0}^{n-1} \frac{r_k^{-(n - m + 1)}}{p_{n,m}'(r_k)} = \Gamma(1 + m/n)$ for $0 < m < n$. -/
theorem sum_inv_pow_div_derivative_rabotnovPoly_lead {n m : ℕ} {r : Fin n → ℂ} (hm : 0 < m)
    (hmn : m < n) (hr : IsRootEnumeration (rabotnovPoly n m) n r) :
    ∑ k : Fin n, ((r k) ^ (n - m + 1))⁻¹ / (Polynomial.derivative (rabotnovPoly n m)).eval (r k) =
      (Real.Gamma (1 + (m : ℝ) / n) : ℂ) := by
  set γ : ℂ := (Real.Gamma (1 + (m : ℝ) / n) : ℂ)
  let d (k : Fin n) : ℂ := (Polynomial.derivative (rabotnovPoly n m)).eval (r k)
  have hterm : ∀ k : Fin n, ((r k) ^ (n - m + 1))⁻¹ / d k =
      -((r k) ^ (m - 1) / d k) - γ * ((r k)⁻¹ / d k) := fun k ↦ by
    have hrk := ne_zero_of_eval_rabotnovPoly_eq_zero hmn (hr.2.2.2 k)
    have hrkj : (r k) ^ (n - m + 1) ≠ 0 := pow_ne_zero _ hrk
    have hroot := hr.2.2.2 k; rw [eval_rabotnovPoly] at hroot
    have hp2 : (r k)⁻¹ * (r k) ^ (n - m + 1) = (r k) ^ (n - m) := by
      rw [pow_succ, ← mul_assoc, mul_comm (r k)⁻¹, mul_assoc, inv_mul_cancel₀ hrk, mul_one]
    have hinv : ((r k) ^ (n - m + 1))⁻¹ = -(r k) ^ (m - 1) - γ * (r k)⁻¹ := by
      apply mul_right_cancel₀ hrkj
      rw [inv_mul_cancel₀ hrkj, sub_mul, neg_mul, mul_assoc, ← pow_add,
        show m - 1 + (n - m + 1) = n by omega, hp2]; linear_combination hroot
    rw [hinv]; ring
  change ∑ k : Fin n, ((r k) ^ (n - m + 1))⁻¹ / d k = γ
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]; dsimp only [d]
  rw [sum_pow_div_derivative_eq_zero hr (j := m - 1) (by omega),
    sum_inv_div_derivative_rabotnovPoly hmn hr]; ring

/-! ### 4. Laplace Transform, Auxiliary $f_{m/n}(t)$, Scaling, and Rational $G_{m/n}(t)$ -/

/-- Rationalized Laplace-domain relaxation modulus $\tilde{G}_{m/n}(r) = \mu \tau / p_{n,m}(r)$ in
the variable $r = (s \tau)^{1/n}$ (`\label{G_m/n_def}`, Eq. 39). -/
noncomputable def rabotnovLaplaceInR (μ τ : ℝ) (n m : ℕ) (r : ℂ) : ℂ :=
  ((μ * τ : ℝ) : ℂ) / (rabotnovPoly n m).eval r

/-- Definitional unfolding of `rabotnovLaplaceInR`. -/
lemma rabotnovLaplaceInR_def (μ τ : ℝ) (n m : ℕ) (r : ℂ) :
    rabotnovLaplaceInR μ τ n m r = ((μ * τ : ℝ) : ℂ) / (rabotnovPoly n m).eval r := rfl

/-- Change-of-variables bridge $r = (s \tau)^{1/n}$ (`\label{G_m/n_def}`). -/
theorem complexAndradeRelaxationLaplace_eq_rabotnovLaplaceInR (μ : ℝ) {τ s : ℝ} (hτ : 0 < τ)
    (hs : 0 < s) {n m : ℕ} (hn : 0 < n) (hmn : m ≤ n) :
    complexAndradeRelaxationLaplace μ τ ((m : ℝ) / n) (s : ℂ) =
      rabotnovLaplaceInR μ τ n m (((s * τ) ^ (1 / (n : ℝ)) : ℝ) : ℂ) := by
  rw [complexAndradeRelaxationLaplace_def, rabotnovLaplaceInR_def, eval_rabotnovPoly]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hst_pos : 0 < s * τ := mul_pos hs hτ
  have hpow_n : ((((s * τ) ^ (1 / (n : ℝ)) : ℝ) : ℂ)) ^ n = (s : ℂ) * τ := by
    rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul hst_pos.le,
      one_div_mul_cancel hn_ne, Real.rpow_one, Complex.ofReal_mul]
  have hpow_nm : ((((s * τ) ^ (1 / (n : ℝ)) : ℝ) : ℂ)) ^ (n - m) =
      ((s : ℂ) * τ) ^ (1 - (((m : ℝ) / n : ℝ) : ℂ)) := by
    rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul hst_pos.le, Nat.cast_sub hmn,
      show 1 / (n : ℝ) * ((n : ℝ) - m) = 1 - (m : ℝ) / n by field_simp [hn_ne],
      ← Complex.ofReal_mul, show (1 : ℂ) - (((m : ℝ) / n : ℝ) : ℂ) =
        ((1 - (m : ℝ) / n : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_cpow hst_pos.le]
  rw [hpow_n, hpow_nm, add_comm ((m : ℝ) / n) 1]

/-- Partial-fraction expansion of $\tilde{G}_{m/n}(r)$ in $r$ (`\label{G_m/n_p}`, Eq. 41). -/
theorem rabotnovLaplaceInR_eq_sum (μ τ : ℝ) {n m : ℕ} (hn : 0 < n) {r : Fin n → ℂ}
    (hr : IsRootEnumeration (rabotnovPoly n m) n r) {z : ℂ} (hz : ∀ k, z ≠ r k) :
    rabotnovLaplaceInR μ τ n m z = ((μ * τ : ℝ) : ℂ) * ∑ k : Fin n,
      1 / ((Polynomial.derivative (rabotnovPoly n m)).eval (r k) * (z - r k)) := by
  rw [rabotnovLaplaceInR_def, div_eq_mul_one_div, inv_eval_eq_sum_of_isRootEnumeration hn hr hz]

/-- Partial-fraction expansion of $\tilde{G}_{m/n}(s)$ in $s$ (`\label{G_m/n_s}`, Eq. 42). -/
theorem complexAndradeRelaxationLaplace_eq_sum (μ : ℝ) {τ s : ℝ} (hτ : 0 < τ) (hs : 0 < s)
    {n m : ℕ} (hm : 0 < m) (hmn : m < n) {r : Fin n → ℂ}
    (hr : IsRootEnumeration (rabotnovPoly n m) n r) :
    complexAndradeRelaxationLaplace μ τ ((m : ℝ) / n) (s : ℂ) = ((μ * τ : ℝ) : ℂ) * ∑ k : Fin n,
      1 / ((Polynomial.derivative (rabotnovPoly n m)).eval (r k) *
        ((s : ℂ) ^ (1 / (n : ℂ)) * (τ : ℂ) ^ (1 / (n : ℂ)) - r k)) := by
  have hn : 0 < n := hm.trans hmn
  set u : ℝ := (s * τ) ^ (1 / (n : ℝ))
  have hu_pos : 0 < u := Real.rpow_pos_of_pos (mul_pos hs hτ) _
  have hu_eq : (u : ℂ) = (s : ℂ) ^ (1 / (n : ℂ)) * (τ : ℂ) ^ (1 / (n : ℂ)) := by
    dsimp only [u]; rw [Real.mul_rpow hs.le hτ.le, Complex.ofReal_mul, Complex.ofReal_cpow hs.le,
      Complex.ofReal_cpow hτ.le]; push_cast; rfl
  have hu_ne : ∀ k : Fin n, (u : ℂ) ≠ r k := fun k hk ↦ by
    have h0 := hr.2.2.2 k; rw [← hk, eval_rabotnovPoly] at h0
    have hmn_nn : (0 : ℝ) ≤ (m : ℝ) / n := by positivity
    have hγ : 0 < Real.Gamma (1 + (m : ℝ) / n) := Gamma_add_one_pos (by linarith)
    have hpos : 0 < u ^ n + Real.Gamma (1 + (m : ℝ) / n) * u ^ (n - m) + 1 := by positivity
    have hcast : ((u : ℂ) ^ n + (Real.Gamma (1 + (m : ℝ) / n) : ℂ) * (u : ℂ) ^ (n - m) + 1).re =
        u ^ n + Real.Gamma (1 + (m : ℝ) / n) * u ^ (n - m) + 1 := by simp [← Complex.ofReal_pow]
    linarith [show 0 = u ^ n + Real.Gamma (1 + (m : ℝ) / n) * u ^ (n - m) + 1 by
      rw [← hcast, h0, Complex.zero_re]]
  rw [complexAndradeRelaxationLaplace_eq_rabotnovLaplaceInR μ hτ hs hn hmn.le,
    rabotnovLaplaceInR_eq_sum μ τ hn hr hu_ne, hu_eq]

/-- Unilateral Laplace transform $\mathcal{L}[t^{\nu - 1} E_{\mu, \nu}(a t^\mu)](s) =
\frac{s^{\mu - \nu}}{s^\mu - a}$ for $\mu > 0$, $\mathrm{Re}(\nu) > 0$, $s > 0$, $\|a\| < s^\mu$
(`\label{L-1->ML}`, Eq. 44). -/
theorem oneSidedLaplace_cpow_mul_mittagLeffler {μ_p : ℝ} {ν a : ℂ} (hμ : 0 < μ_p)
    (hν : 0 < ν.re) {s : ℝ} (hs : 0 < s) (ha : ‖a‖ < s ^ μ_p) :
    PaleyWiener.oneSidedLaplace (fun t : ℝ ↦
        (t : ℂ) ^ (ν - 1) * Complex.mittagLeffler (μ_p : ℂ) ν (a * (t : ℂ) ^ (μ_p : ℂ))) (s : ℂ) =
      (s : ℂ) ^ ((μ_p : ℂ) - ν) / ((s : ℂ) ^ (μ_p : ℂ) - a) := by
  have hfun : (fun t : ℝ ↦
      (t : ℂ) ^ (ν - 1) * Complex.mittagLeffler (μ_p : ℂ) ν (a * (t : ℂ) ^ (μ_p : ℂ))) =
      Complex.prabhakarKernel (μ_p : ℂ) ν a 1 := by
    ext t; rw [Complex.prabhakarKernel_def, Complex.prabhakar_one_gamma]
  have hdom : ‖a * (s : ℂ) ^ (-(μ_p : ℂ))‖ < 1 := by
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hs, Complex.neg_re, Complex.ofReal_re,
      Real.rpow_neg hs.le, ← div_eq_mul_inv, div_lt_one (Real.rpow_pos_of_pos hs μ_p)]; exact ha
  rw [hfun, PaleyWiener.oneSidedLaplace_prabhakarKernel_of_pos_real hμ hν hs hdom,
    Complex.cpow_neg_one]
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hden_ne : (s : ℂ) ^ (μ_p : ℂ) - a ≠ 0 := sub_ne_zero.mpr fun heq ↦ by
    have hnorm := congrArg norm heq
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hs, Complex.ofReal_re] at hnorm; linarith
  have hmul1 : (s : ℂ) ^ (μ_p : ℂ) * (s : ℂ) ^ (-ν) = (s : ℂ) ^ ((μ_p : ℂ) - ν) := by
    rw [← Complex.cpow_add _ _ hs_ne, sub_eq_add_neg]
  have hmul2 : (s : ℂ) ^ (μ_p : ℂ) * (1 - a * (s : ℂ) ^ (-(μ_p : ℂ))) =
      (s : ℂ) ^ (μ_p : ℂ) - a := by
    have hcancel : (s : ℂ) ^ (μ_p : ℂ) * (s : ℂ) ^ (-(μ_p : ℂ)) = 1 := by
      rw [← Complex.cpow_add _ _ hs_ne, add_neg_cancel, Complex.cpow_zero]
    linear_combination -a * hcancel
  have h1_ne : 1 - a * (s : ℂ) ^ (-(μ_p : ℂ)) ≠ 0 :=
    fun h0 ↦ hden_ne (by rw [← hmul2, h0, mul_zero])
  rw [eq_div_iff hden_ne, ← hmul2]
  calc (s : ℂ) ^ (-ν) * (1 - a * (s : ℂ) ^ (-(μ_p : ℂ)))⁻¹ *
        ((s : ℂ) ^ (μ_p : ℂ) * (1 - a * (s : ℂ) ^ (-(μ_p : ℂ))))
      = ((s : ℂ) ^ (μ_p : ℂ) * (s : ℂ) ^ (-ν)) *
          ((1 - a * (s : ℂ) ^ (-(μ_p : ℂ)))⁻¹ * (1 - a * (s : ℂ) ^ (-(μ_p : ℂ)))) := by ring
    _ = (s : ℂ) ^ ((μ_p : ℂ) - ν) := by rw [hmul1, inv_mul_cancel₀ h1_ne, mul_one]

/-- Specialization $\mu = \nu = 1/n$: $\mathcal{L}[t^{1/n - 1} E_{1/n, 1/n}(a t^{1/n})](s) =
\frac{1}{s^{1/n} - a}$ (`\label{L-1_ML}`, Eq. 46). -/
theorem oneSidedLaplace_mittagLeffler_inv_nat {n : ℕ} (hn : 0 < n) {a : ℂ} {s : ℝ} (hs : 0 < s)
    (ha : ‖a‖ < s ^ (1 / (n : ℝ))) :
    PaleyWiener.oneSidedLaplace (fun t : ℝ ↦ (t : ℂ) ^ (1 / (n : ℂ) - 1) *
        Complex.mittagLeffler (1 / (n : ℂ)) (1 / (n : ℂ)) (a * (t : ℂ) ^ (1 / (n : ℂ)))) (s : ℂ) =
      1 / ((s : ℂ) ^ (1 / (n : ℂ)) - a) := by
  have hn_pos : (0 : ℝ) < 1 / n := one_div_pos.mpr (Nat.cast_pos.mpr hn)
  have hcast : ((1 / (n : ℝ) : ℝ) : ℂ) = 1 / (n : ℂ) := by push_cast; rfl
  have hre : 0 < (1 / (n : ℂ)).re := by rw [← hcast, Complex.ofReal_re]; exact hn_pos
  have h := oneSidedLaplace_cpow_mul_mittagLeffler hn_pos hre hs ha
  rwa [hcast, sub_self, Complex.cpow_zero] at h

/-- Auxiliary inverse-Laplace function $f_{m/n}(t)$ (`\label{f_m/n(t)_def}`, Eq. 47). -/
noncomputable def rabotnovAuxF (μ τ : ℝ) (n m : ℕ) (r : Fin n → ℂ) (t : ℝ) : ℂ :=
  ((μ * τ : ℝ) : ℂ) * (t : ℂ) ^ (1 / (n : ℂ) - 1) * ∑ k : Fin n,
    Complex.mittagLeffler (1 / (n : ℂ)) (1 / (n : ℂ)) (r k * (t : ℂ) ^ (1 / (n : ℂ))) /
      (Polynomial.derivative (rabotnovPoly n m)).eval (r k)

/-- Definitional unfolding of `rabotnovAuxF`. -/
lemma rabotnovAuxF_def (μ τ : ℝ) (n m : ℕ) (r : Fin n → ℂ) (t : ℝ) :
    rabotnovAuxF μ τ n m r t = ((μ * τ : ℝ) : ℂ) * (t : ℂ) ^ (1 / (n : ℂ) - 1) * ∑ k : Fin n,
      Complex.mittagLeffler (1 / (n : ℂ)) (1 / (n : ℂ)) (r k * (t : ℂ) ^ (1 / (n : ℂ))) /
        (Polynomial.derivative (rabotnovPoly n m)).eval (r k) := rfl

private lemma integrableOn_cexp_neg_mul_mittagLeffler_inv_nat {n : ℕ} (hn : 0 < n) {a : ℂ}
    {s : ℝ} (hs : 0 < s) (ha : ‖a‖ < s ^ (1 / (n : ℝ))) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * t) * ((t : ℂ) ^ (1 / (n : ℂ) - 1) *
      Complex.mittagLeffler (1 / (n : ℂ)) (1 / (n : ℂ)) (a * (t : ℂ) ^ (1 / (n : ℂ)))))
      (Ioi 0) := by
  have hn_pos : (0 : ℝ) < 1 / n := one_div_pos.mpr (Nat.cast_pos.mpr hn)
  have hcast : ((1 / (n : ℝ) : ℝ) : ℂ) = 1 / (n : ℂ) := by push_cast; rfl
  have hfun : (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * t) * ((t : ℂ) ^ (1 / (n : ℂ) - 1) *
      Complex.mittagLeffler (1 / (n : ℂ)) (1 / (n : ℂ)) (a * (t : ℂ) ^ (1 / (n : ℂ))))) =
      fun t : ℝ ↦ Complex.exp (-(s : ℂ) * t) *
        Complex.prabhakarKernel ((1 / (n : ℝ) : ℝ) : ℂ) ((1 / (n : ℝ) : ℝ) : ℂ) a 1 t := by
    ext t; rw [Complex.prabhakarKernel_def, Complex.prabhakar_one_gamma, hcast]
  rw [hfun]; exact Complex.integrableOn_cexp_neg_mul_prabhakarKernel
    (by simpa using hn_pos) (by simpa using hn_pos) (by simpa using hs) (by simpa using ha)

private noncomputable def rabotnovAuxTerm (μ τ s : ℝ) (n m : ℕ) (r : Fin n → ℂ) (k : Fin n)
    (t : ℝ) : ℂ :=
  (((μ * τ : ℝ) : ℂ) / (Polynomial.derivative (rabotnovPoly n m)).eval (r k)) *
    (Complex.exp (-(s : ℂ) * t) * ((t : ℂ) ^ (1 / (n : ℂ) - 1) *
      Complex.mittagLeffler (1 / (n : ℂ)) (1 / (n : ℂ)) (r k * (t : ℂ) ^ (1 / (n : ℂ)))))

private lemma cexp_mul_rabotnovAuxF_eq_sum (μ τ s : ℝ) (n m : ℕ) (r : Fin n → ℂ) :
    (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * t) * rabotnovAuxF μ τ n m r t) =
      fun t : ℝ ↦ ∑ k : Fin n, rabotnovAuxTerm μ τ s n m r k t := by
  ext t; rw [rabotnovAuxF_def, mul_assoc ((μ * τ : ℝ) : ℂ), Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [rabotnovAuxTerm]; ring

/-- Unilateral Laplace transform $\mathcal{L}[f_{m/n}](s) = \tilde{G}_{m/n}(s / \tau)$
(`\label{f_1/n_def}`, Eq. 43). -/
theorem oneSidedLaplace_rabotnovAuxF (μ : ℝ) {τ s : ℝ} (hτ : 0 < τ) (hs : 0 < s)
    {n m : ℕ} (hm : 0 < m) (hmn : m < n) {r : Fin n → ℂ}
    (hr : IsRootEnumeration (rabotnovPoly n m) n r) (hdom : ∀ k, ‖r k‖ < s ^ (1 / (n : ℝ))) :
    PaleyWiener.oneSidedLaplace (rabotnovAuxF μ τ n m r) (s : ℂ) =
      complexAndradeRelaxationLaplace μ τ ((m : ℝ) / n) ((s / τ : ℝ) : ℂ) := by
  have hn : 0 < n := hm.trans hmn
  have hF_int : ∀ k : Fin n, IntegrableOn (rabotnovAuxTerm μ τ s n m r k) (Ioi 0) := fun k ↦
    (integrableOn_cexp_neg_mul_mittagLeffler_inv_nat hn hs (hdom k)).const_mul _
  rw [PaleyWiener.oneSidedLaplace_def, cexp_mul_rabotnovAuxF_eq_sum,
    integral_finsetSum Finset.univ fun k _ ↦ hF_int k]
  have hterm : ∀ k : Fin n, (∫ t in Ioi (0 : ℝ), rabotnovAuxTerm μ τ s n m r k t) =
      ((μ * τ : ℝ) : ℂ) * (1 / ((Polynomial.derivative (rabotnovPoly n m)).eval (r k) *
        ((s : ℂ) ^ (1 / (n : ℂ)) - r k))) := fun k ↦ by
    dsimp only [rabotnovAuxTerm]; rw [integral_const_mul, ← PaleyWiener.oneSidedLaplace_def,
      oneSidedLaplace_mittagLeffler_inv_nat hn hs (hdom k)]
    simp only [mul_inv_rev, div_eq_mul_inv]; ring
  simp_rw [hterm, ← Finset.mul_sum]
  have hsτ_pos : 0 < s / τ := div_pos hs hτ
  rw [complexAndradeRelaxationLaplace_eq_sum μ hτ hsτ_pos hm hmn hr]
  have hpow_cancel : ((s / τ : ℝ) : ℂ) ^ (1 / (n : ℂ)) * (τ : ℂ) ^ (1 / (n : ℂ)) =
      (s : ℂ) ^ (1 / (n : ℂ)) := by
    rw [show 1 / (n : ℂ) = ((1 / (n : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow hsτ_pos.le, ← Complex.ofReal_cpow hτ.le, ← Complex.ofReal_cpow hs.le,
      ← Complex.ofReal_mul, ← Real.mul_rpow hsτ_pos.le hτ.le, div_mul_cancel₀ _ hτ.ne']
  simp_rw [hpow_cancel]

/-- Unilateral complex Laplace scaling $\mathcal{L}[\frac{1}{a} F(\cdot / a)](s) =
\mathcal{L}[F](a s)$ for $a > 0$ (`\label{L-1_property}`, Eq. 48). -/
theorem oneSidedLaplace_comp_div (F : ℝ → ℂ) {a : ℝ} (ha : 0 < a) (s : ℂ) :
    PaleyWiener.oneSidedLaplace (fun t : ℝ ↦ (1 / (a : ℂ)) * F (t / a)) s =
      PaleyWiener.oneSidedLaplace F ((a : ℂ) * s) := by
  rw [PaleyWiener.oneSidedLaplace_def, PaleyWiener.oneSidedLaplace_def]
  let g : ℝ → ℂ := fun u ↦ Complex.exp (-(a * s) * u) * F u
  have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hcongr : (∫ t in Ioi (0 : ℝ), Complex.exp (-s * t) * ((1 / (a : ℂ)) * F (t / a))) =
      (1 / (a : ℂ)) * ∫ t in Ioi (0 : ℝ), g (a⁻¹ * t) := by
    rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    dsimp only [g]; rw [show -((a : ℂ) * s) * (((a⁻¹ * t : ℝ) : ℂ)) = -s * t by
      push_cast; field_simp [ha_ne], show a⁻¹ * t = t / a by ring]; ring
  rw [hcongr, integral_comp_mul_left_Ioi g 0 (inv_pos.mpr ha)]
  simp only [mul_zero, inv_inv, Complex.real_smul, ← mul_assoc, one_div_mul_cancel ha_ne, one_mul]
  rfl

/-- Unilateral real Laplace scaling $\mathcal{L}_{\mathbb{R}}[\frac{1}{a} F(\cdot / a)](s) =
\mathcal{L}_{\mathbb{R}}[F](a s)$ for $a > 0$ (`\label{L-1_property}`). -/
theorem realLaplaceTransform_comp_div (F : ℝ → ℝ) {a : ℝ} (ha : 0 < a) (s : ℝ) :
    LaplaceTransform.realLaplaceTransform (fun t : ℝ ↦ (1 / a) * F (t / a)) s =
      LaplaceTransform.realLaplaceTransform F (a * s) := by
  rw [LaplaceTransform.realLaplaceTransform_def, LaplaceTransform.realLaplaceTransform_def]
  let g : ℝ → ℝ := fun u ↦ Real.exp (-(a * s) * u) * F u
  have hcongr : (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * ((1 / a) * F (t / a))) =
      (1 / a) * ∫ t in Ioi (0 : ℝ), g (a⁻¹ * t) := by
    rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    dsimp only [g]; rw [show -(a * s) * (a⁻¹ * t) = -s * t by field_simp [ha.ne'],
      show a⁻¹ * t = t / a by ring]; ring
  rw [hcongr, integral_comp_mul_left_Ioi g 0 (inv_pos.mpr ha)]
  simp only [mul_zero, inv_inv, smul_eq_mul, ← mul_assoc, one_div_mul_cancel ha.ne', one_mul]; rfl

/-- Time-domain relaxation modulus $G_{m/n}(t) = \mu (t / \tau)^{1/n - 1} \sum_{k=0}^{n-1}
\frac{E_{1/n, 1/n}(r_k (t/\tau)^{1/n})}{p_{n,m}'(r_k)}$ (`\label{G_m/n(t)_resultado}`, Eq. 50). -/
noncomputable def relaxationRational (μ τ : ℝ) (n m : ℕ) (r : Fin n → ℂ) (t : ℝ) : ℂ :=
  (μ : ℂ) * ((t / τ : ℝ) : ℂ) ^ (1 / (n : ℂ) - 1) * ∑ k : Fin n,
    Complex.mittagLeffler (1 / (n : ℂ)) (1 / (n : ℂ)) (r k * ((t / τ : ℝ) : ℂ) ^ (1 / (n : ℂ))) /
      (Polynomial.derivative (rabotnovPoly n m)).eval (r k)

/-- Definitional unfolding of `relaxationRational`. -/
lemma relaxationRational_def (μ τ : ℝ) (n m : ℕ) (r : Fin n → ℂ) (t : ℝ) :
    relaxationRational μ τ n m r t = (μ : ℂ) * ((t / τ : ℝ) : ℂ) ^ (1 / (n : ℂ) - 1) * ∑ k : Fin n,
      Complex.mittagLeffler (1 / (n : ℂ)) (1 / (n : ℂ)) (r k * ((t / τ : ℝ) : ℂ) ^ (1 / (n : ℂ))) /
        (Polynomial.derivative (rabotnovPoly n m)).eval (r k) := rfl

/-- Rescaling relation $G_{m/n}(t) = \frac{1}{\tau} f_{m/n}(t / \tau)$ (`\label{G_m/n->f_m/n}`,
Eq. 49). -/
theorem relaxationRational_eq_div_tau_mul_rabotnovAuxF (μ : ℝ) {τ : ℝ} (hτ : τ ≠ 0) (n m : ℕ)
    (r : Fin n → ℂ) (t : ℝ) :
    relaxationRational μ τ n m r t = (1 / (τ : ℂ)) * rabotnovAuxF μ τ n m r (t / τ) := by
  rw [relaxationRational_def, rabotnovAuxF_def, Complex.ofReal_mul]
  have hτ_ne : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ
  rw [← mul_assoc, ← mul_assoc, show (1 / (τ : ℂ)) * ((μ : ℂ) * τ) = μ by field_simp [hτ_ne]]

/-- Independence of `relaxationRational` from root ordering in `IsRootEnumeration`. -/
theorem relaxationRational_congr_roots (μ τ : ℝ) {n m : ℕ} {r r' : Fin n → ℂ}
    (hr : IsRootEnumeration (rabotnovPoly n m) n r)
    (hr' : IsRootEnumeration (rabotnovPoly n m) n r') (t : ℝ) :
    relaxationRational μ τ n m r t = relaxationRational μ τ n m r' t := by
  obtain ⟨σ, hσ⟩ := exists_equiv_of_isRootEnumeration hr hr'
  rw [relaxationRational_def, relaxationRational_def, ← σ.sum_comp]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [hσ k]

/-- Iterated $k$-step recurrence $E_{\alpha, \beta}(z) = \sum_{j=0}^{k-1}
\frac{z^j}{\Gamma(\alpha j + \beta)} + z^k E_{\alpha, \alpha k + \beta}(z)$ ($\mathrm{Re}\,\alpha
> 0$). -/
theorem mittagLeffler_eq_sum_add_pow_mul {α : ℂ} (hα : 0 < α.re) (β z : ℂ) (k : ℕ) :
    Complex.mittagLeffler α β z = (∑ j ∈ Finset.range k, z ^ j / Complex.Gamma (α * j + β)) +
      z ^ k * Complex.mittagLeffler α (α * k + β) z := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hshift := Complex.mittagLeffler_sub_inv_Gamma hα (α * k + β) z
    have hml : Complex.mittagLeffler α (α * k + β) z = (Complex.Gamma (α * k + β))⁻¹ +
        z * Complex.mittagLeffler α (α * ((k + 1 : ℕ) : ℂ) + β) z := by
      rw [show α * ((k + 1 : ℕ) : ℂ) + β = α + (α * k + β) by push_cast; ring]
      linear_combination hshift
    rw [ih, hml, Finset.sum_range_succ, pow_succ, div_eq_mul_inv]; ring

/-- Singularity-cancelled representation on $(0, \infty)$:
$G_{m/n}(t) = \mu \sum_{k=0}^{n-1} \frac{r_k^{n-1} E_{1/n, 1}(r_k (t/\tau)^{1/n})}{p_{n,m}'(r_k)}$.
-/
theorem relaxationRational_eq_sum_mittagLeffler_one (μ : ℝ) {τ t : ℝ} (hτ : 0 < τ) (ht : 0 < t)
    {n m : ℕ} (hn : 0 < n) {r : Fin n → ℂ} (hr : IsRootEnumeration (rabotnovPoly n m) n r) :
    relaxationRational μ τ n m r t = (μ : ℂ) * ∑ k : Fin n,
      (r k ^ (n - 1) * Complex.mittagLeffler (1 / (n : ℂ)) 1
        (r k * (((t / τ) ^ (1 / (n : ℝ)) : ℝ) : ℂ))) /
      (Polynomial.derivative (rabotnovPoly n m)).eval (r k) := by
  have hn_pos : (0 : ℝ) < 1 / n := one_div_pos.mpr (Nat.cast_pos.mpr hn)
  have hcast : ((1 / (n : ℝ) : ℝ) : ℂ) = 1 / (n : ℂ) := by push_cast; rfl
  have hre : 0 < (1 / (n : ℂ)).re := by rw [← hcast, Complex.ofReal_re]; exact hn_pos
  have hu_pos : 0 < t / τ := div_pos ht hτ
  set u : ℂ := (((t / τ) ^ (1 / (n : ℝ)) : ℝ) : ℂ)
  let α : ℂ := 1 / (n : ℂ)
  let d (k : Fin n) : ℂ := (Polynomial.derivative (rabotnovPoly n m)).eval (r k)
  have hu_eq : ((t / τ : ℝ) : ℂ) ^ α = u := by
    dsimp only [α]; rw [← hcast, ← Complex.ofReal_cpow hu_pos.le]
  have hpre_mul : ((t / τ : ℝ) : ℂ) ^ (α - 1) * u ^ (n - 1) = 1 := by
    dsimp only [α, u]
    rw [show 1 / (n : ℂ) - 1 = ((1 / (n : ℝ) - 1 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow hu_pos.le, ← Complex.ofReal_pow, ← Real.rpow_natCast,
      ← Real.rpow_mul hu_pos.le, ← Complex.ofReal_mul, ← Real.rpow_add hu_pos]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [show 1 / (n : ℝ) - 1 + 1 / (n : ℝ) * ((n - 1 : ℕ) : ℝ) = 0 by
      rw [Nat.cast_sub hn]; field_simp [hn_ne]; ring, Real.rpow_zero, Complex.ofReal_one]
  have hβ1 : α * ((n - 1 : ℕ) : ℂ) + α = 1 := by
    dsimp only [α]; have hn_c_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [Nat.cast_sub hn, Nat.cast_one]; field_simp [hn_c_ne]; ring
  have hml_split : ∀ k : Fin n, Complex.mittagLeffler α α (r k * u) / d k =
      (∑ j ∈ Finset.range (n - 1), (u ^ j / Complex.Gamma (α * j + α)) * ((r k) ^ j / d k)) +
        u ^ (n - 1) * ((r k ^ (n - 1) * Complex.mittagLeffler α 1 (r k * u)) / d k) := fun k ↦ by
    rw [mittagLeffler_eq_sum_add_pow_mul hre α (r k * u) (n - 1), hβ1, add_div, Finset.sum_div,
      mul_pow]; congr 1
    · exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_pow]; ring
    · ring
  have hsing_zero : (∑ k : Fin n, ∑ j ∈ Finset.range (n - 1),
      (u ^ j / Complex.Gamma (α * j + α)) * ((r k) ^ j / d k)) = 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [← Finset.mul_sum]; dsimp only [d]
    rw [sum_pow_div_derivative_eq_zero hr (by rw [Finset.mem_range] at hj; omega), mul_zero]
  rw [relaxationRational_def]
  change (μ : ℂ) * ((t / τ : ℝ) : ℂ) ^ (α - 1) *
      (∑ k : Fin n, Complex.mittagLeffler α α (r k * ((t / τ : ℝ) : ℂ) ^ α) / d k) =
    (μ : ℂ) * ∑ k : Fin n, (r k ^ (n - 1) * Complex.mittagLeffler α 1 (r k * u)) / d k
  simp_rw [hu_eq, hml_split, Finset.sum_add_distrib, hsing_zero, zero_add, ← Finset.mul_sum]
  rw [← mul_assoc, mul_assoc (μ : ℂ), hpre_mul, mul_one]

private noncomputable def relaxationRationalReg (μ τ : ℝ) (n m : ℕ) (r : Fin n → ℂ) (t : ℝ) : ℂ :=
  (μ : ℂ) * ∑ k : Fin n,
    (r k ^ (n - 1) * Complex.mittagLeffler (1 / (n : ℂ)) 1
      (r k * (((t / τ) ^ (1 / (n : ℝ)) : ℝ) : ℂ))) /
    (Polynomial.derivative (rabotnovPoly n m)).eval (r k)

private lemma continuous_relaxationRationalReg (μ τ : ℝ) {n m : ℕ} (hn : 0 < n)
    (r : Fin n → ℂ) : Continuous (relaxationRationalReg μ τ n m r) := by
  have hn_pos : (0 : ℝ) < 1 / n := one_div_pos.mpr (Nat.cast_pos.mpr hn)
  have hre : 0 < (1 / (n : ℂ)).re := by
    rw [show 1 / (n : ℂ) = ((1 / (n : ℝ) : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
    exact hn_pos
  refine continuous_const.mul (continuous_finsetSum Finset.univ fun _ _ ↦ ?_)
  exact (continuous_const.mul ((Complex.differentiable_mittagLeffler hre 1).continuous.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp
      ((continuous_id.div_const τ).rpow_const fun _ ↦ Or.inr hn_pos.le))))).div_const _

/-- Continuity of `relaxationRational μ τ n m r` on $(0, \infty)$ for $\tau > 0$ and $0 < n$. -/
theorem continuousOn_relaxationRational (μ : ℝ) {τ : ℝ} (hτ : 0 < τ) {n m : ℕ} (hn : 0 < n)
    {r : Fin n → ℂ} (hr : IsRootEnumeration (rabotnovPoly n m) n r) :
    ContinuousOn (relaxationRational μ τ n m r) (Ioi 0) :=
  (continuous_relaxationRationalReg μ τ hn r).continuousOn.congr fun _ (ht : 0 < _) ↦
    relaxationRational_eq_sum_mittagLeffler_one μ hτ ht hn hr

/-- Initial-value limit $\lim_{t \to 0^+} G_{m/n}(t) = \mu$ for $\tau > 0$ and $0 < n$. -/
theorem tendsto_relaxationRational_zero (μ : ℝ) {τ : ℝ} (hτ : 0 < τ) {n m : ℕ} (hn : 0 < n)
    {r : Fin n → ℂ} (hr : IsRootEnumeration (rabotnovPoly n m) n r) :
    Tendsto (relaxationRational μ τ n m r) (𝓝[>] 0) (𝓝 (μ : ℂ)) := by
  have hn_pos : (0 : ℝ) < 1 / n := one_div_pos.mpr (Nat.cast_pos.mpr hn)
  have hg0 : relaxationRationalReg μ τ n m r 0 = (μ : ℂ) := by
    simp only [relaxationRationalReg, zero_div, Real.zero_rpow hn_pos.ne', Complex.ofReal_zero,
      mul_zero, Complex.mittagLeffler_zero, Complex.Gamma_one, inv_one, mul_one,
      sum_pow_pred_div_derivative_eq_one hn hr]
  have hlim : Tendsto (relaxationRationalReg μ τ n m r) (𝓝[>] 0) (𝓝 (μ : ℂ)) := by
    rw [← hg0]; exact (continuous_relaxationRationalReg μ τ hn r).continuousAt.tendsto.mono_left
      inf_le_left
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  exact (relaxationRational_eq_sum_mittagLeffler_one μ hτ ht hn hr).symm

/-- For $\tau > 0$, $0 \le t$, $0 < n$, and any root enumeration $r$ of `rabotnovPoly n m`,
`relaxationRational μ τ n m r t` is real-valued ($\mathrm{Im}\,G_{m/n}(t) = 0$). -/
theorem relaxationRational_im_eq_zero (μ : ℝ) {τ t : ℝ} (hτ : 0 < τ) (ht : 0 ≤ t)
    {n m : ℕ} (hn : 0 < n) {r : Fin n → ℂ} (hr : IsRootEnumeration (rabotnovPoly n m) n r) :
    (relaxationRational μ τ n m r t).im = 0 := by
  let r_conj : Fin n → ℂ := fun k ↦ starRingEnd ℂ (r k)
  have hr_conj : IsRootEnumeration (rabotnovPoly n m) n r_conj :=
    ⟨fun _ _ hij ↦ hr.1 (RingHom.injective (starRingEnd ℂ) hij), hr.2.1, hr.2.2.1,
      fun k ↦ by dsimp only [r_conj]; rw [eval_rabotnovPoly_conj, hr.2.2.2 k, map_zero]⟩
  have hn_pos : (0 : ℝ) < 1 / n := one_div_pos.mpr (Nat.cast_pos.mpr hn)
  have hu_nonneg : 0 ≤ t / τ := div_nonneg ht hτ.le
  have hexp : 1 / (n : ℂ) = ((1 / (n : ℝ) : ℝ) : ℂ) := by push_cast; rfl
  have hconj_eq : starRingEnd ℂ (relaxationRational μ τ n m r t) =
      relaxationRational μ τ n m r_conj t := by
    rw [relaxationRational_def, relaxationRational_def]
    have hpre : starRingEnd ℂ (((t / τ : ℝ) : ℂ) ^ (1 / (n : ℂ) - 1)) =
        ((t / τ : ℝ) : ℂ) ^ (1 / (n : ℂ) - 1) := by
      rw [show 1 / (n : ℂ) - 1 = ((1 / (n : ℝ) - 1 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow hu_nonneg, Complex.conj_ofReal]
    have hu : starRingEnd ℂ (((t / τ : ℝ) : ℂ) ^ (1 / (n : ℂ))) =
        ((t / τ : ℝ) : ℂ) ^ (1 / (n : ℂ)) := by
      rw [hexp, ← Complex.ofReal_cpow hu_nonneg, Complex.conj_ofReal]
    rw [map_mul, map_mul, Complex.conj_ofReal, hpre, map_sum]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_div₀, hexp, conj_mittagLeffler_ofReal hn_pos (1 / n), map_mul, ← hexp, hu,
      ← eval_derivative_rabotnovPoly_conj]
  rw [relaxationRational_congr_roots μ τ hr_conj hr t] at hconj_eq
  exact Complex.conj_eq_iff_im.mp hconj_eq

/-- Half-line Laplace integrability of `relaxationRational` for $\tau, s > 0$, $0 < n$, and
$\|r_k\| < (s \tau)^{1/n}$. -/
theorem integrableOn_cexp_neg_mul_relaxationRational (μ : ℝ) {τ s : ℝ} (hτ : 0 < τ) (hs : 0 < s)
    {n m : ℕ} (hn : 0 < n) {r : Fin n → ℂ} (hdom : ∀ k, ‖r k‖ < (s * τ) ^ (1 / (n : ℝ))) :
    IntegrableOn (fun t : ℝ ↦
      Complex.exp (-(s : ℂ) * t) * relaxationRational μ τ n m r t) (Ioi 0) := by
  have hF : ∀ k : Fin n, IntegrableOn (rabotnovAuxTerm μ τ (τ * s) n m r k) (Ioi 0) := fun k ↦
    (integrableOn_cexp_neg_mul_mittagLeffler_inv_nat hn (mul_pos hτ hs)
      (by rw [mul_comm τ s]; exact hdom k)).const_mul _
  have haux_int : IntegrableOn (fun u : ℝ ↦
      Complex.exp (-(((τ * s : ℝ) : ℂ)) * u) * rabotnovAuxF μ τ n m r u) (Ioi 0) :=
    IntegrableOn.congr_fun (MeasureTheory.integrable_finsetSum Finset.univ fun k _ ↦ hF k)
      (fun u _ ↦ (congrFun (cexp_mul_rabotnovAuxF_eq_sum μ τ (τ * s) n m r) u).symm)
      measurableSet_Ioi
  have hcomp : IntegrableOn (fun t : ℝ ↦
      Complex.exp (-(((τ * s : ℝ) : ℂ)) * (((τ⁻¹ * t : ℝ) : ℂ))) *
        rabotnovAuxF μ τ n m r (τ⁻¹ * t)) (Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff
      (fun u : ℝ ↦ Complex.exp (-(((τ * s : ℝ) : ℂ)) * (u : ℂ)) * rabotnovAuxF μ τ n m r u)
      0 (inv_pos.mpr hτ)).mpr (by simpa only [mul_zero] using haux_int)
  refine IntegrableOn.congr_fun (hcomp.const_mul (1 / (τ : ℂ))) (fun t _ ↦ ?_) measurableSet_Ioi
  rw [relaxationRational_eq_div_tau_mul_rabotnovAuxF μ hτ.ne' n m r t, show τ⁻¹ * t = t / τ by ring]
  have hτ_ne : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  have hexp_arg : -(((τ * s : ℝ) : ℂ)) * (((t / τ : ℝ) : ℂ)) = -(s : ℂ) * t := by
    push_cast; field_simp [hτ_ne]
  change (1 / (τ : ℂ)) * (Complex.exp (-(((τ * s : ℝ) : ℂ)) * (((t / τ : ℝ) : ℂ))) *
      rabotnovAuxF μ τ n m r (t / τ)) = _
  rw [hexp_arg]; ring

/-- Full unilateral complex Laplace inversion $\mathcal{L}[G_{m/n}](s) = \tilde{G}_{m/n}(s)$ for
$0 < m < n$, $\tau, s > 0$, $\|r_k\| < (s \tau)^{1/n}$ (`\label{G_m/n(t)_resultado}`, Eq. 50). -/
theorem oneSidedLaplace_relaxationRational (μ : ℝ) {τ s : ℝ} (hτ : 0 < τ) (hs : 0 < s)
    {n m : ℕ} (hm : 0 < m) (hmn : m < n) {r : Fin n → ℂ}
    (hr : IsRootEnumeration (rabotnovPoly n m) n r)
    (hdom : ∀ k, ‖r k‖ < (s * τ) ^ (1 / (n : ℝ))) :
    PaleyWiener.oneSidedLaplace (relaxationRational μ τ n m r) (s : ℂ) =
      complexAndradeRelaxationLaplace μ τ ((m : ℝ) / n) (s : ℂ) := by
  have hfun : relaxationRational μ τ n m r =
      fun t : ℝ ↦ (1 / (τ : ℂ)) * rabotnovAuxF μ τ n m r (t / τ) :=
    funext fun t ↦ relaxationRational_eq_div_tau_mul_rabotnovAuxF μ hτ.ne' n m r t
  have hdom' : ∀ k : Fin n, ‖r k‖ < (τ * s) ^ (1 / (n : ℝ)) := fun k ↦ by
    rw [mul_comm τ s]; exact hdom k
  rw [hfun, oneSidedLaplace_comp_div _ hτ (s : ℂ), ← Complex.ofReal_mul,
    oneSidedLaplace_rabotnovAuxF μ hτ (mul_pos hτ hs) hm hmn hr hdom',
    mul_div_cancel_left₀ s hτ.ne']

/-- Half-line real Laplace integrability of `(relaxationRational μ τ n m r ·).re`. -/
theorem integrableOn_exp_neg_mul_relaxationRational_re (μ : ℝ) {τ s : ℝ} (hτ : 0 < τ) (hs : 0 < s)
    {n m : ℕ} (hn : 0 < n) {r : Fin n → ℂ} (hr : IsRootEnumeration (rabotnovPoly n m) n r)
    (hdom : ∀ k, ‖r k‖ < (s * τ) ^ (1 / (n : ℝ))) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * (relaxationRational μ τ n m r t).re) (Ioi 0) := by
  have hc_int := integrableOn_cexp_neg_mul_relaxationRational (m := m) μ hτ hs hn hdom
  refine IntegrableOn.congr_fun hc_int.re (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
  have him := relaxationRational_im_eq_zero μ hτ ht.le hn hr
  change (Complex.exp (-(s : ℂ) * t) * relaxationRational μ τ n m r t).re = _
  rw [Complex.mul_re, him, mul_zero, sub_zero, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
    ← Complex.ofReal_exp, Complex.ofReal_re]

/-- Unilateral real Laplace inversion $\mathcal{L}_{\mathbb{R}}[\mathrm{Re}\,G_{m/n}](s) =
\tilde{G}_{m/n}(s)$ for $0 < m < n$, $\tau, s > 0$, $\|r_k\| < (s \tau)^{1/n}$. -/
theorem realLaplaceTransform_relaxationRational (μ : ℝ) {τ s : ℝ} (hτ : 0 < τ) (hs : 0 < s)
    {n m : ℕ} (hm : 0 < m) (hmn : m < n) {r : Fin n → ℂ}
    (hr : IsRootEnumeration (rabotnovPoly n m) n r)
    (hdom : ∀ k, ‖r k‖ < (s * τ) ^ (1 / (n : ℝ))) :
    LaplaceTransform.realLaplaceTransform (fun t ↦ (relaxationRational μ τ n m r t).re) s =
      andradeRelaxationLaplace μ τ ((m : ℝ) / n) s := by
  rw [← Complex.ofReal_inj, ← LaplaceTransform.laplaceTransform_ofReal,
    LaplaceTransform.laplaceTransform_def, ← complexAndradeRelaxationLaplace_ofReal μ hτ _ hs,
    ← oneSidedLaplace_relaxationRational μ hτ hs hm hmn hr hdom, PaleyWiener.oneSidedLaplace_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  congr 1; exact Complex.ext rfl (relaxationRational_im_eq_zero μ hτ ht.le (hm.trans hmn) hr).symm

/-! ### 5. Rabotnov Function, $\alpha = 1/3$ Specialization, Cubic Roots, and MR = R Equivalence -/

/-- The Rabotnov function $\mathrm{R}_\nu(a, t) = t^\nu E_{\nu + 1, \nu + 1}(a t^{\nu + 1})$
(`\label{Rabotnov_def}`, Eq. 52). -/
noncomputable def rabotnov (ν a : ℂ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ ν * Complex.mittagLeffler (ν + 1) (ν + 1) (a * (t : ℂ) ^ (ν + 1))

/-- Definitional unfolding of `rabotnov`. -/
lemma rabotnov_def (ν a : ℂ) (t : ℝ) : rabotnov ν a t =
    (t : ℂ) ^ ν * Complex.mittagLeffler (ν + 1) (ν + 1) (a * (t : ℂ) ^ (ν + 1)) := rfl

/-- Bridge identifying $\mathrm{R}_\nu(a, t)$ with `Complex.prabhakarKernel (ν + 1) (ν + 1) a 1 t`.
-/
theorem rabotnov_eq_prabhakarKernel (ν a : ℂ) (t : ℝ) :
    rabotnov ν a t = Complex.prabhakarKernel (ν + 1) (ν + 1) a 1 t := by
  rw [rabotnov_def, Complex.prabhakarKernel_def, add_sub_cancel_right, Complex.prabhakar_one_gamma]

/-- Unilateral Laplace transform $\mathcal{L}[\mathrm{R}_\nu(a, \cdot)](s) =
\frac{1}{s^{\nu + 1} - a}$ for real $\nu > -1$, $s > 0$, $\|a\| < s^{\nu + 1}$. -/
theorem oneSidedLaplace_rabotnov {ν : ℝ} (hν : -1 < ν) {a : ℂ} {s : ℝ} (hs : 0 < s)
    (ha : ‖a‖ < s ^ (ν + 1)) :
    PaleyWiener.oneSidedLaplace (rabotnov (ν : ℂ) a) (s : ℂ) =
      1 / ((s : ℂ) ^ ((ν + 1 : ℝ) : ℂ) - a) := by
  have hν1 : 0 < ν + 1 := by linarith
  have hre : 0 < (((ν + 1 : ℝ) : ℂ)).re := by rw [Complex.ofReal_re]; exact hν1
  have hfun : rabotnov (ν : ℂ) a = fun t : ℝ ↦ (t : ℂ) ^ ((((ν + 1 : ℝ) : ℂ)) - 1) *
      Complex.mittagLeffler (((ν + 1 : ℝ) : ℂ)) (((ν + 1 : ℝ) : ℂ))
        (a * (t : ℂ) ^ (((ν + 1 : ℝ) : ℂ))) := by
    ext t; rw [rabotnov_def]; push_cast; rw [add_sub_cancel_right]
  rw [hfun, oneSidedLaplace_cpow_mul_mittagLeffler hν1 hre hs ha, sub_self, Complex.cpow_zero]

/-- Representation of `relaxationRational` via Rabotnov functions $\mathrm{R}_{1/n - 1}$
(`\label{G_m/n_Rabotnov}`, Eq. 53). -/
theorem relaxationRational_eq_sum_rabotnov (μ τ : ℝ) (n m : ℕ) (r : Fin n → ℂ) (t : ℝ) :
    relaxationRational μ τ n m r t = (μ : ℂ) * ∑ k : Fin n,
      rabotnov (1 / (n : ℂ) - 1) (r k) (t / τ) /
        (Polynomial.derivative (rabotnovPoly n m)).eval (r k) := by
  rw [relaxationRational_def, mul_assoc, Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by rw [rabotnov_def, sub_add_cancel, mul_div_assoc]

/-- Time-domain relaxation modulus $G_{1/3}^{\mathrm{R}}(t)$ for $\alpha = 1/3$
(`\label{GR_1/3(t)_resultado}`, Eq. 54). -/
noncomputable def relaxationOneThirdR (μ τ : ℝ) (r : Fin 3 → ℂ) (t : ℝ) : ℂ :=
  (μ : ℂ) * ∑ k : Fin 3,
    rabotnov (-(2 : ℂ) / 3) (r k) (t / τ) / (2 * (Real.Gamma (4 / 3) : ℂ) * r k + 3 * r k ^ 2)

/-- Definitional unfolding of `relaxationOneThirdR`. -/
lemma relaxationOneThirdR_def (μ τ : ℝ) (r : Fin 3 → ℂ) (t : ℝ) : relaxationOneThirdR μ τ r t =
    (μ : ℂ) * ∑ k : Fin 3, rabotnov (-(2 : ℂ) / 3) (r k) (t / τ) /
      (2 * (Real.Gamma (4 / 3) : ℂ) * r k + 3 * r k ^ 2) := rfl

/-- Exact identification of `relaxationOneThirdR` with `relaxationRational μ τ 3 1 r`. -/
theorem relaxationOneThirdR_eq_relaxationRational (μ τ : ℝ) (r : Fin 3 → ℂ) (t : ℝ) :
    relaxationOneThirdR μ τ r t = relaxationRational μ τ 3 1 r t := by
  rw [relaxationRational_eq_sum_rabotnov, relaxationOneThirdR_def]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show 1 / ((3 : ℕ) : ℂ) - 1 = -(2 : ℂ) / 3 by norm_num, eval_derivative_rabotnovPoly,
    show (1 : ℝ) + (1 : ℕ) / (3 : ℕ) = 4 / 3 by norm_num]
  norm_num; ring

/-- Evaluation of $p_{3,1}(z) = z^3 + \Gamma(4/3) z^2 + 1$ (`\label{cubic_eq}`, Eq. 55). -/
theorem eval_rabotnovPoly_three_one (z : ℂ) :
    (rabotnovPoly 3 1).eval z = z ^ 3 + (Real.Gamma (4 / 3) : ℂ) * z ^ 2 + 1 := by
  rw [eval_rabotnovPoly, show (1 : ℝ) + (1 : ℕ) / (3 : ℕ) = 4 / 3 by norm_num]

private lemma Gamma_four_thirds_lt_one : Real.Gamma (4 / 3) < 1 := by
  have h := Gamma_add_one_lt_one (α := 1 / 3) ⟨by norm_num, by norm_num⟩
  rwa [show (1 : ℝ) + 1 / 3 = 4 / 3 by norm_num] at h

/-- The cubic $r^3 + \Gamma(4/3) r^2 + 1 = 0$ (`rabotnovPoly 3 1`) has a unique real root
$r_1 \in (-2, -1)$ (`\label{cubic_eq}`, `\label{r_i}`). -/
theorem existsUnique_real_root_rabotnovPoly_three_one :
    ∃! x : ℝ, (rabotnovPoly 3 1).eval (x : ℂ) = 0 ∧ x ∈ Ioo (-2 : ℝ) (-1) := by
  set γ : ℝ := Real.Gamma (4 / 3)
  have hγ_pos : 0 < γ := Real.Gamma_pos_of_pos (by norm_num)
  have hγ_lt : γ < 1 := Gamma_four_thirds_lt_one
  let f : ℝ → ℝ := fun x ↦ x ^ 3 + γ * x ^ 2 + 1
  have heval : ∀ x : ℝ, (rabotnovPoly 3 1).eval (x : ℂ) = 0 ↔ f x = 0 := fun x ↦ by
    rw [eval_rabotnovPoly_three_one,
      show ((x : ℂ) ^ 3 + (γ : ℂ) * (x : ℂ) ^ 2 + 1) = (f x : ℂ) by dsimp only [f]; push_cast; rfl,
      Complex.ofReal_eq_zero]
  have h0 : (0 : ℝ) ∈ Ioo (f (-2)) (f (-1)) := ⟨by dsimp only [f]; linarith,
    by dsimp only [f]; linarith⟩
  obtain ⟨r₁, hr₁_mem, hr₁_zero⟩ :=
    intermediate_value_Ioo (by norm_num : (-2 : ℝ) ≤ -1) (by dsimp only [f]; fun_prop) h0
  have hf_mono : StrictMonoOn f (Iic (-1)) := fun x₁ hx₁ x₂ hx₂ h12 ↦ by
    dsimp only [f]
    have h2 : x₁ + x₂ < γ * (x₁ + x₂) := by nlinarith [mem_Iic.mp hx₁, mem_Iic.mp hx₂]
    have h3 : 0 < x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + (x₁ + x₂) := by
      rw [show x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + (x₁ + x₂) =
        (-x₁) * (-x₁ - 1) + (-x₂) * (-x₂ - 1) + (-x₁) * (-x₂) by ring]
      nlinarith [mem_Iic.mp hx₁, mem_Iic.mp hx₂]
    have hq : 0 < x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + γ * (x₁ + x₂) := by linarith
    have hfac : (x₂ ^ 3 + γ * x₂ ^ 2 + 1) - (x₁ ^ 3 + γ * x₁ ^ 2 + 1) =
        (x₂ - x₁) * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + γ * (x₁ + x₂)) := by ring
    linarith [mul_pos (sub_pos.mpr h12) hq]
  exact ⟨r₁, ⟨(heval r₁).mpr hr₁_zero, hr₁_mem⟩, fun y ⟨hy_zero, hy_mem⟩ ↦
    hf_mono.injOn (mem_Iic.mpr hy_mem.2.le) (mem_Iic.mpr hr₁_mem.2.le)
      (((heval y).mp hy_zero).trans hr₁_zero.symm)⟩

private lemma real_root_mem_Ioo_of_eval_rabotnovPoly_three_one {x : ℝ}
    (hx : (rabotnovPoly 3 1).eval (x : ℂ) = 0) : x ∈ Ioo (-2 : ℝ) (-1) := by
  set γ : ℝ := Real.Gamma (4 / 3)
  have hγ_pos : 0 < γ := Real.Gamma_pos_of_pos (by norm_num)
  have hγ_lt : γ < 1 := Gamma_four_thirds_lt_one
  have hfx : x ^ 3 + γ * x ^ 2 + 1 = 0 := by
    rw [eval_rabotnovPoly_three_one] at hx
    have hcast : ((x : ℂ) ^ 3 + (γ : ℂ) * (x : ℂ) ^ 2 + 1).re = x ^ 3 + γ * x ^ 2 + 1 := by
      simp [← Complex.ofReal_pow]
    rw [← hcast, hx, Complex.zero_re]
  refine ⟨by by_contra hle; push Not at hle
             have hfac : ((-2 : ℝ) ^ 3 + γ * (-2) ^ 2 + 1) - (x ^ 3 + γ * x ^ 2 + 1) =
               (-2 - x) * (x ^ 2 - 2 * x + 4 + γ * (x - 2)) := by ring
             nlinarith [show 0 ≤ x ^ 2 - 2 * x + 4 + γ * (x - 2) by nlinarith], ?_⟩
  by_contra hge; push Not at hge
  rcases hge.eq_or_lt with rfl | hgt
  · linarith
  · have hx1 : 0 < x + 1 := by linarith
    have hcubes : 0 < x ^ 3 + 1 := by
      rw [show x ^ 3 + 1 = (x + 1) * ((x - 1 / 2) ^ 2 + 3 / 4) by ring]; positivity
    linarith [show 0 ≤ γ * x ^ 2 by positivity]

/-- Root structure of $r^3 + \Gamma(4/3) r^2 + 1 = 0$ (`\label{cubic_eq}`, `\label{r_i}`,
Eqs. 55–56): triple $(r_1, r_2, \overline{r_2})$ with $r_1 \in (-2, -1)$, $\mathrm{Re}(r_2) > 0$,
and $\mathrm{Im}(r_2) < 0$. -/
theorem exists_rabotnovPoly_three_one_root_triple :
    ∃ (r₁ : ℝ) (z : ℂ), r₁ ∈ Ioo (-2 : ℝ) (-1) ∧ 0 < z.re ∧ z.im < 0 ∧
      IsRootEnumeration (rabotnovPoly 3 1) 3 ![↑r₁, z, starRingEnd ℂ z] := by
  obtain ⟨r₁, ⟨hr₁_root, hr₁_mem⟩, hr₁_uniq⟩ := existsUnique_real_root_rabotnovPoly_three_one
  let r₀ := rabotnovRoots (n := 3) (m := 1) zero_lt_one (by decide)
  have hr₀ := isRootEnumeration_rabotnovRoots (n := 3) (m := 1) zero_lt_one (by decide)
  have h0 : (∏ k : Fin 3, (Polynomial.X - Polynomial.C (r₀ k))).eval (r₁ : ℂ) = 0 := by
    rw [← eq_prod_X_sub_C_of_isRootEnumeration hr₀]; exact hr₁_root
  rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at h0
  obtain ⟨i₀, _, hi₀_raw⟩ := h0
  have hi₀ : r₀ i₀ = (r₁ : ℂ) := (sub_eq_zero.mp (by simpa using hi₀_raw)).symm
  let i₁ : Fin 3 := if i₀ = 0 then 1 else 0
  have hi₁_ne : i₁ ≠ i₀ := by dsimp only [i₁]; split_ifs <;> omega
  have him_ne : (r₀ i₁).im ≠ 0 := fun him0 ↦ by
    have hreal : r₀ i₁ = ((r₀ i₁).re : ℂ) := Complex.ext (by simp) (by simp [him0])
    have hroot_re : (rabotnovPoly 3 1).eval (((r₀ i₁).re : ℂ)) = 0 := by
      rw [← hreal]; exact hr₀.2.2.2 i₁
    have heq_r₁ :=
      hr₁_uniq (r₀ i₁).re ⟨hroot_re, real_root_mem_Ioo_of_eval_rabotnovPoly_three_one hroot_re⟩
    exact hi₁_ne (hr₀.1 (hreal.trans ((congrArg Complex.ofReal heq_r₁).trans hi₀.symm)))
  let z : ℂ := if (r₀ i₁).im < 0 then r₀ i₁ else starRingEnd ℂ (r₀ i₁)
  have hz_im : z.im < 0 := by
    dsimp only [z]; split_ifs with h
    · exact h
    · rw [Complex.conj_im]; linarith [lt_of_le_of_ne (not_lt.mp h) him_ne.symm]
  have hz_root : (rabotnovPoly 3 1).eval z = 0 := by
    dsimp only [z]; split_ifs
    · exact hr₀.2.2.2 i₁
    · rw [eval_rabotnovPoly_conj, hr₀.2.2.2 i₁, map_zero]
  have hz_conj_root : (rabotnovPoly 3 1).eval (starRingEnd ℂ z) = 0 := by
    rw [eval_rabotnovPoly_conj, hz_root, map_zero]
  let v : Fin 3 → ℂ := ![↑r₁, z, starRingEnd ℂ z]
  have hv_inj : Function.Injective v := fun a b hab ↦ by
    have him_eq : (v a).im = (v b).im := congrArg Complex.im hab
    fin_cases a <;> fin_cases b <;> first | rfl | (simp [v] at him_eq; linarith)
  have hv_enum : IsRootEnumeration (rabotnovPoly 3 1) 3 v :=
    ⟨hv_inj, monic_rabotnovPoly zero_lt_one (by decide),
      natDegree_rabotnovPoly zero_lt_one (by decide), fun k ↦ by fin_cases k <;> assumption⟩
  have hcoeff : (rabotnovPoly 3 1).coeff 2 =
      (∏ k : Fin 3, (Polynomial.X - Polynomial.C (v k))).coeff 2 :=
    congrArg (fun P : ℂ[X] ↦ P.coeff 2) (eq_prod_X_sub_C_of_isRootEnumeration hv_enum)
  have hc1 : (rabotnovPoly 3 1).coeff 2 = (Real.Gamma (4 / 3) : ℂ) := by
    rw [rabotnovPoly_def, show (1 : ℝ) + (1 : ℕ) / (3 : ℕ) = 4 / 3 by norm_num]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_one]
  have hc2 : (∏ k : Fin 3, (Polynomial.X - Polynomial.C (v k))).coeff 2 = -(v 0 + v 1 + v 2) := by
    rw [Fin.prod_univ_three, show (Polynomial.X - Polynomial.C (v 0)) *
        (Polynomial.X - Polynomial.C (v 1)) * (Polynomial.X - Polynomial.C (v 2)) =
        Polynomial.X ^ 3 - Polynomial.C (v 0 + v 1 + v 2) * Polynomial.X ^ 2 +
          Polynomial.C (v 0 * v 1 + v 0 * v 2 + v 1 * v 2) * Polynomial.X -
          Polynomial.C (v 0 * v 1 * v 2) by simp only [map_add, map_mul]; ring]
    simp [Polynomial.coeff_X_pow, add_mul]
  rw [hc1, hc2] at hcoeff
  have hre := congrArg Complex.re hcoeff; simp [v] at hre
  exact ⟨r₁, z, hr₁_mem, by linarith [hr₁_mem.2, Gamma_four_thirds_lt_one], hz_im, hv_enum⟩

/-- Unconditional equivalence $G_{1/3}^{\mathrm{MR}}(t) = G_{1/3}^{\mathrm{R}}(t)$ on $(0, \infty)$
via Lerch's Laplace uniqueness theorem. -/
theorem eqOn_relaxationOneThirdMR_relaxationOneThirdR (μ : ℝ) {τ : ℝ} (hτ : 0 < τ)
    {r : Fin 3 → ℂ} (hr : IsRootEnumeration (rabotnovPoly 3 1) 3 r) :
    EqOn (relaxationOneThirdMR μ (paramB τ) (paramC τ (1 / 3))
        (cubicRoot (paramB τ) (paramC τ (1 / 3))))
      (relaxationOneThirdR μ τ r) (Ioi 0) := by
  let b := paramB τ; let c := paramC τ (1 / 3); let s_mr := cubicRoot b c
  have hb : 0 < b := paramB_pos hτ; have hc : 0 < c := paramC_pos hτ (by norm_num)
  let f : ℝ → ℝ := fun t ↦ (relaxationOneThirdMR μ b c s_mr t).re
  let g : ℝ → ℝ := fun t ↦ (relaxationOneThirdR μ τ r t).re
  have hg_eq : g = fun t ↦ (relaxationRational μ τ 3 1 r t).re :=
    funext fun t ↦ congrArg Complex.re (relaxationOneThirdR_eq_relaxationRational μ τ r t)
  have hf_cont : ContinuousOn f (Ioi 0) := Complex.continuous_re.comp_continuousOn
    ((continuousOn_relaxationOneThirdMR μ b c (cubicRoot_injective hb hc)).mono Ioi_subset_Ici_self)
  have hg_cont : ContinuousOn g (Ioi 0) := by
    rw [hg_eq]; exact Complex.continuous_re.comp_continuousOn
      (continuousOn_relaxationRational μ hτ (by decide) hr)
  let s₀ : ℝ := 1 + (∑ k : Fin 3, ‖s_mr k‖) + (∑ k : Fin 3, ‖r k‖ ^ 3) / τ
  have h1_nn : 0 ≤ ∑ k : Fin 3, ‖s_mr k‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have h2_nn : 0 ≤ (∑ k : Fin 3, ‖r k‖ ^ 3) / τ :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) 3) hτ.le
  have hs₀_pos : 0 < s₀ := by dsimp only [s₀]; linarith
  have hdom_mr : ∀ (s : ℝ), s₀ ≤ s → ∀ k : Fin 3, ‖s_mr k‖ < s := fun s hs k ↦ by
    have hle := Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ k) (f := (‖s_mr ·‖))
    dsimp only [s₀] at hs; linarith
  have hdom_r : ∀ (s : ℝ), s₀ ≤ s → ∀ k : Fin 3, ‖r k‖ < (s * τ) ^ (1 / ((3 : ℕ) : ℝ)) :=
    fun s hs k ↦ by
      have hle : ‖r k‖ ^ 3 ≤ ∑ j : Fin 3, ‖r j‖ ^ 3 :=
        Finset.single_le_sum (fun _ _ ↦ pow_nonneg (norm_nonneg _) 3) (Finset.mem_univ k)
      have hpow_lt : ‖r k‖ ^ 3 < s * τ :=
        lt_of_le_of_lt hle ((div_lt_iff₀ hτ).mp (by dsimp only [s₀] at hs; linarith))
      rw [show ‖r k‖ = (‖r k‖ ^ 3) ^ (1 / ((3 : ℕ) : ℝ)) by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; push_cast; norm_num]
      exact Real.rpow_lt_rpow (pow_nonneg (norm_nonneg _) 3) hpow_lt (by norm_num)
  have hf_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-(s₀ * t)) * f t) (Ioi 0) :=
    (integrableOn_exp_neg_mul_relaxationOneThirdMR_re μ hb hc hs₀_pos
      (hdom_mr s₀ le_rfl)).congr_fun (fun t _ ↦ by dsimp only [f, s_mr]; rw [neg_mul])
      measurableSet_Ioi
  have hg_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-(s₀ * t)) * g t) (Ioi 0) := by
    rw [hg_eq]; exact (integrableOn_exp_neg_mul_relaxationRational_re μ hτ hs₀_pos (by decide) hr
      (hdom_r s₀ le_rfl)).congr_fun (fun t _ ↦ by dsimp only; rw [neg_mul]) measurableSet_Ioi
  have hlap : ∀ s ≥ s₀, ∫ t in Ioi (0 : ℝ), Real.exp (-(s * t)) * f t =
      ∫ t in Ioi (0 : ℝ), Real.exp (-(s * t)) * g t := fun s hs ↦ by
    have hs_pos : 0 < s := hs₀_pos.trans_le hs
    rw [setIntegral_congr_fun measurableSet_Ioi (fun t _ ↦ show Real.exp (-(s * t)) * f t =
          Real.exp (-s * t) * f t by rw [neg_mul]),
      setIntegral_congr_fun measurableSet_Ioi (fun t _ ↦ show Real.exp (-(s * t)) * g t =
          Real.exp (-s * t) * g t by rw [neg_mul]),
      ← LaplaceTransform.realLaplaceTransform_def, ← LaplaceTransform.realLaplaceTransform_def,
      realLaplaceTransform_relaxationOneThirdMR_paramB_paramC μ hτ hs_pos (hdom_mr s hs), hg_eq,
      realLaplaceTransform_relaxationRational μ hτ hs_pos zero_lt_one (by decide) hr (hdom_r s hs)]
    norm_num
  have heq_re := eq_of_laplace_eq_of_continuousOn hf_cont hg_cont hf_int hg_int hlap
  intro t (ht : 0 < t)
  have hg_im : (relaxationOneThirdR μ τ r t).im = 0 := by
    rw [relaxationOneThirdR_eq_relaxationRational]
    exact relaxationRational_im_eq_zero μ hτ ht.le (by decide) hr
  exact Complex.ext (heq_re ht) ((relaxationOneThirdMR_im_eq_zero μ b c ht.le).trans hg_im.symm)

end Papers.arxiv_2408_06369
