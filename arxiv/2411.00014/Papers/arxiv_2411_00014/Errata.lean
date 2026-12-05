module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dharmendra Kumar Singh, "On Generalized
   Free Electron Laser Equation", arXiv:2411.00014, https://arxiv.org/abs/2411.00014. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.IncompleteMittagLeffler
public import PaperLib.Analysis.SpecialFunctions.IncompleteWright
public import Papers.arxiv_2411_00014.Definitions
public import Papers.arxiv_2411_00014.PowerPrabhakarSeries

/-!
# Counterexamples and Sharp Repairs for Source Discrepancies (`arXiv:2411.00014`)

Formal verification of counterexamples and sharp repaired statements for the three mathematical
discrepancies recorded in `README.md#formalization-notes` for Dharmendra Kumar Singh,
*On Generalized Free Electron Laser Equation* (`arXiv:2411.00014v1`, compiled source
`Sintu_1980_=+.tex`):

1. **Equations `(2.5)`, `(2.7)`, `(2.19)`, and `(2.21)` (`Sintu_1980_=+.tex`, lines 194, 200,
   294, and 300)**: replacing the $k$-th Cauchy-convolution kernel
   $E_{\rho, \beta}^{[c; x]\star k}(z)$ with
   $\frac{1}{\Gamma(ck)} {}_1\overline{\Psi}_1\bigl[\begin{smallmatrix}[ck, 1; xk]\\
   (\beta, \rho)\end{smallmatrix}\bigm| z\bigr]$ fails for $x > 0$ and $k \ge 2$ (specifically at
   $c = 1, x = 1, k = 2, \rho = 1, \beta = 1, z = 0$, where the left-hand side is $\mathrm{e}^{-2}$
   while the right-hand side is $3\mathrm{e}^{-2}$), and holds identically when $x = 0$ ($k \ge 1$)
   or when $k = 1$ ($x \ge 0$).
2. **Equation `(2.16)` (`Sintu_1980_=+.tex`, line 283)**: printing the initial condition as
   $\frac{d^a}{d\mu^a} h(\mu)\big|_{\mu = 0} = a_r$ for $r = 1, \dots, n - 1$ instead of
   $h^{(r)}(0^+) = a_r$ for $r = 0, \dots, n - 1$ (as used in `(1.7)` and `(2.17)`) leaves the
   index set empty when $n = 1$ ($0 < a \le 1$) and fails to determine a unique solution even for
   $h'(\mu) = 0$.
3. **Theorem 2.2 source regularity (`Sintu_1980_=+.tex`, lines 273–288)**: assuming only
   continuity of $g$ on $[0, T]$ when $n - 1 < a < n$ and $\delta \ne 0$ does not guarantee
   $I_{0+}^a g \in C^n((0, T))$ as required for the classical Caputo derivative `(1.6)`.

## Main declarations

- `Papers.«arxiv-2411.00014».erratum_foxWright_cauchyConv_counterexample`: counterexample at
  $c = 1, x = 1, k = 2, \rho = 1, \beta = 1, z = 0$ to the unrestricted Fox–Wright substitution
  in `(2.5)`, `(2.7)`, `(2.19)`, and `(2.21)`.
- `Papers.«arxiv-2411.00014».erratum_foxWright_cauchyConv_repaired_zero_right`: sharp repaired
  identity at $x = 0$ for all $k \ge 1$.
- `Papers.«arxiv-2411.00014».erratum_foxWright_cauchyConv_repaired_k_one`: sharp repaired identity
  at $k = 1$ for all $x \ge 0$.
- `Papers.«arxiv-2411.00014».erratum_caputo_init_condition_counterexample`: counterexample at
  $n = 1, a = 1, \omega = 0, \delta = 0$ showing non-uniqueness under the misprinted initial
  condition `(2.16)`.
- `Papers.«arxiv-2411.00014».erratum_caputo_source_regularity_counterexample`: counterexample at
  $n = 1, a = 1/2, \omega = 0, \delta = 1$ with $g(t) = \max(0, t - 1/2)^{1/4} \in C([0, 1])$
  whose explicit solution `(2.17)` fails to be differentiable at $\mu = 1/2 \in (0, 1)$.

## Source correspondence

- Equations `(2.5)`, `(2.7)`, `(2.19)`, `(2.21)` (`Sintu_1980_=+.tex`, lines 194, 200, 294, 300).
- Equation `(2.16)` (`Sintu_1980_=+.tex`, line 283).
- Theorem 2.2, equations `(2.15)` and `(2.17)` (`Sintu_1980_=+.tex`, lines 273–288).

## Formalization Notes

See `README.md#formalization-notes` for full prose documentation of all three items.
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2411_00014

/-! ### Item 1: Fox–Wright Substitution in `(2.5)`, `(2.7)`, `(2.19)`, and `(2.21)` -/

/-- Counterexample to the unrestricted Fox–Wright substitution in `(2.5)`, `(2.7)`, `(2.19)`,
and `(2.21)` (`Sintu_1980_=+.tex`, lines 194, 200, 294, and 300): at $c = 1$, $x = 1$, $k = 2$,
$\rho = 1$, $\beta = 1$, and $z = 0$, the $2$-fold Cauchy-convolution Prabhakar value is
$\mathrm{e}^{-2}$, whereas
$\frac{1}{\Gamma(2)} {}_1\overline{\Psi}_1\bigl[\begin{smallmatrix}[2, 1; 2]\\
(1, 1)\end{smallmatrix}\bigm| 0\bigr] = 3\mathrm{e}^{-2} \ne \mathrm{e}^{-2}$. -/
theorem erratum_foxWright_cauchyConv_counterexample :
    Complex.cauchyConvPrabhakar 1 1 1 1 2 0 ≠
      (Complex.Gamma ((1 : ℂ) * (2 : ℕ)))⁻¹ *
        Complex.foxWrightUpper ![((1 : ℂ) * (2 : ℕ), 1)] ![(1, 1)] ![some (1 * 2)] ![none] 0 := by
  have hlhs : Complex.cauchyConvPrabhakar 1 1 1 1 2 0 = Complex.exp (-2) := by
    rw [Complex.cauchyConvPrabhakar_zero,
      ← Complex.cauchyConvPow_zero_right (Complex.incompletePochhammerTerm 1 1) 2,
      Complex.cauchyConvPow_incompletePochhammerTerm_one_two_zero_eq,
      Complex.Gamma_one, div_one]
  have hrhs :
      (Complex.Gamma ((1 : ℂ) * (2 : ℕ)))⁻¹ *
        Complex.foxWrightUpper ![((1 : ℂ) * (2 : ℕ), 1)] ![(1, 1)] ![some (1 * 2)] ![none] 0 =
      3 * Complex.exp (-2) := by
    rw [Complex.foxWrightUpper_zero]
    simp only [Fin.prod_univ_one, Matrix.cons_val_zero, Complex.gammaOrUpper_some,
      Complex.gammaOrUpper_none, Complex.Gamma_one, div_one]
    rw [show (1 : ℂ) * (2 : ℕ) = ((1 : ℕ) : ℂ) + 1 by norm_num,
      show (1 : ℝ) * 2 = 2 by norm_num,
      Complex.Gamma_nat_eq_factorial, Complex.upperIncompleteGamma_nat_add_one 1 (by norm_num)]
    norm_num [Finset.sum_range_succ, Nat.factorial]
    ring
  rw [hlhs, hrhs]
  intro h_eq
  have hre := congrArg Complex.re h_eq
  have hre1 : (Complex.exp (-2)).re = Real.exp (-2) := by
    rw [show (-2 : ℂ) = ((-2 : ℝ) : ℂ) by norm_num, Complex.exp_ofReal_re]
  have hre2 : (3 * Complex.exp (-2)).re = 3 * Real.exp (-2) := by
    rw [show (3 : ℂ) * Complex.exp (-2) = ((3 * Real.exp (-2) : ℝ) : ℂ) by
      push_cast; norm_num, Complex.ofReal_re]
  rw [hre1, hre2] at hre
  have hexp_pos : 0 < Real.exp (-2) := Real.exp_pos (-2)
  linarith

/-- Sharp repaired Fox–Wright identity at $x = 0$ (`(2.5)`, `(2.7)`, `(2.19)`, `(2.21)`): for
$\mathrm{Re}(c) > 0$, $\rho > 0$, and $k \ge 1$,
$E_{\rho, \beta}^{[c; 0]\star k}(z) =
\frac{1}{\Gamma(ck)} {}_1\overline{\Psi}_1\bigl[\begin{smallmatrix}[ck, 1; 0]\\
(\beta, \rho)\end{smallmatrix}\bigm| z\bigr]$. -/
theorem erratum_foxWright_cauchyConv_repaired_zero_right {c : ℂ} (hc : 0 < c.re) {ρ : ℝ}
    (hρ : 0 < ρ) {k : ℕ} (hk : 1 ≤ k) (β z : ℂ) :
    Complex.cauchyConvPrabhakar (ρ : ℂ) β c 0 k z =
      (Complex.Gamma (c * (k : ℂ)))⁻¹ *
        Complex.foxWrightUpper ![(c * (k : ℂ), 1)] ![(β, ρ)] ![some 0] ![none] z := by
  have hck : 0 < (c * (k : ℂ)).re := by
    simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith
  rw [Complex.cauchyConvPrabhakar_zero_right (ρ : ℂ) β hc le_rfl k z, mul_comm (k : ℂ) c,
    Complex.prabhakar_eq_div_foxWright hρ β hck z]
  congr 1
  symm
  rw [Complex.foxWrightUpper_def, Complex.foxWright_def]
  refine tsum_congr fun n ↦ ?_
  rw [Complex.foxWrightUpperCoeff_def, Complex.foxWrightCoeff_def]
  simp only [Fin.prod_univ_one, Matrix.cons_val_zero, Complex.gammaOrUpper_some,
    Complex.gammaOrUpper_none, Complex.ofReal_one, one_mul]
  have hre_n : 0 < (c * (k : ℂ) + (n : ℂ)).re := by
    simp only [Complex.add_re, Complex.natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [Complex.upperIncompleteGamma_zero_right hre_n]

/-- Sharp repaired Fox–Wright identity at $k = 1$ (`(2.5)`, `(2.7)`, `(2.19)`, `(2.21)`): for
$\mathrm{Re}(c) > 0$, $\rho > 0$, and $x \ge 0$,
$E_{\rho, \beta}^{[c; x]\star 1}(z) =
\frac{1}{\Gamma(c)} {}_1\overline{\Psi}_1\bigl[\begin{smallmatrix}[c, 1; x]\\
(\beta, \rho)\end{smallmatrix}\bigm| z\bigr]$. -/
theorem erratum_foxWright_cauchyConv_repaired_k_one {ρ : ℝ} (hρ : 0 < ρ) (β c : ℂ)
    (x : ℝ) (z : ℂ) :
    Complex.cauchyConvPrabhakar (ρ : ℂ) β c x 1 z =
      (Complex.Gamma c)⁻¹ *
        Complex.foxWrightUpper ![(c, 1)] ![(β, ρ)] ![some x] ![none] z := by
  rw [Complex.cauchyConvPrabhakar_one_order, Complex.upperIncompleteMittagLeffler_def,
    Complex.tsum_upperIncompletePochhammer_eq_inv_Gamma_mul_foxWrightUpper hρ β c x z]

/-! ### Item 2: Initial Condition Order and Index Range in `(2.16)` -/

/-- Counterexample to the misprinted initial condition `(2.16)` (`Sintu_1980_=+.tex`, line 283),
which writes $\frac{d^a}{d\mu^a} h(\mu)\big|_{\mu = 0} = a_r$ for $r = 1, \dots, n - 1$: at
$n = 1$, $a = 1$, $\omega = 0$, $\delta = 0$, the index range
$r \in \{1, \dots, n - 1\} = \emptyset$ is empty, and both $h_0(\mu) = 0$ and $h_1(\mu) = 1$
satisfy ${}^C D_{0+}^1 h(\mu) = 0$ on $(0, 1)$, satisfy
$\lim_{\mu \to 0^+} ({}^C D_{0+}^1 h)(\mu) = 0$, and satisfy the vacuous $r \in \{1, \dots, 0\}$
condition, yet $h_1(1/2) \ne h_0(1/2)$. -/
theorem erratum_caputo_init_condition_counterexample :
    let h₀ : ℝ → ℂ := fun _ ↦ 0
    let h₁ : ℝ → ℂ := fun _ ↦ 1
    (∀ μ ∈ Set.Ioo (0 : ℝ) 1, caputoDeriv 1 1 h₀ μ = 0) ∧
      (∀ μ ∈ Set.Ioo (0 : ℝ) 1, caputoDeriv 1 1 h₁ μ = 0) ∧
      Tendsto (caputoDeriv 1 1 h₀) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (caputoDeriv 1 1 h₁) (𝓝[>] 0) (𝓝 0) ∧
      (∀ r ∈ Finset.Icc (1 : ℕ) (1 - 1), Tendsto (caputoDeriv 1 1 h₀) (𝓝[>] 0) (𝓝 (r : ℂ))) ∧
      (∀ r ∈ Finset.Icc (1 : ℕ) (1 - 1), Tendsto (caputoDeriv 1 1 h₁) (𝓝[>] 0) (𝓝 (r : ℂ))) ∧
      h₁ (1 / 2) ≠ h₀ (1 / 2) := by
  dsimp only
  have hcap₀ : caputoDeriv 1 1 (fun _ : ℝ ↦ (0 : ℂ)) = fun _ : ℝ ↦ (0 : ℂ) := by
    ext μ; exact caputoDeriv_const le_rfl 1 0 μ
  have hcap₁ : caputoDeriv 1 1 (fun _ : ℝ ↦ (1 : ℂ)) = fun _ : ℝ ↦ (0 : ℂ) := by
    ext μ; exact caputoDeriv_const le_rfl 1 1 μ
  refine ⟨fun μ _ ↦ by simp [hcap₀], fun μ _ ↦ by simp [hcap₁], ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcap₀]; exact tendsto_const_nhds
  · rw [hcap₁]; exact tendsto_const_nhds
  · intro r hr; simp only [Nat.sub_self, Finset.mem_Icc] at hr; omega
  · intro r hr; simp only [Nat.sub_self, Finset.mem_Icc] at hr; omega
  · norm_num

/-! ### Item 3: Source Regularity Requirement for Theorem 2.2 (`(2.15)`–`(2.17)`) -/

/-- Counterexample showing that continuity of the forcing term $g$ on $[0, 1]$ alone does not
suffice for classical $C^n((0, 1))$ differentiability of the explicit solution `(2.17)` in
Theorem 2.2 (`Sintu_1980_=+.tex`, lines 273–288) when $n - 1 < a < n$ and $\delta \ne 0$: at
$n = 1$, $a = 1/2$, $b = 1$, $c = 1$, $\omega = 0$, $\rho = 1$, $x = 0$, $\zeta = 0$, $a_0 = 0$,
and $\delta = 1$, the function $g(t) = \max(0, t - 1/2)^{1/4}$ is continuous on $[0, 1]$, yet
`caputoFELSolution 1 (1 / 2) 1 1 0 1 0 0 (fun _ ↦ 0) 1 g` vanishes at $\mu = 1/2$ and grows at
least like $c_0 (\mu - 1/2)^{3/4}$ for $\mu > 1/2$, hence is not differentiable at $\mu = 1/2$. -/
theorem erratum_caputo_source_regularity_counterexample :
    let g : ℝ → ℂ := fun t ↦ (((max (0 : ℝ) (t - 1 / 2)) ^ (1 / 4 : ℝ) : ℝ) : ℂ)
    let h : ℝ → ℂ := fun μ ↦
      (∑ r ∈ Finset.range 1,
        (0 : ℂ) * powCauchyPrabhakar (r : ℂ) ((1 / 2 : ℂ) + 1) 1 0 1 0 0 μ) +
        1 * ∫ t in (0 : ℝ)..μ,
          powCauchyPrabhakar ((1 / 2 : ℂ) - 1) ((1 / 2 : ℂ) + 1) 1 0 1 0 0 (μ - t) * g t
    ContinuousOn g (Icc 0 1) ∧
      h (1 / 2) = 0 ∧
      (∀ μ ∈ Ioo (1 / 2 : ℝ) 1,
        (((μ - 1 / 2) / 2) ^ (3 / 4 : ℝ) / 2) / Real.Gamma (1 / 2 : ℝ) ≤ (h μ).re) ∧
      ¬ DifferentiableAt ℝ h (1 / 2) := by
  dsimp only
  let g : ℝ → ℂ := fun t ↦ (((max (0 : ℝ) (t - 1 / 2)) ^ (1 / 4 : ℝ) : ℝ) : ℂ)
  let h : ℝ → ℂ := fun μ ↦
    (∑ r ∈ Finset.range 1,
      (0 : ℂ) * powCauchyPrabhakar (r : ℂ) ((1 / 2 : ℂ) + 1) 1 0 1 0 0 μ) +
      1 * ∫ t in (0 : ℝ)..μ,
        powCauchyPrabhakar ((1 / 2 : ℂ) - 1) ((1 / 2 : ℂ) + 1) 1 0 1 0 0 (μ - t) * g t
  have hg_cont : Continuous g :=
    Complex.continuous_ofReal.comp
      ((continuous_const.max (continuous_id.sub continuous_const)).rpow_const fun _ ↦
        Or.inr (by norm_num))
  have hker : ∀ {t : ℝ}, 0 < t →
      powCauchyPrabhakar ((1 / 2 : ℂ) - 1) ((1 / 2 : ℂ) + 1) 1 0 1 0 0 t =
        ((t ^ ((1 / 2 : ℝ) - 1) / Real.Gamma (1 / 2 : ℝ) : ℝ) : ℂ) := by
    intro t ht
    rw [powCauchyPrabhakar_def, tsum_eq_single 0]
    · simp only [pow_zero, one_mul, Nat.cast_zero, mul_zero, add_zero, sub_add_cancel,
        Complex.cauchyConvPrabhakar_zero_order, Complex.ofReal_div]
      have hhalf : (1 : ℂ) * 2⁻¹ = ((1 / 2 : ℝ) : ℂ) := by push_cast; norm_num
      rw [div_eq_mul_inv, Complex.ofReal_cpow ht.le, hhalf, Complex.Gamma_ofReal]
      push_cast; ring
    · intro k hk
      simp [zero_pow hk]
  have hh_eq : ∀ {μ : ℝ}, 0 ≤ μ →
      h μ = ((∫ t in (0 : ℝ)..μ,
        ((μ - t) ^ ((1 / 2 : ℝ) - 1) / Real.Gamma (1 / 2 : ℝ)) *
          (max (0 : ℝ) (t - 1 / 2)) ^ (1 / 4 : ℝ) : ℝ) : ℂ) := by
    intro μ hμ
    simp only [h, g, Finset.range_one, Finset.sum_singleton, zero_mul, zero_add, one_mul]
    rw [← intervalIntegral.integral_ofReal, intervalIntegral.integral_of_le hμ,
      intervalIntegral.integral_of_le hμ, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [hker (sub_pos.mpr ht.2), Complex.ofReal_mul]
  have hh_half : h (1 / 2) = 0 := by
    rw [hh_eq (by norm_num), intervalIntegral.integral_of_le (by norm_num)]
    have hzero : ∫ t in Ioc (0 : ℝ) (1 / 2 : ℝ),
        (((1 / 2 : ℝ) - t) ^ ((1 / 2 : ℝ) - 1) / Real.Gamma (1 / 2 : ℝ)) *
          (max (0 : ℝ) (t - 1 / 2)) ^ (1 / 4 : ℝ) = 0 := by
      have hcongr : ∫ t in Ioc (0 : ℝ) (1 / 2 : ℝ),
          (((1 / 2 : ℝ) - t) ^ ((1 / 2 : ℝ) - 1) / Real.Gamma (1 / 2 : ℝ)) *
            (max (0 : ℝ) (t - 1 / 2)) ^ (1 / 4 : ℝ) =
          ∫ _t in Ioc (0 : ℝ) (1 / 2 : ℝ), (0 : ℝ) := by
        refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
        rw [max_eq_left (by linarith [ht.2]), Real.zero_rpow (by norm_num), mul_zero]
      rw [hcongr]; simp
    rw [hzero, Complex.ofReal_zero]
  have hG_pos : 0 < Real.Gamma (1 / 2 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hh_lower : ∀ μ ∈ Ioo (1 / 2 : ℝ) 1,
      (((μ - 1 / 2) / 2) ^ (3 / 4 : ℝ) / 2) / Real.Gamma (1 / 2 : ℝ) ≤ (h μ).re := by
    intro μ hμ
    have hμ0 : 0 ≤ μ := by linarith [hμ.1]
    rw [hh_eq hμ0, Complex.ofReal_re]
    set f : ℝ → ℝ := fun t ↦
      ((μ - t) ^ ((1 / 2 : ℝ) - 1) / Real.Gamma (1 / 2 : ℝ)) *
        (max (0 : ℝ) (t - 1 / 2)) ^ (1 / 4 : ℝ)
    set m : ℝ := (1 / 2 + μ) / 2
    set δ₀ : ℝ := (μ - 1 / 2) / 2
    have hδ₀ : 0 < δ₀ := by dsimp only [δ₀]; linarith [hμ.1]
    have hm1 : 1 / 2 ≤ m := by dsimp only [m]; linarith [hμ.1]
    have hm2 : m ≤ μ := by dsimp only [m]; linarith [hμ.1]
    have hf_int : IntervalIntegrable f volume 0 μ := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hμ0]
      have hpow : IntegrableOn (fun t : ℝ ↦ (μ - t) ^ ((1 / 2 : ℝ) - 1)) (Ioo 0 μ) := by
        rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hμ0]
        simpa [sub_self] using (intervalIntegral.intervalIntegrable_rpow'
          (a := 0) (b := μ) (by norm_num : (-1 : ℝ) < (1 / 2 : ℝ) - 1)).comp_sub_left μ |>.symm
      refine (hpow.const_mul (Real.Gamma (1 / 2 : ℝ))⁻¹).mono' ?_ ?_
      · refine (((continuousOn_const.sub continuousOn_id).rpow_const
          fun t (ht : t ∈ Ioo 0 μ) ↦ Or.inl (sub_ne_zero.mpr (ne_of_gt ht.2))).div_const _).mul
          ((continuous_const.max (continuous_id.sub continuous_const)).continuousOn.rpow_const
            fun _ _ ↦ Or.inr (by norm_num)) |>.aestronglyMeasurable measurableSet_Ioo
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have hsub : 0 ≤ μ - t := sub_nonneg.mpr ht.2.le
        have hmax0 : 0 ≤ max (0 : ℝ) (t - 1 / 2) := le_max_left 0 _
        have hmax1 : max (0 : ℝ) (t - 1 / 2) ≤ 1 :=
          max_le zero_le_one (by linarith [ht.2, hμ.2])
        have hr1 : 0 ≤ (max (0 : ℝ) (t - 1 / 2)) ^ (1 / 4 : ℝ) := Real.rpow_nonneg hmax0 _
        have hr2 : (max (0 : ℝ) (t - 1 / 2)) ^ (1 / 4 : ℝ) ≤ 1 :=
          Real.rpow_le_one hmax0 hmax1 (by norm_num)
        rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg (Real.rpow_nonneg hsub _) hG_pos.le) hr1),
          div_eq_inv_mul]
        exact mul_le_of_le_one_right (mul_nonneg (inv_nonneg.mpr hG_pos.le)
          (Real.rpow_nonneg hsub _)) hr2
    have h0_half : (0 : ℝ) ≤ 1 / 2 := by norm_num
    have hf_0_half : IntervalIntegrable f volume 0 (1 / 2) :=
      hf_int.mono_set (by
        rw [uIcc_of_le h0_half, uIcc_of_le hμ0]
        exact Icc_subset_Icc_right hμ.1.le)
    have hf_half_μ : IntervalIntegrable f volume (1 / 2) μ :=
      hf_int.mono_set (by
        rw [uIcc_of_le hμ.1.le, uIcc_of_le hμ0]
        exact Icc_subset_Icc_left h0_half)
    have hf_half_m : IntervalIntegrable f volume (1 / 2) m :=
      hf_int.mono_set (by
        rw [uIcc_of_le hm1, uIcc_of_le hμ0]
        exact Icc_subset_Icc h0_half hm2)
    have hf_m_μ : IntervalIntegrable f volume m μ :=
      hf_int.mono_set (by
        rw [uIcc_of_le hm2, uIcc_of_le hμ0]
        exact Icc_subset_Icc_left (h0_half.trans hm1))
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals hf_0_half hf_half_μ
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals hf_half_m hf_m_μ
    have hint0 : ∫ t in (0 : ℝ)..(1 / 2 : ℝ), f t = 0 := by
      rw [intervalIntegral.integral_of_le (by norm_num)]
      have hcongr : ∫ t in Ioc (0 : ℝ) (1 / 2 : ℝ), f t =
          ∫ _t in Ioc (0 : ℝ) (1 / 2 : ℝ), (0 : ℝ) := by
        refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
        dsimp only [f]
        rw [max_eq_left (by linarith [ht.2]), Real.zero_rpow (by norm_num), mul_zero]
      rw [hcongr]; simp
    have hint1 : 0 ≤ ∫ t in (1 / 2 : ℝ)..m, f t := by
      refine intervalIntegral.integral_nonneg hm1 fun t ht ↦ ?_
      exact mul_nonneg (div_nonneg (Real.rpow_nonneg (by linarith [ht.2, hm2]) _) hG_pos.le)
        (Real.rpow_nonneg (le_max_left 0 _) _)
    have hint2 : (δ₀ ^ (3 / 4 : ℝ) / 2) / Real.Gamma (1 / 2 : ℝ) ≤ ∫ t in m..μ, f t := by
      set m' : ℝ := (m + μ) / 2
      have hm'_lo : m ≤ m' := by dsimp only [m']; linarith [hδ₀]
      have hm'_hi : m' ≤ μ := by dsimp only [m']; linarith [hδ₀]
      have hf_m_m' : IntervalIntegrable f volume m m' :=
        hf_int.mono_set (by
          rw [uIcc_of_le hm'_lo, uIcc_of_le hμ0]
          exact Icc_subset_Icc (h0_half.trans hm1) hm'_hi)
      have hf_m'_μ : IntervalIntegrable f volume m' μ :=
        hf_int.mono_set (by
          rw [uIcc_of_le hm'_hi, uIcc_of_le hμ0]
          exact Icc_subset_Icc_left ((h0_half.trans hm1).trans hm'_lo))
      have hsplit3 := intervalIntegral.integral_add_adjacent_intervals hf_m_m' hf_m'_μ
      have hint_tail : 0 ≤ ∫ t in m'..μ, f t := by
        refine intervalIntegral.integral_nonneg hm'_hi fun t ht ↦ ?_
        exact mul_nonneg (div_nonneg (Real.rpow_nonneg (by linarith [ht.2]) _) hG_pos.le)
          (Real.rpow_nonneg (le_max_left 0 _) _)
      set c_lb : ℝ := (δ₀ ^ ((1 / 2 : ℝ) - 1) / Real.Gamma (1 / 2 : ℝ)) * δ₀ ^ (1 / 4 : ℝ)
      have hmono := intervalIntegral.integral_mono_on hm'_lo (intervalIntegrable_const (c := c_lb))
        hf_m_m' fun t ht ↦ ?_
      · rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
        have hlen : m' - m = δ₀ / 2 := by dsimp only [m', m, δ₀]; ring
        have hcalc : (m' - m) * c_lb = (δ₀ ^ (3 / 4 : ℝ) / 2) / Real.Gamma (1 / 2 : ℝ) := by
          dsimp only [c_lb]
          rw [hlen]
          calc (δ₀ / 2) * ((δ₀ ^ ((1 / 2 : ℝ) - 1) / Real.Gamma (1 / 2 : ℝ)) * δ₀ ^ (1 / 4 : ℝ))
              = ((δ₀ ^ (1 : ℝ) * δ₀ ^ ((1 / 2 : ℝ) - 1) * δ₀ ^ (1 / 4 : ℝ)) / 2) /
                  Real.Gamma (1 / 2 : ℝ) := by rw [Real.rpow_one]; ring
            _ = (δ₀ ^ ((1 : ℝ) + ((1 / 2 : ℝ) - 1) + 1 / 4) / 2) /
                  Real.Gamma (1 / 2 : ℝ) := by
                rw [← Real.rpow_add hδ₀, ← Real.rpow_add hδ₀]
            _ = (δ₀ ^ (3 / 4 : ℝ) / 2) / Real.Gamma (1 / 2 : ℝ) := by norm_num
        linarith
      · have ht1 : δ₀ ≤ max (0 : ℝ) (t - 1 / 2) := by
          refine le_trans ?_ (le_max_right 0 (t - 1 / 2))
          have hm_sub : m - 1 / 2 = δ₀ := by dsimp only [m, δ₀]; ring
          linarith [ht.1]
        have hr_a : δ₀ ^ (1 / 4 : ℝ) ≤ (max (0 : ℝ) (t - 1 / 2)) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow hδ₀.le ht1 (by norm_num)
        have hsub_pos : 0 < μ - t := by
          have hm'_sub : μ - m' = δ₀ / 2 := by dsimp only [m', m, δ₀]; ring
          linarith [ht.2, hδ₀]
        have hsub_le : μ - t ≤ δ₀ := by
          have hm_sub : μ - m = δ₀ := by dsimp only [m, δ₀]; ring
          linarith [ht.1]
        have hr_b : δ₀ ^ ((1 / 2 : ℝ) - 1) ≤ (μ - t) ^ ((1 / 2 : ℝ) - 1) :=
          Real.rpow_le_rpow_of_nonpos hsub_pos hsub_le (by norm_num)
        exact mul_le_mul (div_le_div_of_nonneg_right hr_b hG_pos.le) hr_a
          (Real.rpow_nonneg hδ₀.le _)
          (div_nonneg (Real.rpow_nonneg hsub_pos.le _) hG_pos.le)
    linarith
  have hndiff : ¬ DifferentiableAt ℝ h (1 / 2) := by
    intro hd
    have hd_re : DifferentiableAt ℝ (fun μ : ℝ ↦ (h μ).re) (1 / 2) :=
      Complex.reCLM.differentiableAt.comp (1 / 2) hd
    have hslope_nhds :
        Tendsto (fun s : ℝ ↦ s⁻¹ • ((h (1 / 2 + s)).re - (h (1 / 2)).re))
          (𝓝[>] (0 : ℝ)) (𝓝 (deriv (fun μ : ℝ ↦ (h μ).re) (1 / 2))) :=
      hd_re.hasDerivAt.tendsto_slope_zero.mono_left
        (nhdsWithin_mono (0 : ℝ) fun _ (hs : 0 < _) ↦ ne_of_gt hs)
    have hc₀ : 0 < ((1 / 2 : ℝ) ^ (3 / 4 : ℝ) / 2) / Real.Gamma (1 / 2 : ℝ) :=
      div_pos (div_pos (Real.rpow_pos_of_pos (by norm_num) _) (by norm_num)) hG_pos
    have htop :
        Tendsto (fun s : ℝ ↦ (((1 / 2 : ℝ) ^ (3 / 4 : ℝ) / 2) / Real.Gamma (1 / 2 : ℝ)) *
          s ^ (-1 / 4 : ℝ)) (𝓝[>] (0 : ℝ)) atTop := by
      have hpow_top : Tendsto (fun s : ℝ ↦ s ^ (-1 / 4 : ℝ)) (𝓝[>] (0 : ℝ)) atTop := by
        have h1 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_inv_nhdsGT_zero
        refine h1.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
        dsimp only [Function.comp_apply]
        rw [Real.inv_rpow hs.le, ← Real.rpow_neg hs.le]
        ring_nf
      exact hpow_top.const_mul_atTop hc₀
    have hslope_top :
        Tendsto (fun s : ℝ ↦ s⁻¹ • ((h (1 / 2 + s)).re - (h (1 / 2)).re))
          (𝓝[>] (0 : ℝ)) atTop := by
      refine tendsto_atTop_mono' (𝓝[>] (0 : ℝ)) ?_ htop
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with s hs
      have hs_mem : 1 / 2 + s ∈ Ioo (1 / 2 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hlb := hh_lower (1 / 2 + s) hs_mem
      have hsub_s : (1 / 2 + s - 1 / 2) / 2 = s / 2 := by ring
      rw [hsub_s, Real.div_rpow hs.1.le (by norm_num)] at hlb
      rw [hh_half, Complex.zero_re, sub_zero, smul_eq_mul]
      have hs_rpow : s⁻¹ * s ^ (3 / 4 : ℝ) = s ^ (-1 / 4 : ℝ) := by
        calc s⁻¹ * s ^ (3 / 4 : ℝ)
            = s ^ (-1 : ℝ) * s ^ (3 / 4 : ℝ) := by rw [Real.rpow_neg_one]
          _ = s ^ ((-1 : ℝ) + 3 / 4) := (Real.rpow_add hs.1 (-1 : ℝ) (3 / 4 : ℝ)).symm
          _ = s ^ (-1 / 4 : ℝ) := by norm_num
      calc (((1 / 2 : ℝ) ^ (3 / 4 : ℝ) / 2) / Real.Gamma (1 / 2 : ℝ)) * s ^ (-1 / 4 : ℝ)
          = (((1 / 2 : ℝ) ^ (3 / 4 : ℝ) / 2) / Real.Gamma (1 / 2 : ℝ)) *
              (s⁻¹ * s ^ (3 / 4 : ℝ)) := by rw [hs_rpow]
        _ = s⁻¹ * (((s ^ (3 / 4 : ℝ) / (2 : ℝ) ^ (3 / 4 : ℝ)) / 2) / Real.Gamma (1 / 2 : ℝ)) := by
            rw [one_div, Real.inv_rpow (by norm_num)]; ring
        _ ≤ s⁻¹ * (h (1 / 2 + s)).re :=
            mul_le_mul_of_nonneg_left hlb (inv_nonneg.mpr hs.1.le)
    exact not_tendsto_atTop_of_tendsto_nhds hslope_nhds hslope_top
  exact ⟨hg_cont.continuousOn, hh_half, hh_lower, hndiff⟩

end Papers.arxiv_2411_00014
