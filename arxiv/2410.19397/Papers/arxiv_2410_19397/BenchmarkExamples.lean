module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Orazbek Narbek, Samat A. Kassabek, Targyn
   Nauryz, "A collocation heat polynomials method for one-dimensional inverse Stefan problems",
   arXiv:2410.19397v1, https://arxiv.org/abs/2410.19397v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_19397.StefanProblem
public import PaperLib.Analysis.PDE.HeatPolynomial.StripConvergence
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# RMS Relative Error Metrics and Analytical Stefan Benchmarks (Examples 4.1 & 4.2)

Formalization of the root mean square relative error metrics and the two analytical one-phase
Stefan benchmark problems from Section 4 of Orazbek Narbek, Samat A. Kassabek, and Targyn Nauryz,
*A collocation heat polynomials method for one-dimensional inverse Stefan problems*
(`arXiv:2410.19397v1`).

## Main declarations

- `Papers.arxiv_2410_19397.rmsRelErrorDomain` and
  `Papers.arxiv_2410_19397.rmsRelErrorFlux`: the root mean square relative errors $\Delta u$
  and $\Delta P$ defined in Section 4, with non-negativity and exact-match vanishing.
- `Papers.arxiv_2410_19397.example1Boundary`, `Papers.arxiv_2410_19397.example1Temp`,
  `Papers.arxiv_2410_19397.example1Init`, `Papers.arxiv_2410_19397.example1Flux`, and
  `Papers.arxiv_2410_19397.example1_isOnePhaseStefanSolution`: complete verification of the
  traveling-wave exponential Stefan benchmark (Example 4.1), together with its exact globally
  convergent Widder heat-polynomial expansion (`example1Coeffs`, `example1Coeffs_isWidderStripSeq`,
  `heatPolySeries_example1Coeffs_eq`).
- `Papers.arxiv_2410_19397.IsNeumannRoot`, `Papers.arxiv_2410_19397.exists_neumannRoot`,
  `Papers.arxiv_2410_19397.existsUnique_neumannRoot`, `Papers.arxiv_2410_19397.example2Boundary`,
  `Papers.arxiv_2410_19397.example2Temp`, `Papers.arxiv_2410_19397.example2Init`,
  `Papers.arxiv_2410_19397.example2Flux`, and
  `Papers.arxiv_2410_19397.example2_isOnePhaseStefanSolution`: existence and uniqueness of the
  Neumann transcendental similarity parameter $\alpha > 0$ ($\sqrt{\pi} \alpha e^{\alpha^2}
  \mathrm{erf}(\alpha) = 1$) and complete verification of the self-similar error-function
  Stefan benchmark (Example 4.2).

## Source correspondence

* `Solution_of_the_inverse_Stefan_problems_by_HPM.tex`:
  * Section 4 (RMS relative errors $\Delta u$ and $\Delta P$): `rmsRelErrorDomain`,
    `rmsRelErrorFlux`.
  * Section 4.1 (Example 4.1, Eq. (10)): `example1Boundary`, `example1Temp`, `example1Init`,
    `example1Flux`, `example1_isOnePhaseStefanSolution`, `example1_isInverseStefanSolution`,
    `example1Coeffs`, `example1Coeffs_isWidderStripSeq`, `heatPolySeries_example1Coeffs_eq`.
  * Section 4.2 (Example 4.2): `IsNeumannRoot`, `exists_neumannRoot`,
    `existsUnique_neumannRoot`, `example2Boundary`, `example2Temp`, `example2Init`,
    `example2Flux`, `example2_isOnePhaseStefanSolution`, `example2_isInverseStefanSolution`.
-/

public section

noncomputable section

open scoped ContDiff

namespace Papers.arxiv_2410_19397

/-! ### Section 4.0: Root Mean Square Relative Error Metrics $\Delta u$ and $\Delta P$ -/

/-- Root mean square relative error $\Delta u$ of a reconstructed temperature distribution
$u_N(x, t)$ relative to $u(x, t)$ over the moving domain $D$:
$\Delta u = \left(\frac{\iint_D (u(x, t) - u_N(x, t))^2\, \mathrm{d}x\, \mathrm{d}t}
{\iint_D u(x, t)^2\, \mathrm{d}x\, \mathrm{d}t}\right)^{1/2}$ (Section 4, line 314). -/
def rmsRelErrorDomain (T : ℝ) (s : ℝ → ℝ) (u uN : ℝ × ℝ → ℝ) : ℝ :=
  Real.sqrt
    ((∫ p in stefanParabolicDomain T s, (u p - uN p) ^ 2) /
      (∫ p in stefanParabolicDomain T s, (u p) ^ 2))

theorem rmsRelErrorDomain_def (T : ℝ) (s : ℝ → ℝ) (u uN : ℝ × ℝ → ℝ) :
    rmsRelErrorDomain T s u uN =
      Real.sqrt
        ((∫ p in stefanParabolicDomain T s, (u p - uN p) ^ 2) /
          (∫ p in stefanParabolicDomain T s, (u p) ^ 2)) := by
  rw [rmsRelErrorDomain]

theorem rmsRelErrorDomain_nonneg (T : ℝ) (s : ℝ → ℝ) (u uN : ℝ × ℝ → ℝ) :
    0 ≤ rmsRelErrorDomain T s u uN :=
  Real.sqrt_nonneg _

@[simp]
theorem rmsRelErrorDomain_self (T : ℝ) (s : ℝ → ℝ) (u : ℝ × ℝ → ℝ) :
    rmsRelErrorDomain T s u u = 0 := by
  simp [rmsRelErrorDomain_def]

/-- Root mean square relative error $\Delta P$ of the reconstructed heat flux
$P_N(t) = -\lambda \partial_x u_N(0, t)$ relative to the exact heat flux $P(t)$ on $[0, T]$:
$\Delta P = \left(\frac{\int_0^T (P_N(t) - P(t))^2\, \mathrm{d}t}
{\int_0^T P(t)^2\, \mathrm{d}t}\right)^{1/2}$ (Section 4, line 316). -/
def rmsRelErrorFlux (lam T : ℝ) (P : ℝ → ℝ) (uN : ℝ × ℝ → ℝ) : ℝ :=
  Real.sqrt
    ((∫ t in (0 : ℝ)..T, (reconstructedHeatFlux lam uN t - P t) ^ 2) /
      (∫ t in (0 : ℝ)..T, (P t) ^ 2))

theorem rmsRelErrorFlux_def (lam T : ℝ) (P : ℝ → ℝ) (uN : ℝ × ℝ → ℝ) :
    rmsRelErrorFlux lam T P uN =
      Real.sqrt
        ((∫ t in (0 : ℝ)..T, (reconstructedHeatFlux lam uN t - P t) ^ 2) /
          (∫ t in (0 : ℝ)..T, (P t) ^ 2)) := by
  rw [rmsRelErrorFlux]

theorem rmsRelErrorFlux_nonneg (lam T : ℝ) (P : ℝ → ℝ) (uN : ℝ × ℝ → ℝ) :
    0 ≤ rmsRelErrorFlux lam T P uN :=
  Real.sqrt_nonneg _

/-! ### Section 4.1: Analytical Traveling-Wave Stefan Benchmark (Example 4.1) -/

/-- Exact moving boundary $s_1(t) = \sqrt{2} - 1 + \frac{t}{\sqrt{2}}$ for Example 4.1
(line 377). -/
def example1Boundary (t : ℝ) : ℝ :=
  Real.sqrt 2 - 1 + t / Real.sqrt 2

theorem example1Boundary_def (t : ℝ) :
    example1Boundary t = Real.sqrt 2 - 1 + t / Real.sqrt 2 := by
  rw [example1Boundary]

@[simp]
theorem example1Boundary_zero : example1Boundary 0 = Real.sqrt 2 - 1 := by
  simp [example1Boundary_def]

theorem example1Boundary_pos {t : ℝ} (ht : 0 ≤ t) : 0 < example1Boundary t := by
  rw [example1Boundary_def]
  have h1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have h2 : 0 ≤ t / Real.sqrt 2 := div_nonneg ht (Real.sqrt_nonneg 2)
  linarith

theorem example1Boundary_contDiff : ContDiff ℝ ⊤ example1Boundary := by
  unfold example1Boundary; fun_prop

theorem hasDerivAt_example1Boundary (t : ℝ) :
    HasDerivAt example1Boundary (1 / Real.sqrt 2) t := by
  unfold example1Boundary
  simpa using ((hasDerivAt_id t).div_const (Real.sqrt 2)).const_add (Real.sqrt 2 - 1)

theorem deriv_example1Boundary (t : ℝ) : deriv example1Boundary t = 1 / Real.sqrt 2 :=
  (hasDerivAt_example1Boundary t).deriv

/-- Exact temperature solution
$u_1(x, t) = -1 + \exp\bigl(1 - \frac{1}{\sqrt{2}} + \frac{t}{2} - \frac{x}{\sqrt{2}}\bigr)$
for Example 4.1 (Section 4.1). -/
def example1Temp (p : ℝ × ℝ) : ℝ :=
  -1 + Real.exp (1 - 1 / Real.sqrt 2 + p.2 / 2 - p.1 / Real.sqrt 2)

theorem example1Temp_def (p : ℝ × ℝ) :
    example1Temp p = -1 + Real.exp (1 - 1 / Real.sqrt 2 + p.2 / 2 - p.1 / Real.sqrt 2) := by
  rw [example1Temp]

/-- Exact initial temperature
$f_1(x) = -1 + \exp\bigl(1 - \frac{1}{\sqrt{2}} - \frac{x}{\sqrt{2}}\bigr)$
for Example 4.1 (line 383). -/
def example1Init (x : ℝ) : ℝ :=
  -1 + Real.exp (1 - 1 / Real.sqrt 2 - x / Real.sqrt 2)

theorem example1Init_def (x : ℝ) :
    example1Init x = -1 + Real.exp (1 - 1 / Real.sqrt 2 - x / Real.sqrt 2) := by
  rw [example1Init]

/-- Exact boundary heat flux
$P_1(t) = -\frac{1}{\sqrt{2}} \exp\bigl(1 - \frac{1}{\sqrt{2}} + \frac{t}{2}\bigr)$
for Example 4.1 (line 384). -/
def example1Flux (t : ℝ) : ℝ :=
  -1 / Real.sqrt 2 * Real.exp (1 - 1 / Real.sqrt 2 + t / 2)

theorem example1Flux_def (t : ℝ) :
    example1Flux t = -1 / Real.sqrt 2 * Real.exp (1 - 1 / Real.sqrt 2 + t / 2) := by
  rw [example1Flux]

theorem example1Temp_contDiff : ContDiff ℝ ⊤ example1Temp := by
  unfold example1Temp; fun_prop

theorem hasDerivAt_space_example1Temp (x t : ℝ) :
    HasDerivAt (fun y ↦ example1Temp (y, t))
      (-1 / Real.sqrt 2 * Real.exp (1 - 1 / Real.sqrt 2 + t / 2 - x / Real.sqrt 2)) x := by
  unfold example1Temp
  have hlin : HasDerivAt (fun y : ℝ ↦ 1 - 1 / Real.sqrt 2 + t / 2 - y / Real.sqrt 2)
      (-1 / Real.sqrt 2) x := by
    have hd : HasDerivAt (fun y : ℝ ↦ 1 - 1 / Real.sqrt 2 + t / 2 - y / Real.sqrt 2)
        (-(1 / Real.sqrt 2)) x :=
      ((hasDerivAt_id x).div_const (Real.sqrt 2)).const_sub (1 - 1 / Real.sqrt 2 + t / 2)
    convert hd using 1; ring
  simpa [mul_comm] using (hlin.exp).const_add (-1 : ℝ)

theorem deriv_space_example1Temp (x t : ℝ) :
    deriv (fun y ↦ example1Temp (y, t)) x =
      -1 / Real.sqrt 2 * Real.exp (1 - 1 / Real.sqrt 2 + t / 2 - x / Real.sqrt 2) :=
  (hasDerivAt_space_example1Temp x t).deriv

theorem iteratedDeriv_two_space_example1Temp (x t : ℝ) :
    iteratedDeriv 2 (fun y ↦ example1Temp (y, t)) x =
      1 / 2 * Real.exp (1 - 1 / Real.sqrt 2 + t / 2 - x / Real.sqrt 2) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hd : (deriv fun y ↦ example1Temp (y, t)) = fun y ↦
      -1 / Real.sqrt 2 * Real.exp (1 - 1 / Real.sqrt 2 + t / 2 - y / Real.sqrt 2) :=
    funext fun y ↦ deriv_space_example1Temp y t
  rw [hd]
  have hlin : HasDerivAt (fun y : ℝ ↦ 1 - 1 / Real.sqrt 2 + t / 2 - y / Real.sqrt 2)
      (-1 / Real.sqrt 2) x := by
    have h0 : HasDerivAt (fun y : ℝ ↦ 1 - 1 / Real.sqrt 2 + t / 2 - y / Real.sqrt 2)
        (-(1 / Real.sqrt 2)) x :=
      ((hasDerivAt_id x).div_const (Real.sqrt 2)).const_sub (1 - 1 / Real.sqrt 2 + t / 2)
    convert h0 using 1; ring
  have h2 := ((hlin.exp).const_mul (-1 / Real.sqrt 2)).deriv
  rw [h2]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  calc
    -1 / Real.sqrt 2 * (Real.exp (1 - 1 / Real.sqrt 2 + t / 2 - x / Real.sqrt 2) *
        (-1 / Real.sqrt 2))
      = 1 / (Real.sqrt 2 ^ 2) * Real.exp (1 - 1 / Real.sqrt 2 + t / 2 - x / Real.sqrt 2) := by
          ring
    _ = 1 / 2 * Real.exp (1 - 1 / Real.sqrt 2 + t / 2 - x / Real.sqrt 2) := by rw [hsq]

theorem hasDerivAt_time_example1Temp (x t : ℝ) :
    HasDerivAt (fun τ ↦ example1Temp (x, τ))
      (1 / 2 * Real.exp (1 - 1 / Real.sqrt 2 + t / 2 - x / Real.sqrt 2)) t := by
  unfold example1Temp
  have hlin : HasDerivAt (fun τ : ℝ ↦ 1 - 1 / Real.sqrt 2 + τ / 2 - x / Real.sqrt 2)
      (1 / 2) t := by
    simpa using (((hasDerivAt_id t).div_const (2 : ℝ)).const_add (1 - 1 / Real.sqrt 2)).sub_const
      (x / Real.sqrt 2)
  simpa [mul_comm] using (hlin.exp).const_add (-1 : ℝ)

/-- Example 4.1 satisfies the 1D heat equation $\partial_t u_1 = \partial_{xx} u_1$
($a = 1$) everywhere on $\mathbb{R}^2$. -/
theorem example1Temp_heatEq (x t : ℝ) :
    deriv (fun τ ↦ example1Temp (x, τ)) t =
      (1 : ℝ) ^ 2 * iteratedDeriv 2 (fun y ↦ example1Temp (y, t)) x := by
  rw [(hasDerivAt_time_example1Temp x t).deriv, iteratedDeriv_two_space_example1Temp, one_pow,
    one_mul]

/-- Example 4.1 satisfies the initial condition $u_1(x, 0) = f_1(x)$. -/
theorem example1Temp_initial (x : ℝ) : example1Temp (x, 0) = example1Init x := by
  simp [example1Temp_def, example1Init_def]

/-- Example 4.1 satisfies the moving-boundary Dirichlet condition $u_1(s_1(t), t) = 0$. -/
theorem example1Temp_dirichlet (t : ℝ) : example1Temp (example1Boundary t, t) = 0 := by
  rw [example1Temp_def, example1Boundary_def]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq_t : Real.sqrt 2 ^ 2 * t = 2 * t := by rw [hsq]
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := by positivity
  have hexp : 1 - 1 / Real.sqrt 2 + t / 2 - (Real.sqrt 2 - 1 + t / Real.sqrt 2) / Real.sqrt 2 =
      0 := by
    field_simp [hsqrt_ne]
    ring_nf
    nlinarith [hsq, hsq_t]
  rw [hexp, Real.exp_zero]
  ring

/-- Example 4.1 satisfies the moving-boundary Stefan condition
$-\partial_x u_1(s_1(t), t) = s_1'(t)$ ($\lambda = L = \gamma = 1$). -/
theorem example1Temp_stefan (t : ℝ) :
    -deriv (fun y ↦ example1Temp (y, t)) (example1Boundary t) = deriv example1Boundary t := by
  rw [deriv_space_example1Temp, example1Boundary_def, deriv_example1Boundary]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq_t : Real.sqrt 2 ^ 2 * t = 2 * t := by rw [hsq]
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := by positivity
  have hexp : 1 - 1 / Real.sqrt 2 + t / 2 - (Real.sqrt 2 - 1 + t / Real.sqrt 2) / Real.sqrt 2 =
      0 := by
    field_simp [hsqrt_ne]
    ring_nf
    nlinarith [hsq, hsq_t]
  rw [hexp, Real.exp_zero]
  ring

/-- Example 4.1 satisfies the fixed-boundary Neumann flux condition
$-\partial_x u_1(0, t) = -P_1(t)$ (matching Eq. (10), where
$\partial_x u_1(0, t) = P_1(t)$). -/
theorem example1Temp_flux (t : ℝ) :
    reconstructedHeatFlux 1 example1Temp t = -example1Flux t := by
  rw [reconstructedHeatFlux_apply, deriv_space_example1Temp, example1Flux_def]
  simp only [zero_div, sub_zero]
  ring

/-- Complete verification that Example 4.1 solves the direct one-phase Stefan problem
(Eqs. (3)–(8)) with parameters $a = \lambda = L = \gamma = T = 1$, $u^* = 0$,
$s_0 = \sqrt{2} - 1$, and left-boundary flux $-P_1(t)$. -/
theorem example1_isOnePhaseStefanSolution :
    IsOnePhaseStefanSolution 1 1 1 1 1 (Real.sqrt 2 - 1) 0
      example1Boundary example1Init (fun t ↦ -example1Flux t) example1Temp := by
  rw [isOnePhaseStefanSolution_def]
  refine ⟨zero_lt_one, one_ne_zero, one_ne_zero,
    (example1Boundary_contDiff.of_le le_top).contDiffOn,
    fun t ht ↦ example1Boundary_pos ht.1,
    example1Boundary_zero,
    example1Temp_contDiff.continuous.continuousOn,
    fun p _ ↦ (hasDerivAt_time_example1Temp p.1 p.2).differentiableAt,
    fun p _ ↦ ((example1Temp_contDiff.comp (contDiff_id.prodMk contDiff_const)).of_le
      le_top).contDiffAt,
    fun p _ ↦ example1Temp_heatEq p.1 p.2,
    fun x _ ↦ example1Temp_initial x,
    fun t _ ↦ ⟨(hasDerivAt_space_example1Temp 0 t).differentiableAt,
      by simpa [reconstructedHeatFlux_apply] using example1Temp_flux t⟩,
    fun t _ ↦ example1Temp_dirichlet t,
    fun t ht ↦ ?_⟩
  have hd := hasDerivAt_space_example1Temp (example1Boundary t) t
  have hst := example1Temp_stefan t
  rw [hd.deriv] at hst
  have hs' : derivWithin example1Boundary (Set.Icc 0 1) t = deriv example1Boundary t :=
    ((hasDerivAt_example1Boundary t).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one t (Set.Ioc_subset_Icc_self ht))).trans
      (hasDerivAt_example1Boundary t).deriv.symm
  have hval : -(1 * 1 / 1) * derivWithin example1Boundary (Set.Icc 0 1) t =
      -1 / Real.sqrt 2 * Real.exp
        (1 - 1 / Real.sqrt 2 + t / 2 - example1Boundary t / Real.sqrt 2) := by
    rw [hs']; linarith
  rw [hval]
  exact hd.hasDerivWithinAt

/-- Example 4.1 solves the inverse one-phase Stefan problem. -/
theorem example1_isInverseStefanSolution :
    IsInverseStefanSolution 1 1 1 1 1 (Real.sqrt 2 - 1) 0
      example1Boundary example1Init example1Temp :=
  example1_isOnePhaseStefanSolution.isInverseStefanSolution

/-- Exact Appell–Rosenbloom–Widder heat-polynomial expansion coefficients for Example 4.1:
$b_0 = -1 + \exp(1 - 1/\sqrt{2})$ and
$b_n = \exp(1 - 1/\sqrt{2}) \frac{(-1/\sqrt{2})^n}{n!}$ for $n \ge 1$. -/
def example1Coeffs (n : ℕ) : ℝ :=
  if n = 0 then -1 + Real.exp (1 - 1 / Real.sqrt 2)
  else Real.exp (1 - 1 / Real.sqrt 2) * ((-1 / Real.sqrt 2) ^ n / (n.factorial : ℝ))

/-- For every $t_0 > 0$, the exact coefficients `example1Coeffs` satisfy the Widder strip decay
bound `IsWidderStripSeq 1 t₀ C example1Coeffs` with an explicit constant $C \ge 0$. -/
theorem example1Coeffs_isWidderStripSeq {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ C : ℝ, 0 ≤ C ∧ PaperLib.PDE.IsWidderStripSeq 1 t₀ C example1Coeffs := by
  let A : ℝ := Real.exp (1 - 1 / Real.sqrt 2)
  let K : ℝ := 2 * Real.exp 1 * t₀
  have hK_pos : 0 < K := by positivity
  let C : ℝ := A * (K + 1) ^ (K / 2)
  have hC_nonneg : 0 ≤ C := mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg (by linarith) _)
  refine ⟨C, hC_nonneg, ?_⟩
  rw [PaperLib.PDE.isWidderStripSeq_iff]
  intro n hn
  have hn0 : n ≠ 0 := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  dsimp [example1Coeffs]
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn0), abs_mul, abs_of_pos (Real.exp_pos _),
    abs_div, abs_pow, Nat.abs_cast]
  have h1 : |-1 / Real.sqrt 2| ≤ 1 := by
    rw [abs_div, abs_neg, abs_one, abs_of_pos (Real.sqrt_pos.mpr zero_lt_two)]
    exact div_le_one_of_le₀ (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt one_le_two)
      (Real.sqrt_nonneg 2)
  have hpow1 : |-1 / Real.sqrt 2| ^ n ≤ 1 := pow_le_one₀ (abs_nonneg _) h1
  have hnn_term : (n : ℝ) ^ n / (n.factorial : ℝ) ≤ Real.exp (n : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg n) (n + 1)
    have hmem : (n : ℝ) ^ n / (n.factorial : ℝ) ≤
        ∑ i ∈ Finset.range (n + 1), (n : ℝ) ^ i / (i.factorial : ℝ) :=
      Finset.single_le_sum (f := fun i : ℕ ↦ (n : ℝ) ^ i / (i.factorial : ℝ))
        (fun i _ ↦ div_nonneg (pow_nonneg (Nat.cast_nonneg n) i) (Nat.cast_nonneg _))
        (Finset.mem_range.mpr (Nat.lt_succ_self n))
    exact hmem.trans hsum
  have h_inv_fact : (1 : ℝ) / (n.factorial : ℝ) ≤ (Real.exp 1 / (n : ℝ)) ^ n := by
    have hmul : (1 : ℝ) / (n.factorial : ℝ) * (n : ℝ) ^ n ≤ Real.exp (n : ℝ) := by
      rwa [one_div_mul_eq_div]
    have hdiv := mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr (pow_nonneg hn_pos.le n))
    rw [mul_inv_cancel_right₀ (pow_ne_zero n hn_pos.ne')] at hdiv
    have hexpn : Real.exp (n : ℝ) = Real.exp 1 ^ n := by
      rw [← mul_one (n : ℝ), Real.exp_nat_mul]
    rw [hexpn] at hdiv
    refine hdiv.trans (le_of_eq ?_)
    rw [div_pow]; ring
  have h_split : (Real.exp 1 / (n : ℝ)) ^ n =
      (Real.exp 1 / (2 * (n : ℝ) * 1 ^ 2 * t₀)) ^ ((n : ℝ) / 2) *
        (K / (n : ℝ)) ^ ((n : ℝ) / 2) := by
    rw [← Real.rpow_natCast (Real.exp 1 / (n : ℝ)) n,
      ← Real.mul_rpow (div_nonneg (Real.exp_nonneg 1) (by positivity))
        (div_nonneg hK_pos.le hn_pos.le)]
    have hbase : Real.exp 1 / (n : ℝ) =
        (Real.exp 1 / (2 * (n : ℝ) * 1 ^ 2 * t₀) * (K / (n : ℝ))) ^ ((1 : ℝ) / 2) := by
      have hprod : Real.exp 1 / (2 * (n : ℝ) * 1 ^ 2 * t₀) * (K / (n : ℝ)) =
          (Real.exp 1 / (n : ℝ)) ^ 2 := by
        dsimp [K]
        field_simp [hn_pos.ne', ht₀.ne']
      rw [hprod, ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul (div_nonneg (Real.exp_nonneg 1) hn_pos.le)]
      norm_num
    conv_lhs => rw [hbase]
    rw [← Real.rpow_mul (mul_nonneg (div_nonneg (Real.exp_nonneg 1) (by positivity))
      (div_nonneg hK_pos.le hn_pos.le))]
    congr 1; ring
  have h_k_bound : (K / (n : ℝ)) ^ ((n : ℝ) / 2) ≤ (K + 1) ^ (K / 2) := by
    by_cases hkn : K ≤ (n : ℝ)
    · have hle1 : K / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hkn
      have h1 : (K / (n : ℝ)) ^ ((n : ℝ) / 2) ≤ 1 :=
        Real.rpow_le_one (div_nonneg hK_pos.le hn_pos.le) hle1 (by positivity)
      exact h1.trans (Real.one_le_rpow (by linarith) (by positivity))
    · push Not at hkn
      have hbase_le : K / (n : ℝ) ≤ K + 1 := by
        have hdiv_le : K / (n : ℝ) ≤ K := div_le_self hK_pos.le hn_ge_one
        linarith
      calc
        (K / (n : ℝ)) ^ ((n : ℝ) / 2) ≤ (K + 1) ^ ((n : ℝ) / 2) :=
          Real.rpow_le_rpow (div_nonneg hK_pos.le hn_pos.le) hbase_le (by positivity)
        _ ≤ (K + 1) ^ (K / 2) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  calc
    A * (|-1 / Real.sqrt 2| ^ n / (n.factorial : ℝ))
      ≤ A * (1 / (n.factorial : ℝ)) := by gcongr
    _ ≤ A * (Real.exp 1 / (n : ℝ)) ^ n := by gcongr
    _ = A * ((Real.exp 1 / (2 * (n : ℝ) * 1 ^ 2 * t₀)) ^ ((n : ℝ) / 2) *
          (K / (n : ℝ)) ^ ((n : ℝ) / 2)) := by rw [h_split]
    _ ≤ A * ((Real.exp 1 / (2 * (n : ℝ) * 1 ^ 2 * t₀)) ^ ((n : ℝ) / 2) *
          (K + 1) ^ (K / 2)) := by gcongr
    _ = C * (Real.exp 1 / (2 * (n : ℝ) * 1 ^ 2 * t₀)) ^ ((n : ℝ) / 2) := by
        dsimp [C]; ring

/-- The Widder heat-polynomial series with coefficients `example1Coeffs` equals `example1Temp`
identically on $\mathbb{R}^2$. -/
theorem heatPolySeries_example1Coeffs_eq (x t : ℝ) :
    PaperLib.PDE.heatPolySeries 1 example1Coeffs x t = example1Temp (x, t) := by
  rw [PaperLib.PDE.heatPolySeries_def]
  obtain ⟨C, hC, hwid⟩ := example1Coeffs_isWidderStripSeq (t₀ := |t| + 1) (by positivity)
  have ht_mem : t ∈ Set.Ioo (-(|t| + 1)) (|t| + 1) :=
    ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  have hsum_all := PaperLib.PDE.summable_heatPolySeries one_ne_zero (by positivity) hC hwid x ht_mem
  rw [hsum_all.tsum_eq_zero_add]
  simp only [example1Coeffs, ↓reduceIte, PaperLib.PDE.heatPolynomial_zero, mul_one,
    Nat.add_eq_zero_iff, one_ne_zero, and_false]
  have hgen := PaperLib.PDE.tsum_heatPolynomial_div_factorial 1 x t (-1 / Real.sqrt 2)
  rw [PaperLib.PDE.heatGenFun_def] at hgen
  have hgen_split :=
    (PaperLib.PDE.summable_heatPolynomial_div_factorial 1 x t (-1 / Real.sqrt 2)).tsum_eq_zero_add
  simp only [PaperLib.PDE.heatPolynomial_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero,
    mul_one] at hgen_split
  have htail : (∑' n : ℕ,
      Real.exp (1 - 1 / Real.sqrt 2) * ((-1 / Real.sqrt 2) ^ (n + 1) / ((n + 1).factorial : ℝ)) *
        PaperLib.PDE.heatPolynomial 1 (n + 1) x t) =
      Real.exp (1 - 1 / Real.sqrt 2) *
        (Real.exp (x * (-1 / Real.sqrt 2) + t * 1 ^ 2 * (-1 / Real.sqrt 2) ^ 2) - 1) := by
    have h1 : (fun n : ℕ ↦
        Real.exp (1 - 1 / Real.sqrt 2) * ((-1 / Real.sqrt 2) ^ (n + 1) / ((n + 1).factorial : ℝ)) *
          PaperLib.PDE.heatPolynomial 1 (n + 1) x t) =
        fun n : ℕ ↦ Real.exp (1 - 1 / Real.sqrt 2) *
          (PaperLib.PDE.heatPolynomial 1 (n + 1) x t / ((n + 1).factorial : ℝ) *
            (-1 / Real.sqrt 2) ^ (n + 1)) := by
      ext n; ring
    rw [h1, tsum_mul_left]
    congr 1
    linarith [hgen, hgen_split]
  rw [htail, example1Temp_def]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq_t : Real.sqrt 2 ^ 2 * t = 2 * t := by rw [hsq]
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := by positivity
  have hexp : 1 - 1 / Real.sqrt 2 +
      (x * (-1 / Real.sqrt 2) + t * 1 ^ 2 * (-1 / Real.sqrt 2) ^ 2) =
      1 - 1 / Real.sqrt 2 + t / 2 - x / Real.sqrt 2 := by
    field_simp [hsqrt_ne]
    ring_nf
    nlinarith [hsq, hsq_t]
  rw [mul_sub_one, ← Real.exp_add, hexp]
  ring

/-! ### Section 4.2: Self-Similar Error-Function Stefan Benchmark (Example 4.2) -/

/-- Transcendental Neumann similarity root condition $\sqrt{\pi} \alpha e^{\alpha^2}
\mathrm{erf}(\alpha) = 1$ governing the self-similar Stefan solution in Example 4.2. -/
def IsNeumannRoot (α : ℝ) : Prop :=
  0 < α ∧ Real.sqrt Real.pi * α * Real.exp (α ^ 2) * TauCeti.Real.erf α = 1

theorem isNeumannRoot_def (α : ℝ) :
    IsNeumannRoot α =
      (0 < α ∧ Real.sqrt Real.pi * α * Real.exp (α ^ 2) * TauCeti.Real.erf α = 1) := by
  rw [IsNeumannRoot]

/-- Existence of a positive Neumann similarity root $\alpha > 0$ satisfying
$\sqrt{\pi} \alpha e^{\alpha^2} \mathrm{erf}(\alpha) = 1$, proved via the intermediate
value theorem. -/
theorem exists_neumannRoot : ∃ α : ℝ, IsNeumannRoot α := by
  let g : ℝ → ℝ := fun x ↦ Real.sqrt Real.pi * x * Real.exp (x ^ 2) * TauCeti.Real.erf x
  have hg_cont : Continuous g := by
    unfold g; fun_prop
  have hg0 : g 0 = 0 := by simp [g]
  have hg1 : 1 ≤ g 1 := by
    have h1 : 1 ≤ Real.sqrt Real.pi := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith [Real.two_le_pi])
    have hexp : 2 ≤ Real.exp ((1 : ℝ) ^ 2) := by
      rw [one_pow]
      linarith [Real.add_one_le_exp (1 : ℝ)]
    have herf : 1 / 2 ≤ TauCeti.Real.erf 1 := by
      rw [TauCeti.Real.erf_def]
      have hsub : ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 - t ^ 2 ≤ Real.exp (-t ^ 2) := fun t _ ↦ by
        linarith [Real.add_one_le_exp (-t ^ 2)]
      have hint1 : IntervalIntegrable (fun t : ℝ ↦ 1 - t ^ 2) MeasureTheory.volume 0 1 :=
        Continuous.intervalIntegrable (by fun_prop) 0 1
      have hint2 : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-t ^ 2)) MeasureTheory.volume 0 1 :=
        Continuous.intervalIntegrable (by fun_prop) 0 1
      have hint_le : (∫ t in (0 : ℝ)..1, (1 - t ^ 2)) ≤ ∫ t in (0 : ℝ)..1, Real.exp (-t ^ 2) :=
        intervalIntegral.integral_mono_on zero_le_one hint1 hint2 hsub
      have hint_val : (∫ t in (0 : ℝ)..1, (1 - t ^ 2)) = 2 / 3 := by
        rw [intervalIntegral.integral_sub intervalIntegrable_const
          (Continuous.intervalIntegrable (by fun_prop) 0 1)]
        simp [integral_pow]; norm_num
      have hpi : Real.sqrt Real.pi ≤ 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_le_sqrt (by linarith [Real.pi_le_four])
      have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
      calc
        (1 : ℝ) / 2 ≤ 2 / Real.sqrt Real.pi * (2 / 3) := by
          rw [div_mul_div_comm, div_le_div_iff₀ (by norm_num) (by positivity)]
          linarith
        _ ≤ 2 / Real.sqrt Real.pi * ∫ t in (0 : ℝ)..1, Real.exp (-t ^ 2) := by
          gcongr; linarith
    calc
      (1 : ℝ) = 1 * 1 * 2 * (1 / 2) := by norm_num
      _ ≤ Real.sqrt Real.pi * 1 * Real.exp ((1 : ℝ) ^ 2) * TauCeti.Real.erf 1 := by
          gcongr
  obtain ⟨α, hα_mem, hα_eq⟩ := intermediate_value_Icc zero_le_one hg_cont.continuousOn
    ⟨by linarith, hg1⟩
  have hα_pos : 0 < α := by
    by_contra hle
    have hα0 : α = 0 := le_antisymm (not_lt.mp hle) hα_mem.1
    rw [hα0, hg0] at hα_eq
    norm_num at hα_eq
  exact ⟨α, hα_pos, hα_eq⟩

/-- Uniqueness of the positive Neumann similarity root $\alpha > 0$ satisfying
$\sqrt{\pi} \alpha e^{\alpha^2} \mathrm{erf}(\alpha) = 1$, via strict monotonicity on
$(0, \infty)$. -/
theorem existsUnique_neumannRoot : ∃! α : ℝ, IsNeumannRoot α := by
  obtain ⟨α, hα⟩ := exists_neumannRoot
  refine ⟨α, hα, fun β hβ ↦ ?_⟩
  by_contra hne
  have hlt : ∀ {x y : ℝ}, IsNeumannRoot x → IsNeumannRoot y → x < y → False := by
    intro x y hx hy hxy
    have hx0 : 0 < x := hx.1
    have hy0 : 0 < y := hy.1
    have h1 : Real.sqrt Real.pi * x < Real.sqrt Real.pi * y :=
      mul_lt_mul_of_pos_left hxy (Real.sqrt_pos.mpr Real.pi_pos)
    have h2 : Real.exp (x ^ 2) < Real.exp (y ^ 2) :=
      Real.exp_lt_exp.mpr (sq_lt_sq' (by linarith) hxy)
    have h3 : TauCeti.Real.erf x < TauCeti.Real.erf y := TauCeti.Real.strictMono_erf hxy
    have h12 : Real.sqrt Real.pi * x * Real.exp (x ^ 2) <
        Real.sqrt Real.pi * y * Real.exp (y ^ 2) :=
      mul_lt_mul'' h1 h2 (mul_nonneg (Real.sqrt_nonneg _) hx0.le) (Real.exp_nonneg _)
    have h123 : Real.sqrt Real.pi * x * Real.exp (x ^ 2) * TauCeti.Real.erf x <
        Real.sqrt Real.pi * y * Real.exp (y ^ 2) * TauCeti.Real.erf y :=
      mul_lt_mul'' h12 h3
        (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hx0.le) (Real.exp_nonneg _))
        (TauCeti.Real.erf_pos hx0).le
    linarith [hx.2, hy.2]
  rcases lt_or_gt_of_ne hne with h | h
  · exact hlt hβ hα h
  · exact hlt hα hβ h

/-- Self-similar moving boundary $s_2(t) = 2 \alpha \sqrt{t + t_0}$ for Example 4.2. -/
def example2Boundary (t₀ α t : ℝ) : ℝ :=
  2 * α * Real.sqrt (t + t₀)

theorem example2Boundary_def (t₀ α t : ℝ) :
    example2Boundary t₀ α t = 2 * α * Real.sqrt (t + t₀) := by
  rw [example2Boundary]

theorem example2Boundary_zero (t₀ α : ℝ) :
    example2Boundary t₀ α 0 = 2 * α * Real.sqrt t₀ := by
  simp [example2Boundary_def]

theorem example2Boundary_pos {t₀ α t : ℝ} (ht₀ : 0 < t₀) (hα : 0 < α) (ht : 0 ≤ t) :
    0 < example2Boundary t₀ α t := by
  rw [example2Boundary_def]
  have : 0 < Real.sqrt (t + t₀) := Real.sqrt_pos.mpr (by linarith)
  positivity

theorem hasDerivAt_example2Boundary {t₀ α t : ℝ} (ht₀ : 0 < t₀) (ht : 0 ≤ t) :
    HasDerivAt (example2Boundary t₀ α) (α / Real.sqrt (t + t₀)) t := by
  unfold example2Boundary
  have hpos : t + t₀ ≠ 0 := by linarith
  have hadd : HasDerivAt (fun τ : ℝ ↦ τ + t₀) 1 t := (hasDerivAt_id t).add_const t₀
  have hd := (hadd.sqrt hpos).const_mul (2 * α)
  convert hd using 1
  field_simp

theorem deriv_example2Boundary {t₀ α t : ℝ} (ht₀ : 0 < t₀) (ht : 0 ≤ t) :
    deriv (example2Boundary t₀ α) t = α / Real.sqrt (t + t₀) :=
  (hasDerivAt_example2Boundary ht₀ ht).deriv

/-- Exact self-similar error-function temperature solution
$u_2(x, t) = 1 - \frac{\mathrm{erf}\bigl(x / (2\sqrt{t + t_0})\bigr)}{\mathrm{erf}(\alpha)}$
for Example 4.2 (Section 4.2). -/
def example2Temp (t₀ α : ℝ) (p : ℝ × ℝ) : ℝ :=
  1 - TauCeti.Real.erf (p.1 / (2 * Real.sqrt (p.2 + t₀))) / TauCeti.Real.erf α

theorem example2Temp_def (t₀ α : ℝ) (p : ℝ × ℝ) :
    example2Temp t₀ α p =
      1 - TauCeti.Real.erf (p.1 / (2 * Real.sqrt (p.2 + t₀))) / TauCeti.Real.erf α := by
  rw [example2Temp]

/-- Exact initial temperature
$f_2(x) = 1 - \frac{\mathrm{erf}\bigl(x / (2\sqrt{t_0})\bigr)}{\mathrm{erf}(\alpha)}$
for Example 4.2 (line 496). -/
def example2Init (t₀ α x : ℝ) : ℝ :=
  1 - TauCeti.Real.erf (x / (2 * Real.sqrt t₀)) / TauCeti.Real.erf α

theorem example2Init_def (t₀ α x : ℝ) :
    example2Init t₀ α x =
      1 - TauCeti.Real.erf (x / (2 * Real.sqrt t₀)) / TauCeti.Real.erf α := by
  rw [example2Init]

/-- Exact boundary heat flux
$P_2(t) = -\frac{1}{\sqrt{\pi (t + t_0)} \mathrm{erf}(\alpha)}$
for Example 4.2 (Section 4.2). -/
def example2Flux (t₀ α t : ℝ) : ℝ :=
  -1 / (Real.sqrt (Real.pi * (t + t₀)) * TauCeti.Real.erf α)

theorem example2Flux_def (t₀ α t : ℝ) :
    example2Flux t₀ α t =
      -1 / (Real.sqrt (Real.pi * (t + t₀)) * TauCeti.Real.erf α) := by
  rw [example2Flux]

theorem hasDerivAt_space_example2Temp {t₀ α : ℝ} (ht₀ : 0 < t₀) (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun y ↦ example2Temp t₀ α (y, t))
      (-Real.exp (-(x / (2 * Real.sqrt (t + t₀))) ^ 2) /
        (Real.sqrt (Real.pi * (t + t₀)) * TauCeti.Real.erf α)) x := by
  unfold example2Temp
  have hsq_pos : 0 < Real.sqrt (t + t₀) := Real.sqrt_pos.mpr (by linarith)
  have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hinner : HasDerivAt (fun y : ℝ ↦ y / (2 * Real.sqrt (t + t₀)))
      (1 / (2 * Real.sqrt (t + t₀))) x := by
    simpa using (hasDerivAt_id x).div_const (2 * Real.sqrt (t + t₀))
  have herf :=
    ((TauCeti.Real.hasDerivAt_erf (x / (2 * Real.sqrt (t + t₀)))).comp x hinner).div_const
      (TauCeti.Real.erf α)
  have hsub : HasDerivAt (fun y : ℝ ↦
      1 - TauCeti.Real.erf (y / (2 * Real.sqrt (t + t₀))) / TauCeti.Real.erf α)
      (-(2 / Real.sqrt Real.pi * Real.exp (-(x / (2 * Real.sqrt (t + t₀))) ^ 2) *
        (1 / (2 * Real.sqrt (t + t₀))) / TauCeti.Real.erf α)) x :=
    herf.const_sub (1 : ℝ)
  convert hsub using 1
  rw [Real.sqrt_mul Real.pi_nonneg (t + t₀)]
  field_simp [hsq_pos.ne', hpi_pos.ne']

theorem deriv_space_example2Temp {t₀ α : ℝ} (ht₀ : 0 < t₀) (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    deriv (fun y ↦ example2Temp t₀ α (y, t)) x =
      -Real.exp (-(x / (2 * Real.sqrt (t + t₀))) ^ 2) /
        (Real.sqrt (Real.pi * (t + t₀)) * TauCeti.Real.erf α) :=
  (hasDerivAt_space_example2Temp ht₀ x ht).deriv

theorem iteratedDeriv_two_space_example2Temp {t₀ α : ℝ} (ht₀ : 0 < t₀) (x : ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    iteratedDeriv 2 (fun y ↦ example2Temp t₀ α (y, t)) x =
      x * Real.exp (-(x / (2 * Real.sqrt (t + t₀))) ^ 2) /
        (2 * Real.sqrt Real.pi * (t + t₀) ^ ((3 : ℝ) / 2) * TauCeti.Real.erf α) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hd : (deriv fun y ↦ example2Temp t₀ α (y, t)) = fun y ↦
      -Real.exp (-(y / (2 * Real.sqrt (t + t₀))) ^ 2) /
        (Real.sqrt (Real.pi * (t + t₀)) * TauCeti.Real.erf α) :=
    funext fun y ↦ deriv_space_example2Temp ht₀ y ht
  rw [hd]
  have hsq_pos : 0 < Real.sqrt (t + t₀) := Real.sqrt_pos.mpr (by linarith)
  have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have htt0 : 0 < t + t₀ := by linarith
  have hinner : HasDerivAt (fun y : ℝ ↦ -(y / (2 * Real.sqrt (t + t₀))) ^ 2)
      (-x / (2 * (t + t₀))) x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ y / (2 * Real.sqrt (t + t₀)))
        (1 / (2 * Real.sqrt (t + t₀))) x := by
      simpa using (hasDerivAt_id x).div_const (2 * Real.sqrt (t + t₀))
    have h2 := (h1.pow 2).neg
    convert h2 using 1
    norm_num
    have hsq2 : Real.sqrt (t + t₀) ^ 2 = t + t₀ := Real.sq_sqrt htt0.le
    have hsq_x : Real.sqrt (t + t₀) ^ 2 * x = (t + t₀) * x := by rw [hsq2]
    field_simp [hsq_pos.ne']
    nlinarith [hsq2, hsq_x]
  have hfull := (((hinner.exp).neg).div_const
    (Real.sqrt (Real.pi * (t + t₀)) * TauCeti.Real.erf α)).deriv
  have hrpow : (t + t₀) ^ ((3 : ℝ) / 2) = (t + t₀) * Real.sqrt (t + t₀) := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add htt0, Real.rpow_one,
      Real.sqrt_eq_rpow]
  calc
    deriv (fun y ↦ -Real.exp (-(y / (2 * Real.sqrt (t + t₀))) ^ 2) /
        (Real.sqrt (Real.pi * (t + t₀)) * TauCeti.Real.erf α)) x
      = -(Real.exp (-(x / (2 * Real.sqrt (t + t₀))) ^ 2) * (-x / (2 * (t + t₀)))) /
          (Real.sqrt (Real.pi * (t + t₀)) * TauCeti.Real.erf α) := hfull
    _ = x * Real.exp (-(x / (2 * Real.sqrt (t + t₀))) ^ 2) /
          (2 * Real.sqrt Real.pi * (t + t₀) ^ ((3 : ℝ) / 2) * TauCeti.Real.erf α) := by
        rw [hrpow, Real.sqrt_mul Real.pi_nonneg (t + t₀)]
        field_simp [hsq_pos.ne', hpi_pos.ne', htt0.ne']

theorem hasDerivAt_time_example2Temp {t₀ α : ℝ} (ht₀ : 0 < t₀) (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun τ ↦ example2Temp t₀ α (x, τ))
      (x * Real.exp (-(x / (2 * Real.sqrt (t + t₀))) ^ 2) /
        (2 * Real.sqrt Real.pi * (t + t₀) ^ ((3 : ℝ) / 2) * TauCeti.Real.erf α)) t := by
  unfold example2Temp
  have hsq_pos : 0 < Real.sqrt (t + t₀) := Real.sqrt_pos.mpr (by linarith)
  have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have htt0 : 0 < t + t₀ := by linarith
  have hden : HasDerivAt (fun τ : ℝ ↦ 2 * Real.sqrt (τ + t₀))
      (1 / Real.sqrt (t + t₀)) t := by
    have hadd : HasDerivAt (fun τ : ℝ ↦ τ + t₀) 1 t := (hasDerivAt_id t).add_const t₀
    have hd := (hadd.sqrt htt0.ne').const_mul (2 : ℝ)
    convert hd using 1
    field_simp
  have hquot : HasDerivAt (fun τ : ℝ ↦ x / (2 * Real.sqrt (τ + t₀)))
      (-x / (4 * (t + t₀) * Real.sqrt (t + t₀))) t := by
    have hq := (hasDerivAt_const t x).div hden (by positivity)
    convert hq using 1
    have hsq2 : Real.sqrt (t + t₀) ^ 2 = t + t₀ := Real.sq_sqrt htt0.le
    have hsq_x : Real.sqrt (t + t₀) ^ 2 * x = (t + t₀) * x := by rw [hsq2]
    field_simp [hsq_pos.ne', htt0.ne']
    nlinarith [hsq2, hsq_x]
  have herf := ((TauCeti.Real.hasDerivAt_erf (x / (2 * Real.sqrt (t + t₀)))).comp t hquot).div_const
    (TauCeti.Real.erf α)
  have hsub : HasDerivAt (fun τ : ℝ ↦
      1 - TauCeti.Real.erf (x / (2 * Real.sqrt (τ + t₀))) / TauCeti.Real.erf α)
      (-(2 / Real.sqrt Real.pi * Real.exp (-(x / (2 * Real.sqrt (t + t₀))) ^ 2) *
        (-x / (4 * (t + t₀) * Real.sqrt (t + t₀))) / TauCeti.Real.erf α)) t :=
    herf.const_sub (1 : ℝ)
  convert hsub using 1
  have hrpow : (t + t₀) ^ ((3 : ℝ) / 2) = (t + t₀) * Real.sqrt (t + t₀) := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add htt0, Real.rpow_one,
      Real.sqrt_eq_rpow]
  rw [hrpow]
  field_simp [hsq_pos.ne', hpi_pos.ne', htt0.ne']
  ring

/-- Example 4.2 satisfies the 1D heat equation $\partial_t u_2 = \partial_{xx} u_2$ ($a = 1$)
for all $t \ge 0$ and $x \in \mathbb{R}$. -/
theorem example2Temp_heatEq {t₀ α : ℝ} (ht₀ : 0 < t₀) (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    deriv (fun τ ↦ example2Temp t₀ α (x, τ)) t =
      (1 : ℝ) ^ 2 * iteratedDeriv 2 (fun y ↦ example2Temp t₀ α (y, t)) x := by
  rw [(hasDerivAt_time_example2Temp ht₀ x ht).deriv, iteratedDeriv_two_space_example2Temp ht₀ x ht,
    one_pow, one_mul]

/-- Example 4.2 satisfies the initial condition $u_2(x, 0) = f_2(x)$. -/
theorem example2Temp_initial (t₀ α x : ℝ) :
    example2Temp t₀ α (x, 0) = example2Init t₀ α x := by
  simp [example2Temp_def, example2Init_def]

/-- Example 4.2 satisfies the moving-boundary Dirichlet condition $u_2(s_2(t), t) = 0$
whenever $\alpha > 0$ and $t \ge 0$. -/
theorem example2Temp_dirichlet {t₀ α : ℝ} (ht₀ : 0 < t₀) (hα : 0 < α) {t : ℝ} (ht : 0 ≤ t) :
    example2Temp t₀ α (example2Boundary t₀ α t, t) = 0 := by
  rw [example2Temp_def, example2Boundary_def]
  have hsq_pos : 0 < Real.sqrt (t + t₀) := Real.sqrt_pos.mpr (by linarith)
  have herf_ne : TauCeti.Real.erf α ≠ 0 := (TauCeti.Real.erf_pos hα).ne'
  have harg : 2 * α * Real.sqrt (t + t₀) / (2 * Real.sqrt (t + t₀)) = α := by
    field_simp [hsq_pos.ne']
  rw [harg, div_self herf_ne, sub_self]

/-- Example 4.2 satisfies the moving-boundary Stefan condition
$-\partial_x u_2(s_2(t), t) = s_2'(t)$ whenever $\alpha$ is a Neumann similarity root
(`IsNeumannRoot α`) and $t \ge 0$. -/
theorem example2Temp_stefan {t₀ α : ℝ} (ht₀ : 0 < t₀) (hα : IsNeumannRoot α)
    {t : ℝ} (ht : 0 ≤ t) :
    -deriv (fun y ↦ example2Temp t₀ α (y, t)) (example2Boundary t₀ α t) =
      deriv (example2Boundary t₀ α) t := by
  rw [deriv_space_example2Temp ht₀ (example2Boundary t₀ α t) ht, deriv_example2Boundary ht₀ ht,
    example2Boundary_def]
  have hsq_pos : 0 < Real.sqrt (t + t₀) := Real.sqrt_pos.mpr (by linarith)
  have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have herf_pos : 0 < TauCeti.Real.erf α := TauCeti.Real.erf_pos hα.1
  have harg : 2 * α * Real.sqrt (t + t₀) / (2 * Real.sqrt (t + t₀)) = α := by
    field_simp [hsq_pos.ne']
  rw [harg, Real.sqrt_mul Real.pi_nonneg (t + t₀), Real.exp_neg]
  have hroot := hα.2
  have hexp_pos : 0 < Real.exp (α ^ 2) := Real.exp_pos (α ^ 2)
  field_simp [hsq_pos.ne', hpi_pos.ne', herf_pos.ne', hexp_pos.ne']
  linarith

/-- Example 4.2 satisfies the fixed-boundary Neumann flux condition
$-\partial_x u_2(0, t) = -P_2(t)$ (matching Section 4.2, where
$\partial_x u_2(0, t) = P_2(t)$). -/
theorem example2Temp_deriv_zero_eq_flux {t₀ α : ℝ} (ht₀ : 0 < t₀) {t : ℝ} (ht : 0 ≤ t) :
    deriv (fun y ↦ example2Temp t₀ α (y, t)) 0 = example2Flux t₀ α t := by
  rw [deriv_space_example2Temp ht₀ 0 ht, example2Flux_def]
  simp

/-- Complete verification that Example 4.2 solves the direct one-phase Stefan problem
(Eqs. (3)–(8)) with parameters $a = \lambda = L = \gamma = T = 1$, $u^* = 0$,
$s_0 = 2 \alpha \sqrt{t_0}$, and left-boundary flux $-P_2(t)$ for any $t_0 > 0$ and any
Neumann root $\alpha$ (`IsNeumannRoot α`). -/
theorem example2_isOnePhaseStefanSolution {t₀ α : ℝ} (ht₀ : 0 < t₀) (hα : IsNeumannRoot α) :
    IsOnePhaseStefanSolution 1 1 1 1 1 (2 * α * Real.sqrt t₀) 0
      (example2Boundary t₀ α) (example2Init t₀ α)
      (fun t ↦ -example2Flux t₀ α t)
      (example2Temp t₀ α) := by
  rw [isOnePhaseStefanSolution_def]
  have hcont_temp : ContinuousOn (example2Temp t₀ α)
      (stefanClosedDomain 1 (example2Boundary t₀ α)) := by
    unfold example2Temp
    refine continuousOn_const.sub (ContinuousOn.div_const ?_ _)
    refine TauCeti.Real.continuous_erf.comp_continuousOn ?_
    refine continuousOn_fst.div ?_ fun p hp ↦ ?_
    · exact continuousOn_const.mul ((continuousOn_snd.add continuousOn_const).sqrt)
    · have ht_ge : 0 ≤ p.2 := ((mem_stefanClosedDomain).mp hp).1.1
      have hsq_pos : 0 < Real.sqrt (p.2 + t₀) := Real.sqrt_pos.mpr (by linarith)
      positivity
  have hc1_bnd : ContDiffOn ℝ 1 (example2Boundary t₀ α) (Set.Icc 0 1) := by
    unfold example2Boundary
    refine contDiffOn_const.mul (ContDiffOn.sqrt (contDiffOn_id.add contDiffOn_const) ?_)
    intro t ht; linarith [ht.1]
  have hcx_temp : ∀ p ∈ stefanOpenDomain 1 (example2Boundary t₀ α),
      ContDiffAt ℝ 2 (fun y ↦ example2Temp t₀ α (y, p.2)) p.1 := fun p hp ↦ by
    have ht_ge : 0 ≤ p.2 := ((mem_stefanOpenDomain).mp hp).1.1.le
    have hdiff1 : ∀ y : ℝ, HasDerivAt (fun z ↦ example2Temp t₀ α (z, p.2))
        (-Real.exp (-(y / (2 * Real.sqrt (p.2 + t₀))) ^ 2) /
          (Real.sqrt (Real.pi * (p.2 + t₀)) * TauCeti.Real.erf α)) y := fun y ↦
      hasDerivAt_space_example2Temp ht₀ y ht_ge
    have hc_deriv : ContDiff ℝ ⊤ (fun y : ℝ ↦
        -Real.exp (-(y / (2 * Real.sqrt (p.2 + t₀))) ^ 2) /
          (Real.sqrt (Real.pi * (p.2 + t₀)) * TauCeti.Real.erf α)) := by
      fun_prop
    have hd2 : ContDiff ℝ ((1 : ℕ) + 1 : WithTop ℕ∞) (fun y ↦ example2Temp t₀ α (y, p.2)) :=
      contDiff_succ_iff_deriv.mpr
        ⟨fun y ↦ (hdiff1 y).differentiableAt,
          fun h ↦ absurd h WithTop.coe_ne_top,
          by
            rw [show deriv (fun y ↦ example2Temp t₀ α (y, p.2)) = _ from
              funext fun y ↦ (hdiff1 y).deriv]
            exact (hc_deriv.of_le le_top : ContDiff ℝ 1 _)⟩
    exact hd2.contDiffAt
  refine ⟨zero_lt_one, one_ne_zero, one_ne_zero,
    hc1_bnd,
    fun t ht ↦ example2Boundary_pos ht₀ hα.1 ht.1,
    example2Boundary_zero t₀ α,
    hcont_temp,
    fun p hp ↦ (hasDerivAt_time_example2Temp ht₀ p.1
      ((mem_stefanOpenDomain).mp hp).1.1.le).differentiableAt,
    hcx_temp,
    fun p hp ↦ example2Temp_heatEq ht₀ p.1 ((mem_stefanOpenDomain).mp hp).1.1.le,
    fun x _ ↦ example2Temp_initial t₀ α x,
    fun t ht ↦ ⟨(hasDerivAt_space_example2Temp ht₀ 0 ht.1.le).differentiableAt,
      by rw [example2Temp_deriv_zero_eq_flux (α := α) ht₀ ht.1.le]; ring⟩,
    fun t ht ↦ example2Temp_dirichlet ht₀ hα.1 ht.1.le,
    fun t ht ↦ ?_⟩
  have hd := hasDerivAt_space_example2Temp (α := α) ht₀ (example2Boundary t₀ α t) ht.1.le
  have hst := example2Temp_stefan ht₀ hα ht.1.le
  rw [hd.deriv] at hst
  have hs' : derivWithin (example2Boundary t₀ α) (Set.Icc 0 1) t =
      deriv (example2Boundary t₀ α) t :=
    ((hasDerivAt_example2Boundary (α := α) ht₀ ht.1.le).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one t (Set.Ioc_subset_Icc_self ht))).trans
      (hasDerivAt_example2Boundary (α := α) ht₀ ht.1.le).deriv.symm
  have hval : -(1 * 1 / 1) * derivWithin (example2Boundary t₀ α) (Set.Icc 0 1) t =
      -Real.exp (-(example2Boundary t₀ α t / (2 * Real.sqrt (t + t₀))) ^ 2) /
        (Real.sqrt (Real.pi * (t + t₀)) * TauCeti.Real.erf α) := by
    rw [hs']; linarith
  rw [hval]
  exact hd.hasDerivWithinAt

/-- Example 4.2 solves the inverse one-phase Stefan problem. -/
theorem example2_isInverseStefanSolution {t₀ α : ℝ} (ht₀ : 0 < t₀) (hα : IsNeumannRoot α) :
    IsInverseStefanSolution 1 1 1 1 1 (2 * α * Real.sqrt t₀) 0
      (example2Boundary t₀ α) (example2Init t₀ α)
      (example2Temp t₀ α) :=
  (example2_isOnePhaseStefanSolution ht₀ hα).isInverseStefanSolution

end Papers.arxiv_2410_19397
