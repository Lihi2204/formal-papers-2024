module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaspreet Kaur, Meenu Goyal, Khursheed J.
   Ansari, "Fractional $\alpha$-Bernstein-Kantorovich operators of order $\beta$: A new
   construction and approximation results", arXiv:2409.17594, https://arxiv.org/abs/2409.17594.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.Korovkin
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Fractional Kernel Preliminaries and $\alpha$-Bernstein Operators

Formalizes Section 1 preliminaries and the $\alpha$-Bernstein operator foundation of Kaur, Goyal,
and Ansari (`arXiv:2409.17594v1`):

- Classical real and complex Euler Gamma (`gamma_eq_integral_rpow_exp`,
  `complex_gamma_eq_integral`) and Beta (`beta_integral_eq_gamma_mul_div`) integral identities and
  the Riemann–Liouville fractional integral kernel representation on Kantorovich cells
  (`riemannLiouvilleIntegral_cell_eq`, Section 1, Definitions 1–3, L69–83).
- Chen et al.'s $\alpha$-Bernstein basis polynomials $b_{n, k}^\alpha(x)$ (`alphaBernsteinBasis`)
  and positive linear operator $T_{n, \alpha} : C([0, 1], \mathbb{R}) \to_p C([0, 1], \mathbb{R})$
  (`alphaBernsteinOp`, Section 1, Eqs. (1.2)–(1.3), L50–58).
- Exact polynomial and operator moment identities $T_{n, \alpha}(e_m)$ ($m = 0, 1, 2$), uniform
  convergence $T_{n, \alpha}(f) \to f$ (`tendsto_alphaBernsteinOp`, `main.tex:330`), and the
  fourth central moment bound $\sum_{k=0}^n (k - n x)^4 b_{n, k}^\alpha(x) \le 24(n^2 + n + 1)$.
-/

@[expose] public section

namespace Papers.arxiv_2409_17594

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Polynomial unitInterval

/-! ### Section 1: Gamma, Beta, and Riemann–Liouville Fractional Integral Preliminaries -/

section PreliminariesAndBetaMoments

/-- Euler's Gamma integral representation $\Gamma(\beta) = \int_0^\infty t^{\beta - 1} e^{-t}\,dt$
for $\beta > 0$ (`main.tex:69-73`, Definition 1; see `README.md` `## Formalization Notes` and
`gamma_literal_exp_sub_one_not_integrable` for the printed $e^{t - 1}$ integrand on `main.tex:71`).
-/
theorem gamma_eq_integral_rpow_exp {β : ℝ} (hβ : 0 < β) :
    Real.Gamma β = ∫ t in Ioi (0 : ℝ), t ^ (β - 1) * Real.exp (-t) := by
  simpa [mul_comm] using (Real.Gamma_eq_integral hβ)

/-- Complex Euler Gamma integral representation $\Gamma(\beta) = \int_0^\infty t^{\beta - 1}
e^{-t}\,dt$ for $\mathrm{Re}(\beta) > 0$ (`main.tex:69-73`, Definition 1). -/
theorem complex_gamma_eq_integral {β : ℂ} (hβ : 0 < β.re) :
    Complex.Gamma β = ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (β - 1) * (Real.exp (-t) : ℂ) := by
  simpa [Complex.GammaIntegral, mul_comm] using (Complex.Gamma_eq_integral hβ)

/-- Real Euler Beta integral $\int_0^1 t^{x - 1} (1 - t)^{y - 1}\,dt =
\Gamma(x)\Gamma(y) / \Gamma(x + y)$ for $x, y > 0$ (Section 1, Definition 2, L74–79). -/
theorem beta_integral_eq_gamma_mul_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (∫ t in (0 : ℝ)..1, t ^ (x - 1) * (1 - t) ^ (y - 1)) =
      Real.Gamma x * Real.Gamma y / Real.Gamma (x + y) := by
  rw [TauCeti.integral_rpow_mul_one_sub_rpow hx hy, ProbabilityTheory.beta]

/-- Integrability of the fractional Kantorovich integrand $(1 - t)^{\beta - 1} g(t)$ on $[0, 1]$
for $\beta > 0$ and continuous $g$. -/
lemma intervalIntegrable_one_sub_rpow_mul {β : ℝ} (hβ : 0 < β) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 1)) :
    IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ (β - 1) * g t) volume 0 1 := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hkern : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ (β - 1)) volume 0 1 := by
    simpa [Real.rpow_zero] using TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow
      (a := 1) (b := β) one_pos hβ (by simp) (by simp)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hkern ⊢
  refine (hkern.const_mul C).mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    refine (ContinuousOn.rpow_const
      ((continuousOn_const (s := Ioo (0 : ℝ) 1)).sub continuousOn_id) ?_).mul
      (hg.mono Ioo_subset_Icc_self)
    intro t ht
    exact Or.inl (sub_ne_zero.mpr (ne_of_lt ht.2).symm)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos h1t _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hC t (Ioo_subset_Icc_self ht))
      (Real.rpow_pos_of_pos h1t _).le

/-- Connection between the fractional Kantorovich cell integral and `riemannLiouvilleIntegral`
(Section 1, Definition 3, L80–83): for $\beta > 0$, $n, k \in \mathbb{N}$, and $f : \mathbb{R} \to
\mathbb{R}$, $(I_{a^+}^\beta f)(b) = \frac{1}{(n + 1)^\beta \Gamma(\beta)} \int_0^1
(1 - t)^{\beta - 1} f(\frac{k + t}{n + 1})\,dt$ where $a = \frac{k}{n + 1}$ and
$b = \frac{k + 1}{n + 1}$. -/
theorem riemannLiouvilleIntegral_cell_eq {β : ℝ} (hβ : 0 < β) (n k : ℕ) (f : ℝ → ℝ) :
    riemannLiouvilleIntegral β ((k : ℝ) / (n + 1)) f (((k : ℝ) + 1) / (n + 1)) =
      1 / ((n + 1 : ℝ) ^ β * Real.Gamma β) *
        ∫ t in (0 : ℝ)..1, (1 - t) ^ (β - 1) * f (((k : ℝ) + t) / (n + 1)) := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hab : (k : ℝ) / (n + 1) < ((k : ℝ) + 1) / (n + 1) :=
    div_lt_div_of_pos_right (by linarith) hn1
  rw [riemannLiouvilleIntegral_def, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hab.le]
  let φ : ℝ → ℝ := fun u ↦ ((((k : ℝ) + 1) / (n + 1) - u) ^ (β - 1) / Real.Gamma β) * f u
  change (∫ u in ((k : ℝ) / (n + 1))..(((k : ℝ) + 1) / (n + 1)), φ u) = _
  have hshift := intervalIntegral.integral_comp_add_right φ ((k : ℝ) / (n + 1))
    (a := 0) (b := 1 / ((n : ℝ) + 1))
  rw [zero_add, show 1 / ((n : ℝ) + 1) + (k : ℝ) / (n + 1) = ((k : ℝ) + 1) / (n + 1) by ring]
    at hshift
  rw [← hshift]
  have hscale := intervalIntegral.integral_comp_div
    (fun v ↦ φ (v + (k : ℝ) / (n + 1))) (a := 0) (b := 1) hn1.ne'
  rw [zero_div, smul_eq_mul] at hscale
  have hscale' : (∫ u in (0 : ℝ)..(1 / ((n : ℝ) + 1)), φ (u + (k : ℝ) / (n + 1))) =
      (1 / ((n : ℝ) + 1)) * ∫ t in (0 : ℝ)..1, φ (t / (n + 1) + (k : ℝ) / (n + 1)) := by
    rw [hscale, one_div, inv_mul_cancel_left₀ hn1.ne']
  rw [hscale', intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
    ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  dsimp only [φ]
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2
  have hdiff : ((k : ℝ) + 1) / (n + 1) - (t / (n + 1) + (k : ℝ) / (n + 1)) =
      (1 - t) * (1 / ((n : ℝ) + 1)) := by ring
  have harg : t / ((n : ℝ) + 1) + (k : ℝ) / (n + 1) = ((k : ℝ) + t) / (n + 1) := by ring
  rw [hdiff, harg, Real.mul_rpow h1t.le (by positivity), one_div, Real.inv_rpow hn1.le]
  have hpow : (((n : ℝ) + 1) ^ (β - 1))⁻¹ * ((n : ℝ) + 1)⁻¹ = (((n : ℝ) + 1) ^ β)⁻¹ := by
    rw [← mul_inv, show ((n : ℝ) + 1) ^ (β - 1) * ((n : ℝ) + 1) =
      ((n : ℝ) + 1) ^ (β - 1) * ((n : ℝ) + 1) ^ (1 : ℝ) by rw [Real.rpow_one],
      ← Real.rpow_add hn1, sub_add_cancel]
  have hG : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  calc (((n : ℝ) + 1)⁻¹ *
        ((1 - t) ^ (β - 1) * (((n : ℝ) + 1) ^ (β - 1))⁻¹ / Real.Gamma β *
          f (((k : ℝ) + t) / (n + 1))))
      = ((((n : ℝ) + 1) ^ (β - 1))⁻¹ * ((n : ℝ) + 1)⁻¹) / Real.Gamma β *
          ((1 - t) ^ (β - 1) * f (((k : ℝ) + t) / (n + 1))) := by ring
    _ = 1 / (((n : ℝ) + 1) ^ β * Real.Gamma β) *
          ((1 - t) ^ (β - 1) * f (((k : ℝ) + t) / (n + 1))) := by
        rw [hpow]; field_simp [hG]

/-- General integer-power moment of the fractional Kantorovich kernel:
$\frac{\Gamma(\beta + 1)}{\Gamma(\beta)} \int_0^1 (1 - t)^{\beta - 1} t^r\,dt =
\frac{\Gamma(\beta + 1) \, r!}{\Gamma(\beta + r + 1)}$ for $\beta > 0$ and $r \in \mathbb{N}$. -/
lemma fracKernel_moment_pow {β : ℝ} (hβ : 0 < β) (r : ℕ) :
    Real.Gamma (β + 1) / Real.Gamma β * (∫ t in (0 : ℝ)..1, (1 - t) ^ (β - 1) * t ^ r) =
      Real.Gamma (β + 1) * (Nat.factorial r : ℝ) / Real.Gamma (β + r + 1) := by
  have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have hb := beta_integral_eq_gamma_mul_div hr1 hβ
  have hcongr : (∫ t in (0 : ℝ)..1, (1 - t) ^ (β - 1) * t ^ r) =
      ∫ t in (0 : ℝ)..1, t ^ (((r : ℝ) + 1) - 1) * (1 - t) ^ (β - 1) := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le zero_le_one]
    exact Eventually.of_forall fun t _ ↦ by
      rw [add_sub_cancel_right, Real.rpow_natCast, mul_comm]
  rw [hcongr, hb, Real.Gamma_nat_eq_factorial r, show (r : ℝ) + 1 + β = β + r + 1 by ring]
  have hGβ : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  have hGr : Real.Gamma (β + r + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  field_simp [hGβ, hGr]

/-- Zeroth moment of the fractional Kantorovich kernel:
$\frac{\Gamma(\beta + 1)}{\Gamma(\beta)} \int_0^1 (1 - t)^{\beta - 1}\,dt = 1$ for $\beta > 0$. -/
lemma fracKernel_moment_zero {β : ℝ} (hβ : 0 < β) :
    Real.Gamma (β + 1) / Real.Gamma β * (∫ t in (0 : ℝ)..1, (1 - t) ^ (β - 1)) = 1 := by
  have h := fracKernel_moment_pow hβ 0
  simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, CharP.cast_eq_zero, add_zero]
    at h
  exact h.trans (div_self (Real.Gamma_pos_of_pos (by linarith)).ne')

/-- First moment of the fractional Kantorovich kernel:
$\frac{\Gamma(\beta + 1)}{\Gamma(\beta)} \int_0^1 (1 - t)^{\beta - 1} t\,dt = \frac{1}{\beta + 1}$
for $\beta > 0$. -/
lemma fracKernel_moment_one {β : ℝ} (hβ : 0 < β) :
    Real.Gamma (β + 1) / Real.Gamma β * (∫ t in (0 : ℝ)..1, (1 - t) ^ (β - 1) * t) =
      1 / (β + 1) := by
  have h := fracKernel_moment_pow hβ 1
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, mul_one] at h
  rw [h, show β + 1 + 1 = (β + 1) + 1 from rfl, Real.Gamma_add_one (by linarith : β + 1 ≠ 0)]
  have hG1 : Real.Gamma (β + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  field_simp [hG1]

/-- Second moment of the fractional Kantorovich kernel:
$\frac{\Gamma(\beta + 1)}{\Gamma(\beta)} \int_0^1 (1 - t)^{\beta - 1} t^2\,dt =
\frac{2}{(\beta + 1)(\beta + 2)}$ for $\beta > 0$. -/
lemma fracKernel_moment_two {β : ℝ} (hβ : 0 < β) :
    Real.Gamma (β + 1) / Real.Gamma β * (∫ t in (0 : ℝ)..1, (1 - t) ^ (β - 1) * t ^ 2) =
      2 / ((β + 1) * (β + 2)) := by
  have h := fracKernel_moment_pow hβ 2
  have hG : Real.Gamma (β + (2 : ℕ) + 1) = (β + 2) * ((β + 1) * Real.Gamma (β + 1)) := by
    push_cast
    rw [show β + 2 + 1 = (β + 2) + 1 by ring, Real.Gamma_add_one (by linarith : β + 2 ≠ 0),
      show β + 2 = (β + 1) + 1 by ring, Real.Gamma_add_one (by linarith : β + 1 ≠ 0)]
  rw [h, hG]
  have hG1 : Real.Gamma (β + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hb1 : β + 1 ≠ 0 := by linarith
  have hb2 : β + 2 ≠ 0 := by linarith
  simp only [Nat.factorial_two, Nat.cast_ofNat]
  field_simp [hG1, hb1, hb2]

/-- Nonnegativity of the fractional Kantorovich integral for $g \ge 0$ on $[0, 1]$ ($\beta > 0$). -/
lemma fracKernel_integral_nonneg {β : ℝ} (hβ : 0 < β) {g : ℝ → ℝ}
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ g t) :
    0 ≤ Real.Gamma (β + 1) / Real.Gamma β * ∫ t in (0 : ℝ)..1, (1 - t) ^ (β - 1) * g t := by
  have hG : 0 ≤ Real.Gamma (β + 1) / Real.Gamma β :=
    div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le (Real.Gamma_pos_of_pos hβ).le
  refine mul_nonneg hG ?_
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_nonneg measurableSet_Ioo fun t ht ↦ ?_
  exact mul_nonneg (Real.rpow_nonneg (sub_pos.mpr ht.2).le _) (hg t (Ioo_subset_Icc_self ht))

end PreliminariesAndBetaMoments

/-! ### Section 1: $\alpha$-Bernstein Basis $b_{n, k}^\alpha(x)$ and Operator $T_{n, \alpha}$ -/

section AlphaBernstein

/-- Chen et al.'s $\alpha$-Bernstein basis polynomial $b_{n, k}^\alpha \in \mathbb{R}[X]$
(Section 1, Eq. (1.3), L54–58): for $n \le 1$ equal to $p_{n, k}(X)$, and for $n \ge 2$ cleared of
apparent singularities at $X \in \{0, 1\}$:
$b_{n, k}^\alpha(X) = (1 - \alpha)(1 - X) p_{n - 2, k}(X) +
(1 - \alpha) X p_{n - 2, k - 2}(X) + \alpha p_{n, k}(X)$
(with $p_{n - 2, k - 2} = 0$ for $k < 2$). -/
noncomputable def alphaBernsteinBasisPoly (n k : ℕ) (α : ℝ) : ℝ[X] :=
  if n ≤ 1 then bernsteinPolynomial ℝ n k
  else
    Polynomial.C (1 - α) * (1 - Polynomial.X) * bernsteinPolynomial ℝ (n - 2) k +
      (if 2 ≤ k then
        Polynomial.C (1 - α) * Polynomial.X * bernsteinPolynomial ℝ (n - 2) (k - 2)
      else 0) +
      Polynomial.C α * bernsteinPolynomial ℝ n k

/-- Pointwise evaluation $b_{n, k}^\alpha(x)$ of `alphaBernsteinBasisPoly`. -/
noncomputable def alphaBernsteinBasis (n k : ℕ) (α x : ℝ) : ℝ :=
  (alphaBernsteinBasisPoly n k α).eval x

/-- Definitional unfolding of `alphaBernsteinBasis`. -/
lemma alphaBernsteinBasis_def (n k : ℕ) (α x : ℝ) :
    alphaBernsteinBasis n k α x = (alphaBernsteinBasisPoly n k α).eval x := rfl

/-- At $\alpha = 1$, $b_{n, k}^1(X)$ reduces to the classical Bernstein polynomial $p_{n, k}(X)$. -/
@[simp, grind =]
theorem alphaBernsteinBasisPoly_one (n k : ℕ) :
    alphaBernsteinBasisPoly n k 1 = bernsteinPolynomial ℝ n k := by
  unfold alphaBernsteinBasisPoly
  split_ifs <;> simp

/-- At $\alpha = 1$, $b_{n, k}^1(x) = p_{n, k}(x)$. -/
@[simp, grind =]
theorem alphaBernsteinBasis_one (n k : ℕ) (x : ℝ) :
    alphaBernsteinBasis n k 1 x = (bernsteinPolynomial ℝ n k).eval x := by
  simp [alphaBernsteinBasis_def]

/-- Explicit boundary values at $n = 1$: $b_{1, 0}^\alpha(x) = 1 - x$ and $b_{1, 1}^\alpha(x) = x$
(Section 1, L58). -/
theorem alphaBernsteinBasis_one_deg (α x : ℝ) :
    alphaBernsteinBasis 1 0 α x = 1 - x ∧ alphaBernsteinBasis 1 1 α x = x := by
  simp [alphaBernsteinBasis_def, alphaBernsteinBasisPoly, bernsteinPolynomial]

private lemma mul_zpow_pred_eq {u : ℝ} (hu : u ≠ 0) (m : ℕ) :
    u * u ^ ((m : ℤ) - 1) = u ^ m := by
  calc u * u ^ ((m : ℤ) - 1) = u ^ (1 : ℤ) * u ^ ((m : ℤ) - 1) := by rw [zpow_one]
    _ = u ^ ((1 : ℤ) + ((m : ℤ) - 1)) := (zpow_add₀ hu 1 ((m : ℤ) - 1)).symm
    _ = u ^ (m : ℤ) := by congr 1; ring
    _ = u ^ m := zpow_natCast u m

/-- Explicit cleared-singularity formula for $b_{n, k}^\alpha(x)$ when $n \ge 2$ and $x \notin
\{0, 1\}$, matching Eq. (1.3) (L55). -/
theorem alphaBernsteinBasis_eq_eq13 {n k : ℕ} (hn : 2 ≤ n) (hk : k ≤ n) (α : ℝ)
    {x : ℝ} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    alphaBernsteinBasis n k α x =
      (((n - 2).choose k : ℝ) * (1 - α) * x +
        ((if 2 ≤ k then (n - 2).choose (k - 2) else 0 : ℕ) : ℝ) * (1 - α) * (1 - x) +
        (n.choose k : ℝ) * α * x * (1 - x)) *
        x ^ ((k : ℤ) - 1) * (1 - x) ^ ((n : ℤ) - k - 1) := by
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  rw [alphaBernsteinBasis_def, alphaBernsteinBasisPoly, ite_eq_right_iff.mpr fun h ↦ (by omega)]
  have hp1 : (bernsteinPolynomial ℝ (n - 2) k).eval x * (1 - x) =
      ((n - 2).choose k : ℝ) * x * x ^ ((k : ℤ) - 1) * (1 - x) ^ ((n : ℤ) - k - 1) := by
    by_cases hk2 : k ≤ n - 2
    · rw [bernsteinPolynomial]
      simp only [Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one]
      have hz1 : x * x ^ ((k : ℤ) - 1) = x ^ k := mul_zpow_pred_eq hx0 k
      have hz2 : (1 - x) ^ (n - 2 - k) * (1 - x) = (1 - x) ^ ((n : ℤ) - k - 1) := by
        calc (1 - x) ^ (n - 2 - k) * (1 - x)
            = (1 - x) ^ ((n - 2 - k : ℕ) : ℤ) * (1 - x) ^ (1 : ℤ) := by
                rw [zpow_natCast, zpow_one]
          _ = (1 - x) ^ (((n - 2 - k : ℕ) : ℤ) + 1) := (zpow_add₀ h1x _ _).symm
          _ = (1 - x) ^ ((n : ℤ) - k - 1) := by congr 1; omega
      calc ((n - 2).choose k : ℝ) * x ^ k * (1 - x) ^ (n - 2 - k) * (1 - x)
          = ((n - 2).choose k : ℝ) * x ^ k * ((1 - x) ^ (n - 2 - k) * (1 - x)) := by ring
        _ = ((n - 2).choose k : ℝ) * (x * x ^ ((k : ℤ) - 1)) * (1 - x) ^ ((n : ℤ) - k - 1) := by
            rw [hz1, hz2]
        _ = ((n - 2).choose k : ℝ) * x * x ^ ((k : ℤ) - 1) * (1 - x) ^ ((n : ℤ) - k - 1) := by
            ring
    · have hchoose : (n - 2).choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [bernsteinPolynomial.eq_zero_of_lt ℝ (by omega), hchoose]
      simp
  have hp2 : (if 2 ≤ k then
        (Polynomial.C (1 - α) * Polynomial.X * bernsteinPolynomial ℝ (n - 2) (k - 2)).eval x
      else 0) =
      ((if 2 ≤ k then (n - 2).choose (k - 2) else 0 : ℕ) : ℝ) * (1 - α) * (1 - x) *
        x ^ ((k : ℤ) - 1) * (1 - x) ^ ((n : ℤ) - k - 1) := by
    split_ifs with hk2
    · rw [bernsteinPolynomial]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_natCast, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one]
      have hz1 : x * x ^ (k - 2) = x ^ ((k : ℤ) - 1) := by
        calc x * x ^ (k - 2) = x ^ (1 : ℤ) * x ^ ((k - 2 : ℕ) : ℤ) := by
              rw [zpow_one, zpow_natCast]
          _ = x ^ ((1 : ℤ) + ((k - 2 : ℕ) : ℤ)) := (zpow_add₀ hx0 _ _).symm
          _ = x ^ ((k : ℤ) - 1) := by congr 1; omega
      have hz2 : (1 - x) ^ (n - 2 - (k - 2)) = (1 - x) * (1 - x) ^ ((n : ℤ) - k - 1) := by
        calc (1 - x) ^ (n - 2 - (k - 2))
            = (1 - x) ^ ((n - 2 - (k - 2) : ℕ) : ℤ) := (zpow_natCast _ _).symm
          _ = (1 - x) ^ ((1 : ℤ) + ((n : ℤ) - k - 1)) := by congr 1; omega
          _ = (1 - x) ^ (1 : ℤ) * (1 - x) ^ ((n : ℤ) - k - 1) := zpow_add₀ h1x _ _
          _ = (1 - x) * (1 - x) ^ ((n : ℤ) - k - 1) := by rw [zpow_one]
      calc (1 - α) * x * (((n - 2).choose (k - 2) : ℝ) * x ^ (k - 2) *
            (1 - x) ^ (n - 2 - (k - 2)))
          = ((n - 2).choose (k - 2) : ℝ) * (1 - α) * (x * x ^ (k - 2)) *
              (1 - x) ^ (n - 2 - (k - 2)) := by ring
        _ = ((n - 2).choose (k - 2) : ℝ) * (1 - α) * (1 - x) * x ^ ((k : ℤ) - 1) *
              (1 - x) ^ ((n : ℤ) - k - 1) := by rw [hz1, hz2]; ring
    · simp
  have hp3 : (bernsteinPolynomial ℝ n k).eval x =
      (n.choose k : ℝ) * x * (1 - x) * x ^ ((k : ℤ) - 1) * (1 - x) ^ ((n : ℤ) - k - 1) := by
    rw [bernsteinPolynomial]
    simp only [Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one]
    have hz1 : x ^ k = x * x ^ ((k : ℤ) - 1) := (mul_zpow_pred_eq hx0 k).symm
    have hz2 : (1 - x) ^ (n - k) = (1 - x) * (1 - x) ^ ((n : ℤ) - k - 1) := by
      calc (1 - x) ^ (n - k)
          = (1 - x) ^ ((n - k : ℕ) : ℤ) := (zpow_natCast _ _).symm
        _ = (1 - x) ^ ((1 : ℤ) + ((n : ℤ) - k - 1)) := by congr 1; omega
        _ = (1 - x) ^ (1 : ℤ) * (1 - x) ^ ((n : ℤ) - k - 1) := zpow_add₀ h1x _ _
        _ = (1 - x) * (1 - x) ^ ((n : ℤ) - k - 1) := by rw [zpow_one]
    rw [hz1, hz2]; ring
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_X]
  have hmid : (if 2 ≤ k then
        Polynomial.C (1 - α) * Polynomial.X * bernsteinPolynomial ℝ (n - 2) (k - 2)
      else 0).eval x =
      if 2 ≤ k then
        (Polynomial.C (1 - α) * Polynomial.X * bernsteinPolynomial ℝ (n - 2) (k - 2)).eval x
      else 0 := by split_ifs <;> simp
  rw [hmid, hp2, hp3,
    show (1 - α) * (1 - x) * (bernsteinPolynomial ℝ (n - 2) k).eval x =
      (1 - α) * ((bernsteinPolynomial ℝ (n - 2) k).eval x * (1 - x)) by ring,
    hp1]
  ring

/-- Nonnegativity $b_{n, k}^\alpha(x) \ge 0$ for $\alpha \in [0, 1]$ and $x \in [0, 1]$. -/
theorem alphaBernsteinBasis_nonneg (n k : ℕ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (x : unitInterval) :
    0 ≤ alphaBernsteinBasis n k α x := by
  have hb : ∀ m j : ℕ, 0 ≤ (bernsteinPolynomial ℝ m j).eval (x : ℝ) := fun m j ↦ by
    rw [bernsteinPolynomial]
    simp only [Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one]
    have hx0 : 0 ≤ (x : ℝ) := x.2.1
    have hx1 : 0 ≤ 1 - (x : ℝ) := sub_nonneg.mpr x.2.2
    positivity
  rw [alphaBernsteinBasis_def, alphaBernsteinBasisPoly]
  split_ifs with hn1 hk2
  · exact hb n k
  · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_X]
    have hx0 : 0 ≤ (x : ℝ) := x.2.1
    have hx1 : 0 ≤ 1 - (x : ℝ) := sub_nonneg.mpr x.2.2
    have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
    have t1 := hb (n - 2) k
    have t2 := hb (n - 2) (k - 2)
    have t3 := hb n k
    positivity
  · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_X, add_zero]
    have hx1 : 0 ≤ 1 - (x : ℝ) := sub_nonneg.mpr x.2.2
    have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
    have t1 := hb (n - 2) k
    have t3 := hb n k
    positivity

private lemma sum_shift_two {M : Type*} [AddCommGroup M] (n : ℕ) (hn : 2 ≤ n) (g : ℕ → M) :
    (∑ k ∈ Finset.range (n + 1), if 2 ≤ k then g (k - 2) else 0) =
      ∑ j ∈ Finset.range (n - 2 + 1), g j := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [show m + 2 + 1 = 2 + (m + 1) by omega, Finset.sum_range_add]
  have h0 : (∑ x ∈ Finset.range 2, if 2 ≤ x then g (x - 2) else 0) = 0 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    simp
  rw [h0, zero_add, Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp

private lemma sum_bernstein_drop_two_add (m : ℕ) (f : ℕ → ℝ[X]) :
    (∑ k ∈ Finset.range (m + 2 + 1), f k * bernsteinPolynomial ℝ m k) =
      ∑ k ∈ Finset.range (m + 1), f k * bernsteinPolynomial ℝ m k := by
  rw [show m + 2 + 1 = (m + 1) + 2 by omega, Finset.sum_range_add]
  have htail : (∑ x ∈ Finset.range 2,
      f (m + 1 + x) * bernsteinPolynomial ℝ m (m + 1 + x)) = 0 := by
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rw [bernsteinPolynomial.eq_zero_of_lt ℝ (by omega), mul_zero]
  rw [htail, add_zero]

private lemma sum_bernstein_drop_two (n : ℕ) (hn : 2 ≤ n) (f : ℕ → ℝ[X]) :
    (∑ k ∈ Finset.range (n + 1), f k * bernsteinPolynomial ℝ (n - 2) k) =
      ∑ k ∈ Finset.range (n - 2 + 1), f k * bernsteinPolynomial ℝ (n - 2) k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  simpa using sum_bernstein_drop_two_add m f

/-- Partition of unity $\sum_{k = 0}^n b_{n, k}^\alpha(X) = 1$ in $\mathbb{R}[X]$. -/
theorem sum_alphaBernsteinBasisPoly (n : ℕ) (α : ℝ) :
    ∑ k ∈ Finset.range (n + 1), alphaBernsteinBasisPoly n k α = 1 := by
  by_cases hn1 : n ≤ 1
  · simp [alphaBernsteinBasisPoly, hn1, bernsteinPolynomial.sum]
  · have hn2 : 2 ≤ n := by omega
    simp only [alphaBernsteinBasisPoly, hn1, ↓reduceIte]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have s1 : (∑ k ∈ Finset.range (n + 1),
        Polynomial.C (1 - α) * (1 - Polynomial.X) * bernsteinPolynomial ℝ (n - 2) k) =
        Polynomial.C (1 - α) * (1 - Polynomial.X) := by
      rw [sum_bernstein_drop_two n hn2 (fun _ ↦ Polynomial.C (1 - α) * (1 - Polynomial.X)),
        ← Finset.mul_sum, bernsteinPolynomial.sum, mul_one]
    have s2 : (∑ k ∈ Finset.range (n + 1),
        if 2 ≤ k then
          Polynomial.C (1 - α) * Polynomial.X * bernsteinPolynomial ℝ (n - 2) (k - 2)
        else 0) = Polynomial.C (1 - α) * Polynomial.X := by
      rw [sum_shift_two n hn2 (fun j ↦ Polynomial.C (1 - α) * Polynomial.X *
        bernsteinPolynomial ℝ (n - 2) j), ← Finset.mul_sum, bernsteinPolynomial.sum, mul_one]
    have s3 : (∑ k ∈ Finset.range (n + 1), Polynomial.C α * bernsteinPolynomial ℝ n k) =
        Polynomial.C α := by
      rw [← Finset.mul_sum, bernsteinPolynomial.sum, mul_one]
    rw [s1, s2, s3]
    ext d; simp only [Polynomial.C_sub, Polynomial.C_1]; ring_nf

/-- Pointwise partition of unity $\sum_{k = 0}^n b_{n, k}^\alpha(x) = 1$. -/
@[simp]
theorem sum_alphaBernsteinBasis (n : ℕ) (α x : ℝ) :
    ∑ k ∈ Finset.range (n + 1), alphaBernsteinBasis n k α x = 1 := by
  simp_rw [alphaBernsteinBasis_def, ← Polynomial.eval_finsetSum, sum_alphaBernsteinBasisPoly,
    Polynomial.eval_one]

/-- First-moment polynomial identity $\sum_{k = 0}^n k\, b_{n, k}^\alpha(X) = n X$ for all
$n \in \mathbb{N}$ and $\alpha \in \mathbb{R}$. -/
theorem sum_mul_alphaBernsteinBasisPoly (n : ℕ) (α : ℝ) :
    ∑ k ∈ Finset.range (n + 1), (k : ℝ[X]) * alphaBernsteinBasisPoly n k α =
      (n : ℝ[X]) * Polynomial.X := by
  have hb1 : ∀ m : ℕ, ∑ k ∈ Finset.range (m + 1), (k : ℝ[X]) * bernsteinPolynomial ℝ m k =
      (m : ℝ[X]) * Polynomial.X := fun m ↦ by
    have h := bernsteinPolynomial.sum_smul ℝ m
    simpa [nsmul_eq_mul] using h
  by_cases hn1 : n ≤ 1
  · simp [alphaBernsteinBasisPoly, hn1, hb1 n]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    simp only [alphaBernsteinBasisPoly, hn1, ↓reduceIte, Nat.add_sub_cancel, mul_add,
      Finset.sum_add_distrib]
    have s1 : (∑ k ∈ Finset.range (m + 2 + 1),
        (k : ℝ[X]) * (Polynomial.C (1 - α) * (1 - Polynomial.X) *
          bernsteinPolynomial ℝ m k)) =
        Polynomial.C (1 - α) * (1 - Polynomial.X) * ((m : ℝ[X]) * Polynomial.X) := by
      have hcongr : (∑ k ∈ Finset.range (m + 2 + 1),
          (k : ℝ[X]) * (Polynomial.C (1 - α) * (1 - Polynomial.X) *
            bernsteinPolynomial ℝ m k)) =
          ∑ k ∈ Finset.range (m + 2 + 1),
            (Polynomial.C (1 - α) * (1 - Polynomial.X) * (k : ℝ[X])) *
              bernsteinPolynomial ℝ m k :=
        Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hcongr, sum_bernstein_drop_two_add m
        (fun k ↦ Polynomial.C (1 - α) * (1 - Polynomial.X) * (k : ℝ[X]))]
      simp only [mul_assoc, ← Finset.mul_sum, hb1 m]
    have s2 : (∑ k ∈ Finset.range (m + 2 + 1),
        (k : ℝ[X]) * (if 2 ≤ k then
          Polynomial.C (1 - α) * Polynomial.X * bernsteinPolynomial ℝ m (k - 2) else 0)) =
        Polynomial.C (1 - α) * Polynomial.X * ((m : ℝ[X]) * Polynomial.X + 2) := by
      have hite : (∑ k ∈ Finset.range (m + 2 + 1),
          (k : ℝ[X]) * (if 2 ≤ k then
            Polynomial.C (1 - α) * Polynomial.X * bernsteinPolynomial ℝ m (k - 2) else 0)) =
          ∑ k ∈ Finset.range (m + 2 + 1),
            if 2 ≤ k then
              (((k - 2 : ℕ) : ℝ[X]) + 2) *
                (Polynomial.C (1 - α) * Polynomial.X * bernsteinPolynomial ℝ m (k - 2))
            else 0 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs with hk2
        · have hk_eq : (k : ℝ[X]) = ((k - 2 : ℕ) : ℝ[X]) + 2 := by
            rw [show k = (k - 2) + 2 by omega]; push_cast; ring
          rw [hk_eq]
        · simp
      rw [hite, sum_shift_two (m + 2) (by omega)
        (fun j ↦ ((j : ℝ[X]) + 2) * (Polynomial.C (1 - α) * Polynomial.X *
          bernsteinPolynomial ℝ m j))]
      simp only [Nat.add_sub_cancel]
      have hsplit : (∑ j ∈ Finset.range (m + 1),
          ((j : ℝ[X]) + 2) * (Polynomial.C (1 - α) * Polynomial.X *
            bernsteinPolynomial ℝ m j)) =
          Polynomial.C (1 - α) * Polynomial.X *
            ((∑ j ∈ Finset.range (m + 1), (j : ℝ[X]) * bernsteinPolynomial ℝ m j) +
              2 * ∑ j ∈ Finset.range (m + 1), bernsteinPolynomial ℝ m j) := by
        rw [mul_add, Finset.mul_sum, ← mul_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsplit, hb1 m, bernsteinPolynomial.sum, mul_one]
    have s3 : (∑ k ∈ Finset.range (m + 2 + 1),
        (k : ℝ[X]) * (Polynomial.C α * bernsteinPolynomial ℝ (m + 2) k)) =
        Polynomial.C α * (((m : ℝ[X]) + 2) * Polynomial.X) := by
      have hcongr : (∑ k ∈ Finset.range (m + 2 + 1),
          (k : ℝ[X]) * (Polynomial.C α * bernsteinPolynomial ℝ (m + 2) k)) =
          Polynomial.C α *
            ∑ k ∈ Finset.range (m + 2 + 1), (k : ℝ[X]) * bernsteinPolynomial ℝ (m + 2) k := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hcongr, hb1 (m + 2)]; push_cast; rfl
    rw [s1, s2, s3]
    simp only [Polynomial.C_sub, Polynomial.C_1, Nat.cast_add, Nat.cast_ofNat]
    ring

/-- Second-moment polynomial identity for $n \ge 2$:
$\sum_{k = 0}^n k^2 b_{n, k}^\alpha(X) = n^2 X^2 + (n + 2(1 - \alpha)) X (1 - X)$. -/
theorem sum_sq_mul_alphaBernsteinBasisPoly {n : ℕ} (hn : 2 ≤ n) (α : ℝ) :
    ∑ k ∈ Finset.range (n + 1), (k : ℝ[X]) ^ 2 * alphaBernsteinBasisPoly n k α =
      (n : ℝ[X]) ^ 2 * Polynomial.X ^ 2 +
        ((n : ℝ[X]) + 2 * Polynomial.C (1 - α)) * Polynomial.X * (1 - Polynomial.X) := by
  have hb1 : ∀ r : ℕ, ∑ k ∈ Finset.range (r + 1), (k : ℝ[X]) * bernsteinPolynomial ℝ r k =
      (r : ℝ[X]) * Polynomial.X := fun r ↦ by
    simpa [nsmul_eq_mul] using bernsteinPolynomial.sum_smul ℝ r
  have hb2 : ∀ r : ℕ, ∑ k ∈ Finset.range (r + 1), (k : ℝ[X]) ^ 2 * bernsteinPolynomial ℝ r k =
      (r : ℝ[X]) ^ 2 * Polynomial.X ^ 2 + (r : ℝ[X]) * Polynomial.X * (1 - Polynomial.X) := by
    intro r
    have hvar := bernsteinPolynomial.variance ℝ r
    have hexp : (∑ k ∈ Finset.range (r + 1),
        ((k : ℝ[X]) - (r : ℝ[X]) * Polynomial.X) ^ 2 * bernsteinPolynomial ℝ r k) =
        (∑ k ∈ Finset.range (r + 1), (k : ℝ[X]) ^ 2 * bernsteinPolynomial ℝ r k) -
          2 * (r : ℝ[X]) * Polynomial.X *
            (∑ k ∈ Finset.range (r + 1), (k : ℝ[X]) * bernsteinPolynomial ℝ r k) +
          (r : ℝ[X]) ^ 2 * Polynomial.X ^ 2 *
            (∑ k ∈ Finset.range (r + 1), bernsteinPolynomial ℝ r k) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hvar' : (∑ k ∈ Finset.range (r + 1),
        ((k : ℝ[X]) - (r : ℝ[X]) * Polynomial.X) ^ 2 * bernsteinPolynomial ℝ r k) =
        (r : ℝ[X]) * Polynomial.X * (1 - Polynomial.X) := by
      simpa only [nsmul_eq_mul] using
        (Finset.sum_congr rfl fun k _ ↦ by
          rw [nsmul_eq_mul]; ring :
          (∑ k ∈ Finset.range (r + 1),
            ((k : ℝ[X]) - (r : ℝ[X]) * Polynomial.X) ^ 2 * bernsteinPolynomial ℝ r k) =
          ∑ ν ∈ Finset.range (r + 1),
            (r • Polynomial.X - (ν : ℝ[X])) ^ 2 * bernsteinPolynomial ℝ r ν).trans hvar
    rw [hb1 r, bernsteinPolynomial.sum, mul_one] at hexp
    linear_combination -hexp + hvar'
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hn1 : ¬ m + 2 ≤ 1 := by omega
  simp only [alphaBernsteinBasisPoly, hn1, ↓reduceIte, Nat.add_sub_cancel, mul_add,
    Finset.sum_add_distrib]
  have s1 : (∑ k ∈ Finset.range (m + 2 + 1),
      (k : ℝ[X]) ^ 2 * (Polynomial.C (1 - α) * (1 - Polynomial.X) *
        bernsteinPolynomial ℝ m k)) =
      Polynomial.C (1 - α) * (1 - Polynomial.X) *
        ((m : ℝ[X]) ^ 2 * Polynomial.X ^ 2 + (m : ℝ[X]) * Polynomial.X * (1 - Polynomial.X)) := by
    have hcongr : (∑ k ∈ Finset.range (m + 2 + 1),
        (k : ℝ[X]) ^ 2 * (Polynomial.C (1 - α) * (1 - Polynomial.X) *
          bernsteinPolynomial ℝ m k)) =
        ∑ k ∈ Finset.range (m + 2 + 1),
          (Polynomial.C (1 - α) * (1 - Polynomial.X) * (k : ℝ[X]) ^ 2) *
            bernsteinPolynomial ℝ m k :=
      Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hcongr, sum_bernstein_drop_two_add m
      (fun k ↦ Polynomial.C (1 - α) * (1 - Polynomial.X) * (k : ℝ[X]) ^ 2)]
    simp only [mul_assoc, ← Finset.mul_sum, hb2 m]
  have s2 : (∑ k ∈ Finset.range (m + 2 + 1),
      (k : ℝ[X]) ^ 2 * (if 2 ≤ k then
        Polynomial.C (1 - α) * Polynomial.X * bernsteinPolynomial ℝ m (k - 2) else 0)) =
      Polynomial.C (1 - α) * Polynomial.X *
        (((m : ℝ[X]) ^ 2 * Polynomial.X ^ 2 + (m : ℝ[X]) * Polynomial.X * (1 - Polynomial.X)) +
          4 * ((m : ℝ[X]) * Polynomial.X) + 4) := by
    have hite : (∑ k ∈ Finset.range (m + 2 + 1),
        (k : ℝ[X]) ^ 2 * (if 2 ≤ k then
          Polynomial.C (1 - α) * Polynomial.X * bernsteinPolynomial ℝ m (k - 2) else 0)) =
        ∑ k ∈ Finset.range (m + 2 + 1),
          if 2 ≤ k then
            (((k - 2 : ℕ) : ℝ[X]) + 2) ^ 2 *
              (Polynomial.C (1 - α) * Polynomial.X * bernsteinPolynomial ℝ m (k - 2))
          else 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with hk2
      · have hk_eq : (k : ℝ[X]) = ((k - 2 : ℕ) : ℝ[X]) + 2 := by
          rw [show k = (k - 2) + 2 by omega]; push_cast; ring
        rw [hk_eq]
      · simp
    rw [hite, sum_shift_two (m + 2) (by omega)
      (fun j ↦ ((j : ℝ[X]) + 2) ^ 2 * (Polynomial.C (1 - α) * Polynomial.X *
        bernsteinPolynomial ℝ m j))]
    simp only [Nat.add_sub_cancel]
    have hsplit : (∑ j ∈ Finset.range (m + 1),
        ((j : ℝ[X]) + 2) ^ 2 * (Polynomial.C (1 - α) * Polynomial.X *
          bernsteinPolynomial ℝ m j)) =
        Polynomial.C (1 - α) * Polynomial.X *
          ((∑ j ∈ Finset.range (m + 1), (j : ℝ[X]) ^ 2 * bernsteinPolynomial ℝ m j) +
            4 * (∑ j ∈ Finset.range (m + 1), (j : ℝ[X]) * bernsteinPolynomial ℝ m j) +
            4 * (∑ j ∈ Finset.range (m + 1), bernsteinPolynomial ℝ m j)) := by
      rw [mul_add, mul_add, Finset.mul_sum, ← mul_assoc, Finset.mul_sum, ← mul_assoc,
        Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsplit, hb2 m, hb1 m, bernsteinPolynomial.sum, mul_one]
  have s3 : (∑ k ∈ Finset.range (m + 2 + 1),
      (k : ℝ[X]) ^ 2 * (Polynomial.C α * bernsteinPolynomial ℝ (m + 2) k)) =
      Polynomial.C α *
        (((m + 2 : ℕ) : ℝ[X]) ^ 2 * Polynomial.X ^ 2 +
          ((m + 2 : ℕ) : ℝ[X]) * Polynomial.X * (1 - Polynomial.X)) := by
    have hcongr : (∑ k ∈ Finset.range (m + 2 + 1),
        (k : ℝ[X]) ^ 2 * (Polynomial.C α * bernsteinPolynomial ℝ (m + 2) k)) =
        Polynomial.C α *
          ∑ k ∈ Finset.range (m + 2 + 1), (k : ℝ[X]) ^ 2 * bernsteinPolynomial ℝ (m + 2) k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hcongr, hb2 (m + 2)]
  rw [s1, s2, s3]
  simp only [Polynomial.C_sub, Polynomial.C_1, Nat.cast_add, Nat.cast_ofNat]
  ring

/-- Pointwise first-moment identity $\sum_{k = 0}^n k\, b_{n, k}^\alpha(x) = n x$. -/
theorem sum_mul_alphaBernsteinBasis (n : ℕ) (α x : ℝ) :
    ∑ k ∈ Finset.range (n + 1), (k : ℝ) * alphaBernsteinBasis n k α x = (n : ℝ) * x := by
  have h := congr_arg (Polynomial.eval x) (sum_mul_alphaBernsteinBasisPoly n α)
  simpa [alphaBernsteinBasis_def, Polynomial.eval_finsetSum] using h

/-- Pointwise second-moment identity for $n \ge 2$:
$\sum_{k = 0}^n k^2 b_{n, k}^\alpha(x) = n^2 x^2 + (n + 2(1 - \alpha)) x (1 - x)$. -/
theorem sum_sq_mul_alphaBernsteinBasis {n : ℕ} (hn : 2 ≤ n) (α x : ℝ) :
    ∑ k ∈ Finset.range (n + 1), (k : ℝ) ^ 2 * alphaBernsteinBasis n k α x =
      (n : ℝ) ^ 2 * x ^ 2 + ((n : ℝ) + 2 * (1 - α)) * x * (1 - x) := by
  have h := congr_arg (Polynomial.eval x) (sum_sq_mul_alphaBernsteinBasisPoly hn α)
  simpa [alphaBernsteinBasis_def, Polynomial.eval_finsetSum] using h

private lemma bernstein_fourth_central_le (r : ℕ) (x : unitInterval) :
    ∑ k ∈ Finset.range (r + 1),
      ((k : ℝ) - (r : ℝ) * (x : ℝ)) ^ 4 * (bernsteinPolynomial ℝ r k).eval (x : ℝ) ≤
      (r : ℝ) ^ 2 + (r : ℝ) := by
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  · have hm := bernsteinPosLinearMap_centralMoment_four hr0 x
    rw [PositiveLinearMap.centralMoment_def, bernsteinPosLinearMap_apply] at hm
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr0)
    have hsum : (∑ k ∈ Finset.range (r + 1),
        ((k : ℝ) - (r : ℝ) * (x : ℝ)) ^ 4 * (bernsteinPolynomial ℝ r k).eval (x : ℝ)) =
        (r : ℝ) ^ 4 * (bernsteinPosLinearMap r).centralMoment 4 x := by
      rw [PositiveLinearMap.centralMoment_def, bernsteinPosLinearMap_apply, Finset.mul_sum,
        ← Fin.sum_univ_eq_sum_range (fun k ↦
          ((k : ℝ) - (r : ℝ) * (x : ℝ)) ^ 4 * (bernsteinPolynomial ℝ r k).eval (x : ℝ))]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [bernstein_apply, bernsteinPolynomial, bernstein.z, ContinuousMap.pow_apply,
        ContinuousMap.sub_apply, ContinuousMap.restrict_apply, ContinuousMap.id_apply,
        ContinuousMap.const_apply, Polynomial.eval_mul, Polynomial.eval_natCast,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one]
      have hk : ((k : ℝ) - (r : ℝ) * (x : ℝ)) ^ 4 = (r : ℝ) ^ 4 * (((k : ℝ) / r - x) ^ 4) := by
        field_simp [hr_pos.ne']
      rw [hk]; ring
    rw [hsum, bernsteinPosLinearMap_centralMoment_four hr0 x]
    have hx0 : 0 ≤ (x : ℝ) := x.2.1
    have hx1 : 0 ≤ 1 - (x : ℝ) := sub_nonneg.mpr x.2.2
    have hprod : (x : ℝ) * (1 - (x : ℝ)) ≤ 1 / 4 := by
      nlinarith [sq_nonneg ((x : ℝ) - 1 / 2)]
    have h1 : (r : ℝ) ^ 4 * (3 * (x : ℝ) ^ 2 * (1 - (x : ℝ)) ^ 2 / (r : ℝ) ^ 2 +
        (x : ℝ) * (1 - (x : ℝ)) * (1 - 6 * (x : ℝ) * (1 - (x : ℝ))) / (r : ℝ) ^ 3) =
        3 * ((x : ℝ) * (1 - (x : ℝ))) ^ 2 * (r : ℝ) ^ 2 +
          (x : ℝ) * (1 - (x : ℝ)) * (1 - 6 * ((x : ℝ) * (1 - (x : ℝ)))) * (r : ℝ) := by
      field_simp [hr_pos.ne']
    rw [h1]
    have ht1 : 3 * ((x : ℝ) * (1 - (x : ℝ))) ^ 2 ≤ 1 := by
      nlinarith [mul_nonneg hx0 hx1]
    have ht2 : (x : ℝ) * (1 - (x : ℝ)) * (1 - 6 * ((x : ℝ) * (1 - (x : ℝ)))) ≤ 1 := by
      nlinarith [mul_nonneg hx0 hx1]
    nlinarith [sq_nonneg (r : ℝ)]

/-- Fourth central moment bound for the $\alpha$-Bernstein basis ($\alpha \in [0, 1]$):
$\sum_{k = 0}^n (k - n x)^4 b_{n, k}^\alpha(x) \le 24 (n^2 + n + 1)$. -/
lemma sum_fourth_central_alphaBernsteinBasis_le (n : ℕ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (x : unitInterval) :
    ∑ k ∈ Finset.range (n + 1),
      ((k : ℝ) - (n : ℝ) * (x : ℝ)) ^ 4 * alphaBernsteinBasis n k α x ≤
      24 * ((n : ℝ) ^ 2 + (n : ℝ) + 1) := by
  have hcauch : ∀ a b : ℝ, (a + b) ^ 4 ≤ 8 * a ^ 4 + 8 * b ^ 4 := fun a b ↦ by
    nlinarith [sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (a - b), sq_nonneg (a + b),
      sq_nonneg (a * (a - b)), sq_nonneg (b * (a - b))]
  have hb_nn : ∀ m j : ℕ, 0 ≤ (bernsteinPolynomial ℝ m j).eval (x : ℝ) := fun m j ↦ by
    rw [bernsteinPolynomial]
    simp only [Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one]
    have hx0 : 0 ≤ (x : ℝ) := x.2.1
    have hx1 : 0 ≤ 1 - (x : ℝ) := sub_nonneg.mpr x.2.2
    positivity
  by_cases hn1 : n ≤ 1
  · have hstep : ∑ k ∈ Finset.range (n + 1),
        ((k : ℝ) - (n : ℝ) * (x : ℝ)) ^ 4 * alphaBernsteinBasis n k α x =
        ∑ k ∈ Finset.range (n + 1),
          ((k : ℝ) - (n : ℝ) * (x : ℝ)) ^ 4 * (bernsteinPolynomial ℝ n k).eval (x : ℝ) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [alphaBernsteinBasis_def, alphaBernsteinBasisPoly, hn1]
    rw [hstep]
    have hb := bernstein_fourth_central_le n x
    nlinarith [sq_nonneg (n : ℝ)]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have hx0 : 0 ≤ (x : ℝ) := x.2.1
    have hx1 : 0 ≤ 1 - (x : ℝ) := sub_nonneg.mpr x.2.2
    have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
    have hsplit : ∑ k ∈ Finset.range (m + 2 + 1),
        ((k : ℝ) - ((m + 2 : ℕ) : ℝ) * (x : ℝ)) ^ 4 * alphaBernsteinBasis (m + 2) k α x =
        (1 - α) * (1 - (x : ℝ)) *
          (∑ k ∈ Finset.range (m + 1),
            ((k : ℝ) - ((m + 2 : ℕ) : ℝ) * (x : ℝ)) ^ 4 *
              (bernsteinPolynomial ℝ m k).eval (x : ℝ)) +
        (1 - α) * (x : ℝ) *
          (∑ j ∈ Finset.range (m + 1),
            (((j : ℝ) + 2) - ((m + 2 : ℕ) : ℝ) * (x : ℝ)) ^ 4 *
              (bernsteinPolynomial ℝ m j).eval (x : ℝ)) +
        α * (∑ k ∈ Finset.range (m + 2 + 1),
          ((k : ℝ) - ((m + 2 : ℕ) : ℝ) * (x : ℝ)) ^ 4 *
            (bernsteinPolynomial ℝ (m + 2) k).eval (x : ℝ)) := by
      have hexp : ∀ k, alphaBernsteinBasis (m + 2) k α x =
          (1 - α) * (1 - (x : ℝ)) * (bernsteinPolynomial ℝ m k).eval (x : ℝ) +
          (if 2 ≤ k then (1 - α) * (x : ℝ) * (bernsteinPolynomial ℝ m (k - 2)).eval (x : ℝ)
           else 0) +
          α * (bernsteinPolynomial ℝ (m + 2) k).eval (x : ℝ) := fun k ↦ by
        rw [alphaBernsteinBasis_def, alphaBernsteinBasisPoly, ite_eq_right_iff.mpr fun h ↦ by omega]
        simp only [Nat.add_sub_cancel, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
        congr 2; split_ifs <;> simp
      simp_rw [hexp, mul_add, Finset.sum_add_distrib]
      congr 2
      · rw [show m + 2 + 1 = (m + 1) + 2 by omega, Finset.sum_range_add]
        have htail : (∑ i ∈ Finset.range 2,
            ((m + 1 + i : ℕ) - ((m + 2 : ℕ) : ℝ) * (x : ℝ)) ^ 4 *
              ((1 - α) * (1 - (x : ℝ)) *
                (bernsteinPolynomial ℝ m (m + 1 + i)).eval (x : ℝ))) = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          rw [bernsteinPolynomial.eq_zero_of_lt ℝ (by omega)]; simp
        rw [htail, add_zero, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      · have hite : (∑ k ∈ Finset.range (m + 2 + 1),
            ((k : ℝ) - ((m + 2 : ℕ) : ℝ) * (x : ℝ)) ^ 4 *
              (if 2 ≤ k then (1 - α) * (x : ℝ) * (bernsteinPolynomial ℝ m (k - 2)).eval (x : ℝ)
               else 0)) =
            ∑ k ∈ Finset.range (m + 2 + 1),
              if 2 ≤ k then
                ((((k - 2 : ℕ) : ℝ) + 2) - ((m + 2 : ℕ) : ℝ) * (x : ℝ)) ^ 4 *
                  ((1 - α) * (x : ℝ) * (bernsteinPolynomial ℝ m (k - 2)).eval (x : ℝ))
              else 0 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          split_ifs with hk2
          · rw [show (k : ℝ) = ((k - 2 : ℕ) : ℝ) + 2 by
              rw [show k = (k - 2) + 2 by omega]; push_cast; ring]
          · simp
        rw [hite, sum_shift_two (m + 2) (by omega)
          (fun j ↦ (((j : ℝ) + 2) - ((m + 2 : ℕ) : ℝ) * (x : ℝ)) ^ 4 *
            ((1 - α) * (x : ℝ) * (bernsteinPolynomial ℝ m j).eval (x : ℝ)))]
        simp only [Nat.add_sub_cancel, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      · rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsplit]
    have hsum_b : ∑ j ∈ Finset.range (m + 1), (bernsteinPolynomial ℝ m j).eval (x : ℝ) = 1 := by
      rw [← Polynomial.eval_finsetSum, bernsteinPolynomial.sum, Polynomial.eval_one]
    have b1 : ∑ k ∈ Finset.range (m + 1),
        ((k : ℝ) - ((m + 2 : ℕ) : ℝ) * (x : ℝ)) ^ 4 *
          (bernsteinPolynomial ℝ m k).eval (x : ℝ) ≤
        8 * ((m : ℝ) ^ 2 + (m : ℝ)) + 128 := by
      have hle : ∀ k ∈ Finset.range (m + 1),
          ((k : ℝ) - ((m + 2 : ℕ) : ℝ) * (x : ℝ)) ^ 4 *
            (bernsteinPolynomial ℝ m k).eval (x : ℝ) ≤
          8 * (((k : ℝ) - (m : ℝ) * (x : ℝ)) ^ 4 * (bernsteinPolynomial ℝ m k).eval (x : ℝ)) +
            128 * (bernsteinPolynomial ℝ m k).eval (x : ℝ) := fun k _ ↦ by
        have hd : (k : ℝ) - ((m + 2 : ℕ) : ℝ) * (x : ℝ) =
            ((k : ℝ) - (m : ℝ) * (x : ℝ)) + (-2 * (x : ℝ)) := by push_cast; ring
        have hc := hcauch ((k : ℝ) - (m : ℝ) * (x : ℝ)) (-2 * (x : ℝ))
        have h2x : (-2 * (x : ℝ)) ^ 4 ≤ 16 := by
          have hx4 : (x : ℝ) ^ 4 ≤ 1 := pow_le_one₀ hx0 x.2.2
          linarith [show (-2 * (x : ℝ)) ^ 4 = 16 * (x : ℝ) ^ 4 by ring]
        rw [hd]
        nlinarith [hb_nn m k]
      calc _ ≤ ∑ k ∈ Finset.range (m + 1),
            (8 * (((k : ℝ) - (m : ℝ) * (x : ℝ)) ^ 4 * (bernsteinPolynomial ℝ m k).eval (x : ℝ)) +
              128 * (bernsteinPolynomial ℝ m k).eval (x : ℝ)) := Finset.sum_le_sum hle
        _ = 8 * (∑ k ∈ Finset.range (m + 1),
              ((k : ℝ) - (m : ℝ) * (x : ℝ)) ^ 4 * (bernsteinPolynomial ℝ m k).eval (x : ℝ)) +
            128 * (∑ k ∈ Finset.range (m + 1), (bernsteinPolynomial ℝ m k).eval (x : ℝ)) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ 8 * ((m : ℝ) ^ 2 + (m : ℝ)) + 128 := by
              rw [hsum_b]; linarith [bernstein_fourth_central_le m x]
    have b2 : ∑ j ∈ Finset.range (m + 1),
        (((j : ℝ) + 2) - ((m + 2 : ℕ) : ℝ) * (x : ℝ)) ^ 4 *
          (bernsteinPolynomial ℝ m j).eval (x : ℝ) ≤
        8 * ((m : ℝ) ^ 2 + (m : ℝ)) + 128 := by
      have hle : ∀ j ∈ Finset.range (m + 1),
          (((j : ℝ) + 2) - ((m + 2 : ℕ) : ℝ) * (x : ℝ)) ^ 4 *
            (bernsteinPolynomial ℝ m j).eval (x : ℝ) ≤
          8 * (((j : ℝ) - (m : ℝ) * (x : ℝ)) ^ 4 * (bernsteinPolynomial ℝ m j).eval (x : ℝ)) +
            128 * (bernsteinPolynomial ℝ m j).eval (x : ℝ) := fun j _ ↦ by
        have hd : ((j : ℝ) + 2) - ((m + 2 : ℕ) : ℝ) * (x : ℝ) =
            ((j : ℝ) - (m : ℝ) * (x : ℝ)) + 2 * (1 - (x : ℝ)) := by push_cast; ring
        have hc := hcauch ((j : ℝ) - (m : ℝ) * (x : ℝ)) (2 * (1 - (x : ℝ)))
        have h2x : (2 * (1 - (x : ℝ))) ^ 4 ≤ 16 := by
          have hx4 : (1 - (x : ℝ)) ^ 4 ≤ 1 := pow_le_one₀ hx1 (by linarith)
          linarith [show (2 * (1 - (x : ℝ))) ^ 4 = 16 * (1 - (x : ℝ)) ^ 4 by ring]
        rw [hd]
        nlinarith [hb_nn m j]
      calc _ ≤ ∑ j ∈ Finset.range (m + 1),
            (8 * (((j : ℝ) - (m : ℝ) * (x : ℝ)) ^ 4 * (bernsteinPolynomial ℝ m j).eval (x : ℝ)) +
              128 * (bernsteinPolynomial ℝ m j).eval (x : ℝ)) := Finset.sum_le_sum hle
        _ = 8 * (∑ j ∈ Finset.range (m + 1),
              ((j : ℝ) - (m : ℝ) * (x : ℝ)) ^ 4 * (bernsteinPolynomial ℝ m j).eval (x : ℝ)) +
            128 * (∑ j ∈ Finset.range (m + 1), (bernsteinPolynomial ℝ m j).eval (x : ℝ)) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ 8 * ((m : ℝ) ^ 2 + (m : ℝ)) + 128 := by
              rw [hsum_b]; linarith [bernstein_fourth_central_le m x]
    have b3 := bernstein_fourth_central_le (m + 2) x
    have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    push_cast at b3 ⊢
    have hcomb1 : (1 - α) * (1 - (x : ℝ)) *
        (∑ k ∈ Finset.range (m + 1),
          ((k : ℝ) - ((m : ℝ) + 2) * (x : ℝ)) ^ 4 * (bernsteinPolynomial ℝ m k).eval (x : ℝ)) ≤
        (1 - α) * (1 - (x : ℝ)) * (8 * ((m : ℝ) ^ 2 + (m : ℝ)) + 128) := by
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg h1α hx1)
      simpa [Nat.cast_add, Nat.cast_ofNat] using b1
    have hcomb2 : (1 - α) * (x : ℝ) *
        (∑ j ∈ Finset.range (m + 1),
          ((j : ℝ) + 2 - ((m : ℝ) + 2) * (x : ℝ)) ^ 4 *
            (bernsteinPolynomial ℝ m j).eval (x : ℝ)) ≤
        (1 - α) * (x : ℝ) * (8 * ((m : ℝ) ^ 2 + (m : ℝ)) + 128) := by
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg h1α hx0)
      simpa [Nat.cast_add, Nat.cast_ofNat] using b2
    have hcomb3 : α * (∑ k ∈ Finset.range (m + 2 + 1),
        ((k : ℝ) - ((m : ℝ) + 2) * (x : ℝ)) ^ 4 *
          (bernsteinPolynomial ℝ (m + 2) k).eval (x : ℝ)) ≤
        α * (((m : ℝ) + 2) ^ 2 + ((m : ℝ) + 2)) :=
      mul_le_mul_of_nonneg_left b3 hα0
    have h24 : 8 * ((m : ℝ) ^ 2 + (m : ℝ)) + 128 ≤
        24 * (((m : ℝ) + 2) ^ 2 + ((m : ℝ) + 2) + 1) := by
      nlinarith [sq_nonneg (m : ℝ)]
    have hsum12 : (1 - α) * (1 - (x : ℝ)) * (8 * ((m : ℝ) ^ 2 + (m : ℝ)) + 128) +
        (1 - α) * (x : ℝ) * (8 * ((m : ℝ) ^ 2 + (m : ℝ)) + 128) =
        (1 - α) * (8 * ((m : ℝ) ^ 2 + (m : ℝ)) + 128) := by ring
    nlinarith

/-- Sample node $\mathrm{proj}_{[0, 1]}(k / n) \in [0, 1]$ (equal to $k / n$ for all
$k \le n$, and $0$ when $n = 0$). -/
noncomputable def sampleNode (n k : ℕ) : unitInterval :=
  Set.projIcc 0 1 zero_le_one ((k : ℝ) / n)

/-- Definitional unfolding of `sampleNode`. -/
lemma sampleNode_def (n k : ℕ) :
    sampleNode n k = Set.projIcc 0 1 zero_le_one ((k : ℝ) / n) := rfl

/-- Coercion of `sampleNode` when $1 \le n$ and $k \le n$. -/
lemma coe_sampleNode {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    (sampleNode n k : ℝ) = (k : ℝ) / n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmem : (k : ℝ) / n ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hn_pos).mpr (by exact_mod_cast hk)⟩
  exact congr_arg Subtype.val (Set.projIcc_of_mem zero_le_one hmem)

private lemma continuous_alphaBernsteinBasis (n k : ℕ) (α : ℝ) :
    Continuous (fun x : unitInterval ↦ alphaBernsteinBasis n k α x) := by
  simp_rw [alphaBernsteinBasis_def]
  exact (alphaBernsteinBasisPoly n k α).continuous.comp continuous_subtype_val

/-- Chen et al.'s $\alpha$-Bernstein operator $T_{n, \alpha} : C([0, 1], \mathbb{R}) \to_p
C([0, 1], \mathbb{R})$ for $n \in \mathbb{N}$ and $\alpha \in [0, 1]$ (Section 1, Eq. (1.2),
L50–52). -/
noncomputable def alphaBernsteinOp (n : ℕ) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    C(unitInterval, ℝ) →ₚ[ℝ] C(unitInterval, ℝ) :=
  PositiveLinearMap.mk₀
    { toFun := fun f ↦
        ⟨fun x ↦ ∑ k ∈ Finset.range (n + 1), alphaBernsteinBasis n k α x * f (sampleNode n k),
          by
            have hc := fun k ↦ continuous_alphaBernsteinBasis n k α
            fun_prop⟩
      map_add' := fun f g ↦ by
        ext x; simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      map_smul' := fun c f ↦ by
        ext x; simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, smul_eq_mul,
          RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring }
    fun f hf ↦ ContinuousMap.le_def.mpr fun x ↦ by
      change 0 ≤ ∑ k ∈ Finset.range (n + 1), alphaBernsteinBasis n k α x * f (sampleNode n k)
      exact Finset.sum_nonneg fun k _ ↦
        mul_nonneg (alphaBernsteinBasis_nonneg n k hα0 hα1 x) (hf (sampleNode n k))

/-- Pointwise evaluation of `alphaBernsteinOp` for $f \in C([0, 1], \mathbb{R})$. -/
lemma alphaBernsteinOp_apply (n : ℕ) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (f : C(unitInterval, ℝ)) (x : unitInterval) :
    alphaBernsteinOp n α hα0 hα1 f x =
      ∑ k ∈ Finset.range (n + 1), alphaBernsteinBasis n k α x * f (sampleNode n k) := rfl

/-- Evaluation of `alphaBernsteinOp` when $f$ is the restriction of $F : \mathbb{R} \to
\mathbb{R}$ and $n \ge 1$. -/
lemma alphaBernsteinOp_apply_ext {n : ℕ} (hn : 1 ≤ n) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (F : ℝ → ℝ) (hF : ContinuousOn F unitInterval) (x : unitInterval) :
    alphaBernsteinOp n α hα0 hα1
        ⟨fun t ↦ F t, hF.comp_continuous continuous_subtype_val Subtype.prop⟩ x =
      ∑ k ∈ Finset.range (n + 1), alphaBernsteinBasis n k α x * F ((k : ℝ) / n) := by
  rw [alphaBernsteinOp_apply]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp [coe_sampleNode hn hkn]

/-- $T_{n, \alpha}(1) = 1$ (partition of unity). -/
@[simp]
theorem alphaBernsteinOp_one (n : ℕ) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    alphaBernsteinOp n α hα0 hα1 1 = 1 := by
  ext x
  simp [alphaBernsteinOp_apply]

/-- First moment $T_{n, \alpha}(e_1; x) = x$ for $n \ge 1$. -/
theorem alphaBernsteinOp_id {n : ℕ} (hn : 1 ≤ n) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (x : unitInterval) :
    alphaBernsteinOp n α hα0 hα1 (ContinuousMap.restrict unitInterval (.id ℝ)) x = x := by
  have hf_eq : ContinuousMap.restrict unitInterval (.id ℝ) =
      ⟨fun t ↦ id (t : ℝ),
        continuousOn_id.comp_continuous continuous_subtype_val Subtype.prop⟩ := by
    ext t; rfl
  rw [hf_eq, alphaBernsteinOp_apply_ext hn α hα0 hα1 id continuousOn_id x]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hcongr : (∑ k ∈ Finset.range (n + 1), alphaBernsteinBasis n k α x * id ((k : ℝ) / n)) =
      (1 / (n : ℝ)) * ∑ k ∈ Finset.range (n + 1), (k : ℝ) * alphaBernsteinBasis n k α x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [id_eq]; ring
  rw [hcongr, sum_mul_alphaBernsteinBasis]
  field_simp [hn_pos.ne']

/-- Second moment $T_{n, \alpha}(e_2; x) = x^2 + \frac{n + 2(1 - \alpha)}{n^2} x (1 - x)$ for
$n \ge 2$. -/
theorem alphaBernsteinOp_sq {n : ℕ} (hn : 2 ≤ n) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (x : unitInterval) :
    alphaBernsteinOp n α hα0 hα1 (ContinuousMap.restrict unitInterval (.id ℝ) ^ 2) x =
      (x : ℝ) ^ 2 + ((n : ℝ) + 2 * (1 - α)) / (n : ℝ) ^ 2 * (x : ℝ) * (1 - (x : ℝ)) := by
  have hf_eq : ContinuousMap.restrict unitInterval (.id ℝ) ^ 2 =
      ⟨fun t ↦ (t : ℝ) ^ 2,
        (continuousOn_id.pow 2).comp_continuous continuous_subtype_val Subtype.prop⟩ := by
    ext t; rfl
  rw [hf_eq, alphaBernsteinOp_apply_ext (by omega : 1 ≤ n) α hα0 hα1 (fun t ↦ t ^ 2)
    (continuousOn_id.pow 2) x]
  have hn_pos : (0 : ℝ) < n := by positivity
  have hcongr : (∑ k ∈ Finset.range (n + 1),
      alphaBernsteinBasis n k α x * (((k : ℝ) / n) ^ 2)) =
      (1 / (n : ℝ) ^ 2) *
        ∑ k ∈ Finset.range (n + 1), (k : ℝ) ^ 2 * alphaBernsteinBasis n k α x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hcongr, sum_sq_mul_alphaBernsteinBasis hn]
  field_simp [hn_pos.ne']

/-- Uniform convergence $T_{n, \alpha}(f) \to f$ on $[0, 1]$ as $n \to \infty$ for all
$\alpha \in [0, 1]$ and $f \in C([0, 1], \mathbb{R})$ (`main.tex:330`). -/
theorem tendsto_alphaBernsteinOp (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (f : C(unitInterval, ℝ)) :
    Tendsto (fun n ↦ alphaBernsteinOp n α hα0 hα1 f) atTop (𝓝 f) := by
  let L : ℕ → C(Icc (0 : ℝ) 1, ℝ) →ₚ[ℝ] C(Icc (0 : ℝ) 1, ℝ) :=
    fun n ↦ alphaBernsteinOp n α hα0 hα1
  let τ : C(Icc (0 : ℝ) 1, ℝ) := ContinuousMap.restrict (Icc 0 1) (.id ℝ)
  refine (PositiveLinearMap.forall_tendsto_iff_korovkin_Icc L).mpr ⟨?_, ?_, ?_⟩ f
  · simp [L]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    ext x
    exact (alphaBernsteinOp_id hn α hα0 hα1 x).symm
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have hzero : Tendsto (fun n : ℕ ↦ (3 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hzero
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < n := by positivity
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ ?_
    rw [ContinuousMap.sub_apply, Real.norm_eq_abs]
    have hsq := alphaBernsteinOp_sq hn α hα0 hα1 x
    change |alphaBernsteinOp n α hα0 hα1 (ContinuousMap.restrict unitInterval (.id ℝ) ^ 2) x -
        (x : ℝ) ^ 2| ≤ 3 / (n : ℝ)
    rw [hsq, add_sub_cancel_left]
    have hx0 : 0 ≤ (x : ℝ) := x.2.1
    have hx1 : 0 ≤ 1 - (x : ℝ) := sub_nonneg.mpr x.2.2
    have hnum_nn : 0 ≤ ((n : ℝ) + 2 * (1 - α)) / (n : ℝ) ^ 2 * (x : ℝ) * (1 - (x : ℝ)) := by
      have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
      positivity
    rw [abs_of_nonneg hnum_nn]
    calc ((n : ℝ) + 2 * (1 - α)) / (n : ℝ) ^ 2 * (x : ℝ) * (1 - (x : ℝ))
        = (((n : ℝ) + 2 * (1 - α)) / (n : ℝ) ^ 2) * ((x : ℝ) * (1 - (x : ℝ))) := by ring
      _ ≤ ((3 * (n : ℝ)) / (n : ℝ) ^ 2) * 1 := by
          have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
          refine mul_le_mul ?_ (by nlinarith [sq_nonneg (x : ℝ)]) (mul_nonneg hx0 hx1)
            (by positivity)
          exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = 3 / (n : ℝ) := by field_simp [hn_pos.ne']

end AlphaBernstein

end Papers.arxiv_2409_17594
