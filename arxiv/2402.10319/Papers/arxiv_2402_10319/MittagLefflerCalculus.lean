module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Om Kalthoum Wanassi, Delfim F. M. Torres,
   "Modeling Blood Alcohol Concentration Using Fractional Differential Equations Based on the
   $\psi$-Caputo Derivative", arXiv:2402.10319 (v1), https://arxiv.org/abs/2402.10319, DOI:
   https://doi.org/10.1002/mma.10002. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FractionalCalculus.PrabhakarKernel
public import PaperLib.Analysis.FractionalCalculus.PsiCaputo
public import PaperLib.Analysis.SpecialFunctions.MittagLeffler

import Papers.arxiv_2402_10319.PsiLaplace
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Bivariate Mittag-Leffler Functions and $\psi$-Caputo Calculus of Series Solutions

Develops the analytic Mittag-Leffler calculus underpinning Theorem 11,
Remark 12, and Section 3.2 of Wanassi and Torres (`arXiv:2402.10319v1`):

- The bivariate Mittag-Leffler function $E_{\alpha, \beta, \gamma}(x, y) =
  \sum_{m=0}^\infty \sum_{n=0}^\infty \frac{x^m y^n}{\Gamma(\alpha m + \beta n + \gamma)}$
  (Fernandez–Kürt–Özarslan 2020), with global absolute summability for all $\alpha, \beta > 0$
  and $\gamma \in \mathbb{R}$.
- Exact $\psi$-Caputo differentiation of $t \mapsto E_\alpha(c (\psi(t) - \psi(a))^\alpha)$
  for **all** $\alpha > 0$ (covering fractional orders $\alpha \in (0, 1)$, integer orders,
  and higher orders $\alpha > 1$ as used in Table 5).
- Exact $\psi$-Caputo differentiation of the forced double-series kernel
  $u \mapsto u^\beta E_{\alpha, \beta, \beta + 1}(-k_1 u^\alpha, -k_2 u^\beta)$ for **all**
  $\alpha, \beta > 0$.
- Exact equivalence between the double series of Euler Beta integrals in Eq. (11),
  the closed-form bivariate Mittag-Leffler double series, and the $\psi$-convolution with
  the two-parameter Mittag-Leffler kernel $E_{\beta, \beta}$.

## Main declarations

- `Papers.arxiv_2402_10319.bivariateMittagLeffler`,
  `Papers.arxiv_2402_10319.summable_norm_bivariateMittagLeffler_term`,
  `Papers.arxiv_2402_10319.bivariateMittagLeffler_eq_tsum_tsum`
- `Papers.arxiv_2402_10319.forcedMittagLefflerKernel`
- `Papers.arxiv_2402_10319.psiCaputoDeriv_mittagLefflerOne_sub_rpow`
- `Papers.arxiv_2402_10319.psiCaputoDeriv_forcedMittagLefflerKernel_sub`
- `Papers.arxiv_2402_10319.doubleSeries_integral_eq_forcedMittagLefflerKernel`
- `Papers.arxiv_2402_10319.psiConvolution_mittagLeffler_eq_forcedMittagLefflerKernel`

## Source correspondence

* `Wanassi_Torres-accepted.tex` (`arXiv:2402.10319v1`):
  - Section 3.1:
    exact $\psi$-Caputo differentiation of the homogeneous and forced Mittag-Leffler series
    and equivalence of the Beta-integral double sum, closed-form double sum, and
    $\psi$-convolution.
  - Section 3.2.3 (L709–716): `bivariateMittagLeffler` ($E_{\alpha, \beta, \gamma}$).

## Formalization Notes

None in this module.
-/

public section

open Filter MeasureTheory PaperLib.MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2402_10319

/-! ### Bivariate Mittag-Leffler Function -/

section BivariateMittagLeffler

/-- The naturally emerging bivariate Mittag-Leffler function (Fernandez–Kürt–Özarslan 2020):
$$E_{\alpha, \beta, \gamma}(x, y) = \sum_{m=0}^\infty \sum_{n=0}^\infty
  \frac{x^m y^n}{\Gamma(\alpha m + \beta n + \gamma)}.$$ -/
noncomputable def bivariateMittagLeffler (α β γ x y : ℝ) : ℝ :=
  ∑' p : ℕ × ℕ, x ^ p.1 * y ^ p.2 / Real.Gamma (α * (p.1 : ℝ) + β * (p.2 : ℝ) + γ)

lemma bivariateMittagLeffler_def (α β γ x y : ℝ) :
    bivariateMittagLeffler α β γ x y =
      ∑' p : ℕ × ℕ, x ^ p.1 * y ^ p.2 / Real.Gamma (α * (p.1 : ℝ) + β * (p.2 : ℝ) + γ) := by
  rw [bivariateMittagLeffler]

/-- Supermultiplicativity of the real Gamma function for arguments $\ge 1$:
$\Gamma(u) \Gamma(v) \le \Gamma(u + v)$ whenever $u \ge 1$ and $v \ge 1$. -/
private lemma gamma_mul_gamma_le_gamma_add {u v : ℝ} (hu : 1 ≤ u) (hv : 1 ≤ v) :
    Real.Gamma u * Real.Gamma v ≤ Real.Gamma (u + v) := by
  have hu0 : 0 < u := by linarith
  have hv0 : 0 < v := by linarith
  have huv0 : 0 < u + v := by linarith
  have hbeta := Complex.betaIntegral_eq_Gamma_mul_div (u : ℂ) (v : ℂ)
    (by simp [hu0]) (by simp [hv0])
  have hre : (Complex.betaIntegral (u : ℂ) (v : ℂ)).re =
      Real.Gamma u * Real.Gamma v / Real.Gamma (u + v) := by
    rw [hbeta, ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
      Complex.Gamma_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]
  have hle : (Complex.betaIntegral (u : ℂ) (v : ℂ)).re ≤ 1 := by
    rw [Complex.betaIntegral]
    have hint := Complex.betaIntegral_convergent (u := (u : ℂ)) (v := (v : ℂ))
      (by simp [hu0]) (by simp [hv0])
    have hre_int :
        (∫ x in (0 : ℝ)..1, (x : ℂ) ^ ((u : ℂ) - 1) * (1 - (x : ℂ)) ^ ((v : ℂ) - 1)).re =
          ∫ x in (0 : ℝ)..1,
            ((x : ℂ) ^ ((u : ℂ) - 1) * (1 - (x : ℂ)) ^ ((v : ℂ) - 1)).re := by
      simpa using (Complex.reCLM.intervalIntegral_comp_comm hint).symm
    rw [hre_int, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    calc ∫ x in Ioo (0 : ℝ) 1,
            ((x : ℂ) ^ ((u : ℂ) - 1) * (1 - (x : ℂ)) ^ ((v : ℂ) - 1)).re
        ≤ ∫ x in Ioo (0 : ℝ) 1, (1 : ℝ) := by
          refine setIntegral_mono_on ?_ (integrableOn_const (hs := measure_Ioo_lt_top.ne))
            measurableSet_Ioo fun x hx ↦ ?_
          · have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hint
            exact Complex.reCLM.integrable_comp hi
          · have hx0 : 0 < x := hx.1
            have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
            have h1 : (x : ℂ) ^ ((u : ℂ) - 1) = ((x ^ (u - 1) : ℝ) : ℂ) := by
              rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_cpow hx0.le]
            have h2 : (1 - (x : ℂ)) ^ ((v : ℂ) - 1) = (((1 - x) ^ (v - 1) : ℝ) : ℂ) := by
              rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
                Complex.ofReal_cpow hx1.le]
            rw [h1, h2, ← Complex.ofReal_mul, Complex.ofReal_re]
            have hp1 : x ^ (u - 1) ≤ 1 := Real.rpow_le_one hx0.le hx.2.le (by linarith)
            have hp2 : (1 - x) ^ (v - 1) ≤ 1 := Real.rpow_le_one hx1.le (by linarith) (by linarith)
            calc x ^ (u - 1) * (1 - x) ^ (v - 1) ≤ 1 * 1 :=
                  mul_le_mul hp1 hp2 (Real.rpow_nonneg hx1.le _) zero_le_one
              _ = 1 := one_mul 1
      _ = 1 := by simp
  rw [hre, div_le_one (Real.Gamma_pos_of_pos huv0)] at hle
  exact hle

/-- One-dimensional Mittag-Leffler norm summability for real parameters $\alpha > 0$, $\beta, x$. -/
theorem summable_abs_pow_div_gamma {α : ℝ} (hα : 0 < α) (β x : ℝ) :
    Summable fun n : ℕ ↦ |x ^ n / Real.Gamma (α * (n : ℝ) + β)| := by
  have h := Real.summable_norm_prabhakar_term hα β 1 x
  refine h.congr fun n ↦ ?_
  have hp : (ascPochhammer ℝ n).eval (1 : ℝ) = (n.factorial : ℝ) := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      ring
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [hp, Real.norm_eq_abs, show (n.factorial : ℝ) / ((n.factorial : ℝ) * Real.Gamma (α * ↑n + β)) *
      x ^ n = x ^ n / Real.Gamma (α * ↑n + β) by field_simp [hfac]]

/-- Global absolute summability of the bivariate Mittag-Leffler series on $\mathbb{N} \times
\mathbb{N}$ for all $\alpha, \beta > 0$ and $\gamma, x, y \in \mathbb{R}$. -/
theorem summable_norm_bivariateMittagLeffler_term {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (γ x y : ℝ) :
    Summable fun p : ℕ × ℕ ↦
      ‖x ^ p.1 * y ^ p.2 / Real.Gamma (α * (p.1 : ℝ) + β * (p.2 : ℝ) + γ)‖ := by
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((1 - γ / 2) / α)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((1 - γ / 2) / β)
  let f : ℕ × ℕ → ℝ := fun p ↦
    |x ^ p.1 * y ^ p.2 / Real.Gamma (α * (p.1 : ℝ) + β * (p.2 : ℝ) + γ)|
  have hf_eq : (fun p : ℕ × ℕ ↦
      ‖x ^ p.1 * y ^ p.2 / Real.Gamma (α * (p.1 : ℝ) + β * (p.2 : ℝ) + γ)‖) = f := by
    ext p; exact Real.norm_eq_abs _
  rw [hf_eq]
  let g_main : ℕ × ℕ → ℝ := fun p ↦
    |x ^ p.1 / Real.Gamma (α * (p.1 : ℝ) + γ / 2)| *
      |y ^ p.2 / Real.Gamma (β * (p.2 : ℝ) + γ / 2)|
  let g_row : ℕ × ℕ → ℝ := fun p ↦
    if p.1 < N₁ then f p else 0
  let g_col : ℕ × ℕ → ℝ := fun p ↦
    if p.2 < N₂ then f p else 0
  have hmain : Summable g_main :=
    (summable_abs_pow_div_gamma hα (γ / 2) x).mul_of_nonneg
      (summable_abs_pow_div_gamma hβ (γ / 2) y)
      (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _)
  have hrow : Summable g_row := by
    rw [summable_prod_of_nonneg (fun p ↦ by dsimp only [g_row]; split_ifs <;> positivity)]
    refine ⟨fun m ↦ ?_, ?_⟩
    · by_cases hm : m < N₁
      · simp only [g_row, hm, ↓reduceIte, f]
        have h1 := (summable_abs_pow_div_gamma hβ (α * (m : ℝ) + γ) y).mul_left |x ^ m|
        refine h1.congr fun n ↦ ?_
        rw [abs_div, abs_div, abs_mul, mul_div_assoc,
          show β * (n : ℝ) + (α * (m : ℝ) + γ) = α * (m : ℝ) + β * (n : ℝ) + γ by ring]
      · simp [g_row, hm]
    · refine summable_of_ne_finset_zero (s := Finset.range N₁) fun m hm ↦ ?_
      have hge : ¬ m < N₁ := by simpa [Finset.mem_range] using hm
      simp [g_row, hge]
  have hcol : Summable g_col := by
    rw [← (Equiv.prodComm ℕ ℕ).summable_iff]
    rw [summable_prod_of_nonneg (fun p ↦ by
      dsimp only [Function.comp_apply, Equiv.prodComm_apply, Prod.swap, g_col]
      split_ifs <;> positivity)]
    refine ⟨fun n ↦ ?_, ?_⟩
    · by_cases hn : n < N₂
      · simp only [Function.comp_apply, Equiv.prodComm_apply, Prod.swap, g_col, hn, ↓reduceIte, f]
        have h1 := (summable_abs_pow_div_gamma hα (β * (n : ℝ) + γ) x).mul_left |y ^ n|
        refine h1.congr fun m ↦ ?_
        rw [abs_div, abs_div, abs_mul,
          show α * (m : ℝ) + (β * (n : ℝ) + γ) = α * (m : ℝ) + β * (n : ℝ) + γ by ring]
        ring
      · simp [g_col, hn]
    · refine summable_of_ne_finset_zero (s := Finset.range N₂) fun n hn ↦ ?_
      have hge : ¬ n < N₂ := by simpa [Finset.mem_range] using hn
      simp [g_col, hge]
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun p ↦ ?_)
    ((hmain.add hrow).add hcol)
  by_cases h1 : p.1 < N₁
  · have hle : f p ≤ g_row p := by simp [g_row, h1]
    have hm0 : 0 ≤ g_main p := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    have hc0 : 0 ≤ g_col p := by dsimp only [g_col]; split_ifs <;> positivity
    linarith
  · by_cases h2 : p.2 < N₂
    · have hle : f p ≤ g_col p := by simp [g_col, h2]
      have hm0 : 0 ≤ g_main p := mul_nonneg (abs_nonneg _) (abs_nonneg _)
      have hr0 : 0 ≤ g_row p := by simp [g_row, h1]
      linarith
    · have hp1 : 1 ≤ α * (p.1 : ℝ) + γ / 2 := by
        have hN : (N₁ : ℝ) ≤ (p.1 : ℝ) := Nat.cast_le.mpr (le_of_not_gt h1)
        have hlt : 1 - γ / 2 < α * (N₁ : ℝ) := (div_lt_iff₀ hα).mp hN₁ |> fun h ↦ by linarith
        nlinarith
      have hp2 : 1 ≤ β * (p.2 : ℝ) + γ / 2 := by
        have hN : (N₂ : ℝ) ≤ (p.2 : ℝ) := Nat.cast_le.mpr (le_of_not_gt h2)
        have hlt : 1 - γ / 2 < β * (N₂ : ℝ) := (div_lt_iff₀ hβ).mp hN₂ |> fun h ↦ by linarith
        nlinarith
      have hgam := gamma_mul_gamma_le_gamma_add hp1 hp2
      have hadd : α * (p.1 : ℝ) + γ / 2 + (β * (p.2 : ℝ) + γ / 2) =
          α * (p.1 : ℝ) + β * (p.2 : ℝ) + γ := by ring
      rw [hadd] at hgam
      have hg1 : 0 < Real.Gamma (α * (p.1 : ℝ) + γ / 2) := Real.Gamma_pos_of_pos (by linarith)
      have hg2 : 0 < Real.Gamma (β * (p.2 : ℝ) + γ / 2) := Real.Gamma_pos_of_pos (by linarith)
      have hg12 : 0 < Real.Gamma (α * (p.1 : ℝ) + β * (p.2 : ℝ) + γ) :=
        Real.Gamma_pos_of_pos (by linarith)
      have hfm : f p ≤ g_main p := by
        dsimp only [f, g_main]
        rw [abs_div, abs_mul, abs_div, abs_div, abs_of_pos hg1, abs_of_pos hg2, abs_of_pos hg12,
          div_mul_div_comm]
        exact div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          (mul_pos hg1 hg2) hgam
      have hr0 : 0 ≤ g_row p := by simp [g_row, h1]
      have hc0 : 0 ≤ g_col p := by simp [g_col, h2]
      linarith

/-- Iterated-sum expansion of `bivariateMittagLeffler` summing first over $m$ then over $n$. -/
theorem bivariateMittagLeffler_eq_tsum_tsum {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (γ x y : ℝ) :
    bivariateMittagLeffler α β γ x y =
      ∑' n : ℕ, ∑' m : ℕ, x ^ m * y ^ n / Real.Gamma (α * (m : ℝ) + β * (n : ℝ) + γ) := by
  have hs := (summable_norm_bivariateMittagLeffler_term hα hβ γ x y).of_norm
  have hswap : Summable fun p : ℕ × ℕ ↦
      x ^ p.2 * y ^ p.1 / Real.Gamma (α * (p.2 : ℝ) + β * (p.1 : ℝ) + γ) :=
    (hs.comp_injective (Equiv.prodComm ℕ ℕ).injective).congr fun _ ↦ rfl
  rw [bivariateMittagLeffler_def,
    ← (Equiv.prodComm ℕ ℕ).tsum_eq (fun p : ℕ × ℕ ↦
      x ^ p.1 * y ^ p.2 / Real.Gamma (α * (p.1 : ℝ) + β * (p.2 : ℝ) + γ))]
  have heq :
      (∑' p : ℕ × ℕ, x ^ (Equiv.prodComm ℕ ℕ p).1 * y ^ (Equiv.prodComm ℕ ℕ p).2 /
        Real.Gamma (α * ((Equiv.prodComm ℕ ℕ p).1 : ℝ) +
          β * ((Equiv.prodComm ℕ ℕ p).2 : ℝ) + γ)) =
      ∑' p : ℕ × ℕ, x ^ p.2 * y ^ p.1 / Real.Gamma (α * (p.2 : ℝ) + β * (p.1 : ℝ) + γ) :=
    tsum_congr fun _ ↦ rfl
  rw [heq, hswap.tsum_prod' (fun n ↦ hswap.comp_injective (fun _ _ h ↦ (Prod.mk.inj h).2))]

/-- Iterated-sum expansion of `bivariateMittagLeffler` summing first over $n$ then over $m$. -/
theorem bivariateMittagLeffler_eq_tsum_tsum_swap {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (γ x y : ℝ) :
    bivariateMittagLeffler α β γ x y =
      ∑' m : ℕ, ∑' n : ℕ, x ^ m * y ^ n / Real.Gamma (α * (m : ℝ) + β * (n : ℝ) + γ) := by
  have hs := (summable_norm_bivariateMittagLeffler_term hα hβ γ x y).of_norm
  rw [bivariateMittagLeffler_def,
    hs.tsum_prod' (fun m ↦ hs.comp_injective (fun _ _ h ↦ (Prod.mk.inj h).2))]

/-- Evaluation of `bivariateMittagLeffler` at $y = 0$: reduces to `Real.mittagLeffler α γ x`. -/
theorem bivariateMittagLeffler_zero_right {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (γ x : ℝ) :
    bivariateMittagLeffler α β γ x 0 = Real.mittagLeffler α γ x := by
  rw [bivariateMittagLeffler_eq_tsum_tsum hα hβ,
    tsum_eq_single 0 (fun n hn ↦ by simp [zero_pow hn])]
  simpa using (Real.hasSum_mittagLeffler hα γ x).tsum_eq

/-- Evaluation of `bivariateMittagLeffler` at $x = 0$: reduces to `Real.mittagLeffler β γ y`. -/
theorem bivariateMittagLeffler_zero_left {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (γ y : ℝ) :
    bivariateMittagLeffler α β γ 0 y = Real.mittagLeffler β γ y := by
  rw [bivariateMittagLeffler_eq_tsum_tsum_swap hα hβ,
    tsum_eq_single 0 (fun m hm ↦ by simp [zero_pow hm])]
  simpa using (Real.hasSum_mittagLeffler hβ γ y).tsum_eq

/-- Representation of $u^{\gamma - 1} E_{\alpha, \beta, \gamma}(a u^\alpha, b u^\beta)$ as a
series of Prabhakar kernels in $u > 0$. -/
theorem rpow_mul_bivariateMittagLeffler_eq_tsum_prabhakarKernel {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (γ a b : ℝ) {u : ℝ} (hu : 0 < u) :
    u ^ (γ - 1) * bivariateMittagLeffler α β γ (a * u ^ α) (b * u ^ β) =
      ∑' m : ℕ, a ^ m * Real.prabhakarKernel β (α * (m : ℝ) + γ) b 1 u := by
  rw [bivariateMittagLeffler_eq_tsum_tsum_swap hα hβ, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  rw [Real.prabhakarKernel_def, Real.prabhakar_one_gamma,
    ← (Real.hasSum_mittagLeffler hβ (α * (m : ℝ) + γ) (b * u ^ β)).tsum_eq,
    ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [mul_pow, mul_pow, ← Real.rpow_natCast (u ^ α) m, ← Real.rpow_mul hu.le,
    show α * (m : ℝ) + γ - 1 = (γ - 1) + α * (m : ℝ) by ring, Real.rpow_add hu,
    show β * (n : ℝ) + (α * (m : ℝ) + γ) = α * (m : ℝ) + β * (n : ℝ) + γ by ring]
  ring

end BivariateMittagLeffler

/-! ### $\psi$-Caputo Differentiation of One-Parameter Mittag-Leffler Functions -/

section HomogeneousMittagLeffler

/-- Shift-invariance of classical `psiCaputoDeriv α a id` under translation $u \mapsto u - a$. -/
private lemma psiCaputoDeriv_id_comp_sub {α a u : ℝ} {G : ℝ → ℝ} :
    psiCaputoDeriv α a id (fun w ↦ G (w - a)) u = psiCaputoDeriv α 0 id G (u - a) := by
  have hiter : ∀ k : ℕ, ∀ H : ℝ → ℝ,
      iteratedDeriv k (fun w ↦ H (w - a)) u = iteratedDeriv k H (u - a) := by
    intro k
    induction k with
    | zero => intro H; rfl
    | succ k ih =>
      intro H
      have hderiv : deriv (fun w ↦ H (w - a)) = fun w ↦ deriv H (w - a) := by
        ext w; simpa only [sub_eq_add_neg] using deriv_comp_add_const H (-a) w
      rw [iteratedDeriv_succ', hderiv, ih (deriv H), iteratedDeriv_succ']
  rw [psiCaputoDeriv_def, psiCaputoDeriv_def]
  split_ifs
  · rw [iteratedPsiDeriv_id, iteratedPsiDeriv_id]; exact hiter (Nat.ceil α) G
  · rw [psiCaputoDerivOrder_def, psiCaputoDerivOrder_def, psiRiemannLiouvilleIntegral_id,
      psiRiemannLiouvilleIntegral_id, iteratedPsiDeriv_id, iteratedPsiDeriv_id,
      riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def]
    have hcov := integral_image_eq_integral_abs_deriv_smul (s := Ioo a u) measurableSet_Ioo
      (f := fun w ↦ w - a) (f' := fun _ ↦ 1)
      (fun w _ ↦ ((hasDerivAt_id w).sub_const a).hasDerivWithinAt)
      (fun _ _ _ _ h ↦ sub_left_inj.mp h)
      (fun v ↦ ((u - a - v) ^ (((Nat.ceil α : ℝ) - α) - 1) /
        Real.Gamma ((Nat.ceil α : ℝ) - α)) • iteratedDeriv (Nat.ceil α) G v)
    have himg : (fun w ↦ w - a) '' Ioo a u = Ioo 0 (u - a) := by
      ext v; constructor
      · rintro ⟨w, hw, rfl⟩; exact ⟨sub_pos.mpr hw.1, sub_lt_sub_right hw.2 a⟩
      · intro hv; exact ⟨v + a, ⟨by linarith [hv.1], by linarith [hv.2]⟩, add_sub_cancel_right v a⟩
    rw [himg] at hcov
    rw [hcov]
    refine setIntegral_congr_fun measurableSet_Ioo fun w _ ↦ ?_
    have hiter_w : iteratedDeriv (Nat.ceil α) (fun x ↦ G (x - a)) w =
        iteratedDeriv (Nat.ceil α) G (w - a) := by
      clear hiter hcov himg
      induction (Nat.ceil α) generalizing G with
      | zero => rfl
      | succ k ih =>
        have hderiv : deriv (fun x ↦ G (x - a)) = fun x ↦ deriv G (x - a) := by
          ext x; simpa only [sub_eq_add_neg] using deriv_comp_add_const G (-a) x
        rw [iteratedDeriv_succ', hderiv, ih (G := deriv G), iteratedDeriv_succ']
    rw [abs_one, one_smul, hiter_w, show u - a - (w - a) = u - w by ring]

/-- Classical Caputo derivative of $u \mapsto E_\alpha(c u^\alpha)$ equals $c E_\alpha(c u^\alpha)$
for **every** real order $\alpha > 0$ and every $u > 0$. -/
theorem caputoDeriv_mittagLefflerOne_rpow {α : ℝ} (hα : 0 < α) (c : ℝ) {u : ℝ} (hu : 0 < u) :
    psiCaputoDeriv α 0 id (fun w ↦ Real.mittagLefflerOne α (c * w ^ α)) u =
      c * Real.mittagLefflerOne α (c * u ^ α) := by
  have heq_pk : EqOn (fun w ↦ Real.mittagLefflerOne α (c * w ^ α))
      (Real.prabhakarKernel α 1 c 1) (Ioi 0) := fun w _ ↦ by
    dsimp only
    rw [Real.prabhakarKernel_def, Real.prabhakar_one_gamma, sub_self, Real.rpow_zero, one_mul,
      Real.mittagLefflerOne_def]
  have hshift : ∀ m : ℕ, 1 ≤ m → ∀ w > (0 : ℝ),
      Real.prabhakarKernel α (1 - (m : ℝ)) c 1 w =
        c * Real.prabhakarKernel α (α + 1 - (m : ℝ)) c 1 w := fun m hm w hw ↦ by
    rw [Real.prabhakarKernel_def, Real.prabhakarKernel_def, Real.prabhakar_one_gamma,
      Real.prabhakar_one_gamma,
      ← (Real.hasSum_mittagLeffler hα (1 - (m : ℝ)) (c * w ^ α)).tsum_eq,
      ← (Real.hasSum_mittagLeffler hα (α + 1 - (m : ℝ)) (c * w ^ α)).tsum_eq]
    have hsum := (Real.hasSum_mittagLeffler hα (1 - (m : ℝ)) (c * w ^ α)).summable
    rw [hsum.tsum_eq_zero_add]
    have hgam0 : Real.Gamma (1 - (m : ℝ)) = 0 := by
      have hm1 : 1 - (m : ℝ) = -(((m - 1 : ℕ) : ℝ)) := by
        have : (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (Nat.sub_add_cancel hm).symm
        linarith
      rw [hm1]
      exact Real.Gamma_neg_nat_eq_zero (m - 1)
    simp only [Nat.cast_zero, mul_zero, zero_add, pow_zero, hgam0, div_zero, zero_add]
    rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    rw [pow_succ', mul_pow, show α * ((j + 1 : ℕ) : ℝ) + (1 - (m : ℝ)) =
      α * (j : ℝ) + (α + 1 - (m : ℝ)) by push_cast; ring,
      show α + 1 - (m : ℝ) - 1 = (1 - (m : ℝ) - 1) + α by ring, Real.rpow_add hw]
    ring
  have hm_ge : 1 ≤ Nat.ceil α := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hα).ne'
  have hiter_u : ∀ w > (0 : ℝ),
      iteratedDeriv (Nat.ceil α) (fun x ↦ Real.mittagLefflerOne α (c * x ^ α)) w =
        c * Real.prabhakarKernel α (α + 1 - (Nat.ceil α : ℝ)) c 1 w := fun w hw ↦ by
    have hev : (fun x ↦ Real.mittagLefflerOne α (c * x ^ α)) =ᶠ[𝓝 w]
        Real.prabhakarKernel α 1 c 1 :=
      heq_pk.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hw)
    rw [hev.iteratedDeriv_eq, Real.iteratedDeriv_prabhakarKernel_of_pos hα 1 c 1 (Nat.ceil α) hw,
      hshift (Nat.ceil α) hm_ge w hw]
  rw [psiCaputoDeriv_def]
  split_ifs with hnat
  · rw [iteratedPsiDeriv_id, hiter_u u hu, show α + 1 - (Nat.ceil α : ℝ) = 1 by linarith [hnat],
      Real.prabhakarKernel_def, Real.prabhakar_one_gamma, sub_self, Real.rpow_zero,
      one_mul, Real.mittagLefflerOne_def]
  · rw [psiCaputoDerivOrder_def, psiRiemannLiouvilleIntegral_id, iteratedPsiDeriv_id]
    have hcongr : EqOn (iteratedDeriv (Nat.ceil α) (fun x ↦ Real.mittagLefflerOne α (c * x ^ α)))
        (c • Real.prabhakarKernel α (α + 1 - (Nat.ceil α : ℝ)) c 1) (Ioo 0 u) :=
      fun w hw ↦ hiter_u w hw.1
    rw [riemannLiouvilleIntegral_congr hcongr, riemannLiouvilleIntegral_const_smul]
    have hμ : 0 < (Nat.ceil α : ℝ) - α := sub_pos.mpr (lt_of_le_of_ne (Nat.le_ceil α) hnat)
    have hν : 0 < α + 1 - (Nat.ceil α : ℝ) := by
      have hlt : (Nat.ceil α : ℝ) - 1 < α := by
        have h1 := (Nat.ceil_lt_add_one hα.le)
        linarith
      linarith
    have hprab := MeasureTheory.prabhakarIntegral_prabhakarKernel_sub
      (ρ := α) (μ := (Nat.ceil α : ℝ) - α) (ν := α + 1 - (Nat.ceil α : ℝ))
      (ω := c) (γ := 0) (σ := 1) (a := 0) (x := u) hα hμ hν hu
    rw [prabhakarIntegral_zero_gamma, zero_add] at hprab
    simp only [sub_zero] at hprab
    rw [show ((Nat.ceil α : ℝ) - α) + (α + 1 - (Nat.ceil α : ℝ)) = 1 by ring] at hprab
    rw [smul_eq_mul, hprab, Real.prabhakarKernel_def, Real.prabhakar_one_gamma, sub_self,
      Real.rpow_zero, one_mul, Real.mittagLefflerOne_def]

/-- **$\psi$-Caputo derivative of $E_\alpha(c (\psi(t) - \psi(a))^\alpha)$**: for **every**
$\alpha > 0$, `IsIncreasingC1On a b ψ`, $c \in \mathbb{R}$, and $t \in (a, b)$,
$$({}^C D_{a^+}^{\alpha, \psi} (E_\alpha(c (\psi(\cdot) - \psi(a))^\alpha)))(t) =
  c \, E_\alpha(c (\psi(t) - \psi(a))^\alpha).$$ -/
theorem psiCaputoDeriv_mittagLefflerOne_sub_rpow {α a b t : ℝ} {ψ : ℝ → ℝ}
    (hα : 0 < α) (c : ℝ) (hψ : IsIncreasingC1On a b ψ) (ht : t ∈ Ioo a b) :
    psiCaputoDeriv α a ψ (fun τ ↦ Real.mittagLefflerOne α (c * (ψ τ - ψ a) ^ α)) t =
      c * Real.mittagLefflerOne α (c * (ψ t - ψ a) ^ α) := by
  let G : ℝ → ℝ := fun u ↦ Real.mittagLefflerOne α (c * u ^ α)
  let H : ℝ → ℝ := fun w ↦ G (w - ψ a)
  have hG_smooth : ContDiffOn ℝ (⊤ : ℕ∞) G (Ioi 0) :=
    (Real.contDiffOn_prabhakarKernel_Ioi hα 1 c 1).congr fun _ _ ↦ by
      dsimp only [G]
      rw [Real.prabhakarKernel_def, Real.prabhakar_one_gamma, sub_self, Real.rpow_zero, one_mul,
        Real.mittagLefflerOne_def]
  have hH_smooth : ContDiffOn ℝ (Nat.ceil α) H (Ioo (ψ a) (ψ b)) := by
    have hsub : ContDiffOn ℝ (Nat.ceil α) (fun w : ℝ ↦ w - ψ a) (Ioo (ψ a) (ψ b)) :=
      contDiffOn_id.sub contDiffOn_const
    exact (hG_smooth.of_le (by exact_mod_cast le_top)).comp hsub fun _ hw ↦ sub_pos.mpr hw.1
  have hconj := psiCaputoDeriv_comp_eq_caputoDeriv (H := H) hψ hH_smooth ht
  have hψa_lt : ψ a < ψ t :=
    hψ.strictMonoOn ⟨le_rfl, (ht.1.trans ht.2).le⟩ (Ioo_subset_Icc_self ht) ht.1
  change psiCaputoDeriv α a ψ (H ∘ ψ) t = c * G (ψ t - ψ a)
  rw [hconj, psiCaputoDeriv_id_comp_sub]
  exact caputoDeriv_mittagLefflerOne_rpow hα c (sub_pos.mpr hψa_lt)

end HomogeneousMittagLeffler

/-! ### Forced Bivariate Mittag-Leffler Kernel and Its $\psi$-Caputo Derivative -/

section ForcedMittagLeffler

/-- The forced bivariate Mittag-Leffler kernel
$$G_{\alpha, \beta}(k_1, k_2; u) =
  u^\beta E_{\alpha, \beta, \beta + 1}(-k_1 u^\alpha, -k_2 u^\beta)$$
for $u \ge 0$ (and $0$ for $u \le 0$). -/
noncomputable def forcedMittagLefflerKernel (α β k₁ k₂ u : ℝ) : ℝ :=
  if 0 < u then
    u ^ β * bivariateMittagLeffler α β (β + 1) (-k₁ * u ^ α) (-k₂ * u ^ β)
  else 0

lemma forcedMittagLefflerKernel_def (α β k₁ k₂ u : ℝ) :
    forcedMittagLefflerKernel α β k₁ k₂ u =
      if 0 < u then
        u ^ β * bivariateMittagLeffler α β (β + 1) (-k₁ * u ^ α) (-k₂ * u ^ β)
      else 0 := by
  rw [forcedMittagLefflerKernel]

@[simp, grind =] theorem forcedMittagLefflerKernel_zero (α β k₁ k₂ : ℝ) :
    forcedMittagLefflerKernel α β k₁ k₂ 0 = 0 := by
  simp [forcedMittagLefflerKernel_def]

theorem forcedMittagLefflerKernel_of_pos {α β k₁ k₂ u : ℝ} (hu : 0 < u) :
    forcedMittagLefflerKernel α β k₁ k₂ u =
      u ^ β * bivariateMittagLeffler α β (β + 1) (-k₁ * u ^ α) (-k₂ * u ^ β) := by
  simp [forcedMittagLefflerKernel_def, hu]

/-- Series expansion of `forcedMittagLefflerKernel` in Prabhakar kernels on $(0, \infty)$. -/
theorem forcedMittagLefflerKernel_eq_tsum_prabhakarKernel {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (k₁ k₂ : ℝ) {u : ℝ} (hu : 0 < u) :
    forcedMittagLefflerKernel α β k₁ k₂ u =
      ∑' m : ℕ, (-k₁) ^ m * Real.prabhakarKernel β (α * (m : ℝ) + (β + 1)) (-k₂) 1 u := by
  rw [forcedMittagLefflerKernel_of_pos hu]
  simpa only [add_sub_cancel_right] using
    rpow_mul_bivariateMittagLeffler_eq_tsum_prabhakarKernel hα hβ (β + 1) (-k₁) (-k₂) hu

/-- Pointwise bound on `|Real.prabhakarKernel β μ ω 1 u|` by the positive-parameter kernel. -/
private lemma abs_prabhakarKernel_le {β : ℝ} (hβ : 0 < β) (μ ω : ℝ) {u : ℝ} (hu : 0 < u) :
    |Real.prabhakarKernel β μ ω 1 u| ≤
      u ^ (μ - 1) * ∑' n : ℕ, |ω * u ^ β| ^ n / |Real.Gamma (β * (n : ℝ) + μ)| := by
  rw [Real.prabhakarKernel_def, Real.prabhakar_one_gamma, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos hu _),
    ← (Real.hasSum_mittagLeffler hβ μ (ω * u ^ β)).tsum_eq]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos hu _).le
  have hsum : Summable fun n : ℕ ↦ ‖(ω * u ^ β) ^ n / Real.Gamma (β * (n : ℝ) + μ)‖ := by
    simpa only [Real.norm_eq_abs] using summable_abs_pow_div_gamma hβ μ (ω * u ^ β)
  calc |∑' n : ℕ, (ω * u ^ β) ^ n / Real.Gamma (β * (n : ℝ) + μ)|
      = ‖∑' n : ℕ, (ω * u ^ β) ^ n / Real.Gamma (β * (n : ℝ) + μ)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' n : ℕ, ‖(ω * u ^ β) ^ n / Real.Gamma (β * (n : ℝ) + μ)‖ := norm_tsum_le_tsum_norm hsum
    _ = ∑' n : ℕ, |ω * u ^ β| ^ n / |Real.Gamma (β * (n : ℝ) + μ)| := by
        refine tsum_congr fun n ↦ by rw [Real.norm_eq_abs, abs_div, abs_pow]

/-- Uniform Weierstrass M-test majorant for the $m$-indexed Prabhakar kernel series on a compact
subinterval $[u_1, u_2] \subset (0, \infty)$. -/
private lemma exists_summable_bound_prabhakarKernel_series {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (μ k₁ k₂ : ℝ) {u₁ u₂ : ℝ} (hu₁ : 0 < u₁) (hu₁₂ : u₁ ≤ u₂) :
    ∃ M : ℕ → ℝ, Summable M ∧ ∀ m : ℕ, ∀ u ∈ Ioo u₁ u₂,
      ‖(-k₁) ^ m * Real.prabhakarKernel β (α * (m : ℝ) + μ) (-k₂) 1 u‖ ≤ M m := by
  have hu₂ : 0 < u₂ := hu₁.trans_le hu₁₂
  let C := max (u₁ ^ (μ - 1)) (u₂ ^ (μ - 1))
  let M : ℕ → ℝ := fun m ↦
    C * ∑' n : ℕ, |k₁ * u₂ ^ α| ^ m * |k₂ * u₂ ^ β| ^ n /
      |Real.Gamma (α * (m : ℝ) + β * (n : ℝ) + μ)|
  have h2d := summable_norm_bivariateMittagLeffler_term hα hβ μ (|k₁ * u₂ ^ α|) (|k₂ * u₂ ^ β|)
  have hM_sum : Summable M := by
    have h2d' : Summable fun p : ℕ × ℕ ↦
        |k₁ * u₂ ^ α| ^ p.1 * |k₂ * u₂ ^ β| ^ p.2 /
          |Real.Gamma (α * (p.1 : ℝ) + β * (p.2 : ℝ) + μ)| := by
      refine h2d.congr fun p ↦ ?_
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_pow, abs_abs, abs_abs]
    exact ((summable_prod_of_nonneg fun _ ↦ by positivity).mp h2d').2.mul_left C
  refine ⟨M, hM_sum, fun m u hu ↦ ?_⟩
  have hu0 : 0 < u := hu₁.trans hu.1
  have hC_ge : u ^ (μ - 1) ≤ C := by
    by_cases hμ : 0 ≤ μ - 1
    · exact (Real.rpow_le_rpow hu0.le hu.2.le hμ).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos hu₁ hu.1.le (le_of_not_ge hμ)).trans (le_max_left _ _)
  have hC_nn : 0 ≤ C := (Real.rpow_pos_of_pos hu₁ _).le.trans (le_max_left _ _)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg]
  have hpk := abs_prabhakarKernel_le hβ (α * (m : ℝ) + μ) (-k₂) hu0
  have hpow_split : u ^ (α * (m : ℝ) + μ - 1) = u ^ (μ - 1) * (u ^ α) ^ m := by
    rw [show α * (m : ℝ) + μ - 1 = (μ - 1) + α * (m : ℝ) by ring, Real.rpow_add hu0,
      Real.rpow_mul hu0.le, Real.rpow_natCast]
  rw [hpow_split] at hpk
  have h1 : |k₁| ^ m * |Real.prabhakarKernel β (α * (m : ℝ) + μ) (-k₂) 1 u| ≤
      |k₁| ^ m * (u ^ (μ - 1) * (u ^ α) ^ m *
        ∑' n : ℕ, |-k₂ * u ^ β| ^ n / |Real.Gamma (β * (n : ℝ) + (α * (m : ℝ) + μ))|) :=
    mul_le_mul_of_nonneg_left hpk (pow_nonneg (abs_nonneg _) _)
  have h2 : |k₁| ^ m * (u ^ (μ - 1) * (u ^ α) ^ m) ≤ C * |k₁ * u₂ ^ α| ^ m := by
    have huα : u ^ α ≤ u₂ ^ α := Real.rpow_le_rpow hu0.le hu.2.le hα.le
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu₂ _), mul_pow]
    have hpow : (u ^ α) ^ m ≤ (u₂ ^ α) ^ m :=
      pow_le_pow_left₀ (Real.rpow_nonneg hu0.le _) huα m
    calc |k₁| ^ m * (u ^ (μ - 1) * (u ^ α) ^ m)
        = u ^ (μ - 1) * (|k₁| ^ m * (u ^ α) ^ m) := by ring
      _ ≤ C * (|k₁| ^ m * (u₂ ^ α) ^ m) :=
          mul_le_mul hC_ge (mul_le_mul_of_nonneg_left hpow (pow_nonneg (abs_nonneg _) _))
            (by positivity) hC_nn
  have hsum_le :
      ∑' n : ℕ, |-k₂ * u ^ β| ^ n / |Real.Gamma (β * (n : ℝ) + (α * (m : ℝ) + μ))| ≤
        ∑' n : ℕ, |k₂ * u₂ ^ β| ^ n / |Real.Gamma (α * (m : ℝ) + β * (n : ℝ) + μ)| := by
    refine Summable.tsum_le_tsum (fun n ↦ ?_) ?_ ?_
    · rw [show β * (n : ℝ) + (α * (m : ℝ) + μ) = α * (m : ℝ) + β * (n : ℝ) + μ by ring]
      refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ n
      rw [abs_mul, abs_neg, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu0 _),
        abs_of_pos (Real.rpow_pos_of_pos hu₂ _)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu0.le hu.2.le hβ.le) (abs_nonneg _)
    · simpa only [abs_div, abs_pow] using
        summable_abs_pow_div_gamma hβ (α * (m : ℝ) + μ) (-k₂ * u ^ β)
    · have h := summable_abs_pow_div_gamma hβ (α * (m : ℝ) + μ) (|k₂ * u₂ ^ β|)
      refine h.congr fun n ↦ ?_
      rw [abs_div, abs_pow, abs_abs,
        show β * (n : ℝ) + (α * (m : ℝ) + μ) = α * (m : ℝ) + β * (n : ℝ) + μ by ring]
  have hsum_nn : 0 ≤ ∑' n : ℕ,
      |-k₂ * u ^ β| ^ n / |Real.Gamma (β * (n : ℝ) + (α * (m : ℝ) + μ))| :=
    tsum_nonneg fun _ ↦ by positivity
  calc |k₁| ^ m * |Real.prabhakarKernel β (α * (m : ℝ) + μ) (-k₂) 1 u|
      ≤ |k₁| ^ m * (u ^ (μ - 1) * (u ^ α) ^ m) *
          ∑' n : ℕ, |-k₂ * u ^ β| ^ n / |Real.Gamma (β * (n : ℝ) + (α * (m : ℝ) + μ))| := by
        linarith
    _ ≤ (C * |k₁ * u₂ ^ α| ^ m) *
          ∑' n : ℕ, |k₂ * u₂ ^ β| ^ n / |Real.Gamma (α * (m : ℝ) + β * (n : ℝ) + μ)| :=
        mul_le_mul h2 hsum_le hsum_nn (by positivity)
    _ = M m := by
        dsimp only [M]
        rw [mul_assoc, ← tsum_mul_left]
        congr 1
        refine tsum_congr fun n ↦ by ring

/-- Termwise differentiation of the $m$-indexed Prabhakar kernel series on $(0, \infty)$. -/
private lemma hasDerivAt_tsum_prabhakarKernel {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (μ k₁ k₂ : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt
      (fun w ↦ ∑' m : ℕ, (-k₁) ^ m * Real.prabhakarKernel β (α * (m : ℝ) + μ) (-k₂) 1 w)
      (∑' m : ℕ, (-k₁) ^ m * Real.prabhakarKernel β (α * (m : ℝ) + (μ - 1)) (-k₂) 1 u) u := by
  let u₁ := u / 2
  let u₂ := 2 * u
  have hu₁ : 0 < u₁ := by positivity
  have hu₁₂ : u₁ ≤ u₂ := by dsimp [u₁, u₂]; linarith
  have hu_mem : u ∈ Ioo u₁ u₂ := ⟨by dsimp [u₁]; linarith, by dsimp [u₂]; linarith⟩
  obtain ⟨M, hM_sum, hM_bd⟩ :=
    exists_summable_bound_prabhakarKernel_series hα hβ (μ - 1) k₁ k₂ (u₁ := u₁) (u₂ := u₂) hu₁ hu₁₂
  have hsum0 : Summable fun m : ℕ ↦
      (-k₁) ^ m * Real.prabhakarKernel β (α * (m : ℝ) + μ) (-k₂) 1 u := by
    obtain ⟨M₀, hM₀_sum, hM₀_bd⟩ :=
      exists_summable_bound_prabhakarKernel_series hα hβ μ k₁ k₂ (u₁ := u₁) (u₂ := u₂) hu₁ hu₁₂
    exact Summable.of_norm_bounded hM₀_sum fun m ↦ hM₀_bd m u hu_mem
  refine hasDerivAt_tsum_of_isPreconnected hM_sum isOpen_Ioo isPreconnected_Ioo
    (fun m w hw ↦ ?_) (fun m w hw ↦ hM_bd m w hw) hu_mem hsum0 hu_mem
  have hd := (Real.hasDerivAt_prabhakarKernel_of_pos hβ (α * (m : ℝ) + μ) (-k₂) 1
    (hu₁.trans hw.1)).const_mul ((-k₁) ^ m)
  rwa [show α * (m : ℝ) + μ - 1 = α * (m : ℝ) + (μ - 1) by ring] at hd

/-- Smoothness and exact $r$-th derivative of `forcedMittagLefflerKernel` on $(0, \infty)$. -/
private lemma contDiffOn_and_iteratedDeriv_tsum_prabhakarKernel {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (k₁ k₂ : ℝ) :
    ∀ r : ℕ, ∀ μ : ℝ,
      ContDiffOn ℝ r
        (fun w ↦ ∑' m : ℕ, (-k₁) ^ m * Real.prabhakarKernel β (α * (m : ℝ) + μ) (-k₂) 1 w)
        (Ioi 0) ∧
      ∀ u > (0 : ℝ),
        iteratedDeriv r
          (fun w ↦ ∑' m : ℕ, (-k₁) ^ m * Real.prabhakarKernel β (α * (m : ℝ) + μ) (-k₂) 1 w) u =
          ∑' m : ℕ, (-k₁) ^ m *
            Real.prabhakarKernel β (α * (m : ℝ) + (μ - (r : ℝ))) (-k₂) 1 u
  | 0, μ => by
      refine ⟨?_, fun u _ ↦ by simp⟩
      rw [Nat.cast_zero, contDiffOn_zero]
      intro u hu
      exact (hasDerivAt_tsum_prabhakarKernel hα hβ μ k₁ k₂
        (mem_Ioi.mp hu)).continuousAt.continuousWithinAt
  | r + 1, μ => by
      have hih := contDiffOn_and_iteratedDeriv_tsum_prabhakarKernel hα hβ k₁ k₂ r (μ - 1)
      have hderiv_eq : EqOn
          (deriv fun w ↦ ∑' m : ℕ,
            (-k₁) ^ m * Real.prabhakarKernel β (α * (m : ℝ) + μ) (-k₂) 1 w)
          (fun w ↦ ∑' m : ℕ,
            (-k₁) ^ m * Real.prabhakarKernel β (α * (m : ℝ) + (μ - 1)) (-k₂) 1 w)
          (Ioi 0) := fun w hw ↦
        (hasDerivAt_tsum_prabhakarKernel hα hβ μ k₁ k₂ (mem_Ioi.mp hw)).deriv
      have hdiff : DifferentiableOn ℝ
          (fun w ↦ ∑' m : ℕ, (-k₁) ^ m * Real.prabhakarKernel β (α * (m : ℝ) + μ) (-k₂) 1 w)
          (Ioi 0) := fun w hw ↦
        (hasDerivAt_tsum_prabhakarKernel hα hβ μ k₁ k₂
          (mem_Ioi.mp hw)).differentiableAt.differentiableWithinAt
      have hcd : ContDiffOn ℝ ((r + 1 : ℕ) : WithTop ℕ∞)
          (fun w ↦ ∑' m : ℕ, (-k₁) ^ m * Real.prabhakarKernel β (α * (m : ℝ) + μ) (-k₂) 1 w)
          (Ioi 0) := by
        rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
        exact ⟨hdiff, by simp, hih.1.congr hderiv_eq⟩
      refine ⟨hcd, fun u hu ↦ ?_⟩
      rw [iteratedDeriv_succ',
        (hderiv_eq.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hu)).iteratedDeriv_eq,
        hih.2 u hu]
      refine tsum_congr fun m ↦ ?_
      congr 2
      push_cast
      ring

/-- Continuity of `forcedMittagLefflerKernel` on $[0, \infty)$ for $\alpha, \beta > 0$. -/
theorem continuousOn_forcedMittagLefflerKernel {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (k₁ k₂ : ℝ) :
    ContinuousOn (forcedMittagLefflerKernel α β k₁ k₂) (Ici 0) := by
  intro u hu
  rcases eq_or_lt_of_le (mem_Ici.mp hu) with rfl | hu0
  · rw [ContinuousWithinAt, forcedMittagLefflerKernel_zero, Metric.tendsto_nhds]
    intro ε hε
    let S := ∑' p : ℕ × ℕ, |k₁| ^ p.1 * |k₂| ^ p.2 /
      |Real.Gamma (α * (p.1 : ℝ) + β * (p.2 : ℝ) + (β + 1))|
    have hS_sum : Summable fun p : ℕ × ℕ ↦
        |k₁| ^ p.1 * |k₂| ^ p.2 / |Real.Gamma (α * (p.1 : ℝ) + β * (p.2 : ℝ) + (β + 1))| := by
      simpa only [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_abs] using
        summable_norm_bivariateMittagLeffler_term hα hβ (β + 1) |k₁| |k₂|
    have hlim : Tendsto (fun w : ℝ ↦ w ^ β * (S + 1)) (𝓝[Ici 0] 0) (𝓝 0) := by
      have h1 : Tendsto (fun w : ℝ ↦ w ^ β) (𝓝[Ici 0] 0) (𝓝 ((0 : ℝ) ^ β)) :=
        (Real.continuous_rpow_const hβ.le).continuousWithinAt
      rw [Real.zero_rpow hβ.ne'] at h1
      simpa using h1.mul_const (S + 1)
    have hev1 : ∀ᶠ w : ℝ in 𝓝[Ici (0 : ℝ)] 0, w ^ β * (S + 1) < ε :=
      hlim.eventually (gt_mem_nhds hε)
    have hev2 : ∀ᶠ w : ℝ in 𝓝[Ici (0 : ℝ)] 0, w ≤ (1 : ℝ) :=
      nhdsWithin_le_nhds (Iic_mem_nhds zero_lt_one)
    filter_upwards [hev1, hev2, self_mem_nhdsWithin] with w hw1 hw2 hw0
    rw [Real.dist_eq, sub_zero]
    rcases eq_or_lt_of_le (mem_Ici.mp hw0) with rfl | hw_pos
    · simpa [forcedMittagLefflerKernel_zero] using hε
    · rw [forcedMittagLefflerKernel_of_pos hw_pos, abs_mul,
        abs_of_pos (Real.rpow_pos_of_pos hw_pos _)]
      have hml_le : |bivariateMittagLeffler α β (β + 1) (-k₁ * w ^ α) (-k₂ * w ^ β)| ≤ S := by
        rw [bivariateMittagLeffler_def]
        have hsum_w := summable_norm_bivariateMittagLeffler_term hα hβ (β + 1) (-k₁ * w ^ α)
          (-k₂ * w ^ β)
        calc |∑' p : ℕ × ℕ, (-k₁ * w ^ α) ^ p.1 * (-k₂ * w ^ β) ^ p.2 /
                Real.Gamma (α * (p.1 : ℝ) + β * (p.2 : ℝ) + (β + 1))|
            = ‖∑' p : ℕ × ℕ, (-k₁ * w ^ α) ^ p.1 * (-k₂ * w ^ β) ^ p.2 /
                Real.Gamma (α * (p.1 : ℝ) + β * (p.2 : ℝ) + (β + 1))‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∑' p : ℕ × ℕ, ‖(-k₁ * w ^ α) ^ p.1 * (-k₂ * w ^ β) ^ p.2 /
                Real.Gamma (α * (p.1 : ℝ) + β * (p.2 : ℝ) + (β + 1))‖ :=
              norm_tsum_le_tsum_norm hsum_w
          _ ≤ S := by
              refine Summable.tsum_le_tsum (fun p ↦ ?_) hsum_w hS_sum
              rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_pow, abs_mul, abs_neg,
                abs_mul, abs_neg, abs_of_pos (Real.rpow_pos_of_pos hw_pos _),
                abs_of_pos (Real.rpow_pos_of_pos hw_pos _)]
              refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
              have hwa : w ^ α ≤ 1 := Real.rpow_le_one hw_pos.le hw2 hα.le
              have hwb : w ^ β ≤ 1 := Real.rpow_le_one hw_pos.le hw2 hβ.le
              have hp1 : (|k₁| * w ^ α) ^ p.1 ≤ |k₁| ^ p.1 :=
                pow_le_pow_left₀ (by positivity) (by nlinarith [abs_nonneg k₁]) p.1
              have hp2 : (|k₂| * w ^ β) ^ p.2 ≤ |k₂| ^ p.2 :=
                pow_le_pow_left₀ (by positivity) (by nlinarith [abs_nonneg k₂]) p.2
              exact mul_le_mul hp1 hp2 (by positivity) (by positivity)
      have hlt : w ^ β * S < w ^ β * (S + 1) :=
        mul_lt_mul_of_pos_left (by linarith) (Real.rpow_pos_of_pos hw_pos _)
      calc w ^ β * |bivariateMittagLeffler α β (β + 1) (-k₁ * w ^ α) (-k₂ * w ^ β)|
          ≤ w ^ β * S := mul_le_mul_of_nonneg_left hml_le (Real.rpow_pos_of_pos hw_pos _).le
        _ < w ^ β * (S + 1) := hlt
        _ < ε := hw1
  · have hseries :=
      (contDiffOn_and_iteratedDeriv_tsum_prabhakarKernel hα hβ k₁ k₂ 0 (β + 1)).1.continuousOn
    have hcont : ContinuousWithinAt (forcedMittagLefflerKernel α β k₁ k₂) (Ioi 0) u :=
      (hseries u hu0).congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall fun w hw ↦
          forcedMittagLefflerKernel_eq_tsum_prabhakarKernel hα hβ k₁ k₂ (mem_Ioi.mp hw))
        (forcedMittagLefflerKernel_eq_tsum_prabhakarKernel hα hβ k₁ k₂ hu0)
    exact (hcont.continuousAt (isOpen_Ioi.mem_nhds hu0)).continuousWithinAt

/-- Smoothness and exact $r$-th derivative of `forcedMittagLefflerKernel` on $(0, \infty)$:
$$G_{\alpha, \beta}^{(r)}(k_1, k_2; u) =
  \sum_{m=0}^\infty (-k_1)^m u^{\alpha m + \beta - r}
    E_{\beta, \alpha m + \beta + 1 - r}(-k_2 u^\beta).$$ -/
theorem contDiffOn_and_iteratedDeriv_forcedMittagLefflerKernel {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (k₁ k₂ : ℝ) (r : ℕ) :
    ContDiffOn ℝ r (forcedMittagLefflerKernel α β k₁ k₂) (Ioi 0) ∧
      ∀ u > (0 : ℝ), iteratedDeriv r (forcedMittagLefflerKernel α β k₁ k₂) u =
        ∑' m : ℕ, (-k₁) ^ m *
          Real.prabhakarKernel β (α * (m : ℝ) + (β + 1 - (r : ℝ))) (-k₂) 1 u := by
  have hseries_eq : EqOn (forcedMittagLefflerKernel α β k₁ k₂)
      (fun w ↦ ∑' m : ℕ, (-k₁) ^ m * Real.prabhakarKernel β (α * (m : ℝ) + (β + 1)) (-k₂) 1 w)
      (Ioi 0) := fun w hw ↦ forcedMittagLefflerKernel_eq_tsum_prabhakarKernel hα hβ k₁ k₂ hw
  have htsum := contDiffOn_and_iteratedDeriv_tsum_prabhakarKernel hα hβ k₁ k₂ r (β + 1)
  refine ⟨htsum.1.congr hseries_eq, fun u hu ↦ ?_⟩
  rw [(hseries_eq.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hu)).iteratedDeriv_eq, htsum.2 u hu]

/-- Classical Caputo derivative of `forcedMittagLefflerKernel α β k₁ k₂` on $(0, \infty)$ for
**all** $\alpha, \beta > 0$:
$${}^C D_{0^+}^\beta G_{\alpha, \beta}(k_1, k_2; u) =
  E_\alpha(-k_1 u^\alpha) - k_2 G_{\alpha, \beta}(k_1, k_2; u).$$ -/
theorem caputoDeriv_forcedMittagLefflerKernel {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (k₁ k₂ : ℝ) {u : ℝ} (hu : 0 < u) :
    psiCaputoDeriv β 0 id (forcedMittagLefflerKernel α β k₁ k₂) u =
      Real.mittagLefflerOne α (-k₁ * u ^ α) - k₂ * forcedMittagLefflerKernel α β k₁ k₂ u := by
  set r := Nat.ceil β
  have hseries_eq : EqOn (forcedMittagLefflerKernel α β k₁ k₂)
      (fun w ↦ ∑' m : ℕ, (-k₁) ^ m * Real.prabhakarKernel β (α * (m : ℝ) + (β + 1)) (-k₂) 1 w)
      (Ioi 0) := fun w hw ↦ forcedMittagLefflerKernel_eq_tsum_prabhakarKernel hα hβ k₁ k₂ hw
  have hiter_w : ∀ w > (0 : ℝ),
      iteratedDeriv r (forcedMittagLefflerKernel α β k₁ k₂) w =
        ∑' m : ℕ, (-k₁) ^ m *
          Real.prabhakarKernel β (α * (m : ℝ) + (β + 1 - (r : ℝ))) (-k₂) 1 w := fun w hw ↦ by
    rw [(hseries_eq.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hw)).iteratedDeriv_eq,
      (contDiffOn_and_iteratedDeriv_tsum_prabhakarKernel hα hβ k₁ k₂ r (β + 1)).2 w hw]
  have hr_lt : (r : ℝ) < β + 1 := Nat.ceil_lt_add_one hβ.le
  have hterm_rec : ∀ m : ℕ,
      Real.prabhakarKernel β (α * (m : ℝ) + 1) (-k₂) 1 u =
        u ^ (α * (m : ℝ)) / Real.Gamma (α * (m : ℝ) + 1) -
          k₂ * Real.prabhakarKernel β (α * (m : ℝ) + (β + 1)) (-k₂) 1 u := fun m ↦ by
    rw [Real.prabhakarKernel_def, Real.prabhakarKernel_def, Real.prabhakar_one_gamma,
      Real.prabhakar_one_gamma, add_sub_cancel_right,
      show α * (m : ℝ) + (β + 1) - 1 = α * (m : ℝ) + β by ring, Real.rpow_add hu,
      show α * (m : ℝ) + (β + 1) = β + (α * (m : ℝ) + 1) by ring]
    have hml := Real.mul_mittagLeffler_add_left hβ (α * (m : ℝ) + 1) (-k₂ * u ^ β)
    have hmul : u ^ (α * (m : ℝ)) * ((-k₂ * u ^ β) *
        Real.mittagLeffler β (β + (α * (m : ℝ) + 1)) (-k₂ * u ^ β)) =
        u ^ (α * (m : ℝ)) * (Real.mittagLeffler β (α * (m : ℝ) + 1) (-k₂ * u ^ β) -
          (Real.Gamma (α * (m : ℝ) + 1))⁻¹) := congrArg (u ^ (α * (m : ℝ)) * ·) hml
    rw [div_eq_mul_inv]
    linarith
  have hsum_target :
      (∑' m : ℕ, (-k₁) ^ m * Real.prabhakarKernel β (α * (m : ℝ) + 1) (-k₂) 1 u) =
        Real.mittagLefflerOne α (-k₁ * u ^ α) - k₂ * forcedMittagLefflerKernel α β k₁ k₂ u := by
    have h1 : Summable fun m : ℕ ↦
        (-k₁) ^ m * (u ^ (α * (m : ℝ)) / Real.Gamma (α * (m : ℝ) + 1)) := by
      have h := (Real.hasSum_mittagLeffler hα 1 (-k₁ * u ^ α)).summable
      refine h.congr fun m ↦ ?_
      rw [mul_pow, ← Real.rpow_natCast (u ^ α) m, ← Real.rpow_mul hu.le]
      ring
    have h2 : Summable fun m : ℕ ↦
        (-k₁) ^ m * (k₂ * Real.prabhakarKernel β (α * (m : ℝ) + (β + 1)) (-k₂) 1 u) := by
      obtain ⟨M, hM_sum, hM_bd⟩ := exists_summable_bound_prabhakarKernel_series hα hβ (β + 1)
        k₁ k₂ (u₁ := u / 2) (u₂ := 2 * u) (by positivity) (by linarith)
      have hsub : Summable fun m : ℕ ↦
          (-k₁) ^ m * Real.prabhakarKernel β (α * (m : ℝ) + (β + 1)) (-k₂) 1 u :=
        Summable.of_norm_bounded hM_sum fun m ↦ hM_bd m u ⟨by linarith, by linarith⟩
      exact (hsub.mul_left k₂).congr fun m ↦ by ring
    calc (∑' m : ℕ, (-k₁) ^ m * Real.prabhakarKernel β (α * (m : ℝ) + 1) (-k₂) 1 u)
        = ∑' m : ℕ, ((-k₁) ^ m * (u ^ (α * (m : ℝ)) / Real.Gamma (α * (m : ℝ) + 1)) -
            (-k₁) ^ m * (k₂ * Real.prabhakarKernel β (α * (m : ℝ) + (β + 1)) (-k₂) 1 u)) :=
          tsum_congr fun m ↦ by rw [hterm_rec m, mul_sub]
      _ = (∑' m : ℕ, (-k₁) ^ m * (u ^ (α * (m : ℝ)) / Real.Gamma (α * (m : ℝ) + 1))) -
            (∑' m : ℕ, (-k₁) ^ m *
              (k₂ * Real.prabhakarKernel β (α * (m : ℝ) + (β + 1)) (-k₂) 1 u)) :=
          h1.tsum_sub h2
      _ = Real.mittagLefflerOne α (-k₁ * u ^ α) - k₂ * forcedMittagLefflerKernel α β k₁ k₂ u := by
          congr 1
          · rw [Real.mittagLefflerOne_def, ← (Real.hasSum_mittagLeffler hα 1 (-k₁ * u ^ α)).tsum_eq]
            refine tsum_congr fun m ↦ ?_
            rw [mul_pow, ← Real.rpow_natCast (u ^ α) m, ← Real.rpow_mul hu.le]
            ring
          · rw [forcedMittagLefflerKernel_eq_tsum_prabhakarKernel hα hβ k₁ k₂ hu, ← tsum_mul_left]
            refine tsum_congr fun m ↦ by ring
  rw [← hsum_target, psiCaputoDeriv_def]
  split_ifs with hnat
  · rw [iteratedPsiDeriv_id, hiter_w u hu]
    refine tsum_congr fun m ↦ ?_
    congr 2
    rw [hnat]
    ring
  · rw [psiCaputoDerivOrder_def, psiRiemannLiouvilleIntegral_id, iteratedPsiDeriv_id]
    have hμ : 0 < (r : ℝ) - β := sub_pos.mpr (lt_of_le_of_ne (Nat.le_ceil β) hnat)
    have hcongr : EqOn (iteratedDeriv r (forcedMittagLefflerKernel α β k₁ k₂))
        (fun w ↦ ∑' m : ℕ, (-k₁) ^ m *
          Real.prabhakarKernel β (α * (m : ℝ) + (β + 1 - (r : ℝ))) (-k₂) 1 w) (Ioo 0 u) :=
      fun w hw ↦ hiter_w w hw.1
    rw [riemannLiouvilleIntegral_congr hcongr, riemannLiouvilleIntegral_def]
    let μm : ℕ → ℝ := fun m ↦ α * (m : ℝ) + (β + 1 - (r : ℝ))
    have hμm_pos : ∀ m : ℕ, 0 < μm m := fun m ↦ by
      dsimp only [μm]; positivity
    let F : ℕ → ℝ → ℝ := fun m w ↦
      ((u - w) ^ ((r : ℝ) - β - 1) / Real.Gamma ((r : ℝ) - β)) *
        ((-k₁) ^ m * Real.prabhakarKernel β (μm m) (-k₂) 1 w)
    have hF_abs_le : ∀ m : ℕ, ∀ w ∈ Ioo 0 u,
        ‖F m w‖ ≤ ((u - w) ^ ((r : ℝ) - β - 1) / Real.Gamma ((r : ℝ) - β)) *
          (|k₁| ^ m * Real.prabhakarKernel β (μm m) |k₂| 1 w) := fun m w hw ↦ by
      have hGpos : 0 < Real.Gamma ((r : ℝ) - β) := Real.Gamma_pos_of_pos hμ
      have huw : 0 < u - w := sub_pos.mpr hw.2
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg,
        abs_of_pos (div_pos (Real.rpow_pos_of_pos huw _) hGpos)]
      refine mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
      have hle := abs_prabhakarKernel_le hβ (μm m) (-k₂) hw.1
      refine hle.trans (le_of_eq ?_)
      rw [Real.prabhakarKernel_def, Real.prabhakar_one_gamma,
        ← (Real.hasSum_mittagLeffler hβ (μm m) (|k₂| * w ^ β)).tsum_eq]
      congr 1
      refine tsum_congr fun n ↦ ?_
      have hgam_pos : 0 < Real.Gamma (β * (n : ℝ) + μm m) :=
        Real.Gamma_pos_of_pos (by linarith [hμm_pos m, mul_nonneg hβ.le (Nat.cast_nonneg n)])
      rw [abs_of_pos hgam_pos, abs_mul, abs_neg, abs_of_pos (Real.rpow_pos_of_pos hw.1 _)]
    have hpos_int : ∀ m : ℕ,
        IntegrableOn
          (fun w ↦ ((u - w) ^ ((r : ℝ) - β - 1) / Real.Gamma ((r : ℝ) - β)) *
            (|k₁| ^ m * Real.prabhakarKernel β (μm m) |k₂| 1 w)) (Ioo 0 u) := fun m ↦ by
      have hprab := MeasureTheory.prabhakarIntegral_prabhakarKernel_sub
        (ρ := β) (μ := (r : ℝ) - β) (ν := μm m) (ω := |k₂|) (γ := 0) (σ := 1) (a := 0) (x := u)
        hβ hμ (hμm_pos m) hu
      rw [prabhakarIntegral_zero_gamma, riemannLiouvilleIntegral_def] at hprab
      have hpos : 0 < Real.prabhakarKernel β ((r : ℝ) - β + μm m) |k₂| (0 + 1) u :=
        Real.prabhakarKernel_pos hβ (by linarith [hμm_pos m]) (abs_nonneg _) (by norm_num) hu
      simp only [sub_zero] at hprab
      rw [← hprab] at hpos
      have hint0 : IntegrableOn
          (fun w ↦ ((u - w) ^ ((r : ℝ) - β - 1) / Real.Gamma ((r : ℝ) - β)) *
            Real.prabhakarKernel β (μm m) |k₂| 1 w) (Ioo 0 u) := by
        by_contra hnot
        exact hpos.ne' (integral_undef hnot)
      exact IntegrableOn.congr_fun (hint0.const_mul (|k₁| ^ m)) (fun w _ ↦ by ring)
        measurableSet_Ioo
    have hF_int : ∀ m : ℕ, Integrable (F m) (volume.restrict (Ioo 0 u)) := fun m ↦ by
      refine (hpos_int m).mono' ?_ ((ae_restrict_iff' measurableSet_Ioo).mpr
        (Eventually.of_forall (hF_abs_le m)))
      have hcont : ContinuousOn (F m) (Ioo 0 u) := by
        refine ContinuousOn.mul
          (ContinuousOn.div_const
            ((continuousOn_const.sub continuousOn_id).rpow_const fun w (hw : w ∈ Ioo 0 u) ↦
              Or.inl (sub_pos.mpr hw.2).ne') _)
          (continuousOn_const.mul
            ((Real.continuousOn_prabhakarKernel_Ioi hβ (μm m) (-k₂) 1).mono Ioo_subset_Ioi_self))
      exact hcont.aestronglyMeasurable measurableSet_Ioo
    have hF_norm_int_le : ∀ m : ℕ,
        ∫ w in Ioo 0 u, ‖F m w‖ ≤
          |k₁| ^ m * Real.prabhakarKernel β (α * (m : ℝ) + 1) |k₂| 1 u := fun m ↦ by
      have hprab := MeasureTheory.prabhakarIntegral_prabhakarKernel_sub
        (ρ := β) (μ := (r : ℝ) - β) (ν := μm m) (ω := |k₂|) (γ := 0) (σ := 1) (a := 0) (x := u)
        hβ hμ (hμm_pos m) hu
      rw [prabhakarIntegral_zero_gamma, zero_add, riemannLiouvilleIntegral_def] at hprab
      simp only [sub_zero, smul_eq_mul] at hprab
      have hsum_exp : (r : ℝ) - β + μm m = α * (m : ℝ) + 1 := by dsimp only [μm]; ring
      rw [hsum_exp] at hprab
      calc ∫ w in Ioo 0 u, ‖F m w‖
          ≤ ∫ w in Ioo 0 u, ((u - w) ^ ((r : ℝ) - β - 1) / Real.Gamma ((r : ℝ) - β)) *
              (|k₁| ^ m * Real.prabhakarKernel β (μm m) |k₂| 1 w) :=
            setIntegral_mono_on (hF_int m).norm (hpos_int m) measurableSet_Ioo (hF_abs_le m)
        _ = |k₁| ^ m * ∫ w in Ioo 0 u, ((u - w) ^ ((r : ℝ) - β - 1) / Real.Gamma ((r : ℝ) - β)) *
              Real.prabhakarKernel β (μm m) |k₂| 1 w := by
            rw [← integral_const_mul]
            exact setIntegral_congr_fun measurableSet_Ioo fun w _ ↦ by ring
        _ = |k₁| ^ m * Real.prabhakarKernel β (α * (m : ℝ) + 1) |k₂| 1 u := by rw [hprab]
    have hsum_norm : Summable fun m : ℕ ↦ ∫ w in Ioo 0 u, ‖F m w‖ := by
      obtain ⟨M, hM_sum, hM_bd⟩ := exists_summable_bound_prabhakarKernel_series hα hβ 1
        (-|k₁|) (-|k₂|) (u₁ := u / 2) (u₂ := 2 * u) (by positivity) (by linarith)
      refine Summable.of_nonneg_of_le (fun m ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (fun m ↦ (hF_norm_int_le m).trans ?_) hM_sum
      have hbd := hM_bd m u ⟨by linarith, by linarith⟩
      rw [neg_neg, neg_neg, Real.norm_eq_abs, abs_mul, abs_pow, abs_abs,
        abs_of_pos (Real.prabhakarKernel_pos hβ (by positivity) (abs_nonneg _) zero_le_one hu)]
        at hbd
      exact hbd
    have htsum := hasSum_integral_of_summable_integral_norm hF_int hsum_norm
    have hF_eval : ∀ m : ℕ, ∫ w in Ioo 0 u, F m w =
        (-k₁) ^ m * Real.prabhakarKernel β (α * (m : ℝ) + 1) (-k₂) 1 u := fun m ↦ by
      have hprab := MeasureTheory.prabhakarIntegral_prabhakarKernel_sub
        (ρ := β) (μ := (r : ℝ) - β) (ν := μm m) (ω := -k₂) (γ := 0) (σ := 1) (a := 0) (x := u)
        hβ hμ (hμm_pos m) hu
      rw [prabhakarIntegral_zero_gamma, zero_add, riemannLiouvilleIntegral_def] at hprab
      simp only [sub_zero, smul_eq_mul] at hprab
      have hsum_exp : (r : ℝ) - β + μm m = α * (m : ℝ) + 1 := by dsimp only [μm]; ring
      rw [hsum_exp] at hprab
      calc ∫ w in Ioo 0 u, F m w
          = (-k₁) ^ m * ∫ w in Ioo 0 u, ((u - w) ^ ((r : ℝ) - β - 1) / Real.Gamma ((r : ℝ) - β)) *
              Real.prabhakarKernel β (μm m) (-k₂) 1 w := by
            rw [← integral_const_mul]
            exact setIntegral_congr_fun measurableSet_Ioo fun w _ ↦ by dsimp only [F]; ring
        _ = (-k₁) ^ m * Real.prabhakarKernel β (α * (m : ℝ) + 1) (-k₂) 1 u := by rw [hprab]
    have hint_eq :
        ∫ w in Ioo 0 u, ((u - w) ^ ((r : ℝ) - β - 1) / Real.Gamma ((r : ℝ) - β)) •
          ∑' m : ℕ, (-k₁) ^ m * Real.prabhakarKernel β (μm m) (-k₂) 1 w =
        ∫ w in Ioo 0 u, ∑' m : ℕ, F m w := by
      refine setIntegral_congr_fun measurableSet_Ioo fun w _ ↦ ?_
      rw [smul_eq_mul, ← tsum_mul_left]
    rw [hint_eq, ← htsum.tsum_eq]
    exact tsum_congr hF_eval

/-- **$\psi$-Caputo derivative of the forced bivariate Mittag-Leffler kernel**: for **all**
$\alpha, \beta > 0$, `IsIncreasingC1On a b ψ`, and $t \in (a, b)$,
$$({}^C D_{a^+}^{\beta, \psi} (G_{\alpha, \beta}(k_1, k_2; \psi(\cdot) - \psi(a))))(t) =
  E_\alpha(-k_1 (\psi(t) - \psi(a))^\alpha) -
  k_2 G_{\alpha, \beta}(k_1, k_2; \psi(t) - \psi(a)).$$ -/
theorem psiCaputoDeriv_forcedMittagLefflerKernel_sub {α β a b t : ℝ} {ψ : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (k₁ k₂ : ℝ) (hψ : IsIncreasingC1On a b ψ) (ht : t ∈ Ioo a b) :
    psiCaputoDeriv β a ψ (fun τ ↦ forcedMittagLefflerKernel α β k₁ k₂ (ψ τ - ψ a)) t =
      Real.mittagLefflerOne α (-k₁ * (ψ t - ψ a) ^ α) -
        k₂ * forcedMittagLefflerKernel α β k₁ k₂ (ψ t - ψ a) := by
  let G := forcedMittagLefflerKernel α β k₁ k₂
  let H : ℝ → ℝ := fun w ↦ G (w - ψ a)
  have hG_cd : ContDiffOn ℝ (Nat.ceil β) G (Ioi 0) :=
    (contDiffOn_and_iteratedDeriv_tsum_prabhakarKernel hα hβ k₁ k₂ (Nat.ceil β) (β + 1)).1.congr
      fun w hw ↦ forcedMittagLefflerKernel_eq_tsum_prabhakarKernel hα hβ k₁ k₂ hw
  have hH_cd : ContDiffOn ℝ (Nat.ceil β) H (Ioo (ψ a) (ψ b)) :=
    hG_cd.comp (contDiffOn_id.sub contDiffOn_const) fun w hw ↦ sub_pos.mpr hw.1
  have hψa_lt : ψ a < ψ t :=
    hψ.strictMonoOn ⟨le_rfl, (ht.1.trans ht.2).le⟩ (Ioo_subset_Icc_self ht) ht.1
  have hconj := psiCaputoDeriv_comp_eq_caputoDeriv (H := H) hψ hH_cd ht
  change psiCaputoDeriv β a ψ (H ∘ ψ) t = _
  rw [hconj, psiCaputoDeriv_id_comp_sub]
  exact caputoDeriv_forcedMittagLefflerKernel hα hβ k₁ k₂ (sub_pos.mpr hψa_lt)

/-- If $g$ is continuous on $(0, u)$ and satisfies $|g(w)| \le C w^{\beta - r}$ on $(0, u)$
with $r = \lceil \beta \rceil > \beta > 0$, then $g$ is Riemann–Liouville integrable of order
$r - \beta$ on $(0, u)$. -/
private lemma riemannLiouvilleIntegrable_of_bound_rpow {β u C : ℝ} {g : ℝ → ℝ}
    (hβ : 0 < β) (hne : β ≠ (Nat.ceil β : ℝ)) (hu : 0 < u)
    (hcont : ContinuousOn g (Ioo 0 u))
    (hbd : ∀ w ∈ Ioo 0 u, |g w| ≤ C * w ^ (β - (Nat.ceil β : ℝ))) :
    RiemannLiouvilleIntegrable ((Nat.ceil β : ℝ) - β) 0 g u := by
  set r := Nat.ceil β
  have hμ : 0 < (r : ℝ) - β := sub_pos.mpr (lt_of_le_of_ne (Nat.le_ceil β) hne)
  have hν : 0 < β + 1 - (r : ℝ) := by linarith [Nat.ceil_lt_add_one hβ.le]
  have hGν : 0 < Real.Gamma (β + 1 - (r : ℝ)) := Real.Gamma_pos_of_pos hν
  have hGμ : 0 < Real.Gamma ((r : ℝ) - β) := Real.Gamma_pos_of_pos hμ
  have hprab := MeasureTheory.prabhakarIntegral_prabhakarKernel_sub
    (ρ := 1) (μ := (r : ℝ) - β) (ν := β + 1 - (r : ℝ)) (ω := 0) (γ := 0) (σ := 0) (a := 0) (x := u)
    zero_lt_one hμ hν hu
  rw [prabhakarIntegral_zero_gamma, zero_add, riemannLiouvilleIntegral_def] at hprab
  simp only [sub_zero, smul_eq_mul,
    show (r : ℝ) - β + (β + 1 - (r : ℝ)) = 1 by ring] at hprab
  have hpos : 0 < Real.prabhakarKernel 1 1 0 0 u := by
    rw [Real.prabhakarKernel_zero_gamma, sub_self, Real.rpow_zero, Real.Gamma_one, div_one]
    exact zero_lt_one
  rw [← hprab] at hpos
  have hint_ker : IntegrableOn
      (fun w ↦ ((u - w) ^ ((r : ℝ) - β - 1) / Real.Gamma ((r : ℝ) - β)) *
        Real.prabhakarKernel 1 (β + 1 - (r : ℝ)) 0 0 w) (Ioo 0 u) := by
    by_contra hnot
    exact hpos.ne' (integral_undef hnot)
  have hint_dom : IntegrableOn
      (fun w ↦ (C * Real.Gamma (β + 1 - (r : ℝ))) *
        (((u - w) ^ ((r : ℝ) - β - 1) / Real.Gamma ((r : ℝ) - β)) *
          Real.prabhakarKernel 1 (β + 1 - (r : ℝ)) 0 0 w)) (Ioo 0 u) :=
    hint_ker.const_mul _
  rw [riemannLiouvilleIntegrable_iff]
  refine hint_dom.mono' ?_
    ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun w hw ↦ ?_))
  · have hc1 : ContinuousOn (fun w ↦ (u - w) ^ ((r : ℝ) - β - 1) / Real.Gamma ((r : ℝ) - β))
        (Ioo 0 u) :=
      ContinuousOn.div_const
        ((continuousOn_const.sub continuousOn_id).rpow_const fun w (hw : w ∈ Ioo 0 u) ↦
          Or.inl (sub_pos.mpr hw.2).ne') _
    exact (hc1.smul hcont).aestronglyMeasurable measurableSet_Ioo
  · rw [smul_eq_mul, Real.norm_eq_abs, abs_mul,
      abs_of_pos (div_pos (Real.rpow_pos_of_pos (sub_pos.mpr hw.2) _) hGμ),
      Real.prabhakarKernel_zero_gamma, show β + 1 - (r : ℝ) - 1 = β - (r : ℝ) by ring]
    have hmul_eq :
        (C * Real.Gamma (β + 1 - (r : ℝ))) *
          (((u - w) ^ ((r : ℝ) - β - 1) / Real.Gamma ((r : ℝ) - β)) *
            (w ^ (β - (r : ℝ)) / Real.Gamma (β + 1 - (r : ℝ)))) =
        ((u - w) ^ ((r : ℝ) - β - 1) / Real.Gamma ((r : ℝ) - β)) *
          (C * w ^ (β - (r : ℝ))) := by
      field_simp [hGν.ne', hGμ.ne']
    rw [hmul_eq]
    exact mul_le_mul_of_nonneg_left (hbd w hw)
      (div_nonneg (Real.rpow_pos_of_pos (sub_pos.mpr hw.2) _).le hGμ.le)

/-- **$\psi$-Caputo derivative of any linear combination of the homogeneous and forced
Mittag-Leffler kernels**: for **all** $\alpha, \beta > 0$, `IsIncreasingC1On a b ψ`, and
$t \in (a, b)$,
$$({}^C D_{a^+}^{\beta, \psi}(c_1 E_\beta(-k_2 (\psi(\cdot) - \psi(a))^\beta) +
    c_2 G_{\alpha, \beta}(k_1, k_2; \psi(\cdot) - \psi(a))))(t)
= c_2 E_\alpha(-k_1 (\psi(t) - \psi(a))^\alpha) -
  k_2 (c_1 E_\beta(-k_2 (\psi(t) - \psi(a))^\beta) +
    c_2 G_{\alpha, \beta}(k_1, k_2; \psi(t) - \psi(a))).$$ -/
theorem psiCaputoDeriv_linComb_mittagLeffler_forced {α β a b t : ℝ} {ψ : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (k₁ k₂ c₁ c₂ : ℝ) (hψ : IsIncreasingC1On a b ψ)
    (ht : t ∈ Ioo a b) :
    psiCaputoDeriv β a ψ
        (fun τ ↦ c₁ * Real.mittagLefflerOne β (-k₂ * (ψ τ - ψ a) ^ β) +
          c₂ * forcedMittagLefflerKernel α β k₁ k₂ (ψ τ - ψ a)) t =
      c₂ * Real.mittagLefflerOne α (-k₁ * (ψ t - ψ a) ^ α) -
        k₂ * (c₁ * Real.mittagLefflerOne β (-k₂ * (ψ t - ψ a) ^ β) +
          c₂ * forcedMittagLefflerKernel α β k₁ k₂ (ψ t - ψ a)) := by
  set r := Nat.ceil β
  let G₁ : ℝ → ℝ := fun u ↦ Real.mittagLefflerOne β (-k₂ * u ^ β)
  let G₂ : ℝ → ℝ := forcedMittagLefflerKernel α β k₁ k₂
  let G : ℝ → ℝ := fun u ↦ c₁ * G₁ u + c₂ * G₂ u
  let H : ℝ → ℝ := fun w ↦ G (w - ψ a)
  have hG₁_eq : EqOn G₁ (Real.prabhakarKernel β 1 (-k₂) 1) (Ioi 0) := fun w _ ↦ by
    dsimp only [G₁]
    rw [Real.prabhakarKernel_def, Real.prabhakar_one_gamma, sub_self, Real.rpow_zero, one_mul,
      Real.mittagLefflerOne_def]
  have hG₁_cd : ContDiffOn ℝ r G₁ (Ioi 0) :=
    ((Real.contDiffOn_prabhakarKernel_Ioi hβ 1 (-k₂) 1).of_le (by exact_mod_cast le_top)).congr
      fun w hw ↦ hG₁_eq hw
  have hG₂_cd : ContDiffOn ℝ r G₂ (Ioi 0) :=
    (contDiffOn_and_iteratedDeriv_tsum_prabhakarKernel hα hβ k₁ k₂ r (β + 1)).1.congr
      fun w hw ↦ forcedMittagLefflerKernel_eq_tsum_prabhakarKernel hα hβ k₁ k₂ hw
  have hG_cd : ContDiffOn ℝ r G (Ioi 0) :=
    (contDiffOn_const.mul hG₁_cd).add (contDiffOn_const.mul hG₂_cd)
  have hH_cd : ContDiffOn ℝ r H (Ioo (ψ a) (ψ b)) :=
    hG_cd.comp (contDiffOn_id.sub contDiffOn_const) fun w hw ↦ sub_pos.mpr hw.1
  have hψa_lt : ψ a < ψ t :=
    hψ.strictMonoOn ⟨le_rfl, (ht.1.trans ht.2).le⟩ (Ioo_subset_Icc_self ht) ht.1
  set u := ψ t - ψ a
  have hu : 0 < u := sub_pos.mpr hψa_lt
  have hconj := psiCaputoDeriv_comp_eq_caputoDeriv (H := H) hψ hH_cd ht
  change psiCaputoDeriv β a ψ (H ∘ ψ) t = _
  rw [hconj, psiCaputoDeriv_id_comp_sub]
  have hiter_eq : ∀ w > (0 : ℝ),
      iteratedDeriv r G w = c₁ * iteratedDeriv r G₁ w + c₂ * iteratedDeriv r G₂ w := fun w hw ↦ by
    have h1 : ContDiffAt ℝ r (fun x ↦ c₁ * G₁ x) w :=
      (contDiffOn_const.mul hG₁_cd).contDiffAt (isOpen_Ioi.mem_nhds hw)
    have h2 : ContDiffAt ℝ r (fun x ↦ c₂ * G₂ x) w :=
      (contDiffOn_const.mul hG₂_cd).contDiffAt (isOpen_Ioi.mem_nhds hw)
    have hadd : iteratedDeriv r G w =
        iteratedDeriv r (fun x ↦ c₁ * G₁ x) w + iteratedDeriv r (fun x ↦ c₂ * G₂ x) w :=
      iteratedDeriv_add h1 h2
    rw [hadd, iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
  have h1_val := caputoDeriv_mittagLefflerOne_rpow hβ (-k₂) hu
  have h2_val := caputoDeriv_forcedMittagLefflerKernel hα hβ k₁ k₂ hu
  rw [psiCaputoDeriv_def] at h1_val h2_val ⊢
  split_ifs at h1_val h2_val ⊢ with hnat
  · rw [iteratedPsiDeriv_id] at h1_val h2_val ⊢
    rw [hiter_eq u hu]
    dsimp only [G₁, G₂] at *
    rw [h1_val, h2_val]
    ring
  · rw [psiCaputoDerivOrder_def, psiRiemannLiouvilleIntegral_id,
      iteratedPsiDeriv_id] at h1_val h2_val ⊢
    have hcongr : EqOn (iteratedDeriv r G)
        ((c₁ • iteratedDeriv r G₁) + (c₂ • iteratedDeriv r G₂)) (Ioo 0 u) := fun w hw ↦ by
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hiter_eq w hw.1
    have hG₁_int : RiemannLiouvilleIntegrable ((r : ℝ) - β) 0 (iteratedDeriv r G₁) u := by
      have hm_ge : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hβ).ne'
      have hiter₁ : ∀ w > (0 : ℝ),
          iteratedDeriv r G₁ w = (-k₂) * Real.prabhakarKernel β (β + 1 - (r : ℝ)) (-k₂) 1 w := by
        intro w hw
        have hev : G₁ =ᶠ[𝓝 w] Real.prabhakarKernel β 1 (-k₂) 1 :=
          hG₁_eq.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hw)
        rw [hev.iteratedDeriv_eq, Real.iteratedDeriv_prabhakarKernel_of_pos hβ 1 (-k₂) 1 r hw,
          Real.prabhakarKernel_def, Real.prabhakarKernel_def, Real.prabhakar_one_gamma,
          Real.prabhakar_one_gamma,
          ← (Real.hasSum_mittagLeffler hβ (1 - (r : ℝ)) (-k₂ * w ^ β)).tsum_eq,
          ← (Real.hasSum_mittagLeffler hβ (β + 1 - (r : ℝ)) (-k₂ * w ^ β)).tsum_eq]
        have hsum := (Real.hasSum_mittagLeffler hβ (1 - (r : ℝ)) (-k₂ * w ^ β)).summable
        rw [hsum.tsum_eq_zero_add]
        have hgam0 : Real.Gamma (1 - (r : ℝ)) = 0 := by
          have hr1 : 1 - (r : ℝ) = -(((r - 1 : ℕ) : ℝ)) := by
            have hcast : (r : ℝ) = ((r - 1 : ℕ) : ℝ) + 1 := by
              exact_mod_cast (Nat.sub_add_cancel hm_ge).symm
            linarith
          rw [hr1]
          exact Real.Gamma_neg_nat_eq_zero (r - 1)
        simp only [Nat.cast_zero, mul_zero, zero_add, pow_zero, hgam0, div_zero, zero_add]
        rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
        refine tsum_congr fun j ↦ ?_
        rw [pow_succ', mul_pow, show β * ((j + 1 : ℕ) : ℝ) + (1 - (r : ℝ)) =
          β * (j : ℝ) + (β + 1 - (r : ℝ)) by push_cast; ring,
          show β + 1 - (r : ℝ) - 1 = (1 - (r : ℝ) - 1) + β by ring, Real.rpow_add hw]
        ring
      have hcont₁ : ContinuousOn (iteratedDeriv r G₁) (Ioo 0 u) :=
        ((Real.continuousOn_prabhakarKernel_Ioi hβ (β + 1 - (r : ℝ)) (-k₂) 1).mono
          Ioo_subset_Ioi_self |>.const_mul (-k₂)).congr fun w hw ↦ hiter₁ w hw.1
      have hml_cont : ContinuousOn
          (fun w ↦ Real.mittagLeffler β (β + 1 - (r : ℝ)) (-k₂ * w ^ β)) (Icc 0 u) := by
        have h1 : Continuous (Real.mittagLeffler β (β + 1 - (r : ℝ))) :=
          (Real.contDiff_prabhakar hβ (β + 1 - (r : ℝ)) 1).continuous.congr
            fun x ↦ Real.prabhakar_one_gamma β (β + 1 - (r : ℝ)) x
        refine h1.continuousOn.comp ?_ (mapsTo_univ _ _)
        exact continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hβ.le)
      obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hml_cont
      refine riemannLiouvilleIntegrable_of_bound_rpow (C := |k₂| * max C₁ 0) hβ hnat hu hcont₁
        fun w hw ↦ ?_
      rw [hiter₁ w hw.1, Real.prabhakarKernel_def, Real.prabhakar_one_gamma,
        show β + 1 - (r : ℝ) - 1 = β - (r : ℝ) by ring, abs_mul, abs_neg, abs_mul,
        abs_of_pos (Real.rpow_pos_of_pos hw.1 _)]
      have hle : |Real.mittagLeffler β (β + 1 - (r : ℝ)) (-k₂ * w ^ β)| ≤ max C₁ 0 :=
        (hC₁ w (Ioo_subset_Icc_self hw)).trans (le_max_left C₁ 0)
      calc |k₂| * (w ^ (β - (r : ℝ)) * |Real.mittagLeffler β (β + 1 - (r : ℝ)) (-k₂ * w ^ β)|)
          = |k₂| * |Real.mittagLeffler β (β + 1 - (r : ℝ)) (-k₂ * w ^ β)| * w ^ (β - (r : ℝ)) := by
            ring
        _ ≤ |k₂| * max C₁ 0 * w ^ (β - (r : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (abs_nonneg _))
              (Real.rpow_pos_of_pos hw.1 _).le
    have hG₂_int : RiemannLiouvilleIntegrable ((r : ℝ) - β) 0 (iteratedDeriv r G₂) u := by
      have hseries_eq : EqOn G₂
          (fun w ↦ ∑' m : ℕ, (-k₁) ^ m *
            Real.prabhakarKernel β (α * (m : ℝ) + (β + 1)) (-k₂) 1 w) (Ioi 0) :=
        fun w hw ↦ forcedMittagLefflerKernel_eq_tsum_prabhakarKernel hα hβ k₁ k₂ hw
      have hiter₂ : ∀ w > (0 : ℝ),
          iteratedDeriv r G₂ w =
            w ^ (β - (r : ℝ)) *
              bivariateMittagLeffler α β (β + 1 - (r : ℝ)) (-k₁ * w ^ α) (-k₂ * w ^ β) := by
        intro w hw
        rw [(hseries_eq.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hw)).iteratedDeriv_eq,
          (contDiffOn_and_iteratedDeriv_tsum_prabhakarKernel hα hβ k₁ k₂ r (β + 1)).2 w hw,
          ← rpow_mul_bivariateMittagLeffler_eq_tsum_prabhakarKernel hα hβ (β + 1 - (r : ℝ))
            (-k₁) (-k₂) hw,
          show β + 1 - (r : ℝ) - 1 = β - (r : ℝ) by ring]
      have hcont₂ : ContinuousOn (iteratedDeriv r G₂) (Ioo 0 u) :=
        (hG₂_cd.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Ioi 0)).mono
          Ioo_subset_Ioi_self |>.congr fun w hw ↦ by
            exact (iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ioi 0)
              (hG₂_cd.contDiffAt (isOpen_Ioi.mem_nhds hw.1)) hw.1).symm
      set C₂ := ∑' p : ℕ × ℕ,
        ‖(|k₁| * u ^ α) ^ p.1 * (|k₂| * u ^ β) ^ p.2 /
          Real.Gamma (α * (p.1 : ℝ) + β * (p.2 : ℝ) + (β + 1 - (r : ℝ)))‖
      have hC₂_sum := summable_norm_bivariateMittagLeffler_term hα hβ (β + 1 - (r : ℝ))
        (|k₁| * u ^ α) (|k₂| * u ^ β)
      refine riemannLiouvilleIntegrable_of_bound_rpow (C := C₂) hβ hnat hu hcont₂ fun w hw ↦ ?_
      rw [hiter₂ w hw.1, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hw.1 _), mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_pos_of_pos hw.1 _).le
      rw [bivariateMittagLeffler_def]
      have hsum_w := summable_norm_bivariateMittagLeffler_term hα hβ (β + 1 - (r : ℝ))
        (-k₁ * w ^ α) (-k₂ * w ^ β)
      calc |∑' p : ℕ × ℕ, (-k₁ * w ^ α) ^ p.1 * (-k₂ * w ^ β) ^ p.2 /
              Real.Gamma (α * (p.1 : ℝ) + β * (p.2 : ℝ) + (β + 1 - (r : ℝ)))|
          ≤ ∑' p : ℕ × ℕ, ‖(-k₁ * w ^ α) ^ p.1 * (-k₂ * w ^ β) ^ p.2 /
              Real.Gamma (α * (p.1 : ℝ) + β * (p.2 : ℝ) + (β + 1 - (r : ℝ)))‖ :=
            norm_tsum_le_tsum_norm hsum_w
        _ ≤ C₂ := by
            refine hsum_w.tsum_le_tsum (fun p ↦ ?_) hC₂_sum
            rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div, abs_mul, abs_mul,
              abs_pow, abs_pow, abs_pow, abs_pow, abs_mul, abs_mul, abs_neg, abs_neg,
              abs_of_pos (Real.rpow_pos_of_pos hw.1 _), abs_of_pos (Real.rpow_pos_of_pos hw.1 _),
              abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_pos_of_pos hu _).le),
              abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_pos_of_pos hu _).le)]
            refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
            have hw1 : 0 < w := hw.1
            exact mul_le_mul
              (pow_le_pow_left₀ (by positivity)
                (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hw1.le hw.2.le hα.le) (abs_nonneg _))
                _)
              (pow_le_pow_left₀ (by positivity)
                (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hw1.le hw.2.le hβ.le) (abs_nonneg _))
                _)
              (by positivity) (by positivity)
    rw [riemannLiouvilleIntegral_congr hcongr,
      riemannLiouvilleIntegral_add (hG₁_int.smul c₁) (hG₂_int.smul c₂),
      riemannLiouvilleIntegral_const_smul, riemannLiouvilleIntegral_const_smul,
      smul_eq_mul, smul_eq_mul]
    dsimp only [G₁, G₂] at *
    rw [h1_val, h2_val]
    ring

end ForcedMittagLeffler

/-! ### Exact Equivalence of the Three Representations of `B(t)` -/

section IntegralAndConvolutionEquivalences

/-- **Euler Beta evaluation of each double-series integral term in Eq. (11)**: for
$\alpha, \beta > 0$, `IsIncreasingC1On a b ψ`, $t \in [a, b]$, and $n, m \in \mathbb{N}$,
$$\frac{1}{\Gamma((n+1)\beta) \Gamma(\alpha m + 1)}
  \int_a^t (\psi(t) - \psi(\tau))^{\beta + n\beta - 1} (\psi(\tau) - \psi(a))^{\alpha m}
    \psi'(\tau)\,d\tau
= \frac{(\psi(t) - \psi(a))^{(n+1)\beta + \alpha m}}{\Gamma((n+1)\beta + \alpha m + 1)}.$$ -/
theorem psiBetaIntegral_term_eq {α β a b t : ℝ} {ψ : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hψ : IsIncreasingC1On a b ψ) (ht : t ∈ Icc a b) (n m : ℕ) :
    (Real.Gamma (((n : ℝ) + 1) * β) * Real.Gamma (α * (m : ℝ) + 1))⁻¹ *
      (∫ τ in Ioo a t, (ψ t - ψ τ) ^ (β + (n : ℝ) * β - 1) *
        (ψ τ - ψ a) ^ (α * (m : ℝ)) * deriv ψ τ) =
      (ψ t - ψ a) ^ (((n : ℝ) + 1) * β + α * (m : ℝ)) /
        Real.Gamma (((n : ℝ) + 1) * β + α * (m : ℝ) + 1) := by
  have hnb : 0 < ((n : ℝ) + 1) * β := by positivity
  have ham : 0 ≤ α * (m : ℝ) := by positivity
  have hrl := psiRiemannLiouvilleIntegral_sub_rpow_of_nonneg hnb ham hψ ht (1 : ℝ)
  rw [psiRiemannLiouvilleIntegral_def] at hrl
  simp only [smul_eq_mul, mul_one] at hrl
  have hG1 : Real.Gamma (α * (m : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hrew : (Real.Gamma (((n : ℝ) + 1) * β))⁻¹ *
      (∫ τ in Ioo a t, (ψ t - ψ τ) ^ (β + (n : ℝ) * β - 1) *
        (ψ τ - ψ a) ^ (α * (m : ℝ)) * deriv ψ τ) =
      Real.Gamma (α * (m : ℝ) + 1) / Real.Gamma (((n : ℝ) + 1) * β + α * (m : ℝ) + 1) *
        (ψ t - ψ a) ^ (((n : ℝ) + 1) * β + α * (m : ℝ)) := by
    rw [← hrl, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
    rw [show β + (n : ℝ) * β - 1 = ((n : ℝ) + 1) * β - 1 by ring]
    ring
  rw [mul_inv, mul_comm (Real.Gamma (((n : ℝ) + 1) * β))⁻¹, mul_assoc, hrew]
  field_simp [hG1]

/-- **Equivalence of the double series of integrals in Eq. (11) and the forced bivariate
Mittag-Leffler kernel**: for $\alpha, \beta > 0$, `IsIncreasingC1On a b ψ`, and $t \in [a, b]$,
$$\sum_{n=0}^\infty \sum_{m=0}^\infty
  \frac{(-k_2)^n (-k_1)^m}{\Gamma((n+1)\beta) \Gamma(\alpha m + 1)}
  \int_a^t (\psi(t) - \psi(\tau))^{\beta + n\beta - 1} (\psi(\tau) - \psi(a))^{\alpha m}
    \psi'(\tau)\,d\tau
= G_{\alpha, \beta}(k_1, k_2; \psi(t) - \psi(a)).$$ -/
theorem doubleSeries_integral_eq_forcedMittagLefflerKernel {α β a b t : ℝ} {ψ : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (k₁ k₂ : ℝ) (hψ : IsIncreasingC1On a b ψ) (ht : t ∈ Icc a b) :
    (∑' n : ℕ, ∑' m : ℕ,
      ((-k₂) ^ n * (-k₁) ^ m) / (Real.Gamma (((n : ℝ) + 1) * β) * Real.Gamma (α * (m : ℝ) + 1)) *
        ∫ τ in Ioo a t, (ψ t - ψ τ) ^ (β + (n : ℝ) * β - 1) *
          (ψ τ - ψ a) ^ (α * (m : ℝ)) * deriv ψ τ) =
      forcedMittagLefflerKernel α β k₁ k₂ (ψ t - ψ a) := by
  have hterm : ∀ n m : ℕ,
      ((-k₂) ^ n * (-k₁) ^ m) / (Real.Gamma (((n : ℝ) + 1) * β) * Real.Gamma (α * (m : ℝ) + 1)) *
        (∫ τ in Ioo a t, (ψ t - ψ τ) ^ (β + (n : ℝ) * β - 1) *
          (ψ τ - ψ a) ^ (α * (m : ℝ)) * deriv ψ τ) =
      ((-k₂) ^ n * (-k₁) ^ m) / Real.Gamma (((n : ℝ) + 1) * β + α * (m : ℝ) + 1) *
        (ψ t - ψ a) ^ (((n : ℝ) + 1) * β + α * (m : ℝ)) := fun n m ↦ by
    rw [div_eq_mul_inv, mul_assoc, psiBetaIntegral_term_eq hα hβ hψ ht n m]
    ring
  simp_rw [hterm]
  rcases eq_or_lt_of_le ht.1 with rfl | hat
  · simp only [sub_self, forcedMittagLefflerKernel_zero]
    have h0 : ∀ n m : ℕ, (0 : ℝ) ^ (((n : ℝ) + 1) * β + α * (m : ℝ)) = 0 := fun n m ↦
      Real.zero_rpow (by positivity)
    simp [h0]
  · have hu : 0 < ψ t - ψ a :=
      sub_pos.mpr (hψ.strictMonoOn ⟨le_rfl, ht.1.trans ht.2⟩ ht hat)
    rw [forcedMittagLefflerKernel_of_pos hu, bivariateMittagLeffler_eq_tsum_tsum hα hβ,
      ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    rw [mul_pow, mul_pow, ← Real.rpow_natCast ((ψ t - ψ a) ^ α) m,
      ← Real.rpow_natCast ((ψ t - ψ a) ^ β) n, ← Real.rpow_mul hu.le, ← Real.rpow_mul hu.le,
      show (((n : ℝ) + 1) * β + α * (m : ℝ)) = (β + α * (m : ℝ)) + β * (n : ℝ) by ring,
      Real.rpow_add hu, Real.rpow_add hu,
      show β + α * (m : ℝ) + β * (n : ℝ) + 1 = α * (m : ℝ) + β * (n : ℝ) + (β + 1) by ring]
    ring

/-- **Convolution representation (Remark 12 / repaired Eq. (12))**:
for $\alpha, \beta > 0$, `IsIncreasingC1On a b ψ`, and $t \in [a, b]$,
$$\int_a^t (\psi(t) - \psi(\tau))^{\beta - 1} E_{\beta, \beta}(-k_2 (\psi(t) - \psi(\tau))^\beta)
    E_\alpha(-k_1 (\psi(\tau) - \psi(a))^\alpha) \psi'(\tau)\,d\tau
= G_{\alpha, \beta}(k_1, k_2; \psi(t) - \psi(a)).$$ -/
theorem psiConvolution_mittagLeffler_eq_forcedMittagLefflerKernel {α β a b t : ℝ} {ψ : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (k₁ k₂ : ℝ) (hψ : IsIncreasingC1On a b ψ) (ht : t ∈ Icc a b) :
    (∫ τ in Ioo a t,
      (ψ t - ψ τ) ^ (β - 1) * Real.mittagLeffler β β (-k₂ * (ψ t - ψ τ) ^ β) *
        Real.mittagLefflerOne α (-k₁ * (ψ τ - ψ a) ^ α) * deriv ψ τ) =
      forcedMittagLefflerKernel α β k₁ k₂ (ψ t - ψ a) := by
  rcases eq_or_lt_of_le ht.1 with rfl | hat
  · simp
  · have hu : 0 < ψ t - ψ a :=
      sub_pos.mpr (hψ.strictMonoOn ⟨le_rfl, ht.1.trans ht.2⟩ ht hat)
    set u := ψ t - ψ a
    have hcov :
        (∫ τ in Ioo a t,
          (ψ t - ψ τ) ^ (β - 1) * Real.mittagLeffler β β (-k₂ * (ψ t - ψ τ) ^ β) *
            Real.mittagLefflerOne α (-k₁ * (ψ τ - ψ a) ^ α) * deriv ψ τ) =
        ∫ v in Ioo 0 u,
          Real.prabhakarKernel β β (-k₂) 1 (u - v) *
            Real.mittagLefflerOne α (-k₁ * v ^ α) := by
      let φ : ℝ → ℝ := fun τ ↦ ψ τ - ψ a
      have hsub_oo : Ioo a t ⊆ Ioo a b := Ioo_subset_Ioo_right ht.2
      have hsub_cc : Ioo a t ⊆ Icc a b := hsub_oo.trans Ioo_subset_Icc_self
      have hφ_deriv : ∀ τ ∈ Ioo a t, HasDerivWithinAt φ (deriv ψ τ) (Ioo a t) τ := fun τ hτ ↦ by
        have hdw := ((hψ.contDiffOn.differentiableOn one_ne_zero) τ (hsub_cc hτ)).hasDerivWithinAt
        have hda : HasDerivAt ψ (deriv ψ τ) τ := by
          rw [hψ.deriv_eq_derivWithin (hsub_oo hτ)]
          exact hdw.hasDerivAt (Icc_mem_nhds (hsub_oo hτ).1 (hsub_oo hτ).2)
        exact (hda.sub_const (ψ a)).hasDerivWithinAt
      have hφ_inj : InjOn φ (Ioo a t) := fun _ hτ₁ _ hτ₂ h ↦
        hψ.strictMonoOn.injOn (hsub_cc hτ₁) (hsub_cc hτ₂) (sub_left_inj.mp h)
      have hφ_img : φ '' Ioo a t = Ioo 0 u := by
        ext v; constructor
        · rintro ⟨τ, hτ, rfl⟩
          exact ⟨sub_pos.mpr (hψ.strictMonoOn ⟨le_rfl, ht.1.trans ht.2⟩ (hsub_cc hτ) hτ.1),
            sub_lt_sub_right (hψ.strictMonoOn (hsub_cc hτ) ht hτ.2) (ψ a)⟩
        · intro hv
          have himg := (hψ.continuousOn.mono (Icc_subset_Icc_right ht.2)).image_Icc_of_monotoneOn
            hat.le (hψ.strictMonoOn.monotoneOn.mono (Icc_subset_Icc_right ht.2))
          have hv_mem : v + ψ a ∈ ψ '' Icc a t := by
            rw [himg]; exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
          rcases hv_mem with ⟨τ, hτ, hψτ⟩
          refine ⟨τ, ⟨lt_of_le_of_ne hτ.1 fun h ↦ hv.1.ne (by linarith [h ▸ hψτ]),
            lt_of_le_of_ne hτ.2 fun h ↦ hv.2.ne (by linarith [h ▸ hψτ])⟩, ?_⟩
          dsimp only [φ]; linarith
      have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hφ_deriv hφ_inj
        (fun v ↦ Real.prabhakarKernel β β (-k₂) 1 (u - v) *
          Real.mittagLefflerOne α (-k₁ * v ^ α))
      rw [hφ_img] at h
      rw [h]
      refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
      dsimp only [φ]
      rw [abs_of_pos (hψ.deriv_pos (hsub_oo hτ)), smul_eq_mul, Real.prabhakarKernel_def,
        Real.prabhakar_one_gamma, show u - (ψ τ - ψ a) = ψ t - ψ τ by dsimp [u]; ring]
      ring
    rw [hcov, forcedMittagLefflerKernel_eq_tsum_prabhakarKernel hα hβ k₁ k₂ hu]
    let F : ℕ → ℝ → ℝ := fun m v ↦
      Real.prabhakarKernel β β (-k₂) 1 (u - v) *
        ((-k₁) ^ m * (v ^ (α * (m : ℝ)) / Real.Gamma (α * (m : ℝ) + 1)))
    have hF_abs_le : ∀ m : ℕ, ∀ v ∈ Ioo 0 u,
        ‖F m v‖ ≤ |k₁| ^ m * (Real.prabhakarKernel β β |k₂| 1 (u - v) *
          Real.prabhakarKernel β (α * (m : ℝ) + 1) |k₂| 0 v) := fun m v hv ↦ by
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_div,
        abs_of_pos (Real.rpow_pos_of_pos hv.1 _),
        abs_of_pos (Real.Gamma_pos_of_pos (by positivity)),
        Real.prabhakarKernel_zero_gamma, add_sub_cancel_right]
      have hle := abs_prabhakarKernel_le hβ β (-k₂) (sub_pos.mpr hv.2)
      have hpk_pos :
          (u - v) ^ (β - 1) * ∑' n : ℕ, |-k₂ * (u - v) ^ β| ^ n / |Real.Gamma (β * (n : ℝ) + β)| =
            Real.prabhakarKernel β β |k₂| 1 (u - v) := by
        rw [Real.prabhakarKernel_def, Real.prabhakar_one_gamma,
          ← (Real.hasSum_mittagLeffler hβ β (|k₂| * (u - v) ^ β)).tsum_eq]
        congr 1
        refine tsum_congr fun n ↦ ?_
        have hG : 0 < Real.Gamma (β * (n : ℝ) + β) := Real.Gamma_pos_of_pos (by positivity)
        rw [abs_of_pos hG, abs_mul, abs_neg,
          abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hv.2) _)]
      rw [hpk_pos] at hle
      have hnonneg : 0 ≤ |k₁| ^ m * (v ^ (α * (m : ℝ)) / Real.Gamma (α * (m : ℝ) + 1)) :=
        mul_nonneg (pow_nonneg (abs_nonneg _) _)
          (div_nonneg (Real.rpow_nonneg hv.1.le _) (Real.Gamma_pos_of_pos (by positivity)).le)
      have hmul := mul_le_mul_of_nonneg_right hle hnonneg
      linarith
    have hpos_int : ∀ m : ℕ,
        IntegrableOn
          (fun v ↦ |k₁| ^ m * (Real.prabhakarKernel β β |k₂| 1 (u - v) *
            Real.prabhakarKernel β (α * (m : ℝ) + 1) |k₂| 0 v)) (Ioo 0 u) := fun m ↦ by
      have hprab := MeasureTheory.prabhakarIntegral_prabhakarKernel_sub
        (ρ := β) (μ := β) (ν := α * (m : ℝ) + 1) (ω := |k₂|) (γ := 1) (σ := 0) (a := 0) (x := u)
        hβ hβ (by positivity) hu
      rw [prabhakarIntegral_def] at hprab
      simp only [sub_zero, smul_eq_mul, add_zero] at hprab
      have hpos : 0 < Real.prabhakarKernel β (β + (α * (m : ℝ) + 1)) |k₂| 1 u :=
        Real.prabhakarKernel_pos hβ (by positivity) (abs_nonneg _) zero_le_one hu
      rw [← hprab] at hpos
      have hint0 : IntegrableOn
          (fun v ↦ Real.prabhakarKernel β β |k₂| 1 (u - v) *
            Real.prabhakarKernel β (α * (m : ℝ) + 1) |k₂| 0 v) (Ioo 0 u) := by
        by_contra hnot
        exact hpos.ne' (integral_undef hnot)
      exact hint0.const_mul (|k₁| ^ m)
    have hF_int : ∀ m : ℕ, Integrable (F m) (volume.restrict (Ioo 0 u)) := fun m ↦ by
      refine (hpos_int m).mono' ?_ ((ae_restrict_iff' measurableSet_Ioo).mpr
        (Eventually.of_forall (hF_abs_le m)))
      have hcont : ContinuousOn (F m) (Ioo 0 u) := by
        refine ((Real.continuousOn_prabhakarKernel_Ioi hβ β (-k₂) 1).comp
          (continuousOn_const.sub continuousOn_id)
          fun v (hv : v ∈ Ioo 0 u) ↦ sub_pos.mpr hv.2).mul ?_
        exact continuousOn_const.mul (ContinuousOn.div_const
          (continuousOn_id.rpow_const fun v (hv : v ∈ Ioo 0 u) ↦ Or.inl hv.1.ne') _)
      exact hcont.aestronglyMeasurable measurableSet_Ioo
    have hsum_norm : Summable fun m : ℕ ↦ ∫ v in Ioo 0 u, ‖F m v‖ := by
      obtain ⟨M, hM_sum, hM_bd⟩ := exists_summable_bound_prabhakarKernel_series hα hβ (β + 1)
        (-|k₁|) (-|k₂|) (u₁ := u / 2) (u₂ := 2 * u) (by positivity) (by linarith)
      refine Summable.of_nonneg_of_le (fun m ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (fun m ↦ ?_) hM_sum
      have hprab := MeasureTheory.prabhakarIntegral_prabhakarKernel_sub
        (ρ := β) (μ := β) (ν := α * (m : ℝ) + 1) (ω := |k₂|) (γ := 1) (σ := 0) (a := 0) (x := u)
        hβ hβ (by positivity) hu
      rw [prabhakarIntegral_def] at hprab
      simp only [sub_zero, smul_eq_mul, add_zero] at hprab
      have hbd := hM_bd m u ⟨by linarith, by linarith⟩
      rw [neg_neg, neg_neg, Real.norm_eq_abs, abs_mul, abs_pow, abs_abs,
        abs_of_pos (Real.prabhakarKernel_pos hβ (by positivity) (abs_nonneg _) zero_le_one hu),
        show α * (m : ℝ) + (β + 1) = β + (α * (m : ℝ) + 1) by ring] at hbd
      calc ∫ v in Ioo 0 u, ‖F m v‖
          ≤ ∫ v in Ioo 0 u, |k₁| ^ m * (Real.prabhakarKernel β β |k₂| 1 (u - v) *
              Real.prabhakarKernel β (α * (m : ℝ) + 1) |k₂| 0 v) :=
            setIntegral_mono_on (hF_int m).norm (hpos_int m) measurableSet_Ioo (hF_abs_le m)
        _ = |k₁| ^ m * Real.prabhakarKernel β (β + (α * (m : ℝ) + 1)) |k₂| 1 u := by
            rw [integral_const_mul, hprab]
        _ ≤ M m := hbd
    have htsum := hasSum_integral_of_summable_integral_norm hF_int hsum_norm
    have hint_eq :
        ∫ v in Ioo 0 u, Real.prabhakarKernel β β (-k₂) 1 (u - v) *
          Real.mittagLefflerOne α (-k₁ * v ^ α) =
        ∫ v in Ioo 0 u, ∑' m : ℕ, F m v := by
      refine setIntegral_congr_fun measurableSet_Ioo fun v hv ↦ ?_
      rw [Real.mittagLefflerOne_def, ← (Real.hasSum_mittagLeffler hα 1 (-k₁ * v ^ α)).tsum_eq,
        ← tsum_mul_left]
      refine tsum_congr fun m ↦ ?_
      dsimp only [F]
      rw [mul_pow, ← Real.rpow_natCast (v ^ α) m, ← Real.rpow_mul hv.1.le]
      ring
    rw [hint_eq, ← htsum.tsum_eq]
    refine tsum_congr fun m ↦ ?_
    have hprab := MeasureTheory.prabhakarIntegral_prabhakarKernel_sub
      (ρ := β) (μ := β) (ν := α * (m : ℝ) + 1) (ω := -k₂) (γ := 1) (σ := 0) (a := 0) (x := u)
      hβ hβ (by positivity) hu
    rw [prabhakarIntegral_def] at hprab
    simp only [sub_zero, smul_eq_mul, add_zero] at hprab
    have hrew : ∀ v ∈ Ioo 0 u,
        F m v = (-k₁) ^ m * (Real.prabhakarKernel β β (-k₂) 1 (u - v) *
          Real.prabhakarKernel β (α * (m : ℝ) + 1) (-k₂) 0 v) := fun v _ ↦ by
      dsimp only [F]
      rw [Real.prabhakarKernel_zero_gamma, add_sub_cancel_right]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioo hrew, integral_const_mul, hprab,
      show β + (α * (m : ℝ) + 1) = α * (m : ℝ) + (β + 1) by ring]

end IntegralAndConvolutionEquivalences

end Papers.arxiv_2402_10319
