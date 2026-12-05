module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro Valdeira, João Xavier, Cláudia
   Soares, Yuejie Chi, "Communication-efficient Vertical Federated Learning via Compressed Error
   Feedback", arXiv:2406.14420 (v1), https://arxiv.org/abs/2406.14420. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_14420.Lemmas

import Mathlib.Analysis.Real.Sqrt

/-!
# Nonconvex Convergence Guarantees for EF-VFL

Main nonconvex stationarity convergence theorems, Lyapunov weight-set characterizations, optimal
Young-inequality parameter selection, telescoped potential bounds, uncompressed and full-batch
recoveries, iteration-complexity bounds, and private-label nonconvex convergence guarantees for
Vertical Federated Learning with Compressed Error Feedback (`arXiv:2406.14420v1`), proved under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2406.14420».psi1`, `Papers.«arxiv-2406.14420».psi2`,
  `Papers.«arxiv-2406.14420».weightSetNonconvex`,
  `Papers.«arxiv-2406.14420».mem_weightSetNonconvex_iff`,
  `Papers.«arxiv-2406.14420».gammaNonconvex`, `Papers.«arxiv-2406.14420».optEpsNonconvex`,
  `Papers.«arxiv-2406.14420».rhoAlpha1`, `Papers.«arxiv-2406.14420».rhoAlpha2`,
  `Papers.«arxiv-2406.14420».privateRhoAlpha1`, `Papers.«arxiv-2406.14420».privateRhoAlpha2`:
  nonconvex potential coefficients, feasible weight interval, stepsize-coupling functions, and
  public/private compression constants.
* `Papers.«arxiv-2406.14420».quadratic_stepsize_bound`,
  `Papers.«arxiv-2406.14420».optEpsNonconvex_pos`,
  `Papers.«arxiv-2406.14420».one_sub_mul_one_add_optEpsNonconvex`,
  `Papers.«arxiv-2406.14420».gammaNonconvex_optEpsNonconvex`,
  `Papers.«arxiv-2406.14420».tilde_gamma_optEpsNonconvex_le`,
  `Papers.«arxiv-2406.14420».lower_mem_weightSetNonconvex`: quadratic stepsize inequality,
  closed-form evaluation and global optimality of `optEpsNonconvex`, and feasible-weight
  existence.
* `Papers.«arxiv-2406.14420».weighted_potential_step`,
  `Papers.«arxiv-2406.14420».telescoped_grad_norm_sq_bound`,
  `Papers.«arxiv-2406.14420».integral_totalDistortion_eq_zero_of_alpha_one`: one-step weighted
  potential inequality, telescoped mean squared gradient bound, and multi-step zero-distortion
  propagation at $\alpha = 1$.
* `Papers.«arxiv-2406.14420».efvfl_nonconvex_convergence_step`,
  `Papers.«arxiv-2406.14420».efvfl_nonconvex_convergence`,
  `Papers.«arxiv-2406.14420».efvfl_nonconvex_convergence_max`,
  `Papers.«arxiv-2406.14420».efvfl_nonconvex_convergence_sInf`,
  `Papers.«arxiv-2406.14420».efvfl_nonconvex_uncompressed_init`,
  `Papers.«arxiv-2406.14420».efvfl_nonconvex_uncompressed`,
  `Papers.«arxiv-2406.14420».efvfl_nonconvex_uncompressed_exists_out`,
  `Papers.«arxiv-2406.14420».efvfl_nonconvex_exists_out`,
  `Papers.«arxiv-2406.14420».efvfl_nonconvex_uncompressed_fullbatch`,
  `Papers.«arxiv-2406.14420».efvfl_nonconvex_iteration_complexity`,
  `Papers.«arxiv-2406.14420».efvfl_private_nonconvex_convergence`: main nonconvex convergence
  theorem for public and private labels together with uncompressed, output-iterate, full-batch,
  and mini-batch complexity corollaries.

## Source correspondence

* `convergence_guarantees.tex:83-104` (`\label{thm:efvfl_thm}`, `\label{eq:nonconvex_thm}`),
  `setup.tex:68-84` (`\label{ass:smoothness}`):
  `rhoAlpha1`, `rhoAlpha2`, `efvfl_nonconvex_convergence`, `efvfl_nonconvex_convergence_max`,
  `efvfl_nonconvex_convergence_sInf`.
* `convergence_guarantees.tex:6, 110-114`, `proof.tex:68`:
  `privateRhoAlpha1`, `privateRhoAlpha2`, `efvfl_private_nonconvex_convergence`,
  `efvfl_nonconvex_uncompressed_init`, `efvfl_nonconvex_uncompressed`,
  `efvfl_nonconvex_uncompressed_exists_out`, `efvfl_nonconvex_exists_out`,
  `efvfl_nonconvex_uncompressed_fullbatch`, `efvfl_nonconvex_iteration_complexity`,
  `integral_totalDistortion_eq_zero_of_alpha_one`.
* `proof.tex:273-438` (`\label{sec:efvfl_thm_proof}`, `\label{eq:pre_descent_like_lemma}`,
  `\label{eq:pre_eta_w_ineq}`, and Lemmas 3 and 5 of Richtárik, Sokolov, and Fatkhullin,
  NeurIPS 2021):
  `psi1`, `psi2`, `weightSetNonconvex`, `mem_weightSetNonconvex_iff`, `gammaNonconvex`,
  `optEpsNonconvex`, `quadratic_stepsize_bound`, `optEpsNonconvex_pos`,
  `one_sub_mul_one_add_optEpsNonconvex`, `gammaNonconvex_optEpsNonconvex`,
  `tilde_gamma_optEpsNonconvex_le`, `lower_mem_weightSetNonconvex`, `weighted_potential_step`,
  `telescoped_grad_norm_sq_bound`, `efvfl_nonconvex_convergence_step`.
-/

public section

namespace Papers.arxiv_2406_14420

open Filter MeasureTheory Metric Set Topology WithLp
open scoped RealInnerProductSpace ENNReal

/-! ### Potential coefficients, feasible weights, and compression constants -/

/-- Distortion-contraction coefficient
$\psi_1(w) = w (1 - \alpha)(1 + \varepsilon) + \frac{\eta M_{\mathrm{off}} H_{\mathrm{bound}}^2
L^2}{2}$ in the nonconvex weighted potential inequality. -/
noncomputable def psi1 (α ε η M_off H_bound L w : ℝ) : ℝ :=
  w * (1 - α) * (1 + ε) + η * M_off * H_bound ^ 2 * L ^ 2 / 2

theorem psi1_def (α ε η M_off H_bound L : ℝ) :
    psi1 α ε η M_off H_bound L =
      fun w ↦ w * (1 - α) * (1 + ε) + η * M_off * H_bound ^ 2 * L ^ 2 / 2 := by rfl

@[simp, grind =]
theorem psi1_apply (α ε η M_off H_bound L w : ℝ) :
    psi1 α ε η M_off H_bound L w =
      w * (1 - α) * (1 + ε) + η * M_off * H_bound ^ 2 * L ^ 2 / 2 := by rfl

/-- Surrogate-norm coefficient
$\psi_2(w) = w (1 - \alpha)(1 + \varepsilon^{-1}) \eta^2 H_{\mathrm{bound}}^2 -
\frac{\eta}{2}(1 - \eta L)$ in the nonconvex weighted potential inequality. -/
noncomputable def psi2 (α ε η H_bound L w : ℝ) : ℝ :=
  w * (1 - α) * (1 + ε⁻¹) * η ^ 2 * H_bound ^ 2 - (η / 2) * (1 - η * L)

theorem psi2_def (α ε η H_bound L : ℝ) :
    psi2 α ε η H_bound L =
      fun w ↦ w * (1 - α) * (1 + ε⁻¹) * η ^ 2 * H_bound ^ 2 - (η / 2) * (1 - η * L) := by rfl

@[simp, grind =]
theorem psi2_apply (α ε η H_bound L w : ℝ) :
    psi2 α ε η H_bound L w =
      w * (1 - α) * (1 + ε⁻¹) * η ^ 2 * H_bound ^ 2 - (η / 2) * (1 - η * L) := by rfl

/-- Closed interval $\mathcal{W}_\varepsilon$ of Lyapunov weights $w$ satisfying the telescoping
distortion bound and nonpositive surrogate-gradient drift. -/
noncomputable def weightSetNonconvex (α ε η M_off H_bound L : ℝ) : Set ℝ :=
  {w : ℝ |
    η * M_off * H_bound ^ 2 * L ^ 2 / (2 * (1 - (1 - α) * (1 + ε))) ≤ w ∧
      w ≤ (1 - η * L) / (2 * η * H_bound ^ 2 * (1 - α) * (1 + ε⁻¹))}

theorem weightSetNonconvex_def (α ε η M_off H_bound L : ℝ) :
    weightSetNonconvex α ε η M_off H_bound L =
      {w : ℝ |
        η * M_off * H_bound ^ 2 * L ^ 2 / (2 * (1 - (1 - α) * (1 + ε))) ≤ w ∧
          w ≤ (1 - η * L) / (2 * η * H_bound ^ 2 * (1 - α) * (1 + ε⁻¹))} := by rfl

@[simp, grind =]
theorem mem_weightSetNonconvex (α ε η M_off H_bound L w : ℝ) :
    w ∈ weightSetNonconvex α ε η M_off H_bound L ↔
      η * M_off * H_bound ^ 2 * L ^ 2 / (2 * (1 - (1 - α) * (1 + ε))) ≤ w ∧
        w ≤ (1 - η * L) / (2 * η * H_bound ^ 2 * (1 - α) * (1 + ε⁻¹)) := by rfl

/-- Equivalence between membership in `weightSetNonconvex` and the simultaneous potential
conditions `psi1 α ε η M_off H_bound L w ≤ w` and `psi2 α ε η H_bound L w ≤ 0`. -/
theorem mem_weightSetNonconvex_iff {α ε η M_off H_bound L w : ℝ}
    (hα : α < 1) (hε : 0 < ε) (hν : (1 - α) * (1 + ε) < 1) (hη : 0 < η) (hH : 0 < H_bound) :
    w ∈ weightSetNonconvex α ε η M_off H_bound L ↔
      psi1 α ε η M_off H_bound L w ≤ w ∧ psi2 α ε η H_bound L w ≤ 0 := by
  rw [mem_weightSetNonconvex, psi1_apply, psi2_apply]
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  have hden1 : 0 < 2 * (1 - (1 - α) * (1 + ε)) := by linarith
  have hden2 : 0 < 2 * η * H_bound ^ 2 * (1 - α) * (1 + ε⁻¹) := by positivity
  constructor
  · rintro ⟨hw_lo, hw_hi⟩
    have h1 := (div_le_iff₀ hden1).mp hw_lo
    have h2 := (le_div_iff₀ hden2).mp hw_hi
    have h2' : 0 ≤ (η / 2) * (1 - η * L - w * (2 * η * H_bound ^ 2 * (1 - α) * (1 + ε⁻¹))) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr h2)
    exact ⟨by linarith, by nlinarith⟩
  · rintro ⟨hpsi1, hpsi2⟩
    refine ⟨(div_le_iff₀ hden1).mpr (by linarith), (le_div_iff₀ hden2).mpr ?_⟩
    have hfac :
        w * (1 - α) * (1 + ε⁻¹) * η ^ 2 * H_bound ^ 2 - (η / 2) * (1 - η * L) =
          (η / 2) * (w * (2 * η * H_bound ^ 2 * (1 - α) * (1 + ε⁻¹)) - (1 - η * L)) := by ring
    rw [hfac] at hpsi2
    nlinarith [show 0 < η / 2 by positivity]

/-- Every weight in `weightSetNonconvex` is nonnegative when `0 ≤ η`, `0 ≤ M_off`, and
`(1 - α) * (1 + ε) < 1`. -/
theorem nonneg_of_mem_weightSetNonconvex {α ε η M_off H_bound L w : ℝ}
    (hη : 0 ≤ η) (hM : 0 ≤ M_off) (hν : (1 - α) * (1 + ε) < 1)
    (hw : w ∈ weightSetNonconvex α ε η M_off H_bound L) : 0 ≤ w :=
  (div_nonneg (by positivity) (by linarith)).trans
    ((mem_weightSetNonconvex α ε η M_off H_bound L w).mp hw).1

/-- Stepsize-coupling function
$\gamma(\varepsilon) = M_{\mathrm{off}} H_{\mathrm{bound}}^4
\frac{(1 - \alpha)(1 + \varepsilon^{-1})}{1 - (1 - \alpha)(1 + \varepsilon)}$. -/
noncomputable def gammaNonconvex (M_off H_bound α ε : ℝ) : ℝ :=
  M_off * H_bound ^ 4 * ((1 - α) * (1 + ε⁻¹) / (1 - (1 - α) * (1 + ε)))

theorem gammaNonconvex_def (M_off H_bound α : ℝ) :
    gammaNonconvex M_off H_bound α =
      fun ε ↦ M_off * H_bound ^ 4 * ((1 - α) * (1 + ε⁻¹) / (1 - (1 - α) * (1 + ε))) := by rfl

@[simp, grind =]
theorem gammaNonconvex_apply (M_off H_bound α ε : ℝ) :
    gammaNonconvex M_off H_bound α ε =
      M_off * H_bound ^ 4 * ((1 - α) * (1 + ε⁻¹) / (1 - (1 - α) * (1 + ε))) := by rfl

/-- Optimal Young-inequality parameter $\varepsilon^\star(\alpha) = \frac{1}{\sqrt{1 - \alpha}} - 1$
minimizing $\gamma(\varepsilon)$ over $\varepsilon \in (0, \frac{\alpha}{1 - \alpha})$. -/
noncomputable def optEpsNonconvex (α : ℝ) : ℝ := 1 / Real.sqrt (1 - α) - 1

theorem optEpsNonconvex_def : optEpsNonconvex = fun α ↦ 1 / Real.sqrt (1 - α) - 1 := by rfl

@[simp, grind =]
theorem optEpsNonconvex_apply (α : ℝ) : optEpsNonconvex α = 1 / Real.sqrt (1 - α) - 1 := by rfl

/-- First public-label compression constant
$\rho_{\alpha 1} = K H_{\mathrm{bound}}^4 \left(\frac{1 + \sqrt{1 - \alpha}}{\alpha} - 1\right)^2$
governing the stepsize ceiling and stochastic variance amplification. -/
noncomputable def rhoAlpha1 (K : ℕ) (H_bound α : ℝ) : ℝ :=
  (K : ℝ) * H_bound ^ 4 * ((1 + Real.sqrt (1 - α)) / α - 1) ^ 2

theorem rhoAlpha1_def (K : ℕ) (H_bound : ℝ) :
    rhoAlpha1 K H_bound =
      fun α ↦ (K : ℝ) * H_bound ^ 4 * ((1 + Real.sqrt (1 - α)) / α - 1) ^ 2 := by rfl

@[simp, grind =]
theorem rhoAlpha1_apply (K : ℕ) (H_bound α : ℝ) :
    rhoAlpha1 K H_bound α =
      (K : ℝ) * H_bound ^ 4 * ((1 + Real.sqrt (1 - α)) / α - 1) ^ 2 := by rfl

/-- Nonnegativity of `rhoAlpha1`. -/
theorem rhoAlpha1_nonneg (K : ℕ) (H_bound α : ℝ) : 0 ≤ rhoAlpha1 K H_bound α := by
  rw [rhoAlpha1_apply]; positivity

/-- At $\alpha = 1$ (no compression), `rhoAlpha1 K H_bound 1` vanishes. -/
theorem rhoAlpha1_one (K : ℕ) (H_bound : ℝ) : rhoAlpha1 K H_bound 1 = 0 := by
  simp

/-- Second public-label compression constant
$\rho_{\alpha 2} = \frac{K H_{\mathrm{bound}}^2 L^2}{1 - \sqrt{1 - \alpha}}$ scaling the initial
expected compression distortion. -/
noncomputable def rhoAlpha2 (K : ℕ) (H_bound L α : ℝ) : ℝ :=
  ((K : ℝ) * H_bound ^ 2 * L ^ 2) / (1 - Real.sqrt (1 - α))

theorem rhoAlpha2_def (K : ℕ) (H_bound L : ℝ) :
    rhoAlpha2 K H_bound L =
      fun α ↦ ((K : ℝ) * H_bound ^ 2 * L ^ 2) / (1 - Real.sqrt (1 - α)) := by rfl

@[simp, grind =]
theorem rhoAlpha2_apply (K : ℕ) (H_bound L α : ℝ) :
    rhoAlpha2 K H_bound L α =
      ((K : ℝ) * H_bound ^ 2 * L ^ 2) / (1 - Real.sqrt (1 - α)) := by rfl

/-- Nonnegativity of `rhoAlpha2` for $\alpha \in (0, 1]$. -/
theorem rhoAlpha2_nonneg (K : ℕ) (H_bound L : ℝ) {α : ℝ} (hα : α ∈ Set.Ioc 0 1) :
    0 ≤ rhoAlpha2 K H_bound L α := by
  rw [rhoAlpha2_apply]
  have hs_lt : Real.sqrt (1 - α) < 1 :=
    (Real.sqrt_lt_sqrt (sub_nonneg.mpr hα.2) (by linarith [hα.1])).trans_eq Real.sqrt_one
  exact div_nonneg (by positivity) (sub_pos.mpr hs_lt).le

/-- First private-label compression constant replacing $K$ by $K + 1$:
$(K + 1) H_{\mathrm{bound}}^4 \left(\frac{1 + \sqrt{1 - \alpha}}{\alpha} - 1\right)^2$. -/
noncomputable def privateRhoAlpha1 (K : ℕ) (H_bound α : ℝ) : ℝ :=
  ((K + 1 : ℕ) : ℝ) * H_bound ^ 4 * ((1 + Real.sqrt (1 - α)) / α - 1) ^ 2

theorem privateRhoAlpha1_def (K : ℕ) (H_bound : ℝ) :
    privateRhoAlpha1 K H_bound =
      fun α ↦ ((K + 1 : ℕ) : ℝ) * H_bound ^ 4 * ((1 + Real.sqrt (1 - α)) / α - 1) ^ 2 := by rfl

@[simp, grind =]
theorem privateRhoAlpha1_apply (K : ℕ) (H_bound α : ℝ) :
    privateRhoAlpha1 K H_bound α =
      ((K + 1 : ℕ) : ℝ) * H_bound ^ 4 * ((1 + Real.sqrt (1 - α)) / α - 1) ^ 2 := by rfl

theorem privateRhoAlpha1_eq_rhoAlpha1_succ (K : ℕ) (H_bound α : ℝ) :
    privateRhoAlpha1 K H_bound α = rhoAlpha1 (K + 1) H_bound α := by rfl

/-- Nonnegativity of `privateRhoAlpha1`. -/
theorem privateRhoAlpha1_nonneg (K : ℕ) (H_bound α : ℝ) : 0 ≤ privateRhoAlpha1 K H_bound α :=
  rhoAlpha1_nonneg (K + 1) H_bound α

/-- Second private-label compression constant replacing $K$ by $K + 1$:
$\frac{(K + 1) H_{\mathrm{bound}}^2 L^2}{1 - \sqrt{1 - \alpha}}$. -/
noncomputable def privateRhoAlpha2 (K : ℕ) (H_bound L α : ℝ) : ℝ :=
  (((K + 1 : ℕ) : ℝ) * H_bound ^ 2 * L ^ 2) / (1 - Real.sqrt (1 - α))

theorem privateRhoAlpha2_def (K : ℕ) (H_bound L : ℝ) :
    privateRhoAlpha2 K H_bound L =
      fun α ↦ (((K + 1 : ℕ) : ℝ) * H_bound ^ 2 * L ^ 2) / (1 - Real.sqrt (1 - α)) := by rfl

@[simp, grind =]
theorem privateRhoAlpha2_apply (K : ℕ) (H_bound L α : ℝ) :
    privateRhoAlpha2 K H_bound L α =
      (((K + 1 : ℕ) : ℝ) * H_bound ^ 2 * L ^ 2) / (1 - Real.sqrt (1 - α)) := by rfl

theorem privateRhoAlpha2_eq_rhoAlpha2_succ (K : ℕ) (H_bound L α : ℝ) :
    privateRhoAlpha2 K H_bound L α = rhoAlpha2 (K + 1) H_bound L α := by rfl

/-- Nonnegativity of `privateRhoAlpha2` for $\alpha \in (0, 1]$. -/
theorem privateRhoAlpha2_nonneg (K : ℕ) (H_bound L : ℝ) {α : ℝ} (hα : α ∈ Set.Ioc 0 1) :
    0 ≤ privateRhoAlpha2 K H_bound L α :=
  rhoAlpha2_nonneg (K + 1) H_bound L hα

/-! ### Quadratic stepsize inequality and optimal Young-parameter calculus -/

/-- Quadratic stepsize bound: whenever $a, b \ge 0$, $\sqrt{a} + b > 0$, and
$0 \le \eta \le (\sqrt{a} + b)^{-1}$, one has $a \eta^2 + b \eta \le 1$. -/
theorem quadratic_stepsize_bound {a b η : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < Real.sqrt a + b)
    (hη0 : 0 ≤ η) (hη : η ≤ 1 / (Real.sqrt a + b)) :
    a * η ^ 2 + b * η ≤ 1 := by
  have hmul : η * (Real.sqrt a + b) ≤ 1 := (le_div_iff₀ hab).mp hη
  have hsa_nonneg : 0 ≤ Real.sqrt a * η := mul_nonneg (Real.sqrt_nonneg a) hη0
  have hsa_le_one : Real.sqrt a * η ≤ 1 := by nlinarith [mul_nonneg hb hη0]
  have ha_eq : a * η ^ 2 = (Real.sqrt a * η) ^ 2 := by rw [mul_pow, Real.sq_sqrt ha]
  nlinarith

private lemma sqrt_one_sub_pos_and_lt_one {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    0 < Real.sqrt (1 - α) ∧ Real.sqrt (1 - α) < 1 :=
  ⟨Real.sqrt_pos.mpr (sub_pos.mpr hα.2),
    (Real.sqrt_lt_sqrt (by linarith [hα.2]) (by linarith [hα.1])).trans_eq Real.sqrt_one⟩

private lemma ratio_alpha_eq_div_sqrt {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    (1 + Real.sqrt (1 - α)) / α - 1 = Real.sqrt (1 - α) / (1 - Real.sqrt (1 - α)) := by
  rcases sqrt_one_sub_pos_and_lt_one hα with ⟨_, hs1⟩
  set s := Real.sqrt (1 - α)
  have hs_sq : s ^ 2 = 1 - α := Real.sq_sqrt (by linarith [hα.2])
  have hα_eq : α = 1 - s ^ 2 := by linarith
  have h1s_ne : 1 - s ≠ 0 := (sub_pos.mpr hs1).ne'
  have h1s2_ne : 1 - s ^ 2 ≠ 0 := hα_eq ▸ hα.1.ne'
  rw [hα_eq]; field_simp [h1s_ne, h1s2_ne]; ring

/-- Strict positivity of `optEpsNonconvex α` for $\alpha \in (0, 1)$. -/
theorem optEpsNonconvex_pos {α : ℝ} (hα : α ∈ Set.Ioo 0 1) : 0 < optEpsNonconvex α := by
  rcases sqrt_one_sub_pos_and_lt_one hα with ⟨hs0, hs1⟩
  rw [optEpsNonconvex_apply]
  linarith [(one_lt_div hs0).mpr hs1]

/-- Contraction-factor simplification `(1 - α) * (1 + optEpsNonconvex α) = √(1 - α)` for
$\alpha \in (0, 1)$. -/
theorem one_sub_mul_one_add_optEpsNonconvex {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    (1 - α) * (1 + optEpsNonconvex α) = Real.sqrt (1 - α) := by
  rcases sqrt_one_sub_pos_and_lt_one hα with ⟨hs0, _⟩
  set s := Real.sqrt (1 - α)
  have hs_sq : s ^ 2 = 1 - α := Real.sq_sqrt (by linarith [hα.2])
  rw [optEpsNonconvex_apply]
  change (1 - α) * (1 + (1 / s - 1)) = s
  rw [← hs_sq]; field_simp [hs0.ne']; ring

private lemma inv_optEpsNonconvex_add_one {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    1 + (optEpsNonconvex α)⁻¹ = 1 / (1 - Real.sqrt (1 - α)) := by
  rcases sqrt_one_sub_pos_and_lt_one hα with ⟨hs0, hs1⟩
  set s := Real.sqrt (1 - α)
  have h1s_ne : 1 - s ≠ 0 := (sub_pos.mpr hs1).ne'
  have heps : optEpsNonconvex α = (1 - s) / s := by
    rw [optEpsNonconvex_apply]
    change 1 / s - 1 = (1 - s) / s
    field_simp [hs0.ne']
  rw [heps, inv_div]; field_simp [h1s_ne]; ring

/-- Evaluating `gammaNonconvex` at `optEpsNonconvex α` yields
$M_{\mathrm{off}} H_{\mathrm{bound}}^4 \left(\frac{1 + \sqrt{1 - \alpha}}{\alpha} - 1\right)^2$. -/
theorem gammaNonconvex_optEpsNonconvex (M_off H_bound : ℝ) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    gammaNonconvex M_off H_bound α (optEpsNonconvex α) =
      M_off * H_bound ^ 4 * ((1 + Real.sqrt (1 - α)) / α - 1) ^ 2 := by
  rcases sqrt_one_sub_pos_and_lt_one hα with ⟨_, hs1⟩
  rw [gammaNonconvex_apply, one_sub_mul_one_add_optEpsNonconvex hα,
    inv_optEpsNonconvex_add_one hα, ratio_alpha_eq_div_sqrt hα]
  set s := Real.sqrt (1 - α)
  have hs_sq : s ^ 2 = 1 - α := Real.sq_sqrt (by linarith [hα.2])
  have h1s_ne : 1 - s ≠ 0 := (sub_pos.mpr hs1).ne'
  change M_off * H_bound ^ 4 * ((1 - α) * (1 / (1 - s)) / (1 - s)) =
    M_off * H_bound ^ 4 * (s / (1 - s)) ^ 2
  rw [← hs_sq]; field_simp [h1s_ne]

/-- Global optimality of `optEpsNonconvex α`: for every $\alpha \in (0, 1)$ and $\varepsilon > 0$
satisfying $(1 - \alpha)(1 + \varepsilon) < 1$,
$\left(\frac{1 + \sqrt{1 - \alpha}}{\alpha} - 1\right)^2 \le
\frac{(1 - \alpha)(1 + \varepsilon^{-1})}{1 - (1 - \alpha)(1 + \varepsilon)}$. -/
theorem tilde_gamma_optEpsNonconvex_le {α ε : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (hε : 0 < ε) (hν : (1 - α) * (1 + ε) < 1) :
    ((1 + Real.sqrt (1 - α)) / α - 1) ^ 2 ≤
      (1 - α) * (1 + ε⁻¹) / (1 - (1 - α) * (1 + ε)) := by
  rcases sqrt_one_sub_pos_and_lt_one hα with ⟨_, hs1⟩
  rw [ratio_alpha_eq_div_sqrt hα]
  set s := Real.sqrt (1 - α)
  have hs_sq : s ^ 2 = 1 - α := Real.sq_sqrt (by linarith [hα.2])
  have h1s_pos : 0 < 1 - s := sub_pos.mpr hs1
  have hden_pos : 0 < 1 - s ^ 2 * (1 + ε) := by rw [hs_sq]; linarith
  have hdiff :
      (1 - α) * (1 + ε⁻¹) / (1 - (1 - α) * (1 + ε)) - (s / (1 - s)) ^ 2 =
        s ^ 2 * (s * ε - (1 - s)) ^ 2 / (ε * (1 - s ^ 2 * (1 + ε)) * (1 - s) ^ 2) := by
    rw [← hs_sq]; field_simp [hε.ne', hden_pos.ne', h1s_pos.ne']; ring
  linarith [show 0 ≤ s ^ 2 * (s * ε - (1 - s)) ^ 2 /
      (ε * (1 - s ^ 2 * (1 + ε)) * (1 - s) ^ 2) by positivity]

/-- Under $\eta^2 \gamma(\varepsilon) L^2 + \eta L \le 1$, the lower endpoint of
`weightSetNonconvex` belongs to `weightSetNonconvex`. -/
theorem lower_mem_weightSetNonconvex {α ε η M_off H_bound L : ℝ}
    (hα : α < 1) (hε : 0 < ε) (hν : (1 - α) * (1 + ε) < 1) (hη : 0 < η) (hH : 0 < H_bound)
    (hstep : η ^ 2 * gammaNonconvex M_off H_bound α ε * L ^ 2 + η * L ≤ 1) :
    η * M_off * H_bound ^ 2 * L ^ 2 / (2 * (1 - (1 - α) * (1 + ε))) ∈
      weightSetNonconvex α ε η M_off H_bound L := by
  rw [mem_weightSetNonconvex]
  refine ⟨le_rfl, ?_⟩
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  have h1nu : 0 < 1 - (1 - α) * (1 + ε) := by linarith
  rw [div_le_div_iff₀ (by linarith) (by positivity)]
  rw [gammaNonconvex_apply] at hstep
  have hscaled := mul_le_mul_of_nonneg_right hstep h1nu.le
  have hid :
      (η ^ 2 * (M_off * H_bound ^ 4 * ((1 - α) * (1 + ε⁻¹) / (1 - (1 - α) * (1 + ε)))) * L ^ 2 +
          η * L) * (1 - (1 - α) * (1 + ε)) =
        η ^ 2 * M_off * H_bound ^ 4 * L ^ 2 * (1 - α) * (1 + ε⁻¹) +
          η * L * (1 - (1 - α) * (1 + ε)) := by field_simp [h1nu.ne']
  rw [hid, one_mul] at hscaled
  linarith

/-! ### Weighted potential step and telescoped gradient-norm bound -/

section PotentialTelescoping

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {K N : ℕ} {d E : Fin (K + 1) → ℕ}
  {ℙ : Measure[mΩ] Ω} [IsProbabilityMeasure ℙ]
  {f : ParamSpace K d → ℝ} {grad_f : ParamSpace K d → ParamSpace K d}
  {H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k)}
  {DH : ∀ k : Fin (K + 1), ParamBlock (d k) → (ParamBlock (d k) →L[ℝ] BlockEmbed N (E k))}

/-- One-step weighted potential inequality parametric in `gFull` and `M_off`, combining one-step
expected smoothness descent with $w \ge 0$ times the recursive distortion bound. -/
theorem weighted_potential_step
    {L H_bound M_off α η σ : ℝ} {B : ℕ}
    (hf : TauCeti.HasLipschitzGrad L f grad_f)
    (hH : ∀ k : Fin (K + 1), HasBoundedTensorDeriv (H k) (DH k) H_bound)
    (hα : α ≤ 1) (hη : 0 ≤ η) {ε w : ℝ} (hε : 0 < ε) (hw : 0 ≤ w)
    (x₀ : ParamSpace K d) (initComp : ∀ k, Ω → BlockEmbed N (E k) → BlockEmbed N (E k))
    (gTilde : ℕ → Ω → ParamSpace K d → JointEmbed K N E → ParamSpace K d)
    (stepComp : ℕ → ∀ k, Ω → BlockEmbed N (E k) → BlockEmbed N (E k))
    (gFull : ParamSpace K d → JointEmbed K N E → ParamSpace K d)
    (hoffset : ∀ x G,
      ‖gFull x G - grad_f x‖ ^ 2 ≤ M_off * H_bound ^ 2 * L ^ 2 * totalDistortion H x G)
    {t : ℕ}
    (hx_sm : ∀ s ≤ t, StronglyMeasurable[mΩ] (efvflParam H x₀ η initComp gTilde stepComp s))
    (hG_sm : ∀ s ≤ t, StronglyMeasurable[mΩ] (efvflSurrogate H x₀ η initComp gTilde stepComp s))
    (hxt_mem : MemLp (efvflParam H x₀ η initComp gTilde stepComp t) 2 ℙ)
    (hGt_mem : MemLp (efvflSurrogate H x₀ η initComp gTilde stepComp t) 2 ℙ)
    (hgFull_sm : StronglyMeasurable[efvflSigma H x₀ η initComp gTilde stepComp t]
      (fun ω ↦ gFull (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω)))
    (hgFull_mem : MemLp (fun ω ↦ gFull (efvflParam H x₀ η initComp gTilde stepComp t ω)
      (efvflSurrogate H x₀ η initComp gTilde stepComp t ω)) 2 ℙ)
    (hunb : IsUnbiasedUpdate ℙ (efvflSigma H x₀ η initComp gTilde stepComp t)
      (fun ω ↦ gTilde t ω (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω))
      (fun ω ↦ gFull (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω)))
    (hvar : HasBoundedUpdateVar ℙ (efvflSigma H x₀ η initComp gTilde stepComp t)
      (fun ω ↦ gTilde t ω (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω))
      (fun ω ↦ gFull (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω)) σ B)
    (hStep_meas : ∀ k, StronglyMeasurable[mΩ] (fun ω ↦
      stepComp t k ω (H k (efvflParam H x₀ η initComp gTilde stepComp (t + 1) ω k) -
        efvflSurrogate H x₀ η initComp gTilde stepComp t ω k)))
    (hStep_comp : ∀ k, Optimization.IsCondContractiveCompressor
      (efvflPostStepSigma H x₀ η initComp gTilde stepComp t) ℙ (stepComp t k) α) :
    ((∫ ω, f (efvflParam H x₀ η initComp gTilde stepComp (t + 1) ω) ∂ℙ) -
        (∫ ω, f (efvflParam H x₀ η initComp gTilde stepComp t ω) ∂ℙ)) +
      w * (∫ ω, totalDistortion H (efvflParam H x₀ η initComp gTilde stepComp (t + 1) ω)
          (efvflSurrogate H x₀ η initComp gTilde stepComp (t + 1) ω) ∂ℙ) -
      psi1 α ε η M_off H_bound L w *
        (∫ ω, totalDistortion H (efvflParam H x₀ η initComp gTilde stepComp t ω)
          (efvflSurrogate H x₀ η initComp gTilde stepComp t ω) ∂ℙ) ≤
      -(η / 2) * (∫ ω, ‖grad_f (efvflParam H x₀ η initComp gTilde stepComp t ω)‖ ^ 2 ∂ℙ) +
        psi2 α ε η H_bound L w *
          (∫ ω, ‖gFull (efvflParam H x₀ η initComp gTilde stepComp t ω)
            (efvflSurrogate H x₀ η initComp gTilde stepComp t ω)‖ ^ 2 ∂ℙ) +
        (w * (1 - α) * (1 + ε⁻¹) * H_bound ^ 2 + L / 2) * (η ^ 2 * σ ^ 2 / (B : ℝ)) := by
  have hdesc := expected_smoothness_descent_step hf hH hη x₀ initComp gTilde stepComp gFull
    hoffset hx_sm hG_sm hxt_mem hGt_mem hgFull_sm hgFull_mem hunb hvar
  have hdist := recursive_distortion_bound hα hH x₀ initComp gTilde stepComp gFull
    hx_sm hG_sm hxt_mem hGt_mem hgFull_sm hgFull_mem hunb hvar hStep_meas hStep_comp hε
  have hw_dist := mul_le_mul_of_nonneg_left hdist hw
  rcases hasBoundedUpdateVar_iff.mp hvar with ⟨_, hB1, _⟩
  have hB_ne : (B : ℝ) ≠ 0 := by positivity
  have hnoise_eq :
      η ^ 2 * L * σ ^ 2 / (2 * (B : ℝ)) +
          w * ((1 - α) * (1 + ε⁻¹) * η ^ 2 * H_bound ^ 2 * (σ ^ 2 / (B : ℝ))) =
        (w * (1 - α) * (1 + ε⁻¹) * H_bound ^ 2 + L / 2) * (η ^ 2 * σ ^ 2 / (B : ℝ)) := by
    field_simp [hB_ne]; ring
  rw [psi1_apply, psi2_apply]; linarith

/-- Telescoped mean squared gradient bound over $T \ge 1$ iterations whenever
$\psi_1(w) \le w$ and $\psi_2(w) \le 0$. -/
theorem telescoped_grad_norm_sq_bound
    {L H_bound M_off α η σ : ℝ} {B T : ℕ}
    (hf : TauCeti.HasLipschitzGrad L f grad_f)
    (hH : ∀ k : Fin (K + 1), HasBoundedTensorDeriv (H k) (DH k) H_bound)
    (hα : α ≤ 1) (hT : 1 ≤ T) (hη : 0 < η) {ε w : ℝ} (hε : 0 < ε) (hw : 0 ≤ w)
    (hpsi1 : psi1 α ε η M_off H_bound L w ≤ w) (hpsi2 : psi2 α ε η H_bound L w ≤ 0)
    (x₀ : ParamSpace K d) (initComp : ∀ k, Ω → BlockEmbed N (E k) → BlockEmbed N (E k))
    (gTilde : ℕ → Ω → ParamSpace K d → JointEmbed K N E → ParamSpace K d)
    (stepComp : ℕ → ∀ k, Ω → BlockEmbed N (E k) → BlockEmbed N (E k))
    (gFull : ParamSpace K d → JointEmbed K N E → ParamSpace K d)
    (hoffset : ∀ x G,
      ‖gFull x G - grad_f x‖ ^ 2 ≤ M_off * H_bound ^ 2 * L ^ 2 * totalDistortion H x G)
    (hInit_meas : ∀ k, StronglyMeasurable[mΩ] (fun ω ↦ initComp k ω (H k (x₀ k))))
    (hInit : ∀ k, Optimization.IsContractiveCompressor (initComp k) ℙ α)
    (hgFull_sm : ∀ t < T, StronglyMeasurable[efvflSigma H x₀ η initComp gTilde stepComp t]
      (fun ω ↦ gFull (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω)))
    (hgFull_mem : ∀ t < T, MemLp (fun ω ↦ gFull (efvflParam H x₀ η initComp gTilde stepComp t ω)
      (efvflSurrogate H x₀ η initComp gTilde stepComp t ω)) 2 ℙ)
    (hStep_unb : ∀ t < T, IsUnbiasedUpdate ℙ (efvflSigma H x₀ η initComp gTilde stepComp t)
      (fun ω ↦ gTilde t ω (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω))
      (fun ω ↦ gFull (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω)))
    (hStep_var : ∀ t < T, HasBoundedUpdateVar ℙ (efvflSigma H x₀ η initComp gTilde stepComp t)
      (fun ω ↦ gTilde t ω (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω))
      (fun ω ↦ gFull (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω)) σ B)
    (hStep_meas : ∀ t < T, ∀ k, StronglyMeasurable[mΩ] (fun ω ↦
      stepComp t k ω (H k (efvflParam H x₀ η initComp gTilde stepComp (t + 1) ω k) -
        efvflSurrogate H x₀ η initComp gTilde stepComp t ω k)))
    (hStep_comp : ∀ t < T, ∀ k, Optimization.IsCondContractiveCompressor
      (efvflPostStepSigma H x₀ η initComp gTilde stepComp t) ℙ (stepComp t k) α) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        ∫ ω, ‖grad_f (efvflParam H x₀ η initComp gTilde stepComp t ω)‖ ^ 2 ∂ℙ ≤
      2 * (f x₀ - ∫ ω, f (efvflParam H x₀ η initComp gTilde stepComp T ω) ∂ℙ) / (η * (T : ℝ)) +
        2 * w *
          ((∫ ω, totalDistortion H (efvflParam H x₀ η initComp gTilde stepComp 0 ω)
              (efvflSurrogate H x₀ η initComp gTilde stepComp 0 ω) ∂ℙ) -
            ∫ ω, totalDistortion H (efvflParam H x₀ η initComp gTilde stepComp T ω)
              (efvflSurrogate H x₀ η initComp gTilde stepComp T ω) ∂ℙ) / (η * (T : ℝ)) +
        (2 * w * (1 - α) * (1 + ε⁻¹) * H_bound ^ 2 + L) * (η * σ ^ 2 / (B : ℝ)) := by
  have hreg := efvflTraj_stronglyMeasurable_and_memLp hH x₀ η initComp gTilde stepComp
    hInit_meas hInit hStep_unb hStep_meas hStep_comp
  let F : ℕ → ℝ := fun t ↦ ∫ ω, f (efvflParam H x₀ η initComp gTilde stepComp t ω) ∂ℙ
  let D : ℕ → ℝ := fun t ↦ ∫ ω, totalDistortion H
    (efvflParam H x₀ η initComp gTilde stepComp t ω)
    (efvflSurrogate H x₀ η initComp gTilde stepComp t ω) ∂ℙ
  let Gsq : ℕ → ℝ := fun t ↦ ∫ ω, ‖grad_f (efvflParam H x₀ η initComp gTilde stepComp t ω)‖ ^ 2 ∂ℙ
  let cNoise : ℝ := (w * (1 - α) * (1 + ε⁻¹) * H_bound ^ 2 + L / 2) * (η ^ 2 * σ ^ 2 / (B : ℝ))
  have hstep : ∀ t ∈ Finset.range T,
      (η / 2) * Gsq t ≤ (F t - F (t + 1)) + w * (D t - D (t + 1)) + cNoise := by
    intro t ht
    have ht_lt : t < T := Finset.mem_range.mp ht
    have hwp := weighted_potential_step hf hH hα hη.le hε hw x₀ initComp gTilde stepComp gFull
      hoffset (fun s hs ↦ (hreg s (hs.trans ht_lt.le)).1)
      (fun s hs ↦ (hreg s (hs.trans ht_lt.le)).2.2.1)
      (hreg t ht_lt.le).2.1 (hreg t ht_lt.le).2.2.2 (hgFull_sm t ht_lt) (hgFull_mem t ht_lt)
      (hStep_unb t ht_lt) (hStep_var t ht_lt) (hStep_meas t ht_lt) (hStep_comp t ht_lt)
    change (F (t + 1) - F t) + w * D (t + 1) - psi1 α ε η M_off H_bound L w * D t ≤
      -(η / 2) * Gsq t + psi2 α ε η H_bound L w *
        (∫ ω, ‖gFull (efvflParam H x₀ η initComp gTilde stepComp t ω)
          (efvflSurrogate H x₀ η initComp gTilde stepComp t ω)‖ ^ 2 ∂ℙ) + cNoise at hwp
    have hpsi1_mul : psi1 α ε η M_off H_bound L w * D t ≤ w * D t :=
      mul_le_mul_of_nonneg_right hpsi1 (integral_nonneg fun _ ↦ totalDistortion_nonneg H _ _)
    have hpsi2_mul := mul_nonpos_of_nonpos_of_nonneg hpsi2
      (integral_nonneg (μ := ℙ) fun ω ↦ sq_nonneg ‖gFull
        (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω)‖)
    linarith
  have hsum := Finset.sum_le_sum hstep
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_range_sub' F T, Finset.sum_range_sub' D T, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, show F 0 = f x₀ by simp [F]] at hsum
  have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
  rcases hasBoundedUpdateVar_iff.mp (hStep_var 0 (by omega)) with ⟨_, hB1, _⟩
  have hB_ne : (B : ℝ) ≠ 0 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 2 / (η * (T : ℝ)) by positivity)
  have hlhs : (2 / (η * (T : ℝ))) * ((η / 2) * ∑ t ∈ Finset.range T, Gsq t) =
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, Gsq t := by field_simp [hη.ne', hT_pos.ne']
  have hrhs : (2 / (η * (T : ℝ))) * ((f x₀ - F T) + w * (D 0 - D T) + (T : ℝ) * cNoise) =
      2 * (f x₀ - F T) / (η * (T : ℝ)) + 2 * w * (D 0 - D T) / (η * (T : ℝ)) +
        (2 * w * (1 - α) * (1 + ε⁻¹) * H_bound ^ 2 + L) * (η * σ ^ 2 / (B : ℝ)) := by
    dsimp only [cNoise]; field_simp [hη.ne', hT_pos.ne', hB_ne]
  linarith

/-- When $\alpha = 1$ (no compression at initialization or across iterations), the expected total
distortion $\mathbb{E} D^{(r)}$ vanishes at every step $r \le t$. -/
theorem integral_totalDistortion_eq_zero_of_alpha_one
    {H_bound η σ : ℝ} {B t : ℕ}
    (hH : ∀ k : Fin (K + 1), HasBoundedTensorDeriv (H k) (DH k) H_bound)
    (x₀ : ParamSpace K d) (initComp : ∀ k, Ω → BlockEmbed N (E k) → BlockEmbed N (E k))
    (gTilde : ℕ → Ω → ParamSpace K d → JointEmbed K N E → ParamSpace K d)
    (stepComp : ℕ → ∀ k, Ω → BlockEmbed N (E k) → BlockEmbed N (E k))
    (gFull : ParamSpace K d → JointEmbed K N E → ParamSpace K d)
    (hInit_meas : ∀ k, StronglyMeasurable[mΩ] (fun ω ↦ initComp k ω (H k (x₀ k))))
    (hInit : ∀ k, Optimization.IsContractiveCompressor (initComp k) ℙ 1)
    (hgFull_sm : ∀ s < t, StronglyMeasurable[efvflSigma H x₀ η initComp gTilde stepComp s]
      (fun ω ↦ gFull (efvflParam H x₀ η initComp gTilde stepComp s ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp s ω)))
    (hgFull_mem : ∀ s < t, MemLp (fun ω ↦ gFull (efvflParam H x₀ η initComp gTilde stepComp s ω)
      (efvflSurrogate H x₀ η initComp gTilde stepComp s ω)) 2 ℙ)
    (hStep_unb : ∀ s < t, IsUnbiasedUpdate ℙ (efvflSigma H x₀ η initComp gTilde stepComp s)
      (fun ω ↦ gTilde s ω (efvflParam H x₀ η initComp gTilde stepComp s ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp s ω))
      (fun ω ↦ gFull (efvflParam H x₀ η initComp gTilde stepComp s ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp s ω)))
    (hStep_var : ∀ s < t, HasBoundedUpdateVar ℙ (efvflSigma H x₀ η initComp gTilde stepComp s)
      (fun ω ↦ gTilde s ω (efvflParam H x₀ η initComp gTilde stepComp s ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp s ω))
      (fun ω ↦ gFull (efvflParam H x₀ η initComp gTilde stepComp s ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp s ω)) σ B)
    (hStep_meas : ∀ s < t, ∀ k, StronglyMeasurable[mΩ] (fun ω ↦
      stepComp s k ω (H k (efvflParam H x₀ η initComp gTilde stepComp (s + 1) ω k) -
        efvflSurrogate H x₀ η initComp gTilde stepComp s ω k)))
    (hStep_comp : ∀ s < t, ∀ k, Optimization.IsCondContractiveCompressor
      (efvflPostStepSigma H x₀ η initComp gTilde stepComp s) ℙ (stepComp s k) 1) :
    ∀ r ≤ t, ∫ ω, totalDistortion H (efvflParam H x₀ η initComp gTilde stepComp r ω)
      (efvflSurrogate H x₀ η initComp gTilde stepComp r ω) ∂ℙ = 0 := by
  have hreg := efvflTraj_stronglyMeasurable_and_memLp hH x₀ η initComp gTilde stepComp
    hInit_meas hInit hStep_unb hStep_meas hStep_comp
  intro r hr
  induction r with
  | zero => exact integral_totalDistortion_zero_of_alpha_one H x₀ η initComp gTilde stepComp hInit
  | succ r _ =>
    have hr_lt : r < t := Nat.lt_of_succ_le hr
    have hrec := recursive_distortion_bound le_rfl hH x₀ initComp gTilde stepComp gFull
      (fun s hs ↦ (hreg s (hs.trans hr_lt.le)).1) (fun s hs ↦ (hreg s (hs.trans hr_lt.le)).2.2.1)
      (hreg r hr_lt.le).2.1 (hreg r hr_lt.le).2.2.2 (hgFull_sm r hr_lt) (hgFull_mem r hr_lt)
      (hStep_unb r hr_lt) (hStep_var r hr_lt) (hStep_meas r hr_lt) (hStep_comp r hr_lt)
      zero_lt_one
    simp only [sub_self, zero_mul, add_zero] at hrec
    exact le_antisymm hrec (integral_nonneg fun _ ↦ totalDistortion_nonneg H _ _)

/-- Parametric nonconvex stationarity convergence bound for general surrogate update fields `gFull`
with offset constant $M_{\mathrm{off}} \ge 0$ across all $\alpha \in (0, 1]$. -/
theorem efvfl_nonconvex_convergence_step
    {L H_bound M_off α η σ fStar : ℝ} {B T : ℕ}
    (hM : 0 ≤ M_off) (hα : α ∈ Set.Ioc 0 1) (hT : 1 ≤ T) (hL : 0 < L) (hη0 : 0 < η)
    (hη : η ≤
      1 / (Real.sqrt (M_off * H_bound ^ 4 * ((1 + Real.sqrt (1 - α)) / α - 1) ^ 2) * L + L))
    (hf : TauCeti.HasLipschitzGrad L f grad_f)
    (hH : ∀ k : Fin (K + 1), HasBoundedTensorDeriv (H k) (DH k) H_bound)
    (hfStar : ∀ x : ParamSpace K d, fStar ≤ f x)
    (x₀ : ParamSpace K d) (initComp : ∀ k, Ω → BlockEmbed N (E k) → BlockEmbed N (E k))
    (gTilde : ℕ → Ω → ParamSpace K d → JointEmbed K N E → ParamSpace K d)
    (stepComp : ℕ → ∀ k, Ω → BlockEmbed N (E k) → BlockEmbed N (E k))
    (gFull : ParamSpace K d → JointEmbed K N E → ParamSpace K d)
    (hoffset : ∀ x G,
      ‖gFull x G - grad_f x‖ ^ 2 ≤ M_off * H_bound ^ 2 * L ^ 2 * totalDistortion H x G)
    (hInit_meas : ∀ k, StronglyMeasurable[mΩ] (fun ω ↦ initComp k ω (H k (x₀ k))))
    (hInit : ∀ k, Optimization.IsContractiveCompressor (initComp k) ℙ α)
    (hgFull_sm : ∀ t < T, StronglyMeasurable[efvflSigma H x₀ η initComp gTilde stepComp t]
      (fun ω ↦ gFull (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω)))
    (hgFull_mem : ∀ t < T, MemLp (fun ω ↦ gFull (efvflParam H x₀ η initComp gTilde stepComp t ω)
      (efvflSurrogate H x₀ η initComp gTilde stepComp t ω)) 2 ℙ)
    (hStep_unb : ∀ t < T, IsUnbiasedUpdate ℙ (efvflSigma H x₀ η initComp gTilde stepComp t)
      (fun ω ↦ gTilde t ω (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω))
      (fun ω ↦ gFull (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω)))
    (hStep_var : ∀ t < T, HasBoundedUpdateVar ℙ (efvflSigma H x₀ η initComp gTilde stepComp t)
      (fun ω ↦ gTilde t ω (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω))
      (fun ω ↦ gFull (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω)) σ B)
    (hStep_meas : ∀ t < T, ∀ k, StronglyMeasurable[mΩ] (fun ω ↦
      stepComp t k ω (H k (efvflParam H x₀ η initComp gTilde stepComp (t + 1) ω k) -
        efvflSurrogate H x₀ η initComp gTilde stepComp t ω k)))
    (hStep_comp : ∀ t < T, ∀ k, Optimization.IsCondContractiveCompressor
      (efvflPostStepSigma H x₀ η initComp gTilde stepComp t) ℙ (stepComp t k) α) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        ∫ ω, ‖grad_f (efvflParam H x₀ η initComp gTilde stepComp t ω)‖ ^ 2 ∂ℙ ≤
      2 * (f x₀ - fStar) / (η * (T : ℝ)) +
        (1 + η * L * (M_off * H_bound ^ 4 * ((1 + Real.sqrt (1 - α)) / α - 1) ^ 2)) *
          (η * L * σ ^ 2 / (B : ℝ)) +
        ((M_off * H_bound ^ 2 * L ^ 2) / (1 - Real.sqrt (1 - α))) *
          ((∫ ω, totalDistortion H (efvflParam H x₀ η initComp gTilde stepComp 0 ω)
              (efvflSurrogate H x₀ η initComp gTilde stepComp 0 ω) ∂ℙ) / (T : ℝ)) := by
  have hreg := efvflTraj_stronglyMeasurable_and_memLp hH x₀ η initComp gTilde stepComp
    hInit_meas hInit hStep_unb hStep_meas hStep_comp
  rcases integrable_obj_and_memLp_grad_of_smooth hf (hreg T le_rfl).1 (hreg T le_rfl).2.1 with
    ⟨hfT_int, _, _⟩
  let FT := ∫ ω, f (efvflParam H x₀ η initComp gTilde stepComp T ω) ∂ℙ
  let D0 := ∫ ω, totalDistortion H (efvflParam H x₀ η initComp gTilde stepComp 0 ω)
    (efvflSurrogate H x₀ η initComp gTilde stepComp 0 ω) ∂ℙ
  let DT := ∫ ω, totalDistortion H (efvflParam H x₀ η initComp gTilde stepComp T ω)
    (efvflSurrogate H x₀ η initComp gTilde stepComp T ω) ∂ℙ
  have hfStar_le : fStar ≤ FT := by
    simpa using integral_mono_ae (integrable_const fStar) hfT_int (ae_of_all _ fun _ ↦ hfStar _)
  have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
  have hηT_pos : 0 < η * (T : ℝ) := mul_pos hη0 hT_pos
  have hobj_le : 2 * (f x₀ - FT) / (η * (T : ℝ)) ≤ 2 * (f x₀ - fStar) / (η * (T : ℝ)) :=
    div_le_div_of_nonneg_right (by linarith) hηT_pos.le
  rcases lt_or_eq_of_le hα.2 with hα_lt | rfl
  · have hα_ioo : α ∈ Set.Ioo 0 1 := ⟨hα.1, hα_lt⟩
    rcases sqrt_one_sub_pos_and_lt_one hα_ioo with ⟨_, hs1⟩
    have h1s_pos : 0 < 1 - Real.sqrt (1 - α) := sub_pos.mpr hs1
    set ρ₁ := M_off * H_bound ^ 4 * ((1 + Real.sqrt (1 - α)) / α - 1) ^ 2
    set ρ₂ := (M_off * H_bound ^ 2 * L ^ 2) / (1 - Real.sqrt (1 - α))
    set ε := optEpsNonconvex α
    set w := η * ρ₂ / 2
    have hε_pos : 0 < ε := optEpsNonconvex_pos hα_ioo
    have hν_eq : (1 - α) * (1 + ε) = Real.sqrt (1 - α) :=
      one_sub_mul_one_add_optEpsNonconvex hα_ioo
    have hν_lt : (1 - α) * (1 + ε) < 1 := hν_eq ▸ hs1
    have hρ₁_nonneg : 0 ≤ ρ₁ := by positivity
    have hρ₂_nonneg : 0 ≤ ρ₂ := div_nonneg (by positivity) h1s_pos.le
    have hw_nonneg : 0 ≤ w := by positivity
    have hw_eq : w = η * M_off * H_bound ^ 2 * L ^ 2 / (2 * (1 - Real.sqrt (1 - α))) := by
      dsimp only [w, ρ₂]; field_simp [h1s_pos.ne']
    have hsqrt_mul : Real.sqrt (ρ₁ * L ^ 2) = Real.sqrt ρ₁ * L := by
      rw [Real.sqrt_mul hρ₁_nonneg, Real.sqrt_sq hL.le]
    have hquad : (ρ₁ * L ^ 2) * η ^ 2 + L * η ≤ 1 :=
      quadratic_stepsize_bound (mul_nonneg hρ₁_nonneg (sq_nonneg L)) hL.le
        (by rw [hsqrt_mul]; positivity) hη0.le (by rwa [hsqrt_mul])
    have hw_mem : w ∈ weightSetNonconvex α ε η M_off H_bound L := by
      rw [hw_eq, ← hν_eq]
      refine lower_mem_weightSetNonconvex hα_lt hε_pos hν_lt hη0 (hH 0).pos ?_
      rw [gammaNonconvex_optEpsNonconvex M_off H_bound hα_ioo]; linarith
    rcases (mem_weightSetNonconvex_iff hα_lt hε_pos hν_lt hη0 (hH 0).pos).mp hw_mem with
      ⟨hpsi1, hpsi2⟩
    have htele := telescoped_grad_norm_sq_bound hf hH hα.2 hT hη0 hε_pos hw_nonneg hpsi1 hpsi2
      x₀ initComp gTilde stepComp gFull hoffset hInit_meas hInit hgFull_sm hgFull_mem
      hStep_unb hStep_var hStep_meas hStep_comp
    change _ ≤ 2 * (f x₀ - FT) / (η * (T : ℝ)) + 2 * w * (D0 - DT) / (η * (T : ℝ)) +
      (2 * w * (1 - α) * (1 + ε⁻¹) * H_bound ^ 2 + L) * (η * σ ^ 2 / (B : ℝ)) at htele
    have h2w_coeff : 2 * w * (1 - α) * (1 + ε⁻¹) * H_bound ^ 2 = η * L ^ 2 * ρ₁ := by
      have hgam := gammaNonconvex_optEpsNonconvex M_off H_bound hα_ioo
      rw [gammaNonconvex_apply] at hgam
      change M_off * H_bound ^ 4 * ((1 - α) * (1 + ε⁻¹) / (1 - (1 - α) * (1 + ε))) = ρ₁ at hgam
      rw [hν_eq] at hgam
      rw [hw_eq, ← hgam]
      field_simp [h1s_pos.ne', hε_pos.ne']
    have hDT_nonneg : 0 ≤ DT := integral_nonneg fun _ ↦ totalDistortion_nonneg H _ _
    have hdist_le : 2 * w * (D0 - DT) / (η * (T : ℝ)) ≤ ρ₂ * (D0 / (T : ℝ)) := by
      refine (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith : D0 - DT ≤ D0) (by positivity))
          hηT_pos.le).trans_eq ?_
      dsimp only [w]; field_simp [hη0.ne', hT_pos.ne']
    have hnoise_eq : (2 * w * (1 - α) * (1 + ε⁻¹) * H_bound ^ 2 + L) * (η * σ ^ 2 / (B : ℝ)) =
        (1 + η * L * ρ₁) * (η * L * σ ^ 2 / (B : ℝ)) := by rw [h2w_coeff]; ring
    change _ ≤ 2 * (f x₀ - fStar) / (η * (T : ℝ)) +
      (1 + η * L * ρ₁) * (η * L * σ ^ 2 / (B : ℝ)) + ρ₂ * (D0 / (T : ℝ))
    linarith
  · have hD_zero := integral_totalDistortion_eq_zero_of_alpha_one hH x₀ initComp gTilde stepComp
      gFull hInit_meas hInit hgFull_sm hgFull_mem hStep_unb hStep_var hStep_meas hStep_comp
    have h1ηL : 0 ≤ 1 - η * L := by
      have := (le_div_iff₀ hL).mp (by simpa using hη : η ≤ 1 / L); linarith
    let F : ℕ → ℝ := fun t ↦ ∫ ω, f (efvflParam H x₀ η initComp gTilde stepComp t ω) ∂ℙ
    let Gsq : ℕ → ℝ := fun t ↦ ∫ ω, ‖grad_f (efvflParam H x₀ η initComp gTilde stepComp t ω)‖ ^ 2 ∂ℙ
    have hstep : ∀ t ∈ Finset.range T,
        (η / 2) * Gsq t ≤ (F t - F (t + 1)) + η ^ 2 * L * σ ^ 2 / (2 * (B : ℝ)) := by
      intro t ht
      have ht_lt : t < T := Finset.mem_range.mp ht
      have hdesc := expected_smoothness_descent_step hf hH hη0.le x₀ initComp gTilde stepComp
        gFull hoffset (fun s hs ↦ (hreg s (hs.trans ht_lt.le)).1)
        (fun s hs ↦ (hreg s (hs.trans ht_lt.le)).2.2.1) (hreg t ht_lt.le).2.1
        (hreg t ht_lt.le).2.2.2 (hgFull_sm t ht_lt) (hgFull_mem t ht_lt)
        (hStep_unb t ht_lt) (hStep_var t ht_lt)
      rw [hD_zero t ht_lt.le, mul_zero, add_zero] at hdesc
      have hdrop : 0 ≤ (η / 2) * (1 - η * L) * ∫ ω, ‖gFull
          (efvflParam H x₀ η initComp gTilde stepComp t ω)
          (efvflSurrogate H x₀ η initComp gTilde stepComp t ω)‖ ^ 2 ∂ℙ := by positivity
      linarith
    have hsum := Finset.sum_le_sum hstep
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_range_sub' F T,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, show F 0 = f x₀ by simp [F]] at hsum
    rcases hasBoundedUpdateVar_iff.mp (hStep_var 0 (by omega)) with ⟨_, hB1, _⟩
    have hB_ne : (B : ℝ) ≠ 0 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 2 / (η * (T : ℝ)) by positivity)
    have hlhs : (2 / (η * (T : ℝ))) * ((η / 2) * ∑ t ∈ Finset.range T, Gsq t) =
        (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, Gsq t := by field_simp [hη0.ne', hT_pos.ne']
    have hrhs : (2 / (η * (T : ℝ))) *
        ((f x₀ - F T) + (T : ℝ) * (η ^ 2 * L * σ ^ 2 / (2 * (B : ℝ)))) =
        2 * (f x₀ - FT) / (η * (T : ℝ)) + η * L * σ ^ 2 / (B : ℝ) := by
      change (2 / (η * (T : ℝ))) *
        ((f x₀ - FT) + (T : ℝ) * (η ^ 2 * L * σ ^ 2 / (2 * (B : ℝ)))) = _
      field_simp [hη0.ne', hT_pos.ne', hB_ne]
    change _ ≤ _ + _ + _ * (D0 / (T : ℝ))
    have hD0_zero : D0 = 0 := hD_zero 0 (Nat.zero_le T)
    rw [hD0_zero]
    simp only [sub_self, Real.sqrt_zero, add_zero, div_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, zero_div, one_mul]
    linarith

end PotentialTelescoping

/-! ### Main nonconvex convergence theorems and corollaries -/

section MainTheorems

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {K N : ℕ} {d E : Fin (K + 1) → ℕ}
  {ℙ : Measure[mΩ] Ω} [IsProbabilityMeasure ℙ]
  {f : ParamSpace K d → ℝ} {grad_f : ParamSpace K d → ParamSpace K d}
  {Φ : JointEmbed K N E → ℝ} {grad_Φ : JointEmbed K N E → JointEmbed K N E}
  {H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k)}
  {DH : ∀ k : Fin (K + 1), ParamBlock (d k) → (ParamBlock (d k) →L[ℝ] BlockEmbed N (E k))}

private lemma exists_lt_le_of_avg_le {T : ℕ} (hT : 1 ≤ T) {a : ℕ → ℝ} {Bnd : ℝ}
    (havg : (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, a t ≤ Bnd) :
    ∃ tOut < T, a tOut ≤ Bnd := by
  rcases Finset.exists_min_image (Finset.range T) a (Finset.nonempty_range_iff.mpr (by omega))
    with ⟨tOut, htOut_mem, htOut_min⟩
  refine ⟨tOut, Finset.mem_range.mp htOut_mem, ?_⟩
  have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
  have hsum_ge : (T : ℝ) * a tOut ≤ ∑ t ∈ Finset.range T, a t := by
    calc
      (T : ℝ) * a tOut = ∑ _t ∈ Finset.range T, a tOut := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ t ∈ Finset.range T, a t := Finset.sum_le_sum fun t ht ↦ htOut_min t ht
  have hmul := mul_le_mul_of_nonneg_left havg hT_pos.le
  have hlhs : (T : ℝ) * ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, a t) =
      ∑ t ∈ Finset.range T, a t := by field_simp [hT_pos.ne']
  exact le_of_mul_le_mul_left (by linarith) hT_pos

/-- Nonconvex stationarity convergence guarantee for public-label EF-VFL across all contractive
parameters $\alpha \in (0, 1]$ and stepsizes
$0 < \eta \le (\sqrt{\rho_{\alpha 1}} L + L)^{-1}$. -/
theorem efvfl_nonconvex_convergence
    {L H_bound α η σ fStar : ℝ} {B T : ℕ}
    (hα : α ∈ Set.Ioc 0 1) (hT : 1 ≤ T) (hL : 0 < L) (hη0 : 0 < η)
    (hη : η ≤ 1 / (Real.sqrt (rhoAlpha1 K H_bound α) * L + L))
    (hf : TauCeti.HasLipschitzGrad L f grad_f) (hΦ : TauCeti.HasLipschitzGrad L Φ grad_Φ)
    (hH : ∀ k : Fin (K + 1), HasBoundedTensorDeriv (H k) (DH k) H_bound)
    (hf_eq : f = fun z ↦ Φ (jointMap H z)) (hfStar : ∀ x : ParamSpace K d, fStar ≤ f x)
    (x₀ : ParamSpace K d) (initComp : ∀ k, Ω → BlockEmbed N (E k) → BlockEmbed N (E k))
    (gTilde : ℕ → Ω → ParamSpace K d → JointEmbed K N E → ParamSpace K d)
    (stepComp : ℕ → ∀ k, Ω → BlockEmbed N (E k) → BlockEmbed N (E k))
    (hInit_meas : ∀ k, StronglyMeasurable[mΩ] (fun ω ↦ initComp k ω (H k (x₀ k))))
    (hInit : ∀ k, Optimization.IsContractiveCompressor (initComp k) ℙ α)
    (hStep_unb : ∀ t < T, IsUnbiasedUpdate ℙ (efvflSigma H x₀ η initComp gTilde stepComp t)
      (fun ω ↦ gTilde t ω (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω))
      (fun ω ↦ surrogateGrad H DH grad_Φ (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω)))
    (hStep_var : ∀ t < T, HasBoundedUpdateVar ℙ (efvflSigma H x₀ η initComp gTilde stepComp t)
      (fun ω ↦ gTilde t ω (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω))
      (fun ω ↦ surrogateGrad H DH grad_Φ (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω)) σ B)
    (hStep_meas : ∀ t < T, ∀ k, StronglyMeasurable[mΩ] (fun ω ↦
      stepComp t k ω (H k (efvflParam H x₀ η initComp gTilde stepComp (t + 1) ω k) -
        efvflSurrogate H x₀ η initComp gTilde stepComp t ω k)))
    (hStep_comp : ∀ t < T, ∀ k, Optimization.IsCondContractiveCompressor
      (efvflPostStepSigma H x₀ η initComp gTilde stepComp t) ℙ (stepComp t k) α) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        ∫ ω, ‖grad_f (efvflParam H x₀ η initComp gTilde stepComp t ω)‖ ^ 2 ∂ℙ ≤
      2 * (f x₀ - fStar) / (η * (T : ℝ)) +
        (1 + η * L * rhoAlpha1 K H_bound α) * (η * L * σ ^ 2 / (B : ℝ)) +
        rhoAlpha2 K H_bound L α *
          ((∫ ω, totalDistortion H (efvflParam H x₀ η initComp gTilde stepComp 0 ω)
              (efvflSurrogate H x₀ η initComp gTilde stepComp 0 ω) ∂ℙ) / (T : ℝ)) := by
  have hreg := efvflTraj_stronglyMeasurable_and_memLp hH x₀ η initComp gTilde stepComp
    hInit_meas hInit hStep_unb hStep_meas hStep_comp
  rw [rhoAlpha1_apply] at hη ⊢
  rw [rhoAlpha2_apply]
  refine efvfl_nonconvex_convergence_step (Nat.cast_nonneg K) hα hT hL hη0 hη hf hH hfStar
    x₀ initComp gTilde stepComp (surrogateGrad H DH grad_Φ) (fun x G ↦ ?_) hInit_meas hInit
    (fun t _ ↦ stronglyMeasurable_surrogateGrad_comp hΦ hH
      (stronglyMeasurable_efvflParam_sigma H x₀ η initComp gTilde stepComp le_rfl)
      (stronglyMeasurable_efvflSurrogate_sigma H x₀ η initComp gTilde stepComp le_rfl))
    (fun t ht ↦ memLp_surrogateGrad_comp hΦ hH
      (hreg t ht.le).1 (hreg t ht.le).2.1 (hreg t ht.le).2.2.1 (hreg t ht.le).2.2.2)
    hStep_unb hStep_var hStep_meas hStep_comp
  rw [grad_eq_exactGrad_of_comp hf hΦ hH hf_eq x]
  exact surrogate_offset_bound hΦ hH x G

/-- Separate-smoothness-constant form of `efvfl_nonconvex_convergence` when $f$ is $L_f$-smooth,
$\Phi$ is $L_\Phi$-smooth, and $L = \max(L_f, L_\Phi)$. -/
theorem efvfl_nonconvex_convergence_max
    {L_f L_Φ H_bound α η σ fStar : ℝ} {B T : ℕ}
    (hα : α ∈ Set.Ioc 0 1) (hT : 1 ≤ T) (hLf : 0 < L_f) (hLΦ : 0 < L_Φ) (hη0 : 0 < η)
    (hη : η ≤ 1 / (Real.sqrt (rhoAlpha1 K H_bound α) * max L_f L_Φ + max L_f L_Φ))
    (hf : TauCeti.HasLipschitzGrad L_f f grad_f) (hΦ : TauCeti.HasLipschitzGrad L_Φ Φ grad_Φ)
    (hH : ∀ k : Fin (K + 1), HasBoundedTensorDeriv (H k) (DH k) H_bound)
    (hf_eq : f = fun z ↦ Φ (jointMap H z)) (hfStar : ∀ x : ParamSpace K d, fStar ≤ f x)
    (x₀ : ParamSpace K d) (initComp : ∀ k, Ω → BlockEmbed N (E k) → BlockEmbed N (E k))
    (gTilde : ℕ → Ω → ParamSpace K d → JointEmbed K N E → ParamSpace K d)
    (stepComp : ℕ → ∀ k, Ω → BlockEmbed N (E k) → BlockEmbed N (E k))
    (hInit_meas : ∀ k, StronglyMeasurable[mΩ] (fun ω ↦ initComp k ω (H k (x₀ k))))
    (hInit : ∀ k, Optimization.IsContractiveCompressor (initComp k) ℙ α)
    (hStep_unb : ∀ t < T, IsUnbiasedUpdate ℙ (efvflSigma H x₀ η initComp gTilde stepComp t)
      (fun ω ↦ gTilde t ω (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω))
      (fun ω ↦ surrogateGrad H DH grad_Φ (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω)))
    (hStep_var : ∀ t < T, HasBoundedUpdateVar ℙ (efvflSigma H x₀ η initComp gTilde stepComp t)
      (fun ω ↦ gTilde t ω (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω))
      (fun ω ↦ surrogateGrad H DH grad_Φ (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω)) σ B)
    (hStep_meas : ∀ t < T, ∀ k, StronglyMeasurable[mΩ] (fun ω ↦
      stepComp t k ω (H k (efvflParam H x₀ η initComp gTilde stepComp (t + 1) ω k) -
        efvflSurrogate H x₀ η initComp gTilde stepComp t ω k)))
    (hStep_comp : ∀ t < T, ∀ k, Optimization.IsCondContractiveCompressor
      (efvflPostStepSigma H x₀ η initComp gTilde stepComp t) ℙ (stepComp t k) α) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        ∫ ω, ‖grad_f (efvflParam H x₀ η initComp gTilde stepComp t ω)‖ ^ 2 ∂ℙ ≤
      2 * (f x₀ - fStar) / (η * (T : ℝ)) +
        (1 + η * max L_f L_Φ * rhoAlpha1 K H_bound α) * (η * max L_f L_Φ * σ ^ 2 / (B : ℝ)) +
        rhoAlpha2 K H_bound (max L_f L_Φ) α *
          ((∫ ω, totalDistortion H (efvflParam H x₀ η initComp gTilde stepComp 0 ω)
              (efvflSurrogate H x₀ η initComp gTilde stepComp 0 ω) ∂ℙ) / (T : ℝ)) :=
  efvfl_nonconvex_convergence hα hT
    ((half_pos (add_pos hLf hLΦ)).trans_le
      (by linarith [le_max_left L_f L_Φ, le_max_right L_f L_Φ]))
    hη0 hη (hf.mono (le_max_left L_f L_Φ)) (hΦ.mono (le_max_right L_f L_Φ))
    hH hf_eq hfStar x₀ initComp gTilde stepComp hInit_meas hInit
    hStep_unb hStep_var hStep_meas hStep_comp

/-- Infimum-suboptimality form of `efvfl_nonconvex_convergence` under `BddBelow (Set.range f)`
with `fStar = sInf (Set.range f)`. -/
theorem efvfl_nonconvex_convergence_sInf
    {L H_bound α η σ : ℝ} {B T : ℕ}
    (hα : α ∈ Set.Ioc 0 1) (hT : 1 ≤ T) (hL : 0 < L) (hη0 : 0 < η)
    (hη : η ≤ 1 / (Real.sqrt (rhoAlpha1 K H_bound α) * L + L))
    (hf : TauCeti.HasLipschitzGrad L f grad_f) (hΦ : TauCeti.HasLipschitzGrad L Φ grad_Φ)
    (hH : ∀ k : Fin (K + 1), HasBoundedTensorDeriv (H k) (DH k) H_bound)
    (hf_eq : f = fun z ↦ Φ (jointMap H z)) (hf_bdd : BddBelow (Set.range f))
    (x₀ : ParamSpace K d) (initComp : ∀ k, Ω → BlockEmbed N (E k) → BlockEmbed N (E k))
    (gTilde : ℕ → Ω → ParamSpace K d → JointEmbed K N E → ParamSpace K d)
    (stepComp : ℕ → ∀ k, Ω → BlockEmbed N (E k) → BlockEmbed N (E k))
    (hInit_meas : ∀ k, StronglyMeasurable[mΩ] (fun ω ↦ initComp k ω (H k (x₀ k))))
    (hInit : ∀ k, Optimization.IsContractiveCompressor (initComp k) ℙ α)
    (hStep_unb : ∀ t < T, IsUnbiasedUpdate ℙ (efvflSigma H x₀ η initComp gTilde stepComp t)
      (fun ω ↦ gTilde t ω (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω))
      (fun ω ↦ surrogateGrad H DH grad_Φ (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω)))
    (hStep_var : ∀ t < T, HasBoundedUpdateVar ℙ (efvflSigma H x₀ η initComp gTilde stepComp t)
      (fun ω ↦ gTilde t ω (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω))
      (fun ω ↦ surrogateGrad H DH grad_Φ (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω)) σ B)
    (hStep_meas : ∀ t < T, ∀ k, StronglyMeasurable[mΩ] (fun ω ↦
      stepComp t k ω (H k (efvflParam H x₀ η initComp gTilde stepComp (t + 1) ω k) -
        efvflSurrogate H x₀ η initComp gTilde stepComp t ω k)))
    (hStep_comp : ∀ t < T, ∀ k, Optimization.IsCondContractiveCompressor
      (efvflPostStepSigma H x₀ η initComp gTilde stepComp t) ℙ (stepComp t k) α) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        ∫ ω, ‖grad_f (efvflParam H x₀ η initComp gTilde stepComp t ω)‖ ^ 2 ∂ℙ ≤
      2 * (f x₀ - sInf (Set.range f)) / (η * (T : ℝ)) +
        (1 + η * L * rhoAlpha1 K H_bound α) * (η * L * σ ^ 2 / (B : ℝ)) +
        rhoAlpha2 K H_bound L α *
          ((∫ ω, totalDistortion H (efvflParam H x₀ η initComp gTilde stepComp 0 ω)
              (efvflSurrogate H x₀ η initComp gTilde stepComp 0 ω) ∂ℙ) / (T : ℝ)) :=
  efvfl_nonconvex_convergence hα hT hL hη0 hη hf hΦ hH hf_eq
    (fun x ↦ csInf_le hf_bdd (Set.mem_range_self x))
    x₀ initComp gTilde stepComp hInit_meas hInit hStep_unb hStep_var hStep_meas hStep_comp

/-- Uncompressed-initialization corollary: transmitting uncompressed representations at $t = 0$
(`initComp` contractive with parameter $1$) eliminates the $\rho_{\alpha 2} \mathbb{E} D^{(0)} / T$
term completely. -/
theorem efvfl_nonconvex_uncompressed_init
    {L H_bound α η σ fStar : ℝ} {B T : ℕ}
    (hα : α ∈ Set.Ioc 0 1) (hT : 1 ≤ T) (hL : 0 < L) (hη0 : 0 < η)
    (hη : η ≤ 1 / (Real.sqrt (rhoAlpha1 K H_bound α) * L + L))
    (hf : TauCeti.HasLipschitzGrad L f grad_f) (hΦ : TauCeti.HasLipschitzGrad L Φ grad_Φ)
    (hH : ∀ k : Fin (K + 1), HasBoundedTensorDeriv (H k) (DH k) H_bound)
    (hf_eq : f = fun z ↦ Φ (jointMap H z)) (hfStar : ∀ x : ParamSpace K d, fStar ≤ f x)
    (x₀ : ParamSpace K d) (initComp : ∀ k, Ω → BlockEmbed N (E k) → BlockEmbed N (E k))
    (gTilde : ℕ → Ω → ParamSpace K d → JointEmbed K N E → ParamSpace K d)
    (stepComp : ℕ → ∀ k, Ω → BlockEmbed N (E k) → BlockEmbed N (E k))
    (hInit_meas : ∀ k, StronglyMeasurable[mΩ] (fun ω ↦ initComp k ω (H k (x₀ k))))
    (hInit : ∀ k, Optimization.IsContractiveCompressor (initComp k) ℙ 1)
    (hStep_unb : ∀ t < T, IsUnbiasedUpdate ℙ (efvflSigma H x₀ η initComp gTilde stepComp t)
      (fun ω ↦ gTilde t ω (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω))
      (fun ω ↦ surrogateGrad H DH grad_Φ (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω)))
    (hStep_var : ∀ t < T, HasBoundedUpdateVar ℙ (efvflSigma H x₀ η initComp gTilde stepComp t)
      (fun ω ↦ gTilde t ω (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω))
      (fun ω ↦ surrogateGrad H DH grad_Φ (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω)) σ B)
    (hStep_meas : ∀ t < T, ∀ k, StronglyMeasurable[mΩ] (fun ω ↦
      stepComp t k ω (H k (efvflParam H x₀ η initComp gTilde stepComp (t + 1) ω k) -
        efvflSurrogate H x₀ η initComp gTilde stepComp t ω k)))
    (hStep_comp : ∀ t < T, ∀ k, Optimization.IsCondContractiveCompressor
      (efvflPostStepSigma H x₀ η initComp gTilde stepComp t) ℙ (stepComp t k) α) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        ∫ ω, ‖grad_f (efvflParam H x₀ η initComp gTilde stepComp t ω)‖ ^ 2 ∂ℙ ≤
      2 * (f x₀ - fStar) / (η * (T : ℝ)) +
        (1 + η * L * rhoAlpha1 K H_bound α) * (η * L * σ ^ 2 / (B : ℝ)) := by
  have hmain := efvfl_nonconvex_convergence hα hT hL hη0 hη hf hΦ hH hf_eq hfStar
    x₀ initComp gTilde stepComp hInit_meas (fun k ↦ (hInit k).mono hα.2)
    hStep_unb hStep_var hStep_meas hStep_comp
  rwa [integral_totalDistortion_zero_of_alpha_one H x₀ η initComp gTilde stepComp hInit,
    zero_div, mul_zero, add_zero] at hmain

/-- Uncompressed recovery ($\alpha = 1$): for any stepsize $\eta \in (0, 1 / L]$, EF-VFL recovers
$\frac{1}{T} \sum_{t=0}^{T-1} \mathbb{E}\|\nabla f(\bm{x}^t)\|^2 \le
\frac{2(f(\bm{x}^0) - f^\star)}{\eta T} + \frac{\eta L \sigma^2}{B}$. -/
theorem efvfl_nonconvex_uncompressed
    {L H_bound η σ fStar : ℝ} {B T : ℕ}
    (hT : 1 ≤ T) (hL : 0 < L) (hη0 : 0 < η) (hη : η ≤ 1 / L)
    (hf : TauCeti.HasLipschitzGrad L f grad_f) (hΦ : TauCeti.HasLipschitzGrad L Φ grad_Φ)
    (hH : ∀ k : Fin (K + 1), HasBoundedTensorDeriv (H k) (DH k) H_bound)
    (hf_eq : f = fun z ↦ Φ (jointMap H z)) (hfStar : ∀ x : ParamSpace K d, fStar ≤ f x)
    (x₀ : ParamSpace K d) (initComp : ∀ k, Ω → BlockEmbed N (E k) → BlockEmbed N (E k))
    (gTilde : ℕ → Ω → ParamSpace K d → JointEmbed K N E → ParamSpace K d)
    (stepComp : ℕ → ∀ k, Ω → BlockEmbed N (E k) → BlockEmbed N (E k))
    (hInit_meas : ∀ k, StronglyMeasurable[mΩ] (fun ω ↦ initComp k ω (H k (x₀ k))))
    (hInit : ∀ k, Optimization.IsContractiveCompressor (initComp k) ℙ 1)
    (hStep_unb : ∀ t < T, IsUnbiasedUpdate ℙ (efvflSigma H x₀ η initComp gTilde stepComp t)
      (fun ω ↦ gTilde t ω (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω))
      (fun ω ↦ surrogateGrad H DH grad_Φ (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω)))
    (hStep_var : ∀ t < T, HasBoundedUpdateVar ℙ (efvflSigma H x₀ η initComp gTilde stepComp t)
      (fun ω ↦ gTilde t ω (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω))
      (fun ω ↦ surrogateGrad H DH grad_Φ (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω)) σ B)
    (hStep_meas : ∀ t < T, ∀ k, StronglyMeasurable[mΩ] (fun ω ↦
      stepComp t k ω (H k (efvflParam H x₀ η initComp gTilde stepComp (t + 1) ω k) -
        efvflSurrogate H x₀ η initComp gTilde stepComp t ω k)))
    (hStep_comp : ∀ t < T, ∀ k, Optimization.IsCondContractiveCompressor
      (efvflPostStepSigma H x₀ η initComp gTilde stepComp t) ℙ (stepComp t k) 1) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        ∫ ω, ‖grad_f (efvflParam H x₀ η initComp gTilde stepComp t ω)‖ ^ 2 ∂ℙ ≤
      2 * (f x₀ - fStar) / (η * (T : ℝ)) + η * L * σ ^ 2 / (B : ℝ) := by
  simpa [rhoAlpha1_one] using efvfl_nonconvex_uncompressed_init ⟨zero_lt_one, le_rfl⟩ hT hL hη0
    (by simpa [rhoAlpha1_one] using hη) hf hΦ hH hf_eq hfStar
    x₀ initComp gTilde stepComp hInit_meas hInit hStep_unb hStep_var hStep_meas hStep_comp

/-- Uncompressed recovery at an output iterate ($\alpha = 1$, $\eta \in (0, 1 / L]$): there
exists $t_{\mathrm{out}} < T$ such that
$\mathbb{E}\|\nabla f(\bm{x}^{t_{\mathrm{out}}})\|^2 \le
\frac{2(f(\bm{x}^0) - f^\star)}{\eta T} + \frac{\eta L \sigma^2}{B}$. -/
theorem efvfl_nonconvex_uncompressed_exists_out
    {L H_bound η σ fStar : ℝ} {B T : ℕ}
    (hT : 1 ≤ T) (hL : 0 < L) (hη0 : 0 < η) (hη : η ≤ 1 / L)
    (hf : TauCeti.HasLipschitzGrad L f grad_f) (hΦ : TauCeti.HasLipschitzGrad L Φ grad_Φ)
    (hH : ∀ k : Fin (K + 1), HasBoundedTensorDeriv (H k) (DH k) H_bound)
    (hf_eq : f = fun z ↦ Φ (jointMap H z)) (hfStar : ∀ x : ParamSpace K d, fStar ≤ f x)
    (x₀ : ParamSpace K d) (initComp : ∀ k, Ω → BlockEmbed N (E k) → BlockEmbed N (E k))
    (gTilde : ℕ → Ω → ParamSpace K d → JointEmbed K N E → ParamSpace K d)
    (stepComp : ℕ → ∀ k, Ω → BlockEmbed N (E k) → BlockEmbed N (E k))
    (hInit_meas : ∀ k, StronglyMeasurable[mΩ] (fun ω ↦ initComp k ω (H k (x₀ k))))
    (hInit : ∀ k, Optimization.IsContractiveCompressor (initComp k) ℙ 1)
    (hStep_unb : ∀ t < T, IsUnbiasedUpdate ℙ (efvflSigma H x₀ η initComp gTilde stepComp t)
      (fun ω ↦ gTilde t ω (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω))
      (fun ω ↦ surrogateGrad H DH grad_Φ (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω)))
    (hStep_var : ∀ t < T, HasBoundedUpdateVar ℙ (efvflSigma H x₀ η initComp gTilde stepComp t)
      (fun ω ↦ gTilde t ω (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω))
      (fun ω ↦ surrogateGrad H DH grad_Φ (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω)) σ B)
    (hStep_meas : ∀ t < T, ∀ k, StronglyMeasurable[mΩ] (fun ω ↦
      stepComp t k ω (H k (efvflParam H x₀ η initComp gTilde stepComp (t + 1) ω k) -
        efvflSurrogate H x₀ η initComp gTilde stepComp t ω k)))
    (hStep_comp : ∀ t < T, ∀ k, Optimization.IsCondContractiveCompressor
      (efvflPostStepSigma H x₀ η initComp gTilde stepComp t) ℙ (stepComp t k) 1) :
    ∃ tOut < T,
      ∫ ω, ‖grad_f (efvflParam H x₀ η initComp gTilde stepComp tOut ω)‖ ^ 2 ∂ℙ ≤
        2 * (f x₀ - fStar) / (η * (T : ℝ)) + η * L * σ ^ 2 / (B : ℝ) :=
  exists_lt_le_of_avg_le hT
    (efvfl_nonconvex_uncompressed hT hL hη0 hη hf hΦ hH hf_eq hfStar
      x₀ initComp gTilde stepComp hInit_meas hInit hStep_unb hStep_var hStep_meas hStep_comp)

/-- Existence of an output iterate $t_{\mathrm{out}} < T$ whose expected squared gradient norm
achieves the public-label EF-VFL nonconvex convergence bound. -/
theorem efvfl_nonconvex_exists_out
    {L H_bound α η σ fStar : ℝ} {B T : ℕ}
    (hα : α ∈ Set.Ioc 0 1) (hT : 1 ≤ T) (hL : 0 < L) (hη0 : 0 < η)
    (hη : η ≤ 1 / (Real.sqrt (rhoAlpha1 K H_bound α) * L + L))
    (hf : TauCeti.HasLipschitzGrad L f grad_f) (hΦ : TauCeti.HasLipschitzGrad L Φ grad_Φ)
    (hH : ∀ k : Fin (K + 1), HasBoundedTensorDeriv (H k) (DH k) H_bound)
    (hf_eq : f = fun z ↦ Φ (jointMap H z)) (hfStar : ∀ x : ParamSpace K d, fStar ≤ f x)
    (x₀ : ParamSpace K d) (initComp : ∀ k, Ω → BlockEmbed N (E k) → BlockEmbed N (E k))
    (gTilde : ℕ → Ω → ParamSpace K d → JointEmbed K N E → ParamSpace K d)
    (stepComp : ℕ → ∀ k, Ω → BlockEmbed N (E k) → BlockEmbed N (E k))
    (hInit_meas : ∀ k, StronglyMeasurable[mΩ] (fun ω ↦ initComp k ω (H k (x₀ k))))
    (hInit : ∀ k, Optimization.IsContractiveCompressor (initComp k) ℙ α)
    (hStep_unb : ∀ t < T, IsUnbiasedUpdate ℙ (efvflSigma H x₀ η initComp gTilde stepComp t)
      (fun ω ↦ gTilde t ω (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω))
      (fun ω ↦ surrogateGrad H DH grad_Φ (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω)))
    (hStep_var : ∀ t < T, HasBoundedUpdateVar ℙ (efvflSigma H x₀ η initComp gTilde stepComp t)
      (fun ω ↦ gTilde t ω (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω))
      (fun ω ↦ surrogateGrad H DH grad_Φ (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω)) σ B)
    (hStep_meas : ∀ t < T, ∀ k, StronglyMeasurable[mΩ] (fun ω ↦
      stepComp t k ω (H k (efvflParam H x₀ η initComp gTilde stepComp (t + 1) ω k) -
        efvflSurrogate H x₀ η initComp gTilde stepComp t ω k)))
    (hStep_comp : ∀ t < T, ∀ k, Optimization.IsCondContractiveCompressor
      (efvflPostStepSigma H x₀ η initComp gTilde stepComp t) ℙ (stepComp t k) α) :
    ∃ tOut < T,
      ∫ ω, ‖grad_f (efvflParam H x₀ η initComp gTilde stepComp tOut ω)‖ ^ 2 ∂ℙ ≤
        2 * (f x₀ - fStar) / (η * (T : ℝ)) +
          (1 + η * L * rhoAlpha1 K H_bound α) * (η * L * σ ^ 2 / (B : ℝ)) +
          rhoAlpha2 K H_bound L α *
            ((∫ ω, totalDistortion H (efvflParam H x₀ η initComp gTilde stepComp 0 ω)
                (efvflSurrogate H x₀ η initComp gTilde stepComp 0 ω) ∂ℙ) / (T : ℝ)) :=
  exists_lt_le_of_avg_le hT
    (efvfl_nonconvex_convergence hα hT hL hη0 hη hf hΦ hH hf_eq hfStar
      x₀ initComp gTilde stepComp hInit_meas hInit hStep_unb hStep_var hStep_meas hStep_comp)

/-- Uncompressed full-batch gradient-descent recovery ($\alpha = 1$, $\sigma = 0$,
$\eta \in (0, 1 / L]$): both the average squared gradient norm and an output iterate
$t_{\mathrm{out}} < T$ are bounded by $\frac{2(f(\bm{x}^0) - f^\star)}{\eta T}$. -/
theorem efvfl_nonconvex_uncompressed_fullbatch
    {L H_bound η fStar : ℝ} {B T : ℕ}
    (hT : 1 ≤ T) (hL : 0 < L) (hη0 : 0 < η) (hη : η ≤ 1 / L)
    (hf : TauCeti.HasLipschitzGrad L f grad_f) (hΦ : TauCeti.HasLipschitzGrad L Φ grad_Φ)
    (hH : ∀ k : Fin (K + 1), HasBoundedTensorDeriv (H k) (DH k) H_bound)
    (hf_eq : f = fun z ↦ Φ (jointMap H z)) (hfStar : ∀ x : ParamSpace K d, fStar ≤ f x)
    (x₀ : ParamSpace K d) (initComp : ∀ k, Ω → BlockEmbed N (E k) → BlockEmbed N (E k))
    (gTilde : ℕ → Ω → ParamSpace K d → JointEmbed K N E → ParamSpace K d)
    (stepComp : ℕ → ∀ k, Ω → BlockEmbed N (E k) → BlockEmbed N (E k))
    (hInit_meas : ∀ k, StronglyMeasurable[mΩ] (fun ω ↦ initComp k ω (H k (x₀ k))))
    (hInit : ∀ k, Optimization.IsContractiveCompressor (initComp k) ℙ 1)
    (hStep_unb : ∀ t < T, IsUnbiasedUpdate ℙ (efvflSigma H x₀ η initComp gTilde stepComp t)
      (fun ω ↦ gTilde t ω (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω))
      (fun ω ↦ surrogateGrad H DH grad_Φ (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω)))
    (hStep_var : ∀ t < T, HasBoundedUpdateVar ℙ (efvflSigma H x₀ η initComp gTilde stepComp t)
      (fun ω ↦ gTilde t ω (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω))
      (fun ω ↦ surrogateGrad H DH grad_Φ (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω)) 0 B)
    (hStep_meas : ∀ t < T, ∀ k, StronglyMeasurable[mΩ] (fun ω ↦
      stepComp t k ω (H k (efvflParam H x₀ η initComp gTilde stepComp (t + 1) ω k) -
        efvflSurrogate H x₀ η initComp gTilde stepComp t ω k)))
    (hStep_comp : ∀ t < T, ∀ k, Optimization.IsCondContractiveCompressor
      (efvflPostStepSigma H x₀ η initComp gTilde stepComp t) ℙ (stepComp t k) 1) :
    ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        ∫ ω, ‖grad_f (efvflParam H x₀ η initComp gTilde stepComp t ω)‖ ^ 2 ∂ℙ ≤
      2 * (f x₀ - fStar) / (η * (T : ℝ))) ∧
      ∃ tOut < T, ∫ ω, ‖grad_f (efvflParam H x₀ η initComp gTilde stepComp tOut ω)‖ ^ 2 ∂ℙ ≤
        2 * (f x₀ - fStar) / (η * (T : ℝ)) := by
  have havg : (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
      ∫ ω, ‖grad_f (efvflParam H x₀ η initComp gTilde stepComp t ω)‖ ^ 2 ∂ℙ ≤
      2 * (f x₀ - fStar) / (η * (T : ℝ)) := by
    simpa using efvfl_nonconvex_uncompressed hT hL hη0 hη hf hΦ hH hf_eq hfStar
      x₀ initComp gTilde stepComp hInit_meas hInit hStep_unb hStep_var hStep_meas hStep_comp
  exact ⟨havg, exists_lt_le_of_avg_le hT havg⟩

/-- Mini-batch and horizon complexity bound: for any target accuracy $\delta > 0$, choosing
$B = \Omega(\sigma^2 / \delta)$ and $T = \mathcal{O}(1 / \delta)$ guarantees
$\frac{1}{T} \sum_{t=0}^{T-1} \mathbb{E}\|\nabla f(\bm{x}^t)\|^2 \le \delta$. -/
theorem efvfl_nonconvex_iteration_complexity
    {L H_bound α η σ fStar δ : ℝ} {B T : ℕ}
    (hα : α ∈ Set.Ioc 0 1) (hT : 1 ≤ T) (hL : 0 < L) (hη0 : 0 < η)
    (hη : η ≤ 1 / (Real.sqrt (rhoAlpha1 K H_bound α) * L + L)) (hδ : 0 < δ)
    (hf : TauCeti.HasLipschitzGrad L f grad_f) (hΦ : TauCeti.HasLipschitzGrad L Φ grad_Φ)
    (hH : ∀ k : Fin (K + 1), HasBoundedTensorDeriv (H k) (DH k) H_bound)
    (hf_eq : f = fun z ↦ Φ (jointMap H z)) (hfStar : ∀ x : ParamSpace K d, fStar ≤ f x)
    (x₀ : ParamSpace K d) (initComp : ∀ k, Ω → BlockEmbed N (E k) → BlockEmbed N (E k))
    (gTilde : ℕ → Ω → ParamSpace K d → JointEmbed K N E → ParamSpace K d)
    (stepComp : ℕ → ∀ k, Ω → BlockEmbed N (E k) → BlockEmbed N (E k))
    (hB_large : 3 * (1 + η * L * rhoAlpha1 K H_bound α) * η * L * σ ^ 2 / δ ≤ (B : ℝ))
    (hT_obj : 6 * (f x₀ - fStar) / (η * δ) ≤ (T : ℝ))
    (hT_dist : 3 * rhoAlpha2 K H_bound L α *
      (∫ ω, totalDistortion H (efvflParam H x₀ η initComp gTilde stepComp 0 ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp 0 ω) ∂ℙ) / δ ≤ (T : ℝ))
    (hInit_meas : ∀ k, StronglyMeasurable[mΩ] (fun ω ↦ initComp k ω (H k (x₀ k))))
    (hInit : ∀ k, Optimization.IsContractiveCompressor (initComp k) ℙ α)
    (hStep_unb : ∀ t < T, IsUnbiasedUpdate ℙ (efvflSigma H x₀ η initComp gTilde stepComp t)
      (fun ω ↦ gTilde t ω (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω))
      (fun ω ↦ surrogateGrad H DH grad_Φ (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω)))
    (hStep_var : ∀ t < T, HasBoundedUpdateVar ℙ (efvflSigma H x₀ η initComp gTilde stepComp t)
      (fun ω ↦ gTilde t ω (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω))
      (fun ω ↦ surrogateGrad H DH grad_Φ (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω)) σ B)
    (hStep_meas : ∀ t < T, ∀ k, StronglyMeasurable[mΩ] (fun ω ↦
      stepComp t k ω (H k (efvflParam H x₀ η initComp gTilde stepComp (t + 1) ω k) -
        efvflSurrogate H x₀ η initComp gTilde stepComp t ω k)))
    (hStep_comp : ∀ t < T, ∀ k, Optimization.IsCondContractiveCompressor
      (efvflPostStepSigma H x₀ η initComp gTilde stepComp t) ℙ (stepComp t k) α) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
      ∫ ω, ‖grad_f (efvflParam H x₀ η initComp gTilde stepComp t ω)‖ ^ 2 ∂ℙ ≤ δ := by
  have hmain := efvfl_nonconvex_convergence hα hT hL hη0 hη hf hΦ hH hf_eq hfStar
    x₀ initComp gTilde stepComp hInit_meas hInit hStep_unb hStep_var hStep_meas hStep_comp
  rcases hasBoundedUpdateVar_iff.mp (hStep_var 0 (by omega)) with ⟨_, hB1, _⟩
  have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
  have hB_pos : (0 : ℝ) < (B : ℝ) := by positivity
  have hηT_pos : 0 < η * (T : ℝ) := mul_pos hη0 hT_pos
  have hηδ_pos : 0 < η * δ := mul_pos hη0 hδ
  have ht1 : 2 * (f x₀ - fStar) / (η * (T : ℝ)) ≤ δ / 3 := by
    rw [div_le_div_iff₀ hηT_pos (by positivity)]
    have hmul := (div_le_iff₀ hηδ_pos).mp hT_obj
    linarith [show (T : ℝ) * (η * δ) = δ * (η * (T : ℝ)) by ring]
  have ht2 : (1 + η * L * rhoAlpha1 K H_bound α) * (η * L * σ ^ 2 / (B : ℝ)) ≤ δ / 3 := by
    rw [mul_div_assoc', div_le_div_iff₀ hB_pos (by positivity)]
    have hmul := (div_le_iff₀ hδ).mp hB_large
    linarith [show (B : ℝ) * δ = δ * (B : ℝ) by ring]
  have ht3 : rhoAlpha2 K H_bound L α *
      ((∫ ω, totalDistortion H (efvflParam H x₀ η initComp gTilde stepComp 0 ω)
          (efvflSurrogate H x₀ η initComp gTilde stepComp 0 ω) ∂ℙ) / (T : ℝ)) ≤ δ / 3 := by
    rw [mul_div_assoc', div_le_div_iff₀ hT_pos (by positivity)]
    have hmul := (div_le_iff₀ hδ).mp hT_dist
    linarith [show (T : ℝ) * δ = δ * (T : ℝ) by ring]
  linarith

/-- Private-label nonconvex stationarity convergence guarantee across all $\alpha \in (0, 1]$ and
stepsizes $0 < \eta \le (\sqrt{\mathrm{privateRhoAlpha1}} \, L + L)^{-1}$, replacing $K$ by
$K + 1$ in the compression constants. -/
theorem efvfl_private_nonconvex_convergence
    {L H_bound α η σ fStar : ℝ} {B T : ℕ}
    (hα : α ∈ Set.Ioc 0 1) (hT : 1 ≤ T) (hL : 0 < L) (hη0 : 0 < η)
    (hη : η ≤ 1 / (Real.sqrt (privateRhoAlpha1 K H_bound α) * L + L))
    (hf : TauCeti.HasLipschitzGrad L f grad_f) (hΦ : TauCeti.HasLipschitzGrad L Φ grad_Φ)
    (hH : ∀ k : Fin (K + 1), HasBoundedTensorDeriv (H k) (DH k) H_bound)
    (hf_eq : f = fun z ↦ Φ (jointMap H z)) (hfStar : ∀ x : ParamSpace K d, fStar ≤ f x)
    (x₀ : ParamSpace K d) (initComp : ∀ k, Ω → BlockEmbed N (E k) → BlockEmbed N (E k))
    (gTilde : ℕ → Ω → ParamSpace K d → JointEmbed K N E → ParamSpace K d)
    (stepComp : ℕ → ∀ k, Ω → BlockEmbed N (E k) → BlockEmbed N (E k))
    (hInit_meas : ∀ k, StronglyMeasurable[mΩ] (fun ω ↦ initComp k ω (H k (x₀ k))))
    (hInit : ∀ k, Optimization.IsContractiveCompressor (initComp k) ℙ α)
    (hStep_unb : ∀ t < T, IsUnbiasedUpdate ℙ (efvflSigma H x₀ η initComp gTilde stepComp t)
      (fun ω ↦ gTilde t ω (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω))
      (fun ω ↦ privateSurrogateGrad H DH grad_Φ (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω)))
    (hStep_var : ∀ t < T, HasBoundedUpdateVar ℙ (efvflSigma H x₀ η initComp gTilde stepComp t)
      (fun ω ↦ gTilde t ω (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω))
      (fun ω ↦ privateSurrogateGrad H DH grad_Φ (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω)) σ B)
    (hStep_meas : ∀ t < T, ∀ k, StronglyMeasurable[mΩ] (fun ω ↦
      stepComp t k ω (H k (efvflParam H x₀ η initComp gTilde stepComp (t + 1) ω k) -
        efvflSurrogate H x₀ η initComp gTilde stepComp t ω k)))
    (hStep_comp : ∀ t < T, ∀ k, Optimization.IsCondContractiveCompressor
      (efvflPostStepSigma H x₀ η initComp gTilde stepComp t) ℙ (stepComp t k) α) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        ∫ ω, ‖grad_f (efvflParam H x₀ η initComp gTilde stepComp t ω)‖ ^ 2 ∂ℙ ≤
      2 * (f x₀ - fStar) / (η * (T : ℝ)) +
        (1 + η * L * privateRhoAlpha1 K H_bound α) * (η * L * σ ^ 2 / (B : ℝ)) +
        privateRhoAlpha2 K H_bound L α *
          ((∫ ω, totalDistortion H (efvflParam H x₀ η initComp gTilde stepComp 0 ω)
              (efvflSurrogate H x₀ η initComp gTilde stepComp 0 ω) ∂ℙ) / (T : ℝ)) := by
  have hreg := efvflTraj_stronglyMeasurable_and_memLp hH x₀ η initComp gTilde stepComp
    hInit_meas hInit hStep_unb hStep_meas hStep_comp
  rw [privateRhoAlpha1_apply] at hη ⊢
  rw [privateRhoAlpha2_apply]
  refine efvfl_nonconvex_convergence_step (Nat.cast_nonneg (K + 1)) hα hT hL hη0 hη hf hH hfStar
    x₀ initComp gTilde stepComp (privateSurrogateGrad H DH grad_Φ) (fun x G ↦ ?_)
    hInit_meas hInit
    (fun t _ ↦ stronglyMeasurable_privateSurrogateGrad_comp hΦ hH
      (stronglyMeasurable_efvflParam_sigma H x₀ η initComp gTilde stepComp le_rfl)
      (stronglyMeasurable_efvflSurrogate_sigma H x₀ η initComp gTilde stepComp le_rfl))
    (fun t ht ↦ memLp_privateSurrogateGrad_comp hΦ hH
      (hreg t ht.le).1 (hreg t ht.le).2.1 (hreg t ht.le).2.2.1 (hreg t ht.le).2.2.2)
    hStep_unb hStep_var hStep_meas hStep_comp
  rw [grad_eq_exactGrad_of_comp hf hΦ hH hf_eq x]
  exact private_surrogate_offset_bound hΦ hH x G

end MainTheorems

end Papers.arxiv_2406_14420
