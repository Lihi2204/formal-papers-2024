module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davor Dragicevic, Masakazu Onitsuka,
   "$(L^p, L^q)$ Hyers-Ulam stability", arXiv:2409.14108, https://arxiv.org/abs/2409.14108.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2409_14108.MainTheorem

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Examples and Counterexamples for $(L^p, L^q)$ Hyers–Ulam Stability

This module formalizes Examples 1, 2, and 3 of `arXiv:2409.14108` (Section 3, lines 402–480):

- Explicit 4-branch formula (`\eqref{r}`) for Young's conjugate exponent `youngExp p q` when
  $1 \le q \le p \le \infty$.
- **Example 1**: $(L^p, L^q)$ Hyers–Ulam stability and explicit HUS constant
  $L = \frac{(ar)^{-1/r}}{1 - |b|/a}$ for the scalar semilinear equation $x' = ax + b\sin x$ on
  $[0, \infty)$ with $a > 0$ and $|b| < a$.
- **Example 2**: $L^p$ approximation bound for the exponentially perturbed equation
  $y' = ay + b\sin y + e^{-\gamma t}$ ($\gamma > 0$), and proof via the test family
  $y_\gamma(t) = -\frac{1}{a + \gamma} e^{-\gamma t}$ (when $b = 0$ and $p = q$) that $L = 1/a$
  is the smallest HUS constant for $x' = ax$.
- **Example 3**: Counterexample showing that $p \ge q$ cannot be omitted: for
  $1 \le p < q \le \infty$ and $\delta \in (p, q)$, the scalar contraction $x' = -x$ fails to have
  $(L^p, L^q)$ Hyers–Ulam stability, witnessed by $y(t) = \int_0^t e^{-(t-s)}(1+s)^{-1/\delta}\,ds$.

## Source correspondence & errata

Corresponds to Examples 1, 2, and 3 of `arXiv:2409.14108`, proved under standard Lean axioms.
Errata: None.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology Interval

namespace Papers.arxiv_2409_14108

/-! ### 1. Explicit 4-branch formula for Young's exponent `\eqref{r}` -/

section YoungExponentCases

private lemma youngExp_denom_pos {p q : ℝ≥0∞} (hq : 1 ≤ q) (hqp : q ≤ p) (hp : p ≠ ∞) :
    0 < q.toReal - p.toReal + p.toReal * q.toReal := by
  have hq1 : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono (ne_top_of_le_ne_top hp hqp) hq
  have hpq : q.toReal ≤ p.toReal := ENNReal.toReal_mono hp hqp
  nlinarith

/-- Explicit formula for `youngExp p q` when `1 ≤ q ≤ p < ∞`:
`r = (p * q) / (q - p + p * q)`. -/
theorem youngExp_of_ne_top {p q : ℝ≥0∞} (hq : 1 ≤ q) (hqp : q ≤ p) (hp : p ≠ ∞) :
    youngExp p q =
      ENNReal.ofReal ((p.toReal * q.toReal) / (q.toReal - p.toReal + p.toReal * q.toReal)) := by
  have hq_top : q ≠ ∞ := ne_top_of_le_ne_top hp hqp
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (hq.trans hqp)).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
  have hq1 : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono hq_top hq
  have hden_pos : 0 < q.toReal - p.toReal + p.toReal * q.toReal :=
    youngExp_denom_pos hq hqp hp
  have hp_inv : p⁻¹ = ENNReal.ofReal p.toReal⁻¹ := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hp]
    rw [ENNReal.ofReal_inv_of_pos hp_pos]
  have hq_inv : q⁻¹ = ENNReal.ofReal q.toReal⁻¹ := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hq_top]
    rw [ENNReal.ofReal_inv_of_pos hq_pos]
  have hq_inv_le : q.toReal⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq1
  have hdiff : 1 + p⁻¹ - q⁻¹ = ENNReal.ofReal (1 + p.toReal⁻¹ - q.toReal⁻¹) := by
    rw [hp_inv, hq_inv, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one (inv_nonneg.mpr hp_pos.le),
      ← ENNReal.ofReal_sub _ (inv_nonneg.mpr hq_pos.le)]
  have hval : 1 + p.toReal⁻¹ - q.toReal⁻¹ =
      (q.toReal - p.toReal + p.toReal * q.toReal) / (p.toReal * q.toReal) := by
    field_simp; ring
  rw [youngExp_def, hdiff, hval,
    ← ENNReal.ofReal_inv_of_pos (div_pos hden_pos (mul_pos hp_pos hq_pos)), inv_div]

/-- Real value of `youngExp p q` when `1 ≤ q ≤ p < ∞`. -/
theorem youngExp_toReal_of_ne_top {p q : ℝ≥0∞} (hq : 1 ≤ q) (hqp : q ≤ p) (hp : p ≠ ∞) :
    (youngExp p q).toReal =
      (p.toReal * q.toReal) / (q.toReal - p.toReal + p.toReal * q.toReal) := by
  have hq_top : q ≠ ∞ := ne_top_of_le_ne_top hp hqp
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le (hq.trans hqp)).ne' hp
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq).ne' hq_top
  have hden_pos : 0 < q.toReal - p.toReal + p.toReal * q.toReal :=
    youngExp_denom_pos hq hqp hp
  rw [youngExp_of_ne_top hq hqp hp,
    ENNReal.toReal_ofReal (div_nonneg (mul_nonneg hp_pos.le hq_pos.le) hden_pos.le)]

/-- `youngExp ∞ 1 = ∞`. -/
@[simp]
theorem youngExp_top_one : youngExp ∞ 1 = ∞ := by
  simp [youngExp_def]

/-- Explicit formula for `youngExp ∞ q` when `1 < q < ∞`: `r = q / (q - 1)`. -/
theorem youngExp_top_of_one_lt {q : ℝ≥0∞} (hq1 : 1 < q) (hq_top : q ≠ ∞) :
    youngExp ∞ q = ENNReal.ofReal (q.toReal / (q.toReal - 1)) := by
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans hq1).ne' hq_top
  have hq1_real : 1 < q.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hq_top).2 hq1
  have hq_inv : q⁻¹ = ENNReal.ofReal q.toReal⁻¹ := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hq_top]
    rw [ENNReal.ofReal_inv_of_pos hq_pos]
  have hdiff : (1 : ℝ≥0∞) - q⁻¹ = ENNReal.ofReal (1 - q.toReal⁻¹) := by
    rw [hq_inv, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (inv_nonneg.mpr hq_pos.le)]
  have hval : 1 - q.toReal⁻¹ = (q.toReal - 1) / q.toReal := by
    field_simp
  rw [youngExp_def, ENNReal.inv_top, add_zero, hdiff, hval,
    ← ENNReal.ofReal_inv_of_pos (div_pos (sub_pos.mpr hq1_real) hq_pos), inv_div]

/-- Real value of `youngExp ∞ q` when `1 < q < ∞`. -/
theorem youngExp_top_toReal_of_one_lt {q : ℝ≥0∞} (hq1 : 1 < q) (hq_top : q ≠ ∞) :
    (youngExp ∞ q).toReal = q.toReal / (q.toReal - 1) := by
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans hq1).ne' hq_top
  have hq1_real : 1 < q.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hq_top).2 hq1
  rw [youngExp_top_of_one_lt hq1 hq_top,
    ENNReal.toReal_ofReal (div_nonneg hq_pos.le (sub_pos.mpr hq1_real).le)]

/-- `youngExp ∞ ∞ = 1`. -/
@[simp]
theorem youngExp_top_top : youngExp ∞ ∞ = 1 := by
  simp [youngExp_def]

/-- Complete 4-branch characterization (`\eqref{r}`) of `youngExp p q` for `1 ≤ q ≤ p ≤ ∞`. -/
theorem youngExp_cases {p q : ℝ≥0∞} (hq : 1 ≤ q) (hqp : q ≤ p) :
    (p ≠ ∞ ∧
      youngExp p q =
        ENNReal.ofReal ((p.toReal * q.toReal) / (q.toReal - p.toReal + p.toReal * q.toReal))) ∨
    (p = ∞ ∧ q = 1 ∧ youngExp p q = ∞) ∨
    (p = ∞ ∧ 1 < q ∧ q ≠ ∞ ∧ youngExp p q = ENNReal.ofReal (q.toReal / (q.toReal - 1))) ∨
    (p = ∞ ∧ q = ∞ ∧ youngExp p q = 1) := by
  rcases eq_or_ne p ∞ with rfl | hp
  · rcases eq_or_lt_of_le hq with rfl | hq1
    · exact Or.inr (Or.inl ⟨rfl, rfl, youngExp_top_one⟩)
    · rcases eq_or_ne q ∞ with rfl | hq_top
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, youngExp_top_top⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, hq1, hq_top, youngExp_top_of_one_lt hq1 hq_top⟩))
  · exact Or.inl ⟨hp, youngExp_of_ne_top hq hqp hp⟩

/-- Equivalence between `expKernelNorm lam r` and `(r.toReal * lam) ^ (-1 / r.toReal)` for
`r ≠ ∞`. -/
theorem expKernelNorm_eq_rpow_neg {lam : ℝ} (hlam : 0 < lam) {r : ℝ≥0∞} (hr : 1 ≤ r)
    (hr_top : r ≠ ∞) :
    expKernelNorm lam r = (r.toReal * lam) ^ (-1 / r.toReal) := by
  have hr_pos : 0 < r.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hr).ne' hr_top
  rw [expKernelNorm_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hr_top),
    one_div (lam * r.toReal), mul_comm lam r.toReal,
    Real.inv_rpow (mul_nonneg hr_pos.le hlam.le), ← Real.rpow_neg (mul_nonneg hr_pos.le hlam.le),
    neg_div]

end YoungExponentCases

/-! ### 2. Example 1: Semilinear scalar ODE `x' = a x + b sin x` -/

section ExampleOne

/-- Explicit evolution family `T(t, s) = e^{a(t - s)} Id` for `x' = a x` on `[0, ∞)`. -/
theorem evolFamily_smul_id (a : ℝ) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    evolFamily (fun _ : ℝ ↦ a • ContinuousLinearMap.id ℝ ℝ) t s =
      Real.exp (a * (t - s)) • ContinuousLinearMap.id ℝ ℝ := by
  have hA : ContinuousOn (fun _ : ℝ ↦ a • ContinuousLinearMap.id ℝ ℝ) (Ici 0) :=
    continuousOn_const
  refine ContinuousLinearMap.ext fun x ↦ ?_
  let u : ℝ → ℝ := fun τ ↦ Real.exp (a * (τ - s)) * x
  have hu : IsLinearSol (fun _ : ℝ ↦ a • ContinuousLinearMap.id ℝ ℝ) u := fun τ _ ↦ by
    have h1 : HasDerivAt (fun τ ↦ a * (τ - s)) a τ := by
      simpa using ((hasDerivAt_id τ).sub_const s).const_mul a
    have hd : HasDerivAt u (a * u τ) τ :=
      (h1.exp.mul_const x).congr_deriv (by dsimp [u]; ring)
    simpa using hd.hasDerivWithinAt
  have h0 := hu.eq_evolFamily hA ht hs
  simpa [u] using h0.symm

/-- For `a > 0`, the scalar linear equation `x' = a x` on `[0, ∞)` admits an exponential
expansion with `D = 1` and `λ = a`. -/
theorem hasExpExpansionWith_smul_id {a : ℝ} (ha : 0 < a) :
    HasExpExpansionWith (fun _ : ℝ ↦ a • ContinuousLinearMap.id ℝ ℝ) 1 a := by
  rw [hasExpExpansionWith_iff]
  refine ⟨zero_lt_one, ha, fun t ht s hs hts ↦ ?_⟩
  rw [evolFamily_smul_id a ht hs, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
    ContinuousLinearMap.norm_id, mul_one, one_mul]
  exact Real.exp_le_exp.mpr (by linarith)

/-- Global Lipschitz bound `‖b sin v₁ - b sin v₂‖ ≤ |b| ‖v₁ - v₂‖` on `ℝ`. -/
theorem lipschitz_mul_sin (b v₁ v₂ : ℝ) :
    ‖b * Real.sin v₁ - b * Real.sin v₂‖ ≤ |b| * ‖v₁ - v₂‖ := by
  have hsin : ‖Real.sin v₁ - Real.sin v₂‖ ≤ ‖v₁ - v₂‖ := by
    have h1 := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ ↦ (Real.hasDerivAt_sin x).hasDerivWithinAt)
      (fun x _ ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one x)
      (mem_univ v₂) (mem_univ v₁)
    rwa [one_mul] at h1
  rw [← mul_sub, norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hsin (abs_nonneg b)

/-- **Example 1** (`\label{ex1}`, explicit HUS constant): for `1 ≤ q ≤ p ≤ ∞`, `a > 0`, and
`|b| < a`, `L = (a r)^{-1/r} / (1 - |b|/a)` is an $(L^p, L^q)$ HUS constant for
`x' = a x + b sin x` on `[0, ∞)`. -/
theorem example1_sin_husConstant {p q : ℝ≥0∞} {a b : ℝ} (hq : 1 ≤ q) (hqp : q ≤ p)
    (ha : 0 < a) (hb : |b| < a) :
    IsHUSConstant (fun _ : ℝ ↦ a • ContinuousLinearMap.id ℝ ℝ) (fun _ x ↦ b * Real.sin x) p q
      (expKernelNorm a (youngExp p q) / (1 - |b| / a)) := by
  have hf_cont : ContinuousOn (Function.uncurry (fun (_ : ℝ) (x : ℝ) ↦ b * Real.sin x))
      (Ici 0 ×ˢ univ) :=
    (continuous_const.mul (Real.continuous_sin.comp continuous_snd)).continuousOn
  have h := (expansion_husConstant hq hqp continuousOn_const hf_cont
    (hasExpExpansionWith_smul_id ha) (abs_nonneg b) (by simpa using hb)
    (fun _ _ ↦ lipschitz_mul_sin b)).toIsHUSConstant
  simpa using h

/-- **Example 1** (`\label{ex1}`, stability): for `1 ≤ q ≤ p ≤ ∞`, `a > 0`, and `|b| < a`,
`x' = a x + b sin x` admits $(L^p, L^q)$ Hyers–Ulam stability on `[0, ∞)`. -/
theorem example1_sin_hus {p q : ℝ≥0∞} {a b : ℝ} (hq : 1 ≤ q) (hqp : q ≤ p)
    (ha : 0 < a) (hb : |b| < a) :
    HasLpqHyersUlamStability (fun _ : ℝ ↦ a • ContinuousLinearMap.id ℝ ℝ)
      (fun _ x ↦ b * Real.sin x) p q :=
  ⟨_, example1_sin_husConstant hq hqp ha hb⟩

end ExampleOne

/-! ### 3. Example 2: Perturbed equation and sharpness of `1 / a` -/

section ExampleTwo

/-- The $L^q([0, \infty))$ norm of $t \mapsto e^{-\gamma t}$ ($\gamma > 0$, $1 \le q \le \infty$)
equals `expKernelNorm γ q`. -/
theorem eLpNorm_exp_neg_mul_halfLineVol {γ : ℝ} (hγ : 0 < γ) {q : ℝ≥0∞} (hq : 1 ≤ q) :
    eLpNorm (fun t : ℝ ↦ Real.exp (-γ * t)) q halfLineVol = ENNReal.ofReal (expKernelNorm γ q) := by
  rw [← eLpNorm_indicator_Ici_eq]
  have hind : Set.indicator (Ici (0 : ℝ)) (fun t : ℝ ↦ Real.exp (-γ * t)) =
      fun t : ℝ ↦ if 0 ≤ t then Real.exp (-γ * t) else 0 := by
    ext t; simp [Set.indicator]
  rw [hind, eLpNorm_exp_Ici_eq hγ hq]

/-- $t \mapsto e^{-\gamma t}$ lies in $L^q([0, \infty))$ for $\gamma > 0$ and
$1 \le q \le \infty$. -/
theorem memLp_exp_neg_mul_halfLineVol {γ : ℝ} (hγ : 0 < γ) {q : ℝ≥0∞} (hq : 1 ≤ q) :
    MemLp (fun t : ℝ ↦ Real.exp (-γ * t)) q halfLineVol := by
  change eLpNorm (fun t : ℝ ↦ Real.exp (-γ * t)) q halfLineVol < ∞
  rw [eLpNorm_exp_neg_mul_halfLineVol hγ hq]
  exact ENNReal.ofReal_lt_top

/-- **Example 2** (`\label{ex2}`, perturbed semilinear equation): if `y` is $C^1$ on `[0, ∞)` and
solves `y' = a y + b sin y + e^{-γ t}` (`a > 0`, `|b| < a`, `γ > 0`), then the residual has
$L^q([0, \infty))$ norm `expKernelNorm γ q` and there exists a solution `x` of
`x' = a x + b sin x` with `‖x - y‖_{L^p} ≤ ((a r)^{-1/r} / (1 - |b|/a)) (γ q)^{-1/q}`. -/
theorem example2_pertsin_bound {p q : ℝ≥0∞} {a b γ : ℝ} (hq : 1 ≤ q) (hqp : q ≤ p)
    (ha : 0 < a) (hb : |b| < a) (hγ : 0 < γ) {y : ℝ → ℝ} (hy : IsC1OnHalfLine y)
    (hy_eq : ∀ t ≥ 0, derivWithin y (Ici 0) t = a * y t + b * Real.sin (y t) + Real.exp (-γ * t)) :
    eLpNorm (fun t ↦ derivWithin y (Ici 0) t - a * y t - b * Real.sin (y t)) q halfLineVol =
      ENNReal.ofReal (expKernelNorm γ q) ∧
    ∃ x : ℝ → ℝ,
      IsSemilinearSol (fun _ : ℝ ↦ a • ContinuousLinearMap.id ℝ ℝ) (fun _ x ↦ b * Real.sin x) x ∧
      MemLp (x - y) p halfLineVol ∧
      eLpNorm (x - y) p halfLineVol ≤
        ENNReal.ofReal ((expKernelNorm a (youngExp p q) / (1 - |b| / a)) * expKernelNorm γ q) := by
  have hae : (fun t ↦ derivWithin y (Ici 0) t - a * y t - b * Real.sin (y t)) =ᵐ[halfLineVol]
      fun t ↦ Real.exp (-γ * t) := by
    refine ae_restrict_of_forall_mem measurableSet_Ici fun t (ht : 0 ≤ t) ↦ ?_
    linarith [hy_eq t ht]
  have hnorm : eLpNorm (fun t ↦ derivWithin y (Ici 0) t - a * y t - b * Real.sin (y t))
      q halfLineVol = ENNReal.ofReal (expKernelNorm γ q) := by
    rw [eLpNorm_congr_ae hae, eLpNorm_exp_neg_mul_halfLineVol hγ hq]
  have hmem : MemLp (fun t ↦ derivWithin y (Ici 0) t - a * y t - b * Real.sin (y t))
      q halfLineVol :=
    (memLp_exp_neg_mul_halfLineVol hγ hq).ae_eq hae.symm
  have hmem' : MemLp (fun t ↦ derivWithin y (Ici 0) t -
      (fun _ : ℝ ↦ a • ContinuousLinearMap.id ℝ ℝ) t (y t) - b * Real.sin (y t))
      q halfLineVol := by simpa using hmem
  have hnorm' : eLpNorm (fun t ↦ derivWithin y (Ici 0) t -
      (fun _ : ℝ ↦ a • ContinuousLinearMap.id ℝ ℝ) t (y t) - b * Real.sin (y t))
      q halfLineVol ≤ ENNReal.ofReal (expKernelNorm γ q) := by simpa using le_of_eq hnorm
  exact ⟨hnorm, (example1_sin_husConstant hq hqp ha hb).2
    (expKernelNorm γ q) (expKernelNorm_pos hγ hq) y hy hmem' hnorm'⟩

/-- The test function $y_\gamma(t) = -\frac{1}{a+\gamma} e^{-\gamma t}$ is $C^1$ on `[0, ∞)`. -/
theorem example2_testFun_isC1 (a γ : ℝ) :
    IsC1OnHalfLine (fun t : ℝ ↦ -(1 / (a + γ)) * Real.exp (-γ * t)) := by
  have hc : ContDiff ℝ 1 (fun t : ℝ ↦ -(1 / (a + γ)) * Real.exp (-γ * t)) :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  exact IsC1OnHalfLine.of_contDiffOn hc.contDiffOn

/-- For `a > 0` and `γ > 0`, $y_\gamma(t) = -\frac{1}{a+\gamma} e^{-\gamma t}$ satisfies
$y_\gamma'(t) - a y_\gamma(t) = e^{-\gamma t}$ on `[0, ∞)`. -/
theorem example2_testFun_residual {a γ : ℝ} (ha : 0 < a) (hγ : 0 < γ) {t : ℝ} (ht : 0 ≤ t) :
    derivWithin (fun τ : ℝ ↦ -(1 / (a + γ)) * Real.exp (-γ * τ)) (Ici 0) t -
      a * (-(1 / (a + γ)) * Real.exp (-γ * t)) = Real.exp (-γ * t) := by
  have hag : a + γ ≠ 0 := (add_pos ha hγ).ne'
  have hd : HasDerivAt (fun τ : ℝ ↦ -(1 / (a + γ)) * Real.exp (-γ * τ))
      ((γ / (a + γ)) * Real.exp (-γ * t)) t := by
    have h1 : HasDerivAt (fun τ : ℝ ↦ -γ * τ) (-γ) t := by
      simpa using (hasDerivAt_id t).const_mul (-γ)
    exact (h1.exp.const_mul (-(1 / (a + γ)))).congr_deriv (by ring)
  rw [hd.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Ici 0) t ht)]
  have hcoeff : γ / (a + γ) - a * -(1 / (a + γ)) = 1 := by
    field_simp; ring
  calc (γ / (a + γ)) * Real.exp (-γ * t) - a * (-(1 / (a + γ)) * Real.exp (-γ * t))
      = (γ / (a + γ) - a * -(1 / (a + γ))) * Real.exp (-γ * t) := by ring
    _ = Real.exp (-γ * t) := by rw [hcoeff, one_mul]

/-- **Example 2** (`\label{ex2}`, identification of the approximating solution): for `1 ≤ p ≤ ∞`,
`a > 0`, and `γ > 0`, the unique solution `x` of `x' = a x` with `x - y_γ ∈ L^p([0, ∞))` is
`x ≡ 0`, and `‖x - y_γ‖_{L^p} = (1 / (a + γ)) (γ p)^{-1/p}`. -/
theorem example2_testFun_unique_sol_zero {p : ℝ≥0∞} {a γ : ℝ} (hp : 1 ≤ p) (ha : 0 < a)
    (hγ : 0 < γ) {x : ℝ → ℝ}
    (hx : IsLinearSol (fun _ : ℝ ↦ a • ContinuousLinearMap.id ℝ ℝ) x)
    (hx_mem : MemLp (x - fun t : ℝ ↦ -(1 / (a + γ)) * Real.exp (-γ * t)) p halfLineVol) :
    (∀ t ≥ 0, x t = 0) ∧
      eLpNorm (x - fun t : ℝ ↦ -(1 / (a + γ)) * Real.exp (-γ * t)) p halfLineVol =
        ENNReal.ofReal ((1 / (a + γ)) * expKernelNorm γ p) := by
  let yγ : ℝ → ℝ := fun t ↦ -(1 / (a + γ)) * Real.exp (-γ * t)
  have h0_mem : MemLp ((0 : ℝ → ℝ) - yγ) p halfLineVol := by
    have heq : ((0 : ℝ → ℝ) - yγ) = (1 / (a + γ)) • fun t : ℝ ↦ Real.exp (-γ * t) := by
      ext t; simp [yγ]
    rw [heq]; exact (memLp_exp_neg_mul_halfLineVol hγ hp).const_smul _
  have hx0 : ∀ t ≥ 0, x t = 0 :=
    uniqueness_of_expExpansion_solution hp le_rfl continuousOn_const
      (hasExpExpansionWith_smul_id ha) hx (IsLinearSol.zero _) hx_mem h0_mem
  have hae_diff : (x - yγ) =ᵐ[halfLineVol] fun t ↦ (1 / (a + γ)) * Real.exp (-γ * t) := by
    refine ae_restrict_of_forall_mem measurableSet_Ici fun t (ht : 0 ≤ t) ↦ ?_
    simp [yγ, hx0 t ht]
  refine ⟨hx0, ?_⟩
  have hsmul : (fun t : ℝ ↦ (1 / (a + γ)) * Real.exp (-γ * t)) =
      (1 / (a + γ)) • fun t : ℝ ↦ Real.exp (-γ * t) := rfl
  rw [eLpNorm_congr_ae hae_diff, hsmul, eLpNorm_const_smul,
    Real.eNorm_eq_ofReal (div_nonneg zero_le_one (add_pos ha hγ).le),
    eLpNorm_exp_neg_mul_halfLineVol hγ hp,
    ← ENNReal.ofReal_mul (div_nonneg zero_le_one (add_pos ha hγ).le)]

/-- **Example 2** (`\label{ex2}`, sharpness lower bound): for `1 ≤ p ≤ ∞` and `a > 0`, any
$(L^p, L^p)$ HUS constant `L` for `x' = a x` satisfies `1 / a ≤ L`. -/
theorem example2_sharpness {p : ℝ≥0∞} {a L : ℝ} (hp : 1 ≤ p) (ha : 0 < a)
    (hL : IsHUSConstant (fun _ : ℝ ↦ a • ContinuousLinearMap.id ℝ ℝ) (fun _ _ ↦ 0) p p L) :
    1 / a ≤ L := by
  have hγ_bound : ∀ γ > 0, 1 / (a + γ) ≤ L := by
    intro γ hγ
    let yγ : ℝ → ℝ := fun t ↦ -(1 / (a + γ)) * Real.exp (-γ * t)
    have hae_res : (fun t ↦ derivWithin yγ (Ici 0) t -
        (fun _ : ℝ ↦ a • ContinuousLinearMap.id ℝ ℝ) t (yγ t) - (0 : ℝ)) =ᵐ[halfLineVol]
        fun t ↦ Real.exp (-γ * t) := by
      refine ae_restrict_of_forall_mem measurableSet_Ici fun t (ht : 0 ≤ t) ↦ ?_
      simpa [yγ] using example2_testFun_residual ha hγ ht
    have hres_mem : MemLp (fun t ↦ derivWithin yγ (Ici 0) t -
        (fun _ : ℝ ↦ a • ContinuousLinearMap.id ℝ ℝ) t (yγ t) - (0 : ℝ)) p halfLineVol :=
      (memLp_exp_neg_mul_halfLineVol hγ hp).ae_eq hae_res.symm
    have hres_norm : eLpNorm (fun t ↦ derivWithin yγ (Ici 0) t -
        (fun _ : ℝ ↦ a • ContinuousLinearMap.id ℝ ℝ) t (yγ t) - (0 : ℝ)) p halfLineVol ≤
        ENNReal.ofReal (expKernelNorm γ p) := by
      rw [eLpNorm_congr_ae hae_res, eLpNorm_exp_neg_mul_halfLineVol hγ hp]
    obtain ⟨x, hx_sol, hx_mem, hx_le⟩ :=
      hL.2 (expKernelNorm γ p) (expKernelNorm_pos hγ hp) yγ (example2_testFun_isC1 a γ)
        hres_mem hres_norm
    have hnorm_eq := (example2_testFun_unique_sol_zero hp ha hγ
      (isSemilinearSol_zero_iff.mp hx_sol) hx_mem).2
    rw [hnorm_eq, ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg hL.1.le (expKernelNorm_nonneg hγ hp))] at hx_le
    exact (mul_le_mul_iff_of_pos_right (expKernelNorm_pos hγ hp)).mp hx_le
  by_contra hlt
  push Not at hlt
  have h1L : a < 1 / L := (lt_div_iff₀' hL.1).mpr ((lt_div_iff₀ ha).mp hlt)
  set γ : ℝ := (1 / L - a) / 2
  have hγ : 0 < γ := by dsimp [γ]; linarith
  have hlt_inv : a + γ < 1 / L := by dsimp [γ]; linarith
  have hgt : L < 1 / (a + γ) := (lt_div_iff₀ (add_pos ha hγ)).mpr ((lt_div_iff₀' hL.1).mp hlt_inv)
  exact not_lt_of_ge (hγ_bound γ hγ) hgt

/-- **Example 2** (`\label{ex2}`, sharpness upper bound): for `1 ≤ p ≤ ∞` and `a > 0`,
`L = 1 / a` is an $(L^p, L^p)$ HUS constant for `x' = a x`, hence the minimal HUS constant. -/
theorem example2_minimal_hus_constant {p : ℝ≥0∞} {a : ℝ} (hp : 1 ≤ p) (ha : 0 < a) :
    IsHUSConstant (fun _ : ℝ ↦ a • ContinuousLinearMap.id ℝ ℝ) (fun _ _ ↦ 0) p p (1 / a) := by
  have hyoung : youngExp p p = 1 := by
    rw [youngExp_def, ENNReal.add_sub_cancel_right
      (ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le hp).ne'), inv_one]
  have h := (linear_expansion_husConstant hp le_rfl continuousOn_const
    (hasExpExpansionWith_smul_id ha)).toIsHUSConstant
  simpa [hyoung, expKernelNorm_one] using h

end ExampleTwo

/-! ### 4. Example 3: Necessity of `p ≥ q` (`p < q` counterexample) -/

section ExampleThree

/-- Witness function $y(t) = \int_0^t e^{-(t-s)} (1 + s)^{-1/\delta}\,ds$ for Example 3. -/
noncomputable def example3Witness (δ t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * (1 + s) ^ (-(1 / δ))

lemma example3Witness_def (δ t : ℝ) :
    example3Witness δ t = ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * (1 + s) ^ (-(1 / δ)) := rfl

private lemma continuousOn_one_add_rpow (r : ℝ) :
    ContinuousOn (fun s : ℝ ↦ (1 + s) ^ r) (Ici 0) :=
  (continuous_const.add continuous_id).continuousOn.rpow_const fun _ hs ↦ by
    dsimp; left; linarith [show (0 : ℝ) ≤ _ from hs]

private lemma one_add_rpow_neg_pos {δ s : ℝ} (hs : 0 ≤ s) :
    0 < (1 + s) ^ (-(1 / δ)) :=
  Real.rpow_pos_of_pos (by linarith) _

private lemma one_add_rpow_neg_le_one {δ s : ℝ} (hδ : 0 < δ) (hs : 0 ≤ s) :
    (1 + s) ^ (-(1 / δ)) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (neg_nonpos.mpr (one_div_nonneg.mpr hδ.le))

private lemma one_add_rpow_neg_antitone {δ s t : ℝ} (hδ : 0 < δ) (hs : 0 ≤ s) (hst : s ≤ t) :
    (1 + t) ^ (-(1 / δ)) ≤ (1 + s) ^ (-(1 / δ)) :=
  Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith)
    (neg_nonpos.mpr (one_div_nonneg.mpr hδ.le))

/-- The witness function `y(t) = ∫_0^t e^{-(t-s)} (1 + s)^{-1/δ} ds` is $C^1$ on `[0, ∞)` and
satisfies `y'(t) - (-y(t)) = (1 + t)^{-1/δ}` for all `t ≥ 0`. -/
theorem example3_sol_isC1_and_ode (δ : ℝ) :
    IsC1OnHalfLine (example3Witness δ) ∧
      ∀ t ≥ 0, derivWithin (example3Witness δ) (Ici 0) t - (-example3Witness δ t) =
        (1 + t) ^ (-(1 / δ)) := by
  let ψ : ℝ → ℝ := fun s ↦ Real.exp s * (1 + max s 0) ^ (-(1 / δ))
  have hψ : Continuous ψ :=
    Real.continuous_exp.mul
      ((continuous_const.add (continuous_id.max continuous_const)).rpow_const fun s ↦ by
        dsimp; left; linarith [le_max_right s 0])
  let I : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, ψ s
  have hI : ∀ t : ℝ, HasDerivAt I (ψ t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hψ.intervalIntegrable 0 t)
      (hψ.stronglyMeasurableAtFilter volume (𝓝 t)) hψ.continuousAt
  let y₀ : ℝ → ℝ := fun t ↦ Real.exp (-t) * I t
  have hy₀_deriv : ∀ t : ℝ, HasDerivAt y₀ (-y₀ t + ψ t * Real.exp (-t)) t := fun t ↦ by
    have hd := ((hasDerivAt_neg t).exp.mul (hI t))
    refine hd.congr_deriv ?_
    dsimp [y₀]; ring
  have hy_eq : EqOn (example3Witness δ) y₀ (Ici 0) := by
    intro t (ht : 0 ≤ t)
    dsimp [example3Witness, y₀, I]
    rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hs0 : 0 ≤ s := hs.1.le
    have hexp : Real.exp (-(t - s)) = Real.exp (-t) * Real.exp s := by
      rw [← Real.exp_add]; congr 1; ring
    simp only [ψ, max_eq_left hs0, hexp]; ring
  have hy_deriv : ∀ t ≥ 0,
      HasDerivWithinAt (example3Witness δ) (-example3Witness δ t + (1 + t) ^ (-(1 / δ)))
        (Ici 0) t := by
    intro t ht
    have hval : -y₀ t + ψ t * Real.exp (-t) = -example3Witness δ t + (1 + t) ^ (-(1 / δ)) := by
      rw [← hy_eq ht]
      have hexp : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
      calc -example3Witness δ t + Real.exp t * (1 + max t 0) ^ (-(1 / δ)) * Real.exp (-t)
          = -example3Witness δ t + (Real.exp t * Real.exp (-t)) * (1 + t) ^ (-(1 / δ)) := by
              rw [max_eq_left ht]; ring
        _ = -example3Witness δ t + (1 + t) ^ (-(1 / δ)) := by rw [hexp, one_mul]
    exact ((hy₀_deriv t).congr_deriv hval).hasDerivWithinAt.congr hy_eq (hy_eq ht)
  have hy_diff : DifferentiableOn ℝ (example3Witness δ) (Ici 0) :=
    fun t ht ↦ (hy_deriv t ht).differentiableWithinAt
  have hres : ∀ t ≥ 0, derivWithin (example3Witness δ) (Ici 0) t - (-example3Witness δ t) =
      (1 + t) ^ (-(1 / δ)) := by
    intro t ht
    rw [(hy_deriv t ht).derivWithin ((uniqueDiffOn_Ici 0) t ht)]
    ring
  have hy_c1 : IsC1OnHalfLine (example3Witness δ) := by
    refine ⟨hy_diff, ?_⟩
    have hcont : ContinuousOn (fun t ↦ -example3Witness δ t + (1 + t) ^ (-(1 / δ))) (Ici 0) :=
      hy_diff.continuousOn.neg.add (continuousOn_one_add_rpow _)
    exact hcont.congr fun t ht ↦ (hy_deriv t ht).derivWithin ((uniqueDiffOn_Ici 0) t ht)
  exact ⟨hy_c1, hres⟩

/-- For `1 ≤ p < q ≤ ∞` and `δ ∈ (p, q)`, the residual `y'(t) - (-y(t)) = (1 + t)^{-1/δ}`
belongs to `L^q([0, ∞))`. -/
theorem example3_residual_memLp {p q : ℝ≥0∞} {δ : ℝ} (hp1 : 1 ≤ p) (hpq : p < q)
    (hpδ : p.toReal < δ) (hq_cond : q = ∞ ∨ δ < q.toReal) :
    MemLp (fun t ↦ derivWithin (example3Witness δ) (Ici 0) t - (-example3Witness δ t))
      q halfLineVol := by
  have hp_top : p ≠ ∞ := (lt_of_lt_of_le hpq le_top).ne
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' hp_top
  have hδ_pos : 0 < δ := hp_pos.trans hpδ
  have hae : (fun t ↦ derivWithin (example3Witness δ) (Ici 0) t - (-example3Witness δ t)) =ᵐ[
      halfLineVol] fun t : ℝ ↦ (1 + t) ^ (-(1 / δ)) :=
    ae_restrict_of_forall_mem measurableSet_Ici fun t ht ↦ (example3_sol_isC1_and_ode δ).2 t ht
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ (1 + t) ^ (-(1 / δ))) halfLineVol :=
    (continuousOn_one_add_rpow _).aestronglyMeasurable measurableSet_Ici
  rcases eq_or_ne q ∞ with rfl | hq_top
  · refine (memLp_top_of_bound hmeas 1 ?_).ae_eq hae.symm
    refine ae_restrict_of_forall_mem measurableSet_Ici fun t (ht : 0 ≤ t) ↦ ?_
    rw [Real.norm_of_nonneg (one_add_rpow_neg_pos ht).le]
    exact one_add_rpow_neg_le_one hδ_pos ht
  · have hq0 : q ≠ 0 := (zero_lt_one.trans_le (hp1.trans hpq.le)).ne'
    have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
    have hδq : δ < q.toReal := hq_cond.resolve_left hq_top
    have hmem_rpow : MemLp (fun t : ℝ ↦ (1 + t) ^ (-(1 / δ))) q halfLineVol := by
      change eLpNorm (fun t : ℝ ↦ (1 + t) ^ (-(1 / δ))) q halfLineVol < ∞
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hmeas]
      refine ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hq_pos.le) ?_
      have hexp_lt : -(q.toReal / δ) < -1 := by
        have h1 : 1 < q.toReal / δ := (one_lt_div hδ_pos).mpr hδq
        linarith
      have hint1 : IntegrableOn (fun x : ℝ ↦ x ^ (-(q.toReal / δ))) (Ioi 1) volume :=
        integrableOn_Ioi_rpow_of_lt hexp_lt zero_lt_one
      have hint0 : IntegrableOn (fun t : ℝ ↦ (1 + t) ^ (-(q.toReal / δ))) (Ioi 0) volume := by
        have hmp := measurePreserving_add_left volume (1 : ℝ)
        have hpre : (fun t : ℝ ↦ 1 + t) ⁻¹' Ioi (1 : ℝ) = Ioi 0 := by ext t; simp
        rw [← hpre]
        exact (hmp.integrableOn_comp_preimage (measurableEmbedding_addLeft (1 : ℝ))).mpr hint1
      have hlint : ∫⁻ t : ℝ, ‖(1 + t) ^ (-(1 / δ))‖ₑ ^ q.toReal ∂halfLineVol =
          ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((1 + t) ^ (-(q.toReal / δ))) := by
        rw [halfLineVol_def, setLIntegral_congr Ioi_ae_eq_Ici.symm]
        refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
        have hpos : 0 < (1 + t) ^ (-(1 / δ)) := one_add_rpow_neg_pos ht.le
        rw [Real.eNorm_eq_ofReal hpos.le, ENNReal.ofReal_rpow_of_nonneg hpos.le hq_pos.le,
          ← Real.rpow_mul (by linarith)]
        congr 2; ring
      rw [hlint]
      exact hint0.lintegral_lt_top.ne
    exact hmem_rpow.ae_eq hae.symm

/-- Lower bound `y(t) ≥ (1 - e^{-1}) (1 + t)^{-1/δ}` for `t ≥ 1` on the Example 3 witness. -/
private lemma example3Witness_ge {δ : ℝ} (hδ : 0 < δ) {t : ℝ} (ht1 : 1 ≤ t) :
    (1 - Real.exp (-1)) * (1 + t) ^ (-(1 / δ)) ≤ example3Witness δ t := by
  have ht0 : 0 ≤ t := zero_le_one.trans ht1
  have hcont_exp : Continuous (fun s : ℝ ↦ Real.exp (-(t - s))) :=
    Real.continuous_exp.comp (continuous_const.sub continuous_id).neg
  have hint_const : IntervalIntegrable
      (fun s : ℝ ↦ Real.exp (-(t - s)) * (1 + t) ^ (-(1 / δ))) volume 0 t :=
    (hcont_exp.mul continuous_const).intervalIntegrable 0 t
  have hint_y : IntervalIntegrable
      (fun s : ℝ ↦ Real.exp (-(t - s)) * (1 + s) ^ (-(1 / δ))) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht0]
    refine ContinuousOn.integrableOn_Icc ?_ |>.mono_set Ioc_subset_Icc_self
    exact hcont_exp.continuousOn.mul
      ((continuousOn_one_add_rpow _).mono fun _ (hs : _ ∈ Icc 0 t) ↦ hs.1)
  have hmono : (∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * (1 + t) ^ (-(1 / δ))) ≤
      example3Witness δ t := by
    refine intervalIntegral.integral_mono_on ht0 hint_const hint_y fun s hs ↦ ?_
    exact mul_le_mul_of_nonneg_left (one_add_rpow_neg_antitone hδ hs.1 hs.2) (Real.exp_pos _).le
  have heval_exp : (∫ s in (0 : ℝ)..t, Real.exp (-(t - s))) = 1 - Real.exp (-t) := by
    have hd : ∀ s ∈ uIcc (0 : ℝ) t,
        HasDerivAt (fun r : ℝ ↦ Real.exp (-(t - r))) (Real.exp (-(t - s))) s := fun s _ ↦ by
      have h1 : HasDerivAt (fun r : ℝ ↦ -(t - r)) 1 s := by
        simpa [Pi.neg_def] using ((hasDerivAt_id s).const_sub t).neg
      simpa using h1.exp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont_exp.intervalIntegrable 0 t)]
    simp
  have hcoeff : 1 - Real.exp (-1) ≤ 1 - Real.exp (-t) := by
    have hexp_le : Real.exp (-t) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    linarith
  calc (1 - Real.exp (-1)) * (1 + t) ^ (-(1 / δ))
      ≤ (1 - Real.exp (-t)) * (1 + t) ^ (-(1 / δ)) :=
        mul_le_mul_of_nonneg_right hcoeff (one_add_rpow_neg_pos ht0).le
    _ = ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * (1 + t) ^ (-(1 / δ)) := by
        rw [intervalIntegral.integral_mul_const, heval_exp]
    _ ≤ example3Witness δ t := hmono

/-- **Example 3** (no `L^p`-close linear solution): for `1 ≤ p < q ≤ ∞` and `δ ∈ (p, q)`, no
solution `x` of `x' = -x` satisfies `x - y ∈ L^p([0, ∞))`. -/
theorem example3_no_lp_sol {p q : ℝ≥0∞} {δ : ℝ} (hp1 : 1 ≤ p) (hpq : p < q)
    (hpδ : p.toReal < δ) {x : ℝ → ℝ}
    (hx : IsLinearSol (fun _ : ℝ ↦ -ContinuousLinearMap.id ℝ ℝ) x) :
    ¬ MemLp (x - example3Witness δ) p halfLineVol := by
  intro hx_mem
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hp_top : p ≠ ∞ := (lt_of_lt_of_le hpq le_top).ne
  have hp1_real : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp1
  have hp_pos : 0 < p.toReal := zero_lt_one.trans_le hp1_real
  have hδ_pos : 0 < δ := hp_pos.trans hpδ
  have hδ1 : 1 < δ := hp1_real.trans_lt hpδ
  have hx_eq : ∀ t ≥ 0, x t = Real.exp (-t) * x 0 := by
    intro t ht
    have h0 := hx.eq_evolFamily continuousOn_const ht le_rfl
    have hev : evolFamily (fun _ : ℝ ↦ -ContinuousLinearMap.id ℝ ℝ) t 0 =
        Real.exp (-t) • ContinuousLinearMap.id ℝ ℝ := by
      simpa using evolFamily_smul_id (-1) ht le_rfl
    rw [h0, hev]; simp
  set c₁ : ℝ := (1 - Real.exp (-1)) / 2
  have hc₁_pos : 0 < c₁ := by
    dsimp [c₁]
    have : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  set M : ℝ := 2 * |x 0| + 1
  have hM_pos : 0 < M := by dsimp [M]; positivity
  set T₀ : ℝ := max 1 (2 * Real.log (M / c₁))
  have hT₀_ge1 : 1 ≤ T₀ := le_max_left _ _
  have hT₀_pos : 0 < T₀ := zero_lt_one.trans_le hT₀_ge1
  have hlow : ∀ t ≥ T₀, c₁ * (1 + t) ^ (-(1 / δ)) ≤ ‖(x - example3Witness δ) t‖ := by
    intro t ht
    have ht1 : 1 ≤ t := hT₀_ge1.trans ht
    have ht0 : 0 ≤ t := zero_le_one.trans ht1
    have hpow_pos : 0 < (1 + t) ^ (-(1 / δ)) := one_add_rpow_neg_pos ht0
    have hy_ge : 2 * c₁ * (1 + t) ^ (-(1 / δ)) ≤ example3Witness δ t := by
      have hc : 2 * c₁ = 1 - Real.exp (-1) := by dsimp [c₁]; ring
      rw [hc]; exact example3Witness_ge hδ_pos ht1
    have h1t_le : (1 + t) ^ (1 / δ) ≤ 2 * Real.exp (t / 2) := by
      have hpow1 : (1 + t) ^ (1 / δ) ≤ 1 + t := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by linarith)
          ((div_le_one hδ_pos).mpr hδ1.le)
      have hexp2 : t / 2 + 1 ≤ Real.exp (t / 2) := Real.add_one_le_exp (t / 2)
      linarith
    have hlog : Real.log (M / c₁) ≤ t / 2 := by
      have h2 := (le_max_right (1 : ℝ) (2 * Real.log (M / c₁))).trans ht
      linarith
    have hexp_half : M * Real.exp (-t / 2) ≤ c₁ := by
      have hexp_ge : M / c₁ ≤ Real.exp (t / 2) :=
        (Real.exp_log (div_pos hM_pos hc₁_pos)).symm.trans_le (Real.exp_le_exp.mpr hlog)
      have h1 : M ≤ c₁ * Real.exp (t / 2) := by
        linarith [(div_le_iff₀ hc₁_pos).mp hexp_ge, mul_comm c₁ (Real.exp (t / 2))]
      have hcancel : Real.exp (t / 2) * Real.exp (-t / 2) = 1 := by
        rw [← Real.exp_add]
        have : t / 2 + -t / 2 = 0 := by ring
        rw [this, Real.exp_zero]
      calc M * Real.exp (-t / 2) ≤ (c₁ * Real.exp (t / 2)) * Real.exp (-t / 2) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = c₁ * (Real.exp (t / 2) * Real.exp (-t / 2)) := by ring
        _ = c₁ := by rw [hcancel, mul_one]
    have hx_le : |x t| ≤ c₁ * (1 + t) ^ (-(1 / δ)) := by
      rw [hx_eq t ht0, abs_mul, abs_of_pos (Real.exp_pos (-t))]
      have hprod1 : (1 + t) ^ (1 / δ) * (1 + t) ^ (-(1 / δ)) = 1 := by
        rw [← Real.rpow_add (by linarith), add_neg_cancel, Real.rpow_zero]
      have h_one_le : (1 : ℝ) ≤ 2 * Real.exp (t / 2) * (1 + t) ^ (-(1 / δ)) := by
        have hmul := mul_le_mul_of_nonneg_right h1t_le hpow_pos.le
        linarith
      have h_half_le : Real.exp (-t / 2) ≤ 2 * (1 + t) ^ (-(1 / δ)) := by
        have hmul := mul_le_mul_of_nonneg_left h_one_le (Real.exp_pos (-t / 2)).le
        have hcancel : Real.exp (-t / 2) * Real.exp (t / 2) = 1 := by
          rw [← Real.exp_add]
          have : -t / 2 + t / 2 = 0 := by ring
          rw [this, Real.exp_zero]
        have hexp_id : Real.exp (-t / 2) * (2 * Real.exp (t / 2) * (1 + t) ^ (-(1 / δ))) =
            2 * (Real.exp (-t / 2) * Real.exp (t / 2)) * (1 + t) ^ (-(1 / δ)) := by ring
        rw [hexp_id, hcancel, mul_one] at hmul
        linarith
      have hexp_split : Real.exp (-t) = Real.exp (-t / 2) * Real.exp (-t / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      have h_x0 : 2 * |x 0| * Real.exp (-t / 2) ≤ M * Real.exp (-t / 2) :=
        mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (Real.exp_pos _).le
      calc Real.exp (-t) * |x 0|
          = (|x 0| * Real.exp (-t / 2)) * Real.exp (-t / 2) := by rw [hexp_split]; ring
        _ ≤ (|x 0| * Real.exp (-t / 2)) * (2 * (1 + t) ^ (-(1 / δ))) :=
            mul_le_mul_of_nonneg_left h_half_le (by positivity)
        _ = (2 * |x 0| * Real.exp (-t / 2)) * (1 + t) ^ (-(1 / δ)) := by ring
        _ ≤ (M * Real.exp (-t / 2)) * (1 + t) ^ (-(1 / δ)) :=
            mul_le_mul_of_nonneg_right h_x0 hpow_pos.le
        _ ≤ c₁ * (1 + t) ^ (-(1 / δ)) :=
            mul_le_mul_of_nonneg_right hexp_half hpow_pos.le
    have hxt_le : x t ≤ c₁ * (1 + t) ^ (-(1 / δ)) := (le_abs_self _).trans hx_le
    rw [Pi.sub_apply, Real.norm_eq_abs]
    exact (by linarith : c₁ * (1 + t) ^ (-(1 / δ)) ≤ example3Witness δ t - x t).trans
      ((le_abs_self _).trans_eq (abs_sub_comm _ _))
  have hexp_ge : -1 ≤ -(p.toReal / δ) := by
    have h1 : p.toReal / δ < 1 := (div_lt_one hδ_pos).mpr hpδ
    linarith
  have hnot_int1 : ¬ IntegrableOn (fun u : ℝ ↦ u ^ (-(p.toReal / δ))) (Ioi (1 + T₀)) volume :=
    not_integrableOn_Ioi_rpow_of_neg_one_le hexp_ge
  have hnot_int0 : ¬ IntegrableOn (fun t : ℝ ↦ (1 + t) ^ (-(p.toReal / δ))) (Ioi T₀) volume := by
    intro hint0
    have hmp := measurePreserving_add_left volume (1 : ℝ)
    have hpre : (fun t : ℝ ↦ 1 + t) ⁻¹' Ioi (1 + T₀) = Ioi T₀ := by ext t; simp
    rw [← hpre] at hint0
    exact hnot_int1
      ((hmp.integrableOn_comp_preimage (measurableEmbedding_addLeft (1 : ℝ))).mp hint0)
  have hmeas_rpow : AEStronglyMeasurable (fun t : ℝ ↦ (1 + t) ^ (-(p.toReal / δ)))
      (volume.restrict (Ioi T₀)) :=
    ((continuousOn_one_add_rpow _).mono fun _ (ht : _ ∈ Ioi T₀) ↦
      (hT₀_pos.trans ht).le).aestronglyMeasurable measurableSet_Ioi
  have hlint_rpow_top : ∫⁻ t in Ioi T₀, ENNReal.ofReal ((1 + t) ^ (-(p.toReal / δ))) = ∞ := by
    by_contra hne_top
    have hfin : HasFiniteIntegral (fun t : ℝ ↦ (1 + t) ^ (-(p.toReal / δ)))
        (volume.restrict (Ioi T₀)) := by
      rw [hasFiniteIntegral_iff_ofReal]
      · exact lt_top_iff_ne_top.mpr hne_top
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : T₀ < t)
        exact Real.rpow_nonneg (by linarith [hT₀_pos.trans ht]) _
    exact hnot_int0 ⟨hmeas_rpow, hfin⟩
  have hlint_top : ∫⁻ t : ℝ, ‖(x - example3Witness δ) t‖ₑ ^ p.toReal ∂halfLineVol = ∞ := by
    rw [eq_top_iff]
    have hc1_rpow_pos : 0 < c₁ ^ p.toReal := Real.rpow_pos_of_pos hc₁_pos _
    have hc1_ne_zero : ENNReal.ofReal (c₁ ^ p.toReal) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr hc1_rpow_pos).ne'
    have hsub : Ioi T₀ ⊆ Ici (0 : ℝ) := fun _ (ht : T₀ < _) ↦ (hT₀_pos.trans ht).le
    have hle1 : ∫⁻ t in Ioi T₀, ‖(x - example3Witness δ) t‖ₑ ^ p.toReal ≤
        ∫⁻ t : ℝ, ‖(x - example3Witness δ) t‖ₑ ^ p.toReal ∂halfLineVol :=
      lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl
    have hle2 : ENNReal.ofReal (c₁ ^ p.toReal) *
        ∫⁻ t in Ioi T₀, ENNReal.ofReal ((1 + t) ^ (-(p.toReal / δ))) ≤
        ∫⁻ t in Ioi T₀, ‖(x - example3Witness δ) t‖ₑ ^ p.toReal := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' measurableSet_Ioi fun t (ht : T₀ < t) ↦ ?_
      have ht0 : 0 ≤ t := (hT₀_pos.trans ht).le
      have hpow_pos : 0 < (1 + t) ^ (-(1 / δ)) := one_add_rpow_neg_pos ht0
      have hlow_t : c₁ * (1 + t) ^ (-(1 / δ)) ≤ ‖(x - example3Witness δ) t‖ := hlow t ht.le
      calc ENNReal.ofReal (c₁ ^ p.toReal) * ENNReal.ofReal ((1 + t) ^ (-(p.toReal / δ)))
          = ENNReal.ofReal ((c₁ * (1 + t) ^ (-(1 / δ))) ^ p.toReal) := by
              rw [← ENNReal.ofReal_mul hc1_rpow_pos.le, Real.mul_rpow hc₁_pos.le hpow_pos.le,
                ← Real.rpow_mul (by linarith)]
              congr 3; ring
        _ = ENNReal.ofReal (c₁ * (1 + t) ^ (-(1 / δ))) ^ p.toReal :=
              (ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hc₁_pos.le hpow_pos.le) hp_pos.le).symm
        _ ≤ ‖(x - example3Witness δ) t‖ₑ ^ p.toReal := by
              refine ENNReal.rpow_le_rpow ?_ hp_pos.le
              rw [← ofReal_norm]
              exact ENNReal.ofReal_le_ofReal hlow_t
    rw [hlint_rpow_top, ENNReal.mul_top hc1_ne_zero] at hle2
    exact hle2.trans hle1
  have hlt := hx_mem.eLpNorm_lt_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hx_mem.aestronglyMeasurable, hlint_top,
    ENNReal.top_rpow_of_pos (one_div_pos.mpr hp_pos)] at hlt
  exact lt_irrefl ∞ hlt

/-- **Example 3** (`p < q` counterexample): for `1 ≤ p < q ≤ ∞`, the linear scalar contraction
`x' = -x` on `[0, ∞)` does NOT admit $(L^p, L^q)$ Hyers–Ulam stability. -/
theorem example3_counterexample_p_lt_q {p q : ℝ≥0∞} (hp1 : 1 ≤ p) (hpq : p < q) :
    ¬ HasLpqHyersUlamStability (fun _ : ℝ ↦ -ContinuousLinearMap.id ℝ ℝ) (fun _ _ ↦ 0) p q := by
  rintro ⟨L, hL⟩
  have hp_top : p ≠ ∞ := (lt_of_lt_of_le hpq le_top).ne
  set δ : ℝ := (p.toReal + (if q = ∞ then p.toReal + 2 else q.toReal)) / 2
  have hpδ : p.toReal < δ := by
    dsimp [δ]
    split_ifs with hq_top
    · linarith
    · have hpq_real : p.toReal < q.toReal := (ENNReal.toReal_lt_toReal hp_top hq_top).2 hpq
      linarith
  have hq_cond : q = ∞ ∨ δ < q.toReal := by
    rcases eq_or_ne q ∞ with rfl | hq_top
    · exact Or.inl rfl
    · right
      have hpq_real : p.toReal < q.toReal := (ENNReal.toReal_lt_toReal hp_top hq_top).2 hpq
      dsimp [δ]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hq_top]; linarith
  obtain ⟨hy_c1, hy_ode⟩ := example3_sol_isC1_and_ode δ
  have hres_mem : MemLp
      (fun t ↦ derivWithin (example3Witness δ) (Ici 0) t -
        (fun _ : ℝ ↦ -ContinuousLinearMap.id ℝ ℝ) t (example3Witness δ t) - (0 : ℝ))
      q halfLineVol := by
    simpa using example3_residual_memLp hp1 hpq hpδ hq_cond
  set ε : ℝ := (eLpNorm
      (fun t ↦ derivWithin (example3Witness δ) (Ici 0) t -
        (fun _ : ℝ ↦ -ContinuousLinearMap.id ℝ ℝ) t (example3Witness δ t) - (0 : ℝ))
      q halfLineVol).toReal + 1
  have hε_pos : 0 < ε := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one
  have hres_norm : eLpNorm
      (fun t ↦ derivWithin (example3Witness δ) (Ici 0) t -
        (fun _ : ℝ ↦ -ContinuousLinearMap.id ℝ ℝ) t (example3Witness δ t) - (0 : ℝ))
      q halfLineVol ≤ ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_toReal hres_mem.eLpNorm_lt_top.ne]
    exact ENNReal.ofReal_le_ofReal (by dsimp [ε]; linarith)
  obtain ⟨x, hx_sol, hx_mem, _⟩ :=
    hL.2 ε hε_pos (example3Witness δ) hy_c1 hres_mem hres_norm
  exact example3_no_lp_sol hp1 hpq hpδ (isSemilinearSol_zero_iff.mp hx_sol) hx_mem

end ExampleThree

end Papers.arxiv_2409_14108
