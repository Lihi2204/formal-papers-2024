module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris. J. Oates, Toni Karvonen, Aretha L.
   Teckentrup, Marina Strocchi, Steven A. Niederer, "Probabilistic Richardson Extrapolation",
   arXiv:2401.07562 (v1), https://arxiv.org/abs/2401.07562v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_07562.ObjectivePriorSpace
public import TauCeti.Analysis.Sobolev.Wkp.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Classical
public import TauCeti.Analysis.Sobolev.Wkp.LineDeriv
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# Central Difference Approximation and Sobolev Regularity Verification

This module formalizes the central difference numerical differentiation example and the verification
of its cubic-remainder and Sobolev regularity assumptions from Section 2.4 and Appendix B.6 of
Oates, Karvonen, Teckentrup, Strocchi, and
Niederer, *Probabilistic Richardson Extrapolation* (`arXiv:2401.07562v1`), proved under standard
Lean axioms.

## Source correspondence & main declarations

* **Section 2.4 (Example 5)**: `centralDifference`,
  `centralDifference_zero`, `centralDifference_of_ne_zero`, `hasDerivAt_of_cubic_expansion`,
  `deriv_eq_of_cubic_expansion`, `centralDifference_normalizedError_decomp`,
  `centralDifference_normalizedError_eq`, `centralDifference_eq_add_sq_mul`,
  `centralDifference_mem_naInformedSpace`, `zero_mem_closure_ne_zero_Ico`,
  `zero_mem_closure_ne_zero_Icc`, `not_centralDifference_normalizedError_eq_sub_on_testFun`.
* **Appendix B.6 — Cubic expansion & analytic power series**:
  `finiteDiffTestAnalytic`, `finiteDiffTestRamp`, `finiteDiffTestFun`,
  `hasDerivAt_finiteDiffTestFun_zero`, `deriv_finiteDiffTestFun_zero`, `sinTenSeriesCoeff`,
  `hasSum_sinTenSeriesCoeff`, `summable_abs_sinTenSeriesCoeff`,
  `sinTenSeriesCoeff_shifted_ratio_eq`, `abs_sinTenSeriesCoeff_shifted_le`,
  `tendsto_geometric_shifted_bound_zero`, `finiteDiffAnalyticCubicCoeff`,
  `hasSum_finiteDiffAnalyticCubicCoeff`, `hasSum_even_finiteDiffAnalyticCubicCoeff`,
  `analyticOnNhd_finiteDiffAnalyticCubicCoeff`, `contDiff_finiteDiffAnalyticCubicCoeff`,
  `finiteDiffRampCubicCoeff`, `finiteDiffCubicCoeff`, `finiteDiffTestAnalytic_eq_cubic`,
  `finiteDiffTestFun_eq_cubic`.
* **Appendix B.6 — Weak derivatives & $H^{s+1}(-\delta, \delta)$
  regularity**: `openInterval`, `posRampPow`, `posRampPow_succ_eq_intervalIntegral`,
  `hasWeakLineDerivOn_posRampPow_succ`, `hasWeakLineDerivOn_posRampPow_succ_direction`,
  `rampIteratedWeakDeriv`, `hasWeakLineDerivOn_rampIteratedWeakDeriv`, `rampIteratedWeakDeriv_top`,
  `exists_wkp_posRampPow`, `exists_wkp_finiteDiffRampCubicCoeff`,
  `exists_wkp_finiteDiffAnalyticCubicCoeff`, `exists_wkp_finiteDiffCubicCoeff`,
  `exists_wkp_finiteDiffCubicCoeff_neg`.

## Formalization Notes

* **`arXiv:2401.07562v1`, Section 2.4, Example 5, p. 11 (`document.tex`, line 420)**: Under the
  expansion $\psi(t + x) = c_0 + c_1 x + c_2 x^2 + c_3(x) x^3$, substituting $-x$ yields
  $\psi(t - x) = c_0 - c_1 x + c_2 x^2 - c_3(-x) x^3$, so subtracting gives
  $\psi(t + x) - \psi(t - x) = 2 c_1 x + (c_3(x) + c_3(-x)) x^3$ and normalized error
  $e(x) = (f(x) - f(0)) / x^2 = (c_3(x) + c_3(-x)) / 2$ with a plus sign rather than the printed
  $(c_3(x) - c_3(-x)) / 2$. Because $\mathcal{H}_{k_e}(\mathcal{X})$ is closed under addition as
  well as subtraction, the RKHS membership conclusion holds unchanged. We prove the repaired
  identity (`centralDifference_normalizedError_eq`) and verify on the paper's test function
  $\psi(t) = \sin(10t) + \mathbf{1}_{t > 0} t^{s+4}$ at $t = 0$ that the printed difference formula
  disagrees with the normalized error for every $x > 0$
  (`not_centralDifference_normalizedError_eq_sub_on_testFun`).
-/

public section

open Set Filter Function Matrix MeasureTheory TopologicalSpace intervalIntegral
open scoped Real Topology BigOperators ENNReal NNReal ContDiff

namespace Papers.arxiv_2401_07562

/-! ### 1. Central Difference Approximation, Normalized Error, and RKHS Membership -/
section CentralDifference

/-- The central difference approximation $f(x) = (\psi(t + x) - \psi(t - x)) / (2x)$ for $x \ne 0$,
extended to the target derivative $f(0) = \psi'(t)$ at $x = 0$. -/
noncomputable def centralDifference (ψ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  if x = 0 then deriv ψ t else (ψ (t + x) - ψ (t - x)) / (2 * x)

@[simp] theorem centralDifference_zero (ψ : ℝ → ℝ) (t : ℝ) :
    centralDifference ψ t 0 = deriv ψ t := by simp [centralDifference]

/-- Evaluation of `centralDifference` at nonzero step size $x \ne 0$. -/
theorem centralDifference_of_ne_zero (ψ : ℝ → ℝ) (t : ℝ) {x : ℝ} (hx : x ≠ 0) :
    centralDifference ψ t x = (ψ (t + x) - ψ (t - x)) / (2 * x) := by simp [centralDifference, hx]

@[simp] theorem centralDifference_neg (ψ : ℝ → ℝ) (t x : ℝ) :
    centralDifference ψ t (-x) = centralDifference ψ t x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [centralDifference_of_ne_zero ψ t (neg_ne_zero.mpr hx), centralDifference_of_ne_zero ψ t hx]
    have h1 : t + -x = t - x := by ring
    have h2 : t - -x = t + x := by ring
    rw [h1, h2]; ring

/-- If $\psi(t + x) = c_0 + c_1 x + c_2 x^2 + c_3(x) x^3$ with $c_3$ locally bounded at $0$, then
$\psi$ has derivative $c_1$ at $t$. -/
theorem hasDerivAt_of_cubic_expansion {ψ : ℝ → ℝ} {t c₀ c₁ c₂ : ℝ} {c₃ : ℝ → ℝ}
    (hψ : ∀ x, ψ (t + x) = c₀ + c₁ * x + c₂ * x ^ 2 + c₃ x * x ^ 3)
    (hc₃ : ∃ M, ∀ᶠ x in 𝓝 0, |c₃ x| ≤ M) : HasDerivAt ψ c₁ t := by
  obtain ⟨M, hM⟩ := hc₃
  have h0 : ψ t = c₀ := by simpa using hψ 0
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hsl : (fun x : ℝ ↦ x⁻¹ • (ψ (t + x) - ψ t)) =ᶠ[𝓝[≠] 0]
      fun x ↦ c₁ + (c₂ * x + c₃ x * x ^ 2) := by
    filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0)
    rw [smul_eq_mul, hψ x, h0]; field_simp [hx]; ring
  have hbound : ∀ᶠ x in 𝓝[≠] (0 : ℝ), ‖c₂ * x + c₃ x * x ^ 2‖ ≤ |c₂| * |x| + |M| * x ^ 2 := by
    filter_upwards [nhdsWithin_le_nhds hM] with x hx
    rw [Real.norm_eq_abs]
    refine (abs_add_le _ _).trans (add_le_add (by rw [abs_mul]) ?_)
    rw [abs_mul, abs_pow, sq_abs]
    exact mul_le_mul_of_nonneg_right (hx.trans (le_abs_self M)) (sq_nonneg x)
  have hzero_lim : Tendsto (fun x : ℝ ↦ |c₂| * |x| + |M| * x ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have hcont : Continuous fun x : ℝ ↦ |c₂| * |x| + |M| * x ^ 2 := by fun_prop
    simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  refine Tendsto.congr' hsl.symm ?_
  simpa only [add_zero] using tendsto_const_nhds.add (squeeze_zero_norm' hbound hzero_lim)

/-- If $\psi(t + x) = c_0 + c_1 x + c_2 x^2 + c_3(x) x^3$ and $c_3$ is continuous at $0$, then
$\psi'(t) = c_1$. -/
theorem deriv_eq_of_cubic_expansion {ψ : ℝ → ℝ} {t c₀ c₁ c₂ : ℝ} {c₃ : ℝ → ℝ}
    (hψ : ∀ x, ψ (t + x) = c₀ + c₁ * x + c₂ * x ^ 2 + c₃ x * x ^ 3)
    (hc₃ : ContinuousAt c₃ 0) : deriv ψ t = c₁ := by
  refine (hasDerivAt_of_cubic_expansion hψ ⟨|c₃ 0| + 1, ?_⟩).deriv
  refine (Metric.tendsto_nhds.mp hc₃.tendsto 1 zero_lt_one).mono fun x hx ↦ ?_
  rw [Real.dist_eq] at hx
  linarith [abs_sub_abs_le_abs_sub (c₃ x) (c₃ 0)]

/-- Direct quotient decomposition of $(f(x) - f(0)) / x^2$ for $x \ne 0$. -/
theorem centralDifference_normalizedError_decomp (ψ : ℝ → ℝ) (t : ℝ) {x : ℝ} (hx : x ≠ 0) :
    (centralDifference ψ t x - centralDifference ψ t 0) / x ^ 2 =
      (ψ (t + x) - ψ (t - x)) / (2 * x * x ^ 2) - deriv ψ t / x ^ 2 := by
  rw [centralDifference_of_ne_zero ψ t hx, centralDifference_zero]; field_simp [hx]

/-- **Normalized-error identity for central differences**: if $\psi(t + x) = c_0 + c_1 x +
c_2 x^2 + c_3(x) x^3$ and $\psi'(t) = c_1$, then for every $x \ne 0$, $(f(x) - f(0)) / x^2 =
(c_3(x) + c_3(-x)) / 2$. -/
theorem centralDifference_normalizedError_eq {ψ : ℝ → ℝ} {t c₀ c₁ c₂ : ℝ} {c₃ : ℝ → ℝ}
    (hψ : ∀ x, ψ (t + x) = c₀ + c₁ * x + c₂ * x ^ 2 + c₃ x * x ^ 3)
    (hd : deriv ψ t = c₁) {x : ℝ} (hx : x ≠ 0) :
    (centralDifference ψ t x - centralDifference ψ t 0) / x ^ 2 = (c₃ x + c₃ (-x)) / 2 := by
  have hminus : t - x = t + -x := by ring
  rw [centralDifference_of_ne_zero ψ t hx, centralDifference_zero, hd, hminus, hψ x, hψ (-x)]
  field_simp [hx]; ring

/-- Global centered error expansion $f(x) = c_1 + x^2 (c_3(x) + c_3(-x)) / 2$ on $\mathbb{R}$. -/
theorem centralDifference_eq_add_sq_mul {ψ : ℝ → ℝ} {t c₀ c₁ c₂ : ℝ} {c₃ : ℝ → ℝ}
    (hψ : ∀ x, ψ (t + x) = c₀ + c₁ * x + c₂ * x ^ 2 + c₃ x * x ^ 3)
    (hd : deriv ψ t = c₁) (x : ℝ) :
    centralDifference ψ t x = c₁ + x ^ 2 * ((c₃ x + c₃ (-x)) / 2) := by
  by_cases hx : x = 0
  · simp [hx, hd]
  · have hnorm := centralDifference_normalizedError_eq hψ hd hx
    rw [centralDifference_zero, hd, div_eq_iff (pow_ne_zero 2 hx)] at hnorm; linarith

/-- **Objective-prior RKHS membership of the central difference approximation**: when
$x \mapsto c_3(x)$ and $x \mapsto c_3(-x)$ agree on $\{x \in \mathcal{X} \mid x \ne 0\}$ with
$e_+, e_- \in \mathcal{H}_{k_e}(\mathcal{X})$, the central difference map lies in `naInformedSpace`
for $b(x) = x^2$ with seminorm at most $(\|e_+\| + \|e_-\|) / 2$. -/
theorem centralDifference_mem_naInformedSpace {ψ : ℝ → ℝ} {t c₀ c₁ c₂ : ℝ} {c₃ : ℝ → ℝ}
    (hψ : ∀ x, ψ (t + x) = c₀ + c₁ * x + c₂ * x ^ 2 + c₃ x * x ^ 3)
    (hd : deriv ψ t = c₁) {X : Set ℝ} (h0 : (0 : ℝ) ∈ X)
    (hz₀ : (⟨0, h0⟩ : X) ∈ closure {x : X | x ≠ ⟨0, h0⟩})
    {ke : X → X → ℝ} (hke : Matrix.PosSemidef ke) (hke_cont : Continuous (Function.uncurry ke)) :
    let : RKHS ℝ hke.KolmogorovSpace X ℝ := hke.rkhs
    let hkb := posSemidef_scaledErrorKernel (fun x : X ↦ (x : ℝ) ^ 2) hke
    let : RKHS ℝ hkb.KolmogorovSpace X ℝ := hkb.rkhs
    ∀ (ePlus eMinus : hke.KolmogorovSpace),
      (∀ x : X, (x : ℝ) ≠ 0 → ePlus x = c₃ x.1) →
      (∀ x : X, (x : ℝ) ≠ 0 → eMinus x = c₃ (-x.1)) →
      (fun x : X ↦ centralDifference ψ t x.1) ∈ naInformedSpace hkb.KolmogorovSpace ∧
        naInformedSeminorm hkb.KolmogorovSpace ⟨0, h0⟩
          (fun x : X ↦ centralDifference ψ t x.1) ≤ (‖ePlus‖ + ‖eMinus‖) / 2 := by
  intro _ hkb _ ePlus eMinus hePlus heMinus
  have hb_dense : Dense {x : X | (x : ℝ) ^ 2 ≠ 0} :=
    dense_ne_zero_of_mem_closure (fun x hx ↦ pow_ne_zero 2 fun h ↦ hx (Subtype.ext h)) hz₀
  have hb₀ : ((⟨0, h0⟩ : X) : ℝ) ^ 2 = 0 := by norm_num
  let e : hke.KolmogorovSpace := (2 : ℝ)⁻¹ • (ePlus + eMinus)
  have hfeq : (fun x : X ↦ centralDifference ψ t x.1) = fun x : X ↦ c₁ + (x : ℝ) ^ 2 * e x := by
    ext x; rw [centralDifference_eq_add_sq_mul hψ hd x.1]
    by_cases hx : (x : ℝ) = 0
    · simp [hx]
    · have he : e x = (c₃ x.1 + c₃ (-x.1)) / 2 := by
        change ((2 : ℝ)⁻¹ • (ePlus + eMinus)) x = _
        rw [RKHS.coe_smul, Pi.smul_apply, RKHS.coe_add, Pi.add_apply, smul_eq_mul,
          hePlus x hx, heMinus x hx]; ring
      rw [he]
  obtain ⟨hmem, hsemi⟩ := naInformedSeminorm_scaledError hke hke_cont hb_dense hb₀ c₁ e
  rw [hfeq]; refine ⟨hmem, hsemi.le.trans ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  linarith [norm_add_le ePlus eMinus]

/-- On $[0, \delta)$ with $\delta > 0$, $0$ lies in the closure of $\{x \mid x \ne 0\}$. -/
theorem zero_mem_closure_ne_zero_Ico {δ : ℝ} (hδ : 0 < δ) :
    (⟨0, left_mem_Ico.mpr hδ⟩ : Ico (0 : ℝ) δ) ∈
      closure {x : Ico (0 : ℝ) δ | x ≠ ⟨0, left_mem_Ico.mpr hδ⟩} := by
  let u : ℕ → Ico (0 : ℝ) δ := fun n ↦
    ⟨δ / (n + 2 : ℝ), ⟨by positivity, div_lt_self hδ (by linarith [n.cast_nonneg (α := ℝ)])⟩⟩
  have hu : Tendsto u atTop (𝓝 ⟨0, left_mem_Ico.mpr hδ⟩) := tendsto_subtype_rng.mpr <| by
    simpa using tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
  exact mem_closure_of_tendsto hu <| Eventually.of_forall fun n h ↦
    (div_pos hδ (by positivity : (0 : ℝ) < n + 2)).ne' (congrArg Subtype.val h)

/-- On $[0, \delta]$ with $\delta > 0$, $0$ lies in the closure of $\{x \mid x \ne 0\}$. -/
theorem zero_mem_closure_ne_zero_Icc {δ : ℝ} (hδ : 0 < δ) :
    (⟨0, left_mem_Icc.mpr hδ.le⟩ : Icc (0 : ℝ) δ) ∈
      closure {x : Icc (0 : ℝ) δ | x ≠ ⟨0, left_mem_Icc.mpr hδ.le⟩} := by
  let u : ℕ → Icc (0 : ℝ) δ := fun n ↦
    ⟨δ / (n + 2 : ℝ), ⟨by positivity, (div_lt_self hδ (by linarith [n.cast_nonneg (α := ℝ)])).le⟩⟩
  have hu : Tendsto u atTop (𝓝 ⟨0, left_mem_Icc.mpr hδ.le⟩) := tendsto_subtype_rng.mpr <| by
    simpa using tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
  exact mem_closure_of_tendsto hu <| Eventually.of_forall fun n h ↦
    (div_pos hδ (by positivity : (0 : ℝ) < n + 2)).ne' (congrArg Subtype.val h)

end CentralDifference

/-! ### 2. Appendix B.6 Test Function, Power Series Ratio Bound, and Cubic Remainder -/
section TestFunctionAndSeries

/-- The real-analytic trigonometric component $\psi_1(x) = \sin(10x)$. -/
noncomputable def finiteDiffTestAnalytic (x : ℝ) : ℝ := Real.sin (10 * x)

/-- The one-sided finite-smoothness ramp component $\psi_2(x) = \mathbf{1}_{x > 0} x^{s+4}$. -/
noncomputable def finiteDiffTestRamp (s : ℕ) (x : ℝ) : ℝ := if 0 < x then x ^ (s + 4) else 0

/-- The finite-smoothness benchmark function $\psi(x) = \sin(10x) + \mathbf{1}_{x > 0} x^{s+4}$. -/
noncomputable def finiteDiffTestFun (s : ℕ) (x : ℝ) : ℝ :=
  finiteDiffTestAnalytic x + finiteDiffTestRamp s x

/-- The Maclaurin coefficients $\tilde{c}_i$ of $\psi_1(x) = \sin(10x)$. -/
noncomputable def sinTenSeriesCoeff (i : ℕ) : ℝ :=
  if Odd i then (-1 : ℝ) ^ (i / 2) * (10 : ℝ) ^ i / (i.factorial : ℝ) else 0

@[simp] theorem sinTenSeriesCoeff_zero : sinTenSeriesCoeff 0 = 0 := by simp [sinTenSeriesCoeff]
@[simp] theorem sinTenSeriesCoeff_one : sinTenSeriesCoeff 1 = 10 := by norm_num [sinTenSeriesCoeff]
@[simp] theorem sinTenSeriesCoeff_two : sinTenSeriesCoeff 2 = 0 := by simp [sinTenSeriesCoeff]
@[simp] theorem sinTenSeriesCoeff_two_mul (m : ℕ) : sinTenSeriesCoeff (2 * m) = 0 := by
  simp [sinTenSeriesCoeff]

@[simp] theorem sinTenSeriesCoeff_two_mul_add_one (m : ℕ) :
    sinTenSeriesCoeff (2 * m + 1) =
      (-1 : ℝ) ^ m * (10 : ℝ) ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ) := by
  have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
  have hdiv : (2 * m + 1) / 2 = m := by omega
  simp [sinTenSeriesCoeff, hodd, hdiv]

private lemma abs_sinTenSeriesCoeff_le (i : ℕ) :
    |sinTenSeriesCoeff i| ≤ (10 : ℝ) ^ i / (i.factorial : ℝ) := by
  by_cases hodd : Odd i
  · simp only [sinTenSeriesCoeff, hodd, ↓reduceIte, abs_div, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10), Nat.abs_cast]
    exact le_rfl
  · simp only [sinTenSeriesCoeff, hodd, ↓reduceIte, abs_zero]; positivity

private lemma abs_sinTenSeriesCoeff_add_three_le (j : ℕ) :
    |sinTenSeriesCoeff (j + 3)| ≤ (10 : ℝ) ^ 3 * (10 : ℝ) ^ j / (j.factorial : ℝ) := by
  have hfac : (j.factorial : ℝ) ≤ ((j + 3).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.le_add_right j 3)
  refine (abs_sinTenSeriesCoeff_le (j + 3)).trans ?_
  rw [pow_add, mul_comm ((10 : ℝ) ^ j)]
  exact div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr j.factorial_pos) hfac

/-- Absolute convergence of $\sum_{i=0}^\infty \tilde{c}_i x^i$ for every $x \in \mathbb{R}$. -/
theorem summable_abs_sinTenSeriesCoeff (x : ℝ) :
    Summable fun i : ℕ ↦ |sinTenSeriesCoeff i * x ^ i| := by
  refine .of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun i ↦ ?_)
    (Real.summable_pow_div_factorial (10 * |x|))
  rw [abs_mul, abs_pow, mul_pow]
  exact (mul_le_mul_of_nonneg_right (abs_sinTenSeriesCoeff_le i)
    (pow_nonneg (abs_nonneg x) i)).trans_eq (div_mul_eq_mul_div _ _ _)

/-- Convergent Maclaurin series representation $\psi_1(x) = \sum_{i=0}^\infty \tilde{c}_i x^i$. -/
theorem hasSum_sinTenSeriesCoeff (x : ℝ) :
    HasSum (fun i : ℕ ↦ sinTenSeriesCoeff i * x ^ i) (finiteDiffTestAnalytic x) := by
  have hinj : Injective (fun m : ℕ ↦ 2 * m + 1) :=
    fun a b (h : 2 * a + 1 = 2 * b + 1) ↦ by omega
  rw [← hinj.hasSum_iff]
  · refine (Real.hasSum_sin (10 * x)).congr_fun fun m ↦ ?_
    simp only [Function.comp_apply, sinTenSeriesCoeff_two_mul_add_one, mul_pow]; ring
  · intro i hi
    rcases Nat.even_or_odd' i with ⟨m, rfl | rfl⟩
    · simp
    · exact (hi ⟨m, rfl⟩).elim

/-- Exact termwise power-series ratio identity $|\tilde{c}_i x^{i-3}| / |\tilde{c}_i \varepsilon^i|
= |x|^{-3} |x / \varepsilon|^i$ for $i \ge 3$ and $x, \varepsilon \ne 0$. -/
theorem sinTenSeriesCoeff_shifted_ratio_eq {ε x : ℝ} (hε : 0 < ε) (hx : x ≠ 0) {i : ℕ}
    (hi : 3 ≤ i) (hc : sinTenSeriesCoeff i ≠ 0) :
    |sinTenSeriesCoeff i * x ^ (i - 3)| / |sinTenSeriesCoeff i * ε ^ i| =
      (1 / |x| ^ 3) * |x / ε| ^ i := by
  have hxi : |x| ^ i = |x| ^ (i - 3) * |x| ^ 3 := by rw [← pow_add, Nat.sub_add_cancel hi]
  have hxpos : |x| ≠ 0 := abs_ne_zero.mpr hx
  have hεpos : |ε| ≠ 0 := abs_ne_zero.mpr hε.ne'
  have hcpos : |sinTenSeriesCoeff i| ≠ 0 := abs_ne_zero.mpr hc
  rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_div, div_pow, mul_div_mul_left _ _ hcpos, hxi]
  field_simp [hxpos, hεpos]

/-- Termwise comparison bound on $[-\varepsilon/2, \varepsilon/2]$: for $x \ne 0$,
$|x| \le \varepsilon / 2$, and $i \ge 3$, $|\tilde{c}_i x^{i-3}| \le |\tilde{c}_i \varepsilon^i|
|x|^{-3} 2^{-i}$. -/
theorem abs_sinTenSeriesCoeff_shifted_le {ε x : ℝ} (hε : 0 < ε) (hx : x ≠ 0) (hxε : |x| ≤ ε / 2)
    {i : ℕ} (hi : 3 ≤ i) :
    |sinTenSeriesCoeff i * x ^ (i - 3)| ≤
      |sinTenSeriesCoeff i * ε ^ i| * ((1 / |x| ^ 3) * (1 / 2 : ℝ) ^ i) := by
  have hxi : |x| ^ (i - 3) * |x| ^ 3 = |x| ^ i := by rw [← pow_add, Nat.sub_add_cancel hi]
  have hx3 : 0 < |x| ^ 3 := pow_pos (abs_pos.mpr hx) 3
  have hxpow : |x| ^ i ≤ (ε / 2) ^ i := pow_le_pow_left₀ (abs_nonneg x) hxε i
  rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos hε]
  calc
    |sinTenSeriesCoeff i| * |x| ^ (i - 3)
      = |sinTenSeriesCoeff i| * (|x| ^ i / |x| ^ 3) := by
        rw [← hxi, mul_div_cancel_right₀ _ hx3.ne']
    _ ≤ |sinTenSeriesCoeff i| * ((ε / 2) ^ i / |x| ^ 3) := by gcongr
    _ = |sinTenSeriesCoeff i| * ε ^ i * ((1 / |x| ^ 3) * (1 / 2 : ℝ) ^ i) := by
        rw [div_pow, div_pow, one_pow]; ring

/-- Geometric decay $|x|^{-3} 2^{-i} \to 0$ as $i \to \infty$ for shifted Maclaurin ratios. -/
theorem tendsto_geometric_shifted_bound_zero (x : ℝ) :
    Tendsto (fun i : ℕ ↦ (1 / |x| ^ 3) * (1 / 2 : ℝ) ^ i) atTop (𝓝 0) := by
  have hnn : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hlt : (1 / 2 : ℝ) < 1 := by norm_num
  simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hnn hlt)

/-- The shifted analytic cubic remainder $c_{3,1}(x) = \sum_{j=0}^\infty \tilde{c}_{j+3} x^j$. -/
noncomputable def finiteDiffAnalyticCubicCoeff (x : ℝ) : ℝ :=
  ∑' j : ℕ, sinTenSeriesCoeff (j + 3) * x ^ j

/-- Global series convergence of $c_{3,1}(x) = \sum_{j=0}^\infty \tilde{c}_{j+3} x^j$. -/
theorem hasSum_finiteDiffAnalyticCubicCoeff (x : ℝ) :
    HasSum (fun j : ℕ ↦ sinTenSeriesCoeff (j + 3) * x ^ j) (finiteDiffAnalyticCubicCoeff x) := by
  refine Summable.hasSum <| .of_norm_bounded
    (g := fun j : ℕ ↦ (10 : ℝ) ^ 3 * ((10 * |x|) ^ j / (j.factorial : ℝ)))
    ((Real.summable_pow_div_factorial (10 * |x|)).mul_left _) fun j ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, mul_pow]
  exact (mul_le_mul_of_nonneg_right (abs_sinTenSeriesCoeff_add_three_le j)
    (pow_nonneg (abs_nonneg x) j)).trans_eq (by ring)

/-- Explicit even-power series expansion
$c_{3,1}(x) = \sum_{m=0}^\infty (-1)^{m+1} 10^{2m+3} x^{2m} / (2m+3)!$. -/
theorem hasSum_even_finiteDiffAnalyticCubicCoeff (x : ℝ) :
    HasSum (fun m : ℕ ↦
        (-1 : ℝ) ^ (m + 1) * (10 : ℝ) ^ (2 * m + 3) / ((2 * m + 3).factorial : ℝ) * x ^ (2 * m))
      (finiteDiffAnalyticCubicCoeff x) := by
  have hinj : Injective (fun m : ℕ ↦ 2 * m) := fun a b (h : 2 * a = 2 * b) ↦ by omega
  have heven : HasSum (fun m : ℕ ↦ sinTenSeriesCoeff (2 * m + 3) * x ^ (2 * m))
      (finiteDiffAnalyticCubicCoeff x) := by
    refine (hinj.hasSum_iff (f := fun j ↦ sinTenSeriesCoeff (j + 3) * x ^ j) ?_).mpr
      (hasSum_finiteDiffAnalyticCubicCoeff x)
    intro j hj; rcases Nat.even_or_odd' j with ⟨m, rfl | rfl⟩
    · exact (hj ⟨m, rfl⟩).elim
    · have h2 : 2 * m + 1 + 3 = 2 * (m + 2) := by omega
      rw [h2, sinTenSeriesCoeff_two_mul, zero_mul]
  refine heven.congr_fun fun m ↦ ?_
  have hidx : 2 * m + 3 = 2 * (m + 1) + 1 := by omega
  rw [hidx, sinTenSeriesCoeff_two_mul_add_one]

@[simp] theorem finiteDiffAnalyticCubicCoeff_neg (x : ℝ) :
    finiteDiffAnalyticCubicCoeff (-x) = finiteDiffAnalyticCubicCoeff x := by
  refine (hasSum_even_finiteDiffAnalyticCubicCoeff (-x)).unique ?_
  refine (hasSum_even_finiteDiffAnalyticCubicCoeff x).congr_fun fun m ↦ ?_
  rw [pow_mul, pow_mul, neg_sq]

/-- Exact cubic expansion $\sin(10x) = 10x + c_{3,1}(x) x^3$ for every $x \in \mathbb{R}$. -/
theorem finiteDiffTestAnalytic_eq_cubic (x : ℝ) :
    finiteDiffTestAnalytic x = 10 * x + finiteDiffAnalyticCubicCoeff x * x ^ 3 := by
  have hshift := (hasSum_nat_add_iff' 3).mpr (hasSum_sinTenSeriesCoeff x)
  have hinit : ∑ i ∈ Finset.range 3, sinTenSeriesCoeff i * x ^ i = 10 * x := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]; simp
  rw [hinit] at hshift
  have hmul : HasSum (fun j : ℕ ↦ sinTenSeriesCoeff (j + 3) * x ^ (j + 3))
      (finiteDiffAnalyticCubicCoeff x * x ^ 3) := by
    refine ((hasSum_finiteDiffAnalyticCubicCoeff x).mul_right (x ^ 3)).congr_fun fun j ↦ ?_
    rw [pow_add]; ring
  linarith [hshift.unique hmul]

/-- The analytic cubic remainder $c_{3,1}$ is real-analytic on all of $\mathbb{R}$. -/
theorem analyticOnNhd_finiteDiffAnalyticCubicCoeff :
    AnalyticOnNhd ℝ finiteDiffAnalyticCubicCoeff univ := by
  let p := FormalMultilinearSeries.ofScalars ℝ fun j ↦ sinTenSeriesCoeff (j + 3)
  have hrad : p.radius = (⊤ : ℝ≥0∞) := by
    refine p.radius_eq_top_of_summable_norm fun r ↦ ?_
    refine .of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ ?_)
      ((Real.summable_pow_div_factorial (10 * (r : ℝ))).mul_left ((10 : ℝ) ^ 3))
    rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs, mul_pow]
    exact (mul_le_mul_of_nonneg_right (abs_sinTenSeriesCoeff_add_three_le j)
      (pow_nonneg r.coe_nonneg j)).trans_eq (by ring)
  have hpos : (0 : ℝ≥0∞) < p.radius := by rw [hrad]; exact ENNReal.zero_lt_top
  have hp_ball : HasFPowerSeriesOnBall p.sum p 0 (⊤ : ℝ≥0∞) :=
    hrad ▸ p.hasFPowerSeriesOnBall hpos
  have han : AnalyticOnNhd ℝ p.sum univ := by
    simpa only [Metric.eball_top] using hp_ball.analyticOnNhd
  have hfun : p.sum = finiteDiffAnalyticCubicCoeff := funext fun x ↦
    tsum_congr fun j ↦ (FormalMultilinearSeries.ofScalars_apply_eq _ x j).trans (smul_eq_mul _ _)
  rwa [hfun] at han

/-- Smoothness (and real-analyticity) of `finiteDiffAnalyticCubicCoeff` at every regularity order
$n \in \mathbb{N}_\infty^\omega$. -/
theorem contDiff_finiteDiffAnalyticCubicCoeff {n : WithTop ℕ∞} :
    ContDiff ℝ n finiteDiffAnalyticCubicCoeff :=
  analyticOnNhd_finiteDiffAnalyticCubicCoeff.contDiff

/-- The one-sided ramp cubic remainder $c_{3,2}(x) = \mathbf{1}_{x > 0} x^{s+1}$. -/
noncomputable def finiteDiffRampCubicCoeff (s : ℕ) (x : ℝ) : ℝ :=
  if 0 < x then x ^ (s + 1) else 0

/-- The total cubic remainder $c_3(x) = c_{3,1}(x) + \mathbf{1}_{x > 0} x^{s+1}$ of $\psi(x)$. -/
noncomputable def finiteDiffCubicCoeff (s : ℕ) (x : ℝ) : ℝ :=
  finiteDiffAnalyticCubicCoeff x + finiteDiffRampCubicCoeff s x

/-- Exact cubic factorization $\psi_2(x) = c_{3,2}(x) x^3$ for the ramp term. -/
theorem finiteDiffTestRamp_eq_cubic (s : ℕ) (x : ℝ) :
    finiteDiffTestRamp s x = finiteDiffRampCubicCoeff s x * x ^ 3 := by
  by_cases hx : 0 < x
  · simp only [finiteDiffTestRamp, finiteDiffRampCubicCoeff, hx, ↓reduceIte, ← pow_add]
  · simp [finiteDiffTestRamp, finiteDiffRampCubicCoeff, hx]

/-- Exact cubic expansion $\psi(x) = 10x + c_3(x) x^3$ (`c₀ = c₂ = 0`, `c₁ = 10`) for
`finiteDiffTestFun s`. -/
theorem finiteDiffTestFun_eq_cubic (s : ℕ) (x : ℝ) :
    finiteDiffTestFun s x = 10 * x + finiteDiffCubicCoeff s x * x ^ 3 := by
  rw [finiteDiffTestFun, finiteDiffTestAnalytic_eq_cubic, finiteDiffTestRamp_eq_cubic,
    finiteDiffCubicCoeff]; ring

/-- The benchmark function $\psi(x) = \sin(10x) + \mathbf{1}_{x > 0} x^{s+4}$ has derivative $10$
at $x = 0$. -/
theorem hasDerivAt_finiteDiffTestFun_zero (s : ℕ) : HasDerivAt (finiteDiffTestFun s) 10 0 := by
  refine hasDerivAt_of_cubic_expansion
    (c₀ := 0) (c₁ := 10) (c₂ := 0) (c₃ := finiteDiffCubicCoeff s)
    (fun x ↦ by simpa using finiteDiffTestFun_eq_cubic s x) ?_
  have hcont_an : ContinuousAt finiteDiffAnalyticCubicCoeff 0 :=
    (contDiff_finiteDiffAnalyticCubicCoeff (n := 0)).continuous.continuousAt
  have hball : ∀ᶠ x in 𝓝 (0 : ℝ), |x| < 1 :=
    mem_of_superset (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one) fun x hx ↦ by simpa using hx
  have hlt := (Metric.tendsto_nhds.mp hcont_an.tendsto 1 zero_lt_one).and hball
  refine ⟨|finiteDiffAnalyticCubicCoeff 0| + 2, hlt.mono fun x ⟨han, hx1⟩ ↦ ?_⟩
  rw [Real.dist_eq] at han
  have hramp : |finiteDiffRampCubicCoeff s x| ≤ 1 := by
    by_cases hx : 0 < x
    · simp only [finiteDiffRampCubicCoeff, hx, ↓reduceIte, abs_of_pos (pow_pos hx _)]
      exact pow_le_one₀ hx.le (hx1.le.trans' (le_abs_self x))
    · simp [finiteDiffRampCubicCoeff, hx]
  have hsum := abs_add_le (finiteDiffAnalyticCubicCoeff x) (finiteDiffRampCubicCoeff s x)
  change |finiteDiffCubicCoeff s x| ≤ _ at hsum
  linarith [hsum,
    abs_sub_abs_le_abs_sub (finiteDiffAnalyticCubicCoeff x) (finiteDiffAnalyticCubicCoeff 0), hramp]

@[simp] theorem deriv_finiteDiffTestFun_zero (s : ℕ) : deriv (finiteDiffTestFun s) 0 = 10 :=
  (hasDerivAt_finiteDiffTestFun_zero s).deriv

/-- **Counterexample to the difference-sign formula for central-difference normalized error**: on
$\psi(x) = \sin(10x) + \mathbf{1}_{x > 0} x^{s+4}$ at $t = 0$, the normalized central-difference
error disagrees with $(c_3(x) - c_3(-x)) / 2$ for every $x > 0$. -/
theorem not_centralDifference_normalizedError_eq_sub_on_testFun (s : ℕ) {x : ℝ} (hx : 0 < x) :
    (centralDifference (finiteDiffTestFun s) 0 x - centralDifference (finiteDiffTestFun s) 0 0) /
        x ^ 2 ≠
      (finiteDiffCubicCoeff s x - finiteDiffCubicCoeff s (-x)) / 2 := by
  rw [centralDifference_normalizedError_eq
    (c₀ := 0) (c₁ := 10) (c₂ := 0) (c₃ := finiteDiffCubicCoeff s)
    (fun y ↦ by simpa using finiteDiffTestFun_eq_cubic s y)
    (deriv_finiteDiffTestFun_zero s) hx.ne']
  intro hsub
  have hc_neg_zero : finiteDiffCubicCoeff s (-x) = 0 := by linarith
  have hramp_neg : finiteDiffRampCubicCoeff s (-x) = 0 := by
    have hnot : ¬ (0 < -x) := not_lt.mpr (by linarith)
    simp [finiteDiffRampCubicCoeff, hnot]
  have han_zero : finiteDiffAnalyticCubicCoeff x = 0 := by
    simpa [finiteDiffCubicCoeff, hramp_neg, finiteDiffAnalyticCubicCoeff_neg] using hc_neg_zero
  have hsin := finiteDiffTestAnalytic_eq_cubic x
  rw [finiteDiffTestAnalytic, han_zero, zero_mul, add_zero] at hsin
  exact (Real.sin_lt (by positivity : (0 : ℝ) < 10 * x)).ne hsin

end TestFunctionAndSeries

/-! ### 3. Weak Derivatives and Sobolev $H^{s+1}(-\delta, \delta)$ Regularity -/
section SobolevRegularity

/-- The symmetric open neighbourhood $\mathcal{O} = (-\delta, \delta) \subseteq \mathbb{R}$. -/
abbrev openInterval (δ : ℝ) : Opens ℝ := ⟨Ioo (-δ) δ, isOpen_Ioo⟩

/-- The one-sided power ramp $x_+^k = \mathbf{1}_{x > 0} x^k$ on $\mathbb{R}$. -/
noncomputable def posRampPow (k : ℕ) (x : ℝ) : ℝ := if 0 < x then x ^ k else 0

/-- `finiteDiffRampCubicCoeff s` coincides with `posRampPow (s + 1)`. -/
theorem finiteDiffRampCubicCoeff_eq_posRampPow (s : ℕ) :
    finiteDiffRampCubicCoeff s = posRampPow (s + 1) := by ext x; rfl

private lemma measurable_posRampPow (k : ℕ) : Measurable (posRampPow k) := by
  have heq : posRampPow k = (Ioi (0 : ℝ)).indicator fun x ↦ x ^ k := by
    ext x; simp [posRampPow, indicator_apply]
  rw [heq]; exact (continuous_pow k).measurable.indicator measurableSet_Ioi

private lemma memLp_posRampPow {δ : ℝ} (hδ : 0 < δ) (k : ℕ) (p : ℝ≥0∞) :
    MemLp (posRampPow k) p (volume.restrict (Ioo (-δ) δ)) := by
  refine MemLp.of_bound (measurable_posRampPow k).aestronglyMeasurable (δ ^ k) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  by_cases hpos : 0 < x
  · simp only [posRampPow, hpos, ↓reduceIte, Real.norm_eq_abs, abs_of_pos (pow_pos hpos k)]
    exact pow_le_pow_left₀ hpos.le hx.2.le k
  · simp only [posRampPow, hpos, ↓reduceIte, norm_zero]; exact pow_nonneg hδ.le k

private lemma memLp_posRampPow_neg {δ : ℝ} (hδ : 0 < δ) (k : ℕ) (p : ℝ≥0∞) :
    MemLp (fun x ↦ posRampPow k (-x)) p (volume.restrict (Ioo (-δ) δ)) := by
  refine MemLp.of_bound
    ((measurable_posRampPow k).comp measurable_neg).aestronglyMeasurable (δ ^ k) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  by_cases hpos : 0 < -x
  · simp only [posRampPow, hpos, ↓reduceIte, Real.norm_eq_abs, abs_of_pos (pow_pos hpos k)]
    exact pow_le_pow_left₀ hpos.le (by linarith [hx.1]) k
  · simp only [posRampPow, hpos, ↓reduceIte, norm_zero]; exact pow_nonneg hδ.le k

/-- Fundamental-theorem-of-calculus primitive identity
$x_+^{k+1} = \int_0^x (k + 1) t_+^k \,\mathrm{d}t$ for every $k \in \mathbb{N}$ and
$x \in \mathbb{R}$. -/
theorem posRampPow_succ_eq_intervalIntegral (k : ℕ) (x : ℝ) :
    posRampPow (k + 1) x = ∫ t in (0 : ℝ)..x, ((k + 1 : ℝ) * posRampPow k t) := by
  by_cases hx : 0 < x
  · have hcongr : ∫ t in (0 : ℝ)..x, ((k + 1 : ℝ) * posRampPow k t) =
        ∫ t in (0 : ℝ)..x, ((k + 1 : ℝ) * t ^ k) := by
      rw [intervalIntegral.integral_of_le hx.le, intervalIntegral.integral_of_le hx.le]
      exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by simp [posRampPow, ht.1]
    have hint : ∫ t in (0 : ℝ)..x, ((k + 1 : ℝ) * t ^ k) = x ^ (k + 1) - (0 : ℝ) ^ (k + 1) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ by simpa using hasDerivAt_pow (k + 1) t)
        ((continuous_const.mul (continuous_pow k)).intervalIntegrable 0 x)
    rw [hcongr, hint]; simp [posRampPow, hx]
  · have hxle : x ≤ 0 := not_lt.mp hx
    simp only [posRampPow, hx, ↓reduceIte]
    rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hxle,
      setIntegral_eq_zero_of_forall_eq_zero]
    · simp
    · intro t ht; simp [not_lt.mpr ht.2]

/-- Weak derivative of $x_+^{k+1}$ in direction $1$ on $(-\delta, \delta)$ is $(k + 1) x_+^k$. -/
theorem hasWeakLineDerivOn_posRampPow_succ {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    TauCeti.HasWeakLineDerivOn volume (openInterval δ)
      (posRampPow (k + 1)) (fun x ↦ (k + 1 : ℝ) * posRampPow k x) 1 := by
  have hloc : LocallyIntegrableOn (fun x ↦ (k + 1 : ℝ) * posRampPow k x) (Ioo (-δ) δ) volume :=
    IntegrableOn.locallyIntegrableOn
      (((memLp_posRampPow hδ k 1).integrable le_rfl).const_mul (k + 1 : ℝ))
  have hprim := TauCeti.hasWeakLineDerivOn_intervalIntegral hloc (t₀ := 0) ⟨by linarith, hδ⟩
  have heq : (fun t ↦ ∫ s in (0 : ℝ)..t, ((k + 1 : ℝ) * posRampPow k s)) = posRampPow (k + 1) :=
    funext fun t ↦ (posRampPow_succ_eq_intervalIntegral k t).symm
  rwa [heq] at hprim

/-- Weak derivative of $x_+^{k+1}$ in direction $v \in \mathbb{R}$ on $(-\delta, \delta)$. -/
theorem hasWeakLineDerivOn_posRampPow_succ_direction {δ : ℝ} (hδ : 0 < δ) (k : ℕ) (v : ℝ) :
    TauCeti.HasWeakLineDerivOn volume (openInterval δ)
      (posRampPow (k + 1)) (fun x ↦ v * ((k + 1 : ℝ) * posRampPow k x)) v := by
  simpa [Pi.smul_def, smul_eq_mul] using (hasWeakLineDerivOn_posRampPow_succ hδ k).smul_direction v

private lemma hasWeakLineDerivOn_posRampPow_succ_neg_direction {δ : ℝ} (hδ : 0 < δ) (k : ℕ)
    (v : ℝ) :
    TauCeti.HasWeakLineDerivOn volume (openInterval δ)
      (fun x ↦ posRampPow (k + 1) (-x)) (fun x ↦ (-v) * ((k + 1 : ℝ) * posRampPow k (-x))) v := by
  have hloc : LocallyIntegrableOn (fun x ↦ -((k + 1 : ℝ) * posRampPow k (-x)))
      (Ioo (-δ) δ) volume :=
    IntegrableOn.locallyIntegrableOn
      ((((memLp_posRampPow_neg hδ k 1).integrable le_rfl).const_mul (k + 1 : ℝ)).neg)
  have hprim := TauCeti.hasWeakLineDerivOn_intervalIntegral hloc (t₀ := 0) ⟨by linarith, hδ⟩
  have heq : (fun t ↦ ∫ s in (0 : ℝ)..t, -((k + 1 : ℝ) * posRampPow k (-s))) =
      fun t ↦ posRampPow (k + 1) (-t) := by
    ext t
    rw [intervalIntegral.integral_neg,
      intervalIntegral.integral_comp_neg (f := fun s ↦ (k + 1 : ℝ) * posRampPow k s), neg_zero,
      intervalIntegral.integral_symm, neg_neg, ← posRampPow_succ_eq_intervalIntegral]
  rw [heq] at hprim
  simpa [Pi.smul_def, smul_eq_mul, neg_mul, mul_neg] using hprim.smul_direction v

/-- The $j$-th weak derivative profile $((s+1)! / (s+1-j)!) \mathbf{1}_{x > 0} x^{s+1-j}$ of
`finiteDiffRampCubicCoeff s`. -/
noncomputable def rampIteratedWeakDeriv (s j : ℕ) (x : ℝ) : ℝ :=
  ((s + 1).descFactorial j : ℝ) * posRampPow (s + 1 - j) x

@[simp] theorem rampIteratedWeakDeriv_zero (s : ℕ) :
    rampIteratedWeakDeriv s 0 = finiteDiffRampCubicCoeff s := by
  ext x; simp [rampIteratedWeakDeriv, finiteDiffRampCubicCoeff_eq_posRampPow]

/-- Stepping the weak derivative of `rampIteratedWeakDeriv s j` from order $j$ to $j + 1$ for
$j < s + 1$ on $(-\delta, \delta)$. -/
theorem hasWeakLineDerivOn_rampIteratedWeakDeriv {δ : ℝ} (hδ : 0 < δ) (s : ℕ) {j : ℕ}
    (hj : j < s + 1) :
    TauCeti.HasWeakLineDerivOn volume (openInterval δ)
      (rampIteratedWeakDeriv s j) (rampIteratedWeakDeriv s (j + 1)) 1 := by
  have hsub : s + 1 - j = (s - j) + 1 := by omega
  have hsub' : s + 1 - (j + 1) = s - j := by omega
  have hstep := (hasWeakLineDerivOn_posRampPow_succ hδ (s - j)).const_smul
    ((s + 1).descFactorial j : ℝ)
  have h0 : ((s + 1).descFactorial j : ℝ) • posRampPow (s - j + 1) = rampIteratedWeakDeriv s j := by
    ext x; simp [rampIteratedWeakDeriv, hsub]
  have h1 : ((s + 1).descFactorial j : ℝ) • (fun x ↦ ((s - j : ℕ) + 1 : ℝ) * posRampPow (s - j) x) =
      rampIteratedWeakDeriv s (j + 1) := by
    ext x
    have hdesc : ((s + 1).descFactorial (j + 1) : ℝ) =
        ((s - j : ℕ) + 1 : ℝ) * ((s + 1).descFactorial j : ℝ) := by
      rw [Nat.descFactorial_succ, hsub]; push_cast; ring
    simp only [Pi.smul_apply, smul_eq_mul, rampIteratedWeakDeriv, hsub', hdesc]; ring
  rwa [h0, h1] at hstep

/-- At order $s + 1$, the weak derivative of $c_{3,2}(x) = \mathbf{1}_{x > 0} x^{s+1}$ takes value
$0$ on $x \le 0$ and $(s + 1)!$ on $x > 0$. -/
theorem rampIteratedWeakDeriv_top (s : ℕ) (x : ℝ) :
    rampIteratedWeakDeriv s (s + 1) x = if 0 < x then ((s + 1).factorial : ℝ) else 0 := by
  simp only [rampIteratedWeakDeriv, Nat.sub_self, Nat.descFactorial_self, posRampPow, pow_zero]
  split_ifs <;> ring

/-- Every one-sided power ramp $x_+^m$ belongs to $W^{j,p}(-\delta, \delta)$ for $j \le m$ and
$\delta > 0$. -/
theorem exists_wkp_posRampPow {δ : ℝ} (hδ : 0 < δ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∀ (j m : ℕ), j ≤ m →
      ∃ u : TauCeti.Wkp volume (openInterval δ) p j,
        (TauCeti.Wkp.value j u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (-δ) δ)] posRampPow m
  | 0, m, _ =>
      let hmem := memLp_posRampPow hδ m p
      ⟨hmem.toLp (posRampPow m), by simpa [TauCeti.Wkp.value_zero] using hmem.coeFn_toLp⟩
  | j + 1, m, hjm => by
      obtain ⟨u₀, hu₀⟩ := exists_wkp_posRampPow hδ p j (m - 1) (by omega)
      have hm : m - 1 + 1 = m := by omega
      let d : ℝ → TauCeti.Wkp volume (openInterval δ) p j := fun v ↦ (v * (m : ℝ)) • u₀
      refine TauCeti.Wkp.exists_value_ae_eq_of_forall_hasWeakLineDerivOn j
        (memLp_posRampPow hδ m p) d fun v ↦ ?_
      have hw := hasWeakLineDerivOn_posRampPow_succ_direction hδ (m - 1) v
      have hm_cast : ((m - 1 : ℕ) + 1 : ℝ) = (m : ℝ) := by exact_mod_cast hm
      rw [hm, hm_cast] at hw
      refine hw.congr_ae_deriv ?_
      filter_upwards [Lp.coeFn_smul (v * (m : ℝ)) (TauCeti.Wkp.value j u₀), hu₀] with x hsm hx
      rw [TauCeti.Wkp.value_smul, hsm, Pi.smul_apply, smul_eq_mul, hx, mul_assoc]

private theorem exists_wkp_posRampPow_neg {δ : ℝ} (hδ : 0 < δ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∀ (j m : ℕ), j ≤ m →
      ∃ u : TauCeti.Wkp volume (openInterval δ) p j,
        (TauCeti.Wkp.value j u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (-δ) δ)] fun x ↦ posRampPow m (-x)
  | 0, m, _ =>
      let hmem := memLp_posRampPow_neg hδ m p
      ⟨hmem.toLp _, by simpa [TauCeti.Wkp.value_zero] using hmem.coeFn_toLp⟩
  | j + 1, m, hjm => by
      obtain ⟨u₀, hu₀⟩ := exists_wkp_posRampPow_neg hδ p j (m - 1) (by omega)
      have hm : m - 1 + 1 = m := by omega
      let d : ℝ → TauCeti.Wkp volume (openInterval δ) p j := fun v ↦ ((-v) * (m : ℝ)) • u₀
      refine TauCeti.Wkp.exists_value_ae_eq_of_forall_hasWeakLineDerivOn j
        (memLp_posRampPow_neg hδ m p) d fun v ↦ ?_
      have hw := hasWeakLineDerivOn_posRampPow_succ_neg_direction hδ (m - 1) v
      have hm_cast : ((m - 1 : ℕ) + 1 : ℝ) = (m : ℝ) := by exact_mod_cast hm
      rw [hm, hm_cast] at hw
      refine hw.congr_ae_deriv ?_
      filter_upwards [Lp.coeFn_smul ((-v) * (m : ℝ)) (TauCeti.Wkp.value j u₀), hu₀] with x hsm hx
      rw [TauCeti.Wkp.value_smul, hsm, Pi.smul_apply, smul_eq_mul, hx, mul_assoc]

/-- The ramp cubic remainder $c_{3,2}(x) = \mathbf{1}_{x > 0} x^{s+1}$ represents an element of
$H^{s+1}(-\delta, \delta) = W^{s+1, 2}(-\delta, \delta)$. -/
theorem exists_wkp_finiteDiffRampCubicCoeff (s : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ u : TauCeti.Wkp volume (openInterval δ) 2 (s + 1),
      (TauCeti.Wkp.value (s + 1) u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (-δ) δ)]
        finiteDiffRampCubicCoeff s := by
  rw [finiteDiffRampCubicCoeff_eq_posRampPow]
  exact exists_wkp_posRampPow hδ 2 (s + 1) (s + 1) le_rfl

/-- The smooth trigonometric cubic remainder $c_{3,1}$ represents an element of
$H^{s+1}(-\delta, \delta) = W^{s+1, 2}(-\delta, \delta)$. -/
theorem exists_wkp_finiteDiffAnalyticCubicCoeff (s : ℕ) (δ : ℝ) :
    ∃ u : TauCeti.Wkp volume (openInterval δ) 2 (s + 1),
      (TauCeti.Wkp.value (s + 1) u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (-δ) δ)]
        finiteDiffAnalyticCubicCoeff :=
  TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (s + 1)
    isOpen_univ contDiff_finiteDiffAnalyticCubicCoeff.contDiffOn
    isCompact_Icc Ioo_subset_Icc_self (subset_univ _)

/-- **Sobolev $H^{s+1}(-\delta, \delta)$ regularity of the cubic remainder**: for every
$s \in \mathbb{N}$ and $\delta > 0$, the cubic remainder $c_3(x)$ of
$\psi(x) = \sin(10x) + \mathbf{1}_{x > 0} x^{s+4}$ represents an element of
$H^{s+1}(-\delta, \delta) = W^{s+1, 2}(-\delta, \delta)$. -/
theorem exists_wkp_finiteDiffCubicCoeff (s : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ u : TauCeti.Wkp volume (openInterval δ) 2 (s + 1),
      (TauCeti.Wkp.value (s + 1) u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (-δ) δ)]
        finiteDiffCubicCoeff s := by
  obtain ⟨u₁, hu₁⟩ := exists_wkp_finiteDiffAnalyticCubicCoeff s δ
  obtain ⟨u₂, hu₂⟩ := exists_wkp_finiteDiffRampCubicCoeff s hδ
  refine ⟨u₁ + u₂, ?_⟩
  rw [TauCeti.Wkp.value_add]
  filter_upwards [Lp.coeFn_add (TauCeti.Wkp.value (s + 1) u₁) (TauCeti.Wkp.value (s + 1) u₂),
    hu₁, hu₂] with x hadd hx₁ hx₂
  rw [hadd, Pi.add_apply, hx₁, hx₂, finiteDiffCubicCoeff]

/-- **Reflected Sobolev $H^{s+1}(-\delta, \delta)$ regularity**: for every $s \in \mathbb{N}$ and
$\delta > 0$, $x \mapsto c_3(-x)$ also represents an element of $H^{s+1}(-\delta, \delta) =
W^{s+1, 2}(-\delta, \delta)$. -/
theorem exists_wkp_finiteDiffCubicCoeff_neg (s : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ u : TauCeti.Wkp volume (openInterval δ) 2 (s + 1),
      (TauCeti.Wkp.value (s + 1) u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (-δ) δ)]
        fun x ↦ finiteDiffCubicCoeff s (-x) := by
  obtain ⟨u₁, hu₁⟩ := exists_wkp_finiteDiffAnalyticCubicCoeff s δ
  obtain ⟨u₂, hu₂⟩ := exists_wkp_posRampPow_neg hδ 2 (s + 1) (s + 1) le_rfl
  refine ⟨u₁ + u₂, ?_⟩
  rw [TauCeti.Wkp.value_add]
  filter_upwards [Lp.coeFn_add (TauCeti.Wkp.value (s + 1) u₁) (TauCeti.Wkp.value (s + 1) u₂),
    hu₁, hu₂] with x hadd hx₁ hx₂
  rw [hadd, Pi.add_apply, hx₁, hx₂, finiteDiffCubicCoeff, finiteDiffAnalyticCubicCoeff_neg,
    finiteDiffRampCubicCoeff_eq_posRampPow]

end SobolevRegularity

end Papers.arxiv_2401_07562
