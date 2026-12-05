module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shikun Cui, Dmitry E. Pelinovsky,
   "Stability of standing periodic waves in the massive Thirring model", arXiv:2409.02755 (v1),
   https://arxiv.org/abs/2409.02755. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic
public import Papers.arxiv_2409_02755.Defs
public import Papers.arxiv_2409_02755.PeriodicWaveRoots

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2409_02755.PhasePlane
import Papers.arxiv_2409_02755.SymmetriesAndSolitons

/-!
# Jacobi Elliptic Periodic Standing Waves and Phase Lifting for the Massive Thirring Model

Explicit Jacobi elliptic quadrature profiles, smooth phase lifting $\theta' = \xi - b\xi^{-1}$, and
regional existence of standing periodic waves in the massive Thirring model under $V = \bar{U}$:
$\mathrm{sn}^2$ profiles on $[u_2, u_1]$ (period $2K(k)\nu^{-1}$), $\mathrm{cn}$ profiles on
$[u_2, u_1]$ (period $4K(k)\mu^{-1}$), the repaired $[u_4, u_3]$ lower $\mathrm{RegionIII}$ profile,
smooth lifting to `IsXiThetaODE`, `IsPolarODE`, `IsStandingWaveODE`, and `IsMTMSolution`, and
regional existence across $\mathrm{RegionI}$–$\mathrm{RegionIII}$ plus $\omega$-sliced orbits.

## Main declarations

- `ellipticNu`, `ellipticK`, `periodicXiSn`, `ellipticNu_ellipticK_bounds`,
  `periodicXiSn_range_and_periodic`, `periodicXiSn_quadrature`.
- `ellipticDelta`, `ellipticMu`, `ellipticKCn`, `periodicXiCn`, `ellipticMu_pow_four_and_rpow`,
  `ellipticCn_params_bounds`, `periodicXiCn_range_and_periodic`, `periodicXiCn_quadrature`.
- `periodicXiSnPaper69`, `sec64_eq69_counterexample`, `periodicXiSnLower`,
  `periodicXiSnLower_eq_periodicXiSn_swap`, `periodicXiSnLower_range_and_periodic`,
  `periodicXiSnLower_quadrature`.
- `quadratureTheta`, `isXiThetaODE_of_quadrature`, `quadratureTheta_arccos_branches`,
  `isPolarODE_and_mtm_of_isXiThetaODE`, `periodic_theta_of_regionII`.
- `exists_periodicStandingWave_regionI`, `exists_periodicStandingWave_regionIIA`,
  `exists_periodicStandingWave_regionIIB`, `exists_two_periodicStandingWaves_regionIII`,
  `regionIII_lower_theta_strictAnti_counterexample`, `exists_periodicOrbits_by_omega`.

## Source correspondence

- `arXiv:2409.02755v1`, Section 2 Proposition `pro_40` periodic orbit families, and Section 6
  (`sec_periodic_1`) `(solution_1)`, `(theta)`, `(solution_2)`, `(solution_3)`, Subsections 6.1–6.4.

## Formalization Notes

- Subsection 6.4 (`arXiv:2409.02755v1`): exchanging $u_1 \leftrightarrow u_3$ and
  $u_2 \leftrightarrow u_4$ in `(solution_1)` yields `-` signs rather than the `+` signs in
  `(solution_3)`: `periodicXiSnPaper69` exceeds $u_3$ everywhere and fails quadrature
  (`sec64_eq69_counterexample`), whereas `periodicXiSnLower` restores $[u_4, u_3]$ and quadrature.
- Subsection 6.4 (`arXiv:2409.02755v1`): on the lower $\mathrm{RegionIII}$ family
  $0 < \xi(x) < \sqrt{b}$, $\theta'(x) = \xi(x) - b/\xi(x) < 0$, so $x \mapsto \theta(x)$ is
  strictly decreasing (`regionIII_lower_theta_strictAnti_counterexample`).
-/

public section
noncomputable section
namespace Papers.arxiv_2409_02755
open Complex TauCeti.Real

/-! ### Private Elliptic Calculus and Second-Derivative Helpers -/

private lemma hasDerivAt_jacobi_scaled {k : ℝ} (hk : k ^ 2 < 1) (m x : ℝ) :
    HasDerivAt (fun t ↦ jacobiSn k (m * t)) (jacobiCn k (m * x) * jacobiDn k (m * x) * m) x ∧
    HasDerivAt (fun t ↦ jacobiCn k (m * t)) (-jacobiSn k (m * x) * jacobiDn k (m * x) * m) x ∧
    HasDerivAt (fun t ↦ jacobiDn k (m * t))
      (-k ^ 2 * jacobiSn k (m * x) * jacobiCn k (m * x) * m) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ m * t) m x := by
    convert (hasDerivAt_id' x).const_mul m using 1; ring
  exact ⟨(hasDerivAt_jacobiSn hk (m * x)).comp x hlin,
    (hasDerivAt_jacobiCn hk (m * x)).comp x hlin, (hasDerivAt_jacobiDn hk (m * x)).comp x hlin⟩

private lemma contDiff_one_jacobi_scaled {k : ℝ} (hk : k ^ 2 < 1) (m : ℝ) :
    ContDiff ℝ 1 (fun t ↦ jacobiSn k (m * t)) ∧ ContDiff ℝ 1 (fun t ↦ jacobiCn k (m * t)) ∧
    ContDiff ℝ 1 (fun t ↦ jacobiDn k (m * t)) := by
  have hcs : Continuous (fun t ↦ jacobiSn k (m * t)) :=
    (continuous_jacobiSn k).comp (continuous_const.mul continuous_id)
  have hcc : Continuous (fun t ↦ jacobiCn k (m * t)) :=
    (continuous_jacobiCn k).comp (continuous_const.mul continuous_id)
  have hcd : Continuous (fun t ↦ jacobiDn k (m * t)) :=
    (continuous_jacobiDn k).comp (continuous_const.mul continuous_id)
  exact ⟨contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hasDerivAt_jacobi_scaled hk m x).1.differentiableAt,
      by rw [funext fun x ↦ (hasDerivAt_jacobi_scaled hk m x).1.deriv]; fun_prop⟩,
    contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hasDerivAt_jacobi_scaled hk m x).2.1.differentiableAt,
      by rw [funext fun x ↦ (hasDerivAt_jacobi_scaled hk m x).2.1.deriv]; fun_prop⟩,
    contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hasDerivAt_jacobi_scaled hk m x).2.2.differentiableAt,
      by rw [funext fun x ↦ (hasDerivAt_jacobi_scaled hk m x).2.2.deriv]; fun_prop⟩⟩

private lemma exists_jacobiAm_sin_ne_zero (k : ℝ) {m scale a b : ℝ} (hm : 0 < m)
    (hscale : 0 < scale) (hab : a < b) :
    ∃ x : ℝ, a < x ∧ x < b ∧ Real.sin (scale * jacobiAm k (m * x)) ≠ 0 := by
  set x0 : ℝ := (a + b) / 2
  by_cases h0 : Real.sin (scale * jacobiAm k (m * x0)) ≠ 0
  · exact ⟨x0, by dsimp only [x0]; linarith, by dsimp only [x0]; linarith, h0⟩
  · push Not at h0
    let f : ℝ → ℝ := fun x ↦ |scale * jacobiAm k (m * x) - scale * jacobiAm k (m * x0)|
    have hf_cont : Continuous f := ((continuous_const.mul ((continuous_jacobiAm k).comp
      (continuous_const.mul continuous_id))).sub continuous_const).abs
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp
      (isOpen_lt hf_cont (continuous_const : Continuous fun _ : ℝ ↦ Real.pi)) x0
      (by change f x0 < Real.pi; dsimp only [f]; rw [sub_self, abs_zero]; exact Real.pi_pos)
    set step : ℝ := min (δ / 2) ((b - x0) / 2)
    have hstep_pos : 0 < step := lt_min (by linarith) (by dsimp only [x0]; linarith)
    set x1 : ℝ := x0 + step
    have hdiff_lt : f x1 < Real.pi := hball (by
      rw [Metric.mem_ball, Real.dist_eq, show x1 - x0 = step by dsimp only [x1]; ring,
        abs_of_pos hstep_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith))
    have hlt_am : scale * jacobiAm k (m * x0) < scale * jacobiAm k (m * x1) :=
      mul_lt_mul_of_pos_left (strictMono_jacobiAm k (mul_lt_mul_of_pos_left
        (by dsimp only [x1]; linarith) hm)) hscale
    refine ⟨x1, by dsimp only [x0, x1]; linarith,
      by have := min_le_right (δ / 2) ((b - x0) / 2); dsimp only [x0, x1, step] at *; linarith,
      fun h1 ↦ ?_⟩
    obtain ⟨n0, hn0⟩ := Real.sin_eq_zero_iff.mp h0; obtain ⟨n1, hn1⟩ := Real.sin_eq_zero_iff.mp h1
    have hn01 : n0 < n1 :=
      Int.cast_lt.mp (lt_of_mul_lt_mul_right (by linarith : (n0 : ℝ) * Real.pi < n1 * Real.pi)
        Real.pi_pos.le)
    have h2 : ((n1 - n0 : ℤ) : ℝ) * Real.pi < ((1 : ℤ) : ℝ) * Real.pi := by
      dsimp only [f] at hdiff_lt; push_cast; linarith [(abs_lt.mp hdiff_lt).2]
    have hn10 : n1 - n0 < 1 := Int.cast_lt.mp (lt_of_mul_lt_mul_right h2 Real.pi_pos.le)
    omega

private lemma two_mul_deriv2_add_poly_eq_zero {xi xi' P P' : ℝ → ℝ}
    (hd1 : ∀ x : ℝ, HasDerivAt xi (xi' x) x) (hcd : ContDiff ℝ 1 xi')
    (hP : ∀ y : ℝ, HasDerivAt P (P' y) y) (hcontP' : Continuous P')
    (hquad : ∀ x : ℝ, xi' x ^ 2 + P (xi x) = 0)
    (hnz : ∀ a b : ℝ, a < b → ∃ x : ℝ, a < x ∧ x < b ∧ xi' x ≠ 0) :
    ∀ x : ℝ, HasDerivAt (deriv xi) (-P' (xi x) / 2) x := by
  rcases contDiff_one_iff_deriv.mp hcd with ⟨hdiff', hcont''⟩
  have hprod : ∀ x : ℝ, xi' x * (2 * deriv xi' x + P' (xi x)) = 0 := fun x ↦ by
    have hd_lhs := ((hdiff' x).hasDerivAt.pow 2).add ((hP (xi x)).comp x (hd1 x))
    have hd_rhs : HasDerivAt (fun t ↦ xi' t ^ 2 + P (xi t)) 0 x := by
      simpa only [funext hquad] using hasDerivAt_const x (0 : ℝ)
    linear_combination hd_lhs.unique hd_rhs
  have hcont_g : Continuous (fun x ↦ 2 * deriv xi' x + P' (xi x)) :=
    (continuous_const.mul hcont'').add
      (hcontP'.comp (continuous_iff_continuousAt.mpr fun x ↦ (hd1 x).continuousAt))
  have hg_zero : ∀ x : ℝ, 2 * deriv xi' x + P' (xi x) = 0 := fun x0 ↦ by
    by_contra hne
    obtain ⟨δ, hδ_pos, hball⟩ :=
      Metric.isOpen_iff.mp (isOpen_ne_fun hcont_g continuous_const) x0 hne
    obtain ⟨x1, hlo, hhi, hxi'_ne⟩ := hnz (x0 - δ) (x0 + δ) (by linarith)
    exact mul_ne_zero hxi'_ne (hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]; exact ⟨by linarith, by linarith⟩))
      (hprod x1)
  intro x
  rw [funext fun z ↦ (hd1 z).deriv, show -P' (xi x) / 2 = deriv xi' x by linarith [hg_zero x]]
  exact (hdiff' x).hasDerivAt

private lemma hasDerivAt_prod4 (a b c d y : ℝ) :
    HasDerivAt (fun t ↦ (t - a) * (t - b) * (t - c) * (t - d))
      ((2 * y - a - b) * (y - c) * (y - d) + (y - a) * (y - b) * (2 * y - c - d)) y := by
  convert (((((hasDerivAt_id y).sub_const a).mul ((hasDerivAt_id y).sub_const b)).mul
    ((hasDerivAt_id y).sub_const c)).mul ((hasDerivAt_id y).sub_const d)) using 1
  · ext t; simp
  · simp; ring

private lemma hasDerivAt_prod2_quad (u1 u2 gamma eta y : ℝ) :
    HasDerivAt (fun t ↦ (t - u1) * (t - u2) * ((t - gamma) ^ 2 + eta ^ 2))
      ((2 * y - u1 - u2) * ((y - gamma) ^ 2 + eta ^ 2) +
        2 * (y - u1) * (y - u2) * (y - gamma)) y := by
  convert (((hasDerivAt_id y).sub_const u1).mul ((hasDerivAt_id y).sub_const u2)).mul
    ((((hasDerivAt_id y).sub_const gamma).pow 2).add_const (eta ^ 2)) using 1
  · ext t; simp
  · simp; ring

private lemma hasDerivAt_quarticRReal (omega b y : ℝ) :
    HasDerivAt (quarticRReal omega b)
      (4 * y ^ 3 + 12 * omega * y ^ 2 + 2 * (4 * omega ^ 2 + 2 * b - 4) * y + 4 * b * omega) y := by
  rw [funext (quarticRReal_expand omega b)]
  convert (((((hasDerivAt_pow 4 y).add ((hasDerivAt_pow 3 y).const_mul (4 * omega))).add
    ((hasDerivAt_pow 2 y).const_mul (4 * omega ^ 2 + 2 * b - 4))).add
    ((hasDerivAt_id y).const_mul (4 * b * omega))).add_const (b ^ 2)) using 1
  · ext t; simp
  · simp; ring

/-! ### 1. Jacobi `sn^2` Periodic Quadrature Solution -/

/-- Spatial scaling `\nu = \frac{1}{2}\sqrt{(u_1 - u_3)(u_2 - u_4)}` for `periodicXiSn`. -/
def ellipticNu (u1 u2 u3 u4 : ℝ) : ℝ := Real.sqrt ((u1 - u3) * (u2 - u4)) / 2

/-- Definitional formula for `ellipticNu`. -/
theorem ellipticNu_def (u1 u2 u3 u4 : ℝ) :
    ellipticNu u1 u2 u3 u4 = Real.sqrt ((u1 - u3) * (u2 - u4)) / 2 := by rfl

/-- Elliptic modulus `k = \sqrt{(u_1 - u_2)(u_3 - u_4)} / \sqrt{(u_1 - u_3)(u_2 - u_4)}`. -/
def ellipticK (u1 u2 u3 u4 : ℝ) : ℝ :=
  Real.sqrt ((u1 - u2) * (u3 - u4)) / Real.sqrt ((u1 - u3) * (u2 - u4))

/-- Definitional formula for `ellipticK`. -/
theorem ellipticK_def (u1 u2 u3 u4 : ℝ) :
    ellipticK u1 u2 u3 u4 =
      Real.sqrt ((u1 - u2) * (u3 - u4)) / Real.sqrt ((u1 - u3) * (u2 - u4)) := by rfl

/-- Explicit Jacobi `\mathrm{sn}^2` periodic quadrature profile
`\xi(x) = u_4 + (u_1 - u_4)(u_2 - u_4) / ((u_2 - u_4) + (u_1 - u_2)\mathrm{sn}^2(\nu x; k))`. -/
def periodicXiSn (u1 u2 u3 u4 x : ℝ) : ℝ :=
  u4 + (u1 - u4) * (u2 - u4) /
    ((u2 - u4) + (u1 - u2) * jacobiSn (ellipticK u1 u2 u3 u4) (ellipticNu u1 u2 u3 u4 * x) ^ 2)

/-- Definitional formula for `periodicXiSn`. -/
theorem periodicXiSn_def (u1 u2 u3 u4 x : ℝ) :
    periodicXiSn u1 u2 u3 u4 x = u4 + (u1 - u4) * (u2 - u4) /
      ((u2 - u4) + (u1 - u2) *
        jacobiSn (ellipticK u1 u2 u3 u4) (ellipticNu u1 u2 u3 u4 * x) ^ 2) := by rfl

private lemma jacobiSn_sq_bounds (k u : ℝ) : 0 ≤ jacobiSn k u ^ 2 ∧ jacobiSn k u ^ 2 ≤ 1 :=
  ⟨sq_nonneg _, by linarith [sq_nonneg (jacobiCn k u), jacobiSn_sq_add_jacobiCn_sq k u]⟩

private lemma jacobiCn_bounds (k u : ℝ) : -1 ≤ jacobiCn k u ∧ jacobiCn k u ≤ 1 :=
  abs_le.mp ((Real.sqrt_sq_eq_abs _).symm.trans_le ((Real.sqrt_le_sqrt
    (by linarith [sq_nonneg (jacobiSn k u), jacobiSn_sq_add_jacobiCn_sq k u])).trans_eq
    Real.sqrt_one))

private lemma ellipticSn_core_params (a b c d : ℝ)
    (h13 : 0 < (a - c) * (b - d)) (h12 : 0 ≤ (a - b) * (c - d)) (h14 : 0 < (a - d) * (b - c)) :
    0 < ellipticNu a b c d ∧ 4 * ellipticNu a b c d ^ 2 = (a - c) * (b - d) ∧
    0 ≤ ellipticK a b c d ∧ ellipticK a b c d ^ 2 * ((a - c) * (b - d)) = (a - b) * (c - d) ∧
    ellipticK a b c d ^ 2 < 1 := by
  have hsqrt_pos : 0 < Real.sqrt ((a - c) * (b - d)) := Real.sqrt_pos.mpr h13
  exact ⟨by rw [ellipticNu_def]; linarith,
    by rw [ellipticNu_def, div_pow, Real.sq_sqrt h13.le]; ring,
    by rw [ellipticK_def]; exact div_nonneg (Real.sqrt_nonneg _) hsqrt_pos.le,
    by rw [ellipticK_def, div_pow, Real.sq_sqrt h12, Real.sq_sqrt h13.le,
         div_mul_cancel₀ _ h13.ne'],
    by rw [ellipticK_def, div_pow, Real.sq_sqrt h12, Real.sq_sqrt h13.le, div_lt_one h13]; linarith⟩

private lemma periodicXiSn_core_properties (a b c d : ℝ)
    (h13 : 0 < (a - c) * (b - d)) (h12 : 0 ≤ (a - b) * (c - d)) (h14 : 0 < (a - d) * (b - c))
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (hden : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → (b - d) + (a - b) * s ≠ 0) :
    let nu := ellipticNu a b c d; let k := ellipticK a b c d; let xi := periodicXiSn a b c d
    xi 0 = a ∧ xi (legendreK k / nu) = b ∧ Function.Periodic xi (2 * legendreK k / nu) ∧
    deriv xi 0 = 0 ∧ (∀ x : ℝ, DifferentiableAt ℝ xi x) ∧
    (∀ x : ℝ, deriv xi x ^ 2 + (xi x - a) * (xi x - b) * (xi x - c) * (xi x - d) = 0) ∧
    (∀ x : ℝ, HasDerivAt (deriv xi)
      (-((2 * xi x - a - b) * (xi x - c) * (xi x - d) +
        (xi x - a) * (xi x - b) * (2 * xi x - c - d)) / 2) x) := by
  intro nu k xi
  rcases ellipticSn_core_params a b c d h13 h12 h14 with ⟨hnu_pos, hnu_sq, _, hk_mul, hk_lt⟩
  change 4 * nu ^ 2 = (a - c) * (b - d) at hnu_sq
  change k ^ 2 * ((a - c) * (b - d)) = (a - b) * (c - d) at hk_mul
  have hden_x : ∀ x : ℝ, (b - d) + (a - b) * jacobiSn k (nu * x) ^ 2 ≠ 0 := fun x ↦
    hden _ (jacobiSn_sq_bounds k (nu * x)).1 (jacobiSn_sq_bounds k (nu * x)).2
  have hxi0 : xi 0 = a := by
    dsimp only [xi]; rw [periodicXiSn_def, mul_zero, jacobiSn_zero]
    field_simp [sub_ne_zero.mpr hbd]; ring
  have hxiK : xi (legendreK k / nu) = b := by
    dsimp only [xi]; rw [periodicXiSn_def, show ellipticK a b c d = k from rfl,
      show ellipticNu a b c d = nu from rfl, mul_div_cancel₀ _ hnu_pos.ne',
      jacobiSn_legendreK hk_lt, show (b - d) + (a - b) * 1 ^ 2 = a - d by ring]
    field_simp [sub_ne_zero.mpr had]; ring
  have hper : Function.Periodic xi (2 * legendreK k / nu) := fun x ↦ by
    dsimp only [xi]; rw [periodicXiSn_def, periodicXiSn_def, show ellipticK a b c d = k from rfl,
      show ellipticNu a b c d = nu from rfl, mul_add, mul_div_cancel₀ _ hnu_pos.ne',
      jacobiSn_antiperiodic hk_lt (nu * x), neg_sq]
  let s : ℝ → ℝ := fun x ↦ jacobiSn k (nu * x)
  let cn : ℝ → ℝ := fun x ↦ jacobiCn k (nu * x)
  let dn : ℝ → ℝ := fun x ↦ jacobiDn k (nu * x)
  let D : ℝ → ℝ := fun x ↦ (b - d) + (a - b) * s x ^ 2
  have hxi_D : ∀ x : ℝ, xi x = d + (a - d) * (b - d) / D x := fun x ↦ by
    dsimp only [xi, D, s, k, nu]; rw [periodicXiSn_def]
  let xi' : ℝ → ℝ := fun x ↦ -2 * nu * (a - d) * (b - d) * (a - b) * s x * cn x * dn x / D x ^ 2
  have hd1 : ∀ x : ℝ, HasDerivAt xi (xi' x) x := fun x ↦ by
    have hdD : HasDerivAt D ((a - b) * (2 * s x ^ (2 - 1) * (cn x * dn x * nu))) x :=
      (((hasDerivAt_jacobi_scaled hk_lt nu x).1.pow 2).const_mul (a - b)).const_add (b - d)
    convert ((hasDerivAt_const x ((a - d) * (b - d))).div hdD (hden_x x)).const_add d using 1
    · ext y; simp only [Pi.div_apply]; exact hxi_D y
    · have hDx : D x ≠ 0 := hden_x x; dsimp only [xi']; field_simp [hDx]; ring
  have hquad : ∀ x : ℝ, xi' x ^ 2 + (xi x - a) * (xi x - b) * (xi x - c) * (xi x - d) = 0 :=
    fun x ↦ by
      have hDx : D x ≠ 0 := hden_x x
      have hsc : cn x ^ 2 = 1 - s x ^ 2 := by
        dsimp only [s, cn]; linarith [jacobiSn_sq_add_jacobiCn_sq k (nu * x)]
      have hdn2 : dn x ^ 2 = 1 - k ^ 2 * s x ^ 2 := jacobiDn_sq hk_lt.le (nu * x)
      have hxa : xi x - a = -(a - d) * (a - b) * s x ^ 2 / D x := by
        rw [hxi_D x]; field_simp [hDx]; dsimp only [D]; ring
      have hxb : xi x - b = (b - d) * (a - b) * cn x ^ 2 / D x := by
        rw [hxi_D x, hsc]; field_simp [hDx]; dsimp only [D]; ring
      have hxc : xi x - c = (a - c) * (b - d) * dn x ^ 2 / D x := by
        rw [hxi_D x, hdn2]; field_simp [hDx]; dsimp only [D]; linear_combination s x ^ 2 * hk_mul
      have hxd : xi x - d = (a - d) * (b - d) / D x := by rw [hxi_D x]; ring
      rw [hxa, hxb, hxc, hxd]; dsimp only [xi']; field_simp [hDx]
      linear_combination (a - d) ^ 2 * (b - d) ^ 2 * (a - b) ^ 2 * s x ^ 2 *
        cn x ^ 2 * dn x ^ 2 * hnu_sq
  rcases contDiff_one_jacobi_scaled hk_lt nu with ⟨hcd_s, hcd_cn, hcd_dn⟩
  have hcd_D : ContDiff ℝ 1 D := contDiff_const.add (contDiff_const.mul (hcd_s.pow 2))
  have hcd_xi' : ContDiff ℝ 1 xi' :=
    ((((contDiff_const.mul hcd_s).mul hcd_cn).mul hcd_dn)).div (hcd_D.pow 2)
      fun x ↦ pow_ne_zero 2 (hden_x x)
  have hnz : ∀ u v : ℝ, u < v → ∃ x : ℝ, u < x ∧ x < v ∧ xi' x ≠ 0 := fun u v huv ↦ by
    obtain ⟨x, hux, hxv, hsin_ne⟩ :=
      exists_jacobiAm_sin_ne_zero k hnu_pos (by norm_num : (0 : ℝ) < 2) huv
    have hsc_ne : s x * cn x ≠ 0 := fun h0 ↦ hsin_ne <| by
      dsimp only [s, cn] at h0; rw [jacobiSn_def, jacobiCn_def] at h0
      rw [Real.sin_two_mul, mul_assoc, h0, mul_zero]
    refine ⟨x, hux, hxv, div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero (by linarith) (sub_ne_zero.mpr had)) (sub_ne_zero.mpr hbd))
      (sub_ne_zero.mpr hab)) (left_ne_zero_of_mul hsc_ne)) (right_ne_zero_of_mul hsc_ne))
      (jacobiDn_pos hk_lt (nu * x)).ne') (pow_ne_zero 2 (hden_x x))⟩
  have hd0 : deriv xi 0 = 0 := by
    rw [(hd1 0).deriv]; dsimp only [xi', s]; rw [mul_zero, jacobiSn_zero]; ring
  exact ⟨hxi0, hxiK, hper, hd0, fun x ↦ (hd1 x).differentiableAt,
    fun x ↦ by rw [(hd1 x).deriv]; exact hquad x,
    two_mul_deriv2_add_poly_eq_zero hd1 hcd_xi' (hasDerivAt_prod4 a b c d) (by fun_prop) hquad hnz⟩

/-- Positivity of `ellipticNu`, nonnegativity and sub-unit bound `k^2 < 1` of `ellipticK`, and
positivity of the spatial period `2 K(k) / \nu` when `u_4 \le u_3 < u_2 < u_1`. -/
theorem ellipticNu_ellipticK_bounds {u1 u2 u3 u4 : ℝ}
    (hu43 : u4 ≤ u3) (hu32 : u3 < u2) (hu21 : u2 < u1) :
    0 < ellipticNu u1 u2 u3 u4 ∧ 0 ≤ ellipticK u1 u2 u3 u4 ∧ ellipticK u1 u2 u3 u4 ^ 2 < 1 ∧
    0 < 2 * legendreK (ellipticK u1 u2 u3 u4) / ellipticNu u1 u2 u3 u4 := by
  rcases ellipticSn_core_params u1 u2 u3 u4 (by nlinarith) (by nlinarith) (by nlinarith) with
    ⟨hnu, _, hk0, _, hk1⟩
  exact ⟨hnu, hk0, hk1, div_pos (mul_pos (by norm_num) (legendreK_pos hk1)) hnu⟩

/-- Range `[u_2, u_1]`, endpoint attainment at `0` and `K(k)/\nu`, and `2K(k)/\nu`-periodicity of
`periodicXiSn` when `u_4 \le u_3 < u_2 < u_1`. -/
theorem periodicXiSn_range_and_periodic {u1 u2 u3 u4 : ℝ}
    (hu43 : u4 ≤ u3) (hu32 : u3 < u2) (hu21 : u2 < u1) :
    (∀ x : ℝ, u2 ≤ periodicXiSn u1 u2 u3 u4 x ∧ periodicXiSn u1 u2 u3 u4 x ≤ u1) ∧
    periodicXiSn u1 u2 u3 u4 0 = u1 ∧
    periodicXiSn u1 u2 u3 u4 (legendreK (ellipticK u1 u2 u3 u4) / ellipticNu u1 u2 u3 u4) = u2 ∧
    Function.Periodic (periodicXiSn u1 u2 u3 u4)
      (2 * legendreK (ellipticK u1 u2 u3 u4) / ellipticNu u1 u2 u3 u4) := by
  have hden : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → (u2 - u4) + (u1 - u2) * s ≠ 0 := fun s hs0 _ ↦
    (by nlinarith : 0 < (u2 - u4) + (u1 - u2) * s).ne'
  rcases periodicXiSn_core_properties u1 u2 u3 u4 (by nlinarith) (by nlinarith) (by nlinarith)
    (by linarith) (by linarith) (by linarith) hden with ⟨h0, hK, hper, _⟩
  refine ⟨fun x ↦ ?_, h0, hK, hper⟩
  set s2 := jacobiSn (ellipticK u1 u2 u3 u4) (ellipticNu u1 u2 u3 u4 * x) ^ 2
  rcases jacobiSn_sq_bounds (ellipticK u1 u2 u3 u4) (ellipticNu u1 u2 u3 u4 * x) with ⟨hs0, hs1⟩
  have hD_pos : 0 < (u2 - u4) + (u1 - u2) * s2 := by nlinarith
  have hxi_s : periodicXiSn u1 u2 u3 u4 x =
      u4 + (u1 - u4) * (u2 - u4) / ((u2 - u4) + (u1 - u2) * s2) := rfl
  have hlo : 0 ≤ periodicXiSn u1 u2 u3 u4 x - u2 := by
    rw [hxi_s, show u4 + (u1 - u4) * (u2 - u4) / ((u2 - u4) + (u1 - u2) * s2) - u2 =
      (u2 - u4) * (u1 - u2) * (1 - s2) / ((u2 - u4) + (u1 - u2) * s2) by
        field_simp [hD_pos.ne']; ring]
    exact div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) hD_pos.le
  have hhi : 0 ≤ u1 - periodicXiSn u1 u2 u3 u4 x := by
    rw [hxi_s, show u1 - (u4 + (u1 - u4) * (u2 - u4) / ((u2 - u4) + (u1 - u2) * s2)) =
      (u1 - u4) * (u1 - u2) * s2 / ((u2 - u4) + (u1 - u2) * s2) by field_simp [hD_pos.ne']; ring]
    exact div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) hs0) hD_pos.le
  exact ⟨by linarith, by linarith⟩

/-- Differentiability, vanishing initial slope, first-order quartic quadrature identity, and
second-order ODE for `periodicXiSn` when `u_4 \le u_3 < u_2 < u_1`. -/
theorem periodicXiSn_quadrature {u1 u2 u3 u4 : ℝ}
    (hu43 : u4 ≤ u3) (hu32 : u3 < u2) (hu21 : u2 < u1) :
    deriv (periodicXiSn u1 u2 u3 u4) 0 = 0 ∧
    (∀ x : ℝ, DifferentiableAt ℝ (periodicXiSn u1 u2 u3 u4) x) ∧
    (∀ x : ℝ, deriv (periodicXiSn u1 u2 u3 u4) x ^ 2 +
      (periodicXiSn u1 u2 u3 u4 x - u1) * (periodicXiSn u1 u2 u3 u4 x - u2) *
        (periodicXiSn u1 u2 u3 u4 x - u3) * (periodicXiSn u1 u2 u3 u4 x - u4) = 0) ∧
    (∀ x : ℝ, HasDerivAt (deriv (periodicXiSn u1 u2 u3 u4))
      (-((2 * periodicXiSn u1 u2 u3 u4 x - u1 - u2) *
          (periodicXiSn u1 u2 u3 u4 x - u3) * (periodicXiSn u1 u2 u3 u4 x - u4) +
        (periodicXiSn u1 u2 u3 u4 x - u1) * (periodicXiSn u1 u2 u3 u4 x - u2) *
          (2 * periodicXiSn u1 u2 u3 u4 x - u3 - u4)) / 2) x) := by
  have hden : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → (u2 - u4) + (u1 - u2) * s ≠ 0 := fun s hs0 _ ↦
    (by nlinarith : 0 < (u2 - u4) + (u1 - u2) * s).ne'
  rcases periodicXiSn_core_properties u1 u2 u3 u4 (by nlinarith) (by nlinarith) (by nlinarith)
    (by linarith) (by linarith) (by linarith) hden with ⟨_, _, _, hd0, hdiff, hq, hd2⟩
  exact ⟨hd0, hdiff, hq, hd2⟩

/-! ### 2. Jacobi `cn` Periodic Quadrature Solution -/

/-- Ratio `\delta = \sqrt{(u_2 - \gamma)^2 + \eta^2} / \sqrt{(u_1 - \gamma)^2 + \eta^2}`. -/
def ellipticDelta (u1 u2 gamma eta : ℝ) : ℝ :=
  Real.sqrt ((u2 - gamma) ^ 2 + eta ^ 2) / Real.sqrt ((u1 - gamma) ^ 2 + eta ^ 2)

/-- Definitional formula for `ellipticDelta`. -/
theorem ellipticDelta_def (u1 u2 gamma eta : ℝ) :
    ellipticDelta u1 u2 gamma eta =
      Real.sqrt ((u2 - gamma) ^ 2 + eta ^ 2) / Real.sqrt ((u1 - gamma) ^ 2 + eta ^ 2) := by rfl

/-- Scaling `\mu = \sqrt[4]{((u_1 - \gamma)^2 + \eta^2)((u_2 - \gamma)^2 + \eta^2)}`. -/
def ellipticMu (u1 u2 gamma eta : ℝ) : ℝ :=
  Real.sqrt (Real.sqrt (((u1 - gamma) ^ 2 + eta ^ 2) * ((u2 - gamma) ^ 2 + eta ^ 2)))

/-- Definitional formula for `ellipticMu`. -/
theorem ellipticMu_def (u1 u2 gamma eta : ℝ) :
    ellipticMu u1 u2 gamma eta =
      Real.sqrt (Real.sqrt (((u1 - gamma) ^ 2 + eta ^ 2) * ((u2 - gamma) ^ 2 + eta ^ 2))) := by rfl

/-- Equivalence of `ellipticMu` with the `(1/4 : \mathbb{R})` power and fourth-power identity. -/
theorem ellipticMu_pow_four_and_rpow (u1 u2 gamma eta : ℝ) :
    ellipticMu u1 u2 gamma eta ^ 4 =
      ((u1 - gamma) ^ 2 + eta ^ 2) * ((u2 - gamma) ^ 2 + eta ^ 2) ∧
    ellipticMu u1 u2 gamma eta =
      (((u1 - gamma) ^ 2 + eta ^ 2) * ((u2 - gamma) ^ 2 + eta ^ 2)) ^ (1 / 4 : ℝ) := by
  set a : ℝ := ((u1 - gamma) ^ 2 + eta ^ 2) * ((u2 - gamma) ^ 2 + eta ^ 2)
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  exact ⟨by rw [ellipticMu_def, show (Real.sqrt (Real.sqrt a)) ^ 4 =
              ((Real.sqrt (Real.sqrt a)) ^ 2) ^ 2 by ring,
              Real.sq_sqrt (Real.sqrt_nonneg a), Real.sq_sqrt ha],
    by rw [ellipticMu_def, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul ha]; norm_num⟩

/-- Elliptic modulus `k` for `periodicXiCn` satisfying
`2k^2 = 1 - ((u_1 - \gamma)(u_2 - \gamma) + \eta^2) / \mu^2`. -/
def ellipticKCn (u1 u2 gamma eta : ℝ) : ℝ :=
  Real.sqrt ((1 - ((u1 - gamma) * (u2 - gamma) + eta ^ 2) /
    Real.sqrt (((u1 - gamma) ^ 2 + eta ^ 2) * ((u2 - gamma) ^ 2 + eta ^ 2))) / 2)

/-- Definitional formula for `ellipticKCn`. -/
theorem ellipticKCn_def (u1 u2 gamma eta : ℝ) :
    ellipticKCn u1 u2 gamma eta =
      Real.sqrt ((1 - ((u1 - gamma) * (u2 - gamma) + eta ^ 2) /
        Real.sqrt (((u1 - gamma) ^ 2 + eta ^ 2) * ((u2 - gamma) ^ 2 + eta ^ 2))) / 2) := by rfl

/-- Explicit Jacobi `\mathrm{cn}` periodic quadrature profile
`\xi(x) = u_1 + (u_2 - u_1)(1 - \mathrm{cn}(\mu x; k)) /
(1 + \delta + (\delta - 1)\mathrm{cn}(\mu x; k))`. -/
def periodicXiCn (u1 u2 gamma eta x : ℝ) : ℝ :=
  u1 + (u2 - u1) *
    (1 - jacobiCn (ellipticKCn u1 u2 gamma eta) (ellipticMu u1 u2 gamma eta * x)) /
    (1 + ellipticDelta u1 u2 gamma eta +
      (ellipticDelta u1 u2 gamma eta - 1) *
        jacobiCn (ellipticKCn u1 u2 gamma eta) (ellipticMu u1 u2 gamma eta * x))

/-- Definitional formula for `periodicXiCn`. -/
theorem periodicXiCn_def (u1 u2 gamma eta x : ℝ) :
    periodicXiCn u1 u2 gamma eta x = u1 + (u2 - u1) *
      (1 - jacobiCn (ellipticKCn u1 u2 gamma eta) (ellipticMu u1 u2 gamma eta * x)) /
      (1 + ellipticDelta u1 u2 gamma eta +
        (ellipticDelta u1 u2 gamma eta - 1) *
          jacobiCn (ellipticKCn u1 u2 gamma eta) (ellipticMu u1 u2 gamma eta * x)) := by rfl

private lemma ellipticCn_core_alg {u1 u2 gamma eta : ℝ} (hu21 : u2 < u1) (heta : eta ≠ 0) :
    let A1 := Real.sqrt ((u1 - gamma) ^ 2 + eta ^ 2)
    let A2 := Real.sqrt ((u2 - gamma) ^ 2 + eta ^ 2)
    let M := (u1 - gamma) * (u2 - gamma) + eta ^ 2
    0 < A1 ∧ 0 < A2 ∧ A1 ^ 2 = (u1 - gamma) ^ 2 + eta ^ 2 ∧ A2 ^ 2 = (u2 - gamma) ^ 2 + eta ^ 2 ∧
    ellipticMu u1 u2 gamma eta ^ 2 = A1 * A2 ∧ 0 < ellipticMu u1 u2 gamma eta ∧
    0 < ellipticKCn u1 u2 gamma eta ∧
    ellipticKCn u1 u2 gamma eta ^ 2 = (A1 * A2 - M) / (2 * A1 * A2) ∧
    ellipticKCn u1 u2 gamma eta ^ 2 < 1 := by
  intro A1 A2 M
  have h1_pos : 0 < (u1 - gamma) ^ 2 + eta ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero heta)
  have h2_pos : 0 < (u2 - gamma) ^ 2 + eta ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero heta)
  have hA1_pos : 0 < A1 := Real.sqrt_pos.mpr h1_pos
  have hA2_pos : 0 < A2 := Real.sqrt_pos.mpr h2_pos
  have hA1_sq : A1 ^ 2 = (u1 - gamma) ^ 2 + eta ^ 2 := Real.sq_sqrt h1_pos.le
  have hA2_sq : A2 ^ 2 = (u2 - gamma) ^ 2 + eta ^ 2 := Real.sq_sqrt h2_pos.le
  have hprod_sqrt : Real.sqrt (((u1 - gamma) ^ 2 + eta ^ 2) * ((u2 - gamma) ^ 2 + eta ^ 2)) =
      A1 * A2 := Real.sqrt_mul h1_pos.le _
  have hlagrange : (A1 * A2) ^ 2 - M ^ 2 = eta ^ 2 * (u1 - u2) ^ 2 := by
    rw [mul_pow, hA1_sq, hA2_sq]; dsimp only [M]; ring
  have hM_sq_lt : M ^ 2 < (A1 * A2) ^ 2 := by
    linarith [mul_pos (sq_pos_of_ne_zero heta) (sq_pos_of_pos (by linarith : 0 < u1 - u2))]
  have habs_M : |M| < A1 * A2 := (Real.sqrt_sq_eq_abs M).symm.trans_lt
    ((Real.sqrt_lt_sqrt (sq_nonneg _) hM_sq_lt).trans_eq
      (Real.sqrt_sq (mul_pos hA1_pos hA2_pos).le))
  have harg_eq : (1 - M / (A1 * A2)) / 2 = (A1 * A2 - M) / (2 * A1 * A2) := by
    field_simp [(mul_pos hA1_pos hA2_pos).ne']
  have harg_pos : 0 < (A1 * A2 - M) / (2 * A1 * A2) :=
    div_pos (by linarith [(abs_lt.mp habs_M).2]) (by positivity)
  have harg_lt : (A1 * A2 - M) / (2 * A1 * A2) < 1 := by
    rw [div_lt_one (by positivity)]; linarith [(abs_lt.mp habs_M).1]
  have hk_sq : ellipticKCn u1 u2 gamma eta ^ 2 = (A1 * A2 - M) / (2 * A1 * A2) := by
    rw [ellipticKCn_def, hprod_sqrt, show ((u1 - gamma) * (u2 - gamma) + eta ^ 2) = M from rfl,
      harg_eq, Real.sq_sqrt harg_pos.le]
  exact ⟨hA1_pos, hA2_pos, hA1_sq, hA2_sq,
    by rw [ellipticMu_def, hprod_sqrt, Real.sq_sqrt (mul_pos hA1_pos hA2_pos).le],
    by rw [ellipticMu_def, hprod_sqrt]; exact Real.sqrt_pos.mpr (mul_pos hA1_pos hA2_pos),
    by rw [ellipticKCn_def, hprod_sqrt, show ((u1 - gamma) * (u2 - gamma) + eta ^ 2) = M from rfl,
         harg_eq]; exact Real.sqrt_pos.mpr harg_pos,
    hk_sq, hk_sq ▸ harg_lt⟩

/-- Positivity of `ellipticDelta`, `ellipticMu`, `ellipticKCn`, the period `4K(k)/\mu`, and the
denominator of `periodicXiCn`, together with `ellipticKCn^2 < 1`, when `u_2 < u_1` and
`\eta \neq 0`. -/
theorem ellipticCn_params_bounds {u1 u2 gamma eta : ℝ} (hu21 : u2 < u1) (heta : eta ≠ 0) :
    0 < ellipticDelta u1 u2 gamma eta ∧ 0 < ellipticMu u1 u2 gamma eta ∧
    0 < ellipticKCn u1 u2 gamma eta ∧ ellipticKCn u1 u2 gamma eta ^ 2 < 1 ∧
    0 < 4 * legendreK (ellipticKCn u1 u2 gamma eta) / ellipticMu u1 u2 gamma eta ∧
    ∀ x : ℝ, 0 < 1 + ellipticDelta u1 u2 gamma eta +
      (ellipticDelta u1 u2 gamma eta - 1) *
        jacobiCn (ellipticKCn u1 u2 gamma eta) (ellipticMu u1 u2 gamma eta * x) := by
  rcases ellipticCn_core_alg hu21 heta with ⟨hA1_pos, hA2_pos, _, _, _, hmu_pos, hk_pos, _, hk_lt⟩
  have hdelta_pos : 0 < ellipticDelta u1 u2 gamma eta := by
    rw [ellipticDelta_def]; exact div_pos hA2_pos hA1_pos
  refine ⟨hdelta_pos, hmu_pos, hk_pos, hk_lt,
    div_pos (mul_pos (by norm_num) (legendreK_pos hk_lt)) hmu_pos, fun x ↦ ?_⟩
  set c := jacobiCn (ellipticKCn u1 u2 gamma eta) (ellipticMu u1 u2 gamma eta * x)
  rcases jacobiCn_bounds (ellipticKCn u1 u2 gamma eta) (ellipticMu u1 u2 gamma eta * x) with
    ⟨hc_lo, hc_hi⟩
  rw [show 1 + ellipticDelta u1 u2 gamma eta + (ellipticDelta u1 u2 gamma eta - 1) * c =
    (1 - c) + ellipticDelta u1 u2 gamma eta * (1 + c) by ring]
  rcases le_total c 0 with hc0 | hc0
  · linarith [mul_nonneg hdelta_pos.le (by linarith : 0 ≤ 1 + c)]
  · linarith [mul_pos hdelta_pos (by linarith : 0 < 1 + c)]

/-- Range `[u_2, u_1]`, endpoint attainment at `0` and `2K(k)/\mu`, and `4K(k)/\mu`-periodicity of
`periodicXiCn` when `u_2 < u_1` and `\eta \neq 0`. -/
theorem periodicXiCn_range_and_periodic {u1 u2 gamma eta : ℝ} (hu21 : u2 < u1) (heta : eta ≠ 0) :
    (∀ x : ℝ, u2 ≤ periodicXiCn u1 u2 gamma eta x ∧ periodicXiCn u1 u2 gamma eta x ≤ u1) ∧
    periodicXiCn u1 u2 gamma eta 0 = u1 ∧
    periodicXiCn u1 u2 gamma eta
      (2 * legendreK (ellipticKCn u1 u2 gamma eta) / ellipticMu u1 u2 gamma eta) = u2 ∧
    Function.Periodic (periodicXiCn u1 u2 gamma eta)
      (4 * legendreK (ellipticKCn u1 u2 gamma eta) / ellipticMu u1 u2 gamma eta) := by
  rcases ellipticCn_params_bounds hu21 heta with ⟨hdelta_pos, hmu_pos, _, hk_lt, _, hden_pos⟩
  set k := ellipticKCn u1 u2 gamma eta; set mu := ellipticMu u1 u2 gamma eta
  set delta := ellipticDelta u1 u2 gamma eta
  refine ⟨fun x ↦ ?_, ?_, ?_, fun x ↦ ?_⟩
  · set c := jacobiCn k (mu * x)
    rcases jacobiCn_bounds k (mu * x) with ⟨hc_lo, hc_hi⟩
    have hD : 0 < 1 + delta + (delta - 1) * c := hden_pos x
    have hxi_c : periodicXiCn u1 u2 gamma eta x =
        u1 + (u2 - u1) * (1 - c) / (1 + delta + (delta - 1) * c) := rfl
    have hhi : periodicXiCn u1 u2 gamma eta x - u1 ≤ 0 := by
      rw [hxi_c, add_sub_cancel_left]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)) hD.le
    have hlo : 0 ≤ periodicXiCn u1 u2 gamma eta x - u2 := by
      rw [hxi_c, show u1 + (u2 - u1) * (1 - c) / (1 + delta + (delta - 1) * c) - u2 =
        (u1 - u2) + (u2 - u1) * (1 - c) / (1 + delta + (delta - 1) * c) by ring,
        add_div' _ _ _ hD.ne', show (u1 - u2) * (1 + delta + (delta - 1) * c) +
          (u2 - u1) * (1 - c) = (u1 - u2) * delta * (1 + c) by ring]
      exact div_nonneg (mul_nonneg (mul_nonneg (by linarith) hdelta_pos.le) (by linarith)) hD.le
    exact ⟨by linarith, by linarith⟩
  · rw [periodicXiCn_def, mul_zero, jacobiCn_zero, sub_self, mul_zero, zero_div, add_zero]
  · rw [periodicXiCn_def, show ellipticKCn u1 u2 gamma eta = k from rfl,
      show ellipticMu u1 u2 gamma eta = mu from rfl,
      show ellipticDelta u1 u2 gamma eta = delta from rfl, mul_div_cancel₀ _ hmu_pos.ne']
    have hc2K : jacobiCn k (2 * legendreK k) = -1 := by
      simpa using (jacobiCn_antiperiodic hk_lt 0).trans (by rw [jacobiCn_zero])
    rw [hc2K]; field_simp [hdelta_pos.ne']; ring
  · rw [periodicXiCn_def, periodicXiCn_def, show ellipticKCn u1 u2 gamma eta = k from rfl,
      show ellipticMu u1 u2 gamma eta = mu from rfl, mul_add, mul_div_cancel₀ _ hmu_pos.ne',
      jacobiCn_periodic hk_lt (mu * x)]

/-- Differentiability, vanishing initial slope, first-order quartic quadrature identity, and
second-order ODE for `periodicXiCn` when `u_2 < u_1` and `\eta \neq 0`. -/
theorem periodicXiCn_quadrature {u1 u2 gamma eta : ℝ} (hu21 : u2 < u1) (heta : eta ≠ 0) :
    deriv (periodicXiCn u1 u2 gamma eta) 0 = 0 ∧
    (∀ x : ℝ, DifferentiableAt ℝ (periodicXiCn u1 u2 gamma eta) x) ∧
    (∀ x : ℝ, deriv (periodicXiCn u1 u2 gamma eta) x ^ 2 +
      (periodicXiCn u1 u2 gamma eta x - u1) * (periodicXiCn u1 u2 gamma eta x - u2) *
        ((periodicXiCn u1 u2 gamma eta x - gamma) ^ 2 + eta ^ 2) = 0) ∧
    (∀ x : ℝ, HasDerivAt (deriv (periodicXiCn u1 u2 gamma eta))
      (-((2 * periodicXiCn u1 u2 gamma eta x - u1 - u2) *
          ((periodicXiCn u1 u2 gamma eta x - gamma) ^ 2 + eta ^ 2) +
        2 * (periodicXiCn u1 u2 gamma eta x - u1) * (periodicXiCn u1 u2 gamma eta x - u2) *
          (periodicXiCn u1 u2 gamma eta x - gamma)) / 2) x) := by
  rcases ellipticCn_core_alg hu21 heta with
    ⟨hA1_pos, hA2_pos, hA1_sq, hA2_sq, hmu_sq, hmu_pos, _, hk_sq, hk_lt⟩
  rcases ellipticCn_params_bounds hu21 heta with ⟨_, _, _, _, _, hden_pos⟩
  set A1 := Real.sqrt ((u1 - gamma) ^ 2 + eta ^ 2)
  set A2 := Real.sqrt ((u2 - gamma) ^ 2 + eta ^ 2)
  set M := (u1 - gamma) * (u2 - gamma) + eta ^ 2
  set k := ellipticKCn u1 u2 gamma eta; set mu := ellipticMu u1 u2 gamma eta
  set xi := periodicXiCn u1 u2 gamma eta
  let s : ℝ → ℝ := fun x ↦ jacobiSn k (mu * x)
  let cn : ℝ → ℝ := fun x ↦ jacobiCn k (mu * x)
  let dn : ℝ → ℝ := fun x ↦ jacobiDn k (mu * x)
  let E : ℝ → ℝ := fun x ↦ A1 * (1 - cn x) + A2 * (1 + cn x)
  have hE_eq : ∀ x : ℝ, E x = A1 * (1 + ellipticDelta u1 u2 gamma eta +
      (ellipticDelta u1 u2 gamma eta - 1) * cn x) := fun x ↦ by
    dsimp only [E]; rw [ellipticDelta_def]; field_simp [hA1_pos.ne']; ring
  have hE_pos : ∀ x : ℝ, 0 < E x := fun x ↦ by rw [hE_eq x]; exact mul_pos hA1_pos (hden_pos x)
  have hxi_E : ∀ x : ℝ, xi x = u1 + A1 * (u2 - u1) * (1 - cn x) / E x := fun x ↦ by
    have hd_ne := (hden_pos x).ne'
    dsimp only [xi]; rw [periodicXiCn_def, hE_eq x]
    change u1 + (u2 - u1) * (1 - cn x) /
      (1 + ellipticDelta u1 u2 gamma eta + (ellipticDelta u1 u2 gamma eta - 1) * cn x) = _
    field_simp [hA1_pos.ne', hd_ne]
  let xi' : ℝ → ℝ := fun x ↦ 2 * A1 * A2 * mu * (u2 - u1) * s x * dn x / E x ^ 2
  have hd1 : ∀ x : ℝ, HasDerivAt xi (xi' x) x := fun x ↦ by
    have hdcn := (hasDerivAt_jacobi_scaled hk_lt mu x).2.1
    have hdE : HasDerivAt E ((A2 - A1) * (-s x * dn x * mu)) x := by
      rw [show E = fun y ↦ (A1 + A2) + (A2 - A1) * cn y by ext y; dsimp only [E]; ring]
      exact (hdcn.const_mul (A2 - A1)).const_add (A1 + A2)
    convert (((hdcn.const_sub 1).const_mul (A1 * (u2 - u1))).div hdE
      (hE_pos x).ne').const_add u1 using 1
    · ext y; simp only [Pi.div_apply]; exact hxi_E y
    · have hEx : A1 * (1 - cn x) + A2 * (1 + cn x) ≠ 0 := (hE_pos x).ne'
      dsimp only [xi', E]; field_simp [hEx]; ring
  have hquad : ∀ x : ℝ, xi' x ^ 2 + (xi x - u1) * (xi x - u2) *
      ((xi x - gamma) ^ 2 + eta ^ 2) = 0 := fun x ↦ by
    have hEx : E x ≠ 0 := (hE_pos x).ne'
    have hsc : cn x ^ 2 = 1 - s x ^ 2 := by
      dsimp only [s, cn]; linarith [jacobiSn_sq_add_jacobiCn_sq k (mu * x)]
    have hdn2 : dn x ^ 2 = 1 - k ^ 2 * s x ^ 2 := jacobiDn_sq hk_lt.le (mu * x)
    have hk_rel : 2 * A1 * A2 * k ^ 2 = A1 * A2 - M := by
      dsimp only [k]; rw [hk_sq]; field_simp [(mul_pos hA1_pos hA2_pos).ne']
    have hx1 : xi x - u1 = A1 * (u2 - u1) * (1 - cn x) / E x := by rw [hxi_E x]; ring
    have hx2 : xi x - u2 = A2 * (u1 - u2) * (1 + cn x) / E x := by
      rw [hxi_E x]; field_simp [hEx]; dsimp only [E]; ring
    have hprod12 : (xi x - u1) * (xi x - u2) = -A1 * A2 * (u1 - u2) ^ 2 * s x ^ 2 / E x ^ 2 := by
      rw [hx1, hx2, div_mul_div_comm, ← sq]; congr 1
      linear_combination A1 * A2 * (u1 - u2) ^ 2 * hsc
    have hxg : xi x - gamma = ((u2 - gamma) * A1 * (1 - cn x) +
        (u1 - gamma) * A2 * (1 + cn x)) / E x := by
      rw [hxi_E x]; field_simp [hEx]; dsimp only [E]; ring
    have hquad_ge : (xi x - gamma) ^ 2 + eta ^ 2 = 4 * A1 ^ 2 * A2 ^ 2 * dn x ^ 2 / E x ^ 2 := by
      rw [hxg, hdn2]; field_simp [hEx]; dsimp only [E, M] at *
      linear_combination -A1 ^ 2 * (1 - cn x) ^ 2 * hA2_sq - A2 ^ 2 * (1 + cn x) ^ 2 * hA1_sq +
        2 * A1 * A2 * (A1 * A2 - ((u1 - gamma) * (u2 - gamma) + eta ^ 2)) * hsc +
        2 * A1 * A2 * s x ^ 2 * hk_rel
    rw [hprod12, hquad_ge]; dsimp only [xi']; field_simp [hEx]
    linear_combination 4 * A1 ^ 2 * A2 ^ 2 * (u1 - u2) ^ 2 * s x ^ 2 * dn x ^ 2 * hmu_sq
  rcases contDiff_one_jacobi_scaled hk_lt mu with ⟨hcd_s, hcd_cn, hcd_dn⟩
  have hcd_E : ContDiff ℝ 1 E := (contDiff_const.mul (contDiff_const.sub hcd_cn)).add
    (contDiff_const.mul (contDiff_const.add hcd_cn))
  have hcd_xi' : ContDiff ℝ 1 xi' :=
    ((contDiff_const.mul hcd_s).mul hcd_dn).div (hcd_E.pow 2) fun x ↦ pow_ne_zero 2 (hE_pos x).ne'
  have hnz : ∀ a b : ℝ, a < b → ∃ x : ℝ, a < x ∧ x < b ∧ xi' x ≠ 0 := fun a b hab ↦ by
    obtain ⟨x, hax, hxb, hsin_ne⟩ := exists_jacobiAm_sin_ne_zero k hmu_pos zero_lt_one hab
    have hs_ne : s x ≠ 0 := by dsimp only [s]; rw [jacobiSn_def]; simpa using hsin_ne
    refine ⟨x, hax, hxb, div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero (by norm_num) hA1_pos.ne') hA2_pos.ne') hmu_pos.ne') (by linarith))
      hs_ne) (jacobiDn_pos hk_lt (mu * x)).ne') (pow_ne_zero 2 (hE_pos x).ne')⟩
  have hd0 : deriv xi 0 = 0 := by
    rw [(hd1 0).deriv]; dsimp only [xi', s]; rw [mul_zero, jacobiSn_zero]; ring
  exact ⟨hd0, fun x ↦ (hd1 x).differentiableAt, fun x ↦ by rw [(hd1 x).deriv]; exact hquad x,
    two_mul_deriv2_add_poly_eq_zero hd1 hcd_xi' (hasDerivAt_prod2_quad u1 u2 gamma eta)
      (by fun_prop) hquad hnz⟩

/-! ### 3. Lower `RegionIII` Periodic Quadrature Solution: Counterexample and Repair -/

/-- The `+`-sign Jacobi `\mathrm{sn}^2` expression printed in `(6.9)` when
`(u_4 - u_2)` is replaced by `+(u_2 - u_4)` without reversing signs in `(6.6)` root exchange. -/
def periodicXiSnPaper69 (u1 u2 u3 u4 x : ℝ) : ℝ :=
  u2 + (u2 - u3) * (u2 - u4) /
    ((u2 - u4) + (u3 - u4) * jacobiSn (ellipticK u1 u2 u3 u4) (ellipticNu u1 u2 u3 u4 * x) ^ 2)

/-- Definitional formula for `periodicXiSnPaper69`. -/
theorem periodicXiSnPaper69_def (u1 u2 u3 u4 x : ℝ) :
    periodicXiSnPaper69 u1 u2 u3 u4 x = u2 + (u2 - u3) * (u2 - u4) /
      ((u2 - u4) + (u3 - u4) *
        jacobiSn (ellipticK u1 u2 u3 u4) (ellipticNu u1 u2 u3 u4 * x) ^ 2) := by rfl

private lemma periodicXiSnPaper69_turning_vals {u1 u2 u3 u4 : ℝ}
    (hu43 : u4 < u3) (hu32 : u3 < u2) (hu21 : u2 < u1) :
    periodicXiSnPaper69 u1 u2 u3 u4 0 = 2 * u2 - u3 ∧
    deriv (periodicXiSnPaper69 u1 u2 u3 u4) 0 = 0 ∧
    periodicXiSnPaper69 u1 u2 u3 u4
      (legendreK (ellipticK u1 u2 u3 u4) / ellipticNu u1 u2 u3 u4) =
      u2 + (u2 - u3) * (u2 - u4) / (u2 + u3 - 2 * u4) ∧
    deriv (periodicXiSnPaper69 u1 u2 u3 u4)
      (legendreK (ellipticK u1 u2 u3 u4) / ellipticNu u1 u2 u3 u4) = 0 := by
  rcases ellipticNu_ellipticK_bounds hu43.le hu32 hu21 with ⟨hnu, _, hk_lt, _⟩
  set k := ellipticK u1 u2 u3 u4; set nu := ellipticNu u1 u2 u3 u4
  have hval0 : periodicXiSnPaper69 u1 u2 u3 u4 0 = 2 * u2 - u3 := by
    rw [periodicXiSnPaper69_def, mul_zero, jacobiSn_zero]; field_simp [show u2 - u4 ≠ 0 by linarith]
    ring
  have hvalK : periodicXiSnPaper69 u1 u2 u3 u4 (legendreK k / nu) =
      u2 + (u2 - u3) * (u2 - u4) / (u2 + u3 - 2 * u4) := by
    rw [periodicXiSnPaper69_def, show ellipticK u1 u2 u3 u4 = k from rfl,
      show ellipticNu u1 u2 u3 u4 = nu from rfl, mul_div_cancel₀ _ hnu.ne',
      jacobiSn_legendreK hk_lt]; congr 2; ring
  have hd_at : ∀ x : ℝ, jacobiSn k (nu * x) * jacobiCn k (nu * x) = 0 →
      deriv (periodicXiSnPaper69 u1 u2 u3 u4) x = 0 := fun x hsc0 ↦ by
    have hdD : HasDerivAt (fun y ↦ (u2 - u4) + (u3 - u4) * jacobiSn k (nu * y) ^ 2) 0 x := by
      convert (((hasDerivAt_jacobi_scaled hk_lt nu x).1.pow 2).const_mul (u3 - u4)).const_add
        (u2 - u4) using 1
      linear_combination -2 * (u3 - u4) * jacobiDn k (nu * x) * nu * hsc0
    have hD_pos : 0 < (u2 - u4) + (u3 - u4) * jacobiSn k (nu * x) ^ 2 :=
      add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg (by linarith) (sq_nonneg _))
    have htot : HasDerivAt (periodicXiSnPaper69 u1 u2 u3 u4) 0 x := by
      convert ((hasDerivAt_const x ((u2 - u3) * (u2 - u4))).div hdD hD_pos.ne').const_add u2 using 1
      · ext y; simp only [Pi.div_apply]; exact periodicXiSnPaper69_def u1 u2 u3 u4 y
      · simp
    exact htot.deriv
  exact ⟨hval0, hd_at 0 (by rw [mul_zero, jacobiSn_zero, zero_mul]), hvalK,
    hd_at (legendreK k / nu) (by rw [mul_div_cancel₀ _ hnu.ne', jacobiCn_legendreK hk_lt,
      mul_zero])⟩

/-- Counterexample demonstrating that `periodicXiSnPaper69` violates both the target interval
`[u_4, u_3]` and the quartic quadrature ODE for all `u_4 < u_3 < u_2 < u_1`, and already at `x = 0`
on the genuine `\mathrm{RegionIII}` point `\beta_1 = 11/10`, `\beta_2 = 14/10`. -/
theorem sec64_eq69_counterexample :
    (∀ u1 u2 u3 u4 : ℝ, u4 < u3 → u3 < u2 → u2 < u1 →
      (∀ x : ℝ, u3 < periodicXiSnPaper69 u1 u2 u3 u4 x ∧
        periodicXiSnPaper69 u1 u2 u3 u4 x ∉ Set.Icc u4 u3) ∧
      (2 * u2 - u3 ≠ u1 →
        deriv (periodicXiSnPaper69 u1 u2 u3 u4) 0 ^ 2 +
          (periodicXiSnPaper69 u1 u2 u3 u4 0 - u1) * (periodicXiSnPaper69 u1 u2 u3 u4 0 - u2) *
            (periodicXiSnPaper69 u1 u2 u3 u4 0 - u3) *
            (periodicXiSnPaper69 u1 u2 u3 u4 0 - u4) ≠ 0) ∧
      (∃ x : ℝ,
        deriv (periodicXiSnPaper69 u1 u2 u3 u4) x ^ 2 +
          (periodicXiSnPaper69 u1 u2 u3 u4 x - u1) * (periodicXiSnPaper69 u1 u2 u3 u4 x - u2) *
            (periodicXiSnPaper69 u1 u2 u3 u4 x - u3) *
            (periodicXiSnPaper69 u1 u2 u3 u4 x - u4) ≠ 0)) ∧
    (let beta1 : ℝ := 11 / 10; let beta2 : ℝ := 14 / 10
     let omega : ℝ := -(beta1 ^ 2 + beta1⁻¹ ^ 2 + beta2 ^ 2 + beta2⁻¹ ^ 2) / 4
     let b : ℝ := (beta1 ^ 2 + beta1⁻¹ ^ 2 - beta2 ^ 2 - beta2⁻¹ ^ 2) ^ 2 / 16
     let u1 : ℝ := (beta1 + beta1⁻¹ + beta2 + beta2⁻¹) ^ 2 / 4
     let u2 : ℝ := (beta1 - beta1⁻¹ + beta2 - beta2⁻¹) ^ 2 / 4
     let u3 : ℝ := (beta1 - beta1⁻¹ - beta2 + beta2⁻¹) ^ 2 / 4
     let u4 : ℝ := (beta1 + beta1⁻¹ - beta2 - beta2⁻¹) ^ 2 / 4
     RegionIII b omega ∧ u3 < periodicXiSnPaper69 u1 u2 u3 u4 0 ∧
     periodicXiSnPaper69 u1 u2 u3 u4 0 ∉ Set.Icc u4 u3 ∧
     deriv (periodicXiSnPaper69 u1 u2 u3 u4) 0 ^ 2 +
       (periodicXiSnPaper69 u1 u2 u3 u4 0 - u1) * (periodicXiSnPaper69 u1 u2 u3 u4 0 - u2) *
         (periodicXiSnPaper69 u1 u2 u3 u4 0 - u3) *
         (periodicXiSnPaper69 u1 u2 u3 u4 0 - u4) ≠ 0) := by
  have hat0 : ∀ {u1 u2 u3 u4 : ℝ}, u4 < u3 → u3 < u2 → u2 < u1 → 2 * u2 - u3 ≠ u1 →
      deriv (periodicXiSnPaper69 u1 u2 u3 u4) 0 ^ 2 +
        (periodicXiSnPaper69 u1 u2 u3 u4 0 - u1) * (periodicXiSnPaper69 u1 u2 u3 u4 0 - u2) *
          (periodicXiSnPaper69 u1 u2 u3 u4 0 - u3) *
          (periodicXiSnPaper69 u1 u2 u3 u4 0 - u4) ≠ 0 := fun hu43 hu32 hu21 hne ↦ by
    rcases periodicXiSnPaper69_turning_vals hu43 hu32 hu21 with ⟨hv0, hd0, _, _⟩
    rw [hd0, hv0, zero_pow two_ne_zero, zero_add]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hne) (by linarith))
      (by linarith)) (by linarith)
  have hgt : ∀ (u1 : ℝ) {u2 u3 u4 : ℝ}, u4 < u3 → u3 < u2 → ∀ x : ℝ,
      u3 < periodicXiSnPaper69 u1 u2 u3 u4 x := fun u1 {u2 u3 u4} hu43 hu32 x ↦ by
    rw [periodicXiSnPaper69_def]
    linarith [div_pos (mul_pos (by linarith : 0 < u2 - u3) (by linarith : 0 < u2 - u4))
      (add_pos_of_pos_of_nonneg (by linarith : 0 < u2 - u4) (mul_nonneg
        (by linarith : 0 ≤ u3 - u4)
        (sq_nonneg (jacobiSn (ellipticK u1 u2 u3 u4) (ellipticNu u1 u2 u3 u4 * x)))))]
  refine ⟨fun u1 u2 u3 u4 hu43 hu32 hu21 ↦
    ⟨fun x ↦ ⟨hgt u1 hu43 hu32 x, fun hx ↦ not_le_of_gt (hgt u1 hu43 hu32 x) (Set.mem_Icc.mp hx).2⟩,
     hat0 hu43 hu32 hu21, ?_⟩, ?_⟩
  · by_cases hne : 2 * u2 - u3 ≠ u1
    · exact ⟨0, hat0 hu43 hu32 hu21 hne⟩
    · push Not at hne
      rcases periodicXiSnPaper69_turning_vals hu43 hu32 hu21 with ⟨_, _, hvK, hdK⟩
      refine ⟨legendreK (ellipticK u1 u2 u3 u4) / ellipticNu u1 u2 u3 u4, ?_⟩
      rw [hdK, hvK, zero_pow two_ne_zero, zero_add]
      set y := u2 + (u2 - u3) * (u2 - u4) / (u2 + u3 - 2 * u4)
      have hy_gt : u2 < y := by
        dsimp only [y]
        linarith [div_pos (mul_pos (by linarith : 0 < u2 - u3) (by linarith : 0 < u2 - u4))
          (by linarith : 0 < u2 + u3 - 2 * u4)]
      have hy_lt : y < 2 * u2 - u3 := by
        dsimp only [y]
        have : (u2 - u3) * (u2 - u4) / (u2 + u3 - 2 * u4) < u2 - u3 := by
          rw [div_lt_iff₀ (by linarith)]; nlinarith
        linarith
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by linarith) (by linarith)) (by linarith))
        (by linarith)
  · intro beta1 beta2 omega b u1 u2 u3 u4
    rcases sec64_parameterization (by norm_num : (1 : ℝ) < 11 / 10)
      (by norm_num : (11 / 10 : ℝ) < 14 / 10) with
      ⟨hIII, _, _, _, _, _, _, _, hu43, hu3s, hsu2, hu21, _⟩
    have hu32 := lt_trans hu3s hsu2
    exact ⟨hIII, hgt u1 hu43 hu32 0,
      fun hx ↦ not_le_of_gt (hgt u1 hu43 hu32 0) (Set.mem_Icc.mp hx).2,
      hat0 hu43 hu32 hu21 (by dsimp only [u1, u2, u3, beta1, beta2]; norm_num)⟩

/-- Repaired Jacobi `\mathrm{sn}^2` periodic quadrature profile for the lower `\mathrm{RegionIII}`
family in `[u_4, u_3]`:
`\xi(x) = u_2 - (u_2 - u_3)(u_2 - u_4) / ((u_2 - u_4) - (u_3 - u_4)\mathrm{sn}^2(\nu x; k))`. -/
def periodicXiSnLower (u1 u2 u3 u4 x : ℝ) : ℝ :=
  u2 - (u2 - u3) * (u2 - u4) /
    ((u2 - u4) - (u3 - u4) * jacobiSn (ellipticK u1 u2 u3 u4) (ellipticNu u1 u2 u3 u4 * x) ^ 2)

/-- Definitional formula for `periodicXiSnLower`. -/
theorem periodicXiSnLower_def (u1 u2 u3 u4 x : ℝ) :
    periodicXiSnLower u1 u2 u3 u4 x = u2 - (u2 - u3) * (u2 - u4) /
      ((u2 - u4) - (u3 - u4) *
        jacobiSn (ellipticK u1 u2 u3 u4) (ellipticNu u1 u2 u3 u4 * x) ^ 2) := by rfl

/-- Exchanging `u_1 \leftrightarrow u_3` and `u_2 \leftrightarrow u_4` in `periodicXiSn` preserves
`ellipticNu` and `ellipticK` and yields `periodicXiSnLower` identically. -/
theorem periodicXiSnLower_eq_periodicXiSn_swap (u1 u2 u3 u4 x : ℝ) :
    ellipticNu u3 u4 u1 u2 = ellipticNu u1 u2 u3 u4 ∧
    ellipticK u3 u4 u1 u2 = ellipticK u1 u2 u3 u4 ∧
    periodicXiSnLower u1 u2 u3 u4 x = periodicXiSn u3 u4 u1 u2 x := by
  have hnu : ellipticNu u3 u4 u1 u2 = ellipticNu u1 u2 u3 u4 := by
    rw [ellipticNu_def, ellipticNu_def]; congr 2; ring
  have hk : ellipticK u3 u4 u1 u2 = ellipticK u1 u2 u3 u4 := by
    rw [ellipticK_def, ellipticK_def]; congr 2 <;> ring
  refine ⟨hnu, hk, ?_⟩
  rw [periodicXiSnLower_def, periodicXiSn_def, hnu, hk]
  set S := jacobiSn (ellipticK u1 u2 u3 u4) (ellipticNu u1 u2 u3 u4 * x) ^ 2
  rw [show (u3 - u2) * (u4 - u2) = (u2 - u3) * (u2 - u4) by ring,
    show (u4 - u2) + (u3 - u4) * S = -((u2 - u4) - (u3 - u4) * S) by ring,
    div_neg, ← sub_eq_add_neg]

/-- Range `[u_4, u_3]`, endpoint attainment at `0` and `K(k)/\nu`, and `2K(k)/\nu`-periodicity of
`periodicXiSnLower` when `u_4 < u_3 < u_2 < u_1`. -/
theorem periodicXiSnLower_range_and_periodic {u1 u2 u3 u4 : ℝ}
    (hu43 : u4 < u3) (hu32 : u3 < u2) (hu21 : u2 < u1) :
    (∀ x : ℝ, u4 ≤ periodicXiSnLower u1 u2 u3 u4 x ∧ periodicXiSnLower u1 u2 u3 u4 x ≤ u3) ∧
    periodicXiSnLower u1 u2 u3 u4 0 = u3 ∧
    periodicXiSnLower u1 u2 u3 u4
      (legendreK (ellipticK u1 u2 u3 u4) / ellipticNu u1 u2 u3 u4) = u4 ∧
    Function.Periodic (periodicXiSnLower u1 u2 u3 u4)
      (2 * legendreK (ellipticK u1 u2 u3 u4) / ellipticNu u1 u2 u3 u4) := by
  have hden : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → (u4 - u2) + (u3 - u4) * s ≠ 0 := fun s _ hs1 ↦
    (by nlinarith : (u4 - u2) + (u3 - u4) * s < 0).ne
  rcases periodicXiSn_core_properties u3 u4 u1 u2 (by nlinarith) (by nlinarith) (by nlinarith)
    (by linarith) (by linarith) (by linarith) hden with ⟨h0, hK, hper, _⟩
  rcases periodicXiSnLower_eq_periodicXiSn_swap u1 u2 u3 u4 0 with ⟨hnu_eq, hk_eq, _⟩
  rw [funext fun x ↦ (periodicXiSnLower_eq_periodicXiSn_swap u1 u2 u3 u4 x).2.2, ← hnu_eq, ← hk_eq]
  refine ⟨fun x ↦ ?_, h0, hK, hper⟩
  set s2 := jacobiSn (ellipticK u1 u2 u3 u4) (ellipticNu u1 u2 u3 u4 * x) ^ 2
  rcases jacobiSn_sq_bounds (ellipticK u1 u2 u3 u4) (ellipticNu u1 u2 u3 u4 * x) with ⟨hs0, hs1⟩
  have hD_pos : 0 < (u2 - u4) - (u3 - u4) * s2 := by nlinarith
  rw [(periodicXiSnLower_eq_periodicXiSn_swap u1 u2 u3 u4 x).2.2.symm.trans
    (periodicXiSnLower_def u1 u2 u3 u4 x)]
  have hlo : 0 ≤ u2 - (u2 - u3) * (u2 - u4) / ((u2 - u4) - (u3 - u4) * s2) - u4 := by
    rw [show u2 - (u2 - u3) * (u2 - u4) / ((u2 - u4) - (u3 - u4) * s2) - u4 =
      (u3 - u4) * (u2 - u4) * (1 - s2) / ((u2 - u4) - (u3 - u4) * s2) by
        field_simp [hD_pos.ne']; ring]
    exact div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) hD_pos.le
  have hhi : 0 ≤ u3 - (u2 - (u2 - u3) * (u2 - u4) / ((u2 - u4) - (u3 - u4) * s2)) := by
    rw [show u3 - (u2 - (u2 - u3) * (u2 - u4) / ((u2 - u4) - (u3 - u4) * s2)) =
      (u2 - u3) * (u3 - u4) * s2 / ((u2 - u4) - (u3 - u4) * s2) by field_simp [hD_pos.ne']; ring]
    exact div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) hs0) hD_pos.le
  exact ⟨by linarith, by linarith⟩

/-- Differentiability, vanishing initial slope, first-order quartic quadrature identity, and
second-order ODE for `periodicXiSnLower` when `u_4 < u_3 < u_2 < u_1`. -/
theorem periodicXiSnLower_quadrature {u1 u2 u3 u4 : ℝ}
    (hu43 : u4 < u3) (hu32 : u3 < u2) (hu21 : u2 < u1) :
    deriv (periodicXiSnLower u1 u2 u3 u4) 0 = 0 ∧
    (∀ x : ℝ, DifferentiableAt ℝ (periodicXiSnLower u1 u2 u3 u4) x) ∧
    (∀ x : ℝ, deriv (periodicXiSnLower u1 u2 u3 u4) x ^ 2 +
      (periodicXiSnLower u1 u2 u3 u4 x - u1) * (periodicXiSnLower u1 u2 u3 u4 x - u2) *
        (periodicXiSnLower u1 u2 u3 u4 x - u3) * (periodicXiSnLower u1 u2 u3 u4 x - u4) = 0) ∧
    (∀ x : ℝ, HasDerivAt (deriv (periodicXiSnLower u1 u2 u3 u4))
      (-((2 * periodicXiSnLower u1 u2 u3 u4 x - u1 - u2) *
          (periodicXiSnLower u1 u2 u3 u4 x - u3) * (periodicXiSnLower u1 u2 u3 u4 x - u4) +
        (periodicXiSnLower u1 u2 u3 u4 x - u1) * (periodicXiSnLower u1 u2 u3 u4 x - u2) *
          (2 * periodicXiSnLower u1 u2 u3 u4 x - u3 - u4)) / 2) x) := by
  have hden : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → (u4 - u2) + (u3 - u4) * s ≠ 0 := fun s _ hs1 ↦
    (by nlinarith : (u4 - u2) + (u3 - u4) * s < 0).ne
  rcases periodicXiSn_core_properties u3 u4 u1 u2 (by nlinarith) (by nlinarith) (by nlinarith)
    (by linarith) (by linarith) (by linarith) hden with ⟨_, _, _, hd0, hdiff, hq, hd2⟩
  rw [funext fun x ↦ (periodicXiSnLower_eq_periodicXiSn_swap u1 u2 u3 u4 x).2.2]
  exact ⟨hd0, hdiff, fun x ↦ by linear_combination hq x, fun x ↦ by convert hd2 x using 1; ring⟩

/-! ### 4. Smooth Phase Lift to Cylinder, Polar, Standing-Wave, and MTM Equations -/

/-- Smooth quadrature lift `\theta(x) = \theta_0 + \int_0^x (\xi(s) - b/\xi(s))\,ds` with initial
branch `\theta_0 \in \{0, \pi\}` selected by `-(\xi(0)^2 + 2\omega\xi(0) + b)/(2\xi(0))`. -/
def quadratureTheta (omega b : ℝ) (xi : ℝ → ℝ) (x : ℝ) : ℝ :=
  (if 0 ≤ -(xi 0 ^ 2 + 2 * omega * xi 0 + b) / (2 * xi 0) then (0 : ℝ) else Real.pi) +
    ∫ s in (0 : ℝ)..x, (xi s - b / xi s)

/-- Definitional formula for `quadratureTheta`. -/
theorem quadratureTheta_def (omega b : ℝ) (xi : ℝ → ℝ) (x : ℝ) :
    quadratureTheta omega b xi x =
      (if 0 ≤ -(xi 0 ^ 2 + 2 * omega * xi 0 + b) / (2 * xi 0) then (0 : ℝ) else Real.pi) +
        ∫ s in (0 : ℝ)..x, (xi s - b / xi s) := by rfl

/-- General smooth phase-lifting theorem: any positive profile `\xi` satisfying `\xi'(0) = 0`,
`(\xi')^2 + R(\xi) = 0`, and `2\xi'' + R'(\xi) = 0` lifts via `quadratureTheta` to an exact
solution of `IsXiThetaODE` on the level set `levelFunction = b`. -/
theorem isXiThetaODE_of_quadrature {omega b : ℝ} {xi : ℝ → ℝ}
    (hdiff : Differentiable ℝ xi) (hpos : ∀ x : ℝ, 0 < xi x) (h0 : deriv xi 0 = 0)
    (hquad : ∀ x : ℝ, deriv xi x ^ 2 + quarticRReal omega b (xi x) = 0)
    (hquad2 : ∀ x : ℝ, HasDerivAt (deriv xi)
      (-(4 * xi x ^ 3 + 12 * omega * xi x ^ 2 +
        2 * (4 * omega ^ 2 + 2 * b - 4) * xi x + 4 * b * omega) / 2) x) :
    let theta := quadratureTheta omega b xi
    IsXiThetaODE omega xi theta ∧ (∀ x : ℝ, levelFunction omega (theta x) (xi x) = b) ∧
    (∀ x : ℝ, deriv theta x = xi x - b / xi x) ∧
    (∀ x : ℝ, Real.cos (theta x) = -(xi x ^ 2 + 2 * omega * xi x + b) / (2 * xi x) ∧
      Real.sin (theta x) = deriv xi x / (2 * xi x)) := by
  intro theta
  have hcont_int : Continuous (fun s : ℝ ↦ xi s - b / xi s) :=
    hdiff.continuous.sub (continuous_const.div hdiff.continuous fun s ↦ (hpos s).ne')
  have hd_theta : ∀ x : ℝ, HasDerivAt theta (xi x - b / xi x) x := fun x ↦ by
    dsimp only [theta]; rw [funext (quadratureTheta_def omega b xi)]
    exact ((hcont_int.integral_hasStrictDerivAt 0 x).hasDerivAt).const_add _
  let C : ℝ → ℝ := fun x ↦ -(xi x ^ 2 + 2 * omega * xi x + b) / (2 * xi x)
  let S : ℝ → ℝ := fun x ↦ deriv xi x / (2 * xi x)
  have hCS_sq : ∀ x : ℝ, C x ^ 2 + S x ^ 2 = 1 := fun x ↦ by
    have hxi_ne : xi x ≠ 0 := (hpos x).ne'; have hq := hquad x; rw [quarticRReal_def] at hq
    dsimp only [C, S]; field_simp [hxi_ne]; linear_combination hq
  have hdC : ∀ x : ℝ, HasDerivAt C (-S x * (xi x - b / xi x)) x := fun x ↦ by
    have hxi_ne : xi x ≠ 0 := (hpos x).ne'
    have hnum : HasDerivAt (fun y ↦ -(xi y ^ 2 + 2 * omega * xi y + b))
        (-(2 * xi x * deriv xi x + 2 * omega * deriv xi x)) x := by
      convert (((((hdiff x).hasDerivAt.pow 2).add
        (((hdiff x).hasDerivAt).const_mul (2 * omega))).add_const b).neg) using 1
      simp
    convert hnum.div (((hdiff x).hasDerivAt).const_mul 2) (by linarith [hpos x]) using 1
    dsimp only [S]; field_simp [hxi_ne]; ring
  have hdS : ∀ x : ℝ, HasDerivAt S (C x * (xi x - b / xi x)) x := fun x ↦ by
    have hxi_ne : xi x ≠ 0 := (hpos x).ne'
    have hdx2 : deriv xi x ^ 2 = 4 * xi x ^ 2 - (b + 2 * omega * xi x + xi x ^ 2) ^ 2 := by
      have hq := hquad x; rw [quarticRReal_def] at hq; linarith
    convert (hquad2 x).div (((hdiff x).hasDerivAt).const_mul 2) (by linarith [hpos x]) using 1
    rw [show deriv xi x * (2 * deriv xi x) = 2 * deriv xi x ^ 2 by ring, hdx2]
    dsimp only [C]; field_simp [hxi_ne]; ring
  let err : ℝ → ℝ := fun x ↦ (C x - Real.cos (theta x)) ^ 2 + (S x - Real.sin (theta x)) ^ 2
  have hd_err : ∀ x : ℝ, HasDerivAt err 0 x := fun x ↦ by
    have hc : HasDerivAt (fun y ↦ Real.cos (theta y))
        (-Real.sin (theta x) * (xi x - b / xi x)) x :=
      (Real.hasDerivAt_cos (theta x)).comp x (hd_theta x)
    have hs : HasDerivAt (fun y ↦ Real.sin (theta y))
        (Real.cos (theta x) * (xi x - b / xi x)) x :=
      (Real.hasDerivAt_sin (theta x)).comp x (hd_theta x)
    convert (((hdC x).sub hc).pow 2).add (((hdS x).sub hs).pow 2) using 1
    simp; ring
  have herr0 : err 0 = 0 := by
    have hth0 : theta 0 = if 0 ≤ C 0 then (0 : ℝ) else Real.pi := by
      dsimp only [theta, C]; rw [quadratureTheta_def, intervalIntegral.integral_same, add_zero]
    have hS0 : S 0 = 0 := by dsimp only [S]; rw [h0, zero_div]
    rcases sq_eq_one_iff.mp (by linarith [hCS_sq 0, sq_eq_zero_iff.mpr hS0] : C 0 ^ 2 = 1) with
      hC1 | hCm1
    · dsimp only [err]; rw [hth0, hC1, hS0]; norm_num
    · dsimp only [err]; rw [hth0, hCm1, hS0]; norm_num
  have hCS_eq : ∀ x : ℝ, Real.cos (theta x) = C x ∧ Real.sin (theta x) = S x := fun x ↦ by
    have hx : err x = 0 := (is_const_of_deriv_eq_zero (fun z ↦ (hd_err z).differentiableAt)
      (fun z ↦ (hd_err z).deriv) x 0).trans herr0
    dsimp only [err] at hx
    exact ⟨by nlinarith [sq_nonneg (C x - Real.cos (theta x)),
        sq_nonneg (S x - Real.sin (theta x))],
      by nlinarith [sq_nonneg (C x - Real.cos (theta x)),
        sq_nonneg (S x - Real.sin (theta x))]⟩
  refine ⟨?_, fun x ↦ ?_, fun x ↦ (hd_theta x).deriv, hCS_eq⟩
  · rw [isXiThetaODE_def]; intro x; have hxi_ne : xi x ≠ 0 := (hpos x).ne'
    exact ⟨hdiff x, (hd_theta x).differentiableAt,
      by rw [(hCS_eq x).2]; dsimp only [S]; field_simp [hxi_ne],
      by rw [(hd_theta x).deriv, (hCS_eq x).1]; dsimp only [C]; field_simp [hxi_ne]; ring⟩
  · rw [levelFunction_def, (hCS_eq x).1]; dsimp only [C]; field_simp [(hpos x).ne']; ring

/-- Piecewise `\arccos` branch representation of `quadratureTheta` on `[0, \pi]` and
`[\pi, 2\pi]`. -/
theorem quadratureTheta_arccos_branches {omega b : ℝ} {xi : ℝ → ℝ}
    (hdiff : Differentiable ℝ xi) (hpos : ∀ x : ℝ, 0 < xi x) (h0 : deriv xi 0 = 0)
    (hquad : ∀ x : ℝ, deriv xi x ^ 2 + quarticRReal omega b (xi x) = 0)
    (hquad2 : ∀ x : ℝ, HasDerivAt (deriv xi)
      (-(4 * xi x ^ 3 + 12 * omega * xi x ^ 2 +
        2 * (4 * omega ^ 2 + 2 * b - 4) * xi x + 4 * b * omega) / 2) x) (x : ℝ) :
    let theta := quadratureTheta omega b xi
    (0 ≤ theta x → theta x ≤ Real.pi →
      theta x = Real.arccos (-(xi x ^ 2 + 2 * omega * xi x + b) / (2 * xi x))) ∧
    (Real.pi ≤ theta x → theta x ≤ 2 * Real.pi →
      theta x = 2 * Real.pi - Real.arccos (-(xi x ^ 2 + 2 * omega * xi x + b) / (2 * xi x))) := by
  intro theta
  have hcos := ((isXiThetaODE_of_quadrature hdiff hpos h0 hquad hquad2).2.2.2 x).1
  change Real.cos (theta x) = -(xi x ^ 2 + 2 * omega * xi x + b) / (2 * xi x) at hcos
  refine ⟨fun hlo hhi ↦ by rw [← hcos, Real.arccos_cos hlo hhi], fun hlo hhi ↦ ?_⟩
  rw [← hcos, ← Real.cos_two_pi_sub (theta x), Real.arccos_cos (by linarith) (by linarith)]; ring

/-- Every strictly positive solution `(\xi, \theta)` of `IsXiThetaODE` on level `b` lifts via
`\zeta = \sqrt{\xi}` to `IsPolarODE`, `IsStandingWaveODE`, and `IsMTMSolution` with conserved
Hamiltonian `b` and zero spatial momentum. -/
theorem isPolarODE_and_mtm_of_isXiThetaODE {omega b : ℝ} {xi theta : ℝ → ℝ}
    (hode : IsXiThetaODE omega xi theta) (hpos : ∀ x : ℝ, 0 < xi x)
    (hlevel : ∀ x : ℝ, levelFunction omega (theta x) (xi x) = b) :
    let zeta := fun x ↦ Real.sqrt (xi x)
    let U := polarProfileU zeta theta; let V := polarProfileV zeta theta
    IsPolarODE omega zeta theta ∧ IsStandingWaveODE omega U V ∧
    IsMTMSolution (standingWaveField omega U) (standingWaveField omega V) ∧
    (∀ x : ℝ, spatialHamiltonian omega (U x) (V x) = b ∧ spatialMomentum (U x) (V x) = 0) := by
  intro zeta U V
  have hpolar : IsPolarODE omega zeta theta := by
    rw [isPolarODE_def]; intro x
    rcases (isXiThetaODE_def omega xi theta).mp hode x with ⟨hxi, hth, hdxi, hdth⟩
    have hz_pos : 0 < zeta x := Real.sqrt_pos.mpr (hpos x)
    have hz_sq : zeta x ^ 2 = xi x := Real.sq_sqrt (hpos x).le
    have hdz : HasDerivAt zeta (deriv xi x / (2 * zeta x)) x := hxi.hasDerivAt.sqrt (hpos x).ne'
    exact ⟨hdz.differentiableAt, hth, by rw [hdz.deriv, hdxi, ← hz_sq]; field_simp [hz_pos.ne'],
      by rw [hz_sq]; linarith⟩
  have hsw : IsStandingWaveODE omega U V := isStandingWaveODE_polarProfile_of_isPolarODE hpolar
  exact ⟨hpolar, hsw, (isMTMSolution_standingWave_iff omega U V).mpr hsw, fun x ↦
    ⟨by dsimp only [U, V]; rw [spatialHamiltonian_polarProfile, Real.sq_sqrt (hpos x).le, hlevel x],
     by dsimp only [U, V]; rw [polarProfileV_eq_conj, spatialMomentum_conj]⟩⟩

/-! ### 5. Regional Standing Periodic Waves and Phase Monotonicity / Periodicity -/

private lemma eq_of_cos_eq_sin_eq_abs_lt {a b : ℝ}
    (hcos : Real.cos a = Real.cos b) (hsin : Real.sin a = Real.sin b)
    (hdiff : |a - b| < 2 * Real.pi) : a = b := by
  have hcos_sub : Real.cos (a - b) = 1 := by
    rw [Real.cos_sub, hcos, hsin]; linear_combination Real.sin_sq_add_cos_sq b
  have hsin_half : Real.sin ((a - b) / 2) = 0 := by
    have h2 : Real.cos (2 * ((a - b) / 2)) = 1 := by ring_nf; exact hcos_sub
    rw [Real.cos_two_mul'] at h2
    exact sq_eq_zero_iff.mp (by nlinarith [Real.sin_sq_add_cos_sq ((a - b) / 2)])
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hsin_half
  have hab : a - b = 2 * (n : ℝ) * Real.pi := by linarith
  rcases abs_lt.mp hdiff with ⟨hlo, hhi⟩; rw [hab] at hlo hhi
  have hn_gt : (-1 : ℤ) < n := Int.cast_lt.mp (lt_of_mul_lt_mul_right
    (by push_cast; linarith : ((-1 : ℤ) : ℝ) * (2 * Real.pi) < n * (2 * Real.pi)) (by positivity))
  have hn_lt : n < 1 := Int.cast_lt.mp (lt_of_mul_lt_mul_right
    (by push_cast; linarith : (n : ℝ) * (2 * Real.pi) < ((1 : ℤ) : ℝ) * (2 * Real.pi))
    (by positivity))
  have hn0 : n = 0 := by omega
  simp only [hn0, Int.cast_zero, mul_zero, zero_mul] at hab; linarith

/-- In `\mathrm{RegionII}`, every positive `L`-periodic trajectory `\xi` of `IsXiThetaODE` on level
`b` has an `L`-periodic phase `\theta`, so the profiles `U` and `V` are themselves `L`-periodic. -/
theorem periodic_theta_of_regionII {omega b L : ℝ} {xi theta : ℝ → ℝ}
    (hII : RegionII b omega) (hode : IsXiThetaODE omega xi theta)
    (hpos : ∀ x : ℝ, 0 < xi x) (hlevel : ∀ x : ℝ, levelFunction omega (theta x) (xi x) = b)
    (hper : Function.Periodic xi L) :
    Function.Periodic theta L ∧
    Function.Periodic (polarProfileU (fun x ↦ Real.sqrt (xi x)) theta) L ∧
    Function.Periodic (polarProfileV (fun x ↦ Real.sqrt (xi x)) theta) L := by
  have hb_bounds : 0 < b ∧ -(omega + Real.sqrt b) < 1 := by
    rcases hII with ⟨hb, hwm1, _, _⟩ | ⟨_, hbp, _⟩
    · exact ⟨hb, by linarith [Real.sqrt_pos.mpr hb]⟩
    · have hb : 0 < b := lt_of_le_of_lt (sq_nonneg _) hbp
      have habs := (Real.sqrt_sq_eq_abs (1 + omega)).symm.trans_lt
        (Real.sqrt_lt_sqrt (sq_nonneg _) hbp)
      exact ⟨hb, by linarith [(abs_lt.mp habs).1]⟩
  have hcos_lt : ∀ x : ℝ, Real.cos (theta x) < 1 := fun x ↦ by
    have hp := ((levelCurve_nonneg_xi_iff omega b (theta x) (xi x) (hpos x).le).2.2
      hb_bounds.1).mp (hlevel x)
    linarith [hp.1, hb_bounds.2]
  have hcont_th : Continuous theta := continuous_iff_continuousAt.mpr fun x ↦
    ((isXiThetaODE_def omega xi theta).mp hode x).2.1.continuousAt
  set k0 : ℤ := ⌊theta 0 / (2 * Real.pi)⌋
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hk0_le : 2 * Real.pi * (k0 : ℝ) ≤ theta 0 := by
    linarith [(le_div_iff₀ h2pi_pos).mp (Int.floor_le (theta 0 / (2 * Real.pi)))]
  have hk0_lt : theta 0 < 2 * Real.pi * ((k0 : ℝ) + 1) := by
    linarith [(div_lt_iff₀ h2pi_pos).mp (Int.lt_floor_add_one (theta 0 / (2 * Real.pi)))]
  have hk0_strict : 2 * Real.pi * (k0 : ℝ) < theta 0 :=
    lt_of_le_of_ne hk0_le fun heq ↦ (hcos_lt 0).ne (by
      rw [← heq, show 2 * Real.pi * (k0 : ℝ) = (k0 : ℝ) * (2 * Real.pi) by ring,
        Real.cos_int_mul_two_pi])
  have hstrip : ∀ x : ℝ, 2 * Real.pi * (k0 : ℝ) < theta x ∧
      theta x < 2 * Real.pi * ((k0 : ℝ) + 1) := fun x ↦
    ⟨by by_contra hle; push Not at hle
        obtain ⟨z, _, hz⟩ := intermediate_value_uIcc hcont_th.continuousOn
          (Set.Icc_subset_uIcc ⟨hle, hk0_strict.le⟩)
        exact (hcos_lt z).ne (by rw [hz, show 2 * Real.pi * (k0 : ℝ) =
          (k0 : ℝ) * (2 * Real.pi) by ring, Real.cos_int_mul_two_pi]),
     by by_contra hge; push Not at hge
        obtain ⟨z, _, hz⟩ := intermediate_value_uIcc hcont_th.continuousOn
          (Set.Icc_subset_uIcc ⟨hk0_lt.le, hge⟩)
        exact (hcos_lt z).ne (by rw [hz, show 2 * Real.pi * ((k0 : ℝ) + 1) =
          ((k0 + 1 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring, Real.cos_int_mul_two_pi])⟩
  have hper_th : Function.Periodic theta L := fun x ↦ by
    have hdxi_L : deriv xi (x + L) = deriv xi x := by
      have hcomp : HasDerivAt (fun y ↦ xi (y + L)) (deriv xi (x + L) * 1) x :=
        (((isXiThetaODE_def omega xi theta).mp hode (x + L)).1.hasDerivAt).comp x
          ((hasDerivAt_id' x).add_const L)
      rw [funext hper, mul_one] at hcomp; exact hcomp.deriv.symm
    have hcos_eq : Real.cos (theta (x + L)) = Real.cos (theta x) := by
      have hl1 := hlevel (x + L); have hl2 := hlevel x
      rw [levelFunction_def, hper x] at hl1; rw [levelFunction_def] at hl2
      exact mul_left_cancel₀ (by linarith [hpos x] : 2 * xi x ≠ 0) (by linarith)
    have hsin_eq : Real.sin (theta (x + L)) = Real.sin (theta x) := by
      have hs1 := ((isXiThetaODE_def omega xi theta).mp hode (x + L)).2.2.1
      have hs2 := ((isXiThetaODE_def omega xi theta).mp hode x).2.2.1
      rw [hdxi_L, hper x] at hs1
      exact mul_left_cancel₀ (by linarith [hpos x] : 2 * xi x ≠ 0) (by linarith)
    exact eq_of_cos_eq_sin_eq_abs_lt hcos_eq hsin_eq (abs_lt.mpr
      ⟨by linarith [(hstrip (x + L)).1, (hstrip x).2],
       by linarith [(hstrip (x + L)).2, (hstrip x).1]⟩)
  exact ⟨hper_th, fun x ↦ by simp [polarProfileU_apply, hper x, hper_th x],
    fun x ↦ by simp [polarProfileV_apply, hper x, hper_th x]⟩

private lemma omega_b_eq_of_vieta {omega b omega' b' : ℝ} {S1 S2 : ℂ}
    (hv1 : 4 * (omega : ℂ) = S1) (hv1' : 4 * (omega' : ℂ) = S1)
    (hv2 : 4 * (omega : ℂ) ^ 2 - 4 * (b : ℂ) = S2)
    (hv2' : 4 * (omega' : ℂ) ^ 2 - 4 * (b' : ℂ) = S2) :
    omega = omega' ∧ b = b' := by
  have hw : omega = omega' := by
    linarith [ofReal_injective (by push_cast; exact hv1.trans hv1'.symm :
      ((4 * omega : ℝ) : ℂ) = ((4 * omega' : ℝ) : ℂ))]
  have hv2_sub : 4 * (omega' : ℂ) ^ 2 - 4 * (b : ℂ) = S2 := by rw [← hw]; exact hv2
  have hb : 4 * omega' ^ 2 - 4 * b = 4 * omega' ^ 2 - 4 * b' :=
    ofReal_injective (by push_cast; exact hv2_sub.trans hv2'.symm)
  exact ⟨hw, by linarith⟩

private lemma unit_circle_re_im {z : ℂ} (hz : ‖z‖ = 1) :
    z.re ^ 2 + z.im ^ 2 = 1 ∧ (z.re : ℂ) + I * (z.im : ℂ) = z :=
  ⟨by rw [← one_pow 2, ← hz, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring,
   by rw [mul_comm I]; exact Complex.re_add_im z⟩

private lemma prod4_deriv_eq_quartic {omega b u1 u2 u3 u4 : ℝ}
    (hfac : ∀ y : ℝ, quarticRReal omega b y = (y - u1) * (y - u2) * (y - u3) * (y - u4)) (y : ℝ) :
    (2 * y - u1 - u2) * (y - u3) * (y - u4) + (y - u1) * (y - u2) * (2 * y - u3 - u4) =
      4 * y ^ 3 + 12 * omega * y ^ 2 + 2 * (4 * omega ^ 2 + 2 * b - 4) * y + 4 * b * omega :=
  (hasDerivAt_prod4 u1 u2 u3 u4 y).unique (funext hfac ▸ hasDerivAt_quarticRReal omega b y)

private lemma ne_of_eval_zero_half {f : ℝ → ℝ} {L a b : ℝ} (h0 : f 0 = a) (hhalf : f (L / 2) = b)
    (hab : b < a) : f 0 ≠ f (L / 2) := by rw [h0, hhalf]; exact hab.ne'

private lemma lift_periodicXiSn_solution {omega b u1 u2 u3 u4 : ℝ}
    (hu43 : u4 ≤ u3) (hu32 : u3 < u2) (hu21 : u2 < u1) (hu2_pos : 0 < u2)
    (hfac : ∀ y : ℝ, quarticRReal omega b y = (y - u1) * (y - u2) * (y - u3) * (y - u4)) :
    let L := 2 * legendreK (ellipticK u1 u2 u3 u4) / ellipticNu u1 u2 u3 u4
    let xi := periodicXiSn u1 u2 u3 u4; let theta := quadratureTheta omega b xi
    0 < L ∧ (∀ x : ℝ, u2 ≤ xi x ∧ xi x ≤ u1) ∧ xi 0 ≠ xi (L / 2) ∧ Function.Periodic xi L ∧
    IsXiThetaODE omega xi theta ∧ (∀ x : ℝ, levelFunction omega (theta x) (xi x) = b) ∧
    (∀ x : ℝ, deriv theta x = xi x - b / xi x) := by
  intro L xi theta
  rcases ellipticNu_ellipticK_bounds hu43 hu32 hu21 with ⟨_, _, _, hL_pos⟩
  rcases periodicXiSn_range_and_periodic hu43 hu32 hu21 with ⟨hrange, h0, hK, hper⟩
  rcases periodicXiSn_quadrature hu43 hu32 hu21 with ⟨hd0, hdiff, hq, hd2⟩
  have hpos : ∀ x : ℝ, 0 < xi x := fun x ↦ lt_of_lt_of_le hu2_pos (hrange x).1
  rcases isXiThetaODE_of_quadrature hdiff hpos hd0 (fun x ↦ by rw [hfac (xi x)]; exact hq x)
    (fun x ↦ by rw [← prod4_deriv_eq_quartic hfac (xi x)]; exact hd2 x) with
    ⟨hode, hlevel, hdth, _⟩
  exact ⟨hL_pos, hrange, ne_of_eval_zero_half h0
    (by dsimp only [xi]; rw [show L / 2 = legendreK (ellipticK u1 u2 u3 u4) /
          ellipticNu u1 u2 u3 u4 by dsimp only [L]; ring, hK]) hu21,
    hper, hode, hlevel, hdth⟩

private lemma lift_periodicXiCn_solution {omega b u1 u2 gamma eta : ℝ}
    (hu21 : u2 < u1) (heta : eta ≠ 0) (hu2_pos : 0 < u2)
    (hfac : ∀ y : ℝ, quarticRReal omega b y = (y - u1) * (y - u2) * ((y - gamma) ^ 2 + eta ^ 2)) :
    let L := 4 * legendreK (ellipticKCn u1 u2 gamma eta) / ellipticMu u1 u2 gamma eta
    let xi := periodicXiCn u1 u2 gamma eta; let theta := quadratureTheta omega b xi
    0 < L ∧ (∀ x : ℝ, 0 < xi x) ∧ xi 0 ≠ xi (L / 2) ∧ Function.Periodic xi L ∧
    IsXiThetaODE omega xi theta ∧ ∀ x : ℝ, levelFunction omega (theta x) (xi x) = b := by
  intro L xi theta
  rcases ellipticCn_params_bounds hu21 heta with ⟨_, _, _, _, hL_pos, _⟩
  rcases periodicXiCn_range_and_periodic hu21 heta with ⟨hrange, h0, h2K, hper⟩
  rcases periodicXiCn_quadrature hu21 heta with ⟨hd0, hdiff, hq, hd2⟩
  have hpos : ∀ x : ℝ, 0 < xi x := fun x ↦ lt_of_lt_of_le hu2_pos (hrange x).1
  have hP_eq := fun y : ℝ ↦ (hasDerivAt_prod2_quad u1 u2 gamma eta y).unique
    (funext hfac ▸ hasDerivAt_quarticRReal omega b y)
  rcases isXiThetaODE_of_quadrature hdiff hpos hd0 (fun x ↦ by rw [hfac (xi x)]; exact hq x)
    (fun x ↦ by rw [← hP_eq (xi x)]; exact hd2 x) with ⟨hode, hlevel, _, _⟩
  exact ⟨hL_pos, hpos, ne_of_eval_zero_half h0
    (by dsimp only [xi]; rw [show L / 2 = 2 * legendreK (ellipticKCn u1 u2 gamma eta) /
          ellipticMu u1 u2 gamma eta by dsimp only [L]; ring, h2K]) hu21,
    hper, hode, hlevel⟩

/-- Existence of a nonconstant periodic standing wave in `\mathrm{RegionI}`: for every `(b, \omega)`
with `b < 0`, there exist `L > 0`, an `L`-periodic nonconstant profile `\xi > 0`, and a strictly
increasing phase `\theta` solving `IsXiThetaODE`, `IsStandingWaveODE`, and `IsMTMSolution` on level
`b`. -/
theorem exists_periodicStandingWave_regionI {b omega : ℝ} (hI : RegionI b omega) :
    ∃ (L : ℝ) (xi theta : ℝ → ℝ),
      0 < L ∧ (∀ x : ℝ, 0 < xi x) ∧ xi 0 ≠ xi (L / 2) ∧ Function.Periodic xi L ∧
      IsXiThetaODE omega xi theta ∧ (∀ x : ℝ, levelFunction omega (theta x) (xi x) = b) ∧
      (∀ x : ℝ, 0 < deriv theta x) ∧ StrictMono theta ∧
      IsStandingWaveODE omega (polarProfileU (fun x ↦ Real.sqrt (xi x)) theta)
        (polarProfileV (fun x ↦ Real.sqrt (xi x)) theta) ∧
      IsMTMSolution (standingWaveField omega (polarProfileU (fun x ↦ Real.sqrt (xi x)) theta))
        (standingWaveField omega (polarProfileV (fun x ↦ Real.sqrt (xi x)) theta)) := by
  rcases (prop_roots_regionI hI).1 with ⟨lam1, lam2, hre1, him1, hnorm1, hconj, hv1, hv2⟩
  have hr_ne : lam1.re ^ 2 + lam1.im ^ 2 ≠ 1 := by
    have : lam1.re ^ 2 + lam1.im ^ 2 = ‖lam1‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    nlinarith [norm_nonneg lam1]
  have hlam1_eq : (lam1.re : ℂ) + I * (lam1.im : ℂ) = lam1 := by
    rw [mul_comm I]; exact Complex.re_add_im lam1
  have hlam2_eq : (lam1.re : ℂ) - I * (lam1.im : ℂ) = lam2 := by
    rw [hconj]; apply Complex.ext <;> simp
  rcases sec61_parameterization hre1.ne' him1.ne' hr_ne with
    ⟨_, hv1', hv2', _, _, _, _, hu43, hu30, hu2_pos, hu21, hfac'⟩
  rw [hlam1_eq, hlam2_eq] at hv1' hv2'
  rcases omega_b_eq_of_vieta hv1 hv1' hv2 hv2' with ⟨hw_eq, hb_eq⟩; rw [← hw_eq, ← hb_eq] at hfac'
  rcases lift_periodicXiSn_solution hu43.le (lt_trans hu30 hu2_pos) hu21 hu2_pos hfac' with
    ⟨hL, hrange, hne, hper, hode, hlevel, _⟩
  have hpos : ∀ x : ℝ, 0 < periodicXiSn _ _ _ _ x := fun x ↦ lt_of_lt_of_le hu2_pos (hrange x).1
  have hdth_pos : ∀ x : ℝ, 0 < deriv (quadratureTheta omega b _) x := fun x ↦
    (deriv_theta_eq_xi_sub_div hode (hlevel x) (hpos x).ne').2 ((regionI_def b omega).mp hI)
      (hpos x)
  rcases isPolarODE_and_mtm_of_isXiThetaODE hode hpos hlevel with ⟨_, hsw, hmtm, _⟩
  exact ⟨_, _, _, hL, hpos, hne, hper, hode, hlevel, hdth_pos, strictMono_of_deriv_pos hdth_pos,
    hsw, hmtm⟩

/-- Existence of a nonconstant periodic standing wave in `\mathrm{RegionIIA}`: for every
`(b, \omega)` in `\mathrm{RegionIIA}`, there exist `L > 0` and nonconstant `L`-periodic positive
`\xi` and `L`-periodic `\theta` solving `IsXiThetaODE`, `IsStandingWaveODE`, and `IsMTMSolution`
with `L`-periodic complex profiles `(U, V)`. -/
theorem exists_periodicStandingWave_regionIIA {b omega : ℝ} (hIIA : RegionIIA b omega) :
    ∃ (L : ℝ) (xi theta : ℝ → ℝ),
      0 < L ∧ (∀ x : ℝ, 0 < xi x) ∧ xi 0 ≠ xi (L / 2) ∧ Function.Periodic xi L ∧
      Function.Periodic theta L ∧ IsXiThetaODE omega xi theta ∧
      (∀ x : ℝ, levelFunction omega (theta x) (xi x) = b) ∧
      Function.Periodic (polarProfileU (fun x ↦ Real.sqrt (xi x)) theta) L ∧
      Function.Periodic (polarProfileV (fun x ↦ Real.sqrt (xi x)) theta) L ∧
      IsStandingWaveODE omega (polarProfileU (fun x ↦ Real.sqrt (xi x)) theta)
        (polarProfileV (fun x ↦ Real.sqrt (xi x)) theta) ∧
      IsMTMSolution (standingWaveField omega (polarProfileU (fun x ↦ Real.sqrt (xi x)) theta))
        (standingWaveField omega (polarProfileV (fun x ↦ Real.sqrt (xi x)) theta)) := by
  rcases prop_roots_regionIIA hIIA with
    ⟨_, _, _, hnorm1, hnorm2, hre1, him1, hre2, him2, hne12, hv1, hv2, _⟩
  rcases unit_circle_re_im hnorm1 with ⟨hu1_norm, hlam1_eq⟩
  rcases unit_circle_re_im hnorm2 with ⟨hu2_norm, hlam2_eq⟩
  have hre_ne := fun hre_eq ↦ hne12 (Complex.ext hre_eq (by nlinarith))
  rcases sec62_parameterization hre1 him1 hre2 him2 hu1_norm hu2_norm hre_ne with
    ⟨_, _, hv1', hv2', _, _, _, _, hu43, hu30, hu2_pos, hu21, hfac'⟩
  rw [hlam1_eq, hlam2_eq] at hv1' hv2'
  rcases omega_b_eq_of_vieta hv1 hv1' hv2 hv2' with ⟨hw_eq, hb_eq⟩; rw [← hw_eq, ← hb_eq] at hfac'
  rcases lift_periodicXiSn_solution hu43.le (lt_trans hu30 hu2_pos) hu21 hu2_pos hfac' with
    ⟨hL, hrange, hne, hper, hode, hlevel, _⟩
  have hpos : ∀ x : ℝ, 0 < periodicXiSn _ _ _ _ x := fun x ↦ lt_of_lt_of_le hu2_pos (hrange x).1
  rcases periodic_theta_of_regionII ((regionII_iff b omega).mpr (Or.inl hIIA))
    hode hpos hlevel hper with ⟨hper_th, hperU, hperV⟩
  rcases isPolarODE_and_mtm_of_isXiThetaODE hode hpos hlevel with ⟨_, hsw, hmtm, _⟩
  exact ⟨_, _, _, hL, hpos, hne, hper, hper_th, hode, hlevel, hperU, hperV, hsw, hmtm⟩

/-- Existence of a nonconstant periodic standing wave in `\mathrm{RegionIIB}` via the Jacobi
`\mathrm{cn}` quadrature profile, with `L`-periodic `\xi`, `\theta`, `U`, and `V`. -/
theorem exists_periodicStandingWave_regionIIB {b omega : ℝ} (hIIB : RegionIIB b omega) :
    ∃ (L : ℝ) (xi theta : ℝ → ℝ),
      0 < L ∧ (∀ x : ℝ, 0 < xi x) ∧ xi 0 ≠ xi (L / 2) ∧ Function.Periodic xi L ∧
      Function.Periodic theta L ∧ IsXiThetaODE omega xi theta ∧
      (∀ x : ℝ, levelFunction omega (theta x) (xi x) = b) ∧
      Function.Periodic (polarProfileU (fun x ↦ Real.sqrt (xi x)) theta) L ∧
      Function.Periodic (polarProfileV (fun x ↦ Real.sqrt (xi x)) theta) L ∧
      IsStandingWaveODE omega (polarProfileU (fun x ↦ Real.sqrt (xi x)) theta)
        (polarProfileV (fun x ↦ Real.sqrt (xi x)) theta) ∧
      IsMTMSolution (standingWaveField omega (polarProfileU (fun x ↦ Real.sqrt (xi x)) theta))
        (standingWaveField omega (polarProfileV (fun x ↦ Real.sqrt (xi x)) theta)) := by
  rcases prop_roots_regionIIB hIIB with ⟨_, _, hnorm1, hre1, him1, hb2, _, _, _, hv1, hv2, _⟩
  rcases unit_circle_re_im hnorm1 with ⟨hu1_norm, hlam1_eq⟩
  rcases sec63_parameterization hre1 him1 hu1_norm hb2 with
    ⟨_, hv1', hv2', _, _, _, _, hu2_pos, hu21, heta_pos, hfac'⟩
  rw [hlam1_eq] at hv1' hv2'
  rcases omega_b_eq_of_vieta hv1 hv1' hv2 hv2' with ⟨hw_eq, hb_eq⟩; rw [← hw_eq, ← hb_eq] at hfac'
  rcases lift_periodicXiCn_solution hu21 heta_pos.ne' hu2_pos hfac' with
    ⟨hL, hpos, hne, hper, hode, hlevel⟩
  rcases periodic_theta_of_regionII ((regionII_iff b omega).mpr (Or.inr (Or.inl hIIB)))
    hode hpos hlevel hper with ⟨hper_th, hperU, hperV⟩
  rcases isPolarODE_and_mtm_of_isXiThetaODE hode hpos hlevel with ⟨_, hsw, hmtm, _⟩
  exact ⟨_, _, _, hL, hpos, hne, hper, hper_th, hode, hlevel, hperU, hperV, hsw, hmtm⟩

/-- In `\mathrm{RegionIII}`, any solution `(\xi, \theta)` of `IsXiThetaODE` on level `b` with
`0 < \xi(x) < \sqrt{b}` has strictly negative phase derivative `\theta'(x) < 0` everywhere, so
`\theta` is strictly decreasing (`StrictAnti`) and not monotonically increasing. -/
theorem regionIII_lower_theta_strictAnti_counterexample {b omega : ℝ}
    (hIII : RegionIII b omega) {xi theta : ℝ → ℝ} (hode : IsXiThetaODE omega xi theta)
    (hlevel : ∀ x : ℝ, levelFunction omega (theta x) (xi x) = b)
    (hxi : ∀ x : ℝ, 0 < xi x ∧ xi x < Real.sqrt b) :
    (∀ x : ℝ, deriv theta x < 0) ∧ StrictAnti theta ∧ ¬ Monotone theta := by
  have hb : 0 < b := ((regionIII_def b omega).mp hIII).1
  have hd_neg : ∀ x : ℝ, deriv theta x < 0 := fun x ↦ by
    rcases hxi x with ⟨hx_pos, hx_lt⟩
    have hsq_lt := mul_self_lt_mul_self hx_pos.le hx_lt
    rw [← sq, Real.mul_self_sqrt hb.le] at hsq_lt
    rw [(deriv_theta_eq_xi_sub_div hode (hlevel x) hx_pos.ne').1, sub_div' hx_pos.ne', ← sq]
    exact div_neg_of_neg_of_pos (by linarith) hx_pos
  have hanti : StrictAnti theta := strictAnti_of_deriv_neg hd_neg
  exact ⟨hd_neg, hanti, fun hmono ↦ absurd (hmono (zero_le_one : (0 : ℝ) ≤ 1))
    (not_le_of_gt (hanti zero_lt_one))⟩

/-- Existence of two disjoint-range nonconstant periodic standing-wave families sharing the same
spatial period `L > 0` in `\mathrm{RegionIII}`: an upper family with `\sqrt{b} < \xi_{\mathrm{up}}`
and `StrictMono \theta_{\mathrm{up}}`, and a lower family with `0 < \xi_{\mathrm{lo}} < \sqrt{b}`
and `StrictAnti \theta_{\mathrm{lo}}`. -/
theorem exists_two_periodicStandingWaves_regionIII {b omega : ℝ} (hIII : RegionIII b omega) :
    ∃ (L : ℝ) (xiUp thetaUp xiLo thetaLo : ℝ → ℝ),
      0 < L ∧ (∀ x : ℝ, Real.sqrt b < xiUp x) ∧ (∀ x : ℝ, 0 < xiLo x ∧ xiLo x < Real.sqrt b) ∧
      xiUp 0 ≠ xiUp (L / 2) ∧ xiLo 0 ≠ xiLo (L / 2) ∧
      Function.Periodic xiUp L ∧ Function.Periodic xiLo L ∧
      IsXiThetaODE omega xiUp thetaUp ∧ IsXiThetaODE omega xiLo thetaLo ∧
      (∀ x : ℝ, levelFunction omega (thetaUp x) (xiUp x) = b ∧
        levelFunction omega (thetaLo x) (xiLo x) = b) ∧
      StrictMono thetaUp ∧ StrictAnti thetaLo ∧
      IsMTMSolution
        (standingWaveField omega (polarProfileU (fun x ↦ Real.sqrt (xiUp x)) thetaUp))
        (standingWaveField omega (polarProfileV (fun x ↦ Real.sqrt (xiUp x)) thetaUp)) ∧
      IsMTMSolution
        (standingWaveField omega (polarProfileU (fun x ↦ Real.sqrt (xiLo x)) thetaLo))
        (standingWaveField omega (polarProfileV (fun x ↦ Real.sqrt (xiLo x)) thetaLo)) := by
  rcases prop_roots_regionIII hIII with ⟨hb1, hb12, _, _, _, _, _, _, hv1, hv2, _⟩
  rcases sec64_parameterization hb1 hb12 with
    ⟨_, hv1', hv2', _, _, _, _, hu4_pos, hu43, hu3_sb, hsb_u2, hu21, hfac'⟩
  rcases omega_b_eq_of_vieta hv1 hv1' hv2 hv2' with ⟨hw_eq, hb_eq⟩
  rw [← hw_eq, ← hb_eq] at hfac'; rw [← hb_eq] at hu3_sb hsb_u2
  have hb : 0 < b := ((regionIII_def b omega).mp hIII).1
  have hu32 := lt_trans hu3_sb hsb_u2; have hu2_pos := lt_trans (Real.sqrt_pos.mpr hb) hsb_u2
  rcases lift_periodicXiSn_solution hu43.le hu32 hu21 hu2_pos hfac' with
    ⟨hL, hrangeUp, hneUp, hperUp, hodeUp, hlevelUp, hdthUp⟩
  rcases periodicXiSnLower_range_and_periodic hu43 hu32 hu21 with ⟨hrangeLo, h0Lo, hKLo, hperLo⟩
  rcases periodicXiSnLower_quadrature hu43 hu32 hu21 with ⟨hd0Lo, hdiffLo, hqLo, hd2Lo⟩
  have hLo_bounds : ∀ x : ℝ, 0 < periodicXiSnLower _ _ _ _ x ∧
      periodicXiSnLower _ _ _ _ x < Real.sqrt b :=
    fun x ↦ ⟨lt_of_lt_of_le hu4_pos (hrangeLo x).1, lt_of_le_of_lt (hrangeLo x).2 hu3_sb⟩
  rcases isXiThetaODE_of_quadrature hdiffLo (fun x ↦ (hLo_bounds x).1) hd0Lo
    (fun x ↦ by rw [hfac' _]; exact hqLo x)
    (fun x ↦ by rw [← prod4_deriv_eq_quartic hfac' _]; exact hd2Lo x) with
    ⟨hodeLo, hlevelLo, _, _⟩
  have hUp_gt : ∀ x : ℝ, Real.sqrt b < periodicXiSn _ _ _ _ x :=
    fun x ↦ lt_of_lt_of_le hsb_u2 (hrangeUp x).1
  have hUp_pos : ∀ x : ℝ, 0 < periodicXiSn _ _ _ _ x :=
    fun x ↦ lt_trans (Real.sqrt_pos.mpr hb) (hUp_gt x)
  have hdUp_pos : ∀ x : ℝ, 0 < deriv (quadratureTheta omega b _) x := fun x ↦ by
    have hxp := hUp_pos x; have hsq_gt := mul_self_lt_mul_self (Real.sqrt_nonneg b) (hUp_gt x)
    rw [Real.mul_self_sqrt hb.le, ← sq] at hsq_gt
    rw [hdthUp x, sub_div' hxp.ne', ← sq]; exact div_pos (by linarith) hxp
  have hantiLo := (regionIII_lower_theta_strictAnti_counterexample hIII hodeLo hlevelLo
    hLo_bounds).2.1
  rcases isPolarODE_and_mtm_of_isXiThetaODE hodeUp hUp_pos hlevelUp with ⟨_, _, hmtmUp, _⟩
  rcases isPolarODE_and_mtm_of_isXiThetaODE hodeLo (fun x ↦ (hLo_bounds x).1) hlevelLo with
    ⟨_, _, hmtmLo, _⟩
  exact ⟨_, _, _, _, _, hL, hUp_gt, hLo_bounds, hneUp,
    ne_of_eval_zero_half h0Lo (by convert hKLo using 2; ring) hu43,
    hperUp, hperLo, hodeUp, hodeLo, fun x ↦ ⟨hlevelUp x, hlevelLo x⟩,
    strictMono_of_deriv_pos hdUp_pos, hantiLo, hmtmUp, hmtmLo⟩

/-- Complete `\omega`-sliced periodic-orbit classification on `\xi > 0`: three families for
`\omega < -1` (`b < (1 + \omega)^2`, `0 < b < (1 + \omega)^2`, and `(1 + \omega)^2 < b <
(1 - \omega)^2`), two families for `-1 < \omega < 1` (`b < 0` and `0 < b < (1 - \omega)^2`), and
one family (`b < 0`, none for `b > 0`) for `\omega > 1`. -/
theorem exists_periodicOrbits_by_omega (omega b : ℝ) :
    (omega < -1 →
      (b < (1 + omega) ^ 2 → ∃ (L : ℝ) (xi theta : ℝ → ℝ), 0 < L ∧
        (∀ x : ℝ, Real.sqrt (max 0 b) < xi x) ∧ xi 0 ≠ xi (L / 2) ∧ Function.Periodic xi L ∧
        IsXiThetaODE omega xi theta ∧ ∀ x : ℝ, levelFunction omega (theta x) (xi x) = b) ∧
      (0 < b → b < (1 + omega) ^ 2 → ∃ (L : ℝ) (xi theta : ℝ → ℝ), 0 < L ∧
        (∀ x : ℝ, 0 < xi x ∧ xi x < Real.sqrt b) ∧ xi 0 ≠ xi (L / 2) ∧ Function.Periodic xi L ∧
        IsXiThetaODE omega xi theta ∧ ∀ x : ℝ, levelFunction omega (theta x) (xi x) = b) ∧
      ((1 + omega) ^ 2 < b → b < (1 - omega) ^ 2 → ∃ (L : ℝ) (xi theta : ℝ → ℝ), 0 < L ∧
        (∀ x : ℝ, 0 < xi x) ∧ xi 0 ≠ xi (L / 2) ∧ Function.Periodic xi L ∧
        Function.Periodic theta L ∧ IsXiThetaODE omega xi theta ∧
        ∀ x : ℝ, levelFunction omega (theta x) (xi x) = b)) ∧
    (-1 < omega ∧ omega < 1 →
      (b < 0 → ∃ (L : ℝ) (xi theta : ℝ → ℝ), 0 < L ∧ (∀ x : ℝ, 0 < xi x) ∧
        xi 0 ≠ xi (L / 2) ∧ Function.Periodic xi L ∧ IsXiThetaODE omega xi theta ∧
        ∀ x : ℝ, levelFunction omega (theta x) (xi x) = b) ∧
      (0 < b → b < (1 - omega) ^ 2 → ∃ (L : ℝ) (xi theta : ℝ → ℝ), 0 < L ∧
        (∀ x : ℝ, 0 < xi x) ∧ xi 0 ≠ xi (L / 2) ∧ Function.Periodic xi L ∧
        Function.Periodic theta L ∧ IsXiThetaODE omega xi theta ∧
        ∀ x : ℝ, levelFunction omega (theta x) (xi x) = b)) ∧
    (1 < omega →
      (b < 0 → ∃ (L : ℝ) (xi theta : ℝ → ℝ), 0 < L ∧ (∀ x : ℝ, 0 < xi x) ∧
        xi 0 ≠ xi (L / 2) ∧ Function.Periodic xi L ∧ IsXiThetaODE omega xi theta ∧
        ∀ x : ℝ, levelFunction omega (theta x) (xi x) = b) ∧
      (0 < b → ∀ theta xi : ℝ, 0 ≤ xi → levelFunction omega theta xi ≠ b)) := by
  refine ⟨fun hwm1 ↦ ⟨fun hbp ↦ ?_, fun hb0 hbp ↦ ?_, fun hbp hbm ↦ ?_⟩,
    fun hw ↦ ⟨fun hb0 ↦ ?_, fun hb0 hbm ↦ ?_⟩,
    fun hw1 ↦ ⟨fun hb0 ↦ ?_, fun hb0 theta xi hxi ↦
      no_levelCurve_in_regionIV ⟨hb0, Or.inl hw1⟩ theta xi hxi⟩⟩
  · rcases lt_trichotomy b 0 with hb0 | rfl | hb0
    · rcases exists_periodicStandingWave_regionI hb0 with
        ⟨L, xi, th, hL, hpos, hne, hper, hode, hlvl, _⟩
      exact ⟨L, xi, th, hL, fun x ↦ by rw [max_eq_left hb0.le, Real.sqrt_zero]; exact hpos x,
        hne, hper, hode, hlvl⟩
    · have hu2_pos : 0 < -2 * omega - 2 := by linarith
      have hfac0 : ∀ y : ℝ, quarticRReal omega 0 y =
          (y - (-2 * omega + 2)) * (y - (-2 * omega - 2)) * (y - 0) * (y - 0) := fun y ↦ by
        rw [quarticRReal_def]; ring
      rcases lift_periodicXiSn_solution le_rfl hu2_pos (by linarith) hu2_pos hfac0 with
        ⟨hL, hrange, hne, hper, hode, hlvl, _⟩
      exact ⟨_, _, _, hL, fun x ↦ by
        simp only [max_self, Real.sqrt_zero]; exact lt_of_lt_of_le hu2_pos (hrange x).1,
        hne, hper, hode, hlvl⟩
    · rcases exists_two_periodicStandingWaves_regionIII ⟨hb0, hbp, hwm1⟩ with
        ⟨L, xiU, thU, _, _, hL, hgt, _, hneU, _, hperU, _, hodeU, _, hlvl, _⟩
      exact ⟨L, xiU, thU, hL, fun x ↦ by rw [max_eq_right hb0.le]; exact hgt x,
        hneU, hperU, hodeU, fun x ↦ (hlvl x).1⟩
  · rcases exists_two_periodicStandingWaves_regionIII ⟨hb0, hbp, hwm1⟩ with
      ⟨L, _, _, xiL, thL, hL, _, hlo, _, hneL, _, hperL, _, hodeL, hlvl, _⟩
    exact ⟨L, xiL, thL, hL, hlo, hneL, hperL, hodeL, fun x ↦ (hlvl x).2⟩
  · rcases exists_periodicStandingWave_regionIIB ⟨hbp, hbm, by linarith⟩ with
      ⟨L, xi, th, hL, hpos, hne, hper, hper_th, hode, hlvl, _⟩
    exact ⟨L, xi, th, hL, hpos, hne, hper, hper_th, hode, hlvl⟩
  · rcases exists_periodicStandingWave_regionI hb0 with
      ⟨L, xi, th, hL, hpos, hne, hper, hode, hlvl, _⟩
    exact ⟨L, xi, th, hL, hpos, hne, hper, hode, hlvl⟩
  · rcases (regionII_iff b omega).mp (Or.inl ⟨hb0, hw.1, hw.2, hbm⟩) with
      hIIA | hIIB | ⟨rfl, _, hw0⟩
    · rcases exists_periodicStandingWave_regionIIA hIIA with
        ⟨L, xi, th, hL, hpos, hne, hper, hper_th, hode, hlvl, _⟩
      exact ⟨L, xi, th, hL, hpos, hne, hper, hper_th, hode, hlvl⟩
    · rcases exists_periodicStandingWave_regionIIB hIIB with
        ⟨L, xi, th, hL, hpos, hne, hper, hper_th, hode, hlvl, _⟩
      exact ⟨L, xi, th, hL, hpos, hne, hper, hper_th, hode, hlvl⟩
    · set s := Real.sqrt (-omega)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
      have hs_sq : omega = -s ^ 2 := by linarith [Real.sq_sqrt (by linarith : 0 ≤ -omega)]
      have hs_lt : s < 1 := Real.sqrt_one ▸ Real.sqrt_lt_sqrt (by linarith) (by linarith)
      have hu2_pos : 0 < (1 - s) ^ 2 := sq_pos_of_pos (by linarith)
      have hfac_sep : ∀ y : ℝ, quarticRReal omega ((1 + omega) ^ 2) y =
          (y - (1 + s) ^ 2) * (y - (1 - s) ^ 2) * (y - -(1 + omega)) * (y - -(1 + omega)) :=
        fun y ↦ by rw [quarticRReal_def, hs_sq]; ring
      rcases lift_periodicXiSn_solution le_rfl (by nlinarith) (by nlinarith) hu2_pos hfac_sep with
        ⟨hL, hrange, hne, hper, hode, hlvl, _⟩
      have hpos : ∀ x : ℝ, 0 < periodicXiSn _ _ _ _ x :=
        fun x ↦ lt_of_lt_of_le hu2_pos (hrange x).1
      rcases periodic_theta_of_regionII (Or.inl ⟨hb0, hw.1, hw.2, hbm⟩) hode hpos hlvl hper with
        ⟨hper_th, _⟩
      exact ⟨_, _, _, hL, hpos, hne, hper, hper_th, hode, hlvl⟩
  · rcases exists_periodicStandingWave_regionI hb0 with
      ⟨L, xi, th, hL, hpos, hne, hper, hode, hlvl, _⟩
    exact ⟨L, xi, th, hL, hpos, hne, hper, hode, hlvl⟩

end Papers.arxiv_2409_02755
end
