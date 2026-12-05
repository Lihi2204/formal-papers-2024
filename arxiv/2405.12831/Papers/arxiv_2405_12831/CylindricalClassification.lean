module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhittin Evren Aydin, Rafael López, Adela
   Mihai, "Constant sectional curvature surfaces with a semi-symmetric non-metric connection",
   arXiv:2405.12831, https://arxiv.org/abs/2405.12831, DOI:
   https://doi.org/10.1016/j.jmaa.2024.128795. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2405_12831.CylindricalCurvature

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import TauCeti.Analysis.SpecialFunctions.Artanh
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Classification of Constant-Curvature Cylindrical Surfaces

Explicit parametrizations, source discrepancy counterexamples, and complete local classifications of
non-planar cylindrical surfaces in `EuclideanSpace ℝ (Fin 3)` with rulings orthogonal to
`euclid3UnitZ` having constant sectional curvature `K` with respect to the canonical semi-symmetric
non-metric connection determined by `euclid3UnitZ`, formalized under standard Lean axioms.

## Main declarations

* Forward constant-curvature cylindrical profiles: `cylPosCoshZ`, `cylPosCoshX`,
  `cylPosCoshDomain`, `cylPosSinhZ`, `cylPosSinhX`, `cylPosSinhDomain`, `cylZeroZ`, `cylZeroX`,
  `cylZeroDomain`, `cylNegZ`, `cylNegX`, `cylNegDomain`, together with smoothness, unit-speed,
  non-planarity, and constant-curvature theorems.
* Discrepancy counterexamples: `cylPosSinh_one_eighth_counterexample`, `cylZeroPaperMinusX`,
  `surfaceCanonicalSnmSecCurvature_cylZeroPaperMinus_two`, `cylNegHalfDomain`, `cylNegPaperX`,
  `surfaceCanonicalSnmSecCurvature_cylNegPaper_pi_div_six`.

## Source correspondence

- `arXiv:2405.12831v1` (`Manuscript-Aydin,Lopez,Mihai.tex`):
  - Sec. 3, Corollary 3.3 (`\label{c-cyl}`, Fig. 2 `\label{fig2}`, lines 321–354):
    `cylPosCoshX`, `cylPosCoshZ`, `cylPosCoshDomain`, `cylPosSinhX`, `cylPosSinhZ`,
    `cylPosSinhDomain`, `cylZeroX`, `cylZeroZ`, `cylZeroDomain`, `cylNegX`, `cylNegZ`,
    `cylNegDomain`, `cylPosSinh_one_eighth_counterexample`,
    `surfaceCanonicalSnmSecCurvature_cylZeroPaperMinus_two`,
    `surfaceCanonicalSnmSecCurvature_cylNegPaper_pi_div_six`.

## Formalization Notes

- **Corollary 3.3(1) (`arXiv:2405.12831v1`, line 326)**: For `0 < K < 1 / 2`, the Riccati equation
  `z'' = z'² - 2 K` admits a second smooth unit-speed non-planar branch
  `cylPosSinhZ K s = -log(sinh(√(2K) s))` with `|z'(s)| > √(2K)`, disjoint up to translations from
  the `cosh`-branch where `|z'(s)| < √(2K)` (`cylPosSinh_one_eighth_counterexample`).
- **Corollary 3.3(2) (`arXiv:2405.12831v1`, line 327)**: The minus-branch must read
  `-(arctan(√(s² - 1)) - √(s² - 1))`; the unparenthesized `-arctan(√(s² - 1)) - √(s² - 1)` fails
  unit speed (`7 / 3 ≠ 1` at `s = 2`) and has curvature `2 / 49 ≠ 0`
  (`surfaceCanonicalSnmSecCurvature_cylZeroPaperMinus_two`).
- **Corollary 3.3(3) (`arXiv:2405.12831v1`, line 328)**: For `K < 0`, the radicand must be
  `1 + 2 K tan²(√(-2K) t)` (`= 1 - |2K| tan²(...)`); the written `1 - 2 K tan²(√(-2K) t)` at
  `K = -1 / 2`, `s = π / 6` has speed squared `5 / 3 ≠ 1` and curvature `-7 / 50 ≠ -1 / 2`
  (`surfaceCanonicalSnmSecCurvature_cylNegPaper_pi_div_six`).
-/

public section

namespace Papers.arxiv_2405_12831

open Bundle CovariantDerivative Function Manifold MeasureTheory Module ParametricSurface Set
  TauCeti.Manifold TopologicalSpace WithLp
open scoped ContDiff InnerProductSpace Manifold Matrix TauCeti Topology

noncomputable section

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ### Smoothness of antiderivatives and Riccati ODE uniqueness helpers -/

private theorem diffAt_of_contDiffOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set ℝ} (hs : IsOpen s) {f : ℝ → F} (hf : ContDiffOn ℝ ∞ f s) {t : ℝ} (ht : t ∈ s) :
    DifferentiableAt ℝ f t := (hf.contDiffAt (hs.mem_nhds ht)).differentiableAt (by simp)

private theorem diffAt_deriv_of_contDiffOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set ℝ} (hs : IsOpen s) {f : ℝ → F} (hf : ContDiffOn ℝ ∞ f s) {t : ℝ} (ht : t ∈ s) :
    DifferentiableAt ℝ (deriv f) t :=
  ((hf.contDiffAt (hs.mem_nhds ht)).derivWithin (m := ∞) (by simp)).differentiableAt (by simp)

private theorem uIcc_subset_Ioo_of_mem {a b x y : ℝ} (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) :
    uIcc x y ⊆ Ioo a b :=
  (ordConnected_Ioo (a := a) (b := b)).uIcc_subset hx hy

private theorem contDiffOn_of_hasDerivAt {s : Set ℝ} (hs : IsOpen s) {f f' : ℝ → ℝ}
    (hf' : ContDiffOn ℝ ∞ f' s) (hd : ∀ t ∈ s, HasDerivAt f (f' t) t) :
    ContDiffOn ℝ ∞ f s := by
  intro t ht
  refine (contDiffAt_infty.mpr fun n ↦ ?_).contDiffWithinAt
  have hclm : ContDiffAt ℝ n (fun u ↦ (1 : ℝ →L[ℝ] ℝ).smulRight (f' u)) t := by
    have h1 : (fun u ↦ (1 : ℝ →L[ℝ] ℝ).smulRight (f' u)) = fun u ↦ f' u • (1 : ℝ →L[ℝ] ℝ) := by
      funext u; ext; simp [mul_comm]
    rw [h1]; exact ((hf'.contDiffAt (hs.mem_nhds ht)).of_le (by simp)).smul contDiffAt_const
  have hsucc : ContDiffAt ℝ (n + 1 : ℕ) f t :=
    contDiffAt_succ_iff_hasFDerivAt.mpr
      ⟨fun u ↦ (1 : ℝ →L[ℝ] ℝ).smulRight (f' u),
        ⟨s, hs.mem_nhds ht, fun u hu ↦ (hd u hu).hasFDerivAt⟩, hclm⟩
  exact hsucc.of_le (by simp)

private theorem hasDerivAt_integral_of_contDiffOn {s : Set ℝ} (hs : IsOpen s) {s₀ : ℝ}
    (hsub : ∀ t ∈ s, uIcc s₀ t ⊆ s) {g : ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g s) {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (fun u ↦ ∫ v in s₀..u, g v) (g t) t := by
  have hcont : ContinuousOn g s := hg.continuousOn
  have hint : IntervalIntegrable g volume s₀ t := (hcont.mono (hsub t ht)).intervalIntegrable
  have hca : ContinuousAt g t := (hg.contDiffAt (hs.mem_nhds ht)).continuousAt
  have hmeas : StronglyMeasurableAtFilter g (𝓝 t) volume :=
    hcont.stronglyMeasurableAtFilter hs t ht
  exact (intervalIntegral.integral_hasStrictDerivAt_right hint hmeas hca).hasDerivAt

private theorem contDiffOn_integral_of_contDiffOn {s : Set ℝ} (hs : IsOpen s) {s₀ : ℝ}
    (hsub : ∀ t ∈ s, uIcc s₀ t ⊆ s) {g : ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g s) :
    ContDiffOn ℝ ∞ (fun u ↦ ∫ v in s₀..u, g v) s :=
  contDiffOn_of_hasDerivAt hs hg fun _ ht ↦ hasDerivAt_integral_of_contDiffOn hs hsub hg ht

/-! ### Forward model 1: Positive curvature `K > 0` (`cosh`-branch) -/

/-- Height coordinate `z(s) = -log(cosh(√(2K) s))` of the `cosh`-branch for `K > 0`. -/
def cylPosCoshZ (K s : ℝ) : ℝ := -Real.log (Real.cosh (Real.sqrt (2 * K) * s))
/-- Unfolding identity for `cylPosCoshZ`. -/
theorem cylPosCoshZ_def (K : ℝ) :
    cylPosCoshZ K = fun s ↦ -Real.log (Real.cosh (Real.sqrt (2 * K) * s)) := by rfl
/-- Pointwise evaluation of `cylPosCoshZ`. -/
@[simp, grind =] theorem cylPosCoshZ_apply (K s : ℝ) :
    cylPosCoshZ K s = -Real.log (Real.cosh (Real.sqrt (2 * K) * s)) := by rfl

/-- Horizontal coordinate `x(s) = ∫₀ˢ √(1 - 2 K tanh²(√(2K) t)) dt` of the `cosh`-branch. -/
def cylPosCoshX (K s : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..s, Real.sqrt (1 - 2 * K * Real.tanh (Real.sqrt (2 * K) * t) ^ 2)
/-- Unfolding identity for `cylPosCoshX`. -/
theorem cylPosCoshX_def (K : ℝ) : cylPosCoshX K =
    fun s ↦ ∫ t in (0 : ℝ)..s, Real.sqrt (1 - 2 * K * Real.tanh (Real.sqrt (2 * K) * t) ^ 2) := by
  rfl
/-- Pointwise evaluation of `cylPosCoshX`. -/
@[simp, grind =] theorem cylPosCoshX_apply (K s : ℝ) : cylPosCoshX K s =
    ∫ t in (0 : ℝ)..s, Real.sqrt (1 - 2 * K * Real.tanh (Real.sqrt (2 * K) * t) ^ 2) := by rfl

/-- Natural open parameter domain `{s : ℝ | 2 K tanh²(√(2K) s) < 1}` of the `cosh`-branch. -/
def cylPosCoshDomain (K : ℝ) : Opens ℝ :=
  ⟨{s : ℝ | 2 * K * Real.tanh (Real.sqrt (2 * K) * s) ^ 2 < 1},
    isOpen_lt (continuous_const.mul ((Real.continuous_tanh.comp
      (continuous_const.mul continuous_id)).pow 2)) continuous_const⟩
/-- Underlying set of `cylPosCoshDomain K`. -/
theorem cylPosCoshDomain_coe (K : ℝ) :
    (cylPosCoshDomain K : Set ℝ) =
      {s : ℝ | 2 * K * Real.tanh (Real.sqrt (2 * K) * s) ^ 2 < 1} := by rfl
/-- Membership predicate for `cylPosCoshDomain K`. -/
@[simp, grind =] theorem mem_cylPosCoshDomain_iff {K s : ℝ} :
    s ∈ cylPosCoshDomain K ↔ 2 * K * Real.tanh (Real.sqrt (2 * K) * s) ^ 2 < 1 := by rfl
/-- Zero always belongs to `cylPosCoshDomain K` (including `K = 1`). -/
theorem zero_mem_cylPosCoshDomain (K : ℝ) : (0 : ℝ) ∈ cylPosCoshDomain K := by simp
/-- Nonemptiness of `cylPosCoshDomain K` for every `K : ℝ`. -/
theorem cylPosCoshDomain_nonempty (K : ℝ) : (cylPosCoshDomain K : Set ℝ).Nonempty :=
  ⟨0, zero_mem_cylPosCoshDomain K⟩
/-- When `K ≤ 1 / 2`, `cylPosCoshDomain K` is all of `ℝ` (`⊤ : Opens ℝ`). -/
theorem cylPosCoshDomain_eq_top_of_le_half {K : ℝ} (hK : K ≤ 1 / 2) :
    cylPosCoshDomain K = ⊤ := by
  ext s
  change 2 * K * Real.tanh (Real.sqrt (2 * K) * s) ^ 2 < 1 ↔ True
  simp only [iff_true]
  have htanh : Real.tanh (Real.sqrt (2 * K) * s) ^ 2 < 1 := by
    have h1 := Real.one_sub_tanh_sq (Real.sqrt (2 * K) * s)
    have hpos : 0 < 1 / Real.cosh (Real.sqrt (2 * K) * s) ^ 2 := by positivity
    linarith
  nlinarith [sq_nonneg (Real.tanh (Real.sqrt (2 * K) * s))]

private theorem uIcc_zero_subset_cylPosCoshDomain {K : ℝ} (hK : 0 < K) :
    ∀ s ∈ (cylPosCoshDomain K : Set ℝ), uIcc 0 s ⊆ cylPosCoshDomain K := by
  intro s hs t ht
  change 2 * K * Real.tanh (Real.sqrt (2 * K) * s) ^ 2 < 1 at hs
  change 2 * K * Real.tanh (Real.sqrt (2 * K) * t) ^ 2 < 1
  let α := Real.sqrt (2 * K)
  have hα : 0 ≤ α := Real.sqrt_nonneg _
  have habs : |t| ≤ |s| := by
    rcases le_total 0 s with hs0 | hs0
    · rw [uIcc_of_le hs0] at ht
      rw [abs_of_nonneg ht.1, abs_of_nonneg hs0]; exact ht.2
    · rw [uIcc_of_ge hs0] at ht
      rw [abs_of_nonpos ht.2, abs_of_nonpos hs0]; linarith [ht.1]
  have hsq_abs : ∀ u : ℝ, Real.tanh u ^ 2 = Real.tanh |u| ^ 2 := fun u ↦ by
    rcases le_total 0 u with hu | hu
    · rw [abs_of_nonneg hu]
    · rw [abs_of_nonpos hu, Real.tanh_neg]; ring
  have hmono : Real.tanh (α * |t|) ≤ Real.tanh (α * |s|) :=
    Real.tanh_strictMono.monotone (mul_le_mul_of_nonneg_left habs hα)
  have hnn : 0 ≤ Real.tanh (α * |t|) := Real.tanh_nonneg (by positivity)
  have hsq : Real.tanh (α * t) ^ 2 ≤ Real.tanh (α * s) ^ 2 := by
    rw [hsq_abs (α * t), hsq_abs (α * s), abs_mul, abs_mul, abs_of_nonneg hα]
    nlinarith
  nlinarith

private theorem contDiffOn_cylPosCoshIntegrand (K : ℝ) :
    ContDiffOn ℝ ∞ (fun t ↦ Real.sqrt (1 - 2 * K * Real.tanh (Real.sqrt (2 * K) * t) ^ 2))
      (cylPosCoshDomain K) := by
  intro t ht
  change 2 * K * Real.tanh (Real.sqrt (2 * K) * t) ^ 2 < 1 at ht
  have hne : 1 - 2 * K * Real.tanh (Real.sqrt (2 * K) * t) ^ 2 ≠ 0 := by linarith
  have hinner : ContDiffAt ℝ ∞
      (fun u ↦ 1 - 2 * K * Real.tanh (Real.sqrt (2 * K) * u) ^ 2) t :=
    contDiffAt_const.sub (contDiffAt_const.mul
      (((Real.contDiff_tanh.comp (contDiff_const.mul contDiff_id)).pow 2).contDiffAt))
  exact ((Real.contDiffAt_sqrt hne).comp t hinner).contDiffWithinAt

/-- Smoothness of `cylPosCoshZ K` on `ℝ`. -/
theorem contDiff_cylPosCoshZ (K : ℝ) : ContDiff ℝ ∞ (cylPosCoshZ K) := by
  rw [contDiff_iff_contDiffAt]; intro s
  have hcosh : ContDiffAt ℝ ∞ (fun t ↦ Real.cosh (Real.sqrt (2 * K) * t)) s :=
    (Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)).contDiffAt
  have hlog : ContDiffAt ℝ ∞ (fun t ↦ Real.log (Real.cosh (Real.sqrt (2 * K) * t))) s :=
    ContDiffAt.comp (g := Real.log) s (Real.contDiffAt_log.mpr (Real.cosh_pos _).ne') hcosh
  exact hlog.neg

/-- Smoothness of `cylPosCoshZ K` on `cylPosCoshDomain K`. -/
theorem contDiffOn_cylPosCoshZ (K : ℝ) :
    ContDiffOn ℝ ∞ (cylPosCoshZ K) (cylPosCoshDomain K) :=
  (contDiff_cylPosCoshZ K).contDiffOn

/-- Smoothness of `cylPosCoshX K` on `cylPosCoshDomain K` for `K > 0`. -/
theorem contDiffOn_cylPosCoshX {K : ℝ} (hK : 0 < K) :
    ContDiffOn ℝ ∞ (cylPosCoshX K) (cylPosCoshDomain K) :=
  contDiffOn_integral_of_contDiffOn (cylPosCoshDomain K).isOpen
    (uIcc_zero_subset_cylPosCoshDomain hK) (contDiffOn_cylPosCoshIntegrand K)

/-- Pointwise derivative `HasDerivAt` of `cylPosCoshZ K`. -/
theorem hasDerivAt_cylPosCoshZ (K s : ℝ) :
    HasDerivAt (cylPosCoshZ K) (-Real.sqrt (2 * K) * Real.tanh (Real.sqrt (2 * K) * s)) s := by
  have hin : HasDerivAt (fun t ↦ Real.sqrt (2 * K) * t) (Real.sqrt (2 * K)) s := by
    simpa using (hasDerivAt_id s).const_mul (Real.sqrt (2 * K))
  have hhd := (HasDerivAt.comp s (Real.hasDerivAt_log_cosh (Real.sqrt (2 * K) * s)) hin).neg
  rw [cylPosCoshZ_def]
  exact hhd.congr_deriv (by ring)

/-- First derivative of `cylPosCoshZ K`. -/
theorem deriv_cylPosCoshZ (K s : ℝ) :
    deriv (cylPosCoshZ K) s = -Real.sqrt (2 * K) * Real.tanh (Real.sqrt (2 * K) * s) :=
  (hasDerivAt_cylPosCoshZ K s).deriv

/-- Second derivative of `cylPosCoshZ K`, satisfying the Riccati equation `z'' = z'² - 2 K`. -/
theorem deriv_deriv_cylPosCoshZ {K : ℝ} (hK : 0 ≤ K) (s : ℝ) :
    deriv (deriv (cylPosCoshZ K)) s = deriv (cylPosCoshZ K) s ^ 2 - 2 * K := by
  have hd : deriv (cylPosCoshZ K) =
      fun t ↦ -Real.sqrt (2 * K) * Real.tanh (Real.sqrt (2 * K) * t) :=
    funext (deriv_cylPosCoshZ K)
  have hin : HasDerivAt (fun t ↦ Real.sqrt (2 * K) * t) (Real.sqrt (2 * K)) s := by
    simpa using (hasDerivAt_id s).const_mul (Real.sqrt (2 * K))
  have hhd : HasDerivAt (deriv (cylPosCoshZ K))
      (-Real.sqrt (2 * K) *
        (1 / Real.cosh (Real.sqrt (2 * K) * s) ^ 2 * Real.sqrt (2 * K))) s := by
    rw [hd]
    exact (HasDerivAt.comp s (Real.hasDerivAt_tanh (Real.sqrt (2 * K) * s)) hin).const_mul
      (-Real.sqrt (2 * K))
  rw [hhd.deriv, deriv_cylPosCoshZ, ← Real.one_sub_tanh_sq]
  have hsq : Real.sqrt (2 * K) ^ 2 = 2 * K := Real.sq_sqrt (by positivity)
  linear_combination -hsq

/-- Pointwise derivative `HasDerivAt` of `cylPosCoshX K` on `cylPosCoshDomain K`. -/
theorem hasDerivAt_cylPosCoshX {K : ℝ} (hK : 0 < K) {s : ℝ} (hs : s ∈ cylPosCoshDomain K) :
    HasDerivAt (cylPosCoshX K)
      (Real.sqrt (1 - 2 * K * Real.tanh (Real.sqrt (2 * K) * s) ^ 2)) s :=
  hasDerivAt_integral_of_contDiffOn (cylPosCoshDomain K).isOpen
    (uIcc_zero_subset_cylPosCoshDomain hK) (contDiffOn_cylPosCoshIntegrand K) hs

/-- First derivative of `cylPosCoshX K` on `cylPosCoshDomain K`. -/
theorem deriv_cylPosCoshX {K : ℝ} (hK : 0 < K) {s : ℝ} (hs : s ∈ cylPosCoshDomain K) :
    deriv (cylPosCoshX K) s = Real.sqrt (1 - 2 * K * Real.tanh (Real.sqrt (2 * K) * s) ^ 2) :=
  (hasDerivAt_cylPosCoshX hK hs).deriv

/-- Unit-speed identity `x'(s)² + z'(s)² = 1` for `(cylPosCoshX K, cylPosCoshZ K)`. -/
theorem unit_speed_cylPosCosh {K : ℝ} (hK : 0 < K) {s : ℝ} (hs : s ∈ cylPosCoshDomain K) :
    deriv (cylPosCoshX K) s ^ 2 + deriv (cylPosCoshZ K) s ^ 2 = 1 := by
  rw [deriv_cylPosCoshX hK hs, deriv_cylPosCoshZ]
  rw [mem_cylPosCoshDomain_iff] at hs
  rw [Real.sq_sqrt (by linarith)]
  have hsq : Real.sqrt (2 * K) ^ 2 = 2 * K := Real.sq_sqrt (by positivity)
  linear_combination Real.tanh (Real.sqrt (2 * K) * s) ^ 2 * hsq

/-- Non-planarity of `(cylPosCoshX K, cylPosCoshZ K)` on `cylPosCoshDomain K` for `K > 0`. -/
theorem not_isPlanarXzCurveOn_cylPosCosh {K : ℝ} (hK : 0 < K) :
    ¬ IsPlanarXzCurveOn (cylPosCoshX K) (cylPosCoshZ K) (cylPosCoshDomain K) := by
  rw [isPlanarXzCurveOn_iff_deriv_deriv_z_eq_zero (cylPosCoshDomain K).isOpen
    (contDiffOn_cylPosCoshX hK) (contDiffOn_cylPosCoshZ K) (fun _ hs ↦ unit_speed_cylPosCosh hK hs)]
  intro h0
  have hz0 := h0 0 (zero_mem_cylPosCoshDomain K)
  rw [deriv_deriv_cylPosCoshZ hK.le 0, deriv_cylPosCoshZ] at hz0
  simp only [mul_zero, Real.tanh_zero] at hz0
  linarith

/-- Constant canonical snm-sectional curvature `K` for the `cosh`-branch cylindrical surface. -/
theorem surfaceCanonicalSnmSecCurvature_cylPosCosh {K : ℝ} (hK : 0 < K)
    (p : cylindricalDomain (cylPosCoshDomain K)) :
    surfaceCanonicalSnmSecCurvature (cylindricalDomain (cylPosCoshDomain K))
      (xzCylindricalSurface (cylPosCoshX K) (cylPosCoshZ K))
      (contDiffOn_xzCylindricalSurface (contDiffOn_cylPosCoshX hK) (contDiffOn_cylPosCoshZ K))
      (normalCross_xzCylindricalSurface_ne_zero_of_unit_speed (contDiffOn_cylPosCoshX hK)
        (contDiffOn_cylPosCoshZ K) fun _ hs ↦ unit_speed_cylPosCosh hK hs)
      euclid3UnitZ p = K :=
  (surfaceCanonicalSnmSecCurvature_xzCylindricalSurface_eq_const_iff
    (contDiffOn_cylPosCoshX hK) (contDiffOn_cylPosCoshZ K)
    (fun _ hs ↦ unit_speed_cylPosCosh hK hs) _ _ K).mpr
    (fun s _ ↦ deriv_deriv_cylPosCoshZ hK.le s) p

/-! ### Forward model 2: Positive curvature `0 < K < 1 / 2` (`sinh`-branch) -/

/-- Height coordinate `z(s) = -log(sinh(√(2K) s))` of the `sinh`-branch for `0 < K < 1 / 2`. -/
def cylPosSinhZ (K s : ℝ) : ℝ := -Real.log (Real.sinh (Real.sqrt (2 * K) * s))
/-- Unfolding identity for `cylPosSinhZ`. -/
theorem cylPosSinhZ_def (K : ℝ) :
    cylPosSinhZ K = fun s ↦ -Real.log (Real.sinh (Real.sqrt (2 * K) * s)) := by rfl
/-- Pointwise evaluation of `cylPosSinhZ`. -/
@[simp, grind =] theorem cylPosSinhZ_apply (K s : ℝ) :
    cylPosSinhZ K s = -Real.log (Real.sinh (Real.sqrt (2 * K) * s)) := by rfl

/-- Horizontal coordinate `x(s) = ∫_{s₀}^s √(1 - 2 K coth²(√(2K) t)) dt` of the `sinh`-branch. -/
def cylPosSinhX (s₀ K s : ℝ) : ℝ :=
  ∫ t in s₀..s,
    Real.sqrt (1 - 2 * K * (Real.cosh (Real.sqrt (2 * K) * t) /
      Real.sinh (Real.sqrt (2 * K) * t)) ^ 2)
/-- Unfolding identity for `cylPosSinhX`. -/
theorem cylPosSinhX_def (s₀ K : ℝ) : cylPosSinhX s₀ K = fun s ↦ ∫ t in s₀..s,
    Real.sqrt (1 - 2 * K * (Real.cosh (Real.sqrt (2 * K) * t) /
      Real.sinh (Real.sqrt (2 * K) * t)) ^ 2) := by rfl
/-- Pointwise evaluation of `cylPosSinhX`. -/
@[simp, grind =] theorem cylPosSinhX_apply (s₀ K s : ℝ) : cylPosSinhX s₀ K s = ∫ t in s₀..s,
    Real.sqrt (1 - 2 * K * (Real.cosh (Real.sqrt (2 * K) * t) /
      Real.sinh (Real.sqrt (2 * K) * t)) ^ 2) := by rfl

private theorem isOpen_cylPosSinhDomain_set (K : ℝ) :
    IsOpen {s : ℝ | 0 < s ∧
      2 * K * Real.cosh (Real.sqrt (2 * K) * s) ^ 2 < Real.sinh (Real.sqrt (2 * K) * s) ^ 2} := by
  have h1 : IsOpen {s : ℝ | 0 < s} := isOpen_lt continuous_const continuous_id
  have h2 : IsOpen {s : ℝ |
      2 * K * Real.cosh (Real.sqrt (2 * K) * s) ^ 2 < Real.sinh (Real.sqrt (2 * K) * s) ^ 2} :=
    isOpen_lt (continuous_const.mul ((Real.continuous_cosh.comp
      (continuous_const.mul continuous_id)).pow 2))
      ((Real.continuous_sinh.comp (continuous_const.mul continuous_id)).pow 2)
  exact h1.inter h2

/-- Natural open parameter domain `{s > 0 | 2 K cosh²(√(2K) s) < sinh²(√(2K) s)}`. -/
def cylPosSinhDomain (K : ℝ) : Opens ℝ :=
  ⟨{s : ℝ | 0 < s ∧
      2 * K * Real.cosh (Real.sqrt (2 * K) * s) ^ 2 < Real.sinh (Real.sqrt (2 * K) * s) ^ 2},
    isOpen_cylPosSinhDomain_set K⟩
/-- Underlying set of `cylPosSinhDomain K`. -/
theorem cylPosSinhDomain_coe (K : ℝ) : (cylPosSinhDomain K : Set ℝ) =
    {s : ℝ | 0 < s ∧
      2 * K * Real.cosh (Real.sqrt (2 * K) * s) ^ 2 <
        Real.sinh (Real.sqrt (2 * K) * s) ^ 2} := by rfl
/-- Membership predicate for `cylPosSinhDomain K`. -/
@[simp, grind =] theorem mem_cylPosSinhDomain_iff {K s : ℝ} : s ∈ cylPosSinhDomain K ↔
    0 < s ∧ 2 * K * Real.cosh (Real.sqrt (2 * K) * s) ^ 2 <
      Real.sinh (Real.sqrt (2 * K) * s) ^ 2 := by rfl

private theorem sinh_gt_half {u : ℝ} (hu : 0 < u) : u / 2 < Real.sinh u := by
  rw [Real.sinh_eq]
  have h1 : u + 1 ≤ Real.exp u := Real.add_one_le_exp u
  have h2 : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  linarith

private theorem mem_cylPosSinhDomain_iff_sinh_sq {K s : ℝ} :
    s ∈ cylPosSinhDomain K ↔
      0 < s ∧ 2 * K < (1 - 2 * K) * Real.sinh (Real.sqrt (2 * K) * s) ^ 2 := by
  rw [mem_cylPosSinhDomain_iff, Real.cosh_sq']
  exact and_congr_right fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Nonemptiness of `cylPosSinhDomain K` whenever `0 < K < 1 / 2`. -/
theorem cylPosSinhDomain_nonempty {K : ℝ} (hK0 : 0 < K) (hK1 : K < 1 / 2) :
    (cylPosSinhDomain K : Set ℝ).Nonempty := by
  have hα : 0 < Real.sqrt (2 * K) := Real.sqrt_pos.mpr (by positivity)
  have hden : 0 < 1 - 2 * K := by linarith
  let u := 2 * Real.sqrt (2 * K / (1 - 2 * K)) + 2
  have hu : 0 < u := by positivity
  refine ⟨u / Real.sqrt (2 * K), mem_cylPosSinhDomain_iff_sinh_sq.mpr ⟨by positivity, ?_⟩⟩
  rw [mul_div_cancel₀ _ hα.ne']
  have hsh : Real.sqrt (2 * K / (1 - 2 * K)) + 1 < Real.sinh u := by
    have := sinh_gt_half hu; dsimp [u] at this ⊢; linarith
  have hsq : 2 * K / (1 - 2 * K) < Real.sinh u ^ 2 := by
    have hnn : 0 ≤ Real.sqrt (2 * K / (1 - 2 * K)) := Real.sqrt_nonneg _
    have hsq0 : Real.sqrt (2 * K / (1 - 2 * K)) ^ 2 = 2 * K / (1 - 2 * K) :=
      Real.sq_sqrt (by positivity)
    nlinarith
  have hlt := (div_lt_iff₀ hden).mp hsq
  linarith

/-- Explicit witness `4 ∈ cylPosSinhDomain (1 / 8)`. -/
theorem four_mem_cylPosSinhDomain_one_eighth : (4 : ℝ) ∈ cylPosSinhDomain (1 / 8) := by
  rw [mem_cylPosSinhDomain_iff_sinh_sq]
  refine ⟨by norm_num, ?_⟩
  have h2 : Real.sqrt (2 * (1 / 8 : ℝ)) * 4 = 2 := by
    rw [show (2 : ℝ) * (1 / 8) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  rw [h2]
  have hsh : (1 : ℝ) < Real.sinh 2 := by simpa using sinh_gt_half (by norm_num : (0 : ℝ) < 2)
  nlinarith

private theorem uIcc_subset_cylPosSinhDomain {K : ℝ} (hK0 : 0 < K) (hK1 : K < 1 / 2)
    {s₀ : ℝ} (hs₀ : s₀ ∈ cylPosSinhDomain K) :
    ∀ s ∈ (cylPosSinhDomain K : Set ℝ), uIcc s₀ s ⊆ cylPosSinhDomain K := by
  intro s hs t ht
  have hs' : s ∈ cylPosSinhDomain K := hs
  rw [mem_cylPosSinhDomain_iff_sinh_sq] at hs₀ hs'
  change t ∈ cylPosSinhDomain K
  rw [mem_cylPosSinhDomain_iff_sinh_sq]
  let m := min s₀ s
  have hm_le : m ≤ t := ht.1
  have hm_mem : 0 < m ∧ 2 * K < (1 - 2 * K) * Real.sinh (Real.sqrt (2 * K) * m) ^ 2 := by
    dsimp [m]; rcases min_choice s₀ s with hm_eq | hm_eq <;> rw [hm_eq] <;> assumption
  refine ⟨lt_of_lt_of_le hm_mem.1 hm_le, ?_⟩
  have hα : 0 < Real.sqrt (2 * K) := Real.sqrt_pos.mpr (by positivity)
  have hsh_pos : 0 < Real.sinh (Real.sqrt (2 * K) * m) :=
    Real.sinh_pos_iff.mpr (mul_pos hα hm_mem.1)
  have hsh_le : Real.sinh (Real.sqrt (2 * K) * m) ≤ Real.sinh (Real.sqrt (2 * K) * t) :=
    Real.sinh_le_sinh.mpr (mul_le_mul_of_nonneg_left hm_le hα.le)
  have hden : 0 < 1 - 2 * K := by linarith
  nlinarith

private theorem contDiffOn_cylPosSinhIntegrand {K : ℝ} (hK0 : 0 < K) :
    ContDiffOn ℝ ∞ (fun t ↦ Real.sqrt (1 - 2 * K *
      (Real.cosh (Real.sqrt (2 * K) * t) / Real.sinh (Real.sqrt (2 * K) * t)) ^ 2))
      (cylPosSinhDomain K) := by
  intro t ht
  have ht' : 0 < t ∧
      2 * K * Real.cosh (Real.sqrt (2 * K) * t) ^ 2 <
        Real.sinh (Real.sqrt (2 * K) * t) ^ 2 := mem_cylPosSinhDomain_iff.mp ht
  have hα : 0 < Real.sqrt (2 * K) := Real.sqrt_pos.mpr (by positivity)
  have hsh : 0 < Real.sinh (Real.sqrt (2 * K) * t) := Real.sinh_pos_iff.mpr (mul_pos hα ht'.1)
  have hrad : 0 < 1 - 2 * K *
      (Real.cosh (Real.sqrt (2 * K) * t) / Real.sinh (Real.sqrt (2 * K) * t)) ^ 2 := by
    rw [div_pow, ← mul_div_assoc, sub_pos, div_lt_one (by positivity)]; exact ht'.2
  have hc : ContDiffAt ℝ ∞ (fun u ↦ Real.cosh (Real.sqrt (2 * K) * u)) t :=
    (Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)).contDiffAt
  have hs : ContDiffAt ℝ ∞ (fun u ↦ Real.sinh (Real.sqrt (2 * K) * u)) t :=
    (Real.contDiff_sinh.comp (contDiff_const.mul contDiff_id)).contDiffAt
  have hinner : ContDiffAt ℝ ∞ (fun u ↦ 1 - 2 * K *
      (Real.cosh (Real.sqrt (2 * K) * u) / Real.sinh (Real.sqrt (2 * K) * u)) ^ 2) t :=
    contDiffAt_const.sub (contDiffAt_const.mul ((hc.div hs hsh.ne').pow 2))
  exact ((Real.contDiffAt_sqrt hrad.ne').comp t hinner).contDiffWithinAt

/-- Smoothness of `cylPosSinhZ K` on `(0, ∞)`. -/
theorem contDiffOn_cylPosSinhZ_Ioi {K : ℝ} (hK0 : 0 < K) :
    ContDiffOn ℝ ∞ (cylPosSinhZ K) (Ioi 0) := by
  intro s hs
  have hα : 0 < Real.sqrt (2 * K) := Real.sqrt_pos.mpr (by positivity)
  have hsh : Real.sinh (Real.sqrt (2 * K) * s) ≠ 0 :=
    (Real.sinh_pos_iff.mpr (mul_pos hα hs)).ne'
  have hs_cd : ContDiffAt ℝ ∞ (fun u ↦ Real.sinh (Real.sqrt (2 * K) * u)) s :=
    (Real.contDiff_sinh.comp (contDiff_const.mul contDiff_id)).contDiffAt
  have hlog : ContDiffAt ℝ ∞ (fun u ↦ Real.log (Real.sinh (Real.sqrt (2 * K) * u))) s :=
    ContDiffAt.comp (g := Real.log) s (Real.contDiffAt_log.mpr hsh) hs_cd
  exact hlog.neg.contDiffWithinAt

/-- Smoothness of `cylPosSinhZ K` on `cylPosSinhDomain K`. -/
theorem contDiffOn_cylPosSinhZ {K : ℝ} (hK0 : 0 < K) :
    ContDiffOn ℝ ∞ (cylPosSinhZ K) (cylPosSinhDomain K) :=
  (contDiffOn_cylPosSinhZ_Ioi hK0).mono fun _ hs ↦ (mem_cylPosSinhDomain_iff.mp hs).1

/-- Smoothness of `cylPosSinhX s₀ K` on `cylPosSinhDomain K`. -/
theorem contDiffOn_cylPosSinhX {s₀ K : ℝ} (hK0 : 0 < K) (hK1 : K < 1 / 2)
    (hs₀ : s₀ ∈ cylPosSinhDomain K) :
    ContDiffOn ℝ ∞ (cylPosSinhX s₀ K) (cylPosSinhDomain K) :=
  contDiffOn_integral_of_contDiffOn (cylPosSinhDomain K).isOpen
    (uIcc_subset_cylPosSinhDomain hK0 hK1 hs₀) (contDiffOn_cylPosSinhIntegrand hK0)

/-- Pointwise derivative `HasDerivAt` of `cylPosSinhZ K` for `s > 0` and `K > 0`. -/
theorem hasDerivAt_cylPosSinhZ {K : ℝ} (hK0 : 0 < K) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (cylPosSinhZ K)
      (-Real.sqrt (2 * K) *
        (Real.cosh (Real.sqrt (2 * K) * s) / Real.sinh (Real.sqrt (2 * K) * s))) s := by
  let α := Real.sqrt (2 * K)
  have hα : 0 < α := Real.sqrt_pos.mpr (by positivity)
  have hsh : Real.sinh (α * s) ≠ 0 := (Real.sinh_pos_iff.mpr (mul_pos hα hs)).ne'
  have hin : HasDerivAt (fun t ↦ α * t) α s := by simpa using (hasDerivAt_id s).const_mul α
  have hhd := ((HasDerivAt.comp s (Real.hasDerivAt_sinh (α * s)) hin).log hsh).neg
  rw [cylPosSinhZ_def]
  exact hhd.congr_deriv (by dsimp [α]; ring)

/-- First derivative of `cylPosSinhZ K` for `s > 0` and `K > 0`. -/
theorem deriv_cylPosSinhZ {K : ℝ} (hK0 : 0 < K) {s : ℝ} (hs : 0 < s) :
    deriv (cylPosSinhZ K) s = -Real.sqrt (2 * K) *
      (Real.cosh (Real.sqrt (2 * K) * s) / Real.sinh (Real.sqrt (2 * K) * s)) :=
  (hasDerivAt_cylPosSinhZ hK0 hs).deriv

/-- Second derivative of `cylPosSinhZ K` on `(0, ∞)`, satisfying `z'' = z'² - 2 K`. -/
theorem deriv_deriv_cylPosSinhZ {K : ℝ} (hK0 : 0 < K) {s : ℝ} (hs : 0 < s) :
    deriv (deriv (cylPosSinhZ K)) s = deriv (cylPosSinhZ K) s ^ 2 - 2 * K := by
  set α := Real.sqrt (2 * K)
  have hα : 0 < α := Real.sqrt_pos.mpr (by positivity)
  have hsh : Real.sinh (α * s) ≠ 0 := (Real.sinh_pos_iff.mpr (mul_pos hα hs)).ne'
  have hev : deriv (cylPosSinhZ K) =ᶠ[𝓝 s]
      fun t ↦ -α * (Real.cosh (α * t) / Real.sinh (α * t)) := by
    filter_upwards [Ioi_mem_nhds hs] with t ht using deriv_cylPosSinhZ hK0 ht
  have hin : HasDerivAt (fun t ↦ α * t) α s := by simpa using (hasDerivAt_id s).const_mul α
  have hc : HasDerivAt (fun t ↦ Real.cosh (α * t)) (Real.sinh (α * s) * α) s :=
    HasDerivAt.comp s (Real.hasDerivAt_cosh (α * s)) hin
  have hsh_d : HasDerivAt (fun t ↦ Real.sinh (α * t)) (Real.cosh (α * s) * α) s :=
    HasDerivAt.comp s (Real.hasDerivAt_sinh (α * s)) hin
  have hquot := ((hc.div hsh_d hsh).const_mul (-α)).congr_of_eventuallyEq hev
  rw [hquot.deriv, deriv_cylPosSinhZ hK0 hs, ← show α = Real.sqrt (2 * K) from rfl]
  have hsq : α ^ 2 = 2 * K := Real.sq_sqrt (by positivity)
  have hcs := Real.cosh_sq_sub_sinh_sq (α * s)
  field_simp [hsh]
  linear_combination -Real.sinh (α * s) ^ 2 * hsq

/-- Pointwise derivative `HasDerivAt` of `cylPosSinhX s₀ K` on `cylPosSinhDomain K`. -/
theorem hasDerivAt_cylPosSinhX {s₀ K : ℝ} (hK0 : 0 < K) (hK1 : K < 1 / 2)
    (hs₀ : s₀ ∈ cylPosSinhDomain K) {s : ℝ} (hs : s ∈ cylPosSinhDomain K) :
    HasDerivAt (cylPosSinhX s₀ K)
      (Real.sqrt (1 - 2 * K * (Real.cosh (Real.sqrt (2 * K) * s) /
        Real.sinh (Real.sqrt (2 * K) * s)) ^ 2)) s :=
  hasDerivAt_integral_of_contDiffOn (cylPosSinhDomain K).isOpen
    (uIcc_subset_cylPosSinhDomain hK0 hK1 hs₀) (contDiffOn_cylPosSinhIntegrand hK0) hs

/-- First derivative of `cylPosSinhX s₀ K` on `cylPosSinhDomain K`. -/
theorem deriv_cylPosSinhX {s₀ K : ℝ} (hK0 : 0 < K) (hK1 : K < 1 / 2)
    (hs₀ : s₀ ∈ cylPosSinhDomain K) {s : ℝ} (hs : s ∈ cylPosSinhDomain K) :
    deriv (cylPosSinhX s₀ K) s =
      Real.sqrt (1 - 2 * K * (Real.cosh (Real.sqrt (2 * K) * s) /
        Real.sinh (Real.sqrt (2 * K) * s)) ^ 2) :=
  (hasDerivAt_cylPosSinhX hK0 hK1 hs₀ hs).deriv

/-- Unit-speed identity `x'(s)² + z'(s)² = 1` for `(cylPosSinhX s₀ K, cylPosSinhZ K)`. -/
theorem unit_speed_cylPosSinh {s₀ K : ℝ} (hK0 : 0 < K) (hK1 : K < 1 / 2)
    (hs₀ : s₀ ∈ cylPosSinhDomain K) {s : ℝ} (hs : s ∈ cylPosSinhDomain K) :
    deriv (cylPosSinhX s₀ K) s ^ 2 + deriv (cylPosSinhZ K) s ^ 2 = 1 := by
  have hs_pos := (mem_cylPosSinhDomain_iff.mp hs).1
  have hs_ineq := (mem_cylPosSinhDomain_iff.mp hs).2
  have hα : 0 < Real.sqrt (2 * K) := Real.sqrt_pos.mpr (by positivity)
  have hsh : 0 < Real.sinh (Real.sqrt (2 * K) * s) := Real.sinh_pos_iff.mpr (mul_pos hα hs_pos)
  have hrad : 0 ≤ 1 - 2 * K *
      (Real.cosh (Real.sqrt (2 * K) * s) / Real.sinh (Real.sqrt (2 * K) * s)) ^ 2 := by
    rw [div_pow, ← mul_div_assoc, sub_nonneg, div_le_one (by positivity)]; exact hs_ineq.le
  rw [deriv_cylPosSinhX hK0 hK1 hs₀ hs, deriv_cylPosSinhZ hK0 hs_pos, Real.sq_sqrt hrad]
  have hsq : Real.sqrt (2 * K) ^ 2 = 2 * K := Real.sq_sqrt (by positivity)
  linear_combination (Real.cosh (Real.sqrt (2 * K) * s) /
    Real.sinh (Real.sqrt (2 * K) * s)) ^ 2 * hsq

/-- Strict lower bound `|z'(s)| > √(2K)` everywhere on `cylPosSinhDomain K`. -/
theorem abs_deriv_cylPosSinhZ_gt_sqrt {K : ℝ} (hK0 : 0 < K) {s : ℝ}
    (hs : s ∈ cylPosSinhDomain K) : Real.sqrt (2 * K) < |deriv (cylPosSinhZ K) s| := by
  have hs_pos := (mem_cylPosSinhDomain_iff.mp hs).1
  let α := Real.sqrt (2 * K)
  have hα : 0 < α := Real.sqrt_pos.mpr (by positivity)
  have hsh : 0 < Real.sinh (α * s) := Real.sinh_pos_iff.mpr (mul_pos hα hs_pos)
  have hch : 0 < Real.cosh (α * s) := Real.cosh_pos _
  have hgt : Real.sinh (α * s) < Real.cosh (α * s) := by
    nlinarith [Real.cosh_sq_sub_sinh_sq (α * s)]
  rw [deriv_cylPosSinhZ hK0 hs_pos, abs_mul, abs_neg, abs_of_pos hα, abs_of_pos (div_pos hch hsh)]
  exact lt_mul_of_one_lt_right hα ((one_lt_div hsh).mpr hgt)

/-- Non-planarity of `(cylPosSinhX s₀ K, cylPosSinhZ K)` on `cylPosSinhDomain K`. -/
theorem not_isPlanarXzCurveOn_cylPosSinh {s₀ K : ℝ} (hK0 : 0 < K) (hK1 : K < 1 / 2)
    (hs₀ : s₀ ∈ cylPosSinhDomain K) :
    ¬ IsPlanarXzCurveOn (cylPosSinhX s₀ K) (cylPosSinhZ K) (cylPosSinhDomain K) := by
  rw [isPlanarXzCurveOn_iff_deriv_deriv_z_eq_zero (cylPosSinhDomain K).isOpen
    (contDiffOn_cylPosSinhX hK0 hK1 hs₀) (contDiffOn_cylPosSinhZ hK0)
    (fun _ hs ↦ unit_speed_cylPosSinh hK0 hK1 hs₀ hs)]
  intro h0
  have hz0 := h0 s₀ hs₀
  rw [deriv_deriv_cylPosSinhZ hK0 (mem_cylPosSinhDomain_iff.mp hs₀).1] at hz0
  have hgt := abs_deriv_cylPosSinhZ_gt_sqrt hK0 hs₀
  have hsq : 2 * K < deriv (cylPosSinhZ K) s₀ ^ 2 := by
    have hα_sq : Real.sqrt (2 * K) ^ 2 = 2 * K := Real.sq_sqrt (by positivity)
    have h1 : Real.sqrt (2 * K) ^ 2 < |deriv (cylPosSinhZ K) s₀| ^ 2 :=
      pow_lt_pow_left₀ hgt (Real.sqrt_nonneg _) two_ne_zero
    rwa [hα_sq, sq_abs] at h1
  linarith

/-- Constant canonical snm-sectional curvature `K` for the `sinh`-branch cylindrical surface. -/
theorem surfaceCanonicalSnmSecCurvature_cylPosSinh {s₀ K : ℝ} (hK0 : 0 < K) (hK1 : K < 1 / 2)
    (hs₀ : s₀ ∈ cylPosSinhDomain K) (p : cylindricalDomain (cylPosSinhDomain K)) :
    surfaceCanonicalSnmSecCurvature (cylindricalDomain (cylPosSinhDomain K))
      (xzCylindricalSurface (cylPosSinhX s₀ K) (cylPosSinhZ K))
      (contDiffOn_xzCylindricalSurface (contDiffOn_cylPosSinhX hK0 hK1 hs₀)
        (contDiffOn_cylPosSinhZ hK0))
      (normalCross_xzCylindricalSurface_ne_zero_of_unit_speed
        (contDiffOn_cylPosSinhX hK0 hK1 hs₀) (contDiffOn_cylPosSinhZ hK0)
        fun _ hs ↦ unit_speed_cylPosSinh hK0 hK1 hs₀ hs)
      euclid3UnitZ p = K :=
  (surfaceCanonicalSnmSecCurvature_xzCylindricalSurface_eq_const_iff
    (contDiffOn_cylPosSinhX hK0 hK1 hs₀) (contDiffOn_cylPosSinhZ hK0)
    (fun _ hs ↦ unit_speed_cylPosSinh hK0 hK1 hs₀ hs) _ _ K).mpr
    (fun _ hs ↦ deriv_deriv_cylPosSinhZ hK0 (mem_cylPosSinhDomain_iff.mp hs).1) p

/-! ### Forward model 3: Zero curvature `K = 0` -/

/-- Height coordinate `z(s) = -log s` of the `K = 0` cylindrical generating curve on `(1, ∞)`. -/
def cylZeroZ (s : ℝ) : ℝ := -Real.log s
/-- Unfolding identity for `cylZeroZ`. -/
theorem cylZeroZ_def : cylZeroZ = fun s ↦ -Real.log s := by rfl
/-- Pointwise evaluation of `cylZeroZ`. -/
@[simp, grind =] theorem cylZeroZ_apply (s : ℝ) : cylZeroZ s = -Real.log s := by rfl

/-- Repaired horizontal coordinate `x(s) = ε (arctan(√(s² - 1)) - √(s² - 1))` for `K = 0`. -/
def cylZeroX (ε s : ℝ) : ℝ := ε * (Real.arctan (Real.sqrt (s ^ 2 - 1)) - Real.sqrt (s ^ 2 - 1))
/-- Unfolding identity for `cylZeroX`. -/
theorem cylZeroX_def (ε : ℝ) :
    cylZeroX ε = fun s ↦ ε * (Real.arctan (Real.sqrt (s ^ 2 - 1)) - Real.sqrt (s ^ 2 - 1)) := by
  rfl
/-- Pointwise evaluation of `cylZeroX`. -/
@[simp, grind =] theorem cylZeroX_apply (ε s : ℝ) :
    cylZeroX ε s = ε * (Real.arctan (Real.sqrt (s ^ 2 - 1)) - Real.sqrt (s ^ 2 - 1)) := by rfl

/-- Open parameter domain `(1, ∞)` of the smooth `K = 0` cylindrical generating curve. -/
def cylZeroDomain : Opens ℝ := ⟨Ioi 1, isOpen_Ioi⟩
/-- Underlying set of `cylZeroDomain`. -/
theorem cylZeroDomain_coe : (cylZeroDomain : Set ℝ) = Ioi 1 := by rfl
/-- Membership predicate for `cylZeroDomain`. -/
@[simp, grind =] theorem mem_cylZeroDomain_iff {s : ℝ} : s ∈ cylZeroDomain ↔ 1 < s := by rfl

/-- Smoothness of `cylZeroZ` on `cylZeroDomain`. -/
theorem contDiffOn_cylZeroZ : ContDiffOn ℝ ∞ cylZeroZ cylZeroDomain := by
  intro s hs
  have hs1 : 1 < s := mem_cylZeroDomain_iff.mp hs
  exact ((Real.contDiffAt_log.mpr (by linarith : s ≠ 0)).neg).contDiffWithinAt

/-- Smoothness of `cylZeroX ε` on `cylZeroDomain`. -/
theorem contDiffOn_cylZeroX (ε : ℝ) : ContDiffOn ℝ ∞ (cylZeroX ε) cylZeroDomain := by
  intro s hs
  have hs1 : 1 < s := mem_cylZeroDomain_iff.mp hs
  have hsq : ContDiffAt ℝ ∞ (fun t ↦ Real.sqrt (t ^ 2 - 1)) s :=
    (Real.contDiffAt_sqrt (by nlinarith : s ^ 2 - 1 ≠ 0)).comp s
      ((contDiffAt_id.pow 2).sub contDiffAt_const)
  exact (contDiffAt_const.mul (hsq.arctan.sub hsq)).contDiffWithinAt

/-- Pointwise derivative `HasDerivAt` of `cylZeroZ` for `s ≠ 0`. -/
theorem hasDerivAt_cylZeroZ {s : ℝ} (hs : s ≠ 0) : HasDerivAt cylZeroZ (-1 / s) s := by
  rw [cylZeroZ_def]
  exact (Real.hasDerivAt_log hs).neg.congr_deriv (by ring)

/-- First derivative of `cylZeroZ` for `s ≠ 0`. -/
theorem deriv_cylZeroZ {s : ℝ} (hs : s ≠ 0) : deriv cylZeroZ s = -1 / s :=
  (hasDerivAt_cylZeroZ hs).deriv

/-- Second derivative of `cylZeroZ` on `(0, ∞)`, satisfying `z'' = z'²`. -/
theorem deriv_deriv_cylZeroZ {s : ℝ} (hs : 0 < s) :
    deriv (deriv cylZeroZ) s = 1 / s ^ 2 := by
  have hev : deriv cylZeroZ =ᶠ[𝓝 s] fun t ↦ -t⁻¹ := by
    filter_upwards [Ioi_mem_nhds hs] with t ht
    have ht' : 0 < t := ht
    rw [deriv_cylZeroZ ht'.ne']; ring
  convert ((hasDerivAt_inv hs.ne').neg.congr_of_eventuallyEq hev).deriv using 1; ring

private theorem hasDerivAt_sqrt_sq_sub_one {s : ℝ} (hs : 1 < s) :
    HasDerivAt (fun t ↦ Real.sqrt (t ^ 2 - 1)) (s / Real.sqrt (s ^ 2 - 1)) s := by
  have hpos : 0 < s ^ 2 - 1 := by nlinarith
  have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2 - 1) (2 * s) s := by
    simpa using ((hasDerivAt_pow 2 s).sub_const 1)
  have hsq := hd.sqrt hpos.ne'
  refine hsq.congr_deriv ?_
  field_simp [Real.sqrt_ne_zero'.mpr hpos]

/-- Pointwise derivative `HasDerivAt` of `cylZeroX ε` for `s > 1`. -/
theorem hasDerivAt_cylZeroX (ε : ℝ) {s : ℝ} (hs : 1 < s) :
    HasDerivAt (cylZeroX ε) (-ε * Real.sqrt (s ^ 2 - 1) / s) s := by
  have hpos : 0 < s ^ 2 - 1 := by nlinarith
  have hs0 : s ≠ 0 := by linarith
  have hrt_ne : Real.sqrt (s ^ 2 - 1) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
  have hu := hasDerivAt_sqrt_sq_sub_one hs
  rw [cylZeroX_def]
  refine ((hu.arctan.sub hu).const_mul ε).congr_deriv ?_
  have hsq : Real.sqrt (s ^ 2 - 1) ^ 2 = s ^ 2 - 1 := Real.sq_sqrt hpos.le
  have hden : 1 + Real.sqrt (s ^ 2 - 1) ^ 2 = s ^ 2 := by linarith
  rw [hden]; field_simp [hs0, hrt_ne]; linear_combination ε * hsq

/-- First derivative of `cylZeroX ε` on `cylZeroDomain`. -/
theorem deriv_cylZeroX (ε : ℝ) {s : ℝ} (hs : s ∈ cylZeroDomain) :
    deriv (cylZeroX ε) s = -ε * Real.sqrt (s ^ 2 - 1) / s :=
  (hasDerivAt_cylZeroX ε hs).deriv

/-- Unit-speed identity `x'(s)² + z'(s)² = 1` for `(cylZeroX ε, cylZeroZ)` when `ε ∈ {1, -1}`. -/
theorem unit_speed_cylZero {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {s : ℝ} (hs : s ∈ cylZeroDomain) :
    deriv (cylZeroX ε) s ^ 2 + deriv cylZeroZ s ^ 2 = 1 := by
  rw [mem_cylZeroDomain_iff] at hs
  have hs0 : s ≠ 0 := by linarith
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hsq : Real.sqrt (s ^ 2 - 1) ^ 2 = s ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  rw [deriv_cylZeroX ε hs, deriv_cylZeroZ hs0]
  field_simp [hs0]
  linear_combination ε ^ 2 * hsq + (s ^ 2 - 1) * hε2

/-- Non-planarity of `(cylZeroX ε, cylZeroZ)` on `cylZeroDomain` for `ε ∈ {1, -1}`. -/
theorem not_isPlanarXzCurveOn_cylZero {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    ¬ IsPlanarXzCurveOn (cylZeroX ε) cylZeroZ cylZeroDomain := by
  rw [isPlanarXzCurveOn_iff_deriv_deriv_z_eq_zero cylZeroDomain.isOpen (contDiffOn_cylZeroX ε)
    contDiffOn_cylZeroZ (fun _ hs ↦ unit_speed_cylZero hε hs)]
  intro h0
  have h2 := h0 2 (by simp [mem_cylZeroDomain_iff])
  rw [deriv_deriv_cylZeroZ (by norm_num : (0 : ℝ) < 2)] at h2
  norm_num at h2

/-- Vanishing canonical snm-sectional curvature `K = 0` for `(cylZeroX ε, cylZeroZ)`. -/
theorem surfaceCanonicalSnmSecCurvature_cylZero {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (p : cylindricalDomain cylZeroDomain) :
    surfaceCanonicalSnmSecCurvature (cylindricalDomain cylZeroDomain)
      (xzCylindricalSurface (cylZeroX ε) cylZeroZ)
      (contDiffOn_xzCylindricalSurface (contDiffOn_cylZeroX ε) contDiffOn_cylZeroZ)
      (normalCross_xzCylindricalSurface_ne_zero_of_unit_speed (contDiffOn_cylZeroX ε)
        contDiffOn_cylZeroZ fun _ hs ↦ unit_speed_cylZero hε hs)
      euclid3UnitZ p = 0 := by
  refine (surfaceCanonicalSnmSecCurvature_xzCylindricalSurface_eq_const_iff
    (contDiffOn_cylZeroX ε) contDiffOn_cylZeroZ (fun _ hs ↦ unit_speed_cylZero hε hs) _ _ 0).mpr
    (fun s hs ↦ ?_) p
  rw [mem_cylZeroDomain_iff] at hs
  rw [deriv_deriv_cylZeroZ (by linarith), deriv_cylZeroZ (by linarith)]; ring

/-! ### Forward model 4: Negative curvature `K < 0` -/

/-- Height coordinate `z(s) = -log(cos(√(-2K) s))` of the `K < 0` cylindrical curve. -/
def cylNegZ (K s : ℝ) : ℝ := -Real.log (Real.cos (Real.sqrt (-2 * K) * s))
/-- Unfolding identity for `cylNegZ`. -/
theorem cylNegZ_def (K : ℝ) :
    cylNegZ K = fun s ↦ -Real.log (Real.cos (Real.sqrt (-2 * K) * s)) := by rfl
/-- Pointwise evaluation of `cylNegZ`. -/
@[simp, grind =] theorem cylNegZ_apply (K s : ℝ) :
    cylNegZ K s = -Real.log (Real.cos (Real.sqrt (-2 * K) * s)) := by rfl

/-- Repaired horizontal coordinate `x(s) = ∫₀ˢ √(1 + 2 K tan²(√(-2K) t)) dt` for `K < 0`. -/
def cylNegX (K s : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..s, Real.sqrt (1 + 2 * K * Real.tan (Real.sqrt (-2 * K) * t) ^ 2)
/-- Unfolding identity for `cylNegX`. -/
theorem cylNegX_def (K : ℝ) : cylNegX K =
    fun s ↦ ∫ t in (0 : ℝ)..s, Real.sqrt (1 + 2 * K * Real.tan (Real.sqrt (-2 * K) * t) ^ 2) := by
  rfl
/-- Pointwise evaluation of `cylNegX`. -/
@[simp, grind =] theorem cylNegX_apply (K s : ℝ) : cylNegX K s =
    ∫ t in (0 : ℝ)..s, Real.sqrt (1 + 2 * K * Real.tan (Real.sqrt (-2 * K) * t) ^ 2) := by rfl

private theorem isOpen_cylNegDomain_set (K : ℝ) :
    IsOpen {s : ℝ | |Real.sqrt (-2 * K) * s| < Real.pi / 2 ∧
      -2 * K * Real.tan (Real.sqrt (-2 * K) * s) ^ 2 < 1} := by
  let U : Set ℝ := {s : ℝ | |Real.sqrt (-2 * K) * s| < Real.pi / 2}
  have hU : IsOpen U :=
    isOpen_lt ((continuous_const.mul continuous_id).abs) continuous_const
  have hcont : ContinuousOn (fun s ↦ -2 * K * Real.tan (Real.sqrt (-2 * K) * s) ^ 2) U := by
    intro s hs
    have hs' : |Real.sqrt (-2 * K) * s| < Real.pi / 2 := hs
    have hcos : Real.cos (Real.sqrt (-2 * K) * s) ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo (by simpa [neg_div] using abs_lt.mp hs')).ne'
    have htan : ContinuousAt (fun t ↦ Real.tan (Real.sqrt (-2 * K) * t)) s :=
      (Real.continuousAt_tan.mpr hcos).comp (continuousAt_const.mul continuousAt_id)
    exact (continuousAt_const.mul (htan.pow 2)).continuousWithinAt
  simpa [U, Set.inter_def] using hcont.isOpen_inter_preimage hU isOpen_Iio

/-- Natural open parameter domain `{s | |√(-2K) s| < π/2 ∧ -2 K tan²(√(-2K) s) < 1}`. -/
def cylNegDomain (K : ℝ) : Opens ℝ :=
  ⟨{s : ℝ | |Real.sqrt (-2 * K) * s| < Real.pi / 2 ∧
      -2 * K * Real.tan (Real.sqrt (-2 * K) * s) ^ 2 < 1}, isOpen_cylNegDomain_set K⟩
/-- Underlying set of `cylNegDomain K`. -/
theorem cylNegDomain_coe (K : ℝ) : (cylNegDomain K : Set ℝ) =
    {s : ℝ | |Real.sqrt (-2 * K) * s| < Real.pi / 2 ∧
      -2 * K * Real.tan (Real.sqrt (-2 * K) * s) ^ 2 < 1} := by rfl
/-- Membership predicate for `cylNegDomain K`. -/
@[simp, grind =] theorem mem_cylNegDomain_iff {K s : ℝ} : s ∈ cylNegDomain K ↔
    |Real.sqrt (-2 * K) * s| < Real.pi / 2 ∧
      -2 * K * Real.tan (Real.sqrt (-2 * K) * s) ^ 2 < 1 := by rfl
/-- Zero always belongs to `cylNegDomain K` (including `K = -1`). -/
theorem zero_mem_cylNegDomain (K : ℝ) : (0 : ℝ) ∈ cylNegDomain K := by
  simp [Real.pi_pos]
/-- Nonemptiness of `cylNegDomain K` for every `K : ℝ`. -/
theorem cylNegDomain_nonempty (K : ℝ) : (cylNegDomain K : Set ℝ).Nonempty :=
  ⟨0, zero_mem_cylNegDomain K⟩

private theorem uIcc_zero_subset_cylNegDomain {K : ℝ} (hK : K < 0) :
    ∀ s ∈ (cylNegDomain K : Set ℝ), uIcc 0 s ⊆ cylNegDomain K := by
  intro s hs t ht
  have hs' : |Real.sqrt (-2 * K) * s| < Real.pi / 2 ∧
      -2 * K * Real.tan (Real.sqrt (-2 * K) * s) ^ 2 < 1 := mem_cylNegDomain_iff.mp hs
  change t ∈ cylNegDomain K
  rw [mem_cylNegDomain_iff]
  let α := Real.sqrt (-2 * K)
  have hα : 0 ≤ α := Real.sqrt_nonneg _
  have habs : |t| ≤ |s| := by
    rcases le_total 0 s with hs0 | hs0
    · rw [uIcc_of_le hs0] at ht
      rw [abs_of_nonneg ht.1, abs_of_nonneg hs0]; exact ht.2
    · rw [uIcc_of_ge hs0] at ht
      rw [abs_of_nonpos ht.2, abs_of_nonpos hs0]; linarith [ht.1]
  have habs_α : |α * t| ≤ |α * s| := by
    rw [abs_mul, abs_mul, abs_of_nonneg hα]; exact mul_le_mul_of_nonneg_left habs hα
  have ht_lt : |α * t| < Real.pi / 2 := lt_of_le_of_lt habs_α hs'.1
  refine ⟨ht_lt, ?_⟩
  have hsq_abs : ∀ u : ℝ, Real.tan u ^ 2 = Real.tan |u| ^ 2 := fun u ↦ by
    rcases le_total 0 u with hu | hu
    · rw [abs_of_nonneg hu]
    · rw [abs_of_nonpos hu, Real.tan_neg]; ring
  have h0_mem : (0 : ℝ) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have ht_mem : |α * t| ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [abs_nonneg (α * t), Real.pi_pos], ht_lt⟩
  have hs_mem : |α * s| ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [abs_nonneg (α * s), Real.pi_pos], hs'.1⟩
  have hnn : 0 ≤ Real.tan |α * t| := by
    simpa using Real.strictMonoOn_tan.monotoneOn h0_mem ht_mem (abs_nonneg _)
  have hle : Real.tan |α * t| ≤ Real.tan |α * s| :=
    Real.strictMonoOn_tan.monotoneOn ht_mem hs_mem habs_α
  have hsq : Real.tan (α * t) ^ 2 ≤ Real.tan (α * s) ^ 2 := by
    rw [hsq_abs (α * t), hsq_abs (α * s)]; nlinarith
  nlinarith [hs'.2]

private theorem contDiffOn_cylNegIntegrand (K : ℝ) :
    ContDiffOn ℝ ∞ (fun t ↦ Real.sqrt (1 + 2 * K * Real.tan (Real.sqrt (-2 * K) * t) ^ 2))
      (cylNegDomain K) := by
  intro t ht
  have ht' : |Real.sqrt (-2 * K) * t| < Real.pi / 2 ∧
      -2 * K * Real.tan (Real.sqrt (-2 * K) * t) ^ 2 < 1 := mem_cylNegDomain_iff.mp ht
  have hcos : Real.cos (Real.sqrt (-2 * K) * t) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo (by simpa [neg_div] using abs_lt.mp ht'.1)).ne'
  have htan : ContDiffAt ℝ ∞ (fun u ↦ Real.tan (Real.sqrt (-2 * K) * u)) t :=
    (Real.contDiffAt_tan.mpr hcos).comp t (contDiffAt_const.mul contDiffAt_id)
  have hne : 1 + 2 * K * Real.tan (Real.sqrt (-2 * K) * t) ^ 2 ≠ 0 := by linarith [ht'.2]
  exact ((Real.contDiffAt_sqrt hne).comp t
    (contDiffAt_const.add (contDiffAt_const.mul (htan.pow 2)))).contDiffWithinAt

/-- Smoothness of `cylNegZ K` on `{s | |√(-2K) s| < π / 2}`. -/
theorem contDiffOn_cylNegZ_strip (K : ℝ) :
    ContDiffOn ℝ ∞ (cylNegZ K) {s : ℝ | |Real.sqrt (-2 * K) * s| < Real.pi / 2} := by
  intro s hs
  have hs' : |Real.sqrt (-2 * K) * s| < Real.pi / 2 := hs
  have hcos : Real.cos (Real.sqrt (-2 * K) * s) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo (by simpa [neg_div] using abs_lt.mp hs')).ne'
  have hc : ContDiffAt ℝ ∞ (fun u ↦ Real.cos (Real.sqrt (-2 * K) * u)) s :=
    (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).contDiffAt
  have hlog : ContDiffAt ℝ ∞ (fun u ↦ Real.log (Real.cos (Real.sqrt (-2 * K) * u))) s :=
    ContDiffAt.comp (g := Real.log) s (Real.contDiffAt_log.mpr hcos) hc
  exact hlog.neg.contDiffWithinAt

/-- Smoothness of `cylNegZ K` on `cylNegDomain K`. -/
theorem contDiffOn_cylNegZ (K : ℝ) : ContDiffOn ℝ ∞ (cylNegZ K) (cylNegDomain K) :=
  (contDiffOn_cylNegZ_strip K).mono fun _ hs ↦ (mem_cylNegDomain_iff.mp hs).1

/-- Smoothness of `cylNegX K` on `cylNegDomain K` for `K < 0`. -/
theorem contDiffOn_cylNegX {K : ℝ} (hK : K < 0) :
    ContDiffOn ℝ ∞ (cylNegX K) (cylNegDomain K) :=
  contDiffOn_integral_of_contDiffOn (cylNegDomain K).isOpen (uIcc_zero_subset_cylNegDomain hK)
    (contDiffOn_cylNegIntegrand K)

/-- Pointwise derivative `HasDerivAt` of `cylNegZ K` when `|√(-2K) s| < π / 2`. -/
theorem hasDerivAt_cylNegZ (K : ℝ) {s : ℝ}
    (hs : |Real.sqrt (-2 * K) * s| < Real.pi / 2) :
    HasDerivAt (cylNegZ K) (Real.sqrt (-2 * K) * Real.tan (Real.sqrt (-2 * K) * s)) s := by
  set α := Real.sqrt (-2 * K)
  have hcos : Real.cos (α * s) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo (by simpa [neg_div] using abs_lt.mp hs)).ne'
  have hin : HasDerivAt (fun t ↦ α * t) α s := by simpa using (hasDerivAt_id s).const_mul α
  have hhd := ((HasDerivAt.comp s (Real.hasDerivAt_cos (α * s)) hin).log hcos).neg
  rw [cylNegZ_def]
  refine hhd.congr_deriv ?_
  rw [Real.tan_eq_sin_div_cos]; dsimp [α]; field_simp [hcos]

/-- First derivative of `cylNegZ K` when `|√(-2K) s| < π / 2`. -/
theorem deriv_cylNegZ (K : ℝ) {s : ℝ} (hs : |Real.sqrt (-2 * K) * s| < Real.pi / 2) :
    deriv (cylNegZ K) s = Real.sqrt (-2 * K) * Real.tan (Real.sqrt (-2 * K) * s) :=
  (hasDerivAt_cylNegZ K hs).deriv

/-- Second derivative of `cylNegZ K` for `K ≤ 0`, satisfying `z'' = z'² - 2 K`. -/
theorem deriv_deriv_cylNegZ {K : ℝ} (hK : K ≤ 0) {s : ℝ}
    (hs : |Real.sqrt (-2 * K) * s| < Real.pi / 2) :
    deriv (deriv (cylNegZ K)) s = deriv (cylNegZ K) s ^ 2 - 2 * K := by
  set α := Real.sqrt (-2 * K)
  have hcos : Real.cos (α * s) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo (by simpa [neg_div] using abs_lt.mp hs)).ne'
  have hopen : IsOpen {t : ℝ | |α * t| < Real.pi / 2} :=
    isOpen_lt ((continuous_const.mul continuous_id).abs) continuous_const
  have hev : deriv (cylNegZ K) =ᶠ[𝓝 s] fun t ↦ α * Real.tan (α * t) := by
    filter_upwards [hopen.mem_nhds hs] with t ht using deriv_cylNegZ K ht
  have hin : HasDerivAt (fun t ↦ α * t) α s := by simpa using (hasDerivAt_id s).const_mul α
  have hhd := ((HasDerivAt.comp s (Real.hasDerivAt_tan hcos) hin).const_mul
    α).congr_of_eventuallyEq hev
  rw [hhd.deriv, deriv_cylNegZ K hs, ← show α = Real.sqrt (-2 * K) from rfl,
    Real.tan_eq_sin_div_cos]
  have hsq : α ^ 2 = -2 * K := Real.sq_sqrt (by linarith)
  have hsc := Real.sin_sq_add_cos_sq (α * s)
  field_simp [hcos]; rw [hsq]; linear_combination 2 * K * hsc

/-- Pointwise derivative `HasDerivAt` of `cylNegX K` on `cylNegDomain K` for `K < 0`. -/
theorem hasDerivAt_cylNegX {K : ℝ} (hK : K < 0) {s : ℝ} (hs : s ∈ cylNegDomain K) :
    HasDerivAt (cylNegX K)
      (Real.sqrt (1 + 2 * K * Real.tan (Real.sqrt (-2 * K) * s) ^ 2)) s :=
  hasDerivAt_integral_of_contDiffOn (cylNegDomain K).isOpen (uIcc_zero_subset_cylNegDomain hK)
    (contDiffOn_cylNegIntegrand K) hs

/-- First derivative of `cylNegX K` on `cylNegDomain K` for `K < 0`. -/
theorem deriv_cylNegX {K : ℝ} (hK : K < 0) {s : ℝ} (hs : s ∈ cylNegDomain K) :
    deriv (cylNegX K) s = Real.sqrt (1 + 2 * K * Real.tan (Real.sqrt (-2 * K) * s) ^ 2) :=
  (hasDerivAt_cylNegX hK hs).deriv

/-- Unit-speed identity `x'(s)² + z'(s)² = 1` for `(cylNegX K, cylNegZ K)`. -/
theorem unit_speed_cylNeg {K : ℝ} (hK : K < 0) {s : ℝ} (hs : s ∈ cylNegDomain K) :
    deriv (cylNegX K) s ^ 2 + deriv (cylNegZ K) s ^ 2 = 1 := by
  have hs1 := (mem_cylNegDomain_iff.mp hs).1
  have hs2 := (mem_cylNegDomain_iff.mp hs).2
  rw [deriv_cylNegX hK hs, deriv_cylNegZ K hs1, Real.sq_sqrt (by linarith)]
  have hsq : Real.sqrt (-2 * K) ^ 2 = -2 * K := Real.sq_sqrt (by linarith)
  linear_combination Real.tan (Real.sqrt (-2 * K) * s) ^ 2 * hsq

/-- Non-planarity of `(cylNegX K, cylNegZ K)` on `cylNegDomain K` for `K < 0`. -/
theorem not_isPlanarXzCurveOn_cylNeg {K : ℝ} (hK : K < 0) :
    ¬ IsPlanarXzCurveOn (cylNegX K) (cylNegZ K) (cylNegDomain K) := by
  rw [isPlanarXzCurveOn_iff_deriv_deriv_z_eq_zero (cylNegDomain K).isOpen (contDiffOn_cylNegX hK)
    (contDiffOn_cylNegZ K) (fun _ hs ↦ unit_speed_cylNeg hK hs)]
  intro h0
  have hz0 := h0 0 (zero_mem_cylNegDomain K)
  have h0_lt : |Real.sqrt (-2 * K) * 0| < Real.pi / 2 := by simp [Real.pi_pos]
  rw [deriv_deriv_cylNegZ hK.le h0_lt, deriv_cylNegZ K h0_lt] at hz0
  simp only [mul_zero, Real.tan_zero] at hz0
  linarith

/-- Constant canonical snm-sectional curvature `K` for `(cylNegX K, cylNegZ K)` when `K < 0`. -/
theorem surfaceCanonicalSnmSecCurvature_cylNeg {K : ℝ} (hK : K < 0)
    (p : cylindricalDomain (cylNegDomain K)) :
    surfaceCanonicalSnmSecCurvature (cylindricalDomain (cylNegDomain K))
      (xzCylindricalSurface (cylNegX K) (cylNegZ K))
      (contDiffOn_xzCylindricalSurface (contDiffOn_cylNegX hK) (contDiffOn_cylNegZ K))
      (normalCross_xzCylindricalSurface_ne_zero_of_unit_speed (contDiffOn_cylNegX hK)
        (contDiffOn_cylNegZ K) fun _ hs ↦ unit_speed_cylNeg hK hs)
      euclid3UnitZ p = K :=
  (surfaceCanonicalSnmSecCurvature_xzCylindricalSurface_eq_const_iff
    (contDiffOn_cylNegX hK) (contDiffOn_cylNegZ K)
    (fun _ hs ↦ unit_speed_cylNeg hK hs) _ _ K).mpr
    (fun _ hs ↦ deriv_deriv_cylNegZ hK.le (mem_cylNegDomain_iff.mp hs).1) p

/-! ### Source discrepancy counterexamples for constant-curvature cylindrical surfaces -/

/-- Every shifted `cosh`-branch height function has `|z'(s)| < √(2K)` at every `s : ℝ`. -/
theorem abs_deriv_shift_cylPosCoshZ_lt_sqrt {K : ℝ} (hK : 0 < K) (z₀ c s : ℝ) :
    |deriv (fun t ↦ z₀ + cylPosCoshZ K (t - c)) s| < Real.sqrt (2 * K) := by
  have hhd : HasDerivAt (fun t ↦ z₀ + cylPosCoshZ K (t - c))
      (-Real.sqrt (2 * K) * Real.tanh (Real.sqrt (2 * K) * (s - c))) s := by
    simpa using
      ((hasDerivAt_cylPosCoshZ K (s - c)).comp s ((hasDerivAt_id s).sub_const c)).const_add z₀
  rw [hhd.deriv, abs_mul, abs_neg, abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
  have htanh_sq : Real.tanh (Real.sqrt (2 * K) * (s - c)) ^ 2 < 1 := by
    have h1 := Real.one_sub_tanh_sq (Real.sqrt (2 * K) * (s - c))
    have hpos : 0 < 1 / Real.cosh (Real.sqrt (2 * K) * (s - c)) ^ 2 := by positivity
    linarith
  have habs : |Real.tanh (Real.sqrt (2 * K) * (s - c))| < 1 := by
    nlinarith [sq_nonneg (Real.tanh (Real.sqrt (2 * K) * (s - c))),
      abs_lt.mpr (show -1 < Real.tanh (Real.sqrt (2 * K) * (s - c)) ∧
        Real.tanh (Real.sqrt (2 * K) * (s - c)) < 1 by
          constructor <;> nlinarith [sq_nonneg (Real.tanh (Real.sqrt (2 * K) * (s - c)) + 1),
            sq_nonneg (Real.tanh (Real.sqrt (2 * K) * (s - c)) - 1)])]
  exact mul_lt_of_lt_one_right (Real.sqrt_pos.mpr (by positivity)) habs

/-- No translation of `cylPosCoshZ K` agrees with `cylPosSinhZ K` on any open subset of
`cylPosSinhDomain K` containing a point `s₀`. -/
theorem cylPosSinhZ_not_shift_of_cylPosCoshZ {K : ℝ} (hK0 : 0 < K) {U : Set ℝ} (hU : IsOpen U)
    {s₀ : ℝ} (hs₀U : s₀ ∈ U) (hs₀ : s₀ ∈ cylPosSinhDomain K) :
    ¬ ∃ z₀ c : ℝ, ∀ s ∈ U, cylPosSinhZ K s = z₀ + cylPosCoshZ K (s - c) := by
  rintro ⟨z₀, c, heq⟩
  have hev : cylPosSinhZ K =ᶠ[𝓝 s₀] fun t ↦ z₀ + cylPosCoshZ K (t - c) := by
    filter_upwards [hU.mem_nhds hs₀U] with t ht using heq t ht
  have hd_eq : deriv (cylPosSinhZ K) s₀ = deriv (fun t ↦ z₀ + cylPosCoshZ K (t - c)) s₀ :=
    Filter.EventuallyEq.deriv_eq hev
  have hgt := abs_deriv_cylPosSinhZ_gt_sqrt hK0 hs₀
  have hlt := abs_deriv_shift_cylPosCoshZ_lt_sqrt hK0 z₀ c s₀
  rw [hd_eq] at hgt; linarith

/-- **Omitted `sinh`-branch counterexample (`K = 1 / 8`)**: on `cylPosSinhDomain (1 / 8)` (which
contains `4`), `(cylPosSinhX 4 (1 / 8), cylPosSinhZ (1 / 8))` is smooth, unit-speed, and
non-planar with constant canonical snm-sectional curvature `1 / 8`, yet satisfies
`|z'(s)| > √(2 · (1 / 8))` everywhere and cannot be obtained by shifting `cylPosCoshZ (1 / 8)`. -/
theorem cylPosSinh_one_eighth_counterexample :
    (4 : ℝ) ∈ cylPosSinhDomain (1 / 8) ∧
    (∀ s ∈ cylPosSinhDomain (1 / 8),
      deriv (cylPosSinhX 4 (1 / 8)) s ^ 2 + deriv (cylPosSinhZ (1 / 8)) s ^ 2 = 1) ∧
    ¬ IsPlanarXzCurveOn (cylPosSinhX 4 (1 / 8)) (cylPosSinhZ (1 / 8))
      (cylPosSinhDomain (1 / 8)) ∧
    (∀ p : cylindricalDomain (cylPosSinhDomain (1 / 8)),
      surfaceCanonicalSnmSecCurvature (cylindricalDomain (cylPosSinhDomain (1 / 8)))
        (xzCylindricalSurface (cylPosSinhX 4 (1 / 8)) (cylPosSinhZ (1 / 8)))
        (contDiffOn_xzCylindricalSurface
          (contDiffOn_cylPosSinhX (by norm_num) (by norm_num) four_mem_cylPosSinhDomain_one_eighth)
          (contDiffOn_cylPosSinhZ (by norm_num)))
        (normalCross_xzCylindricalSurface_ne_zero_of_unit_speed
          (contDiffOn_cylPosSinhX (by norm_num) (by norm_num) four_mem_cylPosSinhDomain_one_eighth)
          (contDiffOn_cylPosSinhZ (by norm_num))
          fun _ hs ↦ unit_speed_cylPosSinh (by norm_num) (by norm_num)
            four_mem_cylPosSinhDomain_one_eighth hs)
        euclid3UnitZ p = 1 / 8) ∧
    (∀ s ∈ cylPosSinhDomain (1 / 8),
      Real.sqrt (2 * (1 / 8 : ℝ)) < |deriv (cylPosSinhZ (1 / 8)) s|) ∧
    ¬ ∃ z₀ c : ℝ, ∀ s ∈ cylPosSinhDomain (1 / 8),
      cylPosSinhZ (1 / 8) s = z₀ + cylPosCoshZ (1 / 8) (s - c) :=
  ⟨four_mem_cylPosSinhDomain_one_eighth,
    fun _ hs ↦ unit_speed_cylPosSinh (by norm_num) (by norm_num)
      four_mem_cylPosSinhDomain_one_eighth hs,
    not_isPlanarXzCurveOn_cylPosSinh (by norm_num) (by norm_num)
      four_mem_cylPosSinhDomain_one_eighth,
    surfaceCanonicalSnmSecCurvature_cylPosSinh (by norm_num) (by norm_num)
      four_mem_cylPosSinhDomain_one_eighth,
    fun _ hs ↦ abs_deriv_cylPosSinhZ_gt_sqrt (by norm_num) hs,
    cylPosSinhZ_not_shift_of_cylPosCoshZ (by norm_num) (cylPosSinhDomain (1 / 8)).isOpen
      four_mem_cylPosSinhDomain_one_eighth four_mem_cylPosSinhDomain_one_eighth⟩

/-- Unparenthesized minus-branch `x(s) = -arctan(√(s² - 1)) - √(s² - 1)` in the `K = 0` case. -/
def cylZeroPaperMinusX (s : ℝ) : ℝ := -Real.arctan (Real.sqrt (s ^ 2 - 1)) - Real.sqrt (s ^ 2 - 1)
/-- Unfolding identity for `cylZeroPaperMinusX`. -/
theorem cylZeroPaperMinusX_def :
    cylZeroPaperMinusX = fun s ↦ -Real.arctan (Real.sqrt (s ^ 2 - 1)) - Real.sqrt (s ^ 2 - 1) := by
  rfl
/-- Pointwise evaluation of `cylZeroPaperMinusX`. -/
@[simp, grind =] theorem cylZeroPaperMinusX_apply (s : ℝ) :
    cylZeroPaperMinusX s = -Real.arctan (Real.sqrt (s ^ 2 - 1)) - Real.sqrt (s ^ 2 - 1) := by rfl

/-- Smoothness of `cylZeroPaperMinusX` on `cylZeroDomain`. -/
theorem contDiffOn_cylZeroPaperMinusX : ContDiffOn ℝ ∞ cylZeroPaperMinusX cylZeroDomain := by
  intro s hs
  have hs1 : 1 < s := mem_cylZeroDomain_iff.mp hs
  have hsq : ContDiffAt ℝ ∞ (fun t ↦ Real.sqrt (t ^ 2 - 1)) s :=
    (Real.contDiffAt_sqrt (by nlinarith : s ^ 2 - 1 ≠ 0)).comp s
      ((contDiffAt_id.pow 2).sub contDiffAt_const)
  exact (hsq.arctan.neg.sub hsq).contDiffWithinAt

/-- Pointwise derivative `HasDerivAt` of `cylZeroPaperMinusX` for `s > 1`. -/
theorem hasDerivAt_cylZeroPaperMinusX {s : ℝ} (hs : 1 < s) :
    HasDerivAt cylZeroPaperMinusX (-(s ^ 2 + 1) / (s * Real.sqrt (s ^ 2 - 1))) s := by
  have hpos : 0 < s ^ 2 - 1 := by nlinarith
  have hs0 : s ≠ 0 := by linarith
  have hrt_ne : Real.sqrt (s ^ 2 - 1) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
  have hu := hasDerivAt_sqrt_sq_sub_one hs
  rw [cylZeroPaperMinusX_def]
  refine (hu.arctan.neg.sub hu).congr_deriv ?_
  have hsq : Real.sqrt (s ^ 2 - 1) ^ 2 = s ^ 2 - 1 := Real.sq_sqrt hpos.le
  have hden : 1 + Real.sqrt (s ^ 2 - 1) ^ 2 = s ^ 2 := by linarith
  rw [hden]; field_simp [hs0, hrt_ne]; ring

/-- Regularity `x'(s)² + z'(s)² ≠ 0` of `(cylZeroPaperMinusX, cylZeroZ)` on `cylZeroDomain`. -/
theorem regular_cylZeroPaperMinus {s : ℝ} (hs : s ∈ cylZeroDomain) :
    deriv cylZeroPaperMinusX s ^ 2 + deriv cylZeroZ s ^ 2 ≠ 0 := by
  rw [mem_cylZeroDomain_iff] at hs
  rw [deriv_cylZeroZ (by linarith : s ≠ 0)]
  have hpos : 0 < (-1 / s) ^ 2 := by positivity
  nlinarith [sq_nonneg (deriv cylZeroPaperMinusX s)]

private theorem deriv_deriv_cylZeroPaperMinusX_two :
    deriv (deriv cylZeroPaperMinusX) 2 = 11 / (12 * Real.sqrt 3) := by
  have hev : deriv cylZeroPaperMinusX =ᶠ[𝓝 (2 : ℝ)]
      fun s ↦ -(s ^ 2 + 1) / (s * Real.sqrt (s ^ 2 - 1)) := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (1 : ℝ) < 2)] with s hs
      using (hasDerivAt_cylZeroPaperMinusX hs).deriv
  have hnum : HasDerivAt (fun s : ℝ ↦ -(s ^ 2 + 1)) (-4) 2 := by
    refine (((hasDerivAt_pow 2 (2 : ℝ)).add_const 1).neg).congr_deriv ?_; norm_num
  have hden : HasDerivAt (fun s : ℝ ↦ s * Real.sqrt (s ^ 2 - 1))
      (Real.sqrt 3 + 4 / Real.sqrt 3) 2 := by
    refine ((hasDerivAt_id (2 : ℝ)).mul (hasDerivAt_sqrt_sq_sub_one (by norm_num))).congr_deriv ?_
    norm_num; ring
  have hrt3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hden_ne : (2 : ℝ) * Real.sqrt ((2 : ℝ) ^ 2 - 1) ≠ 0 := by norm_num
  have hquot := (hnum.div hden hden_ne).congr_of_eventuallyEq hev
  rw [hquot.deriv]
  have h3 : Real.sqrt ((2 : ℝ) ^ 2 - 1) = Real.sqrt 3 := by norm_num
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [h3]; field_simp [hrt3]; ring_nf
  rw [hsq3]; norm_num

/-- Non-planarity of `(cylZeroPaperMinusX, cylZeroZ)` on `cylZeroDomain`. -/
theorem not_isPlanarXzCurveOn_cylZeroPaperMinus :
    ¬ IsPlanarXzCurveOn cylZeroPaperMinusX cylZeroZ cylZeroDomain := by
  intro hplan
  rw [isPlanarXzCurveOn_iff] at hplan
  have h2 := hplan 2 (by simp [mem_cylZeroDomain_iff])
  have hx1 : deriv cylZeroPaperMinusX 2 = -5 / (2 * Real.sqrt 3) := by
    rw [(hasDerivAt_cylZeroPaperMinusX (by norm_num : (1 : ℝ) < 2)).deriv]; norm_num
  rw [hx1, deriv_deriv_cylZeroZ (by norm_num), deriv_cylZeroZ (by norm_num),
    deriv_deriv_cylZeroPaperMinusX_two] at h2
  have hrt3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  field_simp [hrt3] at h2; norm_num at h2

/-- At `s = 2`, `(cylZeroPaperMinusX, cylZeroZ)` has speed squared `7 / 3 ≠ 1`. -/
theorem speed_sq_cylZeroPaperMinus_two :
    deriv cylZeroPaperMinusX 2 ^ 2 + deriv cylZeroZ 2 ^ 2 = 7 / 3 ∧
      deriv cylZeroPaperMinusX 2 ^ 2 + deriv cylZeroZ 2 ^ 2 ≠ 1 := by
  have hx1 : deriv cylZeroPaperMinusX 2 = -5 / (2 * Real.sqrt 3) := by
    rw [(hasDerivAt_cylZeroPaperMinusX (by norm_num : (1 : ℝ) < 2)).deriv]; norm_num
  have hsq : deriv cylZeroPaperMinusX 2 ^ 2 + deriv cylZeroZ 2 ^ 2 = 7 / 3 := by
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    rw [hx1, deriv_cylZeroZ (by norm_num)]
    simp only [div_pow, mul_pow, hsq3]; norm_num
  exact ⟨hsq, by rw [hsq]; norm_num⟩

/-- **Unparenthesized `K = 0` minus-branch counterexample**: at `(2, 0) ∈ cylZeroDomain × ℝ`,
`xzCylindricalSurface cylZeroPaperMinusX cylZeroZ` has canonical snm-sectional curvature
`2 / 49 ≠ 0`. -/
theorem surfaceCanonicalSnmSecCurvature_cylZeroPaperMinus_two :
    surfaceCanonicalSnmSecCurvature (cylindricalDomain cylZeroDomain)
      (xzCylindricalSurface cylZeroPaperMinusX cylZeroZ)
      (contDiffOn_xzCylindricalSurface contDiffOn_cylZeroPaperMinusX contDiffOn_cylZeroZ)
      (normalCross_xzCylindricalSurface_ne_zero contDiffOn_cylZeroPaperMinusX contDiffOn_cylZeroZ
        fun _ hs ↦ regular_cylZeroPaperMinus hs)
      euclid3UnitZ ⟨toLp 2 ![2, 0], by simp [mem_cylZeroDomain_iff]⟩ = 2 / 49 ∧
    surfaceCanonicalSnmSecCurvature (cylindricalDomain cylZeroDomain)
      (xzCylindricalSurface cylZeroPaperMinusX cylZeroZ)
      (contDiffOn_xzCylindricalSurface contDiffOn_cylZeroPaperMinusX contDiffOn_cylZeroZ)
      (normalCross_xzCylindricalSurface_ne_zero contDiffOn_cylZeroPaperMinusX contDiffOn_cylZeroZ
        fun _ hs ↦ regular_cylZeroPaperMinus hs)
      euclid3UnitZ ⟨toLp 2 ![2, 0], by simp [mem_cylZeroDomain_iff]⟩ ≠ 0 := by
  have hval : surfaceCanonicalSnmSecCurvature (cylindricalDomain cylZeroDomain)
      (xzCylindricalSurface cylZeroPaperMinusX cylZeroZ)
      (contDiffOn_xzCylindricalSurface contDiffOn_cylZeroPaperMinusX contDiffOn_cylZeroZ)
      (normalCross_xzCylindricalSurface_ne_zero contDiffOn_cylZeroPaperMinusX contDiffOn_cylZeroZ
        fun _ hs ↦ regular_cylZeroPaperMinus hs)
      euclid3UnitZ ⟨toLp 2 ![2, 0], by simp [mem_cylZeroDomain_iff]⟩ = 2 / 49 := by
    rw [surfaceCanonicalSnmSecCurvature_xzCylindricalSurface_of_regular
      contDiffOn_cylZeroPaperMinusX contDiffOn_cylZeroZ (fun _ hs ↦ regular_cylZeroPaperMinus hs)]
    change (deriv cylZeroZ 2 ^ 2 / (deriv cylZeroPaperMinusX 2 ^ 2 + deriv cylZeroZ 2 ^ 2) -
      deriv cylZeroPaperMinusX 2 * (deriv cylZeroPaperMinusX 2 * deriv (deriv cylZeroZ) 2 -
        deriv cylZeroZ 2 * deriv (deriv cylZeroPaperMinusX) 2) /
        (deriv cylZeroPaperMinusX 2 ^ 2 + deriv cylZeroZ 2 ^ 2) ^ 2) / 2 = 2 / 49
    have hx1 : deriv cylZeroPaperMinusX 2 = -5 / (2 * Real.sqrt 3) := by
      rw [(hasDerivAt_cylZeroPaperMinusX (by norm_num : (1 : ℝ) < 2)).deriv]; norm_num
    rw [speed_sq_cylZeroPaperMinus_two.1, hx1, deriv_cylZeroZ (by norm_num),
      deriv_deriv_cylZeroZ (by norm_num), deriv_deriv_cylZeroPaperMinusX_two]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    ring_nf; simp only [inv_pow, hsq3]; norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

/-- Open interval `(-π / 4, π / 4)` for the `K = -1 / 2` cylindrical generating curves. -/
def cylNegHalfDomain : Opens ℝ := ⟨Ioo (-Real.pi / 4) (Real.pi / 4), isOpen_Ioo⟩
/-- Underlying set of `cylNegHalfDomain`. -/
theorem cylNegHalfDomain_coe :
    (cylNegHalfDomain : Set ℝ) = Ioo (-Real.pi / 4) (Real.pi / 4) := by rfl
/-- Membership predicate for `cylNegHalfDomain`. -/
@[simp, grind =] theorem mem_cylNegHalfDomain_iff {s : ℝ} :
    s ∈ cylNegHalfDomain ↔ -Real.pi / 4 < s ∧ s < Real.pi / 4 := by rfl

/-- Unmodified `-2 K` horizontal integral `∫₀ˢ √(1 - 2(-1/2) tan² t) dt` at `K = -1 / 2`. -/
def cylNegPaperX (s : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..s, Real.sqrt (1 - 2 * (-1 / 2 : ℝ) * Real.tan t ^ 2)
/-- Unfolding identity for `cylNegPaperX`. -/
theorem cylNegPaperX_def : cylNegPaperX =
    fun s ↦ ∫ t in (0 : ℝ)..s, Real.sqrt (1 - 2 * (-1 / 2 : ℝ) * Real.tan t ^ 2) := by rfl
/-- Pointwise evaluation of `cylNegPaperX`. -/
@[simp, grind =] theorem cylNegPaperX_apply (s : ℝ) : cylNegPaperX s =
    ∫ t in (0 : ℝ)..s, Real.sqrt (1 - 2 * (-1 / 2 : ℝ) * Real.tan t ^ 2) := by rfl

private theorem contDiffOn_cylNegPaperIntegrand :
    ContDiffOn ℝ ∞ (fun t ↦ Real.sqrt (1 - 2 * (-1 / 2 : ℝ) * Real.tan t ^ 2))
      cylNegHalfDomain := by
  intro t ht
  have ht' : -Real.pi / 4 < t ∧ t < Real.pi / 4 := mem_cylNegHalfDomain_iff.mp ht
  have hcos : Real.cos t ≠ 0 := (Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).ne'
  have hne : 1 - 2 * (-1 / 2 : ℝ) * Real.tan t ^ 2 ≠ 0 := by
    nlinarith [sq_nonneg (Real.tan t)]
  exact ((Real.contDiffAt_sqrt hne).comp t (contDiffAt_const.sub
    (contDiffAt_const.mul ((Real.contDiffAt_tan.mpr hcos).pow 2)))).contDiffWithinAt

/-- Smoothness of `cylNegPaperX` on `cylNegHalfDomain`. -/
theorem contDiffOn_cylNegPaperX : ContDiffOn ℝ ∞ cylNegPaperX cylNegHalfDomain :=
  contDiffOn_integral_of_contDiffOn cylNegHalfDomain.isOpen
    (fun s hs ↦ uIcc_subset_Ioo_of_mem (⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ :
      (0 : ℝ) ∈ Ioo (-Real.pi / 4) (Real.pi / 4)) hs)
    contDiffOn_cylNegPaperIntegrand

/-- Smoothness of `cylNegZ (-1 / 2)` on `cylNegHalfDomain`. -/
theorem contDiffOn_cylNegZ_neg_half : ContDiffOn ℝ ∞ (cylNegZ (-1 / 2)) cylNegHalfDomain :=
  (contDiffOn_cylNegZ_strip (-1 / 2)).mono fun s hs ↦ by
    have hs' : -Real.pi / 4 < s ∧ s < Real.pi / 4 := mem_cylNegHalfDomain_iff.mp hs
    have h1 : Real.sqrt (-2 * (-1 / 2 : ℝ)) = 1 := by norm_num
    change |Real.sqrt (-2 * (-1 / 2 : ℝ)) * s| < Real.pi / 2
    rw [h1, one_mul, abs_lt]; constructor <;> linarith [Real.pi_pos]

/-- First derivative of `cylNegPaperX` on `cylNegHalfDomain`. -/
theorem deriv_cylNegPaperX {s : ℝ} (hs : s ∈ cylNegHalfDomain) :
    deriv cylNegPaperX s = Real.sqrt (1 + Real.tan s ^ 2) := by
  have hhd := hasDerivAt_integral_of_contDiffOn cylNegHalfDomain.isOpen
    (fun t ht ↦ uIcc_subset_Ioo_of_mem (⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ :
      (0 : ℝ) ∈ Ioo (-Real.pi / 4) (Real.pi / 4)) ht)
    contDiffOn_cylNegPaperIntegrand hs
  rw [cylNegPaperX_def, hhd.deriv]; ring_nf

/-- Regularity `x'(s)² + z'(s)² ≠ 0` of `(cylNegPaperX, cylNegZ (-1 / 2))` on `cylNegHalfDomain`. -/
theorem regular_cylNegPaper {s : ℝ} (hs : s ∈ cylNegHalfDomain) :
    deriv cylNegPaperX s ^ 2 + deriv (cylNegZ (-1 / 2)) s ^ 2 ≠ 0 := by
  rw [deriv_cylNegPaperX hs, Real.sq_sqrt (by positivity)]
  nlinarith [sq_nonneg (Real.tan s), sq_nonneg (deriv (cylNegZ (-1 / 2)) s)]

private theorem deriv_deriv_cylNegPaperX_pi_div_six :
    deriv (deriv cylNegPaperX) (Real.pi / 6) = 2 / 3 := by
  have hev : deriv cylNegPaperX =ᶠ[𝓝 (Real.pi / 6)] fun s ↦ (Real.cos s)⁻¹ := by
    have hmem : (Real.pi / 6 : ℝ) ∈ Ioo (-Real.pi / 4) (Real.pi / 4) :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    filter_upwards [isOpen_Ioo.mem_nhds hmem] with s hs
    have hs' : -Real.pi / 4 < s ∧ s < Real.pi / 4 := hs
    have hcos : 0 < Real.cos s := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    rw [deriv_cylNegPaperX hs, Real.tan_eq_sin_div_cos]
    have hid : 1 + (Real.sin s / Real.cos s) ^ 2 = ((Real.cos s)⁻¹) ^ 2 := by
      field_simp [hcos.ne']; linarith [Real.sin_sq_add_cos_sq s]
    rw [hid, Real.sqrt_sq (inv_nonneg.mpr hcos.le)]
  have hcos6 : Real.cos (Real.pi / 6) = Real.sqrt 3 / 2 := Real.cos_pi_div_six
  have hsin6 : Real.sin (Real.pi / 6) = 1 / 2 := Real.sin_pi_div_six
  have hrt3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hcos_ne : Real.cos (Real.pi / 6) ≠ 0 := by rw [hcos6]; positivity
  have hhd := ((Real.hasDerivAt_cos (Real.pi / 6)).inv hcos_ne).congr_of_eventuallyEq hev
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [hhd.deriv, hcos6, hsin6]; simp only [div_pow, hsq3]; norm_num

private theorem tan_pi_div_six : Real.tan (Real.pi / 6) = 1 / Real.sqrt 3 := by
  rw [Real.tan_eq_sin_div_cos, Real.sin_pi_div_six, Real.cos_pi_div_six]
  field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 3)]

private theorem pi_div_six_mem_cylNegHalfDomain : Real.pi / 6 ∈ cylNegHalfDomain := by
  rw [mem_cylNegHalfDomain_iff]; constructor <;> linarith [Real.pi_pos]

private theorem pi_div_six_mem_cylindricalDomain :
    (toLp 2 ![Real.pi / 6, 0] : E2) ∈ cylindricalDomain cylNegHalfDomain := by
  rw [mem_cylindricalDomain_iff]; exact pi_div_six_mem_cylNegHalfDomain

private theorem pi_div_six_strip :
    |Real.sqrt (-2 * (-1 / 2 : ℝ)) * (Real.pi / 6)| < Real.pi / 2 := by
  rw [show Real.sqrt (-2 * (-1 / 2 : ℝ)) = 1 by norm_num, one_mul, abs_of_pos (by positivity)]
  linarith [Real.pi_pos]

/-- Non-planarity of `(cylNegPaperX, cylNegZ (-1 / 2))` on `cylNegHalfDomain`. -/
theorem not_isPlanarXzCurveOn_cylNegPaper :
    ¬ IsPlanarXzCurveOn cylNegPaperX (cylNegZ (-1 / 2)) cylNegHalfDomain := by
  have hp6 := pi_div_six_mem_cylNegHalfDomain
  have hstrip := pi_div_six_strip
  intro hplan
  rw [isPlanarXzCurveOn_iff] at hplan
  have h := hplan (Real.pi / 6) hp6
  rw [deriv_cylNegPaperX hp6, deriv_deriv_cylNegPaperX_pi_div_six,
    deriv_deriv_cylNegZ (by norm_num) hstrip, deriv_cylNegZ (-1 / 2) hstrip] at h
  simp only [show Real.sqrt (-2 * (-1 / 2 : ℝ)) = 1 by norm_num, one_mul, tan_pi_div_six] at h
  have hrt3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hrt43 : Real.sqrt (1 + (1 / Real.sqrt 3) ^ 2) = 2 / Real.sqrt 3 := by
    have h1 : 1 + (1 / Real.sqrt 3) ^ 2 = (2 / Real.sqrt 3) ^ 2 := by
      simp only [div_pow, one_pow, hsq3]; norm_num
    rw [h1, Real.sqrt_sq (by positivity)]
  rw [hrt43] at h
  field_simp [hrt3] at h
  rw [hsq3] at h; norm_num at h

/-- At `s = π / 6`, `(cylNegPaperX, cylNegZ (-1 / 2))` has speed squared `5 / 3 ≠ 1`. -/
theorem speed_sq_cylNegPaper_pi_div_six :
    deriv cylNegPaperX (Real.pi / 6) ^ 2 + deriv (cylNegZ (-1 / 2)) (Real.pi / 6) ^ 2 = 5 / 3 ∧
      deriv cylNegPaperX (Real.pi / 6) ^ 2 + deriv (cylNegZ (-1 / 2)) (Real.pi / 6) ^ 2 ≠ 1 := by
  have hp6 := pi_div_six_mem_cylNegHalfDomain
  have hstrip := pi_div_six_strip
  have hsq : deriv cylNegPaperX (Real.pi / 6) ^ 2 +
      deriv (cylNegZ (-1 / 2)) (Real.pi / 6) ^ 2 = 5 / 3 := by
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    rw [deriv_cylNegPaperX hp6, deriv_cylNegZ (-1 / 2) hstrip]
    simp only [show Real.sqrt (-2 * (-1 / 2 : ℝ)) = 1 by norm_num, one_mul, tan_pi_div_six]
    rw [Real.sq_sqrt (by positivity)]
    simp only [div_pow, one_pow, hsq3]; norm_num
  exact ⟨hsq, by rw [hsq]; norm_num⟩

/-- **`K < 0` radicand-sign counterexample**: at `(π / 6, 0) ∈ (-π / 4, π / 4) × ℝ`,
`xzCylindricalSurface cylNegPaperX (cylNegZ (-1 / 2))` has canonical snm-sectional curvature
`-7 / 50 ≠ -1 / 2`. -/
theorem surfaceCanonicalSnmSecCurvature_cylNegPaper_pi_div_six :
    surfaceCanonicalSnmSecCurvature (cylindricalDomain cylNegHalfDomain)
      (xzCylindricalSurface cylNegPaperX (cylNegZ (-1 / 2)))
      (contDiffOn_xzCylindricalSurface contDiffOn_cylNegPaperX contDiffOn_cylNegZ_neg_half)
      (normalCross_xzCylindricalSurface_ne_zero contDiffOn_cylNegPaperX
        contDiffOn_cylNegZ_neg_half fun _ hs ↦ regular_cylNegPaper hs)
      euclid3UnitZ ⟨toLp 2 ![Real.pi / 6, 0], by
        simp only [mem_cylindricalDomain_iff, mem_cylNegHalfDomain_iff, Matrix.cons_val_zero]
        constructor <;> linarith [Real.pi_pos]⟩ = -7 / 50 ∧
    surfaceCanonicalSnmSecCurvature (cylindricalDomain cylNegHalfDomain)
      (xzCylindricalSurface cylNegPaperX (cylNegZ (-1 / 2)))
      (contDiffOn_xzCylindricalSurface contDiffOn_cylNegPaperX contDiffOn_cylNegZ_neg_half)
      (normalCross_xzCylindricalSurface_ne_zero contDiffOn_cylNegPaperX
        contDiffOn_cylNegZ_neg_half fun _ hs ↦ regular_cylNegPaper hs)
      euclid3UnitZ ⟨toLp 2 ![Real.pi / 6, 0], by
        simp only [mem_cylindricalDomain_iff, mem_cylNegHalfDomain_iff, Matrix.cons_val_zero]
        constructor <;> linarith [Real.pi_pos]⟩ ≠ -1 / 2 := by
  have hp6 := pi_div_six_mem_cylNegHalfDomain
  have hstrip := pi_div_six_strip
  have hval : surfaceCanonicalSnmSecCurvature (cylindricalDomain cylNegHalfDomain)
      (xzCylindricalSurface cylNegPaperX (cylNegZ (-1 / 2)))
      (contDiffOn_xzCylindricalSurface contDiffOn_cylNegPaperX contDiffOn_cylNegZ_neg_half)
      (normalCross_xzCylindricalSurface_ne_zero contDiffOn_cylNegPaperX
        contDiffOn_cylNegZ_neg_half fun _ hs ↦ regular_cylNegPaper hs)
      euclid3UnitZ ⟨toLp 2 ![Real.pi / 6, 0], pi_div_six_mem_cylindricalDomain⟩ = -7 / 50 := by
    rw [surfaceCanonicalSnmSecCurvature_xzCylindricalSurface_of_regular contDiffOn_cylNegPaperX
      contDiffOn_cylNegZ_neg_half (fun _ hs ↦ regular_cylNegPaper hs)]
    change (deriv (cylNegZ (-1 / 2)) (Real.pi / 6) ^ 2 /
        (deriv cylNegPaperX (Real.pi / 6) ^ 2 + deriv (cylNegZ (-1 / 2)) (Real.pi / 6) ^ 2) -
      deriv cylNegPaperX (Real.pi / 6) *
        (deriv cylNegPaperX (Real.pi / 6) * deriv (deriv (cylNegZ (-1 / 2))) (Real.pi / 6) -
          deriv (cylNegZ (-1 / 2)) (Real.pi / 6) * deriv (deriv cylNegPaperX) (Real.pi / 6)) /
        (deriv cylNegPaperX (Real.pi / 6) ^ 2 +
          deriv (cylNegZ (-1 / 2)) (Real.pi / 6) ^ 2) ^ 2) / 2 = -7 / 50
    rw [speed_sq_cylNegPaper_pi_div_six.1, deriv_cylNegPaperX hp6,
      deriv_deriv_cylNegPaperX_pi_div_six, deriv_deriv_cylNegZ (by norm_num) hstrip,
      deriv_cylNegZ (-1 / 2) hstrip]
    simp only [show Real.sqrt (-2 * (-1 / 2 : ℝ)) = 1 by norm_num, one_mul, tan_pi_div_six]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hrt43 : Real.sqrt (1 + (1 / Real.sqrt 3) ^ 2) = 2 / Real.sqrt 3 := by
      have h1 : 1 + (1 / Real.sqrt 3) ^ 2 = (2 / Real.sqrt 3) ^ 2 := by
        simp only [div_pow, one_pow, hsq3]; norm_num
      rw [h1, Real.sqrt_sq (by positivity)]
    rw [hrt43]; ring_nf
    simp only [inv_pow, show Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 by ring, hsq3]; norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

end
end Papers.arxiv_2405_12831
end
