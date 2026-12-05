module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgii Oblapenko, Manuel Torrilhon,
   "Entropy-conservative high-order methods for high-enthalpy gas flows", arXiv:2403.16882 (v1),
   https://arxiv.org/abs/2403.16882v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_16882.FluxError
public import Papers.arxiv_2403_16882.Tabulation

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Papers.arxiv_2403_16882.FluxProperties

/-!
# Piecewise-Linear Tabulated Flux Convergence and High-Enthalpy Gas Instantiations

Second-order $O((\Delta T)^2)$ error bounds for uniform piecewise-linear tabulation, convergence of
the concrete tabulated entropy-conservative numerical flux toward the exact entropy-conservative
flux, full-range calorically perfect reduction, and concrete high-enthalpy diatomic gas
instantiations on molecular oxygen flows (`arXiv:2403.16882v1`), proved under standard Lean axioms.

## Main declarations

- **Uniform piecewise-linear $O((\Delta T)^2)$ error analysis**:
  `abs_sub_linearInterp_le_of_deriv2_le`, `eventually_continuousOn_uniformLinearInterp`,
  `uniformLinearInterp_error_le_of_contDiffOn`, `uniformLinearInterp_error_isBigO_of_contDiffOn`,
  `tabulatedECFluxXCons`, `tabulatedECFluxYCons`, `tabulatedECFluxXCons_error_isBigO`,
  `tabulatedECFluxYCons_error_isBigO`, `tabulatedECFluxXCons_energy_error_isBigO`,
  `tabulatedECFluxYCons_energy_error_isBigO`, `tabulatedECFluxXCons_const_cv_eq_chandrashekar`,
  `tabulatedECFluxYCons_const_cv_eq_chandrashekar`.
- **High-enthalpy gas instantiations and intended-domain witnesses**:
  `diatomicInfiniteHarmonic_tabulatedECFlux_isBigO`,
  `oxygenInfiniteHarmonicStateL`, `oxygenInfiniteHarmonicStateR`,
  `oxygenInfiniteHarmonic_states_admissible_and_distinct`,
  `oxygenInfiniteHarmonic_tabulatedECFlux_isBigO`,
  `diatomicCutoffOscillator_tabulatedECFlux_isBigO`,
  `oxygenCutoffAnharmonicStateL`, `oxygenCutoffAnharmonicStateR`,
  `oxygenCutoffAnharmonic_states_admissible_and_distinct`,
  `oxygenCutoffAnharmonic_tabulatedECFlux_isBigO`.

## Source correspondence

Corresponds to `sn-article.tex` (`arXiv:2403.16882v1`):
- Section 3.2, Section 3.3 (Remark 1, Theorem 3, lines 435–471), and
  Section 4.1.2 (`\label{fig:flux_error_iho}`, lines 685–702) together with Section 2.1: concrete
  $O((\Delta T)^2)$ convergence and full-range calorically perfect reduction of the uniform
  piecewise-linear tabulated flux on rigid-rotor diatomic gases with infinite harmonic oscillator
  and cut-off anharmonic oscillator vibrational models, instantiated on molecular oxygen supersonic
  flow states.

## Formalization Notes

None.
-/

public section

open Asymptotics Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2403_16882

noncomputable section

/-! ### 1. Uniform Piecewise-Linear $O((\Delta T)^2)$ Bound and Tabulated Flux Convergence -/

private lemma tempCell_mem_Icc {Tmin ΔT T : ℝ} (hΔT : 0 < ΔT) (hT : Tmin ≤ T) :
    T ∈ Icc (tempGridNode Tmin ΔT (tempCellIndex Tmin ΔT T))
      (tempGridNode Tmin ΔT (tempCellIndex Tmin ΔT T + 1)) :=
  have hspec := tempCellIndex_spec hΔT hT
  ⟨hspec.1, hspec.2.le⟩

/-- For every positive grid spacing $\Delta T > 0$, the uniform piecewise-linear interpolant is
eventually continuous on $[T_{\min}, T_{\max}]$ as $\Delta T \to 0^+$. -/
theorem eventually_continuousOn_uniformLinearInterp (f : ℝ → ℝ) (Tmin Tmax : ℝ) :
    ∀ᶠ ΔT in 𝓝[>] 0, ContinuousOn (uniformLinearInterp f Tmin ΔT) (Icc Tmin Tmax) := by
  filter_upwards [self_mem_nhdsWithin] with ΔT hΔT
  exact continuousOn_uniformLinearInterp f (mem_Ioi.mp hΔT) (Icc Tmin Tmax)

private lemma abs_sub_le_mul_of_deriv_le {a b M : ℝ} {g : ℝ → ℝ}
    (hg_diff : ∀ x ∈ Icc a b, DifferentiableAt ℝ g x)
    (hg_le : ∀ x ∈ Icc a b, |deriv g x| ≤ M) {u v : ℝ}
    (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) :
    |g u - g v| ≤ M * |u - v| := by
  have aux : ∀ {x y : ℝ}, x ∈ Icc a b → y ∈ Icc a b → x < y → |g y - g x| ≤ M * (y - x) := by
    intro x y hx hy hxy
    have hsub : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
    have hcont : ContinuousOn g (Icc x y) :=
      fun z hz ↦ (hg_diff z (hsub hz)).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ g (Ioo x y) :=
      fun z hz ↦ (hg_diff z (hsub (Ioo_subset_Icc_self hz))).differentiableWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope g hxy hcont hdiff
    have hpos : 0 < y - x := sub_pos.mpr hxy
    have hc_le : |deriv g c| ≤ M := hg_le c (hsub (Ioo_subset_Icc_self hc))
    rw [hslope, abs_div, abs_of_pos hpos, div_le_iff₀ hpos] at hc_le
    exact hc_le
  rcases lt_trichotomy u v with hlt | rfl | hgt
  · rw [abs_sub_comm, abs_sub_comm u v, abs_of_pos (sub_pos.mpr hlt)]
    exact aux hu hv hlt
  · simp
  · rw [abs_of_pos (sub_pos.mpr hgt)]
    exact aux hv hu hgt

/-- Sharp single-cell linear interpolation error bound
$|f(T) - L_{[a,b]} f(T)| \le \frac{1}{2} M_2 (b - a)^2$ on $[a, b]$ under a uniform bound
$|f''| \le M_2$. -/
theorem abs_sub_linearInterp_le_of_deriv2_le {a b M₂ : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hf : ∀ x ∈ Icc a b, DifferentiableAt ℝ f x)
    (hdf : ∀ x ∈ Icc a b, DifferentiableAt ℝ (deriv f) x)
    (hM₂ : ∀ x ∈ Icc a b, |deriv (deriv f) x| ≤ M₂)
    {T : ℝ} (hT : T ∈ Icc a b) :
    |f T - (f a + (f b - f a) * ((T - a) / (b - a)))| ≤ (M₂ / 2) * (b - a) ^ 2 := by
  have hM₂_nonneg : 0 ≤ M₂ :=
    (abs_nonneg _).trans (hM₂ a (left_mem_Icc.mpr hab.le))
  have hf_cont : ContinuousOn f (Icc a b) :=
    fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt
  have hf_diffOn : DifferentiableOn ℝ f (Ioo a b) :=
    fun x hx ↦ (hf x (Ioo_subset_Icc_self hx)).differentiableWithinAt
  obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope f hab hf_cont hf_diffOn
  have hξ_Icc : ξ ∈ Icc a b := Ioo_subset_Icc_self hξ
  let g : ℝ → ℝ := fun τ ↦ f τ - (f a + (f b - f a) * ((τ - a) / (b - a)))
  have hg_a : g a = 0 := by simp [g]
  have hg_b : g b = 0 := by
    dsimp only [g]
    rw [div_self (sub_ne_zero.mpr hab.ne'), mul_one, add_sub_cancel, sub_self]
  have hg_hasDeriv : ∀ τ ∈ Icc a b, HasDerivAt g (deriv f τ - deriv f ξ) τ := by
    intro τ hτ
    have hlin : HasDerivAt (fun s : ℝ ↦ f a + (f b - f a) * ((s - a) / (b - a)))
        ((f b - f a) / (b - a)) τ := by
      have h1 : HasDerivAt (fun s : ℝ ↦ s - a) 1 τ := (hasDerivAt_id τ).sub_const a
      have h2 : HasDerivAt (fun s : ℝ ↦ (s - a) / (b - a)) (1 / (b - a)) τ :=
        h1.div_const (b - a)
      have h3 := (h2.const_mul (f b - f a)).const_add (f a)
      refine h3.congr_deriv ?_
      ring
    rw [hslope]
    exact (hf τ hτ).hasDerivAt.sub hlin
  have hg_diff : ∀ τ ∈ Icc a b, DifferentiableAt ℝ g τ :=
    fun τ hτ ↦ (hg_hasDeriv τ hτ).differentiableAt
  have hg_deriv_le : ∀ τ ∈ Icc a b, |deriv g τ| ≤ M₂ * (b - a) := by
    intro τ hτ
    rw [(hg_hasDeriv τ hτ).deriv]
    have hstep := abs_sub_le_mul_of_deriv_le hdf hM₂ hτ hξ_Icc
    have hdist : |τ - ξ| ≤ b - a := by
      rw [abs_le]
      constructor <;> linarith [hτ.1, hτ.2, hξ.1, hξ.2]
    exact hstep.trans (mul_le_mul_of_nonneg_left hdist hM₂_nonneg)
  by_cases hmid : T ≤ (a + b) / 2
  · have hstep := abs_sub_le_mul_of_deriv_le hg_diff hg_deriv_le hT (left_mem_Icc.mpr hab.le)
    rw [hg_a, sub_zero, abs_of_nonneg (sub_nonneg.mpr hT.1)] at hstep
    have hlen : T - a ≤ (b - a) / 2 := by linarith
    calc |g T| ≤ M₂ * (b - a) * (T - a) := hstep
      _ ≤ M₂ * (b - a) * ((b - a) / 2) :=
          mul_le_mul_of_nonneg_left hlen (mul_nonneg hM₂_nonneg (sub_pos.mpr hab).le)
      _ = (M₂ / 2) * (b - a) ^ 2 := by ring
  · push Not at hmid
    have hstep := abs_sub_le_mul_of_deriv_le hg_diff hg_deriv_le (right_mem_Icc.mpr hab.le) hT
    rw [hg_b, zero_sub, abs_neg, abs_of_nonneg (sub_nonneg.mpr hT.2)] at hstep
    have hlen : b - T ≤ (b - a) / 2 := by linarith
    calc |g T| ≤ M₂ * (b - a) * (b - T) := hstep
      _ ≤ M₂ * (b - a) * ((b - a) / 2) :=
          mul_le_mul_of_nonneg_left hlen (mul_nonneg hM₂_nonneg (sub_pos.mpr hab).le)
      _ = (M₂ / 2) * (b - a) ^ 2 := by ring

/-- Uniform $O((\Delta T)^2)$ error bound on $[T_{\min}, T_{\max}]$ for the uniform
piecewise-linear interpolant of any function $f \in C^2((0, \infty))$ with $0 < T_{\min}$. -/
theorem uniformLinearInterp_error_le_of_contDiffOn {Tmin Tmax : ℝ} (hTmin : 0 < Tmin)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Ioi 0)) :
    ∃ C, ∀ᶠ ΔT in 𝓝[>] 0, ∀ T ∈ Icc Tmin Tmax,
      |f T - uniformLinearInterp f Tmin ΔT T| ≤ C * ΔT ^ 2 := by
  have hdf1 : ContDiffOn ℝ 1 (deriv f) (Ioi 0) :=
    hf.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hdf2 : ContDiffOn ℝ 0 (deriv (deriv f)) (Ioi 0) :=
    hdf1.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hcont2 : ContinuousOn (deriv (deriv f)) (Icc Tmin (max Tmin Tmax + 1)) :=
    hdf2.continuousOn.mono (fun x hx ↦ lt_of_lt_of_le hTmin hx.1)
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont2
  refine ⟨max M₂ 0 / 2, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT one_pos] with ΔT hΔT T hT
  have hΔT_pos : 0 < ΔT := hΔT.1
  have hΔT_lt : ΔT < 1 := hΔT.2
  set N := tempCellIndex Tmin ΔT T
  set TN := tempGridNode Tmin ΔT N
  set TNext := tempGridNode Tmin ΔT (N + 1)
  have hmem_cell : T ∈ Icc TN TNext := tempCell_mem_Icc hΔT_pos hT.1
  have hTN_ge : Tmin ≤ TN := le_tempGridNode hΔT_pos.le N
  have hTNext_le : TNext ≤ max Tmin Tmax + 1 := by
    have hstep : TNext = TN + ΔT := tempGridNode_succ Tmin ΔT N
    linarith [hmem_cell.1, hT.2, le_max_right Tmin Tmax]
  have hcell_sub_Icc : Icc TN TNext ⊆ Icc Tmin (max Tmin Tmax + 1) :=
    Icc_subset_Icc hTN_ge hTNext_le
  have hcell_sub_Ioi : Icc TN TNext ⊆ Ioi 0 :=
    fun x hx ↦ lt_of_lt_of_le hTmin (hcell_sub_Icc hx).1
  have hf_diff : ∀ x ∈ Icc TN TNext, DifferentiableAt ℝ f x := fun x hx ↦
    (hf.differentiableOn (by norm_num) x (hcell_sub_Ioi hx)).differentiableAt
      (Ioi_mem_nhds (hcell_sub_Ioi hx))
  have hdf_diff : ∀ x ∈ Icc TN TNext, DifferentiableAt ℝ (deriv f) x := fun x hx ↦
    (hdf1.differentiableOn one_ne_zero x (hcell_sub_Ioi hx)).differentiableAt
      (Ioi_mem_nhds (hcell_sub_Ioi hx))
  have hM₂_cell : ∀ x ∈ Icc TN TNext, |deriv (deriv f) x| ≤ max M₂ 0 := fun x hx ↦ by
    rw [← Real.norm_eq_abs]
    exact (hM₂ x (hcell_sub_Icc hx)).trans (le_max_left M₂ 0)
  have hstep_len : TNext - TN = ΔT := by
    rw [show TNext = TN + ΔT from tempGridNode_succ Tmin ΔT N]
    ring
  have hcell_lt : TN < TNext := by linarith
  rw [uniformLinearInterp_eq_on_cell f hΔT_pos hmem_cell]
  have herr := abs_sub_linearInterp_le_of_deriv2_le hcell_lt hf_diff hdf_diff hM₂_cell hmem_cell
  simpa only [hstep_len] using herr

/-- Pointwise $O((\Delta T)^2)$ asymptotic bound at each $T \in [T_{\min}, T_{\max}]$ for
`uniformLinearInterp` applied to $f \in C^2((0, \infty))$. -/
theorem uniformLinearInterp_error_isBigO_of_contDiffOn {Tmin Tmax : ℝ} (hTmin : 0 < Tmin)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Ioi 0)) {T : ℝ} (hT : T ∈ Icc Tmin Tmax) :
    (fun ΔT ↦ f T - uniformLinearInterp f Tmin ΔT T) =O[𝓝[>] 0] (fun ΔT : ℝ ↦ ΔT ^ 2) := by
  obtain ⟨C, hC⟩ := uniformLinearInterp_error_le_of_contDiffOn (Tmax := Tmax) hTmin hf
  rw [Asymptotics.isBigO_iff]
  refine ⟨|C|, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hC] with ΔT hΔT herr
  have hΔT_pos : 0 < ΔT := mem_Ioi.mp hΔT
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hΔT_pos 2)]
  exact (herr T hT).trans
    (mul_le_mul_of_nonneg_right (le_abs_self C) (pow_pos hΔT_pos 2).le)

/-- Concrete conservative numerical flux in the $x$ direction evaluated using uniform
piecewise-linear tabulation of $\varepsilon_{\mathrm{int}}$ and $c_v$ together with closed-form
`tabulatedEntropy` on $[T_{\min}, T_{\max}]$. -/
def tabulatedECFluxXCons (k m : ℝ) (εInt cv : ℝ → ℝ) (Tmin Tmax ΔT : ℝ)
    (uL uR : Fin 4 → ℝ) : Fin 4 → ℝ :=
  exactECFluxXCons k m (uniformLinearInterp εInt Tmin ΔT) (tabulatedEntropy cv Tmin ΔT)
    (uniformLinearInterp cv Tmin ΔT)
    (Function.invFunOn (uniformLinearInterp εInt Tmin ΔT) (Icc Tmin Tmax)) uL uR

theorem tabulatedECFluxXCons_def (k m : ℝ) (εInt cv : ℝ → ℝ) (Tmin Tmax ΔT : ℝ) :
    tabulatedECFluxXCons k m εInt cv Tmin Tmax ΔT =
      exactECFluxXCons k m (uniformLinearInterp εInt Tmin ΔT) (tabulatedEntropy cv Tmin ΔT)
        (uniformLinearInterp cv Tmin ΔT)
        (Function.invFunOn (uniformLinearInterp εInt Tmin ΔT) (Icc Tmin Tmax)) := by rfl

@[simp, grind =] theorem tabulatedECFluxXCons_apply (k m : ℝ) (εInt cv : ℝ → ℝ)
    (Tmin Tmax ΔT : ℝ) (uL uR : Fin 4 → ℝ) :
    tabulatedECFluxXCons k m εInt cv Tmin Tmax ΔT uL uR =
      exactECFluxXCons k m (uniformLinearInterp εInt Tmin ΔT) (tabulatedEntropy cv Tmin ΔT)
        (uniformLinearInterp cv Tmin ΔT)
        (Function.invFunOn (uniformLinearInterp εInt Tmin ΔT) (Icc Tmin Tmax)) uL uR := by rfl

/-- Concrete conservative numerical flux in the $y$ direction evaluated using uniform
piecewise-linear tabulation of $\varepsilon_{\mathrm{int}}$ and $c_v$ together with closed-form
`tabulatedEntropy` on $[T_{\min}, T_{\max}]$. -/
def tabulatedECFluxYCons (k m : ℝ) (εInt cv : ℝ → ℝ) (Tmin Tmax ΔT : ℝ)
    (uL uR : Fin 4 → ℝ) : Fin 4 → ℝ :=
  exactECFluxYCons k m (uniformLinearInterp εInt Tmin ΔT) (tabulatedEntropy cv Tmin ΔT)
    (uniformLinearInterp cv Tmin ΔT)
    (Function.invFunOn (uniformLinearInterp εInt Tmin ΔT) (Icc Tmin Tmax)) uL uR

theorem tabulatedECFluxYCons_def (k m : ℝ) (εInt cv : ℝ → ℝ) (Tmin Tmax ΔT : ℝ) :
    tabulatedECFluxYCons k m εInt cv Tmin Tmax ΔT =
      exactECFluxYCons k m (uniformLinearInterp εInt Tmin ΔT) (tabulatedEntropy cv Tmin ΔT)
        (uniformLinearInterp cv Tmin ΔT)
        (Function.invFunOn (uniformLinearInterp εInt Tmin ΔT) (Icc Tmin Tmax)) := by rfl

@[simp, grind =] theorem tabulatedECFluxYCons_apply (k m : ℝ) (εInt cv : ℝ → ℝ)
    (Tmin Tmax ΔT : ℝ) (uL uR : Fin 4 → ℝ) :
    tabulatedECFluxYCons k m εInt cv Tmin Tmax ΔT uL uR =
      exactECFluxYCons k m (uniformLinearInterp εInt Tmin ΔT) (tabulatedEntropy cv Tmin ΔT)
        (uniformLinearInterp cv Tmin ΔT)
        (Function.invFunOn (uniformLinearInterp εInt Tmin ΔT) (Icc Tmin Tmax)) uL uR := by rfl

private lemma entropySlope_congr_at {η₁ η₂ cv : ℝ → ℝ} {TL TR : ℝ}
    (hL : η₁ TL = η₂ TL) (hR : η₁ TR = η₂ TR) :
    entropySlope η₁ cv TL TR = entropySlope η₂ cv TL TR := by
  rw [entropySlope_apply, entropySlope_apply, dividedDiff_apply, dividedDiff_apply, hL, hR]

/-- Second-order $O((\Delta T)^2)$ convergence of the concrete uniform-grid tabulated conservative
flux `tabulatedECFluxXCons` toward `exactECFluxXCons` for $C^2$ closures on $(0, \infty)$. -/
theorem tabulatedECFluxXCons_error_isBigO (k m : ℝ) {Tmin Tmax A : ℝ}
    (hTmin : 0 < Tmin) (hTmax : Tmin < Tmax) (hA : 0 < A) {εInt cv : ℝ → ℝ}
    (hε_smooth : ContDiffOn ℝ 2 εInt (Ioi 0)) (hcv_smooth : ContDiffOn ℝ 2 cv (Ioi 0))
    (hderiv : ∀ T ∈ Icc Tmin Tmax, HasDerivAt εInt (cv T) T)
    (hcv_low : ∀ T ∈ Icc Tmin Tmax, A ≤ cv T) {uL uR : Fin 4 → ℝ}
    (huL : uL ∈ admissibleConsSet (εInt Tmin) (εInt Tmax))
    (huR : uR ∈ admissibleConsSet (εInt Tmin) (εInt Tmax)) :
    (fun ΔT ↦ tabulatedECFluxXCons k m εInt cv Tmin Tmax ΔT uL uR -
      exactECFluxXCons k m εInt (entropyIntegral cv Tmin) cv
        (Function.invFunOn εInt (Icc Tmin Tmax)) uL uR)
      =O[𝓝[>] 0] (fun ΔT : ℝ ↦ ΔT ^ 2) := by
  have hε_cont := eventually_continuousOn_uniformLinearInterp εInt Tmin Tmax
  have hcv_cont := eventually_continuousOn_uniformLinearInterp cv Tmin Tmax
  have hε_err := uniformLinearInterp_error_le_of_contDiffOn (Tmax := Tmax) hTmin hε_smooth
  have hcv_err := uniformLinearInterp_error_le_of_contDiffOn (Tmax := Tmax) hTmin hcv_smooth
  have hhn : 1 ≤ 2 := by norm_num
  have hmain := ecFluxXCons_interp_error_isBigO k m hTmin hTmax hA hhn hderiv hcv_low
    hε_cont hcv_cont hε_err hcv_err huL huR
  obtain ⟨hmemL, _⟩ := invFunOn_interp_solver_props hTmax hA hhn hderiv hcv_low hε_cont hε_err huL
  obtain ⟨hmemR, _⟩ := invFunOn_interp_solver_props hTmax hA hhn hderiv hcv_low hε_cont hε_err huR
  refine hmain.congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin, hmemL, hmemR] with ΔT hΔT hTL hTR
  have hΔT_pos : 0 < ΔT := mem_Ioi.mp hΔT
  refine congrArg (· - _) (fin4_ext ?_ ?_ ?_ ?_)
  · simp only [tabulatedECFluxXCons_apply, exactECFluxXCons_apply, ecFluxXCons_zero]
  · simp only [tabulatedECFluxXCons_apply, exactECFluxXCons_apply, ecFluxXCons_one]
  · simp only [tabulatedECFluxXCons_apply, exactECFluxXCons_apply, ecFluxXCons_two]
  · simp only [tabulatedECFluxXCons_apply, exactECFluxXCons_apply, ecFluxXCons_three]
    rw [entropySlope_congr_at
      (tabulatedEntropy_eq_entropyIntegral cv hTmin hΔT_pos hTL.1).symm
      (tabulatedEntropy_eq_entropyIntegral cv hTmin hΔT_pos hTR.1).symm]

/-- Second-order $O((\Delta T)^2)$ convergence of the concrete uniform-grid tabulated conservative
flux `tabulatedECFluxYCons` toward `exactECFluxYCons` for $C^2$ closures on $(0, \infty)$. -/
theorem tabulatedECFluxYCons_error_isBigO (k m : ℝ) {Tmin Tmax A : ℝ}
    (hTmin : 0 < Tmin) (hTmax : Tmin < Tmax) (hA : 0 < A) {εInt cv : ℝ → ℝ}
    (hε_smooth : ContDiffOn ℝ 2 εInt (Ioi 0)) (hcv_smooth : ContDiffOn ℝ 2 cv (Ioi 0))
    (hderiv : ∀ T ∈ Icc Tmin Tmax, HasDerivAt εInt (cv T) T)
    (hcv_low : ∀ T ∈ Icc Tmin Tmax, A ≤ cv T) {uL uR : Fin 4 → ℝ}
    (huL : uL ∈ admissibleConsSet (εInt Tmin) (εInt Tmax))
    (huR : uR ∈ admissibleConsSet (εInt Tmin) (εInt Tmax)) :
    (fun ΔT ↦ tabulatedECFluxYCons k m εInt cv Tmin Tmax ΔT uL uR -
      exactECFluxYCons k m εInt (entropyIntegral cv Tmin) cv
        (Function.invFunOn εInt (Icc Tmin Tmax)) uL uR)
      =O[𝓝[>] 0] (fun ΔT : ℝ ↦ ΔT ^ 2) := by
  have hε_cont := eventually_continuousOn_uniformLinearInterp εInt Tmin Tmax
  have hcv_cont := eventually_continuousOn_uniformLinearInterp cv Tmin Tmax
  have hε_err := uniformLinearInterp_error_le_of_contDiffOn (Tmax := Tmax) hTmin hε_smooth
  have hcv_err := uniformLinearInterp_error_le_of_contDiffOn (Tmax := Tmax) hTmin hcv_smooth
  have hhn : 1 ≤ 2 := by norm_num
  have hmain := ecFluxYCons_interp_error_isBigO k m hTmin hTmax hA hhn hderiv hcv_low
    hε_cont hcv_cont hε_err hcv_err huL huR
  obtain ⟨hmemL, _⟩ := invFunOn_interp_solver_props hTmax hA hhn hderiv hcv_low hε_cont hε_err huL
  obtain ⟨hmemR, _⟩ := invFunOn_interp_solver_props hTmax hA hhn hderiv hcv_low hε_cont hε_err huR
  refine hmain.congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin, hmemL, hmemR] with ΔT hΔT hTL hTR
  have hΔT_pos : 0 < ΔT := mem_Ioi.mp hΔT
  refine congrArg (· - _) (fin4_ext ?_ ?_ ?_ ?_)
  · simp only [tabulatedECFluxYCons_apply, exactECFluxYCons_apply, ecFluxYCons_zero]
  · simp only [tabulatedECFluxYCons_apply, exactECFluxYCons_apply, ecFluxYCons_one]
  · simp only [tabulatedECFluxYCons_apply, exactECFluxYCons_apply, ecFluxYCons_two]
  · simp only [tabulatedECFluxYCons_apply, exactECFluxYCons_apply, ecFluxYCons_three]
    rw [entropySlope_congr_at
      (tabulatedEntropy_eq_entropyIntegral cv hTmin hΔT_pos hTL.1).symm
      (tabulatedEntropy_eq_entropyIntegral cv hTmin hΔT_pos hTR.1).symm]

/-- Second-order $O((\Delta T)^2)$ convergence of the energy component of `tabulatedECFluxXCons`. -/
theorem tabulatedECFluxXCons_energy_error_isBigO (k m : ℝ) {Tmin Tmax A : ℝ}
    (hTmin : 0 < Tmin) (hTmax : Tmin < Tmax) (hA : 0 < A) {εInt cv : ℝ → ℝ}
    (hε_smooth : ContDiffOn ℝ 2 εInt (Ioi 0)) (hcv_smooth : ContDiffOn ℝ 2 cv (Ioi 0))
    (hderiv : ∀ T ∈ Icc Tmin Tmax, HasDerivAt εInt (cv T) T)
    (hcv_low : ∀ T ∈ Icc Tmin Tmax, A ≤ cv T) {uL uR : Fin 4 → ℝ}
    (huL : uL ∈ admissibleConsSet (εInt Tmin) (εInt Tmax))
    (huR : uR ∈ admissibleConsSet (εInt Tmin) (εInt Tmax)) :
    (fun ΔT ↦ tabulatedECFluxXCons k m εInt cv Tmin Tmax ΔT uL uR 3 -
      exactECFluxXCons k m εInt (entropyIntegral cv Tmin) cv
        (Function.invFunOn εInt (Icc Tmin Tmax)) uL uR 3)
      =O[𝓝[>] 0] (fun ΔT : ℝ ↦ ΔT ^ 2) :=
  (Asymptotics.isBigO_pi.mp (tabulatedECFluxXCons_error_isBigO k m hTmin hTmax hA hε_smooth
    hcv_smooth hderiv hcv_low huL huR)) 3

/-- Second-order $O((\Delta T)^2)$ convergence of the energy component of `tabulatedECFluxYCons`. -/
theorem tabulatedECFluxYCons_energy_error_isBigO (k m : ℝ) {Tmin Tmax A : ℝ}
    (hTmin : 0 < Tmin) (hTmax : Tmin < Tmax) (hA : 0 < A) {εInt cv : ℝ → ℝ}
    (hε_smooth : ContDiffOn ℝ 2 εInt (Ioi 0)) (hcv_smooth : ContDiffOn ℝ 2 cv (Ioi 0))
    (hderiv : ∀ T ∈ Icc Tmin Tmax, HasDerivAt εInt (cv T) T)
    (hcv_low : ∀ T ∈ Icc Tmin Tmax, A ≤ cv T) {uL uR : Fin 4 → ℝ}
    (huL : uL ∈ admissibleConsSet (εInt Tmin) (εInt Tmax))
    (huR : uR ∈ admissibleConsSet (εInt Tmin) (εInt Tmax)) :
    (fun ΔT ↦ tabulatedECFluxYCons k m εInt cv Tmin Tmax ΔT uL uR 3 -
      exactECFluxYCons k m εInt (entropyIntegral cv Tmin) cv
        (Function.invFunOn εInt (Icc Tmin Tmax)) uL uR 3)
      =O[𝓝[>] 0] (fun ΔT : ℝ ↦ ΔT ^ 2) :=
  (Asymptotics.isBigO_pi.mp (tabulatedECFluxYCons_error_isBigO k m hTmin hTmax hA hε_smooth
    hcv_smooth hderiv hcv_low huL huR)) 3

private lemma uniformLinearInterp_linear_eq (cv Tmin : ℝ) {ΔT : ℝ} (hΔT : 0 < ΔT) :
    uniformLinearInterp (fun T ↦ cv * T) Tmin ΔT = fun T ↦ cv * T := by
  ext T
  simpa using uniformLinearInterp_affine cv 0 hΔT T

private lemma invFunOn_uniformLinearInterp_linear {cv Tmin Tmax ΔT : ℝ} (hcv : cv ≠ 0)
    (hΔT : 0 < ΔT) {e : ℝ} (hmem : e / cv ∈ Icc Tmin Tmax) :
    Function.invFunOn (uniformLinearInterp (fun T ↦ cv * T) Tmin ΔT) (Icc Tmin Tmax) e =
      e / cv := by
  rw [uniformLinearInterp_linear_eq cv Tmin hΔT]
  have hex : ∃ T ∈ Icc Tmin Tmax, cv * T = e := ⟨e / cv, hmem, mul_div_cancel₀ e hcv⟩
  exact mul_left_cancel₀ hcv ((Function.invFunOn_eq hex).trans (mul_div_cancel₀ e hcv).symm)

/-- Calorically perfect exactness in the $x$ direction for `tabulatedECFluxXCons` across the
full temperature interval $[T_{\min}, T_{\max}]$ (including equal left and right states): when
$c_v > 0$ is constant and $\varepsilon_{\mathrm{int}}(T) = c_v T$, `tabulatedECFluxXCons`
coincides identically with `chandrashekarEulerFluxFin ((cv + k / m) / cv) 0 qL qR` for every step
size $\Delta T > 0$. -/
theorem tabulatedECFluxXCons_const_cv_eq_chandrashekar {k m cv Tmin Tmax ΔT : ℝ}
    (hk : 0 < k) (hm : 0 < m) (hcv : 0 < cv) (hTmin : 0 < Tmin) (hΔT : 0 < ΔT)
    {qL qR : Fin 4 → ℝ}
    (hqL : qL ∈ CompressibleEuler.consToFin '' CompressibleEuler.eulerAdmissibleSet 2)
    (hqR : qR ∈ CompressibleEuler.consToFin '' CompressibleEuler.eulerAdmissibleSet 2)
    (hTL : consSpecificInternalEnergy qL / cv ∈ Icc Tmin Tmax)
    (hTR : consSpecificInternalEnergy qR / cv ∈ Icc Tmin Tmax) :
    tabulatedECFluxXCons k m (fun T ↦ cv * T) (fun _ ↦ cv) Tmin Tmax ΔT qL qR =
      NumericalAnalysis.SummationByParts.chandrashekarEulerFluxFin
        ((cv + k / m) / cv) 0 qL qR := by
  have hL := invFunOn_uniformLinearInterp_linear hcv.ne' hΔT hTL
  have hR := invFunOn_uniformLinearInterp_linear hcv.ne' hΔT hTR
  have hηL : tabulatedEntropy (fun _ ↦ cv) Tmin ΔT (consSpecificInternalEnergy qL / cv) =
      entropyIntegral (fun _ ↦ cv) Tmin (consSpecificInternalEnergy qL / cv) := by
    rw [tabulatedEntropy_eq_entropyIntegral (fun _ ↦ cv) hTmin hΔT hTL.1,
      uniformLinearInterp_const_fn]
  have hηR : tabulatedEntropy (fun _ ↦ cv) Tmin ΔT (consSpecificInternalEnergy qR / cv) =
      entropyIntegral (fun _ ↦ cv) Tmin (consSpecificInternalEnergy qR / cv) := by
    rw [tabulatedEntropy_eq_entropyIntegral (fun _ ↦ cv) hTmin hΔT hTR.1,
      uniformLinearInterp_const_fn]
  have heq : tabulatedECFluxXCons k m (fun T ↦ cv * T) (fun _ ↦ cv) Tmin Tmax ΔT qL qR =
      exactECFluxXCons k m (fun T ↦ cv * T) (entropyIntegral (fun _ ↦ cv) Tmin) (fun _ ↦ cv)
        (fun e ↦ e / cv) qL qR := by
    refine fin4_ext ?_ ?_ ?_ ?_
    · simp only [tabulatedECFluxXCons_apply, exactECFluxXCons_apply, ecFluxXCons_zero]
    · simp only [tabulatedECFluxXCons_apply, exactECFluxXCons_apply, ecFluxXCons_one, hL, hR]
    · simp only [tabulatedECFluxXCons_apply, exactECFluxXCons_apply, ecFluxXCons_two]
    · simp only [tabulatedECFluxXCons_apply, exactECFluxXCons_apply, ecFluxXCons_three]
      rw [hL, hR, uniformLinearInterp_linear_eq cv Tmin hΔT,
        uniformLinearInterp_const_fn cv Tmin ΔT]
      exact congrArg (ecEnergyFlux _ _ _ _ _ _ _ _ _ _ _ · _) (entropySlope_congr_at hηL hηR)
  rw [heq]
  exact exactECFluxXCons_const_cv_eq_chandrashekarEulerFluxFin hk hm hcv hTmin hqL hqR

/-- Calorically perfect exactness in the $y$ direction for `tabulatedECFluxYCons` across the
full temperature interval $[T_{\min}, T_{\max}]$ (including equal left and right states): when
$c_v > 0$ is constant and $\varepsilon_{\mathrm{int}}(T) = c_v T$, `tabulatedECFluxYCons`
coincides identically with `chandrashekarEulerFluxFin ((cv + k / m) / cv) 1 qL qR` for every step
size $\Delta T > 0$. -/
theorem tabulatedECFluxYCons_const_cv_eq_chandrashekar {k m cv Tmin Tmax ΔT : ℝ}
    (hk : 0 < k) (hm : 0 < m) (hcv : 0 < cv) (hTmin : 0 < Tmin) (hΔT : 0 < ΔT)
    {qL qR : Fin 4 → ℝ}
    (hqL : qL ∈ CompressibleEuler.consToFin '' CompressibleEuler.eulerAdmissibleSet 2)
    (hqR : qR ∈ CompressibleEuler.consToFin '' CompressibleEuler.eulerAdmissibleSet 2)
    (hTL : consSpecificInternalEnergy qL / cv ∈ Icc Tmin Tmax)
    (hTR : consSpecificInternalEnergy qR / cv ∈ Icc Tmin Tmax) :
    tabulatedECFluxYCons k m (fun T ↦ cv * T) (fun _ ↦ cv) Tmin Tmax ΔT qL qR =
      NumericalAnalysis.SummationByParts.chandrashekarEulerFluxFin
        ((cv + k / m) / cv) 1 qL qR := by
  have hL := invFunOn_uniformLinearInterp_linear hcv.ne' hΔT hTL
  have hR := invFunOn_uniformLinearInterp_linear hcv.ne' hΔT hTR
  have hηL : tabulatedEntropy (fun _ ↦ cv) Tmin ΔT (consSpecificInternalEnergy qL / cv) =
      entropyIntegral (fun _ ↦ cv) Tmin (consSpecificInternalEnergy qL / cv) := by
    rw [tabulatedEntropy_eq_entropyIntegral (fun _ ↦ cv) hTmin hΔT hTL.1,
      uniformLinearInterp_const_fn]
  have hηR : tabulatedEntropy (fun _ ↦ cv) Tmin ΔT (consSpecificInternalEnergy qR / cv) =
      entropyIntegral (fun _ ↦ cv) Tmin (consSpecificInternalEnergy qR / cv) := by
    rw [tabulatedEntropy_eq_entropyIntegral (fun _ ↦ cv) hTmin hΔT hTR.1,
      uniformLinearInterp_const_fn]
  have heq : tabulatedECFluxYCons k m (fun T ↦ cv * T) (fun _ ↦ cv) Tmin Tmax ΔT qL qR =
      exactECFluxYCons k m (fun T ↦ cv * T) (entropyIntegral (fun _ ↦ cv) Tmin) (fun _ ↦ cv)
        (fun e ↦ e / cv) qL qR := by
    refine fin4_ext ?_ ?_ ?_ ?_
    · simp only [tabulatedECFluxYCons_apply, exactECFluxYCons_apply, ecFluxYCons_zero]
    · simp only [tabulatedECFluxYCons_apply, exactECFluxYCons_apply, ecFluxYCons_one]
    · simp only [tabulatedECFluxYCons_apply, exactECFluxYCons_apply, ecFluxYCons_two, hL, hR]
    · simp only [tabulatedECFluxYCons_apply, exactECFluxYCons_apply, ecFluxYCons_three]
      rw [hL, hR, uniformLinearInterp_linear_eq cv Tmin hΔT,
        uniformLinearInterp_const_fn cv Tmin ΔT]
      exact congrArg (ecEnergyFlux _ _ _ _ _ _ _ _ _ _ _ · _) (entropySlope_congr_at hηL hηR)
  rw [heq]
  exact exactECFluxYCons_const_cv_eq_chandrashekarEulerFluxFin hk hm hcv hTmin hqL hqR

/-! ### 2. High-Enthalpy Gas Instantiations and Intended-Domain Witnesses -/

private lemma contDiffOn_diatomicInternalEnergy (k m : ℝ) {εVibr : ℝ → ℝ}
    (hVibr : ContDiffOn ℝ 2 εVibr (Ioi 0)) :
    ContDiffOn ℝ 2 (diatomicInternalEnergy k m εVibr) (Ioi 0) := by
  have hEq : diatomicInternalEnergy k m εVibr = fun T ↦ (5 / 2) * (k / m) * T + εVibr T := by
    ext T
    exact diatomicInternalEnergy_eq k m εVibr T
  rw [hEq]
  exact (contDiffOn_const.mul contDiffOn_id).add hVibr

private lemma contDiffOn_diatomicSpecificHeat (k m : ℝ) {cvVibr : ℝ → ℝ}
    (hcvVibr : ContDiffOn ℝ 2 cvVibr (Ioi 0)) :
    ContDiffOn ℝ 2 (diatomicSpecificHeat k m cvVibr) (Ioi 0) := by
  rw [diatomicSpecificHeat_def]
  exact contDiffOn_const.add hcvVibr

/-- Unconditional $O((\Delta T)^2)$ convergence of both `tabulatedECFluxXCons` and
`tabulatedECFluxYCons` for a rigid-rotor diatomic gas closed by the infinite harmonic oscillator
vibrational model. -/
theorem diatomicInfiniteHarmonic_tabulatedECFlux_isBigO {k m θv Tmin Tmax : ℝ}
    (hk : 0 < k) (hm : 0 < m) (hθ : 0 < θv) (hTmin : 0 < Tmin) (hTmax : Tmin < Tmax)
    {uL uR : Fin 4 → ℝ}
    (huL : uL ∈ admissibleConsSet
      (diatomicInternalEnergy k m (infiniteHarmonicEnergy k m θv) Tmin)
      (diatomicInternalEnergy k m (infiniteHarmonicEnergy k m θv) Tmax))
    (huR : uR ∈ admissibleConsSet
      (diatomicInternalEnergy k m (infiniteHarmonicEnergy k m θv) Tmin)
      (diatomicInternalEnergy k m (infiniteHarmonicEnergy k m θv) Tmax)) :
    let εInt := diatomicInternalEnergy k m (infiniteHarmonicEnergy k m θv)
    let cv := diatomicSpecificHeat k m (infiniteHarmonicSpecificHeat k m θv)
    ((fun ΔT ↦ tabulatedECFluxXCons k m εInt cv Tmin Tmax ΔT uL uR -
        exactECFluxXCons k m εInt (entropyIntegral cv Tmin) cv
          (Function.invFunOn εInt (Icc Tmin Tmax)) uL uR)
        =O[𝓝[>] 0] (fun ΔT : ℝ ↦ ΔT ^ 2)) ∧
      ((fun ΔT ↦ tabulatedECFluxYCons k m εInt cv Tmin Tmax ΔT uL uR -
        exactECFluxYCons k m εInt (entropyIntegral cv Tmin) cv
          (Function.invFunOn εInt (Icc Tmin Tmax)) uL uR)
        =O[𝓝[>] 0] (fun ΔT : ℝ ↦ ΔT ^ 2)) := by
  have hA : 0 < (5 / 2 : ℝ) * (k / m) := mul_pos (by norm_num) (div_pos hk hm)
  have hε_smooth := contDiffOn_diatomicInternalEnergy k m
    (contDiffOn_infiniteHarmonicEnergy k m hθ)
  have hcv_smooth := contDiffOn_diatomicSpecificHeat k m
    (contDiffOn_infiniteHarmonicSpecificHeat k m hθ)
  have hderiv : ∀ T ∈ Icc Tmin Tmax,
      HasDerivAt (diatomicInternalEnergy k m (infiniteHarmonicEnergy k m θv))
        (diatomicSpecificHeat k m (infiniteHarmonicSpecificHeat k m θv) T) T :=
    fun T hT ↦ hasDerivAt_diatomicInfiniteHarmonic k m hθ (lt_of_lt_of_le hTmin hT.1)
  have hcv_low : ∀ T ∈ Icc Tmin Tmax,
      (5 / 2) * (k / m) ≤ diatomicSpecificHeat k m (infiniteHarmonicSpecificHeat k m θv) T :=
    fun T hT ↦ (diatomicSpecificHeat_infiniteHarmonic_gt hk hm hθ (lt_of_lt_of_le hTmin hT.1)).le
  exact ⟨tabulatedECFluxXCons_error_isBigO k m hTmin hTmax hA hε_smooth hcv_smooth hderiv
      hcv_low huL huR,
    tabulatedECFluxYCons_error_isBigO k m hTmin hTmax hA hε_smooth hcv_smooth hderiv
      hcv_low huL huR⟩

/-- Unconditional $O((\Delta T)^2)$ convergence of both `tabulatedECFluxXCons` and
`tabulatedECFluxYCons` for a rigid-rotor diatomic gas closed by an arbitrary $(i_{\max} + 1)$-level
cut-off harmonic or anharmonic oscillator vibrational model. -/
theorem diatomicCutoffOscillator_tabulatedECFlux_isBigO {k m Tmin Tmax : ℝ}
    (hk : 0 < k) (hm : 0 < m) (hTmin : 0 < Tmin) (hTmax : Tmin < Tmax)
    (iMax : ℕ) (εv : ℕ → ℝ) {uL uR : Fin 4 → ℝ}
    (huL : uL ∈ admissibleConsSet
      (diatomicInternalEnergy k m (cutoffOscillatorEnergy k m iMax εv) Tmin)
      (diatomicInternalEnergy k m (cutoffOscillatorEnergy k m iMax εv) Tmax))
    (huR : uR ∈ admissibleConsSet
      (diatomicInternalEnergy k m (cutoffOscillatorEnergy k m iMax εv) Tmin)
      (diatomicInternalEnergy k m (cutoffOscillatorEnergy k m iMax εv) Tmax)) :
    let εInt := diatomicInternalEnergy k m (cutoffOscillatorEnergy k m iMax εv)
    let cv := diatomicSpecificHeat k m (cutoffOscillatorSpecificHeat k m iMax εv)
    ((fun ΔT ↦ tabulatedECFluxXCons k m εInt cv Tmin Tmax ΔT uL uR -
        exactECFluxXCons k m εInt (entropyIntegral cv Tmin) cv
          (Function.invFunOn εInt (Icc Tmin Tmax)) uL uR)
        =O[𝓝[>] 0] (fun ΔT : ℝ ↦ ΔT ^ 2)) ∧
      ((fun ΔT ↦ tabulatedECFluxYCons k m εInt cv Tmin Tmax ΔT uL uR -
        exactECFluxYCons k m εInt (entropyIntegral cv Tmin) cv
          (Function.invFunOn εInt (Icc Tmin Tmax)) uL uR)
        =O[𝓝[>] 0] (fun ΔT : ℝ ↦ ΔT ^ 2)) := by
  have hA : 0 < (5 / 2 : ℝ) * (k / m) := mul_pos (by norm_num) (div_pos hk hm)
  have hε_smooth := contDiffOn_diatomicInternalEnergy k m
    (contDiffOn_cutoffOscillatorEnergy hk hm iMax εv)
  have hcv_smooth := contDiffOn_diatomicSpecificHeat k m
    (contDiffOn_cutoffOscillatorSpecificHeat hk hm iMax εv)
  have hderiv : ∀ T ∈ Icc Tmin Tmax,
      HasDerivAt (diatomicInternalEnergy k m (cutoffOscillatorEnergy k m iMax εv))
        (diatomicSpecificHeat k m (cutoffOscillatorSpecificHeat k m iMax εv) T) T :=
    fun T hT ↦ hasDerivAt_diatomicInternalEnergy k m
      (hasDerivAt_cutoffOscillatorEnergy hk hm (lt_of_lt_of_le hTmin hT.1) iMax εv)
  have hcv_low : ∀ T ∈ Icc Tmin Tmax,
      (5 / 2) * (k / m) ≤ diatomicSpecificHeat k m (cutoffOscillatorSpecificHeat k m iMax εv) T :=
    fun T hT ↦ by
      rw [diatomicSpecificHeat_apply]
      linarith [cutoffOscillatorSpecificHeat_nonneg hk hm (lt_of_lt_of_le hTmin hT.1) iMax εv]
  exact ⟨tabulatedECFluxXCons_error_isBigO k m hTmin hTmax hA hε_smooth hcv_smooth hderiv
      hcv_low huL huR,
    tabulatedECFluxYCons_error_isBigO k m hTmin hTmax hA hε_smooth hcv_smooth hderiv
      hcv_low huL huR⟩

/-- Left supersonic conservative flow state for molecular oxygen ($m = 5.3134 \times 10^{-26}$ kg,
$\theta_v = 2273.5$ K, $\rho = 3.8485 \times 10^{-3}$ kg/m$^3$, $v_x = 1000$ m/s, $v_y = 500$ m/s,
$T_- = 1000$ K) under the infinite harmonic oscillator model. -/
def oxygenInfiniteHarmonicStateL : Fin 4 → ℝ :=
  primToCons
    (diatomicInternalEnergy (1.380649e-23) (5.3134e-26)
      (infiniteHarmonicEnergy (1.380649e-23) (5.3134e-26) 2273.5))
    (primVec (3.8485e-3) 1000 500 1000)

theorem oxygenInfiniteHarmonicStateL_def :
    oxygenInfiniteHarmonicStateL =
      primToCons
        (diatomicInternalEnergy (1.380649e-23) (5.3134e-26)
          (infiniteHarmonicEnergy (1.380649e-23) (5.3134e-26) 2273.5))
        (primVec (3.8485e-3) 1000 500 1000) := by rfl

/-- Right supersonic conservative flow state for molecular oxygen at temperature jump
$T_+ / T_- = 2$ ($T_+ = 2000$ K) under the infinite harmonic oscillator model. -/
def oxygenInfiniteHarmonicStateR : Fin 4 → ℝ :=
  primToCons
    (diatomicInternalEnergy (1.380649e-23) (5.3134e-26)
      (infiniteHarmonicEnergy (1.380649e-23) (5.3134e-26) 2273.5))
    (primVec (3.8485e-3) 1000 500 2000)

theorem oxygenInfiniteHarmonicStateR_def :
    oxygenInfiniteHarmonicStateR =
      primToCons
        (diatomicInternalEnergy (1.380649e-23) (5.3134e-26)
          (infiniteHarmonicEnergy (1.380649e-23) (5.3134e-26) 2273.5))
        (primVec (3.8485e-3) 1000 500 2000) := by rfl

private lemma oxygen_states_admissible_and_distinct_of_strictMonoOn {εO2 : ℝ → ℝ}
    {stateL stateR : Fin 4 → ℝ} (hmono : StrictMonoOn εO2 (Ioi 0))
    (hL_def : stateL = primToCons εO2 (primVec (3.8485e-3) 1000 500 1000))
    (hR_def : stateR = primToCons εO2 (primVec (3.8485e-3) 1000 500 2000)) :
    stateL ∈ admissibleConsSet (εO2 100) (εO2 10000) ∧
      stateR ∈ admissibleConsSet (εO2 100) (εO2 10000) ∧
      consSpecificInternalEnergy stateL < consSpecificInternalEnergy stateR ∧
      stateL ≠ stateR := by
  have hρL : primVec (3.8485e-3) 1000 500 1000 0 ≠ 0 := by norm_num
  have hρR : primVec (3.8485e-3) 1000 500 2000 0 ≠ 0 := by norm_num
  have heL : consSpecificInternalEnergy stateL = εO2 1000 := by
    rw [hL_def, consSpecificInternalEnergy_primToCons εO2 hρL, primVec_three]
  have heR : consSpecificInternalEnergy stateR = εO2 2000 := by
    rw [hR_def, consSpecificInternalEnergy_primToCons εO2 hρR, primVec_three]
  have h100_1000 : εO2 100 < εO2 1000 :=
    hmono (by norm_num) (by norm_num) (by norm_num)
  have h1000_2000 : εO2 1000 < εO2 2000 :=
    hmono (by norm_num) (by norm_num) (by norm_num)
  have h2000_10000 : εO2 2000 < εO2 10000 :=
    hmono (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mem_admissibleConsSet, heL, hL_def, primToCons_zero, primVec_zero]
    exact ⟨by norm_num, h100_1000, h1000_2000.trans h2000_10000⟩
  · rw [mem_admissibleConsSet, heR, hR_def, primToCons_zero, primVec_zero]
    exact ⟨by norm_num, h100_1000.trans h1000_2000, h2000_10000⟩
  · rw [heL, heR]
    exact h1000_2000
  · intro hEq
    exact h1000_2000.ne (by rw [← heL, ← heR, hEq])

/-- Both molecular oxygen infinite-harmonic-oscillator flow states lie strictly inside
`admissibleConsSet` on $[100\,\mathrm{K}, 10000\,\mathrm{K}]$ and have distinct internal energies
and distinct conservative state vectors. -/
theorem oxygenInfiniteHarmonic_states_admissible_and_distinct :
    let εO2 := diatomicInternalEnergy (1.380649e-23) (5.3134e-26)
      (infiniteHarmonicEnergy (1.380649e-23) (5.3134e-26) 2273.5)
    oxygenInfiniteHarmonicStateL ∈ admissibleConsSet (εO2 100) (εO2 10000) ∧
      oxygenInfiniteHarmonicStateR ∈ admissibleConsSet (εO2 100) (εO2 10000) ∧
      consSpecificInternalEnergy oxygenInfiniteHarmonicStateL <
        consSpecificInternalEnergy oxygenInfiniteHarmonicStateR ∧
      oxygenInfiniteHarmonicStateL ≠ oxygenInfiniteHarmonicStateR :=
  oxygen_states_admissible_and_distinct_of_strictMonoOn
    (strictMonoOn_diatomicInfiniteHarmonic (by norm_num) (by norm_num) (by norm_num))
    oxygenInfiniteHarmonicStateL_def oxygenInfiniteHarmonicStateR_def

/-- Concrete non-vacuous $O((\Delta T)^2)$ convergence of `tabulatedECFluxXCons` and
`tabulatedECFluxYCons` for molecular oxygen on $[100\,\mathrm{K}, 10000\,\mathrm{K}]$ under the
infinite harmonic oscillator closure at distinct supersonic states. -/
theorem oxygenInfiniteHarmonic_tabulatedECFlux_isBigO :
    let k := (1.380649e-23 : ℝ)
    let m := (5.3134e-26 : ℝ)
    let εO2 := diatomicInternalEnergy k m (infiniteHarmonicEnergy k m 2273.5)
    let cvO2 := diatomicSpecificHeat k m (infiniteHarmonicSpecificHeat k m 2273.5)
    ((fun ΔT ↦ tabulatedECFluxXCons k m εO2 cvO2 100 10000 ΔT
          oxygenInfiniteHarmonicStateL oxygenInfiniteHarmonicStateR -
        exactECFluxXCons k m εO2 (entropyIntegral cvO2 100) cvO2
          (Function.invFunOn εO2 (Icc 100 10000))
          oxygenInfiniteHarmonicStateL oxygenInfiniteHarmonicStateR)
        =O[𝓝[>] 0] (fun ΔT : ℝ ↦ ΔT ^ 2)) ∧
      ((fun ΔT ↦ tabulatedECFluxYCons k m εO2 cvO2 100 10000 ΔT
          oxygenInfiniteHarmonicStateL oxygenInfiniteHarmonicStateR -
        exactECFluxYCons k m εO2 (entropyIntegral cvO2 100) cvO2
          (Function.invFunOn εO2 (Icc 100 10000))
          oxygenInfiniteHarmonicStateL oxygenInfiniteHarmonicStateR)
        =O[𝓝[>] 0] (fun ΔT : ℝ ↦ ΔT ^ 2)) := by
  obtain ⟨huL, huR, _, _⟩ := oxygenInfiniteHarmonic_states_admissible_and_distinct
  exact diatomicInfiniteHarmonic_tabulatedECFlux_isBigO (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) huL huR

/-- Left supersonic conservative flow state for molecular oxygen ($T_- = 1000$ K) under the
36-level (`iMax = 35`) cut-off anharmonic oscillator model ($\theta_v = 2273.5$ K,
$\theta_{v,\mathrm{anh}} = 17.366$ K). -/
def oxygenCutoffAnharmonicStateL : Fin 4 → ℝ :=
  primToCons
    (diatomicInternalEnergy (1.380649e-23) (5.3134e-26)
      (cutoffOscillatorEnergy (1.380649e-23) (5.3134e-26) 35
        (cutoffAnharmonicLevel (1.380649e-23) 2273.5 17.366)))
    (primVec (3.8485e-3) 1000 500 1000)

theorem oxygenCutoffAnharmonicStateL_def :
    oxygenCutoffAnharmonicStateL =
      primToCons
        (diatomicInternalEnergy (1.380649e-23) (5.3134e-26)
          (cutoffOscillatorEnergy (1.380649e-23) (5.3134e-26) 35
            (cutoffAnharmonicLevel (1.380649e-23) 2273.5 17.366)))
        (primVec (3.8485e-3) 1000 500 1000) := by rfl

/-- Right supersonic conservative flow state for molecular oxygen ($T_+ = 2000$ K) under the
36-level (`iMax = 35`) cut-off anharmonic oscillator model. -/
def oxygenCutoffAnharmonicStateR : Fin 4 → ℝ :=
  primToCons
    (diatomicInternalEnergy (1.380649e-23) (5.3134e-26)
      (cutoffOscillatorEnergy (1.380649e-23) (5.3134e-26) 35
        (cutoffAnharmonicLevel (1.380649e-23) 2273.5 17.366)))
    (primVec (3.8485e-3) 1000 500 2000)

theorem oxygenCutoffAnharmonicStateR_def :
    oxygenCutoffAnharmonicStateR =
      primToCons
        (diatomicInternalEnergy (1.380649e-23) (5.3134e-26)
          (cutoffOscillatorEnergy (1.380649e-23) (5.3134e-26) 35
            (cutoffAnharmonicLevel (1.380649e-23) 2273.5 17.366)))
        (primVec (3.8485e-3) 1000 500 2000) := by rfl

private lemma strictMonoOn_diatomicCutoffOscillator {k m : ℝ} (hk : 0 < k) (hm : 0 < m)
    (iMax : ℕ) (εv : ℕ → ℝ) :
    StrictMonoOn (diatomicInternalEnergy k m (cutoffOscillatorEnergy k m iMax εv)) (Ioi 0) := by
  have hdiff : ∀ T ∈ Ioi (0 : ℝ),
      HasDerivAt (diatomicInternalEnergy k m (cutoffOscillatorEnergy k m iMax εv))
        (diatomicSpecificHeat k m (cutoffOscillatorSpecificHeat k m iMax εv) T) T :=
    fun T hT ↦ hasDerivAt_diatomicInternalEnergy k m
      (hasDerivAt_cutoffOscillatorEnergy hk hm (mem_Ioi.mp hT) iMax εv)
  refine strictMonoOn_of_deriv_ge (convex_Ioi 0)
    (mul_pos (by norm_num : (0 : ℝ) < 5 / 2) (div_pos hk hm))
    (fun T hT ↦ (hdiff T hT).differentiableAt) (fun T hT ↦ ?_)
  rw [(hdiff T hT).deriv, diatomicSpecificHeat_apply]
  linarith [cutoffOscillatorSpecificHeat_nonneg hk hm (mem_Ioi.mp hT) iMax εv]

/-- Both molecular oxygen 36-level cut-off anharmonic oscillator flow states satisfy the
dissociation cut-off at $i_{\max} = 35$, belong to `admissibleConsSet` on
$[100\,\mathrm{K}, 10000\,\mathrm{K}]$, and have strictly distinct internal energies and state
vectors. -/
theorem oxygenCutoffAnharmonic_states_admissible_and_distinct :
    let k := (1.380649e-23 : ℝ)
    let m := (5.3134e-26 : ℝ)
    let εv := cutoffAnharmonicLevel k 2273.5 17.366
    let εO2 := diatomicInternalEnergy k m (cutoffOscillatorEnergy k m 35 εv)
    IsDissociationCutoff (59364 * k) εv 35 ∧
      oxygenCutoffAnharmonicStateL ∈ admissibleConsSet (εO2 100) (εO2 10000) ∧
      oxygenCutoffAnharmonicStateR ∈ admissibleConsSet (εO2 100) (εO2 10000) ∧
      consSpecificInternalEnergy oxygenCutoffAnharmonicStateL <
        consSpecificInternalEnergy oxygenCutoffAnharmonicStateR ∧
      oxygenCutoffAnharmonicStateL ≠ oxygenCutoffAnharmonicStateR := by
  dsimp only
  set k := (1.380649e-23 : ℝ)
  set m := (5.3134e-26 : ℝ)
  set εv := cutoffAnharmonicLevel k 2273.5 17.366
  have hcut : IsDissociationCutoff (59364 * k) εv 35 := by
    rw [isDissociationCutoff_iff]
    dsimp only [εv, k]
    rw [cutoffAnharmonicLevel_apply, cutoffAnharmonicLevel_apply]
    norm_num
  have hrest := oxygen_states_admissible_and_distinct_of_strictMonoOn
    (strictMonoOn_diatomicCutoffOscillator (k := k) (m := m) (by norm_num) (by norm_num) 35 εv)
    oxygenCutoffAnharmonicStateL_def oxygenCutoffAnharmonicStateR_def
  exact ⟨hcut, hrest⟩

/-- Concrete non-vacuous $O((\Delta T)^2)$ convergence of `tabulatedECFluxXCons` and
`tabulatedECFluxYCons` for molecular oxygen on $[100\,\mathrm{K}, 10000\,\mathrm{K}]$ under the
36-level cut-off anharmonic oscillator closure at distinct supersonic states. -/
theorem oxygenCutoffAnharmonic_tabulatedECFlux_isBigO :
    let k := (1.380649e-23 : ℝ)
    let m := (5.3134e-26 : ℝ)
    let εv := cutoffAnharmonicLevel k 2273.5 17.366
    let εO2 := diatomicInternalEnergy k m (cutoffOscillatorEnergy k m 35 εv)
    let cvO2 := diatomicSpecificHeat k m (cutoffOscillatorSpecificHeat k m 35 εv)
    ((fun ΔT ↦ tabulatedECFluxXCons k m εO2 cvO2 100 10000 ΔT
          oxygenCutoffAnharmonicStateL oxygenCutoffAnharmonicStateR -
        exactECFluxXCons k m εO2 (entropyIntegral cvO2 100) cvO2
          (Function.invFunOn εO2 (Icc 100 10000))
          oxygenCutoffAnharmonicStateL oxygenCutoffAnharmonicStateR)
        =O[𝓝[>] 0] (fun ΔT : ℝ ↦ ΔT ^ 2)) ∧
      ((fun ΔT ↦ tabulatedECFluxYCons k m εO2 cvO2 100 10000 ΔT
          oxygenCutoffAnharmonicStateL oxygenCutoffAnharmonicStateR -
        exactECFluxYCons k m εO2 (entropyIntegral cvO2 100) cvO2
          (Function.invFunOn εO2 (Icc 100 10000))
          oxygenCutoffAnharmonicStateL oxygenCutoffAnharmonicStateR)
        =O[𝓝[>] 0] (fun ΔT : ℝ ↦ ΔT ^ 2)) := by
  obtain ⟨_, huL, huR, _, _⟩ := oxygenCutoffAnharmonic_states_admissible_and_distinct
  exact diatomicCutoffOscillator_tabulatedECFlux_isBigO (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) 35 _ huL huR

end

end Papers.arxiv_2403_16882

end
