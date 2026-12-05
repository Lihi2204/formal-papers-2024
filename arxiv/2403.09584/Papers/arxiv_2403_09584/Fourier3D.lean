module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristram de Piro, "Functions Analytic at
   Infinity and Normality", arXiv:2403.09584 (v1), https://arxiv.org/abs/2403.09584. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2403_09584.Defs
public import Papers.arxiv_2403_09584.FourierSlices3D
public import Papers.arxiv_2403_09584.OscillatoryIntegrals
public import Papers.arxiv_2403_09584.PotentialCalculus

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2403_09584.Fourier2D
import Papers.arxiv_2403_09584.Fourier3DBounds

/-!
# Three-Dimensional Iterated and Improper Fourier Transforms (`normal5`, `normal5quasi`)

Formalization of Lemmas `normal5` (`\label{normal5}`) and `normal5quasi` (`\label{normal5quasi}`)
from Tristram de Piro, *Functions Analytic at Infinity and Normality* (`arXiv:2403.09584v1`),
proved under standard Lean axioms:

* Bochner integrability on $\mathbb{R}^2$ of the two-variable Fourier integrands built from
  `fourierSliceA3`, `fourierSliceB3`, `fourierSliceC3` and on $\mathbb{R}$ of the one-variable
  Fourier integrands built from `fourierPlaneF3`, `fourierPlaneG3`, `fourierPlaneH3`,
* Equality of all six 3D Fourier transforms (`fourier3D_A = fourier3D_B = fourier3D_C = fourier3D_F
  = fourier3D_G = fourier3D_H`), and
* Joint convergence of symmetric three-dimensional box integrals
  `∫_{-r}^r ∫_{-s}^s ∫_{-t}^t f(x, y, z) e^{-i k_1 x} e^{-i k_2 y} e^{-i k_3 z}\,dx\,dy\,dz`
  over `atTop ×ˢ atTop ×ˢ atTop` for 3D normal, quasi-normal, and quasi-split normal functions.

## Main declarations

* `Papers.«arxiv-2403.09584».fourier3D_A`, `Papers.«arxiv-2403.09584».fourier3D_B`,
  `Papers.«arxiv-2403.09584».fourier3D_C`, `Papers.«arxiv-2403.09584».fourier3D_F`,
  `Papers.«arxiv-2403.09584».fourier3D_G`, `Papers.«arxiv-2403.09584».fourier3D_H`: the six 3D
  Fourier transforms.
* `Papers.«arxiv-2403.09584».Fourier3DConclusion`: bundled integrability, six-way equality, and
  triple symmetric box convergence.
* `Papers.«arxiv-2403.09584».fourier3D_eq_of_isNormal3D`: Lemma `normal5`.
* `Papers.«arxiv-2403.09584».fourier3D_eq_of_isQuasiNormal3D`,
  `Papers.«arxiv-2403.09584».fourier3D_eq_of_isQuasiSplitNormal3D`: Lemma `normal5quasi`.

## Source correspondence

* `\label{normal5}`: `fourier3D_eq_of_isNormal3D`.
* `\label{normal5quasi}`: `fourier3D_eq_of_isQuasiNormal3D`,
  `fourier3D_eq_of_isQuasiSplitNormal3D`.

## Formalization notes

In the statement of Lemma 0.18 (`main.tex:991`), $C(k_1, k_2, k_3)$ is written with
integrand $B(x, y, k_3)$ instead of $C(x, y, k_3)$ (a harmless notation slip confirmed by the proof
on `main.tex:1007`: "Similarly, for $B(x, k_2, z)$ and $C(x, y, k_3)$"); `fourier3D_C` uses
`fourierSliceC3`.
-/

open Filter MeasureTheory Set Topology
open scoped ContDiff

public section

namespace Papers.arxiv_2403_09584

/-! ### 1. Definitions of the Six 3D Fourier Transforms -/

/-- Three-dimensional Fourier transform $A(k_1, k_2, k_3) = \int_{\mathbb{R}^2} A(k_1, y, z)
e^{-i k_2 y} e^{-i k_3 z}\,dy\,dz$. -/
@[expose] noncomputable def fourier3D_A (f : Euclid3 → ℝ) (k₁ k₂ k₃ : ℝ) : ℂ :=
  ∫ q : Euclid2, fourierSliceA3 f k₁ q * oscKernel k₂ (q 0) * oscKernel k₃ (q 1)

/-- Three-dimensional Fourier transform $B(k_1, k_2, k_3) = \int_{\mathbb{R}^2} B(x, k_2, z)
e^{-i k_1 x} e^{-i k_3 z}\,dx\,dz$. -/
@[expose] noncomputable def fourier3D_B (f : Euclid3 → ℝ) (k₁ k₂ k₃ : ℝ) : ℂ :=
  ∫ q : Euclid2, fourierSliceB3 f k₂ q * oscKernel k₁ (q 0) * oscKernel k₃ (q 1)

/-- Three-dimensional Fourier transform $C(k_1, k_2, k_3) = \int_{\mathbb{R}^2} C(x, y, k_3)
e^{-i k_1 x} e^{-i k_2 y}\,dx\,dy$. -/
@[expose] noncomputable def fourier3D_C (f : Euclid3 → ℝ) (k₁ k₂ k₃ : ℝ) : ℂ :=
  ∫ q : Euclid2, fourierSliceC3 f k₃ q * oscKernel k₁ (q 0) * oscKernel k₂ (q 1)

/-- Three-dimensional Fourier transform $F(k_1, k_2, k_3) = \int_{-\infty}^\infty F(k_1, k_2, z)
e^{-i k_3 z}\,dz$. -/
@[expose] noncomputable def fourier3D_F (f : Euclid3 → ℝ) (k₁ k₂ k₃ : ℝ) : ℂ :=
  ∫ z : ℝ, fourierPlaneF3 f k₁ k₂ z * oscKernel k₃ z

/-- Three-dimensional Fourier transform $G(k_1, k_2, k_3) = \int_{-\infty}^\infty G(k_1, y, k_3)
e^{-i k_2 y}\,dy$. -/
@[expose] noncomputable def fourier3D_G (f : Euclid3 → ℝ) (k₁ k₂ k₃ : ℝ) : ℂ :=
  ∫ y : ℝ, fourierPlaneG3 f k₁ k₃ y * oscKernel k₂ y

/-- Three-dimensional Fourier transform $H(k_1, k_2, k_3) = \int_{-\infty}^\infty H(x, k_2, k_3)
e^{-i k_1 x}\,dx$. -/
@[expose] noncomputable def fourier3D_H (f : Euclid3 → ℝ) (k₁ k₂ k₃ : ℝ) : ℂ :=
  ∫ x : ℝ, fourierPlaneH3 f k₂ k₃ x * oscKernel k₁ x

/-- Complete conclusion of Lemmas `\label{normal5}` and `\label{normal5quasi}`: $L^1$ Bochner
integrability of all six integrands, equality of `fourier3D_A`, `fourier3D_B`, `fourier3D_C`,
`fourier3D_F`, `fourier3D_G`, `fourier3D_H`, and joint convergence of symmetric 3D box integrals
over `atTop ×ˢ atTop ×ˢ atTop`. -/
@[expose] def Fourier3DConclusion (f : Euclid3 → ℝ) (k₁ k₂ k₃ : ℝ) : Prop :=
  Integrable (fun q : Euclid2 ↦ fourierSliceA3 f k₁ q * oscKernel k₂ (q 0) * oscKernel k₃ (q 1)) ∧
  Integrable (fun q : Euclid2 ↦ fourierSliceB3 f k₂ q * oscKernel k₁ (q 0) * oscKernel k₃ (q 1)) ∧
  Integrable (fun q : Euclid2 ↦ fourierSliceC3 f k₃ q * oscKernel k₁ (q 0) * oscKernel k₂ (q 1)) ∧
  Integrable (fun z : ℝ ↦ fourierPlaneF3 f k₁ k₂ z * oscKernel k₃ z) ∧
  Integrable (fun y : ℝ ↦ fourierPlaneG3 f k₁ k₃ y * oscKernel k₂ y) ∧
  Integrable (fun x : ℝ ↦ fourierPlaneH3 f k₂ k₃ x * oscKernel k₁ x) ∧
  fourier3D_A f k₁ k₂ k₃ = fourier3D_F f k₁ k₂ k₃ ∧
  fourier3D_B f k₁ k₂ k₃ = fourier3D_F f k₁ k₂ k₃ ∧
  fourier3D_C f k₁ k₂ k₃ = fourier3D_F f k₁ k₂ k₃ ∧
  fourier3D_G f k₁ k₂ k₃ = fourier3D_F f k₁ k₂ k₃ ∧
  fourier3D_H f k₁ k₂ k₃ = fourier3D_F f k₁ k₂ k₃ ∧
  Tendsto (fun p : ℝ × ℝ × ℝ ↦ ∫ z in (-p.1)..p.1,
      (∫ y in (-p.2.1)..p.2.1,
        (∫ x in (-p.2.2)..p.2.2, (f (vec3 x y z) : ℂ) * oscKernel k₁ x) * oscKernel k₂ y) *
      oscKernel k₃ z)
    (atTop ×ˢ atTop ×ˢ atTop) (𝓝 (fourier3D_F f k₁ k₂ k₃))

/-! ### 2. Parametric Continuity, 3-Fold $x$-IBP, and Box Approximation Helpers -/

private lemma continuous_vec3_yz (y z : ℝ) : Continuous (fun x : ℝ ↦ vec3 x y z) := by
  rw [show (fun x : ℝ ↦ vec3 x y z) = fun x ↦ x • e30 + (y • e31 + z • e32) from
    funext fun x ↦ by ext i; fin_cases i <;> simp [vec3_def, e30_def, e31_def, e32_def]]
  exact (continuous_id.smul continuous_const).add continuous_const

private lemma continuous_rpow32_uncurry (K : ℝ) {t : ℝ} (ht0 : 0 < t) :
    Continuous (Function.uncurry fun y z : ℝ ↦ K / (t ^ 2 + y ^ 2 + z ^ 2) ^ (3 / 2 : ℝ)) :=
  (show Continuous fun _ : ℝ × ℝ ↦ K from continuous_const).div
    (Continuous.rpow_const
      (by fun_prop : Continuous fun yz : ℝ × ℝ ↦ t ^ 2 + yz.1 ^ 2 + yz.2 ^ 2)
      fun yz ↦ Or.inl (by positivity))
    fun yz ↦ (Real.rpow_pos_of_pos (by positivity) _).ne'

private lemma continuous_intervalIntegral_complex_prod {H : ℝ → ℝ → ℂ}
    (hHc : Continuous (Function.uncurry H)) (k a b : ℝ) :
    Continuous (fun z : ℝ ↦ ∫ y in a..b, H y z * oscKernel k y) := by
  have aux : ∀ u v : ℝ, u ≤ v →
      Continuous (fun z : ℝ ↦ ∫ y in u..v, H y z * oscKernel k y) := by
    intro u v huv; simp_rw [intervalIntegral.integral_of_le huv]
    rw [continuous_iff_continuousAt]; intro z₀
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc :
        IsCompact (Icc u v ×ˢ Icc (z₀ - 1) (z₀ + 1))).exists_bound_of_continuousOn
      (hHc.mul ((continuous_oscKernel k).comp continuous_fst)).continuousOn
    exact (continuousOn_of_dominated (bound := fun _ : ℝ ↦ max M 0)
      (fun z _ ↦ (((hHc.comp (continuous_id.prodMk continuous_const)).mul
        (continuous_oscKernel k)).continuousOn.integrableOn_Icc.mono_set
        Ioc_subset_Icc_self).aestronglyMeasurable)
      (fun z hz ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
        exact (hM (y, z) ⟨Ioc_subset_Icc_self hy, hz⟩).trans (le_max_left M 0))
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (Filter.Eventually.of_forall fun y ↦ ((hHc.comp
        (continuous_const.prodMk continuous_id)).mul
        continuous_const).continuousOn)).continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  rcases le_total a b with hab | hba
  · exact aux a b hab
  · simp_rw [intervalIntegral.integral_symm b a]; exact (aux b a hba).neg

private lemma plane_sub_mid_norm_le {Φ : Euclid2 → ℂ} {F_plane : ℝ → ℂ}
    {CA k₂ k₃ r s : ℝ} (hcA : Continuous Φ) (hcF : Continuous F_plane)
    (hCA : 0 < CA) (hbA : ∀ q : Euclid2, 1 < ‖q‖ → ‖Φ q‖ ≤ CA / ‖q‖ ^ 3)
    (hFid : ∀ z : ℝ, F_plane z = ∫ y : ℝ, Φ (vec2 y z) * oscKernel k₂ y)
    (hr : 0 ≤ r) (hs : 2 ≤ s) :
    ‖(∫ z in (-r)..r, F_plane z * oscKernel k₃ z) -
        (∫ z in (-r)..r, (∫ y in (-s)..s, Φ (vec2 y z) * oscKernel k₂ y) * oscKernel k₃ z)‖ ≤
      (4 * Real.pi ^ 2 * CA) / s := by
  have hs1 : 1 < s := by linarith
  have hs0 : 0 < s := by linarith
  have hci_F : Continuous (fun z ↦ F_plane z * oscKernel k₃ z) :=
    hcF.mul (continuous_oscKernel k₃)
  have hci_mid : Continuous (fun z : ℝ ↦
      (∫ y in (-s)..s, Φ (vec2 y z) * oscKernel k₂ y) * oscKernel k₃ z) :=
    (continuous_intervalIntegral_complex_prod (H := fun y z ↦ Φ (vec2 y z))
      (hcA.comp continuous_vec2_prod) k₂ (-s) s).mul (continuous_oscKernel k₃)
  rw [← intervalIntegral.integral_sub (hci_F.intervalIntegrable _ _)
    (hci_mid.intervalIntegrable _ _)]
  have hpt_tail : ∀ z : ℝ,
      ‖F_plane z * oscKernel k₃ z -
        (∫ y in (-s)..s, Φ (vec2 y z) * oscKernel k₂ y) * oscKernel k₃ z‖ ≤
        (4 * Real.pi * CA) * (z ^ 2 + s ^ 2)⁻¹ := fun z ↦ by
    have hint_Az : Integrable (fun y : ℝ ↦ Φ (vec2 y z) * oscKernel k₂ y) volume := by
      obtain ⟨M₀, hM₀⟩ :=
        (isCompact_Icc : IsCompact (Icc (-1 : ℝ) 1)).exists_bound_of_continuousOn
          (hcA.comp (contDiff_vec2_left z).continuous).continuousOn
      let M : ℝ := max (2 * max M₀ 0) (2 * CA) + 1
      refine (Integrable.const_mul integrable_inv_one_add_sq M).mono'
        ((hcA.comp (contDiff_vec2_left z).continuous).mul
          (continuous_oscKernel k₂)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun y ↦ ?_)
      rw [norm_mul, norm_oscKernel, mul_one]
      by_cases hy1 : |y| ≤ 1
      · have h1 : ‖Φ (vec2 y z)‖ ≤ max M₀ 0 :=
          (hM₀ y (abs_le.mp hy1)).trans (le_max_left _ _)
        have hinv : (1 : ℝ) / 2 ≤ (1 + y ^ 2)⁻¹ := by
          rw [one_div]
          exact inv_anti₀ (by positivity) (by nlinarith [(abs_le.mp hy1).1, (abs_le.mp hy1).2])
        calc ‖Φ (vec2 y z)‖ ≤ 2 * max M₀ 0 * (1 / 2) := by linarith
          _ ≤ 2 * max M₀ 0 * (1 + y ^ 2)⁻¹ := by gcongr
          _ ≤ M * (1 + y ^ 2)⁻¹ := by
              gcongr; exact (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
      · push Not at hy1
        have h1y : 1 + y ^ 2 ≤ 2 * y ^ 2 := by nlinarith [one_lt_pow₀ hy1 two_ne_zero, sq_abs y]
        have hn : 1 < ‖vec2 y z‖ := hy1.trans_le (abs_fst_le_norm_vec2 y z)
        have hpow : y ^ 2 ≤ ‖vec2 y z‖ ^ 3 := by
          calc y ^ 2 ≤ ‖vec2 y z‖ ^ 2 := by rw [norm_vec2_sq]; linarith [sq_nonneg z]
            _ ≤ ‖vec2 y z‖ ^ 3 := by nlinarith
        calc ‖Φ (vec2 y z)‖ ≤ CA / ‖vec2 y z‖ ^ 3 := hbA _ hn
          _ ≤ CA / y ^ 2 := div_le_div_of_nonneg_left hCA.le (by nlinarith [sq_abs y]) hpow
          _ = 2 * CA * (2 * y ^ 2)⁻¹ := by field_simp
          _ ≤ 2 * CA * (1 + y ^ 2)⁻¹ := by gcongr
          _ ≤ M * (1 + y ^ 2)⁻¹ := by
              gcongr; exact (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
    have hsplit_y : F_plane z - (∫ y in (-s)..s, Φ (vec2 y z) * oscKernel k₂ y) =
        (∫ y in Iic (-s), Φ (vec2 y z) * oscKernel k₂ y) +
        (∫ y in Ioi s, Φ (vec2 y z) * oscKernel k₂ y) := by
      have hlim_y :=
        intervalIntegral_tendsto_integral hint_Az tendsto_neg_atTop_atBot tendsto_id
      rw [hFid z]
      have hlim_sp := ((intervalIntegral_tendsto_integral_Iic (-s) hint_Az.integrableOn
        tendsto_neg_atTop_atBot).add (tendsto_const_nhds (x :=
          ∫ y in (-s)..s, Φ (vec2 y z) * oscKernel k₂ y))).add
        (intervalIntegral_tendsto_integral_Ioi s hint_Az.integrableOn tendsto_id)
      have hev : (fun R : ℝ ↦ ∫ y in (-R)..(id R), Φ (vec2 y z) * oscKernel k₂ y) =ᶠ[atTop]
          fun R : ℝ ↦ ((∫ y in (-R)..(-s), Φ (vec2 y z) * oscKernel k₂ y) +
            ∫ y in (-s)..s, Φ (vec2 y z) * oscKernel k₂ y) +
            ∫ y in s..(id R), Φ (vec2 y z) * oscKernel k₂ y := by
        filter_upwards [eventually_ge_atTop s] with R _
        dsimp only [id]
        rw [intervalIntegral.integral_add_adjacent_intervals (b := -s)
            hint_Az.intervalIntegrable hint_Az.intervalIntegrable,
          intervalIntegral.integral_add_adjacent_intervals (b := s)
            hint_Az.intervalIntegrable hint_Az.intervalIntegrable]
      have heq := tendsto_nhds_unique (hlim_y.congr' hev) hlim_sp
      rw [heq]; ring
    have hd_y := tail_Ioi_md3_le hcA hCA hbA hs1 k₂ (z := z)
    calc ‖F_plane z * oscKernel k₃ z -
          (∫ y in (-s)..s, Φ (vec2 y z) * oscKernel k₂ y) * oscKernel k₃ z‖
        = ‖F_plane z - (∫ y in (-s)..s, Φ (vec2 y z) * oscKernel k₂ y)‖ := by
          rw [← sub_mul, norm_mul, norm_oscKernel, mul_one]
      _ ≤ ‖∫ y in Iic (-s), Φ (vec2 y z) * oscKernel k₂ y‖ +
          ‖∫ y in Ioi s, Φ (vec2 y z) * oscKernel k₂ y‖ := by
          rw [hsplit_y]; exact norm_add_le _ _
      _ ≤ (4 * Real.pi * CA) * (z ^ 2 + s ^ 2)⁻¹ := by linarith [hd_y.1, hd_y.2]
  calc ‖∫ z in (-r)..r, F_plane z * oscKernel k₃ z -
          (∫ y in (-s)..s, Φ (vec2 y z) * oscKernel k₂ y) * oscKernel k₃ z‖
      ≤ ∫ z in (-r)..r, ‖F_plane z * oscKernel k₃ z -
          (∫ y in (-s)..s, Φ (vec2 y z) * oscKernel k₂ y) * oscKernel k₃ z‖ :=
        intervalIntegral.norm_integral_le_integral_norm (by linarith)
    _ ≤ ∫ z in (-r)..r, (4 * Real.pi * CA) * (z ^ 2 + s ^ 2)⁻¹ :=
        intervalIntegral.integral_mono_on (by linarith)
          ((hci_F.sub hci_mid).norm.intervalIntegrable _ _)
          ((integrable_inv_sq_add_sq hs0).const_mul _).intervalIntegrable fun z _ ↦ hpt_tail z
    _ = (4 * Real.pi * CA) * ∫ z in (-r)..r, (z ^ 2 + s ^ 2)⁻¹ :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ (4 * Real.pi * CA) * (Real.pi / s) :=
        mul_le_mul_of_nonneg_left (intervalIntegral_inv_sq_add_sq_le hs0 hr) (by positivity)
    _ = (4 * Real.pi ^ 2 * CA) / s := by ring

private lemma step_tail_ibp_x {g g' : Euclid3 → ℝ} {Cg Cg' k₁ t y z : ℝ} {n : ℕ}
    (hk₁ : k₁ ≠ 0) (ht1 : 1 < t) (hn1 : 1 ≤ n)
    (hg : ContDiff ℝ ∞ g) (hg' : ContDiff ℝ ∞ g') (hdg : ∀ p, fderiv ℝ g p e30 = g' p)
    (hCg : 0 < Cg) (hCg' : 0 < Cg')
    (hbg : ∀ p, 1 < ‖p‖ → |g p| ≤ Cg / ‖p‖ ^ n)
    (hbg' : ∀ p, 1 < ‖p‖ → |g' p| ≤ Cg' / ‖p‖ ^ (n + 1)) :
    (Tendsto (fun R : ℝ ↦ ∫ x in t..R, (g (vec3 x y z) : ℂ) * oscKernel k₁ x) atTop
      (𝓝 (-(Complex.I / (k₁ : ℂ)) * oscKernel k₁ t * (g (vec3 t y z) : ℂ) -
        (Complex.I / (k₁ : ℂ)) *
          ∫ x in Ioi t, (g' (vec3 x y z) : ℂ) * oscKernel k₁ x))) ∧
    (Tendsto (fun R : ℝ ↦ ∫ x in (-R)..(-t), (g (vec3 x y z) : ℂ) * oscKernel k₁ x) atTop
      (𝓝 ((Complex.I / (k₁ : ℂ)) * oscKernel k₁ (-t) * (g (vec3 (-t) y z) : ℂ) -
        (Complex.I / (k₁ : ℂ)) *
          ∫ x in Iic (-t), (g' (vec3 x y z) : ℂ) * oscKernel k₁ x))) := by
  have ht0 : 0 < t := zero_lt_one.trans ht1
  have hd_x : ∀ x : ℝ, HasDerivAt (fun u ↦ g (vec3 u y z)) (g' (vec3 x y z)) x := fun x ↦ by
    have h1 := (hg.differentiable (by simp) (vec3 x y z)).hasFDerivAt
    have hv : HasDerivAt (fun u : ℝ ↦ vec3 u y z) e30 x := by
      rw [show (fun u : ℝ ↦ vec3 u y z) = fun u ↦ u • e30 + (y • e31 + z • e32) from
        funext fun u ↦ by ext i; fin_cases i <;> simp [vec3_def, e30_def, e31_def, e32_def]]
      have hd' := ((hasDerivAt_id x).smul_const e30).add_const (y • e31 + z • e32)
      rwa [one_smul] at hd'
    rw [← hdg]; exact h1.comp_hasDerivAt x hv
  have hc_g' : Continuous (fun x : ℝ ↦ g' (vec3 x y z)) :=
    hg'.continuous.comp (continuous_vec3_yz y z)
  have hint_ioi : IntegrableOn (fun x : ℝ ↦ g' (vec3 x y z)) (Ioi t) volume :=
    ((integrableOn_Ioi_inv_sq ht0).const_mul Cg').mono'
      hc_g'.aestronglyMeasurable (ae_restrict_mem measurableSet_Ioi |>.mono fun x hx ↦ by
        rw [Real.norm_eq_abs]
        have hax : t ≤ |x| := hx.le.trans (le_abs_self x)
        have hge : |x| ≤ ‖vec3 x y z‖ := by simpa using abs_coord3_le_norm (vec3 x y z) 0
        have hn_gt : 1 < ‖vec3 x y z‖ := ht1.trans_le (hax.trans hge)
        have hp2 : x ^ 2 ≤ ‖vec3 x y z‖ ^ (n + 1) := by
          calc x ^ 2 = |x| ^ 2 := (sq_abs x).symm
            _ ≤ ‖vec3 x y z‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hge 2
            _ ≤ ‖vec3 x y z‖ ^ (n + 1) := pow_le_pow_right₀ hn_gt.le (by omega)
        exact (hbg' _ hn_gt).trans
          ((div_le_div_of_nonneg_left hCg'.le (sq_pos_of_pos (ht0.trans hx)) hp2).trans_eq
            (div_eq_mul_inv _ _)))
  have hint_iic : IntegrableOn (fun x : ℝ ↦ g' (vec3 x y z)) (Iic (-t)) volume :=
    ((integrableOn_Iic_inv_sq ht0).const_mul Cg').mono'
      hc_g'.aestronglyMeasurable (ae_restrict_mem measurableSet_Iic |>.mono fun x hx ↦ by
        rw [Real.norm_eq_abs]
        have hax : t ≤ |x| := by linarith [neg_le_abs x, mem_Iic.mp hx]
        have hge : |x| ≤ ‖vec3 x y z‖ := by simpa using abs_coord3_le_norm (vec3 x y z) 0
        have hn_gt : 1 < ‖vec3 x y z‖ := ht1.trans_le (hax.trans hge)
        have hp2 : x ^ 2 ≤ ‖vec3 x y z‖ ^ (n + 1) := by
          calc x ^ 2 = |x| ^ 2 := (sq_abs x).symm
            _ ≤ ‖vec3 x y z‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hge 2
            _ ≤ ‖vec3 x y z‖ ^ (n + 1) := pow_le_pow_right₀ hn_gt.le (by omega)
        have hx_neg : x < 0 := lt_of_le_of_lt hx (neg_lt_zero.mpr ht0)
        exact (hbg' _ hn_gt).trans
          ((div_le_div_of_nonneg_left hCg'.le (sq_pos_of_neg hx_neg) hp2).trans_eq
            (div_eq_mul_inv _ _)))
  have htop_0 : Tendsto (fun x : ℝ ↦ g (vec3 x y z)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul Cg))
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    rw [Real.norm_eq_abs]
    have hge : x ≤ ‖vec3 x y z‖ :=
      (le_abs_self x).trans (by simpa using abs_coord3_le_norm (vec3 x y z) 0)
    have hn_gt : 1 < ‖vec3 x y z‖ := hx.trans_le hge
    exact (hbg _ hn_gt).trans ((div_le_div_of_nonneg_left hCg.le (zero_lt_one.trans hx)
      (hge.trans (le_self_pow₀ hn_gt.le (by omega)))).trans_eq (div_eq_mul_inv _ _))
  have hbot_0 : Tendsto (fun x : ℝ ↦ g (vec3 x y z)) atBot (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa only [neg_zero, mul_zero] using
        ((tendsto_inv_atBot_zero (𝕜 := ℝ)).neg).const_mul Cg))
    filter_upwards [eventually_lt_atBot (-1 : ℝ)] with x hx
    rw [Real.norm_eq_abs]
    have hx_abs : 1 < |x| := by rw [abs_of_neg (by linarith)]; linarith
    have hge : |x| ≤ ‖vec3 x y z‖ := by simpa using abs_coord3_le_norm (vec3 x y z) 0
    have hn_gt : 1 < ‖vec3 x y z‖ := hx_abs.trans_le hge
    calc |g (vec3 x y z)| ≤ Cg / ‖vec3 x y z‖ ^ n := hbg _ hn_gt
      _ ≤ Cg / |x| := div_le_div_of_nonneg_left hCg.le (zero_lt_one.trans hx_abs)
          (hge.trans (le_self_pow₀ hn_gt.le (by omega)))
      _ = Cg * (-x⁻¹) := by rw [abs_of_neg (by linarith), div_eq_mul_inv, neg_inv]
  have h1 := tendsto_integral_oscKernel_ibp_Ioi hk₁ (n := t) (fun x _ ↦ hd_x x)
    hc_g'.continuousOn hint_ioi htop_0
  have h2 := tendsto_integral_oscKernel_ibp_Iic hk₁ (n := t) (fun x _ ↦ hd_x x)
    hc_g'.continuousOn hint_iic hbot_0
  rw [show -(Complex.I / (k₁ : ℂ)) * ((g (vec3 t y z) : ℂ) * oscKernel k₁ t) =
      -(Complex.I / (k₁ : ℂ)) * oscKernel k₁ t * (g (vec3 t y z) : ℂ) by ring] at h1
  rw [show (Complex.I / (k₁ : ℂ)) * ((g (vec3 (-t) y z) : ℂ) * oscKernel k₁ (-t)) =
      (Complex.I / (k₁ : ℂ)) * oscKernel k₁ (-t) * (g (vec3 (-t) y z) : ℂ) by ring] at h2
  exact ⟨h1, h2⟩

private lemma sliceA_ibp3_sub_box {f : Euclid3 → ℝ} {Φ : Euclid2 → ℂ} {k₁ t y z : ℝ}
    (hk₁ : k₁ ≠ 0) (ht1 : 1 < t) (hf_sm : ContDiff ℝ ∞ f)
    (hf_vmd : IsVeryModerateDecrease3D ∅ f)
    (hpderiv : ∀ i j k : ℕ, 1 ≤ i + j + k →
      IsModerateDecreaseN3D (i + j + k + 1) ∅ (partialDeriv3 i j k f))
    (hlimA : Tendsto (fun R : ℝ ↦ ∫ x in (-R)..R, (f (vec3 x y z) : ℂ) * oscKernel k₁ x)
      atTop (𝓝 (Φ (vec2 y z)))) :
    Φ (vec2 y z) - (∫ x in (-t)..t, (f (vec3 x y z) : ℂ) * oscKernel k₁ x) =
      -(Complex.I / (k₁ : ℂ)) * oscKernel k₁ t * (f (vec3 t y z) : ℂ) +
      (Complex.I / (k₁ : ℂ)) * oscKernel k₁ (-t) * (f (vec3 (-t) y z) : ℂ) -
      (1 / (k₁ : ℂ) ^ 2) * oscKernel k₁ t * (partialDeriv3 1 0 0 f (vec3 t y z) : ℂ) +
      (1 / (k₁ : ℂ) ^ 2) * oscKernel k₁ (-t) * (partialDeriv3 1 0 0 f (vec3 (-t) y z) : ℂ) +
      (Complex.I / (k₁ : ℂ) ^ 3) * oscKernel k₁ t *
        (partialDeriv3 2 0 0 f (vec3 t y z) : ℂ) -
      (Complex.I / (k₁ : ℂ) ^ 3) * oscKernel k₁ (-t) *
        (partialDeriv3 2 0 0 f (vec3 (-t) y z) : ℂ) +
      (Complex.I / (k₁ : ℂ) ^ 3) *
        (∫ x in Ioi t, (partialDeriv3 3 0 0 f (vec3 x y z) : ℂ) * oscKernel k₁ x) +
      (Complex.I / (k₁ : ℂ) ^ 3) *
        (∫ x in Iic (-t), (partialDeriv3 3 0 0 f (vec3 x y z) : ℂ) * oscKernel k₁ x) := by
  have ht0 : 0 < t := zero_lt_one.trans ht1
  have hsm_pd : ∀ i j k : ℕ, ContDiff ℝ ∞ (partialDeriv3 i j k f) := fun i j k ↦
    contDiffOn_univ.mp (contDiffOn_partialDeriv3 isOpen_univ hf_sm.contDiffOn i j k)
  obtain ⟨C0, hC0, hb0⟩ := hf_vmd
  obtain ⟨C100, hC100, hb100⟩ := hpderiv 1 0 0 (by omega)
  obtain ⟨C200, hC200, hb200⟩ := hpderiv 2 0 0 (by omega)
  obtain ⟨C300, hC300, hb300⟩ := hpderiv 3 0 0 (by omega)
  have hs0_ibp := step_tail_ibp_x (y := y) (z := z) hk₁ ht1 le_rfl hf_sm (hsm_pd 1 0 0)
    (fun _ ↦ by simp) hC0 hC100 (fun p hp ↦ by simpa using hb0 p (notMem_empty _) hp)
    (fun p hp ↦ hb100 p (notMem_empty _) hp)
  have hs1_ibp := step_tail_ibp_x (y := y) (z := z) hk₁ ht1 (n := 2) (by omega)
    (hsm_pd 1 0 0) (hsm_pd 2 0 0) (fun _ ↦ by simp) hC100 hC200
    (fun p hp ↦ hb100 p (notMem_empty _) hp) (fun p hp ↦ hb200 p (notMem_empty _) hp)
  have hs2_ibp := step_tail_ibp_x (y := y) (z := z) hk₁ ht1 (n := 3) (by omega)
    (hsm_pd 2 0 0) (hsm_pd 3 0 0) (fun _ ↦ by simp) hC200 hC300
    (fun p hp ↦ hb200 p (notMem_empty _) hp) (fun p hp ↦ hb300 p (notMem_empty _) hp)
  have hc_f0 : Continuous (fun x : ℝ ↦ (f (vec3 x y z) : ℂ) * oscKernel k₁ x) :=
    (Complex.continuous_ofReal.comp (hf_sm.continuous.comp (continuous_vec3_yz y z))).mul
      (continuous_oscKernel k₁)
  have hA_split : Φ (vec2 y z) =
      (∫ x in (-t)..t, (f (vec3 x y z) : ℂ) * oscKernel k₁ x) +
      (-(Complex.I / (k₁ : ℂ)) * oscKernel k₁ t * (f (vec3 t y z) : ℂ) -
        (Complex.I / (k₁ : ℂ)) *
          ∫ x in Ioi t, (partialDeriv3 1 0 0 f (vec3 x y z) : ℂ) * oscKernel k₁ x) +
      ((Complex.I / (k₁ : ℂ)) * oscKernel k₁ (-t) * (f (vec3 (-t) y z) : ℂ) -
        (Complex.I / (k₁ : ℂ)) *
          ∫ x in Iic (-t), (partialDeriv3 1 0 0 f (vec3 x y z) : ℂ) * oscKernel k₁ x) := by
    have hR := ((hs0_ibp.2.add (tendsto_const_nhds (x :=
        ∫ x in (-t)..t, (f (vec3 x y z) : ℂ) * oscKernel k₁ x))).add hs0_ibp.1).congr'
      (by filter_upwards [eventually_ge_atTop t] with R _
          rw [intervalIntegral.integral_add_adjacent_intervals
              (hc_f0.intervalIntegrable (-R) (-t)) (hc_f0.intervalIntegrable (-t) t),
            intervalIntegral.integral_add_adjacent_intervals
              (hc_f0.intervalIntegrable (-R) t) (hc_f0.intervalIntegrable t R)])
    have heq := tendsto_nhds_unique hlimA hR
    rw [heq]; ring
  have h_eq1_ioi : ∫ x in Ioi t, (partialDeriv3 1 0 0 f (vec3 x y z) : ℂ) * oscKernel k₁ x =
      -(Complex.I / (k₁ : ℂ)) * oscKernel k₁ t *
        (partialDeriv3 1 0 0 f (vec3 t y z) : ℂ) -
      (Complex.I / (k₁ : ℂ)) *
        ∫ x in Ioi t, (partialDeriv3 2 0 0 f (vec3 x y z) : ℂ) * oscKernel k₁ x := by
    have hint1 : IntegrableOn (fun x : ℝ ↦
        (partialDeriv3 1 0 0 f (vec3 x y z) : ℂ) * oscKernel k₁ x) (Ioi t) volume :=
      integrableOn_ofReal_mul_oscKernel (((integrableOn_Ioi_inv_sq ht0).const_mul C100).mono'
        ((hsm_pd 1 0 0).continuous.comp (continuous_vec3_yz y z)).aestronglyMeasurable
        (ae_restrict_mem measurableSet_Ioi |>.mono fun x hx ↦ by
          rw [Real.norm_eq_abs]
          have hax : t ≤ |x| := hx.le.trans (le_abs_self x)
          have hge : |x| ≤ ‖vec3 x y z‖ := by simpa using abs_coord3_le_norm (vec3 x y z) 0
          exact (hb100 _ (notMem_empty _) (ht1.trans_le (hax.trans hge))).trans
            ((div_le_div_of_nonneg_left hC100.le (sq_pos_of_pos (ht0.trans hx))
              (by rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg _) hge 2)).trans_eq
              (div_eq_mul_inv _ _)))) k₁
    exact tendsto_nhds_unique
      (intervalIntegral_tendsto_integral_Ioi t hint1 tendsto_id) hs1_ibp.1
  have h_eq1_iic : ∫ x in Iic (-t),
      (partialDeriv3 1 0 0 f (vec3 x y z) : ℂ) * oscKernel k₁ x =
      (Complex.I / (k₁ : ℂ)) * oscKernel k₁ (-t) *
        (partialDeriv3 1 0 0 f (vec3 (-t) y z) : ℂ) -
      (Complex.I / (k₁ : ℂ)) *
        ∫ x in Iic (-t), (partialDeriv3 2 0 0 f (vec3 x y z) : ℂ) * oscKernel k₁ x := by
    have hint1 : IntegrableOn (fun x : ℝ ↦
        (partialDeriv3 1 0 0 f (vec3 x y z) : ℂ) * oscKernel k₁ x) (Iic (-t)) volume :=
      integrableOn_ofReal_mul_oscKernel (((integrableOn_Iic_inv_sq ht0).const_mul C100).mono'
        ((hsm_pd 1 0 0).continuous.comp (continuous_vec3_yz y z)).aestronglyMeasurable
        (ae_restrict_mem measurableSet_Iic |>.mono fun x hx ↦ by
          rw [Real.norm_eq_abs]
          have hax : t ≤ |x| := by linarith [neg_le_abs x, mem_Iic.mp hx]
          have hge : |x| ≤ ‖vec3 x y z‖ := by simpa using abs_coord3_le_norm (vec3 x y z) 0
          have hx_neg : x < 0 := lt_of_le_of_lt hx (neg_lt_zero.mpr ht0)
          exact (hb100 _ (notMem_empty _) (ht1.trans_le (hax.trans hge))).trans
            ((div_le_div_of_nonneg_left hC100.le (sq_pos_of_neg hx_neg)
              (by rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg _) hge 2)).trans_eq
              (div_eq_mul_inv _ _)))) k₁
    exact tendsto_nhds_unique
      (intervalIntegral_tendsto_integral_Iic (-t) hint1 tendsto_neg_atTop_atBot) hs1_ibp.2
  have h_eq2_ioi : ∫ x in Ioi t, (partialDeriv3 2 0 0 f (vec3 x y z) : ℂ) * oscKernel k₁ x =
      -(Complex.I / (k₁ : ℂ)) * oscKernel k₁ t *
        (partialDeriv3 2 0 0 f (vec3 t y z) : ℂ) -
      (Complex.I / (k₁ : ℂ)) *
        ∫ x in Ioi t, (partialDeriv3 3 0 0 f (vec3 x y z) : ℂ) * oscKernel k₁ x := by
    have hint2 : IntegrableOn (fun x : ℝ ↦
        (partialDeriv3 2 0 0 f (vec3 x y z) : ℂ) * oscKernel k₁ x) (Ioi t) volume :=
      integrableOn_ofReal_mul_oscKernel (((integrableOn_Ioi_inv_sq ht0).const_mul C200).mono'
        ((hsm_pd 2 0 0).continuous.comp (continuous_vec3_yz y z)).aestronglyMeasurable
        (ae_restrict_mem measurableSet_Ioi |>.mono fun x hx ↦ by
          rw [Real.norm_eq_abs]
          have hax : t ≤ |x| := hx.le.trans (le_abs_self x)
          have hge : |x| ≤ ‖vec3 x y z‖ := by simpa using abs_coord3_le_norm (vec3 x y z) 0
          have hn_gt : 1 < ‖vec3 x y z‖ := ht1.trans_le (hax.trans hge)
          have hp2 : x ^ 2 ≤ ‖vec3 x y z‖ ^ 3 := by
            calc x ^ 2 = |x| ^ 2 := (sq_abs x).symm
              _ ≤ ‖vec3 x y z‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hge 2
              _ ≤ ‖vec3 x y z‖ ^ 3 := by nlinarith
          exact (hb200 _ (notMem_empty _) hn_gt).trans
            ((div_le_div_of_nonneg_left hC200.le (sq_pos_of_pos (ht0.trans hx)) hp2).trans_eq
              (div_eq_mul_inv _ _)))) k₁
    exact tendsto_nhds_unique
      (intervalIntegral_tendsto_integral_Ioi t hint2 tendsto_id) hs2_ibp.1
  have h_eq2_iic : ∫ x in Iic (-t),
      (partialDeriv3 2 0 0 f (vec3 x y z) : ℂ) * oscKernel k₁ x =
      (Complex.I / (k₁ : ℂ)) * oscKernel k₁ (-t) *
        (partialDeriv3 2 0 0 f (vec3 (-t) y z) : ℂ) -
      (Complex.I / (k₁ : ℂ)) *
        ∫ x in Iic (-t), (partialDeriv3 3 0 0 f (vec3 x y z) : ℂ) * oscKernel k₁ x := by
    have hint2 : IntegrableOn (fun x : ℝ ↦
        (partialDeriv3 2 0 0 f (vec3 x y z) : ℂ) * oscKernel k₁ x) (Iic (-t)) volume :=
      integrableOn_ofReal_mul_oscKernel (((integrableOn_Iic_inv_sq ht0).const_mul C200).mono'
        ((hsm_pd 2 0 0).continuous.comp (continuous_vec3_yz y z)).aestronglyMeasurable
        (ae_restrict_mem measurableSet_Iic |>.mono fun x hx ↦ by
          rw [Real.norm_eq_abs]
          have hax : t ≤ |x| := by linarith [neg_le_abs x, mem_Iic.mp hx]
          have hge : |x| ≤ ‖vec3 x y z‖ := by simpa using abs_coord3_le_norm (vec3 x y z) 0
          have hn_gt : 1 < ‖vec3 x y z‖ := ht1.trans_le (hax.trans hge)
          have hp2 : x ^ 2 ≤ ‖vec3 x y z‖ ^ 3 := by
            calc x ^ 2 = |x| ^ 2 := (sq_abs x).symm
              _ ≤ ‖vec3 x y z‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hge 2
              _ ≤ ‖vec3 x y z‖ ^ 3 := by nlinarith
          have hx_neg : x < 0 := lt_of_le_of_lt hx (neg_lt_zero.mpr ht0)
          exact (hb200 _ (notMem_empty _) hn_gt).trans
            ((div_le_div_of_nonneg_left hC200.le (sq_pos_of_neg hx_neg) hp2).trans_eq
              (div_eq_mul_inv _ _)))) k₁
    exact tendsto_nhds_unique
      (intervalIntegral_tendsto_integral_Iic (-t) hint2 tendsto_neg_atTop_atBot) hs2_ibp.2
  rw [hA_split, h_eq1_ioi, h_eq1_iic, h_eq2_ioi, h_eq2_iic]
  have hkC : (k₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk₁
  field_simp [hkC]
  ring_nf
  rw [show Complex.I ^ 3 = -Complex.I by rw [pow_three, Complex.I_mul_I]; ring, Complex.I_sq]
  ring

private lemma continuous_tail_md4_uncurry {h : Euclid3 → ℝ} {C k₁ : ℝ}
    (hh : Continuous h) (hC : 0 < C) (hb : ∀ p : Euclid3, 1 < ‖p‖ → |h p| ≤ C / ‖p‖ ^ 4)
    (T : Set ℝ) :
    Continuous (Function.uncurry fun y z : ℝ ↦
      ∫ x in T, (h (vec3 x y z) : ℂ) * oscKernel k₁ x) := by
  rw [continuous_iff_continuousAt]; intro yz₀
  let R_yz : ℝ := ‖vec2 yz₀.1 yz₀.2‖ + 2
  obtain ⟨M₀, hM₀⟩ := ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
      (isCompact_closedBall (0 : Euclid2) R_yz)).exists_bound_of_continuousOn
    ((hh.comp (vec3_smooth_all.continuous.comp
      (continuous_fst.prodMk ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp
        continuous_snd |>.prodMk
        ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_snd))))).continuousOn)
  let M : ℝ := max (2 * max M₀ 0) (2 * C) + 1
  have hdom : ∀ yz : ℝ × ℝ, ‖vec2 yz.1 yz.2‖ ≤ R_yz → ∀ x : ℝ,
      |h (vec3 x yz.1 yz.2)| ≤ M * (1 + x ^ 2)⁻¹ := fun yz hyz x ↦ by
    by_cases hx1 : |x| ≤ 1
    · have hmem : (x, vec2 yz.1 yz.2) ∈ Icc (-1 : ℝ) 1 ×ˢ Metric.closedBall 0 R_yz :=
        ⟨abs_le.mp hx1, by simpa [Metric.mem_closedBall, dist_zero_right] using hyz⟩
      have hb0 := hM₀ (x, vec2 yz.1 yz.2) hmem
      simp only [Real.norm_eq_abs, EuclideanSpace.proj] at hb0
      have hb' : |h (vec3 x yz.1 yz.2)| ≤ max M₀ 0 := hb0.trans (le_max_left _ _)
      have hinv : (1 : ℝ) / 2 ≤ (1 + x ^ 2)⁻¹ := by
        rw [one_div]
        exact inv_anti₀ (by positivity) (by nlinarith [(abs_le.mp hx1).1, (abs_le.mp hx1).2])
      calc |h (vec3 x yz.1 yz.2)| ≤ 2 * max M₀ 0 * (1 / 2) := by linarith
        _ ≤ 2 * max M₀ 0 * (1 + x ^ 2)⁻¹ := by gcongr
        _ ≤ M * (1 + x ^ 2)⁻¹ := by
            gcongr; exact (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
    · push Not at hx1
      have h1x : 1 + x ^ 2 ≤ 2 * x ^ 2 := by nlinarith [one_lt_pow₀ hx1 two_ne_zero, sq_abs x]
      have hge : |x| ≤ ‖vec3 x yz.1 yz.2‖ := by
        simpa using abs_coord3_le_norm (vec3 x yz.1 yz.2) 0
      have hn_gt : 1 < ‖vec3 x yz.1 yz.2‖ := hx1.trans_le hge
      have hp4 : x ^ 2 ≤ ‖vec3 x yz.1 yz.2‖ ^ 4 := by
        calc x ^ 2 = |x| ^ 2 := (sq_abs x).symm
          _ ≤ ‖vec3 x yz.1 yz.2‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hge 2
          _ ≤ ‖vec3 x yz.1 yz.2‖ ^ 4 := pow_le_pow_right₀ hn_gt.le (by omega)
      calc |h (vec3 x yz.1 yz.2)| ≤ C / ‖vec3 x yz.1 yz.2‖ ^ 4 := hb _ hn_gt
        _ ≤ C / x ^ 2 := div_le_div_of_nonneg_left hC.le (by nlinarith [sq_abs x]) hp4
        _ = 2 * C * (2 * x ^ 2)⁻¹ := by field_simp
        _ ≤ 2 * C * (1 + x ^ 2)⁻¹ := by gcongr
        _ ≤ M * (1 + x ^ 2)⁻¹ := by
            gcongr; exact (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
  let U : Set (ℝ × ℝ) := {yz | ‖vec2 yz.1 yz.2‖ < R_yz}
  have hU_open : IsOpen U := isOpen_lt continuous_vec2_prod.norm continuous_const
  have hyz_mem : yz₀ ∈ U := by dsimp [U, R_yz]; linarith
  exact (continuousOn_of_dominated (bound := fun x ↦ M * (1 + x ^ 2)⁻¹)
    (fun yz _ ↦ ((Complex.continuous_ofReal.comp (hh.comp
      (continuous_vec3_yz yz.1 yz.2))).mul (continuous_oscKernel k₁)).aestronglyMeasurable)
    (fun yz hyz ↦ Filter.Eventually.of_forall fun x ↦ by
      simpa [norm_oscKernel, Real.norm_eq_abs] using hdom yz (le_of_lt hyz) x)
    (Integrable.const_mul integrable_inv_one_add_sq M).integrableOn
    (Filter.Eventually.of_forall fun x ↦ ((Complex.continuous_ofReal.comp
      (hh.comp (vec3_smooth_all.continuous.comp
        (show Continuous fun yz : ℝ × ℝ ↦ (x, yz) from
          continuous_const.prodMk continuous_id)))).mul
      continuous_const).continuousOn)).continuousAt (hU_open.mem_nhds hyz_mem)

private lemma continuous_box_x_uncurry {f : Euclid3 → ℝ} (hf : Continuous f)
    {k₁ t : ℝ} (ht0 : 0 < t) :
    Continuous (Function.uncurry fun y z : ℝ ↦
      ∫ x in (-t)..t, (f (vec3 x y z) : ℂ) * oscKernel k₁ x) := by
  have h1 : (Function.uncurry fun y z : ℝ ↦
      ∫ x in (-t)..t, (f (vec3 x y z) : ℂ) * oscKernel k₁ x) = fun yz : ℝ × ℝ ↦
      ∫ x in Ioc (-t) t, (f (vec3 x yz.1 yz.2) : ℂ) * oscKernel k₁ x :=
    funext fun yz ↦ intervalIntegral.integral_of_le (by linarith)
  rw [h1, continuous_iff_continuousAt]; intro yz₀
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := -t) (b := t)).prod
      (isCompact_closedBall yz₀ 1)).exists_bound_of_continuousOn
    ((Complex.continuous_ofReal.comp (hf.comp vec3_smooth_all.continuous)).mul
      ((continuous_oscKernel k₁).comp continuous_fst)).continuousOn
  exact (continuousOn_of_dominated (bound := fun _ : ℝ ↦ max M 0)
    (fun yz _ ↦ (((Complex.continuous_ofReal.comp (hf.comp
      (continuous_vec3_yz yz.1 yz.2))).mul
      (continuous_oscKernel k₁)).continuousOn.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self).aestronglyMeasurable)
    (fun yz hyz ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact (hM (x, yz) ⟨Ioc_subset_Icc_self hx, hyz⟩).trans (le_max_left M 0))
    (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    (Filter.Eventually.of_forall fun x ↦ ((Complex.continuous_ofReal.comp
      (hf.comp (vec3_smooth_all.continuous.comp
        (show Continuous fun yz : ℝ × ℝ ↦ (x, yz) from continuous_const.prodMk continuous_id)))).mul
      continuous_const).continuousOn)).continuousAt
    (Metric.closedBall_mem_nhds yz₀ zero_lt_one)

private lemma mid_sub_box3_norm_le {f : Euclid3 → ℝ} {Φ : Euclid2 → ℂ}
    {C200 C300 Bbnd k₁ k₂ k₃ r s t : ℝ}
    (hk₁ : k₁ ≠ 0) (hf_sm : ContDiff ℝ ∞ f) (hf_vmd : IsVeryModerateDecrease3D ∅ f)
    (hpderiv : ∀ i j k : ℕ, 1 ≤ i + j + k →
      IsModerateDecreaseN3D (i + j + k + 1) ∅ (partialDeriv3 i j k f))
    (hcA : Continuous Φ)
    (hlimA : ∀ y z : ℝ,
      Tendsto (fun R : ℝ ↦ ∫ x in (-R)..R, (f (vec3 x y z) : ℂ) * oscKernel k₁ x)
        atTop (𝓝 (Φ (vec2 y z))))
    (hC200 : 0 < C200)
    (hb200 : ∀ p ∈ (∅ : Set Euclid3)ᶜ, 1 < ‖p‖ → |partialDeriv3 2 0 0 f p| ≤ C200 / ‖p‖ ^ 3)
    (hC300 : 0 < C300)
    (hb300 : ∀ p ∈ (∅ : Set Euclid3)ᶜ, 1 < ‖p‖ → |partialDeriv3 3 0 0 f p| ≤ C300 / ‖p‖ ^ 4)
    (hbnd_x : ∀ x : ℝ, 1 < |x| → ∀ s r : ℝ, 0 ≤ s → 0 ≤ r →
      ‖∫ z in (-r)..r, (∫ y in (-s)..s, (f (vec3 x y z) : ℂ) * oscKernel k₂ y) * oscKernel k₃ z‖ ≤
        Bbnd / |x| ∧
      ‖∫ z in (-r)..r,
          (∫ y in (-s)..s, (partialDeriv3 1 0 0 f (vec3 x y z) : ℂ) * oscKernel k₂ y) *
          oscKernel k₃ z‖ ≤ Bbnd / |x|)
    (hr : 0 ≤ r) (hs : 2 ≤ s) (ht : 2 ≤ t) :
    ‖(∫ z in (-r)..r, (∫ y in (-s)..s, Φ (vec2 y z) * oscKernel k₂ y) * oscKernel k₃ z) -
        (∫ z in (-r)..r, (∫ y in (-s)..s,
          (∫ x in (-t)..t, (f (vec3 x y z) : ℂ) * oscKernel k₁ x) * oscKernel k₂ y) *
          oscKernel k₃ z)‖ ≤
      ((2 / |k₁|) * Bbnd + (2 / |k₁| ^ 2) * Bbnd +
        (2 / |k₁| ^ 3) * (C200 * Real.pi ^ 2) +
        (2 / |k₁| ^ 3) * ((8 * Real.pi * C300) * Real.pi ^ 2)) / t := by
  have hs0 : 0 < s := by linarith
  have ht1 : 1 < t := by linarith
  have ht0 : 0 < t := by linarith
  have hsm_pd : ∀ i j k : ℕ, ContDiff ℝ ∞ (partialDeriv3 i j k f) := fun i j k ↦
    contDiffOn_univ.mp (contDiffOn_partialDeriv3 isOpen_univ hf_sm.contDiffOn i j k)
  let doubleInt : (ℝ → ℝ → ℂ) → ℂ := fun H ↦
    ∫ z in (-r)..r, (∫ y in (-s)..s, H y z * oscKernel k₂ y) * oscKernel k₃ z
  have hdouble_cont : ∀ {H : ℝ → ℝ → ℂ}, Continuous (Function.uncurry H) →
      Continuous (fun z : ℝ ↦ (∫ y in (-s)..s, H y z * oscKernel k₂ y) * oscKernel k₃ z) :=
    fun hHc ↦ (continuous_intervalIntegral_complex_prod hHc k₂ (-s) s).mul (continuous_oscKernel k₃)
  have huc_add : ∀ {A B : ℝ → ℝ → ℂ}, Continuous (Function.uncurry A) →
      Continuous (Function.uncurry B) → Continuous (Function.uncurry fun y z ↦ A y z + B y z) :=
    fun hA hB ↦ hA.add hB
  have huc_neg : ∀ {A : ℝ → ℝ → ℂ}, Continuous (Function.uncurry A) →
      Continuous (Function.uncurry fun y z ↦ -A y z) := fun hA ↦ hA.neg
  have hdouble_add : ∀ {H₁ H₂ : ℝ → ℝ → ℂ}, Continuous (Function.uncurry H₁) →
      Continuous (Function.uncurry H₂) →
      doubleInt (fun y z ↦ H₁ y z + H₂ y z) = doubleInt H₁ + doubleInt H₂ :=
    fun {H₁ H₂} hc1 hc2 ↦ by
      dsimp [doubleInt]
      have hin : ∀ z : ℝ, (∫ y in (-s)..s, (H₁ y z + H₂ y z) * oscKernel k₂ y) *
          oscKernel k₃ z =
          (∫ y in (-s)..s, H₁ y z * oscKernel k₂ y) * oscKernel k₃ z +
          (∫ y in (-s)..s, H₂ y z * oscKernel k₂ y) * oscKernel k₃ z := fun z ↦ by
        have hi1 : Continuous (fun y : ℝ ↦ H₁ y z * oscKernel k₂ y) :=
          (hc1.comp (show Continuous fun y : ℝ ↦ (y, z) from
            continuous_id.prodMk continuous_const)).mul (continuous_oscKernel k₂)
        have hi2 : Continuous (fun y : ℝ ↦ H₂ y z * oscKernel k₂ y) :=
          (hc2.comp (show Continuous fun y : ℝ ↦ (y, z) from
            continuous_id.prodMk continuous_const)).mul (continuous_oscKernel k₂)
        simp_rw [add_mul]
        rw [intervalIntegral.integral_add (hi1.intervalIntegrable _ _)
          (hi2.intervalIntegrable _ _), add_mul]
      rw [intervalIntegral.integral_congr fun z _ ↦ hin z]
      exact intervalIntegral.integral_add ((hdouble_cont hc1).intervalIntegrable _ _)
        ((hdouble_cont hc2).intervalIntegrable _ _)
  have hdouble_smul : ∀ (c : ℂ) {H : ℝ → ℝ → ℂ},
      doubleInt (fun y z ↦ c * H y z) = c * doubleInt H := fun c {H} ↦ by
    dsimp [doubleInt]
    have hin : ∀ z : ℝ, (∫ y in (-s)..s, (c * H y z) * oscKernel k₂ y) * oscKernel k₃ z =
        c * ((∫ y in (-s)..s, H y z * oscKernel k₂ y) * oscKernel k₃ z) := fun z ↦ by
      simp_rw [mul_assoc, intervalIntegral.integral_const_mul]; ring
    rw [intervalIntegral.integral_congr fun z _ ↦ hin z, intervalIntegral.integral_const_mul]
  have htail3_cont : ∀ (T : Set ℝ),
      Continuous (Function.uncurry fun y z : ℝ ↦
        ∫ x in T, (partialDeriv3 3 0 0 f (vec3 x y z) : ℂ) * oscKernel k₁ x) :=
    continuous_tail_md4_uncurry (hsm_pd 3 0 0).continuous hC300
      (fun p hp ↦ hb300 p (notMem_empty _) hp)
  let H_A : ℝ → ℝ → ℂ := fun y z ↦ Φ (vec2 y z)
  let H_box : ℝ → ℝ → ℂ := fun y z ↦ ∫ x in (-t)..t, (f (vec3 x y z) : ℂ) * oscKernel k₁ x
  have hc_HA : Continuous (Function.uncurry H_A) := hcA.comp continuous_vec2_prod
  have hc_Hbox : Continuous (Function.uncurry H_box) :=
    continuous_box_x_uncurry hf_sm.continuous ht0
  have hdiff_eq : doubleInt H_A - doubleInt H_box = doubleInt (fun y z ↦ H_A y z - H_box y z) := by
    have h := hdouble_add hc_HA (huc_neg hc_Hbox)
    have hneg : doubleInt (fun y z ↦ -H_box y z) = -doubleInt H_box := by
      simpa using hdouble_smul (-1) (H := H_box)
    simp only [sub_eq_add_neg] at h ⊢; rw [h, hneg]
  have hc_sl : ∀ g : Euclid3 → ℝ, ContDiff ℝ ∞ g → ∀ x₀ : ℝ,
      Continuous (Function.uncurry fun y z : ℝ ↦ (g (vec3 x₀ y z) : ℂ)) :=
    fun g hg x₀ ↦ Complex.continuous_ofReal.comp (hg.continuous.comp
      (vec3_smooth_all.continuous.comp
        (show Continuous fun yz : ℝ × ℝ ↦ (x₀, yz) from continuous_const.prodMk continuous_id)))
  let T1 : ℝ → ℝ → ℂ := fun y z ↦
    (-(Complex.I / (k₁ : ℂ)) * oscKernel k₁ t) * (f (vec3 t y z) : ℂ)
  let T2 : ℝ → ℝ → ℂ := fun y z ↦
    ((Complex.I / (k₁ : ℂ)) * oscKernel k₁ (-t)) * (f (vec3 (-t) y z) : ℂ)
  let T3 : ℝ → ℝ → ℂ := fun y z ↦
    (-(1 / (k₁ : ℂ) ^ 2) * oscKernel k₁ t) * (partialDeriv3 1 0 0 f (vec3 t y z) : ℂ)
  let T4 : ℝ → ℝ → ℂ := fun y z ↦
    ((1 / (k₁ : ℂ) ^ 2) * oscKernel k₁ (-t)) * (partialDeriv3 1 0 0 f (vec3 (-t) y z) : ℂ)
  let T5 : ℝ → ℝ → ℂ := fun y z ↦
    ((Complex.I / (k₁ : ℂ) ^ 3) * oscKernel k₁ t) * (partialDeriv3 2 0 0 f (vec3 t y z) : ℂ)
  let T6 : ℝ → ℝ → ℂ := fun y z ↦
    (-(Complex.I / (k₁ : ℂ) ^ 3) * oscKernel k₁ (-t)) *
      (partialDeriv3 2 0 0 f (vec3 (-t) y z) : ℂ)
  let T7 : ℝ → ℝ → ℂ := fun y z ↦ (Complex.I / (k₁ : ℂ) ^ 3) *
    ∫ x in Ioi t, (partialDeriv3 3 0 0 f (vec3 x y z) : ℂ) * oscKernel k₁ x
  let T8 : ℝ → ℝ → ℂ := fun y z ↦ (Complex.I / (k₁ : ℂ) ^ 3) *
    ∫ x in Iic (-t), (partialDeriv3 3 0 0 f (vec3 x y z) : ℂ) * oscKernel k₁ x
  have hc1 : Continuous (Function.uncurry T1) := continuous_const.mul (hc_sl f hf_sm t)
  have hc2 : Continuous (Function.uncurry T2) := continuous_const.mul (hc_sl f hf_sm (-t))
  have hc3 : Continuous (Function.uncurry T3) := continuous_const.mul (hc_sl _ (hsm_pd 1 0 0) t)
  have hc4 : Continuous (Function.uncurry T4) := continuous_const.mul (hc_sl _ (hsm_pd 1 0 0) (-t))
  have hc5 : Continuous (Function.uncurry T5) := continuous_const.mul (hc_sl _ (hsm_pd 2 0 0) t)
  have hc6 : Continuous (Function.uncurry T6) := continuous_const.mul (hc_sl _ (hsm_pd 2 0 0) (-t))
  have hc7 : Continuous (Function.uncurry T7) := continuous_const.mul (htail3_cont (Ioi t))
  have hc8 : Continuous (Function.uncurry T8) := continuous_const.mul (htail3_cont (Iic (-t)))
  have hc12 := huc_add hc1 hc2
  have hc13 := huc_add hc12 hc3
  have hc14 := huc_add hc13 hc4
  have hc15 := huc_add hc14 hc5
  have hc16 := huc_add hc15 hc6
  have hc17 := huc_add hc16 hc7
  have hfun8 : (fun y z ↦ H_A y z - H_box y z) =
      fun y z ↦ ((((((T1 y z + T2 y z) + T3 y z) + T4 y z) + T5 y z) + T6 y z) + T7 y z) +
        T8 y z := funext fun y ↦ funext fun z ↦ by
    dsimp only [H_A, H_box, T1, T2, T3, T4, T5, T6, T7, T8]
    rw [sliceA_ibp3_sub_box hk₁ ht1 hf_sm hf_vmd hpderiv (hlimA y z)]; ring
  change ‖doubleInt H_A - doubleInt H_box‖ ≤ _
  rw [hdiff_eq, hfun8,
    hdouble_add hc17 hc8, hdouble_add hc16 hc7, hdouble_add hc15 hc6,
    hdouble_add hc14 hc5, hdouble_add hc13 hc4, hdouble_add hc12 hc3,
    hdouble_add hc1 hc2]
  have hb_1 : ‖doubleInt T1‖ ≤ (1 / |k₁|) * (Bbnd / t) := by
    rw [hdouble_smul, norm_mul, show ‖-(Complex.I / (k₁ : ℂ)) * oscKernel k₁ t‖ = 1 / |k₁| by
      simp [Complex.norm_I, Complex.norm_real, norm_oscKernel]]
    have h := (hbnd_x t (by simpa [abs_of_pos ht0] using ht1) s r hs0.le hr).1
    rw [abs_of_pos ht0] at h; exact mul_le_mul_of_nonneg_left h (by positivity)
  have hb_2 : ‖doubleInt T2‖ ≤ (1 / |k₁|) * (Bbnd / t) := by
    rw [hdouble_smul, norm_mul, show ‖(Complex.I / (k₁ : ℂ)) * oscKernel k₁ (-t)‖ = 1 / |k₁| by
      simp [Complex.norm_I, Complex.norm_real, norm_oscKernel]]
    have h := (hbnd_x (-t) (by simpa [abs_neg, abs_of_pos ht0] using ht1) s r hs0.le hr).1
    rw [abs_neg, abs_of_pos ht0] at h; exact mul_le_mul_of_nonneg_left h (by positivity)
  have hb_3 : ‖doubleInt T3‖ ≤ (1 / |k₁| ^ 2) * (Bbnd / t) := by
    rw [hdouble_smul, norm_mul, show ‖-(1 / (k₁ : ℂ) ^ 2) * oscKernel k₁ t‖ = 1 / |k₁| ^ 2 by
      simp [Complex.norm_real, norm_oscKernel]]
    have h := (hbnd_x t (by simpa [abs_of_pos ht0] using ht1) s r hs0.le hr).2
    rw [abs_of_pos ht0] at h; exact mul_le_mul_of_nonneg_left h (by positivity)
  have hb_4 : ‖doubleInt T4‖ ≤ (1 / |k₁| ^ 2) * (Bbnd / t) := by
    rw [hdouble_smul, norm_mul, show ‖(1 / (k₁ : ℂ) ^ 2) * oscKernel k₁ (-t)‖ = 1 / |k₁| ^ 2 by
      simp [Complex.norm_real, norm_oscKernel]]
    have h := (hbnd_x (-t) (by simpa [abs_neg, abs_of_pos ht0] using ht1) s r hs0.le hr).2
    rw [abs_neg, abs_of_pos ht0] at h; exact mul_le_mul_of_nonneg_left h (by positivity)
  have hbulk_200 : ∀ x₀ : ℝ, |x₀| = t →
      ‖doubleInt (fun y z ↦ (partialDeriv3 2 0 0 f (vec3 x₀ y z) : ℂ))‖ ≤
        C200 * Real.pi ^ 2 / t := fun x₀ hx₀ ↦ by
    have hpt_200 : ∀ y z : ℝ,
        ‖(partialDeriv3 2 0 0 f (vec3 x₀ y z) : ℂ) * oscKernel k₂ y‖ ≤
          C200 / (t ^ 2 + y ^ 2 + z ^ 2) ^ (3 / 2 : ℝ) := fun y z ↦ by
      rw [norm_mul, norm_oscKernel, mul_one, Complex.norm_real, Real.norm_eq_abs]
      have hge : t ≤ ‖vec3 x₀ y z‖ :=
        hx₀ ▸ (by simpa using abs_coord3_le_norm (vec3 x₀ y z) 0)
      have hpow : ‖vec3 x₀ y z‖ ^ 3 = (t ^ 2 + y ^ 2 + z ^ 2) ^ (3 / 2 : ℝ) := by
        have h2 : t ^ 2 + y ^ 2 + z ^ 2 = ‖vec3 x₀ y z‖ ^ 2 := by
          rw [← hx₀, sq_abs, norm_vec3_sq]
        rw [h2, ← Real.rpow_natCast ‖vec3 x₀ y z‖ 2, ← Real.rpow_mul (norm_nonneg _),
          show ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [← hpow]; exact hb200 _ (notMem_empty _) (ht1.trans_le hge)
    have hc_in : Continuous (fun z : ℝ ↦
        ‖∫ y in (-s)..s, (partialDeriv3 2 0 0 f (vec3 x₀ y z) : ℂ) * oscKernel k₂ y‖) :=
      (continuous_intervalIntegral_prod
        (g := fun y z ↦ partialDeriv3 2 0 0 f (vec3 x₀ y z))
        ((hsm_pd 2 0 0).continuous.comp (vec3_smooth_all.continuous.comp
          (show Continuous fun yz : ℝ × ℝ ↦ (x₀, yz) from
            continuous_const.prodMk continuous_id))) k₂ (-s) s).norm
    have hc_dm : Continuous (fun z : ℝ ↦
        ∫ y in (-s)..s, C200 / (t ^ 2 + y ^ 2 + z ^ 2) ^ (3 / 2 : ℝ)) :=
      continuous_intervalIntegral_real_prod (continuous_rpow32_uncurry C200 ht0) (-s) s
    calc ‖doubleInt (fun y z ↦ (partialDeriv3 2 0 0 f (vec3 x₀ y z) : ℂ))‖
        ≤ ∫ z in (-r)..r,
            ‖∫ y in (-s)..s, (partialDeriv3 2 0 0 f (vec3 x₀ y z) : ℂ) * oscKernel k₂ y‖ :=
          (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans_eq
            (intervalIntegral.integral_congr fun _ _ ↦ by simp [norm_oscKernel])
      _ ≤ ∫ z in (-r)..r, ∫ y in (-s)..s, C200 / (t ^ 2 + y ^ 2 + z ^ 2) ^ (3 / 2 : ℝ) :=
          intervalIntegral.integral_mono_on (by linarith) (hc_in.intervalIntegrable _ _)
            (hc_dm.intervalIntegrable _ _) fun z _ ↦
              (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans
                (intervalIntegral.integral_mono_on (by linarith)
                  ((((hc_sl _ (hsm_pd 2 0 0) x₀).comp
                    (show Continuous fun y : ℝ ↦ (y, z) from
                      continuous_id.prodMk continuous_const)).mul
                    (continuous_oscKernel k₂)).norm.intervalIntegrable _ _)
                  (((continuous_rpow32_uncurry C200 ht0).comp
                    (show Continuous fun y : ℝ ↦ (y, z) from
                      continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
                  fun y _ ↦ hpt_200 y z)
      _ ≤ C200 * Real.pi ^ 2 / t :=
          double_intervalIntegral_inv_rpow32_le hC200.le ht0 hs0.le hr
  have hb_5 : ‖doubleInt T5‖ ≤ (1 / |k₁| ^ 3) * (C200 * Real.pi ^ 2 / t) := by
    rw [hdouble_smul, norm_mul, show ‖(Complex.I / (k₁ : ℂ) ^ 3) * oscKernel k₁ t‖ = 1 / |k₁| ^ 3 by
      simp [Complex.norm_I, Complex.norm_real, norm_oscKernel]]
    exact mul_le_mul_of_nonneg_left (hbulk_200 t (abs_of_pos ht0)) (by positivity)
  have hb_6 : ‖doubleInt T6‖ ≤ (1 / |k₁| ^ 3) * (C200 * Real.pi ^ 2 / t) := by
    rw [hdouble_smul, norm_mul,
      show ‖-(Complex.I / (k₁ : ℂ) ^ 3) * oscKernel k₁ (-t)‖ = 1 / |k₁| ^ 3 by
        simp [Complex.norm_I, Complex.norm_real, norm_oscKernel]]
    exact mul_le_mul_of_nonneg_left
      (hbulk_200 (-t) (by rw [abs_neg, abs_of_pos ht0])) (by positivity)
  have htail_300 : ∀ (S_x : Set ℝ),
      (∀ y z : ℝ, ‖∫ x in S_x, (partialDeriv3 3 0 0 f (vec3 x y z) : ℂ) * oscKernel k₁ x‖ ≤
        (8 * Real.pi * C300) / (t ^ 2 + y ^ 2 + z ^ 2) ^ (3 / 2 : ℝ)) →
      ‖doubleInt (fun y z ↦
          ∫ x in S_x, (partialDeriv3 3 0 0 f (vec3 x y z) : ℂ) * oscKernel k₁ x)‖ ≤
        ((8 * Real.pi * C300) * Real.pi ^ 2) / t := fun S_x hpt_S ↦ by
    have hc_S := htail3_cont S_x
    have hc_in : Continuous (fun z : ℝ ↦ ‖∫ y in (-s)..s,
        (∫ x in S_x, (partialDeriv3 3 0 0 f (vec3 x y z) : ℂ) * oscKernel k₁ x) *
        oscKernel k₂ y‖) :=
      (continuous_intervalIntegral_complex_prod hc_S k₂ (-s) s).norm
    have hc_dm : Continuous (fun z : ℝ ↦
        ∫ y in (-s)..s, (8 * Real.pi * C300) / (t ^ 2 + y ^ 2 + z ^ 2) ^ (3 / 2 : ℝ)) :=
      continuous_intervalIntegral_real_prod (continuous_rpow32_uncurry (8 * Real.pi * C300) ht0)
        (-s) s
    calc ‖doubleInt (fun y z ↦
          ∫ x in S_x, (partialDeriv3 3 0 0 f (vec3 x y z) : ℂ) * oscKernel k₁ x)‖
        ≤ ∫ z in (-r)..r, ‖∫ y in (-s)..s,
            (∫ x in S_x, (partialDeriv3 3 0 0 f (vec3 x y z) : ℂ) * oscKernel k₁ x) *
            oscKernel k₂ y‖ :=
          (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans_eq
            (intervalIntegral.integral_congr fun _ _ ↦ by simp [norm_oscKernel])
      _ ≤ ∫ z in (-r)..r,
            ∫ y in (-s)..s, (8 * Real.pi * C300) / (t ^ 2 + y ^ 2 + z ^ 2) ^ (3 / 2 : ℝ) :=
          intervalIntegral.integral_mono_on (by linarith) (hc_in.intervalIntegrable _ _)
            (hc_dm.intervalIntegrable _ _) fun z _ ↦
              (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans
                (intervalIntegral.integral_mono_on (by linarith)
                  (((hc_S.comp (show Continuous fun y : ℝ ↦ (y, z) from
                    continuous_id.prodMk continuous_const)).mul
                    (continuous_oscKernel k₂)).norm.intervalIntegrable _ _)
                  (((continuous_rpow32_uncurry (8 * Real.pi * C300) ht0).comp
                    (show Continuous fun y : ℝ ↦ (y, z) from
                      continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
                  fun y _ ↦ by simpa [norm_oscKernel] using hpt_S y z)
      _ ≤ (8 * Real.pi * C300) * Real.pi ^ 2 / t :=
          double_intervalIntegral_inv_rpow32_le (by positivity) ht0 hs0.le hr
  have hb_7 : ‖doubleInt T7‖ ≤ (1 / |k₁| ^ 3) * (((8 * Real.pi * C300) * Real.pi ^ 2) / t) := by
    rw [hdouble_smul, norm_mul, show ‖Complex.I / (k₁ : ℂ) ^ 3‖ = 1 / |k₁| ^ 3 by
      simp [Complex.norm_I, Complex.norm_real]]
    exact mul_le_mul_of_nonneg_left (htail_300 (Ioi t) fun y z ↦
      (tail_Ioi_md4_le (hsm_pd 3 0 0).continuous hC300
        (fun p hp ↦ hb300 p (notMem_empty _) hp) ht1 k₁ (y := y) (z := z)).1) (by positivity)
  have hb_8 : ‖doubleInt T8‖ ≤ (1 / |k₁| ^ 3) * (((8 * Real.pi * C300) * Real.pi ^ 2) / t) := by
    rw [hdouble_smul, norm_mul, show ‖Complex.I / (k₁ : ℂ) ^ 3‖ = 1 / |k₁| ^ 3 by
      simp [Complex.norm_I, Complex.norm_real]]
    exact mul_le_mul_of_nonneg_left (htail_300 (Iic (-t)) fun y z ↦
      (tail_Ioi_md4_le (hsm_pd 3 0 0).continuous hC300
        (fun p hp ↦ hb300 p (notMem_empty _) hp) ht1 k₁ (y := y) (z := z)).2) (by positivity)
  have htri8 : ‖((((((doubleInt T1 + doubleInt T2) + doubleInt T3) + doubleInt T4) +
        doubleInt T5) + doubleInt T6) + doubleInt T7) + doubleInt T8‖ ≤
      ‖doubleInt T1‖ + ‖doubleInt T2‖ + ‖doubleInt T3‖ + ‖doubleInt T4‖ +
      ‖doubleInt T5‖ + ‖doubleInt T6‖ + ‖doubleInt T7‖ + ‖doubleInt T8‖ := by
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  exact htri8.trans ((add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add (add_le_add hb_1 hb_2) hb_3) hb_4) hb_5) hb_6) hb_7) hb_8).trans_eq (by ring))

/-! ### 3. Unified Assembly and Proofs of `normal5` and `normal5quasi` -/

private theorem fourier3D_of_slicesConclusion {f : Euclid3 → ℝ} {k₁ k₂ k₃ : ℝ}
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (hk₃ : k₃ ≠ 0)
    (hf_sm : ContDiff ℝ ∞ f) (hf_vmd : IsVeryModerateDecrease3D ∅ f)
    (hpderiv : ∀ i j k : ℕ, 1 ≤ i + j + k →
      IsModerateDecreaseN3D (i + j + k + 1) ∅ (partialDeriv3 i j k f))
    (hslices : FourierSlices3DConclusion f k₁ k₂ k₃) :
    Fourier3DConclusion f k₁ k₂ k₃ := by
  rcases hslices with ⟨hlimA, _, _, hcA, hcB, hcC, hmdA, hmdB, hmdC, _, _, _,
    hcF, hcG, hcH, hmdF, hmdG, hmdH, hFid, hGid, hHid⟩
  obtain ⟨hintA, hA_F, hA_G⟩ := integrable_and_fubini_of_md3 hcA hmdA k₂ k₃
  obtain ⟨hintB, hB_F, hB_H⟩ := integrable_and_fubini_of_md3 hcB hmdB k₁ k₃
  obtain ⟨hintC, _, hC_H⟩ := integrable_and_fubini_of_md3 hcC hmdC k₁ k₂
  have hintF := integrable_mul_oscKernel_of_continuous_isModerateDecrease1DC hcF hmdF k₃
  have hintG := integrable_mul_oscKernel_of_continuous_isModerateDecrease1DC hcG hmdG k₂
  have hintH := integrable_mul_oscKernel_of_continuous_isModerateDecrease1DC hcH hmdH k₁
  have heq_AF : fourier3D_A f k₁ k₂ k₃ = fourier3D_F f k₁ k₂ k₃ :=
    hA_F.trans (integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only; rw [← (hFid z).1]))
  have heq_AG : fourier3D_A f k₁ k₂ k₃ = fourier3D_G f k₁ k₂ k₃ :=
    hA_G.trans (integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [← (hGid y).1]))
  have heq_BF : fourier3D_B f k₁ k₂ k₃ = fourier3D_F f k₁ k₂ k₃ :=
    hB_F.trans (integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only; rw [← (hFid z).2]))
  have heq_BH : fourier3D_B f k₁ k₂ k₃ = fourier3D_H f k₁ k₂ k₃ :=
    hB_H.trans (integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [← (hHid x).1]))
  have heq_CH : fourier3D_C f k₁ k₂ k₃ = fourier3D_H f k₁ k₂ k₃ :=
    hC_H.trans (integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [← (hHid x).2]))
  obtain ⟨CA, hCA, hbA⟩ := hmdA
  obtain ⟨C200, hC200, hb200⟩ := hpderiv 2 0 0 (by omega)
  obtain ⟨C300, hC300, hb300⟩ := hpderiv 3 0 0 (by omega)
  obtain ⟨Bbnd, hBbnd, hbnd_x⟩ := norm_double_yz_boundary_x_le hk₂ hk₃ hf_sm hf_vmd hpderiv
  have hunif_box : ∃ K₁ > 0, ∃ K₂ > 0, ∀ (r s t : ℝ), 0 ≤ r → 2 ≤ s → 2 ≤ t →
      ‖(∫ z in (-r)..r, fourierPlaneF3 f k₁ k₂ z * oscKernel k₃ z) -
        (∫ z in (-r)..r, (∫ y in (-s)..s,
          (∫ x in (-t)..t, (f (vec3 x y z) : ℂ) * oscKernel k₁ x) * oscKernel k₂ y) *
          oscKernel k₃ z)‖ ≤ K₁ / s + K₂ / t := by
    let K₁ : ℝ := 4 * Real.pi ^ 2 * CA
    let K₂ : ℝ := (2 / |k₁|) * Bbnd + (2 / |k₁| ^ 2) * Bbnd +
      (2 / |k₁| ^ 3) * (C200 * Real.pi ^ 2) +
      (2 / |k₁| ^ 3) * ((8 * Real.pi * C300) * Real.pi ^ 2)
    refine ⟨K₁, by positivity, K₂, by positivity, fun r s t hr hs ht ↦ ?_⟩
    let mid : ℂ := ∫ z in (-r)..r,
      (∫ y in (-s)..s, fourierSliceA3 f k₁ (vec2 y z) * oscKernel k₂ y) * oscKernel k₃ z
    have hD1 : ‖(∫ z in (-r)..r, fourierPlaneF3 f k₁ k₂ z * oscKernel k₃ z) - mid‖ ≤ K₁ / s :=
      plane_sub_mid_norm_le hcA hcF hCA (fun q hq ↦ hbA q (notMem_empty _) hq)
        (fun z ↦ (hFid z).1) hr hs
    have hD2 : ‖mid - (∫ z in (-r)..r, (∫ y in (-s)..s,
        (∫ x in (-t)..t, (f (vec3 x y z) : ℂ) * oscKernel k₁ x) * oscKernel k₂ y) *
        oscKernel k₃ z)‖ ≤ K₂ / t :=
      mid_sub_box3_norm_le hk₁ hf_sm hf_vmd hpderiv hcA hlimA hC200 hb200 hC300 hb300 hbnd_x
        hr hs ht
    calc ‖(∫ z in (-r)..r, fourierPlaneF3 f k₁ k₂ z * oscKernel k₃ z) -
            (∫ z in (-r)..r, (∫ y in (-s)..s,
              (∫ x in (-t)..t, (f (vec3 x y z) : ℂ) * oscKernel k₁ x) * oscKernel k₂ y) *
              oscKernel k₃ z)‖
        = ‖((∫ z in (-r)..r, fourierPlaneF3 f k₁ k₂ z * oscKernel k₃ z) - mid) +
            (mid - (∫ z in (-r)..r, (∫ y in (-s)..s,
              (∫ x in (-t)..t, (f (vec3 x y z) : ℂ) * oscKernel k₁ x) * oscKernel k₂ y) *
              oscKernel k₃ z))‖ := by ring_nf
      _ ≤ _ := norm_add_le _ _
      _ ≤ K₁ / s + K₂ / t := add_le_add hD1 hD2
  refine ⟨hintA, hintB, hintC, hintF, hintG, hintH,
    heq_AF, heq_BF, heq_CH.trans (heq_BH.symm.trans heq_BF),
    heq_AG.symm.trans heq_AF, heq_BH.symm.trans heq_BF, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨K₁, _, K₂, _, hbox⟩ := hunif_box
  have hlim_F := Metric.tendsto_nhds.mp
    (intervalIntegral_tendsto_integral hintF tendsto_neg_atTop_atBot tendsto_id) (ε / 3)
    (by positivity)
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp hlim_F
  let S₀ : ℝ := max 2 (3 * K₁ / ε + 1)
  let T₀ : ℝ := max 2 (3 * K₂ / ε + 1)
  filter_upwards [Filter.prod_mem_prod (eventually_ge_atTop (max R₀ 0))
    (Filter.prod_mem_prod (eventually_ge_atTop S₀) (eventually_ge_atTop T₀))] with p hp
  rcases p with ⟨r, s, t⟩
  have hr0 : 0 ≤ r := (le_max_right R₀ 0).trans hp.1
  have hrR : R₀ ≤ r := (le_max_left R₀ 0).trans hp.1
  have hs2 : 2 ≤ s := (le_max_left 2 _).trans hp.2.1
  have ht2 : 2 ≤ t := (le_max_left 2 _).trans hp.2.2
  have hs_gt : 3 * K₁ / ε < s := (lt_add_one _).trans_le ((le_max_right 2 _).trans hp.2.1)
  have ht_gt : 3 * K₂ / ε < t := (lt_add_one _).trans_le ((le_max_right 2 _).trans hp.2.2)
  have h1 : K₁ / s < ε / 3 := by
    rw [div_lt_iff₀ (by linarith)]
    have := (div_lt_iff₀ hε).mp hs_gt
    linarith
  have h2 : K₂ / t < ε / 3 := by
    rw [div_lt_iff₀ (by linarith)]
    have := (div_lt_iff₀ hε).mp ht_gt
    linarith
  have h3 : ‖(∫ z in (-r)..r, fourierPlaneF3 f k₁ k₂ z * oscKernel k₃ z) -
      fourier3D_F f k₁ k₂ k₃‖ < ε / 3 := by
    simpa [dist_eq_norm, fourier3D_F] using hR₀ r hrR
  have h4 := hbox r s t hr0 hs2 ht2
  rw [dist_eq_norm]
  calc ‖(∫ z in (-r)..r, (∫ y in (-s)..s,
            (∫ x in (-t)..t, (f (vec3 x y z) : ℂ) * oscKernel k₁ x) * oscKernel k₂ y) *
            oscKernel k₃ z) - fourier3D_F f k₁ k₂ k₃‖
      ≤ ‖(∫ z in (-r)..r, fourierPlaneF3 f k₁ k₂ z * oscKernel k₃ z) -
          (∫ z in (-r)..r, (∫ y in (-s)..s,
            (∫ x in (-t)..t, (f (vec3 x y z) : ℂ) * oscKernel k₁ x) * oscKernel k₂ y) *
            oscKernel k₃ z)‖ +
        ‖(∫ z in (-r)..r, fourierPlaneF3 f k₁ k₂ z * oscKernel k₃ z) -
          fourier3D_F f k₁ k₂ k₃‖ := by
        rw [norm_sub_rev (∫ z in (-r)..r, fourierPlaneF3 f k₁ k₂ z * oscKernel k₃ z)]
        exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (K₁ / s + K₂ / t) +
        ‖(∫ z in (-r)..r, fourierPlaneF3 f k₁ k₂ z * oscKernel k₃ z) -
          fourier3D_F f k₁ k₂ k₃‖ := add_le_add h4 le_rfl
    _ < ε := by linarith

/-- Lemma `\label{normal5}`: for `IsNormal3D ∅ f` and nonzero frequencies $k_1, k_2, k_3$, all
conclusions of `Fourier3DConclusion` hold. -/
theorem fourier3D_eq_of_isNormal3D {f : Euclid3 → ℝ} {k₁ k₂ k₃ : ℝ}
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (hk₃ : k₃ ≠ 0) (hf : IsNormal3D ∅ f) :
    Fourier3DConclusion f k₁ k₂ k₃ := by
  have hslices := fourierSlices3D_of_isNormal3D hk₁ hk₂ hk₃ hf
  rcases hf with ⟨_, _, hf_sm, _, _, _, hf_vmd, hpderiv, _⟩
  exact fourier3D_of_slicesConclusion hk₁ hk₂ hk₃
    (by rw [compl_empty] at hf_sm; exact contDiffOn_univ.mp hf_sm) hf_vmd hpderiv hslices

/-- Lemma `\label{normal5quasi}` (quasi-normal case): for `IsQuasiNormal3D ∅ f` and nonzero
frequencies $k_1, k_2, k_3$, all conclusions of `Fourier3DConclusion` hold. -/
theorem fourier3D_eq_of_isQuasiNormal3D {f : Euclid3 → ℝ} {k₁ k₂ k₃ : ℝ}
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (hk₃ : k₃ ≠ 0) (hf : IsQuasiNormal3D ∅ f) :
    Fourier3DConclusion f k₁ k₂ k₃ := by
  have hslices := fourierSlices3D_of_isQuasiNormal3D hk₁ hk₂ hk₃ hf
  rcases hf with ⟨_, _, hf_sm, _, _, _, hf_vmd, hpderiv, _⟩
  exact fourier3D_of_slicesConclusion hk₁ hk₂ hk₃
    (by rw [compl_empty] at hf_sm; exact contDiffOn_univ.mp hf_sm) hf_vmd hpderiv hslices

/-- Lemma `\label{normal5quasi}` (quasi-split normal case): for `IsQuasiSplitNormal3D ∅ f` and
nonzero frequencies $k_1, k_2, k_3$, all conclusions of `Fourier3DConclusion` hold. -/
theorem fourier3D_eq_of_isQuasiSplitNormal3D {f : Euclid3 → ℝ} {k₁ k₂ k₃ : ℝ}
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (hk₃ : k₃ ≠ 0) (hf : IsQuasiSplitNormal3D ∅ f) :
    Fourier3DConclusion f k₁ k₂ k₃ := by
  have hslices := fourierSlices3D_of_isQuasiSplitNormal3D hk₁ hk₂ hk₃ hf
  rcases hf with ⟨_, _, hf_sm, _, _, _, hf_vmd, hpderiv, _⟩
  exact fourier3D_of_slicesConclusion hk₁ hk₂ hk₃
    (by rw [compl_empty] at hf_sm; exact contDiffOn_univ.mp hf_sm) hf_vmd hpderiv hslices

end Papers.arxiv_2403_09584
