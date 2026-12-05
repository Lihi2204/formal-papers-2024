module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Myroshnychenko, K. Tatarko, V. Yaskin,
   "Answers to questions of Grünbaum and Loewner", arXiv:2404.15188,
   https://arxiv.org/abs/2404.15188, DOI: https://doi.org/10.1016/j.aim.2024.110081. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.Zonoid.IntersectionBody
public import Papers.arxiv_2404_15188.BodyM
public import Papers.arxiv_2404_15188.SmoothPerturbHelpers
public import Papers.arxiv_2404_15188.SphericalRadonFourier

import PaperLib.Geometry.Convex.Tomography.SphericalAverage
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Fourier Criterion for Intersection Bodies and Non-Intersection Property of $M_a$

This module establishes the Fourier analytic formulas for Lutwak intersection bodies and the
Fourier positivity criterion for Gardner–Zhang intersection bodies, and proves Lemma 5
(`\label{defM}`) of `arXiv:2404.15188` showing that the origin-symmetric body $M_a$ ($n \ge 5$) is
not an intersection body, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2404_15188.homogFourier_congr_compl_zero`
- `Papers.arxiv_2404_15188.radialFun_lutwakIntersectionBody_eq_homogFourier`
- `Papers.arxiv_2404_15188.homogFourier_radialFun_lutwakIntersectionBody`
- `Papers.arxiv_2404_15188.integral_radialFun_mul_homogFourier_nonneg_of_isIntersectionBody`
- `Papers.arxiv_2404_15188.homogFourier_radialFun_nonneg_of_isIntersectionBody`
- `Papers.arxiv_2404_15188.homogFourier_bodyMInvGauge`
- `Papers.arxiv_2404_15188.homogFourier_bodyMInvGauge_pole`
- `Papers.arxiv_2404_15188.homogFourier_bodyMInvGauge_neg_pole`
- `Papers.arxiv_2404_15188.not_isIntersectionBody_bodyM`
- `Papers.arxiv_2404_15188.exists_bodyM_not_isIntersectionBody`
- `Papers.arxiv_2404_15188.bodyM_line217_literal_counterexample`

## Source correspondence

`main.tex`:
- Section 2 (`Preliminaries`, lines 164–173): Lutwak intersection body Fourier formulas and
  positivity criterion (`radialFun_lutwakIntersectionBody_eq_homogFourier`,
  `homogFourier_radialFun_lutwakIntersectionBody`,
  `integral_radialFun_mul_homogFourier_nonneg_of_isIntersectionBody`,
  `homogFourier_radialFun_nonneg_of_isIntersectionBody`).
- Section 4 (`Main result`, lines 217 and 229–240, Lemma 5 `\label{defM}`):
  `bodyM_line217_literal_counterexample`, `homogFourier_bodyMInvGauge`,
  `homogFourier_bodyMInvGauge_pole`, `homogFourier_bodyMInvGauge_neg_pole`,
  `not_isIntersectionBody_bodyM`, `exists_bodyM_not_isIntersectionBody`.

## Formalization notes

In `main.tex`, Section 4, line 217, the strict inequality
`|x|⁻¹ > (x₁² + ⋯ + xₙ₋₁² + xₙ² / a²)⁻¹/²` fails on `{xₙ = 0} \ {0}` where equality holds
(`bodyM_line217_literal_counterexample`); non-strict `≥` (`norm_le_norm_axisScaleMap`) together
with `2 a^{n-2} < 1` still gives `‖x‖_M⁻¹ > 0` (`bodyMInvGauge_ge_three_fourths`).
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped BigOperators ContDiff InnerProductSpace Real RealInnerProductSpace

namespace Papers.arxiv_2404_15188

private lemma sphere_mem_compl_zero {n : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    u.1 ∈ ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set (EuclideanSpace ℝ (Fin n))) := by
  intro h0
  have h1 := mem_sphere_zero_iff_norm.mp u.2
  rw [h0, norm_zero] at h1
  norm_num at h1

/-- Two homogeneous smooth functions agreeing on `ℝⁿ \ {0}` have identical `homogFourier`. -/
theorem homogFourier_congr_compl_zero {n : ℕ} [NeZero n] {α : ℝ} (hα : -(n : ℝ) < α)
    {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf₁_smooth : ContDiffOn ℝ (⊤ : ℕ∞) f₁ {(0 : EuclideanSpace ℝ (Fin n))}ᶜ)
    (hf₁_hom : ∀ t : ℝ, 0 < t → ∀ x ≠ 0, f₁ (t • x) = t ^ α * f₁ x)
    (hf₂_smooth : ContDiffOn ℝ (⊤ : ℕ∞) f₂ {(0 : EuclideanSpace ℝ (Fin n))}ᶜ)
    (hf₂_hom : ∀ t : ℝ, 0 < t → ∀ x ≠ 0, f₂ (t • x) = t ^ α * f₂ x)
    (heq : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → f₁ x = f₂ x)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    homogFourier f₁ ξ = homogFourier f₂ ξ := by
  by_cases hξ : ξ = 0
  · subst hξ; simp
  · have hlim1 := tendsto_homogFourier_cutoff hα hf₁_smooth hf₁_hom
      (stdBump n).hasCompactSupport (stdBump n).contDiff (stdBump n).eventuallyEq_one hξ
    have hlim2 := tendsto_homogFourier_cutoff hα hf₂_smooth hf₂_hom
      (stdBump n).hasCompactSupport (stdBump n).contDiff (stdBump n).eventuallyEq_one hξ
    have h0_ae : ({(0 : EuclideanSpace ℝ (Fin n))} : Set _)ᶜ ∈ ae volume := by
      rw [mem_ae_iff, compl_compl]; exact measure_singleton 0
    have hcongr : ∀ R : ℝ,
        (∫ x : EuclideanSpace ℝ (Fin n),
          Complex.exp (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) •
            (stdBump n (R⁻¹ • x) • (f₁ x : ℂ))).re =
        (∫ x : EuclideanSpace ℝ (Fin n),
          Complex.exp (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) •
            (stdBump n (R⁻¹ • x) • (f₂ x : ℂ))).re := fun R ↦ by
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [h0_ae] with x hx0
      rw [heq x hx0]
    simp_rw [hcongr] at hlim1
    exact tendsto_nhds_unique hlim1 hlim2

/-- **Lutwak intersection body Fourier formula (first form, `main.tex` line 169)**:
if `L` is an origin-symmetric star body in `ℝⁿ` (`n ≥ 2`) whose radial function is smooth on
`ℝⁿ \ {0}`, then on `S^{n-1}`,
`ρ_{IL}(ξ) = (π (n - 1))⁻¹ * (ρ_L^{n - 1})^(ξ)`. -/
theorem radialFun_lutwakIntersectionBody_eq_homogFourier {n : ℕ} (hn : 2 ≤ n)
    (L : StarBody (EuclideanSpace ℝ (Fin n))) (hL_sym : L.IsOriginSymmetric)
    (hL_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (Convex.radialFun (L : Set (EuclideanSpace ℝ (Fin n))))
      {(0 : EuclideanSpace ℝ (Fin n))}ᶜ)
    (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    let hdim : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
      simpa [finrank_euclideanSpace_fin] using hn
    Convex.radialFun ((L.lutwakIntersectionBody hdim : StarBody (EuclideanSpace ℝ (Fin n))) :
        Set (EuclideanSpace ℝ (Fin n))) ξ.1 =
      (Real.pi * ((n : ℝ) - 1))⁻¹ *
        homogFourier (fun x ↦ Convex.radialFun (L : Set (EuclideanSpace ℝ (Fin n))) x ^ (n - 1))
          ξ.1 := by
  intro hdim
  set fL : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ Convex.radialFun (L : Set (EuclideanSpace ℝ (Fin n))) x ^ (n - 1)
  have hfL_smooth : ContDiffOn ℝ (⊤ : ℕ∞) fL {(0 : EuclideanSpace ℝ (Fin n))}ᶜ :=
    hL_smooth.pow (n - 1)
  have hfL_hom : ∀ t : ℝ, 0 < t → ∀ x ≠ (0 : EuclideanSpace ℝ (Fin n)),
      fL (t • x) = t ^ (-(n : ℝ) + 1) * fL x := fun t ht x _ ↦ by
    dsimp [fL]
    have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rw [Convex.radialFun_smul_pos _ ht, mul_pow, inv_pow, ← Real.rpow_natCast t (n - 1), hn1,
      ← Real.rpow_neg ht.le, show -((n : ℝ) - 1) = -(n : ℝ) + 1 by ring]
  have hfL_even : ∀ x, fL (-x) = fL x := fun x ↦ by
    dsimp [fL]; rw [hL_sym.radialFun_neg x]
  have hFR := homogFourier_even_neg_sub_one_eq_pi_mul_funkTransform hn hfL_smooth hfL_hom hfL_even ξ
  dsimp only [fL] at hFR
  rw [StarBody.radialFun_lutwakIntersectionBody_eq_inv_mul_funkTransform hdim L ξ,
    finrank_euclideanSpace_fin, hFR]
  field_simp [Real.pi_pos.ne']

/-- **Lutwak intersection body Fourier formula (second form, `main.tex` line 170)**:
for a smooth origin-symmetric star body `L` in `ℝⁿ` (`n ≥ 2`),
`(ρ_{IL})^(ξ) = ((2π)ⁿ / (π (n - 1))) * ρ_L(ξ)^{n - 1} > 0` on `S^{n-1}`. -/
theorem homogFourier_radialFun_lutwakIntersectionBody {n : ℕ} (hn : 2 ≤ n)
    (L : StarBody (EuclideanSpace ℝ (Fin n))) (hL_sym : L.IsOriginSymmetric)
    (hL_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (Convex.radialFun (L : Set (EuclideanSpace ℝ (Fin n))))
      {(0 : EuclideanSpace ℝ (Fin n))}ᶜ)
    (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    let hdim : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
      simpa [finrank_euclideanSpace_fin] using hn
    let IL : StarBody (EuclideanSpace ℝ (Fin n)) := L.lutwakIntersectionBody hdim
    homogFourier (Convex.radialFun (IL : Set (EuclideanSpace ℝ (Fin n)))) ξ.1 =
      (2 * Real.pi) ^ n / (Real.pi * ((n : ℝ) - 1)) *
        Convex.radialFun (L : Set (EuclideanSpace ℝ (Fin n))) ξ.1 ^ (n - 1) ∧
    0 < homogFourier (Convex.radialFun (IL : Set (EuclideanSpace ℝ (Fin n)))) ξ.1 := by
  intro hdim IL
  have : NeZero n := ⟨by omega⟩
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set fL : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ Convex.radialFun (L : Set (EuclideanSpace ℝ (Fin n))) x ^ (n - 1)
  have hfL_smooth : ContDiffOn ℝ (⊤ : ℕ∞) fL {(0 : EuclideanSpace ℝ (Fin n))}ᶜ :=
    hL_smooth.pow (n - 1)
  have hfL_hom : ∀ t : ℝ, 0 < t → ∀ x ≠ (0 : EuclideanSpace ℝ (Fin n)),
      fL (t • x) = t ^ (-((n : ℝ) - 1)) * fL x := fun t ht x _ ↦ by
    dsimp [fL]
    have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rw [Convex.radialFun_smul_pos _ ht, mul_pow, inv_pow, ← Real.rpow_natCast t (n - 1), hn1,
      ← Real.rpow_neg ht.le]
  have hfL_even : ∀ x, fL (-x) = fL x := fun x ↦ by
    dsimp [fL]; rw [hL_sym.radialFun_neg x]
  set gL : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (Real.pi * ((n : ℝ) - 1))⁻¹ * homogFourier fL x
  have hgL_smooth : ContDiffOn ℝ (⊤ : ℕ∞) gL {(0 : EuclideanSpace ℝ (Fin n))}ᶜ :=
    contDiffOn_const.mul (contDiffOn_homogFourier (by linarith) hfL_smooth hfL_hom)
  have hgL_hom : ∀ t : ℝ, 0 < t → ∀ x ≠ (0 : EuclideanSpace ℝ (Fin n)),
      gL (t • x) = t ^ (-1 : ℝ) * gL x := fun t ht x hx ↦ by
    dsimp [gL]
    have hf := homogFourier_smul_pos (k := (n : ℝ) - 1) (by linarith) hfL_smooth hfL_hom ht hx
    rw [show -(n : ℝ) + ((n : ℝ) - 1) = -1 by ring] at hf
    rw [hf]; ring
  have hIL_eq : ∀ x ≠ (0 : EuclideanSpace ℝ (Fin n)),
      Convex.radialFun (IL : Set (EuclideanSpace ℝ (Fin n))) x = gL x := fun x hx ↦ by
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      ⟨‖x‖⁻¹ • x, by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ hxpos.ne']⟩
    have hu_ne : u.1 ≠ 0 := sphere_mem_compl_zero u
    have hx_eq : x = ‖x‖ • u.1 := by dsimp [u]; rw [smul_inv_smul₀ hxpos.ne']
    have h1 : Convex.radialFun (IL : Set (EuclideanSpace ℝ (Fin n))) x =
        ‖x‖ ^ (-1 : ℝ) * Convex.radialFun (IL : Set (EuclideanSpace ℝ (Fin n))) u.1 := by
      nth_rw 1 [hx_eq]
      rw [Convex.radialFun_smul_pos _ hxpos, Real.rpow_neg_one]
    have h2 : gL x = ‖x‖ ^ (-1 : ℝ) * gL u.1 := by
      nth_rw 1 [hx_eq]; exact hgL_hom ‖x‖ hxpos u.1 hu_ne
    have h_sph : Convex.radialFun (IL : Set (EuclideanSpace ℝ (Fin n))) u.1 = gL u.1 :=
      radialFun_lutwakIntersectionBody_eq_homogFourier hn L hL_sym hL_smooth u
    rw [h1, h2, h_sph]
  have hIL_smooth : ContDiffOn ℝ (⊤ : ℕ∞)
      (Convex.radialFun (IL : Set (EuclideanSpace ℝ (Fin n))))
      {(0 : EuclideanSpace ℝ (Fin n))}ᶜ :=
    hgL_smooth.congr fun x hx ↦ hIL_eq x hx
  have hIL_hom : ∀ t : ℝ, 0 < t → ∀ x ≠ (0 : EuclideanSpace ℝ (Fin n)),
      Convex.radialFun (IL : Set (EuclideanSpace ℝ (Fin n))) (t • x) =
        t ^ (-1 : ℝ) * Convex.radialFun (IL : Set (EuclideanSpace ℝ (Fin n))) x :=
    fun t ht x _ ↦ by rw [Convex.radialFun_smul_pos _ ht, Real.rpow_neg_one]
  have hcongr : homogFourier (Convex.radialFun (IL : Set (EuclideanSpace ℝ (Fin n)))) ξ.1 =
      homogFourier gL ξ.1 :=
    homogFourier_congr_compl_zero (α := -1) (by linarith) hIL_smooth hIL_hom
      hgL_smooth hgL_hom hIL_eq ξ.1
  have hF_fL_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (homogFourier fL)
      {(0 : EuclideanSpace ℝ (Fin n))}ᶜ :=
    contDiffOn_homogFourier (by linarith) hfL_smooth hfL_hom
  have hF_fL_hom : ∀ t : ℝ, 0 < t → ∀ x ≠ (0 : EuclideanSpace ℝ (Fin n)),
      homogFourier fL (t • x) = t ^ (-1 : ℝ) * homogFourier fL x := fun t ht x hx ↦ by
    have h := homogFourier_smul_pos (k := (n : ℝ) - 1) (by linarith) hfL_smooth hfL_hom ht hx
    rwa [show -(n : ℝ) + ((n : ℝ) - 1) = -1 by ring] at h
  have hinv := homogFourier_homogFourier_of_even (n := n) (k := (n : ℝ) - 1)
    (by linarith) (by linarith) hfL_smooth hfL_hom hfL_even (sphere_mem_compl_zero ξ)
  have heq_val : homogFourier (Convex.radialFun (IL : Set (EuclideanSpace ℝ (Fin n)))) ξ.1 =
      (2 * Real.pi) ^ n / (Real.pi * ((n : ℝ) - 1)) * fL ξ.1 := by
    rw [hcongr]
    dsimp only [gL]
    rw [homogFourier_const_mul (α := -1) (by linarith) ((Real.pi * ((n : ℝ) - 1))⁻¹)
      hF_fL_smooth hF_fL_hom, hinv]
    ring
  refine ⟨heq_val, ?_⟩
  rw [heq_val]
  have hρ_pos : 0 < Convex.radialFun (L : Set (EuclideanSpace ℝ (Fin n))) ξ.1 :=
    L.isStarBody.radialFun_pos (sphere_mem_compl_zero ξ)
  have hden_pos : 0 < Real.pi * ((n : ℝ) - 1) := mul_pos Real.pi_pos (by linarith)
  exact mul_pos (div_pos (pow_pos (mul_pos zero_lt_two Real.pi_pos) n) hden_pos)
    (pow_pos hρ_pos _)

/-- **Koldobsky Fourier positivity criterion (pairing form, `main.tex` line 173)**:
if `K : StarBody (EuclideanSpace ℝ (Fin n))` (`n ≥ 2`) is an intersection body and `g` is smooth
on `ℝⁿ \ {0}`, even, `(-1)`-homogeneous, and nonnegative on `S^{n-1}`, then
`0 ≤ ∫_S ρ_K(ξ) g^(ξ) dσ(ξ)`. -/
theorem integral_radialFun_mul_homogFourier_nonneg_of_isIntersectionBody {n : ℕ} (hn : 2 ≤ n)
    (K : StarBody (EuclideanSpace ℝ (Fin n)))
    (hK : K.IsIntersectionBody (by simpa [finrank_euclideanSpace_fin] using hn))
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_smooth : ContDiffOn ℝ (⊤ : ℕ∞) g {(0 : EuclideanSpace ℝ (Fin n))}ᶜ)
    (hg_hom : ∀ t : ℝ, 0 < t → ∀ x ≠ 0, g (t • x) = t ^ (-1 : ℝ) * g x)
    (hg_even : ∀ x, g (-x) = g x)
    (hg_nonneg : ∀ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, 0 ≤ g ξ.1) :
    0 ≤ ∫ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n))) ξ.1 * homogFourier g ξ.1
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  have : NeZero n := ⟨by omega⟩
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hdim : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    simpa [finrank_euclideanSpace_fin] using hn
  obtain ⟨_, L, hL_tend⟩ := (StarBody.isIntersectionBody_iff_exists_seq_starBody hdim K).mp hK
  set G : EuclideanSpace ℝ (Fin n) → ℝ := homogFourier g
  have hG_smooth : ContDiffOn ℝ (⊤ : ℕ∞) G {(0 : EuclideanSpace ℝ (Fin n))}ᶜ :=
    contDiffOn_homogFourier (α := -1) (by linarith) hg_smooth hg_hom
  have hG_hom : ∀ t : ℝ, 0 < t → ∀ x ≠ (0 : EuclideanSpace ℝ (Fin n)),
      G (t • x) = t ^ (-(n : ℝ) + 1) * G x :=
    fun t ht x hx ↦ homogFourier_smul_pos (k := 1) (by linarith) hg_smooth hg_hom ht hx
  have hG_even : ∀ x, G (-x) = G x :=
    homogFourier_neg_arg_of_even (α := -1) (by linarith) hg_smooth hg_hom hg_even
  have hG_sph_cont : Continuous (fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ G ξ.1) :=
    hG_smooth.continuousOn.comp_continuous continuous_subtype_val sphere_mem_compl_zero
  have hFunk_G_nonneg : ∀ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      0 ≤ Convex.funkTransform (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ G u.1)
        θ := fun θ ↦ by
    have hFR := homogFourier_even_neg_sub_one_eq_pi_mul_funkTransform hn hG_smooth hG_hom hG_even θ
    have hinv := homogFourier_homogFourier_of_even (n := n) (k := 1) zero_lt_one (by linarith)
      hg_smooth hg_hom hg_even (sphere_mem_compl_zero θ)
    have hmul : Real.pi *
        Convex.funkTransform (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ G u.1) θ =
        (2 * Real.pi) ^ n * g θ.1 := hFR.symm.trans hinv
    have hprod_nn : 0 ≤ (2 * Real.pi) ^ n * g θ.1 :=
      mul_nonneg (pow_nonneg (by positivity) n) (hg_nonneg θ)
    nlinarith [Real.pi_pos]
  have hseq_nn : ∀ j : ℕ, 0 ≤ ∫ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      Convex.radialFun ((L j).lutwakIntersectionBody hdim : Set (EuclideanSpace ℝ (Fin n))) ξ.1 *
        G ξ.1
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := fun j ↦ by
    set φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ :=
      fun θ ↦ Convex.radialFun (L j : Set (EuclideanSpace ℝ (Fin n))) θ.1 ^ (n - 1)
    have hφ_cont : Continuous φ := (L j).isStarBody.continuous_radialFun.pow (n - 1)
    have hrew : (∫ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          Convex.radialFun ((L j).lutwakIntersectionBody hdim : Set (EuclideanSpace ℝ (Fin n))) ξ.1
            * G ξ.1
            ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) =
        ((n : ℝ) - 1)⁻¹ * ∫ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          Convex.funkTransform φ ξ * G ξ.1
            ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
      simp_rw [StarBody.radialFun_lutwakIntersectionBody_eq_inv_mul_funkTransform hdim (L j),
        finrank_euclideanSpace_fin, mul_assoc]
      exact integral_const_mul (((n : ℝ) - 1)⁻¹) _
    rw [hrew, funkTransform_selfAdjoint hn hφ_cont hG_sph_cont]
    refine mul_nonneg (inv_nonneg.mpr (by linarith)) (integral_nonneg fun θ ↦ ?_)
    exact mul_nonneg (pow_nonneg (Convex.radialFun_nonneg _ _) _) (hFunk_G_nonneg θ)
  have hG_bd : ∃ C : ℝ, 0 ≤ C ∧
      ∀ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, |G ξ.1| ≤ C := by
    have : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
      isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
    obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn
      (isCompact_univ :
        IsCompact (Set.univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)))
      hG_sph_cont.continuousOn
    refine ⟨max C 0, le_max_right _ _, fun ξ ↦ ?_⟩
    simpa [Real.norm_eq_abs] using (hC ξ (Set.mem_univ ξ)).trans (le_max_left C 0)
  obtain ⟨C, hC_nn, hC⟩ := hG_bd
  have hlim_zero : Tendsto (fun j : ℕ ↦
      K.radialDist ((L j).lutwakIntersectionBody hdim) *
        (C * (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real Set.univ))
      atTop (𝓝 0) := by
    simpa [zero_mul] using hL_tend.mul_const
      (C * (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real Set.univ)
  have hdiff_tend : Tendsto (fun j : ℕ ↦
      (∫ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n))) ξ.1 * G ξ.1
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) -
      ∫ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        Convex.radialFun ((L j).lutwakIntersectionBody hdim : Set (EuclideanSpace ℝ (Fin n))) ξ.1 *
          G ξ.1
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
      atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) hlim_zero
    have hI_K : Integrable (fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n))) ξ.1 * G ξ.1)
        (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere :=
      (K.isStarBody.continuous_radialFun.mul hG_sph_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hI_L : Integrable (fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          Convex.radialFun ((L j).lutwakIntersectionBody hdim : Set (EuclideanSpace ℝ (Fin n))) ξ.1
            * G ξ.1)
        (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere :=
      (((L j).lutwakIntersectionBody hdim).isStarBody.continuous_radialFun.mul
        hG_sph_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← integral_sub hI_K hI_L]
    calc ‖∫ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n))) ξ.1 * G ξ.1 -
            Convex.radialFun ((L j).lutwakIntersectionBody hdim : Set (EuclideanSpace ℝ (Fin n)))
              ξ.1 * G ξ.1
            ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere‖
        ≤ ∫ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            ‖Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n))) ξ.1 * G ξ.1 -
            Convex.radialFun ((L j).lutwakIntersectionBody hdim : Set (EuclideanSpace ℝ (Fin n)))
              ξ.1 * G ξ.1‖
            ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            K.radialDist ((L j).lutwakIntersectionBody hdim) * C
            ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
          refine integral_mono (hI_K.sub hI_L).norm (integrable_const _) fun ξ ↦ ?_
          rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
          exact mul_le_mul (StarBody.abs_radialFun_sub_le_radialDist K _ ξ) (hC ξ)
            (abs_nonneg _) (StarBody.radialDist_nonneg _ _)
      _ = K.radialDist ((L j).lutwakIntersectionBody hdim) *
            (C * (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real Set.univ) := by
          rw [integral_const, smul_eq_mul]; ring
  have hlim_seq : Tendsto (fun j : ℕ ↦
      ∫ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        Convex.radialFun ((L j).lutwakIntersectionBody hdim : Set (EuclideanSpace ℝ (Fin n))) ξ.1 *
          G ξ.1
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
      atTop
      (𝓝 (∫ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n))) ξ.1 * G ξ.1
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)) := by
    have hsub := (tendsto_const_nhds (x := ∫ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n))) ξ.1 * G ξ.1
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)).sub hdiff_tend
    simpa [sub_zero] using hsub.congr fun j ↦ sub_sub_cancel _ _
  exact ge_of_tendsto hlim_seq (Eventually.of_forall hseq_nn)

/-- **Koldobsky Fourier positivity criterion (pointwise smooth form, `main.tex` line 173)**:
if `K : StarBody (EuclideanSpace ℝ (Fin n))` (`n ≥ 2`) is an intersection body whose radial function
is smooth on `ℝⁿ \ {0}`, then `0 ≤ (ρ_K)^(ξ)` for every `ξ ∈ S^{n-1}`. -/
theorem homogFourier_radialFun_nonneg_of_isIntersectionBody {n : ℕ} (hn : 2 ≤ n)
    (K : StarBody (EuclideanSpace ℝ (Fin n)))
    (hK : K.IsIntersectionBody (by simpa [finrank_euclideanSpace_fin] using hn))
    (hK_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n))))
      {(0 : EuclideanSpace ℝ (Fin n))}ᶜ)
    (e : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    0 ≤ homogFourier (Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n)))) e.1 := by
  by_contra hneg
  push Not at hneg
  have : NeZero n := ⟨by omega⟩
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hK_sym := hK.isOriginSymmetric
  have hK_hom : ∀ t : ℝ, 0 < t → ∀ x ≠ (0 : EuclideanSpace ℝ (Fin n)),
      Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n))) (t • x) =
        t ^ (-1 : ℝ) * Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n))) x :=
    fun t ht x _ ↦ by rw [Convex.radialFun_smul_pos _ ht, Real.rpow_neg_one]
  have hK_even : ∀ x, Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n))) (-x) =
      Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n))) x :=
    fun x ↦ hK_sym.radialFun_neg x
  have hFK_smooth : ContDiffOn ℝ (⊤ : ℕ∞)
      (homogFourier (Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n)))))
      {(0 : EuclideanSpace ℝ (Fin n))}ᶜ :=
    contDiffOn_homogFourier (α := -1) (by linarith) hK_smooth hK_hom
  have hFK_even : ∀ ξ,
      homogFourier (Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n)))) (-ξ) =
        homogFourier (Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n)))) ξ :=
    homogFourier_neg_arg_of_even (α := -1) (by linarith) hK_smooth hK_hom hK_even
  have hw_cont : Continuous (fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      homogFourier (Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n)))) ξ.1) :=
    hFK_smooth.continuousOn.comp_continuous continuous_subtype_val sphere_mem_compl_zero
  obtain ⟨c, _, hlt⟩ := exists_bumpG_integral_neg hn (mem_sphere_zero_iff_norm.mp e.2)
    hw_cont (fun ξ ↦ hFK_even ξ.1) hneg
  have hparseval := spherical_parseval_same_deg (k := 1) zero_lt_one (by linarith)
    hK_smooth hK_hom hK_even (contDiffOn_bumpG e.1 c)
    (fun t ht x hx ↦ bumpG_smul_pos e.1 c ht hx) (bumpG_neg e.1 c)
  have hge := integral_radialFun_mul_homogFourier_nonneg_of_isIntersectionBody hn K hK
    (contDiffOn_bumpG e.1 c) (fun t ht x hx ↦ bumpG_smul_pos e.1 c ht hx) (bumpG_neg e.1 c)
    (fun ξ ↦ bumpG_nonneg e.1 c ξ.1)
  linarith

private lemma norm_sq_axisScaleMap_symm (n : ℕ) (hn : 1 ≤ n) {a : ℝ} (ha : a ≠ 0)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖(axisScaleMap n hn a ha).symm x‖ ^ 2 =
      ‖x‖ ^ 2 + (a ^ 2 - 1) * (inner ℝ x (axisVec n hn)) ^ 2 := by
  let idx : Fin n := ⟨n - 1, by omega⟩
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, inner_axisVec_eq_last]
  have h1 := Finset.add_sum_erase Finset.univ
    (fun i : Fin n ↦ ‖(axisScaleMap n hn a ha).symm x i‖ ^ 2) (Finset.mem_univ idx)
  have h2 := Finset.add_sum_erase Finset.univ (fun i : Fin n ↦ ‖x i‖ ^ 2) (Finset.mem_univ idx)
  have herase : ∑ i ∈ Finset.univ.erase idx, ‖(axisScaleMap n hn a ha).symm x i‖ ^ 2 =
      ∑ i ∈ Finset.univ.erase idx, ‖x i‖ ^ 2 :=
    Finset.sum_congr rfl fun i hi ↦ by
      have hi' : i.1 ≠ n - 1 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
      simp [axisScaleMap_symm_apply, hi']
  have hlast : ‖(axisScaleMap n hn a ha).symm x idx‖ ^ 2 = a ^ 2 * (x idx) ^ 2 := by
    simp [idx, axisScaleMap_symm_apply, Real.norm_eq_abs, mul_pow]
  rw [← h1, ← h2, herase, hlast, Real.norm_eq_abs, sq_abs]
  ring

/-- Explicit formula for the homogeneous Fourier transform of `bodyMInvGauge` (`main.tex`
line 236):
`((‖·‖_M)⁻¹)^(x) = cₙ (‖x‖^{-n+1} - 2 a^{n-1} (‖x‖² + (a² - 1) ⟪x, eₙ⟫²)^{(-n+1)/2})`. -/
theorem homogFourier_bodyMInvGauge {n : ℕ} (hn5 : 5 ≤ n) {a : ℝ} (ha : 0 < a)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    let hn1 : 1 ≤ n := by omega
    homogFourier (bodyMInvGauge n hn1 a) x =
      paperConstC n *
        (‖x‖ ^ (-(n : ℝ) + 1) -
          2 * a ^ (n - 1) *
            (‖x‖ ^ 2 + (a ^ 2 - 1) * (inner ℝ x (axisVec n hn1)) ^ 2) ^
              ((-(n : ℝ) + 1) / 2)) := by
  intro hn1
  have : NeZero n := ⟨by omega⟩
  have hn_cast : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn5
  have hn2 : 2 ≤ n := by omega
  let T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (axisScaleMap n hn1 a ha.ne').toContinuousLinearEquiv
  set rhsFun : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y ↦ ‖y‖⁻¹ - 2 * a ^ (n - 2) * ‖T y‖⁻¹
  have hinv_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖⁻¹)
      {(0 : EuclideanSpace ℝ (Fin n))}ᶜ :=
    (contDiffOn_norm_rpow (-1 : ℝ)).congr fun y _ ↦ (Real.rpow_neg_one ‖y‖).symm
  have hinv_hom : ∀ t : ℝ, 0 < t → ∀ y ≠ (0 : EuclideanSpace ℝ (Fin n)),
      ‖t • y‖⁻¹ = t ^ (-1 : ℝ) * ‖y‖⁻¹ := fun t ht y _ ↦ by
    rw [norm_smul, Real.norm_of_nonneg ht.le, mul_inv, Real.rpow_neg_one]
  have hT_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖T y‖⁻¹)
      {(0 : EuclideanSpace ℝ (Fin n))}ᶜ :=
    hinv_cd.comp T.contDiff.contDiffOn fun y (hy : y ≠ 0) h0 ↦
      hy (T.injective (by simpa using h0))
  have hT_hom : ∀ t : ℝ, 0 < t → ∀ y ≠ (0 : EuclideanSpace ℝ (Fin n)),
      ‖T (t • y)‖⁻¹ = t ^ (-1 : ℝ) * ‖T y‖⁻¹ := fun t ht y _ ↦ by
    rw [T.map_smul, norm_smul, Real.norm_of_nonneg ht.le, mul_inv, Real.rpow_neg_one]
  have hrhs_cd : ContDiffOn ℝ (⊤ : ℕ∞) rhsFun {(0 : EuclideanSpace ℝ (Fin n))}ᶜ :=
    hinv_cd.sub (contDiffOn_const.mul hT_cd)
  have hrhs_hom : ∀ t : ℝ, 0 < t → ∀ y ≠ (0 : EuclideanSpace ℝ (Fin n)),
      rhsFun (t • y) = t ^ (-1 : ℝ) * rhsFun y := fun t ht y hy ↦ by
    dsimp [rhsFun]; rw [hinv_hom t ht y hy, hT_hom t ht y hy]; ring
  have hbody_hom : ∀ t : ℝ, 0 < t → ∀ y ≠ (0 : EuclideanSpace ℝ (Fin n)),
      bodyMInvGauge n hn1 a (t • y) = t ^ (-1 : ℝ) * bodyMInvGauge n hn1 a y :=
    fun t ht y hy ↦ by rw [bodyMInvGauge_smul_pos n hn1 ha ht hy, Real.rpow_neg_one]
  have hcongr : homogFourier (bodyMInvGauge n hn1 a) x = homogFourier rhsFun x :=
    homogFourier_congr_compl_zero (α := -1) (by linarith)
      (contDiffOn_bodyMInvGauge n hn1 ha) hbody_hom hrhs_cd hrhs_hom
      (fun y hy ↦ bodyMInvGauge_eq_sub_axisScale n hn1 ha hy) x
  have hsub : homogFourier rhsFun x =
      homogFourier (fun y ↦ ‖y‖⁻¹) x - 2 * a ^ (n - 2) * homogFourier (fun y ↦ ‖T y‖⁻¹) x := by
    have hmul := homogFourier_const_mul (α := -1) (by linarith) (2 * a ^ (n - 2)) hT_cd hT_hom x
    have hs := homogFourier_sub (α := -1) (by linarith) hinv_cd hinv_hom
      ((contDiffOn_const (c := 2 * a ^ (n - 2))).mul hT_cd)
      (fun t ht y hy ↦ by rw [hT_hom t ht y hy]; ring) x
    change homogFourier (fun y ↦ ‖y‖⁻¹ - 2 * a ^ (n - 2) * ‖T y‖⁻¹) x = _
    rw [hs, hmul]
  have hdet : |LinearMap.det (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))|⁻¹ =
      a := by
    have hd := axisScaleMap_det n hn1 a ha.ne'
    have heq : (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
        (axisScaleMap n hn1 a ha.ne' :
          EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) := rfl
    rw [heq, hd, abs_of_pos (inv_pos.mpr ha), inv_inv]
  have hadj : ContinuousLinearMap.adjoint
      (T.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) x =
      (axisScaleMap n hn1 a ha.ne').symm x := by
    change ContinuousLinearMap.adjoint
        ((axisScaleMap n hn1 a ha.ne').symm.toContinuousLinearEquiv :
          EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) x = _
    rw [axisScaleMap_adjoint n hn1 a ha.ne']
    rfl
  have hnorm_symm : ‖(axisScaleMap n hn1 a ha.ne').symm x‖ ^ (-(n : ℝ) + 1) =
      (‖x‖ ^ 2 + (a ^ 2 - 1) * (inner ℝ x (axisVec n hn1)) ^ 2) ^ ((-(n : ℝ) + 1) / 2) := by
    have hsq : ‖(axisScaleMap n hn1 a ha.ne').symm x‖ ^ (-(n : ℝ) + 1) =
        (‖(axisScaleMap n hn1 a ha.ne').symm x‖ ^ 2) ^ ((-(n : ℝ) + 1) / 2) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]
      congr 1; ring
    rw [hsq, norm_sq_axisScaleMap_symm n hn1 ha.ne' x]
  have ha_pow : a ^ (n - 2) * a = a ^ (n - 1) := by
    rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]
  rw [hcongr, hsub, homogFourier_inv_norm hn2 hx,
    homogFourier_inv_norm_comp_linearEquiv hn2 T hx, hdet, hadj, hnorm_symm]
  calc paperConstC n * ‖x‖ ^ (-(n : ℝ) + 1) -
        2 * a ^ (n - 2) *
          (paperConstC n * a *
            (‖x‖ ^ 2 + (a ^ 2 - 1) * (inner ℝ x (axisVec n hn1)) ^ 2) ^ ((-(n : ℝ) + 1) / 2))
      = paperConstC n *
          (‖x‖ ^ (-(n : ℝ) + 1) -
            2 * (a ^ (n - 2) * a) *
              (‖x‖ ^ 2 + (a ^ 2 - 1) * (inner ℝ x (axisVec n hn1)) ^ 2) ^
                ((-(n : ℝ) + 1) / 2)) := by ring
    _ = _ := by rw [ha_pow]

/-- Exact evaluation at the positive pole `axisVec n _`:
`homogFourier (bodyMInvGauge n _ a) (axisVec n _) = -paperConstC n < 0`. -/
theorem homogFourier_bodyMInvGauge_pole {n : ℕ} (hn5 : 5 ≤ n) {a : ℝ} (ha : 0 < a) :
    let hn1 : 1 ≤ n := by omega
    homogFourier (bodyMInvGauge n hn1 a) (axisVec n hn1) = -paperConstC n := by
  intro hn1
  have hnorm : ‖axisVec n hn1‖ = 1 := norm_axisVec n hn1
  have hne : axisVec n hn1 ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnorm; norm_num at hnorm
  have hin : inner ℝ (axisVec n hn1) (axisVec n hn1) = 1 := by
    rw [real_inner_self_eq_norm_sq, hnorm, one_pow]
  have ha_pow : a ^ (n - 1) * a ^ (-(n : ℝ) + 1) = 1 := by
    rw [← Real.rpow_natCast a (n - 1), ← Real.rpow_add ha,
      show ((n - 1 : ℕ) : ℝ) + (-(n : ℝ) + 1) = 0 by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring,
      Real.rpow_zero]
  rw [homogFourier_bodyMInvGauge hn5 ha hne, hnorm, hin, one_pow, mul_one, Real.one_rpow,
    show 1 + (a ^ 2 - 1) = a ^ 2 by ring,
    ← Real.rpow_natCast a 2, ← Real.rpow_mul ha.le,
    show ((2 : ℕ) : ℝ) * ((-(n : ℝ) + 1) / 2) = -(n : ℝ) + 1 by norm_num; ring,
    mul_assoc 2 _ _, ha_pow, mul_one]
  ring

/-- Exact evaluation at the negative pole `-axisVec n _`:
`homogFourier (bodyMInvGauge n _ a) (-axisVec n _) = -paperConstC n < 0`. -/
theorem homogFourier_bodyMInvGauge_neg_pole {n : ℕ} (hn5 : 5 ≤ n) {a : ℝ} (ha : 0 < a) :
    let hn1 : 1 ≤ n := by omega
    homogFourier (bodyMInvGauge n hn1 a) (-axisVec n hn1) = -paperConstC n := by
  intro hn1
  have : NeZero n := ⟨by omega⟩
  have hn_cast : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn5
  rw [homogFourier_neg_arg_of_even (α := -1) (by linarith)
    (contDiffOn_bodyMInvGauge n hn1 ha)
    (fun t ht x hx ↦ by rw [bodyMInvGauge_smul_pos n hn1 ha ht hx, Real.rpow_neg_one])
    (bodyMInvGauge_neg n hn1 a) (axisVec n hn1),
    homogFourier_bodyMInvGauge_pole hn5 ha]

/-- **Lemma 5 (`\label{defM}`, `main.tex` lines 229–240)**:
for `n ≥ 5`, `0 < a ≤ 1 / 2`, and coercive half-squared Hessian gauge `bodyMGauge`, the
origin-symmetric convex body `M_a` (`bodyMConvexBody`) is **not** an intersection body (in either
the `ConvexBody.IsIntersectionBody` or `StarBody.IsIntersectionBody` sense), and in particular
`((‖·‖_M)⁻¹)^ (±eₙ) = -cₙ < 0`. -/
theorem not_isIntersectionBody_bodyM {n : ℕ} (hn5 : 5 ≤ n) {a : ℝ} (ha : 0 < a)
    (ha_half : a ≤ 1 / 2) {c : ℝ}
    (hcoerc : HasCoerciveHalfSqHessian (bodyMGauge n (by omega) a) c) :
    let hn1 : 1 ≤ n := by omega
    let M : ConvexBody (EuclideanSpace ℝ (Fin n)) := bodyMConvexBody hn5 ha ha_half hcoerc
    let h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (M : Set (EuclideanSpace ℝ (Fin n))) := by
      rw [coe_bodyMConvexBody, bodyMSet_def]
      exact zero_mem_interior_sublevel_of_homog_one
        (fun {t} ht _ hx ↦ bodyMGauge_smul_pos n hn1 ha ht hx)
        (fun _ hx ↦ bodyMGauge_pos hn5 ha ha_half hx) (bodyMGauge_zero n hn1 a)
        ((hasCoerciveHalfSqHessian_def _ _).mp hcoerc).2.1.continuousOn
    let hdim : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
      simpa [finrank_euclideanSpace_fin] using (by omega : 2 ≤ n)
    ¬ M.IsIntersectionBody hdim h0 ∧
    ¬ (M.toStarBody h0).IsIntersectionBody hdim ∧
    homogFourier (Convex.radialFun (M : Set (EuclideanSpace ℝ (Fin n)))) (axisVec n hn1) < 0 ∧
    homogFourier (Convex.radialFun (M : Set (EuclideanSpace ℝ (Fin n)))) (-axisVec n hn1) < 0 := by
  intro hn1 M h0 hdim
  have : NeZero n := ⟨by omega⟩
  have hn_cast : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn5
  have hn2 : 2 ≤ n := by omega
  have hM_coe : (M : Set (EuclideanSpace ℝ (Fin n))) = bodyMSet n hn1 a :=
    coe_bodyMConvexBody hn5 ha ha_half hcoerc
  have hrad_eq : ∀ x ≠ (0 : EuclideanSpace ℝ (Fin n)),
      Convex.radialFun (M : Set (EuclideanSpace ℝ (Fin n))) x = bodyMInvGauge n hn1 a x := by
    intro x hx
    rw [hM_coe, bodyMSet_def, radialFun_sublevel_eq_inv
      (fun {t} ht _ hx ↦ bodyMGauge_smul_pos n hn1 ha ht hx)
      (fun _ hx ↦ bodyMGauge_pos hn5 ha ha_half hx) (bodyMGauge_zero n hn1 a) hx,
      bodyMGauge_def, ite_eq_right_iff.mpr (fun h ↦ (hx h).elim), inv_inv]
  have hrad_smooth : ContDiffOn ℝ (⊤ : ℕ∞)
      (Convex.radialFun (M : Set (EuclideanSpace ℝ (Fin n))))
      {(0 : EuclideanSpace ℝ (Fin n))}ᶜ :=
    (contDiffOn_bodyMInvGauge n hn1 ha).congr fun x hx ↦ hrad_eq x hx
  have hrad_hom : ∀ t : ℝ, 0 < t → ∀ x ≠ (0 : EuclideanSpace ℝ (Fin n)),
      Convex.radialFun (M : Set (EuclideanSpace ℝ (Fin n))) (t • x) =
        t ^ (-1 : ℝ) * Convex.radialFun (M : Set (EuclideanSpace ℝ (Fin n))) x :=
    fun t ht x _ ↦ by rw [Convex.radialFun_smul_pos _ ht, Real.rpow_neg_one]
  have hbody_hom : ∀ t : ℝ, 0 < t → ∀ x ≠ (0 : EuclideanSpace ℝ (Fin n)),
      bodyMInvGauge n hn1 a (t • x) = t ^ (-1 : ℝ) * bodyMInvGauge n hn1 a x :=
    fun t ht x hx ↦ by rw [bodyMInvGauge_smul_pos n hn1 ha ht hx, Real.rpow_neg_one]
  have hF_pole :
      homogFourier (Convex.radialFun (M : Set (EuclideanSpace ℝ (Fin n)))) (axisVec n hn1) =
        -paperConstC n := by
    rw [homogFourier_congr_compl_zero (α := -1) (by linarith) hrad_smooth hrad_hom
      (contDiffOn_bodyMInvGauge n hn1 ha) hbody_hom hrad_eq (axisVec n hn1),
      homogFourier_bodyMInvGauge_pole hn5 ha]
  have hF_neg_pole :
      homogFourier (Convex.radialFun (M : Set (EuclideanSpace ℝ (Fin n)))) (-axisVec n hn1) =
        -paperConstC n := by
    rw [homogFourier_congr_compl_zero (α := -1) (by linarith) hrad_smooth hrad_hom
      (contDiffOn_bodyMInvGauge n hn1 ha) hbody_hom hrad_eq (-axisVec n hn1),
      homogFourier_bodyMInvGauge_neg_pole hn5 ha]
  have hneg1 :
      homogFourier (Convex.radialFun (M : Set (EuclideanSpace ℝ (Fin n)))) (axisVec n hn1) < 0 := by
    rw [hF_pole]; exact neg_lt_zero.mpr (paperConstC_pos hn2)
  have hneg2 :
      homogFourier (Convex.radialFun (M : Set (EuclideanSpace ℝ (Fin n)))) (-axisVec n hn1) <
        0 := by
    rw [hF_neg_pole]; exact neg_lt_zero.mpr (paperConstC_pos hn2)
  have hnot_star : ¬ (M.toStarBody h0).IsIntersectionBody hdim := by
    intro hI
    let eSph : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      ⟨axisVec n hn1, mem_sphere_zero_iff_norm.mpr (norm_axisVec n hn1)⟩
    have hstar_smooth : ContDiffOn ℝ (⊤ : ℕ∞)
        (Convex.radialFun ((M.toStarBody h0 : StarBody _) : Set (EuclideanSpace ℝ (Fin n))))
        {(0 : EuclideanSpace ℝ (Fin n))}ᶜ := by
      simpa only [ConvexBody.coe_toStarBody] using hrad_smooth
    have hnn := homogFourier_radialFun_nonneg_of_isIntersectionBody hn2 (M.toStarBody h0) hI
      hstar_smooth eSph
    rw [ConvexBody.coe_toStarBody] at hnn
    linarith
  have hnot_conv : ¬ M.IsIntersectionBody hdim h0 := by
    rwa [ConvexBody.isIntersectionBody_iff]
  exact ⟨hnot_conv, hnot_star, hneg1, hneg2⟩

/-- **Unconditional Lemma 4 + Lemma 5 witness (`main.tex` lines 220–240)**:
for every `n ≥ 5`, there exists `a ∈ (0, 1 / 2]` such that `bodyMGauge` has coercive half-squared
Hessian (with constant `1 / 2`), and the resulting origin-symmetric convex body `M_a` has strictly
positive curvature, is **not** an intersection body (in either the `ConvexBody` or `StarBody`
sense), and satisfies `((‖·‖_M)⁻¹)^ (±eₙ) < 0`. This simultaneously witnesses non-vacuity of the
joint hypotheses of `not_isIntersectionBody_bodyM`. -/
theorem exists_bodyM_not_isIntersectionBody {n : ℕ} (hn5 : 5 ≤ n) :
    let hn1 : 1 ≤ n := by omega
    ∃ (a : ℝ) (ha : 0 < a) (ha_half : a ≤ 1 / 2)
      (hcoerc : HasCoerciveHalfSqHessian (bodyMGauge n hn1 a) (1 / 2)),
      let M : ConvexBody (EuclideanSpace ℝ (Fin n)) := bodyMConvexBody hn5 ha ha_half hcoerc
      let h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (M : Set (EuclideanSpace ℝ (Fin n))) := by
        rw [coe_bodyMConvexBody, bodyMSet_def]
        exact zero_mem_interior_sublevel_of_homog_one
          (fun {t} ht _ hx ↦ bodyMGauge_smul_pos n hn1 ha ht hx)
          (fun _ hx ↦ bodyMGauge_pos hn5 ha ha_half hx) (bodyMGauge_zero n hn1 a)
          ((hasCoerciveHalfSqHessian_def _ _).mp hcoerc).2.1.continuousOn
      let hdim : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
        simpa [finrank_euclideanSpace_fin] using (by omega : 2 ≤ n)
      HasStrictlyPositiveCurvature (M : Set (EuclideanSpace ℝ (Fin n))) ∧
      ¬ M.IsIntersectionBody hdim h0 ∧
      ¬ (M.toStarBody h0).IsIntersectionBody hdim ∧
      homogFourier (Convex.radialFun (M : Set (EuclideanSpace ℝ (Fin n)))) (axisVec n hn1) < 0 ∧
      homogFourier (Convex.radialFun (M : Set (EuclideanSpace ℝ (Fin n))))
        (-axisVec n hn1) < 0 := by
  intro hn1
  obtain ⟨a₀, ha₀_pos, ha₀_half, hM⟩ := exists_bodyM_convex_strictlyPositiveCurvature hn5
  set a : ℝ := a₀ / 2
  have ha_mem : a ∈ Ioo (0 : ℝ) a₀ := ⟨half_pos ha₀_pos, half_lt_self ha₀_pos⟩
  have ha_pos : 0 < a := ha_mem.1
  have ha_half : a ≤ 1 / 2 := le_trans ha_mem.2.le ha₀_half
  obtain ⟨hcoerc, _, _, _, _, _, _, _, hcurv⟩ := hM a ha_mem
  refine ⟨a, ha_pos, ha_half, hcoerc, ?_, not_isIntersectionBody_bodyM hn5 ha_pos ha_half hcoerc⟩
  simpa only [coe_bodyMConvexBody] using hcurv

/-- **Source note witness (`main.tex` Section 4, line 217)**:
in every dimension `n ≥ 2`, the literal strict inequality
`‖x‖⁻¹ > ‖axisScaleMap x‖⁻¹` stated on line 217 fails on the equatorial hyperplane
`{xₙ = 0} \ {0}` (e.g. at `x = e₀`, where equality `1 = 1` holds). -/
theorem bodyM_line217_literal_counterexample {n : ℕ} (hn2 : 2 ≤ n) {a : ℝ} (ha : 0 < a) :
    let hn1 : 1 ≤ n := by omega
    let x₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
    x₀ ≠ 0 ∧ ‖x₀‖⁻¹ = ‖axisScaleMap n hn1 a ha.ne' x₀‖⁻¹ := by
  intro hn1 x₀
  have hnorm : ‖x₀‖ = 1 := by dsimp [x₀]; simp [PiLp.norm_single]
  have hx₀ : x₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnorm; norm_num at hnorm
  have hin : inner ℝ x₀ (axisVec n hn1) = 0 := by
    rw [inner_axisVec_eq_last]
    dsimp [x₀]
    simp [Fin.ext_iff, show (0 : ℕ) ≠ n - 1 by omega]
  have hscale : ‖axisScaleMap n hn1 a ha.ne' x₀‖ = 1 := by
    have hsq : ‖axisScaleMap n hn1 a ha.ne' x₀‖ ^ 2 = 1 := by
      rw [norm_sq_axisScaleMap, hin, hnorm]; ring
    nlinarith [norm_nonneg (axisScaleMap n hn1 a ha.ne' x₀)]
  exact ⟨hx₀, by rw [hnorm, hscale]⟩

end Papers.arxiv_2404_15188

end
