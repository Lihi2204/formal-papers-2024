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

public import Papers.arxiv_2405_12831.CylindricalExplicitClassification

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Explicit `K = 1 / 2` Grim Reaper and `K = -1 / 2` Cylindrical Classifications

Explicit parametrizations, Cartesian and `arccot` comparisons, source discrepancy
counterexamples, and local classifications for constant-curvature cylindrical surfaces with
rulings orthogonal to `euclid3UnitZ` in the special cases `K = 1 / 2` and `K = -1 / 2`
(Corollary 3.4), formalized under standard Lean axioms.

## Main declarations

* `grimReaperZ`, `grimReaperX`, `grimReaperZ_eq_cylPosCoshZ`, `grimReaperX_eq_cylPosCoshX`,
  `grimReaperZ_eq_log_cos_grimReaperX`, `grimReaperNegLogCosZ`,
  `surfaceCanonicalSnmSecCurvature_grimReaperNegLogCos_zero`,
  `surfaceCanonicalSnmSecCurvature_grimReaper`, `xzCylindrical_classification_of_half`
  (Cor. 3.4(1) `\label{cor-34}`).
* `realArccot`, `cylNegHalfZ`, `cylNegHalfPaperX`, `cylNegHalfSmoothX`,
  `cylNegDomain_neg_half_eq`, `cylNegHalfPaperX_eq_smooth_on_pos`, `cylNegHalfSmoothX_eq_cylNegX`,
  `surfaceCanonicalSnmSecCurvature_cylNegHalfSmooth`, `cylNegHalfNegDom`,
  `speed_sq_cylNegHalfPaper_neg_pi_div_six`, `surfaceCanonicalSnmSecCurvature_cylNegHalfPaper_neg`,
  `xzCylindrical_classification_of_neg_half` (Cor. 3.4(2) `\label{cor-34}`).

## Source correspondence

- `arXiv:2405.12831v1` (`Manuscript-Aydin,Lopez,Mihai.tex`):
  - Sec. 3, Corollary 3.4 (`\label{cor-34}`, lines 355–366):
    `grimReaperX`, `grimReaperZ`, `realArccot`, `cylNegHalfZ`, `cylNegHalfPaperX`,
    `cylNegHalfSmoothX`, `xzCylindrical_classification_of_half`,
    `xzCylindrical_classification_of_neg_half`.

## Formalization Notes

- **Corollary 3.4(2) (`arXiv:2405.12831v1`, line 361)**: Writing `arccot(√(cot² s - 1))` instead of
  `arcsin(tan s)` agrees on `(0, π / 4)` (`cylNegHalfPaperX_eq_smooth_on_pos`), but on
  `(-π / 4, 0)` reverses the sign of `arcsin(tan s)`, giving speed squared `17 ≠ 1`
  (`speed_sq_cylNegHalfPaper_neg_pi_div_six`) and sectional curvature
  `-1 / 578 ≠ -1 / 2` at `s = -π / 6`
  (`surfaceCanonicalSnmSecCurvature_cylNegHalfPaper_neg`).
- **Grim reaper prose (`arXiv:2405.12831v1`, line 365)**: Letting `x = arctan(sinh s)` in
  `z = -log(cosh s)` yields `z = log(cos x)` (`grimReaperZ_eq_log_cos_grimReaperX`), whereas the
  reflected curve with `z = -log(cos x) = +log(cosh s)` has sectional curvature `-1 / 2 ≠ 1 / 2` at
  `s = 0` (`surfaceCanonicalSnmSecCurvature_grimReaperNegLogCos_zero`).
-/

public section

namespace Papers.arxiv_2405_12831

open Bundle CovariantDerivative Function Manifold MeasureTheory Module ParametricSurface Set
  TauCeti.Manifold TopologicalSpace WithLp
open scoped ContDiff InnerProductSpace Manifold Matrix TauCeti Topology

noncomputable section

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E3" => EuclideanSpace ℝ (Fin 3)

private theorem contDiffOn_of_hasDerivAt' {s : Set ℝ} (hs : IsOpen s) {f f' : ℝ → ℝ}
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

/-! ### Part 1: Explicit `K = 1 / 2` grim reaper classification (Corollary 3.4(1)) -/

/-- Height coordinate `z(s) = -log(cosh s)` of the `K = 1 / 2` grim reaper curve. -/
def grimReaperZ (s : ℝ) : ℝ := -Real.log (Real.cosh s)
/-- Unfolding identity for `grimReaperZ`. -/
theorem grimReaperZ_def : grimReaperZ = fun s ↦ -Real.log (Real.cosh s) := by rfl
/-- Pointwise evaluation of `grimReaperZ`. -/
@[simp, grind =] theorem grimReaperZ_apply (s : ℝ) :
    grimReaperZ s = -Real.log (Real.cosh s) := by rfl

/-- Horizontal coordinate `x(s) = arctan(sinh s)` of the `K = 1 / 2` grim reaper curve. -/
def grimReaperX (s : ℝ) : ℝ := Real.arctan (Real.sinh s)
/-- Unfolding identity for `grimReaperX`. -/
theorem grimReaperX_def : grimReaperX = fun s ↦ Real.arctan (Real.sinh s) := by rfl
/-- Pointwise evaluation of `grimReaperX`. -/
@[simp, grind =] theorem grimReaperX_apply (s : ℝ) :
    grimReaperX s = Real.arctan (Real.sinh s) := by rfl

/-- `grimReaperZ s` agrees identically with `cylPosCoshZ (1 / 2) s`. -/
theorem grimReaperZ_eq_cylPosCoshZ (s : ℝ) : grimReaperZ s = cylPosCoshZ (1 / 2) s := by
  rw [grimReaperZ_apply, cylPosCoshZ_apply]
  rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.sqrt_one, one_mul]

/-- Global smoothness of `grimReaperZ` on `ℝ`. -/
theorem contDiff_grimReaperZ : ContDiff ℝ ∞ grimReaperZ := by
  rw [show grimReaperZ = cylPosCoshZ (1 / 2) from funext grimReaperZ_eq_cylPosCoshZ]
  exact contDiff_cylPosCoshZ (1 / 2)

/-- Global smoothness of `grimReaperX` on `ℝ`. -/
theorem contDiff_grimReaperX : ContDiff ℝ ∞ grimReaperX :=
  Real.contDiff_arctan.comp Real.contDiff_sinh

/-- Pointwise derivative `HasDerivAt grimReaperZ (-Real.tanh s) s`. -/
theorem hasDerivAt_grimReaperZ (s : ℝ) : HasDerivAt grimReaperZ (-Real.tanh s) s := by
  have hhd := hasDerivAt_cylPosCoshZ (1 / 2) s
  rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.sqrt_one, one_mul] at hhd
  rw [show grimReaperZ = cylPosCoshZ (1 / 2) from funext grimReaperZ_eq_cylPosCoshZ]
  exact hhd.congr_deriv (by ring)

/-- First derivative `deriv grimReaperZ s = -Real.tanh s`. -/
theorem deriv_grimReaperZ (s : ℝ) : deriv grimReaperZ s = -Real.tanh s :=
  (hasDerivAt_grimReaperZ s).deriv

/-- Pointwise derivative `HasDerivAt grimReaperX (Real.cosh s)⁻¹ s`. -/
theorem hasDerivAt_grimReaperX (s : ℝ) : HasDerivAt grimReaperX (Real.cosh s)⁻¹ s := by
  have hhd := (Real.hasDerivAt_arctan (Real.sinh s)).comp s (Real.hasDerivAt_sinh s)
  rw [grimReaperX_def]
  refine hhd.congr_deriv ?_
  have h1 : 1 + Real.sinh s ^ 2 = Real.cosh s ^ 2 := by
    nlinarith [Real.cosh_sq_sub_sinh_sq s]
  rw [h1]; field_simp [(Real.cosh_pos s).ne']

/-- First derivative `deriv grimReaperX s = (Real.cosh s)⁻¹`. -/
theorem deriv_grimReaperX (s : ℝ) : deriv grimReaperX s = (Real.cosh s)⁻¹ :=
  (hasDerivAt_grimReaperX s).deriv

/-- Explicit integral evaluation: `grimReaperX s = cylPosCoshX (1 / 2) s` for all `s : ℝ`. -/
theorem grimReaperX_eq_cylPosCoshX (s : ℝ) : grimReaperX s = cylPosCoshX (1 / 2) s := by
  have hdom : ∀ t : ℝ, t ∈ cylPosCoshDomain (1 / 2) := by
    intro t; rw [cylPosCoshDomain_eq_top_of_le_half le_rfl]; trivial
  have hc1 : DifferentiableOn ℝ grimReaperX univ :=
    (contDiff_grimReaperX.differentiable (by simp)).differentiableOn
  have hc2 : DifferentiableOn ℝ (cylPosCoshX (1 / 2)) univ := by
    have hcd : ContDiffOn ℝ ∞ (cylPosCoshX (1 / 2)) univ :=
      (contDiffOn_cylPosCoshX (by norm_num)).mono fun t _ ↦ hdom t
    exact hcd.differentiableOn (by simp)
  have hdeq : ∀ t ∈ (univ : Set ℝ), deriv grimReaperX t = deriv (cylPosCoshX (1 / 2)) t := by
    intro t _
    rw [deriv_grimReaperX t, deriv_cylPosCoshX (by norm_num) (hdom t)]
    rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.sqrt_one, one_mul, one_mul,
      Real.one_sub_tanh_sq t, one_div, ← inv_pow,
      Real.sqrt_sq (inv_nonneg.mpr (Real.cosh_pos t).le)]
  obtain ⟨c₀, hc₀⟩ := isOpen_univ.exists_eq_add_of_deriv_eq isPreconnected_univ hc1 hc2 hdeq
  have h0 : grimReaperX 0 = cylPosCoshX (1 / 2) 0 + c₀ := hc₀ (mem_univ 0)
  have hgx0 : grimReaperX 0 = 0 := by simp [grimReaperX_apply]
  have hcx0 : cylPosCoshX (1 / 2) 0 = 0 := by simp [cylPosCoshX_apply]
  rw [hgx0, hcx0, zero_add] at h0
  have hs := hc₀ (mem_univ s)
  linarith

/-- Unit-speed identity `x'(s)² + z'(s)² = 1` for the grim reaper `(grimReaperX, grimReaperZ)`. -/
theorem unit_speed_grimReaper (s : ℝ) :
    deriv grimReaperX s ^ 2 + deriv grimReaperZ s ^ 2 = 1 := by
  rw [deriv_grimReaperX s, deriv_grimReaperZ s, neg_sq, inv_pow, ← one_div]
  linarith [Real.one_sub_tanh_sq s]

/-- Non-planarity of the grim reaper `(grimReaperX, grimReaperZ)` on `⊤`. -/
theorem not_isPlanarXzCurveOn_grimReaper :
    ¬ IsPlanarXzCurveOn grimReaperX grimReaperZ (⊤ : Opens ℝ) := by
  rw [show grimReaperX = cylPosCoshX (1 / 2) from funext grimReaperX_eq_cylPosCoshX,
    show grimReaperZ = cylPosCoshZ (1 / 2) from funext grimReaperZ_eq_cylPosCoshZ,
    ← cylPosCoshDomain_eq_top_of_le_half le_rfl]
  exact not_isPlanarXzCurveOn_cylPosCosh (by norm_num)

/-- Constant canonical snm-sectional curvature `K = 1 / 2` for the grim reaper cylinder. -/
theorem surfaceCanonicalSnmSecCurvature_grimReaper (p : cylindricalDomain ⊤) :
    surfaceCanonicalSnmSecCurvature (cylindricalDomain ⊤)
      (xzCylindricalSurface grimReaperX grimReaperZ)
      (contDiffOn_xzCylindricalSurface contDiff_grimReaperX.contDiffOn
        contDiff_grimReaperZ.contDiffOn)
      (normalCross_xzCylindricalSurface_ne_zero_of_unit_speed contDiff_grimReaperX.contDiffOn
        contDiff_grimReaperZ.contDiffOn fun s _ ↦ unit_speed_grimReaper s)
      euclid3UnitZ p = 1 / 2 := by
  have htop : cylindricalDomain (cylPosCoshDomain (1 / 2)) = cylindricalDomain ⊤ := by
    rw [cylPosCoshDomain_eq_top_of_le_half le_rfl]
  have heq_f : xzCylindricalSurface grimReaperX grimReaperZ =
      xzCylindricalSurface (cylPosCoshX (1 / 2)) (cylPosCoshZ (1 / 2)) := by
    rw [show grimReaperX = cylPosCoshX (1 / 2) from funext grimReaperX_eq_cylPosCoshX,
      show grimReaperZ = cylPosCoshZ (1 / 2) from funext grimReaperZ_eq_cylPosCoshZ]
  let p' : cylindricalDomain (cylPosCoshDomain (1 / 2)) := ⟨p.1, htop.symm ▸ p.2⟩
  have hc := surfaceCanonicalSnmSecCurvature_cylPosCosh (K := 1 / 2) (by norm_num) p'
  have h1 : ∀ (U V : Opens E2) (hUV : U = V) (σ₁ σ₂ : E2 → E3) (hσeq : σ₁ = σ₂)
      (hσ₁ : ContDiffOn ℝ ∞ σ₁ U) (hreg₁ : ∀ q ∈ U, normalCross σ₁ q ≠ 0)
      (hσ₂ : ContDiffOn ℝ ∞ σ₂ V) (hreg₂ : ∀ q ∈ V, normalCross σ₂ q ≠ 0)
      (q : U) (q' : V) (hq : q.1 = q'.1),
      surfaceCanonicalSnmSecCurvature U σ₁ hσ₁ hreg₁ euclid3UnitZ q =
        surfaceCanonicalSnmSecCurvature V σ₂ hσ₂ hreg₂ euclid3UnitZ q' := by
    rintro U _ rfl σ₁ _ rfl hσ₁ hreg₁ hσ₂ hreg₂ ⟨x, hx⟩ ⟨x', hx'⟩ rfl; rfl
  exact (h1 (cylindricalDomain ⊤) (cylindricalDomain (cylPosCoshDomain (1 / 2)))
    htop.symm _ _ heq_f _ _ _ _ p p' rfl).trans hc

/-- Explicit Cartesian identity for the grim reaper:
`grimReaperZ s = +log(cos(grimReaperX s))` for all `s : ℝ`. -/
theorem grimReaperZ_eq_log_cos_grimReaperX (s : ℝ) :
    grimReaperZ s = Real.log (Real.cos (grimReaperX s)) := by
  rw [grimReaperX_apply, Real.cos_arctan]
  have h1 : 1 + Real.sinh s ^ 2 = Real.cosh s ^ 2 := by
    nlinarith [Real.cosh_sq_sub_sinh_sq s]
  rw [h1, Real.sqrt_sq (Real.cosh_pos s).le, one_div, Real.log_inv, grimReaperZ_apply]

/-- Reflected grim reaper height `z(s) = -log(cos(grimReaperX s)) = +log(cosh s)`. -/
def grimReaperNegLogCosZ (s : ℝ) : ℝ := -Real.log (Real.cos (grimReaperX s))
/-- Unfolding identity for `grimReaperNegLogCosZ`. -/
theorem grimReaperNegLogCosZ_def :
    grimReaperNegLogCosZ = fun s ↦ -Real.log (Real.cos (grimReaperX s)) := by rfl
/-- Pointwise evaluation of `grimReaperNegLogCosZ`. -/
@[simp, grind =] theorem grimReaperNegLogCosZ_apply (s : ℝ) :
    grimReaperNegLogCosZ s = -Real.log (Real.cos (grimReaperX s)) := by rfl

/-- `grimReaperNegLogCosZ s` is `-grimReaperZ s` (`= log(cosh s)`). -/
theorem grimReaperNegLogCosZ_eq (s : ℝ) : grimReaperNegLogCosZ s = -grimReaperZ s := by
  rw [grimReaperNegLogCosZ_apply, ← grimReaperZ_eq_log_cos_grimReaperX]

/-- Smoothness of `grimReaperNegLogCosZ` on `ℝ`. -/
theorem contDiff_grimReaperNegLogCosZ : ContDiff ℝ ∞ grimReaperNegLogCosZ := by
  rw [show grimReaperNegLogCosZ = fun s ↦ -grimReaperZ s from funext grimReaperNegLogCosZ_eq]
  exact contDiff_grimReaperZ.neg

/-- Unit-speed identity for `(grimReaperX, grimReaperNegLogCosZ)`. -/
theorem unit_speed_grimReaperNegLogCos (s : ℝ) :
    deriv grimReaperX s ^ 2 + deriv grimReaperNegLogCosZ s ^ 2 = 1 := by
  rw [show grimReaperNegLogCosZ = fun t ↦ -grimReaperZ t from funext grimReaperNegLogCosZ_eq,
    deriv.fun_neg, neg_sq]
  exact unit_speed_grimReaper s

/-- **Sign counterexample for `-log(cos x)`**: the reflected curve
`(grimReaperX, fun s ↦ -log(cos(grimReaperX s)))` is smooth and unit-speed on `ℝ`, yet its
cylindrical surface has canonical snm-sectional curvature `-1 / 2 ≠ 1 / 2` at `(0, 0)`. -/
theorem surfaceCanonicalSnmSecCurvature_grimReaperNegLogCos_zero :
    surfaceCanonicalSnmSecCurvature (cylindricalDomain ⊤)
      (xzCylindricalSurface grimReaperX grimReaperNegLogCosZ)
      (contDiffOn_xzCylindricalSurface contDiff_grimReaperX.contDiffOn
        contDiff_grimReaperNegLogCosZ.contDiffOn)
      (normalCross_xzCylindricalSurface_ne_zero_of_unit_speed contDiff_grimReaperX.contDiffOn
        contDiff_grimReaperNegLogCosZ.contDiffOn fun s _ ↦ unit_speed_grimReaperNegLogCos s)
      euclid3UnitZ ⟨toLp 2 ![0, 0], by simp⟩ = -1 / 2 ∧
    surfaceCanonicalSnmSecCurvature (cylindricalDomain ⊤)
      (xzCylindricalSurface grimReaperX grimReaperNegLogCosZ)
      (contDiffOn_xzCylindricalSurface contDiff_grimReaperX.contDiffOn
        contDiff_grimReaperNegLogCosZ.contDiffOn)
      (normalCross_xzCylindricalSurface_ne_zero_of_unit_speed contDiff_grimReaperX.contDiffOn
        contDiff_grimReaperNegLogCosZ.contDiffOn fun s _ ↦ unit_speed_grimReaperNegLogCos s)
      euclid3UnitZ ⟨toLp 2 ![0, 0], by simp⟩ ≠ 1 / 2 := by
  have hval : surfaceCanonicalSnmSecCurvature (cylindricalDomain ⊤)
      (xzCylindricalSurface grimReaperX grimReaperNegLogCosZ)
      (contDiffOn_xzCylindricalSurface contDiff_grimReaperX.contDiffOn
        contDiff_grimReaperNegLogCosZ.contDiffOn)
      (normalCross_xzCylindricalSurface_ne_zero_of_unit_speed contDiff_grimReaperX.contDiffOn
        contDiff_grimReaperNegLogCosZ.contDiffOn fun s _ ↦ unit_speed_grimReaperNegLogCos s)
      euclid3UnitZ ⟨toLp 2 ![0, 0], by simp⟩ = -1 / 2 := by
    rw [surfaceCanonicalSnmSecCurvature_xzCylindricalSurface contDiff_grimReaperX.contDiffOn
      contDiff_grimReaperNegLogCosZ.contDiffOn (fun s _ ↦ unit_speed_grimReaperNegLogCos s)]
    have hfn : grimReaperNegLogCosZ = fun t ↦ -grimReaperZ t :=
      funext grimReaperNegLogCosZ_eq
    have hdz : deriv grimReaperNegLogCosZ 0 = 0 := by
      rw [hfn, deriv.fun_neg, deriv_grimReaperZ 0, Real.tanh_zero]; norm_num
    have hddz : deriv (deriv grimReaperNegLogCosZ) 0 = 1 := by
      have h1 : deriv grimReaperNegLogCosZ = fun t ↦ Real.tanh t := funext fun t ↦ by
        rw [hfn, deriv.fun_neg, deriv_grimReaperZ t, neg_neg]
      rw [h1, (Real.hasDerivAt_tanh 0).deriv, Real.cosh_zero]; norm_num
    change (deriv grimReaperNegLogCosZ 0 ^ 2 - deriv (deriv grimReaperNegLogCosZ) 0) / 2 = -1 / 2
    rw [hdz, hddz]; norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

/-- **Classification of constant curvature `1 / 2` orthogonal `xz`-cylindrical surfaces**: every
non-planar smooth unit-speed generating curve `(x, z)` on `Ioo a b` (`a < b`) whose
`xz`-cylindrical surface has constant canonical snm-sectional curvature `1 / 2` with respect to
`euclid3UnitZ` is up to translations and horizontal reflection the grim reaper
`(grimReaperX, grimReaperZ)`. -/
theorem xzCylindrical_classification_of_half {a b : ℝ} (hab : a < b)
    {x z : ℝ → ℝ} (hx : ContDiffOn ℝ ∞ x (Ioo a b)) (hz : ContDiffOn ℝ ∞ z (Ioo a b))
    (hunit : ∀ s ∈ Ioo a b, deriv x s ^ 2 + deriv z s ^ 2 = 1)
    (hnonplanar : ¬ IsPlanarXzCurveOn x z (Ioo a b))
    {hσ : ContDiffOn ℝ ∞ (xzCylindricalSurface x z)
      (cylindricalDomain ⟨Ioo a b, isOpen_Ioo⟩)}
    {hreg : ∀ q ∈ cylindricalDomain ⟨Ioo a b, isOpen_Ioo⟩,
      normalCross (xzCylindricalSurface x z) q ≠ 0}
    (hK : ∀ p : cylindricalDomain ⟨Ioo a b, isOpen_Ioo⟩,
      surfaceCanonicalSnmSecCurvature (cylindricalDomain ⟨Ioo a b, isOpen_Ioo⟩)
        (xzCylindricalSurface x z) hσ hreg euclid3UnitZ p = 1 / 2) :
    ∃ ε x₀ z₀ c : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ s ∈ Ioo a b, x s = x₀ + ε * grimReaperX (s - c) ∧ z s = z₀ + grimReaperZ (s - c) := by
  rcases xzCylindrical_constant_curvature_classification hab hx hz hunit hnonplanar hK with
    ⟨_, ε, x₀, z₀, c, hε, h⟩ | ⟨_, hK1, -⟩ | ⟨h0, -⟩ | ⟨hneg, -⟩
  · refine ⟨ε, x₀, z₀, c, hε, fun s hs ↦ ?_⟩
    rcases h s hs with ⟨-, hx_eq, hz_eq⟩
    exact ⟨by rw [hx_eq, grimReaperX_eq_cylPosCoshX], by rw [hz_eq, grimReaperZ_eq_cylPosCoshZ]⟩
  · linarith
  · norm_num at h0
  · linarith

/-! ### Part 2: Explicit `K = -1 / 2` classification and `arccot` discrepancy (Corollary 3.4(2)) -/

/-- Principal inverse cotangent `arccot(y) = π / 2 - arctan(y)` taking values in `(0, π)`. -/
def realArccot (y : ℝ) : ℝ := Real.pi / 2 - Real.arctan y
/-- Unfolding identity for `realArccot`. -/
theorem realArccot_def : realArccot = fun y ↦ Real.pi / 2 - Real.arctan y := by rfl
/-- Pointwise evaluation of `realArccot`. -/
@[simp, grind =] theorem realArccot_apply (y : ℝ) :
    realArccot y = Real.pi / 2 - Real.arctan y := by rfl

/-- Height coordinate `z(s) = -log(cos s)` of the `K = -1 / 2` cylindrical generating curve. -/
def cylNegHalfZ (s : ℝ) : ℝ := -Real.log (Real.cos s)
/-- Unfolding identity for `cylNegHalfZ`. -/
theorem cylNegHalfZ_def : cylNegHalfZ = fun s ↦ -Real.log (Real.cos s) := by rfl
/-- Pointwise evaluation of `cylNegHalfZ`. -/
@[simp, grind =] theorem cylNegHalfZ_apply (s : ℝ) :
    cylNegHalfZ s = -Real.log (Real.cos s) := by rfl

/-- Paper formula `x(s) = √2 arcsin(√2 sin s) - arccot(√(cot² s - 1))` for `K = -1 / 2`. -/
def cylNegHalfPaperX (s : ℝ) : ℝ :=
  Real.sqrt 2 * Real.arcsin (Real.sqrt 2 * Real.sin s) -
    realArccot (Real.sqrt ((Real.cos s / Real.sin s) ^ 2 - 1))
/-- Unfolding identity for `cylNegHalfPaperX`. -/
theorem cylNegHalfPaperX_def : cylNegHalfPaperX = fun s ↦
    Real.sqrt 2 * Real.arcsin (Real.sqrt 2 * Real.sin s) -
      realArccot (Real.sqrt ((Real.cos s / Real.sin s) ^ 2 - 1)) := by rfl
/-- Pointwise evaluation of `cylNegHalfPaperX`. -/
@[simp, grind =] theorem cylNegHalfPaperX_apply (s : ℝ) : cylNegHalfPaperX s =
    Real.sqrt 2 * Real.arcsin (Real.sqrt 2 * Real.sin s) -
      realArccot (Real.sqrt ((Real.cos s / Real.sin s) ^ 2 - 1)) := by rfl

/-- Smooth `K = -1 / 2` horizontal coordinate `x(s) = √2 arcsin(√2 sin s) - arcsin(tan s)` on
`(-π / 4, π / 4)`. -/
def cylNegHalfSmoothX (s : ℝ) : ℝ :=
  Real.sqrt 2 * Real.arcsin (Real.sqrt 2 * Real.sin s) - Real.arcsin (Real.tan s)
/-- Unfolding identity for `cylNegHalfSmoothX`. -/
theorem cylNegHalfSmoothX_def : cylNegHalfSmoothX = fun s ↦
    Real.sqrt 2 * Real.arcsin (Real.sqrt 2 * Real.sin s) - Real.arcsin (Real.tan s) := by rfl
/-- Pointwise evaluation of `cylNegHalfSmoothX`. -/
@[simp, grind =] theorem cylNegHalfSmoothX_apply (s : ℝ) : cylNegHalfSmoothX s =
    Real.sqrt 2 * Real.arcsin (Real.sqrt 2 * Real.sin s) - Real.arcsin (Real.tan s) := by rfl

/-- `cylNegHalfZ s` agrees identically with `cylNegZ (-1 / 2) s`. -/
theorem cylNegHalfZ_eq_cylNegZ (s : ℝ) : cylNegHalfZ s = cylNegZ (-1 / 2) s := by
  rw [cylNegHalfZ_apply, cylNegZ_apply, show (-2 : ℝ) * (-1 / 2) = 1 by norm_num,
    Real.sqrt_one, one_mul]

/-- The natural domain `cylNegDomain (-1 / 2)` equals `cylNegHalfDomain = (-π / 4, π / 4)`. -/
theorem cylNegDomain_neg_half_eq : cylNegDomain (-1 / 2) = cylNegHalfDomain := by
  ext s
  change s ∈ cylNegDomain (-1 / 2) ↔ s ∈ cylNegHalfDomain
  rw [mem_cylNegDomain_iff, mem_cylNegHalfDomain_iff]
  rw [show (-2 : ℝ) * (-1 / 2) = 1 by norm_num, Real.sqrt_one, one_mul, one_mul]
  constructor
  · rintro ⟨hs1, hs2⟩
    have hlt1 : Real.tan s ∈ Ioo (-1 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
    have hs_mem := abs_lt.mp hs1
    have h1 := Real.arctan_strictMono hlt1.1
    have h2 := Real.arctan_strictMono hlt1.2
    rw [Real.arctan_neg] at h1
    rw [Real.arctan_one, Real.arctan_tan hs_mem.1 hs_mem.2] at h1 h2
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hs1, hs2⟩
    have hs_strip : |s| < Real.pi / 2 := abs_lt.mpr
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hs_ioo : s ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := abs_lt.mp hs_strip
    have hm_ioo : -(Real.pi / 4) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hp_ioo : Real.pi / 4 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have htan1 : -1 < Real.tan s := by
      simpa [Real.tan_neg, Real.tan_pi_div_four] using
        Real.strictMonoOn_tan hm_ioo hs_ioo (by linarith)
    have htan2 : Real.tan s < 1 := by
      simpa [Real.tan_pi_div_four] using Real.strictMonoOn_tan hs_ioo hp_ioo hs2
    exact ⟨hs_strip, by nlinarith⟩

private theorem cos_pos_of_mem_cylNegHalfDomain {s : ℝ} (hs : s ∈ cylNegHalfDomain) :
    0 < Real.cos s := by
  have hs' := mem_cylNegHalfDomain_iff.mp hs
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

private theorem tan_mem_Ioo_of_mem_cylNegHalfDomain {s : ℝ} (hs : s ∈ cylNegHalfDomain) :
    Real.tan s ∈ Ioo (-1 : ℝ) 1 := by
  have h1 := (mem_cylNegDomain_iff.mp (cylNegDomain_neg_half_eq ▸ hs)).2
  rw [show (-2 : ℝ) * (-1 / 2) = 1 by norm_num, Real.sqrt_one, one_mul, one_mul] at h1
  exact ⟨by nlinarith, by nlinarith⟩

private theorem sqrt_two_mul_sin_mem_Ioo_of_mem_cylNegHalfDomain {s : ℝ}
    (hs : s ∈ cylNegHalfDomain) : Real.sqrt 2 * Real.sin s ∈ Ioo (-1 : ℝ) 1 := by
  have htan := tan_mem_Ioo_of_mem_cylNegHalfDomain hs
  have hcos := cos_pos_of_mem_cylNegHalfDomain hs
  have htan_sq : Real.tan s ^ 2 < 1 := by nlinarith [htan.1, htan.2]
  have hid : (Real.sqrt 2 * Real.sin s) ^ 2 = 1 - Real.cos s ^ 2 * (1 - Real.tan s ^ 2) := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), Real.tan_eq_sin_div_cos, div_pow, mul_sub, mul_one,
      mul_div_cancel₀ _ (pow_ne_zero 2 hcos.ne')]
    linarith [Real.sin_sq_add_cos_sq s]
  have hlt1 : (Real.sqrt 2 * Real.sin s) ^ 2 < 1 := by nlinarith [sq_pos_of_pos hcos]
  exact ⟨by nlinarith, by nlinarith⟩

private theorem one_sub_two_sin_sq_pos_of_mem_cylNegHalfDomain {s : ℝ}
    (hs : s ∈ cylNegHalfDomain) : 0 < 1 - 2 * Real.sin s ^ 2 := by
  have hsin := sqrt_two_mul_sin_mem_Ioo_of_mem_cylNegHalfDomain hs
  have hsq : (Real.sqrt 2 * Real.sin s) ^ 2 = 2 * Real.sin s ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  nlinarith [hsin.1, hsin.2]

private theorem sqrt_one_sub_tan_sq_eq {s : ℝ} (hs : s ∈ cylNegHalfDomain) :
    Real.sqrt (1 - Real.tan s ^ 2) = Real.sqrt (1 - 2 * Real.sin s ^ 2) / Real.cos s := by
  have hcos := cos_pos_of_mem_cylNegHalfDomain hs
  have h1_pos := one_sub_two_sin_sq_pos_of_mem_cylNegHalfDomain hs
  have hrad_tan : 1 - Real.tan s ^ 2 = (1 - 2 * Real.sin s ^ 2) / Real.cos s ^ 2 := by
    rw [Real.tan_eq_sin_div_cos]; field_simp [hcos.ne']
    linear_combination Real.sin_sq_add_cos_sq s
  rw [hrad_tan, Real.sqrt_div h1_pos.le, Real.sqrt_sq hcos.le]

private theorem hasDerivAt_arcsin_sqrt_two_mul_sin_of_mem {s : ℝ} (hs : s ∈ cylNegHalfDomain) :
    HasDerivAt (fun t ↦ Real.sqrt 2 * Real.arcsin (Real.sqrt 2 * Real.sin t))
      (2 * Real.cos s / Real.sqrt (1 - 2 * Real.sin s ^ 2)) s := by
  have hsin := sqrt_two_mul_sin_mem_Ioo_of_mem_cylNegHalfDomain hs
  have h1_pos := one_sub_two_sin_sq_pos_of_mem_cylNegHalfDomain hs
  have hd := ((Real.hasDerivAt_arcsin hsin.1.ne' hsin.2.ne).comp s
    ((Real.hasDerivAt_sin s).const_mul (Real.sqrt 2))).const_mul (Real.sqrt 2)
  refine hd.congr_deriv ?_
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq_sin : 1 - (Real.sqrt 2 * Real.sin s) ^ 2 = 1 - 2 * Real.sin s ^ 2 := by
    rw [mul_pow, hsq2]
  rw [hsq_sin]; field_simp [(Real.sqrt_pos.mpr h1_pos).ne']
  rw [hsq2]

private theorem hasDerivAt_arcsin_tan_of_mem {s : ℝ} (hs : s ∈ cylNegHalfDomain) :
    HasDerivAt (fun t ↦ Real.arcsin (Real.tan t))
      (1 / (Real.cos s * Real.sqrt (1 - 2 * Real.sin s ^ 2))) s := by
  have hcos := cos_pos_of_mem_cylNegHalfDomain hs
  have htan := tan_mem_Ioo_of_mem_cylNegHalfDomain hs
  have h1_pos := one_sub_two_sin_sq_pos_of_mem_cylNegHalfDomain hs
  have hd := (Real.hasDerivAt_arcsin htan.1.ne' htan.2.ne).comp s (Real.hasDerivAt_tan hcos.ne')
  refine hd.congr_deriv ?_
  rw [sqrt_one_sub_tan_sq_eq hs]
  field_simp [hcos.ne', (Real.sqrt_pos.mpr h1_pos).ne']

/-- Pointwise derivative `HasDerivAt cylNegHalfSmoothX (√(1 - tan² s)) s` on `(-π / 4, π / 4)`. -/
theorem hasDerivAt_cylNegHalfSmoothX {s : ℝ} (hs : s ∈ cylNegHalfDomain) :
    HasDerivAt cylNegHalfSmoothX (Real.sqrt (1 - Real.tan s ^ 2)) s := by
  have hcos := cos_pos_of_mem_cylNegHalfDomain hs
  have h1_pos := one_sub_two_sin_sq_pos_of_mem_cylNegHalfDomain hs
  have hR_pos : 0 < Real.sqrt (1 - 2 * Real.sin s ^ 2) := Real.sqrt_pos.mpr h1_pos
  have hd1 := hasDerivAt_arcsin_sqrt_two_mul_sin_of_mem hs
  have hd2 := hasDerivAt_arcsin_tan_of_mem hs
  rw [cylNegHalfSmoothX_def]
  refine (hd1.fun_sub hd2).congr_deriv ?_
  rw [sqrt_one_sub_tan_sq_eq hs]
  field_simp [hcos.ne', hR_pos.ne']
  rw [Real.sq_sqrt h1_pos.le]
  linear_combination 2 * Real.sin_sq_add_cos_sq s

/-- First derivative `deriv cylNegHalfSmoothX s = √(1 - tan² s)` on `(-π / 4, π / 4)`. -/
theorem deriv_cylNegHalfSmoothX {s : ℝ} (hs : s ∈ cylNegHalfDomain) :
    deriv cylNegHalfSmoothX s = Real.sqrt (1 - Real.tan s ^ 2) :=
  (hasDerivAt_cylNegHalfSmoothX hs).deriv

/-- Smoothness (`C^∞`) of `cylNegHalfSmoothX` on `cylNegHalfDomain = (-π / 4, π / 4)`. -/
theorem contDiffOn_cylNegHalfSmoothX :
    ContDiffOn ℝ ∞ cylNegHalfSmoothX cylNegHalfDomain := by
  refine contDiffOn_of_hasDerivAt' cylNegHalfDomain.isOpen ?_
    fun _ hs ↦ hasDerivAt_cylNegHalfSmoothX hs
  intro s hs
  have hcos := cos_pos_of_mem_cylNegHalfDomain hs
  have htan := tan_mem_Ioo_of_mem_cylNegHalfDomain hs
  have hne : 1 - Real.tan s ^ 2 ≠ 0 := by nlinarith [htan.1, htan.2]
  exact ((Real.contDiffAt_sqrt hne).comp s
    (contDiffAt_const.sub ((Real.contDiffAt_tan.mpr hcos.ne').pow 2))).contDiffWithinAt

/-- Smoothness (`C^∞`) of `cylNegHalfZ` on `cylNegHalfDomain`. -/
theorem contDiffOn_cylNegHalfZ : ContDiffOn ℝ ∞ cylNegHalfZ cylNegHalfDomain := by
  rw [show cylNegHalfZ = cylNegZ (-1 / 2) from funext cylNegHalfZ_eq_cylNegZ]
  exact contDiffOn_cylNegZ_neg_half

/-- Explicit integral evaluation: `cylNegHalfSmoothX s = cylNegX (-1 / 2) s` on
`cylNegHalfDomain = (-π / 4, π / 4)`. -/
theorem cylNegHalfSmoothX_eq_cylNegX {s : ℝ} (hs : s ∈ cylNegHalfDomain) :
    cylNegHalfSmoothX s = cylNegX (-1 / 2) s := by
  have hdom : (cylNegHalfDomain : Set ℝ) ⊆ cylNegDomain (-1 / 2) := by
    rw [cylNegDomain_neg_half_eq]
  have hc1 := contDiffOn_cylNegHalfSmoothX.differentiableOn (by simp)
  have hc2 := ((contDiffOn_cylNegX (K := -1 / 2) (by norm_num)).mono hdom).differentiableOn
    (by simp)
  have hdeq : ∀ t ∈ (cylNegHalfDomain : Set ℝ),
      deriv cylNegHalfSmoothX t = deriv (cylNegX (-1 / 2)) t := by
    intro t ht
    rw [deriv_cylNegHalfSmoothX ht, deriv_cylNegX (by norm_num) (hdom ht)]
    rw [show (-2 : ℝ) * (-1 / 2) = 1 by norm_num, Real.sqrt_one, one_mul]
    ring_nf
  obtain ⟨c₀, hc₀⟩ := cylNegHalfDomain.isOpen.exists_eq_add_of_deriv_eq
    (cylNegHalfDomain_coe.symm ▸ isPreconnected_Ioo) hc1 hc2 hdeq
  have h0_mem : (0 : ℝ) ∈ cylNegHalfDomain := by
    rw [mem_cylNegHalfDomain_iff]; constructor <;> linarith [Real.pi_pos]
  have h0 : cylNegHalfSmoothX 0 = cylNegX (-1 / 2) 0 + c₀ := hc₀ h0_mem
  have hs0 : cylNegHalfSmoothX 0 = 0 := by simp [cylNegHalfSmoothX_apply]
  have hx0 : cylNegX (-1 / 2) 0 = 0 := by simp [cylNegX_apply]
  rw [hs0, hx0, zero_add] at h0
  have hs_eq : cylNegHalfSmoothX s = cylNegX (-1 / 2) s + c₀ := hc₀ hs
  linarith

/-- Unit-speed identity `x'(s)² + z'(s)² = 1` for `(cylNegHalfSmoothX, cylNegHalfZ)`. -/
theorem unit_speed_cylNegHalfSmooth {s : ℝ} (hs : s ∈ cylNegHalfDomain) :
    deriv cylNegHalfSmoothX s ^ 2 + deriv cylNegHalfZ s ^ 2 = 1 := by
  have hev : cylNegHalfSmoothX =ᶠ[𝓝 s] cylNegX (-1 / 2) :=
    Filter.eventually_of_mem (cylNegHalfDomain.isOpen.mem_nhds hs)
      fun _ ht ↦ cylNegHalfSmoothX_eq_cylNegX ht
  rw [hev.deriv_eq, show cylNegHalfZ = cylNegZ (-1 / 2) from funext cylNegHalfZ_eq_cylNegZ]
  exact unit_speed_cylNeg (by norm_num) (cylNegDomain_neg_half_eq ▸ hs)

/-- Non-planarity of `(cylNegHalfSmoothX, cylNegHalfZ)` on `cylNegHalfDomain`. -/
theorem not_isPlanarXzCurveOn_cylNegHalfSmooth :
    ¬ IsPlanarXzCurveOn cylNegHalfSmoothX cylNegHalfZ cylNegHalfDomain := by
  rw [isPlanarXzCurveOn_iff_deriv_deriv_z_eq_zero cylNegHalfDomain.isOpen
    contDiffOn_cylNegHalfSmoothX contDiffOn_cylNegHalfZ fun _ hs ↦ unit_speed_cylNegHalfSmooth hs]
  intro h0
  have h0_mem : (0 : ℝ) ∈ cylNegHalfDomain := by
    rw [mem_cylNegHalfDomain_iff]; constructor <;> linarith [Real.pi_pos]
  have hz0 := h0 0 h0_mem
  rw [show cylNegHalfZ = cylNegZ (-1 / 2) from funext cylNegHalfZ_eq_cylNegZ,
    deriv_deriv_cylNegZ (by norm_num) (by simp [Real.pi_pos]),
    deriv_cylNegZ (-1 / 2) (by simp [Real.pi_pos])] at hz0
  simp only [mul_zero, Real.tan_zero] at hz0
  linarith

/-- Constant canonical snm-sectional curvature `K = -1 / 2` for
`(cylNegHalfSmoothX, cylNegHalfZ)` on `(-π / 4, π / 4)`. -/
theorem surfaceCanonicalSnmSecCurvature_cylNegHalfSmooth (p : cylindricalDomain cylNegHalfDomain) :
    surfaceCanonicalSnmSecCurvature (cylindricalDomain cylNegHalfDomain)
      (xzCylindricalSurface cylNegHalfSmoothX cylNegHalfZ)
      (contDiffOn_xzCylindricalSurface contDiffOn_cylNegHalfSmoothX contDiffOn_cylNegHalfZ)
      (normalCross_xzCylindricalSurface_ne_zero_of_unit_speed contDiffOn_cylNegHalfSmoothX
        contDiffOn_cylNegHalfZ fun _ hs ↦ unit_speed_cylNegHalfSmooth hs)
      euclid3UnitZ p = -1 / 2 := by
  refine (surfaceCanonicalSnmSecCurvature_xzCylindricalSurface_eq_const_iff
    contDiffOn_cylNegHalfSmoothX contDiffOn_cylNegHalfZ
    (fun _ hs ↦ unit_speed_cylNegHalfSmooth hs) _ _ (-1 / 2)).mpr (fun s hs ↦ ?_) p
  rw [show cylNegHalfZ = cylNegZ (-1 / 2) from funext cylNegHalfZ_eq_cylNegZ]
  exact deriv_deriv_cylNegZ (by norm_num)
    (mem_cylNegDomain_iff.mp (cylNegDomain_neg_half_eq ▸ hs)).1

private theorem cot_sq_sub_one_eq {s : ℝ} (hsin : Real.sin s ≠ 0) (hcos : Real.cos s ≠ 0) :
    (Real.cos s / Real.sin s) ^ 2 - 1 = (1 - Real.tan s ^ 2) / Real.tan s ^ 2 := by
  rw [Real.tan_eq_sin_div_cos]; field_simp [hsin, hcos]

/-- On the positive half-domain `(0, π / 4)`, the paper's `arccot` formula coincides with
`cylNegHalfSmoothX`. -/
theorem cylNegHalfPaperX_eq_smooth_on_pos {s : ℝ} (hs : s ∈ Ioo 0 (Real.pi / 4)) :
    cylNegHalfPaperX s = cylNegHalfSmoothX s := by
  have hmem : s ∈ cylNegHalfDomain := by
    rw [mem_cylNegHalfDomain_iff]; exact ⟨by linarith [Real.pi_pos, hs.1], hs.2⟩
  have hsin_pos : 0 < Real.sin s :=
    Real.sin_pos_of_pos_of_lt_pi hs.1 (by linarith [hs.2, Real.pi_pos])
  have hcos_pos : 0 < Real.cos s := cos_pos_of_mem_cylNegHalfDomain hmem
  have htan_pos : 0 < Real.tan s :=
    Real.tan_pos_of_pos_of_lt_pi_div_two hs.1 (by linarith [hs.2, Real.pi_pos])
  have htan_lt1 : Real.tan s < 1 := (tan_mem_Ioo_of_mem_cylNegHalfDomain hmem).2
  have hasin_pos : 0 < Real.arcsin (Real.tan s) := Real.arcsin_pos.mpr htan_pos
  have hasin_lt : Real.arcsin (Real.tan s) < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr htan_lt1
  let θ : ℝ := Real.pi / 2 - Real.arcsin (Real.tan s)
  have hθ_tan : Real.tan θ = Real.sqrt ((Real.cos s / Real.sin s) ^ 2 - 1) := by
    rw [Real.tan_eq_sin_div_cos, show θ = Real.pi / 2 - Real.arcsin (Real.tan s) from rfl,
      Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub, Real.cos_arcsin,
      Real.sin_arcsin (by linarith) htan_lt1.le]
    symm
    rw [cot_sq_sub_one_eq hsin_pos.ne' hcos_pos.ne',
      Real.sqrt_div (by nlinarith [htan_pos, htan_lt1]), Real.sqrt_sq htan_pos.le]
  have hθ_lo : -(Real.pi / 2) < θ := by dsimp [θ]; linarith [Real.pi_pos]
  have hθ_hi : θ < Real.pi / 2 := by dsimp [θ]; linarith
  have harc : Real.arctan (Real.sqrt ((Real.cos s / Real.sin s) ^ 2 - 1)) = θ := by
    rw [← hθ_tan]; exact Real.arctan_tan hθ_lo hθ_hi
  rw [cylNegHalfPaperX_apply, cylNegHalfSmoothX_apply, realArccot_apply, harc]
  dsimp [θ]; ring

/-- Open positive half-domain `(0, π / 4)` for `K = -1 / 2`. -/
def cylNegHalfPosDom : Opens ℝ := ⟨Ioo 0 (Real.pi / 4), isOpen_Ioo⟩
/-- Membership predicate for `cylNegHalfPosDom`. -/
@[simp, grind =] theorem mem_cylNegHalfPosDom_iff {s : ℝ} :
    s ∈ cylNegHalfPosDom ↔ 0 < s ∧ s < Real.pi / 4 := by rfl

/-- Open negative half-domain `(-π / 4, 0)` for `K = -1 / 2`. -/
def cylNegHalfNegDom : Opens ℝ := ⟨Ioo (-Real.pi / 4) 0, isOpen_Ioo⟩
/-- Membership predicate for `cylNegHalfNegDom`. -/
@[simp, grind =] theorem mem_cylNegHalfNegDom_iff {s : ℝ} :
    s ∈ cylNegHalfNegDom ↔ -Real.pi / 4 < s ∧ s < 0 := by rfl

/-- Every point of `cylNegHalfPosDom = (0, π / 4)` lies in `cylNegHalfDomain = (-π / 4, π / 4)`. -/
theorem mem_cylNegHalfDomain_of_pos {s : ℝ} (hs : s ∈ (cylNegHalfPosDom : Set ℝ)) :
    s ∈ cylNegHalfDomain := by
  have hs' := mem_cylNegHalfPosDom_iff.mp hs
  rw [mem_cylNegHalfDomain_iff]
  exact ⟨by linarith [Real.pi_pos, hs'.1], hs'.2⟩

/-- Every point of `cylNegHalfNegDom = (-π / 4, 0)` lies in `cylNegHalfDomain = (-π / 4, π / 4)`. -/
theorem mem_cylNegHalfDomain_of_neg {s : ℝ} (hs : s ∈ (cylNegHalfNegDom : Set ℝ)) :
    s ∈ cylNegHalfDomain := by
  have hs' := mem_cylNegHalfNegDom_iff.mp hs
  rw [mem_cylNegHalfDomain_iff]
  exact ⟨hs'.1, by linarith [Real.pi_pos, hs'.2]⟩

private theorem cylNegHalfPaperX_eq_add_on_neg {s : ℝ} (hs : s ∈ cylNegHalfNegDom) :
    cylNegHalfPaperX s =
      Real.sqrt 2 * Real.arcsin (Real.sqrt 2 * Real.sin s) + Real.arcsin (Real.tan s) := by
  have hs' := mem_cylNegHalfNegDom_iff.mp hs
  have hmem := mem_cylNegHalfDomain_of_neg hs
  have hsin_neg : Real.sin s < 0 := by
    have hp := Real.sin_pos_of_pos_of_lt_pi (by linarith [hs'.2] : 0 < -s)
      (by linarith [hs'.1, Real.pi_pos] : -s < Real.pi)
    rw [Real.sin_neg] at hp; linarith
  have hcos_pos : 0 < Real.cos s := cos_pos_of_mem_cylNegHalfDomain hmem
  have htan_neg : Real.tan s < 0 := by
    rw [Real.tan_eq_sin_div_cos]; exact div_neg_of_neg_of_pos hsin_neg hcos_pos
  have htan_gt : -1 < Real.tan s := (tan_mem_Ioo_of_mem_cylNegHalfDomain hmem).1
  let u : ℝ := -Real.tan s
  have hu_pos : 0 < u := by linarith
  have hu_lt1 : u < 1 := by linarith
  let θ : ℝ := Real.pi / 2 - Real.arcsin u
  have hθ_tan : Real.tan θ = Real.sqrt ((Real.cos s / Real.sin s) ^ 2 - 1) := by
    rw [Real.tan_eq_sin_div_cos, show θ = Real.pi / 2 - Real.arcsin u from rfl,
      Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub, Real.cos_arcsin,
      Real.sin_arcsin (by linarith) hu_lt1.le]
    symm
    rw [cot_sq_sub_one_eq hsin_neg.ne hcos_pos.ne',
      show Real.tan s ^ 2 = u ^ 2 by dsimp [u]; ring,
      Real.sqrt_div (by nlinarith [hu_pos, hu_lt1]), Real.sqrt_sq hu_pos.le]
  have hasin_pos : 0 < Real.arcsin u := Real.arcsin_pos.mpr hu_pos
  have hasin_lt : Real.arcsin u < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr hu_lt1
  have hθ_lo : -(Real.pi / 2) < θ := by dsimp [θ]; linarith [Real.pi_pos]
  have hθ_hi : θ < Real.pi / 2 := by dsimp [θ]; linarith
  have harc : Real.arctan (Real.sqrt ((Real.cos s / Real.sin s) ^ 2 - 1)) = θ := by
    rw [← hθ_tan]; exact Real.arctan_tan hθ_lo hθ_hi
  rw [cylNegHalfPaperX_apply, realArccot_apply, harc]
  dsimp [θ, u]; rw [Real.arcsin_neg]; ring

private def cylNegHalfAltX (s : ℝ) : ℝ :=
  Real.sqrt 2 * Real.arcsin (Real.sqrt 2 * Real.sin s) + Real.arcsin (Real.tan s)

private theorem hasDerivAt_cylNegHalfAltX {s : ℝ} (hs : s ∈ cylNegHalfDomain) :
    HasDerivAt cylNegHalfAltX
      ((2 * Real.cos s ^ 2 + 1) / (Real.cos s * Real.sqrt (1 - 2 * Real.sin s ^ 2))) s := by
  have hcos := cos_pos_of_mem_cylNegHalfDomain hs
  have h1_pos := one_sub_two_sin_sq_pos_of_mem_cylNegHalfDomain hs
  have hd1 := hasDerivAt_arcsin_sqrt_two_mul_sin_of_mem hs
  have hd2 := hasDerivAt_arcsin_tan_of_mem hs
  change HasDerivAt (fun t ↦ Real.sqrt 2 * Real.arcsin (Real.sqrt 2 * Real.sin t) +
    Real.arcsin (Real.tan t)) _ s
  refine (hd1.fun_add hd2).congr_deriv ?_
  field_simp [hcos.ne', (Real.sqrt_pos.mpr h1_pos).ne']

private theorem contDiffOn_cylNegHalfAltX : ContDiffOn ℝ ∞ cylNegHalfAltX cylNegHalfDomain := by
  refine contDiffOn_of_hasDerivAt' cylNegHalfDomain.isOpen ?_
    fun _ hs ↦ hasDerivAt_cylNegHalfAltX hs
  intro s hs
  have hcos := cos_pos_of_mem_cylNegHalfDomain hs
  have h1_pos := one_sub_two_sin_sq_pos_of_mem_cylNegHalfDomain hs
  have hR_ne : Real.cos s * Real.sqrt (1 - 2 * Real.sin s ^ 2) ≠ 0 :=
    mul_ne_zero hcos.ne' (Real.sqrt_ne_zero'.mpr h1_pos)
  have hnum : ContDiffAt ℝ ∞ (fun t ↦ 2 * Real.cos t ^ 2 + 1) s :=
    (contDiffAt_const.mul (Real.contDiff_cos.contDiffAt.pow 2)).add contDiffAt_const
  have hden : ContDiffAt ℝ ∞ (fun t ↦ Real.cos t * Real.sqrt (1 - 2 * Real.sin t ^ 2)) s :=
    Real.contDiff_cos.contDiffAt.mul ((Real.contDiffAt_sqrt h1_pos.ne').comp s
      (contDiffAt_const.sub (contDiffAt_const.mul (Real.contDiff_sin.contDiffAt.pow 2))))
  exact (hnum.div hden hR_ne).contDiffWithinAt

/-- Smoothness (`C^∞`) of `cylNegHalfPaperX` on `cylNegHalfNegDom = (-π / 4, 0)`. -/
theorem contDiffOn_cylNegHalfPaperX_neg :
    ContDiffOn ℝ ∞ cylNegHalfPaperX cylNegHalfNegDom :=
  (contDiffOn_cylNegHalfAltX.mono fun _ hs ↦ mem_cylNegHalfDomain_of_neg hs).congr
    fun _ hs ↦ cylNegHalfPaperX_eq_add_on_neg hs

/-- Smoothness (`C^∞`) of `cylNegHalfPaperX` on `cylNegHalfPosDom = (0, π / 4)`. -/
theorem contDiffOn_cylNegHalfPaperX_pos :
    ContDiffOn ℝ ∞ cylNegHalfPaperX cylNegHalfPosDom :=
  (contDiffOn_cylNegHalfSmoothX.mono fun _ hs ↦ mem_cylNegHalfDomain_of_pos hs).congr
    fun _ hs ↦ cylNegHalfPaperX_eq_smooth_on_pos hs

/-- Positive verification: on `(0, π / 4)`, `(cylNegHalfPaperX, cylNegHalfZ)` has constant
canonical snm-sectional curvature `-1 / 2`. -/
theorem surfaceCanonicalSnmSecCurvature_cylNegHalfPaper_pos
    (p : cylindricalDomain cylNegHalfPosDom) :
    surfaceCanonicalSnmSecCurvature (cylindricalDomain cylNegHalfPosDom)
      (xzCylindricalSurface cylNegHalfPaperX cylNegHalfZ)
      (contDiffOn_xzCylindricalSurface contDiffOn_cylNegHalfPaperX_pos
        (contDiffOn_cylNegHalfZ.mono fun _ hs ↦ mem_cylNegHalfDomain_of_pos hs))
      (normalCross_xzCylindricalSurface_ne_zero_of_unit_speed contDiffOn_cylNegHalfPaperX_pos
        (contDiffOn_cylNegHalfZ.mono fun _ hs ↦ mem_cylNegHalfDomain_of_pos hs)
        fun s hs ↦ by
          have hev : cylNegHalfPaperX =ᶠ[𝓝 s] cylNegHalfSmoothX :=
            Filter.eventually_of_mem (cylNegHalfPosDom.isOpen.mem_nhds hs)
              fun _ ht ↦ cylNegHalfPaperX_eq_smooth_on_pos ht
          rw [hev.deriv_eq]
          exact unit_speed_cylNegHalfSmooth (mem_cylNegHalfDomain_of_pos hs))
      euclid3UnitZ p = -1 / 2 := by
  have hunit : ∀ s ∈ cylNegHalfPosDom,
      deriv cylNegHalfPaperX s ^ 2 + deriv cylNegHalfZ s ^ 2 = 1 := fun s hs ↦ by
    have hev : cylNegHalfPaperX =ᶠ[𝓝 s] cylNegHalfSmoothX :=
      Filter.eventually_of_mem (cylNegHalfPosDom.isOpen.mem_nhds hs)
        fun _ ht ↦ cylNegHalfPaperX_eq_smooth_on_pos ht
    rw [hev.deriv_eq]
    exact unit_speed_cylNegHalfSmooth (mem_cylNegHalfDomain_of_pos hs)
  refine (surfaceCanonicalSnmSecCurvature_xzCylindricalSurface_eq_const_iff
    contDiffOn_cylNegHalfPaperX_pos
    (contDiffOn_cylNegHalfZ.mono fun _ hs ↦ mem_cylNegHalfDomain_of_pos hs)
    hunit _ _ (-1 / 2)).mpr (fun s hs ↦ ?_) p
  rw [show cylNegHalfZ = cylNegZ (-1 / 2) from funext cylNegHalfZ_eq_cylNegZ]
  exact deriv_deriv_cylNegZ (by norm_num)
    (mem_cylNegDomain_iff.mp (cylNegDomain_neg_half_eq ▸ mem_cylNegHalfDomain_of_pos hs)).1

private theorem neg_pi_div_six_mem_cylNegHalfNegDom : -(Real.pi / 6) ∈ cylNegHalfNegDom := by
  rw [mem_cylNegHalfNegDom_iff]; constructor <;> linarith [Real.pi_pos]

private theorem neg_pi_div_six_mem_cylNegHalfDomain : -(Real.pi / 6) ∈ cylNegHalfDomain :=
  mem_cylNegHalfDomain_of_neg neg_pi_div_six_mem_cylNegHalfNegDom

/-- Regularity of `(cylNegHalfPaperX, cylNegHalfZ)` on `cylNegHalfNegDom = (-π / 4, 0)`. -/
theorem regular_cylNegHalfPaper_neg {s : ℝ} (hs : s ∈ cylNegHalfNegDom) :
    deriv cylNegHalfPaperX s ^ 2 + deriv cylNegHalfZ s ^ 2 ≠ 0 := by
  have hsub := mem_cylNegHalfDomain_of_neg hs
  have hev : cylNegHalfPaperX =ᶠ[𝓝 s] cylNegHalfAltX :=
    Filter.eventually_of_mem (cylNegHalfNegDom.isOpen.mem_nhds hs)
      fun _ ht ↦ cylNegHalfPaperX_eq_add_on_neg ht
  rw [hev.deriv_eq, (hasDerivAt_cylNegHalfAltX hsub).deriv]
  have hcos := cos_pos_of_mem_cylNegHalfDomain hsub
  have hsin := sqrt_two_mul_sin_mem_Ioo_of_mem_cylNegHalfDomain hsub
  have h1_pos : 0 < 1 - 2 * Real.sin s ^ 2 := by
    have hsq : (Real.sqrt 2 * Real.sin s) ^ 2 = 2 * Real.sin s ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
    nlinarith [hsin.1, hsin.2]
  have hpos : 0 < (2 * Real.cos s ^ 2 + 1) / (Real.cos s * Real.sqrt (1 - 2 * Real.sin s ^ 2)) :=
    by positivity
  nlinarith [sq_pos_of_pos hpos, sq_nonneg (deriv cylNegHalfZ s)]

private theorem deriv_cylNegHalfPaperX_neg_pi_div_six :
    deriv cylNegHalfPaperX (-(Real.pi / 6)) = 5 * Real.sqrt 6 / 3 := by
  have hneg := neg_pi_div_six_mem_cylNegHalfNegDom
  have hdom := neg_pi_div_six_mem_cylNegHalfDomain
  have hev : cylNegHalfPaperX =ᶠ[𝓝 (-(Real.pi / 6))] cylNegHalfAltX :=
    Filter.eventually_of_mem (cylNegHalfNegDom.isOpen.mem_nhds hneg)
      fun _ ht ↦ cylNegHalfPaperX_eq_add_on_neg ht
  rw [hev.deriv_eq, (hasDerivAt_cylNegHalfAltX hdom).deriv, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_six, Real.sin_pi_div_six]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hrt12 : Real.sqrt (1 - 2 * (-(1 / 2 : ℝ)) ^ 2) = 1 / Real.sqrt 2 := by
    rw [show (1 : ℝ) - 2 * (-(1 / 2)) ^ 2 = (1 / Real.sqrt 2) ^ 2 by
      rw [div_pow, one_pow, hsq2]; norm_num, Real.sqrt_sq (by positivity)]
  rw [hrt12]
  have h6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.sqrt_mul (by norm_num)]
  rw [h6]; field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2),
    Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 3)]
  rw [hsq3]; norm_num

private theorem deriv_deriv_cylNegHalfPaperX_neg_pi_div_six :
    deriv (deriv cylNegHalfPaperX) (-(Real.pi / 6)) = -14 * Real.sqrt 2 / 3 := by
  let s₀ := -(Real.pi / 6)
  have hev : deriv cylNegHalfPaperX =ᶠ[𝓝 s₀]
      fun t ↦ (2 * Real.cos t ^ 2 + 1) / (Real.cos t * Real.sqrt (1 - 2 * Real.sin t ^ 2)) := by
    filter_upwards [cylNegHalfNegDom.isOpen.mem_nhds neg_pi_div_six_mem_cylNegHalfNegDom]
      with t ht
    have hdom := mem_cylNegHalfDomain_of_neg ht
    have hev_t : cylNegHalfPaperX =ᶠ[𝓝 t] cylNegHalfAltX :=
      Filter.eventually_of_mem (cylNegHalfNegDom.isOpen.mem_nhds ht)
        fun _ hr ↦ cylNegHalfPaperX_eq_add_on_neg hr
    rw [hev_t.deriv_eq, (hasDerivAt_cylNegHalfAltX hdom).deriv]
  have hnum : HasDerivAt (fun t ↦ 2 * Real.cos t ^ 2 + 1)
      (2 * (2 * Real.cos s₀ * (-Real.sin s₀))) s₀ := by
    have h1 := (((Real.hasDerivAt_cos s₀).pow 2).const_mul 2).add_const 1
    refine h1.congr_deriv ?_; push_cast; ring
  have hrad_in : HasDerivAt (fun t ↦ 1 - 2 * Real.sin t ^ 2)
      (-2 * (2 * Real.sin s₀ * Real.cos s₀)) s₀ := by
    have h1 := ((Real.hasDerivAt_sin s₀).pow 2).const_mul 2 |>.const_sub 1
    refine h1.congr_deriv ?_; push_cast; ring
  have hsin0 : Real.sin s₀ = -1 / 2 := by
    dsimp [s₀]; rw [Real.sin_neg, Real.sin_pi_div_six]; norm_num
  have hcos0 : Real.cos s₀ = Real.sqrt 3 / 2 := by
    dsimp [s₀]; rw [Real.cos_neg, Real.cos_pi_div_six]
  have hrad_val : 1 - 2 * Real.sin s₀ ^ 2 = 1 / 2 := by rw [hsin0]; norm_num
  have hrad_ne : 1 - 2 * Real.sin s₀ ^ 2 ≠ 0 := by rw [hrad_val]; norm_num
  have hrad := hrad_in.sqrt hrad_ne
  have hden := (Real.hasDerivAt_cos s₀).fun_mul hrad
  have hden_ne : Real.cos s₀ * Real.sqrt (1 - 2 * Real.sin s₀ ^ 2) ≠ 0 := by
    rw [hcos0, hrad_val]; positivity
  have hq := (hnum.div hden hden_ne).congr_of_eventuallyEq hev
  rw [hq.deriv, hrad_val, hsin0, hcos0]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hrt2 : Real.sqrt (1 / 2 : ℝ) = 1 / Real.sqrt 2 := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
  rw [hrt2]
  field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2),
    Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 3)]
  ring_nf; rw [hsq2, show Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 by ring, hsq3]; norm_num

private theorem tan_neg_pi_div_six : Real.tan (-(Real.pi / 6)) = -1 / Real.sqrt 3 := by
  rw [Real.tan_neg, Real.tan_eq_sin_div_cos, Real.sin_pi_div_six, Real.cos_pi_div_six]
  field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 3)]

private theorem neg_pi_div_six_strip :
    |Real.sqrt (-2 * (-1 / 2 : ℝ)) * -(Real.pi / 6)| < Real.pi / 2 := by
  rw [show Real.sqrt (-2 * (-1 / 2 : ℝ)) = 1 by norm_num, one_mul, abs_neg,
    abs_of_pos (by positivity)]
  linarith [Real.pi_pos]

/-- Non-planarity of `(cylNegHalfPaperX, cylNegHalfZ)` on `cylNegHalfNegDom = (-π / 4, 0)`. -/
theorem not_isPlanarXzCurveOn_cylNegHalfPaper_neg :
    ¬ IsPlanarXzCurveOn cylNegHalfPaperX cylNegHalfZ cylNegHalfNegDom := by
  intro hplan
  rw [isPlanarXzCurveOn_iff] at hplan
  have h := hplan (-(Real.pi / 6)) neg_pi_div_six_mem_cylNegHalfNegDom
  rw [show cylNegHalfZ = cylNegZ (-1 / 2) from funext cylNegHalfZ_eq_cylNegZ,
    deriv_cylNegHalfPaperX_neg_pi_div_six, deriv_deriv_cylNegHalfPaperX_neg_pi_div_six,
    deriv_deriv_cylNegZ (by norm_num) neg_pi_div_six_strip,
    deriv_cylNegZ (-1 / 2) neg_pi_div_six_strip] at h
  simp only [show Real.sqrt (-2 * (-1 / 2 : ℝ)) = 1 by norm_num, one_mul,
    tan_neg_pi_div_six] at h
  have hrt2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hrt3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have h6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.sqrt_mul (by norm_num)]
  rw [h6] at h
  field_simp [hrt2, hrt3] at h
  rw [Real.sq_sqrt (by norm_num)] at h
  have h2 : Real.sqrt 2 * (5 * (1 - -3) - 14) = 0 := by linarith
  exact absurd ((mul_eq_zero.mp h2).resolve_left hrt2) (by norm_num)

/-- At `s = -π / 6`, `(cylNegHalfPaperX, cylNegHalfZ)` has speed squared `17 ≠ 1`. -/
theorem speed_sq_cylNegHalfPaper_neg_pi_div_six :
    deriv cylNegHalfPaperX (-Real.pi / 6) ^ 2 + deriv cylNegHalfZ (-Real.pi / 6) ^ 2 = 17 ∧
      deriv cylNegHalfPaperX (-Real.pi / 6) ^ 2 + deriv cylNegHalfZ (-Real.pi / 6) ^ 2 ≠ 1 := by
  have hpt : (-Real.pi / 6 : ℝ) = -(Real.pi / 6) := by ring
  have hsq : deriv cylNegHalfPaperX (-Real.pi / 6) ^ 2 +
      deriv cylNegHalfZ (-Real.pi / 6) ^ 2 = 17 := by
    rw [hpt, show cylNegHalfZ = cylNegZ (-1 / 2) from funext cylNegHalfZ_eq_cylNegZ,
      deriv_cylNegHalfPaperX_neg_pi_div_six, deriv_cylNegZ (-1 / 2) neg_pi_div_six_strip]
    simp only [show Real.sqrt (-2 * (-1 / 2 : ℝ)) = 1 by norm_num, one_mul, tan_neg_pi_div_six]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    ring_nf; rw [hsq6, inv_pow, hsq3]; norm_num
  exact ⟨hsq, by rw [hsq]; norm_num⟩

/-- **`K = -1 / 2` `arccot` discrepancy counterexample**: at `(-π / 6, 0) ∈ (-π / 4, 0) × ℝ`,
`xzCylindricalSurface cylNegHalfPaperX cylNegHalfZ` has canonical snm-sectional curvature
`-1 / 578 ≠ -1 / 2`. -/
theorem surfaceCanonicalSnmSecCurvature_cylNegHalfPaper_neg :
    surfaceCanonicalSnmSecCurvature (cylindricalDomain cylNegHalfNegDom)
      (xzCylindricalSurface cylNegHalfPaperX cylNegHalfZ)
      (contDiffOn_xzCylindricalSurface contDiffOn_cylNegHalfPaperX_neg
        (contDiffOn_cylNegHalfZ.mono fun _ hs ↦ mem_cylNegHalfDomain_of_neg hs))
      (normalCross_xzCylindricalSurface_ne_zero contDiffOn_cylNegHalfPaperX_neg
        (contDiffOn_cylNegHalfZ.mono fun _ hs ↦ mem_cylNegHalfDomain_of_neg hs)
        fun _ hs ↦ regular_cylNegHalfPaper_neg hs)
      euclid3UnitZ ⟨toLp 2 ![-Real.pi / 6, 0], by
        simp only [mem_cylindricalDomain_iff, mem_cylNegHalfNegDom_iff, Matrix.cons_val_zero]
        constructor <;> linarith [Real.pi_pos]⟩ = -1 / 578 ∧
    surfaceCanonicalSnmSecCurvature (cylindricalDomain cylNegHalfNegDom)
      (xzCylindricalSurface cylNegHalfPaperX cylNegHalfZ)
      (contDiffOn_xzCylindricalSurface contDiffOn_cylNegHalfPaperX_neg
        (contDiffOn_cylNegHalfZ.mono fun _ hs ↦ mem_cylNegHalfDomain_of_neg hs))
      (normalCross_xzCylindricalSurface_ne_zero contDiffOn_cylNegHalfPaperX_neg
        (contDiffOn_cylNegHalfZ.mono fun _ hs ↦ mem_cylNegHalfDomain_of_neg hs)
        fun _ hs ↦ regular_cylNegHalfPaper_neg hs)
      euclid3UnitZ ⟨toLp 2 ![-Real.pi / 6, 0], by
        simp only [mem_cylindricalDomain_iff, mem_cylNegHalfNegDom_iff, Matrix.cons_val_zero]
        constructor <;> linarith [Real.pi_pos]⟩ ≠ -1 / 2 := by
  have hval : surfaceCanonicalSnmSecCurvature (cylindricalDomain cylNegHalfNegDom)
      (xzCylindricalSurface cylNegHalfPaperX cylNegHalfZ)
      (contDiffOn_xzCylindricalSurface contDiffOn_cylNegHalfPaperX_neg
        (contDiffOn_cylNegHalfZ.mono fun _ hs ↦ mem_cylNegHalfDomain_of_neg hs))
      (normalCross_xzCylindricalSurface_ne_zero contDiffOn_cylNegHalfPaperX_neg
        (contDiffOn_cylNegHalfZ.mono fun _ hs ↦ mem_cylNegHalfDomain_of_neg hs)
        fun _ hs ↦ regular_cylNegHalfPaper_neg hs)
      euclid3UnitZ ⟨toLp 2 ![-Real.pi / 6, 0], by
        simp only [mem_cylindricalDomain_iff, mem_cylNegHalfNegDom_iff, Matrix.cons_val_zero]
        constructor <;> linarith [Real.pi_pos]⟩ = -1 / 578 := by
    rw [surfaceCanonicalSnmSecCurvature_xzCylindricalSurface_of_regular
      contDiffOn_cylNegHalfPaperX_neg
      (contDiffOn_cylNegHalfZ.mono fun _ hs ↦ mem_cylNegHalfDomain_of_neg hs)
      (fun _ hs ↦ regular_cylNegHalfPaper_neg hs)]
    have hpt : (-Real.pi / 6 : ℝ) = -(Real.pi / 6) := by ring
    change (deriv cylNegHalfZ (-Real.pi / 6) ^ 2 /
        (deriv cylNegHalfPaperX (-Real.pi / 6) ^ 2 + deriv cylNegHalfZ (-Real.pi / 6) ^ 2) -
      deriv cylNegHalfPaperX (-Real.pi / 6) *
        (deriv cylNegHalfPaperX (-Real.pi / 6) * deriv (deriv cylNegHalfZ) (-Real.pi / 6) -
          deriv cylNegHalfZ (-Real.pi / 6) * deriv (deriv cylNegHalfPaperX) (-Real.pi / 6)) /
        (deriv cylNegHalfPaperX (-Real.pi / 6) ^ 2 +
          deriv cylNegHalfZ (-Real.pi / 6) ^ 2) ^ 2) / 2 = -1 / 578
    rw [speed_sq_cylNegHalfPaper_neg_pi_div_six.1, hpt,
      show cylNegHalfZ = cylNegZ (-1 / 2) from funext cylNegHalfZ_eq_cylNegZ,
      deriv_cylNegHalfPaperX_neg_pi_div_six, deriv_deriv_cylNegHalfPaperX_neg_pi_div_six,
      deriv_deriv_cylNegZ (by norm_num) neg_pi_div_six_strip,
      deriv_cylNegZ (-1 / 2) neg_pi_div_six_strip]
    simp only [show Real.sqrt (-2 * (-1 / 2 : ℝ)) = 1 by norm_num, one_mul, tan_neg_pi_div_six]
    have h6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
      rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.sqrt_mul (by norm_num)]
    rw [h6]; ring_nf
    simp only [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

/-- **Classification of constant curvature `-1 / 2` orthogonal `xz`-cylindrical surfaces**: every
non-planar smooth unit-speed generating curve `(x, z)` on `Ioo a b` (`a < b`) whose
`xz`-cylindrical surface has constant canonical snm-sectional curvature `-1 / 2` with respect to
`euclid3UnitZ` has shifted parameter `s - c ∈ cylNegHalfDomain = (-π / 4, π / 4)` and agrees up to
horizontal/vertical translations and reflection `ε ∈ {1, -1}` with
`(cylNegHalfSmoothX, cylNegHalfZ)` (and hence on `0 < s - c < π / 4` with
`(cylNegHalfPaperX, cylNegHalfZ)`). -/
theorem xzCylindrical_classification_of_neg_half {a b : ℝ} (hab : a < b)
    {x z : ℝ → ℝ} (hx : ContDiffOn ℝ ∞ x (Ioo a b)) (hz : ContDiffOn ℝ ∞ z (Ioo a b))
    (hunit : ∀ s ∈ Ioo a b, deriv x s ^ 2 + deriv z s ^ 2 = 1)
    (hnonplanar : ¬ IsPlanarXzCurveOn x z (Ioo a b))
    {hσ : ContDiffOn ℝ ∞ (xzCylindricalSurface x z)
      (cylindricalDomain ⟨Ioo a b, isOpen_Ioo⟩)}
    {hreg : ∀ q ∈ cylindricalDomain ⟨Ioo a b, isOpen_Ioo⟩,
      normalCross (xzCylindricalSurface x z) q ≠ 0}
    (hK : ∀ p : cylindricalDomain ⟨Ioo a b, isOpen_Ioo⟩,
      surfaceCanonicalSnmSecCurvature (cylindricalDomain ⟨Ioo a b, isOpen_Ioo⟩)
        (xzCylindricalSurface x z) hσ hreg euclid3UnitZ p = -1 / 2) :
    ∃ ε x₀ z₀ c : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ s ∈ Ioo a b, s - c ∈ cylNegHalfDomain ∧
        x s = x₀ + ε * cylNegHalfSmoothX (s - c) ∧ z s = z₀ + cylNegHalfZ (s - c) := by
  rcases xzCylindrical_constant_curvature_classification hab hx hz hunit hnonplanar hK with
    ⟨hpos, -⟩ | ⟨hpos, -⟩ | ⟨h0, -⟩ | ⟨_, ε, x₀, z₀, c, hε, h⟩
  · linarith
  · linarith
  · norm_num at h0
  · refine ⟨ε, x₀, z₀, c, hε, fun s hs ↦ ?_⟩
    rcases h s hs with ⟨hmem, hx_eq, hz_eq⟩
    have hmem' : s - c ∈ cylNegHalfDomain := cylNegDomain_neg_half_eq ▸ hmem
    exact ⟨hmem', by rw [hx_eq, ← cylNegHalfSmoothX_eq_cylNegX hmem'],
      by rw [hz_eq, ← cylNegHalfZ_eq_cylNegZ]⟩

end

end Papers.arxiv_2405_12831

end
