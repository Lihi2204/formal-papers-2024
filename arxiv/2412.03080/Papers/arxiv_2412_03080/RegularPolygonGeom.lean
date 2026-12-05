module
/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yunhi Cho and Hyounggyu Choi, "Uniqueness of non-Euclidean Mass Center System and Generalized
Pappus' Centroid Theorems in Three Geometries", arXiv:2412.03080 (v1),
https://arxiv.org/abs/2412.03080. Original paper copyright (c) 2024 Yunhi Cho and Hyounggyu Choi,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2412_03080/README.md.
-/

public import Papers.arxiv_2412_03080.ManifoldMassCenter
public import Papers.arxiv_2412_03080.SpaceFormTrig

import TauCeti.Analysis.SpecialFunctions.Artanh
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Regular Polygon Trigonometric Parameters and Dihedral Isometries

Trigonometric parameters (apothem $b$, circumradius $c$, and sector polar boundary $r(\varphi)$)
for regular $m$-gons $P_m^{\mathbb{X}}(a)$ of side length $a$ ($m \ge 3$) in non-Euclidean
space forms $\mathbb{S}^2$ and $\mathbb{H}^2$, explicit polar coordinates `polarPoint_coords`,
dihedral rotation/reflection isometries `polyRotate` and `polyReflect`, and vertex definitions
`regularPolygonVertex` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2412_03080.sphApothem`, `Papers.arxiv_2412_03080.sphCircumradius`,
  `Papers.arxiv_2412_03080.hypApothem`, `Papers.arxiv_2412_03080.hypCircumradius`,
  `Papers.arxiv_2412_03080.regularPolygonApothem`,
  `Papers.arxiv_2412_03080.regularPolygonCircumradius`,
  `Papers.arxiv_2412_03080.regularPolygonPolarRadius`:
  apothem $b$, circumradius $c$, and sector polar boundary $r(\varphi)$ satisfying the space-form
  right-triangle laws.
* `Papers.arxiv_2412_03080.polarPoint_coords`,
  `Papers.arxiv_2412_03080.polyRotate`, `Papers.arxiv_2412_03080.polyReflect`,
  `Papers.arxiv_2412_03080.regularPolygonVertex`,
  `Papers.arxiv_2412_03080.ambientBilin_polarPoint_2`:
  polar coordinate unpacking, dihedral isometries of $\mathbb{X}^2$, and regular $m$-gon
  vertices.

## Source correspondence

* `Mass_Center_and_Pappus.tex`, `arXiv:2412.03080v1`,
  Subsection 4.2.3 (`\label{right triangle2}`, lines 1471–1536).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2412_03080

open Set

/-! ### 1. Regular $m$-Gon Trigonometric Parameters and Right-Triangle Polar Laws -/

/-- Apothem $b \in (0, \pi/2)$ of a spherical regular $m$-gon with side length $a$
(`0 < a < 2 * π / m`, `3 ≤ m`), defined by $\sin b = \tan(a / 2) / \tan(\pi / m)$. -/
def sphApothem (m : ℕ) (a : ℝ) : ℝ :=
  Real.arcsin (Real.tan (a / 2) / Real.tan (Real.pi / m))

theorem sphApothem_def (m : ℕ) (a : ℝ) :
    sphApothem m a = Real.arcsin (Real.tan (a / 2) / Real.tan (Real.pi / m)) := by rfl

/-- Circumradius $c \in (0, \pi/2)$ of a spherical regular $m$-gon, defined by
$\tan c = \tan b / \cos(\pi / m)$. -/
def sphCircumradius (m : ℕ) (a : ℝ) : ℝ :=
  Real.arctan (Real.tan (sphApothem m a) / Real.cos (Real.pi / m))

theorem sphCircumradius_def (m : ℕ) (a : ℝ) :
    sphCircumradius m a =
      Real.arctan (Real.tan (sphApothem m a) / Real.cos (Real.pi / m)) := by rfl

/-- Apothem $b > 0$ of a hyperbolic regular $m$-gon with side length $a > 0$ (`3 ≤ m`),
defined by $\sinh b = \tanh(a / 2) / \tan(\pi / m)$. -/
def hypApothem (m : ℕ) (a : ℝ) : ℝ :=
  Real.arsinh (Real.tanh (a / 2) / Real.tan (Real.pi / m))

theorem hypApothem_def (m : ℕ) (a : ℝ) :
    hypApothem m a = Real.arsinh (Real.tanh (a / 2) / Real.tan (Real.pi / m)) := by rfl

/-- Circumradius $c > 0$ of a hyperbolic regular $m$-gon, defined by
$\tanh c = \tanh b / \cos(\pi / m)$. -/
def hypCircumradius (m : ℕ) (a : ℝ) : ℝ :=
  Real.artanh (Real.tanh (hypApothem m a) / Real.cos (Real.pi / m))

theorem hypCircumradius_def (m : ℕ) (a : ℝ) :
    hypCircumradius m a =
      Real.artanh (Real.tanh (hypApothem m a) / Real.cos (Real.pi / m)) := by rfl

/-- Unified apothem $b$ of a regular $m$-gon of side length $a$ in geometry `G`. -/
def regularPolygonApothem (G : GeometryKind) (m : ℕ) (a : ℝ) : ℝ :=
  match G with
  | .euclidean => (a / 2) / Real.tan (Real.pi / m)
  | .spherical => sphApothem m a
  | .hyperbolic => hypApothem m a

theorem regularPolygonApothem_def (G : GeometryKind) (m : ℕ) (a : ℝ) :
    regularPolygonApothem G m a =
      match G with
      | .euclidean => (a / 2) / Real.tan (Real.pi / m)
      | .spherical => sphApothem m a
      | .hyperbolic => hypApothem m a := by rfl

@[simp, grind =] theorem regularPolygonApothem_spherical (m : ℕ) (a : ℝ) :
    regularPolygonApothem .spherical m a = sphApothem m a := by rfl

@[simp, grind =] theorem regularPolygonApothem_hyperbolic (m : ℕ) (a : ℝ) :
    regularPolygonApothem .hyperbolic m a = hypApothem m a := by rfl

/-- Unified circumradius $c$ of a regular $m$-gon of side length $a$ in geometry `G`. -/
def regularPolygonCircumradius (G : GeometryKind) (m : ℕ) (a : ℝ) : ℝ :=
  match G with
  | .euclidean => (a / 2) / Real.sin (Real.pi / m)
  | .spherical => sphCircumradius m a
  | .hyperbolic => hypCircumradius m a

theorem regularPolygonCircumradius_def (G : GeometryKind) (m : ℕ) (a : ℝ) :
    regularPolygonCircumradius G m a =
      match G with
      | .euclidean => (a / 2) / Real.sin (Real.pi / m)
      | .spherical => sphCircumradius m a
      | .hyperbolic => hypCircumradius m a := by rfl

@[simp, grind =] theorem regularPolygonCircumradius_spherical (m : ℕ) (a : ℝ) :
    regularPolygonCircumradius .spherical m a = sphCircumradius m a := by rfl

@[simp, grind =] theorem regularPolygonCircumradius_hyperbolic (m : ℕ) (a : ℝ) :
    regularPolygonCircumradius .hyperbolic m a = hypCircumradius m a := by rfl

/-- Sector polar boundary radius $r(\varphi)$ satisfying
$\tan_X r(\varphi) = \tan_X b / \cos \varphi$. -/
def regularPolygonPolarRadius (G : GeometryKind) (m : ℕ) (a φ : ℝ) : ℝ :=
  match G with
  | .euclidean => regularPolygonApothem .euclidean m a / Real.cos φ
  | .spherical => Real.arctan (Real.tan (sphApothem m a) / Real.cos φ)
  | .hyperbolic => Real.artanh (Real.tanh (hypApothem m a) / Real.cos φ)

theorem regularPolygonPolarRadius_def (G : GeometryKind) (m : ℕ) (a φ : ℝ) :
    regularPolygonPolarRadius G m a φ =
      match G with
      | .euclidean => regularPolygonApothem .euclidean m a / Real.cos φ
      | .spherical => Real.arctan (Real.tan (sphApothem m a) / Real.cos φ)
      | .hyperbolic => Real.artanh (Real.tanh (hypApothem m a) / Real.cos φ) := by rfl

@[simp, grind =] theorem regularPolygonPolarRadius_spherical (m : ℕ) (a φ : ℝ) :
    regularPolygonPolarRadius .spherical m a φ =
      Real.arctan (Real.tan (sphApothem m a) / Real.cos φ) := by rfl

@[simp, grind =] theorem regularPolygonPolarRadius_hyperbolic (m : ℕ) (a φ : ℝ) :
    regularPolygonPolarRadius .hyperbolic m a φ =
      Real.artanh (Real.tanh (hypApothem m a) / Real.cos φ) := by rfl

/-- For `3 ≤ m`, the half-central angle `π / m` lies in `(0, π / 2)`. -/
theorem pi_div_mem_Ioo {m : ℕ} (hm : 3 ≤ m) : Real.pi / m ∈ Ioo 0 (Real.pi / 2) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have h2_lt : (2 : ℝ) < m := by exact_mod_cast (by omega : 2 < m)
  exact ⟨div_pos Real.pi_pos hm_pos, div_lt_div_of_pos_left Real.pi_pos two_pos h2_lt⟩

/-- Basic parameter inequalities for spherical regular $m$-gons (`3 ≤ m`, `0 < a < 2π / m`). -/
theorem sph_params_bounds {m : ℕ} (hm : 3 ≤ m) {a : ℝ} (ha0 : 0 < a)
    (ha : a < 2 * Real.pi / m) :
    0 < a / 2 ∧ a / 2 < Real.pi / m ∧ Real.pi / m < Real.pi / 2 ∧
      0 < Real.tan (a / 2) ∧ Real.tan (a / 2) < Real.tan (Real.pi / m) ∧
      0 < Real.tan (a / 2) / Real.tan (Real.pi / m) ∧
      Real.tan (a / 2) / Real.tan (Real.pi / m) < 1 := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hθ := pi_div_mem_Ioo hm
  have hhalf_pos : 0 < a / 2 := by linarith
  have hhalf_lt : a / 2 < Real.pi / m := by
    rw [div_lt_div_iff₀ two_pos hm_pos]; linarith [(lt_div_iff₀ hm_pos).mp ha]
  have hhalf_lt_pi2 : a / 2 < Real.pi / 2 := hhalf_lt.trans hθ.2
  have hta : 0 < Real.tan (a / 2) := Real.tan_pos_of_pos_of_lt_pi_div_two hhalf_pos hhalf_lt_pi2
  have htan_lt : Real.tan (a / 2) < Real.tan (Real.pi / m) :=
    Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos], hhalf_lt_pi2⟩
      ⟨by linarith [Real.pi_pos], hθ.2⟩ hhalf_lt
  have htθ : 0 < Real.tan (Real.pi / m) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two hθ.1 hθ.2
  exact ⟨hhalf_pos, hhalf_lt, hθ.2, hta, htan_lt, div_pos hta htθ, (div_lt_one htθ).mpr htan_lt⟩

/-- Basic bounds and identities for `sphApothem m a` (`0 < b < π / 2`,
$\tan(a / 2) = \tan(\pi / m) \sin b$, and $\cot^2 b = \alpha^2 - 1$). -/
theorem sphApothem_props {m : ℕ} (hm : 3 ≤ m) {a : ℝ} (ha0 : 0 < a) (ha : a < 2 * Real.pi / m) :
    let b := sphApothem m a
    let α := Real.tan (Real.pi / m) * (Real.tan (a / 2))⁻¹
    0 < b ∧ b < Real.pi / 2 ∧
      Real.sin b = Real.tan (a / 2) / Real.tan (Real.pi / m) ∧
      Real.tan (a / 2) = Real.tan (Real.pi / m) * Real.sin b ∧
      (Real.tan b)⁻¹ ^ 2 = α ^ 2 - 1 := by
  dsimp only
  obtain ⟨hhalf_pos, hhalf_lt, hθ_lt, hta, _, hq_pos, hq_lt⟩ := sph_params_bounds hm ha0 ha
  have hθ_pos : 0 < Real.pi / m := (pi_div_mem_Ioo hm).1
  have htθ : 0 < Real.tan (Real.pi / m) := Real.tan_pos_of_pos_of_lt_pi_div_two hθ_pos hθ_lt
  set q := Real.tan (a / 2) / Real.tan (Real.pi / m)
  have hb0 : 0 < sphApothem m a := by rw [sphApothem_def, Real.arcsin_pos]; exact hq_pos
  have hb_lt : sphApothem m a < Real.pi / 2 := by
    rw [sphApothem_def, Real.arcsin_lt_pi_div_two]; exact hq_lt
  have hsin : Real.sin (sphApothem m a) = q := by
    rw [sphApothem_def]; exact Real.sin_arcsin (by linarith) (by linarith)
  have htri : Real.tan (a / 2) = Real.tan (Real.pi / m) * Real.sin (sphApothem m a) := by
    rw [hsin]; dsimp only [q]; field_simp [htθ.ne']
  have hcot : (Real.tan (sphApothem m a))⁻¹ ^ 2 =
      (Real.tan (Real.pi / m) * (Real.tan (a / 2))⁻¹) ^ 2 - 1 := by
    have hsin_pos : 0 < Real.sin (sphApothem m a) :=
      Real.sin_pos_of_pos_of_lt_pi hb0 (by linarith)
    have hα_sin : (Real.tan (Real.pi / m) * (Real.tan (a / 2))⁻¹) *
        Real.sin (sphApothem m a) = 1 := by
      rw [hsin]; dsimp only [q]; field_simp [hta.ne', htθ.ne']
    have hcos_sq : Real.cos (sphApothem m a) ^ 2 =
        ((Real.tan (Real.pi / m) * (Real.tan (a / 2))⁻¹) ^ 2 - 1) *
          Real.sin (sphApothem m a) ^ 2 := by
      have hsq : (Real.tan (Real.pi / m) * (Real.tan (a / 2))⁻¹) ^ 2 *
          Real.sin (sphApothem m a) ^ 2 = 1 := by
        linear_combination (hα_sin.symm ▸ by ring :
          (Real.tan (Real.pi / m) * (Real.tan (a / 2))⁻¹ * Real.sin (sphApothem m a)) ^ 2 = 1)
      linarith [Real.sin_sq_add_cos_sq (sphApothem m a)]
    rw [Real.tan_eq_sin_div_cos, inv_div, div_pow, hcos_sq]
    field_simp [hsin_pos.ne']
  exact ⟨hb0, hb_lt, hsin, htri, hcot⟩

/-- Basic bounds and identities for `sphCircumradius m a`:
$0 < c < \pi / 2$ and $\tan b = \cos(\pi / m) \tan c$. -/
theorem sphCircumradius_props {m : ℕ} (hm : 3 ≤ m) {a : ℝ} (ha0 : 0 < a)
    (ha : a < 2 * Real.pi / m) :
    let b := sphApothem m a
    let c := sphCircumradius m a
    0 < c ∧ c < Real.pi / 2 ∧ Real.tan b = Real.cos (Real.pi / m) * Real.tan c := by
  dsimp only
  obtain ⟨hb0, hb_lt, _, _, _⟩ := sphApothem_props hm ha0 ha
  have hθ := pi_div_mem_Ioo hm
  have hcos_pos : 0 < Real.cos (Real.pi / m) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, hθ.2], hθ.2⟩
  have htanb_pos : 0 < Real.tan (sphApothem m a) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two hb0 hb_lt
  have hc0 : 0 < sphCircumradius m a := by
    rw [sphCircumradius_def, Real.arctan_pos]; exact div_pos htanb_pos hcos_pos
  have hc_lt : sphCircumradius m a < Real.pi / 2 := by
    rw [sphCircumradius_def]; exact Real.arctan_lt_pi_div_two _
  have htan : Real.tan (sphApothem m a) =
      Real.cos (Real.pi / m) * Real.tan (sphCircumradius m a) := by
    rw [sphCircumradius_def, Real.tan_arctan]; field_simp [hcos_pos.ne']
  exact ⟨hc0, hc_lt, htan⟩

/-- Spherical polar radius bounds and identities: for
`φ ∈ Icc (-(Real.pi / m)) (Real.pi / m)`, `r = regularPolygonPolarRadius .spherical m a φ`
satisfies $0 < r < \pi / 2$, `IsRightAngleAt A C D`, $\tan b = \cos \varphi \tan r$, and
$\sin^2 r = (\sin^2 \varphi + \alpha^2 \cos^2 \varphi)^{-1}$. -/
theorem sphPolarRadius_props {m : ℕ} (hm : 3 ≤ m) {a : ℝ} (ha0 : 0 < a)
    (ha : a < 2 * Real.pi / m) {φ : ℝ} (hφ : φ ∈ Icc (-(Real.pi / m)) (Real.pi / m)) :
    let b := sphApothem m a
    let r := regularPolygonPolarRadius .spherical m a φ
    let α := Real.tan (Real.pi / m) * (Real.tan (a / 2))⁻¹
    0 < r ∧ r < Real.pi / 2 ∧
      r ≤ sphCircumradius m a ∧
      Real.tan b = Real.cos φ * Real.tan r ∧
      IsRightAngleAt (ModelSpace.basePoint .spherical 2) (polarPoint .spherical (by decide) b 0)
        (polarPoint .spherical (by decide) r φ) ∧
      Real.sin r ^ 2 = (Real.sin φ ^ 2 + α ^ 2 * Real.cos φ ^ 2)⁻¹ := by
  dsimp only
  obtain ⟨hb0, hb_lt, _, htri1, _⟩ := sphApothem_props hm ha0 ha
  have hθ := pi_div_mem_Ioo hm
  have hcos_pos : 0 < Real.cos φ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, hθ.2], by linarith [hφ.2, hθ.2]⟩
  have htanb_pos : 0 < Real.tan (sphApothem m a) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two hb0 hb_lt
  set r := regularPolygonPolarRadius .spherical m a φ
  have hr0 : 0 < r := by
    dsimp only [r]; rw [regularPolygonPolarRadius_spherical, Real.arctan_pos]
    exact div_pos htanb_pos hcos_pos
  have hr_lt : r < Real.pi / 2 := by
    dsimp only [r]; rw [regularPolygonPolarRadius_spherical]; exact Real.arctan_lt_pi_div_two _
  have hcos_ge : Real.cos (Real.pi / m) ≤ Real.cos φ := by
    rw [← Real.cos_abs φ]
    exact Real.antitoneOn_cos ⟨abs_nonneg φ, le_trans (abs_le.mpr hφ) (by linarith [hθ.1, hθ.2])⟩
      ⟨hθ.1.le, by linarith [hθ.1, hθ.2]⟩ (abs_le.mpr hφ)
  have hcos_θ_pos : 0 < Real.cos (Real.pi / m) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, hθ.2], hθ.2⟩
  have hr_le : r ≤ sphCircumradius m a := by
    dsimp only [r]; rw [regularPolygonPolarRadius_spherical, sphCircumradius_def]
    exact Real.arctan_mono (div_le_div_of_nonneg_left htanb_pos.le hcos_θ_pos hcos_ge)
  have htanr : Real.tan (sphApothem m a) = Real.cos φ * Real.tan r := by
    dsimp only [r]; rw [regularPolygonPolarRadius_spherical, Real.tan_arctan]
    field_simp [hcos_pos.ne']
  have hright : IsRightAngleAt (ModelSpace.basePoint .spherical 2)
      (polarPoint .spherical (by decide) (sphApothem m a) 0)
      (polarPoint .spherical (by decide) r φ) :=
    (isRightAngleAt_polar_iff_spherical hb0 hb_lt hr0.le hr_lt φ).mpr htanr
  have hhalf_lt : a / 2 < Real.pi / 2 := (sph_params_bounds hm ha0 ha).2.1.trans hθ.2
  have hsq := (spherical_polar_radius_sin_sq (by linarith) hhalf_lt hθ.1 hθ.2 hb0 hb_lt hr0 hr_lt
    htri1 htanr).2
  exact ⟨hr0, hr_lt, hr_le, htanr, hright, hsq⟩

/-- Basic bounds and identities for `hypApothem m a`: $b > 0$,
$\sinh b = \tanh(a / 2) / \tan(\pi / m)$, $\tanh b < \cos(\pi / m)$, and
$\coth^2 b = \alpha^2 + 1$. -/
theorem hypApothem_props {m : ℕ} (hm : 3 ≤ m) {a : ℝ} (ha : 0 < a) :
    let b := hypApothem m a
    let α := Real.tan (Real.pi / m) * (Real.tanh (a / 2))⁻¹
    0 < b ∧
      Real.sinh b = Real.tanh (a / 2) / Real.tan (Real.pi / m) ∧
      Real.tanh (a / 2) = Real.tan (Real.pi / m) * Real.sinh b ∧
      Real.tanh b < Real.cos (Real.pi / m) ∧
      (Real.tanh b)⁻¹ ^ 2 = α ^ 2 + 1 := by
  dsimp only
  have hθ := pi_div_mem_Ioo hm
  have htθ : 0 < Real.tan (Real.pi / m) := Real.tan_pos_of_pos_of_lt_pi_div_two hθ.1 hθ.2
  have hcosθ : 0 < Real.cos (Real.pi / m) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, hθ.2], hθ.2⟩
  have hsinθ : 0 < Real.sin (Real.pi / m) :=
    Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.1, hθ.2])
  have htanh_pos : 0 < Real.tanh (a / 2) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr (by linarith)) (Real.cosh_pos _)
  have htanh_lt : Real.tanh (a / 2) < 1 := Real.tanh_lt_one (a / 2)
  set b := hypApothem m a
  have hb0 : 0 < b := by
    dsimp only [b]; rw [hypApothem_def, Real.arsinh_pos_iff]; exact div_pos htanh_pos htθ
  have hsinh : Real.sinh b = Real.tanh (a / 2) / Real.tan (Real.pi / m) := by
    dsimp only [b]; rw [hypApothem_def, Real.sinh_arsinh]
  have htri : Real.tanh (a / 2) = Real.tan (Real.pi / m) * Real.sinh b := by
    rw [hsinh]; field_simp [htθ.ne']
  have hsinhb_pos : 0 < Real.sinh b := Real.sinh_pos_iff.mpr hb0
  have htanhb_pos : 0 < Real.tanh b := by
    rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos hsinhb_pos (Real.cosh_pos b)
  have hsinh_lt_cot : Real.sinh b < Real.cos (Real.pi / m) / Real.sin (Real.pi / m) := by
    rw [hsinh, Real.tan_eq_sin_div_cos, div_div_eq_mul_div, div_lt_div_iff₀ hsinθ hsinθ]
    have hmul : Real.tanh (a / 2) * Real.cos (Real.pi / m) < 1 * Real.cos (Real.pi / m) :=
      mul_lt_mul_of_pos_right htanh_lt hcosθ
    nlinarith
  have hcosh_mul : Real.cosh b ^ 2 * Real.sin (Real.pi / m) ^ 2 < 1 := by
    have hsinh_sq : Real.sinh b ^ 2 < Real.cos (Real.pi / m) ^ 2 / Real.sin (Real.pi / m) ^ 2 := by
      have h0 : 0 ≤ Real.sinh b := hsinhb_pos.le
      simpa [sq, div_mul_div_comm] using mul_self_lt_mul_self h0 hsinh_lt_cot
    have hsin2 : 0 < Real.sin (Real.pi / m) ^ 2 := sq_pos_of_pos hsinθ
    have h1 : Real.sinh b ^ 2 * Real.sin (Real.pi / m) ^ 2 < Real.cos (Real.pi / m) ^ 2 :=
      (lt_div_iff₀ hsin2).mp hsinh_sq
    nlinarith [Real.cosh_sq_sub_sinh_sq b, Real.sin_sq_add_cos_sq (Real.pi / m)]
  have htanh_lt_cos : Real.tanh b < Real.cos (Real.pi / m) := by
    have hsq : Real.tanh b ^ 2 < Real.cos (Real.pi / m) ^ 2 := by
      rw [Real.tanh_eq_sinh_div_cosh, div_pow, div_lt_iff₀ (sq_pos_of_pos (Real.cosh_pos b))]
      nlinarith [Real.cosh_sq_sub_sinh_sq b, Real.sin_sq_add_cos_sq (Real.pi / m)]
    nlinarith [htanhb_pos, hcosθ]
  have hcoth : (Real.tanh b)⁻¹ ^ 2 =
      (Real.tan (Real.pi / m) * (Real.tanh (a / 2))⁻¹) ^ 2 + 1 := by
    have hα_sinhb : (Real.tan (Real.pi / m) * (Real.tanh (a / 2))⁻¹) * Real.sinh b = 1 := by
      rw [htri]; field_simp [htθ.ne', htanh_pos.ne', hsinhb_pos.ne']
    have hsq : (Real.tan (Real.pi / m) * (Real.tanh (a / 2))⁻¹) ^ 2 * Real.sinh b ^ 2 = 1 := by
      linear_combination (hα_sinhb.symm ▸ by ring :
        (Real.tan (Real.pi / m) * (Real.tanh (a / 2))⁻¹ * Real.sinh b) ^ 2 = 1)
    have hcosh_sq : Real.cosh b ^ 2 =
        ((Real.tan (Real.pi / m) * (Real.tanh (a / 2))⁻¹) ^ 2 + 1) * Real.sinh b ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq b]
    rw [Real.tanh_eq_sinh_div_cosh, inv_div, div_pow, hcosh_sq]
    field_simp [hsinhb_pos.ne']
  exact ⟨hb0, hsinh, htri, htanh_lt_cos, hcoth⟩

/-- Basic bounds and identities for `hypCircumradius m a`:
$c > 0$ and $\tanh b = \cos(\pi / m) \tanh c$. -/
theorem hypCircumradius_props {m : ℕ} (hm : 3 ≤ m) {a : ℝ} (ha : 0 < a) :
    let b := hypApothem m a
    let c := hypCircumradius m a
    0 < c ∧ Real.tanh b = Real.cos (Real.pi / m) * Real.tanh c := by
  dsimp only
  obtain ⟨hb0, _, _, htanh_lt, _⟩ := hypApothem_props hm ha
  have hθ := pi_div_mem_Ioo hm
  have hcos_pos : 0 < Real.cos (Real.pi / m) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, hθ.2], hθ.2⟩
  have htanhb_pos : 0 < Real.tanh (hypApothem m a) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr hb0) (Real.cosh_pos _)
  have hq_pos : 0 < Real.tanh (hypApothem m a) / Real.cos (Real.pi / m) :=
    div_pos htanhb_pos hcos_pos
  have hq_lt : Real.tanh (hypApothem m a) / Real.cos (Real.pi / m) < 1 :=
    (div_lt_one hcos_pos).mpr htanh_lt
  have hc0 : 0 < hypCircumradius m a := by
    rw [hypCircumradius_def]; exact Real.artanh_pos ⟨hq_pos, hq_lt⟩
  have htanhc : Real.tanh (hypApothem m a) =
      Real.cos (Real.pi / m) * Real.tanh (hypCircumradius m a) := by
    rw [hypCircumradius_def, Real.tanh_artanh ⟨by linarith, hq_lt⟩]
    field_simp [hcos_pos.ne']
  exact ⟨hc0, htanhc⟩

/-- Hyperbolic polar radius bounds and identities: for `φ ∈ Icc (-(Real.pi / m)) (Real.pi / m)`,
`r = regularPolygonPolarRadius .hyperbolic m a φ` satisfies $0 < r \le c$,
`IsRightAngleAt A C D`, $\tanh b = \cos \varphi \tanh r$, and
$\sinh^2 r = (\alpha^2 \cos^2 \varphi - \sin^2 \varphi)^{-1}$. -/
theorem hypPolarRadius_props {m : ℕ} (hm : 3 ≤ m) {a : ℝ} (ha : 0 < a)
    {φ : ℝ} (hφ : φ ∈ Icc (-(Real.pi / m)) (Real.pi / m)) :
    let b := hypApothem m a
    let r := regularPolygonPolarRadius .hyperbolic m a φ
    let α := Real.tan (Real.pi / m) * (Real.tanh (a / 2))⁻¹
    0 < r ∧ r ≤ hypCircumradius m a ∧
      Real.tanh b = Real.cos φ * Real.tanh r ∧
      IsRightAngleAt (ModelSpace.basePoint .hyperbolic 2)
        (polarPoint .hyperbolic (by decide) b 0)
        (polarPoint .hyperbolic (by decide) r φ) ∧
      Real.sinh r ^ 2 = (α ^ 2 * Real.cos φ ^ 2 - Real.sin φ ^ 2)⁻¹ := by
  dsimp only
  obtain ⟨hb0, _, htri1, htanh_lt, _⟩ := hypApothem_props hm ha
  have hθ := pi_div_mem_Ioo hm
  have hcos_pos : 0 < Real.cos φ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, hθ.2], by linarith [hφ.2, hθ.2]⟩
  have hcos_θ_pos : 0 < Real.cos (Real.pi / m) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, hθ.2], hθ.2⟩
  have hcos_ge : Real.cos (Real.pi / m) ≤ Real.cos φ := by
    rw [← Real.cos_abs φ]
    exact Real.antitoneOn_cos ⟨abs_nonneg φ, le_trans (abs_le.mpr hφ) (by linarith [hθ.1, hθ.2])⟩
      ⟨hθ.1.le, by linarith [hθ.1, hθ.2]⟩ (abs_le.mpr hφ)
  have htanhb_pos : 0 < Real.tanh (hypApothem m a) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr hb0) (Real.cosh_pos _)
  have hq_pos : 0 < Real.tanh (hypApothem m a) / Real.cos φ := div_pos htanhb_pos hcos_pos
  have hq_lt : Real.tanh (hypApothem m a) / Real.cos φ < 1 :=
    (div_lt_one hcos_pos).mpr (lt_of_lt_of_le htanh_lt hcos_ge)
  have hqc_lt : Real.tanh (hypApothem m a) / Real.cos (Real.pi / m) < 1 :=
    (div_lt_one hcos_θ_pos).mpr htanh_lt
  set r := regularPolygonPolarRadius .hyperbolic m a φ
  have hr0 : 0 < r := by
    dsimp only [r]; rw [regularPolygonPolarRadius_hyperbolic]
    exact Real.artanh_pos ⟨hq_pos, hq_lt⟩
  have hr_le : r ≤ hypCircumradius m a := by
    dsimp only [r]; rw [regularPolygonPolarRadius_hyperbolic, hypCircumradius_def]
    have hdiv_le : Real.tanh (hypApothem m a) / Real.cos φ ≤
        Real.tanh (hypApothem m a) / Real.cos (Real.pi / m) :=
      div_le_div_of_nonneg_left htanhb_pos.le hcos_θ_pos hcos_ge
    rcases eq_or_lt_of_le hdiv_le with heq | hlt
    · rw [heq]
    · exact (Real.artanh_lt_artanh (by linarith) hqc_lt hlt).le
  have htanhr : Real.tanh (hypApothem m a) = Real.cos φ * Real.tanh r := by
    dsimp only [r]; rw [regularPolygonPolarRadius_hyperbolic, Real.tanh_artanh ⟨by linarith, hq_lt⟩]
    field_simp [hcos_pos.ne']
  have hright : IsRightAngleAt (ModelSpace.basePoint .hyperbolic 2)
      (polarPoint .hyperbolic (by decide) (hypApothem m a) 0)
      (polarPoint .hyperbolic (by decide) r φ) :=
    (isRightAngleAt_polar_iff_hyperbolic hb0 hr0.le φ).mpr htanhr
  have hsq := (hyperbolic_polar_radius_sinh_sq (by linarith) hθ.1 hθ.2 hb0 hr0 htri1 htanhr).2
  exact ⟨hr0, hr_le, htanhr, hright, hsq⟩

/-! ### 2. Polar Coordinate Unpacking, Dihedral Isometries, and Vertices -/

/-- Explicit ambient coordinates of `polarPoint G hG r φ` for `G ≠ .euclidean`:
`(sin_X r sin φ, sin_X r cos φ, cos_X r)`. -/
theorem polarPoint_coords {G : GeometryKind} (hG : G ≠ .euclidean) (r φ : ℝ) :
    (polarPoint G hG r φ).val 0 = sinX G r * Real.sin φ ∧
      (polarPoint G hG r φ).val 1 = sinX G r * Real.cos φ ∧
      (polarPoint G hG r φ).val 2 = cosX G r := by
  have h0_eq : (0 : Fin 2) = (0 : Fin 1).castSucc := rfl
  have h1_eq : (1 : Fin 2) = Fin.last 1 := rfl
  have h0' : (0 : Fin 3) = (0 : Fin 2).castSucc := rfl
  have h1' : (1 : Fin 3) = (1 : Fin 2).castSucc := rfl
  have h2' : (2 : Fin 3) = Fin.last 2 := rfl
  cases G
  · exact False.elim (hG rfl)
  · simp only [polarPoint_def, val_stdParamModel, stdParam_def, sinX_spherical, cosX_spherical]
    rw [h0', h1', h2', Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last, h0_eq, h1_eq,
      unitSphereParam_succ_castSucc, unitSphereParam_succ_last, unitSphereParam_zero]
    simp
  · simp only [polarPoint_def, val_stdParamModel, stdParam_def, sinX_hyperbolic, cosX_hyperbolic]
    rw [h0', h1', h2', Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last, h0_eq, h1_eq,
      unitSphereParam_succ_castSucc, unitSphereParam_succ_last, unitSphereParam_zero]
    simp

/-- Explicit coordinate expansion of `ambientBilin G 2 u v` in `Ambient 2`. -/
theorem ambientBilin_two_apply (G : GeometryKind) (u v : Ambient 2) :
    ambientBilin G 2 u v = u 0 * v 0 + u 1 * v 1 + deltaSign G * (u 2 * v 2) := by
  rw [ambientBilin_apply, Fin.sum_univ_two]
  rfl

private lemma isometry_of_ambientBilin_map {G : GeometryKind} (L : Ambient 2 → Ambient 2)
    (hsub : ∀ u v, L u - L v = L (u - v))
    (hbil : ∀ u v, ambientBilin G 2 (L u) (L v) = ambientBilin G 2 u v)
    (hmem : ∀ {v : Ambient 2}, v ∈ modelSet G 2 → L v ∈ modelSet G 2) :
    Isometry fun p : ModelSpace G 2 ↦ (⟨L p.val, hmem p.property⟩ : ModelSpace G 2) := by
  refine Isometry.of_dist_eq fun p q ↦ ?_
  cases G
  · rw [ModelSpace.dist_euclidean_eq, ModelSpace.dist_euclidean_eq]
    have hsq : ‖L p.val - L q.val‖ ^ 2 = ‖p.val - q.val‖ ^ 2 := by
      rw [hsub, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        ← ambientBilin_euclidean, ← ambientBilin_euclidean, hbil]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  · rw [ModelSpace.dist_spherical_eq, ModelSpace.dist_spherical_eq]
    exact congrArg Real.arccos (hbil _ _)
  · rw [ModelSpace.dist_hyperbolic_eq, ModelSpace.dist_hyperbolic_eq]
    exact congrArg (fun t ↦ Real.arcosh (-t)) (hbil _ _)

/-- Planar rotation around the last axis in `Ambient 2` preserving `modelSet G 2`. -/
def rotAmbient (θ : ℝ) (v : Ambient 2) : Ambient 2 :=
  WithLp.toLp 2 ![v 0 * Real.cos θ + v 1 * Real.sin θ,
    -v 0 * Real.sin θ + v 1 * Real.cos θ, v 2]

theorem rotAmbient_apply (θ : ℝ) (v : Ambient 2) :
    rotAmbient θ v 0 = v 0 * Real.cos θ + v 1 * Real.sin θ ∧
    rotAmbient θ v 1 = -v 0 * Real.sin θ + v 1 * Real.cos θ ∧
    rotAmbient θ v 2 = v 2 := by
  simp [rotAmbient]

@[simp, grind =] theorem rotAmbient_zero (v : Ambient 2) : rotAmbient 0 v = v := by
  ext i; fin_cases i <;> simp [rotAmbient]

theorem rotAmbient_two_pi (v : Ambient 2) : rotAmbient (2 * Real.pi) v = v := by
  ext i; fin_cases i <;> simp [rotAmbient]

theorem rotAmbient_add (θ₁ θ₂ : ℝ) (v : Ambient 2) :
    rotAmbient θ₂ (rotAmbient θ₁ v) = rotAmbient (θ₁ + θ₂) v := by
  ext i
  fin_cases i <;> simp [rotAmbient, Real.cos_add, Real.sin_add] <;> ring

theorem ambientBilin_rotAmbient (G : GeometryKind) (θ : ℝ) (u v : Ambient 2) :
    ambientBilin G 2 (rotAmbient θ u) (rotAmbient θ v) = ambientBilin G 2 u v := by
  rw [ambientBilin_two_apply, ambientBilin_two_apply]
  simp only [rotAmbient, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  linear_combination (u 0 * v 0 + u 1 * v 1) * Real.sin_sq_add_cos_sq θ

theorem rotAmbient_mem_modelSet {G : GeometryKind} (θ : ℝ) {v : Ambient 2}
    (hv : v ∈ modelSet G 2) : rotAmbient θ v ∈ modelSet G 2 := by
  cases G
  · simpa [mem_modelSet_euclidean, rotAmbient] using hv
  · rw [mem_modelSet_spherical, ambientBilin_rotAmbient]; exact mem_modelSet_spherical.mp hv
  · rw [mem_modelSet_hyperbolic, ambientBilin_rotAmbient]
    have hv' := mem_modelSet_hyperbolic.mp hv
    exact ⟨hv'.1, by simpa [rotAmbient] using hv'.2⟩

/-- Counterclockwise rotation by angle `θ` around the basepoint `(0, 0, 1)` in `ModelSpace G 2`,
sending `polarPoint G r φ` to `polarPoint G r (φ + θ)`. -/
def polyRotate (G : GeometryKind) (θ : ℝ) : ModelSpace G 2 ≃ᵢ ModelSpace G 2 where
  toFun p := ⟨rotAmbient θ p.val, rotAmbient_mem_modelSet θ p.property⟩
  invFun p := ⟨rotAmbient (-θ) p.val, rotAmbient_mem_modelSet (-θ) p.property⟩
  left_inv p := ModelSpace.ext (by
    change rotAmbient (-θ) (rotAmbient θ p.val) = p.val
    rw [rotAmbient_add, add_neg_cancel, rotAmbient_zero])
  right_inv p := ModelSpace.ext (by
    change rotAmbient θ (rotAmbient (-θ) p.val) = p.val
    rw [rotAmbient_add, neg_add_cancel, rotAmbient_zero])
  isometry_toFun := isometry_of_ambientBilin_map (rotAmbient θ)
    (fun u v ↦ by ext i; fin_cases i <;> simp [rotAmbient] <;> ring)
    (ambientBilin_rotAmbient G θ) (rotAmbient_mem_modelSet θ)

@[simp, grind =] theorem val_polyRotate (G : GeometryKind) (θ : ℝ) (p : ModelSpace G 2) :
    (polyRotate G θ p).val = rotAmbient θ p.val := by rfl

@[simp, grind =] theorem polyRotate_symm (G : GeometryKind) (θ : ℝ) :
    (polyRotate G θ).symm = polyRotate G (-θ) :=
  IsometryEquiv.ext fun _ ↦ rfl

theorem polyRotate_add (G : GeometryKind) (θ₁ θ₂ : ℝ) (p : ModelSpace G 2) :
    polyRotate G θ₂ (polyRotate G θ₁ p) = polyRotate G (θ₁ + θ₂) p :=
  ModelSpace.ext (rotAmbient_add θ₁ θ₂ p.val)

@[simp, grind =] theorem polyRotate_basePoint (G : GeometryKind) (θ : ℝ) :
    polyRotate G θ (ModelSpace.basePoint G 2) = ModelSpace.basePoint G 2 :=
  ModelSpace.ext (by ext i; fin_cases i <;> simp [rotAmbient, ModelSpace.val_basePoint])

theorem polyRotate_polarPoint {G : GeometryKind} (hG : G ≠ .euclidean) (θ r φ : ℝ) :
    polyRotate G θ (polarPoint G hG r φ) = polarPoint G hG r (φ + θ) := by
  obtain ⟨h0a, h1a, h2a⟩ := polarPoint_coords hG r φ
  obtain ⟨h0b, h1b, h2b⟩ := polarPoint_coords hG r (φ + θ)
  apply ModelSpace.ext; ext i; fin_cases i
  · change rotAmbient θ (polarPoint G hG r φ).val 0 = (polarPoint G hG r (φ + θ)).val 0
    rw [(rotAmbient_apply θ _).1, h0a, h1a, h0b, Real.sin_add]; ring
  · change rotAmbient θ (polarPoint G hG r φ).val 1 = (polarPoint G hG r (φ + θ)).val 1
    rw [(rotAmbient_apply θ _).2.1, h0a, h1a, h1b, Real.cos_add]; ring
  · change rotAmbient θ (polarPoint G hG r φ).val 2 = (polarPoint G hG r (φ + θ)).val 2
    rw [(rotAmbient_apply θ _).2.2, h2a, h2b]

/-- Reflection across the vertical hyperplane `x₀ = 0` in `Ambient 2`. -/
def reflAmbient (v : Ambient 2) : Ambient 2 :=
  WithLp.toLp 2 ![-v 0, v 1, v 2]

theorem reflAmbient_apply (v : Ambient 2) :
    reflAmbient v 0 = -v 0 ∧ reflAmbient v 1 = v 1 ∧ reflAmbient v 2 = v 2 := by
  simp [reflAmbient]

@[simp, grind =] theorem reflAmbient_reflAmbient (v : Ambient 2) :
    reflAmbient (reflAmbient v) = v := by
  ext i; fin_cases i <;> simp [reflAmbient]

theorem ambientBilin_reflAmbient (G : GeometryKind) (u v : Ambient 2) :
    ambientBilin G 2 (reflAmbient u) (reflAmbient v) = ambientBilin G 2 u v := by
  rw [ambientBilin_two_apply, ambientBilin_two_apply]
  simp only [reflAmbient, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem reflAmbient_mem_modelSet {G : GeometryKind} {v : Ambient 2} (hv : v ∈ modelSet G 2) :
    reflAmbient v ∈ modelSet G 2 := by
  cases G
  · simpa [mem_modelSet_euclidean, reflAmbient] using hv
  · rw [mem_modelSet_spherical, ambientBilin_reflAmbient]; exact mem_modelSet_spherical.mp hv
  · rw [mem_modelSet_hyperbolic, ambientBilin_reflAmbient]
    have hv' := mem_modelSet_hyperbolic.mp hv
    exact ⟨hv'.1, by simpa [reflAmbient] using hv'.2⟩

/-- Reflection across the vertical plane `x₀ = 0` in `ModelSpace G 2`, sending
`polarPoint G r φ` to `polarPoint G r (-φ)`. -/
def polyReflect (G : GeometryKind) : ModelSpace G 2 ≃ᵢ ModelSpace G 2 where
  toFun p := ⟨reflAmbient p.val, reflAmbient_mem_modelSet p.property⟩
  invFun p := ⟨reflAmbient p.val, reflAmbient_mem_modelSet p.property⟩
  left_inv p := ModelSpace.ext (reflAmbient_reflAmbient p.val)
  right_inv p := ModelSpace.ext (reflAmbient_reflAmbient p.val)
  isometry_toFun := isometry_of_ambientBilin_map reflAmbient
    (fun u v ↦ by ext i; fin_cases i <;> simp [reflAmbient]; ring)
    (ambientBilin_reflAmbient G) reflAmbient_mem_modelSet

@[simp, grind =] theorem val_polyReflect (G : GeometryKind) (p : ModelSpace G 2) :
    (polyReflect G p).val = reflAmbient p.val := by rfl

@[simp, grind =] theorem polyReflect_symm (G : GeometryKind) :
    (polyReflect G).symm = polyReflect G :=
  IsometryEquiv.ext fun _ ↦ rfl

@[simp, grind =] theorem polyReflect_basePoint (G : GeometryKind) :
    polyReflect G (ModelSpace.basePoint G 2) = ModelSpace.basePoint G 2 :=
  ModelSpace.ext (by ext i; fin_cases i <;> simp [reflAmbient, ModelSpace.val_basePoint])

theorem polyReflect_polarPoint {G : GeometryKind} (hG : G ≠ .euclidean) (r φ : ℝ) :
    polyReflect G (polarPoint G hG r φ) = polarPoint G hG r (-φ) := by
  obtain ⟨h0a, h1a, h2a⟩ := polarPoint_coords hG r φ
  obtain ⟨h0b, h1b, h2b⟩ := polarPoint_coords hG r (-φ)
  apply ModelSpace.ext; ext i; fin_cases i
  · change reflAmbient (polarPoint G hG r φ).val 0 = (polarPoint G hG r (-φ)).val 0
    simp [reflAmbient, h0a, h0b, Real.sin_neg]
  · change reflAmbient (polarPoint G hG r φ).val 1 = (polarPoint G hG r (-φ)).val 1
    simp [reflAmbient, h1a, h1b, Real.cos_neg]
  · change reflAmbient (polarPoint G hG r φ).val 2 = (polarPoint G hG r (-φ)).val 2
    simp [reflAmbient, h2a, h2b]

/-- Vertex $k \in \mathrm{Fin}\,m$ of the regular $m$-gon $P_m(a)$ centered at `(0, 0, 1)` for
non-Euclidean geometry ($G \neq \mathrm{.euclidean}$), placed at polar radius
$c = \mathrm{regularPolygonCircumradius}\, G\, m\, a$ and azimuth $2 \pi k / m + \pi / m$
(so the edge between `k = m - 1` and `k = 0` has midpoint at azimuth `0` and distance $b$ from
`(0, 0, 1)`). -/
def regularPolygonVertex (G : GeometryKind) (hG : G ≠ .euclidean) (m : ℕ) (a : ℝ)
    (k : Fin m) : ModelSpace G 2 :=
  polarPoint G hG (regularPolygonCircumradius G m a)
    (2 * Real.pi * (k : ℝ) / m + Real.pi / m)

theorem regularPolygonVertex_def (G : GeometryKind) (hG : G ≠ .euclidean) (m : ℕ) (a : ℝ)
    (k : Fin m) :
    regularPolygonVertex G hG m a k =
      polarPoint G hG (regularPolygonCircumradius G m a)
        (2 * Real.pi * (k : ℝ) / m + Real.pi / m) := by rfl

theorem polarPoint_add_two_pi {G : GeometryKind} (hG : G ≠ .euclidean) (r φ : ℝ) :
    polarPoint G hG r (φ + 2 * Real.pi) = polarPoint G hG r φ := by
  obtain ⟨h0a, h1a, h2a⟩ := polarPoint_coords hG r (φ + 2 * Real.pi)
  obtain ⟨h0b, h1b, h2b⟩ := polarPoint_coords hG r φ
  apply ModelSpace.ext; ext i; fin_cases i
  · change (polarPoint G hG r (φ + 2 * Real.pi)).val 0 = (polarPoint G hG r φ).val 0
    rw [h0a, h0b, Real.sin_add_two_pi]
  · change (polarPoint G hG r (φ + 2 * Real.pi)).val 1 = (polarPoint G hG r φ).val 1
    rw [h1a, h1b, Real.cos_add_two_pi]
  · change (polarPoint G hG r (φ + 2 * Real.pi)).val 2 = (polarPoint G hG r φ).val 2
    rw [h2a, h2b]

theorem polyRotate_regularPolygonVertex {G : GeometryKind} (hG : G ≠ .euclidean)
    {m : ℕ} [NeZero m] (a : ℝ) (k : Fin m) :
    polyRotate G (2 * Real.pi / m) (regularPolygonVertex G hG m a k) =
      regularPolygonVertex G hG m a (k + 1) := by
  have hm : 0 < m := NeZero.pos m
  by_cases hm1 : m = 1
  · subst hm1
    rw [Subsingleton.elim (k + 1) k, regularPolygonVertex_def, polyRotate_polarPoint hG]
    simp only [Nat.cast_one, div_one]
    exact polarPoint_add_two_pi hG _ _
  · have hm_gt1 : 1 < m := by omega
    rw [regularPolygonVertex_def, polyRotate_polarPoint hG, regularPolygonVertex_def]
    have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    have h1_val : ((1 : Fin m) : ℕ) = 1 := Nat.mod_eq_of_lt hm_gt1
    by_cases hlt : (k : ℕ) + 1 < m
    · have hval : ((k + 1 : Fin m) : ℕ) = (k : ℕ) + 1 := by
        change ((k : ℕ) + ((1 : Fin m) : ℕ)) % m = (k : ℕ) + 1
        rw [h1_val, Nat.mod_eq_of_lt hlt]
      rw [hval]; congr 1; push_cast; ring
    · have hk_eq : (k : ℕ) + 1 = m := by omega
      have hlast : k + 1 = 0 := by
        ext; change ((k : ℕ) + ((1 : Fin m) : ℕ)) % m = 0 % m
        rw [h1_val, hk_eq, Nat.mod_self, Nat.zero_mod]
      rw [hlast]
      have hsum : 2 * Real.pi * (k : ℝ) / m + Real.pi / m + 2 * Real.pi / m =
          (2 * Real.pi * ((0 : Fin m) : ℝ) / m + Real.pi / m) + 2 * Real.pi := by
        have hk_r : (k : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hk_eq
        simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_div, zero_add]
        calc 2 * Real.pi * (k : ℝ) / m + Real.pi / m + 2 * Real.pi / m
            = 2 * Real.pi * (((k : ℝ) + 1) / m) + Real.pi / m := by ring
          _ = 2 * Real.pi * ((m : ℝ) / m) + Real.pi / m := by rw [hk_r]
          _ = Real.pi / m + 2 * Real.pi := by field_simp [hm_ne]; ring
      rw [hsum, polarPoint_add_two_pi hG]

theorem regularPolygonVertex_last_eq_reflect {G : GeometryKind} (hG : G ≠ .euclidean)
    {m : ℕ} [NeZero m] (a : ℝ) :
    regularPolygonVertex G hG m a ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.zero_lt_one⟩ =
      polyReflect G (regularPolygonVertex G hG m a 0) := by
  have hm : 0 < m := NeZero.pos m
  rw [regularPolygonVertex_def, regularPolygonVertex_def, polyReflect_polarPoint hG]
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hm1 : (((⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ : Fin m) : ℕ) : ℝ) = (m : ℝ) - 1 := by
    simp [Nat.cast_sub hm]
  have hsum : 2 * Real.pi * ((m : ℝ) - 1) / m + Real.pi / m =
      (-(2 * Real.pi * ((0 : Fin m) : ℝ) / m + Real.pi / m)) + 2 * Real.pi := by
    simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_div, zero_add]
    field_simp [hm_ne]; ring
  rw [hm1, hsum, polarPoint_add_two_pi hG]

theorem ambientBilin_polarPoint_2 {G : GeometryKind} (hG : G ≠ .euclidean) (r₁ φ₁ r₂ φ₂ : ℝ) :
    ambientBilin G 2 (polarPoint G hG r₁ φ₁).val (polarPoint G hG r₂ φ₂).val =
      sinX G r₁ * sinX G r₂ * (Real.sin φ₁ * Real.sin φ₂ + Real.cos φ₁ * Real.cos φ₂) +
        deltaSign G * (cosX G r₁ * cosX G r₂) := by
  obtain ⟨ha0, ha1, ha2⟩ := polarPoint_coords hG r₁ φ₁
  obtain ⟨hb0, hb1, hb2⟩ := polarPoint_coords hG r₂ φ₂
  rw [ambientBilin_two_apply, ha0, ha1, ha2, hb0, hb1, hb2]
  ring

end Papers.arxiv_2412_03080
