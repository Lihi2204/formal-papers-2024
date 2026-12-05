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

public import Papers.arxiv_2412_03080.RegularPolygonDisk

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Artanh
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Dihedral Sector Decomposition and Polar Integration for Regular Polygons

Dihedral right-triangular sector decomposition of `regularPolygonDisk G hG m a` into $2m$ isometric
copies `sectorImage G hG m a k s` of `baseSector G hG m a` in $\mathbb{S}^2$ and $\mathbb{H}^2$,
boundary nullity and almost-everywhere injectivity `baseSectorDomain_boundary_null`,
`μHE[2]`-disjointness of distinct sectors `aedisjoint_sectorImage`, finite measure and
integrability, and single-sector integrals of `1` and `x.val 2` under standard Lean axioms.

## Source correspondence

* `Mass_Center_and_Pappus.tex`, `arXiv:2412.03080v1`,
  Subsection 4.2.3 (`\label{triangle2}`, lines 1471–1536).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2412_03080

open Bornology Function MeasureTheory Metric Set Topology
open scoped ENNReal

/-! ### 1. Base Triangular Sector, Dihedral Sector Images, and $2m$-Sector Partition -/

/-- Base half-sector in polar coordinates `(r, φ) ∈ ℝ²`: `0 ≤ φ ≤ π / m` and `0 ≤ r ≤ r(φ)`. -/
def baseSectorDomain (G : GeometryKind) (m : ℕ) (a : ℝ) : Set (Fin 2 → ℝ) :=
  {u | u 1 ∈ Icc 0 (Real.pi / m) ∧ u 0 ∈ Icc 0 (regularPolygonPolarRadius G m a (u 1))}

theorem baseSectorDomain_def (G : GeometryKind) (m : ℕ) (a : ℝ) :
    baseSectorDomain G m a =
      {u | u 1 ∈ Icc 0 (Real.pi / m) ∧
        u 0 ∈ Icc 0 (regularPolygonPolarRadius G m a (u 1))} := by rfl

@[simp, grind =] theorem mem_baseSectorDomain_iff (G : GeometryKind) (m : ℕ) (a : ℝ)
    (u : Fin 2 → ℝ) :
    u ∈ baseSectorDomain G m a ↔
      u 1 ∈ Icc 0 (Real.pi / m) ∧ u 0 ∈ Icc 0 (regularPolygonPolarRadius G m a (u 1)) := by
  rw [baseSectorDomain_def]; rfl

/-- Non-Euclidean polar coordinate parametrization `u ↦ polarPoint G hG (u 0) (u 1)` for
`u : Fin 2 → ℝ` ($G \neq \mathrm{.euclidean}$). -/
def polarParam (G : GeometryKind) (hG : G ≠ .euclidean) (u : Fin 2 → ℝ) : ModelSpace G 2 :=
  polarPoint G hG (u 0) (u 1)

theorem polarParam_def (G : GeometryKind) (hG : G ≠ .euclidean) (u : Fin 2 → ℝ) :
    polarParam G hG u = polarPoint G hG (u 0) (u 1) := by rfl

theorem polarParam_eq_stdParamModel (G : GeometryKind) (hG : G ≠ .euclidean) :
    polarParam G hG = stdParamModel G 2 := by
  funext u; rw [polarParam_def, polarPoint_def]; congr 1; ext j; fin_cases j <;> rfl

/-- The non-Euclidean polar-coordinate base right-triangular sector
`polarParam G hG '' baseSectorDomain G m a` ($G \neq \mathrm{.euclidean}$). -/
def baseSector (G : GeometryKind) (hG : G ≠ .euclidean) (m : ℕ) (a : ℝ) :
    Set (ModelSpace G 2) :=
  polarParam G hG '' baseSectorDomain G m a

theorem baseSector_def (G : GeometryKind) (hG : G ≠ .euclidean) (m : ℕ) (a : ℝ) :
    baseSector G hG m a = polarParam G hG '' baseSectorDomain G m a := by rfl

/-- Dihedral isometry `(k : Fin m, s : Bool)` mapping the base sector onto sector `(k, s)`. -/
def sectorIso (G : GeometryKind) (m : ℕ) (k : Fin m) (s : Bool) :
    ModelSpace G 2 ≃ᵢ ModelSpace G 2 :=
  if s then (polyReflect G).trans (polyRotate G (2 * Real.pi * (k : ℝ) / m))
  else polyRotate G (2 * Real.pi * (k : ℝ) / m)

theorem sectorIso_def (G : GeometryKind) (m : ℕ) (k : Fin m) (s : Bool) :
    sectorIso G m k s =
      if s then (polyReflect G).trans (polyRotate G (2 * Real.pi * (k : ℝ) / m))
      else polyRotate G (2 * Real.pi * (k : ℝ) / m) := by rfl

theorem val_sectorIso_last (G : GeometryKind) (m : ℕ) (k : Fin m) (s : Bool)
    (p : ModelSpace G 2) : (sectorIso G m k s p).val 2 = p.val 2 := by
  rw [sectorIso_def]; split_ifs
  · simp [(rotAmbient_apply _ _).2.2, (reflAmbient_apply _).2.2]
  · simp [(rotAmbient_apply _ _).2.2]

theorem sectorIso_polarPoint {G : GeometryKind} (hG : G ≠ .euclidean) (m : ℕ) (k : Fin m)
    (s : Bool) (r φ : ℝ) :
    sectorIso G m k s (polarPoint G hG r φ) =
      polarPoint G hG r ((if s then -φ else φ) + 2 * Real.pi * (k : ℝ) / m) := by
  rw [sectorIso_def]; split_ifs <;> simp [polyReflect_polarPoint hG, polyRotate_polarPoint hG]

/-- Sector image for dihedral element `(k : Fin m, s : Bool)` acting on `baseSector G hG m a`
($G \neq \mathrm{.euclidean}$). -/
def sectorImage (G : GeometryKind) (hG : G ≠ .euclidean) (m : ℕ) (a : ℝ) (k : Fin m)
    (s : Bool) : Set (ModelSpace G 2) :=
  sectorIso G m k s '' baseSector G hG m a

theorem sectorImage_def (G : GeometryKind) (hG : G ≠ .euclidean) (m : ℕ) (a : ℝ) (k : Fin m)
    (s : Bool) :
    sectorImage G hG m a k s = sectorIso G m k s '' baseSector G hG m a := by rfl

theorem sectorImage_eq_rotate_base_or_reflect (G : GeometryKind) (hG : G ≠ .euclidean) (m : ℕ)
    (a : ℝ) (k : Fin m) (s : Bool) :
    sectorImage G hG m a k s =
      polyRotate G (2 * Real.pi * (k : ℝ) / m) ''
        (if s then polyReflect G '' baseSector G hG m a else baseSector G hG m a) := by
  rw [sectorImage_def, sectorIso_def]; split_ifs <;> simp [Set.image_image]

private lemma polarRadius_bounds_Icc {G : GeometryKind} {m : ℕ} (hm : 3 ≤ m) {a : ℝ}
    (ha0 : 0 < a) (hGa : G = .spherical ∧ a < 2 * Real.pi / m ∨ G = .hyperbolic) {φ : ℝ}
    (hφ : φ ∈ Icc 0 (Real.pi / m)) :
    0 < regularPolygonPolarRadius G m a φ ∧
      regularPolygonPolarRadius G m a φ ≤ regularPolygonCircumradius G m a ∧
      (G = .spherical → regularPolygonPolarRadius G m a φ < Real.pi / 2) := by
  have hφ' : φ ∈ Icc (-(Real.pi / m)) (Real.pi / m) :=
    ⟨by linarith [hφ.1, (pi_div_mem_Ioo hm).1], hφ.2⟩
  rcases hGa with ⟨rfl, ha⟩ | rfl
  · obtain ⟨hr0, hr_lt, hrc, _⟩ := sphPolarRadius_props hm ha0 ha hφ'
    rw [regularPolygonCircumradius_spherical]; exact ⟨hr0, hrc, fun _ ↦ hr_lt⟩
  · obtain ⟨hr0, hrc, _⟩ := hypPolarRadius_props hm ha0 hφ'
    rw [regularPolygonCircumradius_hyperbolic]; exact ⟨hr0, hrc, fun h ↦ absurd h (by decide)⟩

private lemma cos_sub_two_pi_mul_div_le {m : ℕ} (hm : 3 ≤ m) {φ : ℝ}
    (hφ : φ ∈ Icc 0 (Real.pi / m)) (k : Fin m) :
    Real.cos (φ - 2 * Real.pi * (k : ℝ) / m) ≤ Real.cos φ := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hθ := pi_div_mem_Ioo hm
  by_cases hk0 : k.1 = 0
  · rw [hk0, Nat.cast_zero, mul_zero, zero_div, sub_zero]
  · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
    have hk_lt_m : (k : ℝ) < m := by exact_mod_cast k.isLt
    have h2pi_lt : 2 * Real.pi * (k : ℝ) / m < 2 * Real.pi := by
      rw [div_lt_iff₀ hm_pos]; nlinarith [Real.pi_pos]
    have h2pim_le : 2 * (Real.pi / m) ≤ 2 * Real.pi * (k : ℝ) / m := by
      rw [show 2 * (Real.pi / m) = 2 * Real.pi * 1 / m by ring]
      exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hm_pos.le
    set ψ := 2 * Real.pi * (k : ℝ) / m - φ
    have hψ0 : 0 ≤ ψ := by dsimp only [ψ]; linarith [hθ.1, hφ.2, h2pim_le]
    rcases le_or_gt ψ Real.pi with hle | hgt
    · rw [← Real.cos_neg, show -(φ - 2 * Real.pi * (k : ℝ) / m) = ψ by dsimp only [ψ]; ring]
      exact Real.antitoneOn_cos ⟨hφ.1, by linarith [hφ.2, hθ.2]⟩ ⟨hψ0, hle⟩
        (by dsimp only [ψ]; linarith [hφ.2, h2pim_le])
    · rw [show Real.cos (φ - 2 * Real.pi * (k : ℝ) / m) = Real.cos (2 * Real.pi - ψ) by
        rw [show 2 * Real.pi - ψ = (φ - 2 * Real.pi * (k : ℝ) / m) + 2 * Real.pi by
          dsimp only [ψ]; ring, Real.cos_add_two_pi]]
      exact Real.antitoneOn_cos ⟨hφ.1, by linarith [hφ.2, hθ.2]⟩
        ⟨by dsimp only [ψ]; linarith [hφ.1, h2pi_lt], by linarith⟩
        (by dsimp only [ψ]; linarith [h2pi_lt])

private lemma halfSpace_polar_iff {G : GeometryKind} {m : ℕ} (hm : 3 ≤ m) {a : ℝ} (ha0 : 0 < a)
    (hGa : G = .spherical ∧ a < 2 * Real.pi / m ∨ G = .hyperbolic) {r φ : ℝ}
    (hφ : φ ∈ Icc 0 (Real.pi / m)) (hr0 : 0 ≤ r)
    (hr_lt : G = .spherical → r < Real.pi / 2) :
    r ≤ regularPolygonPolarRadius G m a φ ↔
      0 ≤ cosX G r * sinX G (regularPolygonApothem G m a) -
        sinX G r * cosX G (regularPolygonApothem G m a) * Real.cos φ := by
  have hθ := pi_div_mem_Ioo hm
  have hφ' : φ ∈ Icc (-(Real.pi / m)) (Real.pi / m) := ⟨by linarith [hφ.1, hθ.1], hφ.2⟩
  have hcos_φ : 0 < Real.cos φ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, Real.pi_pos], lt_of_le_of_lt hφ.2 hθ.2⟩
  rcases hGa with ⟨rfl, ha⟩ | rfl
  · obtain ⟨_, hb_lt, _, _, _⟩ := sphApothem_props hm ha0 ha
    obtain ⟨_, hrp_lt, _, htanr, _, _⟩ := sphPolarRadius_props hm ha0 ha hφ'
    have hcr : 0 < Real.cos r := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hr_lt rfl⟩
    have hcb : 0 < Real.cos (sphApothem m a) := Real.cos_pos_of_mem_Ioo ⟨by linarith, hb_lt⟩
    rw [cosX_spherical, sinX_spherical, cosX_spherical, sinX_spherical,
      regularPolygonApothem_spherical, ← Real.strictMonoOn_tan.le_iff_le
        ⟨by linarith [Real.pi_pos], hr_lt rfl⟩ ⟨by linarith [Real.pi_pos], hrp_lt⟩,
      ← mul_le_mul_iff_right₀ hcos_φ, ← htanr, Real.tan_eq_sin_div_cos,
      Real.tan_eq_sin_div_cos, ← mul_div_assoc, div_le_div_iff₀ hcr hcb]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · obtain ⟨_, _, htanhr, _, _⟩ := hypPolarRadius_props hm ha0 hφ'
    have hcr := Real.cosh_pos r; have hcb := Real.cosh_pos (hypApothem m a)
    rw [cosX_hyperbolic, sinX_hyperbolic, cosX_hyperbolic, sinX_hyperbolic,
      regularPolygonApothem_hyperbolic,
      ← (le_iff_le_iff_lt_iff_lt.mpr Real.tanh_lt_tanh_iff),
      ← mul_le_mul_iff_right₀ hcos_φ, ← htanhr, Real.tanh_eq_sinh_div_cosh,
      Real.tanh_eq_sinh_div_cosh, ← mul_div_assoc, div_le_div_iff₀ hcr hcb]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- The base right-triangular sector lies inside `regularPolygonDisk G hG m a`. -/
theorem baseSector_mem_regularPolygonDisk {G : GeometryKind} (hG : G ≠ .euclidean) {m : ℕ}
    (hm : 3 ≤ m) {a : ℝ} (ha0 : 0 < a)
    (hGa : G = .spherical ∧ a < 2 * Real.pi / m ∨ G = .hyperbolic) :
    baseSector G hG m a ⊆ regularPolygonDisk G hG m a := by
  rintro _ ⟨u, hu, rfl⟩; obtain ⟨hu1, hu0⟩ := (mem_baseSectorDomain_iff G m a u).mp hu
  rw [mem_regularPolygonDisk_nonEuclidean_iff hG]; intro k
  rw [polarParam_def, ambientBilin_polarPoint_edgeNormal hG]
  have hr_lt : G = .spherical → u 0 < Real.pi / 2 := fun hGs ↦
    lt_of_le_of_lt hu0.2 ((polarRadius_bounds_Icc hm ha0 hGa hu1).2.2 hGs)
  have hbase := (halfSpace_polar_iff hm ha0 hGa hu1 hu0.1 hr_lt).mp hu0.2
  have hprod_nn : 0 ≤ sinX G (u 0) * cosX G (regularPolygonApothem G m a) := by
    rcases hGa with ⟨rfl, ha⟩ | rfl
    · obtain ⟨_, hb_lt, _, _, _⟩ := sphApothem_props hm ha0 ha
      rw [sinX_spherical, cosX_spherical, regularPolygonApothem_spherical]
      exact mul_nonneg (Real.sin_nonneg_of_mem_Icc ⟨hu0.1, by linarith [hr_lt rfl, Real.pi_pos]⟩)
        (Real.cos_pos_of_mem_Ioo ⟨by linarith, hb_lt⟩).le
    · rw [sinX_hyperbolic, cosX_hyperbolic]
      exact mul_nonneg (Real.sinh_nonneg_iff.mpr hu0.1) (Real.cosh_pos _).le
  linarith [mul_le_mul_of_nonneg_left (cos_sub_two_pi_mul_div_le hm hu1 k) hprod_nn]

/-- Every dihedral sector image lies inside `regularPolygonDisk G hG m a`. -/
theorem sectorImage_subset_regularPolygonDisk {G : GeometryKind} (hG : G ≠ .euclidean)
    {m : ℕ} (hm : 3 ≤ m) {a : ℝ} (ha0 : 0 < a)
    (hGa : G = .spherical ∧ a < 2 * Real.pi / m ∨ G = .hyperbolic) (k : Fin m) (s : Bool) :
    sectorImage G hG m a k s ⊆ regularPolygonDisk G hG m a := by
  have hm_pos : 0 < m := by omega
  rw [sectorImage_eq_rotate_base_or_reflect]
  have hsub : (if s then polyReflect G '' baseSector G hG m a else baseSector G hG m a) ⊆
      regularPolygonDisk G hG m a := by
    split_ifs
    · rw [← image_polyReflect_regularPolygonDisk hG hm_pos a]
      exact image_mono (baseSector_mem_regularPolygonDisk hG hm ha0 hGa)
    · exact baseSector_mem_regularPolygonDisk hG hm ha0 hGa
  exact (image_mono hsub).trans (image_polyRotate_nat_regularPolygonDisk hG hm_pos a k.1).le

/-- Exact $2m$-sector partition of `regularPolygonDisk G hG m a`:
$P_m(a) = \bigcup_{(k, s)} \mathrm{sectorImage}\, G\, hG\, m\, a\, k\, s$. -/
theorem regularPolygonDisk_eq_iUnion_sectorImage {G : GeometryKind} (hG : G ≠ .euclidean)
    {m : ℕ} (hm : 3 ≤ m) {a : ℝ} (ha0 : 0 < a)
    (hGa : G = .spherical ∧ a < 2 * Real.pi / m ∨ G = .hyperbolic) :
    regularPolygonDisk G hG m a = ⋃ p : Fin m × Bool, sectorImage G hG m a p.1 p.2 := by
  refine Subset.antisymm (fun x hx ↦ ?_)
    (iUnion_subset fun p ↦ sectorImage_subset_regularPolygonDisk hG hm ha0 hGa p.1 p.2)
  have hm_pos : 0 < m := by omega
  have hx2_pos : 0 < x.val 2 := by
    rcases hGa with ⟨rfl, ha⟩ | rfl
    · exact last_val_pos_of_mem_regularPolygonDisk_spherical hm ha0 ha hx
    · exact x.last_val_pos_hyperbolic
  have hx_self : x.val 0 ^ 2 + x.val 1 ^ 2 + deltaSign G * x.val 2 ^ 2 = deltaSign G := by
    have hp := x.ambientBilin_val_self_of_ne_euclidean hG
    rw [ambientBilin_two_apply] at hp; linear_combination hp
  let r_val : ℝ := match G with | .spherical => Real.arccos (x.val 2) | _ => Real.arcosh (x.val 2)
  have hr_nonneg : 0 ≤ r_val := by
    cases G <;> [exact False.elim (hG rfl); exact Real.arccos_nonneg _;
      exact Real.arcosh_nonneg (by rw [deltaSign_hyperbolic] at hx_self; nlinarith)]
  have hr_lt_pi2 : G = .spherical → r_val < Real.pi / 2 := fun hGs ↦ by
    subst hGs; exact Real.arccos_lt_pi_div_two.mpr hx2_pos
  have hcos_r : cosX G r_val = x.val 2 := by
    cases G <;> [exact False.elim (hG rfl);
      (rw [cosX_spherical]; rw [deltaSign_spherical] at hx_self
       exact Real.cos_arccos (by linarith) (by nlinarith));
      (rw [cosX_hyperbolic]; rw [deltaSign_hyperbolic] at hx_self
       exact Real.cosh_arcosh (by nlinarith))]
  have hsin_r : sinX G r_val = Real.sqrt (x.val 0 ^ 2 + x.val 1 ^ 2) := by
    have hsq : sinX G r_val ^ 2 = x.val 0 ^ 2 + x.val 1 ^ 2 := by
      have hid := cosX_sq_add_deltaSign_mul_sinX_sq hG r_val; rw [hcos_r] at hid
      cases G <;> [exact False.elim (hG rfl);
        (rw [deltaSign_spherical] at hx_self hid; linarith);
        (rw [deltaSign_hyperbolic] at hx_self hid; linarith)]
    have hsin_nn : 0 ≤ sinX G r_val := by
      cases G
      · exact False.elim (hG rfl)
      · rw [sinX_spherical]
        exact Real.sin_nonneg_of_mem_Icc ⟨hr_nonneg, by linarith [hr_lt_pi2 rfl, Real.pi_pos]⟩
      · rw [sinX_hyperbolic]; exact Real.sinh_nonneg_iff.mpr hr_nonneg
    exact ((Real.sqrt_eq_iff_eq_sq (by positivity) hsin_nn).mpr hsq.symm).symm
  obtain ⟨k, δφ, hδφ_Icc, hx0_eq, hx1_eq⟩ := exists_sector_angle_coords hm_pos (x.val 0) (x.val 1)
  set s : Bool := decide (δφ < 0); set φ₀ : ℝ := |δφ|
  have hφ₀_Icc : φ₀ ∈ Icc 0 (Real.pi / m) := ⟨abs_nonneg _, abs_le.mpr hδφ_Icc⟩
  have hx_pt : x = polarPoint G hG r_val (2 * Real.pi * (k : ℝ) / m + δφ) := by
    obtain ⟨hp0, hp1, hp2⟩ := polarPoint_coords hG r_val (2 * Real.pi * (k : ℝ) / m + δφ)
    apply ModelSpace.ext; ext i; fin_cases i
    · dsimp; rw [hp0, hsin_r]; exact hx0_eq
    · dsimp; rw [hp1, hsin_r]; exact hx1_eq
    · dsimp; rw [hp2, hcos_r]
  have hk_bilin := (mem_regularPolygonDisk_nonEuclidean_iff hG m a x).mp hx k
  rw [hx_pt, ambientBilin_polarPoint_edgeNormal hG,
    show 2 * Real.pi * (k : ℝ) / m + δφ - 2 * Real.pi * (k : ℝ) / m = δφ by ring,
    ← Real.cos_abs δφ] at hk_bilin
  have hr_le : r_val ≤ regularPolygonPolarRadius G m a φ₀ :=
    (halfSpace_polar_iff hm ha0 hGa hφ₀_Icc hr_nonneg hr_lt_pi2).mpr hk_bilin
  have hs_eq : (if s then -φ₀ else φ₀) = δφ := by
    dsimp only [s, φ₀]; split_ifs with hneg
    · rw [abs_of_neg (decide_eq_true_iff.mp hneg), neg_neg]
    · exact abs_of_nonneg (not_lt.mp (decide_eq_true_iff.not.mp hneg))
  refine mem_iUnion.mpr ⟨(k, s), ⟨polarParam G hG ![r_val, φ₀],
    ⟨![r_val, φ₀], (mem_baseSectorDomain_iff _ _ _ _).mpr ⟨hφ₀_Icc, ⟨hr_nonneg, hr_le⟩⟩, rfl⟩, ?_⟩⟩
  simp only [polarParam_def, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [sectorIso_polarPoint hG, hs_eq, add_comm, ← hx_pt]

/-! ### 2. Boundary Nullity, Regularity, Disjointness, and Integrability -/

private lemma injective_fderiv_of_paramVolumeElem_ne_zero {G : GeometryKind} {n k : ℕ}
    {r : (Fin k → ℝ) → ModelSpace G n} {u : Fin k → ℝ}
    (hd : DifferentiableAt ℝ (fun v ↦ (r v).val) u)
    (hpv : paramVolumeElem G (jacobianMatrix (fun v ↦ (r v).val) u) ≠ 0) :
    Injective (fderiv ℝ (fun v ↦ (r v).val) u) := by
  set f := fun v : Fin k → ℝ ↦ (r v).val; have htan := jacobianCol_mem_tangentSpaceAt hd
  have hdet_pos : 0 < (paramGramMatrix G (jacobianMatrix f u)).det :=
    lt_of_le_of_ne (det_paramGramMatrix_nonneg htan) fun h0 ↦
      hpv (by rw [paramVolumeElem_eq_sqrt_det htan, ← h0, Real.sqrt_zero])
  have hli : LinearIndependent ℝ (jacobianCol (jacobianMatrix f u)) := by
    simpa only [← jacobianCol_def] using
      (det_paramGramMatrix_pos_iff_linearIndependent htan).mp hdet_pos
  intro w₁ w₂ hw
  have hsum : ∑ j : Fin k, (w₁ - w₂) j • jacobianCol (jacobianMatrix f u) j = 0 := by
    have h0 : fderiv ℝ f u (w₁ - w₂) = 0 := by rw [map_sub, sub_eq_zero.mpr hw]
    rw [show w₁ - w₂ = ∑ j : Fin k, (w₁ - w₂) j • Pi.single j 1 by
      ext j; simp [Finset.sum_apply, Pi.single_apply], map_sum] at h0
    simpa [map_smul, ← jacobianCol_jacobianMatrix_eq_fderiv_single] using h0
  ext j; exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli (w₁ - w₂) hsum j)

private lemma volume_pi_hyperplane_eq_zero (i : Fin 2) (c : ℝ) :
    volume {u : Fin 2 → ℝ | u i = c} = 0 := by
  have heq : {u : Fin 2 → ℝ | u i = c} = Set.univ.pi (fun j ↦ if j = i then {c} else Set.univ) := by
    ext u; simp only [mem_ofPred_eq, mem_univ_pi]
    exact ⟨fun h j ↦ by split_ifs with hj <;> [exact hj ▸ h; trivial], fun h ↦ by simpa using h i⟩
  rw [heq, volume_pi, Measure.pi_pi]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

private lemma paramVolumeElem_polarParam_eq {G : GeometryKind} (hG : G ≠ .euclidean) {m : ℕ}
    (hm : 3 ≤ m) {a : ℝ} (ha0 : 0 < a)
    (hGa : G = .spherical ∧ a < 2 * Real.pi / m ∨ G = .hyperbolic)
    {u : Fin 2 → ℝ} (hu : u ∈ baseSectorDomain G m a) :
    paramVolumeElem G (jacobianMatrix (fun v ↦ (polarParam G hG v).val) u) = sinX G (u 0) := by
  rw [polarParam_eq_stdParamModel, show (fun v ↦ (stdParamModel G 2 v).val) = stdParam G 2 from
    funext (val_stdParamModel G 2)]
  obtain ⟨hu1, hu0⟩ := (mem_baseSectorDomain_iff G m a u).mp hu
  rcases hGa with ⟨rfl, ha⟩ | rfl
  · have hlt := (polarRadius_bounds_Icc hm ha0 (Or.inl ⟨rfl, ha⟩) hu1).2.2 rfl
    rw [paramVolumeElem_stdParam_spherical_of_mem_Icc ⟨hu0.1, by linarith [hu0.2, hlt, Real.pi_pos]⟩
        (fun j hj ↦ absurd (by omega : 1 - 1 - j.1 = 0) hj), sinX_spherical]; simp
  · rw [paramVolumeElem_stdParam_hyperbolic_of_nonneg_mem_Icc hu0.1
        (fun j hj ↦ absurd (by omega : 1 - 1 - j.1 = 0) hj), sinX_hyperbolic]; simp

private lemma polarPoint_eq_coords_of_bounds {G : GeometryKind} (hG : G ≠ .euclidean)
    {r₁ φ₁ r₂ φ₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 ≤ r₂)
    (hlt₁ : G = .spherical → r₁ < Real.pi / 2) (hlt₂ : G = .spherical → r₂ < Real.pi / 2)
    (heq : polarPoint G hG r₁ φ₁ = polarPoint G hG r₂ φ₂) :
    r₁ = r₂ ∧ Real.sin φ₁ = Real.sin φ₂ ∧ Real.cos φ₁ = Real.cos φ₂ := by
  obtain ⟨h1_0, h1_1, h1_2⟩ := polarPoint_coords hG r₁ φ₁
  obtain ⟨h2_0, h2_1, h2_2⟩ := polarPoint_coords hG r₂ φ₂
  have hv0 := congrArg (fun p : ModelSpace G 2 ↦ p.val 0) heq
  have hv1 := congrArg (fun p : ModelSpace G 2 ↦ p.val 1) heq
  have hv2 := congrArg (fun p : ModelSpace G 2 ↦ p.val 2) heq; rw [h1_2, h2_2] at hv2
  have h0_eq : r₁ = r₂ := by
    cases G <;> [exact False.elim (hG rfl);
      exact Real.injOn_cos ⟨hr₁.le, by linarith [hlt₁ rfl, Real.pi_pos]⟩
        ⟨hr₂, by linarith [hlt₂ rfl, Real.pi_pos]⟩ (by simpa [cosX_spherical] using hv2);
      (rw [cosX_hyperbolic, cosX_hyperbolic] at hv2
       rw [← Real.arcosh_cosh hr₁.le, hv2, Real.arcosh_cosh hr₂])]
  have hsin_pos : 0 < sinX G r₁ := by
    cases G
    · exact False.elim (hG rfl)
    · rw [sinX_spherical]; exact Real.sin_pos_of_pos_of_lt_pi hr₁ (by linarith [hlt₁ rfl])
    · rw [sinX_hyperbolic]; exact Real.sinh_pos_iff.mpr hr₁
  rw [h1_0, h2_0, ← h0_eq] at hv0; rw [h1_1, h2_1, ← h0_eq] at hv1
  exact ⟨h0_eq, mul_left_cancel₀ hsin_pos.ne' hv0, mul_left_cancel₀ hsin_pos.ne' hv1⟩

/-- Compactness of `baseSectorDomain G m a`. -/
theorem isCompact_baseSectorDomain {G : GeometryKind} (hG : G ≠ .euclidean) {m : ℕ}
    (hm : 3 ≤ m) {a : ℝ} (ha0 : 0 < a)
    (hGa : G = .spherical ∧ a < 2 * Real.pi / m ∨ G = .hyperbolic) :
    IsCompact (baseSectorDomain G m a) := by
  set c := regularPolygonCircumradius G m a; set b := regularPolygonApothem G m a
  have hc_box : IsCompact (Set.univ.pi ![Icc 0 c, Icc 0 (Real.pi / m)]) :=
    isCompact_univ_pi fun i ↦ by fin_cases i <;> exact isCompact_Icc
  have hcl : IsClosed {u : Fin 2 → ℝ |
      0 ≤ cosX G (u 0) * sinX G b - sinX G (u 0) * cosX G b * Real.cos (u 1)} :=
    isClosed_le continuous_const
      ((((continuous_cosX G).comp (continuous_apply 0)).mul continuous_const).sub
        ((((continuous_sinX G).comp (continuous_apply 0)).mul continuous_const).mul
          (Real.continuous_cos.comp (continuous_apply 1))))
  have heq : baseSectorDomain G m a = (Set.univ.pi ![Icc 0 c, Icc 0 (Real.pi / m)]) ∩
      {u | 0 ≤ cosX G (u 0) * sinX G b - sinX G (u 0) * cosX G b * Real.cos (u 1)} := by
    ext u; simp only [mem_baseSectorDomain_iff, mem_inter_iff, mem_univ_pi, Fin.forall_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, mem_ofPred_eq]
    have hlt_pi2 : G = .spherical → u 0 ∈ Icc 0 c → u 0 < Real.pi / 2 := fun hGs hu0c ↦ by
      subst hGs; have hlt := (sphCircumradius_props hm ha0 (hGa.resolve_right (by decide)).2).2.1
      rw [← regularPolygonCircumradius_spherical] at hlt; exact lt_of_le_of_lt hu0c.2 hlt
    refine ⟨fun ⟨hu1, hu0⟩ ↦ ?_, fun ⟨⟨hu0c, hu1⟩, hbil⟩ ↦
      ⟨hu1, hu0c.1, (halfSpace_polar_iff hm ha0 hGa hu1 hu0c.1 (fun h ↦ hlt_pi2 h hu0c)).mpr hbil⟩⟩
    have hu0c : u 0 ∈ Icc 0 c := ⟨hu0.1, hu0.2.trans (polarRadius_bounds_Icc hm ha0 hGa hu1).2.1⟩
    exact ⟨⟨hu0c, hu1⟩,
      (halfSpace_polar_iff hm ha0 hGa hu1 hu0.1 (fun h ↦ hlt_pi2 h hu0c)).mp hu0.2⟩
  rw [heq]; exact hc_box.inter_right hcl

/-- Boundary nullity, a.e. injectivity, and differential regularity of `polarParam G hG` on
`baseSectorDomain G m a`. -/
theorem baseSectorDomain_boundary_null {G : GeometryKind} (hG : G ≠ .euclidean) {m : ℕ}
    (hm : 3 ≤ m) {a : ℝ} (ha0 : 0 < a)
    (hGa : G = .spherical ∧ a < 2 * Real.pi / m ∨ G = .hyperbolic) :
    let D := baseSectorDomain G m a
    let Z : Set (Fin 2 → ℝ) := {u | u 0 ≤ 0 ∨ u 1 = 0 ∨ u 1 = Real.pi / m}
    MeasurableSet D ∧ MeasurableSet Z ∧
      volume (D ∩ Z) = 0 ∧ μHE[2] (polarParam G hG '' (D ∩ Z)) = 0 ∧
      InjOn (polarParam G hG) (D \ Z) ∧
      (∀ u ∈ D \ Z, DifferentiableAt ℝ (fun v ↦ (polarParam G hG v).val) u) ∧
      (∀ u ∈ D \ Z, Injective (fderiv ℝ (fun v ↦ (polarParam G hG v).val) u)) := by
  dsimp only; set D := baseSectorDomain G m a
  set Z : Set (Fin 2 → ℝ) := {u | u 0 ≤ 0 ∨ u 1 = 0 ∨ u 1 = Real.pi / m}
  have hθ := pi_div_mem_Ioo hm
  have hD_meas : MeasurableSet D := (isCompact_baseSectorDomain hG hm ha0 hGa).measurableSet
  have hZ_meas : MeasurableSet Z :=
    (measurableSet_le (measurable_pi_apply 0) measurable_const).union
      ((measurableSet_eq_fun (measurable_pi_apply 1) measurable_const).union
        (measurableSet_eq_fun (measurable_pi_apply 1) measurable_const))
  have hZ_vol : volume (D ∩ Z) = 0 := by
    refine measure_mono_null (fun u ⟨huD, huZ⟩ ↦ ?_)
      (measure_union_null (volume_pi_hyperplane_eq_zero 0 0)
        (measure_union_null (volume_pi_hyperplane_eq_zero 1 0)
          (volume_pi_hyperplane_eq_zero 1 (Real.pi / m))))
    rcases huZ with h | h | h
    · exact Or.inl (le_antisymm h ((mem_baseSectorDomain_iff _ _ _ _).mp huD).2.1)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hcd : ContDiff ℝ ⊤ (fun v ↦ (polarParam G hG v).val) := by
    rw [polarParam_eq_stdParamModel, show (fun v ↦ (stdParamModel G 2 v).val) = stdParam G 2 from
      funext (val_stdParamModel G 2)]
    exact contDiff_stdParam G 2
  have hZ_img : μHE[2] (polarParam G hG '' (D ∩ Z)) = 0 :=
    euclideanHausdorffMeasure_image_modelSpace_eq_zero_of_contDiff (hcd.of_le le_top) hZ_vol
  have hinj : InjOn (polarParam G hG) (D \ Z) := fun u₁ ⟨hu₁D, hu₁Z⟩ u₂ ⟨hu₂D, hu₂Z⟩ heq ↦ by
    obtain ⟨hu₁1, hu₁0⟩ := (mem_baseSectorDomain_iff G m a u₁).mp hu₁D
    obtain ⟨hu₂1, hu₂0⟩ := (mem_baseSectorDomain_iff G m a u₂).mp hu₂D
    obtain ⟨_, _, hcos_eq⟩ := polarPoint_eq_coords_of_bounds hG
      (lt_of_not_ge fun h ↦ hu₁Z (Or.inl h)) hu₂0.1
      (fun hGs ↦ lt_of_le_of_lt hu₁0.2 ((polarRadius_bounds_Icc hm ha0 hGa hu₁1).2.2 hGs))
      (fun hGs ↦ lt_of_le_of_lt hu₂0.2 ((polarRadius_bounds_Icc hm ha0 hGa hu₂1).2.2 hGs)) heq
    have h1_eq : u₁ 1 = u₂ 1 := Real.injOn_cos
      ⟨hu₁1.1, hu₁1.2.trans (by linarith [hθ.2, Real.pi_pos])⟩
      ⟨hu₂1.1, hu₂1.2.trans (by linarith [hθ.2, Real.pi_pos])⟩ hcos_eq
    ext j; fin_cases j <;> assumption
  have hd : ∀ u ∈ D \ Z, DifferentiableAt ℝ (fun v ↦ (polarParam G hG v).val) u :=
    fun u _ ↦ hcd.differentiable (by simp) u
  have hinj_d : ∀ u ∈ D \ Z, Injective (fderiv ℝ (fun v ↦ (polarParam G hG v).val) u) := by
    intro u ⟨huD, huZ⟩; have hu0_pos : 0 < u 0 := lt_of_not_ge fun h ↦ huZ (Or.inl h)
    obtain ⟨hu1, hu0⟩ := (mem_baseSectorDomain_iff G m a u).mp huD
    have hsin_pos : 0 < sinX G (u 0) := by
      cases G
      · exact False.elim (hG rfl)
      · rw [sinX_spherical]; exact Real.sin_pos_of_pos_of_lt_pi hu0_pos
          (by linarith [lt_of_le_of_lt hu0.2 ((polarRadius_bounds_Icc hm ha0 hGa hu1).2.2 rfl)])
      · rw [sinX_hyperbolic]; exact Real.sinh_pos_iff.mpr hu0_pos
    refine injective_fderiv_of_paramVolumeElem_ne_zero (hd u ⟨huD, huZ⟩) ?_
    rw [paramVolumeElem_polarParam_eq hG hm ha0 hGa huD]; exact hsin_pos.ne'
  exact ⟨hD_meas, hZ_meas, hZ_vol, hZ_img, hinj, hd, hinj_d⟩

theorem isCompact_baseSector {G : GeometryKind} (hG : G ≠ .euclidean) {m : ℕ} (hm : 3 ≤ m)
    {a : ℝ} (ha0 : 0 < a) (hGa : G = .spherical ∧ a < 2 * Real.pi / m ∨ G = .hyperbolic) :
    IsCompact (baseSector G hG m a) := by
  have hval : ModelSpace.val ∘ polarParam G hG = stdParam G 2 := by
    funext u; rw [Function.comp_apply, polarParam_eq_stdParamModel, val_stdParamModel]
  exact (isCompact_baseSectorDomain hG hm ha0 hGa).image
    (ModelSpace.isInducing_val.continuous_iff.mpr (hval ▸ (contDiff_stdParam G 2).continuous))

theorem measurableSet_baseSector {G : GeometryKind} (hG : G ≠ .euclidean) {m : ℕ} (hm : 3 ≤ m)
    {a : ℝ} (ha0 : 0 < a) (hGa : G = .spherical ∧ a < 2 * Real.pi / m ∨ G = .hyperbolic) :
    MeasurableSet (baseSector G hG m a) :=
  (isCompact_baseSector hG hm ha0 hGa).isClosed.measurableSet

theorem isBounded_baseSector {G : GeometryKind} (hG : G ≠ .euclidean) {m : ℕ} (hm : 3 ≤ m)
    {a : ℝ} (ha0 : 0 < a) (hGa : G = .spherical ∧ a < 2 * Real.pi / m ∨ G = .hyperbolic) :
    IsBounded (baseSector G hG m a) := (isCompact_baseSector hG hm ha0 hGa).isBounded

theorem isCompact_sectorImage {G : GeometryKind} (hG : G ≠ .euclidean) {m : ℕ} (hm : 3 ≤ m)
    {a : ℝ} (ha0 : 0 < a) (hGa : G = .spherical ∧ a < 2 * Real.pi / m ∨ G = .hyperbolic)
    (k : Fin m) (s : Bool) : IsCompact (sectorImage G hG m a k s) :=
  (isCompact_baseSector hG hm ha0 hGa).image (sectorIso G m k s).continuous

theorem measurableSet_sectorImage {G : GeometryKind} (hG : G ≠ .euclidean) {m : ℕ} (hm : 3 ≤ m)
    {a : ℝ} (ha0 : 0 < a) (hGa : G = .spherical ∧ a < 2 * Real.pi / m ∨ G = .hyperbolic)
    (k : Fin m) (s : Bool) : MeasurableSet (sectorImage G hG m a k s) :=
  (isCompact_sectorImage hG hm ha0 hGa k s).isClosed.measurableSet

theorem isBounded_sectorImage {G : GeometryKind} (hG : G ≠ .euclidean) {m : ℕ} (hm : 3 ≤ m)
    {a : ℝ} (ha0 : 0 < a) (hGa : G = .spherical ∧ a < 2 * Real.pi / m ∨ G = .hyperbolic)
    (k : Fin m) (s : Bool) : IsBounded (sectorImage G hG m a k s) :=
  (isCompact_sectorImage hG hm ha0 hGa k s).isBounded

/-- Distinct dihedral sectors `(k₁, s₁) ≠ (k₂, s₂)` have `μHE[2]`-null intersection. -/
theorem aedisjoint_sectorImage {G : GeometryKind} (hG : G ≠ .euclidean) {m : ℕ} (hm : 3 ≤ m)
    {a : ℝ} (ha0 : 0 < a) (hGa : G = .spherical ∧ a < 2 * Real.pi / m ∨ G = .hyperbolic)
    {p₁ p₂ : Fin m × Bool} (hne : p₁ ≠ p₂) :
    AEDisjoint μHE[2] (sectorImage G hG m a p₁.1 p₁.2) (sectorImage G hG m a p₂.1 p₂.2) := by
  set D := baseSectorDomain G m a
  set Z : Set (Fin 2 → ℝ) := {u | u 0 ≤ 0 ∨ u 1 = 0 ∨ u 1 = Real.pi / m}
  have hnull := (baseSectorDomain_boundary_null hG hm ha0 hGa).2.2.2.1
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hIoo : ∀ {u}, u ∈ D \ Z → u 1 ∈ Ioo 0 (Real.pi / m) := fun ⟨huD, huZ⟩ ↦
    have hu1 := ((mem_baseSectorDomain_iff G m a _).mp huD).1
    ⟨lt_of_le_of_ne hu1.1 (Ne.symm fun h ↦ huZ (Or.inr (Or.inl h))),
      lt_of_le_of_ne hu1.2 fun h ↦ huZ (Or.inr (Or.inr h))⟩
  have hopen_disj : ∀ {u₁ u₂ : Fin 2 → ℝ}, u₁ ∈ D \ Z → u₂ ∈ D \ Z →
      sectorIso G m p₁.1 p₁.2 (polarParam G hG u₁) ≠
        sectorIso G m p₂.1 p₂.2 (polarParam G hG u₂) := by
    intro u₁ u₂ hu₁ hu₂ heq
    obtain ⟨hu₁1, hu₁0⟩ := (mem_baseSectorDomain_iff G m a u₁).mp hu₁.1
    obtain ⟨hu₂1, hu₂0⟩ := (mem_baseSectorDomain_iff G m a u₂).mp hu₂.1
    have hu₁Ioo := hIoo hu₁; have hu₂Ioo := hIoo hu₂
    rw [polarParam_def, polarParam_def, sectorIso_polarPoint hG, sectorIso_polarPoint hG] at heq
    set δ₁ : ℝ := if p₁.2 then -(u₁ 1) else u₁ 1; set δ₂ : ℝ := if p₂.2 then -(u₂ 1) else u₂ 1
    set φ₁ : ℝ := δ₁ + 2 * Real.pi * (p₁.1 : ℝ) / m
    set φ₂ : ℝ := δ₂ + 2 * Real.pi * (p₂.1 : ℝ) / m
    obtain ⟨_, hsin_eq, hcos_eq⟩ := polarPoint_eq_coords_of_bounds hG
      (lt_of_not_ge fun h ↦ hu₁.2 (Or.inl h)) hu₂0.1
      (fun hGs ↦ lt_of_le_of_lt hu₁0.2 ((polarRadius_bounds_Icc hm ha0 hGa hu₁1).2.2 hGs))
      (fun hGs ↦ lt_of_le_of_lt hu₂0.2 ((polarRadius_bounds_Icc hm ha0 hGa hu₂1).2.2 hGs)) heq
    have hcos_sub : Real.cos (φ₁ - φ₂) = 1 := by
      rw [Real.cos_sub, ← hcos_eq, ← hsin_eq]; linarith [Real.cos_sq_add_sin_sq φ₁]
    obtain ⟨q, hq⟩ := (Real.cos_eq_one_iff (φ₁ - φ₂)).mp hcos_sub
    have hδ_lt : |δ₁ - δ₂| < 2 * Real.pi / m := by
      have hδ₁ : |δ₁| < Real.pi / m := by
        dsimp [δ₁]; split_ifs <;> rw [abs_lt] <;> constructor <;> linarith [hu₁Ioo.1, hu₁Ioo.2]
      have hδ₂ : |δ₂| < Real.pi / m := by
        dsimp [δ₂]; split_ifs <;> rw [abs_lt] <;> constructor <;> linarith [hu₂Ioo.1, hu₂Ioo.2]
      exact (abs_sub δ₁ δ₂).trans_lt ((add_lt_add hδ₁ hδ₂).trans_eq (by ring))
    have h2pim_pos : 0 < 2 * Real.pi / m := div_pos (by positivity) hm_pos
    set z : ℤ := q * (m : ℤ) + (p₂.1 : ℤ) - (p₁.1 : ℤ)
    have hdiff_eq : δ₁ - δ₂ = (2 * Real.pi / m) * (z : ℝ) := by
      dsimp only [φ₁, φ₂, z] at hq ⊢; push_cast
      have : δ₁ - δ₂ = (q : ℝ) * (2 * Real.pi) + 2 * Real.pi * (p₂.1 : ℝ) / m -
          2 * Real.pi * (p₁.1 : ℝ) / m := by linarith
      rw [this]; field_simp [hm_pos.ne']
    have hz_lt : |(z : ℝ)| < 1 := by
      rw [hdiff_eq, abs_mul, abs_of_pos h2pim_pos] at hδ_lt
      exact lt_of_mul_lt_mul_left (hδ_lt.trans_eq (mul_one _).symm) h2pim_pos.le
    have hz0 : z = 0 := by
      have : -(1 : ℤ) < z ∧ z < 1 := by exact_mod_cast abs_lt.mp hz_lt
      omega
    have hq0 : q = 0 := by
      dsimp only [z] at hz0
      have hp1_lt : (p₁.1 : ℤ) < m := by exact_mod_cast p₁.1.isLt
      have hp2_lt : (p₂.1 : ℤ) < m := by exact_mod_cast p₂.1.isLt
      nlinarith
    have hk_eq : p₁.1 = p₂.1 := Fin.ext (by
      dsimp only [z] at hz0; rw [hq0, zero_mul, zero_add] at hz0; omega)
    have hδ_eq : δ₁ = δ₂ := sub_eq_zero.mp (by rw [hdiff_eq, hz0, Int.cast_zero, mul_zero])
    have hs_eq : p₁.2 = p₂.2 := by
      dsimp only [δ₁, δ₂] at hδ_eq
      rcases h1 : p₁.2 with _ | _ <;> rcases h2 : p₂.2 with _ | _
      · rfl
      · simp [h1, h2] at hδ_eq; linarith [hu₁Ioo.1, hu₂Ioo.1]
      · simp [h1, h2] at hδ_eq; linarith [hu₁Ioo.1, hu₂Ioo.1]
      · rfl
    exact hne (Prod.ext hk_eq hs_eq)
  have hsub : sectorImage G hG m a p₁.1 p₁.2 ∩ sectorImage G hG m a p₂.1 p₂.2 ⊆
      (sectorIso G m p₁.1 p₁.2 '' (polarParam G hG '' (D ∩ Z))) ∪
        (sectorIso G m p₂.1 p₂.2 '' (polarParam G hG '' (D ∩ Z))) := by
    rintro x ⟨⟨y₁, ⟨u₁, hu₁D, rfl⟩, rfl⟩, ⟨y₂, ⟨u₂, hu₂D, hy₂⟩, heq⟩⟩
    by_cases hu₁Z : u₁ ∈ Z
    · exact Or.inl ⟨polarParam G hG u₁, ⟨u₁, ⟨hu₁D, hu₁Z⟩, rfl⟩, rfl⟩
    · by_cases hu₂Z : u₂ ∈ Z
      · exact Or.inr ⟨y₂, ⟨u₂, ⟨hu₂D, hu₂Z⟩, hy₂⟩, heq⟩
      · exact False.elim (hopen_disj ⟨hu₁D, hu₁Z⟩ ⟨hu₂D, hu₂Z⟩ (hy₂ ▸ heq.symm))
  refine measure_mono_null hsub (measure_union_null ?_ ?_) <;>
    rwa [Isometry.euclideanHausdorffMeasure_image (by apply IsometryEquiv.isometry)]

/-! ### 3. Fubini Reduction and Exact Single-Sector Integrals -/

private lemma integral_baseSector_radial {G : GeometryKind} (hG : G ≠ .euclidean) {m : ℕ}
    (hm : 3 ≤ m) {a : ℝ} (ha0 : 0 < a)
    (hGa : G = .spherical ∧ a < 2 * Real.pi / m ∨ G = .hyperbolic)
    {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ x in baseSector G hG m a, f (x.val 2) ∂μHE[2]) =
      ∫ φ in (0 : ℝ)..(Real.pi / m),
        ∫ r in (0 : ℝ)..(regularPolygonPolarRadius G m a φ), sinX G r * f (cosX G r) := by
  have hb := baseSectorDomain_boundary_null hG hm ha0 hGa
  rw [baseSector_def, setIntegral_image_modelSpace_eq_of_null G hb.1 hb.2.1
    hb.2.2.2.2.2.1 hb.2.2.2.2.2.2 hb.2.2.2.2.1 hb.2.2.1 hb.2.2.2.1]
  have hcongr : (∫ u in baseSectorDomain G m a,
      paramVolumeElem G (jacobianMatrix (fun v ↦ (polarParam G hG v).val) u) •
        f ((polarParam G hG u).val 2)) =
      ∫ u in baseSectorDomain G m a, sinX G (u 0) * f (cosX G (u 0)) :=
    setIntegral_congr_fun hb.1 fun u hu ↦ by
      rw [smul_eq_mul, paramVolumeElem_polarParam_eq hG hm ha0 hGa hu, polarParam_def,
        (polarPoint_coords hG (u 0) (u 1)).2.2]
  rw [hcongr]
  set D := baseSectorDomain G m a; let F : ℝ → ℝ := fun r ↦ sinX G r * f (cosX G r)
  have hF_int_D : IntegrableOn (fun u : Fin 2 → ℝ ↦ F (u 0)) D volume :=
    (((continuous_sinX G).mul (hf.comp (continuous_cosX G))).comp
      (continuous_apply 0)).continuousOn.integrableOn_compact
      (isCompact_baseSectorDomain hG hm ha0 hGa)
  let e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)
  have hmp := MeasurePreserving.symm e (volume_preserving_piFinTwo (fun _ : Fin 2 ↦ ℝ))
  let F_ind : ℝ × ℝ → ℝ := (D.indicator fun u ↦ F (u 0)) ∘ e.symm
  have hF_int : Integrable F_ind (volume.prod volume) :=
    (hmp.integrable_comp_emb e.symm.measurableEmbedding).mpr
      ((integrable_indicator_iff hb.1).mpr hF_int_D)
  have hinner : ∀ φ : ℝ, (∫ r : ℝ, F_ind (r, φ)) =
      (Icc 0 (Real.pi / m)).indicator
        (fun ψ ↦ ∫ r in (0 : ℝ)..(regularPolygonPolarRadius G m a ψ), F r) φ := fun φ ↦ by
    have he_apply : ∀ r : ℝ, e.symm (r, φ) = ![r, φ] := fun r ↦ by ext i; fin_cases i <;> rfl
    by_cases hφ : φ ∈ Icc 0 (Real.pi / m)
    · rw [Set.indicator_of_mem hφ,
        show (fun r : ℝ ↦ F_ind (r, φ)) = (Icc 0 (regularPolygonPolarRadius G m a φ)).indicator F
          from funext fun r ↦ by
            have hmem : ![r, φ] ∈ D ↔ r ∈ Icc 0 (regularPolygonPolarRadius G m a φ) := by
              rw [mem_baseSectorDomain_iff]; exact and_iff_right hφ
            by_cases h1 : r ∈ Icc 0 (regularPolygonPolarRadius G m a φ)
            · simp [F_ind, he_apply, Set.indicator_of_mem (hmem.mpr h1), Set.indicator_of_mem h1]
            · simp [F_ind, he_apply, Set.indicator_of_notMem (mt hmem.mp h1),
                Set.indicator_of_notMem h1],
        integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        intervalIntegral.integral_of_le (polarRadius_bounds_Icc hm ha0 hGa hφ).1.le]
    · rw [Set.indicator_of_notMem hφ,
        show (fun r : ℝ ↦ F_ind (r, φ)) = 0 from funext fun r ↦ by
          simp only [F_ind, Function.comp_apply, D, he_apply]
          exact Set.indicator_of_notMem (by simp [hφ]) _,
        Pi.zero_def, integral_zero]
  rw [← integral_indicator hb.1, ← hmp.integral_comp' (D.indicator fun u ↦ F (u 0))]
  change (∫ z : ℝ × ℝ, F_ind z ∂(volume.prod volume)) = _
  rw [integral_prod_symm F_ind hF_int]; simp_rw [hinner]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (pi_div_mem_Ioo hm).1.le]

private lemma integral_cos_div_sqrt_eq_arccos {d sa ca sb cb θ : ℝ}
    (hcb : 0 ≤ cb) (hca : 0 < ca) (hθ0 : 0 ≤ θ) (hθ : θ ≤ Real.pi / 2)
    (hcs : cb * Real.sin θ < 1) (ha : ca ^ 2 + d * sa ^ 2 = 1)
    (hb : cb ^ 2 + d * sb ^ 2 = 1) (htri : sb * Real.sin θ * ca = sa * Real.cos θ) :
    (∀ φ ∈ Icc 0 θ, 0 < 1 - (cb * Real.sin φ) ^ 2) ∧
    IntervalIntegrable (fun φ ↦ cb * Real.cos φ / Real.sqrt (1 - (cb * Real.sin φ) ^ 2))
      volume 0 θ ∧
    (∫ φ in (0 : ℝ)..θ, cb * Real.cos φ / Real.sqrt (1 - (cb * Real.sin φ) ^ 2)) =
      Real.arccos (Real.cos θ / ca) := by
  have habs : ∀ φ ∈ Icc 0 θ, |cb * Real.sin φ| < 1 := fun φ hφ ↦ by
    have hsn := Real.sin_nonneg_of_mem_Icc ⟨hφ.1, by linarith [hφ.2, hθ]⟩
    have hsl := Real.monotoneOn_sin
      ⟨by linarith [hφ.1, Real.pi_pos], by linarith [hφ.2, hθ, Real.pi_pos]⟩
      ⟨by linarith [hθ0, Real.pi_pos], by linarith [hθ, Real.pi_pos]⟩ hφ.2
    rw [abs_of_nonneg (mul_nonneg hcb hsn)]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hsl hcb) hcs
  have hden : ∀ φ ∈ Icc 0 θ, 0 < 1 - (cb * Real.sin φ) ^ 2 := fun φ hφ ↦ by
    have := abs_lt.mp (habs φ hφ); nlinarith
  have hint : IntervalIntegrable
      (fun φ ↦ cb * Real.cos φ / Real.sqrt (1 - (cb * Real.sin φ) ^ 2)) volume 0 θ := by
    refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le hθ0]
    exact (continuousOn_const.mul Real.continuous_cos.continuousOn).div
      (Real.continuous_sqrt.comp (continuous_const.sub
        ((continuous_const.mul Real.continuous_sin).pow 2))).continuousOn
      fun φ hφ ↦ (Real.sqrt_pos.mpr (hden φ hφ)).ne'
  have hderiv : ∀ φ ∈ uIcc (0 : ℝ) θ, HasDerivAt (fun ψ ↦ Real.arcsin (cb * Real.sin ψ))
      (cb * Real.cos φ / Real.sqrt (1 - (cb * Real.sin φ) ^ 2)) φ := fun φ hφ ↦ by
    rw [uIcc_of_le hθ0] at hφ; have hlt := abs_lt.mp (habs φ hφ)
    simpa [Function.comp_def] using ((Real.hasDerivAt_arcsin hlt.1.ne.symm hlt.2.ne).comp φ
      ((Real.hasDerivAt_sin φ).const_mul cb)).congr_deriv (by ring)
  have hsq : 1 - (cb * Real.sin θ) ^ 2 = (Real.cos θ / ca) ^ 2 := by
    rw [div_pow, eq_div_iff (pow_ne_zero 2 hca.ne')]
    calc (1 - (cb * Real.sin θ) ^ 2) * ca ^ 2
        = ca ^ 2 * (1 - Real.sin θ ^ 2) + d * (sb * Real.sin θ * ca) ^ 2 +
            (1 - cb ^ 2 - d * sb ^ 2) * Real.sin θ ^ 2 * ca ^ 2 := by ring
      _ = (ca ^ 2 + d * sa ^ 2) * Real.cos θ ^ 2 := by
          rw [htri, show 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 by
            linarith [Real.sin_sq_add_cos_sq θ], show 1 - cb ^ 2 - d * sb ^ 2 = 0 by linarith]; ring
      _ = Real.cos θ ^ 2 := by rw [ha, one_mul]
  refine ⟨hden, hint, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, Real.sin_zero, mul_zero,
    Real.arcsin_zero, sub_zero, Real.arcsin_eq_arccos
      (mul_nonneg hcb (Real.sin_nonneg_of_mem_Icc ⟨hθ0, by linarith⟩)),
    hsq, Real.sqrt_sq (div_nonneg (Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [Real.pi_pos], by linarith⟩) hca.le)]

/-- Single-sector unit area in $\mathbb{S}^2$:
$\int_{\mathrm{baseSector}} 1 \, \mathrm{d}V_2 = \frac{\pi}{m} -
\arccos\bigl(\frac{\cos(\pi/m)}{\cos(a/2)}\bigr)$. -/
theorem integral_baseSector_one_spherical {m : ℕ} (hm : 3 ≤ m) {a : ℝ}
    (ha0 : 0 < a) (ha : a < 2 * Real.pi / m) :
    (∫ _ in baseSector .spherical (by decide) m a, (1 : ℝ) ∂μHE[2]) =
      Real.pi / m - Real.arccos (Real.cos (Real.pi / m) / Real.cos (a / 2)) := by
  rw [integral_baseSector_radial (by decide) hm ha0 (Or.inl ⟨rfl, ha⟩) continuous_const]
  have hθ := pi_div_mem_Ioo hm; obtain ⟨hb0, hb_lt, hsin_b, _, _⟩ := sphApothem_props hm ha0 ha
  set b := sphApothem m a
  have hcosb_pos : 0 < Real.cos b := Real.cos_pos_of_mem_Ioo ⟨by linarith, hb_lt⟩
  have hcosb_lt : Real.cos b < 1 := by
    nlinarith [Real.sin_sq_add_cos_sq b, sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hb0
      (by linarith)), hcosb_pos]
  have hcosθ_pos : 0 < Real.cos (Real.pi / m) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, hθ.2], hθ.2⟩
  have hsinθ_pos : 0 < Real.sin (Real.pi / m) :=
    Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  have hcos_a2_pos : 0 < Real.cos (a / 2) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [ha0, Real.pi_pos], (sph_params_bounds hm ha0 ha).2.1.trans hθ.2⟩
  have htri : Real.sin b * Real.sin (Real.pi / m) * Real.cos (a / 2) =
      Real.sin (a / 2) * Real.cos (Real.pi / m) := by
    rw [hsin_b, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
    field_simp [hcos_a2_pos.ne', hcosθ_pos.ne', hsinθ_pos.ne']
  obtain ⟨hden_pos, hint_cos, hint_eq⟩ := integral_cos_div_sqrt_eq_arccos (d := 1)
    (sa := Real.sin (a / 2)) (sb := Real.sin b) hcosb_pos.le hcos_a2_pos hθ.1.le hθ.2.le
    (lt_of_le_of_lt (mul_le_of_le_one_right hcosb_pos.le (Real.sin_le_one _)) hcosb_lt)
    (by linear_combination Real.cos_sq_add_sin_sq (a / 2))
    (by linear_combination Real.cos_sq_add_sin_sq b) htri
  have hinner : ∀ φ ∈ uIcc (0 : ℝ) (Real.pi / m),
      (∫ r in (0 : ℝ)..(regularPolygonPolarRadius .spherical m a φ), sinX .spherical r * 1) =
        1 - Real.cos b * Real.cos φ / Real.sqrt (1 - (Real.cos b * Real.sin φ) ^ 2) :=
    fun φ hφ ↦ by
      rw [uIcc_of_le hθ.1.le] at hφ
      have hcosφ := Real.cos_pos_of_mem_Ioo
        ⟨by linarith [hφ.1, Real.pi_pos], lt_of_le_of_lt hφ.2 hθ.2⟩
      have hsub : 1 + (Real.tan b / Real.cos φ) ^ 2 =
          (1 - (Real.cos b * Real.sin φ) ^ 2) / (Real.cos b * Real.cos φ) ^ 2 := by
        rw [Real.tan_eq_sin_div_cos]; field_simp [hcosb_pos.ne', hcosφ.ne']
        linear_combination Real.cos b ^ 2 * Real.sin_sq_add_cos_sq φ + Real.sin_sq_add_cos_sq b
      simp_rw [sinX_spherical, mul_one]; rw [integral_sin, Real.cos_zero,
        regularPolygonPolarRadius_spherical, Real.cos_arctan, hsub,
        Real.sqrt_div (hden_pos φ hφ).le, Real.sqrt_sq (mul_pos hcosb_pos hcosφ).le, one_div_div]
  rw [intervalIntegral.integral_congr hinner,
    intervalIntegral.integral_sub intervalIntegrable_const hint_cos,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one, hint_eq]

/-- Single-sector unit area in $\mathbb{H}^2$:
$\int_{\mathrm{baseSector}} 1 \, \mathrm{d}V_2 =
\arccos\bigl(\frac{\cos(\pi/m)}{\cosh(a/2)}\bigr) - \frac{\pi}{m}$. -/
theorem integral_baseSector_one_hyperbolic {m : ℕ} (hm : 3 ≤ m) {a : ℝ} (ha0 : 0 < a) :
    (∫ _ in baseSector .hyperbolic (by decide) m a, (1 : ℝ) ∂μHE[2]) =
      Real.arccos (Real.cos (Real.pi / m) / Real.cosh (a / 2)) - Real.pi / m := by
  rw [integral_baseSector_radial (by decide) hm ha0 (Or.inr rfl) continuous_const]
  have hθ := pi_div_mem_Ioo hm; obtain ⟨hb0, hsinh_b, _, htanh_lt, _⟩ := hypApothem_props hm ha0
  set b := hypApothem m a; have hcoshb_pos := Real.cosh_pos b
  have hcosθ_pos : 0 < Real.cos (Real.pi / m) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, hθ.2], hθ.2⟩
  have hsinθ_pos : 0 < Real.sin (Real.pi / m) :=
    Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  have hcs_lt : Real.cosh b * Real.sin (Real.pi / m) < 1 := by
    have hsq1 : Real.tanh b ^ 2 < Real.cos (Real.pi / m) ^ 2 := by
      have := Real.tanh_nonneg hb0.le; nlinarith
    rw [Real.tanh_eq_sinh_div_cosh, div_pow, div_lt_iff₀ (sq_pos_of_pos hcoshb_pos)] at hsq1
    have hsq2 : (Real.cosh b * Real.sin (Real.pi / m)) ^ 2 < 1 := by
      nlinarith [Real.cosh_sq_sub_sinh_sq b, Real.sin_sq_add_cos_sq (Real.pi / m)]
    nlinarith [mul_nonneg hcoshb_pos.le hsinθ_pos.le]
  have htri : Real.sinh b * Real.sin (Real.pi / m) * Real.cosh (a / 2) =
      Real.sinh (a / 2) * Real.cos (Real.pi / m) := by
    rw [hsinh_b, Real.tanh_eq_sinh_div_cosh, Real.tan_eq_sin_div_cos]
    field_simp [(Real.cosh_pos (a / 2)).ne', hcosθ_pos.ne', hsinθ_pos.ne']
  obtain ⟨hden_pos, hint_cos, hint_eq⟩ := integral_cos_div_sqrt_eq_arccos (d := -1)
    (sa := Real.sinh (a / 2)) (sb := Real.sinh b) hcoshb_pos.le (Real.cosh_pos (a / 2))
    hθ.1.le hθ.2.le hcs_lt (by linear_combination Real.cosh_sq_sub_sinh_sq (a / 2))
    (by linear_combination Real.cosh_sq_sub_sinh_sq b) htri
  have hinner : ∀ φ ∈ uIcc (0 : ℝ) (Real.pi / m),
      (∫ r in (0 : ℝ)..(regularPolygonPolarRadius .hyperbolic m a φ), sinX .hyperbolic r * 1) =
        Real.cosh b * Real.cos φ / Real.sqrt (1 - (Real.cosh b * Real.sin φ) ^ 2) - 1 :=
    fun φ hφ ↦ by
      rw [uIcc_of_le hθ.1.le] at hφ
      have hcosφ := Real.cos_pos_of_mem_Ioo
        ⟨by linarith [hφ.1, Real.pi_pos], lt_of_le_of_lt hφ.2 hθ.2⟩
      have hcos_ge : Real.cos (Real.pi / m) ≤ Real.cos φ := Real.antitoneOn_cos
        ⟨hφ.1, by linarith [hφ.2, hθ.2, Real.pi_pos]⟩
        ⟨hθ.1.le, by linarith [hθ.2, Real.pi_pos]⟩ hφ.2
      have hq_Ioo : Real.tanh b / Real.cos φ ∈ Ioo (-1 : ℝ) 1 := by
        have ht0 : 0 < Real.tanh b := by
          rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos (Real.sinh_pos_iff.mpr hb0) hcoshb_pos
        exact ⟨by linarith [div_pos ht0 hcosφ],
          (div_lt_one hcosφ).mpr (lt_of_lt_of_le htanh_lt hcos_ge)⟩
      have hsub : 1 - (Real.tanh b / Real.cos φ) ^ 2 =
          (1 - (Real.cosh b * Real.sin φ) ^ 2) / (Real.cosh b * Real.cos φ) ^ 2 := by
        rw [Real.tanh_eq_sinh_div_cosh]; field_simp [hcoshb_pos.ne', hcosφ.ne']
        linear_combination Real.cosh b ^ 2 * Real.sin_sq_add_cos_sq φ + Real.cosh_sq_sub_sinh_sq b
      simp_rw [sinX_hyperbolic, mul_one]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ Real.hasDerivAt_cosh x)
        (Real.continuous_sinh.intervalIntegrable _ _), Real.cosh_zero,
        regularPolygonPolarRadius_hyperbolic, Real.cosh_artanh hq_Ioo, hsub,
        Real.sqrt_div (hden_pos φ hφ).le, Real.sqrt_sq (mul_pos hcoshb_pos hcosφ).le, one_div_div]
  rw [intervalIntegral.integral_congr hinner,
    intervalIntegral.integral_sub hint_cos intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one, hint_eq]

/-- Strict positivity of unit-density single-sector area in $\mathbb{S}^2$ and $\mathbb{H}^2$. -/
theorem integral_baseSector_one_pos {G : GeometryKind} (hG : G ≠ .euclidean) {m : ℕ}
    (hm : 3 ≤ m) {a : ℝ} (ha0 : 0 < a)
    (hGa : G = .spherical ∧ a < 2 * Real.pi / m ∨ G = .hyperbolic) :
    0 < ∫ _ in baseSector G hG m a, (1 : ℝ) ∂μHE[2] := by
  have hθ := pi_div_mem_Ioo hm
  have hcos_eq : Real.arccos (Real.cos (Real.pi / m)) = Real.pi / m :=
    Real.arccos_cos hθ.1.le (by linarith [hθ.2, Real.pi_pos])
  rcases hGa with ⟨rfl, ha⟩ | rfl
  · rw [integral_baseSector_one_spherical hm ha0 ha]
    have ha2_lt : a / 2 < Real.pi / m := by
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
      have ha_mul : a * m < 2 * Real.pi := (lt_div_iff₀ hm_pos).mp ha
      rw [lt_div_iff₀ hm_pos]; linarith
    have hcos_lt : Real.cos (Real.pi / m) < Real.cos (a / 2) :=
      Real.strictAntiOn_cos ⟨by linarith, by linarith [hθ.2, Real.pi_pos]⟩
        ⟨hθ.1.le, by linarith [hθ.2, Real.pi_pos]⟩ ha2_lt
    have hcos_a2_pos : 0 < Real.cos (a / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [ha0, Real.pi_pos], ha2_lt.trans hθ.2⟩
    have hcos_a2_lt : Real.cos (a / 2) < 1 := by
      simpa using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
        ⟨by linarith, by linarith [ha2_lt, hθ.2, Real.pi_pos]⟩ (by linarith : 0 < a / 2)
    have hcosθ_pos : 0 < Real.cos (Real.pi / m) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, hθ.2], hθ.2⟩
    have hq_lt1 : Real.cos (Real.pi / m) / Real.cos (a / 2) < 1 :=
      (div_lt_one hcos_a2_pos).mpr hcos_lt
    have hq_gt : Real.cos (Real.pi / m) < Real.cos (Real.pi / m) / Real.cos (a / 2) :=
      (lt_div_iff₀ hcos_a2_pos).mpr (by nlinarith)
    linarith [Real.arccos_lt_arccos
      (by linarith [Real.neg_one_le_cos (Real.pi / m)]) hq_gt hq_lt1.le]
  · rw [integral_baseSector_one_hyperbolic hm ha0]
    have hcosθ_pos : 0 < Real.cos (Real.pi / m) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, hθ.2], hθ.2⟩
    have hch : 1 < Real.cosh (a / 2) := Real.one_lt_cosh.mpr (by linarith)
    have hq_lt : Real.cos (Real.pi / m) / Real.cosh (a / 2) < Real.cos (Real.pi / m) :=
      div_lt_self hcosθ_pos hch
    linarith [Real.arccos_lt_arccos
      (by linarith [div_nonneg hcosθ_pos.le (Real.cosh_pos (a / 2)).le] :
        -1 ≤ Real.cos (Real.pi / m) / Real.cosh (a / 2))
      hq_lt (Real.cos_le_one _)]

theorem integrableOn_baseSector_one {G : GeometryKind} (hG : G ≠ .euclidean) {m : ℕ}
    (hm : 3 ≤ m) {a : ℝ} (ha0 : 0 < a)
    (hGa : G = .spherical ∧ a < 2 * Real.pi / m ∨ G = .hyperbolic) :
    IntegrableOn (1 : ModelSpace G 2 → ℝ) (baseSector G hG m a) μHE[2] := by
  by_contra hni
  have h0 : (∫ _ in baseSector G hG m a, (1 : ℝ) ∂μHE[2]) = 0 := integral_undef hni
  linarith [integral_baseSector_one_pos hG hm ha0 hGa]

/-- Finite `μHE[2]` measure of `baseSector G hG m a`. -/
theorem euclideanHausdorffMeasure_baseSector_lt_top {G : GeometryKind} (hG : G ≠ .euclidean)
    {m : ℕ} (hm : 3 ≤ m) {a : ℝ} (ha0 : 0 < a)
    (hGa : G = .spherical ∧ a < 2 * Real.pi / m ∨ G = .hyperbolic) :
    μHE[2] (baseSector G hG m a) < ⊤ := by
  have hint := integrableOn_baseSector_one hG hm ha0 hGa
  rw [show (1 : ModelSpace G 2 → ℝ) = fun _ ↦ (1 : ℝ) from rfl, integrableOn_const_iff] at hint
  exact hint.resolve_left (by simp)

/-- $2m$ times the spherical single-sector last-coordinate integral equals
$\frac{ma}{2} \frac{\tan(a/2)}{\tan(\pi/m)}$. -/
theorem integral_baseSector_last_spherical {m : ℕ} (hm : 3 ≤ m) {a : ℝ}
    (ha0 : 0 < a) (ha : a < 2 * Real.pi / m) :
    2 * (m : ℝ) * (∫ x in baseSector .spherical (by decide) m a, x.val 2 ∂μHE[2]) =
      (m : ℝ) * a / 2 * Real.tan (a / 2) / Real.tan (Real.pi / m) := by
  have hrad := integral_baseSector_radial (G := .spherical) (by decide) hm ha0
    (Or.inl ⟨rfl, ha⟩) (f := id) continuous_id
  simp only [id_eq] at hrad; rw [hrad]
  have hθ := pi_div_mem_Ioo hm; set α := Real.tan (Real.pi / m) * (Real.tan (a / 2))⁻¹
  have hinner : ∀ φ ∈ uIcc (0 : ℝ) (Real.pi / m),
      (∫ r in (0 : ℝ)..(regularPolygonPolarRadius .spherical m a φ),
        sinX .spherical r * cosX .spherical r) =
        (1 / 2 : ℝ) * (Real.sin φ ^ 2 + α ^ 2 * Real.cos φ ^ 2)⁻¹ := fun φ hφ ↦ by
    rw [uIcc_of_le hθ.1.le] at hφ
    have hr := integral_cosX_mul_sinX_pow .spherical 1 (regularPolygonPolarRadius .spherical m a φ)
    simp only [Nat.cast_one, one_add_one_eq_two, pow_one] at hr
    rw [show (fun r ↦ sinX .spherical r * cosX .spherical r) =
        fun r ↦ cosX .spherical r * sinX .spherical r from funext fun _ ↦ mul_comm _ _, hr,
      sinX_spherical, (sphPolarRadius_props hm ha0 ha ⟨by linarith [hφ.1, hθ.1], hφ.2⟩).2.2.2.2.2]
    ring
  rw [intervalIntegral.integral_congr hinner, intervalIntegral.integral_const_mul,
    show 2 * (m : ℝ) * ((1 / 2 : ℝ) * ∫ φ in (0 : ℝ)..(Real.pi / m),
      (Real.sin φ ^ 2 + α ^ 2 * Real.cos φ ^ 2)⁻¹) =
      (m : ℝ) * ∫ φ in (0 : ℝ)..(Real.pi / m),
        (Real.sin φ ^ 2 + α ^ 2 * Real.cos φ ^ 2)⁻¹ by ring,
    integral_spherical_regular_ngon hm ha0 ha, ← div_eq_mul_inv]

/-- $2m$ times the hyperbolic single-sector last-coordinate integral equals
$\frac{ma}{2} \frac{\tanh(a/2)}{\tan(\pi/m)}$. -/
theorem integral_baseSector_last_hyperbolic {m : ℕ} (hm : 3 ≤ m) {a : ℝ} (ha0 : 0 < a) :
    2 * (m : ℝ) * (∫ x in baseSector .hyperbolic (by decide) m a, x.val 2 ∂μHE[2]) =
      (m : ℝ) * a / 2 * Real.tanh (a / 2) / Real.tan (Real.pi / m) := by
  have hrad := integral_baseSector_radial (G := .hyperbolic) (by decide) hm ha0 (Or.inr rfl)
    (f := id) continuous_id
  simp only [id_eq] at hrad; rw [hrad]
  have hθ := pi_div_mem_Ioo hm; set α := Real.tan (Real.pi / m) * (Real.tanh (a / 2))⁻¹
  have hinner : ∀ φ ∈ uIcc (0 : ℝ) (Real.pi / m),
      (∫ r in (0 : ℝ)..(regularPolygonPolarRadius .hyperbolic m a φ),
        sinX .hyperbolic r * cosX .hyperbolic r) =
        (1 / 2 : ℝ) * (α ^ 2 * Real.cos φ ^ 2 - Real.sin φ ^ 2)⁻¹ := fun φ hφ ↦ by
    rw [uIcc_of_le hθ.1.le] at hφ
    have hr := integral_cosX_mul_sinX_pow .hyperbolic 1
      (regularPolygonPolarRadius .hyperbolic m a φ)
    simp only [Nat.cast_one, one_add_one_eq_two, pow_one] at hr
    rw [show (fun r ↦ sinX .hyperbolic r * cosX .hyperbolic r) =
        fun r ↦ cosX .hyperbolic r * sinX .hyperbolic r from funext fun _ ↦ mul_comm _ _, hr,
      sinX_hyperbolic, (hypPolarRadius_props hm ha0 ⟨by linarith [hφ.1, hθ.1], hφ.2⟩).2.2.2.2]
    ring
  rw [intervalIntegral.integral_congr hinner, intervalIntegral.integral_const_mul,
    show 2 * (m : ℝ) * ((1 / 2 : ℝ) * ∫ φ in (0 : ℝ)..(Real.pi / m),
      (α ^ 2 * Real.cos φ ^ 2 - Real.sin φ ^ 2)⁻¹) =
      (m : ℝ) * ∫ φ in (0 : ℝ)..(Real.pi / m),
        (α ^ 2 * Real.cos φ ^ 2 - Real.sin φ ^ 2)⁻¹ by ring,
    integral_hyperbolic_regular_ngon hm ha0, ← div_eq_mul_inv]

end Papers.arxiv_2412_03080
