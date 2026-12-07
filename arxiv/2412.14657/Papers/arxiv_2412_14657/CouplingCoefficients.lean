module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaohua Yue, Liang Liu, Boya Di,
   "Directivity-Aware Degrees of Freedom Analysis for Extremely Large-Scale MIMO",
   arXiv:2412.14657 (v2), https://arxiv.org/abs/2412.14657. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Wavenumber-Domain Coupling Coefficients and Theorem 1

This module formalizes the wavenumber-domain coupling coefficient integral, the
angular-to-wavenumber coordinate transformation, the explicit integrability guarantees on both the
angular and wavenumber domains, and the closed-form wavenumber integral under cosine-power antenna
directivity and isotropic upper-hemisphere scattering (Theorem 1, Eqs. 12–18) from Section III-A of
Shaohua Yue, Liang Liu, and Boya Di, *Directivity-Aware Degrees of Freedom Analysis for Extremely
Large-Scale MIMO* (`arXiv:2412.14657v2`).

## Main declarations

* `Papers.arxiv_2412_14657.angularToWavenumber`: the angular-to-normalized-wavenumber coordinate
  map $(\theta_T, \phi_T) \mapsto (\bar{k}_x, \bar{k}_y) = (\sin\theta_T\cos\phi_T,
  \sin\theta_T\sin\phi_T)$.
* `Papers.arxiv_2412_14657.angularDomain`, `Papers.arxiv_2412_14657.openAngularDomain`:
  the upper-hemisphere angular domain $[0, \pi/2] \times [0, 2\pi]$ and its open interior
  $(0, \pi/2) \times (0, 2\pi)$.
* `Papers.arxiv_2412_14657.closedUnitDisk`, `Papers.arxiv_2412_14657.openUnitDisk`:
  the normalized wavenumber closed unit disk $\{\bar{k}_x^2 + \bar{k}_y^2 \le 1\}$ and open unit
  disk $\{\bar{k}_x^2 + \bar{k}_y^2 < 1\}$.
* `Papers.arxiv_2412_14657.wavenumberCellRect`, `Papers.arxiv_2412_14657.wavenumberCell`,
  `Papers.arxiv_2412_14657.angularCell`: the rectangular grid cell, the normalized wavenumber
  integration region $K_T(m_x, m_y)$, and its angular preimage $\Omega_T(m_x, m_y)$.
* `Papers.arxiv_2412_14657.directivityCouplingCoeff`: the general directivity-aware coupling
  coefficient $\sigma_T^2(m_x, m_y) = \iint_{\Omega_T(m_x, m_y)} p(\theta_T, \phi_T)
  G(\theta_T, \phi_T)\,d\theta_T\,d\phi_T$.
* `Papers.arxiv_2412_14657.cosineDirectivityPattern`: the cosine-power radiation pattern
  $G(\theta_T, \phi_T) = \cos^m(\theta_T)$.
* `Papers.arxiv_2412_14657.isotropicAngleDist`: the isotropic upper-hemisphere multipath angle
  density $p(\theta_T, \phi_T) = \sin(\theta_T) / (2\pi)$.
* `Papers.arxiv_2412_14657.fderivAngularToWavenumber`,
  `Papers.arxiv_2412_14657.inverseJacobianDet`,
  `Papers.arxiv_2412_14657.wavenumberAngleDist`,
  `Papers.arxiv_2412_14657.wavenumberDirectivityPattern`,
  `Papers.arxiv_2412_14657.wavenumberCouplingIntegrand`: the Fréchet derivative of the coordinate
  transformation, the inverse Jacobian determinant
  $(\bar{k}_x^2 + \bar{k}_y^2)^{-1/2}(1 - \bar{k}_x^2 - \bar{k}_y^2)^{-1/2}$, and the transformed
  wavenumber-domain factors and coupling integrand.
* `Papers.arxiv_2412_14657.integrableOn_isotropic_mul_cosine_angularDomain`,
  `Papers.arxiv_2412_14657.integrableOn_isotropic_mul_cosine_angularCell`,
  `Papers.arxiv_2412_14657.integrableOn_wavenumberCouplingIntegrand`,
  `Papers.arxiv_2412_14657.integrableOn_wavenumberCouplingIntegrand_cell`: explicit Bochner
  integrability on both sides of Theorem 1 for all $m \ge 0$.
* `Papers.arxiv_2412_14657.wavenumberCouplingIntegral`,
  `Papers.arxiv_2412_14657.directivityCouplingCoeff_eq_wavenumberCouplingIntegral`,
  `Papers.arxiv_2412_14657.integral_closedUnitDisk_wavenumberCouplingIntegrand`: Theorem 1
  wavenumber integral representation and full-disk closed form $1 / (m + 1)$.

## Source correspondence

* Section III-A, `main_final_v0.tex` (`arXiv:2412.14657v2`), lines 201–258.
* Equation (12): `directivityCouplingCoeff`, `angularCell`.
* Equation (13): `wavenumberCell`, `mem_wavenumberCell_iff`.
* Equation (14): `cosineDirectivityPattern`.
* Theorem 1 and Equation (15):
  `wavenumberCouplingIntegral`, `directivityCouplingCoeff_eq_wavenumberCouplingIntegral`.
* Equation (16): `isotropicAngleDist`,
  `integral_isotropicAngleDist_angularDomain`.
* Equation (17): `inverseJacobianDet`,
  `inv_abs_det_fderivAngularToWavenumber`.
* Equation (18): `wavenumberAngleDist`, `wavenumberDirectivityPattern`,
  `wavenumberAngleDist_mul_directivity_mul_jacobian`.
-/

public section

namespace Papers.arxiv_2412_14657

open Real Set MeasureTheory
open scoped Real ENNReal

/-! ### 1. Angular-to-Wavenumber Coordinate Transformation and Integration Domains -/

/-- The angular-to-normalized-wavenumber coordinate transformation mapping spherical angles
$(\theta_T, \phi_T)$ to normalized planar wavenumbers
$(\bar{k}_x, \bar{k}_y) = (\sin\theta_T \cos\phi_T, \sin\theta_T \sin\phi_T)$. -/
noncomputable def angularToWavenumber (p : ℝ × ℝ) : ℝ × ℝ :=
  (Real.sin p.1 * Real.cos p.2, Real.sin p.1 * Real.sin p.2)

theorem angularToWavenumber_def (p : ℝ × ℝ) :
    angularToWavenumber p = (Real.sin p.1 * Real.cos p.2, Real.sin p.1 * Real.sin p.2) := by
  rfl

@[simp, grind =]
theorem fst_angularToWavenumber (p : ℝ × ℝ) :
    (angularToWavenumber p).1 = Real.sin p.1 * Real.cos p.2 := by
  rfl

@[simp, grind =]
theorem snd_angularToWavenumber (p : ℝ × ℝ) :
    (angularToWavenumber p).2 = Real.sin p.1 * Real.sin p.2 := by
  rfl

/-- The angular-to-wavenumber map factors through polar coordinates via
$(\theta_T, \phi_T) \mapsto (\sin\theta_T, \phi_T)$. -/
theorem angularToWavenumber_eq_polarCoord_symm (p : ℝ × ℝ) :
    angularToWavenumber p = polarCoord.symm (Real.sin p.1, p.2) := by
  rfl

@[fun_prop]
theorem continuous_angularToWavenumber : Continuous angularToWavenumber := by
  unfold angularToWavenumber
  fun_prop

/-- The squared radial distance in normalized wavenumber coordinates equals $\sin^2\theta_T$. -/
theorem fst_sq_add_snd_sq_angularToWavenumber (p : ℝ × ℝ) :
    (angularToWavenumber p).1 ^ 2 + (angularToWavenumber p).2 ^ 2 = Real.sin p.1 ^ 2 := by
  calc
    (Real.sin p.1 * Real.cos p.2) ^ 2 + (Real.sin p.1 * Real.sin p.2) ^ 2
      = Real.sin p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
    _ = Real.sin p.1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

/-- The complementary radial quantity $1 - \bar{k}_x^2 - \bar{k}_y^2$ equals $\cos^2\theta_T$. -/
theorem one_sub_sq_angularToWavenumber (p : ℝ × ℝ) :
    1 - (angularToWavenumber p).1 ^ 2 - (angularToWavenumber p).2 ^ 2 = Real.cos p.1 ^ 2 := by
  have h := fst_sq_add_snd_sq_angularToWavenumber p
  have hsc := Real.sin_sq_add_cos_sq p.1
  linarith

/-- The upper-hemisphere angular domain $[0, \pi/2] \times [0, 2\pi]$ for $(\theta_T, \phi_T)$. -/
noncomputable def angularDomain : Set (ℝ × ℝ) :=
  Set.Icc 0 (Real.pi / 2) ×ˢ Set.Icc 0 (2 * Real.pi)

theorem angularDomain_def :
    angularDomain = Set.Icc 0 (Real.pi / 2) ×ˢ Set.Icc 0 (2 * Real.pi) := by
  rfl

@[simp, grind =]
theorem mem_angularDomain_iff {p : ℝ × ℝ} :
    p ∈ angularDomain ↔ 0 ≤ p.1 ∧ p.1 ≤ Real.pi / 2 ∧ 0 ≤ p.2 ∧ p.2 ≤ 2 * Real.pi := by
  simp only [angularDomain, Set.mem_prod, Set.mem_Icc, and_assoc]

theorem measurableSet_angularDomain : MeasurableSet angularDomain :=
  measurableSet_Icc.prod measurableSet_Icc

/-- The open interior $(0, \pi/2) \times (0, 2\pi)$ of the upper-hemisphere angular domain, on
which `angularToWavenumber` is injective with strictly positive Jacobian determinant. -/
noncomputable def openAngularDomain : Set (ℝ × ℝ) :=
  Set.Ioo 0 (Real.pi / 2) ×ˢ Set.Ioo 0 (2 * Real.pi)

theorem openAngularDomain_def :
    openAngularDomain = Set.Ioo 0 (Real.pi / 2) ×ˢ Set.Ioo 0 (2 * Real.pi) := by
  rfl

@[simp, grind =]
theorem mem_openAngularDomain_iff {p : ℝ × ℝ} :
    p ∈ openAngularDomain ↔ 0 < p.1 ∧ p.1 < Real.pi / 2 ∧ 0 < p.2 ∧ p.2 < 2 * Real.pi := by
  simp only [openAngularDomain, Set.mem_prod, Set.mem_Ioo, and_assoc]

theorem isOpen_openAngularDomain : IsOpen openAngularDomain :=
  isOpen_Ioo.prod isOpen_Ioo

theorem measurableSet_openAngularDomain : MeasurableSet openAngularDomain :=
  isOpen_openAngularDomain.measurableSet

theorem openAngularDomain_subset_angularDomain : openAngularDomain ⊆ angularDomain :=
  Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self

/-- The closed unit disk $\{\bar{k} \in \mathbb{R}^2 \mid \bar{k}_x^2 + \bar{k}_y^2 \le 1\}$ in
the normalized wavenumber plane. -/
def closedUnitDisk : Set (ℝ × ℝ) :=
  {k : ℝ × ℝ | k.1 ^ 2 + k.2 ^ 2 ≤ 1}

theorem closedUnitDisk_def :
    closedUnitDisk = {k : ℝ × ℝ | k.1 ^ 2 + k.2 ^ 2 ≤ 1} := by
  rfl

@[simp, grind =]
theorem mem_closedUnitDisk_iff {k : ℝ × ℝ} :
    k ∈ closedUnitDisk ↔ k.1 ^ 2 + k.2 ^ 2 ≤ 1 := by
  rfl

theorem isClosed_closedUnitDisk : IsClosed closedUnitDisk := by
  change IsClosed {k : ℝ × ℝ | k.1 ^ 2 + k.2 ^ 2 ≤ 1}
  exact isClosed_le (by fun_prop) continuous_const

theorem measurableSet_closedUnitDisk : MeasurableSet closedUnitDisk :=
  isClosed_closedUnitDisk.measurableSet

/-- The open unit disk $\{\bar{k} \in \mathbb{R}^2 \mid \bar{k}_x^2 + \bar{k}_y^2 < 1\}$ in
the normalized wavenumber plane. -/
def openUnitDisk : Set (ℝ × ℝ) :=
  {k : ℝ × ℝ | k.1 ^ 2 + k.2 ^ 2 < 1}

theorem openUnitDisk_def :
    openUnitDisk = {k : ℝ × ℝ | k.1 ^ 2 + k.2 ^ 2 < 1} := by
  rfl

@[simp, grind =]
theorem mem_openUnitDisk_iff {k : ℝ × ℝ} :
    k ∈ openUnitDisk ↔ k.1 ^ 2 + k.2 ^ 2 < 1 := by
  rfl

theorem isOpen_openUnitDisk : IsOpen openUnitDisk := by
  change IsOpen {k : ℝ × ℝ | k.1 ^ 2 + k.2 ^ 2 < 1}
  exact isOpen_lt (by fun_prop) continuous_const

theorem measurableSet_openUnitDisk : MeasurableSet openUnitDisk :=
  isOpen_openUnitDisk.measurableSet

theorem openUnitDisk_subset_closedUnitDisk : openUnitDisk ⊆ closedUnitDisk := by
  intro k hk
  rw [mem_openUnitDisk_iff] at hk
  rw [mem_closedUnitDisk_iff]
  exact le_of_lt hk

theorem angularToWavenumber_mem_closedUnitDisk (p : ℝ × ℝ) :
    angularToWavenumber p ∈ closedUnitDisk := by
  rw [mem_closedUnitDisk_iff, fst_sq_add_snd_sq_angularToWavenumber]
  exact Real.sin_sq_le_one p.1

/-- The rectangular wavenumber grid cell
$\left[\frac{m_x \lambda}{L_x}, \frac{(m_x + 1)\lambda}{L_x}\right] \times
\left[\frac{m_y \lambda}{L_y}, \frac{(m_y + 1)\lambda}{L_y}\right]$ associated with mode index
$(m_x, m_y) \in \mathbb{Z}^2$. -/
noncomputable def wavenumberCellRect (Lx Ly wavelength : ℝ) (m : ℤ × ℤ) : Set (ℝ × ℝ) :=
  Set.Icc ((m.1 : ℝ) * wavelength / Lx) (((m.1 : ℝ) + 1) * wavelength / Lx) ×ˢ
    Set.Icc ((m.2 : ℝ) * wavelength / Ly) (((m.2 : ℝ) + 1) * wavelength / Ly)

theorem wavenumberCellRect_def (Lx Ly wavelength : ℝ) (m : ℤ × ℤ) :
    wavenumberCellRect Lx Ly wavelength m =
      Set.Icc ((m.1 : ℝ) * wavelength / Lx) (((m.1 : ℝ) + 1) * wavelength / Lx) ×ˢ
        Set.Icc ((m.2 : ℝ) * wavelength / Ly) (((m.2 : ℝ) + 1) * wavelength / Ly) := by
  rfl

@[simp, grind =]
theorem mem_wavenumberCellRect_iff {Lx Ly wavelength : ℝ} {m : ℤ × ℤ} {k : ℝ × ℝ} :
    k ∈ wavenumberCellRect Lx Ly wavelength m ↔
      (m.1 : ℝ) * wavelength / Lx ≤ k.1 ∧ k.1 ≤ ((m.1 : ℝ) + 1) * wavelength / Lx ∧
      (m.2 : ℝ) * wavelength / Ly ≤ k.2 ∧ k.2 ≤ ((m.2 : ℝ) + 1) * wavelength / Ly := by
  simp only [wavenumberCellRect, Set.mem_prod, Set.mem_Icc, and_assoc]

theorem measurableSet_wavenumberCellRect (Lx Ly wavelength : ℝ) (m : ℤ × ℤ) :
    MeasurableSet (wavenumberCellRect Lx Ly wavelength m) :=
  measurableSet_Icc.prod measurableSet_Icc

/-- The normalized wavenumber integration region $K_T(m_x, m_y)$ obtained by intersecting the
rectangular grid cell with the closed unit disk $\bar{k}_x^2 + \bar{k}_y^2 \le 1$. -/
noncomputable def wavenumberCell (Lx Ly wavelength : ℝ) (m : ℤ × ℤ) : Set (ℝ × ℝ) :=
  wavenumberCellRect Lx Ly wavelength m ∩ closedUnitDisk

theorem wavenumberCell_def (Lx Ly wavelength : ℝ) (m : ℤ × ℤ) :
    wavenumberCell Lx Ly wavelength m =
      wavenumberCellRect Lx Ly wavelength m ∩ closedUnitDisk := by
  rfl

@[simp, grind =]
theorem mem_wavenumberCell_iff {Lx Ly wavelength : ℝ} {m : ℤ × ℤ} {k : ℝ × ℝ} :
    k ∈ wavenumberCell Lx Ly wavelength m ↔
      (m.1 : ℝ) * wavelength / Lx ≤ k.1 ∧ k.1 ≤ ((m.1 : ℝ) + 1) * wavelength / Lx ∧
      (m.2 : ℝ) * wavelength / Ly ≤ k.2 ∧ k.2 ≤ ((m.2 : ℝ) + 1) * wavelength / Ly ∧
      k.1 ^ 2 + k.2 ^ 2 ≤ 1 := by
  simp only [wavenumberCell, Set.mem_inter_iff, mem_wavenumberCellRect_iff,
    mem_closedUnitDisk_iff, and_assoc]

theorem wavenumberCell_subset_closedUnitDisk (Lx Ly wavelength : ℝ) (m : ℤ × ℤ) :
    wavenumberCell Lx Ly wavelength m ⊆ closedUnitDisk :=
  Set.inter_subset_right

theorem wavenumberCell_subset_wavenumberCellRect (Lx Ly wavelength : ℝ) (m : ℤ × ℤ) :
    wavenumberCell Lx Ly wavelength m ⊆ wavenumberCellRect Lx Ly wavelength m :=
  Set.inter_subset_left

theorem wavenumberCell_eq_wavenumberCellRect_of_subset {Lx Ly wavelength : ℝ} {m : ℤ × ℤ}
    (hsub : wavenumberCellRect Lx Ly wavelength m ⊆ closedUnitDisk) :
    wavenumberCell Lx Ly wavelength m = wavenumberCellRect Lx Ly wavelength m :=
  Set.inter_eq_self_of_subset_left hsub

theorem measurableSet_wavenumberCell (Lx Ly wavelength : ℝ) (m : ℤ × ℤ) :
    MeasurableSet (wavenumberCell Lx Ly wavelength m) :=
  (measurableSet_wavenumberCellRect Lx Ly wavelength m).inter measurableSet_closedUnitDisk

/-- The angular integration region $\Omega_T(m_x, m_y)$ in $[0, \pi/2] \times [0, 2\pi]$ mapped to
$K_T(m_x, m_y)$ under the angular-to-wavenumber coordinate transformation. -/
noncomputable def angularCell (Lx Ly wavelength : ℝ) (m : ℤ × ℤ) : Set (ℝ × ℝ) :=
  angularDomain ∩ angularToWavenumber ⁻¹' wavenumberCell Lx Ly wavelength m

theorem angularCell_def (Lx Ly wavelength : ℝ) (m : ℤ × ℤ) :
    angularCell Lx Ly wavelength m =
      angularDomain ∩ angularToWavenumber ⁻¹' wavenumberCell Lx Ly wavelength m := by
  rfl

@[simp, grind =]
theorem mem_angularCell_iff {Lx Ly wavelength : ℝ} {m : ℤ × ℤ} {p : ℝ × ℝ} :
    p ∈ angularCell Lx Ly wavelength m ↔
      p ∈ angularDomain ∧ angularToWavenumber p ∈ wavenumberCell Lx Ly wavelength m := by
  rfl

theorem measurableSet_angularCell (Lx Ly wavelength : ℝ) (m : ℤ × ℤ) :
    MeasurableSet (angularCell Lx Ly wavelength m) :=
  measurableSet_angularDomain.inter
    (continuous_angularToWavenumber.measurable (measurableSet_wavenumberCell Lx Ly wavelength m))

/-- The general directivity-aware coupling coefficient
$\sigma_T^2(m_x, m_y) = \iint_{\Omega_T(m_x, m_y)} p(\theta_T, \phi_T) G(\theta_T, \phi_T)
\,d\theta_T\,d\phi_T$. -/
noncomputable def directivityCouplingCoeff (p G : ℝ × ℝ → ℝ) (Lx Ly wavelength : ℝ)
    (m : ℤ × ℤ) : ℝ :=
  ∫ x in angularCell Lx Ly wavelength m, p x * G x

theorem directivityCouplingCoeff_def (p G : ℝ × ℝ → ℝ) (Lx Ly wavelength : ℝ) (m : ℤ × ℤ) :
    directivityCouplingCoeff p G Lx Ly wavelength m =
      ∫ x in angularCell Lx Ly wavelength m, p x * G x := by
  rfl

theorem directivityCouplingCoeff_nonneg {p G : ℝ × ℝ → ℝ} {Lx Ly wavelength : ℝ} {m : ℤ × ℤ}
    (hp : ∀ x ∈ angularDomain, 0 ≤ p x) (hG : ∀ x ∈ angularDomain, 0 ≤ G x) :
    0 ≤ directivityCouplingCoeff p G Lx Ly wavelength m := by
  refine setIntegral_nonneg (measurableSet_angularCell Lx Ly wavelength m) (fun x hx => ?_)
  exact mul_nonneg (hp x hx.1) (hG x hx.1)

/-! ### 2. Cosine-Power Directivity, Isotropic Multipath Density, and Jacobian Transformation -/

/-- The cosine-power antenna element radiation pattern
$G(\theta_T, \phi_T) = \cos^m(\theta_T)$ with directivity exponent $m \in \mathbb{R}$. -/
noncomputable def cosineDirectivityPattern (m : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.cos p.1 ^ m

theorem cosineDirectivityPattern_def (m : ℝ) (p : ℝ × ℝ) :
    cosineDirectivityPattern m p = Real.cos p.1 ^ m := by
  rfl

@[simp, grind =]
theorem cosineDirectivityPattern_apply (m : ℝ) (p : ℝ × ℝ) :
    cosineDirectivityPattern m p = Real.cos p.1 ^ m := by
  rfl

theorem cosineDirectivityPattern_zero (p : ℝ × ℝ) :
    cosineDirectivityPattern 0 p = 1 := by
  simp [cosineDirectivityPattern]

theorem cosineDirectivityPattern_one (p : ℝ × ℝ) :
    cosineDirectivityPattern 1 p = Real.cos p.1 := by
  simp [cosineDirectivityPattern]

theorem cosineDirectivityPattern_nonneg_of_mem_angularDomain (m : ℝ) {p : ℝ × ℝ}
    (hp : p ∈ angularDomain) :
    0 ≤ cosineDirectivityPattern m p := by
  rw [mem_angularDomain_iff] at hp
  have hcos : 0 ≤ Real.cos p.1 :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hp.2.1⟩
  exact Real.rpow_nonneg hcos m

/-- The isotropic upper-hemisphere multipath angle density
$p(\theta_T, \phi_T) = \sin(\theta_T) / (2\pi)$ on $[0, \pi/2] \times [0, 2\pi]$. -/
noncomputable def isotropicAngleDist (p : ℝ × ℝ) : ℝ :=
  Real.sin p.1 / (2 * Real.pi)

theorem isotropicAngleDist_def (p : ℝ × ℝ) :
    isotropicAngleDist p = Real.sin p.1 / (2 * Real.pi) := by
  rfl

@[simp, grind =]
theorem isotropicAngleDist_apply (p : ℝ × ℝ) :
    isotropicAngleDist p = Real.sin p.1 / (2 * Real.pi) := by
  rfl

theorem isotropicAngleDist_nonneg {p : ℝ × ℝ} (hp : p ∈ angularDomain) :
    0 ≤ isotropicAngleDist p := by
  rw [mem_angularDomain_iff] at hp
  have hsin : 0 ≤ Real.sin p.1 :=
    Real.sin_nonneg_of_nonneg_of_le_pi hp.1 (by linarith [hp.2.1, Real.pi_pos])
  exact div_nonneg hsin (by positivity)

private theorem integral_Icc_two_pi_inv_two_pi :
    (∫ _ : ℝ in Set.Icc 0 (2 * Real.pi), (1 / (2 * Real.pi) : ℝ)) = 1 := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  rw [setIntegral_const, Measure.real, Real.volume_Icc, sub_zero,
    ENNReal.toReal_ofReal h2pi.le, smul_eq_mul]
  exact mul_one_div_cancel h2pi.ne'

/-- The isotropic upper-hemisphere multipath angle density integrates to $1$ over
`angularDomain` $[0, \pi/2] \times [0, 2\pi]$. -/
theorem integral_isotropicAngleDist_angularDomain :
    ∫ x in angularDomain, isotropicAngleDist x = 1 := by
  have hrew : (fun x : ℝ × ℝ => isotropicAngleDist x) =
      (fun x : ℝ × ℝ => Real.sin x.1 * (1 / (2 * Real.pi))) := by
    ext x
    simp [isotropicAngleDist, div_eq_mul_inv]
  rw [angularDomain_def, hrew, Measure.volume_eq_prod,
    setIntegral_prod_mul (fun θ : ℝ => Real.sin θ) (fun _ : ℝ => 1 / (2 * Real.pi)),
    integral_Icc_two_pi_inv_two_pi, mul_one,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by positivity), integral_sin]
  simp

/-- The Fréchet derivative of `angularToWavenumber` at $p = (\theta_T, \phi_T)$, represented by the
$2 \times 2$ Jacobian matrix
$\begin{pmatrix} \cos\theta_T \cos\phi_T & -\sin\theta_T \sin\phi_T \\
\cos\theta_T \sin\phi_T & \sin\theta_T \cos\phi_T \end{pmatrix}$. -/
noncomputable def fderivAngularToWavenumber (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    (Matrix.of ![![Real.cos p.1 * Real.cos p.2, -Real.sin p.1 * Real.sin p.2],
                 ![Real.cos p.1 * Real.sin p.2, Real.sin p.1 * Real.cos p.2]]))
    |>.toContinuousLinearMap

theorem hasFDerivAt_angularToWavenumber (p : ℝ × ℝ) :
    HasFDerivAt angularToWavenumber (fderivAngularToWavenumber p) p := by
  unfold angularToWavenumber fderivAngularToWavenumber
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  convert
    HasFDerivAt.prodMk (𝕜 := ℝ)
      (((Real.hasDerivAt_sin p.1).comp_hasFDerivAt p hasFDerivAt_fst).mul
        ((Real.hasDerivAt_cos p.2).comp_hasFDerivAt p hasFDerivAt_snd))
      (((Real.hasDerivAt_sin p.1).comp_hasFDerivAt p hasFDerivAt_fst).mul
        ((Real.hasDerivAt_sin p.2).comp_hasFDerivAt p hasFDerivAt_snd)) using 2 <;>
  simp [smul_smul, add_comm, mul_comm, neg_mul, smul_neg,
    neg_smul _ (ContinuousLinearMap.snd ℝ ℝ ℝ)]

theorem differentiable_angularToWavenumber : Differentiable ℝ angularToWavenumber :=
  fun p => (hasFDerivAt_angularToWavenumber p).differentiableAt

/-- The Jacobian determinant of `angularToWavenumber` at $p = (\theta_T, \phi_T)$ equals
$\sin\theta_T \cos\theta_T$. -/
@[simp, grind =]
theorem det_fderivAngularToWavenumber (p : ℝ × ℝ) :
    (fderivAngularToWavenumber p).det = Real.sin p.1 * Real.cos p.1 := by
  conv_rhs => rw [← mul_one (Real.sin p.1 * Real.cos p.1), ← Real.cos_sq_add_sin_sq p.2]
  unfold fderivAngularToWavenumber
  simp only [neg_mul, LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin,
    Matrix.det_fin_two_of, sub_neg_eq_add]
  ring

theorem det_fderivAngularToWavenumber_nonneg {p : ℝ × ℝ} (hp : p ∈ angularDomain) :
    0 ≤ (fderivAngularToWavenumber p).det := by
  rw [det_fderivAngularToWavenumber]
  rw [mem_angularDomain_iff] at hp
  have hsin : 0 ≤ Real.sin p.1 :=
    Real.sin_nonneg_of_nonneg_of_le_pi hp.1 (by linarith [hp.2.1, Real.pi_pos])
  have hcos : 0 ≤ Real.cos p.1 :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hp.2.1⟩
  exact mul_nonneg hsin hcos

theorem det_fderivAngularToWavenumber_pos {p : ℝ × ℝ} (hp : p ∈ openAngularDomain) :
    0 < (fderivAngularToWavenumber p).det := by
  rw [det_fderivAngularToWavenumber]
  rw [mem_openAngularDomain_iff] at hp
  have hsin : 0 < Real.sin p.1 :=
    Real.sin_pos_of_pos_of_lt_pi hp.1 (by linarith [hp.2.1, Real.pi_pos])
  have hcos : 0 < Real.cos p.1 :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hp.2.1⟩
  exact mul_pos hsin hcos

/-- The inverse Jacobian determinant in normalized wavenumber coordinates:
$\left|\frac{\partial(\theta_T, \phi_T)}{\partial(\bar{k}_x, \bar{k}_y)}\right| =
(\bar{k}_x^2 + \bar{k}_y^2)^{-1/2}(1 - \bar{k}_x^2 - \bar{k}_y^2)^{-1/2}$. -/
noncomputable def inverseJacobianDet (k : ℝ × ℝ) : ℝ :=
  (k.1 ^ 2 + k.2 ^ 2) ^ (-(1 / 2 : ℝ)) * (1 - k.1 ^ 2 - k.2 ^ 2) ^ (-(1 / 2 : ℝ))

theorem inverseJacobianDet_def (k : ℝ × ℝ) :
    inverseJacobianDet k =
      (k.1 ^ 2 + k.2 ^ 2) ^ (-(1 / 2 : ℝ)) * (1 - k.1 ^ 2 - k.2 ^ 2) ^ (-(1 / 2 : ℝ)) := by
  rfl

@[simp, grind =]
theorem inverseJacobianDet_apply (k : ℝ × ℝ) :
    inverseJacobianDet k =
      (k.1 ^ 2 + k.2 ^ 2) ^ (-(1 / 2 : ℝ)) * (1 - k.1 ^ 2 - k.2 ^ 2) ^ (-(1 / 2 : ℝ)) := by
  rfl

private theorem sq_rpow_neg_half {x : ℝ} (hx : 0 < x) :
    (x ^ 2) ^ (-(1 / 2 : ℝ)) = x⁻¹ := by
  calc
    (x ^ 2) ^ (-(1 / 2 : ℝ)) = (x ^ (2 : ℝ)) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_two]
    _ = x ^ ((2 : ℝ) * (-(1 / 2 : ℝ))) := by
      rw [← Real.rpow_mul (le_of_lt hx)]
    _ = x ^ (-1 : ℝ) := by norm_num
    _ = x⁻¹ := Real.rpow_neg_one x

/-- On the open angular domain $(0, \pi/2) \times (0, 2\pi)$, the reciprocal of the Jacobian
determinant of `angularToWavenumber` coincides with `inverseJacobianDet` evaluated at
`angularToWavenumber p`. -/
theorem inv_abs_det_fderivAngularToWavenumber {p : ℝ × ℝ} (hp : p ∈ openAngularDomain) :
    (|(fderivAngularToWavenumber p).det|)⁻¹ = inverseJacobianDet (angularToWavenumber p) := by
  have hpos := det_fderivAngularToWavenumber_pos hp
  rw [abs_of_pos hpos, det_fderivAngularToWavenumber, inverseJacobianDet_apply,
    fst_sq_add_snd_sq_angularToWavenumber, one_sub_sq_angularToWavenumber]
  rw [mem_openAngularDomain_iff] at hp
  have hsin : 0 < Real.sin p.1 :=
    Real.sin_pos_of_pos_of_lt_pi hp.1 (by linarith [hp.2.1, Real.pi_pos])
  have hcos : 0 < Real.cos p.1 :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hp.2.1⟩
  rw [sq_rpow_neg_half hsin, sq_rpow_neg_half hcos, mul_inv]

/-- The isotropic multipath angle distribution expressed in normalized wavenumber coordinates:
$p(\bar{k}_x, \bar{k}_y) = \frac{\sqrt{\bar{k}_x^2 + \bar{k}_y^2}}{2\pi}$. -/
noncomputable def wavenumberAngleDist (k : ℝ × ℝ) : ℝ :=
  Real.sqrt (k.1 ^ 2 + k.2 ^ 2) / (2 * Real.pi)

theorem wavenumberAngleDist_def (k : ℝ × ℝ) :
    wavenumberAngleDist k = Real.sqrt (k.1 ^ 2 + k.2 ^ 2) / (2 * Real.pi) := by
  rfl

@[simp, grind =]
theorem wavenumberAngleDist_apply (k : ℝ × ℝ) :
    wavenumberAngleDist k = Real.sqrt (k.1 ^ 2 + k.2 ^ 2) / (2 * Real.pi) := by
  rfl

/-- On the upper-hemisphere angular domain, `wavenumberAngleDist` composed with
`angularToWavenumber` recovers `isotropicAngleDist`. -/
theorem wavenumberAngleDist_comp_angularToWavenumber {p : ℝ × ℝ} (hp : p ∈ angularDomain) :
    wavenumberAngleDist (angularToWavenumber p) = isotropicAngleDist p := by
  rw [wavenumberAngleDist_apply, fst_sq_add_snd_sq_angularToWavenumber]
  rw [mem_angularDomain_iff] at hp
  have hsin : 0 ≤ Real.sin p.1 :=
    Real.sin_nonneg_of_nonneg_of_le_pi hp.1 (by linarith [hp.2.1, Real.pi_pos])
  rw [Real.sqrt_sq hsin, isotropicAngleDist_apply]

/-- The cosine-power antenna radiation pattern expressed in normalized wavenumber coordinates:
$G(\bar{k}_x, \bar{k}_y) = (1 - \bar{k}_x^2 - \bar{k}_y^2)^{m/2}$. -/
noncomputable def wavenumberDirectivityPattern (m : ℝ) (k : ℝ × ℝ) : ℝ :=
  (1 - k.1 ^ 2 - k.2 ^ 2) ^ (m / 2)

theorem wavenumberDirectivityPattern_def (m : ℝ) (k : ℝ × ℝ) :
    wavenumberDirectivityPattern m k = (1 - k.1 ^ 2 - k.2 ^ 2) ^ (m / 2) := by
  rfl

@[simp, grind =]
theorem wavenumberDirectivityPattern_apply (m : ℝ) (k : ℝ × ℝ) :
    wavenumberDirectivityPattern m k = (1 - k.1 ^ 2 - k.2 ^ 2) ^ (m / 2) := by
  rfl

/-- On the upper-hemisphere angular domain, `wavenumberDirectivityPattern m` composed with
`angularToWavenumber` recovers `cosineDirectivityPattern m`. -/
theorem wavenumberDirectivityPattern_comp_angularToWavenumber (m : ℝ) {p : ℝ × ℝ}
    (hp : p ∈ angularDomain) :
    wavenumberDirectivityPattern m (angularToWavenumber p) = cosineDirectivityPattern m p := by
  rw [wavenumberDirectivityPattern_apply, one_sub_sq_angularToWavenumber]
  rw [mem_angularDomain_iff] at hp
  have hcos : 0 ≤ Real.cos p.1 :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hp.2.1⟩
  rw [← Real.rpow_two, ← Real.rpow_mul hcos]
  ring_nf
  rfl

/-- The wavenumber-domain coupling integrand
$\frac{1}{2\pi}(1 - \bar{k}_x^2 - \bar{k}_y^2)^{(m-1)/2}$. -/
noncomputable def wavenumberCouplingIntegrand (m : ℝ) (k : ℝ × ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * (1 - k.1 ^ 2 - k.2 ^ 2) ^ ((m - 1) / 2)

theorem wavenumberCouplingIntegrand_def (m : ℝ) (k : ℝ × ℝ) :
    wavenumberCouplingIntegrand m k =
      (1 / (2 * Real.pi)) * (1 - k.1 ^ 2 - k.2 ^ 2) ^ ((m - 1) / 2) := by
  rfl

@[simp, grind =]
theorem wavenumberCouplingIntegrand_apply (m : ℝ) (k : ℝ × ℝ) :
    wavenumberCouplingIntegrand m k =
      (1 / (2 * Real.pi)) * (1 - k.1 ^ 2 - k.2 ^ 2) ^ ((m - 1) / 2) := by
  rfl

theorem wavenumberCouplingIntegrand_nonneg_of_mem_closedUnitDisk (m : ℝ) {k : ℝ × ℝ}
    (hk : k ∈ closedUnitDisk) :
    0 ≤ wavenumberCouplingIntegrand m k := by
  rw [wavenumberCouplingIntegrand_apply]
  rw [mem_closedUnitDisk_iff] at hk
  have hsub : 0 ≤ 1 - k.1 ^ 2 - k.2 ^ 2 := by linarith
  exact mul_nonneg (by positivity) (Real.rpow_nonneg hsub _)

/-- In the punctured open unit disk $0 < \bar{k}_x^2 + \bar{k}_y^2 < 1$, multiplying the
wavenumber-domain angle distribution, the wavenumber-domain directivity pattern, and the inverse
Jacobian determinant cancels the radial factor $(\bar{k}_x^2 + \bar{k}_y^2)^{1/2}$ and yields
`wavenumberCouplingIntegrand`. -/
theorem wavenumberAngleDist_mul_directivity_mul_jacobian (m : ℝ) {k : ℝ × ℝ}
    (hk_pos : 0 < k.1 ^ 2 + k.2 ^ 2) (hk_lt : k.1 ^ 2 + k.2 ^ 2 < 1) :
    wavenumberAngleDist k * wavenumberDirectivityPattern m k * inverseJacobianDet k =
      wavenumberCouplingIntegrand m k := by
  have hc_pos : 0 < 1 - k.1 ^ 2 - k.2 ^ 2 := by linarith
  rw [wavenumberAngleDist_apply, wavenumberDirectivityPattern_apply, inverseJacobianDet_apply,
    wavenumberCouplingIntegrand_apply, Real.sqrt_eq_rpow]
  have hr_cancel :
      (k.1 ^ 2 + k.2 ^ 2) ^ (1 / 2 : ℝ) * (k.1 ^ 2 + k.2 ^ 2) ^ (-(1 / 2 : ℝ)) = 1 := by
    rw [← Real.rpow_add hk_pos, add_neg_cancel, Real.rpow_zero]
  have hc_combine :
      (1 - k.1 ^ 2 - k.2 ^ 2) ^ (m / 2) * (1 - k.1 ^ 2 - k.2 ^ 2) ^ (-(1 / 2 : ℝ)) =
        (1 - k.1 ^ 2 - k.2 ^ 2) ^ ((m - 1) / 2) := by
    rw [← Real.rpow_add hc_pos]
    congr 1
    ring
  calc
    (k.1 ^ 2 + k.2 ^ 2) ^ (1 / 2 : ℝ) / (2 * Real.pi) *
        (1 - k.1 ^ 2 - k.2 ^ 2) ^ (m / 2) *
        ((k.1 ^ 2 + k.2 ^ 2) ^ (-(1 / 2 : ℝ)) * (1 - k.1 ^ 2 - k.2 ^ 2) ^ (-(1 / 2 : ℝ)))
      = (1 / (2 * Real.pi)) *
          ((k.1 ^ 2 + k.2 ^ 2) ^ (1 / 2 : ℝ) * (k.1 ^ 2 + k.2 ^ 2) ^ (-(1 / 2 : ℝ))) *
          ((1 - k.1 ^ 2 - k.2 ^ 2) ^ (m / 2) * (1 - k.1 ^ 2 - k.2 ^ 2) ^ (-(1 / 2 : ℝ))) := by
        ring
    _ = 1 / (2 * Real.pi) * (1 - k.1 ^ 2 - k.2 ^ 2) ^ ((m - 1) / 2) := by
        rw [hr_cancel, hc_combine, mul_one]

/-- On the open angular domain $(0, \pi/2) \times (0, 2\pi)$, pulling back
`wavenumberCouplingIntegrand` along `angularToWavenumber` weighted by the absolute Jacobian
determinant produces the angular integrand `isotropicAngleDist p * cosineDirectivityPattern m p`. -/
theorem abs_det_mul_wavenumberCouplingIntegrand_comp (m : ℝ) {p : ℝ × ℝ}
    (hp : p ∈ openAngularDomain) :
    |(fderivAngularToWavenumber p).det| *
        wavenumberCouplingIntegrand m (angularToWavenumber p) =
      isotropicAngleDist p * cosineDirectivityPattern m p := by
  have hpos := det_fderivAngularToWavenumber_pos hp
  rw [abs_of_pos hpos, det_fderivAngularToWavenumber, wavenumberCouplingIntegrand_apply,
    one_sub_sq_angularToWavenumber, isotropicAngleDist_apply, cosineDirectivityPattern_apply]
  rw [mem_openAngularDomain_iff] at hp
  have hcos : 0 < Real.cos p.1 :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hp.2.1⟩
  have hpow :
      Real.cos p.1 * (Real.cos p.1 ^ 2) ^ ((m - 1) / 2) = Real.cos p.1 ^ m := by
    calc
      Real.cos p.1 * (Real.cos p.1 ^ 2) ^ ((m - 1) / 2)
        = Real.cos p.1 ^ (1 : ℝ) *
            (Real.cos p.1 ^ (2 : ℝ)) ^ ((m - 1) / 2) := by
          rw [Real.rpow_one, Real.rpow_two]
      _ = Real.cos p.1 ^ (1 : ℝ) * Real.cos p.1 ^ ((2 : ℝ) * ((m - 1) / 2)) := by
          rw [← Real.rpow_mul (le_of_lt hcos)]
      _ = Real.cos p.1 ^ ((1 : ℝ) + (2 : ℝ) * ((m - 1) / 2)) := by
          rw [← Real.rpow_add hcos]
      _ = Real.cos p.1 ^ m := by
          congr 1
          ring
  calc
    Real.sin p.1 * Real.cos p.1 *
        (1 / (2 * Real.pi) * (Real.cos p.1 ^ 2) ^ ((m - 1) / 2))
      = (Real.sin p.1 / (2 * Real.pi)) *
          (Real.cos p.1 * (Real.cos p.1 ^ 2) ^ ((m - 1) / 2)) := by
        ring
    _ = Real.sin p.1 / (2 * Real.pi) * Real.cos p.1 ^ m := by
        rw [hpow]

/-! ### 3. Closed-Form Wavenumber Integral for Coupling Coefficients -/

/-- The wavenumber-domain coupling coefficient integral
$\frac{1}{2\pi} \iint_{K_T(m_x, m_y)} (1 - \bar{k}_x^2 - \bar{k}_y^2)^{(m-1)/2}
\,d\bar{k}_x\,d\bar{k}_y$. -/
noncomputable def wavenumberCouplingIntegral (m Lx Ly wavelength : ℝ) (idx : ℤ × ℤ) : ℝ :=
  (1 / (2 * Real.pi)) *
    ∫ k in wavenumberCell Lx Ly wavelength idx, (1 - k.1 ^ 2 - k.2 ^ 2) ^ ((m - 1) / 2)

theorem wavenumberCouplingIntegral_def (m Lx Ly wavelength : ℝ) (idx : ℤ × ℤ) :
    wavenumberCouplingIntegral m Lx Ly wavelength idx =
      (1 / (2 * Real.pi)) *
        ∫ k in wavenumberCell Lx Ly wavelength idx, (1 - k.1 ^ 2 - k.2 ^ 2) ^ ((m - 1) / 2) := by
  rfl

theorem wavenumberCouplingIntegral_eq_integral_integrand (m Lx Ly wavelength : ℝ)
    (idx : ℤ × ℤ) :
    wavenumberCouplingIntegral m Lx Ly wavelength idx =
      ∫ k in wavenumberCell Lx Ly wavelength idx, wavenumberCouplingIntegrand m k := by
  rw [wavenumberCouplingIntegral_def, ← integral_const_mul]
  rfl

theorem wavenumberCouplingIntegral_nonneg (m Lx Ly wavelength : ℝ) (idx : ℤ × ℤ) :
    0 ≤ wavenumberCouplingIntegral m Lx Ly wavelength idx := by
  rw [wavenumberCouplingIntegral_eq_integral_integrand]
  refine setIntegral_nonneg (measurableSet_wavenumberCell Lx Ly wavelength idx) (fun k hk => ?_)
  exact wavenumberCouplingIntegrand_nonneg_of_mem_closedUnitDisk m hk.2

/-- `angularToWavenumber` is injective on the open angular domain
$(0, \pi/2) \times (0, 2\pi)$. -/
theorem injOn_angularToWavenumber_openAngularDomain :
    Set.InjOn angularToWavenumber openAngularDomain := by
  intro p₁ hp₁ p₂ hp₂ h
  rw [mem_openAngularDomain_iff] at hp₁ hp₂
  have hsin₁ : 0 < Real.sin p₁.1 :=
    Real.sin_pos_of_pos_of_lt_pi hp₁.1 (by linarith [hp₁.2.1, Real.pi_pos])
  have hsin₂ : 0 < Real.sin p₂.1 :=
    Real.sin_pos_of_pos_of_lt_pi hp₂.1 (by linarith [hp₂.2.1, Real.pi_pos])
  have hsq : Real.sin p₁.1 ^ 2 = Real.sin p₂.1 ^ 2 := by
    rw [← fst_sq_add_snd_sq_angularToWavenumber p₁,
      ← fst_sq_add_snd_sq_angularToWavenumber p₂, h]
  have hsin_eq : Real.sin p₁.1 = Real.sin p₂.1 := by
    rw [← Real.sqrt_sq (le_of_lt hsin₁), ← Real.sqrt_sq (le_of_lt hsin₂), hsq]
  have hp₁_θ : p₁.1 = p₂.1 :=
    Real.injOn_sin
      ⟨by linarith [Real.pi_pos], le_of_lt hp₁.2.1⟩
      ⟨by linarith [Real.pi_pos], le_of_lt hp₂.2.1⟩
      hsin_eq
  have hfst := congr_arg Prod.fst h
  have hsnd := congr_arg Prod.snd h
  simp only [fst_angularToWavenumber, snd_angularToWavenumber, hp₁_θ] at hfst hsnd
  have hcos_φ : Real.cos p₁.2 = Real.cos p₂.2 := mul_left_cancel₀ hsin₂.ne' hfst
  have hsin_φ : Real.sin p₁.2 = Real.sin p₂.2 := mul_left_cancel₀ hsin₂.ne' hsnd
  have hcos_diff : Real.cos (p₁.2 - p₂.2) = 1 := by
    rw [Real.cos_sub, hcos_φ, hsin_φ, ← sq, ← sq, Real.cos_sq_add_sin_sq]
  have hsin_half_sq : Real.sin ((p₁.2 - p₂.2) / 2) ^ 2 = 0 := by
    have h1 : Real.cos (2 * ((p₁.2 - p₂.2) / 2)) = 1 := by
      convert hcos_diff using 2
      ring
    have h2 := Real.cos_two_mul ((p₁.2 - p₂.2) / 2)
    have h3 := Real.sin_sq ((p₁.2 - p₂.2) / 2)
    linarith
  have hsin_half : Real.sin ((p₁.2 - p₂.2) / 2) = 0 := sq_eq_zero_iff.mp hsin_half_sq
  have hhalf_zero : (p₁.2 - p₂.2) / 2 = 0 :=
    (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).mp hsin_half
  have hp₁_φ : p₁.2 = p₂.2 := by linarith
  exact Prod.ext hp₁_θ hp₁_φ

/-- The image of the upper-hemisphere angular domain $[0, \pi/2] \times [0, 2\pi]$ under
`angularToWavenumber` is the closed unit disk $\{\bar{k}_x^2 + \bar{k}_y^2 \le 1\}$. -/
theorem image_angularToWavenumber_angularDomain :
    angularToWavenumber '' angularDomain = closedUnitDisk := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨p, -, rfl⟩
    exact angularToWavenumber_mem_closedUnitDisk p
  · intro k hk
    rw [mem_closedUnitDisk_iff] at hk
    let r : ℝ := Real.sqrt (k.1 ^ 2 + k.2 ^ 2)
    have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
    have hr_le_one : r ≤ 1 := Real.sqrt_le_one.mpr hk
    let z : ℂ := (k.1 : ℂ) + (k.2 : ℂ) * Complex.I
    have hnorm : r = ‖z‖ := by
      dsimp [r, z]
      rw [Complex.norm_def, Complex.normSq_add_mul_I]
    let α : ℝ := Complex.arg z
    have hα_gt : -Real.pi < α := Complex.neg_pi_lt_arg z
    have hα_le : α ≤ Real.pi := Complex.arg_le_pi z
    let φ : ℝ := if 0 ≤ α then α else α + 2 * Real.pi
    have hφ_mem : 0 ≤ φ ∧ φ ≤ 2 * Real.pi := by
      dsimp [φ]
      split_ifs with hα
      · exact ⟨hα, by linarith [Real.pi_pos]⟩
      · exact ⟨by linarith, by linarith⟩
    have hcos_φ : Real.cos φ = Real.cos α := by
      dsimp [φ]
      split_ifs
      · rfl
      · exact Real.cos_add_two_pi α
    have hsin_φ : Real.sin φ = Real.sin α := by
      dsimp [φ]
      split_ifs
      · rfl
      · exact Real.sin_add_two_pi α
    let θ : ℝ := Real.arcsin r
    have hθ_nonneg : 0 ≤ θ := Real.arcsin_nonneg.mpr hr_nonneg
    have hθ_le : θ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two r
    have hsin_θ : Real.sin θ = r := Real.sin_arcsin (by linarith) hr_le_one
    refine ⟨(θ, φ), ?_, ?_⟩
    · rw [mem_angularDomain_iff]
      exact ⟨hθ_nonneg, hθ_le, hφ_mem.1, hφ_mem.2⟩
    · ext
      · simp [fst_angularToWavenumber, hsin_θ, hcos_φ, hnorm, α, z]
      · simp [snd_angularToWavenumber, hsin_θ, hsin_φ, hnorm, α, z]

private theorem volume_angularDomain_diff_openAngularDomain :
    volume (angularDomain \ openAngularDomain) = 0 := by
  have h1 : volume angularDomain =
      ENNReal.ofReal (Real.pi / 2 - 0) * ENNReal.ofReal (2 * Real.pi - 0) := by
    rw [angularDomain_def, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Icc, Real.volume_Icc]
  have h2 : volume openAngularDomain =
      ENNReal.ofReal (Real.pi / 2 - 0) * ENNReal.ofReal (2 * Real.pi - 0) := by
    rw [openAngularDomain_def, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Ioo, Real.volume_Ioo]
  rw [measure_sdiff openAngularDomain_subset_angularDomain
    measurableSet_openAngularDomain.nullMeasurableSet]
  · rw [h1, h2, tsub_self]
  · rw [h2]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

private theorem volume_image_angularDomain_diff_openAngularDomain :
    volume (angularToWavenumber '' (angularDomain \ openAngularDomain)) = 0 :=
  addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    differentiable_angularToWavenumber.differentiableOn
    volume_angularDomain_diff_openAngularDomain

/-- For any measurable region $K \subseteq \{\bar{k}_x^2 + \bar{k}_y^2 \le 1\}$, the integral of
`isotropicAngleDist x * cosineDirectivityPattern m x` over the angular preimage
`angularDomain ∩ angularToWavenumber ⁻¹' K` equals the integral of
`wavenumberCouplingIntegrand m` over $K$. -/
theorem integral_angularDomain_inter_preimage_eq (m : ℝ) {K : Set (ℝ × ℝ)}
    (hK_meas : MeasurableSet K) (hK_sub : K ⊆ closedUnitDisk) :
    ∫ x in angularDomain ∩ angularToWavenumber ⁻¹' K,
        isotropicAngleDist x * cosineDirectivityPattern m x =
      ∫ k in K, wavenumberCouplingIntegrand m k := by
  let Ω := angularDomain ∩ angularToWavenumber ⁻¹' K
  let Ω₀ := openAngularDomain ∩ angularToWavenumber ⁻¹' K
  have hΩ₀_meas : MeasurableSet Ω₀ :=
    measurableSet_openAngularDomain.inter (continuous_angularToWavenumber.measurable hK_meas)
  have hΩ₀_sub : Ω₀ ⊆ Ω :=
    Set.inter_subset_inter_left _ openAngularDomain_subset_angularDomain
  have hΩ_diff : Ω \ Ω₀ ⊆ angularDomain \ openAngularDomain := by
    intro x hx
    exact ⟨hx.1.1, fun hx₀ => hx.2 ⟨hx₀, hx.1.2⟩⟩
  have hΩ_ae : Ω₀ =ᵐ[volume] Ω := by
    rw [ae_eq_set]
    exact ⟨by simp [sdiff_eq_empty.mpr hΩ₀_sub],
      measure_mono_null hΩ_diff volume_angularDomain_diff_openAngularDomain⟩
  have himg_sub : angularToWavenumber '' Ω₀ ⊆ K :=
    Set.image_subset_iff.mpr Set.inter_subset_right
  have hK_diff : K \ (angularToWavenumber '' Ω₀) ⊆
      angularToWavenumber '' (angularDomain \ openAngularDomain) := by
    intro k hk
    have hk_disk : k ∈ angularToWavenumber '' angularDomain := by
      rw [image_angularToWavenumber_angularDomain]
      exact hK_sub hk.1
    rcases hk_disk with ⟨p, hp_ang, rfl⟩
    refine ⟨p, ⟨hp_ang, fun hp_open => ?_⟩, rfl⟩
    exact hk.2 ⟨p, ⟨hp_open, hk.1⟩, rfl⟩
  have hK_ae : angularToWavenumber '' Ω₀ =ᵐ[volume] K := by
    rw [ae_eq_set]
    exact ⟨by simp [sdiff_eq_empty.mpr himg_sub],
      measure_mono_null hK_diff volume_image_angularDomain_diff_openAngularDomain⟩
  calc
    ∫ x in Ω, isotropicAngleDist x * cosineDirectivityPattern m x
      = ∫ x in Ω₀, isotropicAngleDist x * cosineDirectivityPattern m x :=
        setIntegral_congr_set hΩ_ae.symm
    _ = ∫ x in Ω₀, |(fderivAngularToWavenumber x).det| •
          wavenumberCouplingIntegrand m (angularToWavenumber x) := by
        refine setIntegral_congr_fun hΩ₀_meas (fun x hx => ?_)
        rw [smul_eq_mul, abs_det_mul_wavenumberCouplingIntegrand_comp m hx.1]
    _ = ∫ k in angularToWavenumber '' Ω₀, wavenumberCouplingIntegrand m k :=
        (integral_image_eq_integral_abs_det_fderiv_smul volume hΩ₀_meas
          (fun x _ => (hasFDerivAt_angularToWavenumber x).hasFDerivWithinAt)
          (injOn_angularToWavenumber_openAngularDomain.mono Set.inter_subset_left)
          (wavenumberCouplingIntegrand m)).symm
    _ = ∫ k in K, wavenumberCouplingIntegrand m k :=
        setIntegral_congr_set hK_ae

/-- For antenna elements with cosine-power radiation pattern
$G(\theta_T, \phi_T) = \cos^m(\theta_T)$ in an isotropic upper-hemisphere Rayleigh fading
environment, the directivity-aware coupling coefficient $\sigma_T^2(m_x, m_y)$ equals the
wavenumber-domain integral
$\frac{1}{2\pi} \iint_{K_T(m_x, m_y)} (1 - \bar{k}_x^2 - \bar{k}_y^2)^{(m-1)/2}
\,d\bar{k}_x\,d\bar{k}_y$. -/
theorem directivityCouplingCoeff_eq_wavenumberCouplingIntegral
    (m Lx Ly wavelength : ℝ) (idx : ℤ × ℤ) :
    directivityCouplingCoeff isotropicAngleDist (cosineDirectivityPattern m)
      Lx Ly wavelength idx =
      wavenumberCouplingIntegral m Lx Ly wavelength idx := by
  rw [directivityCouplingCoeff_def, angularCell_def,
    wavenumberCouplingIntegral_eq_integral_integrand]
  exact integral_angularDomain_inter_preimage_eq m
    (measurableSet_wavenumberCell Lx Ly wavelength idx)
    (wavenumberCell_subset_closedUnitDisk Lx Ly wavelength idx)

/-- Integrated over the entire closed unit disk $\{\bar{k}_x^2 + \bar{k}_y^2 \le 1\}$, the
wavenumber coupling integrand evaluates in closed form to $\frac{1}{m + 1}$ for all $m \ge 0$. -/
theorem integral_closedUnitDisk_wavenumberCouplingIntegrand {m : ℝ} (hm : 0 ≤ m) :
    (1 / (2 * Real.pi)) *
        (∫ k in closedUnitDisk, (1 - k.1 ^ 2 - k.2 ^ 2) ^ ((m - 1) / 2)) =
      1 / (m + 1) := by
  have hm1 : 0 < m + 1 := by linarith
  have hpre : angularDomain ∩ angularToWavenumber ⁻¹' closedUnitDisk = angularDomain :=
    Set.inter_eq_self_of_subset_left (fun p _ => angularToWavenumber_mem_closedUnitDisk p)
  have hchg := integral_angularDomain_inter_preimage_eq m measurableSet_closedUnitDisk
    Set.Subset.rfl
  rw [hpre] at hchg
  have hint_eq : (1 / (2 * Real.pi)) *
      (∫ k in closedUnitDisk, (1 - k.1 ^ 2 - k.2 ^ 2) ^ ((m - 1) / 2)) =
      ∫ k in closedUnitDisk, wavenumberCouplingIntegrand m k := by
    rw [← integral_const_mul]
    rfl
  rw [hint_eq, ← hchg]
  have hrew : (fun x : ℝ × ℝ => isotropicAngleDist x * cosineDirectivityPattern m x) =
      (fun x : ℝ × ℝ => (Real.sin x.1 * Real.cos x.1 ^ m) * (1 / (2 * Real.pi))) := by
    ext x
    simp [isotropicAngleDist, cosineDirectivityPattern]
    ring
  rw [angularDomain_def, hrew, Measure.volume_eq_prod,
    setIntegral_prod_mul (fun θ : ℝ => Real.sin θ * Real.cos θ ^ m)
      (fun _ : ℝ => 1 / (2 * Real.pi)),
    integral_Icc_two_pi_inv_two_pi, mul_one,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by positivity)]
  let F : ℝ → ℝ := fun θ => -(Real.cos θ ^ (m + 1)) / (m + 1)
  have hderiv : ∀ θ ∈ Set.uIcc 0 (Real.pi / 2),
      HasDerivAt F (Real.sin θ * Real.cos θ ^ m) θ := by
    intro θ _
    have hd1 : HasDerivAt (fun x : ℝ => x ^ (m + 1))
        ((m + 1) * Real.cos θ ^ m) (Real.cos θ) := by
      simpa [add_sub_cancel_right] using
        (Real.hasDerivAt_rpow_const (p := m + 1) (x := Real.cos θ) (Or.inr (by linarith)))
    have hd2 : HasDerivAt (fun θ : ℝ => Real.cos θ ^ (m + 1))
        (((m + 1) * Real.cos θ ^ m) * (-Real.sin θ)) θ :=
      HasDerivAt.comp θ hd1 (Real.hasDerivAt_cos θ)
    have hd3 := (hd2.neg).div_const (m + 1)
    convert hd3 using 1
    field_simp [hm1.ne']
  have hcont : ContinuousOn (fun θ : ℝ => Real.sin θ * Real.cos θ ^ m)
      (Set.uIcc 0 (Real.pi / 2)) := by
    refine ContinuousOn.mul Real.continuous_sin.continuousOn ?_
    refine ContinuousOn.rpow_const Real.continuous_cos.continuousOn (fun θ _ => Or.inr hm)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  dsimp [F]
  rw [Real.cos_pi_div_two, Real.cos_zero, Real.zero_rpow hm1.ne', Real.one_rpow]
  ring

/-! ### 4. Explicit Bochner Integrability Guarantees for Theorem 1 ($m \ge 0$) -/

/-- For every directivity exponent $m \ge 0$, the angular-domain coupling integrand
$p(\theta_T, \phi_T) G(\theta_T, \phi_T) = \frac{\sin\theta_T}{2\pi} \cos^m\theta_T$ is
Bochner integrable on the upper-hemisphere angular domain $[0, \pi/2] \times [0, 2\pi]$. -/
theorem integrableOn_isotropic_mul_cosine_angularDomain {m : ℝ} (hm : 0 ≤ m) :
    IntegrableOn (fun x : ℝ × ℝ => isotropicAngleDist x * cosineDirectivityPattern m x)
      angularDomain := by
  rw [angularDomain_def]
  refine ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) ?_
  refine ContinuousOn.mul (by unfold isotropicAngleDist; fun_prop) ?_
  unfold cosineDirectivityPattern
  exact ContinuousOn.rpow_const (by fun_prop) (fun _ _ => Or.inr hm)

/-- For every $m \ge 0$, the angular-domain coupling integrand is Bochner integrable on every
angular grid cell $\Omega_T(m_x, m_y)$. -/
theorem integrableOn_isotropic_mul_cosine_angularCell {m : ℝ} (hm : 0 ≤ m)
    (Lx Ly wavelength : ℝ) (idx : ℤ × ℤ) :
    IntegrableOn (fun x : ℝ × ℝ => isotropicAngleDist x * cosineDirectivityPattern m x)
      (angularCell Lx Ly wavelength idx) :=
  (integrableOn_isotropic_mul_cosine_angularDomain hm).mono_set Set.inter_subset_left

/-- For every $m \ge 0$ and every measurable subset
$K \subseteq \{\bar{k}_x^2 + \bar{k}_y^2 \le 1\}$, the wavenumber-domain coupling integrand
$\frac{1}{2\pi}(1 - \bar{k}_x^2 - \bar{k}_y^2)^{(m-1)/2}$ is Bochner integrable on $K$ (including at
the integrable boundary singularity when $m = 0$). -/
theorem integrableOn_wavenumberCouplingIntegrand {m : ℝ} (hm : 0 ≤ m) {K : Set (ℝ × ℝ)}
    (hK_meas : MeasurableSet K) (hK_sub : K ⊆ closedUnitDisk) :
    IntegrableOn (wavenumberCouplingIntegrand m) K := by
  let Ω₀ := openAngularDomain ∩ angularToWavenumber ⁻¹' K
  have hΩ₀_meas : MeasurableSet Ω₀ :=
    measurableSet_openAngularDomain.inter (continuous_angularToWavenumber.measurable hK_meas)
  have himg_sub : angularToWavenumber '' Ω₀ ⊆ K :=
    Set.image_subset_iff.mpr Set.inter_subset_right
  have hK_diff : K \ (angularToWavenumber '' Ω₀) ⊆
      angularToWavenumber '' (angularDomain \ openAngularDomain) := by
    intro k hk
    have hk_disk : k ∈ angularToWavenumber '' angularDomain := by
      rw [image_angularToWavenumber_angularDomain]
      exact hK_sub hk.1
    rcases hk_disk with ⟨p, hp_ang, rfl⟩
    refine ⟨p, ⟨hp_ang, fun hp_open => ?_⟩, rfl⟩
    exact hk.2 ⟨p, ⟨hp_open, hk.1⟩, rfl⟩
  have hK_ae : angularToWavenumber '' Ω₀ =ᵐ[volume] K := by
    rw [ae_eq_set]
    exact ⟨by simp [sdiff_eq_empty.mpr himg_sub],
      measure_mono_null hK_diff volume_image_angularDomain_diff_openAngularDomain⟩
  rw [← integrableOn_congr_set_ae hK_ae]
  rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hΩ₀_meas
    (fun x _ => (hasFDerivAt_angularToWavenumber x).hasFDerivWithinAt)
    (injOn_angularToWavenumber_openAngularDomain.mono Set.inter_subset_left)]
  have hbase : IntegrableOn (fun x : ℝ × ℝ => isotropicAngleDist x * cosineDirectivityPattern m x)
      Ω₀ :=
    (integrableOn_isotropic_mul_cosine_angularDomain hm).mono_set
      (Set.inter_subset_left.trans openAngularDomain_subset_angularDomain)
  refine hbase.congr_fun (fun x hx => ?_) hΩ₀_meas
  rw [smul_eq_mul, abs_det_mul_wavenumberCouplingIntegrand_comp m hx.1]

/-- For every $m \ge 0$, the wavenumber-domain coupling integrand is Bochner integrable on every
normalized wavenumber cell $K_T(m_x, m_y)$. -/
theorem integrableOn_wavenumberCouplingIntegrand_cell {m : ℝ} (hm : 0 ≤ m)
    (Lx Ly wavelength : ℝ) (idx : ℤ × ℤ) :
    IntegrableOn (wavenumberCouplingIntegrand m) (wavenumberCell Lx Ly wavelength idx) :=
  integrableOn_wavenumberCouplingIntegrand hm
    (measurableSet_wavenumberCell Lx Ly wavelength idx)
    (wavenumberCell_subset_closedUnitDisk Lx Ly wavelength idx)

end Papers.arxiv_2412_14657
