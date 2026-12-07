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

public import Papers.arxiv_2412_14657.CouplingCoefficients

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Antenna Directivity Regimes and Aperture Scaling of Coupling Coefficients

This module formalizes Remark 1, Section III-B's uniqueness of uniform wavenumber coupling at
$m = 1$, and the aperture scaling properties of the coupling coefficients (Fig. 3 and Section IV)
from Shaohua Yue, Liang Liu, and Boya Di, *Directivity-Aware Degrees of Freedom Analysis for
Extremely Large-Scale MIMO* (`arXiv:2412.14657v2`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
at both the pointwise integrand level and the integrated coupling-coefficient level
$\sigma_T^2(m_x, m_y)$. Because the wavenumber grid cell $K_T(m_x, m_y)$ in Eq. (13) is the
half-shifted box $[m_x \lambda / L_x, (m_x + 1)\lambda / L_x] \times
[m_y \lambda / L_y, (m_y + 1)\lambda / L_y] \cap \{\bar{k}_x^2 + \bar{k}_y^2 \le 1\}$, axis
reflections send $(m_x, m_y)$ to $(-m_x - 1, m_y)$ and $(m_x, -m_y - 1)$, and the four central
cells $(0, 0), (-1, 0), (0, -1), (-1, -1)$ share the identical coupling value.

## Main declarations

* `wavenumberCouplingIntegrand_const_iff_eq_one`: constant integrand on the open unit disk iff
  $m = 1$ ($G(\theta, \phi) = \cos\theta$).
* `wavenumberCouplingIntegral_one_eq_of_subset`, `wavenumberCouplingIntegral_one_le`: uniform
  closed form $\lambda^2 / (2\pi L_x L_y)$ on interior cells and upper bound on all cells ($m = 1$).
* `wavenumberCouplingIntegral_reflect_fst`, `wavenumberCouplingIntegral_reflect_snd`,
  `wavenumberCouplingIntegral_fold_nonneg`, `wavenumberCouplingIntegral_central_eq`: axis
  reflection symmetries and equality of the four central cells.
* `wavenumberCouplingIntegral_anti_nonneg_of_one_lt`,
  `wavenumberCouplingIntegral_le_origin_of_one_lt`,
  `wavenumberCouplingIntegral_lt_origin_of_one_lt`,
  `wavenumberCouplingIntegral_eq_origin_iff_of_one_lt`: for $m > 1$, radial decay on all cells
  (including partial boundary cells) and exact global peak at the four central cells.
* `wavenumberCouplingIntegral_mono_nonneg_of_lt_one`,
  `wavenumberCouplingIntegral_strictMono_nonneg_of_lt_one`,
  `wavenumberCouplingIntegral_zero_mono_nonneg`, `wavenumberCouplingIntegral_zero_origin_le`,
  `wavenumberCouplingIntegral_zero_origin_lt`: for $0 \le m < 1$ and $m = 0$, bowl-shaped growth
  on interior cells and strict minimum at the central cells.
* `wavenumberCouplingIntegral_origin_antitone`,
  `wavenumberCouplingIntegral_one_origin_strictAnti`: aperture scaling antitonicity.

## Source correspondence

* Remark 1, Figure 2, and Section III-B uniqueness of
  uniform coupling, `main_final_v0.tex` (`arXiv:2412.14657v2`),
  lines 228–280; Section IV aperture scaling.
-/

public section

namespace Papers.arxiv_2412_14657

open Real Set MeasureTheory
open scoped Real ENNReal

/-! ### 1. Pointwise Directivity Regimes and Uniqueness of $m = 1$ -/

/-- At the origin $\bar{k} = (0, 0)$, the wavenumber coupling integrand equals $\frac{1}{2\pi}$
for every directivity exponent $m \in \mathbb{R}$. -/
theorem wavenumberCouplingIntegrand_origin (m : ℝ) :
    wavenumberCouplingIntegrand m (0, 0) = 1 / (2 * Real.pi) := by
  simp [wavenumberCouplingIntegrand_apply]

/-- When $m = 1$ (cosine directivity $G(\theta_T, \phi_T) = \cos\theta_T$), the wavenumber coupling
integrand is identically the constant $\frac{1}{2\pi}$. -/
theorem wavenumberCouplingIntegrand_one (k : ℝ × ℝ) :
    wavenumberCouplingIntegrand 1 k = 1 / (2 * Real.pi) := by
  simp [wavenumberCouplingIntegrand_apply]

/-- The wavenumber coupling integrand is constant on the open unit disk if and only if $m = 1$,
corresponding to $G(\theta_T, \phi_T) = \cos\theta_T$. -/
theorem wavenumberCouplingIntegrand_const_iff_eq_one (m : ℝ) :
    (∀ p ∈ openUnitDisk,
      wavenumberCouplingIntegrand m p = wavenumberCouplingIntegrand m (0, 0)) ↔ m = 1 := by
  constructor
  · intro hconst
    have heq := hconst ((1 / 2 : ℝ), (0 : ℝ)) (by rw [mem_openUnitDisk_iff]; norm_num)
    rw [wavenumberCouplingIntegrand_apply, wavenumberCouplingIntegrand_origin] at heq
    have hpow : (3 / 4 : ℝ) ^ ((m - 1) / 2) = (3 / 4 : ℝ) ^ (0 : ℝ) := by
      have h1 : (1 / (2 * Real.pi)) * (3 / 4 : ℝ) ^ ((m - 1) / 2) =
          (1 / (2 * Real.pi)) * 1 := by
        convert heq using 1 <;> norm_num
      simpa using mul_left_cancel₀ (by positivity : (1 / (2 * Real.pi) : ℝ) ≠ 0) h1
    have hexp : (m - 1) / 2 = 0 := (Real.rpow_right_inj (by norm_num) (by norm_num)).mp hpow
    linarith
  · rintro rfl p _
    rw [wavenumberCouplingIntegrand_one, wavenumberCouplingIntegrand_origin]

/-- When $m < 1$, the wavenumber coupling integrand is strictly increasing with respect to the
squared wavenumber radius $\bar{k}_x^2 + \bar{k}_y^2$ on the open unit disk. -/
theorem wavenumberCouplingIntegrand_strictMono_radius_of_lt_one {m : ℝ} (hm : m < 1)
    {k₁ k₂ : ℝ × ℝ} (hk₂ : k₂ ∈ openUnitDisk)
    (hr : k₁.1 ^ 2 + k₁.2 ^ 2 < k₂.1 ^ 2 + k₂.2 ^ 2) :
    wavenumberCouplingIntegrand m k₁ < wavenumberCouplingIntegrand m k₂ := by
  rw [mem_openUnitDisk_iff] at hk₂
  rw [wavenumberCouplingIntegrand_apply, wavenumberCouplingIntegrand_apply]
  exact mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow_of_neg (by linarith) (by linarith) (by linarith)) (by positivity)

/-- When $m < 1$, the wavenumber coupling integrand is monotonically nondecreasing with respect to
the squared wavenumber radius on the open unit disk. -/
theorem wavenumberCouplingIntegrand_mono_radius_of_lt_one {m : ℝ} (hm : m < 1)
    {k₁ k₂ : ℝ × ℝ} (hk₂ : k₂ ∈ openUnitDisk)
    (hr : k₁.1 ^ 2 + k₁.2 ^ 2 ≤ k₂.1 ^ 2 + k₂.2 ^ 2) :
    wavenumberCouplingIntegrand m k₁ ≤ wavenumberCouplingIntegrand m k₂ := by
  rcases eq_or_lt_of_le hr with heq | hlt
  · rw [wavenumberCouplingIntegrand_apply, wavenumberCouplingIntegrand_apply,
      show 1 - k₁.1 ^ 2 - k₁.2 ^ 2 = 1 - k₂.1 ^ 2 - k₂.2 ^ 2 by linarith]
  · exact le_of_lt (wavenumberCouplingIntegrand_strictMono_radius_of_lt_one hm hk₂ hlt)

/-- When $m = 0$ (omnidirectional element $G = 1$), the wavenumber coupling integrand
$\frac{1}{2\pi}(1 - \bar{k}_x^2 - \bar{k}_y^2)^{-1/2}$ is strictly increasing with respect to the
squared wavenumber radius $\bar{k}_x^2 + \bar{k}_y^2$ on the open unit disk. -/
theorem wavenumberCouplingIntegrand_zero_strictMono_radius {k₁ k₂ : ℝ × ℝ}
    (hk₂ : k₂ ∈ openUnitDisk) (hr : k₁.1 ^ 2 + k₁.2 ^ 2 < k₂.1 ^ 2 + k₂.2 ^ 2) :
    wavenumberCouplingIntegrand 0 k₁ < wavenumberCouplingIntegrand 0 k₂ :=
  wavenumberCouplingIntegrand_strictMono_radius_of_lt_one (by norm_num) hk₂ hr

/-- When $m = 0$, the wavenumber coupling integrand is monotonically nondecreasing with respect to
the squared wavenumber radius on the open unit disk. -/
theorem wavenumberCouplingIntegrand_zero_mono_radius {k₁ k₂ : ℝ × ℝ}
    (hk₂ : k₂ ∈ openUnitDisk) (hr : k₁.1 ^ 2 + k₁.2 ^ 2 ≤ k₂.1 ^ 2 + k₂.2 ^ 2) :
    wavenumberCouplingIntegrand 0 k₁ ≤ wavenumberCouplingIntegrand 0 k₂ :=
  wavenumberCouplingIntegrand_mono_radius_of_lt_one (by norm_num) hk₂ hr

/-- For $m = 0$, the bowl-shaped coupling integrand attains its minimum over the open unit disk at
the origin $\bar{k} = (0, 0)$. -/
theorem wavenumberCouplingIntegrand_zero_origin_le {k : ℝ × ℝ} (hk : k ∈ openUnitDisk) :
    wavenumberCouplingIntegrand 0 (0, 0) ≤ wavenumberCouplingIntegrand 0 k :=
  wavenumberCouplingIntegrand_zero_mono_radius hk
    (by simpa using add_nonneg (sq_nonneg k.1) (sq_nonneg k.2))

/-- When $m > 1$, the wavenumber coupling integrand
$\frac{1}{2\pi}(1 - \bar{k}_x^2 - \bar{k}_y^2)^{(m-1)/2}$ is strictly decreasing with respect to
the squared wavenumber radius $\bar{k}_x^2 + \bar{k}_y^2$ on the closed unit disk. -/
theorem wavenumberCouplingIntegrand_strictAnti_radius_of_one_lt {m : ℝ} (hm : 1 < m)
    {k₁ k₂ : ℝ × ℝ} (hk₂ : k₂ ∈ closedUnitDisk)
    (hr : k₁.1 ^ 2 + k₁.2 ^ 2 < k₂.1 ^ 2 + k₂.2 ^ 2) :
    wavenumberCouplingIntegrand m k₂ < wavenumberCouplingIntegrand m k₁ := by
  rw [mem_closedUnitDisk_iff] at hk₂
  rw [wavenumberCouplingIntegrand_apply, wavenumberCouplingIntegrand_apply]
  exact mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow (by linarith) (by linarith) (by linarith)) (by positivity)

/-- When $m > 1$, the wavenumber coupling integrand is monotonically nonincreasing with respect to
the squared wavenumber radius on the closed unit disk. -/
theorem wavenumberCouplingIntegrand_anti_radius_of_one_lt {m : ℝ} (hm : 1 < m)
    {k₁ k₂ : ℝ × ℝ} (hk₂ : k₂ ∈ closedUnitDisk)
    (hr : k₁.1 ^ 2 + k₁.2 ^ 2 ≤ k₂.1 ^ 2 + k₂.2 ^ 2) :
    wavenumberCouplingIntegrand m k₂ ≤ wavenumberCouplingIntegrand m k₁ := by
  rcases eq_or_lt_of_le hr with heq | hlt
  · rw [wavenumberCouplingIntegrand_apply, wavenumberCouplingIntegrand_apply,
      show 1 - k₂.1 ^ 2 - k₂.2 ^ 2 = 1 - k₁.1 ^ 2 - k₁.2 ^ 2 by linarith]
  · exact le_of_lt (wavenumberCouplingIntegrand_strictAnti_radius_of_one_lt hm hk₂ hlt)

/-- When $m > 1$, the wavenumber coupling integrand attains its global maximum over the closed unit
disk at the center $\bar{k} = (0, 0)$. -/
theorem wavenumberCouplingIntegrand_le_origin_of_one_lt {m : ℝ} (hm : 1 < m)
    {k : ℝ × ℝ} (hk : k ∈ closedUnitDisk) :
    wavenumberCouplingIntegrand m k ≤ wavenumberCouplingIntegrand m (0, 0) :=
  wavenumberCouplingIntegrand_anti_radius_of_one_lt hm hk
    (by simpa using add_nonneg (sq_nonneg k.1) (sq_nonneg k.2))

/-- When $m > 1$, the center $\bar{k} = (0, 0)$ is the unique maximizer of the wavenumber coupling
integrand on the closed unit disk. -/
theorem wavenumberCouplingIntegrand_eq_origin_iff_of_one_lt {m : ℝ} (hm : 1 < m)
    {k : ℝ × ℝ} (hk : k ∈ closedUnitDisk) :
    wavenumberCouplingIntegrand m k = wavenumberCouplingIntegrand m (0, 0) ↔ k = (0, 0) := by
  constructor
  · intro heq; by_contra hne
    have hpos : 0 < k.1 ^ 2 + k.2 ^ 2 := by
      rcases ne_or_eq k.1 0 with hk1 | hk1
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hk1) (sq_nonneg k.2)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg k.1)
          (sq_pos_of_ne_zero (fun hk2 => hne (Prod.ext hk1 hk2)))
    linarith [wavenumberCouplingIntegrand_strictAnti_radius_of_one_lt hm (k₁ := (0, 0)) hk
      (by simpa using hpos)]
  · rintro rfl; rfl

/-! ### 2. Uniform Regime ($m = 1$) Coupling Integral Closed Form and Bound -/

private theorem volume_toReal_wavenumberCellRect {Lx Ly wavelength : ℝ} (idx : ℤ × ℤ)
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hw : 0 ≤ wavelength) :
    volume.real (wavenumberCellRect Lx Ly wavelength idx) = wavelength ^ 2 / (Lx * Ly) := by
  have hdx : ((idx.1 : ℝ) + 1) * wavelength / Lx - (idx.1 : ℝ) * wavelength / Lx =
      wavelength / Lx := by ring
  have hdy : ((idx.2 : ℝ) + 1) * wavelength / Ly - (idx.2 : ℝ) * wavelength / Ly =
      wavelength / Ly := by ring
  rw [Measure.real, wavenumberCellRect_def, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Icc, Real.volume_Icc, hdx, hdy, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (div_nonneg hw hLx.le), ENNReal.toReal_ofReal (div_nonneg hw hLy.le)]
  ring

/-- When $m = 1$, for every mode index $(m_x, m_y)$ whose rectangular grid cell lies inside the
closed unit disk $\bar{k}_x^2 + \bar{k}_y^2 \le 1$, the coupling coefficient equals
$\frac{\lambda^2}{2\pi L_{T,x} L_{T,y}}$. -/
theorem wavenumberCouplingIntegral_one_eq_of_subset
    {Lx Ly wavelength : ℝ} {idx : ℤ × ℤ}
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hw : 0 ≤ wavelength)
    (hsub : wavenumberCellRect Lx Ly wavelength idx ⊆ closedUnitDisk) :
    wavenumberCouplingIntegral 1 Lx Ly wavelength idx =
      wavelength ^ 2 / (2 * Real.pi * Lx * Ly) := by
  rw [wavenumberCouplingIntegral_eq_integral_integrand,
    wavenumberCell_eq_wavenumberCellRect_of_subset hsub]
  simp only [wavenumberCouplingIntegrand_one, setIntegral_const, smul_eq_mul,
    volume_toReal_wavenumberCellRect idx hLx hLy hw]
  ring

/-- When $m = 1$, for every mode index $(m_x, m_y)$ (including boundary cells intersecting the unit
circle $\bar{k}_x^2 + \bar{k}_y^2 = 1$), the coupling coefficient is bounded above by
$\frac{\lambda^2}{2\pi L_{T,x} L_{T,y}}$. -/
theorem wavenumberCouplingIntegral_one_le
    {Lx Ly wavelength : ℝ} (idx : ℤ × ℤ)
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hw : 0 ≤ wavelength) :
    wavenumberCouplingIntegral 1 Lx Ly wavelength idx ≤
      wavelength ^ 2 / (2 * Real.pi * Lx * Ly) := by
  rw [wavenumberCouplingIntegral_eq_integral_integrand]
  simp only [wavenumberCouplingIntegrand_one, setIntegral_const, smul_eq_mul]
  have hvol : volume.real (wavenumberCell Lx Ly wavelength idx) ≤
      volume.real (wavenumberCellRect Lx Ly wavelength idx) := by
    refine ENNReal.toReal_mono ?_ (measure_mono (wavenumberCell_subset_wavenumberCellRect _ _ _ _))
    rw [wavenumberCellRect_def, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Icc, Real.volume_Icc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  rw [volume_toReal_wavenumberCellRect idx hLx hLy hw] at hvol
  calc
    volume.real (wavenumberCell Lx Ly wavelength idx) * (1 / (2 * Real.pi))
      ≤ (wavelength ^ 2 / (Lx * Ly)) * (1 / (2 * Real.pi)) :=
        mul_le_mul_of_nonneg_right hvol (by positivity)
    _ = wavelength ^ 2 / (2 * Real.pi * Lx * Ly) := by ring

/-! ### 3. Axis Reflection Symmetries and Central Cells -/

private noncomputable def reflectFstEquiv : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
  MeasurableEquiv.prodCongr (MeasurableEquiv.neg ℝ) (MeasurableEquiv.refl ℝ)

private noncomputable def reflectSndEquiv : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
  MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.neg ℝ)

private theorem reflectFstEquiv_apply (p : ℝ × ℝ) : reflectFstEquiv p = (-p.1, p.2) := rfl

private theorem reflectSndEquiv_apply (p : ℝ × ℝ) : reflectSndEquiv p = (p.1, -p.2) := rfl

private theorem preimage_reflectFst_wavenumberCellRect (Lx Ly wavelength : ℝ) (mx my : ℤ) :
    reflectFstEquiv ⁻¹' wavenumberCellRect Lx Ly wavelength (mx, my) =
      wavenumberCellRect Lx Ly wavelength (-mx - 1, my) := by
  ext ⟨x, y⟩
  simp only [Set.mem_preimage, reflectFstEquiv_apply, mem_wavenumberCellRect_iff,
    Int.cast_sub, Int.cast_neg, Int.cast_one]
  rw [show (-(mx : ℝ) - 1) * wavelength / Lx = -(((mx : ℝ) + 1) * wavelength / Lx) by ring,
    show (-(mx : ℝ) - 1 + 1) * wavelength / Lx = -((mx : ℝ) * wavelength / Lx) by ring]
  constructor <;> rintro ⟨hx1, hx2, hy1, hy2⟩ <;> exact ⟨by linarith, by linarith, hy1, hy2⟩

private theorem preimage_reflectSnd_wavenumberCellRect (Lx Ly wavelength : ℝ) (mx my : ℤ) :
    reflectSndEquiv ⁻¹' wavenumberCellRect Lx Ly wavelength (mx, my) =
      wavenumberCellRect Lx Ly wavelength (mx, -my - 1) := by
  ext ⟨x, y⟩
  simp only [Set.mem_preimage, reflectSndEquiv_apply, mem_wavenumberCellRect_iff,
    Int.cast_sub, Int.cast_neg, Int.cast_one]
  rw [show (-(my : ℝ) - 1) * wavelength / Ly = -(((my : ℝ) + 1) * wavelength / Ly) by ring,
    show (-(my : ℝ) - 1 + 1) * wavelength / Ly = -((my : ℝ) * wavelength / Ly) by ring]
  constructor <;> rintro ⟨hx1, hx2, hy1, hy2⟩ <;> exact ⟨hx1, hx2, by linarith, by linarith⟩

private theorem preimage_reflectFst_closedUnitDisk :
    reflectFstEquiv ⁻¹' closedUnitDisk = closedUnitDisk := by
  ext ⟨x, y⟩; simp [reflectFstEquiv_apply, mem_closedUnitDisk_iff]

private theorem preimage_reflectSnd_closedUnitDisk :
    reflectSndEquiv ⁻¹' closedUnitDisk = closedUnitDisk := by
  ext ⟨x, y⟩; simp [reflectSndEquiv_apply, mem_closedUnitDisk_iff]

/-- Reflecting across the vertical axis $\bar{k}_x \mapsto -\bar{k}_x$ maps cell $(m_x, m_y)$ onto
cell $(-m_x - 1, m_y)$ and preserves the wavenumber coupling integral. -/
theorem wavenumberCouplingIntegral_reflect_fst (m Lx Ly wavelength : ℝ) (mx my : ℤ) :
    wavenumberCouplingIntegral m Lx Ly wavelength (-mx - 1, my) =
      wavenumberCouplingIntegral m Lx Ly wavelength (mx, my) := by
  rw [wavenumberCouplingIntegral_eq_integral_integrand,
    wavenumberCouplingIntegral_eq_integral_integrand]
  have hmp : MeasurePreserving reflectFstEquiv volume volume := by
    rw [Measure.volume_eq_prod]
    exact (Measure.measurePreserving_neg volume).prod (MeasurePreserving.id volume)
  have hpre : reflectFstEquiv ⁻¹' wavenumberCell Lx Ly wavelength (mx, my) =
      wavenumberCell Lx Ly wavelength (-mx - 1, my) := by
    rw [wavenumberCell_def, wavenumberCell_def, Set.preimage_inter,
      preimage_reflectFst_wavenumberCellRect, preimage_reflectFst_closedUnitDisk]
  have hchg := hmp.setIntegral_preimage_emb reflectFstEquiv.measurableEmbedding
    (wavenumberCouplingIntegrand m) (wavenumberCell Lx Ly wavelength (mx, my))
  rw [hpre] at hchg; rw [← hchg]
  exact setIntegral_congr_fun (measurableSet_wavenumberCell Lx Ly wavelength (-mx - 1, my))
    (fun ⟨x, y⟩ _ => by simp [wavenumberCouplingIntegrand_apply, reflectFstEquiv_apply])

/-- Reflecting across the horizontal axis $\bar{k}_y \mapsto -\bar{k}_y$ maps cell $(m_x, m_y)$
onto cell $(m_x, -m_y - 1)$ and preserves the wavenumber coupling integral. -/
theorem wavenumberCouplingIntegral_reflect_snd (m Lx Ly wavelength : ℝ) (mx my : ℤ) :
    wavenumberCouplingIntegral m Lx Ly wavelength (mx, -my - 1) =
      wavenumberCouplingIntegral m Lx Ly wavelength (mx, my) := by
  rw [wavenumberCouplingIntegral_eq_integral_integrand,
    wavenumberCouplingIntegral_eq_integral_integrand]
  have hmp : MeasurePreserving reflectSndEquiv volume volume := by
    rw [Measure.volume_eq_prod]
    exact (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)
  have hpre : reflectSndEquiv ⁻¹' wavenumberCell Lx Ly wavelength (mx, my) =
      wavenumberCell Lx Ly wavelength (mx, -my - 1) := by
    rw [wavenumberCell_def, wavenumberCell_def, Set.preimage_inter,
      preimage_reflectSnd_wavenumberCellRect, preimage_reflectSnd_closedUnitDisk]
  have hchg := hmp.setIntegral_preimage_emb reflectSndEquiv.measurableEmbedding
    (wavenumberCouplingIntegrand m) (wavenumberCell Lx Ly wavelength (mx, my))
  rw [hpre] at hchg; rw [← hchg]
  exact setIntegral_congr_fun (measurableSet_wavenumberCell Lx Ly wavelength (mx, -my - 1))
    (fun ⟨x, y⟩ _ => by simp [wavenumberCouplingIntegrand_apply, reflectSndEquiv_apply])

/-- Folding any integer cell index $(m_x, m_y) \in \mathbb{Z}^2$ into the first quadrant
$(\max(m_x, -m_x - 1), \max(m_y, -m_y - 1)) \in \mathbb{Z}_{\ge 0}^2$ preserves the wavenumber
coupling integral. -/
theorem wavenumberCouplingIntegral_fold_nonneg (m Lx Ly wavelength : ℝ) (mx my : ℤ) :
    wavenumberCouplingIntegral m Lx Ly wavelength (max mx (-mx - 1), max my (-my - 1)) =
      wavenumberCouplingIntegral m Lx Ly wavelength (mx, my) := by
  have h1 : wavenumberCouplingIntegral m Lx Ly wavelength (max mx (-mx - 1), my) =
      wavenumberCouplingIntegral m Lx Ly wavelength (mx, my) := by
    by_cases hx : 0 ≤ mx
    · rw [show max mx (-mx - 1) = mx from max_eq_left (by omega)]
    · rw [show max mx (-mx - 1) = -mx - 1 from max_eq_right (by omega)]
      exact wavenumberCouplingIntegral_reflect_fst m Lx Ly wavelength mx my
  by_cases hy : 0 ≤ my
  · rw [show max my (-my - 1) = my from max_eq_left (by omega)]; exact h1
  · rw [show max my (-my - 1) = -my - 1 from max_eq_right (by omega)]
    exact (wavenumberCouplingIntegral_reflect_snd m Lx Ly wavelength _ my).trans h1

/-- All four central wavenumber cells $(0, 0)$, $(-1, 0)$, $(0, -1)$, and $(-1, -1)$ adjacent to
the origin have the exact same coupling integral for every $m \in \mathbb{R}$. -/
theorem wavenumberCouplingIntegral_central_eq (m Lx Ly wavelength : ℝ) {idx : ℤ × ℤ}
    (hx : idx.1 = 0 ∨ idx.1 = -1) (hy : idx.2 = 0 ∨ idx.2 = -1) :
    wavenumberCouplingIntegral m Lx Ly wavelength idx =
      wavenumberCouplingIntegral m Lx Ly wavelength (0, 0) := by
  rw [← wavenumberCouplingIntegral_fold_nonneg m Lx Ly wavelength idx.1 idx.2,
    show max idx.1 (-idx.1 - 1) = 0 by omega, show max idx.2 (-idx.2 - 1) = 0 by omega]

/-! ### 4. Integral-Level Remark 1 for $m > 1$ (Radial Decay and Center Peak) -/

private noncomputable def cellShiftVec (Lx Ly wavelength : ℝ) (mx₁ mx₂ my₁ my₂ : ℤ) : ℝ × ℝ :=
  (((mx₂ - mx₁ : ℤ) : ℝ) * (wavelength / Lx), ((my₂ - my₁ : ℤ) : ℝ) * (wavelength / Ly))

private theorem setIntegral_lt_of_pos_box {f g : ℝ × ℝ → ℝ} {S B : Set (ℝ × ℝ)}
    (hS : MeasurableSet S) (hB : MeasurableSet B) (hsub : B ⊆ S) (hvol : 0 < volume B)
    (hf : IntegrableOn f S) (hg : IntegrableOn g S)
    (hle : ∀ p ∈ S, g p ≤ f p) (hlt : ∀ p ∈ B, g p < f p) :
    ∫ p in S, g p < ∫ p in S, f p := by
  have hint_diff : IntegrableOn (fun p => f p - g p) S := hf.sub hg
  have hpos_B : 0 < ∫ p in B, (f p - g p) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem hB (fun p hp => sub_nonneg.mpr (le_of_lt (hlt p hp))))
      (hint_diff.mono_set hsub)]
    exact lt_of_lt_of_le hvol
      (measure_mono (fun p hp => ⟨ne_of_gt (sub_pos.mpr (hlt p hp)), hp⟩))
  have hle_S : ∫ p in B, (f p - g p) ≤ ∫ p in S, (f p - g p) :=
    setIntegral_mono_set hint_diff
      (ae_restrict_of_forall_mem hS (fun p hp => sub_nonneg.mpr (hle p hp))) hsub.eventuallySubset
  rw [integral_sub hf hg] at hle_S
  linarith

private theorem fold_nonneg_ne_zero {idx : ℤ × ℤ}
    (hnc : ¬ ((idx.1 = 0 ∨ idx.1 = -1) ∧ (idx.2 = 0 ∨ idx.2 = -1))) :
    (max idx.1 (-idx.1 - 1), max idx.2 (-idx.2 - 1)) ≠ (0, 0) := by
  intro heq
  have hx : max idx.1 (-idx.1 - 1) = 0 := congr_arg Prod.fst heq
  have hy : max idx.2 (-idx.2 - 1) = 0 := congr_arg Prod.snd heq
  exact hnc ⟨by omega, by omega⟩

private theorem preimage_addRight_wavenumberCellRect {Lx Ly wavelength : ℝ}
    {mx₁ mx₂ my₁ my₂ : ℤ} :
    MeasurableEquiv.addRight (cellShiftVec Lx Ly wavelength mx₁ mx₂ my₁ my₂) ⁻¹'
        wavenumberCellRect Lx Ly wavelength (mx₂, my₂) =
      wavenumberCellRect Lx Ly wavelength (mx₁, my₁) := by
  ext ⟨x, y⟩
  simp only [Set.mem_preimage, mem_wavenumberCellRect_iff, MeasurableEquiv.coe_addRight,
    cellShiftVec, Prod.mk_add_mk, Int.cast_sub]
  rw [show (mx₂ : ℝ) * wavelength / Lx =
      (mx₁ : ℝ) * wavelength / Lx + ((mx₂ : ℝ) - (mx₁ : ℝ)) * (wavelength / Lx) by ring,
    show ((mx₂ : ℝ) + 1) * wavelength / Lx =
      ((mx₁ : ℝ) + 1) * wavelength / Lx + ((mx₂ : ℝ) - (mx₁ : ℝ)) * (wavelength / Lx) by ring,
    show (my₂ : ℝ) * wavelength / Ly =
      (my₁ : ℝ) * wavelength / Ly + ((my₂ : ℝ) - (my₁ : ℝ)) * (wavelength / Ly) by ring,
    show ((my₂ : ℝ) + 1) * wavelength / Ly =
      ((my₁ : ℝ) + 1) * wavelength / Ly + ((my₂ : ℝ) - (my₁ : ℝ)) * (wavelength / Ly) by ring]
  constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;>
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem sq_radius_lt_of_cellShift {Lx Ly wavelength : ℝ}
    {mx₁ mx₂ my₁ my₂ : ℤ} (hLx : 0 < Lx) (hLy : 0 < Ly) (hw : 0 < wavelength)
    (hmx₁ : 0 ≤ mx₁) (hmx : mx₁ ≤ mx₂) (hmy₁ : 0 ≤ my₁) (hmy : my₁ ≤ my₂)
    (hne : (mx₁, my₁) ≠ (mx₂, my₂))
    {p : ℝ × ℝ} (hp : p ∈ wavenumberCellRect Lx Ly wavelength (mx₁, my₁)) :
    p.1 ^ 2 + p.2 ^ 2 <
      (p + cellShiftVec Lx Ly wavelength mx₁ mx₂ my₁ my₂).1 ^ 2 +
        (p + cellShiftVec Lx Ly wavelength mx₁ mx₂ my₁ my₂).2 ^ 2 := by
  rw [mem_wavenumberCellRect_iff] at hp
  have hp1 : 0 ≤ p.1 := le_trans (by positivity) hp.1
  have hp2 : 0 ≤ p.2 := le_trans (by positivity) hp.2.2.1
  have hdx : 0 ≤ (cellShiftVec Lx Ly wavelength mx₁ mx₂ my₁ my₂).1 :=
    mul_nonneg (by exact_mod_cast Int.sub_nonneg.mpr hmx) (by positivity)
  have hdy : 0 ≤ (cellShiftVec Lx Ly wavelength mx₁ mx₂ my₁ my₂).2 :=
    mul_nonneg (by exact_mod_cast Int.sub_nonneg.mpr hmy) (by positivity)
  have hstrict : 0 < (cellShiftVec Lx Ly wavelength mx₁ mx₂ my₁ my₂).1 ∨
      0 < (cellShiftVec Lx Ly wavelength mx₁ mx₂ my₁ my₂).2 := by
    by_cases hx : mx₁ < mx₂
    · exact Or.inl (mul_pos (by exact_mod_cast Int.sub_pos.mpr hx) (by positivity))
    · have hy : my₁ < my₂ := lt_of_le_of_ne hmy
        (fun hyeq => hne (Prod.ext (le_antisymm hmx (not_lt.mp hx)) hyeq))
      exact Or.inr (mul_pos (by exact_mod_cast Int.sub_pos.mpr hy) (by positivity))
  simp only [Prod.fst_add, Prod.snd_add]
  rcases hstrict with hdx_pos | hdy_pos <;> nlinarith

private theorem sq_radius_le_of_cellShift {Lx Ly wavelength : ℝ}
    {mx₁ mx₂ my₁ my₂ : ℤ} (hLx : 0 < Lx) (hLy : 0 < Ly) (hw : 0 < wavelength)
    (hmx₁ : 0 ≤ mx₁) (hmx : mx₁ ≤ mx₂) (hmy₁ : 0 ≤ my₁) (hmy : my₁ ≤ my₂)
    {p : ℝ × ℝ} (hp : p ∈ wavenumberCellRect Lx Ly wavelength (mx₁, my₁)) :
    p.1 ^ 2 + p.2 ^ 2 ≤
      (p + cellShiftVec Lx Ly wavelength mx₁ mx₂ my₁ my₂).1 ^ 2 +
        (p + cellShiftVec Lx Ly wavelength mx₁ mx₂ my₁ my₂).2 ^ 2 := by
  rcases eq_or_ne (mx₁, my₁) (mx₂, my₂) with heq | hne
  · cases heq; simp [cellShiftVec]
  · exact le_of_lt (sq_radius_lt_of_cellShift hLx hLy hw hmx₁ hmx hmy₁ hmy hne hp)

private theorem preimage_addRight_wavenumberCell_subset {Lx Ly wavelength : ℝ}
    {mx₁ mx₂ my₁ my₂ : ℤ} (hLx : 0 < Lx) (hLy : 0 < Ly) (hw : 0 < wavelength)
    (hmx₁ : 0 ≤ mx₁) (hmx : mx₁ ≤ mx₂) (hmy₁ : 0 ≤ my₁) (hmy : my₁ ≤ my₂) :
    MeasurableEquiv.addRight (cellShiftVec Lx Ly wavelength mx₁ mx₂ my₁ my₂) ⁻¹'
        wavenumberCell Lx Ly wavelength (mx₂, my₂) ⊆
      wavenumberCell Lx Ly wavelength (mx₁, my₁) := by
  intro p hp
  have hrect : p ∈ wavenumberCellRect Lx Ly wavelength (mx₁, my₁) := by
    rw [← preimage_addRight_wavenumberCellRect (mx₂ := mx₂) (my₂ := my₂)]
    exact wavenumberCell_subset_wavenumberCellRect _ _ _ _ hp
  have hdisk₂ : p + cellShiftVec Lx Ly wavelength mx₁ mx₂ my₁ my₂ ∈ closedUnitDisk :=
    wavenumberCell_subset_closedUnitDisk _ _ _ _ hp
  rw [wavenumberCell_def]
  exact ⟨hrect, by rw [mem_closedUnitDisk_iff] at hdisk₂ ⊢; linarith
    [sq_radius_le_of_cellShift hLx hLy hw hmx₁ hmx hmy₁ hmy hrect]⟩

private theorem wavenumberCouplingIntegral_eq_preimage_shift (m Lx Ly wavelength : ℝ)
    (mx₁ mx₂ my₁ my₂ : ℤ) :
    wavenumberCouplingIntegral m Lx Ly wavelength (mx₂, my₂) =
      ∫ p in MeasurableEquiv.addRight (cellShiftVec Lx Ly wavelength mx₁ mx₂ my₁ my₂) ⁻¹'
          wavenumberCell Lx Ly wavelength (mx₂, my₂),
        wavenumberCouplingIntegrand m (p + cellShiftVec Lx Ly wavelength mx₁ mx₂ my₁ my₂) := by
  rw [wavenumberCouplingIntegral_eq_integral_integrand]
  let e := MeasurableEquiv.addRight (cellShiftVec Lx Ly wavelength mx₁ mx₂ my₁ my₂)
  exact ((measurePreserving_add_right volume _).setIntegral_preimage_emb e.measurableEmbedding
    (wavenumberCouplingIntegrand m) (wavenumberCell Lx Ly wavelength (mx₂, my₂))).symm

/-- When $m > 1$, the integrated wavenumber coupling coefficient $\sigma_T^2(m_x, m_y)$ is
monotonically nonincreasing in $(m_x, m_y)$ throughout the first quadrant $\mathbb{Z}_{\ge 0}^2$,
including partial cells intersecting the boundary unit circle $\bar{k}_x^2 + \bar{k}_y^2 = 1$. -/
theorem wavenumberCouplingIntegral_anti_nonneg_of_one_lt {m Lx Ly wavelength : ℝ}
    (hm : 1 < m) (hLx : 0 < Lx) (hLy : 0 < Ly) (hw : 0 < wavelength)
    {mx₁ mx₂ my₁ my₂ : ℤ}
    (hmx₁ : 0 ≤ mx₁) (hmx : mx₁ ≤ mx₂) (hmy₁ : 0 ≤ my₁) (hmy : my₁ ≤ my₂) :
    wavenumberCouplingIntegral m Lx Ly wavelength (mx₂, my₂) ≤
      wavenumberCouplingIntegral m Lx Ly wavelength (mx₁, my₁) := by
  let v := cellShiftVec Lx Ly wavelength mx₁ mx₂ my₁ my₂
  let e := MeasurableEquiv.addRight v
  let S₁ := wavenumberCell Lx Ly wavelength (mx₁, my₁)
  let S₂ := e ⁻¹' wavenumberCell Lx Ly wavelength (mx₂, my₂)
  have hsub : S₂ ⊆ S₁ :=
    preimage_addRight_wavenumberCell_subset hLx hLy hw hmx₁ hmx hmy₁ hmy
  have hint₁ : IntegrableOn (wavenumberCouplingIntegrand m) S₁ :=
    integrableOn_wavenumberCouplingIntegrand_cell (by linarith) Lx Ly wavelength (mx₁, my₁)
  have hint₂ : IntegrableOn (fun p => wavenumberCouplingIntegrand m (p + v)) S₂ :=
    ((measurePreserving_add_right volume v).integrableOn_comp_preimage e.measurableEmbedding).mpr
      (integrableOn_wavenumberCouplingIntegrand_cell (by linarith) Lx Ly wavelength (mx₂, my₂))
  rw [wavenumberCouplingIntegral_eq_preimage_shift m Lx Ly wavelength mx₁ mx₂ my₁ my₂,
    wavenumberCouplingIntegral_eq_integral_integrand]
  calc
    ∫ p in S₂, wavenumberCouplingIntegrand m (p + v)
      ≤ ∫ p in S₂, wavenumberCouplingIntegrand m p :=
        setIntegral_mono_on hint₂ (hint₁.mono_set hsub)
          (e.measurable (measurableSet_wavenumberCell Lx Ly wavelength (mx₂, my₂)))
          (fun p hp => wavenumberCouplingIntegrand_anti_radius_of_one_lt hm
            (wavenumberCell_subset_closedUnitDisk _ _ _ _ hp)
            (sq_radius_le_of_cellShift hLx hLy hw hmx₁ hmx hmy₁ hmy
              (wavenumberCell_subset_wavenumberCellRect _ _ _ _ (hsub hp))))
    _ ≤ ∫ p in S₁, wavenumberCouplingIntegrand m p :=
        setIntegral_mono_set hint₁
          (ae_restrict_of_forall_mem (measurableSet_wavenumberCell Lx Ly wavelength (mx₁, my₁))
            (fun p hp => wavenumberCouplingIntegrand_nonneg_of_mem_closedUnitDisk m
              (wavenumberCell_subset_closedUnitDisk _ _ _ _ hp)))
          hsub.eventuallySubset

/-- When $m > 1$, the integrated coupling coefficient $\sigma_T^2(m_x, m_y)$ achieves its global
maximum over all $(m_x, m_y) \in \mathbb{Z}^2$ at the origin cell $(0, 0)$ (and its three axis
reflections $(-1, 0), (0, -1), (-1, -1)$). -/
theorem wavenumberCouplingIntegral_le_origin_of_one_lt {m Lx Ly wavelength : ℝ}
    (hm : 1 < m) (hLx : 0 < Lx) (hLy : 0 < Ly) (hw : 0 < wavelength) (idx : ℤ × ℤ) :
    wavenumberCouplingIntegral m Lx Ly wavelength idx ≤
      wavenumberCouplingIntegral m Lx Ly wavelength (0, 0) := by
  rw [← wavenumberCouplingIntegral_fold_nonneg m Lx Ly wavelength idx.1 idx.2]
  exact wavenumberCouplingIntegral_anti_nonneg_of_one_lt hm hLx hLy hw
    le_rfl (by omega) le_rfl (by omega)

/-- When $m > 1$, every nonzero first-quadrant mode $(m_x, m_y) \in \mathbb{Z}_{\ge 0}^2 \setminus
\{(0, 0)\}$ has coupling coefficient strictly smaller than the origin cell $(0, 0)$. -/
theorem wavenumberCouplingIntegral_lt_origin_of_one_lt_nonneg {m Lx Ly wavelength : ℝ}
    (hm : 1 < m) (hLx : 0 < Lx) (hLy : 0 < Ly) (hw : 0 < wavelength)
    {idx : ℤ × ℤ} (hx : 0 ≤ idx.1) (hy : 0 ≤ idx.2) (hne : idx ≠ (0, 0)) :
    wavenumberCouplingIntegral m Lx Ly wavelength idx <
      wavenumberCouplingIntegral m Lx Ly wavelength (0, 0) := by
  let v := cellShiftVec Lx Ly wavelength 0 idx.1 0 idx.2
  let e := MeasurableEquiv.addRight v
  let S₁ := wavenumberCell Lx Ly wavelength (0, 0)
  let S₂ := e ⁻¹' wavenumberCell Lx Ly wavelength idx
  have hS₂_meas : MeasurableSet S₂ :=
    e.measurable (measurableSet_wavenumberCell Lx Ly wavelength idx)
  have hsub : S₂ ⊆ S₁ :=
    preimage_addRight_wavenumberCell_subset hLx hLy hw le_rfl hx le_rfl hy
  let g : ℝ × ℝ → ℝ := S₂.indicator (fun p => wavenumberCouplingIntegrand m (p + v))
  have hint_g : IntegrableOn g S₁ := by
    rw [IntegrableOn, integrable_indicator_iff hS₂_meas, IntegrableOn,
      Measure.restrict_restrict hS₂_meas, Set.inter_eq_left.mpr hsub]
    exact ((measurePreserving_add_right volume v).integrableOn_comp_preimage
      e.measurableEmbedding).mpr
      (integrableOn_wavenumberCouplingIntegrand_cell (by linarith) Lx Ly wavelength idx)
  have hg_int : ∫ p in S₁, g p = wavenumberCouplingIntegral m Lx Ly wavelength idx := by
    rw [wavenumberCouplingIntegral_eq_preimage_shift m Lx Ly wavelength 0 idx.1 0 idx.2]
    change ∫ p in S₁, S₂.indicator (fun p => wavenumberCouplingIntegrand m (p + v)) p = _
    rw [setIntegral_indicator hS₂_meas, Set.inter_eq_right.mpr hsub]
  let δ : ℝ := min (min (wavelength / Lx) (wavelength / Ly)) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (lt_min (by positivity) (by positivity)) (by norm_num)
  let B : Set (ℝ × ℝ) := Set.Ioo 0 δ ×ˢ Set.Ioo 0 δ
  have hB_disk : B ⊆ openUnitDisk := fun p hp => by
    rw [mem_openUnitDisk_iff]
    nlinarith [hp.1.1, hp.2.1, lt_of_lt_of_le hp.1.2 (min_le_right _ _),
      lt_of_lt_of_le hp.2.2 (min_le_right _ _)]
  have hB_sub : B ⊆ S₁ := fun p hp => by
    dsimp only [S₁]; rw [wavenumberCell_def]
    refine ⟨?_, openUnitDisk_subset_closedUnitDisk (hB_disk hp)⟩
    rw [mem_wavenumberCellRect_iff]
    simp only [Int.cast_zero, zero_mul, zero_div, zero_add, one_mul]
    exact ⟨hp.1.1.le, (lt_of_lt_of_le hp.1.2 ((min_le_left _ _).trans (min_le_left _ _))).le,
      hp.2.1.le, (lt_of_lt_of_le hp.2.2 ((min_le_left _ _).trans (min_le_right _ _))).le⟩
  have hvol_B : 0 < volume B := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, sub_zero]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hδ_pos).ne' (ENNReal.ofReal_pos.mpr hδ_pos).ne'
  rw [← hg_int, wavenumberCouplingIntegral_eq_integral_integrand]
  refine setIntegral_lt_of_pos_box (measurableSet_wavenumberCell Lx Ly wavelength (0, 0))
    (measurableSet_Ioo.prod measurableSet_Ioo) hB_sub hvol_B
    (integrableOn_wavenumberCouplingIntegrand_cell (by linarith) Lx Ly wavelength (0, 0)) hint_g
    (fun p hp => ?_) (fun p hp => ?_)
  · by_cases hp₂ : p ∈ S₂
    · simp only [g, Set.indicator_of_mem hp₂]
      exact wavenumberCouplingIntegrand_anti_radius_of_one_lt hm
        (wavenumberCell_subset_closedUnitDisk _ _ _ _ hp₂)
        (sq_radius_le_of_cellShift hLx hLy hw le_rfl hx le_rfl hy
          (wavenumberCell_subset_wavenumberCellRect _ _ _ _ hp))
    · simp only [g, Set.indicator_of_notMem hp₂]
      exact wavenumberCouplingIntegrand_nonneg_of_mem_closedUnitDisk m
        (wavenumberCell_subset_closedUnitDisk _ _ _ _ hp)
  · by_cases hp₂ : p ∈ S₂
    · simp only [g, Set.indicator_of_mem hp₂]
      exact wavenumberCouplingIntegrand_strictAnti_radius_of_one_lt hm
        (wavenumberCell_subset_closedUnitDisk _ _ _ _ hp₂)
        (sq_radius_lt_of_cellShift hLx hLy hw le_rfl hx le_rfl hy (fun h => hne h.symm)
          (wavenumberCell_subset_wavenumberCellRect _ _ _ _ (hB_sub hp)))
    · simp only [g, Set.indicator_of_notMem hp₂, wavenumberCouplingIntegrand_apply]
      have hopen := (mem_openUnitDisk_iff).mp (hB_disk hp)
      exact mul_pos (by positivity) (Real.rpow_pos_of_pos (by linarith) _)

/-- When $m > 1$, every mode outside the four central cells
$\{(0, 0), (-1, 0), (0, -1), (-1, -1)\}$ has coupling coefficient strictly smaller than the
central peak $\sigma_T^2(0, 0)$. -/
theorem wavenumberCouplingIntegral_lt_origin_of_one_lt {m Lx Ly wavelength : ℝ}
    (hm : 1 < m) (hLx : 0 < Lx) (hLy : 0 < Ly) (hw : 0 < wavelength) {idx : ℤ × ℤ}
    (hnc : ¬ ((idx.1 = 0 ∨ idx.1 = -1) ∧ (idx.2 = 0 ∨ idx.2 = -1))) :
    wavenumberCouplingIntegral m Lx Ly wavelength idx <
      wavenumberCouplingIntegral m Lx Ly wavelength (0, 0) := by
  rw [← wavenumberCouplingIntegral_fold_nonneg m Lx Ly wavelength idx.1 idx.2]
  exact wavenumberCouplingIntegral_lt_origin_of_one_lt_nonneg hm hLx hLy hw
    (by omega) (by omega) (fold_nonneg_ne_zero hnc)

/-- When $m > 1$, the global maximizers of the integrated coupling coefficient
$\sigma_T^2(m_x, m_y)$ over $\mathbb{Z}^2$ are precisely the four central cells
$(0, 0), (-1, 0), (0, -1), (-1, -1)$. -/
theorem wavenumberCouplingIntegral_eq_origin_iff_of_one_lt {m Lx Ly wavelength : ℝ}
    (hm : 1 < m) (hLx : 0 < Lx) (hLy : 0 < Ly) (hw : 0 < wavelength) (idx : ℤ × ℤ) :
    wavenumberCouplingIntegral m Lx Ly wavelength idx =
        wavenumberCouplingIntegral m Lx Ly wavelength (0, 0) ↔
      (idx.1 = 0 ∨ idx.1 = -1) ∧ (idx.2 = 0 ∨ idx.2 = -1) := by
  constructor
  · intro heq; by_contra hnc
    linarith [wavenumberCouplingIntegral_lt_origin_of_one_lt hm hLx hLy hw hnc]
  · rintro ⟨hx, hy⟩; exact wavenumberCouplingIntegral_central_eq m Lx Ly wavelength hx hy

/-! ### 5. Integral-Level Remark 1 for $0 \le m < 1$ and $m = 0$ (Bowl-Shaped Growth) -/

private noncomputable def openCellRect (Lx Ly wavelength : ℝ) (idx : ℤ × ℤ) : Set (ℝ × ℝ) :=
  Set.Ioo ((idx.1 : ℝ) * wavelength / Lx) (((idx.1 : ℝ) + 1) * wavelength / Lx) ×ˢ
    Set.Ioo ((idx.2 : ℝ) * wavelength / Ly) (((idx.2 : ℝ) + 1) * wavelength / Ly)

private theorem openCellRect_subset_wavenumberCellRect (Lx Ly wavelength : ℝ) (idx : ℤ × ℤ) :
    openCellRect Lx Ly wavelength idx ⊆ wavenumberCellRect Lx Ly wavelength idx := by
  rw [openCellRect, wavenumberCellRect_def]
  exact Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self

private theorem openCellRect_ae_eq_wavenumberCellRect (Lx Ly wavelength : ℝ) (idx : ℤ × ℤ) :
    openCellRect Lx Ly wavelength idx =ᵐ[volume] wavenumberCellRect Lx Ly wavelength idx := by
  have hsub := openCellRect_subset_wavenumberCellRect Lx Ly wavelength idx
  rw [ae_eq_set]
  refine ⟨by simp [sdiff_eq_empty.mpr hsub], ?_⟩
  rw [measure_sdiff hsub (measurableSet_Ioo.prod measurableSet_Ioo).nullMeasurableSet]
  · rw [openCellRect, wavenumberCellRect_def, Measure.volume_eq_prod, Measure.prod_prod,
      Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo, Real.volume_Icc, Real.volume_Icc,
      tsub_self]
  · rw [openCellRect, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

private theorem openCellRect_subset_openUnitDisk_of_nonneg {Lx Ly wavelength : ℝ}
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hw : 0 < wavelength)
    {mx my : ℤ} (hmx : 0 ≤ mx) (hmy : 0 ≤ my)
    (hsub : wavenumberCellRect Lx Ly wavelength (mx, my) ⊆ closedUnitDisk) :
    openCellRect Lx Ly wavelength (mx, my) ⊆ openUnitDisk := by
  intro q hq
  rw [mem_openUnitDisk_iff]
  have hcorner : (((mx : ℝ) + 1) * wavelength / Lx, ((my : ℝ) + 1) * wavelength / Ly) ∈
      closedUnitDisk := hsub (by
    rw [mem_wavenumberCellRect_iff]
    exact ⟨div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hw.le) hLx.le,
      le_rfl,
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hw.le) hLy.le, le_rfl⟩)
  rw [mem_closedUnitDisk_iff] at hcorner
  nlinarith [lt_of_le_of_lt (by positivity : (0 : ℝ) ≤ (mx : ℝ) * wavelength / Lx) hq.1.1,
    lt_of_le_of_lt (by positivity : (0 : ℝ) ≤ (my : ℝ) * wavelength / Ly) hq.2.1, hq.1.2, hq.2.2]

private theorem wavenumberCellRect_subset_closedUnitDisk_of_le {Lx Ly wavelength : ℝ}
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hw : 0 < wavelength)
    {mx₁ mx₂ my₁ my₂ : ℤ} (hmx₁ : 0 ≤ mx₁) (hmx : mx₁ ≤ mx₂)
    (hmy₁ : 0 ≤ my₁) (hmy : my₁ ≤ my₂)
    (hsub₂ : wavenumberCellRect Lx Ly wavelength (mx₂, my₂) ⊆ closedUnitDisk) :
    wavenumberCellRect Lx Ly wavelength (mx₁, my₁) ⊆ closedUnitDisk := by
  intro p hp
  have hshift_mem : p + cellShiftVec Lx Ly wavelength mx₁ mx₂ my₁ my₂ ∈
      wavenumberCellRect Lx Ly wavelength (mx₂, my₂) := by
    rw [← preimage_addRight_wavenumberCellRect (mx₂ := mx₂) (my₂ := my₂)] at hp; exact hp
  have hdisk₂ := (mem_closedUnitDisk_iff).mp (hsub₂ hshift_mem)
  rw [mem_closedUnitDisk_iff]
  linarith [sq_radius_le_of_cellShift hLx hLy hw hmx₁ hmx hmy₁ hmy hp]

private theorem wavenumberCellRect_fold_subset_closedUnitDisk {Lx Ly wavelength : ℝ}
    {mx my : ℤ} (hsub : wavenumberCellRect Lx Ly wavelength (mx, my) ⊆ closedUnitDisk) :
    wavenumberCellRect Lx Ly wavelength (max mx (-mx - 1), max my (-my - 1)) ⊆
      closedUnitDisk := by
  have h1 : wavenumberCellRect Lx Ly wavelength (max mx (-mx - 1), my) ⊆ closedUnitDisk := by
    by_cases hx : 0 ≤ mx
    · rw [show max mx (-mx - 1) = mx from max_eq_left (by omega)]; exact hsub
    · rw [show max mx (-mx - 1) = -mx - 1 from max_eq_right (by omega),
        ← preimage_reflectFst_wavenumberCellRect, ← preimage_reflectFst_closedUnitDisk]
      exact Set.preimage_mono hsub
  by_cases hy : 0 ≤ my
  · rw [show max my (-my - 1) = my from max_eq_left (by omega)]; exact h1
  · rw [show max my (-my - 1) = -my - 1 from max_eq_right (by omega),
      ← preimage_reflectSnd_wavenumberCellRect, ← preimage_reflectSnd_closedUnitDisk]
    exact Set.preimage_mono h1

private theorem shift_mem_openCellRect {Lx Ly wavelength : ℝ} {mx₁ mx₂ my₁ my₂ : ℤ}
    {p : ℝ × ℝ} (hp : p ∈ openCellRect Lx Ly wavelength (mx₁, my₁)) :
    p + cellShiftVec Lx Ly wavelength mx₁ mx₂ my₁ my₂ ∈
      openCellRect Lx Ly wavelength (mx₂, my₂) := by
  simp only [openCellRect, Set.mem_prod, Set.mem_Ioo, cellShiftVec, Prod.fst_add, Prod.snd_add,
    Int.cast_sub] at hp ⊢
  rw [show (mx₂ : ℝ) * wavelength / Lx =
      (mx₁ : ℝ) * wavelength / Lx + ((mx₂ : ℝ) - (mx₁ : ℝ)) * (wavelength / Lx) by ring,
    show ((mx₂ : ℝ) + 1) * wavelength / Lx =
      ((mx₁ : ℝ) + 1) * wavelength / Lx + ((mx₂ : ℝ) - (mx₁ : ℝ)) * (wavelength / Lx) by ring,
    show (my₂ : ℝ) * wavelength / Ly =
      (my₁ : ℝ) * wavelength / Ly + ((my₂ : ℝ) - (my₁ : ℝ)) * (wavelength / Ly) by ring,
    show ((my₂ : ℝ) + 1) * wavelength / Ly =
      ((my₁ : ℝ) + 1) * wavelength / Ly + ((my₂ : ℝ) - (my₁ : ℝ)) * (wavelength / Ly) by ring]
  exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
    ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩

/-- When $0 \le m < 1$, the integrated coupling coefficient strictly increases whenever the mode
index strictly increases in the first quadrant among interior cells (bowl-shaped growth toward the
boundary circle). -/
theorem wavenumberCouplingIntegral_strictMono_nonneg_of_lt_one {m Lx Ly wavelength : ℝ}
    (hm0 : 0 ≤ m) (hm1 : m < 1) (hLx : 0 < Lx) (hLy : 0 < Ly) (hw : 0 < wavelength)
    {mx₁ mx₂ my₁ my₂ : ℤ}
    (hmx₁ : 0 ≤ mx₁) (hmx : mx₁ ≤ mx₂) (hmy₁ : 0 ≤ my₁) (hmy : my₁ ≤ my₂)
    (hne : (mx₁, my₁) ≠ (mx₂, my₂))
    (hsub₂ : wavenumberCellRect Lx Ly wavelength (mx₂, my₂) ⊆ closedUnitDisk) :
    wavenumberCouplingIntegral m Lx Ly wavelength (mx₁, my₁) <
      wavenumberCouplingIntegral m Lx Ly wavelength (mx₂, my₂) := by
  have hsub₁ := wavenumberCellRect_subset_closedUnitDisk_of_le hLx hLy hw hmx₁ hmx hmy₁ hmy hsub₂
  let v := cellShiftVec Lx Ly wavelength mx₁ mx₂ my₁ my₂
  let e := MeasurableEquiv.addRight v
  let U₁ := openCellRect Lx Ly wavelength (mx₁, my₁)
  have hU₁_sub := openCellRect_subset_wavenumberCellRect Lx Ly wavelength (mx₁, my₁)
  have hU₁_ae := openCellRect_ae_eq_wavenumberCellRect Lx Ly wavelength (mx₁, my₁)
  have hpre : e ⁻¹' wavenumberCell Lx Ly wavelength (mx₂, my₂) =
      wavenumberCellRect Lx Ly wavelength (mx₁, my₁) := by
    rw [wavenumberCell_eq_wavenumberCellRect_of_subset hsub₂]
    exact preimage_addRight_wavenumberCellRect
  have hint₁ : IntegrableOn (wavenumberCouplingIntegrand m) U₁ := by
    have h := integrableOn_wavenumberCouplingIntegrand_cell hm0 Lx Ly wavelength (mx₁, my₁)
    rw [wavenumberCell_eq_wavenumberCellRect_of_subset hsub₁] at h; exact h.mono_set hU₁_sub
  have hint₂ : IntegrableOn (fun p => wavenumberCouplingIntegrand m (p + v)) U₁ := by
    have h : IntegrableOn (fun p => wavenumberCouplingIntegrand m (p + v))
        (e ⁻¹' wavenumberCell Lx Ly wavelength (mx₂, my₂)) :=
      ((measurePreserving_add_right volume v).integrableOn_comp_preimage e.measurableEmbedding).mpr
        (integrableOn_wavenumberCouplingIntegrand_cell hm0 Lx Ly wavelength (mx₂, my₂))
    rw [hpre] at h; exact h.mono_set hU₁_sub
  have hU₁_lt : ∀ p ∈ U₁,
      wavenumberCouplingIntegrand m p < wavenumberCouplingIntegrand m (p + v) := fun p hp =>
    wavenumberCouplingIntegrand_strictMono_radius_of_lt_one hm1
      (openCellRect_subset_openUnitDisk_of_nonneg hLx hLy hw (hmx₁.trans hmx) (hmy₁.trans hmy)
        hsub₂ (shift_mem_openCellRect hp))
      (sq_radius_lt_of_cellShift hLx hLy hw hmx₁ hmx hmy₁ hmy hne (hU₁_sub hp))
  have hvol_U₁ : 0 < volume U₁ := by
    dsimp only [U₁, openCellRect]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
      show ((mx₁ : ℝ) + 1) * wavelength / Lx - (mx₁ : ℝ) * wavelength / Lx = wavelength / Lx by
        ring,
      show ((my₁ : ℝ) + 1) * wavelength / Ly - (my₁ : ℝ) * wavelength / Ly = wavelength / Ly by
        ring]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  rw [wavenumberCouplingIntegral_eq_integral_integrand,
    wavenumberCell_eq_wavenumberCellRect_of_subset hsub₁,
    wavenumberCouplingIntegral_eq_preimage_shift m Lx Ly wavelength mx₁ mx₂ my₁ my₂, hpre,
    ← setIntegral_congr_set hU₁_ae, ← setIntegral_congr_set hU₁_ae]
  exact setIntegral_lt_of_pos_box (measurableSet_Ioo.prod measurableSet_Ioo)
    (measurableSet_Ioo.prod measurableSet_Ioo) Subset.rfl hvol_U₁ hint₂ hint₁
    (fun p hp => le_of_lt (hU₁_lt p hp)) hU₁_lt

/-- When $0 \le m < 1$, the integrated wavenumber coupling coefficient $\sigma_T^2(m_x, m_y)$ is
monotonically nondecreasing in $(m_x, m_y) \in \mathbb{Z}_{\ge 0}^2$ among interior cells. -/
theorem wavenumberCouplingIntegral_mono_nonneg_of_lt_one {m Lx Ly wavelength : ℝ}
    (hm0 : 0 ≤ m) (hm1 : m < 1) (hLx : 0 < Lx) (hLy : 0 < Ly) (hw : 0 < wavelength)
    {mx₁ mx₂ my₁ my₂ : ℤ}
    (hmx₁ : 0 ≤ mx₁) (hmx : mx₁ ≤ mx₂) (hmy₁ : 0 ≤ my₁) (hmy : my₁ ≤ my₂)
    (hsub₂ : wavenumberCellRect Lx Ly wavelength (mx₂, my₂) ⊆ closedUnitDisk) :
    wavenumberCouplingIntegral m Lx Ly wavelength (mx₁, my₁) ≤
      wavenumberCouplingIntegral m Lx Ly wavelength (mx₂, my₂) := by
  rcases eq_or_ne (mx₁, my₁) (mx₂, my₂) with heq | hne
  · cases heq; exact le_rfl
  · exact le_of_lt (wavenumberCouplingIntegral_strictMono_nonneg_of_lt_one hm0 hm1
      hLx hLy hw hmx₁ hmx hmy₁ hmy hne hsub₂)

/-- When $m = 0$ (omnidirectional element $G = 1$), the integrated coupling coefficient is
monotonically nondecreasing in $(m_x, m_y) \in \mathbb{Z}_{\ge 0}^2$ among interior cells. -/
theorem wavenumberCouplingIntegral_zero_mono_nonneg {Lx Ly wavelength : ℝ}
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hw : 0 < wavelength)
    {mx₁ mx₂ my₁ my₂ : ℤ}
    (hmx₁ : 0 ≤ mx₁) (hmx : mx₁ ≤ mx₂) (hmy₁ : 0 ≤ my₁) (hmy : my₁ ≤ my₂)
    (hsub₂ : wavenumberCellRect Lx Ly wavelength (mx₂, my₂) ⊆ closedUnitDisk) :
    wavenumberCouplingIntegral 0 Lx Ly wavelength (mx₁, my₁) ≤
      wavenumberCouplingIntegral 0 Lx Ly wavelength (mx₂, my₂) :=
  wavenumberCouplingIntegral_mono_nonneg_of_lt_one le_rfl (by norm_num)
    hLx hLy hw hmx₁ hmx hmy₁ hmy hsub₂

/-- When $m = 0$, the integrated coupling coefficient strictly increases whenever the mode index
strictly increases in the first quadrant among interior cells. -/
theorem wavenumberCouplingIntegral_zero_strictMono_nonneg {Lx Ly wavelength : ℝ}
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hw : 0 < wavelength)
    {mx₁ mx₂ my₁ my₂ : ℤ}
    (hmx₁ : 0 ≤ mx₁) (hmx : mx₁ ≤ mx₂) (hmy₁ : 0 ≤ my₁) (hmy : my₁ ≤ my₂)
    (hne : (mx₁, my₁) ≠ (mx₂, my₂))
    (hsub₂ : wavenumberCellRect Lx Ly wavelength (mx₂, my₂) ⊆ closedUnitDisk) :
    wavenumberCouplingIntegral 0 Lx Ly wavelength (mx₁, my₁) <
      wavenumberCouplingIntegral 0 Lx Ly wavelength (mx₂, my₂) :=
  wavenumberCouplingIntegral_strictMono_nonneg_of_lt_one le_rfl (by norm_num)
    hLx hLy hw hmx₁ hmx hmy₁ hmy hne hsub₂

/-- When $0 \le m < 1$, the origin cell $(0, 0)$ attains the minimum integrated coupling
coefficient among all interior cells whose rectangular grid box lies in the closed unit disk. -/
theorem wavenumberCouplingIntegral_origin_le_of_lt_one {m Lx Ly wavelength : ℝ}
    (hm0 : 0 ≤ m) (hm1 : m < 1) (hLx : 0 < Lx) (hLy : 0 < Ly) (hw : 0 < wavelength)
    {idx : ℤ × ℤ} (hsub : wavenumberCellRect Lx Ly wavelength idx ⊆ closedUnitDisk) :
    wavenumberCouplingIntegral m Lx Ly wavelength (0, 0) ≤
      wavenumberCouplingIntegral m Lx Ly wavelength idx := by
  rw [← wavenumberCouplingIntegral_fold_nonneg m Lx Ly wavelength idx.1 idx.2]
  exact wavenumberCouplingIntegral_mono_nonneg_of_lt_one hm0 hm1 hLx hLy hw
    le_rfl (by omega) le_rfl (by omega) (wavenumberCellRect_fold_subset_closedUnitDisk hsub)

/-- When $0 \le m < 1$, every non-central interior cell has coupling coefficient strictly larger
than the origin cell $(0, 0)$. -/
theorem wavenumberCouplingIntegral_origin_lt_of_lt_one {m Lx Ly wavelength : ℝ}
    (hm0 : 0 ≤ m) (hm1 : m < 1) (hLx : 0 < Lx) (hLy : 0 < Ly) (hw : 0 < wavelength)
    {idx : ℤ × ℤ} (hsub : wavenumberCellRect Lx Ly wavelength idx ⊆ closedUnitDisk)
    (hnc : ¬ ((idx.1 = 0 ∨ idx.1 = -1) ∧ (idx.2 = 0 ∨ idx.2 = -1))) :
    wavenumberCouplingIntegral m Lx Ly wavelength (0, 0) <
      wavenumberCouplingIntegral m Lx Ly wavelength idx := by
  rw [← wavenumberCouplingIntegral_fold_nonneg m Lx Ly wavelength idx.1 idx.2]
  exact wavenumberCouplingIntegral_strictMono_nonneg_of_lt_one hm0 hm1 hLx hLy hw
    le_rfl (by omega) le_rfl (by omega) (fold_nonneg_ne_zero hnc).symm
    (wavenumberCellRect_fold_subset_closedUnitDisk hsub)

/-- When $m = 0$, the origin cell $(0, 0)$ attains the minimum integrated coupling coefficient
among all interior cells whose rectangular grid box lies in the closed unit disk. -/
theorem wavenumberCouplingIntegral_zero_origin_le {Lx Ly wavelength : ℝ}
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hw : 0 < wavelength)
    {idx : ℤ × ℤ} (hsub : wavenumberCellRect Lx Ly wavelength idx ⊆ closedUnitDisk) :
    wavenumberCouplingIntegral 0 Lx Ly wavelength (0, 0) ≤
      wavenumberCouplingIntegral 0 Lx Ly wavelength idx :=
  wavenumberCouplingIntegral_origin_le_of_lt_one le_rfl (by norm_num) hLx hLy hw hsub

/-- When $m = 0$, every non-central interior cell has coupling coefficient strictly larger than
the origin cell $(0, 0)$. -/
theorem wavenumberCouplingIntegral_zero_origin_lt {Lx Ly wavelength : ℝ}
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hw : 0 < wavelength)
    {idx : ℤ × ℤ} (hsub : wavenumberCellRect Lx Ly wavelength idx ⊆ closedUnitDisk)
    (hnc : ¬ ((idx.1 = 0 ∨ idx.1 = -1) ∧ (idx.2 = 0 ∨ idx.2 = -1))) :
    wavenumberCouplingIntegral 0 Lx Ly wavelength (0, 0) <
      wavenumberCouplingIntegral 0 Lx Ly wavelength idx :=
  wavenumberCouplingIntegral_origin_lt_of_lt_one le_rfl (by norm_num) hLx hLy hw hsub hnc

/-! ### 6. Array Aperture Scaling of the Fundamental Coupling Coefficient -/

/-- As the array aperture dimensions $(L_x, L_y)$ increase, the origin wavenumber integration region
$K_T(0, 0)$ shrinks antitonically. -/
theorem wavenumberCell_origin_antitone {Lx₁ Lx₂ Ly₁ Ly₂ wavelength : ℝ}
    (hLx₁ : 0 < Lx₁) (hLx : Lx₁ ≤ Lx₂) (hLy₁ : 0 < Ly₁) (hLy : Ly₁ ≤ Ly₂)
    (hw : 0 ≤ wavelength) :
    wavenumberCell Lx₂ Ly₂ wavelength (0, 0) ⊆ wavenumberCell Lx₁ Ly₁ wavelength (0, 0) := by
  intro k hk
  rw [mem_wavenumberCell_iff] at hk ⊢
  simp only [Int.cast_zero, zero_mul, zero_div, zero_add, one_mul] at hk ⊢
  exact ⟨hk.1, hk.2.1.trans (div_le_div_of_nonneg_left hw hLx₁ hLx),
    hk.2.2.1, hk.2.2.2.1.trans (div_le_div_of_nonneg_left hw hLy₁ hLy), hk.2.2.2.2⟩

/-- For any directivity exponent $m \ge 0$, scaling up the array aperture dimensions $(L_x, L_y)$
decreases the coupling coefficient $\sigma_T^2(0, 0)$ of the fundamental mode $(0, 0)$. -/
theorem wavenumberCouplingIntegral_origin_antitone {m Lx₁ Lx₂ Ly₁ Ly₂ wavelength : ℝ}
    (hm : 0 ≤ m) (hLx₁ : 0 < Lx₁) (hLx : Lx₁ ≤ Lx₂) (hLy₁ : 0 < Ly₁) (hLy : Ly₁ ≤ Ly₂)
    (hw : 0 ≤ wavelength) :
    wavenumberCouplingIntegral m Lx₂ Ly₂ wavelength (0, 0) ≤
      wavenumberCouplingIntegral m Lx₁ Ly₁ wavelength (0, 0) := by
  have hsub := wavenumberCell_origin_antitone hLx₁ hLx hLy₁ hLy hw
  rw [← directivityCouplingCoeff_eq_wavenumberCouplingIntegral,
    ← directivityCouplingCoeff_eq_wavenumberCouplingIntegral,
    directivityCouplingCoeff_def, directivityCouplingCoeff_def]
  have hang_sub : angularCell Lx₂ Ly₂ wavelength (0, 0) ⊆
      angularCell Lx₁ Ly₁ wavelength (0, 0) := by
    rw [angularCell_def, angularCell_def]
    exact Set.inter_subset_inter_right _ (Set.preimage_mono hsub)
  refine setIntegral_mono_set
    (integrableOn_isotropic_mul_cosine_angularCell hm Lx₁ Ly₁ wavelength (0, 0))
    (ae_restrict_of_forall_mem (measurableSet_angularCell Lx₁ Ly₁ wavelength (0, 0))
      (fun x hx => mul_nonneg (isotropicAngleDist_nonneg ((mem_angularCell_iff).mp hx).1)
        (cosineDirectivityPattern_nonneg_of_mem_angularDomain m ((mem_angularCell_iff).mp hx).1)))
    hang_sub.eventuallySubset

/-- For $m = 1$ and positive wavelength $\lambda > 0$, when the origin grid cell lies inside the
closed unit disk (e.g. $\sqrt{2}\lambda \le L_x, L_y$), strictly increasing the aperture dimensions
strictly decreases the fundamental coupling coefficient $\sigma_T^2(0, 0)$. -/
theorem wavenumberCouplingIntegral_one_origin_strictAnti
    {Lx₁ Lx₂ Ly₁ Ly₂ wavelength : ℝ}
    (hLx₁ : 0 < Lx₁) (hLx : Lx₁ < Lx₂) (hLy₁ : 0 < Ly₁) (hLy : Ly₁ ≤ Ly₂)
    (hw : 0 < wavelength)
    (hsub₁ : wavenumberCellRect Lx₁ Ly₁ wavelength (0, 0) ⊆ closedUnitDisk) :
    wavenumberCouplingIntegral 1 Lx₂ Ly₂ wavelength (0, 0) <
      wavenumberCouplingIntegral 1 Lx₁ Ly₁ wavelength (0, 0) := by
  have hLx₂ : 0 < Lx₂ := hLx₁.trans hLx
  have hLy₂ : 0 < Ly₂ := hLy₁.trans_le hLy
  have hrect_sub : wavenumberCellRect Lx₂ Ly₂ wavelength (0, 0) ⊆
      wavenumberCellRect Lx₁ Ly₁ wavelength (0, 0) := by
    intro k hk
    rw [mem_wavenumberCellRect_iff] at hk ⊢
    simp only [Int.cast_zero, zero_mul, zero_div, zero_add, one_mul] at hk ⊢
    exact ⟨hk.1, hk.2.1.trans (div_le_div_of_nonneg_left hw.le hLx₁ hLx.le),
      hk.2.2.1, hk.2.2.2.trans (div_le_div_of_nonneg_left hw.le hLy₁ hLy)⟩
  rw [wavenumberCouplingIntegral_one_eq_of_subset hLx₂ hLy₂ hw.le (hrect_sub.trans hsub₁),
    wavenumberCouplingIntegral_one_eq_of_subset hLx₁ hLy₁ hw.le hsub₁]
  have hmul : 2 * Real.pi * Lx₁ * Ly₁ < 2 * Real.pi * Lx₂ * Ly₂ :=
    (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hLx (by positivity)) hLy₁).trans_le
      (mul_le_mul_of_nonneg_left hLy (by positivity))
  exact div_lt_div_of_pos_left (sq_pos_of_pos hw) (by positivity) hmul

end Papers.arxiv_2412_14657
