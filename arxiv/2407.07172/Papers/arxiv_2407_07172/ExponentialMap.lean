module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Z. Ali, Yu. L. Sachkov, "Lorentzian
   anti-de Sitter plane", arXiv:2407.07172v1, https://arxiv.org/abs/2407.07172v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_07172.Extremals
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Geometry.Manifold.Diffeomorph

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Exponential Map and Diffeomorphism Properties on the Anti-de Sitter Plane

Formalization of Sections 1.8 and 2.8 of A. Z. Ali and Yu. L. Sachkov,
"Lorentzian anti-de Sitter plane" (`arXiv:2407.07172v1`, Russian original), under standard
Lean axioms.

## Main declarations

* Domains and image characterization (§§1.8, 2.8):
  `Papers.arxiv_2407_07172.expParamDomain`, `expHalfDomain`, `intermediateRange`,
  `paperExpImage`, `expImage`, `mem_expImage_iff_cosh_cos`,
  `erratum_paperExpImage_counterexample`
* Half-domain intermediate diffeomorphism `A ≃^∞ B` (§2.8):
  `Papers.arxiv_2407_07172.adsHalfXY`, `adsHalfXYInv`,
  `adsHalfXY_mapsTo`, `adsHalfXYInv_mapsTo`, `adsHalfXYInv_adsHalfXY`,
  `adsHalfXY_adsHalfXYInv`, `contDiffOn_adsHalfXY`, `contDiffOn_adsHalfXYInv`,
  `adsHalfXYDiffeomorph`
* Exponential map, global smooth inverse, piecewise equivalence, and limits (§§1.8, 2.8):
  `Papers.arxiv_2407_07172.adsExp`, `adsExp_eq_piecewise`, `contDiff_adsExp`,
  `adsExpInvTime`, `adsExpInvPsi`, `adsExpInv`,
  `adsExpInvTime_eq_arcsin_of_lt_half_pi`, `adsExpInvTime_eq_pi_sub_arcsin_of_gt_half_pi`,
  `adsExpInvPsi_eq_arsinh_tan_of_ne_half_pi`,
  `tendsto_tan_sq_ratio`, `tendsto_arcsin_sqrt_tan_sq_ratio`, `tendsto_arsinh_sqrt_tan_sq_ratio`
* Global `C^∞` diffeomorphism `A' ≃^∞ C'` (§§1.8, 2.8):
  `Papers.arxiv_2407_07172.adsExp_mapsTo`, `adsExpInv_mapsTo`,
  `adsExpInv_adsExp`, `adsExp_adsExpInv`, `contDiffOn_adsExp`, `contDiffOn_adsExpInv`,
  `adsExpDiffeomorph`

## Source correspondence

* `variantAli.tex`:
  - §1.8 (`L285–300`): exponential map formulas and diffeomorphism claim between `A'` and `C'`.
  - §2.8 (`L1286–1323`): half-domain intermediate diffeomorphism `A ≃ B`.
  - §2.8 (`L1324–1382`): explicit inverse on `(0, π / 2)` and `(π / 2, π)`, removable singularity
    limits at `φ = π / 2`, and global diffeomorphism `A' ≃ C'`.

## Formalization Notes

* Erratum 1 (`variantAli.tex`, §1.8 `L299`, §2.8 `L1288`, `L1329`): the compiled source omits
  absolute values on `θ` in the definition of `C'`, writing
  `arctan (sinh θ) < φ < π - arctan (sinh θ)` (`paperExpImage`). For `θ < 0`, `arctan (sinh θ) < 0`
  so `(-1, 0) ∈ paperExpImage` even though `normalCurve p.1 p.2` has second coordinate in `(0, π)`
  on `A'` (`erratum_paperExpImage_counterexample`). The sharp repair replaces `sinh θ` with
  `sinh |θ|` (`expImage`), which is equivalent to `|cosh θ * cos φ| < 1 ∧ 0 < φ < π`
  (`mem_expImage_iff_cosh_cos`) and is diffeomorphic to `A'` (`adsExpDiffeomorph`).
-/

public section

open Filter Manifold Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace Papers.arxiv_2407_07172

/-! ### 1. Domains, Image Characterization, and Open Submanifolds -/

/-- Parameter domain `A' = {(ψ₀, t) ∈ ℝ² | 0 < t < π}` of the exponential map. -/
def expParamDomain : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < Real.pi}

/-- Half parameter domain `A = {(ψ₀, t) ∈ ℝ² | 0 < t < π / 2}` used in the intermediate
diffeomorphism `A ≃ B`. -/
def expHalfDomain : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < Real.pi / 2}

/-- Intermediate range `B = {(X, Y) ∈ ℝ² | |X| < Y}`. -/
def intermediateRange : Set (ℝ × ℝ) := {w : ℝ × ℝ | |w.1| < w.2}

/-- Literal image expression `{(θ, φ) ∈ ℝ² | arctan (sinh θ) < φ < π - arctan (sinh θ)}` printed
in the source text (omitting absolute values on `θ`). -/
def paperExpImage : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | Real.arctan (Real.sinh q.1) < q.2 ∧ q.2 < Real.pi - Real.arctan (Real.sinh q.1)}

/-- True exponential-map image
`C' = {(θ, φ) ∈ ℝ² | arctan (sinh |θ|) < φ < π - arctan (sinh |θ|)}`. -/
def expImage : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | Real.arctan (Real.sinh |q.1|) < q.2 ∧ q.2 < Real.pi - Real.arctan (Real.sinh |q.1|)}

theorem expParamDomain_def :
    expParamDomain = {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < Real.pi} := by rfl
theorem expHalfDomain_def :
    expHalfDomain = {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < Real.pi / 2} := by rfl
theorem intermediateRange_def :
    intermediateRange = {w : ℝ × ℝ | |w.1| < w.2} := by rfl
theorem paperExpImage_def : paperExpImage = {q : ℝ × ℝ |
    Real.arctan (Real.sinh q.1) < q.2 ∧ q.2 < Real.pi - Real.arctan (Real.sinh q.1)} := by rfl
theorem expImage_def : expImage = {q : ℝ × ℝ |
    Real.arctan (Real.sinh |q.1|) < q.2 ∧ q.2 < Real.pi - Real.arctan (Real.sinh |q.1|)} := by rfl

@[simp] theorem mem_expParamDomain_iff (p : ℝ × ℝ) :
    p ∈ expParamDomain ↔ 0 < p.2 ∧ p.2 < Real.pi := by rfl
@[simp] theorem mem_expHalfDomain_iff (p : ℝ × ℝ) :
    p ∈ expHalfDomain ↔ 0 < p.2 ∧ p.2 < Real.pi / 2 := by rfl
@[simp] theorem mem_intermediateRange_iff (w : ℝ × ℝ) :
    w ∈ intermediateRange ↔ |w.1| < w.2 := by rfl
@[simp] theorem mem_paperExpImage_iff (q : ℝ × ℝ) :
    q ∈ paperExpImage ↔
      Real.arctan (Real.sinh q.1) < q.2 ∧ q.2 < Real.pi - Real.arctan (Real.sinh q.1) := by rfl
@[simp] theorem mem_expImage_iff (q : ℝ × ℝ) :
    q ∈ expImage ↔
      Real.arctan (Real.sinh |q.1|) < q.2 ∧ q.2 < Real.pi - Real.arctan (Real.sinh |q.1|) := by rfl

theorem expHalfDomain_subset_expParamDomain : expHalfDomain ⊆ expParamDomain := fun _ hp ↦
  ⟨hp.1, by linarith [hp.2, Real.pi_pos]⟩

theorem expImage_subset_paperExpImage : expImage ⊆ paperExpImage := fun q hq ↦ by
  have hle : Real.arctan (Real.sinh q.1) ≤ Real.arctan (Real.sinh |q.1|) :=
    Real.arctan_mono (Real.sinh_le_sinh.mpr (le_abs_self q.1))
  exact ⟨lt_of_le_of_lt hle hq.1, lt_of_lt_of_le hq.2 (by linarith)⟩

/-- Cosine characterization of the true exponential-map image `expImage`:
`q ∈ expImage ↔ |cosh θ * cos φ| < 1 ∧ 0 < φ ∧ φ < π`. -/
theorem mem_expImage_iff_cosh_cos (q : ℝ × ℝ) :
    q ∈ expImage ↔ |Real.cosh q.1 * Real.cos q.2| < 1 ∧ 0 < q.2 ∧ q.2 < Real.pi := by
  set a : ℝ := Real.arctan (Real.sinh |q.1|)
  have ha_nonneg : 0 ≤ a := by
    have hsh : 0 ≤ Real.sinh |q.1| := Real.sinh_nonneg_iff.mpr (abs_nonneg q.1)
    exact Real.arctan_nonneg.mpr hsh
  have ha_lt : a < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have ha_mem : a ∈ Icc 0 Real.pi := ⟨ha_nonneg, by linarith [Real.pi_pos]⟩
  have hpa_mem : Real.pi - a ∈ Icc 0 Real.pi := ⟨by linarith [Real.pi_pos], by linarith⟩
  have hch_pos : 0 < Real.cosh q.1 := Real.cosh_pos q.1
  have hcos_a : Real.cos a = (Real.cosh q.1)⁻¹ := by
    rw [show a = Real.arctan (Real.sinh |q.1|) from rfl, Real.cos_arctan]
    have hsq : 1 + Real.sinh |q.1| ^ 2 = Real.cosh q.1 ^ 2 := by
      rw [← Real.cosh_sq', Real.cosh_abs]
    rw [hsq, Real.sqrt_sq hch_pos.le, one_div]
  have hcos_pa : Real.cos (Real.pi - a) = -(Real.cosh q.1)⁻¹ := by rw [Real.cos_pi_sub, hcos_a]
  rw [mem_expImage_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have hφ_pos : 0 < q.2 := lt_of_le_of_lt ha_nonneg h1
    have hφ_lt : q.2 < Real.pi := lt_of_lt_of_le h2 (by linarith)
    have hφ_mem : q.2 ∈ Icc 0 Real.pi := ⟨hφ_pos.le, hφ_lt.le⟩
    have hc1 : Real.cos q.2 < (Real.cosh q.1)⁻¹ := by
      rw [← hcos_a]; exact Real.strictAntiOn_cos ha_mem hφ_mem h1
    have hc2 : -(Real.cosh q.1)⁻¹ < Real.cos q.2 := by
      rw [← hcos_pa]; exact Real.strictAntiOn_cos hφ_mem hpa_mem h2
    refine ⟨abs_lt.mpr ⟨?_, ?_⟩, hφ_pos, hφ_lt⟩
    · have h := mul_lt_mul_of_pos_left hc2 hch_pos
      rwa [mul_neg, mul_inv_cancel₀ hch_pos.ne'] at h
    · have h := mul_lt_mul_of_pos_left hc1 hch_pos
      rwa [mul_inv_cancel₀ hch_pos.ne'] at h
  · rintro ⟨habs, hφ_pos, hφ_lt⟩
    rcases abs_lt.mp habs with ⟨hlo, hhi⟩
    have hφ_mem : q.2 ∈ Icc 0 Real.pi := ⟨hφ_pos.le, hφ_lt.le⟩
    have hc1 : Real.cos q.2 < Real.cos a := by
      rw [hcos_a]
      have h := mul_lt_mul_of_pos_left hhi (inv_pos.mpr hch_pos)
      rwa [← mul_assoc, inv_mul_cancel₀ hch_pos.ne', one_mul, mul_one] at h
    have hc2 : Real.cos (Real.pi - a) < Real.cos q.2 := by
      rw [hcos_pa]
      have h := mul_lt_mul_of_pos_left hlo (inv_pos.mpr hch_pos)
      rwa [← mul_assoc, inv_mul_cancel₀ hch_pos.ne', one_mul, mul_neg, mul_one] at h
    refine ⟨?_, ?_⟩
    · by_contra hle
      exact (not_lt_of_ge (Real.strictAntiOn_cos.antitoneOn hφ_mem ha_mem (not_lt.mp hle))) hc1
    · by_contra hle
      exact (not_lt_of_ge (Real.strictAntiOn_cos.antitoneOn hpa_mem hφ_mem (not_lt.mp hle))) hc2

theorem isOpen_expParamDomain : IsOpen expParamDomain :=
  (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const)

theorem isOpen_expHalfDomain : IsOpen expHalfDomain :=
  (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const)

theorem isOpen_intermediateRange : IsOpen intermediateRange :=
  isOpen_lt (continuous_abs.comp continuous_fst) continuous_snd

theorem isOpen_expImage : IsOpen expImage := by
  have hc : Continuous (fun q : ℝ × ℝ ↦ Real.arctan (Real.sinh |q.1|)) :=
    Real.continuous_arctan.comp (Real.continuous_sinh.comp (continuous_abs.comp continuous_fst))
  exact (isOpen_lt hc continuous_snd).inter (isOpen_lt continuous_snd (continuous_const.sub hc))

/-- Open-set bundle for `expParamDomain` carrying the canonical open-submanifold structure. -/
def expParamDomainOpens : TopologicalSpace.Opens (ℝ × ℝ) :=
  ⟨expParamDomain, isOpen_expParamDomain⟩

/-- Open-set bundle for `expHalfDomain` carrying the canonical open-submanifold structure. -/
def expHalfDomainOpens : TopologicalSpace.Opens (ℝ × ℝ) :=
  ⟨expHalfDomain, isOpen_expHalfDomain⟩

/-- Open-set bundle for `intermediateRange` carrying the canonical open-submanifold structure. -/
def intermediateRangeOpens : TopologicalSpace.Opens (ℝ × ℝ) :=
  ⟨intermediateRange, isOpen_intermediateRange⟩

/-- Open-set bundle for `expImage` carrying the canonical open-submanifold structure. -/
def expImageOpens : TopologicalSpace.Opens (ℝ × ℝ) :=
  ⟨expImage, isOpen_expImage⟩

@[simp] theorem coe_expParamDomainOpens :
    (expParamDomainOpens : Set (ℝ × ℝ)) = expParamDomain := by rfl
@[simp] theorem coe_expHalfDomainOpens :
    (expHalfDomainOpens : Set (ℝ × ℝ)) = expHalfDomain := by rfl
@[simp] theorem coe_intermediateRangeOpens :
    (intermediateRangeOpens : Set (ℝ × ℝ)) = intermediateRange := by rfl
@[simp] theorem coe_expImageOpens :
    (expImageOpens : Set (ℝ × ℝ)) = expImage := by rfl
@[simp] theorem mem_expParamDomainOpens_iff (p : ℝ × ℝ) :
    p ∈ expParamDomainOpens ↔ p ∈ expParamDomain := by rfl
@[simp] theorem mem_expHalfDomainOpens_iff (p : ℝ × ℝ) :
    p ∈ expHalfDomainOpens ↔ p ∈ expHalfDomain := by rfl
@[simp] theorem mem_intermediateRangeOpens_iff (w : ℝ × ℝ) :
    w ∈ intermediateRangeOpens ↔ w ∈ intermediateRange := by rfl
@[simp] theorem mem_expImageOpens_iff (q : ℝ × ℝ) :
    q ∈ expImageOpens ↔ q ∈ expImage := by rfl

/-- Non-vacuity witnesses for `expParamDomain` and `expImage`. -/
theorem mem_expParamDomain_and_expImage_half_pi :
    ((0 : ℝ), Real.pi / 2) ∈ expParamDomain ∧ ((0 : ℝ), Real.pi / 2) ∈ expImage := by
  refine ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
  rw [mem_expImage_iff_cosh_cos]
  simp [Real.pi_pos]

/-! ### 2. Half-Domain Intermediate Diffeomorphism `A ≃^∞ B` -/

/-- Forward intermediate map `A → B`, `(ψ₀, t) ↦ (sinh ψ₀ sin t, cosh ψ₀ tan t)`. -/
def adsHalfXY (p : ℝ × ℝ) : ℝ × ℝ :=
  (Real.sinh p.1 * Real.sin p.2, Real.cosh p.1 * Real.tan p.2)

/-- Explicit inverse intermediate map `B → A`. -/
def adsHalfXYInv (w : ℝ × ℝ) : ℝ × ℝ :=
  (Real.arsinh (w.1 * Real.sqrt ((1 + w.2 ^ 2) / (w.2 ^ 2 - w.1 ^ 2))),
    Real.arcsin (Real.sqrt ((w.2 ^ 2 - w.1 ^ 2) / (1 + w.2 ^ 2))))

theorem adsHalfXY_def :
    adsHalfXY = fun p ↦ (Real.sinh p.1 * Real.sin p.2, Real.cosh p.1 * Real.tan p.2) := by rfl
theorem adsHalfXYInv_def : adsHalfXYInv = fun w ↦
    (Real.arsinh (w.1 * Real.sqrt ((1 + w.2 ^ 2) / (w.2 ^ 2 - w.1 ^ 2))),
      Real.arcsin (Real.sqrt ((w.2 ^ 2 - w.1 ^ 2) / (1 + w.2 ^ 2)))) := by rfl
@[simp] theorem adsHalfXY_apply (p : ℝ × ℝ) :
    adsHalfXY p = (Real.sinh p.1 * Real.sin p.2, Real.cosh p.1 * Real.tan p.2) := by rfl
@[simp] theorem adsHalfXYInv_apply (w : ℝ × ℝ) : adsHalfXYInv w =
    (Real.arsinh (w.1 * Real.sqrt ((1 + w.2 ^ 2) / (w.2 ^ 2 - w.1 ^ 2))),
      Real.arcsin (Real.sqrt ((w.2 ^ 2 - w.1 ^ 2) / (1 + w.2 ^ 2)))) := by rfl

private theorem intermediateRange_pos_parts {w : ℝ × ℝ} (hw : w ∈ intermediateRange) :
    0 < w.2 ∧ 0 < w.2 ^ 2 - w.1 ^ 2 ∧ 0 < 1 + w.2 ^ 2 ∧
      (w.2 ^ 2 - w.1 ^ 2) / (1 + w.2 ^ 2) < 1 := by
  have hy : 0 < w.2 := lt_of_le_of_lt (abs_nonneg w.1) hw
  have hsq : w.1 ^ 2 < w.2 ^ 2 := by
    rw [← sq_abs w.1]; exact sq_lt_sq' (by linarith [abs_nonneg w.1]) hw
  have hden : 0 < 1 + w.2 ^ 2 := by positivity
  refine ⟨hy, by linarith, hden, ?_⟩
  rw [div_lt_one hden]; nlinarith [sq_nonneg w.1]

theorem adsHalfXY_mapsTo : MapsTo adsHalfXY expHalfDomain intermediateRange := by
  intro p hp
  rw [mem_intermediateRange_iff, adsHalfXY_apply]
  have hsin : 0 < Real.sin p.2 :=
    Real.sin_pos_of_pos_of_lt_pi hp.1 (by linarith [hp.2, Real.pi_pos])
  have hcos : 0 < Real.cos p.2 :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hp.1, Real.pi_pos], hp.2⟩
  have hcos_le : Real.cos p.2 ≤ 1 := Real.cos_le_one p.2
  have hsh_lt : |Real.sinh p.1| < Real.cosh p.1 :=
    abs_lt_of_sq_lt_sq (by linarith [Real.cosh_sq_sub_sinh_sq p.1]) (Real.cosh_pos p.1).le
  have h1 : |Real.sinh p.1 * Real.sin p.2| < Real.cosh p.1 * Real.sin p.2 := by
    rw [abs_mul, abs_of_pos hsin]; exact mul_lt_mul_of_pos_right hsh_lt hsin
  have h2 : Real.cosh p.1 * Real.sin p.2 ≤ Real.cosh p.1 * Real.tan p.2 := by
    rw [Real.tan_eq_sin_div_cos]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hcos).mpr (by nlinarith)) (Real.cosh_pos p.1).le
  exact lt_of_lt_of_le h1 h2

theorem adsHalfXYInv_mapsTo : MapsTo adsHalfXYInv intermediateRange expHalfDomain := by
  intro w hw
  rcases intermediateRange_pos_parts hw with ⟨_, hnum, hden, hlt⟩
  have hr_pos : 0 < (w.2 ^ 2 - w.1 ^ 2) / (1 + w.2 ^ 2) := div_pos hnum hden
  have hsq_pos : 0 < Real.sqrt ((w.2 ^ 2 - w.1 ^ 2) / (1 + w.2 ^ 2)) := Real.sqrt_pos.mpr hr_pos
  have hsq_lt : Real.sqrt ((w.2 ^ 2 - w.1 ^ 2) / (1 + w.2 ^ 2)) < 1 :=
    (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hlt)
  rw [mem_expHalfDomain_iff, adsHalfXYInv_apply]
  exact ⟨Real.arcsin_pos.mpr hsq_pos, Real.arcsin_lt_pi_div_two.mpr hsq_lt⟩

theorem adsHalfXYInv_adsHalfXY : LeftInvOn adsHalfXYInv adsHalfXY expHalfDomain := by
  intro p hp
  have hsin : 0 < Real.sin p.2 :=
    Real.sin_pos_of_pos_of_lt_pi hp.1 (by linarith [hp.2, Real.pi_pos])
  have hcos : 0 < Real.cos p.2 :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hp.1, Real.pi_pos], hp.2⟩
  set X : ℝ := Real.sinh p.1 * Real.sin p.2
  set Y : ℝ := Real.cosh p.1 * Real.tan p.2
  set D : ℝ := 1 + Real.sinh p.1 ^ 2 * Real.sin p.2 ^ 2
  have hD : 0 < D := by positivity
  have h1Y : 1 + Y ^ 2 = D / Real.cos p.2 ^ 2 := by
    dsimp only [Y, D]; rw [Real.tan_eq_sin_div_cos]; field_simp [hcos.ne']
    nlinarith [Real.cos_sq_add_sin_sq p.2, Real.cosh_sq' p.1]
  have hYX : Y ^ 2 - X ^ 2 = Real.sin p.2 ^ 2 * D / Real.cos p.2 ^ 2 := by
    dsimp only [X, Y, D]; rw [Real.tan_eq_sin_div_cos]; field_simp [hcos.ne']
    nlinarith [Real.cos_sq_add_sin_sq p.2, Real.cosh_sq' p.1]
  have hratio1 : (Y ^ 2 - X ^ 2) / (1 + Y ^ 2) = Real.sin p.2 ^ 2 := by
    rw [hYX, h1Y]; field_simp [hD.ne', hcos.ne']
  have hratio2 : (1 + Y ^ 2) / (Y ^ 2 - X ^ 2) = (Real.sin p.2)⁻¹ ^ 2 := by
    rw [h1Y, hYX]; field_simp [hD.ne', hcos.ne', hsin.ne']
  rw [adsHalfXY_apply, adsHalfXYInv_apply]
  refine Prod.ext ?_ ?_
  · change Real.arsinh (X * Real.sqrt ((1 + Y ^ 2) / (Y ^ 2 - X ^ 2))) = p.1
    rw [hratio2, Real.sqrt_sq (inv_nonneg.mpr hsin.le)]
    have hX : X * (Real.sin p.2)⁻¹ = Real.sinh p.1 := by dsimp only [X]; field_simp [hsin.ne']
    rw [hX, Real.arsinh_sinh]
  · change Real.arcsin (Real.sqrt ((Y ^ 2 - X ^ 2) / (1 + Y ^ 2))) = p.2
    rw [hratio1, Real.sqrt_sq hsin.le,
      Real.arcsin_sin (by linarith [hp.1, Real.pi_pos]) hp.2.le]

theorem adsHalfXY_adsHalfXYInv : RightInvOn adsHalfXYInv adsHalfXY intermediateRange := by
  intro w hw
  rcases intermediateRange_pos_parts hw with ⟨hy, hnum, hden, hlt⟩
  set r : ℝ := (w.2 ^ 2 - w.1 ^ 2) / (1 + w.2 ^ 2)
  have hr_pos : 0 < r := div_pos hnum hden
  set s : ℝ := Real.sqrt r
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hr_pos
  have hs_le : s ≤ 1 := (Real.sqrt_le_one).mpr hlt.le
  have hsqrt_inv : Real.sqrt ((1 + w.2 ^ 2) / (w.2 ^ 2 - w.1 ^ 2)) = s⁻¹ := by
    rw [show (1 + w.2 ^ 2) / (w.2 ^ 2 - w.1 ^ 2) = r⁻¹ from (inv_div _ _).symm, Real.sqrt_inv]
  have h1_sub : 1 - r = (1 + w.1 ^ 2) / (1 + w.2 ^ 2) := by
    dsimp only [r]; field_simp [hden.ne']; ring
  have h1_sub_pos : 0 < 1 - r := by linarith
  rw [adsHalfXYInv_apply, adsHalfXY_apply]
  refine Prod.ext ?_ ?_
  · change Real.sinh (Real.arsinh (w.1 * Real.sqrt ((1 + w.2 ^ 2) / (w.2 ^ 2 - w.1 ^ 2)))) *
      Real.sin (Real.arcsin s) = w.1
    rw [hsqrt_inv, Real.sinh_arsinh, Real.sin_arcsin (by linarith) hs_le]
    field_simp [hs_pos.ne']
  · change Real.cosh (Real.arsinh (w.1 * Real.sqrt ((1 + w.2 ^ 2) / (w.2 ^ 2 - w.1 ^ 2)))) *
      Real.tan (Real.arcsin s) = w.2
    rw [hsqrt_inv, Real.cosh_arsinh, Real.tan_eq_sin_div_cos,
      Real.sin_arcsin (by linarith) hs_le, Real.cos_arcsin, Real.sq_sqrt hr_pos.le]
    have hch_arg : 1 + (w.1 * s⁻¹) ^ 2 = w.2 ^ 2 * (1 - r) / r := by
      rw [mul_pow, inv_pow, Real.sq_sqrt hr_pos.le, h1_sub]
      dsimp only [r]; field_simp [hnum.ne', hden.ne']; ring
    rw [hch_arg, Real.sqrt_div (by positivity), Real.sqrt_mul (sq_nonneg w.2),
      Real.sqrt_sq hy.le, show Real.sqrt r = s from rfl]
    have hcos_pos : 0 < Real.sqrt (1 - r) := Real.sqrt_pos.mpr h1_sub_pos
    field_simp [hs_pos.ne', hcos_pos.ne']

theorem contDiffOn_adsHalfXY : ContDiffOn ℝ ∞ adsHalfXY expHalfDomain := by
  intro p hp
  have hcos : Real.cos p.2 ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hp.1, Real.pi_pos], hp.2⟩).ne'
  have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ Real.sinh q.1 * Real.sin q.2) p :=
    ((Real.contDiff_sinh.comp contDiff_fst).mul (Real.contDiff_sin.comp contDiff_snd)).contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ Real.cosh q.1 * Real.tan q.2) p := by
    have hfun : (fun q : ℝ × ℝ ↦ Real.cosh q.1 * Real.tan q.2) =
        fun q : ℝ × ℝ ↦ Real.cosh q.1 * (Real.sin q.2 / Real.cos q.2) :=
      funext fun q ↦ by rw [Real.tan_eq_sin_div_cos]
    rw [hfun]
    exact ((Real.contDiff_cosh.comp contDiff_fst).contDiffAt).mul
      (((Real.contDiff_sin.comp contDiff_snd).contDiffAt).div
        ((Real.contDiff_cos.comp contDiff_snd).contDiffAt) hcos)
  rw [adsHalfXY_def]
  exact (h1.prodMk h2).contDiffWithinAt

theorem contDiffOn_adsHalfXYInv : ContDiffOn ℝ ∞ adsHalfXYInv intermediateRange := by
  intro w hw
  rcases intermediateRange_pos_parts hw with ⟨_, hnum, hden, hlt⟩
  have hnum_cd : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ ↦ z.2 ^ 2 - z.1 ^ 2) w :=
    ((contDiff_snd.pow 2).sub (contDiff_fst.pow 2)).contDiffAt
  have hden_cd : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ ↦ 1 + z.2 ^ 2) w :=
    (contDiff_const.add (contDiff_snd.pow 2)).contDiffAt
  have hq1_pos : 0 < (1 + w.2 ^ 2) / (w.2 ^ 2 - w.1 ^ 2) := div_pos hden hnum
  have hq2_pos : 0 < (w.2 ^ 2 - w.1 ^ 2) / (1 + w.2 ^ 2) := div_pos hnum hden
  have hsqrt1_cd :
      ContDiffAt ℝ ∞ (fun z : ℝ × ℝ ↦ Real.sqrt ((1 + z.2 ^ 2) / (z.2 ^ 2 - z.1 ^ 2))) w :=
    (Real.contDiffAt_sqrt hq1_pos.ne').comp w (hden_cd.div hnum_cd hnum.ne')
  have hsqrt2_cd :
      ContDiffAt ℝ ∞ (fun z : ℝ × ℝ ↦ Real.sqrt ((z.2 ^ 2 - z.1 ^ 2) / (1 + z.2 ^ 2))) w :=
    (Real.contDiffAt_sqrt hq2_pos.ne').comp w (hnum_cd.div hden_cd hden.ne')
  have hsq_pos : 0 < Real.sqrt ((w.2 ^ 2 - w.1 ^ 2) / (1 + w.2 ^ 2)) :=
    Real.sqrt_pos.mpr hq2_pos
  have hsq_lt : Real.sqrt ((w.2 ^ 2 - w.1 ^ 2) / (1 + w.2 ^ 2)) < 1 :=
    (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hlt)
  have h1 : ContDiffAt ℝ ∞
      (fun z : ℝ × ℝ ↦ Real.arsinh (z.1 * Real.sqrt ((1 + z.2 ^ 2) / (z.2 ^ 2 - z.1 ^ 2)))) w :=
    Real.contDiff_arsinh.contDiffAt.comp w (contDiff_fst.contDiffAt.mul hsqrt1_cd)
  have h2 : ContDiffAt ℝ ∞
      (fun z : ℝ × ℝ ↦ Real.arcsin (Real.sqrt ((z.2 ^ 2 - z.1 ^ 2) / (1 + z.2 ^ 2)))) w :=
    ContDiffAt.comp (g := Real.arcsin) w (Real.contDiffAt_arcsin (by linarith) hsq_lt.ne) hsqrt2_cd
  rw [adsHalfXYInv_def]
  exact (h1.prodMk h2).contDiffWithinAt

private def diffeomorphOfContDiffOn (U V : TopologicalSpace.Opens (ℝ × ℝ))
    (f g : ℝ × ℝ → ℝ × ℝ) (hfU : MapsTo f U V) (hgV : MapsTo g V U)
    (hleft : LeftInvOn g f U) (hright : RightInvOn g f V)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g V) :
    Diffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) U V ∞ where
  toFun x := ⟨f x.1, hfU x.2⟩
  invFun y := ⟨g y.1, hgV y.2⟩
  left_inv x := Subtype.ext (hleft x.2)
  right_inv y := Subtype.ext (hright y.2)
  contMDiff_toFun x := by
    change ChartedSpace.LiftPropWithinAt
      (ContDiffWithinAtProp 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞)
      (fun u : U ↦ (⟨f u.1, hfU u.2⟩ : V)) Set.univ x
    rw [← ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff]
    change ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun u : U ↦ f u.1) x
    rw [contMDiffAt_subtype_iff, contMDiffAt_iff_contDiffAt]
    exact hf.contDiffAt (U.isOpen.mem_nhds x.2)
  contMDiff_invFun y := by
    change ChartedSpace.LiftPropWithinAt
      (ContDiffWithinAtProp 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞)
      (fun v : V ↦ (⟨g v.1, hgV v.2⟩ : U)) Set.univ y
    rw [← ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff]
    change ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun v : V ↦ g v.1) y
    rw [contMDiffAt_subtype_iff, contMDiffAt_iff_contDiffAt]
    exact hg.contDiffAt (V.isOpen.mem_nhds y.2)

/-- Smooth (`C^∞`) diffeomorphism between `A = expHalfDomain` and `B = intermediateRange`. -/
def adsHalfXYDiffeomorph :
    Diffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) expHalfDomainOpens intermediateRangeOpens ∞ :=
  diffeomorphOfContDiffOn expHalfDomainOpens intermediateRangeOpens adsHalfXY adsHalfXYInv
    adsHalfXY_mapsTo adsHalfXYInv_mapsTo adsHalfXYInv_adsHalfXY adsHalfXY_adsHalfXYInv
    contDiffOn_adsHalfXY contDiffOn_adsHalfXYInv

@[simp] theorem coe_adsHalfXYDiffeomorph_apply (p : expHalfDomainOpens) :
    ((adsHalfXYDiffeomorph p : intermediateRangeOpens) : ℝ × ℝ) = adsHalfXY p.1 := by rfl

@[simp] theorem coe_adsHalfXYDiffeomorph_symm_apply (w : intermediateRangeOpens) :
    ((adsHalfXYDiffeomorph.symm w : expHalfDomainOpens) : ℝ × ℝ) = adsHalfXYInv w.1 := by rfl

/-! ### 3. Exponential Map `adsExp`, Global Smoothness, and Erratum 1 -/

/-- The exponential map `Exp(ψ₀, t) = normalCurve ψ₀ t` on `ℝ × ℝ`. -/
def adsExp (p : ℝ × ℝ) : ℝ × ℝ := normalCurve p.1 p.2

theorem adsExp_def : adsExp = fun p ↦ normalCurve p.1 p.2 := by rfl
@[simp] theorem adsExp_apply (p : ℝ × ℝ) : adsExp p = normalCurve p.1 p.2 := by rfl

/-- Piecewise `arctan-tan` formula for `adsExp` on `A' = ℝ × (0, π)`. -/
theorem adsExp_eq_piecewise {p : ℝ × ℝ} (hp : p ∈ expParamDomain) :
    adsExp p =
      (Real.arsinh (Real.sinh p.1 * Real.sin p.2),
        if p.2 < Real.pi / 2 then Real.arctan (Real.cosh p.1 * Real.tan p.2)
        else if p.2 = Real.pi / 2 then Real.pi / 2
        else Real.pi - Real.arctan (Real.cosh p.1 * Real.tan (Real.pi - p.2))) := by
  rw [adsExp_apply, normalCurve_apply, normalTheta_apply]
  refine Prod.ext rfl ?_
  split_ifs with h1 h2
  · exact normalPhi_eq_arctan_tan p.1 ⟨by linarith [hp.1, Real.pi_pos], h1⟩
  · rw [h2, normalPhi_pi_div_two]
  · have hgt : Real.pi / 2 < p.2 := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
    exact normalPhi_eq_pi_sub_arctan_tan p.1 ⟨hgt, hp.2⟩

theorem adsExp_at_half_pi (ψ₀ : ℝ) : adsExp (ψ₀, Real.pi / 2) = (ψ₀, Real.pi / 2) := by
  rw [adsExp_apply, normalCurve_apply, normalTheta_apply, Real.sin_pi_div_two, mul_one,
    Real.arsinh_sinh, normalPhi_pi_div_two]

private theorem cos_div_denom_abs_lt_one (ψ₀ : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 Real.pi) :
    |Real.cos t / Real.sqrt (1 + Real.sinh ψ₀ ^ 2 * Real.sin t ^ 2)| < 1 := by
  set D : ℝ := Real.sqrt (1 + Real.sinh ψ₀ ^ 2 * Real.sin t ^ 2)
  have hd : 0 < 1 + Real.sinh ψ₀ ^ 2 * Real.sin t ^ 2 := by positivity
  have hD : 0 < D := Real.sqrt_pos.mpr hd
  have hsin : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  rw [abs_div, abs_of_pos hD, div_lt_one hD]
  have hsq : Real.cos t ^ 2 < D ^ 2 := by
    rw [Real.sq_sqrt hd.le]
    nlinarith [Real.cos_sq_add_sin_sq t, sq_pos_of_pos hsin, sq_nonneg (Real.sinh ψ₀)]
  exact abs_lt_of_sq_lt_sq hsq hD.le

/-- Global `arccos` representation of `normalPhi` on `[0, π]`:
`normalPhi ψ₀ t = arccos (cos t / √(1 + sinh² ψ₀ sin² t))`. -/
theorem normalPhi_eq_arccos (ψ₀ : ℝ) {t : ℝ} (ht : t ∈ Icc 0 Real.pi) :
    normalPhi ψ₀ t =
      Real.arccos (Real.cos t / Real.sqrt (1 + Real.sinh ψ₀ ^ 2 * Real.sin t ^ 2)) := by
  have hIoo : ∀ s ∈ Ioo 0 Real.pi,
      normalPhi ψ₀ s =
        Real.arccos (Real.cos s / Real.sqrt (1 + Real.sinh ψ₀ ^ 2 * Real.sin s ^ 2)) := by
    intro s hs
    have hdiff : ∀ τ ∈ Ioo 0 Real.pi,
        HasDerivAt (fun u ↦ normalPhi ψ₀ u -
          Real.arccos (Real.cos u / Real.sqrt (1 + Real.sinh ψ₀ ^ 2 * Real.sin u ^ 2))) 0 τ := by
      intro τ hτ
      have hd_pos : 0 < 1 + Real.sinh ψ₀ ^ 2 * Real.sin τ ^ 2 := by positivity
      set D : ℝ := Real.sqrt (1 + Real.sinh ψ₀ ^ 2 * Real.sin τ ^ 2)
      have hD_pos : 0 < D := Real.sqrt_pos.mpr hd_pos
      have hD2 : D ^ 2 = 1 + Real.sinh ψ₀ ^ 2 * Real.sin τ ^ 2 := Real.sq_sqrt hd_pos.le
      have hsin_pos : 0 < Real.sin τ := Real.sin_pos_of_pos_of_lt_pi hτ.1 hτ.2
      have hden : HasDerivAt (fun u ↦ Real.sqrt (1 + Real.sinh ψ₀ ^ 2 * Real.sin u ^ 2))
          (Real.sinh ψ₀ ^ 2 * Real.sin τ * Real.cos τ / D) τ := by
        have hs2 : HasDerivAt (fun u ↦ Real.sin u ^ 2) (2 * Real.sin τ * Real.cos τ) τ := by
          have h := (Real.hasDerivAt_sin τ).pow 2
          rwa [show (2 : ℕ) * Real.sin τ ^ (2 - 1) * Real.cos τ = 2 * Real.sin τ * Real.cos τ by
            simp] at h
        have h := ((hs2.const_mul (Real.sinh ψ₀ ^ 2)).const_add 1).sqrt hd_pos.ne'
        rwa [show Real.sinh ψ₀ ^ 2 * (2 * Real.sin τ * Real.cos τ) / (2 * D) =
          Real.sinh ψ₀ ^ 2 * Real.sin τ * Real.cos τ / D by ring] at h
      have hquot := (Real.hasDerivAt_cos τ).div hden hD_pos.ne'
      rcases abs_lt.mp (cos_div_denom_abs_lt_one ψ₀ hτ) with ⟨hlo, hhi⟩
      have hsub := (hasDerivAt_normalPhi ψ₀ τ).sub
        ((Real.hasDerivAt_arccos hlo.ne' hhi.ne).comp τ hquot)
      have h1_sub : 1 - (Real.cos τ / D) ^ 2 = (Real.cosh ψ₀ * Real.sin τ / D) ^ 2 := by
        field_simp [hD_pos.ne']
        nlinarith [Real.cos_sq_add_sin_sq τ, Real.cosh_sq' ψ₀]
      have hsqrt_1_sub : Real.sqrt (1 - (Real.cos τ / D) ^ 2) = Real.cosh ψ₀ * Real.sin τ / D := by
        rw [h1_sub, Real.sqrt_sq (by positivity)]
      have hzero : Real.cosh (normalPsi ψ₀ τ) / Real.cosh (normalTheta ψ₀ τ) -
          -(1 / Real.sqrt (1 - (Real.cos τ / D) ^ 2)) *
            ((-Real.sin τ * D - Real.cos τ * (Real.sinh ψ₀ ^ 2 * Real.sin τ * Real.cos τ / D)) /
              D ^ 2) = 0 := by
        rw [cosh_normalPsi, div_div, ← sq, cosh_normalTheta, Real.sq_sqrt hd_pos.le, hsqrt_1_sub]
        field_simp [hD_pos.ne', (Real.cosh_pos ψ₀).ne', hsin_pos.ne', hd_pos.ne']
        nlinarith [Real.cos_sq_add_sin_sq τ, Real.cosh_sq' ψ₀]
      rwa [hzero] at hsub
    have hmid : Real.pi / 2 ∈ Ioo 0 Real.pi :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have h := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (f := fun u ↦ normalPhi ψ₀ u -
        Real.arccos (Real.cos u / Real.sqrt (1 + Real.sinh ψ₀ ^ 2 * Real.sin u ^ 2)))
      (fun r hr ↦ (hdiff r hr).differentiableAt.differentiableWithinAt)
      (fun r hr ↦ (hdiff r hr).deriv) hs hmid
    simp only [normalPhi_pi_div_two, Real.cos_pi_div_two, zero_div, Real.arccos_zero, sub_self] at h
    linarith
  rcases eq_or_lt_of_le ht.1 with rfl | hpos
  · simp [normalPhi_zero]
  · rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · simp [normalPhi_pi]
    · exact hIoo t ⟨hpos, hlt⟩

/-- Fundamental cosine identity along normal extremals on `[0, π]`:
`cosh (normalTheta ψ₀ t) * cos (normalPhi ψ₀ t) = cos t`. -/
theorem cosh_normalTheta_mul_cos_normalPhi (ψ₀ : ℝ) {t : ℝ} (ht : t ∈ Icc 0 Real.pi) :
    Real.cosh (normalTheta ψ₀ t) * Real.cos (normalPhi ψ₀ t) = Real.cos t := by
  rw [normalPhi_eq_arccos ψ₀ ht, cosh_normalTheta]
  set D : ℝ := Real.sqrt (1 + Real.sinh ψ₀ ^ 2 * Real.sin t ^ 2)
  have hd : 0 < 1 + Real.sinh ψ₀ ^ 2 * Real.sin t ^ 2 := by positivity
  have hD : 0 < D := Real.sqrt_pos.mpr hd
  have hD_ge : 1 ≤ D := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (Real.sinh ψ₀ * Real.sin t)])
  have hle1 : Real.cos t / D ≤ 1 := (div_le_one hD).mpr ((Real.cos_le_one t).trans hD_ge)
  have hge1 : -1 ≤ Real.cos t / D := (le_div_iff₀ hD).mpr (by linarith [Real.neg_one_le_cos t])
  rw [Real.cos_arccos hge1 hle1]; field_simp [hD.ne']

/-- Joint global `C^∞` smoothness of the exponential map `adsExp` on all of `ℝ × ℝ`. -/
theorem contDiff_adsExp : ContDiff ℝ ∞ adsExp := by
  have h1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ (adsExp p).1) := by
    have heq : (fun p : ℝ × ℝ ↦ (adsExp p).1) =
        fun p : ℝ × ℝ ↦ Real.arsinh (Real.sinh p.1 * Real.sin p.2) :=
      funext fun p ↦ by rw [adsExp_apply, normalCurve_apply, normalTheta_apply]
    rw [heq]
    exact Real.contDiff_arsinh.comp
      ((Real.contDiff_sinh.comp contDiff_fst).mul (Real.contDiff_sin.comp contDiff_snd))
  have h2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ (adsExp p).2) := by
    rw [contDiff_iff_contDiffAt]
    intro p₀
    set k : ℤ := ⌊p₀.2 / Real.pi⌋
    have hlo : (k : ℝ) * Real.pi ≤ p₀.2 := (le_div_iff₀ Real.pi_pos).mp (Int.floor_le _)
    have hhi : p₀.2 < ((k : ℝ) + 1) * Real.pi :=
      (div_lt_iff₀ Real.pi_pos).mp (Int.lt_floor_add_one _)
    by_cases hgt : (k : ℝ) * Real.pi < p₀.2
    · let g : ℝ × ℝ → ℝ := fun p ↦ (k : ℝ) * Real.pi +
        Real.arccos (Real.cos (p.2 - (k : ℝ) * Real.pi) /
          Real.sqrt (1 + Real.sinh p.1 ^ 2 * Real.sin (p.2 - (k : ℝ) * Real.pi) ^ 2))
      have hev : (fun p : ℝ × ℝ ↦ (adsExp p).2) =ᶠ[𝓝 p₀] g := by
        have hopen : IsOpen {p : ℝ × ℝ | (k : ℝ) * Real.pi < p.2 ∧ p.2 < ((k : ℝ) + 1) * Real.pi} :=
          (isOpen_lt continuous_const continuous_snd).inter
            (isOpen_lt continuous_snd continuous_const)
        filter_upwards [hopen.mem_nhds ⟨hgt, hhi⟩] with p hp
        rw [adsExp_apply, normalCurve_apply]
        have hr : p.2 - (k : ℝ) * Real.pi ∈ Icc 0 Real.pi :=
          ⟨by linarith [hp.1], by linarith [hp.2]⟩
        rw [show p.2 = (p.2 - (k : ℝ) * Real.pi) + (k : ℝ) * Real.pi by ring,
          normalPhi_add_int_mul_pi, normalPhi_eq_arccos p.1 hr]
        dsimp only [g]; ring
      have hcd_g : ContDiffAt ℝ ∞ g p₀ := by
        have hshift : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦ p.2 - (k : ℝ) * Real.pi) p₀ :=
          (contDiff_snd.sub contDiff_const).contDiffAt
        have hnum := Real.contDiff_cos.contDiffAt.comp p₀ hshift
        have hin : ContDiffAt ℝ ∞
            (fun p : ℝ × ℝ ↦ 1 + Real.sinh p.1 ^ 2 * Real.sin (p.2 - (k : ℝ) * Real.pi) ^ 2) p₀ :=
          (contDiff_const.add (((Real.contDiff_sinh.comp contDiff_fst).pow 2).mul
            ((Real.contDiff_sin.comp (contDiff_snd.sub contDiff_const)).pow 2))).contDiffAt
        have hd_pos : 0 < 1 + Real.sinh p₀.1 ^ 2 * Real.sin (p₀.2 - (k : ℝ) * Real.pi) ^ 2 := by
          positivity
        have hden := (Real.contDiffAt_sqrt hd_pos.ne').comp p₀ hin
        have hq := hnum.div hden (Real.sqrt_pos.mpr hd_pos).ne'
        rcases abs_lt.mp (cos_div_denom_abs_lt_one p₀.1 (t := p₀.2 - (k : ℝ) * Real.pi)
          ⟨by linarith, by linarith⟩) with ⟨hlo', hhi'⟩
        exact contDiffAt_const.add
          (ContDiffAt.comp (g := Real.arccos) p₀ (Real.contDiffAt_arccos hlo'.ne' hhi'.ne) hq)
      exact hcd_g.congr_of_eventuallyEq hev
    · have heq : p₀.2 = (k : ℝ) * Real.pi := le_antisymm (not_lt.mp hgt) hlo
      let g : ℝ × ℝ → ℝ := fun p ↦ (k : ℝ) * Real.pi +
        Real.arctan (Real.cosh p.1 *
          (Real.sin (p.2 - (k : ℝ) * Real.pi) / Real.cos (p.2 - (k : ℝ) * Real.pi)))
      have hev : (fun p : ℝ × ℝ ↦ (adsExp p).2) =ᶠ[𝓝 p₀] g := by
        have hopen : IsOpen {p : ℝ × ℝ |
            (k : ℝ) * Real.pi - Real.pi / 2 < p.2 ∧ p.2 < (k : ℝ) * Real.pi + Real.pi / 2} :=
          (isOpen_lt continuous_const continuous_snd).inter
            (isOpen_lt continuous_snd continuous_const)
        filter_upwards [hopen.mem_nhds ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩]
          with p hp
        rw [adsExp_apply, normalCurve_apply]
        have hr : p.2 - (k : ℝ) * Real.pi ∈ Ioo (-Real.pi / 2) (Real.pi / 2) :=
          ⟨by linarith [hp.1], by linarith [hp.2]⟩
        rw [show p.2 = (p.2 - (k : ℝ) * Real.pi) + (k : ℝ) * Real.pi by ring,
          normalPhi_add_int_mul_pi, normalPhi_eq_arctan_tan p.1 hr, Real.tan_eq_sin_div_cos]
        dsimp only [g]; ring
      have hcd_g : ContDiffAt ℝ ∞ g p₀ := by
        have hshift : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ p.2 - (k : ℝ) * Real.pi) :=
          contDiff_snd.sub contDiff_const
        have hcos_ne : Real.cos (p₀.2 - (k : ℝ) * Real.pi) ≠ 0 := by
          rw [heq, sub_self, Real.cos_zero]; exact one_ne_zero
        have htan := ((Real.contDiff_sin.comp hshift).contDiffAt (x := p₀)).div
          ((Real.contDiff_cos.comp hshift).contDiffAt (x := p₀)) hcos_ne
        exact contDiffAt_const.add
          (Real.contDiff_arctan.contDiffAt.comp p₀
            (((Real.contDiff_cosh.comp contDiff_fst).contDiffAt).mul htan))
      exact hcd_g.congr_of_eventuallyEq hev
  exact h1.prodMk h2

theorem contDiffOn_adsExp : ContDiffOn ℝ ∞ adsExp expParamDomain :=
  contDiff_adsExp.contDiffOn

/-- Forward mapping property: `adsExp` maps `A' = expParamDomain` into `C' = expImage`. -/
theorem adsExp_mapsTo : MapsTo adsExp expParamDomain expImage := by
  intro p hp
  rw [mem_expImage_iff_cosh_cos, adsExp_apply, normalCurve_apply]
  have hp_Icc : p.2 ∈ Icc 0 Real.pi := ⟨hp.1.le, hp.2.le⟩
  rw [cosh_normalTheta_mul_cos_normalPhi p.1 hp_Icc, normalPhi_eq_arccos p.1 hp_Icc]
  have habs_cos : |Real.cos p.2| < 1 := by
    rw [abs_lt]
    exact ⟨by simpa [Real.cos_pi] using Real.strictAntiOn_cos hp_Icc ⟨Real.pi_pos.le, le_rfl⟩ hp.2,
      by simpa [Real.cos_zero] using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ hp_Icc hp.1⟩
  rcases abs_lt.mp (cos_div_denom_abs_lt_one p.1 ⟨hp.1, hp.2⟩) with ⟨hlo, hhi⟩
  refine ⟨habs_cos, ?_, ?_⟩
  · simpa [Real.arccos_one] using Real.arccos_lt_arccos hlo.le hhi le_rfl
  · simpa [Real.arccos_neg_one] using Real.arccos_lt_arccos le_rfl hlo hhi.le

/-- Counterexample to the literal image set `paperExpImage` (which omits `|θ|`): `(-1, 0)` lies
in `paperExpImage`, yet lies outside the true image `expImage` and is never reached by
`normalCurve` from `A' = expParamDomain`. -/
theorem erratum_paperExpImage_counterexample :
    ((-1 : ℝ), (0 : ℝ)) ∈ paperExpImage ∧
      ((-1 : ℝ), (0 : ℝ)) ∉ expImage ∧
      ∀ p ∈ expParamDomain, normalCurve p.1 p.2 ≠ (-1, 0) := by
  have hsh_neg : Real.sinh (-1 : ℝ) < 0 := by simp
  have harc_neg : Real.arctan (Real.sinh (-1 : ℝ)) < 0 := by
    rw [← Real.arctan_zero]; exact Real.arctan_strictMono hsh_neg
  have hmem_paper : ((-1 : ℝ), (0 : ℝ)) ∈ paperExpImage := by
    rw [mem_paperExpImage_iff]; exact ⟨harc_neg, by linarith [Real.pi_pos]⟩
  have hnot_mem : ((-1 : ℝ), (0 : ℝ)) ∉ expImage := by
    rw [mem_expImage_iff_cosh_cos]; intro h; exact lt_irrefl 0 h.2.1
  refine ⟨hmem_paper, hnot_mem, fun p hp heq ↦ hnot_mem ?_⟩
  rw [← heq]; exact adsExp_mapsTo hp

/-! ### 4. Global Smooth Inverse `adsExpInv`, Piecewise Formulas, and Limits at `φ = π / 2` -/

/-- Timelike parameter component `t(θ, φ) = arccos (cosh θ * cos φ)` of `adsExpInv`. -/
def adsExpInvTime (q : ℝ × ℝ) : ℝ :=
  Real.arccos (Real.cosh q.1 * Real.cos q.2)

/-- Initial-angle component `ψ₀(θ, φ) = arsinh (sinh θ / √(1 - (cosh θ * cos φ)²))` of
`adsExpInv`. -/
def adsExpInvPsi (q : ℝ × ℝ) : ℝ :=
  Real.arsinh (Real.sinh q.1 / Real.sqrt (1 - (Real.cosh q.1 * Real.cos q.2) ^ 2))

/-- Global real-analytic inverse `C' → A'` of `adsExp`. -/
def adsExpInv (q : ℝ × ℝ) : ℝ × ℝ :=
  (adsExpInvPsi q, adsExpInvTime q)

theorem adsExpInvTime_def :
    adsExpInvTime = fun q ↦ Real.arccos (Real.cosh q.1 * Real.cos q.2) := by rfl
theorem adsExpInvPsi_def : adsExpInvPsi = fun q ↦
    Real.arsinh (Real.sinh q.1 / Real.sqrt (1 - (Real.cosh q.1 * Real.cos q.2) ^ 2)) := by rfl
theorem adsExpInv_def : adsExpInv = fun q ↦ (adsExpInvPsi q, adsExpInvTime q) := by rfl
@[simp] theorem adsExpInvTime_apply (q : ℝ × ℝ) :
    adsExpInvTime q = Real.arccos (Real.cosh q.1 * Real.cos q.2) := by rfl
@[simp] theorem adsExpInvPsi_apply (q : ℝ × ℝ) : adsExpInvPsi q =
    Real.arsinh (Real.sinh q.1 / Real.sqrt (1 - (Real.cosh q.1 * Real.cos q.2) ^ 2)) := by rfl
@[simp] theorem adsExpInv_apply (q : ℝ × ℝ) :
    adsExpInv q = (adsExpInvPsi q, adsExpInvTime q) := by rfl
theorem adsExpInvTime_half_pi (θ : ℝ) : adsExpInvTime (θ, Real.pi / 2) = Real.pi / 2 := by
  simp [adsExpInvTime_apply, Real.cos_pi_div_two]

theorem adsExpInvPsi_half_pi (θ : ℝ) : adsExpInvPsi (θ, Real.pi / 2) = θ := by
  simp [adsExpInvPsi_apply, Real.cos_pi_div_two]

/-- Algebraic tangent-to-cosine identity holding whenever `cos φ ≠ 0`:
`(tan² φ - sinh² θ) / (1 + tan² φ) = 1 - (cosh θ * cos φ)²`. -/
theorem tan_sq_sub_sinh_sq_div_one_add_tan_sq (θ : ℝ) {φ : ℝ} (hcos : Real.cos φ ≠ 0) :
    (Real.tan φ ^ 2 - Real.sinh θ ^ 2) / (1 + Real.tan φ ^ 2) =
      1 - (Real.cosh θ * Real.cos φ) ^ 2 := by
  rw [Real.tan_eq_sin_div_cos]
  have hden : 1 + (Real.sin φ / Real.cos φ) ^ 2 ≠ 0 := by positivity
  field_simp [hcos, hden]
  rw [Real.cos_sq_add_sin_sq φ, one_mul, Real.cosh_sq' θ]
  have htrig := Real.cos_sq_add_sin_sq φ
  nlinarith

/-- Piecewise agreement of `adsExpInvTime` with the `arcsin` formula for `φ < π / 2`. -/
theorem adsExpInvTime_eq_arcsin_of_lt_half_pi {q : ℝ × ℝ} (hq : q ∈ expImage)
    (hφ : q.2 < Real.pi / 2) :
    adsExpInvTime q =
      Real.arcsin
        (Real.sqrt ((Real.tan q.2 ^ 2 - Real.sinh q.1 ^ 2) / (1 + Real.tan q.2 ^ 2))) := by
  rcases (mem_expImage_iff_cosh_cos q).mp hq with ⟨_, hφ0, _⟩
  have hcos : 0 < Real.cos q.2 := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ⟩
  rw [tan_sq_sub_sinh_sq_div_one_add_tan_sq q.1 hcos.ne', adsExpInvTime_apply]
  set u : ℝ := Real.cosh q.1 * Real.cos q.2
  have hu_pos : 0 < u := mul_pos (Real.cosh_pos q.1) hcos
  have ht_nonneg : 0 ≤ Real.arccos u := Real.arccos_nonneg u
  have ht_le : Real.arccos u ≤ Real.pi / 2 := by
    simpa [Real.arccos_zero] using Real.arccos_le_arccos hu_pos.le
  rw [← Real.sin_arccos u, Real.arcsin_sin (by linarith [Real.pi_pos]) ht_le]

/-- Piecewise agreement of `adsExpInvTime` with `π - arcsin` for `π / 2 < φ`. -/
theorem adsExpInvTime_eq_pi_sub_arcsin_of_gt_half_pi {q : ℝ × ℝ} (hq : q ∈ expImage)
    (hφ : Real.pi / 2 < q.2) :
    adsExpInvTime q =
      Real.pi - Real.arcsin
        (Real.sqrt ((Real.tan q.2 ^ 2 - Real.sinh q.1 ^ 2) / (1 + Real.tan q.2 ^ 2))) := by
  rcases (mem_expImage_iff_cosh_cos q).mp hq with ⟨_, _, hφpi⟩
  have hcos_neg : Real.cos q.2 < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt hφ (by linarith [Real.pi_pos])
  rw [tan_sq_sub_sinh_sq_div_one_add_tan_sq q.1 hcos_neg.ne, adsExpInvTime_apply]
  set u : ℝ := Real.cosh q.1 * Real.cos q.2
  have hu_neg : u < 0 := mul_neg_of_pos_of_neg (Real.cosh_pos q.1) hcos_neg
  have ht_ge : Real.pi / 2 ≤ Real.arccos u := by
    simpa [Real.arccos_zero] using Real.arccos_le_arccos hu_neg.le
  have ht_le : Real.arccos u ≤ Real.pi := Real.arccos_le_pi u
  have hsin : Real.sqrt (1 - u ^ 2) = Real.sin (Real.pi - Real.arccos u) := by
    rw [Real.sin_pi_sub, Real.sin_arccos]
  rw [hsin, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith)]; ring

/-- Piecewise agreement of `adsExpInvPsi` with the `tan` formula for `φ ≠ π / 2`. -/
theorem adsExpInvPsi_eq_arsinh_tan_of_ne_half_pi {q : ℝ × ℝ} (hq : q ∈ expImage)
    (hφ : q.2 ≠ Real.pi / 2) :
    adsExpInvPsi q =
      Real.arsinh (Real.sinh q.1 *
        Real.sqrt ((1 + Real.tan q.2 ^ 2) / (Real.tan q.2 ^ 2 - Real.sinh q.1 ^ 2))) := by
  rcases (mem_expImage_iff_cosh_cos q).mp hq with ⟨_, hφ0, hφpi⟩
  have hcos : Real.cos q.2 ≠ 0 := by
    rcases lt_or_gt_of_ne hφ with hlt | hgt
    · exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt⟩).ne'
    · exact (Real.cos_neg_of_pi_div_two_lt_of_lt hgt (by linarith [Real.pi_pos])).ne
  have hrat := tan_sq_sub_sinh_sq_div_one_add_tan_sq q.1 hcos
  have hinv : (1 + Real.tan q.2 ^ 2) / (Real.tan q.2 ^ 2 - Real.sinh q.1 ^ 2) =
      (1 - (Real.cosh q.1 * Real.cos q.2) ^ 2)⁻¹ := by rw [← hrat, inv_div]
  rw [adsExpInvPsi_apply, hinv, Real.sqrt_inv, div_eq_mul_inv]

/-- Removable-singularity limit of `(tan² φ - sinh² ψ₀) / (1 + tan² φ)` as `φ → π / 2`. -/
theorem tendsto_tan_sq_ratio (ψ₀ : ℝ) :
    Tendsto (fun φ ↦ (Real.tan φ ^ 2 - Real.sinh ψ₀ ^ 2) / (1 + Real.tan φ ^ 2))
      (𝓝[≠] (Real.pi / 2)) (𝓝 1) := by
  have hev : (fun φ ↦ (Real.tan φ ^ 2 - Real.sinh ψ₀ ^ 2) / (1 + Real.tan φ ^ 2)) =ᶠ[
      𝓝[≠] (Real.pi / 2)] fun φ ↦ 1 - (Real.cosh ψ₀ * Real.cos φ) ^ 2 := by
    have hmem : Ioo 0 Real.pi \ {Real.pi / 2} ∈ 𝓝[≠] (Real.pi / 2) :=
      sdiff_mem_nhdsWithin_compl
        (Ioo_mem_nhds (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])) _
    filter_upwards [hmem] with φ hφ
    have hcos : Real.cos φ ≠ 0 := by
      rcases lt_or_gt_of_ne hφ.2 with hlt | hgt
      · exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1.1, Real.pi_pos], hlt⟩).ne'
      · exact (Real.cos_neg_of_pi_div_two_lt_of_lt hgt (by linarith [hφ.1.2, Real.pi_pos])).ne
    exact tan_sq_sub_sinh_sq_div_one_add_tan_sq ψ₀ hcos
  have hcont : Continuous (fun φ : ℝ ↦ 1 - (Real.cosh ψ₀ * Real.cos φ) ^ 2) :=
    continuous_const.sub ((continuous_const.mul Real.continuous_cos).pow 2)
  have ht : Tendsto (fun φ : ℝ ↦ 1 - (Real.cosh ψ₀ * Real.cos φ) ^ 2)
      (𝓝[≠] (Real.pi / 2)) (𝓝 1) := by
    have h := (hcont.tendsto (Real.pi / 2)).mono_left (nhdsWithin_le_nhds (s := {Real.pi / 2}ᶜ))
    simpa [Real.cos_pi_div_two] using h
  exact ht.congr' hev.symm

/-- Limit of the `arcsin` inverse-time formula as `φ → π / 2`. -/
theorem tendsto_arcsin_sqrt_tan_sq_ratio (ψ₀ : ℝ) :
    Tendsto
      (fun φ ↦ Real.arcsin (Real.sqrt ((Real.tan φ ^ 2 - Real.sinh ψ₀ ^ 2) / (1 + Real.tan φ ^ 2))))
      (𝓝[≠] (Real.pi / 2)) (𝓝 (Real.pi / 2)) := by
  have hsqrt : Tendsto
      (fun φ ↦ Real.sqrt ((Real.tan φ ^ 2 - Real.sinh ψ₀ ^ 2) / (1 + Real.tan φ ^ 2)))
      (𝓝[≠] (Real.pi / 2)) (𝓝 1) := by
    have h := (Real.continuous_sqrt.tendsto 1).comp (tendsto_tan_sq_ratio ψ₀)
    simpa [Function.comp_def, Real.sqrt_one] using h
  have h := (Real.continuous_arcsin.tendsto 1).comp hsqrt
  simpa [Function.comp_def, Real.arcsin_one] using h

/-- Limit of the second-branch `π - arcsin` inverse-time formula as `φ → π / 2`. -/
theorem tendsto_pi_sub_arcsin_sqrt_tan_sq_ratio (ψ₀ : ℝ) :
    Tendsto
      (fun φ ↦ Real.pi -
        Real.arcsin (Real.sqrt ((Real.tan φ ^ 2 - Real.sinh ψ₀ ^ 2) / (1 + Real.tan φ ^ 2))))
      (𝓝[≠] (Real.pi / 2)) (𝓝 (Real.pi / 2)) := by
  have h := (tendsto_const_nhds (x := Real.pi)).sub (tendsto_arcsin_sqrt_tan_sq_ratio ψ₀)
  rwa [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at h

/-- Limit of the `arsinh` inverse-angle formula as `φ → π / 2`. -/
theorem tendsto_arsinh_sqrt_tan_sq_ratio (ψ₀ : ℝ) :
    Tendsto
      (fun φ ↦ Real.arsinh (Real.sinh ψ₀ *
        Real.sqrt ((1 + Real.tan φ ^ 2) / (Real.tan φ ^ 2 - Real.sinh ψ₀ ^ 2))))
      (𝓝[≠] (Real.pi / 2)) (𝓝 ψ₀) := by
  have hinv : Tendsto
      (fun φ ↦ (1 + Real.tan φ ^ 2) / (Real.tan φ ^ 2 - Real.sinh ψ₀ ^ 2))
      (𝓝[≠] (Real.pi / 2)) (𝓝 1) := by
    have h := (tendsto_tan_sq_ratio ψ₀).inv₀ one_ne_zero
    simp only [inv_one, inv_div] at h
    exact h
  have hsqrt : Tendsto
      (fun φ ↦ Real.sqrt ((1 + Real.tan φ ^ 2) / (Real.tan φ ^ 2 - Real.sinh ψ₀ ^ 2)))
      (𝓝[≠] (Real.pi / 2)) (𝓝 1) := by
    have h := (Real.continuous_sqrt.tendsto 1).comp hinv
    simpa [Function.comp_def, Real.sqrt_one] using h
  have hmul : Tendsto
      (fun φ ↦ Real.sinh ψ₀ *
        Real.sqrt ((1 + Real.tan φ ^ 2) / (Real.tan φ ^ 2 - Real.sinh ψ₀ ^ 2)))
      (𝓝[≠] (Real.pi / 2)) (𝓝 (Real.sinh ψ₀)) := by
    simpa [mul_one] using (tendsto_const_nhds (x := Real.sinh ψ₀)).mul hsqrt
  have h := (Real.continuous_arsinh.tendsto (Real.sinh ψ₀)).comp hmul
  simpa [Function.comp_def, Real.arsinh_sinh] using h

/-! ### 5. Global `C^∞` Diffeomorphism `adsExp : A' ≃^∞ C'` -/

theorem adsExpInv_mapsTo : MapsTo adsExpInv expImage expParamDomain := by
  intro q hq
  rcases (mem_expImage_iff_cosh_cos q).mp hq with ⟨habs, _, _⟩
  rcases abs_lt.mp habs with ⟨hlo, hhi⟩
  rw [mem_expParamDomain_iff, adsExpInv_apply, adsExpInvTime_apply]
  exact ⟨by simpa [Real.arccos_one] using Real.arccos_lt_arccos hlo.le hhi le_rfl,
    by simpa [Real.arccos_neg_one] using Real.arccos_lt_arccos le_rfl hlo hhi.le⟩

theorem adsExpInv_adsExp : LeftInvOn adsExpInv adsExp expParamDomain := by
  intro p hp
  have hp_Icc : p.2 ∈ Icc 0 Real.pi := ⟨hp.1.le, hp.2.le⟩
  have hsin : 0 < Real.sin p.2 := Real.sin_pos_of_pos_of_lt_pi hp.1 hp.2
  rw [adsExp_apply, adsExpInv_apply, normalCurve_apply]
  have hprod : Real.cosh (normalTheta p.1 p.2) * Real.cos (normalPhi p.1 p.2) = Real.cos p.2 :=
    cosh_normalTheta_mul_cos_normalPhi p.1 hp_Icc
  refine Prod.ext ?_ ?_
  · rw [adsExpInvPsi_apply, hprod, sinh_normalTheta]
    have h1 : 1 - Real.cos p.2 ^ 2 = Real.sin p.2 ^ 2 := by
      linarith [Real.cos_sq_add_sin_sq p.2]
    rw [h1, Real.sqrt_sq hsin.le, mul_div_cancel_right₀ _ hsin.ne', Real.arsinh_sinh]
  · rw [adsExpInvTime_apply, hprod, Real.arccos_cos hp.1.le hp.2.le]

theorem adsExp_adsExpInv : RightInvOn adsExpInv adsExp expImage := by
  intro q hq
  rcases (mem_expImage_iff_cosh_cos q).mp hq with ⟨habs, hφ0, hφpi⟩
  set u : ℝ := Real.cosh q.1 * Real.cos q.2
  have hu_le : u ≤ 1 := (abs_lt.mp habs).2.le
  have hu_ge : -1 ≤ u := (abs_lt.mp habs).1.le
  have h1_pos : 0 < 1 - u ^ 2 := by nlinarith [sq_abs u, abs_nonneg u]
  have hsqrt_pos : 0 < Real.sqrt (1 - u ^ 2) := Real.sqrt_pos.mpr h1_pos
  have ht_mem : adsExpInvTime q ∈ Icc 0 Real.pi :=
    ⟨Real.arccos_nonneg u, Real.arccos_le_pi u⟩
  have hsin_t : Real.sin (adsExpInvTime q) = Real.sqrt (1 - u ^ 2) := by
    rw [adsExpInvTime_apply, Real.sin_arccos]
  have hcos_t : Real.cos (adsExpInvTime q) = u := by
    rw [adsExpInvTime_apply, Real.cos_arccos hu_ge hu_le]
  have htheta : normalTheta (adsExpInvPsi q) (adsExpInvTime q) = q.1 := by
    rw [normalTheta_apply, adsExpInvPsi_apply, Real.sinh_arsinh, hsin_t,
      div_mul_cancel₀ _ hsqrt_pos.ne', Real.arsinh_sinh]
  rw [adsExpInv_apply, adsExp_apply, normalCurve_apply]
  refine Prod.ext htheta ?_
  have hprod := cosh_normalTheta_mul_cos_normalPhi (adsExpInvPsi q) ht_mem
  rw [htheta, hcos_t] at hprod
  have hcos_eq : Real.cos (normalPhi (adsExpInvPsi q) (adsExpInvTime q)) = Real.cos q.2 :=
    mul_left_cancel₀ (Real.cosh_pos q.1).ne' hprod
  have hphi_mem : normalPhi (adsExpInvPsi q) (adsExpInvTime q) ∈ Icc 0 Real.pi := by
    rw [normalPhi_eq_arccos _ ht_mem]
    exact ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  exact Real.injOn_cos hphi_mem ⟨hφ0.le, hφpi.le⟩ hcos_eq

theorem contDiffOn_adsExpInv : ContDiffOn ℝ ∞ adsExpInv expImage := by
  intro q hq
  rcases (mem_expImage_iff_cosh_cos q).mp hq with ⟨habs, _, _⟩
  rcases abs_lt.mp habs with ⟨hlo, hhi⟩
  have hu_cd : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ ↦ Real.cosh z.1 * Real.cos z.2) q :=
    ((Real.contDiff_cosh.comp contDiff_fst).mul (Real.contDiff_cos.comp contDiff_snd)).contDiffAt
  have h1_pos : 0 < 1 - (Real.cosh q.1 * Real.cos q.2) ^ 2 := by nlinarith
  have hden_cd : ContDiffAt ℝ ∞
      (fun z : ℝ × ℝ ↦ Real.sqrt (1 - (Real.cosh z.1 * Real.cos z.2) ^ 2)) q :=
    (Real.contDiffAt_sqrt h1_pos.ne').comp q (contDiffAt_const.sub (hu_cd.pow 2))
  have hpsi : ContDiffAt ℝ ∞ adsExpInvPsi q := by
    rw [adsExpInvPsi_def]
    exact Real.contDiff_arsinh.contDiffAt.comp q
      (((Real.contDiff_sinh.comp contDiff_fst).contDiffAt).div hden_cd
        (Real.sqrt_pos.mpr h1_pos).ne')
  have htime : ContDiffAt ℝ ∞ adsExpInvTime q := by
    rw [adsExpInvTime_def]
    exact ContDiffAt.comp (g := Real.arccos) q (Real.contDiffAt_arccos hlo.ne' hhi.ne) hu_cd
  rw [adsExpInv_def]
  exact (hpsi.prodMk htime).contDiffWithinAt

/-- Global `C^∞` diffeomorphism `A' ≃^∞ C'` realized by the exponential map `adsExp`. -/
def adsExpDiffeomorph :
    Diffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) expParamDomainOpens expImageOpens ∞ :=
  diffeomorphOfContDiffOn expParamDomainOpens expImageOpens adsExp adsExpInv
    adsExp_mapsTo adsExpInv_mapsTo adsExpInv_adsExp adsExp_adsExpInv
    contDiffOn_adsExp contDiffOn_adsExpInv

@[simp] theorem coe_adsExpDiffeomorph_apply (p : expParamDomainOpens) :
    ((adsExpDiffeomorph p : expImageOpens) : ℝ × ℝ) = adsExp p.1 := by rfl

@[simp] theorem coe_adsExpDiffeomorph_symm_apply (q : expImageOpens) :
    ((adsExpDiffeomorph.symm q : expParamDomainOpens) : ℝ × ℝ) = adsExpInv q.1 := by rfl

end Papers.arxiv_2407_07172

end
