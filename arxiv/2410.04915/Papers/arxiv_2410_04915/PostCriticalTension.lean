module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Jirasek, Martin Horak, Emma La Malfa
   Ribolla, Chiara Bonvissuto, "Shear-flexible geometrically exact beam element based on finite
   differences", arXiv:2410.04915 (v3), https://arxiv.org/abs/2410.04915v3, DOI:
   https://doi.org/10.1016/j.cma.2024.117671. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04915.TensileBifurcation

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Exact Nonlinear Post-Critical Response of Simply Supported Reissner Bar in Tension

Exact straight-axis uniform-rotation post-critical equilibrium branch in tension, deformed total
bar length versus right-end axial elongation, and verification of the elongation discrepancy in
Section 5.4 under standard Lean axioms for Milan Jirásek, Martin Horák, Emma La Malfa Ribolla, and
Chiara Bonvissuto, *Shear-flexible geometrically exact beam element based on finite differences*
(`arXiv:2410.04915v3`, Section 5.4, lines 2115–2159).

## Main declarations (`namespace Papers.arxiv_2410_04915`)

* `simplySupportedPostCritical_iff`: exact equivalence between the nonlinear Reissner first-order
  ODE + simply supported boundary conditions for `(x_s(ξ) = lam * ξ, z_s = 0, φ = φ_0)` and
  `P_abs / EA = Γ / ((1 - Γ) cos φ_0)` with `lam = P_abs / GA_s`.
* `simplySupportedPostCritical_length_and_elongation`: `L √((1 + ε)^2 + γ^2) = |P| L / GA_s`
  equals the deformed total bar length `x_s(L)`, while the elongation `x_s(L) - L` equals
  `|P| L / GA_s - L`.
* `simplySupportedPostCritical_elongation_counterexample`: concrete positive-section counterexample
  (`Γ = 1 / 3`, `L = 1`, `φ_0 = π / 3`) distinguishing deformed length from elongation.

## Formalization Notes

* **Section 5.4, lines 2156–2157 (`arXiv:2410.04915v3`)**: The quantity
  `L √((1 + ε)^2 + γ^2) = |P| L / GA_s` equals the deformed bar length `x_s(L)` rather than the
  axial elongation `u = x_s(L) - L = |P| L / GA_s - L` (lines 2082–2085). Both the exact length
  and elongation identities and a counterexample are proved below.
-/

public section
noncomputable section
namespace Papers.arxiv_2410_04915

open Set
open Real (cos sin tan sqrt)

local notation:max "I0" => Icc (0 : ℝ)
local notation:max "∂[" L "](" f ")" => derivWithin f (Icc (0 : ℝ) L)

/-- Exact nonlinear post-critical equilibrium equivalence for a simply supported Reissner bar in
tension (`φ_0 ∈ (-π / 2, π / 2)`, `φ_0 ≠ 0`): the straight-axis uniform-rotation configuration
`(x_s(ξ) = lam * ξ, z_s(ξ) = 0, φ(ξ) = φ_0)` solves `ReissnerFirstOrderODE` and
`SimplySupportedBC` under axial tension `X_ab = -P_abs` iff `P_abs / EA = Γ / ((1 - Γ) cos φ_0)`
and `lam = P_abs / GA_s`, implying `P_abs > EA · simplySupportedTensileStrain Γ`. -/
theorem simplySupportedPostCritical_iff {S : SectionStiffness} (hS : S.IsPositive)
    (hΓ1 : S.stiffnessRatio < 1) {L P_abs lam φ0 Xab Zab Mab : ℝ}
    (hL : 0 < L) (hP : 0 < P_abs)
    (hφ0 : φ0 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) (hφ0_ne : φ0 ≠ 0) :
    let xs : ℝ → ℝ := fun ξ ↦ lam * ξ; let zs : ℝ → ℝ := fun _ ↦ 0
    let φ : ℝ → ℝ := fun _ ↦ φ0; let Γ := S.stiffnessRatio
    ((ReissnerFirstOrderODE S Xab Zab Mab L (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) xs zs φ ∧
        SimplySupportedBC L (-P_abs) Xab Zab Mab xs zs) ↔
      (Xab = -P_abs ∧ Zab = 0 ∧ Mab = 0 ∧
        P_abs / S.axial = Γ / ((1 - Γ) * cos φ0) ∧ lam = P_abs / S.shear)) ∧
    (P_abs / S.axial = Γ / ((1 - Γ) * cos φ0) → lam = P_abs / S.shear →
      P_abs * S.reissnerBeta * cos φ0 = 1 ∧
        S.axial * simplySupportedTensileStrain Γ < P_abs ∧
        reissnerAxialStrain lam 0 φ0 = P_abs * cos φ0 / S.axial ∧
        reissnerShearStrain lam 0 φ0 = P_abs * sin φ0 / S.shear ∧
        shearAngle lam 0 φ0 = φ0 ∧
        tan φ0 = (P_abs * sin φ0 / S.shear) / (1 + P_abs * cos φ0 / S.axial)) := by
  intro xs zs φ Γ
  have hud := uniqueDiffOn_Icc hL; have hEA := S.axial_pos hS; have hGA := S.shear_pos hS
  have hΓ0 := S.stiffnessRatio_pos hS; have h1Γ : 0 < 1 - Γ := sub_pos.mpr hΓ1
  have hcos_pos : 0 < cos φ0 := Real.cos_pos_of_mem_Ioo hφ0
  have hsin_ne : sin φ0 ≠ 0 := by
    rcases lt_or_gt_of_ne hφ0_ne with hneg | hpos
    · have := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < -φ0)
        (by linarith [Real.pi_pos, hφ0.1])
      rw [Real.sin_neg] at this; linarith
    · exact (Real.sin_pos_of_pos_of_lt_pi hpos (by linarith [Real.pi_pos, hφ0.2])).ne'
  have hcos_lt_one : cos φ0 < 1 := by
    rcases lt_or_gt_of_ne hφ0_ne with hneg | hpos
    · rw [← Real.cos_neg φ0, ← Real.cos_zero]
      exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
        ⟨by linarith, by linarith [Real.pi_pos, hφ0.1]⟩ (by linarith)
    · rw [← Real.cos_zero]; exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
        ⟨hpos.le, by linarith [Real.pi_pos, hφ0.2]⟩ hpos
  have hβ_iff : P_abs * S.reissnerBeta * cos φ0 = 1 ↔ P_abs / S.axial = Γ / ((1 - Γ) * cos φ0) := by
    rw [S.reissnerBeta_eq_div_stiffnessRatio hEA.ne' hGA.ne']; dsimp only [Γ] at *
    rw [div_eq_div_iff hEA.ne' (mul_ne_zero h1Γ.ne' hcos_pos.ne')]
    constructor
    · intro h
      field_simp [hΓ0.ne', hEA.ne'] at *
      linarith
    · intro h
      field_simp [hΓ0.ne', hEA.ne'] at *
      linarith
  have hdx (ξ : ℝ) (hξ : ξ ∈ I0 L) : ∂[L](xs) ξ = lam :=
    (((hasDerivWithinAt_id ξ (I0 L)).const_mul lam).congr_deriv (mul_one lam)).derivWithin
      (hud ξ hξ)
  have hdz (ξ : ℝ) (hξ : ξ ∈ I0 L) : ∂[L](zs) ξ = 0 :=
    (hasDerivWithinAt_const ξ (I0 L) (0 : ℝ)).derivWithin (hud ξ hξ)
  refine ⟨⟨fun ⟨hode, hbc⟩ ↦ ?_, fun ⟨hX, hZ, hM, hP_rel, hlam_eq⟩ ↦ ?_⟩, fun hP_rel hlam_eq ↦ ?_⟩
  · rw [SimplySupportedBC_def] at hbc; obtain ⟨_, hX, _, _, hZ, hM⟩ := hbc; subst hX hZ hM
    rw [ReissnerFirstOrderODE_def] at hode; obtain ⟨heq1, heq2, _⟩ := hode 0 ⟨le_rfl, hL.le⟩
    rw [hdx 0 ⟨le_rfl, hL.le⟩] at heq1; rw [hdz 0 ⟨le_rfl, hL.le⟩] at heq2
    simp only [φ, loadResultant_zero_fn, add_zero, zero_mul] at heq1 heq2
    have hβ_cos : P_abs * S.reissnerBeta * cos φ0 = 1 := by
      have hfac : sin φ0 * (P_abs * S.reissnerBeta * cos φ0 - 1) = 0 := by
        rw [S.reissnerBeta_def]; linear_combination -heq2
      linarith [(mul_eq_zero.mp hfac).resolve_left hsin_ne]
    have hb : P_abs * (1 / S.shear - 1 / S.axial) * cos φ0 = 1 := by rwa [← S.reissnerBeta_def]
    exact ⟨rfl, rfl, rfl, hβ_iff.mp hβ_cos,
      by rw [heq1]; linear_combination (P_abs / S.shear) * Real.sin_sq_add_cos_sq φ0 - cos φ0 * hb⟩
  · subst hX hZ hM; have hβ_cos : P_abs * S.reissnerBeta * cos φ0 = 1 := hβ_iff.mpr hP_rel
    refine ⟨?_, by simp [SimplySupportedBC_def, xs, zs]⟩
    rw [ReissnerFirstOrderODE_def]; intro ξ hξ
    rw [hdx ξ hξ, hdz ξ hξ, (hasDerivWithinAt_const ξ (I0 L) φ0).derivWithin (hud ξ hξ)]
    simp only [xs, zs, φ, loadResultant_zero_fn, distMomentResultant_zero_loads, add_zero,
      zero_mul, mul_zero, sub_self]
    have hb : P_abs * (1 / S.shear - 1 / S.axial) * cos φ0 = 1 := by rwa [← S.reissnerBeta_def]
    refine ⟨?_, by linear_combination -sin φ0 * hb, by ring⟩
    rw [hlam_eq]
    linear_combination -(P_abs / S.shear) * Real.sin_sq_add_cos_sq φ0 + cos φ0 * hb
  · have hβ_cos : P_abs * S.reissnerBeta * cos φ0 = 1 := hβ_iff.mpr hP_rel
    have hb : P_abs * (1 / S.shear - 1 / S.axial) * cos φ0 = 1 := by rwa [← S.reissnerBeta_def]
    refine ⟨hβ_cos, by
      rw [simplySupportedTensileStrain_def]
      have hdiv_lt : Γ / (1 - Γ) < P_abs / S.axial := by
        rw [hP_rel]; exact div_lt_div_of_pos_left hΓ0 (mul_pos h1Γ hcos_pos)
          (by nlinarith [h1Γ, hcos_lt_one])
      have := mul_lt_mul_of_pos_left hdiv_lt hEA; rwa [mul_div_cancel₀ _ hEA.ne'] at this,
      by rw [reissnerAxialStrain_def, hlam_eq]; linear_combination hb,
      by rw [reissnerShearStrain_def, hlam_eq]; ring, shearAngle_vz_zero lam φ0, ?_⟩
    rw [Real.tan_eq_sin_div_cos, div_eq_div_iff hcos_pos.ne' (by positivity),
      show 1 + P_abs * cos φ0 / S.axial = P_abs * cos φ0 / S.shear by linear_combination -hb]
    field_simp [hGA.ne']

/-- Deformed total bar length versus right-end axial displacement along the exact post-critical
simply supported branch in tension: `L √((1 + ε)^2 + γ^2) = |P| L / GA_s` equals `x_s(L)`, whereas
the elongation `x_s(L) - L` equals `|P| L / GA_s - L`. -/
theorem simplySupportedPostCritical_length_and_elongation {S : SectionStiffness}
    (hS : S.IsPositive) (hΓ1 : S.stiffnessRatio < 1) {L P_abs φ0 : ℝ}
    (hL : 0 < L) (hP : 0 < P_abs) (hφ0 : φ0 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hφ0_ne : φ0 ≠ 0)
    (hP_rel : P_abs / S.axial = S.stiffnessRatio / ((1 - S.stiffnessRatio) * cos φ0)) :
    let lam := P_abs / S.shear; let xs : ℝ → ℝ := fun ξ ↦ lam * ξ
    let ε := reissnerAxialStrain lam 0 φ0; let γ := reissnerShearStrain lam 0 φ0
    L * sqrt ((1 + ε) ^ 2 + γ ^ 2) =
        L * sqrt ((1 + P_abs / S.axial * cos φ0) ^ 2 + (P_abs / S.shear * sin φ0) ^ 2) ∧
      L * sqrt ((1 + ε) ^ 2 + γ ^ 2) = P_abs * L / S.shear ∧
      xs L = P_abs * L / S.shear ∧ xs L - L = P_abs * L / S.shear - L := by
  intro lam xs ε γ; have hlam : 0 < lam := div_pos hP (S.shear_pos hS)
  obtain ⟨_, _, hε_eq, hγ_eq, _, _⟩ :=
    (simplySupportedPostCritical_iff (Xab := -P_abs) (Zab := 0) (Mab := 0)
      hS hΓ1 hL hP hφ0 hφ0_ne).2 hP_rel rfl
  have hnorm : sqrt ((1 + ε) ^ 2 + γ ^ 2) = lam := by
    dsimp only [ε, γ]; rw [one_add_reissnerAxialStrain_sq_add_shear_sq,
      show lam ^ 2 + 0 ^ 2 = lam ^ 2 by ring]; exact Real.sqrt_sq hlam.le
  exact ⟨by dsimp only [ε, γ]; rw [hε_eq, hγ_eq]; congr 2; ring,
    by rw [hnorm]; dsimp only [lam]; ring, by dsimp only [xs, lam]; ring,
    by dsimp only [xs, lam]; ring⟩

/-- Counterexample on `S = SectionStiffness.isotropicRectangular 1 (1 / 4) 1 1` with `L = 1` and
`φ_0 = π / 3` (`P_abs = 1`, `lam = 3`): `(x_s(ξ) = 3 ξ, 0, π / 3)` solves the exact nonlinear
`ReissnerFirstOrderODE` and `SimplySupportedBC`, has deformed length `x_s(1) = P_abs · 1 / GA_s =
3`, and satisfies `x_s(1) - 1 ≠ P_abs · 1 / GA_s`. -/
theorem simplySupportedPostCritical_elongation_counterexample :
    let S := SectionStiffness.isotropicRectangular 1 (1 / 4) 1 1
    let P_abs : ℝ := 1; let φ0 : ℝ := Real.pi / 3
    let xs : ℝ → ℝ := fun ξ ↦ 3 * ξ; let zs : ℝ → ℝ := fun _ ↦ 0; let φ : ℝ → ℝ := fun _ ↦ φ0
    S.IsPositive ∧ S.stiffnessRatio < 1 ∧
      ReissnerFirstOrderODE S (-P_abs) 0 0 1 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) xs zs φ ∧
      SimplySupportedBC 1 (-P_abs) (-P_abs) 0 0 xs zs ∧
      xs 1 = P_abs * 1 / S.shear ∧ xs 1 - 1 ≠ P_abs * 1 / S.shear := by
  intro S P_abs φ0 xs zs φ
  have hS := SectionStiffness.isPositive_isotropicRectangular
    (ν := (1 / 4 : ℝ)) zero_lt_one (by norm_num) zero_lt_one zero_lt_one
  have hΓ := SectionStiffness.isotropicRectangular_stiffnessRatio_quarter
    (E := 1) (b := 1) (h := 1) one_ne_zero one_ne_zero one_ne_zero
  have hΓ1 : S.stiffnessRatio < 1 := by rw [hΓ]; norm_num
  have hGA : S.shear = 1 / 3 := by
    dsimp only [S]; rw [SectionStiffness.isotropicRectangular_shear]; norm_num
  have hφ0_mem : φ0 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by dsimp only [φ0]; linarith [Real.pi_pos], by dsimp only [φ0]; linarith [Real.pi_pos]⟩
  have hφ0_ne : φ0 ≠ 0 := by dsimp only [φ0]; positivity
  have hP_rel : P_abs / S.axial = S.stiffnessRatio / ((1 - S.stiffnessRatio) * cos φ0) := by
    dsimp only [P_abs, φ0, S]
    rw [SectionStiffness.isotropicRectangular_axial, hΓ, Real.cos_pi_div_three]; norm_num
  have hlam_eq : (3 : ℝ) = P_abs / S.shear := by dsimp only [P_abs]; rw [hGA]; norm_num
  obtain ⟨hode, hbc⟩ := (simplySupportedPostCritical_iff (Xab := -P_abs) (Zab := 0) (Mab := 0)
    (lam := 3) (φ0 := φ0) hS hΓ1 zero_lt_one zero_lt_one hφ0_mem hφ0_ne).1.mpr
    ⟨rfl, rfl, rfl, hP_rel, hlam_eq⟩
  exact ⟨hS, hΓ1, hode, hbc, by dsimp only [xs, P_abs]; rw [hGA]; norm_num,
    by dsimp only [xs]; rw [hGA]; norm_num⟩

end Papers.arxiv_2410_04915
