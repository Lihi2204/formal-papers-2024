module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Fortunati, Massimiliano
   d'Aquino, Claudio Serpico, "Analytical solutions for ultra-fast precessional switching in
   inertial magnetization dynamics", arXiv:2410.16933, https://arxiv.org/abs/2410.16933.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_16933.PerturbationLift

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Entrywise Matrix Bounds and Uniform $O(\mu)$ Forcing Lipschitz Estimates

Supporting uniform bounds and Lipschitz estimates on `sphericalRHS₁`, `sphericalRHS₂`,
`exactChiXiForcing₁`, and `exactChiXiForcing₂` on pole-avoiding strips `mSin ≤ sin θ` around any
base colatitude `θBase` with `0 < sin θBase`, used by the multiple-time-scale Grönwall arguments
for Section 5 (, `main.tex:618–747`) of Fortunati–d'Aquino–Serpico,
*Analytical solutions for ultra-fast precessional switching in inertial magnetization dynamics*
(`main.tex`).

## Main declarations

* `eBound`, `eBound_def`, `eBound_nonneg`: supremum bound over upper-triangular entries of a
  `3 × 3` real matrix `EHat`.
* `abs_sphericalRHS₁_le`, `abs_sphericalRHS₂_le`: linear growth bounds on `sphericalRHS₁` and
  `sphericalRHS₂`.
* `abs_sphericalRHS₁_sub_le`, `abs_sphericalRHS₂_sub_le`: global Lipschitz estimates in `(φ, θ)`
  and unit-slope dependence on `(φ', θ')`.
* `exactForcingLipCoef`, `exactForcingLipCoef_def`, `exactForcingLipCoef_nonneg`,
  `abs_exactChiXiForcing_sub_le`: uniform $O(\mu)$ Lipschitz estimate for the exact
  `(ξ̃, χ)` forcing pair on any strip `mSin ≤ sin(θBase + μ * q 2)`.

## Source correspondence

* `main.tex`, Sections 4–5 (`main.tex:518–641`): uniform Lipschitz
  and growth estimates on the spherical and `(ξ̃, χ)` forcing fields along `S²_δ`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped Matrix RealInnerProductSpace

namespace Dynamics.InertialLLG

section ForcingLipschitz

/-- Entrywise supremum bound over the upper-triangular entries of a `3 × 3` anisotropy matrix
`EHat` used in `sphericalRHS₁` and `sphericalRHS₂`. -/
def eBound (EHat : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  max |EHat 0 0| (max |EHat 0 1| (max |EHat 0 2|
    (max |EHat 1 1| (max |EHat 1 2| |EHat 2 2|))))

/-- Definitional unfolding of `Dynamics.InertialLLG.eBound`. -/
lemma eBound_def (EHat : Matrix (Fin 3) (Fin 3) ℝ) :
    eBound EHat = max |EHat 0 0| (max |EHat 0 1| (max |EHat 0 2|
      (max |EHat 1 1| (max |EHat 1 2| |EHat 2 2|)))) := rfl

/-- Nonnegativity of `Dynamics.InertialLLG.eBound`. -/
theorem eBound_nonneg (EHat : Matrix (Fin 3) (Fin 3) ℝ) : 0 ≤ eBound EHat := by
  rw [eBound_def]
  exact le_trans (abs_nonneg _) (le_max_left _ _)

private lemma abs_E00_le_eBound (EHat : Matrix (Fin 3) (Fin 3) ℝ) : |EHat 0 0| ≤ eBound EHat :=
  le_max_left _ _

private lemma abs_E01_le_eBound (EHat : Matrix (Fin 3) (Fin 3) ℝ) : |EHat 0 1| ≤ eBound EHat :=
  (le_max_left _ _).trans (le_max_right _ _)

private lemma abs_E02_le_eBound (EHat : Matrix (Fin 3) (Fin 3) ℝ) : |EHat 0 2| ≤ eBound EHat :=
  ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)

private lemma abs_E11_le_eBound (EHat : Matrix (Fin 3) (Fin 3) ℝ) : |EHat 1 1| ≤ eBound EHat :=
  (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)

private lemma abs_E12_le_eBound (EHat : Matrix (Fin 3) (Fin 3) ℝ) : |EHat 1 2| ≤ eBound EHat :=
  ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
    (le_max_right _ _)).trans (le_max_right _ _)

private lemma abs_E22_le_eBound (EHat : Matrix (Fin 3) (Fin 3) ℝ) : |EHat 2 2| ≤ eBound EHat :=
  ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
    (le_max_right _ _)).trans (le_max_right _ _)

private lemma abs_fin4_le_norm (v : Fin 4 → ℝ) (i : Fin 4) : |v i| ≤ ‖v‖ := by
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm v i

private lemma abs_cos_mul_sin_sub_le (a b : ℝ) :
    |Real.cos a * Real.sin a - Real.cos b * Real.sin b| ≤ 2 * |a - b| := by
  have h := abs_mul_sub_mul_le (a := Real.cos a) (b := Real.sin a) (c := Real.cos b)
    (d := Real.sin b) (M := 1) (N := 1) (Real.abs_sin_le_one a) (Real.abs_cos_le_one b)
  rw [mul_one, one_mul] at h
  linarith [Real.abs_cos_sub_cos_le a b, Real.abs_sin_sub_sin_le a b]

private lemma abs_sin_mul_cos_sub_le (a b : ℝ) :
    |Real.sin a * Real.cos a - Real.sin b * Real.cos b| ≤ 2 * |a - b| := by
  simpa only [mul_comm (Real.sin _) (Real.cos _)] using abs_cos_mul_sin_sub_le a b

private lemma abs_cos_sq_sub_cos_sq_le (a b : ℝ) :
    |Real.cos a ^ 2 - Real.cos b ^ 2| ≤ 2 * |a - b| := by
  have h := abs_mul_sub_mul_le (a := Real.cos a) (b := Real.cos a) (c := Real.cos b)
    (d := Real.cos b) (M := 1) (N := 1) (Real.abs_cos_le_one a) (Real.abs_cos_le_one b)
  rw [← sq, ← sq, mul_one, one_mul] at h
  linarith [Real.abs_cos_sub_cos_le a b]

private lemma abs_sin_sq_sub_sin_sq_le (a b : ℝ) :
    |Real.sin a ^ 2 - Real.sin b ^ 2| ≤ 2 * |a - b| := by
  have h := abs_mul_sub_mul_le (a := Real.sin a) (b := Real.sin a) (c := Real.sin b)
    (d := Real.sin b) (M := 1) (N := 1) (Real.abs_sin_le_one a) (Real.abs_sin_le_one b)
  rw [← sq, ← sq, mul_one, one_mul] at h
  linarith [Real.abs_sin_sub_sin_le a b]

/-- Uniform bound `|sphericalRHS₁ EHat φ φ' θ| ≤ 7 * eBound EHat + |φ'|`. -/
theorem abs_sphericalRHS₁_le (EHat : Matrix (Fin 3) (Fin 3) ℝ) (φ φ' θ : ℝ) :
    |sphericalRHS₁ EHat φ φ' θ| ≤ 7 * eBound EHat + |φ'| := by
  rw [sphericalRHS₁_def]
  have hE := eBound_nonneg EHat
  have h00 := abs_E00_le_eBound EHat
  have h11 := abs_E11_le_eBound EHat
  have h01 := abs_E01_le_eBound EHat
  have h02 := abs_E02_le_eBound EHat
  have h12 := abs_E12_le_eBound EHat
  have hsφ := Real.abs_sin_le_one φ
  have hcφ := Real.abs_cos_le_one φ
  have hsθ := Real.abs_sin_le_one θ
  have hcθ := Real.abs_cos_le_one θ
  have hc2 : |Real.cos φ ^ 2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hcφ
  have hp1 : |(EHat 0 0 - EHat 1 1) * Real.cos φ * Real.sin φ| ≤ 2 * eBound EHat := by
    rw [abs_mul, abs_mul]
    calc |EHat 0 0 - EHat 1 1| * |Real.cos φ| * |Real.sin φ|
        ≤ (|EHat 0 0| + |EHat 1 1|) * 1 * 1 := by gcongr; exact abs_sub _ _
      _ ≤ 2 * eBound EHat := by linarith
  have hp2 : |2 * EHat 0 1 * Real.cos φ ^ 2| ≤ 2 * eBound EHat := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc 2 * |EHat 0 1| * |Real.cos φ ^ 2| ≤ 2 * eBound EHat * 1 := by gcongr
      _ = 2 * eBound EHat := mul_one _
  have hA : |((EHat 0 0 - EHat 1 1) * Real.cos φ * Real.sin φ - 2 * EHat 0 1 * Real.cos φ ^ 2 +
      EHat 0 1 - φ')| ≤ 5 * eBound EHat + |φ'| := by
    have ha1 := abs_sub ((EHat 0 0 - EHat 1 1) * Real.cos φ * Real.sin φ -
      2 * EHat 0 1 * Real.cos φ ^ 2 + EHat 0 1) φ'
    have ha2 := abs_add_le ((EHat 0 0 - EHat 1 1) * Real.cos φ * Real.sin φ -
      2 * EHat 0 1 * Real.cos φ ^ 2) (EHat 0 1)
    have ha3 := abs_sub ((EHat 0 0 - EHat 1 1) * Real.cos φ * Real.sin φ)
      (2 * EHat 0 1 * Real.cos φ ^ 2)
    linarith
  have hB : |EHat 0 2 * Real.sin φ - EHat 1 2 * Real.cos φ| ≤ 2 * eBound EHat := by
    calc |EHat 0 2 * Real.sin φ - EHat 1 2 * Real.cos φ|
        ≤ |EHat 0 2 * Real.sin φ| + |EHat 1 2 * Real.cos φ| := abs_sub _ _
      _ = |EHat 0 2| * |Real.sin φ| + |EHat 1 2| * |Real.cos φ| := by rw [abs_mul, abs_mul]
      _ ≤ eBound EHat * 1 + eBound EHat * 1 := by gcongr
      _ = 2 * eBound EHat := by ring
  calc |((EHat 0 0 - EHat 1 1) * Real.cos φ * Real.sin φ - 2 * EHat 0 1 * Real.cos φ ^ 2 +
        EHat 0 1 - φ') * Real.sin θ + (EHat 0 2 * Real.sin φ - EHat 1 2 * Real.cos φ) *
        Real.cos θ|
      ≤ |((EHat 0 0 - EHat 1 1) * Real.cos φ * Real.sin φ - 2 * EHat 0 1 * Real.cos φ ^ 2 +
          EHat 0 1 - φ') * Real.sin θ| +
        |(EHat 0 2 * Real.sin φ - EHat 1 2 * Real.cos φ) * Real.cos θ| := abs_add_le _ _
    _ = |((EHat 0 0 - EHat 1 1) * Real.cos φ * Real.sin φ - 2 * EHat 0 1 * Real.cos φ ^ 2 +
          EHat 0 1 - φ')| * |Real.sin θ| +
        |EHat 0 2 * Real.sin φ - EHat 1 2 * Real.cos φ| * |Real.cos θ| := by rw [abs_mul, abs_mul]
    _ ≤ (5 * eBound EHat + |φ'|) * 1 + (2 * eBound EHat) * 1 := by gcongr
    _ = 7 * eBound EHat + |φ'| := by ring

/-- Uniform bound `|sphericalRHS₂ EHat φ θ θ'| ≤ 8 * eBound EHat + |θ'|`. -/
theorem abs_sphericalRHS₂_le (EHat : Matrix (Fin 3) (Fin 3) ℝ) (φ θ θ' : ℝ) :
    |sphericalRHS₂ EHat φ θ θ'| ≤ 8 * eBound EHat + |θ'| := by
  rw [sphericalRHS₂_def]
  have hE := eBound_nonneg EHat
  have h00 := abs_E00_le_eBound EHat
  have h11 := abs_E11_le_eBound EHat
  have h01 := abs_E01_le_eBound EHat
  have h02 := abs_E02_le_eBound EHat
  have h12 := abs_E12_le_eBound EHat
  have h22 := abs_E22_le_eBound EHat
  have hsφ := Real.abs_sin_le_one φ
  have hcφ := Real.abs_cos_le_one φ
  have hsθ := Real.abs_sin_le_one θ
  have hc2 : |Real.cos φ ^ 2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hcφ
  have hsin_cs : |Real.sin θ * Real.cos θ| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul hsθ (Real.abs_cos_le_one θ) (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
  have h2s2 : |2 * Real.sin θ ^ 2 - 1| ≤ 1 := by
    have h0 : 0 ≤ Real.sin θ ^ 2 := sq_nonneg _
    have h1 : Real.sin θ ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hsθ
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hC : |(EHat 1 1 - EHat 0 0) * Real.cos φ ^ 2 - 2 * EHat 0 1 * Real.cos φ * Real.sin φ +
      EHat 2 2 - EHat 1 1| ≤ 6 * eBound EHat := by
    have hc1 : |(EHat 1 1 - EHat 0 0) * Real.cos φ ^ 2| ≤ 2 * eBound EHat := by
      rw [abs_mul]
      calc |EHat 1 1 - EHat 0 0| * |Real.cos φ ^ 2|
          ≤ (|EHat 1 1| + |EHat 0 0|) * 1 := by gcongr; exact abs_sub _ _
        _ ≤ 2 * eBound EHat := by linarith
    have hc2' : |2 * EHat 0 1 * Real.cos φ * Real.sin φ| ≤ 2 * eBound EHat := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc 2 * |EHat 0 1| * |Real.cos φ| * |Real.sin φ|
          ≤ 2 * eBound EHat * 1 * 1 := by gcongr
        _ = 2 * eBound EHat := by ring
    have ha1 := abs_sub ((EHat 1 1 - EHat 0 0) * Real.cos φ ^ 2 -
      2 * EHat 0 1 * Real.cos φ * Real.sin φ + EHat 2 2) (EHat 1 1)
    have ha2 := abs_add_le ((EHat 1 1 - EHat 0 0) * Real.cos φ ^ 2 -
      2 * EHat 0 1 * Real.cos φ * Real.sin φ) (EHat 2 2)
    have ha3 := abs_sub ((EHat 1 1 - EHat 0 0) * Real.cos φ ^ 2)
      (2 * EHat 0 1 * Real.cos φ * Real.sin φ)
    linarith
  have hD : |EHat 1 2 * Real.sin φ + EHat 0 2 * Real.cos φ| ≤ 2 * eBound EHat := by
    calc |EHat 1 2 * Real.sin φ + EHat 0 2 * Real.cos φ|
        ≤ |EHat 1 2 * Real.sin φ| + |EHat 0 2 * Real.cos φ| := abs_add_le _ _
      _ = |EHat 1 2| * |Real.sin φ| + |EHat 0 2| * |Real.cos φ| := by rw [abs_mul, abs_mul]
      _ ≤ eBound EHat * 1 + eBound EHat * 1 := by gcongr
      _ = 2 * eBound EHat := by ring
  have ht1 : |((EHat 1 1 - EHat 0 0) * Real.cos φ ^ 2 - 2 * EHat 0 1 * Real.cos φ * Real.sin φ +
      EHat 2 2 - EHat 1 1) * Real.sin θ * Real.cos θ| ≤ 6 * eBound EHat := by
    rw [mul_assoc, abs_mul]
    calc _ ≤ (6 * eBound EHat) * 1 := by gcongr
      _ = 6 * eBound EHat := mul_one _
  have ht2 : |(EHat 1 2 * Real.sin φ + EHat 0 2 * Real.cos φ) * (2 * Real.sin θ ^ 2 - 1)| ≤
      2 * eBound EHat := by
    rw [abs_mul]
    calc _ ≤ (2 * eBound EHat) * 1 := by gcongr
      _ = 2 * eBound EHat := mul_one _
  have ha := abs_sub (((EHat 1 1 - EHat 0 0) * Real.cos φ ^ 2 -
    2 * EHat 0 1 * Real.cos φ * Real.sin φ + EHat 2 2 - EHat 1 1) * Real.sin θ * Real.cos θ +
    (EHat 1 2 * Real.sin φ + EHat 0 2 * Real.cos φ) * (2 * Real.sin θ ^ 2 - 1)) θ'
  have hb := abs_add_le (((EHat 1 1 - EHat 0 0) * Real.cos φ ^ 2 -
    2 * EHat 0 1 * Real.cos φ * Real.sin φ + EHat 2 2 - EHat 1 1) * Real.sin θ * Real.cos θ)
    ((EHat 1 2 * Real.sin φ + EHat 0 2 * Real.cos φ) * (2 * Real.sin θ ^ 2 - 1))
  linarith

/-- Lipschitz difference estimate on `sphericalRHS₁`. -/
theorem abs_sphericalRHS₁_sub_le (EHat : Matrix (Fin 3) (Fin 3) ℝ)
    (φ₁ φ₁' θ₁ φ₂ φ₂' θ₂ : ℝ) :
    |sphericalRHS₁ EHat φ₁ φ₁' θ₁ - sphericalRHS₁ EHat φ₂ φ₂' θ₂| ≤
      (10 * eBound EHat + |φ₂'|) * (|φ₁ - φ₂| + |θ₁ - θ₂|) + |φ₁' - φ₂'| := by
  let E := eBound EHat
  have hE : 0 ≤ E := eBound_nonneg EHat
  have h00 : |EHat 0 0| ≤ E := abs_E00_le_eBound EHat
  have h11 : |EHat 1 1| ≤ E := abs_E11_le_eBound EHat
  have h01 : |EHat 0 1| ≤ E := abs_E01_le_eBound EHat
  have h02 : |EHat 0 2| ≤ E := abs_E02_le_eBound EHat
  have h12 : |EHat 1 2| ≤ E := abs_E12_le_eBound EHat
  let A : ℝ → ℝ → ℝ := fun φ φ' ↦ (EHat 0 0 - EHat 1 1) * Real.cos φ * Real.sin φ -
    2 * EHat 0 1 * Real.cos φ ^ 2 + EHat 0 1 - φ'
  let B : ℝ → ℝ := fun φ ↦ EHat 0 2 * Real.sin φ - EHat 1 2 * Real.cos φ
  have hA_bnd : |A φ₂ φ₂'| ≤ 5 * E + |φ₂'| := by
    have hp1 : |(EHat 0 0 - EHat 1 1) * Real.cos φ₂ * Real.sin φ₂| ≤ 2 * E := by
      rw [abs_mul, abs_mul]
      calc |EHat 0 0 - EHat 1 1| * |Real.cos φ₂| * |Real.sin φ₂|
          ≤ (|EHat 0 0| + |EHat 1 1|) * 1 * 1 := by
            gcongr
            · exact abs_sub _ _
            · exact Real.abs_cos_le_one _
            · exact Real.abs_sin_le_one _
        _ ≤ 2 * E := by linarith
    have hp2 : |2 * EHat 0 1 * Real.cos φ₂ ^ 2| ≤ 2 * E := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow]
      have hc : |Real.cos φ₂| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _)
      calc 2 * |EHat 0 1| * |Real.cos φ₂| ^ 2 ≤ 2 * E * 1 := by gcongr
        _ = 2 * E := mul_one _
    dsimp only [A]
    have ha1 := abs_sub ((EHat 0 0 - EHat 1 1) * Real.cos φ₂ * Real.sin φ₂ -
      2 * EHat 0 1 * Real.cos φ₂ ^ 2 + EHat 0 1) φ₂'
    have ha2 := abs_add_le ((EHat 0 0 - EHat 1 1) * Real.cos φ₂ * Real.sin φ₂ -
      2 * EHat 0 1 * Real.cos φ₂ ^ 2) (EHat 0 1)
    have ha3 := abs_sub ((EHat 0 0 - EHat 1 1) * Real.cos φ₂ * Real.sin φ₂)
      (2 * EHat 0 1 * Real.cos φ₂ ^ 2)
    linarith
  have hB_bnd : |B φ₂| ≤ 2 * E := by
    dsimp only [B]
    calc |EHat 0 2 * Real.sin φ₂ - EHat 1 2 * Real.cos φ₂|
        ≤ |EHat 0 2 * Real.sin φ₂| + |EHat 1 2 * Real.cos φ₂| := abs_sub _ _
      _ = |EHat 0 2| * |Real.sin φ₂| + |EHat 1 2| * |Real.cos φ₂| := by rw [abs_mul, abs_mul]
      _ ≤ E * 1 + E * 1 := by
          gcongr
          · exact Real.abs_sin_le_one _
          · exact Real.abs_cos_le_one _
      _ = 2 * E := by ring
  have hA_diff : |A φ₁ φ₁' - A φ₂ φ₂'| ≤ 8 * E * |φ₁ - φ₂| + |φ₁' - φ₂'| := by
    have heq : A φ₁ φ₁' - A φ₂ φ₂' =
        (EHat 0 0 - EHat 1 1) * (Real.cos φ₁ * Real.sin φ₁ - Real.cos φ₂ * Real.sin φ₂) -
          (2 * EHat 0 1) * (Real.cos φ₁ ^ 2 - Real.cos φ₂ ^ 2) - (φ₁' - φ₂') := by
      dsimp only [A]; ring
    rw [heq]
    have t1 : |(EHat 0 0 - EHat 1 1) * (Real.cos φ₁ * Real.sin φ₁ - Real.cos φ₂ * Real.sin φ₂)| ≤
        4 * E * |φ₁ - φ₂| := by
      rw [abs_mul]
      calc |EHat 0 0 - EHat 1 1| * |Real.cos φ₁ * Real.sin φ₁ - Real.cos φ₂ * Real.sin φ₂|
          ≤ (|EHat 0 0| + |EHat 1 1|) * (2 * |φ₁ - φ₂|) :=
            mul_le_mul (abs_sub _ _) (abs_cos_mul_sin_sub_le φ₁ φ₂) (abs_nonneg _) (by positivity)
        _ ≤ (2 * E) * (2 * |φ₁ - φ₂|) := by gcongr; linarith
        _ = 4 * E * |φ₁ - φ₂| := by ring
    have t2 : |(2 * EHat 0 1) * (Real.cos φ₁ ^ 2 - Real.cos φ₂ ^ 2)| ≤ 4 * E * |φ₁ - φ₂| := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc 2 * |EHat 0 1| * |Real.cos φ₁ ^ 2 - Real.cos φ₂ ^ 2|
          ≤ (2 * E) * (2 * |φ₁ - φ₂|) :=
            mul_le_mul (by linarith) (abs_cos_sq_sub_cos_sq_le φ₁ φ₂) (abs_nonneg _) (by positivity)
        _ = 4 * E * |φ₁ - φ₂| := by ring
    have ha := abs_sub ((EHat 0 0 - EHat 1 1) * (Real.cos φ₁ * Real.sin φ₁ -
      Real.cos φ₂ * Real.sin φ₂) - 2 * EHat 0 1 * (Real.cos φ₁ ^ 2 - Real.cos φ₂ ^ 2)) (φ₁' - φ₂')
    have hb := abs_sub ((EHat 0 0 - EHat 1 1) * (Real.cos φ₁ * Real.sin φ₁ -
      Real.cos φ₂ * Real.sin φ₂)) (2 * EHat 0 1 * (Real.cos φ₁ ^ 2 - Real.cos φ₂ ^ 2))
    linarith
  have hB_diff : |B φ₁ - B φ₂| ≤ 2 * E * |φ₁ - φ₂| := by
    have heq : B φ₁ - B φ₂ =
        EHat 0 2 * (Real.sin φ₁ - Real.sin φ₂) - EHat 1 2 * (Real.cos φ₁ - Real.cos φ₂) := by
      dsimp only [B]; ring
    rw [heq]
    calc |EHat 0 2 * (Real.sin φ₁ - Real.sin φ₂) - EHat 1 2 * (Real.cos φ₁ - Real.cos φ₂)|
        ≤ |EHat 0 2 * (Real.sin φ₁ - Real.sin φ₂)| +
          |EHat 1 2 * (Real.cos φ₁ - Real.cos φ₂)| := abs_sub _ _
      _ = |EHat 0 2| * |Real.sin φ₁ - Real.sin φ₂| +
          |EHat 1 2| * |Real.cos φ₁ - Real.cos φ₂| := by rw [abs_mul, abs_mul]
      _ ≤ E * |φ₁ - φ₂| + E * |φ₁ - φ₂| :=
          add_le_add (mul_le_mul h02 (Real.abs_sin_sub_sin_le φ₁ φ₂) (abs_nonneg _) hE)
            (mul_le_mul h12 (Real.abs_cos_sub_cos_le φ₁ φ₂) (abs_nonneg _) hE)
      _ = 2 * E * |φ₁ - φ₂| := by ring
  have hm1 := abs_mul_sub_mul_le (a := A φ₁ φ₁') (b := Real.sin θ₁) (c := A φ₂ φ₂')
    (d := Real.sin θ₂) (Real.abs_sin_le_one θ₁) hA_bnd
  rw [mul_one] at hm1
  have hm1' : |A φ₁ φ₁' * Real.sin θ₁ - A φ₂ φ₂' * Real.sin θ₂| ≤
      8 * E * |φ₁ - φ₂| + |φ₁' - φ₂'| + (5 * E + |φ₂'|) * |θ₁ - θ₂| := by
    have hs := mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le θ₁ θ₂)
      (by positivity : 0 ≤ 5 * E + |φ₂'|)
    linarith
  have hm2 := abs_mul_sub_mul_le (a := B φ₁) (b := Real.cos θ₁) (c := B φ₂) (d := Real.cos θ₂)
    (Real.abs_cos_le_one θ₁) hB_bnd
  rw [mul_one] at hm2
  have hm2' : |B φ₁ * Real.cos θ₁ - B φ₂ * Real.cos θ₂| ≤
      2 * E * |φ₁ - φ₂| + 2 * E * |θ₁ - θ₂| := by
    have hc := mul_le_mul_of_nonneg_left (Real.abs_cos_sub_cos_le θ₁ θ₂) (by positivity : 0 ≤ 2 * E)
    linarith
  have heq : sphericalRHS₁ EHat φ₁ φ₁' θ₁ - sphericalRHS₁ EHat φ₂ φ₂' θ₂ =
      (A φ₁ φ₁' * Real.sin θ₁ - A φ₂ φ₂' * Real.sin θ₂) +
      (B φ₁ * Real.cos θ₁ - B φ₂ * Real.cos θ₂) := by
    simp only [sphericalRHS₁_def, A, B]; ring
  rw [heq]
  have hEφ : 0 ≤ 3 * E * |θ₁ - θ₂| := mul_nonneg (by positivity) (abs_nonneg _)
  calc |(A φ₁ φ₁' * Real.sin θ₁ - A φ₂ φ₂' * Real.sin θ₂) +
        (B φ₁ * Real.cos θ₁ - B φ₂ * Real.cos θ₂)|
      ≤ |A φ₁ φ₁' * Real.sin θ₁ - A φ₂ φ₂' * Real.sin θ₂| +
        |B φ₁ * Real.cos θ₁ - B φ₂ * Real.cos θ₂| := abs_add_le _ _
    _ ≤ (8 * E * |φ₁ - φ₂| + |φ₁' - φ₂'| + (5 * E + |φ₂'|) * |θ₁ - θ₂|) +
        (2 * E * |φ₁ - φ₂| + 2 * E * |θ₁ - θ₂|) := add_le_add hm1' hm2'
    _ ≤ (10 * E + |φ₂'|) * (|φ₁ - φ₂| + |θ₁ - θ₂|) + |φ₁' - φ₂'| := by
        rw [mul_add, add_mul, add_mul]
        have h1 : 0 ≤ |φ₂'| * |φ₁ - φ₂| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
        linarith

/-- Lipschitz difference estimate on `sphericalRHS₂`. -/
theorem abs_sphericalRHS₂_sub_le (EHat : Matrix (Fin 3) (Fin 3) ℝ) (φ₁ θ₁ θ₁' φ₂ θ₂ θ₂' : ℝ) :
    |sphericalRHS₂ EHat φ₁ θ₁ θ₁' - sphericalRHS₂ EHat φ₂ θ₂ θ₂'| ≤
      20 * eBound EHat * (|φ₁ - φ₂| + |θ₁ - θ₂|) + |θ₁' - θ₂'| := by
  let E := eBound EHat
  have hE : 0 ≤ E := eBound_nonneg EHat
  have h00 : |EHat 0 0| ≤ E := abs_E00_le_eBound EHat
  have h11 : |EHat 1 1| ≤ E := abs_E11_le_eBound EHat
  have h01 : |EHat 0 1| ≤ E := abs_E01_le_eBound EHat
  have h02 : |EHat 0 2| ≤ E := abs_E02_le_eBound EHat
  have h12 : |EHat 1 2| ≤ E := abs_E12_le_eBound EHat
  let C : ℝ → ℝ := fun φ ↦ (EHat 1 1 - EHat 0 0) * Real.cos φ ^ 2 -
    2 * EHat 0 1 * Real.cos φ * Real.sin φ + EHat 2 2 - EHat 1 1
  let D : ℝ → ℝ := fun φ ↦ EHat 1 2 * Real.sin φ + EHat 0 2 * Real.cos φ
  let p : ℝ → ℝ := fun θ ↦ Real.sin θ * Real.cos θ
  let q : ℝ → ℝ := fun θ ↦ 2 * Real.sin θ ^ 2 - 1
  have hp_bnd : |p θ₁| ≤ 1 := by
    dsimp only [p]; rw [abs_mul]
    exact (mul_le_mul (Real.abs_sin_le_one θ₁) (Real.abs_cos_le_one θ₁)
      (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
  have hq_bnd : |q θ₁| ≤ 1 := by
    dsimp only [q]
    have h0 : 0 ≤ Real.sin θ₁ ^ 2 := sq_nonneg _
    have h1 : Real.sin θ₁ ^ 2 ≤ 1 := by
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hC_bnd : |C φ₂| ≤ 6 * E := by
    have hc1 : |(EHat 1 1 - EHat 0 0) * Real.cos φ₂ ^ 2| ≤ 2 * E := by
      rw [abs_mul, abs_pow]
      have hcc : |Real.cos φ₂| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _)
      calc |EHat 1 1 - EHat 0 0| * |Real.cos φ₂| ^ 2 ≤ (|EHat 1 1| + |EHat 0 0|) * 1 := by
            gcongr; exact abs_sub _ _
        _ ≤ 2 * E := by linarith
    have hc2 : |2 * EHat 0 1 * Real.cos φ₂ * Real.sin φ₂| ≤ 2 * E := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc 2 * |EHat 0 1| * |Real.cos φ₂| * |Real.sin φ₂| ≤ 2 * E * 1 * 1 := by
            gcongr
            · exact Real.abs_cos_le_one _
            · exact Real.abs_sin_le_one _
        _ = 2 * E := by ring
    dsimp only [C]
    have ha1 := abs_sub ((EHat 1 1 - EHat 0 0) * Real.cos φ₂ ^ 2 -
      2 * EHat 0 1 * Real.cos φ₂ * Real.sin φ₂ + EHat 2 2) (EHat 1 1)
    have ha2 := abs_add_le ((EHat 1 1 - EHat 0 0) * Real.cos φ₂ ^ 2 -
      2 * EHat 0 1 * Real.cos φ₂ * Real.sin φ₂) (EHat 2 2)
    have ha3 := abs_sub ((EHat 1 1 - EHat 0 0) * Real.cos φ₂ ^ 2)
      (2 * EHat 0 1 * Real.cos φ₂ * Real.sin φ₂)
    linarith [abs_E22_le_eBound EHat]
  have hD_bnd : |D φ₂| ≤ 2 * E := by
    dsimp only [D]
    calc |EHat 1 2 * Real.sin φ₂ + EHat 0 2 * Real.cos φ₂|
        ≤ |EHat 1 2 * Real.sin φ₂| + |EHat 0 2 * Real.cos φ₂| := abs_add_le _ _
      _ = |EHat 1 2| * |Real.sin φ₂| + |EHat 0 2| * |Real.cos φ₂| := by rw [abs_mul, abs_mul]
      _ ≤ E * 1 + E * 1 := by
          gcongr
          · exact Real.abs_sin_le_one _
          · exact Real.abs_cos_le_one _
      _ = 2 * E := by ring
  have hC_diff : |C φ₁ - C φ₂| ≤ 8 * E * |φ₁ - φ₂| := by
    have heq : C φ₁ - C φ₂ =
        (EHat 1 1 - EHat 0 0) * (Real.cos φ₁ ^ 2 - Real.cos φ₂ ^ 2) -
          (2 * EHat 0 1) * (Real.cos φ₁ * Real.sin φ₁ - Real.cos φ₂ * Real.sin φ₂) := by
      dsimp only [C]; ring
    rw [heq]
    have t1 : |(EHat 1 1 - EHat 0 0) * (Real.cos φ₁ ^ 2 - Real.cos φ₂ ^ 2)| ≤
        4 * E * |φ₁ - φ₂| := by
      rw [abs_mul]
      calc |EHat 1 1 - EHat 0 0| * |Real.cos φ₁ ^ 2 - Real.cos φ₂ ^ 2|
          ≤ (|EHat 1 1| + |EHat 0 0|) * (2 * |φ₁ - φ₂|) :=
            mul_le_mul (abs_sub _ _) (abs_cos_sq_sub_cos_sq_le φ₁ φ₂) (abs_nonneg _) (by positivity)
        _ ≤ (2 * E) * (2 * |φ₁ - φ₂|) := by gcongr; linarith
        _ = 4 * E * |φ₁ - φ₂| := by ring
    have t2 : |(2 * EHat 0 1) * (Real.cos φ₁ * Real.sin φ₁ - Real.cos φ₂ * Real.sin φ₂)| ≤
        4 * E * |φ₁ - φ₂| := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc 2 * |EHat 0 1| * |Real.cos φ₁ * Real.sin φ₁ - Real.cos φ₂ * Real.sin φ₂|
          ≤ (2 * E) * (2 * |φ₁ - φ₂|) :=
            mul_le_mul (by linarith) (abs_cos_mul_sin_sub_le φ₁ φ₂) (abs_nonneg _) (by positivity)
        _ = 4 * E * |φ₁ - φ₂| := by ring
    exact (abs_sub _ _).trans (by linarith)
  have hD_diff : |D φ₁ - D φ₂| ≤ 2 * E * |φ₁ - φ₂| := by
    have heq : D φ₁ - D φ₂ =
        EHat 1 2 * (Real.sin φ₁ - Real.sin φ₂) + EHat 0 2 * (Real.cos φ₁ - Real.cos φ₂) := by
      dsimp only [D]; ring
    rw [heq]
    calc |EHat 1 2 * (Real.sin φ₁ - Real.sin φ₂) + EHat 0 2 * (Real.cos φ₁ - Real.cos φ₂)|
        ≤ |EHat 1 2 * (Real.sin φ₁ - Real.sin φ₂)| +
          |EHat 0 2 * (Real.cos φ₁ - Real.cos φ₂)| := abs_add_le _ _
      _ = |EHat 1 2| * |Real.sin φ₁ - Real.sin φ₂| +
          |EHat 0 2| * |Real.cos φ₁ - Real.cos φ₂| := by rw [abs_mul, abs_mul]
      _ ≤ E * |φ₁ - φ₂| + E * |φ₁ - φ₂| :=
          add_le_add (mul_le_mul h12 (Real.abs_sin_sub_sin_le φ₁ φ₂) (abs_nonneg _) hE)
            (mul_le_mul h02 (Real.abs_cos_sub_cos_le φ₁ φ₂) (abs_nonneg _) hE)
      _ = 2 * E * |φ₁ - φ₂| := by ring
  have hp_diff : |p θ₁ - p θ₂| ≤ 2 * |θ₁ - θ₂| := abs_sin_mul_cos_sub_le θ₁ θ₂
  have hq_diff : |q θ₁ - q θ₂| ≤ 4 * |θ₁ - θ₂| := by
    have heq : q θ₁ - q θ₂ = 2 * (Real.sin θ₁ ^ 2 - Real.sin θ₂ ^ 2) := by
      dsimp only [q]; ring
    rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_sin_sq_sub_sin_sq_le θ₁ θ₂]
  have hm1 := abs_mul_sub_mul_le (a := C φ₁) (b := p θ₁) (c := C φ₂) (d := p θ₂) hp_bnd hC_bnd
  rw [mul_one] at hm1
  have hm1' : |C φ₁ * p θ₁ - C φ₂ * p θ₂| ≤ 8 * E * |φ₁ - φ₂| + 12 * E * |θ₁ - θ₂| := by
    have hs := mul_le_mul_of_nonneg_left hp_diff (by positivity : 0 ≤ 6 * E)
    linarith
  have hm2 := abs_mul_sub_mul_le (a := D φ₁) (b := q θ₁) (c := D φ₂) (d := q θ₂) hq_bnd hD_bnd
  rw [mul_one] at hm2
  have hm2' : |D φ₁ * q θ₁ - D φ₂ * q θ₂| ≤ 2 * E * |φ₁ - φ₂| + 8 * E * |θ₁ - θ₂| := by
    have hs := mul_le_mul_of_nonneg_left hq_diff (by positivity : 0 ≤ 2 * E)
    linarith
  have heq : sphericalRHS₂ EHat φ₁ θ₁ θ₁' - sphericalRHS₂ EHat φ₂ θ₂ θ₂' =
      (C φ₁ * p θ₁ - C φ₂ * p θ₂) + (D φ₁ * q θ₁ - D φ₂ * q θ₂) - (θ₁' - θ₂') := by
    simp only [sphericalRHS₂_def, C, D, p, q]; ring
  rw [heq]
  have ha := abs_sub ((C φ₁ * p θ₁ - C φ₂ * p θ₂) + (D φ₁ * q θ₁ - D φ₂ * q θ₂)) (θ₁' - θ₂')
  have hb := abs_add_le (C φ₁ * p θ₁ - C φ₂ * p θ₂) (D φ₁ * q θ₁ - D φ₂ * q θ₂)
  have h1 : 0 ≤ 10 * E * |φ₁ - φ₂| := mul_nonneg (by positivity) (abs_nonneg _)
  rw [mul_add]
  change _ ≤ 20 * E * |φ₁ - φ₂| + 20 * E * |θ₁ - θ₂| + |θ₁' - θ₂'|
  linarith

/-- Explicit uniform coefficient for the $O(\mu)$ Lipschitz constant of
`exactChiXiForcing₁` and `exactChiXiForcing₂` on the strip `mSin ≤ sin(θBase + μ * q 2)`. -/
noncomputable def exactForcingLipCoef (θBase mSin ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ)
    (M : ℝ) : ℝ :=
  let s := (Real.sin θBase)⁻¹
  let r := mSin⁻¹
  let W := |ωHat| + s * M
  let E := eBound EHat
  let cG1 := (10 * E + W) * (s + 1) + s + 2 * (W * M + s * M + W)
  let bG1 := 7 * E + W + 2 * W * M
  let L1 := r * cG1 + r ^ 2 * bG1 + M * r + r ^ 2 * M
  let L2 := 2 * W ^ 2 + 2 * W * s + 2 * s * M + (20 * E * (s + 1) + 1)
  max L1 L2

/-- Definitional unfolding of `Dynamics.InertialLLG.exactForcingLipCoef`. -/
lemma exactForcingLipCoef_def (θBase mSin ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ) (M : ℝ) :
    exactForcingLipCoef θBase mSin ωHat EHat M =
      let s := (Real.sin θBase)⁻¹
      let r := mSin⁻¹
      let W := |ωHat| + s * M
      let E := eBound EHat
      let cG1 := (10 * E + W) * (s + 1) + s + 2 * (W * M + s * M + W)
      let bG1 := 7 * E + W + 2 * W * M
      let L1 := r * cG1 + r ^ 2 * bG1 + M * r + r ^ 2 * M
      let L2 := 2 * W ^ 2 + 2 * W * s + 2 * s * M + (20 * E * (s + 1) + 1)
      max L1 L2 := rfl

/-- Nonnegativity of `exactForcingLipCoef` when `0 < sin θBase`, `0 < mSin`, `0 ≤ M`. -/
theorem exactForcingLipCoef_nonneg {θBase mSin : ℝ} (hs₀ : 0 < Real.sin θBase) (hmSin : 0 < mSin)
    (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ) {M : ℝ} (hM : 0 ≤ M) :
    0 ≤ exactForcingLipCoef θBase mSin ωHat EHat M := by
  have hE : 0 ≤ eBound EHat := eBound_nonneg EHat
  have hs : 0 < (Real.sin θBase)⁻¹ := inv_pos.mpr hs₀
  have hr : 0 < mSin⁻¹ := inv_pos.mpr hmSin
  rw [exactForcingLipCoef_def]
  positivity

private lemma abs_exactChiXiForcing₁_sub_le {θBase φBase ωHat mSin μ M : ℝ}
    {EHat : Matrix (Fin 3) (Fin 3) ℝ} (hs₀ : 0 < Real.sin θBase) (hmSin : 0 < mSin)
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) (τ : ℝ) {q₁ q₂ : Fin 4 → ℝ}
    (hq₁ : ‖q₁‖ ≤ M) (hq₂ : ‖q₂‖ ≤ M)
    (hsin₁ : mSin ≤ Real.sin (θBase + μ * q₁ 2))
    (hsin₂ : mSin ≤ Real.sin (θBase + μ * q₂ 2)) :
    let s := (Real.sin θBase)⁻¹
    let r := mSin⁻¹
    let W := |ωHat| + s * M
    let E := eBound EHat
    let cG1 := (10 * E + W) * (s + 1) + s + 2 * (W * M + s * M + W)
    let bG1 := 7 * E + W + 2 * W * M
    |exactChiXiForcing₁ ωHat EHat θBase φBase μ τ q₁ -
      exactChiXiForcing₁ ωHat EHat θBase φBase μ τ q₂| ≤
      (r * cG1 + r ^ 2 * bG1 + M * r + r ^ 2 * M) * μ * ‖q₁ - q₂‖ := by
  intro s r W E cG1 bG1
  have hM : 0 ≤ M := (norm_nonneg q₁).trans hq₁
  have hs_pos : 0 < s := inv_pos.mpr hs₀
  have hr_pos : 0 < r := inv_pos.mpr hmSin
  have hE : 0 ≤ E := eBound_nonneg EHat
  have hW : 0 ≤ W := by positivity
  have hΔ : 0 ≤ ‖q₁ - q₂‖ := norm_nonneg _
  have hs₀_le1 : Real.sin θBase ≤ 1 := Real.sin_le_one θBase
  have hs1 : 0 < Real.sin (θBase + μ * q₁ 2) := lt_of_lt_of_le hmSin hsin₁
  have hs2 : 0 < Real.sin (θBase + μ * q₂ 2) := lt_of_lt_of_le hmSin hsin₂
  have hq1_3 : |q₁ 3| ≤ M := (abs_fin4_le_norm q₁ 3).trans hq₁
  have hq2_1 : |q₂ 1| ≤ M := (abs_fin4_le_norm q₂ 1).trans hq₂
  have hq2_2 : |q₂ 2| ≤ M := (abs_fin4_le_norm q₂ 2).trans hq₂
  have hq2_3 : |q₂ 3| ≤ M := (abs_fin4_le_norm q₂ 3).trans hq₂
  have hd0 : |q₁ 0 - q₂ 0| ≤ ‖q₁ - q₂‖ := abs_fin4_le_norm (q₁ - q₂) 0
  have hd1 : |q₁ 1 - q₂ 1| ≤ ‖q₁ - q₂‖ := abs_fin4_le_norm (q₁ - q₂) 1
  have hd2 : |q₁ 2 - q₂ 2| ≤ ‖q₁ - q₂‖ := abs_fin4_le_norm (q₁ - q₂) 2
  have hd3 : |q₁ 3 - q₂ 3| ≤ ‖q₁ - q₂‖ := abs_fin4_le_norm (q₁ - q₂) 3
  let φ₁ := φBase + μ * ωHat * τ + μ * s * q₁ 0
  let φ₂ := φBase + μ * ωHat * τ + μ * s * q₂ 0
  let φ₁' := μ * (ωHat + s * q₁ 1)
  let φ₂' := μ * (ωHat + s * q₂ 1)
  let θ₁ := θBase + μ * q₁ 2
  let θ₂ := θBase + μ * q₂ 2
  have hφ_diff : |φ₁ - φ₂| ≤ μ * s * ‖q₁ - q₂‖ := by
    rw [show φ₁ - φ₂ = μ * s * (q₁ 0 - q₂ 0) by dsimp [φ₁, φ₂]; ring, abs_mul,
      abs_of_pos (mul_pos hμ hs_pos)]
    exact mul_le_mul_of_nonneg_left hd0 (by positivity)
  have hφ'_diff : |φ₁' - φ₂'| ≤ μ * s * ‖q₁ - q₂‖ := by
    rw [show φ₁' - φ₂' = μ * s * (q₁ 1 - q₂ 1) by dsimp [φ₁', φ₂']; ring, abs_mul,
      abs_of_pos (mul_pos hμ hs_pos)]
    exact mul_le_mul_of_nonneg_left hd1 (by positivity)
  have hθ_diff : |θ₁ - θ₂| ≤ μ * ‖q₁ - q₂‖ := by
    rw [show θ₁ - θ₂ = μ * (q₁ 2 - q₂ 2) by dsimp [θ₁, θ₂]; ring, abs_mul, abs_of_pos hμ]
    exact mul_le_mul_of_nonneg_left hd2 hμ.le
  have hW1 : |ωHat + s * q₁ 1| ≤ W := by
    have hq1_1 : |q₁ 1| ≤ M := (abs_fin4_le_norm q₁ 1).trans hq₁
    calc |ωHat + s * q₁ 1| ≤ |ωHat| + |s * q₁ 1| := abs_add_le _ _
      _ = |ωHat| + s * |q₁ 1| := by rw [abs_mul, abs_of_pos hs_pos]
      _ ≤ |ωHat| + s * M := by gcongr
  have hW2 : |ωHat + s * q₂ 1| ≤ W := by
    calc |ωHat + s * q₂ 1| ≤ |ωHat| + |s * q₂ 1| := abs_add_le _ _
      _ = |ωHat| + s * |q₂ 1| := by rw [abs_mul, abs_of_pos hs_pos]
      _ ≤ |ωHat| + s * M := by gcongr
  have hφ₂'_leW : |φ₂'| ≤ W := by
    have hb : |φ₂'| ≤ μ * W := by
      dsimp [φ₂']; rw [abs_mul, abs_of_pos hμ]; exact mul_le_mul_of_nonneg_left hW2 hμ.le
    exact hb.trans (mul_le_of_le_one_left hW hμ1)
  have hR1 : |Real.sin θBase / Real.sin θ₁| ≤ r := by
    rw [abs_of_pos (div_pos hs₀ hs1), div_eq_mul_inv]
    exact mul_le_mul hs₀_le1 (inv_anti₀ hmSin hsin₁) (inv_nonneg.mpr hs1.le) zero_le_one |>.trans_eq
      (one_mul r)
  have hR_diff : |Real.sin θBase / Real.sin θ₁ - Real.sin θBase / Real.sin θ₂| ≤
      r ^ 2 * (μ * ‖q₁ - q₂‖) := by
    have heq : Real.sin θBase / Real.sin θ₁ - Real.sin θBase / Real.sin θ₂ =
        Real.sin θBase * (Real.sin θ₂ - Real.sin θ₁) / (Real.sin θ₁ * Real.sin θ₂) := by
      rw [div_sub_div _ _ hs1.ne' hs2.ne']; ring
    rw [heq, abs_div, abs_mul, abs_of_pos hs₀, abs_of_pos (mul_pos hs1 hs2), div_eq_mul_inv]
    have hnum : Real.sin θBase * |Real.sin θ₂ - Real.sin θ₁| ≤ 1 * (μ * ‖q₁ - q₂‖) :=
      mul_le_mul hs₀_le1 ((Real.abs_sin_sub_sin_le θ₂ θ₁).trans (by
        rw [abs_sub_comm]; exact hθ_diff)) (abs_nonneg _) zero_le_one
    have hinv : (Real.sin θ₁ * Real.sin θ₂)⁻¹ ≤ r ^ 2 := by
      have hm : mSin ^ 2 ≤ Real.sin θ₁ * Real.sin θ₂ := by
        rw [sq]; exact mul_le_mul hsin₁ hsin₂ hmSin.le hs1.le
      exact (inv_anti₀ (sq_pos_of_pos hmSin) hm).trans_eq (inv_pow mSin 2).symm
    calc Real.sin θBase * |Real.sin θ₂ - Real.sin θ₁| * (Real.sin θ₁ * Real.sin θ₂)⁻¹
        ≤ (1 * (μ * ‖q₁ - q₂‖)) * r ^ 2 := mul_le_mul hnum hinv (by positivity) (by positivity)
      _ = r ^ 2 * (μ * ‖q₁ - q₂‖) := by ring
  have h1mR2 : |1 - Real.sin θBase / Real.sin θ₂| ≤ μ * M * r := by
    have heq : 1 - Real.sin θBase / Real.sin θ₂ =
        (Real.sin θ₂ - Real.sin θBase) / Real.sin θ₂ := one_sub_div hs2.ne'
    rw [heq, abs_div, abs_of_pos hs2, div_eq_mul_inv]
    have hnum : |Real.sin θ₂ - Real.sin θBase| ≤ μ * M := by
      have hsub : |θ₂ - θBase| ≤ μ * M := by
        rw [show θ₂ - θBase = μ * q₂ 2 by dsimp [θ₂]; ring, abs_mul, abs_of_pos hμ]
        exact mul_le_mul_of_nonneg_left hq2_2 hμ.le
      exact (Real.abs_sin_sub_sin_le θ₂ θBase).trans hsub
    calc |Real.sin θ₂ - Real.sin θBase| * (Real.sin θ₂)⁻¹ ≤ (μ * M) * r :=
          mul_le_mul hnum (inv_anti₀ hmSin hsin₂) (inv_nonneg.mpr hs2.le) (by positivity)
      _ = μ * M * r := by ring
  let G : (Fin 4 → ℝ) → ℝ := fun q ↦
    μ * sphericalRHS₁ EHat (φBase + μ * ωHat * τ + μ * s * q 0)
        (μ * (ωHat + s * q 1)) (θBase + μ * q 2) -
      2 * μ * Real.cos (θBase + μ * q 2) * (ωHat + s * q 1) * q 3
  have hG2_bnd : |G q₂| ≤ bG1 * μ := by
    have hrhs := (abs_sphericalRHS₁_le EHat φ₂ φ₂' θ₂).trans (add_le_add le_rfl hφ₂'_leW)
    have h1 : |μ * sphericalRHS₁ EHat φ₂ φ₂' θ₂| ≤ (7 * E + W) * μ := by
      rw [abs_mul, abs_of_pos hμ]
      exact (mul_le_mul_of_nonneg_left hrhs hμ.le).trans_eq (by ring)
    have h2 : |2 * μ * Real.cos θ₂ * (ωHat + s * q₂ 1) * q₂ 3| ≤ 2 * W * M * μ := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hμ]
      calc 2 * μ * |Real.cos θ₂| * |ωHat + s * q₂ 1| * |q₂ 3|
          ≤ 2 * μ * 1 * W * M := by gcongr; exact Real.abs_cos_le_one _
        _ = 2 * W * M * μ := by ring
    dsimp [G, φ₂, φ₂', θ₂, s, bG1] at h1 h2 ⊢
    exact (abs_sub _ _).trans (by linarith)
  have hG_diff : |G q₁ - G q₂| ≤ cG1 * (μ * ‖q₁ - q₂‖) := by
    have hrhs_diff : |sphericalRHS₁ EHat φ₁ φ₁' θ₁ - sphericalRHS₁ EHat φ₂ φ₂' θ₂| ≤
        ((10 * E + W) * (s + 1) + s) * (μ * ‖q₁ - q₂‖) := by
      have h0 := abs_sphericalRHS₁_sub_le EHat φ₁ φ₁' θ₁ φ₂ φ₂' θ₂
      have h1 : |φ₁ - φ₂| + |θ₁ - θ₂| ≤ (s + 1) * (μ * ‖q₁ - q₂‖) := by
        rw [add_mul, one_mul]
        exact add_le_add (hφ_diff.trans_eq (by ring)) hθ_diff
      have h2 : (10 * E + |φ₂'|) * (|φ₁ - φ₂| + |θ₁ - θ₂|) ≤
          (10 * E + W) * ((s + 1) * (μ * ‖q₁ - q₂‖)) :=
        mul_le_mul (add_le_add le_rfl hφ₂'_leW) h1 (by positivity) (by positivity)
      have h3 : |φ₁' - φ₂'| ≤ s * (μ * ‖q₁ - q₂‖) := hφ'_diff.trans_eq (by ring)
      calc _ ≤ (10 * E + |φ₂'|) * (|φ₁ - φ₂| + |θ₁ - θ₂|) + |φ₁' - φ₂'| := h0
        _ ≤ (10 * E + W) * ((s + 1) * (μ * ‖q₁ - q₂‖)) + s * (μ * ‖q₁ - q₂‖) :=
            add_le_add h2 h3
        _ = ((10 * E + W) * (s + 1) + s) * (μ * ‖q₁ - q₂‖) := by ring
    have hcos_prod : |Real.cos θ₁ * (ωHat + s * q₁ 1) * q₁ 3 -
        Real.cos θ₂ * (ωHat + s * q₂ 1) * q₂ 3| ≤ (W * M + s * M + W) * ‖q₁ - q₂‖ := by
      have hu_diff : |Real.cos θ₁ * (ωHat + s * q₁ 1) - Real.cos θ₂ * (ωHat + s * q₂ 1)| ≤
          (W + s) * ‖q₁ - q₂‖ := by
        have hm := abs_mul_sub_mul_le (a := Real.cos θ₁) (b := ωHat + s * q₁ 1)
          (c := Real.cos θ₂) (d := ωHat + s * q₂ 1) hW1 (Real.abs_cos_le_one θ₂)
        have hcd : |(ωHat + s * q₁ 1) - (ωHat + s * q₂ 1)| ≤ s * ‖q₁ - q₂‖ := by
          rw [show (ωHat + s * q₁ 1) - (ωHat + s * q₂ 1) = s * (q₁ 1 - q₂ 1) by ring, abs_mul,
            abs_of_pos hs_pos]
          gcongr
        have hcc : |Real.cos θ₁ - Real.cos θ₂| ≤ ‖q₁ - q₂‖ :=
          (Real.abs_cos_sub_cos_le θ₁ θ₂).trans (hθ_diff.trans (mul_le_of_le_one_left hΔ hμ1))
        calc _ ≤ |Real.cos θ₁ - Real.cos θ₂| * W + 1 * |(ωHat + s * q₁ 1) - (ωHat + s * q₂ 1)| :=
              hm
          _ ≤ ‖q₁ - q₂‖ * W + 1 * (s * ‖q₁ - q₂‖) := add_le_add (mul_le_mul_of_nonneg_right hcc hW)
              (mul_le_mul_of_nonneg_left hcd zero_le_one)
          _ = (W + s) * ‖q₁ - q₂‖ := by ring
      have hu₂_bnd : |Real.cos θ₂ * (ωHat + s * q₂ 1)| ≤ W := by
        rw [abs_mul]
        exact (mul_le_mul (Real.abs_cos_le_one _) hW2 (abs_nonneg _) zero_le_one).trans_eq
          (one_mul W)
      have hm := abs_mul_sub_mul_le (a := Real.cos θ₁ * (ωHat + s * q₁ 1)) (b := q₁ 3)
        (c := Real.cos θ₂ * (ωHat + s * q₂ 1)) (d := q₂ 3) hq1_3 hu₂_bnd
      calc _ ≤ |Real.cos θ₁ * (ωHat + s * q₁ 1) - Real.cos θ₂ * (ωHat + s * q₂ 1)| * M +
            W * |q₁ 3 - q₂ 3| := hm
        _ ≤ (W + s) * ‖q₁ - q₂‖ * M + W * ‖q₁ - q₂‖ :=
            add_le_add (mul_le_mul_of_nonneg_right hu_diff hM) (mul_le_mul_of_nonneg_left hd3 hW)
        _ = (W * M + s * M + W) * ‖q₁ - q₂‖ := by ring
    have heq : G q₁ - G q₂ =
        μ * (sphericalRHS₁ EHat φ₁ φ₁' θ₁ - sphericalRHS₁ EHat φ₂ φ₂' θ₂) -
        (2 * μ) * (Real.cos θ₁ * (ωHat + s * q₁ 1) * q₁ 3 -
          Real.cos θ₂ * (ωHat + s * q₂ 1) * q₂ 3) := by
      dsimp [G, φ₁, φ₂, φ₁', φ₂', θ₁, θ₂, s]; ring
    rw [heq]
    have ht1 : |μ * (sphericalRHS₁ EHat φ₁ φ₁' θ₁ - sphericalRHS₁ EHat φ₂ φ₂' θ₂)| ≤
        ((10 * E + W) * (s + 1) + s) * (μ * ‖q₁ - q₂‖) := by
      rw [abs_mul, abs_of_pos hμ]
      exact (mul_le_mul_of_nonneg_left hrhs_diff hμ.le).trans
        (mul_le_of_le_one_left (by positivity) hμ1)
    have ht2 : |(2 * μ) * (Real.cos θ₁ * (ωHat + s * q₁ 1) * q₁ 3 -
        Real.cos θ₂ * (ωHat + s * q₂ 1) * q₂ 3)| ≤ 2 * (W * M + s * M + W) * (μ * ‖q₁ - q₂‖) := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * μ)]
      exact (mul_le_mul_of_nonneg_left hcos_prod (by positivity)).trans_eq (by ring)
    exact (abs_sub _ _).trans (by dsimp [cG1]; linarith)
  have heq : exactChiXiForcing₁ ωHat EHat θBase φBase μ τ q₁ -
      exactChiXiForcing₁ ωHat EHat θBase φBase μ τ q₂ =
      ((Real.sin θBase / Real.sin θ₁) * (G q₁ - G q₂) +
        (Real.sin θBase / Real.sin θ₁ - Real.sin θBase / Real.sin θ₂) * G q₂) +
      ((1 - Real.sin θBase / Real.sin θ₂) * (q₁ 3 - q₂ 3) -
        (Real.sin θBase / Real.sin θ₁ - Real.sin θBase / Real.sin θ₂) * q₁ 3) := by
    simp only [exactChiXiForcing₁_def, G, θ₁, θ₂, s]; ring
  rw [heq]
  have ht1 : |(Real.sin θBase / Real.sin θ₁) * (G q₁ - G q₂)| ≤ r * cG1 * (μ * ‖q₁ - q₂‖) := by
    rw [abs_mul]
    exact (mul_le_mul hR1 hG_diff (abs_nonneg _) hr_pos.le).trans_eq (by ring)
  have ht2 : |(Real.sin θBase / Real.sin θ₁ - Real.sin θBase / Real.sin θ₂) * G q₂| ≤
      r ^ 2 * bG1 * (μ * ‖q₁ - q₂‖) := by
    rw [abs_mul]
    calc _ ≤ (r ^ 2 * (μ * ‖q₁ - q₂‖)) * (bG1 * μ) := mul_le_mul hR_diff hG2_bnd (abs_nonneg _)
          (by positivity)
      _ ≤ (r ^ 2 * (μ * ‖q₁ - q₂‖)) * (bG1 * 1) := by gcongr
      _ = r ^ 2 * bG1 * (μ * ‖q₁ - q₂‖) := by ring
  have ht3 : |(1 - Real.sin θBase / Real.sin θ₂) * (q₁ 3 - q₂ 3)| ≤ M * r * (μ * ‖q₁ - q₂‖) := by
    rw [abs_mul]
    exact (mul_le_mul h1mR2 hd3 (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have ht4 : |(Real.sin θBase / Real.sin θ₁ - Real.sin θBase / Real.sin θ₂) * q₁ 3| ≤
      r ^ 2 * M * (μ * ‖q₁ - q₂‖) := by
    rw [abs_mul]
    exact (mul_le_mul hR_diff hq1_3 (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have ha := abs_add_le ((Real.sin θBase / Real.sin θ₁) * (G q₁ - G q₂) +
    (Real.sin θBase / Real.sin θ₁ - Real.sin θBase / Real.sin θ₂) * G q₂)
    ((1 - Real.sin θBase / Real.sin θ₂) * (q₁ 3 - q₂ 3) -
      (Real.sin θBase / Real.sin θ₁ - Real.sin θBase / Real.sin θ₂) * q₁ 3)
  have hb := abs_add_le ((Real.sin θBase / Real.sin θ₁) * (G q₁ - G q₂))
    ((Real.sin θBase / Real.sin θ₁ - Real.sin θBase / Real.sin θ₂) * G q₂)
  have hc := abs_sub ((1 - Real.sin θBase / Real.sin θ₂) * (q₁ 3 - q₂ 3))
    ((Real.sin θBase / Real.sin θ₁ - Real.sin θBase / Real.sin θ₂) * q₁ 3)
  linarith

private lemma abs_exactChiXiForcing₂_sub_le {θBase φBase ωHat μ M : ℝ}
    {EHat : Matrix (Fin 3) (Fin 3) ℝ} (hs₀ : 0 < Real.sin θBase)
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) (τ : ℝ) {q₁ q₂ : Fin 4 → ℝ}
    (hq₁ : ‖q₁‖ ≤ M) (hq₂ : ‖q₂‖ ≤ M) :
    let s := (Real.sin θBase)⁻¹
    let W := |ωHat| + s * M
    let E := eBound EHat
    |exactChiXiForcing₂ ωHat EHat θBase φBase μ τ q₁ -
      exactChiXiForcing₂ ωHat EHat θBase φBase μ τ q₂| ≤
      (2 * W ^ 2 + 2 * W * s + 2 * s * M + (20 * E * (s + 1) + 1)) * μ * ‖q₁ - q₂‖ := by
  intro s W E
  have hM : 0 ≤ M := (norm_nonneg q₁).trans hq₁
  have hs_pos : 0 < s := inv_pos.mpr hs₀
  have hW : 0 ≤ W := by positivity
  have hΔ : 0 ≤ ‖q₁ - q₂‖ := norm_nonneg _
  have hq1_1 : |q₁ 1| ≤ M := (abs_fin4_le_norm q₁ 1).trans hq₁
  have hq2_1 : |q₂ 1| ≤ M := (abs_fin4_le_norm q₂ 1).trans hq₂
  have hq2_2 : |q₂ 2| ≤ M := (abs_fin4_le_norm q₂ 2).trans hq₂
  have hd0 : |q₁ 0 - q₂ 0| ≤ ‖q₁ - q₂‖ := abs_fin4_le_norm (q₁ - q₂) 0
  have hd1 : |q₁ 1 - q₂ 1| ≤ ‖q₁ - q₂‖ := abs_fin4_le_norm (q₁ - q₂) 1
  have hd2 : |q₁ 2 - q₂ 2| ≤ ‖q₁ - q₂‖ := abs_fin4_le_norm (q₁ - q₂) 2
  have hd3 : |q₁ 3 - q₂ 3| ≤ ‖q₁ - q₂‖ := abs_fin4_le_norm (q₁ - q₂) 3
  let φ₁ := φBase + μ * ωHat * τ + μ * s * q₁ 0
  let φ₂ := φBase + μ * ωHat * τ + μ * s * q₂ 0
  let θ₁ := θBase + μ * q₁ 2
  let θ₂ := θBase + μ * q₂ 2
  let θ₁' := μ * q₁ 3
  let θ₂' := μ * q₂ 3
  have hθ_diff : |θ₁ - θ₂| ≤ μ * ‖q₁ - q₂‖ := by
    rw [show θ₁ - θ₂ = μ * (q₁ 2 - q₂ 2) by dsimp [θ₁, θ₂]; ring, abs_mul, abs_of_pos hμ]
    exact mul_le_mul_of_nonneg_left hd2 hμ.le
  have hθ'_diff : |θ₁' - θ₂'| ≤ μ * ‖q₁ - q₂‖ := by
    rw [show θ₁' - θ₂' = μ * (q₁ 3 - q₂ 3) by dsimp [θ₁', θ₂']; ring, abs_mul, abs_of_pos hμ]
    exact mul_le_mul_of_nonneg_left hd3 hμ.le
  have hW1 : |ωHat + s * q₁ 1| ≤ W := by
    calc |ωHat + s * q₁ 1| ≤ |ωHat| + |s * q₁ 1| := abs_add_le _ _
      _ = |ωHat| + s * |q₁ 1| := by rw [abs_mul, abs_of_pos hs_pos]
      _ ≤ |ωHat| + s * M := by gcongr
  have hW2 : |ωHat + s * q₂ 1| ≤ W := by
    calc |ωHat + s * q₂ 1| ≤ |ωHat| + |s * q₂ 1| := abs_add_le _ _
      _ = |ωHat| + s * |q₂ 1| := by rw [abs_mul, abs_of_pos hs_pos]
      _ ≤ |ωHat| + s * M := by gcongr
  have ht1 : |Real.cos θ₁ * Real.sin θ₁ * μ * (ωHat + s * q₁ 1) ^ 2 -
      Real.cos θ₂ * Real.sin θ₂ * μ * (ωHat + s * q₂ 1) ^ 2| ≤
      (2 * W ^ 2 + 2 * W * s) * μ * ‖q₁ - q₂‖ := by
    have hwsq1 : |(ωHat + s * q₁ 1) ^ 2| ≤ W ^ 2 := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hW1 2
    have hcs2 : |Real.cos θ₂ * Real.sin θ₂| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul (Real.abs_cos_le_one θ₂) (Real.abs_sin_le_one θ₂)
        (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
    have hm := abs_mul_sub_mul_le (a := Real.cos θ₁ * Real.sin θ₁) (b := (ωHat + s * q₁ 1) ^ 2)
      (c := Real.cos θ₂ * Real.sin θ₂) (d := (ωHat + s * q₂ 1) ^ 2) hwsq1 hcs2
    have hcs_diff : |Real.cos θ₁ * Real.sin θ₁ - Real.cos θ₂ * Real.sin θ₂| ≤ 2 * ‖q₁ - q₂‖ :=
      (abs_cos_mul_sin_sub_le θ₁ θ₂).trans
        (by linarith [hθ_diff, mul_le_of_le_one_left hΔ hμ1])
    have hwsq_diff : |(ωHat + s * q₁ 1) ^ 2 - (ωHat + s * q₂ 1) ^ 2| ≤ 2 * W * s * ‖q₁ - q₂‖ := by
      rw [sq_sub_sq, abs_mul]
      have hadd : |(ωHat + s * q₁ 1) + (ωHat + s * q₂ 1)| ≤ 2 * W :=
        (abs_add_le _ _).trans (by linarith)
      have hsub : |(ωHat + s * q₁ 1) - (ωHat + s * q₂ 1)| ≤ s * ‖q₁ - q₂‖ := by
        rw [show (ωHat + s * q₁ 1) - (ωHat + s * q₂ 1) = s * (q₁ 1 - q₂ 1) by ring, abs_mul,
          abs_of_pos hs_pos]
        gcongr
      calc |(ωHat + s * q₁ 1) + (ωHat + s * q₂ 1)| * |(ωHat + s * q₁ 1) - (ωHat + s * q₂ 1)|
          ≤ (2 * W) * (s * ‖q₁ - q₂‖) := mul_le_mul hadd hsub (abs_nonneg _) (by positivity)
        _ = 2 * W * s * ‖q₁ - q₂‖ := by ring
    have heq : Real.cos θ₁ * Real.sin θ₁ * μ * (ωHat + s * q₁ 1) ^ 2 -
        Real.cos θ₂ * Real.sin θ₂ * μ * (ωHat + s * q₂ 1) ^ 2 =
        μ * (Real.cos θ₁ * Real.sin θ₁ * (ωHat + s * q₁ 1) ^ 2 -
          Real.cos θ₂ * Real.sin θ₂ * (ωHat + s * q₂ 1) ^ 2) := by ring
    rw [heq, abs_mul, abs_of_pos hμ]
    have h1 : |Real.cos θ₁ * Real.sin θ₁ - Real.cos θ₂ * Real.sin θ₂| * W ^ 2 ≤
        2 * ‖q₁ - q₂‖ * W ^ 2 := mul_le_mul_of_nonneg_right hcs_diff (sq_nonneg W)
    have hmul := mul_le_mul_of_nonneg_left
      (by linarith [hm, h1, hwsq_diff] :
        |Real.cos θ₁ * Real.sin θ₁ * (ωHat + s * q₁ 1) ^ 2 -
          Real.cos θ₂ * Real.sin θ₂ * (ωHat + s * q₂ 1) ^ 2| ≤
        2 * ‖q₁ - q₂‖ * W ^ 2 + 2 * W * s * ‖q₁ - q₂‖) hμ.le
    exact hmul.trans_eq (by ring)
  have ht2 : |(Real.sin θ₁ / Real.sin θBase - 1) * q₁ 1 -
      (Real.sin θ₂ / Real.sin θBase - 1) * q₂ 1| ≤ 2 * s * M * μ * ‖q₁ - q₂‖ := by
    have heq : (Real.sin θ₁ / Real.sin θBase - 1) * q₁ 1 -
        (Real.sin θ₂ / Real.sin θBase - 1) * q₂ 1 =
        s * (Real.sin θ₁ - Real.sin θ₂) * q₁ 1 +
        s * (Real.sin θ₂ - Real.sin θBase) * (q₁ 1 - q₂ 1) := by
      dsimp only [s]; field_simp [hs₀.ne']; ring
    rw [heq]
    have ha : |s * (Real.sin θ₁ - Real.sin θ₂) * q₁ 1| ≤ s * M * μ * ‖q₁ - q₂‖ := by
      rw [abs_mul, abs_mul, abs_of_pos hs_pos]
      calc s * |Real.sin θ₁ - Real.sin θ₂| * |q₁ 1|
          ≤ s * (μ * ‖q₁ - q₂‖) * M :=
            mul_le_mul (mul_le_mul_of_nonneg_left ((Real.abs_sin_sub_sin_le θ₁ θ₂).trans hθ_diff)
              hs_pos.le) hq1_1 (abs_nonneg _) (by positivity)
        _ = s * M * μ * ‖q₁ - q₂‖ := by ring
    have hb : |s * (Real.sin θ₂ - Real.sin θBase) * (q₁ 1 - q₂ 1)| ≤
        s * M * μ * ‖q₁ - q₂‖ := by
      rw [abs_mul, abs_mul, abs_of_pos hs_pos]
      have hsub : |Real.sin θ₂ - Real.sin θBase| ≤ μ * M :=
        (Real.abs_sin_sub_sin_le θ₂ θBase).trans (by
          rw [show θ₂ - θBase = μ * q₂ 2 by dsimp [θ₂]; ring, abs_mul, abs_of_pos hμ]
          exact mul_le_mul_of_nonneg_left hq2_2 hμ.le)
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hsub hs_pos.le) hd1 (abs_nonneg _)
        (by positivity)).trans_eq (by ring)
    exact (abs_add_le _ _).trans (by linarith)
  have ht3 : |μ * sphericalRHS₂ EHat φ₁ θ₁ θ₁' - μ * sphericalRHS₂ EHat φ₂ θ₂ θ₂'| ≤
      (20 * E * (s + 1) + 1) * μ * ‖q₁ - q₂‖ := by
    rw [← mul_sub, abs_mul, abs_of_pos hμ]
    have hrhs := abs_sphericalRHS₂_sub_le EHat φ₁ θ₁ θ₁' φ₂ θ₂ θ₂'
    have h1 : |φ₁ - φ₂| + |θ₁ - θ₂| ≤ (s + 1) * ‖q₁ - q₂‖ := by
      have hφ_diff : |φ₁ - φ₂| ≤ s * ‖q₁ - q₂‖ := by
        rw [show φ₁ - φ₂ = μ * s * (q₁ 0 - q₂ 0) by dsimp [φ₁, φ₂]; ring, abs_mul, abs_mul,
          abs_of_pos hμ, abs_of_pos hs_pos]
        calc μ * s * |q₁ 0 - q₂ 0| ≤ 1 * s * ‖q₁ - q₂‖ := by gcongr
          _ = s * ‖q₁ - q₂‖ := by ring
      have hθ1 : |θ₁ - θ₂| ≤ ‖q₁ - q₂‖ := hθ_diff.trans (mul_le_of_le_one_left hΔ hμ1)
      linarith
    have h2 : |θ₁' - θ₂'| ≤ ‖q₁ - q₂‖ := hθ'_diff.trans (mul_le_of_le_one_left hΔ hμ1)
    have h20E : 0 ≤ 20 * E := by dsimp [E]; linarith [eBound_nonneg EHat]
    have h3 : 20 * E * (|φ₁ - φ₂| + |θ₁ - θ₂|) ≤ 20 * E * ((s + 1) * ‖q₁ - q₂‖) :=
      mul_le_mul_of_nonneg_left h1 h20E
    have hmul := mul_le_mul_of_nonneg_left (by linarith :
      |sphericalRHS₂ EHat φ₁ θ₁ θ₁' - sphericalRHS₂ EHat φ₂ θ₂ θ₂'| ≤
      (20 * E * (s + 1) + 1) * ‖q₁ - q₂‖) hμ.le
    exact hmul.trans_eq (by ring)
  have heq : exactChiXiForcing₂ ωHat EHat θBase φBase μ τ q₁ -
      exactChiXiForcing₂ ωHat EHat θBase φBase μ τ q₂ =
      (Real.cos θ₁ * Real.sin θ₁ * μ * (ωHat + s * q₁ 1) ^ 2 -
        Real.cos θ₂ * Real.sin θ₂ * μ * (ωHat + s * q₂ 1) ^ 2) +
      ((Real.sin θ₁ / Real.sin θBase - 1) * q₁ 1 -
        (Real.sin θ₂ / Real.sin θBase - 1) * q₂ 1) +
      (μ * sphericalRHS₂ EHat φ₁ θ₁ θ₁' - μ * sphericalRHS₂ EHat φ₂ θ₂ θ₂') := by
    simp only [exactChiXiForcing₂_def, φ₁, φ₂, θ₁, θ₂, θ₁', θ₂', s]; ring
  rw [heq]
  have ha := abs_add_le ((Real.cos θ₁ * Real.sin θ₁ * μ * (ωHat + s * q₁ 1) ^ 2 -
    Real.cos θ₂ * Real.sin θ₂ * μ * (ωHat + s * q₂ 1) ^ 2) +
    ((Real.sin θ₁ / Real.sin θBase - 1) * q₁ 1 - (Real.sin θ₂ / Real.sin θBase - 1) * q₂ 1))
    (μ * sphericalRHS₂ EHat φ₁ θ₁ θ₁' - μ * sphericalRHS₂ EHat φ₂ θ₂ θ₂')
  have hb := abs_add_le (Real.cos θ₁ * Real.sin θ₁ * μ * (ωHat + s * q₁ 1) ^ 2 -
    Real.cos θ₂ * Real.sin θ₂ * μ * (ωHat + s * q₂ 1) ^ 2)
    ((Real.sin θ₁ / Real.sin θBase - 1) * q₁ 1 - (Real.sin θ₂ / Real.sin θBase - 1) * q₂ 1)
  linarith

/-- Uniform $O(\mu)$ Lipschitz estimate for `exactChiXiForcing₁` and `exactChiXiForcing₂` valid
around any `θBase` with `0 < sin θBase` on any region avoiding poles `mSin ≤ sin θ`. -/
theorem abs_exactChiXiForcing_sub_le {θBase φBase ωHat mSin μ M : ℝ}
    {EHat : Matrix (Fin 3) (Fin 3) ℝ} (hs₀ : 0 < Real.sin θBase) (hmSin : 0 < mSin)
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) (τ : ℝ) {q₁ q₂ : Fin 4 → ℝ}
    (hq₁ : ‖q₁‖ ≤ M) (hq₂ : ‖q₂‖ ≤ M)
    (hsin₁ : mSin ≤ Real.sin (θBase + μ * q₁ 2))
    (hsin₂ : mSin ≤ Real.sin (θBase + μ * q₂ 2)) :
    max |exactChiXiForcing₁ ωHat EHat θBase φBase μ τ q₁ -
          exactChiXiForcing₁ ωHat EHat θBase φBase μ τ q₂|
        |exactChiXiForcing₂ ωHat EHat θBase φBase μ τ q₁ -
          exactChiXiForcing₂ ωHat EHat θBase φBase μ τ q₂| ≤
      exactForcingLipCoef θBase mSin ωHat EHat M * μ * ‖q₁ - q₂‖ := by
  have hf1 := abs_exactChiXiForcing₁_sub_le (φBase := φBase) (ωHat := ωHat) (EHat := EHat)
    hs₀ hmSin hμ hμ1 τ hq₁ hq₂ hsin₁ hsin₂
  have hf2 := abs_exactChiXiForcing₂_sub_le (φBase := φBase) (ωHat := ωHat) (EHat := EHat)
    hs₀ hμ hμ1 τ hq₁ hq₂
  dsimp only at hf1 hf2
  rw [exactForcingLipCoef_def]
  exact max_le
    (hf1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hμ.le) (norm_nonneg _)))
    (hf2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hμ.le) (norm_nonneg _)))

end ForcingLipschitz

end Dynamics.InertialLLG
