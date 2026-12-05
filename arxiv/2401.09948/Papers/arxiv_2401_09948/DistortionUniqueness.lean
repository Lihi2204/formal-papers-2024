module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaogao Feng, Ruyue Tang, Ting Peng,
   "The extremal problem for weighted combined energy and the generalization of Nitsche inequality",
   arXiv:2401.09948 (staged source, 2024-01-18), https://arxiv.org/abs/2401.09948.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_09948.CriticalUniqueness

/-!
# Global Minimization and Rotational Uniqueness for Weighted Combined Distortion

This module formalizes Theorem 4.2 (`(I)` and `(II)`) of Xiaogao Feng, Ruyue Tang, and Ting Peng,
*The extremal problem for weighted combined energy and the generalization of Nitsche inequality*
(`arXiv:2401.09948`, staged source 2024-01-18), establishing global minimization and uniqueness
up to rotation of the weighted combined distortion functional `𝕂_λ[f]` over admissible annulus
diffeomorphisms `𝔇(𝔸₂, 𝔸₁)` for both `λ ≠ 1` (under the generalized `|w|^{-λ}`-Nitsche condition)
and the critical exponent `λ = 1`.

All declarations live in `namespace Papers.arxiv_2401_09948`.

## Main declarations

* `weightedCombinedDistortion_ge_invRadialExtremal`,
  `weightedCombinedDistortionENNReal_ge_invRadialExtremal`,
  `isLeast_weightedCombinedDistortion_invRadialExtremal`,
  `isLeast_weightedCombinedDistortionENNReal_invRadialExtremal`,
  `weightedCombinedDistortion_eq_invRadialExtremal_iff_exists_rotation`,
  `weightedCombinedDistortionENNReal_eq_invRadialExtremal_iff_exists_rotation`: global
  minimization and rotational uniqueness of `invRadialExtremal a b lam r R` for `𝕂_λ[f]`
  (`λ ≠ 1`, Theorem 4.2(I)).
* `weightedCombinedDistortion_one_ge_invLogPowerExtremal`,
  `weightedCombinedDistortionENNReal_one_ge_invLogPowerExtremal`,
  `isLeast_weightedCombinedDistortion_one_invLogPowerExtremal`,
  `isLeast_weightedCombinedDistortionENNReal_one_invLogPowerExtremal`,
  `weightedCombinedDistortion_one_eq_invLogPowerExtremal_iff_exists_rotation`,
  `weightedCombinedDistortionENNReal_one_eq_invLogPowerExtremal_iff_exists_rotation`: global
  minimization and rotational uniqueness of `invLogPowerExtremal r R` for `𝕂_1[f]`
  (`λ = 1`, Theorem 4.2(II)).

## Source correspondence

* Theorem 4.2(I) (`main.tex`, Section 4): `weightedCombinedDistortion_ge_invRadialExtremal`,
  `weightedCombinedDistortionENNReal_ge_invRadialExtremal`,
  `isLeast_weightedCombinedDistortion_invRadialExtremal`,
  `isLeast_weightedCombinedDistortionENNReal_invRadialExtremal`,
  `weightedCombinedDistortion_eq_invRadialExtremal_iff_exists_rotation`,
  `weightedCombinedDistortionENNReal_eq_invRadialExtremal_iff_exists_rotation`.
* Theorem 4.2(II) (`main.tex`, Section 4): `weightedCombinedDistortion_one_ge_invLogPowerExtremal`,
  `weightedCombinedDistortionENNReal_one_ge_invLogPowerExtremal`,
  `isLeast_weightedCombinedDistortion_one_invLogPowerExtremal`,
  `isLeast_weightedCombinedDistortionENNReal_one_invLogPowerExtremal`,
  `weightedCombinedDistortion_one_eq_invLogPowerExtremal_iff_exists_rotation`,
  `weightedCombinedDistortionENNReal_one_eq_invLogPowerExtremal_iff_exists_rotation`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal Real Topology

namespace Papers.arxiv_2401_09948

open Complex PaperLib.Complex

/-! ### 1. Theorem 4.2(I): Weighted combined distortion minimization and uniqueness (`λ ≠ 1`) -/

section NonCriticalDistortion

/-- Global minimization of the real Bochner weighted combined distortion `𝕂_λ[f]` over
admissible annulus diffeomorphisms `IsAnnulusDiffeo R r f` when `λ ≠ 1` and
`SatisfiesNitsche a b lam r R` holds (`Theorem 4.2(I)`). -/
theorem weightedCombinedDistortion_ge_invRadialExtremal {a b lam r R : ℝ} {f : ℂ → ℂ}
    (ha : 0 < a) (hb : 0 < b) (hlam : lam ≠ 1) (hr : 1 < r) (hR : 1 < R)
    (hN : SatisfiesNitsche a b lam r R) (hd : IsAnnulusDiffeo R r f)
    (hint : IntegrableOn (weightedCombinedDistortionDensity a b lam f)
      (openAnnulusZero 1 R) volume) :
    weightedCombinedDistortion a b lam R (invRadialExtremal a b lam r R) ≤
      weightedCombinedDistortion a b lam R f := by
  rw [weightedCombinedDistortion_invRadialExtremal_le_iff ha hb hlam hr hR hN hd]
  exact weightedCombinedEnergy_ge_radialExtremal ha hb hlam hN hd.invFunOn.isAnnulusHomeo
    ((integrableOn_weightedCombinedDistortionDensity_iff_invFunOn a b lam hd).mp hint)

/-- Unconditional `ℝ≥0∞` global minimization of `weightedCombinedDistortionENNReal` (`λ ≠ 1`) over
all admissible annulus diffeomorphisms `IsAnnulusDiffeo R r f` (`Theorem 4.2(I)`). -/
theorem weightedCombinedDistortionENNReal_ge_invRadialExtremal {a b lam r R : ℝ} {f : ℂ → ℂ}
    (ha : 0 < a) (hb : 0 < b) (hlam : lam ≠ 1) (hr : 1 < r) (hR : 1 < R)
    (hN : SatisfiesNitsche a b lam r R) (hd : IsAnnulusDiffeo R r f) :
    weightedCombinedDistortionENNReal a b lam R (invRadialExtremal a b lam r R) ≤
      weightedCombinedDistortionENNReal a b lam R f := by
  rw [weightedCombinedDistortionENNReal_invRadialExtremal_le_iff ha hb hlam hr hR hN hd]
  exact weightedCombinedEnergyENNReal_ge_radialExtremal ha hb hlam hN hd.invFunOn.isAnnulusHomeo

/-- Attainment of the minimum of `weightedCombinedDistortion a b lam R` (`λ ≠ 1`) at
`invRadialExtremal a b lam r R` across all finite-distortion diffeomorphisms in
`IsAnnulusDiffeo R r`. -/
theorem isLeast_weightedCombinedDistortion_invRadialExtremal {a b lam r R : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hlam : lam ≠ 1) (hr : 1 < r) (hR : 1 < R)
    (hN : SatisfiesNitsche a b lam r R) :
    IsLeast
      (weightedCombinedDistortion a b lam R ''
        {f : ℂ → ℂ | IsAnnulusDiffeo R r f ∧
          IntegrableOn (weightedCombinedDistortionDensity a b lam f)
            (openAnnulusZero 1 R) volume})
      (weightedCombinedDistortion a b lam R (invRadialExtremal a b lam r R)) :=
  ⟨⟨invRadialExtremal a b lam r R,
      ⟨isAnnulusDiffeo_invRadialExtremal ha hb hlam hr hR hN,
        integrableOn_weightedCombinedDistortionDensity_invRadialExtremal ha hb hlam hr hR hN⟩,
      rfl⟩,
    fun _ ⟨_, ⟨hd, hint⟩, heq⟩ ↦
      heq ▸ weightedCombinedDistortion_ge_invRadialExtremal ha hb hlam hr hR hN hd hint⟩

/-- Attainment of the unconditional `ℝ≥0∞` minimum of `weightedCombinedDistortionENNReal a b lam R`
(`λ ≠ 1`) at `invRadialExtremal a b lam r R` across all maps in `IsAnnulusDiffeo R r`. -/
theorem isLeast_weightedCombinedDistortionENNReal_invRadialExtremal {a b lam r R : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hlam : lam ≠ 1) (hr : 1 < r) (hR : 1 < R)
    (hN : SatisfiesNitsche a b lam r R) :
    IsLeast
      (weightedCombinedDistortionENNReal a b lam R '' {f : ℂ → ℂ | IsAnnulusDiffeo R r f})
      (weightedCombinedDistortionENNReal a b lam R (invRadialExtremal a b lam r R)) :=
  ⟨⟨invRadialExtremal a b lam r R, isAnnulusDiffeo_invRadialExtremal ha hb hlam hr hR hN, rfl⟩,
    fun _ ⟨_, hd, heq⟩ ↦
      heq ▸ weightedCombinedDistortionENNReal_ge_invRadialExtremal ha hb hlam hr hR hN hd⟩

/-- Equality and uniqueness up to rotation for Theorem 4.2(I) (`λ ≠ 1`) in `ℝ`. -/
theorem weightedCombinedDistortion_eq_invRadialExtremal_iff_exists_rotation {a b lam r R : ℝ}
    {f : ℂ → ℂ} (ha : 0 < a) (hb : 0 < b) (hlam : lam ≠ 1) (hr : 1 < r) (hR : 1 < R)
    (hN : SatisfiesNitsche a b lam r R) (hd : IsAnnulusDiffeo R r f)
    (hint : IntegrableOn (weightedCombinedDistortionDensity a b lam f)
      (openAnnulusZero 1 R) volume) :
    weightedCombinedDistortion a b lam R f =
        weightedCombinedDistortion a b lam R (invRadialExtremal a b lam r R) ↔
      ∃ γ : ℝ, EqOn f (fun w ↦ exp ((γ : ℂ) * I) * invRadialExtremal a b lam r R w)
        (closedAnnulusZero 1 R) := by
  rw [weightedCombinedDistortion_eq_invRadialExtremal_iff ha hb hlam hr hR hN hd,
    weightedCombinedEnergy_eq_radialExtremal_iff_exists_rotation ha hb hlam hN
      hd.invFunOn.isAnnulusHomeo
      ((integrableOn_weightedCombinedDistortionDensity_iff_invFunOn a b lam hd).mp hint),
    invFunOn_eq_rotate_radialExtremal_iff ha hb hlam hr hR hN
      hd.isAnnulusHomeo.bijOn_closedAnnulusZero]

/-- Unconditional `ℝ≥0∞` equality and uniqueness up to rotation for Theorem 4.2(I) (`λ ≠ 1`). -/
theorem weightedCombinedDistortionENNReal_eq_invRadialExtremal_iff_exists_rotation {a b lam r R : ℝ}
    {f : ℂ → ℂ} (ha : 0 < a) (hb : 0 < b) (hlam : lam ≠ 1) (hr : 1 < r) (hR : 1 < R)
    (hN : SatisfiesNitsche a b lam r R) (hd : IsAnnulusDiffeo R r f) :
    weightedCombinedDistortionENNReal a b lam R f =
        weightedCombinedDistortionENNReal a b lam R (invRadialExtremal a b lam r R) ↔
      ∃ γ : ℝ, EqOn f (fun w ↦ exp ((γ : ℂ) * I) * invRadialExtremal a b lam r R w)
        (closedAnnulusZero 1 R) := by
  rw [weightedCombinedDistortionENNReal_eq_invRadialExtremal_iff ha hb hlam hr hR hN hd,
    weightedCombinedEnergyENNReal_eq_radialExtremal_iff_exists_rotation ha hb hlam hN
      hd.invFunOn.isAnnulusHomeo,
    invFunOn_eq_rotate_radialExtremal_iff ha hb hlam hr hR hN
      hd.isAnnulusHomeo.bijOn_closedAnnulusZero]

end NonCriticalDistortion

/-! ### 2. Theorem 4.2(II): Weighted combined distortion minimization and uniqueness (`λ = 1`) -/

section CriticalDistortion

/-- Global minimization of the real Bochner weighted combined distortion `𝕂_1[f]` at the critical
exponent `λ = 1` over admissible annulus diffeomorphisms `IsAnnulusDiffeo R r f`
(`Theorem 4.2(II)`). -/
theorem weightedCombinedDistortion_one_ge_invLogPowerExtremal {a b r R : ℝ} {f : ℂ → ℂ}
    (ha : 0 < a) (hb : 0 < b) (hr : 1 < r) (hR : 1 < R) (hd : IsAnnulusDiffeo R r f)
    (hint : IntegrableOn (weightedCombinedDistortionDensity a b 1 f) (openAnnulusZero 1 R) volume) :
    weightedCombinedDistortion a b 1 R (invLogPowerExtremal r R) ≤
      weightedCombinedDistortion a b 1 R f := by
  rw [weightedCombinedDistortion_invLogPowerExtremal_le_iff a b hr hR hd]
  exact weightedCombinedEnergy_one_ge_logPowerExtremal ha hb hd.invFunOn.isAnnulusHomeo
    ((integrableOn_weightedCombinedDistortionDensity_iff_invFunOn a b 1 hd).mp hint)

/-- Unconditional `ℝ≥0∞` global minimization of `weightedCombinedDistortionENNReal` at the critical
exponent `λ = 1` over all admissible annulus diffeomorphisms `IsAnnulusDiffeo R r f`
(`Theorem 4.2(II)`). -/
theorem weightedCombinedDistortionENNReal_one_ge_invLogPowerExtremal {a b r R : ℝ} {f : ℂ → ℂ}
    (ha : 0 < a) (hb : 0 < b) (hr : 1 < r) (hR : 1 < R) (hd : IsAnnulusDiffeo R r f) :
    weightedCombinedDistortionENNReal a b 1 R (invLogPowerExtremal r R) ≤
      weightedCombinedDistortionENNReal a b 1 R f := by
  rw [weightedCombinedDistortionENNReal_invLogPowerExtremal_le_iff a b hr hR hd]
  exact weightedCombinedEnergyENNReal_one_ge_logPowerExtremal ha hb hd.invFunOn.isAnnulusHomeo

/-- Attainment of the minimum of `weightedCombinedDistortion a b 1 R` at `invLogPowerExtremal r R`
across all finite-distortion diffeomorphisms in `IsAnnulusDiffeo R r`. -/
theorem isLeast_weightedCombinedDistortion_one_invLogPowerExtremal {a b r R : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hr : 1 < r) (hR : 1 < R) :
    IsLeast
      (weightedCombinedDistortion a b 1 R ''
        {f : ℂ → ℂ | IsAnnulusDiffeo R r f ∧
          IntegrableOn (weightedCombinedDistortionDensity a b 1 f)
            (openAnnulusZero 1 R) volume})
      (weightedCombinedDistortion a b 1 R (invLogPowerExtremal r R)) :=
  ⟨⟨invLogPowerExtremal r R,
      ⟨isAnnulusDiffeo_invLogPowerExtremal hr hR,
        integrableOn_weightedCombinedDistortionDensity_invLogPowerExtremal a b 1 hr hR⟩,
      rfl⟩,
    fun _ ⟨_, ⟨hd, hint⟩, heq⟩ ↦
      heq ▸ weightedCombinedDistortion_one_ge_invLogPowerExtremal ha hb hr hR hd hint⟩

/-- Attainment of the unconditional `ℝ≥0∞` minimum of `weightedCombinedDistortionENNReal a b 1 R`
at `invLogPowerExtremal r R` across all maps in `IsAnnulusDiffeo R r`. -/
theorem isLeast_weightedCombinedDistortionENNReal_one_invLogPowerExtremal {a b r R : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hr : 1 < r) (hR : 1 < R) :
    IsLeast
      (weightedCombinedDistortionENNReal a b 1 R '' {f : ℂ → ℂ | IsAnnulusDiffeo R r f})
      (weightedCombinedDistortionENNReal a b 1 R (invLogPowerExtremal r R)) :=
  ⟨⟨invLogPowerExtremal r R, isAnnulusDiffeo_invLogPowerExtremal hr hR, rfl⟩,
    fun _ ⟨_, hd, heq⟩ ↦
      heq ▸ weightedCombinedDistortionENNReal_one_ge_invLogPowerExtremal ha hb hr hR hd⟩

/-- Equality and uniqueness up to rotation for Theorem 4.2(II) (`λ = 1`) in `ℝ`. -/
theorem weightedCombinedDistortion_one_eq_invLogPowerExtremal_iff_exists_rotation {a b r R : ℝ}
    {f : ℂ → ℂ} (ha : 0 < a) (hb : 0 < b) (hr : 1 < r) (hR : 1 < R) (hd : IsAnnulusDiffeo R r f)
    (hint : IntegrableOn (weightedCombinedDistortionDensity a b 1 f) (openAnnulusZero 1 R) volume) :
    weightedCombinedDistortion a b 1 R f =
        weightedCombinedDistortion a b 1 R (invLogPowerExtremal r R) ↔
      ∃ γ : ℝ, EqOn f (fun w ↦ exp ((γ : ℂ) * I) * invLogPowerExtremal r R w)
        (closedAnnulusZero 1 R) := by
  rw [weightedCombinedDistortion_eq_invLogPowerExtremal_iff a b hr hR hd,
    weightedCombinedEnergy_one_eq_logPowerExtremal_iff_exists_rotation ha hb
      hd.invFunOn.isAnnulusHomeo
      ((integrableOn_weightedCombinedDistortionDensity_iff_invFunOn a b 1 hd).mp hint),
    invFunOn_eq_rotate_logPowerExtremal_iff hr hR hd.isAnnulusHomeo.bijOn_closedAnnulusZero]

/-- Unconditional `ℝ≥0∞` equality and uniqueness up to rotation for Theorem 4.2(II) (`λ = 1`). -/
theorem weightedCombinedDistortionENNReal_one_eq_invLogPowerExtremal_iff_exists_rotation
    {a b r R : ℝ} {f : ℂ → ℂ} (ha : 0 < a) (hb : 0 < b) (hr : 1 < r) (hR : 1 < R)
    (hd : IsAnnulusDiffeo R r f) :
    weightedCombinedDistortionENNReal a b 1 R f =
        weightedCombinedDistortionENNReal a b 1 R (invLogPowerExtremal r R) ↔
      ∃ γ : ℝ, EqOn f (fun w ↦ exp ((γ : ℂ) * I) * invLogPowerExtremal r R w)
        (closedAnnulusZero 1 R) := by
  rw [weightedCombinedDistortionENNReal_eq_invLogPowerExtremal_iff a b hr hR hd,
    weightedCombinedEnergyENNReal_one_eq_logPowerExtremal_iff_exists_rotation ha hb
      hd.invFunOn.isAnnulusHomeo,
    invFunOn_eq_rotate_logPowerExtremal_iff hr hR hd.isAnnulusHomeo.bijOn_closedAnnulusZero]

end CriticalDistortion

end Papers.arxiv_2401_09948
