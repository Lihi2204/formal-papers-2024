/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hoon Hong and Ezra Nance, "Almost Bijective Parametrization of 3 x 3 Copositive Matrices",
arXiv:2401.06023v2 (2024-01-11), https://arxiv.org/abs/2401.06023. Original paper copyright (c)
2024 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2401_06023.BoundaryExtension

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ray Projection onto the Unit-Diagonal Copositive Slice (Section 5, Lemma 7)

Formalization of Section 5 of Hoon Hong and Ezra Nance,
*Almost Bijective Parametrization of $3 \times 3$ Copositive Matrices* (`arXiv:2401.06023v2`,
2024-01-11):

* Monotone rational ray curve `rayCurve3` with uniqueness
  (`rayCurve3_not_lt_mem_curvedBoundary3`, `rayCurve3_injOn_curvedBoundary3`) and boundary-hitting
  (`rayCurve3_exists_mem_curvedBoundary3`) theorems.
* Mapping, injectivity, surjectivity, and bijectivity of `projectOut3` from
  $\mathbb{R}_{\ge 0} \times \{A \in \partial\widehat{\mathcal{CF}}_3 :
  a_{12}+a_{13}+a_{23} \le -1\}$ onto $\widehat{\mathcal{CF}}_3$ (Lemma 7).

## Main declarations

* `Papers.arxiv_2401_06023.rayCurve3`, `Papers.arxiv_2401_06023.rayCurve3_def`.
* `Papers.arxiv_2401_06023.rayCurve3_not_lt_mem_curvedBoundary3`,
  `Papers.arxiv_2401_06023.rayCurve3_injOn_curvedBoundary3`,
  `Papers.arxiv_2401_06023.rayCurve3_exists_mem_curvedBoundary3`.
* `Papers.arxiv_2401_06023.projectOut3_mapsTo`, `Papers.arxiv_2401_06023.projectOut3_injOn`,
  `Papers.arxiv_2401_06023.projectOut3_surjOn`,
  `Papers.arxiv_2401_06023.projectOut3_bijective`.

## Source correspondence

Read against `paper.tex` (`arXiv:2401.06023v2`, 2024-01-11):

* Section 5, Lemma 7 (`paper.tex:691-711`): `projectOut3_mapsTo`, `projectOut3_injOn`,
  `projectOut3_surjOn`, `projectOut3_bijective`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_06023

open scoped Matrix

/-! ### Monotone rational ray curves in the unit-diagonal slice -/

/-- Rational curve `t ↦ unitDiagSymm3 (2 * r₀₁ / (d₀₁ + e₀₁ * t) - 1) ...` used to pull back
matrices in $\widehat{\mathcal{CF}}_3$ and $\mathcal{CF}_3$ along rays toward $(-1, -1, -1)$
to `curvedBoundary3`. -/
noncomputable def rayCurve3 (r₀₁ r₀₂ r₁₂ d₀₁ d₀₂ d₁₂ e₀₁ e₀₂ e₁₂ t : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  unitDiagSymm3
    (2 * r₀₁ / (d₀₁ + e₀₁ * t) - 1)
    (2 * r₀₂ / (d₀₂ + e₀₂ * t) - 1)
    (2 * r₁₂ / (d₁₂ + e₁₂ * t) - 1)

/-- Definitional formula for `rayCurve3`. -/
theorem rayCurve3_def (r₀₁ r₀₂ r₁₂ d₀₁ d₀₂ d₁₂ e₀₁ e₀₂ e₁₂ t : ℝ) :
    rayCurve3 r₀₁ r₀₂ r₁₂ d₀₁ d₀₂ d₁₂ e₀₁ e₀₂ e₁₂ t =
      unitDiagSymm3
        (2 * r₀₁ / (d₀₁ + e₀₁ * t) - 1)
        (2 * r₀₂ / (d₀₂ + e₀₂ * t) - 1)
        (2 * r₁₂ / (d₁₂ + e₁₂ * t) - 1) := by rfl

/-- Symmetry of `rayCurve3`. -/
@[simp] theorem isSymm_rayCurve3 (r₀₁ r₀₂ r₁₂ d₀₁ d₀₂ d₁₂ e₀₁ e₀₂ e₁₂ t : ℝ) :
    (rayCurve3 r₀₁ r₀₂ r₁₂ d₀₁ d₀₂ d₁₂ e₀₁ e₀₂ e₁₂ t).IsSymm :=
  isSymm_unitDiagSymm3 _ _ _

/-- Diagonal entries of `rayCurve3` equal `1`. -/
@[simp] theorem rayCurve3_diag (r₀₁ r₀₂ r₁₂ d₀₁ d₀₂ d₁₂ e₀₁ e₀₂ e₁₂ t : ℝ) (i : Fin 3) :
    rayCurve3 r₀₁ r₀₂ r₁₂ d₀₁ d₀₂ d₁₂ e₀₁ e₀₂ e₁₂ t i i = 1 :=
  unitDiagSymm3_diag _ _ _ i

/-- Entry `(0, 1)` of `rayCurve3`. -/
@[simp, grind =] theorem rayCurve3_apply_zero_one
    (r₀₁ r₀₂ r₁₂ d₀₁ d₀₂ d₁₂ e₀₁ e₀₂ e₁₂ t : ℝ) :
    rayCurve3 r₀₁ r₀₂ r₁₂ d₀₁ d₀₂ d₁₂ e₀₁ e₀₂ e₁₂ t 0 1 =
      2 * r₀₁ / (d₀₁ + e₀₁ * t) - 1 := by simp [rayCurve3_def]

/-- Entry `(0, 2)` of `rayCurve3`. -/
@[simp, grind =] theorem rayCurve3_apply_zero_two
    (r₀₁ r₀₂ r₁₂ d₀₁ d₀₂ d₁₂ e₀₁ e₀₂ e₁₂ t : ℝ) :
    rayCurve3 r₀₁ r₀₂ r₁₂ d₀₁ d₀₂ d₁₂ e₀₁ e₀₂ e₁₂ t 0 2 =
      2 * r₀₂ / (d₀₂ + e₀₂ * t) - 1 := by simp [rayCurve3_def]

/-- Entry `(1, 2)` of `rayCurve3`. -/
@[simp, grind =] theorem rayCurve3_apply_one_two
    (r₀₁ r₀₂ r₁₂ d₀₁ d₀₂ d₁₂ e₀₁ e₀₂ e₁₂ t : ℝ) :
    rayCurve3 r₀₁ r₀₂ r₁₂ d₀₁ d₀₂ d₁₂ e₀₁ e₀₂ e₁₂ t 1 2 =
      2 * r₁₂ / (d₁₂ + e₁₂ * t) - 1 := by simp [rayCurve3_def]

private lemma rayEntry_anti {r d e t₁ t₂ : ℝ} (hr : 0 ≤ r) (he : 0 < e)
    (hd₁ : 0 < d + e * t₁) (hlt : t₁ < t₂) :
    2 * r / (d + e * t₂) - 1 ≤ 2 * r / (d + e * t₁) - 1 ∧
      (2 * r / (d + e * t₂) - 1 = 2 * r / (d + e * t₁) - 1 → r = 0) := by
  have hd₂ : d + e * t₁ < d + e * t₂ := by nlinarith
  have hd₂_pos : 0 < d + e * t₂ := lt_trans hd₁ hd₂
  refine ⟨sub_le_sub_right (div_le_div_of_nonneg_left (by linarith) hd₁ hd₂.le) 1, fun hEq ↦ ?_⟩
  have hdiv : 2 * r / (d + e * t₂) = 2 * r / (d + e * t₁) := by linarith
  have hcross : 2 * r * (d + e * t₁) = 2 * r * (d + e * t₂) :=
    (div_eq_div_iff hd₂_pos.ne' hd₁.ne').1 hdiv
  have hprod : 2 * r * e * (t₂ - t₁) = 0 := by linarith
  have hre : 2 * r * e = 0 := (mul_eq_zero.1 hprod).resolve_right (sub_pos.2 hlt).ne'
  have hr2 : 2 * r = 0 := (mul_eq_zero.1 hre).resolve_right he.ne'
  linarith

private lemma rayCurve3_sum_neg_two_absurd {B₁ B₂ : Matrix (Fin 3) (Fin 3) ℝ}
    (hB₁ : B₁ ∈ curvedBoundary3) (hB₂ : B₂ ∈ curvedBoundary3)
    (h12_eq : B₁ 1 2 = B₂ 1 2) (h12_neg : B₁ 1 2 = -1)
    (h01_le : B₂ 0 1 ≤ B₁ 0 1) (h02_le : B₂ 0 2 ≤ B₁ 0 2)
    (hr01 : B₁ 0 1 = B₂ 0 1 → B₁ 0 1 = -1)
    (hr02 : B₁ 0 2 = B₂ 0 2 → B₁ 0 2 = -1) : False := by
  obtain ⟨hfront₁, hsum₁⟩ := mem_curvedBoundary3_iff.1 hB₁
  obtain ⟨hfront₂, hsum₂⟩ := mem_curvedBoundary3_iff.1 hB₂
  have hmem₁ := intrinsicFrontier_subset isClosed_unitDiagCopositiveMatrices3 hfront₁
  have hmem₂ := intrinsicFrontier_subset isClosed_unitDiagCopositiveMatrices3 hfront₂
  obtain ⟨hcop₁, hdiag₁⟩ := mem_unitDiagCopositiveMatrices3_iff.1 hmem₁
  obtain ⟨hcop₂, hdiag₂⟩ := mem_unitDiagCopositiveMatrices3_iff.1 hmem₂
  have hq₁ : B₁ = unitDiagSymm3 (B₁ 0 1) (B₁ 0 2) (-1) := by
    rw [← h12_neg]; exact eq_unitDiagSymm3 hcop₁.isSymm hdiag₁
  have hq₂ : B₂ = unitDiagSymm3 (B₂ 0 1) (B₂ 0 2) (-1) := by
    rw [h12_neg] at h12_eq; rw [h12_eq]; exact eq_unitDiagSymm3 hcop₂.isSymm hdiag₂
  have hcop₁' : IsCopositive (unitDiagSymm3 (B₁ 0 1) (B₁ 0 2) (-1)) := hq₁ ▸ hcop₁
  have hcop₂' : IsCopositive (unitDiagSymm3 (B₂ 0 1) (B₂ 0 2) (-1)) := hq₂ ▸ hcop₂
  have h012_nn₁ := (isCopositive_unitDiagSymm3_neg_one_last_iff _ _).1 hcop₁' |>.2.2
  have h012_nn₂ := (isCopositive_unitDiagSymm3_neg_one_last_iff _ _).1 hcop₂' |>.2.2
  have h012_le₁ : B₁ 0 1 + B₁ 0 2 ≤ 0 := by linarith
  have h012_le₂ : B₂ 0 1 + B₂ 0 2 ≤ 0 := by linarith
  have h012_eq₁ : B₁ 0 1 + B₁ 0 2 = 0 := le_antisymm h012_le₁ h012_nn₁
  have h012_eq₂ : B₂ 0 1 + B₂ 0 2 = 0 := le_antisymm h012_le₂ h012_nn₂
  have h01_eq : B₁ 0 1 = B₂ 0 1 := by linarith
  have h02_eq : B₁ 0 2 = B₂ 0 2 := by linarith
  have h01_neg := hr01 h01_eq
  have h02_neg := hr02 h02_eq
  linarith

/-- Two distinct parameters `t₁ < t₂` on a valid ray interval cannot both lie in
`curvedBoundary3`. -/
theorem rayCurve3_not_lt_mem_curvedBoundary3
    {r₀₁ r₀₂ r₁₂ d₀₁ d₀₂ d₁₂ e₀₁ e₀₂ e₁₂ : ℝ}
    (hr₀₁ : 0 ≤ r₀₁) (hr₀₂ : 0 ≤ r₀₂) (hr₁₂ : 0 ≤ r₁₂)
    (he₀₁ : 0 < e₀₁) (he₀₂ : 0 < e₀₂) (he₁₂ : 0 < e₁₂)
    {t₁ t₂ : ℝ}
    (hd₀₁ : 0 < d₀₁ + e₀₁ * t₁) (hd₀₂ : 0 < d₀₂ + e₀₂ * t₁) (hd₁₂ : 0 < d₁₂ + e₁₂ * t₁)
    (hlt : t₁ < t₂)
    (hB₁ : rayCurve3 r₀₁ r₀₂ r₁₂ d₀₁ d₀₂ d₁₂ e₀₁ e₀₂ e₁₂ t₁ ∈ curvedBoundary3)
    (hB₂ : rayCurve3 r₀₁ r₀₂ r₁₂ d₀₁ d₀₂ d₁₂ e₀₁ e₀₂ e₁₂ t₂ ∈ curvedBoundary3) :
    False := by
  set B₁ := rayCurve3 r₀₁ r₀₂ r₁₂ d₀₁ d₀₂ d₁₂ e₀₁ e₀₂ e₁₂ t₁
  set B₂ := rayCurve3 r₀₁ r₀₂ r₁₂ d₀₁ d₀₂ d₁₂ e₀₁ e₀₂ e₁₂ t₂
  obtain ⟨h01_le, h01_r⟩ := rayEntry_anti hr₀₁ he₀₁ hd₀₁ hlt
  obtain ⟨h02_le, h02_r⟩ := rayEntry_anti hr₀₂ he₀₂ hd₀₂ hlt
  obtain ⟨h12_le, h12_r⟩ := rayEntry_anti hr₁₂ he₁₂ hd₁₂ hlt
  have h01_le' : B₂ 0 1 ≤ B₁ 0 1 := by simpa [B₁, B₂] using h01_le
  have h02_le' : B₂ 0 2 ≤ B₁ 0 2 := by simpa [B₁, B₂] using h02_le
  have h12_le' : B₂ 1 2 ≤ B₁ 1 2 := by simpa [B₁, B₂] using h12_le
  have hr01_eq : B₁ 0 1 = B₂ 0 1 → B₁ 0 1 = -1 := fun hEq ↦ by
    have h := h01_r (by simpa [B₁, B₂] using hEq.symm)
    simp [B₁, h]
  have hr02_eq : B₁ 0 2 = B₂ 0 2 → B₁ 0 2 = -1 := fun hEq ↦ by
    have h := h02_r (by simpa [B₁, B₂] using hEq.symm)
    simp [B₁, h]
  have hr12_eq : B₁ 1 2 = B₂ 1 2 → B₁ 1 2 = -1 := fun hEq ↦ by
    have h := h12_r (by simpa [B₁, B₂] using hEq.symm)
    simp [B₁, h]
  obtain ⟨_, y, hy_ne, hy_nn, hy_mul⟩ :=
    det_eq_zero_and_exists_nonneg_mulVec_zero_of_mem_curvedBoundary3 hB₁
  have hy_zero : dotProduct y (B₁ *ᵥ y) = 0 := by rw [hy_mul, dotProduct_zero]
  have hmem₁ := intrinsicFrontier_subset isClosed_unitDiagCopositiveMatrices3
    (mem_curvedBoundary3_iff.1 hB₁).1
  have hmem₂ := intrinsicFrontier_subset isClosed_unitDiagCopositiveMatrices3
    (mem_curvedBoundary3_iff.1 hB₂).1
  obtain ⟨hcop₁, hdiag₁⟩ := mem_unitDiagCopositiveMatrices3_iff.1 hmem₁
  obtain ⟨hcop₂, hdiag₂⟩ := mem_unitDiagCopositiveMatrices3_iff.1 hmem₂
  let D : Matrix (Fin 3) (Fin 3) ℝ :=
    symmMatrix3 0 0 0 (B₁ 0 1 - B₂ 0 1) (B₁ 0 2 - B₂ 0 2) (B₁ 1 2 - B₂ 1 2)
  have hB_eq : B₁ = B₂ + D := by
    rw [eq_unitDiagSymm3 hcop₁.isSymm hdiag₁, eq_unitDiagSymm3 hcop₂.isSymm hdiag₂]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [unitDiagSymm3_def, D]
  have hy₂_nn : 0 ≤ dotProduct y (B₂ *ᵥ y) := hcop₂.dotProduct_mulVec_nonneg hy_nn
  have hD_quad : dotProduct y (D *ᵥ y) =
      2 * (B₁ 0 1 - B₂ 0 1) * y 0 * y 1 + 2 * (B₁ 0 2 - B₂ 0 2) * y 0 * y 2 +
        2 * (B₁ 1 2 - B₂ 1 2) * y 1 * y 2 := by
    simp only [D, dotProduct_symmMatrix3_mulVec]
    ring
  have ht01 : 0 ≤ 2 * (B₁ 0 1 - B₂ 0 1) * y 0 * y 1 := by
    nlinarith [mul_nonneg (hy_nn 0) (hy_nn 1)]
  have ht02 : 0 ≤ 2 * (B₁ 0 2 - B₂ 0 2) * y 0 * y 2 := by
    nlinarith [mul_nonneg (hy_nn 0) (hy_nn 2)]
  have ht12 : 0 ≤ 2 * (B₁ 1 2 - B₂ 1 2) * y 1 * y 2 := by
    nlinarith [mul_nonneg (hy_nn 1) (hy_nn 2)]
  have hy_split : dotProduct y (B₁ *ᵥ y) = dotProduct y (B₂ *ᵥ y) + dotProduct y (D *ᵥ y) := by
    rw [hB_eq, Matrix.add_mulVec, dotProduct_add]
  have ht01_z : 2 * (B₁ 0 1 - B₂ 0 1) * y 0 * y 1 = 0 := by linarith
  have ht02_z : 2 * (B₁ 0 2 - B₂ 0 2) * y 0 * y 2 = 0 := by linarith
  have ht12_z : 2 * (B₁ 1 2 - B₂ 1 2) * y 1 * y 2 = 0 := by linarith
  by_cases hy0 : y 0 = 0
  · have hy1_ne : y 1 ≠ 0 := fun h1 ↦
      not_two_zero_coords_of_mulVec_zero hdiag₁ hy_ne hy_mul (by decide) ⟨hy0, h1⟩
    have hy2_ne : y 2 ≠ 0 := fun h2 ↦
      not_two_zero_coords_of_mulVec_zero hdiag₁ hy_ne hy_mul (by decide) ⟨hy0, h2⟩
    have h12_eq : B₁ 1 2 = B₂ 1 2 := by
      have hfac : 2 * (B₁ 1 2 - B₂ 1 2) = 0 := by
        have h1 : 2 * (B₁ 1 2 - B₂ 1 2) * y 1 = 0 := (mul_eq_zero.1 ht12_z).resolve_right hy2_ne
        exact (mul_eq_zero.1 h1).resolve_right hy1_ne
      linarith
    exact rayCurve3_sum_neg_two_absurd hB₁ hB₂ h12_eq (hr12_eq h12_eq) h01_le' h02_le'
      hr01_eq hr02_eq
  · by_cases hy1 : y 1 = 0
    · have hy2_ne : y 2 ≠ 0 := fun h2 ↦
        not_two_zero_coords_of_mulVec_zero hdiag₁ hy_ne hy_mul (by decide) ⟨hy1, h2⟩
      have h02_eq : B₁ 0 2 = B₂ 0 2 := by
        have hfac : 2 * (B₁ 0 2 - B₂ 0 2) = 0 := by
          have h1 : 2 * (B₁ 0 2 - B₂ 0 2) * y 0 = 0 := (mul_eq_zero.1 ht02_z).resolve_right hy2_ne
          exact (mul_eq_zero.1 h1).resolve_right hy0
        linarith
      have h02_neg : B₁ 0 2 = -1 := hr02_eq h02_eq
      have h02_neg₂ : B₂ 0 2 = -1 := by rw [← h02_eq, h02_neg]
      have hcop₁' : IsCopositive (unitDiagSymm3 (B₁ 0 1) (-1) (B₁ 1 2)) := by
        rw [← h02_neg, ← eq_unitDiagSymm3 hcop₁.isSymm hdiag₁]; exact hcop₁
      have hcop₂' : IsCopositive (unitDiagSymm3 (B₂ 0 1) (-1) (B₂ 1 2)) := by
        rw [← h02_neg₂, ← eq_unitDiagSymm3 hcop₂.isSymm hdiag₂]; exact hcop₂
      have hsum₁ := (mem_curvedBoundary3_iff.1 hB₁).2
      have hnn₁ := (isCopositive_unitDiagSymm3_neg_one_mid_iff _ _).1 hcop₁' |>.2.2
      have hnn₂ := (isCopositive_unitDiagSymm3_neg_one_mid_iff _ _).1 hcop₂' |>.2.2
      have heq₁ : B₁ 0 1 + B₁ 1 2 = 0 := le_antisymm (by linarith) hnn₁
      have heq₂ : B₂ 0 1 + B₂ 1 2 = 0 := le_antisymm (by linarith) hnn₂
      have h01_eq : B₁ 0 1 = B₂ 0 1 := by linarith
      have h12_eq : B₁ 1 2 = B₂ 1 2 := by linarith
      have h01_neg := hr01_eq h01_eq
      have h12_neg := hr12_eq h12_eq
      linarith
    · by_cases hy2 : y 2 = 0
      · have h01_eq : B₁ 0 1 = B₂ 0 1 := by
          have hfac : 2 * (B₁ 0 1 - B₂ 0 1) = 0 := by
            have h1 : 2 * (B₁ 0 1 - B₂ 0 1) * y 0 = 0 := (mul_eq_zero.1 ht01_z).resolve_right hy1
            exact (mul_eq_zero.1 h1).resolve_right hy0
          linarith
        have h01_neg := hr01_eq h01_eq
        have h01_neg₂ : B₂ 0 1 = -1 := by rw [← h01_eq, h01_neg]
        have hcop₁' : IsCopositive (unitDiagSymm3 (-1) (B₁ 0 2) (B₁ 1 2)) := by
          rw [← h01_neg, ← eq_unitDiagSymm3 hcop₁.isSymm hdiag₁]; exact hcop₁
        have hcop₂' : IsCopositive (unitDiagSymm3 (-1) (B₂ 0 2) (B₂ 1 2)) := by
          rw [← h01_neg₂, ← eq_unitDiagSymm3 hcop₂.isSymm hdiag₂]; exact hcop₂
        have hsum₁ := (mem_curvedBoundary3_iff.1 hB₁).2
        have hsum₂ := (mem_curvedBoundary3_iff.1 hB₂).2
        have hnn₁ := (isCopositive_unitDiagSymm3_neg_one_iff _ _).1 hcop₁' |>.2.2
        have hnn₂ := (isCopositive_unitDiagSymm3_neg_one_iff _ _).1 hcop₂' |>.2.2
        have heq₁ : B₁ 0 2 + B₁ 1 2 = 0 := le_antisymm (by linarith) hnn₁
        have heq₂ : B₂ 0 2 + B₂ 1 2 = 0 := le_antisymm (by linarith) hnn₂
        have h02_eq : B₁ 0 2 = B₂ 0 2 := by linarith
        have h12_eq : B₁ 1 2 = B₂ 1 2 := by linarith
        have h02_neg := hr02_eq h02_eq
        have h12_neg := hr12_eq h12_eq
        linarith
      · have h01_eq : B₁ 0 1 = B₂ 0 1 := by
          have h1 : 2 * (B₁ 0 1 - B₂ 0 1) * y 0 = 0 := (mul_eq_zero.1 ht01_z).resolve_right hy1
          linarith [(mul_eq_zero.1 h1).resolve_right hy0]
        have h02_eq : B₁ 0 2 = B₂ 0 2 := by
          have h1 : 2 * (B₁ 0 2 - B₂ 0 2) * y 0 = 0 := (mul_eq_zero.1 ht02_z).resolve_right hy2
          linarith [(mul_eq_zero.1 h1).resolve_right hy0]
        have h12_eq : B₁ 1 2 = B₂ 1 2 := by
          have h1 : 2 * (B₁ 1 2 - B₂ 1 2) * y 1 = 0 := (mul_eq_zero.1 ht12_z).resolve_right hy2
          linarith [(mul_eq_zero.1 h1).resolve_right hy1]
        have h01_neg := hr01_eq h01_eq
        have h02_neg := hr02_eq h02_eq
        have h12_neg := hr12_eq h12_eq
        have hq_all : dotProduct (fun _ ↦ 1) (B₁ *ᵥ (fun _ ↦ 1)) = -3 := by
          rw [eq_unitDiagSymm3 hcop₁.isSymm hdiag₁, h01_neg, h02_neg, h12_neg, unitDiagSymm3_def,
            dotProduct_symmMatrix3_mulVec]
          norm_num
        linarith [hcop₁.dotProduct_mulVec_nonneg (x := fun _ ↦ (1 : ℝ)) fun _ ↦ zero_le_one]

/-- Injectivity of `rayCurve3` restricted to points mapping into `curvedBoundary3`. -/
theorem rayCurve3_injOn_curvedBoundary3
    {r₀₁ r₀₂ r₁₂ d₀₁ d₀₂ d₁₂ e₀₁ e₀₂ e₁₂ : ℝ}
    (hr₀₁ : 0 ≤ r₀₁) (hr₀₂ : 0 ≤ r₀₂) (hr₁₂ : 0 ≤ r₁₂)
    (he₀₁ : 0 < e₀₁) (he₀₂ : 0 < e₀₂) (he₁₂ : 0 < e₁₂)
    {I : Set ℝ}
    (hd₀₁ : ∀ t ∈ I, 0 < d₀₁ + e₀₁ * t)
    (hd₀₂ : ∀ t ∈ I, 0 < d₀₂ + e₀₂ * t)
    (hd₁₂ : ∀ t ∈ I, 0 < d₁₂ + e₁₂ * t) :
    Set.InjOn (rayCurve3 r₀₁ r₀₂ r₁₂ d₀₁ d₀₂ d₁₂ e₀₁ e₀₂ e₁₂)
      {t ∈ I | rayCurve3 r₀₁ r₀₂ r₁₂ d₀₁ d₀₂ d₁₂ e₀₁ e₀₂ e₁₂ t ∈ curvedBoundary3} := by
  intro t₁ ht₁ t₂ ht₂ _
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · exact absurd (rayCurve3_not_lt_mem_curvedBoundary3 hr₀₁ hr₀₂ hr₁₂ he₀₁ he₀₂ he₁₂
      (hd₀₁ t₁ ht₁.1) (hd₀₂ t₁ ht₁.1) (hd₁₂ t₁ ht₁.1) hlt ht₁.2 ht₂.2) id
  · rfl
  · exact absurd (rayCurve3_not_lt_mem_curvedBoundary3 hr₀₁ hr₀₂ hr₁₂ he₀₁ he₀₂ he₁₂
      (hd₀₁ t₂ ht₂.1) (hd₀₂ t₂ ht₂.1) (hd₁₂ t₂ ht₂.1) hgt ht₂.2 ht₁.2) id

private lemma flat_zero_entry {r u v : ℝ} (hr : -1 ≤ r) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hne : u ≠ 0 ∨ v ≠ 0) (hz : u ^ 2 + v ^ 2 + 2 * r * u * v = 0) :
    r = -1 := by
  have hid : (u - v) ^ 2 + 2 * (r + 1) * (u * v) = 0 := by linarith
  have h1r : 0 ≤ r + 1 := by linarith
  have h2 : 0 ≤ 2 * (r + 1) * (u * v) := mul_nonneg (by linarith) (mul_nonneg hu hv)
  have huv_sq : (u - v) ^ 2 = 0 := by nlinarith [sq_nonneg (u - v)]
  have huv : u = v := sub_eq_zero.1 (sq_eq_zero_iff.1 huv_sq)
  have hu_pos : 0 < u := by
    rcases hu.eq_or_lt with h0 | hpos
    · exfalso; rcases hne with hne | hne <;> exact hne (by linarith)
    · exact hpos
  have hv_pos : 0 < v := by linarith
  have hp_pos : 0 < u * v := mul_pos hu_pos hv_pos
  have hz2 : 2 * (r + 1) * (u * v) = 0 := by linarith
  nlinarith

private lemma neg_one_of_rayEntry_eq_neg_one {r d e t : ℝ} (hd : d + e * t ≠ 0)
    (h : 2 * r / (d + e * t) - 1 = -1) : r = 0 := by
  have h0 : 2 * r / (d + e * t) = 0 := by linarith
  have h2 : 2 * r = 0 := (div_eq_zero_iff.1 h0).resolve_right hd
  linarith

/-- Whenever `rayCurve3 ... a ∈ unitDiagCopositiveMatrices3` with positive denominators at `a`
and `e₀₁, e₀₂, e₁₂ > 0`, there exists `t₀ ≥ a` where `rayCurve3 ... t₀ ∈ curvedBoundary3`. -/
theorem rayCurve3_exists_mem_curvedBoundary3
    {r₀₁ r₀₂ r₁₂ d₀₁ d₀₂ d₁₂ e₀₁ e₀₂ e₁₂ a : ℝ}
    (hr₀₁ : 0 ≤ r₀₁) (hr₀₂ : 0 ≤ r₀₂) (hr₁₂ : 0 ≤ r₁₂)
    (he₀₁ : 0 < e₀₁) (he₀₂ : 0 < e₀₂) (he₁₂ : 0 < e₁₂)
    (hd₀₁ : 0 < d₀₁ + e₀₁ * a) (hd₀₂ : 0 < d₀₂ + e₀₂ * a) (hd₁₂ : 0 < d₁₂ + e₁₂ * a)
    (hinit : rayCurve3 r₀₁ r₀₂ r₁₂ d₀₁ d₀₂ d₁₂ e₀₁ e₀₂ e₁₂ a ∈ unitDiagCopositiveMatrices3) :
    ∃ t₀ ≥ a, rayCurve3 r₀₁ r₀₂ r₁₂ d₀₁ d₀₂ d₁₂ e₀₁ e₀₂ e₁₂ t₀ ∈ curvedBoundary3 := by
  let B := rayCurve3 r₀₁ r₀₂ r₁₂ d₀₁ d₀₂ d₁₂ e₀₁ e₀₂ e₁₂
  let S : Set ℝ := {t | a ≤ t ∧ B t ∈ unitDiagCopositiveMatrices3}
  have hden_pos : ∀ {t : ℝ}, a ≤ t →
      0 < d₀₁ + e₀₁ * t ∧ 0 < d₀₂ + e₀₂ * t ∧ 0 < d₁₂ + e₁₂ * t := fun ht ↦
    ⟨by nlinarith, by nlinarith, by nlinarith⟩
  have hB_ge_neg_one : ∀ {t : ℝ}, a ≤ t →
      -1 ≤ B t 0 1 ∧ -1 ≤ B t 0 2 ∧ -1 ≤ B t 1 2 := fun ht ↦ by
    obtain ⟨h1, h2, h3⟩ := hden_pos ht
    refine ⟨?_, ?_, ?_⟩ <;> simp only [B, rayCurve3_apply_zero_one, rayCurve3_apply_zero_two,
      rayCurve3_apply_one_two]
    · have := div_nonneg (mul_nonneg two_pos.le hr₀₁) h1.le; linarith
    · have := div_nonneg (mul_nonneg two_pos.le hr₀₂) h2.le; linarith
    · have := div_nonneg (mul_nonneg two_pos.le hr₁₂) h3.le; linarith
  have hS_ne : S.Nonempty := ⟨a, le_rfl, hinit⟩
  let U : ℝ := max a (max ((4 * r₀₁ - d₀₁) / e₀₁)
    (max ((4 * r₀₂ - d₀₂) / e₀₂) ((4 * r₁₂ - d₁₂) / e₁₂))) + 1
  have hS_bdd : BddAbove S := by
    refine ⟨U, fun t ht ↦ ?_⟩
    by_contra hgt
    push Not at hgt
    obtain ⟨hd1, hd2, hd3⟩ := hden_pos ht.1
    have hlt₀₁ : 4 * r₀₁ < d₀₁ + e₀₁ * t := by
      have hle1 : (4 * r₀₁ - d₀₁) / e₀₁ ≤
          max ((4 * r₀₁ - d₀₁) / e₀₁)
            (max ((4 * r₀₂ - d₀₂) / e₀₂) ((4 * r₁₂ - d₁₂) / e₁₂)) :=
        le_max_left _ _
      have hle2 := le_trans hle1 (le_max_right a _)
      have ht1 : (4 * r₀₁ - d₀₁) / e₀₁ < t := by linarith
      have hmul := (div_lt_iff₀ he₀₁).1 ht1
      linarith
    have hlt₀₂ : 4 * r₀₂ < d₀₂ + e₀₂ * t := by
      have ht2 : (4 * r₀₂ - d₀₂) / e₀₂ < t := by
        have hle1 : (4 * r₀₂ - d₀₂) / e₀₂ ≤
            max ((4 * r₀₁ - d₀₁) / e₀₁)
              (max ((4 * r₀₂ - d₀₂) / e₀₂) ((4 * r₁₂ - d₁₂) / e₁₂)) :=
          le_max_of_le_right (le_max_left _ _)
        have hle2 := le_trans hle1 (le_max_right a _)
        linarith
      have hmul := (div_lt_iff₀ he₀₂).1 ht2
      linarith
    have hlt₁₂ : 4 * r₁₂ < d₁₂ + e₁₂ * t := by
      have ht3 : (4 * r₁₂ - d₁₂) / e₁₂ < t := by
        have hle1 : (4 * r₁₂ - d₁₂) / e₁₂ ≤
            max ((4 * r₀₁ - d₀₁) / e₀₁)
              (max ((4 * r₀₂ - d₀₂) / e₀₂) ((4 * r₁₂ - d₁₂) / e₁₂)) :=
          le_max_of_le_right (le_max_right _ _)
        have hle2 := le_trans hle1 (le_max_right a _)
        linarith
      have hmul := (div_lt_iff₀ he₁₂).1 ht3
      linarith
    have hB01 : B t 0 1 < -1 / 2 := by
      simp only [B, rayCurve3_apply_zero_one]
      have hdiv : 2 * r₀₁ / (d₀₁ + e₀₁ * t) < 1 / 2 := by
        rw [div_lt_iff₀ hd1]; linarith
      linarith
    have hB02 : B t 0 2 < -1 / 2 := by
      simp only [B, rayCurve3_apply_zero_two]
      have hdiv : 2 * r₀₂ / (d₀₂ + e₀₂ * t) < 1 / 2 := by
        rw [div_lt_iff₀ hd2]; linarith
      linarith
    have hB12 : B t 1 2 < -1 / 2 := by
      simp only [B, rayCurve3_apply_one_two]
      have hdiv : 2 * r₁₂ / (d₁₂ + e₁₂ * t) < 1 / 2 := by
        rw [div_lt_iff₀ hd3]; linarith
      linarith
    have hcop := (mem_unitDiagCopositiveMatrices3_iff.1 ht.2).1
    have hq := hcop.dotProduct_mulVec_nonneg (x := fun _ ↦ (1 : ℝ)) fun _ ↦ zero_le_one
    rw [eq_unitDiagSymm3 hcop.isSymm (fun i ↦ rayCurve3_diag _ _ _ _ _ _ _ _ _ _ i),
      unitDiagSymm3_def, dotProduct_symmMatrix3_mulVec] at hq
    linarith
  have hB_contOn : ContinuousOn B (Set.Ici a) := by
    refine continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦ ?_
    match i, j with
    | 0, 0 | 1, 1 | 2, 2 =>
      simpa only [B, rayCurve3_diag] using continuousOn_const
    | 0, 1 | 1, 0 =>
      have hf : (fun t ↦ B t 0 1) = fun t ↦ 2 * r₀₁ / (d₀₁ + e₀₁ * t) - 1 :=
        funext fun t ↦ rayCurve3_apply_zero_one _ _ _ _ _ _ _ _ _ t
      have hf10 : (fun t ↦ B t 1 0) = fun t ↦ 2 * r₀₁ / (d₀₁ + e₀₁ * t) - 1 :=
        funext fun t ↦ by simp [B, rayCurve3_def]
      first | rw [hf] | rw [hf10]
      exact (ContinuousOn.div continuousOn_const (by fun_prop)
        fun t ht ↦ (hden_pos ht).1.ne').sub continuousOn_const
    | 0, 2 | 2, 0 =>
      have hf : (fun t ↦ B t 0 2) = fun t ↦ 2 * r₀₂ / (d₀₂ + e₀₂ * t) - 1 :=
        funext fun t ↦ rayCurve3_apply_zero_two _ _ _ _ _ _ _ _ _ t
      have hf20 : (fun t ↦ B t 2 0) = fun t ↦ 2 * r₀₂ / (d₀₂ + e₀₂ * t) - 1 :=
        funext fun t ↦ by simp [B, rayCurve3_def]
      first | rw [hf] | rw [hf20]
      exact (ContinuousOn.div continuousOn_const (by fun_prop)
        fun t ht ↦ (hden_pos ht).2.1.ne').sub continuousOn_const
    | 1, 2 | 2, 1 =>
      have hf : (fun t ↦ B t 1 2) = fun t ↦ 2 * r₁₂ / (d₁₂ + e₁₂ * t) - 1 :=
        funext fun t ↦ rayCurve3_apply_one_two _ _ _ _ _ _ _ _ _ t
      have hf21 : (fun t ↦ B t 2 1) = fun t ↦ 2 * r₁₂ / (d₁₂ + e₁₂ * t) - 1 :=
        funext fun t ↦ by simp [B, rayCurve3_def]
      first | rw [hf] | rw [hf21]
      exact (ContinuousOn.div continuousOn_const (by fun_prop)
        fun t ht ↦ (hden_pos ht).2.2.ne').sub continuousOn_const
  have hS_eq : S = Set.Ici a ∩ B ⁻¹' unitDiagCopositiveMatrices3 := rfl
  have hS_closed : IsClosed S := by
    rw [hS_eq]
    exact hB_contOn.preimage_isClosed_of_isClosed isClosed_Ici isClosed_unitDiagCopositiveMatrices3
  set t₀ := sSup S
  have ht₀_mem : t₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have ht₀_a : a ≤ t₀ := ht₀_mem.1
  have ht₀_cop : B t₀ ∈ unitDiagCopositiveMatrices3 := ht₀_mem.2
  have ht₀_front : B t₀ ∈ intrinsicFrontier ℝ unitDiagCopositiveMatrices3 := by
    by_contra hnfront
    have hspan : ∀ t : ℝ, B t ∈ affineSpan ℝ unitDiagCopositiveMatrices3 := fun t ↦
      (Set.ext_iff.1 affineSpan_unitDiagCopositiveMatrices3 _).2
        ⟨isSymm_rayCurve3 _ _ _ _ _ _ _ _ _ t, fun i ↦ rayCurve3_diag _ _ _ _ _ _ _ _ _ t i⟩
    let K : Set (affineSpan ℝ unitDiagCopositiveMatrices3) :=
      (↑) ⁻¹' unitDiagCopositiveMatrices3
    have hK_closed : IsClosed K :=
      isClosed_unitDiagCopositiveMatrices3.preimage continuous_subtype_val
    have hK_mem : (⟨B t₀, hspan t₀⟩ : affineSpan ℝ unitDiagCopositiveMatrices3) ∈ K := ht₀_cop
    have hK_int : (⟨B t₀, hspan t₀⟩ : affineSpan ℝ unitDiagCopositiveMatrices3) ∈ interior K := by
      by_contra hnint
      apply hnfront
      refine mem_intrinsicFrontier.2 ⟨⟨B t₀, hspan t₀⟩, ⟨subset_closure hK_mem, hnint⟩, rfl⟩
    rw [mem_interior_iff_mem_nhds, nhds_subtype, Filter.mem_comap] at hK_int
    obtain ⟨V, hV_nhds, hV_sub⟩ := hK_int
    have hpre : B ⁻¹' V ∈ nhdsWithin t₀ (Set.Ici a) := hB_contOn t₀ ht₀_a hV_nhds
    rw [mem_nhdsWithin] at hpre
    obtain ⟨U₀, hU₀_open, ht₀_U₀, hU₀_sub⟩ := hpre
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.1 hU₀_open t₀ ht₀_U₀
    have hδ_pos' : 0 < δ := hδ_pos
    let t₁ := t₀ + δ / 2
    have ht₁_a : t₁ ∈ Set.Ici a := show a ≤ t₀ + δ / 2 by linarith
    have ht₁_dist : dist t₁ t₀ < δ := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ_pos')]
      linarith
    have hBt₁_V : B t₁ ∈ V := hU₀_sub ⟨hδ_ball ht₁_dist, ht₁_a⟩
    have ht₁_cop : B t₁ ∈ unitDiagCopositiveMatrices3 :=
      hV_sub (show (⟨B t₁, hspan t₁⟩ : affineSpan ℝ unitDiagCopositiveMatrices3) ∈ (↑) ⁻¹' V from
        hBt₁_V)
    have ht₁_le : t₀ + δ / 2 ≤ t₀ := le_csSup hS_bdd ⟨ht₁_a, ht₁_cop⟩
    linarith
  have ht₀_sum : B t₀ 0 1 + B t₀ 0 2 + B t₀ 1 2 ≤ -1 := by
    by_contra hlt
    push Not at hlt
    obtain ⟨_, y, hy_ne, hy_nn, hy_zero⟩ :=
      mem_intrinsicFrontier_unitDiagCopositiveMatrices3_iff.1 ht₀_front
    obtain ⟨hcop₀, hdiag₀⟩ := mem_unitDiagCopositiveMatrices3_iff.1 ht₀_cop
    by_cases hy_pos : ∀ i, 0 < y i
    · have hy_mul := mulVec_eq_zero_of_isCopositive_of_dotProduct_eq_zero hcop₀ hy_pos hy_zero
      have hAq := (mulVec_eq_zero_iff_eq_nullVecToMatrix3 hy_pos hcop₀.isSymm hdiag₀).1 hy_mul
      have hcone := (mem_unitDiagCopositiveMatrices3_iff_mem_pairwiseSumCone3
        hcop₀.isSymm hdiag₀ hy_pos hy_mul).1 ht₀_cop
      obtain ⟨_, hy0, hy1, hy2⟩ := mem_pairwiseSumCone3_diff_spans_iff.1 hcone
      have hid := sum_offDiag_nullVecToMatrix3_add_one (fun i ↦ (hy_pos i).ne')
      rw [← hAq] at hid
      have hf0 : y 0 - y 1 - y 2 ≤ 0 := by linarith
      have hf1 : y 1 - y 0 - y 2 ≤ 0 := by linarith
      have hf2 : y 2 - y 0 - y 1 ≤ 0 := by linarith
      have hprod : (y 0 - y 1 - y 2) * (y 1 - y 0 - y 2) * (y 2 - y 0 - y 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg_of_nonpos_of_nonpos hf0 hf1) hf2
      have hden : 0 < 2 * y 0 * y 1 * y 2 :=
        mul_pos (mul_pos (mul_pos (by norm_num) (hy_pos 0)) (hy_pos 1)) (hy_pos 2)
      have hdiv : (y 0 - y 1 - y 2) * (y 1 - y 0 - y 2) * (y 2 - y 0 - y 1) /
          (2 * y 0 * y 1 * y 2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hprod hden.le
      linarith
    · push Not at hy_pos
      obtain ⟨i, hi_le⟩ := hy_pos
      have hi0 : y i = 0 := le_antisymm hi_le (hy_nn i)
      obtain ⟨hd1, hd2, hd3⟩ := hden_pos ht₀_a
      have hquad := hy_zero
      rw [eq_unitDiagSymm3 hcop₀.isSymm hdiag₀, unitDiagSymm3_def,
        dotProduct_symmMatrix3_mulVec] at hquad
      have hge := hB_ge_neg_one ht₀_a
      have hB_wcont : ∀ i j, ContinuousWithinAt (fun t ↦ B t i j) (Set.Ici a) t₀ := fun i j ↦
        continuousWithinAt_pi.1 (continuousWithinAt_pi.1 (hB_contOn t₀ ht₀_a) i) j
      have h01_wcont : ContinuousWithinAt (fun t ↦ B t 0 1) (Set.Ici a) t₀ := hB_wcont 0 1
      have h02_wcont : ContinuousWithinAt (fun t ↦ B t 0 2) (Set.Ici a) t₀ := hB_wcont 0 2
      have h12_wcont : ContinuousWithinAt (fun t ↦ B t 1 2) (Set.Ici a) t₀ := hB_wcont 1 2
      have step_flat_face : ∀ {f : ℝ → ℝ}, ContinuousWithinAt f (Set.Ici a) t₀ → 0 < f t₀ →
          ∃ t₁, a ≤ t₁ ∧ t₀ < t₁ ∧ 0 < f t₁ := fun {f} hf hpos ↦ by
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.1 hf (f t₀ / 2) (half_pos hpos)
        have hδ_pos' : 0 < δ := hδ_pos
        refine ⟨t₀ + δ / 2, by linarith, by linarith, ?_⟩
        have hdist : dist (t₀ + δ / 2) t₀ < δ := by
          rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ_pos')]; linarith
        have hclose := hδ (show a ≤ t₀ + δ / 2 by linarith) hdist
        rw [Real.dist_eq, abs_lt] at hclose
        linarith [hclose.1]
      match i with
      | 0 =>
        have hz : y 1 ^ 2 + y 2 ^ 2 + 2 * B t₀ 1 2 * y 1 * y 2 = 0 := by
          rw [hi0] at hquad; linarith
        have hne : y 1 ≠ 0 ∨ y 2 ≠ 0 := by
          by_contra hboth; push Not at hboth
          exact hy_ne (funext fun j ↦ by
            match j with | 0 => exact hi0 | 1 => exact hboth.1 | 2 => exact hboth.2)
        have h12 : B t₀ 1 2 = -1 := flat_zero_entry hge.2.2 (hy_nn 1) (hy_nn 2) hne (by linarith)
        have hr12_z : r₁₂ = 0 := neg_one_of_rayEntry_eq_neg_one hd3.ne'
          (by simpa [B] using h12)
        obtain ⟨t₁, ht₁_a, ht₁_gt, ht₁_pos⟩ :=
          step_flat_face (f := fun t ↦ B t 0 1 + B t 0 2) (h01_wcont.add h02_wcont) (by linarith)
        have hge₁ := hB_ge_neg_one ht₁_a
        have ht₁_12 : B t₁ 1 2 = -1 := by simp [B, hr12_z]
        have hcop₁ : IsCopositive (B t₁) := by
          rw [show B t₁ = unitDiagSymm3 (B t₁ 0 1) (B t₁ 0 2) (-1) by
            rw [← ht₁_12]; exact eq_unitDiagSymm3 (isSymm_rayCurve3 _ _ _ _ _ _ _ _ _ _)
              (fun k ↦ rayCurve3_diag _ _ _ _ _ _ _ _ _ _ k)]
          exact (isCopositive_unitDiagSymm3_neg_one_last_iff _ _).2
            ⟨hge₁.1, hge₁.2.1, ht₁_pos.le⟩
        have ht₁_S : t₁ ∈ S := ⟨ht₁_a, mem_unitDiagCopositiveMatrices3_iff.2
          ⟨hcop₁, fun k ↦ rayCurve3_diag _ _ _ _ _ _ _ _ _ _ k⟩⟩
        linarith [le_csSup hS_bdd ht₁_S]
      | 1 =>
        have hz : y 0 ^ 2 + y 2 ^ 2 + 2 * B t₀ 0 2 * y 0 * y 2 = 0 := by
          rw [hi0] at hquad; linarith
        have hne : y 0 ≠ 0 ∨ y 2 ≠ 0 := by
          by_contra hboth; push Not at hboth
          exact hy_ne (funext fun j ↦ by
            match j with | 0 => exact hboth.1 | 1 => exact hi0 | 2 => exact hboth.2)
        have h02 : B t₀ 0 2 = -1 := flat_zero_entry hge.2.1 (hy_nn 0) (hy_nn 2) hne (by linarith)
        have hr02_z : r₀₂ = 0 := neg_one_of_rayEntry_eq_neg_one hd2.ne'
          (by simpa [B] using h02)
        obtain ⟨t₁, ht₁_a, ht₁_gt, ht₁_pos⟩ :=
          step_flat_face (f := fun t ↦ B t 0 1 + B t 1 2) (h01_wcont.add h12_wcont) (by linarith)
        have hge₁ := hB_ge_neg_one ht₁_a
        have ht₁_02 : B t₁ 0 2 = -1 := by simp [B, hr02_z]
        have hcop₁ : IsCopositive (B t₁) := by
          rw [show B t₁ = unitDiagSymm3 (B t₁ 0 1) (-1) (B t₁ 1 2) by
            rw [← ht₁_02]; exact eq_unitDiagSymm3 (isSymm_rayCurve3 _ _ _ _ _ _ _ _ _ _)
              (fun k ↦ rayCurve3_diag _ _ _ _ _ _ _ _ _ _ k)]
          exact (isCopositive_unitDiagSymm3_neg_one_mid_iff _ _).2
            ⟨hge₁.1, hge₁.2.2, ht₁_pos.le⟩
        have ht₁_S : t₁ ∈ S := ⟨ht₁_a, mem_unitDiagCopositiveMatrices3_iff.2
          ⟨hcop₁, fun k ↦ rayCurve3_diag _ _ _ _ _ _ _ _ _ _ k⟩⟩
        linarith [le_csSup hS_bdd ht₁_S]
      | 2 =>
        have hz : y 0 ^ 2 + y 1 ^ 2 + 2 * B t₀ 0 1 * y 0 * y 1 = 0 := by
          rw [hi0] at hquad; linarith
        have hne : y 0 ≠ 0 ∨ y 1 ≠ 0 := by
          by_contra hboth; push Not at hboth
          exact hy_ne (funext fun j ↦ by
            match j with | 0 => exact hboth.1 | 1 => exact hboth.2 | 2 => exact hi0)
        have h01 : B t₀ 0 1 = -1 := flat_zero_entry hge.1 (hy_nn 0) (hy_nn 1) hne (by linarith)
        have hr01_z : r₀₁ = 0 := neg_one_of_rayEntry_eq_neg_one hd1.ne'
          (by simpa [B] using h01)
        obtain ⟨t₁, ht₁_a, ht₁_gt, ht₁_pos⟩ :=
          step_flat_face (f := fun t ↦ B t 0 2 + B t 1 2) (h02_wcont.add h12_wcont) (by linarith)
        have hge₁ := hB_ge_neg_one ht₁_a
        have ht₁_01 : B t₁ 0 1 = -1 := by simp [B, hr01_z]
        have hcop₁ : IsCopositive (B t₁) := by
          rw [show B t₁ = unitDiagSymm3 (-1) (B t₁ 0 2) (B t₁ 1 2) by
            rw [← ht₁_01]; exact eq_unitDiagSymm3 (isSymm_rayCurve3 _ _ _ _ _ _ _ _ _ _)
              (fun k ↦ rayCurve3_diag _ _ _ _ _ _ _ _ _ _ k)]
          exact (isCopositive_unitDiagSymm3_neg_one_iff _ _).2
            ⟨hge₁.2.1, hge₁.2.2, ht₁_pos.le⟩
        have ht₁_S : t₁ ∈ S := ⟨ht₁_a, mem_unitDiagCopositiveMatrices3_iff.2
          ⟨hcop₁, fun k ↦ rayCurve3_diag _ _ _ _ _ _ _ _ _ _ k⟩⟩
        linarith [le_csSup hS_bdd ht₁_S]
  exact ⟨t₀, ht₀_a, mem_curvedBoundary3_iff.2 ⟨ht₀_front, ht₀_sum⟩⟩

/-! ### Section 5: Bijectivity of `projectOut3` (Lemma 7) -/

/-- `projectOut3` maps $\mathbb{R}_{\ge 0} \times \mathrm{curvedBoundary3}$ into
$\widehat{\mathcal{CF}}_3$. -/
theorem projectOut3_mapsTo :
    Set.MapsTo (fun p : ℝ × Matrix (Fin 3) (Fin 3) ℝ ↦ projectOut3 p.1 p.2)
      (Set.Ici (0 : ℝ) ×ˢ curvedBoundary3) unitDiagCopositiveMatrices3 := by
  rintro ⟨lam, A⟩ ⟨hlam, hA⟩
  change 0 ≤ lam at hlam
  change A ∈ curvedBoundary3 at hA
  have hA_mem := intrinsicFrontier_subset isClosed_unitDiagCopositiveMatrices3
    (mem_curvedBoundary3_iff.1 hA).1
  obtain ⟨hA_cop, hA_diag⟩ := mem_unitDiagCopositiveMatrices3_iff.1 hA_mem
  have hmin := offDiag_ge_neg_one_of_mem_unitDiagCopositiveMatrices3 hA_mem
  let N : Matrix (Fin 3) (Fin 3) ℝ :=
    symmMatrix3 0 0 0 (lam * (A 0 1 + 1)) (lam * (A 0 2 + 1)) (lam * (A 1 2 + 1))
  have hEq : projectOut3 lam A = A + N := by
    conv_rhs => rw [eq_unitDiagSymm3 hA_cop.isSymm hA_diag]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [unitDiagSymm3_def, N] <;> ring
  have hN_nn : ∀ i j, 0 ≤ N i j := fun i j ↦ by
    match i, j with
    | 0, 0 | 1, 1 | 2, 2 => simp [N]
    | 0, 1 | 1, 0 =>
      simp only [N, symmMatrix3_apply_zero_one, symmMatrix3_apply_one_zero]
      exact mul_nonneg hlam (by linarith [hmin.1])
    | 0, 2 | 2, 0 =>
      simp only [N, symmMatrix3_apply_zero_two, symmMatrix3_apply_two_zero]
      exact mul_nonneg hlam (by linarith [hmin.2.1])
    | 1, 2 | 2, 1 =>
      simp only [N, symmMatrix3_apply_one_two, symmMatrix3_apply_two_one]
      exact mul_nonneg hlam (by linarith [hmin.2.2])
  change projectOut3 lam A ∈ unitDiagCopositiveMatrices3
  rw [hEq]
  refine mem_unitDiagCopositiveMatrices3_iff.2
    ⟨isCopositive_add_of_nonneg hA_cop (isSymm_symmMatrix3 _ _ _ _ _ _) hN_nn, fun i ↦ ?_⟩
  match i with
  | 0 | 1 | 2 => simp [N, hA_diag]

/-- `projectOut3` is injective on $\mathbb{R}_{\ge 0} \times \mathrm{curvedBoundary3}$. -/
theorem projectOut3_injOn :
    Set.InjOn (fun p : ℝ × Matrix (Fin 3) (Fin 3) ℝ ↦ projectOut3 p.1 p.2)
      (Set.Ici (0 : ℝ) ×ˢ curvedBoundary3) := by
  rintro ⟨lam₁, A₁⟩ ⟨hlam₁, hA₁⟩ ⟨lam₂, A₂⟩ ⟨hlam₂, hA₂⟩ hEq
  change 0 ≤ lam₁ at hlam₁
  change A₁ ∈ curvedBoundary3 at hA₁
  change 0 ≤ lam₂ at hlam₂
  change A₂ ∈ curvedBoundary3 at hA₂
  change projectOut3 lam₁ A₁ = projectOut3 lam₂ A₂ at hEq
  have hM : projectOut3 lam₁ A₁ ∈ unitDiagCopositiveMatrices3 :=
    @projectOut3_mapsTo ⟨lam₁, A₁⟩ ⟨hlam₁, hA₁⟩
  have hmin := offDiag_ge_neg_one_of_mem_unitDiagCopositiveMatrices3 hM
  let M := projectOut3 lam₁ A₁
  let r₀₁ : ℝ := (M 0 1 + 1) / 2
  let r₀₂ : ℝ := (M 0 2 + 1) / 2
  let r₁₂ : ℝ := (M 1 2 + 1) / 2
  have hr₀₁ : 0 ≤ r₀₁ := by dsimp only [r₀₁, M]; linarith [hmin.1]
  have hr₀₂ : 0 ≤ r₀₂ := by dsimp only [r₀₂, M]; linarith [hmin.2.1]
  have hr₁₂ : 0 ≤ r₁₂ := by dsimp only [r₁₂, M]; linarith [hmin.2.2]
  have hA_ray : ∀ {lam : ℝ} {A : Matrix (Fin 3) (Fin 3) ℝ},
      0 ≤ lam → A ∈ curvedBoundary3 → projectOut3 lam A = M →
        A = rayCurve3 r₀₁ r₀₂ r₁₂ 1 1 1 1 1 1 lam := fun {lam A} hlam hA hp ↦ by
    have hAmem := intrinsicFrontier_subset isClosed_unitDiagCopositiveMatrices3
      (mem_curvedBoundary3_iff.1 hA).1
    obtain ⟨hAcop, hAdiag⟩ := mem_unitDiagCopositiveMatrices3_iff.1 hAmem
    have h1l : 1 + lam ≠ 0 := by linarith
    have h01 : A 0 1 = 2 * r₀₁ / (1 + 1 * lam) - 1 := by
      have hp01 := congrFun (congrFun hp 0) 1
      simp only [projectOut3_apply_zero_one] at hp01
      dsimp only [r₀₁]
      field_simp [h1l]
      linarith
    have h02 : A 0 2 = 2 * r₀₂ / (1 + 1 * lam) - 1 := by
      have hp02 := congrFun (congrFun hp 0) 2
      simp only [projectOut3_apply_zero_two] at hp02
      dsimp only [r₀₂]
      field_simp [h1l]
      linarith
    have h12 : A 1 2 = 2 * r₁₂ / (1 + 1 * lam) - 1 := by
      have hp12 := congrFun (congrFun hp 1) 2
      simp only [projectOut3_apply_one_two] at hp12
      dsimp only [r₁₂]
      field_simp [h1l]
      linarith
    rw [eq_unitDiagSymm3 hAcop.isSymm hAdiag, h01, h02, h12, rayCurve3_def]
  have hB₁ : rayCurve3 r₀₁ r₀₂ r₁₂ 1 1 1 1 1 1 lam₁ ∈ curvedBoundary3 := by
    rw [← hA_ray hlam₁ hA₁ rfl]; exact hA₁
  have hB₂ : rayCurve3 r₀₁ r₀₂ r₁₂ 1 1 1 1 1 1 lam₂ ∈ curvedBoundary3 := by
    rw [← hA_ray hlam₂ hA₂ hEq.symm]; exact hA₂
  have hlam_eq : lam₁ = lam₂ := by
    rcases lt_trichotomy lam₁ lam₂ with hlt | heq | hgt
    · exact absurd (rayCurve3_not_lt_mem_curvedBoundary3 hr₀₁ hr₀₂ hr₁₂ one_pos one_pos one_pos
        (by linarith) (by linarith) (by linarith) hlt hB₁ hB₂) id
    · exact heq
    · exact absurd (rayCurve3_not_lt_mem_curvedBoundary3 hr₀₁ hr₀₂ hr₁₂ one_pos one_pos one_pos
        (by linarith) (by linarith) (by linarith) hgt hB₂ hB₁) id
  have hA_eq : A₁ = A₂ := by
    rw [hA_ray hlam₁ hA₁ rfl, hA_ray hlam₂ hA₂ hEq.symm, hlam_eq]
  exact Prod.ext hlam_eq hA_eq

/-- `projectOut3` surjects from $\mathbb{R}_{\ge 0} \times \mathrm{curvedBoundary3}$ onto
$\widehat{\mathcal{CF}}_3$. -/
theorem projectOut3_surjOn :
    Set.SurjOn (fun p : ℝ × Matrix (Fin 3) (Fin 3) ℝ ↦ projectOut3 p.1 p.2)
      (Set.Ici (0 : ℝ) ×ˢ curvedBoundary3) unitDiagCopositiveMatrices3 := by
  intro M hM
  have hmin := offDiag_ge_neg_one_of_mem_unitDiagCopositiveMatrices3 hM
  obtain ⟨hMcop, hMdiag⟩ := mem_unitDiagCopositiveMatrices3_iff.1 hM
  let r₀₁ : ℝ := (M 0 1 + 1) / 2
  let r₀₂ : ℝ := (M 0 2 + 1) / 2
  let r₁₂ : ℝ := (M 1 2 + 1) / 2
  have hr₀₁ : 0 ≤ r₀₁ := by dsimp only [r₀₁]; linarith [hmin.1]
  have hr₀₂ : 0 ≤ r₀₂ := by dsimp only [r₀₂]; linarith [hmin.2.1]
  have hr₁₂ : 0 ≤ r₁₂ := by dsimp only [r₁₂]; linarith [hmin.2.2]
  have hinit : rayCurve3 r₀₁ r₀₂ r₁₂ 1 1 1 1 1 1 0 ∈ unitDiagCopositiveMatrices3 := by
    have hEq : rayCurve3 r₀₁ r₀₂ r₁₂ 1 1 1 1 1 1 0 = M := by
      conv_rhs => rw [eq_unitDiagSymm3 hMcop.isSymm hMdiag]
      rw [rayCurve3_def]
      congr 1 <;> (simp only [r₀₁, r₀₂, r₁₂]; ring)
    rwa [hEq]
  obtain ⟨lam, hlam, hB⟩ := rayCurve3_exists_mem_curvedBoundary3 hr₀₁ hr₀₂ hr₁₂
    one_pos one_pos one_pos (by norm_num) (by norm_num) (by norm_num) hinit
  refine ⟨⟨lam, rayCurve3 r₀₁ r₀₂ r₁₂ 1 1 1 1 1 1 lam⟩, ⟨hlam, hB⟩, ?_⟩
  change projectOut3 lam (rayCurve3 r₀₁ r₀₂ r₁₂ 1 1 1 1 1 1 lam) = M
  have h1l : 1 + lam ≠ 0 := by linarith
  conv_rhs => rw [eq_unitDiagSymm3 hMcop.isSymm hMdiag]
  rw [projectOut3_def]
  congr 1
  · simp only [rayCurve3_apply_zero_one, r₀₁]
    field_simp [h1l]; ring
  · simp only [rayCurve3_apply_zero_two, r₀₂]
    field_simp [h1l]; ring
  · simp only [rayCurve3_apply_one_two, r₁₂]
    field_simp [h1l]; ring

/-- The ray projection $\phi(\lambda, A) = A + \lambda (A - A_{-1})$ maps
$\mathbb{R}_{\ge 0} \times \{A \in \partial\widehat{\mathcal{CF}}_3 :
a_{12}+a_{13}+a_{23} \le -1\}$ bijectively onto $\widehat{\mathcal{CF}}_3$. -/
theorem projectOut3_bijective :
    Set.BijOn (fun p : ℝ × Matrix (Fin 3) (Fin 3) ℝ ↦ projectOut3 p.1 p.2)
      (Set.Ici (0 : ℝ) ×ˢ curvedBoundary3) unitDiagCopositiveMatrices3 :=
  ⟨projectOut3_mapsTo, projectOut3_injOn, projectOut3_surjOn⟩

end Papers.arxiv_2401_06023
