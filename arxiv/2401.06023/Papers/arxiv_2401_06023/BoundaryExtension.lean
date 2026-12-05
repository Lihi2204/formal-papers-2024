/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hoon Hong and Ezra Nance, "Almost Bijective Parametrization of 3 x 3 Copositive Matrices",
arXiv:2401.06023v1 (2024-01-11), https://arxiv.org/abs/2401.06023. Original paper copyright (c)
2024 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2401_06023.CurvedBoundary

import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Desingularized Boundary Parametrization on the Closed Simplex (Section 4, Theorem 2)

Formalization of Section 4 of Hoon Hong and Ezra Nance,
*Almost Bijective Parametrization of $3 \times 3$ Copositive Matrices* (`arXiv:2401.06023v1`,
2024-01-11):

* Limit-point witness `unitDiagSymm3 (-1) 0 0` in `curvedBoundary3` missed by
  `boundaryParamOpen3` (`example_edge_midpoint_mem_curvedBoundary3`).
* Singular splitting of zero-coordinate null vectors (`singular_corner_zero_coord0`,
  `singular_corner_mem_curvedBoundary3`) and edge collapse (`singular_edge_collapse_coord0`,
  `singular_edge_collapse_coord1`, `singular_edge_collapse_coord2`).
* Well-definedness, bounds, and off-diagonal sum identity for `coordWeight3` and
  `boundaryParam3` on the closed simplex `stdSimplex3`.
* Composition identities `boundaryParam3_eq_nullVecToMatrix3_coordChange3Symm` and
  `boundaryParam3_comp_rev_eq_nullVecToMatrix3_coordChange3`, interior counterexample
  `nullVecToMatrix3_coordChange3_ne_boundaryParam3` for unreversed composition, and interior
  bijectivity `boundaryParam3_bijOn_interior`.
* Edge rational bijection `edgeRatio3` mapping $[0, 1]$ bijectively onto $[-1, 1]$.
* Theorem 2 (`boundaryParam3_bijective`): `boundaryParam3` maps $\Delta_3$ bijectively onto
  `curvedBoundary3` ($\{A \in \partial \widehat{\mathcal{CF}}_3 : a_{12}+a_{13}+a_{23} \le -1\}$).

## Main declarations

* `Papers.arxiv_2401_06023.example_edge_midpoint_mem_curvedBoundary3`.
* `Papers.arxiv_2401_06023.not_two_zero_coords_of_mulVec_zero`,
  `Papers.arxiv_2401_06023.singular_corner_zero_coord0`,
  `Papers.arxiv_2401_06023.singular_corner_mem_curvedBoundary3`,
  `Papers.arxiv_2401_06023.singular_edge_collapse_coord0`,
  `Papers.arxiv_2401_06023.singular_edge_collapse_coord1`,
  `Papers.arxiv_2401_06023.singular_edge_collapse_coord2`.
* `Papers.arxiv_2401_06023.one_sub_mul_pos_of_mem_stdSimplex3`,
  `Papers.arxiv_2401_06023.coordWeight3_nonneg`, `Papers.arxiv_2401_06023.coordWeight3_le_one`,
  `Papers.arxiv_2401_06023.sum_offDiag_boundaryParam3_add_one`,
  `Papers.arxiv_2401_06023.sum_offDiag_boundaryParam3_le_neg_one`,
  `Papers.arxiv_2401_06023.sum_offDiag_boundaryParam3_lt_neg_one_iff`.
* `Papers.arxiv_2401_06023.boundaryParam3_eq_nullVecToMatrix3_coordChange3Symm`,
  `Papers.arxiv_2401_06023.boundaryParam3_comp_rev_eq_nullVecToMatrix3_coordChange3`,
  `Papers.arxiv_2401_06023.nullVecToMatrix3_coordChange3_ne_boundaryParam3`,
  `Papers.arxiv_2401_06023.boundaryParam3_bijOn_interior`.
* `Papers.arxiv_2401_06023.edgeRatio3`, `Papers.arxiv_2401_06023.edgeRatio3_strictAntiOn`,
  `Papers.arxiv_2401_06023.edgeRatio3_bijOn`.
* `Papers.arxiv_2401_06023.boundaryParam3_mapsTo`,
  `Papers.arxiv_2401_06023.boundaryParam3_injOn`,
  `Papers.arxiv_2401_06023.boundaryParam3_surjOn`,
  `Papers.arxiv_2401_06023.boundaryParam3_bijective`.

## Source correspondence

Read against `paper.tex` (`arXiv:2401.06023v1`, 2024-01-11):

* Section 4, missing limit witness (`paper.tex:488-495`):
  `example_edge_midpoint_mem_curvedBoundary3`.
* Section 4, singular corners & edges (`paper.tex:507-573`): `not_two_zero_coords_of_mulVec_zero`,
  `singular_corner_zero_coord0`, `singular_corner_mem_curvedBoundary3`,
  `singular_edge_collapse_coord0`, `singular_edge_collapse_coord1`,
  `singular_edge_collapse_coord2`.
* Section 4, Theorem 2 (`paper.tex:648-678`): `edgeRatio3`, `edgeRatio3_bijOn`,
  `boundaryParam3_bijOn_interior`, `boundaryParam3_bijective`.

## Formalization Notes

* `paper.tex:648` (connecting prose between `\label{lem:changeOfCoords}` and
  `\label{thm:BoundaryParam2}` in `arXiv:2401.06023v1`): both Lemma 6 ($\psi$) and Theorem 2
  ($\Psi$) hold verbatim as stated, while composing $f$ (`paper.tex:455`) directly with
  $\psi(t_1, t_2, t_3)$ yields $\Psi(t_3, t_2, t_1)$ rather than $\Psi(t_1, t_2, t_3)$
  (`boundaryParam3_comp_rev_eq_nullVecToMatrix3_coordChange3`, witnessed at
  $t = (1/2, 1/4, 1/4) \in \mathrm{int}(\Delta_3)$ by
  `nullVecToMatrix3_coordChange3_ne_boundaryParam3`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2401_06023

open scoped Matrix

/-! ### Unreached boundary limit point and singular corner/edge analysis -/

/-- The boundary matrix `unitDiagSymm3 (-1) 0 0` lies in `curvedBoundary3` yet does not belong to
the image of `boundaryParamOpen3` on `intrinsicInterior ℝ stdSimplex3`. -/
theorem example_edge_midpoint_mem_curvedBoundary3 :
    unitDiagSymm3 (-1) 0 0 ∈ curvedBoundary3 ∧
      unitDiagSymm3 (-1) 0 0 ∉ boundaryParamOpen3 '' intrinsicInterior ℝ stdSimplex3 := by
  have hcop : IsCopositive (unitDiagSymm3 (-1) 0 0) :=
    (isCopositive_unitDiagSymm3_neg_one_iff 0 0).2 ⟨by norm_num, by norm_num, by norm_num⟩
  have hmem : unitDiagSymm3 (-1) 0 0 ∈ unitDiagCopositiveMatrices3 :=
    mem_unitDiagCopositiveMatrices3_iff.2 ⟨hcop, fun i ↦ unitDiagSymm3_diag _ _ _ i⟩
  let y : Fin 3 → ℝ := fun | 0 => 1 | 1 => 1 | 2 => 0
  have hfront : unitDiagSymm3 (-1) 0 0 ∈ intrinsicFrontier ℝ unitDiagCopositiveMatrices3 := by
    refine mem_intrinsicFrontier_unitDiagCopositiveMatrices3_iff.2 ⟨hmem, y, ?_, ?_, ?_⟩
    · intro h0; have := congrFun h0 0; norm_num [y] at this
    · intro i; match i with | 0 | 1 | 2 => norm_num [y]
    · rw [unitDiagSymm3_def, dotProduct_symmMatrix3_mulVec]
      change 1 * 1 ^ 2 + 1 * 1 ^ 2 + 1 * 0 ^ 2 + 2 * (-1) * 1 * 1 + 2 * 0 * 1 * 0 +
        2 * 0 * 1 * 0 = 0
      norm_num
  refine ⟨mem_curvedBoundary3_iff.2 ⟨hfront, by simp⟩, ?_⟩
  rintro ⟨t, ht, hEq⟩
  have himg := boundaryParamOpen3_bijective.mapsTo ht
  rw [hEq, mem_curvedBoundaryOpen3_iff] at himg
  simp at himg

/-- A unit-diagonal $3 \times 3$ matrix cannot have a nonzero null vector with two zero
coordinates. -/
theorem not_two_zero_coords_of_mulVec_zero {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hdiag : ∀ i, A i i = 1) {p : Fin 3 → ℝ} (hp_ne : p ≠ 0) (hp_zero : A *ᵥ p = 0)
    {i j : Fin 3} (hij : i ≠ j) :
    ¬ (p i = 0 ∧ p j = 0) := by
  rintro ⟨hi, hj⟩
  have hlen : ∃ k : Fin 3, k ≠ i ∧ k ≠ j ∧ ∀ m : Fin 3, m = i ∨ m = j ∨ m = k := by
    fin_cases i <;> fin_cases j <;> simp at hij
    · exact ⟨2, by decide, by decide, fun m ↦ by fin_cases m <;> simp⟩
    · exact ⟨1, by decide, by decide, fun m ↦ by fin_cases m <;> simp⟩
    · exact ⟨2, by decide, by decide, fun m ↦ by fin_cases m <;> simp⟩
    · exact ⟨0, by decide, by decide, fun m ↦ by fin_cases m <;> simp⟩
    · exact ⟨1, by decide, by decide, fun m ↦ by fin_cases m <;> simp⟩
    · exact ⟨0, by decide, by decide, fun m ↦ by fin_cases m <;> simp⟩
  obtain ⟨k, hki, hkj, hcover⟩ := hlen
  have hrow := congrFun hp_zero k
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow
  have hsum_k : ∑ m : Fin 3, A k m * p m = A k k * p k := by
    refine Finset.sum_eq_single k (fun m _ hmk ↦ ?_)
      (fun hk_mem ↦ absurd (Finset.mem_univ k) hk_mem)
    rcases hcover m with rfl | rfl | rfl
    · simp [hi]
    · simp [hj]
    · exact absurd rfl hmk
  rw [hsum_k, hdiag k, one_mul] at hrow
  apply hp_ne
  ext m
  rcases hcover m with rfl | rfl | rfl
  · exact hi
  · exact hj
  · exact hrow

/-- Singular-corner splitting: if $A \in \widehat{\mathcal{CF}}_3$ admits a nonzero nonnegative
null vector with $p_0 = 0$, then $p_1 = p_2 > 0$ and
$A = \mathrm{unitDiagSymm3}\ s\ (-s)\ (-1)$ for some $s \in [-1, 1]$. -/
theorem singular_corner_zero_coord0 {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A ∈ unitDiagCopositiveMatrices3) {p : Fin 3 → ℝ} (hp_ne : p ≠ 0)
    (hp_nn : ∀ i, 0 ≤ p i) (hp_zero : A *ᵥ p = 0) (hp0 : p 0 = 0) :
    p 1 = p 2 ∧ 0 < p 1 ∧ A 0 1 ∈ Set.Icc (-1 : ℝ) 1 ∧
      A = unitDiagSymm3 (A 0 1) (-A 0 1) (-1) := by
  obtain ⟨hA_cop, hA_diag⟩ := mem_unitDiagCopositiveMatrices3_iff.1 hA
  have hAq : A = unitDiagSymm3 (A 0 1) (A 0 2) (A 1 2) :=
    eq_unitDiagSymm3 hA_cop.isSymm hA_diag
  have hmul := hAq ▸ hp_zero
  rw [unitDiagSymm3_mulVec] at hmul
  have hr0 : A 0 1 * p 1 + A 0 2 * p 2 = 0 := by simpa [hp0] using congrFun hmul 0
  have hr1 : p 1 + A 1 2 * p 2 = 0 := by simpa [hp0] using congrFun hmul 1
  have hr2 : A 1 2 * p 1 + p 2 = 0 := by simpa [hp0] using congrFun hmul 2
  have hprod : (1 - A 1 2 ^ 2) * p 1 = 0 := by linear_combination hr1 - A 1 2 * hr2
  have h12_ge : -1 ≤ A 1 2 := (offDiag_ge_neg_one_of_mem_unitDiagCopositiveMatrices3 hA).2.2
  have hp1_pos : 0 < p 1 := by
    refine lt_of_le_of_ne (hp_nn 1) (Ne.symm fun hp1 ↦ ?_)
    exact not_two_zero_coords_of_mulVec_zero hA_diag hp_ne hp_zero (by decide) ⟨hp0, hp1⟩
  have ha12_sq : A 1 2 ^ 2 = 1 := by
    have h1_sq := (mul_eq_zero.1 hprod).resolve_right hp1_pos.ne'
    linarith
  have ha12 : A 1 2 = -1 := by
    rcases sq_eq_one_iff.1 ha12_sq with h1 | h1
    · have hp2_nn := hp_nn 2
      rw [h1, one_mul] at hr1
      linarith
    · exact h1
  have hp12 : p 1 = p 2 := by rw [ha12] at hr1; linarith
  have ha02 : A 0 2 = -A 0 1 := by
    rw [← hp12] at hr0
    have : (A 0 1 + A 0 2) * p 1 = 0 := by linear_combination hr0
    have hsum := (mul_eq_zero.1 this).resolve_right hp1_pos.ne'
    linarith
  have hbounds := offDiag_ge_neg_one_of_mem_unitDiagCopositiveMatrices3 hA
  have hs_le : A 0 1 ≤ 1 := by linarith [hbounds.2.1]
  refine ⟨hp12, hp1_pos, ⟨hbounds.1, hs_le⟩, ?_⟩
  conv_lhs => rw [hAq, ha02, ha12]

/-- Converse singular-corner family: for every $s \in [-1, 1]$, `unitDiagSymm3 s (-s) (-1)` lies
in `curvedBoundary3` and has null vector `(0, 1, 1)`. -/
theorem singular_corner_mem_curvedBoundary3 {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    unitDiagSymm3 s (-s) (-1) ∈ curvedBoundary3 ∧
      unitDiagSymm3 s (-s) (-1) *ᵥ (fun | 0 => 0 | 1 => (1 : ℝ) | 2 => 1) = 0 := by
  have hcop : IsCopositive (unitDiagSymm3 s (-s) (-1)) :=
    (isCopositive_unitDiagSymm3_neg_one_last_iff s (-s)).2
      ⟨hs.1, by linarith [hs.2], by linarith⟩
  have hmem : unitDiagSymm3 s (-s) (-1) ∈ unitDiagCopositiveMatrices3 :=
    mem_unitDiagCopositiveMatrices3_iff.2 ⟨hcop, fun i ↦ unitDiagSymm3_diag _ _ _ i⟩
  let y : Fin 3 → ℝ := fun | 0 => 0 | 1 => 1 | 2 => 1
  have hmul : unitDiagSymm3 s (-s) (-1) *ᵥ y = 0 := by
    rw [unitDiagSymm3_mulVec]
    ext i
    match i with | 0 | 1 | 2 => simp [y]
  have hfront : unitDiagSymm3 s (-s) (-1) ∈ intrinsicFrontier ℝ unitDiagCopositiveMatrices3 := by
    refine mem_intrinsicFrontier_unitDiagCopositiveMatrices3_iff.2 ⟨hmem, y, ?_, ?_, ?_⟩
    · intro h0; have := congrFun h0 1; norm_num [y] at this
    · intro i; match i with | 0 | 1 | 2 => norm_num [y]
    · rw [hmul, dotProduct_zero]
  exact ⟨mem_curvedBoundary3_iff.2 ⟨hfront, by simp⟩, hmul⟩

/-- Singular-edge collapse at coordinate `0`: every unit-diagonal symmetric $3 \times 3$ matrix
having `(1, s, 1 - s)` ($0 < s < 1$) as a null vector equals `unitDiagSymm3 (-1) (-1) 1`. -/
theorem singular_edge_collapse_coord0 {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hSymm : A.IsSymm) (hdiag : ∀ i, A i i = 1) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hnull : A *ᵥ (fun | 0 => 1 | 1 => s | 2 => 1 - s) = 0) :
    A = unitDiagSymm3 (-1) (-1) 1 := by
  have hAq : A = unitDiagSymm3 (A 0 1) (A 0 2) (A 1 2) := eq_unitDiagSymm3 hSymm hdiag
  rw [hAq, unitDiagSymm3_mulVec] at hnull
  have hr0 : 1 + A 0 1 * s + A 0 2 * (1 - s) = 0 := by simpa using congrFun hnull 0
  have hr1 : A 0 1 + s + A 1 2 * (1 - s) = 0 := by simpa using congrFun hnull 1
  have hr2 : A 0 2 + A 1 2 * s + (1 - s) = 0 := by simpa using congrFun hnull 2
  have hs_ne : 1 - s ≠ 0 := (sub_pos.2 hs1).ne'
  have hc1 : 2 * (A 1 2 - 1) * s * (1 - s) = 0 := by
    linear_combination s * hr1 + (1 - s) * hr2 - hr0
  have hc1' : 2 * (A 1 2 - 1) = 0 :=
    (mul_eq_zero.1 ((mul_eq_zero.1 hc1).resolve_right hs_ne)).resolve_right hs0.ne'
  have ha12 : A 1 2 = 1 := by linarith
  have ha01 : A 0 1 = -1 := by rw [ha12] at hr1; linarith
  have ha02 : A 0 2 = -1 := by rw [ha12] at hr2; linarith
  conv_lhs => rw [hAq, ha01, ha02, ha12]

/-- Singular-edge collapse at coordinate `1`: every unit-diagonal symmetric $3 \times 3$ matrix
having `(s, 1, 1 - s)` ($0 < s < 1$) as a null vector equals `unitDiagSymm3 (-1) 1 (-1)`. -/
theorem singular_edge_collapse_coord1 {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hSymm : A.IsSymm) (hdiag : ∀ i, A i i = 1) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hnull : A *ᵥ (fun | 0 => s | 1 => 1 | 2 => 1 - s) = 0) :
    A = unitDiagSymm3 (-1) 1 (-1) := by
  have hAq : A = unitDiagSymm3 (A 0 1) (A 0 2) (A 1 2) := eq_unitDiagSymm3 hSymm hdiag
  rw [hAq, unitDiagSymm3_mulVec] at hnull
  have hr0 : s + A 0 1 + A 0 2 * (1 - s) = 0 := by simpa using congrFun hnull 0
  have hr1 : A 0 1 * s + 1 + A 1 2 * (1 - s) = 0 := by simpa using congrFun hnull 1
  have hr2 : A 0 2 * s + A 1 2 + (1 - s) = 0 := by simpa using congrFun hnull 2
  have hs_ne : 1 - s ≠ 0 := (sub_pos.2 hs1).ne'
  have hc : 2 * (A 0 2 - 1) * s * (1 - s) = 0 := by
    linear_combination s * hr0 + (1 - s) * hr2 - hr1
  have hc' : 2 * (A 0 2 - 1) = 0 :=
    (mul_eq_zero.1 ((mul_eq_zero.1 hc).resolve_right hs_ne)).resolve_right hs0.ne'
  have ha02 : A 0 2 = 1 := by linarith
  have ha01 : A 0 1 = -1 := by rw [ha02] at hr0; linarith
  have ha12 : A 1 2 = -1 := by rw [ha02] at hr2; linarith
  conv_lhs => rw [hAq, ha01, ha02, ha12]

/-- Singular-edge collapse at coordinate `2`: every unit-diagonal symmetric $3 \times 3$ matrix
having `(s, 1 - s, 1)` ($0 < s < 1$) as a null vector equals `unitDiagSymm3 1 (-1) (-1)`. -/
theorem singular_edge_collapse_coord2 {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hSymm : A.IsSymm) (hdiag : ∀ i, A i i = 1) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hnull : A *ᵥ (fun | 0 => s | 1 => 1 - s | 2 => 1) = 0) :
    A = unitDiagSymm3 1 (-1) (-1) := by
  have hAq : A = unitDiagSymm3 (A 0 1) (A 0 2) (A 1 2) := eq_unitDiagSymm3 hSymm hdiag
  rw [hAq, unitDiagSymm3_mulVec] at hnull
  have hr0 : s + A 0 1 * (1 - s) + A 0 2 = 0 := by simpa using congrFun hnull 0
  have hr1 : A 0 1 * s + (1 - s) + A 1 2 = 0 := by simpa using congrFun hnull 1
  have hr2 : A 0 2 * s + A 1 2 * (1 - s) + 1 = 0 := by simpa using congrFun hnull 2
  have hs_ne : 1 - s ≠ 0 := (sub_pos.2 hs1).ne'
  have hc : 2 * (A 0 1 - 1) * s * (1 - s) = 0 := by
    linear_combination s * hr0 + (1 - s) * hr1 - hr2
  have hc' : 2 * (A 0 1 - 1) = 0 :=
    (mul_eq_zero.1 ((mul_eq_zero.1 hc).resolve_right hs_ne)).resolve_right hs0.ne'
  have ha01 : A 0 1 = 1 := by linarith
  have ha02 : A 0 2 = -1 := by rw [ha01] at hr0; linarith
  have ha12 : A 1 2 = -1 := by rw [ha01] at hr1; linarith
  conv_lhs => rw [hAq, ha01, ha02, ha12]

/-! ### Denominators, bounds, and identities for `coordWeight3` and `boundaryParam3` -/

/-- Every factor `1 - t i * t j` (`i ≠ j`) is strictly positive on `stdSimplex3`. -/
theorem one_sub_mul_pos_of_mem_stdSimplex3 {t : Fin 3 → ℝ} (ht : t ∈ stdSimplex3)
    {i j : Fin 3} (hij : i ≠ j) :
    0 < 1 - t i * t j := by
  obtain ⟨ht_nn, ht_sum⟩ := mem_stdSimplex3_iff.1 ht
  have hsum_ij : t i + t j ≤ 1 := by
    have := Finset.add_sum_erase (s := Finset.univ) t (Finset.mem_univ i)
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩
    have := Finset.single_le_sum (fun k _ ↦ ht_nn k) hj_mem
    linarith
  nlinarith [sq_nonneg (t j - 1 / 2), mul_nonneg (ht_nn j) (by linarith : 0 ≤ 1 - t i - t j)]

/-- Every `coordWeight3 t i j` is nonnegative on `stdSimplex3`. -/
theorem coordWeight3_nonneg {t : Fin 3 → ℝ} (ht : t ∈ stdSimplex3) (i j : Fin 3) :
    0 ≤ coordWeight3 t i j := by
  obtain ⟨ht_nn, _⟩ := mem_stdSimplex3_iff.1 ht
  have h01 := one_sub_mul_pos_of_mem_stdSimplex3 ht (by decide : (0 : Fin 3) ≠ 1)
  have h02 := one_sub_mul_pos_of_mem_stdSimplex3 ht (by decide : (0 : Fin 3) ≠ 2)
  have h12 := one_sub_mul_pos_of_mem_stdSimplex3 ht (by decide : (1 : Fin 3) ≠ 2)
  match i, j with
  | 0, 0 | 1, 1 | 2, 2 => simp
  | 0, 1 | 1, 0 =>
    simp only [coordWeight3_zero_one, coordWeight3_one_zero]
    exact div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith [ht_nn 0]))
      (by linarith [ht_nn 1])) (mul_pos h02 h12).le
  | 0, 2 | 2, 0 =>
    simp only [coordWeight3_zero_two, coordWeight3_two_zero]
    exact div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith [ht_nn 0]))
      (by linarith [ht_nn 2])) (mul_pos h01 h12).le
  | 1, 2 | 2, 1 =>
    simp only [coordWeight3_one_two, coordWeight3_two_one]
    exact div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith [ht_nn 1]))
      (by linarith [ht_nn 2])) (mul_pos h01 h02).le

/-- Every `coordWeight3 t i j` is bounded above by `1` on `stdSimplex3`. -/
theorem coordWeight3_le_one {t : Fin 3 → ℝ} (ht : t ∈ stdSimplex3) (i j : Fin 3) :
    coordWeight3 t i j ≤ 1 := by
  obtain ⟨ht_nn, ht_sum⟩ := mem_stdSimplex3_iff.1 ht
  rw [Fin.sum_univ_three] at ht_sum
  have h01 := one_sub_mul_pos_of_mem_stdSimplex3 ht (by decide : (0 : Fin 3) ≠ 1)
  have h02 := one_sub_mul_pos_of_mem_stdSimplex3 ht (by decide : (0 : Fin 3) ≠ 2)
  have h12 := one_sub_mul_pos_of_mem_stdSimplex3 ht (by decide : (1 : Fin 3) ≠ 2)
  match i, j with
  | 0, 0 | 1, 1 | 2, 2 => simp
  | 0, 1 | 1, 0 =>
    simp only [coordWeight3_zero_one, coordWeight3_one_zero]
    rw [div_le_one (mul_pos h02 h12)]
    have hid : (1 - t 0 * t 2) * (1 - t 1 * t 2) - t 2 ^ 2 * (1 + t 0) * (1 + t 1) =
        (1 - t 2) ^ 2 * (1 + t 2) := by
      linear_combination -(t 2 ^ 2 + t 2) * ht_sum
    nlinarith [mul_nonneg (sq_nonneg (1 - t 2)) (by linarith [ht_nn 2] : 0 ≤ 1 + t 2)]
  | 0, 2 | 2, 0 =>
    simp only [coordWeight3_zero_two, coordWeight3_two_zero]
    rw [div_le_one (mul_pos h01 h12)]
    have hid : (1 - t 0 * t 1) * (1 - t 1 * t 2) - t 1 ^ 2 * (1 + t 0) * (1 + t 2) =
        (1 - t 1) ^ 2 * (1 + t 1) := by
      linear_combination -(t 1 ^ 2 + t 1) * ht_sum
    nlinarith [mul_nonneg (sq_nonneg (1 - t 1)) (by linarith [ht_nn 1] : 0 ≤ 1 + t 1)]
  | 1, 2 | 2, 1 =>
    simp only [coordWeight3_one_two, coordWeight3_two_one]
    rw [div_le_one (mul_pos h01 h02)]
    have hid : (1 - t 0 * t 1) * (1 - t 0 * t 2) - t 0 ^ 2 * (1 + t 1) * (1 + t 2) =
        (1 - t 0) ^ 2 * (1 + t 0) := by
      linear_combination -(t 0 ^ 2 + t 0) * ht_sum
    nlinarith [mul_nonneg (sq_nonneg (1 - t 0)) (by linarith [ht_nn 0] : 0 ≤ 1 + t 0)]

/-- Exact rational identity for `boundaryParam3 t 0 1 + boundaryParam3 t 0 2 +
boundaryParam3 t 1 2 + 1` on `stdSimplex3`. -/
theorem sum_offDiag_boundaryParam3_add_one {t : Fin 3 → ℝ} (ht : t ∈ stdSimplex3) :
    boundaryParam3 t 0 1 + boundaryParam3 t 0 2 + boundaryParam3 t 1 2 + 1 =
      -4 * t 0 * t 1 * t 2 * (1 + t 0) * (1 + t 1) * (1 + t 2) /
        ((1 - t 0 * t 1) * (1 - t 0 * t 2) * (1 - t 1 * t 2)) := by
  have ht_sum := (mem_stdSimplex3_iff.1 ht).2
  rw [Fin.sum_univ_three] at ht_sum
  have h01 := (one_sub_mul_pos_of_mem_stdSimplex3 ht (by decide : (0 : Fin 3) ≠ 1)).ne'
  have h02 := (one_sub_mul_pos_of_mem_stdSimplex3 ht (by decide : (0 : Fin 3) ≠ 2)).ne'
  have h12 := (one_sub_mul_pos_of_mem_stdSimplex3 ht (by decide : (1 : Fin 3) ≠ 2)).ne'
  have d01 : (1 - t 0 * t 2) * (1 - t 1 * t 2) ≠ 0 := mul_ne_zero h02 h12
  have d02 : (1 - t 0 * t 1) * (1 - t 1 * t 2) ≠ 0 := mul_ne_zero h01 h12
  have d12 : (1 - t 0 * t 1) * (1 - t 0 * t 2) ≠ 0 := mul_ne_zero h01 h02
  have hc01 : ((1 - t 0 * t 2) * (1 - t 1 * t 2)) * coordWeight3 t 0 1 =
      t 2 ^ 2 * (1 + t 0) * (1 + t 1) := by
    rw [coordWeight3_zero_one, mul_div_cancel₀ _ d01]
  have hc02 : ((1 - t 0 * t 1) * (1 - t 1 * t 2)) * coordWeight3 t 0 2 =
      t 1 ^ 2 * (1 + t 0) * (1 + t 2) := by
    rw [coordWeight3_zero_two, mul_div_cancel₀ _ d02]
  have hc12 : ((1 - t 0 * t 1) * (1 - t 0 * t 2)) * coordWeight3 t 1 2 =
      t 0 ^ 2 * (1 + t 1) * (1 + t 2) := by
    rw [coordWeight3_one_two, mul_div_cancel₀ _ d12]
  have h2 : t 2 = 1 - t 0 - t 1 := by linarith
  rw [eq_div_iff (mul_ne_zero (mul_ne_zero h01 h02) h12)]
  simp only [boundaryParam3_apply_zero_one, boundaryParam3_apply_zero_two,
    boundaryParam3_apply_one_two]
  rw [h2] at hc01 hc02 hc12 ⊢
  linear_combination (2 * (1 - t 0 * t 1)) * hc01 +
    (2 * (1 - t 0 * (1 - t 0 - t 1))) * hc02 + (2 * (1 - t 1 * (1 - t 0 - t 1))) * hc12

/-- For every `t ∈ stdSimplex3`, the off-diagonal sum of `boundaryParam3 t` is at most `-1`. -/
theorem sum_offDiag_boundaryParam3_le_neg_one {t : Fin 3 → ℝ} (ht : t ∈ stdSimplex3) :
    boundaryParam3 t 0 1 + boundaryParam3 t 0 2 + boundaryParam3 t 1 2 ≤ -1 := by
  obtain ⟨ht_nn, _⟩ := mem_stdSimplex3_iff.1 ht
  have h01 := one_sub_mul_pos_of_mem_stdSimplex3 ht (by decide : (0 : Fin 3) ≠ 1)
  have h02 := one_sub_mul_pos_of_mem_stdSimplex3 ht (by decide : (0 : Fin 3) ≠ 2)
  have h12 := one_sub_mul_pos_of_mem_stdSimplex3 ht (by decide : (1 : Fin 3) ≠ 2)
  have hid := sum_offDiag_boundaryParam3_add_one ht
  have hnum : -4 * t 0 * t 1 * t 2 * (1 + t 0) * (1 + t 1) * (1 + t 2) ≤ 0 := by
    have hpos : 0 ≤ 4 * t 0 * t 1 * t 2 * (1 + t 0) * (1 + t 1) * (1 + t 2) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
        (ht_nn 0)) (ht_nn 1)) (ht_nn 2)) (by linarith [ht_nn 0])) (by linarith [ht_nn 1]))
        (by linarith [ht_nn 2])
    linarith
  have hden : 0 < (1 - t 0 * t 1) * (1 - t 0 * t 2) * (1 - t 1 * t 2) :=
    mul_pos (mul_pos h01 h02) h12
  have hdiv : -4 * t 0 * t 1 * t 2 * (1 + t 0) * (1 + t 1) * (1 + t 2) /
      ((1 - t 0 * t 1) * (1 - t 0 * t 2) * (1 - t 1 * t 2)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hnum hden.le
  linarith

/-- On `stdSimplex3`, `boundaryParam3 t` has off-diagonal sum strictly less than `-1` if and only
if `t ∈ intrinsicInterior ℝ stdSimplex3`. -/
theorem sum_offDiag_boundaryParam3_lt_neg_one_iff {t : Fin 3 → ℝ} (ht : t ∈ stdSimplex3) :
    boundaryParam3 t 0 1 + boundaryParam3 t 0 2 + boundaryParam3 t 1 2 < -1 ↔
      t ∈ intrinsicInterior ℝ stdSimplex3 := by
  obtain ⟨ht_nn, ht_sum⟩ := mem_stdSimplex3_iff.1 ht
  have h01 := one_sub_mul_pos_of_mem_stdSimplex3 ht (by decide : (0 : Fin 3) ≠ 1)
  have h02 := one_sub_mul_pos_of_mem_stdSimplex3 ht (by decide : (0 : Fin 3) ≠ 2)
  have h12 := one_sub_mul_pos_of_mem_stdSimplex3 ht (by decide : (1 : Fin 3) ≠ 2)
  have hden : 0 < (1 - t 0 * t 1) * (1 - t 0 * t 2) * (1 - t 1 * t 2) :=
    mul_pos (mul_pos h01 h02) h12
  have hid := sum_offDiag_boundaryParam3_add_one ht
  rw [mem_intrinsicInterior_stdSimplex3_iff]
  constructor
  · intro hlt
    have ht_pos : ∀ i : Fin 3, 0 < t i := fun i ↦ by
      refine lt_of_le_of_ne (ht_nn i) (Ne.symm fun hi0 ↦ ?_)
      have hzero : t 0 * t 1 * t 2 = 0 := by
        match i with | 0 | 1 | 2 => simp [hi0]
      have hnum0 : -4 * t 0 * t 1 * t 2 * (1 + t 0) * (1 + t 1) * (1 + t 2) = 0 := by
        calc -4 * t 0 * t 1 * t 2 * (1 + t 0) * (1 + t 1) * (1 + t 2)
            = -4 * (t 0 * t 1 * t 2) * (1 + t 0) * (1 + t 1) * (1 + t 2) := by ring
          _ = 0 := by rw [hzero]; ring
      rw [hnum0, zero_div] at hid
      linarith
    exact ⟨ht_pos, ht_sum⟩
  · rintro ⟨ht_pos, _⟩
    have hnum_neg : -4 * t 0 * t 1 * t 2 * (1 + t 0) * (1 + t 1) * (1 + t 2) < 0 := by
      have hpos : 0 < 4 * t 0 * t 1 * t 2 * (1 + t 0) * (1 + t 1) * (1 + t 2) :=
        mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) (ht_pos 0))
          (ht_pos 1)) (ht_pos 2)) (by linarith [ht_pos 0])) (by linarith [ht_pos 1]))
          (by linarith [ht_pos 2])
      linarith
    have hdiv_neg := div_neg_of_neg_of_pos hnum_neg hden
    linarith

/-! ### Relation to `coordChange3Symm` and interior bijectivity -/

/-- On `intrinsicInterior ℝ stdSimplex3`, `boundaryParam3 t` equals
`nullVecToMatrix3 (coordChange3Symm t)`. -/
theorem boundaryParam3_eq_nullVecToMatrix3_coordChange3Symm {t : Fin 3 → ℝ}
    (ht : t ∈ intrinsicInterior ℝ stdSimplex3) :
    boundaryParam3 t = nullVecToMatrix3 (coordChange3Symm t) := by
  obtain ⟨ht_pos, ht_sum⟩ := mem_intrinsicInterior_stdSimplex3_iff.1 ht
  rw [Fin.sum_univ_three] at ht_sum
  have ht_mem : t ∈ stdSimplex3 :=
    mem_stdSimplex3_iff.2 ⟨fun i ↦ (ht_pos i).le, by simpa [Fin.sum_univ_three] using ht_sum⟩
  have ht01 : 0 < 1 - t 0 := by linarith [ht_pos 1, ht_pos 2]
  have ht11 : 0 < 1 - t 1 := by linarith [ht_pos 0, ht_pos 2]
  have ht21 : 0 < 1 - t 2 := by linarith [ht_pos 0, ht_pos 1]
  have h101 : 0 < 1 - t 0 * t 1 :=
    one_sub_mul_pos_of_mem_stdSimplex3 ht_mem (by decide : (0 : Fin 3) ≠ 1)
  have h102 : 0 < 1 - t 0 * t 2 :=
    one_sub_mul_pos_of_mem_stdSimplex3 ht_mem (by decide : (0 : Fin 3) ≠ 2)
  have h112 : 0 < 1 - t 1 * t 2 :=
    one_sub_mul_pos_of_mem_stdSimplex3 ht_mem (by decide : (1 : Fin 3) ≠ 2)
  let D : ℝ := (1 - t 0) * (1 - t 1) * (1 - t 2)
  have hD_pos : 0 < D := mul_pos (mul_pos ht01 ht11) ht21
  let q : Fin 3 → ℝ := fun i ↦ match i with
    | 0 => t 0 * (1 - t 0) * (1 - t 1 * t 2)
    | 1 => t 1 * (1 - t 1) * (1 - t 0 * t 2)
    | 2 => t 2 * (1 - t 2) * (1 - t 0 * t 1)
  have hq_eq : D • coordChange3Symm t = q := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, D]
    match i with
    | 0 =>
      simp only [coordChange3Symm_zero, q]
      field_simp [ht11.ne', ht21.ne']
    | 1 =>
      simp only [coordChange3Symm_one, q]
      field_simp [ht01.ne', ht21.ne']
    | 2 =>
      simp only [coordChange3Symm_two, q]
      field_simp [ht01.ne', ht11.ne']
  rw [← nullVecToMatrix3_smul hD_pos.ne', hq_eq, boundaryParam3_def, nullVecToMatrix3_def]
  have hq0_pos : 0 < q 0 := mul_pos (mul_pos (ht_pos 0) ht01) h112
  have hq1_pos : 0 < q 1 := mul_pos (mul_pos (ht_pos 1) ht11) h102
  have hq2_pos : 0 < q 2 := mul_pos (mul_pos (ht_pos 2) ht21) h101
  have h2 : t 2 = 1 - t 0 - t 1 := by linarith
  congr 1
  · rw [coordWeight3_zero_one, mul_div_assoc',
      div_sub_one (mul_pos h102 h112).ne',
      div_eq_div_iff (mul_pos h102 h112).ne' (by positivity)]
    simp only [q]
    rw [h2]; ring
  · rw [coordWeight3_zero_two, mul_div_assoc',
      div_sub_one (mul_pos h101 h112).ne',
      div_eq_div_iff (mul_pos h101 h112).ne' (by positivity)]
    simp only [q]
    rw [h2]; ring
  · rw [coordWeight3_one_two, mul_div_assoc',
      div_sub_one (mul_pos h101 h102).ne',
      div_eq_div_iff (mul_pos h101 h102).ne' (by positivity)]
    simp only [q]
    rw [h2]; ring

/-- Composing `nullVecToMatrix3` directly with `coordChange3` on `intrinsicInterior ℝ stdSimplex3`
reverses the simplex coordinates `0` and `2` of `boundaryParam3`:
`boundaryParam3 (t ∘ Fin.rev) = nullVecToMatrix3 (coordChange3 t)`. -/
theorem boundaryParam3_comp_rev_eq_nullVecToMatrix3_coordChange3 {t : Fin 3 → ℝ}
    (ht : t ∈ intrinsicInterior ℝ stdSimplex3) :
    boundaryParam3 (t ∘ Fin.rev) = nullVecToMatrix3 (coordChange3 t) := by
  obtain ⟨ht_pos, ht_sum⟩ := mem_intrinsicInterior_stdSimplex3_iff.1 ht
  have hrev : t ∘ Fin.rev ∈ intrinsicInterior ℝ stdSimplex3 := by
    refine mem_intrinsicInterior_stdSimplex3_iff.2 ⟨fun i ↦ ht_pos (Fin.rev i), ?_⟩
    rw [Fin.sum_univ_three] at ht_sum ⊢
    change t 2 + t 1 + t 0 = 1
    linarith
  rw [coordChange3_eq_coordChange3Symm_comp_rev,
    boundaryParam3_eq_nullVecToMatrix3_coordChange3Symm hrev]

/-- At the interior point `t = (1/2, 1/4, 1/4) ∈ intrinsicInterior ℝ stdSimplex3`, the unreversed
composition `nullVecToMatrix3 (coordChange3 t)` differs from `boundaryParam3 t` at entry `(0, 1)`
(`1 / 49 ≠ -5 / 7`). -/
theorem nullVecToMatrix3_coordChange3_ne_boundaryParam3 :
    let t : Fin 3 → ℝ := fun | 0 => 1 / 2 | 1 => 1 / 4 | 2 => 1 / 4
    t ∈ intrinsicInterior ℝ stdSimplex3 ∧
      nullVecToMatrix3 (coordChange3 t) ≠ boundaryParam3 t := by
  let t : Fin 3 → ℝ := fun | 0 => 1 / 2 | 1 => 1 / 4 | 2 => 1 / 4
  have ht : t ∈ intrinsicInterior ℝ stdSimplex3 :=
    mem_intrinsicInterior_stdSimplex3_iff.2
      ⟨fun i ↦ by fin_cases i <;> norm_num [t],
        by rw [Fin.sum_univ_three]; norm_num [t]⟩
  refine ⟨ht, fun hEq ↦ ?_⟩
  have h01 := congrFun (congrFun hEq 0) 1
  simp only [nullVecToMatrix3_apply_zero_one, coordChange3_zero, coordChange3_one,
    coordChange3_two, boundaryParam3_apply_zero_one, coordWeight3_zero_one] at h01
  norm_num at h01

/-- The map `boundaryParam3` maps `intrinsicInterior ℝ stdSimplex3` bijectively onto
`curvedBoundaryOpen3`. -/
theorem boundaryParam3_bijOn_interior :
    Set.BijOn boundaryParam3 (intrinsicInterior ℝ stdSimplex3) curvedBoundaryOpen3 :=
  (nullVecToMatrix3_bijOn.comp coordChange3Symm_bijective).congr fun _ ht ↦
    (boundaryParam3_eq_nullVecToMatrix3_coordChange3Symm ht).symm

/-! ### Edge rational function and Theorem 2 (`paper.tex:650-678`) -/

/-- The rational edge parametrization function $h(s) = \frac{(2s-1)(s^2-s-1)}{s^2-s+1}$
mapping $[0, 1]$ bijectively onto $[-1, 1]$. -/
noncomputable def edgeRatio3 (s : ℝ) : ℝ :=
  (2 * s - 1) * (s ^ 2 - s - 1) / (s ^ 2 - s + 1)

/-- Definitional formula for `edgeRatio3`. -/
theorem edgeRatio3_def (s : ℝ) :
    edgeRatio3 s = (2 * s - 1) * (s ^ 2 - s - 1) / (s ^ 2 - s + 1) := by rfl

private lemma edge_denom_pos (s : ℝ) : 0 < s ^ 2 - s + 1 := by
  nlinarith [sq_nonneg (s - 1 / 2)]

/-- `edgeRatio3` is strictly antitone on `[0, 1]`. -/
theorem edgeRatio3_strictAntiOn : StrictAntiOn edgeRatio3 (Set.Icc (0 : ℝ) 1) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  have hd₁ := edge_denom_pos s₁
  have hd₂ := edge_denom_pos s₂
  rw [edgeRatio3_def, edgeRatio3_def, div_lt_div_iff₀ hd₂ hd₁]
  have hdiff : (2 * s₁ - 1) * (s₁ ^ 2 - s₁ - 1) * (s₂ ^ 2 - s₂ + 1) -
      (2 * s₂ - 1) * (s₂ ^ 2 - s₂ - 1) * (s₁ ^ 2 - s₁ + 1) =
      2 * (s₂ - s₁) * (s₁ * (1 - s₁) * (s₂ ^ 2 - s₂ + 1) +
        s₂ * (1 - s₂) * (s₁ ^ 2 - s₁ + 1) +
        s₁ * (1 - s₂) + s₂ * (1 - s₁) + s₁ * s₂ * (1 - s₁) * (1 - s₂)) := by
    ring
  have hq : 0 < s₁ * (1 - s₁) * (s₂ ^ 2 - s₂ + 1) + s₂ * (1 - s₂) * (s₁ ^ 2 - s₁ + 1) +
      s₁ * (1 - s₂) + s₂ * (1 - s₁) + s₁ * s₂ * (1 - s₁) * (1 - s₂) := by
    have h1 : 0 ≤ s₁ * (1 - s₁) * (s₂ ^ 2 - s₂ + 1) :=
      mul_nonneg (mul_nonneg hs₁.1 (sub_nonneg.2 hs₁.2)) hd₂.le
    have h2 : 0 ≤ s₂ * (1 - s₂) * (s₁ ^ 2 - s₁ + 1) :=
      mul_nonneg (mul_nonneg hs₂.1 (sub_nonneg.2 hs₂.2)) hd₁.le
    have h3 : 0 ≤ s₁ * (1 - s₂) := mul_nonneg hs₁.1 (sub_nonneg.2 hs₂.2)
    have h4 : 0 < s₂ * (1 - s₁) := mul_pos (by linarith [hs₁.1]) (by linarith [hs₂.2])
    have h5 : 0 ≤ s₁ * s₂ * (1 - s₁) * (1 - s₂) :=
      mul_nonneg (mul_nonneg (mul_nonneg hs₁.1 hs₂.1) (sub_nonneg.2 hs₁.2)) (sub_nonneg.2 hs₂.2)
    linarith
  have hpos := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) (sub_pos.2 hlt)) hq
  linarith

/-- `edgeRatio3` maps `[0, 1]` bijectively onto `[-1, 1]`. -/
theorem edgeRatio3_bijOn : Set.BijOn edgeRatio3 (Set.Icc (0 : ℝ) 1) (Set.Icc (-1 : ℝ) 1) := by
  have h0 : edgeRatio3 0 = 1 := by rw [edgeRatio3_def]; norm_num
  have h1 : edgeRatio3 1 = -1 := by rw [edgeRatio3_def]; norm_num
  have hmaps : Set.MapsTo edgeRatio3 (Set.Icc (0 : ℝ) 1) (Set.Icc (-1 : ℝ) 1) := fun s hs ↦ by
    have hle := edgeRatio3_strictAntiOn.antitoneOn hs ⟨zero_le_one, le_rfl⟩ hs.2
    have hge := edgeRatio3_strictAntiOn.antitoneOn ⟨le_rfl, zero_le_one⟩ hs hs.1
    rw [h1] at hle
    rw [h0] at hge
    exact ⟨hle, hge⟩
  refine ⟨hmaps, edgeRatio3_strictAntiOn.injOn, fun y hy ↦ ?_⟩
  have hcont : ContinuousOn edgeRatio3 (Set.Icc (0 : ℝ) 1) := by
    refine Continuous.continuousOn ?_
    rw [show edgeRatio3 = fun s ↦ (2 * s - 1) * (s ^ 2 - s - 1) / (s ^ 2 - s + 1) from
      funext edgeRatio3_def]
    refine Continuous.div (by fun_prop) (by fun_prop) fun s ↦ (edge_denom_pos s).ne'
  exact intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hcont
    ⟨by rw [h1]; exact hy.1, by rw [h0]; exact hy.2⟩

private lemma edge_entry_eq {n d s : ℝ} (hs : d = s ^ 2 - s + 1) (hden : s ^ 2 - s + 1 ≠ 0)
    (hid : 2 * n - (s ^ 2 - s + 1) = (2 * s - 1) * (s ^ 2 - s - 1)) :
    2 * (n / d) - 1 = edgeRatio3 s := by
  rw [hs, edgeRatio3_def, mul_div_assoc', div_sub_one hden, hid]

private lemma edge_entry_neg_eq {n d s : ℝ} (hs : d = s ^ 2 - s + 1) (hden : s ^ 2 - s + 1 ≠ 0)
    (hid : 2 * n - (s ^ 2 - s + 1) = -((2 * s - 1) * (s ^ 2 - s - 1))) :
    2 * (n / d) - 1 = -edgeRatio3 s := by
  rw [hs, edgeRatio3_def, mul_div_assoc', div_sub_one hden, hid, neg_div]

private lemma boundaryParam3_edge01 {s : ℝ} :
    boundaryParam3 (fun | 0 => s | 1 => 1 - s | 2 => 0) =
      unitDiagSymm3 (-1) (edgeRatio3 s) (-edgeRatio3 s) := by
  have hden : s ^ 2 - s + 1 ≠ 0 := (edge_denom_pos s).ne'
  rw [boundaryParam3_def]
  congr 1
  · simp [coordWeight3_zero_one]
  · simp only [coordWeight3_zero_two]
    exact edge_entry_eq (by ring) hden (by ring)
  · simp only [coordWeight3_one_two]
    exact edge_entry_neg_eq (by ring) hden (by ring)

private lemma boundaryParam3_edge02 {s : ℝ} :
    boundaryParam3 (fun | 0 => s | 1 => 0 | 2 => 1 - s) =
      unitDiagSymm3 (edgeRatio3 s) (-1) (-edgeRatio3 s) := by
  have hden : s ^ 2 - s + 1 ≠ 0 := (edge_denom_pos s).ne'
  rw [boundaryParam3_def]
  congr 1
  · simp only [coordWeight3_zero_one]
    exact edge_entry_eq (by ring) hden (by ring)
  · simp [coordWeight3_zero_two]
  · simp only [coordWeight3_one_two]
    exact edge_entry_neg_eq (by ring) hden (by ring)

private lemma boundaryParam3_edge12 {s : ℝ} :
    boundaryParam3 (fun | 0 => 0 | 1 => s | 2 => 1 - s) =
      unitDiagSymm3 (edgeRatio3 s) (-edgeRatio3 s) (-1) := by
  have hden : s ^ 2 - s + 1 ≠ 0 := (edge_denom_pos s).ne'
  rw [boundaryParam3_def]
  congr 1
  · simp only [coordWeight3_zero_one]
    exact edge_entry_eq (by ring) hden (by ring)
  · simp only [coordWeight3_zero_two]
    exact edge_entry_neg_eq (by ring) hden (by ring)
  · simp [coordWeight3_one_two]

private lemma unitDiagSymm3_edge01_mem {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    unitDiagSymm3 (-1) x (-x) ∈ curvedBoundary3 := by
  have hcop : IsCopositive (unitDiagSymm3 (-1) x (-x)) :=
    (isCopositive_unitDiagSymm3_neg_one_iff x (-x)).2
      ⟨hx.1, by linarith [hx.2], by linarith⟩
  have hmem : unitDiagSymm3 (-1) x (-x) ∈ unitDiagCopositiveMatrices3 :=
    mem_unitDiagCopositiveMatrices3_iff.2 ⟨hcop, fun i ↦ unitDiagSymm3_diag _ _ _ i⟩
  let y : Fin 3 → ℝ := fun | 0 => 1 | 1 => 1 | 2 => 0
  have hfront : unitDiagSymm3 (-1) x (-x) ∈ intrinsicFrontier ℝ unitDiagCopositiveMatrices3 := by
    refine mem_intrinsicFrontier_unitDiagCopositiveMatrices3_iff.2 ⟨hmem, y, ?_, ?_, ?_⟩
    · intro h0; have := congrFun h0 0; norm_num [y] at this
    · intro i; match i with | 0 | 1 | 2 => norm_num [y]
    · rw [unitDiagSymm3_def, dotProduct_symmMatrix3_mulVec]
      change 1 * 1 ^ 2 + 1 * 1 ^ 2 + 1 * 0 ^ 2 + 2 * (-1) * 1 * 1 + 2 * x * 1 * 0 +
        2 * (-x) * 1 * 0 = 0
      ring
  exact mem_curvedBoundary3_iff.2 ⟨hfront, by simp⟩

private lemma unitDiagSymm3_edge02_mem {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    unitDiagSymm3 x (-1) (-x) ∈ curvedBoundary3 := by
  have hcop : IsCopositive (unitDiagSymm3 x (-1) (-x)) :=
    (isCopositive_unitDiagSymm3_neg_one_mid_iff x (-x)).2
      ⟨hx.1, by linarith [hx.2], by linarith⟩
  have hmem : unitDiagSymm3 x (-1) (-x) ∈ unitDiagCopositiveMatrices3 :=
    mem_unitDiagCopositiveMatrices3_iff.2 ⟨hcop, fun i ↦ unitDiagSymm3_diag _ _ _ i⟩
  let y : Fin 3 → ℝ := fun | 0 => 1 | 1 => 0 | 2 => 1
  have hfront : unitDiagSymm3 x (-1) (-x) ∈ intrinsicFrontier ℝ unitDiagCopositiveMatrices3 := by
    refine mem_intrinsicFrontier_unitDiagCopositiveMatrices3_iff.2 ⟨hmem, y, ?_, ?_, ?_⟩
    · intro h0; have := congrFun h0 0; norm_num [y] at this
    · intro i; match i with | 0 | 1 | 2 => norm_num [y]
    · rw [unitDiagSymm3_def, dotProduct_symmMatrix3_mulVec]
      change 1 * 1 ^ 2 + 1 * 0 ^ 2 + 1 * 1 ^ 2 + 2 * x * 1 * 0 + 2 * (-1) * 1 * 1 +
        2 * (-x) * 0 * 1 = 0
      ring
  exact mem_curvedBoundary3_iff.2 ⟨hfront, by simp⟩

private lemma stdSimplex3_edge01_mem {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (fun | 0 => s | 1 => 1 - s | 2 => (0 : ℝ)) ∈ stdSimplex3 :=
  mem_stdSimplex3_iff.2
    ⟨fun i ↦ by
      match i with | 0 => exact hs.1 | 1 => exact sub_nonneg.2 hs.2 | 2 => exact le_rfl,
      by rw [Fin.sum_univ_three]; dsimp; ring⟩

private lemma stdSimplex3_edge02_mem {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (fun | 0 => s | 1 => (0 : ℝ) | 2 => 1 - s) ∈ stdSimplex3 :=
  mem_stdSimplex3_iff.2
    ⟨fun i ↦ by
      match i with | 0 => exact hs.1 | 1 => exact le_rfl | 2 => exact sub_nonneg.2 hs.2,
      by rw [Fin.sum_univ_three]; dsimp; ring⟩

private lemma stdSimplex3_edge12_mem {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (fun | 0 => (0 : ℝ) | 1 => s | 2 => 1 - s) ∈ stdSimplex3 :=
  mem_stdSimplex3_iff.2
    ⟨fun i ↦ by
      match i with | 0 => exact le_rfl | 1 => exact hs.1 | 2 => exact sub_nonneg.2 hs.2,
      by rw [Fin.sum_univ_three]; dsimp; ring⟩

private lemma stdSimplex3_zero_cases {t : Fin 3 → ℝ} (ht : t ∈ stdSimplex3)
    (ht_nint : t ∉ intrinsicInterior ℝ stdSimplex3) :
    (∃ s ∈ Set.Icc (0 : ℝ) 1, t = fun | 0 => s | 1 => 1 - s | 2 => 0) ∨
      (∃ s ∈ Set.Icc (0 : ℝ) 1, t = fun | 0 => s | 1 => 0 | 2 => 1 - s) ∨
      (∃ s ∈ Set.Icc (0 : ℝ) 1, t = fun | 0 => 0 | 1 => s | 2 => 1 - s) := by
  obtain ⟨ht_nn, ht_sum⟩ := mem_stdSimplex3_iff.1 ht
  rw [Fin.sum_univ_three] at ht_sum
  have hnot : ¬ ∀ i, 0 < t i := fun hp ↦
    ht_nint (mem_intrinsicInterior_stdSimplex3_iff.2
      ⟨hp, by simpa [Fin.sum_univ_three] using ht_sum⟩)
  push Not at hnot
  obtain ⟨i, hi⟩ := hnot
  match i with
  | 0 =>
    have hi0 : t 0 = 0 := le_antisymm hi (ht_nn 0)
    refine Or.inr (Or.inr ⟨t 1, ⟨ht_nn 1, by linarith [ht_nn 2]⟩, funext fun j ↦ ?_⟩)
    match j with | 0 => exact hi0 | 1 => rfl | 2 => dsimp; linarith
  | 1 =>
    have hi0 : t 1 = 0 := le_antisymm hi (ht_nn 1)
    refine Or.inr (Or.inl ⟨t 0, ⟨ht_nn 0, by linarith [ht_nn 2]⟩, funext fun j ↦ ?_⟩)
    match j with | 0 => rfl | 1 => exact hi0 | 2 => dsimp; linarith
  | 2 =>
    have hi0 : t 2 = 0 := le_antisymm hi (ht_nn 2)
    refine Or.inl ⟨t 0, ⟨ht_nn 0, by linarith [ht_nn 1]⟩, funext fun j ↦ ?_⟩
    match j with | 0 => rfl | 1 => dsimp; linarith | 2 => exact hi0

/-- `boundaryParam3` maps `stdSimplex3` into `curvedBoundary3`. -/
theorem boundaryParam3_mapsTo : Set.MapsTo boundaryParam3 stdSimplex3 curvedBoundary3 := by
  intro t ht
  by_cases hint : t ∈ intrinsicInterior ℝ stdSimplex3
  · exact curvedBoundaryOpen3_subset_curvedBoundary3 (boundaryParam3_bijOn_interior.mapsTo hint)
  · rcases stdSimplex3_zero_cases ht hint with
      ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
    · rw [boundaryParam3_edge01]
      exact unitDiagSymm3_edge01_mem (edgeRatio3_bijOn.mapsTo hs)
    · rw [boundaryParam3_edge02]
      exact unitDiagSymm3_edge02_mem (edgeRatio3_bijOn.mapsTo hs)
    · rw [boundaryParam3_edge12]
      exact (singular_corner_mem_curvedBoundary3 (edgeRatio3_bijOn.mapsTo hs)).1

/-- `boundaryParam3` is injective on `stdSimplex3`. -/
theorem boundaryParam3_injOn : Set.InjOn boundaryParam3 stdSimplex3 := by
  intro t ht r hr htr
  by_cases hint_t : t ∈ intrinsicInterior ℝ stdSimplex3
  · by_cases hint_r : r ∈ intrinsicInterior ℝ stdSimplex3
    · exact boundaryParam3_bijOn_interior.injOn hint_t hint_r htr
    · exfalso
      have hlt := (sum_offDiag_boundaryParam3_lt_neg_one_iff ht).2 hint_t
      have hnlt : ¬ boundaryParam3 r 0 1 + boundaryParam3 r 0 2 + boundaryParam3 r 1 2 < -1 :=
        mt (sum_offDiag_boundaryParam3_lt_neg_one_iff hr).1 hint_r
      rw [htr] at hlt
      exact hnlt hlt
  · have hint_r : r ∉ intrinsicInterior ℝ stdSimplex3 := fun hri ↦ by
      have hlt := (sum_offDiag_boundaryParam3_lt_neg_one_iff hr).2 hri
      have hnlt : ¬ boundaryParam3 t 0 1 + boundaryParam3 t 0 2 + boundaryParam3 t 1 2 < -1 :=
        mt (sum_offDiag_boundaryParam3_lt_neg_one_iff ht).1 hint_t
      rw [← htr] at hlt
      exact hnlt hlt
    have he0 : edgeRatio3 0 = 1 := by rw [edgeRatio3_def]; norm_num
    have he1 : edgeRatio3 1 = -1 := by rw [edgeRatio3_def]; norm_num
    rcases stdSimplex3_zero_cases ht hint_t with
        ⟨s₁, hs₁, rfl⟩ | ⟨s₁, hs₁, rfl⟩ | ⟨s₁, hs₁, rfl⟩ <;>
      rcases stdSimplex3_zero_cases hr hint_r with
        ⟨s₂, hs₂, rfl⟩ | ⟨s₂, hs₂, rfl⟩ | ⟨s₂, hs₂, rfl⟩
    · rw [boundaryParam3_edge01, boundaryParam3_edge01] at htr
      have h02 := congrFun (congrFun htr 0) 2
      simp only [unitDiagSymm3_apply_zero_two] at h02
      rcases edgeRatio3_bijOn.injOn hs₁ hs₂ h02 with rfl
      rfl
    · rw [boundaryParam3_edge01, boundaryParam3_edge02] at htr
      have h01 := congrFun (congrFun htr 0) 1
      have h02 := congrFun (congrFun htr 0) 2
      simp only [unitDiagSymm3_apply_zero_one, unitDiagSymm3_apply_zero_two] at h01 h02
      have hs1 : s₁ = 1 := edgeRatio3_bijOn.injOn hs₁ ⟨zero_le_one, le_rfl⟩ (by linarith)
      have hs2 : s₂ = 1 := edgeRatio3_bijOn.injOn hs₂ ⟨zero_le_one, le_rfl⟩ (by linarith)
      subst hs1; subst hs2; ext i; fin_cases i <;> simp
    · rw [boundaryParam3_edge01, boundaryParam3_edge12] at htr
      have h01 := congrFun (congrFun htr 0) 1
      have h12 := congrFun (congrFun htr 1) 2
      simp only [unitDiagSymm3_apply_zero_one, unitDiagSymm3_apply_one_two] at h01 h12
      have hs1 : s₁ = 0 := edgeRatio3_bijOn.injOn hs₁ ⟨le_rfl, zero_le_one⟩ (by linarith)
      have hs2 : s₂ = 1 := edgeRatio3_bijOn.injOn hs₂ ⟨zero_le_one, le_rfl⟩ (by linarith)
      subst hs1; subst hs2; ext i; fin_cases i <;> simp
    · rw [boundaryParam3_edge02, boundaryParam3_edge01] at htr
      have h01 := congrFun (congrFun htr 0) 1
      have h02 := congrFun (congrFun htr 0) 2
      simp only [unitDiagSymm3_apply_zero_one, unitDiagSymm3_apply_zero_two] at h01 h02
      have hs1 : s₁ = 1 := edgeRatio3_bijOn.injOn hs₁ ⟨zero_le_one, le_rfl⟩ (by linarith)
      have hs2 : s₂ = 1 := edgeRatio3_bijOn.injOn hs₂ ⟨zero_le_one, le_rfl⟩ (by linarith)
      subst hs1; subst hs2; ext i; fin_cases i <;> simp
    · rw [boundaryParam3_edge02, boundaryParam3_edge02] at htr
      have h01 := congrFun (congrFun htr 0) 1
      simp only [unitDiagSymm3_apply_zero_one] at h01
      rcases edgeRatio3_bijOn.injOn hs₁ hs₂ h01 with rfl
      rfl
    · rw [boundaryParam3_edge02, boundaryParam3_edge12] at htr
      have h02 := congrFun (congrFun htr 0) 2
      have h12 := congrFun (congrFun htr 1) 2
      simp only [unitDiagSymm3_apply_zero_two, unitDiagSymm3_apply_one_two] at h02 h12
      have hs1 : s₁ = 0 := edgeRatio3_bijOn.injOn hs₁ ⟨le_rfl, zero_le_one⟩ (by linarith)
      have hs2 : s₂ = 0 := edgeRatio3_bijOn.injOn hs₂ ⟨le_rfl, zero_le_one⟩ (by linarith)
      subst hs1; subst hs2; ext i; fin_cases i <;> simp
    · rw [boundaryParam3_edge12, boundaryParam3_edge01] at htr
      have h01 := congrFun (congrFun htr 0) 1
      have h12 := congrFun (congrFun htr 1) 2
      simp only [unitDiagSymm3_apply_zero_one, unitDiagSymm3_apply_one_two] at h01 h12
      have hs1 : s₁ = 1 := edgeRatio3_bijOn.injOn hs₁ ⟨zero_le_one, le_rfl⟩ (by linarith)
      have hs2 : s₂ = 0 := edgeRatio3_bijOn.injOn hs₂ ⟨le_rfl, zero_le_one⟩ (by linarith)
      subst hs1; subst hs2; ext i; fin_cases i <;> simp
    · rw [boundaryParam3_edge12, boundaryParam3_edge02] at htr
      have h02 := congrFun (congrFun htr 0) 2
      have h12 := congrFun (congrFun htr 1) 2
      simp only [unitDiagSymm3_apply_zero_two, unitDiagSymm3_apply_one_two] at h02 h12
      have hs1 : s₁ = 0 := edgeRatio3_bijOn.injOn hs₁ ⟨le_rfl, zero_le_one⟩ (by linarith)
      have hs2 : s₂ = 0 := edgeRatio3_bijOn.injOn hs₂ ⟨le_rfl, zero_le_one⟩ (by linarith)
      subst hs1; subst hs2; ext i; fin_cases i <;> simp
    · rw [boundaryParam3_edge12, boundaryParam3_edge12] at htr
      have h01 := congrFun (congrFun htr 0) 1
      simp only [unitDiagSymm3_apply_zero_one] at h01
      rcases edgeRatio3_bijOn.injOn hs₁ hs₂ h01 with rfl
      rfl

/-- `boundaryParam3` surjects from `stdSimplex3` onto `curvedBoundary3`. -/
theorem boundaryParam3_surjOn : Set.SurjOn boundaryParam3 stdSimplex3 curvedBoundary3 := by
  intro A hA
  obtain ⟨hfront, hle⟩ := mem_curvedBoundary3_iff.1 hA
  rcases hle.eq_or_lt with hsum | hlt
  · obtain ⟨hA_mem, _, _, _⟩ := mem_intrinsicFrontier_unitDiagCopositiveMatrices3_iff.1 hfront
    obtain ⟨hA_cop, hA_diag⟩ := mem_unitDiagCopositiveMatrices3_iff.1 hA_mem
    have hmin := offDiag_ge_neg_one_of_mem_unitDiagCopositiveMatrices3 hA_mem
    have hAq : A = unitDiagSymm3 (A 0 1) (A 0 2) (A 1 2) :=
      eq_unitDiagSymm3 hA_cop.isSymm hA_diag
    rcases mem_curvedBoundary3_eq_neg_one_cases hA hsum with
      ⟨h12, hsum'⟩ | ⟨h02, hsum'⟩ | ⟨h01, hsum'⟩
    · have h01_icc : A 0 1 ∈ Set.Icc (-1 : ℝ) 1 := ⟨hmin.1, by linarith [hmin.2.1]⟩
      obtain ⟨s, hs, hs_eq⟩ := edgeRatio3_bijOn.surjOn h01_icc
      refine ⟨fun | 0 => 0 | 1 => s | 2 => 1 - s, stdSimplex3_edge12_mem hs, ?_⟩
      rw [boundaryParam3_edge12, hs_eq]
      conv_rhs => rw [hAq, h12, show A 0 2 = -A 0 1 by linarith]
    · have h01_icc : A 0 1 ∈ Set.Icc (-1 : ℝ) 1 := ⟨hmin.1, by linarith [hmin.2.2]⟩
      obtain ⟨s, hs, hs_eq⟩ := edgeRatio3_bijOn.surjOn h01_icc
      refine ⟨fun | 0 => s | 1 => 0 | 2 => 1 - s, stdSimplex3_edge02_mem hs, ?_⟩
      rw [boundaryParam3_edge02, hs_eq]
      conv_rhs => rw [hAq, h02, show A 1 2 = -A 0 1 by linarith]
    · have h02_icc : A 0 2 ∈ Set.Icc (-1 : ℝ) 1 := ⟨hmin.2.1, by linarith [hmin.2.2]⟩
      obtain ⟨s, hs, hs_eq⟩ := edgeRatio3_bijOn.surjOn h02_icc
      refine ⟨fun | 0 => s | 1 => 1 - s | 2 => 0, stdSimplex3_edge01_mem hs, ?_⟩
      rw [boundaryParam3_edge01, hs_eq]
      conv_rhs => rw [hAq, h01, show A 1 2 = -A 0 2 by linarith]
  · obtain ⟨t, ht, ht_eq⟩ :=
      boundaryParam3_bijOn_interior.surjOn (mem_curvedBoundaryOpen3_iff.2 ⟨hfront, hlt⟩)
    exact ⟨t, intrinsicInterior_subset ht, ht_eq⟩

/-- The desingularized parametrization `boundaryParam3` maps $\Delta_3$ bijectively onto
$\{A \in \partial\widehat{\mathcal{CF}}_3 : a_{12}+a_{13}+a_{23} \le -1\}$. -/
theorem boundaryParam3_bijective : Set.BijOn boundaryParam3 stdSimplex3 curvedBoundary3 :=
  ⟨boundaryParam3_mapsTo, boundaryParam3_injOn, boundaryParam3_surjOn⟩

end Papers.arxiv_2401_06023
