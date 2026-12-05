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

public import Papers.arxiv_2401_06023.ChangeOfCoords
public import Papers.arxiv_2401_06023.NullVectorCone

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parametrizing the Open Curved Boundary of $\widehat{\mathcal{CF}}_3$ (Section 3)

Pairwise-sum cone characterization and open curved-boundary parametrization from Section 3 of
Hoon Hong and Ezra Nance, *Almost Bijective Parametrization of $3 \times 3$ Copositive Matrices*
(`arXiv:2401.06023v1`, 2024-01-11):

* Cone membership characterizations `mem_pairwiseSumCone3_iff` and
  `mem_pairwiseSumCone3_diff_spans_iff`.
* Lemma 5 (`mem_unitDiagCopositiveMatrices3_iff_mem_pairwiseSumCone3`): copositivity of a
  unit-diagonal symmetric $3 \times 3$ matrix with positive null vector $p$ is equivalent to $p$
  lying in $\mathrm{cone}\{e_1+e_2, e_1+e_3, e_2+e_3\} \setminus
  (\mathrm{span}\{e_1+e_2\} \cup \mathrm{span}\{e_1+e_3\} \cup \mathrm{span}\{e_2+e_3\})$.
* Edge-line classification (`mem_curvedBoundary3_eq_neg_one_cases`) for $a_{12}+a_{13}+a_{23} = -1$.
* Theorem 1 (`boundaryParamOpen3_bijective`): bijectivity of `boundaryParamOpen3` from
  $\mathrm{int}(\Delta_3)$ onto `curvedBoundaryOpen3`, via `nullVecToMatrix3_bijOn` and
  `boundaryParamOpen3_eq_comp`.

## Main declarations

* `Papers.arxiv_2401_06023.mem_pairwiseSumCone3_iff`,
  `Papers.arxiv_2401_06023.mem_pairwiseSumCone3_diff_spans_iff`.
* `Papers.arxiv_2401_06023.mem_unitDiagCopositiveMatrices3_iff_mem_pairwiseSumCone3`.
* `Papers.arxiv_2401_06023.mem_curvedBoundary3_eq_neg_one_cases`.
* `Papers.arxiv_2401_06023.nullVecToMatrix3_bijOn`,
  `Papers.arxiv_2401_06023.boundaryParamOpen3_eq_comp`,
  `Papers.arxiv_2401_06023.boundaryParamOpen3_bijective`.

## Source correspondence

Read against `paper.tex` (`arXiv:2401.06023v1`, 2024-01-11):

* Section 3, Lemma 5 (`paper.tex:383-410`): `mem_pairwiseSumCone3_iff`,
  `mem_pairwiseSumCone3_diff_spans_iff`,
  `mem_unitDiagCopositiveMatrices3_iff_mem_pairwiseSumCone3`.
* Section 3, Theorem 1 (`paper.tex:438-484`): `nullVecToMatrix3_bijOn`,
  `boundaryParamOpen3_eq_comp`, `boundaryParamOpen3_bijective`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_06023

open scoped Matrix

/-! ### Pairwise-sum cone characterization and Lemma 5 (`paper.tex:383-410`) -/

/-- Triangle-inequality characterization of `pairwiseSumCone3`. -/
theorem mem_pairwiseSumCone3_iff {p : Fin 3 → ℝ} :
    p ∈ pairwiseSumCone3 ↔ p 0 ≤ p 1 + p 2 ∧ p 1 ≤ p 0 + p 2 ∧ p 2 ≤ p 0 + p 1 := by
  let C : PointedCone ℝ (Fin 3 → ℝ) := {
    carrier := {q | q 0 ≤ q 1 + q 2 ∧ q 1 ≤ q 0 + q 2 ∧ q 2 ≤ q 0 + q 1}
    zero_mem' := by simp
    add_mem' := fun {x y} hx hy ↦ ⟨by dsimp at *; linarith, by dsimp at *; linarith,
      by dsimp at *; linarith⟩
    smul_mem' := fun ⟨r, hr⟩ {x} hx ↦ ⟨by dsimp at *; nlinarith, by dsimp at *; nlinarith,
      by dsimp at *; nlinarith⟩ }
  constructor
  · intro hp
    have hle : pairwiseSumCone3 ≤ C := by
      rw [pairwiseSumCone3_def]
      refine Submodule.span_le.2 ?_
      rintro q ⟨i, rfl⟩
      match i with | 0 | 1 | 2 => simp [C]
    exact hle hp
  · rintro ⟨h0, h1, h2⟩
    let c₀ : ℝ := (-p 0 + p 1 + p 2) / 2
    let c₁ : ℝ := (p 0 - p 1 + p 2) / 2
    let c₂ : ℝ := (p 0 + p 1 - p 2) / 2
    have heq : p = c₀ • pairwiseSumBasis 0 + c₁ • pairwiseSumBasis 1 +
        c₂ • pairwiseSumBasis 2 := by
      ext i
      match i with | 0 | 1 | 2 => simp [c₀, c₁, c₂]; ring
    rw [heq]
    refine pairwiseSumCone3.add_mem (pairwiseSumCone3.add_mem
      (pairwiseSumCone3.smul_mem (by dsimp only [c₀]; linarith)
        (pairwiseSumCone3_def ▸ PointedCone.subset_hull (Set.mem_range_self 0)))
      (pairwiseSumCone3.smul_mem (by dsimp only [c₁]; linarith)
        (pairwiseSumCone3_def ▸ PointedCone.subset_hull (Set.mem_range_self 1))))
      (pairwiseSumCone3.smul_mem (by dsimp only [c₂]; linarith)
        (pairwiseSumCone3_def ▸ PointedCone.subset_hull (Set.mem_range_self 2)))

/-- Characterization of `pairwiseSumCone3 \ pairwiseSumConeBoundarySpans3`. -/
theorem mem_pairwiseSumCone3_diff_spans_iff {p : Fin 3 → ℝ} :
    p ∈ (pairwiseSumCone3 : Set (Fin 3 → ℝ)) \ pairwiseSumConeBoundarySpans3 ↔
      (∀ i, 0 < p i) ∧ p 0 ≤ p 1 + p 2 ∧ p 1 ≤ p 0 + p 2 ∧ p 2 ≤ p 0 + p 1 := by
  constructor
  · rintro ⟨hp_cone, hp_nspan⟩
    obtain ⟨h0, h1, h2⟩ := mem_pairwiseSumCone3_iff.1 hp_cone
    have hp_nn : ∀ i, 0 ≤ p i := fun i ↦ by
      match i with
      | 0 => linarith
      | 1 => linarith
      | 2 => linarith
    refine ⟨fun i ↦ lt_of_le_of_ne (hp_nn i) (Ne.symm fun hi0 ↦ hp_nspan ?_), h0, h1, h2⟩
    rw [mem_pairwiseSumConeBoundarySpans3_iff]
    refine ⟨i, Submodule.mem_span_singleton.2 ?_⟩
    match i with
    | 0 =>
      have hp12 : p 1 = p 2 := by linarith
      refine ⟨p 1, funext fun j ↦ ?_⟩
      match j with
      | 0 => simp [hi0]
      | 1 => simp
      | 2 => simp [hp12]
    | 1 =>
      have hp02 : p 0 = p 2 := by linarith
      refine ⟨p 0, funext fun j ↦ ?_⟩
      match j with
      | 0 => simp
      | 1 => simp [hi0]
      | 2 => simp [hp02]
    | 2 =>
      have hp01 : p 0 = p 1 := by linarith
      refine ⟨p 0, funext fun j ↦ ?_⟩
      match j with
      | 0 => simp
      | 1 => simp [hp01]
      | 2 => simp [hi0]
  · rintro ⟨hp_pos, h0, h1, h2⟩
    refine ⟨mem_pairwiseSumCone3_iff.2 ⟨h0, h1, h2⟩, ?_⟩
    rw [mem_pairwiseSumConeBoundarySpans3_iff]
    rintro ⟨i, hi⟩
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hi
    have hri := congrFun hr i
    simp only [Pi.smul_apply, smul_eq_mul, pairwiseSumBasis_apply, ↓reduceIte, mul_zero] at hri
    linarith [hp_pos i]

/-- Let $A$ be a $3 \times 3$ real symmetric matrix with $1$'s along the diagonal and
$p \in \mathbb{R}^3_{>0}$ satisfy $A p = 0$. Then $A \in \widehat{\mathcal{CF}}_3$ if and only if
$p \in \mathrm{cone}\{e_1+e_2, e_1+e_3, e_2+e_3\} \setminus
(\mathrm{span}\{e_1+e_2\} \cup \mathrm{span}\{e_1+e_3\} \cup \mathrm{span}\{e_2+e_3\})$. -/
theorem mem_unitDiagCopositiveMatrices3_iff_mem_pairwiseSumCone3
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hSymm : A.IsSymm) (hdiag : ∀ i, A i i = 1)
    {p : Fin 3 → ℝ} (hp_pos : ∀ i, 0 < p i) (hp_zero : A *ᵥ p = 0) :
    A ∈ unitDiagCopositiveMatrices3 ↔
      p ∈ (pairwiseSumCone3 : Set (Fin 3 → ℝ)) \ pairwiseSumConeBoundarySpans3 := by
  have hp_ne : ∀ i, p i ≠ 0 := fun i ↦ (hp_pos i).ne'
  have hAq : A = nullVecToMatrix3 p :=
    (mulVec_eq_zero_iff_eq_nullVecToMatrix3 hp_pos hSymm hdiag).1 hp_zero
  rw [mem_unitDiagCopositiveMatrices3_iff,
    isCopositive_iff_posSemidef_of_pos_mulVec_zero hSymm hp_pos hp_zero,
    eq_unitDiagSymm3 hSymm hdiag, posSemidef_unitDiagSymm3_iff]
  have hdetA : (nullVecToMatrix3 p).det = 0 := det_nullVecToMatrix3 hp_ne
  rw [nullVecToMatrix3_def, det_unitDiagSymm3] at hdetA
  have ha01 : A 0 1 = nullVecToMatrix3 p 0 1 := by rw [hAq]
  have ha02 : A 0 2 = nullVecToMatrix3 p 0 2 := by rw [hAq]
  have ha12 : A 1 2 = nullVecToMatrix3 p 1 2 := by rw [hAq]
  have hdet0 : 1 + 2 * A 0 1 * A 0 2 * A 1 2 - A 0 1 ^ 2 - A 0 2 ^ 2 - A 1 2 ^ 2 = 0 := by
    rw [ha01, ha02, ha12]
    simpa using hdetA
  have hsum_p : 0 < p 0 + p 1 + p 2 := by linarith [hp_pos 0, hp_pos 1, hp_pos 2]
  have hm01 := minor01_nullVecToMatrix3 (hp_ne 0) (hp_ne 1)
  have hm02 := minor02_nullVecToMatrix3 (hp_ne 0) (hp_ne 2)
  have hm12 := minor12_nullVecToMatrix3 (hp_ne 1) (hp_ne 2)
  have htri_iff :
      (p 0 - p 1 + p 2) * (p 0 + p 1 - p 2) * (p 0 - p 1 - p 2) ≤ 0 ↔
        p 0 ≤ p 1 + p 2 ∧ p 1 ≤ p 0 + p 2 ∧ p 2 ≤ p 0 + p 1 := by
    constructor
    · intro hprod
      have h0 : p 0 ≤ p 1 + p 2 := by
        by_contra hgt
        push Not at hgt
        have hf1 : 0 < p 0 - p 1 - p 2 := by linarith
        have hf2 : 0 < p 0 - p 1 + p 2 := by linarith [hp_pos 2]
        have hf3 : 0 < p 0 + p 1 - p 2 := by linarith [hp_pos 1]
        linarith [mul_pos (mul_pos hf2 hf3) hf1]
      have h1 : p 1 ≤ p 0 + p 2 := by
        by_contra hgt
        push Not at hgt
        have hf1 : p 0 - p 1 - p 2 < 0 := by linarith [hp_pos 0, hp_pos 2]
        have hf2 : p 0 - p 1 + p 2 < 0 := by linarith
        have hf3 : 0 < p 0 + p 1 - p 2 := by linarith [hp_pos 0]
        have hpos : 0 < (p 0 - p 1 + p 2) * (p 0 + p 1 - p 2) * (p 0 - p 1 - p 2) :=
          mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hf2 hf3) hf1
        linarith
      have h2 : p 2 ≤ p 0 + p 1 := by
        by_contra hgt
        push Not at hgt
        have hf1 : p 0 - p 1 - p 2 < 0 := by linarith [hp_pos 0, hp_pos 1]
        have hf2 : 0 < p 0 - p 1 + p 2 := by linarith [hp_pos 0]
        have hf3 : p 0 + p 1 - p 2 < 0 := by linarith
        have hpos : 0 < (p 0 - p 1 + p 2) * (p 0 + p 1 - p 2) * (p 0 - p 1 - p 2) :=
          mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hf2 hf3) hf1
        linarith
      exact ⟨h0, h1, h2⟩
    · rintro ⟨h0, h1, h2⟩
      have hf1 : p 0 - p 1 - p 2 ≤ 0 := by linarith
      have hf2 : 0 ≤ p 0 - p 1 + p 2 := by linarith
      have hf3 : 0 ≤ p 0 + p 1 - p 2 := by linarith
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hf2 hf3) hf1
  rw [mem_pairwiseSumCone3_diff_spans_iff]
  constructor
  · rintro ⟨⟨ha0, ha1, ha2, _⟩, _⟩
    have hm01_nn : 0 ≤ 1 - (nullVecToMatrix3 p 0 1) ^ 2 := by rw [← ha01]; linarith
    rw [hm01] at hm01_nn
    have hden : 0 < 4 * p 0 ^ 2 * p 1 ^ 2 :=
      mul_pos (mul_pos (by norm_num) (sq_pos_of_pos (hp_pos 0))) (sq_pos_of_pos (hp_pos 1))
    have hnum : 0 ≤ -((p 0 + p 1 + p 2) * (p 0 - p 1 + p 2) * (p 0 + p 1 - p 2) *
        (p 0 - p 1 - p 2)) := by
      have hmul := mul_nonneg hm01_nn hden.le
      rwa [div_mul_cancel₀ _ hden.ne'] at hmul
    have hprod_le : (p 0 - p 1 + p 2) * (p 0 + p 1 - p 2) * (p 0 - p 1 - p 2) ≤ 0 := by
      nlinarith
    exact ⟨hp_pos, htri_iff.1 hprod_le⟩
  · rintro ⟨_, h0, h1, h2⟩
    have hprod_le : (p 0 - p 1 + p 2) * (p 0 + p 1 - p 2) * (p 0 - p 1 - p 2) ≤ 0 :=
      htri_iff.2 ⟨h0, h1, h2⟩
    have hnum : 0 ≤ -((p 0 + p 1 + p 2) * (p 0 - p 1 + p 2) * (p 0 + p 1 - p 2) *
        (p 0 - p 1 - p 2)) := by
      have : 0 ≤ -((p 0 - p 1 + p 2) * (p 0 + p 1 - p 2) * (p 0 - p 1 - p 2)) := by linarith
      nlinarith
    have ha0 : A 0 1 ^ 2 ≤ 1 := by
      have hden : 0 ≤ 4 * p 0 ^ 2 * p 1 ^ 2 := by positivity
      have hdiv : 0 ≤ 1 - (nullVecToMatrix3 p 0 1) ^ 2 := by
        rw [hm01]; exact div_nonneg hnum hden
      rw [← ha01] at hdiv; linarith
    have ha1 : A 0 2 ^ 2 ≤ 1 := by
      have hden : 0 ≤ 4 * p 0 ^ 2 * p 2 ^ 2 := by positivity
      have hdiv : 0 ≤ 1 - (nullVecToMatrix3 p 0 2) ^ 2 := by
        rw [hm02]; exact div_nonneg hnum hden
      rw [← ha02] at hdiv; linarith
    have ha2 : A 1 2 ^ 2 ≤ 1 := by
      have hden : 0 ≤ 4 * p 1 ^ 2 * p 2 ^ 2 := by positivity
      have hdiv : 0 ≤ 1 - (nullVecToMatrix3 p 1 2) ^ 2 := by
        rw [hm12]; exact div_nonneg hnum hden
      rw [← ha12] at hdiv; linarith
    exact ⟨⟨ha0, ha1, ha2, by linarith⟩, fun i ↦ unitDiagSymm3_diag _ _ _ i⟩

/-! ### Edge classification for $a_{12}+a_{13}+a_{23} = -1$ and Theorem 1 -/

/-- Any matrix in `curvedBoundary3` satisfying `A 0 1 + A 0 2 + A 1 2 = -1` lies on one of
the three bounding edge segments `a_ij = -1`, `a_ik + a_jk = 0`. -/
theorem mem_curvedBoundary3_eq_neg_one_cases {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A ∈ curvedBoundary3) (hsum : A 0 1 + A 0 2 + A 1 2 = -1) :
    (A 1 2 = -1 ∧ A 0 1 + A 0 2 = 0) ∨
      (A 0 2 = -1 ∧ A 0 1 + A 1 2 = 0) ∨
      (A 0 1 = -1 ∧ A 0 2 + A 1 2 = 0) := by
  obtain ⟨hfront, hle⟩ := mem_curvedBoundary3_iff.1 hA
  obtain ⟨hA_mem, y, hy_ne, hy_nn, hy_zero⟩ :=
    mem_intrinsicFrontier_unitDiagCopositiveMatrices3_iff.1 hfront
  obtain ⟨hA_cop, hA_diag⟩ := mem_unitDiagCopositiveMatrices3_iff.1 hA_mem
  by_cases hpos : ∀ i, 0 < y i
  · have hy_mul : A *ᵥ y = 0 :=
      mulVec_eq_zero_of_isCopositive_of_dotProduct_eq_zero hA_cop hpos hy_zero
    have hy0p : 0 < y 0 := hpos 0
    have hy1p : 0 < y 1 := hpos 1
    have hy2p : 0 < y 2 := hpos 2
    have hy_ne0 : ∀ i, y i ≠ 0 := fun i ↦ (hpos i).ne'
    have hAq : A = nullVecToMatrix3 y :=
      (mulVec_eq_zero_iff_eq_nullVecToMatrix3 hpos hA_cop.isSymm hA_diag).1 hy_mul
    have hsum_id := sum_offDiag_nullVecToMatrix3_add_one hy_ne0
    rw [← hAq, hsum] at hsum_id
    have hzero_num : (y 0 - y 1 - y 2) * (y 1 - y 0 - y 2) * (y 2 - y 0 - y 1) = 0 := by
      have hden : 2 * y 0 * y 1 * y 2 ≠ 0 := by positivity
      exact (div_eq_zero_iff.1 (by linarith)).resolve_right hden
    rcases mul_eq_zero.1 hzero_num with h12 | h3
    · rcases mul_eq_zero.1 h12 with h1 | h2
      · have hy0 : y 0 = y 1 + y 2 := by linarith
        refine Or.inr (Or.inr ⟨?_, ?_⟩)
        · rw [hAq, nullVecToMatrix3_def, unitDiagSymm3_def, symmMatrix3_apply_zero_one, hy0]
          field_simp [hy_ne0 1, hy_ne0 2, show y 1 + y 2 ≠ 0 by positivity]
          ring
        · rw [hAq, nullVecToMatrix3_def, unitDiagSymm3_def, symmMatrix3_apply_zero_two,
            symmMatrix3_apply_one_two, hy0]
          field_simp [hy_ne0 1, hy_ne0 2, show y 1 + y 2 ≠ 0 by positivity]
          ring
      · have hy1 : y 1 = y 0 + y 2 := by linarith
        refine Or.inr (Or.inr ⟨?_, ?_⟩)
        · rw [hAq, nullVecToMatrix3_def, unitDiagSymm3_def, symmMatrix3_apply_zero_one, hy1]
          field_simp [hy_ne0 0, hy_ne0 2, show y 0 + y 2 ≠ 0 by positivity]
          ring
        · rw [hAq, nullVecToMatrix3_def, unitDiagSymm3_def, symmMatrix3_apply_zero_two,
            symmMatrix3_apply_one_two, hy1]
          field_simp [hy_ne0 0, hy_ne0 2, show y 0 + y 2 ≠ 0 by positivity]
          ring
    · have hy2 : y 2 = y 0 + y 1 := by linarith
      refine Or.inr (Or.inl ⟨?_, ?_⟩)
      · rw [hAq, nullVecToMatrix3_def, unitDiagSymm3_def, symmMatrix3_apply_zero_two, hy2]
        field_simp [hy_ne0 0, hy_ne0 1, show y 0 + y 1 ≠ 0 by positivity]
        ring
      · rw [hAq, nullVecToMatrix3_def, unitDiagSymm3_def, symmMatrix3_apply_zero_one,
          symmMatrix3_apply_one_two, hy2]
        field_simp [hy_ne0 0, hy_ne0 1, show y 0 + y 1 ≠ 0 by positivity]
        ring
  · push Not at hpos
    obtain ⟨i, hi_le⟩ := hpos
    have hi0 : y i = 0 := le_antisymm hi_le (hy_nn i)
    have hzero : y 0 = 0 ∨ y 1 = 0 ∨ y 2 = 0 := by
      match i with
      | 0 => exact Or.inl hi0
      | 1 => exact Or.inr (Or.inl hi0)
      | 2 => exact Or.inr (Or.inr hi0)
    rcases curvedBoundary_zero_coord_cases hA_mem hle hy_ne hy_nn hy_zero hzero with
      ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inr (Or.inr ⟨h1, h2⟩)

/-- The map `nullVecToMatrix3` maps `intrinsicInterior ℝ pairwiseSumSimplex3` bijectively onto
`curvedBoundaryOpen3`. -/
theorem nullVecToMatrix3_bijOn :
    Set.BijOn nullVecToMatrix3 (intrinsicInterior ℝ pairwiseSumSimplex3) curvedBoundaryOpen3 := by
  have hmaps : ∀ p ∈ intrinsicInterior ℝ pairwiseSumSimplex3,
      nullVecToMatrix3 p ∈ curvedBoundaryOpen3 := fun p hp ↦ by
    have hp_pos : ∀ i, 0 < p i := pos_of_mem_intrinsicInterior_pairwiseSumSimplex3 hp
    have hp0p : 0 < p 0 := hp_pos 0
    have hp1p : 0 < p 1 := hp_pos 1
    have hp2p : 0 < p 2 := hp_pos 2
    have hp_ne : ∀ i, p i ≠ 0 := fun i ↦ (hp_pos i).ne'
    obtain ⟨hp_lt, hp_sum⟩ := mem_intrinsicInterior_pairwiseSumSimplex3_iff.1 hp
    rw [Fin.sum_univ_three] at hp_sum
    have htri : p 0 ≤ p 1 + p 2 ∧ p 1 ≤ p 0 + p 2 ∧ p 2 ≤ p 0 + p 1 :=
      ⟨by linarith [hp_lt 0], by linarith [hp_lt 1], by linarith [hp_lt 2]⟩
    have hcone : p ∈ (pairwiseSumCone3 : Set (Fin 3 → ℝ)) \ pairwiseSumConeBoundarySpans3 :=
      mem_pairwiseSumCone3_diff_spans_iff.2 ⟨hp_pos, htri.1, htri.2.1, htri.2.2⟩
    have hA_mem : nullVecToMatrix3 p ∈ unitDiagCopositiveMatrices3 :=
      (mem_unitDiagCopositiveMatrices3_iff_mem_pairwiseSumCone3 (nullVecToMatrix3_isSymm p)
        (nullVecToMatrix3_diag p) hp_pos (nullVecToMatrix3_mulVec_self hp_ne)).2 hcone
    have hzero_q : dotProduct p (nullVecToMatrix3 p *ᵥ p) = 0 := by
      rw [nullVecToMatrix3_mulVec_self hp_ne, dotProduct_zero]
    have hfront : nullVecToMatrix3 p ∈ intrinsicFrontier ℝ unitDiagCopositiveMatrices3 :=
      mem_intrinsicFrontier_unitDiagCopositiveMatrices3_iff.2
        ⟨hA_mem, p, fun h ↦ hp_ne 0 (congrFun h 0), fun i ↦ (hp_pos i).le, hzero_q⟩
    have hsum_id := sum_offDiag_nullVecToMatrix3_add_one hp_ne
    have hnum_neg : (p 0 - p 1 - p 2) * (p 1 - p 0 - p 2) * (p 2 - p 0 - p 1) < 0 := by
      have hf0 : p 0 - p 1 - p 2 < 0 := by linarith [hp_lt 0]
      have hf1 : p 1 - p 0 - p 2 < 0 := by linarith [hp_lt 1]
      have hf2 : p 2 - p 0 - p 1 < 0 := by linarith [hp_lt 2]
      exact mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg hf0 hf1) hf2
    have hlt : nullVecToMatrix3 p 0 1 + nullVecToMatrix3 p 0 2 + nullVecToMatrix3 p 1 2 < -1 := by
      have hdiv_neg :
          (p 0 - p 1 - p 2) * (p 1 - p 0 - p 2) * (p 2 - p 0 - p 1) / (2 * p 0 * p 1 * p 2) <
            0 :=
        div_neg_of_neg_of_pos hnum_neg (by positivity)
      linarith
    exact mem_curvedBoundaryOpen3_iff.2 ⟨hfront, hlt⟩
  refine ⟨hmaps, ?_, ?_⟩
  · intro p hp q hq hpq
    have hp_pos := pos_of_mem_intrinsicInterior_pairwiseSumSimplex3 hp
    have hq_pos := pos_of_mem_intrinsicInterior_pairwiseSumSimplex3 hq
    have hp0p : 0 < p 0 := hp_pos 0
    have hp1p : 0 < p 1 := hp_pos 1
    have hp_ne : ∀ i, p i ≠ 0 := fun i ↦ (hp_pos i).ne'
    have hq_ne : ∀ i, q i ≠ 0 := fun i ↦ (hq_pos i).ne'
    obtain ⟨hp_lt, hp_sum⟩ := mem_intrinsicInterior_pairwiseSumSimplex3_iff.1 hp
    obtain ⟨_, hq_sum⟩ := mem_intrinsicInterior_pairwiseSumSimplex3_iff.1 hq
    have hminor : 0 < 1 - (nullVecToMatrix3 p 0 1) ^ 2 := by
      rw [minor01_nullVecToMatrix3 (hp_ne 0) (hp_ne 1)]
      rw [Fin.sum_univ_three] at hp_sum
      have hf0 : 0 < p 0 + p 1 + p 2 := by linarith
      have hf1 : 0 < p 0 - p 1 + p 2 := by linarith [hp_lt 1]
      have hf2 : 0 < p 0 + p 1 - p 2 := by linarith [hp_lt 2]
      have hf3 : p 0 - p 1 - p 2 < 0 := by linarith [hp_lt 0]
      have hnum : 0 < -((p 0 + p 1 + p 2) * (p 0 - p 1 + p 2) * (p 0 + p 1 - p 2) *
          (p 0 - p 1 - p 2)) := by
        have : (p 0 + p 1 + p 2) * (p 0 - p 1 + p 2) * (p 0 + p 1 - p 2) * (p 0 - p 1 - p 2) <
            0 := mul_neg_of_pos_of_neg (mul_pos (mul_pos hf0 hf1) hf2) hf3
        linarith
      exact div_pos hnum (by positivity)
    set A := nullVecToMatrix3 p
    have hAq_eq : A = unitDiagSymm3 (A 0 1) (A 0 2) (A 1 2) :=
      eq_unitDiagSymm3 (nullVecToMatrix3_isSymm p) (nullVecToMatrix3_diag p)
    have hAp : unitDiagSymm3 (A 0 1) (A 0 2) (A 1 2) *ᵥ p = 0 := by
      rw [← hAq_eq]; exact nullVecToMatrix3_mulVec_self hp_ne
    have hAq : unitDiagSymm3 (A 0 1) (A 0 2) (A 1 2) *ᵥ q = 0 := by
      rw [← hAq_eq, hpq]; exact nullVecToMatrix3_mulVec_self hq_ne
    rw [unitDiagSymm3_mulVec] at hAp hAq
    have hp_r0 : p 0 + A 0 1 * p 1 + A 0 2 * p 2 = 0 := congrFun hAp 0
    have hp_r1 : A 0 1 * p 0 + p 1 + A 1 2 * p 2 = 0 := congrFun hAp 1
    have hq_r0 : q 0 + A 0 1 * q 1 + A 0 2 * q 2 = 0 := congrFun hAq 0
    have hq_r1 : A 0 1 * q 0 + q 1 + A 1 2 * q 2 = 0 := congrFun hAq 1
    have hdet_ne : 1 - A 0 1 ^ 2 ≠ 0 := hminor.ne'
    have hd0 : (1 - A 0 1 ^ 2) * (q 2 * p 0 - p 2 * q 0) = 0 := by
      linear_combination q 2 * (hp_r0 - A 0 1 * hp_r1) - p 2 * (hq_r0 - A 0 1 * hq_r1)
    have hd1 : (1 - A 0 1 ^ 2) * (q 2 * p 1 - p 2 * q 1) = 0 := by
      linear_combination q 2 * (hp_r1 - A 0 1 * hp_r0) - p 2 * (hq_r1 - A 0 1 * hq_r0)
    have h0_eq : q 2 * p 0 = p 2 * q 0 := sub_eq_zero.1 ((mul_eq_zero.1 hd0).resolve_left hdet_ne)
    have h1_eq : q 2 * p 1 = p 2 * q 1 := sub_eq_zero.1 ((mul_eq_zero.1 hd1).resolve_left hdet_ne)
    rw [Fin.sum_univ_three] at hp_sum hq_sum
    have h2_eq : p 2 = q 2 := by
      have hsum_eq : q 2 * (p 0 + p 1 + p 2) = p 2 * (q 0 + q 1 + q 2) := by linarith
      rw [hp_sum, hq_sum] at hsum_eq
      linarith
    ext i
    match i with
    | 0 =>
      rw [← h2_eq] at h0_eq
      exact (mul_eq_mul_left_iff.1 h0_eq).resolve_right (hp_ne 2)
    | 1 =>
      rw [← h2_eq] at h1_eq
      exact (mul_eq_mul_left_iff.1 h1_eq).resolve_right (hp_ne 2)
    | 2 => exact h2_eq
  · intro A hA
    obtain ⟨hfront, hlt⟩ := mem_curvedBoundaryOpen3_iff.1 hA
    obtain ⟨hA_mem, y, hy_ne, hy_nn, hy_zero⟩ :=
      mem_intrinsicFrontier_unitDiagCopositiveMatrices3_iff.1 hfront
    obtain ⟨hA_cop, hA_diag⟩ := mem_unitDiagCopositiveMatrices3_iff.1 hA_mem
    have hy_pos : ∀ i, 0 < y i := fun i ↦ by
      refine lt_of_le_of_ne (hy_nn i) (Ne.symm fun hi0 ↦ ?_)
      have hzero : y 0 = 0 ∨ y 1 = 0 ∨ y 2 = 0 := by
        match i with
        | 0 => exact Or.inl hi0
        | 1 => exact Or.inr (Or.inl hi0)
        | 2 => exact Or.inr (Or.inr hi0)
      rcases curvedBoundary_zero_coord_cases hA_mem hlt.le hy_ne hy_nn hy_zero hzero with
        ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> linarith
    have hy_mul : A *ᵥ y = 0 :=
      mulVec_eq_zero_of_isCopositive_of_dotProduct_eq_zero hA_cop hy_pos hy_zero
    have hcone :=
      (mem_unitDiagCopositiveMatrices3_iff_mem_pairwiseSumCone3 hA_cop.isSymm hA_diag
        hy_pos hy_mul).1 hA_mem
    obtain ⟨_, hy0, hy1, hy2⟩ := mem_pairwiseSumCone3_diff_spans_iff.1 hcone
    set S : ℝ := y 0 + y 1 + y 2
    have hS_pos : 0 < S := by linarith [hy_pos 0, hy_pos 1, hy_pos 2]
    let p : Fin 3 → ℝ := (2 / S) • y
    have hp_pos : ∀ i, 0 < p i := fun i ↦ mul_pos (div_pos two_pos hS_pos) (hy_pos i)
    have hp_ne : ∀ i, p i ≠ 0 := fun i ↦ (hp_pos i).ne'
    have hp_sum : ∑ i, p i = 2 := by
      rw [Fin.sum_univ_three]
      simp only [p, Pi.smul_apply, smul_eq_mul]
      field_simp [hS_pos.ne']
      ring
    have hAp : A = nullVecToMatrix3 p := by
      rw [(mulVec_eq_zero_iff_eq_nullVecToMatrix3 hy_pos hA_cop.isSymm hA_diag).1 hy_mul]
      exact (nullVecToMatrix3_smul (div_pos two_pos hS_pos).ne' y).symm
    have hsum_id := sum_offDiag_nullVecToMatrix3_add_one hp_ne
    rw [← hAp] at hsum_id
    have hp_le : ∀ i, p i ≤ 1 := fun i ↦ by
      match i with
      | 0 =>
        change (2 / S) * y 0 ≤ 1
        rw [show (2 / S) * y 0 = 2 * y 0 / S by ring, div_le_one hS_pos]
        linarith
      | 1 =>
        change (2 / S) * y 1 ≤ 1
        rw [show (2 / S) * y 1 = 2 * y 1 / S by ring, div_le_one hS_pos]
        linarith
      | 2 =>
        change (2 / S) * y 2 ≤ 1
        rw [show (2 / S) * y 2 = 2 * y 2 / S by ring, div_le_one hS_pos]
        linarith
    have hp_lt : ∀ i, p i < 1 := fun i ↦ by
      refine lt_of_le_of_ne (hp_le i) fun hi1 ↦ ?_
      have hprod0 : (p 0 - p 1 - p 2) * (p 1 - p 0 - p 2) * (p 2 - p 0 - p 1) = 0 := by
        rw [Fin.sum_univ_three] at hp_sum
        match i with
        | 0 =>
          have : p 0 - p 1 - p 2 = 0 := by linarith
          simp [this]
        | 1 =>
          have : p 1 - p 0 - p 2 = 0 := by linarith
          simp [this]
        | 2 =>
          have : p 2 - p 0 - p 1 = 0 := by linarith
          simp [this]
      rw [hprod0, zero_div] at hsum_id
      linarith
    exact ⟨p, mem_intrinsicInterior_pairwiseSumSimplex3_iff.2 ⟨hp_lt, hp_sum⟩, hAp.symm⟩

/-- On `intrinsicInterior ℝ stdSimplex3`, `boundaryParamOpen3` equals the composition
`nullVecToMatrix3 ∘ simplexToPairwiseLinear`. -/
theorem boundaryParamOpen3_eq_comp {t : Fin 3 → ℝ} (ht_sum : ∑ i, t i = 1)
    (ht_ne : ∀ i, t i ≠ 1) :
    boundaryParamOpen3 t = nullVecToMatrix3 (simplexToPairwiseLinear t) := by
  rw [Fin.sum_univ_three] at ht_sum
  have h10 : 1 - t 0 ≠ 0 := sub_ne_zero.2 (ht_ne 0).symm
  have h11 : 1 - t 1 ≠ 0 := sub_ne_zero.2 (ht_ne 1).symm
  have h12 : 1 - t 2 ≠ 0 := sub_ne_zero.2 (ht_ne 2).symm
  have hp0 : simplexToPairwiseLinear t 0 = 1 - t 0 := by
    rw [simplexToPairwiseLinear_zero]; linarith
  have hp1 : simplexToPairwiseLinear t 1 = 1 - t 1 := by
    rw [simplexToPairwiseLinear_one]; linarith
  have hp2 : simplexToPairwiseLinear t 2 = 1 - t 2 := by
    rw [simplexToPairwiseLinear_two]; linarith
  rw [boundaryParamOpen3_def, nullVecToMatrix3_def, hp0, hp1, hp2]
  congr 1
  · field_simp [h10, h11]; rw [show t 2 = 1 - t 0 - t 1 by linarith]; ring
  · field_simp [h10, h12]; rw [show t 1 = 1 - t 0 - t 2 by linarith]; ring
  · field_simp [h11, h12]; rw [show t 0 = 1 - t 1 - t 2 by linarith]; ring

/-- The open-simplex parametrization `boundaryParamOpen3` maps $\mathrm{int}(\Delta_3)$
bijectively onto $\{A \in \partial\widehat{\mathcal{CF}}_3 : a_{12}+a_{13}+a_{23} < -1\}$. -/
theorem boundaryParamOpen3_bijective :
    Set.BijOn boundaryParamOpen3 (intrinsicInterior ℝ stdSimplex3) curvedBoundaryOpen3 := by
  have hbij_lin : Set.BijOn simplexToPairwiseLinear (intrinsicInterior ℝ stdSimplex3)
      (intrinsicInterior ℝ pairwiseSumSimplex3) := by
    let e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ) :=
      pairwiseSumLinearEquiv.toContinuousLinearEquiv.toContinuousAffineEquiv
    have he_eq : (⇑e : (Fin 3 → ℝ) → (Fin 3 → ℝ)) = simplexToPairwiseLinear :=
      funext fun x ↦ pairwiseSumLinearEquiv_apply x
    have himg : intrinsicInterior ℝ pairwiseSumSimplex3 =
        simplexToPairwiseLinear '' intrinsicInterior ℝ stdSimplex3 := by
      rw [pairwiseSumSimplex3_eq_image, pairwiseSumLinearEquiv_def, ← he_eq]
      exact e.intrinsicInterior_image stdSimplex3
    refine ⟨fun t ht ↦ himg.symm ▸ Set.mem_image_of_mem _ ht,
      fun t _ r _ htr ↦ pairwiseSumLinearEquiv.injective (by simpa using htr), ?_⟩
    rw [himg]
    exact Set.surjOn_image _ _
  have hcomp_bij : Set.BijOn (nullVecToMatrix3 ∘ simplexToPairwiseLinear)
      (intrinsicInterior ℝ stdSimplex3) curvedBoundaryOpen3 :=
    nullVecToMatrix3_bijOn.comp hbij_lin
  refine hcomp_bij.congr fun t ht ↦ ?_
  obtain ⟨ht_pos, ht_sum⟩ := mem_intrinsicInterior_stdSimplex3_iff.1 ht
  rw [Fin.sum_univ_three] at ht_sum
  have ht_ne : ∀ i, t i ≠ 1 := fun i hi ↦ by
    match i with
    | 0 => linarith [ht_pos 1, ht_pos 2]
    | 1 => linarith [ht_pos 0, ht_pos 2]
    | 2 => linarith [ht_pos 0, ht_pos 1]
  exact (boundaryParamOpen3_eq_comp (by simpa [Fin.sum_univ_three] using ht_sum) ht_ne).symm

end Papers.arxiv_2401_06023
