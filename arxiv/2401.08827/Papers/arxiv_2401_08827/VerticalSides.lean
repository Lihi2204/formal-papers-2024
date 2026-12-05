module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Aebi, Grant Cairns, "Equable
   Parallelograms on the Eisenstein Lattice", arXiv:2401.08827,
   https://arxiv.org/abs/2401.08827. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08827.Classification
public import Papers.arxiv_2401_08827.Existence
public import Papers.arxiv_2401_08827.HeightsAltitudes

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-!
# ELEPs with a Vertical Side

This module formalizes Section 9 (`\label{S:verts}`, "ELEPs with a vertical side") of Christian
Aebi and Grant Cairns, *Equable Parallelograms on the Eisenstein Lattice* (`arXiv:2401.08827v1`):

1. **Family with vertical side $2\sqrt{3}$ (`\label{E:verts2}`, `\eqref{E:Pell}`)**:
   - The Pell-like recurrence sequences `uVert2` and `mVert2` solving $3u^2 = 2m^2 + 1$
     (`three_mul_uVert2_sq_eq`) and their complete positive-integer classification via
     inverse-step descent (`exists_uVert2_mVert2_of_eq`).
   - The infinite family `vertSide2ELEP k` (`k ≥ 0`, corresponding to $n = k + 1$), proved to be
     ELEPs (`isELEP_vertSide2ELEP`) with a vertical side (`hasVerticalSide_vertSide2ELEP`) and
     side lengths `(2√3, (1 + 3u_k)√3)` (`hasSideLengths_vertSide2ELEP`), starting at
     `isCongruent_vertSide2ELEP_zero_rootELEP`.
   - Verification of rows $1$–$8$ of Table `\label{T:vs}` (`table_vs_rows_1_to_8`) and the row $9$
     discrepancy (`erratum3_table_vs_row9`).
2. **Families with vertical side $4\sqrt{3}$ (`\label{E:verts4}`, `\eqref{E:notPell}`)**:
   - The two interspersed affine Pell sequences `(wVert4A, yVert4A)` and `(wVert4B, yVert4B)`
     solving $132w^2 + 36w + 1 = y^2$ (`notPell_vert4A`, `notPell_vert4B`) and their complete
     positive-integer classification (`exists_vert4Seq_of_notPell`).
   - The two infinite families `vertSide4AELEP k` and `vertSide4BELEP k` (`k ≥ 0`), proved to be
     ELEPs with a vertical side and side lengths `(4√3, (12w_k + 2)√3)`.
   - Verification of Table `\label{T:vs1}` (`table_vs1_rows_1_to_6`), rows $2$–$6$ of Table
     `\label{T:vs2}` (`table_vs2_rows_2_to_6`), and the row $1$ discrepancy
     (`erratum4_table_vs2_row1`).
3. **Classification of ELEPs with side $2\sqrt{3}$, side $4\sqrt{3}$, or a vertical side**:
   - Complete congruence classification of ELEPs with a side of length $2\sqrt{3}$
     (`exists_isCongruent_vertSide2ELEP_of_hasSideLengths_two`) and of ELEPs with a side of
     length $4\sqrt{3}$ (`exists_isCongruent_vertSide4ELEP_or_rootELEP_of_hasSideLengths_four`).
   - Compiling counterexample `erratum5_rootELEP_has_side_four_not_in_verts4` showing `rootELEP`
     has side lengths `(4√3, 2√3)` without belonging to either $4\sqrt{3}$ family.
   - Complete classification `hasVerticalSide_isELEP_classification` of all ELEPs with a
     vertical side.

All declarations in this module use only standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- **Example `\label{E:verts2}`**: `uVert2`, `mVert2`, `three_mul_uVert2_sq_eq`,
  `exists_uVert2_mVert2_of_eq`, `vertSide2ELEP`, `isELEP_vertSide2ELEP`,
  `hasVerticalSide_vertSide2ELEP`, `hasSideLengths_vertSide2ELEP`,
  `isCongruent_vertSide2ELEP_zero_rootELEP`, `table_vs_rows_1_to_8`, `erratum3_table_vs_row9`.
- **Example `\label{E:verts4}`**: `wVert4A`, `yVert4A`, `wVert4B`, `yVert4B`, `notPell_vert4A`,
  `notPell_vert4B`, `exists_vert4Seq_of_notPell`, `vertSide4AELEP`, `vertSide4BELEP`,
  `isELEP_vertSide4AELEP`, `isELEP_vertSide4BELEP`, `hasVerticalSide_vertSide4AELEP`,
  `hasVerticalSide_vertSide4BELEP`, `hasSideLengths_vertSide4AELEP`,
  `hasSideLengths_vertSide4BELEP`, `table_vs1_rows_1_to_6`, `table_vs2_rows_2_to_6`,
  `erratum4_table_vs2_row1`.
- **Theorem `\label{T:vers}` & Erratum 5**:
  `exists_isCongruent_vertSide2ELEP_of_hasSideLengths_two`,
  `exists_isCongruent_vertSide4ELEP_or_rootELEP_of_hasSideLengths_four`,
  `erratum5_rootELEP_has_side_four_not_in_verts4`, `hasVerticalSide_isELEP_classification`.

## Source correspondence

- `arXiv:2401.08827v1`, Section 9:
  - Example `\label{E:verts2}`, Equation `\eqref{E:Pell}`, Table `\label{T:vs}`:
    `uVert2`, `mVert2`, `three_mul_uVert2_sq_eq`, `exists_uVert2_mVert2_of_eq`, `vertSide2ELEP`,
    `isELEP_vertSide2ELEP`, `hasVerticalSide_vertSide2ELEP`, `hasSideLengths_vertSide2ELEP`,
    `isCongruent_vertSide2ELEP_zero_rootELEP`, `table_vs_rows_1_to_8`.
  - Example `\label{E:verts4}`, Equation `\eqref{E:notPell}`, Tables `\label{T:vs1}`,
    `\label{T:vs2}`: `wVert4A`, `yVert4A`, `wVert4B`, `yVert4B`, `notPell_vert4A`,
    `notPell_vert4B`, `exists_vert4Seq_of_notPell`, `vertSide4AELEP`, `vertSide4BELEP`,
    `isELEP_vertSide4AELEP`, `isELEP_vertSide4BELEP`, `hasVerticalSide_vertSide4AELEP`,
    `hasVerticalSide_vertSide4BELEP`, `hasSideLengths_vertSide4AELEP`,
    `hasSideLengths_vertSide4BELEP`, `table_vs1_rows_1_to_6`, `table_vs2_rows_2_to_6`.
  - Theorem `\label{T:vers}`:
    `exists_isCongruent_vertSide2ELEP_of_hasSideLengths_two`,
    `exists_isCongruent_vertSide4ELEP_or_rootELEP_of_hasSideLengths_four`,
    `hasVerticalSide_isELEP_classification`.

## Formalization Notes

- Table `\label{T:vs}` row $n = 9$ (`k = 8`) lists $(u_9, m_9) = (83739041, 102558961)$ with
  $b_9 = 2486793150$ and $x_9 = 2030458102$, whereas $b_9 = 1 + 3u_9 = 251217124$ and
  $x_9 = 3 + 3u_9 = 251217126$ (`erratum3_table_vs_row9`).
- Table `\label{T:vs2}` row $n = 1$ (`k = 0`) lists $(w_1, y_1) = (5, 59)$ with $x_1 = 18$,
  whereas $x_1 = 6w_1 + 3 = 33$ (`erratum4_table_vs2_row1`).
- Theorem `\label{T:vers}` states that up to Euclidean transformations the only ELEPs having a
  side of length $2\sqrt{3}$ or $4\sqrt{3}$ are those of Examples `\label{E:verts2}` and
  `\label{E:verts4}`, respectively; however, the root ELEP (`rootELEP`, Figure `\label{F:root}`)
  has side lengths $(2\sqrt{3}, 4\sqrt{3})$ and belongs to Example `\label{E:verts2}` ($n = 1$)
  rather than Example `\label{E:verts4}` (`erratum5_rootELEP_has_side_four_not_in_verts4`,
  repaired in `exists_isCongruent_vertSide4ELEP_or_rootELEP_of_hasSideLengths_four`).
-/

@[expose] public section

namespace Papers.arxiv_2401_08827

open PaperLib PaperLib.Polygon Polygon EuclideanGeometry MeasureTheory
open scoped EuclideanGeometry Real RealInnerProductSpace

/-! ### Shared Lattice Coordinate and Geometry Helpers -/

section SharedHelpers

private lemma mem_eisensteinLattice_of_int_mul_sqrt_three (x y : ℤ) :
    ∃ z : EisensteinInt,
      EisensteinInt.toComplex z = planeToComplexL2 !₂[(x : ℝ), (y : ℝ) * Real.sqrt 3] := by
  refine ⟨⟨x + y, 2 * y⟩, Complex.ext ?_ ?_⟩ <;> simp <;> ring

private lemma eq_of_hasSideLengths_eq {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    {a b c d : ℕ} (h1 : HasSideLengths poly a b) (h2 : HasSideLengths poly c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have eq_sqrt3 : ∀ {x y : ℕ}, (x : ℝ) * Real.sqrt 3 = (y : ℝ) * Real.sqrt 3 → x = y :=
    fun h ↦ by exact_mod_cast mul_right_cancel₀ (by positivity : Real.sqrt 3 ≠ 0) h
  rw [hasSideLengths_iff] at h1 h2
  rcases h1 with ⟨ha, hb⟩ | ⟨hb, ha⟩ <;> rcases h2 with ⟨hc, hd⟩ | ⟨hd, hc⟩
  · exact Or.inl ⟨eq_sqrt3 (ha.symm.trans hc), eq_sqrt3 (hb.symm.trans hd)⟩
  · exact Or.inr ⟨eq_sqrt3 (ha.symm.trans hd), eq_sqrt3 (hb.symm.trans hc)⟩
  · exact Or.inr ⟨eq_sqrt3 (ha.symm.trans hd), eq_sqrt3 (hb.symm.trans hc)⟩
  · exact Or.inl ⟨eq_sqrt3 (ha.symm.trans hc), eq_sqrt3 (hb.symm.trans hd)⟩

private lemma areaForm_adjacent_abs_eq {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (hp : IsParallelogram poly) (i : Fin 4) :
    |stdPlaneOrientation.areaForm (poly.edgeVec i) (poly.edgeVec (finRotate 4 i))| =
      |stdPlaneOrientation.areaForm (poly.edgeVec 0) (poly.edgeVec 1)| := by
  have hv2 := hp.edgeVec_two
  have hv3 := hp.edgeVec_three
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · rw [show finRotate 4 0 = 1 by decide]
  · rw [show finRotate 4 1 = 2 by decide, hv2, map_neg, stdPlaneOrientation.areaForm_swap, neg_neg]
  · rw [show finRotate 4 2 = 3 by decide]; simp [hv2, hv3]; congr 1; ring
  · rw [show finRotate 4 3 = 0 by decide, hv3, map_neg, LinearMap.neg_apply,
      stdPlaneOrientation.areaForm_swap, neg_neg]

end SharedHelpers

/-! ### ELEPs with Vertical Side $2\sqrt{3}$ (`\label{E:verts2}`, `\eqref{E:Pell}`) -/

section VerticalSideTwo

/-- First coordinate sequence $u_k$ ($k \ge 0$, corresponding to $n = k + 1$ in Example
`\label{E:verts2}`) of positive integer solutions to $3u^2 = 2m^2 + 1$. -/
def uVert2 : ℕ → ℤ
  | 0 => 1
  | 1 => 9
  | k + 2 => 10 * uVert2 (k + 1) - uVert2 k

/-- Second coordinate sequence $m_k$ ($k \ge 0$, corresponding to $n = k + 1$ in Example
`\label{E:verts2}`) of positive integer solutions to $3u^2 = 2m^2 + 1$. -/
def mVert2 : ℕ → ℤ
  | 0 => 1
  | 1 => 11
  | k + 2 => 10 * mVert2 (k + 1) - mVert2 k

/-- Base value `uVert2 0 = 1`. -/
@[simp] theorem uVert2_zero : uVert2 0 = 1 := rfl

/-- Second value `uVert2 1 = 9`. -/
@[simp] theorem uVert2_one : uVert2 1 = 9 := rfl

/-- Recurrence relation `uVert2 (k + 2) = 10 * uVert2 (k + 1) - uVert2 k`. -/
@[simp] theorem uVert2_succ_succ (k : ℕ) :
    uVert2 (k + 2) = 10 * uVert2 (k + 1) - uVert2 k := rfl

/-- Base value `mVert2 0 = 1`. -/
@[simp] theorem mVert2_zero : mVert2 0 = 1 := rfl

/-- Second value `mVert2 1 = 11`. -/
@[simp] theorem mVert2_one : mVert2 1 = 11 := rfl

/-- Recurrence relation `mVert2 (k + 2) = 10 * mVert2 (k + 1) - mVert2 k`. -/
@[simp] theorem mVert2_succ_succ (k : ℕ) :
    mVert2 (k + 2) = 10 * mVert2 (k + 1) - mVert2 k := rfl

private lemma uVert2_mVert2_step (k : ℕ) :
    uVert2 (k + 1) = 5 * uVert2 k + 4 * mVert2 k ∧
      mVert2 (k + 1) = 6 * uVert2 k + 5 * mVert2 k := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨ihu, ihm⟩ := ih
    rw [uVert2_succ_succ, mVert2_succ_succ]
    exact ⟨by linear_combination 5 * ihu - 4 * ihm, by linear_combination -6 * ihu + 5 * ihm⟩

/-- Positivity of `uVert2 k` and `mVert2 k` for every `k : ℕ`. -/
theorem uVert2_pos_and_mVert2_pos (k : ℕ) : 0 < uVert2 k ∧ 0 < mVert2 k := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨hu, hm⟩ := ih
    obtain ⟨hsu, hsm⟩ := uVert2_mVert2_step k
    exact ⟨by linarith, by linarith⟩

/-- Every pair `(uVert2 k, mVert2 k)` satisfies `3 * u ^ 2 = 2 * m ^ 2 + 1` (`\eqref{E:Pell}`). -/
theorem three_mul_uVert2_sq_eq (k : ℕ) :
    3 * uVert2 k ^ 2 = 2 * mVert2 k ^ 2 + 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨hsu, hsm⟩ := uVert2_mVert2_step k
    rw [hsu, hsm]
    linear_combination ih

/-- Complete classification of positive integer solutions to $3u^2 = 2m^2 + 1$ (`\eqref{E:Pell}`):
every positive integer solution `(u, m)` equals `(uVert2 k, mVert2 k)` for some `k : ℕ`. -/
theorem exists_uVert2_mVert2_of_eq {u m : ℤ} (hu : 0 < u) (hm : 0 < m)
    (heq : 3 * u ^ 2 = 2 * m ^ 2 + 1) :
    ∃ k : ℕ, u = uVert2 k ∧ m = mVert2 k := by
  have hdesc : ∀ n : ℕ, ∀ u m : ℤ, u.natAbs = n → 0 < u → 0 < m →
      3 * u ^ 2 = 2 * m ^ 2 + 1 → ∃ k : ℕ, u = uVert2 k ∧ m = mVert2 k := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro u m hn hu hm heq
      by_cases hu1 : u = 1
      · subst hu1
        have hm2 : m ^ 2 = 1 := by linarith
        have hm1 : m = 1 := by nlinarith
        exact ⟨0, rfl, hm1⟩
      · have hu2 : 2 ≤ u := by omega
        let u' : ℤ := 5 * u - 4 * m
        let m' : ℤ := -6 * u + 5 * m
        have heq' : 3 * u' ^ 2 = 2 * m' ^ 2 + 1 := by
          dsimp [u', m']; linear_combination heq
        have hu'_pos : 0 < u' := by
          dsimp [u']; nlinarith
        have hu'_lt : u' < u := by
          have hum : u < m := by nlinarith
          dsimp [u']; omega
        have hm'_pos : 0 < m' := by
          have hm_ne3 : m ≠ 3 := by rintro rfl; omega
          have hm4 : 4 ≤ m := by
            by_contra hlt
            have : m = 1 ∨ m = 2 := by omega
            rcases this with rfl | rfl <;> omega
          dsimp [m']; nlinarith
        have hn' : u'.natAbs < n := by omega
        obtain ⟨k, hku, hkm⟩ := ih u'.natAbs hn' u' m' rfl hu'_pos hm'_pos heq'
        obtain ⟨hsu, hsm⟩ := uVert2_mVert2_step k
        refine ⟨k + 1, ?_, ?_⟩
        · rw [hsu, ← hku, ← hkm]; dsimp [u', m']; ring
        · rw [hsm, ← hku, ← hkm]; dsimp [u', m']; ring
  exact hdesc u.natAbs u m rfl hu hm heq

/-- The `k`-th ELEP (`k ≥ 0`, corresponding to $n = k + 1$ in Example `\label{E:verts2}`) with
vertical side $OA$ of length $2\sqrt{3}$ and vertices $O = (0, 0)$, $A = (0, 2\sqrt{3})$,
$B = (-(3 + 3u_k), (2 + 2m_k)\sqrt{3})$, $C = (-(3 + 3u_k), 2m_k\sqrt{3})$. -/
noncomputable def vertSide2ELEP (k : ℕ) : Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  ⟨![!₂[0, 0],
    !₂[0, 2 * Real.sqrt 3],
    !₂[-(3 + 3 * (uVert2 k : ℝ)), (2 + 2 * (mVert2 k : ℝ)) * Real.sqrt 3],
    !₂[-(3 + 3 * (uVert2 k : ℝ)), 2 * (mVert2 k : ℝ) * Real.sqrt 3]]⟩

/-- Definitional unfolding of `vertSide2ELEP`. -/
theorem vertSide2ELEP_def (k : ℕ) :
    vertSide2ELEP k =
      ⟨![!₂[0, 0],
        !₂[0, 2 * Real.sqrt 3],
        !₂[-(3 + 3 * (uVert2 k : ℝ)), (2 + 2 * (mVert2 k : ℝ)) * Real.sqrt 3],
        !₂[-(3 + 3 * (uVert2 k : ℝ)), 2 * (mVert2 k : ℝ) * Real.sqrt 3]]⟩ := rfl

/-- Vertex `0` of `vertSide2ELEP k` is `(0, 0)`. -/
@[simp] theorem vertSide2ELEP_zero (k : ℕ) : vertSide2ELEP k 0 = !₂[0, 0] := rfl

/-- Vertex `1` of `vertSide2ELEP k` is `(0, 2√3)`. -/
@[simp] theorem vertSide2ELEP_one (k : ℕ) : vertSide2ELEP k 1 = !₂[0, 2 * Real.sqrt 3] := rfl

/-- Vertex `2` of `vertSide2ELEP k`. -/
@[simp] theorem vertSide2ELEP_two (k : ℕ) :
    vertSide2ELEP k 2 = !₂[-(3 + 3 * (uVert2 k : ℝ)), (2 + 2 * (mVert2 k : ℝ)) * Real.sqrt 3] := rfl

/-- Vertex `3` of `vertSide2ELEP k`. -/
@[simp] theorem vertSide2ELEP_three (k : ℕ) :
    vertSide2ELEP k 3 = !₂[-(3 + 3 * (uVert2 k : ℝ)), 2 * (mVert2 k : ℝ) * Real.sqrt 3] := rfl

private lemma vertSide2ELEP_edgeLength_zero (k : ℕ) :
    (vertSide2ELEP k).edgeLength 0 = 2 * Real.sqrt 3 := by
  have hsq : (vertSide2ELEP k).edgeLength 0 ^ 2 = (2 * Real.sqrt 3) ^ 2 := by
    rw [edgeLength_def, finRotate_apply, dist_eq_norm, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two]
    simp
  exact (sq_eq_sq₀ ((vertSide2ELEP k).edgeLength_nonneg 0) (by positivity)).mp hsq

private lemma vertSide2ELEP_edgeLength_one (k : ℕ) :
    (vertSide2ELEP k).edgeLength 1 = ((1 + 3 * uVert2 k).natAbs : ℝ) * Real.sqrt 3 := by
  have hu_pos : 0 < uVert2 k := (uVert2_pos_and_mVert2_pos k).1
  have hb_cast : ((1 + 3 * uVert2 k).natAbs : ℝ) = 1 + 3 * (uVert2 k : ℝ) := by
    have hZ := congrArg (Int.cast (R := ℝ)) (Int.natAbs_of_nonneg (by omega : 0 ≤ 1 + 3 * uVert2 k))
    simpa using hZ
  have hpellR : 3 * (uVert2 k : ℝ) ^ 2 = 2 * (mVert2 k : ℝ) ^ 2 + 1 := by
    exact_mod_cast three_mul_uVert2_sq_eq k
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq : (vertSide2ELEP k).edgeLength 1 ^ 2 =
      (((1 + 3 * uVert2 k).natAbs : ℝ) * Real.sqrt 3) ^ 2 := by
    rw [edgeLength_def, finRotate_apply, dist_eq_norm, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, hb_cast]
    simp only [Fin.reduceAdd, vertSide2ELEP_one, vertSide2ELEP_two, PiLp.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, zero_sub, even_two, Even.neg_pow]
    linear_combination -6 * hpellR +
      (4 * (mVert2 k : ℝ) ^ 2 - (1 + 3 * (uVert2 k : ℝ)) ^ 2) * h3
  exact (sq_eq_sq₀ ((vertSide2ELEP k).edgeLength_nonneg 1) (by positivity)).mp hsq

/-- Every `vertSide2ELEP k` (`k : ℕ`) is an Eisenstein lattice equable parallelogram. -/
theorem isELEP_vertSide2ELEP (k : ℕ) : IsELEP (vertSide2ELEP k) := by
  have hu_pos : (0 : ℝ) < uVert2 k := by exact_mod_cast (uVert2_pos_and_mVert2_pos k).1
  have h02 : (vertSide2ELEP k).edgeVec 0 + (vertSide2ELEP k).edgeVec 2 = 0 := by
    ext j; fin_cases j
    · simp [edgeVec_def, finRotate_apply]
    · simp [edgeVec_def, finRotate_apply]; ring
  have harea : stdPlaneOrientation.areaForm ((vertSide2ELEP k).edgeVec 0)
      ((vertSide2ELEP k).edgeVec 1) = 6 * (1 + (uVert2 k : ℝ)) * Real.sqrt 3 := by
    simp only [edgeVec_def, finRotate_apply, Fin.reduceAdd, vsub_eq_sub,
      stdPlaneOrientation_areaForm_apply, PiLp.sub_apply, vertSide2ELEP_zero, vertSide2ELEP_one,
      vertSide2ELEP_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hpara : IsParallelogram (vertSide2ELEP k) :=
    isParallelogram_of_vectors h02 (by rw [harea]; positivity)
  have hlat : IsEisensteinLatticePolygon (vertSide2ELEP k) := by
    rw [isEisensteinLatticePolygon_iff]
    intro i; fin_cases i
    · simpa using mem_eisensteinLattice_of_int_mul_sqrt_three 0 0
    · simpa using mem_eisensteinLattice_of_int_mul_sqrt_three 0 2
    · simpa [Int.cast_add, Int.cast_mul, Int.cast_ofNat] using
        mem_eisensteinLattice_of_int_mul_sqrt_three (-(3 + 3 * uVert2 k)) (2 + 2 * mVert2 k)
    · simpa [Int.cast_add, Int.cast_mul, Int.cast_ofNat] using
        mem_eisensteinLattice_of_int_mul_sqrt_three (-(3 + 3 * uVert2 k)) (2 * mVert2 k)
  have hb_cast : ((1 + 3 * uVert2 k).natAbs : ℝ) = 1 + 3 * (uVert2 k : ℝ) := by
    have hu_nn : 0 ≤ 1 + 3 * uVert2 k := by
      have := (uVert2_pos_and_mVert2_pos k).1; omega
    have hZ := congrArg (Int.cast (R := ℝ)) (Int.natAbs_of_nonneg hu_nn)
    simpa using hZ
  have heq : IsEquable (vertSide2ELEP k) := by
    rw [hpara.isEquable_iff_areaForm, harea, abs_of_pos (by positivity),
      vertSide2ELEP_edgeLength_zero, vertSide2ELEP_edgeLength_one, hb_cast]
    ring
  exact ⟨hpara, hlat, heq⟩

/-- Every `vertSide2ELEP k` (`k : ℕ`) has a vertical side (`edgeVec 0` has `x`-coordinate `0`). -/
theorem hasVerticalSide_vertSide2ELEP (k : ℕ) : HasVerticalSide (vertSide2ELEP k) := by
  refine ⟨0, ?_⟩
  simp [edgeVec_def, finRotate_apply]

/-- Every `vertSide2ELEP k` (`k : ℕ`) has side lengths `(2√3, (1 + 3u_k)√3)`. -/
theorem hasSideLengths_vertSide2ELEP (k : ℕ) :
    HasSideLengths (vertSide2ELEP k) 2 (1 + 3 * uVert2 k).natAbs := by
  rw [hasSideLengths_iff]; left
  simpa using And.intro (vertSide2ELEP_edgeLength_zero k) (vertSide2ELEP_edgeLength_one k)

/-- The first ELEP `vertSide2ELEP 0` ($n = 1$) is congruent to `rootELEP`. -/
theorem isCongruent_vertSide2ELEP_zero_rootELEP :
    IsCongruent (vertSide2ELEP 0) rootELEP :=
  isCongruent_of_isELEP_of_hasSideLengths (isELEP_vertSide2ELEP 0) isELEP_rootELEP
    (hasSideLengths_vertSide2ELEP 0) hasSideLengths_rootELEP

/-- Verification of rows $n = 1, \dots, 8$ (`k = 0, ..., 7`) of Table `\label{T:vs}` for
`(u_n, m_n, b_n, x_n, y_n)`. -/
theorem table_vs_rows_1_to_8 :
    (uVert2 0 = 1 ∧ mVert2 0 = 1 ∧ (1 + 3 * uVert2 0).natAbs = 4 ∧
      3 + 3 * uVert2 0 = 6 ∧ 2 * mVert2 0 = 2) ∧
    (uVert2 1 = 9 ∧ mVert2 1 = 11 ∧ (1 + 3 * uVert2 1).natAbs = 28 ∧
      3 + 3 * uVert2 1 = 30 ∧ 2 * mVert2 1 = 22) ∧
    (uVert2 2 = 89 ∧ mVert2 2 = 109 ∧ (1 + 3 * uVert2 2).natAbs = 268 ∧
      3 + 3 * uVert2 2 = 270 ∧ 2 * mVert2 2 = 218) ∧
    (uVert2 3 = 881 ∧ mVert2 3 = 1079 ∧ (1 + 3 * uVert2 3).natAbs = 2644 ∧
      3 + 3 * uVert2 3 = 2646 ∧ 2 * mVert2 3 = 2158) ∧
    (uVert2 4 = 8721 ∧ mVert2 4 = 10681 ∧ (1 + 3 * uVert2 4).natAbs = 26164 ∧
      3 + 3 * uVert2 4 = 26166 ∧ 2 * mVert2 4 = 21362) ∧
    (uVert2 5 = 86329 ∧ mVert2 5 = 105731 ∧ (1 + 3 * uVert2 5).natAbs = 258988 ∧
      3 + 3 * uVert2 5 = 258990 ∧ 2 * mVert2 5 = 211462) ∧
    (uVert2 6 = 854569 ∧ mVert2 6 = 1046629 ∧ (1 + 3 * uVert2 6).natAbs = 2563708 ∧
      3 + 3 * uVert2 6 = 2563710 ∧ 2 * mVert2 6 = 2093258) ∧
    (uVert2 7 = 8459361 ∧ mVert2 7 = 10360559 ∧ (1 + 3 * uVert2 7).natAbs = 25378084 ∧
      3 + 3 * uVert2 7 = 25378086 ∧ 2 * mVert2 7 = 20721118) := by
  norm_num [uVert2, mVert2]

/-- **Erratum 3 (`README.md#formalization-notes` #3)**: in Table `\label{T:vs}` row $n = 9$
(`k = 8`), where
$(u_9, m_9) = (83739041, 102558961)$, the true parameters are $b_9 = 1 + 3u_9 = 251217124$
(not $2486793150$) and $x_9 = 3 + 3u_9 = 251217126$ (not $2030458102$). -/
theorem erratum3_table_vs_row9 :
    uVert2 8 = 83739041 ∧ mVert2 8 = 102558961 ∧
      (1 + 3 * uVert2 8).natAbs = 251217124 ∧
      (1 + 3 * uVert2 8).natAbs ≠ 2486793150 ∧
      3 + 3 * uVert2 8 = 251217126 ∧
      3 + 3 * uVert2 8 ≠ 2030458102 ∧
      HasSideLengths (vertSide2ELEP 8) 2 251217124 ∧
      ¬ HasSideLengths (vertSide2ELEP 8) 2 2486793150 := by
  have hnum : uVert2 8 = 83739041 ∧ mVert2 8 = 102558961 ∧
      (1 + 3 * uVert2 8).natAbs = 251217124 ∧
      (1 + 3 * uVert2 8).natAbs ≠ 2486793150 ∧
      3 + 3 * uVert2 8 = 251217126 ∧
      3 + 3 * uVert2 8 ≠ 2030458102 := by
    norm_num [uVert2, mVert2]
  have hs := hasSideLengths_vertSide2ELEP 8
  rw [hnum.2.2.1] at hs
  refine ⟨hnum.1, hnum.2.1, hnum.2.2.1, hnum.2.2.2.1, hnum.2.2.2.2.1, hnum.2.2.2.2.2, hs, ?_⟩
  intro hbad
  rcases eq_of_hasSideLengths_eq hs hbad with ⟨_, h⟩ | ⟨h, _⟩ <;> omega

end VerticalSideTwo

/-! ### ELEPs with Vertical Side $4\sqrt{3}$ (`\label{E:verts4}`, `\eqref{E:notPell}`) -/

section VerticalSideFour

mutual
  /-- First coordinate sequence $w_{A,k}$ ($k \ge 0$, corresponding to $n = k + 1$ in Table
  `\label{T:vs1}`) of positive integer solutions to $132w^2 + 36w + 1 = y^2$ starting at
  $(1, 13)$. -/
  def wVert4A : ℕ → ℤ
    | 0 => 1
    | k + 1 => 23 * wVert4A k + 2 * yVert4A k + 3

  /-- Second coordinate sequence $y_{A,k}$ ($k \ge 0$, corresponding to $n = k + 1$ in Table
  `\label{T:vs1}`) of positive integer solutions to $132w^2 + 36w + 1 = y^2$ starting at
  $(1, 13)$. -/
  def yVert4A : ℕ → ℤ
    | 0 => 13
    | k + 1 => 264 * wVert4A k + 23 * yVert4A k + 36
end

mutual
  /-- First coordinate sequence $w_{B,k}$ ($k \ge 0$, corresponding to $n = k + 1$ in Table
  `\label{T:vs2}`) of positive integer solutions to $132w^2 + 36w + 1 = y^2$ starting at
  $(5, 59)$. -/
  def wVert4B : ℕ → ℤ
    | 0 => 5
    | k + 1 => 23 * wVert4B k + 2 * yVert4B k + 3

  /-- Second coordinate sequence $y_{B,k}$ ($k \ge 0$, corresponding to $n = k + 1$ in Table
  `\label{T:vs2}`) of positive integer solutions to $132w^2 + 36w + 1 = y^2$ starting at
  $(5, 59)$. -/
  def yVert4B : ℕ → ℤ
    | 0 => 59
    | k + 1 => 264 * wVert4B k + 23 * yVert4B k + 36
end

/-- Base value `wVert4A 0 = 1`. -/
@[simp] theorem wVert4A_zero : wVert4A 0 = 1 := rfl

/-- Base value `yVert4A 0 = 13`. -/
@[simp] theorem yVert4A_zero : yVert4A 0 = 13 := rfl

/-- Step recurrence `wVert4A (k + 1) = 23 * wVert4A k + 2 * yVert4A k + 3`. -/
@[simp] theorem wVert4A_succ (k : ℕ) :
    wVert4A (k + 1) = 23 * wVert4A k + 2 * yVert4A k + 3 := rfl

/-- Step recurrence `yVert4A (k + 1) = 264 * wVert4A k + 23 * yVert4A k + 36`. -/
@[simp] theorem yVert4A_succ (k : ℕ) :
    yVert4A (k + 1) = 264 * wVert4A k + 23 * yVert4A k + 36 := rfl

/-- Base value `wVert4B 0 = 5`. -/
@[simp] theorem wVert4B_zero : wVert4B 0 = 5 := rfl

/-- Base value `yVert4B 0 = 59`. -/
@[simp] theorem yVert4B_zero : yVert4B 0 = 59 := rfl

/-- Step recurrence `wVert4B (k + 1) = 23 * wVert4B k + 2 * yVert4B k + 3`. -/
@[simp] theorem wVert4B_succ (k : ℕ) :
    wVert4B (k + 1) = 23 * wVert4B k + 2 * yVert4B k + 3 := rfl

/-- Step recurrence `yVert4B (k + 1) = 264 * wVert4B k + 23 * yVert4B k + 36`. -/
@[simp] theorem yVert4B_succ (k : ℕ) :
    yVert4B (k + 1) = 264 * wVert4B k + 23 * yVert4B k + 36 := rfl

/-- Positivity of `(wVert4A k, yVert4A k)` for all `k : ℕ`. -/
theorem wVert4A_pos_and_yVert4A_pos (k : ℕ) : 0 < wVert4A k ∧ 0 < yVert4A k := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨hw, hy⟩ := ih
    rw [wVert4A_succ, yVert4A_succ]
    exact ⟨by linarith, by linarith⟩

/-- Positivity of `(wVert4B k, yVert4B k)` for all `k : ℕ`. -/
theorem wVert4B_pos_and_yVert4B_pos (k : ℕ) : 0 < wVert4B k ∧ 0 < yVert4B k := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨hw, hy⟩ := ih
    rw [wVert4B_succ, yVert4B_succ]
    exact ⟨by linarith, by linarith⟩

/-- Every pair `(wVert4A k, yVert4A k)` satisfies `132 * w ^ 2 + 36 * w + 1 = y ^ 2`
(`\eqref{E:notPell}`). -/
theorem notPell_vert4A (k : ℕ) :
    132 * wVert4A k ^ 2 + 36 * wVert4A k + 1 = yVert4A k ^ 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [wVert4A_succ, yVert4A_succ]
    linear_combination ih

/-- Every pair `(wVert4B k, yVert4B k)` satisfies `132 * w ^ 2 + 36 * w + 1 = y ^ 2`
(`\eqref{E:notPell}`). -/
theorem notPell_vert4B (k : ℕ) :
    132 * wVert4B k ^ 2 + 36 * wVert4B k + 1 = yVert4B k ^ 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [wVert4B_succ, yVert4B_succ]
    linear_combination ih

/-- Complete classification of positive integer solutions to $132w^2 + 36w + 1 = y^2$
(`\eqref{E:notPell}`): every positive integer solution `(w, y)` lies in either
`(wVert4A k, yVert4A k)` or `(wVert4B k, yVert4B k)` for some `k : ℕ`. -/
theorem exists_vert4Seq_of_notPell {w y : ℤ} (hw : 0 < w) (hy : 0 < y)
    (heq : 132 * w ^ 2 + 36 * w + 1 = y ^ 2) :
    ∃ k : ℕ, (w = wVert4A k ∧ y = yVert4A k) ∨ (w = wVert4B k ∧ y = yVert4B k) := by
  have hdesc : ∀ n : ℕ, ∀ w y : ℤ, w.natAbs = n → 0 < w → 0 < y →
      132 * w ^ 2 + 36 * w + 1 = y ^ 2 →
      ∃ k : ℕ, (w = wVert4A k ∧ y = yVert4A k) ∨ (w = wVert4B k ∧ y = yVert4B k) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro w y hn hw hy heq
      by_cases hw5 : w ≤ 5
      · interval_cases w
        · have hy13 : y = 13 := by nlinarith
          exact ⟨0, Or.inl ⟨rfl, hy13⟩⟩
        · exfalso
          rcases show y ≤ 24 ∨ 25 ≤ y by omega with hy24 | hy25 <;> nlinarith
        · exfalso
          rcases show y ≤ 36 ∨ 37 ≤ y by omega with hy36 | hy37 <;> nlinarith
        · exfalso
          rcases show y ≤ 47 ∨ 48 ≤ y by omega with hy47 | hy48 <;> nlinarith
        · have hy59 : y = 59 := by nlinarith
          exact ⟨0, Or.inr ⟨rfl, hy59⟩⟩
      · have hw6 : 6 ≤ w := by omega
        let w' : ℤ := 23 * w - 2 * y + 3
        let y' : ℤ := -264 * w + 23 * y - 36
        have heq' : 132 * w' ^ 2 + 36 * w' + 1 = y' ^ 2 := by
          dsimp [w', y']; linear_combination heq
        have hw'_pos : 0 < w' := by
          dsimp [w']; nlinarith
        have hw'_lt : w' < w := by
          dsimp [w']; nlinarith
        have hy'_pos : 0 < y' := by
          dsimp [y']; nlinarith
        have hn' : w'.natAbs < n := by omega
        obtain ⟨k, hcase⟩ := ih w'.natAbs hn' w' y' rfl hw'_pos hy'_pos heq'
        rcases hcase with ⟨hkw, hky⟩ | ⟨hkw, hky⟩
        · refine ⟨k + 1, Or.inl ⟨?_, ?_⟩⟩
          · rw [wVert4A_succ, ← hkw, ← hky]; dsimp [w', y']; ring
          · rw [yVert4A_succ, ← hkw, ← hky]; dsimp [w', y']; ring
        · refine ⟨k + 1, Or.inr ⟨?_, ?_⟩⟩
          · rw [wVert4B_succ, ← hkw, ← hky]; dsimp [w', y']; ring
          · rw [yVert4B_succ, ← hkw, ← hky]; dsimp [w', y']; ring
  exact hdesc w.natAbs w y rfl hw hy heq

private noncomputable def vertSide4Polygon (w y : ℤ) : Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  ⟨![!₂[0, 0],
    !₂[0, 4 * Real.sqrt 3],
    !₂[-(6 * (w : ℝ) + 3), (4 + (y : ℝ)) * Real.sqrt 3],
    !₂[-(6 * (w : ℝ) + 3), (y : ℝ) * Real.sqrt 3]]⟩

/-- The `k`-th ELEP (`k ≥ 0`, corresponding to $n = k + 1$ in Table `\label{T:vs1}`) from the
first sequence of Example `\label{E:verts4}` with vertical side $OA$ of length $4\sqrt{3}$. -/
noncomputable def vertSide4AELEP (k : ℕ) : Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  ⟨![!₂[0, 0],
    !₂[0, 4 * Real.sqrt 3],
    !₂[-(6 * (wVert4A k : ℝ) + 3), (4 + (yVert4A k : ℝ)) * Real.sqrt 3],
    !₂[-(6 * (wVert4A k : ℝ) + 3), (yVert4A k : ℝ) * Real.sqrt 3]]⟩

/-- Definitional unfolding of `vertSide4AELEP`. -/
theorem vertSide4AELEP_def (k : ℕ) :
    vertSide4AELEP k =
      ⟨![!₂[0, 0],
        !₂[0, 4 * Real.sqrt 3],
        !₂[-(6 * (wVert4A k : ℝ) + 3), (4 + (yVert4A k : ℝ)) * Real.sqrt 3],
        !₂[-(6 * (wVert4A k : ℝ) + 3), (yVert4A k : ℝ) * Real.sqrt 3]]⟩ := rfl

/-- The `k`-th ELEP (`k ≥ 0`, corresponding to $n = k + 1$ in Table `\label{T:vs2}`) from the
second sequence of Example `\label{E:verts4}` with vertical side $OA$ of length $4\sqrt{3}$. -/
noncomputable def vertSide4BELEP (k : ℕ) : Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  ⟨![!₂[0, 0],
    !₂[0, 4 * Real.sqrt 3],
    !₂[-(6 * (wVert4B k : ℝ) + 3), (4 + (yVert4B k : ℝ)) * Real.sqrt 3],
    !₂[-(6 * (wVert4B k : ℝ) + 3), (yVert4B k : ℝ) * Real.sqrt 3]]⟩

/-- Definitional unfolding of `vertSide4BELEP`. -/
theorem vertSide4BELEP_def (k : ℕ) :
    vertSide4BELEP k =
      ⟨![!₂[0, 0],
        !₂[0, 4 * Real.sqrt 3],
        !₂[-(6 * (wVert4B k : ℝ) + 3), (4 + (yVert4B k : ℝ)) * Real.sqrt 3],
        !₂[-(6 * (wVert4B k : ℝ) + 3), (yVert4B k : ℝ) * Real.sqrt 3]]⟩ := rfl

/-- Vertex `0` of `vertSide4AELEP k` is `(0, 0)`. -/
@[simp] theorem vertSide4AELEP_zero (k : ℕ) : vertSide4AELEP k 0 = !₂[0, 0] := rfl

/-- Vertex `1` of `vertSide4AELEP k` is `(0, 4√3)`. -/
@[simp] theorem vertSide4AELEP_one (k : ℕ) : vertSide4AELEP k 1 = !₂[0, 4 * Real.sqrt 3] := rfl

/-- Vertex `2` of `vertSide4AELEP k`. -/
@[simp] theorem vertSide4AELEP_two (k : ℕ) :
    vertSide4AELEP k 2 = !₂[-(6 * (wVert4A k : ℝ) + 3), (4 + (yVert4A k : ℝ)) * Real.sqrt 3] := rfl

/-- Vertex `3` of `vertSide4AELEP k`. -/
@[simp] theorem vertSide4AELEP_three (k : ℕ) :
    vertSide4AELEP k 3 = !₂[-(6 * (wVert4A k : ℝ) + 3), (yVert4A k : ℝ) * Real.sqrt 3] := rfl

/-- Vertex `0` of `vertSide4BELEP k` is `(0, 0)`. -/
@[simp] theorem vertSide4BELEP_zero (k : ℕ) : vertSide4BELEP k 0 = !₂[0, 0] := rfl

/-- Vertex `1` of `vertSide4BELEP k` is `(0, 4√3)`. -/
@[simp] theorem vertSide4BELEP_one (k : ℕ) : vertSide4BELEP k 1 = !₂[0, 4 * Real.sqrt 3] := rfl

/-- Vertex `2` of `vertSide4BELEP k`. -/
@[simp] theorem vertSide4BELEP_two (k : ℕ) :
    vertSide4BELEP k 2 = !₂[-(6 * (wVert4B k : ℝ) + 3), (4 + (yVert4B k : ℝ)) * Real.sqrt 3] := rfl

/-- Vertex `3` of `vertSide4BELEP k`. -/
@[simp] theorem vertSide4BELEP_three (k : ℕ) :
    vertSide4BELEP k 3 = !₂[-(6 * (wVert4B k : ℝ) + 3), (yVert4B k : ℝ) * Real.sqrt 3] := rfl

private lemma vertSide4Polygon_props {w y : ℤ} (hw : 0 < w)
    (heq : 132 * w ^ 2 + 36 * w + 1 = y ^ 2) :
    IsELEP (vertSide4Polygon w y) ∧ HasVerticalSide (vertSide4Polygon w y) ∧
      HasSideLengths (vertSide4Polygon w y) 4 (12 * w + 2).natAbs := by
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw
  have hb_cast : ((12 * w + 2).natAbs : ℝ) = 12 * (w : ℝ) + 2 := by
    have hZ := congrArg (Int.cast (R := ℝ)) (Int.natAbs_of_nonneg (by omega : 0 ≤ 12 * w + 2))
    simpa using hZ
  have hnotPellR : 132 * (w : ℝ) ^ 2 + 36 * (w : ℝ) + 1 = (y : ℝ) ^ 2 := by exact_mod_cast heq
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have he0 : (vertSide4Polygon w y).edgeLength 0 = 4 * Real.sqrt 3 := by
    have hsq : (vertSide4Polygon w y).edgeLength 0 ^ 2 = (4 * Real.sqrt 3) ^ 2 := by
      rw [edgeLength_def, finRotate_apply, dist_eq_norm, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_two]
      simp [vertSide4Polygon]
    exact (sq_eq_sq₀ ((vertSide4Polygon w y).edgeLength_nonneg 0) (by positivity)).mp hsq
  have he1 : (vertSide4Polygon w y).edgeLength 1 = ((12 * w + 2).natAbs : ℝ) * Real.sqrt 3 := by
    have hsq : (vertSide4Polygon w y).edgeLength 1 ^ 2 =
        (((12 * w + 2).natAbs : ℝ) * Real.sqrt 3) ^ 2 := by
      rw [edgeLength_def, finRotate_apply, dist_eq_norm, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_two, hb_cast]
      simp [vertSide4Polygon]
      linear_combination -3 * hnotPellR + ((y : ℝ) ^ 2 - (12 * (w : ℝ) + 2) ^ 2) * h3
    exact (sq_eq_sq₀ ((vertSide4Polygon w y).edgeLength_nonneg 1) (by positivity)).mp hsq
  have h02 : (vertSide4Polygon w y).edgeVec 0 + (vertSide4Polygon w y).edgeVec 2 = 0 := by
    ext j; fin_cases j
    · simp [vertSide4Polygon, edgeVec_def, finRotate_apply]
    · simp [vertSide4Polygon, edgeVec_def, finRotate_apply]; ring
  have harea : stdPlaneOrientation.areaForm ((vertSide4Polygon w y).edgeVec 0)
      ((vertSide4Polygon w y).edgeVec 1) = 12 * (1 + 2 * (w : ℝ)) * Real.sqrt 3 := by
    simp [vertSide4Polygon, edgeVec_def, finRotate_apply, stdPlaneOrientation_areaForm_apply]
    ring
  have hpara : IsParallelogram (vertSide4Polygon w y) :=
    isParallelogram_of_vectors h02 (by rw [harea]; positivity)
  have hlat : IsEisensteinLatticePolygon (vertSide4Polygon w y) := by
    rw [isEisensteinLatticePolygon_iff]
    intro i; fin_cases i
    · simpa [vertSide4Polygon] using mem_eisensteinLattice_of_int_mul_sqrt_three 0 0
    · simpa [vertSide4Polygon] using mem_eisensteinLattice_of_int_mul_sqrt_three 0 4
    · simpa [vertSide4Polygon, Int.cast_add, Int.cast_mul, Int.cast_ofNat] using
        mem_eisensteinLattice_of_int_mul_sqrt_three (-(6 * w + 3)) (4 + y)
    · simpa [vertSide4Polygon, Int.cast_add, Int.cast_mul, Int.cast_ofNat] using
        mem_eisensteinLattice_of_int_mul_sqrt_three (-(6 * w + 3)) y
  have hequ : IsEquable (vertSide4Polygon w y) := by
    rw [hpara.isEquable_iff_areaForm, harea, abs_of_pos (by positivity), he0, he1, hb_cast]
    ring
  refine ⟨⟨hpara, hlat, hequ⟩, ⟨0, ?_⟩, hasSideLengths_iff.mpr (Or.inl ⟨he0, he1⟩)⟩
  simp [vertSide4Polygon, edgeVec_def, finRotate_apply]

/-- Every `vertSide4AELEP k` (`k : ℕ`) is an Eisenstein lattice equable parallelogram. -/
theorem isELEP_vertSide4AELEP (k : ℕ) : IsELEP (vertSide4AELEP k) :=
  (vertSide4Polygon_props (wVert4A_pos_and_yVert4A_pos k).1 (notPell_vert4A k)).1

/-- Every `vertSide4BELEP k` (`k : ℕ`) is an Eisenstein lattice equable parallelogram. -/
theorem isELEP_vertSide4BELEP (k : ℕ) : IsELEP (vertSide4BELEP k) :=
  (vertSide4Polygon_props (wVert4B_pos_and_yVert4B_pos k).1 (notPell_vert4B k)).1

/-- Every `vertSide4AELEP k` (`k : ℕ`) has a vertical side. -/
theorem hasVerticalSide_vertSide4AELEP (k : ℕ) : HasVerticalSide (vertSide4AELEP k) :=
  (vertSide4Polygon_props (wVert4A_pos_and_yVert4A_pos k).1 (notPell_vert4A k)).2.1

/-- Every `vertSide4BELEP k` (`k : ℕ`) has a vertical side. -/
theorem hasVerticalSide_vertSide4BELEP (k : ℕ) : HasVerticalSide (vertSide4BELEP k) :=
  (vertSide4Polygon_props (wVert4B_pos_and_yVert4B_pos k).1 (notPell_vert4B k)).2.1

/-- Every `vertSide4AELEP k` (`k : ℕ`) has side lengths `(4√3, (12w_{A,k} + 2)√3)`. -/
theorem hasSideLengths_vertSide4AELEP (k : ℕ) :
    HasSideLengths (vertSide4AELEP k) 4 (12 * wVert4A k + 2).natAbs :=
  (vertSide4Polygon_props (wVert4A_pos_and_yVert4A_pos k).1 (notPell_vert4A k)).2.2

/-- Every `vertSide4BELEP k` (`k : ℕ`) has side lengths `(4√3, (12w_{B,k} + 2)√3)`. -/
theorem hasSideLengths_vertSide4BELEP (k : ℕ) :
    HasSideLengths (vertSide4BELEP k) 4 (12 * wVert4B k + 2).natAbs :=
  (vertSide4Polygon_props (wVert4B_pos_and_yVert4B_pos k).1 (notPell_vert4B k)).2.2

/-- Verification of rows $n = 1, \dots, 6$ (`k = 0, ..., 5`) of Table `\label{T:vs1}` for
`(w_n, y_n, b_n, x_n)`. -/
theorem table_vs1_rows_1_to_6 :
    (wVert4A 0 = 1 ∧ yVert4A 0 = 13 ∧ (12 * wVert4A 0 + 2).natAbs = 14 ∧
      6 * wVert4A 0 + 3 = 9) ∧
    (wVert4A 1 = 52 ∧ yVert4A 1 = 599 ∧ (12 * wVert4A 1 + 2).natAbs = 626 ∧
      6 * wVert4A 1 + 3 = 315) ∧
    (wVert4A 2 = 2397 ∧ yVert4A 2 = 27541 ∧ (12 * wVert4A 2 + 2).natAbs = 28766 ∧
      6 * wVert4A 2 + 3 = 14385) ∧
    (wVert4A 3 = 110216 ∧ yVert4A 3 = 1266287 ∧ (12 * wVert4A 3 + 2).natAbs = 1322594 ∧
      6 * wVert4A 3 + 3 = 661299) ∧
    (wVert4A 4 = 5067545 ∧ yVert4A 4 = 58221661 ∧ (12 * wVert4A 4 + 2).natAbs = 60810542 ∧
      6 * wVert4A 4 + 3 = 30405273) ∧
    (wVert4A 5 = 232996860 ∧ yVert4A 5 = 2676930119 ∧ (12 * wVert4A 5 + 2).natAbs = 2795962322 ∧
      6 * wVert4A 5 + 3 = 1397981163) := by
  norm_num [wVert4A, yVert4A]

/-- Verification of rows $n = 2, \dots, 6$ (`k = 1, ..., 5`) of Table `\label{T:vs2}` for
`(w_n, y_n, b_n, x_n)`. -/
theorem table_vs2_rows_2_to_6 :
    (wVert4B 1 = 236 ∧ yVert4B 1 = 2713 ∧ (12 * wVert4B 1 + 2).natAbs = 2834 ∧
      6 * wVert4B 1 + 3 = 1419) ∧
    (wVert4B 2 = 10857 ∧ yVert4B 2 = 124739 ∧ (12 * wVert4B 2 + 2).natAbs = 130286 ∧
      6 * wVert4B 2 + 3 = 65145) ∧
    (wVert4B 3 = 499192 ∧ yVert4B 3 = 5735281 ∧ (12 * wVert4B 3 + 2).natAbs = 5990306 ∧
      6 * wVert4B 3 + 3 = 2995155) ∧
    (wVert4B 4 = 22951981 ∧ yVert4B 4 = 263698187 ∧ (12 * wVert4B 4 + 2).natAbs = 275423774 ∧
      6 * wVert4B 4 + 3 = 137711889) ∧
    (wVert4B 5 = 1055291940 ∧ yVert4B 5 = 12124381321 ∧ (12 * wVert4B 5 + 2).natAbs = 12663503282 ∧
      6 * wVert4B 5 + 3 = 6331751643) := by
  norm_num [wVert4B, yVert4B]

/-- **Erratum 4 (`README.md#formalization-notes` #4)**: in Table `\label{T:vs2}` row $n = 1$
(`k = 0`), where
$(w_1, y_1) = (5, 59)$, the true parameter is $x_1 = 6w_1 + 3 = 33$ (not $18$). -/
theorem erratum4_table_vs2_row1 :
    wVert4B 0 = 5 ∧ yVert4B 0 = 59 ∧
      (12 * wVert4B 0 + 2).natAbs = 62 ∧
      6 * wVert4B 0 + 3 = 33 ∧
      6 * wVert4B 0 + 3 ≠ 18 ∧
      (vertSide4BELEP 0 3) 0 = -33 ∧
      (vertSide4BELEP 0 3) 0 ≠ -18 := by
  refine ⟨rfl, rfl, by decide, by decide, by decide, ?_, ?_⟩ <;>
    simp [vertSide4BELEP_three] <;> norm_num

end VerticalSideFour

/-! ### Classification Theorem and Erratum 5 -/

section ClassificationTheorem

private lemma pos_snd_of_hasSideLengths {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    {a b : ℕ} (hELEP : IsELEP poly) (hs : HasSideLengths poly a b) : 0 < b := by
  rcases hasSideLengths_iff.mp hs with ⟨_, h1⟩ | ⟨h0, _⟩
  · have hp := hELEP.isParallelogram.edgeLength_pos 1
    rw [h1] at hp
    exact Nat.cast_pos.mp (pos_of_mul_pos_left hp (by positivity))
  · have hp := hELEP.isParallelogram.edgeLength_pos 0
    rw [h0] at hp
    exact Nat.cast_pos.mp (pos_of_mul_pos_left hp (by positivity))

/-- **Theorem `\label{T:vers}` (case $a = 2$)**: every ELEP `poly` having a side of length
$2\sqrt{3}$ (`HasSideLengths poly 2 b`) is congruent to `vertSide2ELEP k` for some `k : ℕ`. -/
theorem exists_isCongruent_vertSide2ELEP_of_hasSideLengths_two
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4} {b : ℕ}
    (hELEP : IsELEP poly) (hs : HasSideLengths poly 2 b) :
    ∃ k : ℕ, IsCongruent poly (vertSide2ELEP k) := by
  have hb_pos : 0 < b := pos_snd_of_hasSideLengths hELEP hs
  obtain ⟨h3dvd, ⟨w, hw_sq⟩, _⟩ := three_dvd_add_and_diag_sq_of_isELEP hELEP hs
  have hb_mod3 : b % 3 = 1 := by omega
  let u : ℤ := ((b - 1) / 3 : ℕ)
  have hb_eq_u : (b : ℤ) = 3 * u + 1 := by dsimp [u]; omega
  have hu_pos : 0 < u := by
    by_contra h0
    have hu0 : u = 0 := by dsimp [u] at h0 ⊢; omega
    rw [hb_eq_u, hu0] at hw_sq
    norm_num at hw_sq
    nlinarith [mul_self_nonneg w]
  have hw_fac : w ^ 2 = (6 : ℤ) ^ 2 * (2 * (3 * u ^ 2 - 1)) := by
    rw [sq, ← hw_sq, hb_eq_u]; ring
  obtain ⟨m₁, rfl⟩ := (Int.pow_dvd_pow_iff two_ne_zero).mp
    (⟨2 * (3 * u ^ 2 - 1), hw_fac⟩ : (6 : ℤ) ^ 2 ∣ w ^ 2)
  have hm₁_sq : m₁ ^ 2 = 2 * (3 * u ^ 2 - 1) := by
    apply mul_left_cancel₀ (by decide : (36 : ℤ) ≠ 0)
    linear_combination hw_fac
  obtain ⟨m', rfl⟩ := Int.prime_two.dvd_of_dvd_pow
    (⟨3 * u ^ 2 - 1, hm₁_sq⟩ : (2 : ℤ) ∣ m₁ ^ 2)
  have hpell : 3 * u ^ 2 = 2 * (m'.natAbs : ℤ) ^ 2 + 1 := by
    have hZ : 4 * m' ^ 2 = 2 * (3 * u ^ 2 - 1) := by linear_combination hm₁_sq
    rw [← sq_abs m', Int.abs_eq_natAbs] at hZ
    linarith
  have hm_pos : 0 < (m'.natAbs : ℤ) := by
    by_contra h0
    have hm0 : (m'.natAbs : ℤ) = 0 := by omega
    rw [hm0] at hpell; nlinarith
  obtain ⟨k, hku, _⟩ := exists_uVert2_mVert2_of_eq hu_pos hm_pos hpell
  have hb_k : b = (1 + 3 * uVert2 k).natAbs := by
    have hZ : (b : ℤ) = ((1 + 3 * uVert2 k).natAbs : ℤ) := by
      rw [Int.natAbs_of_nonneg (by omega), ← hku]; omega
    exact_mod_cast hZ
  have hsk := hasSideLengths_vertSide2ELEP k
  rw [← hb_k] at hsk
  exact ⟨k, isCongruent_of_isELEP_of_hasSideLengths hELEP (isELEP_vertSide2ELEP k) hs hsk⟩

/-- **Theorem `\label{T:vers}` (repaired case $a = 4$)**: every ELEP `poly` having a side of
length $4\sqrt{3}$ (`HasSideLengths poly 4 b`) is either congruent to `rootELEP` (with
$b = 2$) or congruent to `vertSide4AELEP k` or `vertSide4BELEP k` for some `k : ℕ`. -/
theorem exists_isCongruent_vertSide4ELEP_or_rootELEP_of_hasSideLengths_four
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4} {b : ℕ}
    (hELEP : IsELEP poly) (hs : HasSideLengths poly 4 b) :
    IsCongruent poly rootELEP ∨
      ∃ k : ℕ, IsCongruent poly (vertSide4AELEP k) ∨ IsCongruent poly (vertSide4BELEP k) := by
  by_cases hb2 : b = 2
  · subst hb2
    exact Or.inl (isCongruent_of_isELEP_of_hasSideLengths
      hELEP isELEP_rootELEP hs.symm hasSideLengths_rootELEP)
  · have hb_pos : 0 < b := pos_snd_of_hasSideLengths hELEP hs
    have hb_even : Even b := (even_sideLengths_of_isELEP hELEP hs).2
    have hb_ne4 : b ≠ 4 := fun h4 ↦ by
      subst h4
      rcases hasSideLengths_iff.mp hs with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
        exact no_eisenstein_rhombus hELEP (h0.trans h1.symm)
    have hb_gt4 : 4 < b := by obtain ⟨t, ht⟩ := hb_even; omega
    have hmemT : (4, b) ∈ mathcalT :=
      (mem_mathcalT_iff_exists_isELEP (by decide : 0 < 4) hb_gt4).mpr ⟨poly, hELEP, hs⟩
    obtain ⟨q, r, hq4, hbr, _, _, hqr_cop, _, _⟩ := existsUnique_st_of_mem_mathcalT hmemT
    have hq2 : q = 2 := by omega
    subst hq2
    have hr_odd : Odd r := by
      rw [← Nat.not_even_iff_odd]
      intro hr_ev
      exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2) dvd_rfl
        (even_iff_two_dvd.mp hr_ev) hqr_cop
    obtain ⟨v, hv⟩ := hr_odd
    obtain ⟨_, ⟨m₀, hm₀⟩, _⟩ := three_dvd_add_and_diag_sq_of_isELEP hELEP hs
    have hm₀_fac : m₀ ^ 2 = 4 ^ 2 * (3 * (44 * (v : ℤ) ^ 2 + 36 * (v : ℤ) + 3)) := by
      have hbrZ : (b : ℤ) = 2 * (2 * (v : ℤ) + 1) := by
        exact_mod_cast (by omega : b = 2 * (2 * v + 1))
      rw [sq, ← hm₀, hbrZ]; ring
    obtain ⟨m₁, rfl⟩ := (Int.pow_dvd_pow_iff two_ne_zero).mp
      (⟨3 * (44 * (v : ℤ) ^ 2 + 36 * (v : ℤ) + 3), hm₀_fac⟩ : (4 : ℤ) ^ 2 ∣ m₀ ^ 2)
    have hm₁_sq : m₁ ^ 2 = 3 * (44 * (v : ℤ) ^ 2 + 36 * (v : ℤ) + 3) := by
      apply mul_left_cancel₀ (by decide : (4 : ℤ) ^ 2 ≠ 0); linear_combination hm₀_fac
    have h3_dvd_v : 3 ∣ v := by
      obtain ⟨m₂, hm₂⟩ := Int.prime_three.dvd_of_dvd_pow
        (⟨44 * (v : ℤ) ^ 2 + 36 * (v : ℤ) + 3, hm₁_sq⟩ : (3 : ℤ) ∣ m₁ ^ 2)
      have hm₂_sq : 3 * m₂ ^ 2 = 44 * (v : ℤ) ^ 2 + 36 * (v : ℤ) + 3 := by
        apply mul_left_cancel₀ (by decide : (3 : ℤ) ≠ 0)
        have : (3 * m₂) ^ 2 = m₁ ^ 2 := by rw [← hm₂]
        linear_combination this + hm₁_sq
      have h3_v2 : (3 : ℤ) ∣ 44 * (v : ℤ) ^ 2 :=
        ⟨m₂ ^ 2 - 12 * (v : ℤ) - 1, by linarith⟩
      have h3_v2' : 3 ∣ 44 * v ^ 2 := by exact_mod_cast h3_v2
      exact Nat.prime_three.dvd_of_dvd_pow
        ((Nat.prime_three.dvd_mul.mp h3_v2').resolve_left (by decide))
    obtain ⟨wN, rfl⟩ := h3_dvd_v
    let w : ℤ := (wN : ℤ)
    have hwN_pos : 0 < wN := by omega
    have hw_pos : 0 < w := Int.ofNat_lt.mpr hwN_pos
    have hm₁_fac : m₁ ^ 2 = (3 : ℤ) ^ 2 * (132 * w ^ 2 + 36 * w + 1) := by
      dsimp [w]; push_cast at hm₁_sq; linear_combination hm₁_sq
    obtain ⟨y', rfl⟩ := (Int.pow_dvd_pow_iff two_ne_zero).mp
      (⟨132 * w ^ 2 + 36 * w + 1, hm₁_fac⟩ : (3 : ℤ) ^ 2 ∣ m₁ ^ 2)
    let y : ℤ := (y'.natAbs : ℤ)
    have hnotPell : 132 * w ^ 2 + 36 * w + 1 = y ^ 2 := by
      have hZ : 9 * y' ^ 2 = 9 * (132 * w ^ 2 + 36 * w + 1) := by linear_combination hm₁_fac
      dsimp [y]; rw [← sq_abs y', Int.abs_eq_natAbs] at hZ; linarith
    have hy_pos : 0 < y := by dsimp [y]; nlinarith
    have hb_eq_w : b = (12 * w + 2).natAbs := by
      have hZ : (b : ℤ) = ((12 * w + 2).natAbs : ℤ) := by
        rw [Int.natAbs_of_nonneg (by omega)]; dsimp [w]; omega
      exact_mod_cast hZ
    obtain ⟨k, hcase⟩ := exists_vert4Seq_of_notPell hw_pos hy_pos hnotPell
    refine Or.inr ⟨k, ?_⟩
    rcases hcase with ⟨hkw, _⟩ | ⟨hkw, _⟩
    · have hsk := hasSideLengths_vertSide4AELEP k
      rw [← hkw, ← hb_eq_w] at hsk
      exact Or.inl
        (isCongruent_of_isELEP_of_hasSideLengths hELEP (isELEP_vertSide4AELEP k) hs hsk)
    · have hsk := hasSideLengths_vertSide4BELEP k
      rw [← hkw, ← hb_eq_w] at hsk
      exact Or.inr
        (isCongruent_of_isELEP_of_hasSideLengths hELEP (isELEP_vertSide4BELEP k) hs hsk)

/-- **Erratum 5 (`README.md#formalization-notes` #5)**: `rootELEP` is an ELEP with side lengths
`(4√3, 2√3)`
(`HasSideLengths rootELEP 4 2`), yet it is not congruent to any member of either $4\sqrt{3}$
family `vertSide4AELEP k` or `vertSide4BELEP k` (whose second side-length coefficients satisfy
$b_k \ge 14$ and $b_k \ge 62$, respectively). -/
theorem erratum5_rootELEP_has_side_four_not_in_verts4 :
    IsELEP rootELEP ∧ HasSideLengths rootELEP 4 2 ∧
      ∀ k : ℕ, ¬ IsCongruent rootELEP (vertSide4AELEP k) ∧
        ¬ IsCongruent rootELEP (vertSide4BELEP k) := by
  refine ⟨isELEP_rootELEP, hasSideLengths_rootELEP.symm, fun k ↦ ⟨?_, ?_⟩⟩
  · intro hcong
    have hs := (hcong.hasSideLengths_iff isELEP_rootELEP.isParallelogram).mpr
      (hasSideLengths_vertSide4AELEP k)
    have hw := (wVert4A_pos_and_yVert4A_pos k).1
    rcases eq_of_hasSideLengths_eq hasSideLengths_rootELEP hs with ⟨_, h⟩ | ⟨h, _⟩ <;> omega
  · intro hcong
    have hs := (hcong.hasSideLengths_iff isELEP_rootELEP.isParallelogram).mpr
      (hasSideLengths_vertSide4BELEP k)
    have hw := (wVert4B_pos_and_yVert4B_pos k).1
    rcases eq_of_hasSideLengths_eq hasSideLengths_rootELEP hs with ⟨_, h⟩ | ⟨h, _⟩ <;> omega

/-- **Theorem `\label{T:vers}` (vertical-side classification)**: every ELEP `poly` having a
vertical side (`HasVerticalSide poly`) has a side of length $2\sqrt{3}$ or $4\sqrt{3}$ and is
congruent to `vertSide2ELEP k`, `vertSide4AELEP k`, or `vertSide4BELEP k` for some `k : ℕ`. -/
theorem hasVerticalSide_isELEP_classification
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (hELEP : IsELEP poly) (hvert : HasVerticalSide poly) :
    (∃ b : ℕ, 0 < b ∧ (HasSideLengths poly 2 b ∨ HasSideLengths poly 4 b)) ∧
      ∃ k : ℕ,
        IsCongruent poly (vertSide2ELEP k) ∨
          IsCongruent poly (vertSide4AELEP k) ∨
          IsCongruent poly (vertSide4BELEP k) := by
  obtain ⟨i, hi_vert⟩ := hvert
  obtain ⟨a₀, b₀, _, hs₀⟩ := exists_sideLengths_mem_mathcalT_of_isELEP hELEP
  obtain ⟨_, _, _, _, x, y, hvec_i, _, _, _⟩ := exists_int_coords_edgeVec_of_isELEP hELEP i
  have hx0 : x = 0 := by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hvec_i
    rw [hi_vert] at h0
    simp only [Matrix.cons_val_zero] at h0
    exact_mod_cast h0.symm
  let a : ℕ := y.natAbs
  have hlen_i : poly.edgeLength i = (a : ℝ) * Real.sqrt 3 := by
    have hsq : poly.edgeLength i ^ 2 = ((a : ℝ) * Real.sqrt 3) ^ 2 := by
      rw [poly.edgeLength_eq_norm_edgeVec i, hvec_i, hx0, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_two]
      simp only [Int.cast_zero, Matrix.cons_val_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, Matrix.cons_val_one, zero_add, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      dsimp [a]
      rw [← sq_abs (y : ℝ), ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    exact (sq_eq_sq₀ (poly.edgeLength_nonneg i) (by positivity)).mp hsq
  have ha_pos : 0 < a := by
    have hp := hELEP.isParallelogram.edgeLength_pos i
    rw [hlen_i] at hp
    exact Nat.cast_pos.mp (pos_of_mul_pos_left hp (by positivity))
  have hlen_i_01 :
      poly.edgeLength i = poly.edgeLength 0 ∨ poly.edgeLength i = poly.edgeLength 1 := by
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inl hELEP.isParallelogram.edgeLength_zero_eq_two.symm
    · exact Or.inr hELEP.isParallelogram.edgeLength_one_eq_three.symm
  have hab_ex : ∃ b : ℕ, 0 < b ∧ HasSideLengths poly a b := by
    rcases hasSideLengths_iff.mp hs₀ with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rcases hlen_i_01 with hi0 | hi1
      · refine ⟨b₀, ?_, hasSideLengths_iff.mpr (Or.inl ⟨hi0.symm.trans hlen_i, h1⟩)⟩
        have hp := hELEP.isParallelogram.edgeLength_pos 1; rw [h1] at hp
        exact Nat.cast_pos.mp (pos_of_mul_pos_left hp (by positivity))
      · refine ⟨a₀, ?_, hasSideLengths_iff.mpr (Or.inr ⟨h0, hi1.symm.trans hlen_i⟩)⟩
        have hp := hELEP.isParallelogram.edgeLength_pos 0; rw [h0] at hp
        exact Nat.cast_pos.mp (pos_of_mul_pos_left hp (by positivity))
    · rcases hlen_i_01 with hi0 | hi1
      · refine ⟨a₀, ?_, hasSideLengths_iff.mpr (Or.inl ⟨hi0.symm.trans hlen_i, h1⟩)⟩
        have hp := hELEP.isParallelogram.edgeLength_pos 1; rw [h1] at hp
        exact Nat.cast_pos.mp (pos_of_mul_pos_left hp (by positivity))
      · refine ⟨b₀, ?_, hasSideLengths_iff.mpr (Or.inr ⟨h0, hi1.symm.trans hlen_i⟩)⟩
        have hp := hELEP.isParallelogram.edgeLength_pos 0; rw [h0] at hp
        exact Nat.cast_pos.mp (pos_of_mul_pos_left hp (by positivity))
  obtain ⟨b, hb_pos, hs⟩ := hab_ex
  let j : Fin 4 := finRotate 4 i
  obtain ⟨_, _, _, _, x₁, y₁, hvec_j, _, _, _⟩ := exists_int_coords_edgeVec_of_isELEP hELEP j
  have harea_adj : |stdPlaneOrientation.areaForm (poly.edgeVec i) (poly.edgeVec j)| =
      (a : ℝ) * (x₁.natAbs : ℝ) * Real.sqrt 3 := by
    rw [hvec_i, hvec_j, hx0, stdPlaneOrientation_areaForm_apply]
    simp only [Int.cast_zero, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_sub,
      abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.sqrt 3)]
    dsimp [a]
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast,
      ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    ring
  have harea_01 : |stdPlaneOrientation.areaForm (poly.edgeVec 0) (poly.edgeVec 1)| =
      2 * ((a : ℝ) + b) * Real.sqrt 3 := by
    rw [← hELEP.isParallelogram.isEquable_iff_areaForm.mp hELEP.isEquable]
    rcases hasSideLengths_iff.mp hs with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1] <;> ring
  have hm_eq : a * x₁.natAbs = 2 * (a + b) := by
    have hR : (a : ℝ) * (x₁.natAbs : ℝ) * Real.sqrt 3 = 2 * ((a : ℝ) + b) * Real.sqrt 3 := by
      rw [← harea_adj, areaForm_adjacent_abs_eq hELEP.isParallelogram i, harea_01]
    have hR' : (a : ℝ) * (x₁.natAbs : ℝ) = 2 * ((a : ℝ) + b) :=
      mul_right_cancel₀ (by positivity : Real.sqrt 3 ≠ 0) hR
    exact_mod_cast hR'
  let m : ℕ := x₁.natAbs
  change a * m = 2 * (a + b) at hm_eq
  have hm3 : 3 ≤ m := by
    by_contra hlt
    have hm_le2 : m ≤ 2 := by omega
    have hmul_le : a * m ≤ a * 2 := Nat.mul_le_mul_left a hm_le2
    nlinarith
  by_cases hm_eq3 : m = 3
  · rw [hm_eq3] at hm_eq
    have ha_2b : a = 2 * b := by omega
    have hshort_3 : shortHeight poly = (3 : ℤ) := by
      rw [shortHeight_eq_of_isELEP hELEP hs.symm (by omega : b ≤ a), ha_2b]
      have hb_ne : (b : ℝ) ≠ 0 := (Nat.cast_pos.mpr hb_pos).ne'
      push_cast; field_simp; ring
    obtain ⟨hs24, hcong_root, _, _⟩ := int_shortHeight_imp_rootELEP hELEP ⟨3, hshort_3⟩
    refine ⟨⟨4, by decide, Or.inl hs24⟩, ⟨0, Or.inl ?_⟩⟩
    exact equivalence_isCongruent.trans hcong_root
      (equivalence_isCongruent.symm isCongruent_vertSide2ELEP_zero_rootELEP)
  · have hm4 : 4 ≤ m := by omega
    let k' : ℕ := m - 2
    have hk'2 : 2 ≤ k' := by dsimp [k']; omega
    have h2b_ak' : 2 * b = a * k' := by
      have : a * (k' + 2) = 2 * (a + b) := by dsimp [k']; convert hm_eq using 2; omega
      linarith
    obtain ⟨ha_ev, hb_ev⟩ := even_sideLengths_of_isELEP hELEP hs
    obtain ⟨q, hq⟩ := ha_ev
    obtain ⟨r, hr⟩ := hb_ev
    have hq_pos : 0 < q := by omega
    have hr_pos : 0 < r := by omega
    have hab_lt : a < b := by
      have hle : a ≤ b := by nlinarith
      refine Nat.lt_of_le_of_ne hle fun heq ↦ ?_
      rw [heq] at hs
      rcases hasSideLengths_iff.mp hs with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
        exact no_eisenstein_rhombus hELEP (h0.trans h1.symm)
    have hmemT : (a, b) ∈ mathcalT :=
      (mem_mathcalT_iff_exists_isELEP ha_pos hab_lt).mpr ⟨poly, hELEP, hs⟩
    obtain ⟨q', r', hq', hr', _, _, hqr_cop, _, _⟩ := existsUnique_st_of_mem_mathcalT hmemT
    have hqq : q = q' := by omega
    have hrr : r = r' := by omega
    subst hqq hrr
    have h2r_qk' : 2 * r = q * k' := by
      have hmul2 : 2 * (q * k') = 2 * (2 * r) := by
        calc 2 * (q * k') = (2 * q) * k' := by ring
          _ = a * k' := by rw [hq']
          _ = 2 * b := h2b_ak'.symm
          _ = 2 * (2 * r) := by rw [hr']
      omega
    have hq_dvd2 : q ∣ 2 := hqr_cop.dvd_of_dvd_mul_right ⟨k', h2r_qk'⟩
    have hq_le2 : q ≤ 2 := Nat.le_of_dvd (by decide) hq_dvd2
    have ha_2_or_4 : a = 2 ∨ a = 4 := by
      interval_cases q <;> omega
    rcases ha_2_or_4 with ha2 | ha4
    · rw [ha2] at hs
      obtain ⟨k, hcong⟩ := exists_isCongruent_vertSide2ELEP_of_hasSideLengths_two hELEP hs
      exact ⟨⟨b, hb_pos, Or.inl hs⟩, ⟨k, Or.inl hcong⟩⟩
    · rw [ha4] at hs
      obtain hcong | ⟨k, hcong4⟩ :=
        exists_isCongruent_vertSide4ELEP_or_rootELEP_of_hasSideLengths_four hELEP hs
      · refine ⟨⟨b, hb_pos, Or.inr hs⟩, ⟨0, Or.inl ?_⟩⟩
        exact equivalence_isCongruent.trans hcong
          (equivalence_isCongruent.symm isCongruent_vertSide2ELEP_zero_rootELEP)
      · exact ⟨⟨b, hb_pos, Or.inr hs⟩, ⟨k, Or.inr hcong4⟩⟩

end ClassificationTheorem

end Papers.arxiv_2401_08827
