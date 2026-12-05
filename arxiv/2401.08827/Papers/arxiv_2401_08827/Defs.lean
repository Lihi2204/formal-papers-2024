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

public import PaperLib.NumberTheory.Diophantine.Rosenberger.R2Tree
public import Papers.arxiv_2401_08827.Invariants

/-!
# Parameter Sets, Root ELEP, and Geometric Alignment Predicates

This module defines the Rosenberger $R_2$ solution set $\mathcal{S}$ (`mathcalS`), the ELEP
side-length parameter set $\mathcal{T}$ (`mathcalT`) and its parametric representation
(`mathcalTParam`), the root ELEP (`rootELEP`, Figure `\label{F:root}`), horizontal/vertical
diagonal and vertical-side predicates (`HasHorizontalDiag`, `HasVerticalDiag`, `HasVerticalSide`),
and intended-domain non-vacuity and negative witnesses for Christian Aebi and Grant Cairns, *Equable
Parallelograms on the Eisenstein Lattice* (`arXiv:2401.08827v1`).

All declarations in this module use only standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- **Parameter sets**: `mathcalS`, `mathcalT`, `mathcalT_def`, `mem_mathcalT_iff`,
  `mathcalTParam`, `mathcalTParam_def`, `mem_mathcalTParam_iff`.
- **Root ELEP**: `rootELEP`, `rootELEP_def`, `rootELEP_zero`, `rootELEP_one`, `rootELEP_two`,
  `rootELEP_three`, `isELEP_rootELEP`, `hasSideLengths_rootELEP`.
- **Geometric alignment predicates**: `HasHorizontalDiag`, `hasHorizontalDiag_def`,
  `HasVerticalDiag`, `hasVerticalDiag_def`, `HasVerticalSide`, `hasVerticalSide_def`.
- **Non-vacuity and negative witnesses**: `two_four_mem_mathcalT`, `two_four_mem_mathcalTParam`,
  `one_one_notMem_mathcalT`, `one_mem_mathcalS`.

## Source correspondence

- `arXiv:2401.08827v1`:
  - Section 1 (Introduction, Theorem `\label{T:345}`, Figure `\label{F:root}`): `mathcalT`,
    `mathcalTParam`, `rootELEP`, `isELEP_rootELEP`, `hasSideLengths_rootELEP`.
  - Section 5: `mathcalS`.
  - Sections 7–9: `HasHorizontalDiag`,
    `HasVerticalDiag`, `HasVerticalSide`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_08827

open PaperLib PaperLib.Polygon Polygon EuclideanGeometry MeasureTheory
open scoped EuclideanGeometry Real RealInnerProductSpace

/-! ### Solution Parameter Sets $\mathcal{S}$ and $\mathcal{T}$ -/

section ParameterSets

/-- The Rosenberger $R_2$ solution set $\mathcal{S}$ of coprime positive integer triples
`(s, t, u)` satisfying $s^2 + 3t^2 + 2u^2 = 6stu$. -/
abbrev mathcalS : Set (ℤ × ℤ × ℤ) := Rosenberger.r2Solutions

/-- The set $\mathcal{T}$ of ordered positive integer pairs `(a, b)` with $0 < a < b$ such that
$9a^2 b^2 - 12(a + b)^2$ is a square integer. -/
def mathcalT : Set (ℕ × ℕ) :=
  {p | 0 < p.1 ∧ p.1 < p.2 ∧
    IsSquare (9 * (p.1 : ℤ) ^ 2 * (p.2 : ℤ) ^ 2 - 12 * ((p.1 : ℤ) + p.2) ^ 2)}

/-- Definitional unfolding of `mathcalT`. -/
theorem mathcalT_def :
    mathcalT =
      {p : ℕ × ℕ | 0 < p.1 ∧ p.1 < p.2 ∧
        IsSquare (9 * (p.1 : ℤ) ^ 2 * (p.2 : ℤ) ^ 2 - 12 * ((p.1 : ℤ) + p.2) ^ 2)} := rfl

/-- Membership characterization for `mathcalT`. -/
@[grind =]
theorem mem_mathcalT_iff {p : ℕ × ℕ} :
    p ∈ mathcalT ↔ 0 < p.1 ∧ p.1 < p.2 ∧
      IsSquare (9 * (p.1 : ℤ) ^ 2 * (p.2 : ℤ) ^ 2 - 12 * ((p.1 : ℤ) + p.2) ^ 2) := Iff.rfl

/-- The parametric set of ordered pairs `(2q, 2r)` for which there exist unique odd coprime
positive integers `(s, t)` satisfying $s^2 + 3t^2 + 2q^2 = 6stq$ and $q \le r = 3st - q$. -/
def mathcalTParam : Set (ℕ × ℕ) :=
  {p | ∃ q r : ℕ, p = (2 * q, 2 * r) ∧
    ∃! st : ℕ × ℕ, 0 < st.1 ∧ 0 < st.2 ∧ Odd st.1 ∧ Odd st.2 ∧ Nat.Coprime st.1 st.2 ∧
      (st.1 : ℤ) ^ 2 + 3 * (st.2 : ℤ) ^ 2 + 2 * (q : ℤ) ^ 2 =
        6 * (st.1 : ℤ) * (st.2 : ℤ) * (q : ℤ) ∧
      q ≤ r ∧ (r : ℤ) = 3 * (st.1 : ℤ) * (st.2 : ℤ) - (q : ℤ)}

/-- Definitional unfolding of `mathcalTParam`. -/
theorem mathcalTParam_def :
    mathcalTParam =
      {p : ℕ × ℕ | ∃ q r : ℕ, p = (2 * q, 2 * r) ∧
        ∃! st : ℕ × ℕ, 0 < st.1 ∧ 0 < st.2 ∧ Odd st.1 ∧ Odd st.2 ∧ Nat.Coprime st.1 st.2 ∧
          (st.1 : ℤ) ^ 2 + 3 * (st.2 : ℤ) ^ 2 + 2 * (q : ℤ) ^ 2 =
            6 * (st.1 : ℤ) * (st.2 : ℤ) * (q : ℤ) ∧
          q ≤ r ∧ (r : ℤ) = 3 * (st.1 : ℤ) * (st.2 : ℤ) - (q : ℤ)} := rfl

/-- Membership characterization for `mathcalTParam`. -/
@[grind =]
theorem mem_mathcalTParam_iff {p : ℕ × ℕ} :
    p ∈ mathcalTParam ↔
      ∃ q r : ℕ, p = (2 * q, 2 * r) ∧
        ∃! st : ℕ × ℕ, 0 < st.1 ∧ 0 < st.2 ∧ Odd st.1 ∧ Odd st.2 ∧ Nat.Coprime st.1 st.2 ∧
          (st.1 : ℤ) ^ 2 + 3 * (st.2 : ℤ) ^ 2 + 2 * (q : ℤ) ^ 2 =
            6 * (st.1 : ℤ) * (st.2 : ℤ) * (q : ℤ) ∧
          q ≤ r ∧ (r : ℤ) = 3 * (st.1 : ℤ) * (st.2 : ℤ) - (q : ℤ) := Iff.rfl

end ParameterSets

/-! ### Geometric Alignment Predicates -/

section AlignmentPredicates

/-- A planar `4`-gon has a **horizontal diagonal** if one of its two diagonals has zero second
(`y`) coordinate difference. -/
def HasHorizontalDiag (poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4) : Prop :=
  (poly 2 - poly 0) 1 = 0 ∨ (poly 3 - poly 1) 1 = 0

/-- Definitional unfolding of `HasHorizontalDiag`. -/
theorem hasHorizontalDiag_def (poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4) :
    HasHorizontalDiag poly ↔ (poly 2 - poly 0) 1 = 0 ∨ (poly 3 - poly 1) 1 = 0 := Iff.rfl

/-- A planar `4`-gon has a **vertical diagonal** if one of its two diagonals has zero first
(`x`) coordinate difference. -/
def HasVerticalDiag (poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4) : Prop :=
  (poly 2 - poly 0) 0 = 0 ∨ (poly 3 - poly 1) 0 = 0

/-- Definitional unfolding of `HasVerticalDiag`. -/
theorem hasVerticalDiag_def (poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4) :
    HasVerticalDiag poly ↔ (poly 2 - poly 0) 0 = 0 ∨ (poly 3 - poly 1) 0 = 0 := Iff.rfl

/-- A planar `4`-gon has a **vertical side** if at least one of its edges has zero first
(`x`) coordinate difference. -/
def HasVerticalSide (poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4) : Prop :=
  ∃ i : Fin 4, (poly.edgeVec i) 0 = 0

/-- Definitional unfolding of `HasVerticalSide`. -/
theorem hasVerticalSide_def (poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4) :
    HasVerticalSide poly ↔ ∃ i : Fin 4, (poly.edgeVec i) 0 = 0 := Iff.rfl

end AlignmentPredicates

/-! ### Root ELEP and Intended-Domain Non-Vacuity Witnesses -/

section RootWitness

/-- The root ELEP with vertices $(0, 0)$, $(0, -2\sqrt{3})$, $(6, 0)$, and $(6, 2\sqrt{3})$,
corresponding to Eisenstein integers $0, -2 - 4\omega, 6, 8 + 4\omega$, with side lengths
$2\sqrt{3}$ and $4\sqrt{3}$. -/
noncomputable def rootELEP : Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  ⟨![planeToComplexL2.symm (EisensteinInt.toComplex 0),
    planeToComplexL2.symm (EisensteinInt.toComplex ⟨-2, -4⟩),
    planeToComplexL2.symm (EisensteinInt.toComplex 6),
    planeToComplexL2.symm (EisensteinInt.toComplex ⟨8, 4⟩)]⟩

/-- Definitional unfolding of `rootELEP`. -/
theorem rootELEP_def :
    rootELEP =
      ⟨![planeToComplexL2.symm (EisensteinInt.toComplex 0),
        planeToComplexL2.symm (EisensteinInt.toComplex ⟨-2, -4⟩),
        planeToComplexL2.symm (EisensteinInt.toComplex 6),
        planeToComplexL2.symm (EisensteinInt.toComplex ⟨8, 4⟩)]⟩ := rfl

/-- Vertex `0` of `rootELEP` is `(0, 0)`. -/
@[simp, grind =]
theorem rootELEP_zero : rootELEP 0 = !₂[0, 0] := by
  ext j; fin_cases j <;> simp [rootELEP_def]

/-- Vertex `1` of `rootELEP` is `(0, -2√3)`. -/
@[simp, grind =]
theorem rootELEP_one : rootELEP 1 = !₂[0, -2 * Real.sqrt 3] := by
  ext j; fin_cases j <;> simp [rootELEP_def] <;> ring

/-- Vertex `2` of `rootELEP` is `(6, 0)`. -/
@[simp, grind =]
theorem rootELEP_two : rootELEP 2 = !₂[6, 0] := by
  have h6 : EisensteinInt.toComplex (6 : EisensteinInt) = 6 := by
    change EisensteinInt.toComplex ((6 : ℕ) : EisensteinInt) = 6
    rw [map_natCast]; norm_num
  ext j; fin_cases j <;> simp [rootELEP_def, h6]

/-- Vertex `3` of `rootELEP` is `(6, 2√3)`. -/
@[simp, grind =]
theorem rootELEP_three : rootELEP 3 = !₂[6, 2 * Real.sqrt 3] := by
  ext j; fin_cases j <;> simp [rootELEP_def] <;> ring

private lemma rootELEP_edgeLength_zero : rootELEP.edgeLength 0 = 2 * Real.sqrt 3 := by
  have hsq : rootELEP.edgeLength 0 ^ 2 = (2 * Real.sqrt 3) ^ 2 := by
    rw [edgeLength_def, finRotate_apply, dist_eq_norm, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two]
    simp [rootELEP_zero, rootELEP_one]
  exact (sq_eq_sq₀ (rootELEP.edgeLength_nonneg 0) (by positivity)).mp hsq

private lemma rootELEP_edgeLength_one : rootELEP.edgeLength 1 = 4 * Real.sqrt 3 := by
  have hsq : rootELEP.edgeLength 1 ^ 2 = (4 * Real.sqrt 3) ^ 2 := by
    rw [edgeLength_def, finRotate_apply, dist_eq_norm, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two]
    simp [rootELEP_one, rootELEP_two]; ring_nf; norm_num
  exact (sq_eq_sq₀ (rootELEP.edgeLength_nonneg 1) (by positivity)).mp hsq

/-- The root parallelogram `rootELEP` is an ELEP. -/
theorem isELEP_rootELEP : IsELEP rootELEP := by
  have h02 : rootELEP.edgeVec 0 + rootELEP.edgeVec 2 = 0 := by
    ext j; fin_cases j <;>
      simp [edgeVec_def, finRotate_apply, rootELEP_zero, rootELEP_one, rootELEP_two, rootELEP_three]
  have harea : stdPlaneOrientation.areaForm (rootELEP.edgeVec 0) (rootELEP.edgeVec 1) =
      12 * Real.sqrt 3 := by
    simp only [edgeVec_def, finRotate_apply, Fin.reduceAdd, vsub_eq_sub,
      stdPlaneOrientation_areaForm_apply, PiLp.sub_apply, rootELEP_zero, rootELEP_one,
      rootELEP_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hpara : IsParallelogram rootELEP :=
    isParallelogram_of_vectors h02 (by rw [harea]; positivity)
  have hlat : IsEisensteinLatticePolygon rootELEP := by
    rw [isEisensteinLatticePolygon_iff]
    intro i; fin_cases i
    · exact ⟨0, by simp [rootELEP_def]⟩
    · exact ⟨⟨-2, -4⟩, by simp [rootELEP_def]⟩
    · exact ⟨6, by simp [rootELEP_def]⟩
    · exact ⟨⟨8, 4⟩, by simp [rootELEP_def]⟩
  have heq : IsEquable rootELEP := by
    rw [hpara.isEquable_iff_areaForm, harea, abs_of_pos (by positivity),
      rootELEP_edgeLength_zero, rootELEP_edgeLength_one]
    ring
  exact ⟨hpara, hlat, heq⟩

/-- The root ELEP `rootELEP` has side lengths `(2√3, 4√3)`. -/
theorem hasSideLengths_rootELEP : HasSideLengths rootELEP 2 4 := by
  rw [hasSideLengths_iff]; left
  simpa using And.intro rootELEP_edgeLength_zero rootELEP_edgeLength_one

/-- `rootELEP` has a horizontal diagonal (`(rootELEP 2 - rootELEP 0) 1 = 0`). -/
theorem hasHorizontalDiag_rootELEP : HasHorizontalDiag rootELEP := by
  left; simp

/-- `rootELEP` has a vertical side (`(rootELEP.edgeVec 0) 0 = 0`). -/
theorem hasVerticalSide_rootELEP : HasVerticalSide rootELEP := by
  refine ⟨0, ?_⟩
  simp [edgeVec_def, finRotate_apply]

/-- Non-vacuity witness: `(2, 4) ∈ mathcalT`. -/
theorem two_four_mem_mathcalT : (2, 4) ∈ mathcalT := by
  rw [mem_mathcalT_iff]; exact ⟨by norm_num, by norm_num, ⟨12, by norm_num⟩⟩

/-- Non-vacuity witness: `(2, 4) ∈ mathcalTParam`. -/
theorem two_four_mem_mathcalTParam : (2, 4) ∈ mathcalTParam := by
  rw [mem_mathcalTParam_iff]
  refine ⟨1, 2, rfl, (1, 1), ⟨by norm_num, by norm_num, by decide, by decide, by decide,
    by norm_num, by norm_num, by norm_num⟩, ?_⟩
  rintro ⟨s, t⟩ ⟨hs0, ht0, _, _, _, _, _, hr⟩
  dsimp only at hr
  have h3 : 3 * ((s : ℤ) * (t : ℤ)) = 3 := by linear_combination -hr
  have hstZ : (s : ℤ) * (t : ℤ) = 1 := by linarith
  have hst : s * t = 1 := by exact_mod_cast hstZ
  obtain ⟨hs1, ht1⟩ := mul_eq_one.mp hst
  exact Prod.ext hs1 ht1

/-- Negative witness: `(1, 1) ∉ mathcalT`. -/
theorem one_one_notMem_mathcalT : (1, 1) ∉ mathcalT := by
  rw [mem_mathcalT_iff]; omega

/-- Non-vacuity witness: `(1, 1, 1) ∈ mathcalS`. -/
theorem one_mem_mathcalS : ((1 : ℤ), (1 : ℤ), (1 : ℤ)) ∈ mathcalS :=
  Rosenberger.one_mem_r2Solutions

end RootWitness

end Papers.arxiv_2401_08827
