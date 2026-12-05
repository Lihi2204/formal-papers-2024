module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Evetts, Maarten Lathouwers, "Twisted
   conjugacy growth series of virtually abelian groups", arXiv:2410.18753,
   https://arxiv.org/abs/2410.18753, DOI: https://doi.org/10.1112/blms.70165. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_18753.Patterns
public import PaperLib.Combinatorics.LatticePolytope.PolyhedralSet

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

/-!
# Matrix Representation, Coset Criteria, and Polyhedral Coset Representatives

This module formalizes the second half of Section 3 of Evetts and Lathouwers, *Twisted conjugacy
growth series of virtually abelian groups* (`arXiv:2410.18753`), entirely under standard Lean
axioms:

- **Proposition 3.10 and Notation 3.11**: Computable integer matrices `wordMatrixA` and
  `wordMatrixA0`, vectors `wordVecB` / `wordVecB0`, conjugated transversal indices
  `conjPatternTrans`, and weight forms `weightVecA` / `weightConstB`, expressing `τ_t(\overline{w})`
  and `ω_S(w)` affinely in the exponent vector `v`.
- **Proposition 3.12 (`sameCoset_iff`)**: Linear-diophantine characterization of right `H`-coset
  equivalence for a finitely generated subgroup `H ≤ ℤ^n`.
- **Definitions 3.13 & 3.15 and Remark 3.14 (`cosetWordLe`)**: Partial order on `W^π` that
  restricts to a well-order on each `H`-coset.
- **Proposition 3.16 (`minCosetDesc`, `toSet_minCosetDesc`)**: Computable polyhedral description
  of the minimal coset representatives `V_H^π`.
- **Theorem 3.6 (`uniqueCosetDesc`, `toSet_uniqueCosetDesc`,
  `weightPatternedWord_eq_subsetWeight_of_mem_uniqueCosetSet`, `existsUnique_uniqueCosetSet`)**:
  Computable polyhedral sets `U_H^π` forming a complete set of unique geodesic representatives for
  the right cosets `G / H`.
- **Definition 3.18 (`productPatternDim`, `productPhiEquiv`)**: Natural product map `φ_{\bm{π}}` on
  tuples of patterned words.
-/

public section

namespace Papers.arxiv_2410_18753

/-! ### Auxiliary Summation and Indexing Helpers -/

private theorem sum_patternDim_nil {M : Type*} [AddCommMonoid M]
    (P : VirtuallyAbelianPresentation) (f : Fin (P.patternDim []) → M) :
    ∑ m : Fin (P.patternDim []), f m =
      ∑ i : Fin P.xGenList.length, f ⟨i.1, by rw [P.patternDim_apply]; simp [i.2]⟩ := by
  have hdim : P.patternDim [] = P.xGenList.length := by rw [P.patternDim_apply]; simp
  rw [← (finCongr hdim).symm.sum_comp]
  exact Finset.sum_congr rfl fun _ _ ↦ congrArg f (Fin.ext rfl)

private theorem sum_patternDim_cons {M : Type*} [AddCommMonoid M]
    (P : VirtuallyAbelianPresentation) (j : Fin P.yGenList.length)
    (π : List (Fin P.yGenList.length)) (f : Fin (P.patternDim (j :: π)) → M) :
    ∑ m : Fin (P.patternDim (j :: π)), f m =
      (∑ i : Fin P.xGenList.length, f ⟨i.1, by
        rw [P.patternDim_apply]
        exact Nat.lt_of_lt_of_le i.2 (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))⟩) +
      (∑ m : Fin (P.patternDim π), f ⟨m.1 + P.xGenList.length, by
        have hm := m.2; have h1 := P.patternDim_apply (j :: π)
        have h2 := P.patternDim_apply π
        rw [List.length_cons, Nat.succ_mul] at h1; omega⟩) := by
  have hdim : P.patternDim (j :: π) = P.xGenList.length + P.patternDim π := by
    rw [P.patternDim_apply, P.patternDim_apply, List.length_cons, Nat.succ_mul, add_comm]
  rw [← (finCongr hdim).symm.sum_comp, Fin.sum_univ_add]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ congrArg f (Fin.ext (by simp [add_comm]))

private def natToIntVec {m : ℕ} (v : Fin m → ℕ) : Fin m → ℤ := fun i ↦ (v i : ℤ)

private theorem natToIntVec_injective {m : ℕ} : Function.Injective (@natToIntVec m) :=
  fun _ _ h ↦ funext fun i ↦ Int.ofNat.inj (congrFun h i)

/-! ### Proposition 3.10 and Notation 3.11: Matrix Representation of Patterned Words -/

namespace VirtuallyAbelianPresentation

variable (P : VirtuallyAbelianPresentation)

/-- Computable conjugation `τ_t(u) = t * u * t⁻¹` on normal forms. -/
def conjNF (t : Fin P.index) (u : NormalFormWord P.rank P.index) :
    NormalFormWord P.rank P.index :=
  P.mulNormalForm (P.mulNormalForm ⟨0, t⟩ u) (P.invNormalForm ⟨0, t⟩)

/-- Unfolding identity for `conjNF`. -/
theorem conjNF_apply (t : Fin P.index) (u : NormalFormWord P.rank P.index) :
    P.conjNF t u = P.mulNormalForm (P.mulNormalForm ⟨0, t⟩ u) (P.invNormalForm ⟨0, t⟩) := by rfl

/-- Computable `n × r` matrix `Δ` whose columns are the coordinates of `x_1, …, x_r ∈ X`. -/
def xGenMatrix : Matrix (Fin P.rank) (Fin P.xGenList.length) ℤ :=
  Matrix.of fun i j ↦ (P.xGen j).coords i

/-- Entry formula for `xGenMatrix`. -/
@[simp, grind =]
theorem xGenMatrix_apply (i : Fin P.rank) (j : Fin P.xGenList.length) :
    P.xGenMatrix i j = (P.xGen j).coords i := by rfl

/-- Recursive block-matrix builder `[MΔ | M T_{y₁}Δ | ⋯ | M T_{y₁}⋯T_{y_k}Δ]`. -/
private def blockConjMatrix (M : Matrix (Fin P.rank) (Fin P.rank) ℤ) :
    (π : List (Fin P.yGenList.length)) → Matrix (Fin P.rank) (Fin (P.patternDim π)) ℤ
  | [] => Matrix.of fun i m ↦
      (M * P.xGenMatrix) i ⟨m.1, by simpa [P.patternDim_apply] using m.2⟩
  | j :: π' => Matrix.of fun i m ↦
      if h : m.1 < P.xGenList.length then (M * P.xGenMatrix) i ⟨m.1, h⟩
      else blockConjMatrix (M * P.conjMatrix (P.yGen j).transIdx) π' i
        ⟨m.1 - P.xGenList.length, by
          have hm := m.2; have h1 := P.patternDim_apply (j :: π')
          have h2 := P.patternDim_apply π'
          rw [List.length_cons, Nat.succ_mul] at h1; omega⟩

private theorem blockConjMatrix_mul (M₁ M₂ : Matrix (Fin P.rank) (Fin P.rank) ℤ) :
    ∀ π : List (Fin P.yGenList.length),
      P.blockConjMatrix (M₁ * M₂) π = M₁ * P.blockConjMatrix M₂ π
  | [] => by
    ext i m
    simp only [blockConjMatrix, Matrix.of_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  | j :: π' => by
    ext i m
    simp only [blockConjMatrix, Matrix.of_apply, Matrix.mul_apply]
    split_ifs with h
    · simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    · have ih := congrFun (congrFun (blockConjMatrix_mul M₁
          (M₂ * P.conjMatrix (P.yGen j).transIdx) π') i)
          ⟨m.1 - P.xGenList.length, by
            have hm := m.2; have h1 := P.patternDim_apply (j :: π')
            have h2 := P.patternDim_apply π'
            rw [List.length_cons, Nat.succ_mul] at h1; omega⟩
      rw [← Matrix.mul_assoc] at ih
      simpa only [Matrix.mul_apply, h, ↓reduceDIte] using ih

private theorem blockConjMatrix_mulVec_nil (M : Matrix (Fin P.rank) (Fin P.rank) ℤ)
    (v : Fin (P.patternDim []) → ℕ) :
    (P.blockConjMatrix M []).mulVec (natToIntVec v) =
      (M * P.xGenMatrix).mulVec (natToIntVec (P.headBlock v)) := by
  ext i
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_patternDim_nil P]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [blockConjMatrix, natToIntVec]

private theorem blockConjMatrix_mulVec_cons (M : Matrix (Fin P.rank) (Fin P.rank) ℤ)
    (j : Fin P.yGenList.length) (π : List (Fin P.yGenList.length))
    (v : Fin (P.patternDim (j :: π)) → ℕ) :
    (P.blockConjMatrix M (j :: π)).mulVec (natToIntVec v) =
      (M * P.xGenMatrix).mulVec (natToIntVec (P.headBlock v)) +
      (P.blockConjMatrix (M * P.conjMatrix (P.yGen j).transIdx) π).mulVec
        (natToIntVec (P.tailBlock v)) := by
  ext i
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
  rw [sum_patternDim_cons P j π]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [blockConjMatrix, k.2, natToIntVec]
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hnot : ¬ (m.1 + P.xGenList.length < P.xGenList.length) := by omega
    simp only [blockConjMatrix, Matrix.of_apply, hnot, ↓reduceDIte, Nat.add_sub_cancel,
      natToIntVec, P.tailBlock_apply]

/-- Computable `n × m_π` integer matrix `A^π` for `t = 1_G`. -/
def wordMatrixA0 (π : List (Fin P.yGenList.length)) :
    Matrix (Fin P.rank) (Fin (P.patternDim π)) ℤ :=
  P.blockConjMatrix 1 π

/-- Computable `n`-vector `B^π` for `t = 1_G`, namely `(\overline{π}).coords`. -/
def wordVecB0 (π : List (Fin P.yGenList.length)) : Fin P.rank → ℤ :=
  (P.evalPattern π).coords

/-- Unfolding identity for `wordVecB0`. -/
theorem wordVecB0_apply (π : List (Fin P.yGenList.length)) :
    P.wordVecB0 π = (P.evalPattern π).coords := by rfl

/-- Computable `n × m_π` integer matrix `A_t^π = T_t A^π`. -/
def wordMatrixA (t : Fin P.index) (π : List (Fin P.yGenList.length)) :
    Matrix (Fin P.rank) (Fin (P.patternDim π)) ℤ :=
  P.conjMatrix t * P.wordMatrixA0 π

/-- Unfolding identity for `wordMatrixA`. -/
theorem wordMatrixA_apply (t : Fin P.index) (π : List (Fin P.yGenList.length)) :
    P.wordMatrixA t π = P.conjMatrix t * P.wordMatrixA0 π := by rfl

/-- Computable `n`-vector `B_t^π` with `τ_t(\overline{π}) = B_t^π · s`. -/
def wordVecB (t : Fin P.index) (π : List (Fin P.yGenList.length)) : Fin P.rank → ℤ :=
  (P.conjNF t (P.evalPattern π)).coords

/-- Unfolding identity for `wordVecB`. -/
theorem wordVecB_apply (t : Fin P.index) (π : List (Fin P.yGenList.length)) :
    P.wordVecB t π = (P.conjNF t (P.evalPattern π)).coords := by rfl

/-- Computable transversal index `s ∈ T` of `τ_t(\overline{π})`. -/
def conjPatternTrans (t : Fin P.index) (π : List (Fin P.yGenList.length)) : Fin P.index :=
  (P.conjNF t (P.evalPattern π)).transIdx

/-- Unfolding identity for `conjPatternTrans`. -/
theorem conjPatternTrans_apply (t : Fin P.index) (π : List (Fin P.yGenList.length)) :
    P.conjPatternTrans t π = (P.conjNF t (P.evalPattern π)).transIdx := by rfl

/-- Computable positive weight vector `A_{n+1}^π ∈ ℕ+^{m_π}`. -/
def weightVecA : (π : List (Fin P.yGenList.length)) → Fin (P.patternDim π) → ℕ+
  | [], m => P.extGenWeight (P.xGen ⟨m.1, by simpa [P.patternDim_apply] using m.2⟩)
  | j :: π', m =>
      if h : m.1 < P.xGenList.length then P.extGenWeight (P.xGen ⟨m.1, h⟩)
      else weightVecA π' ⟨m.1 - P.xGenList.length, by
        have hm := m.2; have h1 := P.patternDim_apply (j :: π')
        have h2 := P.patternDim_apply π'
        rw [List.length_cons, Nat.succ_mul] at h1; omega⟩

/-- Computable constant weight `B_{n+1}^π = ω_S(π)`. -/
def weightConstB (π : List (Fin P.yGenList.length)) : ℕ :=
  P.weightNFList (π.map P.yGen)

/-- Unfolding identity for `weightConstB`. -/
theorem weightConstB_apply (π : List (Fin P.yGenList.length)) :
    P.weightConstB π = P.weightNFList (π.map P.yGen) := by rfl

/-- Affine weight formula for patterned words: `ω_S(w) = B_{n+1}^π + ∑ j, v j * A_{n+1}^π j`. -/
theorem weightPatternedWord_eq (π : List (Fin P.yGenList.length))
    (v : Fin (P.patternDim π) → ℕ) :
    P.weightPatternedWord π v =
      P.weightConstB π + ∑ j : Fin (P.patternDim π), v j * (P.weightVecA π j : ℕ) := by
  induction π with
  | nil =>
    rw [P.weightPatternedWord_apply, P.patternedWordList_nil, P.weightNFList_xBlockList,
      P.weightConstB_apply, List.map_nil, P.weightNFList_nil, zero_add, sum_patternDim_nil P]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [weightVecA]
  | cons j π ih =>
    rw [P.weightPatternedWord_apply, P.patternedWordList_cons, P.weightNFList_append,
      P.weightNFList_cons, P.weightNFList_xBlockList, ← P.weightPatternedWord_apply,
      ih (P.tailBlock v), sum_patternDim_cons P j π]
    conv_rhs =>
      rw [P.weightConstB_apply, List.map_cons, P.weightNFList_cons, ← P.weightConstB_apply]
    have hhead : ∑ i : Fin P.xGenList.length,
        v ⟨i.1, by
          rw [P.patternDim_apply]
          exact Nat.lt_of_lt_of_le i.2 (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))⟩ *
        (P.weightVecA (j :: π) ⟨i.1, by
          rw [P.patternDim_apply]
          exact Nat.lt_of_lt_of_le i.2 (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))⟩ : ℕ) =
        ∑ i : Fin P.xGenList.length,
          P.headBlock v i * (P.extGenWeight (P.xGen i) : ℕ) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [weightVecA, i.2]
    have htail : ∑ m : Fin (P.patternDim π),
        v ⟨m.1 + P.xGenList.length, by
          have hm := m.2; have h1 := P.patternDim_apply (j :: π)
          have h2 := P.patternDim_apply π
          rw [List.length_cons, Nat.succ_mul] at h1; omega⟩ *
        (P.weightVecA (j :: π) ⟨m.1 + P.xGenList.length, by
          have hm := m.2; have h1 := P.patternDim_apply (j :: π)
          have h2 := P.patternDim_apply π
          rw [List.length_cons, Nat.succ_mul] at h1; omega⟩ : ℕ) =
        ∑ m : Fin (P.patternDim π), P.tailBlock v m * (P.weightVecA π m : ℕ) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hnot : ¬ (m.1 + P.xGenList.length < P.xGenList.length) := by omega
      simp only [weightVecA, hnot, ↓reduceDIte, Nat.add_sub_cancel, P.tailBlock_apply]
    rw [hhead, htail]; omega

end VirtuallyAbelianPresentation

namespace Realizes

variable {P : VirtuallyAbelianPresentation} {G : Type*} [Group G]
  {φ : G →* G} {S : Finset G} {ω : S → ℕ+}

/-- Evaluating `P.conjNF t u` realizes conjugation `t * u * t⁻¹`. -/
theorem evalNF_conjNF (R : Realizes P G φ S ω) (t : Fin P.index)
    (u : NormalFormWord P.rank P.index) :
    R.decomp.evalNF (P.conjNF t u) =
      R.decomp.trans t * R.decomp.evalNF u * (R.decomp.trans t)⁻¹ := by
  rw [P.conjNF_apply, R.evalNF_mulNormalForm, R.evalNF_mulNormalForm, R.evalNF_invNormalForm,
    SubgroupTransversal.evalNF_apply]
  simp [R.decomp.evalCoords_zero]

/-- Evaluating an `X`-block list yields `evalCoords (xGenMatrix *ᵥ e)`. -/
theorem evalNF_xBlockList (R : Realizes P G φ S ω) (e : Fin P.xGenList.length → ℕ) :
    R.decomp.evalNF (P.evalNFList (P.xBlockList e)) =
      R.decomp.evalCoords (P.xGenMatrix.mulVec (fun j ↦ (e j : ℤ))) := by
  have haux : ∀ l : List (Fin P.xGenList.length),
      R.decomp.evalNF (P.evalNFList (l.flatMap fun k ↦ List.replicate (e k) (P.xGen k))) =
        R.decomp.evalCoords (fun i ↦ (l.map fun k ↦ (P.xGen k).coords i * (e k : ℤ)).sum) :=
    fun l ↦ by
      induction l with
      | nil =>
        simp only [List.flatMap_nil, P.evalNFList_nil, R.evalNF_identityNF, List.map_nil,
          List.sum_nil]
        exact R.decomp.evalCoords_zero.symm
      | cons a l ih =>
        rw [List.flatMap_cons, R.evalNF_evalNFList_append, ih]
        have hrep : R.decomp.evalNF (P.evalNFList (List.replicate (e a) (P.xGen a))) =
            R.decomp.evalCoords (fun i ↦ (P.xGen a).coords i * (e a : ℤ)) := by
          rw [R.evalNF_evalNFList, List.map_replicate, List.prod_replicate,
            SubgroupTransversal.evalNF_apply, P.xGen_transIdx a, R.trans_zeroTrans, mul_one,
            ← R.decomp.evalCoords_nsmul]
          congr 1; funext i; simp [mul_comm]
        rw [hrep, ← R.decomp.evalCoords_add]
        rfl
  rw [P.xBlockList_apply, haux]
  rfl

/-- Conjugating an element of `ℤ^n` by `evalNF u` acts via `P.conjMatrix u.transIdx`. -/
theorem evalNF_mul_evalCoords (R : Realizes P G φ S ω) (u : NormalFormWord P.rank P.index)
    (z : Fin P.rank → ℤ) :
    R.decomp.evalNF u * R.decomp.evalCoords z =
      R.decomp.evalCoords ((P.conjMatrix u.transIdx).mulVec z) * R.decomp.evalNF u := by
  rw [SubgroupTransversal.evalNF_apply]
  have hconj := R.evalCoords_conjMatrix u.transIdx z
  have hcomm : R.decomp.evalCoords u.coords *
      R.decomp.evalCoords ((P.conjMatrix u.transIdx).mulVec z) =
      R.decomp.evalCoords ((P.conjMatrix u.transIdx).mulVec z) *
      R.decomp.evalCoords u.coords := by
    rw [← R.decomp.evalCoords_add, ← R.decomp.evalCoords_add, add_comm]
  calc R.decomp.evalCoords u.coords * R.decomp.trans u.transIdx * R.decomp.evalCoords z
      = R.decomp.evalCoords u.coords *
          (R.decomp.trans u.transIdx * R.decomp.evalCoords z * (R.decomp.trans u.transIdx)⁻¹) *
          R.decomp.trans u.transIdx := by group
    _ = R.decomp.evalCoords u.coords *
          R.decomp.evalCoords ((P.conjMatrix u.transIdx).mulVec z) *
          R.decomp.trans u.transIdx := by rw [hconj]
    _ = R.decomp.evalCoords ((P.conjMatrix u.transIdx).mulVec z) *
          R.decomp.evalCoords u.coords * R.decomp.trans u.transIdx := by rw [hcomm]
    _ = R.decomp.evalCoords ((P.conjMatrix u.transIdx).mulVec z) *
          (R.decomp.evalCoords u.coords * R.decomp.trans u.transIdx) := by group

/-- Factoring `evalPatternedWord π v` as `evalCoords (wordMatrixA0 π *ᵥ v) * evalPattern π`. -/
theorem evalNF_evalPatternedWord_eq_mul_evalPattern (R : Realizes P G φ S ω)
    (π : List (Fin P.yGenList.length)) (v : Fin (P.patternDim π) → ℕ) :
    R.decomp.evalNF (P.evalPatternedWord π v) =
      R.decomp.evalCoords ((P.wordMatrixA0 π).mulVec (fun j ↦ (v j : ℤ))) *
        R.decomp.evalNF (P.evalPattern π) := by
  induction π with
  | nil =>
    rw [P.evalPatternedWord_apply, P.patternedWordList_nil, R.evalNF_xBlockList,
      P.evalPattern_apply, List.map_nil, P.evalNFList_nil, R.evalNF_identityNF, mul_one,
      VirtuallyAbelianPresentation.wordMatrixA0]
    change R.decomp.evalCoords (P.xGenMatrix.mulVec (natToIntVec (P.headBlock v))) =
      R.decomp.evalCoords ((P.blockConjMatrix 1 []).mulVec (natToIntVec v))
    rw [P.blockConjMatrix_mulVec_nil, Matrix.one_mul]
  | cons j π ih =>
    rw [P.evalPatternedWord_apply, P.patternedWordList_cons, R.evalNF_evalNFList_append,
      R.evalNF_xBlockList]
    have hcons :
        R.decomp.evalNF (P.evalNFList (P.yGen j :: P.patternedWordList π (P.tailBlock v))) =
        R.decomp.evalNF (P.yGen j) * R.decomp.evalNF (P.evalPatternedWord π (P.tailBlock v)) := by
      rw [R.evalNF_evalNFList, List.map_cons, List.prod_cons, ← R.evalNF_evalNFList,
        ← P.evalPatternedWord_apply]
    have hpat : R.decomp.evalNF (P.evalPattern (j :: π)) =
        R.decomp.evalNF (P.yGen j) * R.decomp.evalNF (P.evalPattern π) := by
      rw [P.evalPattern_apply, List.map_cons, R.evalNF_evalNFList, List.map_cons, List.prod_cons,
        ← R.evalNF_evalNFList, ← P.evalPattern_apply]
    rw [hcons, ih (P.tailBlock v), ← mul_assoc (R.decomp.evalNF (P.yGen j)),
      R.evalNF_mul_evalCoords, ← mul_assoc, ← mul_assoc, ← R.decomp.evalCoords_add,
      Matrix.mulVec_mulVec, VirtuallyAbelianPresentation.wordMatrixA0, ← P.blockConjMatrix_mul,
      Matrix.mul_one, mul_assoc, ← hpat]
    have hA : P.xGenMatrix.mulVec (natToIntVec (P.headBlock v)) +
        (P.blockConjMatrix (P.conjMatrix (P.yGen j).transIdx) π).mulVec
          (natToIntVec (P.tailBlock v)) =
        (P.blockConjMatrix 1 (j :: π)).mulVec (natToIntVec v) := by
      rw [P.blockConjMatrix_mulVec_cons, Matrix.one_mul, Matrix.one_mul]
    exact congrArg (· * R.decomp.evalNF (P.evalPattern (j :: π)))
      (congrArg R.decomp.evalCoords hA)

/-- Explicit normal form of a patterned word at the identity transversal element. -/
theorem evalPatternedWord_eq (R : Realizes P G φ S ω)
    (π : List (Fin P.yGenList.length)) (v : Fin (P.patternDim π) → ℕ) :
    P.evalPatternedWord π v =
      ⟨(P.wordMatrixA0 π).mulVec (fun j ↦ (v j : ℤ)) + P.wordVecB0 π, P.patternTrans π⟩ := by
  apply R.decomp.evalNF_injective
  rw [R.evalNF_evalPatternedWord_eq_mul_evalPattern, SubgroupTransversal.evalNF_apply,
    SubgroupTransversal.evalNF_apply, R.decomp.evalCoords_add, mul_assoc, P.wordVecB0_apply,
    P.patternTrans_apply]

/-- Pattern conjugation normal form: `τ_t(\overline{π}) = B_t^π · s`. -/
theorem evalNF_conj_evalPattern (R : Realizes P G φ S ω) (t : Fin P.index)
    (π : List (Fin P.yGenList.length)) :
    R.decomp.trans t * R.decomp.evalNF (P.evalPattern π) * (R.decomp.trans t)⁻¹ =
      R.decomp.evalNF ⟨P.wordVecB t π, P.conjPatternTrans t π⟩ := by
  rw [← R.evalNF_conjNF]; rfl

/-- Matrix representation of conjugated patterned words:
`τ_t(\overline{w}) = (A_t^π · φ_π(w) + B_t^π) · s`. -/
theorem evalNF_conj_evalPatternedWord (R : Realizes P G φ S ω) (t : Fin P.index)
    (π : List (Fin P.yGenList.length)) (v : Fin (P.patternDim π) → ℕ) :
    R.decomp.trans t * R.decomp.evalNF (P.evalPatternedWord π v) * (R.decomp.trans t)⁻¹ =
      R.decomp.evalNF
        ⟨(P.wordMatrixA t π).mulVec (fun j ↦ (v j : ℤ)) + P.wordVecB t π,
          P.conjPatternTrans t π⟩ := by
  rw [R.evalNF_evalPatternedWord_eq_mul_evalPattern]
  have hsplit : R.decomp.trans t * (R.decomp.evalCoords
      ((P.wordMatrixA0 π).mulVec (fun j ↦ (v j : ℤ))) * R.decomp.evalNF (P.evalPattern π)) *
      (R.decomp.trans t)⁻¹ =
      (R.decomp.trans t * R.decomp.evalCoords ((P.wordMatrixA0 π).mulVec (fun j ↦ (v j : ℤ))) *
        (R.decomp.trans t)⁻¹) *
      (R.decomp.trans t * R.decomp.evalNF (P.evalPattern π) * (R.decomp.trans t)⁻¹) := by group
  rw [hsplit, ← R.evalCoords_conjMatrix, R.evalNF_conj_evalPattern,
    SubgroupTransversal.evalNF_apply, SubgroupTransversal.evalNF_apply,
    R.decomp.evalCoords_add, mul_assoc, Matrix.mulVec_mulVec, ← P.wordMatrixA_apply]

/-- Under any realization, `P.conjMatrix P.zeroTrans = 1`. -/
theorem conjMatrix_zeroTrans (R : Realizes P G φ S ω) : P.conjMatrix P.zeroTrans = 1 := by
  ext i j
  have h := R.evalCoords_conjMatrix P.zeroTrans (Pi.single j (1 : ℤ))
  rw [R.trans_zeroTrans, one_mul, inv_one, mul_one] at h
  have hv := congrFun (R.decomp.evalCoords_injective h) i
  simpa [Matrix.mulVec, dotProduct, Matrix.one_apply, Pi.single_apply, eq_comm] using hv

/-- Specialization of `conjPatternTrans` at `t = P.zeroTrans`. -/
theorem conjPatternTrans_zeroTrans (R : Realizes P G φ S ω) (π : List (Fin P.yGenList.length)) :
    P.conjPatternTrans P.zeroTrans π = P.patternTrans π := by
  have h := R.evalNF_conj_evalPattern P.zeroTrans π
  rw [R.trans_zeroTrans, one_mul, inv_one, mul_one] at h
  rw [P.patternTrans_apply]
  exact congrArg NormalFormWord.transIdx (R.decomp.evalNF_injective h.symm)

/-- Specialization of `wordVecB` at `t = P.zeroTrans`. -/
theorem wordVecB_zeroTrans (R : Realizes P G φ S ω) (π : List (Fin P.yGenList.length)) :
    P.wordVecB P.zeroTrans π = P.wordVecB0 π := by
  have h := R.evalNF_conj_evalPattern P.zeroTrans π
  rw [R.trans_zeroTrans, one_mul, inv_one, mul_one] at h
  rw [P.wordVecB0_apply]
  exact congrArg NormalFormWord.coords (R.decomp.evalNF_injective h.symm)

/-- Specialization of `wordMatrixA` at `t = P.zeroTrans`. -/
theorem wordMatrixA_zeroTrans (R : Realizes P G φ S ω) (π : List (Fin P.yGenList.length)) :
    P.wordMatrixA P.zeroTrans π = P.wordMatrixA0 π := by
  rw [P.wordMatrixA_apply, R.conjMatrix_zeroTrans, Matrix.one_mul]

/-- Specialization of `conjPatternTrans` at `t = P.idTrans`. -/
theorem conjPatternTrans_idTrans (R : Realizes P G φ S ω) (π : List (Fin P.yGenList.length)) :
    P.conjPatternTrans P.idTrans π = P.patternTrans π := by
  rw [R.idTrans_eq_zeroTrans, R.conjPatternTrans_zeroTrans]

/-- Specialization of `wordVecB` at `t = P.idTrans`. -/
theorem wordVecB_idTrans (R : Realizes P G φ S ω) (π : List (Fin P.yGenList.length)) :
    P.wordVecB P.idTrans π = P.wordVecB0 π := by
  rw [R.idTrans_eq_zeroTrans, R.wordVecB_zeroTrans]

/-- Specialization of `wordMatrixA` at `t = P.idTrans`. -/
theorem wordMatrixA_idTrans (R : Realizes P G φ S ω) (π : List (Fin P.yGenList.length)) :
    P.wordMatrixA P.idTrans π = P.wordMatrixA0 π := by
  rw [R.idTrans_eq_zeroTrans, R.wordMatrixA_zeroTrans]

/-! ### Proposition 3.12: Coset Criteria for Subgroups of `ℤ^n` -/

/-- Subgroup `H ≤ N` generated by a finite family `Hgens : Fin d → Fin P.rank → ℤ`. -/
def subgroupOfGens (R : Realizes P G φ S ω) {d : ℕ} (Hgens : Fin d → Fin P.rank → ℤ) :
    Subgroup G :=
  Subgroup.closure (Set.range fun j : Fin d ↦ R.decomp.evalCoords (Hgens j))

/-- `R.subgroupOfGens Hgens` is contained in `R.decomp.subgroup`. -/
theorem subgroupOfGens_le (R : Realizes P G φ S ω) {d : ℕ} (Hgens : Fin d → Fin P.rank → ℤ) :
    R.subgroupOfGens Hgens ≤ R.decomp.subgroup := by
  rw [subgroupOfGens, Subgroup.closure_le]
  rintro _ ⟨j, rfl⟩
  exact R.decomp.evalCoords_mem (Hgens j)

/-- Lattice-span membership characterization in `R.subgroupOfGens Hgens`. -/
theorem evalCoords_mem_subgroupOfGens_iff (R : Realizes P G φ S ω) {d : ℕ}
    (Hgens : Fin d → Fin P.rank → ℤ) (z : Fin P.rank → ℤ) :
    R.decomp.evalCoords z ∈ R.subgroupOfGens Hgens ↔
      ∃ lam : Fin d → ℤ, ∀ i : Fin P.rank, z i = ∑ j : Fin d, lam j * Hgens j i := by
  constructor
  · intro hz
    let K : Subgroup G :=
      { carrier := {g | ∃ lam : Fin d → ℤ,
          g = R.decomp.evalCoords (fun i ↦ ∑ j : Fin d, lam j * Hgens j i)}
        one_mem' := ⟨0, by
          simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]
          exact R.decomp.evalCoords_zero.symm⟩
        mul_mem' := by
          rintro _ _ ⟨l₁, rfl⟩ ⟨l₂, rfl⟩
          refine ⟨l₁ + l₂, ?_⟩
          rw [← R.decomp.evalCoords_add]; congr 1; funext i
          simp [add_mul, Finset.sum_add_distrib]
        inv_mem' := by
          rintro _ ⟨l, rfl⟩
          refine ⟨-l, ?_⟩
          rw [← R.decomp.evalCoords_neg]; congr 1; funext i
          simp [Finset.sum_neg_distrib] }
    have hle : R.subgroupOfGens Hgens ≤ K := by
      rw [subgroupOfGens, Subgroup.closure_le]
      rintro _ ⟨j, rfl⟩
      refine ⟨Pi.single j 1, ?_⟩
      dsimp only; congr 1; funext i; simp [Pi.single_apply]
    obtain ⟨lam, hlam⟩ := hle hz
    exact ⟨lam, congrFun (R.decomp.evalCoords_injective hlam)⟩
  · rintro ⟨lam, hlam⟩
    have hsum : ∀ s : Finset (Fin d),
        R.decomp.evalCoords (fun i ↦ ∑ j ∈ s, lam j * Hgens j i) ∈ R.subgroupOfGens Hgens :=
      fun s ↦ by
        classical
        refine Finset.induction_on s ?_ fun a s' ha ih ↦ ?_
        · simp only [Finset.sum_empty]
          exact R.decomp.evalCoords_zero.symm ▸ (R.subgroupOfGens Hgens).one_mem
        · have heq : (fun i ↦ ∑ j ∈ insert a s', lam j * Hgens j i) =
              lam a • Hgens a + fun i ↦ ∑ j ∈ s', lam j * Hgens j i := by
            funext i; simp [Finset.sum_insert ha]
          rw [heq, R.decomp.evalCoords_add, R.decomp.evalCoords_zsmul]
          exact (R.subgroupOfGens Hgens).mul_mem
            ((R.subgroupOfGens Hgens).zpow_mem (Subgroup.subset_closure ⟨a, rfl⟩) _) ih
    have hz_eq : z = fun i ↦ ∑ j : Fin d, lam j * Hgens j i := funext hlam
    rw [hz_eq]; exact hsum Finset.univ

end Realizes

namespace VirtuallyAbelianPresentation

variable (P : VirtuallyAbelianPresentation)

/-- Purely arithmetic right `H`-coset equivalence between two patterned words. -/
def sameCosetCoords {d : ℕ} (Hgens : Fin d → Fin P.rank → ℤ)
    (π μ : List (Fin P.yGenList.length))
    (v : Fin (P.patternDim π) → ℕ) (w : Fin (P.patternDim μ) → ℕ) : Prop :=
  P.patternTrans π = P.patternTrans μ ∧
  ∃ lam : Fin d → ℤ, ∀ i : Fin P.rank,
    (P.wordMatrixA0 π).mulVec (fun j ↦ (v j : ℤ)) i + P.wordVecB0 π i -
      ((P.wordMatrixA0 μ).mulVec (fun j ↦ (w j : ℤ)) i + P.wordVecB0 μ i) =
    ∑ j : Fin d, lam j * Hgens j i

/-- Unfolding characterization of `sameCosetCoords`. -/
theorem sameCosetCoords_iff {d : ℕ} (Hgens : Fin d → Fin P.rank → ℤ)
    (π μ : List (Fin P.yGenList.length))
    (v : Fin (P.patternDim π) → ℕ) (w : Fin (P.patternDim μ) → ℕ) :
    P.sameCosetCoords Hgens π μ v w ↔
      P.patternTrans π = P.patternTrans μ ∧
      ∃ lam : Fin d → ℤ, ∀ i : Fin P.rank,
        (P.wordMatrixA0 π).mulVec (fun j ↦ (v j : ℤ)) i + P.wordVecB0 π i -
          ((P.wordMatrixA0 μ).mulVec (fun j ↦ (w j : ℤ)) i + P.wordVecB0 μ i) =
        ∑ j : Fin d, lam j * Hgens j i := Iff.rfl

/-- Reflexivity of `sameCosetCoords`. -/
theorem sameCosetCoords_refl {d : ℕ} (Hgens : Fin d → Fin P.rank → ℤ)
    (π : List (Fin P.yGenList.length)) (v : Fin (P.patternDim π) → ℕ) :
    P.sameCosetCoords Hgens π π v v :=
  ⟨rfl, 0, fun _ ↦ by simp⟩

/-- Symmetry of `sameCosetCoords`. -/
theorem sameCosetCoords_symm {d : ℕ} {Hgens : Fin d → Fin P.rank → ℤ}
    {π μ : List (Fin P.yGenList.length)}
    {v : Fin (P.patternDim π) → ℕ} {w : Fin (P.patternDim μ) → ℕ}
    (h : P.sameCosetCoords Hgens π μ v w) : P.sameCosetCoords Hgens μ π w v := by
  obtain ⟨ht, lam, hlam⟩ := h
  refine ⟨ht.symm, -lam, fun i ↦ ?_⟩
  have hi := hlam i
  simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
  linarith

/-- Transitivity of `sameCosetCoords`. -/
theorem sameCosetCoords_trans {d : ℕ} {Hgens : Fin d → Fin P.rank → ℤ}
    {π μ ν : List (Fin P.yGenList.length)}
    {u : Fin (P.patternDim π) → ℕ} {v : Fin (P.patternDim μ) → ℕ}
    {w : Fin (P.patternDim ν) → ℕ}
    (h₁ : P.sameCosetCoords Hgens π μ u v) (h₂ : P.sameCosetCoords Hgens μ ν v w) :
    P.sameCosetCoords Hgens π ν u w := by
  obtain ⟨ht₁, l₁, hl₁⟩ := h₁; obtain ⟨ht₂, l₂, hl₂⟩ := h₂
  refine ⟨ht₁.trans ht₂, l₁ + l₂, fun i ↦ ?_⟩
  have h1 := hl₁ i; have h2 := hl₂ i
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  linarith

end VirtuallyAbelianPresentation

/-- Two patterned words represent elements in the same right `H`-coset iff their patterns have the
same transversal index and the coordinate difference lies in the `ℤ`-span of `Hgens`. -/
theorem Realizes.sameCoset_iff {P : VirtuallyAbelianPresentation} {G : Type*} [Group G]
    {φ : G →* G} {S : Finset G} {ω : S → ℕ+} (R : Realizes P G φ S ω)
    {d : ℕ} (Hgens : Fin d → Fin P.rank → ℤ)
    (π μ : List (Fin P.yGenList.length))
    (v : Fin (P.patternDim π) → ℕ) (w : Fin (P.patternDim μ) → ℕ) :
    R.decomp.evalNF (P.evalPatternedWord π v) *
        (R.decomp.evalNF (P.evalPatternedWord μ w))⁻¹ ∈ R.subgroupOfGens Hgens ↔
      P.sameCosetCoords Hgens π μ v w := by
  rw [R.evalPatternedWord_eq π v, R.evalPatternedWord_eq μ w, P.sameCosetCoords_iff]
  set z₁ : Fin P.rank → ℤ := (P.wordMatrixA0 π).mulVec (fun j ↦ (v j : ℤ)) + P.wordVecB0 π
  set z₂ : Fin P.rank → ℤ := (P.wordMatrixA0 μ).mulVec (fun j ↦ (w j : ℤ)) + P.wordVecB0 μ
  have hdiff : P.patternTrans π = P.patternTrans μ →
      R.decomp.evalNF ⟨z₁, P.patternTrans π⟩ * (R.decomp.evalNF ⟨z₂, P.patternTrans μ⟩)⁻¹ =
        R.decomp.evalCoords (z₁ - z₂) := fun ht ↦ by
    rw [ht, SubgroupTransversal.evalNF_apply, SubgroupTransversal.evalNF_apply, mul_inv_rev,
      mul_assoc, ← mul_assoc (R.decomp.trans _), mul_inv_cancel, one_mul, ← R.decomp.evalCoords_neg,
      ← R.decomp.evalCoords_add, ← sub_eq_add_neg]
  constructor
  · intro hmem
    have hN : R.decomp.evalNF ⟨z₁, P.patternTrans π⟩ *
        (R.decomp.evalNF ⟨z₂, P.patternTrans μ⟩)⁻¹ ∈ R.decomp.subgroup :=
      R.subgroupOfGens_le Hgens hmem
    have ht : P.patternTrans π = P.patternTrans μ := by
      have hidx := (R.decomp.transIdx_eq_iff _ _).mpr hN
      simpa [SubgroupTransversal.transIdx_apply, R.decomp.normalForm_evalNF] using hidx
    refine ⟨ht, ?_⟩
    rw [hdiff ht, R.evalCoords_mem_subgroupOfGens_iff] at hmem
    exact hmem
  · rintro ⟨ht, lam, hlam⟩
    rw [hdiff ht, R.evalCoords_mem_subgroupOfGens_iff]
    exact ⟨lam, hlam⟩

/-! ### Definitions 3.13 & 3.15 and Remark 3.14: Partial Order and Well-Ordering on Cosets -/

private def finNatLexLt {m : ℕ} (a b : Fin m → ℕ) : Prop :=
  ∃ k : Fin m, (∀ j < k, a j = b j) ∧ a k < b k

private theorem finNatLexLt_irrefl {m : ℕ} (a : Fin m → ℕ) : ¬ finNatLexLt a a := by
  rintro ⟨k, _, hlt⟩; exact Nat.lt_irrefl _ hlt

private theorem finNatLexLt_trans {m : ℕ} {a b c : Fin m → ℕ}
    (h₁ : finNatLexLt a b) (h₂ : finNatLexLt b c) : finNatLexLt a c := by
  obtain ⟨k₁, heq₁, hlt₁⟩ := h₁; obtain ⟨k₂, heq₂, hlt₂⟩ := h₂
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact ⟨k₁, fun j hj ↦ (heq₁ j hj).trans (heq₂ j (hj.trans hlt)), heq₂ k₁ hlt ▸ hlt₁⟩
  · exact ⟨k₁, fun j hj ↦ (heq₁ j hj).trans (heq₂ j hj), hlt₁.trans hlt₂⟩
  · exact ⟨k₂, fun j hj ↦ (heq₁ j (hj.trans hgt)).trans (heq₂ j hj), heq₁ k₂ hgt ▸ hlt₂⟩

private theorem finNatLexLt_trichotomy {m : ℕ} (a b : Fin m → ℕ) :
    finNatLexLt a b ∨ a = b ∨ finNatLexLt b a := by
  classical
  by_cases hab : a = b
  · exact Or.inr (Or.inl hab)
  · have hex : ∃ i : Fin m, a i ≠ b i := by
      by_contra h; push Not at h; exact hab (funext h)
    let S : Finset (Fin m) := Finset.univ.filter fun i ↦ a i ≠ b i
    have hSne : S.Nonempty := by
      obtain ⟨i, hi⟩ := hex; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    let k := S.min' hSne
    have hk_ne : a k ≠ b k := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
    have hlt_eq : ∀ j < k, a j = b j := fun j hj ↦ by
      by_contra hne
      exact not_le_of_gt hj (Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))
    rcases lt_or_gt_of_ne hk_ne with h | h
    · exact Or.inl ⟨k, hlt_eq, h⟩
    · exact Or.inr (Or.inr ⟨k, fun j hj ↦ (hlt_eq j hj).symm, h⟩)

private theorem wellFounded_finNatLexLt : ∀ m : ℕ, WellFounded (@finNatLexLt m)
  | 0 => ⟨fun a ↦ ⟨a, fun _ h ↦ by obtain ⟨k, _⟩ := h; exact Fin.elim0 k⟩⟩
  | m + 1 => by
    have ih := wellFounded_finNatLexLt m
    have hwf : WellFounded (Prod.Lex (· < ·) (@finNatLexLt m)) :=
      WellFounded.prod_lex Nat.lt_wfRel.wf ih
    refine Subrelation.wf (r := InvImage (Prod.Lex (· < ·) (@finNatLexLt m))
      fun a : Fin (m + 1) → ℕ ↦ (a 0, fun i : Fin m ↦ a i.succ)) ?_ (InvImage.wf _ hwf)
    intro a b ⟨k, heq, hlt⟩
    refine Fin.cases ?_ ?_ k heq hlt
    · intro _ h0; exact Prod.Lex.left _ _ h0
    · intro k' heq' hlt'
      have h0 : a 0 = b 0 := heq' 0 (Fin.succ_pos k')
      rw [InvImage, h0]
      exact Prod.Lex.right _ ⟨k', fun j hj ↦ heq' j.succ (Fin.succ_lt_succ_iff.mpr hj), hlt'⟩

namespace VirtuallyAbelianPresentation

variable (P : VirtuallyAbelianPresentation)

/-- Strict lexicographic comparison on `(ω_S(w), v 0, …, v (m_π - 1))`. -/
def wordLexLt (π : List (Fin P.yGenList.length)) (v₁ v₂ : Fin (P.patternDim π) → ℕ) : Prop :=
  P.weightPatternedWord π v₁ < P.weightPatternedWord π v₂ ∨
    (P.weightPatternedWord π v₁ = P.weightPatternedWord π v₂ ∧
      ∃ k : Fin (P.patternDim π), (∀ j < k, v₁ j = v₂ j) ∧ v₁ k < v₂ k)

/-- Unfolding characterization of `wordLexLt`. -/
theorem wordLexLt_iff (π : List (Fin P.yGenList.length)) (v₁ v₂ : Fin (P.patternDim π) → ℕ) :
    P.wordLexLt π v₁ v₂ ↔
      P.weightPatternedWord π v₁ < P.weightPatternedWord π v₂ ∨
        (P.weightPatternedWord π v₁ = P.weightPatternedWord π v₂ ∧
          ∃ k : Fin (P.patternDim π), (∀ j < k, v₁ j = v₂ j) ∧ v₁ k < v₂ k) := Iff.rfl

/-- `wordLexLt` is irreflexive. -/
theorem wordLexLt_irrefl (π : List (Fin P.yGenList.length)) (v : Fin (P.patternDim π) → ℕ) :
    ¬ P.wordLexLt π v v := by
  rintro (hlt | ⟨_, hlex⟩)
  · exact Nat.lt_irrefl _ hlt
  · exact finNatLexLt_irrefl v hlex

/-- `wordLexLt` is transitive. -/
theorem wordLexLt_trans {π : List (Fin P.yGenList.length)}
    {v₁ v₂ v₃ : Fin (P.patternDim π) → ℕ}
    (h₁ : P.wordLexLt π v₁ v₂) (h₂ : P.wordLexLt π v₂ v₃) : P.wordLexLt π v₁ v₃ := by
  rcases h₁ with hw₁ | ⟨hwe₁, hl₁⟩ <;> rcases h₂ with hw₂ | ⟨hwe₂, hl₂⟩
  · exact Or.inl (hw₁.trans hw₂)
  · exact Or.inl (hwe₂ ▸ hw₁)
  · exact Or.inl (hwe₁.symm ▸ hw₂)
  · exact Or.inr ⟨hwe₁.trans hwe₂, finNatLexLt_trans hl₁ hl₂⟩

/-- `wordLexLt` is trichotomous. -/
theorem wordLexLt_trichotomy (π : List (Fin P.yGenList.length))
    (v₁ v₂ : Fin (P.patternDim π) → ℕ) :
    P.wordLexLt π v₁ v₂ ∨ v₁ = v₂ ∨ P.wordLexLt π v₂ v₁ := by
  rcases lt_trichotomy (P.weightPatternedWord π v₁) (P.weightPatternedWord π v₂) with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases finNatLexLt_trichotomy v₁ v₂ with hl | rfl | hr
    · exact Or.inl (Or.inr ⟨h, hl⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr ⟨h.symm, hr⟩))
  · exact Or.inr (Or.inr (Or.inl h))

/-- `wordLexLt` is well-founded. -/
theorem wellFounded_wordLexLt (π : List (Fin P.yGenList.length)) :
    WellFounded (P.wordLexLt π) := by
  have hwf : WellFounded (Prod.Lex (· < ·) (@finNatLexLt (P.patternDim π))) :=
    WellFounded.prod_lex Nat.lt_wfRel.wf (wellFounded_finNatLexLt (P.patternDim π))
  refine Subrelation.wf (r := InvImage (Prod.Lex (· < ·) (@finNatLexLt (P.patternDim π)))
    fun v ↦ (P.weightPatternedWord π v, v)) ?_ (InvImage.wf _ hwf)
  rintro a b (hw | ⟨heq, hlex⟩)
  · exact Prod.Lex.left _ _ hw
  · rw [InvImage, heq]; exact Prod.Lex.right _ hlex

/-- Partial order `≤_{H,π}` on `π`-patterned words. -/
def cosetWordLe {d : ℕ} (Hgens : Fin d → Fin P.rank → ℤ) (π : List (Fin P.yGenList.length))
    (v₁ v₂ : Fin (P.patternDim π) → ℕ) : Prop :=
  v₁ = v₂ ∨ (P.sameCosetCoords Hgens π π v₁ v₂ ∧ P.wordLexLt π v₁ v₂)

/-- Unfolding characterization of `cosetWordLe`. -/
theorem cosetWordLe_iff {d : ℕ} (Hgens : Fin d → Fin P.rank → ℤ)
    (π : List (Fin P.yGenList.length)) (v₁ v₂ : Fin (P.patternDim π) → ℕ) :
    P.cosetWordLe Hgens π v₁ v₂ ↔
      v₁ = v₂ ∨ (P.sameCosetCoords Hgens π π v₁ v₂ ∧ P.wordLexLt π v₁ v₂) := Iff.rfl

/-- `cosetWordLe` is reflexive. -/
theorem cosetWordLe_refl {d : ℕ} (Hgens : Fin d → Fin P.rank → ℤ)
    (π : List (Fin P.yGenList.length)) (v : Fin (P.patternDim π) → ℕ) :
    P.cosetWordLe Hgens π v v := Or.inl rfl

/-- `cosetWordLe` is antisymmetric. -/
theorem cosetWordLe_antisymm {d : ℕ} {Hgens : Fin d → Fin P.rank → ℤ}
    {π : List (Fin P.yGenList.length)} {v₁ v₂ : Fin (P.patternDim π) → ℕ}
    (h₁ : P.cosetWordLe Hgens π v₁ v₂) (h₂ : P.cosetWordLe Hgens π v₂ v₁) : v₁ = v₂ := by
  rcases h₁ with rfl | ⟨_, hl₁⟩
  · rfl
  · rcases h₂ with rfl | ⟨_, hl₂⟩
    · rfl
    · exact absurd (P.wordLexLt_trans hl₁ hl₂) (P.wordLexLt_irrefl π v₁)

/-- `cosetWordLe` is transitive. -/
theorem cosetWordLe_trans {d : ℕ} {Hgens : Fin d → Fin P.rank → ℤ}
    {π : List (Fin P.yGenList.length)} {v₁ v₂ v₃ : Fin (P.patternDim π) → ℕ}
    (h₁ : P.cosetWordLe Hgens π v₁ v₂) (h₂ : P.cosetWordLe Hgens π v₂ v₃) :
    P.cosetWordLe Hgens π v₁ v₃ := by
  rcases h₁ with rfl | ⟨hc₁, hl₁⟩
  · exact h₂
  · rcases h₂ with rfl | ⟨hc₂, hl₂⟩
    · exact Or.inr ⟨hc₁, hl₁⟩
    · exact Or.inr ⟨P.sameCosetCoords_trans hc₁ hc₂, P.wordLexLt_trans hl₁ hl₂⟩

/-- `cosetWordLe` is total on any `H`-coset in `W^π`. -/
theorem cosetWordLe_total_of_sameCoset {d : ℕ} {Hgens : Fin d → Fin P.rank → ℤ}
    {π : List (Fin P.yGenList.length)} {v₁ v₂ : Fin (P.patternDim π) → ℕ}
    (hc : P.sameCosetCoords Hgens π π v₁ v₂) :
    P.cosetWordLe Hgens π v₁ v₂ ∨ P.cosetWordLe Hgens π v₂ v₁ := by
  rcases P.wordLexLt_trichotomy π v₁ v₂ with hl | rfl | hr
  · exact Or.inl (Or.inr ⟨hc, hl⟩)
  · exact Or.inl (Or.inl rfl)
  · exact Or.inr (Or.inr ⟨P.sameCosetCoords_symm hc, hr⟩)

/-- `cosetWordLe` respects word weight. -/
theorem weight_le_of_cosetWordLe {d : ℕ} {Hgens : Fin d → Fin P.rank → ℤ}
    {π : List (Fin P.yGenList.length)} {v₁ v₂ : Fin (P.patternDim π) → ℕ}
    (h : P.cosetWordLe Hgens π v₁ v₂) :
    P.weightPatternedWord π v₁ ≤ P.weightPatternedWord π v₂ := by
  rcases h with rfl | ⟨_, hw | ⟨heq, _⟩⟩
  · exact le_rfl
  · exact hw.le
  · exact heq.le

/-- Minimal `H`-coset representatives `V_H^π ⊆ ℕ^{m_π}`. -/
def minCosetSet {d : ℕ} (Hgens : Fin d → Fin P.rank → ℤ) (π : List (Fin P.yGenList.length)) :
    Set (Fin (P.patternDim π) → ℕ) :=
  {v | ∀ w, P.sameCosetCoords Hgens π π v w → P.cosetWordLe Hgens π v w}

/-- Unfolding characterization of `minCosetSet`. -/
theorem mem_minCosetSet_iff {d : ℕ} (Hgens : Fin d → Fin P.rank → ℤ)
    (π : List (Fin P.yGenList.length)) (v : Fin (P.patternDim π) → ℕ) :
    v ∈ P.minCosetSet Hgens π ↔
      ∀ w, P.sameCosetCoords Hgens π π v w → P.cosetWordLe Hgens π v w := Iff.rfl

/-- Equivalent negation form: `v ∈ V_H^π` iff no coset-equivalent word is strictly lex-smaller. -/
theorem mem_minCosetSet_iff_not_exists_lt {d : ℕ} (Hgens : Fin d → Fin P.rank → ℤ)
    (π : List (Fin P.yGenList.length)) (v : Fin (P.patternDim π) → ℕ) :
    v ∈ P.minCosetSet Hgens π ↔
      ¬ ∃ w, P.sameCosetCoords Hgens π π w v ∧ P.wordLexLt π w v := by
  constructor
  · rintro hv ⟨w, hcwv, hlt⟩
    have hle := hv w (P.sameCosetCoords_symm hcwv)
    have hweq := P.cosetWordLe_antisymm hle (Or.inr ⟨hcwv, hlt⟩)
    subst hweq; exact P.wordLexLt_irrefl π v hlt
  · intro hno w hcvw
    rcases P.cosetWordLe_total_of_sameCoset hcvw with hle | hge
    · exact hle
    · rcases hge with rfl | ⟨hcwv, hlt⟩
      · exact Or.inl rfl
      · exact absurd ⟨w, hcwv, hlt⟩ hno

/-- Every coset intersecting `W^π` has a unique `cosetWordLe`-minimum in `V_H^π`. -/
theorem existsUnique_minCosetSet_of_sameCoset {d : ℕ} (Hgens : Fin d → Fin P.rank → ℤ)
    (π : List (Fin P.yGenList.length)) (v₀ : Fin (P.patternDim π) → ℕ) :
    ∃! v, v ∈ P.minCosetSet Hgens π ∧ P.sameCosetCoords Hgens π π v v₀ := by
  let S : Set (Fin (P.patternDim π) → ℕ) := {w | P.sameCosetCoords Hgens π π w v₀}
  have hne : S.Nonempty := ⟨v₀, P.sameCosetCoords_refl Hgens π v₀⟩
  let m := (P.wellFounded_wordLexLt π).min S hne
  have hmS : m ∈ S := (P.wellFounded_wordLexLt π).min_mem S hne
  have hm_min : m ∈ P.minCosetSet Hgens π := by
    rw [P.mem_minCosetSet_iff_not_exists_lt]
    rintro ⟨w, hwm, hlt⟩
    have hwS : w ∈ S := P.sameCosetCoords_trans hwm hmS
    exact (P.wellFounded_wordLexLt π).not_lt_min S hwS hlt
  refine ⟨m, ⟨hm_min, hmS⟩, ?_⟩
  rintro v ⟨hv_min, hvS⟩
  have hcm : P.sameCosetCoords Hgens π π v m :=
    P.sameCosetCoords_trans hvS (P.sameCosetCoords_symm hmS)
  exact P.cosetWordLe_antisymm (hv_min m hcm) (hm_min v (P.sameCosetCoords_symm hcm))

/-! ### Proposition 3.16: Computable Polyhedral Description of `V_H^π` -/

/-- Lift linear forms on `(x, y, λ) ∈ ℤ^m × ℤ^m × ℤ^d` to `ℤ^{m + (m + d)}`. -/
private def liftTriple {m d : ℕ} (ux uy : Fin m → ℤ) (ul : Fin d → ℤ) :
    Fin (m + (m + d)) → ℤ :=
  Fin.append ux (Fin.append uy ul)

private theorem sum_liftTriple {m d : ℕ} (ux uy x y : Fin m → ℤ) (ul lam : Fin d → ℤ) :
    ∑ t : Fin (m + (m + d)), liftTriple ux uy ul t * Fin.append x (Fin.append y lam) t =
      (∑ i : Fin m, ux i * x i) + (∑ i : Fin m, uy i * y i) +
      (∑ j : Fin d, ul j * lam j) := by
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  simp [liftTriple, add_assoc]

/-- Computable polyhedral description of `φ_π(V_H^π) ⊆ ℤ^{m_π}`. -/
def minCosetDesc {d : ℕ} (Hgens : Fin d → Fin P.rank → ℤ) (π : List (Fin P.yGenList.length)) :
    PolyhedralSet.Desc (P.patternDim π) :=
  let m := P.patternDim π
  let nonnegY : PolyhedralSet.Desc (m + (m + d)) :=
    PolyhedralSet.Desc.listInter ((List.finRange m).map fun i ↦
      PolyhedralSet.Desc.ge (liftTriple 0 (Pi.single i 1) 0) 0)
  let sameCosetD : PolyhedralSet.Desc (m + (m + d)) :=
    PolyhedralSet.Desc.listInter ((List.finRange P.rank).map fun r ↦
      PolyhedralSet.Desc.ofConstraint (PolyhedralSet.ElementaryConstraint.eq
        (liftTriple (fun j ↦ -(P.wordMatrixA0 π r j)) (fun j ↦ P.wordMatrixA0 π r j)
          (fun s ↦ -Hgens s r)) 0))
  let wtVec : Fin m → ℤ := fun j ↦ (P.weightVecA π j : ℤ)
  let wtGt : PolyhedralSet.Desc (m + (m + d)) :=
    PolyhedralSet.Desc.ofConstraint (PolyhedralSet.ElementaryConstraint.gt
      (liftTriple wtVec (fun j ↦ -wtVec j) 0) 0)
  let wtEq : PolyhedralSet.Desc (m + (m + d)) :=
    PolyhedralSet.Desc.ofConstraint (PolyhedralSet.ElementaryConstraint.eq
      (liftTriple wtVec (fun j ↦ -wtVec j) 0) 0)
  let lexBranch (k : Fin m) : PolyhedralSet.Desc (m + (m + d)) :=
    let eqPrev := PolyhedralSet.Desc.listInter (((List.finRange m).filter fun j ↦ j < k).map
      fun j ↦ PolyhedralSet.Desc.ofConstraint (PolyhedralSet.ElementaryConstraint.eq
        (liftTriple (Pi.single j 1) (Pi.single j (-1)) 0) 0))
    let gtK := PolyhedralSet.Desc.ofConstraint (PolyhedralSet.ElementaryConstraint.gt
      (liftTriple (Pi.single k 1) (Pi.single k (-1)) 0) 0)
    (wtEq.inter eqPrev).inter gtK
  let lexLtD : PolyhedralSet.Desc (m + (m + d)) :=
    wtGt.union (PolyhedralSet.Desc.listUnion ((List.finRange m).map lexBranch))
  let badD : PolyhedralSet.Desc m :=
    ((nonnegY.inter sameCosetD).inter lexLtD).projectFirst m (m + d)
  (PolyhedralSet.Desc.natOrthant m).sdiff badD

/-- `(P.minCosetDesc Hgens π).toSet` equals the integer embedding of `P.minCosetSet Hgens π`. -/
theorem toSet_minCosetDesc {d : ℕ} (Hgens : Fin d → Fin P.rank → ℤ)
    (π : List (Fin P.yGenList.length)) :
    (P.minCosetDesc Hgens π).toSet =
      (fun v : Fin (P.patternDim π) → ℕ ↦ fun i ↦ (v i : ℤ)) '' P.minCosetSet Hgens π := by
  ext x
  simp only [minCosetDesc, PolyhedralSet.Desc.toSet_sdiff, PolyhedralSet.Desc.toSet_natOrthant,
    PolyhedralSet.Desc.toSet_projectFirst, PolyhedralSet.Desc.toSet_inter,
    PolyhedralSet.Desc.toSet_union, PolyhedralSet.Desc.toSet_listInter,
    PolyhedralSet.Desc.toSet_listUnion, PolyhedralSet.Desc.toSet_ofConstraint,
    PolyhedralSet.ElementaryConstraint.toSet_gt, Set.mem_sdiff, Set.mem_ofPred_eq,
    Set.mem_inter_iff, Set.mem_union, Set.mem_iInter, Set.mem_iUnion, List.mem_map,
    List.mem_finRange, true_and, Set.mem_image]
  have hwt_cast : ∀ v : Fin (P.patternDim π) → ℕ,
      (P.weightPatternedWord π v : ℤ) =
        (P.weightConstB π : ℤ) + ∑ j : Fin (P.patternDim π), (P.weightVecA π j : ℤ) * (v j : ℤ) :=
    fun v ↦ by
      rw [P.weightPatternedWord_eq]; push_cast
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  constructor
  · rintro ⟨hx_nonneg, hnotbad⟩
    let v : Fin (P.patternDim π) → ℕ := fun i ↦ (x i).toNat
    have hvx : (fun i ↦ (v i : ℤ)) = x := funext fun i ↦ Int.toNat_of_nonneg (hx_nonneg i)
    refine ⟨v, ?_, hvx⟩
    rw [P.mem_minCosetSet_iff_not_exists_lt]
    rintro ⟨w, ⟨_, lam, hlam⟩, hlex⟩
    apply hnotbad
    refine ⟨Fin.append (fun i ↦ (w i : ℤ)) lam, ?_⟩
    rw [← hvx]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro _ ⟨i, rfl⟩
      simp only [PolyhedralSet.Desc.toSet_ge, Set.mem_ofPred_eq]
      rw [sum_liftTriple]
      simp [Pi.single_apply]
    · rintro _ ⟨r, rfl⟩
      simp only [PolyhedralSet.Desc.toSet_ofConstraint, PolyhedralSet.ElementaryConstraint.toSet_eq,
        Set.mem_ofPred_eq]
      rw [sum_liftTriple]
      have hr := hlam r
      simp only [Matrix.mulVec, dotProduct, neg_mul, Finset.sum_neg_distrib] at hr ⊢
      have hcomm : ∑ s : Fin d, Hgens s r * lam s = ∑ s : Fin d, lam s * Hgens s r :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      linarith
    · rcases hlex with hwlt | ⟨hweq, k, hprev, hklt⟩
      · left
        rw [sum_liftTriple]
        have h1 := hwt_cast w; have h2 := hwt_cast v
        simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, neg_mul,
          Finset.sum_neg_distrib]
        omega
      · right
        refine ⟨_, ⟨k, rfl⟩, ?_⟩
        simp only [PolyhedralSet.Desc.toSet_inter, PolyhedralSet.Desc.toSet_listInter,
          PolyhedralSet.Desc.toSet_ofConstraint, PolyhedralSet.ElementaryConstraint.toSet_eq,
          PolyhedralSet.ElementaryConstraint.toSet_gt, Set.mem_inter_iff, Set.mem_ofPred_eq,
          Set.mem_iInter, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
          decide_eq_true_eq]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rw [sum_liftTriple]
          have h1 := hwt_cast w; have h2 := hwt_cast v
          simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, neg_mul,
            Finset.sum_neg_distrib]
          omega
        · rintro _ ⟨j, hj, rfl⟩
          simp only [PolyhedralSet.Desc.toSet_ofConstraint,
            PolyhedralSet.ElementaryConstraint.toSet_eq, Set.mem_ofPred_eq]
          rw [sum_liftTriple]
          simp [Pi.single_apply, hprev j hj]
        · rw [sum_liftTriple]
          simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, neg_mul, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte, Pi.zero_apply, Finset.sum_const_zero, add_zero]
          omega
  · rintro ⟨v, hv, rfl⟩
    refine ⟨fun i ↦ Int.natCast_nonneg (v i), ?_⟩
    rintro ⟨yl, ⟨hy_nonneg, hsame⟩, hlex⟩
    let y : Fin (P.patternDim π) → ℤ := fun i ↦ yl (Fin.castAdd d i)
    let lam : Fin d → ℤ := fun j ↦ yl (Fin.natAdd (P.patternDim π) j)
    have hyl : yl = Fin.append y lam := by
      funext t; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) t <;> simp [y, lam]
    rw [hyl] at hy_nonneg hsame hlex
    have hy0 : ∀ i, 0 ≤ y i := fun i ↦ by
      have hi := hy_nonneg _ ⟨i, rfl⟩
      simp only [PolyhedralSet.Desc.toSet_ge, Set.mem_ofPred_eq] at hi
      rw [sum_liftTriple] at hi
      simpa [Pi.single_apply] using hi
    let w : Fin (P.patternDim π) → ℕ := fun i ↦ (y i).toNat
    have hwy : (fun i ↦ (w i : ℤ)) = y := funext fun i ↦ Int.toNat_of_nonneg (hy0 i)
    rw [← hwy] at hsame hlex
    have hcwv : P.sameCosetCoords Hgens π π w v := by
      refine ⟨rfl, lam, fun r ↦ ?_⟩
      have hr := hsame _ ⟨r, rfl⟩
      simp only [PolyhedralSet.Desc.toSet_ofConstraint, PolyhedralSet.ElementaryConstraint.toSet_eq,
        Set.mem_ofPred_eq] at hr
      rw [sum_liftTriple] at hr
      simp only [Matrix.mulVec, dotProduct, neg_mul, Finset.sum_neg_distrib] at hr ⊢
      have hcomm : ∑ s : Fin d, Hgens s r * lam s = ∑ s : Fin d, lam s * Hgens s r :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      linarith
    have hlt : P.wordLexLt π w v := by
      rcases hlex with hwt | ⟨_, ⟨k, rfl⟩, hkbranch⟩
      · left
        rw [sum_liftTriple] at hwt
        have h1 := hwt_cast w; have h2 := hwt_cast v
        simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, neg_mul,
          Finset.sum_neg_distrib] at hwt
        omega
      · right
        simp only [PolyhedralSet.Desc.toSet_inter, PolyhedralSet.Desc.toSet_listInter,
          PolyhedralSet.Desc.toSet_ofConstraint, PolyhedralSet.ElementaryConstraint.toSet_eq,
          PolyhedralSet.ElementaryConstraint.toSet_gt, Set.mem_inter_iff, Set.mem_ofPred_eq,
          Set.mem_iInter, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
          decide_eq_true_eq] at hkbranch
        obtain ⟨⟨hweq, hprev⟩, hkgt⟩ := hkbranch
        rw [sum_liftTriple] at hweq hkgt
        have h1 := hwt_cast w; have h2 := hwt_cast v
        simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, neg_mul,
          Finset.sum_neg_distrib] at hweq
        simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, neg_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte, Pi.zero_apply, Finset.sum_const_zero, add_zero] at hkgt
        refine ⟨by omega, k, fun j hj ↦ ?_, by omega⟩
        have hjeq := hprev _ ⟨j, hj, rfl⟩
        simp only [PolyhedralSet.Desc.toSet_ofConstraint,
          PolyhedralSet.ElementaryConstraint.toSet_eq, Set.mem_ofPred_eq] at hjeq
        rw [sum_liftTriple] at hjeq
        simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, neg_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte, Pi.zero_apply, Finset.sum_const_zero, add_zero] at hjeq
        omega
    exact ((P.mem_minCosetSet_iff_not_exists_lt Hgens π v).mp hv) ⟨w, hcwv, hlt⟩

/-- The integer embedding `φ_π(V_H^π)` of minimal `H`-coset representatives is polyhedral. -/
theorem isPolyhedral_minCosetSet {d : ℕ} (Hgens : Fin d → Fin P.rank → ℤ)
    (π : List (Fin P.yGenList.length)) :
    PolyhedralSet.IsPolyhedral
      ((fun v : Fin (P.patternDim π) → ℕ ↦ fun i ↦ (v i : ℤ)) '' P.minCosetSet Hgens π) := by
  rw [← P.toSet_minCosetDesc Hgens π]
  exact (P.minCosetDesc Hgens π).isPolyhedral_toSet

/-! ### Theorem 3.6: Unique Geodesic Coset Representatives `U_H^π` -/

/-- Linear part of the affine map `𝒜^π : ℤ^{m_π} → ℤ^{n+1}` combining coordinates and weight. -/
def wordWeightAffineMat (π : List (Fin P.yGenList.length)) :
    Matrix (Fin (P.rank + 1)) (Fin (P.patternDim π)) ℤ :=
  Matrix.of fun k j ↦
    if h : k.1 < P.rank then P.wordMatrixA0 π ⟨k.1, h⟩ j else (P.weightVecA π j : ℤ)

/-- Constant offset of the affine map `𝒜^π : ℤ^{m_π} → ℤ^{n+1}`. -/
def wordWeightAffineVec (π : List (Fin P.yGenList.length)) : Fin (P.rank + 1) → ℤ :=
  fun k ↦ if h : k.1 < P.rank then P.wordVecB0 π ⟨k.1, h⟩ else (P.weightConstB π : ℤ)

/-- First `n` coordinates of `𝒜^π(v)` equal `A^π v + B^π`. -/
theorem wordWeightAffine_castSucc (π : List (Fin P.yGenList.length))
    (v : Fin (P.patternDim π) → ℕ) (i : Fin P.rank) :
    ((P.wordWeightAffineMat π).mulVec (fun j ↦ (v j : ℤ)) + P.wordWeightAffineVec π) i.castSucc =
      (P.wordMatrixA0 π).mulVec (fun j ↦ (v j : ℤ)) i + P.wordVecB0 π i := by
  simp [wordWeightAffineMat, wordWeightAffineVec, Matrix.mulVec, dotProduct, i.2]

/-- Last coordinate of `𝒜^π(v)` equals `ω_S(w)`. -/
theorem wordWeightAffine_last (π : List (Fin P.yGenList.length))
    (v : Fin (P.patternDim π) → ℕ) :
    ((P.wordWeightAffineMat π).mulVec (fun j ↦ (v j : ℤ)) + P.wordWeightAffineVec π)
        (Fin.last P.rank) =
      (P.weightPatternedWord π v : ℤ) := by
  rw [P.weightPatternedWord_eq]
  simp only [Pi.add_apply, wordWeightAffineMat, wordWeightAffineVec, Matrix.mulVec, dotProduct,
    Matrix.of_apply, Fin.val_last, lt_self_iff_false, ↓reduceDIte, Nat.cast_add, Nat.cast_sum,
    Nat.cast_mul]
  rw [add_comm]; congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Computable polyhedral set `Θ_0 ⊆ ℤ^{(n+1)+(n+1)}` detecting same `H`-coset pairs. -/
def thetaZeroDesc {d : ℕ} (Hgens : Fin d → Fin P.rank → ℤ) :
    PolyhedralSet.Desc ((P.rank + 1) + (P.rank + 1)) :=
  let body : PolyhedralSet.Desc (((P.rank + 1) + (P.rank + 1)) + d) :=
    PolyhedralSet.Desc.listInter ((List.finRange P.rank).map fun i ↦
      PolyhedralSet.Desc.ofConstraint (PolyhedralSet.ElementaryConstraint.eq
        (Fin.append
          (Fin.append (Pi.single i.castSucc 1) (Pi.single i.castSucc (-1)))
          (fun j ↦ -Hgens j i)) 0))
  body.projectFirst ((P.rank + 1) + (P.rank + 1)) d

/-- Computable polyhedral set `Θ_= ⊆ ℤ^{(n+1)+(n+1)}` (same `H`-coset and equal weight). -/
def thetaEqDesc {d : ℕ} (Hgens : Fin d → Fin P.rank → ℤ) :
    PolyhedralSet.Desc ((P.rank + 1) + (P.rank + 1)) :=
  (P.thetaZeroDesc Hgens).inter
    (PolyhedralSet.Desc.ofConstraint (PolyhedralSet.ElementaryConstraint.eq
      (Fin.append (Pi.single (Fin.last P.rank) 1) (Pi.single (Fin.last P.rank) (-1))) 0))

/-- Computable polyhedral set `Θ_> ⊆ ℤ^{(n+1)+(n+1)}` (same `H`-coset and strictly larger first
weight). -/
def thetaGtDesc {d : ℕ} (Hgens : Fin d → Fin P.rank → ℤ) :
    PolyhedralSet.Desc ((P.rank + 1) + (P.rank + 1)) :=
  (P.thetaZeroDesc Hgens).inter
    (PolyhedralSet.Desc.ofConstraint (PolyhedralSet.ElementaryConstraint.gt
      (Fin.append (Pi.single (Fin.last P.rank) 1) (Pi.single (Fin.last P.rank) (-1))) 0))

private theorem mem_thetaZeroDesc_iff {d : ℕ} (Hgens : Fin d → Fin P.rank → ℤ)
    (θ₁ θ₂ : Fin (P.rank + 1) → ℤ) :
    Fin.append θ₁ θ₂ ∈ (P.thetaZeroDesc Hgens).toSet ↔
      ∃ lam : Fin d → ℤ, ∀ i : Fin P.rank,
        θ₁ i.castSucc - θ₂ i.castSucc = ∑ j : Fin d, lam j * Hgens j i := by
  simp only [thetaZeroDesc, PolyhedralSet.Desc.toSet_projectFirst,
    PolyhedralSet.Desc.toSet_listInter, Set.mem_ofPred_eq, Set.mem_iInter, List.mem_map,
    List.mem_finRange, true_and]
  constructor
  · rintro ⟨lam, h⟩
    refine ⟨lam, fun i ↦ ?_⟩
    have hi := h _ ⟨i, rfl⟩
    simp only [PolyhedralSet.Desc.toSet_ofConstraint, PolyhedralSet.ElementaryConstraint.toSet_eq,
      Set.mem_ofPred_eq] at hi
    rw [Fin.sum_univ_add, Fin.sum_univ_add] at hi
    simp only [Fin.append_left, Fin.append_right, Pi.single_apply, ite_mul, one_mul, zero_mul,
      neg_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_neg_distrib] at hi
    have hcomm : ∑ j : Fin d, Hgens j i * lam j = ∑ j : Fin d, lam j * Hgens j i :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    linarith
  · rintro ⟨lam, h⟩
    refine ⟨lam, ?_⟩
    rintro _ ⟨i, rfl⟩
    simp only [PolyhedralSet.Desc.toSet_ofConstraint, PolyhedralSet.ElementaryConstraint.toSet_eq,
      Set.mem_ofPred_eq]
    have hi := h i
    rw [Fin.sum_univ_add, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, Pi.single_apply, ite_mul, one_mul, zero_mul,
      neg_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_neg_distrib]
    have hcomm : ∑ j : Fin d, Hgens j i * lam j = ∑ j : Fin d, lam j * Hgens j i :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    linarith

private theorem mem_thetaEqDesc_iff {d : ℕ} (Hgens : Fin d → Fin P.rank → ℤ)
    (θ₁ θ₂ : Fin (P.rank + 1) → ℤ) :
    Fin.append θ₁ θ₂ ∈ (P.thetaEqDesc Hgens).toSet ↔
      (∃ lam : Fin d → ℤ, ∀ i : Fin P.rank,
        θ₁ i.castSucc - θ₂ i.castSucc = ∑ j : Fin d, lam j * Hgens j i) ∧
      θ₁ (Fin.last P.rank) = θ₂ (Fin.last P.rank) := by
  simp only [thetaEqDesc, PolyhedralSet.Desc.toSet_inter, PolyhedralSet.Desc.toSet_ofConstraint,
    PolyhedralSet.ElementaryConstraint.toSet_eq, Set.mem_inter_iff, Set.mem_ofPred_eq,
    P.mem_thetaZeroDesc_iff]
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, Pi.single_apply, ite_mul, one_mul, zero_mul,
    neg_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private theorem mem_thetaGtDesc_iff {d : ℕ} (Hgens : Fin d → Fin P.rank → ℤ)
    (θ₁ θ₂ : Fin (P.rank + 1) → ℤ) :
    Fin.append θ₁ θ₂ ∈ (P.thetaGtDesc Hgens).toSet ↔
      (∃ lam : Fin d → ℤ, ∀ i : Fin P.rank,
        θ₁ i.castSucc - θ₂ i.castSucc = ∑ j : Fin d, lam j * Hgens j i) ∧
      θ₂ (Fin.last P.rank) < θ₁ (Fin.last P.rank) := by
  simp only [thetaGtDesc, PolyhedralSet.Desc.toSet_inter, PolyhedralSet.Desc.toSet_ofConstraint,
    PolyhedralSet.ElementaryConstraint.toSet_gt, Set.mem_inter_iff, Set.mem_ofPred_eq,
    P.mem_thetaZeroDesc_iff]
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, Pi.single_apply, ite_mul, one_mul, zero_mul,
    neg_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Computable polyhedral set `φ_π(R_=^{π,μ})` of equal-weight redundant representatives. -/
def rEqDesc {d : ℕ} (Hgens : Fin d → Fin P.rank → ℤ)
    (π μ : List (Fin P.yGenList.length)) : PolyhedralSet.Desc (P.patternDim π) :=
  (P.minCosetDesc Hgens π).inter
    ((((((P.minCosetDesc Hgens π).image (P.wordWeightAffineMat π) (P.wordWeightAffineVec π)).prod
      ((P.minCosetDesc Hgens μ).image (P.wordWeightAffineMat μ) (P.wordWeightAffineVec μ))).inter
      (P.thetaEqDesc Hgens)).projectFirst (P.rank + 1) (P.rank + 1)).preimage
      (P.wordWeightAffineMat π) (P.wordWeightAffineVec π))

/-- Computable polyhedral set `φ_π(R_>^{π,μ})` of non-geodesic representatives. -/
def rGtDesc {d : ℕ} (Hgens : Fin d → Fin P.rank → ℤ)
    (π μ : List (Fin P.yGenList.length)) : PolyhedralSet.Desc (P.patternDim π) :=
  (P.minCosetDesc Hgens π).inter
    ((((((P.minCosetDesc Hgens π).image (P.wordWeightAffineMat π) (P.wordWeightAffineVec π)).prod
      ((P.minCosetDesc Hgens μ).image (P.wordWeightAffineMat μ) (P.wordWeightAffineVec μ))).inter
      (P.thetaGtDesc Hgens)).projectFirst (P.rank + 1) (P.rank + 1)).preimage
      (P.wordWeightAffineMat π) (P.wordWeightAffineVec π))

private theorem mem_rEqDesc_iff {d : ℕ} (Hgens : Fin d → Fin P.rank → ℤ)
    {π μ : List (Fin P.yGenList.length)} (ht : P.patternTrans π = P.patternTrans μ)
    (v : Fin (P.patternDim π) → ℕ) :
    (fun i ↦ (v i : ℤ)) ∈ (P.rEqDesc Hgens π μ).toSet ↔
      v ∈ P.minCosetSet Hgens π ∧
      ∃ w ∈ P.minCosetSet Hgens μ,
        P.sameCosetCoords Hgens π μ v w ∧
        P.weightPatternedWord π v = P.weightPatternedWord μ w := by
  simp only [rEqDesc, PolyhedralSet.Desc.toSet_inter, PolyhedralSet.Desc.toSet_preimage,
    PolyhedralSet.Desc.toSet_projectFirst, PolyhedralSet.Desc.toSet_prod,
    PolyhedralSet.Desc.toSet_image, P.toSet_minCosetDesc, Set.mem_inter_iff, Set.mem_preimage,
    Set.mem_ofPred_eq, Fin.append_left, Fin.append_right, Set.mem_image]
  constructor
  · rintro ⟨⟨v', hv', hv'eq⟩, ⟨θ₂, ⟨_, ⟨x₂, ⟨w, hw, rfl⟩, hθ₂⟩⟩, hθ⟩⟩
    have hv_eq : v' = v := natToIntVec_injective hv'eq
    subst hv_eq
    have hθ₂' : θ₂ = (P.wordWeightAffineMat μ).mulVec (fun j ↦ (w j : ℤ)) +
        P.wordWeightAffineVec μ := hθ₂.symm
    rw [hθ₂'] at hθ
    obtain ⟨hlam, hwt⟩ := (P.mem_thetaEqDesc_iff Hgens _ _).mp hθ
    refine ⟨hv', w, hw, ⟨ht, ?_⟩, ?_⟩
    · obtain ⟨lam, hlam⟩ := hlam
      refine ⟨lam, fun i ↦ ?_⟩
      have hi := hlam i
      rwa [P.wordWeightAffine_castSucc, P.wordWeightAffine_castSucc] at hi
    · rw [P.wordWeightAffine_last, P.wordWeightAffine_last] at hwt
      exact Int.ofNat.inj hwt
  · rintro ⟨hv, w, hw, ⟨_, lam, hlam⟩, hwt⟩
    refine ⟨⟨v, hv, rfl⟩,
      (P.wordWeightAffineMat μ).mulVec (fun j ↦ (w j : ℤ)) + P.wordWeightAffineVec μ,
      ⟨⟨_, ⟨v, hv, rfl⟩, rfl⟩, ⟨_, ⟨w, hw, rfl⟩, rfl⟩⟩, ?_⟩
    rw [P.mem_thetaEqDesc_iff]
    refine ⟨⟨lam, fun i ↦ ?_⟩, ?_⟩
    · rw [P.wordWeightAffine_castSucc, P.wordWeightAffine_castSucc]; exact hlam i
    · rw [P.wordWeightAffine_last, P.wordWeightAffine_last, hwt]

private theorem mem_rGtDesc_iff {d : ℕ} (Hgens : Fin d → Fin P.rank → ℤ)
    {π μ : List (Fin P.yGenList.length)} (ht : P.patternTrans π = P.patternTrans μ)
    (v : Fin (P.patternDim π) → ℕ) :
    (fun i ↦ (v i : ℤ)) ∈ (P.rGtDesc Hgens π μ).toSet ↔
      v ∈ P.minCosetSet Hgens π ∧
      ∃ w ∈ P.minCosetSet Hgens μ,
        P.sameCosetCoords Hgens π μ v w ∧
        P.weightPatternedWord μ w < P.weightPatternedWord π v := by
  simp only [rGtDesc, PolyhedralSet.Desc.toSet_inter, PolyhedralSet.Desc.toSet_preimage,
    PolyhedralSet.Desc.toSet_projectFirst, PolyhedralSet.Desc.toSet_prod,
    PolyhedralSet.Desc.toSet_image, P.toSet_minCosetDesc, Set.mem_inter_iff, Set.mem_preimage,
    Set.mem_ofPred_eq, Fin.append_left, Fin.append_right, Set.mem_image]
  constructor
  · rintro ⟨⟨v', hv', hv'eq⟩, ⟨θ₂, ⟨_, ⟨x₂, ⟨w, hw, rfl⟩, hθ₂⟩⟩, hθ⟩⟩
    have hv_eq : v' = v := natToIntVec_injective hv'eq
    subst hv_eq
    have hθ₂' : θ₂ = (P.wordWeightAffineMat μ).mulVec (fun j ↦ (w j : ℤ)) +
        P.wordWeightAffineVec μ := hθ₂.symm
    rw [hθ₂'] at hθ
    obtain ⟨hlam, hwt⟩ := (P.mem_thetaGtDesc_iff Hgens _ _).mp hθ
    refine ⟨hv', w, hw, ⟨ht, ?_⟩, ?_⟩
    · obtain ⟨lam, hlam⟩ := hlam
      refine ⟨lam, fun i ↦ ?_⟩
      have hi := hlam i
      rwa [P.wordWeightAffine_castSucc, P.wordWeightAffine_castSucc] at hi
    · rw [P.wordWeightAffine_last, P.wordWeightAffine_last] at hwt
      exact Int.ofNat_lt.mp hwt
  · rintro ⟨hv, w, hw, ⟨_, lam, hlam⟩, hwt⟩
    refine ⟨⟨v, hv, rfl⟩,
      (P.wordWeightAffineMat μ).mulVec (fun j ↦ (w j : ℤ)) + P.wordWeightAffineVec μ,
      ⟨⟨_, ⟨v, hv, rfl⟩, rfl⟩, ⟨_, ⟨w, hw, rfl⟩, rfl⟩⟩, ?_⟩
    rw [P.mem_thetaGtDesc_iff]
    refine ⟨⟨lam, fun i ↦ ?_⟩, ?_⟩
    · rw [P.wordWeightAffine_castSucc, P.wordWeightAffine_castSucc]; exact hlam i
    · rw [P.wordWeightAffine_last, P.wordWeightAffine_last]; exact Int.ofNat_lt.mpr hwt

/-- Computable polyhedral description of `φ_π(U_H^π)`. -/
def uniqueCosetDesc {d : ℕ} (Hgens : Fin d → Fin P.rank → ℤ)
    (π : List (Fin P.yGenList.length)) : PolyhedralSet.Desc (P.patternDim π) :=
  let gtList := (P.allPatterns.filter fun μ ↦
    μ != π && P.patternTrans π == P.patternTrans μ).map fun μ ↦ P.rGtDesc Hgens π μ
  let eqList := (P.allPatterns.filter fun μ ↦
    decide (P.patternLt μ π) && P.patternTrans π == P.patternTrans μ).map
      fun μ ↦ P.rEqDesc Hgens π μ
  (P.minCosetDesc Hgens π).sdiff
    ((PolyhedralSet.Desc.listUnion gtList).union (PolyhedralSet.Desc.listUnion eqList))

/-- Set `U_H^π ⊆ ℕ^{m_π}` of unique geodesic `H`-coset representatives with pattern `π`. -/
def uniqueCosetSet {d : ℕ} (Hgens : Fin d → Fin P.rank → ℤ)
    (π : List (Fin P.yGenList.length)) : Set (Fin (P.patternDim π) → ℕ) :=
  {v | v ∈ P.minCosetSet Hgens π ∧
    (∀ μ ∈ P.allPatterns, μ ≠ π → ∀ w ∈ P.minCosetSet Hgens μ,
      P.sameCosetCoords Hgens π μ v w → P.weightPatternedWord π v ≤ P.weightPatternedWord μ w) ∧
    (∀ μ ∈ P.allPatterns, P.patternLt μ π → ∀ w ∈ P.minCosetSet Hgens μ,
      P.sameCosetCoords Hgens π μ v w → P.weightPatternedWord π v ≠ P.weightPatternedWord μ w)}

/-- Unfolding characterization of `uniqueCosetSet`. -/
theorem mem_uniqueCosetSet_iff {d : ℕ} (Hgens : Fin d → Fin P.rank → ℤ)
    (π : List (Fin P.yGenList.length)) (v : Fin (P.patternDim π) → ℕ) :
    v ∈ P.uniqueCosetSet Hgens π ↔
      v ∈ P.minCosetSet Hgens π ∧
      (∀ μ ∈ P.allPatterns, μ ≠ π → ∀ w ∈ P.minCosetSet Hgens μ,
        P.sameCosetCoords Hgens π μ v w → P.weightPatternedWord π v ≤ P.weightPatternedWord μ w) ∧
      (∀ μ ∈ P.allPatterns, P.patternLt μ π → ∀ w ∈ P.minCosetSet Hgens μ,
        P.sameCosetCoords Hgens π μ v w →
        P.weightPatternedWord π v ≠ P.weightPatternedWord μ w) := Iff.rfl

/-- `(P.uniqueCosetDesc Hgens π).toSet` equals the integer embedding of
`P.uniqueCosetSet Hgens π`. -/
theorem toSet_uniqueCosetDesc {d : ℕ} (Hgens : Fin d → Fin P.rank → ℤ)
    (π : List (Fin P.yGenList.length)) :
    (P.uniqueCosetDesc Hgens π).toSet =
      (fun v : Fin (P.patternDim π) → ℕ ↦ fun i ↦ (v i : ℤ)) '' P.uniqueCosetSet Hgens π := by
  ext x
  simp only [uniqueCosetDesc, PolyhedralSet.Desc.toSet_sdiff, PolyhedralSet.Desc.toSet_union,
    PolyhedralSet.Desc.toSet_listUnion, P.toSet_minCosetDesc, Set.mem_sdiff, Set.mem_image,
    Set.mem_union, Set.mem_iUnion, List.mem_map, List.mem_filter, Bool.and_eq_true, bne_iff_ne,
    beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨v, hv, rfl⟩, hnot⟩
    refine ⟨v, ⟨hv, ?_, ?_⟩, rfl⟩
    · intro μ hμ hne w hw hc
      by_contra hlt
      push Not at hlt
      apply hnot; left
      refine ⟨P.rGtDesc Hgens π μ, ⟨μ, ⟨hμ, hne, hc.1⟩, rfl⟩, ?_⟩
      exact (P.mem_rGtDesc_iff Hgens hc.1 v).mpr ⟨hv, w, hw, hc, hlt⟩
    · intro μ hμ hlt w hw hc heq
      apply hnot; right
      refine ⟨P.rEqDesc Hgens π μ, ⟨μ, ⟨hμ, hlt, hc.1⟩, rfl⟩, ?_⟩
      exact (P.mem_rEqDesc_iff Hgens hc.1 v).mpr ⟨hv, w, hw, hc, heq⟩
  · rintro ⟨v, ⟨hv, hgt, heq⟩, rfl⟩
    refine ⟨⟨v, hv, rfl⟩, ?_⟩
    rintro (⟨_, ⟨μ, ⟨hμ, hne, ht⟩, rfl⟩, hmem⟩ | ⟨_, ⟨μ, ⟨hμ, hlt, ht⟩, rfl⟩, hmem⟩)
    · obtain ⟨_, w, hw, hc, hwlt⟩ := (P.mem_rGtDesc_iff Hgens ht v).mp hmem
      exact not_le_of_gt hwlt (hgt μ hμ hne w hw hc)
    · obtain ⟨_, w, hw, hc, hweq⟩ := (P.mem_rEqDesc_iff Hgens ht v).mp hmem
      exact heq μ hμ hlt w hw hc hweq

/-- The integer embedding `φ_π(U_H^π)` of unique geodesic `H`-coset representatives is
polyhedral. -/
theorem isPolyhedral_uniqueCosetSet {d : ℕ} (Hgens : Fin d → Fin P.rank → ℤ)
    (π : List (Fin P.yGenList.length)) :
    PolyhedralSet.IsPolyhedral
      ((fun v : Fin (P.patternDim π) → ℕ ↦ fun i ↦ (v i : ℤ)) '' P.uniqueCosetSet Hgens π) := by
  rw [← P.toSet_uniqueCosetDesc Hgens π]
  exact (P.uniqueCosetDesc Hgens π).isPolyhedral_toSet

end VirtuallyAbelianPresentation

namespace Realizes

variable {P : VirtuallyAbelianPresentation} {G : Type*} [Group G]
  {φ : G →* G} {S : Finset G} {ω : S → ℕ+}

/-- Every `(π, v)` with `π ∈ P.allPatterns` and `v ∈ P.uniqueCosetSet Hgens π` is a geodesic
representative of its right `H`-coset `H · g`. -/
theorem weightPatternedWord_eq_subsetWeight_of_mem_uniqueCosetSet (R : Realizes P G φ S ω)
    (hgen : Submonoid.closure (S : Set G) = ⊤) {d : ℕ} (Hgens : Fin d → Fin P.rank → ℤ)
    {π : List (Fin P.yGenList.length)} (hπ : π ∈ P.allPatterns)
    {v : Fin (P.patternDim π) → ℕ} (hv : v ∈ P.uniqueCosetSet Hgens π) :
    P.weightPatternedWord π v =
      subsetWeight S ω
        {x : G | ∃ h ∈ R.subgroupOfGens Hgens,
          x = h * R.decomp.evalNF (P.evalPatternedWord π v)} := by
  set g := R.decomp.evalNF (P.evalPatternedWord π v)
  set C : Set G := {x : G | ∃ h ∈ R.subgroupOfGens Hgens, x = h * g}
  have hgC : g ∈ C := ⟨1, (R.subgroupOfGens Hgens).one_mem, (one_mul g).symm⟩
  apply le_antisymm
  · obtain ⟨x, ⟨h, hh, rfl⟩, hxwt⟩ := exists_mem_eq_subsetWeight S ω ⟨g, hgC⟩
    obtain ⟨μ, w₀, hμ, hweval, hwwt⟩ := exists_geodesic_patternedWord R hgen (h * g)
    obtain ⟨w, ⟨hw_min, hcw⟩, _⟩ := P.existsUnique_minCosetSet_of_sameCoset Hgens μ w₀
    have hw_le : P.weightPatternedWord μ w ≤ P.weightPatternedWord μ w₀ :=
      P.weight_le_of_cosetWordLe (hw_min w₀ hcw)
    have hsame_g : R.decomp.evalNF (P.evalPatternedWord μ w) * g⁻¹ ∈ R.subgroupOfGens Hgens := by
      have h1 : R.decomp.evalNF (P.evalPatternedWord μ w) * (h * g)⁻¹ ∈ R.subgroupOfGens Hgens := by
        rw [← hweval]; exact (R.sameCoset_iff Hgens μ μ w w₀).mpr hcw
      have h2 := (R.subgroupOfGens Hgens).mul_mem h1 hh
      have hcalc : R.decomp.evalNF (P.evalPatternedWord μ w) * (h * g)⁻¹ * h =
          R.decomp.evalNF (P.evalPatternedWord μ w) * g⁻¹ := by
        have h4 : R.decomp.evalNF (P.evalPatternedWord μ w) * (h * g)⁻¹ =
            R.decomp.evalNF (P.evalPatternedWord μ w) * g⁻¹ * h⁻¹ := by group
        rw [h4, mul_assoc, inv_mul_cancel, mul_one]
      rwa [hcalc] at h2
    have hsame : P.sameCosetCoords Hgens π μ v w := by
      rw [← R.sameCoset_iff Hgens π μ v w]
      have := (R.subgroupOfGens Hgens).inv_mem hsame_g
      simpa [mul_inv_rev, inv_inv] using this
    have hv_le_w : P.weightPatternedWord π v ≤ P.weightPatternedWord μ w := by
      by_cases hμπ : μ = π
      · subst hμπ
        exact P.weight_le_of_cosetWordLe (hv.1 w hsame)
      · exact hv.2.1 μ hμ hμπ w hw_min hsame
    rw [← hxwt, ← hwwt]
    exact hv_le_w.trans hw_le
  · refine (subsetWeight_le_elemWeight ω hgC).trans ?_
    change elemWeight S ω (R.decomp.evalNF (P.evalPatternedWord π v)) ≤ P.weightPatternedWord π v
    rw [P.evalPatternedWord_apply, P.weightPatternedWord_apply]
    exact R.elemWeight_le_weightNFList hgen (P.patternedWordList π v)
      (fun u hu ↦ P.mem_patternedWordList_mem_extGenList π v hu)

/-- For every `g : G`, there exists a unique pair `(π, v)` with `π ∈ P.allPatterns` and
`v ∈ P.uniqueCosetSet Hgens π` representing the right `H`-coset `H · g`. -/
theorem existsUnique_uniqueCosetSet (R : Realizes P G φ S ω)
    (hgen : Submonoid.closure (S : Set G) = ⊤) {d : ℕ} (Hgens : Fin d → Fin P.rank → ℤ) (g : G) :
    ∃! p : Σ π : List (Fin P.yGenList.length), Fin (P.patternDim π) → ℕ,
      p.1 ∈ P.allPatterns ∧ p.2 ∈ P.uniqueCosetSet Hgens p.1 ∧
      R.decomp.evalNF (P.evalPatternedWord p.1 p.2) * g⁻¹ ∈ R.subgroupOfGens Hgens := by
  classical
  set H := R.subgroupOfGens Hgens
  set C : Set G := {x : G | ∃ h ∈ H, x = h * g}
  have hgC : g ∈ C := ⟨1, H.one_mem, (one_mul g).symm⟩
  set wMin := subsetWeight S ω C
  have hmem_coset_wt : ∀ (π : List (Fin P.yGenList.length)) (v : Fin (P.patternDim π) → ℕ),
      R.decomp.evalNF (P.evalPatternedWord π v) * g⁻¹ ∈ H → wMin ≤ P.weightPatternedWord π v :=
    fun π v hvH ↦ by
      have hmemC : R.decomp.evalNF (P.evalPatternedWord π v) ∈ C :=
        ⟨R.decomp.evalNF (P.evalPatternedWord π v) * g⁻¹, hvH, by group⟩
      refine (subsetWeight_le_elemWeight ω hmemC).trans ?_
      rw [P.evalPatternedWord_apply, P.weightPatternedWord_apply]
      exact R.elemWeight_le_weightNFList hgen (P.patternedWordList π v)
        (fun u hu ↦ P.mem_patternedWordList_mem_extGenList π v hu)
  let goodPats : Finset (List (Fin P.yGenList.length)) :=
    P.allPatterns.toFinset.filter fun π ↦
      ∃ v : Fin (P.patternDim π) → ℕ,
        R.decomp.evalNF (P.evalPatternedWord π v) * g⁻¹ ∈ H ∧ P.weightPatternedWord π v = wMin
  have hgood_ne : goodPats.Nonempty := by
    obtain ⟨x, ⟨h, hh, rfl⟩, hxwt⟩ := exists_mem_eq_subsetWeight S ω ⟨g, hgC⟩
    obtain ⟨π₀, v₀, hπ₀, hveval, hvwt⟩ := exists_geodesic_patternedWord R hgen (h * g)
    refine ⟨π₀, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hπ₀, v₀, ?_, hvwt.trans hxwt⟩⟩
    rw [hveval, mul_inv_cancel_right]; exact hh
  obtain ⟨π, hπ_good, hπ_min⟩ :=
    Finset.exists_min_image goodPats (fun μ ↦ P.allPatterns.idxOf μ) hgood_ne
  obtain ⟨hπ_mem, v₀, hv₀H, hv₀wt⟩ := Finset.mem_filter.mp hπ_good
  have hπ : π ∈ P.allPatterns := List.mem_toFinset.mp hπ_mem
  obtain ⟨v, ⟨hv_min, hcv⟩, _⟩ := P.existsUnique_minCosetSet_of_sameCoset Hgens π v₀
  have hvH : R.decomp.evalNF (P.evalPatternedWord π v) * g⁻¹ ∈ H := by
    have hvv₀ : R.decomp.evalNF (P.evalPatternedWord π v) *
        (R.decomp.evalNF (P.evalPatternedWord π v₀))⁻¹ ∈ H :=
      (R.sameCoset_iff Hgens π π v v₀).mpr hcv
    simpa [mul_assoc] using H.mul_mem hvv₀ hv₀H
  have hvwt : P.weightPatternedWord π v = wMin :=
    le_antisymm ((P.weight_le_of_cosetWordLe (hv_min v₀ hcv)).trans hv₀wt.le)
      (hmem_coset_wt π v hvH)
  have hvU : v ∈ P.uniqueCosetSet Hgens π := by
    refine ⟨hv_min, ?_, ?_⟩
    · intro μ hμ _ w _ hc
      have hwH : R.decomp.evalNF (P.evalPatternedWord μ w) * g⁻¹ ∈ H := by
        have hvw := (R.sameCoset_iff Hgens π μ v w).mpr hc
        have hwv := H.inv_mem hvw
        have : R.decomp.evalNF (P.evalPatternedWord μ w) *
            (R.decomp.evalNF (P.evalPatternedWord π v))⁻¹ ∈ H := by
          simpa [mul_inv_rev, inv_inv] using hwv
        simpa [mul_assoc] using H.mul_mem this hvH
      rw [hvwt]; exact hmem_coset_wt μ w hwH
    · intro μ hμ hlt w _ hc heq
      have hwH : R.decomp.evalNF (P.evalPatternedWord μ w) * g⁻¹ ∈ H := by
        have hvw := (R.sameCoset_iff Hgens π μ v w).mpr hc
        have hwv := H.inv_mem hvw
        have : R.decomp.evalNF (P.evalPatternedWord μ w) *
            (R.decomp.evalNF (P.evalPatternedWord π v))⁻¹ ∈ H := by
          simpa [mul_inv_rev, inv_inv] using hwv
        simpa [mul_assoc] using H.mul_mem this hvH
      have hμ_good : μ ∈ goodPats :=
        Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hμ, w, hwH, heq.symm.trans hvwt⟩
      exact not_le_of_gt ((P.patternLt_iff μ π).mp hlt) (hπ_min μ hμ_good)
  refine ⟨⟨π, v⟩, ⟨hπ, hvU, hvH⟩, ?_⟩
  rintro ⟨π', v'⟩ ⟨hπ', hv'U, hv'H⟩
  have hcosetEq : ∀ x : G, (∃ h ∈ H, x = h * R.decomp.evalNF (P.evalPatternedWord π' v')) ↔
      x ∈ C := fun x ↦ by
    constructor
    · rintro ⟨h, hh, rfl⟩
      exact ⟨h * (R.decomp.evalNF (P.evalPatternedWord π' v') * g⁻¹), H.mul_mem hh hv'H, by group⟩
    · rintro ⟨h, hh, rfl⟩
      exact ⟨h * (R.decomp.evalNF (P.evalPatternedWord π' v') * g⁻¹)⁻¹,
        H.mul_mem hh (H.inv_mem hv'H), by group⟩
  have hsetEq : {x : G | ∃ h ∈ H, x = h * R.decomp.evalNF (P.evalPatternedWord π' v')} = C :=
    Set.ext hcosetEq
  have hv'wt : P.weightPatternedWord π' v' = wMin := by
    rw [R.weightPatternedWord_eq_subsetWeight_of_mem_uniqueCosetSet hgen Hgens hπ' hv'U, hsetEq]
  have hsame : P.sameCosetCoords Hgens π' π v' v := by
    rw [← R.sameCoset_iff Hgens π' π v' v]
    have := H.mul_mem hv'H (H.inv_mem hvH)
    simpa [mul_inv_rev, mul_assoc] using this
  have hπ_eq : π' = π := by
    rcases P.patternLt_trichotomy hπ' (π := π) with hlt | heq | hgt
    · exact absurd (hvwt.trans hv'wt.symm)
        (hvU.2.2 π' hπ' hlt v' hv'U.1 (P.sameCosetCoords_symm hsame))
    · exact heq
    · exact absurd (hv'wt.trans hvwt.symm) (hv'U.2.2 π hπ hgt v hvU.1 hsame)
  subst hπ_eq
  have hv_eq : v' = v := P.cosetWordLe_antisymm
    (hv'U.1 v hsame) (hvU.1 v' (P.sameCosetCoords_symm hsame))
  subst hv_eq; rfl

end Realizes

/-! ### Product Map `φ_{\bm{π}}` on Pattern Tuples -/

namespace VirtuallyAbelianPresentation

variable (P : VirtuallyAbelianPresentation)

/-- Total dimension `m_{\bm{π}} = ∑ i, m_{π_i}` of a `d`-tuple of patterns. -/
abbrev productPatternDim {d : ℕ} (πs : Fin d → List (Fin P.yGenList.length)) : ℕ :=
  ∑ i : Fin d, P.patternDim (πs i)

/-- Computable natural product bijection
`((i : Fin d) → Fin (m_{π_i}) → α) ≃ (Fin m_{\bm{π}} → α)`. -/
def productPhiEquiv (α : Type*) {d : ℕ} (πs : Fin d → List (Fin P.yGenList.length)) :
    ((i : Fin d) → Fin (P.patternDim (πs i)) → α) ≃ (Fin (P.productPatternDim πs) → α) where
  toFun vs m :=
    let p := (finSigmaFinEquiv (n := fun i ↦ P.patternDim (πs i))).symm m
    vs p.1 p.2
  invFun v i j := v (finSigmaFinEquiv (n := fun i ↦ P.patternDim (πs i)) ⟨i, j⟩)
  left_inv vs := by
    funext i j
    dsimp only
    rw [(finSigmaFinEquiv (n := fun i ↦ P.patternDim (πs i))).symm_apply_apply ⟨i, j⟩]
  right_inv v := by
    funext m
    dsimp only
    rw [Sigma.eta, (finSigmaFinEquiv (n := fun i ↦ P.patternDim (πs i))).apply_symm_apply m]

/-- Evaluation of `productPhiEquiv` at a block index `⟨i, j⟩`. -/
@[simp, grind =]
theorem productPhiEquiv_apply_finSigmaFinEquiv (α : Type*) {d : ℕ}
    (πs : Fin d → List (Fin P.yGenList.length))
    (vs : (i : Fin d) → Fin (P.patternDim (πs i)) → α)
    (i : Fin d) (j : Fin (P.patternDim (πs i))) :
    P.productPhiEquiv α πs vs (finSigmaFinEquiv (n := fun i ↦ P.patternDim (πs i)) ⟨i, j⟩) =
      vs i j := by
  simp only [productPhiEquiv, Equiv.coe_fn_mk]
  rw [(finSigmaFinEquiv (n := fun i ↦ P.patternDim (πs i))).symm_apply_apply ⟨i, j⟩]

/-- Natural product map `φ_{\bm{π}} : ∏_i ℕ^{m_{π_i}} ≃ ℕ^{m_{\bm{π}}}`. -/
def productPhi {d : ℕ} (πs : Fin d → List (Fin P.yGenList.length)) :
    ((i : Fin d) → Fin (P.patternDim (πs i)) → ℕ) ≃ (Fin (P.productPatternDim πs) → ℕ) :=
  P.productPhiEquiv ℕ πs

/-- Evaluation of `productPhi` at a block index `⟨i, j⟩`. -/
@[simp, grind =]
theorem productPhi_apply_finSigmaFinEquiv {d : ℕ} (πs : Fin d → List (Fin P.yGenList.length))
    (vs : (i : Fin d) → Fin (P.patternDim (πs i)) → ℕ)
    (i : Fin d) (j : Fin (P.patternDim (πs i))) :
    P.productPhi πs vs (finSigmaFinEquiv (n := fun i ↦ P.patternDim (πs i)) ⟨i, j⟩) =
      vs i j :=
  P.productPhiEquiv_apply_finSigmaFinEquiv ℕ πs vs i j

end VirtuallyAbelianPresentation

end Papers.arxiv_2410_18753
