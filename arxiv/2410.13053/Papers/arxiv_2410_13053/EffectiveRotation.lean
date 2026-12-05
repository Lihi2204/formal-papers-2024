module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toghrul Karimov, "Verification of Linear
   Dynamical Systems via O-Minimality of the Real Numbers", arXiv:2410.13053,
   https://arxiv.org/abs/2410.13053. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_13053.EffectiveDecomposition
public import Papers.arxiv_2410_13053.MasserBound
public import Papers.arxiv_2410_13053.RotationDynamics

/-!
# Effective Representation of Rotation Orbit Closures (Lemma 5(a))

This module constructs the computable `langOR` representation `computeRotationClosure φD` of the
rotation orbit closure `rotClosure D = Cl({D^n | n ∈ ℕ})` (Lemma 5(a),
`thm:rotation-matrix-closure`) for any real algebraic rotation matrix `D` represented by `φD`.

The construction avoids computing an explicit conjugating matrix `P`: it locates the unique sorted
real-Jordan shape `(r, l)` via `decideThR0`, extracts `langOR`-representations `φβ` of the unique
sorted eigenvalue tuple `β`, computes `ψX := computeKroneckerSet φβ` (Lemma 3), and quantifies
existentially over invertible `P` conjugating `D` to `rotBlockDiag r l h β` and `A` to
`rotBlockDiag r l h z` (`z ∈ X(β)`). Commutation invariance in `GL_d(ℝ)` ensures exact
`P`-independence.

## Main definitions

* `Papers.arxiv_2410_13053.orRotBlockDiag`: `langOR` term matrix for `rotBlockDiag`.
* `Papers.arxiv_2410_13053.isSortedRotTupleFormula`: `langOR` encoding of `IsSortedRotTuple`.
* `Papers.arxiv_2410_13053.computeRotationClosure`: computable `langOR` representation of
  `rotClosure D`.

## Main results

* `Papers.arxiv_2410_13053.computeRotationClosure_spec`: `RepresentsMatrixSet
  (computeRotationClosure φD) (rotClosure D)` (Lemma 5(a)).
* `Papers.arxiv_2410_13053.rotClosure_isSemialgebraic`: `IsSemialgebraicMatrixSet
  (rotClosure D)` (Lemma 5(a)).
-/

namespace Papers.arxiv_2410_13053

open FirstOrder FirstOrder.Language
open scoped Matrix

public section

/-- Computable `langOR` term matrix for `rotBlockDiag r l h zs`. -/
def orRotBlockDiag {d n : ℕ} (r l : ℕ) (h : r + 2 * l = d)
    (zs : Fin (r + l) → ORComplex (Fin n ⊕ Fin 0)) :
    Matrix (Fin d) (Fin d) (langOR.Term (Fin n ⊕ Fin 0)) :=
  fun p q ↦
    match (Matrix.realJordanIndexEquiv r l).symm ((finCongr h).symm p),
          (Matrix.realJordanIndexEquiv r l).symm ((finCongr h).symm q) with
    | Sum.inl i₁, Sum.inl i₂ => if i₁ = i₂ then (zs (Fin.castAdd l i₁)).1 else orZero
    | Sum.inr (j₁, k₁), Sum.inr (j₂, k₂) =>
      if j₁ = j₂ then
        if k₁ = 0 then
          if k₂ = 0 then (zs (Fin.natAdd r j₁)).1 else orNeg (zs (Fin.natAdd r j₁)).2
        else
          if k₂ = 0 then (zs (Fin.natAdd r j₁)).2 else (zs (Fin.natAdd r j₁)).1
      else orZero
    | _, _ => orZero

private theorem realizeMatTerm_orRotBlockDiag {d n : ℕ} (r l : ℕ) (h : r + 2 * l = d)
    (zs : Fin (r + l) → ORComplex (Fin n ⊕ Fin 0)) (v : Fin n → ℝ) :
    realizeMatTerm (orRotBlockDiag r l h zs) v =
      rotBlockDiag r l h (fun i ↦ realizeORComplex (zs i) v) := by
  ext p q
  rw [realizeMatTerm_apply, rotBlockDiag_apply]
  unfold orRotBlockDiag
  simp only [Matrix.realJordanFin_def, Matrix.reindex_apply, Matrix.submatrix_apply]
  set p' := (Matrix.realJordanIndexEquiv r l).symm ((finCongr h).symm p)
  set q' := (Matrix.realJordanIndexEquiv r l).symm ((finCongr h).symm q)
  cases p' with
  | inl i₁ =>
    cases q' with
    | inl i₂ =>
      simp only [Matrix.realJordanSum_inl_inl, Matrix.diagonal_apply]
      split_ifs
      · exact (realizeORComplex_re _ v).symm
      · simp
    | inr jk₂ => simp
  | inr jk₁ =>
    cases q' with
    | inl i₂ => simp
    | inr jk₂ =>
      rcases jk₁ with ⟨j₁, k₁⟩
      rcases jk₂ with ⟨j₂, k₂⟩
      by_cases hj : j₁ = j₂
      · subst hj
        simp only [↓reduceIte, Matrix.realJordanSum_inr_inr_same]
        fin_cases k₁ <;> fin_cases k₂
        · exact (realizeORComplex_re _ v).symm
        · simp only [Fin.isValue, ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceEq,
            realizeTermOR_orNeg, Matrix.realJordanTwoBlock_zero_one]
          exact congrArg Neg.neg (realizeORComplex_im _ v).symm
        · simp only [Fin.isValue, Fin.mk_one, Fin.zero_eta, Fin.reduceEq, ↓reduceIte,
            Matrix.realJordanTwoBlock_one_zero]
          exact (realizeORComplex_im _ v).symm
        · simp only [Fin.isValue, Fin.mk_one, Fin.reduceEq, ↓reduceIte,
            Matrix.realJordanTwoBlock_one_one]
          exact (realizeORComplex_re _ v).symm
      · simp [hj]

/-- Computable `langOR` formula encoding `IsSortedRotTuple zs`. -/
def isSortedRotTupleFormula {n : ℕ} (r l : ℕ)
    (zs : Fin (r + l) → ORComplex (Fin n ⊕ Fin 0)) : langOR.Formula (Fin n) :=
  let hpm1 := orAndList ((List.finRange r).map fun i ↦
    orAnd (orOr (orEq (zs (Fin.castAdd l i)).1 orOne)
                (orEq (zs (Fin.castAdd l i)).1 (orNeg orOne)))
          (orEq (zs (Fin.castAdd l i)).2 orZero))
  let hsort_r := orAndList ((List.finRange r).map fun i ↦
    orAndList ((List.finRange r).map fun j ↦
      if i ≤ j then orLe (zs (Fin.castAdd l i)).1 (zs (Fin.castAdd l j)).1 else orTop))
  let hunit := orAndList ((List.finRange l).map fun k ↦
    orAnd (orComplexUnit (zs (Fin.natAdd r k))) (orLt orZero (zs (Fin.natAdd r k)).2))
  let hsort_l := orAndList ((List.finRange l).map fun j ↦
    orAndList ((List.finRange l).map fun k ↦
      if j ≤ k then orLe (zs (Fin.natAdd r j)).1 (zs (Fin.natAdd r k)).1 else orTop))
  orAnd (orAnd hpm1 hsort_r) (orAnd hunit hsort_l)

private theorem realizeOR_isSortedRotTupleFormula {n : ℕ} (r l : ℕ)
    (zs : Fin (r + l) → ORComplex (Fin n ⊕ Fin 0)) (v : Fin n → ℝ) :
    RealizeOR (isSortedRotTupleFormula r l zs) v ↔
      IsSortedRotTuple (fun i ↦ realizeORComplex (zs i) v) := by
  simp only [isSortedRotTupleFormula, realizeOR_orAnd, realizeOR_orAndList, List.mem_map,
    List.mem_finRange, true_and, forall_exists_index, forall_apply_eq_imp_iff, realizeOR_orOr,
    realizeOR_orEq, realizeOR_orLt, realizeOR_orComplexUnit,
    realizeTermOR_orOne, realizeTermOR_orNeg, realizeTermOR_orZero]
  have h1 : (∀ i : Fin r,
      (RealizeTermOR (zs (Fin.castAdd l i)).1 (Sum.elim v default) = 1 ∨
        RealizeTermOR (zs (Fin.castAdd l i)).1 (Sum.elim v default) = -1) ∧
      RealizeTermOR (zs (Fin.castAdd l i)).2 (Sum.elim v default) = 0) ↔
      ∀ i : Fin r, realizeORComplex (zs (Fin.castAdd l i)) v = 1 ∨
        realizeORComplex (zs (Fin.castAdd l i)) v = -1 := by
    refine forall_congr' fun i ↦ ?_
    rw [← realizeORComplex_re _ v, ← realizeORComplex_im _ v]
    constructor
    · rintro ⟨hre | hre, him⟩
      · left; apply Complex.ext <;> simp [hre, him]
      · right; apply Complex.ext <;> simp [hre, him]
    · rintro (h | h)
      · exact ⟨Or.inl (by simp [h]), by simp [h]⟩
      · exact ⟨Or.inr (by simp [h]), by simp [h]⟩
  have h2 : (∀ i j : Fin r,
      RealizeOR (if i ≤ j then orLe (zs (Fin.castAdd l i)).1 (zs (Fin.castAdd l j)).1 else orTop)
        v) ↔
      ∀ i j : Fin r, i ≤ j → (realizeORComplex (zs (Fin.castAdd l i)) v).re ≤
        (realizeORComplex (zs (Fin.castAdd l j)) v).re := by
    refine forall_congr' fun i ↦ forall_congr' fun j ↦ ?_
    by_cases hij : i ≤ j
    · simp only [hij, ↓reduceIte, true_imp_iff, realizeOR_orLe, realizeORComplex_re]
    · simp [hij]
  have h3 : (∀ j k : Fin l,
      RealizeOR (if j ≤ k then orLe (zs (Fin.natAdd r j)).1 (zs (Fin.natAdd r k)).1 else orTop)
        v) ↔
      ∀ j k : Fin l, j ≤ k → (realizeORComplex (zs (Fin.natAdd r j)) v).re ≤
        (realizeORComplex (zs (Fin.natAdd r k)) v).re := by
    refine forall_congr' fun j ↦ forall_congr' fun k ↦ ?_
    by_cases hjk : j ≤ k
    · simp only [hjk, ↓reduceIte, true_imp_iff, realizeOR_orLe, realizeORComplex_re]
    · simp [hjk]
  have h4 : (∀ k : Fin l, realizeORComplex (zs (Fin.natAdd r k)) v ∈ unitCircle ∧
      0 < RealizeTermOR (zs (Fin.natAdd r k)).2 (Sum.elim v default)) ↔
      ∀ k : Fin l, realizeORComplex (zs (Fin.natAdd r k)) v ∈ unitCircle ∧
        0 < (realizeORComplex (zs (Fin.natAdd r k)) v).im := by
    refine forall_congr' fun k ↦ ?_
    rw [realizeORComplex_im]
  rw [h1, h2, h3, h4]
  exact ⟨fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ ↦ ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ ↦ ⟨⟨a, b⟩, ⟨c, d⟩⟩⟩

/-- Shared helper body on `Fin (d * d + ((r + l) + (r + l)) + d * d + extra)`:
variables `[0, d*d)` = `P`, `[d*d, d*d + 2*(r+l))` = `z`, `[d*d + 2*(r+l), ...)` = `D`,
asserting `D` satisfies `φD`, `det P ≠ 0`, `IsSortedRotTuple z`, and `P * D = rotBlockDiag z * P`.
-/
def rotConjugacyBody {d : ℕ} (φD : Fin d → Fin d → langOR.Formula (Fin 1))
    (r l : ℕ) (h : r + 2 * l = d) (extra : ℕ) :
    langOR.Formula (Fin ((d * d + ((r + l) + (r + l)) + d * d) + extra)) :=
  let N := (d * d + ((r + l) + (r + l)) + d * d) + extra
  let Pmat := orMatVar (n := N) d 0 (by omega)
  let zs := orComplexTupleVar (n := N) (r + l) (d * d) (by omega)
  let Dmat := orMatVar (n := N) d (d * d + ((r + l) + (r + l))) (by omega)
  let embD : Fin (d * d) → Fin N := fun k ↦ ⟨d * d + ((r + l) + (r + l)) + k.val, by omega⟩
  orAnd (orAnd (orRelabel embD (bundleMatrixFormula φD))
               (orNot (orEq (orMatDet Pmat) orZero)))
        (orAnd (isSortedRotTupleFormula r l zs)
               (orMatEq (orMatMul Pmat Dmat) (orMatMul (orRotBlockDiag r l h zs) Pmat)))

private theorem realizeOR_rotConjugacyBody {d : ℕ} {φD : Fin d → Fin d → langOR.Formula (Fin 1)}
    {D : Matrix (Fin d) (Fin d) ℝ} (hD : RepresentsMatrix φD D)
    (r l : ℕ) (h : r + 2 * l = d) (extra : ℕ)
    (v : Fin ((d * d + ((r + l) + (r + l)) + d * d) + extra) → ℝ) :
    RealizeOR (rotConjugacyBody φD r l h extra) v ↔
      let Pmat : Matrix (Fin d) (Fin d) ℝ :=
        fun i j ↦ v ⟨(finProdFinEquiv (i, j)).val, by
          have := (finProdFinEquiv (i, j)).isLt; omega⟩
      let z : Fin (r + l) → ℂ := fun i ↦
        ⟨v ⟨d * d + i.val, by omega⟩, v ⟨d * d + (r + l) + i.val, by omega⟩⟩
      let Dmat : Matrix (Fin d) (Fin d) ℝ :=
        fun i j ↦ v ⟨d * d + ((r + l) + (r + l)) + (finProdFinEquiv (i, j)).val, by
          have := (finProdFinEquiv (i, j)).isLt; omega⟩
      Dmat = D ∧ Pmat.det ≠ 0 ∧ IsSortedRotTuple z ∧
        Pmat * Dmat = rotBlockDiag r l h z * Pmat := by
  simp only [rotConjugacyBody, realizeOR_orAnd, realizeOR_orRelabel, realizeOR_orNot,
    realizeOR_orEq, realizeTermOR_orMatDet, realizeTermOR_orZero,
    realizeOR_isSortedRotTupleFormula, realizeOR_orMatEq, realizeMatTerm_orMatMul,
    realizeMatTerm_orRotBlockDiag, realizeOR_bundleMatrixFormula hD]
  have hP_eq : realizeMatTerm
      (orMatVar (n := (d * d + ((r + l) + (r + l)) + d * d) + extra) d 0 (by omega)) v =
      fun i j ↦ v ⟨(finProdFinEquiv (i, j)).val, by
        have := (finProdFinEquiv (i, j)).isLt; omega⟩ := by
    ext i j; rw [realizeMatTerm_orMatVar]; simp
  have hD_eq : realizeMatTerm
      (orMatVar (n := (d * d + ((r + l) + (r + l)) + d * d) + extra) d
        (d * d + ((r + l) + (r + l))) (by omega)) v =
      fun i j ↦ v ⟨d * d + ((r + l) + (r + l)) + (finProdFinEquiv (i, j)).val, by
        have := (finProdFinEquiv (i, j)).isLt; omega⟩ := by
    ext i j; rw [realizeMatTerm_orMatVar]
  have hz_eq : (fun i ↦ realizeORComplex
      (orComplexTupleVar (n := (d * d + ((r + l) + (r + l)) + d * d) + extra) (r + l) (d * d)
        (by omega) i) v) =
      fun i ↦ ⟨v ⟨d * d + i.val, by omega⟩, v ⟨d * d + (r + l) + i.val, by omega⟩⟩ := by
    funext i
    exact realizeORComplex_orComplexTupleVar (r + l) (d * d) (by omega) i v
  have hD_flat : (v ∘ fun k : Fin (d * d) ↦
      (⟨d * d + ((r + l) + (r + l)) + k.val, by omega⟩ :
        Fin ((d * d + ((r + l) + (r + l)) + d * d) + extra))) = flattenMatrix D ↔
      (fun i j ↦ v ⟨d * d + ((r + l) + (r + l)) + (finProdFinEquiv (i, j)).val, by
        have := (finProdFinEquiv (i, j)).isLt; omega⟩) = D := by
    constructor
    · intro hflat
      ext i j
      have := congrFun hflat (finProdFinEquiv (i, j))
      rw [Function.comp_apply, flattenMatrix_finProdFinEquiv] at this
      exact this
    · intro hmat
      ext k
      have hk := congrFun (congrFun hmat (finProdFinEquiv.symm k).1) (finProdFinEquiv.symm k).2
      have heq : (finProdFinEquiv ((finProdFinEquiv.symm k).1, (finProdFinEquiv.symm k).2)).val =
          k.val := by
        rw [Prod.mk.eta, Equiv.apply_symm_apply]
      rw [Function.comp_apply, flattenMatrix_apply]
      refine Eq.trans ?_ hk
      congr 1; apply Fin.ext; dsimp; rw [heq]
  rw [hP_eq, hD_eq, hz_eq, hD_flat]
  tauto

/-- Computable `langOR` sentence testing whether `D` (represented by `φD`) has sorted rotation
block shape `(r, l)`. -/
def hasRotShapeSentence {d : ℕ} (φD : Fin d → Fin d → langOR.Formula (Fin 1))
    (r l : ℕ) (h : r + 2 * l = d) : langOR.Sentence :=
  formula0ToSentence (orExistsMany (d * d + ((r + l) + (r + l)) + d * d)
    (rotConjugacyBody φD r l h 0))

/-- Helper vector packing `(P, β, D)` into `Fin (d * d + (m + m) + d * d) → ℝ`. -/
private noncomputable def packPβD {d m : ℕ} (P D : Matrix (Fin d) (Fin d) ℝ) (β : Fin m → ℂ) :
    Fin (d * d + (m + m) + d * d) → ℝ := fun idx ↦
  if h1 : idx.val < d * d then flattenMatrix P ⟨idx.val, h1⟩
  else if h2 : idx.val < d * d + (m + m) then complexTupleToReal β ⟨idx.val - d * d, by omega⟩
  else flattenMatrix D ⟨idx.val - (d * d + (m + m)), by omega⟩

private theorem packPβD_P {d m : ℕ} (P D : Matrix (Fin d) (Fin d) ℝ) (β : Fin m → ℂ)
    (i j : Fin d) :
    packPβD P D β ⟨(finProdFinEquiv (i, j)).val, by
      have := (finProdFinEquiv (i, j)).isLt; omega⟩ = P i j := by
  have hlt := (finProdFinEquiv (i, j)).isLt
  simp only [packPβD, hlt, ↓reduceDIte]
  have hfin : (⟨(finProdFinEquiv (i, j)).val, hlt⟩ : Fin (d * d)) = finProdFinEquiv (i, j) := rfl
  rw [hfin, flattenMatrix_finProdFinEquiv]

private theorem packPβD_D {d m : ℕ} (P D : Matrix (Fin d) (Fin d) ℝ) (β : Fin m → ℂ)
    (i j : Fin d) :
    packPβD P D β ⟨d * d + (m + m) + (finProdFinEquiv (i, j)).val, by
      have := (finProdFinEquiv (i, j)).isLt; omega⟩ = D i j := by
  have hlt := (finProdFinEquiv (i, j)).isLt
  have h1 : ¬(d * d + (m + m) + (finProdFinEquiv (i, j)).val < d * d) := by omega
  have h2 : ¬(d * d + (m + m) + (finProdFinEquiv (i, j)).val < d * d + (m + m)) := by omega
  simp only [packPβD, h1, h2, ↓reduceDIte, Nat.add_sub_cancel_left]
  have hfin : (⟨(finProdFinEquiv (i, j)).val, hlt⟩ : Fin (d * d)) = finProdFinEquiv (i, j) := rfl
  rw [hfin, flattenMatrix_finProdFinEquiv]

private theorem packPβD_β {d m : ℕ} (P D : Matrix (Fin d) (Fin d) ℝ) (β : Fin m → ℂ) (i : Fin m) :
    (⟨packPβD P D β ⟨d * d + i.val, by omega⟩,
      packPβD P D β ⟨d * d + m + i.val, by omega⟩⟩ : ℂ) = β i := by
  apply Complex.ext
  · have h1 : ¬(d * d + i.val < d * d) := by omega
    have h2 : d * d + i.val < d * d + (m + m) := by omega
    simp only [packPβD, h1, h2, ↓reduceDIte, Nat.add_sub_cancel_left]
    have hL : (⟨i.val, by omega⟩ : Fin (m + m)) = Fin.castAdd m i := rfl
    rw [hL, complexTupleToReal_castAdd]
  · have h1 : ¬(d * d + m + i.val < d * d) := by omega
    have h2 : d * d + m + i.val < d * d + (m + m) := by omega
    simp only [packPβD, h1, h2, ↓reduceDIte]
    have hR : (⟨d * d + m + i.val - d * d, by omega⟩ : Fin (m + m)) = Fin.natAdd m i := by
      apply Fin.ext; dsimp; omega
    rw [hR, complexTupleToReal_natAdd]

private theorem realizeORSentence_hasRotShapeSentence {d : ℕ}
    {φD : Fin d → Fin d → langOR.Formula (Fin 1)} {D : Matrix (Fin d) (Fin d) ℝ}
    (hD : RepresentsMatrix φD D) (r l : ℕ) (h : r + 2 * l = d) :
    RealizeORSentence (hasRotShapeSentence φD r l h) ↔
      ∃ (P : Matrix.GeneralLinearGroup (Fin d) ℝ) (β : Fin (r + l) → ℂ),
        IsSortedRotTuple β ∧ P.1 * D = rotBlockDiag r l h β * P.1 := by
  simp only [hasRotShapeSentence, realizeORSentence_formula0ToSentence, realizeOR_orExistsMany]
  have hadd : ∀ (w : Fin (d * d + ((r + l) + (r + l)) + d * d) → ℝ),
      Fin.addCases (m := d * d + ((r + l) + (r + l)) + d * d) (n := 0) (motive := fun _ ↦ ℝ)
        w Fin.elim0 = w := fun w ↦ by
    ext i
    change Fin.addCases (motive := fun _ ↦ ℝ) w Fin.elim0 (Fin.castAdd 0 i) = w i
    exact Fin.addCases_left (m := d * d + ((r + l) + (r + l)) + d * d) (n := 0)
      (motive := fun _ ↦ ℝ) i
  simp only [hadd, realizeOR_rotConjugacyBody hD r l h 0]
  constructor
  · rintro ⟨w, hDw, hdet, hsort, hconj⟩
    rw [hDw] at hconj
    let Pmat : Matrix (Fin d) (Fin d) ℝ := fun i j ↦ w ⟨(finProdFinEquiv (i, j)).val, by
      have := (finProdFinEquiv (i, j)).isLt; omega⟩
    have hunit : IsUnit Pmat :=
      (Matrix.isUnit_iff_isUnit_det Pmat).mpr (isUnit_iff_ne_zero.mpr hdet)
    exact ⟨hunit.unit, _, hsort, hconj⟩
  · rintro ⟨P, β, hsort, hconj⟩
    let w := packPβD P.1 D β
    have hwP : (fun i j : Fin d ↦ w ⟨(finProdFinEquiv (i, j)).val, by
        have := (finProdFinEquiv (i, j)).isLt; omega⟩) = P.1 := by
      ext i j; exact packPβD_P P.1 D β i j
    have hwD : (fun i j : Fin d ↦ w ⟨d * d + ((r + l) + (r + l)) + (finProdFinEquiv (i, j)).val, by
        have := (finProdFinEquiv (i, j)).isLt; omega⟩) = D := by
      ext i j; exact packPβD_D P.1 D β i j
    have hwz : (fun i : Fin (r + l) ↦ (⟨w ⟨d * d + i.val, by omega⟩,
        w ⟨d * d + (r + l) + i.val, by omega⟩⟩ : ℂ)) = β := by
      funext i; exact packPβD_β P.1 D β i
    refine ⟨w, hwD, ?_, ?_, ?_⟩
    · rw [hwP]; exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp P.isUnit)
    · rwa [hwz]
    · rw [hwP, hwD, hwz]; exact hconj

/-- Computable search for the unique sorted rotation block shape `(r, l)` (`r + 2 * l = d`) of `D`.
-/
def findRotShapeAux {d : ℕ} (φD : Fin d → Fin d → langOR.Formula (Fin 1)) :
    (k : ℕ) → k ≤ d → Σ' (r l : ℕ), r + 2 * l = d
  | 0, _ =>
    if h : 2 ∣ d then
      if decideThR0 (hasRotShapeSentence φD 0 (d / 2) (by omega)) then
        ⟨0, d / 2, by omega⟩
      else ⟨d, 0, by omega⟩
    else ⟨d, 0, by omega⟩
  | k + 1, hk =>
    if h : 2 ∣ (d - (k + 1)) then
      if decideThR0 (hasRotShapeSentence φD (k + 1) ((d - (k + 1)) / 2) (by omega)) then
        ⟨k + 1, (d - (k + 1)) / 2, by omega⟩
      else findRotShapeAux φD k (by omega)
    else findRotShapeAux φD k (by omega)

/-- Computable extraction of the `i`-th sorted rotation eigenvalue `β i` in `langOR`. -/
def extractRotEigFormula {d : ℕ} (φD : Fin d → Fin d → langOR.Formula (Fin 1))
    (r l : ℕ) (h : r + 2 * l = d) (i : Fin (r + l)) : langOR.Formula (Fin 2) :=
  let M := d * d + ((r + l) + (r + l)) + d * d
  let zs := orComplexTupleVar (n := M + 2) (r + l) (d * d) (by omega)
  let xRe := orFreeVar (n := M + 2) ⟨M, by omega⟩
  let xIm := orFreeVar (n := M + 2) ⟨M + 1, by omega⟩
  orExistsMany M (orAnd (rotConjugacyBody φD r l h 2)
    (orAnd (orEq (zs i).1 xRe) (orEq (zs i).2 xIm)))

/-- Given `(r, l)` and `langOR` formulas `φβ` (for `β`) and `ψX` (for `kroneckerSet β`), build
the `langOR` formula on `Fin (d * d)` representing `rotClosure D`. -/
def rotClosureFormula {d : ℕ} (φD : Fin d → Fin d → langOR.Formula (Fin 1))
    (r l : ℕ) (h : r + 2 * l = d)
    (φβ : Fin (r + l) → langOR.Formula (Fin 2))
    (ψX : langOR.Formula (Fin ((r + l) + (r + l)))) : langOR.Formula (Fin (d * d)) :=
  let m := r + l
  let K := d * d + (m + m) + (m + m) + d * d
  let N := K + d * d
  let Pmat := orMatVar (n := N) d 0 (by omega)
  let βs := orComplexTupleVar (n := N) m (d * d) (by omega)
  let zs := orComplexTupleVar (n := N) m (d * d + (m + m)) (by omega)
  let Dmat := orMatVar (n := N) d (d * d + (m + m) + (m + m)) (by omega)
  let Amat := orMatVar (n := N) d K (by omega)
  let embD : Fin (d * d) → Fin N := fun k ↦ ⟨d * d + (m + m) + (m + m) + k.val, by omega⟩
  let embX : Fin (m + m) → Fin N := fun k ↦ ⟨d * d + (m + m) + k.val, by omega⟩
  let hβ_rep := orAndList ((List.finRange m).map fun i ↦
    orRelabel (fun j : Fin 2 ↦
      if j.val = 0 then (⟨d * d + i.val, by omega⟩ : Fin N) else ⟨d * d + m + i.val, by omega⟩)
      (φβ i))
  orExistsMany K
    (orAnd
      (orAnd (orRelabel embD (bundleMatrixFormula φD)) (orNot (orEq (orMatDet Pmat) orZero)))
      (orAnd (orAnd hβ_rep (orRelabel embX ψX))
        (orAnd (orMatEq (orMatMul Pmat Dmat) (orMatMul (orRotBlockDiag r l h βs) Pmat))
               (orMatEq (orMatMul Pmat Amat) (orMatMul (orRotBlockDiag r l h zs) Pmat)))))

/-- **Lemma 5(a) (`thm:rotation-matrix-closure`, effective computability)**: Given a `langOR`
representation `φD` of a rotation matrix `D`, computably construct a `langOR` formula representing
`rotClosure D`. -/
def computeRotationClosure {d : ℕ} (φD : Fin d → Fin d → langOR.Formula (Fin 1)) :
    langOR.Formula (Fin (d * d)) :=
  match findRotShapeAux φD d le_rfl with
  | ⟨r, l, h⟩ =>
    let φβ := extractRotEigFormula φD r l h
    let ψX := computeKroneckerSet φβ
    rotClosureFormula φD r l h φβ ψX

private theorem findRotShapeAux_spec {d : ℕ} {φD : Fin d → Fin d → langOR.Formula (Fin 1)}
    {D : Matrix (Fin d) (Fin d) ℝ} (hDrep : RepresentsMatrix φD D)
    {r₀ l₀ : ℕ} (h₀ : r₀ + 2 * l₀ = d) (β₀ : Fin (r₀ + l₀) → ℂ)
    (P₀ : Matrix.GeneralLinearGroup (Fin d) ℝ)
    (hsort₀ : IsSortedRotTuple β₀) (hP₀ : P₀.1 * D = rotBlockDiag r₀ l₀ h₀ β₀ * P₀.1) :
    ∀ (k : ℕ) (hk : k ≤ d), r₀ ≤ k →
      let shape := findRotShapeAux φD k hk
      ∃ (P : Matrix.GeneralLinearGroup (Fin d) ℝ) (β : Fin (shape.1 + shape.2.1) → ℂ),
        IsSortedRotTuple β ∧ P.1 * D = rotBlockDiag shape.1 shape.2.1 shape.2.2 β * P.1 := by
  intro k
  induction k with
  | zero =>
    intro hk hr0
    have hr0_eq : r₀ = 0 := by omega
    subst hr0_eq
    have hdiv : 2 ∣ d := ⟨l₀, by omega⟩
    have htrue : decideThR0 (hasRotShapeSentence φD 0 (d / 2) (by omega)) = true := by
      rw [decideThR0_eq_true_iff, realizeORSentence_hasRotShapeSentence hDrep]
      have hl0_eq : l₀ = d / 2 := by omega
      subst hl0_eq
      exact ⟨P₀, β₀, hsort₀, hP₀⟩
    have hval : findRotShapeAux φD 0 hk = ⟨0, d / 2, by omega⟩ := by
      simp [findRotShapeAux, hdiv, htrue]
    dsimp only
    rw [hval]
    have hl0_eq : l₀ = d / 2 := by omega
    subst hl0_eq
    exact ⟨P₀, β₀, hsort₀, hP₀⟩
  | succ k ih =>
    intro hk hr0
    by_cases hdiv : 2 ∣ (d - (k + 1))
    · by_cases hdec : decideThR0 (hasRotShapeSentence φD (k + 1) ((d - (k + 1)) / 2) (by omega)) =
          true
      · have hval : findRotShapeAux φD (k + 1) hk = ⟨k + 1, (d - (k + 1)) / 2, by omega⟩ := by
          simp [findRotShapeAux, hdiv, hdec]
        dsimp only
        rw [hval]
        rw [decideThR0_eq_true_iff, realizeORSentence_hasRotShapeSentence hDrep] at hdec
        exact hdec
      · have hval : findRotShapeAux φD (k + 1) hk = findRotShapeAux φD k (by omega) := by
          simp [findRotShapeAux, hdiv, hdec]
        dsimp only
        rw [hval]
        have hne : r₀ ≠ k + 1 := by
          intro heq
          subst heq
          apply hdec
          rw [decideThR0_eq_true_iff, realizeORSentence_hasRotShapeSentence hDrep]
          have hl0_eq : l₀ = (d - (k + 1)) / 2 := by omega
          subst hl0_eq
          exact ⟨P₀, β₀, hsort₀, hP₀⟩
        exact ih (by omega) (by omega)
    · have hval : findRotShapeAux φD (k + 1) hk = findRotShapeAux φD k (by omega) := by
        simp [findRotShapeAux, hdiv]
      dsimp only
      rw [hval]
      have hne : r₀ ≠ k + 1 := by
        intro heq; subst heq; exact hdiv ⟨l₀, by omega⟩
      exact ih (by omega) (by omega)

/-- **Correctness of `computeRotationClosure` (Lemma 5(a))**: If `φD` represents a rotation matrix
`D`, then `computeRotationClosure φD` represents `rotClosure D`. -/
theorem computeRotationClosure_spec {d : ℕ} {φD : Fin d → Fin d → langOR.Formula (Fin 1)}
    {D : Matrix (Fin d) (Fin d) ℝ} (hDrep : RepresentsMatrix φD D) (hDrot : IsRotationMatrix D) :
    RepresentsMatrixSet (computeRotationClosure φD) (rotClosure D) := by
  obtain ⟨r₀, l₀, h₀, β₀, P₀, hsort₀, hP₀_conj⟩ := exists_sorted_rotBlockDiag hDrot
  have hP₀ : P₀⁻¹.1 * D = rotBlockDiag r₀ l₀ h₀ β₀ * P₀⁻¹.1 := by
    calc P₀⁻¹.1 * D = (P₀⁻¹.1 * D * P₀.1) * P₀⁻¹.1 := by simp [Matrix.mul_assoc]
      _ = rotBlockDiag r₀ l₀ h₀ β₀ * P₀⁻¹.1 := by rw [hP₀_conj]
  rcases hshape : findRotShapeAux φD d le_rfl with ⟨r, l, h⟩
  have hspec := findRotShapeAux_spec hDrep h₀ β₀ P₀⁻¹ hsort₀ hP₀ d le_rfl (by omega)
  rw [hshape] at hspec
  dsimp only at hspec
  obtain ⟨P, β, hsort, hP_mul⟩ := hspec
  have hP_conj : P.1 * D * P⁻¹.1 = rotBlockDiag r l h β := by
    rw [hP_mul, Matrix.mul_assoc, P.mul_inv, Matrix.mul_one]
  have hφβ_rep : ∀ i : Fin (r + l),
      RepresentsComplexAlg (extractRotEigFormula φD r l h i) (β i) := by
    intro i x
    set M := d * d + ((r + l) + (r + l)) + d * d
    simp only [extractRotEigFormula, realizeOR_orExistsMany, realizeOR_orAnd,
      realizeOR_rotConjugacyBody hDrep r l h 2, realizeOR_orEq]
    have hre_eval : ∀ w : Fin M → ℝ,
        RealizeTermOR (orComplexTupleVar (n := M + 2) (r + l) (d * d) (by omega) i).1
          (Sum.elim (Fin.addCases (motive := fun _ ↦ ℝ) w x) default) =
          Fin.addCases (motive := fun _ ↦ ℝ) w x ⟨d * d + i.val, by omega⟩ := fun w ↦ by
      rw [← realizeORComplex_re, realizeORComplex_orComplexTupleVar]
    have him_eval : ∀ w : Fin M → ℝ,
        RealizeTermOR (orComplexTupleVar (n := M + 2) (r + l) (d * d) (by omega) i).2
          (Sum.elim (Fin.addCases (motive := fun _ ↦ ℝ) w x) default) =
          Fin.addCases (motive := fun _ ↦ ℝ) w x ⟨d * d + (r + l) + i.val, by omega⟩ := fun w ↦ by
      rw [← realizeORComplex_im, realizeORComplex_orComplexTupleVar]
    have hx0 : ∀ w : Fin M → ℝ,
        RealizeTermOR (orFreeVar (n := M + 2) ⟨M, by omega⟩)
          (Sum.elim (Fin.addCases (motive := fun _ ↦ ℝ) w x) default) = x 0 := fun w ↦ by
      rw [realizeTermOR_orFreeVar]
      have hidx : (⟨M, by omega⟩ : Fin (M + 2)) = Fin.natAdd M (0 : Fin 2) := rfl
      rw [hidx, Fin.addCases_right]
    have hx1 : ∀ w : Fin M → ℝ,
        RealizeTermOR (orFreeVar (n := M + 2) ⟨M + 1, by omega⟩)
          (Sum.elim (Fin.addCases (motive := fun _ ↦ ℝ) w x) default) = x 1 := fun w ↦ by
      rw [realizeTermOR_orFreeVar]
      have hidx : (⟨M + 1, by omega⟩ : Fin (M + 2)) = Fin.natAdd M (1 : Fin 2) := rfl
      rw [hidx, Fin.addCases_right]
    constructor
    · rintro ⟨w, ⟨hDw, hdet, hsort_w, hconj_w⟩, hEqRe, hEqIm⟩
      rw [hre_eval w, hx0 w] at hEqRe
      rw [him_eval w, hx1 w] at hEqIm
      rw [hDw] at hconj_w
      let Pmat : Matrix (Fin d) (Fin d) ℝ := fun a b ↦
        Fin.addCases w x ⟨(finProdFinEquiv (a, b)).val, by
          have := (finProdFinEquiv (a, b)).isLt; omega⟩
      have hunit : IsUnit Pmat :=
        (Matrix.isUnit_iff_isUnit_det Pmat).mpr (isUnit_iff_ne_zero.mpr hdet)
      obtain ⟨_, _, hβeq⟩ :=
        sorted_rotBlockDiag_unique hsort_w hsort (P₁ := hunit.unit) hconj_w hP_mul
      have hbi := hβeq i
      exact ⟨hEqRe.symm.trans (congrArg Complex.re hbi),
        hEqIm.symm.trans (congrArg Complex.im hbi)⟩
    · rintro ⟨hxRe, hxIm⟩
      let w := packPβD P.1 D β
      have hleft : ∀ (j : ℕ) (hj : j < M),
          Fin.addCases w x ⟨j, by omega⟩ = w ⟨j, hj⟩ := fun j hj ↦ by
        have hidx : (⟨j, by omega⟩ : Fin (M + 2)) = Fin.castAdd 2 ⟨j, hj⟩ := rfl
        rw [hidx, Fin.addCases_left]
      have hwP : (fun a b : Fin d ↦ Fin.addCases w x ⟨(finProdFinEquiv (a, b)).val, by
          have := (finProdFinEquiv (a, b)).isLt; omega⟩) = P.1 := by
        ext a b; rw [hleft _ (by have := (finProdFinEquiv (a, b)).isLt; omega)]
        exact packPβD_P P.1 D β a b
      have hwD : (fun a b : Fin d ↦
          Fin.addCases w x ⟨d * d + ((r + l) + (r + l)) + (finProdFinEquiv (a, b)).val, by
            have := (finProdFinEquiv (a, b)).isLt; omega⟩) = D := by
        ext a b; rw [hleft _ (by have := (finProdFinEquiv (a, b)).isLt; omega)]
        exact packPβD_D P.1 D β a b
      have hwz : (fun k : Fin (r + l) ↦ (⟨Fin.addCases w x ⟨d * d + k.val, by omega⟩,
          Fin.addCases w x ⟨d * d + (r + l) + k.val, by omega⟩⟩ : ℂ)) = β := by
        funext k
        rw [hleft _ (by omega), hleft _ (by omega)]
        exact packPβD_β P.1 D β k
      refine ⟨w, ⟨hwD, ?_, ?_, ?_⟩, ?_, ?_⟩
      · rw [hwP]; exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp P.isUnit)
      · rwa [hwz]
      · rw [hwP, hwD, hwz]; exact hP_mul
      · rw [hre_eval w, hx0 w]; exact (congrArg Complex.re (congrFun hwz i)).trans hxRe.symm
      · rw [him_eval w, hx1 w]; exact (congrArg Complex.im (congrFun hwz i)).trans hxIm.symm
  set φβ := extractRotEigFormula φD r l h
  set ψX := computeKroneckerSet φβ
  have hψX_rep : RepresentsComplexSet ψX (kroneckerSet β) :=
    computeKroneckerSet_spec hφβ_rep (isSortedRotTuple_unitCircle hsort)
  have hQ_comm : ∀ (Q : Matrix (Fin d) (Fin d) ℝ),
      Q * rotBlockDiag r l h β = rotBlockDiag r l h β * Q →
      ∀ z ∈ kroneckerSet β, Q * rotBlockDiag r l h z = rotBlockDiag r l h z * Q := by
    intro Q hQ z hz
    have hpow_comm : ∀ n : ℕ, Q * (rotBlockDiag r l h β) ^ n = (rotBlockDiag r l h β) ^ n * Q := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        calc Q * rotBlockDiag r l h β ^ (n + 1)
            = (Q * rotBlockDiag r l h β ^ n) * rotBlockDiag r l h β := by
              rw [pow_succ, Matrix.mul_assoc]
          _ = rotBlockDiag r l h β ^ n * (Q * rotBlockDiag r l h β) := by
              rw [ih, Matrix.mul_assoc]
          _ = rotBlockDiag r l h β ^ (n + 1) * Q := by
              rw [hQ, ← Matrix.mul_assoc, ← pow_succ]
    have hβ_im0 : ∀ i : Fin r, (β (Fin.castAdd l i)).im = 0 := fun i ↦ by
      rcases hsort.1 i with hi | hi <;> rw [hi] <;> simp
    have hclosed : IsClosed { w : Fin (r + l) → ℂ |
        Q * rotBlockDiag r l h w = rotBlockDiag r l h w * Q } :=
      isClosed_eq (continuous_const.mul (continuous_rotBlockDiag r l h))
        ((continuous_rotBlockDiag r l h).mul continuous_const)
    have hsub : { w : Fin (r + l) → ℂ | ∃ n : ℕ, w = fun i ↦ β i ^ n } ⊆
        { w : Fin (r + l) → ℂ | Q * rotBlockDiag r l h w = rotBlockDiag r l h w * Q } := by
      rintro _ ⟨n, rfl⟩
      change Q * rotBlockDiag r l h (fun i ↦ β i ^ n) =
        rotBlockDiag r l h (fun i ↦ β i ^ n) * Q
      rw [← rotBlockDiag_pow r l h hβ_im0 n]
      exact hpow_comm n
    have hz_cl : z ∈ closure { w : Fin (r + l) → ℂ | ∃ n : ℕ, w = fun i ↦ β i ^ n } := by
      rwa [← kronecker_closure (isSortedRotTuple_unitCircle hsort)]
    exact closure_minimal hsub hclosed hz_cl
  intro A
  rw [rotClosure_eq_conj_image hsort (P := P⁻¹) (by simpa using hP_conj)]
  dsimp only [computeRotationClosure]
  rw [hshape]
  change RealizeOR (rotClosureFormula φD r l h φβ ψX) (flattenMatrix A) ↔ _
  let m := r + l
  let K := d * d + (m + m) + (m + m) + d * d
  let N := K + d * d
  simp only [rotClosureFormula, realizeOR_orExistsMany, realizeOR_orAnd, realizeOR_orRelabel,
    realizeOR_orNot, realizeOR_orEq, realizeTermOR_orMatDet, realizeTermOR_orZero,
    realizeOR_orAndList, List.mem_map, List.mem_finRange, true_and, forall_exists_index,
    forall_apply_eq_imp_iff, realizeOR_orMatEq, realizeMatTerm_orMatMul,
    realizeMatTerm_orRotBlockDiag, realizeOR_bundleMatrixFormula hDrep]
  have hP_eval : ∀ w : Fin K → ℝ,
      realizeMatTerm (orMatVar (n := N) d 0 (by omega))
        (Fin.addCases (motive := fun _ ↦ ℝ) w (flattenMatrix A)) =
        Matrix.of fun i j ↦ Fin.addCases w (flattenMatrix A) ⟨(finProdFinEquiv (i, j)).val, by
          have := (finProdFinEquiv (i, j)).isLt; omega⟩ := fun w ↦ by
    ext i j; rw [realizeMatTerm_orMatVar]; simp
  have hD_eval : ∀ w : Fin K → ℝ,
      realizeMatTerm (orMatVar (n := N) d (d * d + (m + m) + (m + m)) (by omega))
        (Fin.addCases (motive := fun _ ↦ ℝ) w (flattenMatrix A)) =
        Matrix.of fun i j ↦ Fin.addCases w (flattenMatrix A)
          ⟨d * d + (m + m) + (m + m) + (finProdFinEquiv (i, j)).val, by
            have := (finProdFinEquiv (i, j)).isLt; omega⟩ := fun w ↦ by
    ext i j; rw [realizeMatTerm_orMatVar]; rfl
  have hA_eval : ∀ w : Fin K → ℝ,
      realizeMatTerm (orMatVar (n := N) d K (by omega))
        (Fin.addCases (motive := fun _ ↦ ℝ) w (flattenMatrix A)) = A :=
    fun w ↦ by
      ext i j
      rw [realizeMatTerm_orMatVar]
      have hidx : (⟨K + (finProdFinEquiv (i, j)).val, by
          have := (finProdFinEquiv (i, j)).isLt; omega⟩ : Fin N) =
          Fin.natAdd K (finProdFinEquiv (i, j)) := rfl
      rw [hidx, Fin.addCases_right, flattenMatrix_finProdFinEquiv]
  have hβ_eval : ∀ w : Fin K → ℝ,
      (fun i : Fin m ↦ realizeORComplex
        (orComplexTupleVar (n := N) m (d * d) (by omega) i)
        (Fin.addCases (motive := fun _ ↦ ℝ) w (flattenMatrix A))) =
      fun i ↦ ⟨Fin.addCases w (flattenMatrix A) ⟨d * d + i.val, by omega⟩,
               Fin.addCases w (flattenMatrix A) ⟨d * d + m + i.val, by omega⟩⟩ := fun w ↦ by
    funext i; exact realizeORComplex_orComplexTupleVar m (d * d) (by omega) i _
  have hz_eval : ∀ w : Fin K → ℝ,
      (fun i : Fin m ↦ realizeORComplex
        (orComplexTupleVar (n := N) m (d * d + (m + m)) (by omega) i)
        (Fin.addCases (motive := fun _ ↦ ℝ) w (flattenMatrix A))) =
      fun i ↦ ⟨Fin.addCases w (flattenMatrix A) ⟨d * d + (m + m) + i.val, by omega⟩,
               Fin.addCases w (flattenMatrix A) ⟨d * d + (m + m) + m + i.val, by omega⟩⟩ :=
    fun w ↦ by
      funext i; exact realizeORComplex_orComplexTupleVar m (d * d + (m + m)) (by omega) i _
  constructor
  · rintro ⟨w, ⟨hDw_flat, hdetP1⟩, ⟨hβ_w, hz_w⟩, hP1D, hP1A⟩
    rw [hP_eval w] at hdetP1 hP1D hP1A
    rw [hD_eval w, hβ_eval w] at hP1D
    rw [hA_eval w, hz_eval w] at hP1A
    have hDw : (Matrix.of fun i j : Fin d ↦ Fin.addCases w (flattenMatrix A)
        ⟨d * d + (m + m) + (m + m) + (finProdFinEquiv (i, j)).val, by
          have := (finProdFinEquiv (i, j)).isLt; omega⟩) = D := by
      ext i j
      have := congrFun hDw_flat (finProdFinEquiv (i, j))
      rw [Function.comp_apply, flattenMatrix_finProdFinEquiv] at this
      exact this
    have hβ_eq : (fun i : Fin m ↦
        (⟨Fin.addCases w (flattenMatrix A) ⟨d * d + i.val, by omega⟩,
          Fin.addCases w (flattenMatrix A) ⟨d * d + m + i.val, by omega⟩⟩ : ℂ)) = β := by
      funext i
      have hi := (hφβ_rep i _).mp (hβ_w i)
      apply Complex.ext
      · simpa [Function.comp_def] using hi.1
      · simpa [Function.comp_def] using hi.2
    set z : Fin m → ℂ := fun i ↦
      ⟨Fin.addCases w (flattenMatrix A) ⟨d * d + (m + m) + i.val, by omega⟩,
       Fin.addCases w (flattenMatrix A) ⟨d * d + (m + m) + m + i.val, by omega⟩⟩
    have hz_mem : z ∈ kroneckerSet β := by
      rw [← hψX_rep z]
      have harg : (Fin.addCases w (flattenMatrix A) ∘ fun k : Fin (m + m) ↦
          (⟨d * d + (m + m) + k.val, by omega⟩ : Fin N)) = complexTupleToReal z := by
        ext k
        refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) k
        · rw [Function.comp_apply, complexTupleToReal_castAdd]
          rfl
        · rw [Function.comp_apply, complexTupleToReal_natAdd]
          dsimp only [z]
          congr 1; apply Fin.ext; dsimp [Fin.natAdd]; omega
      rwa [← harg]
    rw [hDw, hβ_eq] at hP1D
    let P1mat : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j ↦ Fin.addCases w (flattenMatrix A)
      ⟨(finProdFinEquiv (i, j)).val, by have := (finProdFinEquiv (i, j)).isLt; omega⟩
    have hunitP1 : IsUnit P1mat :=
      (Matrix.isUnit_iff_isUnit_det P1mat).mpr (isUnit_iff_ne_zero.mpr hdetP1)
    let P1 : Matrix.GeneralLinearGroup (Fin d) ℝ := hunitP1.unit
    have hP1D' : P1.1 * D = rotBlockDiag r l h β * P1.1 := hP1D
    have hP1A' : P1.1 * A = rotBlockDiag r l h z * P1.1 := hP1A
    let Q := P1.1 * P⁻¹.1
    have hQ_β : Q * rotBlockDiag r l h β = rotBlockDiag r l h β * Q := by
      calc P1.1 * P⁻¹.1 * rotBlockDiag r l h β
          = P1.1 * (P⁻¹.1 * rotBlockDiag r l h β * P.1) * P⁻¹.1 := by simp [Matrix.mul_assoc]
        _ = P1.1 * D * P⁻¹.1 := by
            have : P⁻¹.1 * rotBlockDiag r l h β * P.1 = D := by
              rw [Matrix.mul_assoc, ← hP_mul, ← Matrix.mul_assoc, P.inv_mul, Matrix.one_mul]
            rw [this]
        _ = rotBlockDiag r l h β * P1.1 * P⁻¹.1 := by rw [hP1D']
        _ = rotBlockDiag r l h β * (P1.1 * P⁻¹.1) := by rw [Matrix.mul_assoc]
    have hQ_z := hQ_comm Q hQ_β z hz_mem
    refine ⟨z, hz_mem, ?_⟩
    simp only [inv_inv]
    calc P⁻¹.1 * rotBlockDiag r l h z * P.1
        = P1⁻¹.1 * (P1.1 * P⁻¹.1 * rotBlockDiag r l h z) * P.1 := by
          simp [Matrix.mul_assoc]
      _ = P1⁻¹.1 * (rotBlockDiag r l h z * (P1.1 * P⁻¹.1)) * P.1 := by rw [hQ_z]
      _ = P1⁻¹.1 * (rotBlockDiag r l h z * P1.1) := by
          simp [Matrix.mul_assoc]
      _ = P1⁻¹.1 * (P1.1 * A) := by rw [← hP1A']
      _ = A := by simp [← Matrix.mul_assoc]
  · rintro ⟨z, hz_mem, hA_eq⟩
    simp only [inv_inv] at hA_eq
    subst hA_eq
    let w : Fin K → ℝ := fun idx ↦
      if h1 : idx.val < d * d then flattenMatrix P.1 ⟨idx.val, h1⟩
      else if h2 : idx.val < d * d + (m + m) then
        complexTupleToReal β ⟨idx.val - d * d, by omega⟩
      else if h3 : idx.val < d * d + (m + m) + (m + m) then
        complexTupleToReal z ⟨idx.val - (d * d + (m + m)), by omega⟩
      else flattenMatrix D ⟨idx.val - (d * d + (m + m) + (m + m)), by omega⟩
    have hleft : ∀ (j : ℕ) (hj : j < K),
        Fin.addCases w (flattenMatrix (P⁻¹.1 * rotBlockDiag r l h z * P.1)) ⟨j, by omega⟩ =
          w ⟨j, hj⟩ := fun j hj ↦ by
      have hidx : (⟨j, by omega⟩ : Fin N) = Fin.castAdd (d * d) ⟨j, hj⟩ := rfl
      rw [hidx, Fin.addCases_left]
    have hwP : (Matrix.of fun i j : Fin d ↦
        Fin.addCases w (flattenMatrix (P⁻¹.1 * rotBlockDiag r l h z * P.1))
          ⟨(finProdFinEquiv (i, j)).val, by
            have := (finProdFinEquiv (i, j)).isLt; omega⟩) = P.1 := by
      ext i j
      have hlt := (finProdFinEquiv (i, j)).isLt
      rw [Matrix.of_apply, hleft _ (by omega)]
      simp only [w, hlt, ↓reduceDIte]
      have hfin : (⟨(finProdFinEquiv (i, j)).val, hlt⟩ : Fin (d * d)) = finProdFinEquiv (i, j) :=
        rfl
      rw [hfin, flattenMatrix_finProdFinEquiv]
    have hwD : (Matrix.of fun i j : Fin d ↦
        Fin.addCases w (flattenMatrix (P⁻¹.1 * rotBlockDiag r l h z * P.1))
          ⟨d * d + (m + m) + (m + m) + (finProdFinEquiv (i, j)).val, by
            have := (finProdFinEquiv (i, j)).isLt; omega⟩) = D := by
      ext i j
      have hlt := (finProdFinEquiv (i, j)).isLt
      rw [Matrix.of_apply, hleft _ (by omega)]
      have h1 : ¬(d * d + (m + m) + (m + m) + (finProdFinEquiv (i, j)).val < d * d) := by omega
      have h2 : ¬(d * d + (m + m) + (m + m) + (finProdFinEquiv (i, j)).val <
          d * d + (m + m)) := by omega
      have h3 : ¬(d * d + (m + m) + (m + m) + (finProdFinEquiv (i, j)).val <
          d * d + (m + m) + (m + m)) := by omega
      simp only [w, h1, h2, h3, ↓reduceDIte, Nat.add_sub_cancel_left]
      have hfin : (⟨(finProdFinEquiv (i, j)).val, hlt⟩ : Fin (d * d)) = finProdFinEquiv (i, j) :=
        rfl
      rw [hfin, flattenMatrix_finProdFinEquiv]
    have hwβ : (fun i : Fin m ↦
        (⟨Fin.addCases w (flattenMatrix (P⁻¹.1 * rotBlockDiag r l h z * P.1))
            ⟨d * d + i.val, by omega⟩,
          Fin.addCases w (flattenMatrix (P⁻¹.1 * rotBlockDiag r l h z * P.1))
            ⟨d * d + m + i.val, by omega⟩⟩ : ℂ)) = β := by
      funext i
      apply Complex.ext <;> dsimp only
      · rw [hleft _ (by omega)]
        have h1 : ¬(d * d + i.val < d * d) := by omega
        have h2 : d * d + i.val < d * d + (m + m) := by omega
        simp only [w, h1, h2, ↓reduceDIte, Nat.add_sub_cancel_left]
        have hL : (⟨i.val, by omega⟩ : Fin (m + m)) = Fin.castAdd m i := rfl
        rw [hL, complexTupleToReal_castAdd]
      · rw [hleft _ (by omega)]
        have h1 : ¬(d * d + m + i.val < d * d) := by omega
        have h2 : d * d + m + i.val < d * d + (m + m) := by omega
        simp only [w, h1, h2, ↓reduceDIte]
        have hR : (⟨d * d + m + i.val - d * d, by omega⟩ : Fin (m + m)) = Fin.natAdd m i := by
          apply Fin.ext; dsimp; omega
        rw [hR, complexTupleToReal_natAdd]
    have hwz : (fun i : Fin m ↦
        (⟨Fin.addCases w (flattenMatrix (P⁻¹.1 * rotBlockDiag r l h z * P.1))
            ⟨d * d + (m + m) + i.val, by omega⟩,
          Fin.addCases w (flattenMatrix (P⁻¹.1 * rotBlockDiag r l h z * P.1))
            ⟨d * d + (m + m) + m + i.val, by omega⟩⟩ : ℂ)) = z := by
      funext i
      apply Complex.ext <;> dsimp only
      · rw [hleft _ (by omega)]
        have h1 : ¬(d * d + (m + m) + i.val < d * d) := by omega
        have h2 : ¬(d * d + (m + m) + i.val < d * d + (m + m)) := by omega
        have h3 : d * d + (m + m) + i.val < d * d + (m + m) + (m + m) := by omega
        simp only [w, h1, h2, h3, ↓reduceDIte, Nat.add_sub_cancel_left]
        have hL : (⟨i.val, by omega⟩ : Fin (m + m)) = Fin.castAdd m i := rfl
        rw [hL, complexTupleToReal_castAdd]
      · rw [hleft _ (by omega)]
        have h1 : ¬(d * d + (m + m) + m + i.val < d * d) := by omega
        have h2 : ¬(d * d + (m + m) + m + i.val < d * d + (m + m)) := by omega
        have h3 : d * d + (m + m) + m + i.val < d * d + (m + m) + (m + m) := by omega
        simp only [w, h1, h2, h3, ↓reduceDIte]
        have hR : (⟨d * d + (m + m) + m + i.val - (d * d + (m + m)), by omega⟩ : Fin (m + m)) =
            Fin.natAdd m i := by apply Fin.ext; dsimp; omega
        rw [hR, complexTupleToReal_natAdd]
    refine ⟨w, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
    · ext k
      have hk := congrFun (congrFun hwD (finProdFinEquiv.symm k).1) (finProdFinEquiv.symm k).2
      rw [Matrix.of_apply] at hk
      have heq : (finProdFinEquiv ((finProdFinEquiv.symm k).1, (finProdFinEquiv.symm k).2)).val =
          k.val := by
        rw [Prod.mk.eta, Equiv.apply_symm_apply]
      rw [Function.comp_apply, flattenMatrix_apply]
      refine Eq.trans ?_ hk
      congr 1; apply Fin.ext; dsimp; rw [heq]
    · rw [hP_eval w, hwP]
      exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp P.isUnit)
    · intro i
      refine (hφβ_rep i _).mpr ?_
      have hre := congrArg Complex.re (congrFun hwβ i)
      have him := congrArg Complex.im (congrFun hwβ i)
      exact ⟨by simpa [Function.comp_def] using hre, by simpa [Function.comp_def] using him⟩
    · have harg : (Fin.addCases w (flattenMatrix (P⁻¹.1 * rotBlockDiag r l h z * P.1)) ∘
          fun k : Fin (m + m) ↦ (⟨d * d + (m + m) + k.val, by omega⟩ : Fin N)) =
          complexTupleToReal z := by
        ext k
        refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) k
        · rw [Function.comp_apply, complexTupleToReal_castAdd]
          exact congrArg Complex.re (congrFun hwz i)
        · rw [Function.comp_apply, complexTupleToReal_natAdd]
          have him := congrArg Complex.im (congrFun hwz i)
          dsimp only at him
          refine Eq.trans ?_ him
          congr 1; apply Fin.ext; dsimp [Fin.natAdd]; omega
      rw [harg, hψX_rep]
      exact hz_mem
    · rw [hP_eval w, hD_eval w, hβ_eval w, hwP, hwD, hwβ]; exact hP_mul
    · rw [hP_eval w, hA_eval w, hz_eval w, hwP, hwz]
      simp [← Matrix.mul_assoc]

/-- **Lemma 5(a) (`thm:rotation-matrix-closure`, semialgebraicity)**: For every real algebraic
rotation matrix `D` (with a `langOR`-representation), `rotClosure D` is semialgebraic. -/
theorem rotClosure_isSemialgebraic {d : ℕ} {φD : Fin d → Fin d → langOR.Formula (Fin 1)}
    {D : Matrix (Fin d) (Fin d) ℝ} (hDrep : RepresentsMatrix φD D) (hDrot : IsRotationMatrix D) :
    IsSemialgebraicMatrixSet (rotClosure D) :=
  ⟨computeRotationClosure φD, computeRotationClosure_spec hDrep hDrot⟩

end

end Papers.arxiv_2410_13053
