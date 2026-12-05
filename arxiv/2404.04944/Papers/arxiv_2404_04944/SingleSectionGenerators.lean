module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. N. Panov, "Fields of $U$-invariants of
   matrix tuples", arXiv:2404.04944, https://arxiv.org/abs/2404.04944. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_04944.Defs
public import PaperLib.FieldTheory.Transcendence.TriangularGenerators

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Data.Fin.Rev
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-!
# Single-Matrix Section Generators (`arXiv:2404.04944`)

This module establishes the explicit formulas for the minors `D_k(S)`, `N_{jk}(S)`, `M_{ik}(S)`,
and the restricted `U`-invariant polynomials `π(P_{ik}(X))` on the anti-triangular section `S`,
and proves that the restricted single-matrix generating family `{π(P_{ik}(X)) : i' < k} ⊔
{π(D_k(X)) : 1 ≤ k ≤ n}` freely generates the rational function field `K(S)` over any base field
`K` (using standard Lean axioms).
-/

public section

namespace Papers.arxiv_2404_04944

/-! ## General Fraction-Field Free Generators -/

/-- The coordinate variables freely generate the rational function field
`FractionRing (MvPolynomial σ K)` over `K`. -/
theorem isFreeGeneratingFamily_fractionRing_X (K : Type*) [Field K] (σ : Type*) :
    Algebra.IsFreeGeneratingFamily K
      (fun i : σ ↦ algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K))
        (MvPolynomial.X i)) := by
  rw [Algebra.isFreeGeneratingFamily_iff]
  refine ⟨?_, ?_⟩
  · exact (MvPolynomial.algebraicIndependent_X σ K).map'
      (f := IsScalarTower.toAlgHom K (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)))
      (IsFractionRing.injective (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)))
  · rw [← top_le_iff]
    set L := IntermediateField.adjoin K
      (Set.range fun i : σ ↦
        algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (MvPolynomial.X i))
    have hpoly : ∀ p : MvPolynomial σ K,
        algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) p ∈ L := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C c =>
        change algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K))
          (algebraMap K (MvPolynomial σ K) c) ∈ L
        rw [← IsScalarTower.algebraMap_apply K (MvPolynomial σ K)
          (FractionRing (MvPolynomial σ K)) c]
        exact IntermediateField.algebraMap_mem L c
      | add p q hp hq => rw [map_add]; exact add_mem hp hq
      | mul_X p i hp =>
        rw [map_mul]
        exact mul_mem hp (IntermediateField.subset_adjoin K _ ⟨i, rfl⟩)
    intro x _
    obtain ⟨⟨a, b⟩, rfl⟩ :=
      IsLocalization.mk'_surjective (nonZeroDivisors (MvPolynomial σ K)) x
    change IsLocalization.mk' (FractionRing (MvPolynomial σ K)) a b ∈ L
    rw [IsFractionRing.mk'_eq_div]
    exact div_mem (hpoly a) (hpoly b.1)

/-- The canonical embedding `toTupleSectionRat K m n` is injective. -/
lemma toTupleSectionRat_injective (K : Type*) [Field K] (m n : ℕ) :
    Function.Injective (toTupleSectionRat K m n) := by
  rw [toTupleSectionRat_def]
  exact IsFractionRing.injective (TupleSectionPoly K m n) (TupleSectionRat K m n)

/-! ## Section Matrix Minor Formulas -/

private lemma map_genericMatrix_eq_sectionTupleMatrix (K : Type*) [Field K] (m n : ℕ) (l : Fin m) :
    (genericMatrix K m n l).map (piSectionAlgHom K m n).toRingHom =
      sectionTupleMatrix K m n l := by
  ext i j
  simp [Matrix.map_apply, genericMatrix_apply, piSectionAlgHom_X, sectionTupleMatrix_apply]

private lemma sectionTupleMatrix_zero_eq_X (K : Type*) [Field K] {m n : ℕ} (hm : 0 < m)
    {i j : Fin n} (hij : Fin.rev i ≤ j) :
    sectionTupleMatrix K m n ⟨0, hm⟩ i j =
      MvPolynomial.X ⟨(⟨0, hm⟩, i, j), fun _ ↦ hij⟩ := by
  rw [sectionTupleMatrix_apply]
  split_ifs with h
  · rfl
  · exact absurd (fun _ ↦ hij) h

private lemma sectionTupleMatrix_zero_eq_zero (K : Type*) [Field K] {m n : ℕ} (hm : 0 < m)
    {i j : Fin n} (hij : j < Fin.rev i) :
    sectionTupleMatrix K m n ⟨0, hm⟩ i j = 0 := by
  rw [sectionTupleMatrix_apply]
  split_ifs with h
  · exact absurd (h rfl) (not_le_of_gt hij)
  · rfl

private lemma minorM_sectionTupleMatrix_eq_of_le (K : Type*) [Field K] {m n : ℕ} (hm : 0 < m)
    {i k : Fin n} (hik : Fin.rev i ≤ k) :
    minorM (sectionTupleMatrix K m n ⟨0, hm⟩) i k =
      (-1 : TupleSectionPoly K m n) ^ (n - 1 - i.val) *
        (if h : i.val + 1 < n then cornerMinor (sectionTupleMatrix K m n ⟨0, hm⟩) ⟨i.val + 1, h⟩
          else 1) *
        MvPolynomial.X ⟨(⟨0, hm⟩, i, k), fun _ ↦ hik⟩ := by
  set S := sectionTupleMatrix K m n ⟨0, hm⟩
  set r := n - 1 - i.val
  have hd : n - i.val = r + 1 := by omega
  let e : Fin (r + 1) ≃ Fin (n - i.val) := finCongr hd.symm
  let N : Matrix (Fin (r + 1)) (Fin (r + 1)) (TupleSectionPoly K m n) :=
    (S.submatrix (mRow i) (mCol i k)).submatrix e e
  have hdet_eq : minorM S i k = N.det := by
    rw [minorM_def]
    exact (Matrix.det_submatrix_equiv_self e (S.submatrix (mRow i) (mCol i k))).symm
  have hrow_i : mRow i (e 0) = i := Fin.ext (by simp [e, mRow_apply])
  rw [hdet_eq, Matrix.det_succ_row_zero, Finset.sum_eq_single (Fin.last r)]
  · have hcol_last : mCol i k (e (Fin.last r)) = k := by
      simp only [mCol_apply, e, finCongr_apply, Fin.val_cast, Fin.val_last]
      split_ifs with h
      · omega
      · rfl
    have hN0 : N 0 (Fin.last r) = MvPolynomial.X ⟨(⟨0, hm⟩, i, k), fun _ ↦ hik⟩ := by
      change S (mRow i (e 0)) (mCol i k (e (Fin.last r))) = _
      rw [hrow_i, hcol_last]
      exact sectionTupleMatrix_zero_eq_X K hm hik
    have hsub_det : (N.submatrix Fin.succ (Fin.last r).succAbove).det =
        if h : i.val + 1 < n then cornerMinor S ⟨i.val + 1, h⟩ else 1 := by
      split_ifs with hi
      · let e' : Fin r ≃ Fin (n - (i.val + 1)) := finCongr (by omega)
        have hmat : N.submatrix Fin.succ (Fin.last r).succAbove =
            (S.submatrix (mRow ⟨i.val + 1, hi⟩) (nCol ⟨i.val + 1, hi⟩)).submatrix e' e' := by
          ext a b
          simp only [N, Matrix.submatrix_apply, Fin.succAbove_last]
          have hrow : mRow i (e a.succ) = mRow ⟨i.val + 1, hi⟩ (e' a) :=
            Fin.ext (by simp only [mRow_apply, e, e', finCongr_apply, Fin.val_cast,
              Fin.val_succ]; omega)
          have hcol : mCol i k (e b.castSucc) = nCol ⟨i.val + 1, hi⟩ (e' b) := by
            simp only [mCol_apply, nCol_apply, e, e', finCongr_apply, Fin.val_cast,
              Fin.val_castSucc]
            split_ifs with hlt
            · rfl
            · omega
          rw [hrow, hcol]
        rw [hmat, Matrix.det_submatrix_equiv_self, cornerMinor_def]
      · have : IsEmpty (Fin r) := ⟨fun a ↦ by have := a.isLt; omega⟩
        exact Matrix.det_isEmpty
    rw [Fin.val_last, hN0, hsub_det]
    ring
  · intro j _ hj
    have hj_lt : j.val < r :=
      Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) (fun hval ↦ hj (Fin.ext hval))
    have hcol_j : mCol i k (e j) = ⟨j.val, by omega⟩ := by
      simp only [mCol_apply, e, finCongr_apply, Fin.val_cast]
      split_ifs with hlt
      · rfl
      · omega
    have hN0j : N 0 j = 0 := by
      change S (mRow i (e 0)) (mCol i k (e j)) = 0
      rw [hrow_i, hcol_j]
      refine sectionTupleMatrix_zero_eq_zero K hm ?_
      change j.val < (Fin.rev i).val
      rw [Fin.val_rev]
      omega
    rw [hN0j, mul_zero, zero_mul]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Recursive formula for the corner minor `D_k(S)` when `k + 1 < n`. -/
theorem cornerMinor_sectionTupleMatrix_succ (K : Type*) [Field K] {m n : ℕ} (hm : 0 < m)
    {k : Fin n} (hk : k.val + 1 < n) :
    cornerMinor (sectionTupleMatrix K m n ⟨0, hm⟩) k =
      (-1 : TupleSectionPoly K m n) ^ (n - 1 - k.val) *
        MvPolynomial.X ⟨(⟨0, hm⟩, k, Fin.rev k), fun _ ↦ le_rfl⟩ *
        cornerMinor (sectionTupleMatrix K m n ⟨0, hm⟩) ⟨k.val + 1, hk⟩ := by
  rw [← minorM_rev_self, minorM_sectionTupleMatrix_eq_of_le K hm le_rfl]
  split_ifs
  ring

/-- Base formula for the last corner minor `D_{n-1}(S)` when `k + 1 = n`. -/
theorem cornerMinor_sectionTupleMatrix_last (K : Type*) [Field K] {m n : ℕ} (hm : 0 < m)
    {k : Fin n} (hk : k.val + 1 = n) :
    cornerMinor (sectionTupleMatrix K m n ⟨0, hm⟩) k =
      MvPolynomial.X ⟨(⟨0, hm⟩, k, Fin.rev k), fun _ ↦ le_rfl⟩ := by
  rw [← minorM_rev_self, minorM_sectionTupleMatrix_eq_of_le K hm le_rfl]
  have hzero : n - 1 - k.val = 0 := by omega
  split_ifs with h
  · omega
  · rw [hzero, pow_zero, one_mul, one_mul]

/-- Up to a sign, the corner minor `D_k(S)` equals the product of the anti-diagonal coordinates
`s_{j, j'}` for `k ≤ j < n`. -/
theorem cornerMinor_sectionTupleMatrix_eq (K : Type*) [Field K] {m n : ℕ} (hm : 0 < m)
    (k : Fin n) :
    ∃ ε : ℤˣ,
      cornerMinor (sectionTupleMatrix K m n ⟨0, hm⟩) k =
        (ε : TupleSectionPoly K m n) *
          ∏ r : Fin (n - k.val),
            MvPolynomial.X ⟨(⟨0, hm⟩, mRow k r, Fin.rev (mRow k r)), fun _ ↦ le_rfl⟩ := by
  induction hd : n - 1 - k.val generalizing k with
  | zero =>
    refine ⟨1, ?_⟩
    rw [cornerMinor_sectionTupleMatrix_last K hm (by omega), Units.val_one, Int.cast_one, one_mul]
    let e : Fin 1 ≃ Fin (n - k.val) := finCongr (by omega)
    rw [← Equiv.prod_comp e, Fin.prod_univ_one]
    have hrow : mRow k (e 0) = k := Fin.ext (by simp [e, mRow_apply])
    simp only [hrow]
  | succ d ih =>
    have hk : k.val + 1 < n := by omega
    obtain ⟨ε', hε'⟩ := ih ⟨k.val + 1, hk⟩ (by simp; omega)
    refine ⟨(-1 : ℤˣ) ^ (n - 1 - k.val) * ε', ?_⟩
    rw [cornerMinor_sectionTupleMatrix_succ K hm hk, hε']
    let e : Fin ((n - (k.val + 1)) + 1) ≃ Fin (n - k.val) := finCongr (by omega)
    rw [← Equiv.prod_comp e, Fin.prod_univ_succ]
    have hrow0 : mRow k (e 0) = k := Fin.ext (by simp [e, mRow_apply])
    have hrow_succ : ∀ r : Fin (n - (k.val + 1)),
        mRow k (e r.succ) = mRow ⟨k.val + 1, hk⟩ r := by
      intro r
      apply Fin.ext
      simp only [mRow_apply, e, finCongr_apply, Fin.val_cast, Fin.val_succ]
      omega
    simp only [hrow0, hrow_succ, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg,
      Units.val_one, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
    ring

/-- Every corner minor `D_k(S)` on the anti-triangular section is nonzero. -/
theorem cornerMinor_sectionTupleMatrix_ne_zero (K : Type*) [Field K] {m n : ℕ} (hm : 0 < m)
    (k : Fin n) :
    cornerMinor (sectionTupleMatrix K m n ⟨0, hm⟩) k ≠ 0 := by
  induction hd : n - 1 - k.val generalizing k with
  | zero =>
    rw [cornerMinor_sectionTupleMatrix_last K hm (by omega)]
    exact MvPolynomial.X_ne_zero _
  | succ d ih =>
    have hk : k.val + 1 < n := by omega
    rw [cornerMinor_sectionTupleMatrix_succ K hm hk]
    exact mul_ne_zero
      (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (MvPolynomial.X_ne_zero _))
      (ih ⟨k.val + 1, hk⟩ (by simp; omega))

/-- The image of every corner minor `D_k(S)` in `K(S_H)` is nonzero. -/
theorem toTupleSectionRat_cornerMinor_sectionTupleMatrix_ne_zero (K : Type*) [Field K]
    {m n : ℕ} (hm : 0 < m) (k : Fin n) :
    toTupleSectionRat K m n (cornerMinor (sectionTupleMatrix K m n ⟨0, hm⟩) k) ≠ 0 :=
  fun h0 ↦ cornerMinor_sectionTupleMatrix_ne_zero K hm k
    (toTupleSectionRat_injective K m n (h0.trans (map_zero _).symm))

/-- On the anti-triangular section, `N_{jk}(S) = 0` whenever `j < k`. -/
theorem minorN_sectionTupleMatrix_eq_zero (K : Type*) [Field K] {m n : ℕ} (hm : 0 < m)
    {j k : Fin n} (hjk : j < k) :
    minorN (sectionTupleMatrix K m n ⟨0, hm⟩) j k = 0 := by
  rw [minorN_def]
  apply Matrix.det_eq_zero_of_row_eq_zero ⟨0, by omega⟩
  intro b
  simp only [Matrix.submatrix_apply, nRow_apply, ↓reduceIte, nCol_apply]
  refine sectionTupleMatrix_zero_eq_zero K hm ?_
  change b.val < (Fin.rev j).val
  rw [Fin.val_rev]
  have hj : j.val < k.val := hjk
  omega

/-- On the anti-triangular section, `M_{ik}(S) = (-1)^(n - 1 - i) D_{i+1}(S) s_{ik}` for
`Fin.rev i < k`. -/
theorem minorM_sectionTupleMatrix_eq (K : Type*) [Field K] {m n : ℕ} (hm : 0 < m)
    {i k : Fin n} (hik : Fin.rev i < k) :
    minorM (sectionTupleMatrix K m n ⟨0, hm⟩) i k =
      (-1 : TupleSectionPoly K m n) ^ (n - 1 - i.val) *
        (if h : i.val + 1 < n then cornerMinor (sectionTupleMatrix K m n ⟨0, hm⟩) ⟨i.val + 1, h⟩
          else 1) *
        MvPolynomial.X ⟨(⟨0, hm⟩, i, k), fun _ ↦ le_of_lt hik⟩ :=
  minorM_sectionTupleMatrix_eq_of_le K hm (le_of_lt hik)

/-- On the anti-triangular section, `P_{ik}(S) = (-1)^(n - 1 - i) D_{i+1}(S) D_k(S) s_{ik}` for
`Fin.rev i < k`. -/
theorem invPolyP₁_sectionTupleMatrix_eq (K : Type*) [Field K] {m n : ℕ} (hm : 0 < m)
    {i k : Fin n} (hik : Fin.rev i < k) :
    invPolyP₁ (sectionTupleMatrix K m n ⟨0, hm⟩) i k =
      (-1 : TupleSectionPoly K m n) ^ (n - 1 - i.val) *
        (if h : i.val + 1 < n then cornerMinor (sectionTupleMatrix K m n ⟨0, hm⟩) ⟨i.val + 1, h⟩
          else 1) *
        cornerMinor (sectionTupleMatrix K m n ⟨0, hm⟩) k *
        MvPolynomial.X ⟨(⟨0, hm⟩, i, k), fun _ ↦ le_of_lt hik⟩ := by
  rw [invPolyP₁_def, invPolyP_def, Finset.sum_eq_single k]
  · rw [minorN_self, minorM_sectionTupleMatrix_eq K hm hik]; ring
  · intro j hj hjk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rw [minorN_sectionTupleMatrix_eq_zero K hm (lt_of_le_of_ne hj.2 hjk), mul_zero]
  · intro hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact absurd ⟨le_of_lt hik, le_rfl⟩ hk

/-! ## Free Generation of `K(S)` over `K` -/

/-- The subfield `Pc₀` of `K(S)` generated over `K` by the anti-diagonal coordinates
`{s_{k, k'} : k : Fin n}`. -/
noncomputable def antiDiagSubfield (K : Type*) [Field K] (n : ℕ) :
    IntermediateField K (TupleSectionRat K 1 n) :=
  IntermediateField.adjoin K
    (Set.range fun k : Fin n ↦
      toTupleSectionRat K 1 n (MvPolynomial.X ⟨(0, k, Fin.rev k), fun _ ↦ le_rfl⟩))

lemma antiDiagSubfield_def (K : Type*) [Field K] (n : ℕ) :
    antiDiagSubfield K n =
      IntermediateField.adjoin K
        (Set.range fun k : Fin n ↦
          toTupleSectionRat K 1 n (MvPolynomial.X ⟨(0, k, Fin.rev k), fun _ ↦ le_rfl⟩)) := by
  unfold antiDiagSubfield; rfl

/-- The restricted single-matrix generating family `{π(P_{ik}(X))} ⊔ {π(D_k(X))}` in `K(S)`. -/
noncomputable def piSingleGenerators (K : Type*) [Field K] (n : ℕ) :
    SingleGenIdx n → TupleSectionRat K 1 n
  | Sum.inl p =>
    toTupleSectionRat K 1 n (piSectionAlgHom K 1 n (invPolyP₁ (genericMatrix K 1 n 0) p.1.1 p.1.2))
  | Sum.inr k =>
    toTupleSectionRat K 1 n (piSectionAlgHom K 1 n (cornerMinor (genericMatrix K 1 n 0) k))

@[simp]
lemma piSingleGenerators_inl (K : Type*) [Field K] (n : ℕ) (p : AntiStrictLowerIdx n) :
    piSingleGenerators K n (Sum.inl p) =
      toTupleSectionRat K 1 n
        (piSectionAlgHom K 1 n (invPolyP₁ (genericMatrix K 1 n 0) p.1.1 p.1.2)) := by
  unfold piSingleGenerators; rfl

@[simp]
lemma piSingleGenerators_inr (K : Type*) [Field K] (n : ℕ) (k : Fin n) :
    piSingleGenerators K n (Sum.inr k) =
      toTupleSectionRat K 1 n
        (piSectionAlgHom K 1 n (cornerMinor (genericMatrix K 1 n 0) k)) := by
  unfold piSingleGenerators; rfl

private def tupleSectionIdxEquiv (n : ℕ) :
    Fin n ⊕ AntiStrictLowerIdx n ≃ TupleSectionIdx 1 n where
  toFun
    | Sum.inl k => ⟨(0, k, Fin.rev k), fun _ ↦ le_rfl⟩
    | Sum.inr ⟨(i, k), hik⟩ => ⟨(0, i, k), fun _ ↦ le_of_lt hik⟩
  invFun := fun ⟨(l, i, k), h⟩ ↦
    if heq : Fin.rev i = k then Sum.inl i
    else Sum.inr ⟨(i, k), lt_of_le_of_ne (h (Fin.val_eq_zero l)) heq⟩
  left_inv x := by
    rcases x with k | ⟨⟨i, k⟩, hik⟩
    · simp
    · simp [ne_of_lt hik]
  right_inv x := by
    rcases x with ⟨⟨l, i, k⟩, h⟩
    have hl : l = 0 := Subsingleton.elim l 0
    subst hl
    by_cases heq : Fin.rev i = k
    · subst heq; simp
    · simp [heq]

private noncomputable def antiDiagVar (K : Type*) [Field K] (n : ℕ) (k : Fin n) :
    TupleSectionRat K 1 n :=
  toTupleSectionRat K 1 n (MvPolynomial.X ⟨(0, k, Fin.rev k), fun _ ↦ le_rfl⟩)

private noncomputable def strictLowerVar (K : Type*) [Field K] (n : ℕ)
    (p : AntiStrictLowerIdx n) : TupleSectionRat K 1 n :=
  toTupleSectionRat K 1 n (MvPolynomial.X ⟨(0, p.1.1, p.1.2), fun _ ↦ le_of_lt p.2⟩)

private lemma antiDiagVar_mem_antiDiagSubfield (K : Type*) [Field K] (n : ℕ) (k : Fin n) :
    antiDiagVar K n k ∈ antiDiagSubfield K n := by
  rw [antiDiagSubfield_def]
  exact IntermediateField.subset_adjoin K _ ⟨k, rfl⟩

/-- Every corner minor `D_k(S)` lies in the anti-diagonal subfield `Pc₀`. -/
lemma cornerMinor_sectionTupleMatrix_mem_antiDiagSubfield (K : Type*) [Field K] (n : ℕ)
    (k : Fin n) :
    toTupleSectionRat K 1 n (cornerMinor (sectionTupleMatrix K 1 n 0) k) ∈
      antiDiagSubfield K n := by
  induction hd : n - 1 - k.val generalizing k with
  | zero =>
    have h0 : (0 : Fin 1) = ⟨0, Nat.zero_lt_one⟩ := rfl
    rw [h0, cornerMinor_sectionTupleMatrix_last K Nat.zero_lt_one (by omega)]
    exact antiDiagVar_mem_antiDiagSubfield K n k
  | succ d ih =>
    have hk : k.val + 1 < n := by omega
    have h0 : (0 : Fin 1) = ⟨0, Nat.zero_lt_one⟩ := rfl
    rw [h0, cornerMinor_sectionTupleMatrix_succ K Nat.zero_lt_one hk,
      map_mul, map_mul, map_pow, map_neg, map_one]
    exact mul_mem
      (mul_mem (pow_mem (neg_mem (one_mem _)) _) (antiDiagVar_mem_antiDiagSubfield K n k))
      (ih ⟨k.val + 1, hk⟩ (by simp; omega))

private lemma sumElim_var_isFreeGeneratingFamily (K : Type*) [Field K] (n : ℕ) :
    Algebra.IsFreeGeneratingFamily K (Sum.elim (antiDiagVar K n) (strictLowerVar K n)) := by
  have heq : Sum.elim (antiDiagVar K n) (strictLowerVar K n) =
      (fun i : TupleSectionIdx 1 n ↦
        algebraMap (TupleSectionPoly K 1 n) (TupleSectionRat K 1 n) (MvPolynomial.X i)) ∘
        tupleSectionIdxEquiv n := by
    ext x
    rcases x with k | ⟨⟨i, k⟩, hik⟩ <;>
      simp [antiDiagVar, strictLowerVar, tupleSectionIdxEquiv, toTupleSectionRat_def]
  rw [heq]
  exact (Algebra.isFreeGeneratingFamily_equiv (tupleSectionIdxEquiv n)).mpr
    (isFreeGeneratingFamily_fractionRing_X K (TupleSectionIdx 1 n))

private lemma algebraicIndependent_inr_over_adjoin_inl
    {K F κ ι : Type*} [Field K] [Field F] [Algebra K F]
    {g : κ → F} {h : ι → F}
    (hind : AlgebraicIndependent K (Sum.elim g h)) :
    AlgebraicIndependent (IntermediateField.adjoin K (Set.range g)) h := by
  classical
  set E := IntermediateField.adjoin K (Set.range g)
  let gE : κ → E := fun k ↦ ⟨g k, IntermediateField.subset_adjoin K _ ⟨k, rfl⟩⟩
  let φ : MvPolynomial κ K →ₐ[K] E := MvPolynomial.aeval gE
  have hmem_range : ∀ x : F, x ∈ Algebra.adjoin K (Set.range g) →
      ∃ p : MvPolynomial κ K, (φ p : F) = x := by
    intro x hx
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨k, rfl⟩; exact ⟨MvPolynomial.X k, by simp [φ, gE]⟩
    · intro c; exact ⟨MvPolynomial.C c, by simp [φ]⟩
    · rintro _ _ _ _ ⟨p, hp⟩ ⟨q, hq⟩; exact ⟨p + q, by simp [map_add, hp, hq]⟩
    · rintro _ _ _ _ ⟨p, hp⟩ ⟨q, hq⟩; exact ⟨p * q, by simp [map_mul, hp, hq]⟩
  have hfrac : ∀ x : E, ∃ r s : MvPolynomial κ K, φ s ≠ 0 ∧ φ s * x = φ r := by
    intro x
    by_cases hx0 : x = 0
    · exact ⟨0, 1, by rw [map_one]; exact one_ne_zero, by rw [hx0, map_zero, mul_zero]⟩
    · obtain ⟨a, ha, b, hb, hab⟩ := IntermediateField.mem_adjoin_iff_div.mp x.2
      obtain ⟨r, hr⟩ := hmem_range a ha
      obtain ⟨s, hs⟩ := hmem_range b hb
      have hb0 : b ≠ 0 := fun hb0 ↦ hx0 (Subtype.ext (by rw [hab, hb0, div_zero]; rfl))
      have hs0 : φ s ≠ 0 := fun h0 ↦ hb0 (hs.symm.trans (congrArg Subtype.val h0))
      refine ⟨r, s, hs0, Subtype.ext ?_⟩
      change (φ s : F) * x.1 = (φ r : F)
      rw [hs, hr, hab, mul_div_cancel₀ a hb0]
  rw [algebraicIndependent_iff]
  intro P hP
  choose r s hs_ne hs_eq using fun m : ι →₀ ℕ ↦ hfrac (P.coeff m)
  set D : E := ∏ m ∈ P.support, φ (s m)
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m _ ↦ hs_ne m
  let q : (ι →₀ ℕ) → MvPolynomial κ K := fun m ↦ r m * ∏ m' ∈ P.support.erase m, s m'
  let Q : MvPolynomial ι (MvPolynomial κ K) := ∑ m ∈ P.support, MvPolynomial.monomial m (q m)
  have hmapQ : MvPolynomial.map (φ : MvPolynomial κ K →+* E) Q = MvPolynomial.C D * P := by
    apply MvPolynomial.ext
    intro m
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul]
    simp only [Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases hm : m ∈ P.support
    · rw [Finset.sum_eq_single m]
      · simp only [↓reduceIte]
        change φ (q m) = D * P.coeff m
        simp only [q, map_mul, map_prod]
        have hD_eq : D = φ (s m) * ∏ m' ∈ P.support.erase m, φ (s m') :=
          (Finset.mul_prod_erase P.support (fun m' ↦ φ (s m')) hm).symm
        rw [hD_eq, mul_assoc, mul_comm (∏ m' ∈ P.support.erase m, φ (s m')), ← mul_assoc,
          hs_eq m, mul_comm]
      · intro m' _ hne
        simp [hne]
      · intro hm'
        exact absurd hm hm'
    · rw [Finset.sum_eq_zero, map_zero, MvPolynomial.notMem_support_iff.mp hm, mul_zero]
      intro m' hm'
      have hne : m' ≠ m := fun hEq ↦ hm (hEq ▸ hm')
      simp [hne]
  have heval_sum : ∀ R : MvPolynomial ι (MvPolynomial κ K),
      MvPolynomial.aeval (Sum.elim g h)
        (MvPolynomial.rename (Equiv.sumComm ι κ) ((MvPolynomial.sumRingEquiv K ι κ).symm R)) =
      MvPolynomial.aeval h (MvPolynomial.map (φ : MvPolynomial κ K →+* E) R) := by
    intro R
    induction R using MvPolynomial.induction_on with
    | C f =>
      have hsymm : (MvPolynomial.sumRingEquiv K ι κ).symm (MvPolynomial.C f) =
          MvPolynomial.rename (Sum.inr : κ → ι ⊕ κ) f := by
        apply (MvPolynomial.sumRingEquiv K ι κ).injective
        simp only [RingEquiv.apply_symm_apply]
        induction f using MvPolynomial.induction_on with
        | C c => simp [MvPolynomial.sumRingEquiv_C]
        | add f₁ f₂ hf₁ hf₂ => simp [map_add, hf₁, hf₂]
        | mul_X f k hf =>
          simp only [map_mul, MvPolynomial.rename_X, MvPolynomial.sumRingEquiv_X_inr]
          rw [← hf]
      have hcomp : (⇑(Equiv.sumComm ι κ) ∘ (Sum.inr : κ → ι ⊕ κ)) = Sum.inl := funext fun _ ↦ rfl
      have hcomp2 : (Sum.elim g h ∘ Sum.inl) = algebraMap E F ∘ gE := funext fun _ ↦ rfl
      rw [hsymm, MvPolynomial.rename_rename, hcomp, MvPolynomial.aeval_rename,
        MvPolynomial.map_C, MvPolynomial.aeval_C, hcomp2, MvPolynomial.aeval_algebraMap_apply]
      rfl
    | add R₁ R₂ hR₁ hR₂ => simp only [map_add, hR₁, hR₂]
    | mul_X R i hR =>
      have hswap : Equiv.sumComm ι κ (Sum.inl i) = Sum.inr i := rfl
      rw [map_mul, MvPolynomial.sumRingEquiv_symm_X, map_mul, MvPolynomial.rename_X, hswap,
        map_mul, MvPolynomial.aeval_X, Sum.elim_inr,
        map_mul, MvPolynomial.map_X, map_mul, MvPolynomial.aeval_X, hR]
  have hQ_eval : MvPolynomial.aeval (Sum.elim g h)
      (MvPolynomial.rename (Equiv.sumComm ι κ) ((MvPolynomial.sumRingEquiv K ι κ).symm Q)) = 0 := by
    rw [heval_sum, hmapQ, map_mul, hP, mul_zero]
  have hQ0 : Q = 0 := by
    apply (MvPolynomial.sumRingEquiv K ι κ).symm.injective
    apply MvPolynomial.rename_injective (Equiv.sumComm ι κ) (Equiv.sumComm ι κ).injective
    rw [algebraicIndependent_iff.mp hind _ hQ_eval, map_zero, map_zero]
  have hDP0 : MvPolynomial.C D * P = 0 := by rw [← hmapQ, hQ0, map_zero]
  have hP0 := congrArg (fun p : MvPolynomial ι E ↦ MvPolynomial.C D⁻¹ * p) hDP0
  simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hD_ne, map_one, one_mul, mul_zero] at hP0
  exact hP0

private lemma strictLowerVar_isFreeGeneratingFamily (K : Type*) [Field K] (n : ℕ) :
    Algebra.IsFreeGeneratingFamily (antiDiagSubfield K n) (strictLowerVar K n) := by
  have hfree := sumElim_var_isFreeGeneratingFamily K n
  rw [Algebra.isFreeGeneratingFamily_iff] at hfree ⊢
  refine ⟨?_, ?_⟩
  · rw [antiDiagSubfield_def]
    exact algebraicIndependent_inr_over_adjoin_inl hfree.1
  · rw [← top_le_iff]
    set A := IntermediateField.adjoin (antiDiagSubfield K n) (Set.range (strictLowerVar K n))
    have hL : IntermediateField.adjoin K
        (Set.range (Sum.elim (antiDiagVar K n) (strictLowerVar K n))) ≤ A.restrictScalars K := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨k | p, rfl⟩
      · exact IntermediateField.algebraMap_mem A
          ⟨antiDiagVar K n k, antiDiagVar_mem_antiDiagSubfield K n k⟩
      · exact IntermediateField.subset_adjoin (antiDiagSubfield K n) _ ⟨p, rfl⟩
    intro x _
    exact hL (hfree.2 ▸ trivial)

private noncomputable def antiDiagVarInE (K : Type*) [Field K] (n : ℕ) (k : Fin n) :
    antiDiagSubfield K n :=
  ⟨antiDiagVar K n k, antiDiagVar_mem_antiDiagSubfield K n k⟩

private noncomputable def cornerMinorInE (K : Type*) [Field K] (n : ℕ) (k : Fin n) :
    antiDiagSubfield K n :=
  ⟨toTupleSectionRat K 1 n (cornerMinor (sectionTupleMatrix K 1 n 0) k),
    cornerMinor_sectionTupleMatrix_mem_antiDiagSubfield K n k⟩

private lemma antiDiagVarInE_isFreeGeneratingFamily (K : Type*) [Field K] (n : ℕ) :
    Algebra.IsFreeGeneratingFamily K (antiDiagVarInE K n) := by
  have hfree := sumElim_var_isFreeGeneratingFamily K n
  rw [Algebra.isFreeGeneratingFamily_iff] at hfree ⊢
  refine ⟨?_, ?_⟩
  · have hinl : AlgebraicIndependent K (antiDiagVar K n) :=
      hfree.1.comp Sum.inl Sum.inl_injective
    rw [algebraicIndependent_iff]
    intro p hp
    apply algebraicIndependent_iff.mp hinl
    have haeval : MvPolynomial.aeval (antiDiagVar K n) =
        (antiDiagSubfield K n).val.comp (MvPolynomial.aeval (antiDiagVarInE K n)) := by
      ext k; simp [antiDiagVarInE]
    rw [haeval, AlgHom.comp_apply, hp, map_zero]
  · rw [← top_le_iff]
    intro x _
    have hmap : (IntermediateField.adjoin K (Set.range (antiDiagVarInE K n))).map
        (antiDiagSubfield K n).val = antiDiagSubfield K n := by
      rw [IntermediateField.adjoin_map, ← Set.range_comp]
      conv_rhs => rw [antiDiagSubfield_def]
      rfl
    have hx : (x : TupleSectionRat K 1 n) ∈
        (IntermediateField.adjoin K (Set.range (antiDiagVarInE K n))).map
          (antiDiagSubfield K n).val := hmap.symm ▸ x.2
    rw [IntermediateField.mem_map] at hx
    rcases hx with ⟨y, hy, hyx⟩
    exact Subtype.ext hyx ▸ hy

private lemma cornerMinorInE_mem_adjoin_ge (K : Type*) [Field K] (n : ℕ) (k : Fin n) :
    cornerMinorInE K n k ∈
      IntermediateField.adjoin K
        ((antiDiagVarInE K n ∘ OrderDual.ofDual) '' {b : (Fin n)ᵒᵈ | k ≤ OrderDual.ofDual b}) := by
  induction hd : n - 1 - k.val generalizing k with
  | zero =>
    have hval : cornerMinorInE K n k = antiDiagVarInE K n k := Subtype.ext <| by
      change toTupleSectionRat K 1 n (cornerMinor (sectionTupleMatrix K 1 n 0) k) =
        antiDiagVar K n k
      have h0 : (0 : Fin 1) = ⟨0, Nat.zero_lt_one⟩ := rfl
      rw [h0, cornerMinor_sectionTupleMatrix_last K Nat.zero_lt_one (by omega)]; rfl
    rw [hval]
    exact IntermediateField.subset_adjoin K _ ⟨OrderDual.toDual k, show k ≤ k from le_rfl, rfl⟩
  | succ d ih =>
    have hk : k.val + 1 < n := by omega
    have hval : cornerMinorInE K n k =
        (-1 : antiDiagSubfield K n) ^ (n - 1 - k.val) * antiDiagVarInE K n k *
          cornerMinorInE K n ⟨k.val + 1, hk⟩ := Subtype.ext <| by
      change toTupleSectionRat K 1 n (cornerMinor (sectionTupleMatrix K 1 n 0) k) =
        (-1 : TupleSectionRat K 1 n) ^ (n - 1 - k.val) * antiDiagVar K n k *
          toTupleSectionRat K 1 n (cornerMinor (sectionTupleMatrix K 1 n 0) ⟨k.val + 1, hk⟩)
      have h0 : (0 : Fin 1) = ⟨0, Nat.zero_lt_one⟩ := rfl
      rw [h0, cornerMinor_sectionTupleMatrix_succ K Nat.zero_lt_one hk,
        map_mul, map_mul, map_pow, map_neg, map_one]; rfl
    rw [hval]
    refine mul_mem (mul_mem (pow_mem (neg_mem (one_mem _)) _)
      (IntermediateField.subset_adjoin K _ ⟨OrderDual.toDual k, show k ≤ k from le_rfl, rfl⟩)) ?_
    refine IntermediateField.adjoin.mono K _ _ ?_ (ih ⟨k.val + 1, hk⟩ (by simp; omega))
    exact Set.image_mono fun b hb ↦ le_trans (Nat.le_succ k.val) hb

private lemma cornerMinorInE_isFreeGeneratingFamily (K : Type*) [Field K] (n : ℕ) :
    Algebra.IsFreeGeneratingFamily K (cornerMinorInE K n) := by
  let ξ : (Fin n)ᵒᵈ → antiDiagSubfield K n := antiDiagVarInE K n ∘ OrderDual.ofDual
  let η : (Fin n)ᵒᵈ → antiDiagSubfield K n := cornerMinorInE K n ∘ OrderDual.ofDual
  have hξ : Algebra.IsFreeGeneratingFamily K ξ :=
    (Algebra.isFreeGeneratingFamily_equiv (OrderDual.ofDual : (Fin n)ᵒᵈ ≃ Fin n)).mpr
      (antiDiagVarInE_isFreeGeneratingFamily K n)
  have htri : Algebra.IsTriangularTransform K ξ η := by
    rw [Algebra.isTriangularTransform_iff]
    intro a
    set k : Fin n := OrderDual.ofDual a
    by_cases hk : k.val + 1 < n
    · let φ : antiDiagSubfield K n :=
        (-1 : antiDiagSubfield K n) ^ (n - 1 - k.val) * cornerMinorInE K n ⟨k.val + 1, hk⟩
      have hset : {b : (Fin n)ᵒᵈ | (⟨k.val + 1, hk⟩ : Fin n) ≤ OrderDual.ofDual b} =
          {b : (Fin n)ᵒᵈ | b < a} := by
        ext b; change k.val + 1 ≤ (OrderDual.ofDual b).val ↔ k.val < (OrderDual.ofDual b).val; omega
      have hφ_mem : φ ∈ IntermediateField.adjoin K (ξ '' {b : (Fin n)ᵒᵈ | b < a}) := by
        refine mul_mem (pow_mem (neg_mem (one_mem _)) _) ?_
        rw [← hset]; exact cornerMinorInE_mem_adjoin_ge K n ⟨k.val + 1, hk⟩
      have hφ_ne : φ ≠ 0 := mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) fun h0 ↦
        toTupleSectionRat_cornerMinor_sectionTupleMatrix_ne_zero K Nat.zero_lt_one
          ⟨k.val + 1, hk⟩ (congrArg Subtype.val h0)
      refine ⟨φ, hφ_mem, 0, zero_mem _, hφ_ne, Subtype.ext ?_⟩
      change toTupleSectionRat K 1 n (cornerMinor (sectionTupleMatrix K 1 n 0) k) =
        ((-1 : TupleSectionRat K 1 n) ^ (n - 1 - k.val) *
          toTupleSectionRat K 1 n (cornerMinor (sectionTupleMatrix K 1 n 0) ⟨k.val + 1, hk⟩)) *
          antiDiagVar K n k + 0
      have h0 : (0 : Fin 1) = ⟨0, Nat.zero_lt_one⟩ := rfl
      rw [h0, cornerMinor_sectionTupleMatrix_succ K Nat.zero_lt_one hk,
        map_mul, map_mul, map_pow, map_neg, map_one, add_zero]
      dsimp [antiDiagVar]; ring
    · refine ⟨1, one_mem _, 0, zero_mem _, one_ne_zero, Subtype.ext ?_⟩
      change toTupleSectionRat K 1 n (cornerMinor (sectionTupleMatrix K 1 n 0) k) =
        1 * antiDiagVar K n k + 0
      have h0 : (0 : Fin 1) = ⟨0, Nat.zero_lt_one⟩ := rfl
      rw [h0, cornerMinor_sectionTupleMatrix_last K Nat.zero_lt_one (by omega), one_mul, add_zero]
      rfl
  exact (Algebra.isFreeGeneratingFamily_equiv (OrderDual.ofDual : (Fin n)ᵒᵈ ≃ Fin n)).mp
    (htri.isFreeGeneratingFamily hξ)

private abbrev AntiStrictLowerLex (n : ℕ) : Type :=
  {p : Fin n ×ₗ Fin n // Fin.rev (ofLex p).1 < (ofLex p).2}

private def antiStrictLowerLexEquiv (n : ℕ) :
    AntiStrictLowerLex n ≃ AntiStrictLowerIdx n where
  toFun p := ⟨ofLex p.1, p.2⟩
  invFun p := ⟨toLex p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma invPolyP₁_isFreeGeneratingFamily_over_antiDiagSubfield (K : Type*) [Field K] (n : ℕ) :
    Algebra.IsFreeGeneratingFamily (antiDiagSubfield K n)
      (fun p : AntiStrictLowerIdx n ↦
        toTupleSectionRat K 1 n (invPolyP₁ (sectionTupleMatrix K 1 n 0) p.1.1 p.1.2)) := by
  let e := antiStrictLowerLexEquiv n
  let ξ : AntiStrictLowerLex n → TupleSectionRat K 1 n := strictLowerVar K n ∘ e
  let η : AntiStrictLowerLex n → TupleSectionRat K 1 n :=
    (fun p : AntiStrictLowerIdx n ↦
      toTupleSectionRat K 1 n (invPolyP₁ (sectionTupleMatrix K 1 n 0) p.1.1 p.1.2)) ∘ e
  have hξ : Algebra.IsFreeGeneratingFamily (antiDiagSubfield K n) ξ :=
    (Algebra.isFreeGeneratingFamily_equiv e).mpr (strictLowerVar_isFreeGeneratingFamily K n)
  have htri : Algebra.IsTriangularTransform (antiDiagSubfield K n) ξ η := by
    rw [Algebra.isTriangularTransform_iff]
    intro a
    set p : AntiStrictLowerIdx n := e a
    set i : Fin n := p.1.1
    set k : Fin n := p.1.2
    have hik : Fin.rev i < k := p.2
    let φE : antiDiagSubfield K n :=
      (-1 : antiDiagSubfield K n) ^ (n - 1 - i.val) *
        (if h : i.val + 1 < n then cornerMinorInE K n ⟨i.val + 1, h⟩ else 1) *
        cornerMinorInE K n k
    have hcoe : (φE : TupleSectionRat K 1 n) =
        (-1 : TupleSectionRat K 1 n) ^ (n - 1 - i.val) *
          (if h : i.val + 1 < n then
            toTupleSectionRat K 1 n (cornerMinor (sectionTupleMatrix K 1 n 0) ⟨i.val + 1, h⟩)
            else 1) *
          toTupleSectionRat K 1 n (cornerMinor (sectionTupleMatrix K 1 n 0) k) := by
      simp only [φE, cornerMinorInE]
      split_ifs <;> rfl
    have hφ_ne : (φE : TupleSectionRat K 1 n) ≠ 0 := by
      rw [hcoe]
      refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) ?_)
        (toTupleSectionRat_cornerMinor_sectionTupleMatrix_ne_zero K Nat.zero_lt_one k)
      split_ifs with h
      · exact toTupleSectionRat_cornerMinor_sectionTupleMatrix_ne_zero K Nat.zero_lt_one _
      · exact one_ne_zero
    refine ⟨φE, IntermediateField.algebraMap_mem _ φE, 0, zero_mem _, hφ_ne, ?_⟩
    have h0 : (0 : Fin 1) = ⟨0, Nat.zero_lt_one⟩ := rfl
    change toTupleSectionRat K 1 n (invPolyP₁ (sectionTupleMatrix K 1 n 0) i k) =
      (φE : TupleSectionRat K 1 n) * strictLowerVar K n p + 0
    rw [h0, invPolyP₁_sectionTupleMatrix_eq K Nat.zero_lt_one hik,
      map_mul, map_mul, map_mul, map_pow, map_neg, map_one, add_zero, hcoe]
    split_ifs <;> simp [strictLowerVar, i, k, p]
  exact (Algebra.isFreeGeneratingFamily_equiv e).mp (htri.isFreeGeneratingFamily hξ)

/-- The restricted single-matrix generating family `{π(P_{ik}(X)) : i' < k} ⊔
{π(D_k(X)) : 1 ≤ k ≤ n}` freely generates the rational function field `K(S)` over `K`. -/
theorem piSingleGenerators_isFreeGeneratingFamily (K : Type*) [Field K] (n : ℕ) :
    Algebra.IsFreeGeneratingFamily K (piSingleGenerators K n) := by
  have hsum : Algebra.IsFreeGeneratingFamily K
      (Sum.elim (algebraMap (antiDiagSubfield K n) (TupleSectionRat K 1 n) ∘ cornerMinorInE K n)
        (fun p : AntiStrictLowerIdx n ↦
          toTupleSectionRat K 1 n (invPolyP₁ (sectionTupleMatrix K 1 n 0) p.1.1 p.1.2))) :=
    (cornerMinorInE_isFreeGeneratingFamily K n).sumElim_comp
      (invPolyP₁_isFreeGeneratingFamily_over_antiDiagSubfield K n)
  have heq : piSingleGenerators K n =
      Sum.elim (algebraMap (antiDiagSubfield K n) (TupleSectionRat K 1 n) ∘ cornerMinorInE K n)
        (fun p : AntiStrictLowerIdx n ↦
          toTupleSectionRat K 1 n (invPolyP₁ (sectionTupleMatrix K 1 n 0) p.1.1 p.1.2)) ∘
        Equiv.sumComm (AntiStrictLowerIdx n) (Fin n) := by
    ext x
    rcases x with p | k
    · simp only [piSingleGenerators_inl, Function.comp_apply, Equiv.sumComm_apply, Sum.swap_inl,
        Sum.elim_inr]
      rw [invPolyP₁_def, invPolyP₁_def]
      change toTupleSectionRat K 1 n ((piSectionAlgHom K 1 n).toRingHom
        (invPolyP (genericMatrix K 1 n 0) (genericMatrix K 1 n 0) p.1.1 p.1.2)) = _
      rw [ringHom_map_invPolyP, map_genericMatrix_eq_sectionTupleMatrix]
    · simp only [piSingleGenerators_inr, Function.comp_apply, Equiv.sumComm_apply, Sum.swap_inr,
        Sum.elim_inl, cornerMinorInE]
      change toTupleSectionRat K 1 n ((piSectionAlgHom K 1 n).toRingHom
        (cornerMinor (genericMatrix K 1 n 0) k)) = _
      rw [ringHom_map_cornerMinor, map_genericMatrix_eq_sectionTupleMatrix]
      rfl
  rw [heq]
  exact (Algebra.isFreeGeneratingFamily_equiv (Equiv.sumComm (AntiStrictLowerIdx n) (Fin n))).mpr
    hsum

end Papers.arxiv_2404_04944
