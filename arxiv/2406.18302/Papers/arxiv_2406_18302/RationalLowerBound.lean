module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tran Duc Anh, "Rank of the derivative of
   the projection to symmetrized polydisc", arXiv:2406.18302 (v1),
   https://arxiv.org/abs/2406.18302v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_18302.SortedJordanForm
public import PaperLib.LinearAlgebra.Matrix.CompanionRegular
public import Mathlib.FieldTheory.Minpoly.Basic

import PaperLib.LinearAlgebra.Charpoly.Cyclic
import PaperLib.LinearAlgebra.Charpoly.Minpoly
import PaperLib.LinearAlgebra.End.Cyclic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Data.Fin.Rev
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Rational Canonical Form, Companion-Block Perturbations, and Rank Lower Bound

Formalizes Section 2.4.2 (`rank(π'(B)) ≥ m`) of Tran Duc Anh, *Rank of the derivative of the
projection to symmetrized polydisc* (`arXiv:2406.18302v1`, lines 210–229):

1. **Companion-block splitting and full Rational Canonical Form**:
   `minpolyCompanionCoeffs`, `charpoly_kostantCompanion_minpolyCompanionCoeffs`,
   `exists_isSimilar_fromBlocks_kostantCompanion` (including the minimal-polynomial divisibility
   `minpoly ℂ A ∣ minpoly ℂ B`), `rationalFormMatrix`, and `exists_rational_canonical_form`,
   showing every `B : Matrix (Fin n) (Fin n) ℂ` is similar to a block-diagonal matrix
   `diag(C_1, ..., C_l)` of companion blocks of nondecreasing positive sizes with invariant-factor
   divisibility `charpoly(C_1) ∣ ... ∣ charpoly(C_l)` and `charpoly(C_l) = minpoly ℂ B`.
2. **Last-row perturbations and exact `σ_k` expansion**:
   `lastRowPerturb`, `blockPerturb`, `rationalPerturbMatrix`, their block-splitting equivalence
   (`rationalFormMatrix_eq_fromBlocks_reindex`, `rationalPerturbMatrix_eq_blockPerturb`), exact
   characteristic-polynomial and `sigmaCoeff` expansions (`charpoly_add_smul_blockPerturb`,
   `sigmaCoeff_add_smul_blockPerturb`, `sigmaCoeff_rationalFormMatrix_add_smul`), vanishing of
   coefficients below the pivot (`coeff_charpoly_mul_X_pow_eq_zero_of_lt`), unit pivot coefficient
   (`coeff_charpoly_mul_X_pow_sub_eq_one`), and the repaired tail-linear dependence formulas
   (`sigmaCoeff_add_smul_blockPerturb_eq_sum_ge`,
   `sigmaCoeff_rationalFormMatrix_add_smul_eq_sum_ge`).
3. **Echelon derivative vectors and rank lower bound**:
   `fderiv_symmetrizationMap_blockPerturb_single`, linear independence of the `m` directional
   derivative vectors (`linearIndependent_fderiv_symmetrizationMap_blockPerturb_single` and
   `linearIndependent_fderiv_symmetrizationMap_rationalPerturbMatrix_single`), and the rank lower
   bound `natDegree_minpoly_le_finrank_range_fderiv_symmetrizationMap` (`deg(minpoly ℂ B) ≤
   rank(π'(B))`).

## Main declarations

* `Papers.arxiv_2406_18302.minpolyCompanionCoeffs`,
  `Papers.arxiv_2406_18302.exists_isSimilar_fromBlocks_kostantCompanion`,
  `Papers.arxiv_2406_18302.rationalFormMatrix`,
  `Papers.arxiv_2406_18302.exists_rational_canonical_form`.
* `Papers.arxiv_2406_18302.lastRowPerturb`,
  `Papers.arxiv_2406_18302.blockPerturb`,
  `Papers.arxiv_2406_18302.rationalPerturbMatrix`,
  `Papers.arxiv_2406_18302.sigmaCoeff_add_smul_blockPerturb_eq_sum_ge`,
  `Papers.arxiv_2406_18302.sigmaCoeff_rationalFormMatrix_add_smul_eq_sum_ge`.
* `Papers.arxiv_2406_18302.linearIndependent_fderiv_symmetrizationMap_blockPerturb_single`,
  `Papers.arxiv_2406_18302.natDegree_minpoly_le_finrank_range_fderiv_symmetrizationMap`.

## Source correspondence

* Section 2.4.2 (`main.tex`, lines 214–219):
  `minpolyCompanionCoeffs`, `exists_isSimilar_fromBlocks_kostantCompanion`,
  `rationalFormMatrix`, `exists_rational_canonical_form`.
* Section 2.4.2 (`main.tex`, lines 220–226):
  `lastRowPerturb`, `blockPerturb`, `rationalPerturbMatrix`,
  `sigmaCoeff_add_smul_blockPerturb_eq_sum_ge`,
  `sigmaCoeff_rationalFormMatrix_add_smul_eq_sum_ge`,
  `coeff_charpoly_mul_X_pow_sub_eq_one`.
* Section 2.4.2 (`main.tex`, lines 226–229):
  `linearIndependent_fderiv_symmetrizationMap_blockPerturb_single`,
  `linearIndependent_fderiv_symmetrizationMap_rationalPerturbMatrix_single`,
  `natDegree_minpoly_le_finrank_range_fderiv_symmetrizationMap`.

## Formalization Notes

* Line 226: non-pivot variables among `h_m, ..., h_{m-k+2}` can carry zero coefficient in
  `σ_k(B + ζ H)`, whereas the pivot variable `h_{m-k+1}` always carries `(-1)^k ζ`
  (`sigmaCoeff_add_smul_blockPerturb_eq_sum_ge`,
  `sigmaCoeff_rationalFormMatrix_add_smul_eq_sum_ge`, and
  `coeff_charpoly_mul_X_pow_sub_eq_one`), which suffices for the upper-triangular echelon argument.
-/

public section

namespace Papers.arxiv_2406_18302

open scoped Matrix Matrix.Norms.Operator ContDiff Topology BigOperators

/-! ### 1. Companion-block splitting and full Rational Canonical Form -/

section CompanionSplitting

/-- The degree of `minpoly ℂ B` is at most `n` for every `B : Matrix (Fin n) (Fin n) ℂ`. -/
theorem natDegree_minpoly_le_dim {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) :
    (minpoly ℂ B).natDegree ≤ n := by
  have hdvd : minpoly ℂ B ∣ B.charpoly := minpoly.dvd ℂ B (Matrix.aeval_self_charpoly B)
  have hle := Polynomial.natDegree_le_of_dvd hdvd B.charpoly_monic.ne_zero
  simpa [B.charpoly_natDegree_eq_dim] using hle

/-- Reversed-order coefficient tuple of `minpoly ℂ B`, parameterized so that
`Matrix.kostantCompanion (minpolyCompanionCoeffs B)` has characteristic polynomial
`minpoly ℂ B`. -/
noncomputable def minpolyCompanionCoeffs {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) :
    Fin (minpoly ℂ B).natDegree → ℂ :=
  fun r ↦ (minpoly ℂ B).coeff ((minpoly ℂ B).natDegree - 1 - r.1)

/-- Definitional expansion of `minpolyCompanionCoeffs`. -/
theorem minpolyCompanionCoeffs_def {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) :
    minpolyCompanionCoeffs B =
      fun r ↦ (minpoly ℂ B).coeff ((minpoly ℂ B).natDegree - 1 - r.1) := by rfl

/-- Coordinate evaluation of `minpolyCompanionCoeffs B`. -/
@[simp]
theorem minpolyCompanionCoeffs_apply {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ)
    (r : Fin (minpoly ℂ B).natDegree) :
    minpolyCompanionCoeffs B r =
      (minpoly ℂ B).coeff ((minpoly ℂ B).natDegree - 1 - r.1) := by rfl

private lemma monic_eq_X_pow_add_sum_fin {P : Polynomial ℂ} (hP : P.Monic) :
    P = Polynomial.X ^ P.natDegree +
      ∑ j : Fin P.natDegree, Polynomial.C (P.coeff j.1) * Polynomial.X ^ j.1 := by
  ext k
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hkm : k = P.natDegree
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hkm h), hkm]
    have hsum0 : ∑ j : Fin P.natDegree, (if P.natDegree = j.1 then P.coeff j.1 else 0) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr (fun h ↦ by omega)
    rw [hsum0, add_zero]
    exact hP.leadingCoeff
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkm), zero_add]
    by_cases hlt : k < P.natDegree
    · rw [Finset.sum_eq_single ⟨k, hlt⟩]
      · simp
      · intro j _ hne
        exact ite_eq_right_iff.mpr fun h ↦ (hne (Fin.ext h.symm)).elim
      · intro hmem
        exact (hmem (Finset.mem_univ _)).elim
    · have hgt : P.natDegree < k :=
        Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm hkm)
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
      exact (Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr (fun h ↦ by omega)).symm

/-- The Kostant companion matrix of `minpolyCompanionCoeffs B` has characteristic polynomial
equal to `minpoly ℂ B`. -/
theorem charpoly_kostantCompanion_minpolyCompanionCoeffs {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℂ) :
    (Matrix.kostantCompanion (minpolyCompanionCoeffs B)).charpoly = minpoly ℂ B := by
  have hmon : (minpoly ℂ B).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral B)
  rw [Matrix.charpoly_kostantCompanion]
  conv_rhs => rw [monic_eq_X_pow_add_sum_fin hmon]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [minpolyCompanionCoeffs_apply, Fin.val_rev]
  have hj : (minpoly ℂ B).natDegree - 1 - ((minpoly ℂ B).natDegree - (j.1 + 1)) = j.1 := by
    have := j.isLt
    omega
  rw [hj]

/-- Every `m × m` Kostant companion matrix over `ℂ` is non-derogatory: its minimal polynomial has
degree `m`. -/
theorem natDegree_minpoly_kostantCompanion {m : ℕ} (c : Fin m → ℂ) :
    (minpoly ℂ (Matrix.kostantCompanion c)).natDegree = m := by
  let C := Matrix.kostantCompanion c
  let P := minpoly ℂ C
  have hmon : P.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral C)
  have hle : P.natDegree ≤ m := natDegree_minpoly_le_dim C
  refine le_antisymm hle ?_
  by_contra hlt'
  have hlt : P.natDegree < m := Nat.lt_of_not_ge hlt'
  have hP_sum : P = ∑ k : Fin m, Polynomial.C (P.coeff k.1) * Polynomial.X ^ k.1 := by
    ext d
    rw [Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_C_mul_X_pow]
    by_cases hdm : d < m
    · rw [Finset.sum_eq_single ⟨d, hdm⟩]
      · simp
      · intro k _ hne
        exact ite_eq_right_iff.mpr fun h ↦ (hne (Fin.ext h.symm)).elim
      · intro hmem
        exact (hmem (Finset.mem_univ _)).elim
    · have hgt : P.natDegree < d := hlt.trans_le (Nat.le_of_not_lt hdm)
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
      exact (Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr (fun h ↦ by omega)).symm
  have haeval0 : Polynomial.aeval C P = 0 := minpoly.aeval ℂ C
  have hsumC : ∑ k : Fin m, P.coeff k.1 • C ^ k.1 = 0 := by
    calc
      ∑ k : Fin m, P.coeff k.1 • C ^ k.1
        = ∑ k : Fin m, Polynomial.aeval C (Polynomial.C (P.coeff k.1) * Polynomial.X ^ k.1) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
              Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      _ = Polynomial.aeval C P := by rw [← map_sum, ← hP_sum]
      _ = 0 := haeval0
  let a : Fin m → ℂ := fun k ↦ P.coeff k.1
  have hcent : Matrix.centralizerKostantCompanionEquiv c a = 0 := by
    apply Subtype.ext
    rw [Matrix.centralizerKostantCompanionEquiv_apply_coe]
    exact hsumC
  have ha0 : a = 0 := (Matrix.centralizerKostantCompanionEquiv c).map_eq_zero_iff.mp hcent
  have hP0 : P = 0 := by
    rw [hP_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hk0 : P.coeff k.1 = 0 := congrFun ha0 k
    rw [hk0, map_zero, zero_mul]
  exact hmon.ne_zero hP0

private lemma isCyclicEnd_mulVecLin_kostantCompanion {m : ℕ} (c : Fin m → ℂ) :
    Module.End.IsCyclicEnd (Matrix.kostantCompanion c).mulVecLin := by
  rw [Module.End.isCyclicEnd_iff_natDegree_minpoly_eq_finrank, Module.finrank_fin_fun]
  have hmin : minpoly ℂ (Matrix.kostantCompanion c).mulVecLin =
      minpoly ℂ (Matrix.kostantCompanion c) :=
    Matrix.minpoly_toLin' (Matrix.kostantCompanion c)
  rw [hmin]
  exact natDegree_minpoly_kostantCompanion c

private lemma isSimilar_fromBlocks {m₁ m₂ : ℕ}
    {A₁ A₂ : Matrix (Fin m₁) (Fin m₁) ℂ} {D₁ D₂ : Matrix (Fin m₂) (Fin m₂) ℂ}
    (hA : A₁.IsSimilar A₂) (hD : D₁.IsSimilar D₂) :
    (Matrix.fromBlocks A₁ 0 0 D₁).IsSimilar (Matrix.fromBlocks A₂ 0 0 D₂) := by
  obtain ⟨PA, rfl⟩ := Matrix.isSimilar_iff.mp hA
  obtain ⟨PD, rfl⟩ := Matrix.isSimilar_iff.mp hD
  let Q : (Matrix (Fin m₁ ⊕ Fin m₂) (Fin m₁ ⊕ Fin m₂) ℂ)ˣ :=
    { val := Matrix.fromBlocks PA.val 0 0 PD.val
      inv := Matrix.fromBlocks PA.inv 0 0 PD.inv
      val_inv := by
        rw [Matrix.fromBlocks_multiply]
        simp [Matrix.fromBlocks_one]
      inv_val := by
        rw [Matrix.fromBlocks_multiply]
        simp [Matrix.fromBlocks_one] }
  refine Matrix.isSimilar_iff.mpr ⟨Q, ?_⟩
  change Matrix.fromBlocks PA.val 0 0 PD.val * Matrix.fromBlocks A₁ 0 0 D₁ *
      Matrix.fromBlocks PA.inv 0 0 PD.inv = _
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp

private lemma isSimilar_fromBlocks_right {m₁ m₂ : ℕ} (A : Matrix (Fin m₁) (Fin m₁) ℂ)
    {D₁ D₂ : Matrix (Fin m₂) (Fin m₂) ℂ} (hD : D₁.IsSimilar D₂) :
    (Matrix.fromBlocks A 0 0 D₁).IsSimilar (Matrix.fromBlocks A 0 0 D₂) :=
  isSimilar_fromBlocks (.refl A) hD

private lemma isSimilar_reindex_congr {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (e : ι₁ ≃ ι₂) {M₁ M₂ : Matrix ι₁ ι₁ ℂ}
    (h : M₁.IsSimilar M₂) :
    (M₁.reindex e e).IsSimilar (M₂.reindex e e) := by
  obtain ⟨P, rfl⟩ := Matrix.isSimilar_iff.mp h
  let φ := Matrix.reindexAlgEquiv ℂ ℂ e
  let Q : (Matrix ι₂ ι₂ ℂ)ˣ := Units.map φ.toRingHom.toMonoidHom P
  refine Matrix.isSimilar_iff.mpr ⟨Q, ?_⟩
  change φ P.val * φ M₁ * φ P.inv = φ (P.val * M₁ * P.inv)
  rw [← map_mul, ← map_mul]

private lemma sum_fin_split_last {s : ℕ} (hs : 0 < s) (f : Fin s → ℕ) :
    (∑ i : Fin (s - 1), f ⟨i.1, by omega⟩) +
        f ⟨s - 1, Nat.sub_lt hs zero_lt_one⟩ =
      ∑ i : Fin s, f i := by
  have hs_eq : (s - 1) + 1 = s := Nat.sub_add_cancel hs
  rw [← (finCongr hs_eq).sum_comp f, Fin.sum_univ_castSucc]
  congr 1

/-- **Companion-block splitting**:
every `B : Matrix (Fin n) (Fin n) ℂ` with `m = (minpoly ℂ B).natDegree` is similar to the
reindexed block-diagonal matrix `diag(A, kostantCompanion (minpolyCompanionCoeffs B))`, where
`A` has size `(n - m) × (n - m)` with `minpoly ℂ A ∣ minpoly ℂ B`, and
`kostantCompanion (minpolyCompanionCoeffs B)` has characteristic polynomial `minpoly ℂ B`. -/
theorem exists_isSimilar_fromBlocks_kostantCompanion {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) :
    let m := (minpoly ℂ B).natDegree
    let hm : m ≤ n := natDegree_minpoly_le_dim B
    let e : Fin (n - m) ⊕ Fin m ≃ Fin n :=
      finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hm))
    ∃ A : Matrix (Fin (n - m)) (Fin (n - m)) ℂ,
      minpoly ℂ A ∣ minpoly ℂ B ∧
      (Matrix.kostantCompanion (minpolyCompanionCoeffs B)).charpoly = minpoly ℂ B ∧
      B.IsSimilar
        ((Matrix.fromBlocks A 0 0
          (Matrix.kostantCompanion (minpolyCompanionCoeffs B))).reindex e e) := by
  intro m hm e
  obtain ⟨q, Λ, s, blk, hsum, hΛ_inj, hs_pos, _, hblk_mono, hsim⟩ :=
    exists_sorted_jordan_form B
  let uLast : ∀ p : Fin q, Fin (s p) := fun p ↦ ⟨s p - 1, Nat.sub_lt (hs_pos p) zero_lt_one⟩
  let blkRest : ∀ p : Fin q, Fin (s p - 1) → ℕ := fun p i ↦
    blk p ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)⟩
  let sTop : Fin q → ℕ := fun _ ↦ 1
  let blkTop : ∀ p : Fin q, Fin (sTop p) → ℕ := fun p _ ↦ blk p (uLast p)
  have hm_eq : m = ∑ p : Fin q, blk p (uLast p) :=
    natDegree_minpoly_eq_sum_maxBlock hΛ_inj hsum hs_pos hblk_mono hsim
  have hsumTop : ∑ p : Fin q, ∑ i : Fin (sTop p), blkTop p i = m := by
    simp [sTop, blkTop, hm_eq]
  have hsum_both :
      (∑ p : Fin q, ∑ i : Fin (s p - 1), blkRest p i) +
        (∑ p : Fin q, ∑ i : Fin (sTop p), blkTop p i) = n := by
    rw [← Finset.sum_add_distrib]
    have hper : ∀ p : Fin q,
        (∑ i : Fin (s p - 1), blkRest p i) + (∑ i : Fin (sTop p), blkTop p i) =
          ∑ i : Fin (s p), blk p i := by
      intro p
      simpa [sTop, blkTop, blkRest, uLast] using sum_fin_split_last (hs_pos p) (blk p)
    simp_rw [hper]
    exact hsum
  have hsumRest : ∑ p : Fin q, ∑ i : Fin (s p - 1), blkRest p i = n - m := by
    rw [hsumTop] at hsum_both
    omega
  let A : Matrix (Fin (n - m)) (Fin (n - m)) ℂ := groupedJordanMatrix Λ blkRest hsumRest
  let Jtop : Matrix (Fin m) (Fin m) ℂ := groupedJordanMatrix Λ blkTop hsumTop
  have hdvd_AB : minpoly ℂ A ∣ minpoly ℂ B := by
    rw [minpoly_eq_prod_X_sub_pow_maxBlock hΛ_inj hsum hs_pos hblk_mono hsim]
    refine minpoly_groupedJordanMatrix_dvd_prod Λ blkRest hsumRest (fun p ↦ blk p (uLast p)) ?_
    intro p i
    exact hblk_mono p (Fin.le_def.mpr (by dsimp only [uLast]; omega))
  refine ⟨A, hdvd_AB, charpoly_kostantCompanion_minpolyCompanionCoeffs B, ?_⟩
  let σAll : (Σ p : Fin q, Fin (∑ i : Fin (s p), blk p i)) ≃ Fin n :=
    finSigmaFinEquiv.trans (finCongr hsum)
  let σRest : (Σ p : Fin q, Fin (∑ i : Fin (s p - 1), blkRest p i)) ≃ Fin (n - m) :=
    finSigmaFinEquiv.trans (finCongr hsumRest)
  let σTop : (Σ p : Fin q, Fin (∑ i : Fin (sTop p), blkTop p i)) ≃ Fin m :=
    finSigmaFinEquiv.trans (finCongr hsumTop)
  let splitPair : ∀ p : Fin q, ((i : Fin (s p)) × Fin (blk p i)) → Fin (n - m) ⊕ Fin m :=
    fun p ⟨i, a⟩ ↦
      if hi : i.1 < s p - 1 then
        Sum.inl (σRest ⟨p, finSigmaFinEquiv ⟨⟨i.1, hi⟩, a⟩⟩)
      else
        have hu : i = uLast p := Fin.ext (by have := i.isLt; dsimp only [uLast]; omega)
        Sum.inr (σTop ⟨p, finSigmaFinEquiv ⟨0, Fin.cast (congrArg (blk p) hu) a⟩⟩)
  let unsplitRest :
      ∀ p : Fin q, ((i : Fin (s p - 1)) × Fin (blkRest p i)) →
        (p' : Fin q) × Fin (∑ i, blk p' i) :=
    fun p ⟨i, a⟩ ↦
      ⟨p, finSigmaFinEquiv ⟨⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)⟩, a⟩⟩
  let unsplitTop :
      ∀ p : Fin q, ((i : Fin (sTop p)) × Fin (blkTop p i)) →
        (p' : Fin q) × Fin (∑ i, blk p' i) :=
    fun p ⟨_, a⟩ ↦ ⟨p, finSigmaFinEquiv ⟨uLast p, a⟩⟩
  let unsplitRestSigma :
      ((p : Fin q) × Fin (∑ i, blkRest p i)) → (p : Fin q) × Fin (∑ i, blk p i) :=
    fun pb ↦ unsplitRest pb.1 (finSigmaFinEquiv.symm pb.2)
  let unsplitTopSigma :
      ((p : Fin q) × Fin (∑ i, blkTop p i)) → (p : Fin q) × Fin (∑ i, blk p i) :=
    fun pb ↦ unsplitTop pb.1 (finSigmaFinEquiv.symm pb.2)
  let invSplit : Fin (n - m) ⊕ Fin m → (p : Fin q) × Fin (∑ i, blk p i) := fun x ↦
    match x with
    | Sum.inl y => unsplitRestSigma (σRest.symm y)
    | Sum.inr z => unsplitTopSigma (σTop.symm z)
  let splitIdx :
      (Σ p : Fin q, Fin (∑ i : Fin (s p), blk p i)) ≃ (Fin (n - m) ⊕ Fin m) :=
    { toFun := fun x ↦ splitPair x.1 (finSigmaFinEquiv.symm x.2)
      invFun := invSplit
      left_inv := fun ⟨p, b⟩ ↦ by
        obtain ⟨⟨i, a⟩, rfl⟩ := finSigmaFinEquiv.surjective b
        change invSplit (splitPair p (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨i, a⟩))) =
          ⟨p, finSigmaFinEquiv ⟨i, a⟩⟩
        rw [finSigmaFinEquiv.symm_apply_apply]
        dsimp only [splitPair]
        split_ifs with hi
        · dsimp only [invSplit]; rw [σRest.symm_apply_apply]
          dsimp only [unsplitRestSigma]; rw [finSigmaFinEquiv.symm_apply_apply]
        · dsimp only [invSplit]; rw [σTop.symm_apply_apply]
          dsimp only [unsplitTopSigma]; rw [finSigmaFinEquiv.symm_apply_apply]
          dsimp only [unsplitTop]
          have hu : i = uLast p := Fin.ext (by have := i.isLt; dsimp only [uLast]; omega)
          subst hu; rfl
      right_inv := fun x ↦ by
        rcases x with y | z
        · obtain ⟨⟨p, b⟩, rfl⟩ := σRest.surjective y
          obtain ⟨⟨i, a⟩, rfl⟩ := finSigmaFinEquiv.surjective b
          dsimp only [invSplit]; rw [σRest.symm_apply_apply]
          dsimp only [unsplitRestSigma]; rw [finSigmaFinEquiv.symm_apply_apply]
          dsimp only [unsplitRest]; rw [finSigmaFinEquiv.symm_apply_apply]
          dsimp only [splitPair]
          split_ifs with hlt
          · rfl
          · exact (hlt i.isLt).elim
        · obtain ⟨⟨p, b⟩, rfl⟩ := σTop.surjective z
          obtain ⟨⟨i, a⟩, rfl⟩ := finSigmaFinEquiv.surjective b
          have hi0 : i = 0 := Fin.eq_zero i
          subst hi0
          dsimp only [invSplit]; rw [σTop.symm_apply_apply]
          dsimp only [unsplitTopSigma]; rw [finSigmaFinEquiv.symm_apply_apply]
          dsimp only [unsplitTop]; rw [finSigmaFinEquiv.symm_apply_apply]
          dsimp only [splitPair]
          have hnot : ¬ (uLast p).1 < s p - 1 := by dsimp only [uLast]; omega
          split_ifs; rfl }
  let eSplit : Fin (n - m) ⊕ Fin m ≃ Fin n := splitIdx.symm.trans σAll
  have hre_split :
      (Matrix.fromBlocks A 0 0 Jtop).reindex eSplit eSplit =
        groupedJordanMatrix Λ blk hsum := by
    ext x y
    obtain ⟨⟨p₁, b₁⟩, rfl⟩ := σAll.surjective x
    obtain ⟨⟨p₂, b₂⟩, rfl⟩ := σAll.surjective y
    obtain ⟨⟨i₁, a₁⟩, rfl⟩ := finSigmaFinEquiv.surjective b₁
    obtain ⟨⟨i₂, a₂⟩, rfl⟩ := finSigmaFinEquiv.surjective b₂
    rw [Matrix.reindex_apply, Matrix.submatrix_apply]
    have hx : eSplit.symm (σAll ⟨p₁, finSigmaFinEquiv ⟨i₁, a₁⟩⟩) =
        splitIdx ⟨p₁, finSigmaFinEquiv ⟨i₁, a₁⟩⟩ := by simp [eSplit]
    have hy : eSplit.symm (σAll ⟨p₂, finSigmaFinEquiv ⟨i₂, a₂⟩⟩) =
        splitIdx ⟨p₂, finSigmaFinEquiv ⟨i₂, a₂⟩⟩ := by simp [eSplit]
    rw [hx, hy]
    change Matrix.fromBlocks A 0 0 Jtop
        (splitPair p₁ (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨i₁, a₁⟩)))
        (splitPair p₂ (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨i₂, a₂⟩))) = _
    rw [finSigmaFinEquiv.symm_apply_apply, finSigmaFinEquiv.symm_apply_apply]
    dsimp only [splitPair]
    split_ifs with hi₁ hi₂ hi₂
    · rw [Matrix.fromBlocks_apply₁₁]
      by_cases hp : p₁ = p₂
      · subst hp
        dsimp only [A, σRest, σAll]
        rw [groupedJordanMatrix_apply_same, groupedJordanMatrix_apply_same]
        by_cases hi : i₁ = i₂
        · subst hi
          rw [bigJordanBlock_apply_same, bigJordanBlock_apply_same]
        · have hi' : (⟨i₁.1, hi₁⟩ : Fin (s p₁ - 1)) ≠ ⟨i₂.1, hi₂⟩ := fun h ↦
            hi (Fin.ext (congrArg (Fin.val : Fin (s p₁ - 1) → ℕ) h))
          rw [bigJordanBlock_apply_ne _ _ hi', bigJordanBlock_apply_ne _ _ hi]
      · dsimp only [A, σRest, σAll]
        rw [groupedJordanMatrix_apply_ne _ _ _ hp, groupedJordanMatrix_apply_ne _ _ _ hp]
    · rw [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      symm
      dsimp only [σAll]
      by_cases hp : p₁ = p₂
      · subst hp
        rw [groupedJordanMatrix_apply_same]
        have hi : i₁ ≠ i₂ := fun h ↦ hi₂ (h ▸ hi₁)
        exact bigJordanBlock_apply_ne _ _ hi a₁ a₂
      · exact groupedJordanMatrix_apply_ne _ _ _ hp _ _
    · rw [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      symm
      dsimp only [σAll]
      by_cases hp : p₁ = p₂
      · subst hp
        rw [groupedJordanMatrix_apply_same]
        have hi : i₁ ≠ i₂ := fun h ↦ hi₁ (h.symm ▸ hi₂)
        exact bigJordanBlock_apply_ne _ _ hi a₁ a₂
      · exact groupedJordanMatrix_apply_ne _ _ _ hp _ _
    · rw [Matrix.fromBlocks_apply₂₂]
      have hu₁ : i₁ = uLast p₁ := Fin.ext (by have := i₁.isLt; dsimp only [uLast]; omega)
      have hu₂ : i₂ = uLast p₂ := Fin.ext (by have := i₂.isLt; dsimp only [uLast]; omega)
      subst hu₁ hu₂
      by_cases hp : p₁ = p₂
      · subst hp
        dsimp only [Jtop, σTop, σAll]
        rw [groupedJordanMatrix_apply_same, groupedJordanMatrix_apply_same,
          bigJordanBlock_apply_same, bigJordanBlock_apply_same]
        rfl
      · dsimp only [Jtop, σTop, σAll]
        rw [groupedJordanMatrix_apply_ne _ _ _ hp, groupedJordanMatrix_apply_ne _ _ _ hp]
  have hsim_re :
      (groupedJordanMatrix Λ blk hsum).IsSimilar ((Matrix.fromBlocks A 0 0 Jtop).reindex e e) := by
    let ρ : Equiv.Perm (Fin n) := eSplit.symm.trans e
    have hρ : ((Matrix.fromBlocks A 0 0 Jtop).reindex eSplit eSplit).reindex ρ ρ =
        (Matrix.fromBlocks A 0 0 Jtop).reindex e e := by ext; simp [ρ]
    rw [← hre_split, ← hρ]
    exact Matrix.IsSimilar.reindex ρ _
  have hmin_top : minpoly ℂ Jtop = minpoly ℂ B := by
    have hsTop : ∀ p : Fin q, 0 < sTop p := fun _ ↦ zero_lt_one
    have hmonoTop : ∀ p : Fin q, Monotone (blkTop p) := fun _ i j _ ↦ by
      rw [Subsingleton.elim i j]
    rw [minpoly_eq_prod_X_sub_pow_maxBlock hΛ_inj hsumTop hsTop hmonoTop (.refl Jtop),
      minpoly_eq_prod_X_sub_pow_maxBlock hΛ_inj hsum hs_pos hblk_mono hsim]
  have hmin_lin : minpoly ℂ Jtop.mulVecLin = minpoly ℂ Jtop := Matrix.minpoly_toLin' Jtop
  have hdeg_Jtop : (minpoly ℂ Jtop.mulVecLin).natDegree = Module.finrank ℂ (Fin m → ℂ) := by
    rw [hmin_lin, hmin_top, Module.finrank_fin_fun]
  have hJtop_cyc : Module.End.IsCyclicEnd Jtop.mulVecLin :=
    Module.End.isCyclicEnd_iff_natDegree_minpoly_eq_finrank.mpr hdeg_Jtop
  have hJtop_cp : Jtop.mulVecLin.charpoly = minpoly ℂ B := by
    have hmin_eq_cp : minpoly ℂ Jtop.mulVecLin = Jtop.mulVecLin.charpoly :=
      Module.End.natDegree_minpoly_eq_finrank_iff_minpoly_eq_charpoly.mp hdeg_Jtop
    exact hmin_eq_cp.symm.trans (hmin_lin.trans hmin_top)
  let C := Matrix.kostantCompanion (minpolyCompanionCoeffs B)
  have hC_cyc : Module.End.IsCyclicEnd C.mulVecLin :=
    isCyclicEnd_mulVecLin_kostantCompanion (minpolyCompanionCoeffs B)
  have hC_cp : C.mulVecLin.charpoly = minpoly ℂ B :=
    (Matrix.charpoly_toLin' C).trans (charpoly_kostantCompanion_minpolyCompanionCoeffs B)
  have hsim_top : Jtop.IsSimilar C := by
    rw [Matrix.IsSimilar.linearEquiv_conj]
    exact (Module.End.exists_conj_eq_iff_charpoly_eq hJtop_cyc hC_cyc).mpr
      (hJtop_cp.trans hC_cp.symm)
  exact (hsim.trans hsim_re).trans
    (isSimilar_reindex_congr e (isSimilar_fromBlocks_right A hsim_top))

/-- Block-diagonal Rational Canonical Form matrix `diag(C_1, ..., C_l)` assembled from `l`
Kostant companion blocks of sizes `sz : Fin l → ℕ` with `∑ u, sz u = n`. -/
def rationalFormMatrix {l n : ℕ} (sz : Fin l → ℕ)
    (coeff : ∀ u : Fin l, Fin (sz u) → ℂ) (hsum : ∑ u, sz u = n) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.sigmaBlockDiag sz hsum (fun u ↦ Matrix.kostantCompanion (coeff u))

/-- Definitional expansion of `rationalFormMatrix`. -/
theorem rationalFormMatrix_def {l n : ℕ} (sz : Fin l → ℕ)
    (coeff : ∀ u : Fin l, Fin (sz u) → ℂ) (hsum : ∑ u, sz u = n) :
    rationalFormMatrix sz coeff hsum =
      Matrix.sigmaBlockDiag sz hsum (fun u ↦ Matrix.kostantCompanion (coeff u)) := by rfl

private lemma sigmaBlockDiag_eq_fromBlocks_reindex {l n n₁ m : ℕ} (hl : 0 < l)
    (sz : Fin l → ℕ) (hsum : ∑ u, sz u = n)
    (M : ∀ u : Fin l, Matrix (Fin (sz u)) (Fin (sz u)) ℂ)
    (h₁ : ∑ u : Fin (l - 1),
      sz ⟨u.1, Nat.lt_of_lt_of_le u.isLt (Nat.sub_le l 1)⟩ = n₁)
    (h₂ : sz ⟨l - 1, Nat.sub_lt hl zero_lt_one⟩ = m)
    (h₁₂ : n₁ + m = n) :
    let szInit : Fin (l - 1) → ℕ :=
      fun u ↦ sz ⟨u.1, Nat.lt_of_lt_of_le u.isLt (Nat.sub_le l 1)⟩
    let MInit : ∀ u : Fin (l - 1), Matrix (Fin (szInit u)) (Fin (szInit u)) ℂ :=
      fun u ↦ M ⟨u.1, Nat.lt_of_lt_of_le u.isLt (Nat.sub_le l 1)⟩
    let uLast : Fin l := ⟨l - 1, Nat.sub_lt hl zero_lt_one⟩
    let e : Fin n₁ ⊕ Fin m ≃ Fin n := finSumFinEquiv.trans (finCongr h₁₂)
    Matrix.sigmaBlockDiag sz hsum M =
      (Matrix.fromBlocks (Matrix.sigmaBlockDiag szInit h₁ MInit) 0 0
        ((M uLast).reindex (finCongr h₂) (finCongr h₂))).reindex e e := by
  intro szInit MInit uLast e
  let σ : ((u : Fin l) × Fin (sz u)) ≃ Fin n := finSigmaFinEquiv.trans (finCongr hsum)
  let σ₀ : ((u : Fin (l - 1)) × Fin (szInit u)) ≃ Fin n₁ :=
    finSigmaFinEquiv.trans (finCongr h₁)
  have he_init : ∀ (u₀ : Fin (l - 1)) (a : Fin (szInit u₀)),
      e.symm (σ ⟨⟨u₀.1, Nat.lt_of_lt_of_le u₀.isLt (Nat.sub_le l 1)⟩, a⟩) =
        Sum.inl (σ₀ ⟨u₀, a⟩) := by
    intro u₀ a
    apply e.injective; rw [e.apply_symm_apply]; apply Fin.ext
    dsimp only [σ, σ₀, e, Equiv.trans_apply]
    rw [finCongr_apply_coe, finCongr_apply_coe, finSumFinEquiv_apply_left, Fin.val_castAdd,
      finCongr_apply_coe, finSigmaFinEquiv_apply, finSigmaFinEquiv_apply]
    rfl
  have he_last : ∀ a : Fin (sz uLast),
      e.symm (σ ⟨uLast, a⟩) = Sum.inr (finCongr h₂ a) := by
    intro a
    apply e.injective; rw [e.apply_symm_apply]; apply Fin.ext
    dsimp only [σ, e, Equiv.trans_apply]
    rw [finCongr_apply_coe, finCongr_apply_coe, finSumFinEquiv_apply_right, Fin.val_natAdd,
      finCongr_apply_coe, finSigmaFinEquiv_apply]
    have hsum_init : ∑ k : Fin uLast.1, sz (Fin.castLE uLast.2.le k) = n₁ := h₁
    rw [hsum_init]
  ext x y
  obtain ⟨⟨⟨v₁, hv₁⟩, a₁⟩, rfl⟩ := σ.surjective x
  obtain ⟨⟨⟨v₂, hv₂⟩, a₂⟩, rfl⟩ := σ.surjective y
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  by_cases hu₁ : v₁ < l - 1
  · by_cases hu₂ : v₂ < l - 1
    · rw [he_init ⟨v₁, hu₁⟩ a₁, he_init ⟨v₂, hu₂⟩ a₂, Matrix.fromBlocks_apply₁₁]
      by_cases hv : v₁ = v₂
      · subst hv
        change Matrix.sigmaBlockDiag sz hsum M (Fin.cast hsum (finSigmaFinEquiv ⟨⟨v₁, hv₁⟩, a₁⟩))
            (Fin.cast hsum (finSigmaFinEquiv ⟨⟨v₁, hv₁⟩, a₂⟩)) =
          Matrix.sigmaBlockDiag szInit h₁ MInit (Fin.cast h₁ (finSigmaFinEquiv ⟨⟨v₁, hu₁⟩, a₁⟩))
            (Fin.cast h₁ (finSigmaFinEquiv ⟨⟨v₁, hu₁⟩, a₂⟩))
        rw [Matrix.sigmaBlockDiag_apply_same, Matrix.sigmaBlockDiag_apply_same]
      · have hne₁ : (⟨v₁, hv₁⟩ : Fin l) ≠ ⟨v₂, hv₂⟩ := fun h ↦ hv (congrArg Fin.val h)
        have hne₂ : (⟨v₁, hu₁⟩ : Fin (l - 1)) ≠ ⟨v₂, hu₂⟩ := fun h ↦ hv (congrArg Fin.val h)
        change Matrix.sigmaBlockDiag sz hsum M (Fin.cast hsum (finSigmaFinEquiv ⟨⟨v₁, hv₁⟩, a₁⟩))
            (Fin.cast hsum (finSigmaFinEquiv ⟨⟨v₂, hv₂⟩, a₂⟩)) =
          Matrix.sigmaBlockDiag szInit h₁ MInit (Fin.cast h₁ (finSigmaFinEquiv ⟨⟨v₁, hu₁⟩, a₁⟩))
            (Fin.cast h₁ (finSigmaFinEquiv ⟨⟨v₂, hu₂⟩, a₂⟩))
        rw [Matrix.sigmaBlockDiag_apply_ne sz hsum M hne₁,
          Matrix.sigmaBlockDiag_apply_ne szInit h₁ MInit hne₂]
    · have hv₂_eq : v₂ = l - 1 := by omega
      subst hv₂_eq
      rw [he_init ⟨v₁, hu₁⟩ a₁, he_last a₂, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      have hne : (⟨v₁, hv₁⟩ : Fin l) ≠ uLast := fun h ↦ hu₁.ne (congrArg Fin.val h)
      exact Matrix.sigmaBlockDiag_apply_ne sz hsum M hne a₁ a₂
  · have hv₁_eq : v₁ = l - 1 := by omega
    subst hv₁_eq
    by_cases hu₂ : v₂ < l - 1
    · rw [he_last a₁, he_init ⟨v₂, hu₂⟩ a₂, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      have hne : uLast ≠ (⟨v₂, hv₂⟩ : Fin l) := fun h ↦ hu₂.ne (congrArg Fin.val h).symm
      exact Matrix.sigmaBlockDiag_apply_ne sz hsum M hne a₁ a₂
    · have hv₂_eq : v₂ = l - 1 := by omega
      subst hv₂_eq
      rw [he_last a₁, he_last a₂, Matrix.fromBlocks_apply₂₂, Matrix.reindex_apply,
        Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact Matrix.sigmaBlockDiag_apply_same sz hsum M uLast a₁ a₂

private lemma charpoly_sigmaBlockDiag {l n : ℕ} (sz : Fin l → ℕ) (hsum : ∑ u, sz u = n)
    (M : ∀ u : Fin l, Matrix (Fin (sz u)) (Fin (sz u)) ℂ) :
    (Matrix.sigmaBlockDiag sz hsum M).charpoly = ∏ u : Fin l, (M u).charpoly := by
  induction l generalizing n with
  | zero =>
    have hn : 0 = n := by simpa using hsum
    subst hn
    rw [Matrix.charpoly_isEmpty]
    simp
  | succ l₀ ih =>
    have hl : 0 < l₀ + 1 := Nat.succ_pos l₀
    have h₁₂ :
        (∑ u : Fin l₀, sz ⟨u.1, Nat.lt_of_lt_of_le u.isLt (Nat.sub_le (l₀ + 1) 1)⟩) +
          sz ⟨l₀, Nat.lt_succ_self l₀⟩ = n :=
      (sum_fin_split_last hl sz).trans hsum
    have hsplit := sigmaBlockDiag_eq_fromBlocks_reindex hl sz hsum M rfl rfl h₁₂
    rw [hsplit, Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₁₂, Matrix.charpoly_reindex]
    change (Matrix.sigmaBlockDiag (p := l₀) (fun u ↦ sz u.castSucc) rfl
          (fun u ↦ M u.castSucc)).charpoly * (M (Fin.last l₀)).charpoly =
      ∏ u : Fin (l₀ + 1), (M u).charpoly
    rw [ih (fun u ↦ sz u.castSucc) rfl (fun u ↦ M u.castSucc), Fin.prod_univ_castSucc]

/-- The characteristic polynomial of `rationalFormMatrix sz coeff hsum` is the product of the
characteristic polynomials of its companion blocks. -/
theorem charpoly_rationalFormMatrix {l n : ℕ} (sz : Fin l → ℕ)
    (coeff : ∀ u : Fin l, Fin (sz u) → ℂ) (hsum : ∑ u, sz u = n) :
    (rationalFormMatrix sz coeff hsum).charpoly =
      ∏ u : Fin l, (Matrix.kostantCompanion (coeff u)).charpoly :=
  charpoly_sigmaBlockDiag sz hsum (fun u ↦ Matrix.kostantCompanion (coeff u))

private lemma kostantCompanion_cast_charpoly {a b : ℕ} (h : a = b) (c : Fin b → ℂ) :
    (Matrix.kostantCompanion (fun r : Fin a ↦ c (Fin.cast h r))).charpoly =
      (Matrix.kostantCompanion c).charpoly := by
  subst h
  rfl

private lemma kostantCompanion_cast_reindex {a b : ℕ} (h : a = b) (c : Fin b → ℂ) :
    (Matrix.kostantCompanion (fun r : Fin a ↦ c (Fin.cast h r))).reindex
        (finCongr h) (finCongr h) =
      Matrix.kostantCompanion c := by
  subst h
  ext
  rfl

private lemma kostantCompanion_reindex_eq_cast {a b : ℕ} (h : a = b) (c : Fin b → ℂ) :
    (Matrix.kostantCompanion c).reindex (finCongr h.symm) (finCongr h.symm) =
      Matrix.kostantCompanion (fun r : Fin a ↦ c (Fin.cast h r)) := by
  subst h
  ext
  rfl

/-- **Full Rational Canonical Form**:
every `B : Matrix (Fin n) (Fin n) ℂ` is similar to `rationalFormMatrix sz coeff hsum` for a
family of positive nondecreasing block sizes `sz : Fin l → ℕ` whose companion blocks satisfy the
invariant-factor divisibility chain `charpoly(C_u) ∣ charpoly(C_v)` for `u ≤ v`, multiply to
`B.charpoly`, and (when `0 < n`) end with `C_{l-1}` of size `(minpoly ℂ B).natDegree` and
characteristic polynomial `minpoly ℂ B`. -/
theorem exists_rational_canonical_form {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) :
    ∃ (l : ℕ) (sz : Fin l → ℕ) (coeff : ∀ u : Fin l, Fin (sz u) → ℂ)
      (hsum : ∑ u, sz u = n),
      (∀ u, 0 < sz u) ∧
      Monotone sz ∧
      (∀ u v : Fin l, u ≤ v →
        (Matrix.kostantCompanion (coeff u)).charpoly ∣
          (Matrix.kostantCompanion (coeff v)).charpoly) ∧
      (∏ u : Fin l, (Matrix.kostantCompanion (coeff u)).charpoly) = B.charpoly ∧
      B.IsSimilar (rationalFormMatrix sz coeff hsum) ∧
      (0 < n →
        ∃ hl : 0 < l,
          sz ⟨l - 1, Nat.sub_lt hl zero_lt_one⟩ = (minpoly ℂ B).natDegree ∧
          (Matrix.kostantCompanion
            (coeff ⟨l - 1, Nat.sub_lt hl zero_lt_one⟩)).charpoly = minpoly ℂ B) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨0, Fin.elim0, fun u ↦ u.elim0, rfl, fun u ↦ u.elim0, fun u ↦ u.elim0,
        fun u ↦ u.elim0, ?_, ?_, fun h ↦ (Nat.lt_irrefl 0 h).elim⟩
      · rw [Matrix.charpoly_isEmpty]; simp
      · rw [Subsingleton.elim B (rationalFormMatrix Fin.elim0 (fun u ↦ u.elim0) rfl)]
    · let m := (minpoly ℂ B).natDegree
      have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      have hm_pos : 0 < m := minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral B)
      have hm_le : m ≤ n := natDegree_minpoly_le_dim B
      let e : Fin (n - m) ⊕ Fin m ≃ Fin n :=
        finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hm_le))
      obtain ⟨A, hdvd_AB, hcp_last, hsim_B⟩ := exists_isSimilar_fromBlocks_kostantCompanion B
      obtain ⟨l₀, sz₀, coeff₀, hsum₀, hpos₀, hmono₀, hdvd₀, _, hsim₀, hlast₀⟩ :=
        ih (n - m) (by omega) A
      let sz : Fin (l₀ + 1) → ℕ := fun u ↦ if hu : u.1 < l₀ then sz₀ ⟨u.1, hu⟩ else m
      let coeff : ∀ u : Fin (l₀ + 1), Fin (sz u) → ℂ := fun u ↦
        if hu : u.1 < l₀ then
          have hsz : sz u = sz₀ ⟨u.1, hu⟩ := by simp [sz, hu]
          fun r ↦ coeff₀ ⟨u.1, hu⟩ (Fin.cast hsz r)
        else
          have hsz : sz u = m := by simp [sz, hu]
          fun r ↦ minpolyCompanionCoeffs B (Fin.cast hsz r)
      have hsz_lt : ∀ (u : Fin (l₀ + 1)) (hu : u.1 < l₀), sz u = sz₀ ⟨u.1, hu⟩ :=
        fun u hu ↦ by simp [sz, hu]
      have hsz_last : sz (Fin.last l₀) = m := by simp [sz]
      have hcp_lt : ∀ (u : Fin (l₀ + 1)) (hu : u.1 < l₀),
          (Matrix.kostantCompanion (coeff u)).charpoly =
            (Matrix.kostantCompanion (coeff₀ ⟨u.1, hu⟩)).charpoly := by
        intro u hu; dsimp only [coeff]; split_ifs; exact kostantCompanion_cast_charpoly _ _
      have hcp_uLast :
          (Matrix.kostantCompanion (coeff (Fin.last l₀))).charpoly = minpoly ℂ B := by
        have hnot : ¬ (Fin.last l₀).1 < l₀ := Nat.lt_irrefl l₀
        dsimp only [coeff]; split_ifs
        exact (kostantCompanion_cast_charpoly _ _).trans hcp_last
      have hsum_init : ∑ u : Fin l₀, sz u.castSucc = n - m :=
        (Finset.sum_congr rfl fun u _ ↦ hsz_lt u.castSucc u.isLt).trans hsum₀
      have hsum : ∑ u : Fin (l₀ + 1), sz u = n := by
        rw [Fin.sum_univ_castSucc, hsum_init, hsz_last, Nat.sub_add_cancel hm_le]
      have hpos : ∀ u : Fin (l₀ + 1), 0 < sz u := fun u ↦ by
        by_cases hu : u.1 < l₀
        · rw [hsz_lt u hu]; exact hpos₀ ⟨u.1, hu⟩
        · have hu_eq : u = Fin.last l₀ := Fin.ext (by have := u.isLt; simp; omega)
          rw [hu_eq, hsz_last]; exact hm_pos
      have hbridge : ∀ (u : Fin (l₀ + 1)) (hu : u.1 < l₀),
          sz₀ ⟨u.1, hu⟩ ≤ m ∧
            (Matrix.kostantCompanion (coeff₀ ⟨u.1, hu⟩)).charpoly ∣ minpoly ℂ B := by
        intro u hu
        have hnm_pos : 0 < n - m := by
          have hle_sum : sz₀ ⟨u.1, hu⟩ ≤ ∑ w : Fin l₀, sz₀ w :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
          have := hpos₀ ⟨u.1, hu⟩; omega
        obtain ⟨hl₀, hsz_w, hcp_w⟩ := hlast₀ hnm_pos
        let wLast : Fin l₀ := ⟨l₀ - 1, Nat.sub_lt hl₀ zero_lt_one⟩
        have huw : (⟨u.1, hu⟩ : Fin l₀) ≤ wLast := Fin.le_def.mpr (by dsimp [wLast]; omega)
        have hmonB : (minpoly ℂ B).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral B)
        have hdeg_le : (minpoly ℂ A).natDegree ≤ m :=
          Polynomial.natDegree_le_of_dvd hdvd_AB hmonB.ne_zero
        exact ⟨(hmono₀ huw).trans (hsz_w.trans_le hdeg_le),
          (hdvd₀ ⟨u.1, hu⟩ wLast huw).trans (hcp_w.symm ▸ hdvd_AB)⟩
      have hmono : Monotone sz := fun u v huv ↦ by
        by_cases hv : v.1 < l₀
        · have hu : u.1 < l₀ := lt_of_le_of_lt huv hv
          rw [hsz_lt u hu, hsz_lt v hv]; exact hmono₀ huv
        · have hv_eq : v = Fin.last l₀ := Fin.ext (by have := v.isLt; simp; omega)
          rw [hv_eq, hsz_last]
          by_cases hu : u.1 < l₀
          · rw [hsz_lt u hu]; exact (hbridge u hu).1
          · have hu_eq : u = Fin.last l₀ := Fin.ext (by have := u.isLt; simp; omega)
            rw [hu_eq, hsz_last]
      have hdvd : ∀ u v : Fin (l₀ + 1), u ≤ v →
          (Matrix.kostantCompanion (coeff u)).charpoly ∣
            (Matrix.kostantCompanion (coeff v)).charpoly := fun u v huv ↦ by
        by_cases hv : v.1 < l₀
        · have hu : u.1 < l₀ := lt_of_le_of_lt huv hv
          rw [hcp_lt u hu, hcp_lt v hv]; exact hdvd₀ ⟨u.1, hu⟩ ⟨v.1, hv⟩ huv
        · have hv_eq : v = Fin.last l₀ := Fin.ext (by have := v.isLt; simp; omega)
          rw [hv_eq, hcp_uLast]
          by_cases hu : u.1 < l₀
          · rw [hcp_lt u hu]; exact (hbridge u hu).2
          · have hu_eq : u = Fin.last l₀ := Fin.ext (by have := u.isLt; simp; omega)
            rw [hu_eq, hcp_uLast]
      have hsim : B.IsSimilar (rationalFormMatrix sz coeff hsum) := by
        have hl : 0 < l₀ + 1 := Nat.succ_pos l₀
        have hsplit := sigmaBlockDiag_eq_fromBlocks_reindex hl sz hsum
          (fun u ↦ Matrix.kostantCompanion (coeff u)) hsum_init hsz_last
          (Nat.sub_add_cancel hm_le)
        let szInit : Fin l₀ → ℕ := fun u ↦ sz u.castSucc
        let MInit : ∀ u : Fin l₀, Matrix (Fin (szInit u)) (Fin (szInit u)) ℂ :=
          fun u ↦ Matrix.kostantCompanion (coeff u.castSucc)
        have hre_last :
            (Matrix.kostantCompanion (coeff (Fin.last l₀))).reindex
                (finCongr hsz_last) (finCongr hsz_last) =
              Matrix.kostantCompanion (minpolyCompanionCoeffs B) := by
          have hnot : ¬ (Fin.last l₀).1 < l₀ := Nat.lt_irrefl l₀
          dsimp only [coeff]; split_ifs; exact kostantCompanion_cast_reindex _ _
        have hsim_init :
            (rationalFormMatrix sz₀ coeff₀ hsum₀).IsSimilar
              (Matrix.sigmaBlockDiag szInit hsum_init MInit) := by
          refine Matrix.isSimilar_sigmaBlockDiag_equiv hsum₀ hsum_init
            (fun u ↦ Matrix.kostantCompanion (coeff₀ u)) MInit (Equiv.refl (Fin l₀))
            (fun u ↦ hsz_lt u.castSucc u.isLt) fun u ↦ ?_
          dsimp only [MInit, Equiv.refl_apply, coeff]
          split_ifs with hu'
          · exact kostantCompanion_reindex_eq_cast (hsz_lt u.castSucc u.isLt) (coeff₀ u)
          · exact (hu' u.isLt).elim
        rw [rationalFormMatrix_def, hsplit]
        change B.IsSimilar
          ((Matrix.fromBlocks (Matrix.sigmaBlockDiag szInit hsum_init MInit) 0 0
            ((Matrix.kostantCompanion (coeff (Fin.last l₀))).reindex
              (finCongr hsz_last) (finCongr hsz_last))).reindex e e)
        rw [hre_last]
        exact hsim_B.trans (isSimilar_reindex_congr e
          (isSimilar_fromBlocks (hsim₀.trans hsim_init) (.refl _)))
      have hprod :
          (∏ u : Fin (l₀ + 1), (Matrix.kostantCompanion (coeff u)).charpoly) = B.charpoly := by
        rw [← charpoly_rationalFormMatrix sz coeff hsum, hsim.charpoly_eq]
      exact ⟨l₀ + 1, sz, coeff, hsum, hpos, hmono, hdvd, hprod, hsim,
        fun _ ↦ ⟨Nat.succ_pos l₀, hsz_last, hcp_uLast⟩⟩

end CompanionSplitting

/-! ### 2. Last-row perturbation `H(h)` and exact `sigmaCoeff` expansion -/

section CompanionPerturbation

/-- Last-row perturbation matrix `H_l(h)` on `Fin m`, carrying `-h j` along the bottom row
(`i.val + 1 = m`) and `0` elsewhere. -/
def lastRowPerturb {m : ℕ} (h : Fin m → ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j ↦ if i.val + 1 = m then -h j else 0

/-- Definitional expansion of `lastRowPerturb`. -/
theorem lastRowPerturb_def {m : ℕ} (h : Fin m → ℂ) :
    lastRowPerturb h = Matrix.of fun i j ↦ if i.val + 1 = m then -h j else 0 := by rfl

/-- Entry evaluation of `lastRowPerturb h`. -/
@[simp]
theorem lastRowPerturb_apply {m : ℕ} (h : Fin m → ℂ) (i j : Fin m) :
    lastRowPerturb h i j = if i.val + 1 = m then -h j else 0 := by rfl

/-- The last-row perturbation matrix of the zero vector is zero. -/
@[simp]
theorem lastRowPerturb_zero (m : ℕ) : lastRowPerturb (0 : Fin m → ℂ) = 0 := by
  ext i j; simp [lastRowPerturb_apply]

/-- Scalar multiplication commutes with `lastRowPerturb`. -/
theorem smul_lastRowPerturb {m : ℕ} (ζ : ℂ) (h : Fin m → ℂ) :
    ζ • lastRowPerturb h = lastRowPerturb (ζ • h) := by
  ext i j; simp [lastRowPerturb_apply, mul_neg]

/-- Adding `lastRowPerturb h` to `Matrix.kostantCompanion c` shifts the companion coefficients by
`fun j ↦ h (Fin.rev j)`. -/
theorem kostantCompanion_add_lastRowPerturb {m : ℕ} (c h : Fin m → ℂ) :
    Matrix.kostantCompanion c + lastRowPerturb h =
      Matrix.kostantCompanion (c + fun j ↦ h (Fin.rev j)) := by
  ext i j
  rw [Matrix.add_apply, Matrix.kostantCompanion_apply, lastRowPerturb_apply,
    Matrix.kostantCompanion_apply]
  split_ifs with h1 h2
  · exfalso; have := j.isLt; omega
  · exact add_zero 1
  · simp [Pi.add_apply, Fin.rev_rev, neg_add_rev, add_comm]
  · exact add_zero 0

/-- Block-diagonal perturbation `H = diag(0, H_l(h))` embedded into `Matrix (Fin n) (Fin n) ℂ`
along `finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hm))`. -/
def blockPerturb {m n : ℕ} (hm : m ≤ n) (h : Fin m → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (Matrix.fromBlocks (0 : Matrix (Fin (n - m)) (Fin (n - m)) ℂ) 0 0 (lastRowPerturb h)).reindex
    (finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hm)))
    (finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hm)))

/-- Definitional expansion of `blockPerturb`. -/
theorem blockPerturb_def {m n : ℕ} (hm : m ≤ n) (h : Fin m → ℂ) :
    blockPerturb hm h =
      (Matrix.fromBlocks (0 : Matrix (Fin (n - m)) (Fin (n - m)) ℂ) 0 0
        (lastRowPerturb h)).reindex
        (finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hm)))
        (finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hm))) := by rfl

/-- Entry evaluation of `blockPerturb hm h`. -/
@[simp]
theorem blockPerturb_apply {m n : ℕ} (hm : m ≤ n) (h : Fin m → ℂ) (i j : Fin n) :
    blockPerturb hm h i j =
      Matrix.fromBlocks (0 : Matrix (Fin (n - m)) (Fin (n - m)) ℂ) 0 0 (lastRowPerturb h)
        ((finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hm))).symm i)
        ((finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hm))).symm j) := by rfl

/-- Exact characteristic polynomial identity for a companion-block perturbation
`B' + ζ • blockPerturb hm h`. -/
theorem charpoly_add_smul_blockPerturb {m n : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin (n - m)) (Fin (n - m)) ℂ) (c h : Fin m → ℂ) (ζ : ℂ) :
    let e := finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hm))
    let B' := (Matrix.fromBlocks A 0 0 (Matrix.kostantCompanion c)).reindex e e
    (B' + ζ • blockPerturb hm h).charpoly =
      B'.charpoly +
        ζ • ∑ r : Fin m, Polynomial.C (h r) * (A.charpoly * Polynomial.X ^ r.1) := by
  intro e B'
  have hmat :
      B' + ζ • blockPerturb hm h =
        (Matrix.fromBlocks A 0 0
          (Matrix.kostantCompanion (c + fun j ↦ (ζ • h) (Fin.rev j)))).reindex e e := by
    rw [← kostantCompanion_add_lastRowPerturb, ← smul_lastRowPerturb]
    ext i j
    dsimp only [B']
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      blockPerturb_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    rcases e.symm i with i₁ | i₂ <;> rcases e.symm j with j₁ | j₂ <;> simp
  have hB'_cp : B'.charpoly = A.charpoly * (Matrix.kostantCompanion c).charpoly := by
    dsimp only [B']
    rw [Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₁₂]
  rw [hmat, Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₁₂, hB'_cp,
    Matrix.charpoly_kostantCompanion, Matrix.charpoly_kostantCompanion]
  have hcomp_add :
      (Polynomial.X ^ m +
          ∑ r : Fin m,
            Polynomial.C ((c + fun j ↦ (ζ • h) (Fin.rev j)) (Fin.rev r)) *
              Polynomial.X ^ r.1) =
        (Polynomial.X ^ m + ∑ r : Fin m, Polynomial.C (c (Fin.rev r)) * Polynomial.X ^ r.1) +
          ∑ r : Fin m, Polynomial.C (ζ * h r) * Polynomial.X ^ r.1 := by
    rw [add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [Fin.rev_rev, map_add, add_mul]
  rw [hcomp_add, mul_add, Finset.mul_sum, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Polynomial.smul_eq_C_mul, Polynomial.C.map_mul]
  ring

/-- Exact `sigmaCoeff` formula for `B' + ζ • blockPerturb hm h` for all `k ≤ n`. -/
theorem sigmaCoeff_add_smul_blockPerturb {m n k : ℕ} (hm : m ≤ n) (hk : k ≤ n)
    (A : Matrix (Fin (n - m)) (Fin (n - m)) ℂ) (c h : Fin m → ℂ) (ζ : ℂ) :
    let e := finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hm))
    let B' := (Matrix.fromBlocks A 0 0 (Matrix.kostantCompanion c)).reindex e e
    sigmaCoeff n k (B' + ζ • blockPerturb hm h) =
      sigmaCoeff n k B' +
        ζ * ∑ r : Fin m,
          (-1 : ℂ) ^ k * (A.charpoly * Polynomial.X ^ r.1).coeff (n - k) * h r := by
  intro e B'
  rw [sigmaCoeff_eq_neg_one_pow_mul_coeff_charpoly hk,
    sigmaCoeff_eq_neg_one_pow_mul_coeff_charpoly hk,
    charpoly_add_smul_blockPerturb hm A c h ζ, Polynomial.coeff_add,
    AddMonoidAlgebra.coeff_smul_apply, Polynomial.finsetSum_coeff, smul_eq_mul, mul_add,
    ← mul_assoc, mul_comm ((-1 : ℂ) ^ k) ζ, mul_assoc, Finset.mul_sum]
  congr 2
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Polynomial.coeff_C_mul]
  ring

/-- Below the pivot (`r < m - k`), `(A.charpoly * X^r).coeff (n - k) = 0` because
`deg (A.charpoly * X^r) = (n - m) + r < n - k`. -/
theorem coeff_charpoly_mul_X_pow_eq_zero_of_lt {m n k r : ℕ} (hm : m ≤ n) (hkm : k ≤ m)
    (hr : r < m - k) (A : Matrix (Fin (n - m)) (Fin (n - m)) ℂ) :
    (A.charpoly * Polynomial.X ^ r).coeff (n - k) = 0 := by
  have hdeg : (A.charpoly * Polynomial.X ^ r).natDegree < n - k := by
    rw [Polynomial.natDegree_mul A.charpoly_monic.ne_zero (Polynomial.monic_X_pow r).ne_zero,
      A.charpoly_natDegree_eq_dim, Fintype.card_fin, Polynomial.natDegree_X_pow]
    omega
  exact Polynomial.coeff_eq_zero_of_natDegree_lt hdeg

/-- At the pivot (`r = m - k`), `(A.charpoly * X^{m - k}).coeff (n - k) = 1` because
`A.charpoly * X^{m - k}` is monic of degree `n - k`. -/
theorem coeff_charpoly_mul_X_pow_sub_eq_one {m n k : ℕ} (hm : m ≤ n) (hkm : k ≤ m)
    (A : Matrix (Fin (n - m)) (Fin (n - m)) ℂ) :
    (A.charpoly * Polynomial.X ^ (m - k)).coeff (n - k) = 1 := by
  let Q := A.charpoly * Polynomial.X ^ (m - k)
  have hmon : Q.Monic := A.charpoly_monic.mul (Polynomial.monic_X_pow (m - k))
  have hdeg : Q.natDegree = n - k := by
    dsimp only [Q]
    rw [Polynomial.natDegree_mul A.charpoly_monic.ne_zero (Polynomial.monic_X_pow (m - k)).ne_zero,
      A.charpoly_natDegree_eq_dim, Fintype.card_fin, Polynomial.natDegree_X_pow]
    omega
  change Q.coeff (n - k) = 1
  rw [← hdeg]
  exact hmon.leadingCoeff

/-- Repaired linear-dependence-on-tail formula for `σ_k(B' + ζ H(h))` (`1 ≤ k ≤ m`):
`σ_k(B' + ζ H(h))` equals `σ_k(B')` plus the nonzero pivot term `(-1)^k * ζ * h ⟨m - k, _⟩`
(`h_{m-k+1}`) plus a linear combination of strictly higher-index variables `{h r | m - k < r.1}`
(`h_{m-k+2}, ..., h_m`). -/
theorem sigmaCoeff_add_smul_blockPerturb_eq_sum_ge {m n k : ℕ} (hm : m ≤ n) (hk1 : 1 ≤ k)
    (hkm : k ≤ m) (A : Matrix (Fin (n - m)) (Fin (n - m)) ℂ) (c h : Fin m → ℂ) (ζ : ℂ) :
    let e := finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hm))
    let B' := (Matrix.fromBlocks A 0 0 (Matrix.kostantCompanion c)).reindex e e
    let rPivot : Fin m := ⟨m - k, Nat.sub_lt (lt_of_lt_of_le hk1 hkm) hk1⟩
    sigmaCoeff n k (B' + ζ • blockPerturb hm h) =
      sigmaCoeff n k B' + (-1 : ℂ) ^ k * ζ * h rPivot +
        ζ * ∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ m - k < r.1),
          (-1 : ℂ) ^ k * (A.charpoly * Polynomial.X ^ r.1).coeff (n - k) * h r := by
  intro e B' rPivot
  rw [sigmaCoeff_add_smul_blockPerturb hm (hkm.trans hm) A c h ζ]
  let S : Finset (Fin m) := Finset.univ.filter (fun r : Fin m ↦ m - k < r.1)
  have hsub :
      (∑ r : Fin m, (-1 : ℂ) ^ k * (A.charpoly * Polynomial.X ^ r.1).coeff (n - k) * h r) =
        ∑ r ∈ insert rPivot S,
          (-1 : ℂ) ^ k * (A.charpoly * Polynomial.X ^ r.1).coeff (n - k) * h r := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun r _ hnot ↦ ?_
    have hlt : r.1 < m - k := by
      simp only [Finset.mem_insert, S, Finset.mem_filter, Finset.mem_univ, true_and, not_or,
        Fin.ext_iff] at hnot
      dsimp only [rPivot] at hnot
      omega
    rw [coeff_charpoly_mul_X_pow_eq_zero_of_lt hm hkm hlt A, mul_zero, zero_mul]
  have hnot_mem : rPivot ∉ S := by
    simp [S, rPivot]
  rw [hsub, Finset.sum_insert hnot_mem]
  have hpivot : (A.charpoly * Polynomial.X ^ rPivot.1).coeff (n - k) = 1 :=
    coeff_charpoly_mul_X_pow_sub_eq_one hm hkm A
  rw [hpivot]
  ring

/-- Block-diagonal perturbation `H = diag(H_1, ..., H_l)` of the same block structure as
`rationalFormMatrix sz coeff hsum`, with `H_1 = ... = H_{l-1} = 0` and `H_l = lastRowPerturb h`. -/
def rationalPerturbMatrix {l n : ℕ} (sz : Fin l → ℕ) (hsum : ∑ u, sz u = n) (hl : 0 < l)
    (h : Fin (sz ⟨l - 1, Nat.sub_lt hl zero_lt_one⟩) → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.sigmaBlockDiag sz hsum fun u ↦
    if hu : u = ⟨l - 1, Nat.sub_lt hl zero_lt_one⟩ then
      hu ▸ lastRowPerturb h
    else 0

/-- Definitional expansion of `rationalPerturbMatrix`. -/
theorem rationalPerturbMatrix_def {l n : ℕ} (sz : Fin l → ℕ) (hsum : ∑ u, sz u = n)
    (hl : 0 < l) (h : Fin (sz ⟨l - 1, Nat.sub_lt hl zero_lt_one⟩) → ℂ) :
    rationalPerturbMatrix sz hsum hl h =
      Matrix.sigmaBlockDiag sz hsum fun u ↦
        if hu : u = ⟨l - 1, Nat.sub_lt hl zero_lt_one⟩ then
          hu ▸ lastRowPerturb h
        else 0 := by rfl

/-- The last block size `sz ⟨l - 1, _⟩` is at most `n` whenever `∑ u, sz u = n`. -/
theorem last_sz_le_of_sum {l n : ℕ} {sz : Fin l → ℕ} (hsum : ∑ u, sz u = n) (hl : 0 < l) :
    sz ⟨l - 1, Nat.sub_lt hl zero_lt_one⟩ ≤ n := by
  rw [← hsum]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)

/-- Sum of the first `l - 1` block sizes equals `n - sz ⟨l - 1, _⟩`. -/
theorem sum_init_sz_eq_sub {l n : ℕ} {sz : Fin l → ℕ} (hsum : ∑ u, sz u = n) (hl : 0 < l) :
    ∑ u : Fin (l - 1), sz ⟨u.1, Nat.lt_of_lt_of_le u.isLt (Nat.sub_le l 1)⟩ =
      n - sz ⟨l - 1, Nat.sub_lt hl zero_lt_one⟩ := by
  have hsplit := (sum_fin_split_last hl sz).trans hsum
  omega

private lemma reindex_finCongr_rfl {k : ℕ} (N : Matrix (Fin k) (Fin k) ℂ) :
    N.reindex (finCongr rfl) (finCongr rfl) = N := by ext; rfl

/-- Splitting of `rationalFormMatrix` into the `sigmaBlockDiag` of its first `l - 1` companion
blocks and its final companion block `kostantCompanion (coeff ⟨l - 1, _⟩)`. -/
theorem rationalFormMatrix_eq_fromBlocks_reindex {l n : ℕ} (sz : Fin l → ℕ)
    (coeff : ∀ u : Fin l, Fin (sz u) → ℂ) (hsum : ∑ u, sz u = n) (hl : 0 < l) :
    let uLast : Fin l := ⟨l - 1, Nat.sub_lt hl zero_lt_one⟩
    let szInit : Fin (l - 1) → ℕ :=
      fun u ↦ sz ⟨u.1, Nat.lt_of_lt_of_le u.isLt (Nat.sub_le l 1)⟩
    let coeffInit : ∀ u : Fin (l - 1), Fin (szInit u) → ℂ :=
      fun u ↦ coeff ⟨u.1, Nat.lt_of_lt_of_le u.isLt (Nat.sub_le l 1)⟩
    let hm : sz uLast ≤ n := last_sz_le_of_sum hsum hl
    let e := finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hm))
    rationalFormMatrix sz coeff hsum =
      (Matrix.fromBlocks (rationalFormMatrix szInit coeffInit (sum_init_sz_eq_sub hsum hl)) 0 0
        (Matrix.kostantCompanion (coeff uLast))).reindex e e := by
  intro uLast szInit coeffInit hm e
  have h := sigmaBlockDiag_eq_fromBlocks_reindex hl sz hsum
    (fun u ↦ Matrix.kostantCompanion (coeff u)) (sum_init_sz_eq_sub hsum hl) rfl
    (Nat.sub_add_cancel hm)
  rw [rationalFormMatrix_def, h]
  change (Matrix.fromBlocks (Matrix.sigmaBlockDiag szInit (sum_init_sz_eq_sub hsum hl)
        (fun u ↦ Matrix.kostantCompanion (coeffInit u))) 0 0
      ((Matrix.kostantCompanion (coeff uLast)).reindex
        (finCongr rfl) (finCongr rfl))).reindex e e =
    _
  rw [reindex_finCongr_rfl, ← rationalFormMatrix_def]

/-- `rationalPerturbMatrix` agrees identically with `blockPerturb` for the final block size
`m = sz ⟨l - 1, _⟩`. -/
theorem rationalPerturbMatrix_eq_blockPerturb {l n : ℕ} (sz : Fin l → ℕ)
    (hsum : ∑ u, sz u = n) (hl : 0 < l) (hm : sz ⟨l - 1, Nat.sub_lt hl zero_lt_one⟩ ≤ n)
    (h : Fin (sz ⟨l - 1, Nat.sub_lt hl zero_lt_one⟩) → ℂ) :
    rationalPerturbMatrix sz hsum hl h = blockPerturb hm h := by
  let uLast : Fin l := ⟨l - 1, Nat.sub_lt hl zero_lt_one⟩
  let M : ∀ u : Fin l, Matrix (Fin (sz u)) (Fin (sz u)) ℂ := fun u ↦
    if hu : u = uLast then hu ▸ lastRowPerturb h else 0
  have hsplit := sigmaBlockDiag_eq_fromBlocks_reindex hl sz hsum M
    (sum_init_sz_eq_sub hsum hl) rfl (Nat.sub_add_cancel hm)
  let szInit : Fin (l - 1) → ℕ := fun u ↦ sz ⟨u.1, Nat.lt_of_lt_of_le u.isLt (Nat.sub_le l 1)⟩
  let MInit : ∀ u : Fin (l - 1), Matrix (Fin (szInit u)) (Fin (szInit u)) ℂ :=
    fun u ↦ M ⟨u.1, Nat.lt_of_lt_of_le u.isLt (Nat.sub_le l 1)⟩
  have hMInit0 : MInit = 0 := by
    ext u i j
    have hne : (⟨u.1, Nat.lt_of_lt_of_le u.isLt (Nat.sub_le l 1)⟩ : Fin l) ≠ uLast :=
      fun heq ↦ u.isLt.ne (congrArg Fin.val heq)
    dsimp only [MInit, M]; split_ifs with hu
    · exact (hne hu).elim
    · rfl
  have hMLast : M uLast = lastRowPerturb h := by
    dsimp only [M]; split_ifs with hu
    · rfl
    · exact (hu rfl).elim
  rw [rationalPerturbMatrix_def]
  change Matrix.sigmaBlockDiag sz hsum M = blockPerturb hm h
  rw [hsplit]
  change (Matrix.fromBlocks (Matrix.sigmaBlockDiag szInit (sum_init_sz_eq_sub hsum hl) MInit) 0 0
      ((M uLast).reindex (finCongr rfl) (finCongr rfl))).reindex _ _ = blockPerturb hm h
  rw [hMInit0, Matrix.sigmaBlockDiag_zero, hMLast, reindex_finCongr_rfl, blockPerturb_def]

/-- Exact `sigmaCoeff` expansion for `rationalFormMatrix sz coeff hsum + ζ • rationalPerturbMatrix`
in terms of the complementary companion block product `A = rationalFormMatrix szInit coeffInit _`.
-/
theorem sigmaCoeff_rationalFormMatrix_add_smul {l n k : ℕ} (sz : Fin l → ℕ)
    (coeff : ∀ u : Fin l, Fin (sz u) → ℂ) (hsum : ∑ u, sz u = n) (hl : 0 < l) (hk : k ≤ n)
    (h : Fin (sz ⟨l - 1, Nat.sub_lt hl zero_lt_one⟩) → ℂ) (ζ : ℂ) :
    let szInit : Fin (l - 1) → ℕ :=
      fun u ↦ sz ⟨u.1, Nat.lt_of_lt_of_le u.isLt (Nat.sub_le l 1)⟩
    let coeffInit : ∀ u : Fin (l - 1), Fin (szInit u) → ℂ :=
      fun u ↦ coeff ⟨u.1, Nat.lt_of_lt_of_le u.isLt (Nat.sub_le l 1)⟩
    let A := rationalFormMatrix szInit coeffInit (sum_init_sz_eq_sub hsum hl)
    sigmaCoeff n k (rationalFormMatrix sz coeff hsum + ζ • rationalPerturbMatrix sz hsum hl h) =
      sigmaCoeff n k (rationalFormMatrix sz coeff hsum) +
        ζ * ∑ r : Fin (sz ⟨l - 1, Nat.sub_lt hl zero_lt_one⟩),
          (-1 : ℂ) ^ k * (A.charpoly * Polynomial.X ^ r.1).coeff (n - k) * h r := by
  intro szInit coeffInit A
  have hm := last_sz_le_of_sum hsum hl
  rw [rationalFormMatrix_eq_fromBlocks_reindex sz coeff hsum hl,
    rationalPerturbMatrix_eq_blockPerturb sz hsum hl hm h]
  exact sigmaCoeff_add_smul_blockPerturb hm hk A (coeff ⟨l - 1, Nat.sub_lt hl zero_lt_one⟩) h ζ

/-- Repaired tail-linear `sigmaCoeff` formula directly on `rationalFormMatrix` and
`rationalPerturbMatrix` (`1 ≤ k ≤ sz ⟨l - 1, _⟩`), isolating the nonzero pivot term
`(-1)^k * ζ * h ⟨m - k, _⟩` (`h_{m-k+1}`) from strictly higher-index variables `m - k < r.1`. -/
theorem sigmaCoeff_rationalFormMatrix_add_smul_eq_sum_ge {l n k : ℕ} (sz : Fin l → ℕ)
    (coeff : ∀ u : Fin l, Fin (sz u) → ℂ) (hsum : ∑ u, sz u = n) (hl : 0 < l)
    (hk1 : 1 ≤ k) (hkm : k ≤ sz ⟨l - 1, Nat.sub_lt hl zero_lt_one⟩)
    (h : Fin (sz ⟨l - 1, Nat.sub_lt hl zero_lt_one⟩) → ℂ) (ζ : ℂ) :
    let m := sz ⟨l - 1, Nat.sub_lt hl zero_lt_one⟩
    let rPivot : Fin m := ⟨m - k, Nat.sub_lt (lt_of_lt_of_le hk1 hkm) hk1⟩
    let szInit : Fin (l - 1) → ℕ :=
      fun u ↦ sz ⟨u.1, Nat.lt_of_lt_of_le u.isLt (Nat.sub_le l 1)⟩
    let coeffInit : ∀ u : Fin (l - 1), Fin (szInit u) → ℂ :=
      fun u ↦ coeff ⟨u.1, Nat.lt_of_lt_of_le u.isLt (Nat.sub_le l 1)⟩
    let A := rationalFormMatrix szInit coeffInit (sum_init_sz_eq_sub hsum hl)
    sigmaCoeff n k (rationalFormMatrix sz coeff hsum + ζ • rationalPerturbMatrix sz hsum hl h) =
      sigmaCoeff n k (rationalFormMatrix sz coeff hsum) +
        (-1 : ℂ) ^ k * ζ * h rPivot +
        ζ * ∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ m - k < r.1),
          (-1 : ℂ) ^ k * (A.charpoly * Polynomial.X ^ r.1).coeff (n - k) * h r := by
  intro m rPivot szInit coeffInit A
  have hm := last_sz_le_of_sum hsum hl
  rw [rationalFormMatrix_eq_fromBlocks_reindex sz coeff hsum hl,
    rationalPerturbMatrix_eq_blockPerturb sz hsum hl hm h]
  exact sigmaCoeff_add_smul_blockPerturb_eq_sum_ge hm hk1 hkm A
    (coeff ⟨l - 1, Nat.sub_lt hl zero_lt_one⟩) h ζ

end CompanionPerturbation

/-! ### 3. Echelon derivative vectors and rank lower bound `m ≤ rank(π'(B))` -/

section RankLowerBound

/-- Directional derivative of `symmetrizationMap n` at `B'` along `blockPerturb hm h` on the
first `m` coordinates `k : Fin m`. -/
theorem fderiv_symmetrizationMap_blockPerturb {m n : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin (n - m)) (Fin (n - m)) ℂ) (c h : Fin m → ℂ) (k : Fin m) :
    let e := finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hm))
    let B' := (Matrix.fromBlocks A 0 0 (Matrix.kostantCompanion c)).reindex e e
    fderiv ℂ (symmetrizationMap n) B' (blockPerturb hm h) (Fin.castLE hm k) =
      ∑ r : Fin m,
        (-1 : ℂ) ^ (k.1 + 1) *
          (A.charpoly * Polynomial.X ^ r.1).coeff (n - (k.1 + 1)) * h r := by
  intro e B'
  let H := blockPerturb hm h
  have hline : HasDerivAt (fun ζ : ℂ ↦ B' + ζ • H) H 0 := by
    have h0 := (hasDerivAt_const (0 : ℂ) B').add ((hasDerivAt_id (0 : ℂ)).smul_const H)
    rwa [zero_add, one_smul] at h0
  have hcomp :
      HasDerivAt (fun ζ : ℂ ↦ symmetrizationMap n (B' + ζ • H))
        (fderiv ℂ (symmetrizationMap n) B' H) 0 := by
    have hB0 : B' + (0 : ℂ) • H = B' := by simp
    have hdf : HasFDerivAt (symmetrizationMap n) (fderiv ℂ (symmetrizationMap n) B')
        (B' + (0 : ℂ) • H) := hB0.symm ▸ (differentiable_symmetrizationMap n B').hasFDerivAt
    exact hdf.comp_hasDerivAt 0 hline
  let projCLM : (Fin n → ℂ) →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun w ↦ w (Fin.castLE hm k), map_add' := fun _ _ ↦ rfl,
        map_smul' := fun _ _ ↦ rfl }
  have hcoord :
      HasDerivAt (fun ζ : ℂ ↦ symmetrizationMap n (B' + ζ • H) (Fin.castLE hm k))
        (fderiv ℂ (symmetrizationMap n) B' H (Fin.castLE hm k)) 0 :=
    projCLM.hasFDerivAt.comp_hasDerivAt 0 hcomp
  let slopeVal : ℂ :=
    ∑ r : Fin m,
      (-1 : ℂ) ^ (k.1 + 1) * (A.charpoly * Polynomial.X ^ r.1).coeff (n - (k.1 + 1)) * h r
  have hkn : k.1 + 1 ≤ n := Nat.succ_le_of_lt (lt_of_lt_of_le k.isLt hm)
  have hfun :
      (fun ζ : ℂ ↦ symmetrizationMap n (B' + ζ • H) (Fin.castLE hm k)) =
        fun ζ : ℂ ↦ sigmaCoeff n (k.1 + 1) B' + ζ * slopeVal := by
    ext ζ; rw [symmetrizationMap_apply]; exact sigmaCoeff_add_smul_blockPerturb hm hkn A c h ζ
  have hlin_deriv :
      HasDerivAt (fun ζ : ℂ ↦ sigmaCoeff n (k.1 + 1) B' + ζ * slopeVal) slopeVal 0 := by
    have h0 := (hasDerivAt_const (0 : ℂ) (sigmaCoeff n (k.1 + 1) B')).add
      ((hasDerivAt_id (0 : ℂ)).mul_const slopeVal)
    rwa [zero_add, one_mul] at h0
  rw [hfun] at hcoord
  exact hcoord.unique hlin_deriv

/-- Coordinate formula for the `i`-th elementary perturbation vector
`π'(B')(blockPerturb hm (Pi.single i 1))` at coordinate `k : Fin m`. -/
theorem fderiv_symmetrizationMap_blockPerturb_single {m n : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin (n - m)) (Fin (n - m)) ℂ) (c : Fin m → ℂ) (i k : Fin m) :
    let e := finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hm))
    let B' := (Matrix.fromBlocks A 0 0 (Matrix.kostantCompanion c)).reindex e e
    fderiv ℂ (symmetrizationMap n) B' (blockPerturb hm (Pi.single i 1)) (Fin.castLE hm k) =
      (-1 : ℂ) ^ (k.1 + 1) *
        (A.charpoly * Polynomial.X ^ i.1).coeff (n - (k.1 + 1)) := by
  intro e B'
  rw [fderiv_symmetrizationMap_blockPerturb hm A c (Pi.single i 1) k, Finset.sum_eq_single i]
  · simp
  · intro r _ hne; simp [Pi.single_eq_of_ne hne]
  · intro hmem; exact (hmem (Finset.mem_univ i)).elim

/-- Linear independence of the `m` echelon derivative vectors
`i ↦ π'(B')(blockPerturb hm (Pi.single i 1))` in `Fin n → ℂ`. -/
theorem linearIndependent_fderiv_symmetrizationMap_blockPerturb_single {m n : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin (n - m)) (Fin (n - m)) ℂ) (c : Fin m → ℂ) :
    let e := finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hm))
    let B' := (Matrix.fromBlocks A 0 0 (Matrix.kostantCompanion c)).reindex e e
    LinearIndependent ℂ
      (fun i : Fin m ↦ fderiv ℂ (symmetrizationMap n) B' (blockPerturb hm (Pi.single i 1))) := by
  intro e B'
  let v : Fin m → Fin n → ℂ :=
    fun i ↦ fderiv ℂ (symmetrizationMap n) B' (blockPerturb hm (Pi.single i 1))
  let E : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun r k ↦ v (Fin.rev r) (Fin.castLE hm k)
  have htri : E.IsUpperTriangular := fun r k hkr ↦ by
    have hlt : (Fin.rev r).1 < m - (k.1 + 1) := by
      rw [Fin.val_rev]; have hkr' : k.1 < r.1 := hkr; omega
    dsimp only [E, Matrix.of_apply, v]
    rw [fderiv_symmetrizationMap_blockPerturb_single hm A c (Fin.rev r) k,
      coeff_charpoly_mul_X_pow_eq_zero_of_lt hm (Nat.succ_le_of_lt k.isLt) hlt A, mul_zero]
  have hdiag : ∀ r : Fin m, E r r = (-1 : ℂ) ^ (r.1 + 1) := fun r ↦ by
    dsimp only [E, Matrix.of_apply, v]
    rw [fderiv_symmetrizationMap_blockPerturb_single hm A c (Fin.rev r) r, Fin.val_rev,
      coeff_charpoly_mul_X_pow_sub_eq_one hm (Nat.succ_le_of_lt r.isLt) A, mul_one]
  have hdet_ne : E.det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular htri, Finset.prod_ne_zero_iff]
    intro r _; rw [hdiag r]; exact pow_ne_zero _ (by norm_num)
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hmul0 : Eᵀ *ᵥ (g ∘ Fin.rev) = 0 := by
    ext k
    have hgk := congrFun hg (Fin.castLE hm k)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hgk
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
    have hsum_rev :
        (∑ r : Fin m, Eᵀ k r * (g ∘ Fin.rev) r) = ∑ i : Fin m, g i * v i (Fin.castLE hm k) := by
      rw [← Equiv.sum_comp Fin.revPerm (fun i : Fin m ↦ g i * v i (Fin.castLE hm k))]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      dsimp only [E, Matrix.transpose_apply, Matrix.of_apply, Function.comp_apply]
      rw [Fin.revPerm_apply]; ring
    exact hsum_rev.trans hgk
  have hdet_T : Eᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
  have hgrev0 : g ∘ Fin.rev = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet_T hmul0
  intro i
  simpa [Function.comp_apply, Fin.rev_rev] using congrFun hgrev0 (Fin.rev i)

/-- Linear independence of the elementary perturbation derivative vectors on a Rational Canonical
Form matrix `rationalFormMatrix sz coeff hsum`. -/
theorem linearIndependent_fderiv_symmetrizationMap_rationalPerturbMatrix_single {l n : ℕ}
    (sz : Fin l → ℕ) (coeff : ∀ u : Fin l, Fin (sz u) → ℂ) (hsum : ∑ u, sz u = n) (hl : 0 < l) :
    LinearIndependent ℂ
      (fun i : Fin (sz ⟨l - 1, Nat.sub_lt hl zero_lt_one⟩) ↦
        fderiv ℂ (symmetrizationMap n) (rationalFormMatrix sz coeff hsum)
          (rationalPerturbMatrix sz hsum hl (Pi.single i 1))) := by
  have hm := last_sz_le_of_sum hsum hl
  simp_rw [rationalFormMatrix_eq_fromBlocks_reindex sz coeff hsum hl,
    rationalPerturbMatrix_eq_blockPerturb sz hsum hl hm]
  exact linearIndependent_fderiv_symmetrizationMap_blockPerturb_single hm _ _

/-- Lower bound `deg(minpoly ℂ B) ≤ rank(π'(B))` for every `B : Matrix (Fin n) (Fin n) ℂ`. -/
theorem natDegree_minpoly_le_finrank_range_fderiv_symmetrizationMap {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℂ) :
    (minpoly ℂ B).natDegree ≤
      Module.finrank ℂ (LinearMap.range (fderiv ℂ (symmetrizationMap n) B).toLinearMap) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact (natDegree_minpoly_le_dim B).trans (Nat.zero_le _)
  · obtain ⟨l, sz, coeff, hsum, _, _, _, _, hsim, hlast⟩ := exists_rational_canonical_form B
    obtain ⟨hl, hsz_last, _⟩ := hlast hn
    let R := rationalFormMatrix sz coeff hsum
    rw [finrank_range_fderiv_symmetrizationMap_isSimilar hsim, ← hsz_last]
    let w : Fin (sz ⟨l - 1, Nat.sub_lt hl zero_lt_one⟩) →
        LinearMap.range (fderiv ℂ (symmetrizationMap n) R).toLinearMap :=
      fun i ↦
        ⟨fderiv ℂ (symmetrizationMap n) R (rationalPerturbMatrix sz hsum hl (Pi.single i 1)),
          ⟨rationalPerturbMatrix sz hsum hl (Pi.single i 1), rfl⟩⟩
    have hw_li : LinearIndependent ℂ w := by
      have hsub :
          LinearIndependent ℂ
            ((LinearMap.range (fderiv ℂ (symmetrizationMap n) R).toLinearMap).subtype ∘ w) :=
        linearIndependent_fderiv_symmetrizationMap_rationalPerturbMatrix_single sz coeff hsum hl
      exact LinearIndependent.of_comp _ hsub
    simpa using hw_li.fintype_card_le_finrank

end RankLowerBound

end Papers.arxiv_2406_18302
