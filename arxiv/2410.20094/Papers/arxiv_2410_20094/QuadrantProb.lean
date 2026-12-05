module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander A. Sherstov, Andrey A.
   Storozhenko, "The Communication Complexity of Approximating Matrix Rank", arXiv:2410.20094,
   https://arxiv.org/abs/2410.20094. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import PaperLib.LinearAlgebra.RankEnumeration
public import Papers.arxiv_2410_20094.RandomProjections

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quadrant Rank Probabilities for Nonsingular Matrices

Formalization of Section 3.1 of Alexander A. Sherstov and Andrey A. Storozhenko,
*The Communication Complexity of Approximating Matrix Rank* (`arXiv:2410.20094`), under standard
Lean axioms.

## Main definitions

* `Papers.arxiv_2410_20094.concatCols`: horizontal block concatenation `[A B]` of two matrices
  with the same row index set.
* `Papers.arxiv_2410_20094.glEquivRankFinset`: equivalence between `GL_n(F)` and full-rank
  `n × n` matrices over `F`.
* `Papers.arxiv_2410_20094.quadrantRankProb`: the probability `P_n(s, t, r)` that the
  upper-left `s × t` quadrant of a uniformly random nonsingular `n × n` matrix has rank `r`.

## Main results

* `card_GL_eq_rankFinset`, `card_GL_eq_prod`: cardinality formulas for `GL_n(F)`.
* `card_extend_quadrant` (`lem:extend-quadrant`): counting full-row-rank extensions `[A B]`.
* `rank_rankNormalForm`: rank of the canonical block matrix `I_s`.
* `quadrantRankProb_eq_zero_of_gt`, `quadrantRankProb_eq_zero_of_lt`, `quadrantRankProb_eq`,
  `quadrantRankProb_explicit`, `quadrantRankProb_poly`, `quadrantRankProb_le` (`lem:probquadrant`).
-/

public section

namespace Papers.arxiv_2410_20094

open Finset Module Matrix

/-! ### Section 3.1: The `P_n` function -/

section QuadrantRankProb

/-- Horizontal concatenation `[A B]` of two matrices with the same row index type. -/
@[expose] def concatCols {F : Type*} {s t m : ℕ}
    (A : Matrix (Fin s) (Fin t) F) (B : Matrix (Fin s) (Fin m) F) :
    Matrix (Fin s) (Fin t ⊕ Fin m) F :=
  Matrix.of fun i ↦ Sum.elim (A i) (B i)

/-- Left-block entry formula for `concatCols`. -/
theorem concatCols_apply_inl {F : Type*} {s t m : ℕ}
    (A : Matrix (Fin s) (Fin t) F) (B : Matrix (Fin s) (Fin m) F) (i : Fin s) (j : Fin t) :
    concatCols A B i (Sum.inl j) = A i j := rfl

/-- Right-block entry formula for `concatCols`. -/
theorem concatCols_apply_inr {F : Type*} {s t m : ℕ}
    (A : Matrix (Fin s) (Fin t) F) (B : Matrix (Fin s) (Fin m) F) (i : Fin s) (j : Fin m) :
    concatCols A B i (Sum.inr j) = B i j := rfl

/-- Probability `P_n(s, t, r)` (`def:P_n`, `ff-rank.tex:2620`) that `I_s X I_t` has rank `r`
for a uniformly random nonsingular `n × n` matrix `X ∈ GL_n(F)`. -/
@[expose] noncomputable def quadrantRankProb (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (n s t r : ℕ) : ℝ :=
  (#{X : Matrix.GeneralLinearGroup (Fin n) F |
      (rankNormalForm F n n s * (X : Matrix (Fin n) (Fin n) F) *
        rankNormalForm F n n t).rank = r} : ℝ) /
    (Fintype.card (Matrix.GeneralLinearGroup (Fin n) F) : ℝ)

/-- Ratio formula for `quadrantRankProb`. -/
theorem quadrantRankProb_eq_div (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (n s t r : ℕ) :
    quadrantRankProb F n s t r =
      (#{X : Matrix.GeneralLinearGroup (Fin n) F |
          (rankNormalForm F n n s * (X : Matrix (Fin n) (Fin n) F) *
            rankNormalForm F n n t).rank = r} : ℝ) /
        (Fintype.card (Matrix.GeneralLinearGroup (Fin n) F) : ℝ) := rfl

/-- Equivalence between `GL_n(F)` and full-rank `n × n` matrices over `F`. -/
@[expose] noncomputable def glEquivRankFinset (F : Type*) [Field F] [Fintype F]
    (n : ℕ) :
    Matrix.GeneralLinearGroup (Fin n) F ≃ {M : Matrix (Fin n) (Fin n) F // M.rank = n} where
  toFun U := ⟨(U : Matrix (Fin n) (Fin n) F), by
    have h1 : ((U : Matrix (Fin n) (Fin n) F) * (1 : Matrix (Fin n) (Fin n) F)).rank =
        (1 : Matrix (Fin n) (Fin n) F).rank := by
      have hUinv : ((U⁻¹ : Matrix.GeneralLinearGroup (Fin n) F) : Matrix (Fin n) (Fin n) F) *
          (U : Matrix (Fin n) (Fin n) F) = 1 := Units.inv_mul U
      have hinj : Function.Injective (U : Matrix (Fin n) (Fin n) F).mulVecLin := fun v₁ v₂ hv ↦ by
        have h := congrArg (fun w ↦
          ((U⁻¹ : Matrix.GeneralLinearGroup (Fin n) F) : Matrix (Fin n) (Fin n) F) *ᵥ w) hv
        simp only [Matrix.mulVecLin_apply] at h
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hUinv, Matrix.one_mulVec,
          Matrix.one_mulVec] at h
        exact h
      change finrank F (LinearMap.range ((U : Matrix (Fin n) (Fin n) F) * 1).mulVecLin) =
        finrank F (LinearMap.range (1 : Matrix (Fin n) (Fin n) F).mulVecLin)
      rw [Matrix.mulVecLin_mul, LinearMap.range_comp]
      exact (Submodule.equivMapOfInjective _ hinj _).finrank_eq.symm
    rw [Matrix.mul_one] at h1
    simpa [Matrix.rank_one] using h1⟩
  invFun M :=
    have hsurj : Function.Surjective M.1.mulVecLin := by
      rw [← LinearMap.range_eq_top]
      exact Submodule.eq_top_of_finrank_eq (by simpa [Matrix.rank, finrank_fin_fun] using M.2)
    have hbij : Function.Bijective M.1.mulVecLin :=
      ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩
    let e := LinearEquiv.ofBijective M.1.mulVecLin hbij
    let V : Matrix (Fin n) (Fin n) F := LinearMap.toMatrix' e.symm.toLinearMap
    have hMV : M.1 * V = 1 := by
      rw [← LinearMap.toMatrix'_toLin' M.1, ← LinearMap.toMatrix'_mul]
      have hcomp : M.1.toLin' * e.symm.toLinearMap = 1 := by
        refine LinearMap.ext fun v ↦ ?_
        change e (e.symm v) = v
        simp
      rw [hcomp, LinearMap.toMatrix'_one]
    have hVM : V * M.1 = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hMV
    ⟨M.1, V, hMV, hVM⟩
  left_inv U := by ext i j; rfl
  right_inv M := by ext i j; rfl

/-- Cardinality of `GL_n(F)` equals `|M_n^{n,n}| = ∏_{i < n} (q^n - q^i)`. -/
theorem card_GL_eq_rankFinset (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) :
    Fintype.card (Matrix.GeneralLinearGroup (Fin n) F) =
      (Matrix.rankFinset (Fin n) (Fin n) F n).card := by
  have h1 := Fintype.card_congr (glEquivRankFinset F n)
  rw [h1, Fintype.card_subtype]
  congr 1
  ext M
  simp [Matrix.mem_rankFinset]

/-- Cardinality of `GL_n(F)` as a real product `∏_{i < n} (q^n - q^i)`. -/
theorem card_GL_eq_prod (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) :
    (Fintype.card (Matrix.GeneralLinearGroup (Fin n) F) : ℝ) =
      ∏ i ∈ Finset.range n, ((Fintype.card F : ℝ) ^ n - (Fintype.card F : ℝ) ^ i) := by
  rw [card_GL_eq_rankFinset, card_rankFinset_eq_qBinom_mul F (n := n) (m := n) (r := n) (by omega)]
  have hq : 1 < (Fintype.card F : ℝ) := by
    exact_mod_cast Fintype.one_lt_card (α := F)
  rw [qBinom_self hq (Nat.cast_nonneg n), one_mul]

/-- **Extending a matrix to full row rank** (`lem:extend-quadrant`, `ff-rank.tex:2635`):
for any `A : Matrix (Fin s) (Fin t) F` of rank `r ≤ min s t`, the number of matrices
`B : Matrix (Fin s) (Fin m) F` such that `concatCols A B` has rank `s` equals
`q^(r * m) * |M_{s-r}^{s-r, m}|`. -/
theorem card_extend_quadrant {F : Type*} [Field F] [Fintype F]
    {s t r m : ℕ} (A : Matrix (Fin s) (Fin t) F) (hA : A.rank = r) :
    #{B : Matrix (Fin s) (Fin m) F | (concatCols A B).rank = s} =
      (Fintype.card F) ^ (r * m) * (Matrix.rankFinset (Fin (s - r)) (Fin m) F (s - r)).card := by
  classical
  set R : Submodule F (Fin s → F) := LinearMap.range A.mulVecLin
  have hRdim : finrank F R = r := hA
  have hrs : r ≤ s := by
    simpa [hRdim, finrank_fin_fun] using Submodule.finrank_le R
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl R
  have hWdim : finrank F W = s - r := by
    have h := Submodule.finrank_add_eq_of_isCompl hW
    simp only [finrank_fin_fun] at h
    omega
  let eR : R ≃ₗ[F] (Fin r → F) := (finBasisOfFinrankEq F R hRdim).equivFun
  let eW : W ≃ₗ[F] (Fin (s - r) → F) := (finBasisOfFinrankEq F W hWdim).equivFun
  let eSplit : (Fin s → F) ≃ₗ[F] (Fin r → F) × (Fin (s - r) → F) :=
    (Submodule.prodEquivOfIsCompl R W hW).symm.trans (eR.prodCongr eW)
  let eMat : Matrix (Fin s) (Fin m) F ≃
      Matrix (Fin r) (Fin m) F × Matrix (Fin (s - r)) (Fin m) F :=
    { toFun := fun B ↦
        (Matrix.of fun i j ↦ (eSplit (fun k ↦ B k j)).1 i,
         Matrix.of fun i j ↦ (eSplit (fun k ↦ B k j)).2 i)
      invFun := fun P ↦
        Matrix.of fun k j ↦ eSplit.symm (fun i ↦ P.1 i j, fun i ↦ P.2 i j) k
      left_inv := fun B ↦ by
        ext k j
        simp only [Matrix.of_apply]
        have h := eSplit.symm_apply_apply (fun l ↦ B l j)
        exact congrFun h k
      right_inv := fun P ↦ by
        apply Prod.ext <;> ext i j <;> simp only [Matrix.of_apply]
        · have h := eSplit.apply_symm_apply (fun a ↦ P.1 a j, fun a ↦ P.2 a j)
          exact congrFun (congrArg Prod.fst h) i
        · have h := eSplit.apply_symm_apply (fun a ↦ P.1 a j, fun a ↦ P.2 a j)
          exact congrFun (congrArg Prod.snd h) i }
  have hrange_fromCols (B : Matrix (Fin s) (Fin m) F) :
      LinearMap.range (concatCols A B).mulVecLin = R ⊔ LinearMap.range B.mulVecLin := by
    ext v
    simp only [LinearMap.mem_range, Submodule.mem_sup, R]
    constructor
    · rintro ⟨w, rfl⟩
      refine ⟨A.mulVecLin (fun j ↦ w (Sum.inl j)), ⟨_, rfl⟩,
        B.mulVecLin (fun j ↦ w (Sum.inr j)), ⟨_, rfl⟩, ?_⟩
      ext i
      simp [Matrix.mulVec, dotProduct, concatCols, Fintype.sum_sum_type]
    · rintro ⟨_, ⟨u, rfl⟩, _, ⟨w, rfl⟩, rfl⟩
      refine ⟨Sum.elim u w, ?_⟩
      ext i
      simp [Matrix.mulVec, dotProduct, concatCols, Fintype.sum_sum_type]
  have hrank_iff (B : Matrix (Fin s) (Fin m) F) :
      (concatCols A B).rank = s ↔ (eMat B).2.rank = s - r := by
    have htop_iff : (concatCols A B).rank = s ↔
        LinearMap.range (concatCols A B).mulVecLin = ⊤ := by
      constructor
      · intro h
        exact Submodule.eq_top_of_finrank_eq (by simpa [Matrix.rank, finrank_fin_fun] using h)
      · intro h
        change finrank F (LinearMap.range (concatCols A B).mulVecLin) = s
        rw [h, finrank_top, finrank_fin_fun]
    have htop2_iff : (eMat B).2.rank = s - r ↔ LinearMap.range (eMat B).2.mulVecLin = ⊤ := by
      constructor
      · intro h
        exact Submodule.eq_top_of_finrank_eq (by simpa [Matrix.rank, finrank_fin_fun] using h)
      · intro h
        change finrank F (LinearMap.range (eMat B).2.mulVecLin) = s - r
        rw [h, finrank_top, finrank_fin_fun]
    rw [htop_iff, htop2_iff, hrange_fromCols]
    have hmap_R : R.map eSplit.toLinearMap =
        LinearMap.range (LinearMap.inl F (Fin r → F) (Fin (s - r) → F)) := by
      ext ⟨u, v⟩
      simp only [Submodule.mem_map, LinearEquiv.coe_coe, LinearMap.mem_range, LinearMap.inl_apply]
      constructor
      · rintro ⟨x, hx, hEq⟩
        have hx0 : (eSplit x).2 = 0 := by
          have hsub : (Submodule.prodEquivOfIsCompl R W hW).symm x = (⟨x, hx⟩, 0) := by
            apply (Submodule.prodEquivOfIsCompl R W hW).injective
            rw [LinearEquiv.apply_symm_apply]
            change x = x + 0
            simp
          simp [eSplit, hsub]
        rw [← hEq]
        exact ⟨(eSplit x).1, Prod.ext rfl hx0.symm⟩
      · rintro ⟨u', hEq⟩
        have hu : u' = u := congrArg Prod.fst hEq
        have hv : (0 : Fin (s - r) → F) = v := congrArg Prod.snd hEq
        subst hu hv
        refine ⟨(eR.symm u').1, (eR.symm u').2, ?_⟩
        have hsub : (Submodule.prodEquivOfIsCompl R W hW).symm (eR.symm u').1 =
            (eR.symm u', 0) := by
          apply (Submodule.prodEquivOfIsCompl R W hW).injective
          rw [LinearEquiv.apply_symm_apply]
          change (eR.symm u').1 = (eR.symm u').1 + 0
          simp
        simp [eSplit, hsub]
    have hcomp_B : (LinearMap.snd F (Fin r → F) (Fin (s - r) → F)).comp
        (eSplit.toLinearMap.comp B.mulVecLin) = (eMat B).2.mulVecLin := by
      refine LinearMap.ext fun w ↦ funext fun i ↦ ?_
      have hBvec : B.mulVecLin w = ∑ j : Fin m, w j • (fun k ↦ B k j) := by
        ext k; simp [Matrix.mulVec, dotProduct, mul_comm]
      simp only [LinearMap.comp_apply, LinearMap.snd_apply, LinearEquiv.coe_coe, hBvec, map_sum,
        map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      simp [eMat, Matrix.mulVec, dotProduct, mul_comm]
    constructor
    · intro htop
      rw [Submodule.eq_top_iff']
      intro v
      have hv : eSplit.symm (0, v) ∈ R ⊔ LinearMap.range B.mulVecLin := by rw [htop]; trivial
      obtain ⟨x, hx, y, ⟨w, rfl⟩, hxy⟩ := Submodule.mem_sup.mp hv
      have h2 := congrArg (fun z ↦ (eSplit z).2) hxy
      simp only [map_add, Prod.snd_add, LinearEquiv.apply_symm_apply] at h2
      have hx2 : (eSplit x).2 = 0 := by
        have hmem : eSplit x ∈ R.map eSplit.toLinearMap := ⟨x, hx, rfl⟩
        rw [hmap_R] at hmem
        obtain ⟨u, hu⟩ := hmem
        exact (congrArg Prod.snd hu).symm
      rw [hx2, zero_add] at h2
      refine ⟨w, ?_⟩
      rw [← hcomp_B]
      simpa using h2
    · intro htop
      rw [Submodule.eq_top_iff']
      intro z
      have hz2 : (eSplit z).2 ∈ LinearMap.range (eMat B).2.mulVecLin := by rw [htop]; trivial
      obtain ⟨w, hw⟩ := hz2
      rw [← hcomp_B] at hw
      have hdiff : (eSplit (z - B.mulVecLin w)).2 = 0 := by
        simp only [map_sub, Prod.snd_sub]
        exact sub_eq_zero.mpr (by simpa using hw.symm)
      have hmemR : z - B.mulVecLin w ∈ R := by
        have hm : eSplit (z - B.mulVecLin w) ∈ R.map eSplit.toLinearMap := by
          rw [hmap_R]
          exact ⟨(eSplit (z - B.mulVecLin w)).1, Prod.ext rfl hdiff.symm⟩
        obtain ⟨x, hx, hEq⟩ := hm
        rwa [eSplit.injective hEq] at hx
      rw [show z = (z - B.mulVecLin w) + B.mulVecLin w by abel]
      exact Submodule.add_mem_sup hmemR ⟨w, rfl⟩
  have hbij :
      #{B : Matrix (Fin s) (Fin m) F | (concatCols A B).rank = s} =
      (Finset.univ ×ˢ Matrix.rankFinset (Fin (s - r)) (Fin m) F (s - r) :
        Finset (Matrix (Fin r) (Fin m) F × Matrix (Fin (s - r)) (Fin m) F)).card := by
    refine Finset.card_bij (fun B _ ↦ eMat B) (fun B hB ↦ ?_) (fun B₁ _ B₂ _ h ↦ eMat.injective h)
      (fun P hP ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB
      simp only [Finset.mem_product, Finset.mem_univ, true_and, Matrix.mem_rankFinset]
      exact (hrank_iff B).mp hB
    · simp only [Finset.mem_product, Finset.mem_univ, true_and, Matrix.mem_rankFinset] at hP
      refine ⟨eMat.symm P, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eMat.apply_symm_apply P⟩
      rw [hrank_iff, eMat.apply_symm_apply]
      exact hP
  rw [hbij, Finset.card_product, Finset.card_univ]
  congr 1
  rw [show Fintype.card (Matrix (Fin r) (Fin m) F) = Fintype.card (Fin r → Fin m → F) from
      Fintype.card_congr (Equiv.refl _),
    Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm]

/-- The rank of `I_s X I_t` equals the rank of the upper-left `s × t` submatrix of `X`. -/
private theorem rank_quadrant_eq_submatrix {F : Type*} [Field F] {n s t : ℕ}
    (hs : s ≤ n) (ht : t ≤ n) (X : Matrix (Fin n) (Fin n) F) :
    (rankNormalForm F n n s * X * rankNormalForm F n n t).rank =
      (X.submatrix (Fin.castLE hs) (Fin.castLE ht)).rank := by
  let P := rankNormalForm F n n s * X * rankNormalForm F n n t
  let Q := X.submatrix (Fin.castLE hs) (Fin.castLE ht)
  have hP_entry (i j : Fin n) :
      P i j = if i.1 < s ∧ j.1 < t then X i j else 0 := by
    simp only [P, Matrix.mul_apply, rankNormalForm_apply]
    have hinner (k : Fin n) :
        (∑ l : Fin n, (if i.1 = l.1 ∧ i.1 < s then (1 : F) else 0) * X l k) =
        if i.1 < s then X i k else 0 := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro l _ hli
        have hne : i.1 ≠ l.1 := fun h ↦ hli (Fin.ext h).symm
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ i) h
    simp_rw [hinner]
    rw [Finset.sum_eq_single j]
    · by_cases hi : i.1 < s <;> by_cases hj : j.1 < t <;> simp [hi, hj]
    · intro k _ hkj
      have hne : k.1 ≠ j.1 := fun h ↦ hkj (Fin.ext h)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ j) h
  let ι : (Fin s → F) →ₗ[F] (Fin n → F) :=
    { toFun := fun v i ↦ if h : i.1 < s then v ⟨i.1, h⟩ else 0
      map_add' := fun u v ↦ by ext i; by_cases h : i.1 < s <;> simp [h]
      map_smul' := fun c v ↦ by ext i; by_cases h : i.1 < s <;> simp [h] }
  have hι_inj : Function.Injective ι := fun u v huv ↦ by
    ext i
    have h := congrFun huv (Fin.castLE hs i)
    simp only [ι, LinearMap.coe_mk, AddHom.coe_mk, Fin.val_castLE, i.2, ↓reduceDIte, Fin.eta] at h
    exact h
  have hrange : LinearMap.range P.mulVecLin = (LinearMap.range Q.mulVecLin).map ι := by
    ext w
    simp only [LinearMap.mem_range, Submodule.mem_map]
    constructor
    · rintro ⟨v, rfl⟩
      refine ⟨Q.mulVecLin (fun j : Fin t ↦ v (Fin.castLE ht j)), ⟨_, rfl⟩, ?_⟩
      ext i
      simp only [ι, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVecLin_apply, Matrix.mulVec,
        dotProduct, Q, Matrix.submatrix_apply, hP_entry]
      split_ifs with hi
      · have hsplit :
            ∑ j : Fin n, (if i.1 < s ∧ j.1 < t then X i j else 0) * v j =
            ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < t), X i j * v j := by
          simp only [hi, true_and, ite_mul, zero_mul]
          rw [← Finset.sum_filter]
        rw [hsplit]
        refine Finset.sum_bij (fun j _ ↦ Fin.castLE ht j) (fun j _ ↦ ?_)
          (fun _ _ _ _ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h)) (fun j hj ↦ ?_)
          (fun j _ ↦ by
            have hi' : Fin.castLE hs ⟨i.1, hi⟩ = i := Fin.ext rfl
            rw [hi'])
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩
        · have hjt := (Finset.mem_filter.mp hj).2
          exact ⟨⟨j.1, hjt⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · symm
        refine Finset.sum_eq_zero fun j _ ↦ by simp [hi]
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      refine ⟨fun j : Fin n ↦ if h : j.1 < t then u ⟨j.1, h⟩ else 0, ?_⟩
      ext i
      simp only [ι, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVecLin_apply, Matrix.mulVec,
        dotProduct, Q, Matrix.submatrix_apply, hP_entry]
      split_ifs with hi
      · have hsplit :
            ∑ j : Fin n, (if i.1 < s ∧ j.1 < t then X i j else 0) *
              (if h : j.1 < t then u ⟨j.1, h⟩ else 0) =
            ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < t),
              X i j * (if h : j.1 < t then u ⟨j.1, h⟩ else 0) := by
          simp only [hi, true_and, ite_mul, zero_mul]
          rw [← Finset.sum_filter]
        rw [hsplit]
        refine Finset.sum_bij (fun j hj ↦ ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun j₁ _ j₂ _ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h))
          (fun j _ ↦ ⟨Fin.castLE ht j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩,
            Fin.ext rfl⟩)
          (fun j hj ↦ by
            have hjt := (Finset.mem_filter.mp hj).2
            have hi' : Fin.castLE hs ⟨i.1, hi⟩ = i := Fin.ext rfl
            have hj' : Fin.castLE ht ⟨j.1, hjt⟩ = j := Fin.ext rfl
            simp [hjt, hi', hj'])
      · refine Finset.sum_eq_zero fun j _ ↦ by simp [hi]
  change finrank F (LinearMap.range P.mulVecLin) = finrank F (LinearMap.range Q.mulVecLin)
  rw [hrange]
  exact (Submodule.equivMapOfInjective ι hι_inj _).finrank_eq.symm

/-- `rankNormalForm F n n s` has rank `s` when `s ≤ n`. -/
theorem rank_rankNormalForm (F : Type*) [Field F] {n s : ℕ} (hs : s ≤ n) :
    (rankNormalForm F n n s).rank = s := by
  have h1 := rank_quadrant_eq_submatrix hs le_rfl (1 : Matrix (Fin n) (Fin n) F)
  have hmul : rankNormalForm F n n s * (1 : Matrix (Fin n) (Fin n) F) *
      rankNormalForm F n n n = rankNormalForm F n n s := by
    rw [Matrix.mul_one]
    have hIn : rankNormalForm F n n n = 1 := by
      ext i j; simp [rankNormalForm_apply, Matrix.one_apply, Fin.ext_iff]
    rw [hIn, Matrix.mul_one]
  rw [hmul] at h1
  rw [h1]
  have hQ : (1 : Matrix (Fin n) (Fin n) F).submatrix (Fin.castLE hs) (Fin.castLE le_rfl) =
      rankNormalForm F s n s := by
    ext i j; simp [Matrix.one_apply, rankNormalForm_apply, Fin.ext_iff]
  rw [hQ]
  have hsurj : Function.Surjective (rankNormalForm F s n s).mulVecLin := fun v ↦ by
    refine ⟨fun j ↦ if h : j.1 < s then v ⟨j.1, h⟩ else 0, ?_⟩
    ext i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, rankNormalForm_apply]
    rw [Finset.sum_eq_single (Fin.castLE hs i)]
    · simp [i.2]
    · intro j _ hji
      have hne : i.1 ≠ j.1 := fun h ↦ hji (Fin.ext h.symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  change finrank F (LinearMap.range (rankNormalForm F s n s).mulVecLin) = s
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, finrank_fin_fun]

/-- **Properties of `P_n(s, t, r)` — part 1** (`lem:probquadrant` (1), `ff-rank.tex:2686`):
`P_n(s, t, r) = 0` when `r > min s t`. -/
theorem quadrantRankProb_eq_zero_of_gt (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {n s t r : ℕ} (hs : s ≤ n) (ht : t ≤ n) (hr : min s t < r) :
    quadrantRankProb F n s t r = 0 := by
  unfold quadrantRankProb
  have hemp :
      #{X : Matrix.GeneralLinearGroup (Fin n) F |
          (rankNormalForm F n n s * (X : Matrix (Fin n) (Fin n) F) *
            rankNormalForm F n n t).rank = r} = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro X _
    rw [rank_quadrant_eq_submatrix hs ht]
    have hle1 : ((X : Matrix (Fin n) (Fin n) F).submatrix
        (Fin.castLE hs) (Fin.castLE ht)).rank ≤ s := by
      simpa [Matrix.rank, finrank_fin_fun] using Submodule.finrank_le
        (LinearMap.range ((X : Matrix (Fin n) (Fin n) F).submatrix
          (Fin.castLE hs) (Fin.castLE ht)).mulVecLin)
    have hle2 : ((X : Matrix (Fin n) (Fin n) F).submatrix
        (Fin.castLE hs) (Fin.castLE ht)).rank ≤ t := by
      simpa [Matrix.rank, finrank_fin_fun] using
        LinearMap.finrank_range_le ((X : Matrix (Fin n) (Fin n) F).submatrix
          (Fin.castLE hs) (Fin.castLE ht)).mulVecLin
    omega
  rw [hemp]; simp

/-- **Properties of `P_n(s, t, r)` — part 1b** (`lem:probquadrant` (1), `ff-rank.tex:2686`):
`P_n(s, t, r) = 0` when `r + n < s + t`. -/
theorem quadrantRankProb_eq_zero_of_lt (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {n s t r : ℕ} (hs : s ≤ n) (ht : t ≤ n) (hr : r + n < s + t) :
    quadrantRankProb F n s t r = 0 := by
  unfold quadrantRankProb
  have hemp :
      #{X : Matrix.GeneralLinearGroup (Fin n) F |
          (rankNormalForm F n n s * (X : Matrix (Fin n) (Fin n) F) *
            rankNormalForm F n n t).rank = r} = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro X _
    have h1 := sylvester_rank_ineq (rankNormalForm F n n s)
      ((X : Matrix (Fin n) (Fin n) F) * rankNormalForm F n n t)
    have h2 : ((X : Matrix (Fin n) (Fin n) F) * rankNormalForm F n n t).rank = t := by
      have hXinv : ((X⁻¹ : Matrix.GeneralLinearGroup (Fin n) F) : Matrix (Fin n) (Fin n) F) *
          (X : Matrix (Fin n) (Fin n) F) = 1 := Units.inv_mul X
      have hinj : Function.Injective (X : Matrix (Fin n) (Fin n) F).mulVecLin := fun v₁ v₂ hv ↦ by
        have h := congrArg (fun w ↦
          ((X⁻¹ : Matrix.GeneralLinearGroup (Fin n) F) : Matrix (Fin n) (Fin n) F) *ᵥ w) hv
        simp only [Matrix.mulVecLin_apply] at h
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hXinv, Matrix.one_mulVec,
          Matrix.one_mulVec] at h
        exact h
      change finrank F (LinearMap.range ((X : Matrix (Fin n) (Fin n) F) *
          rankNormalForm F n n t).mulVecLin) = t
      rw [Matrix.mulVecLin_mul, LinearMap.range_comp,
        (Submodule.equivMapOfInjective _ hinj _).finrank_eq.symm]
      exact rank_rankNormalForm F ht
    rw [rank_rankNormalForm F hs, h2, ← Matrix.mul_assoc] at h1
    omega
  rw [hemp]; simp

/-- **Exact closed form for `P_n(s, t, r)`** (`lem:probquadrant` (2), `ff-rank.tex:2687`):
for `s, t ≤ n`,
`P_n(s, t, r) = q^(r*(n-t)) * |M_r^{s, t}| * |M_{s-r}^{s-r, n-t}| / ∏_{i < s} (q^n - q^i)`. -/
theorem quadrantRankProb_eq (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {n s t r : ℕ} (hs : s ≤ n) (ht : t ≤ n) :
    quadrantRankProb F n s t r =
      (Fintype.card F : ℝ) ^ (r * (n - t)) *
        ((Matrix.rankFinset (Fin s) (Fin t) F r).card : ℝ) *
        ((Matrix.rankFinset (Fin (s - r)) (Fin (n - t)) F (s - r)).card : ℝ) /
        ∏ i ∈ Finset.range s, ((Fintype.card F : ℝ) ^ n - (Fintype.card F : ℝ) ^ i) := by
  classical
  set q : ℝ := (Fintype.card F : ℝ)
  have hq : 1 < q := by dsimp only [q]; exact_mod_cast Fintype.one_lt_card (α := F)
  have hden_pos : 0 < ∏ i ∈ Finset.range s, (q ^ n - q ^ i) :=
    Finset.prod_pos fun i hi ↦ sub_pos.mpr (pow_lt_pow_right₀ hq
      (lt_of_lt_of_le (Finset.mem_range.mp hi) hs))
  by_cases hgt : min s t < r
  · rw [quadrantRankProb_eq_zero_of_gt F hs ht hgt]
    have hemp : (Matrix.rankFinset (Fin s) (Fin t) F r).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro A hA
      rw [Matrix.mem_rankFinset] at hA
      have h1 : A.rank ≤ s := by
        simpa [Matrix.rank, finrank_fin_fun] using
          Submodule.finrank_le (LinearMap.range A.mulVecLin)
      have h2 : A.rank ≤ t := by
        simpa [Matrix.rank, finrank_fin_fun] using LinearMap.finrank_range_le A.mulVecLin
      omega
    simp [hemp]
  push Not at hgt
  let eRow : Fin s ⊕ Fin (n - s) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hs))
  let eCol : Fin t ⊕ Fin (n - t) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' ht))
  have heRow_inl (i : Fin s) : eRow (Sum.inl i) = Fin.castLE hs i :=
    Fin.ext (by simp [eRow, finSumFinEquiv])
  have heCol_inl (j : Fin t) : eCol (Sum.inl j) = Fin.castLE ht j :=
    Fin.ext (by simp [eCol, finSumFinEquiv])
  have hcount :
      #{X : Matrix.GeneralLinearGroup (Fin n) F |
          (rankNormalForm F n n s * (X : Matrix (Fin n) (Fin n) F) *
            rankNormalForm F n n t).rank = r} =
      (Matrix.rankFinset (Fin s) (Fin t) F r).card *
        ((Fintype.card F) ^ (r * (n - t)) *
          (Matrix.rankFinset (Fin (s - r)) (Fin (n - t)) F (s - r)).card) *
        ((Fintype.card F) ^ (s * (n - s)) *
          (Matrix.rankFinset (Fin (n - s)) (Fin (n - s)) F (n - s)).card) := by
    have hstep0 :
        #{X : Matrix.GeneralLinearGroup (Fin n) F |
            (rankNormalForm F n n s * (X : Matrix (Fin n) (Fin n) F) *
              rankNormalForm F n n t).rank = r} =
        #{X : Matrix (Fin n) (Fin n) F |
            X.rank = n ∧ (X.submatrix (Fin.castLE hs) (Fin.castLE ht)).rank = r} := by
      refine Finset.card_bij (fun U _ ↦ (U : Matrix (Fin n) (Fin n) F))
        (fun U hU ↦ ?_) (fun U₁ _ U₂ _ h ↦ Units.ext h) (fun X hX ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU ⊢
        rw [rank_quadrant_eq_submatrix hs ht] at hU
        exact ⟨(glEquivRankFinset F n U).2, hU⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hX
        refine ⟨(glEquivRankFinset F n).symm ⟨X, hX.1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · have hcoe : (((glEquivRankFinset F n).symm ⟨X, hX.1⟩ :
              Matrix.GeneralLinearGroup (Fin n) F) : Matrix (Fin n) (Fin n) F) = X := rfl
          rw [hcoe, rank_quadrant_eq_submatrix hs ht]
          exact hX.2
        · rfl
    rw [hstep0]
    let splitRows : Matrix (Fin n) (Fin n) F ≃
        Matrix (Fin s) (Fin n) F × Matrix (Fin (n - s)) (Fin n) F :=
      { toFun := fun X ↦
          (X.submatrix (eRow ∘ Sum.inl) id, X.submatrix (eRow ∘ Sum.inr) id)
        invFun := fun P ↦ Matrix.of fun i j ↦
          match eRow.symm i with
          | Sum.inl a => P.1 a j
          | Sum.inr b => P.2 b j
        left_inv := fun X ↦ by
          ext i j; simp only [Matrix.of_apply]
          cases h : eRow.symm i with
          | inl a =>
            have : eRow (Sum.inl a) = i := by rw [← h, Equiv.apply_symm_apply]
            simp [this]
          | inr b =>
            have : eRow (Sum.inr b) = i := by rw [← h, Equiv.apply_symm_apply]
            simp [this]
        right_inv := fun P ↦ by
          apply Prod.ext <;> ext i j <;> simp }
    have hrank_split (P : Matrix (Fin s) (Fin n) F × Matrix (Fin (n - s)) (Fin n) F) :
        (splitRows.symm P).rank = n ↔
          P.1.rank = s ∧ (concatCols P.1ᵀ P.2ᵀ).rank = n := by
      have hT : (splitRows.symm P)ᵀ =
          (concatCols P.1ᵀ P.2ᵀ).submatrix id eRow.symm := by
        ext j i
        simp only [Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, splitRows,
          Equiv.coe_fn_symm_mk, Matrix.of_apply]
        cases h : eRow.symm i <;> simp [concatCols]
      have hrank_eq : (splitRows.symm P).rank = (concatCols P.1ᵀ P.2ᵀ).rank := by
        rw [← Matrix.rank_transpose, hT]
        change finrank F (LinearMap.range ((concatCols P.1ᵀ P.2ᵀ).submatrix
            id eRow.symm).mulVecLin) =
          finrank F (LinearMap.range (concatCols P.1ᵀ P.2ᵀ).mulVecLin)
        exact congrArg (fun S : Submodule F (Fin n → F) ↦ finrank F S) (by
          ext v
          simp only [LinearMap.mem_range]
          constructor
          · rintro ⟨w, rfl⟩
            refine ⟨w ∘ eRow, ?_⟩
            ext j
            simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
              id_eq, Function.comp_apply]
            exact Fintype.sum_equiv eRow _ _ (fun k ↦ by simp)
          · rintro ⟨w, rfl⟩
            refine ⟨w ∘ eRow.symm, ?_⟩
            ext j
            simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
              id_eq, Function.comp_apply]
            exact Fintype.sum_equiv eRow.symm _ _ (fun k ↦ by simp))
      rw [hrank_eq]
      constructor
      · intro hn
        refine ⟨?_, hn⟩
        have hle_s : P.1.rank ≤ s := by
          simpa [Matrix.rank, finrank_fin_fun] using Submodule.finrank_le
            (LinearMap.range P.1.mulVecLin)
        have hsup : LinearMap.range (concatCols P.1ᵀ P.2ᵀ).mulVecLin =
            LinearMap.range P.1ᵀ.mulVecLin ⊔ LinearMap.range P.2ᵀ.mulVecLin := by
          ext v
          simp only [LinearMap.mem_range, Submodule.mem_sup]
          constructor
          · rintro ⟨w, rfl⟩
            refine ⟨P.1ᵀ.mulVecLin (w ∘ Sum.inl), ⟨_, rfl⟩,
              P.2ᵀ.mulVecLin (w ∘ Sum.inr), ⟨_, rfl⟩, ?_⟩
            ext j
            simp [Matrix.mulVec, Matrix.vecMul, dotProduct, concatCols, Fintype.sum_sum_type,
              mul_comm]
          · rintro ⟨_, ⟨u, rfl⟩, _, ⟨w, rfl⟩, rfl⟩
            refine ⟨Sum.elim u w, ?_⟩
            ext j
            simp [Matrix.mulVec, Matrix.vecMul, dotProduct, concatCols, Fintype.sum_sum_type,
              mul_comm]
        have hdim_le : (concatCols P.1ᵀ P.2ᵀ).rank ≤ P.1ᵀ.rank + P.2ᵀ.rank := by
          change finrank F (LinearMap.range (concatCols P.1ᵀ P.2ᵀ).mulVecLin) ≤ _
          rw [hsup]
          have hmod := Submodule.finrank_sup_add_finrank_inf_eq
            (LinearMap.range P.1ᵀ.mulVecLin) (LinearMap.range P.2ᵀ.mulVecLin)
          change finrank F (LinearMap.range P.1ᵀ.mulVecLin ⊔ LinearMap.range P.2ᵀ.mulVecLin :
              Submodule F (Fin n → F)) ≤
            finrank F (LinearMap.range P.1ᵀ.mulVecLin) + finrank F (LinearMap.range P.2ᵀ.mulVecLin)
          omega
        have h2_le : P.2ᵀ.rank ≤ n - s := by
          simpa [Matrix.rank, finrank_fin_fun] using LinearMap.finrank_range_le P.2ᵀ.mulVecLin
        rw [Matrix.rank_transpose] at hdim_le
        omega
      · exact And.right
    have hstep1 :
        #{X : Matrix (Fin n) (Fin n) F |
            X.rank = n ∧ (X.submatrix (Fin.castLE hs) (Fin.castLE ht)).rank = r} =
        #{T : Matrix (Fin s) (Fin n) F |
            T.rank = s ∧ (T.submatrix id (Fin.castLE ht)).rank = r} *
          ((Fintype.card F) ^ (s * (n - s)) *
            (Matrix.rankFinset (Fin (n - s)) (Fin (n - s)) F (n - s)).card) := by
      have hcard_pair :
          #{X : Matrix (Fin n) (Fin n) F |
              X.rank = n ∧ (X.submatrix (Fin.castLE hs) (Fin.castLE ht)).rank = r} =
          #{P : Matrix (Fin s) (Fin n) F × Matrix (Fin (n - s)) (Fin n) F |
              (P.1.rank = s ∧ (P.1.submatrix id (Fin.castLE ht)).rank = r) ∧
                (concatCols P.1ᵀ P.2ᵀ).rank = n} := by
        refine Finset.card_bij (fun X _ ↦ splitRows X) (fun X hX ↦ ?_)
          (fun X₁ _ X₂ _ h ↦ splitRows.injective h) (fun P hP ↦ ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hX ⊢
          have hsp := (hrank_split (splitRows X)).mp (by simpa using hX.1)
          have hsub : (splitRows X).1.submatrix id (Fin.castLE ht) =
              X.submatrix (Fin.castLE hs) (Fin.castLE ht) := by
            ext i j; simp [splitRows, heRow_inl]
          exact ⟨⟨hsp.1, hsub.symm ▸ hX.2⟩, hsp.2⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP
          refine ⟨splitRows.symm P, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            splitRows.apply_symm_apply P⟩
          have hsub : (splitRows.symm P).submatrix (Fin.castLE hs) (Fin.castLE ht) =
              P.1.submatrix id (Fin.castLE ht) := by
            ext i j
            simp [splitRows, ← heRow_inl i]
          exact ⟨(hrank_split P).mpr ⟨hP.1.1, hP.2⟩, hsub.symm ▸ hP.1.2⟩
      rw [hcard_pair]
      let STop := Finset.univ.filter fun T : Matrix (Fin s) (Fin n) F ↦
        T.rank = s ∧ (T.submatrix id (Fin.castLE ht)).rank = r
      have hfib := Finset.card_eq_sum_card_fiberwise
        (s := Finset.univ.filter fun P : Matrix (Fin s) (Fin n) F × Matrix (Fin (n - s)) (Fin n) F ↦
          (P.1.rank = s ∧ (P.1.submatrix id (Fin.castLE ht)).rank = r) ∧
            (concatCols P.1ᵀ P.2ᵀ).rank = n)
        (t := STop) (f := Prod.fst) (fun P hP ↦ by
          simp only [STop, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
          exact hP.1)
      rw [hfib]
      have hper (T : Matrix (Fin s) (Fin n) F) (hT : T ∈ STop) :
          (#{P ∈ Finset.univ.filter
              (fun P : Matrix (Fin s) (Fin n) F × Matrix (Fin (n - s)) (Fin n) F ↦
                (P.1.rank = s ∧ (P.1.submatrix id (Fin.castLE ht)).rank = r) ∧
                  (concatCols P.1ᵀ P.2ᵀ).rank = n) | P.1 = T}) =
          (Fintype.card F) ^ (s * (n - s)) *
            (Matrix.rankFinset (Fin (n - s)) (Fin (n - s)) F (n - s)).card := by
        simp only [STop, Finset.mem_filter, Finset.mem_univ, true_and] at hT
        have hbij :
            #{P ∈ Finset.univ.filter
                (fun P : Matrix (Fin s) (Fin n) F × Matrix (Fin (n - s)) (Fin n) F ↦
                  (P.1.rank = s ∧ (P.1.submatrix id (Fin.castLE ht)).rank = r) ∧
                    (concatCols P.1ᵀ P.2ᵀ).rank = n) | P.1 = T} =
            #{B : Matrix (Fin n) (Fin (n - s)) F | (concatCols Tᵀ B).rank = n} := by
          refine Finset.card_bij (fun P _ ↦ P.2ᵀ) (fun P hP ↦ ?_)
            (fun P₁ hP₁ P₂ hP₂ h ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP₁ hP₂
              exact Prod.ext (hP₁.2.trans hP₂.2.symm) (Matrix.transpose_injective h))
            (fun B hB ↦ ?_)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
            rw [← hP.2]; exact hP.1.2
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB
            refine ⟨(T, Bᵀ), ?_, Matrix.transpose_transpose B⟩
            simp [hT, hB]
        rw [hbij]
        exact card_extend_quadrant Tᵀ (by rw [Matrix.rank_transpose, hT.1])
      rw [Finset.sum_congr rfl hper, Finset.sum_const, smul_eq_mul]
    have hstep2 :
        #{T : Matrix (Fin s) (Fin n) F |
            T.rank = s ∧ (T.submatrix id (Fin.castLE ht)).rank = r} =
        (Matrix.rankFinset (Fin s) (Fin t) F r).card *
          ((Fintype.card F) ^ (r * (n - t)) *
            (Matrix.rankFinset (Fin (s - r)) (Fin (n - t)) F (s - r)).card) := by
      let splitCols : Matrix (Fin s) (Fin n) F ≃
          Matrix (Fin s) (Fin t) F × Matrix (Fin s) (Fin (n - t)) F :=
        { toFun := fun T ↦
            (T.submatrix id (eCol ∘ Sum.inl), T.submatrix id (eCol ∘ Sum.inr))
          invFun := fun P ↦ Matrix.of fun i j ↦
            match eCol.symm j with
            | Sum.inl a => P.1 i a
            | Sum.inr b => P.2 i b
          left_inv := fun T ↦ by
            ext i j; simp only [Matrix.of_apply]
            cases h : eCol.symm j with
            | inl a =>
              have : eCol (Sum.inl a) = j := by rw [← h, Equiv.apply_symm_apply]
              simp [this]
            | inr b =>
              have : eCol (Sum.inr b) = j := by rw [← h, Equiv.apply_symm_apply]
              simp [this]
          right_inv := fun P ↦ by
            apply Prod.ext <;> ext i j <;> simp }
      have hrank_cols (P : Matrix (Fin s) (Fin t) F × Matrix (Fin s) (Fin (n - t)) F) :
          (splitCols.symm P).rank = (concatCols P.1 P.2).rank := by
        have hsub : splitCols.symm P = (concatCols P.1 P.2).submatrix id eCol.symm := by
          ext i j
          simp only [splitCols, Equiv.coe_fn_symm_mk, Matrix.of_apply, Matrix.submatrix_apply,
            id_eq]
          cases eCol.symm j <;> simp [concatCols]
        rw [hsub]
        change finrank F (LinearMap.range ((concatCols P.1 P.2).submatrix
            id eCol.symm).mulVecLin) =
          finrank F (LinearMap.range (concatCols P.1 P.2).mulVecLin)
        exact congrArg (fun S : Submodule F (Fin s → F) ↦ finrank F S) (by
          ext v
          simp only [LinearMap.mem_range]
          constructor
          · rintro ⟨w, rfl⟩
            refine ⟨w ∘ eCol, ?_⟩
            ext i
            simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
              id_eq, Function.comp_apply]
            exact Fintype.sum_equiv eCol _ _ (fun k ↦ by simp)
          · rintro ⟨w, rfl⟩
            refine ⟨w ∘ eCol.symm, ?_⟩
            ext i
            simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
              id_eq, Function.comp_apply]
            exact Fintype.sum_equiv eCol.symm _ _ (fun k ↦ by simp))
      have hcard_pair :
          #{T : Matrix (Fin s) (Fin n) F |
              T.rank = s ∧ (T.submatrix id (Fin.castLE ht)).rank = r} =
          #{P : Matrix (Fin s) (Fin t) F × Matrix (Fin s) (Fin (n - t)) F |
              P.1.rank = r ∧ (concatCols P.1 P.2).rank = s} := by
        refine Finset.card_bij (fun T _ ↦ splitCols T) (fun T hT ↦ ?_)
          (fun T₁ _ T₂ _ h ↦ splitCols.injective h) (fun P hP ↦ ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
          have h1 : (splitCols T).1 = T.submatrix id (Fin.castLE ht) := by
            ext i j; simp [splitCols, heCol_inl]
          have h2 : (concatCols (splitCols T).1 (splitCols T).2).rank = T.rank := by
            rw [← hrank_cols, splitCols.symm_apply_apply]
          exact ⟨h1.symm ▸ hT.2, h2.trans hT.1⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP
          refine ⟨splitCols.symm P, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            splitCols.apply_symm_apply P⟩
          have h1 : (splitCols.symm P).submatrix id (Fin.castLE ht) = P.1 := by
            ext i j
            simp only [Matrix.submatrix_apply, id_eq, splitCols, Equiv.coe_fn_symm_mk,
              Matrix.of_apply, ← heCol_inl j, Equiv.symm_apply_apply]
          exact ⟨(hrank_cols P).trans hP.2, h1.symm ▸ hP.1⟩
      rw [hcard_pair]
      have hfib := Finset.card_eq_sum_card_fiberwise
        (s := Finset.univ.filter fun P : Matrix (Fin s) (Fin t) F × Matrix (Fin s) (Fin (n - t)) F ↦
          P.1.rank = r ∧ (concatCols P.1 P.2).rank = s)
        (t := Matrix.rankFinset (Fin s) (Fin t) F r) (f := Prod.fst) (fun P hP ↦ by
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
            Matrix.mem_rankFinset] at hP ⊢
          exact hP.1)
      rw [hfib]
      have hper (A : Matrix (Fin s) (Fin t) F) (hA : A ∈ Matrix.rankFinset (Fin s) (Fin t) F r) :
          #{P ∈ Finset.univ.filter
              (fun P : Matrix (Fin s) (Fin t) F × Matrix (Fin s) (Fin (n - t)) F ↦
                P.1.rank = r ∧ (concatCols P.1 P.2).rank = s) | P.1 = A} =
          (Fintype.card F) ^ (r * (n - t)) *
            (Matrix.rankFinset (Fin (s - r)) (Fin (n - t)) F (s - r)).card := by
        rw [Matrix.mem_rankFinset] at hA
        have hbij :
            #{P ∈ Finset.univ.filter
                (fun P : Matrix (Fin s) (Fin t) F × Matrix (Fin s) (Fin (n - t)) F ↦
                  P.1.rank = r ∧ (concatCols P.1 P.2).rank = s) | P.1 = A} =
            #{B : Matrix (Fin s) (Fin (n - t)) F | (concatCols A B).rank = s} := by
          refine Finset.card_bij (fun P _ ↦ P.2) (fun P hP ↦ ?_)
            (fun P₁ hP₁ P₂ hP₂ h ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP₁ hP₂
              exact Prod.ext (hP₁.2.trans hP₂.2.symm) h)
            (fun B hB ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB
              exact ⟨(A, B), by simp [hA, hB], rfl⟩)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
          rw [← hP.2]; exact hP.1.2
        rw [hbij]
        exact card_extend_quadrant A hA
      rw [Finset.sum_congr rfl hper, Finset.sum_const, smul_eq_mul]
    rw [hstep1, hstep2]
  unfold quadrantRankProb
  rw [hcount, card_GL_eq_prod]
  have htail :
      (q ^ (s * (n - s)) *
        ((Matrix.rankFinset (Fin (n - s)) (Fin (n - s)) F (n - s)).card : ℝ)) =
      ∏ i ∈ Finset.Ico s n, (q ^ n - q ^ i) := by
    rw [card_rankFinset_eq_qBinom_mul F (n := n - s) (m := n - s) (r := n - s) (by omega),
      qBinom_self hq (Nat.cast_nonneg _), one_mul]
    have hpow : q ^ (s * (n - s)) = ∏ _i ∈ Finset.range (n - s), q ^ s := by
      rw [Finset.prod_const, Finset.card_range, ← pow_mul]
    rw [hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_bij (fun i _ ↦ s + i) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ by omega)
      (fun j hj ↦ ?_) (fun i _ ↦ ?_)
    · rw [Finset.mem_range] at hi; rw [Finset.mem_Ico]; omega
    · rw [Finset.mem_Ico] at hj
      exact ⟨j - s, Finset.mem_range.mpr (by omega), by omega⟩
    · rw [mul_sub, ← pow_add, ← pow_add, Nat.add_sub_cancel' hs]
  have hprod_split :
      ∏ i ∈ Finset.range n, (q ^ n - q ^ i) =
        (∏ i ∈ Finset.range s, (q ^ n - q ^ i)) * ∏ i ∈ Finset.Ico s n, (q ^ n - q ^ i) := by
    have hun : Finset.range n = Finset.range s ∪ Finset.Ico s n := by
      ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range s) (Finset.Ico s n) := by
      rw [Finset.disjoint_left]; intro i hi hj
      simp only [Finset.mem_range, Finset.mem_Ico] at hi hj; omega
    rw [hun, Finset.prod_union hdisj]
  have htail_pos : 0 < ∏ i ∈ Finset.Ico s n, (q ^ n - q ^ i) :=
    Finset.prod_pos fun i hi ↦ sub_pos.mpr (pow_lt_pow_right₀ hq (Finset.mem_Ico.mp hi).2)
  push_cast
  have hq_def : (Fintype.card F : ℝ) = q := rfl
  simp only [hq_def]
  rw [hprod_split, ← htail]
  have htail_ne : q ^ (s * (n - s)) *
      ((Matrix.rankFinset (Fin (n - s)) (Fin (n - s)) F (n - s)).card : ℝ) ≠ 0 :=
    htail.symm ▸ htail_pos.ne'
  have hcard_ne : ((Matrix.rankFinset (Fin (n - s)) (Fin (n - s)) F (n - s)).card : ℝ) ≠ 0 :=
    right_ne_zero_of_mul htail_ne
  have hqpow_ne : q ^ (s * (n - s)) ≠ 0 := left_ne_zero_of_mul htail_ne
  field_simp [hden_pos.ne', hcard_ne, hqpow_ne]

/-- **Explicit product formula for `P_n(s, t, r)`** (`eq:P-str-explicit-formula`,
`ff-rank.tex:2725`). -/
theorem quadrantRankProb_explicit (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {n s t r : ℕ} (hs : s ≤ n) (ht : t ≤ n) :
    quadrantRankProb F n s t r =
      (Fintype.card F : ℝ) ^ (r * (n - t)) * qBinom (Fintype.card F : ℝ) s r *
        (∏ i ∈ Finset.range r, ((Fintype.card F : ℝ) ^ t - (Fintype.card F : ℝ) ^ i)) *
        (∏ i ∈ Finset.range (s - r), ((Fintype.card F : ℝ) ^ (n - t) - (Fintype.card F : ℝ) ^ i)) /
        ∏ i ∈ Finset.range s, ((Fintype.card F : ℝ) ^ n - (Fintype.card F : ℝ) ^ i) := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq : 1 < q := by dsimp only [q]; exact_mod_cast Fintype.one_lt_card (α := F)
  by_cases hgt : min s t < r
  · rw [quadrantRankProb_eq_zero_of_gt F hs ht hgt]
    by_cases hrs : s < r
    · rw [qBinom_of_lt q (by omega)]; simp
    · have htr : t < r := by omega
      have hzero : ∏ i ∈ Finset.range r, (q ^ t - q ^ i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.mpr htr) (sub_self _)
      simp [hzero]
  by_cases hlt : r + n < s + t
  · rw [quadrantRankProb_eq_zero_of_lt F hs ht hlt]
    have hzero : ∏ i ∈ Finset.range (s - r), (q ^ (n - t) - q ^ i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.mpr (by omega)) (sub_self _)
    simp [hzero]
  push Not at hgt hlt
  rw [quadrantRankProb_eq F hs ht,
    card_rankFinset_eq_qBinom_mul F (n := s) (m := t) (r := r) hgt,
    card_rankFinset_eq_qBinom_mul F (n := s - r) (m := n - t) (r := s - r) (by omega),
    qBinom_self hq (Nat.cast_nonneg _), one_mul]
  ring

/-- **Polynomiality of `P_n(s, t, r)` in `q^{-t}`** (`lem:probquadrant` (3),
`ff-rank.tex:2688`): for fixed `n, s, r ≤ n`, there is a real polynomial `p` of degree at most `s`
such that `P_n(s, t, r) = p.eval (q^{-t})` for all `t ≤ n`. -/
theorem quadrantRankProb_poly (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {n s r : ℕ} (hs : s ≤ n) :
    ∃ p : Polynomial ℝ, p.degree ≤ s ∧
      ∀ t ≤ n, quadrantRankProb F n s t r = p.eval ((Fintype.card F : ℝ) ^ (-(t : ℤ))) := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq : 1 < q := by dsimp only [q]; exact_mod_cast Fintype.one_lt_card (α := F)
  have hq0 : q ≠ 0 := by linarith
  by_cases hrs : s < r
  · refine ⟨0, by simp, fun t ht ↦ ?_⟩
    rw [Polynomial.eval_zero,
      quadrantRankProb_eq_zero_of_gt F hs ht (lt_of_le_of_lt (min_le_left _ _) hrs)]
  push Not at hrs
  let D : ℝ := ∏ i ∈ Finset.range s, (q ^ n - q ^ i)
  let c : ℝ := q ^ (r * n) * qBinom q s r / D
  let p₁ : Polynomial ℝ := ∏ i ∈ Finset.range r, (1 - Polynomial.C (q ^ i) * Polynomial.X)
  let p₂ : Polynomial ℝ :=
    ∏ i ∈ Finset.range (s - r), (Polynomial.C (q ^ n) * Polynomial.X - Polynomial.C (q ^ i))
  refine ⟨Polynomial.C c * (p₁ * p₂), ?_, fun t ht ↦ ?_⟩
  · have hdegCX (a : ℝ) : (Polynomial.C a * Polynomial.X).degree ≤ (1 : WithBot ℕ) := by
      calc (Polynomial.C a * Polynomial.X).degree
          ≤ (Polynomial.C a).degree + (Polynomial.X : Polynomial ℝ).degree :=
            Polynomial.degree_mul_le _ _
        _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (le_of_eq Polynomial.degree_X)
        _ = 1 := zero_add 1
    have hdeg1 : p₁.degree ≤ (r : ℕ) := by
      calc p₁.degree
          ≤ ∑ i ∈ Finset.range r, (1 - Polynomial.C (q ^ i) * Polynomial.X).degree :=
            Polynomial.degree_prod_le _ _
        _ ≤ ∑ _i ∈ Finset.range r, (1 : WithBot ℕ) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            calc (1 - Polynomial.C (q ^ i) * Polynomial.X).degree
                ≤ max (1 : Polynomial ℝ).degree (Polynomial.C (q ^ i) * Polynomial.X).degree :=
                  Polynomial.degree_sub_le _ _
              _ ≤ 1 := max_le (by simp) (hdegCX (q ^ i))
        _ = (r : ℕ) := by simp
    have hdeg2 : p₂.degree ≤ ((s - r : ℕ) : WithBot ℕ) := by
      calc p₂.degree
          ≤ ∑ i ∈ Finset.range (s - r),
              (Polynomial.C (q ^ n) * Polynomial.X - Polynomial.C (q ^ i)).degree :=
            Polynomial.degree_prod_le _ _
        _ ≤ ∑ _i ∈ Finset.range (s - r), (1 : WithBot ℕ) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            calc (Polynomial.C (q ^ n) * Polynomial.X - Polynomial.C (q ^ i)).degree
                ≤ max (Polynomial.C (q ^ n) * Polynomial.X).degree (Polynomial.C (q ^ i)).degree :=
                  Polynomial.degree_sub_le _ _
              _ ≤ 1 := max_le (hdegCX (q ^ n)) (Polynomial.degree_C_le.trans (by decide))
        _ = ((s - r : ℕ) : WithBot ℕ) := by simp
    have hdeg_mul : (p₁ * p₂).degree ≤ (s : WithBot ℕ) := by
      calc (p₁ * p₂).degree ≤ p₁.degree + p₂.degree := Polynomial.degree_mul_le _ _
        _ ≤ (r : WithBot ℕ) + ((s - r : ℕ) : WithBot ℕ) := add_le_add hdeg1 hdeg2
        _ = ((r + (s - r) : ℕ) : WithBot ℕ) := by norm_cast
        _ = (s : WithBot ℕ) := by rw [Nat.add_sub_cancel' hrs]
    calc (Polynomial.C c * (p₁ * p₂)).degree
        ≤ (Polynomial.C c).degree + (p₁ * p₂).degree := Polynomial.degree_mul_le _ _
      _ ≤ 0 + (s : WithBot ℕ) := add_le_add Polynomial.degree_C_le hdeg_mul
      _ = (s : WithBot ℕ) := zero_add _
  · rw [quadrantRankProb_explicit F hs ht]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, p₁, p₂, Polynomial.eval_prod,
      Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, c, D]
    have hfac1 :
        q ^ (r * (n - t)) * ∏ i ∈ Finset.range r, (q ^ t - q ^ i) =
        q ^ (r * n) * ∏ i ∈ Finset.range r, (1 - q ^ i * q ^ (-(t : ℤ))) := by
      have hterm (i : ℕ) : q ^ t - q ^ i = q ^ t * (1 - q ^ i * q ^ (-(t : ℤ))) := by
        rw [mul_sub, mul_one]
        congr 1
        rw [mul_comm (q ^ t), mul_assoc, ← zpow_natCast q t, ← zpow_add₀ hq0, neg_add_cancel,
          zpow_zero, mul_one]
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← pow_mul]
      rw [← mul_assoc, ← pow_add, show r * (n - t) + t * r = r * n by
        have : r * (n - t) + r * t = r * n := by rw [← mul_add, Nat.sub_add_cancel ht]
        linarith]
    have hfac2 :
        ∏ i ∈ Finset.range (s - r), (q ^ (n - t) - q ^ i) =
        ∏ i ∈ Finset.range (s - r), (q ^ n * q ^ (-(t : ℤ)) - q ^ i) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      congr 1
      rw [← zpow_natCast q n, ← zpow_add₀ hq0, ← zpow_natCast q (n - t)]
      congr 1; omega
    rw [hfac2]
    calc q ^ (r * (n - t)) * qBinom q s r * (∏ i ∈ Finset.range r, (q ^ t - q ^ i)) *
          (∏ i ∈ Finset.range (s - r), (q ^ n * q ^ (-(t : ℤ)) - q ^ i)) / D
        = (q ^ (r * (n - t)) * ∏ i ∈ Finset.range r, (q ^ t - q ^ i)) * qBinom q s r *
          (∏ i ∈ Finset.range (s - r), (q ^ n * q ^ (-(t : ℤ)) - q ^ i)) / D := by ring
      _ = (q ^ (r * n) * ∏ i ∈ Finset.range r, (1 - q ^ i * q ^ (-(t : ℤ)))) * qBinom q s r *
          (∏ i ∈ Finset.range (s - r), (q ^ n * q ^ (-(t : ℤ)) - q ^ i)) / D := by rw [hfac1]
      _ = _ := by ring

/-- **Upper bound on `P_n(s, t, r)`** (`lem:probquadrant` (4), `ff-rank.tex:2691`):
`P_n(s, t, r) ≤ 16 * q ^ (-(s - r) * (t - r))`. -/
theorem quadrantRankProb_le (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {n s t r : ℕ} (hs : s ≤ n) (ht : t ≤ n) :
    quadrantRankProb F n s t r ≤
      16 * (Fintype.card F : ℝ) ^ (-(((s : ℤ) - (r : ℤ)) * ((t : ℤ) - (r : ℤ)))) := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq2 : 2 ≤ q := by
    dsimp only [q]; exact_mod_cast Nat.succ_le_of_lt (Fintype.one_lt_card (α := F))
  have hq1 : 1 < q := by linarith
  have hq0 : 0 < q := by linarith
  by_cases hgt : min s t < r
  · rw [quadrantRankProb_eq_zero_of_gt F hs ht hgt]
    positivity
  push Not at hgt
  have hrs : r ≤ s := hgt.trans (min_le_left s t)
  have hrt : r ≤ t := hgt.trans (min_le_right s t)
  by_cases hlt : r + n < s + t
  · rw [quadrantRankProb_eq_zero_of_lt F hs ht hlt]
    positivity
  push Not at hlt
  have hsr : s - r ≤ n - t := by omega
  rw [quadrantRankProb_explicit F hs ht]
  have hnum1 : ∏ i ∈ Finset.range r, (q ^ t - q ^ i) ≤ q ^ (t * r) := by
    calc ∏ i ∈ Finset.range r, (q ^ t - q ^ i)
        ≤ ∏ _i ∈ Finset.range r, q ^ t :=
          Finset.prod_le_prod₀
            (fun i hi ↦ sub_nonneg.mpr
              (pow_le_pow_right₀ hq1.le ((Finset.mem_range.mp hi).le.trans hrt)))
            (fun i _ ↦ by linarith [pow_pos hq0 i])
      _ = q ^ (t * r) := by rw [Finset.prod_const, Finset.card_range, ← pow_mul]
  have hnum2 : ∏ i ∈ Finset.range (s - r), (q ^ (n - t) - q ^ i) ≤ q ^ ((n - t) * (s - r)) := by
    calc ∏ i ∈ Finset.range (s - r), (q ^ (n - t) - q ^ i)
        ≤ ∏ _i ∈ Finset.range (s - r), q ^ (n - t) :=
          Finset.prod_le_prod₀
            (fun i hi ↦ sub_nonneg.mpr
              (pow_le_pow_right₀ hq1.le ((Finset.mem_range.mp hi).le.trans hsr)))
            (fun i _ ↦ by linarith [pow_pos hq0 i])
      _ = q ^ ((n - t) * (s - r)) := by rw [Finset.prod_const, Finset.card_range, ← pow_mul]
  have hden_pos : 0 < ∏ i ∈ Finset.range s, (q ^ n - q ^ i) :=
    Finset.prod_pos fun i hi ↦ sub_pos.mpr (pow_lt_pow_right₀ hq1
      (lt_of_lt_of_le (Finset.mem_range.mp hi) hs))
  have hden_lb : (1 / 4 : ℝ) * q ^ (n * s) ≤ ∏ i ∈ Finset.range s, (q ^ n - q ^ i) := by
    have hfac : ∏ i ∈ Finset.range s, (q ^ n - q ^ i) =
        q ^ (n * s) * ∏ i ∈ Finset.range s, (1 - 1 / q ^ (n - i)) := by
      have hterm (i : ℕ) (hi : i < s) : q ^ n - q ^ i = q ^ n * (1 - 1 / q ^ (n - i)) := by
        rw [mul_sub, mul_one, mul_one_div]
        congr 1
        rw [eq_div_iff (pow_pos hq0 _).ne', ← pow_add, Nat.add_sub_cancel' (hi.le.trans hs)]
      rw [Finset.prod_congr rfl fun i hi ↦ hterm i (Finset.mem_range.mp hi),
        Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← pow_mul]
    rw [hfac]
    have hbij : ∏ i ∈ Finset.range s, (1 - 1 / q ^ (n - i)) =
        ∏ j ∈ Finset.Icc (n - s + 1) n, (1 - 1 / q ^ j) := by
      refine Finset.prod_bij (fun i _ ↦ n - i) (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ h ↦ ?_)
        (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
      · rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
      · rw [Finset.mem_range] at hi₁ hi₂; omega
      · rw [Finset.mem_Icc] at hj
        exact ⟨n - j, Finset.mem_range.mpr (by omega), by omega⟩
    rw [hbij]
    have hlb : (1 / 4 : ℝ) ≤ ∏ j ∈ Finset.Icc (n - s + 1) n, (1 - 1 / q ^ j) :=
      (prod_one_sub_inv_pow_bounds (I := Finset.Icc (n - s + 1) n)
        (fun j hj ↦ by have := (Finset.mem_Icc.mp hj).1; omega) hq2).1
    nlinarith [pow_pos hq0 (n * s)]
  have hqb_le : qBinom q s r ≤ 4 * q ^ (r * (s - r)) := (qBinom_bounds hq2 hrs).2
  have hprod1_nn : 0 ≤ ∏ i ∈ Finset.range r, (q ^ t - q ^ i) :=
    Finset.prod_nonneg fun i hi ↦ sub_nonneg.mpr (pow_le_pow_right₀ hq1.le
      ((Finset.mem_range.mp hi).le.trans hrt))
  have hprod2_nn : 0 ≤ ∏ i ∈ Finset.range (s - r), (q ^ (n - t) - q ^ i) :=
    Finset.prod_nonneg fun i hi ↦ sub_nonneg.mpr (pow_le_pow_right₀ hq1.le
      ((Finset.mem_range.mp hi).le.trans hsr))
  have hnum_le :
      q ^ (r * (n - t)) * qBinom q s r * (∏ i ∈ Finset.range r, (q ^ t - q ^ i)) *
        (∏ i ∈ Finset.range (s - r), (q ^ (n - t) - q ^ i)) ≤
      4 * q ^ (r * (n - t) + r * (s - r) + t * r + (n - t) * (s - r)) := by
    have h1 : q ^ (r * (n - t)) * qBinom q s r ≤ q ^ (r * (n - t)) * (4 * q ^ (r * (s - r))) :=
      mul_le_mul_of_nonneg_left hqb_le (by positivity)
    have h2 : q ^ (r * (n - t)) * qBinom q s r * (∏ i ∈ Finset.range r, (q ^ t - q ^ i)) ≤
        q ^ (r * (n - t)) * (4 * q ^ (r * (s - r))) * q ^ (t * r) :=
      mul_le_mul h1 hnum1 hprod1_nn (by positivity)
    have h3 := mul_le_mul h2 hnum2 hprod2_nn (by positivity)
    refine h3.trans_eq ?_
    simp only [pow_add]; ring
  rw [div_le_iff₀ hden_pos]
  calc q ^ (r * (n - t)) * qBinom q s r * (∏ i ∈ Finset.range r, (q ^ t - q ^ i)) *
        (∏ i ∈ Finset.range (s - r), (q ^ (n - t) - q ^ i))
      ≤ 4 * q ^ (r * (n - t) + r * (s - r) + t * r + (n - t) * (s - r)) := hnum_le
    _ = 16 * q ^ (-(((s : ℤ) - (r : ℤ)) * ((t : ℤ) - (r : ℤ)))) * ((1 / 4 : ℝ) * q ^ (n * s)) := by
        rw [show (16 : ℝ) * q ^ (-(((s : ℤ) - (r : ℤ)) * ((t : ℤ) - (r : ℤ)))) *
            ((1 / 4 : ℝ) * q ^ (n * s)) =
            4 * (q ^ (-(((s : ℤ) - (r : ℤ)) * ((t : ℤ) - (r : ℤ)))) * q ^ (n * s)) by ring]
        congr 1
        rw [← zpow_natCast q (n * s), ← zpow_add₀ hq0.ne', ← zpow_natCast q]
        congr 1
        have h1 : ((r * (n - t) + r * (s - r) + t * r + (n - t) * (s - r) : ℕ) : ℤ) =
            (r : ℤ) * ((n : ℤ) - t) + (r : ℤ) * ((s : ℤ) - r) + (t : ℤ) * r +
              ((n : ℤ) - t) * ((s : ℤ) - r) := by
          push_cast [Nat.cast_sub ht, Nat.cast_sub hrs]
          ring
        rw [h1]
        push_cast
        ring
    _ ≤ 16 * q ^ (-(((s : ℤ) - (r : ℤ)) * ((t : ℤ) - (r : ℤ)))) *
        ∏ i ∈ Finset.range s, (q ^ n - q ^ i) :=
        mul_le_mul_of_nonneg_left hden_lb (by positivity)

end QuadrantRankProb

end Papers.arxiv_2410_20094
