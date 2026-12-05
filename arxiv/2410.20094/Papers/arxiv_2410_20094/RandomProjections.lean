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

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import PaperLib.LinearAlgebra.RankEnumeration
public import Papers.arxiv_2410_20094.LinearAlgebra

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rank Counting, General Linear Invariance, and Random Projections

Formalization of Sections 2.6 and 2.7 of Alexander A. Sherstov and Andrey A. Storozhenko,
*The Communication Complexity of Approximating Matrix Rank* (`arXiv:2410.20094`), under standard
Lean axioms.

## Main definitions

* `Papers.arxiv_2410_20094.rankNormalForm`: canonical `m × n` matrix `I_r` with ones on the
  first `r` diagonal entries and zeros elsewhere.

## Main results

* `exists_isUnit_mul_mul_eq_rankNormalForm`: every `n × n` matrix over a field is `GL`-equivalent
  to `rankNormalForm F n n A.rank`.
* `prop:nummatr` (`card_rankFinset_eq_qBinom_mul`), `cor:nummatrbound` (`card_rankFinset_bounds`),
  `prop:random-matrices` (`sum_GL_mul_right`, `sum_GL_mul_left`, `avg_GL_mul_rank`).
* `lem:random-proj-subspaces` (`prob_finrank_map_le`, `expect_pow_sub_min_finrank_map`) and
  `lem:random-proj-matrices` (`prob_rank_mul_left_le`, `prob_rank_mul_right_le`).
-/

public section

namespace Papers.arxiv_2410_20094

open Finset Module Matrix

/-! ### Section 2.6: Counting and generating matrices of given rank -/

section RankCounting

/-- Canonical `m × n` matrix `I_r` with `1` on the first `r` diagonal entries and `0` elsewhere
(`ff-rank.tex:1600`). -/
@[expose] def rankNormalForm (F : Type*) [Zero F] [One F] (m n r : ℕ) : Matrix (Fin m) (Fin n) F :=
  Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) ∧ (i : ℕ) < r then 1 else 0

/-- Entry formula for `rankNormalForm`. -/
theorem rankNormalForm_apply (F : Type*) [Zero F] [One F] {m n r : ℕ} (i : Fin m) (j : Fin n) :
    rankNormalForm F m n r i j = if (i : ℕ) = (j : ℕ) ∧ (i : ℕ) < r then 1 else 0 := rfl

/-- Every square matrix `A : Matrix (Fin n) (Fin n) F` over a field `F` is `GL`-equivalent to
`rankNormalForm F n n A.rank`. -/
theorem exists_isUnit_mul_mul_eq_rankNormalForm {F : Type*} [Field F] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F) :
    ∃ U V : Matrix (Fin n) (Fin n) F,
      IsUnit U ∧ IsUnit V ∧ U * A * V = rankNormalForm F n n A.rank := by
  classical
  set r := A.rank
  have hrn : r ≤ n := by
    simpa [r, Matrix.rank, finrank_fin_fun] using Submodule.finrank_le (LinearMap.range A.mulVecLin)
  let K := LinearMap.ker A.mulVecLin
  let R := LinearMap.range A.mulVecLin
  have hRdim : finrank F R = r := rfl
  have hKdim : finrank F K = n - r := by
    have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    simp only [finrank_fin_fun] at h
    change finrank F (LinearMap.ker A.mulVecLin) = n - r
    have hR' : finrank F (LinearMap.range A.mulVecLin) = r := hRdim
    omega
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl K
  have hWdim : finrank F W = r := by
    have h := Submodule.finrank_add_eq_of_isCompl hW
    simp only [finrank_fin_fun] at h
    omega
  obtain ⟨Y, hY⟩ := Submodule.exists_isCompl R
  have hYdim : finrank F Y = n - r := by
    have h := Submodule.finrank_add_eq_of_isCompl hY
    simp only [finrank_fin_fun] at h
    omega
  let bW : Basis (Fin r) F W := finBasisOfFinrankEq F W hWdim
  let bK : Basis (Fin (n - r)) F K := finBasisOfFinrankEq F K hKdim
  let bY : Basis (Fin (n - r)) F Y := finBasisOfFinrankEq F Y hYdim
  -- `A.mulVecLin` maps `W` isomorphically onto `R`.
  let fWR : W →ₗ[F] R := A.mulVecLin.rangeRestrict.comp W.subtype
  have hfWR_inj : Function.Injective fWR := by
    intro w₁ w₂ hw
    have hsub : w₁.1 - w₂.1 ∈ K := by
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
      exact congrArg Subtype.val hw
    have hmem : w₁.1 - w₂.1 ∈ K ⊓ W := ⟨hsub, W.sub_mem w₁.2 w₂.2⟩
    rw [hW.inf_eq_bot] at hmem
    have hzero : w₁.1 - w₂.1 = 0 := by simpa using hmem
    exact Subtype.ext (sub_eq_zero.mp hzero)
  let eWR : W ≃ₗ[F] R :=
    LinearEquiv.ofInjective fWR hfWR_inj |>.trans
      (LinearEquiv.ofTop (LinearMap.range fWR) (by
        apply Submodule.eq_top_of_finrank_eq
        rw [LinearMap.finrank_range_of_inj hfWR_inj, hWdim, hRdim]))
  let bR : Basis (Fin r) F R := bW.map eWR
  let eSum : Fin r ⊕ Fin (n - r) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hrn))
  let bDom : Basis (Fin n) F (Fin n → F) :=
    ((bW.prod bK).map (Submodule.prodEquivOfIsCompl W K hW.symm)).reindex eSum
  let bCod : Basis (Fin n) F (Fin n → F) :=
    ((bR.prod bY).map (Submodule.prodEquivOfIsCompl R Y hY)).reindex eSum
  let eV : (Fin n → F) ≃ₗ[F] (Fin n → F) :=
    (Pi.basisFun F (Fin n)).equiv bDom (Equiv.refl (Fin n))
  let eU : (Fin n → F) ≃ₗ[F] (Fin n → F) :=
    bCod.equiv (Pi.basisFun F (Fin n)) (Equiv.refl (Fin n))
  let U : Matrix (Fin n) (Fin n) F := LinearMap.toMatrix' eU.toLinearMap
  let V : Matrix (Fin n) (Fin n) F := LinearMap.toMatrix' eV.toLinearMap
  have hU_unit : IsUnit U := by
    refine ⟨⟨U, LinearMap.toMatrix' eU.symm.toLinearMap, ?_, ?_⟩, rfl⟩
    · rw [← LinearMap.toMatrix'_mul]
      have hcomp : eU.toLinearMap * eU.symm.toLinearMap = 1 := by ext v i; simp
      rw [hcomp, LinearMap.toMatrix'_one]
    · rw [← LinearMap.toMatrix'_mul]
      have hcomp : eU.symm.toLinearMap * eU.toLinearMap = 1 := by ext v i; simp
      rw [hcomp, LinearMap.toMatrix'_one]
  have hV_unit : IsUnit V := by
    refine ⟨⟨V, LinearMap.toMatrix' eV.symm.toLinearMap, ?_, ?_⟩, rfl⟩
    · rw [← LinearMap.toMatrix'_mul]
      have hcomp : eV.toLinearMap * eV.symm.toLinearMap = 1 := by ext v i; simp
      rw [hcomp, LinearMap.toMatrix'_one]
    · rw [← LinearMap.toMatrix'_mul]
      have hcomp : eV.symm.toLinearMap * eV.toLinearMap = 1 := by ext v i; simp
      rw [hcomp, LinearMap.toMatrix'_one]
  refine ⟨U, V, hU_unit, hV_unit, ?_⟩
  have hmul (v : Fin n → F) : (U * A * V) *ᵥ v = eU (A.mulVecLin (eV v)) := by
    change (U * A * V).mulVecLin v = eU (A.mulVecLin (eV v))
    rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_mul]
    have hUlin : U.mulVecLin = eU.toLinearMap := Matrix.toLin'_toMatrix' eU.toLinearMap
    have hVlin : V.mulVecLin = eV.toLinearMap := Matrix.toLin'_toMatrix' eV.toLinearMap
    simp [hUlin, hVlin]
  have hbasis (j : Fin n) :
      (U * A * V) *ᵥ Pi.single j 1 = rankNormalForm F n n r *ᵥ Pi.single j 1 := by
    rw [hmul]
    have heVj : eV (Pi.single j 1) = bDom j := by
      have h1 : Pi.single j (1 : F) = Pi.basisFun F (Fin n) j := by simp
      rw [h1]
      exact (Pi.basisFun F (Fin n)).equiv_apply (b' := bDom) (e := Equiv.refl (Fin n)) j
    rw [heVj]
    by_cases hj : (j : ℕ) < r
    · let j' : Fin r := ⟨j.1, hj⟩
      have hj_eq : eSum (Sum.inl j') = j := by ext; simp [eSum, finSumFinEquiv, j']
      have hbDom : bDom j = (bW j' : Fin n → F) := by
        rw [← hj_eq]
        simp only [bDom, Basis.reindex_apply, Equiv.symm_apply_apply, Basis.map_apply,
          Basis.prod_apply, Sum.elim_inl, Function.comp_apply]
        change (bW j' : Fin n → F) + 0 = (bW j' : Fin n → F)
        simp
      have hbCod : bCod j = (bR j' : Fin n → F) := by
        rw [← hj_eq]
        simp only [bCod, Basis.reindex_apply, Equiv.symm_apply_apply, Basis.map_apply,
          Basis.prod_apply, Sum.elim_inl, Function.comp_apply]
        change (bR j' : Fin n → F) + 0 = (bR j' : Fin n → F)
        simp
      have hAbW : A.mulVecLin (bW j' : Fin n → F) = (bR j' : Fin n → F) := by
        simp only [bR, Basis.map_apply]
        rfl
      rw [hbDom, hAbW, ← hbCod]
      have heUc : eU (bCod j) = Pi.single j 1 := by simp [eU]
      rw [heUc]
      ext i
      by_cases hij : i = j
      · subst hij
        simp [rankNormalForm, hj]
      · have hne : (i : ℕ) ≠ (j : ℕ) := Fin.val_injective.ne hij
        simp [rankNormalForm, hij, hne]
    · let j' : Fin (n - r) := ⟨j.1 - r, by omega⟩
      have hj_eq : eSum (Sum.inr j') = j := by
        ext; simp [eSum, finSumFinEquiv, j']; omega
      have hbDom : bDom j = (bK j' : Fin n → F) := by
        rw [← hj_eq]
        simp only [bDom, Basis.reindex_apply, Equiv.symm_apply_apply, Basis.map_apply,
          Basis.prod_apply, Sum.elim_inr, Function.comp_apply]
        change 0 + (bK j' : Fin n → F) = (bK j' : Fin n → F)
        simp
      have hA0 : A.mulVecLin (bK j' : Fin n → F) = 0 := (bK j').2
      rw [hbDom, hA0, map_zero]
      ext i
      simp only [Pi.zero_apply, Matrix.mulVec_single_one, Matrix.col_apply, rankNormalForm,
        Matrix.of_apply]
      split_ifs with h
      · exact absurd (h.1 ▸ h.2) hj
      · rfl
  ext i j
  have hcol := congrFun (hbasis j) i
  simpa [Matrix.mulVec_single] using hcol

/-- **Number of `n × m` matrices of rank `r`** (`prop:nummatr`, `eq:Mcal-nmr`,
`ff-rank.tex:2108`):
`|\mathcal{M}_r^{n,m}| = \binom{n}{r}_q \prod_{i < r} (q^m - q^i)`. -/
theorem card_rankFinset_eq_qBinom_mul (F : Type*) [Field F] [Fintype F]
    {n m r : ℕ} (hr : r ≤ min n m) :
    ((Matrix.rankFinset (Fin n) (Fin m) F r).card : ℝ) =
      qBinom (Fintype.card F) n r *
        ∏ i ∈ Finset.range r, ((Fintype.card F : ℝ) ^ m - (Fintype.card F : ℝ) ^ i) := by
  have hq : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  have hrn : r ≤ n := le_trans hr (min_le_left n m)
  have hrat := Matrix.card_rankFinset_fin_rect_eq_prod_rat (F := F) n m r
  have hreal : ((Matrix.rankFinset (Fin n) (Fin m) F r).card : ℝ) =
      ∏ j ∈ Finset.range r,
        ((((Fintype.card F : ℝ) ^ n - (Fintype.card F : ℝ) ^ j) *
          ((Fintype.card F : ℝ) ^ m - (Fintype.card F : ℝ) ^ j)) /
          ((Fintype.card F : ℝ) ^ r - (Fintype.card F : ℝ) ^ j)) := by
    have := congrArg (Rat.cast (K := ℝ)) hrat
    simpa [Rat.cast_prod, Rat.cast_div, Rat.cast_mul, Rat.cast_sub, Rat.cast_pow] using this
  rw [hreal, qBinom_nat_eq_pow_sub hq hrn, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  ring

/-- **Bounds on the number of `n × m` matrices of rank `r`** (`cor:nummatrbound`,
`ff-rank.tex:2148`): for `r ≤ min n m`,
`(1/4) q^{r(n+m-r)} ≤ |\mathcal{M}_r^{n,m}| ≤ 4 q^{r(n+m-r)}`. -/
theorem card_rankFinset_bounds (F : Type*) [Field F] [Fintype F]
    {n m r : ℕ} (hr : r ≤ min n m) :
    (1 / 4 : ℝ) * (Fintype.card F : ℝ) ^ (r * (n + m - r)) ≤
      ((Matrix.rankFinset (Fin n) (Fin m) F r).card : ℝ) ∧
    ((Matrix.rankFinset (Fin n) (Fin m) F r).card : ℝ) ≤
      4 * (Fintype.card F : ℝ) ^ (r * (n + m - r)) := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq : 2 ≤ q := by
    dsimp only [q]; exact_mod_cast Nat.succ_le_of_lt (Fintype.one_lt_card (α := F))
  have hq0 : 0 < q := by linarith
  have hrn : r ≤ n := le_trans hr (min_le_left n m)
  have hrm : r ≤ m := le_trans hr (min_le_right n m)
  rw [card_rankFinset_eq_qBinom_mul F hr]
  have hqb := qBinom_bounds hq hrn
  have hprod_ub : ∏ i ∈ Finset.range r, (q ^ m - q ^ i) ≤ q ^ (r * m) := by
    calc ∏ i ∈ Finset.range r, (q ^ m - q ^ i)
        ≤ ∏ _i ∈ Finset.range r, q ^ m :=
          Finset.prod_le_prod₀
            (fun i hi ↦ sub_nonneg.mpr (pow_le_pow_right₀ (by linarith)
              ((Finset.mem_range.mp hi).le.trans hrm)))
            (fun i _ ↦ by linarith [pow_pos hq0 i])
      _ = q ^ (r * m) := by rw [Finset.prod_const, Finset.card_range, ← pow_mul, mul_comm]
  have hprod_lb : (1 / 4 : ℝ) * q ^ (r * m) ≤ ∏ i ∈ Finset.range r, (q ^ m - q ^ i) := by
    have hfac (i : ℕ) (hi : i < r) : q ^ m - q ^ i = q ^ m * (1 - 1 / q ^ (m - i)) := by
      have him : i < m := hi.trans_le hrm
      rw [mul_sub, mul_one, mul_one_div]
      congr 1
      rw [eq_div_iff (pow_pos hq0 _).ne', ← pow_add, Nat.add_sub_cancel' him.le]
    have heq : ∏ i ∈ Finset.range r, (q ^ m - q ^ i) =
        q ^ (r * m) * ∏ j ∈ Finset.Icc (m - r + 1) m, (1 - 1 / q ^ j) := by
      calc ∏ i ∈ Finset.range r, (q ^ m - q ^ i)
          = ∏ i ∈ Finset.range r, (q ^ m * (1 - 1 / q ^ (m - i))) :=
            Finset.prod_congr rfl fun i hi ↦ hfac i (Finset.mem_range.mp hi)
        _ = (∏ _i ∈ Finset.range r, q ^ m) * ∏ i ∈ Finset.range r, (1 - 1 / q ^ (m - i)) :=
            Finset.prod_mul_distrib
        _ = q ^ (r * m) * ∏ j ∈ Finset.Icc (m - r + 1) m, (1 - 1 / q ^ j) := by
            rw [Finset.prod_const, Finset.card_range, ← pow_mul, mul_comm m r]
            congr 1
            refine Finset.prod_bij (fun i _ ↦ m - i) (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ h ↦ ?_)
              (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
            · rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
            · rw [Finset.mem_range] at hi₁ hi₂; omega
            · rw [Finset.mem_Icc] at hj
              exact ⟨m - j, Finset.mem_range.mpr (by omega), by omega⟩
    rw [heq]
    have h14 := (prod_one_sub_inv_pow_bounds (I := Finset.Icc (m - r + 1) m)
      (fun j hj ↦ by have := (Finset.mem_Icc.mp hj).1; omega) hq).1
    nlinarith [pow_pos hq0 (r * m)]
  have hexp : r * (n - r) + r * m = r * (n + m - r) := by
    rw [← mul_add]; congr 1; omega
  have hpow : q ^ (r * (n - r)) * q ^ (r * m) = q ^ (r * (n + m - r)) := by
    rw [← pow_add, hexp]
  constructor
  · calc (1 / 4 : ℝ) * q ^ (r * (n + m - r))
        = q ^ (r * (n - r)) * ((1 / 4 : ℝ) * q ^ (r * m)) := by rw [← hpow]; ring
      _ ≤ qBinom q n r * ∏ i ∈ Finset.range r, (q ^ m - q ^ i) :=
          mul_le_mul hqb.1 hprod_lb (by positivity) (qBinom_nonneg (by linarith) _ _)
  · calc qBinom q n r * ∏ i ∈ Finset.range r, (q ^ m - q ^ i)
        ≤ (4 * q ^ (r * (n - r))) * q ^ (r * m) :=
          mul_le_mul hqb.2 hprod_ub (Finset.prod_nonneg fun i hi ↦
            sub_nonneg.mpr (pow_le_pow_right₀ (by linarith)
              ((Finset.mem_range.mp hi).le.trans hrm))) (by positivity)
      _ = 4 * q ^ (r * (n + m - r)) := by rw [← hpow]; ring

/-- Uniform averaging over `GL (Fin n) F` is invariant under right multiplication by a fixed
`A : GL (Fin n) F` (`prop:random-matrices` (i), `ff-rank.tex:2162`). -/
theorem sum_GL_mul_right {F M : Type*} [Field F] [Fintype F] [DecidableEq F]
    [AddCommMonoid M] {n : ℕ}
    (A : Matrix.GeneralLinearGroup (Fin n) F)
    (f : Matrix.GeneralLinearGroup (Fin n) F → M) :
    ∑ X : Matrix.GeneralLinearGroup (Fin n) F, f (X * A) =
      ∑ X : Matrix.GeneralLinearGroup (Fin n) F, f X :=
  Fintype.sum_equiv (Equiv.mulRight A) _ _ (fun _ ↦ rfl)

/-- Uniform averaging over `GL (Fin n) F` is invariant under left multiplication by a fixed
`A : GL (Fin n) F` (`prop:random-matrices` (i), `ff-rank.tex:2162`). -/
theorem sum_GL_mul_left {F M : Type*} [Field F] [Fintype F] [DecidableEq F]
    [AddCommMonoid M] {n : ℕ}
    (A : Matrix.GeneralLinearGroup (Fin n) F)
    (f : Matrix.GeneralLinearGroup (Fin n) F → M) :
    ∑ X : Matrix.GeneralLinearGroup (Fin n) F, f (A * X) =
      ∑ X : Matrix.GeneralLinearGroup (Fin n) F, f X :=
  Fintype.sum_equiv (Equiv.mulLeft A) _ _ (fun _ ↦ rfl)

private theorem rank_mul_GL_left {F : Type*} [Field F] {n : ℕ}
    (U : Matrix.GeneralLinearGroup (Fin n) F) (M : Matrix (Fin n) (Fin n) F) :
    ((U : Matrix (Fin n) (Fin n) F) * M).rank = M.rank := by
  have hUinv : ((U⁻¹ : Matrix.GeneralLinearGroup (Fin n) F) : Matrix (Fin n) (Fin n) F) *
      (U : Matrix (Fin n) (Fin n) F) = 1 := Units.inv_mul U
  have hinj : Function.Injective (U : Matrix (Fin n) (Fin n) F).mulVecLin := fun v₁ v₂ hv ↦ by
    have h1 := congrArg
      (fun w ↦ ((U⁻¹ : Matrix.GeneralLinearGroup (Fin n) F) :
        Matrix (Fin n) (Fin n) F) *ᵥ w) hv
    simp only [Matrix.mulVecLin_apply] at h1
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hUinv, Matrix.one_mulVec,
      Matrix.one_mulVec] at h1
    exact h1
  change finrank F (LinearMap.range ((U : Matrix (Fin n) (Fin n) F) * M).mulVecLin) =
    finrank F (LinearMap.range M.mulVecLin)
  rw [Matrix.mulVecLin_mul, LinearMap.range_comp]
  exact (Submodule.equivMapOfInjective (U : Matrix (Fin n) (Fin n) F).mulVecLin hinj
    M.mulVecLin.range).finrank_eq.symm

private theorem rank_mul_GL_right {F : Type*} [Field F] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) F) (V : Matrix.GeneralLinearGroup (Fin n) F) :
    (M * (V : Matrix (Fin n) (Fin n) F)).rank = M.rank := by
  have hVinv : (V : Matrix (Fin n) (Fin n) F) *
      ((V⁻¹ : Matrix.GeneralLinearGroup (Fin n) F) : Matrix (Fin n) (Fin n) F) = 1 :=
    Units.mul_inv V
  have hsurj : Function.Surjective (V : Matrix (Fin n) (Fin n) F).mulVecLin := fun v ↦
    ⟨((V⁻¹ : Matrix.GeneralLinearGroup (Fin n) F) : Matrix (Fin n) (Fin n) F) *ᵥ v, by
      simp only [Matrix.mulVecLin_apply]
      rw [Matrix.mulVec_mulVec, hVinv, Matrix.one_mulVec]⟩
  change finrank F (LinearMap.range (M * (V : Matrix (Fin n) (Fin n) F)).mulVecLin) =
    finrank F (LinearMap.range M.mulVecLin)
  rw [Matrix.mulVecLin_mul, LinearMap.range_comp, LinearMap.range_eq_top.mpr hsurj,
    Submodule.map_top]

/-- **Uniformity of `X A Y` on rank-`r` matrices** (`prop:random-matrices` (ii),
`ff-rank.tex:2164`): for any fixed `A` of rank `r` and any function `f`, the average of
`f (X * A * Y)` over `(X, Y) ∈ GL_n(F) × GL_n(F)` equals the average of `f B` over
`B ∈ rankFinset (Fin n) (Fin n) F r`. -/
theorem avg_GL_mul_rank {F E : Type*} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup E] [Module ℝ E] {n r : ℕ}
    {A : Matrix (Fin n) (Fin n) F} (hA : A.rank = r)
    (f : Matrix (Fin n) (Fin n) F → E) :
    ((Fintype.card (Matrix.GeneralLinearGroup (Fin n) F) : ℝ) ^ 2)⁻¹ •
      ∑ X : Matrix.GeneralLinearGroup (Fin n) F,
        ∑ Y : Matrix.GeneralLinearGroup (Fin n) F,
          f ((X : Matrix _ _ _) * A * (Y : Matrix _ _ _)) =
    ((Matrix.rankFinset (Fin n) (Fin n) F r).card : ℝ)⁻¹ •
      ∑ B ∈ Matrix.rankFinset (Fin n) (Fin n) F r, f B := by
  classical
  have hGL_pos : (0 : ℝ) < Fintype.card (Matrix.GeneralLinearGroup (Fin n) F) := by
    exact_mod_cast Fintype.card_pos (α := Matrix.GeneralLinearGroup (Fin n) F)
  have hM_pos : (0 : ℝ) < (Matrix.rankFinset (Fin n) (Fin n) F r).card := by
    have hne : (Matrix.rankFinset (Fin n) (Fin n) F r).Nonempty :=
      ⟨A, (Matrix.mem_rankFinset r A).mpr hA⟩
    exact_mod_cast Finset.card_pos.mpr hne
  have hfiber (B : Matrix (Fin n) (Fin n) F) (hB : B.rank = r) :
      #{p : Matrix.GeneralLinearGroup (Fin n) F × Matrix.GeneralLinearGroup (Fin n) F |
          (p.1 : Matrix _ _ _) * A * (p.2 : Matrix _ _ _) = B} =
      #{p : Matrix.GeneralLinearGroup (Fin n) F × Matrix.GeneralLinearGroup (Fin n) F |
          (p.1 : Matrix _ _ _) * A * (p.2 : Matrix _ _ _) = A} := by
    obtain ⟨U₁, V₁, hU₁, hV₁, h1⟩ := exists_isUnit_mul_mul_eq_rankNormalForm A
    obtain ⟨U₂, V₂, hU₂, hV₂, h2⟩ := exists_isUnit_mul_mul_eq_rankNormalForm B
    rw [hA] at h1; rw [hB] at h2
    let M₁ : Matrix.GeneralLinearGroup (Fin n) F := hU₂.unit⁻¹ * hU₁.unit
    let M₂ : Matrix.GeneralLinearGroup (Fin n) F := hV₁.unit * hV₂.unit⁻¹
    have hBAM : B = (M₁ : Matrix _ _ _) * A * (M₂ : Matrix _ _ _) := by
      have hU2inv :
          ((hU₂.unit⁻¹ : Matrix.GeneralLinearGroup (Fin n) F) : Matrix _ _ _) * U₂ = 1 := by
        simpa using hU₂.unit.inv_mul
      have hV2inv :
          V₂ * ((hV₂.unit⁻¹ : Matrix.GeneralLinearGroup (Fin n) F) : Matrix _ _ _) = 1 := by
        simpa using hV₂.unit.mul_inv
      have hB' : U₂ * B * V₂ = U₁ * A * V₁ := h2.trans h1.symm
      calc B = 1 * B * 1 := by simp
        _ = ((hU₂.unit⁻¹ : Matrix.GeneralLinearGroup (Fin n) F) : Matrix _ _ _) * (U₂ * B * V₂) *
              ((hV₂.unit⁻¹ : Matrix.GeneralLinearGroup (Fin n) F) : Matrix _ _ _) := by
            simp only [Matrix.mul_assoc]
            rw [hV2inv, Matrix.mul_one, ← Matrix.mul_assoc _ U₂, hU2inv, Matrix.one_mul]
        _ = ((hU₂.unit⁻¹ : Matrix.GeneralLinearGroup (Fin n) F) : Matrix _ _ _) * (U₁ * A * V₁) *
              ((hV₂.unit⁻¹ : Matrix.GeneralLinearGroup (Fin n) F) : Matrix _ _ _) := by rw [hB']
        _ = (M₁ : Matrix _ _ _) * A * (M₂ : Matrix _ _ _) := by
            simp [M₁, M₂, Matrix.mul_assoc]
    refine Finset.card_bij (fun p _ ↦ (M₁⁻¹ * p.1, p.2 * M₂⁻¹))
      (fun p hp ↦ ?_) (fun p₁ _ p₂ _ heq ↦ ?_) (fun q hq ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      have h1 : (M₁⁻¹ : Matrix.GeneralLinearGroup (Fin n) F) * M₁ = 1 := inv_mul_cancel M₁
      have h2 : M₂ * (M₂⁻¹ : Matrix.GeneralLinearGroup (Fin n) F) = 1 := mul_inv_cancel M₂
      calc ((M₁⁻¹ * p.1 : Matrix.GeneralLinearGroup (Fin n) F) : Matrix _ _ _) * A *
              ((p.2 * M₂⁻¹ : Matrix.GeneralLinearGroup (Fin n) F) : Matrix _ _ _)
          = ((M₁⁻¹ : Matrix.GeneralLinearGroup (Fin n) F) : Matrix _ _ _) *
              ((p.1 : Matrix _ _ _) * A * (p.2 : Matrix _ _ _)) *
              ((M₂⁻¹ : Matrix.GeneralLinearGroup (Fin n) F) : Matrix _ _ _) := by
            simp [Matrix.mul_assoc]
        _ = ((M₁⁻¹ : Matrix.GeneralLinearGroup (Fin n) F) : Matrix _ _ _) * B *
              ((M₂⁻¹ : Matrix.GeneralLinearGroup (Fin n) F) : Matrix _ _ _) := by rw [hp]
        _ = ((M₁⁻¹ : Matrix.GeneralLinearGroup (Fin n) F) : Matrix _ _ _) *
              ((M₁ : Matrix _ _ _) * A * (M₂ : Matrix _ _ _)) *
              ((M₂⁻¹ : Matrix.GeneralLinearGroup (Fin n) F) : Matrix _ _ _) := by rw [hBAM]
        _ = (((M₁⁻¹ * M₁ : Matrix.GeneralLinearGroup (Fin n) F) : Matrix _ _ _) * A) *
              ((M₂ * M₂⁻¹ : Matrix.GeneralLinearGroup (Fin n) F) : Matrix _ _ _) := by
            simp [Matrix.mul_assoc]
        _ = A := by rw [h1, h2]; simp
    · rcases Prod.mk.inj heq with ⟨h1, h2⟩
      exact Prod.ext (mul_left_cancel h1) (mul_right_cancel h2)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      refine ⟨(M₁ * q.1, q.2 * M₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · calc ((M₁ * q.1 : Matrix.GeneralLinearGroup (Fin n) F) : Matrix _ _ _) * A *
                ((q.2 * M₂ : Matrix.GeneralLinearGroup (Fin n) F) : Matrix _ _ _)
            = (M₁ : Matrix _ _ _) * ((q.1 : Matrix _ _ _) * A * (q.2 : Matrix _ _ _)) *
                (M₂ : Matrix _ _ _) := by simp [Matrix.mul_assoc]
          _ = (M₁ : Matrix _ _ _) * A * (M₂ : Matrix _ _ _) := by rw [hq]
          _ = B := hBAM.symm
      · simp
  set c := #{p : Matrix.GeneralLinearGroup (Fin n) F × Matrix.GeneralLinearGroup (Fin n) F |
    (p.1 : Matrix _ _ _) * A * (p.2 : Matrix _ _ _) = A}
  have hmem (p : Matrix.GeneralLinearGroup (Fin n) F × Matrix.GeneralLinearGroup (Fin n) F) :
      (p.1 : Matrix _ _ _) * A * (p.2 : Matrix _ _ _) ∈ Matrix.rankFinset (Fin n) (Fin n) F r := by
    rw [Matrix.mem_rankFinset, rank_mul_GL_right, rank_mul_GL_left, hA]
  have hsum :
      ∑ X : Matrix.GeneralLinearGroup (Fin n) F,
        ∑ Y : Matrix.GeneralLinearGroup (Fin n) F,
          f ((X : Matrix _ _ _) * A * (Y : Matrix _ _ _)) =
      c • ∑ B ∈ Matrix.rankFinset (Fin n) (Fin n) F r, f B := by
    rw [← Fintype.sum_prod_type',
      ← Finset.sum_fiberwise_of_maps_to
        (g := fun p : Matrix.GeneralLinearGroup (Fin n) F × Matrix.GeneralLinearGroup (Fin n) F ↦
          (p.1 : Matrix _ _ _) * A * (p.2 : Matrix _ _ _))
        (fun p _ ↦ hmem p)]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun B hB ↦ ?_
    have hsum_eq :
        ∑ p ∈ Finset.univ.filter
            (fun p : Matrix.GeneralLinearGroup (Fin n) F × Matrix.GeneralLinearGroup (Fin n) F ↦
              (p.1 : Matrix _ _ _) * A * (p.2 : Matrix _ _ _) = B),
          f ((p.1 : Matrix _ _ _) * A * (p.2 : Matrix _ _ _)) =
        ∑ _p ∈ Finset.univ.filter
            (fun p : Matrix.GeneralLinearGroup (Fin n) F × Matrix.GeneralLinearGroup (Fin n) F ↦
              (p.1 : Matrix _ _ _) * A * (p.2 : Matrix _ _ _) = B), f B :=
      Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
    rw [hsum_eq, Finset.sum_const, hfiber B ((Matrix.mem_rankFinset r B).mp hB)]
  have hcard_eq : Fintype.card (Matrix.GeneralLinearGroup (Fin n) F) ^ 2 =
      c * (Matrix.rankFinset (Fin n) (Fin n) F r).card := by
    have h1 := Finset.card_eq_sum_card_fiberwise (s := Finset.univ)
      (t := Matrix.rankFinset (Fin n) (Fin n) F r)
      (f := fun p : Matrix.GeneralLinearGroup (Fin n) F × Matrix.GeneralLinearGroup (Fin n) F ↦
        (p.1 : Matrix _ _ _) * A * (p.2 : Matrix _ _ _))
      (fun p _ ↦ hmem p)
    rw [Finset.card_univ, Fintype.card_prod, ← sq] at h1
    rw [h1]
    have h2 : ∑ B ∈ Matrix.rankFinset (Fin n) (Fin n) F r,
        #{p : Matrix.GeneralLinearGroup (Fin n) F × Matrix.GeneralLinearGroup (Fin n) F |
          (p.1 : Matrix _ _ _) * A * (p.2 : Matrix _ _ _) = B} =
        ∑ _B ∈ Matrix.rankFinset (Fin n) (Fin n) F r, c :=
      Finset.sum_congr rfl fun B hB ↦ hfiber B ((Matrix.mem_rankFinset r B).mp hB)
    rw [h2, Finset.sum_const, smul_eq_mul, mul_comm]
  have hc_real : ((Fintype.card (Matrix.GeneralLinearGroup (Fin n) F) : ℝ) ^ 2)⁻¹ * (c : ℝ) =
      ((Matrix.rankFinset (Fin n) (Fin n) F r).card : ℝ)⁻¹ := by
    have hcr : (Fintype.card (Matrix.GeneralLinearGroup (Fin n) F) : ℝ) ^ 2 =
        (c : ℝ) * ((Matrix.rankFinset (Fin n) (Fin n) F r).card : ℝ) := by
      exact_mod_cast hcard_eq
    field_simp [hGL_pos.ne', hM_pos.ne']
    linarith
  rw [hsum, ← Nat.cast_smul_eq_nsmul ℝ c, smul_smul, hc_real]

end RankCounting

/-! ### Section 2.7: Random projections -/

section RandomProjections

/-- **Random projection subspace bound** (`lem:random-proj-subspaces`, `eq:subspace-doesnt-shrink`,
`ff-rank.tex:2195`): for a subspace `S ≤ F^n`, a uniformly random matrix
`X : Matrix (Fin d) (Fin n) F`, and any integer `t ≤ min (dim S) d`,
`Pr_X[dim(X(S)) ≤ t] ≤ 4 q^{-(dim(S) - t)(d - t)}`. -/
theorem prob_finrank_map_le (F : Type*) [Field F] [Fintype F] {n d : ℕ}
    (S : Submodule F (Fin n → F)) {t : ℤ} (ht : t ≤ min (finrank F S : ℤ) (d : ℤ)) :
    (#{X : Matrix (Fin d) (Fin n) F | (finrank F (S.map X.mulVecLin) : ℤ) ≤ t} : ℝ) /
      (Fintype.card (Matrix (Fin d) (Fin n) F) : ℝ) ≤
    4 * (Fintype.card F : ℝ) ^ (-(((finrank F S : ℤ) - t) * ((d : ℤ) - t))) := by
  classical
  set q : ℝ := (Fintype.card F : ℝ)
  have hq : 2 ≤ q := by
    dsimp only [q]; exact_mod_cast Nat.succ_le_of_lt (Fintype.one_lt_card (α := F))
  have hq0 : 0 < q := by linarith
  by_cases ht0 : t < 0
  · have hemp :
        #{X : Matrix (Fin d) (Fin n) F | (finrank F (S.map X.mulVecLin) : ℤ) ≤ t} = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro X _; omega
    rw [hemp, Nat.cast_zero, zero_div]
    positivity
  · push Not at ht0
    lift t to ℕ using ht0
    set k := finrank F S
    have htk : t ≤ k := by omega
    have htd : t ≤ d := by omega
    have hkn : k ≤ n := by simpa [finrank_fin_fun] using Submodule.finrank_le S
    let bS : Basis (Fin k) F S := finBasisOfFinrankEq F S rfl
    obtain ⟨U, hU⟩ := Submodule.exists_isCompl S
    have hUdim : finrank F U = n - k := by
      have := Submodule.finrank_add_eq_of_isCompl hU
      simp only [finrank_fin_fun] at this; omega
    let bU : Basis (Fin (n - k)) F U := finBasisOfFinrankEq F U hUdim
    let eSum : Fin k ⊕ Fin (n - k) ≃ Fin n :=
      finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hkn))
    let bAll : Basis (Fin n) F (Fin n → F) :=
      ((bS.prod bU).map (Submodule.prodEquivOfIsCompl S U hU)).reindex eSum
    let T : (Fin n → F) ≃ₗ[F] (Fin n → F) :=
      bAll.equiv (Pi.basisFun F (Fin n)) (Equiv.refl (Fin n))
    let A : Matrix (Fin n) (Fin n) F := LinearMap.toMatrix' T.toLinearMap
    have hA_unit : IsUnit A := by
      refine ⟨⟨A, LinearMap.toMatrix' T.symm.toLinearMap, ?_, ?_⟩, rfl⟩
      · rw [← LinearMap.toMatrix'_mul]
        have hcomp : T.toLinearMap * T.symm.toLinearMap = 1 := by ext v i; simp
        rw [hcomp, LinearMap.toMatrix'_one]
      · rw [← LinearMap.toMatrix'_mul]
        have hcomp : T.symm.toLinearMap * T.toLinearMap = 1 := by ext v i; simp
        rw [hcomp, LinearMap.toMatrix'_one]
    let coordSub : Submodule F (Fin n → F) :=
      Submodule.span F (Set.range fun i : Fin k ↦ Pi.single (Fin.castLE hkn i) (1 : F))
    have hTS : S.map A.mulVecLin = coordSub := by
      have hA_lin : A.mulVecLin = T.toLinearMap := Matrix.toLin'_toMatrix' T.toLinearMap
      rw [hA_lin]
      have hSspan : S = Submodule.span F (Set.range fun i : Fin k ↦ (bS i : Fin n → F)) := by
        have h1 := bS.span_eq
        have h2 := congrArg (Submodule.map S.subtype) h1
        rw [Submodule.map_subtype_top, Submodule.map_span, ← Set.range_comp] at h2
        exact h2.symm
      rw [hSspan, Submodule.map_span]
      congr 1; ext v
      simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
      refine exists_congr fun i ↦ ?_
      have hb : bAll (Fin.castLE hkn i) = (bS i : Fin n → F) := by
        have he : eSum (Sum.inl i) = Fin.castLE hkn i := by
          ext; simp [eSum, finSumFinEquiv]
        rw [← he]
        simp only [bAll, Basis.reindex_apply, Equiv.symm_apply_apply, Basis.map_apply,
          Basis.prod_apply, Sum.elim_inl, Function.comp_apply]
        change (bS i : Fin n → F) + 0 = (bS i : Fin n → F)
        simp
      rw [← hb]
      simp [T, Basis.equiv_apply, Pi.basisFun_apply]
    let mulA : Matrix (Fin d) (Fin n) F ≃ Matrix (Fin d) (Fin n) F :=
      { toFun := fun X ↦ X * A
        invFun := fun X ↦ X * (hA_unit.unit⁻¹ : Matrix.GeneralLinearGroup (Fin n) F).1
        left_inv := fun X ↦ by
          dsimp only
          rw [Matrix.mul_assoc]
          have h1 : A * (hA_unit.unit⁻¹ : Matrix.GeneralLinearGroup (Fin n) F).1 = 1 := by
            have hmul := Units.mul_inv hA_unit.unit
            rwa [hA_unit.unit_spec] at hmul
          rw [h1, Matrix.mul_one]
        right_inv := fun X ↦ by
          dsimp only
          rw [Matrix.mul_assoc]
          have h1 : (hA_unit.unit⁻¹ : Matrix.GeneralLinearGroup (Fin n) F).1 * A = 1 := by
            have hmul := Units.inv_mul hA_unit.unit
            rwa [hA_unit.unit_spec] at hmul
          rw [h1, Matrix.mul_one] }
    have hcard_eq :
        #{X : Matrix (Fin d) (Fin n) F | finrank F (S.map X.mulVecLin) ≤ t} =
        #{X : Matrix (Fin d) (Fin n) F | finrank F (coordSub.map X.mulVecLin) ≤ t} := by
      refine Finset.card_bij (fun X _ ↦ mulA.symm X) (fun X hX ↦ ?_)
        (fun _ _ _ _ h ↦ mulA.symm.injective h) (fun Y hY ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hX ⊢
        have hcomp : coordSub.map (mulA.symm X).mulVecLin = S.map X.mulVecLin := by
          rw [← hTS, ← Submodule.map_comp, ← Matrix.mulVecLin_mul]
          have : mulA.symm X * A = X := mulA.apply_symm_apply X
          rw [this]
        rwa [hcomp]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hY
        refine ⟨mulA Y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, mulA.symm_apply_apply Y⟩
        have hcomp : S.map (mulA Y).mulVecLin = coordSub.map Y.mulVecLin := by
          rw [← hTS, ← Submodule.map_comp, ← Matrix.mulVecLin_mul]; rfl
        rwa [hcomp]
    have hfinSub : Finite (SubspaceOfDim F d t) := by
      have : Finite (Submodule F (Fin d → F)) :=
        Finite.of_injective (fun W : Submodule F (Fin d → F) ↦ (W : Set (Fin d → F)))
          (fun _ _ h ↦ SetLike.coe_injective h)
      exact Subtype.finite
    let := Fintype.ofFinite (SubspaceOfDim F d t)
    have hcover :
        Finset.univ.filter (fun X : Matrix (Fin d) (Fin n) F ↦
          finrank F (coordSub.map X.mulVecLin) ≤ t) ⊆
        Finset.univ.biUnion (fun B : SubspaceOfDim F d t ↦
          Finset.univ.filter (fun X : Matrix (Fin d) (Fin n) F ↦
            coordSub.map X.mulVecLin ≤ B.1)) := by
      intro X hX
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hX
      set W := coordSub.map X.mulVecLin
      obtain ⟨V, hV⟩ := Submodule.exists_isCompl W
      have hVdim : finrank F V = d - finrank F W := by
        have := Submodule.finrank_add_eq_of_isCompl hV
        simp only [finrank_fin_fun] at this; omega
      let bV : Basis (Fin (d - finrank F W)) F V := finBasisOfFinrankEq F V hVdim
      have hsub_le : t - finrank F W ≤ d - finrank F W := by omega
      let V' : Submodule F (Fin d → F) :=
        Submodule.span F (Set.range fun i : Fin (t - finrank F W) ↦
          (bV (Fin.castLE hsub_le i) : Fin d → F))
      have hV'le : V' ≤ V := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (bV _).2)
      have hV'dim : finrank F V' = t - finrank F W := by
        have hli : LinearIndependent F
            (fun i : Fin (t - finrank F W) ↦ (bV (Fin.castLE hsub_le i) : Fin d → F)) := by
          have h1 := bV.linearIndependent.comp (Fin.castLE hsub_le) (Fin.castLE_injective hsub_le)
          exact h1.map' V.subtype (Submodule.ker_subtype V)
        rw [finrank_span_eq_card hli, Fintype.card_fin]
      have hdisj : W ⊓ V' = ⊥ := eq_bot_iff.mpr (by
        calc W ⊓ V' ≤ W ⊓ V := inf_le_inf_left W hV'le
          _ = ⊥ := hV.inf_eq_bot)
      have hdim : finrank F (W ⊔ V' : Submodule F (Fin d → F)) = t := by
        have hmod := Submodule.finrank_sup_add_finrank_inf_eq W V'
        rw [hdisj, finrank_bot, add_zero, hV'dim] at hmod
        omega
      exact Finset.mem_biUnion.mpr ⟨⟨W ⊔ V', hdim⟩, Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_sup_left⟩⟩
    have hcount_B (B : SubspaceOfDim F d t) :
        #{X : Matrix (Fin d) (Fin n) F | coordSub.map X.mulVecLin ≤ B.1} =
          Fintype.card F ^ (k * t + (n - k) * d) := by
      have hiff (X : Matrix (Fin d) (Fin n) F) :
          coordSub.map X.mulVecLin ≤ B.1 ↔
            ∀ j : Fin n, j.1 < k → X.col j ∈ B.1 := by
        rw [Submodule.map_span, Submodule.span_le]
        constructor
        · intro h j hj
          have hmem := h ⟨Pi.single j 1, ⟨⟨j.1, hj⟩, rfl⟩, rfl⟩
          simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single, Matrix.col] using hmem
        · rintro h _ ⟨_, ⟨i, rfl⟩, rfl⟩
          simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single, Matrix.col] using
            h (Fin.castLE hkn i) i.2
      let eSub : {X : Matrix (Fin d) (Fin n) F // coordSub.map X.mulVecLin ≤ B.1} ≃
          (Fin k → B.1) × (Fin (n - k) → (Fin d → F)) :=
        { toFun := fun X ↦
            (fun i ↦ ⟨X.1.col (Fin.castLE hkn i), (hiff X.1).mp X.2 _ i.2⟩,
             fun j ↦ X.1.col (eSum (Sum.inr j)))
          invFun := fun p ↦
            ⟨Matrix.of fun r c ↦ match eSum.symm c with
                | Sum.inl i => (p.1 i).1 r
                | Sum.inr j => p.2 j r,
             (hiff _).mpr fun c hc ↦ by
               have hce : eSum.symm c = Sum.inl ⟨c.1, hc⟩ := by
                 apply eSum.injective
                 simp only [Equiv.apply_symm_apply]
                 ext; simp [eSum, finSumFinEquiv]
               have hcol : (Matrix.of fun r c' ↦ match eSum.symm c' with
                   | Sum.inl i => (p.1 i).1 r
                   | Sum.inr j => p.2 j r).col c = (p.1 ⟨c.1, hc⟩).1 := by
                 ext r; simp [Matrix.col, hce]
               rw [hcol]; exact (p.1 ⟨c.1, hc⟩).2⟩
          left_inv := fun X ↦ by
            apply Subtype.ext; ext r c
            dsimp only
            cases h : eSum.symm c with
            | inl i =>
              have hc : c = Fin.castLE hkn i := by
                have := congrArg eSum h
                rw [Equiv.apply_symm_apply] at this
                rw [this]; ext; simp [eSum, finSumFinEquiv]
              rw [Matrix.of_apply, h]
              simp [Matrix.col, hc]
            | inr j =>
              have hc : c = eSum (Sum.inr j) := by
                have := congrArg eSum h; simpa using this
              rw [Matrix.of_apply, h]
              simp [Matrix.col, hc]
          right_inv := fun p ↦ by
            ext i r
            · have he : eSum.symm (Fin.castLE hkn i) = Sum.inl i := by
                apply eSum.injective; simp only [Equiv.apply_symm_apply]
                ext; simp [eSum, finSumFinEquiv]
              simp [Matrix.col, he]
            · simp [Matrix.col] }
      have hBcard : Fintype.card B.1 = Fintype.card F ^ t := by
        rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F) (V := B.1),
          Nat.card_eq_fintype_card, B.2]
      rw [← Fintype.card_subtype, Fintype.card_congr eSub, Fintype.card_prod, Fintype.card_fun,
        Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
        hBcard, ← pow_mul, ← pow_mul, ← pow_add, mul_comm t k, mul_comm d (n - k)]
    have hcard_mat : Fintype.card (Matrix (Fin d) (Fin n) F) = Fintype.card F ^ (d * n) := by
      rw [← Nat.card_eq_fintype_card, card_matrix, Nat.card_eq_fintype_card,
        Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin,
        mul_comm n d]
    have hcast_filter :
        #{X : Matrix (Fin d) (Fin n) F | (finrank F (S.map X.mulVecLin) : ℤ) ≤ (t : ℤ)} =
        #{X : Matrix (Fin d) (Fin n) F | finrank F (S.map X.mulVecLin) ≤ t} := by
      congr 1; ext X; simp
    rw [hcast_filter, hcard_eq, hcard_mat]
    have hunion :
        (#{X : Matrix (Fin d) (Fin n) F | finrank F (coordSub.map X.mulVecLin) ≤ t} : ℝ) ≤
        (Fintype.card (SubspaceOfDim F d t) : ℝ) * q ^ (k * t + (n - k) * d) := by
      have h1 := (Finset.card_le_card hcover).trans Finset.card_biUnion_le
      have h2 : ∑ B : SubspaceOfDim F d t,
          #{X : Matrix (Fin d) (Fin n) F | coordSub.map X.mulVecLin ≤ B.1} =
          Fintype.card (SubspaceOfDim F d t) * Fintype.card F ^ (k * t + (n - k) * d) := by
        simp [hcount_B]
      rw [h2] at h1
      dsimp only [q]
      exact_mod_cast h1
    have hsub_card : (Fintype.card (SubspaceOfDim F d t) : ℝ) = qBinom q d t := by
      simpa [Nat.card_eq_fintype_card] using card_subspaceOfDim F d t
    have hqb := (qBinom_bounds hq htd).2
    have hpow_div :
        q ^ (t * (d - t)) * q ^ (k * t + (n - k) * d) / q ^ (d * n) =
        q ^ (-(((k : ℤ) - (t : ℤ)) * ((d : ℤ) - (t : ℤ)))) := by
      rw [← pow_add, ← zpow_natCast q, ← zpow_natCast q, ← zpow_sub₀ hq0.ne']
      congr 1
      have h1 : (t * (d - t) : ℕ) = t * d - t * t := Nat.mul_sub_left_distrib t d t
      have h2 : ((n - k) * d : ℕ) = n * d - k * d := Nat.mul_sub_right_distrib n k d
      have hkn' : k * d ≤ n * d := Nat.mul_le_mul_right d hkn
      have htt' : t * t ≤ t * d := Nat.mul_le_mul_left t htd
      zify [htd, hkn, htk, hkn', htt'] at h1 h2 ⊢
      linarith
    calc (#{X : Matrix (Fin d) (Fin n) F | finrank F (coordSub.map X.mulVecLin) ≤ t} : ℝ) /
            ((Fintype.card F ^ (d * n) : ℕ) : ℝ)
        ≤ ((Fintype.card (SubspaceOfDim F d t) : ℝ) * q ^ (k * t + (n - k) * d)) /
            q ^ (d * n) := by
          rw [Nat.cast_pow]; gcongr
      _ = qBinom q d t * q ^ (k * t + (n - k) * d) / q ^ (d * n) := by rw [hsub_card]
      _ ≤ (4 * q ^ (t * (d - t))) * q ^ (k * t + (n - k) * d) / q ^ (d * n) := by
          gcongr
      _ = 4 * (q ^ (t * (d - t)) * q ^ (k * t + (n - k) * d) / q ^ (d * n)) := by ring
      _ = 4 * q ^ (-(((k : ℤ) - (t : ℤ)) * ((d : ℤ) - (t : ℤ)))) := by rw [hpow_div]

/-- **Random projection exponential moment bound** (`lem:random-proj-subspaces`,
`eq:subspace-shrink-expectation`, `ff-rank.tex:2204`):
for a subspace `S ≤ F^n` and `T ≤ min (dim S) d`,
`E_X[q^{T - min(T, dim(X(S)))}] ≤ 1 + 8 q^{-(dim(S) - T + 1)(d - T + 1) + 1}`. -/
theorem expect_pow_sub_min_finrank_map (F : Type*) [Field F] [Fintype F] {n d : ℕ}
    (S : Submodule F (Fin n → F)) {T : ℤ} (hT : T ≤ min (finrank F S : ℤ) (d : ℤ)) :
    (∑ X : Matrix (Fin d) (Fin n) F,
        (Fintype.card F : ℝ) ^ (T - min T (finrank F (S.map X.mulVecLin) : ℤ))) /
      (Fintype.card (Matrix (Fin d) (Fin n) F) : ℝ) ≤
    1 + 8 * (Fintype.card F : ℝ) ^
      (-(((finrank F S : ℤ) - T + 1) * ((d : ℤ) - T + 1)) + 1) := by
  classical
  set q : ℝ := (Fintype.card F : ℝ)
  have hq : 2 ≤ q := by
    dsimp only [q]; exact_mod_cast Nat.succ_le_of_lt (Fintype.one_lt_card (α := F))
  have hq0 : 0 < q := by linarith
  have hNpos : (0 : ℝ) < Fintype.card (Matrix (Fin d) (Fin n) F) := by
    exact_mod_cast Fintype.card_pos (α := Matrix (Fin d) (Fin n) F)
  by_cases hT0 : T ≤ 0
  · have hterm (X : Matrix (Fin d) (Fin n) F) :
        q ^ (T - min T (finrank F (S.map X.mulVecLin) : ℤ)) = 1 := by
      rw [min_eq_left (le_trans hT0 (Int.natCast_nonneg _)), sub_self, zpow_zero]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      div_self hNpos.ne']
    have : 0 ≤ 8 * q ^ (-(((finrank F S : ℤ) - T + 1) * ((d : ℤ) - T + 1)) + 1) := by positivity
    linarith
  · push Not at hT0
    lift T to ℕ using hT0.le
    set k := finrank F S
    have hTk : T ≤ k := by omega
    have hTd : T ≤ d := by omega
    have hpt (X : Matrix (Fin d) (Fin n) F) :
        q ^ ((T : ℤ) - min (T : ℤ) (finrank F (S.map X.mulVecLin) : ℤ)) ≤
          1 + ∑ t ∈ Finset.range T,
            if finrank F (S.map X.mulVecLin) = t then q ^ (T - t) else 0 := by
      by_cases hge : T ≤ finrank F (S.map X.mulVecLin)
      · rw [min_eq_left (by exact_mod_cast hge), sub_self, zpow_zero]
        have : 0 ≤ ∑ t ∈ Finset.range T,
            if finrank F (S.map X.mulVecLin) = t then q ^ (T - t) else 0 :=
          Finset.sum_nonneg fun t _ ↦ by split_ifs <;> positivity
        linarith
      · push Not at hge
        have hmin : min (T : ℤ) (finrank F (S.map X.mulVecLin) : ℤ) =
            (finrank F (S.map X.mulVecLin) : ℤ) := min_eq_right (by exact_mod_cast hge.le)
        rw [hmin, show (T : ℤ) - (finrank F (S.map X.mulVecLin) : ℤ) =
            ((T - finrank F (S.map X.mulVecLin) : ℕ) : ℤ) by omega, zpow_natCast]
        rw [Finset.sum_eq_single (finrank F (S.map X.mulVecLin))]
        · simp
        · intro t _ ht; simp [Ne.symm ht]
        · intro h; exact absurd (Finset.mem_range.mpr hge) h
    have hsum1 :
        (∑ X : Matrix (Fin d) (Fin n) F,
            q ^ ((T : ℤ) - min (T : ℤ) (finrank F (S.map X.mulVecLin) : ℤ))) /
          (Fintype.card (Matrix (Fin d) (Fin n) F) : ℝ) ≤
        1 + ∑ t ∈ Finset.range T, q ^ (T - t) *
          ((#{X : Matrix (Fin d) (Fin n) F | finrank F (S.map X.mulVecLin) ≤ t} : ℝ) /
            (Fintype.card (Matrix (Fin d) (Fin n) F) : ℝ)) := by
      have h1 := Finset.sum_le_sum fun X (_ : X ∈ Finset.univ) ↦ hpt X
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        Finset.sum_comm] at h1
      have hstep1 :
          (∑ X : Matrix (Fin d) (Fin n) F,
              q ^ ((T : ℤ) - min (T : ℤ) (finrank F (S.map X.mulVecLin) : ℤ))) /
            (Fintype.card (Matrix (Fin d) (Fin n) F) : ℝ) ≤
          1 + ∑ t ∈ Finset.range T,
            (∑ X : Matrix (Fin d) (Fin n) F,
              if finrank F (S.map X.mulVecLin) = t then q ^ (T - t) else 0) /
            (Fintype.card (Matrix (Fin d) (Fin n) F) : ℝ) := by
        have hdiv := div_le_div_of_nonneg_right h1 hNpos.le
        rw [add_div, div_self hNpos.ne'] at hdiv
        have hsum_div :
            (∑ t ∈ Finset.range T, ∑ X : Matrix (Fin d) (Fin n) F,
                if finrank F (S.map X.mulVecLin) = t then q ^ (T - t) else 0) /
              (Fintype.card (Matrix (Fin d) (Fin n) F) : ℝ) =
            ∑ t ∈ Finset.range T,
              (∑ X : Matrix (Fin d) (Fin n) F,
                if finrank F (S.map X.mulVecLin) = t then q ^ (T - t) else 0) /
              (Fintype.card (Matrix (Fin d) (Fin n) F) : ℝ) := by
          simp_rw [div_eq_mul_inv, Finset.sum_mul]
        rwa [hsum_div] at hdiv
      refine hstep1.trans (add_le_add_right (Finset.sum_le_sum fun t _ ↦ ?_) 1)
      have hite :
          (∑ X : Matrix (Fin d) (Fin n) F,
              if finrank F (S.map X.mulVecLin) = t then q ^ (T - t) else 0) =
          (#{X : Matrix (Fin d) (Fin n) F | finrank F (S.map X.mulVecLin) = t} : ℝ) *
            q ^ (T - t) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      rw [hite, mul_comm _ (q ^ (T - t)), mul_div_assoc]
      refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hNpos.le) (by positivity)
      have hsub :
          #{X : Matrix (Fin d) (Fin n) F | finrank F (S.map X.mulVecLin) = t} ≤
          #{X : Matrix (Fin d) (Fin n) F | finrank F (S.map X.mulVecLin) ≤ t} :=
        Finset.card_le_card fun X hX ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hX ⊢
          exact le_of_eq hX
      exact_mod_cast hsub
    set E : ℤ := ((k : ℤ) - (T : ℤ) + 1) * ((d : ℤ) - (T : ℤ) + 1)
    have hsum2 :
        ∑ t ∈ Finset.range T, q ^ (T - t) *
          ((#{X : Matrix (Fin d) (Fin n) F | finrank F (S.map X.mulVecLin) ≤ t} : ℝ) /
            (Fintype.card (Matrix (Fin d) (Fin n) F) : ℝ)) ≤
        4 * q ^ (-E + 1) * ∑ j ∈ Finset.range T, (1 / q) ^ j := by
      have hterm_le (t : ℕ) (ht : t ∈ Finset.range T) :
          q ^ (T - t) *
            ((#{X : Matrix (Fin d) (Fin n) F | finrank F (S.map X.mulVecLin) ≤ t} : ℝ) /
              (Fintype.card (Matrix (Fin d) (Fin n) F) : ℝ)) ≤
          4 * q ^ (-E + 1) * (1 / q) ^ (T - 1 - t) := by
        have htT : t < T := Finset.mem_range.mp ht
        have hpr := prob_finrank_map_le F S (t := (t : ℤ))
          (le_min (by exact_mod_cast htT.le.trans hTk) (by exact_mod_cast htT.le.trans hTd))
        have hfilt :
            #{X : Matrix (Fin d) (Fin n) F | (finrank F (S.map X.mulVecLin) : ℤ) ≤ (t : ℤ)} =
            #{X : Matrix (Fin d) (Fin n) F | finrank F (S.map X.mulVecLin) ≤ t} := by
          congr 1; ext X; simp
        rw [hfilt] at hpr
        calc q ^ (T - t) *
                ((#{X : Matrix (Fin d) (Fin n) F | finrank F (S.map X.mulVecLin) ≤ t} : ℝ) /
                  (Fintype.card (Matrix (Fin d) (Fin n) F) : ℝ))
            ≤ q ^ (T - t) * (4 * q ^ (-(((k : ℤ) - (t : ℤ)) * ((d : ℤ) - (t : ℤ))))) :=
              mul_le_mul_of_nonneg_left hpr (by positivity)
          _ = 4 * q ^ (((T - t : ℕ) : ℤ) + (-(((k : ℤ) - (t : ℤ)) * ((d : ℤ) - (t : ℤ))))) := by
              rw [← zpow_natCast q (T - t), zpow_add₀ hq0.ne']; ring
          _ ≤ 4 * q ^ ((-E + 1) - ((T - 1 - t : ℕ) : ℤ)) := by
              gcongr
              · linarith
              · set s : ℤ := (T : ℤ) - (t : ℤ)
                have hs1 : 1 ≤ s := by omega
                have hdiff : ((T - t : ℕ) : ℤ) = s := by omega
                have hdiff1 : ((T - 1 - t : ℕ) : ℤ) = s - 1 := by omega
                rw [hdiff, hdiff1]
                have hexpand :
                    ((k : ℤ) - (t : ℤ)) * ((d : ℤ) - (t : ℤ)) =
                      E + (s - 1) * (((k : ℤ) - (T : ℤ)) + ((d : ℤ) - (T : ℤ)) + s + 1) := by
                  simp only [E, s]; ring
                have hge : (s - 1) * (s + 1) ≤
                    (s - 1) * (((k : ℤ) - (T : ℤ)) + ((d : ℤ) - (T : ℤ)) + s + 1) := by
                  have hkd : 0 ≤ ((k : ℤ) - (T : ℤ)) + ((d : ℤ) - (T : ℤ)) := by omega
                  nlinarith
                have hsq : 2 * (s - 1) ≤ (s - 1) * (s + 1) := by nlinarith
                linarith
          _ = 4 * q ^ (-E + 1) * (1 / q) ^ (T - 1 - t) := by
              rw [zpow_sub₀ hq0.ne', zpow_natCast, one_div_pow]; ring
      calc ∑ t ∈ Finset.range T, q ^ (T - t) *
              ((#{X : Matrix (Fin d) (Fin n) F | finrank F (S.map X.mulVecLin) ≤ t} : ℝ) /
                (Fintype.card (Matrix (Fin d) (Fin n) F) : ℝ))
          ≤ ∑ t ∈ Finset.range T, 4 * q ^ (-E + 1) * (1 / q) ^ (T - 1 - t) :=
            Finset.sum_le_sum hterm_le
        _ = 4 * q ^ (-E + 1) * ∑ t ∈ Finset.range T, (1 / q) ^ (T - 1 - t) := by
            rw [← Finset.mul_sum]
        _ = 4 * q ^ (-E + 1) * ∑ j ∈ Finset.range T, (1 / q) ^ j := by
            congr 1
            refine Finset.sum_bij (fun t _ ↦ T - 1 - t) (fun t ht ↦ ?_)
              (fun t₁ ht₁ t₂ ht₂ h ↦ ?_) (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
            · rw [Finset.mem_range] at ht ⊢; omega
            · rw [Finset.mem_range] at ht₁ ht₂; omega
            · rw [Finset.mem_range] at hj
              exact ⟨T - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
    have hgeom : ∑ j ∈ Finset.range T, (1 / q) ^ j ≤ 2 := by
      rw [geom_sum_eq (by have : 1 / q < 1 := (div_lt_one hq0).mpr (by linarith); exact this.ne)]
      have hdiv : ((1 / q) ^ T - 1) / (1 / q - 1) = (1 - (1 / q) ^ T) / (1 - 1 / q) := by
        rw [← neg_sub 1 ((1 / q) ^ T), ← neg_sub 1 (1 / q), neg_div_neg_eq]
      rw [hdiv, div_le_iff₀ (by rw [sub_pos, div_lt_one hq0]; linarith)]
      have h1 : 0 ≤ (1 / q) ^ T := by positivity
      have h2 : 1 / q ≤ 1 / 2 := by rw [one_div_le_one_div hq0 zero_lt_two]; exact hq
      linarith
    have hcomb := hsum1.trans (add_le_add_right
      (hsum2.trans (mul_le_mul_of_nonneg_left hgeom (by positivity))) 1)
    have hrhs : (1 : ℝ) + 4 * q ^ (-E + 1) * 2 = 1 + 8 * q ^ (-E + 1) := by ring
    rwa [hrhs] at hcomb

/-- **Left random matrix projection** (`lem:random-proj-matrices` (i), `ff-rank.tex:2261`):
for `M ∈ F^{n × m}`, `t ≤ min (rk M) d`, and uniformly random `X ∈ F^{d × n}`,
`Pr[rk(X * M) ≤ t] ≤ 4 q^{-(rk(M) - t)(d - t)}`. -/
theorem prob_rank_mul_left_le (F : Type*) [Field F] [Fintype F] {n m d : ℕ}
    (M : Matrix (Fin n) (Fin m) F) {t : ℤ} (ht : t ≤ min (M.rank : ℤ) (d : ℤ)) :
    (#{X : Matrix (Fin d) (Fin n) F | ((X * M).rank : ℤ) ≤ t} : ℝ) /
      (Fintype.card (Matrix (Fin d) (Fin n) F) : ℝ) ≤
    4 * (Fintype.card F : ℝ) ^ (-(((M.rank : ℤ) - t) * ((d : ℤ) - t))) := by
  classical
  have hS : finrank F (LinearMap.range M.mulVecLin) = M.rank := rfl
  have hmap (X : Matrix (Fin d) (Fin n) F) :
      finrank F ((LinearMap.range M.mulVecLin).map X.mulVecLin) = (X * M).rank := by
    rw [← LinearMap.range_comp, ← Matrix.mulVecLin_mul]; rfl
  simpa only [hS, hmap] using prob_finrank_map_le F (LinearMap.range M.mulVecLin) ht

/-- **Right random matrix projection** (`lem:random-proj-matrices` (ii), `ff-rank.tex:2263`):
for `M ∈ F^{n × m}`, `t ≤ min (rk M) d`, and uniformly random `Y ∈ F^{m × d}`,
`Pr[rk(M * Y) ≤ t] ≤ 4 q^{-(rk(M) - t)(d - t)}`. -/
theorem prob_rank_mul_right_le (F : Type*) [Field F] [Fintype F] {n m d : ℕ}
    (M : Matrix (Fin n) (Fin m) F) {t : ℤ} (ht : t ≤ min (M.rank : ℤ) (d : ℤ)) :
    (#{Y : Matrix (Fin m) (Fin d) F | ((M * Y).rank : ℤ) ≤ t} : ℝ) /
      (Fintype.card (Matrix (Fin m) (Fin d) F) : ℝ) ≤
    4 * (Fintype.card F : ℝ) ^ (-(((M.rank : ℤ) - t) * ((d : ℤ) - t))) := by
  classical
  have htr_rank : Mᵀ.rank = M.rank := Matrix.rank_transpose M
  have hleft := prob_rank_mul_left_le F (d := d) Mᵀ (t := t) (by rw [htr_rank]; exact ht)
  rw [htr_rank] at hleft
  have hcard1 :
      #{Y : Matrix (Fin m) (Fin d) F | ((M * Y).rank : ℤ) ≤ t} =
      #{X : Matrix (Fin d) (Fin m) F | ((X * Mᵀ).rank : ℤ) ≤ t} := by
    refine Finset.card_bij (fun Y _ ↦ Yᵀ) (fun Y hY ↦ ?_)
      (fun _ _ _ _ h ↦ Matrix.transpose_injective h) (fun X hX ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hY ⊢
      rwa [← Matrix.transpose_mul, Matrix.rank_transpose]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hX
      refine ⟨Xᵀ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Matrix.transpose_transpose X⟩
      have : (X * Mᵀ)ᵀ = M * Xᵀ := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      rwa [← this, Matrix.rank_transpose]
  have hcard2 :
      Fintype.card (Matrix (Fin m) (Fin d) F) = Fintype.card (Matrix (Fin d) (Fin m) F) :=
    Fintype.card_congr
      { toFun := Matrix.transpose
        invFun := Matrix.transpose
        left_inv := Matrix.transpose_transpose
        right_inv := Matrix.transpose_transpose }
  rw [hcard1, hcard2]
  exact hleft

end RandomProjections

end Papers.arxiv_2410_20094
