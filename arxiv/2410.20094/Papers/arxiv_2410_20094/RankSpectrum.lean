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
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import PaperLib.LinearAlgebra.RankEnumeration
public import Papers.arxiv_2410_20094.MatrixNorms
public import Papers.arxiv_2410_20094.QuadrantProb

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fourier Spectrum of Matrix Rank (`Γ_n` and Sun–Wang Formula)

Formalization of Section 3.2 and Appendix A of Alexander A. Sherstov and Andrey A. Storozhenko,
*The Communication Complexity of Approximating Matrix Rank* (`arXiv:2410.20094`), under standard
Lean axioms.

## Main definitions

* `Papers.arxiv_2410_20094.gammaMat`: the matrix-rank character average
  `Γ_n(s, t) = E_{rk A = s, rk B = t} ω^{⟨A, B⟩}`.

## Main results

* `gammaMat_full_eq_avg_diag` (`prop:gammatrace-n`), `gammaMat_full_eq` (`lem:sunwang`, Appendix A).
* `gammaMat_norm_le_one`, `gammaMat_symm`, `gammaMat_eq_sum_quadrantRankProb`, `gammaMat_poly`,
  `sum_q_exponent_le`, `gammaMat_norm_le` (`lem:gammaprop`).
-/

public section

namespace Papers.arxiv_2410_20094

open Finset Module Matrix

/-! ### Section 3.2 & Appendix A: The `Γ_n` function and Sun–Wang formula -/

section GammaFunction

/-- The matrix-rank character average `Γ_n(s, t) = E_{rk A = s, rk B = t} ω^{⟨A, B⟩}`
(`def:Gamma`, `ff-rank.tex:2767`). -/
noncomputable def gammaMat (F : Type*) [Field F] [Fintype F] (n s t : ℕ) : ℂ :=
  (((Matrix.rankFinset (Fin n) (Fin n) F s).card : ℂ) *
    ((Matrix.rankFinset (Fin n) (Fin n) F t).card : ℂ))⁻¹ *
    ∑ A ∈ Matrix.rankFinset (Fin n) (Fin n) F s,
      ∑ B ∈ Matrix.rankFinset (Fin n) (Fin n) F t, matChar A B

/-- Expanding formula for `gammaMat F n s t`. -/
theorem gammaMat_eq (F : Type*) [Field F] [Fintype F] (n s t : ℕ) :
    gammaMat F n s t =
      (((Matrix.rankFinset (Fin n) (Fin n) F s).card : ℂ) *
        ((Matrix.rankFinset (Fin n) (Fin n) F t).card : ℂ))⁻¹ *
        ∑ A ∈ Matrix.rankFinset (Fin n) (Fin n) F s,
          ∑ B ∈ Matrix.rankFinset (Fin n) (Fin n) F t, matChar A B := by
  unfold gammaMat; rfl

/-- `|Γ_n(s, t)| ≤ 1` (`lem:gammaprop` (1), `ff-rank.tex:2805`). -/
theorem gammaMat_norm_le_one (F : Type*) [Field F] [Fintype F]
    {n s t : ℕ} (hs : s ≤ n) (ht : t ≤ n) :
    ‖gammaMat F n s t‖ ≤ 1 := by
  have hMs_pos : (0 : ℝ) < (Matrix.rankFinset (Fin n) (Fin n) F s).card := by
    have hne : (Matrix.rankFinset (Fin n) (Fin n) F s).Nonempty :=
      ⟨rankNormalForm F n n s, (Matrix.mem_rankFinset s _).mpr (rank_rankNormalForm F hs)⟩
    exact_mod_cast Finset.card_pos.mpr hne
  have hMt_pos : (0 : ℝ) < (Matrix.rankFinset (Fin n) (Fin n) F t).card := by
    have hne : (Matrix.rankFinset (Fin n) (Fin n) F t).Nonempty :=
      ⟨rankNormalForm F n n t, (Matrix.mem_rankFinset t _).mpr (rank_rankNormalForm F ht)⟩
    exact_mod_cast Finset.card_pos.mpr hne
  unfold gammaMat
  rw [norm_mul, norm_inv, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
  have hsum :
      ‖∑ A ∈ Matrix.rankFinset (Fin n) (Fin n) F s,
          ∑ B ∈ Matrix.rankFinset (Fin n) (Fin n) F t, matChar A B‖ ≤
      ((Matrix.rankFinset (Fin n) (Fin n) F s).card : ℝ) *
        ((Matrix.rankFinset (Fin n) (Fin n) F t).card : ℝ) := by
    calc _ ≤ ∑ A ∈ Matrix.rankFinset (Fin n) (Fin n) F s,
              ‖∑ B ∈ Matrix.rankFinset (Fin n) (Fin n) F t, matChar A B‖ := norm_sum_le _ _
      _ ≤ ∑ A ∈ Matrix.rankFinset (Fin n) (Fin n) F s,
              ∑ B ∈ Matrix.rankFinset (Fin n) (Fin n) F t, ‖matChar A B‖ :=
            Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _
      _ = ∑ _A ∈ Matrix.rankFinset (Fin n) (Fin n) F s,
              ∑ _B ∈ Matrix.rankFinset (Fin n) (Fin n) F t, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun B _ ↦ ?_
            exact norm_ffAddChar (F := F) _
      _ = _ := by simp
  calc (((Matrix.rankFinset (Fin n) (Fin n) F s).card : ℝ) *
        ((Matrix.rankFinset (Fin n) (Fin n) F t).card : ℝ))⁻¹ *
        ‖∑ A ∈ Matrix.rankFinset (Fin n) (Fin n) F s,
            ∑ B ∈ Matrix.rankFinset (Fin n) (Fin n) F t, matChar A B‖
      ≤ (((Matrix.rankFinset (Fin n) (Fin n) F s).card : ℝ) *
          ((Matrix.rankFinset (Fin n) (Fin n) F t).card : ℝ))⁻¹ *
        (((Matrix.rankFinset (Fin n) (Fin n) F s).card : ℝ) *
          ((Matrix.rankFinset (Fin n) (Fin n) F t).card : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 := inv_mul_cancel₀ (mul_pos hMs_pos hMt_pos).ne'

/-- Symmetry `Γ_n(s, t) = Γ_n(t, s)` (`lem:gammaprop` (2), `ff-rank.tex:2806`). -/
theorem gammaMat_symm (F : Type*) [Field F] [Fintype F] (n s t : ℕ) :
    gammaMat F n s t = gammaMat F n t s := by
  unfold gammaMat
  rw [mul_comm ((Matrix.rankFinset (Fin n) (Fin n) F s).card : ℂ), Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun B _ ↦ Finset.sum_congr rfl fun A _ ↦ matChar_comm A B

/-- **Sun–Wang trace representation of `Γ_n(n, r)`** (`prop:gammatrace-n`, `ff-rank.tex:5906`):
`Γ_n(n, r) = E_{X ∈ GL_n(F)} ω^{X_{1,1} + ... + X_{r,r}}`. -/
theorem gammaMat_full_eq_avg_diag (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {n r : ℕ} (hr : r ≤ n) :
    gammaMat F n n r =
      ((Fintype.card (Matrix.GeneralLinearGroup (Fin n) F) : ℂ))⁻¹ *
        ∑ X : Matrix.GeneralLinearGroup (Fin n) F,
          matChar (X : Matrix (Fin n) (Fin n) F) (rankNormalForm F n n r) := by
  set GLn := Matrix.GeneralLinearGroup (Fin n) F
  have hGL_pos : (0 : ℝ) < Fintype.card GLn := by exact_mod_cast Fintype.card_pos (α := GLn)
  have hsum_gl (f : Matrix (Fin n) (Fin n) F → ℂ) :
      ∑ Z ∈ Matrix.rankFinset (Fin n) (Fin n) F n, f Z =
        ∑ Z : GLn, f (Z : Matrix (Fin n) (Fin n) F) := by
    refine Finset.sum_bij
      (fun Z hZ ↦ (glEquivRankFinset F n).symm ⟨Z, (Matrix.mem_rankFinset n Z).mp hZ⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun Z₁ h₁ Z₂ h₂ h ↦ by
        have := congrArg (glEquivRankFinset F n) h
        simpa using congrArg Subtype.val this)
      (fun U _ ↦ ⟨(U : Matrix (Fin n) (Fin n) F),
        (Matrix.mem_rankFinset n _).mpr (glEquivRankFinset F n U).2,
        (glEquivRankFinset F n).left_inv U⟩)
      (fun _ _ ↦ rfl)
  have hstep1 :
      gammaMat F n n r =
      ((Fintype.card GLn : ℂ))⁻¹ *
        ∑ Z : GLn, (((Fintype.card GLn : ℂ) ^ 2)⁻¹ *
          ∑ X : GLn, ∑ Y : GLn,
            matChar (Z : Matrix (Fin n) (Fin n) F)
              ((X : Matrix (Fin n) (Fin n) F) * rankNormalForm F n n r *
                (Y : Matrix (Fin n) (Fin n) F))) := by
    unfold gammaMat
    rw [← card_GL_eq_rankFinset F n, hsum_gl]
    rw [mul_inv, mul_assoc, Finset.mul_sum]
    refine congrArg (_ * ·) (Finset.sum_congr rfl fun Z _ ↦ ?_)
    have havg := avg_GL_mul_rank (F := F) (E := ℂ) (rank_rankNormalForm F hr)
      (fun B ↦ matChar (Z : Matrix (Fin n) (Fin n) F) B)
    simpa [Complex.real_smul] using havg.symm
  rw [hstep1]
  have hswap :
      ∑ Z : GLn, (((Fintype.card GLn : ℂ) ^ 2)⁻¹ *
        ∑ X : GLn, ∑ Y : GLn,
          matChar (Z : Matrix (Fin n) (Fin n) F)
            ((X : Matrix (Fin n) (Fin n) F) * rankNormalForm F n n r *
              (Y : Matrix (Fin n) (Fin n) F))) =
      ((Fintype.card GLn : ℂ) ^ 2)⁻¹ *
        ∑ X : GLn, ∑ Y : GLn, ∑ Z : GLn,
          matChar ((X : Matrix (Fin n) (Fin n) F)ᵀ * (Z : Matrix (Fin n) (Fin n) F) *
            (Y : Matrix (Fin n) (Fin n) F)ᵀ) (rankNormalForm F n n r) := by
    rw [← Finset.mul_sum]
    refine congrArg (((Fintype.card GLn : ℂ) ^ 2)⁻¹ * ·) ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun X _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun Y _ ↦ Finset.sum_congr rfl fun Z _ ↦ ?_
    rw [matChar_eq_ffAddChar, matChar_eq_ffAddChar, matInner_mul_left_right]
  rw [hswap]
  have htr_gl (U : GLn) : ∃ U' : GLn, (U' : Matrix (Fin n) (Fin n) F) =
      (U : Matrix (Fin n) (Fin n) F)ᵀ := by
    refine ⟨⟨(U : Matrix (Fin n) (Fin n) F)ᵀ,
      ((U⁻¹ : GLn) : Matrix (Fin n) (Fin n) F)ᵀ, ?_, ?_⟩, rfl⟩
    · rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
    · rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
  have hinner (X Y : GLn) :
      ∑ Z : GLn, matChar ((X : Matrix (Fin n) (Fin n) F)ᵀ * (Z : Matrix (Fin n) (Fin n) F) *
        (Y : Matrix (Fin n) (Fin n) F)ᵀ) (rankNormalForm F n n r) =
      ∑ Z : GLn, matChar (Z : Matrix (Fin n) (Fin n) F) (rankNormalForm F n n r) := by
    obtain ⟨Xt, hXt⟩ := htr_gl X
    obtain ⟨Yt, hYt⟩ := htr_gl Y
    have heq (Z : GLn) : (X : Matrix (Fin n) (Fin n) F)ᵀ * (Z : Matrix (Fin n) (Fin n) F) *
        (Y : Matrix (Fin n) (Fin n) F)ᵀ =
        ((Xt * Z * Yt : GLn) : Matrix (Fin n) (Fin n) F) := by
      dsimp only [GLn] at *
      rw [Units.val_mul, Units.val_mul, hXt, hYt]
    simp_rw [heq]
    calc ∑ Z : GLn, matChar ((Xt * Z * Yt : GLn) : Matrix (Fin n) (Fin n) F)
            (rankNormalForm F n n r)
        = ∑ Z : GLn, matChar ((Xt * (Z * Yt) : GLn) : Matrix (Fin n) (Fin n) F)
            (rankNormalForm F n n r) := by
          refine Finset.sum_congr rfl fun Z _ ↦ by rw [mul_assoc]
      _ = ∑ Z : GLn, matChar ((Xt * Z : GLn) : Matrix (Fin n) (Fin n) F)
            (rankNormalForm F n n r) :=
          sum_GL_mul_right Yt (fun U ↦ matChar ((Xt * U : GLn) : Matrix (Fin n) (Fin n) F)
            (rankNormalForm F n n r))
      _ = ∑ Z : GLn, matChar (Z : Matrix (Fin n) (Fin n) F) (rankNormalForm F n n r) :=
          sum_GL_mul_left Xt (fun U ↦ matChar (U : Matrix (Fin n) (Fin n) F)
            (rankNormalForm F n n r))
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hGL_ne : (Fintype.card GLn : ℂ) ≠ 0 := by exact_mod_cast hGL_pos.ne'
  dsimp only [GLn] at hGL_ne ⊢
  field_simp [hGL_ne]

/-- Lower-triangular nonsingular matrices parametrized by diagonal units and subdiagonal entries. -/
private abbrev LowerTriData (F : Type*) [Field F] (n : ℕ) :=
  (Fin n → Fˣ) × ({p : Fin n × Fin n // p.2.1 < p.1.1} → F)

private def lowerTriMat {F : Type*} [Field F] {n : ℕ} (d : LowerTriData F n) :
    Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j ↦
    if h : j.1 < i.1 then d.2 ⟨(i, j), h⟩
    else if i = j then (d.1 i : F)
    else 0

private theorem ffAddChar_sum {F ι : Type*} [Field F] [Fintype F] (s : Finset ι) (g : ι → F) :
    ffAddChar F (∑ k ∈ s, g k) = ∏ k ∈ s, ffAddChar F (g k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, ffAddChar_add, ih]

private theorem lowerTriMat_det {F : Type*} [Field F] {n : ℕ} (d : LowerTriData F n) :
    (lowerTriMat d).det = ∏ i : Fin n, (d.1 i : F) := by
  rw [Matrix.det_of_isLowerTriangular (lowerTriMat d) (fun i j hij ↦ by
    have hij' : i < j := hij
    have hnot : ¬(j < i) := not_lt_of_gt hij'
    have hne : i ≠ j := ne_of_lt hij'
    simp [lowerTriMat, hnot, hne])]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp [lowerTriMat]

private noncomputable def lowerTriGL {F : Type*} [Field F] {n : ℕ} (d : LowerTriData F n) :
    Matrix.GeneralLinearGroup (Fin n) F :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (lowerTriMat d) (by
    rw [lowerTriMat_det]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (d.1 i).ne_zero)

/-- **Sun–Wang formula for `Γ_n(n, r)`** (`lem:sunwang`, Appendix A `ff-rank.tex:5930`):
for any `r ≤ n`,
`Γ_n(n, r) = (-1)^r * q^(r.choose 2) / ∏_{i < r} (q^n - q^i)`. -/
theorem gammaMat_full_eq (F : Type*) [Field F] [Fintype F]
    {n r : ℕ} (hr : r ≤ n) :
    gammaMat F n n r =
      (-1 : ℂ) ^ r * (Fintype.card F : ℂ) ^ (r.choose 2) /
        ∏ i ∈ Finset.range r, ((Fintype.card F : ℂ) ^ n - (Fintype.card F : ℂ) ^ i) := by
  classical
  set q : ℕ := Fintype.card F
  set GLn := Matrix.GeneralLinearGroup (Fin n) F
  have hq1 : 1 < q := Fintype.one_lt_card (α := F)
  have hqR : 1 < (q : ℝ) := by exact_mod_cast hq1
  have hGL_ne : (Fintype.card GLn : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hLT_ne : (Fintype.card (LowerTriData F n) : ℂ) ≠ 0 := by
    have : Nonempty (LowerTriData F n) := ⟨(fun _ ↦ 1, fun _ ↦ 0)⟩
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have havg_XL :
      gammaMat F n n r =
      ((Fintype.card GLn : ℂ) * (Fintype.card (LowerTriData F n) : ℂ))⁻¹ *
        ∑ X : GLn, ∑ d : LowerTriData F n,
          matChar ((X : Matrix (Fin n) (Fin n) F) * lowerTriMat d) (rankNormalForm F n n r) := by
    rw [gammaMat_full_eq_avg_diag F hr]
    have hconst (d : LowerTriData F n) :
        ∑ X : GLn,
            matChar ((X : Matrix (Fin n) (Fin n) F) * lowerTriMat d) (rankNormalForm F n n r) =
        ∑ X : GLn, matChar (X : Matrix (Fin n) (Fin n) F) (rankNormalForm F n n r) := by
      simpa [lowerTriGL] using
        sum_GL_mul_right (lowerTriGL d)
          (fun X ↦ matChar (X : Matrix _ _ _) (rankNormalForm F n n r))
    rw [Finset.sum_comm]
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    dsimp only [GLn] at hGL_ne ⊢
    field_simp [hGL_ne, hLT_ne]
  let isNice (X : Matrix (Fin n) (Fin n) F) : Prop :=
    ∀ i j : Fin n, i.1 < r → i.1 < j.1 → X i j = 0
  have hnice_diag_ne (U : GLn) (hU : isNice (U : Matrix (Fin n) (Fin n) F))
      (i : Fin n) (hi : i.1 < r) : (U : Matrix (Fin n) (Fin n) F) i i ≠ 0 := by
    set UM : Matrix (Fin n) (Fin n) F := (U : Matrix (Fin n) (Fin n) F)
    intro hzero
    let f : (Fin (i.1 + 1) → F) →ₗ[F] (Fin i.1 → F) :=
      { toFun := fun c j ↦
          ∑ k : Fin (i.1 + 1), c k * UM ⟨k.1, by omega⟩ ⟨j.1, by omega⟩
        map_add' := fun c₁ c₂ ↦ by
          ext j; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun a c ↦ by
          ext j; simp [mul_assoc, Finset.mul_sum] }
    have hnotinj : ¬Function.Injective f := by
      intro hinj
      have hle := LinearMap.finrank_le_finrank_of_injective hinj
      simp only [finrank_fin_fun] at hle
      omega
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hnotinj
    push Not at hnotinj
    obtain ⟨c, hc_ker, hc_ne⟩ := hnotinj
    let c' : Fin n → F := fun k ↦ if h : k ≤ i then c ⟨k.1, Nat.lt_succ_of_le h⟩ else 0
    have hc'_ne : c' ≠ 0 := by
      intro h0
      apply hc_ne
      ext k
      have hk := congrFun h0 ⟨k.1, by omega⟩
      have hle : (⟨k.1, by omega⟩ : Fin n) ≤ i := Nat.lt_succ_iff.mp k.2
      simpa [c', hle] using hk
    have hmul0 : UMᵀ *ᵥ c' = 0 := by
      ext j
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply]
      by_cases hj : j.1 < i.1
      · have hfj := congrFun (LinearMap.mem_ker.mp hc_ker) ⟨j.1, hj⟩
        simp only [f, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hfj
        have hsum_eq :
            ∑ k : Fin n, UM k j * c' k =
            ∑ k : Fin (i.1 + 1), c k * UM ⟨k.1, by omega⟩ ⟨j.1, by omega⟩ := by
          rw [← Finset.sum_filter_of_ne (p := fun k : Fin n ↦ k ≤ i)
            (fun k _ hne ↦ by by_contra h; exact hne (by simp [c', h]))]
          refine Finset.sum_bij (fun k hk ↦ ⟨k.1, Nat.lt_succ_of_le (Finset.mem_filter.mp hk).2⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun k₁ _ k₂ _ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h))
            (fun k _ ↦ ⟨⟨k.1, by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp k.2⟩, Fin.ext rfl⟩)
            (fun k hk ↦ by
              have hle : k ≤ i := (Finset.mem_filter.mp hk).2
              simp only [c', hle, ↓reduceDIte]
              exact mul_comm _ _)
        rw [hsum_eq, hfj]
      · refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hk : k ≤ i
        · by_cases hkj : k.1 < j.1
          · rw [hU k j (by omega) hkj, zero_mul]
          · have hki : k = i := Fin.ext (by omega)
            have hji : j = i := Fin.ext (by omega)
            rw [hki, hji, hzero, zero_mul]
        · simp [c', hk]
    have hUinv : (UM * ((U⁻¹ : GLn) : Matrix (Fin n) (Fin n) F))ᵀ = 1 := by
      rw [Units.mul_inv U, Matrix.transpose_one]
    rw [Matrix.transpose_mul] at hUinv
    have h1 := congrArg (((U⁻¹ : GLn) : Matrix (Fin n) (Fin n) F)ᵀ *ᵥ ·) hmul0
    rw [Matrix.mulVec_mulVec, hUinv, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    exact hc'_ne h1
  have hclaim (X : GLn) :
      (Fintype.card (LowerTriData F n) : ℂ)⁻¹ *
        ∑ d : LowerTriData F n,
          matChar ((X : Matrix (Fin n) (Fin n) F) * lowerTriMat d) (rankNormalForm F n n r) =
      if isNice (X : Matrix (Fin n) (Fin n) F) then (-1 : ℂ) ^ r / ((q : ℂ) - 1) ^ r else 0 := by
    set XM : Matrix (Fin n) (Fin n) F := (X : Matrix (Fin n) (Fin n) F)
    have hinner_eq (d : LowerTriData F n) :
        matInner (XM * lowerTriMat d) (rankNormalForm F n n r) =
        (∑ i : Fin n, if i.1 < r then XM i i * (d.1 i : F) else 0) +
        (∑ p : {p : Fin n × Fin n // p.2.1 < p.1.1},
          if p.1.2.1 < r then XM p.1.2 p.1.1 * d.2 p else 0) := by
      have hdiag :
          matInner (XM * lowerTriMat d) (rankNormalForm F n n r) =
          ∑ i : Fin n, if i.1 < r then (XM * lowerTriMat d) i i else 0 := by
        simp only [matInner_eq_sum, rankNormalForm_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single i]
        · by_cases hi : i.1 < r <;> simp [hi]
        · intro j _ hji
          have hne : i.1 ≠ j.1 := fun h ↦ hji (Fin.ext h).symm
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hdiag]
      have hexp (i : Fin n) :
          (if i.1 < r then (XM * lowerTriMat d) i i else 0) =
          (if i.1 < r then XM i i * (d.1 i : F) else 0) +
          ∑ j : Fin n, if h : i.1 < j.1 then
            (if i.1 < r then XM i j * d.2 ⟨(j, i), h⟩ else 0)
          else 0 := by
        by_cases hi : i.1 < r
        · simp only [hi, ↓reduceIte, Matrix.mul_apply]
          have hsplit :
              ∑ j : Fin n, XM i j * lowerTriMat d j i =
              XM i i * lowerTriMat d i i +
              ∑ j ∈ Finset.univ.erase i, XM i j * lowerTriMat d j i :=
            (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
          rw [hsplit]
          have hdiag_i : lowerTriMat d i i = (d.1 i : F) := by simp [lowerTriMat]
          rw [hdiag_i]
          congr 1
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
          simp only [lt_self_iff_false, ↓reduceDIte, add_zero]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          by_cases hlt : i < j
          · simp [lowerTriMat, hlt]
          · simp [lowerTriMat, hlt, hji]
        · simp [hi]
      simp_rw [hexp, Finset.sum_add_distrib]
      congr 1
      rw [← Fintype.sum_prod_type']
      rw [← Finset.sum_filter_of_ne (p := fun p : Fin n × Fin n ↦ p.1.1 < p.2.1)
        (fun p _ hne ↦ by by_contra h; exact hne (dite_eq_right h))]
      refine Finset.sum_bij (fun p hp ↦ ⟨(p.2, p.1), (Finset.mem_filter.mp hp).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun p₁ _ p₂ _ h ↦ by
          have := congrArg Subtype.val h
          rcases Prod.mk.inj this with ⟨h2, h1⟩
          exact Prod.ext h1 h2)
        (fun q _ ↦ ⟨(q.1.2, q.1.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩, by
          apply Subtype.ext; rfl⟩)
        (fun p hp ↦ by
          have hlt : p.1.1 < p.2.1 := (Finset.mem_filter.mp hp).2
          simp [hlt])
    have hfactor :
        ∑ d : LowerTriData F n,
          matChar (XM * lowerTriMat d) (rankNormalForm F n n r) =
        (∏ i : Fin n, ∑ u : Fˣ, ffAddChar F (if i.1 < r then XM i i * (u : F) else 0)) *
        (∏ p : {p : Fin n × Fin n // p.2.1 < p.1.1},
          ∑ a : F, ffAddChar F (if p.1.2.1 < r then XM p.1.2 p.1.1 * a else 0)) := by
      have hterm (d : LowerTriData F n) :
          matChar (XM * lowerTriMat d) (rankNormalForm F n n r) =
          (∏ i : Fin n, ffAddChar F (if i.1 < r then XM i i * (d.1 i : F) else 0)) *
          (∏ p : {p : Fin n × Fin n // p.2.1 < p.1.1},
            ffAddChar F (if p.1.2.1 < r then XM p.1.2 p.1.1 * d.2 p else 0)) := by
        rw [matChar_eq_ffAddChar, hinner_eq, ffAddChar_add, ffAddChar_sum, ffAddChar_sum]
      simp_rw [hterm]
      rw [Fintype.sum_prod_type]
      dsimp only
      rw [← Finset.sum_mul_sum, Fintype.prod_sum, Fintype.prod_sum]
    have hcard_LT :
        (Fintype.card (LowerTriData F n) : ℂ) =
        (((q : ℂ) - 1) ^ n) * (q : ℂ) ^ (Fintype.card {p : Fin n × Fin n // p.2.1 < p.1.1}) := by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_units]
      push_cast
      have hq1' : (1 : ℕ) ≤ q := by omega
      rw [Nat.cast_sub hq1', Nat.cast_one]
    rw [hfactor, hcard_LT]
    by_cases hnice : isNice XM
    · simp only [hnice, ↓reduceIte]
      have hsub_prod :
          (∏ p : {p : Fin n × Fin n // p.2.1 < p.1.1},
            ∑ a : F, ffAddChar F (if p.1.2.1 < r then XM p.1.2 p.1.1 * a else 0)) =
          (q : ℂ) ^ (Fintype.card {p : Fin n × Fin n // p.2.1 < p.1.1}) := by
        have h1 (p : {p : Fin n × Fin n // p.2.1 < p.1.1}) :
            ∑ a : F, ffAddChar F (if p.1.2.1 < r then XM p.1.2 p.1.1 * a else 0) = (q : ℂ) := by
          by_cases hpr : p.1.2.1 < r
          · simp only [hpr, ↓reduceIte, hnice p.1.2 p.1.1 hpr p.2, zero_mul, ffAddChar_zero,
              Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
            rfl
          · simp only [hpr, ↓reduceIte, ffAddChar_zero, Finset.sum_const, Finset.card_univ,
              nsmul_eq_mul, mul_one]
            rfl
        simp_rw [h1, Finset.prod_const, Finset.card_univ]
      have hdiag_ne (i : Fin n) (hi : i.1 < r) : XM i i ≠ 0 := hnice_diag_ne X hnice i hi
      have hdiag_prod :
          (∏ i : Fin n, ∑ u : Fˣ, ffAddChar F (if i.1 < r then XM i i * (u : F) else 0)) =
          (-1 : ℂ) ^ r * ((q : ℂ) - 1) ^ (n - r) := by
        have hterm (i : Fin n) :
            (∑ u : Fˣ, ffAddChar F (if i.1 < r then XM i i * (u : F) else 0)) =
            if i.1 < r then (-1 : ℂ) else ((q : ℂ) - 1) := by
          by_cases hi : i.1 < r
          · simp only [hi, ↓reduceIte]
            have htot := sum_ffAddChar_mul (XM i i)
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (hdiag_ne i hi))] at htot
            have hsplit : ∑ x : F, ffAddChar F (XM i i * x) =
                ffAddChar F (XM i i * 0) + ∑ u : Fˣ, ffAddChar F (XM i i * (u : F)) := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))]
              congr 1
              refine (Finset.sum_bij (fun (u : Fˣ) _ ↦ (u : F)) (fun u _ ↦ ?_)
                (fun (_ : Fˣ) _ (_ : Fˣ) _ h ↦ Units.ext h) (fun x hx ↦ ?_) (fun _ _ ↦ rfl)).symm
              · exact Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩
              · exact ⟨Units.mk0 x (Finset.mem_erase.mp hx).1, Finset.mem_univ _, rfl⟩
            rw [hsplit, mul_zero, ffAddChar_zero] at htot
            linear_combination htot
          · simp only [hi, ↓reduceIte, ffAddChar_zero, Finset.sum_const, Finset.card_univ,
              nsmul_eq_mul, mul_one, Fintype.card_units]
            have hq1' : (1 : ℕ) ≤ q := by omega
            rw [Nat.cast_sub hq1', Nat.cast_one]
        simp_rw [hterm]
        have hsplit : (Finset.univ : Finset (Fin n)) =
            (Finset.univ.filter fun i : Fin n ↦ i.1 < r) ∪
            (Finset.univ.filter fun i : Fin n ↦ ¬(i.1 < r)) := by
          ext i
          simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
          exact em _
        have hdisj : Disjoint (Finset.univ.filter fun i : Fin n ↦ i.1 < r)
            (Finset.univ.filter fun i : Fin n ↦ ¬(i.1 < r)) := by
          rw [Finset.disjoint_left]; intro i h1 h2
          exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
        rw [hsplit, Finset.prod_union hdisj]
        have hp1 : (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < r),
            if i.1 < r then (-1 : ℂ) else (q : ℂ) - 1) = (-1 : ℂ) ^ r := by
          rw [Finset.prod_congr rfl fun i hi ↦ ite_eq_left_iff.mpr
              (fun h ↦ absurd (Finset.mem_filter.mp hi).2 h), Finset.prod_const]
          congr 1
          have hbij : (Finset.univ.filter fun i : Fin n ↦ i.1 < r).card =
              (Finset.univ : Finset (Fin r)).card :=
            Finset.card_bij (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
              (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ _ _ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h))
              (fun j _ ↦ ⟨Fin.castLE hr j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩,
                Fin.ext rfl⟩)
          simpa using hbij
        have hp2 : (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬(i.1 < r)),
            if i.1 < r then (-1 : ℂ) else (q : ℂ) - 1) = ((q : ℂ) - 1) ^ (n - r) := by
          rw [Finset.prod_congr rfl fun i hi ↦ ite_eq_right_iff.mpr
              (fun h ↦ absurd h (Finset.mem_filter.mp hi).2), Finset.prod_const]
          congr 1
          have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
            (fun i : Fin n ↦ i.1 < r)
          have hcard1 : (Finset.univ.filter fun i : Fin n ↦ i.1 < r).card = r := by
            have hbij : (Finset.univ.filter fun i : Fin n ↦ i.1 < r).card =
                (Finset.univ : Finset (Fin r)).card :=
              Finset.card_bij (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
                (fun _ _ ↦ Finset.mem_univ _)
                (fun _ _ _ _ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h))
                (fun j _ ↦ ⟨Fin.castLE hr j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩,
                  Fin.ext rfl⟩)
            simpa using hbij
          simp only [Finset.card_univ, Fintype.card_fin] at htot
          omega
        rw [hp1, hp2]
      rw [hdiag_prod, hsub_prod]
      have hqm1_ne : ((q : ℂ) - 1) ≠ 0 := by
        have : (1 : ℝ) < (q : ℝ) := hqR
        intro h; have := congrArg Complex.re h; simp at this; linarith
      have hq_ne : (q : ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
      have hpow_n : ((q : ℂ) - 1) ^ n = ((q : ℂ) - 1) ^ r * ((q : ℂ) - 1) ^ (n - r) := by
        rw [← pow_add, Nat.add_sub_cancel' hr]
      rw [hpow_n]
      field_simp [hqm1_ne, hq_ne]
    · simp only [hnice, ↓reduceIte]
      simp only [isNice, not_forall] at hnice
      obtain ⟨i, j, hi, hij, hne⟩ := hnice
      have hzero :
          (∏ p : {p : Fin n × Fin n // p.2.1 < p.1.1},
            ∑ a : F, ffAddChar F (if p.1.2.1 < r then XM p.1.2 p.1.1 * a else 0)) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ ⟨(j, i), hij⟩) ?_
        simp only [hi, ↓reduceIte, sum_ffAddChar_mul, hne]
      rw [hzero, mul_zero, mul_zero]
  have hcount_nice :
      (#{X : GLn | isNice (X : Matrix (Fin n) (Fin n) F)} : ℝ) / (Fintype.card GLn : ℝ) =
      ((q : ℝ) ^ (r.choose 2) * ((q : ℝ) - 1) ^ r) /
        ∏ i ∈ Finset.range r, ((q : ℝ) ^ n - (q : ℝ) ^ i) := by
    let eRow : Fin r ⊕ Fin (n - r) ≃ Fin n :=
      finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hr))
    have heRow_inl (i : Fin r) : eRow (Sum.inl i) = Fin.castLE hr i :=
      Fin.ext (by simp [eRow, finSumFinEquiv])
    let splitRows : Matrix (Fin n) (Fin n) F ≃
        Matrix (Fin r) (Fin n) F × Matrix (Fin (n - r)) (Fin n) F :=
      { toFun := fun M ↦ (M.submatrix (eRow ∘ Sum.inl) id, M.submatrix (eRow ∘ Sum.inr) id)
        invFun := fun P ↦ Matrix.of fun i j ↦
          match eRow.symm i with | Sum.inl a => P.1 a j | Sum.inr b => P.2 b j
        left_inv := fun M ↦ by
          ext i j; simp only [Matrix.of_apply]
          cases h : eRow.symm i with
          | inl a =>
            have ha : eRow (Sum.inl a) = i := by rw [← h, Equiv.apply_symm_apply]
            simp [ha]
          | inr b =>
            have hb : eRow (Sum.inr b) = i := by rw [← h, Equiv.apply_symm_apply]
            simp [hb]
        right_inv := fun P ↦ by apply Prod.ext <;> ext i j <;> simp }
    let isNiceTop (T : Matrix (Fin r) (Fin n) F) : Prop :=
      (∀ i : Fin r, T i (Fin.castLE hr i) ≠ 0) ∧
      (∀ (i : Fin r) (j : Fin n), i.1 < j.1 → T i j = 0)
    have hniceTop_rank (T : Matrix (Fin r) (Fin n) F) (hT : isNiceTop T) : T.rank = r := by
      let S : Matrix (Fin r) (Fin r) F := T.submatrix id (Fin.castLE hr)
      have hdet : S.det ≠ 0 := by
        rw [Matrix.det_of_isLowerTriangular S (fun i j hij ↦ hT.2 i (Fin.castLE hr j) hij)]
        exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hT.1 i
      have hSunit : IsUnit S := (Matrix.isUnit_iff_isUnit_det S).mpr (isUnit_iff_ne_zero.mpr hdet)
      have hSrank : S.rank = r := (glEquivRankFinset F r hSunit.unit).2
      have hle : S.rank ≤ T.rank := by
        change finrank F (LinearMap.range S.mulVecLin) ≤ finrank F (LinearMap.range T.mulVecLin)
        refine Submodule.finrank_mono ?_
        rintro v ⟨w, rfl⟩
        refine ⟨fun j : Fin n ↦ if h : j.1 < r then w ⟨j.1, h⟩ else 0, ?_⟩
        ext i
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, S, Matrix.submatrix_apply,
          id_eq]
        rw [← Finset.sum_filter_of_ne (p := fun j : Fin n ↦ j.1 < r)
          (fun j _ hne ↦ by by_contra h; exact hne (by simp [h]))]
        refine Finset.sum_bij (fun j hj ↦ ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h))
          (fun j _ ↦ ⟨Fin.castLE hr j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩,
            Fin.ext rfl⟩)
          (fun j hj ↦ by
            have hlt : j.1 < r := (Finset.mem_filter.mp hj).2
            rw [dite_eq_left hlt]
            rfl)
      have hge : T.rank ≤ r := by
        simpa [Matrix.rank, finrank_fin_fun] using
          Submodule.finrank_le (LinearMap.range T.mulVecLin)
      omega
    have hcount_top :
        #{T : Matrix (Fin r) (Fin n) F | isNiceTop T} = q ^ (r.choose 2) * (q - 1) ^ r := by
      let Param := (Fin r → Fˣ) × ({p : Fin r × Fin r // p.2.1 < p.1.1} → F)
      let eTop : {T : Matrix (Fin r) (Fin n) F // isNiceTop T} ≃ Param :=
        { toFun := fun T ↦
            (fun i ↦ Units.mk0 (T.1 i (Fin.castLE hr i)) (T.2.1 i),
             fun p ↦ T.1 p.1.1 (Fin.castLE hr p.1.2))
          invFun := fun P ↦
            ⟨Matrix.of fun i j ↦
              if hlt : j.1 < i.1 then P.2 ⟨(i, ⟨j.1, by omega⟩), hlt⟩
              else if j.1 = i.1 then (P.1 i : F)
              else 0,
             ⟨fun i ↦ by simp, fun i j hij ↦ by
                have h1 : ¬(j.1 < i.1) := by omega
                have h2 : j.1 ≠ i.1 := by omega
                simp [h1, h2]⟩⟩
          left_inv := fun T ↦ by
            apply Subtype.ext; ext i j
            simp only [Matrix.of_apply]
            split_ifs with h1 h2
            · have : Fin.castLE hr ⟨j.1, by omega⟩ = j := Fin.ext rfl
              rw [this]
            · have : j = Fin.castLE hr i := Fin.ext h2
              rw [this]; rfl
            · exact (T.2.2 i j (by omega)).symm
          right_inv := fun P ↦ by
            apply Prod.ext
            · ext i; simp
            · ext ⟨⟨i, j⟩, hij⟩; simp [hij] }
      rw [← Fintype.card_subtype, Fintype.card_congr eTop, Fintype.card_prod, Fintype.card_fun,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_units, mul_comm]
      congr 1
      have hcard_sub : Fintype.card {p : Fin r × Fin r // p.2.1 < p.1.1} = r.choose 2 := by
        rw [Fintype.card_subtype]
        have hbij : (Finset.univ.filter fun p : Fin r × Fin r ↦ p.2.1 < p.1.1).card =
            (Finset.powersetCard 2 (Finset.univ : Finset (Fin r))).card := by
          refine Finset.card_bij (fun p _ ↦ {p.1, p.2}) (fun p hp ↦ ?_)
            (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun s hs ↦ ?_)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
            rw [Finset.mem_powersetCard]
            refine ⟨Finset.subset_univ _, Finset.card_pair (Fin.ne_of_gt hp)⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
            have hm1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin r)) := by rw [← heq]; simp
            have hm2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin r)) := by rw [← heq]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
            rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
            · rw [h1, h2] at hp₁; exact absurd hp₁ (lt_irrefl _)
            · exact Prod.ext h1 h2
            · rw [h1, h2] at hp₁; exact absurd (lt_trans hp₁ hp₂) (lt_irrefl _)
            · rw [h1, h2] at hp₁; exact absurd hp₁ (lt_irrefl _)
          · rw [Finset.mem_powersetCard] at hs
            obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs.2
            rcases lt_or_gt_of_ne hab with hlt | hgt
            · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, Finset.pair_comm b a⟩
            · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, rfl⟩
        rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      rw [hcard_sub]
    have hcount_gl_nice :
        #{X : GLn | isNice (X : Matrix (Fin n) (Fin n) F)} =
        (q ^ (r.choose 2) * (q - 1) ^ r) *
          (q ^ (r * (n - r)) *
            (Matrix.rankFinset (Fin (n - r)) (Fin (n - r)) F (n - r)).card) := by
      have hstep0 :
          #{X : GLn | isNice (X : Matrix (Fin n) (Fin n) F)} =
          #{P : Matrix (Fin r) (Fin n) F × Matrix (Fin (n - r)) (Fin n) F |
              isNiceTop P.1 ∧ (concatCols P.1ᵀ P.2ᵀ).rank = n} := by
        have hrank_fromCols (P : Matrix (Fin r) (Fin n) F × Matrix (Fin (n - r)) (Fin n) F) :
            (splitRows.symm P).rank = (concatCols P.1ᵀ P.2ᵀ).rank := by
          have hT : (splitRows.symm P)ᵀ =
              (concatCols P.1ᵀ P.2ᵀ).submatrix id eRow.symm := by
            ext j i
            simp only [Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, splitRows,
              Equiv.coe_fn_symm_mk, Matrix.of_apply]
            cases eRow.symm i <;> simp [concatCols_apply_inl, concatCols_apply_inr]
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
        refine Finset.card_bij (fun U _ ↦ splitRows (U : Matrix (Fin n) (Fin n) F))
          (fun U hU ↦ ?_)
          (fun U₁ _ U₂ _ h ↦ Units.ext (splitRows.injective h))
          (fun P hP ↦ ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU ⊢
          have hrank : (U : Matrix (Fin n) (Fin n) F).rank = n := (glEquivRankFinset F n U).2
          rw [← splitRows.symm_apply_apply (U : Matrix (Fin n) (Fin n) F), hrank_fromCols] at hrank
          refine ⟨⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩, hrank⟩
          · have h0 : (splitRows (U : Matrix (Fin n) (Fin n) F)).1 i (Fin.castLE hr i) =
                (U : Matrix (Fin n) (Fin n) F) (Fin.castLE hr i) (Fin.castLE hr i) := by
              simp [splitRows, heRow_inl]
            rw [h0]
            exact hnice_diag_ne U hU (Fin.castLE hr i) i.2
          · have h0 : (splitRows (U : Matrix (Fin n) (Fin n) F)).1 i j =
                (U : Matrix (Fin n) (Fin n) F) (Fin.castLE hr i) j := by
              simp [splitRows, heRow_inl]
            rw [h0]
            exact hU (Fin.castLE hr i) j i.2 hij
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP
          have hrankM : (splitRows.symm P).rank = n := (hrank_fromCols P).trans hP.2
          refine ⟨(glEquivRankFinset F n).symm ⟨splitRows.symm P, hrankM⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · intro i j hi hij
            have hcoe : (((glEquivRankFinset F n).symm ⟨splitRows.symm P, hrankM⟩ : GLn) :
                Matrix (Fin n) (Fin n) F) = splitRows.symm P := rfl
            rw [hcoe]
            have hi' : eRow (Sum.inl ⟨i.1, hi⟩) = i := Fin.ext (by simp [eRow, finSumFinEquiv])
            rw [← hi']
            simp only [splitRows, Equiv.coe_fn_symm_mk, Matrix.of_apply, Equiv.symm_apply_apply]
            exact hP.1.2 ⟨i.1, hi⟩ j hij
          · exact splitRows.apply_symm_apply P
      rw [hstep0]
      let STop := Finset.univ.filter fun T : Matrix (Fin r) (Fin n) F ↦ isNiceTop T
      have hfib := Finset.card_eq_sum_card_fiberwise
        (s := Finset.univ.filter fun P : Matrix (Fin r) (Fin n) F × Matrix (Fin (n - r)) (Fin n) F ↦
          isNiceTop P.1 ∧ (concatCols P.1ᵀ P.2ᵀ).rank = n)
        (t := STop) (f := Prod.fst) (fun P hP ↦ by
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, STop] at hP ⊢
          exact hP.1)
      rw [hfib]
      have hper (T : Matrix (Fin r) (Fin n) F) (hT : T ∈ STop) :
          #{P ∈ Finset.univ.filter
              (fun P : Matrix (Fin r) (Fin n) F × Matrix (Fin (n - r)) (Fin n) F ↦
                isNiceTop P.1 ∧ (concatCols P.1ᵀ P.2ᵀ).rank = n) | P.1 = T} =
          q ^ (r * (n - r)) *
            (Matrix.rankFinset (Fin (n - r)) (Fin (n - r)) F (n - r)).card := by
        simp only [STop, Finset.mem_filter, Finset.mem_univ, true_and] at hT
        have hbij :
            #{P ∈ Finset.univ.filter
                (fun P : Matrix (Fin r) (Fin n) F × Matrix (Fin (n - r)) (Fin n) F ↦
                  isNiceTop P.1 ∧ (concatCols P.1ᵀ P.2ᵀ).rank = n) | P.1 = T} =
            #{B : Matrix (Fin n) (Fin (n - r)) F | (concatCols Tᵀ B).rank = n} := by
          refine Finset.card_bij (fun P _ ↦ P.2ᵀ) (fun P hP ↦ ?_)
            (fun P₁ hP₁ P₂ hP₂ h ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP₁ hP₂
              exact Prod.ext (hP₁.2.trans hP₂.2.symm) (Matrix.transpose_injective h))
            (fun B hB ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB
              exact ⟨(T, Bᵀ), by simp [hT, hB], Matrix.transpose_transpose B⟩)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
          rw [← hP.2]; exact hP.1.2
        rw [hbij]
        exact card_extend_quadrant Tᵀ (by rw [Matrix.rank_transpose, hniceTop_rank T hT])
      rw [Finset.sum_congr rfl hper, Finset.sum_const, smul_eq_mul, hcount_top]
    rw [hcount_gl_nice, card_GL_eq_prod]
    have htail :
        ((q : ℝ) ^ (r * (n - r)) *
          ((Matrix.rankFinset (Fin (n - r)) (Fin (n - r)) F (n - r)).card : ℝ)) =
        ∏ i ∈ Finset.Ico r n, ((q : ℝ) ^ n - (q : ℝ) ^ i) := by
      rw [card_rankFinset_eq_qBinom_mul F (n := n - r) (m := n - r) (r := n - r) (by omega),
        qBinom_self hqR (Nat.cast_nonneg _), one_mul]
      have hpow : (q : ℝ) ^ (r * (n - r)) = ∏ _i ∈ Finset.range (n - r), (q : ℝ) ^ r := by
        rw [Finset.prod_const, Finset.card_range, ← pow_mul]
      rw [hpow, ← Finset.prod_mul_distrib]
      refine Finset.prod_bij (fun i _ ↦ r + i) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ by omega)
        (fun j hj ↦ ?_) (fun i _ ↦ ?_)
      · rw [Finset.mem_range] at hi; rw [Finset.mem_Ico]; omega
      · rw [Finset.mem_Ico] at hj
        exact ⟨j - r, Finset.mem_range.mpr (by omega), by omega⟩
      · rw [mul_sub, ← pow_add, ← pow_add, Nat.add_sub_cancel' hr]
    have hprod_split :
        ∏ i ∈ Finset.range n, ((q : ℝ) ^ n - (q : ℝ) ^ i) =
          (∏ i ∈ Finset.range r, ((q : ℝ) ^ n - (q : ℝ) ^ i)) *
            ∏ i ∈ Finset.Ico r n, ((q : ℝ) ^ n - (q : ℝ) ^ i) := by
      have hun : Finset.range n = Finset.range r ∪ Finset.Ico r n := by
        ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range r) (Finset.Ico r n) := by
        rw [Finset.disjoint_left]; intro i hi hj
        simp only [Finset.mem_range, Finset.mem_Ico] at hi hj; omega
      rw [hun, Finset.prod_union hdisj]
    have hden_pos : 0 < ∏ i ∈ Finset.range r, ((q : ℝ) ^ n - (q : ℝ) ^ i) :=
      Finset.prod_pos fun i hi ↦ sub_pos.mpr (pow_lt_pow_right₀ hqR
        (lt_of_lt_of_le (Finset.mem_range.mp hi) hr))
    have htail_pos : 0 < ∏ i ∈ Finset.Ico r n, ((q : ℝ) ^ n - (q : ℝ) ^ i) :=
      Finset.prod_pos fun i hi ↦ sub_pos.mpr (pow_lt_pow_right₀ hqR (Finset.mem_Ico.mp hi).2)
    have hq1' : (1 : ℕ) ≤ q := by omega
    push_cast
    rw [Nat.cast_sub hq1', Nat.cast_one, hprod_split, ← htail]
    have htail_ne : (q : ℝ) ^ (r * (n - r)) *
        ((Matrix.rankFinset (Fin (n - r)) (Fin (n - r)) F (n - r)).card : ℝ) ≠ 0 :=
      htail.symm ▸ htail_pos.ne'
    have hcard_ne : ((Matrix.rankFinset (Fin (n - r)) (Fin (n - r)) F (n - r)).card : ℝ) ≠ 0 :=
      right_ne_zero_of_mul htail_ne
    have hqpow_ne : (q : ℝ) ^ (r * (n - r)) ≠ 0 := left_ne_zero_of_mul htail_ne
    field_simp [hden_pos.ne', hcard_ne, hqpow_ne]
  rw [havg_XL, mul_inv, mul_assoc, Finset.mul_sum]
  simp_rw [hclaim]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hcount_C :
      ((#{X : GLn | isNice (X : Matrix (Fin n) (Fin n) F)} : ℂ) / (Fintype.card GLn : ℂ)) =
      ((q : ℂ) ^ (r.choose 2) * ((q : ℂ) - 1) ^ r) /
        ∏ i ∈ Finset.range r, ((q : ℂ) ^ n - (q : ℂ) ^ i) := by
    have h := congrArg (Complex.ofReal) hcount_nice
    simpa [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_prod,
      Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_one] using h
  have hqm1_ne : ((q : ℂ) - 1) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hden_ne : (∏ i ∈ Finset.range r, ((q : ℂ) ^ n - (q : ℂ) ^ i)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i hi ↦ ?_
    intro h
    have hre := congrArg Complex.re h
    simp only [Complex.sub_re, ← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.ofReal_re,
      Complex.zero_re] at hre
    have hlt : (q : ℝ) ^ i < (q : ℝ) ^ n :=
      pow_lt_pow_right₀ hqR (lt_of_lt_of_le (Finset.mem_range.mp hi) hr)
    linarith
  calc (Fintype.card GLn : ℂ)⁻¹ *
        ((#{X : GLn | isNice (X : Matrix (Fin n) (Fin n) F)} : ℂ) *
          ((-1 : ℂ) ^ r / ((q : ℂ) - 1) ^ r))
      = ((#{X : GLn | isNice (X : Matrix (Fin n) (Fin n) F)} : ℂ) / (Fintype.card GLn : ℂ)) *
          ((-1 : ℂ) ^ r / ((q : ℂ) - 1) ^ r) := by ring
    _ = (((q : ℂ) ^ (r.choose 2) * ((q : ℂ) - 1) ^ r) /
          ∏ i ∈ Finset.range r, ((q : ℂ) ^ n - (q : ℂ) ^ i)) *
          ((-1 : ℂ) ^ r / ((q : ℂ) - 1) ^ r) := by rw [hcount_C]
    _ = (-1 : ℂ) ^ r * (q : ℂ) ^ (r.choose 2) /
          ∏ i ∈ Finset.range r, ((q : ℂ) ^ n - (q : ℂ) ^ i) := by
        field_simp [hqm1_ne, hden_ne]

/-- **Quadrant decomposition of `Γ_n(s, t)`** (`lem:gammaprop` (3), `ff-rank.tex:2807`):
`Γ_n(s, t) = ∑_{r=0}^n P_n(s, t, r) * Γ_n(n, r)`. -/
theorem gammaMat_eq_sum_quadrantRankProb (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {n s t : ℕ} (hs : s ≤ n) (ht : t ≤ n) :
    gammaMat F n s t =
      ∑ r ∈ Finset.range (n + 1), (quadrantRankProb F n s t r : ℂ) * gammaMat F n n r := by
  classical
  set GLn := Matrix.GeneralLinearGroup (Fin n) F
  have hGL_ne : (Fintype.card GLn : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have htr_gl (U : GLn) : ∃ U' : GLn, (U' : Matrix (Fin n) (Fin n) F) =
      (U : Matrix (Fin n) (Fin n) F)ᵀ := by
    refine ⟨⟨(U : Matrix (Fin n) (Fin n) F)ᵀ,
      ((U⁻¹ : GLn) : Matrix (Fin n) (Fin n) F)ᵀ, ?_, ?_⟩, rfl⟩
    · rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
    · rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
  let trEquiv : GLn ≃ GLn :=
    { toFun := fun U ↦ (htr_gl U).choose
      invFun := fun U ↦ (htr_gl U).choose
      left_inv := fun U ↦ by
        apply Units.ext
        rw [(htr_gl _).choose_spec, (htr_gl U).choose_spec, Matrix.transpose_transpose]
      right_inv := fun U ↦ by
        apply Units.ext
        rw [(htr_gl _).choose_spec, (htr_gl U).choose_spec, Matrix.transpose_transpose] }
  have htr_val (U : GLn) : ((trEquiv U : GLn) : Matrix (Fin n) (Fin n) F) =
      (U : Matrix (Fin n) (Fin n) F)ᵀ := (htr_gl U).choose_spec
  have h4 :
      gammaMat F n s t =
      ((Fintype.card GLn : ℂ) ^ 4)⁻¹ *
        ∑ X : GLn, ∑ Y : GLn, ∑ Z : GLn, ∑ W : GLn,
          matChar ((X : Matrix (Fin n) (Fin n) F) * rankNormalForm F n n s *
              (Y : Matrix (Fin n) (Fin n) F))
            ((Z : Matrix (Fin n) (Fin n) F) * rankNormalForm F n n t *
              (W : Matrix (Fin n) (Fin n) F)) := by
    unfold gammaMat
    rw [mul_inv, mul_assoc, Finset.mul_sum]
    have hB (A : Matrix (Fin n) (Fin n) F) :
        ((Matrix.rankFinset (Fin n) (Fin n) F t).card : ℂ)⁻¹ *
          ∑ B ∈ Matrix.rankFinset (Fin n) (Fin n) F t, matChar A B =
        ((Fintype.card GLn : ℂ) ^ 2)⁻¹ *
          ∑ Z : GLn, ∑ W : GLn,
            matChar A ((Z : Matrix (Fin n) (Fin n) F) * rankNormalForm F n n t *
              (W : Matrix (Fin n) (Fin n) F)) := by
      simpa [Complex.real_smul] using
        (avg_GL_mul_rank (F := F) (E := ℂ) (rank_rankNormalForm F ht) (fun B ↦ matChar A B)).symm
    simp_rw [hB, ← Finset.mul_sum]
    have hA := avg_GL_mul_rank (F := F) (E := ℂ) (rank_rankNormalForm F hs)
      (fun A ↦ ∑ Z : GLn, ∑ W : GLn,
        matChar A ((Z : Matrix (Fin n) (Fin n) F) * rankNormalForm F n n t *
          (W : Matrix (Fin n) (Fin n) F)))
    simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow,
      Complex.ofReal_natCast] at hA
    rw [mul_left_comm, ← hA]
    dsimp only [GLn]
    ring
  have h5 :
      gammaMat F n s t =
      ((Fintype.card GLn : ℂ) ^ 4)⁻¹ *
        ∑ U : GLn, ∑ Z₁ : GLn, ∑ X : GLn, ∑ Z₂ : GLn,
          matChar ((X : Matrix (Fin n) (Fin n) F) *
              (rankNormalForm F n n s * (U : Matrix (Fin n) (Fin n) F) * rankNormalForm F n n t) *
              (Z₂ : Matrix (Fin n) (Fin n) F))
            (Z₁ : Matrix (Fin n) (Fin n) F) := by
    rw [h4]
    refine congrArg (((Fintype.card GLn : ℂ) ^ 4)⁻¹ * ·) ?_
    have hsplitZ (X Y W : GLn) :
        ∑ Z : GLn,
          matChar ((X : Matrix (Fin n) (Fin n) F) * rankNormalForm F n n s *
              (Y : Matrix (Fin n) (Fin n) F))
            ((Z : Matrix (Fin n) (Fin n) F) * rankNormalForm F n n t *
              (W : Matrix (Fin n) (Fin n) F)) =
        (Fintype.card GLn : ℂ)⁻¹ *
          ∑ Z₂ : GLn, ∑ Z₁ : GLn,
            matChar ((X : Matrix (Fin n) (Fin n) F) *
                (rankNormalForm F n n s *
                  ((Y * trEquiv W : GLn) : Matrix (Fin n) (Fin n) F) *
                  rankNormalForm F n n t) *
                ((trEquiv Z₂ : GLn) : Matrix (Fin n) (Fin n) F))
              (Z₁ : Matrix (Fin n) (Fin n) F) := by
      have hconst (Z₂ : GLn) :
          ∑ Z₁ : GLn,
            matChar ((X : Matrix (Fin n) (Fin n) F) * rankNormalForm F n n s *
                (Y : Matrix (Fin n) (Fin n) F))
              (((Z₁ * Z₂ : GLn) : Matrix (Fin n) (Fin n) F) * rankNormalForm F n n t *
                (W : Matrix (Fin n) (Fin n) F)) =
          ∑ Z : GLn,
            matChar ((X : Matrix (Fin n) (Fin n) F) * rankNormalForm F n n s *
                (Y : Matrix (Fin n) (Fin n) F))
              ((Z : Matrix (Fin n) (Fin n) F) * rankNormalForm F n n t *
                (W : Matrix (Fin n) (Fin n) F)) :=
        sum_GL_mul_right Z₂ (fun Z ↦
          matChar ((X : Matrix (Fin n) (Fin n) F) * rankNormalForm F n n s *
              (Y : Matrix (Fin n) (Fin n) F))
            ((Z : Matrix (Fin n) (Fin n) F) * rankNormalForm F n n t *
              (W : Matrix (Fin n) (Fin n) F)))
      have hre (Z₁ Z₂ : GLn) :
          matChar ((X : Matrix (Fin n) (Fin n) F) * rankNormalForm F n n s *
              (Y : Matrix (Fin n) (Fin n) F))
            (((Z₁ * Z₂ : GLn) : Matrix (Fin n) (Fin n) F) * rankNormalForm F n n t *
              (W : Matrix (Fin n) (Fin n) F)) =
          matChar ((X : Matrix (Fin n) (Fin n) F) *
              (rankNormalForm F n n s *
                ((Y * trEquiv W : GLn) : Matrix (Fin n) (Fin n) F) *
                rankNormalForm F n n t) *
              ((trEquiv Z₂ : GLn) : Matrix (Fin n) (Fin n) F))
            (Z₁ : Matrix (Fin n) (Fin n) F) := by
        rw [matChar_eq_ffAddChar, matChar_eq_ffAddChar]
        refine congrArg (ffAddChar F) ?_
        have h1 :
            matInner ((X : Matrix (Fin n) (Fin n) F) * rankNormalForm F n n s *
                (Y : Matrix (Fin n) (Fin n) F))
              ((Z₁ : Matrix (Fin n) (Fin n) F) *
                ((Z₂ : Matrix (Fin n) (Fin n) F) * rankNormalForm F n n t *
                  (W : Matrix (Fin n) (Fin n) F))) =
            matInner ((X : Matrix (Fin n) (Fin n) F) * rankNormalForm F n n s *
                (Y : Matrix (Fin n) (Fin n) F) *
                ((Z₂ : Matrix (Fin n) (Fin n) F) * rankNormalForm F n n t *
                  (W : Matrix (Fin n) (Fin n) F))ᵀ)
              (Z₁ : Matrix (Fin n) (Fin n) F) := by
          have h := matInner_mul_left_right
            ((X : Matrix (Fin n) (Fin n) F) * rankNormalForm F n n s *
              (Y : Matrix (Fin n) (Fin n) F))
            (Z₁ : Matrix (Fin n) (Fin n) F)
            (1 : Matrix (Fin n) (Fin n) F)
            ((Z₂ : Matrix (Fin n) (Fin n) F) * rankNormalForm F n n t *
              (W : Matrix (Fin n) (Fin n) F))
          simpa [Matrix.one_mul, Matrix.transpose_one] using h
        have hIr_symm : (rankNormalForm F n n t)ᵀ = rankNormalForm F n n t := by
          ext i j; simp only [Matrix.transpose_apply, rankNormalForm_apply]
          by_cases h : j.1 = i.1
          · rw [h]
          · have h' : i.1 ≠ j.1 := fun he ↦ h he.symm
            simp [h, h']
        dsimp only [GLn] at h1 ⊢
        simp only [Units.val_mul, Matrix.mul_assoc] at h1 ⊢
        rw [h1]
        refine congrArg (fun M ↦ matInner M (Z₁ : Matrix (Fin n) (Fin n) F)) ?_
        simp only [Matrix.transpose_mul, hIr_symm, htr_val, Matrix.mul_assoc]
      calc ∑ Z : GLn,
              matChar ((X : Matrix (Fin n) (Fin n) F) * rankNormalForm F n n s *
                  (Y : Matrix (Fin n) (Fin n) F))
                ((Z : Matrix (Fin n) (Fin n) F) * rankNormalForm F n n t *
                  (W : Matrix (Fin n) (Fin n) F))
          = (Fintype.card GLn : ℂ)⁻¹ *
              ∑ Z₂ : GLn, ∑ Z₁ : GLn,
                matChar ((X : Matrix (Fin n) (Fin n) F) * rankNormalForm F n n s *
                    (Y : Matrix (Fin n) (Fin n) F))
                  (((Z₁ * Z₂ : GLn) : Matrix (Fin n) (Fin n) F) * rankNormalForm F n n t *
                    (W : Matrix (Fin n) (Fin n) F)) := by
            simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            field_simp [hGL_ne]
        _ = (Fintype.card GLn : ℂ)⁻¹ *
              ∑ Z₂ : GLn, ∑ Z₁ : GLn,
                matChar ((X : Matrix (Fin n) (Fin n) F) *
                    (rankNormalForm F n n s *
                      ((Y * trEquiv W : GLn) : Matrix (Fin n) (Fin n) F) *
                      rankNormalForm F n n t) *
                    ((trEquiv Z₂ : GLn) : Matrix (Fin n) (Fin n) F))
                  (Z₁ : Matrix (Fin n) (Fin n) F) :=
            congrArg ((Fintype.card GLn : ℂ)⁻¹ * ·)
              (Finset.sum_congr rfl fun Z₂ _ ↦ Finset.sum_congr rfl fun Z₁ _ ↦ hre Z₁ Z₂)
    calc ∑ X : GLn, ∑ Y : GLn, ∑ Z : GLn, ∑ W : GLn,
            matChar ((X : Matrix _ _ _) * rankNormalForm F n n s * (Y : Matrix _ _ _))
              ((Z : Matrix _ _ _) * rankNormalForm F n n t * (W : Matrix _ _ _))
        = ∑ X : GLn, ∑ Y : GLn, ∑ W : GLn, ∑ Z : GLn,
            matChar ((X : Matrix _ _ _) * rankNormalForm F n n s * (Y : Matrix _ _ _))
              ((Z : Matrix _ _ _) * rankNormalForm F n n t * (W : Matrix _ _ _)) := by
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = (Fintype.card GLn : ℂ)⁻¹ *
            ∑ X : GLn, ∑ Y : GLn, ∑ W : GLn, ∑ Z₂ : GLn, ∑ Z₁ : GLn,
              matChar ((X : Matrix _ _ _) *
                  (rankNormalForm F n n s *
                    ((Y * trEquiv W : GLn) : Matrix _ _ _) * rankNormalForm F n n t) *
                  ((trEquiv Z₂ : GLn) : Matrix _ _ _))
                (Z₁ : Matrix _ _ _) := by
          simp_rw [hsplitZ, ← Finset.mul_sum]
      _ = (Fintype.card GLn : ℂ)⁻¹ *
            ∑ X : GLn, ∑ W : GLn, ∑ U : GLn, ∑ Z₂ : GLn, ∑ Z₁ : GLn,
              matChar ((X : Matrix (Fin n) (Fin n) F) *
                  (rankNormalForm F n n s * (U : Matrix (Fin n) (Fin n) F) *
                    rankNormalForm F n n t) *
                  (Z₂ : Matrix (Fin n) (Fin n) F))
                (Z₁ : Matrix (Fin n) (Fin n) F) := by
          refine congrArg ((Fintype.card GLn : ℂ)⁻¹ * ·) (Finset.sum_congr rfl fun X _ ↦ ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun W _ ↦ ?_
          rw [sum_GL_mul_right (trEquiv W) (fun U ↦ ∑ Z₂ : GLn, ∑ Z₁ : GLn,
            matChar ((X : Matrix (Fin n) (Fin n) F) * (rankNormalForm F n n s *
              (U : Matrix (Fin n) (Fin n) F) * rankNormalForm F n n t) *
              ((trEquiv Z₂ : GLn) : Matrix (Fin n) (Fin n) F))
              (Z₁ : Matrix (Fin n) (Fin n) F))]
          refine Finset.sum_congr rfl fun U _ ↦ ?_
          exact Fintype.sum_equiv trEquiv _ _ (fun _ ↦ rfl)
      _ = ∑ U : GLn, ∑ Z₁ : GLn, ∑ X : GLn, ∑ Z₂ : GLn,
            matChar ((X : Matrix (Fin n) (Fin n) F) *
                (rankNormalForm F n n s * (U : Matrix (Fin n) (Fin n) F) *
                  rankNormalForm F n n t) *
                (Z₂ : Matrix (Fin n) (Fin n) F))
              (Z₁ : Matrix (Fin n) (Fin n) F) := by
          have hW_drop :
              (Fintype.card GLn : ℂ)⁻¹ *
                ∑ X : GLn, ∑ _W : GLn, ∑ U : GLn, ∑ Z₂ : GLn, ∑ Z₁ : GLn,
                  matChar ((X : Matrix (Fin n) (Fin n) F) *
                      (rankNormalForm F n n s * (U : Matrix (Fin n) (Fin n) F) *
                        rankNormalForm F n n t) *
                      (Z₂ : Matrix (Fin n) (Fin n) F))
                    (Z₁ : Matrix (Fin n) (Fin n) F) =
              ∑ X : GLn, ∑ U : GLn, ∑ Z₂ : GLn, ∑ Z₁ : GLn,
                matChar ((X : Matrix (Fin n) (Fin n) F) *
                    (rankNormalForm F n n s * (U : Matrix (Fin n) (Fin n) F) *
                      rankNormalForm F n n t) *
                    (Z₂ : Matrix (Fin n) (Fin n) F))
                  (Z₁ : Matrix (Fin n) (Fin n) F) := by
            simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
            rw [← mul_assoc, inv_mul_cancel₀ hGL_ne, one_mul]
          rw [hW_drop, Finset.sum_comm]
          refine Finset.sum_congr rfl fun U _ ↦ ?_
          rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
  have hperU (U : GLn) :
      ((Fintype.card GLn : ℂ) ^ 3)⁻¹ *
        ∑ Z₁ : GLn, ∑ X : GLn, ∑ Z₂ : GLn,
          matChar ((X : Matrix (Fin n) (Fin n) F) *
              (rankNormalForm F n n s * (U : Matrix (Fin n) (Fin n) F) * rankNormalForm F n n t) *
              (Z₂ : Matrix (Fin n) (Fin n) F))
            (Z₁ : Matrix (Fin n) (Fin n) F) =
      gammaMat F n n (rankNormalForm F n n s * (U : Matrix (Fin n) (Fin n) F) *
        rankNormalForm F n n t).rank := by
    set r := (rankNormalForm F n n s * (U : Matrix (Fin n) (Fin n) F) * rankNormalForm F n n t).rank
    have hinner (Z₁ : GLn) :
        ((Fintype.card GLn : ℂ) ^ 2)⁻¹ *
          ∑ X : GLn, ∑ Z₂ : GLn,
            matChar ((X : Matrix (Fin n) (Fin n) F) *
                (rankNormalForm F n n s * (U : Matrix (Fin n) (Fin n) F) * rankNormalForm F n n t) *
                (Z₂ : Matrix (Fin n) (Fin n) F))
              (Z₁ : Matrix (Fin n) (Fin n) F) =
        ((Matrix.rankFinset (Fin n) (Fin n) F r).card : ℂ)⁻¹ *
          ∑ B ∈ Matrix.rankFinset (Fin n) (Fin n) F r,
            matChar (Z₁ : Matrix (Fin n) (Fin n) F) B := by
      have havg := avg_GL_mul_rank (F := F) (E := ℂ) (r := r) rfl
        (fun B ↦ matChar B (Z₁ : Matrix (Fin n) (Fin n) F))
      simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow,
        Complex.ofReal_natCast] at havg
      dsimp only [GLn] at havg ⊢
      rw [havg]
      congr 1
      refine Finset.sum_congr rfl fun B _ ↦ matChar_comm B _
    have hsum_gl (f : Matrix (Fin n) (Fin n) F → ℂ) :
        ∑ Z₁ : GLn, f (Z₁ : Matrix (Fin n) (Fin n) F) =
        ∑ Z₁ ∈ Matrix.rankFinset (Fin n) (Fin n) F n, f Z₁ := by
      refine (Finset.sum_bij
        (fun Z hZ ↦ (glEquivRankFinset F n).symm ⟨Z, (Matrix.mem_rankFinset n Z).mp hZ⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ by
          have := congrArg (glEquivRankFinset F n) h
          exact congrArg Subtype.val this)
        (fun U _ ↦ ⟨(U : Matrix (Fin n) (Fin n) F),
          (Matrix.mem_rankFinset n _).mpr (glEquivRankFinset F n U).2,
          (glEquivRankFinset F n).left_inv U⟩)
        (fun _ _ ↦ rfl)).symm
    have hpow3 : ((Fintype.card GLn : ℂ) ^ 3)⁻¹ =
        (Fintype.card GLn : ℂ)⁻¹ * ((Fintype.card GLn : ℂ) ^ 2)⁻¹ := by
      rw [pow_succ', mul_inv]
    rw [hpow3, mul_assoc, Finset.mul_sum]
    simp_rw [hinner, ← Finset.mul_sum]
    rw [hsum_gl (fun A ↦ ∑ B ∈ Matrix.rankFinset (Fin n) (Fin n) F r, matChar A B),
      ← mul_assoc, ← mul_inv]
    dsimp only [GLn]
    rw [card_GL_eq_rankFinset F n]
    rfl
  rw [h5]
  have hpow4 : ((Fintype.card GLn : ℂ) ^ 4)⁻¹ =
      (Fintype.card GLn : ℂ)⁻¹ * ((Fintype.card GLn : ℂ) ^ 3)⁻¹ := by
    rw [show (4 : ℕ) = 1 + 3 by rfl, pow_add, pow_one, mul_inv]
  rw [hpow4, mul_assoc, Finset.mul_sum]
  simp_rw [hperU]
  have hmaps : ∀ U ∈ (Finset.univ : Finset GLn),
      (rankNormalForm F n n s * (U : Matrix (Fin n) (Fin n) F) * rankNormalForm F n n t).rank ∈
        Finset.range (n + 1) := fun U _ ↦ by
    rw [Finset.mem_range]
    have hle : (rankNormalForm F n n s * (U : Matrix (Fin n) (Fin n) F) *
        rankNormalForm F n n t).rank ≤ n := by
      simpa [Matrix.rank, finrank_fin_fun] using Submodule.finrank_le
        (LinearMap.range (rankNormalForm F n n s * (U : Matrix (Fin n) (Fin n) F) *
          rankNormalForm F n n t).mulVecLin)
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hconst :
      ∑ U ∈ Finset.univ.filter (fun U : GLn ↦
          (rankNormalForm F n n s * (U : Matrix (Fin n) (Fin n) F) *
            rankNormalForm F n n t).rank = r),
        gammaMat F n n (rankNormalForm F n n s * (U : Matrix (Fin n) (Fin n) F) *
          rankNormalForm F n n t).rank =
      (#{U : GLn | (rankNormalForm F n n s * (U : Matrix (Fin n) (Fin n) F) *
          rankNormalForm F n n t).rank = r} : ℂ) * gammaMat F n n r := by
    rw [Finset.sum_congr rfl fun U hU ↦ by rw [(Finset.mem_filter.mp hU).2],
      Finset.sum_const, nsmul_eq_mul]
  rw [hconst, ← mul_assoc]
  congr 1
  dsimp only [GLn]
  simp [quadrantRankProb, div_eq_inv_mul]

/-- **Polynomiality of `Γ_n(s, t)` in `q^{-t}`** (`lem:gammaprop` (4), `ff-rank.tex:2808`):
for fixed `n, s ≤ n`, there exists a real polynomial `p` of degree at most `s` such that
`Γ_n(s, t) = (p.eval (q^{-t}) : ℂ)` for all `t ≤ n`. -/
theorem gammaMat_poly (F : Type*) [Field F] [Fintype F]
    {n s : ℕ} (hs : s ≤ n) :
    ∃ p : Polynomial ℝ, p.degree ≤ s ∧
      ∀ t ≤ n, gammaMat F n s t = ((p.eval ((Fintype.card F : ℝ) ^ (-(t : ℤ))) : ℝ) : ℂ) := by
  classical
  set q : ℝ := (Fintype.card F : ℝ)
  have hpoly (r : ℕ) :
      ∃ p : Polynomial ℝ, p.degree ≤ s ∧
        ∀ t ≤ n, quadrantRankProb F n s t r = p.eval (q ^ (-(t : ℤ))) :=
    quadrantRankProb_poly F hs
  let c (r : ℕ) : ℝ :=
    (-1 : ℝ) ^ r * q ^ (r.choose 2) / ∏ i ∈ Finset.range r, (q ^ n - q ^ i)
  have hfull_eq (r : ℕ) (hr : r ≤ n) : gammaMat F n n r = (c r : ℂ) := by
    rw [gammaMat_full_eq F hr]
    simp [c, q]
  let P (r : ℕ) : Polynomial ℝ := (hpoly r).choose
  refine ⟨∑ r ∈ Finset.range (n + 1), Polynomial.C (c r) * P r, ?_, fun t ht ↦ ?_⟩
  · refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun r _ ↦ ?_)
    have hdegP : (P r).degree ≤ s := (hpoly r).choose_spec.1
    calc (Polynomial.C (c r) * P r).degree
        ≤ (Polynomial.C (c r)).degree + (P r).degree := Polynomial.degree_mul_le _ _
      _ ≤ 0 + (s : WithBot ℕ) := add_le_add Polynomial.degree_C_le hdegP
      _ = (s : WithBot ℕ) := zero_add _
  · rw [gammaMat_eq_sum_quadrantRankProb F hs ht]
    have hev : (∑ r ∈ Finset.range (n + 1), Polynomial.C (c r) * P r).eval (q ^ (-(t : ℤ))) =
        ∑ r ∈ Finset.range (n + 1), (Polynomial.C (c r) * P r).eval (q ^ (-(t : ℤ))) :=
      map_sum (Polynomial.evalRingHom (q ^ (-(t : ℤ)))) _ _
    rw [hev, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrn : r ≤ n := by have := Finset.mem_range.mp hr; omega
    rw [hfull_eq r hrn, Polynomial.eval_mul, Polynomial.eval_C, Complex.ofReal_mul]
    rw [(hpoly r).choose_spec.2 t ht, mul_comm]

/-- **Exponent-sum bound** (`eq:claim-q-exponent-sum`, `ff-rank.tex:2865`):
for `q ≥ 2` and `s, t ≤ n`,
`∑_{r = max(0, s + t - n)}^n q^{-(s - r)(t - r) + r.choose 2 - n r} ≤ 2 * q^{-(s*t : ℝ)/2}`. -/
theorem sum_q_exponent_le {q : ℝ} (hq : 2 ≤ q) {n s t : ℕ} (hs : s ≤ n) (ht : t ≤ n) :
    ∑ r ∈ Finset.Icc (s + t - n) n,
        q ^ (-(((s : ℤ) - (r : ℤ)) * ((t : ℤ) - (r : ℤ))) +
          ((r.choose 2 : ℕ) : ℤ) - (n : ℤ) * (r : ℤ)) ≤
      2 * q ^ (-(s * t : ℝ) / 2) := by
  have hq0 : 0 < q := by linarith
  have hq1 : 1 < q := by linarith
  let A (r : ℕ) : ℤ :=
    -(((s : ℤ) - (r : ℤ)) * ((t : ℤ) - (r : ℤ))) + ((r.choose 2 : ℕ) : ℤ) - (n : ℤ) * (r : ℤ)
  have hA_two (r : ℕ) :
      2 * A r = -2 * ((s : ℤ) - r) * ((t : ℤ) - r) + (r : ℤ) * ((r : ℤ) - 1) - 2 * (n : ℤ) * r := by
    dsimp only [A]
    have hch : 2 * ((r.choose 2 : ℕ) : ℤ) = (r : ℤ) * ((r : ℤ) - 1) := by
      have hnat := Nat.choose_two_right r
      rcases r with _ | r
      · simp
      · have h2 : 2 * ((r + 1).choose 2) = (r + 1) * r := by
          rw [hnat, Nat.add_sub_cancel, Nat.mul_div_cancel']
          exact Nat.even_mul_succ_self r |>.two_dvd.trans (by rw [mul_comm])
        have h2z : (2 * ((r + 1).choose 2 : ℕ) : ℤ) = ((r + 1 : ℕ) : ℤ) * (r : ℤ) := by
          exact_mod_cast h2
        push_cast at h2z ⊢
        linarith
    linarith
  let r₀ : ℕ := s + t - n
  have hA_step (r : ℕ) (hr : r₀ ≤ r) : A (r + 1) ≤ A r - 1 := by
    have h1 := hA_two (r + 1)
    have h2 := hA_two r
    have hdiff : 2 * (A (r + 1) - A r) = -2 * ((r : ℤ) + (n : ℤ) - s - t + 1) := by
      push_cast at h1 h2
      linarith
    have hge : (0 : ℤ) ≤ (r : ℤ) + (n : ℤ) - s - t := by omega
    linarith
  have hA_dec (i : ℕ) : A (r₀ + i) ≤ A r₀ - (i : ℤ) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h1 := hA_step (r₀ + i) (by omega)
      have heq : r₀ + (i + 1) = (r₀ + i) + 1 := by omega
      rw [heq]
      push_cast
      linarith
  have hA_r0 : (2 : ℤ) * A r₀ ≤ -((s : ℤ) * (t : ℤ)) := by
    by_cases hst : s + t ≤ n
    · have hr0 : r₀ = 0 := by dsimp only [r₀]; omega
      rw [hr0, hA_two 0]
      nlinarith
    · push Not at hst
      have hr0_z : (r₀ : ℤ) = (s : ℤ) + t - n := by dsimp only [r₀]; omega
      rw [hA_two r₀, hr0_z]
      have hid :
          (s : ℤ) * t + (-2 * ((s : ℤ) - ((s : ℤ) + t - n)) * ((t : ℤ) - ((s : ℤ) + t - n)) +
            ((s : ℤ) + t - n) * ((s : ℤ) + t - n - 1) - 2 * (n : ℤ) * ((s : ℤ) + t - n)) =
          -(((s : ℤ) + t - n) * (2 * (n : ℤ) - s - t + 1) + ((n : ℤ) - s) * ((n : ℤ) - t)) := by
        ring
      have hpos1 : (0 : ℤ) ≤ ((s : ℤ) + t - n) * (2 * (n : ℤ) - s - t + 1) := by
        have a1 : (0 : ℤ) ≤ (s : ℤ) + t - n := by omega
        have a2 : (0 : ℤ) ≤ 2 * (n : ℤ) - s - t + 1 := by omega
        exact mul_nonneg a1 a2
      have hpos2 : (0 : ℤ) ≤ ((n : ℤ) - s) * ((n : ℤ) - t) := by
        have a1 : (0 : ℤ) ≤ (n : ℤ) - s := by omega
        have a2 : (0 : ℤ) ≤ (n : ℤ) - t := by omega
        exact mul_nonneg a1 a2
      linarith
  have hqr0 : q ^ (A r₀) ≤ q ^ (-(s * t : ℝ) / 2) := by
    rw [← Real.rpow_intCast q (A r₀)]
    refine Real.rpow_le_rpow_of_exponent_le hq1.le ?_
    have hR : (2 : ℝ) * (A r₀ : ℝ) ≤ -((s : ℝ) * (t : ℝ)) := by exact_mod_cast hA_r0
    linarith
  have hshift :
      ∑ r ∈ Finset.Icc r₀ n, q ^ (A r) =
      ∑ i ∈ Finset.range (n + 1 - r₀), q ^ (A (r₀ + i)) := by
    refine Finset.sum_bij (fun r _ ↦ r - r₀) (fun r hr ↦ ?_) (fun r₁ hr₁ r₂ hr₂ h ↦ ?_)
      (fun i hi ↦ ?_) (fun r hr ↦ ?_)
    · rw [Finset.mem_Icc] at hr; rw [Finset.mem_range]; omega
    · rw [Finset.mem_Icc] at hr₁ hr₂; omega
    · rw [Finset.mem_range] at hi
      exact ⟨r₀ + i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · rw [Finset.mem_Icc] at hr
      rw [Nat.add_sub_of_le hr.1]
  rw [show (∑ r ∈ Finset.Icc r₀ n,
        q ^ (-(((s : ℤ) - (r : ℤ)) * ((t : ℤ) - (r : ℤ))) +
          ((r.choose 2 : ℕ) : ℤ) - (n : ℤ) * (r : ℤ))) =
      ∑ r ∈ Finset.Icc r₀ n, q ^ (A r) from rfl, hshift]
  have hterm (i : ℕ) : q ^ (A (r₀ + i)) ≤ q ^ (A r₀) * (1 / q) ^ i := by
    have h1 : q ^ (A (r₀ + i)) ≤ q ^ (A r₀ - (i : ℤ)) :=
      zpow_le_zpow_right₀ hq1.le (hA_dec i)
    refine h1.trans_eq ?_
    rw [zpow_sub₀ hq0.ne', zpow_natCast, _root_.one_div_pow, div_eq_mul_inv, one_div]
  calc ∑ i ∈ Finset.range (n + 1 - r₀), q ^ (A (r₀ + i))
      ≤ ∑ i ∈ Finset.range (n + 1 - r₀), q ^ (A r₀) * (1 / q) ^ i :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = q ^ (A r₀) * ∑ i ∈ Finset.range (n + 1 - r₀), (1 / q) ^ i := (Finset.mul_sum _ _ _).symm
    _ ≤ q ^ (A r₀) * 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hlt1 : 1 / q < 1 := (div_lt_one hq0).mpr hq1
        rw [geom_sum_eq hlt1.ne]
        have hdiv : ((1 / q) ^ (n + 1 - r₀) - 1) / (1 / q - 1) =
            (1 - (1 / q) ^ (n + 1 - r₀)) / (1 - 1 / q) := by
          rw [← neg_sub 1 ((1 / q) ^ (n + 1 - r₀)), ← neg_sub 1 (1 / q), neg_div_neg_eq]
        rw [hdiv, div_le_iff₀ (by linarith)]
        have hnn : 0 ≤ (1 / q) ^ (n + 1 - r₀) := by positivity
        have h1q : 1 / q ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hq
        linarith
    _ ≤ q ^ (-(s * t : ℝ) / 2) * 2 := mul_le_mul_of_nonneg_right hqr0 (by norm_num)
    _ = 2 * q ^ (-(s * t : ℝ) / 2) := by ring

/-- **Decay bound on `|Γ_n(s, t)|`** (`lem:gammaprop` (5), `ff-rank.tex:2810`):
`|Γ_n(s, t)| ≤ 128 * q^{-(s * t : ℝ) / 2}`. -/
theorem gammaMat_norm_le (F : Type*) [Field F] [Fintype F]
    {n s t : ℕ} (hs : s ≤ n) (ht : t ≤ n) :
    ‖gammaMat F n s t‖ ≤ 128 * (Fintype.card F : ℝ) ^ (-(s * t : ℝ) / 2) := by
  classical
  set q : ℝ := (Fintype.card F : ℝ)
  have hq2 : 2 ≤ q := by
    dsimp only [q]
    exact_mod_cast Nat.succ_le_of_lt (Fintype.one_lt_card (α := F))
  have hq1 : 1 < q := by linarith
  have hq0 : 0 < q := by linarith
  rw [gammaMat_eq_sum_quadrantRankProb F hs ht]
  have hfull_norm (r : ℕ) (hr : r ≤ n) :
      ‖gammaMat F n n r‖ ≤ 4 * q ^ (((r.choose 2 : ℕ) : ℤ) - (n : ℤ) * (r : ℤ)) := by
    rw [gammaMat_full_eq F hr, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      norm_pow, Complex.norm_natCast]
    have hden_pos : 0 < ∏ i ∈ Finset.range r, (q ^ n - q ^ i) :=
      Finset.prod_pos fun i hi ↦ sub_pos.mpr (pow_lt_pow_right₀ hq1
        (lt_of_lt_of_le (Finset.mem_range.mp hi) hr))
    have hnorm_den :
        ‖∏ i ∈ Finset.range r, ((Fintype.card F : ℂ) ^ n - (Fintype.card F : ℂ) ^ i)‖ =
        ∏ i ∈ Finset.range r, (q ^ n - q ^ i) := by
      have hcast :
          (∏ i ∈ Finset.range r, ((Fintype.card F : ℂ) ^ n - (Fintype.card F : ℂ) ^ i)) =
          ((∏ i ∈ Finset.range r, (q ^ n - q ^ i) : ℝ) : ℂ) := by
        simp [q]
      rw [hcast, Complex.norm_real, Real.norm_of_nonneg hden_pos.le]
    rw [hnorm_den, div_le_iff₀ hden_pos]
    have hden_lb : (1 / 4 : ℝ) * q ^ (n * r) ≤ ∏ i ∈ Finset.range r, (q ^ n - q ^ i) := by
      have hfac : ∏ i ∈ Finset.range r, (q ^ n - q ^ i) =
          q ^ (n * r) * ∏ i ∈ Finset.range r, (1 - 1 / q ^ (n - i)) := by
        have hterm (i : ℕ) (hi : i < r) : q ^ n - q ^ i = q ^ n * (1 - 1 / q ^ (n - i)) := by
          rw [mul_sub, mul_one, mul_one_div]
          congr 1
          rw [eq_div_iff (pow_pos hq0 _).ne', ← pow_add, Nat.add_sub_cancel' (hi.le.trans hr)]
        rw [Finset.prod_congr rfl fun i hi ↦ hterm i (Finset.mem_range.mp hi),
          Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← pow_mul]
      rw [hfac]
      have hbij : ∏ i ∈ Finset.range r, (1 - 1 / q ^ (n - i)) =
          ∏ j ∈ Finset.Icc (n - r + 1) n, (1 - 1 / q ^ j) := by
        refine Finset.prod_bij (fun i _ ↦ n - i) (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ h ↦ ?_)
          (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
        · rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
        · rw [Finset.mem_range] at hi₁ hi₂; omega
        · rw [Finset.mem_Icc] at hj
          exact ⟨n - j, Finset.mem_range.mpr (by omega), by omega⟩
      rw [hbij]
      have hlb := (prod_one_sub_inv_pow_bounds (I := Finset.Icc (n - r + 1) n)
        (fun j hj ↦ by have := (Finset.mem_Icc.mp hj).1; omega) hq2).1
      nlinarith [pow_pos hq0 (n * r)]
    calc q ^ r.choose 2
        = 4 * q ^ (((r.choose 2 : ℕ) : ℤ) - (n : ℤ) * (r : ℤ)) * ((1 / 4 : ℝ) * q ^ (n * r)) := by
          rw [show (4 : ℝ) * q ^ (((r.choose 2 : ℕ) : ℤ) - (n : ℤ) * (r : ℤ)) *
              ((1 / 4 : ℝ) * q ^ (n * r)) =
              q ^ (((r.choose 2 : ℕ) : ℤ) - (n : ℤ) * (r : ℤ)) * q ^ (n * r) by ring]
          rw [← zpow_natCast q (n * r), ← zpow_add₀ hq0.ne', ← zpow_natCast q]
          congr 1; push_cast; ring
      _ ≤ 4 * q ^ (((r.choose 2 : ℕ) : ℤ) - (n : ℤ) * (r : ℤ)) *
          ∏ i ∈ Finset.range r, (q ^ n - q ^ i) :=
          mul_le_mul_of_nonneg_left hden_lb (by positivity)
  have hP_nn (r : ℕ) : 0 ≤ quadrantRankProb F n s t r := by
    rw [quadrantRankProb_eq_div]; positivity
  calc ‖∑ r ∈ Finset.range (n + 1), (quadrantRankProb F n s t r : ℂ) * gammaMat F n n r‖
      ≤ ∑ r ∈ Finset.range (n + 1), ‖(quadrantRankProb F n s t r : ℂ) * gammaMat F n n r‖ :=
        norm_sum_le _ _
    _ = ∑ r ∈ Finset.range (n + 1), quadrantRankProb F n s t r * ‖gammaMat F n n r‖ := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hP_nn r)]
    _ = ∑ r ∈ Finset.Icc (s + t - n) n, quadrantRankProb F n s t r * ‖gammaMat F n n r‖ := by
        have hsub : Finset.Icc (s + t - n) n ⊆ Finset.range (n + 1) := by
          intro r hr; rw [Finset.mem_Icc] at hr; rw [Finset.mem_range]; omega
        rw [← Finset.sum_subset hsub]
        intro r hr hnot
        rw [Finset.mem_range] at hr
        rw [Finset.mem_Icc, not_and_or] at hnot
        have hlt : r + n < s + t := by omega
        rw [quadrantRankProb_eq_zero_of_lt F hs ht hlt, zero_mul]
    _ ≤ ∑ r ∈ Finset.Icc (s + t - n) n,
          (16 * q ^ (-(((s : ℤ) - (r : ℤ)) * ((t : ℤ) - (r : ℤ))))) *
          (4 * q ^ (((r.choose 2 : ℕ) : ℤ) - (n : ℤ) * (r : ℤ))) := by
        refine Finset.sum_le_sum fun r hr ↦ ?_
        have hrn : r ≤ n := (Finset.mem_Icc.mp hr).2
        exact mul_le_mul (quadrantRankProb_le F hs ht) (hfull_norm r hrn)
          (norm_nonneg _) (by positivity)
    _ = 64 * ∑ r ∈ Finset.Icc (s + t - n) n,
          q ^ (-(((s : ℤ) - (r : ℤ)) * ((t : ℤ) - (r : ℤ))) +
            ((r.choose 2 : ℕ) : ℤ) - (n : ℤ) * (r : ℤ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [show (16 * q ^ (-(((s : ℤ) - (r : ℤ)) * ((t : ℤ) - (r : ℤ))))) *
            (4 * q ^ (((r.choose 2 : ℕ) : ℤ) - (n : ℤ) * (r : ℤ))) =
            64 * (q ^ (-(((s : ℤ) - (r : ℤ)) * ((t : ℤ) - (r : ℤ)))) *
              q ^ (((r.choose 2 : ℕ) : ℤ) - (n : ℤ) * (r : ℤ))) by ring,
          ← zpow_add₀ hq0.ne']
        congr 2; ring
    _ ≤ 64 * (2 * q ^ (-(s * t : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left (sum_q_exponent_le hq2 hs ht) (by norm_num)
    _ = 128 * q ^ (-(s * t : ℝ) / 2) := by ring

end GammaFunction

end Papers.arxiv_2410_20094
