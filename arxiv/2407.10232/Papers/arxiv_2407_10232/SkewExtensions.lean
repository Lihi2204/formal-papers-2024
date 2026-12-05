module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Danchev, Arash Javan, Omid
   Hasanzadeh, Ahmad Moussavi, "Rings Whose Non-Invertible Elements are Weakly Nil-Clean",
   arXiv:2407.10232 (v1), https://arxiv.org/abs/2407.10232v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.TriangularSubring
public import Papers.arxiv_2407_10232.Compat
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.Group.Nat.Hom
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.LinearAlgebra.Matrix.Action
public import Papers.arxiv_2407_10232.Defs
public import TauCeti.Algebra.OreExtension.Basic
public import TauCeti.RingTheory.TwoSidedIdeal.Quotient

import PaperLib.RingTheory.TwoSidedIdeal.Isomorphism
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Papers.arxiv_2407_10232.Extensions

/-!
# Skew Triangular Extensions and Truncated Bivariate Quotients for GWNC Rings

This module formalizes the skew triangular matrix rings, truncated Ore polynomial and skew power
series quotients, recursive constant-diagonal triangular matrix decompositions, and noncommutative
and commutative truncated bivariate quotients for GWNC rings from `arXiv:2407.10232v1` (Corollaries
2.14–2.16 in `main.tex`), working over arbitrary (possibly
noncommutative) unital rings `R`.

## Main declarations

* `SkewTriangularMatrix`, `skewTriangularMatrixIdEquivUpperToeplitz`,
  `oreQuotientSpanXPowEquivSkewTriangular`, `spsQuotientSpanXPowEquivSkewTriangular`,
  `isGWNCRing_iff_skewTriangularMatrix`, `isGWNCRing_skewPolynomial_quotient_tfae`: skew
  triangular matrix rings `T_n(R, α)`, isomorphisms with `R[x; α] ⧸ (x ^ n)` and
  `R⟦x; α⟧ ⧸ (x ^ n)`, and GWNC invariance.
* `LastColBimodule`, `constDiagUpperTriangularEquivTrivSqZeroExt`,
  `isGWNCRing_constDiagUpperTriangular_iff`, `TruncatedXY`, `isGWNCRing_truncatedXY_iff`,
  `NoncommTruncatedXY`, `isGWNCRing_noncommTruncatedXY_iff`, `CommTruncatedXY`,
  `isGWNCRing_commTruncatedXY_iff`: recursive decomposition of `S_{n+1}(R)` over the dedicated
  last-column bimodule `L_n(R)` and GWNC invariance for `S_n(R)`, commuting-indeterminate
  `A_{n,m}(R) = R[x, y | x^n = yx = y^m = 0]`, noncommuting-indeterminate
  `R⟨x, y | x^n = yx = y^m = 0⟩`, and `B_{n,m}(R) = R[x, y | x^n = y^m = 0]`.

## Source correspondence

* `\label{corollary 2.14}`: `SkewTriangularMatrix`, `skewTriangularMatrixIdEquivUpperToeplitz`,
  `isGWNCRing_iff_skewTriangularMatrix`.
* `\label{corollary 2.15}`: `oreQuotientSpanXPowEquivSkewTriangular`,
  `spsQuotientSpanXPowEquivSkewTriangular`, `isGWNCRing_skewPolynomial_quotient_tfae`.
* `\label{corollary 2.16}`: `LastColBimodule`, `constDiagUpperTriangularEquivTrivSqZeroExt`,
  `isGWNCRing_constDiagUpperTriangular_iff`, `TruncatedXY`, `isGWNCRing_truncatedXY_iff`,
  `NoncommTruncatedXY`, `isGWNCRing_noncommTruncatedXY_iff`, `CommTruncatedXY`,
  `isGWNCRing_commTruncatedXY_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_10232

/-! ### Skew Triangular Matrix Rings, Ore Polynomials, and Skew Power Series -/

section SkewTriangularSection

/-- The skew triangular matrix ring `T_n(R, α)` represented by its first-row vector
`(a_0, a_1, ..., a_{n-1}) : Fin n → R`, with skew convolution
`(x * y)_i = ∑_{k=0}^i x_k * (α ^ k)(y_{i-k})`. -/
@[ext]
structure SkewTriangularMatrix (n : ℕ) (R : Type*) [NonAssocSemiring R] (α : R →+* R) where
  /-- First-row entries `(a_0, a_1, ..., a_{n-1})` indexing the superdiagonals. -/
  coeff : Fin n → R

namespace SkewTriangularMatrix

section Ops

variable {n : ℕ} {R : Type*} [Ring R] {α : R →+* R}

/-- Default element of `SkewTriangularMatrix n R α`. -/
instance instInhabited [Inhabited R] : Inhabited (SkewTriangularMatrix n R α) := ⟨⟨fun _ ↦ default⟩⟩
/-- Zero element of `SkewTriangularMatrix n R α`. -/
instance instZero : Zero (SkewTriangularMatrix n R α) := ⟨⟨0⟩⟩
/-- Multiplicative identity of `SkewTriangularMatrix n R α`. -/
instance instOne : One (SkewTriangularMatrix n R α) := ⟨⟨fun i ↦ if i.1 = 0 then 1 else 0⟩⟩
/-- Componentwise addition on `SkewTriangularMatrix n R α`. -/
instance instAdd : Add (SkewTriangularMatrix n R α) := ⟨fun x y ↦ ⟨x.coeff + y.coeff⟩⟩
/-- Componentwise negation on `SkewTriangularMatrix n R α`. -/
instance instNeg : Neg (SkewTriangularMatrix n R α) := ⟨fun x ↦ ⟨-x.coeff⟩⟩
/-- Componentwise subtraction on `SkewTriangularMatrix n R α`. -/
instance instSub : Sub (SkewTriangularMatrix n R α) := ⟨fun x y ↦ ⟨x.coeff - y.coeff⟩⟩
/-- Natural-number scalar action on `SkewTriangularMatrix n R α`. -/
instance instSMulNat : SMul ℕ (SkewTriangularMatrix n R α) := ⟨fun k x ↦ ⟨k • x.coeff⟩⟩
/-- Integer scalar action on `SkewTriangularMatrix n R α`. -/
instance instSMulInt : SMul ℤ (SkewTriangularMatrix n R α) := ⟨fun k x ↦ ⟨k • x.coeff⟩⟩
/-- Natural-number cast into the main diagonal of `SkewTriangularMatrix n R α`. -/
instance instNatCast : NatCast (SkewTriangularMatrix n R α) :=
  ⟨fun k ↦ ⟨fun i ↦ if i.1 = 0 then k else 0⟩⟩
/-- Integer cast into the main diagonal of `SkewTriangularMatrix n R α`. -/
instance instIntCast : IntCast (SkewTriangularMatrix n R α) :=
  ⟨fun k ↦ ⟨fun i ↦ if i.1 = 0 then k else 0⟩⟩
/-- Skew convolution multiplication on `SkewTriangularMatrix n R α`. -/
instance instMul : Mul (SkewTriangularMatrix n R α) :=
  ⟨fun x y ↦ ⟨fun i ↦ ∑ k : Fin (i.1 + 1),
    x.coeff ⟨k.1, by omega⟩ * (α ^ k.1) (y.coeff ⟨i.1 - k.1, by omega⟩)⟩⟩

@[simp, grind =] theorem zero_coeff (i : Fin n) : (0 : SkewTriangularMatrix n R α).coeff i = 0 :=
  by rfl
@[simp, grind =] theorem one_coeff (i : Fin n) :
    (1 : SkewTriangularMatrix n R α).coeff i = if i.1 = 0 then 1 else 0 := by rfl
@[simp, grind =] theorem add_coeff (x y : SkewTriangularMatrix n R α) (i : Fin n) :
    (x + y).coeff i = x.coeff i + y.coeff i := by rfl
@[simp, grind =] theorem neg_coeff (x : SkewTriangularMatrix n R α) (i : Fin n) :
    (-x).coeff i = -x.coeff i := by rfl
@[simp, grind =] theorem sub_coeff (x y : SkewTriangularMatrix n R α) (i : Fin n) :
    (x - y).coeff i = x.coeff i - y.coeff i := by rfl
@[simp, grind =] theorem mul_coeff (x y : SkewTriangularMatrix n R α) (i : Fin n) :
    (x * y).coeff i = ∑ k : Fin (i.1 + 1),
      x.coeff ⟨k.1, by omega⟩ * (α ^ k.1) (y.coeff ⟨i.1 - k.1, by omega⟩) := by rfl

private def extCoeff (c : Fin n → R) (k : ℕ) : R := if hk : k < n then c ⟨k, hk⟩ else 0
private lemma extCoeff_lt (c : Fin n → R) {k : ℕ} (hk : k < n) : extCoeff c k = c ⟨k, hk⟩ :=
  dite_eq_left hk
private lemma mul_coeff_antidiagonal (x y : SkewTriangularMatrix n R α) (i : Fin n) :
    (x * y).coeff i =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal i.1,
        extCoeff x.coeff p.1 * (α ^ p.1) (extCoeff y.coeff p.2) := by
  rw [mul_coeff, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b ↦ extCoeff x.coeff a * (α ^ a) (extCoeff y.coeff b)), ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [extCoeff_lt x.coeff (by omega), extCoeff_lt y.coeff (by omega)]

/-- Additive commutative group structure on `SkewTriangularMatrix n R α`. -/
instance instAddCommGroup : AddCommGroup (SkewTriangularMatrix n R α) :=
  Function.Injective.addCommGroup coeff (fun _ _ h ↦ SkewTriangularMatrix.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Associative unital ring structure on `SkewTriangularMatrix n R α`. -/
instance instRing : Ring (SkewTriangularMatrix n R α) where
  add_assoc := add_assoc; zero_add := zero_add; add_zero := add_zero
  nsmul := (· • ·); nsmul_zero := zero_nsmul; nsmul_succ k x := succ_nsmul x k
  add_comm := add_comm; neg_add_cancel := neg_add_cancel; sub_eq_add_neg := sub_eq_add_neg
  zsmul := (· • ·); zsmul_zero' := zero_zsmul
  zsmul_succ' := SubNegMonoid.zsmul_succ'; zsmul_neg' := SubNegMonoid.zsmul_neg'
  one_mul x := by
    ext i; rw [mul_coeff]
    refine (Finset.sum_eq_single ⟨0, Nat.succ_pos i.1⟩ ?_ ?_).trans (by simp)
    · intro k _ hk; have hk0 : k.1 ≠ 0 := fun h ↦ hk (Fin.ext h); simp [hk0]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  mul_one x := by
    ext i; rw [mul_coeff]
    refine (Finset.sum_eq_single ⟨i.1, Nat.lt_succ_self i.1⟩ ?_ ?_).trans (by simp)
    · intro k _ hk; have hki : k.1 ≠ i.1 := fun h ↦ hk (Fin.ext h)
      simp [show i.1 - k.1 ≠ 0 by omega]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  zero_mul _ := by ext i; simp [mul_coeff]
  mul_zero _ := by ext i; simp [mul_coeff]
  left_distrib _ _ _ := by ext i; simp [mul_coeff, mul_add, Finset.sum_add_distrib]
  right_distrib _ _ _ := by ext i; simp [mul_coeff, add_mul, Finset.sum_add_distrib]
  mul_assoc x y z := by
    ext i; rw [mul_coeff_antidiagonal, mul_coeff_antidiagonal]
    have hi_lt : i.1 < n := i.isLt
    have hl : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal i.1,
        extCoeff (x * y).coeff p.1 * (α ^ p.1) (extCoeff z.coeff p.2) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal i.1,
        ∑ q ∈ Finset.HasAntidiagonal.antidiagonal p.1,
          extCoeff x.coeff q.1 * (α ^ q.1) (extCoeff y.coeff q.2) *
            (α ^ p.1) (extCoeff z.coeff p.2) := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      rw [extCoeff_lt (x * y).coeff (by omega), mul_coeff_antidiagonal, Finset.sum_mul]
    have hr : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal i.1,
        extCoeff x.coeff p.1 * (α ^ p.1) (extCoeff (y * z).coeff p.2) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal i.1,
        ∑ q ∈ Finset.HasAntidiagonal.antidiagonal p.2,
          extCoeff x.coeff p.1 *
            ((α ^ p.1) (extCoeff y.coeff q.1 * (α ^ q.1) (extCoeff z.coeff q.2))) := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      rw [extCoeff_lt (y * z).coeff (by omega), mul_coeff_antidiagonal, map_sum, Finset.mul_sum]
    rw [hl, hr, Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij'
      (fun u ↦ ⟨(u.2.1, u.2.2 + u.1.2), (u.2.2, u.1.2)⟩)
      (fun v ↦ ⟨(v.1.1 + v.2.1, v.2.2), (v.1.1, v.2.1)⟩)
      (fun u h ↦ by
        simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at h ⊢
        exact ⟨by omega, trivial⟩)
      (fun v h ↦ by
        simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at h ⊢
        exact ⟨by omega, trivial⟩)
      (fun u h ↦ by
        simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at h
        exact Sigma.ext (Prod.ext (by dsimp; omega) rfl) (heq_of_eq rfl))
      (fun v h ↦ by
        simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at h
        exact Sigma.ext (Prod.ext rfl (by dsimp; omega)) (heq_of_eq rfl))
      fun u h ↦ by
        simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at h
        have hpow : (α ^ u.1.1) (extCoeff z.coeff u.1.2) =
            (α ^ u.2.1) ((α ^ u.2.2) (extCoeff z.coeff u.1.2)) := by
          rw [← h.2, pow_add]; rfl
        dsimp only; rw [hpow, mul_assoc, ← map_mul]
  natCast k := k
  natCast_zero := by ext i; change (if i.1 = 0 then ((0 : ℕ) : R) else 0) = 0; simp
  natCast_succ k := by
    ext i; change (if i.1 = 0 then ((k + 1 : ℕ) : R) else 0) =
      (if i.1 = 0 then (k : R) else 0) + (if i.1 = 0 then (1 : R) else 0)
    by_cases h : i.1 = 0 <;> simp [h]
  intCast k := k
  intCast_ofNat k := by
    ext i; change (if i.1 = 0 then ((k : ℤ) : R) else 0) = if i.1 = 0 then ((k : ℕ) : R) else 0
    simp
  intCast_negSucc k := by
    ext i; change (if i.1 = 0 then (Int.negSucc k : R) else 0) =
      -(if i.1 = 0 then ((k + 1 : ℕ) : R) else 0)
    by_cases h : i.1 = 0 <;> simp [h]

end Ops

end SkewTriangularMatrix

/-- When `α = RingHom.id R` and `[NeZero n]`, `SkewTriangularMatrix n R (RingHom.id R)` is
canonically ring-isomorphic to `Matrix.upperToeplitzSubring n R`. -/
def skewTriangularMatrixIdEquivUpperToeplitz (n : ℕ) [NeZero n] (R : Type*) [Ring R] :
    SkewTriangularMatrix n R (RingHom.id R) ≃+* Matrix.upperToeplitzSubring n R where
  toFun x :=
    ⟨Matrix.of fun i j ↦ if h : i ≤ j then x.coeff ⟨j.1 - i.1, by omega⟩ else 0,
      Matrix.mem_upperToeplitzSubring.mpr ⟨fun i j hji ↦ dite_eq_right (not_le.mpr hji),
        fun i j i' j' hij hi'j' hdiff ↦ by
          rw [Matrix.of_apply, Matrix.of_apply, dite_eq_left hij, dite_eq_left hi'j']
          congr 1; ext; exact hdiff⟩⟩
  invFun M := ⟨fun k ↦ M.1 0 k⟩
  left_inv x := by
    ext k; change (if h : (0 : Fin n) ≤ k then x.coeff ⟨k.1 - (0 : Fin n).1, _⟩ else 0) = x.coeff k
    rw [dite_eq_left (Fin.zero_le k)]; congr 1
  right_inv M := by
    ext i j; have hM := Matrix.mem_upperToeplitzSubring.mp M.2
    change (if h : i ≤ j then M.1 0 ⟨j.1 - i.1, _⟩ else 0) = M.1 i j
    by_cases hij : i ≤ j
    · rw [dite_eq_left hij]; exact hM.2 0 ⟨j.1 - i.1, by omega⟩ i j (Fin.zero_le _) hij (by simp)
    · rw [dite_eq_right hij]; exact (hM.1 (not_le.mp hij)).symm
  map_mul' x y := by
    ext i j; have hi_lt : i.1 < n := i.isLt; have hj_lt : j.1 < n := j.isLt
    change (if h : i ≤ j then (x * y).coeff ⟨j.1 - i.1, _⟩ else 0) = ∑ k : Fin n,
      (if h : i ≤ k then x.coeff ⟨k.1 - i.1, _⟩ else 0) *
        (if h : k ≤ j then y.coeff ⟨j.1 - k.1, _⟩ else 0)
    by_cases hij : i ≤ j
    · rw [dite_eq_left hij, SkewTriangularMatrix.mul_coeff,
        ← Finset.sum_subset (Finset.subset_univ (Finset.Icc i j))]
      · symm
        refine Finset.sum_bij
          (fun k hk ↦ ⟨k.1 - i.1, by
            have := (Finset.mem_Icc.mp hk).1; have := (Finset.mem_Icc.mp hk).2; dsimp; omega⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun k₁ hk₁ k₂ hk₂ heq ↦ by
            have := (Finset.mem_Icc.mp hk₁).1; have := (Finset.mem_Icc.mp hk₂).1
            have hval := congrArg Fin.val heq; dsimp at hval; ext; omega)
          (fun k _ ↦ ⟨⟨i.1 + k.1, by
              have hk_le : k.1 ≤ j.1 - i.1 := Nat.lt_succ_iff.mp k.isLt; omega⟩,
            Finset.mem_Icc.mpr ⟨Fin.le_iff_val_le_val.mpr (by dsimp; omega),
              Fin.le_iff_val_le_val.mpr (by
                have hk_le : k.1 ≤ j.1 - i.1 := Nat.lt_succ_iff.mp k.isLt; dsimp; omega)⟩,
            by ext; dsimp; omega⟩)
          (fun k hk ↦ by
            have hik : i ≤ k := (Finset.mem_Icc.mp hk).1
            have hkj : k ≤ j := (Finset.mem_Icc.mp hk).2
            have h1 : i.1 ≤ k.1 := hik; have h2 : k.1 ≤ j.1 := hkj
            have hid : ∀ (m : ℕ) (r : R), (RingHom.id R ^ m) r = r := fun m r ↦ by
              induction m with | zero => rfl | succ m _ => simp [pow_succ]
            rw [dite_eq_left hik, dite_eq_left hkj]
            change x.coeff ⟨k.1 - i.1, _⟩ * y.coeff ⟨j.1 - k.1, _⟩ =
              x.coeff ⟨k.1 - i.1, _⟩ * (RingHom.id R ^ (k.1 - i.1)) (y.coeff _)
            rw [hid]; congr 2; ext; dsimp; omega)
      · intro k _ hk; simp only [Finset.mem_Icc, not_and_or] at hk
        rcases hk with hik | hkj <;>
          [rw [dite_eq_right hik, zero_mul]; rw [dite_eq_right hkj, mul_zero]]
    · rw [dite_eq_right hij]; symm; refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hik : i ≤ k
      · rw [dite_eq_right (fun hkj ↦ hij (hik.trans hkj)), mul_zero]
      · rw [dite_eq_right hik, zero_mul]
  map_add' x y := by
    ext i j; change (if h : i ≤ j then (x + y).coeff ⟨j.1 - i.1, _⟩ else 0) =
      (if h : i ≤ j then x.coeff ⟨j.1 - i.1, _⟩ else 0) +
        (if h : i ≤ j then y.coeff ⟨j.1 - i.1, _⟩ else 0)
    by_cases hij : i ≤ j <;> simp [hij]

private def constToSkewTriangular (n : ℕ) {R : Type*} [Ring R] (α : R →+* R) :
    R →+* SkewTriangularMatrix n R α where
  toFun r := ⟨fun i ↦ if i.1 = 0 then r else 0⟩
  map_one' := rfl
  map_mul' r s := by
    ext i; rw [SkewTriangularMatrix.mul_coeff]
    by_cases hi : i.1 = 0
    · rw [Finset.sum_eq_single ⟨0, Nat.succ_pos i.1⟩]
      · change (if i.1 = 0 then r * s else 0) =
          (if (0 : ℕ) = 0 then r else 0) * ((α ^ 0) (if i.1 - 0 = 0 then s else 0))
        rw [ite_eq_left hi, ite_eq_left rfl, pow_zero, ite_eq_left (by omega)]; rfl
      · intro k _ hk; have hk0 : k.1 ≠ 0 := fun h ↦ hk (Fin.ext h); simp [hk0]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · change (if i.1 = 0 then r * s else 0) = _; rw [ite_eq_right hi]; symm
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : k.1 = 0 <;> simp [hk, hi]
  map_zero' := by ext i; change (if i.1 = 0 then (0 : R) else 0) = 0; simp
  map_add' r s := by
    ext i; change (if i.1 = 0 then r + s else 0) =
      (if i.1 = 0 then r else 0) + (if i.1 = 0 then s else 0)
    by_cases hi : i.1 = 0 <;> simp [hi]

private lemma skewTriangular_X_pow_coeff {n : ℕ} {R : Type*} [Ring R] (α : R →+* R) (m : ℕ)
    (i : Fin n) :
    ((⟨fun j : Fin n ↦ if j.1 = 1 then (1 : R) else 0⟩ : SkewTriangularMatrix n R α) ^ m).coeff
      i = if i.1 = m then 1 else 0 := by
  induction m generalizing i with
  | zero => rw [pow_zero, SkewTriangularMatrix.one_coeff]
  | succ m ih =>
    rw [pow_succ', SkewTriangularMatrix.mul_coeff]
    by_cases hi : i.1 = m + 1
    · rw [ite_eq_left hi]
      refine (Finset.sum_eq_single ⟨1, by omega⟩ ?_ ?_).trans ?_
      · intro k _ hk; have hk1 : k.1 ≠ 1 := fun h ↦ hk (Fin.ext h); simp [hk1]
      · intro h; exact False.elim (h (Finset.mem_univ _))
      · have hi1 : i.1 - 1 = m := by omega
        simp only [ite_true]; rw [ih ⟨i.1 - 1, by omega⟩, ite_eq_left hi1, one_mul, map_one]
    · rw [ite_eq_right hi]; refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : k.1 = 1
      · have hk_le : k.1 ≤ i.1 := Nat.lt_succ_iff.mp k.isLt; have hi_lt : i.1 < n := i.isLt
        rw [ih ⟨i.1 - k.1, by omega⟩, ite_eq_right (show i.1 - k.1 ≠ m by omega), map_zero,
          mul_zero]
      · simp [hk]

private noncomputable def oreToSkewTriangular (n : ℕ) {R : Type*} [Ring R] (α : R →+* R) :
    TauCeti.OreExtension α.toIntAlgHom (0 : TauCeti.SigmaDerivation α.toIntAlgHom) →+*
      SkewTriangularMatrix n R α :=
  TauCeti.OreExtension.lift (constToSkewTriangular n α)
    ⟨fun i ↦ if i.1 = 1 then 1 else 0⟩ fun a ↦ by
      ext i
      rw [TauCeti.SigmaDerivation.coe_zero, Pi.zero_apply, map_zero, add_zero,
        SkewTriangularMatrix.mul_coeff, SkewTriangularMatrix.mul_coeff]
      change _ = ∑ k : Fin (i.1 + 1), (constToSkewTriangular n α (α a)).coeff ⟨k.1, by omega⟩ *
        (α ^ k.1) (if i.1 - k.1 = 1 then (1 : R) else 0)
      by_cases hi1 : i.1 = 1
      · rw [Finset.sum_eq_single ⟨1, by omega⟩, Finset.sum_eq_single ⟨0, by omega⟩]
        · change (if (1 : ℕ) = 1 then (1 : R) else 0) *
              (α ^ 1) ((constToSkewTriangular n α a).coeff ⟨i.1 - 1, by omega⟩) =
            (constToSkewTriangular n α (α a)).coeff ⟨0, by omega⟩ *
              (α ^ 0) (if i.1 - 0 = 1 then (1 : R) else 0)
          simp [constToSkewTriangular, hi1]
        · intro k _ hk; have hk0 : k.1 ≠ 0 := fun h ↦ hk (Fin.ext h)
          simp [constToSkewTriangular, hk0]
        · intro h; exact False.elim (h (Finset.mem_univ _))
        · intro k _ hk; have hk1 : k.1 ≠ 1 := fun h ↦ hk (Fin.ext h); simp [hk1]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
        · intro k _; by_cases hk0 : k.1 = 0 <;> simp [constToSkewTriangular, hk0, hi1]
        · intro k _
          by_cases hk1 : k.1 = 1
          · have hk_le : k.1 ≤ i.1 := Nat.lt_succ_iff.mp k.isLt
            simp [constToSkewTriangular, hk1, show i.1 - 1 ≠ 0 by omega]
          · simp [hk1]

private lemma oreToSkewTriangular_coeff {n : ℕ} {R : Type*} [Ring R] (α : R →+* R)
    (p : TauCeti.OreExtension α.toIntAlgHom (0 : TauCeti.SigmaDerivation α.toIntAlgHom))
    (i : Fin n) : (oreToSkewTriangular n α p).coeff i = p.coeff i.1 := by
  induction p using TauCeti.OreExtension.induction_on with
  | zero => simp
  | add m a p _ _ ih =>
    rw [map_add, TauCeti.OreExtension.coeff_add, SkewTriangularMatrix.add_coeff, ih,
      ← TauCeti.OreExtension.C_mul_X_pow_eq_monomial, map_mul, map_pow,
      TauCeti.OreExtension.coeff_C_mul, TauCeti.OreExtension.X_pow_eq_monomial,
      TauCeti.OreExtension.coeff_monomial]
    simp only [oreToSkewTriangular, TauCeti.OreExtension.lift_C, TauCeti.OreExtension.lift_X]
    have hmul : (constToSkewTriangular n α a *
        (⟨fun j : Fin n ↦ if j.1 = 1 then (1 : R) else 0⟩ : SkewTriangularMatrix n R α) ^
          m).coeff i = if m = i.1 then a else 0 := by
      rw [SkewTriangularMatrix.mul_coeff, Finset.sum_eq_single ⟨0, Nat.succ_pos i.1⟩]
      · simp [constToSkewTriangular, skewTriangular_X_pow_coeff, eq_comm]
      · intro k _ hk; have hk0 : k.1 ≠ 0 := fun h ↦ hk (Fin.ext h)
        simp [constToSkewTriangular, hk0]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [hmul]; by_cases hmi : m = i.1 <;> simp [hmi]

/-- Explicit ring isomorphism between the truncated Ore polynomial ring `R[x; α] ⧸ (x ^ n)`
and `SkewTriangularMatrix n R α`. -/
noncomputable def oreQuotientSpanXPowEquivSkewTriangular {R : Type*} [Ring R] {n : ℕ}
    (α : R →+* R) :
    (TauCeti.OreExtension α.toIntAlgHom (0 : TauCeti.SigmaDerivation α.toIntAlgHom) ⧸
      TwoSidedIdeal.span ({(TauCeti.OreExtension.X :
        TauCeti.OreExtension α.toIntAlgHom (0 : TauCeti.SigmaDerivation α.toIntAlgHom)) ^ n} :
        Set _)) ≃+* SkewTriangularMatrix n R α := by
  let S := TauCeti.OreExtension α.toIntAlgHom (0 : TauCeti.SigmaDerivation α.toIntAlgHom)
  let I : TwoSidedIdeal S := TwoSidedIdeal.span ({(TauCeti.OreExtension.X : S) ^ n} : Set S)
  have hker : TwoSidedIdeal.ker (oreToSkewTriangular n α).toNonUnitalRingHom = I := by
    refine le_antisymm ?_ (TwoSidedIdeal.span_le.mpr ?_)
    · intro p hp; rw [TwoSidedIdeal.mem_ker] at hp; change oreToSkewTriangular n α p = 0 at hp
      have hcoeff : ∀ k < n, p.coeff k = 0 := fun k hk ↦ by
        simpa [oreToSkewTriangular_coeff] using
          congrArg (fun M : SkewTriangularMatrix n R α ↦ M.coeff ⟨k, hk⟩) hp
      let q : S := ∑ k ∈ p.toFinsupp.support, TauCeti.OreExtension.monomial (k - n) (p.coeff k)
      have hmul : q * TauCeti.OreExtension.X ^ n = p := by
        rw [Finset.sum_mul]
        calc ∑ k ∈ p.toFinsupp.support,
              TauCeti.OreExtension.monomial (k - n) (p.coeff k) * TauCeti.OreExtension.X ^ n
            = ∑ k ∈ p.toFinsupp.support, TauCeti.OreExtension.monomial k (p.coeff k) := by
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              have hnk : n ≤ k := by
                by_contra hlt; exact (Finsupp.mem_support_iff.mp hk)
                  (by rw [← TauCeti.OreExtension.coeff_def]; exact hcoeff k (not_le.mp hlt))
              rw [← TauCeti.OreExtension.C_mul_X_pow_eq_monomial, mul_assoc, ← pow_add,
                Nat.sub_add_cancel hnk, TauCeti.OreExtension.C_mul_X_pow_eq_monomial]
          _ = p := TauCeti.OreExtension.sum_monomial_eq p
      rw [← hmul]
      exact TwoSidedIdeal.mul_mem_left _ q _ (TwoSidedIdeal.subset_span (Set.mem_singleton _))
    · intro p hp; rw [Set.mem_singleton_iff] at hp; subst hp
      rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker]
      change oreToSkewTriangular n α ((TauCeti.OreExtension.X : S) ^ n) = 0; ext i
      rw [oreToSkewTriangular_coeff, TauCeti.OreExtension.X_pow_eq_monomial,
        TauCeti.OreExtension.coeff_monomial, ite_eq_right (by omega),
        SkewTriangularMatrix.zero_coeff]
  refine (TwoSidedIdeal.quotEquivOfEq hker.symm).trans
    (TwoSidedIdeal.quotientKerEquivOfRightInverse
      (f := (oreToSkewTriangular n α).toNonUnitalRingHom)
      (g := fun M ↦ ∑ i : Fin n, TauCeti.OreExtension.monomial i.1 (M.coeff i)) fun M ↦ ?_)
  change oreToSkewTriangular n α (∑ i : Fin n, TauCeti.OreExtension.monomial i.1 (M.coeff i)) = M
  ext j
  rw [oreToSkewTriangular_coeff, TauCeti.OreExtension.finsetSum_coeff, Finset.sum_eq_single j]
  · simp
  · intro k _ hk; have hne : k.1 ≠ j.1 := fun h ↦ hk (Fin.ext h); simp [hne]
  · intro hj; exact False.elim (hj (Finset.mem_univ _))

private noncomputable def spsToSkewTriangular (n : ℕ) {R : Type*} [Ring R] (α : R →+* R) :
    SkewPowerSeries R (Multiplicative ℕ) (powersHom (R →+* R) α) →+*
      SkewTriangularMatrix n R α where
  toFun f := ⟨fun i ↦ f.coeff (Multiplicative.ofAdd i.1)⟩
  map_one' := by
    ext i; dsimp; rw [SkewTriangularMatrix.one_coeff]
    by_cases hi : i.1 = 0
    · simp [hi, ofAdd_zero]
    · simp only [ite_eq_right hi]
      exact SkewPowerSeries.coeff_one_of_ne (ω := powersHom (R →+* R) α)
        (fun h ↦ hi (by simpa [toAdd_ofAdd] using congrArg Multiplicative.toAdd h))
  map_mul' f g := by
    ext i; change (f * g).coeff (Multiplicative.ofAdd i.1) = ∑ k : Fin (i.1 + 1),
      f.coeff (Multiplicative.ofAdd k.1) * (α ^ k.1) (g.coeff (Multiplicative.ofAdd (i.1 - k.1)))
    rw [SkewPowerSeries.coeff_mul]
    let T : Finset (Multiplicative ℕ × Multiplicative ℕ) := Finset.univ.image
      fun k : Fin (i.1 + 1) ↦ (Multiplicative.ofAdd k.1, Multiplicative.ofAdd (i.1 - k.1))
    have hsub : f.mulAntidiagonal g (Multiplicative.ofAdd i.1) ⊆ T := fun uv huv ↦ by
      rw [SkewPowerSeries.mem_mulAntidiagonal] at huv
      have hadd : uv.1.toAdd + uv.2.toAdd = i.1 := by
        simpa [← toAdd_mul] using congrArg Multiplicative.toAdd huv.2.2
      rw [Finset.mem_image]
      exact ⟨⟨uv.1.toAdd, Nat.lt_succ_of_le (by omega)⟩, Finset.mem_univ _,
        Prod.ext rfl (Multiplicative.toAdd.injective (by dsimp; omega))⟩
    rw [Finset.sum_subset hsub]
    · rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [powersHom_apply, toAdd_ofAdd]
      · intro _ _ _ _ heq
        exact Fin.ext (congrArg (fun p : Multiplicative ℕ × Multiplicative ℕ ↦ p.1.toAdd) heq)
    · intro uv hT hnot; rw [SkewPowerSeries.mem_mulAntidiagonal] at hnot
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hT
      have hk_le : k.1 ≤ i.1 := Nat.lt_succ_iff.mp k.isLt
      have hmul : Multiplicative.ofAdd k.1 * Multiplicative.ofAdd (i.1 - k.1) =
          Multiplicative.ofAdd i.1 := by rw [← ofAdd_add]; congr 1; omega
      by_cases hf : f.coeff (Multiplicative.ofAdd k.1) = 0
      · rw [hf, zero_mul]
      · have hg : g.coeff (Multiplicative.ofAdd (i.1 - k.1)) = 0 := by
          by_contra hg'; exact hnot ⟨hf, hg', hmul⟩
        rw [powersHom_apply, toAdd_ofAdd]
        change f.coeff _ * (α ^ k.1) (g.coeff (Multiplicative.ofAdd (i.1 - k.1))) = 0
        rw [hg, map_zero, mul_zero]
  map_zero' := by ext i; rfl
  map_add' _ _ := by ext i; rfl

/-- Explicit ring isomorphism between the truncated skew power series ring
`R⟦x; α⟧ ⧸ (x ^ n)` and `SkewTriangularMatrix n R α`. -/
noncomputable def spsQuotientSpanXPowEquivSkewTriangular {R : Type*} [Ring R] {n : ℕ}
    (α : R →+* R) :
    (SkewPowerSeries R (Multiplicative ℕ) (powersHom (R →+* R) α) ⧸
      TwoSidedIdeal.span ({SkewPowerSeries.monomialOne (Multiplicative.ofAdd 1) ^ n} :
        Set (SkewPowerSeries R (Multiplicative ℕ) (powersHom (R →+* R) α)))) ≃+*
      SkewTriangularMatrix n R α := by
  let ω := powersHom (R →+* R) α
  let S := SkewPowerSeries R (Multiplicative ℕ) ω
  let x : S := SkewPowerSeries.monomialOne (Multiplicative.ofAdd 1)
  let I : TwoSidedIdeal S := TwoSidedIdeal.span ({x ^ n} : Set S)
  have hxn : x ^ n = SkewPowerSeries.monomialOne (Multiplicative.ofAdd n) := by
    have hpow : ∀ m : ℕ, x ^ m = SkewPowerSeries.monomialOne (Multiplicative.ofAdd m) := fun m ↦ by
      induction m with
      | zero => rw [pow_zero, ofAdd_zero, map_one]
      | succ m ih => rw [pow_succ, ih, ← map_mul, ← ofAdd_add]
    exact hpow n
  have hker : TwoSidedIdeal.ker (spsToSkewTriangular n α).toNonUnitalRingHom = I := by
    refine le_antisymm ?_ (TwoSidedIdeal.span_le.mpr ?_)
    · intro f hf; rw [TwoSidedIdeal.mem_ker] at hf; change spsToSkewTriangular n α f = 0 at hf
      have hcoeff : ∀ k < n, f.coeff (Multiplicative.ofAdd k) = 0 := fun k hk ↦ by
        simpa [spsToSkewTriangular] using
          congrArg (fun M : SkewTriangularMatrix n R α ↦ M.coeff ⟨k, hk⟩) hf
      let g : S :=
        { coeff := fun s ↦ f.coeff (Multiplicative.ofAdd (s.toAdd + n))
          isPWO_support' := (f.isPWO_support.image_of_monotone
            (f := fun t : Multiplicative ℕ ↦ Multiplicative.ofAdd (t.toAdd - n))
            (fun _ _ hab ↦ Nat.sub_le_sub_right hab n)).mono fun s hs ↦
              ⟨Multiplicative.ofAdd (s.toAdd + n), hs, by
                change Multiplicative.ofAdd ((Multiplicative.ofAdd (s.toAdd + n)).toAdd - n) = s
                rw [toAdd_ofAdd, Nat.add_sub_cancel, ofAdd_toAdd]⟩ }
      have hmul : g * x ^ n = f := by
        rw [hxn]; ext s
        rw [show SkewPowerSeries.monomialOne (Multiplicative.ofAdd n) =
            (SkewPowerSeries.single (Multiplicative.ofAdd n) (1 : R) : S) from rfl,
          SkewPowerSeries.coeff_mul_of_subset g.isPWO_support
            (Set.isPWO_singleton (Multiplicative.ofAdd n)) Set.Subset.rfl
            (SkewPowerSeries.support_single_subset _ _) s]
        by_cases hsn : s.toAdd < n
        · rw [show f.coeff s = f.coeff (Multiplicative.ofAdd s.toAdd) from rfl, hcoeff s.toAdd hsn]
          refine Finset.sum_eq_zero fun uv huv ↦ ?_
          rw [Finset.mem_mulAntidiagonal, Set.mem_singleton_iff] at huv
          have hadd : uv.1.toAdd + uv.2.toAdd = s.toAdd := by
            simpa [← toAdd_mul] using congrArg Multiplicative.toAdd huv.2.2
          have h2 : uv.2.toAdd = n := congrArg Multiplicative.toAdd huv.2.1; omega
        · have hge : n ≤ s.toAdd := not_lt.mp hsn
          let u : Multiplicative ℕ := Multiplicative.ofAdd (s.toAdd - n)
          refine (Finset.sum_eq_single (u, Multiplicative.ofAdd n) ?_ ?_).trans ?_
          · intro uv huv hne
            rw [Finset.mem_mulAntidiagonal, Set.mem_singleton_iff] at huv
            have hadd : uv.1.toAdd + uv.2.toAdd = s.toAdd := by
              simpa [← toAdd_mul] using congrArg Multiplicative.toAdd huv.2.2
            have h2 : uv.2.toAdd = n := congrArg Multiplicative.toAdd huv.2.1
            exact False.elim (hne (Prod.ext (Multiplicative.toAdd.injective
              (by dsimp [u]; omega)) huv.2.1))
          · intro hnot; rw [Finset.mem_mulAntidiagonal] at hnot
            have hm1 : u * Multiplicative.ofAdd n = s := by
              change Multiplicative.ofAdd (s.toAdd - n) * Multiplicative.ofAdd n = s
              rw [← ofAdd_add, Nat.sub_add_cancel hge]; rfl
            have hg0 : g.coeff u = 0 := by by_contra hgne; exact hnot ⟨hgne, rfl, hm1⟩
            simp [hg0]
          · rw [SkewPowerSeries.coeff_single_same, map_one, mul_one]
            change f.coeff (Multiplicative.ofAdd ((s.toAdd - n) + n)) = f.coeff s
            rw [Nat.sub_add_cancel hge]; rfl
      rw [← hmul]
      exact TwoSidedIdeal.mul_mem_left _ g _ (TwoSidedIdeal.subset_span (Set.mem_singleton _))
    · intro p hp; rw [Set.mem_singleton_iff] at hp; subst hp
      rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker]
      change spsToSkewTriangular n α (x ^ n) = 0; rw [hxn]; ext i
      change (SkewPowerSeries.monomialOne (Multiplicative.ofAdd n) : S).coeff
        (Multiplicative.ofAdd i.1) = 0
      rw [SkewPowerSeries.coeff_monomialOne_of_ne]
      intro h; have hlt : i.1 = n := congrArg Multiplicative.toAdd h; omega
  refine (TwoSidedIdeal.quotEquivOfEq hker.symm).trans
    (TwoSidedIdeal.quotientKerEquivOfRightInverse
      (f := (spsToSkewTriangular n α).toNonUnitalRingHom)
      (g := fun M ↦ ∑ i : Fin n, SkewPowerSeries.single (Multiplicative.ofAdd i.1) (M.coeff i))
      fun M ↦ ?_)
  change spsToSkewTriangular n α
    (∑ i : Fin n, SkewPowerSeries.single (Multiplicative.ofAdd i.1) (M.coeff i)) = M
  ext j
  change (∑ i : Fin n, SkewPowerSeries.single (Multiplicative.ofAdd i.1) (M.coeff i) : S).coeff
    (Multiplicative.ofAdd j.1) = M.coeff j
  have hsum : ∀ (s : Finset (Fin n)) (F : Fin n → S) (t : Multiplicative ℕ),
      (∑ i ∈ s, F i).coeff t = ∑ i ∈ s, (F i).coeff t := fun s F t ↦ by
    classical
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, SkewPowerSeries.coeff_add, ih]
  rw [hsum, Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    exact SkewPowerSeries.coeff_single_of_ne (ω := ω)
      (fun h ↦ hk (Fin.ext (congrArg Multiplicative.toAdd h).symm)) (M.coeff k)
  · intro hj; exact False.elim (hj (Finset.mem_univ _))

/-- For `1 ≤ n`, `R` is GWNC if and only if `SkewTriangularMatrix n R α` is GWNC. -/
theorem isGWNCRing_iff_skewTriangularMatrix {R : Type*} [Ring R] {n : ℕ} (hn : 1 ≤ n)
    (α : R →+* R) :
    IsGWNCRing R ↔ IsGWNCRing (SkewTriangularMatrix n R α) := by
  symm; let i0 : Fin n := ⟨0, hn⟩
  let f : SkewTriangularMatrix n R α →+* R :=
    { toFun := fun M ↦ M.coeff i0, map_one' := rfl,
      map_mul' := fun M N ↦ by
        rw [SkewTriangularMatrix.mul_coeff]
        change (∑ k : Fin (0 + 1), M.coeff ⟨k.1, _⟩ * (α ^ k.1) (N.coeff ⟨0 - k.1, _⟩)) =
          M.coeff i0 * N.coeff i0
        simp [i0],
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  refine isGWNCRing_iff_of_section_of_ker_isNil f
    (fun r ↦ ⟨fun i ↦ if i.1 = 0 then r else 0⟩)
    (fun r ↦ by change (if (0 : ℕ) = 0 then r else 0) = r; simp) fun M hM ↦ ?_
  have h0 : M.coeff i0 = 0 := RingHom.mem_ker.mp hM
  have hpow : ∀ (m : ℕ) (i : Fin n), i.1 < m → (M ^ m).coeff i = 0 := fun m ↦ by
    induction m with
    | zero => intro i hi; omega
    | succ m ih =>
      intro i hi; have hi_lt : i.1 < n := i.isLt
      rw [pow_succ', SkewTriangularMatrix.mul_coeff]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hk_le : k.1 ≤ i.1 := Nat.lt_succ_iff.mp k.isLt
      by_cases hk0 : k.1 = 0
      · have hk_eq : (⟨k.1, by omega⟩ : Fin n) = i0 := Fin.ext hk0
        rw [hk_eq, h0, zero_mul]
      · rw [ih ⟨i.1 - k.1, by omega⟩ (show i.1 - k.1 < m by omega), map_zero, mul_zero]
  exact ⟨n, by ext i; exact hpow n i i.isLt⟩

/-- Three-way equivalence between `IsGWNCRing R`, `IsGWNCRing (R[x; α] ⧸ (x ^ n))`, and
`IsGWNCRing (R⟦x; α⟧ ⧸ (x ^ n))` for `1 ≤ n`. -/
theorem isGWNCRing_skewPolynomial_quotient_tfae {R : Type*} [Ring R] {n : ℕ} (hn : 1 ≤ n)
    (α : R →+* R) :
    List.TFAE
      [IsGWNCRing R,
        IsGWNCRing
          (TauCeti.OreExtension α.toIntAlgHom (0 : TauCeti.SigmaDerivation α.toIntAlgHom) ⧸
            TwoSidedIdeal.span ({(TauCeti.OreExtension.X :
              TauCeti.OreExtension α.toIntAlgHom (0 : TauCeti.SigmaDerivation α.toIntAlgHom)) ^ n} :
              Set _)),
        IsGWNCRing
          (SkewPowerSeries R (Multiplicative ℕ) (powersHom (R →+* R) α) ⧸
            TwoSidedIdeal.span ({SkewPowerSeries.monomialOne (Multiplicative.ofAdd 1) ^ n} :
              Set (SkewPowerSeries R (Multiplicative ℕ) (powersHom (R →+* R) α))))] := by
  tfae_have 1 ↔ 2 := (isGWNCRing_iff_skewTriangularMatrix hn α).trans
    (isGWNCRing_iff_of_ringEquiv (oreQuotientSpanXPowEquivSkewTriangular (n := n) α).symm)
  tfae_have 1 ↔ 3 := (isGWNCRing_iff_skewTriangularMatrix hn α).trans
    (isGWNCRing_iff_of_ringEquiv (spsQuotientSpanXPowEquivSkewTriangular (n := n) α).symm)
  tfae_finish

end SkewTriangularSection

/-! ### Constant-Diagonal Triangular Matrices and Bivariate Truncated Polynomial Rings -/

section ConstDiagAndBivariate

/-- The `(S_n(R), S_n(R))`-bimodule `L_n(R)` of `n × 1` last-column vectors (`main.tex`
lines 655–678), with left action by `Matrix.constDiagUpperTriangularSubring n R` via
`Matrix.mulVec` and right action via multiplication by the common diagonal entry. -/
@[ext]
structure LastColBimodule (n : ℕ) (R : Type*) where
  /-- Entry at row `i : Fin n` of the last column. -/
  col : Fin n → R

namespace LastColBimodule

variable {n : ℕ} {R : Type*}

/-- Zero vector in `LastColBimodule n R`. -/
instance instZero [Zero R] : Zero (LastColBimodule n R) := ⟨⟨0⟩⟩
/-- Inhabited instance on `LastColBimodule n R`. -/
instance instInhabited [Zero R] : Inhabited (LastColBimodule n R) := ⟨0⟩
/-- Entrywise addition on `LastColBimodule n R`. -/
instance instAdd [Add R] : Add (LastColBimodule n R) := ⟨fun v w ↦ ⟨v.col + w.col⟩⟩
/-- Entrywise negation on `LastColBimodule n R`. -/
instance instNeg [Neg R] : Neg (LastColBimodule n R) := ⟨fun v ↦ ⟨-v.col⟩⟩
/-- Entrywise subtraction on `LastColBimodule n R`. -/
instance instSub [Sub R] : Sub (LastColBimodule n R) := ⟨fun v w ↦ ⟨v.col - w.col⟩⟩

/-- Entry of `0 : LastColBimodule n R`. -/
@[simp, grind =] theorem zero_col [Zero R] (i : Fin n) : (0 : LastColBimodule n R).col i = 0 := rfl
/-- Entry of a sum in `LastColBimodule n R`. -/
@[simp, grind =] theorem add_col [Add R] (v w : LastColBimodule n R) (i : Fin n) :
    (v + w).col i = v.col i + w.col i := rfl
/-- Entry of a negation in `LastColBimodule n R`. -/
@[simp, grind =] theorem neg_col [Neg R] (v : LastColBimodule n R) (i : Fin n) :
    (-v).col i = -v.col i := rfl
/-- Entry of a difference in `LastColBimodule n R`. -/
@[simp, grind =] theorem sub_col [Sub R] (v w : LastColBimodule n R) (i : Fin n) :
    (v - w).col i = v.col i - w.col i := rfl

/-- Entrywise additive commutative group structure on `LastColBimodule n R`. -/
instance instAddCommGroup [AddCommGroup R] : AddCommGroup (LastColBimodule n R) where
  add_assoc _ _ _ := congrArg mk (add_assoc _ _ _)
  zero_add _ := congrArg mk (zero_add _)
  add_zero _ := congrArg mk (add_zero _)
  nsmul m v := ⟨m • v.col⟩
  nsmul_zero _ := congrArg mk (zero_nsmul _)
  nsmul_succ m _ := congrArg mk (succ_nsmul _ m)
  zsmul m v := ⟨m • v.col⟩
  zsmul_zero' _ := congrArg mk (zero_zsmul _)
  zsmul_succ' m _ := congrArg mk (SubNegMonoid.zsmul_succ' m _)
  zsmul_neg' m _ := congrArg mk (SubNegMonoid.zsmul_neg' m _)
  sub_eq_add_neg _ _ := congrArg mk (sub_eq_add_neg _ _)
  neg_add_cancel _ := congrArg mk (neg_add_cancel _)
  add_comm _ _ := congrArg mk (add_comm _ _)

/-- Left `Matrix.constDiagUpperTriangularSubring n R`-module action on `LastColBimodule n R` via
matrix-vector multiplication `Matrix.mulVec`. -/
instance instLeftModule [Ring R] :
    Module (Matrix.constDiagUpperTriangularSubring n R) (LastColBimodule n R) where
  smul A v := ⟨A • v.col⟩
  one_smul v := congrArg mk (one_smul _ v.col)
  mul_smul A B v := congrArg mk (mul_smul A B v.col)
  zero_smul v := congrArg mk (zero_smul _ v.col)
  add_smul A B v := congrArg mk (add_smul A B v.col)
  smul_zero A := congrArg mk (smul_zero A)
  smul_add A v w := congrArg mk (smul_add A v.col w.col)

/-- Right `Matrix.constDiagUpperTriangularSubring n R`-module action on `LastColBimodule n R` via
the common diagonal scalar. -/
instance instRightModule [Ring R] :
    Module (Matrix.constDiagUpperTriangularSubring n R)ᵐᵒᵖ (LastColBimodule n R) where
  smul B v :=
    ⟨fun i ↦ v.col i * B.unop.1 ⟨0, Nat.zero_lt_of_lt i.isLt⟩ ⟨0, Nat.zero_lt_of_lt i.isLt⟩⟩
  one_smul v := by ext i; change v.col i * (1 : Matrix (Fin n) (Fin n) R) _ _ = v.col i; simp
  mul_smul A B v := by
    ext i; have hB := (Matrix.mem_constDiagUpperTriangularSubring.mp B.unop.2).1
    have hA := (Matrix.mem_constDiagUpperTriangularSubring.mp A.unop.2).1
    change v.col i * (B.unop.1 * A.unop.1) ⟨0, _⟩ ⟨0, _⟩ =
      v.col i * B.unop.1 ⟨0, _⟩ ⟨0, _⟩ * A.unop.1 ⟨0, _⟩ ⟨0, _⟩
    rw [Matrix.mul_apply_diag_of_isUpperTriangular hB hA ⟨0, _⟩, mul_assoc]
  zero_smul v := by ext i; change v.col i * (0 : Matrix (Fin n) (Fin n) R) _ _ = 0; simp
  add_smul A B v := by
    ext i
    change v.col i * (A.unop.1 + B.unop.1) _ _ = v.col i * A.unop.1 _ _ + v.col i * B.unop.1 _ _
    simp [mul_add]
  smul_zero B := by ext i; change (0 : R) * _ = 0; exact zero_mul _
  smul_add B v w := by
    ext i; change (v.col i + w.col i) * _ = v.col i * _ + w.col i * _; exact add_mul _ _ _

/-- Bimodule compatibility between the left matrix-vector action and right diagonal scalar action
of `Matrix.constDiagUpperTriangularSubring n R` on `LastColBimodule n R`. -/
instance instSMulCommClass [Ring R] :
    SMulCommClass (Matrix.constDiagUpperTriangularSubring n R)
      (Matrix.constDiagUpperTriangularSubring n R)ᵐᵒᵖ (LastColBimodule n R) where
  smul_comm A B v := by
    ext i; change Matrix.mulVec A.1 (fun k ↦ v.col k * B.unop.1 ⟨0, _⟩ ⟨0, _⟩) i =
      Matrix.mulVec A.1 v.col i * B.unop.1 ⟨0, _⟩ ⟨0, _⟩
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hdiag : B.unop.1 ⟨0, Nat.zero_lt_of_lt k.isLt⟩ ⟨0, Nat.zero_lt_of_lt k.isLt⟩ =
        B.unop.1 ⟨0, Nat.zero_lt_of_lt i.isLt⟩ ⟨0, Nat.zero_lt_of_lt i.isLt⟩ := rfl
    rw [hdiag, mul_assoc]

end LastColBimodule

/-- Explicit recursive ring isomorphism
`S_{n+1}(R) ≃+* TrivSqZeroExt (S_n(R)) (L_n(R))` for `[NeZero n]`. -/
def constDiagUpperTriangularEquivTrivSqZeroExt {R : Type*} [Ring R] (n : ℕ) [NeZero n] :
    Matrix.constDiagUpperTriangularSubring (n + 1) R ≃+*
      TrivSqZeroExt (Matrix.constDiagUpperTriangularSubring n R) (LastColBimodule n R) where
  toFun M := let hM := Matrix.mem_constDiagUpperTriangularSubring.mp M.2
    (⟨Matrix.of fun i j : Fin n ↦ M.1 i.castSucc j.castSucc,
      Matrix.mem_constDiagUpperTriangularSubring.mpr
        ⟨fun _ _ hji ↦ hM.1 (Fin.castSucc_lt_castSucc_iff.mpr hji),
         fun i j ↦ hM.2 i.castSucc j.castSucc⟩⟩, ⟨fun i ↦ M.1 i.castSucc (Fin.last n)⟩)
  invFun z := let hz := Matrix.mem_constDiagUpperTriangularSubring.mp z.fst.2
    ⟨Matrix.of fun i j : Fin (n + 1) ↦ if hi : i.1 < n then
        if hj : j.1 < n then z.fst.1 ⟨i.1, hi⟩ ⟨j.1, hj⟩ else z.snd.col ⟨i.1, hi⟩
      else if hj : j.1 < n then 0 else z.fst.1 0 0,
      Matrix.mem_constDiagUpperTriangularSubring.mpr ⟨fun i j hji ↦ by
        change (if hi : i.1 < n then _ else _) = 0; have hlt : j.1 < i.1 := hji
        by_cases hi : i.1 < n
        · rw [dite_eq_left hi, dite_eq_left (by omega : j.1 < n)]; exact hz.1 (Fin.mk_lt_mk.mpr hlt)
        · rw [dite_eq_right hi, dite_eq_left (by omega : j.1 < n)],
        fun i j ↦ by
        have hdiag (k : Fin (n + 1)) : Matrix.of (fun i j : Fin (n + 1) ↦ if hi : i.1 < n then
            if hj : j.1 < n then z.fst.1 ⟨i.1, hi⟩ ⟨j.1, hj⟩ else z.snd.col ⟨i.1, hi⟩
            else if hj : j.1 < n then 0 else z.fst.1 0 0) k k = z.fst.1 0 0 := by
          rw [Matrix.of_apply]; by_cases hk : k.1 < n
          · rw [dite_eq_left hk, dite_eq_left hk]; exact hz.2 ⟨k.1, hk⟩ 0
          · rw [dite_eq_right hk, dite_eq_right hk]
        exact (hdiag i).trans (hdiag j).symm⟩⟩
  left_inv M := by
    ext i j; have hM := Matrix.mem_constDiagUpperTriangularSubring.mp M.2
    have hi_lt : i.1 < n + 1 := i.isLt; have hj_lt : j.1 < n + 1 := j.isLt
    change (if hi : i.1 < n then _ else _) = M.1 i j; by_cases hi : i.1 < n
    · by_cases hj : j.1 < n
      · rw [dite_eq_left hi, dite_eq_left hj]; rfl
      · rw [dite_eq_left hi, dite_eq_right hj,
          show j = Fin.last n from Fin.ext (by dsimp; omega)]; rfl
    · have hi_last : i = Fin.last n := Fin.ext (by dsimp; omega); by_cases hj : j.1 < n
      · rw [dite_eq_right hi, dite_eq_left hj]
        exact (hM.1 (by exact Fin.lt_def.mpr (by omega) : j < i)).symm
      · rw [dite_eq_right hi, dite_eq_right hj, hi_last,
          show j = Fin.last n from Fin.ext (by dsimp; omega)]; exact hM.2 0 (Fin.last n)
  right_inv z := by
    refine TrivSqZeroExt.ext (Subtype.ext ?_) (LastColBimodule.ext ?_)
    · ext i j; dsimp; split_ifs with h1 h2
      · rfl
      · exact False.elim (h2 j.isLt)
      · exact False.elim (h1 i.isLt)
      · exact False.elim (h1 i.isLt)
    · ext i; dsimp; split_ifs with h1 h2
      · exact False.elim (Nat.lt_irrefl n h2)
      · rfl
      · exact False.elim (h1 i.isLt)
      · exact False.elim (h1 i.isLt)
  map_mul' M N := by
    have hN := Matrix.mem_constDiagUpperTriangularSubring.mp N.2
    refine TrivSqZeroExt.ext (Subtype.ext ?_) (LastColBimodule.ext ?_)
    · ext i j; change (M.1 * N.1) i.castSucc j.castSucc =
        ∑ k : Fin n, M.1 i.castSucc k.castSucc * N.1 k.castSucc j.castSucc
      have h0 : N.1 (Fin.last n) j.castSucc = 0 := hN.1 (Fin.castSucc_lt_last j)
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc, h0, mul_zero, add_zero]
    · ext i; change (M.1 * N.1) i.castSucc (Fin.last n) =
        (∑ k : Fin n, M.1 i.castSucc k.castSucc * N.1 k.castSucc (Fin.last n)) +
          M.1 i.castSucc (Fin.last n) * N.1 0 0
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc, hN.2 (Fin.last n) 0]
  map_add' _ _ := rfl

/-- For `n ≥ 1`, `Matrix.constDiagUpperTriangularSubring n R` is GWNC if and only if `R` is GWNC. -/
theorem isGWNCRing_constDiagUpperTriangular_iff_of_pos {R : Type*} [Ring R] {n : ℕ}
    (hn : 1 ≤ n) : IsGWNCRing (Matrix.constDiagUpperTriangularSubring n R) ↔ IsGWNCRing R :=
  isGWNCRing_subring_matrix_iff hn (Matrix.constDiagUpperTriangularSubring n R)
    (fun _ hA ↦ Matrix.mem_constDiagUpperTriangularSubring.mp hA)
    fun r ↦ Matrix.diagonal_const_mem_constDiagUpperTriangularSubring r

/-- For `n ≥ 2`, `Matrix.constDiagUpperTriangularSubring n R` is GWNC if and only if `R` is GWNC. -/
theorem isGWNCRing_constDiagUpperTriangular_iff {R : Type*} [Ring R] {n : ℕ} (hn : 2 ≤ n) :
    IsGWNCRing (Matrix.constDiagUpperTriangularSubring n R) ↔ IsGWNCRing R :=
  isGWNCRing_constDiagUpperTriangular_iff_of_pos (le_trans (by decide : 1 ≤ 2) hn)

/-- The noncommutative truncated bivariate quotient `R⟨x, y | x ^ n = y * x = y ^ m = 0⟩`. -/
abbrev NoncommTruncatedXY (n m : ℕ) (R : Type*) [Ring R] : Type _ :=
  MonoidAlgebra R (FreeMonoid (Fin 2)) ⧸ TwoSidedIdeal.span
    ({MonoidAlgebra.single (FreeMonoid.of 0) (1 : R) ^ n,
      MonoidAlgebra.single (FreeMonoid.of 1) (1 : R) *
        MonoidAlgebra.single (FreeMonoid.of 0) (1 : R),
      MonoidAlgebra.single (FreeMonoid.of 1) (1 : R) ^ m} :
      Set (MonoidAlgebra R (FreeMonoid (Fin 2))))

private lemma list_fin2_dichotomy (l : List (Fin 2)) :
    (∃ l₁ l₂ : List (Fin 2), l = l₁ ++ [1, 0] ++ l₂) ∨
      (∃ a b : ℕ, l = List.replicate a 0 ++ List.replicate b 1) := by
  induction l with
  | nil => exact Or.inr ⟨0, 0, rfl⟩
  | cons x xs ih =>
    rcases ih with ⟨l₁, l₂, rfl⟩ | ⟨a, b, rfl⟩
    · exact Or.inl ⟨x :: l₁, l₂, rfl⟩
    · fin_cases x
      · exact Or.inr ⟨a + 1, b, rfl⟩
      · cases a with
        | zero => exact Or.inr ⟨0, b + 1, rfl⟩
        | succ a' => exact Or.inl ⟨[], List.replicate a' 0 ++ List.replicate b 1, rfl⟩

private lemma freeMonoid_single_one_mem_of_le {R : Type*} [Ring R] {n m : ℕ}
    (w : FreeMonoid (Fin 2)) (hw : n + m ≤ w.toList.length) :
    MonoidAlgebra.single w (1 : R) ∈ TwoSidedIdeal.span
      ({MonoidAlgebra.single (FreeMonoid.of 0) (1 : R) ^ n,
        MonoidAlgebra.single (FreeMonoid.of 1) (1 : R) *
          MonoidAlgebra.single (FreeMonoid.of 0) (1 : R),
        MonoidAlgebra.single (FreeMonoid.of 1) (1 : R) ^ m} :
        Set (MonoidAlgebra R (FreeMonoid (Fin 2)))) := by
  let I : TwoSidedIdeal (MonoidAlgebra R (FreeMonoid (Fin 2))) := TwoSidedIdeal.span
    ({MonoidAlgebra.single (FreeMonoid.of 0) (1 : R) ^ n,
      MonoidAlgebra.single (FreeMonoid.of 1) (1 : R) *
        MonoidAlgebra.single (FreeMonoid.of 0) (1 : R),
      MonoidAlgebra.single (FreeMonoid.of 1) (1 : R) ^ m} :
      Set (MonoidAlgebra R (FreeMonoid (Fin 2))))
  have hsingle_append (u v : List (Fin 2)) :
      MonoidAlgebra.single (FreeMonoid.ofList (u ++ v)) (1 : R) =
        MonoidAlgebra.single (FreeMonoid.ofList u) 1 *
          MonoidAlgebra.single (FreeMonoid.ofList v) 1 := by
    rw [FreeMonoid.ofList_append, MonoidAlgebra.single_mul_single, one_mul]
  have hsingle_rep (c : Fin 2) (k : ℕ) :
      MonoidAlgebra.single (FreeMonoid.ofList (List.replicate k c)) (1 : R) =
        MonoidAlgebra.single (FreeMonoid.of c) 1 ^ k := by
    induction k with
    | zero => rw [List.replicate_zero, FreeMonoid.ofList_nil, pow_zero, MonoidAlgebra.one_def]
    | succ k ih =>
      rw [List.replicate_succ, FreeMonoid.ofList_cons, pow_succ', ← ih,
        MonoidAlgebra.single_mul_single, one_mul]
  rcases list_fin2_dichotomy w.toList with ⟨l₁, l₂, hl⟩ | ⟨a, b, hl⟩
  · have hw_eq : w =
        FreeMonoid.ofList l₁ * (FreeMonoid.of 1 * FreeMonoid.of 0) * FreeMonoid.ofList l₂ := by
      rw [show FreeMonoid.ofList l₁ * (FreeMonoid.of 1 * FreeMonoid.of 0) * FreeMonoid.ofList l₂ =
          FreeMonoid.ofList (l₁ ++ [1, 0] ++ l₂) from rfl, ← hl, FreeMonoid.ofList_toList]
    have hm : MonoidAlgebra.single w (1 : R) = MonoidAlgebra.single (FreeMonoid.ofList l₁) 1 *
        (MonoidAlgebra.single (FreeMonoid.of 1) 1 * MonoidAlgebra.single (FreeMonoid.of 0) 1) *
        MonoidAlgebra.single (FreeMonoid.ofList l₂) 1 := by
      rw [hw_eq]; simp only [MonoidAlgebra.single_mul_single, one_mul]
    rw [hm]; exact I.mul_mem_right _ _ (I.mul_mem_left _ _
      (TwoSidedIdeal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
  · have hw_eq : w = FreeMonoid.ofList (List.replicate a 0 ++ List.replicate b 1) := by
      rw [← hl, FreeMonoid.ofList_toList]
    have hlen : n + m ≤ a + b := by simpa [hl] using hw
    rw [hw_eq]; by_cases ha : n ≤ a
    · rw [show List.replicate a (0 : Fin 2) = List.replicate n 0 ++ List.replicate (a - n) 0 from
          by rw [← List.replicate_add, Nat.add_sub_cancel' ha], List.append_assoc,
        hsingle_append, hsingle_rep]
      exact I.mul_mem_right _ _ (TwoSidedIdeal.subset_span (Set.mem_insert _ _))
    · have hb : m ≤ b := by omega
      rw [show List.replicate b (1 : Fin 2) = List.replicate (b - m) 1 ++ List.replicate m 1 from
          by rw [← List.replicate_add, Nat.sub_add_cancel hb], ← List.append_assoc,
        hsingle_append, hsingle_rep]
      exact I.mul_mem_left _ _ (TwoSidedIdeal.subset_span
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))))

/-- For `n, m ≥ 2`, `R⟨x, y | x ^ n = y * x = y ^ m = 0⟩` is GWNC if and only if `R` is GWNC. -/
theorem isGWNCRing_noncommTruncatedXY_iff {R : Type*} [Ring R] {n m : ℕ}
    (hn : 2 ≤ n) (hm : 2 ≤ m) : IsGWNCRing (NoncommTruncatedXY n m R) ↔ IsGWNCRing R := by
  let M := FreeMonoid (Fin 2)
  let I : TwoSidedIdeal (MonoidAlgebra R M) := TwoSidedIdeal.span
    ({MonoidAlgebra.single (FreeMonoid.of 0) (1 : R) ^ n,
      MonoidAlgebra.single (FreeMonoid.of 1) (1 : R) *
        MonoidAlgebra.single (FreeMonoid.of 0) (1 : R),
      MonoidAlgebra.single (FreeMonoid.of 1) (1 : R) ^ m} : Set (MonoidAlgebra R M))
  let ev : MonoidAlgebra R M →+* R :=
    { toFun := fun f ↦ f.coeff 1, map_one' := MonoidAlgebra.coeff_one_one,
      map_mul' := fun f g ↦ by
        classical
        rw [MonoidAlgebra.coeff_mul]
        have h1 (m₁ m₂ : M) : m₁ * m₂ = 1 ↔ m₁ = 1 ∧ m₂ = 1 := by
          refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ by rw [h1, h2, one_mul]⟩
          have hl : (m₁ * m₂).toList.length = 0 := by rw [h]; rfl
          rw [FreeMonoid.toList_mul, List.length_append] at hl
          exact ⟨FreeMonoid.ext (List.length_eq_zero_iff.mp (by omega)),
            FreeMonoid.ext (List.length_eq_zero_iff.mp (by omega))⟩
        simp only [h1]; rw [Finsupp.sum_eq_single 1]
        · rw [Finsupp.sum_eq_single 1] <;> simp_all
        · intro m₁ _ hm₁; simp [Finsupp.sum, hm₁]
        · intro _; simp
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have hev : ∀ p ∈ I, ev p = 0 := fun p hp ↦ (TwoSidedIdeal.mem_ker ev.toNonUnitalRingHom).mp <|
    (TwoSidedIdeal.span_le.mpr fun q hq ↦ by
      classical
      have hlen_pow (c : Fin 2) (k : ℕ) : (FreeMonoid.of c ^ k).toList.length = k := by
        induction k with | zero => simp | succ k ih => simp [pow_succ', ih]
      rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker]; rcases hq with rfl | rfl | hq
      · change (MonoidAlgebra.single (FreeMonoid.of (0 : Fin 2)) (1 : R) ^ n).coeff 1 = 0
        rw [MonoidAlgebra.single_pow, MonoidAlgebra.coeff_single, Finsupp.single_apply,
          ite_eq_right]
        intro h; have hl := congrArg (fun w : M ↦ w.toList.length) h; rw [hlen_pow] at hl
        simp at hl; omega
      · change (MonoidAlgebra.single (FreeMonoid.of (1 : Fin 2)) (1 : R) *
            MonoidAlgebra.single (FreeMonoid.of (0 : Fin 2)) (1 : R)).coeff 1 = 0
        rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.coeff_single, Finsupp.single_apply,
          ite_eq_right]
        intro h; have hl := congrArg (fun w : M ↦ w.toList.length) h; simp at hl
      · rw [Set.mem_singleton_iff] at hq; subst hq
        change (MonoidAlgebra.single (FreeMonoid.of (1 : Fin 2)) (1 : R) ^ m).coeff 1 = 0
        rw [MonoidAlgebra.single_pow, MonoidAlgebra.coeff_single, Finsupp.single_apply,
          ite_eq_right]
        intro h; have hl := congrArg (fun w : M ↦ w.toList.length) h; rw [hlen_pow] at hl
        simp at hl; omega) hp
  refine isGWNCRing_iff_of_section_of_ker_isNil (liftTwoSided I ev hev)
    (fun r ↦ TwoSidedIdeal.Quotient.mk I (MonoidAlgebra.single 1 r))
    (fun r ↦ by rw [liftTwoSided_mk]; change (MonoidAlgebra.single (1 : M) r).coeff 1 = r; simp)
    fun z hz ↦ ?_
  obtain ⟨p, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective I z
  have hp0 : p.coeff 1 = 0 := by rw [RingHom.mem_ker, liftTwoSided_mk] at hz; exact hz
  have hlen_pow : ∀ k : ℕ, ∀ w ∈ (p ^ k).coeff.support, k ≤ w.toList.length := fun k ↦ by
    induction k with
    | zero => intro w _; exact Nat.zero_le _
    | succ k ih =>
      intro w hw
      classical
      rw [pow_succ'] at hw
      have hnz : (p * p ^ k).coeff w ≠ 0 := Finsupp.mem_support_iff.mp hw
      rw [MonoidAlgebra.coeff_mul, Finsupp.sum] at hnz
      obtain ⟨u, hu, hu_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
      rw [Finsupp.sum] at hu_nz
      obtain ⟨v, hv, hv_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu_nz
      split_ifs at hv_nz with huv
      · have hu1 : u ≠ 1 := fun h ↦ (Finsupp.mem_support_iff.mp hu) (h ▸ hp0)
        have hne : u.toList.length ≠ 0 := fun hl ↦
          hu1 (FreeMonoid.ext (List.length_eq_zero_iff.mp hl))
        rw [← huv, FreeMonoid.toList_mul, List.length_append]; have := ih v hv; omega
      · exact False.elim (hv_nz rfl)
  refine ⟨n + m, ?_⟩
  rw [← TwoSidedIdeal.Quotient.coe_mkRingHom I, ← map_pow, TwoSidedIdeal.Quotient.coe_mkRingHom,
    TwoSidedIdeal.Quotient.eq_zero_iff_mem, ← MonoidAlgebra.sum_coeff_single (p ^ (n + m))]
  refine Finset.sum_induction (fun w ↦ MonoidAlgebra.single w ((p ^ (n + m)).coeff w))
    (· ∈ I) (fun _ _ ↦ I.add_mem) I.zero_mem fun w hw ↦ ?_
  rw [show MonoidAlgebra.single w ((p ^ (n + m)).coeff w) = MonoidAlgebra.single 1
      ((p ^ (n + m)).coeff w) * MonoidAlgebra.single w 1 from by
    rw [MonoidAlgebra.single_mul_single, one_mul, mul_one]]
  exact I.mul_mem_left _ _ (freeMonoid_single_one_mem_of_le w (hlen_pow (n + m) w hw))

/-- The commutative-variables truncated bivariate quotient `R[x, y | x ^ n = y ^ m = 0]`. -/
abbrev CommTruncatedXY (n m : ℕ) (R : Type*) [Ring R] : Type _ :=
  Polynomial (Polynomial R) ⧸ TwoSidedIdeal.span
    ({Polynomial.C ((Polynomial.X : Polynomial R) ^ n),
      (Polynomial.X : Polynomial (Polynomial R)) ^ m} : Set (Polynomial (Polynomial R)))

private def divCentralTwoSided {A : Type*} [Ring A] (I : TwoSidedIdeal A) (c : A)
    (hc : ∀ r : A, c * r = r * c) : TwoSidedIdeal A where
  ringCon :=
    { r := fun x y ↦ (x - y) * c ∈ I
      iseqv :=
        { refl := fun x ↦ by rw [sub_self, zero_mul]; exact I.zero_mem
          symm := fun {x y} h ↦ by
            rw [show (y - x) * c = -((x - y) * c) by noncomm_ring]; exact I.neg_mem h
          trans := fun {x y z} hxy hyz ↦ by
            rw [show (x - z) * c = (x - y) * c + (y - z) * c by noncomm_ring]
            exact I.add_mem hxy hyz }
      add' := fun {a₁ b₁ a₂ b₂} h₁ h₂ ↦ by
        rw [show (a₁ + a₂ - (b₁ + b₂)) * c = (a₁ - b₁) * c + (a₂ - b₂) * c by noncomm_ring]
        exact I.add_mem h₁ h₂
      mul' := fun {a₁ b₁ a₂ b₂} h₁ h₂ ↦ by
        have hsplit : (a₁ * a₂ - b₁ * b₂) * c =
            a₁ * ((a₂ - b₂) * c) + ((a₁ - b₁) * c) * b₂ := by
          calc (a₁ * a₂ - b₁ * b₂) * c = a₁ * (a₂ - b₂) * c + (a₁ - b₁) * b₂ * c := by noncomm_ring
            _ = a₁ * ((a₂ - b₂) * c) + (a₁ - b₁) * (c * b₂) := by rw [mul_assoc, mul_assoc, hc b₂]
            _ = a₁ * ((a₂ - b₂) * c) + ((a₁ - b₁) * c) * b₂ := by rw [mul_assoc]
        rw [hsplit]; exact I.add_mem (I.mul_mem_left a₁ _ h₂) (I.mul_mem_right _ b₂ h₁) }

private lemma central_linear_comb_pow_mem {A : Type*} [Ring A] (x y A' B : A)
    (hx : ∀ r : A, x * r = r * x) (hy : ∀ r : A, y * r = r * y) :
    ∀ (k : ℕ) (I : TwoSidedIdeal A), (∀ a b : ℕ, a + b = k → x ^ a * y ^ b ∈ I) →
      (A' * x + B * y) ^ k ∈ I := fun k ↦ by
  induction k with
  | zero => intro I hI; rw [pow_zero]; simpa using hI 0 0 rfl
  | succ k ih =>
    intro I hI; rw [pow_succ, mul_add]
    have hmem (c : A) (hc : ∀ r : A, c * r = r * c) (M : A)
        (hstep : ∀ a b, a + b = k → x ^ a * y ^ b * c ∈ I) :
        (A' * x + B * y) ^ k * (M * c) ∈ I := by
      have hsub : (A' * x + B * y) ^ k ∈ divCentralTwoSided I c hc :=
        ih (divCentralTwoSided I c hc) fun a b hab ↦ by
          change (x ^ a * y ^ b - 0) * c ∈ I; rw [sub_zero]; exact hstep a b hab
      rw [← mul_assoc]
      have hm : ((A' * x + B * y) ^ k * M - 0) * c ∈ I :=
        (divCentralTwoSided I c hc).mul_mem_right _ M hsub
      rwa [sub_zero] at hm
    refine I.add_mem (hmem x hx A' fun a b hab ↦ ?_) (hmem y hy B fun a b hab ↦ ?_)
    · have hxy : x ^ a * y ^ b * x = x ^ (a + 1) * y ^ b := by
        calc x ^ a * y ^ b * x = x ^ a * (x * y ^ b) := by rw [mul_assoc, hx]
          _ = x ^ (a + 1) * y ^ b := by rw [← mul_assoc, pow_succ]
      rw [hxy]; exact hI (a + 1) b (by omega)
    · rw [mul_assoc, ← pow_succ]; exact hI a (b + 1) (by omega)

private lemma poly_sum_erase_mul_X {A : Type*} [Ring A] (p : Polynomial A) :
    (∑ k ∈ p.support.erase 0, Polynomial.monomial (k - 1) (p.coeff k)) * Polynomial.X =
      ∑ k ∈ p.support.erase 0, Polynomial.monomial k (p.coeff k) := by
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Polynomial.monomial_mul_X,
    Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (Finset.mem_erase.mp hk).1)]

private theorem isGWNCRing_bivariateQuotient_iff {R : Type*} [Ring R] {n m : ℕ}
    (I : TwoSidedIdeal (Polynomial (Polynomial R)))
    (hevI : ∀ F ∈ I, (Polynomial.constantCoeff.comp Polynomial.constantCoeff) F = 0)
    (hxn : Polynomial.C ((Polynomial.X : Polynomial R) ^ n) ∈ I)
    (hym : (Polynomial.X : Polynomial (Polynomial R)) ^ m ∈ I) :
    IsGWNCRing (Polynomial (Polynomial R) ⧸ I) ↔ IsGWNCRing R := by
  let evBivar : Polynomial (Polynomial R) →+* R :=
    Polynomial.constantCoeff.comp Polynomial.constantCoeff
  refine isGWNCRing_iff_of_section_of_ker_isNil (liftTwoSided I evBivar hevI)
    (fun r ↦ TwoSidedIdeal.Quotient.mk I (Polynomial.C (Polynomial.C r)))
    (fun r ↦ by rw [liftTwoSided_mk]; simp [evBivar]) fun z hz ↦ ?_
  obtain ⟨F, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective I z
  have hF0 : (F.coeff 0).coeff 0 = 0 := by
    simpa [liftTwoSided_mk, evBivar] using RingHom.mem_ker.mp hz
  let x : Polynomial (Polynomial R) := Polynomial.C (Polynomial.X : Polynomial R)
  let y : Polynomial (Polynomial R) := (Polynomial.X : Polynomial (Polynomial R))
  let A' : Polynomial (Polynomial R) := Polynomial.C
    (∑ k ∈ (F.coeff 0).support.erase 0, Polynomial.monomial (k - 1) ((F.coeff 0).coeff k))
  let B : Polynomial (Polynomial R) :=
    ∑ k ∈ F.support.erase 0, Polynomial.monomial (k - 1) (F.coeff k)
  have hF_eq : F = A' * x + B * y := by
    have hcoeff0 : Polynomial.C (F.coeff 0) = A' * x := by
      change Polynomial.C (F.coeff 0) = Polynomial.C _ * Polynomial.C Polynomial.X
      rw [← Polynomial.C_mul, poly_sum_erase_mul_X (F.coeff 0),
        Finset.erase_eq_of_notMem (by simp [hF0]), ← Polynomial.as_sum_support]
    have hF_sum : Polynomial.C (F.coeff 0) + B * y = F := by
      change Polynomial.C (F.coeff 0) + _ * Polynomial.X = F; rw [poly_sum_erase_mul_X F]
      by_cases h0 : (0 : ℕ) ∈ F.support
      · conv_rhs => rw [Polynomial.as_sum_support F, ← Finset.add_sum_erase _ _ h0]
        rw [Polynomial.monomial_zero_left]
      · have h0' : F.coeff 0 = 0 := Polynomial.notMem_support_iff.mp h0
        rw [h0', map_zero, zero_add, Finset.erase_eq_of_notMem h0, ← Polynomial.as_sum_support]
    rw [← hcoeff0, hF_sum]
  have hx_central : ∀ G : Polynomial (Polynomial R), x * G = G * x := fun G ↦ by
    induction G using Polynomial.induction_on' with
    | add p q ihp ihq => rw [mul_add, add_mul, ihp, ihq]
    | monomial k p =>
      calc x * Polynomial.monomial k p = (x * Polynomial.C p) * Polynomial.X ^ k := by
              rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc]
        _ = (Polynomial.C p * x) * Polynomial.X ^ k := by
              rw [← Polynomial.C_mul, (Polynomial.commute_X p).eq, Polynomial.C_mul]
        _ = Polynomial.C p * (Polynomial.X ^ k * x) := by
              rw [mul_assoc, ((Polynomial.commute_X x).pow_left k).eq.symm]
        _ = Polynomial.monomial k p * x := by rw [← mul_assoc, Polynomial.C_mul_X_pow_eq_monomial]
  refine ⟨n + m, ?_⟩
  rw [← TwoSidedIdeal.Quotient.coe_mkRingHom I, ← map_pow, TwoSidedIdeal.Quotient.coe_mkRingHom,
    TwoSidedIdeal.Quotient.eq_zero_iff_mem, hF_eq]
  refine central_linear_comb_pow_mem x y A' B hx_central (fun G ↦ (Polynomial.commute_X G).eq)
    (n + m) I fun a b hab ↦ ?_
  by_cases ha : n ≤ a
  · have hxn' : x ^ n ∈ I := by
      change (Polynomial.C (Polynomial.X : Polynomial R)) ^ n ∈ I
      rwa [← Polynomial.C_pow]
    rw [show x ^ a = x ^ (a - n) * x ^ n from by rw [← pow_add, Nat.sub_add_cancel ha]]
    exact I.mul_mem_right _ _ (I.mul_mem_left _ _ hxn')
  · have hb : m ≤ b := by omega
    rw [show y ^ b = y ^ (b - m) * y ^ m from by rw [← pow_add, Nat.sub_add_cancel hb]]
    exact I.mul_mem_left _ _ (I.mul_mem_left _ _ hym)

/-- The commuting-indeterminate truncated bivariate quotient
`A_{n,m}(R) := R[x, y | x ^ n = y * x = y ^ m = 0]` (`\label{corollary 2.16}`(2)). -/
abbrev TruncatedXY (n m : ℕ) (R : Type*) [Ring R] : Type _ :=
  Polynomial (Polynomial R) ⧸ TwoSidedIdeal.span
    ({Polynomial.C ((Polynomial.X : Polynomial R) ^ n),
      (Polynomial.X : Polynomial (Polynomial R)) * Polynomial.C (Polynomial.X : Polynomial R),
      (Polynomial.X : Polynomial (Polynomial R)) ^ m} : Set (Polynomial (Polynomial R)))

/-- For `n, m ≥ 2`, `A_{n,m}(R) = R[x, y | x ^ n = y * x = y ^ m = 0]` is GWNC if and only if
`R` is GWNC (`\label{corollary 2.16}`(2)). -/
theorem isGWNCRing_truncatedXY_iff {R : Type*} [Ring R] {n m : ℕ}
    (hn : 2 ≤ n) (hm : 2 ≤ m) : IsGWNCRing (TruncatedXY n m R) ↔ IsGWNCRing R := by
  let evBivar : Polynomial (Polynomial R) →+* R :=
    Polynomial.constantCoeff.comp Polynomial.constantCoeff
  refine isGWNCRing_bivariateQuotient_iff _ (fun F hF ↦ ?_)
    (TwoSidedIdeal.subset_span (Set.mem_insert _ _))
    (TwoSidedIdeal.subset_span
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  refine (TwoSidedIdeal.mem_ker evBivar.toNonUnitalRingHom).mp <|
    (TwoSidedIdeal.span_le.mpr fun G hG ↦ ?_) hF
  rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker]; change evBivar G = 0
  rcases hG with rfl | rfl | hG
  · simp only [evBivar, RingHom.comp_apply, Polynomial.constantCoeff_apply,
      Polynomial.coeff_C_zero, Polynomial.coeff_X_pow]
    exact ite_eq_right (by omega)
  · simp only [evBivar, map_mul, RingHom.comp_apply, Polynomial.constantCoeff_apply,
      Polynomial.coeff_X_zero, map_zero, zero_mul]
  · rw [Set.mem_singleton_iff] at hG; subst hG
    simp only [evBivar, RingHom.comp_apply, Polynomial.constantCoeff_apply, Polynomial.coeff_X_pow]
    rw [ite_eq_right (by omega)]; simp

/-- For `n, m ≥ 2`, `R[x, y | x ^ n = y ^ m = 0]` is GWNC if and only if `R` is GWNC. -/
theorem isGWNCRing_commTruncatedXY_iff {R : Type*} [Ring R] {n m : ℕ}
    (hn : 2 ≤ n) (hm : 2 ≤ m) : IsGWNCRing (CommTruncatedXY n m R) ↔ IsGWNCRing R := by
  let evBivar : Polynomial (Polynomial R) →+* R :=
    Polynomial.constantCoeff.comp Polynomial.constantCoeff
  refine isGWNCRing_bivariateQuotient_iff _ (fun F hF ↦ ?_)
    (TwoSidedIdeal.subset_span (Set.mem_insert _ _))
    (TwoSidedIdeal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  refine (TwoSidedIdeal.mem_ker evBivar.toNonUnitalRingHom).mp <|
    (TwoSidedIdeal.span_le.mpr fun G hG ↦ ?_) hF
  rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker]; change evBivar G = 0
  rcases hG with rfl | hG
  · simp only [evBivar, RingHom.comp_apply, Polynomial.constantCoeff_apply,
      Polynomial.coeff_C_zero, Polynomial.coeff_X_pow]
    exact ite_eq_right (by omega)
  · rw [Set.mem_singleton_iff] at hG; subst hG
    simp only [evBivar, RingHom.comp_apply, Polynomial.constantCoeff_apply, Polynomial.coeff_X_pow]
    rw [ite_eq_right (by omega)]; simp

end ConstDiagAndBivariate

end Papers.arxiv_2407_10232
