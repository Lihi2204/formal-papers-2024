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
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2407_10232.Defs
public import TauCeti.RingTheory.TwoSidedIdeal.Quotient

import PaperLib.RingTheory.Nilpotent.UpperTriangular
import PaperLib.RingTheory.TwoSidedIdeal.Isomorphism
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Ring Extensions, Iterated Trivial Extensions, and Matrix Subrings for GWNC Rings

This module formalizes the trivial-extension, truncated polynomial/power-series, iterated trivial
extension `DT(R, M)`, and Wang matrix subring equivalences for GWNC rings from `arXiv:2407.10232v1`
(Corollaries 2.11–2.13 and 2.17 in `main.tex`), working over
arbitrary (possibly noncommutative) unital rings `R`.

## Main declarations

* `isGWNCRing_iff_of_section_of_ker_isNil`, `liftTwoSided`, `liftTwoSided_mk`,
  `isGWNCRing_subring_matrix_iff`: shared nil-kernel retract, two-sided quotient lifting, and
  upper-triangular matrix subring reduction lemmas for GWNC rings.
* `isGWNCRing_trivSqZeroExt_iff`, `isGWNCRing_polynomial_quotient_span_X_pow_iff`,
  `polynomialQuotientEquivPowerSeriesQuotient`, `isGWNCRing_powerSeries_quotient_span_X_pow_iff`,
  `isGWNCRing_trivSqZeroExt_tfae`: GWNC invariance for `TrivSqZeroExt R M`, `R[X] ⧸ (X ^ n)`,
  and `R⟦X⟧ ⧸ (X ^ n)`.
* `DoubleTrivExt`, `doubleTrivExtEquivTrivSqZeroExt`, `doubleTrivExtMatrixSubring`,
  `doubleTrivExtEquivMatrixSubring`, `bivariateQuotientEquivDoubleTrivExt`,
  `isGWNCRing_doubleTrivExt_iff`, `isGWNCRing_doubleTrivExt_tfae`: iterated trivial extensions
  `DT(R, M)`, their `4 × 4` matrix and `R[x, y] ⧸ (x ^ 2, y ^ 2)` models, and GWNC equivalence.
* `wangSubringS`, `blockToeplitzSubringT`, `periodicToeplitzSubringU`,
  `isGWNCRing_matrixSubrings_tfae`: matrix subrings `S_{n,m}(R)`, `T_{n,m}(R)`, `U_n(R)`.

## Source correspondence

* `\label{corollary 2.11}`: `isGWNCRing_trivSqZeroExt_iff`,
  `isGWNCRing_polynomial_quotient_span_X_pow_iff`,
  `polynomialQuotientEquivPowerSeriesQuotient`, `isGWNCRing_powerSeries_quotient_span_X_pow_iff`.
* `\label{corollary 2.12}`: `isGWNCRing_trivSqZeroExt_tfae`.
* `\label{corollary 2.13}`: `DoubleTrivExt`, `doubleTrivExtEquivTrivSqZeroExt`,
  `doubleTrivExtMatrixSubring`, `doubleTrivExtEquivMatrixSubring`,
  `bivariateQuotientEquivDoubleTrivExt`, `isGWNCRing_doubleTrivExt_iff`,
  `isGWNCRing_doubleTrivExt_tfae`.
* `\label{corollary 2.17}`: `wangSubringS`, `blockToeplitzSubringT`,
  `periodicToeplitzSubringU`, `isGWNCRing_matrixSubrings_tfae`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_10232

/-! ### Reusable Nil-Kernel Retract and Triangular Matrix Helpers -/

section Helpers

/-- A ring homomorphism with a section and nil kernel preserves and reflects `IsGWNCRing`. -/
theorem isGWNCRing_iff_of_section_of_ker_isNil {A R : Type*} [Ring A] [Ring R]
    (f : A →+* R) (g : R → A) (hfg : ∀ r, f (g r) = r)
    (hnil : ∀ x ∈ RingHom.ker f, IsNilpotent x) : IsGWNCRing A ↔ IsGWNCRing R := by
  have hker : (RingHom.ker f).IsTwoSided := ⟨fun {x} b hx ↦ by
    change f (x * b) = 0; rw [map_mul, RingHom.mem_ker.mp hx, zero_mul]⟩
  exact (isGWNCRing_iff_quotient_of_isNil (RingHom.ker f) hnil).trans
    (isGWNCRing_iff_of_ringEquiv (RingHom.quotientKerEquivOfSurjective fun r ↦ ⟨g r, hfg r⟩))

/-- Unital lift of a ring homomorphism along a two-sided ideal containing its kernel. -/
def liftTwoSided {A B : Type*} [Ring A] [Ring B] (I : TwoSidedIdeal A)
    (f : A →+* B) (hf : ∀ a ∈ I, f a = 0) : A ⧸ I →+* B where
  __ := TwoSidedIdeal.Quotient.lift I f.toNonUnitalRingHom hf
  map_one' := by
    rw [← TwoSidedIdeal.Quotient.mk_one]
    exact (TwoSidedIdeal.Quotient.lift_mk I f.toNonUnitalRingHom hf 1).trans f.map_one

/-- Evaluation of `liftTwoSided` on a quotient class. -/
@[simp, grind =]
theorem liftTwoSided_mk {A B : Type*} [Ring A] [Ring B] (I : TwoSidedIdeal A)
    (f : A →+* B) (hf : ∀ a ∈ I, f a = 0) (a : A) :
    liftTwoSided I f hf (TwoSidedIdeal.Quotient.mk I a) = f a :=
  TwoSidedIdeal.Quotient.lift_mk I f.toNonUnitalRingHom hf a

private lemma mem_polySpanXPow_of_coeff_eq_zero {R : Type*} [Ring R] {n : ℕ} {p : Polynomial R}
    (hcoeff : ∀ k < n, p.coeff k = 0) :
    p ∈ TwoSidedIdeal.span ({(Polynomial.X : Polynomial R) ^ n} : Set (Polynomial R)) := by
  have hmul :
      (∑ k ∈ p.support, Polynomial.monomial (k - n) (p.coeff k)) * Polynomial.X ^ n = p := by
    rw [Finset.sum_mul]
    calc ∑ k ∈ p.support, Polynomial.monomial (k - n) (p.coeff k) * Polynomial.X ^ n
        = ∑ k ∈ p.support, Polynomial.monomial k (p.coeff k) :=
          Finset.sum_congr rfl fun k hk ↦ by
            have hnk : n ≤ k := by
              by_contra hlt; exact (Polynomial.mem_support_iff.mp hk) (hcoeff k (not_le.mp hlt))
            rw [Polynomial.X_pow_eq_monomial, Polynomial.monomial_mul_monomial, mul_one,
              Nat.sub_add_cancel hnk]
      _ = p := (Polynomial.as_sum_support p).symm
  rw [← hmul]
  exact TwoSidedIdeal.mul_mem_left _ _ _ (TwoSidedIdeal.subset_span (Set.mem_singleton _))

/-- A subring of `N × N` upper-triangular matrices with constant main diagonal and
containing all scalar matrices is GWNC if and only if the base ring `R` is GWNC. -/
theorem isGWNCRing_subring_matrix_iff {R : Type*} [Ring R] {N : ℕ} (hN : 1 ≤ N)
    (S : Subring (Matrix (Fin N) (Fin N) R))
    (hdiag : ∀ A ∈ S, A.IsUpperTriangular ∧ ∀ i j : Fin N, A i i = A j j)
    (hscal : ∀ r : R, Matrix.diagonal (fun _ : Fin N ↦ r) ∈ S) :
    IsGWNCRing S ↔ IsGWNCRing R := by
  let i0 : Fin N := ⟨0, hN⟩
  let f : S →+* R :=
    { toFun := fun A ↦ A.1 i0 i0, map_one' := Matrix.one_apply_eq i0,
      map_mul' := fun A B ↦
        Matrix.mul_apply_diag_of_isUpperTriangular (hdiag A.1 A.2).1 (hdiag B.1 B.2).1 i0,
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  refine isGWNCRing_iff_of_section_of_ker_isNil f
    (fun r ↦ ⟨Matrix.diagonal (fun _ ↦ r), hscal r⟩)
    (fun r ↦ by change Matrix.diagonal (fun _ : Fin N ↦ r) i0 i0 = r; simp) fun A hA ↦ ?_
  have hstrict : A.1.IsStrictlyUpperTriangular := by
    rw [Matrix.isStrictlyUpperTriangular_iff_isUpperTriangular_and_diag]
    exact ⟨(hdiag A.1 A.2).1, fun i ↦ ((hdiag A.1 A.2).2 i i0).trans (RingHom.mem_ker.mp hA)⟩
  obtain ⟨k, hk⟩ := hstrict.isNilpotent
  exact ⟨k, Subtype.ext (by simpa using hk)⟩

private lemma diag_eq_iff_of_sub {N : ℕ} {i j i' j' : Fin N} (hij : i ≤ j) (hi'j' : i' ≤ j')
    (hdiff : j.1 - i.1 = j'.1 - i'.1) : i = j ↔ i' = j' := by
  simp only [Fin.ext_iff]; have h1 : i.1 ≤ j.1 := hij; have h2 : i'.1 ≤ j'.1 := hi'j'; omega

private lemma diagonal_entry_eq_of_sub {N : ℕ} {R : Type*} [Ring R] (r : R)
    {i j i' j' : Fin N} (hij : i ≤ j) (hi'j' : i' ≤ j') (hdiff : j.1 - i.1 = j'.1 - i'.1) :
    Matrix.diagonal (fun _ : Fin N ↦ r) i j = Matrix.diagonal (fun _ : Fin N ↦ r) i' j' := by
  have hiff := diag_eq_iff_of_sub hij hi'j' hdiff
  by_cases h : i = j
  · rw [h, hiff.mp h, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
  · rw [Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ (mt hiff.mpr h)]

private lemma one_entry_eq_of_sub {N : ℕ} {R : Type*} [Ring R]
    {i j i' j' : Fin N} (hij : i ≤ j) (hi'j' : i' ≤ j') (hdiff : j.1 - i.1 = j'.1 - i'.1) :
    (1 : Matrix (Fin N) (Fin N) R) i j = (1 : Matrix (Fin N) (Fin N) R) i' j' :=
  diagonal_entry_eq_of_sub (1 : R) hij hi'j' hdiff

private lemma upperTriangular_mul_eq_of_shift {N : ℕ} {R : Type*} [Ring R]
    {A B : Matrix (Fin N) (Fin N) R} (hA : A.IsUpperTriangular) (hB : B.IsUpperTriangular)
    {i j i' j' : Fin N} (hij : i ≤ j) (hi'j' : i' ≤ j') (hdiff : j.1 - i.1 = j'.1 - i'.1)
    (hmatch : ∀ k (hk : k ∈ Finset.Icc i j),
      let hk1 : i.1 ≤ k.1 := (Finset.mem_Icc.mp hk).1
      let hk2 : k.1 ≤ j.1 := (Finset.mem_Icc.mp hk).2
      let k' : Fin N := ⟨k.1 - i.1 + i'.1, by have := j'.isLt; have := hi'j'; omega⟩
      A i k * B k j = A i' k' * B k' j') :
    (A * B) i j = (A * B) i' j' := by
  have hsum (a b : Fin N) : (A * B) a b = ∑ k ∈ Finset.Icc a b, A a k * B k b := by
    rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ (Finset.Icc a b))]
    intro k _ hk; simp only [Finset.mem_Icc, not_and_or, not_le] at hk
    rcases hk with hka | hbk <;> [rw [hA hka, zero_mul]; rw [hB hbk, mul_zero]]
  rw [hsum i j, hsum i' j']
  refine Finset.sum_bij
    (fun k hk ↦ ⟨k.1 - i.1 + i'.1, by
      have := (Finset.mem_Icc.mp hk).1; have := (Finset.mem_Icc.mp hk).2
      have := j'.isLt; omega⟩)
    (fun k hk ↦ by
      have := (Finset.mem_Icc.mp hk).1; have := (Finset.mem_Icc.mp hk).2
      exact Finset.mem_Icc.mpr ⟨Fin.le_iff_val_le_val.mpr (by dsimp; omega),
        Fin.le_iff_val_le_val.mpr (by dsimp; omega)⟩)
    (fun k₁ hk₁ k₂ hk₂ heq ↦ by
      have := (Finset.mem_Icc.mp hk₁).1; have := (Finset.mem_Icc.mp hk₂).1
      have hval := congrArg Fin.val heq; dsimp at hval; ext; omega)
    (fun k' hk' ↦ by
      have := (Finset.mem_Icc.mp hk').1; have := (Finset.mem_Icc.mp hk').2
      exact ⟨⟨k'.1 - i'.1 + i.1, by have := j.isLt; omega⟩,
        Finset.mem_Icc.mpr ⟨Fin.le_iff_val_le_val.mpr (by dsimp; omega),
          Fin.le_iff_val_le_val.mpr (by dsimp; omega)⟩, by ext; dsimp; omega⟩)
    hmatch

end Helpers

/-! ### Trivial Square-Zero Extensions and Truncated Polynomial / Power Series Quotients -/

section TrivSqZeroAndTruncated

/-- The trivial square-zero extension `TrivSqZeroExt R M` is GWNC if and only if `R` is GWNC. -/
theorem isGWNCRing_trivSqZeroExt_iff {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] [Module Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M] :
    IsGWNCRing (TrivSqZeroExt R M) ↔ IsGWNCRing R := by
  let f : TrivSqZeroExt R M →+* R :=
    { toFun := TrivSqZeroExt.fst, map_one' := TrivSqZeroExt.fst_one,
      map_mul' := TrivSqZeroExt.fst_mul, map_zero' := TrivSqZeroExt.fst_zero,
      map_add' := TrivSqZeroExt.fst_add }
  exact isGWNCRing_iff_of_section_of_ker_isNil f TrivSqZeroExt.inl (TrivSqZeroExt.fst_inl M)
    fun x hx ↦ ⟨2, by
      have hx0 : x.fst = 0 := RingHom.mem_ker.mp hx
      ext <;> simp [pow_two, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, hx0]⟩

/-- For `n ≥ 1`, `R[X] ⧸ (X ^ n)` is GWNC if and only if `R` is GWNC. -/
theorem isGWNCRing_polynomial_quotient_span_X_pow_iff_of_pos {R : Type*} [Ring R]
    {n : ℕ} (hn : 1 ≤ n) :
    IsGWNCRing (Polynomial R ⧸
        TwoSidedIdeal.span ({(Polynomial.X : Polynomial R) ^ n} : Set (Polynomial R))) ↔
      IsGWNCRing R := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  refine (isGWNCRing_iff_of_ringEquiv (Matrix.upperToeplitzQuotientEquiv n R).symm).trans ?_
  refine isGWNCRing_subring_matrix_iff hn (Matrix.upperToeplitzSubring n R)
    (fun A hA ↦ ⟨(Matrix.mem_upperToeplitzSubring.mp hA).1,
      fun i j ↦ (Matrix.mem_upperToeplitzSubring.mp hA).2 i i j j le_rfl le_rfl (by simp)⟩)
    fun r ↦ Matrix.mem_upperToeplitzSubring.mpr
      ⟨Matrix.blockTriangular_diagonal _,
        fun _ _ _ _ hij hi'j' hd ↦ diagonal_entry_eq_of_sub r hij hi'j' hd⟩

/-- For `n ≥ 2`, `R[X] ⧸ (X ^ n)` is GWNC if and only if `R` is GWNC. -/
theorem isGWNCRing_polynomial_quotient_span_X_pow_iff {R : Type*} [Ring R]
    {n : ℕ} (hn : 2 ≤ n) :
    IsGWNCRing (Polynomial R ⧸
        TwoSidedIdeal.span ({(Polynomial.X : Polynomial R) ^ n} : Set (Polynomial R))) ↔
      IsGWNCRing R :=
  isGWNCRing_polynomial_quotient_span_X_pow_iff_of_pos (le_trans (by decide : 1 ≤ 2) hn)

private noncomputable def truncToPolyQuotRingHom (R : Type*) [Ring R] (n : ℕ) :
    PowerSeries R →+* Polynomial R ⧸
        TwoSidedIdeal.span ({(Polynomial.X : Polynomial R) ^ n} : Set (Polynomial R)) where
  toFun f := TwoSidedIdeal.Quotient.mk _ (f.trunc n)
  map_zero' := by simp
  map_one' := by
    cases n with
    | zero =>
      rw [PowerSeries.trunc_zero', map_zero, ← TwoSidedIdeal.Quotient.mk_one]; symm
      rw [TwoSidedIdeal.Quotient.eq_zero_iff_mem, ← pow_zero (Polynomial.X : Polynomial R)]
      exact TwoSidedIdeal.subset_span (Set.mem_singleton ((Polynomial.X : Polynomial R) ^ 0))
    | succ m => rw [PowerSeries.trunc_one, TwoSidedIdeal.Quotient.mk_one]
  map_add' f g := by
    change TwoSidedIdeal.Quotient.mk _ ((f + g).trunc n) =
      TwoSidedIdeal.Quotient.mk _ (f.trunc n) + TwoSidedIdeal.Quotient.mk _ (g.trunc n)
    rw [map_add, ← TwoSidedIdeal.Quotient.coe_mkRingHom, map_add]
  map_mul' f g := by
    change TwoSidedIdeal.Quotient.mk _ ((f * g).trunc n) =
      TwoSidedIdeal.Quotient.mk _ (f.trunc n) * TwoSidedIdeal.Quotient.mk _ (g.trunc n)
    rw [← TwoSidedIdeal.Quotient.coe_mkRingHom, ← map_mul, TwoSidedIdeal.Quotient.coe_mkRingHom,
      TwoSidedIdeal.Quotient.eq]
    refine mem_polySpanXPow_of_coeff_eq_zero fun k hk ↦ ?_
    rw [Polynomial.coeff_sub, PowerSeries.coeff_trunc, ite_eq_left hk, PowerSeries.coeff_mul,
      Polynomial.coeff_mul, sub_eq_zero]
    refine Finset.sum_congr rfl fun ab hab ↦ ?_; rw [Finset.mem_antidiagonal] at hab
    rw [PowerSeries.coeff_trunc, ite_eq_left (by omega),
      PowerSeries.coeff_trunc, ite_eq_left (by omega)]

/-- Explicit ring equivalence `R[X] ⧸ (X ^ n) ≃+* R⟦X⟧ ⧸ (X ^ n)` for arbitrary `[Ring R]`
and `n : ℕ`. -/
noncomputable def polynomialQuotientEquivPowerSeriesQuotient {R : Type*} [Ring R] {n : ℕ} :
    (Polynomial R ⧸
      TwoSidedIdeal.span ({(Polynomial.X : Polynomial R) ^ n} : Set (Polynomial R))) ≃+*
      (PowerSeries R ⧸
        TwoSidedIdeal.span ({(PowerSeries.X : PowerSeries R) ^ n} : Set (PowerSeries R))) := by
  let I : TwoSidedIdeal (Polynomial R) :=
    TwoSidedIdeal.span ({(Polynomial.X : Polynomial R) ^ n} : Set (Polynomial R))
  let J : TwoSidedIdeal (PowerSeries R) :=
    TwoSidedIdeal.span ({(PowerSeries.X : PowerSeries R) ^ n} : Set (PowerSeries R))
  let fwdHom : Polynomial R →+* PowerSeries R ⧸ J :=
    (TwoSidedIdeal.Quotient.mkRingHom J).comp Polynomial.coeToPowerSeries.ringHom
  let fwd : Polynomial R ⧸ I →+* PowerSeries R ⧸ J :=
    liftTwoSided I fwdHom (fun p hp ↦ (TwoSidedIdeal.mem_ker fwdHom.toNonUnitalRingHom).mp <|
      (TwoSidedIdeal.span_le.mpr fun q hq ↦ by
        rw [Set.mem_singleton_iff] at hq; subst hq
        rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker]
        change fwdHom ((Polynomial.X : Polynomial R) ^ n) = 0
        simp only [fwdHom, RingHom.comp_apply]; rw [map_pow, map_pow]
        change (TwoSidedIdeal.Quotient.mkRingHom J
          ((Polynomial.X : Polynomial R) : PowerSeries R)) ^ n = 0
        rw [Polynomial.coe_X, ← (TwoSidedIdeal.Quotient.mkRingHom J).map_pow,
          TwoSidedIdeal.Quotient.coe_mkRingHom]
        exact TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr
          (TwoSidedIdeal.subset_span (Set.mem_singleton _))) hp)
  let bwd : PowerSeries R ⧸ J →+* Polynomial R ⧸ I :=
    liftTwoSided J (truncToPolyQuotRingHom R n) (fun f hf ↦
      (TwoSidedIdeal.mem_ker (truncToPolyQuotRingHom R n).toNonUnitalRingHom).mp <|
        (TwoSidedIdeal.span_le.mpr fun g hg ↦ by
          rw [Set.mem_singleton_iff] at hg; subst hg
          rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker]
          change TwoSidedIdeal.Quotient.mk I (((PowerSeries.X : PowerSeries R) ^ n).trunc n) = 0
          have htr : ((PowerSeries.X : PowerSeries R) ^ n).trunc n = 0 := by
            simpa using PowerSeries.trunc_X_pow_self_mul n (1 : PowerSeries R)
          rw [htr]; exact map_zero _) hf)
  exact
    { toFun := fwd, invFun := bwd,
      left_inv := fun q ↦ by
        obtain ⟨p, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective I q
        change bwd (fwd (TwoSidedIdeal.Quotient.mk I p)) = TwoSidedIdeal.Quotient.mk I p
        dsimp only [fwd]; rw [liftTwoSided_mk]; change bwd (fwdHom p) = _
        dsimp only [fwdHom, bwd]
        rw [RingHom.comp_apply, TwoSidedIdeal.Quotient.coe_mkRingHom, liftTwoSided_mk]
        change TwoSidedIdeal.Quotient.mk I ((p : PowerSeries R).trunc n) = _
        rw [TwoSidedIdeal.Quotient.eq]
        exact mem_polySpanXPow_of_coeff_eq_zero fun k hk ↦ by
          rw [Polynomial.coeff_sub, PowerSeries.coeff_trunc, ite_eq_left hk,
            Polynomial.coeff_coe, sub_self]
      right_inv := fun q ↦ by
        obtain ⟨f, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective J q
        change fwd (bwd (TwoSidedIdeal.Quotient.mk J f)) = TwoSidedIdeal.Quotient.mk J f
        dsimp only [bwd]; rw [liftTwoSided_mk]
        change fwd (TwoSidedIdeal.Quotient.mk I (f.trunc n)) = _
        dsimp only [fwd]; rw [liftTwoSided_mk]; dsimp only [fwdHom]
        rw [RingHom.comp_apply, TwoSidedIdeal.Quotient.coe_mkRingHom, TwoSidedIdeal.Quotient.eq]
        have hsub : Polynomial.coeToPowerSeries.ringHom (f.trunc n) - f =
            -(PowerSeries.mk (fun i ↦ PowerSeries.coeff (i + n) f) * PowerSeries.X ^ n) := by
          change ((f.trunc n : Polynomial R) : PowerSeries R) - f = _
          rw [sub_eq_iff_eq_add, neg_add_eq_sub, eq_sub_iff_add_eq]
          exact (add_comm _ _).trans (PowerSeries.eq_shift_mul_X_pow_add_trunc n f).symm
        rw [hsub]
        exact J.neg_mem (TwoSidedIdeal.mul_mem_left _ _ _
          (TwoSidedIdeal.subset_span (Set.mem_singleton _)))
      map_mul' := fwd.map_mul, map_add' := fwd.map_add }

@[simp, grind =]
theorem polynomialQuotientEquivPowerSeriesQuotient_mk {R : Type*} [Ring R] {n : ℕ}
    (p : Polynomial R) :
    polynomialQuotientEquivPowerSeriesQuotient
      (TwoSidedIdeal.Quotient.mk
        (TwoSidedIdeal.span ({(Polynomial.X : Polynomial R) ^ n} : Set (Polynomial R))) p) =
      TwoSidedIdeal.Quotient.mk
        (TwoSidedIdeal.span ({(PowerSeries.X : PowerSeries R) ^ n} : Set (PowerSeries R)))
        (p : PowerSeries R) := by
  change TwoSidedIdeal.Quotient.lift _ _ _ (TwoSidedIdeal.Quotient.mk _ p) = _
  rw [TwoSidedIdeal.Quotient.lift_mk]
  change ((TwoSidedIdeal.Quotient.mkRingHom
      (TwoSidedIdeal.span ({(PowerSeries.X : PowerSeries R) ^ n} : Set (PowerSeries R)))).comp
    Polynomial.coeToPowerSeries.ringHom) p = _
  rw [RingHom.comp_apply, TwoSidedIdeal.Quotient.coe_mkRingHom]; rfl

/-- For `n ≥ 1`, `R⟦X⟧ ⧸ (X ^ n)` is GWNC if and only if `R` is GWNC. -/
theorem isGWNCRing_powerSeries_quotient_span_X_pow_iff_of_pos {R : Type*} [Ring R]
    {n : ℕ} (hn : 1 ≤ n) :
    IsGWNCRing (PowerSeries R ⧸
        TwoSidedIdeal.span ({(PowerSeries.X : PowerSeries R) ^ n} : Set (PowerSeries R))) ↔
      IsGWNCRing R :=
  (isGWNCRing_iff_of_ringEquiv
    (polynomialQuotientEquivPowerSeriesQuotient (R := R) (n := n)).symm).trans
    (isGWNCRing_polynomial_quotient_span_X_pow_iff_of_pos hn)

/-- For `n ≥ 2`, `R⟦X⟧ ⧸ (X ^ n)` is GWNC if and only if `R` is GWNC. -/
theorem isGWNCRing_powerSeries_quotient_span_X_pow_iff {R : Type*} [Ring R]
    {n : ℕ} (hn : 2 ≤ n) :
    IsGWNCRing (PowerSeries R ⧸
        TwoSidedIdeal.span ({(PowerSeries.X : PowerSeries R) ^ n} : Set (PowerSeries R))) ↔
      IsGWNCRing R :=
  isGWNCRing_powerSeries_quotient_span_X_pow_iff_of_pos (le_trans (by decide : 1 ≤ 2) hn)

/-- Four-way equivalence between `IsGWNCRing R`, `IsGWNCRing (TrivSqZeroExt R M)`,
`IsGWNCRing (TrivSqZeroExt R R)`, and `IsGWNCRing (R[X] ⧸ (X ^ 2))`. -/
theorem isGWNCRing_trivSqZeroExt_tfae (R M : Type*) [Ring R] [AddCommGroup M]
    [Module R M] [Module Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M] :
    List.TFAE
      [IsGWNCRing R, IsGWNCRing (TrivSqZeroExt R M), IsGWNCRing (TrivSqZeroExt R R),
        IsGWNCRing
          (Polynomial R ⧸
            TwoSidedIdeal.span ({(Polynomial.X : Polynomial R) ^ 2} : Set (Polynomial R)))] := by
  tfae_have 1 ↔ 2 := isGWNCRing_trivSqZeroExt_iff.symm
  tfae_have 1 ↔ 3 := isGWNCRing_trivSqZeroExt_iff.symm
  tfae_have 1 ↔ 4 := (isGWNCRing_polynomial_quotient_span_X_pow_iff (n := 2) le_rfl).symm
  tfae_finish

end TrivSqZeroAndTruncated

/-! ### Iterated Trivial Extensions `DT(R, M)` -/

section DoubleTrivExtSection

/-- The iterated trivial extension `DT(R, M)` of a ring `R` and an `(R, R)`-bimodule `M`. -/
@[ext]
structure DoubleTrivExt (R M : Type*) where
  /-- First ring coordinate. -/
  a : R
  /-- First module coordinate. -/
  m : M
  /-- Second ring coordinate. -/
  b : R
  /-- Second module coordinate. -/
  n : M

namespace DoubleTrivExt

section Ops

variable {R M : Type*}

/-- Default element of `DoubleTrivExt R M`. -/
instance instInhabited [Inhabited R] [Inhabited M] : Inhabited (DoubleTrivExt R M) :=
  ⟨⟨default, default, default, default⟩⟩
/-- Zero element of `DoubleTrivExt R M`. -/
instance instZero [Zero R] [Zero M] : Zero (DoubleTrivExt R M) := ⟨⟨0, 0, 0, 0⟩⟩
/-- Multiplicative identity of `DoubleTrivExt R M`. -/
instance instOne [Zero R] [One R] [Zero M] : One (DoubleTrivExt R M) := ⟨⟨1, 0, 0, 0⟩⟩
/-- Componentwise addition on `DoubleTrivExt R M`. -/
instance instAdd [Add R] [Add M] : Add (DoubleTrivExt R M) :=
  ⟨fun x y ↦ ⟨x.a + y.a, x.m + y.m, x.b + y.b, x.n + y.n⟩⟩
/-- Componentwise negation on `DoubleTrivExt R M`. -/
instance instNeg [Neg R] [Neg M] : Neg (DoubleTrivExt R M) :=
  ⟨fun x ↦ ⟨-x.a, -x.m, -x.b, -x.n⟩⟩
/-- Componentwise subtraction on `DoubleTrivExt R M`. -/
instance instSub [Sub R] [Sub M] : Sub (DoubleTrivExt R M) :=
  ⟨fun x y ↦ ⟨x.a - y.a, x.m - y.m, x.b - y.b, x.n - y.n⟩⟩
/-- Natural-number scalar action on `DoubleTrivExt R M`. -/
instance instSMul [SMul ℕ R] [SMul ℕ M] : SMul ℕ (DoubleTrivExt R M) :=
  ⟨fun k x ↦ ⟨k • x.a, k • x.m, k • x.b, k • x.n⟩⟩
/-- Integer scalar action on `DoubleTrivExt R M`. -/
instance instZSMul [SMul ℤ R] [SMul ℤ M] : SMul ℤ (DoubleTrivExt R M) :=
  ⟨fun k x ↦ ⟨k • x.a, k • x.m, k • x.b, k • x.n⟩⟩
/-- Natural-number cast into the first ring coordinate of `DoubleTrivExt R M`. -/
instance instNatCast [Zero R] [NatCast R] [Zero M] : NatCast (DoubleTrivExt R M) :=
  ⟨fun k ↦ ⟨k, 0, 0, 0⟩⟩
/-- Integer cast into the first ring coordinate of `DoubleTrivExt R M`. -/
instance instIntCast [Zero R] [IntCast R] [Zero M] : IntCast (DoubleTrivExt R M) :=
  ⟨fun k ↦ ⟨k, 0, 0, 0⟩⟩
/-- Iterated trivial-extension multiplication on `DoubleTrivExt R M`. -/
instance instMul [Ring R] [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] :
    Mul (DoubleTrivExt R M) :=
  ⟨fun x₁ x₂ ↦ ⟨x₁.a * x₂.a, x₁.a • x₂.m + MulOpposite.op x₂.a • x₁.m,
    x₁.a * x₂.b + x₁.b * x₂.a,
    x₁.a • x₂.n + MulOpposite.op x₂.b • x₁.m + x₁.b • x₂.m + MulOpposite.op x₂.a • x₁.n⟩⟩

@[simp, grind =] theorem zero_a [Zero R] [Zero M] : (0 : DoubleTrivExt R M).a = 0 := by rfl
@[simp, grind =] theorem zero_m [Zero R] [Zero M] : (0 : DoubleTrivExt R M).m = 0 := by rfl
@[simp, grind =] theorem zero_b [Zero R] [Zero M] : (0 : DoubleTrivExt R M).b = 0 := by rfl
@[simp, grind =] theorem zero_n [Zero R] [Zero M] : (0 : DoubleTrivExt R M).n = 0 := by rfl
@[simp, grind =] theorem one_a [Zero R] [One R] [Zero M] : (1 : DoubleTrivExt R M).a = 1 := by rfl
@[simp, grind =] theorem one_m [Zero R] [One R] [Zero M] : (1 : DoubleTrivExt R M).m = 0 := by rfl
@[simp, grind =] theorem one_b [Zero R] [One R] [Zero M] : (1 : DoubleTrivExt R M).b = 0 := by rfl
@[simp, grind =] theorem one_n [Zero R] [One R] [Zero M] : (1 : DoubleTrivExt R M).n = 0 := by rfl
@[simp, grind =] theorem add_a [Add R] [Add M] (x y : DoubleTrivExt R M) :
    (x + y).a = x.a + y.a := by rfl
@[simp, grind =] theorem add_m [Add R] [Add M] (x y : DoubleTrivExt R M) :
    (x + y).m = x.m + y.m := by rfl
@[simp, grind =] theorem add_b [Add R] [Add M] (x y : DoubleTrivExt R M) :
    (x + y).b = x.b + y.b := by rfl
@[simp, grind =] theorem add_n [Add R] [Add M] (x y : DoubleTrivExt R M) :
    (x + y).n = x.n + y.n := by rfl
@[simp, grind =] theorem neg_a [Neg R] [Neg M] (x : DoubleTrivExt R M) : (-x).a = -x.a := by rfl
@[simp, grind =] theorem neg_m [Neg R] [Neg M] (x : DoubleTrivExt R M) : (-x).m = -x.m := by rfl
@[simp, grind =] theorem neg_b [Neg R] [Neg M] (x : DoubleTrivExt R M) : (-x).b = -x.b := by rfl
@[simp, grind =] theorem neg_n [Neg R] [Neg M] (x : DoubleTrivExt R M) : (-x).n = -x.n := by rfl
@[simp, grind =] theorem sub_a [Sub R] [Sub M] (x y : DoubleTrivExt R M) :
    (x - y).a = x.a - y.a := by rfl
@[simp, grind =] theorem sub_m [Sub R] [Sub M] (x y : DoubleTrivExt R M) :
    (x - y).m = x.m - y.m := by rfl
@[simp, grind =] theorem sub_b [Sub R] [Sub M] (x y : DoubleTrivExt R M) :
    (x - y).b = x.b - y.b := by rfl
@[simp, grind =] theorem sub_n [Sub R] [Sub M] (x y : DoubleTrivExt R M) :
    (x - y).n = x.n - y.n := by rfl
@[simp, grind =] theorem mul_a [Ring R] [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M]
    (x₁ x₂ : DoubleTrivExt R M) : (x₁ * x₂).a = x₁.a * x₂.a := by rfl
@[simp, grind =] theorem mul_m [Ring R] [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M]
    (x₁ x₂ : DoubleTrivExt R M) :
    (x₁ * x₂).m = x₁.a • x₂.m + MulOpposite.op x₂.a • x₁.m := by rfl
@[simp, grind =] theorem mul_b [Ring R] [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M]
    (x₁ x₂ : DoubleTrivExt R M) : (x₁ * x₂).b = x₁.a * x₂.b + x₁.b * x₂.a := by rfl
@[simp, grind =] theorem mul_n [Ring R] [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M]
    (x₁ x₂ : DoubleTrivExt R M) : (x₁ * x₂).n = x₁.a • x₂.n + MulOpposite.op x₂.b • x₁.m +
      x₁.b • x₂.m + MulOpposite.op x₂.a • x₁.n := by rfl

end Ops

section RingInst

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M]
  [SMulCommClass R Rᵐᵒᵖ M]

/-- Additive commutative group structure on `DoubleTrivExt R M`. -/
instance instAddCommGroup : AddCommGroup (DoubleTrivExt R M) where
  add_assoc _ _ _ := by ext <;> exact _root_.add_assoc _ _ _
  zero_add _ := by ext <;> exact _root_.zero_add _
  add_zero _ := by ext <;> exact _root_.add_zero _
  nsmul := (· • ·)
  nsmul_zero _ := by ext <;> exact zero_nsmul _
  nsmul_succ _ _ := by ext <;> exact succ_nsmul _ _
  zsmul := (· • ·)
  zsmul_zero' _ := by ext <;> exact zero_zsmul _
  zsmul_succ' _ _ := by ext <;> exact SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := by ext <;> exact SubNegMonoid.zsmul_neg' _ _
  neg_add_cancel _ := by ext <;> exact _root_.neg_add_cancel _
  sub_eq_add_neg _ _ := by ext <;> exact _root_.sub_eq_add_neg _ _
  add_comm _ _ := by ext <;> exact _root_.add_comm _ _

/-- Associative unital ring structure on `DoubleTrivExt R M`. -/
instance instRing : Ring (DoubleTrivExt R M) where
  add_assoc := add_assoc; zero_add := zero_add; add_zero := add_zero
  nsmul := (· • ·); nsmul_zero := zero_nsmul; nsmul_succ k x := succ_nsmul x k
  add_comm := add_comm; neg_add_cancel := neg_add_cancel; sub_eq_add_neg := sub_eq_add_neg
  zsmul := (· • ·); zsmul_zero' := zero_zsmul
  zsmul_succ' := SubNegMonoid.zsmul_succ'; zsmul_neg' := SubNegMonoid.zsmul_neg'
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp
  zero_mul x := by ext <;> simp
  mul_zero x := by ext <;> simp
  left_distrib x y z := by
    ext
    · simp only [mul_a, add_a, mul_add]
    · simp only [mul_m, add_m, add_a, MulOpposite.op_add, smul_add, add_smul]; abel
    · simp only [mul_b, add_b, add_a, mul_add]; abel
    · simp only [mul_n, add_n, add_m, add_b, add_a, MulOpposite.op_add, smul_add, add_smul]
      abel
  right_distrib x y z := by
    ext
    · simp only [mul_a, add_a, add_mul]
    · simp only [mul_m, add_m, add_a, smul_add, add_smul]; abel
    · simp only [mul_b, add_b, add_a, add_mul]; abel
    · simp only [mul_n, add_n, add_m, add_b, add_a, smul_add, add_smul]; abel
  mul_assoc x y z := by
    ext
    · simp only [mul_a, _root_.mul_assoc]
    · simp only [mul_m, mul_a, smul_add, MulOpposite.op_mul, mul_smul, smul_comm x.a]
      abel
    · simp only [mul_b, mul_a, mul_add, add_mul, _root_.mul_assoc]; abel
    · simp only [mul_n, mul_m, mul_b, mul_a, smul_add, add_smul, MulOpposite.op_add,
        MulOpposite.op_mul, mul_smul, smul_comm x.a, smul_comm x.b]
      abel
  natCast k := k
  natCast_zero := DoubleTrivExt.ext Nat.cast_zero rfl rfl rfl
  natCast_succ k := DoubleTrivExt.ext (Nat.cast_succ k) (add_zero _).symm (add_zero _).symm
    (add_zero _).symm
  intCast k := k
  intCast_ofNat k := DoubleTrivExt.ext (Int.cast_natCast k) rfl rfl rfl
  intCast_negSucc k := DoubleTrivExt.ext (Int.cast_negSucc k) neg_zero.symm neg_zero.symm
    neg_zero.symm

end RingInst

end DoubleTrivExt

/-- Explicit ring equivalence between `DoubleTrivExt R M` and the iterated trivial square-zero
extension `TrivSqZeroExt (TrivSqZeroExt R M) (TrivSqZeroExt R M)`. -/
def doubleTrivExtEquivTrivSqZeroExt {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] [Module Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M] :
    DoubleTrivExt R M ≃+* TrivSqZeroExt (TrivSqZeroExt R M) (TrivSqZeroExt R M) where
  toFun x := TrivSqZeroExt.inl (TrivSqZeroExt.inl x.a + TrivSqZeroExt.inr x.m) +
    TrivSqZeroExt.inr (TrivSqZeroExt.inl x.b + TrivSqZeroExt.inr x.n)
  invFun z := ⟨z.fst.fst, z.fst.snd, z.snd.fst, z.snd.snd⟩
  left_inv x := by ext <;> simp
  right_inv z := by ext <;> simp
  map_mul' x₁ x₂ := by
    refine TrivSqZeroExt.ext (TrivSqZeroExt.ext ?_ ?_) (TrivSqZeroExt.ext ?_ ?_) <;>
      simp [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, smul_eq_mul,
        MulOpposite.smul_eq_mul_unop]; abel
  map_add' x y := by ext <;> simp

@[simp, grind =]
theorem doubleTrivExtEquivTrivSqZeroExt_apply {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] [Module Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M] (x : DoubleTrivExt R M) :
    doubleTrivExtEquivTrivSqZeroExt x =
      TrivSqZeroExt.inl (TrivSqZeroExt.inl x.a + TrivSqZeroExt.inr x.m) +
        TrivSqZeroExt.inr (TrivSqZeroExt.inl x.b + TrivSqZeroExt.inr x.n) := by rfl

/-- The `4 × 4` upper-triangular matrix subring realizing `DT(R, R)` over an arbitrary ring `R`. -/
def doubleTrivExtMatrixSubring (R : Type*) [Ring R] : Subring (Matrix (Fin 4) (Fin 4) R) where
  carrier := {A | A.IsUpperTriangular ∧ A 1 2 = 0 ∧
    A 0 0 = A 1 1 ∧ A 0 0 = A 2 2 ∧ A 0 0 = A 3 3 ∧ A 0 1 = A 2 3 ∧ A 0 2 = A 1 3}
  zero_mem' := ⟨Matrix.blockTriangular_zero, rfl, rfl, rfl, rfl, rfl, rfl⟩
  one_mem' := ⟨Matrix.blockTriangular_one, by simp, by simp, by simp, by simp, by simp, by simp⟩
  add_mem' hA hB := ⟨hA.1.add hB.1, by simp [hA.2.1, hB.2.1], by simp [hA.2.2.1, hB.2.2.1],
    by simp [hA.2.2.2.1, hB.2.2.2.1], by simp [hA.2.2.2.2.1, hB.2.2.2.2.1],
    by simp [hA.2.2.2.2.2.1, hB.2.2.2.2.2.1], by simp [hA.2.2.2.2.2.2, hB.2.2.2.2.2.2]⟩
  neg_mem' hA := ⟨hA.1.neg, by simp [hA.2.1], by simp [hA.2.2.1], by simp [hA.2.2.2.1],
    by simp [hA.2.2.2.2.1], by simp [hA.2.2.2.2.2.1], by simp [hA.2.2.2.2.2.2]⟩
  mul_mem' {A B} hA hB := by
    have h0 (M : Matrix (Fin 4) (Fin 4) R) (hM : M.IsUpperTriangular) :
        M 1 0 = 0 ∧ M 2 0 = 0 ∧ M 2 1 = 0 ∧ M 3 0 = 0 ∧ M 3 1 = 0 ∧ M 3 2 = 0 :=
      ⟨hM (by decide), hM (by decide), hM (by decide), hM (by decide), hM (by decide),
        hM (by decide)⟩
    refine ⟨hA.1.mul hB.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Matrix.mul_apply, Fin.sum_univ_four, h0 A hA.1, h0 B hB.1, hA.2.1, hB.2.1]
    · rw [Matrix.mul_apply_diag_of_isUpperTriangular hA.1 hB.1 0,
        Matrix.mul_apply_diag_of_isUpperTriangular hA.1 hB.1 1, hA.2.2.1, hB.2.2.1]
    · rw [Matrix.mul_apply_diag_of_isUpperTriangular hA.1 hB.1 0,
        Matrix.mul_apply_diag_of_isUpperTriangular hA.1 hB.1 2, hA.2.2.2.1, hB.2.2.2.1]
    · rw [Matrix.mul_apply_diag_of_isUpperTriangular hA.1 hB.1 0,
        Matrix.mul_apply_diag_of_isUpperTriangular hA.1 hB.1 3, hA.2.2.2.2.1, hB.2.2.2.2.1]
    · simp [Matrix.mul_apply, Fin.sum_univ_four, h0 A hA.1, h0 B hB.1,
        ← hA.2.2.2.1, hA.2.2.2.2.2.1, ← hB.2.2.1, ← hB.2.2.2.2.1, hB.2.2.2.2.2.1]
    · simp [Matrix.mul_apply, Fin.sum_univ_four, h0 A hA.1, h0 B hB.1, hA.2.1, hB.2.1,
        ← hA.2.2.1, hA.2.2.2.2.2.2, ← hB.2.2.2.1, ← hB.2.2.2.2.1, hB.2.2.2.2.2.2]

/-- Carrier-set unfolding of `doubleTrivExtMatrixSubring R`. -/
theorem doubleTrivExtMatrixSubring_def (R : Type*) [Ring R] :
    (doubleTrivExtMatrixSubring R : Set (Matrix (Fin 4) (Fin 4) R)) =
      {A | A.IsUpperTriangular ∧ A 1 2 = 0 ∧
        A 0 0 = A 1 1 ∧ A 0 0 = A 2 2 ∧ A 0 0 = A 3 3 ∧ A 0 1 = A 2 3 ∧ A 0 2 = A 1 3} := by rfl

@[simp, grind =]
theorem mem_doubleTrivExtMatrixSubring {R : Type*} [Ring R] {A : Matrix (Fin 4) (Fin 4) R} :
    A ∈ doubleTrivExtMatrixSubring R ↔
      A.IsUpperTriangular ∧ A 1 2 = 0 ∧
        A 0 0 = A 1 1 ∧ A 0 0 = A 2 2 ∧ A 0 0 = A 3 3 ∧ A 0 1 = A 2 3 ∧ A 0 2 = A 1 3 := by rfl

private def dteToMatrix {R : Type*} [Zero R] (x : DoubleTrivExt R R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of ![![x.a, x.m, x.b, x.n], ![0, x.a, 0, x.b], ![0, 0, x.a, x.m], ![0, 0, 0, x.a]]

/-- Explicit ring equivalence between `DoubleTrivExt R R` and `doubleTrivExtMatrixSubring R`. -/
def doubleTrivExtEquivMatrixSubring (R : Type*) [Ring R] :
    DoubleTrivExt R R ≃+* doubleTrivExtMatrixSubring R where
  toFun x := ⟨dteToMatrix x, mem_doubleTrivExtMatrixSubring.mpr
    ⟨fun i j hji ↦ by fin_cases i <;> fin_cases j <;> simp_all [dteToMatrix],
      rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  invFun A := ⟨A.1 0 0, A.1 0 1, A.1 0 2, A.1 0 3⟩
  left_inv x := by ext <;> rfl
  right_inv A := by
    ext i j; have h := mem_doubleTrivExtMatrixSubring.mp A.2
    fin_cases i <;> fin_cases j <;> dsimp
    all_goals first
      | rfl | exact h.2.2.1 | exact h.2.2.2.1 | exact h.2.2.2.2.1 | exact h.2.2.2.2.2.1
      | exact h.2.2.2.2.2.2 | exact h.2.1.symm | exact (h.1 (Fin.lt_def.mpr (by decide))).symm
  map_mul' x y := by
    ext i j; change dteToMatrix (x * y) i j = (dteToMatrix x * dteToMatrix y) i j
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;>
      simp [dteToMatrix, DoubleTrivExt.mul_a, DoubleTrivExt.mul_m, DoubleTrivExt.mul_b,
        DoubleTrivExt.mul_n, MulOpposite.smul_eq_mul_unop, smul_eq_mul, add_assoc]
  map_add' x y := by
    ext i j; change dteToMatrix (x + y) i j = dteToMatrix x i j + dteToMatrix y i j
    fin_cases i <;> fin_cases j <;> simp [dteToMatrix]

private noncomputable def bivariateToDTE (R : Type*) [Ring R] :
    Polynomial (Polynomial R) →+* DoubleTrivExt R R where
  toFun F :=
    ⟨(F.coeff 0).coeff 0, (F.coeff 0).coeff 1, (F.coeff 1).coeff 0, (F.coeff 1).coeff 1⟩
  map_one' := by ext <;> simp [Polynomial.coeff_one]
  map_zero' := by ext <;> simp
  map_add' _ _ := by ext <;> simp
  map_mul' F G := by
    have hc0 (p q : Polynomial R) : (p * q).coeff 0 = p.coeff 0 * q.coeff 0 := by
      simp [Polynomial.coeff_mul]
    have hc1 (p q : Polynomial R) :
        (p * q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
      rw [Polynomial.coeff_mul, show Finset.antidiagonal 1 = {(0, 1), (1, 0)} from rfl,
        Finset.sum_insert (by decide), Finset.sum_singleton]
    have hC0 (P Q : Polynomial (Polynomial R)) : (P * Q).coeff 0 = P.coeff 0 * Q.coeff 0 := by
      simp [Polynomial.coeff_mul]
    have hC1 (P Q : Polynomial (Polynomial R)) :
        (P * Q).coeff 1 = P.coeff 0 * Q.coeff 1 + P.coeff 1 * Q.coeff 0 := by
      rw [Polynomial.coeff_mul, show Finset.antidiagonal 1 = {(0, 1), (1, 0)} from rfl,
        Finset.sum_insert (by decide), Finset.sum_singleton]
    ext
    · change ((F * G).coeff 0).coeff 0 = (F.coeff 0).coeff 0 * (G.coeff 0).coeff 0; rw [hC0, hc0]
    · change ((F * G).coeff 0).coeff 1 =
        (F.coeff 0).coeff 0 * (G.coeff 0).coeff 1 + (F.coeff 0).coeff 1 * (G.coeff 0).coeff 0
      rw [hC0, hc1]
    · change ((F * G).coeff 1).coeff 0 =
        (F.coeff 0).coeff 0 * (G.coeff 1).coeff 0 + (F.coeff 1).coeff 0 * (G.coeff 0).coeff 0
      rw [hC1, Polynomial.coeff_add, hc0, hc0]
    · change ((F * G).coeff 1).coeff 1 = _; rw [hC1, Polynomial.coeff_add, hc1, hc1]
      simp [DoubleTrivExt.mul_n, MulOpposite.smul_eq_mul_unop, smul_eq_mul, add_assoc]

/-- Explicit ring equivalence
`R[x, y] ⧸ (x ^ 2, y ^ 2) ≃+* DoubleTrivExt R R` sending `a + bx + cy + dxy` to `⟨a, b, c, d⟩`. -/
noncomputable def bivariateQuotientEquivDoubleTrivExt {R : Type*} [Ring R] :
    (Polynomial (Polynomial R) ⧸ TwoSidedIdeal.span
      ({Polynomial.C ((Polynomial.X : Polynomial R) ^ 2),
        (Polynomial.X : Polynomial (Polynomial R)) ^ 2} : Set (Polynomial (Polynomial R)))) ≃+*
      DoubleTrivExt R R := by
  let I : TwoSidedIdeal (Polynomial (Polynomial R)) := TwoSidedIdeal.span
    ({Polynomial.C ((Polynomial.X : Polynomial R) ^ 2),
      (Polynomial.X : Polynomial (Polynomial R)) ^ 2} : Set (Polynomial (Polynomial R)))
  have hker : TwoSidedIdeal.ker (bivariateToDTE R).toNonUnitalRingHom = I := by
    refine le_antisymm ?_ (TwoSidedIdeal.span_le.mpr ?_)
    · intro F hF; rw [TwoSidedIdeal.mem_ker] at hF; change bivariateToDTE R F = 0 at hF
      have hpolyC : ∀ {p : Polynomial R}, p.coeff 0 = 0 → p.coeff 1 = 0 →
          Polynomial.C p ∈ I := fun {p} hp0 hp1 ↦ by
        rw [Polynomial.as_sum_support p, map_sum]
        refine Finset.sum_induction (fun k ↦ Polynomial.C (Polynomial.monomial k (p.coeff k)))
          (· ∈ I) (fun _ _ ↦ I.add_mem) I.zero_mem fun k _ ↦ ?_
        rcases k with _ | _ | k
        · simp [hp0, I.zero_mem]
        · simp [hp1, I.zero_mem]
        · have hpow : (Polynomial.X : Polynomial R) ^ (k + 1 + 1) =
              Polynomial.X ^ k * Polynomial.X ^ 2 := by rw [pow_succ, pow_succ, mul_assoc, ← sq]
          rw [← Polynomial.C_mul_X_pow_eq_monomial, hpow, ← mul_assoc, Polynomial.C_mul]
          exact I.mul_mem_left _ _ (TwoSidedIdeal.subset_span (Set.mem_insert _ _))
      rw [Polynomial.as_sum_support F]
      refine Finset.sum_induction (fun k ↦ Polynomial.monomial k (F.coeff k))
        (· ∈ I) (fun _ _ ↦ I.add_mem) I.zero_mem fun k _ ↦ ?_
      rcases k with _ | _ | k
      · simpa using hpolyC (congrArg DoubleTrivExt.a hF) (congrArg DoubleTrivExt.m hF)
      · simpa [← Polynomial.C_mul_X_pow_eq_monomial] using
          I.mul_mem_right _ _ (hpolyC (congrArg DoubleTrivExt.b hF) (congrArg DoubleTrivExt.n hF))
      · have hpow : (Polynomial.X : Polynomial (Polynomial R)) ^ (k + 1 + 1) =
            Polynomial.X ^ k * Polynomial.X ^ 2 := by rw [pow_succ, pow_succ, mul_assoc, ← sq]
        rw [← Polynomial.C_mul_X_pow_eq_monomial, hpow, ← mul_assoc]
        exact I.mul_mem_left _ _
          (TwoSidedIdeal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    · intro x hx; rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker]
      rcases hx with rfl | hx
      · change bivariateToDTE R (Polynomial.C ((Polynomial.X : Polynomial R) ^ 2)) = 0
        ext
        · change ((Polynomial.C ((Polynomial.X : Polynomial R) ^ 2)).coeff 0).coeff 0 = 0
          rw [Polynomial.coeff_C_zero, Polynomial.coeff_X_pow]; simp
        · change ((Polynomial.C ((Polynomial.X : Polynomial R) ^ 2)).coeff 0).coeff 1 = 0
          rw [Polynomial.coeff_C_zero, Polynomial.coeff_X_pow]; simp
        · change ((Polynomial.C ((Polynomial.X : Polynomial R) ^ 2)).coeff 1).coeff 0 = 0
          rw [Polynomial.coeff_C_of_ne_zero (by decide), Polynomial.coeff_zero]
        · change ((Polynomial.C ((Polynomial.X : Polynomial R) ^ 2)).coeff 1).coeff 1 = 0
          rw [Polynomial.coeff_C_of_ne_zero (by decide), Polynomial.coeff_zero]
      · rw [Set.mem_singleton_iff] at hx; subst hx
        change bivariateToDTE R ((Polynomial.X : Polynomial (Polynomial R)) ^ 2) = 0
        ext <;> simp [bivariateToDTE, sq, Polynomial.coeff_X]
  refine (TwoSidedIdeal.quotEquivOfEq hker.symm).trans
    (TwoSidedIdeal.quotientKerEquivOfRightInverse
      (f := (bivariateToDTE R).toNonUnitalRingHom)
      (g := fun x ↦ Polynomial.C (Polynomial.C x.a + Polynomial.C x.m * Polynomial.X) +
        Polynomial.C (Polynomial.C x.b + Polynomial.C x.n * Polynomial.X) * Polynomial.X)
      fun x ↦ ?_)
  change bivariateToDTE R (Polynomial.C (Polynomial.C x.a + Polynomial.C x.m * Polynomial.X) +
    Polynomial.C (Polynomial.C x.b + Polynomial.C x.n * Polynomial.X) * Polynomial.X) = x
  rw [map_add, map_mul]
  ext <;> simp [bivariateToDTE, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_one]

/-- `DoubleTrivExt R M` is GWNC if and only if `R` is GWNC. -/
theorem isGWNCRing_doubleTrivExt_iff {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] [Module Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M] :
    IsGWNCRing (DoubleTrivExt R M) ↔ IsGWNCRing R :=
  (isGWNCRing_iff_of_ringEquiv doubleTrivExtEquivTrivSqZeroExt).trans
    (isGWNCRing_trivSqZeroExt_iff.trans isGWNCRing_trivSqZeroExt_iff)

/-- Four-way equivalence between `IsGWNCRing R`, `IsGWNCRing (DoubleTrivExt R M)`,
`IsGWNCRing (DoubleTrivExt R R)`, and `IsGWNCRing (R[x, y] ⧸ (x ^ 2, y ^ 2))`. -/
theorem isGWNCRing_doubleTrivExt_tfae (R M : Type*) [Ring R] [AddCommGroup M]
    [Module R M] [Module Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M] :
    List.TFAE
      [IsGWNCRing R, IsGWNCRing (DoubleTrivExt R M), IsGWNCRing (DoubleTrivExt R R),
        IsGWNCRing
          (Polynomial (Polynomial R) ⧸ TwoSidedIdeal.span
            ({Polynomial.C ((Polynomial.X : Polynomial R) ^ 2),
              (Polynomial.X : Polynomial (Polynomial R)) ^ 2} :
              Set (Polynomial (Polynomial R))))] := by
  tfae_have 1 ↔ 2 := isGWNCRing_doubleTrivExt_iff.symm
  tfae_have 1 ↔ 3 := isGWNCRing_doubleTrivExt_iff.symm
  tfae_have 1 ↔ 4 :=
    ((isGWNCRing_iff_of_ringEquiv (bivariateQuotientEquivDoubleTrivExt (R := R))).trans
      isGWNCRing_doubleTrivExt_iff).symm
  tfae_finish

end DoubleTrivExtSection


/-! ### Wang Matrix Subrings `S_{n,m}(R)`, `T_{n,m}(R)`, and `U_n(R)` -/

section MatrixSubrings

private lemma upperTriangular_interval_mul_eq {N : ℕ} {R : Type*} [Ring R]
    {A B : Matrix (Fin N) (Fin N) R} (hA : A.IsUpperTriangular) (hB : B.IsUpperTriangular)
    {a b : ℕ} {i j i' j' : Fin N} (hai : a ≤ i.1) (hij : i ≤ j) (hjb : j.1 < b)
    (hai' : a ≤ i'.1) (hi'j' : i' ≤ j') (hj'b : j'.1 < b) (hdiff : j.1 - i.1 = j'.1 - i'.1)
    (hmatch : ∀ p q p' q' : Fin N, a ≤ p.1 → p ≤ q → q.1 < b → a ≤ p'.1 → p' ≤ q' → q'.1 < b →
      q.1 - p.1 = q'.1 - p'.1 → A p q = A p' q' ∧ B p q = B p' q') :
    (A * B) i j = (A * B) i' j' :=
  upperTriangular_mul_eq_of_shift hA hB hij hi'j' hdiff fun k hk ↦ by
    have hik : i ≤ k := (Finset.mem_Icc.mp hk).1; have hkj : k ≤ j := (Finset.mem_Icc.mp hk).2
    have h1 : i.1 ≤ k.1 := hik; have h2 : k.1 ≤ j.1 := hkj
    have h1' : i'.1 ≤ j'.1 := hi'j'; have hj'lt : j'.1 < N := j'.isLt
    let k' : Fin N := ⟨k.1 - i.1 + i'.1, by omega⟩
    rw [(hmatch i k i' k' hai hik (by omega) hai'
        (Fin.le_iff_val_le_val.mpr (by dsimp [k']; omega)) (by dsimp [k']; omega)
        (by dsimp [k']; omega)).1,
      (hmatch k j k' j' (by omega) hkj hjb (by dsimp [k']; omega)
        (Fin.le_iff_val_le_val.mpr (by dsimp [k']; omega)) hj'b (by dsimp [k']; omega)).2]

/-- Wang's upper-triangular matrix subring `S_{n,m}(R) ≤ T_{n+m-1}(R)` combining an `n × n`
upper-Toeplitz top-left block and an `m × m` upper-Toeplitz bottom-right block overlapping at
`(n - 1, n - 1)`. -/
def wangSubringS (n m : ℕ) (R : Type*) [Ring R] :
    Subring (Matrix (Fin (n + m - 1)) (Fin (n + m - 1)) R) where
  carrier := {A | A.IsUpperTriangular ∧
    (∀ i j i' j' : Fin (n + m - 1), i ≤ j → j.1 < n → i' ≤ j' → j'.1 < n →
      j.1 - i.1 = j'.1 - i'.1 → A i j = A i' j') ∧
    (∀ i j i' j' : Fin (n + m - 1), n - 1 ≤ i.1 → i ≤ j → n - 1 ≤ i'.1 → i' ≤ j' →
      j.1 - i.1 = j'.1 - i'.1 → A i j = A i' j')}
  zero_mem' := ⟨Matrix.blockTriangular_zero, fun _ _ _ _ _ _ _ _ _ ↦ rfl,
    fun _ _ _ _ _ _ _ _ _ ↦ rfl⟩
  one_mem' := ⟨Matrix.blockTriangular_one,
    fun _ _ _ _ hij _ hi'j' _ hd ↦ one_entry_eq_of_sub hij hi'j' hd,
    fun _ _ _ _ _ hij _ hi'j' hd ↦ one_entry_eq_of_sub hij hi'j' hd⟩
  add_mem' hA hB := ⟨hA.1.add hB.1,
    fun i j i' j' hij hj hi'j' hj' hd ↦ by simp [hA.2.1 i j i' j' hij hj hi'j' hj' hd,
      hB.2.1 i j i' j' hij hj hi'j' hj' hd],
    fun i j i' j' hi hij hi' hi'j' hd ↦ by simp [hA.2.2 i j i' j' hi hij hi' hi'j' hd,
      hB.2.2 i j i' j' hi hij hi' hi'j' hd]⟩
  neg_mem' hA := ⟨hA.1.neg,
    fun i j i' j' hij hj hi'j' hj' hd ↦ by simp [hA.2.1 i j i' j' hij hj hi'j' hj' hd],
    fun i j i' j' hi hij hi' hi'j' hd ↦ by simp [hA.2.2 i j i' j' hi hij hi' hi'j' hd]⟩
  mul_mem' hA hB := ⟨hA.1.mul hB.1,
    fun _ _ _ _ hij hj hi'j' hj' hd ↦ upperTriangular_interval_mul_eq hA.1 hB.1 (Nat.zero_le _)
      hij hj (Nat.zero_le _) hi'j' hj' hd fun p q p' q' _ hpq hqb _ hp'q' hq'b d ↦
        ⟨hA.2.1 p q p' q' hpq hqb hp'q' hq'b d, hB.2.1 p q p' q' hpq hqb hp'q' hq'b d⟩,
    fun i j i' j' hi hij hi' hi'j' hd ↦ upperTriangular_interval_mul_eq hA.1 hB.1 hi hij j.isLt hi'
      hi'j' j'.isLt hd fun p q p' q' hp hpq _ hp' hp'q' _ d ↦
        ⟨hA.2.2 p q p' q' hp hpq hp' hp'q' d, hB.2.2 p q p' q' hp hpq hp' hp'q' d⟩⟩

/-- Carrier-set unfolding of `wangSubringS n m R`. -/
theorem wangSubringS_def (n m : ℕ) (R : Type*) [Ring R] :
    (wangSubringS n m R : Set (Matrix (Fin (n + m - 1)) (Fin (n + m - 1)) R)) =
      {A | A.IsUpperTriangular ∧
        (∀ i j i' j' : Fin (n + m - 1), i ≤ j → j.1 < n → i' ≤ j' → j'.1 < n →
          j.1 - i.1 = j'.1 - i'.1 → A i j = A i' j') ∧
        (∀ i j i' j' : Fin (n + m - 1), n - 1 ≤ i.1 → i ≤ j → n - 1 ≤ i'.1 → i' ≤ j' →
          j.1 - i.1 = j'.1 - i'.1 → A i j = A i' j')} := by rfl

@[simp, grind =]
theorem mem_wangSubringS {n m : ℕ} {R : Type*} [Ring R]
    {A : Matrix (Fin (n + m - 1)) (Fin (n + m - 1)) R} :
    A ∈ wangSubringS n m R ↔ A.IsUpperTriangular ∧
      (∀ i j i' j' : Fin (n + m - 1), i ≤ j → j.1 < n → i' ≤ j' → j'.1 < n →
        j.1 - i.1 = j'.1 - i'.1 → A i j = A i' j') ∧
      (∀ i j i' j' : Fin (n + m - 1), n - 1 ≤ i.1 → i ≤ j → n - 1 ≤ i'.1 → i' ≤ j' →
        j.1 - i.1 = j'.1 - i'.1 → A i j = A i' j') := by rfl

/-- Diagonal-constant property of `wangSubringS n m R` when `1 ≤ n` and `1 ≤ m`. -/
theorem wangSubringS_diag_const {n m : ℕ} {R : Type*} [Ring R] (hn : 1 ≤ n) (hm : 1 ≤ m)
    {A : Matrix (Fin (n + m - 1)) (Fin (n + m - 1)) R} (hA : A ∈ wangSubringS n m R)
    (i j : Fin (n + m - 1)) : A i i = A j j := by
  rw [mem_wangSubringS] at hA
  have h1 (k : Fin (n + m - 1)) : A k k = A ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ := by
    by_cases hk : k.1 < n
    · exact hA.2.1 k k ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ le_rfl hk le_rfl (by dsimp; omega)
        (by simp)
    · exact hA.2.2 k k ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ (by omega) le_rfl le_rfl le_rfl
        (by simp)
  exact (h1 i).trans (h1 j).symm

/-- Block-diagonal upper-Toeplitz matrix subring `T_{n,m}(R) ≤ T_{n+m}(R)` with shared main
diagonal across the `n × n` and `m × m` blocks. -/
def blockToeplitzSubringT (n m : ℕ) (R : Type*) [Ring R] :
    Subring (Matrix (Fin (n + m)) (Fin (n + m)) R) where
  carrier := {A | A.IsUpperTriangular ∧
    (∀ i j : Fin (n + m), i.1 < n → n ≤ j.1 → A i j = 0) ∧ (∀ i j : Fin (n + m), A i i = A j j) ∧
    (∀ i j i' j' : Fin (n + m), i ≤ j → j.1 < n → i' ≤ j' → j'.1 < n →
      j.1 - i.1 = j'.1 - i'.1 → A i j = A i' j') ∧
    (∀ i j i' j' : Fin (n + m), n ≤ i.1 → i ≤ j → n ≤ i'.1 → i' ≤ j' →
      j.1 - i.1 = j'.1 - i'.1 → A i j = A i' j')}
  zero_mem' := ⟨Matrix.blockTriangular_zero, fun _ _ _ _ ↦ rfl, fun _ _ ↦ rfl,
    fun _ _ _ _ _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ _ _ _ _ ↦ rfl⟩
  one_mem' := ⟨Matrix.blockTriangular_one,
    fun _ _ _ _ ↦ Matrix.one_apply_ne (Fin.ne_of_lt (Fin.lt_def.mpr (by omega))),
    fun _ _ ↦ by simp, fun _ _ _ _ hij _ hi'j' _ hd ↦ one_entry_eq_of_sub hij hi'j' hd,
    fun _ _ _ _ _ hij _ hi'j' hd ↦ one_entry_eq_of_sub hij hi'j' hd⟩
  add_mem' hA hB := ⟨hA.1.add hB.1, fun i j hi hj ↦ by simp [hA.2.1 i j hi hj, hB.2.1 i j hi hj],
    fun i j ↦ by simp [hA.2.2.1 i j, hB.2.2.1 i j],
    fun i j i' j' hij hj hi'j' hj' hd ↦ by simp [hA.2.2.2.1 i j i' j' hij hj hi'j' hj' hd,
      hB.2.2.2.1 i j i' j' hij hj hi'j' hj' hd],
    fun i j i' j' hi hij hi' hi'j' hd ↦ by simp [hA.2.2.2.2 i j i' j' hi hij hi' hi'j' hd,
      hB.2.2.2.2 i j i' j' hi hij hi' hi'j' hd]⟩
  neg_mem' hA := ⟨hA.1.neg, fun i j hi hj ↦ by simp [hA.2.1 i j hi hj],
    fun i j ↦ by simp [hA.2.2.1 i j],
    fun i j i' j' hij hj hi'j' hj' hd ↦ by simp [hA.2.2.2.1 i j i' j' hij hj hi'j' hj' hd],
    fun i j i' j' hi hij hi' hi'j' hd ↦ by simp [hA.2.2.2.2 i j i' j' hi hij hi' hi'j' hd]⟩
  mul_mem' {A B} hA hB := ⟨hA.1.mul hB.1,
    fun i j hi hj ↦ by
      rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : k.1 < n
      · rw [hB.2.1 k j hk hj, mul_zero]
      · rw [hA.2.1 i k hi (not_lt.mp hk), zero_mul],
    fun i j ↦ by rw [Matrix.mul_apply_diag_of_isUpperTriangular hA.1 hB.1,
      Matrix.mul_apply_diag_of_isUpperTriangular hA.1 hB.1, hA.2.2.1 i j, hB.2.2.1 i j],
    fun _ _ _ _ hij hj hi'j' hj' hd ↦ upperTriangular_interval_mul_eq hA.1 hB.1 (Nat.zero_le _)
      hij hj (Nat.zero_le _) hi'j' hj' hd fun p q p' q' _ hpq hqb _ hp'q' hq'b d ↦
        ⟨hA.2.2.2.1 p q p' q' hpq hqb hp'q' hq'b d, hB.2.2.2.1 p q p' q' hpq hqb hp'q' hq'b d⟩,
    fun i j i' j' hi hij hi' hi'j' hd ↦ upperTriangular_interval_mul_eq hA.1 hB.1 hi hij j.isLt hi'
      hi'j' j'.isLt hd fun p q p' q' hp hpq _ hp' hp'q' _ d ↦
        ⟨hA.2.2.2.2 p q p' q' hp hpq hp' hp'q' d, hB.2.2.2.2 p q p' q' hp hpq hp' hp'q' d⟩⟩

/-- Carrier-set unfolding of `blockToeplitzSubringT n m R`. -/
theorem blockToeplitzSubringT_def (n m : ℕ) (R : Type*) [Ring R] :
    (blockToeplitzSubringT n m R : Set (Matrix (Fin (n + m)) (Fin (n + m)) R)) =
      {A | A.IsUpperTriangular ∧
        (∀ i j : Fin (n + m), i.1 < n → n ≤ j.1 → A i j = 0) ∧
        (∀ i j : Fin (n + m), A i i = A j j) ∧
        (∀ i j i' j' : Fin (n + m), i ≤ j → j.1 < n → i' ≤ j' → j'.1 < n →
          j.1 - i.1 = j'.1 - i'.1 → A i j = A i' j') ∧
        (∀ i j i' j' : Fin (n + m), n ≤ i.1 → i ≤ j → n ≤ i'.1 → i' ≤ j' →
          j.1 - i.1 = j'.1 - i'.1 → A i j = A i' j')} := by rfl

@[simp, grind =]
theorem mem_blockToeplitzSubringT {n m : ℕ} {R : Type*} [Ring R]
    {A : Matrix (Fin (n + m)) (Fin (n + m)) R} :
    A ∈ blockToeplitzSubringT n m R ↔ A.IsUpperTriangular ∧
      (∀ i j : Fin (n + m), i.1 < n → n ≤ j.1 → A i j = 0) ∧
      (∀ i j : Fin (n + m), A i i = A j j) ∧
      (∀ i j i' j' : Fin (n + m), i ≤ j → j.1 < n → i' ≤ j' → j'.1 < n →
        j.1 - i.1 = j'.1 - i'.1 → A i j = A i' j') ∧
      (∀ i j i' j' : Fin (n + m), n ≤ i.1 → i ≤ j → n ≤ i'.1 → i' ≤ j' →
        j.1 - i.1 = j'.1 - i'.1 → A i j = A i' j') := by rfl

/-- The 2-periodic upper-triangular matrix subring `U_n(R) ≤ T_n(R)` with constant main diagonal
and alternating superdiagonal entries depending on row parity `i % 2` and offset `j - i`. -/
def periodicToeplitzSubringU (n : ℕ) (R : Type*) [Ring R] :
    Subring (Matrix (Fin n) (Fin n) R) where
  carrier := {A | A.IsUpperTriangular ∧ (∀ i j : Fin n, A i i = A j j) ∧
    (∀ i j i' j' : Fin n, i ≤ j → i' ≤ j' → i.1 % 2 = i'.1 % 2 →
      j.1 - i.1 = j'.1 - i'.1 → A i j = A i' j')}
  zero_mem' := ⟨Matrix.blockTriangular_zero, fun _ _ ↦ rfl, fun _ _ _ _ _ _ _ _ ↦ rfl⟩
  one_mem' := ⟨Matrix.blockTriangular_one, fun _ _ ↦ by simp,
    fun _ _ _ _ hij hi'j' _ hd ↦ one_entry_eq_of_sub hij hi'j' hd⟩
  add_mem' hA hB := ⟨hA.1.add hB.1, fun i j ↦ by simp [hA.2.1 i j, hB.2.1 i j],
    fun i j i' j' hij hi'j' hm hd ↦ by simp [hA.2.2 i j i' j' hij hi'j' hm hd,
      hB.2.2 i j i' j' hij hi'j' hm hd]⟩
  neg_mem' hA := ⟨hA.1.neg, fun i j ↦ by simp [hA.2.1 i j],
    fun i j i' j' hij hi'j' hm hd ↦ by simp [hA.2.2 i j i' j' hij hi'j' hm hd]⟩
  mul_mem' hA hB := ⟨hA.1.mul hB.1,
    fun i j ↦ by rw [Matrix.mul_apply_diag_of_isUpperTriangular hA.1 hB.1,
      Matrix.mul_apply_diag_of_isUpperTriangular hA.1 hB.1, hA.2.1 i j, hB.2.1 i j],
    fun i j i' j' hij hi'j' hmod hdiff ↦
      upperTriangular_mul_eq_of_shift hA.1 hB.1 hij hi'j' hdiff fun k hk ↦ by
        have hki : i.1 ≤ k.1 := (Finset.mem_Icc.mp hk).1
        have hkj : k.1 ≤ j.1 := (Finset.mem_Icc.mp hk).2
        have hj'lt : j'.1 < n := j'.isLt; have h1' : i'.1 ≤ j'.1 := hi'j'
        let k' : Fin n := ⟨k.1 - i.1 + i'.1, by omega⟩
        have hmodk : k.1 % 2 = k'.1 % 2 := by
          have hk_eq : k.1 = i.1 + (k.1 - i.1) := (Nat.add_sub_cancel' hki).symm
          have hk'_eq : k'.1 = i'.1 + (k.1 - i.1) := by dsimp [k']; omega
          conv_lhs => rw [hk_eq]
          conv_rhs => rw [hk'_eq]
          rw [Nat.add_mod, hmod, ← Nat.add_mod]
        rw [hA.2.2 i k i' k' (Finset.mem_Icc.mp hk).1
            (Fin.le_iff_val_le_val.mpr (by dsimp [k']; omega)) hmod (by dsimp [k']; omega),
          hB.2.2 k j k' j' (Finset.mem_Icc.mp hk).2
            (Fin.le_iff_val_le_val.mpr (by dsimp [k']; omega)) hmodk (by dsimp [k']; omega)]⟩

/-- Carrier-set unfolding of `periodicToeplitzSubringU n R`. -/
theorem periodicToeplitzSubringU_def (n : ℕ) (R : Type*) [Ring R] :
    (periodicToeplitzSubringU n R : Set (Matrix (Fin n) (Fin n) R)) =
      {A | A.IsUpperTriangular ∧ (∀ i j : Fin n, A i i = A j j) ∧
        (∀ i j i' j' : Fin n, i ≤ j → i' ≤ j' → i.1 % 2 = i'.1 % 2 →
          j.1 - i.1 = j'.1 - i'.1 → A i j = A i' j')} := by rfl

@[simp, grind =]
theorem mem_periodicToeplitzSubringU {n : ℕ} {R : Type*} [Ring R] {A : Matrix (Fin n) (Fin n) R} :
    A ∈ periodicToeplitzSubringU n R ↔
      A.IsUpperTriangular ∧ (∀ i j : Fin n, A i i = A j j) ∧
        (∀ i j i' j' : Fin n, i ≤ j → i' ≤ j' → i.1 % 2 = i'.1 % 2 →
          j.1 - i.1 = j'.1 - i'.1 → A i j = A i' j') := by rfl

/-- Four-way equivalence between `IsGWNCRing R`, `IsGWNCRing (wangSubringS n m R)`,
`IsGWNCRing (blockToeplitzSubringT n m R)`, and `IsGWNCRing (periodicToeplitzSubringU n R)` for
`1 ≤ n` and `1 ≤ m`. -/
theorem isGWNCRing_matrixSubrings_tfae {R : Type*} [Ring R] {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    List.TFAE
      [IsGWNCRing R, IsGWNCRing (wangSubringS n m R),
        IsGWNCRing (blockToeplitzSubringT n m R), IsGWNCRing (periodicToeplitzSubringU n R)] := by
  have hS : IsGWNCRing (wangSubringS n m R) ↔ IsGWNCRing R :=
    isGWNCRing_subring_matrix_iff (by omega : 1 ≤ n + m - 1) (wangSubringS n m R)
      (fun A hA ↦ ⟨(mem_wangSubringS.mp hA).1, wangSubringS_diag_const hn hm hA⟩)
      fun r ↦ mem_wangSubringS.mpr ⟨Matrix.blockTriangular_diagonal _,
        fun _ _ _ _ hij _ hi'j' _ hd ↦ diagonal_entry_eq_of_sub r hij hi'j' hd,
        fun _ _ _ _ _ hij _ hi'j' hd ↦ diagonal_entry_eq_of_sub r hij hi'j' hd⟩
  have hT : IsGWNCRing (blockToeplitzSubringT n m R) ↔ IsGWNCRing R :=
    isGWNCRing_subring_matrix_iff (by omega : 1 ≤ n + m) (blockToeplitzSubringT n m R)
      (fun _ hA ↦ ⟨(mem_blockToeplitzSubringT.mp hA).1, (mem_blockToeplitzSubringT.mp hA).2.2.1⟩)
      fun r ↦ mem_blockToeplitzSubringT.mpr ⟨Matrix.blockTriangular_diagonal _,
        fun _ _ _ _ ↦ Matrix.diagonal_apply_ne _ (Fin.ne_of_lt (Fin.lt_def.mpr (by omega))),
        fun _ _ ↦ by simp,
        fun _ _ _ _ hij _ hi'j' _ hd ↦ diagonal_entry_eq_of_sub r hij hi'j' hd,
        fun _ _ _ _ _ hij _ hi'j' hd ↦ diagonal_entry_eq_of_sub r hij hi'j' hd⟩
  have hU : IsGWNCRing (periodicToeplitzSubringU n R) ↔ IsGWNCRing R :=
    isGWNCRing_subring_matrix_iff hn (periodicToeplitzSubringU n R)
      (fun _ hA ↦ ⟨(mem_periodicToeplitzSubringU.mp hA).1,
        (mem_periodicToeplitzSubringU.mp hA).2.1⟩)
      fun r ↦ mem_periodicToeplitzSubringU.mpr ⟨Matrix.blockTriangular_diagonal _,
        fun _ _ ↦ by simp, fun _ _ _ _ hij hi'j' _ hd ↦ diagonal_entry_eq_of_sub r hij hi'j' hd⟩
  tfae_have 1 ↔ 2 := hS.symm; tfae_have 1 ↔ 3 := hT.symm; tfae_have 1 ↔ 4 := hU.symm; tfae_finish

end MatrixSubrings

end Papers.arxiv_2407_10232
