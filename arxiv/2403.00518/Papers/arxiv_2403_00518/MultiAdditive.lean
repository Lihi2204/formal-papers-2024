module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eszter Gselmann, Mehak Iqbal, "Quadratic
   functions as solutions of polynomial equations", arXiv:2403.00518 (v1),
   https://arxiv.org/abs/2403.00518v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Transcendence.DerivationExtension.Transcendence
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.PNat.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Rat

/-!
# Multi-Additive Functions, Polarization, Generalized Polynomials, and Normal Polynomials

This module formalizes the foundational preliminaries on Jordan homomorphisms, Kuczma's derivation
extension theorem, symmetric multi-additive maps, iterated difference operators, Djoković's
polarization identity, generalized monomials and polynomials, quadratic functions and their polar
forms, and normal polynomials under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2403_00518.IsJordanHom`, `Papers.arxiv_2403_00518.NonUnitalRingHom.isJordanHom`,
  `Papers.arxiv_2403_00518.NonUnitalRingHom.one_apply_eq_one_of_ne_zero`,
  `Papers.arxiv_2403_00518.NonUnitalRingHom.toRingHomOfNeZero`:
  $n$-Jordan homomorphisms and upgrade of nonzero `F →ₙ+* K` on a division ring to `F →+* K`.
- `Papers.arxiv_2403_00518.existsUnique_derivation_extending`:
  Kuczma's subfield derivation extension theorem across transcendence bases in characteristic zero.
- `Papers.arxiv_2403_00518.IsMultiAdditive`, `Papers.arxiv_2403_00518.IsSymmetric`,
  `Papers.arxiv_2403_00518.diag`, `Papers.arxiv_2403_00518.pnatSMul`:
  multi-additive and symmetric maps, diagonalization (trace), and homogeneity over `ℕ+`, `ℕ`, `ℤ`,
  and `ℚ`.
- `Papers.arxiv_2403_00518.diffOp`, `Papers.arxiv_2403_00518.iterDiffOp`,
  `Papers.arxiv_2403_00518.subsetShift`, `Papers.arxiv_2403_00518.iterDiffOp_eq_sum_powerset`,
  `Papers.arxiv_2403_00518.iterDiffOp_eq_sum_powerset_semigroup`,
  `Papers.arxiv_2403_00518.iterDiffOp_diag_eq_factorial_smul`,
  `Papers.arxiv_2403_00518.iterDiffOp_diag_eq_zero_of_gt`,
  `Papers.arxiv_2403_00518.iterate_diffOp_diag_eq_factorial_smul`,
  `Papers.arxiv_2403_00518.eq_zero_of_diag_eq_zero`,
  `Papers.arxiv_2403_00518.eq_zero_of_diag_eq_zero_of_pos`:
  difference operators, Djoković's subset-sum identity, the polarization formula, its equal-step
  corollary, and vanishing of symmetric multi-additive maps with zero diagonalization.
- `Papers.arxiv_2403_00518.IsGenMonomial`, `Papers.arxiv_2403_00518.IsGenPolyAtMost`,
  `Papers.arxiv_2403_00518.IsGenPoly`, `Papers.arxiv_2403_00518.IsMulGenPolyAtMost`,
  `Papers.arxiv_2403_00518.IsMulGenPoly`, `Papers.arxiv_2403_00518.IsQuadraticFun`,
  `Papers.arxiv_2403_00518.polarForm`,
  `Papers.arxiv_2403_00518.isQuadraticFun_iff_parallelogram`:
  generalized monomials and polynomials (additive and multiplicative), quadratic functions, unique
  symmetric bi-additive polar forms, and the parallelogram law characterization.
- `Papers.arxiv_2403_00518.IsNormalPoly`, `Papers.arxiv_2403_00518.IsNormalPoly.isGenPoly`:
  normal polynomials and their inclusion into generalized polynomials.

## Source correspondence

Corresponds to `main.tex` (Section 1, lines 73–385):
- Jordan homomorphisms and ring homomorphisms (`main.tex:77–121`): `IsJordanHom`,
  `NonUnitalRingHom.isJordanHom`, `NonUnitalRingHom.toRingHomOfNeZero`.
- Theorem 1 (`\label{T14.2.1}`, `main.tex:143–151`): `existsUnique_derivation_extending`.
- Definition 1 and homogeneity (`main.tex:214–249`): `IsMultiAdditive`, `IsSymmetric`, `diag`,
  `pnatSMul`, `IsMultiAdditive.update_pnatSMul`, `IsMultiAdditive.diag_pnatSMul`,
  `IsMultiAdditive.update_nsmul`, `IsMultiAdditive.diag_nsmul`, `IsMultiAdditive.update_zsmul`,
  `IsMultiAdditive.diag_zsmul`, `IsMultiAdditive.update_rat_smul`, `IsMultiAdditive.diag_rat_smul`.
- Difference operators, Theorem 2, Corollary 1, and Lemma 1
  (`\label{mainfact}`, `main.tex:251–293`): `diffOp`, `iterDiffOp`,
  `iterDiffOp_diag_eq_factorial_smul`, `iterDiffOp_diag_eq_zero_of_gt`,
  `iterate_diffOp_diag_eq_factorial_smul`, `eq_zero_of_diag_eq_zero`.
- Definition 2 and Remark 1 (`main.tex:296–317`): `IsGenMonomial`, `IsGenPolyAtMost`, `IsGenPoly`,
  `IsMulGenPolyAtMost`, `IsMulGenPoly`, `IsQuadraticFun`, `polarForm`,
  `isQuadraticFun_iff_parallelogram`.
- Definition 3 and Remarks 2–3 (`main.tex:331–385`): `IsNormalPoly`, `IsNormalPoly.isGenPoly`.

## Formalization Notes

None in the scope of this module (`main.tex:73–385`).
-/

public section

open scoped Polynomial TensorProduct

namespace Papers.arxiv_2403_00518

/-! ### 1. Jordan homomorphisms, non-unital ring homomorphisms on division rings, and Theorem 1 -/

/-- An additive map `φ : R →+ R'` between semirings is an `$n$-Jordan homomorphism` if
`φ (a ^ n) = φ a ^ n` for every `a : R`. -/
@[expose] def IsJordanHom (n : ℕ) {R R' : Type*} [Semiring R] [Semiring R'] (φ : R →+ R') : Prop :=
  ∀ a : R, φ (a ^ n) = φ a ^ n

@[simp, grind =]
theorem isJordanHom_iff {n : ℕ} {R R' : Type*} [Semiring R] [Semiring R'] {φ : R →+ R'} :
    IsJordanHom n φ ↔ ∀ a : R, φ (a ^ n) = φ a ^ n :=
  Iff.rfl

theorem IsJordanHom.apply {n : ℕ} {R R' : Type*} [Semiring R] [Semiring R'] {φ : R →+ R'}
    (hφ : IsJordanHom n φ) (a : R) : φ (a ^ n) = φ a ^ n :=
  hφ a

/-- Every unital ring homomorphism `φ : R →+* R'` induces an `$n$-Jordan homomorphism`. -/
theorem RingHom.isJordanHom (n : ℕ) {R R' : Type*} [Semiring R] [Semiring R'] (φ : R →+* R') :
    IsJordanHom n φ.toAddMonoidHom := fun a ↦ map_pow φ a n

/-- Every non-unital ring homomorphism `φ : R →ₙ+* R'` preserves positive powers (`n ≥ 1`). -/
theorem NonUnitalRingHom.map_pow_of_pos {R R' : Type*} [Semiring R] [Semiring R']
    (φ : R →ₙ+* R') {n : ℕ} (hn : 1 ≤ n) (a : R) : φ (a ^ n) = φ a ^ n := by
  cases n with
  | zero => omega
  | succ m =>
    clear hn
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ a (m + 1), map_mul, ih, pow_succ (φ a) (m + 1)]

/-- Every non-unital ring homomorphism `φ : R →ₙ+* R'` is an `$n$-Jordan homomorphism` for
`n ≥ 1`. -/
theorem NonUnitalRingHom.isJordanHom {n : ℕ} (hn : 1 ≤ n) {R R' : Type*} [Semiring R]
    [Semiring R'] (φ : R →ₙ+* R') : IsJordanHom n φ.toAddMonoidHom :=
  NonUnitalRingHom.map_pow_of_pos φ hn

/-- Any nonzero non-unital ring homomorphism `φ : F →ₙ+* K` from a division ring `F` into a domain
`K` maps `1` to `1`. -/
theorem NonUnitalRingHom.one_apply_eq_one_of_ne_zero {F K : Type*} [DivisionRing F] [Ring K]
    [NoZeroDivisors K] {φ : F →ₙ+* K} (hφ : φ ≠ 0) : φ 1 = 1 := by
  have hex : ∃ x : F, φ x ≠ 0 := by
    by_contra! hall
    exact hφ (_root_.NonUnitalRingHom.ext hall)
  obtain ⟨x, hx⟩ := hex
  have h1 : φ 1 ≠ 0 := fun h10 ↦ hx (by rw [← mul_one x, map_mul, h10, mul_zero])
  have hidem : φ 1 * (φ 1 - 1) = 0 := by
    rw [mul_sub, mul_one, ← map_mul, one_mul, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hidem).resolve_left h1)

/-- Upgrade of a nonzero non-unital ring homomorphism `φ : F →ₙ+* K` from a division ring `F` into a
domain `K` to a unital ring homomorphism `F →+* K`. -/
@[expose] def NonUnitalRingHom.toRingHomOfNeZero {F K : Type*} [DivisionRing F] [Ring K]
    [NoZeroDivisors K] (φ : F →ₙ+* K) (hφ : φ ≠ 0) : F →+* K where
  toFun := φ
  map_one' := NonUnitalRingHom.one_apply_eq_one_of_ne_zero hφ
  map_mul' := map_mul φ
  map_zero' := map_zero φ
  map_add' := map_add φ

@[simp, grind =]
theorem NonUnitalRingHom.coe_toRingHomOfNeZero {F K : Type*} [DivisionRing F] [Ring K]
    [NoZeroDivisors K] (φ : F →ₙ+* K) (hφ : φ ≠ 0) :
    ((NonUnitalRingHom.toRingHomOfNeZero φ hφ : F →+* K) : F → K) = φ :=
  rfl

@[simp, grind =]
theorem NonUnitalRingHom.toRingHomOfNeZero_apply {F K : Type*} [DivisionRing F] [Ring K]
    [NoZeroDivisors K] (φ : F →ₙ+* K) (hφ : φ ≠ 0) (x : F) :
    NonUnitalRingHom.toRingHomOfNeZero φ hφ x = φ x :=
  rfl

theorem NonUnitalRingHom.eq_zero_or_one_apply_eq_one {F K : Type*} [DivisionRing F] [Ring K]
    [NoZeroDivisors K] (φ : F →ₙ+* K) : φ = 0 ∨ φ 1 = 1 :=
  or_iff_not_imp_left.mpr NonUnitalRingHom.one_apply_eq_one_of_ne_zero

theorem NonUnitalRingHom.injective_of_ne_zero {F K : Type*} [DivisionRing F] [Ring K]
    [NoZeroDivisors K] [Nontrivial K] {φ : F →ₙ+* K} (hφ : φ ≠ 0) : Function.Injective φ :=
  (NonUnitalRingHom.toRingHomOfNeZero φ hφ).injective

/-- **Kuczma's derivation extension theorem**: for any subfield `F` of a characteristic-zero field
`K`, any transcendence basis `s : Set K` of `K` over `F` (including `s = ∅` when `K / F` is
algebraic), any derivation `f : Derivation ℤ F K`, and any map `u : s → K`, there exists a unique
derivation `g : Derivation ℤ K K` extending `f` on `F` and agreeing with `u` on `s`. -/
theorem existsUnique_derivation_extending {K : Type*} [Field K] [CharZero K]
    (F : Subfield K) {s : Set K} (hs : IsTranscendenceBasis F ((↑) : s → K))
    (f : Derivation ℤ F K) (u : s → K) :
    ∃! g : Derivation ℤ K K, (∀ a : F, g (a : K) = f a) ∧ ∀ x : s, g (x : K) = u x :=
  PaperLib.Subfield.existsUnique_zderivation_extending F hs f u

/-! ### 2. Multi-additive functions, diagonalization, and homogeneity -/

/-- A function `A : (Fin n → G) → S` is `$n$-additive` if it is an additive homomorphism in each of
its `n` coordinates separately. -/
@[expose] def IsMultiAdditive {G S : Type*} [Add G] [Add S] (n : ℕ) (A : (Fin n → G) → S) : Prop :=
  ∀ (x : Fin n → G) (i : Fin n) (u v : G),
    A (Function.update x i (u + v)) = A (Function.update x i u) + A (Function.update x i v)

@[grind =]
theorem isMultiAdditive_iff {G S : Type*} [Add G] [Add S] {n : ℕ} {A : (Fin n → G) → S} :
    IsMultiAdditive n A ↔ ∀ (x : Fin n → G) (i : Fin n) (u v : G),
      A (Function.update x i (u + v)) = A (Function.update x i u) + A (Function.update x i v) :=
  Iff.rfl

@[simp]
theorem isMultiAdditive_zero {G S : Type*} [Add G] [Add S] (A : (Fin 0 → G) → S) :
    IsMultiAdditive 0 A := fun _ i ↦ i.elim0

/-- A function `A : (Fin n → G) → S` is symmetric if it is invariant under all coordinate
permutations `σ : Equiv.Perm (Fin n)`. -/
@[expose] def IsSymmetric {G S : Type*} (n : ℕ) (A : (Fin n → G) → S) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → G), A (x ∘ σ) = A x

@[grind =]
theorem isSymmetric_iff {G S : Type*} {n : ℕ} {A : (Fin n → G) → S} :
    IsSymmetric n A ↔ ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → G), A (x ∘ σ) = A x :=
  Iff.rfl

@[simp]
theorem isSymmetric_zero {G S : Type*} (A : (Fin 0 → G) → S) : IsSymmetric 0 A := by
  intro σ x; congr 1; ext i; exact i.elim0

@[simp]
theorem isSymmetric_one {G S : Type*} (A : (Fin 1 → G) → S) : IsSymmetric 1 A := by
  intro σ x; congr 1; ext i; change x (σ i) = x i; rw [Subsingleton.elim (σ i) i]

/-- The diagonalization (or trace) `A^*(x) = A(x, …, x)` of `A : (Fin n → G) → S`. -/
@[expose] def diag {G S : Type*} {n : ℕ} (A : (Fin n → G) → S) (x : G) : S :=
  A (fun _ ↦ x)

@[simp, grind =]
theorem diag_apply {G S : Type*} {n : ℕ} (A : (Fin n → G) → S) (x : G) :
    diag A x = A (fun _ ↦ x) :=
  rfl

theorem diag_zero_eq_const {G S : Type*} (A : (Fin 0 → G) → S) (x : G) :
    diag A x = A Fin.elim0 := by
  change A (fun _ ↦ x) = A Fin.elim0; congr 1; ext i; exact i.elim0

theorem exists_diag_zero_iff_exists_const {G S : Type*} [Add G] [Add S] (p : G → S) :
    (∃ A : (Fin 0 → G) → S, IsSymmetric 0 A ∧ IsMultiAdditive 0 A ∧ p = diag A) ↔
      ∃ c : S, ∀ x : G, p x = c := by
  refine ⟨fun ⟨A, _, _, hp⟩ ↦ ⟨A Fin.elim0, fun x ↦ by rw [hp, diag_zero_eq_const]⟩, ?_⟩
  rintro ⟨c, hc⟩
  exact ⟨fun _ ↦ c, isSymmetric_zero _, isMultiAdditive_zero _, funext hc⟩

/-- Positive-integer scalar multiplication `k • x = x + ⋯ + x` (`k : ℕ+` summands) on an arbitrary
additive semigroup `[AddSemigroup G]`, avoiding any neutral element requirement. -/
@[expose] def pnatSMul {G : Type*} [AddSemigroup G] (k : ℕ+) (x : G) : G :=
  PNat.recOn k (p := fun _ ↦ G) x (fun _ acc ↦ acc + x)

@[simp, grind =]
theorem pnatSMul_one {G : Type*} [AddSemigroup G] (x : G) : pnatSMul 1 x = x :=
  PNat.recOn_one (p := fun _ ↦ G) x (fun _ acc ↦ acc + x)

@[simp, grind =]
theorem pnatSMul_add_one {G : Type*} [AddSemigroup G] (k : ℕ+) (x : G) :
    pnatSMul (k + 1) x = pnatSMul k x + x :=
  PNat.recOn_succ k (p := fun _ ↦ G) x (fun _ acc ↦ acc + x)

theorem pnatSMul_add {G : Type*} [AddSemigroup G] (k m : ℕ+) (x : G) :
    pnatSMul (k + m) x = pnatSMul k x + pnatSMul m x := by
  induction m using PNat.recOn with
  | one => rw [pnatSMul_add_one, pnatSMul_one]
  | succ m ih => rw [← add_assoc, pnatSMul_add_one, ih, pnatSMul_add_one, add_assoc]

theorem pnatSMul_mul {G : Type*} [AddSemigroup G] (k m : ℕ+) (x : G) :
    pnatSMul (k * m) x = pnatSMul k (pnatSMul m x) := by
  induction k using PNat.recOn with
  | one => simp
  | succ k ih => rw [add_mul, one_mul, pnatSMul_add, ih, pnatSMul_add_one]

theorem pnatSMul_eq_nsmul {G : Type*} [AddMonoid G] (k : ℕ+) (x : G) :
    pnatSMul k x = (k : ℕ) • x := by
  induction k using PNat.recOn with
  | one => simp
  | succ k ih => rw [pnatSMul_add_one, ih, PNat.add_coe, PNat.one_coe, add_nsmul, one_nsmul]

theorem AddHom.map_pnatSMul {G S : Type*} [AddSemigroup G] [AddSemigroup S] (f : AddHom G S)
    (k : ℕ+) (x : G) : f (pnatSMul k x) = pnatSMul k (f x) := by
  induction k using PNat.recOn with
  | one => simp
  | succ k ih => rw [pnatSMul_add_one, map_add, ih, pnatSMul_add_one]

namespace IsMultiAdditive

/-- Coordinate slice `u ↦ A (Function.update x i u)` as an additive semigroup homomorphism. -/
@[expose] def coordAddHom {G S : Type*} [Add G] [Add S] {n : ℕ} {A : (Fin n → G) → S}
    (hA : IsMultiAdditive n A) (x : Fin n → G) (i : Fin n) : AddHom G S where
  toFun u := A (Function.update x i u)
  map_add' u v := hA x i u v

@[simp]
theorem coordAddHom_apply {G S : Type*} [Add G] [Add S] {n : ℕ} {A : (Fin n → G) → S}
    (hA : IsMultiAdditive n A) (x : Fin n → G) (i : Fin n) (u : G) :
    hA.coordAddHom x i u = A (Function.update x i u) :=
  rfl

theorem map_update_zero {G S : Type*} [AddZeroClass G] [AddLeftCancelMonoid S] {n : ℕ}
    {A : (Fin n → G) → S} (hA : IsMultiAdditive n A) (x : Fin n → G) (i : Fin n) :
    A (Function.update x i 0) = 0 :=
  add_left_cancel (by rw [← hA x i 0 0, add_zero, add_zero])

/-- Coordinate slice `u ↦ A (Function.update x i u)` as an additive monoid homomorphism. -/
@[expose] def coordAddMonoidHom {G S : Type*} [AddMonoid G] [AddLeftCancelMonoid S] {n : ℕ}
    {A : (Fin n → G) → S} (hA : IsMultiAdditive n A) (x : Fin n → G) (i : Fin n) : G →+ S where
  toFun u := A (Function.update x i u)
  map_zero' := hA.map_update_zero x i
  map_add' u v := hA x i u v

@[simp]
theorem coordAddMonoidHom_apply {G S : Type*} [AddMonoid G] [AddLeftCancelMonoid S] {n : ℕ}
    {A : (Fin n → G) → S} (hA : IsMultiAdditive n A) (x : Fin n → G) (i : Fin n) (u : G) :
    hA.coordAddMonoidHom x i u = A (Function.update x i u) :=
  rfl

theorem map_eq_zero_of_eq_zero {G S : Type*} [AddZeroClass G] [AddLeftCancelMonoid S] {n : ℕ}
    {A : (Fin n → G) → S} (hA : IsMultiAdditive n A) {x : Fin n → G} {i : Fin n}
    (hxi : x i = 0) : A x = 0 := by
  have hupd : Function.update x i 0 = x := by
    ext j; by_cases hj : j = i
    · subst hj; rw [Function.update_self, hxi]
    · exact Function.update_of_ne hj 0 x
  rw [← hupd]; exact hA.map_update_zero x i

private theorem apply_override_prefix {G S : Type*} {n : ℕ} (f : (Fin n → G) → S)
    {y z : Fin n → G} {c : S → S}
    (h : ∀ (x : Fin n → G) (i : Fin n),
      f (Function.update x i (y i)) = c (f (Function.update x i (z i)))) :
    ∀ m : ℕ, m ≤ n →
      f (fun i : Fin n ↦ if i.1 < m then y i else z i) = (c^[m]) (f z)
  | 0, _ => by simp
  | m + 1, hm => by
    have hm_lt : m < n := Nat.lt_of_succ_le hm
    let xm : Fin n → G := fun i ↦ if i.1 < m then y i else z i
    have hstep1 : (fun i : Fin n ↦ if i.1 < m + 1 then y i else z i) =
        Function.update xm ⟨m, hm_lt⟩ (y ⟨m, hm_lt⟩) := by
      ext i; by_cases hi : i = ⟨m, hm_lt⟩
      · subst hi; simp
      · have hne : i.1 ≠ m := fun heq ↦ hi (Fin.ext heq)
        rw [Function.update_of_ne hi]
        have hiff : (i.1 < m + 1) ↔ (i.1 < m) :=
          ⟨fun hlt ↦ Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) hne, Nat.lt_succ_of_lt⟩
        change (if i.1 < m + 1 then y i else z i) = if i.1 < m then y i else z i
        simp [hiff]
    have hstep2 : Function.update xm ⟨m, hm_lt⟩ (z ⟨m, hm_lt⟩) = xm := by
      ext i; by_cases hi : i = ⟨m, hm_lt⟩
      · subst hi; simp [xm]
      · rw [Function.update_of_ne hi]
    rw [hstep1, h xm ⟨m, hm_lt⟩, hstep2, apply_override_prefix f h m (Nat.le_of_lt hm_lt),
      Function.iterate_succ_apply']

theorem update_pnatSMul {G S : Type*} [AddSemigroup G] [AddSemigroup S] {n : ℕ}
    {A : (Fin n → G) → S} (hA : IsMultiAdditive n A) (x : Fin n → G) (i : Fin n) (k : ℕ+)
    (y : G) : A (Function.update x i (pnatSMul k y)) = pnatSMul k (A (Function.update x i y)) :=
  AddHom.map_pnatSMul (hA.coordAddHom x i) k y

theorem map_pnatSMul {G S : Type*} [AddSemigroup G] [AddSemigroup S] {n : ℕ}
    {A : (Fin n → G) → S} (hA : IsMultiAdditive n A) (k : ℕ+) (x : Fin n → G) :
    A (fun i ↦ pnatSMul k (x i)) = pnatSMul (k ^ n) (A x) := by
  have hiter : ∀ (m : ℕ) (s : S), (pnatSMul k)^[m] s = pnatSMul (k ^ m) s := fun m s ↦ by
    induction m with
    | zero => simp [pow_zero]
    | succ m ih => rw [Function.iterate_succ_apply', ih, ← pnatSMul_mul, pow_succ']
  simpa [Fin.is_lt, hiter] using apply_override_prefix A (y := fun i ↦ pnatSMul k (x i)) (z := x)
    (c := pnatSMul k) (fun w i ↦ hA.update_pnatSMul w i k (x i)) n le_rfl

theorem diag_pnatSMul {G S : Type*} [AddSemigroup G] [AddSemigroup S] {n : ℕ}
    {A : (Fin n → G) → S} (hA : IsMultiAdditive n A) (k : ℕ+) (x : G) :
    diag A (pnatSMul k x) = pnatSMul (k ^ n) (diag A x) :=
  hA.map_pnatSMul k (fun _ ↦ x)

theorem update_nsmul_of_pos {G S : Type*} [AddMonoid G] [AddMonoid S] {n : ℕ}
    {A : (Fin n → G) → S} (hA : IsMultiAdditive n A) (x : Fin n → G) (i : Fin n) {k : ℕ}
    (hk : 1 ≤ k) (y : G) :
    A (Function.update x i (k • y)) = k • A (Function.update x i y) := by
  have h := hA.update_pnatSMul x i (⟨k, hk⟩ : ℕ+) y
  rw [pnatSMul_eq_nsmul ⟨k, hk⟩ y, pnatSMul_eq_nsmul ⟨k, hk⟩ (A (Function.update x i y))] at h
  exact h

theorem update_nsmul {G S : Type*} [AddMonoid G] [AddLeftCancelMonoid S] {n : ℕ}
    {A : (Fin n → G) → S} (hA : IsMultiAdditive n A) (x : Fin n → G) (i : Fin n) (k : ℕ)
    (y : G) : A (Function.update x i (k • y)) = k • A (Function.update x i y) :=
  map_nsmul (hA.coordAddMonoidHom x i) k y

theorem diag_nsmul {G S : Type*} [AddMonoid G] [AddLeftCancelMonoid S] {n : ℕ}
    {A : (Fin n → G) → S} (hA : IsMultiAdditive n A) (k : ℕ) (x : G) :
    diag A (k • x) = (k ^ n) • diag A x := by
  have hiter : ∀ (m : ℕ) (s : S), (fun t : S ↦ k • t)^[m] s = (k ^ m) • s := fun m s ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [Function.iterate_succ_apply', ih, ← mul_nsmul', pow_succ']
  simpa [diag, Fin.is_lt, hiter] using apply_override_prefix A (y := fun _ : Fin n ↦ k • x)
    (z := fun _ ↦ x) (c := fun t : S ↦ k • t) (fun w i ↦ hA.update_nsmul w i k x) n le_rfl

theorem update_zsmul {G S : Type*} [AddGroup G] [AddGroup S] {n : ℕ}
    {A : (Fin n → G) → S} (hA : IsMultiAdditive n A) (x : Fin n → G) (i : Fin n) (k : ℤ)
    (y : G) : A (Function.update x i (k • y)) = k • A (Function.update x i y) :=
  map_zsmul (hA.coordAddMonoidHom x i) k y

theorem map_zsmul {G S : Type*} [AddGroup G] [AddGroup S] {n : ℕ}
    {A : (Fin n → G) → S} (hA : IsMultiAdditive n A) (k : ℤ) (x : Fin n → G) :
    A (fun i ↦ k • x i) = (k ^ n) • A x := by
  have hiter : ∀ (m : ℕ) (s : S), (fun t : S ↦ k • t)^[m] s = (k ^ m) • s := fun m s ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [Function.iterate_succ_apply', ih, smul_smul, ← pow_succ']
  simpa [Fin.is_lt, hiter] using apply_override_prefix A (y := fun i : Fin n ↦ k • x i) (z := x)
    (c := fun t : S ↦ k • t) (fun w i ↦ hA.update_zsmul w i k (x i)) n le_rfl

theorem diag_zsmul {G S : Type*} [AddGroup G] [AddGroup S] {n : ℕ}
    {A : (Fin n → G) → S} (hA : IsMultiAdditive n A) (k : ℤ) (x : G) :
    diag A (k • x) = (k ^ n) • diag A x :=
  hA.map_zsmul k (fun _ ↦ x)

theorem update_rat_smul {G S : Type*} [AddCommGroup G] [Module ℚ G] [AddCommGroup S] [Module ℚ S]
    {n : ℕ} {A : (Fin n → G) → S} (hA : IsMultiAdditive n A) (x : Fin n → G) (i : Fin n)
    (q : ℚ) (y : G) : A (Function.update x i (q • y)) = q • A (Function.update x i y) :=
  map_rat_smul (hA.coordAddMonoidHom x i) q y

theorem map_rat_smul {G S : Type*} [AddCommGroup G] [Module ℚ G] [AddCommGroup S] [Module ℚ S]
    {n : ℕ} {A : (Fin n → G) → S} (hA : IsMultiAdditive n A) (q : ℚ) (x : Fin n → G) :
    A (fun i ↦ q • x i) = (q ^ n) • A x := by
  have hiter : ∀ (m : ℕ) (s : S), (fun t : S ↦ q • t)^[m] s = (q ^ m) • s := fun m s ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [Function.iterate_succ_apply', ih, smul_smul, ← pow_succ']
  simpa [Fin.is_lt, hiter] using apply_override_prefix A (y := fun i : Fin n ↦ q • x i) (z := x)
    (c := fun t : S ↦ q • t) (fun w i ↦ hA.update_rat_smul w i q (x i)) n le_rfl

theorem diag_rat_smul {G S : Type*} [AddCommGroup G] [Module ℚ G] [AddCommGroup S] [Module ℚ S]
    {n : ℕ} {A : (Fin n → G) → S} (hA : IsMultiAdditive n A) (q : ℚ) (x : G) :
    diag A (q • x) = (q ^ n) • diag A x :=
  hA.map_rat_smul q (fun _ ↦ x)

theorem update_sum {G S ι : Type*} [AddCommMonoid G] [AddCommGroup S] {n : ℕ}
    {A : (Fin n → G) → S} (hA : IsMultiAdditive n A) (x : Fin n → G) (i : Fin n) (s : Finset ι)
    (g : ι → G) :
    A (Function.update x i (∑ j ∈ s, g j)) = ∑ j ∈ s, A (Function.update x i (g j)) :=
  map_sum (hA.coordAddMonoidHom x i) g s

private theorem expand_piFinset {G S ι : Type*} [AddCommGroup S] {n : ℕ} (A : (Fin n → G) → S)
    (s : Finset ι) (u z : Fin n → G) (v : Fin n → ι → G)
    (h1 : ∀ (w : Fin n → G) (i : Fin n),
      A (Function.update w i (u i)) = ∑ j ∈ s, A (Function.update w i (v i j))) :
    A u = ∑ α ∈ Fintype.piFinset (fun _ : Fin n ↦ s), A (fun i ↦ v i (α i)) := by
  classical
  have haux : ∀ m : ℕ, m ≤ n → ∀ w : Fin n → G,
      A (fun i : Fin n ↦ if i.1 < m then u i else w i) =
        ∑ α ∈ Fintype.piFinset (fun _ : Fin m ↦ s),
          A (fun i : Fin n ↦ if hlt : i.1 < m then v i (α ⟨i.1, hlt⟩) else w i) := by
    intro m hm w
    induction m generalizing w with
    | zero =>
      simp only [Nat.not_lt_zero, ↓reduceIte, ↓reduceDIte]
      have huniv : (Fintype.piFinset fun _ : Fin 0 ↦ s) = {Fin.elim0} := by
        ext α; simp only [Fintype.mem_piFinset, Finset.mem_singleton]
        exact ⟨fun _ ↦ Subsingleton.elim α Fin.elim0, fun _ i ↦ i.elim0⟩
      rw [huniv, Finset.sum_singleton]
    | succ m ih =>
      have hm_lt : m < n := Nat.lt_of_succ_le hm
      let wm : Fin n → G := fun i ↦ if i.1 < m then u i else w i
      have hupd : (fun i : Fin n ↦ if i.1 < m + 1 then u i else w i) =
          Function.update wm ⟨m, hm_lt⟩ (u ⟨m, hm_lt⟩) := by
        ext i; by_cases hi : i = ⟨m, hm_lt⟩
        · subst hi; simp
        · have hne : i.1 ≠ m := fun heq ↦ hi (Fin.ext heq)
          rw [Function.update_of_ne hi]
          have hiff : (i.1 < m + 1) ↔ (i.1 < m) :=
            ⟨fun hlt ↦ Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) hne, Nat.lt_succ_of_lt⟩
          change (if i.1 < m + 1 then u i else w i) = if i.1 < m then u i else w i
          simp [hiff]
      rw [hupd, h1]
      have hstep : ∀ j ∈ s, A (Function.update wm ⟨m, hm_lt⟩ (v ⟨m, hm_lt⟩ j)) =
          ∑ β ∈ Fintype.piFinset (fun _ : Fin m ↦ s), A (fun i : Fin n ↦
            if hlt : i.1 < m then v i (β ⟨i.1, hlt⟩) else if i.1 = m then v i j else w i) := by
        intro j _
        let w' : Fin n → G := fun i ↦ if i.1 = m then v i j else w i
        have hwm : Function.update wm ⟨m, hm_lt⟩ (v ⟨m, hm_lt⟩ j) =
            fun i : Fin n ↦ if i.1 < m then u i else w' i := by
          ext i; by_cases hi : i = ⟨m, hm_lt⟩
          · subst hi; simp [w']
          · have hne : i.1 ≠ m := fun heq ↦ hi (Fin.ext heq)
            rw [Function.update_of_ne hi]; simp [wm, w', hne]
        rw [hwm, ih (Nat.le_of_lt hm_lt) w']
      rw [Finset.sum_congr rfl hstep, ← Finset.sum_product']
      refine Finset.sum_bij (fun p _ ↦ Fin.snoc p.2 p.1) ?_ ?_ ?_ ?_
      · rintro ⟨j, β⟩ hp
        rw [Finset.mem_product, Fintype.mem_piFinset] at hp
        rw [Fintype.mem_piFinset]; intro k
        exact Fin.lastCases (by simpa using hp.1) (fun k₀ ↦ by simpa using hp.2 k₀) k
      · rintro ⟨j₁, β₁⟩ _ ⟨j₂, β₂⟩ _ heq
        refine Prod.ext (by simpa using congr_fun heq (Fin.last m)) (funext fun k₀ ↦ ?_)
        simpa using congr_fun heq k₀.castSucc
      · intro α hα
        rw [Fintype.mem_piFinset] at hα
        refine ⟨(α (Fin.last m), Fin.init α), ?_, Fin.snoc_init_self α⟩
        rw [Finset.mem_product, Fintype.mem_piFinset]
        exact ⟨hα (Fin.last m), fun k₀ ↦ hα k₀.castSucc⟩
      · rintro ⟨j, β⟩ _; dsimp only; congr 1; ext i
        by_cases hlt : i.1 < m
        · have hlt' : i.1 < m + 1 := Nat.lt_succ_of_lt hlt
          have hsnoc : (Fin.snoc β j : Fin (m + 1) → ι) ⟨i.1, hlt'⟩ = β ⟨i.1, hlt⟩ := by
            have hcs : (⟨i.1, hlt'⟩ : Fin (m + 1)) = (⟨i.1, hlt⟩ : Fin m).castSucc := rfl
            rw [hcs, Fin.snoc_castSucc]
          rw [dite_eq_left hlt, dite_eq_left hlt', hsnoc]
        · by_cases heq : i.1 = m
          · have hlt' : i.1 < m + 1 := by omega
            have hsnoc : (Fin.snoc β j : Fin (m + 1) → ι) ⟨i.1, hlt'⟩ = j := by
              have hlast : (⟨i.1, hlt'⟩ : Fin (m + 1)) = Fin.last m := Fin.ext heq
              rw [hlast, Fin.snoc_last]
            rw [dite_eq_right hlt, ite_eq_left heq, dite_eq_left hlt', hsnoc]
          · have hlt' : ¬ i.1 < m + 1 := by omega
            rw [dite_eq_right hlt, ite_eq_right heq, dite_eq_right hlt']
  have hres := haux n le_rfl z
  have hleft : (fun i : Fin n ↦ if i.1 < n then u i else z i) = u := by
    ext i; exact ite_eq_left i.2
  simpa [hleft] using hres

theorem map_sum_pi {G S ι : Type*} [AddCommMonoid G] [AddCommGroup S] {n : ℕ}
    {A : (Fin n → G) → S} (hA : IsMultiAdditive n A) (s : Finset ι) (v : Fin n → ι → G) :
    A (fun i ↦ ∑ j ∈ s, v i j) =
      ∑ α ∈ Fintype.piFinset (fun _ : Fin n ↦ s), A (fun i ↦ v i (α i)) :=
  expand_piFinset A s _ (fun _ ↦ 0) v (fun w i ↦ hA.update_sum w i s (v i))

end IsMultiAdditive

/-! ### 3. Difference operators and the Polarization Formula (Theorem 2, Corollary 1, Lemma 1) -/

/-- Forward difference operator `(Δ_y f)(x) = f(x + y) - f(x)`. -/
@[expose] def diffOp {G S : Type*} [Add G] [AddCommGroup S] (y : G) (f : G → S) (x : G) : S :=
  f (x + y) - f x

@[simp, grind =]
theorem diffOp_apply {G S : Type*} [Add G] [AddCommGroup S] (y : G) (f : G → S) (x : G) :
    diffOp y f x = f (x + y) - f x :=
  rfl

/-- Iterated forward difference operator `Δ_{y_0, …, y_{m-1}} f`. -/
@[expose] def iterDiffOp {G S : Type*} [Add G] [AddCommGroup S] :
    {m : ℕ} → (Fin m → G) → (G → S) → (G → S)
  | 0, _, f => f
  | _ + 1, y, f => diffOp (y 0) (iterDiffOp (Fin.tail y) f)

@[simp, grind =]
theorem iterDiffOp_zero {G S : Type*} [Add G] [AddCommGroup S] (y : Fin 0 → G) (f : G → S) :
    iterDiffOp y f = f :=
  rfl

@[simp, grind =]
theorem iterDiffOp_succ {G S : Type*} [Add G] [AddCommGroup S] {m : ℕ} (y : Fin (m + 1) → G)
    (f : G → S) (x : G) :
    iterDiffOp y f x = diffOp (y 0) (iterDiffOp (Fin.tail y) f) x :=
  rfl

theorem iterDiffOp_const_eq_iterate {G S : Type*} [Add G] [AddCommGroup S] (m : ℕ) (y : G)
    (f : G → S) : iterDiffOp (fun _ : Fin m ↦ y) f = (diffOp y)^[m] f := by
  induction m with
  | zero => rfl
  | succ m ih =>
    ext x
    have htail : Fin.tail (fun _ : Fin (m + 1) ↦ y) = (fun _ : Fin m ↦ y) := rfl
    rw [iterDiffOp_succ, htail, ih, Function.iterate_succ_apply']

theorem iterDiffOp_sum {G S ι : Type*} [Add G] [AddCommGroup S] {m : ℕ} (y : Fin m → G)
    (s : Finset ι) (g : ι → G → S) (x : G) :
    iterDiffOp y (fun z ↦ ∑ i ∈ s, g i z) x = ∑ i ∈ s, iterDiffOp y (g i) x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih => simp only [iterDiffOp_succ, diffOp_apply, ih, ← Finset.sum_sub_distrib]

/-- Computable subset shift `x + ∑_{i ∈ s} y_i` on any `[Add G]` without a zero element. -/
@[expose] def subsetShift {G : Type*} [Add G] : {m : ℕ} → G → (Fin m → G) → Finset (Fin m) → G
  | 0, x, _, _ => x
  | _ + 1, x, y, s =>
    subsetShift (if (0 : Fin _) ∈ s then x + y 0 else x) (Fin.tail y)
      (Finset.univ.filter fun j ↦ Fin.succ j ∈ s)

theorem subsetShift_eq_add_sum {G : Type*} [AddCommMonoid G] {m : ℕ} (x : G) (y : Fin m → G)
    (s : Finset (Fin m)) : subsetShift x y s = x + ∑ i ∈ s, y i := by
  induction m generalizing x with
  | zero =>
    have hs : s = ∅ := Finset.eq_empty_of_isEmpty s
    subst hs; simp [subsetShift]
  | succ m ih =>
    dsimp only [subsetShift]; rw [ih]
    let t : Finset (Fin m) := Finset.univ.filter fun j ↦ Fin.succ j ∈ s
    by_cases h0 : (0 : Fin (m + 1)) ∈ s
    · have hs : s = insert 0 (t.map (Fin.succEmb m)) := by
        ext i; refine Fin.cases ?_ (fun j ↦ ?_) i
        · simp [h0]
        · simp [t, Fin.succ_ne_zero]
      have h0not : (0 : Fin (m + 1)) ∉ t.map (Fin.succEmb m) := by
        rw [Finset.mem_map]; rintro ⟨k, _, hk⟩; exact Fin.succ_ne_zero k hk
      have hpre : (Finset.univ.filter fun j : Fin m ↦
          Fin.succ j ∈ insert 0 (Finset.map (Fin.succEmb m) t)) = t := by
        ext j; simp [Fin.succ_ne_zero]
      rw [ite_eq_left h0, hs, Finset.sum_insert h0not, Finset.sum_map, add_assoc]
      change x + (y 0 + ∑ i ∈ Finset.univ.filter (fun j : Fin m ↦
          Fin.succ j ∈ insert 0 (Finset.map (Fin.succEmb m) t)), Fin.tail y i) =
        x + (y 0 + ∑ j ∈ t, y (Fin.succ j))
      rw [hpre]; rfl
    · have hs : s = t.map (Fin.succEmb m) := by
        ext i; refine Fin.cases ?_ (fun j ↦ ?_) i
        · simp [h0]
        · simp [t]
      have hpre : (Finset.univ.filter fun j : Fin m ↦
          Fin.succ j ∈ Finset.map (Fin.succEmb m) t) = t := by
        ext j; simp
      rw [ite_eq_right h0, hs, Finset.sum_map]
      change x + ∑ i ∈ Finset.univ.filter (fun j : Fin m ↦
          Fin.succ j ∈ Finset.map (Fin.succEmb m) t), Fin.tail y i =
        x + ∑ j ∈ t, y (Fin.succ j)
      rw [hpre]; rfl

private theorem map_subsetShift_addHom {G S : Type*} [AddSemigroup G] [AddCommGroup S]
    (φ : AddHom G S) {m : ℕ} (x : G) (y : Fin m → G) (s : Finset (Fin m)) :
    φ (subsetShift x y s) = φ x + ∑ i ∈ s, φ (y i) := by
  induction m generalizing x with
  | zero =>
    have hs : s = ∅ := Finset.eq_empty_of_isEmpty s
    subst hs; simp [subsetShift]
  | succ m ih =>
    dsimp only [subsetShift]; rw [ih]
    let t : Finset (Fin m) := Finset.univ.filter fun j ↦ Fin.succ j ∈ s
    by_cases h0 : (0 : Fin (m + 1)) ∈ s
    · have hs : s = insert 0 (t.map (Fin.succEmb m)) := by
        ext i; refine Fin.cases ?_ (fun j ↦ ?_) i
        · simp [h0]
        · simp [t, Fin.succ_ne_zero]
      have h0not : (0 : Fin (m + 1)) ∉ t.map (Fin.succEmb m) := by
        rw [Finset.mem_map]; rintro ⟨k, _, hk⟩; exact Fin.succ_ne_zero k hk
      have hpre : (Finset.univ.filter fun j : Fin m ↦
          Fin.succ j ∈ insert 0 (Finset.map (Fin.succEmb m) t)) = t := by
        ext j; simp [Fin.succ_ne_zero]
      rw [ite_eq_left h0, map_add, hs, Finset.sum_insert h0not, Finset.sum_map, add_assoc]
      change φ x + (φ (y 0) + ∑ i ∈ Finset.univ.filter (fun j : Fin m ↦
          Fin.succ j ∈ insert 0 (Finset.map (Fin.succEmb m) t)), φ (Fin.tail y i)) =
        φ x + (φ (y 0) + ∑ j ∈ t, φ (y (Fin.succ j)))
      rw [hpre]; rfl
    · have hs : s = t.map (Fin.succEmb m) := by
        ext i; refine Fin.cases ?_ (fun j ↦ ?_) i
        · simp [h0]
        · simp [t]
      have hpre : (Finset.univ.filter fun j : Fin m ↦
          Fin.succ j ∈ Finset.map (Fin.succEmb m) t) = t := by
        ext j; simp
      rw [ite_eq_right h0, hs, Finset.sum_map]
      change φ x + ∑ i ∈ Finset.univ.filter (fun j : Fin m ↦
          Fin.succ j ∈ Finset.map (Fin.succEmb m) t), φ (Fin.tail y i) =
        φ x + ∑ j ∈ t, φ (y (Fin.succ j))
      rw [hpre]; rfl

theorem iterDiffOp_eq_sum_powerset_semigroup {G S : Type*} [Add G] [AddCommGroup S] {m : ℕ}
    (y : Fin m → G) (f : G → S) (x : G) :
    iterDiffOp y f x =
      ∑ s ∈ (Finset.univ : Finset (Fin m)).powerset,
        (-1 : ℤ) ^ (m - s.card) • f (subsetShift x y s) := by
  induction m generalizing x with
  | zero =>
    have hp : (Finset.univ : Finset (Fin 0)).powerset = {∅} := rfl
    rw [hp, Finset.sum_singleton]; simp [subsetShift]
  | succ m ih =>
    rw [iterDiffOp_succ, diffOp_apply, ih, ih]
    let e₁ : Finset (Fin m) ↪ Finset (Fin (m + 1)) :=
      ⟨Finset.map (Fin.succEmb m), Finset.map_injective (Fin.succEmb m)⟩
    let e₂ : Finset (Fin m) ↪ Finset (Fin (m + 1)) :=
      ⟨fun t ↦ insert 0 (Finset.map (Fin.succEmb m) t), fun t₁ t₂ h ↦ by
        apply Finset.map_injective (Fin.succEmb m)
        ext i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · simp [Fin.succ_ne_zero]
        · have hj := Finset.ext_iff.mp h (Fin.succ j)
          simpa [Fin.succ_ne_zero] using hj⟩
    have he₁ : ∀ t, e₁ t = Finset.map (Fin.succEmb m) t := fun _ ↦ rfl
    have he₂ : ∀ t, e₂ t = insert 0 (Finset.map (Fin.succEmb m) t) := fun _ ↦ rfl
    have hsplit : (Finset.univ : Finset (Fin (m + 1))).powerset =
        Finset.map e₁ (Finset.univ : Finset (Fin m)).powerset ∪
          Finset.map e₂ (Finset.univ : Finset (Fin m)).powerset := by
      ext s
      simp only [Finset.mem_powerset, Finset.subset_univ, true_iff, Finset.mem_union,
        Finset.mem_map]
      let t : Finset (Fin m) := Finset.univ.filter fun j ↦ Fin.succ j ∈ s
      by_cases h0 : (0 : Fin (m + 1)) ∈ s
      · right; refine ⟨t, trivial, ?_⟩
        rw [he₂]
        ext i; refine Fin.cases ?_ (fun j ↦ ?_) i
        · simp [h0]
        · simp [t, Fin.succ_ne_zero]
      · left; refine ⟨t, trivial, ?_⟩
        rw [he₁]
        ext i; refine Fin.cases ?_ (fun j ↦ ?_) i
        · simp [h0]
        · simp [t]
    have hdisj : Disjoint (Finset.map e₁ (Finset.univ : Finset (Fin m)).powerset)
        (Finset.map e₂ (Finset.univ : Finset (Fin m)).powerset) := by
      rw [Finset.disjoint_left]
      intro s hs₁ hs₂
      obtain ⟨t₁, _, rfl⟩ := Finset.mem_map.mp hs₁
      obtain ⟨t₂, _, h2⟩ := Finset.mem_map.mp hs₂
      have h0 : (0 : Fin (m + 1)) ∈ e₁ t₁ := by
        rw [← h2, he₂]; exact Finset.mem_insert_self 0 _
      rw [he₁] at h0
      obtain ⟨k, _, hk⟩ := Finset.mem_map.mp h0
      exact Fin.succ_ne_zero k hk
    rw [hsplit, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
    have hpre1 : ∀ t : Finset (Fin m),
        (Finset.univ.filter fun j ↦ Fin.succ j ∈ e₁ t) = t := fun t ↦ by
      ext j; rw [he₁]; simp
    have hpre2 : ∀ t : Finset (Fin m),
        (Finset.univ.filter fun j ↦ Fin.succ j ∈ e₂ t) = t := fun t ↦ by
      ext j; rw [he₂]; simp [Fin.succ_ne_zero]
    have h0not : ∀ t : Finset (Fin m), (0 : Fin (m + 1)) ∉ e₁ t := by
      intro t h; rw [he₁] at h; obtain ⟨k, _, hk⟩ := Finset.mem_map.mp h
      exact Fin.succ_ne_zero k hk
    have hsum1 : ∑ t ∈ (Finset.univ : Finset (Fin m)).powerset,
          (-1 : ℤ) ^ (m + 1 - (e₁ t).card) • f (subsetShift x y (e₁ t)) =
        -(∑ t ∈ (Finset.univ : Finset (Fin m)).powerset,
          (-1 : ℤ) ^ (m - t.card) • f (subsetShift x (Fin.tail y) t)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hcard : (e₁ t).card = t.card := by rw [he₁, Finset.card_map]
      have hle : t.card ≤ m := by simpa [Fintype.card_fin] using Finset.card_le_univ t
      have hsub : m + 1 - t.card = (m - t.card) + 1 := by omega
      have hsh : subsetShift x y (e₁ t) = subsetShift x (Fin.tail y) t := by
        dsimp only [subsetShift]; rw [ite_eq_right (h0not t), hpre1]
      rw [hcard, hsub, pow_succ, mul_neg_one, neg_smul, hsh]
    have hsum2 : ∑ t ∈ (Finset.univ : Finset (Fin m)).powerset,
          (-1 : ℤ) ^ (m + 1 - (e₂ t).card) • f (subsetShift x y (e₂ t)) =
        ∑ t ∈ (Finset.univ : Finset (Fin m)).powerset,
          (-1 : ℤ) ^ (m - t.card) • f (subsetShift (x + y 0) (Fin.tail y) t) := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hcard : (e₂ t).card = t.card + 1 := by
        rw [he₂, ← he₁, Finset.card_insert_of_notMem (h0not t), he₁, Finset.card_map]
      have h0in : (0 : Fin (m + 1)) ∈ e₂ t := by rw [he₂]; exact Finset.mem_insert_self 0 _
      have hsh : subsetShift x y (e₂ t) = subsetShift (x + y 0) (Fin.tail y) t := by
        dsimp only [subsetShift]; rw [ite_eq_left h0in, hpre2]
      rw [hcard, Nat.add_sub_add_right, hsh]
    rw [hsum1, hsum2, sub_eq_add_neg, add_comm]

theorem iterDiffOp_eq_sum_powerset {G S : Type*} [AddCommMonoid G] [AddCommGroup S] {m : ℕ}
    (y : Fin m → G) (f : G → S) (x : G) :
    iterDiffOp y f x =
      ∑ s ∈ (Finset.univ : Finset (Fin m)).powerset,
        (-1 : ℤ) ^ (m - s.card) • f (x + ∑ i ∈ s, y i) := by
  simp_rw [iterDiffOp_eq_sum_powerset_semigroup, subsetShift_eq_add_sum]

private theorem sum_powerset_neg_one_pow_eq_zero {α : Type*} (U : Finset α) (hU : U.Nonempty) :
    ∑ t ∈ U.powerset, (-1 : ℤ) ^ (U.card - t.card) = 0 := by
  classical
  obtain ⟨a, ha⟩ := hU
  let V := U.erase a
  have haV : a ∉ V := Finset.notMem_erase a U
  rw [← Finset.insert_erase ha, Finset.powerset_insert]
  have hdisj : Disjoint V.powerset (V.powerset.image (insert a)) := by
    rw [Finset.disjoint_left]; intro t ht₁ ht₂
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp ht₂
    exact haV (Finset.mem_powerset.mp ht₁ (Finset.mem_insert_self a s))
  rw [Finset.sum_union hdisj, Finset.sum_image (fun s₁ hs₁ s₂ hs₂ heq ↦ by
    have h1 := congr_arg (·.erase a) heq
    rwa [Finset.erase_insert (fun h ↦ haV (Finset.mem_powerset.mp hs₁ h)),
      Finset.erase_insert (fun h ↦ haV (Finset.mem_powerset.mp hs₂ h))] at h1),
    Finset.card_insert_of_notMem haV]
  have hneg : ∑ t ∈ V.powerset, (-1 : ℤ) ^ (V.card + 1 - t.card) =
      -(∑ t ∈ V.powerset, (-1 : ℤ) ^ (V.card - t.card)) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hle : t.card ≤ V.card := Finset.card_le_card (Finset.mem_powerset.mp ht)
    have hsub : V.card + 1 - t.card = (V.card - t.card) + 1 := by omega
    rw [hsub, pow_succ, mul_neg_one]
  have hpos : ∑ s ∈ V.powerset, (-1 : ℤ) ^ (V.card + 1 - (insert a s).card) =
      ∑ s ∈ V.powerset, (-1 : ℤ) ^ (V.card - s.card) := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Finset.card_insert_of_notMem (fun h ↦ haV (Finset.mem_powerset.mp hs h)),
      Nat.add_sub_add_right]
  rw [hneg, hpos, neg_add_cancel]

private theorem alternating_sum_superset_eq {m n : ℕ} (α : Fin n → Option (Fin m)) :
    (∑ s ∈ ((Finset.univ : Finset (Fin m)).powerset.filter fun s ↦
        ∀ i : Fin n, ∀ j : Fin m, α i = some j → j ∈ s),
      (-1 : ℤ) ^ (m - s.card)) =
    if ∀ j : Fin m, ∃ i : Fin n, α i = some j then 1 else 0 := by
  classical
  let req : Finset (Fin m) := Finset.univ.filter fun j ↦ ∃ i : Fin n, α i = some j
  have hmem_req : ∀ s : Finset (Fin m),
      (∀ i : Fin n, ∀ j : Fin m, α i = some j → j ∈ s) ↔ req ⊆ s := fun s ↦
    ⟨fun h j hj ↦ let ⟨_, i, hi⟩ := Finset.mem_filter.mp hj; h i j hi,
      fun h i j hij ↦ h (Finset.mem_filter.mpr ⟨Finset.mem_univ j, i, hij⟩)⟩
  have hbij : (∑ s ∈ ((Finset.univ : Finset (Fin m)).powerset.filter fun s ↦
        ∀ i : Fin n, ∀ j : Fin m, α i = some j → j ∈ s), (-1 : ℤ) ^ (m - s.card)) =
      ∑ t ∈ (Finset.univ \ req).powerset, (-1 : ℤ) ^ ((Finset.univ \ req).card - t.card) := by
    refine Finset.sum_bij (fun s _ ↦ s \ req) ?_ ?_ ?_ ?_
    · intro s _; rw [Finset.mem_powerset]
      exact Finset.sdiff_subset_sdiff (Finset.subset_univ s) (fun _ h ↦ h)
    · intro s₁ hs₁ s₂ hs₂ heq
      rw [Finset.mem_filter, hmem_req] at hs₁ hs₂
      rw [← Finset.sdiff_union_of_subset hs₁.2, ← Finset.sdiff_union_of_subset hs₂.2, heq]
    · intro t ht; rw [Finset.mem_powerset] at ht
      refine ⟨t ∪ req, ?_,
        Finset.union_sdiff_cancel_right (Disjoint.mono_left ht disjoint_sdiff_self_left)⟩
      rw [Finset.mem_filter, Finset.mem_powerset, hmem_req]
      exact ⟨Finset.subset_univ _, Finset.subset_union_right⟩
    · intro s hs; rw [Finset.mem_filter, hmem_req] at hs
      have hc1 : (Finset.univ \ req).card = m - req.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ req), Finset.card_univ,
          Fintype.card_fin]
      have hc2 : (s \ req).card = s.card - req.card := Finset.card_sdiff_of_subset hs.2
      have hle1 : req.card ≤ s.card := Finset.card_le_card hs.2
      have hle2 : s.card ≤ m := by simpa [Fintype.card_fin] using Finset.card_le_univ s
      congr 1; omega
  rw [hbij]
  split_ifs with hsurj
  · have hreq : req = Finset.univ := by ext j; simp [req, hsurj j]
    rw [hreq, sdiff_self, Finset.bot_eq_empty, Finset.powerset_empty, Finset.sum_singleton]; simp
  · push Not at hsurj; obtain ⟨j₀, hj₀⟩ := hsurj
    exact sum_powerset_neg_one_pow_eq_zero _ ⟨j₀, by simp [req, hj₀]⟩

private theorem iterDiffOp_diag_raw {G S : Type*} [AddCommSemigroup G] [AddCommGroup S]
    {n m : ℕ} {A : (Fin n → G) → S} (hA : IsMultiAdditive n A) (y : Fin m → G) (x : G) :
    iterDiffOp y (diag A) x =
      ∑ α ∈ (Finset.univ : Finset (Fin n → Option (Fin m))).filter
          (fun α ↦ ∀ j : Fin m, ∃ i : Fin n, α i = some j),
        A (fun i ↦ match α i with | none => x | some j => y j) := by
  classical
  rw [iterDiffOp_eq_sum_powerset_semigroup]
  let val : Option (Fin m) → G := fun o ↦ match o with | none => x | some j => y j
  have hshift : ∀ s : Finset (Fin m), diag A (subsetShift x y s) =
      ∑ α ∈ Fintype.piFinset (fun _ : Fin n ↦ insert (none : Option (Fin m)) (s.image some)),
        A (fun i ↦ val (α i)) := by
    intro s
    refine IsMultiAdditive.expand_piFinset A
      (insert (none : Option (Fin m)) (s.image some))
      (fun _ ↦ subsetShift x y s) (fun _ ↦ x) (fun _ o ↦ val o) fun w i ↦ ?_
    have h1 := map_subsetShift_addHom (hA.coordAddHom w i) x y s
    have hnone : (none : Option (Fin m)) ∉ s.image some := by simp
    rw [Finset.sum_insert hnone, Finset.sum_image (fun _ _ _ _ h ↦ Option.some.inj h)]
    exact h1
  simp_rw [hshift, Finset.smul_sum]
  have hmem_pi : ∀ (s : Finset (Fin m)) (α : Fin n → Option (Fin m)),
      α ∈ Fintype.piFinset (fun _ : Fin n ↦ insert (none : Option (Fin m)) (s.image some)) ↔
        ∀ i : Fin n, ∀ j : Fin m, α i = some j → j ∈ s := by
    intro s α; rw [Fintype.mem_piFinset]
    refine ⟨fun h i j hij ↦ ?_, fun h i ↦ ?_⟩
    · have hi := h i; rw [hij, Finset.mem_insert, Finset.mem_image] at hi
      rcases hi with hbad | ⟨k, hk, hkj⟩
      · cases hbad
      · cases hkj; exact hk
    · cases hα : α i with
      | none => exact Finset.mem_insert_self _ _
      | some j => exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, h i j hα, rfl⟩)
  have h1 : ∀ s ∈ (Finset.univ : Finset (Fin m)).powerset,
      ∑ α ∈ Fintype.piFinset (fun _ : Fin n ↦ insert (none : Option (Fin m)) (s.image some)),
        (-1 : ℤ) ^ (m - s.card) • A (fun i ↦ val (α i)) =
      ∑ α : Fin n → Option (Fin m),
        if (∀ i : Fin n, ∀ j : Fin m, α i = some j → j ∈ s) then
          (-1 : ℤ) ^ (m - s.card) • A (fun i ↦ val (α i))
        else 0 := fun s _ ↦ by
    rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ (fun _ _ ↦ rfl); ext α; simp [hmem_pi]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : ∀ α : Fin n → Option (Fin m),
      (∑ s ∈ (Finset.univ : Finset (Fin m)).powerset,
        if (∀ i : Fin n, ∀ j : Fin m, α i = some j → j ∈ s) then
          (-1 : ℤ) ^ (m - s.card) • A (fun i ↦ val (α i))
        else 0) =
      if ∀ j : Fin m, ∃ i : Fin n, α i = some j then A (fun i ↦ val (α i)) else 0 := fun α ↦ by
    rw [← Finset.sum_filter, ← Finset.sum_smul, alternating_sum_superset_eq]
    split_ifs <;> simp
  simp_rw [h2, ← Finset.sum_filter]
  rfl

theorem iterDiffOp_diag_eq_zero_of_gt {G S : Type*} [AddCommSemigroup G] [AddCommGroup S]
    {n m : ℕ} (hmn : n < m) {A : (Fin n → G) → S} (hA : IsMultiAdditive n A)
    (y : Fin m → G) (x : G) : iterDiffOp y (diag A) x = 0 := by
  classical
  rw [iterDiffOp_diag_raw hA]
  apply Finset.sum_eq_zero; intro α hα
  rw [Finset.mem_filter] at hα
  exfalso
  let img := (Finset.univ : Finset (Fin n)).image α
  have hsub : (Finset.univ : Finset (Fin m)).image (Option.some (α := Fin m)) ⊆ img := by
    intro o ho; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ho
    obtain ⟨i, hi⟩ := hα.2 j
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩
  have hcard1 : ((Finset.univ : Finset (Fin m)).image (Option.some (α := Fin m))).card = m := by
    rw [Finset.card_image_of_injective _ (Option.some_injective (Fin m)), Finset.card_univ,
      Fintype.card_fin]
  have hcard2 : img.card ≤ n :=
    Finset.card_image_le.trans_eq (by rw [Finset.card_univ, Fintype.card_fin])
  have hle := (Finset.card_le_card hsub).trans hcard2
  omega

theorem iterDiffOp_diag_eq_factorial_smul {G S : Type*} [AddCommSemigroup G] [AddCommGroup S]
    {n : ℕ} {A : (Fin n → G) → S} (hS : IsSymmetric n A) (hA : IsMultiAdditive n A)
    (y : Fin n → G) (x : G) : iterDiffOp y (diag A) x = n.factorial • A y := by
  classical
  rw [iterDiffOp_diag_raw hA]
  have hbij : (∑ α ∈ (Finset.univ : Finset (Fin n → Option (Fin n))).filter
        (fun α ↦ ∀ j : Fin n, ∃ i : Fin n, α i = some j),
      A (fun i ↦ match α i with | none => x | some j => y j)) =
      ∑ σ : Equiv.Perm (Fin n), A (y ∘ σ) := by
    refine (Finset.sum_bij (fun (σ : Equiv.Perm (Fin n)) _ ↦ fun i ↦ some (σ i))
      ?_ ?_ ?_ ?_).symm
    · intro σ _; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, fun j ↦ ⟨σ.symm j, by simp⟩⟩
    · intro σ₁ _ σ₂ _ heq; ext i
      have hi : (some (σ₁ i) : Option (Fin n)) = some (σ₂ i) := congr_fun heq i
      exact congr_arg Fin.val (Option.some.inj hi)
    · intro α hα; rw [Finset.mem_filter] at hα
      have hisSome : ∀ i : Fin n, (α i).isSome := by
        by_contra! hnone_ex
        obtain ⟨i₀, hi₀⟩ := hnone_ex
        have hnone_eq : α i₀ = none := Option.not_isSome_iff_eq_none.mp hi₀
        let S_some := (Finset.univ : Finset (Fin n)).image (Option.some (α := Fin n))
        let img_rest := ((Finset.univ : Finset (Fin n)).erase i₀).image α
        have hsub : S_some ⊆ img_rest := by
          intro o ho; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ho
          obtain ⟨i, hi⟩ := hα.2 j
          have hne : i ≠ i₀ := fun heq ↦ by rw [heq, hnone_eq] at hi; cases hi
          exact Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩, hi⟩
        have hc1 : S_some.card = n := by
          rw [Finset.card_image_of_injective _ (Option.some_injective (Fin n)), Finset.card_univ,
            Fintype.card_fin]
        have hc2 : img_rest.card ≤ n - 1 := Finset.card_image_le.trans_eq <| by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
        have hn_pos : 0 < n := Fin.pos i₀
        have hle := Finset.card_le_card hsub
        omega
      let f : Fin n → Fin n := fun i ↦ (α i).get (hisSome i)
      have hf_eq : ∀ i : Fin n, α i = some (f i) := fun i ↦ (Option.some_get (hisSome i)).symm
      have hf_surj : Function.Surjective f := fun j ↦
        let ⟨i, hi⟩ := hα.2 j; ⟨i, Option.some.inj ((hf_eq i).symm.trans hi)⟩
      exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hf_surj, rfl⟩),
        Finset.mem_univ _, funext fun i ↦ (hf_eq i).symm⟩
    · intro σ _; rfl
  rw [hbij]
  simp_rw [hS _ y, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

theorem iterDiffOp_diag_polarization {G S : Type*} [AddCommSemigroup G] [AddCommGroup S]
    {n m : ℕ} (hnm : n ≤ m) {A : (Fin n → G) → S} (hS : IsSymmetric n A)
    (hA : IsMultiAdditive n A) (y : Fin m → G) (x : G) :
    iterDiffOp y (diag A) x =
      if h : m = n then n.factorial • A (fun i ↦ y (Fin.cast h.symm i)) else 0 := by
  split_ifs with h
  · subst h; exact iterDiffOp_diag_eq_factorial_smul hS hA y x
  · exact iterDiffOp_diag_eq_zero_of_gt (Nat.lt_of_le_of_ne hnm (Ne.symm h)) hA y x

theorem iterate_diffOp_diag_eq_factorial_smul {G S : Type*} [AddCommSemigroup G] [AddCommGroup S]
    {n : ℕ} {A : (Fin n → G) → S} (hS : IsSymmetric n A) (hA : IsMultiAdditive n A)
    (x y : G) : ((diffOp y)^[n] (diag A)) x = n.factorial • diag A y := by
  rw [← iterDiffOp_const_eq_iterate, iterDiffOp_diag_eq_factorial_smul hS hA]; rfl

theorem eq_zero_of_diag_eq_zero_of_pos {G S : Type*} [AddCommSemigroup G] [AddCommGroup S]
    {n : ℕ} (hn : 1 ≤ n)
    (hdiv : Function.Surjective (pnatSMul (⟨n.factorial, Nat.factorial_pos n⟩ : ℕ+) : G → G) ∨
      Function.Injective (fun s : S ↦ n.factorial • s))
    {A : (Fin n → G) → S} (hS : IsSymmetric n A) (hA : IsMultiAdditive n A)
    (hdiag : diag A = 0) : A = 0 := by
  ext y; change A y = 0
  let x₀ : G := y ⟨0, hn⟩
  let nf : ℕ+ := ⟨n.factorial, Nat.factorial_pos n⟩
  have hpol : ∀ z : Fin n → G, n.factorial • A z = 0 := by
    intro z
    have h1 := iterDiffOp_diag_eq_factorial_smul hS hA z x₀
    have hzero_iter : ∀ {m : ℕ} (w : Fin m → G) (x : G), iterDiffOp w (0 : G → S) x = 0 := by
      intro m w x; induction m generalizing x with
      | zero => rfl
      | succ m ih => simp [iterDiffOp_succ, ih]
    rw [hdiag, hzero_iter] at h1; exact h1.symm
  rcases hdiv with hsurj | hinj
  · obtain ⟨u, hu⟩ := hsurj (y ⟨0, hn⟩)
    have hy_upd : y = Function.update y ⟨0, hn⟩ (pnatSMul nf u) := by
      ext i; by_cases hi : i = ⟨0, hn⟩
      · subst hi; rw [Function.update_self, hu]
      · rw [Function.update_of_ne hi]
    rw [hy_upd, hA.update_pnatSMul, pnatSMul_eq_nsmul]
    exact hpol (Function.update y ⟨0, hn⟩ u)
  · exact hinj (by simpa using hpol y)

theorem eq_zero_of_diag_eq_zero {G S : Type*} [AddCommSemigroup G] [Nonempty G] [AddCommGroup S]
    {n : ℕ}
    (hdiv : Function.Surjective (pnatSMul (⟨n.factorial, Nat.factorial_pos n⟩ : ℕ+) : G → G) ∨
      Function.Injective (fun s : S ↦ n.factorial • s))
    {A : (Fin n → G) → S} (hS : IsSymmetric n A) (hA : IsMultiAdditive n A)
    (hdiag : diag A = 0) : A = 0 := by
  cases n with
  | zero =>
    obtain ⟨x₀⟩ := ‹Nonempty G›
    ext y; rw [Subsingleton.elim y Fin.elim0, ← diag_zero_eq_const A x₀, hdiag]; rfl
  | succ m => exact eq_zero_of_diag_eq_zero_of_pos (Nat.succ_pos m) hdiv hS hA hdiag

/-! ### 4. Generalized monomials, generalized polynomials, quadratic functions, and polar forms -/

/-- A function `p : G → S` is a generalized monomial of degree `n` if it is the diagonalization of
a symmetric `n`-additive map `A : (Fin n → G) → S`. -/
@[expose] def IsGenMonomial {G S : Type*} [AddCommSemigroup G] [AddCommSemigroup S] (n : ℕ)
    (p : G → S) : Prop :=
  ∃ A : (Fin n → G) → S, IsSymmetric n A ∧ IsMultiAdditive n A ∧ p = diag A

@[grind =]
theorem isGenMonomial_iff {G S : Type*} [AddCommSemigroup G] [AddCommSemigroup S] {n : ℕ}
    {p : G → S} :
    IsGenMonomial n p ↔
      ∃ A : (Fin n → G) → S, IsSymmetric n A ∧ IsMultiAdditive n A ∧ p = diag A :=
  Iff.rfl

theorem isGenMonomial_zero_iff {G S : Type*} [AddCommSemigroup G] [AddCommSemigroup S]
    {p : G → S} : IsGenMonomial 0 p ↔ ∃ c : S, ∀ x : G, p x = c :=
  exists_diag_zero_iff_exists_const p

theorem isGenMonomial_one_iff {G S : Type*} [AddCommSemigroup G] [AddCommSemigroup S]
    {p : G → S} : IsGenMonomial 1 p ↔ ∃ a : AddHom G S, ∀ x : G, p x = a x := by
  constructor
  · rintro ⟨A, _, hA, rfl⟩
    refine ⟨{ toFun := fun x ↦ A (fun _ ↦ x), map_add' := fun u v ↦ ?_ }, fun _ ↦ rfl⟩
    have h1 := hA (fun _ ↦ u) 0 u v
    have hupd : ∀ z : G, Function.update (fun _ : Fin 1 ↦ u) 0 z = (fun _ ↦ z) := by
      intro z; ext i; rw [Subsingleton.elim i 0, Function.update_self]
    simpa [hupd] using h1
  · rintro ⟨a, ha⟩
    refine ⟨fun x ↦ a (x 0), isSymmetric_one _, fun x i u v ↦ ?_, funext ha⟩
    rw [Subsingleton.elim i 0]; simp [map_add]

theorem isGenMonomial_one_iff_addMonoidHom {G S : Type*} [AddCommMonoid G] [AddCommGroup S]
    {p : G → S} : IsGenMonomial 1 p ↔ ∃ a : G →+ S, ∀ x : G, p x = a x := by
  rw [isGenMonomial_one_iff]
  refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun ⟨a, ha⟩ ↦ ⟨a.toAddHom, ha⟩⟩
  have h0 : a 0 = 0 := add_left_cancel (by rw [← map_add a 0 0, add_zero, add_zero])
  exact ⟨{ toFun := a, map_zero' := h0, map_add' := map_add a }, ha⟩

theorem IsGenMonomial.add {G S : Type*} [AddCommSemigroup G] [AddCommSemigroup S] {n : ℕ}
    {p₁ p₂ : G → S} (hp₁ : IsGenMonomial n p₁) (hp₂ : IsGenMonomial n p₂) :
    IsGenMonomial n (p₁ + p₂) := by
  rcases hp₁ with ⟨A₁, hS₁, hA₁, rfl⟩; rcases hp₂ with ⟨A₂, hS₂, hA₂, rfl⟩
  refine ⟨A₁ + A₂, fun σ x ↦ by simp [hS₁ σ x, hS₂ σ x], fun x i u v ↦ ?_, rfl⟩
  simp only [Pi.add_apply, hA₁ x i u v, hA₂ x i u v]; ac_rfl

theorem IsGenMonomial.smul {R G S : Type*} [Semiring R] [AddCommSemigroup G] [AddCommMonoid S]
    [Module R S] {n : ℕ} {p : G → S} (hp : IsGenMonomial n p) (c : R) :
    IsGenMonomial n (c • p) := by
  rcases hp with ⟨A, hS, hA, rfl⟩
  refine ⟨fun x ↦ c • A x, fun σ x ↦ by simp [hS σ x], fun x i u v ↦ ?_, rfl⟩
  dsimp only; rw [hA x i u v, smul_add]

@[simp]
theorem IsGenMonomial.zero {G S : Type*} [AddCommSemigroup G] [AddCommMonoid S] (n : ℕ) :
    IsGenMonomial n (0 : G → S) :=
  ⟨0, fun _ _ ↦ rfl, fun _ _ _ _ ↦ (zero_add 0).symm, rfl⟩

theorem IsGenMonomial.comp_addHom {G H S : Type*} [AddCommSemigroup G] [AddCommSemigroup H]
    [AddCommSemigroup S] {n : ℕ} {p : H → S} (hp : IsGenMonomial n p) (f : AddHom G H) :
    IsGenMonomial n (p ∘ f) := by
  rcases hp with ⟨A, hS, hA, rfl⟩
  refine ⟨fun x ↦ A (f ∘ x), fun σ x ↦ hS σ (f ∘ x), fun x i u v ↦ ?_, rfl⟩
  dsimp only
  have hupd : ∀ w : G, (f ∘ Function.update x i w) = Function.update (f ∘ x) i (f w) := by
    intro w; ext j; by_cases hj : j = i <;> [subst hj; skip] <;> simp [*]
  rw [hupd, hupd, hupd, map_add, hA]

/-- A function `p : G → S` is a generalized polynomial of degree at most `n` if it is a sum of
generalized monomials of degrees `0, …, n`. -/
@[expose] def IsGenPolyAtMost {G S : Type*} [AddCommSemigroup G] [AddCommMonoid S] (n : ℕ)
    (p : G → S) : Prop :=
  ∃ f : Fin (n + 1) → G → S, (∀ k : Fin (n + 1), IsGenMonomial k.1 (f k)) ∧
    p = ∑ k : Fin (n + 1), f k

@[grind =]
theorem isGenPolyAtMost_iff {G S : Type*} [AddCommSemigroup G] [AddCommMonoid S] {n : ℕ}
    {p : G → S} :
    IsGenPolyAtMost n p ↔
      ∃ f : Fin (n + 1) → G → S, (∀ k : Fin (n + 1), IsGenMonomial k.1 (f k)) ∧
        p = ∑ k : Fin (n + 1), f k :=
  Iff.rfl

/-- A function `p : G → S` is a generalized polynomial if it is a generalized polynomial of degree
at most `n` for some `n : ℕ`. -/
@[expose] def IsGenPoly {G S : Type*} [AddCommSemigroup G] [AddCommMonoid S] (p : G → S) : Prop :=
  ∃ n : ℕ, IsGenPolyAtMost n p

@[simp, grind =]
theorem isGenPoly_iff {G S : Type*} [AddCommSemigroup G] [AddCommMonoid S] {p : G → S} :
    IsGenPoly p ↔ ∃ n : ℕ, IsGenPolyAtMost n p :=
  Iff.rfl

theorem IsGenMonomial.isGenPolyAtMost {G S : Type*} [AddCommSemigroup G] [AddCommMonoid S] {n : ℕ}
    {p : G → S} (hp : IsGenMonomial n p) : IsGenPolyAtMost n p := by
  refine ⟨fun k ↦ if k = Fin.last n then p else 0, fun k ↦ ?_, by simp⟩
  dsimp only; split_ifs with hk
  · subst hk; simpa using hp
  · exact IsGenMonomial.zero k.1

theorem IsGenMonomial.isGenPoly {G S : Type*} [AddCommSemigroup G] [AddCommMonoid S] {n : ℕ}
    {p : G → S} (hp : IsGenMonomial n p) : IsGenPoly p :=
  ⟨n, hp.isGenPolyAtMost⟩

theorem IsGenPolyAtMost.mono {G S : Type*} [AddCommSemigroup G] [AddCommMonoid S] {m n : ℕ}
    (hmn : m ≤ n) {p : G → S} (hp : IsGenPolyAtMost m p) : IsGenPolyAtMost n p := by
  rcases hp with ⟨f, hf, rfl⟩
  refine ⟨fun k ↦ if hk : k.1 < m + 1 then f ⟨k.1, hk⟩ else 0, fun k ↦ ?_, ?_⟩
  · dsimp only; split_ifs with hk
    · exact hf ⟨k.1, hk⟩
    · exact IsGenMonomial.zero k.1
  · symm
    let emb : Fin (m + 1) ↪ Fin (n + 1) := Fin.castLEEmb (Nat.add_le_add_right hmn 1)
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
    · rw [Finset.sum_map]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      change (if hk : j.1 < m + 1 then f ⟨j.1, hk⟩ else 0) = f j
      exact dite_eq_left j.2
    · intro k _ hk
      have hnot : ¬ k.1 < m + 1 := fun hlt ↦
        hk (Finset.mem_map.mpr ⟨⟨k.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      exact dite_eq_right hnot

theorem IsGenPolyAtMost.add {G S : Type*} [AddCommSemigroup G] [AddCommMonoid S] {n : ℕ}
    {p q : G → S} (hp : IsGenPolyAtMost n p) (hq : IsGenPolyAtMost n q) :
    IsGenPolyAtMost n (p + q) := by
  rcases hp with ⟨f, hf, rfl⟩; rcases hq with ⟨g, hg, rfl⟩
  exact ⟨fun k ↦ f k + g k, fun k ↦ (hf k).add (hg k), (Finset.sum_add_distrib).symm⟩

theorem IsGenPoly.add {G S : Type*} [AddCommSemigroup G] [AddCommMonoid S] {p q : G → S}
    (hp : IsGenPoly p) (hq : IsGenPoly q) : IsGenPoly (p + q) := by
  rcases hp with ⟨m, hp⟩; rcases hq with ⟨n, hq⟩
  exact ⟨max m n, (hp.mono (le_max_left m n)).add (hq.mono (le_max_right m n))⟩

theorem IsGenPoly.sum {G S ι : Type*} [AddCommSemigroup G] [AddCommMonoid S] (s : Finset ι)
    {f : ι → G → S} (hf : ∀ i ∈ s, IsGenPoly (f i)) :
    IsGenPoly (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (fun _ : G ↦ ∑ i ∈ (∅ : Finset ι), f i ‹_›) = (0 : G → S) := by ext; simp
    rw [h0]; exact (IsGenMonomial.zero 0).isGenPoly
  | insert a t hat ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a t, f i x) = f a + (fun x ↦ ∑ i ∈ t, f i x) := by
      ext x; exact Finset.sum_insert hat
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem IsGenPolyAtMost.iterDiffOp_eq_zero_of_gt {G S : Type*} [AddCommSemigroup G]
    [AddCommGroup S] {n m : ℕ} (hnm : n < m) {p : G → S} (hp : IsGenPolyAtMost n p)
    (y : Fin m → G) (x : G) : iterDiffOp y p x = 0 := by
  rcases hp with ⟨f, hf, rfl⟩
  have hfn : (∑ k : Fin (n + 1), f k) = fun z ↦ ∑ k : Fin (n + 1), f k z := by ext z; simp
  rw [hfn, iterDiffOp_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rcases hf k with ⟨A, _, hA, hfk⟩; rw [hfk]
  exact iterDiffOp_diag_eq_zero_of_gt (Nat.lt_of_lt_of_le k.2 hnm) hA y x

/-- A function `p : M → S` on a commutative multiplicative group `M` is a generalized polynomial of
degree at most `n` if `p ∘ Additive.toMul` is a generalized polynomial of degree at most `n` on
`Additive M`. -/
@[expose] def IsMulGenPolyAtMost {M S : Type*} [CommGroup M] [AddCommMonoid S] (n : ℕ)
    (p : M → S) : Prop :=
  IsGenPolyAtMost (G := Additive M) n (p ∘ Additive.toMul)

@[grind =]
theorem isMulGenPolyAtMost_iff {M S : Type*} [CommGroup M] [AddCommMonoid S] {n : ℕ} {p : M → S} :
    IsMulGenPolyAtMost n p ↔ IsGenPolyAtMost (G := Additive M) n (p ∘ Additive.toMul) :=
  Iff.rfl

/-- A function `p : M → S` on a commutative multiplicative group `M` is a generalized polynomial if
it has degree at most `n` for some `n : ℕ`. -/
@[expose] def IsMulGenPoly {M S : Type*} [CommGroup M] [AddCommMonoid S] (p : M → S) : Prop :=
  IsGenPoly (G := Additive M) (p ∘ Additive.toMul)

@[grind =]
theorem isMulGenPoly_iff {M S : Type*} [CommGroup M] [AddCommMonoid S] {p : M → S} :
    IsMulGenPoly p ↔ ∃ n : ℕ, IsMulGenPolyAtMost n p :=
  Iff.rfl

/-- A function `q : G → S` is quadratic if it is a generalized monomial of degree `2`. -/
@[expose] def IsQuadraticFun {G S : Type*} [AddCommSemigroup G] [AddCommSemigroup S] (q : G → S) :
    Prop :=
  IsGenMonomial 2 q

@[grind =]
theorem isQuadraticFun_iff {G S : Type*} [AddCommSemigroup G] [AddCommSemigroup S] {q : G → S} :
    IsQuadraticFun q ↔
      ∃ A : (Fin 2 → G) → S, IsSymmetric 2 A ∧ IsMultiAdditive 2 A ∧ q = diag A :=
  Iff.rfl

theorem isQuadraticFun_iff_exists_biadditive {G S : Type*} [AddCommSemigroup G]
    [AddCommSemigroup S] {q : G → S} :
    IsQuadraticFun q ↔
      ∃ B : G → G → S, (∀ x y : G, B x y = B y x) ∧
        (∀ x y z : G, B (x + y) z = B x z + B y z) ∧
        (∀ x y z : G, B x (y + z) = B x y + B x z) ∧
        ∀ x : G, q x = B x x := by
  constructor
  · rintro ⟨A, hS, hA, rfl⟩
    refine ⟨fun x y ↦ A ![x, y], fun x y ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_, fun x ↦ ?_⟩
    · dsimp only
      have hswap := hS (Equiv.swap 0 1) ![x, y]
      have hcomp : (![x, y] ∘ Equiv.swap (0 : Fin 2) 1) = ![y, x] := by
        ext i; fin_cases i <;> rfl
      rw [← hswap, hcomp]
    · have hu : ∀ w : G, Function.update ![x, z] 0 w = ![w, z] := by
        intro w; ext i; fin_cases i <;> rfl
      simpa [hu] using hA ![x, z] 0 x y
    · have hu : ∀ w : G, Function.update ![x, y] 1 w = ![x, w] := by
        intro w; ext i; fin_cases i <;> rfl
      simpa [hu] using hA ![x, y] 1 y z
    · change A (fun _ ↦ x) = A ![x, x]; congr 1; ext i; fin_cases i <;> rfl
  · rintro ⟨B, hsymm, hleft, hright, hdiag⟩
    refine ⟨fun v ↦ B (v 0) (v 1), fun σ v ↦ ?_, fun v i u w ↦ ?_, funext hdiag⟩
    · change B (v (σ 0)) (v (σ 1)) = B (v 0) (v 1)
      have h0 : σ 0 = 0 ∨ σ 0 = 1 := by have := (σ 0).2; omega
      rcases h0 with h0 | h0
      · have h1 : σ 1 = 1 := by
          have hne : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
          have := (σ 1).2; omega
        rw [h0, h1]
      · have h1 : σ 1 = 0 := by
          have hne : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
          have := (σ 1).2; omega
        rw [h0, h1]; exact hsymm (v 1) (v 0)
    · fin_cases i
      · simpa using hleft u w (v 1)
      · simpa using hright (v 0) u w

theorem IsQuadraticFun.isGenPoly {G S : Type*} [AddCommSemigroup G] [AddCommMonoid S] {q : G → S}
    (hq : IsQuadraticFun q) : IsGenPoly q :=
  IsGenMonomial.isGenPoly hq

theorem IsQuadraticFun.map_zero {G S : Type*} [AddCommGroup G] [AddCommGroup S] {q : G → S}
    (hq : IsQuadraticFun q) : q 0 = 0 := by
  rcases hq with ⟨A, _, hA, rfl⟩; exact hA.map_eq_zero_of_eq_zero (i := 0) rfl

theorem IsQuadraticFun.map_neg {G S : Type*} [AddCommGroup G] [AddCommGroup S] {q : G → S}
    (hq : IsQuadraticFun q) (x : G) : q (-x) = q x := by
  rcases hq with ⟨A, _, hA, rfl⟩; simpa using hA.diag_zsmul (-1) x

theorem IsQuadraticFun.map_zsmul {G S : Type*} [AddCommGroup G] [AddCommGroup S] {q : G → S}
    (hq : IsQuadraticFun q) (k : ℤ) (x : G) : q (k • x) = (k ^ 2) • q x := by
  rcases hq with ⟨A, _, hA, rfl⟩; exact hA.diag_zsmul k x

theorem IsQuadraticFun.map_zsmul_ring {G K : Type*} [AddCommGroup G] [CommRing K] {q : G → K}
    (hq : IsQuadraticFun q) (k : ℤ) (x : G) : q (k • x) = (k : K) ^ 2 * q x := by
  rw [hq.map_zsmul, zsmul_eq_mul, Int.cast_pow]

theorem IsQuadraticFun.map_rat_smul_field {G K : Type*} [AddCommGroup G] [Module ℚ G] [Field K]
    [CharZero K] {q : G → K} (hq : IsQuadraticFun q) (r : ℚ) (x : G) :
    q (r • x) = (r : K) ^ 2 * q x := by
  rcases hq with ⟨A, _, hA, rfl⟩; rw [hA.diag_rat_smul r x, Rat.smul_def, Rat.cast_pow]

theorem IsQuadraticFun.parallelogram {G S : Type*} [AddCommGroup G] [AddCommGroup S] {q : G → S}
    (hq : IsQuadraticFun q) (x y : G) :
    q (x + y) + q (x - y) = 2 • q x + 2 • q y := by
  obtain ⟨B, _, hleft, hright, hdiag⟩ := isQuadraticFun_iff_exists_biadditive.mp hq
  have hsub_l : ∀ u v z : G, B (u - v) z = B u z - B v z := fun u v z ↦
    eq_sub_of_add_eq (by rw [← hleft, sub_add_cancel])
  have hsub_r : ∀ z u v : G, B z (u - v) = B z u - B z v := fun z u v ↦
    eq_sub_of_add_eq (by rw [← hright, sub_add_cancel])
  rw [hdiag (x + y), hdiag (x - y), hdiag x, hdiag y, hleft, hright, hright,
    hsub_l, hsub_r, hsub_r, two_nsmul, two_nsmul]
  abel

/-- Symmetric polarization `(q (x + y) - q x - q y) / 2` associated with a function `q : G → K`. -/
@[expose] def polarForm {G K : Type*} [AddCommSemigroup G] [Field K] (q : G → K) (x y : G) : K :=
  (q (x + y) - q x - q y) / 2

@[grind =]
theorem polarForm_apply {G K : Type*} [AddCommSemigroup G] [Field K] (q : G → K) (x y : G) :
    polarForm q x y = (q (x + y) - q x - q y) / 2 :=
  rfl

theorem polarForm_comm {G K : Type*} [AddCommSemigroup G] [Field K] (q : G → K) (x y : G) :
    polarForm q x y = polarForm q y x := by
  simp only [polarForm_apply, add_comm x y]; ring

theorem polarForm_eq_of_biadditive {G K : Type*} [AddCommSemigroup G] [Field K] [CharZero K]
    {q : G → K} {B : G → G → K} (hsymm : ∀ x y : G, B x y = B y x)
    (hleft : ∀ x y z : G, B (x + y) z = B x z + B y z)
    (hright : ∀ x y z : G, B x (y + z) = B x y + B x z)
    (hdiag : ∀ x : G, q x = B x x) (x y : G) : polarForm q x y = B x y := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  rw [polarForm_apply, hdiag (x + y), hdiag x, hdiag y, hleft, hright, hright, hsymm y x]
  field_simp [h2]; ring

theorem biadditive_unique_of_diag_eq {G K : Type*} [AddCommSemigroup G] [Field K] [CharZero K]
    {B₁ B₂ : G → G → K}
    (hs₁ : ∀ x y : G, B₁ x y = B₁ y x) (hl₁ : ∀ x y z : G, B₁ (x + y) z = B₁ x z + B₁ y z)
    (hr₁ : ∀ x y z : G, B₁ x (y + z) = B₁ x y + B₁ x z)
    (hs₂ : ∀ x y : G, B₂ x y = B₂ y x) (hl₂ : ∀ x y z : G, B₂ (x + y) z = B₂ x z + B₂ y z)
    (hr₂ : ∀ x y z : G, B₂ x (y + z) = B₂ x y + B₂ x z)
    (hdiag : ∀ x : G, B₁ x x = B₂ x x) (x y : G) : B₁ x y = B₂ x y := by
  rw [← polarForm_eq_of_biadditive hs₁ hl₁ hr₁ (fun _ ↦ rfl) x y,
    polarForm_eq_of_biadditive hs₂ hl₂ hr₂ hdiag x y]

@[simp]
theorem IsQuadraticFun.polarForm_self {G K : Type*} [AddCommSemigroup G] [Field K] [CharZero K]
    {q : G → K} (hq : IsQuadraticFun q) (x : G) : polarForm q x x = q x := by
  obtain ⟨B, hs, hl, hr, hd⟩ := isQuadraticFun_iff_exists_biadditive.mp hq
  rw [polarForm_eq_of_biadditive hs hl hr hd, hd]

theorem IsQuadraticFun.polarForm_add_left {G K : Type*} [AddCommSemigroup G] [Field K] [CharZero K]
    {q : G → K} (hq : IsQuadraticFun q) (x y z : G) :
    polarForm q (x + y) z = polarForm q x z + polarForm q y z := by
  obtain ⟨B, hs, hl, hr, hd⟩ := isQuadraticFun_iff_exists_biadditive.mp hq
  simp_rw [polarForm_eq_of_biadditive hs hl hr hd]; exact hl x y z

theorem IsQuadraticFun.polarForm_add_right {G K : Type*} [AddCommSemigroup G] [Field K] [CharZero K]
    {q : G → K} (hq : IsQuadraticFun q) (x y z : G) :
    polarForm q x (y + z) = polarForm q x y + polarForm q x z := by
  rw [polarForm_comm q x (y + z), hq.polarForm_add_left, polarForm_comm q y x,
    polarForm_comm q z x]

/-- Left slice `x ↦ polarForm q x y` of a quadratic function's polar form as an additive monoid
homomorphism. -/
@[expose] def IsQuadraticFun.polarAddMonoidHomLeft {G K : Type*} [AddCommGroup G] [Field K]
    [CharZero K] {q : G → K} (hq : IsQuadraticFun q) (y : G) : G →+ K where
  toFun x := polarForm q x y
  map_zero' := add_left_cancel (a := polarForm q 0 y)
    (by rw [← hq.polarForm_add_left 0 0 y, add_zero, add_zero])
  map_add' x₁ x₂ := hq.polarForm_add_left x₁ x₂ y

@[simp]
theorem IsQuadraticFun.polarAddMonoidHomLeft_apply {G K : Type*} [AddCommGroup G] [Field K]
    [CharZero K] {q : G → K} (hq : IsQuadraticFun q) (y x : G) :
    hq.polarAddMonoidHomLeft y x = polarForm q x y :=
  rfl

theorem isQuadraticFun_iff_parallelogram {G K : Type*} [AddCommGroup G] [Field K] [CharZero K]
    {q : G → K} :
    IsQuadraticFun q ↔ ∀ x y : G, q (x + y) + q (x - y) = 2 * q x + 2 * q y := by
  refine ⟨fun hq x y ↦ by simpa [two_mul] using hq.parallelogram x y, fun hpar ↦ ?_⟩
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have hq0 : q 0 = 0 := by
    have h0 := hpar 0 0; rw [add_zero, sub_zero] at h0; linear_combination -h0 / 2
  have hq2 : ∀ x : G, q (x + x) = 4 * q x := by
    intro x; have hx := hpar x x; rw [sub_self, hq0, add_zero] at hx; linear_combination hx
  have hleft : ∀ x y z : G, polarForm q (x + y) z = polarForm q x z + polarForm q y z := by
    intro x y z
    have hp1 := hpar (x + z) y
    have hp2 := hpar x (y + z)
    have hp3 := hpar (x - y) z
    have hp4 := hpar x y
    have ha1 : x + z + y = x + y + z := by abel
    have ha2 : x + z - y = x - y + z := by abel
    have ha3 : x + (y + z) = x + y + z := by abel
    have ha4 : x - (y + z) = x - y - z := by abel
    rw [ha1, ha2] at hp1
    rw [ha3, ha4] at hp2
    simp only [polarForm_apply]
    linear_combination (hp1 + hp2 - hp3 - 2 * hp4) / 4
  rw [isQuadraticFun_iff_exists_biadditive]
  refine ⟨polarForm q, polarForm_comm q, hleft, fun x y z ↦ ?_, fun x ↦ ?_⟩
  · rw [polarForm_comm q x (y + z), hleft, polarForm_comm q y x, polarForm_comm q z x]
  · simp only [polarForm_apply, hq2 x]; field_simp [h2]; ring

theorem IsQuadraticFun.add {G S : Type*} [AddCommSemigroup G] [AddCommSemigroup S] {q₁ q₂ : G → S}
    (hq₁ : IsQuadraticFun q₁) (hq₂ : IsQuadraticFun q₂) : IsQuadraticFun (q₁ + q₂) :=
  IsGenMonomial.add hq₁ hq₂

theorem IsQuadraticFun.neg {G S : Type*} [AddCommSemigroup G] [AddCommGroup S] {q : G → S}
    (hq : IsQuadraticFun q) : IsQuadraticFun (-q) := by
  have h := IsGenMonomial.smul (R := ℤ) hq (-1)
  rwa [neg_one_zsmul] at h

theorem IsQuadraticFun.sub {G S : Type*} [AddCommSemigroup G] [AddCommGroup S] {q₁ q₂ : G → S}
    (hq₁ : IsQuadraticFun q₁) (hq₂ : IsQuadraticFun q₂) : IsQuadraticFun (q₁ - q₂) := by
  rw [sub_eq_add_neg]; exact hq₁.add hq₂.neg

theorem IsQuadraticFun.smul {R G S : Type*} [Semiring R] [AddCommSemigroup G] [AddCommMonoid S]
    [Module R S] {q : G → S} (hq : IsQuadraticFun q) (c : R) : IsQuadraticFun (c • q) :=
  IsGenMonomial.smul hq c

theorem IsQuadraticFun.comp_addMonoidHom {G H S : Type*} [AddCommMonoid G] [AddCommMonoid H]
    [AddCommSemigroup S] {q : H → S} (hq : IsQuadraticFun q) (f : G →+ H) :
    IsQuadraticFun (q ∘ f) :=
  IsGenMonomial.comp_addHom hq f.toAddHom

theorem IsQuadraticFun.mul_addMonoidHom {G K : Type*} [AddCommMonoid G] [Field K] [CharZero K]
    (a₁ a₂ : G →+ K) : IsQuadraticFun (fun x ↦ a₁ x * a₂ x) := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  rw [isQuadraticFun_iff_exists_biadditive]
  refine ⟨fun x y ↦ (a₁ x * a₂ y + a₁ y * a₂ x) / 2, fun x y ↦ by ring,
    fun x y z ↦ by simp only [map_add]; ring, fun x y z ↦ by simp only [map_add]; ring,
    fun x ↦ by field_simp [h2]; ring⟩

/-! ### 5. Normal polynomials -/

/-- A function `p : G → K` is a normal polynomial if it lies in the algebra generated by finitely
many additive maps `G →+ K`, i.e., `p x = MvPolynomial.eval (fun i ↦ a i x) P`. -/
@[expose] def IsNormalPoly {G K : Type*} [AddCommGroup G] [CommRing K] (p : G → K) : Prop :=
  ∃ (n : ℕ) (P : MvPolynomial (Fin n) K) (a : Fin n → (G →+ K)),
    ∀ x : G, p x = MvPolynomial.eval (fun i ↦ a i x) P

@[simp, grind =]
theorem isNormalPoly_iff {G K : Type*} [AddCommGroup G] [CommRing K] {p : G → K} :
    IsNormalPoly p ↔ ∃ (n : ℕ) (P : MvPolynomial (Fin n) K) (a : Fin n → (G →+ K)),
      ∀ x : G, p x = MvPolynomial.eval (fun i ↦ a i x) P :=
  Iff.rfl

theorem isNormalPoly_iff_pos {G K : Type*} [AddCommGroup G] [CommRing K] {p : G → K} :
    IsNormalPoly p ↔ ∃ (n : ℕ), 1 ≤ n ∧ ∃ (P : MvPolynomial (Fin n) K) (a : Fin n → (G →+ K)),
      ∀ x : G, p x = MvPolynomial.eval (fun i ↦ a i x) P := by
  refine ⟨?_, fun ⟨n, _, P, a, hp⟩ ↦ ⟨n, P, a, hp⟩⟩
  rintro ⟨n, P, a, hp⟩
  cases n with
  | zero =>
    refine ⟨1, le_rfl, MvPolynomial.C (MvPolynomial.eval Fin.elim0 P), fun _ ↦ 0, fun x ↦ ?_⟩
    rw [hp x, MvPolynomial.eval_C]
    exact congr_arg (fun f ↦ MvPolynomial.eval f P) (funext fun i ↦ i.elim0)
  | succ m => exact ⟨m + 1, Nat.succ_pos m, P, a, hp⟩

theorem IsNormalPoly.const {G K : Type*} [AddCommGroup G] [CommRing K] (c : K) :
    IsNormalPoly (fun _ : G ↦ c) :=
  ⟨0, MvPolynomial.C c, Fin.elim0, fun _ ↦ (MvPolynomial.eval_C c).symm⟩

theorem IsNormalPoly.add {G K : Type*} [AddCommGroup G] [CommRing K] {p q : G → K}
    (hp : IsNormalPoly p) (hq : IsNormalPoly q) : IsNormalPoly (p + q) := by
  rcases hp with ⟨m, P, a, hp⟩; rcases hq with ⟨n, Q, b, hq⟩
  refine ⟨m + n, MvPolynomial.rename (Fin.castAdd n) P + MvPolynomial.rename (Fin.natAdd m) Q,
    Fin.append a b, fun x ↦ ?_⟩
  simp only [Pi.add_apply, hp x, hq x, map_add, MvPolynomial.eval_rename]
  congr 2 <;> ext i <;> simp [Function.comp_apply]

theorem isGenMonomial_const_mul_prod_addMonoidHom {G K : Type*} [AddCommGroup G] [Field K]
    [CharZero K] {k : ℕ} (c : K) (b : Fin k → (G →+ K)) :
    IsGenMonomial k (fun x : G ↦ c * ∏ j : Fin k, b j x) := by
  have hfac : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos k).ne'
  let A : (Fin k → G) → K := fun v ↦
    (c / (k.factorial : K)) * ∑ σ : Equiv.Perm (Fin k), ∏ j : Fin k, b j (v (σ j))
  refine ⟨A, fun τ v ↦ ?_, fun v i u w ↦ ?_, ?_⟩
  · simp only [A]; congr 1
    exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun _ ↦ rfl
  · simp only [A, ← mul_add, ← Finset.sum_add_distrib]; congr 1
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    let j₀ : Fin k := σ.symm i
    have hj₀ : σ j₀ = i := σ.apply_symm_apply i
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
    have hrest : ∀ z : G, ∏ j ∈ Finset.univ.erase j₀, b j (Function.update v i z (σ j)) =
        ∏ j ∈ Finset.univ.erase j₀, b j (v (σ j)) := fun z ↦
      Finset.prod_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (fun heq ↦
          (Finset.mem_erase.mp hj).1 (σ.injective (heq.trans hj₀.symm)))]
    rw [hrest (u + w), hrest u, hrest w, hj₀, Function.update_self, Function.update_self,
      Function.update_self, map_add, add_mul]
  · ext x
    simp only [diag_apply, A, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [hfac]

/-- Every normal polynomial `p : G → K` into `[Field K] [CharZero K]` is a generalized
polynomial. -/
theorem IsNormalPoly.isGenPoly {G K : Type*} [AddCommGroup G] [Field K] [CharZero K] {p : G → K}
    (hp : IsNormalPoly p) : IsGenPoly p := by
  rcases hp with ⟨n, P, a, hp_eq⟩
  have hp' : p = fun x ↦ MvPolynomial.eval (fun i ↦ a i x) P := funext hp_eq
  rw [hp']
  have hmono : ∀ (u : Fin n →₀ ℕ) (c : K),
      ∃ (k : ℕ) (c' : K) (b : Fin k → (G →+ K)),
        ∀ x : G, MvPolynomial.eval (fun i ↦ a i x) (MvPolynomial.monomial u c) =
          c' * ∏ j : Fin k, b j x := by
    refine MvPolynomial.induction_on_monomial
      (motive := fun Q ↦ ∃ (k : ℕ) (c' : K) (b : Fin k → (G →+ K)),
        ∀ x : G, MvPolynomial.eval (fun i ↦ a i x) Q = c' * ∏ j : Fin k, b j x)
      (fun c' ↦ ⟨0, c', Fin.elim0, fun _ ↦ by simp⟩)
      (fun Q i₀ ⟨k, c', b, hQ⟩ ↦ ⟨k + 1, c', Fin.snoc b (a i₀), fun x ↦ by
        rw [map_mul, hQ x, MvPolynomial.eval_X, Fin.prod_univ_castSucc, mul_assoc]
        simp [Fin.snoc_castSucc, Fin.snoc_last]⟩)
  refine MvPolynomial.induction_on' P
    (fun u c ↦ ?_)
    (fun Q R hQ hR ↦ ?_)
  · obtain ⟨k, c', b, h⟩ := hmono u c
    rw [show (fun x ↦ MvPolynomial.eval (fun i ↦ a i x) (MvPolynomial.monomial u c)) =
        fun x ↦ c' * ∏ j : Fin k, b j x from funext h]
    exact (isGenMonomial_const_mul_prod_addMonoidHom c' b).isGenPoly
  · rw [show (fun x ↦ MvPolynomial.eval (fun i ↦ a i x) (Q + R)) =
        (fun x ↦ MvPolynomial.eval (fun i ↦ a i x) Q) +
          (fun x ↦ MvPolynomial.eval (fun i ↦ a i x) R) from funext fun _ ↦ map_add _ _ _]
    exact hQ.add hR

end Papers.arxiv_2403_00518
