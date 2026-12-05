module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Telveenus, "An RSA Cryptosystem over a
   Halidon Group Ring of a Dihedral Group", arXiv:2410.20912, https://arxiv.org/abs/2410.20912.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Ring

/-!
# Core Definitions for the Dihedral Halidon Group Ring RSA Cryptosystem

Formalizes the foundational algebraic definitions from Sections 1 and 2 of A. Telveenus,
*An RSA Cryptosystem over a Halidon Group Ring of a Dihedral Group* (`arXiv:2410.20912`),
together with basic semantic API lemmas proved under standard Lean axioms.

## Main definitions

- `Papers.arxiv_2410_20912.IsHalidonPrimitiveRoot`: primitive `m`-th root of unity in a ring
  with unity (allowing zero divisors), requiring `m` to be the least positive integer with
  `ω ^ m = 1` and `∑ k ∈ range m, (ω ^ r) ^ k = 0` for all `0 < r < m`.
- `Papers.arxiv_2410_20912.IsHalidonRing`: a ring `R` with unity that has an invertible index
  `m` and a halidon primitive `m`-th root of unity.
- `Papers.arxiv_2410_20912.dihedralGenA`, `Papers.arxiv_2410_20912.dihedralGenB`: the
  generators `a = r 1` and `b = sr 0` of `DihedralGroup m`.
- `Papers.arxiv_2410_20912.rotCoeff`, `Papers.arxiv_2410_20912.refCoeff`,
  `Papers.arxiv_2410_20912.ofDihedralCoeffs`: coefficient extraction and reconstruction for
  `MonoidAlgebra R (DihedralGroup m)` in the basis `{a ^ i, a ^ i * b}`.
- `Papers.arxiv_2410_20912.dihedralBlockMatrix`, `Papers.arxiv_2410_20912.dihedralMatrix`:
  the `2m × 2m` block-circulant matrix `A_u` of Theorem 1 built from row-circulant blocks
  `(Matrix.circulant ·)ᵀ`.
- `Papers.arxiv_2410_20912.lambdaCoeff`, `Papers.arxiv_2410_20912.gammaCoeff`,
  `Papers.arxiv_2410_20912.deltaCoeff`, `Papers.arxiv_2410_20912.etaCoeff`,
  `Papers.arxiv_2410_20912.blockDet`, `Papers.arxiv_2410_20912.lCoeff`,
  `Papers.arxiv_2410_20912.sCoeff`, `Papers.arxiv_2410_20912.halidonDihedralInv`:
  the Fourier coefficients and explicit inverse map of Theorems 2 (`rd5`) and 3 (`rd6`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2410_20912

/-! ### Section 1: Halidon primitive roots of unity and halidon rings -/

section HalidonRing

/-- An element `ω` in a ring `R` with unity is a *halidon primitive `m`-th root of unity*
(`arXiv:2410.20912`, Section 1) if `m` is the least positive integer with `ω ^ m = 1` and
`∑ k ∈ Finset.range m, (ω ^ r) ^ k = 0` for all `0 < r < m`. -/
structure IsHalidonPrimitiveRoot {R : Type*} [Ring R] (ω : R) (m : ℕ) : Prop where
  /-- The index `m` is positive. -/
  pos : 0 < m
  /-- `ω` is an `m`-th root of unity. -/
  pow_eq_one : ω ^ m = 1
  /-- `m` is the least positive integer with `ω ^ m = 1`. -/
  pow_ne_one : ∀ k : ℕ, 0 < k → k < m → ω ^ k ≠ 1
  /-- Orthogonality of geometric sums for all nontrivial powers `0 < r < m`. -/
  sum_pow_eq_zero : ∀ r : ℕ, 0 < r → r < m → ∑ k ∈ Finset.range m, (ω ^ r) ^ k = 0

/-- A ring `R` with unity is a *halidon ring with index `m`* (`arXiv:2410.20912`, Section 1)
if `m` is invertible in `R` and `R` contains a halidon primitive `m`-th root of unity. -/
structure IsHalidonRing (R : Type*) [Ring R] (m : ℕ) : Prop where
  /-- The index `m` is invertible in `R`. -/
  isUnit_index : IsUnit (m : R)
  /-- Existence of a halidon primitive `m`-th root of unity in `R`. -/
  exists_primitiveRoot : ∃ ω : R, IsHalidonPrimitiveRoot ω m

/-- A halidon primitive `m`-th root of unity is a unit with inverse `ω ^ (m - 1)`. -/
theorem IsHalidonPrimitiveRoot.isUnit {R : Type*} [Ring R] {ω : R} {m : ℕ}
    (hω : IsHalidonPrimitiveRoot ω m) : IsUnit ω := by
  refine ⟨⟨ω, ω ^ (m - 1), ?_, ?_⟩, rfl⟩
  · rw [← pow_succ', Nat.sub_add_cancel hω.pos, hω.pow_eq_one]
  · rw [← pow_succ, Nat.sub_add_cancel hω.pos, hω.pow_eq_one]

/-- The bundled unit associated to a halidon primitive `m`-th root of unity. -/
def IsHalidonPrimitiveRoot.toUnit {R : Type*} [Ring R] {ω : R} {m : ℕ}
    (hω : IsHalidonPrimitiveRoot ω m) : Rˣ where
  val := ω
  inv := ω ^ (m - 1)
  val_inv := by rw [← pow_succ', Nat.sub_add_cancel hω.pos, hω.pow_eq_one]
  inv_val := by rw [← pow_succ, Nat.sub_add_cancel hω.pos, hω.pow_eq_one]

@[simp]
theorem IsHalidonPrimitiveRoot.val_toUnit {R : Type*} [Ring R] {ω : R} {m : ℕ}
    (hω : IsHalidonPrimitiveRoot ω m) : (hω.toUnit : R) = ω := by rfl

/-- Reduction of natural-number exponents modulo `m` for a halidon primitive `m`-th root. -/
theorem IsHalidonPrimitiveRoot.pow_mod {R : Type*} [Ring R] {ω : R} {m : ℕ}
    (hω : IsHalidonPrimitiveRoot ω m) (k : ℕ) : ω ^ (k % m) = ω ^ k := by
  have hdiv : k = m * (k / m) + k % m := (Nat.div_add_mod k m).symm
  conv_rhs => rw [hdiv, pow_add, pow_mul, hω.pow_eq_one, one_pow, one_mul]

/-- Powers of a halidon primitive `m`-th root depend only on the exponent modulo `m`. -/
theorem IsHalidonPrimitiveRoot.pow_eq_of_modEq {R : Type*} [Ring R] {ω : R} {m : ℕ}
    (hω : IsHalidonPrimitiveRoot ω m) {a b : ℕ} (h : a ≡ b [MOD m]) : ω ^ a = ω ^ b := by
  rw [← hω.pow_mod a, ← hω.pow_mod b, h]

/-- Integer powers of `hω.toUnit` depend only on the residue class modulo `m`. -/
theorem IsHalidonPrimitiveRoot.zpow_toUnit_eq_pow_emod {R : Type*} [Ring R] {ω : R} {m : ℕ}
    (hω : IsHalidonPrimitiveRoot ω m) (k : ℤ) :
    ((hω.toUnit ^ k : Rˣ) : R) = ω ^ (k % (m : ℤ)).toNat := by
  have hm0 : (m : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hω.pos)
  have hnonneg : 0 ≤ k % (m : ℤ) := Int.emod_nonneg k hm0
  have hdiv : k = (m : ℤ) * (k / (m : ℤ)) + k % (m : ℤ) := (Int.mul_ediv_add_emod k m).symm
  have hpowm : hω.toUnit ^ (m : ℤ) = 1 := by
    ext
    simp [IsHalidonPrimitiveRoot.val_toUnit, hω.pow_eq_one]
  have hz : hω.toUnit ^ k = hω.toUnit ^ (k % (m : ℤ)) := by
    conv_lhs => rw [hdiv, zpow_add, zpow_mul, hpowm, one_zpow, one_mul]
  have htoNat : (((k % (m : ℤ)).toNat : ℕ) : ℤ) = k % (m : ℤ) := Int.toNat_of_nonneg hnonneg
  conv_lhs =>
    rw [hz, ← htoNat, zpow_natCast, Units.val_pow_eq_pow_val, IsHalidonPrimitiveRoot.val_toUnit]

/-- Every halidon primitive `m`-th root of unity in a commutative ring is a Mathlib
`IsPrimitiveRoot`. -/
theorem IsHalidonPrimitiveRoot.isPrimitiveRoot {R : Type*} [CommRing R] {ω : R} {m : ℕ}
    (hω : IsHalidonPrimitiveRoot ω m) : IsPrimitiveRoot ω m where
  pow_eq_one := hω.pow_eq_one
  dvd_of_pow_eq_one l hl := by
    by_contra hndvd
    have hrem_pos : 0 < l % m := Nat.pos_of_ne_zero fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0)
    have hrem_lt : l % m < m := Nat.mod_lt l hω.pos
    have h1 : ω ^ (l % m) = 1 := by rw [hω.pow_mod, hl]
    exact hω.pow_ne_one (l % m) hrem_pos hrem_lt h1

/-- The multiplicative order of a halidon primitive `m`-th root of unity equals `m`. -/
theorem IsHalidonPrimitiveRoot.orderOf_eq {R : Type*} [Ring R] {ω : R} {m : ℕ}
    (hω : IsHalidonPrimitiveRoot ω m) : orderOf ω = m :=
  (orderOf_eq_iff hω.pos).mpr ⟨hω.pow_eq_one, fun k hlt hpos ↦ hω.pow_ne_one k hpos hlt⟩

/-- Orthogonality sum in the integer-difference form of `arXiv:2410.20912`, Section 1:
`∑ r ∈ Finset.range m, (ω ^ (r * (i - j))) = if (i : ZMod m) = j then m else 0`. -/
theorem IsHalidonPrimitiveRoot.sum_zpow_sub {R : Type*} [Ring R] {ω : R} {m : ℕ}
    (hω : IsHalidonPrimitiveRoot ω m) (i j : ℤ) :
    ∑ r ∈ Finset.range m, ((hω.toUnit ^ ((r : ℤ) * (i - j)) : Rˣ) : R) =
      if (i : ZMod m) = (j : ZMod m) then (m : R) else 0 := by
  have hm0 : (m : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hω.pos)
  set d : ℕ := ((i - j) % (m : ℤ)).toNat
  have hd_nonneg : 0 ≤ (i - j) % (m : ℤ) := Int.emod_nonneg _ hm0
  have hd_lt : d < m := by
    have hlt : (i - j) % (m : ℤ) < m := Int.emod_lt_of_pos _ (Nat.cast_pos.mpr hω.pos)
    omega
  have hterm : ∀ r : ℕ, ((hω.toUnit ^ ((r : ℤ) * (i - j)) : Rˣ) : R) = (ω ^ d) ^ r := by
    intro r
    have h1 : hω.toUnit ^ ((r : ℤ) * (i - j)) = (hω.toUnit ^ (i - j)) ^ r := by
      rw [mul_comm, zpow_mul, zpow_natCast]
    have h2 : ((hω.toUnit ^ (i - j) : Rˣ) : R) = ω ^ d := hω.zpow_toUnit_eq_pow_emod (i - j)
    rw [h1, Units.val_pow_eq_pow_val, h2]
  have hsum : ∑ r ∈ Finset.range m, ((hω.toUnit ^ ((r : ℤ) * (i - j)) : Rˣ) : R) =
      ∑ r ∈ Finset.range m, (ω ^ d) ^ r :=
    Finset.sum_congr rfl fun r _ ↦ hterm r
  rw [hsum]
  have hcond : (i : ZMod m) = (j : ZMod m) ↔ d = 0 := by
    rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · intro hdvd
      have heq : (i - j) % (m : ℤ) = 0 := Int.emod_eq_zero_of_dvd hdvd
      simp [d, heq]
    · intro hd0
      have heq : (i - j) % (m : ℤ) = 0 := by
        have := Int.toNat_of_nonneg hd_nonneg
        omega
      exact Int.dvd_of_emod_eq_zero heq
  split_ifs with hij
  · have hd0 : d = 0 := hcond.mp hij
    simp [hd0]
  · have hdpos : 0 < d := Nat.pos_of_ne_zero fun h0 ↦ hij (hcond.mpr h0)
    exact hω.sum_pow_eq_zero d hdpos hd_lt

/-- Finite-index orthogonality over `Fin m`: `∑ r : Fin m, (ω ^ d) ^ r = m` if `d = 0`
and `0` otherwise. -/
theorem IsHalidonPrimitiveRoot.sum_fin_mul {R : Type*} [Ring R] {ω : R} {m : ℕ} [NeZero m]
    (hω : IsHalidonPrimitiveRoot ω m) (d : Fin m) :
    ∑ r : Fin m, (ω ^ (d : ℕ)) ^ (r : ℕ) = if d = 0 then (m : R) else 0 := by
  have hrange : ∑ r : Fin m, (ω ^ (d : ℕ)) ^ (r : ℕ) =
      ∑ r ∈ Finset.range m, (ω ^ (d : ℕ)) ^ r := by
    rw [Fin.sum_univ_eq_sum_range (fun r ↦ (ω ^ (d : ℕ)) ^ r) m]
  rw [hrange]
  split_ifs with hd
  · simp [hd]
  · have hd_pos : 0 < (d : ℕ) := Nat.pos_of_ne_zero fun h0 ↦ hd (Fin.ext h0)
    exact hω.sum_pow_eq_zero d.val hd_pos d.isLt

/-- Equivalence between the two orthogonality formulations of halidon primitive `m`-th roots
in `arXiv:2410.20912`, Section 1 (lines 65–70). -/
theorem isHalidonPrimitiveRoot_iff_zpow_sum {R : Type*} [Ring R] (ω : R) (m : ℕ) :
    IsHalidonPrimitiveRoot ω m ↔
      0 < m ∧ ω ^ m = 1 ∧ (∀ k : ℕ, 0 < k → k < m → ω ^ k ≠ 1) ∧
      ∃ u : Rˣ, (u : R) = ω ∧
        ∀ i j : ℤ, ∑ r ∈ Finset.range m, ((u ^ ((r : ℤ) * (i - j)) : Rˣ) : R) =
          if (i : ZMod m) = (j : ZMod m) then (m : R) else 0 := by
  constructor
  · intro hω
    exact ⟨hω.pos, hω.pow_eq_one, hω.pow_ne_one, hω.toUnit, rfl, hω.sum_zpow_sub⟩
  · rintro ⟨hpos, hpow, hne, u, hu, hsum⟩
    refine ⟨hpos, hpow, hne, fun r hr0 hrm ↦ ?_⟩
    have h0 := hsum (r : ℤ) 0
    have hne_zmod : ((r : ℤ) : ZMod m) ≠ ((0 : ℤ) : ZMod m) := by
      rw [Int.cast_zero, Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt hr0 hrm
    rw [ite_eq_right hne_zmod] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : (k : ℤ) * ((r : ℤ) - 0) = ((r * k : ℕ) : ℤ) := by
      simp [mul_comm]
    rw [hk, zpow_natCast, Units.val_pow_eq_pow_val, hu, pow_mul]

/-- Over an integral domain, halidon primitive `m`-th roots coincide with Mathlib's
`IsPrimitiveRoot ω m` (for `0 < m`). -/
theorem isHalidonPrimitiveRoot_iff_isPrimitiveRoot_of_isDomain {R : Type*} [CommRing R]
    [IsDomain R] {ω : R} {m : ℕ} :
    IsHalidonPrimitiveRoot ω m ↔ 0 < m ∧ IsPrimitiveRoot ω m := by
  constructor
  · intro hω
    exact ⟨hω.pos, hω.isPrimitiveRoot⟩
  · rintro ⟨hpos, hprim⟩
    refine ⟨hpos, hprim.pow_eq_one, ?_, ?_⟩
    · intro k hk0 hkm hk1
      have hdvd : m ∣ k := hprim.dvd_of_pow_eq_one k hk1
      exact Nat.not_dvd_of_pos_of_lt hk0 hkm hdvd
    · intro r hr0 hrm
      have hne : ω ^ r ≠ 1 := fun h1 ↦
        Nat.not_dvd_of_pos_of_lt hr0 hrm (hprim.dvd_of_pow_eq_one r h1)
      have hsub : ω ^ r - 1 ≠ 0 := sub_ne_zero.mpr hne
      have hmul : (∑ k ∈ Finset.range m, (ω ^ r) ^ k) * (ω ^ r - 1) = 0 := by
        rw [geom_sum_mul, ← pow_mul, mul_comm r m, pow_mul, hprim.pow_eq_one, one_pow, sub_self]
      exact (mul_eq_zero.mp hmul).resolve_right hsub

/-- `1` is a halidon primitive `1`-st root of unity in any ring with unity. -/
theorem isHalidonPrimitiveRoot_one (R : Type*) [Ring R] :
    IsHalidonPrimitiveRoot (1 : R) 1 where
  pos := Nat.one_pos
  pow_eq_one := pow_one 1
  pow_ne_one k hk0 hk1 := by omega
  sum_pow_eq_zero r hr0 hr1 := by omega

/-- Every ring with unity is a trivial halidon ring with index `1`. -/
theorem isHalidonRing_one (R : Type*) [Ring R] : IsHalidonRing R 1 where
  isUnit_index := by simp
  exists_primitiveRoot := ⟨1, isHalidonPrimitiveRoot_one R⟩

/-- `ℤ` is a trivial halidon ring with index `1` and `ω = 1` (`arXiv:2410.20912`, Section 1). -/
theorem isHalidonRing_int_one : IsHalidonRing ℤ 1 :=
  isHalidonRing_one ℤ

/-- The index of any halidon ring is positive. -/
theorem IsHalidonRing.pos {R : Type*} [Ring R] {m : ℕ} (h : IsHalidonRing R m) : 0 < m :=
  let ⟨_, hω⟩ := h.exists_primitiveRoot
  hω.pos

/-- Illustration of `arXiv:2410.20912`, Section 1 (line 65): in a ring with zero divisors
(`ZMod 15`), `7` has multiplicative order `4` (hence satisfies `IsPrimitiveRoot (7 : ZMod 15) 4`)
yet is NOT a halidon primitive `4`-th root of unity because `1 + 7 + 7^2 + 7^3 = 10 ≠ 0` in
`ZMod 15`. -/
theorem isPrimitiveRoot_and_not_halidon_zmod15 :
    IsPrimitiveRoot (7 : ZMod 15) 4 ∧ ¬ IsHalidonPrimitiveRoot (7 : ZMod 15) 4 := by
  constructor
  · refine ⟨by decide, fun l hl ↦ ?_⟩
    have hmod : (7 : ZMod 15) ^ (l % 4) = 1 := by
      have hdiv : l = 4 * (l / 4) + l % 4 := (Nat.div_add_mod l 4).symm
      have h74 : (7 : ZMod 15) ^ 4 = 1 := by decide
      rw [hdiv, pow_add, pow_mul, h74, one_pow, one_mul] at hl
      exact hl
    have hlt : l % 4 < 4 := Nat.mod_lt l (by decide)
    have h0 : l % 4 = 0 := by
      by_cases h1 : l % 4 = 0
      · exact h1
      · have hcases : l % 4 = 1 ∨ l % 4 = 2 ∨ l % 4 = 3 := by omega
        rcases hcases with h | h | h <;> (exfalso; rw [h] at hmod; revert hmod; decide)
    exact Nat.dvd_of_mod_eq_zero h0
  · intro h
    have hsum := h.sum_pow_eq_zero 1 (by decide) (by decide)
    revert hsum
    decide

end HalidonRing

/-! ### Section 2: Dihedral group `D_m` and its group algebra `R D_m` -/

section DihedralGroupAlgebra

/-- The rotation generator `a = r 1` of `DihedralGroup m` (`arXiv:2410.20912`, Section 2). -/
def dihedralGenA (m : ℕ) : DihedralGroup m := DihedralGroup.r 1

/-- The reflection generator `b = sr 0` of `DihedralGroup m` (`arXiv:2410.20912`, Section 2). -/
def dihedralGenB (m : ℕ) : DihedralGroup m := DihedralGroup.sr 0

/-- Powers of the rotation generator: `a ^ k = r k`. -/
theorem dihedralGenA_pow (m k : ℕ) : dihedralGenA m ^ k = DihedralGroup.r (k : ZMod m) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero]
    rfl
  | succ k ih =>
    rw [pow_succ, ih, dihedralGenA, DihedralGroup.r_mul_r, Nat.cast_succ]

/-- The rotation relation `a ^ m = 1` in `DihedralGroup m`. -/
theorem dihedralGenA_pow_self (m : ℕ) : dihedralGenA m ^ m = 1 := by
  rw [dihedralGenA_pow, ZMod.natCast_self]
  rfl

/-- The reflection relation `b ^ 2 = 1` in `DihedralGroup m`. -/
theorem dihedralGenB_sq (m : ℕ) : dihedralGenB m ^ 2 = 1 := by
  rw [sq, dihedralGenB, DihedralGroup.sr_mul_sr, sub_self]
  rfl

/-- The dihedral presentation relation `a * b * a * b = 1`. -/
theorem dihedralGen_abab (m : ℕ) :
    dihedralGenA m * dihedralGenB m * dihedralGenA m * dihedralGenB m = 1 := by
  simp [dihedralGenA, dihedralGenB]

/-- The commutation relation `b * a = a ^ (m - 1) * b` for `0 < m`. -/
theorem dihedralGen_ba {m : ℕ} (hm : 0 < m) :
    dihedralGenB m * dihedralGenA m = dihedralGenA m ^ (m - 1) * dihedralGenB m := by
  rw [dihedralGenA_pow, dihedralGenA, dihedralGenB, DihedralGroup.sr_mul_r, DihedralGroup.r_mul_sr,
    zero_add, zero_sub]
  congr 1
  have hcast : ((m - 1 : ℕ) : ZMod m) + 1 = 0 := by
    have hadd : m - 1 + 1 = m := Nat.sub_add_cancel hm
    have := congrArg (fun n : ℕ ↦ (n : ZMod m)) hadd
    simpa [ZMod.natCast_self] using this
  exact eq_neg_of_add_eq_zero_right hcast

/-- `a ^ k * b = sr (-k)` in `DihedralGroup m`. -/
theorem dihedralGenA_pow_mul_b (m k : ℕ) :
    dihedralGenA m ^ k * dihedralGenB m = DihedralGroup.sr (-(k : ZMod m)) := by
  rw [dihedralGenA_pow, dihedralGenB, DihedralGroup.r_mul_sr, zero_sub]

/-- Rotation coefficient `α_{i+1}` (coefficient of `a ^ i`) of `u ∈ R D_m`. -/
def rotCoeff {R : Type*} [Semiring R] {m : ℕ} (u : MonoidAlgebra R (DihedralGroup m))
    (i : Fin m) : R :=
  u.coeff (DihedralGroup.r (i.val : ZMod m))

/-- Reflection coefficient `α_{m+i+1}` (coefficient of `a ^ i * b`) of `u ∈ R D_m`. -/
def refCoeff {R : Type*} [Semiring R] {m : ℕ} (u : MonoidAlgebra R (DihedralGroup m))
    (i : Fin m) : R :=
  u.coeff (DihedralGroup.sr (-(i.val : ZMod m)))

/-- Equation lemma for `rotCoeff` without requiring downstream unfolding. -/
theorem rotCoeff_eq {R : Type*} [Semiring R] {m : ℕ} (u : MonoidAlgebra R (DihedralGroup m))
    (i : Fin m) : rotCoeff u i = u.coeff (DihedralGroup.r (i.val : ZMod m)) := by rfl

/-- Equation lemma for `refCoeff` without requiring downstream unfolding. -/
theorem refCoeff_eq {R : Type*} [Semiring R] {m : ℕ} (u : MonoidAlgebra R (DihedralGroup m))
    (i : Fin m) : refCoeff u i = u.coeff (DihedralGroup.sr (-(i.val : ZMod m))) := by rfl

/-- Reconstruct an element `∑ i, α i • a ^ i + ∑ i, β i • (a ^ i * b)` of `R D_m`
(`arXiv:2410.20912`, equation (1)). -/
noncomputable def ofDihedralCoeffs {R : Type*} [Semiring R] {m : ℕ} (α β : Fin m → R) :
    MonoidAlgebra R (DihedralGroup m) :=
  ∑ i : Fin m, MonoidAlgebra.single (dihedralGenA m ^ (i : ℕ)) (α i) +
    ∑ i : Fin m, MonoidAlgebra.single (dihedralGenA m ^ (i : ℕ) * dihedralGenB m) (β i)

/-- Casting a `Fin m` index to `ZMod m` is injective. -/
theorem finVal_zmod_inj {m : ℕ} {i j : Fin m}
    (h : (i.val : ZMod m) = (j.val : ZMod m)) : i = j := by
  have : NeZero m := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt i.isLt, ZMod.val_natCast_of_lt j.isLt] at hv
  exact Fin.ext hv

/-- Casting `Fin m` addition to `ZMod m`. -/
theorem finVal_add_zmod {m : ℕ} (i j : Fin m) :
    (((i + j : Fin m).val : ℕ) : ZMod m) = (i.val : ZMod m) + (j.val : ZMod m) := by
  have : NeZero m := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
  change (((i.val + j.val) % m : ℕ) : ZMod m) = _
  rw [ZMod.natCast_mod, Nat.cast_add]

/-- Casting `Fin m` negation to `ZMod m`. -/
theorem finVal_neg_zmod {m : ℕ} (i : Fin m) :
    (((-i : Fin m).val : ℕ) : ZMod m) = -(i.val : ZMod m) := by
  have : NeZero m := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
  have h0 : ((-i + i : Fin m).val : ZMod m) = 0 := by
    have : -i + i = 0 := neg_add_cancel i
    rw [this]
    simp
  rw [finVal_add_zmod] at h0
  exact eq_neg_of_add_eq_zero_left h0

private lemma finVal_sub_zmod {m : ℕ} [NeZero m] (i j : Fin m) :
    (((i - j : Fin m).val : ℕ) : ZMod m) = (i.val : ZMod m) - (j.val : ZMod m) := by
  rw [sub_eq_add_neg, finVal_add_zmod, finVal_neg_zmod, sub_eq_add_neg]

@[simp]
theorem rotCoeff_zero {R : Type*} [Semiring R] {m : ℕ} (i : Fin m) :
    rotCoeff (0 : MonoidAlgebra R (DihedralGroup m)) i = 0 := by
  simp [rotCoeff]

@[simp]
theorem refCoeff_zero {R : Type*} [Semiring R] {m : ℕ} (i : Fin m) :
    refCoeff (0 : MonoidAlgebra R (DihedralGroup m)) i = 0 := by
  simp [refCoeff]

@[simp]
theorem rotCoeff_add {R : Type*} [Semiring R] {m : ℕ}
    (u v : MonoidAlgebra R (DihedralGroup m)) (i : Fin m) :
    rotCoeff (u + v) i = rotCoeff u i + rotCoeff v i := by
  simp [rotCoeff, MonoidAlgebra.coeff_add]

@[simp]
theorem refCoeff_add {R : Type*} [Semiring R] {m : ℕ}
    (u v : MonoidAlgebra R (DihedralGroup m)) (i : Fin m) :
    refCoeff (u + v) i = refCoeff u i + refCoeff v i := by
  simp [refCoeff, MonoidAlgebra.coeff_add]

@[simp]
theorem rotCoeff_smul {R : Type*} [CommSemiring R] {m : ℕ}
    (c : R) (u : MonoidAlgebra R (DihedralGroup m)) (i : Fin m) :
    rotCoeff (c • u) i = c * rotCoeff u i := by
  simp [rotCoeff]

@[simp]
theorem refCoeff_smul {R : Type*} [CommSemiring R] {m : ℕ}
    (c : R) (u : MonoidAlgebra R (DihedralGroup m)) (i : Fin m) :
    refCoeff (c • u) i = c * refCoeff u i := by
  simp [refCoeff]

@[simp]
theorem rotCoeff_one {R : Type*} [Semiring R] {m : ℕ} [NeZero m] (i : Fin m) :
    rotCoeff (1 : MonoidAlgebra R (DihedralGroup m)) i = if i = 0 then 1 else 0 := by
  classical
  rw [rotCoeff, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  have hiff : (1 : DihedralGroup m) = DihedralGroup.r (i.val : ZMod m) ↔ i = 0 := by
    change DihedralGroup.r (0 : ZMod m) = DihedralGroup.r (i.val : ZMod m) ↔ i = 0
    simp only [DihedralGroup.r.injEq]
    constructor
    · intro h
      exact finVal_zmod_inj (by simpa using h.symm)
    · intro h
      simp [h]
  simp [hiff]

@[simp]
theorem refCoeff_one {R : Type*} [Semiring R] {m : ℕ} (i : Fin m) :
    refCoeff (1 : MonoidAlgebra R (DihedralGroup m)) i = 0 := by
  classical
  rw [refCoeff, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  have hne : (1 : DihedralGroup m) ≠ DihedralGroup.sr (-(i.val : ZMod m)) := by
    change DihedralGroup.r (0 : ZMod m) ≠ DihedralGroup.sr (-(i.val : ZMod m))
    rintro ⟨⟩
  exact ite_eq_right hne

@[simp]
theorem rotCoeff_ofDihedralCoeffs {R : Type*} [Semiring R] {m : ℕ} (α β : Fin m → R) (i : Fin m) :
    rotCoeff (ofDihedralCoeffs α β) i = α i := by
  classical
  rw [rotCoeff, ofDihedralCoeffs, MonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
    MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_sum]
  change Finsupp.applyAddHom (DihedralGroup.r (i.val : ZMod m))
      (∑ j : Fin m, (MonoidAlgebra.single (dihedralGenA m ^ (j : ℕ)) (α j)).coeff) +
    Finsupp.applyAddHom (DihedralGroup.r (i.val : ZMod m))
      (∑ j : Fin m, (MonoidAlgebra.single (dihedralGenA m ^ (j : ℕ) * dihedralGenB m) (β j)).coeff)
    = α i
  rw [map_sum, map_sum]
  have h2 : ∑ j : Fin m,
      Finsupp.applyAddHom (DihedralGroup.r (i.val : ZMod m))
        (MonoidAlgebra.single (dihedralGenA m ^ (j : ℕ) * dihedralGenB m) (β j)).coeff = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    change (MonoidAlgebra.single (dihedralGenA m ^ (j : ℕ) * dihedralGenB m) (β j)).coeff
      (DihedralGroup.r (i.val : ZMod m)) = 0
    rw [dihedralGenA_pow_mul_b, MonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right]
    rintro ⟨⟩
  rw [h2, add_zero, Finset.sum_eq_single i]
  · change (MonoidAlgebra.single (dihedralGenA m ^ (i : ℕ)) (α i)).coeff
      (DihedralGroup.r (i.val : ZMod m)) = α i
    rw [dihedralGenA_pow, MonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_left rfl]
  · intro j _ hji
    change (MonoidAlgebra.single (dihedralGenA m ^ (j : ℕ)) (α j)).coeff
      (DihedralGroup.r (i.val : ZMod m)) = 0
    rw [dihedralGenA_pow, MonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right]
    intro h
    exact hji (finVal_zmod_inj (DihedralGroup.r.inj h))
  · intro hi
    exact absurd (Finset.mem_univ i) hi

@[simp]
theorem refCoeff_ofDihedralCoeffs {R : Type*} [Semiring R] {m : ℕ} (α β : Fin m → R) (i : Fin m) :
    refCoeff (ofDihedralCoeffs α β) i = β i := by
  classical
  rw [refCoeff, ofDihedralCoeffs, MonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
    MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_sum]
  change Finsupp.applyAddHom (DihedralGroup.sr (-(i.val : ZMod m)))
      (∑ j : Fin m, (MonoidAlgebra.single (dihedralGenA m ^ (j : ℕ)) (α j)).coeff) +
    Finsupp.applyAddHom (DihedralGroup.sr (-(i.val : ZMod m)))
      (∑ j : Fin m, (MonoidAlgebra.single (dihedralGenA m ^ (j : ℕ) * dihedralGenB m) (β j)).coeff)
    = β i
  rw [map_sum, map_sum]
  have h1 : ∑ j : Fin m,
      Finsupp.applyAddHom (DihedralGroup.sr (-(i.val : ZMod m)))
        (MonoidAlgebra.single (dihedralGenA m ^ (j : ℕ)) (α j)).coeff = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    change (MonoidAlgebra.single (dihedralGenA m ^ (j : ℕ)) (α j)).coeff
      (DihedralGroup.sr (-(i.val : ZMod m))) = 0
    rw [dihedralGenA_pow, MonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right]
    rintro ⟨⟩
  rw [h1, zero_add, Finset.sum_eq_single i]
  · change (MonoidAlgebra.single (dihedralGenA m ^ (i : ℕ) * dihedralGenB m) (β i)).coeff
      (DihedralGroup.sr (-(i.val : ZMod m))) = β i
    rw [dihedralGenA_pow_mul_b, MonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_left rfl]
  · intro j _ hji
    change (MonoidAlgebra.single (dihedralGenA m ^ (j : ℕ) * dihedralGenB m) (β j)).coeff
      (DihedralGroup.sr (-(i.val : ZMod m))) = 0
    rw [dihedralGenA_pow_mul_b, MonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right]
    intro h
    exact hji (finVal_zmod_inj (neg_inj.mp (DihedralGroup.sr.inj h)))
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Extensionality for `MonoidAlgebra R (DihedralGroup m)` via rotation and reflection
coefficients (`[NeZero m]`). -/
theorem dihedral_ext {R : Type*} [Semiring R] {m : ℕ} [NeZero m]
    {u v : MonoidAlgebra R (DihedralGroup m)}
    (hrot : ∀ i : Fin m, rotCoeff u i = rotCoeff v i)
    (href : ∀ i : Fin m, refCoeff u i = refCoeff v i) : u = v := by
  ext g
  cases g with
  | r z =>
    let i : Fin m := ⟨z.val, ZMod.val_lt z⟩
    have hi : (i.val : ZMod m) = z := ZMod.natCast_zmod_val z
    simpa [rotCoeff, hi] using hrot i
  | sr z =>
    let i : Fin m := ⟨(-z).val, ZMod.val_lt (-z)⟩
    have hi : -(i.val : ZMod m) = z := by simp [i]
    simpa [refCoeff, hi] using href i

/-- Every element of `R D_m` expands uniquely in the basis `{a ^ i, a ^ i * b}`
(`arXiv:2410.20912`, equation (1)). -/
theorem ofDihedralCoeffs_rotCoeff_refCoeff {R : Type*} [Semiring R] {m : ℕ} [NeZero m]
    (u : MonoidAlgebra R (DihedralGroup m)) :
    ofDihedralCoeffs (rotCoeff u) (refCoeff u) = u :=
  dihedral_ext (rotCoeff_ofDihedralCoeffs _ _) (refCoeff_ofDihedralCoeffs _ _)

private def dihedralSumEquiv (m : ℕ) [NeZero m] : Fin m ⊕ Fin m ≃ DihedralGroup m where
  toFun
    | Sum.inl i => DihedralGroup.r (i.val : ZMod m)
    | Sum.inr i => DihedralGroup.sr (-(i.val : ZMod m))
  invFun
    | DihedralGroup.r z => Sum.inl ⟨z.val, ZMod.val_lt z⟩
    | DihedralGroup.sr z => Sum.inr ⟨(-z).val, ZMod.val_lt (-z)⟩
  left_inv x := by
    cases x with
    | inl i =>
      dsimp
      congr 1
      apply Fin.ext
      exact ZMod.val_natCast_of_lt i.isLt
    | inr i =>
      dsimp
      congr 1
      apply Fin.ext
      simp [ZMod.val_natCast_of_lt i.isLt]
  right_inv g := by
    cases g with
    | r z => simp
    | sr z => simp

/-- Explicit formula for the rotation coefficients of a product in `R D_m`:
`rotCoeff (u * v) k` equals the sum of rotation convolution and reflected convolution. -/
theorem rotCoeff_mul {R : Type*} [Semiring R] {m : ℕ} [NeZero m]
    (u v : MonoidAlgebra R (DihedralGroup m)) (k : Fin m) :
    rotCoeff (u * v) k =
      ∑ i : Fin m, rotCoeff u i * rotCoeff v (k - i) +
        ∑ i : Fin m, refCoeff u i * refCoeff v (i - k) := by
  rw [rotCoeff, MonoidAlgebra.coeff_mul_apply_left,
    Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)]
  rw [← (dihedralSumEquiv m).sum_comp, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    change rotCoeff u i * v.coeff ((DihedralGroup.r (i.val : ZMod m))⁻¹ *
      DihedralGroup.r (k.val : ZMod m)) = rotCoeff u i * rotCoeff v (k - i)
    congr 1
    rw [DihedralGroup.inv_r, DihedralGroup.r_mul_r, rotCoeff, finVal_sub_zmod, sub_eq_neg_add]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    change refCoeff u i * v.coeff ((DihedralGroup.sr (-(i.val : ZMod m)))⁻¹ *
      DihedralGroup.r (k.val : ZMod m)) = refCoeff u i * refCoeff v (i - k)
    congr 1
    rw [DihedralGroup.inv_sr, DihedralGroup.sr_mul_r, refCoeff, finVal_sub_zmod]
    congr 2
    ring

/-- Explicit formula for the reflection coefficients of a product in `R D_m`:
`refCoeff (u * v) k` equals the sum of mixed rotation-reflection convolutions. -/
theorem refCoeff_mul {R : Type*} [Semiring R] {m : ℕ} [NeZero m]
    (u v : MonoidAlgebra R (DihedralGroup m)) (k : Fin m) :
    refCoeff (u * v) k =
      ∑ i : Fin m, rotCoeff u i * refCoeff v (k - i) +
        ∑ i : Fin m, refCoeff u i * rotCoeff v (i - k) := by
  rw [refCoeff, MonoidAlgebra.coeff_mul_apply_left,
    Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)]
  rw [← (dihedralSumEquiv m).sum_comp, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    change rotCoeff u i * v.coeff ((DihedralGroup.r (i.val : ZMod m))⁻¹ *
      DihedralGroup.sr (-(k.val : ZMod m))) = rotCoeff u i * refCoeff v (k - i)
    congr 1
    rw [DihedralGroup.inv_r, DihedralGroup.r_mul_sr, refCoeff, finVal_sub_zmod]
    congr 2
    ring
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    change refCoeff u i * v.coeff ((DihedralGroup.sr (-(i.val : ZMod m)))⁻¹ *
      DihedralGroup.sr (-(k.val : ZMod m))) = refCoeff u i * rotCoeff v (i - k)
    congr 1
    rw [DihedralGroup.inv_sr, DihedralGroup.sr_mul_sr, rotCoeff, finVal_sub_zmod]
    congr 2
    ring

/-! ### Block-circulant matrix representation and Fourier inverse coefficients -/

/-- Canonical index equivalence `Fin m ⊕ Fin m ≃ Fin (2 * m)`. -/
def dihedralIndexEquiv (m : ℕ) : Fin m ⊕ Fin m ≃ Fin (2 * m) :=
  finSumFinEquiv.trans (finCongr (two_mul m).symm)

/-- The `2m × 2m` block-circulant matrix `A_u` of `arXiv:2410.20912`, Section 2 (lines 87–92),
in block form `Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R`, using row-circulant blocks
`(Matrix.circulant c).transpose` whose `(i, j)`-entry is `c (j - i)`:
```
  [ (circulant (fun k ↦ rotCoeff u (-k)))ᵀ   (circulant (refCoeff u))ᵀ ]
  [ (circulant (fun k ↦ refCoeff u (-k)))ᵀ   (circulant (rotCoeff u))ᵀ ]
``` -/
def dihedralBlockMatrix {R : Type*} [Semiring R] {m : ℕ}
    (u : MonoidAlgebra R (DihedralGroup m)) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R :=
  Matrix.fromBlocks
    (Matrix.circulant (fun k : Fin m ↦ rotCoeff u (-k))).transpose
    (Matrix.circulant (refCoeff u)).transpose
    (Matrix.circulant (fun k : Fin m ↦ refCoeff u (-k))).transpose
    (Matrix.circulant (rotCoeff u)).transpose

/-- The `2m × 2m` matrix `A_u ∈ Mat_{2m}(R)` (`arXiv:2410.20912`, Section 2, lines 87–92). -/
def dihedralMatrix {R : Type*} [Semiring R] {m : ℕ}
    (u : MonoidAlgebra R (DihedralGroup m)) :
    Matrix (Fin (2 * m)) (Fin (2 * m)) R :=
  Matrix.reindex (dihedralIndexEquiv m) (dihedralIndexEquiv m) (dihedralBlockMatrix u)

/-- The canonical group-inversion involution `ι : R D_m → R D_m` sending `g ↦ g⁻¹`
(`(α, β) ↦ (α ∘ Neg.neg, β)`), satisfying
`dihedralMatrix (dihedralInvolution u) = (dihedralMatrix u)ᵀ`. -/
noncomputable def dihedralInvolution {R : Type*} [Semiring R] {m : ℕ}
    (u : MonoidAlgebra R (DihedralGroup m)) : MonoidAlgebra R (DihedralGroup m) :=
  ofDihedralCoeffs (fun k ↦ rotCoeff u (-k)) (refCoeff u)

/-- The Fourier transform coefficient `λ_i = ∑ r, α_{-r} (ω ^ i) ^ r`
(`arXiv:2410.20912`, Theorem 2 (`rd5`), line 104). -/
def lambdaCoeff {R : Type*} [Semiring R] {m : ℕ} (ω : R)
    (u : MonoidAlgebra R (DihedralGroup m)) (i : Fin m) : R :=
  ∑ r : Fin m, rotCoeff u (-r) * (ω ^ (i : ℕ)) ^ (r : ℕ)

/-- The Fourier transform coefficient `γ_i = ∑ r, α_{m+r} (ω ^ i) ^ r`
(`arXiv:2410.20912`, Theorem 2 (`rd5`), line 105). -/
def gammaCoeff {R : Type*} [Semiring R] {m : ℕ} (ω : R)
    (u : MonoidAlgebra R (DihedralGroup m)) (i : Fin m) : R :=
  ∑ r : Fin m, refCoeff u r * (ω ^ (i : ℕ)) ^ (r : ℕ)

/-- The Fourier transform coefficient `δ_i = ∑ r, α_{m+(-r)} (ω ^ i) ^ r`
(`arXiv:2410.20912`, Theorem 2 (`rd5`), line 106). -/
def deltaCoeff {R : Type*} [Semiring R] {m : ℕ} (ω : R)
    (u : MonoidAlgebra R (DihedralGroup m)) (i : Fin m) : R :=
  ∑ r : Fin m, refCoeff u (-r) * (ω ^ (i : ℕ)) ^ (r : ℕ)

/-- The Fourier transform coefficient `η_i = ∑ r, α_r (ω ^ i) ^ r`
(`arXiv:2410.20912`, Theorem 2 (`rd5`), line 108). -/
def etaCoeff {R : Type*} [Semiring R] {m : ℕ} (ω : R)
    (u : MonoidAlgebra R (DihedralGroup m)) (i : Fin m) : R :=
  ∑ r : Fin m, rotCoeff u r * (ω ^ (i : ℕ)) ^ (r : ℕ)

/-- The `2 × 2` block determinant `λ_i η_i - γ_i δ_i` (`arXiv:2410.20912`, Theorem 2 (`rd5`) and
Remark 1). -/
def blockDet {R : Type*} [Ring R] {m : ℕ} (ω : R)
    (u : MonoidAlgebra R (DihedralGroup m)) (i : Fin m) : R :=
  lambdaCoeff ω u i * etaCoeff ω u i - gammaCoeff ω u i * deltaCoeff ω u i

/-- The first inverse Fourier coefficient `l_r = η_r (λ_r η_r - γ_r δ_r)⁻¹`
(`arXiv:2410.20912`, Theorem 2 (`rd5`), line 103). -/
noncomputable def lCoeff {R : Type*} [CommRing R] {m : ℕ} (ω : R)
    (u : MonoidAlgebra R (DihedralGroup m)) (r : Fin m) : R :=
  etaCoeff ω u r * Ring.inverse (blockDet ω u r)

/-- The second inverse Fourier coefficient `s_r = -δ_r (λ_r η_r - γ_r δ_r)⁻¹`
(`arXiv:2410.20912`, Theorem 2 (`rd5`), line 103). -/
noncomputable def sCoeff {R : Type*} [CommRing R] {m : ℕ} (ω : R)
    (u : MonoidAlgebra R (DihedralGroup m)) (r : Fin m) : R :=
  -(deltaCoeff ω u r) * Ring.inverse (blockDet ω u r)

/-- The explicit inverse formula of Theorems 2 (`rd5`) and 3 (`rd6`) (and Computer Programme-2)
over a commutative halidon ring `(R, m, ω)`:
`β_i = m⁻¹ ∑ r, l_r (ω ^ i) ^ r` and `β_{m+i} = m⁻¹ ∑ r, s_r (ω ^ i) ^ r`. -/
noncomputable def halidonDihedralInv {R : Type*} [CommRing R] {m : ℕ} (ω : R)
    (u : MonoidAlgebra R (DihedralGroup m)) : MonoidAlgebra R (DihedralGroup m) :=
  ofDihedralCoeffs
    (fun i : Fin m ↦ Ring.inverse (m : R) * ∑ r : Fin m, lCoeff ω u r * (ω ^ (i : ℕ)) ^ (r : ℕ))
    (fun i : Fin m ↦ Ring.inverse (m : R) * ∑ r : Fin m, sCoeff ω u r * (ω ^ (i : ℕ)) ^ (r : ℕ))

/-- Equation lemma for `dihedralBlockMatrix` without requiring downstream unfolding. -/
theorem dihedralBlockMatrix_eq {R : Type*} [Semiring R] {m : ℕ}
    (u : MonoidAlgebra R (DihedralGroup m)) :
    dihedralBlockMatrix u =
      Matrix.fromBlocks
        (Matrix.circulant (fun k : Fin m ↦ rotCoeff u (-k))).transpose
        (Matrix.circulant (refCoeff u)).transpose
        (Matrix.circulant (fun k : Fin m ↦ refCoeff u (-k))).transpose
        (Matrix.circulant (rotCoeff u)).transpose := by rfl

/-- Equation lemma for `dihedralMatrix` without requiring downstream unfolding. -/
theorem dihedralMatrix_eq {R : Type*} [Semiring R] {m : ℕ}
    (u : MonoidAlgebra R (DihedralGroup m)) :
    dihedralMatrix u =
      Matrix.reindex (dihedralIndexEquiv m) (dihedralIndexEquiv m) (dihedralBlockMatrix u) := by
  rfl

@[simp]
theorem rotCoeff_dihedralInvolution {R : Type*} [Semiring R] {m : ℕ}
    (u : MonoidAlgebra R (DihedralGroup m)) (k : Fin m) :
    rotCoeff (dihedralInvolution u) k = rotCoeff u (-k) :=
  rotCoeff_ofDihedralCoeffs _ _ k

@[simp]
theorem refCoeff_dihedralInvolution {R : Type*} [Semiring R] {m : ℕ}
    (u : MonoidAlgebra R (DihedralGroup m)) (k : Fin m) :
    refCoeff (dihedralInvolution u) k = refCoeff u k :=
  refCoeff_ofDihedralCoeffs _ _ k

@[simp]
theorem dihedralInvolution_involutive {R : Type*} [Semiring R] {m : ℕ} [NeZero m]
    (u : MonoidAlgebra R (DihedralGroup m)) :
    dihedralInvolution (dihedralInvolution u) = u := by
  refine dihedral_ext (fun k ↦ ?_) (fun k ↦ ?_)
  · simp
  · simp

/-- Equation lemma for `lambdaCoeff`. -/
theorem lambdaCoeff_eq {R : Type*} [Semiring R] {m : ℕ} (ω : R)
    (u : MonoidAlgebra R (DihedralGroup m)) (i : Fin m) :
    lambdaCoeff ω u i = ∑ r : Fin m, rotCoeff u (-r) * (ω ^ (i : ℕ)) ^ (r : ℕ) := by rfl

/-- Equation lemma for `gammaCoeff`. -/
theorem gammaCoeff_eq {R : Type*} [Semiring R] {m : ℕ} (ω : R)
    (u : MonoidAlgebra R (DihedralGroup m)) (i : Fin m) :
    gammaCoeff ω u i = ∑ r : Fin m, refCoeff u r * (ω ^ (i : ℕ)) ^ (r : ℕ) := by rfl

/-- Equation lemma for `deltaCoeff`. -/
theorem deltaCoeff_eq {R : Type*} [Semiring R] {m : ℕ} (ω : R)
    (u : MonoidAlgebra R (DihedralGroup m)) (i : Fin m) :
    deltaCoeff ω u i = ∑ r : Fin m, refCoeff u (-r) * (ω ^ (i : ℕ)) ^ (r : ℕ) := by rfl

/-- Equation lemma for `etaCoeff`. -/
theorem etaCoeff_eq {R : Type*} [Semiring R] {m : ℕ} (ω : R)
    (u : MonoidAlgebra R (DihedralGroup m)) (i : Fin m) :
    etaCoeff ω u i = ∑ r : Fin m, rotCoeff u r * (ω ^ (i : ℕ)) ^ (r : ℕ) := by rfl

/-- Equation lemma for `blockDet`. -/
theorem blockDet_eq {R : Type*} [Ring R] {m : ℕ} (ω : R)
    (u : MonoidAlgebra R (DihedralGroup m)) (i : Fin m) :
    blockDet ω u i =
      lambdaCoeff ω u i * etaCoeff ω u i - gammaCoeff ω u i * deltaCoeff ω u i := by rfl

/-- Equation lemma for `lCoeff`. -/
theorem lCoeff_eq {R : Type*} [CommRing R] {m : ℕ} (ω : R)
    (u : MonoidAlgebra R (DihedralGroup m)) (r : Fin m) :
    lCoeff ω u r = etaCoeff ω u r * Ring.inverse (blockDet ω u r) := by rfl

/-- Equation lemma for `sCoeff`. -/
theorem sCoeff_eq {R : Type*} [CommRing R] {m : ℕ} (ω : R)
    (u : MonoidAlgebra R (DihedralGroup m)) (r : Fin m) :
    sCoeff ω u r = -(deltaCoeff ω u r) * Ring.inverse (blockDet ω u r) := by rfl

/-- Rotation coefficients of `halidonDihedralInv ω u`. -/
theorem rotCoeff_halidonDihedralInv {R : Type*} [CommRing R] {m : ℕ} (ω : R)
    (u : MonoidAlgebra R (DihedralGroup m)) (i : Fin m) :
    rotCoeff (halidonDihedralInv ω u) i =
      Ring.inverse (m : R) * ∑ r : Fin m, lCoeff ω u r * (ω ^ (i : ℕ)) ^ (r : ℕ) :=
  rotCoeff_ofDihedralCoeffs _ _ i

/-- Reflection coefficients of `halidonDihedralInv ω u`. -/
theorem refCoeff_halidonDihedralInv {R : Type*} [CommRing R] {m : ℕ} (ω : R)
    (u : MonoidAlgebra R (DihedralGroup m)) (i : Fin m) :
    refCoeff (halidonDihedralInv ω u) i =
      Ring.inverse (m : R) * ∑ r : Fin m, sCoeff ω u r * (ω ^ (i : ℕ)) ^ (r : ℕ) :=
  refCoeff_ofDihedralCoeffs _ _ i

end DihedralGroupAlgebra

end Papers.arxiv_2410_20912
