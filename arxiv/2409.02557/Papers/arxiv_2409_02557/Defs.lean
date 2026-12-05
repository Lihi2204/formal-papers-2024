module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Viktor Abramov, "Ternary Associativity and Ternary Lie Algebra at Cube Root of Unity",
arXiv:2409.02557, https://arxiv.org/abs/2409.02557. Original paper copyright (c) 2024 the author,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.RingTheory.RootsOfUnity.Complex

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Ternary Associativity, Ternary Commutator at a Cube Root of Unity, and Ternary ω-Lie Algebras

Foundational definitions and algebraic identities from Sections 1–3 (Definition 1) of
Viktor Abramov, *Ternary Associativity and Ternary Lie Algebra at Cube Root of Unity*
(`arXiv:2409.02557`, `main.tex`, lines 131–341 and 439–452).

## Main declarations

* `omegaStd`, `epsStd`: canonical complex primitive 3rd and 6th roots of unity `exp (2πi / 3)` and
  `exp (πi / 3)`, together with general primitive cube-root identities
  (`cubeRoot_sq_add_add_one`, `cubeRoot_conj_eq_sq`, `epsOfCubeRoot`).
* `TernaryMul`, `IsTernaryAssocFirstKind`, `IsTernaryAssocSecondKind`,
  `IsComplexTernaryAlgebra`, `IsTernaryAlgebra`: ternary multiplication, associativity of the
  first and second kind (Wagner semi-heaps), and complex ternary algebras.
* `fivefold_cubeRoot_sum_eq_zero_of_firstKind`, `fivefold_cubeRoot_sum_eq_zero_of_secondKind`:
  five-fold cube-root vanishing.
* `IsNaryPartitionCommutative`, `IsTernaryPartitionCommutative`: $n$-ary and ternary partition
  commutativity, equivalence to cyclic invariance, and commutator vanishing.
* `ternaryBracket`, `ternaryBracketConj`: the 6-term ternary commutator `[a, b, c]` and
  conjugate commutator `[a, b, c]^*`, with cyclic $\omega$-symmetries, vanishing on equal
  arguments `[a, a, a] = 0`, non-vanishing on `[a, a, b]`, 6th-root `ε` identities, 3-term
  reduction under symmetry in the first two entries, and dihedral equilateral-triangle symmetry
  realization.
* `TernaryBracket`, `cyclicFiveSum`, `basicIdentityExpr`, `IsTernaryOmegaLieAlgebra`:
  Definition 1 of a ternary $\omega$-Lie algebra.

## Source correspondence

* `main.tex`:
  - §1 (`\label{associativity of I kind}`, `\label{associativity of II kind}`,
    `\label{sum of products}`): `IsTernaryAssocFirstKind`, `IsTernaryAssocSecondKind`,
    `IsTernaryAlgebra`, `fivefold_cubeRoot_sum_eq_zero_of_firstKind`,
    `fivefold_cubeRoot_sum_eq_zero_of_secondKind`.
  - §2 (`\label{partition}`, `\label{commutativity 1}`, `\label{commutativity 2}`,
    `\label{ternary commutator}`, `\label{ternary conjugate commutator}`, `\label{cyclic}`,
    `\label{noncyclic}`, `\label{sum of cyclic permutations is zero}`,
    `\label{ternary commutator with epsilon}`, `\label{ternary commutator form 3}`, triangle and
    segment diagrams): `IsNaryPartitionCommutative`, `IsTernaryPartitionCommutative`,
    `ternaryBracket`, `ternaryBracketConj`, `ternaryBracket_cycle_one`,
    `ternaryBracket_cycle_sum_eq_zero`, `ternaryBracket_self_eq_zero`,
    `exists_ternaryBracket_aab_ne_zero`, `ternaryBracket_eq_eps_sum`, `ternaryBracket_form_three`,
    `ternaryBracket_eq_neg_omega_smul_three_terms`, `ternaryBracket_eq_triangleRot_sum`.
  - §3 Definition 1 (`\label{omega-symmetry}`, `\label{identity}`): `TernaryBracket`,
    `basicIdentityExpr`, `IsTernaryOmegaLieAlgebra`.
-/

@[expose] public section

namespace Papers.arxiv_2409_02557

open Complex

/-! ### 1. Primitive Cube and Sixth Roots of Unity -/

/-- Canonical primitive cube root of unity `ω₀ = exp (2 * π * I / 3)`. -/
noncomputable def omegaStd : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

/-- Canonical primitive sixth root of unity `ε₀ = exp (π * I / 3)`. -/
noncomputable def epsStd : ℂ := Complex.exp (Real.pi * Complex.I / 3)

theorem omegaStd_def : omegaStd = Complex.exp (2 * Real.pi * Complex.I / 3) := rfl

theorem epsStd_def : epsStd = Complex.exp (Real.pi * Complex.I / 3) := rfl

/-- `omegaStd` is a primitive 3rd root of unity. -/
theorem isPrimitiveRoot_omegaStd : IsPrimitiveRoot omegaStd 3 :=
  Complex.isPrimitiveRoot_exp 3 (by norm_num)

/-- `epsStd` is a primitive 6th root of unity. -/
theorem isPrimitiveRoot_epsStd : IsPrimitiveRoot epsStd 6 := by
  have h : epsStd = Complex.exp (2 * Real.pi * Complex.I / 6) := by
    rw [epsStd_def]
    congr 1
    ring
  rw [h]
  exact Complex.isPrimitiveRoot_exp 6 (by norm_num)

/-- `epsStd ^ 2 = omegaStd`. -/
theorem epsStd_sq : epsStd ^ 2 = omegaStd := by
  rw [epsStd_def, omegaStd_def, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- The primitive sixth root of unity `ε = -conj ω` associated with a cube root `ω`,
satisfying `ε ^ 2 = ω`. -/
def epsOfCubeRoot (ω : ℂ) : ℂ := -(starRingEnd ℂ ω)

theorem epsOfCubeRoot_def (ω : ℂ) : epsOfCubeRoot ω = -(starRingEnd ℂ ω) := rfl

/-- `ω = -conj (epsOfCubeRoot ω)`. -/
theorem eq_neg_conj_epsOfCubeRoot (ω : ℂ) : ω = -(starRingEnd ℂ (epsOfCubeRoot ω)) := by
  rw [epsOfCubeRoot_def, map_neg, RingHomCompTriple.comp_apply, RingHom.id_apply, neg_neg]

/-- `conj ω = -(epsOfCubeRoot ω)`. -/
theorem conj_eq_neg_epsOfCubeRoot (ω : ℂ) : starRingEnd ℂ ω = -(epsOfCubeRoot ω) := by
  rw [epsOfCubeRoot_def, neg_neg]

section CubeRoot

variable {ω : ℂ} (hω : IsPrimitiveRoot ω 3)

include hω in
/-- A primitive cube root of unity satisfies `ω ^ 3 = 1`. -/
@[simp]
theorem cubeRoot_pow_three : ω ^ 3 = 1 :=
  hω.pow_eq_one

include hω in
/-- A primitive cube root of unity satisfies `ω ≠ 1`. -/
theorem cubeRoot_ne_one : ω ≠ 1 :=
  hω.ne_one (by decide)

include hω in
/-- A primitive cube root of unity satisfies `ω ^ 2 + ω + 1 = 0`. -/
theorem cubeRoot_sq_add_add_one : ω ^ 2 + ω + 1 = 0 := by
  have h := hω.geom_sum_eq_zero (by decide : 1 < 3)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, pow_one] at h
  linear_combination h

include hω in
/-- The norm of a primitive cube root of unity is `1`. -/
theorem cubeRoot_norm_eq_one : ‖ω‖ = 1 :=
  hω.norm'_eq_one (by decide)

include hω in
/-- The complex conjugate of a primitive cube root of unity equals `ω ^ 2`. -/
@[simp]
theorem cubeRoot_conj_eq_sq : starRingEnd ℂ ω = ω ^ 2 := by
  have hnormSq : Complex.normSq ω = 1 := by
    rw [← Complex.sq_norm, cubeRoot_norm_eq_one hω, one_pow]
  have hmul : ω * starRingEnd ℂ ω = 1 := by
    rw [Complex.mul_conj, hnormSq, Complex.ofReal_one]
  have h3 : ω ^ 3 = 1 := cubeRoot_pow_three hω
  calc
    starRingEnd ℂ ω = ω ^ 3 * starRingEnd ℂ ω := by rw [h3, one_mul]
    _ = ω ^ 2 * (ω * starRingEnd ℂ ω) := by ring
    _ = ω ^ 2 := by rw [hmul, mul_one]

include hω in
/-- `1 + ω + starRingEnd ℂ ω = 0` for any primitive cube root of unity `ω`. -/
theorem cubeRoot_one_add_add_conj : 1 + ω + starRingEnd ℂ ω = 0 := by
  rw [cubeRoot_conj_eq_sq hω]
  linear_combination cubeRoot_sq_add_add_one hω

include hω in
/-- `starRingEnd ℂ ω` is also a primitive cube root of unity. -/
theorem isPrimitiveRoot_conj_of_three : IsPrimitiveRoot (starRingEnd ℂ ω) 3 := by
  rw [cubeRoot_conj_eq_sq hω]
  exact hω.pow_of_coprime 2 (by decide)

include hω in
/-- `1 - ω ≠ 0` for any primitive cube root of unity `ω`. -/
theorem cubeRoot_sub_one_ne_zero : 1 - ω ≠ 0 :=
  sub_ne_zero.mpr (cubeRoot_ne_one hω).symm

include hω in
/-- `(epsOfCubeRoot ω) ^ 2 = ω`. -/
@[simp]
theorem epsOfCubeRoot_sq : epsOfCubeRoot ω ^ 2 = ω := by
  rw [epsOfCubeRoot_def, neg_sq, cubeRoot_conj_eq_sq hω, ← pow_mul,
    show 2 * 2 = 3 + 1 by decide, pow_succ, cubeRoot_pow_three hω, one_mul]

include hω in
/-- `(epsOfCubeRoot ω) ^ 3 = -1`. -/
@[simp]
theorem epsOfCubeRoot_pow_three : epsOfCubeRoot ω ^ 3 = -1 := by
  rw [epsOfCubeRoot_def, neg_pow, show (-1 : ℂ) ^ 3 = -1 by norm_num,
    ← map_pow, cubeRoot_pow_three hω, map_one, neg_one_mul]

include hω in
/-- `(epsOfCubeRoot ω) ^ 4 = starRingEnd ℂ ω`. -/
theorem epsOfCubeRoot_pow_four : epsOfCubeRoot ω ^ 4 = starRingEnd ℂ ω := by
  rw [show (4 : ℕ) = 3 + 1 by decide, pow_succ, epsOfCubeRoot_pow_three hω,
    epsOfCubeRoot_def]
  ring

include hω in
/-- `(epsOfCubeRoot ω) ^ 5 = -ω`. -/
theorem epsOfCubeRoot_pow_five : epsOfCubeRoot ω ^ 5 = -ω := by
  rw [show (5 : ℕ) = 3 + 2 by decide, pow_add, epsOfCubeRoot_pow_three hω,
    epsOfCubeRoot_sq hω]
  ring

include hω in
/-- `epsOfCubeRoot ω` is a primitive 6th root of unity. -/
theorem isPrimitiveRoot_epsOfCubeRoot : IsPrimitiveRoot (epsOfCubeRoot ω) 6 := by
  refine IsPrimitiveRoot.mk_of_lt _ (by decide) ?_ fun l hl0 hl6 ↦ ?_
  · rw [show (6 : ℕ) = 3 * 2 by decide, pow_mul, epsOfCubeRoot_pow_three hω]
    norm_num
  · interval_cases l
    · rw [pow_one, epsOfCubeRoot_def]
      intro hneg
      have h3 : (starRingEnd ℂ ω) ^ 3 = (-1 : ℂ) ^ 3 := by
        have hcw : starRingEnd ℂ ω = -1 := by linear_combination -hneg
        rw [hcw]
      rw [← map_pow, cubeRoot_pow_three hω, map_one] at h3
      norm_num at h3
    · rw [epsOfCubeRoot_sq hω]
      exact cubeRoot_ne_one hω
    · rw [epsOfCubeRoot_pow_three hω]
      norm_num
    · rw [epsOfCubeRoot_pow_four hω]
      exact (isPrimitiveRoot_conj_of_three hω).ne_one (by decide)
    · rw [epsOfCubeRoot_pow_five hω]
      intro hneg
      have h3 : ω ^ 3 = (-1 : ℂ) ^ 3 := by
        have hwo : ω = -1 := by linear_combination -hneg
        rw [hwo]
      rw [cubeRoot_pow_three hω] at h3
      norm_num at h3

include hω in
/-- `ε + conj ε = 1` for `ε = epsOfCubeRoot ω`. -/
theorem epsOfCubeRoot_add_conj :
    epsOfCubeRoot ω + starRingEnd ℂ (epsOfCubeRoot ω) = 1 := by
  rw [epsOfCubeRoot_def, map_neg, RingHomCompTriple.comp_apply, RingHom.id_apply]
  linear_combination -(cubeRoot_one_add_add_conj hω)

end CubeRoot

/-- `epsOfCubeRoot omegaStd = epsStd`. -/
theorem epsOfCubeRoot_omegaStd : epsOfCubeRoot omegaStd = epsStd := by
  have h1 : omegaStd = Complex.exp (2 * Real.pi * Complex.I / 3) := rfl
  have h2 : epsStd = Complex.exp (Real.pi * Complex.I / 3) := rfl
  have hconj : starRingEnd ℂ omegaStd = Complex.exp (-(2 * Real.pi * Complex.I / 3)) := by
    rw [h1, ← Complex.exp_conj]
    congr 1
    simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [epsOfCubeRoot_def, hconj, h2]
  have hadd : Complex.exp (Real.pi * Complex.I / 3) =
      Complex.exp (Real.pi * Complex.I) * Complex.exp (-(2 * Real.pi * Complex.I / 3)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [hadd, Complex.exp_pi_mul_I, neg_one_mul]

/-! ### 2. Ternary Multiplication, Associativity, Semi-heaps, and Partition Commutativity -/

/-- Typeclass equipping `T` with a ternary multiplication `(a, b, c) ↦ tmul a b c`. -/
class TernaryMul (T : Type*) where
  /-- Ternary multiplication of three elements. -/
  tmul : T → T → T → T

export TernaryMul (tmul)

/-- Ternary associativity of the first kind:
`(a · b · c) · d · f = a · (b · c · d) · f = a · b · (c · d · f)`. -/
class IsTernaryAssocFirstKind (T : Type*) [TernaryMul T] : Prop where
  /-- Equality of left-, middle-, and right-bracketed five-fold products without reversal. -/
  assoc_first : ∀ a b c d f : T,
    tmul (tmul a b c) d f = tmul a (tmul b c d) f ∧
      tmul a (tmul b c d) f = tmul a b (tmul c d f)

/-- Ternary associativity of the second kind (Wagner semi-heap associativity):
`(a · b · c) · d · f = a · (d · c · b) · f = a · b · (c · d · f)`. -/
class IsTernaryAssocSecondKind (T : Type*) [TernaryMul T] : Prop where
  /-- Equality of left-, reversed-middle-, and right-bracketed five-fold products. -/
  assoc_second : ∀ a b c d f : T,
    tmul (tmul a b c) d f = tmul a (tmul d c b) f ∧
      tmul a (tmul d c b) f = tmul a b (tmul c d f)

/-- A semi-heap (Wagner 1953) is a set equipped with a ternary operation satisfying associativity
of the second kind. -/
abbrev IsSemiHeap (T : Type*) [TernaryMul T] : Prop := IsTernaryAssocSecondKind T

section AssocLemmas

variable {T : Type*} [TernaryMul T]

/-- Left-to-middle associativity of the first kind. -/
theorem tmul_assoc₁_lm [IsTernaryAssocFirstKind T] (a b c d f : T) :
    tmul (tmul a b c) d f = tmul a (tmul b c d) f :=
  (IsTernaryAssocFirstKind.assoc_first a b c d f).1

/-- Middle-to-right associativity of the first kind. -/
theorem tmul_assoc₁_mr [IsTernaryAssocFirstKind T] (a b c d f : T) :
    tmul a (tmul b c d) f = tmul a b (tmul c d f) :=
  (IsTernaryAssocFirstKind.assoc_first a b c d f).2

/-- Left-to-right associativity of the first kind. -/
theorem tmul_assoc₁_lr [IsTernaryAssocFirstKind T] (a b c d f : T) :
    tmul (tmul a b c) d f = tmul a b (tmul c d f) :=
  (tmul_assoc₁_lm a b c d f).trans (tmul_assoc₁_mr a b c d f)

/-- Left-to-middle associativity of the second kind (reversing the middle triple). -/
theorem tmul_assoc₂_lm [IsTernaryAssocSecondKind T] (a b c d f : T) :
    tmul (tmul a b c) d f = tmul a (tmul d c b) f :=
  (IsTernaryAssocSecondKind.assoc_second a b c d f).1

/-- Middle-to-right associativity of the second kind (reversing the middle triple). -/
theorem tmul_assoc₂_mr [IsTernaryAssocSecondKind T] (a b c d f : T) :
    tmul a (tmul d c b) f = tmul a b (tmul c d f) :=
  (IsTernaryAssocSecondKind.assoc_second a b c d f).2

/-- Left-to-right associativity of the second kind. -/
theorem tmul_assoc₂_lr [IsTernaryAssocSecondKind T] (a b c d f : T) :
    tmul (tmul a b c) d f = tmul a b (tmul c d f) :=
  (tmul_assoc₂_lm a b c d f).trans (tmul_assoc₂_mr a b c d f)

end AssocLemmas

/-- A complex ternary algebra is a `ℂ`-vector space equipped with a `ℂ`-trilinear ternary
multiplication. -/
class IsComplexTernaryAlgebra (T : Type*) [AddCommGroup T] [Module ℂ T]
    [TernaryMul T] : Prop where
  /-- Additivity in the first argument. -/
  tmul_add_left : ∀ a₁ a₂ b c : T, tmul (a₁ + a₂) b c = tmul a₁ b c + tmul a₂ b c
  /-- `ℂ`-homogeneity in the first argument. -/
  tmul_smul_left : ∀ (r : ℂ) (a b c : T), tmul (r • a) b c = r • tmul a b c
  /-- Additivity in the second argument. -/
  tmul_add_mid : ∀ a b₁ b₂ c : T, tmul a (b₁ + b₂) c = tmul a b₁ c + tmul a b₂ c
  /-- `ℂ`-homogeneity in the second argument. -/
  tmul_smul_mid : ∀ (r : ℂ) (a b c : T), tmul a (r • b) c = r • tmul a b c
  /-- Additivity in the third argument. -/
  tmul_add_right : ∀ a b c₁ c₂ : T, tmul a b (c₁ + c₂) = tmul a b c₁ + tmul a b c₂
  /-- `ℂ`-homogeneity in the third argument. -/
  tmul_smul_right : ∀ (r : ℂ) (a b c : T), tmul a b (r • c) = r • tmul a b c

/-- A ternary algebra (Section 1, line 145) is a `ℂ`-vector space equipped with a `ℂ`-trilinear
ternary multiplication that is associative of the first or second kind. -/
abbrev IsTernaryAlgebra (T : Type*) [AddCommGroup T] [Module ℂ T] [TernaryMul T] : Prop :=
  IsComplexTernaryAlgebra T ∧ (IsTernaryAssocFirstKind T ∨ IsTernaryAssocSecondKind T)

section TrilinearZeroNeg

variable {T : Type*} [AddCommGroup T] [Module ℂ T] [TernaryMul T]
  [IsComplexTernaryAlgebra T]

@[simp]
theorem tmul_zero_left (b c : T) : tmul (0 : T) b c = 0 := by
  have h := IsComplexTernaryAlgebra.tmul_smul_left (0 : ℂ) (0 : T) b c
  simpa using h

@[simp]
theorem tmul_zero_mid (a c : T) : tmul a (0 : T) c = 0 := by
  have h := IsComplexTernaryAlgebra.tmul_smul_mid (0 : ℂ) a (0 : T) c
  simpa using h

@[simp]
theorem tmul_zero_right (a b : T) : tmul a b (0 : T) = 0 := by
  have h := IsComplexTernaryAlgebra.tmul_smul_right (0 : ℂ) a b (0 : T)
  simpa using h

@[simp]
theorem tmul_neg_left (a b c : T) : tmul (-a) b c = -tmul a b c := by
  rw [← neg_one_smul ℂ a, IsComplexTernaryAlgebra.tmul_smul_left, neg_one_smul]

@[simp]
theorem tmul_neg_mid (a b c : T) : tmul a (-b) c = -tmul a b c := by
  rw [← neg_one_smul ℂ b, IsComplexTernaryAlgebra.tmul_smul_mid, neg_one_smul]

@[simp]
theorem tmul_neg_right (a b c : T) : tmul a b (-c) = -tmul a b c := by
  rw [← neg_one_smul ℂ c, IsComplexTernaryAlgebra.tmul_smul_right, neg_one_smul]

end TrilinearZeroNeg

section FivefoldSum

variable {T : Type*} [AddCommGroup T] [Module ℂ T] [TernaryMul T]

/-- Five-fold cube-root vanishing under ternary associativity of the first kind:
`(a · b · c) · d · f + ω • a · (b · c · d) · f + conj ω • a · b · (c · d · f) = 0`. -/
theorem fivefold_cubeRoot_sum_eq_zero_of_firstKind [IsTernaryAssocFirstKind T]
    {ω : ℂ} (hω : IsPrimitiveRoot ω 3) (a b c d f : T) :
    tmul (tmul a b c) d f + ω • tmul a (tmul b c d) f +
      starRingEnd ℂ ω • tmul a b (tmul c d f) = 0 := by
  rw [← tmul_assoc₁_lm a b c d f, ← tmul_assoc₁_lr a b c d f]
  have hsum : (1 + ω + starRingEnd ℂ ω) • tmul (tmul a b c) d f = 0 := by
    rw [cubeRoot_one_add_add_conj hω, zero_smul]
  simpa [add_smul, one_smul] using hsum

/-- Five-fold cube-root vanishing under ternary associativity of the second kind:
`(a · b · c) · d · f + ω • a · (d · c · b) · f + conj ω • a · b · (c · d · f) = 0`. -/
theorem fivefold_cubeRoot_sum_eq_zero_of_secondKind [IsTernaryAssocSecondKind T]
    {ω : ℂ} (hω : IsPrimitiveRoot ω 3) (a b c d f : T) :
    tmul (tmul a b c) d f + ω • tmul a (tmul d c b) f +
      starRingEnd ℂ ω • tmul a b (tmul c d f) = 0 := by
  rw [← tmul_assoc₂_lm a b c d f, ← tmul_assoc₂_lr a b c d f]
  have hsum : (1 + ω + starRingEnd ℂ ω) • tmul (tmul a b c) d f = 0 := by
    rw [cubeRoot_one_add_add_conj hω, zero_smul]
  simpa [add_smul, one_smul] using hsum

end FivefoldSum

/-- An `n`-ary operation `mulN : (Fin n → T) → T` is *partition commutative* if splitting any
`n`-fold product into a nonempty prefix of length `k` and suffix of length `n - k` and swapping
the two blocks leaves the product unchanged. -/
def IsNaryPartitionCommutative {T : Type*} {n : ℕ} (mulN : (Fin n → T) → T) : Prop :=
  ∀ (x : Fin n → T) (k : ℕ) (_ : 0 < k) (hkn : k < n),
    mulN x = mulN fun j : Fin n ↦
      x ⟨(j.val + k) % n, Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le k) hkn)⟩

theorem isNaryPartitionCommutative_def {T : Type*} {n : ℕ} (mulN : (Fin n → T) → T) :
    IsNaryPartitionCommutative mulN =
      (∀ (x : Fin n → T) (k : ℕ) (_ : 0 < k) (hkn : k < n),
        mulN x = mulN fun j : Fin n ↦
          x ⟨(j.val + k) % n, Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le k) hkn)⟩) :=
  rfl

/-- Partition commutativity specialized to a ternary multiplication:
`a · (b · c) = (b · c) · a` and `(a · b) · c = c · (a · b)` for all `a, b, c`. -/
def IsTernaryPartitionCommutative (T : Type*) [TernaryMul T] : Prop :=
  IsNaryPartitionCommutative (fun x : Fin 3 → T ↦ tmul (x 0) (x 1) (x 2))

theorem isTernaryPartitionCommutative_def (T : Type*) [TernaryMul T] :
    IsTernaryPartitionCommutative T =
      IsNaryPartitionCommutative (fun x : Fin 3 → T ↦ tmul (x 0) (x 1) (x 2)) := rfl

/-- Ternary partition commutativity holds if and only if every triple product is invariant under
cyclic permutations of its three arguments. -/
@[simp]
theorem isTernaryPartitionCommutative_iff_cyclic (T : Type*) [TernaryMul T] :
    IsTernaryPartitionCommutative T ↔
      ∀ a b c : T, tmul a b c = tmul b c a ∧ tmul a b c = tmul c a b := by
  constructor
  · intro h a b c
    let x : Fin 3 → T := ![a, b, c]
    have h1 := h x 1 (by decide) (by decide)
    have h2 := h x 2 (by decide) (by decide)
    exact ⟨by simpa [x] using h1, by simpa [x] using h2⟩
  · intro h x k hk0 hk3
    have hk : k = 1 ∨ k = 2 := by omega
    rcases hk with rfl | rfl
    · simpa using (h (x 0) (x 1) (x 2)).1
    · simpa using (h (x 0) (x 1) (x 2)).2

/-! ### 3. Ternary Commutator, Conjugate Commutator, Symmetries, and Geometry -/

section TernaryCommutator

variable {T : Type*} [AddCommGroup T] [Module ℂ T] [TernaryMul T]

/-- The ternary commutator at a cube root of unity `ω`:
`[a, b, c] = a·b·c + ω b·c·a + conj ω c·a·b + c·b·a + conj ω b·a·c + ω a·c·b`. -/
def ternaryBracket (ω : ℂ) (a b c : T) : T :=
  tmul a b c + ω • tmul b c a + starRingEnd ℂ ω • tmul c a b +
    tmul c b a + starRingEnd ℂ ω • tmul b a c + ω • tmul a c b

/-- The conjugate ternary commutator at a cube root of unity `ω`:
`[a, b, c]^* = a·b·c + conj ω b·c·a + ω c·a·b + c·b·a + ω b·a·c + conj ω a·c·b`. -/
def ternaryBracketConj (ω : ℂ) (a b c : T) : T :=
  tmul a b c + starRingEnd ℂ ω • tmul b c a + ω • tmul c a b +
    tmul c b a + ω • tmul b a c + starRingEnd ℂ ω • tmul a c b

theorem ternaryBracket_def (ω : ℂ) (a b c : T) :
    ternaryBracket ω a b c =
      tmul a b c + ω • tmul b c a + starRingEnd ℂ ω • tmul c a b +
        tmul c b a + starRingEnd ℂ ω • tmul b a c + ω • tmul a c b := rfl

theorem ternaryBracketConj_def (ω : ℂ) (a b c : T) :
    ternaryBracketConj ω a b c =
      tmul a b c + starRingEnd ℂ ω • tmul b c a + ω • tmul c a b +
        tmul c b a + ω • tmul b a c + starRingEnd ℂ ω • tmul a c b := rfl

/-- `[a, b, c]^* = [c, b, a]`. -/
@[simp]
theorem ternaryBracketConj_eq_swap (ω : ℂ) (a b c : T) :
    ternaryBracketConj ω a b c = ternaryBracket ω c b a := by
  rw [ternaryBracketConj_def, ternaryBracket_def]
  abel

/-- Conjugating `ω` turns `ternaryBracket` into `ternaryBracketConj`, so
`([a, b, c]^*)^* = [a, b, c]`. -/
@[simp]
theorem ternaryBracket_conj_eq (ω : ℂ) (a b c : T) :
    ternaryBracket (starRingEnd ℂ ω) a b c = ternaryBracketConj ω a b c := by
  simp [ternaryBracket, ternaryBracketConj]

/-- The ternary commutator vanishes identically when the ternary multiplication is partition
commutative (`[a, b, c] = 0`). -/
theorem ternaryBracket_eq_zero_of_partitionCommutative
    {ω : ℂ} (hω : IsPrimitiveRoot ω 3)
    (hcomm : IsTernaryPartitionCommutative T) (a b c : T) :
    ternaryBracket ω a b c = 0 := by
  have hc := (isTernaryPartitionCommutative_iff_cyclic T).mp hcomm
  obtain ⟨h1, h2⟩ := hc a b c
  obtain ⟨h3, h4⟩ := hc c b a
  rw [ternaryBracket_def, ← h1, ← h2, ← h3, ← h4]
  have hsum : (1 + ω + starRingEnd ℂ ω) • tmul a b c +
      (1 + starRingEnd ℂ ω + ω) • tmul c b a = 0 := by
    rw [cubeRoot_one_add_add_conj hω, show (1 + starRingEnd ℂ ω + ω : ℂ) = 0 by
      linear_combination cubeRoot_one_add_add_conj hω, zero_smul, zero_smul, add_zero]
  rw [← hsum]
  module

/-- `[a, b, c] = ω • [b, c, a]` under any primitive cube root of unity `ω`. -/
theorem ternaryBracket_cycle_one {ω : ℂ} (hω : IsPrimitiveRoot ω 3) (a b c : T) :
    ternaryBracket ω a b c = ω • ternaryBracket ω b c a := by
  have hsq : ω * ω = starRingEnd ℂ ω := by
    rw [cubeRoot_conj_eq_sq hω, sq]
  have hconj : ω * starRingEnd ℂ ω = 1 := by
    rw [cubeRoot_conj_eq_sq hω, ← pow_succ', cubeRoot_pow_three hω]
  rw [ternaryBracket_def, ternaryBracket_def, smul_add, smul_add, smul_add, smul_add,
    smul_add, smul_smul, smul_smul, smul_smul, smul_smul, hsq, hconj]
  module

/-- `[a, b, c] = conj ω • [c, a, b]` under any primitive cube root of unity `ω`. -/
theorem ternaryBracket_cycle_two {ω : ℂ} (hω : IsPrimitiveRoot ω 3) (a b c : T) :
    ternaryBracket ω a b c = starRingEnd ℂ ω • ternaryBracket ω c a b := by
  have h1 := ternaryBracket_cycle_one hω a b c
  have h2 := ternaryBracket_cycle_one hω b c a
  rw [h1, h2, smul_smul, ← sq, ← cubeRoot_conj_eq_sq hω]

/-- `[a, b, c]^* = conj ω • [b, c, a]^*`. -/
theorem ternaryBracketConj_cycle_one {ω : ℂ} (hω : IsPrimitiveRoot ω 3) (a b c : T) :
    ternaryBracketConj ω a b c = starRingEnd ℂ ω • ternaryBracketConj ω b c a := by
  rw [← ternaryBracket_conj_eq, ← ternaryBracket_conj_eq]
  exact ternaryBracket_cycle_one (isPrimitiveRoot_conj_of_three hω) a b c

/-- `[a, b, c]^* = ω • [c, a, b]^*`. -/
theorem ternaryBracketConj_cycle_two {ω : ℂ} (hω : IsPrimitiveRoot ω 3) (a b c : T) :
    ternaryBracketConj ω a b c = ω • ternaryBracketConj ω c a b := by
  rw [← ternaryBracket_conj_eq, ← ternaryBracket_conj_eq]
  have h := ternaryBracket_cycle_two (isPrimitiveRoot_conj_of_three hω) a b c
  simpa only [RingHomCompTriple.comp_apply, RingHom.id_apply] using h

/-- The sum of the three cyclic permutations of `[a, b, c]` vanishes:
`[a, b, c] + [b, c, a] + [c, a, b] = 0`. -/
theorem ternaryBracket_cycle_sum_eq_zero {ω : ℂ} (hω : IsPrimitiveRoot ω 3) (a b c : T) :
    ternaryBracket ω a b c + ternaryBracket ω b c a + ternaryBracket ω c a b = 0 := by
  have hb : ternaryBracket ω b c a = starRingEnd ℂ ω • ternaryBracket ω a b c :=
    ternaryBracket_cycle_two hω b c a
  have hc : ternaryBracket ω c a b = ω • ternaryBracket ω a b c :=
    ternaryBracket_cycle_one hω c a b
  have hsum : (1 + starRingEnd ℂ ω + ω) • ternaryBracket ω a b c = 0 := by
    rw [show (1 + starRingEnd ℂ ω + ω : ℂ) = 0 by
      linear_combination cubeRoot_one_add_add_conj hω, zero_smul]
  rw [hb, hc, ← hsum]
  module

/-- When all three arguments are equal, `[a, a, a] = 0` (ternary Pauli exclusion analogy). -/
@[simp]
theorem ternaryBracket_self_eq_zero {ω : ℂ} (hω : IsPrimitiveRoot ω 3) (a : T) :
    ternaryBracket ω a a a = 0 := by
  have h := ternaryBracket_cycle_sum_eq_zero hω a a a
  have h3 : (3 : ℂ) • ternaryBracket ω a a a = 0 := by
    simpa [show (3 : ℂ) = 1 + 1 + 1 by norm_num, add_smul, one_smul] using h
  exact (smul_eq_zero.mp h3).resolve_left (by norm_num)

section TrilinearBracket

variable [IsComplexTernaryAlgebra T]

/-- Additivity of the ternary commutator in the first argument. -/
theorem ternaryBracket_add_left (ω : ℂ) (a₁ a₂ b c : T) :
    ternaryBracket ω (a₁ + a₂) b c = ternaryBracket ω a₁ b c + ternaryBracket ω a₂ b c := by
  simp only [ternaryBracket, IsComplexTernaryAlgebra.tmul_add_left,
    IsComplexTernaryAlgebra.tmul_add_mid, IsComplexTernaryAlgebra.tmul_add_right, smul_add]
  abel

/-- Additivity of the ternary commutator in the second argument. -/
theorem ternaryBracket_add_mid (ω : ℂ) (a b₁ b₂ c : T) :
    ternaryBracket ω a (b₁ + b₂) c = ternaryBracket ω a b₁ c + ternaryBracket ω a b₂ c := by
  simp only [ternaryBracket, IsComplexTernaryAlgebra.tmul_add_left,
    IsComplexTernaryAlgebra.tmul_add_mid, IsComplexTernaryAlgebra.tmul_add_right, smul_add]
  abel

/-- Additivity of the ternary commutator in the third argument. -/
theorem ternaryBracket_add_right (ω : ℂ) (a b c₁ c₂ : T) :
    ternaryBracket ω a b (c₁ + c₂) = ternaryBracket ω a b c₁ + ternaryBracket ω a b c₂ := by
  simp only [ternaryBracket, IsComplexTernaryAlgebra.tmul_add_left,
    IsComplexTernaryAlgebra.tmul_add_mid, IsComplexTernaryAlgebra.tmul_add_right, smul_add]
  abel

/-- `ℂ`-homogeneity of the ternary commutator in the first argument. -/
theorem ternaryBracket_smul_left (ω r : ℂ) (a b c : T) :
    ternaryBracket ω (r • a) b c = r • ternaryBracket ω a b c := by
  simp only [ternaryBracket, IsComplexTernaryAlgebra.tmul_smul_left,
    IsComplexTernaryAlgebra.tmul_smul_mid, IsComplexTernaryAlgebra.tmul_smul_right,
    smul_add, smul_comm _ r]

/-- `ℂ`-homogeneity of the ternary commutator in the second argument. -/
theorem ternaryBracket_smul_mid (ω r : ℂ) (a b c : T) :
    ternaryBracket ω a (r • b) c = r • ternaryBracket ω a b c := by
  simp only [ternaryBracket, IsComplexTernaryAlgebra.tmul_smul_left,
    IsComplexTernaryAlgebra.tmul_smul_mid, IsComplexTernaryAlgebra.tmul_smul_right,
    smul_add, smul_comm _ r]

/-- `ℂ`-homogeneity of the ternary commutator in the third argument. -/
theorem ternaryBracket_smul_right (ω r : ℂ) (a b c : T) :
    ternaryBracket ω a b (r • c) = r • ternaryBracket ω a b c := by
  simp only [ternaryBracket, IsComplexTernaryAlgebra.tmul_smul_left,
    IsComplexTernaryAlgebra.tmul_smul_mid, IsComplexTernaryAlgebra.tmul_smul_right,
    smul_add, smul_comm _ r]

end TrilinearBracket

section SixthRootForms

variable {ω : ℂ} (hω : IsPrimitiveRoot ω 3)
include hω

/-- Sixth-root expansion of the ternary commutator (`ε = epsOfCubeRoot ω`):
`[a, b, c] = a·b·c - ε b·a·c + ε^2 b·c·a - ε^3 c·b·a + ε^4 c·a·b - ε^5 a·c·b`. -/
theorem ternaryBracket_eq_eps_sum (a b c : T) :
    let ε := epsOfCubeRoot ω
    ternaryBracket ω a b c =
      tmul a b c - ε • tmul b a c + (ε ^ 2) • tmul b c a -
        (ε ^ 3) • tmul c b a + (ε ^ 4) • tmul c a b - (ε ^ 5) • tmul a c b := by
  intro ε
  have h1 : ε = -(starRingEnd ℂ ω) := rfl
  have h2 : ε ^ 2 = ω := epsOfCubeRoot_sq hω
  have h3 : ε ^ 3 = -1 := epsOfCubeRoot_pow_three hω
  have h4 : ε ^ 4 = starRingEnd ℂ ω := epsOfCubeRoot_pow_four hω
  have h5 : ε ^ 5 = -ω := epsOfCubeRoot_pow_five hω
  rw [h2, h3, h4, h5, h1, ternaryBracket_def]
  module

/-- Grouped sixth-root form measuring pairwise non-commutativity along triangle sides:
`[a, b, c] = (a·b·c - ε b·a·c) + ω (b·c·a - ε c·b·a) + conj ω (c·a·b - ε a·c·b)`. -/
theorem ternaryBracket_form_three (a b c : T) :
    let ε := epsOfCubeRoot ω
    ternaryBracket ω a b c =
      (tmul a b c - ε • tmul b a c) + ω • (tmul b c a - ε • tmul c b a) +
        starRingEnd ℂ ω • (tmul c a b - ε • tmul a c b) := by
  intro ε
  have h_eps : ε = -(starRingEnd ℂ ω) := rfl
  have h_w_eps : ω * ε = -1 := by
    rw [h_eps, mul_neg, cubeRoot_conj_eq_sq hω, ← pow_succ', cubeRoot_pow_three hω]
  have h_wb_eps : starRingEnd ℂ ω * ε = -ω := by
    rw [h_eps, mul_neg, cubeRoot_conj_eq_sq hω]
    calc
      -(ω ^ 2 * ω ^ 2) = -(ω ^ 3 * ω) := by ring
      _ = -ω := by rw [cubeRoot_pow_three hω, one_mul]
  rw [ternaryBracket_def, smul_sub, smul_sub, smul_smul, smul_smul, h_w_eps, h_wb_eps, h_eps]
  module

/-- Conjugate symmetry relations in terms of `ε = epsOfCubeRoot ω`:
`[a, b, c] = -ε [b, a, c]^* = -ε^3 [c, b, a]^* = -ε^5 [a, c, b]^*`. -/
theorem ternaryBracket_eq_neg_eps_conj (a b c : T) :
    let ε := epsOfCubeRoot ω
    ternaryBracket ω a b c = -ε • ternaryBracketConj ω b a c ∧
      ternaryBracket ω a b c = -(ε ^ 3) • ternaryBracketConj ω c b a ∧
      ternaryBracket ω a b c = -(ε ^ 5) • ternaryBracketConj ω a c b := by
  intro ε
  have heps3 : -(ε ^ 3) = (1 : ℂ) := by rw [epsOfCubeRoot_pow_three hω, neg_neg]
  have heps5 : -(ε ^ 5) = ω := by rw [epsOfCubeRoot_pow_five hω, neg_neg]
  have hneps : -ε = starRingEnd ℂ ω := by
    change -(epsOfCubeRoot ω) = starRingEnd ℂ ω
    rw [epsOfCubeRoot_def, neg_neg]
  refine ⟨?_, ?_, ?_⟩
  · rw [hneps, ternaryBracketConj_eq_swap]
    exact ternaryBracket_cycle_two hω a b c
  · rw [heps3, one_smul, ternaryBracketConj_eq_swap]
  · rw [heps5, ternaryBracketConj_eq_swap]
    exact ternaryBracket_cycle_one hω a b c

/-- Reduction to a three-term bracket when ternary multiplication is symmetric in the first
two arguments: `a·b·c = b·a·c` implies
`[a, b, c] = -ω • (a·b·c + ω b·c·a + conj ω c·a·b)`. -/
theorem ternaryBracket_eq_neg_omega_smul_three_terms
    (hsym : ∀ x y z : T, tmul x y z = tmul y x z) (a b c : T) :
    ternaryBracket ω a b c =
      -ω • (tmul a b c + ω • tmul b c a + starRingEnd ℂ ω • tmul c a b) := by
  have hcba : tmul c b a = tmul b c a := hsym c b a
  have hbac : tmul b a c = tmul a b c := hsym b a c
  have hacb : tmul a c b = tmul c a b := hsym a c b
  have h1 : 1 + starRingEnd ℂ ω = -ω := by
    linear_combination cubeRoot_one_add_add_conj hω
  have h2 : ω + 1 = -(ω * ω) := by
    linear_combination cubeRoot_sq_add_add_one hω
  have hm : ω * starRingEnd ℂ ω = 1 := by
    rw [cubeRoot_conj_eq_sq hω, ← pow_succ', cubeRoot_pow_three hω]
  have h3 : starRingEnd ℂ ω + ω = -(ω * starRingEnd ℂ ω) := by
    rw [hm]
    linear_combination cubeRoot_one_add_add_conj hω
  rw [ternaryBracket_def, hcba, hbac, hacb]
  have h1s : (-ω) • tmul a b c = (1 + starRingEnd ℂ ω) • tmul a b c := by rw [h1]
  have h2s : (-ω) • (ω • tmul b c a) = (ω + 1) • tmul b c a := by
    rw [smul_smul, neg_mul, h2]
  have h3s : (-ω) • (starRingEnd ℂ ω • tmul c a b) = (starRingEnd ℂ ω + ω) • tmul c a b := by
    rw [smul_smul, neg_mul, h3]
  rw [smul_add, smul_add, h1s, h2s, h3s]
  module

end SixthRootForms

section GeometricInterpretation

/-- Binary commutator formed by `π`-rotation of a line segment (`u·v + exp(πi) v·u`). -/
noncomputable def segmentCommutator {B : Type*} [AddCommGroup B] [Module ℂ B]
    (mul : B → B → B) (u v : B) : B :=
  mul u v + Complex.exp (Real.pi * Complex.I) • mul v u

/-- The `π`-rotation segment commutator equals `u·v - v·u`. -/
@[simp]
theorem segmentCommutator_eq_sub {B : Type*} [AddCommGroup B] [Module ℂ B]
    (mul : B → B → B) (u v : B) :
    segmentCommutator mul u v = mul u v - mul v u := by
  rw [segmentCommutator, Complex.exp_pi_mul_I, neg_one_smul, sub_eq_add_neg]

/-- Counterclockwise `2π/3`-rotation action (`k ∈ Fin 3`) on an ordered triple `(a, b, c)`
representing the three vertices of an equilateral triangle. -/
def triangleRot (k : Fin 3) (a b c : T) : T × T × T :=
  if k = 0 then (a, b, c)
  else if k = 1 then (b, c, a)
  else (c, a, b)

/-- Reflection across the triangle symmetry axis reversing `(a, b, c)` to `(c, b, a)`. -/
def triangleMirror (a b c : T) : T × T × T := (c, b, a)

/-- The ternary commutator `[a, b, c]` equals the dihedral (`D_3`) sum over rotations
`triangleRot k` (`k ∈ Fin 3`) of `(a, b, c)` and its mirrored orientation
`triangleMirror (triangleRot k a b c)`, weighted by `ω ^ k`. -/
theorem ternaryBracket_eq_triangleRot_sum {ω : ℂ} (hω : IsPrimitiveRoot ω 3) (a b c : T) :
    ternaryBracket ω a b c =
      ∑ k : Fin 3, ω ^ k.val •
        ((let p := triangleRot k a b c; tmul p.1 p.2.1 p.2.2) +
          let p := triangleRot k a b c
          let q := triangleMirror p.1 p.2.1 p.2.2
          tmul q.1 q.2.1 q.2.2) := by
  rw [Fin.sum_univ_three]
  simp only [triangleRot, triangleMirror, Fin.isValue, Fin.val_zero, pow_zero, one_smul,
    Fin.val_one, pow_one, Fin.val_two, ← cubeRoot_conj_eq_sq hω, one_ne_zero, ↓reduceIte,
    Fin.reduceEq]
  rw [ternaryBracket_def]
  module

end GeometricInterpretation

end TernaryCommutator

/-! ### 4. Non-vanishing Witness for `[a, a, b]` (Section 2, line 302) -/

/-- Explicit complex ternary algebra witness on `Fin 2 → ℂ` (with `tmul x y z = (x ⬝ᵥ y) • z`)
showing that while `[a, a, a] = 0`, two equal arguments need not annihilate `[a, a, b]`. -/
theorem exists_ternaryBracket_aab_ne_zero {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    ∃ (a b : Fin 2 → ℂ),
      @ternaryBracket (Fin 2 → ℂ) _ _ ⟨fun x y z ↦ (x ⬝ᵥ y) • z⟩ ω a a b ≠ 0 := by
  let _ : TernaryMul (Fin 2 → ℂ) := ⟨fun x y z ↦ (x ⬝ᵥ y) • z⟩
  let e₀ : Fin 2 → ℂ := ![1, 0]
  let e₁ : Fin 2 → ℂ := ![0, 1]
  refine ⟨e₀, e₁, ?_⟩
  have h01 : e₀ ⬝ᵥ e₁ = 0 := by simp [e₀, e₁]
  have h10 : e₁ ⬝ᵥ e₀ = 0 := by simp [e₀, e₁]
  have h00 : e₀ ⬝ᵥ e₀ = 1 := by simp [e₀]
  intro heq
  have hcoord := congrFun heq 1
  simp only [ternaryBracket_def, tmul, h01, h10, h00, zero_smul, one_smul, Pi.add_apply,
    Pi.smul_apply, Pi.zero_apply, e₀, e₁, Matrix.cons_val_one, Matrix.cons_val_zero, smul_eq_mul,
    mul_zero, add_zero, mul_one] at hcoord
  have hw : ω = 0 := by linear_combination cubeRoot_one_add_add_conj hω - hcoord
  exact hω.ne_zero (by decide) hw

/-! ### 5. Definition 1: Ternary ω-Lie Algebras (Section 3, lines 439–452) -/

/-- Typeclass equipping `L` with a ternary Lie bracket `(x, y, z) ↦ bracket x y z`. -/
class TernaryBracket (L : Type*) where
  /-- Ternary bracket operation on `L`. -/
  bracket : L → L → L → L

export TernaryBracket (bracket)

section BasicIdentityExpr

variable {L : Type*} [AddCommGroup L]

/-- Cyclic five-element sum of a single 5-ary expression `f`:
`\circlearrowleft f a b c d e = f a b c d e + f b c d e a + ... + f e a b c d`. -/
def cyclicFiveSum (f : L → L → L → L → L → L) (a b c d e : L) : L :=
  f a b c d e + f b c d e a + f c d e a b + f d e a b c + f e a b c d

theorem cyclicFiveSum_def (f : L → L → L → L → L → L) (a b c d e : L) :
    cyclicFiveSum f a b c d e =
      f a b c d e + f b c d e a + f c d e a b + f d e a b c + f e a b c d := rfl

/-- The 20-term left-hand side of the basic identity (`\label{identity}`):
`\circlearrowleft ([[a,b,c],d,f] + [[a,d,b],f,c] + [[a,f,d],c,b] + [[a,c,f],b,d])`. -/
def basicIdentityExpr [TernaryBracket L] (a b c d f : L) : L :=
  cyclicFiveSum (fun x y z u v ↦
    bracket (bracket x y z) u v + bracket (bracket x u y) v z +
      bracket (bracket x v u) z y + bracket (bracket x z v) y u) a b c d f

theorem basicIdentityExpr_def [TernaryBracket L] (a b c d f : L) :
    basicIdentityExpr a b c d f =
      cyclicFiveSum (fun x y z u v ↦
        bracket (bracket x y z) u v + bracket (bracket x u y) v z +
          bracket (bracket x v u) z y + bracket (bracket x z v) y u) a b c d f := rfl

end BasicIdentityExpr

/-- Trilinearity over `ℂ` of a ternary bracket `bracket : L → L → L → L`. -/
class IsTrilinearBracket (L : Type*) [AddCommGroup L] [Module ℂ L]
    [TernaryBracket L] : Prop where
  /-- Additivity in the first argument. -/
  bracket_add_left : ∀ x₁ x₂ y z : L, bracket (x₁ + x₂) y z = bracket x₁ y z + bracket x₂ y z
  /-- `ℂ`-homogeneity in the first argument. -/
  bracket_smul_left : ∀ (c : ℂ) (x y z : L), bracket (c • x) y z = c • bracket x y z
  /-- Additivity in the second argument. -/
  bracket_add_mid : ∀ x y₁ y₂ z : L, bracket x (y₁ + y₂) z = bracket x y₁ z + bracket x y₂ z
  /-- `ℂ`-homogeneity in the second argument. -/
  bracket_smul_mid : ∀ (c : ℂ) (x y z : L), bracket x (c • y) z = c • bracket x y z
  /-- Additivity in the third argument. -/
  bracket_add_right : ∀ x y z₁ z₂ : L, bracket x y (z₁ + z₂) = bracket x y z₁ + bracket x y z₂
  /-- `ℂ`-homogeneity in the third argument. -/
  bracket_smul_right : ∀ (c : ℂ) (x y z : L), bracket x y (c • z) = c • bracket x y z

export IsTrilinearBracket (bracket_add_left bracket_smul_left bracket_add_mid
  bracket_smul_mid bracket_add_right bracket_smul_right)

/-- A complex vector space `L` equipped with a `ℂ`-trilinear ternary bracket is a *ternary ω-Lie
algebra* (ternary Lie algebra at cube root of unity `ω`) if it satisfies $\omega$-symmetry
`[x, y, z] = ω [y, z, x]` and the 20-term basic identity `basicIdentityExpr a b c d f = 0`. -/
class IsTernaryOmegaLieAlgebra (ω : ℂ) (L : Type*) [AddCommGroup L] [Module ℂ L]
    [TernaryBracket L] : Prop extends IsTrilinearBracket L where
  /-- Cyclic $\omega$-symmetry `[x, y, z] = ω • [y, z, x]`. -/
  omega_symm_left : ∀ x y z : L, bracket x y z = ω • bracket y z x
  /-- 20-term basic identity (`\label{identity}`). -/
  basic_identity : ∀ a b c d f : L, basicIdentityExpr a b c d f = 0

section TrilinearBracketLemmas

variable {L : Type*} [AddCommGroup L] [Module ℂ L] [TernaryBracket L] [IsTrilinearBracket L]

@[simp]
theorem bracket_zero_left (y z : L) : bracket (0 : L) y z = 0 := by
  have h := bracket_smul_left (0 : ℂ) (0 : L) y z
  simpa using h

@[simp]
theorem bracket_zero_mid (x z : L) : bracket x (0 : L) z = 0 := by
  have h := bracket_smul_mid (0 : ℂ) x (0 : L) z
  simpa using h

@[simp]
theorem bracket_zero_right (x y : L) : bracket x y (0 : L) = 0 := by
  have h := bracket_smul_right (0 : ℂ) x y (0 : L)
  simpa using h

@[simp]
theorem bracket_neg_left (x y z : L) : bracket (-x) y z = -bracket x y z := by
  rw [← neg_one_smul ℂ x, bracket_smul_left, neg_one_smul]

@[simp]
theorem bracket_neg_mid (x y z : L) : bracket x (-y) z = -bracket x y z := by
  rw [← neg_one_smul ℂ y, bracket_smul_mid, neg_one_smul]

@[simp]
theorem bracket_neg_right (x y z : L) : bracket x y (-z) = -bracket x y z := by
  rw [← neg_one_smul ℂ z, bracket_smul_right, neg_one_smul]

end TrilinearBracketLemmas

section TernaryOmegaLieSymm

variable {ω : ℂ} {L : Type*} [AddCommGroup L] [Module ℂ L] [TernaryBracket L]
  [IsTernaryOmegaLieAlgebra ω L]

/-- Second cyclic $\omega$-symmetry `[x, y, z] = conj ω • [z, x, y]`. -/
theorem bracket_omega_symm_right (hω : IsPrimitiveRoot ω 3) (x y z : L) :
    bracket x y z = starRingEnd ℂ ω • bracket z x y := by
  have h1 := IsTernaryOmegaLieAlgebra.omega_symm_left (ω := ω) x y z
  have h2 := IsTernaryOmegaLieAlgebra.omega_symm_left (ω := ω) y z x
  rw [h1, h2, smul_smul, ← sq, ← cubeRoot_conj_eq_sq hω]

/-- Conjugate cyclic $\omega$-symmetry (`\label{omega-symmetry}`):
`[x, y, z]^* = conj ω • [y, z, x]^* = ω • [z, x, y]^*` where `[x, y, z]^* = [z, y, x]`. -/
theorem bracket_conj_omega_symm (hω : IsPrimitiveRoot ω 3) (x y z : L) :
    bracket z y x = starRingEnd ℂ ω • bracket x z y ∧
      bracket z y x = ω • bracket y x z :=
  ⟨bracket_omega_symm_right (L := L) hω z y x,
    IsTernaryOmegaLieAlgebra.omega_symm_left (ω := ω) z y x⟩

end TernaryOmegaLieSymm

end Papers.arxiv_2409_02557
