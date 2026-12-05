module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anita Lande and Anil Khairnar,
   "Generalized zero-divisor graph of *-rings", arXiv:2403.10161 (2024-03-15),
   https://arxiv.org/abs/2403.10161. Original paper copyright (c) 2024 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.NumberTheory.PseudoCographsPolar.ZeroDivisorGraph
public import PaperLib.RingTheory.Polynomial.McCoy
public import PaperLib.RingTheory.QuasiFrobenius.Annihilator
public import Mathlib.Algebra.Star.Prod
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Algebra.Star.StarRingHom
public import Mathlib.Data.PNat.Basic
import TauCeti.RingTheory.Idempotents.Corner.Basic

/-!
# Generalized Zero-Divisor Graphs of $*$-Rings: Core Definitions and API

This module defines the core algebraic and graph-theoretic structures used in Anita Lande and
Anil Khairnar, *Generalized zero-divisor graph of $*$-rings*
(`Generalized_zero_divisor_graph_of_star_rings.tex`,
`arXiv:2403.10161`), strictly inside `namespace Papers.arxiv_2403_10161`:

1. **Positive semigroup powers** (`posPow`) in multiplicative structures without identity.
2. **Two-sided zero divisors and Rickart $*$-rings**:
   `twoSidedZeroDivisors` ($Z(R)$), `nonZeroTwoSidedZeroDivisors` ($Z^*(R)$) with coincidence to
   `Ring.zeroDivisors` / `Ring.nonZeroZeroDivisors` in the commutative case, `IsRickartStar`,
   and `IsGeneralizedRickartStar` (using `Ring.rightAnnihilator` and `Ring.leftAnnihilator` from
   `PaperLib.RingTheory.QuasiFrobenius.Annihilator`; abelian rings use canonical
   `Ring.IsIdempotentCentral` from `PaperLib.RingTheory.Idempotents.CentralBoolean`).
3. **Swap-involution product ring and $*$-Peirce decomposition**: `SwapProd R`, modeling
   $R \times R$ with $(x, y)^* = (y, x)$, plus `cornerStarRing` and `cornerProdStarRingEquiv`
   extending `IsIdempotentElem.ringEquivCornerProd` to central star projections.
4. **Zero-divisor graphs**: Patil–Waphare's `starZeroDivisorGraph` ($\Gamma^*(R)$),
   Lande–Khairnar's `genZeroDivisorGraph` ($\Gamma'(R)$), and Redmond's
   `redmondZeroDivisorGraph` ($\overline{\Gamma(R)}$), with `StarRingEquiv` and commutative
   `SimpleGraph.zeroDivisorGraph` isomorphisms.

## Main declarations

* `Papers.arxiv_2403_10161.posPow`, `Papers.arxiv_2403_10161.twoSidedZeroDivisors`,
  `Papers.arxiv_2403_10161.nonZeroTwoSidedZeroDivisors`.
* `Papers.arxiv_2403_10161.IsRickartStar`,
  `Papers.arxiv_2403_10161.IsGeneralizedRickartStar`,
  `Papers.arxiv_2403_10161.SwapProd`,
  `Papers.arxiv_2403_10161.cornerStarRing`,
  `Papers.arxiv_2403_10161.cornerProdStarRingEquiv`.
* `Papers.arxiv_2403_10161.starZeroDivisorGraph`,
  `Papers.arxiv_2403_10161.genZeroDivisorGraph`,
  `Papers.arxiv_2403_10161.redmondZeroDivisorGraph`.

## Source correspondence

* Section 1 (`lines 53–62`): `leftAnnihilator_singleton_pow_eq_star_rightAnnihilator`,
  `IsRickartStar`, `IsGeneralizedRickartStar`, `starZeroDivisorGraph`, `redmondZeroDivisorGraph`.
* `\label{def 2}` (`line 72`): `genZeroDivisorGraph`.
* Section 3 (`lines 338, 369, 377, 401`): `SwapProd`, `cornerProdStarRingEquiv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_10161

/-! ### 1. Positive Semigroup Powers -/

section PosPow

/-- Positive integer power `x^n` in an arbitrary multiplicative magma or semigroup `M`, defined
without assuming a multiplicative identity `1`. -/
@[expose] def posPow {M : Type*} [Mul M] (x : M) (n : ℕ+) : M :=
  Nat.rec x (fun _ acc ↦ acc * x) (n.val - 1)

/-- Definitional unfolding of `posPow`. -/
theorem posPow_def {M : Type*} [Mul M] (x : M) (n : ℕ+) :
    posPow x n = Nat.rec x (fun _ acc ↦ acc * x) (n.val - 1) :=
  rfl

/-- `posPow x 1 = x`. -/
@[simp, grind =]
theorem posPow_one {M : Type*} [Mul M] (x : M) : posPow x 1 = x :=
  rfl

/-- `posPow x (n + 1) = posPow x n * x`. -/
@[simp, grind =]
theorem posPow_succ {M : Type*} [Mul M] (x : M) (n : ℕ+) :
    posPow x (n + 1) = posPow x n * x := by
  have hsub : (n + 1 : ℕ+).val - 1 = (n.val - 1) + 1 := by
    change n.val + 1 - 1 = n.val - 1 + 1
    have := n.pos
    omega
  rw [posPow_def, hsub]
  rfl

/-- Multiplicative additivity `x^(m + n) = x^m * x^n` for `posPow` in a semigroup. -/
theorem posPow_add {M : Type*} [Semigroup M] (x : M) (m n : ℕ+) :
    posPow x (m + n) = posPow x m * posPow x n := by
  induction n using PNat.recOn with
  | one => simp
  | succ k hk =>
    rw [← add_assoc, posPow_succ, hk, posPow_succ, mul_assoc]

/-- Right-multiplication identity `x * posPow x n = posPow x n * x` in a semigroup. -/
theorem mul_posPow_comm {M : Type*} [Semigroup M] (x : M) (n : ℕ+) :
    x * posPow x n = posPow x n * x := by
  calc x * posPow x n = posPow x 1 * posPow x n := by rw [posPow_one]
    _ = posPow x (1 + n) := (posPow_add x 1 n).symm
    _ = posPow x (n + 1) := by rw [add_comm]
    _ = posPow x n * x := posPow_succ x n

/-- Left-step identity `posPow x (n + 1) = x * posPow x n` in a semigroup. -/
theorem posPow_succ' {M : Type*} [Semigroup M] (x : M) (n : ℕ+) :
    posPow x (n + 1) = x * posPow x n := by
  rw [posPow_succ, mul_posPow_comm]

/-- Exponentiation law `(x^m)^n = x^(m * n)` for `posPow` in a semigroup. -/
theorem posPow_mul {M : Type*} [Semigroup M] (x : M) (m n : ℕ+) :
    posPow (posPow x m) n = posPow x (m * n) := by
  induction n using PNat.recOn with
  | one => simp
  | succ k hk =>
    rw [posPow_succ, hk, mul_add, mul_one, posPow_add]

/-- In any monoid, `posPow x n` agrees with the standard power `x ^ (n : ℕ)`. -/
theorem posPow_eq_pow {M : Type*} [Monoid M] (x : M) (n : ℕ+) :
    posPow x n = x ^ (n : ℕ) := by
  induction n using PNat.recOn with
  | one => simp
  | succ k hk =>
    rw [posPow_succ, hk, PNat.add_coe, PNat.one_coe, pow_succ]

/-- In any `StarMul` semigroup, `star` commutes with `posPow`. -/
@[simp, grind =]
theorem star_posPow {M : Type*} [Semigroup M] [StarMul M] (x : M) (n : ℕ+) :
    star (posPow x n) = posPow (star x) n := by
  induction n using PNat.recOn with
  | one => simp
  | succ k hk =>
    rw [posPow_succ, star_mul, hk, posPow_succ']

/-- Multiplicative homomorphisms preserve `posPow`. -/
theorem map_posPow {M N F : Type*} [Mul M] [Mul N] [FunLike F M N] [MulHomClass F M N]
    (f : F) (x : M) (n : ℕ+) : f (posPow x n) = posPow (f x) n := by
  induction n using PNat.recOn with
  | one => simp
  | succ k hk =>
    rw [posPow_succ, map_mul, hk, posPow_succ]

/-- `posPow 0 n = 0` in any `MulZeroClass`. -/
@[simp]
theorem zero_posPow {M : Type*} [MulZeroClass M] (n : ℕ+) : posPow (0 : M) n = 0 := by
  induction n using PNat.recOn with
  | one => simp
  | succ k hk => rw [posPow_succ, hk, zero_mul]

end PosPow

/-! ### 2. Two-Sided Zero Divisors, Annihilators, and Rickart $*$-Rings -/

section TwoSidedZeroDivisors

variable (R : Type*) [MulZeroClass R]

/-- The set $Z(R)$ of two-sided zero divisors of `R`: elements `x` admitting `y ≠ 0` such that
`x * y = 0` or `y * x = 0`. -/
@[expose] def twoSidedZeroDivisors : Set R :=
  {x : R | ∃ y : R, y ≠ 0 ∧ (x * y = 0 ∨ y * x = 0)}

/-- Definitional unfolding of `twoSidedZeroDivisors`. -/
theorem twoSidedZeroDivisors_def :
    twoSidedZeroDivisors R = {x : R | ∃ y : R, y ≠ 0 ∧ (x * y = 0 ∨ y * x = 0)} :=
  rfl

/-- The set $Z^*(R)$ of nonzero two-sided zero divisors of `R`. -/
@[expose] def nonZeroTwoSidedZeroDivisors : Set R :=
  {x : R | x ≠ 0 ∧ ∃ y : R, y ≠ 0 ∧ (x * y = 0 ∨ y * x = 0)}

/-- Definitional unfolding of `nonZeroTwoSidedZeroDivisors`. -/
theorem nonZeroTwoSidedZeroDivisors_def :
    nonZeroTwoSidedZeroDivisors R =
      {x : R | x ≠ 0 ∧ ∃ y : R, y ≠ 0 ∧ (x * y = 0 ∨ y * x = 0)} :=
  rfl

variable {R}

/-- Membership characterization for `twoSidedZeroDivisors`. -/
@[simp, grind =]
theorem mem_twoSidedZeroDivisors_iff {x : R} :
    x ∈ twoSidedZeroDivisors R ↔ ∃ y : R, y ≠ 0 ∧ (x * y = 0 ∨ y * x = 0) :=
  Iff.rfl

/-- Membership characterization for `nonZeroTwoSidedZeroDivisors`. -/
@[simp, grind =]
theorem mem_nonZeroTwoSidedZeroDivisors_iff {x : R} :
    x ∈ nonZeroTwoSidedZeroDivisors R ↔
      x ≠ 0 ∧ ∃ y : R, y ≠ 0 ∧ (x * y = 0 ∨ y * x = 0) :=
  Iff.rfl

/-- Equivalence between `nonZeroTwoSidedZeroDivisors` and `x ≠ 0 ∧ x ∈ twoSidedZeroDivisors`. -/
theorem mem_nonZeroTwoSidedZeroDivisors_iff_mem_twoSidedZeroDivisors {x : R} :
    x ∈ nonZeroTwoSidedZeroDivisors R ↔ x ≠ 0 ∧ x ∈ twoSidedZeroDivisors R :=
  Iff.rfl

/-- Set-theoretic identity `Z^*(R) = Z(R) \ {0}`. -/
theorem nonZeroTwoSidedZeroDivisors_eq_diff_zero :
    nonZeroTwoSidedZeroDivisors R = twoSidedZeroDivisors R \ {0} := by
  ext x
  simp [and_comm]

/-- `0 ∉ Z^*(R)`. -/
theorem zero_notMem_nonZeroTwoSidedZeroDivisors : (0 : R) ∉ nonZeroTwoSidedZeroDivisors R := by
  simp

/-- In a nontrivial `MulZeroClass`, `0 ∈ Z(R)`. -/
theorem zero_mem_twoSidedZeroDivisors [Nontrivial R] : (0 : R) ∈ twoSidedZeroDivisors R := by
  obtain ⟨y, hy⟩ := exists_ne (0 : R)
  exact ⟨y, hy, Or.inl (zero_mul y)⟩

/-- For commutative monoids with zero, `twoSidedZeroDivisors` coincides with
`Ring.zeroDivisors`. -/
theorem twoSidedZeroDivisors_eq_zeroDivisors {M : Type*} [CommMonoidWithZero M] :
    twoSidedZeroDivisors M = Ring.zeroDivisors M := by
  ext x
  simp [mul_comm]

/-- For commutative monoids with zero, `nonZeroTwoSidedZeroDivisors` coincides with
`Ring.nonZeroZeroDivisors`. -/
theorem nonZeroTwoSidedZeroDivisors_eq_nonZeroZeroDivisors {M : Type*} [CommMonoidWithZero M] :
    nonZeroTwoSidedZeroDivisors M = Ring.nonZeroZeroDivisors M := by
  ext x
  simp [mul_comm]

/-- When `NoZeroDivisors R` holds, `Z^*(R) = ∅`. -/
theorem nonZeroTwoSidedZeroDivisors_eq_empty_of_noZeroDivisors [NoZeroDivisors R] :
    nonZeroTwoSidedZeroDivisors R = ∅ := by
  ext x
  simp only [mem_nonZeroTwoSidedZeroDivisors_iff, Set.mem_empty_iff_false, iff_false, not_and,
    not_exists]
  intro hx0 y hy0 hmul
  rcases hmul with hxy | hyx
  · exact (mul_eq_zero.mp hxy).elim hx0 hy0
  · exact (mul_eq_zero.mp hyx).elim hy0 hx0

/-- When `NoZeroDivisors R` holds, `nonZeroTwoSidedZeroDivisors R` is empty as a subtype. -/
instance instIsEmptyNonZeroTwoSidedZeroDivisors
    [NoZeroDivisors R] : IsEmpty (nonZeroTwoSidedZeroDivisors R) := by
  rw [Set.isEmpty_coe_sort, nonZeroTwoSidedZeroDivisors_eq_empty_of_noZeroDivisors]

/-- In a `MulZeroClass`, `Z^*(R)` is empty iff `NoZeroDivisors R`. -/
theorem nonZeroTwoSidedZeroDivisors_eq_empty_iff_noZeroDivisors :
    nonZeroTwoSidedZeroDivisors R = ∅ ↔ NoZeroDivisors R := by
  rw [Set.eq_empty_iff_forall_notMem]
  constructor
  · intro h
    refine ⟨fun {a b} hab ↦ ?_⟩
    by_contra! hne
    exact h a ⟨hne.1, b, hne.2, Or.inl hab⟩
  · intro _ x hx
    rw [nonZeroTwoSidedZeroDivisors_eq_empty_of_noZeroDivisors (R := R)] at hx
    exact hx

/-- `nonZeroTwoSidedZeroDivisors R` is nonempty iff `¬ NoZeroDivisors R`. -/
theorem nonempty_nonZeroTwoSidedZeroDivisors_iff_not_noZeroDivisors :
    (nonZeroTwoSidedZeroDivisors R).Nonempty ↔ ¬ NoZeroDivisors R := by
  rw [Set.nonempty_iff_ne_empty, ne_eq, nonZeroTwoSidedZeroDivisors_eq_empty_iff_noZeroDivisors]

/-- No unit can belong to `twoSidedZeroDivisors R`. -/
theorem not_isUnit_of_mem_twoSidedZeroDivisors {M : Type*} [MonoidWithZero M] {x : M}
    (hx : x ∈ twoSidedZeroDivisors M) : ¬ IsUnit x := by
  intro hu
  obtain ⟨y, hy0, hxy | hyx⟩ := hx
  · exact hy0 (hu.mul_right_eq_zero.mp hxy)
  · exact hy0 (hu.mul_left_eq_zero.mp hyx)

/-- If `x ∈ Z^*(R)` and `posPow x n ≠ 0` in a semigroup with zero, then `posPow x n ∈ Z^*(R)`. -/
theorem posPow_mem_nonZeroTwoSidedZeroDivisors {S : Type*} [SemigroupWithZero S] {x : S}
    (hx : x ∈ nonZeroTwoSidedZeroDivisors S) {n : ℕ+} (hn : posPow x n ≠ 0) :
    posPow x n ∈ nonZeroTwoSidedZeroDivisors S := by
  refine ⟨hn, ?_⟩
  obtain ⟨_, y, hy0, hxy | hyx⟩ := hx
  · refine ⟨y, hy0, Or.inl ?_⟩
    induction n using PNat.recOn with
    | one => simpa using hxy
    | succ k _ => rw [posPow_succ, mul_assoc, hxy, mul_zero]
  · refine ⟨y, hy0, Or.inr ?_⟩
    induction n using PNat.recOn with
    | one => simpa using hyx
    | succ k _ => rw [posPow_succ', ← mul_assoc, hyx, zero_mul]

/-- Any nonzero element annihilated by a positive `posPow` lies in `Z^*(R)`. -/
theorem mem_nonZeroTwoSidedZeroDivisors_of_posPow_eq_zero {S : Type*} [SemigroupWithZero S]
    {x : S} (hx0 : x ≠ 0) {n : ℕ+} (hxn : posPow x n = 0) :
    x ∈ nonZeroTwoSidedZeroDivisors S := by
  have haux : ∀ k : ℕ, ∀ m : ℕ+, m.val = k → posPow x m = 0 →
      x ∈ nonZeroTwoSidedZeroDivisors S :=
    fun k ↦ Nat.strong_induction_on k fun k ih m hmk hxm ↦ by
      rcases k with _ | _ | k'
      · exact absurd (hmk ▸ m.pos) (Nat.lt_irrefl 0)
      · have hm1 : m = 1 := Subtype.ext hmk
        rw [hm1, posPow_one] at hxm
        exact absurd hxm hx0
      · let m' : ℕ+ := ⟨k' + 1, Nat.succ_pos k'⟩
        have hm_succ : m = m' + 1 := Subtype.ext (by change m.val = (k' + 1) + 1; omega)
        rw [hm_succ, posPow_succ'] at hxm
        by_cases hm0 : posPow x m' = 0
        · exact ih m'.val (by change k' + 1 < k' + 2; omega) m' rfl hm0
        · exact ⟨hx0, posPow x m', hm0, Or.inl hxm⟩
  exact haux n.val n rfl hxn

/-- Any nonzero nilpotent element in a `MonoidWithZero` belongs to `Z^*(R)`. -/
theorem isNilpotent_mem_nonZeroTwoSidedZeroDivisors {M : Type*} [MonoidWithZero M] {x : M}
    (hx0 : x ≠ 0) (hxnil : IsNilpotent x) : x ∈ nonZeroTwoSidedZeroDivisors M := by
  obtain ⟨n, hn⟩ := hxnil
  rcases n with _ | n
  · rw [pow_zero] at hn
    have : Subsingleton M := subsingleton_of_zero_eq_one hn.symm
    exact absurd (Subsingleton.elim x 0) hx0
  · refine mem_nonZeroTwoSidedZeroDivisors_of_posPow_eq_zero hx0 (n := ⟨n + 1, Nat.succ_pos n⟩) ?_
    rw [posPow_eq_pow x ⟨n + 1, Nat.succ_pos n⟩]
    exact hn

/-- Any nontrivial star projection in a ring belongs to `Z^*(R)`. -/
theorem isStarProjection_mem_nonZeroTwoSidedZeroDivisors {S : Type*} [Ring S] [Star S]
    {e : S} (he : IsStarProjection e) (he0 : e ≠ 0) (he1 : e ≠ 1) :
    e ∈ nonZeroTwoSidedZeroDivisors S :=
  ⟨he0, 1 - e, sub_ne_zero.mpr he1.symm, Or.inl he.mul_one_sub_self⟩

/-- Every `MulEquiv` preserves and reflects `twoSidedZeroDivisors`. -/
theorem mulEquiv_mem_twoSidedZeroDivisors_iff {S : Type*} [MulZeroClass S]
    (e : R ≃* S) {x : R} :
    e x ∈ twoSidedZeroDivisors S ↔ x ∈ twoSidedZeroDivisors R := by
  constructor
  · rintro ⟨y, hy0, hxy | hyx⟩
    · refine ⟨e.symm y, (map_ne_zero_iff e.symm e.symm.injective).mpr hy0, Or.inl ?_⟩
      simpa [map_mul, e.symm_apply_apply] using congrArg e.symm hxy
    · refine ⟨e.symm y, (map_ne_zero_iff e.symm e.symm.injective).mpr hy0, Or.inr ?_⟩
      simpa [map_mul, e.symm_apply_apply] using congrArg e.symm hyx
  · rintro ⟨y, hy0, hxy | hyx⟩
    · refine ⟨e y, (map_ne_zero_iff e e.injective).mpr hy0, Or.inl ?_⟩
      simpa [map_mul] using congrArg e hxy
    · refine ⟨e y, (map_ne_zero_iff e e.injective).mpr hy0, Or.inr ?_⟩
      simpa [map_mul] using congrArg e hyx

/-- Every `MulEquiv` preserves and reflects `nonZeroTwoSidedZeroDivisors`. -/
theorem mulEquiv_mem_nonZeroTwoSidedZeroDivisors_iff {S : Type*} [MulZeroClass S]
    (e : R ≃* S) {x : R} :
    e x ∈ nonZeroTwoSidedZeroDivisors S ↔ x ∈ nonZeroTwoSidedZeroDivisors R := by
  rw [mem_nonZeroTwoSidedZeroDivisors_iff_mem_twoSidedZeroDivisors,
    mem_nonZeroTwoSidedZeroDivisors_iff_mem_twoSidedZeroDivisors,
    map_ne_zero_iff e e.injective, mulEquiv_mem_twoSidedZeroDivisors_iff e]

end TwoSidedZeroDivisors

section StarAndAnnihilators

variable {R : Type*}

/-- In any `NonUnitalRing` with `StarRing`, `x` is a two-sided zero divisor iff `x*` is. -/
@[grind =]
theorem star_mem_twoSidedZeroDivisors_iff [NonUnitalRing R] [StarRing R] {x : R} :
    star x ∈ twoSidedZeroDivisors R ↔ x ∈ twoSidedZeroDivisors R := by
  have hdir : ∀ a : R, a ∈ twoSidedZeroDivisors R → star a ∈ twoSidedZeroDivisors R := by
    rintro a ⟨y, hy0, hay | hya⟩
    · refine ⟨star y, star_ne_zero.mpr hy0, Or.inr ?_⟩
      simpa [star_mul] using congrArg star hay
    · refine ⟨star y, star_ne_zero.mpr hy0, Or.inl ?_⟩
      simpa [star_mul] using congrArg star hya
  exact ⟨fun hx ↦ star_star x ▸ hdir (star x) hx, hdir x⟩

/-- In any `NonUnitalRing` with `StarRing`, `x ∈ Z^*(R)` iff `x* ∈ Z^*(R)`. -/
@[grind =]
theorem star_mem_nonZeroTwoSidedZeroDivisors_iff [NonUnitalRing R] [StarRing R] {x : R} :
    star x ∈ nonZeroTwoSidedZeroDivisors R ↔ x ∈ nonZeroTwoSidedZeroDivisors R := by
  rw [mem_nonZeroTwoSidedZeroDivisors_iff_mem_twoSidedZeroDivisors,
    mem_nonZeroTwoSidedZeroDivisors_iff_mem_twoSidedZeroDivisors, star_ne_zero,
    star_mem_twoSidedZeroDivisors_iff]

/-- `StarRingEquiv` preserves and reflects Mathlib's `IsProperStar`. -/
theorem starRingEquiv_isProperStar_iff {S : Type*} [NonUnitalRing R] [StarRing R]
    [NonUnitalRing S] [StarRing S] (e : R ≃⋆+* S) :
    IsProperStar R ↔ IsProperStar S := by
  refine ⟨fun _ ↦ ⟨fun {y} hy ↦ ?_⟩, fun _ ↦ ⟨fun {x} hx ↦ ?_⟩⟩
  · have hx : star (e.symm y) * e.symm y = 0 := by
      rw [← map_star, ← map_mul, hy, map_zero]
    exact (e.symm.map_eq_zero_iff).mp (star_mul_self_eq_zero.mp hx)
  · have hy : star (e x) * e x = 0 := by
      rw [← map_star, ← map_mul, hx, map_zero]
    exact (e.map_eq_zero_iff).mp (star_mul_self_eq_zero.mp hy)

/-- Left-right annihilator duality `l_R(x^n) = (r_R((x^n)*))*` in any unital $*$-ring. -/
theorem leftAnnihilator_singleton_pow_eq_star_rightAnnihilator [Ring R] [StarRing R]
    (x : R) (n : ℕ) :
    (Ring.leftAnnihilator ({x ^ n} : Set R) : Set R) =
      star '' (Ring.rightAnnihilator ({star (x ^ n)} : Set R) : Set R) := by
  ext y
  simp only [SetLike.mem_coe, Ring.mem_leftAnnihilator, Set.mem_singleton_iff, forall_eq,
    Set.mem_image, Ring.mem_rightAnnihilator]
  refine ⟨fun hy ↦ ⟨star y, ?_, star_star y⟩, fun ⟨z, hz, hzy⟩ ↦ ?_⟩
  · simpa [star_mul] using congrArg star hy
  · rw [← hzy]
    simpa [star_mul] using congrArg star hz

/-- A unital $*$-ring `R` is a *Rickart $*$-ring* if the right annihilator of every element is
generated as a right ideal by a projection in `R`. -/
class IsRickartStar (R : Type*) [Ring R] [StarRing R] : Prop where
  /-- Right annihilators of singletons are principal right ideals generated by projections. -/
  exists_isStarProjection_rightAnnihilator :
    ∀ x : R, ∃ e : R, IsStarProjection e ∧
      (Ring.rightAnnihilator ({x} : Set R) : Set R) = Set.range (fun r : R ↦ e * r)

/-- In any Rickart $*$-ring `R`, the left annihilator of every element is also generated as a left
ideal by a projection in `R`. -/
theorem IsRickartStar.exists_isStarProjection_leftAnnihilator [Ring R] [StarRing R]
    [IsRickartStar R] (x : R) :
    ∃ e : R, IsStarProjection e ∧
      (Ring.leftAnnihilator ({x} : Set R) : Set R) = Set.range (fun r : R ↦ r * e) := by
  obtain ⟨e, he, h⟩ := IsRickartStar.exists_isStarProjection_rightAnnihilator (star x)
  refine ⟨e, he, ?_⟩
  have h1 := leftAnnihilator_singleton_pow_eq_star_rightAnnihilator x 1
  simp only [pow_one] at h1
  rw [h1, h]
  ext y
  simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨star r, ?_⟩
    rw [← hr, star_mul, he.isSelfAdjoint.star_eq]
  · rintro ⟨r, rfl⟩
    exact ⟨star r, by rw [star_mul, he.isSelfAdjoint.star_eq, star_star]⟩

/-- A unital $*$-ring `R` is a *generalized Rickart $*$-ring* if for every `x : R` there exists
`n ≥ 1` such that `r_R(x^n) = g R` for some projection `g` of `R`. -/
class IsGeneralizedRickartStar (R : Type*) [Ring R] [StarRing R] : Prop where
  /-- Some positive power of every element has projection-generated right annihilator. -/
  exists_pow_isStarProjection_rightAnnihilator :
    ∀ x : R, ∃ n : ℕ+, ∃ g : R,
      IsStarProjection g ∧
        (Ring.rightAnnihilator ({x ^ (n : ℕ)} : Set R) : Set R) = Set.range (fun r : R ↦ g * r)

/-- In any generalized Rickart $*$-ring `R`, for every `x : R` there exists `n ≥ 1` such that
`l_R(x^n) = R g` for some projection `g` of `R`. -/
theorem IsGeneralizedRickartStar.exists_pow_isStarProjection_leftAnnihilator [Ring R] [StarRing R]
    [IsGeneralizedRickartStar R] (x : R) :
    ∃ n : ℕ+, ∃ g : R,
      IsStarProjection g ∧
        (Ring.leftAnnihilator ({x ^ (n : ℕ)} : Set R) : Set R) = Set.range (fun r : R ↦ r * g) := by
  obtain ⟨n, g, hg, h⟩ :=
    IsGeneralizedRickartStar.exists_pow_isStarProjection_rightAnnihilator (star x)
  refine ⟨n, g, hg, ?_⟩
  have h1 := leftAnnihilator_singleton_pow_eq_star_rightAnnihilator x n
  rw [star_pow] at h1
  rw [h1, h]
  ext y
  simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨star r, ?_⟩
    rw [← hr, star_mul, hg.isSelfAdjoint.star_eq]
  · rintro ⟨r, rfl⟩
    exact ⟨star r, by rw [star_mul, hg.isSelfAdjoint.star_eq, star_star]⟩

/-- Every Rickart $*$-ring is a generalized Rickart $*$-ring (taking `n = 1`). -/
instance IsRickartStar.toIsGeneralizedRickartStar [Ring R] [StarRing R] [IsRickartStar R] :
    IsGeneralizedRickartStar R where
  exists_pow_isStarProjection_rightAnnihilator x := by
    obtain ⟨e, he, h⟩ := IsRickartStar.exists_isStarProjection_rightAnnihilator x
    exact ⟨1, e, he, by simpa using h⟩

/-- Every ring with `TrivialStar` (`x* = x`) is commutative (`x * y = y * x`). -/
theorem mul_comm_of_trivialStar [NonUnitalSemiring R] [StarMul R] [TrivialStar R] (x y : R) :
    x * y = y * x := by
  calc x * y = star (x * y) := (star_trivial _).symm
    _ = star y * star x := star_mul x y
    _ = y * x := by rw [star_trivial, star_trivial]

end StarAndAnnihilators

/-! ### 3. Swap-Involution Product Ring `SwapProd` -/

/-- Product ring $R \times R$ equipped with the coordinate-swapping involution
`(x, y)* = (y, x)`. -/
@[ext]
structure SwapProd (R : Type*) where
  /-- Underlying ordered pair `(fst, snd)` in `R × R`. -/
  toProd : R × R

namespace SwapProd

section Basic

variable {R : Type*}

/-- First coordinate of an element of `SwapProd R`. -/
abbrev fst (x : SwapProd R) : R := x.toProd.1

/-- Second coordinate of an element of `SwapProd R`. -/
abbrev snd (x : SwapProd R) : R := x.toProd.2

/-- Extensionality for `SwapProd R` in terms of coordinates. -/
@[ext]
theorem ext_coords {x y : SwapProd R} (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd) : x = y :=
  SwapProd.ext (Prod.ext h₁ h₂)

/-- Coordinate equality equivalence for `SwapProd R`. -/
theorem ext_coords_iff_and {x y : SwapProd R} : x = y ↔ x.fst = y.fst ∧ x.snd = y.snd :=
  ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨h₁, h₂⟩ ↦ ext_coords h₁ h₂⟩

/-- Decidable equality on `SwapProd R` inherited from `R`. -/
instance instDecidableEq [DecidableEq R] : DecidableEq (SwapProd R) :=
  fun x y ↦ decidable_of_iff (x.toProd = y.toProd)
    ⟨fun h ↦ by cases x; cases y; cases h; rfl, congrArg toProd⟩

/-- Finiteness on `SwapProd R` inherited from `R`. -/
instance instFinite [Finite R] : Finite (SwapProd R) :=
  Finite.of_injective toProd fun x y h ↦ by cases x; cases y; cases h; rfl

/-- Coordinate-swapping star operation `(x, y)* = (y, x)`. -/
instance instStar : Star (SwapProd R) where
  star x := ⟨x.toProd.swap⟩

@[simp, grind =]
theorem fst_star (x : SwapProd R) : (star x).fst = x.snd := rfl

@[simp, grind =]
theorem snd_star (x : SwapProd R) : (star x).snd = x.fst := rfl

end Basic

section CommRing

variable {R : Type*} [CommRing R]

/-- Commutative ring structure on `SwapProd R` pulled back from `R × R`. -/
instance instCommRing : CommRing (SwapProd R) :=
  let _ : Zero (SwapProd R) := ⟨⟨0⟩⟩
  let _ : One (SwapProd R) := ⟨⟨1⟩⟩
  let _ : Add (SwapProd R) := ⟨fun x y ↦ ⟨x.toProd + y.toProd⟩⟩
  let _ : Mul (SwapProd R) := ⟨fun x y ↦ ⟨x.toProd * y.toProd⟩⟩
  let _ : Neg (SwapProd R) := ⟨fun x ↦ ⟨-x.toProd⟩⟩
  let _ : Sub (SwapProd R) := ⟨fun x y ↦ ⟨x.toProd - y.toProd⟩⟩
  let _ : SMul ℕ (SwapProd R) := ⟨fun n x ↦ ⟨n • x.toProd⟩⟩
  let _ : SMul ℤ (SwapProd R) := ⟨fun z x ↦ ⟨z • x.toProd⟩⟩
  let _ : Pow (SwapProd R) ℕ := ⟨fun x n ↦ ⟨x.toProd ^ n⟩⟩
  let _ : NatCast (SwapProd R) := ⟨fun n ↦ ⟨n⟩⟩
  let _ : IntCast (SwapProd R) := ⟨fun z ↦ ⟨z⟩⟩
  Function.Injective.commRing toProd (fun x y h ↦ by cases x; cases y; congr)
    rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Swap involution `StarRing` instance on `SwapProd R`. -/
instance instStarRing : StarRing (SwapProd R) where
  star_involutive _ := ext_coords rfl rfl
  star_mul _ _ := ext_coords (mul_comm _ _) (mul_comm _ _)
  star_add _ _ := ext_coords rfl rfl

@[simp, grind =] theorem fst_zero : (0 : SwapProd R).fst = 0 := rfl
@[simp, grind =] theorem snd_zero : (0 : SwapProd R).snd = 0 := rfl
@[simp, grind =] theorem fst_one : (1 : SwapProd R).fst = 1 := rfl
@[simp, grind =] theorem snd_one : (1 : SwapProd R).snd = 1 := rfl
@[simp, grind =] theorem fst_add (x y : SwapProd R) : (x + y).fst = x.fst + y.fst := rfl
@[simp, grind =] theorem snd_add (x y : SwapProd R) : (x + y).snd = x.snd + y.snd := rfl
@[simp, grind =] theorem fst_neg (x : SwapProd R) : (-x).fst = -x.fst := rfl
@[simp, grind =] theorem snd_neg (x : SwapProd R) : (-x).snd = -x.snd := rfl
@[simp, grind =] theorem fst_sub (x y : SwapProd R) : (x - y).fst = x.fst - y.fst := rfl
@[simp, grind =] theorem snd_sub (x y : SwapProd R) : (x - y).snd = x.snd - y.snd := rfl
@[simp, grind =] theorem fst_mul (x y : SwapProd R) : (x * y).fst = x.fst * y.fst := rfl
@[simp, grind =] theorem snd_mul (x y : SwapProd R) : (x * y).snd = x.snd * y.snd := rfl
@[simp, grind =] theorem fst_pow (x : SwapProd R) (n : ℕ) : (x ^ n).fst = x.fst ^ n := rfl
@[simp, grind =] theorem snd_pow (x : SwapProd R) (n : ℕ) : (x ^ n).snd = x.snd ^ n := rfl

/-- Underlying ring equivalence `SwapProd R ≃+* R × R` forgetting the swap involution. -/
@[expose] def ringEquivProd : SwapProd R ≃+* R × R where
  toFun := toProd
  invFun p := ⟨p⟩
  left_inv x := by cases x; rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

@[simp]
theorem ringEquivProd_apply (x : SwapProd R) : ringEquivProd x = x.toProd := rfl

@[simp]
theorem ringEquivProd_symm_apply (p : R × R) : ringEquivProd.symm p = ⟨p⟩ := rfl

/-- Characterization of nonzero zero divisors in `SwapProd R`. -/
theorem mem_nonZeroTwoSidedZeroDivisors_iff {x : SwapProd R} :
    x ∈ nonZeroTwoSidedZeroDivisors (SwapProd R) ↔
      (x.fst ≠ 0 ∨ x.snd ≠ 0) ∧
        ∃ u v : R, (u ≠ 0 ∨ v ≠ 0) ∧ x.fst * u = 0 ∧ x.snd * v = 0 := by
  rw [Papers.arxiv_2403_10161.mem_nonZeroTwoSidedZeroDivisors_iff]
  constructor
  · rintro ⟨hx0, y, hy0, hxy | hyx⟩
    · refine ⟨not_and_or.mp fun ⟨h1, h2⟩ ↦ hx0 (ext_coords h1 h2),
        y.fst, y.snd, not_and_or.mp fun ⟨h1, h2⟩ ↦ hy0 (ext_coords h1 h2), ?_, ?_⟩
      · exact congrArg fst hxy
      · exact congrArg snd hxy
    · refine ⟨not_and_or.mp fun ⟨h1, h2⟩ ↦ hx0 (ext_coords h1 h2),
        y.fst, y.snd, not_and_or.mp fun ⟨h1, h2⟩ ↦ hy0 (ext_coords h1 h2), ?_, ?_⟩
      · rw [mul_comm]; exact congrArg fst hyx
      · rw [mul_comm]; exact congrArg snd hyx
  · rintro ⟨hx0, u, v, huv, h1, h2⟩
    refine ⟨fun hx ↦ (not_and_or.mpr hx0) (hx ▸ ⟨rfl, rfl⟩), ⟨(u, v)⟩,
      fun hy ↦ (not_and_or.mpr huv) ⟨congrArg fst hy, congrArg snd hy⟩,
      Or.inl (ext_coords h1 h2)⟩

end CommRing

end SwapProd

section CornerStarPeirce

/-- Involution on the corner ring `e R e` of a star projection `e`, inherited from `R`. -/
@[expose, instance_reducible] def cornerStarRing {R : Type*} [Ring R] [StarRing R] {e : R}
    (he : IsStarProjection e) : StarRing he.isIdempotentElem.Corner where
  star x := ⟨star x.1, by
    rw [Subsemigroup.mem_corner_iff he.isIdempotentElem]
    have hx := (Subsemigroup.mem_corner_iff he.isIdempotentElem).mp x.2
    refine ⟨?_, ?_⟩
    · calc e * star x.1 = star e * star x.1 := by rw [he.isSelfAdjoint.star_eq]
        _ = star (x.1 * e) := (star_mul x.1 e).symm
        _ = star x.1 := by rw [hx.2]
    · calc star x.1 * e = star x.1 * star e := by rw [he.isSelfAdjoint.star_eq]
        _ = star (e * x.1) := (star_mul e x.1).symm
        _ = star x.1 := by rw [hx.1]⟩
  star_involutive x := Subtype.ext (star_star x.1)
  star_mul x y := Subtype.ext (star_mul x.1 y.1)
  star_add x y := Subtype.ext (star_add x.1 y.1)

/-- `$*$-Peirce decomposition`: a central star projection `e ∈ Subring.center R` splits `R` as
a $*$-ring isomorphism `R ≃⋆+* he.Corner × he.one_sub.Corner`, extending
`IsIdempotentElem.ringEquivCornerProd`. -/
def cornerProdStarRingEquiv {R : Type*} [Ring R] [StarRing R] {e : R}
    (he : IsStarProjection e) (hc : e ∈ Subring.center R) :
    let _ : StarRing he.isIdempotentElem.Corner := cornerStarRing he
    let _ : StarRing he.one_sub.isIdempotentElem.Corner := cornerStarRing he.one_sub
    R ≃⋆+* he.isIdempotentElem.Corner × he.one_sub.isIdempotentElem.Corner :=
  let _ : StarRing he.isIdempotentElem.Corner := cornerStarRing he
  let _ : StarRing he.one_sub.isIdempotentElem.Corner := cornerStarRing he.one_sub
  let φ := he.isIdempotentElem.ringEquivCornerProd hc
  { toRingEquiv := φ
    map_star' := fun r ↦ by
      ext1 <;> apply Subtype.ext <;> dsimp [φ]
      · change (he.isIdempotentElem.compress (star r)).1 =
          star (he.isIdempotentElem.compress r).1
        rw [IsIdempotentElem.val_compress, IsIdempotentElem.val_compress, star_mul, star_mul,
          he.isSelfAdjoint.star_eq, mul_assoc]
      · change (he.one_sub.isIdempotentElem.compress (star r)).1 =
          star (he.one_sub.isIdempotentElem.compress r).1
        rw [IsIdempotentElem.val_compress, IsIdempotentElem.val_compress, star_mul, star_mul,
          he.one_sub.isSelfAdjoint.star_eq, mul_assoc] }

/-- Definitional evaluation formula for `cornerProdStarRingEquiv`. -/
theorem cornerProdStarRingEquiv_def {R : Type*} [Ring R] [StarRing R] {e : R}
    (he : IsStarProjection e) (hc : e ∈ Subring.center R) (r : R) :
    let _ : StarRing he.isIdempotentElem.Corner := cornerStarRing he
    let _ : StarRing he.one_sub.isIdempotentElem.Corner := cornerStarRing he.one_sub
    cornerProdStarRingEquiv he hc r =
      (he.isIdempotentElem.compress r, he.one_sub.isIdempotentElem.compress r) := by
  rfl

/-- First projection of `cornerProdStarRingEquiv`. -/
@[simp]
theorem cornerProdStarRingEquiv_apply_fst {R : Type*} [Ring R] [StarRing R] {e : R}
    (he : IsStarProjection e) (hc : e ∈ Subring.center R) (r : R) :
    let _ : StarRing he.isIdempotentElem.Corner := cornerStarRing he
    let _ : StarRing he.one_sub.isIdempotentElem.Corner := cornerStarRing he.one_sub
    (cornerProdStarRingEquiv he hc r).1 = he.isIdempotentElem.compress r := by
  rfl

/-- Second projection of `cornerProdStarRingEquiv`. -/
@[simp]
theorem cornerProdStarRingEquiv_apply_snd {R : Type*} [Ring R] [StarRing R] {e : R}
    (he : IsStarProjection e) (hc : e ∈ Subring.center R) (r : R) :
    let _ : StarRing he.isIdempotentElem.Corner := cornerStarRing he
    let _ : StarRing he.one_sub.isIdempotentElem.Corner := cornerStarRing he.one_sub
    (cornerProdStarRingEquiv he hc r).2 = he.one_sub.isIdempotentElem.compress r := by
  rfl

/-- Inverse evaluation of `cornerProdStarRingEquiv`. -/
@[simp]
theorem cornerProdStarRingEquiv_symm_apply {R : Type*} [Ring R] [StarRing R] {e : R}
    (he : IsStarProjection e) (hc : e ∈ Subring.center R)
    (p : he.isIdempotentElem.Corner × he.one_sub.isIdempotentElem.Corner) :
    let _ : StarRing he.isIdempotentElem.Corner := cornerStarRing he
    let _ : StarRing he.one_sub.isIdempotentElem.Corner := cornerStarRing he.one_sub
    (cornerProdStarRingEquiv he hc).symm p = p.1.1 + p.2.1 := by
  rfl

end CornerStarPeirce

namespace ZModStar

/-- Coordinate-wise/trivial involution `x* = x` on `ZMod n`, scoped to
`Papers.arxiv_2403_10161.ZModStar`. -/
scoped instance instStarRing (n : ℕ) : StarRing (ZMod n) := starRingOfComm

/-- Proof that `ZModStar.instStarRing` is the identity involution (`TrivialStar`). -/
scoped instance instTrivialStar (n : ℕ) : TrivialStar (ZMod n) := ⟨fun _ ↦ rfl⟩

end ZModStar

/-! ### 4. Zero-Divisor Graphs of $*$-Rings -/

section GraphDefs

variable (R : Type*) [NonUnitalRing R] [StarRing R]

/-- Patil–Waphare's zero-divisor graph $\Gamma^*(R)$ on $Z^*(R)$, where distinct `x, y ∈ Z^*(R)`
are adjacent iff `x * star y = 0`. -/
@[expose] def starZeroDivisorGraph : SimpleGraph (nonZeroTwoSidedZeroDivisors R) where
  Adj x y := x ≠ y ∧ x.1 * star y.1 = 0
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by simpa [star_mul] using congrArg star h⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional unfolding of `starZeroDivisorGraph`. -/
theorem starZeroDivisorGraph_def (x y : nonZeroTwoSidedZeroDivisors R) :
    (starZeroDivisorGraph R).Adj x y = (x ≠ y ∧ x.1 * star y.1 = 0) :=
  rfl

/-- Logical characterization of adjacency in `starZeroDivisorGraph`. -/
@[simp, grind =]
theorem starZeroDivisorGraph_adj {x y : nonZeroTwoSidedZeroDivisors R} :
    (starZeroDivisorGraph R).Adj x y ↔ x ≠ y ∧ x.1 * star y.1 = 0 :=
  Iff.rfl

/-- Underlying-element form of adjacency in `starZeroDivisorGraph`. -/
theorem starZeroDivisorGraph_adj_iff_val_ne {x y : nonZeroTwoSidedZeroDivisors R} :
    (starZeroDivisorGraph R).Adj x y ↔ x.1 ≠ y.1 ∧ x.1 * star y.1 = 0 := by
  rw [starZeroDivisorGraph_adj, ne_eq, Subtype.ext_iff]

/-- The generalized zero-divisor graph $\Gamma'(R)$ of a $*$-ring `R` on $Z^*(R)$, where
distinct `x, y ∈ Z^*(R)` are adjacent iff `posPow x n * star y = 0` or
`posPow y n * star x = 0` for some positive integer `n`. -/
@[expose] def genZeroDivisorGraph : SimpleGraph (nonZeroTwoSidedZeroDivisors R) where
  Adj x y :=
    x ≠ y ∧ ∃ n : ℕ+, posPow x.1 n * star y.1 = 0 ∨ posPow y.1 n * star x.1 = 0
  symm := ⟨fun _ _ ⟨hne, n, h⟩ ↦ ⟨hne.symm, n, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional unfolding of `genZeroDivisorGraph`. -/
theorem genZeroDivisorGraph_def (x y : nonZeroTwoSidedZeroDivisors R) :
    (genZeroDivisorGraph R).Adj x y =
      (x ≠ y ∧ ∃ n : ℕ+, posPow x.1 n * star y.1 = 0 ∨ posPow y.1 n * star x.1 = 0) :=
  rfl

/-- Logical characterization of adjacency in `genZeroDivisorGraph`. -/
@[simp, grind =]
theorem genZeroDivisorGraph_adj {x y : nonZeroTwoSidedZeroDivisors R} :
    (genZeroDivisorGraph R).Adj x y ↔
      x ≠ y ∧ ∃ n : ℕ+, posPow x.1 n * star y.1 = 0 ∨ posPow y.1 n * star x.1 = 0 :=
  Iff.rfl

/-- Underlying-element form of adjacency in `genZeroDivisorGraph`. -/
theorem genZeroDivisorGraph_adj_iff_val_ne {x y : nonZeroTwoSidedZeroDivisors R} :
    (genZeroDivisorGraph R).Adj x y ↔
      x.1 ≠ y.1 ∧
        ∃ n : ℕ+, posPow x.1 n * star y.1 = 0 ∨ posPow y.1 n * star x.1 = 0 := by
  rw [genZeroDivisorGraph_adj, ne_eq, Subtype.ext_iff]

/-- In a unital $*$-ring, $\Gamma'(S)$ adjacency uses ordinary powers `^`. -/
theorem genZeroDivisorGraph_adj_iff_pow {S : Type*} [Ring S] [StarRing S]
    {x y : nonZeroTwoSidedZeroDivisors S} :
    (genZeroDivisorGraph S).Adj x y ↔
      x ≠ y ∧ ∃ n : ℕ, 1 ≤ n ∧ (x.1 ^ n * star y.1 = 0 ∨ y.1 ^ n * star x.1 = 0) := by
  rw [genZeroDivisorGraph_adj]
  refine and_congr_right fun _ ↦ ⟨fun ⟨n, hn⟩ ↦ ⟨n.val, n.pos, ?_⟩, ?_⟩
  · rw [← posPow_eq_pow x.1 n, ← posPow_eq_pow y.1 n]; exact hn
  · rintro ⟨n, hn1, hn⟩
    refine ⟨⟨n, hn1⟩, ?_⟩
    rw [posPow_eq_pow x.1 ⟨n, hn1⟩, posPow_eq_pow y.1 ⟨n, hn1⟩]
    exact hn

/-- Redmond's zero-divisor graph $\overline{\Gamma(R)}$ on $Z^*(R)$, where distinct `x, y ∈ Z^*(R)`
are adjacent iff `x * y = 0` or `y * x = 0`. -/
@[expose] def redmondZeroDivisorGraph (S : Type*) [MulZeroClass S] :
    SimpleGraph (nonZeroTwoSidedZeroDivisors S) where
  Adj x y := x ≠ y ∧ (x.1 * y.1 = 0 ∨ y.1 * x.1 = 0)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional unfolding of `redmondZeroDivisorGraph`. -/
theorem redmondZeroDivisorGraph_def (S : Type*) [MulZeroClass S]
    (x y : nonZeroTwoSidedZeroDivisors S) :
    (redmondZeroDivisorGraph S).Adj x y = (x ≠ y ∧ (x.1 * y.1 = 0 ∨ y.1 * x.1 = 0)) :=
  rfl

/-- Logical characterization of `redmondZeroDivisorGraph` adjacency. -/
@[simp, grind =]
theorem redmondZeroDivisorGraph_adj {S : Type*} [MulZeroClass S]
    {x y : nonZeroTwoSidedZeroDivisors S} :
    (redmondZeroDivisorGraph S).Adj x y ↔ x ≠ y ∧ (x.1 * y.1 = 0 ∨ y.1 * x.1 = 0) :=
  Iff.rfl

instance instDecidableRelStarZeroDivisorGraphAdj
    [DecidableEq R] : DecidableRel (starZeroDivisorGraph R).Adj :=
  fun _ _ ↦ inferInstanceAs <| Decidable (_ ∧ _)

instance instDecidableRelRedmondZeroDivisorGraphAdj
    {S : Type*} [MulZeroClass S] [DecidableEq S] : DecidableRel (redmondZeroDivisorGraph S).Adj :=
  fun _ _ ↦ inferInstanceAs <| Decidable (_ ∧ _)

/-- For a commutative $*$-ring with trivial involution, `starZeroDivisorGraph C` is canonically
isomorphic to `SimpleGraph.zeroDivisorGraph C`. -/
@[expose] def starZeroDivisorGraphIsoZeroDivisorGraph
    {C : Type*} [CommRing C] [StarRing C] [TrivialStar C] :
    starZeroDivisorGraph C ≃g SimpleGraph.zeroDivisorGraph C where
  toFun x := ⟨x.1, nonZeroTwoSidedZeroDivisors_eq_nonZeroZeroDivisors (M := C) ▸ x.2⟩
  invFun x := ⟨x.1, (nonZeroTwoSidedZeroDivisors_eq_nonZeroZeroDivisors (M := C)).symm ▸ x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {x y} := by
    change (SimpleGraph.zeroDivisorGraph C).Adj ⟨x.1, _⟩ ⟨y.1, _⟩ ↔
      (starZeroDivisorGraph C).Adj x y
    rw [@SimpleGraph.zeroDivisorGraph_adj C _, @starZeroDivisorGraph_adj C _ _, ne_eq, ne_eq,
      Subtype.ext_iff, Subtype.ext_iff, star_trivial]

@[simp]
theorem starZeroDivisorGraphIsoZeroDivisorGraph_apply
    {C : Type*} [CommRing C] [StarRing C] [TrivialStar C]
    (x : nonZeroTwoSidedZeroDivisors C) :
    (starZeroDivisorGraphIsoZeroDivisorGraph (C := C) x).1 = x.1 :=
  rfl

@[simp]
theorem starZeroDivisorGraphIsoZeroDivisorGraph_symm_apply
    {C : Type*} [CommRing C] [StarRing C] [TrivialStar C]
    (x : Ring.nonZeroZeroDivisors C) :
    (starZeroDivisorGraphIsoZeroDivisorGraph (C := C).symm x).1 = x.1 :=
  rfl

end GraphDefs

section Functoriality

variable {R S T : Type*} [NonUnitalRing R] [StarRing R] [NonUnitalRing S] [StarRing S]
  [NonUnitalRing T] [StarRing T]

/-- A $*$-ring equivalence `e : R ≃⋆+* S` induces an isomorphism of $\Gamma^*$ graphs. -/
@[expose] def starZeroDivisorGraphIso (e : R ≃⋆+* S) :
    starZeroDivisorGraph R ≃g starZeroDivisorGraph S where
  toFun x := ⟨e x.1, (mulEquiv_mem_nonZeroTwoSidedZeroDivisors_iff e.toMulEquiv).mpr x.2⟩
  invFun y := ⟨e.symm y.1, (mulEquiv_mem_nonZeroTwoSidedZeroDivisors_iff e.symm.toMulEquiv).mpr y.2⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_rel_iff' {x y} := by
    change (starZeroDivisorGraph S).Adj ⟨e x.1, _⟩ ⟨e y.1, _⟩ ↔
      (starZeroDivisorGraph R).Adj x y
    rw [starZeroDivisorGraph_adj_iff_val_ne, starZeroDivisorGraph_adj_iff_val_ne]
    dsimp
    rw [← map_star, ← map_mul]
    exact and_congr (not_congr e.injective.eq_iff) (map_eq_zero_iff e e.injective)

@[simp]
theorem starZeroDivisorGraphIso_apply (e : R ≃⋆+* S) (x : nonZeroTwoSidedZeroDivisors R) :
    starZeroDivisorGraphIso e x =
      ⟨e x.1, (mulEquiv_mem_nonZeroTwoSidedZeroDivisors_iff e.toMulEquiv).mpr x.2⟩ :=
  rfl

@[simp]
theorem starZeroDivisorGraphIso_symm_apply (e : R ≃⋆+* S)
    (y : nonZeroTwoSidedZeroDivisors S) :
    (starZeroDivisorGraphIso e).symm y =
      ⟨e.symm y.1, (mulEquiv_mem_nonZeroTwoSidedZeroDivisors_iff e.symm.toMulEquiv).mpr y.2⟩ :=
  rfl

@[simp]
theorem starZeroDivisorGraphIso_refl :
    starZeroDivisorGraphIso (StarRingEquiv.refl : R ≃⋆+* R) = SimpleGraph.Iso.refl := by
  ext; rfl

theorem starZeroDivisorGraphIso_symm (e : R ≃⋆+* S) :
    (starZeroDivisorGraphIso e).symm = starZeroDivisorGraphIso e.symm := by
  ext; rfl

theorem starZeroDivisorGraphIso_trans (e₁ : R ≃⋆+* S) (e₂ : S ≃⋆+* T) :
    starZeroDivisorGraphIso (e₁.trans e₂) =
      (starZeroDivisorGraphIso e₁).trans (starZeroDivisorGraphIso e₂) := by
  ext; rfl

/-- A $*$-ring equivalence `e : R ≃⋆+* S` induces an isomorphism of $\Gamma'$ graphs. -/
@[expose] def genZeroDivisorGraphIso (e : R ≃⋆+* S) :
    genZeroDivisorGraph R ≃g genZeroDivisorGraph S where
  toFun x := ⟨e x.1, (mulEquiv_mem_nonZeroTwoSidedZeroDivisors_iff e.toMulEquiv).mpr x.2⟩
  invFun y := ⟨e.symm y.1, (mulEquiv_mem_nonZeroTwoSidedZeroDivisors_iff e.symm.toMulEquiv).mpr y.2⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_rel_iff' {x y} := by
    change (genZeroDivisorGraph S).Adj ⟨e x.1, _⟩ ⟨e y.1, _⟩ ↔
      (genZeroDivisorGraph R).Adj x y
    rw [genZeroDivisorGraph_adj_iff_val_ne, genZeroDivisorGraph_adj_iff_val_ne]
    dsimp
    refine and_congr (not_congr e.injective.eq_iff) (exists_congr fun n ↦ ?_)
    rw [← map_posPow, ← map_posPow, ← map_star, ← map_star, ← map_mul, ← map_mul,
      map_eq_zero_iff e e.injective, map_eq_zero_iff e e.injective]

@[simp]
theorem genZeroDivisorGraphIso_apply (e : R ≃⋆+* S) (x : nonZeroTwoSidedZeroDivisors R) :
    genZeroDivisorGraphIso e x =
      ⟨e x.1, (mulEquiv_mem_nonZeroTwoSidedZeroDivisors_iff e.toMulEquiv).mpr x.2⟩ :=
  rfl

@[simp]
theorem genZeroDivisorGraphIso_symm_apply (e : R ≃⋆+* S)
    (y : nonZeroTwoSidedZeroDivisors S) :
    (genZeroDivisorGraphIso e).symm y =
      ⟨e.symm y.1, (mulEquiv_mem_nonZeroTwoSidedZeroDivisors_iff e.symm.toMulEquiv).mpr y.2⟩ :=
  rfl

@[simp]
theorem genZeroDivisorGraphIso_refl :
    genZeroDivisorGraphIso (StarRingEquiv.refl : R ≃⋆+* R) = SimpleGraph.Iso.refl := by
  ext; rfl

theorem genZeroDivisorGraphIso_symm (e : R ≃⋆+* S) :
    (genZeroDivisorGraphIso e).symm = genZeroDivisorGraphIso e.symm := by
  ext; rfl

theorem genZeroDivisorGraphIso_trans (e₁ : R ≃⋆+* S) (e₂ : S ≃⋆+* T) :
    genZeroDivisorGraphIso (e₁.trans e₂) =
      (genZeroDivisorGraphIso e₁).trans (genZeroDivisorGraphIso e₂) := by
  ext; rfl

end Functoriality

end Papers.arxiv_2403_10161
