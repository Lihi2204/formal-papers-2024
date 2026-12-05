module

/- Source paper attribution (adapted work):
   Adapted from: Cristina Flaut and Andreea Baias, "The number of k-potent elements in the
   quaternion algebra HZp", arXiv:2412.02652 (v1), https://arxiv.org/abs/2412.02652.
   Copyright (c) 2024 Cristina Flaut and Andreea Baias. Licensed under Creative Commons
   Attribution 4.0 International (CC BY 4.0: https://creativecommons.org/licenses/by/4.0/,
   legal code: https://creativecommons.org/licenses/by/4.0/legalcode); provided without
   warranties (CC BY 4.0 Section 5 disclaimer of warranties). Modifications: AI-generated
   Lean 4 formalization adapted from the arXiv preprint; no endorsement by the original
   authors or licensors is implied.
-/

public import PaperLib.Algebra.Quaternion.Basic

import TauCeti.Data.ZMod.SumSquares

/-!
# Foundational definitions and structural characterizations for `k`-potent elements in `ℍ[ZMod p]`

This module formalizes the foundational ring-theoretic and quaternion-algebraic definitions,
identities, and structural characterizations from Section 1 and the opening of Section 2 of
Cristina Flaut and Andreea Baias, *"The number of $k$-potent elements in the quaternion algebra
$\mathbb{H}_{\mathbb{Z}_p}$"* (`arXiv:2412.02652v1`).

We define the positive-exponent nilpotency index `nilpotencyIndex` and the $k$-potency predicate
`IsKPotent` in arbitrary rings/monoids, the unit-order counting function `ZMod.thetaCount`
($\Theta_p(k)$) in $(\mathbb{Z}/p\mathbb{Z})^\times$, and the $k$-potent quaternion counting
function `Quaternion.kPotentCount` ($\mathcal{I}_p(k)$) in $\mathbb{H}_{\mathbb{Z}_p} =
\mathbb{H}[\mathbb{Z}/p\mathbb{Z}]$. Alongside the Hamilton basis multiplication table, quadratic
Cayley–Hamilton identity, scalar-subalgebra characterization, and matrix-algebra splitting of
$\mathbb{H}[\mathbb{Z}/p\mathbb{Z}]$ for odd primes $p$, we establish the nilpotency dichotomy on
$\mathbb{H}[\mathbb{Z}/p\mathbb{Z}]$ and the zero-norm and nonzero-norm characterizations of
$k$-potent quaternions.

## Main declarations

* `nilpotencyIndex`: smallest positive exponent $n > 0$ with $x^n = 0$, together with
  `nilpotencyIndex_def`, `nilpotencyIndex_pos`, `pow_nilpotencyIndex_eq_zero`,
  `pow_ne_zero_of_lt_nilpotencyIndex`, `nilpotencyIndex_le_of_pow_eq_zero`, and
  `nilpotencyIndex_eq_iff`.
* `IsKPotent`: predicate asserting that $k > 1$ is the smallest integer greater than $1$ such that
  $x^k = x$, with computable decidability `instDecidableIsKPotent`, small-$k$ characterizations
  `isKPotent_two_iff`, `isKPotent_three_iff`, `isKPotent_four_iff`, `isKPotent_five_iff`,
  equivalence invariance `MulEquiv.isKPotent_iff`, `RingEquiv.isKPotent_iff`,
  `AlgEquiv.isKPotent_iff`, and unit-order characterizations `isKPotent_coe_unit_iff` and
  `IsUnit.isKPotent_iff_orderOf`.
* `ZMod.thetaCount`: number $\Theta_p(k)$ of units in `(ZMod p)ˣ` of multiplicative order $k - 1$
  for $k > 1$, together with `ZMod.thetaCount_eq_card_filter`, `ZMod.orderOf_eq_two_iff`,
  `ZMod.thetaCount_three`, `ZMod.thetaCount_four_eq_card_filter`, and
  `ZMod.thetaCount_five_eq_card_filter`.
* `QuaternionAlgebra.instDecidableEq`, `QuaternionAlgebra.instFintype`, `QuaternionAlgebra.card`:
  computable decidable equality and `Fintype` structure on `ℍ[R,c₁,c₂,c₃]`.
* `Quaternion.basis_i_mul_i`, `Quaternion.basis_i_mul_j`, `Quaternion.basis_i_mul_k`,
  `Quaternion.basis_j_mul_i`, `Quaternion.basis_j_mul_j`, `Quaternion.basis_j_mul_k`,
  `Quaternion.basis_k_mul_i`, `Quaternion.basis_k_mul_j`, `Quaternion.basis_k_mul_k`,
  `Quaternion.add_star_mul_self`, `Quaternion.sq_sub_reducedTrace_mul_add_normSq`,
  `Quaternion.sq_eq_reducedTrace_mul_sub_normSq`, `Quaternion.mem_range_algebraMap_iff_im_eq_zero`,
  `Quaternion.smul_add_algebraMap_eq_zero_iff_of_not_mem_range`: Hamilton quaternion multiplication
  table, trace-norm quadratic equation, and scalar-range / linear-independence lemmas.
* `Quaternion.nonempty_algEquiv_matrix_zmod`: split algebra isomorphism
  `ℍ[ZMod p] ≃ₐ[ZMod p] Matrix (Fin 2) (Fin 2) (ZMod p)` for odd primes $p$.
* `Quaternion.kPotentCount`: cardinality $\mathcal{I}_p(k)$ of `{x : ℍ[ZMod p] // IsKPotent k x}`,
  together with `Quaternion.kPotentCount_def` and `Quaternion.kPotentCount_eq_card_filter`.
* `Quaternion.isNilpotent_iff_sq_eq_zero`,
  `Quaternion.isNilpotent_iff_normSq_and_reducedTrace`,
  `Quaternion.nilpotencyIndex_eq_two_of_ne_zero`: characterization and nilpotency index of
  nilpotent elements in `ℍ[ZMod p]`.
* `Quaternion.pow_of_normSq_eq_zero`, `Quaternion.isKPotent_of_normSq_eq_zero_iff`,
  `Quaternion.isKPotent_of_normSq_ne_zero_iff`: power formula on the norm-zero cone and
  characterizations of $k$-potent elements of zero and nonzero norm in `ℍ[ZMod p]`.

## Source correspondence

* Section 1, multiplication table (`main.tex` lines 79–89): `Quaternion.basis_i_mul_i`,
  `Quaternion.basis_i_mul_j`, `Quaternion.basis_i_mul_k`, `Quaternion.basis_j_mul_i`,
  `Quaternion.basis_j_mul_j`, `Quaternion.basis_j_mul_k`, `Quaternion.basis_k_mul_i`,
  `Quaternion.basis_k_mul_j`, `Quaternion.basis_k_mul_k`.
* Section 1, conjugate, trace, norm, and quadratic identity (`main.tex` lines 106–137):
  `Quaternion.add_star_mul_self`, `Quaternion.sq_sub_reducedTrace_mul_add_normSq`,
  `Quaternion.sq_eq_reducedTrace_mul_sub_normSq`, `Quaternion.mem_range_algebraMap_iff_im_eq_zero`,
  `Quaternion.smul_add_algebraMap_eq_zero_iff_of_not_mem_range`.
* Section 1, split quaternion algebra over $\mathbb{Z}_p$ (`main.tex` lines 139–141):
  `Quaternion.nonempty_algEquiv_matrix_zmod`.
* Section 1, Definition 1 (`main.tex` lines 145–152): `nilpotencyIndex`, `IsKPotent`,
  `isKPotent_two_iff`, `isKPotent_three_iff`, `isKPotent_four_iff`, `isKPotent_five_iff`,
  `isKPotent_coe_unit_iff`, `IsUnit.isKPotent_iff_orderOf`.
* Section 1, notation $\mathcal{I}_p(k)$ (`main.tex` line 160): `Quaternion.kPotentCount`,
  `Quaternion.kPotentCount_eq_card_filter`.
* Section 1, Remark 3 (`main.tex` lines 171–174): `Quaternion.isNilpotent_iff_sq_eq_zero`,
  `Quaternion.isNilpotent_iff_normSq_and_reducedTrace`,
  `Quaternion.nilpotencyIndex_eq_two_of_ne_zero`.
* Section 2, Case 1 & Case 2 structure and Remark 13 (`main.tex` lines 293–310, together with
  $\Theta_p(k)$ on lines 375, 612, 799): `ZMod.thetaCount`, `ZMod.orderOf_eq_two_iff`,
  `ZMod.thetaCount_three`, `ZMod.thetaCount_four_eq_card_filter`,
  `ZMod.thetaCount_five_eq_card_filter`, `Quaternion.pow_of_normSq_eq_zero`,
  `Quaternion.isKPotent_of_normSq_eq_zero_iff`, `Quaternion.isKPotent_of_normSq_ne_zero_iff`.
-/

public section

namespace Papers.arxiv_2412_02652

open scoped Quaternion Papers.arxiv_2412_02652
open _root_.Quaternion _root_.QuaternionAlgebra

/-! ### 1. Positive-exponent nilpotency index and `k`-potent elements -/

section NilpotencyIndexZeroPow

variable {R : Type*} [Zero R] [Pow R ℕ]

/-- The positive-exponent nilpotency index of `x : R`: the smallest positive integer `n > 0` such
that `x ^ n = 0` (taking the value `0` via `Nat.sInf_empty` when no such positive integer
exists). -/
noncomputable def nilpotencyIndex (x : R) : ℕ :=
  sInf {n : ℕ | 0 < n ∧ x ^ n = 0}

/-- Definitional expansion of `nilpotencyIndex`. -/
theorem nilpotencyIndex_def (x : R) :
    nilpotencyIndex x = sInf {n : ℕ | 0 < n ∧ x ^ n = 0} := by
  rfl

end NilpotencyIndexZeroPow

section NilpotencyIndexMonoidWithZero

variable {R : Type*} [MonoidWithZero R]

private lemma nonempty_pos_pow_eq_zero_of_isNilpotent {x : R} (hx : IsNilpotent x) :
    {n : ℕ | 0 < n ∧ x ^ n = 0}.Nonempty := by
  obtain ⟨n, hn⟩ := hx
  exact ⟨n + 1, Nat.succ_pos n, by rw [pow_succ, hn, zero_mul]⟩

/-- Every nilpotent element in a monoid with zero has strictly positive `nilpotencyIndex`. -/
theorem nilpotencyIndex_pos {x : R} (hx : IsNilpotent x) : 0 < nilpotencyIndex x :=
  (Nat.sInf_mem (nonempty_pos_pow_eq_zero_of_isNilpotent hx)).1

/-- Raising a nilpotent element `x` to its `nilpotencyIndex` yields `0`. -/
theorem pow_nilpotencyIndex_eq_zero {x : R} (hx : IsNilpotent x) :
    x ^ nilpotencyIndex x = 0 :=
  (Nat.sInf_mem (nonempty_pos_pow_eq_zero_of_isNilpotent hx)).2

section Nontrivial

variable [Nontrivial R]

/-- In a nontrivial monoid with zero, every power strictly below `nilpotencyIndex x` is nonzero. -/
theorem pow_ne_zero_of_lt_nilpotencyIndex {x : R} {m : ℕ} (hm : m < nilpotencyIndex x) :
    x ^ m ≠ 0 := by
  intro hm0
  have hm_pos : 0 < m := by
    rcases eq_or_ne m 0 with rfl | hne
    · rw [pow_zero] at hm0
      exact (one_ne_zero hm0).elim
    · exact Nat.pos_of_ne_zero hne
  exact hm.not_ge (Nat.sInf_le ⟨hm_pos, hm0⟩)

/-- In a nontrivial monoid with zero, any vanishing power `x ^ n = 0` bounds `nilpotencyIndex x`
from above. -/
theorem nilpotencyIndex_le_of_pow_eq_zero {x : R} {n : ℕ} (hn : x ^ n = 0) :
    nilpotencyIndex x ≤ n := by
  have hn_pos : 0 < n := by
    rcases eq_or_ne n 0 with rfl | hne
    · rw [pow_zero] at hn
      exact (one_ne_zero hn).elim
    · exact Nat.pos_of_ne_zero hne
  exact Nat.sInf_le ⟨hn_pos, hn⟩

/-- In a nontrivial monoid with zero, `nilpotencyIndex x = n` for a nilpotent element `x` holds if
and only if `x ^ n = 0` and `x ^ m ≠ 0` for all `m < n`. -/
theorem nilpotencyIndex_eq_iff {x : R} (hx : IsNilpotent x) {n : ℕ} :
    nilpotencyIndex x = n ↔ x ^ n = 0 ∧ ∀ m < n, x ^ m ≠ 0 := by
  refine ⟨?_, fun ⟨hn, hmin⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨pow_nilpotencyIndex_eq_zero hx, fun _ hm ↦ pow_ne_zero_of_lt_nilpotencyIndex hm⟩
  · refine le_antisymm (nilpotencyIndex_le_of_pow_eq_zero hn) ?_
    by_contra hlt
    exact hmin (nilpotencyIndex x) (not_le.mp hlt) (pow_nilpotencyIndex_eq_zero hx)

end Nontrivial

end NilpotencyIndexMonoidWithZero

section IsKPotentPow

variable {R : Type*} [Pow R ℕ]

/-- An element `x : R` is `k`-potent (`IsKPotent k x`) if `1 < k`, `x ^ k = x`, and `x ^ m ≠ x` for
every integer `m` with `1 < m < k`. -/
def IsKPotent (k : ℕ) (x : R) : Prop :=
  1 < k ∧ x ^ k = x ∧ ∀ m : ℕ, 1 < m → m < k → x ^ m ≠ x

/-- Definitional expansion of `IsKPotent`. -/
theorem isKPotent_def (k : ℕ) (x : R) :
    IsKPotent k x = (1 < k ∧ x ^ k = x ∧ ∀ m : ℕ, 1 < m → m < k → x ^ m ≠ x) := by
  rfl

@[simp, grind =]
theorem isKPotent_iff {k : ℕ} {x : R} :
    IsKPotent k x ↔ 1 < k ∧ x ^ k = x ∧ ∀ m : ℕ, 1 < m → m < k → x ^ m ≠ x := by
  rfl

/-- Computable `Decidable` instance for `IsKPotent k x` whenever `R` has decidable equality. -/
instance instDecidableIsKPotent [DecidableEq R] (k : ℕ) (x : R) : Decidable (IsKPotent k x) :=
  decidable_of_iff (1 < k ∧ x ^ k = x ∧ ∀ m < k, 1 < m → x ^ m ≠ x) <| by
    rw [isKPotent_iff]
    exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
      ⟨fun h m h1 h2 ↦ h m h2 h1, fun h m h2 h1 ↦ h m h1 h2⟩

/-- The `k`-potency exponent `k` of a `k`-potent element satisfies `1 < k`. -/
theorem IsKPotent.one_lt {k : ℕ} {x : R} (h : IsKPotent k x) : 1 < k :=
  h.1

/-- A `k`-potent element `x` satisfies `x ^ k = x`. -/
theorem IsKPotent.pow_eq {k : ℕ} {x : R} (h : IsKPotent k x) : x ^ k = x :=
  h.2.1

/-- No intermediate exponent `1 < m < k` fixes a `k`-potent element `x`. -/
theorem IsKPotent.pow_ne {k : ℕ} {x : R} (h : IsKPotent k x) {m : ℕ} (hm₁ : 1 < m) (hm₂ : m < k) :
    x ^ m ≠ x :=
  h.2.2 m hm₁ hm₂

/-- Uniqueness of the `k`-potency index: an element can be `k`-potent for at most one `k`. -/
theorem IsKPotent.eq_of_isKPotent {k₁ k₂ : ℕ} {x : R} (h₁ : IsKPotent k₁ x)
    (h₂ : IsKPotent k₂ x) : k₁ = k₂ := by
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact (h₂.pow_ne h₁.one_lt hlt h₁.pow_eq).elim
  · rfl
  · exact (h₁.pow_ne h₂.one_lt hgt h₂.pow_eq).elim

/-- An element `x` is `3`-potent (tripotent) if and only if `x ^ 3 = x` and `x ^ 2 ≠ x`. -/
theorem isKPotent_three_iff {x : R} : IsKPotent 3 x ↔ x ^ 3 = x ∧ x ^ 2 ≠ x := by
  rw [isKPotent_iff]
  refine ⟨fun ⟨_, h3, hne⟩ ↦ ⟨h3, hne 2 (by decide) (by decide)⟩, fun ⟨h3, h2⟩ ↦ ?_⟩
  refine ⟨by decide, h3, fun m hm1 hm3 ↦ ?_⟩
  obtain rfl : m = 2 := by omega
  exact h2

/-- An element `x` is `4`-potent if and only if `x ^ 4 = x`, `x ^ 2 ≠ x`, and `x ^ 3 ≠ x`. -/
theorem isKPotent_four_iff {x : R} : IsKPotent 4 x ↔ x ^ 4 = x ∧ x ^ 2 ≠ x ∧ x ^ 3 ≠ x := by
  rw [isKPotent_iff]
  refine ⟨fun ⟨_, h4, hne⟩ ↦ ⟨h4, hne 2 (by decide) (by decide), hne 3 (by decide) (by decide)⟩,
    fun ⟨h4, h2, h3⟩ ↦ ⟨by decide, h4, fun m hm1 hm4 ↦ ?_⟩⟩
  obtain rfl | rfl : m = 2 ∨ m = 3 := by omega
  · exact h2
  · exact h3

/-- An element `x` is `5`-potent if and only if `x ^ 5 = x`, `x ^ 2 ≠ x`, `x ^ 3 ≠ x`, and
`x ^ 4 ≠ x`. -/
theorem isKPotent_five_iff {x : R} :
    IsKPotent 5 x ↔ x ^ 5 = x ∧ x ^ 2 ≠ x ∧ x ^ 3 ≠ x ∧ x ^ 4 ≠ x := by
  rw [isKPotent_iff]
  refine ⟨fun ⟨_, h5, hne⟩ ↦
      ⟨h5, hne 2 (by decide) (by decide), hne 3 (by decide) (by decide),
        hne 4 (by decide) (by decide)⟩,
    fun ⟨h5, h2, h3, h4⟩ ↦ ⟨by decide, h5, fun m hm1 hm5 ↦ ?_⟩⟩
  obtain rfl | rfl | rfl : m = 2 ∨ m = 3 ∨ m = 4 := by omega
  · exact h2
  · exact h3
  · exact h4

end IsKPotentPow

section IsKPotentMonoid

variable {R S : Type*} [Monoid R] [Monoid S]

/-- In a monoid, `2`-potent elements coincide with idempotent elements (`IsIdempotentElem`). -/
theorem isKPotent_two_iff {x : R} : IsKPotent 2 x ↔ IsIdempotentElem x := by
  rw [isKPotent_iff, IsIdempotentElem, ← sq]
  exact ⟨fun ⟨_, h2, _⟩ ↦ h2, fun h2 ↦ ⟨by decide, h2, fun m hm1 hm2 ↦ by omega⟩⟩

/-- Multiplicative equivalences preserve `IsKPotent` in both directions. -/
theorem MulEquiv.isKPotent_iff (e : R ≃* S) {k : ℕ} {x : R} :
    IsKPotent k (e x) ↔ IsKPotent k x := by
  simp only [Papers.arxiv_2412_02652.isKPotent_iff, ← map_pow, e.injective.eq_iff,
    e.injective.ne_iff]

/-- A coerced unit `(u : R)` in a monoid `R` is `k`-potent if and only if `1 < k` and `u` has
multiplicative order `k - 1` in `Rˣ`. -/
theorem isKPotent_coe_unit_iff {k : ℕ} {u : Rˣ} :
    IsKPotent k (u : R) ↔ 1 < k ∧ orderOf u = k - 1 := by
  rw [isKPotent_iff]
  by_cases hk : 1 < k
  · have hk_pos : 0 < k - 1 := Nat.sub_pos_of_lt hk
    rw [orderOf_eq_iff hk_pos]
    have hpow : ∀ n : ℕ, 1 ≤ n → ((u : R) ^ n = (u : R) ↔ u ^ (n - 1) = 1) := by
      intro n hn
      rw [← Units.val_pow_eq_pow_val, ← Units.ext_iff]
      nth_rw 1 [← Nat.sub_add_cancel hn]
      rw [pow_succ, ← mul_inv_eq_one, mul_assoc, mul_inv_cancel, mul_one]
    refine ⟨fun ⟨_, hpow_k, hmin⟩ ↦ ⟨hk, (hpow k hk.le).mp hpow_k, fun m hm_lt hm_pos hm_eq ↦ ?_⟩,
      fun ⟨_, hpow_k, hmin⟩ ↦ ⟨hk, (hpow k hk.le).mpr hpow_k, fun m hm1 hm_lt hm_eq ↦ ?_⟩⟩
    · exact hmin (m + 1) (by omega) (by omega) ((hpow (m + 1) (by omega)).mpr hm_eq)
    · exact hmin (m - 1) (by omega) (by omega) ((hpow m hm1.le).mp hm_eq)
  · simp [hk]

/-- A unit `x : R` in a monoid is `k`-potent if and only if `1 < k` and `orderOf x = k - 1`. -/
theorem IsUnit.isKPotent_iff_orderOf {k : ℕ} {x : R} (hx : IsUnit x) :
    IsKPotent k x ↔ 1 < k ∧ orderOf x = k - 1 := by
  obtain ⟨u, rfl⟩ := hx
  rw [isKPotent_coe_unit_iff, orderOf_units]

end IsKPotentMonoid

section IsKPotentEquiv

/-- Ring equivalences preserve `IsKPotent` in both directions. -/
theorem RingEquiv.isKPotent_iff {R S : Type*} [Semiring R] [Semiring S] (e : R ≃+* S) {k : ℕ}
    {x : R} : IsKPotent k (e x) ↔ IsKPotent k x :=
  MulEquiv.isKPotent_iff e.toMulEquiv

/-- Algebra equivalences preserve `IsKPotent` in both directions. -/
theorem AlgEquiv.isKPotent_iff {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B]
    [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B) {k : ℕ} {x : A} :
    IsKPotent k (e x) ↔ IsKPotent k x :=
  RingEquiv.isKPotent_iff e.toRingEquiv

end IsKPotentEquiv

/-! ### 2. Unit-order count `ZMod.thetaCount` in `(ZMod p)ˣ` -/

namespace ZMod

/-- Number $\Theta_p(k)$ of units in `(ZMod p)ˣ` of multiplicative order `k - 1` when `1 < k`, and
`0` for `k ≤ 1`. -/
noncomputable def thetaCount (p k : ℕ) : ℕ :=
  if 1 < k then Nat.card {u : (ZMod p)ˣ // orderOf u = k - 1} else 0

/-- Definitional expansion of `ZMod.thetaCount`. -/
theorem thetaCount_def (p k : ℕ) :
    thetaCount p k = if 1 < k then Nat.card {u : (ZMod p)ˣ // orderOf u = k - 1} else 0 := by
  rfl

/-- For `k ≤ 1`, `ZMod.thetaCount p k` vanishes. -/
@[simp]
theorem thetaCount_of_le_one (p : ℕ) {k : ℕ} (hk : k ≤ 1) : thetaCount p k = 0 := by
  rw [thetaCount_def, ite_eq_right_iff]
  intro hlt
  omega

/-- For `1 < k`, `ZMod.thetaCount p k` equals the cardinality of `{u : (ZMod p)ˣ // orderOf u =
k - 1}`. -/
theorem thetaCount_of_one_lt (p : ℕ) {k : ℕ} (hk : 1 < k) :
    thetaCount p k = Nat.card {u : (ZMod p)ˣ // orderOf u = k - 1} := by
  rw [thetaCount_def, ite_eq_left_iff]
  intro hle
  exact (hle hk).elim

/-- For nonzero `p` and `1 < k`, `ZMod.thetaCount p k` equals the cardinality of the `Finset.univ`
filter of units in `(ZMod p)ˣ` of order `k - 1`. -/
theorem thetaCount_eq_card_filter (p : ℕ) [NeZero p] {k : ℕ} (hk : 1 < k) :
    thetaCount p k = (Finset.univ.filter fun u : (ZMod p)ˣ ↦ orderOf u = k - 1).card := by
  rw [thetaCount_of_one_lt p hk, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- For an odd prime `p`, `-1` is the unique element of `(ZMod p)ˣ` of multiplicative order `2`. -/
theorem orderOf_eq_two_iff {p : ℕ} [Fact p.Prime] (hp : Odd p) (u : (ZMod p)ˣ) :
    orderOf u = 2 ↔ u = -1 := by
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact Nat.not_odd_iff_even.mpr even_two hp
  rw [← orderOf_units, CharP.orderOf_eq_two_iff p hp2, Units.ext_iff, Units.val_neg, Units.val_one]

/-- For an odd prime `p`, `(ZMod p)ˣ` has exactly one element of multiplicative order `2`, namely
`-1`, so `ZMod.thetaCount p 3 = 1`. -/
theorem thetaCount_three (p : ℕ) [Fact p.Prime] (hp : Odd p) : thetaCount p 3 = 1 := by
  rw [thetaCount_of_one_lt p (by decide : 1 < 3)]
  simp_rw [show 3 - 1 = 2 from rfl, orderOf_eq_two_iff hp]
  exact Nat.card_unique

/-- Computable filter formula for `ZMod.thetaCount p 4` over `(ZMod p)ˣ` when `p ≠ 0`. -/
theorem thetaCount_four_eq_card_filter (p : ℕ) [NeZero p] :
    thetaCount p 4 = (Finset.univ.filter fun u : (ZMod p)ˣ ↦ u ^ 3 = 1 ∧ u ≠ 1).card := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [thetaCount_eq_card_filter p (by decide : 1 < 4)]
  congr 2
  ext u
  rw [show 4 - 1 = 3 from rfl]
  exact orderOf_eq_prime_iff

/-- Computable filter formula for `ZMod.thetaCount p 5` over `(ZMod p)ˣ` when `p ≠ 0`. -/
theorem thetaCount_five_eq_card_filter (p : ℕ) [NeZero p] :
    thetaCount p 5 = (Finset.univ.filter fun u : (ZMod p)ˣ ↦ u ^ 4 = 1 ∧ u ^ 2 ≠ 1).card := by
  rw [thetaCount_eq_card_filter p (by decide : 1 < 5)]
  congr 2
  ext u
  rw [show 5 - 1 = 4 from rfl, orderOf_eq_iff (by decide : 0 < 4)]
  refine ⟨fun ⟨h4, hmin⟩ ↦ ⟨h4, hmin 2 (by decide) (by decide)⟩, fun ⟨h4, h2⟩ ↦ ⟨h4, ?_⟩⟩
  intro m hm4 hm0
  obtain rfl | rfl | rfl : m = 1 ∨ m = 2 ∨ m = 3 := by omega
  · intro h1
    rw [pow_one] at h1
    exact h2 (by rw [h1, one_pow])
  · exact h2
  · intro h3
    have hu1 : u = 1 := by
      calc u = 1 * u := (one_mul u).symm
        _ = u ^ 3 * u := by rw [h3]
        _ = u ^ 4 := (pow_succ u 3).symm
        _ = 1 := h4
    exact h2 (by rw [hu1, one_pow])

end ZMod

/-! ### 3. Finiteness and decidability on quaternion algebras -/

/-- Computable `DecidableEq` instance on `ℍ[R,c₁,c₂,c₃]` from `[DecidableEq R]`. -/
scoped instance QuaternionAlgebra.instDecidableEq {R : Type*} [DecidableEq R]
    {c₁ c₂ c₃ : R} : DecidableEq ℍ[R,c₁,c₂,c₃] :=
  fun a b ↦ decidable_of_iff (a.re = b.re ∧ a.imI = b.imI ∧ a.imJ = b.imJ ∧ a.imK = b.imK) <| by
    simp [QuaternionAlgebra.ext_iff]

/-- Computable `Fintype` instance on `ℍ[R,c₁,c₂,c₃]` from `[Fintype R]`. -/
scoped instance QuaternionAlgebra.instFintype {R : Type*} [Fintype R] {c₁ c₂ c₃ : R} :
    Fintype ℍ[R,c₁,c₂,c₃] :=
  Fintype.ofEquiv (R × R × R × R) (QuaternionAlgebra.equivProd c₁ c₂ c₃).symm

/-- The cardinality `Fintype.card ℍ[R,c₁,c₂,c₃]` equals `Fintype.card R ^ 4`. -/
@[scoped simp]
theorem QuaternionAlgebra.card {R : Type*} [Fintype R] (c₁ c₂ c₃ : R) :
    Fintype.card ℍ[R,c₁,c₂,c₃] = Fintype.card R ^ 4 := by
  rw [Fintype.card_congr (QuaternionAlgebra.equivProd c₁ c₂ c₃)]
  simp only [Fintype.card_prod]
  ring

open scoped Papers.arxiv_2412_02652.QuaternionAlgebra

/-! ### 4. Quaternion algebra `ℍ[ZMod p]` setup, nilpotent dichotomy, and `k`-potent structure -/

namespace Quaternion

section CommRing

variable {R : Type*} [CommRing R]

/-- Hamilton basis identity $\mathbf{i}^2 = -1$ in `ℍ[R]`. -/
theorem basis_i_mul_i :
    (QuaternionAlgebra.Basis.self R : QuaternionAlgebra.Basis ℍ[R] (-1 : R) 0 (-1)).i *
      (QuaternionAlgebra.Basis.self R).i = -1 := by
  ext <;> simp

/-- Hamilton basis identity $\mathbf{i}\mathbf{j} = \mathbf{k}$ in `ℍ[R]`. -/
theorem basis_i_mul_j :
    (QuaternionAlgebra.Basis.self R : QuaternionAlgebra.Basis ℍ[R] (-1 : R) 0 (-1)).i *
      (QuaternionAlgebra.Basis.self R).j = (QuaternionAlgebra.Basis.self R).k := by
  ext <;> simp

/-- Hamilton basis identity $\mathbf{i}\mathbf{k} = -\mathbf{j}$ in `ℍ[R]`. -/
theorem basis_i_mul_k :
    (QuaternionAlgebra.Basis.self R : QuaternionAlgebra.Basis ℍ[R] (-1 : R) 0 (-1)).i *
      (QuaternionAlgebra.Basis.self R).k = -(QuaternionAlgebra.Basis.self R).j := by
  ext <;> simp

/-- Hamilton basis identity $\mathbf{j}\mathbf{i} = -\mathbf{k}$ in `ℍ[R]`. -/
theorem basis_j_mul_i :
    (QuaternionAlgebra.Basis.self R : QuaternionAlgebra.Basis ℍ[R] (-1 : R) 0 (-1)).j *
      (QuaternionAlgebra.Basis.self R).i = -(QuaternionAlgebra.Basis.self R).k := by
  ext <;> simp

/-- Hamilton basis identity $\mathbf{j}^2 = -1$ in `ℍ[R]`. -/
theorem basis_j_mul_j :
    (QuaternionAlgebra.Basis.self R : QuaternionAlgebra.Basis ℍ[R] (-1 : R) 0 (-1)).j *
      (QuaternionAlgebra.Basis.self R).j = -1 := by
  ext <;> simp

/-- Hamilton basis identity $\mathbf{j}\mathbf{k} = \mathbf{i}$ in `ℍ[R]`. -/
theorem basis_j_mul_k :
    (QuaternionAlgebra.Basis.self R : QuaternionAlgebra.Basis ℍ[R] (-1 : R) 0 (-1)).j *
      (QuaternionAlgebra.Basis.self R).k = (QuaternionAlgebra.Basis.self R).i := by
  ext <;> simp

/-- Hamilton basis identity $\mathbf{k}\mathbf{i} = \mathbf{j}$ in `ℍ[R]`. -/
theorem basis_k_mul_i :
    (QuaternionAlgebra.Basis.self R : QuaternionAlgebra.Basis ℍ[R] (-1 : R) 0 (-1)).k *
      (QuaternionAlgebra.Basis.self R).i = (QuaternionAlgebra.Basis.self R).j := by
  ext <;> simp

/-- Hamilton basis identity $\mathbf{k}\mathbf{j} = -\mathbf{i}$ in `ℍ[R]`. -/
theorem basis_k_mul_j :
    (QuaternionAlgebra.Basis.self R : QuaternionAlgebra.Basis ℍ[R] (-1 : R) 0 (-1)).k *
      (QuaternionAlgebra.Basis.self R).j = -(QuaternionAlgebra.Basis.self R).i := by
  ext <;> simp

/-- Hamilton basis identity $\mathbf{k}^2 = -1$ in `ℍ[R]`. -/
theorem basis_k_mul_k :
    (QuaternionAlgebra.Basis.self R : QuaternionAlgebra.Basis ℍ[R] (-1 : R) 0 (-1)).k *
      (QuaternionAlgebra.Basis.self R).k = -1 := by
  ext <;> simp

/-- For any quaternion `q : ℍ[R]`, `(q + star q) * q = q ^ 2 + normSq q`. -/
theorem add_star_mul_self (q : ℍ[R]) :
    (q + star q) * q = q ^ 2 + ((Quaternion.normSq q : R) : ℍ[R]) := by
  rw [add_mul, ← sq, Quaternion.star_mul_self q]

/-- Quadratic Cayley–Hamilton identity on `ℍ[R]`: every quaternion `q` satisfies
`q ^ 2 - reducedTrace q * q + normSq q = 0`. -/
theorem sq_sub_reducedTrace_mul_add_normSq (q : ℍ[R]) :
    q ^ 2 - (QuaternionAlgebra.reducedTrace (-1 : R) 0 (-1) q : ℍ[R]) * q +
      ((Quaternion.normSq q : R) : ℍ[R]) = 0 := by
  rw [Quaternion.coe_mul_eq_smul, Quaternion.normSq_eq_normForm]
  exact QuaternionAlgebra.sq_sub_reducedTrace_smul_add_normForm q

/-- Every square `q ^ 2` in `ℍ[R]` equals `reducedTrace q * q - normSq q`. -/
theorem sq_eq_reducedTrace_mul_sub_normSq (q : ℍ[R]) :
    q ^ 2 = (QuaternionAlgebra.reducedTrace (-1 : R) 0 (-1) q : ℍ[R]) * q -
      ((Quaternion.normSq q : R) : ℍ[R]) := by
  rw [Quaternion.coe_mul_eq_smul, Quaternion.normSq_eq_normForm]
  exact QuaternionAlgebra.sq_eq_reducedTrace_smul_sub_normForm q

/-- A quaternion `x : ℍ[R]` belongs to the scalar subalgebra `Set.range (algebraMap R ℍ[R])` if and
only if its three imaginary coordinates `x.imI`, `x.imJ`, and `x.imK` vanish. -/
theorem mem_range_algebraMap_iff_im_eq_zero (x : ℍ[R]) :
    x ∈ Set.range (algebraMap R ℍ[R]) ↔ x.imI = 0 ∧ x.imJ = 0 ∧ x.imK = 0 := by
  rw [Quaternion.algebraMap_def, ← Quaternion.eq_re_iff_mem_range_coe]
  simp [Quaternion.ext_iff]

/-- Over any commutative ring `R`, if `x : ℍ[R]` has vanishing norm `Quaternion.normSq x = 0`, then
`x ^ m = (reducedTrace (-1) 0 (-1) x ^ (m - 1)) • x` for every integer `m ≥ 1`. -/
theorem pow_of_normSq_eq_zero {x : ℍ[R]} (hn : Quaternion.normSq x = 0) {m : ℕ} (hm : 1 ≤ m) :
    x ^ m = (QuaternionAlgebra.reducedTrace (-1 : R) 0 (-1) x ^ (m - 1) : R) • x := by
  have hsq : x ^ 2 = QuaternionAlgebra.reducedTrace (-1 : R) 0 (-1) x • x := by
    rw [← Quaternion.coe_mul_eq_smul, sq_eq_reducedTrace_mul_sub_normSq, hn, Quaternion.coe_zero,
      sub_zero]
  induction m with
  | zero => omega
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · rw [pow_succ, ih (Nat.one_le_iff_ne_zero.mpr hn0), smul_mul_assoc, ← sq, hsq, smul_smul,
        ← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn0), Nat.add_sub_cancel]

end CommRing

section Field

variable {K : Type*} [Field K]

/-- Over a field `K`, any non-scalar quaternion `x ∉ Set.range (algebraMap K ℍ[K])` is `K`-linearly
independent from `1`: `a • x + algebraMap K ℍ[K] b = 0` holds if and only if `a = 0` and `b = 0`. -/
theorem smul_add_algebraMap_eq_zero_iff_of_not_mem_range {x : ℍ[K]}
    (hx : x ∉ Set.range (algebraMap K ℍ[K])) {a b : K} :
    a • x + algebraMap K ℍ[K] b = 0 ↔ a = 0 ∧ b = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hb⟩ ↦ by simp [ha, hb]⟩
  by_cases ha : a = 0
  · rw [ha, zero_smul, zero_add] at h
    exact ⟨ha, Quaternion.algebraMap_injective (by simpa using h)⟩
  · exfalso
    have hx_eq : algebraMap K ℍ[K] (-(a⁻¹ * b)) = x := by
      rw [map_neg, map_mul, ← Algebra.smul_def]
      have h1 : a • x = -algebraMap K ℍ[K] b := eq_neg_of_add_eq_zero_left h
      have h2 := congrArg (fun q : ℍ[K] ↦ a⁻¹ • q) h1
      simpa [smul_smul, inv_mul_cancel₀ ha] using h2.symm
    exact hx ⟨-(a⁻¹ * b), hx_eq⟩

end Field

section ZModCount

/-- Number $\mathcal{I}_p(k)$ of `k`-potent elements in the quaternion algebra `ℍ[ZMod p]`. -/
noncomputable def kPotentCount (p k : ℕ) : ℕ :=
  Nat.card {x : ℍ[ZMod p] // IsKPotent k x}

/-- Definitional expansion of `Quaternion.kPotentCount`. -/
theorem kPotentCount_def (p k : ℕ) :
    kPotentCount p k = Nat.card {x : ℍ[ZMod p] // IsKPotent k x} := by
  rfl

/-- For nonzero `p`, `Quaternion.kPotentCount p k` equals the cardinality of the `Finset.univ`
filter of `k`-potent quaternions in `ℍ[ZMod p]`. -/
theorem kPotentCount_eq_card_filter (p k : ℕ) [NeZero p] :
    kPotentCount p k = (Finset.univ.filter fun x : ℍ[ZMod p] ↦ IsKPotent k x).card := by
  rw [kPotentCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]

end ZModCount

section ZModPrime

/-- Over `ZMod p` for an odd prime `p`, the quaternion algebra `ℍ[ZMod p]` splits as a `ZMod p`-
algebra isomorphic to `Matrix (Fin 2) (Fin 2) (ZMod p)`. -/
theorem nonempty_algEquiv_matrix_zmod (p : ℕ) [Fact p.Prime] (hp : Odd p) :
    Nonempty (ℍ[ZMod p] ≃ₐ[ZMod p] Matrix (Fin 2) (Fin 2) (ZMod p)) := by
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
    have hp2 : p = 2 := ((Nat.dvd_prime Nat.prime_two).mp hdvd).resolve_left
      (Fact.out : p.Prime).ne_one
    exact Nat.not_odd_iff_even.mpr (hp2 ▸ even_two) hp
  let _ : Invertible (2 : ZMod p) := invertibleOfNonzero h2_ne
  obtain ⟨a, b, hab⟩ :=
    ZMod.exists_sq_add_sq_eq_of_isUnit_prime_pow p 1 hp (r := -1) isUnit_one.neg
  let e : ZMod (p ^ 1) ≃+* ZMod p := ZMod.ringEquivCongr (pow_one p)
  have hsol : ∃ x y : ZMod p, (-1 : ZMod p) = x ^ 2 - (-1 : ZMod p) * y ^ 2 := by
    refine ⟨e a, e b, ?_⟩
    have he := congrArg e hab
    simp only [map_add, map_pow, map_neg, map_one] at he
    linear_combination -he
  exact (TauCeti.QuaternionAlgebra.nonempty_algEquiv_matrix_iff_exists_eq_sq_sub_mul_sq
    (-1 : (ZMod p)ˣ) (-1 : (ZMod p)ˣ)).mpr hsol

/-- Over `ZMod p` for any prime `p`, a quaternion `x : ℍ[ZMod p]` is nilpotent if and only if both
`Quaternion.normSq x = 0` and `QuaternionAlgebra.reducedTrace (-1) 0 (-1) x = 0`. -/
theorem isNilpotent_iff_normSq_and_reducedTrace {p : ℕ} [Fact p.Prime] {x : ℍ[ZMod p]} :
    IsNilpotent x ↔
      Quaternion.normSq x = 0 ∧ QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x = 0 := by
  refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun ⟨hnorm, htr⟩ ↦ ⟨2, ?_⟩⟩
  · have hnorm : Quaternion.normSq x = 0 := by
      have hpow : Quaternion.normSq x ^ n = 0 := by
        rw [← map_pow, hn, map_zero]
      exact eq_zero_of_pow_eq_zero hpow
    refine ⟨hnorm, ?_⟩
    rcases eq_or_ne x 0 with rfl | hx0
    · simp
    · have hpow1 : x ^ (n + 1) = 0 := by rw [pow_succ, hn, zero_mul]
      rw [pow_of_normSq_eq_zero hnorm (Nat.le_add_left 1 n), Nat.add_sub_cancel] at hpow1
      exact eq_zero_of_pow_eq_zero ((smul_eq_zero.mp hpow1).resolve_right hx0)
  · rw [sq_eq_reducedTrace_mul_sub_normSq, htr, hnorm, Quaternion.coe_zero, zero_mul, sub_self]

/-- Over `ZMod p` for any prime `p`, a quaternion `x : ℍ[ZMod p]` is nilpotent if and only if
`x ^ 2 = 0`. -/
theorem isNilpotent_iff_sq_eq_zero {p : ℕ} [Fact p.Prime] {x : ℍ[ZMod p]} :
    IsNilpotent x ↔ x ^ 2 = 0 := by
  refine ⟨fun hx ↦ ?_, fun h2 ↦ ⟨2, h2⟩⟩
  obtain ⟨hnorm, htr⟩ := isNilpotent_iff_normSq_and_reducedTrace.mp hx
  rw [sq_eq_reducedTrace_mul_sub_normSq, htr, hnorm, Quaternion.coe_zero, zero_mul, sub_self]

/-- Every nonzero nilpotent quaternion `x : ℍ[ZMod p]` over a prime field `ZMod p` has
`nilpotencyIndex x = 2`. -/
theorem nilpotencyIndex_eq_two_of_ne_zero {p : ℕ} [Fact p.Prime] {x : ℍ[ZMod p]}
    (hx : IsNilpotent x) (hx0 : x ≠ 0) : nilpotencyIndex x = 2 := by
  rw [nilpotencyIndex_eq_iff hx]
  refine ⟨isNilpotent_iff_sq_eq_zero.mp hx, fun m hm2 ↦ ?_⟩
  obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
  · simp
  · simpa using hx0

/-- Over `ZMod p` for a prime `p` and `k ≥ 3`, a quaternion `x : ℍ[ZMod p]` of vanishing norm
`Quaternion.normSq x = 0` is `k`-potent if and only if its reduced trace is a unit in `(ZMod p)ˣ`
of multiplicative order `k - 1`. -/
theorem isKPotent_of_normSq_eq_zero_iff {p k : ℕ} [Fact p.Prime] (hk : 3 ≤ k) {x : ℍ[ZMod p]}
    (hn : Quaternion.normSq x = 0) :
    IsKPotent k x ↔
      ∃ u : (ZMod p)ˣ,
        (u : ZMod p) = QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x ∧
          orderOf u = k - 1 := by
  set t : ZMod p := QuaternionAlgebra.reducedTrace (-1 : ZMod p) 0 (-1) x
  refine ⟨fun hx_kp ↦ ?_, fun ⟨u, hu, hord⟩ ↦ ?_⟩
  · have hx0 : x ≠ 0 := by
      rintro rfl
      exact hx_kp.pow_ne (by decide : 1 < 2) (by omega : 2 < k) (by simp)
    have htk : t ^ (k - 1) = 1 := by
      have hpow := hx_kp.pow_eq
      rw [pow_of_normSq_eq_zero hn (by omega : 1 ≤ k)] at hpow
      have hsub : (t ^ (k - 1) - 1) • x = 0 := by
        rw [sub_smul, one_smul, hpow, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hx0)
    have ht0 : t ≠ 0 := by
      intro ht0
      rw [ht0, zero_pow (by omega : k - 1 ≠ 0)] at htk
      exact zero_ne_one htk
    refine ⟨Units.mk0 t ht0, rfl, ?_⟩
    have ht_kp : IsKPotent k ((Units.mk0 t ht0 : (ZMod p)ˣ) : ZMod p) := by
      rw [Units.val_mk0, isKPotent_iff]
      refine ⟨by omega, ?_, fun m hm1 hmk hm_eq ↦ ?_⟩
      · conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), pow_succ, htk, one_mul]
      · have htm : t ^ (m - 1) = 1 := by
          apply mul_right_cancel₀ ht0
          rw [← pow_succ, Nat.sub_add_cancel hm1.le, one_mul]
          exact hm_eq
        have hxm : x ^ m = x := by
          rw [pow_of_normSq_eq_zero hn hm1.le, htm, one_smul]
        exact hx_kp.pow_ne hm1 hmk hxm
    exact (isKPotent_coe_unit_iff.mp ht_kp).2
  · have hx0 : x ≠ 0 := by
      rintro rfl
      have ht0 : t = 0 := by simp [t]
      exact u.ne_zero (hu.trans ht0)
    have ht_kp : IsKPotent k t := by
      rw [← hu]
      exact isKPotent_coe_unit_iff.mpr ⟨by omega, hord⟩
    rw [isKPotent_iff]
    refine ⟨by omega, ?_, fun m hm1 hmk hxm ↦ ?_⟩
    · have htk : t ^ (k - 1) = 1 := by
        rw [← hu, ← Units.val_pow_eq_pow_val, ← hord, pow_orderOf_eq_one, Units.val_one]
      rw [pow_of_normSq_eq_zero hn (by omega : 1 ≤ k), htk, one_smul]
    · rw [pow_of_normSq_eq_zero hn hm1.le] at hxm
      have hsub : (t ^ (m - 1) - 1) • x = 0 := by
        rw [sub_smul, one_smul, hxm, sub_self]
      have htm1 : t ^ (m - 1) = 1 := sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hx0)
      have htm : t ^ m = t := by
        conv_lhs => rw [← Nat.sub_add_cancel hm1.le, pow_succ, htm1, one_mul]
      exact ht_kp.pow_ne hm1 hmk htm

/-- Over `ZMod p` for a prime `p` and `k > 1`, a quaternion `x : ℍ[ZMod p]` of nonzero norm
`Quaternion.normSq x ≠ 0` is `k`-potent if and only if `x` is a unit in `(ℍ[ZMod p])ˣ` of
multiplicative order `k - 1`. -/
theorem isKPotent_of_normSq_ne_zero_iff {p k : ℕ} [Fact p.Prime] (hk : 1 < k) {x : ℍ[ZMod p]}
    (hn : Quaternion.normSq x ≠ 0) :
    IsKPotent k x ↔ ∃ u : (ℍ[ZMod p])ˣ, (u : ℍ[ZMod p]) = x ∧ orderOf u = k - 1 := by
  refine ⟨fun hx_kp ↦ ?_, fun ⟨u, hu, hord⟩ ↦ ?_⟩
  · have hunit : IsUnit x := by
      rw [QuaternionAlgebra.isUnit_iff_normForm_isUnit, ← Quaternion.normSq_eq_normForm]
      exact hn.isUnit
    obtain ⟨u, rfl⟩ := hunit
    exact ⟨u, rfl, (isKPotent_coe_unit_iff.mp hx_kp).2⟩
  · rw [← hu]
    exact isKPotent_coe_unit_iff.mpr ⟨hk, hord⟩

end ZModPrime

end Quaternion

end Papers.arxiv_2412_02652

end
