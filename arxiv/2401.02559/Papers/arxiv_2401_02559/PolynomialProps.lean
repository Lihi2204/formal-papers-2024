module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bilal Ahmad Rather, "A note on the
   Independent domination polynomial of zero divisor graph of rings", arXiv:2401.02559 (v1),
   https://arxiv.org/abs/2401.02559. Original paper copyright (c) 2024 Bilal Ahmad Rather,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.LogConcaveSeq
public import PaperLib.Combinatorics.MatroidHodge.LogConcave
public import PaperLib.Order.Monotone.UnimodalSequence
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unimodality, Log-Concavity, Newton's Inequalities, and Oscillations of Polynomials

This module formalizes under standard Lean axioms the polynomial coefficient properties and
real/complex-root criteria from Bilal Ahmad Rather, *"A note on the Independent domination
polynomial of zero divisor graph of rings"* (`arXiv:2401.02559v1`).

## Main declarations

- `Papers.«arxiv-2401.02559».polyCoeffSeq`, `Papers.«arxiv-2401.02559».IsUnimodalPoly`:
  finite coefficient tuple `(p.coeff 0, ..., p.coeff p.natDegree)` and polynomial unimodality,
  mode characterization `isUnimodalPoly_iff_exists_mode`, degree-extension invariance
  `isUnimodalPoly_iff_isUnimodalFin_of_natDegree_le`, and strictly monotone map transfer.
- `Papers.«arxiv-2401.02559».IsLogConcavePoly`: polynomial log-concavity, index-interval
  characterization `isLogConcavePoly_iff_forall_Icc`, equivalence with infinite-sequence
  log-concavity `isLogConcavePoly_iff_isLogConcaveSeq`, and degree-extension invariance
  `isLogConcavePoly_iff_isLogConcaveFin_of_natDegree_le`.
- `Papers.«arxiv-2401.02559».HasNoInternalZerosPoly`: absence of internal zeros in the
  coefficient sequence and Stanley's unimodality theorem
  (`IsLogConcavePoly.isUnimodalPoly_of_hasNoInternalZeros`,
  `IsLogConcavePoly.isUnimodalPoly_of_pos`).
- `Papers.«arxiv-2401.02559».SatisfiesNewtonIneq`: Newton's inequalities via ultra-log-concavity
  of order `p.natDegree`, cleared-denominator and rational/real division characterizations
  (`satisfiesNewtonIneq_iff_cleared`, `satisfiesNewtonIneq_iff_real`), implication to
  log-concavity (`SatisfiesNewtonIneq.isLogConcavePoly`), the real-rootedness theorem
  `all_roots_real_imp_newton_and_unimodal`, and complex-root obstruction criteria
  (`exists_complex_root_of_not_hasNoInternalZerosPoly`, `exists_complex_root_of_internal_zero`,
  `exists_complex_root_of_isLogConcavePoly_of_not_isUnimodalPoly`).
- `Papers.«arxiv-2401.02559».polyOscillations`: number $\eta(p(x))$ of strict direction changes
  in the coefficient sequence, unimodality bound `polyOscillations_le_one_of_isUnimodalPoly`,
  alternating-extremum lower bounds, and the concrete degree-4 and degree-5 examples from the
  introduction.
- Sparse-polynomial criteria for zero-divisor graph polynomials:
  `not_isUnimodalPoly_of_internal_zero`, `isLogConcavePoly_of_nonneg_of_no_gap_two`,
  `isLogConcavePoly_of_support_diff_ne_two`, `not_isLogConcavePoly_of_gap_two`, monomial
  lemmas (`isUnimodalPoly_C_mul_X_pow`, `isLogConcavePoly_C_mul_X_pow`), and two-term
  characterizations (`isUnimodalPoly_X_pow_add_X_pow_iff`, `isLogConcavePoly_X_pow_add_X_pow_iff`).

## Source correspondence

- `arXiv:2401.02559v1`, Section 1 (line 76): unimodal polynomial and mode definition
  (`polyCoeffSeq`, `IsUnimodalPoly`, `isUnimodalPoly_iff_exists_mode`,
  `isUnimodalPoly_iff_isUnimodalFin_of_natDegree_le`).
- `arXiv:2401.02559v1`, Section 1, eq. (1.1) (lines 77–80): log-concave polynomial definition
  (`IsLogConcavePoly`, `isLogConcavePoly_iff_forall_Icc`, `isLogConcavePoly_iff_isLogConcaveSeq`).
- `arXiv:2401.02559v1`, Section 1, eq. (1.2) & Stanley's theorem (lines 83–88), and Section 2,
  Note 1 (lines 151–160): Newton's inequalities, real-rootedness theorem, internal-zero
  unimodality theorem, and complex-root obstructions (`SatisfiesNewtonIneq`,
  `satisfiesNewtonIneq_iff_real`, `SatisfiesNewtonIneq.isLogConcavePoly`,
  `IsLogConcavePoly.isUnimodalPoly_of_hasNoInternalZeros`,
  `all_roots_real_imp_newton_and_unimodal`,
  `exists_complex_root_of_not_hasNoInternalZerosPoly`).
- `arXiv:2401.02559v1`, Section 1 (lines 91–92): coefficient oscillations $\eta(p(x))$ and
  concrete polynomial examples (`polyOscillations`, `polyOscillations_le_one_of_isUnimodalPoly`,
  `isUnimodalPoly_example_one`, `polyOscillations_example_one`, `polyOscillations_example_two`,
  `not_isUnimodalPoly_example_two`, `polyOscillations_example_three`,
  `not_isUnimodalPoly_example_three`).
- `arXiv:2401.02559v1`, Section 2 (lines 165–312): general sparse-support log-concavity,
  internal-zero non-unimodality, monomial, and two-term characterizations used across
  $\Gamma(\mathbb{Z}_n)$.
-/

@[expose] public section

namespace Papers.arxiv_2401_02559

open Polynomial

/-! ### 1. Coefficient Tuple and Unimodality of Polynomials -/

/-- The finite coefficient sequence $(a_0, a_1, \dots, a_d)$ of a polynomial $p \in R[X]$ up to
its natural degree $d = \mathrm{natDegree}(p)$. -/
noncomputable def polyCoeffSeq {R : Type*} [Semiring R] (p : Polynomial R) :
    Fin (p.natDegree + 1) → R :=
  fun i ↦ p.coeff i

/-- Definitional equation for `polyCoeffSeq`. -/
lemma polyCoeffSeq_def {R : Type*} [Semiring R] (p : Polynomial R) :
    polyCoeffSeq p = fun (i : Fin (p.natDegree + 1)) ↦ p.coeff i :=
  rfl

/-- Evaluating `polyCoeffSeq p` at index $i$ yields `p.coeff i`. -/
@[simp, grind =]
lemma polyCoeffSeq_apply {R : Type*} [Semiring R] (p : Polynomial R)
    (i : Fin (p.natDegree + 1)) :
    polyCoeffSeq p i = p.coeff i :=
  rfl

/-- A polynomial $p \in R[X]$ is unimodal if its coefficient sequence
$(a_0, a_1, \dots, a_{\mathrm{natDegree}(p)})$ is unimodal. -/
def IsUnimodalPoly {R : Type*} [Semiring R] [Preorder R] (p : Polynomial R) : Prop :=
  IsUnimodalFin (polyCoeffSeq p)

/-- Definitional equation for `IsUnimodalPoly`. -/
lemma isUnimodalPoly_def {R : Type*} [Semiring R] [Preorder R] (p : Polynomial R) :
    IsUnimodalPoly p = IsUnimodalFin (polyCoeffSeq p) :=
  rfl

/-- Unfolding characterization of `IsUnimodalPoly`. -/
@[simp, grind =]
lemma isUnimodalPoly_iff {R : Type*} [Semiring R] [Preorder R] {p : Polynomial R} :
    IsUnimodalPoly p ↔ IsUnimodalFin (polyCoeffSeq p) :=
  Iff.rfl

/-- Explicit mode characterization of polynomial unimodality: there exists an integer mode
$m \le \mathrm{natDegree}(p)$ such that
$a_0 \le \dots \le a_m \ge \dots \ge a_{\mathrm{natDegree}(p)}$. -/
theorem isUnimodalPoly_iff_exists_mode {R : Type*} [Semiring R] [Preorder R]
    {p : Polynomial R} :
    IsUnimodalPoly p ↔
      ∃ m ≤ p.natDegree,
        (∀ i j, i ≤ j → j ≤ m → p.coeff i ≤ p.coeff j) ∧
        (∀ i j, m ≤ i → i ≤ j → j ≤ p.natDegree → p.coeff j ≤ p.coeff i) := by
  rw [isUnimodalPoly_iff, isUnimodalFin_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k.1, Nat.lt_succ_iff.mp k.2, ?_, ?_⟩,
    fun ⟨m, hm, hleft, hright⟩ ↦ ⟨⟨m, Nat.lt_succ_of_le hm⟩, ?_⟩⟩
  · intro i j hij hjm
    have hj_lt : j < p.natDegree + 1 := Nat.lt_succ_of_le (hjm.trans (Nat.lt_succ_iff.mp k.2))
    exact hk.mono_left (i := ⟨i, Nat.lt_of_le_of_lt hij hj_lt⟩) (j := ⟨j, hj_lt⟩)
      (Fin.mk_le_mk.mpr hij) (Fin.mk_le_mk.mpr hjm)
  · intro i j hmi hij hjd
    have hj_lt : j < p.natDegree + 1 := Nat.lt_succ_of_le hjd
    exact hk.anti_right (i := ⟨i, Nat.lt_of_le_of_lt hij hj_lt⟩) (j := ⟨j, hj_lt⟩)
      (Fin.mk_le_mk.mpr hmi) (Fin.mk_le_mk.mpr hij)
  · rw [isModeOfFin_iff]
    exact ⟨fun i j hij hjk ↦ hleft i.1 j.1 hij hjk,
      fun i j hki hij ↦ hright i.1 j.1 hki hij (Nat.lt_succ_iff.mp j.2)⟩

/-- For a polynomial with nonnegative coefficients, unimodality up to $\mathrm{natDegree}(p)$ is
equivalent to unimodality on $\mathrm{Fin}\, (b + 1)$ for any $b \ge \mathrm{natDegree}(p)$. -/
theorem isUnimodalPoly_iff_isUnimodalFin_of_natDegree_le {R : Type*} [Semiring R] [Preorder R]
    {p : Polynomial R} {b : ℕ} (hb : p.natDegree ≤ b) (hp0 : ∀ k, 0 ≤ p.coeff k) :
    IsUnimodalPoly p ↔ IsUnimodalFin (fun i : Fin (b + 1) ↦ p.coeff i) := by
  rw [isUnimodalPoly_iff_exists_mode, isUnimodalFin_iff]
  refine ⟨fun ⟨m, hm, hleft, hright⟩ ↦ ⟨⟨m, Nat.lt_succ_of_le (hm.trans hb)⟩, ?_⟩,
    fun ⟨k, hk⟩ ↦ ?_⟩
  · rw [isModeOfFin_iff]
    refine ⟨fun i j hij hjm ↦ hleft i.1 j.1 hij hjm, fun i j hmi hij ↦ ?_⟩
    by_cases hjd : j.1 ≤ p.natDegree
    · exact hright i.1 j.1 hmi hij hjd
    · rw [p.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hjd)]
      exact hp0 i.1
  · rw [isModeOfFin_iff] at hk
    by_cases hkd : k.1 ≤ p.natDegree
    · refine ⟨k.1, hkd, fun i j hij hjk ↦ ?_, fun i j hki hij hjd ↦ ?_⟩
      · exact hk.1 ⟨i, by omega⟩ ⟨j, by omega⟩ (Fin.mk_le_mk.mpr hij) (Fin.mk_le_mk.mpr hjk)
      · exact hk.2 ⟨i, by omega⟩ ⟨j, by omega⟩ (Fin.mk_le_mk.mpr hki) (Fin.mk_le_mk.mpr hij)
    · refine ⟨0, Nat.zero_le _, fun i j hij hjk ↦ ?_, fun i j _ _ hjd ↦ ?_⟩
      · obtain rfl : j = 0 := by omega
        obtain rfl : i = 0 := by omega
        exact le_rfl
      · have hj_le_k : p.coeff j ≤ p.coeff k.1 :=
          hk.1 ⟨j, by omega⟩ k (Fin.mk_le_mk.mpr (by omega)) le_rfl
        rw [p.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hkd)] at hj_le_k
        exact hj_le_k.trans (hp0 i)

/-- The zero polynomial is unimodal. -/
theorem isUnimodalPoly_zero {R : Type*} [Semiring R] [Preorder R] :
    IsUnimodalPoly (0 : Polynomial R) := by
  rw [isUnimodalPoly_iff_exists_mode]
  exact ⟨0, Nat.zero_le _, fun _ _ _ _ ↦ by simp, fun _ _ _ _ _ ↦ by simp⟩

/-- Any constant polynomial $C(c)$ is unimodal. -/
theorem isUnimodalPoly_C {R : Type*} [Semiring R] [Preorder R] (c : R) :
    IsUnimodalPoly (C c) := by
  rw [isUnimodalPoly_iff_exists_mode]
  refine ⟨0, Nat.zero_le _, fun i j hij hjm ↦ ?_, fun i j _ hij hjd ↦ ?_⟩
  · obtain rfl : j = 0 := by omega
    obtain rfl : i = 0 := by omega
    exact le_rfl
  · rw [natDegree_C] at hjd
    obtain rfl : j = 0 := by omega
    obtain rfl : i = 0 := by omega
    exact le_rfl

/-- Mapping a polynomial along a strictly monotone ring homomorphism preserves and reflects
`IsUnimodalPoly`. -/
theorem isUnimodalPoly_map_iff {R S : Type*} [Semiring R] [LinearOrder R] [Semiring S]
    [Preorder S] (f : R →+* S) (hf : StrictMono f) (p : Polynomial R) :
    IsUnimodalPoly (p.map f) ↔ IsUnimodalPoly p := by
  rw [isUnimodalPoly_iff_exists_mode, isUnimodalPoly_iff_exists_mode,
    p.natDegree_map_eq_of_injective hf.injective]
  simp only [coeff_map, hf.le_iff_le]

/-! ### 2. Log-Concavity of Polynomials -/

/-- A polynomial $p \in R[X]$ is log-concave if its finite coefficient sequence
$(a_0, a_1, \dots, a_{\mathrm{natDegree}(p)})$ satisfies $a_{j - 1} a_{j + 1} \le a_j^2$. -/
def IsLogConcavePoly {R : Type*} [CommSemiring R] [Preorder R] (p : Polynomial R) : Prop :=
  IsLogConcaveFin (polyCoeffSeq p)

/-- Definitional equation for `IsLogConcavePoly`. -/
lemma isLogConcavePoly_def {R : Type*} [CommSemiring R] [Preorder R] (p : Polynomial R) :
    IsLogConcavePoly p = IsLogConcaveFin (polyCoeffSeq p) :=
  rfl

/-- Unfolding characterization of `IsLogConcavePoly`. -/
@[simp, grind =]
lemma isLogConcavePoly_iff {R : Type*} [CommSemiring R] [Preorder R] {p : Polynomial R} :
    IsLogConcavePoly p ↔ IsLogConcaveFin (polyCoeffSeq p) :=
  Iff.rfl

/-- Shifted-index characterization of `IsLogConcavePoly`: $a_k a_{k + 2} \le a_{k + 1}^2$ for all
$k + 2 \le \mathrm{natDegree}(p)$. -/
theorem isLogConcavePoly_iff_forall_le {R : Type*} [CommSemiring R] [Preorder R]
    {p : Polynomial R} :
    IsLogConcavePoly p ↔
      ∀ k : ℕ, k + 2 ≤ p.natDegree → p.coeff k * p.coeff (k + 2) ≤ p.coeff (k + 1) ^ 2 := by
  rw [isLogConcavePoly_iff, isLogConcaveFin_iff]
  exact ⟨fun h k hk ↦ h k (Nat.lt_succ_of_le hk),
    fun h k hk ↦ h k (Nat.lt_succ_iff.mp hk)⟩

/-- Interval characterization of `IsLogConcavePoly`: $a_{j - 1} a_{j + 1} \le a_j^2$ for all
$1 \le j$ with $j + 1 \le \mathrm{natDegree}(p)$. -/
theorem isLogConcavePoly_iff_forall_Icc {R : Type*} [CommSemiring R] [Preorder R]
    {p : Polynomial R} :
    IsLogConcavePoly p ↔
      ∀ j : ℕ, 1 ≤ j → j + 1 ≤ p.natDegree →
        p.coeff (j - 1) * p.coeff (j + 1) ≤ p.coeff j ^ 2 := by
  rw [isLogConcavePoly_iff_forall_le]
  refine ⟨fun h j hj1 hj2 ↦ ?_, fun h k hk ↦ ?_⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj1
    simpa only [Nat.add_sub_cancel] using h k (by omega)
  · simpa only [Nat.add_sub_cancel] using h (k + 1) (by omega) (by omega)

/-- Every polynomial of natural degree at most $1$ is vacuously log-concave. -/
theorem isLogConcavePoly_of_natDegree_le_one {R : Type*} [CommSemiring R] [Preorder R]
    {p : Polynomial R} (hp : p.natDegree ≤ 1) :
    IsLogConcavePoly p :=
  isLogConcaveFin_of_le_two (by omega) (polyCoeffSeq p)

/-- The zero polynomial is log-concave. -/
theorem isLogConcavePoly_zero {R : Type*} [CommSemiring R] [Preorder R] :
    IsLogConcavePoly (0 : Polynomial R) :=
  isLogConcavePoly_of_natDegree_le_one (by simp)

/-- Any constant polynomial $C(c)$ is log-concave. -/
theorem isLogConcavePoly_C {R : Type*} [CommSemiring R] [Preorder R] (c : R) :
    IsLogConcavePoly (C c) :=
  isLogConcavePoly_of_natDegree_le_one (by simp)

/-- Mapping a polynomial along a strictly monotone ring homomorphism preserves and reflects
`IsLogConcavePoly`. -/
theorem isLogConcavePoly_map_iff {R S : Type*} [CommSemiring R] [LinearOrder R]
    [CommSemiring S] [Preorder S] (f : R →+* S) (hf : StrictMono f) (p : Polynomial R) :
    IsLogConcavePoly (p.map f) ↔ IsLogConcavePoly p := by
  rw [isLogConcavePoly_iff_forall_le, isLogConcavePoly_iff_forall_le,
    p.natDegree_map_eq_of_injective hf.injective]
  simp only [coeff_map, ← map_mul, ← map_pow, hf.le_iff_le]

/-- Over a linearly ordered integral domain, polynomial log-concavity up to $\mathrm{natDegree}(p)$
is equivalent to global log-concavity `IsLogConcaveSeq p.coeff` on $\mathbb{N}$. -/
theorem isLogConcavePoly_iff_isLogConcaveSeq {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {p : Polynomial R} :
    IsLogConcavePoly p ↔ IsLogConcaveSeq p.coeff := by
  rw [isLogConcavePoly_iff_forall_le, isLogConcaveSeq_iff_succ]
  refine ⟨fun h k ↦ ?_, fun h k _ ↦ h k⟩
  by_cases hk : k + 2 ≤ p.natDegree
  · exact h k hk
  · have hc0 : p.coeff (k + 2) = 0 := p.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hc0, mul_zero]
    exact sq_nonneg _

/-- Over a linearly ordered integral domain, polynomial log-concavity is invariant under
extending the index range to $\mathrm{Fin}\, (b + 1)$ for any $b \ge \mathrm{natDegree}(p)$. -/
theorem isLogConcavePoly_iff_isLogConcaveFin_of_natDegree_le {R : Type*} [CommRing R]
    [LinearOrder R] [IsStrictOrderedRing R] {p : Polynomial R} {b : ℕ}
    (hb : p.natDegree ≤ b) :
    IsLogConcavePoly p ↔ IsLogConcaveFin (fun i : Fin (b + 1) ↦ p.coeff i) := by
  refine ⟨fun hp ↦ (isLogConcavePoly_iff_isLogConcaveSeq.mp hp).isLogConcaveFin (b + 1),
    fun h ↦ isLogConcavePoly_iff_forall_le.mpr fun k hk ↦ ?_⟩
  rw [isLogConcaveFin_iff] at h
  exact h k (by omega)

/-! ### 3. Absence of Internal Zeros and Stanley's Unimodality Theorem -/

/-- A polynomial $p \in R[X]$ has no internal zeros if its coefficient sequence
$(a_0, a_1, \dots, a_{\mathrm{natDegree}(p)})$ has no internal zeros. -/
def HasNoInternalZerosPoly {R : Type*} [Semiring R] [Preorder R] (p : Polynomial R) : Prop :=
  HasNoInternalZerosFin (polyCoeffSeq p)

/-- Definitional equation for `HasNoInternalZerosPoly`. -/
lemma hasNoInternalZerosPoly_def {R : Type*} [Semiring R] [Preorder R] (p : Polynomial R) :
    HasNoInternalZerosPoly p = HasNoInternalZerosFin (polyCoeffSeq p) :=
  rfl

/-- Unfolding characterization of `HasNoInternalZerosPoly`. -/
@[simp, grind =]
lemma hasNoInternalZerosPoly_iff {R : Type*} [Semiring R] [Preorder R] {p : Polynomial R} :
    HasNoInternalZerosPoly p ↔ HasNoInternalZerosFin (polyCoeffSeq p) :=
  Iff.rfl

/-- Natural-number index characterization of `HasNoInternalZerosPoly`: whenever $i \le j \le k$
satisfy $0 < a_i$ and $0 < a_k$, one also has $0 < a_j$. -/
theorem hasNoInternalZerosPoly_iff_forall_nat {R : Type*} [Semiring R] [Preorder R]
    {p : Polynomial R} :
    HasNoInternalZerosPoly p ↔
      ∀ ⦃i j k : ℕ⦄, i ≤ j → j ≤ k → 0 < p.coeff i → 0 < p.coeff k → 0 < p.coeff j := by
  rw [hasNoInternalZerosPoly_iff, hasNoInternalZerosFin_iff]
  refine ⟨fun h i j k hij hjk hi hk ↦ ?_, fun h i j k hij hjk hi hk ↦ h hij hjk hi hk⟩
  have hkd : k ≤ p.natDegree := p.le_natDegree_of_ne_zero (ne_of_gt hk)
  exact h (i := ⟨i, by omega⟩) (j := ⟨j, by omega⟩) (k := ⟨k, by omega⟩)
    (Fin.mk_le_mk.mpr hij) (Fin.mk_le_mk.mpr hjk) hi hk

/-- Absence of internal zeros is invariant under extending the index range to
$\mathrm{Fin}\, (b + 1)$ for any $b \ge \mathrm{natDegree}(p)$. -/
theorem hasNoInternalZerosPoly_iff_hasNoInternalZerosFin_of_natDegree_le {R : Type*}
    [Semiring R] [Preorder R] {p : Polynomial R} {b : ℕ} (hb : p.natDegree ≤ b) :
    HasNoInternalZerosPoly p ↔ HasNoInternalZerosFin (fun i : Fin (b + 1) ↦ p.coeff i) := by
  rw [hasNoInternalZerosPoly_iff_forall_nat, hasNoInternalZerosFin_iff]
  refine ⟨fun h i j k hij hjk hi hk ↦ h hij hjk hi hk, fun h i j k hij hjk hi hk ↦ ?_⟩
  have hkd : k ≤ b := (p.le_natDegree_of_ne_zero (ne_of_gt hk)).trans hb
  exact h (i := ⟨i, by omega⟩) (j := ⟨j, by omega⟩) (k := ⟨k, by omega⟩)
    (Fin.mk_le_mk.mpr hij) (Fin.mk_le_mk.mpr hjk) hi hk

/-- For a polynomial with nonnegative coefficients over a linearly ordered semiring, absence of
internal zeros means that whenever $a_j = 0$ ($j \le \mathrm{natDegree}(p)$), either all
preceding coefficients $a_0, \dots, a_{j - 1}$ vanish or all succeeding coefficients
$a_{j + 1}, \dots, a_{\mathrm{natDegree}(p)}$ vanish. -/
theorem hasNoInternalZerosPoly_iff_prefix_or_suffix_zero {R : Type*} [Semiring R]
    [LinearOrder R] {p : Polynomial R} (hp0 : ∀ n, 0 ≤ p.coeff n) :
    HasNoInternalZerosPoly p ↔
      ∀ j ≤ p.natDegree, p.coeff j = 0 →
        (∀ i < j, p.coeff i = 0) ∨ (∀ k, j < k → k ≤ p.natDegree → p.coeff k = 0) := by
  rw [hasNoInternalZerosPoly_iff_forall_nat]
  refine ⟨fun h j _ hj0 ↦ ?_, fun h i j k hij hjk hi hk ↦ ?_⟩
  · by_contra! hnot
    obtain ⟨⟨i, hij, hi_ne⟩, ⟨k, hjk, _, hk_ne⟩⟩ := hnot
    exact (ne_of_gt (h hij.le hjk.le (lt_of_le_of_ne (hp0 i) (Ne.symm hi_ne))
      (lt_of_le_of_ne (hp0 k) (Ne.symm hk_ne)))) hj0
  · by_contra hnot
    have hj0 : p.coeff j = 0 := le_antisymm (not_lt.mp hnot) (hp0 j)
    have hkd : k ≤ p.natDegree := p.le_natDegree_of_ne_zero (ne_of_gt hk)
    have hij_lt : i < j := lt_of_le_of_ne hij fun heq ↦ ne_of_gt hi (heq ▸ hj0)
    have hjk_lt : j < k := lt_of_le_of_ne hjk fun heq ↦ ne_of_gt hk (heq ▸ hj0)
    rcases h j (hjk.trans hkd) hj0 with hleft | hright
    · exact ne_of_gt hi (hleft i hij_lt)
    · exact ne_of_gt hk (hright k hjk_lt hkd)

/-- Mapping a polynomial along a strictly monotone ring homomorphism preserves and reflects
`HasNoInternalZerosPoly`. -/
theorem hasNoInternalZerosPoly_map_iff {R S : Type*} [Semiring R] [LinearOrder R]
    [Semiring S] [Preorder S] (f : R →+* S) (hf : StrictMono f) (p : Polynomial R) :
    HasNoInternalZerosPoly (p.map f) ↔ HasNoInternalZerosPoly p := by
  rw [hasNoInternalZerosPoly_iff_forall_nat, hasNoInternalZerosPoly_iff_forall_nat]
  have hf0 : ∀ x : R, 0 < f x ↔ 0 < x := fun x ↦ by
    simpa only [map_zero] using hf.lt_iff_lt (a := 0) (b := x)
  simp only [coeff_map, hf0]

/-- Every polynomial whose coefficients up to `p.natDegree` are strictly positive has no
internal zeros. -/
theorem hasNoInternalZerosPoly_of_pos {R : Type*} [Semiring R] [Preorder R] {p : Polynomial R}
    (hpos : ∀ k ≤ p.natDegree, 0 < p.coeff k) :
    HasNoInternalZerosPoly p :=
  hasNoInternalZerosFin_of_pos fun i ↦ hpos i.1 (Nat.lt_succ_iff.mp i.2)

/-- The zero polynomial has no internal zeros. -/
theorem hasNoInternalZerosPoly_zero {R : Type*} [Semiring R] [Preorder R] :
    HasNoInternalZerosPoly (0 : Polynomial R) := by
  rw [hasNoInternalZerosPoly_iff_forall_nat]
  intro _ _ _ _ _ hi _
  simp at hi

/-- Any constant polynomial $C(c)$ has no internal zeros. -/
theorem hasNoInternalZerosPoly_C {R : Type*} [Semiring R] [Preorder R] (c : R) :
    HasNoInternalZerosPoly (C c) := by
  rw [hasNoInternalZerosPoly_iff, hasNoInternalZerosFin_iff]
  intro i j _ _ _ hi _
  have hdeg : (C c).natDegree = 0 := natDegree_C c
  obtain rfl : i = j := Fin.ext (by have := i.2; have := j.2; omega)
  exact hi

/-- **Stanley's Theorem for Polynomials**: every polynomial over a linearly ordered integral
domain with nonnegative coefficients, no internal zeros, and log-concave coefficients is
unimodal. -/
theorem IsLogConcavePoly.isUnimodalPoly_of_hasNoInternalZeros {R : Type*} [CommRing R]
    [LinearOrder R] [IsStrictOrderedRing R] {p : Polynomial R}
    (hlc : IsLogConcavePoly p) (hp0 : ∀ k, 0 ≤ p.coeff k)
    (hnoz : HasNoInternalZerosPoly p) :
    IsUnimodalPoly p :=
  IsLogConcaveFin.isUnimodalFin (Nat.succ_pos p.natDegree) (fun i ↦ hp0 i.1) hnoz hlc

/-- Every log-concave polynomial over a linearly ordered integral domain whose coefficients
$a_0, \dots, a_{\mathrm{natDegree}(p)}$ are strictly positive is unimodal. -/
theorem IsLogConcavePoly.isUnimodalPoly_of_pos {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {p : Polynomial R}
    (hlc : IsLogConcavePoly p) (hpos : ∀ k ≤ p.natDegree, 0 < p.coeff k) :
    IsUnimodalPoly p :=
  IsLogConcaveFin.isUnimodalFin (Nat.succ_pos p.natDegree)
    (fun i ↦ (hpos i.1 (Nat.lt_succ_iff.mp i.2)).le)
    (hasNoInternalZerosPoly_of_pos hpos) hlc

/-! ### 4. Newton's Inequalities, Real-Rootedness, and Complex-Root Obstructions -/

/-- A polynomial $p \in R[X]$ satisfies Newton's inequalities (ultra-log-concavity of order
$d = \mathrm{natDegree}(p)$) if $\binom{d}{k + 1}^2 a_k a_{k + 2} \le \binom{d}{k}\binom{d}{k + 2}
a_{k + 1}^2$ for all $k + 2 \le d$. -/
def SatisfiesNewtonIneq {R : Type*} [CommSemiring R] [Preorder R] (p : Polynomial R) : Prop :=
  IsUltraLogConcaveFin (polyCoeffSeq p)

/-- Definitional equation for `SatisfiesNewtonIneq`. -/
lemma satisfiesNewtonIneq_def {R : Type*} [CommSemiring R] [Preorder R] (p : Polynomial R) :
    SatisfiesNewtonIneq p = IsUltraLogConcaveFin (polyCoeffSeq p) :=
  rfl

/-- Unfolding characterization of `SatisfiesNewtonIneq`. -/
@[simp, grind =]
lemma satisfiesNewtonIneq_iff {R : Type*} [CommSemiring R] [Preorder R] {p : Polynomial R} :
    SatisfiesNewtonIneq p ↔ IsUltraLogConcaveFin (polyCoeffSeq p) :=
  Iff.rfl

/-- Every polynomial of natural degree at most $1$ vacuously satisfies Newton's inequalities. -/
theorem satisfiesNewtonIneq_of_natDegree_le_one {R : Type*} [CommSemiring R] [Preorder R]
    {p : Polynomial R} (hp : p.natDegree ≤ 1) :
    SatisfiesNewtonIneq p :=
  isUltraLogConcaveFin_of_le_one hp (polyCoeffSeq p)

/-- The zero polynomial satisfies Newton's inequalities. -/
theorem satisfiesNewtonIneq_zero {R : Type*} [CommSemiring R] [Preorder R] :
    SatisfiesNewtonIneq (0 : Polynomial R) :=
  satisfiesNewtonIneq_of_natDegree_le_one (by simp)

/-- Any constant polynomial $C(c)$ satisfies Newton's inequalities. -/
theorem satisfiesNewtonIneq_C {R : Type*} [CommSemiring R] [Preorder R] (c : R) :
    SatisfiesNewtonIneq (C c) :=
  satisfiesNewtonIneq_of_natDegree_le_one (by simp)

/-- Mapping a polynomial along a strictly monotone ring homomorphism preserves and reflects
`SatisfiesNewtonIneq`. -/
theorem satisfiesNewtonIneq_map_iff {R S : Type*} [CommSemiring R] [LinearOrder R]
    [CommSemiring S] [Preorder S] (f : R →+* S) (hf : StrictMono f) (p : Polynomial R) :
    SatisfiesNewtonIneq (p.map f) ↔ SatisfiesNewtonIneq p := by
  have hd : (p.map f).natDegree = p.natDegree := p.natDegree_map_eq_of_injective hf.injective
  rw [satisfiesNewtonIneq_iff, satisfiesNewtonIneq_iff, isUltraLogConcaveFin_iff,
    isUltraLogConcaveFin_iff]
  simp only [polyCoeffSeq_apply, hd, coeff_map]
  have hcast : ∀ n : ℕ, (n : S) = f (n : R) := fun n ↦ (map_natCast f n).symm
  simp only [hcast, ← map_pow, ← map_mul, hf.le_iff_le]

/-- Cleared-denominator characterization of Newton's inequalities over a linearly ordered
integral domain: $(i + 1)(b - i + 1) a_{i - 1} a_{i + 1} \le i(b - i) a_i^2$ for all
$1 \le i$ with $i + 1 \le b = \mathrm{natDegree}(p)$. -/
theorem satisfiesNewtonIneq_iff_cleared {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {p : Polynomial R} :
    SatisfiesNewtonIneq p ↔
      ∀ i : ℕ, 1 ≤ i → i + 1 ≤ p.natDegree →
        ((i + 1 : R) * (p.natDegree - i + 1 : ℕ)) * (p.coeff (i - 1) * p.coeff (i + 1)) ≤
          ((i : R) * (p.natDegree - i : ℕ)) * (p.coeff i ^ 2) := by
  rw [satisfiesNewtonIneq_iff, isUltraLogConcaveFin_iff_cleared]
  simp only [polyCoeffSeq_apply]
  refine ⟨fun h i hi1 hi2 ↦ ?_, fun h k hk ↦ ?_⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi1
    have hstep := h k (by omega)
    have hc1 : (k + 2 : R) = ((k + 1 : ℕ) + 1 : R) := by push_cast; ring
    have hc2 : (k + 1 : R) = ((k + 1 : ℕ) : R) := by push_cast; ring
    rw [hc1, hc2, show p.natDegree - k = p.natDegree - (k + 1) + 1 by omega,
      show p.natDegree - (k + 1) + 1 - 1 = p.natDegree - (k + 1) by omega] at hstep
    simpa only [Nat.add_sub_cancel] using hstep
  · have hstep := h (k + 1) (by omega) (by omega)
    have hc1 : (((k + 1 : ℕ) : R) + 1) = (k + 2 : R) := by push_cast; ring
    have hc2 : (((k + 1 : ℕ) : R)) = (k + 1 : R) := by push_cast; ring
    rw [hc1, hc2, show p.natDegree - (k + 1) + 1 = p.natDegree - k by omega,
      show p.natDegree - (k + 1) = p.natDegree - k - 1 by omega] at hstep
    simpa only [Nat.add_sub_cancel] using hstep

/-- Over any linearly ordered field $F$, `SatisfiesNewtonIneq p` is equivalent to the fractional
Newton inequality $a_{i - 1} a_{i + 1} (1 + 1 / i)(1 + 1 / (b - i)) \le a_i^2$ for all
$1 \le i$ with $i + 1 \le b = \mathrm{natDegree}(p)$. -/
theorem satisfiesNewtonIneq_field_iff {F : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {p : Polynomial F} :
    SatisfiesNewtonIneq p ↔
      ∀ i : ℕ, 1 ≤ i → i + 1 ≤ p.natDegree →
        p.coeff (i - 1) * p.coeff (i + 1) *
          (1 + 1 / (i : F)) * (1 + 1 / ((p.natDegree - i : ℕ) : F)) ≤
          p.coeff i ^ 2 := by
  rw [satisfiesNewtonIneq_iff_cleared]
  refine forall_congr' fun i ↦ imp_congr_right fun hi1 ↦ imp_congr_right fun hi2 ↦ ?_
  set d := p.natDegree - i
  have hi_pos : (0 : F) < (i : F) := by exact_mod_cast (by omega : 0 < i)
  have hd_pos : (0 : F) < (d : F) := by exact_mod_cast (by omega : 0 < d)
  have hprod_pos : (0 : F) < (i : F) * (d : F) := mul_pos hi_pos hd_pos
  have hi_eq : (i : F) * (1 + 1 / (i : F)) = (i + 1 : F) := by
    rw [mul_add, mul_one, mul_one_div_cancel hi_pos.ne']
  have hd_eq : (d : F) * (1 + 1 / (d : F)) = ((d + 1 : ℕ) : F) := by
    rw [mul_add, mul_one, mul_one_div_cancel hd_pos.ne', Nat.cast_add, Nat.cast_one]
  have hlhs : ((i : F) * (d : F)) * (p.coeff (i - 1) * p.coeff (i + 1) *
      (1 + 1 / (i : F)) * (1 + 1 / (d : F))) =
      ((i + 1 : F) * ((d + 1 : ℕ) : F)) * (p.coeff (i - 1) * p.coeff (i + 1)) := by
    calc ((i : F) * (d : F)) * (p.coeff (i - 1) * p.coeff (i + 1) *
            (1 + 1 / (i : F)) * (1 + 1 / (d : F)))
        = ((i : F) * (1 + 1 / (i : F))) * ((d : F) * (1 + 1 / (d : F))) *
            (p.coeff (i - 1) * p.coeff (i + 1)) := by ring
      _ = ((i + 1 : F) * ((d + 1 : ℕ) : F)) * (p.coeff (i - 1) * p.coeff (i + 1)) := by
            rw [hi_eq, hd_eq]
  rw [← hlhs, mul_le_mul_iff_right₀ hprod_pos]

private lemma intCast_strictMono : StrictMono (Int.castRingHom ℝ) :=
  fun _ _ h ↦ by simpa only [eq_intCast] using Int.cast_lt.mpr h

/-- Exact real-division form of Newton's inequalities for $p \in \mathbb{Z}[X]$:
$a_{i - 1} a_{i + 1} \left(1 + \frac{1}{i}\right)\left(1 + \frac{1}{b - i}\right) \le a_i^2$ in
$\mathbb{R}$ for all $1 \le i$ with $i + 1 \le b = \mathrm{natDegree}(p)$. -/
theorem satisfiesNewtonIneq_iff_real {p : Polynomial ℤ} :
    SatisfiesNewtonIneq p ↔
      ∀ i : ℕ, 1 ≤ i → i + 1 ≤ p.natDegree →
        (p.coeff (i - 1) : ℝ) * (p.coeff (i + 1) : ℝ) *
          (1 + 1 / (i : ℝ)) * (1 + 1 / ((p.natDegree - i : ℕ) : ℝ)) ≤
          (p.coeff i : ℝ) ^ 2 := by
  rw [← satisfiesNewtonIneq_map_iff (Int.castRingHom ℝ) intCast_strictMono p,
    satisfiesNewtonIneq_field_iff, p.natDegree_map_eq_of_injective Int.cast_injective]
  simp only [coeff_map, eq_intCast]

/-- Newton's inequalities imply log-concavity (`IsLogConcavePoly`). -/
theorem SatisfiesNewtonIneq.isLogConcavePoly {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {p : Polynomial R} (hp : SatisfiesNewtonIneq p) :
    IsLogConcavePoly p :=
  IsUltraLogConcaveFin.isLogConcaveFin hp

/-- Newton's inequalities together with nonnegative coefficients and absence of internal zeros
imply unimodality. -/
theorem SatisfiesNewtonIneq.isUnimodalPoly_of_hasNoInternalZeros {R : Type*} [CommRing R]
    [LinearOrder R] [IsStrictOrderedRing R] {p : Polynomial R}
    (hp : SatisfiesNewtonIneq p) (hp0 : ∀ k, 0 ≤ p.coeff k)
    (hnoz : HasNoInternalZerosPoly p) :
    IsUnimodalPoly p :=
  hp.isLogConcavePoly.isUnimodalPoly_of_hasNoInternalZeros hp0 hnoz

section RealRootedness

private lemma eval_pos_of_nonneg_coeffs_of_pos {p : Polynomial ℝ} (hp_ne : p ≠ 0)
    (hp0 : ∀ k, 0 ≤ p.coeff k) {r : ℝ} (hr : 0 < r) :
    0 < p.eval r := by
  rw [eval_eq_sum_range]
  refine Finset.sum_pos' (fun k _ ↦ mul_nonneg (hp0 k) (pow_nonneg hr.le k))
    ⟨p.natDegree, Finset.mem_range.mpr (Nat.lt_succ_self _), ?_⟩
  have hlc_pos : 0 < p.coeff p.natDegree :=
    lt_of_le_of_ne (hp0 p.natDegree) (leadingCoeff_ne_zero.mpr hp_ne).symm
  exact mul_pos hlc_pos (pow_pos hr p.natDegree)

private lemma nonpos_of_mem_roots_of_nonneg_coeffs {p : Polynomial ℝ}
    (hp0 : ∀ k, 0 ≤ p.coeff k) {r : ℝ} (hr : r ∈ p.roots) :
    r ≤ 0 := by
  by_contra hpos
  exact (eval_pos_of_nonneg_coeffs_of_pos (ne_zero_of_mem_roots hr) hp0
    (not_le.mp hpos)).ne' (isRoot_of_mem_roots hr)

private lemma hasUltraLogConcaveCoeffsAt_multiset_prod_X_sub_C {m : Multiset ℝ}
    (hm : ∀ r ∈ m, r ≤ 0) :
    (m.map (X - C ·)).prod.HasUltraLogConcaveCoeffsAt m.card := by
  induction m using Multiset.induction_on with
  | empty =>
    simpa only [Multiset.map_zero, Multiset.prod_zero, Multiset.card_zero] using
      (Polynomial.hasUltraLogConcaveCoeffsAt_zero_one (R := ℝ))
  | cons r s ih =>
    have hr : r ≤ 0 := hm r (Multiset.mem_cons_self r s)
    have hs : ∀ x ∈ s, x ≤ 0 := fun x hx ↦ hm x (Multiset.mem_cons_of_mem hx)
    have hlin : X - C r = C (1 : ℝ) * X + C (-r) := by simp [sub_eq_add_neg]
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, hlin]
    exact (ih hs).mul_linear zero_le_one (neg_nonneg.mpr hr)

private lemma splits_real_of_all_complex_roots_real {p : Polynomial ℝ}
    (hreal : ∀ z : ℂ, Polynomial.aeval z p = 0 → z.im = 0) :
    p.Splits := by
  refine Splits.of_splits_map (algebraMap ℝ ℂ) (IsAlgClosed.splits _) fun z hz ↦ ?_
  have haeval : Polynomial.aeval z p = 0 := by
    rw [aeval_def, ← eval_map]
    exact isRoot_of_mem_roots hz
  exact ⟨z.re, Complex.ext rfl (by simpa using (hreal z haeval).symm)⟩

private lemma hasNoInternalZeros_and_newton_real_of_all_roots_real {p : Polynomial ℝ}
    (hp0 : ∀ k, 0 ≤ p.coeff k)
    (hreal : ∀ z : ℂ, Polynomial.aeval z p = 0 → z.im = 0) :
    HasNoInternalZerosPoly p ∧ SatisfiesNewtonIneq p := by
  rcases eq_or_ne p 0 with rfl | hp_ne
  · exact ⟨hasNoInternalZerosPoly_zero, satisfiesNewtonIneq_zero⟩
  · have hsp : p.Splits := splits_real_of_all_complex_roots_real hreal
    have hcard : p.roots.card = p.natDegree := hsp.natDegree_eq_card_roots.symm
    have hprod_ulc : (p.roots.map (X - C ·)).prod.HasUltraLogConcaveCoeffsAt p.natDegree := by
      rw [← hcard]
      exact hasUltraLogConcaveCoeffsAt_multiset_prod_X_sub_C
        (fun r hr ↦ nonpos_of_mem_roots_of_nonneg_coeffs hp0 hr)
    obtain ⟨_, _, hq_noz, hq_ulc⟩ := hprod_ulc
    set q := (p.roots.map (X - C ·)).prod
    have hp_eq : p = C p.leadingCoeff * q := hsp.eq_prod_roots
    have hlc_pos : 0 < p.leadingCoeff :=
      lt_of_le_of_ne (hp0 p.natDegree) (leadingCoeff_ne_zero.mpr hp_ne).symm
    have hcoeff : ∀ k : ℕ, p.coeff k = p.leadingCoeff * q.coeff k := fun k ↦ by
      conv_lhs => rw [hp_eq]
      exact coeff_C_mul q
    refine ⟨?_, ?_⟩
    · rw [hasNoInternalZerosPoly_iff, hasNoInternalZerosFin_iff]
      intro i j k hij hjk hi hk
      simp only [polyCoeffSeq_apply, hcoeff] at hi hk ⊢
      exact mul_pos hlc_pos (hq_noz hij hjk
        (pos_of_mul_pos_right hi hlc_pos.le) (pos_of_mul_pos_right hk hlc_pos.le))
    · rw [satisfiesNewtonIneq_iff, isUltraLogConcaveFin_iff]
      intro k hk
      simp only [polyCoeffSeq_apply, hcoeff]
      have hstep := isUltraLogConcaveFin_iff.mp hq_ulc k hk
      calc ((p.natDegree.choose (k + 1) : ℝ) ^ 2) *
              (p.leadingCoeff * q.coeff k * (p.leadingCoeff * q.coeff (k + 2)))
          = p.leadingCoeff ^ 2 * (((p.natDegree.choose (k + 1) : ℝ) ^ 2) *
              (q.coeff k * q.coeff (k + 2))) := by ring
        _ ≤ p.leadingCoeff ^ 2 * ((p.natDegree.choose k : ℝ) *
              (p.natDegree.choose (k + 2) : ℝ) * (q.coeff (k + 1) ^ 2)) :=
              mul_le_mul_of_nonneg_left hstep (sq_nonneg _)
        _ = (p.natDegree.choose k : ℝ) * (p.natDegree.choose (k + 2) : ℝ) *
              ((p.leadingCoeff * q.coeff (k + 1)) ^ 2) := by ring

/-- **Real-Rootedness Theorem over $\mathbb{R}$**: if $p \in \mathbb{R}[X]$ has nonnegative
coefficients and all of its complex roots lie on the real axis, then $p$ has no internal zeros,
satisfies Newton's inequalities, is log-concave, and is unimodal. -/
theorem all_roots_real_imp_newton_and_unimodal_real {p : Polynomial ℝ}
    (hp0 : ∀ k, 0 ≤ p.coeff k)
    (hreal : ∀ z : ℂ, Polynomial.aeval z p = 0 → z.im = 0) :
    HasNoInternalZerosPoly p ∧ SatisfiesNewtonIneq p ∧
      IsLogConcavePoly p ∧ IsUnimodalPoly p := by
  obtain ⟨hnoz, hnewt⟩ := hasNoInternalZeros_and_newton_real_of_all_roots_real hp0 hreal
  have hlc : IsLogConcavePoly p := hnewt.isLogConcavePoly
  exact ⟨hnoz, hnewt, hlc, hlc.isUnimodalPoly_of_hasNoInternalZeros hp0 hnoz⟩

/-- **Real-Rootedness Theorem**: if $p \in \mathbb{Z}[X]$ has nonnegative coefficients and every
complex root of $p$ is real, then $p$ has no internal zeros, satisfies Newton's inequalities, is
log-concave, and is unimodal. -/
theorem all_roots_real_imp_newton_and_unimodal {p : Polynomial ℤ}
    (hp0 : ∀ k, 0 ≤ p.coeff k)
    (hreal : ∀ z : ℂ, Polynomial.aeval z p = 0 → z.im = 0) :
    HasNoInternalZerosPoly p ∧ SatisfiesNewtonIneq p ∧
      IsLogConcavePoly p ∧ IsUnimodalPoly p := by
  let pR : Polynomial ℝ := p.map (Int.castRingHom ℝ)
  have hpR0 : ∀ k, 0 ≤ pR.coeff k := fun k ↦ by
    simp only [pR, coeff_map, eq_intCast]
    exact_mod_cast hp0 k
  have hpR_real : ∀ z : ℂ, Polynomial.aeval z pR = 0 → z.im = 0 := fun z hz ↦ by
    apply hreal z
    have heq : Polynomial.aeval z pR = Polynomial.aeval z p := by
      simp only [pR, aeval_def, eval₂_map]
      congr 1
    rwa [← heq]
  obtain ⟨hnoz, hnewt, hlc, huni⟩ := all_roots_real_imp_newton_and_unimodal_real hpR0 hpR_real
  exact ⟨(hasNoInternalZerosPoly_map_iff _ intCast_strictMono p).mp hnoz,
    (satisfiesNewtonIneq_map_iff _ intCast_strictMono p).mp hnewt,
    (isLogConcavePoly_map_iff _ intCast_strictMono p).mp hlc,
    (isUnimodalPoly_map_iff _ intCast_strictMono p).mp huni⟩

/-- Any integer polynomial with nonnegative coefficients and only real roots has no internal
zeros. -/
theorem hasNoInternalZerosPoly_of_all_roots_real {p : Polynomial ℤ}
    (hp0 : ∀ k, 0 ≤ p.coeff k)
    (hreal : ∀ z : ℂ, Polynomial.aeval z p = 0 → z.im = 0) :
    HasNoInternalZerosPoly p :=
  (all_roots_real_imp_newton_and_unimodal hp0 hreal).1

/-- Any integer polynomial with nonnegative coefficients and only real roots satisfies Newton's
inequalities. -/
theorem satisfiesNewtonIneq_of_all_roots_real {p : Polynomial ℤ}
    (hp0 : ∀ k, 0 ≤ p.coeff k)
    (hreal : ∀ z : ℂ, Polynomial.aeval z p = 0 → z.im = 0) :
    SatisfiesNewtonIneq p :=
  (all_roots_real_imp_newton_and_unimodal hp0 hreal).2.1

/-- Any integer polynomial with nonnegative coefficients and only real roots is log-concave. -/
theorem isLogConcavePoly_of_all_roots_real {p : Polynomial ℤ}
    (hp0 : ∀ k, 0 ≤ p.coeff k)
    (hreal : ∀ z : ℂ, Polynomial.aeval z p = 0 → z.im = 0) :
    IsLogConcavePoly p :=
  (all_roots_real_imp_newton_and_unimodal hp0 hreal).2.2.1

/-- Any integer polynomial with nonnegative coefficients and only real roots is unimodal. -/
theorem isUnimodalPoly_of_all_roots_real {p : Polynomial ℤ}
    (hp0 : ∀ k, 0 ≤ p.coeff k)
    (hreal : ∀ z : ℂ, Polynomial.aeval z p = 0 → z.im = 0) :
    IsUnimodalPoly p :=
  (all_roots_real_imp_newton_and_unimodal hp0 hreal).2.2.2

/-- **Complex-Root Obstruction from Internal Zeros**: if $p \in \mathbb{Z}[X]$ has nonnegative
coefficients and fails `HasNoInternalZerosPoly`, then $p$ has a non-real complex root. -/
theorem exists_complex_root_of_not_hasNoInternalZerosPoly {p : Polynomial ℤ}
    (hp0 : ∀ k, 0 ≤ p.coeff k) (hnot : ¬ HasNoInternalZerosPoly p) :
    ∃ z : ℂ, Polynomial.aeval z p = 0 ∧ z.im ≠ 0 := by
  by_contra! hall
  exact hnot (hasNoInternalZerosPoly_of_all_roots_real hp0 hall)

/-- If $p \in \mathbb{Z}[X]$ has nonnegative coefficients and fails Newton's inequalities, then
$p$ has a non-real complex root. -/
theorem exists_complex_root_of_not_satisfiesNewtonIneq {p : Polynomial ℤ}
    (hp0 : ∀ k, 0 ≤ p.coeff k) (hnot : ¬ SatisfiesNewtonIneq p) :
    ∃ z : ℂ, Polynomial.aeval z p = 0 ∧ z.im ≠ 0 := by
  by_contra! hall
  exact hnot (satisfiesNewtonIneq_of_all_roots_real hp0 hall)

/-- If $p \in \mathbb{Z}[X]$ has nonnegative coefficients and is not log-concave, then $p$ has a
non-real complex root. -/
theorem exists_complex_root_of_not_isLogConcavePoly {p : Polynomial ℤ}
    (hp0 : ∀ k, 0 ≤ p.coeff k) (hnot : ¬ IsLogConcavePoly p) :
    ∃ z : ℂ, Polynomial.aeval z p = 0 ∧ z.im ≠ 0 := by
  by_contra! hall
  exact hnot (isLogConcavePoly_of_all_roots_real hp0 hall)

/-- If $p \in \mathbb{Z}[X]$ has nonnegative coefficients and is not unimodal, then $p$ has a
non-real complex root. -/
theorem exists_complex_root_of_not_isUnimodalPoly {p : Polynomial ℤ}
    (hp0 : ∀ k, 0 ≤ p.coeff k) (hnot : ¬ IsUnimodalPoly p) :
    ∃ z : ℂ, Polynomial.aeval z p = 0 ∧ z.im ≠ 0 := by
  by_contra! hall
  exact hnot (isUnimodalPoly_of_all_roots_real hp0 hall)

/-- If $p \in \mathbb{Z}[X]$ has nonnegative coefficients, is log-concave, and is not unimodal,
then $p$ necessarily has internal zeros and possesses a non-real complex root. -/
theorem exists_complex_root_of_isLogConcavePoly_of_not_isUnimodalPoly {p : Polynomial ℤ}
    (hp0 : ∀ k, 0 ≤ p.coeff k) (hlc : IsLogConcavePoly p) (hnot : ¬ IsUnimodalPoly p) :
    ¬ HasNoInternalZerosPoly p ∧ (∃ z : ℂ, Polynomial.aeval z p = 0 ∧ z.im ≠ 0) := by
  have hnoz : ¬ HasNoInternalZerosPoly p :=
    fun h ↦ hnot (hlc.isUnimodalPoly_of_hasNoInternalZeros hp0 h)
  exact ⟨hnoz, exists_complex_root_of_not_hasNoInternalZerosPoly hp0 hnoz⟩

end RealRootedness

/-! ### 5. Coefficient Oscillations $\eta(p(x))$ and Section 1 Examples -/

section Oscillations

/-- Count the number of adjacent distinct pairs $s_t \ne s_{t + 1}$ in a finite list. -/
def adjDirectionChanges {α : Type*} [DecidableEq α] : List α → ℕ
  | [] => 0
  | [_] => 0
  | x :: y :: rest => (if x ≠ y then 1 else 0) + adjDirectionChanges (y :: rest)

private lemma adjDirectionChanges_eq_zero_of_all_eq {α : Type*} [DecidableEq α] {l : List α}
    {a : α} (hl : ∀ x ∈ l, x = a) : adjDirectionChanges l = 0 := by
  induction l with
  | nil => rfl
  | cons x rest ih =>
    cases rest with
    | nil => rfl
    | cons y tail =>
      have hx : x = a := hl x (List.mem_cons_self ..)
      have hy : y = a := hl y (List.mem_cons_of_mem x (List.mem_cons_self ..))
      have hrest : ∀ z ∈ y :: tail, z = a := fun z hz ↦ hl z (List.mem_cons_of_mem x hz)
      rw [adjDirectionChanges, ih hrest, hx, hy]
      simp

private lemma adjDirectionChanges_append_le_one {α : Type*} [DecidableEq α] {l₁ l₂ : List α}
    {a b : α} (hl₁ : ∀ x ∈ l₁, x = a) (hl₂ : ∀ x ∈ l₂, x = b) :
    adjDirectionChanges (l₁ ++ l₂) ≤ 1 := by
  induction l₁ with
  | nil =>
    rw [List.nil_append, adjDirectionChanges_eq_zero_of_all_eq hl₂]
    exact Nat.zero_le 1
  | cons x rest ih =>
    cases rest with
    | nil =>
      cases l₂ with
      | nil => simp [adjDirectionChanges]
      | cons y tail =>
        simp only [List.cons_append, List.nil_append, adjDirectionChanges,
          adjDirectionChanges_eq_zero_of_all_eq hl₂, add_zero]
        split_ifs <;> omega
    | cons y tail =>
      have hx : x = a := hl₁ x (List.mem_cons_self ..)
      have hy : y = a := hl₁ y (List.mem_cons_of_mem x (List.mem_cons_self ..))
      have hrest : ∀ z ∈ y :: tail, z = a := fun z hz ↦ hl₁ z (List.mem_cons_of_mem x hz)
      rw [List.cons_append, List.cons_append, adjDirectionChanges, hx, hy]
      simpa [← hy] using ih hrest

private lemma adjDirectionChanges_le_cons {α : Type*} [DecidableEq α] (a : α) (l : List α) :
    adjDirectionChanges l ≤ adjDirectionChanges (a :: l) := by
  cases l with
  | nil => exact le_rfl
  | cons b rest => simp [adjDirectionChanges]

private lemma adjDirectionChanges_cons_le_of_sublist {α : Type*} [DecidableEq α] {l₁ l₂ : List α}
    (h : List.Sublist l₁ l₂) :
    ∀ a : α, adjDirectionChanges (a :: l₁) ≤ adjDirectionChanges (a :: l₂) := by
  induction h with
  | slnil => intro _; exact le_rfl
  | @cons s₁ s₂ b _ ih =>
    intro a
    have hstep := ih b
    cases s₁ with
    | nil => simp [adjDirectionChanges]
    | cons c rest =>
      simp only [adjDirectionChanges] at hstep ⊢
      by_cases hab : a = b <;> by_cases hbc : b = c <;> by_cases hac : a = c <;>
        simp_all <;> omega
  | cons_cons b _ ih =>
    intro a
    simp only [adjDirectionChanges]
    exact Nat.add_le_add_left (ih b) _

private lemma adjDirectionChanges_le_of_sublist {α : Type*} [DecidableEq α] {l₁ l₂ : List α}
    (h : List.Sublist l₁ l₂) : adjDirectionChanges l₁ ≤ adjDirectionChanges l₂ := by
  induction h with
  | slnil => exact le_rfl
  | cons b _ ih => exact ih.trans (adjDirectionChanges_le_cons b _)
  | cons_cons b hsub _ => exact adjDirectionChanges_cons_le_of_sublist hsub b

/-- The oscillation number $\eta(p(x))$ of a polynomial $p \in R[X]$, defined as the number of
strict direction changes (between increasing steps $a_i < a_{i + 1}$ and decreasing steps
$a_{i + 1} < a_i$) across $(a_0, a_1, \dots, a_{\mathrm{natDegree}(p)})$. -/
noncomputable def polyOscillations {R : Type*} [Semiring R] [LinearOrder R]
    (p : Polynomial R) : ℕ :=
  adjDirectionChanges ((List.range p.natDegree).filterMap fun i ↦
    if p.coeff i < p.coeff (i + 1) then some (1 : ℤ)
    else if p.coeff (i + 1) < p.coeff i then some (-1 : ℤ)
    else none)

/-- Definitional equation for `polyOscillations`. -/
lemma polyOscillations_def {R : Type*} [Semiring R] [LinearOrder R] (p : Polynomial R) :
    polyOscillations p =
      adjDirectionChanges ((List.range p.natDegree).filterMap fun i ↦
        if p.coeff i < p.coeff (i + 1) then some (1 : ℤ)
        else if p.coeff (i + 1) < p.coeff i then some (-1 : ℤ)
        else none) :=
  rfl

/-- Every polynomial of natural degree at most $1$ has zero oscillations. -/
theorem polyOscillations_of_natDegree_le_one {R : Type*} [Semiring R] [LinearOrder R]
    {p : Polynomial R} (hp : p.natDegree ≤ 1) :
    polyOscillations p = 0 := by
  rw [polyOscillations_def]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hp with hd | hd
  · rw [hd]; rfl
  · rw [hd, show List.range 1 = [0] from rfl]
    simp only [List.filterMap_cons, List.filterMap_nil]
    split_ifs <;> rfl

/-- The zero polynomial has zero oscillations. -/
@[simp]
theorem polyOscillations_zero {R : Type*} [Semiring R] [LinearOrder R] :
    polyOscillations (0 : Polynomial R) = 0 :=
  polyOscillations_of_natDegree_le_one (by simp)

/-- Any constant polynomial $C(c)$ has zero oscillations. -/
@[simp]
theorem polyOscillations_C {R : Type*} [Semiring R] [LinearOrder R] (c : R) :
    polyOscillations (C c) = 0 :=
  polyOscillations_of_natDegree_le_one (by simp)

/-- Mapping a polynomial along a strictly monotone ring homomorphism preserves
`polyOscillations`. -/
theorem polyOscillations_map_eq {R S : Type*} [Semiring R] [LinearOrder R]
    [Semiring S] [LinearOrder S] (f : R →+* S) (hf : StrictMono f) (p : Polynomial R) :
    polyOscillations (p.map f) = polyOscillations p := by
  rw [polyOscillations_def, polyOscillations_def,
    p.natDegree_map_eq_of_injective hf.injective]
  simp only [coeff_map, hf.lt_iff_lt]

/-- Every unimodal polynomial has at most one direction change ($\eta(p(x)) \le 1$). -/
theorem polyOscillations_le_one_of_isUnimodalPoly {R : Type*} [Semiring R] [LinearOrder R]
    {p : Polynomial R} (hp : IsUnimodalPoly p) :
    polyOscillations p ≤ 1 := by
  obtain ⟨m, hm, hleft, hright⟩ := isUnimodalPoly_iff_exists_mode.mp hp
  rw [polyOscillations_def]
  have hsplit : List.range p.natDegree =
      List.range m ++ (List.range (p.natDegree - m)).map (m + ·) := by
    rw [← List.range_add, Nat.add_sub_of_le hm]
  rw [hsplit, List.filterMap_append]
  refine adjDirectionChanges_append_le_one (a := 1) (b := -1) ?_ ?_
  · intro s hs
    obtain ⟨i, hi, hs_eq⟩ := List.mem_filterMap.mp hs
    have hi_lt : i < m := List.mem_range.mp hi
    have hnot : ¬ p.coeff (i + 1) < p.coeff i := not_lt.mpr (hleft i (i + 1) (Nat.le_succ i) hi_lt)
    split_ifs at hs_eq
    exact Option.some.inj hs_eq.symm
  · intro s hs
    obtain ⟨i, hi, hs_eq⟩ := List.mem_filterMap.mp hs
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hi
    have ht_lt : t < p.natDegree - m := List.mem_range.mp ht
    have hnot : ¬ p.coeff (m + t) < p.coeff (m + t + 1) :=
      not_lt.mpr (hright (m + t) (m + t + 1) (by omega) (Nat.le_succ _) (by omega))
    split_ifs at hs_eq
    exact Option.some.inj hs_eq.symm

/-- Contrapositive oscillation test: any polynomial with $\eta(p(x)) \ge 2$ is not unimodal. -/
theorem not_isUnimodalPoly_of_two_le_polyOscillations {R : Type*} [Semiring R] [LinearOrder R]
    {p : Polynomial R} (hosc : 2 ≤ polyOscillations p) :
    ¬ IsUnimodalPoly p :=
  fun hp ↦ by linarith [polyOscillations_le_one_of_isUnimodalPoly hp]

private lemma exists_lt_step_of_lt {R : Type*} [LinearOrder R] {f : ℕ → R} {a b : ℕ}
    (hab : a < b) (hval : f a < f b) :
    ∃ i, a ≤ i ∧ i < b ∧ f i < f (i + 1) := by
  have hab' : a + 1 ≤ b := hab
  clear hab
  induction b, hab' using Nat.le_induction with
  | base => exact ⟨a, le_rfl, Nat.lt_succ_self a, hval⟩
  | succ m _ ih =>
    rcases lt_or_ge (f m) (f (m + 1)) with hstep | hge
    · exact ⟨m, by omega, Nat.lt_succ_self m, hstep⟩
    · obtain ⟨i, hai, him, hfi⟩ := ih (hval.trans_le hge)
      exact ⟨i, hai, by omega, hfi⟩

private lemma exists_gt_step_of_gt {R : Type*} [LinearOrder R] {f : ℕ → R} {a b : ℕ}
    (hab : a < b) (hval : f b < f a) :
    ∃ i, a ≤ i ∧ i < b ∧ f (i + 1) < f i :=
  exists_lt_step_of_lt (R := Rᵒᵈ) hab hval

private lemma pairwise_lt_sublist_map_range {l : List ℕ} {a n : ℕ}
    (hp : l.Pairwise (· < ·)) (hmem : ∀ x ∈ l, a ≤ x ∧ x < a + n) :
    List.Sublist l ((List.range n).map (a + ·)) := by
  induction n generalizing l a with
  | zero =>
    cases l with
    | nil => exact List.Sublist.slnil
    | cons x _ =>
      exfalso
      have hx := hmem x (List.mem_cons_self ..)
      omega
  | succ m ih =>
    rw [List.range_succ_eq_map, List.map_cons, Nat.add_zero, List.map_map]
    have hmap_eq : ((a + ·) ∘ (· + 1)) = (a + 1 + ·) := funext fun k ↦ by dsimp; omega
    rw [hmap_eq]
    cases l with
    | nil => exact List.nil_sublist _
    | cons x xs =>
      obtain ⟨hax, _⟩ := hmem x (List.mem_cons_self ..)
      obtain ⟨hx_lt, hxs_pw⟩ := List.pairwise_cons.mp hp
      rcases eq_or_lt_of_le hax with hax_eq | hlt
      · have hxa : x = a := hax_eq.symm
        subst hxa
        refine List.Sublist.cons_cons x (ih hxs_pw fun y hy ↦ ?_)
        have hy_lt := hx_lt y hy
        have hy_ub := (hmem y (List.mem_cons_of_mem x hy)).2
        exact ⟨by omega, by omega⟩
      · refine List.Sublist.cons a (ih hp fun y hy ↦ ?_)
        rcases List.mem_cons.mp hy with hyx | hys
        · subst hyx
          have hx_ub := (hmem y (List.mem_cons_self ..)).2
          exact ⟨by omega, by omega⟩
        · have hy_lt := hx_lt y hys
          have hy_ub := (hmem y (List.mem_cons_of_mem x hys)).2
          exact ⟨by omega, by omega⟩

private lemma pairwise_lt_sublist_range {l : List ℕ} {d : ℕ}
    (hp : l.Pairwise (· < ·)) (hmem : ∀ x ∈ l, x < d) :
    List.Sublist l (List.range d) := by
  have h := pairwise_lt_sublist_map_range (a := 0) (n := d) hp
    (fun x hx ↦ ⟨Nat.zero_le x, by simpa using hmem x hx⟩)
  simpa using h

private lemma sublist_filterMap {α β : Type*} (g : α → Option β) {l₁ l₂ : List α}
    (h : List.Sublist l₁ l₂) : List.Sublist (l₁.filterMap g) (l₂.filterMap g) := by
  induction h with
  | slnil => exact List.Sublist.slnil
  | cons x _ ih =>
    simp only [List.filterMap_cons]
    cases g x with
    | none => exact ih
    | some y => exact List.Sublist.cons y ih
  | cons_cons x _ ih =>
    simp only [List.filterMap_cons]
    cases g x with
    | none => exact ih
    | some y => exact List.Sublist.cons_cons y ih

private lemma triple_sublist_range {r₀ r₁ r₂ d : ℕ} (h01 : r₀ < r₁) (h12 : r₁ < r₂)
    (h2d : r₂ < d) : List.Sublist [r₀, r₁, r₂] (List.range d) := by
  refine pairwise_lt_sublist_range ?_ ?_
  · refine List.pairwise_cons.mpr ⟨fun x hx ↦ ?_,
      List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, List.pairwise_singleton _ r₂⟩⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx; exact h12
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> omega

/-- Up-down-up oscillation bound: if $i_0 < i_1 < i_2 < i_3 \le \mathrm{natDegree}(p)$ satisfy
$a_{i_0} < a_{i_1}$, $a_{i_2} < a_{i_1}$, and $a_{i_2} < a_{i_3}$, then $\eta(p(x)) \ge 2$. -/
theorem two_le_polyOscillations_of_up_down_up {R : Type*} [Semiring R] [LinearOrder R]
    {p : Polynomial R} {i₀ i₁ i₂ i₃ : ℕ}
    (h01 : i₀ < i₁) (h12 : i₁ < i₂) (h23 : i₂ < i₃) (h3d : i₃ ≤ p.natDegree)
    (hup1 : p.coeff i₀ < p.coeff i₁) (hdown : p.coeff i₂ < p.coeff i₁)
    (hup2 : p.coeff i₂ < p.coeff i₃) :
    2 ≤ polyOscillations p := by
  obtain ⟨r₀, _, hr₀_ub, hs₀⟩ := exists_lt_step_of_lt h01 hup1
  obtain ⟨r₁, hr₁_lb, hr₁_ub, hs₁⟩ := exists_gt_step_of_gt h12 hdown
  obtain ⟨r₂, hr₂_lb, hr₂_ub, hs₂⟩ := exists_lt_step_of_lt h23 hup2
  have hsub_idx := triple_sublist_range (r₀ := r₀) (r₁ := r₁) (r₂ := r₂) (d := p.natDegree)
    (by omega) (by omega) (by omega)
  let g : ℕ → Option ℤ := fun i ↦
    if p.coeff i < p.coeff (i + 1) then some 1
    else if p.coeff (i + 1) < p.coeff i then some (-1)
    else none
  have hg0 : g r₀ = some 1 := by simp [g, hs₀]
  have hg1 : g r₁ = some (-1) := by simp [g, not_lt.mpr hs₁.le, hs₁]
  have hg2 : g r₂ = some 1 := by simp [g, hs₂]
  have hsub_signs : List.Sublist [(1 : ℤ), -1, 1] ((List.range p.natDegree).filterMap g) := by
    simpa [List.filterMap, hg0, hg1, hg2] using sublist_filterMap g hsub_idx
  exact adjDirectionChanges_le_of_sublist hsub_signs

/-- Down-up-down oscillation bound: if $i_0 < i_1 < i_2 < i_3 \le \mathrm{natDegree}(p)$ satisfy
$a_{i_1} < a_{i_0}$, $a_{i_1} < a_{i_2}$, and $a_{i_3} < a_{i_2}$, then $\eta(p(x)) \ge 2$. -/
theorem two_le_polyOscillations_of_down_up_down {R : Type*} [Semiring R] [LinearOrder R]
    {p : Polynomial R} {i₀ i₁ i₂ i₃ : ℕ}
    (h01 : i₀ < i₁) (h12 : i₁ < i₂) (h23 : i₂ < i₃) (h3d : i₃ ≤ p.natDegree)
    (hdown1 : p.coeff i₁ < p.coeff i₀) (hup : p.coeff i₁ < p.coeff i₂)
    (hdown2 : p.coeff i₃ < p.coeff i₂) :
    2 ≤ polyOscillations p := by
  obtain ⟨r₀, _, hr₀_ub, hs₀⟩ := exists_gt_step_of_gt h01 hdown1
  obtain ⟨r₁, hr₁_lb, hr₁_ub, hs₁⟩ := exists_lt_step_of_lt h12 hup
  obtain ⟨r₂, hr₂_lb, hr₂_ub, hs₂⟩ := exists_gt_step_of_gt h23 hdown2
  have hsub_idx := triple_sublist_range (r₀ := r₀) (r₁ := r₁) (r₂ := r₂) (d := p.natDegree)
    (by omega) (by omega) (by omega)
  let g : ℕ → Option ℤ := fun i ↦
    if p.coeff i < p.coeff (i + 1) then some 1
    else if p.coeff (i + 1) < p.coeff i then some (-1)
    else none
  have hg0 : g r₀ = some (-1) := by simp [g, not_lt.mpr hs₀.le, hs₀]
  have hg1 : g r₁ = some 1 := by simp [g, hs₁]
  have hg2 : g r₂ = some (-1) := by simp [g, not_lt.mpr hs₂.le, hs₂]
  have hsub_signs : List.Sublist [(-1 : ℤ), 1, -1] ((List.range p.natDegree).filterMap g) := by
    simpa [List.filterMap, hg0, hg1, hg2] using sublist_filterMap g hsub_idx
  exact adjDirectionChanges_le_of_sublist hsub_signs

/-- The degree-$5$ polynomial $1 + 2X + 3X^2 + 7X^3 + 6X^4 + 3X^5 \in \mathbb{Z}[X]$ has
oscillation number $\eta = 1$. -/
theorem polyOscillations_example_one :
    polyOscillations (1 + 2 * X + 3 * X ^ 2 + 7 * X ^ 3 + 6 * X ^ 4 + 3 * X ^ 5 :
      Polynomial ℤ) = 1 := by
  set p : Polynomial ℤ := 1 + 2 * X + 3 * X ^ 2 + 7 * X ^ 3 + 6 * X ^ 4 + 3 * X ^ 5
  have hdeg : p.natDegree = 5 := by dsimp [p]; compute_degree!
  have hc0 : p.coeff 0 = 1 := by simp [p]
  have hc1 : p.coeff 1 = 2 := by simp [p, coeff_one, coeff_X, coeff_X_pow]
  have hc2 : p.coeff 2 = 3 := by simp [p, coeff_one, coeff_X, coeff_X_pow]
  have hc3 : p.coeff 3 = 7 := by simp [p, coeff_one, coeff_X, coeff_X_pow]
  have hc4 : p.coeff 4 = 6 := by simp [p, coeff_one, coeff_X, coeff_X_pow]
  have hc5 : p.coeff 5 = 3 := by simp [p, coeff_one, coeff_X, coeff_X_pow]
  rw [polyOscillations_def, hdeg, show List.range 5 = [0, 1, 2, 3, 4] from rfl]
  simp [hc0, hc1, hc2, hc3, hc4, hc5, adjDirectionChanges]

/-- The degree-$5$ polynomial $1 + 2X + 3X^2 + 7X^3 + 6X^4 + 3X^5 \in \mathbb{Z}[X]$ is
unimodal (attaining its mode at degree $3$). -/
theorem isUnimodalPoly_example_one :
    IsUnimodalPoly (1 + 2 * X + 3 * X ^ 2 + 7 * X ^ 3 + 6 * X ^ 4 + 3 * X ^ 5 :
      Polynomial ℤ) := by
  set p : Polynomial ℤ := 1 + 2 * X + 3 * X ^ 2 + 7 * X ^ 3 + 6 * X ^ 4 + 3 * X ^ 5
  have hdeg : p.natDegree = 5 := by dsimp [p]; compute_degree!
  have hc0 : p.coeff 0 = 1 := by simp [p]
  have hc1 : p.coeff 1 = 2 := by simp [p, coeff_one, coeff_X, coeff_X_pow]
  have hc2 : p.coeff 2 = 3 := by simp [p, coeff_one, coeff_X, coeff_X_pow]
  have hc3 : p.coeff 3 = 7 := by simp [p, coeff_one, coeff_X, coeff_X_pow]
  have hc4 : p.coeff 4 = 6 := by simp [p, coeff_one, coeff_X, coeff_X_pow]
  have hc5 : p.coeff 5 = 3 := by simp [p, coeff_one, coeff_X, coeff_X_pow]
  rw [isUnimodalPoly_iff_exists_mode, hdeg]
  refine ⟨3, by omega, fun i j hij hjm ↦ ?_, fun i j hmi hij hjd ↦ ?_⟩
  · interval_cases j <;> interval_cases i <;> simp_all
  · interval_cases j <;> interval_cases i <;> simp_all

/-- The degree-$4$ polynomial $21 + 7X + 19X^2 + 6X^3 + 4X^4 \in \mathbb{Z}[X]$ has oscillation
number $\eta = 2$. -/
theorem polyOscillations_example_two :
    polyOscillations (21 + 7 * X + 19 * X ^ 2 + 6 * X ^ 3 + 4 * X ^ 4 :
      Polynomial ℤ) = 2 := by
  set p : Polynomial ℤ := 21 + 7 * X + 19 * X ^ 2 + 6 * X ^ 3 + 4 * X ^ 4
  have hdeg : p.natDegree = 4 := by dsimp [p]; compute_degree!
  have hc0 : p.coeff 0 = 21 := by simp [p]
  have hc1 : p.coeff 1 = 7 := by simp [p, coeff_X, coeff_X_pow]
  have hc2 : p.coeff 2 = 19 := by simp [p, coeff_X, coeff_X_pow]
  have hc3 : p.coeff 3 = 6 := by simp [p, coeff_X, coeff_X_pow]
  have hc4 : p.coeff 4 = 4 := by simp [p, coeff_X, coeff_X_pow]
  rw [polyOscillations_def, hdeg, show List.range 4 = [0, 1, 2, 3] from rfl]
  simp [hc0, hc1, hc2, hc3, hc4, adjDirectionChanges]

/-- The degree-$4$ polynomial $21 + 7X + 19X^2 + 6X^3 + 4X^4 \in \mathbb{Z}[X]$ is not
unimodal. -/
theorem not_isUnimodalPoly_example_two :
    ¬ IsUnimodalPoly (21 + 7 * X + 19 * X ^ 2 + 6 * X ^ 3 + 4 * X ^ 4 :
      Polynomial ℤ) :=
  not_isUnimodalPoly_of_two_le_polyOscillations polyOscillations_example_two.ge

/-- The degree-$5$ polynomial $8 + 6X + 160X^2 + 28X^3 + 16X^4 + 11X^5 \in \mathbb{Z}[X]$ has
oscillation number $\eta = 2$. -/
theorem polyOscillations_example_three :
    polyOscillations (8 + 6 * X + 160 * X ^ 2 + 28 * X ^ 3 + 16 * X ^ 4 + 11 * X ^ 5 :
      Polynomial ℤ) = 2 := by
  set p : Polynomial ℤ := 8 + 6 * X + 160 * X ^ 2 + 28 * X ^ 3 + 16 * X ^ 4 + 11 * X ^ 5
  have hdeg : p.natDegree = 5 := by dsimp [p]; compute_degree!
  have hc0 : p.coeff 0 = 8 := by simp [p]
  have hc1 : p.coeff 1 = 6 := by simp [p, coeff_X, coeff_X_pow]
  have hc2 : p.coeff 2 = 160 := by simp [p, coeff_X, coeff_X_pow]
  have hc3 : p.coeff 3 = 28 := by simp [p, coeff_X, coeff_X_pow]
  have hc4 : p.coeff 4 = 16 := by simp [p, coeff_X, coeff_X_pow]
  have hc5 : p.coeff 5 = 11 := by simp [p, coeff_X, coeff_X_pow]
  rw [polyOscillations_def, hdeg, show List.range 5 = [0, 1, 2, 3, 4] from rfl]
  simp [hc0, hc1, hc2, hc3, hc4, hc5, adjDirectionChanges]

/-- The degree-$5$ polynomial $8 + 6X + 160X^2 + 28X^3 + 16X^4 + 11X^5 \in \mathbb{Z}[X]$ is not
unimodal. -/
theorem not_isUnimodalPoly_example_three :
    ¬ IsUnimodalPoly (8 + 6 * X + 160 * X ^ 2 + 28 * X ^ 3 + 16 * X ^ 4 + 11 * X ^ 5 :
      Polynomial ℤ) :=
  not_isUnimodalPoly_of_two_le_polyOscillations polyOscillations_example_three.ge

end Oscillations

/-! ### 6. Sparse-Polynomial Criteria, Monomials, and Two-Term Polynomials -/

section SparseCriteria

/-- An explicit internal zero $i < j < k$ with $0 < a_i$, $a_j = 0$, and $0 < a_k$ refutes
`HasNoInternalZerosPoly`. -/
theorem not_hasNoInternalZerosPoly_of_internal_zero {R : Type*} [Semiring R] [Preorder R]
    {p : Polynomial R} {i j k : ℕ} (hij : i < j) (hjk : j < k)
    (hi : 0 < p.coeff i) (hj : p.coeff j = 0) (hk : 0 < p.coeff k) :
    ¬ HasNoInternalZerosPoly p := by
  intro hnoz
  exact ne_of_gt (hasNoInternalZerosPoly_iff_forall_nat.mp hnoz hij.le hjk.le hi hk) hj

/-- An explicit internal zero $i < j < k$ with $0 < a_i$, $a_j = 0$, and $0 < a_k$ refutes
unimodality (`IsUnimodalPoly`). -/
theorem not_isUnimodalPoly_of_internal_zero {R : Type*} [Semiring R] [Preorder R]
    {p : Polynomial R} {i j k : ℕ} (hij : i < j) (hjk : j < k)
    (hi : 0 < p.coeff i) (hj : p.coeff j = 0) (hk : 0 < p.coeff k) :
    ¬ IsUnimodalPoly p := by
  intro huni
  obtain ⟨m, _, hleft, hright⟩ := isUnimodalPoly_iff_exists_mode.mp huni
  have hkd : k ≤ p.natDegree := p.le_natDegree_of_ne_zero (ne_of_gt hk)
  rcases le_or_gt j m with hjm | hmj
  · exact (hi.trans_le (hj ▸ hleft i j hij.le hjm)).false
  · exact (hk.trans_le (hj ▸ hright j k hmj.le hjk.le hkd)).false

/-- If $p \in \mathbb{Z}[X]$ has nonnegative coefficients and an explicit internal zero
$i < j < k$ ($0 < a_i$, $a_j = 0$, $0 < a_k$), then $p$ has a non-real complex root. -/
theorem exists_complex_root_of_internal_zero {p : Polynomial ℤ}
    (hp0 : ∀ n, 0 ≤ p.coeff n) {i j k : ℕ} (hij : i < j) (hjk : j < k)
    (hi : 0 < p.coeff i) (hj : p.coeff j = 0) (hk : 0 < p.coeff k) :
    ∃ z : ℂ, Polynomial.aeval z p = 0 ∧ z.im ≠ 0 :=
  exists_complex_root_of_not_hasNoInternalZerosPoly hp0
    (not_hasNoInternalZerosPoly_of_internal_zero hij hjk hi hj hk)

/-- Combined internal-zero obstruction for nonnegative integer polynomials: an internal zero
$i < j < k$ simultaneously refutes `HasNoInternalZerosPoly`, refutes `IsUnimodalPoly`, and forces
the existence of a non-real complex root. -/
theorem internal_zero_obstructions {p : Polynomial ℤ}
    (hp0 : ∀ n, 0 ≤ p.coeff n) {i j k : ℕ} (hij : i < j) (hjk : j < k)
    (hi : 0 < p.coeff i) (hj : p.coeff j = 0) (hk : 0 < p.coeff k) :
    ¬ HasNoInternalZerosPoly p ∧ ¬ IsUnimodalPoly p ∧
      (∃ z : ℂ, Polynomial.aeval z p = 0 ∧ z.im ≠ 0) :=
  ⟨not_hasNoInternalZerosPoly_of_internal_zero hij hjk hi hj hk,
    not_isUnimodalPoly_of_internal_zero hij hjk hi hj hk,
    exists_complex_root_of_internal_zero hp0 hij hjk hi hj hk⟩

/-- Sparse log-concavity criterion for nonnegative polynomials: if $a_k a_{k + 2} \le a_{k + 1}^2$
holds whenever both $a_k \ne 0$ and $a_{k + 2} \ne 0$, then $p$ is log-concave. -/
theorem isLogConcavePoly_of_nonneg_of_no_gap_two {R : Type*} [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] {p : Polynomial R} (hp0 : ∀ k, 0 ≤ p.coeff k)
    (h : ∀ a, p.coeff a ≠ 0 → p.coeff (a + 2) ≠ 0 →
      p.coeff a * p.coeff (a + 2) ≤ p.coeff (a + 1) ^ 2) :
    IsLogConcavePoly p := by
  rw [isLogConcavePoly_iff_forall_le]
  intro a _
  by_cases ha : p.coeff a = 0
  · rw [ha, zero_mul]; exact pow_nonneg (hp0 (a + 1)) 2
  · by_cases ha2 : p.coeff (a + 2) = 0
    · rw [ha2, mul_zero]; exact pow_nonneg (hp0 (a + 1)) 2
    · exact h a ha ha2

/-- Support-gap log-concavity criterion: if no two nonzero coefficients of $p$ occur at degrees
differing by $2$, then $p$ is log-concave. -/
theorem isLogConcavePoly_of_support_diff_ne_two {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {p : Polynomial R}
    (h : ∀ a, p.coeff a ≠ 0 → p.coeff (a + 2) = 0) :
    IsLogConcavePoly p := by
  rw [isLogConcavePoly_iff_forall_le]
  intro a _
  by_cases ha : p.coeff a = 0
  · rw [ha, zero_mul]; exact sq_nonneg _
  · rw [h a ha, mul_zero]; exact sq_nonneg _

/-- Set-support wrapper for `isLogConcavePoly_of_support_diff_ne_two`: if all nonzero
coefficients of $p$ lie in $S \subseteq \mathbb{N}$ and $a \in S \implies a + 2 \notin S$, then
$p$ is log-concave. -/
theorem isLogConcavePoly_of_support_subset {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {p : Polynomial R} {S : Set ℕ}
    (hsupp : ∀ k, p.coeff k ≠ 0 → k ∈ S) (hgap : ∀ a ∈ S, a + 2 ∉ S) :
    IsLogConcavePoly p :=
  isLogConcavePoly_of_support_diff_ne_two fun a ha ↦
    by_contra fun ha2 ↦ hgap a (hsupp a ha) (hsupp (a + 2) ha2)

/-- Degree-gap-$2$ obstruction to log-concavity: if $0 < a_k$, $a_{k + 1} = 0$, and
$0 < a_{k + 2}$, then $p$ is not log-concave. -/
theorem not_isLogConcavePoly_of_gap_two {R : Type*} [CommSemiring R] [LinearOrder R]
    [IsStrictOrderedRing R] {p : Polynomial R} {a : ℕ}
    (ha0 : 0 < p.coeff a) (ha1 : p.coeff (a + 1) = 0) (ha2 : 0 < p.coeff (a + 2)) :
    ¬ IsLogConcavePoly p := by
  intro hlc
  have had : a + 2 ≤ p.natDegree := p.le_natDegree_of_ne_zero (ne_of_gt ha2)
  have hineq := isLogConcavePoly_iff_forall_le.mp hlc a had
  rw [ha1, zero_pow (by omega)] at hineq
  exact (mul_pos ha0 ha2).not_ge hineq

/-- Every nonnegative monomial $c X^a$ ($0 \le c$) is unimodal. -/
theorem isUnimodalPoly_C_mul_X_pow {R : Type*} [Semiring R] [Preorder R] {c : R}
    (hc : 0 ≤ c) (a : ℕ) :
    IsUnimodalPoly (C c * X ^ a) := by
  classical
  by_cases hc0 : c = 0
  · subst hc0; simpa using isUnimodalPoly_zero (R := R)
  · rw [C_mul_X_pow_eq_monomial, isUnimodalPoly_iff_exists_mode, natDegree_monomial_eq a hc0]
    refine ⟨a, le_rfl, fun i j hij hja ↦ ?_, fun i j hai hij hja ↦ ?_⟩
    · simp only [coeff_monomial, Finsupp.single_apply]
      split_ifs with hi hj hj <;> first | exact le_rfl | exact hc | omega
    · have hij_eq : j = i := by omega
      rw [hij_eq]

/-- Every monomial $c X^a$ has no internal zeros. -/
theorem hasNoInternalZerosPoly_C_mul_X_pow {R : Type*} [Semiring R] [Preorder R] (c : R)
    (a : ℕ) :
    HasNoInternalZerosPoly (C c * X ^ a) := by
  rw [hasNoInternalZerosPoly_iff_forall_nat, C_mul_X_pow_eq_monomial]
  intro i j k hij hjk hi hk
  simp only [coeff_monomial, Finsupp.single_apply] at hi hk ⊢
  split_ifs at hi with hia
  · split_ifs at hk with hka
    · have hja : a = j := by omega
      split_ifs
      exact hi
    · exact absurd hk (lt_irrefl 0)
  · exact absurd hi (lt_irrefl 0)

/-- Every monomial $c X^a$ over a linearly ordered integral domain is log-concave. -/
theorem isLogConcavePoly_C_mul_X_pow {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (c : R) (a : ℕ) :
    IsLogConcavePoly (C c * X ^ a) := by
  refine isLogConcavePoly_of_support_subset (S := {a}) ?_ fun x hx hmem ↦ ?_
  · intro k hk
    simp only [C_mul_X_pow_eq_monomial, coeff_monomial, Finsupp.single_apply] at hk
    split_ifs at hk with hka
    · exact hka.symm
    · exact absurd rfl hk
  · simp only [Set.mem_singleton_iff] at hx hmem
    omega

/-- Weighted two-term unimodality characterization: for $a < b$ and $0 < c, d$ over a linearly
ordered semiring, $c X^a + d X^b$ is unimodal if and only if $b = a + 1$. -/
theorem isUnimodalPoly_C_mul_X_pow_add_C_mul_X_pow_iff {R : Type*} [Semiring R] [LinearOrder R]
    {c d : R} (hc : 0 < c) (hd : 0 < d) {a b : ℕ} (hab : a < b) :
    IsUnimodalPoly (C c * X ^ a + C d * X ^ b) ↔ b = a + 1 := by
  set p : Polynomial R := C c * X ^ a + C d * X ^ b
  have hcoeff : ∀ k, p.coeff k = (if k = a then c else 0) + (if k = b then d else 0) := fun k ↦ by
    simp [p, C_mul_X_pow_eq_monomial, coeff_monomial, Finsupp.single_apply, eq_comm]
  refine ⟨fun huni ↦ ?_, fun hb ↦ ?_⟩
  · by_contra hne
    have ha_pos : 0 < p.coeff a := by simp [hcoeff, show a ≠ b by omega, hc]
    have ha1_0 : p.coeff (a + 1) = 0 := by simp [hcoeff, show a + 1 ≠ b by omega]
    have hb_pos : 0 < p.coeff b := by simp [hcoeff, show b ≠ a by omega, hd]
    exact not_isUnimodalPoly_of_internal_zero (Nat.lt_succ_self a) (by omega)
      ha_pos ha1_0 hb_pos huni
  · subst hb
    have hdeg : p.natDegree = a + 1 := by
      apply le_antisymm
      · refine natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
        simp [hcoeff, show n ≠ a by omega, show n ≠ a + 1 by omega]
      · refine p.le_natDegree_of_ne_zero ?_
        simp [hcoeff, ne_of_gt hd]
    rw [isUnimodalPoly_iff_exists_mode, hdeg]
    rcases le_total c d with hcd | hdc
    · refine ⟨a + 1, le_rfl, fun i j hij hja1 ↦ ?_, fun i j hai hij hja1 ↦ ?_⟩ <;>
      · rw [hcoeff, hcoeff]
        split_ifs <;> try simp only [add_zero, zero_add]
        all_goals first | exact le_rfl | exact hc.le | exact hd.le | exact hcd | omega
    · refine ⟨a, Nat.le_succ a, fun i j hij hja ↦ ?_, fun i j hai hij hja1 ↦ ?_⟩ <;>
      · rw [hcoeff, hcoeff]
        split_ifs <;> try simp only [add_zero, zero_add]
        all_goals first | exact le_rfl | exact hc.le | exact hd.le | exact hdc | omega

/-- Weighted two-term log-concavity characterization: for $a < b$ and $0 < c, d$ over a linearly
ordered integral domain, $c X^a + d X^b$ is log-concave if and only if $b \ne a + 2$. -/
theorem isLogConcavePoly_C_mul_X_pow_add_C_mul_X_pow_iff {R : Type*} [CommRing R]
    [LinearOrder R] [IsStrictOrderedRing R] {c d : R} (hc : 0 < c) (hd : 0 < d)
    {a b : ℕ} (hab : a < b) :
    IsLogConcavePoly (C c * X ^ a + C d * X ^ b) ↔ b ≠ a + 2 := by
  set p : Polynomial R := C c * X ^ a + C d * X ^ b
  have hcoeff : ∀ k, p.coeff k = (if k = a then c else 0) + (if k = b then d else 0) := fun k ↦ by
    simp [p, C_mul_X_pow_eq_monomial, coeff_monomial, Finsupp.single_apply, eq_comm]
  refine ⟨fun hlc hb ↦ ?_, fun hne ↦ ?_⟩
  · subst hb
    have ha0 : 0 < p.coeff a := by simp [hcoeff, hc]
    have ha1 : p.coeff (a + 1) = 0 := by simp [hcoeff]
    have ha2 : 0 < p.coeff (a + 2) := by simp [hcoeff, hd]
    exact not_isLogConcavePoly_of_gap_two ha0 ha1 ha2 hlc
  · refine isLogConcavePoly_of_support_subset (S := {a, b}) ?_ fun x hx hmem ↦ ?_
    · intro k hk
      rw [hcoeff] at hk
      by_contra hnot
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
      simp [hnot.1, hnot.2] at hk
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hmem
      rcases hx with rfl | rfl <;> rcases hmem with h1 | h2 <;> omega

/-- Two-term unimodality characterization over $\mathbb{Z}$: for $a < b$, the polynomial
$X^a + X^b \in \mathbb{Z}[X]$ is unimodal if and only if $b = a + 1$. -/
theorem isUnimodalPoly_X_pow_add_X_pow_iff {a b : ℕ} (hab : a < b) :
    IsUnimodalPoly (X ^ a + X ^ b : Polynomial ℤ) ↔ b = a + 1 := by
  simpa using isUnimodalPoly_C_mul_X_pow_add_C_mul_X_pow_iff
    (c := (1 : ℤ)) (d := (1 : ℤ)) zero_lt_one zero_lt_one hab

/-- Two-term log-concavity characterization over $\mathbb{Z}$: for $a < b$, the polynomial
$X^a + X^b \in \mathbb{Z}[X]$ is log-concave if and only if $b \ne a + 2$. -/
theorem isLogConcavePoly_X_pow_add_X_pow_iff {a b : ℕ} (hab : a < b) :
    IsLogConcavePoly (X ^ a + X ^ b : Polynomial ℤ) ↔ b ≠ a + 2 := by
  simpa using isLogConcavePoly_C_mul_X_pow_add_C_mul_X_pow_iff
    (c := (1 : ℤ)) (d := (1 : ℤ)) zero_lt_one zero_lt_one hab

/-- Whenever $a + 1 < b$, the two-term polynomial $X^a + X^b \in \mathbb{Z}[X]$ possesses a
non-real complex root. -/
theorem exists_complex_root_X_pow_add_X_pow_of_lt {a b : ℕ} (hab : a + 1 < b) :
    ∃ z : ℂ, Polynomial.aeval z (X ^ a + X ^ b : Polynomial ℤ) = 0 ∧ z.im ≠ 0 := by
  set p : Polynomial ℤ := X ^ a + X ^ b
  have hcoeff : ∀ k, p.coeff k = (if k = a then 1 else 0) + (if k = b then 1 else 0) := fun k ↦ by
    simp [p, coeff_X_pow]
  refine exists_complex_root_of_internal_zero (p := p) (fun k ↦ ?_)
    (Nat.lt_succ_self a) hab ?_ ?_ ?_
  · rw [hcoeff]; split_ifs <;> omega
  · simp [hcoeff, show a ≠ b by omega]
  · simp [hcoeff, show a + 1 ≠ b by omega]
  · simp [hcoeff, show b ≠ a by omega]

end SparseCriteria

end Papers.arxiv_2401_02559
