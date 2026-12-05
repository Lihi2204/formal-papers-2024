module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno De Paula Miranda, Jean Lelis, "On the
   Exceptional Sets of $p$-adic Transcendental Analytic Functions", arXiv:2407.13015v1,
   https://arxiv.org/abs/2407.13015v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_13015.Defs
public import TauCeti.FieldTheory.Minpoly.Primitive

import Mathlib.Algebra.AlgebraicCard
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.FieldTheory.Minpoly.Field

/-!
# Block-Series Basis for Theorem 1 of `arxiv-2407.13015`

Shared block-polynomial enumeration (`polySeq`), product polynomials (`QSeq`), degrees (`NSeq`),
block offsets (`ωSeq`), and sparse block power series (`blockSeries`) used to construct both the
entire series $h$ and the radius-$\rho$ series $g$ in the proof of Theorem 1 of
`arXiv:2407.13015`.

## Main declarations

* `Papers.«arxiv-2407.13015».polySeq`: enumeration of primitive minimal polynomials of elements in
  $S \subseteq \overline{\mathbb{Q}}$ starting with `Polynomial.X`.
* `Papers.«arxiv-2407.13015».QSeq`, `Papers.«arxiv-2407.13015».NSeq`,
  `Papers.«arxiv-2407.13015».ωSeq`: cumulative products $\prod_{k \le n} P_k$, degrees, and block
  starting indices.
* `Papers.«arxiv-2407.13015».blockSeries`: block-structured series
  $1 + \sum_{n=0}^{\infty} p^{e_n} z^{\omega_n} Q_n(z)$.

## Source correspondence

* `main.tex:349-383`: polynomial enumeration `P_k`, partial sums, and algebraicity on `S`.
* `main.tex:430-446`: block-structured representation shared with `g`.
-/

public section

open scoped Topology
open Finset Polynomial PowerSeries

namespace Papers.arxiv_2407_13015

section BlockBasis

variable {p : ℕ} [Fact p.Prime]

/-- Diagonalization showing `ℕ → Bool` is uncountable. -/
theorem not_countable_nat_bool : ¬Countable (ℕ → Bool) := by
  intro hc
  obtain ⟨f, hf⟩ := @exists_surjective_nat (ℕ → Bool) ⟨fun _ ↦ false⟩ hc
  obtain ⟨n, hn⟩ := hf fun m ↦ !(f m m)
  have h := congrFun hn n
  simp at h

/-- For nonzero `z : ℤ`, `‖(z : ℂ_[p])‖ = (p : ℝ) ^ (-(padicValInt p z : ℤ))`. -/
theorem norm_intCast_eq_zpow_neg_padicValInt {z : ℤ} (hz : z ≠ 0) :
    ‖(z : ℂ_[p])‖ = (p : ℝ) ^ (-(padicValInt p z : ℤ)) := by
  have hq : (z : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hz
  have h1 : ‖(z : ℂ_[p])‖ = ‖((z : ℚ) : ℂ_[p])‖ := by norm_cast
  rw [h1, norm_ratCast_eq_padic, Padic.eq_padicNorm, padicNorm.eq_zpow_of_ne_zero hq,
    padicValRat.of_int]
  push_cast
  rfl

private lemma exists_polySeq (S : Set ℂ_[p]) (hS0 : (0 : ℂ_[p]) ∈ S)
    (hS_alg : ∀ α ∈ S, IsAlgebraic ℚ α) :
    ∃ P : ℕ → ℤ[X], P 0 = Polynomial.X ∧
      (∀ k, ∃ α ∈ S, P k = TauCeti.primitiveMinpoly α) ∧
      (∀ α ∈ S, ∃ k, P k = TauCeti.primitiveMinpoly α) := by
  classical
  let P_S : Set ℤ[X] := {Q : ℤ[X] | ∃ α ∈ S, Q = TauCeti.primitiveMinpoly α}
  have hX0 : (Polynomial.X : ℤ[X]) = TauCeti.primitiveMinpoly (0 : ℂ_[p]) := by
    have h0 := TauCeti.primitiveMinpoly_ratCast (F := ℂ_[p]) 0
    simpa using h0.symm
  have hX_mem : (Polynomial.X : ℤ[X]) ∈ P_S := ⟨0, hS0, hX0⟩
  have hS_cnt : S.Countable :=
    (Algebraic.countable ℚ ℂ_[p]).mono fun _ hx ↦ hS_alg _ hx
  have hPS_cnt : P_S.Countable := by
    refine (hS_cnt.image (TauCeti.primitiveMinpoly (F := ℂ_[p]))).mono ?_
    rintro Q ⟨α, hα, rfl⟩
    exact ⟨α, hα, rfl⟩
  have : Countable P_S := hPS_cnt.to_subtype
  have : Nonempty P_S := ⟨⟨Polynomial.X, hX_mem⟩⟩
  obtain ⟨u, hu⟩ := exists_surjective_nat P_S
  refine ⟨fun n ↦ match n with | 0 => Polynomial.X | k + 1 => (u k).1, rfl, ?_, ?_⟩
  · intro k
    cases k with
    | zero => exact ⟨0, hS0, hX0⟩
    | succ m => exact (u m).2
  · intro α hα
    obtain ⟨m, hm⟩ := hu ⟨TauCeti.primitiveMinpoly α, ⟨α, hα, rfl⟩⟩
    exact ⟨m + 1, congrArg Subtype.val hm⟩

/-- Sequence enumerating primitive minimal polynomials of elements of `S`, with `polySeq 0 = X`. -/
noncomputable def polySeq (S : Set ℂ_[p]) (hS0 : (0 : ℂ_[p]) ∈ S)
    (hS_alg : ∀ α ∈ S, IsAlgebraic ℚ α) : ℕ → ℤ[X] :=
  Classical.choose (exists_polySeq S hS0 hS_alg)

/-- The zeroth polynomial in `polySeq` is `X`. -/
lemma polySeq_zero (S : Set ℂ_[p]) (hS0 : (0 : ℂ_[p]) ∈ S)
    (hS_alg : ∀ α ∈ S, IsAlgebraic ℚ α) :
    polySeq S hS0 hS_alg 0 = Polynomial.X :=
  (Classical.choose_spec (exists_polySeq S hS0 hS_alg)).1

/-- Every polynomial in `polySeq S` is the primitive minimal polynomial of some `α ∈ S`. -/
lemma polySeq_mem (S : Set ℂ_[p]) (hS0 : (0 : ℂ_[p]) ∈ S)
    (hS_alg : ∀ α ∈ S, IsAlgebraic ℚ α) (k : ℕ) :
    ∃ α ∈ S, polySeq S hS0 hS_alg k = TauCeti.primitiveMinpoly α :=
  (Classical.choose_spec (exists_polySeq S hS0 hS_alg)).2.1 k

/-- Every `α ∈ S` has its primitive minimal polynomial appearing in `polySeq S`. -/
lemma polySeq_surj (S : Set ℂ_[p]) (hS0 : (0 : ℂ_[p]) ∈ S)
    (hS_alg : ∀ α ∈ S, IsAlgebraic ℚ α) {α : ℂ_[p]} (hα : α ∈ S) :
    ∃ k : ℕ, polySeq S hS0 hS_alg k = TauCeti.primitiveMinpoly α :=
  (Classical.choose_spec (exists_polySeq S hS0 hS_alg)).2.2 α hα

/-- Every polynomial in `polySeq S` is primitive over `ℤ`. -/
lemma polySeq_isPrimitive (S : Set ℂ_[p]) (hS0 : (0 : ℂ_[p]) ∈ S)
    (hS_alg : ∀ α ∈ S, IsAlgebraic ℚ α) (k : ℕ) :
    (polySeq S hS0 hS_alg k).IsPrimitive := by
  obtain ⟨α, _, hα⟩ := polySeq_mem S hS0 hS_alg k
  rw [hα]
  exact TauCeti.isPrimitive_primitiveMinpoly α

/-- Every polynomial in `polySeq S` is nonzero. -/
lemma polySeq_ne_zero (S : Set ℂ_[p]) (hS0 : (0 : ℂ_[p]) ∈ S)
    (hS_alg : ∀ α ∈ S, IsAlgebraic ℚ α) (k : ℕ) :
    polySeq S hS0 hS_alg k ≠ 0 :=
  (polySeq_isPrimitive S hS0 hS_alg k).ne_zero

/-- Every polynomial in `polySeq S` has degree at least `1`. -/
lemma one_le_natDegree_polySeq (S : Set ℂ_[p]) (hS0 : (0 : ℂ_[p]) ∈ S)
    (hS_alg : ∀ α ∈ S, IsAlgebraic ℚ α) (k : ℕ) :
    1 ≤ (polySeq S hS0 hS_alg k).natDegree := by
  obtain ⟨α, hαS, hα⟩ := polySeq_mem S hS0 hS_alg k
  rw [hα, TauCeti.natDegree_primitiveMinpoly]
  exact minpoly.natDegree_pos (hS_alg α hαS).isIntegral

/-- Cumulative product polynomial `∏ k ≤ n, P k`. -/
noncomputable def QSeq (P : ℕ → ℤ[X]) (n : ℕ) : ℤ[X] :=
  ∏ k ∈ Finset.range (n + 1), P k

/-- Definitional characterization of `QSeq`. -/
lemma QSeq_def (P : ℕ → ℤ[X]) (n : ℕ) :
    QSeq P n = ∏ k ∈ Finset.range (n + 1), P k := by
  rfl

/-- Degree of the cumulative product polynomial `QSeq P n`. -/
noncomputable def NSeq (P : ℕ → ℤ[X]) (n : ℕ) : ℕ :=
  (QSeq P n).natDegree

/-- Definitional characterization of `NSeq`. -/
lemma NSeq_def (P : ℕ → ℤ[X]) (n : ℕ) : NSeq P n = (QSeq P n).natDegree := by
  rfl

/-- Block starting shift `ωSeq P n`, chosen so blocks `[ω_n + 1, ω_n + N_n]` are disjoint. -/
noncomputable def ωSeq (P : ℕ → ℤ[X]) : ℕ → ℕ
  | 0 => 1
  | n + 1 => ωSeq P n + NSeq P (n + 1) + 1

/-- Base case `ωSeq P 0 = 1`. -/
@[simp]
lemma ωSeq_zero (P : ℕ → ℤ[X]) : ωSeq P 0 = 1 := by
  rfl

/-- Recursion step `ωSeq P (n + 1) = ωSeq P n + NSeq P (n + 1) + 1`. -/
@[simp]
lemma ωSeq_succ (P : ℕ → ℤ[X]) (n : ℕ) :
    ωSeq P (n + 1) = ωSeq P n + NSeq P (n + 1) + 1 := by
  rfl

/-- `QSeq P n` is primitive whenever each `P k` is primitive. -/
lemma QSeq_isPrimitive {P : ℕ → ℤ[X]} (hP : ∀ k, (P k).IsPrimitive) (n : ℕ) :
    (QSeq P n).IsPrimitive := by
  rw [QSeq_def]
  induction n with
  | zero => simpa using hP 0
  | succ k ih =>
      rw [Finset.prod_range_succ]
      exact ih.mul (hP (k + 1))

/-- `QSeq P n` is nonzero whenever each `P k` is primitive. -/
lemma QSeq_ne_zero {P : ℕ → ℤ[X]} (hP : ∀ k, (P k).IsPrimitive) (n : ℕ) :
    QSeq P n ≠ 0 :=
  (QSeq_isPrimitive hP n).ne_zero

/-- The constant coefficient of `QSeq P n` vanishes when `P 0 = X`. -/
lemma QSeq_coeff_zero {P : ℕ → ℤ[X]} (hP0 : P 0 = Polynomial.X) (n : ℕ) :
    (QSeq P n).coeff 0 = 0 := by
  have hdvd : Polynomial.X ∣ QSeq P n := by
    rw [← hP0, QSeq_def]
    exact Finset.dvd_prod_of_mem P (Finset.mem_range.mpr (Nat.zero_lt_succ n))
  obtain ⟨R, hR⟩ := hdvd
  rw [hR, Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, zero_mul]

/-- The degree `NSeq P n` equals the sum of degrees of `P 0, ..., P n`. -/
lemma NSeq_eq_sum {P : ℕ → ℤ[X]} (hP : ∀ k, P k ≠ 0) (n : ℕ) :
    NSeq P n = ∑ k ∈ Finset.range (n + 1), (P k).natDegree := by
  rw [NSeq_def, QSeq_def]
  exact Polynomial.natDegree_prod _ _ (fun k _ ↦ hP k)

/-- Lower bound `n + 1 ≤ NSeq P n`. -/
lemma succ_le_NSeq {P : ℕ → ℤ[X]} (hP : ∀ k, P k ≠ 0)
    (hdeg : ∀ k, 1 ≤ (P k).natDegree) (n : ℕ) :
    n + 1 ≤ NSeq P n := by
  rw [NSeq_eq_sum hP n]
  calc n + 1 = ∑ _ ∈ Finset.range (n + 1), 1 := by simp
    _ ≤ ∑ k ∈ Finset.range (n + 1), (P k).natDegree := Finset.sum_le_sum fun k _ ↦ hdeg k

/-- Strict monotonicity step for `NSeq`. -/
lemma NSeq_lt_NSeq_succ {P : ℕ → ℤ[X]} (hP : ∀ k, P k ≠ 0)
    (hdeg : ∀ k, 1 ≤ (P k).natDegree) (n : ℕ) :
    NSeq P n < NSeq P (n + 1) := by
  rw [NSeq_eq_sum hP (n + 1), Finset.sum_range_succ, ← NSeq_eq_sum hP n]
  have := hdeg (n + 1)
  omega

/-- Monotonicity of `NSeq`. -/
lemma NSeq_mono {P : ℕ → ℤ[X]} (hP : ∀ k, P k ≠ 0)
    (hdeg : ∀ k, 1 ≤ (P k).natDegree) : Monotone (NSeq P) :=
  monotone_nat_of_le_succ fun n ↦ (NSeq_lt_NSeq_succ hP hdeg n).le

/-- Bound `NSeq P n ≤ ωSeq P n`. -/
lemma NSeq_le_ωSeq (P : ℕ → ℤ[X]) (hP0 : P 0 = Polynomial.X) (n : ℕ) :
    NSeq P n ≤ ωSeq P n := by
  cases n with
  | zero => simp [NSeq_def, QSeq_def, hP0]
  | succ k => simp only [ωSeq_succ]; omega

/-- Lower bound `n + 1 ≤ ωSeq P n`. -/
lemma succ_le_ωSeq {P : ℕ → ℤ[X]} (hP0 : P 0 = Polynomial.X)
    (hP : ∀ k, P k ≠ 0) (hdeg : ∀ k, 1 ≤ (P k).natDegree) (n : ℕ) :
    n + 1 ≤ ωSeq P n :=
  (succ_le_NSeq hP hdeg n).trans (NSeq_le_ωSeq P hP0 n)

/-- Strict separation `ωSeq P n + NSeq P n < ωSeq P (n + 1)` between consecutive blocks. -/
lemma ωSeq_add_NSeq_lt_succ {P : ℕ → ℤ[X]} (hP : ∀ k, P k ≠ 0)
    (hdeg : ∀ k, 1 ≤ (P k).natDegree) (n : ℕ) :
    ωSeq P n + NSeq P n < ωSeq P (n + 1) := by
  have hlt := NSeq_lt_NSeq_succ hP hdeg n
  rw [ωSeq_succ]
  omega

/-- `ωSeq P` is strictly increasing. -/
lemma ωSeq_strictMono (P : ℕ → ℤ[X]) : StrictMono (ωSeq P) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  rw [ωSeq_succ]
  omega

/-- Blocks `[ωSeq P n + 1, ωSeq P n + NSeq P n]` are pairwise disjoint. -/
lemma block_unique {P : ℕ → ℤ[X]} (hP : ∀ k, P k ≠ 0)
    (hdeg : ∀ k, 1 ≤ (P k).natDegree) {m n j : ℕ}
    (hm1 : ωSeq P m + 1 ≤ j) (hm2 : j ≤ ωSeq P m + NSeq P m)
    (hn1 : ωSeq P n + 1 ≤ j) (hn2 : j ≤ ωSeq P n + NSeq P n) : m = n := by
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · have hstep : ωSeq P m + NSeq P m < ωSeq P (m + 1) := ωSeq_add_NSeq_lt_succ hP hdeg m
    have hmon : ωSeq P (m + 1) ≤ ωSeq P n := (ωSeq_strictMono P).monotone hlt
    omega
  · rfl
  · have hstep : ωSeq P n + NSeq P n < ωSeq P (n + 1) := ωSeq_add_NSeq_lt_succ hP hdeg n
    have hmon : ωSeq P (n + 1) ≤ ωSeq P m := (ωSeq_strictMono P).monotone hgt
    omega

/-- Ultrametric upper bound `‖QSeq P n (z)‖ ≤ max (‖z‖ ^ NSeq P n) 1`. -/
lemma norm_aeval_QSeq_le (P : ℕ → ℤ[X]) (n : ℕ) (z : ℂ_[p]) :
    ‖Polynomial.aeval z (QSeq P n)‖ ≤ max (‖z‖ ^ NSeq P n) 1 := by
  rw [Polynomial.aeval_eq_sum_range]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi ↦ ?_
  have hi_le : i ≤ NSeq P n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [zsmul_eq_mul, norm_mul, norm_pow]
  have hc : ‖((QSeq P n).coeff i : ℂ_[p])‖ ≤ 1 := norm_intCast_le_one _
  have hz : ‖z‖ ^ i ≤ max (‖z‖ ^ NSeq P n) 1 := by
    rcases le_total ‖z‖ 1 with h1 | h1
    · exact (pow_le_one₀ (norm_nonneg z) h1).trans (le_max_right _ _)
    · exact (pow_le_pow_right₀ h1 hi_le).trans (le_max_left _ _)
  calc ‖((QSeq P n).coeff i : ℂ_[p])‖ * ‖z‖ ^ i
      ≤ 1 * ‖z‖ ^ i := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = ‖z‖ ^ i := one_mul _
    _ ≤ max (‖z‖ ^ NSeq P n) 1 := hz

/-- Ultrametric upper bound `‖z ^ ω_n * Q_n(z)‖ ≤ max (‖z‖ ^ (2 * ω_n)) 1`. -/
lemma norm_pow_mul_aeval_QSeq_le {P : ℕ → ℤ[X]} (hP0 : P 0 = Polynomial.X)
    (n : ℕ) (z : ℂ_[p]) :
    ‖z ^ ωSeq P n * Polynomial.aeval z (QSeq P n)‖ ≤ max (‖z‖ ^ (2 * ωSeq P n)) 1 := by
  rw [norm_mul, norm_pow]
  have hQ := norm_aeval_QSeq_le (p := p) P n z
  rcases le_total ‖z‖ 1 with h1 | h1
  · have hpow : ‖z‖ ^ ωSeq P n ≤ 1 := pow_le_one₀ (norm_nonneg z) h1
    have hmax : max (‖z‖ ^ NSeq P n) 1 = 1 :=
      max_eq_right (pow_le_one₀ (norm_nonneg z) h1)
    calc ‖z‖ ^ ωSeq P n * ‖Polynomial.aeval z (QSeq P n)‖
        ≤ 1 * 1 := mul_le_mul hpow (hQ.trans_eq hmax) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
      _ ≤ max (‖z‖ ^ (2 * ωSeq P n)) 1 := le_max_right _ _
  · have hN : ‖z‖ ^ NSeq P n ≤ ‖z‖ ^ ωSeq P n :=
      pow_le_pow_right₀ h1 (NSeq_le_ωSeq P hP0 n)
    have h1pow : 1 ≤ ‖z‖ ^ NSeq P n := one_le_pow₀ h1
    have hmax : max (‖z‖ ^ NSeq P n) 1 = ‖z‖ ^ NSeq P n := max_eq_left h1pow
    calc ‖z‖ ^ ωSeq P n * ‖Polynomial.aeval z (QSeq P n)‖
        ≤ ‖z‖ ^ ωSeq P n * ‖z‖ ^ NSeq P n :=
          mul_le_mul_of_nonneg_left (hQ.trans_eq hmax) (by positivity)
      _ ≤ ‖z‖ ^ ωSeq P n * ‖z‖ ^ ωSeq P n :=
          mul_le_mul_of_nonneg_left hN (by positivity)
      _ = ‖z‖ ^ (2 * ωSeq P n) := by rw [← pow_add, two_mul]
      _ ≤ max (‖z‖ ^ (2 * ωSeq P n)) 1 := le_max_left _ _

/-- Sparse block power series `1 + ∑_{n=0}^∞ p^{e n} z^{ω_n} Q_n(z)`. -/
noncomputable def blockSeries (P : ℕ → ℤ[X]) (e : ℕ → ℤ) : PowerSeries ℂ_[p] :=
  PowerSeries.mk fun j ↦
    if j = 0 then 1
    else by
      classical
      exact if h : ∃ n, ωSeq P n + 1 ≤ j ∧ j ≤ ωSeq P n + NSeq P n then
        let n := Nat.find h
        (p : ℂ_[p]) ^ e n * ((QSeq P n).coeff (j - ωSeq P n) : ℂ_[p])
      else 0

/-- The constant coefficient of `blockSeries P e` is `1`. -/
@[simp]
lemma blockSeries_coeff_zero (P : ℕ → ℤ[X]) (e : ℕ → ℤ) :
    (blockSeries (p := p) P e).coeff 0 = 1 := by
  simp [blockSeries]

/-- Coefficient formula inside block `[ωSeq P n + 1, ωSeq P n + NSeq P n]`. -/
lemma blockSeries_coeff_in_block {P : ℕ → ℤ[X]} (hP : ∀ k, P k ≠ 0)
    (hdeg : ∀ k, 1 ≤ (P k).natDegree) (e : ℕ → ℤ) {n i : ℕ}
    (hi1 : 1 ≤ i) (hiN : i ≤ NSeq P n) :
    (blockSeries (p := p) P e).coeff (ωSeq P n + i) =
      (p : ℂ_[p]) ^ e n * ((QSeq P n).coeff i : ℂ_[p]) := by
  classical
  have hne0 : ωSeq P n + i ≠ 0 := by omega
  simp only [blockSeries, PowerSeries.coeff_mk]
  split_ifs with h0 h
  · exact absurd h0 hne0
  · have hspec := Nat.find_spec h
    have hfind : Nat.find h = n := block_unique hP hdeg hspec.1 hspec.2 (by omega) (by omega)
    rw [hfind, Nat.add_sub_cancel_left]
  · exact False.elim (h ⟨n, by omega, by omega⟩)

/-- Coefficients of `blockSeries P e` vanish outside all blocks (for `j ≠ 0`). -/
lemma blockSeries_coeff_outside (P : ℕ → ℤ[X]) (e : ℕ → ℤ) {j : ℕ}
    (hj0 : j ≠ 0) (hj : ∀ n, ¬ (ωSeq P n + 1 ≤ j ∧ j ≤ ωSeq P n + NSeq P n)) :
    (blockSeries (p := p) P e).coeff j = 0 := by
  classical
  simp only [blockSeries, PowerSeries.coeff_mk]
  split_ifs with h0 h
  · exact absurd h0 hj0
  · obtain ⟨n, hn⟩ := h
    exact False.elim (hj n hn)
  · rfl

/-- Every coefficient of `blockSeries P e` lies in `ratSet p`. -/
lemma blockSeries_coeff_ratSet (P : ℕ → ℤ[X]) (e : ℕ → ℤ) (j : ℕ) :
    (blockSeries (p := p) P e).coeff j ∈ ratSet p := by
  classical
  simp only [blockSeries, PowerSeries.coeff_mk]
  split_ifs with h0 hex
  · exact mem_ratSet.mpr ⟨1, by simp⟩
  · refine mem_ratSet.mpr
      ⟨(p : ℚ) ^ e (Nat.find hex) *
        ((QSeq P (Nat.find hex)).coeff (j - ωSeq P (Nat.find hex)) : ℚ), ?_⟩
    push_cast
    rfl
  · exact mem_ratSet.mpr ⟨0, by simp⟩

/-- Every coefficient of `blockSeries P e` lies in `intSet p` when `0 ≤ e n` for all `n`. -/
lemma blockSeries_coeff_intSet (P : ℕ → ℤ[X]) {e : ℕ → ℤ} (he : ∀ n, 0 ≤ e n)
    (j : ℕ) : (blockSeries (p := p) P e).coeff j ∈ intSet p := by
  classical
  simp only [blockSeries, PowerSeries.coeff_mk]
  split_ifs with h0 hex
  · exact mem_intSet.mpr ⟨1, by simp⟩
  · set n := Nat.find hex
    refine mem_intSet.mpr ⟨((p : ℤ) ^ (e n).toNat) * (QSeq P n).coeff (j - ωSeq P n), ?_⟩
    have hpow : (((p : ℤ) ^ (e n).toNat : ℤ) : ℂ_[p]) = (p : ℂ_[p]) ^ e n := by
      rw [Int.cast_pow, Int.cast_natCast, ← zpow_natCast, Int.toNat_of_nonneg (he n)]
    rw [Int.cast_mul, hpow]
  · exact mem_intSet.mpr ⟨0, by simp⟩

/-- Partial-sum identity grouping `blockSeries` into polynomial blocks. -/
lemma blockSeries_partial_sum {P : ℕ → ℤ[X]} (hP0 : P 0 = Polynomial.X)
    (hP : ∀ k, P k ≠ 0) (hdeg : ∀ k, 1 ≤ (P k).natDegree) (e : ℕ → ℤ)
    (z : ℂ_[p]) (n : ℕ) :
    ∑ j ∈ Finset.range (ωSeq P n + NSeq P n + 1),
        (blockSeries (p := p) P e).coeff j * z ^ j =
      1 + ∑ k ∈ Finset.range (n + 1),
        (p : ℂ_[p]) ^ e k * z ^ ωSeq P k * Polynomial.aeval z (QSeq P k) := by
  have hblock (k : ℕ) :
      ∑ j ∈ Finset.Ico (ωSeq P k + 1) (ωSeq P k + NSeq P k + 1),
          (blockSeries (p := p) P e).coeff j * z ^ j =
        (p : ℂ_[p]) ^ e k * z ^ ωSeq P k * Polynomial.aeval z (QSeq P k) := by
    have hIco : Finset.Ico (ωSeq P k + 1) (ωSeq P k + NSeq P k + 1) =
        (Finset.Icc 1 (NSeq P k)).image (fun i ↦ ωSeq P k + i) := by
      ext j
      simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_Icc]
      constructor
      · intro hj
        exact ⟨j - ωSeq P k, ⟨by omega, by omega⟩, by omega⟩
      · rintro ⟨i, hi, rfl⟩
        omega
    rw [hIco, Finset.sum_image (fun a _ b _ hab ↦ Nat.add_left_cancel hab)]
    have hsum_Q : Polynomial.aeval z (QSeq P k) =
        ∑ i ∈ Finset.Icc 1 (NSeq P k), ((QSeq P k).coeff i : ℂ_[p]) * z ^ i := by
      rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_eq_add_Ico _ (Nat.zero_lt_succ _)]
      have hc0 : (QSeq P k).coeff 0 = 0 := QSeq_coeff_zero hP0 k
      simp only [hc0, zero_zsmul, zero_add]
      have hIco_eq : Finset.Ico 1 (NSeq P k + 1) = Finset.Icc 1 (NSeq P k) := by
        ext i; simp
      change ∑ i ∈ Finset.Ico 1 (NSeq P k + 1), _ = _
      rw [hIco_eq]
      refine Finset.sum_congr rfl fun i _ ↦ by rw [zsmul_eq_mul]
    rw [hsum_Q, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    rw [blockSeries_coeff_in_block hP hdeg e hi.1 hi.2, pow_add]
    ring
  induction n with
  | zero =>
      have hN0 : NSeq P 0 = 1 := by simp [NSeq_def, QSeq_def, hP0]
      have hω0 : ωSeq P 0 = 1 := rfl
      have hω_min : ∀ m, 2 ≤ ωSeq P m + 1 := fun m ↦ by
        have := succ_le_ωSeq hP0 hP hdeg m
        omega
      have hc1 : (blockSeries (p := p) P e).coeff 1 = 0 :=
        blockSeries_coeff_outside P e one_ne_zero fun m ⟨hm, _⟩ ↦ by
          have := hω_min m
          omega
      have hb0 := hblock 0
      have hIco0 : Finset.Ico (ωSeq P 0 + 1) (ωSeq P 0 + NSeq P 0 + 1) = {2} := by
        ext j
        simp [hN0, hω0]
      rw [hIco0, Finset.sum_singleton] at hb0
      simp only [hω0, hN0]
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
        Finset.sum_range_one, blockSeries_coeff_zero, hc1]
      simp [hb0, hω0]
  | succ m ih =>
      let A := ωSeq P m + NSeq P m + 1
      let B := ωSeq P (m + 1) + 1
      let C := ωSeq P (m + 1) + NSeq P (m + 1) + 1
      have hAB : A ≤ B := by
        have := ωSeq_add_NSeq_lt_succ hP hdeg m
        omega
      have hBC : B ≤ C := by omega
      have hAC : A ≤ C := hAB.trans hBC
      rw [← Finset.sum_range_add_sum_Ico _ hAC, ← Finset.sum_Ico_consecutive _ hAB hBC]
      have hzero : ∑ j ∈ Finset.Ico A B, (blockSeries (p := p) P e).coeff j * z ^ j = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [Finset.mem_Ico] at hj
        have hj0 : j ≠ 0 := by omega
        have hout : ∀ k, ¬ (ωSeq P k + 1 ≤ j ∧ j ≤ ωSeq P k + NSeq P k) := by
          intro k ⟨hk1, hk2⟩
          rcases le_or_gt k m with hkm | hkm
          · have hωk : ωSeq P k ≤ ωSeq P m := (ωSeq_strictMono P).monotone hkm
            have hNk : NSeq P k ≤ NSeq P m := NSeq_mono hP hdeg hkm
            omega
          · have hk_ge : m + 1 ≤ k := hkm
            have hωk : ωSeq P (m + 1) ≤ ωSeq P k := (ωSeq_strictMono P).monotone hk_ge
            omega
        rw [blockSeries_coeff_outside P e hj0 hout, zero_mul]
      rw [ih, hzero, zero_add, hblock (m + 1)]
      nth_rw 2 [Finset.sum_range_succ]
      ring

/-- Finite-sum collapse of `(blockSeries P e).evalAt z` when `QSeq P n` eventually vanishes at
`z`. -/
lemma blockSeries_evalAt_of_aeval_zero {P : ℕ → ℤ[X]} (hP0 : P 0 = Polynomial.X)
    (hP : ∀ k, P k ≠ 0) (hdeg : ∀ k, 1 ≤ (P k).natDegree) (e : ℕ → ℤ)
    {z : ℂ_[p]} (hz : ‖z‖ₑ < (blockSeries (p := p) P e).radius)
    {n₀ : ℕ} (hn₀ : ∀ n ≥ n₀, Polynomial.aeval z (QSeq P n) = 0) :
    (blockSeries (p := p) P e).evalAt z =
      1 + ∑ k ∈ Finset.range (n₀ + 1),
        (p : ℂ_[p]) ^ e k * z ^ ωSeq P k * Polynomial.aeval z (QSeq P k) := by
  have hsum := hasSum_evalAt_of_enorm_lt_radius hz
  have htend : Filter.Tendsto (fun M ↦ ∑ j ∈ Finset.range M,
      (blockSeries (p := p) P e).coeff j * z ^ j) Filter.atTop
      (𝓝 ((blockSeries (p := p) P e).evalAt z)) := hsum.tendsto_sum_nat
  have hsub : Filter.Tendsto (fun n ↦ ωSeq P n + NSeq P n + 1) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono (fun n : ℕ ↦ ?_) Filter.tendsto_id
    have := succ_le_ωSeq hP0 hP hdeg n
    change n ≤ ωSeq P n + NSeq P n + 1
    omega
  have htend2 : Filter.Tendsto (fun n ↦ 1 + ∑ k ∈ Finset.range (n + 1),
      (p : ℂ_[p]) ^ e k * z ^ ωSeq P k * Polynomial.aeval z (QSeq P k)) Filter.atTop
      (𝓝 ((blockSeries (p := p) P e).evalAt z)) := by
    have hcomp := htend.comp hsub
    refine hcomp.congr fun n ↦ ?_
    exact blockSeries_partial_sum hP0 hP hdeg e z n
  have hev : ∀ᶠ n in Filter.atTop, 1 + ∑ k ∈ Finset.range (n + 1),
      (p : ℂ_[p]) ^ e k * z ^ ωSeq P k * Polynomial.aeval z (QSeq P k) =
      1 + ∑ k ∈ Finset.range (n₀ + 1),
      (p : ℂ_[p]) ^ e k * z ^ ωSeq P k * Polynomial.aeval z (QSeq P k) := by
    refine Filter.eventually_atTop.mpr ⟨n₀, fun n hn ↦ ?_⟩
    congr 1
    symm
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hn)) fun k hk hkn ↦ ?_
    simp only [Finset.mem_range, not_lt] at hk hkn
    rw [hn₀ k (Nat.le_of_succ_le hkn), mul_zero]
  exact tendsto_nhds_unique htend2 (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))

/-- Any block series built from `polySeq S` evaluates to an algebraic number at every `α ∈ S`
within its radius of convergence. -/
lemma evalAt_blockSeries_isAlgebraic_of_mem {S : Set ℂ_[p]} (hS0 : (0 : ℂ_[p]) ∈ S)
    (hS_alg : ∀ α ∈ S, IsAlgebraic ℚ α) (e : ℕ → ℤ) {α : ℂ_[p]} (hα : α ∈ S)
    (hα_rad : ‖α‖ₑ < (blockSeries (p := p) (polySeq S hS0 hS_alg) e).radius) :
    IsAlgebraic ℚ ((blockSeries (p := p) (polySeq S hS0 hS_alg) e).evalAt α) := by
  let P := polySeq S hS0 hS_alg
  have hP0 := polySeq_zero S hS0 hS_alg
  have hP_ne := polySeq_ne_zero S hS0 hS_alg
  have hP_deg := one_le_natDegree_polySeq S hS0 hS_alg
  obtain ⟨k₀, hk₀⟩ := polySeq_surj S hS0 hS_alg hα
  have hzero : ∀ n ≥ k₀, Polynomial.aeval α (QSeq P n) = 0 := by
    intro n hn
    have hdvd : P k₀ ∣ QSeq P n := by
      rw [QSeq_def]
      exact Finset.dvd_prod_of_mem P (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
    obtain ⟨R, hR⟩ := hdvd
    have hPk₀ : Polynomial.aeval α (P k₀) = 0 := by
      dsimp only [P]
      rw [hk₀, Polynomial.aeval_def,
        RingHom.ext_int (algebraMap ℤ ℂ_[p]) ((algebraMap ℚ ℂ_[p]).comp (Int.castRingHom ℚ)),
        ← Polynomial.eval₂_map, TauCeti.map_primitiveMinpoly (hS_alg α hα),
        ← Polynomial.aeval_def, map_mul, minpoly.aeval, mul_zero]
    rw [hR, map_mul, hPk₀, zero_mul]
  rw [blockSeries_evalAt_of_aeval_zero hP0 hP_ne hP_deg e hα_rad hzero]
  rw [← mem_algSubfield (p := p)]
  refine (algSubfield p).add_mem (algSubfield p).one_mem ?_
  refine (algSubfield p).sum_mem fun k _ ↦ ?_
  refine (algSubfield p).mul_mem ((algSubfield p).mul_mem ?_ ?_) ?_
  · exact mem_algSubfield.mpr (by
      have hpq : ((p : ℂ_[p]) ^ e k) = (((p : ℚ) ^ e k : ℚ) : ℂ_[p]) := by push_cast; rfl
      rw [hpq]
      exact isAlgebraic_algebraMap _)
  · exact (algSubfield p).pow_mem (mem_algSubfield.mpr (hS_alg α hα)) _
  · rw [Polynomial.aeval_eq_sum_range]
    refine (algSubfield p).sum_mem fun i _ ↦ ?_
    rw [zsmul_eq_mul]
    exact (algSubfield p).mul_mem ((algSubfield p).intCast_mem _)
      ((algSubfield p).pow_mem (mem_algSubfield.mpr (hS_alg α hα)) _)

end BlockBasis

end Papers.arxiv_2407_13015
