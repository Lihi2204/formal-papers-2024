module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hung Viet Chu, Steven J. Miller, Joshua M.
   Siktar, "Composite Numbers in an Arithmetic Progression", arXiv:2411.03330 (v1),
   https://arxiv.org/abs/2411.03330. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Divisor.CompositeSequence.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Int.ModEq
public import Mathlib.RingTheory.Coprime.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2411_03330.ZeroDensityOfPrimes

/-!
# Telhcirid's Theorem: Infinitely Many Composites in Any Arithmetic Progression

This module formalizes Proposition 1.2 (`Prop: Telhcirid`) of Hung Viet Chu, Steven J. Miller,
and Joshua M. Siktar, *Composite Numbers in an Arithmetic Progression* (`arXiv:2411.03330v1`),
together with all three distinct proofs given in Section 2 of the paper:

1. **First proof (`main.tex:265-266`)**: via Proposition 2.1 (`Prop: ZeroDense`, zero density of
   the primes), showing that finitely many composites in $a n + b$ ($a \neq 0$) would force the
   primes to have lower asymptotic density at least $1 / |a| > 0$.
2. **Second proof (`main.tex:272-285`)**: constructive algebraic factorization via
   $n = |b| m$ when $|b| > 1$ and $n = a(am + b) + m$ giving $an + b = (a^2 + 1)(am + b)$ when
   $b = \pm 1$.
3. **Third proof (`main.tex:295-305`)**: constructive cyclotomic / odd-power factorization via
   $a n \mp 1 = (3|a|)^{2k+1} \mp 1 = (3|a| \mp 1) \sum_{j=0}^{2k} (\pm 1)^j (3|a|)^{2k-j}$.

## Main declarations

- `Papers.«arxiv-2411.03330».linear_quad_factor`: algebraic identity
  $a(a(am + b) + m) + b = (a^2 + 1)(am + b)$.
- `Papers.«arxiv-2411.03330».geom_sum_sub_one` and
  `Papers.«arxiv-2411.03330».alt_geom_sum_add_one`: odd-power difference and sum factorizations
  $x^{2k+1} - 1$ and $x^{2k+1} + 1$.
- `Papers.«arxiv-2411.03330».infinite_isComposite_linear_of_zeroDensity`: First proof of
  Proposition 1.2 from the zero density of primes.
- `Papers.«arxiv-2411.03330».infinite_isComposite_linear_constructive`: Second proof of
  Proposition 1.2 via quadratic algebraic witnesses.
- `Papers.«arxiv-2411.03330».infinite_isComposite_linear_oddPow`: Third proof of Proposition 1.2
  via odd-power factorizations.
- `Papers.«arxiv-2411.03330».infinite_isComposite_zmodEq`: congruence-class formulation of
  Proposition 1.2 (`Prop: Telhcirid`).
- `Papers.«arxiv-2411.03330».subsingleton_prime_zmodEq_of_not_isCoprime`: uniqueness (at most
  one) of primes congruent to $b$ modulo $a$ when $a$ and $b$ are not coprime (`main.tex:235`).

## Source correspondence

- `main.tex` (`Prop: Telhcirid`, lines 235–241 and 265–305).
-/

public section

open Filter Finset
open scoped Topology

namespace Papers.arxiv_2411_03330

/-- A positive integer $z > 1$ is composite if it is not prime. -/
@[expose] def Int.IsComposite (z : ℤ) : Prop :=
  1 < z ∧ ¬ Prime z

theorem Int.IsComposite.pos {z : ℤ} (h : Int.IsComposite z) : 0 < z :=
  lt_trans zero_lt_one h.1

theorem Int.isComposite_natCast_iff {n : ℕ} :
    Int.IsComposite (n : ℤ) ↔ 1 < n ∧ ¬ n.Prime := by
  constructor
  · rintro ⟨h1, hnp⟩
    refine ⟨by omega, fun hp ↦ hnp (Nat.prime_iff_prime_int.mp hp)⟩
  · rintro ⟨h1, hnp⟩
    refine ⟨by omega, fun hp ↦ hnp (Nat.prime_iff_prime_int.mpr hp)⟩

theorem Int.isComposite_of_mul {x y : ℤ} (hx : 1 < x) (hy : 1 < y) :
    Int.IsComposite (x * y) := by
  refine ⟨by nlinarith, fun hp ↦ ?_⟩
  have hxy : 0 ≤ x * y := by nlinarith
  have hp_nat : (x.natAbs * y.natAbs).Prime := by
    rw [← Int.natAbs_mul, Nat.prime_iff_prime_int, Int.natAbs_of_nonneg hxy]
    exact hp
  rcases hp_nat.eq_one_or_self_of_dvd x.natAbs (dvd_mul_right _ _) with h | h
  · omega
  · have hmul : x.natAbs * 1 = x.natAbs * y.natAbs := by omega
    have hy1 := mul_left_cancel₀ (by omega : x.natAbs ≠ 0) hmul
    omega

theorem Int.isComposite_of_dvd_of_lt {c x : ℤ} (hc : 1 < c) (hcx : c < x) (hdvd : c ∣ x) :
    Int.IsComposite x := by
  rcases hdvd with ⟨q, rfl⟩
  have hq : 1 < q := by nlinarith
  exact Int.isComposite_of_mul hc hq

/-! ### 1. Algebraic Identities for the Second and Third Proofs -/

/-- Quadratic factorization identity (`main.tex:282`):
$a(a(am + b) + m) + b = (a^2 + 1)(am + b)$. -/
theorem linear_quad_factor (a b m : ℤ) :
    a * (a * (a * m + b) + m) + b = (a ^ 2 + 1) * (a * m + b) := by
  ring

/-- Odd-power difference factorization (`main.tex:301`):
$(x - 1) \sum_{j=0}^{2k} x^j = x^{2k+1} - 1$. -/
theorem geom_sum_sub_one (x : ℤ) (k : ℕ) :
    (x - 1) * ∑ j ∈ range (2 * k + 1), x ^ j = x ^ (2 * k + 1) - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h2 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, mul_add, mul_add, ih]
    ring

/-- Odd-power sum factorization (`main.tex:304`):
$(x + 1) \sum_{j=0}^{2k} (-1)^j x^{2k - j} = x^{2k+1} + 1$. -/
theorem alt_geom_sum_add_one (x : ℤ) (k : ℕ) :
    (x + 1) * ∑ j ∈ range (2 * k + 1), (-1 : ℤ) ^ j * x ^ (2 * k - j) =
      x ^ (2 * k + 1) + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h2 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [h2, Finset.sum_range_succ, Finset.sum_range_succ]
    have hshift :
        ∑ j ∈ range (2 * k + 1), (-1 : ℤ) ^ j * x ^ (2 * (k + 1) - j) =
          x ^ 2 * ∑ j ∈ range (2 * k + 1), (-1 : ℤ) ^ j * x ^ (2 * k - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ 2 * k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hexp : 2 * (k + 1) - j = (2 * k - j) + 2 := by omega
      rw [hexp, pow_add]
      ring
    rw [hshift]
    have hlast1 : 2 * (k + 1) - (2 * k + 1) = 1 := by omega
    have hlast2 : 2 * (k + 1) - (2 * k + 2) = 0 := by omega
    rw [hlast1, hlast2]
    have hneg1 : (-1 : ℤ) ^ (2 * k + 1) = -1 := by
      rw [pow_add, pow_mul]
      norm_num
    have hneg2 : (-1 : ℤ) ^ (2 * k + 2) = 1 := by
      rw [show 2 * k + 2 = 2 * (k + 1) by omega, pow_mul]
      norm_num
    rw [hneg1, hneg2]
    calc (x + 1) *
            (x ^ 2 * ∑ j ∈ range (2 * k + 1), (-1 : ℤ) ^ j * x ^ (2 * k - j) +
              -1 * x ^ 1 + 1 * x ^ 0)
        = x ^ 2 * ((x + 1) * ∑ j ∈ range (2 * k + 1), (-1 : ℤ) ^ j * x ^ (2 * k - j)) +
            (x + 1) * (-x + 1) := by ring
      _ = x ^ 2 * (x ^ (2 * k + 1) + 1) + (x + 1) * (-x + 1) := by rw [ih]
      _ = x ^ (2 * k + 1 + 2) + 1 := by ring

private lemma one_lt_geom_sum_of_three_le {x : ℤ} (hx : 3 ≤ x) {k : ℕ} (hk : 1 ≤ k) :
    1 < ∑ j ∈ range (2 * k + 1), x ^ j := by
  have h0 : 0 ∈ range (2 * k + 1) := by simp
  have h1 : 1 ∈ range (2 * k + 1) := by rw [Finset.mem_range]; omega
  have hsub : ({0, 1} : Finset ℕ) ⊆ range (2 * k + 1) := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact h0
    · rw [Finset.mem_singleton.mp hy']
      exact h1
  have hle : x ^ 0 + x ^ 1 ≤ ∑ j ∈ range (2 * k + 1), x ^ j := by
    calc x ^ 0 + x ^ 1 = ∑ j ∈ ({0, 1} : Finset ℕ), x ^ j := by
          rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
      _ ≤ ∑ j ∈ range (2 * k + 1), x ^ j :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ pow_nonneg (by linarith) j
  simp only [pow_zero, pow_one] at hle
  linarith

private lemma one_lt_alt_geom_sum_of_three_le {x : ℤ} (hx : 3 ≤ x) {k : ℕ} (hk : 1 ≤ k) :
    1 < ∑ j ∈ range (2 * k + 1), (-1 : ℤ) ^ j * x ^ (2 * k - j) := by
  induction k, hk using Nat.le_induction with
  | base =>
    simp only [Nat.mul_one, Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add]
    norm_num
    nlinarith
  | succ k hk ih =>
    have h2 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [h2, Finset.sum_range_succ, Finset.sum_range_succ]
    have hshift :
        ∑ j ∈ range (2 * k + 1), (-1 : ℤ) ^ j * x ^ (2 * (k + 1) - j) =
          x ^ 2 * ∑ j ∈ range (2 * k + 1), (-1 : ℤ) ^ j * x ^ (2 * k - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ 2 * k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hexp : 2 * (k + 1) - j = (2 * k - j) + 2 := by omega
      rw [hexp, pow_add]
      ring
    rw [hshift]
    have hlast1 : 2 * (k + 1) - (2 * k + 1) = 1 := by omega
    have hlast2 : 2 * (k + 1) - (2 * k + 2) = 0 := by omega
    rw [hlast1, hlast2]
    have hneg1 : (-1 : ℤ) ^ (2 * k + 1) = -1 := by
      rw [pow_add, pow_mul]
      norm_num
    have hneg2 : (-1 : ℤ) ^ (2 * k + 2) = 1 := by
      rw [show 2 * k + 2 = 2 * (k + 1) by omega, pow_mul]
      norm_num
    rw [hneg1, hneg2]
    have hx2 : 9 ≤ x ^ 2 := by nlinarith
    have hsum_pos : 1 ≤ ∑ j ∈ range (2 * k + 1), (-1 : ℤ) ^ j * x ^ (2 * k - j) := by linarith
    nlinarith

/-! ### 2. First Proof of Proposition 1.2 (via Zero Density of Primes) -/

/-- **First proof of Proposition 1.2 (`Prop: Telhcirid`, `main.tex:265-266`)**:
Using Proposition 2.1 ($\lim_{n \to \infty} \pi(n)/n = 0$), for any integers $a \neq 0$ and $b$,
there are infinitely many $n \in \mathbb{Z}$ such that $a n + b$ is composite. -/
theorem infinite_isComposite_linear_of_zeroDensity {a : ℤ} (ha : a ≠ 0) (b : ℤ) :
    {n : ℤ | Int.IsComposite (a * n + b)}.Infinite := by
  classical
  by_contra hfin
  rw [Set.not_infinite] at hfin
  let s : ℤ := if 0 < a then 1 else -1
  have hsa : a * s = |a| := by
    dsimp [s]
    split_ifs with hpos
    · rw [mul_one, abs_of_pos hpos]
    · push Not at hpos
      rw [mul_neg_one, abs_of_nonpos hpos]
  have ha_abs_pos : 1 ≤ |a| := Int.one_le_abs ha
  have hfin_nat : {k : ℕ | Int.IsComposite (|a| * (k : ℤ) + b)}.Finite := by
    have hinj : Set.InjOn (fun k : ℕ ↦ s * (k : ℤ))
        {k : ℕ | Int.IsComposite (|a| * (k : ℤ) + b)} := by
      intro k₁ _ k₂ _ heq
      dsimp [s] at heq
      split_ifs at heq <;> omega
    refine hfin.of_injOn (fun k hk ↦ ?_) hinj
    change Int.IsComposite (a * (s * (k : ℤ)) + b)
    have hmul : a * (s * (k : ℤ)) + b = |a| * (k : ℤ) + b := by
      rw [← mul_assoc, hsa]
    rw [hmul]
    exact hk
  let K : ℕ := hfin_nat.toFinset.sup id + b.natAbs + 3
  have hb_ge : -(b.natAbs : ℤ) ≤ b := by
    have h := neg_abs_le b
    rwa [← Int.natCast_natAbs] at h
  have hprime_ge_K : ∀ k : ℕ, K ≤ k → ((|a| * (k : ℤ) + b).toNat).Prime := by
    intro k hk
    have hnot_comp : ¬ Int.IsComposite (|a| * (k : ℤ) + b) := by
      intro hcomp
      have hmem : k ∈ hfin_nat.toFinset := hfin_nat.mem_toFinset.mpr hcomp
      have hle_sup : k ≤ hfin_nat.toFinset.sup id := Finset.le_sup (f := id) hmem
      dsimp [K] at hk
      omega
    have hgt1 : 1 < |a| * (k : ℤ) + b := by
      have hk_ge : (b.natAbs : ℤ) + 3 ≤ (k : ℤ) := by
        have : b.natAbs + 3 ≤ k := by dsimp [K] at hk; omega
        exact_mod_cast this
      nlinarith
    have hnot_prime_int : Prime (|a| * (k : ℤ) + b) := by
      by_contra hnp
      exact hnot_comp ⟨hgt1, hnp⟩
    have hcast : (((|a| * (k : ℤ) + b).toNat : ℕ) : ℤ) = |a| * (k : ℤ) + b :=
      Int.toNat_of_nonneg (by omega)
    rw [← hcast] at hnot_prime_int
    exact Nat.prime_iff_prime_int.mpr hnot_prime_int
  let A : ℕ := a.natAbs
  have hA_pos : 1 ≤ A := Int.natAbs_pos.mpr ha
  let B : ℕ := b.natAbs
  have hbound : ∀ N : ℕ, K ≤ N →
      N + 1 - K ≤ Nat.primeCounting (A * N + B) := by
    intro N hKN
    let f : ℕ → ℕ := fun k ↦ (|a| * (k : ℤ) + b).toNat
    have hinj : Set.InjOn f (Icc K N : Finset ℕ) := by
      intro k₁ hk₁ k₂ hk₂ heq
      have h1 : K ≤ k₁ := (Finset.mem_Icc.mp hk₁).1
      have h2 : K ≤ k₂ := (Finset.mem_Icc.mp hk₂).1
      have hp1 : 0 ≤ |a| * (k₁ : ℤ) + b := by
        have hk1_ge : (b.natAbs : ℤ) + 3 ≤ (k₁ : ℤ) := by
          have : b.natAbs + 3 ≤ k₁ := by dsimp [K] at h1; omega
          exact_mod_cast this
        nlinarith
      have hp2 : 0 ≤ |a| * (k₂ : ℤ) + b := by
        have hk2_ge : (b.natAbs : ℤ) + 3 ≤ (k₂ : ℤ) := by
          have : b.natAbs + 3 ≤ k₂ := by dsimp [K] at h2; omega
          exact_mod_cast this
        nlinarith
      have heq_z : (f k₁ : ℤ) = (f k₂ : ℤ) := Nat.cast_inj.mpr heq
      dsimp [f] at heq_z
      rw [Int.toNat_of_nonneg hp1, Int.toNat_of_nonneg hp2] at heq_z
      have hmul_eq : |a| * (k₁ : ℤ) = |a| * (k₂ : ℤ) := by linarith
      have hk_eq : (k₁ : ℤ) = (k₂ : ℤ) := mul_left_cancel₀ (by linarith) hmul_eq
      exact Nat.cast_inj.mp hk_eq
    have himg : (Icc K N).image f ⊆ Nat.primesLE (A * N + B) := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨k, hk, rfl⟩
      rcases Finset.mem_Icc.mp hk with ⟨hKk, hkN⟩
      rw [Nat.mem_primesLE]
      refine ⟨?_, hprime_ge_K k hKk⟩
      have hval_nonneg : 0 ≤ |a| * (k : ℤ) + b := by
        have hk_ge : (b.natAbs : ℤ) + 3 ≤ (k : ℤ) := by
          have : b.natAbs + 3 ≤ k := by dsimp [K] at hKk; omega
          exact_mod_cast this
        nlinarith
      have hle_z : (f k : ℤ) ≤ ((A * N + B : ℕ) : ℤ) := by
        dsimp [f]
        rw [Int.toNat_of_nonneg hval_nonneg]
        have habs_a : |a| = (A : ℤ) := (Int.natCast_natAbs a).symm
        have hb_le : b ≤ (B : ℤ) := Int.le_natAbs
        have hkN_z : (k : ℤ) ≤ (N : ℤ) := Nat.cast_le.mpr hkN
        rw [← habs_a]
        nlinarith [abs_nonneg a]
      exact Nat.cast_le.mp hle_z
    calc N + 1 - K = #(Icc K N) := by rw [Nat.card_Icc]
      _ = #((Icc K N).image f) := (Finset.card_image_of_injOn hinj).symm
      _ ≤ #(Nat.primesLE (A * N + B)) := Finset.card_le_card himg
      _ = Nat.primeCounting (A * N + B) := Nat.primesLE_card_eq_primeCounting _
  have htend_sub :
      Tendsto (fun N : ℕ ↦ (Nat.primeCounting (A * N + B) : ℝ) / ((A * N + B : ℕ) : ℝ))
        atTop (𝓝 0) := by
    have hmul : Tendsto (fun N : ℕ ↦ A * N + B) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b0
      refine ⟨b0, fun n hn ↦ by nlinarith⟩
    exact tendsto_primeCounting_div_nat_atTop.comp hmul
  have hev_ge :
      ∀ᶠ N : ℕ in atTop,
        (1 : ℝ) / (2 * (A : ℝ)) ≤
          (Nat.primeCounting (A * N + B) : ℝ) / ((A * N + B : ℕ) : ℝ) := by
    filter_upwards [eventually_ge_atTop (max K (2 * K + B + 1))] with N hN
    have hKN : K ≤ N := le_trans (le_max_left _ _) hN
    have hNbig : 2 * K + B + 1 ≤ N := le_trans (le_max_right _ _) hN
    have hnum : ((N + 1 - K : ℕ) : ℝ) ≤ (Nat.primeCounting (A * N + B) : ℝ) :=
      Nat.cast_le.mpr (hbound N hKN)
    have hden_pos : (0 : ℝ) < ((A * N + B : ℕ) : ℝ) := by
      have : 0 < A * N + B := Nat.add_pos_left (Nat.mul_pos (by omega) (by omega)) B
      exact_mod_cast this
    have hden_le : ((A * N + B : ℕ) : ℝ) ≤ 2 * (A : ℝ) * ((N + 1 - K : ℕ) : ℝ) := by
      have hnat : A * N + B ≤ 2 * A * (N + 1 - K) := by
        have hNB : N + B ≤ 2 * (N + 1 - K) := by omega
        calc A * N + B ≤ A * N + A * B := Nat.add_le_add_left (Nat.le_mul_of_pos_left B hA_pos) _
          _ = A * (N + B) := by ring
          _ ≤ A * (2 * (N + 1 - K)) := Nat.mul_le_mul_left A hNB
          _ = 2 * A * (N + 1 - K) := by ring
      exact_mod_cast hnat
    have hA_pos_r : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA_pos
    have hcnt_pos : (0 : ℝ) < ((N + 1 - K : ℕ) : ℝ) := by
      have : 0 < N + 1 - K := by omega
      exact_mod_cast this
    calc (1 : ℝ) / (2 * (A : ℝ))
        = ((N + 1 - K : ℕ) : ℝ) / (2 * (A : ℝ) * ((N + 1 - K : ℕ) : ℝ)) := by
          field_simp [hA_pos_r.ne', hcnt_pos.ne']
      _ ≤ ((N + 1 - K : ℕ) : ℝ) / ((A * N + B : ℕ) : ℝ) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) hden_pos hden_le
      _ ≤ (Nat.primeCounting (A * N + B) : ℝ) / ((A * N + B : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right hnum hden_pos.le
  have hpos : (0 : ℝ) < 1 / (2 * (A : ℝ)) := by positivity
  linarith [ge_of_tendsto htend_sub hev_ge]

/-! ### 3. Second Proof of Proposition 1.2 (Constructive Algebraic Witnesses) -/

/-- **Second proof of Proposition 1.2 (`Prop: Telhcirid`, `main.tex:272-285`)**:
Explicit algebraic construction of infinitely many indices $n \in \mathbb{Z}$ with $a n + b$
composite, via $n = \mathrm{sgn}(a)|b|m$ for $|b| > 1$ and
$n = \mathrm{sgn}(a)(|a|m + b) + \mathrm{sgn}(a)m$ for $b = \pm 1$. -/
theorem infinite_isComposite_linear_constructive {a : ℤ} (ha : a ≠ 0) (b : ℤ) :
    {n : ℤ | Int.IsComposite (a * n + b)}.Infinite := by
  classical
  by_contra hfin
  rw [Set.not_infinite] at hfin
  let B : ℤ := (hfin.toFinset.sup Int.natAbs : ℕ)
  have hB_nonneg : 0 ≤ B := Nat.cast_nonneg _
  have hB_bound : ∀ k : ℤ, Int.IsComposite (a * k + b) → |k| ≤ B := by
    intro k hk
    have hmem : k ∈ hfin.toFinset := hfin.mem_toFinset.mpr hk
    have hle : k.natAbs ≤ hfin.toFinset.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) hmem
    rw [← Int.natCast_natAbs]
    exact Nat.cast_le.mpr hle
  let s : ℤ := if 0 < a then 1 else -1
  have hsa : a * s = |a| := by
    dsimp [s]
    split_ifs with hpos
    · rw [mul_one, abs_of_pos hpos]
    · push Not at hpos
      rw [mul_neg_one, abs_of_nonpos hpos]
  have hs_abs : |s| = 1 := by
    dsimp [s]
    split_ifs <;> decide
  have ha1 : 1 ≤ |a| := Int.one_le_abs ha
  by_cases hb1 : 1 < |b|
  · let sb : ℤ := if 0 < b then 1 else -1
    have hsb : sb * |b| = b := by
      dsimp [sb]
      split_ifs with hpos
      · rw [one_mul, abs_of_pos hpos]
      · push Not at hpos
        rw [neg_one_mul, abs_of_nonpos hpos, neg_neg]
    let m : ℤ := B + 3
    have hm_nn : 0 ≤ m := by dsimp [m]; linarith
    let n : ℤ := s * (|b| * m)
    have hfactor : a * n + b = |b| * (|a| * m + sb) := by
      calc a * n + b
          = (a * s) * (|b| * m) + b := by dsimp [n]; ring
        _ = |a| * (|b| * m) + sb * |b| := by rw [hsa, hsb]
        _ = |b| * (|a| * m + sb) := by ring
    have hgt1 : 1 < |a| * m + sb := by
      have hsb_ge : -1 ≤ sb := by
        dsimp [sb]
        split_ifs <;> norm_num
      have hm_ge : 3 ≤ m := by dsimp [m]; linarith
      nlinarith
    have hcomp : Int.IsComposite (a * n + b) := by
      rw [hfactor]
      exact Int.isComposite_of_mul hb1 hgt1
    have hn_le : |n| ≤ B := hB_bound n hcomp
    have hn_abs : |n| = |b| * m := by
      dsimp [n]
      rw [abs_mul, hs_abs, one_mul, abs_mul, abs_abs, abs_of_nonneg hm_nn]
    rw [hn_abs] at hn_le
    dsimp [m] at hn_le
    nlinarith
  · push Not at hb1
    rcases eq_or_ne b 0 with rfl | hb_ne
    · let m : ℤ := B + 3
      have hm_nn : 0 ≤ m := by dsimp [m]; linarith
      let n : ℤ := s * (4 * m)
      have hfactor : a * n + 0 = (4 * |a|) * m := by
        calc a * n + 0 = (a * s) * (4 * m) := by dsimp [n]; ring
          _ = |a| * (4 * m) := by rw [hsa]
          _ = (4 * |a|) * m := by ring
      have hcomp : Int.IsComposite (a * n + 0) := by
        rw [hfactor]
        refine Int.isComposite_of_mul (by linarith) ?_
        dsimp [m]
        linarith
      have hn_le : |n| ≤ B := hB_bound n hcomp
      have hn_abs : |n| = 4 * m := by
        dsimp [n]
        rw [abs_mul, hs_abs, one_mul, abs_of_nonneg (by linarith)]
      rw [hn_abs] at hn_le
      dsimp [m] at hn_le
      linarith
    · have hb_pm : b = 1 ∨ b = -1 := by
        rcases le_total 0 b with hb0 | hb0
        · rw [abs_of_nonneg hb0] at hb1
          left
          omega
        · rw [abs_of_nonpos hb0] at hb1
          right
          omega
      let m : ℤ := s * (B + 3)
      let n : ℤ := a * (a * m + b) + m
      have ham : a * m = |a| * (B + 3) := by
        dsimp [m]
        rw [← mul_assoc, hsa]
      have hgt1 : 1 < a * m + b := by
        rw [ham]
        rcases hb_pm with rfl | rfl <;> nlinarith
      have ha2 : 1 < a ^ 2 + 1 := by
        have hpos : 0 < a ^ 2 := sq_pos_of_ne_zero ha
        linarith
      have hcomp : Int.IsComposite (a * n + b) := by
        dsimp [n]
        rw [linear_quad_factor]
        exact Int.isComposite_of_mul ha2 hgt1
      have hn_le : |n| ≤ B := hB_bound n hcomp
      have hval_le : a * n + b ≤ |a| * B + 1 := by
        calc a * n + b ≤ |a * n + b| := le_abs_self _
          _ ≤ |a * n| + |b| := abs_add_le _ _
          _ = |a| * |n| + |b| := by rw [abs_mul]
          _ ≤ |a| * B + 1 := by nlinarith [abs_nonneg a]
      have hval_ge : 2 * (|a| * B + 2) ≤ a * n + b := by
        have hfac : a * n + b = (a ^ 2 + 1) * (a * m + b) := linear_quad_factor a b m
        have ha2_ge : 2 ≤ a ^ 2 + 1 := by
          have : 1 ≤ a ^ 2 := by nlinarith [abs_mul_abs_self a]
          linarith
        have ham_ge : |a| * B + 2 ≤ a * m + b := by
          rw [ham]
          rcases hb_pm with rfl | rfl <;> nlinarith
        rw [hfac]
        nlinarith
      have haB_nn : 0 ≤ |a| * B := mul_nonneg (abs_nonneg a) hB_nonneg
      linarith

/-! ### 4. Third Proof of Proposition 1.2 (Odd-Power Cyclotomic Factorization) -/

/-- **Third proof of Proposition 1.2 (`Prop: Telhcirid`, `main.tex:295-305`)**:
For $b = \pm 1$ and $a \neq 0$, taking $n = \mathrm{sgn}(a) \cdot 3^{2k+1} |a|^{2k}$
($k \ge 1$) produces $(3|a|)^{2k+1} \pm 1 = (3|a| \pm 1)\sum_{j=0}^{2k} (\mp 1)^j (3|a|)^{2k-j}$. -/
theorem infinite_isComposite_linear_oddPow {a : ℤ} (ha : a ≠ 0) {b : ℤ}
    (hb : b = 1 ∨ b = -1) :
    {n : ℤ | Int.IsComposite (a * n + b)}.Infinite := by
  classical
  by_contra hfin
  rw [Set.not_infinite] at hfin
  let B : ℤ := (hfin.toFinset.sup Int.natAbs : ℕ)
  have hB_bound : ∀ k : ℤ, Int.IsComposite (a * k + b) → |k| ≤ B := by
    intro k hk
    have hmem : k ∈ hfin.toFinset := hfin.mem_toFinset.mpr hk
    have hle : k.natAbs ≤ hfin.toFinset.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) hmem
    rw [← Int.natCast_natAbs]
    exact Nat.cast_le.mpr hle
  let s : ℤ := if 0 < a then 1 else -1
  have hsa : a * s = |a| := by
    dsimp [s]
    split_ifs with hpos
    · rw [mul_one, abs_of_pos hpos]
    · push Not at hpos
      rw [mul_neg_one, abs_of_nonpos hpos]
  have hs_abs : |s| = 1 := by
    dsimp [s]
    split_ifs <;> decide
  have ha1 : 1 ≤ |a| := Int.one_le_abs ha
  let k : ℕ := (B + 2).toNat + 1
  have hk1 : 1 ≤ k := by dsimp [k]; omega
  let x : ℤ := 3 * |a|
  have hx3 : 3 ≤ x := by dsimp [x]; linarith
  let n : ℤ := s * ((3 : ℤ) ^ (2 * k + 1) * |a| ^ (2 * k))
  have han : a * n = x ^ (2 * k + 1) := by
    calc a * n = (a * s) * ((3 : ℤ) ^ (2 * k + 1) * |a| ^ (2 * k)) := by dsimp [n]; ring
      _ = |a| * ((3 : ℤ) ^ (2 * k + 1) * |a| ^ (2 * k)) := by rw [hsa]
      _ = (3 * |a|) ^ (2 * k + 1) := by
          rw [mul_pow, pow_succ']
          ring
      _ = x ^ (2 * k + 1) := rfl
  have hcomp : Int.IsComposite (a * n + b) := by
    rw [han]
    rcases hb with rfl | rfl
    · rw [← alt_geom_sum_add_one x k]
      exact Int.isComposite_of_mul (by linarith) (one_lt_alt_geom_sum_of_three_le hx3 hk1)
    · rw [← sub_eq_add_neg, ← geom_sum_sub_one x k]
      exact Int.isComposite_of_mul (by linarith) (one_lt_geom_sum_of_three_le hx3 hk1)
  have hn_le : |n| ≤ B := hB_bound n hcomp
  have hk_gt : B + 2 ≤ (k : ℤ) := by
    have h1 : B + 2 ≤ ((B + 2).toNat : ℤ) := Int.self_le_toNat _
    dsimp [k]
    linarith
  have hpow_gt : (k : ℤ) < (3 : ℤ) ^ (2 * k + 1) * |a| ^ (2 * k) := by
    have h3k : (k : ℤ) < (3 : ℤ) ^ (2 * k + 1) := by
      have hnat : k < 3 ^ (2 * k + 1) :=
        lt_of_lt_of_le (by omega : k < 2 * k + 1) (Nat.lt_pow_self (by decide : 1 < 3)).le
      exact_mod_cast hnat
    have ha_pow : 1 ≤ |a| ^ (2 * k) := one_le_pow₀ ha1
    nlinarith
  have hn_abs : |n| = (3 : ℤ) ^ (2 * k + 1) * |a| ^ (2 * k) := by
    dsimp [n]
    rw [abs_mul, hs_abs, one_mul, abs_of_nonneg (by positivity)]
  rw [hn_abs] at hn_le
  linarith

/-! ### 5. Congruence-Class Formulation of Proposition 1.2 -/

/-- **Proposition 1.2 (`Prop: Telhcirid`, `main.tex:239-241`)**:
If $a$ and $b$ are integers with $a \neq 0$, then there are infinitely many positive composite
integers $z$ congruent to $b$ modulo $a$. -/
theorem infinite_isComposite_zmodEq {a : ℤ} (ha : a ≠ 0) (b : ℤ) :
    {z : ℤ | Int.IsComposite z ∧ z ≡ b [ZMOD a]}.Infinite := by
  have hinj : Set.InjOn (fun n : ℤ ↦ a * n + b) {n : ℤ | Int.IsComposite (a * n + b)} := by
    intro n₁ _ n₂ _ heq
    have hmul : a * n₁ = a * n₂ := by linarith
    exact mul_left_cancel₀ ha hmul
  refine (infinite_isComposite_linear_constructive ha b).image hinj |>.mono ?_
  rintro z ⟨n, hn, rfl⟩
  refine ⟨hn, ?_⟩
  rw [Int.modEq_iff_dvd]
  exact ⟨-n, by ring⟩

/-- **Section 1 (`main.tex:235`)**: If $a$ and $b$ are not relatively prime, then there is at most
one natural prime $p$ satisfying $p \equiv b \pmod a$ (necessarily equal to $\gcd(a, b)$ when one
exists). -/
theorem subsingleton_prime_zmodEq_of_not_isCoprime {a b : ℤ} (hncop : ¬ IsCoprime a b) :
    {p : ℕ | p.Prime ∧ (p : ℤ) ≡ b [ZMOD a]}.Subsingleton := by
  rintro p₁ ⟨hp₁, hmod₁⟩ p₂ ⟨hp₂, hmod₂⟩
  rcases eq_or_ne a 0 with rfl | ha
  · rw [Int.modEq_zero_iff] at hmod₁ hmod₂
    exact Nat.cast_inj.mp (hmod₁.trans hmod₂.symm)
  · let g : ℕ := Int.gcd a b
    have hg_ne1 : g ≠ 1 := fun h1 ↦ hncop (Int.isCoprime_iff_gcd_eq_one.mpr h1)
    have hg_pos : 0 < g := Int.gcd_pos_of_ne_zero_left b ha
    have hg_gt1 : 1 < g := by omega
    have hg_dvd_a : (g : ℤ) ∣ a := Int.gcd_dvd_left a b
    have hg_dvd_b : (g : ℤ) ∣ b := Int.gcd_dvd_right a b
    have hg_dvd_p₁ : g ∣ p₁ := by
      have hdiff : (g : ℤ) ∣ (p₁ : ℤ) - b := dvd_trans hg_dvd_a (Int.modEq_iff_dvd.mp hmod₁.symm)
      have hp₁z : (g : ℤ) ∣ (p₁ : ℤ) := by
        simpa using dvd_add hdiff hg_dvd_b
      exact Int.natCast_dvd_natCast.mp hp₁z
    have hg_dvd_p₂ : g ∣ p₂ := by
      have hdiff : (g : ℤ) ∣ (p₂ : ℤ) - b := dvd_trans hg_dvd_a (Int.modEq_iff_dvd.mp hmod₂.symm)
      have hp₂z : (g : ℤ) ∣ (p₂ : ℤ) := by
        simpa using dvd_add hdiff hg_dvd_b
      exact Int.natCast_dvd_natCast.mp hp₂z
    have hp₁_eq : g = p₁ := (hp₁.eq_one_or_self_of_dvd g hg_dvd_p₁).resolve_left (by omega)
    have hp₂_eq : g = p₂ := (hp₂.eq_one_or_self_of_dvd g hg_dvd_p₂).resolve_left (by omega)
    exact hp₁_eq.symm.trans hp₂_eq

end Papers.arxiv_2411_03330
