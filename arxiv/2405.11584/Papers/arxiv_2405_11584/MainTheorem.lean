module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klaus Metsch, "On the treewidth of
   generalized q-Kneser graphs", arXiv:2405.11584 (v1), https://arxiv.org/abs/2405.11584. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11584.ThresholdDichotomy
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.FieldTheory.Finite.GaloisField

import Papers.arxiv_2405_11584.SeparatorCounting
import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomialBounds
import Mathlib.Data.Int.Interval

/-!
# Main Treewidth Theorems for Generalized $q$-Kneser Graphs

Formalizes the main treewidth formulas and corollaries from Section 1 of Klaus Metsch, "On the
treewidth of generalized $q$-Kneser graphs" (`arXiv:2405.11584v1`), under standard Lean axioms:

1. **Main treewidth formula (`treewidth_qKneserGraph_eq`)**: exact evaluation of
   $\mathrm{tw}(K_q(V, k, t)) = \binom{\dim_F V}{k}_q - \binom{\dim_F V - t}{k - t}_q - 1$
   whenever $\dim_F V > 3k - 2t + \epsilon(q)$ (for $t \le \epsilon(q)$) or
   $\dim_F V > 3k - t + 1 - 2\sqrt{t - \epsilon(q)}$ (for $t > \epsilon(q)$), deduced from
   `exists_le_epsQ_or_le_sqrt_of_treewidth_ne` in `ThresholdDichotomy`.
2. **Uniform linear corollary (`treewidth_qKneserGraph_eq_of_three_mul_sub_add_nine_le`)**: exact
   treewidth formula whenever $\dim_F V \ge 3k - t + 9$ for any finite field.
3. **All-$n \ge 2k$ corollary for $q \ge 9$ (`treewidth_qKneserGraph_eq_of_nine_le_of_lt_sqrt`)**:
   exact treewidth formula for all $\dim_F V \ge 2k$ when $q \ge 9$ and
   $t > k + 3 - 2\sqrt{k + 2}$.
4. **Quadratic-threshold theorem (`treewidth_qKneserGraph_eq_of_two_mul_mul_add_le`)**: exact
   treewidth formula whenever $\dim_F V \ge 2t(k - t + 1) + k + 1$.
5. **Prime-power formulations and concrete witnesses**: Galois-field and `IsPrimePow` variants
   together with concrete evaluations over `ZMod 2` and `GaloisField 3 2`.

## Main declarations

* `Papers.«arxiv-2405.11584».treewidth_qKneserGraph_eq`: Section 1 main theorem.
* `Papers.«arxiv-2405.11584».treewidth_qKneserGraph_eq_of_three_mul_sub_add_nine_le`: uniform
  $\dim_F V \ge 3k - t + 9$ corollary.
* `Papers.«arxiv-2405.11584».treewidth_qKneserGraph_eq_of_nine_le_of_lt_sqrt`:
  all-$\dim_F V \ge 2k$ corollary for $q \ge 9$.
* `Papers.«arxiv-2405.11584».treewidth_qKneserGraph_eq_of_two_mul_mul_add_le`:
  quadratic-threshold treewidth theorem.
* `Papers.«arxiv-2405.11584».treewidth_qKneserGraph_galoisField_eq_of_two_mul_mul_add_le`,
  `Papers.«arxiv-2405.11584».exists_treewidth_qKneserGraph_eq_of_two_mul_mul_add_le`,
  `Papers.«arxiv-2405.11584».treewidth_qKneserGraph_galoisField_eq`,
  `Papers.«arxiv-2405.11584».treewidth_qKneserGraph_galoisField_eq_of_three_mul_sub_add_nine_le`,
  `Papers.«arxiv-2405.11584».treewidth_qKneserGraph_galoisField_eq_of_nine_le_of_lt_sqrt`,
  `Papers.«arxiv-2405.11584».exists_treewidth_qKneserGraph_eq_of_isPrimePow`,
  `Papers.«arxiv-2405.11584».exists_treewidth_qKneserGraph_eq_of_three_mul_sub_add_nine_le`,
  `Papers.«arxiv-2405.11584».exists_treewidth_qKneserGraph_eq_of_nine_le_of_lt_sqrt`:
  prime-power existence and Galois-field formulations.
* `Papers.«arxiv-2405.11584».treewidth_qKneserGraph_zmod_two_fin_fourteen`,
  `Papers.«arxiv-2405.11584».treewidth_qKneserGraph_zmod_two_fin_twentyThree`,
  `Papers.«arxiv-2405.11584».treewidth_qKneserGraph_galoisField_three_two_fin_six`:
  concrete non-vacuity witnesses.

## Source correspondence

* Section 1 (Introduction):
  - Theorem `\ref{Liubound}`: `treewidth_qKneserGraph_eq_of_two_mul_mul_add_le`.
  - Theorem `\ref{main1}`: `treewidth_qKneserGraph_eq`.
  - Corollary `\ref{maincor1}`: `treewidth_qKneserGraph_eq_of_three_mul_sub_add_nine_le`.
  - Corollary `\ref{maincor2}`: `treewidth_qKneserGraph_eq_of_nine_le_of_lt_sqrt`.
-/

public section

namespace Papers.arxiv_2405_11584

/-! ### 1. Main Treewidth Theorems and Corollaries -/

section MainTheorems

/-- **Main Treewidth Theorem for Generalized $q$-Kneser Graphs**: over any finite field $F$ of
order $q = \mathrm{Nat.card}\, F$ and finite-dimensional $F$-vector space $V$, if $1 \le t < k$,
$2k \le \dim_F V$, and either $t \le \epsilon(q)$ with $3k - 2t + \epsilon(q) < \dim_F V$ or
$\epsilon(q) < t$ with $3k - t + 1 - 2\sqrt{t - \epsilon(q)} < \dim_F V$, then
$\mathrm{tw}(K_q(V, k, t)) = \binom{\dim_F V}{k}_q - \binom{\dim_F V - t}{k - t}_q - 1$. -/
theorem treewidth_qKneserGraph_eq
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {k t : ℕ} (ht : 1 ≤ t) (htk : t < k) (hkV : 2 * k ≤ Module.finrank F V)
    (hn : (t ≤ epsQ (Nat.card F) ∧
          3 * k - 2 * t + epsQ (Nat.card F) < Module.finrank F V) ∨
        (epsQ (Nat.card F) < t ∧
          (3 : ℝ) * k - t + 1 - 2 * Real.sqrt ((t : ℝ) - epsQ (Nat.card F)) <
            (Module.finrank F V : ℝ))) :
    (qKneserGraph F V k t).treewidth =
      qBinom (Nat.card F) (Module.finrank F V) k -
        qBinom (Nat.card F) (Module.finrank F V - t) (k - t) - 1 := by
  by_contra hne
  rcases exists_le_epsQ_or_le_sqrt_of_treewidth_ne (F := F) (V := V) ht htk hkV hne with
    ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases hn with ⟨g1, g2⟩ | ⟨g1, g2⟩
    · omega
    · omega
  · rcases hn with ⟨g1, g2⟩ | ⟨g1, g2⟩
    · omega
    · linarith

private lemma epsQ_le_nine (q : ℕ) : epsQ q ≤ 9 := by
  rw [epsQ_def]
  split_ifs <;> omega

/-- **Uniform Linear Treewidth Corollary**: over any finite field $F$ of order
$q = \mathrm{Nat.card}\, F$ and finite-dimensional $F$-vector space $V$, for all integers
$1 \le t < k$ and $\dim_F V \ge 3k - t + 9$,
$\mathrm{tw}(K_q(V, k, t)) = \binom{\dim_F V}{k}_q - \binom{\dim_F V - t}{k - t}_q - 1$. -/
theorem treewidth_qKneserGraph_eq_of_three_mul_sub_add_nine_le
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {k t : ℕ} (ht : 1 ≤ t) (htk : t < k) (hn : 3 * k - t + 9 ≤ Module.finrank F V) :
    (qKneserGraph F V k t).treewidth =
      qBinom (Nat.card F) (Module.finrank F V) k -
        qBinom (Nat.card F) (Module.finrank F V - t) (k - t) - 1 := by
  have hkV : 2 * k ≤ Module.finrank F V := by omega
  refine treewidth_qKneserGraph_eq (F := F) (V := V) ht htk hkV ?_
  by_cases hteps : t ≤ epsQ (Nat.card F)
  · left
    have heps9 : epsQ (Nat.card F) ≤ 9 := epsQ_le_nine (Nat.card F)
    exact ⟨hteps, by omega⟩
  · right
    have heps_lt : epsQ (Nat.card F) < t := Nat.lt_of_not_ge hteps
    refine ⟨heps_lt, ?_⟩
    have hsqrt_nn : 0 ≤ Real.sqrt ((t : ℝ) - epsQ (Nat.card F)) := Real.sqrt_nonneg _
    have hnR : (3 : ℝ) * k - t + 9 ≤ (Module.finrank F V : ℝ) := by
      have ht3k : t ≤ 3 * k := by omega
      have hcast : ((3 * k - t + 9 : ℕ) : ℝ) = (3 : ℝ) * k - t + 9 := by
        zify [ht3k]
      rw [← hcast]
      exact_mod_cast hn
    linarith

/-- **All-Dimension Treewidth Corollary for $q \ge 9$**: over any finite field $F$ of order
$q = \mathrm{Nat.card}\, F \ge 9$ and finite-dimensional $F$-vector space $V$, if $1 \le t < k$,
$2k \le \dim_F V$, and $k + 3 - 2\sqrt{k + 2} < t$, then
$\mathrm{tw}(K_q(V, k, t)) = \binom{\dim_F V}{k}_q - \binom{\dim_F V - t}{k - t}_q - 1$. -/
theorem treewidth_qKneserGraph_eq_of_nine_le_of_lt_sqrt
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {k t : ℕ} (hq : 9 ≤ Nat.card F) (ht : 1 ≤ t) (htk : t < k)
    (hkV : 2 * k ≤ Module.finrank F V)
    (ht_gt : (k : ℝ) + 3 - 2 * Real.sqrt ((k : ℝ) + 2) < t) :
    (qKneserGraph F V k t).treewidth =
      qBinom (Nat.card F) (Module.finrank F V) k -
        qBinom (Nat.card F) (Module.finrank F V - t) (k - t) - 1 := by
  have heps : epsQ (Nat.card F) = 0 := epsQ_of_nine_le hq
  refine treewidth_qKneserGraph_eq (F := F) (V := V) ht htk hkV (Or.inr ⟨?_, ?_⟩)
  · rw [heps]
    omega
  · rw [heps, Nat.cast_zero, sub_zero]
    have hlt_sqrt : (k : ℝ) + 3 - t < 2 * Real.sqrt ((k : ℝ) + 2) := by linarith
    have hpos_lhs : 0 ≤ (k : ℝ) + 3 - t := by
      have htkR : (t : ℝ) < k := by exact_mod_cast htk
      linarith
    have hsq_lt : ((k : ℝ) + 3 - t) ^ 2 < (2 * Real.sqrt ((k : ℝ) + 2)) ^ 2 :=
      pow_lt_pow_left₀ hlt_sqrt hpos_lhs (by norm_num)
    have hsqrt_sq : (2 * Real.sqrt ((k : ℝ) + 2)) ^ 2 = 4 * ((k : ℝ) + 2) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      ring
    rw [hsqrt_sq] at hsq_lt
    have hid :
        4 * ((k : ℝ) + 2) - ((k : ℝ) + 3 - t) ^ 2 = 4 * (t : ℝ) - ((k : ℝ) - t + 1) ^ 2 := by
      ring
    have hsq_t : ((k : ℝ) - t + 1) ^ 2 < 4 * (t : ℝ) := by linarith
    have hkmt_lt : (k : ℝ) - t + 1 < 2 * Real.sqrt t := by
      have hlt_s : (k : ℝ) - t + 1 < Real.sqrt (4 * (t : ℝ)) := Real.lt_sqrt_of_sq_lt hsq_t
      have h4t : Real.sqrt (4 * (t : ℝ)) = 2 * Real.sqrt t := by
        rw [Real.sqrt_mul (by norm_num), (by norm_num : (4 : ℝ) = 2 ^ 2),
          Real.sqrt_sq (by norm_num)]
      linarith
    have hkV_R : 2 * (k : ℝ) ≤ (Module.finrank F V : ℝ) := by exact_mod_cast hkV
    linarith

private lemma epsQ_le_three_of_ne_two {q : ℕ} (hne2 : q ≠ 2) : epsQ q ≤ 3 := by
  rw [epsQ_def]
  split_ifs <;> omega

private lemma treewidth_qKneserGraph_eq_of_t_eq_one
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {k : ℕ} (hk : 2 ≤ k) (hn : 3 * k + 1 ≤ Module.finrank F V) :
    (qKneserGraph F V k 1).treewidth =
      qBinom (Nat.card F) (Module.finrank F V) k -
        qBinom (Nat.card F) (Module.finrank F V - 1) (k - 1) - 1 := by
  by_contra hne
  let q := Nat.card F
  let n := Module.finrank F V
  have hq2 : 2 ≤ q := Nat.lt_iff_add_one_le.mp Finite.one_lt_card
  have hkV : 2 * k ≤ n := by omega
  obtain ⟨s, hs1, hsum⟩ :=
    exists_subspace_pair_sum_bound (F := F) (V := V) le_rfl (by omega : 1 < k) hkV hne
  have hs0 : s = 0 := by omega
  subst hs0
  have h2k0 : 2 * 1 - k = 0 := by omega
  rw [h2k0, Finset.Icc_self, Finset.sum_singleton] at hsum
  simp only [qBinom_zero_right, one_mul, Nat.sub_zero] at hsum
  have hsum_nat :
      (((qBinom q (n - 1) (k - 1) : ℕ) : ℝ)) / 2 <
        ((qBinom q k 1 ^ 2 * qBinom q (n - 2) (k - 2) : ℕ) : ℝ) := by
    push_cast
    simpa only [qBinom_natCast, mul_one] using hsum
  have hnat : qBinom q (n - 1) (k - 1) < 2 * (qBinom q k 1 ^ 2 * qBinom q (n - 2) (k - 2)) := by
    have h2 : ((qBinom q (n - 1) (k - 1) : ℕ) : ℝ) <
        ((2 * (qBinom q k 1 ^ 2 * qBinom q (n - 2) (k - 2)) : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
      linarith
    exact_mod_cast h2
  have hrec : qBinom q (n - 1) (k - 1) * (q ^ (k - 1) - 1) =
      (q ^ (n - 1) - 1) * qBinom q (n - 2) (k - 2) := by
    have h := qBinom_succ_succ_mul_pow_sub_one q (n - 2) (k - 2)
    rw [show n - 2 + 1 = n - 1 by omega, show k - 2 + 1 = k - 1 by omega] at h
    rw [h, mul_comm]
  have hqb_pos : 0 < qBinom q (n - 2) (k - 2) := Nat.qBinom_pos q (by omega)
  have hfac_pos : 0 < (q - 1) ^ 2 * (q ^ (k - 1) - 1) := by
    have h1 : 1 ≤ q - 1 := by omega
    have h2 : 1 ≤ q ^ (k - 1) - 1 :=
      Nat.sub_pos_of_lt (lt_of_lt_of_le (by omega : 1 < q) (Nat.le_self_pow (by omega) q))
    positivity
  have hmul_lt := Nat.mul_lt_mul_of_pos_right hnat hfac_pos
  have hlhs_eq :
      qBinom q (n - 1) (k - 1) * ((q - 1) ^ 2 * (q ^ (k - 1) - 1)) =
        (q ^ (n - 1) - 1) * (q - 1) ^ 2 * qBinom q (n - 2) (k - 2) := by
    calc qBinom q (n - 1) (k - 1) * ((q - 1) ^ 2 * (q ^ (k - 1) - 1))
        = (qBinom q (n - 1) (k - 1) * (q ^ (k - 1) - 1)) * (q - 1) ^ 2 := by ring
      _ = (q ^ (n - 1) - 1) * (q - 1) ^ 2 * qBinom q (n - 2) (k - 2) := by rw [hrec]; ring
  have hrhs_eq :
      2 * (qBinom q k 1 ^ 2 * qBinom q (n - 2) (k - 2)) * ((q - 1) ^ 2 * (q ^ (k - 1) - 1)) =
        2 * (q ^ k - 1) ^ 2 * (q ^ (k - 1) - 1) * qBinom q (n - 2) (k - 2) := by
    calc 2 * (qBinom q k 1 ^ 2 * qBinom q (n - 2) (k - 2)) * ((q - 1) ^ 2 * (q ^ (k - 1) - 1))
        = 2 * (qBinom q k 1 * (q - 1)) ^ 2 * (q ^ (k - 1) - 1) * qBinom q (n - 2) (k - 2) := by
          ring
      _ = 2 * (q ^ k - 1) ^ 2 * (q ^ (k - 1) - 1) * qBinom q (n - 2) (k - 2) := by
          rw [qBinom_one_right_mul_sub_one q k]
  rw [hlhs_eq, hrhs_eq] at hmul_lt
  have hcmp :
      (q ^ (n - 1) - 1) * (q - 1) ^ 2 < 2 * (q ^ k - 1) ^ 2 * (q ^ (k - 1) - 1) :=
    Nat.lt_of_mul_lt_mul_right hmul_lt
  have hpow1 : q ^ k - 1 < q ^ k := Nat.sub_lt (by positivity) Nat.one_pos
  have hpow2 : q ^ (k - 1) - 1 < q ^ (k - 1) := Nat.sub_lt (by positivity) Nat.one_pos
  have hprod_lt : (q ^ k - 1) ^ 2 * (q ^ (k - 1) - 1) < q ^ (3 * k - 1) := by
    have hsq_lt : (q ^ k - 1) ^ 2 < (q ^ k) ^ 2 := by nlinarith
    have hmul : (q ^ k - 1) ^ 2 * (q ^ (k - 1) - 1) < (q ^ k) ^ 2 * q ^ (k - 1) := by
      nlinarith
    have hexp : (q ^ k) ^ 2 * q ^ (k - 1) = q ^ (3 * k - 1) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    exact hexp ▸ hmul
  have h2_le : 2 * (q ^ k - 1) ^ 2 * (q ^ (k - 1) - 1) + 2 ≤ q ^ (3 * k) := by
    have hstep1 : 2 * (q ^ k - 1) ^ 2 * (q ^ (k - 1) - 1) + 2 ≤ 2 * q ^ (3 * k - 1) := by
      have hassoc :
          2 * (q ^ k - 1) ^ 2 * (q ^ (k - 1) - 1) =
            2 * ((q ^ k - 1) ^ 2 * (q ^ (k - 1) - 1)) := by ring
      omega
    have hstep2 : 2 * q ^ (3 * k - 1) ≤ q * q ^ (3 * k - 1) :=
      Nat.mul_le_mul_right _ hq2
    have hstep3 : q * q ^ (3 * k - 1) = q ^ (3 * k) := by
      rw [← pow_succ']
      congr 1
      omega
    omega
  have h3k_le : q ^ (3 * k) ≤ q ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hsq1 : 1 ≤ (q - 1) ^ 2 := by
    have : 1 ≤ q - 1 := by omega
    nlinarith
  have hge_rhs : q ^ (n - 1) - 1 ≤ (q ^ (n - 1) - 1) * (q - 1) ^ 2 :=
    Nat.le_mul_of_pos_right _ (by omega)
  omega

private lemma treewidth_qKneserGraph_eq_of_two_two_small
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {k : ℕ} (hq : Nat.card F = 2) (hk3 : 3 ≤ k) (hk4 : k ≤ 4)
    (hn1 : 5 * k - 3 ≤ Module.finrank F V) (hn2 : Module.finrank F V ≤ 3 * k + 5) :
    (qKneserGraph F V k 2).treewidth =
      qBinom (Nat.card F) (Module.finrank F V) k -
        qBinom (Nat.card F) (Module.finrank F V - 2) (k - 2) - 1 := by
  by_contra hne
  let n := Module.finrank F V
  have hn1' : 5 * k - 3 ≤ n := hn1
  have hn2' : n ≤ 3 * k + 5 := hn2
  have hkV : 2 * k ≤ n := by omega
  obtain ⟨s, hs2, hsum⟩ :=
    exists_subspace_pair_sum_bound (F := F) (V := V) (by omega : 1 ≤ 2) (by omega : 2 < k) hkV hne
  have hsum_nat :
      ((qBinom 2 (n - 2) (k - 2) : ℕ) : ℝ) / 2 <
        ((∑ i ∈ Finset.Icc (2 * 2 - k) s,
          qBinom 2 s i * qBinom 2 (k - i) (2 - i) ^ 2 *
            qBinom 2 (n - (2 * 2 - i)) (k - (2 * 2 - i)) : ℕ) : ℝ) := by
    have hq' : (Nat.card F : ℝ) = ((2 : ℕ) : ℝ) := by exact_mod_cast hq
    rw [hq'] at hsum
    push_cast
    simpa only [qBinom_natCast] using hsum
  have hnat :
      qBinom 2 (n - 2) (k - 2) <
        2 * ∑ i ∈ Finset.Icc (2 * 2 - k) s,
          qBinom 2 s i * qBinom 2 (k - i) (2 - i) ^ 2 *
            qBinom 2 (n - (2 * 2 - i)) (k - (2 * 2 - i)) := by
    have h2 : ((qBinom 2 (n - 2) (k - 2) : ℕ) : ℝ) <
        ((2 * ∑ i ∈ Finset.Icc (2 * 2 - k) s,
          qBinom 2 s i * qBinom 2 (k - i) (2 - i) ^ 2 *
            qBinom 2 (n - (2 * 2 - i)) (k - (2 * 2 - i)) : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
      linarith
    exact_mod_cast h2
  interval_cases k <;> interval_cases n <;> interval_cases s <;>
    exact absurd hnat (by decide)

/-- **Quadratic-threshold treewidth formula for generalized $q$-Kneser graphs**: over any finite
field $F$ of order $q = \mathrm{Nat.card}\, F$ and finite-dimensional $F$-vector space $V$,
for all integers $1 \le t < k$ and $\dim_F V \ge 2t(k - t + 1) + k + 1$,
$\mathrm{tw}(K_q(V, k, t)) = \binom{\dim_F V}{k}_q - \binom{\dim_F V - t}{k - t}_q - 1$. -/
theorem treewidth_qKneserGraph_eq_of_two_mul_mul_add_le
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {k t : ℕ} (ht : 1 ≤ t) (htk : t < k)
    (hn : 2 * t * (k - t + 1) + k + 1 ≤ Module.finrank F V) :
    (qKneserGraph F V k t).treewidth =
      qBinom (Nat.card F) (Module.finrank F V) k -
        qBinom (Nat.card F) (Module.finrank F V - t) (k - t) - 1 := by
  let q := Nat.card F
  let n := Module.finrank F V
  have hq2 : 2 ≤ q := Nat.lt_iff_add_one_le.mp Finite.one_lt_card
  have hquad_ge : k ≤ t * (k - t + 1) := by
    have hprod : 0 ≤ ((t : ℤ) - 1) * ((k : ℤ) - t) :=
      mul_nonneg (by omega) (by omega)
    zify [ht, htk.le]
    linarith
  have h3k1 : 3 * k + 1 ≤ n := by
    change 2 * t * (k - t + 1) + k + 1 ≤ n at hn
    have : 2 * k ≤ 2 * (t * (k - t + 1)) := Nat.mul_le_mul_left 2 hquad_ge
    linarith [show 2 * t * (k - t + 1) = 2 * (t * (k - t + 1)) by ring]
  have hkV : 2 * k ≤ n := by omega
  by_cases hH :
      (t ≤ epsQ q ∧ 3 * k - 2 * t + epsQ q < n) ∨
        (epsQ q < t ∧
          (3 : ℝ) * k - t + 1 - 2 * Real.sqrt ((t : ℝ) - epsQ q) < (n : ℝ))
  · exact treewidth_qKneserGraph_eq (F := F) (V := V) ht htk hkV hH
  · have hteps : t ≤ epsQ q := by
      by_contra hgt
      apply hH
      right
      refine ⟨Nat.lt_of_not_ge hgt, ?_⟩
      have hsqrt_nn : 0 ≤ Real.sqrt ((t : ℝ) - epsQ q) := Real.sqrt_nonneg _
      have h3k1_R : (3 : ℝ) * k + 1 ≤ (n : ℝ) := by exact_mod_cast h3k1
      have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
      linarith
    have hn_le : n ≤ 3 * k - 2 * t + epsQ q := by
      by_contra hgt
      exact hH (Or.inl ⟨hteps, Nat.lt_of_not_ge hgt⟩)
    rcases eq_or_lt_of_le ht with rfl | ht2
    · exact treewidth_qKneserGraph_eq_of_t_eq_one (F := F) (V := V) (by omega) h3k1
    · have hq_eq2 : q = 2 := by
        by_contra hne2
        have heps3 := epsQ_le_three_of_ne_two hne2
        omega
      have heps9 : epsQ q = 9 := by rw [hq_eq2]; exact epsQ_two
      have ht_le4 : t ≤ 4 := by omega
      interval_cases t
      · exact treewidth_qKneserGraph_eq_of_two_two_small (F := F) (V := V) hq_eq2
          (by omega) (by omega) (by change 2 * 2 * (k - 2 + 1) + k + 1 ≤ n at hn; omega)
          (by omega)
      · change 2 * 3 * (k - 3 + 1) + k + 1 ≤ n at hn
        omega
      · change 2 * 4 * (k - 4 + 1) + k + 1 ≤ n at hn
        omega

end MainTheorems

/-! ### 2. Prime-Power Formulations and Concrete Witnesses -/

section PrimePowerAndWitnesses

/-- Galois-field specialization of the quadratic-threshold treewidth theorem on
`Fin n → GaloisField p m` for prime power order $q = p^m$ ($p$ prime, $m \ne 0$). -/
theorem treewidth_qKneserGraph_galoisField_eq_of_two_mul_mul_add_le
    {p m n k t : ℕ} [Fact p.Prime] (hm : m ≠ 0) (ht : 1 ≤ t) (htk : t < k)
    (hn : 2 * t * (k - t + 1) + k + 1 ≤ n) :
    (qKneserGraph (GaloisField p m) (Fin n → GaloisField p m) k t).treewidth =
      qBinom (p ^ m) n k - qBinom (p ^ m) (n - t) (k - t) - 1 := by
  have hcard : Nat.card (GaloisField p m) = p ^ m := GaloisField.card p m hm
  have hdim : Module.finrank (GaloisField p m) (Fin n → GaloisField p m) = n :=
    Module.finrank_fin_fun (GaloisField p m)
  have h := treewidth_qKneserGraph_eq_of_two_mul_mul_add_le
    (F := GaloisField p m) (V := Fin n → GaloisField p m) ht htk (by rw [hdim]; exact hn)
  rwa [hcard, hdim] at h

/-- Prime-power existence formulation of the quadratic-threshold treewidth theorem. -/
theorem exists_treewidth_qKneserGraph_eq_of_two_mul_mul_add_le
    {q n k t : ℕ} (hq : IsPrimePow q) (ht : 1 ≤ t) (htk : t < k)
    (hn : 2 * t * (k - t + 1) + k + 1 ≤ n) :
    ∃ (p m : ℕ) (_ : Fact p.Prime), m ≠ 0 ∧ p ^ m = q ∧
      (qKneserGraph (GaloisField p m) (Fin n → GaloisField p m) k t).treewidth =
        qBinom q n k - qBinom q (n - t) (k - t) - 1 := by
  rw [isPrimePow_nat_iff] at hq
  obtain ⟨p, m, hp, hm, rfl⟩ := hq
  have : Fact p.Prime := ⟨hp⟩
  exact ⟨p, m, inferInstance, hm.ne', rfl,
    treewidth_qKneserGraph_galoisField_eq_of_two_mul_mul_add_le hm.ne' ht htk hn⟩

/-- Galois-field specialization of the main treewidth theorem on `Fin n → GaloisField p m` for
prime power order $q = p^m$ ($p$ prime, $m \ne 0$). -/
theorem treewidth_qKneserGraph_galoisField_eq
    {p m n k t : ℕ} [Fact p.Prime] (hm : m ≠ 0) (ht : 1 ≤ t) (htk : t < k) (hkn : 2 * k ≤ n)
    (hn : (t ≤ epsQ (p ^ m) ∧ 3 * k - 2 * t + epsQ (p ^ m) < n) ∨
        (epsQ (p ^ m) < t ∧
          (3 : ℝ) * k - t + 1 - 2 * Real.sqrt ((t : ℝ) - epsQ (p ^ m)) < (n : ℝ))) :
    (qKneserGraph (GaloisField p m) (Fin n → GaloisField p m) k t).treewidth =
      qBinom (p ^ m) n k - qBinom (p ^ m) (n - t) (k - t) - 1 := by
  have hcard : Nat.card (GaloisField p m) = p ^ m := GaloisField.card p m hm
  have hdim : Module.finrank (GaloisField p m) (Fin n → GaloisField p m) = n :=
    Module.finrank_fin_fun (GaloisField p m)
  have h := treewidth_qKneserGraph_eq
    (F := GaloisField p m) (V := Fin n → GaloisField p m) ht htk
    (by rw [hdim]; exact hkn) (by rwa [hcard, hdim])
  rwa [hcard, hdim] at h

/-- Galois-field specialization of the uniform $n \ge 3k - t + 9$ treewidth corollary on
`Fin n → GaloisField p m`. -/
theorem treewidth_qKneserGraph_galoisField_eq_of_three_mul_sub_add_nine_le
    {p m n k t : ℕ} [Fact p.Prime] (hm : m ≠ 0) (ht : 1 ≤ t) (htk : t < k)
    (hn : 3 * k - t + 9 ≤ n) :
    (qKneserGraph (GaloisField p m) (Fin n → GaloisField p m) k t).treewidth =
      qBinom (p ^ m) n k - qBinom (p ^ m) (n - t) (k - t) - 1 := by
  have hcard : Nat.card (GaloisField p m) = p ^ m := GaloisField.card p m hm
  have hdim : Module.finrank (GaloisField p m) (Fin n → GaloisField p m) = n :=
    Module.finrank_fin_fun (GaloisField p m)
  have h := treewidth_qKneserGraph_eq_of_three_mul_sub_add_nine_le
    (F := GaloisField p m) (V := Fin n → GaloisField p m) ht htk (by rw [hdim]; exact hn)
  rwa [hcard, hdim] at h

/-- Galois-field specialization of the all-$n \ge 2k$ treewidth corollary for $p^m \ge 9$ on
`Fin n → GaloisField p m`. -/
theorem treewidth_qKneserGraph_galoisField_eq_of_nine_le_of_lt_sqrt
    {p m n k t : ℕ} [Fact p.Prime] (hm : m ≠ 0) (hq : 9 ≤ p ^ m) (ht : 1 ≤ t) (htk : t < k)
    (hkn : 2 * k ≤ n) (ht_gt : (k : ℝ) + 3 - 2 * Real.sqrt ((k : ℝ) + 2) < t) :
    (qKneserGraph (GaloisField p m) (Fin n → GaloisField p m) k t).treewidth =
      qBinom (p ^ m) n k - qBinom (p ^ m) (n - t) (k - t) - 1 := by
  have hcard : Nat.card (GaloisField p m) = p ^ m := GaloisField.card p m hm
  have hdim : Module.finrank (GaloisField p m) (Fin n → GaloisField p m) = n :=
    Module.finrank_fin_fun (GaloisField p m)
  have h := treewidth_qKneserGraph_eq_of_nine_le_of_lt_sqrt
    (F := GaloisField p m) (V := Fin n → GaloisField p m)
    (by rw [hcard]; exact hq) ht htk (by rw [hdim]; exact hkn) ht_gt
  rwa [hcard, hdim] at h

/-- Prime-power existence formulation of the main treewidth theorem: for every prime power $q$,
there exists a finite field $F$ of order $q$ such that $K_q(F^n, k, t)$ achieves the exact
treewidth under either threshold condition. -/
theorem exists_treewidth_qKneserGraph_eq_of_isPrimePow
    {q n k t : ℕ} (hq : IsPrimePow q) (ht : 1 ≤ t) (htk : t < k) (hkn : 2 * k ≤ n)
    (hn : (t ≤ epsQ q ∧ 3 * k - 2 * t + epsQ q < n) ∨
        (epsQ q < t ∧ (3 : ℝ) * k - t + 1 - 2 * Real.sqrt ((t : ℝ) - epsQ q) < (n : ℝ))) :
    ∃ (p m : ℕ) (_ : Fact p.Prime), m ≠ 0 ∧ p ^ m = q ∧
      (qKneserGraph (GaloisField p m) (Fin n → GaloisField p m) k t).treewidth =
        qBinom q n k - qBinom q (n - t) (k - t) - 1 := by
  rw [isPrimePow_nat_iff] at hq
  obtain ⟨p, m, hp, hm, rfl⟩ := hq
  have : Fact p.Prime := ⟨hp⟩
  exact ⟨p, m, inferInstance, hm.ne', rfl,
    treewidth_qKneserGraph_galoisField_eq hm.ne' ht htk hkn hn⟩

/-- Prime-power existence formulation of the uniform $n \ge 3k - t + 9$ treewidth corollary. -/
theorem exists_treewidth_qKneserGraph_eq_of_three_mul_sub_add_nine_le
    {q n k t : ℕ} (hq : IsPrimePow q) (ht : 1 ≤ t) (htk : t < k) (hn : 3 * k - t + 9 ≤ n) :
    ∃ (p m : ℕ) (_ : Fact p.Prime), m ≠ 0 ∧ p ^ m = q ∧
      (qKneserGraph (GaloisField p m) (Fin n → GaloisField p m) k t).treewidth =
        qBinom q n k - qBinom q (n - t) (k - t) - 1 := by
  rw [isPrimePow_nat_iff] at hq
  obtain ⟨p, m, hp, hm, rfl⟩ := hq
  have : Fact p.Prime := ⟨hp⟩
  exact ⟨p, m, inferInstance, hm.ne', rfl,
    treewidth_qKneserGraph_galoisField_eq_of_three_mul_sub_add_nine_le hm.ne' ht htk hn⟩

/-- Prime-power existence formulation of the all-$n \ge 2k$ treewidth corollary for $q \ge 9$. -/
theorem exists_treewidth_qKneserGraph_eq_of_nine_le_of_lt_sqrt
    {q n k t : ℕ} (hq : IsPrimePow q) (hq9 : 9 ≤ q) (ht : 1 ≤ t) (htk : t < k)
    (hkn : 2 * k ≤ n) (ht_gt : (k : ℝ) + 3 - 2 * Real.sqrt ((k : ℝ) + 2) < t) :
    ∃ (p m : ℕ) (_ : Fact p.Prime), m ≠ 0 ∧ p ^ m = q ∧
      (qKneserGraph (GaloisField p m) (Fin n → GaloisField p m) k t).treewidth =
        qBinom q n k - qBinom q (n - t) (k - t) - 1 := by
  rw [isPrimePow_nat_iff] at hq
  obtain ⟨p, m, hp, hm, rfl⟩ := hq
  have : Fact p.Prime := ⟨hp⟩
  exact ⟨p, m, inferInstance, hm.ne', rfl,
    treewidth_qKneserGraph_galoisField_eq_of_nine_le_of_lt_sqrt hm.ne' hq9 ht htk hkn ht_gt⟩

/-- Concrete non-vacuity witness over `ZMod 2` ($k = 2, t = 1, n = 14$): satisfies both the first
case of the main theorem ($\epsilon(2) = 9$) and the uniform $n \ge 3k - t + 9$ corollary. -/
theorem treewidth_qKneserGraph_zmod_two_fin_fourteen :
    (qKneserGraph (ZMod 2) (Fin 14 → ZMod 2) 2 1).treewidth =
      qBinom 2 14 2 - qBinom 2 13 1 - 1 := by
  have h := treewidth_qKneserGraph_eq_of_three_mul_sub_add_nine_le
    (F := ZMod 2) (V := Fin 14 → ZMod 2) (k := 2) (t := 1) (by decide) (by decide) (by
      rw [Module.finrank_fin_fun])
  rwa [Nat.card_zmod, Module.finrank_fin_fun] at h

/-- Concrete non-vacuity witness over `ZMod 2` ($k = 11, t = 10, n = 23$): satisfies the second
case ($t > \epsilon(2) = 9$) of the main theorem below the uniform $3k - t + 9$ threshold. -/
theorem treewidth_qKneserGraph_zmod_two_fin_twentyThree :
    (qKneserGraph (ZMod 2) (Fin 23 → ZMod 2) 11 10).treewidth =
      qBinom 2 23 11 - qBinom 2 13 1 - 1 := by
  have h := treewidth_qKneserGraph_eq
    (F := ZMod 2) (V := Fin 23 → ZMod 2) (k := 11) (t := 10) (by decide) (by decide) (by
      rw [Module.finrank_fin_fun]
      decide) (by
      right
      rw [Nat.card_zmod, epsQ_two, Module.finrank_fin_fun]
      refine ⟨by decide, ?_⟩
      norm_num)
  rwa [Nat.card_zmod, Module.finrank_fin_fun] at h

/-- Concrete non-vacuity witness over `GaloisField 3 2` ($q = 9, k = 3, t = 2, n = 6$): satisfies
the all-$n \ge 2k$ corollary for $q \ge 9$ since $2 > 3 + 3 - 2\sqrt{5}$. -/
theorem treewidth_qKneserGraph_galoisField_three_two_fin_six :
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    (qKneserGraph (GaloisField 3 2) (Fin 6 → GaloisField 3 2) 3 2).treewidth =
      qBinom 9 6 3 - qBinom 9 4 1 - 1 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h := treewidth_qKneserGraph_galoisField_eq_of_nine_le_of_lt_sqrt
    (p := 3) (m := 2) (n := 6) (k := 3) (t := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  · simpa using h
  · have hlt : (4 : ℝ) < 2 * Real.sqrt ((3 : ℝ) + 2) := by
      have hsq : (4 : ℝ) ^ 2 < 20 := by norm_num
      have h1 : (4 : ℝ) < Real.sqrt 20 := Real.lt_sqrt_of_sq_lt hsq
      have h20 : Real.sqrt 20 = 2 * Real.sqrt ((3 : ℝ) + 2) := by
        rw [(by norm_num : (20 : ℝ) = 2 ^ 2 * ((3 : ℝ) + 2)),
          Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
      linarith
    norm_num at hlt ⊢
    linarith

end PrimePowerAndWitnesses

end Papers.arxiv_2405_11584
