module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   José Joaquín Bernal, "Generalized Reed-Muller codes: A new construction of information sets",
   arXiv:2401.16911 (v1), https://arxiv.org/abs/2401.16911. Original paper copyright (c) 2024
   José Joaquín Bernal, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import PaperLib.NumberTheory.Cyclotomic.Coset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat

/-!
# $q$-Weight and Low-Weight Shells $\Omega(1)$ and $\Omega(2)$

Formalization of the $q$-ary digit-sum weight (`qWeight`) and the low-weight exponent shells
$\Omega(1)$ and $\Omega(2) = B_1 \cup B_2$ in $\mathbb{Z}/(q^m - 1)\mathbb{Z}$
(`arXiv:2401.16911v1`, Sections IV and V.A–V.B).

## Main declarations

* `Papers.«arxiv-2401.16911».qWeight`, `Papers.«arxiv-2401.16911».qWeight_sub_of_le`,
  `Papers.«arxiv-2401.16911».qWeight_mul_pow_mod_pow_sub_one`,
  `Papers.«arxiv-2401.16911».qWeight_add_le`, `Papers.«arxiv-2401.16911».mul_sub_one_le_qWeight`.
* `Papers.«arxiv-2401.16911».weightShell`, `Papers.«arxiv-2401.16911».weightOneSet`,
  `Papers.«arxiv-2401.16911».weightTwoB1`, `Papers.«arxiv-2401.16911».weightTwoB2`,
  `Papers.«arxiv-2401.16911».weightShell_one_eq_weightOneSet`,
  `Papers.«arxiv-2401.16911».weightShell_two_eq_union`.

## Source correspondence

* `main.tex`: Definition 14 (lines 303–307), $\Omega(K)$
  (lines 335–337), Lemma 17 proof (lines 358–361), and `\label{D-estrella}`
  (lines 390–395).
-/

public section

namespace Papers.arxiv_2401_16911

/-! ### 1. $q$-ary expansion and $q$-weight -/

/-- The $q$-weight $\mathrm{wt}_q(k)$ of a natural number $k$, defined as the sum of its
base-$q$ digits. -/
def qWeight (q k : ℕ) : ℕ :=
  (Nat.digits q k).sum

theorem qWeight_def (q k : ℕ) : qWeight q k = (Nat.digits q k).sum := by
  rw [qWeight]

@[simp, grind =]
theorem qWeight_zero (q : ℕ) : qWeight q 0 = 0 := by
  simp [qWeight]

theorem qWeight_of_lt {q k : ℕ} (hk : k < q) : qWeight q k = k := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · rw [qWeight, Nat.digits_of_lt q k hk0 hk, List.sum_singleton]

theorem qWeight_add_mul {q d k : ℕ} (hq : 1 < q) (hd : d < q) :
    qWeight q (d + q * k) = d + qWeight q k := by
  rcases eq_or_ne (d + q * k) 0 with h0 | h0
  · have hd0 : d = 0 := by omega
    have hk0 : k = 0 := by nlinarith
    simp [hd0, hk0]
  · have hdk : d ≠ 0 ∨ k ≠ 0 := by by_contra! h; simp [h.1, h.2] at h0
    rw [qWeight, Nat.digits_add q hq d k hd hdk, List.sum_cons, ← qWeight]

theorem qWeight_div_add_mod {q k : ℕ} (hq : 1 < q) :
    qWeight q k = k % q + qWeight q (k / q) := by
  conv_lhs => rw [← Nat.mod_add_div k q]
  exact qWeight_add_mul hq (Nat.mod_lt k (by omega))

@[simp]
theorem qWeight_eq_zero_iff {q k : ℕ} (hq : 1 < q) : qWeight q k = 0 ↔ k = 0 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · rw [qWeight_div_add_mod hq]
      refine ⟨fun h ↦ ?_, fun h ↦ by contradiction⟩
      have hmod : k % q = 0 := by omega
      have hdiv : k / q = 0 := (ih (k / q) (Nat.div_lt_self (by omega) hq)).mp (by omega)
      have hdecomp : k = k % q + q * (k / q) := (Nat.mod_add_div k q).symm
      rw [hmod, hdiv, mul_zero, add_zero] at hdecomp
      exact hdecomp

theorem qWeight_pos_iff {q k : ℕ} (hq : 1 < q) : 0 < qWeight q k ↔ 0 < k := by
  rw [Nat.pos_iff_ne_zero, Nat.pos_iff_ne_zero, not_iff_not, qWeight_eq_zero_iff hq]

/-- Adding $c \cdot q^m$ to $k_0 < q^m$ adds the $q$-weights without carries. -/
theorem qWeight_add_mul_pow {q m k₀ c : ℕ} (hq : 1 < q) (hk₀ : k₀ < q ^ m) :
    qWeight q (k₀ + c * q ^ m) = qWeight q k₀ + qWeight q c := by
  induction m generalizing k₀ with
  | zero =>
    have hk0 : k₀ = 0 := by simpa using hk₀
    simp [hk0]
  | succ m ih =>
    have hq_pos : 0 < q := by omega
    have hdiv : k₀ / q < q ^ m := by rw [Nat.div_lt_iff_lt_mul hq_pos, ← pow_succ]; exact hk₀
    have hrew : k₀ + c * q ^ (m + 1) = k₀ % q + q * (k₀ / q + c * q ^ m) := by
      calc
        k₀ + c * q ^ (m + 1) = (k₀ % q + q * (k₀ / q)) + c * (q ^ m * q) := by
          rw [Nat.mod_add_div, pow_succ]
        _ = k₀ % q + q * (k₀ / q + c * q ^ m) := by ring
    rw [hrew, qWeight_add_mul hq (Nat.mod_lt k₀ hq_pos), ih hdiv,
      qWeight_div_add_mod hq (k := k₀), add_assoc]

/-- Adding $1$ increases `qWeight` by at most $1$. -/
theorem qWeight_succ_le {q : ℕ} (hq : 1 < q) (k : ℕ) :
    qWeight q (k + 1) ≤ qWeight q k + 1 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · simp [qWeight_of_lt hq]
    · have hq_pos : 0 < q := by omega
      have hmod_lt : k % q < q := Nat.mod_lt k hq_pos
      have hk_div_lt : k / q < k := Nat.div_lt_self (Nat.pos_of_ne_zero hk) hq
      rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hmod_lt) with hlt | heq
      · have hrew : k + 1 = (k % q + 1) + q * (k / q) := by
          have := (Nat.mod_add_div k q).symm; omega
        rw [hrew, qWeight_add_mul hq (by omega), qWeight_div_add_mod hq (k := k)]
        omega
      · have hrew : k + 1 = 0 + q * (k / q + 1) := by
          have h1 : k % q + 1 = q := by omega
          have h2 : k % q + q * (k / q) = k := Nat.mod_add_div k q
          calc
            k + 1 = (k % q + 1) + q * (k / q) := by omega
            _ = q + q * (k / q) := by rw [h1]
            _ = 0 + q * (k / q + 1) := by ring
        rw [hrew, qWeight_add_mul hq hq_pos, zero_add, qWeight_div_add_mod hq (k := k)]
        have := ih (k / q) hk_div_lt
        omega

/-- Subadditivity of $q$-weight under addition: $\mathrm{wt}_q(a + b) \le \mathrm{wt}_q(a) +
\mathrm{wt}_q(b)$. -/
theorem qWeight_add_le {q : ℕ} (hq : 1 < q) (a b : ℕ) :
    qWeight q (a + b) ≤ qWeight q a + qWeight q b := by
  induction a using Nat.strong_induction_on generalizing b with
  | ind a ih =>
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · have hq_pos : 0 < q := by omega
      have ha_div_lt : a / q < a := Nat.div_lt_self (Nat.pos_of_ne_zero ha) hq
      have hdecomp :
          a + b = (a % q + b % q) % q + q * (a / q + b / q + (a % q + b % q) / q) := by
        calc
          a + b = (a % q + q * (a / q)) + (b % q + q * (b / q)) := by
            rw [Nat.mod_add_div, Nat.mod_add_div]
          _ = (a % q + b % q) + q * (a / q + b / q) := by ring
          _ = ((a % q + b % q) % q + q * ((a % q + b % q) / q)) + q * (a / q + b / q) := by
            rw [Nat.mod_add_div]
          _ = (a % q + b % q) % q + q * (a / q + b / q + (a % q + b % q) / q) := by ring
      rw [hdecomp, qWeight_add_mul hq (Nat.mod_lt (a % q + b % q) hq_pos)]
      have ih1 := ih (a / q) ha_div_lt (b / q + (a % q + b % q) / q)
      have hdiv_d : (a % q + b % q) / q ≤ 1 := by
        have hlt2q : a % q + b % q < 2 * q := by
          have := Nat.mod_lt a hq_pos
          have := Nat.mod_lt b hq_pos
          omega
        exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hq_pos).mpr (by omega))
      have hih2 :
          qWeight q (b / q + (a % q + b % q) / q) ≤ qWeight q (b / q) + (a % q + b % q) / q := by
        rcases eq_or_ne ((a % q + b % q) / q) 0 with h0 | h1
        · simp [h0]
        · have hdq : (a % q + b % q) / q = 1 :=
            Nat.le_antisymm hdiv_d (Nat.pos_of_ne_zero h1)
          rw [hdq]
          exact qWeight_succ_le hq (b / q)
      have hd_eq : (a % q + b % q) % q + q * ((a % q + b % q) / q) = a % q + b % q :=
        Nat.mod_add_div (a % q + b % q) q
      have hd_le : (a % q + b % q) % q + (a % q + b % q) / q ≤ a % q + b % q := by
        rcases eq_or_ne ((a % q + b % q) / q) 0 with h0 | h1
        · rw [h0, mul_zero, add_zero] at hd_eq; rw [h0, add_zero]; exact hd_eq.le
        · have hdq : (a % q + b % q) / q = 1 :=
            Nat.le_antisymm hdiv_d (Nat.pos_of_ne_zero h1)
          rw [hdq, mul_one] at hd_eq; rw [hdq]
          omega
      have hmid : qWeight q (a / q + b / q + (a % q + b % q) / q) ≤
          qWeight q (a / q) + qWeight q (b / q) + (a % q + b % q) / q := by
        rw [add_assoc]
        exact (ih1.trans (Nat.add_le_add_left hih2 _)).trans_eq (add_assoc _ _ _).symm
      rw [qWeight_div_add_mod hq (k := a), qWeight_div_add_mod hq (k := b)]
      omega

theorem qWeight_mul_pow {q k i : ℕ} (hq : 1 < q) : qWeight q (k * q ^ i) = qWeight q k := by
  simpa using qWeight_add_mul_pow (q := q) (m := i) (k₀ := 0) (c := k) hq (by positivity)

@[simp]
theorem qWeight_pow {q i : ℕ} (hq : 1 < q) : qWeight q (q ^ i) = 1 := by
  simpa [qWeight_of_lt hq] using qWeight_mul_pow (q := q) (k := 1) (i := i) hq

theorem qWeight_two_mul_pow {q i : ℕ} (hq : 2 < q) : qWeight q (2 * q ^ i) = 2 := by
  rw [qWeight_mul_pow (by omega), qWeight_of_lt hq]

theorem qWeight_pow_add_pow {q i j : ℕ} (hq : 1 < q) (hij : i ≠ j) :
    qWeight q (q ^ i + q ^ j) = 2 := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have h := qWeight_add_mul_pow hq (Nat.pow_lt_pow_right hq hlt) (c := 1)
    simpa [qWeight_pow hq, qWeight_of_lt hq] using h
  · rw [add_comm]
    have h := qWeight_add_mul_pow hq (Nat.pow_lt_pow_right hq hgt) (c := 1)
    simpa [qWeight_pow hq, qWeight_of_lt hq] using h

/-- Base-$q$ expansion of $k < q^m$ across `Finset.range m`. -/
theorem nat_eq_sum_digits_range {q m k : ℕ} (hq : 1 < q) (hk : k < q ^ m) :
    k = ∑ r ∈ Finset.range m, ((k / q ^ r) % q) * q ^ r := by
  induction m generalizing k with
  | zero =>
    have hk0 : k = 0 := by simpa using hk
    simp [hk0]
  | succ m ih =>
    have hdiv_lt : k / q < q ^ m := by
      rw [Nat.div_lt_iff_lt_mul (by omega), ← pow_succ]; exact hk
    rw [Finset.sum_range_succ', pow_zero, Nat.div_one, mul_one, add_comm _ (k % q)]
    have hsum :
        ∑ x ∈ Finset.range m, ((k / q ^ (x + 1)) % q) * q ^ (x + 1) =
          q * ∑ x ∈ Finset.range m, (((k / q) / q ^ x) % q) * q ^ x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [pow_succ', ← Nat.div_div_eq_div_mul]; ring
    rw [hsum, ← ih hdiv_lt, Nat.mod_add_div]

/-- Digit-sum expression of `qWeight q k` across `Finset.range m` for $k < q^m$. -/
theorem qWeight_eq_sum_range {q m k : ℕ} (hq : 1 < q) (hk : k < q ^ m) :
    qWeight q k = ∑ r ∈ Finset.range m, (k / q ^ r) % q := by
  induction m generalizing k with
  | zero =>
    have hk0 : k = 0 := by simpa using hk
    simp [hk0]
  | succ m ih =>
    have hdiv_lt : k / q < q ^ m := by
      rw [Nat.div_lt_iff_lt_mul (by omega), ← pow_succ]; exact hk
    rw [Finset.sum_range_succ', pow_zero, Nat.div_one, add_comm _ (k % q),
      qWeight_div_add_mod hq, ih hdiv_lt]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [pow_succ', ← Nat.div_div_eq_div_mul]

/-- For $k \le q^m - 1$, $\mathrm{wt}_q(k) \le m(q - 1)$. -/
theorem qWeight_le_mul_sub_one {q m k : ℕ} (hq : 1 < q) (hk : k ≤ q ^ m - 1) :
    qWeight q k ≤ m * (q - 1) := by
  have hpow_pos : 0 < q ^ m := by positivity
  have hk_lt : k < q ^ m := by omega
  rw [qWeight_eq_sum_range hq hk_lt]
  calc
    ∑ r ∈ Finset.range m, (k / q ^ r) % q ≤ ∑ _r ∈ Finset.range m, (q - 1) := by
      refine Finset.sum_le_sum fun r _ ↦ ?_
      have := Nat.mod_lt (k / q ^ r) (by omega : 0 < q)
      omega
    _ = m * (q - 1) := by simp

/-- The digit-complement identity: for $k \le q^m - 1$,
$\mathrm{wt}_q(q^m - 1 - k) = m(q - 1) - \mathrm{wt}_q(k)$. -/
theorem qWeight_sub_of_le {q m k : ℕ} (hq : 1 < q) (hk : k ≤ q ^ m - 1) :
    qWeight q (q ^ m - 1 - k) = m * (q - 1) - qWeight q k := by
  induction m generalizing k with
  | zero =>
    have hk0 : k = 0 := by simpa using hk
    simp [hk0]
  | succ m ih =>
    have hq_pos : 0 < q := by omega
    have hpow_pos : 0 < q ^ m := by positivity
    have hk_lt : k < q ^ (m + 1) := by
      have : 0 < q ^ (m + 1) := by positivity
      omega
    have hdiv_le : k / q ≤ q ^ m - 1 := by
      have : k / q < q ^ m := by rw [Nat.div_lt_iff_lt_mul hq_pos, ← pow_succ]; exact hk_lt
      omega
    have hmod_lt : k % q < q := Nat.mod_lt k hq_pos
    have hrew : q ^ (m + 1) - 1 - k = (q - 1 - k % q) + q * (q ^ m - 1 - k / q) := by
      have h1 : k % q + q * (k / q) = k := Nat.mod_add_div k q
      have h2 : q ^ (m + 1) = q * q ^ m := pow_succ' q m
      have h3 : q * (q ^ m - 1 - k / q) = q * q ^ m - q - q * (k / q) := by
        rw [Nat.mul_sub, Nat.mul_sub, mul_one]
      have h4 : q ≤ q * q ^ m := le_mul_of_one_le_right (by omega) hpow_pos
      have h5 : q * (k / q) ≤ q * (q ^ m - 1) := Nat.mul_le_mul_left q hdiv_le
      have h6 : q * (q ^ m - 1) = q * q ^ m - q := by rw [Nat.mul_sub, mul_one]
      omega
    have hle_div : qWeight q (k / q) ≤ m * (q - 1) := qWeight_le_mul_sub_one hq hdiv_le
    rw [hrew, qWeight_add_mul hq (by omega), ih hdiv_le, qWeight_div_add_mod hq (k := k),
      Nat.add_mul, one_mul]
    omega

/-- The maximum $q$-weight below $q^m$ is $\mathrm{wt}_q(q^m - 1) = m(q - 1)$. -/
theorem qWeight_pow_sub_one {q m : ℕ} (hq : 1 < q) :
    qWeight q (q ^ m - 1) = m * (q - 1) := by
  simpa using qWeight_sub_of_le (q := q) (m := m) (k := 0) hq (by omega)

/-- For $k < q^m - 1$, $\mathrm{wt}_q(k) < m(q - 1)$. -/
theorem qWeight_lt_mul_sub_one {q m k : ℕ} (hq : 1 < q) (hk : k < q ^ m - 1) :
    qWeight q k < m * (q - 1) := by
  have hle : qWeight q k ≤ m * (q - 1) := qWeight_le_mul_sub_one hq (le_of_lt hk)
  have hpos : 0 < qWeight q (q ^ m - 1 - k) := (qWeight_pos_iff hq).mpr (by omega)
  rw [qWeight_sub_of_le hq (le_of_lt hk)] at hpos
  omega

/-- Every positive multiple $K$ of $q^m - 1$ has $q$-weight at least $m(q - 1)$. -/
theorem mul_sub_one_le_qWeight {q m K : ℕ} (hq : 1 < q) (hm : 0 < m)
    (hK : 0 < K) (hdvd : q ^ m - 1 ∣ K) : m * (q - 1) ≤ qWeight q K := by
  induction K using Nat.strong_induction_on with
  | ind K ih =>
    have hqm : 1 < q ^ m := Nat.one_lt_pow hm.ne' hq
    by_cases hlt : K < q ^ m
    · have hle : q ^ m - 1 ≤ K := Nat.le_of_dvd hK hdvd
      have hEq : K = q ^ m - 1 := by omega
      rw [hEq, qWeight_pow_sub_one hq]
    · have hpow_pos : 0 < q ^ m := by positivity
      set a := K % q ^ m
      set b := K / q ^ m
      have hb_pos : 0 < b := Nat.div_pos (not_lt.mp hlt) hpow_pos
      set K' := a + b
      have hK'_pos : 0 < K' := Nat.add_pos_right a hb_pos
      have hdecomp : K = a + q ^ m * b := (Nat.mod_add_div K (q ^ m)).symm
      have hK'_lt : K' < K := by
        have : b < q ^ m * b := lt_mul_of_one_lt_left hb_pos hqm
        dsimp [K']
        omega
      have hdvd' : q ^ m - 1 ∣ K' := by
        have hsum : K = K' + b * (q ^ m - 1) := by
          have hbm : b * (q ^ m - 1) = q ^ m * b - b := by
            rw [Nat.mul_sub, mul_one, mul_comm]
          have hble : b ≤ q ^ m * b := Nat.le_mul_of_pos_left b hpow_pos
          dsimp [K']
          omega
        exact (Nat.dvd_add_left (dvd_mul_left _ b)).mp (hsum ▸ hdvd)
      have ihK' := ih K' hK'_lt hK'_pos hdvd'
      have hwtK : qWeight q K = qWeight q a + qWeight q b := by
        have hdecomp2 : K = a + b * q ^ m := by rw [hdecomp, mul_comm]
        rw [hdecomp2]
        exact qWeight_add_mul_pow hq (Nat.mod_lt K hpow_pos)
      exact ihK'.trans ((qWeight_add_le hq a b).trans hwtK.symm.le)

/-- Multiplication by $q$ modulo $q^m - 1$ cyclically shifts the $m$ base-$q$ digits of
$k < q^m - 1$, preserving `qWeight`. -/
theorem qWeight_mul_mod_pow_sub_one {q m k : ℕ} (hq : 1 < q) (hm : 0 < m) (hk : k < q ^ m - 1) :
    qWeight q ((k * q) % (q ^ m - 1)) = qWeight q k := by
  rcases m with _ | m'
  · omega
  have hpow_pos : 0 < q ^ m' := by positivity
  let k₀ := k % q ^ m'
  let d := k / q ^ m'
  have hk_decomp : k = k₀ + d * q ^ m' := by dsimp [k₀, d]; rw [mul_comm, Nat.mod_add_div]
  have hk₀_lt : k₀ < q ^ m' := Nat.mod_lt k hpow_pos
  have hpow_succ : q ^ (m' + 1) = q * q ^ m' := pow_succ' q m'
  have hd_lt : d < q := by
    dsimp [d]; rw [Nat.div_lt_iff_lt_mul hpow_pos, ← pow_succ']; omega
  have hshift_lt : d + q * k₀ < q ^ (m' + 1) - 1 := by
    rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hk₀_lt) with hk₀_lt2 | hk₀_eq
    · have hle : q * (k₀ + 2) ≤ q * q ^ m' := Nat.mul_le_mul_left q (by omega)
      have hmul : q * (k₀ + 2) = q * k₀ + 2 * q := by ring
      omega
    · have hk_eq : k + 1 = (d + 1) * q ^ m' := by
        calc
          k + 1 = (k₀ + 1) + d * q ^ m' := by omega
          _ = q ^ m' + d * q ^ m' := by omega
          _ = (d + 1) * q ^ m' := by ring
      have hlt_mul : (d + 1) * q ^ m' < q * q ^ m' := by omega
      have hd_lt2 : d + 1 < q := Nat.lt_of_mul_lt_mul_right hlt_mul
      have hmul : q * k₀ + q = q * q ^ m' := by
        calc
          q * k₀ + q = q * (k₀ + 1) := by ring
          _ = q * q ^ m' := by congr 1; omega
      omega
  have hmul_eq : k * q = (d + q * k₀) + d * (q ^ (m' + 1) - 1) := by
    have h1 : k * q = q * k₀ + d * q ^ (m' + 1) := by
      calc
        k * q = (k₀ + d * q ^ m') * q := by rw [← hk_decomp]
        _ = q * k₀ + d * q ^ (m' + 1) := by rw [pow_succ]; ring
    have h2 : d * (q ^ (m' + 1) - 1) = d * q ^ (m' + 1) - d := by rw [Nat.mul_sub, mul_one]
    have h3 : d * 1 ≤ d * q ^ (m' + 1) :=
      Nat.mul_le_mul_left d (Nat.one_le_pow (m' + 1) q (by omega))
    rw [mul_one] at h3
    omega
  rw [hmul_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hshift_lt,
    qWeight_add_mul hq hd_lt]
  conv_rhs => rw [hk_decomp, qWeight_add_mul_pow hq hk₀_lt, qWeight_of_lt hd_lt, add_comm]

/-- Multiplication by any power $q^i$ modulo $q^m - 1$ preserves `qWeight` for $k < q^m - 1$. -/
theorem qWeight_mul_pow_mod_pow_sub_one {q m k : ℕ} (hq : 1 < q) (hm : 0 < m)
    (hk : k < q ^ m - 1) (i : ℕ) :
    qWeight q ((k * q ^ i) % (q ^ m - 1)) = qWeight q k := by
  induction i with
  | zero => simp [Nat.mod_eq_of_lt hk]
  | succ i ih =>
    have hpos : 0 < q ^ m - 1 := by
      have : 1 < q ^ m := Nat.one_lt_pow (by omega) hq
      omega
    have hlt : (k * q ^ i) % (q ^ m - 1) < q ^ m - 1 := Nat.mod_lt _ hpos
    have hmod_eq :
        (k * q ^ (i + 1)) % (q ^ m - 1) = (((k * q ^ i) % (q ^ m - 1)) * q) % (q ^ m - 1) := by
      rw [pow_succ, ← mul_assoc]
      exact (Nat.ModEq.mul_right q (Nat.mod_modEq (k * q ^ i) (q ^ m - 1))).symm
    rw [hmod_eq, qWeight_mul_mod_pow_sub_one hq hm hlt, ih]

/-! ### 2. Weight shells $\Omega(K)$, $\Omega(1)$, and $\Omega(2) = B_1 \cup B_2$ -/

/-- Characterization of natural numbers of $q$-weight $1$: $\mathrm{wt}_q(k) = 1 \iff k = q^i$
for some $i \in \mathbb{N}$. -/
theorem qWeight_eq_one_iff {q k : ℕ} (hq : 1 < q) :
    qWeight q k = 1 ↔ ∃ i, k = q ^ i := by
  constructor
  · induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro h
      rcases eq_or_ne k 0 with rfl | hk
      · simp at h
      · rw [qWeight_div_add_mod hq] at h
        have hlt : k / q < k := Nat.div_lt_self (by omega) hq
        have hdecomp : k = k % q + q * (k / q) := (Nat.mod_add_div k q).symm
        rcases eq_or_ne (qWeight q (k / q)) 0 with hdiv0 | hdiv1
        · have hkdiv : k / q = 0 := (qWeight_eq_zero_iff hq).mp hdiv0
          have hmod1 : k % q = 1 := by omega
          exact ⟨0, by rw [hdecomp, hmod1, hkdiv, mul_zero, add_zero, pow_zero]⟩
        · obtain ⟨i, hi⟩ := ih (k / q) hlt (by omega)
          have hmod0 : k % q = 0 := by omega
          exact ⟨i + 1, by rw [hdecomp, hmod0, hi, zero_add, pow_succ']⟩
  · rintro ⟨i, rfl⟩; exact qWeight_pow hq

/-- Characterization of natural numbers of $q$-weight $2$ for $q > 2$:
$\mathrm{wt}_q(k) = 2 \iff k = 2 q^i$ or $k = q^i + q^j$ with $i < j$. -/
theorem qWeight_eq_two_iff {q k : ℕ} (hq : 2 < q) :
    qWeight q k = 2 ↔ (∃ i, k = 2 * q ^ i) ∨ (∃ i j, i < j ∧ k = q ^ i + q ^ j) := by
  have hq1 : 1 < q := by omega
  constructor
  · induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro h
      rcases eq_or_ne k 0 with rfl | hk
      · simp at h
      · rw [qWeight_div_add_mod hq1] at h
        have hlt : k / q < k := Nat.div_lt_self (by omega) hq1
        have hdecomp : k = k % q + q * (k / q) := (Nat.mod_add_div k q).symm
        have hcases : qWeight q (k / q) = 0 ∨ qWeight q (k / q) = 1 ∨ qWeight q (k / q) = 2 := by
          omega
        rcases hcases with h0 | h1 | h2
        · have hkdiv : k / q = 0 := (qWeight_eq_zero_iff hq1).mp h0
          have hmod2 : k % q = 2 := by omega
          exact Or.inl ⟨0, by rw [hdecomp, hmod2, hkdiv, mul_zero, add_zero, pow_zero, mul_one]⟩
        · have hmod1 : k % q = 1 := by omega
          obtain ⟨j, hj⟩ := (qWeight_eq_one_iff hq1).mp h1
          exact Or.inr ⟨0, j + 1, Nat.succ_pos j, by rw [hdecomp, hmod1, hj, pow_zero, pow_succ']⟩
        · have hmod0 : k % q = 0 := by omega
          rcases ih (k / q) hlt h2 with ⟨i, hi⟩ | ⟨i, j, hij, hij_eq⟩
          · exact Or.inl ⟨i + 1, by rw [hdecomp, hmod0, zero_add, hi, pow_succ']; ring⟩
          · refine Or.inr ⟨i + 1, j + 1, by omega, ?_⟩
            rw [hdecomp, hmod0, zero_add, hij_eq, pow_succ', pow_succ']; ring
  · rintro (⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩)
    · exact qWeight_two_mul_pow hq
    · exact qWeight_pow_add_pow hq1 (ne_of_lt hij)

theorem pow_lt_pow_sub_one {q m i : ℕ} (hq : 1 < q) (hm : 1 < m) (hi : i < m) :
    q ^ i < q ^ m - 1 := by
  have hpow_le : q ^ i ≤ q ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hm_eq : m = (m - 1) + 1 := by omega
  have hpow_m : q ^ m = q * q ^ (m - 1) := by conv_lhs => rw [hm_eq, pow_succ']
  have hpow_ge : q ≤ q ^ (m - 1) := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < q) (by omega : 1 ≤ m - 1)
  have hmul_ge : 2 * q ^ (m - 1) ≤ q * q ^ (m - 1) := Nat.mul_le_mul_right (q ^ (m - 1)) hq
  omega

theorem two_mul_pow_lt_pow_sub_one {q m i : ℕ} (hq : 2 < q) (hm : 1 < m) (hi : i < m) :
    2 * q ^ i < q ^ m - 1 := by
  have hpow_le : q ^ i ≤ q ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hm_eq : m = (m - 1) + 1 := by omega
  have hpow_m : q ^ m = q * q ^ (m - 1) := by conv_lhs => rw [hm_eq, pow_succ']
  have hpow_ge : q ≤ q ^ (m - 1) := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < q) (by omega : 1 ≤ m - 1)
  have hmul_ge : 3 * q ^ (m - 1) ≤ q * q ^ (m - 1) := Nat.mul_le_mul_right (q ^ (m - 1)) hq
  omega

theorem pow_add_pow_lt_pow_sub_one {q m i j : ℕ} (hq : 2 < q) (hij : i < j) (hj : j < m) :
    q ^ i + q ^ j < q ^ m - 1 := by
  have hpow : q ^ i < q ^ j := Nat.pow_lt_pow_right (by omega) hij
  have htwo : 2 * q ^ j < q ^ m - 1 := two_mul_pow_lt_pow_sub_one hq (by omega) hj
  omega

theorem two_mul_pow_ne_pow_add_pow {q i a b : ℕ} (hq : 2 < q) (hab : a < b) :
    2 * q ^ i ≠ q ^ a + q ^ b := by
  rcases le_or_gt b i with hbi | hib
  · have ha : q ^ a < q ^ i := Nat.pow_lt_pow_right (by omega) (lt_of_lt_of_le hab hbi)
    have hb : q ^ b ≤ q ^ i := Nat.pow_le_pow_right (by omega) hbi
    omega
  · have h1 : 2 * q ^ i < q * q ^ i := Nat.mul_lt_mul_of_pos_right hq (by positivity)
    have h2 : q * q ^ i ≤ q ^ b := by rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega) hib
    have h3 : 0 < q ^ a := by positivity
    omega

theorem pow_add_pow_injOn {q i₁ j₁ i₂ j₂ : ℕ} (hq : 1 < q) (h₁ : i₁ < j₁) (h₂ : i₂ < j₂)
    (heq : q ^ i₁ + q ^ j₁ = q ^ i₂ + q ^ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hj : j₁ = j₂ := by
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · have hi1 : q ^ i₁ < q ^ j₁ := Nat.pow_lt_pow_right hq h₁
      have hmul : 2 * q ^ j₁ ≤ q * q ^ j₁ := Nat.mul_le_mul_right (q ^ j₁) hq
      have hpow : q * q ^ j₁ ≤ q ^ j₂ := by
        rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega) hlt
      omega
    · rfl
    · have hi2 : q ^ i₂ < q ^ j₂ := Nat.pow_lt_pow_right hq h₂
      have hmul : 2 * q ^ j₂ ≤ q * q ^ j₂ := Nat.mul_le_mul_right (q ^ j₂) hq
      have hpow : q * q ^ j₂ ≤ q ^ j₁ := by
        rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega) hgt
      omega
  subst hj
  have hi_pow : q ^ i₁ = q ^ i₂ := by omega
  exact ⟨Nat.pow_right_injective hq hi_pow, rfl⟩

theorem neZero_pow_sub_one_of_lt {q m : ℕ} (hq : 1 < q) (hm : 0 < m) : NeZero (q ^ m - 1) :=
  ⟨by have : 1 < q ^ m := Nat.one_lt_pow (by omega) hq; omega⟩

theorem natCast_pow_add_pow_injOn {q m i₁ j₁ i₂ j₂ : ℕ} (hq : 2 < q)
    (h₁ : i₁ < j₁) (hj₁ : j₁ < m) (h₂ : i₂ < j₂) (hj₂ : j₂ < m)
    (heq : ((q ^ i₁ + q ^ j₁ : ℕ) : ZMod (q ^ m - 1)) =
      ((q ^ i₂ + q ^ j₂ : ℕ) : ZMod (q ^ m - 1))) : i₁ = i₂ ∧ j₁ = j₂ := by
  have : NeZero (q ^ m - 1) := neZero_pow_sub_one_of_lt (by omega) (by omega)
  have hval := congrArg ZMod.val heq
  rw [ZMod.val_natCast_of_lt (pow_add_pow_lt_pow_sub_one hq h₁ hj₁),
    ZMod.val_natCast_of_lt (pow_add_pow_lt_pow_sub_one hq h₂ hj₂)] at hval
  exact pow_add_pow_injOn (by omega) h₁ h₂ hval

/-- The weight-$K$ shell
$\Omega(K) = \{0 < j < q^m - 1 \mid \mathrm{wt}_q(j) = K\} \subseteq
\mathbb{Z}/(q^m - 1)\mathbb{Z}$. -/
def weightShell (q m K : ℕ) : Finset (ZMod (q ^ m - 1)) :=
  ((Finset.range (q ^ m - 1)).filter (fun j ↦ 0 < j ∧ qWeight q j = K)).image
    (fun j : ℕ ↦ (j : ZMod (q ^ m - 1)))

theorem weightShell_def (q m K : ℕ) :
    weightShell q m K =
      ((Finset.range (q ^ m - 1)).filter (fun j ↦ 0 < j ∧ qWeight q j = K)).image
        (fun j : ℕ ↦ (j : ZMod (q ^ m - 1))) := by
  rw [weightShell]

@[simp, grind =]
theorem mem_weightShell_iff {q m K : ℕ} [NeZero (q ^ m - 1)] {j : ZMod (q ^ m - 1)} :
    j ∈ weightShell q m K ↔ 0 < j.val ∧ qWeight q j.val = K := by
  simp only [weightShell, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨a, ⟨ha_lt, ha_pos, ha_wt⟩, rfl⟩
    rw [ZMod.val_natCast_of_lt ha_lt]; exact ⟨ha_pos, ha_wt⟩
  · rintro ⟨hj_pos, hj_wt⟩
    exact ⟨j.val, ⟨ZMod.val_lt j, hj_pos, hj_wt⟩, ZMod.natCast_zmod_val j⟩

/-- The explicit set of powers $\{q^i \mid 0 \le i < m\}$ in $\mathbb{Z}/(q^m - 1)\mathbb{Z}$. -/
def weightOneSet (q m : ℕ) : Finset (ZMod (q ^ m - 1)) :=
  (Finset.range m).image (fun i ↦ ((q ^ i : ℕ) : ZMod (q ^ m - 1)))

theorem weightOneSet_def (q m : ℕ) :
    weightOneSet q m = (Finset.range m).image (fun i ↦ ((q ^ i : ℕ) : ZMod (q ^ m - 1))) := by
  rw [weightOneSet]

@[simp, grind =]
theorem mem_weightOneSet_iff {q m : ℕ} {x : ZMod (q ^ m - 1)} :
    x ∈ weightOneSet q m ↔ ∃ i < m, ((q ^ i : ℕ) : ZMod (q ^ m - 1)) = x := by
  simp [weightOneSet]

/-- For $1 < q$ and $1 < m$, $\Omega(1) = \{q^i \mid 0 \le i < m\}$. -/
theorem weightShell_one_eq_weightOneSet {q m : ℕ} (hq : 1 < q) (hm : 1 < m) :
    weightShell q m 1 = weightOneSet q m := by
  have : NeZero (q ^ m - 1) := neZero_pow_sub_one_of_lt hq (by omega)
  ext x
  rw [mem_weightShell_iff, mem_weightOneSet_iff]
  constructor
  · rintro ⟨_, hx_wt⟩
    obtain ⟨i, hi_eq⟩ := (qWeight_eq_one_iff hq).mp hx_wt
    have hx_lt : x.val < q ^ m - 1 := ZMod.val_lt x
    have hi_lt : i < m := by
      by_contra! hge; have := Nat.pow_le_pow_right (by omega : 0 < q) hge; omega
    exact ⟨i, hi_lt, by rw [← hi_eq, ZMod.natCast_zmod_val]⟩
  · rintro ⟨i, hi_lt, rfl⟩
    rw [ZMod.val_natCast_of_lt (pow_lt_pow_sub_one hq hm hi_lt)]
    exact ⟨by positivity, qWeight_pow hq⟩

/-- For $1 < q$ and $1 < m$, `weightOneSet q m` has cardinality $m$. -/
theorem card_weightOneSet {q m : ℕ} (hq : 1 < q) (hm : 1 < m) :
    (weightOneSet q m).card = m := by
  have : NeZero (q ^ m - 1) := neZero_pow_sub_one_of_lt hq (by omega)
  rw [weightOneSet, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  rw [Finset.mem_coe, Finset.mem_range] at hi hj
  have hval := congrArg ZMod.val hij
  rw [ZMod.val_natCast_of_lt (pow_lt_pow_sub_one hq hm hi),
    ZMod.val_natCast_of_lt (pow_lt_pow_sub_one hq hm hj)] at hval
  exact Nat.pow_right_injective hq hval

/-- For $1 < q$ and $1 < m$, $|\Omega(1)| = m$. -/
theorem card_weightShell_one {q m : ℕ} (hq : 1 < q) (hm : 1 < m) :
    (weightShell q m 1).card = m := by
  rw [weightShell_one_eq_weightOneSet hq hm, card_weightOneSet hq hm]

/-- The subset $B_1 = \{2 q^i \mid 0 \le i < m\} \subseteq \mathbb{Z}/(q^m - 1)\mathbb{Z}$. -/
def weightTwoB1 (q m : ℕ) : Finset (ZMod (q ^ m - 1)) :=
  (Finset.range m).image (fun i ↦ ((2 * q ^ i : ℕ) : ZMod (q ^ m - 1)))

theorem weightTwoB1_def (q m : ℕ) :
    weightTwoB1 q m = (Finset.range m).image (fun i ↦ ((2 * q ^ i : ℕ) : ZMod (q ^ m - 1))) := by
  rw [weightTwoB1]

@[simp, grind =]
theorem mem_weightTwoB1_iff {q m : ℕ} {x : ZMod (q ^ m - 1)} :
    x ∈ weightTwoB1 q m ↔ ∃ i < m, ((2 * q ^ i : ℕ) : ZMod (q ^ m - 1)) = x := by
  simp [weightTwoB1]

/-- The subset $B_2 = \{q^i + q^j \mid 0 \le i < j < m\} \subseteq
\mathbb{Z}/(q^m - 1)\mathbb{Z}$. -/
def weightTwoB2 (q m : ℕ) : Finset (ZMod (q ^ m - 1)) :=
  ((Finset.range m ×ˢ Finset.range m).filter (fun p ↦ p.1 < p.2)).image
    (fun p ↦ ((q ^ p.1 + q ^ p.2 : ℕ) : ZMod (q ^ m - 1)))

theorem weightTwoB2_def (q m : ℕ) :
    weightTwoB2 q m =
      ((Finset.range m ×ˢ Finset.range m).filter (fun p ↦ p.1 < p.2)).image
        (fun p ↦ ((q ^ p.1 + q ^ p.2 : ℕ) : ZMod (q ^ m - 1))) := by
  rw [weightTwoB2]

@[simp, grind =]
theorem mem_weightTwoB2_iff {q m : ℕ} {x : ZMod (q ^ m - 1)} :
    x ∈ weightTwoB2 q m ↔
      ∃ i j, i < j ∧ j < m ∧ ((q ^ i + q ^ j : ℕ) : ZMod (q ^ m - 1)) = x := by
  simp only [weightTwoB2, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_range, Prod.exists]
  exact ⟨fun ⟨i, j, ⟨⟨_, hj⟩, hij⟩, h⟩ ↦ ⟨i, j, hij, hj, h⟩,
    fun ⟨i, j, hij, hj, h⟩ ↦ ⟨i, j, ⟨⟨lt_trans hij hj, hj⟩, hij⟩, h⟩⟩

/-- Decomposition of the weight-$2$ shell for $q > 2$ and $m > 1$:
$\Omega(2) = B_1 \cup B_2$. -/
theorem weightShell_two_eq_union {q m : ℕ} (hq : 2 < q) (hm : 1 < m) :
    weightShell q m 2 = weightTwoB1 q m ∪ weightTwoB2 q m := by
  have hq1 : 1 < q := by omega
  have : NeZero (q ^ m - 1) := neZero_pow_sub_one_of_lt hq1 (by omega)
  ext x
  rw [mem_weightShell_iff, Finset.mem_union, mem_weightTwoB1_iff, mem_weightTwoB2_iff]
  constructor
  · rintro ⟨_, hx_wt⟩
    rcases (qWeight_eq_two_iff hq).mp hx_wt with ⟨i, hi_eq⟩ | ⟨i, j, hij, hij_eq⟩
    · have hx_lt : x.val < q ^ m - 1 := ZMod.val_lt x
      have hi_lt : i < m := by
        by_contra! hge; have := Nat.pow_le_pow_right (by omega : 0 < q) hge; omega
      exact Or.inl ⟨i, hi_lt, by rw [← hi_eq, ZMod.natCast_zmod_val]⟩
    · have hx_lt : x.val < q ^ m - 1 := ZMod.val_lt x
      have hj_lt : j < m := by
        by_contra! hge
        have := Nat.pow_le_pow_right (by omega : 0 < q) hge
        have : 0 < q ^ i := by positivity
        omega
      exact Or.inr ⟨i, j, hij, hj_lt, by rw [← hij_eq, ZMod.natCast_zmod_val]⟩
  · rintro (⟨i, hi_lt, rfl⟩ | ⟨i, j, hij, hj_lt, rfl⟩)
    · rw [ZMod.val_natCast_of_lt (two_mul_pow_lt_pow_sub_one hq hm hi_lt)]
      exact ⟨by positivity, qWeight_two_mul_pow hq⟩
    · rw [ZMod.val_natCast_of_lt (pow_add_pow_lt_pow_sub_one hq hij hj_lt)]
      exact ⟨by positivity, qWeight_pow_add_pow hq1 (ne_of_lt hij)⟩

/-- For $q > 2$ and $m > 1$, $B_1$ and $B_2$ are disjoint. -/
theorem disjoint_weightTwoB1_weightTwoB2 {q m : ℕ} (hq : 2 < q) (hm : 1 < m) :
    Disjoint (weightTwoB1 q m) (weightTwoB2 q m) := by
  have : NeZero (q ^ m - 1) := neZero_pow_sub_one_of_lt (by omega) (by omega)
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  rw [mem_weightTwoB1_iff] at hx1; rw [mem_weightTwoB2_iff] at hx2
  obtain ⟨i, hi_lt, rfl⟩ := hx1; obtain ⟨a, b, hab, hb_lt, heq⟩ := hx2
  have hval := congrArg ZMod.val heq
  rw [ZMod.val_natCast_of_lt (pow_add_pow_lt_pow_sub_one hq hab hb_lt),
    ZMod.val_natCast_of_lt (two_mul_pow_lt_pow_sub_one hq hm hi_lt)] at hval
  exact two_mul_pow_ne_pow_add_pow hq hab hval.symm

/-- For $q > 2$ and $m > 1$, $|B_1| = m$. -/
theorem card_weightTwoB1 {q m : ℕ} (hq : 2 < q) (hm : 1 < m) :
    (weightTwoB1 q m).card = m := by
  have : NeZero (q ^ m - 1) := neZero_pow_sub_one_of_lt (by omega) (by omega)
  rw [weightTwoB1, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  rw [Finset.mem_coe, Finset.mem_range] at hi hj
  have hval := congrArg ZMod.val hij
  rw [ZMod.val_natCast_of_lt (two_mul_pow_lt_pow_sub_one hq hm hi),
    ZMod.val_natCast_of_lt (two_mul_pow_lt_pow_sub_one hq hm hj)] at hval
  exact Nat.pow_right_injective (by omega) (by omega : q ^ i = q ^ j)

theorem card_filter_lt_product_range (m : ℕ) :
    ((Finset.range m ×ˢ Finset.range m).filter (fun p ↦ p.1 < p.2)).card = m * (m - 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit :
        ((Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter (fun p ↦ p.1 < p.2)) =
          ((Finset.range m ×ˢ Finset.range m).filter (fun p ↦ p.1 < p.2)) ∪
            (Finset.range m).image (fun i ↦ (i, m)) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_union,
        Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨_, hj⟩, hij⟩
        rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hj) with hj_lt | rfl
        · exact Or.inl ⟨⟨lt_trans hij hj_lt, hj_lt⟩, hij⟩
        · exact Or.inr ⟨i, hij, rfl, rfl⟩
      · rintro (⟨⟨hi, hj⟩, hij⟩ | ⟨a, ha, rfl, rfl⟩)
        · exact ⟨⟨by omega, by omega⟩, hij⟩
        · exact ⟨⟨by omega, by omega⟩, ha⟩
    have hdisj :
        Disjoint ((Finset.range m ×ˢ Finset.range m).filter (fun p ↦ p.1 < p.2))
          ((Finset.range m).image (fun i ↦ (i, m))) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp1
      simp only [Finset.mem_image, Finset.mem_range] at hp2
      obtain ⟨i, _, rfl⟩ := hp2; omega
    have hcard_img : ((Finset.range m).image (fun i ↦ (i, m))).card = m := by
      rw [Finset.card_image_of_injective _ (fun a b h ↦ (Prod.mk.inj h).1), Finset.card_range]
    rw [hsplit, Finset.card_union_of_disjoint hdisj, ih, hcard_img]
    rcases m with _ | m'
    · simp
    · simp only [Nat.add_sub_cancel]
      have hmul : (m' + 1 + 1) * (m' + 1) = (m' + 1) * m' + 2 * (m' + 1) := by ring
      rw [hmul, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]

/-- For $q > 2$, $|B_2| = m(m - 1)/2$. -/
theorem card_weightTwoB2 {q m : ℕ} (hq : 2 < q) :
    (weightTwoB2 q m).card = m * (m - 1) / 2 := by
  rcases m with _ | _ | m'
  · rfl
  · rfl
  · rw [weightTwoB2, Finset.card_image_of_injOn, card_filter_lt_product_range]
    rintro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h₁ h₂
    obtain ⟨rfl, rfl⟩ := natCast_pow_add_pow_injOn hq h₁.2 h₁.1.2 h₂.2 h₂.1.2 heq
    rfl

end Papers.arxiv_2401_16911
