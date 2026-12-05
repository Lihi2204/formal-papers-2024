module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eva G. Goedhart, Yusuf Gurtas, Pamela E.
   Harris, "A tree approach to the happy function", arXiv:2410.13990v1,
   https://arxiv.org/abs/2410.13990v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.CatalanCongruence.DyadicValuation
public import Mathlib.Data.Set.Finite.Basic

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Digits.Lemmas

/-!
# The Generalized Happy Function, Heights, and Limit Cycles

This module formalizes the $e$-power base-$b$ happy function $S_{e,b}$ and its decimal
specialization $S = S_{2,10}$, $e$-power $b$-happy numbers and their heights, explicit orbit
boundedness and eventual periodicity of $S_{e,b}$ for every base $b > 1$, $e$-power $b$-unhappy
numbers, periodic points and uniqueness of the limit cycle reached by an unhappy number, unhappy
heights, and the binary and quaternary happy-base theorems together with concrete unhappy cycle
witnesses.

## Main declarations

* `Papers.arxiv_2410_13990.happyFn`, `Papers.arxiv_2410_13990.decimalHappyFn`: the $e$-power
  base-$b$ happy function $S_{e,b}(n) = \sum_i d_i^e$ on base-$b$ digits and its decimal quadratic
  specialization $S = S_{2,10}$, together with digit-manipulation, base-power, `Nat.ofDigits`,
  upper-bound, and `Nat.digitCount` identities (`happyFn_add_mul`, `happyFn_mul_pow_base`,
  `happyFn_pow_base`, `happyFn_ofDigits`, `happyFn_le_length_mul_pred_pow`,
  `happyFn_le_mul_pred_pow_of_lt_pow`, `happyFn_eq_sum_digitCount`).
* `Papers.arxiv_2410_13990.IsHappyNumber`, `Papers.arxiv_2410_13990.happyHeight`: $e$-power
  $b$-happy numbers ($n > 0$ with $S_{e,b}^\ell(n) = 1$ for some $\ell > 0$) and their height
  $\inf \{\ell \in \mathbb{N} \mid S_{e,b}^\ell(n) = 1\}$, with step recurrences
  (`happyHeight_eq_succ`) and base-power evaluations (`happyHeight_pow_base`,
  `happyHeight_mul_pow_base`).
* `happyFn_lt_self_of_pow_le`, `happyFn_iterate_le`, `finite_range_happyFn_iterate`,
  `exists_lt_happyFn_iterate_eq`: explicit orbit descent above $b^{(b - 1)^e + 3}$, uniform
  boundedness, finiteness of forward orbits, and eventual periodicity for all $b > 1$.
* `Papers.arxiv_2410_13990.IsUnhappyNumber`, `Papers.arxiv_2410_13990.IsPeriodicHappyPoint`,
  `Papers.arxiv_2410_13990.happyLimitCycleSet`, `Papers.arxiv_2410_13990.unhappyHeight`: unhappy
  numbers, periodic points $> 1$, the unique finite limit cycle reached by an unhappy number
  (`happyLimitCycleSet_nonempty`, `happyLimitCycleSet_finite`,
  `exists_iterate_eq_of_mem_happyLimitCycleSet`, `happyLimitCycleSet_eq_range_of_mem`), and the
  unhappy height together with its one-step recurrence (`unhappyHeight_eq_succ`).
* `isHappyNumber_two`, `isHappyNumber_two_four`, `isUnhappyNumber_two_three_five`,
  `happyLimitCycleSet_two_three_five`, `unhappyHeight_two_three_five`,
  `unhappyHeight_two_three_fifteen`: universal happiness in base $2$ (for all $e > 0$) and in
  $(e, b) = (2, 4)$, and concrete ternary quadratic unhappy witnesses at heights $0$ and $1$.

## Source correspondence

* `arxiv_version.tex`, Section 1 (lines 64–83): `happyFn`, `decimalHappyFn`, `IsHappyNumber`,
  `happyHeight`, and their foundational algebraic and height APIs.
* `arxiv_version.tex`, Section 1 (lines 91–97): `exists_lt_happyFn_iterate_eq`, `IsUnhappyNumber`,
  `IsPeriodicHappyPoint`, `happyLimitCycleSet`, `happyLimitCycleSet_nonempty`,
  `happyLimitCycleSet_finite`, `exists_iterate_eq_of_mem_happyLimitCycleSet`,
  `happyLimitCycleSet_eq_range_of_mem`, and `unhappyHeight`.
* `arxiv_version.tex`, Section 3.1.1 (line 292) and Section 4.1 (line 440): `isHappyNumber_two`
  and `isUnhappyNumber_two_three_five`.
-/

@[expose] public section

namespace Papers.arxiv_2410_13990

/-! ### The generalized happy function $S_{e,b}$ and decimal specialization -/

/-- The $e$-power base-$b$ happy function $S_{e,b}(n) = \sum_i d_i^e$, where $d_i$ are the
canonical base-$b$ digits of $n$ in `Nat.digits b n`. -/
def happyFn (e b n : ℕ) : ℕ :=
  ((Nat.digits b n).map (· ^ e)).sum

/-- Definitional expansion of `happyFn`. -/
theorem happyFn_def (e b n : ℕ) : happyFn e b n = ((Nat.digits b n).map (· ^ e)).sum :=
  rfl

/-- The classical decimal happy function $S(n) = S_{2,10}(n)$, summing the squares of the base-$10$
digits of $n$. -/
def decimalHappyFn (n : ℕ) : ℕ :=
  happyFn 2 10 n

/-- Definitional identification of `decimalHappyFn` with `happyFn 2 10`. -/
theorem decimalHappyFn_def (n : ℕ) : decimalHappyFn n = happyFn 2 10 n :=
  rfl

/-- Evaluation of `decimalHappyFn` as the sum of squares of base-$10$ digits. -/
@[simp, grind =]
theorem decimalHappyFn_apply (n : ℕ) : decimalHappyFn n = ((Nat.digits 10 n).map (· ^ 2)).sum :=
  rfl

/-- Zero has empty digit expansion, so `happyFn e b 0 = 0`. -/
@[simp, grind =]
theorem happyFn_zero (e b : ℕ) : happyFn e b 0 = 0 := by
  simp [happyFn_def]

/-- For every base $b > 1$ and exponent $e$, $S_{e,b}(1) = 1$. -/
@[simp, grind =]
theorem happyFn_one (e : ℕ) {b : ℕ} (hb : 1 < b) : happyFn e b 1 = 1 := by
  rw [happyFn_def, Nat.digits_of_lt b 1 one_ne_zero hb]
  simp

/-- Iterating $S_{e,b}$ any number of times fixes $1$ whenever $b > 1$. -/
theorem happyFn_iterate_one (e : ℕ) {b : ℕ} (hb : 1 < b) (l : ℕ) :
    (happyFn e b)^[l] 1 = 1 :=
  Function.iterate_fixed (happyFn_one e hb) l

/-- For every base $b > 1$, exponent $e$, and positive integer $n$, $S_{e,b}(n) > 0$. -/
theorem happyFn_pos (e : ℕ) {b n : ℕ} (hb : 1 < b) (hn : 0 < n) : 0 < happyFn e b n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [happyFn_def, Nat.digits_def' hb hn, List.map_cons, List.sum_cons]
    rcases eq_or_ne (n / b) 0 with hdiv | hdiv
    · have hlt : n < b := (Nat.div_eq_zero_iff_lt (by omega)).mp hdiv
      have hmod : 0 < n % b := by rwa [Nat.mod_eq_of_lt hlt]
      exact Nat.add_pos_left (Nat.pow_pos hmod) _
    · have ih' := ih (n / b) (Nat.div_lt_self hn hb) (Nat.pos_of_ne_zero hdiv)
      rw [happyFn_def] at ih'
      exact Nat.add_pos_right _ ih'

/-- Every iterate of $S_{e,b}$ preserves positivity for $b > 1$. -/
theorem happyFn_iterate_pos (e : ℕ) {b n : ℕ} (hb : 1 < b) (hn : 0 < n) (l : ℕ) :
    0 < (happyFn e b)^[l] n := by
  induction l with
  | zero => simpa using hn
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    exact happyFn_pos e hb ih

/-- A single positive base-$b$ digit $0 < d < b$ maps under $S_{e,b}$ to $d^e$. -/
theorem happyFn_of_lt (e : ℕ) {b d : ℕ} (hd0 : 0 < d) (hdb : d < b) :
    happyFn e b d = d ^ e := by
  rw [happyFn_def, Nat.digits_of_lt b d hd0.ne' hdb]
  simp

/-- For positive exponent $e > 0$, any digit $d < b$ (including $d = 0$) satisfies
$S_{e,b}(d) = d^e$. -/
theorem happyFn_of_lt_of_pos {e b d : ℕ} (he : 0 < e) (hdb : d < b) :
    happyFn e b d = d ^ e := by
  rcases eq_or_ne d 0 with rfl | hd0
  · simp [zero_pow he.ne']
  · exact happyFn_of_lt e (Nat.pos_of_ne_zero hd0) hdb

/-- Splitting off the least-significant base-$b$ digit $d < b$ yields
$S_{e,b}(d + b m) = d^e + S_{e,b}(m)$ whenever $e > 0$ and $b > 1$. -/
theorem happyFn_add_mul {e b d m : ℕ} (he : 0 < e) (hb : 1 < b) (hd : d < b) :
    happyFn e b (d + b * m) = d ^ e + happyFn e b m := by
  rcases eq_or_ne d 0 with rfl | hd0
  · rcases eq_or_ne m 0 with rfl | hm0
    · simp [zero_pow he.ne']
    · rw [happyFn_def, happyFn_def, Nat.digits_add b hb 0 m hd (Or.inr hm0)]
      simp [zero_pow he.ne']
  · rw [happyFn_def, happyFn_def, Nat.digits_add b hb d m hd (Or.inl hd0)]
    simp

/-- For a two-digit base-$b$ number $d_0 + b d_1$ with $d_0, d_1 < b$, $e > 0$, and $b > 1$,
$S_{e,b}(d_0 + b d_1) = d_0^e + d_1^e$. -/
theorem happyFn_two_digits {e b d₀ d₁ : ℕ} (he : 0 < e) (hb : 1 < b)
    (hd₀ : d₀ < b) (hd₁ : d₁ < b) :
    happyFn e b (d₀ + b * d₁) = d₀ ^ e + d₁ ^ e := by
  rw [happyFn_add_mul he hb hd₀, happyFn_of_lt_of_pos he hd₁]

/-- Multiplying by the base $b > 1$ appends a zero digit and therefore leaves $S_{e,b}$ invariant
for $e > 0$. -/
theorem happyFn_mul_base {e b n : ℕ} (he : 0 < e) (hb : 1 < b) :
    happyFn e b (b * n) = happyFn e b n := by
  simpa [zero_pow he.ne'] using happyFn_add_mul (d := 0) (m := n) he hb (by omega)

/-- Multiplying by any power $b^r$ of the base $b > 1$ leaves $S_{e,b}$ invariant for $e > 0$. -/
theorem happyFn_mul_pow_base {e b n : ℕ} (he : 0 < e) (hb : 1 < b) (r : ℕ) :
    happyFn e b (n * b ^ r) = happyFn e b n := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hmul : n * b ^ (r + 1) = b * (n * b ^ r) := by rw [pow_succ]; ring
    rw [hmul, happyFn_mul_base he hb, ih]

/-- Every pure power $b^r$ of a base $b > 1$ satisfies $S_{e,b}(b^r) = 1$ for $e > 0$. -/
theorem happyFn_pow_base {e b : ℕ} (he : 0 < e) (hb : 1 < b) (r : ℕ) :
    happyFn e b (b ^ r) = 1 := by
  simpa using (happyFn_mul_pow_base (n := 1) he hb r).trans (happyFn_one e hb)

/-- Evaluating $S_{e,b}$ on `Nat.ofDigits b L` for any list $L$ of valid base-$b$ digits
($d < b$, allowing trailing zeros) sums $d^e$ across $L$ whenever $e > 0$ and $b > 1$. -/
theorem happyFn_ofDigits {e b : ℕ} (he : 0 < e) (hb : 1 < b) {L : List ℕ}
    (hL : ∀ d ∈ L, d < b) :
    happyFn e b (Nat.ofDigits b L) = (L.map (· ^ e)).sum := by
  induction L with
  | nil => simp
  | cons d tl ih =>
    rw [Nat.ofDigits_cons, happyFn_add_mul he hb (hL d List.mem_cons_self),
      ih (fun x hx ↦ hL x (List.mem_cons_of_mem d hx)), List.map_cons, List.sum_cons]

private lemma list_sum_map_pow_le (e M : ℕ) :
    ∀ {L : List ℕ}, (∀ d ∈ L, d ≤ M) → (L.map (· ^ e)).sum ≤ L.length * M ^ e
  | [], _ => by simp
  | d :: tl, hL => by
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.add_one_mul]
    have hd : d ^ e ≤ M ^ e := Nat.pow_le_pow_left (hL d List.mem_cons_self) e
    have htl := list_sum_map_pow_le e M (fun x hx ↦ hL x (List.mem_cons_of_mem d hx))
    omega

/-- Each base-$b$ digit of $n$ is at most $b - 1$, so $S_{e,b}(n)$ is bounded above by the digit
length times $(b - 1)^e$. -/
theorem happyFn_le_length_mul_pred_pow (e : ℕ) {b : ℕ} (hb : 1 < b) (n : ℕ) :
    happyFn e b n ≤ (Nat.digits b n).length * (b - 1) ^ e := by
  rw [happyFn_def]
  refine list_sum_map_pow_le e (b - 1) fun d hd ↦ ?_
  have hlt : d < b := Nat.digits_lt_base hb hd
  omega

/-- Every natural number $n < b^k$ in base $b > 1$ has at most $k$ digits and hence satisfies
$S_{e,b}(n) \le k (b - 1)^e$. -/
theorem happyFn_le_mul_pred_pow_of_lt_pow {e b k n : ℕ} (hb : 1 < b) (hn : n < b ^ k) :
    happyFn e b n ≤ k * (b - 1) ^ e := by
  have hlen : (Nat.digits b n).length ≤ k := (Nat.digits_length_le_iff hb n).mpr hn
  exact (happyFn_le_length_mul_pred_pow e hb n).trans (Nat.mul_le_mul_right ((b - 1) ^ e) hlen)

private lemma list_sum_map_pow_eq_sum_range_count (e b : ℕ) :
    ∀ {L : List ℕ}, (∀ d ∈ L, d < b) →
      (L.map (· ^ e)).sum = ∑ d ∈ Finset.range b, L.count d * d ^ e
  | [], _ => by simp
  | a :: tl, hL => by
    have ha : a ∈ Finset.range b := Finset.mem_range.mpr (hL a List.mem_cons_self)
    have htl := list_sum_map_pow_eq_sum_range_count e b
      (fun x hx ↦ hL x (List.mem_cons_of_mem a hx))
    rw [List.map_cons, List.sum_cons, htl]
    have hcons :
        ∑ d ∈ Finset.range b, (a :: tl).count d * d ^ e =
          ∑ d ∈ Finset.range b, tl.count d * d ^ e +
            ∑ d ∈ Finset.range b, (if a = d then d ^ e else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [List.count_cons]
      by_cases had : a = d <;> simp [had, Nat.add_mul]
    rw [hcons, Finset.sum_ite_eq (Finset.range b) a (fun d ↦ d ^ e)]
    simp [ha, add_comm]

/-- Grouping base-$b$ digits by value expresses $S_{e,b}(n)$ in terms of `Nat.digitCount` over
nonzero digits $1 \le d < b$ whenever $e > 0$ and $b > 1$. -/
theorem happyFn_eq_sum_digitCount {e b : ℕ} (he : 0 < e) (hb : 1 < b) (n : ℕ) :
    happyFn e b n = ∑ d ∈ Finset.Ico 1 b, Nat.digitCount b d n * d ^ e := by
  rw [happyFn_def, list_sum_map_pow_eq_sum_range_count e b (fun d hd ↦ Nat.digits_lt_base hb hd)]
  have hrange : Finset.range b = insert 0 (Finset.Ico 1 b) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hrange, Finset.sum_insert (by simp)]
  simp only [zero_pow he.ne', mul_zero, zero_add]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Nat.digitCount_def]

/-- In binary ($b = 2$), every digit is $0$ or $1$, so for $e > 0$ the happy function $S_{e,2}(n)$
equals the binary digit sum `(Nat.digits 2 n).sum`. -/
theorem happyFn_two_eq_sum_digits {e : ℕ} (he : 0 < e) (n : ℕ) :
    happyFn e 2 n = (Nat.digits 2 n).sum := by
  rw [happyFn_def]
  congr 1
  refine (List.map_congr_left fun d hd ↦ ?_).trans (List.map_id (Nat.digits 2 n))
  have hlt : d < 2 := Nat.digits_lt_base one_lt_two hd
  interval_cases d
  · exact zero_pow he.ne'
  · exact one_pow e

/-- In binary ($b = 2$), for $e > 0$, $S_{e,2}(n)$ equals the binary Hamming weight `n.popcount`. -/
theorem happyFn_two_eq_popcount {e : ℕ} (he : 0 < e) (n : ℕ) :
    happyFn e 2 n = n.popcount :=
  (happyFn_two_eq_sum_digits he n).trans (Nat.popcount_eq_sum_digits_two n).symm

/-! ### Happy numbers and happy height -/

/-- A positive integer $n$ is an $e$-power $b$-happy number if some positive iterate $S_{e,b}^\ell$
sends $n$ to $1$. -/
def IsHappyNumber (e b n : ℕ) : Prop :=
  0 < n ∧ ∃ l > 0, (happyFn e b)^[l] n = 1

/-- Definitional expansion of `IsHappyNumber`. -/
theorem isHappyNumber_def (e b n : ℕ) :
    IsHappyNumber e b n ↔ 0 < n ∧ ∃ l > 0, (happyFn e b)^[l] n = 1 :=
  Iff.rfl

/-- Every $e$-power $b$-happy number is positive. -/
theorem IsHappyNumber.pos {e b n : ℕ} (h : IsHappyNumber e b n) : 0 < n :=
  h.1

/-- For $b > 1$, allowing the $0$-th iterate in the definition of `IsHappyNumber` yields an
equivalent characterization because $S_{e,b}(1) = 1$. -/
theorem isHappyNumber_iff_exists_iterate {e b n : ℕ} (hb : 1 < b) :
    IsHappyNumber e b n ↔ 0 < n ∧ ∃ l : ℕ, (happyFn e b)^[l] n = 1 := by
  rw [isHappyNumber_def]
  refine ⟨fun ⟨hn, l, _, hl⟩ ↦ ⟨hn, l, hl⟩, fun ⟨hn, l, hl⟩ ↦ ⟨hn, ?_⟩⟩
  rcases eq_or_ne l 0 with rfl | hl0
  · rw [Function.iterate_zero_apply] at hl
    subst hl
    exact ⟨1, Nat.one_pos, by simpa using happyFn_one e hb⟩
  · exact ⟨l, Nat.pos_of_ne_zero hl0, hl⟩

/-- Zero is not an $e$-power $b$-happy number. -/
@[simp, grind .]
theorem not_isHappyNumber_zero (e b : ℕ) : ¬ IsHappyNumber e b 0 :=
  fun h ↦ Nat.lt_irrefl 0 h.pos

/-- For every base $b > 1$ and exponent $e$, $1$ is an $e$-power $b$-happy number. -/
@[simp]
theorem isHappyNumber_one (e : ℕ) {b : ℕ} (hb : 1 < b) : IsHappyNumber e b 1 :=
  ⟨Nat.one_pos, 1, Nat.one_pos, by simpa using happyFn_one e hb⟩

/-- For $b > 1$ and $n > 0$, $S_{e,b}(n)$ is $e$-power $b$-happy if and only if $n$ is. -/
theorem isHappyNumber_happyFn_iff {e b n : ℕ} (hb : 1 < b) (hn : 0 < n) :
    IsHappyNumber e b (happyFn e b n) ↔ IsHappyNumber e b n := by
  constructor
  · rintro ⟨_, l, hl0, hl⟩
    refine ⟨hn, l + 1, by omega, ?_⟩
    rwa [Function.iterate_succ_apply]
  · rintro ⟨_, l, hl0, hl⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl0.ne'
    rw [Function.iterate_succ_apply] at hl
    exact (isHappyNumber_iff_exists_iterate hb).mpr ⟨happyFn_pos e hb hn, m, hl⟩

/-- For $b > 1$ and $n > 0$, any iterate $S_{e,b}^\ell(n)$ is $e$-power $b$-happy if and only if
$n$ is. -/
theorem isHappyNumber_iterate_iff {e b n : ℕ} (hb : 1 < b) (hn : 0 < n) (l : ℕ) :
    IsHappyNumber e b ((happyFn e b)^[l] n) ↔ IsHappyNumber e b n := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply', isHappyNumber_happyFn_iff hb (happyFn_iterate_pos e hb hn l),
      ih]

/-- Appending trailing base-$b$ zeros preserves happiness for $e > 0$ and $b > 1$. -/
theorem isHappyNumber_mul_pow_base {e b n : ℕ} (he : 0 < e) (hb : 1 < b)
    (hn : IsHappyNumber e b n) (r : ℕ) :
    IsHappyNumber e b (n * b ^ r) := by
  have hpos : 0 < n * b ^ r := Nat.mul_pos hn.pos (Nat.pow_pos (by omega))
  rw [← isHappyNumber_happyFn_iff hb hpos, happyFn_mul_pow_base he hb r]
  exact (isHappyNumber_happyFn_iff hb hn.pos).mpr hn

/-- Every power $b^r$ of a base $b > 1$ is an $e$-power $b$-happy number for $e > 0$. -/
theorem isHappyNumber_pow_base {e b : ℕ} (he : 0 < e) (hb : 1 < b) (r : ℕ) :
    IsHappyNumber e b (b ^ r) := by
  simpa using isHappyNumber_mul_pow_base he hb (isHappyNumber_one e hb) r

/-- Every base $b > 1$ is itself an $e$-power $b$-happy number for $e > 0$. -/
theorem isHappyNumber_base {e b : ℕ} (he : 0 < e) (hb : 1 < b) : IsHappyNumber e b b := by
  simpa using isHappyNumber_pow_base he hb 1

/-- The height of an $e$-power $b$-happy number $n$, defined as the least $\ell \in \mathbb{N}$
such that $S_{e,b}^\ell(n) = 1$ (so the height of $1$ is $0$). -/
noncomputable def happyHeight (e b n : ℕ) : ℕ :=
  sInf {l : ℕ | (happyFn e b)^[l] n = 1}

/-- Definitional expansion of `happyHeight`. -/
theorem happyHeight_def (e b n : ℕ) :
    happyHeight e b n = sInf {l : ℕ | (happyFn e b)^[l] n = 1} :=
  rfl

/-- The height of $1$ is $0$. -/
@[simp, grind =]
theorem happyHeight_one (e b : ℕ) : happyHeight e b 1 = 0 := by
  rw [happyHeight_def]
  exact Nat.eq_zero_of_le_zero (Nat.sInf_le (show (happyFn e b)^[0] 1 = 1 from rfl))

/-- Iterating $S_{e,b}$ on a happy number $n$ precisely `happyHeight e b n` times yields $1$. -/
theorem happyFn_iterate_happyHeight {e b n : ℕ} (h : IsHappyNumber e b n) :
    (happyFn e b)^[happyHeight e b n] n = 1 := by
  obtain ⟨_, l, _, hl⟩ := h
  exact Nat.sInf_mem (s := {k : ℕ | (happyFn e b)^[k] n = 1}) ⟨l, hl⟩

/-- Any iterate index $\ell$ with $S_{e,b}^\ell(n) = 1$ bounds `happyHeight e b n` from above. -/
theorem happyHeight_le_of_iterate_eq_one {e b n l : ℕ} (hl : (happyFn e b)^[l] n = 1) :
    happyHeight e b n ≤ l :=
  Nat.sInf_le hl

/-- Every iterate strictly before `happyHeight e b n` is distinct from $1$. -/
theorem iterate_ne_one_of_lt_happyHeight {e b n l : ℕ} (hl : l < happyHeight e b n) :
    (happyFn e b)^[l] n ≠ 1 :=
  fun heq ↦ (happyHeight_le_of_iterate_eq_one heq).not_gt hl

/-- Minimality characterization of `happyHeight` on happy numbers. -/
theorem happyHeight_eq_iff {e b n h : ℕ} (hn : IsHappyNumber e b n) :
    happyHeight e b n = h ↔ (happyFn e b)^[h] n = 1 ∧ ∀ l < h, (happyFn e b)^[l] n ≠ 1 := by
  constructor
  · rintro rfl
    exact ⟨happyFn_iterate_happyHeight hn, fun l hl ↦ iterate_ne_one_of_lt_happyHeight hl⟩
  · rintro ⟨hh, hmin⟩
    have hle : happyHeight e b n ≤ h := happyHeight_le_of_iterate_eq_one hh
    have hnotlt : ¬ happyHeight e b n < h :=
      fun hlt ↦ hmin (happyHeight e b n) hlt (happyFn_iterate_happyHeight hn)
    omega

/-- Among $e$-power $b$-happy numbers, $1$ is the unique number of height $0$. -/
theorem happyHeight_eq_zero_iff {e b n : ℕ} (hn : IsHappyNumber e b n) :
    happyHeight e b n = 0 ↔ n = 1 := by
  constructor
  · intro h0
    have hiter := happyFn_iterate_happyHeight hn
    rwa [h0, Function.iterate_zero_apply] at hiter
  · rintro rfl
    exact happyHeight_one e b

/-- Every happy number $n > 1$ has strictly positive height. -/
theorem happyHeight_pos_of_one_lt {e b n : ℕ} (hn : IsHappyNumber e b n) (h1 : 1 < n) :
    0 < happyHeight e b n := by
  have hne : happyHeight e b n ≠ 0 := by
    rw [ne_eq, happyHeight_eq_zero_iff hn]
    omega
  omega

/-- For $b > 1$ and any happy number $n > 1$, applying $S_{e,b}$ decreases the height by $1$. -/
theorem happyHeight_eq_succ {e b n : ℕ} (hb : 1 < b) (hn : IsHappyNumber e b n) (h1 : 1 < n) :
    happyHeight e b n = happyHeight e b (happyFn e b n) + 1 := by
  have hfn : IsHappyNumber e b (happyFn e b n) := (isHappyNumber_happyFn_iff hb hn.pos).mpr hn
  have hpos : 0 < happyHeight e b n := happyHeight_pos_of_one_lt hn h1
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have hm_iter : (happyFn e b)^[m] (happyFn e b n) = 1 := by
    have hiter := happyFn_iterate_happyHeight hn
    rwa [hm, Function.iterate_succ_apply] at hiter
  have hle1 : happyHeight e b (happyFn e b n) ≤ m := happyHeight_le_of_iterate_eq_one hm_iter
  have hle2 : happyHeight e b n ≤ happyHeight e b (happyFn e b n) + 1 := by
    refine happyHeight_le_of_iterate_eq_one ?_
    rw [Function.iterate_succ_apply]
    exact happyFn_iterate_happyHeight hfn
  omega

/-- For $e > 0$, $b > 1$, and $r > 0$, the base power $b^r$ has height $1$. -/
theorem happyHeight_pow_base {e b r : ℕ} (he : 0 < e) (hb : 1 < b) (hr : 0 < r) :
    happyHeight e b (b ^ r) = 1 := by
  have h1 : 1 < b ^ r := Nat.one_lt_pow hr.ne' hb
  rw [happyHeight_eq_succ hb (isHappyNumber_pow_base he hb r) h1, happyFn_pow_base he hb r,
    happyHeight_one]

/-- Every base $b > 1$ has height $1$ for $e > 0$. -/
theorem happyHeight_base {e b : ℕ} (he : 0 < e) (hb : 1 < b) : happyHeight e b b = 1 := by
  simpa using happyHeight_pow_base he hb Nat.one_pos

/-- Multiplying a happy number $n > 1$ by any base power $b^r$ preserves its height ($e > 0$,
$b > 1$). -/
theorem happyHeight_mul_pow_base {e b n r : ℕ} (he : 0 < e) (hb : 1 < b)
    (hn : IsHappyNumber e b n) (h1 : 1 < n) :
    happyHeight e b (n * b ^ r) = happyHeight e b n := by
  have hmul1 : 1 < n * b ^ r := by
    have hpow : 1 ≤ b ^ r := Nat.one_le_pow r b (by omega)
    nlinarith
  rw [happyHeight_eq_succ hb (isHappyNumber_mul_pow_base he hb hn r) hmul1,
    happyFn_mul_pow_base he hb r, ← happyHeight_eq_succ hb hn h1]

/-! ### Orbit boundedness and eventual periodicity -/

private lemma mul_add_three_lt_two_pow_add_two : ∀ k : ℕ, k * (k + 3) < 2 ^ (k + 2)
  | 0 => by omega
  | 1 => by omega
  | 2 => by omega
  | k + 3 => by
    have ih := mul_add_three_lt_two_pow_add_two (k + 2)
    have hpow : 2 ^ (k + 3 + 2) = 2 * 2 ^ (k + 2 + 2) := by
      rw [show k + 3 + 2 = (k + 2 + 2) + 1 by omega, pow_succ']
    rw [hpow]
    nlinarith

private lemma mul_pred_pow_lt_base_pow {e b m : ℕ} (hb : 1 < b) (hm : (b - 1) ^ e + 3 ≤ m) :
    m * (b - 1) ^ e < b ^ (m - 1) := by
  set C := (b - 1) ^ e
  set k := m - 3
  have hm_eq : m = k + 3 := by omega
  have hCk : C ≤ k := by omega
  have h1 : m * C ≤ k * (k + 3) := by
    rw [hm_eq, mul_comm k (k + 3)]
    exact Nat.mul_le_mul_left (k + 3) hCk
  have h2 : k * (k + 3) < 2 ^ (k + 2) := mul_add_three_lt_two_pow_add_two k
  have h3 : 2 ^ (k + 2) ≤ b ^ (m - 1) := by
    rw [show m - 1 = k + 2 by omega]
    exact Nat.pow_le_pow_left (by omega) (k + 2)
  exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)

/-- Above the explicit threshold $b^{(b - 1)^e + 3}$, a single application of $S_{e,b}$ strictly
decreases $n$ for every base $b > 1$ and exponent $e$. -/
theorem happyFn_lt_self_of_pow_le (e : ℕ) {b n : ℕ} (hb : 1 < b)
    (hn : b ^ ((b - 1) ^ e + 3) ≤ n) :
    happyFn e b n < n := by
  set K := (b - 1) ^ e + 3
  set L := (Nat.digits b n).length
  have hKL : K < L := (Nat.lt_digits_length_iff hb n).mpr hn
  have hpow : b ^ (L - 1) ≤ n := (Nat.lt_digits_length_iff hb n).mp (by omega)
  have hbound : L * (b - 1) ^ e < b ^ (L - 1) := mul_pred_pow_lt_base_pow hb (by omega)
  exact lt_of_le_of_lt (happyFn_le_length_mul_pred_pow e hb n) (lt_of_lt_of_le hbound hpow)

private lemma happyFn_le_max_pow (e : ℕ) {b : ℕ} (hb : 1 < b) (n : ℕ) :
    happyFn e b n ≤ max n (b ^ ((b - 1) ^ e + 3)) := by
  set K := (b - 1) ^ e + 3
  rcases lt_or_ge n (b ^ K) with hlt | hge
  · have h1 : happyFn e b n ≤ K * (b - 1) ^ e := happyFn_le_mul_pred_pow_of_lt_pow hb hlt
    have h2 : K * (b - 1) ^ e < b ^ (K - 1) := mul_pred_pow_lt_base_pow hb le_rfl
    have h3 : b ^ (K - 1) ≤ b ^ K := Nat.pow_le_pow_right (by omega) (by omega)
    exact (h1.trans h2.le).trans (h3.trans (le_max_right n (b ^ K)))
  · exact (happyFn_lt_self_of_pow_le e hb hge).le.trans (le_max_left n (b ^ K))

/-- Every iterate $S_{e,b}^\ell(n)$ is uniformly bounded by $\max(n, b^{(b - 1)^e + 3})$ when
$b > 1$. -/
theorem happyFn_iterate_le (e : ℕ) {b : ℕ} (hb : 1 < b) (n l : ℕ) :
    (happyFn e b)^[l] n ≤ max n (b ^ ((b - 1) ^ e + 3)) := by
  induction l with
  | zero => exact le_max_left _ _
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    exact (happyFn_le_max_pow e hb _).trans (max_le ih (le_max_right _ _))

/-- The forward orbit $\{S_{e,b}^\ell(n) \mid \ell \in \mathbb{N}\}$ is finite for every $b > 1$,
$e$, and $n$. -/
theorem finite_range_happyFn_iterate (e : ℕ) {b : ℕ} (hb : 1 < b) (n : ℕ) :
    (Set.range fun l ↦ (happyFn e b)^[l] n).Finite := by
  refine (Set.finite_Iic (max n (b ^ ((b - 1) ^ e + 3)))).subset ?_
  rintro _ ⟨l, rfl⟩
  exact happyFn_iterate_le e hb n l

/-- Every forward orbit of $S_{e,b}$ is eventually periodic when $b > 1$: there exist indices
$i < j$ with $S_{e,b}^i(n) = S_{e,b}^j(n)$. -/
theorem exists_lt_happyFn_iterate_eq (e : ℕ) {b : ℕ} (hb : 1 < b) (n : ℕ) :
    ∃ i j : ℕ, i < j ∧ (happyFn e b)^[i] n = (happyFn e b)^[j] n := by
  set B := max n (b ^ ((b - 1) ^ e + 3)) + 1
  let f : Fin (B + 1) → Fin B := fun i ↦
    ⟨(happyFn e b)^[i.val] n, Nat.lt_succ_of_le (happyFn_iterate_le e hb n i.val)⟩
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have heq : (happyFn e b)^[i.val] n = (happyFn e b)^[j.val] n := congrArg Fin.val hfeq
  rcases lt_trichotomy i.val j.val with hlt | hval | hgt
  · exact ⟨i.val, j.val, hlt, heq⟩
  · exact absurd (Fin.ext hval) hij
  · exact ⟨j.val, i.val, hgt, heq.symm⟩

/-! ### Unhappy numbers, periodic points, unique limit cycle, and unhappy height -/

/-- A positive integer $n$ is an $e$-power $b$-unhappy number if it is not $e$-power $b$-happy. -/
def IsUnhappyNumber (e b n : ℕ) : Prop :=
  0 < n ∧ ¬ IsHappyNumber e b n

/-- Definitional expansion of `IsUnhappyNumber`. -/
theorem isUnhappyNumber_def (e b n : ℕ) :
    IsUnhappyNumber e b n ↔ 0 < n ∧ ¬ IsHappyNumber e b n :=
  Iff.rfl

/-- Every unhappy number is positive. -/
theorem IsUnhappyNumber.pos {e b n : ℕ} (h : IsUnhappyNumber e b n) : 0 < n :=
  h.1

/-- An unhappy number is not happy. -/
theorem IsUnhappyNumber.not_isHappyNumber {e b n : ℕ} (h : IsUnhappyNumber e b n) :
    ¬ IsHappyNumber e b n :=
  h.2

/-- Explicit iterate characterization of `IsUnhappyNumber`: $n > 0$ and no positive iterate of
$S_{e,b}$ reaches $1$. -/
@[simp, grind =]
theorem isUnhappyNumber_iff (e b n : ℕ) :
    IsUnhappyNumber e b n ↔ 0 < n ∧ ∀ l > 0, (happyFn e b)^[l] n ≠ 1 := by
  rw [isUnhappyNumber_def, isHappyNumber_def]
  constructor
  · rintro ⟨hn, hnot⟩
    exact ⟨hn, fun l hl heq ↦ hnot ⟨hn, l, hl, heq⟩⟩
  · rintro ⟨hn, hall⟩
    exact ⟨hn, fun ⟨_, l, hl, heq⟩ ↦ hall l hl heq⟩

/-- Zero is not an unhappy number. -/
theorem not_isUnhappyNumber_zero (e b : ℕ) : ¬ IsUnhappyNumber e b 0 :=
  fun h ↦ Nat.lt_irrefl 0 h.pos

/-- For $b > 1$, $1$ is happy and hence not unhappy. -/
theorem not_isUnhappyNumber_one (e : ℕ) {b : ℕ} (hb : 1 < b) : ¬ IsUnhappyNumber e b 1 :=
  fun h ↦ h.not_isHappyNumber (isHappyNumber_one e hb)

/-- Every unhappy number in base $b > 1$ is strictly greater than $1$. -/
theorem IsUnhappyNumber.one_lt {e b n : ℕ} (hb : 1 < b) (h : IsUnhappyNumber e b n) : 1 < n := by
  have hpos := h.pos
  have hne1 : n ≠ 1 := fun h1 ↦ not_isUnhappyNumber_one e hb (h1 ▸ h)
  omega

/-- Every positive integer is either $e$-power $b$-happy or $e$-power $b$-unhappy. -/
theorem isHappyNumber_or_isUnhappyNumber (e b : ℕ) {n : ℕ} (hn : 0 < n) :
    IsHappyNumber e b n ∨ IsUnhappyNumber e b n := by
  by_cases h : IsHappyNumber e b n
  · exact Or.inl h
  · exact Or.inr ⟨hn, h⟩

/-- For $b > 1$ and $n > 0$, $S_{e,b}(n)$ is unhappy if and only if $n$ is unhappy. -/
theorem isUnhappyNumber_happyFn_iff {e b n : ℕ} (hb : 1 < b) (hn : 0 < n) :
    IsUnhappyNumber e b (happyFn e b n) ↔ IsUnhappyNumber e b n := by
  rw [isUnhappyNumber_def, isUnhappyNumber_def, isHappyNumber_happyFn_iff hb hn]
  exact ⟨fun ⟨_, hnot⟩ ↦ ⟨hn, hnot⟩, fun ⟨_, hnot⟩ ↦ ⟨happyFn_pos e hb hn, hnot⟩⟩

/-- For $b > 1$ and $n > 0$, any iterate $S_{e,b}^\ell(n)$ is unhappy if and only if $n$ is. -/
theorem isUnhappyNumber_iterate_iff {e b n : ℕ} (hb : 1 < b) (hn : 0 < n) (l : ℕ) :
    IsUnhappyNumber e b ((happyFn e b)^[l] n) ↔ IsUnhappyNumber e b n := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply',
      isUnhappyNumber_happyFn_iff hb (happyFn_iterate_pos e hb hn l), ih]

/-- Appending trailing base-$b$ zeros preserves unhappiness for $e > 0$ and $b > 1$. -/
theorem isUnhappyNumber_mul_pow_base {e b n : ℕ} (he : 0 < e) (hb : 1 < b)
    (hn : IsUnhappyNumber e b n) (r : ℕ) :
    IsUnhappyNumber e b (n * b ^ r) := by
  have hpos : 0 < n * b ^ r := Nat.mul_pos hn.pos (Nat.pow_pos (by omega))
  rw [← isUnhappyNumber_happyFn_iff hb hpos, happyFn_mul_pow_base he hb r]
  exact (isUnhappyNumber_happyFn_iff hb hn.pos).mpr hn

/-- An integer $x > 1$ is a nontrivial periodic point of $S_{e,b}$ if $S_{e,b}^p(x) = x$ for some
period $p > 0$. -/
def IsPeriodicHappyPoint (e b x : ℕ) : Prop :=
  1 < x ∧ ∃ p > 0, (happyFn e b)^[p] x = x

/-- Definitional expansion of `IsPeriodicHappyPoint`. -/
theorem isPeriodicHappyPoint_def (e b x : ℕ) :
    IsPeriodicHappyPoint e b x ↔ 1 < x ∧ ∃ p > 0, (happyFn e b)^[p] x = x :=
  Iff.rfl

/-- Every nontrivial periodic point of $S_{e,b}$ is strictly greater than $1$. -/
theorem IsPeriodicHappyPoint.one_lt {e b x : ℕ} (hx : IsPeriodicHappyPoint e b x) : 1 < x :=
  hx.1

/-- Every nontrivial periodic point of $S_{e,b}$ is positive. -/
theorem IsPeriodicHappyPoint.pos {e b x : ℕ} (hx : IsPeriodicHappyPoint e b x) : 0 < x :=
  Nat.zero_lt_of_lt hx.1

private lemma iterate_mul_eq_self {f : ℕ → ℕ} {p x : ℕ} (hp : f^[p] x = x) :
    ∀ k : ℕ, f^[k * p] x = x
  | 0 => by simp
  | k + 1 => by
    rw [Nat.add_one_mul, Function.iterate_add_apply, hp, iterate_mul_eq_self hp k]

/-- For $b > 1$, every periodic point $x > 1$ of $S_{e,b}$ is an $e$-power $b$-unhappy number. -/
theorem IsPeriodicHappyPoint.isUnhappyNumber {e b x : ℕ} (hb : 1 < b)
    (hx : IsPeriodicHappyPoint e b x) :
    IsUnhappyNumber e b x := by
  obtain ⟨hx1, p, hp0, hp⟩ := hx
  rw [isUnhappyNumber_iff]
  refine ⟨by omega, fun l hl0 heq ↦ ?_⟩
  have hper : (happyFn e b)^[l * p] x = x := iterate_mul_eq_self hp l
  have hone : (happyFn e b)^[l * p] x = 1 := by
    have hsplit : l * p = (p - 1) * l + l := by
      have hp1 : p - 1 + 1 = p := by omega
      calc l * p = l * (p - 1 + 1) := by rw [hp1]
        _ = (p - 1) * l + l := by ring
    rw [hsplit, Function.iterate_add_apply, heq, happyFn_iterate_one e hb]
  omega

/-- For $b > 1$, the set of nontrivial periodic points of $S_{e,b}$ is closed under $S_{e,b}$. -/
theorem IsPeriodicHappyPoint.happyFn {e b x : ℕ} (hb : 1 < b)
    (hx : IsPeriodicHappyPoint e b x) :
    IsPeriodicHappyPoint e b (Papers.arxiv_2410_13990.happyFn e b x) := by
  have hunh : IsUnhappyNumber e b (Papers.arxiv_2410_13990.happyFn e b x) :=
    (isUnhappyNumber_happyFn_iff hb hx.pos).mpr (hx.isUnhappyNumber hb)
  obtain ⟨_, p, hp0, hp⟩ := hx
  refine ⟨hunh.one_lt hb, p, hp0, ?_⟩
  rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hp]

/-- For $b > 1$, every iterate of a nontrivial periodic point of $S_{e,b}$ is again a nontrivial
periodic point. -/
theorem IsPeriodicHappyPoint.iterate {e b x : ℕ} (hb : 1 < b)
    (hx : IsPeriodicHappyPoint e b x) (l : ℕ) :
    IsPeriodicHappyPoint e b ((Papers.arxiv_2410_13990.happyFn e b)^[l] x) := by
  induction l with
  | zero => exact hx
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    exact ih.happyFn hb

/-- The limit cycle of $n$ under $S_{e,b}$: the set of nontrivial periodic points $> 1$ reached by
iterating $S_{e,b}$ from $n$. -/
def happyLimitCycleSet (e b n : ℕ) : Set ℕ :=
  {x : ℕ | IsPeriodicHappyPoint e b x ∧ ∃ l : ℕ, (happyFn e b)^[l] n = x}

/-- Definitional expansion of `happyLimitCycleSet`. -/
theorem happyLimitCycleSet_def (e b n : ℕ) :
    happyLimitCycleSet e b n =
      {x : ℕ | IsPeriodicHappyPoint e b x ∧ ∃ l : ℕ, (happyFn e b)^[l] n = x} :=
  rfl

/-- Membership characterization for `happyLimitCycleSet`. -/
@[simp, grind =]
theorem mem_happyLimitCycleSet (e b n x : ℕ) :
    x ∈ happyLimitCycleSet e b n ↔
      IsPeriodicHappyPoint e b x ∧ ∃ l : ℕ, (happyFn e b)^[l] n = x :=
  Iff.rfl

/-- An integer $n$ belongs to its own limit cycle set if and only if $n$ is itself a nontrivial
periodic point of $S_{e,b}$. -/
theorem self_mem_happyLimitCycleSet_iff (e b n : ℕ) :
    n ∈ happyLimitCycleSet e b n ↔ IsPeriodicHappyPoint e b n :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, 0, rfl⟩⟩

/-- The fixed point $1$ never belongs to `happyLimitCycleSet e b n`. -/
theorem one_notMem_happyLimitCycleSet (e b n : ℕ) : 1 ∉ happyLimitCycleSet e b n :=
  fun h ↦ Nat.lt_irrefl 1 h.1.one_lt

/-- For $b > 1$, every unhappy number $n$ eventually enters a nonempty limit cycle. -/
theorem happyLimitCycleSet_nonempty {e b n : ℕ} (hb : 1 < b) (hn : IsUnhappyNumber e b n) :
    (happyLimitCycleSet e b n).Nonempty := by
  obtain ⟨i, j, hij, heq⟩ := exists_lt_happyFn_iterate_eq e hb n
  refine ⟨(happyFn e b)^[i] n, ⟨?_, j - i, by omega, ?_⟩, i, rfl⟩
  · exact ((isUnhappyNumber_iterate_iff hb hn.pos i).mpr hn).one_lt hb
  · rw [← Function.iterate_add_apply, Nat.sub_add_cancel hij.le, heq]

/-- For $b > 1$, `happyLimitCycleSet e b n` is finite for every $n$. -/
theorem happyLimitCycleSet_finite {e b : ℕ} (hb : 1 < b) (n : ℕ) :
    (happyLimitCycleSet e b n).Finite :=
  (finite_range_happyFn_iterate e hb n).subset fun _ hx ↦ hx.2

/-- For $b > 1$, a happy number reaches no nontrivial periodic cycle, so its limit cycle set is
empty. -/
theorem happyLimitCycleSet_eq_empty_of_isHappyNumber {e b n : ℕ} (hb : 1 < b)
    (hn : IsHappyNumber e b n) :
    happyLimitCycleSet e b n = ∅ := by
  ext x
  simp only [mem_happyLimitCycleSet, Set.mem_empty_iff_false, iff_false, not_and]
  rintro hx ⟨l, hl⟩
  have hx_unh : IsUnhappyNumber e b x := hx.isUnhappyNumber hb
  rw [← hl, isUnhappyNumber_iterate_iff hb hn.pos l] at hx_unh
  exact hx_unh.not_isHappyNumber hn

/-- Advancing by one step of $S_{e,b}$ preserves `happyLimitCycleSet` identically. -/
@[simp]
theorem happyLimitCycleSet_happyFn (e b n : ℕ) :
    happyLimitCycleSet e b (happyFn e b n) = happyLimitCycleSet e b n := by
  ext x
  simp only [mem_happyLimitCycleSet]
  constructor
  · rintro ⟨hx, l, hl⟩
    exact ⟨hx, l + 1, by rwa [Function.iterate_succ_apply]⟩
  · rintro ⟨hx, l, hl⟩
    refine ⟨hx, ?_⟩
    rcases eq_or_ne l 0 with rfl | hl0
    · rw [Function.iterate_zero_apply] at hl
      subst hl
      obtain ⟨_, p, hp0, hp⟩ := hx
      obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp0.ne'
      exact ⟨q, by rwa [← Function.iterate_succ_apply]⟩
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl0
      exact ⟨m, by rwa [← Function.iterate_succ_apply]⟩

/-- Advancing by any iterate of $S_{e,b}$ preserves `happyLimitCycleSet`. -/
theorem happyLimitCycleSet_iterate (e b n l : ℕ) :
    happyLimitCycleSet e b ((happyFn e b)^[l] n) = happyLimitCycleSet e b n := by
  induction l with
  | zero => rfl
  | succ l ih => rw [Function.iterate_succ_apply', happyLimitCycleSet_happyFn, ih]

/-- Multiplying $n$ by any power of $b > 1$ leaves `happyLimitCycleSet` unchanged ($e > 0$). -/
theorem happyLimitCycleSet_mul_pow_base {e b n : ℕ} (he : 0 < e) (hb : 1 < b) (r : ℕ) :
    happyLimitCycleSet e b (n * b ^ r) = happyLimitCycleSet e b n := by
  rw [← happyLimitCycleSet_happyFn e b (n * b ^ r), happyFn_mul_pow_base he hb r,
    happyLimitCycleSet_happyFn]

/-- For $b > 1$, `happyLimitCycleSet e b n` is forward-invariant under $S_{e,b}$. -/
theorem happyFn_mem_happyLimitCycleSet {e b n x : ℕ} (hb : 1 < b)
    (hx : x ∈ happyLimitCycleSet e b n) :
    happyFn e b x ∈ happyLimitCycleSet e b n := by
  obtain ⟨hxper, l, rfl⟩ := hx
  exact ⟨hxper.happyFn hb, l + 1, Function.iterate_succ_apply' _ l n⟩

/-- For $b > 1$, `happyLimitCycleSet e b n` is closed under all iterates of $S_{e,b}$. -/
theorem iterate_mem_happyLimitCycleSet {e b n x : ℕ} (hb : 1 < b)
    (hx : x ∈ happyLimitCycleSet e b n) (l : ℕ) :
    (happyFn e b)^[l] x ∈ happyLimitCycleSet e b n := by
  induction l with
  | zero => exact hx
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    exact happyFn_mem_happyLimitCycleSet hb ih

/-- Transitivity on `happyLimitCycleSet`: any two periodic points reached by $n$ lie on the same
periodic cycle, so every unhappy number reaches a unique cycle. -/
theorem exists_iterate_eq_of_mem_happyLimitCycleSet {e b n x y : ℕ}
    (hx : x ∈ happyLimitCycleSet e b n) (hy : y ∈ happyLimitCycleSet e b n) :
    ∃ l : ℕ, (happyFn e b)^[l] x = y := by
  obtain ⟨_, i, rfl⟩ := hx
  obtain ⟨⟨_, q, hq0, hq⟩, j, rfl⟩ := hy
  rcases le_or_gt i j with hij | hji
  · refine ⟨j - i, ?_⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hij]
  · have hi_le : i ≤ i * q + j := by
      have h1 : i * 1 ≤ i * q := Nat.mul_le_mul_left i hq0
      omega
    refine ⟨i * q + j - i, ?_⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hi_le, Function.iterate_add_apply,
      iterate_mul_eq_self hq i]

/-- Uniqueness of the limit cycle: for $b > 1$, the entire `happyLimitCycleSet e b n` coincides
with the forward orbit of any single member $x \in \mathrm{happyLimitCycleSet}(e, b, n)$. -/
theorem happyLimitCycleSet_eq_range_of_mem {e b n x : ℕ} (hb : 1 < b)
    (hx : x ∈ happyLimitCycleSet e b n) :
    happyLimitCycleSet e b n = Set.range fun l ↦ (happyFn e b)^[l] x := by
  ext y
  constructor
  · intro hy
    exact exists_iterate_eq_of_mem_happyLimitCycleSet hx hy
  · rintro ⟨l, rfl⟩
    exact iterate_mem_happyLimitCycleSet hb hx l

/-- The height of an $e$-power $b$-unhappy number $n$, defined as the least number of iterations of
$S_{e,b}$ required to enter its unique limit cycle `happyLimitCycleSet e b n`. -/
noncomputable def unhappyHeight (e b n : ℕ) : ℕ :=
  sInf {l : ℕ | (happyFn e b)^[l] n ∈ happyLimitCycleSet e b n}

/-- Definitional expansion of `unhappyHeight`. -/
theorem unhappyHeight_def (e b n : ℕ) :
    unhappyHeight e b n = sInf {l : ℕ | (happyFn e b)^[l] n ∈ happyLimitCycleSet e b n} :=
  rfl

/-- For $b > 1$ and any unhappy number $n$, iterating $S_{e,b}$ `unhappyHeight e b n` times lands
in `happyLimitCycleSet e b n`. -/
theorem iterate_unhappyHeight_mem_limitCycle {e b n : ℕ} (hb : 1 < b)
    (hn : IsUnhappyNumber e b n) :
    (happyFn e b)^[unhappyHeight e b n] n ∈ happyLimitCycleSet e b n := by
  obtain ⟨x, hx⟩ := happyLimitCycleSet_nonempty hb hn
  obtain ⟨l, rfl⟩ := hx.2
  exact Nat.sInf_mem (s := {k : ℕ | (happyFn e b)^[k] n ∈ happyLimitCycleSet e b n}) ⟨l, hx⟩

/-- Any iterate index $\ell$ landing in `happyLimitCycleSet e b n` bounds `unhappyHeight e b n`
from above. -/
theorem unhappyHeight_le_of_iterate_mem {e b n l : ℕ}
    (hl : (happyFn e b)^[l] n ∈ happyLimitCycleSet e b n) :
    unhappyHeight e b n ≤ l :=
  Nat.sInf_le hl

/-- Every iterate strictly before `unhappyHeight e b n` lies outside `happyLimitCycleSet e b n`. -/
theorem iterate_notMem_of_lt_unhappyHeight {e b n l : ℕ} (hl : l < unhappyHeight e b n) :
    (happyFn e b)^[l] n ∉ happyLimitCycleSet e b n :=
  fun hmem ↦ (unhappyHeight_le_of_iterate_mem hmem).not_gt hl

/-- Minimality characterization of `unhappyHeight` for $b > 1$ and unhappy $n$. -/
theorem unhappyHeight_eq_iff {e b n h : ℕ} (hb : 1 < b) (hn : IsUnhappyNumber e b n) :
    unhappyHeight e b n = h ↔
      (happyFn e b)^[h] n ∈ happyLimitCycleSet e b n ∧
        ∀ l < h, (happyFn e b)^[l] n ∉ happyLimitCycleSet e b n := by
  constructor
  · rintro rfl
    exact ⟨iterate_unhappyHeight_mem_limitCycle hb hn,
      fun l hl ↦ iterate_notMem_of_lt_unhappyHeight hl⟩
  · rintro ⟨hh, hmin⟩
    have hle : unhappyHeight e b n ≤ h := unhappyHeight_le_of_iterate_mem hh
    have hnotlt : ¬ unhappyHeight e b n < h :=
      fun hlt ↦ hmin (unhappyHeight e b n) hlt (iterate_unhappyHeight_mem_limitCycle hb hn)
    omega

/-- For $b > 1$, an unhappy number $n$ has unhappy height $0$ if and only if $n$ already lies on
its limit cycle. -/
theorem unhappyHeight_eq_zero_iff {e b n : ℕ} (hb : 1 < b) (hn : IsUnhappyNumber e b n) :
    unhappyHeight e b n = 0 ↔ n ∈ happyLimitCycleSet e b n := by
  constructor
  · intro h0
    have hmem := iterate_unhappyHeight_mem_limitCycle hb hn
    rwa [h0, Function.iterate_zero_apply] at hmem
  · intro hmem
    exact Nat.eq_zero_of_le_zero
      (unhappyHeight_le_of_iterate_mem (show (happyFn e b)^[0] n ∈ _ from hmem))

/-- For $b > 1$, an unhappy number $n$ has strictly positive unhappy height if and only if $n$ lies
outside its limit cycle. -/
theorem unhappyHeight_pos_iff {e b n : ℕ} (hb : 1 < b) (hn : IsUnhappyNumber e b n) :
    0 < unhappyHeight e b n ↔ n ∉ happyLimitCycleSet e b n := by
  rw [← not_iff_not, not_lt, Nat.le_zero, unhappyHeight_eq_zero_iff hb hn, not_not]

/-- One-step recurrence for `unhappyHeight`: when $b > 1$ and an unhappy number $n$ is not yet on
its limit cycle, applying $S_{e,b}$ decreases `unhappyHeight` by $1$. -/
theorem unhappyHeight_eq_succ {e b n : ℕ} (hb : 1 < b) (hn : IsUnhappyNumber e b n)
    (hnot : n ∉ happyLimitCycleSet e b n) :
    unhappyHeight e b n = unhappyHeight e b (happyFn e b n) + 1 := by
  have hfn : IsUnhappyNumber e b (happyFn e b n) :=
    (isUnhappyNumber_happyFn_iff hb hn.pos).mpr hn
  have hpos : 0 < unhappyHeight e b n := (unhappyHeight_pos_iff hb hn).mpr hnot
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have hm_mem :
      (happyFn e b)^[m] (happyFn e b n) ∈ happyLimitCycleSet e b (happyFn e b n) := by
    rw [happyLimitCycleSet_happyFn, ← Function.iterate_succ_apply, ← hm]
    exact iterate_unhappyHeight_mem_limitCycle hb hn
  have hle1 : unhappyHeight e b (happyFn e b n) ≤ m := unhappyHeight_le_of_iterate_mem hm_mem
  have hle2 : unhappyHeight e b n ≤ unhappyHeight e b (happyFn e b n) + 1 := by
    refine unhappyHeight_le_of_iterate_mem ?_
    rw [Function.iterate_succ_apply, ← happyLimitCycleSet_happyFn]
    exact iterate_unhappyHeight_mem_limitCycle hb hfn
  omega

/-! ### Happy bases and concrete unhappy witnesses -/

private lemma sum_digits_two_lt_self {n : ℕ} (h1 : 1 < n) : (Nat.digits 2 n).sum < n := by
  have hdiv : 0 < n / 2 := by omega
  have hle : (Nat.digits 2 (n / 2)).sum ≤ n / 2 := Nat.digit_sum_le 2 (n / 2)
  have hdecomp : n % 2 + 2 * (n / 2) = n := Nat.mod_add_div n 2
  rw [Nat.digits_def' one_lt_two (by omega), List.sum_cons]
  omega

/-- Every positive integer is an $e$-power $2$-happy number for every positive exponent $e > 0$. -/
theorem isHappyNumber_two {e n : ℕ} (he : 0 < e) (hn : 0 < n) : IsHappyNumber e 2 n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 1 with rfl | hne1
    · exact isHappyNumber_one e one_lt_two
    · have h1 : 1 < n := by omega
      have hlt : happyFn e 2 n < n := by
        rw [happyFn_two_eq_sum_digits he n]
        exact sum_digits_two_lt_self h1
      exact (isHappyNumber_happyFn_iff one_lt_two hn).mp
        (ih (happyFn e 2 n) hlt (happyFn_pos e one_lt_two hn))

private lemma add_four_mul_nine_lt_four_pow_add_three : ∀ k : ℕ, (k + 4) * 9 < 4 ^ (k + 3)
  | 0 => by omega
  | k + 1 => by
    have ih := add_four_mul_nine_lt_four_pow_add_three k
    have hpow : 4 ^ (k + 1 + 3) = 4 * 4 ^ (k + 3) := by
      rw [show k + 1 + 3 = (k + 3) + 1 by omega, pow_succ']
    omega

private lemma happyFn_two_four_lt_of_ge_sixty_four {n : ℕ} (hn : 64 ≤ n) :
    happyFn 2 4 n < n := by
  have hb : 1 < 4 := by omega
  set L := (Nat.digits 4 n).length
  have h3L : 3 < L := (Nat.lt_digits_length_iff hb n).mpr (by omega : 4 ^ 3 ≤ n)
  have hpow : 4 ^ (L - 1) ≤ n := (Nat.lt_digits_length_iff hb n).mp (by omega)
  have hbound : L * (4 - 1) ^ 2 < 4 ^ (L - 1) := by
    have hk := add_four_mul_nine_lt_four_pow_add_three (L - 4)
    have hL1 : L - 4 + 4 = L := by omega
    have hL2 : L - 4 + 3 = L - 1 := by omega
    rw [hL1, hL2] at hk
    simpa using hk
  exact lt_of_le_of_lt (happyFn_le_length_mul_pred_pow 2 hb n) (lt_of_lt_of_le hbound hpow)

private lemma happyFn_two_four_iterate_seven :
    ∀ m : Fin 64, 0 < m.val → (happyFn 2 4)^[7] m.val = 1 := by
  decide

/-- Every positive integer is a $2$-power $4$-happy number. -/
theorem isHappyNumber_two_four {n : ℕ} (hn : 0 < n) : IsHappyNumber 2 4 n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n 64 with hlt | hge
    · exact ⟨hn, 7, by omega, happyFn_two_four_iterate_seven ⟨n, hlt⟩ hn⟩
    · have hb : 1 < 4 := by omega
      have hpos : 0 < n := by omega
      exact (isHappyNumber_happyFn_iff hb hpos).mp
        (ih (happyFn 2 4 n) (happyFn_two_four_lt_of_ge_sixty_four hge) (happyFn_pos 2 hb hpos))

private lemma isPeriodicHappyPoint_two_three_five : IsPeriodicHappyPoint 2 3 5 :=
  ⟨by omega, 1, Nat.one_pos, by decide⟩

/-- In base $3$ with exponent $2$, $5 = (12)_3$ is a fixed point of $S_{2,3}$ ($1^2 + 2^2 = 5$)
and is therefore $2$-power $3$-unhappy. -/
theorem isUnhappyNumber_two_three_five : IsUnhappyNumber 2 3 5 :=
  isPeriodicHappyPoint_two_three_five.isUnhappyNumber (by omega)

/-- The limit cycle of $5$ under $S_{2,3}$ is the singleton fixed-point cycle $\{5\}$. -/
theorem happyLimitCycleSet_two_three_five : happyLimitCycleSet 2 3 5 = {5} := by
  have hmem : 5 ∈ happyLimitCycleSet 2 3 5 :=
    (self_mem_happyLimitCycleSet_iff 2 3 5).mpr isPeriodicHappyPoint_two_three_five
  rw [happyLimitCycleSet_eq_range_of_mem (by omega) hmem]
  have hfix : ∀ l : ℕ, (happyFn 2 3)^[l] 5 = 5 :=
    Function.iterate_fixed (by decide : happyFn 2 3 5 = 5)
  ext x
  simp [hfix]

/-- Since $5$ is already periodic under $S_{2,3}$, its unhappy height is $0$. -/
theorem unhappyHeight_two_three_five : unhappyHeight 2 3 5 = 0 :=
  (unhappyHeight_eq_zero_iff (by omega) isUnhappyNumber_two_three_five).mpr
    ((self_mem_happyLimitCycleSet_iff 2 3 5).mpr isPeriodicHappyPoint_two_three_five)

/-- Since $15 = (120)_3$ is strictly preperiodic with $S_{2,3}(15) = 5$, its unhappy height is
$1$. -/
theorem unhappyHeight_two_three_fifteen : unhappyHeight 2 3 15 = 1 := by
  have hunh15 : IsUnhappyNumber 2 3 15 := by
    simpa using isUnhappyNumber_mul_pow_base (by omega) (by omega) isUnhappyNumber_two_three_five 1
  have hcyc15 : happyLimitCycleSet 2 3 15 = {5} := by
    simpa using happyLimitCycleSet_mul_pow_base (e := 2) (b := 3) (n := 5) (by omega) (by omega) 1
      |>.trans happyLimitCycleSet_two_three_five
  have hnot15 : 15 ∉ happyLimitCycleSet 2 3 15 := by simp [hcyc15]
  rw [unhappyHeight_eq_succ (by omega) hunh15 hnot15, show happyFn 2 3 15 = 5 by decide,
    unhappyHeight_two_three_five]

end Papers.arxiv_2410_13990
