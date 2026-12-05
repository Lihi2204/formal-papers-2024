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

public import Papers.arxiv_2410_13990.HappyFunction

import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Greedy Digit Decomposition and Arbitrary-Height Constructions

This module formalizes the greedy $e$-power base-$b$ digit decomposition of a target sum $N$, the
associated base-$b$ preimage $x = \mathrm{ofDigits}_b(v)$ of $S_{e,b}$ minimizing the integer value
among all permutations of the greedy digit multiset, the iterated greedy construction of $e$-power
$b$-happy numbers and $e$-power $b$-unhappy numbers of arbitrary height $h$, and the hexadecimal and
base-$30$ examples illustrating non-minimality of the greedy preimage.

## Main declarations

* `Papers.arxiv_2410_13990.greedyTopDigit`, `Papers.arxiv_2410_13990.greedyDigits`,
  `Papers.arxiv_2410_13990.greedyStageRemainder`: top-digit selection
  $\max \{d \in [1, b) \mid d^e \le R\}$, the nonincreasing greedy digit list decomposing
  $N = \sum_i a_i^e$ with $1 \le a_i < b$, and its equivalence with the top-down stage remainders
  and multiplicities from $b - 1$ down to $1$ (`greedyDigits_of_pos`, `pairwise_ge_greedyDigits`,
  `sum_map_pow_greedyDigits`, `count_greedyDigits_eq_div`, `sum_count_greedyDigits_mul_pow`).
* `Papers.arxiv_2410_13990.greedyPreimage`: the base-$b$ integer
  `Nat.ofDigits b (greedyDigits e b N)` satisfying $S_{e,b}(\mathrm{greedyPreimage}(e, b, N)) = N$
  (`happyFn_greedyPreimage`) and minimizing the base-$b$ value across all permutations of the
  greedy digit multiset (`ofDigits_le_of_pairwise_ge_of_perm`, `greedyPreimage_le_ofDigits_of_perm`,
  `greedyPreimage_le_of_digits_perm`).
* `constructHappyOfHeight`, `isHappyNumber_constructHappyOfHeight`,
  `happyHeight_constructHappyOfHeight`, `exists_isHappyNumber_happyHeight_eq`: iterated greedy
  construction producing $e$-power $b$-happy numbers of any prescribed height $h$ for all $e > 1$
  and $b > 1$.
* `constructUnhappyOfHeight`, `isUnhappyNumber_constructUnhappyOfHeight`,
  `happyLimitCycleSet_constructUnhappyOfHeight`, `unhappyHeight_constructUnhappyOfHeight`,
  `exists_isUnhappyNumber_unhappyHeight_eq`: iterated greedy construction producing $e$-power
  $b$-unhappy numbers of any prescribed height $h$ reaching the same limit cycle.
* `greedyDigits_example_586`, `greedyPreimage_example_586`, `minimal_preimage_586`,
  `constructHappyOfHeight_example_30`, `isHappyNumber_838259_base30`,
  `not_isHappyNumber_838259_base3`, `isHappyNumber_797_base30`: concrete evaluations and
  sharpness witnesses in bases $16$ and $30$.

## Source correspondence

* `arxiv_version.tex`, Section 2 (lines 128–189): `greedyTopDigit`, `greedyDigits`,
  `greedyStageRemainder`, `count_greedyDigits_eq_div`, `sum_count_greedyDigits_mul_pow`,
  `greedyPreimage`, `happyFn_greedyPreimage`, and `greedyPreimage_le_of_digits_perm`.
* `arxiv_version.tex`, Section 2, Example 2.1 (lines 137–159): `greedyDigits_example_586`,
  `greedyPreimage_example_586`, `happyFn_example_17972223`, `happyFn_example_24046`, and
  `minimal_preimage_586`.
* `arxiv_version.tex`, Section 2 (lines 191–206): `constructHappyOfHeight`,
  `isHappyNumber_constructHappyOfHeight`, `happyHeight_constructHappyOfHeight`,
  `isHappyNumber_constructHappyOfHeight_base`, `happyHeight_constructHappyOfHeight_base`, and
  `exists_isHappyNumber_happyHeight_eq`.
* `arxiv_version.tex`, Section 2, Example 2.2 (lines 210–221): `constructHappyOfHeight_example_30`,
  `happyFn_example_838259`, `isHappyNumber_838259_base30`, `not_isHappyNumber_838259_base3`, and
  `isHappyNumber_797_base30`.
* `arxiv_version.tex`, Section 4, Remark (lines 431–434): `constructUnhappyOfHeight`,
  `isUnhappyNumber_constructUnhappyOfHeight`, `happyLimitCycleSet_constructUnhappyOfHeight`,
  `unhappyHeight_constructUnhappyOfHeight`, and `exists_isUnhappyNumber_unhappyHeight_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2410_13990

/-! ### Greedy top-digit selection -/

/-- For base $b > 1$ and positive remainder $R > 0$, `greedyTopDigit e b R` is the largest base-$b$
digit $1 \le t < b$ satisfying $t^e \le R$; it returns $0$ when $b \le 1$ or $R = 0$. -/
def greedyTopDigit (e : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | 1, _ => 0
  | d + 2, R =>
    if (d + 1) ^ e ≤ R then d + 1 else greedyTopDigit e (d + 1) R

/-- Definitional step characterization of `greedyTopDigit`. -/
theorem greedyTopDigit_def (e b R : ℕ) :
    greedyTopDigit e b R =
      if b ≤ 1 then 0
      else if (b - 1) ^ e ≤ R then b - 1
      else greedyTopDigit e (b - 1) R := by
  rcases b with _ | _ | d <;> rfl

@[simp, grind =]
theorem greedyTopDigit_zero (e : ℕ) : ∀ b : ℕ, greedyTopDigit e b 0 = 0
  | 0 => rfl
  | 1 => rfl
  | d + 2 => by
    rw [greedyTopDigit]
    have hpos : 0 < (d + 1) ^ e := Nat.pow_pos (Nat.succ_pos d)
    have hnot : ¬ (d + 1) ^ e ≤ 0 := by omega
    simp [hnot, greedyTopDigit_zero e (d + 1)]

@[simp]
theorem greedyTopDigit_of_le_one {e b R : ℕ} (hb : b ≤ 1) : greedyTopDigit e b R = 0 := by
  rcases b with _ | _ | d
  · rfl
  · rfl
  · omega

/-- For $b > 1$ and $R > 0$, `greedyTopDigit e b R` is at least $1$. -/
theorem one_le_greedyTopDigit (e : ℕ) {b R : ℕ} (hb : 1 < b) (hR : 0 < R) :
    1 ≤ greedyTopDigit e b R := by
  induction b with
  | zero => omega
  | succ m ih =>
    rcases m with _ | d
    · omega
    · rw [greedyTopDigit]
      split_ifs with h
      · omega
      · rcases d with _ | d'
        · simp only [zero_add, one_pow] at h
          omega
        · exact ih (Nat.one_lt_succ_succ d')

/-- For $b > 1$ and $R > 0$, `greedyTopDigit e b R` is strictly positive. -/
theorem greedyTopDigit_pos (e : ℕ) {b R : ℕ} (hb : 1 < b) (hR : 0 < R) :
    0 < greedyTopDigit e b R :=
  Nat.zero_lt_of_lt (one_le_greedyTopDigit e hb hR)

/-- Characterization of when `greedyTopDigit e b R` vanishes. -/
theorem greedyTopDigit_eq_zero_iff (e b R : ℕ) :
    greedyTopDigit e b R = 0 ↔ b ≤ 1 ∨ R = 0 := by
  constructor
  · intro h0
    by_contra! h
    have hpos := greedyTopDigit_pos e h.1 (Nat.pos_of_ne_zero h.2)
    omega
  · rintro (hb | rfl)
    · exact greedyTopDigit_of_le_one hb
    · exact greedyTopDigit_zero e b

/-- For $b > 1$ and $R > 0$, `greedyTopDigit e b R` is strictly less than $b$. -/
theorem greedyTopDigit_lt_base (e : ℕ) {b R : ℕ} (hb : 1 < b) (hR : 0 < R) :
    greedyTopDigit e b R < b := by
  induction b with
  | zero => omega
  | succ m ih =>
    rcases m with _ | d
    · omega
    · rw [greedyTopDigit]
      split_ifs with h
      · omega
      · rcases d with _ | d'
        · simp only [zero_add, one_pow] at h
          omega
        · exact (ih (Nat.one_lt_succ_succ d')).trans (Nat.lt_succ_self (d' + 2))

/-- For $b > 1$ and $R > 0$, the $e$-th power of `greedyTopDigit e b R` does not exceed $R$. -/
theorem greedyTopDigit_pow_le (e : ℕ) {b R : ℕ} (hb : 1 < b) (hR : 0 < R) :
    (greedyTopDigit e b R) ^ e ≤ R := by
  induction b with
  | zero => omega
  | succ m ih =>
    rcases m with _ | d
    · omega
    · rw [greedyTopDigit]
      split_ifs with h
      · exact h
      · rcases d with _ | d'
        · simp only [zero_add, one_pow] at h
          omega
        · exact ih (Nat.one_lt_succ_succ d')

/-- Maximality of `greedyTopDigit`: every base-$b$ digit $d$ strictly larger than
`greedyTopDigit e b R` satisfies $R < d^e$. -/
theorem lt_pow_of_greedyTopDigit_lt {e : ℕ} :
    ∀ {b R m : ℕ}, greedyTopDigit e b R < m → m < b → R < m ^ e
  | 0, _, _, _, hmb => by omega
  | 1, _, _, _, hmb => by omega
  | d + 2, R, m, hgt, hmb => by
    rw [greedyTopDigit] at hgt
    split_ifs at hgt with h
    · omega
    · rcases eq_or_lt_of_le (Nat.le_of_lt_succ hmb) with rfl | hlt
      · omega
      · exact lt_pow_of_greedyTopDigit_lt hgt hlt

/-- Exact specification of `greedyTopDigit e b R` when $b > 1$ and $R > 0$ as the unique integer
$1 \le t < b$ with $t^e \le R$ and $R < d^e$ for all $t < d < b$. -/
theorem greedyTopDigit_eq_iff {e b R t : ℕ} (hb : 1 < b) (hR : 0 < R) :
    greedyTopDigit e b R = t ↔
      1 ≤ t ∧ t < b ∧ t ^ e ≤ R ∧ ∀ d, t < d → d < b → R < d ^ e := by
  constructor
  · rintro rfl
    exact ⟨one_le_greedyTopDigit e hb hR, greedyTopDigit_lt_base e hb hR,
      greedyTopDigit_pow_le e hb hR, fun _ hd_gt hd_lt ↦ lt_pow_of_greedyTopDigit_lt hd_gt hd_lt⟩
  · rintro ⟨_, htb, hpow, hmax⟩
    have hnot_lt : ¬ greedyTopDigit e b R < t := fun hlt ↦
      hpow.not_gt (lt_pow_of_greedyTopDigit_lt hlt htb)
    have hnot_gt : ¬ t < greedyTopDigit e b R := fun hlt ↦
      (greedyTopDigit_pow_le e hb hR).not_gt
        (hmax (greedyTopDigit e b R) hlt (greedyTopDigit_lt_base e hb hR))
    omega

/-! ### Greedy digit decomposition and top-down stage equivalence -/

/-- The greedy base-$b$ digit decomposition of $N$ for exponent $e$: sweeping downward from $b - 1$
to $1$ (equivalently jumping directly to $t = \mathrm{greedyTopDigit}(e, b, N)$ at each positive
remainder), it emits $\lfloor R / t^e \rfloor$ copies of $t$ and continues on $R \bmod t^e$,
returning `[]` when $b \le 1$ or $N = 0$. -/
def greedyDigits (e : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | 1, _ => []
  | _ + 2, 0 => []
  | d + 2, n + 1 =>
    List.replicate ((n + 1) / (d + 1) ^ e) (d + 1) ++
      greedyDigits e (d + 1) ((n + 1) % (d + 1) ^ e)

@[simp, grind =]
theorem greedyDigits_zero (e : ℕ) : ∀ b : ℕ, greedyDigits e b 0 = []
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => rfl

@[simp]
theorem greedyDigits_of_le_one {e b : ℕ} (hb : b ≤ 1) (N : ℕ) : greedyDigits e b N = [] := by
  rcases b with _ | _ | d
  · rfl
  · rfl
  · omega

private lemma greedyDigits_succ_succ (e d N : ℕ) :
    greedyDigits e (d + 2) N =
      if N = 0 then []
      else
        List.replicate (N / (d + 1) ^ e) (d + 1) ++
          greedyDigits e (d + 1) (N % (d + 1) ^ e) := by
  rcases N with _ | n <;> rfl

private lemma greedyDigits_eq_of_lt_pow (e : ℕ) :
    ∀ {b b' R : ℕ}, b' ≤ b → (∀ m, b' ≤ m → m < b → R < m ^ e) →
      greedyDigits e b R = greedyDigits e b' R
  | 0, b', R, hle, _ => by
    have hb' : b' = 0 := by omega
    subst hb'
    rfl
  | 1, b', R, hle, _ => by
    rcases b' with _ | _ | _ <;> first | rfl | omega
  | d + 2, b', R, hle, hpow => by
    rcases eq_or_lt_of_le hle with rfl | hlt
    · rfl
    · rcases eq_or_ne R 0 with rfl | hR0
      · simp
      · have hlt_top : R < (d + 1) ^ e := hpow (d + 1) (by omega) (by omega)
        have hdiv : R / (d + 1) ^ e = 0 :=
          (Nat.div_eq_zero_iff_lt (Nat.pow_pos (Nat.succ_pos d))).mpr hlt_top
        have hmod : R % (d + 1) ^ e = R := Nat.mod_eq_of_lt hlt_top
        rw [greedyDigits_succ_succ]
        simp only [hR0, ↓reduceIte, hdiv, hmod, List.replicate_zero, List.nil_append]
        exact greedyDigits_eq_of_lt_pow e (by omega) fun m hm1 hm2 ↦ hpow m hm1 (by omega)

/-- Recursive top-digit step equation for `greedyDigits e b N` when $b > 1$ and $N > 0$: emitting
$\lfloor N / t^e \rfloor$ copies of $t = \mathrm{greedyTopDigit}(e, b, N)$ and recursing on
$N \bmod t^e$ in the same base $b$. -/
theorem greedyDigits_of_pos (e : ℕ) {b N : ℕ} (hb : 1 < b) (hN : 0 < N) :
    greedyDigits e b N =
      List.replicate (N / (greedyTopDigit e b N) ^ e) (greedyTopDigit e b N) ++
        greedyDigits e b (N % (greedyTopDigit e b N) ^ e) := by
  set t := greedyTopDigit e b N
  have ht1 : 1 ≤ t := one_le_greedyTopDigit e hb hN
  have htb : t < b := greedyTopDigit_lt_base e hb hN
  have hdrop1 : greedyDigits e b N = greedyDigits e (t + 1) N :=
    greedyDigits_eq_of_lt_pow e (by omega) fun m hm1 hm2 ↦
      lt_pow_of_greedyTopDigit_lt (by omega) hm2
  have ht_eq : t + 1 = (t - 1) + 2 := by omega
  have ht_sub : t - 1 + 1 = t := by omega
  have hstep :
      greedyDigits e (t + 1) N =
        List.replicate (N / t ^ e) t ++ greedyDigits e t (N % t ^ e) := by
    rw [ht_eq, greedyDigits_succ_succ, ht_sub]
    simp [hN.ne']
  have hmod_lt : N % t ^ e < t ^ e := Nat.mod_lt N (Nat.pow_pos (by omega))
  have hdrop2 : greedyDigits e b (N % t ^ e) = greedyDigits e t (N % t ^ e) :=
    greedyDigits_eq_of_lt_pow e (by omega) fun m hm1 _ ↦
      hmod_lt.trans_le (Nat.pow_le_pow_left hm1 e)
  rw [hdrop1, hstep, hdrop2]

/-- Definitional characterization of `greedyDigits` matching the top-digit greedy loop. -/
theorem greedyDigits_def (e b N : ℕ) :
    greedyDigits e b N =
      if 1 < b ∧ 0 < N then
        List.replicate (N / (greedyTopDigit e b N) ^ e) (greedyTopDigit e b N) ++
          greedyDigits e b (N % (greedyTopDigit e b N) ^ e)
      else
        [] := by
  split_ifs with h
  · exact greedyDigits_of_pos e h.1 h.2
  · rcases le_or_gt b 1 with hb | hb
    · exact greedyDigits_of_le_one hb N
    · have hN0 : N = 0 := by omega
      subst hN0
      exact greedyDigits_zero e b

/-- For $b > 1$ and $N > 0$, `greedyDigits e b N` is nonempty. -/
theorem greedyDigits_ne_nil {e b N : ℕ} (hb : 1 < b) (hN : 0 < N) :
    greedyDigits e b N ≠ [] := by
  rw [greedyDigits_of_pos e hb hN]
  have hdiv : 0 < N / (greedyTopDigit e b N) ^ e :=
    Nat.div_pos (greedyTopDigit_pow_le e hb hN) (Nat.pow_pos (greedyTopDigit_pos e hb hN))
  simp [Nat.pos_iff_ne_zero.mp hdiv]

/-- `greedyDigits e b N` is empty if and only if $b \le 1$ or $N = 0$. -/
theorem greedyDigits_eq_nil_iff (e b N : ℕ) :
    greedyDigits e b N = [] ↔ b ≤ 1 ∨ N = 0 := by
  constructor
  · intro hnil
    by_contra! h
    exact greedyDigits_ne_nil h.1 (Nat.pos_of_ne_zero h.2) hnil
  · rintro (hb | rfl)
    · exact greedyDigits_of_le_one hb N
    · exact greedyDigits_zero e b

/-- Every digit produced by `greedyDigits e b N` is at least $1$. -/
theorem one_le_of_mem_greedyDigits {e : ℕ} :
    ∀ {b N d : ℕ}, d ∈ greedyDigits e b N → 1 ≤ d
  | 0, _, _, hd => by simp [greedyDigits] at hd
  | 1, _, _, hd => by simp [greedyDigits] at hd
  | _ + 2, 0, _, hd => by simp [greedyDigits] at hd
  | m + 2, n + 1, d, hd => by
    simp only [greedyDigits, List.mem_append] at hd
    rcases hd with hrep | htail
    · rw [List.eq_of_mem_replicate hrep]
      omega
    · exact one_le_of_mem_greedyDigits htail

/-- Every digit produced by `greedyDigits e b N` is strictly less than $b$. -/
theorem lt_base_of_mem_greedyDigits {e : ℕ} :
    ∀ {b N d : ℕ}, d ∈ greedyDigits e b N → d < b
  | 0, _, _, hd => by simp [greedyDigits] at hd
  | 1, _, _, hd => by simp [greedyDigits] at hd
  | _ + 2, 0, _, hd => by simp [greedyDigits] at hd
  | m + 2, n + 1, d, hd => by
    simp only [greedyDigits, List.mem_append] at hd
    rcases hd with hrep | htail
    · rw [List.eq_of_mem_replicate hrep]
      omega
    · exact (lt_base_of_mem_greedyDigits htail).trans (Nat.lt_succ_self (m + 1))

/-- Every digit in `greedyDigits e b N` is bounded above by `greedyTopDigit e b N`. -/
theorem le_greedyTopDigit_of_mem_greedyDigits {e b N d : ℕ} (hd : d ∈ greedyDigits e b N) :
    d ≤ greedyTopDigit e b N := by
  rcases le_or_gt b 1 with hb | hb
  · rw [greedyDigits_of_le_one hb] at hd
    cases hd
  · rcases eq_or_ne N 0 with rfl | hN0
    · rw [greedyDigits_zero] at hd
      cases hd
    · have hN : 0 < N := Nat.pos_of_ne_zero hN0
      set t := greedyTopDigit e b N
      have htb : t < b := greedyTopDigit_lt_base e hb hN
      have hdrop : greedyDigits e b N = greedyDigits e (t + 1) N :=
        greedyDigits_eq_of_lt_pow e (by omega) fun m hm1 hm2 ↦
          lt_pow_of_greedyTopDigit_lt (by omega) hm2
      rw [hdrop] at hd
      exact Nat.le_of_lt_succ (lt_base_of_mem_greedyDigits hd)

/-- The digits in `greedyDigits e b N` are sorted in nonincreasing order from head to tail. -/
theorem pairwise_ge_greedyDigits (e : ℕ) :
    ∀ b N : ℕ, (greedyDigits e b N).Pairwise (· ≥ ·)
  | 0, _ => List.Pairwise.nil
  | 1, _ => List.Pairwise.nil
  | _ + 2, 0 => List.Pairwise.nil
  | m + 2, n + 1 => by
    simp only [greedyDigits, List.pairwise_append]
    refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl),
      pairwise_ge_greedyDigits e (m + 1) _, fun x hx y hy ↦ ?_⟩
    rw [List.eq_of_mem_replicate hx]
    exact (lt_base_of_mem_greedyDigits hy).le

/-- For $b > 1$, the $e$-th powers of the digits in `greedyDigits e b N` sum to $N$. -/
theorem sum_map_pow_greedyDigits {e b : ℕ} (hb : 1 < b) (N : ℕ) :
    ((greedyDigits e b N).map (· ^ e)).sum = N := by
  induction b generalizing N with
  | zero => omega
  | succ k ih =>
    rcases k with _ | m
    · omega
    · rcases N with _ | n
      · simp
      · simp only [greedyDigits, List.map_append, List.sum_append, List.map_replicate,
          List.sum_replicate, smul_eq_mul]
        rcases m with _ | m'
        · simp
        · rw [ih (Nat.one_lt_succ_succ m'), mul_comm, Nat.div_add_mod]

/-- The remainder entering stage $d$ of the top-down greedy sweep from $b - 1$ down to $1$: for
$d \ge b - 1$ it starts at $N$, and each step from $m$ to $m - 1$ reduces the remainder modulo
$m^e$. -/
def greedyStageRemainder (e : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, N, _ => N
  | m + 1, N, d =>
    if m ≤ d then N else greedyStageRemainder e m (N % m ^ e) d

/-- At or above the initial top digit $b - 1$, `greedyStageRemainder e b N d` equals $N$. -/
theorem greedyStageRemainder_of_ge (e : ℕ) :
    ∀ (b N : ℕ) {d : ℕ}, b ≤ d + 1 → greedyStageRemainder e b N d = N
  | 0, _, _, _ => rfl
  | m + 1, N, d, hd => by
    rw [greedyStageRemainder]
    have hle : m ≤ d := by omega
    simp [hle]

/-- Below $b - 1$, `greedyStageRemainder e b N d` reduces the stage-$(d + 1)$ remainder modulo
$(d + 1)^e$. -/
theorem greedyStageRemainder_of_lt (e : ℕ) :
    ∀ (b N : ℕ) {d : ℕ}, d + 1 < b →
      greedyStageRemainder e b N d = greedyStageRemainder e b N (d + 1) % (d + 1) ^ e
  | 0, _, _, hd => by omega
  | m + 1, N, d, hd => by
    have hnot : ¬ m ≤ d := by omega
    rw [greedyStageRemainder, greedyStageRemainder]
    simp only [hnot, ↓reduceIte]
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hd) with rfl | hlt
    · simp [greedyStageRemainder_of_ge e (d + 1) _ le_rfl]
    · have hnot' : ¬ m ≤ d + 1 := by omega
      simp only [hnot', ↓reduceIte]
      exact greedyStageRemainder_of_lt e m (N % m ^ e) hlt

/-- Definitional step characterization of `greedyStageRemainder`. -/
theorem greedyStageRemainder_def (e b N d : ℕ) :
    greedyStageRemainder e b N d =
      if b ≤ d + 1 then N else greedyStageRemainder e b N (d + 1) % (d + 1) ^ e := by
  split_ifs with h
  · exact greedyStageRemainder_of_ge e b N h
  · exact greedyStageRemainder_of_lt e b N (by omega)

/-- Connection between `greedyDigits` and the top-down stage description: for every $b > 1$ and
every nonzero base-$b$ digit $1 \le d < b$, the multiplicity of $d$ in `greedyDigits e b N` equals
the greedy quotient $\lfloor R_d / d^e \rfloor$ at stage $d$. -/
theorem count_greedyDigits_eq_div {e b N d : ℕ} (hb : 1 < b) (hd1 : 1 ≤ d) (hdb : d < b) :
    (greedyDigits e b N).count d = greedyStageRemainder e b N d / d ^ e := by
  induction b generalizing N with
  | zero => omega
  | succ k ih =>
    rcases k with _ | m
    · omega
    · rcases N with _ | n
      · have hzero : ∀ b' N' : ℕ, N' = 0 → greedyStageRemainder e b' N' d = 0 := by
          intro b'
          induction b' with
          | zero => intro _ h0; exact h0
          | succ q ihq =>
            intro N' h0
            subst h0
            rw [greedyStageRemainder]
            split_ifs
            · rfl
            · exact ihq _ (Nat.zero_mod _)
        rw [greedyDigits_zero, List.count_nil, hzero (m + 2) 0 rfl, Nat.zero_div]
      · simp only [greedyDigits, List.count_append, List.count_replicate]
        rw [greedyStageRemainder]
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hdb) with hd_eq | hlt
        · subst hd_eq
          have hnotMem : (m + 1) ∉ greedyDigits e (m + 1) ((n + 1) % (m + 1) ^ e) :=
            fun hmem ↦ (lt_base_of_mem_greedyDigits hmem).ne rfl
          simp [List.count_eq_zero.mpr hnotMem]
        · have hne : m + 1 ≠ d := by omega
          have hnot_le : ¬ m + 1 ≤ d := by omega
          rcases m with _ | m'
          · omega
          · simp only [beq_iff_eq, hne, ↓reduceIte, zero_add, hnot_le]
            exact ih (Nat.one_lt_succ_succ m') hlt

private lemma list_sum_map_pow_eq_sum_Ico_count (e b : ℕ) :
    ∀ {L : List ℕ}, (∀ d ∈ L, 1 ≤ d ∧ d < b) →
      (L.map (· ^ e)).sum = ∑ d ∈ Finset.Ico 1 b, L.count d * d ^ e
  | [], _ => by simp
  | a :: tl, hL => by
    have ha_bounds := hL a List.mem_cons_self
    have ha : a ∈ Finset.Ico 1 b := Finset.mem_Ico.mpr ha_bounds
    have htl := list_sum_map_pow_eq_sum_Ico_count e b
      (fun x hx ↦ hL x (List.mem_cons_of_mem a hx))
    rw [List.map_cons, List.sum_cons, htl]
    have hcons :
        ∑ d ∈ Finset.Ico 1 b, (a :: tl).count d * d ^ e =
          ∑ d ∈ Finset.Ico 1 b, tl.count d * d ^ e +
            ∑ d ∈ Finset.Ico 1 b, (if a = d then d ^ e else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [List.count_cons]
      by_cases had : a = d <;> simp [had, Nat.add_mul]
    rw [hcons, Finset.sum_ite_eq (Finset.Ico 1 b) a (fun d ↦ d ^ e)]
    simp [ha, add_comm]

/-- Grouping `greedyDigits e b N` by digit value $1 \le d < b$ recovers the target sum
$\sum_{d=1}^{b-1} \mathrm{count}(d) \cdot d^e = N$ whenever $b > 1$. -/
theorem sum_count_greedyDigits_mul_pow {e b : ℕ} (hb : 1 < b) (N : ℕ) :
    ∑ d ∈ Finset.Ico 1 b, (greedyDigits e b N).count d * d ^ e = N := by
  rw [← list_sum_map_pow_eq_sum_Ico_count e b
    (fun _ hd ↦ ⟨one_le_of_mem_greedyDigits hd, lt_base_of_mem_greedyDigits hd⟩),
    sum_map_pow_greedyDigits hb N]

/-! ### Greedy preimage and digit-multiset minimality -/

/-- The greedy base-$b$ preimage of $N$ under $S_{e,b}$, formed by interpreting the nonincreasing
list `greedyDigits e b N` in little-endian base-$b$ positional notation so that smaller digits
occupy more significant positions and larger digits occupy less significant positions. -/
def greedyPreimage (e b N : ℕ) : ℕ :=
  Nat.ofDigits b (greedyDigits e b N)

/-- Definitional expansion of `greedyPreimage`. -/
theorem greedyPreimage_def (e b N : ℕ) :
    greedyPreimage e b N = Nat.ofDigits b (greedyDigits e b N) :=
  rfl

@[simp, grind =]
theorem greedyPreimage_zero (e b : ℕ) : greedyPreimage e b 0 = 0 := by
  simp [greedyPreimage_def]

@[simp]
theorem greedyPreimage_of_le_one {e b : ℕ} (hb : b ≤ 1) (N : ℕ) : greedyPreimage e b N = 0 := by
  simp [greedyPreimage_def, hb]

/-- For $b > 1$, the canonical base-$b$ digit list of `greedyPreimage e b N` is exactly
`greedyDigits e b N`. -/
@[simp]
theorem digits_greedyPreimage {e b : ℕ} (hb : 1 < b) (N : ℕ) :
    Nat.digits b (greedyPreimage e b N) = greedyDigits e b N := by
  rw [greedyPreimage_def]
  refine Nat.digits_ofDigits b hb (greedyDigits e b N)
    (fun _ hd ↦ lt_base_of_mem_greedyDigits hd) fun hne ↦ ?_
  have hlast := one_le_of_mem_greedyDigits (List.getLast_mem hne)
  omega

/-- For $e > 0$ and $b > 1$, `greedyPreimage e b N` is a right inverse of `happyFn e b`:
$S_{e,b}(\mathrm{greedyPreimage}(e, b, N)) = N$. -/
theorem happyFn_greedyPreimage {e b : ℕ} (he : 0 < e) (hb : 1 < b) (N : ℕ) :
    happyFn e b (greedyPreimage e b N) = N := by
  rw [greedyPreimage_def, happyFn_ofDigits he hb (fun _ hd ↦ lt_base_of_mem_greedyDigits hd),
    sum_map_pow_greedyDigits hb N]

/-- For $b > 1$ and $N > 0$, `greedyPreimage e b N` is strictly positive. -/
theorem greedyPreimage_pos {e b N : ℕ} (hb : 1 < b) (hN : 0 < N) :
    0 < greedyPreimage e b N := by
  have hne : Nat.digits b (greedyPreimage e b N) ≠ [] := by
    rw [digits_greedyPreimage hb]
    exact greedyDigits_ne_nil hb hN
  exact Nat.pos_of_ne_zero (Nat.digits_ne_nil_iff_ne_zero.mp hne)

/-- For $e > 1$, $b > 1$, and $N > 1$, `greedyPreimage e b N` is strictly greater than $1$. -/
theorem one_lt_greedyPreimage {e b N : ℕ} (he : 1 < e) (hb : 1 < b) (hN : 1 < N) :
    1 < greedyPreimage e b N := by
  have hpos : 0 < greedyPreimage e b N := greedyPreimage_pos hb (by omega)
  have hne1 : greedyPreimage e b N ≠ 1 := by
    intro h1
    have hfn := happyFn_greedyPreimage (Nat.zero_lt_of_lt he) hb N
    rw [h1, happyFn_one e hb] at hfn
    omega
  omega

/-- Rearrangement inequality for `Nat.ofDigits`: for any base $b \ge 1$, if $L_1$ is sorted in
nonincreasing little-endian order (`Pairwise (· ≥ ·)`, placing larger digits at smaller powers of
$b$), then `Nat.ofDigits b L₁ ≤ Nat.ofDigits b L₂` for every permutation $L_2$ of $L_1$. -/
theorem ofDigits_le_of_pairwise_ge_of_perm {b : ℕ} (hb : 1 ≤ b) :
    ∀ {L₁ L₂ : List ℕ}, L₁.Pairwise (· ≥ ·) → L₂.Perm L₁ →
      Nat.ofDigits b L₁ ≤ Nat.ofDigits b L₂
  | [], L₂, _, hperm => by
    rw [List.perm_nil.mp hperm]
  | a :: tl₁, L₂, hsort, hperm => by
    obtain ⟨ha_max, htl_sort⟩ := List.pairwise_cons.mp hsort
    cases L₂ with
    | nil => exact absurd (List.perm_nil.mp hperm.symm) (List.cons_ne_nil a tl₁)
    | cons c tl₂ =>
      have hc_le : c ≤ a := by
        have hc_mem : c ∈ a :: tl₁ := hperm.subset List.mem_cons_self
        rcases List.mem_cons.mp hc_mem with rfl | hmem
        · exact le_rfl
        · exact ha_max c hmem
      have ha_mem : a ∈ c :: tl₂ := hperm.symm.subset List.mem_cons_self
      rcases List.mem_cons.mp ha_mem with rfl | ha_tl₂
      · have ih := ofDigits_le_of_pairwise_ge_of_perm hb htl_sort hperm.cons_inv
        rw [Nat.ofDigits_cons, Nat.ofDigits_cons]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left b ih) a
      · obtain ⟨u, v, rfl⟩ := List.append_of_mem ha_tl₂
        have hperm' : (u ++ c :: v).Perm tl₁ := by
          have hswap : (a :: (u ++ c :: v)).Perm (c :: (u ++ a :: v)) := by
            refine ((List.perm_middle.cons a).trans ?_).trans (List.perm_middle.cons c).symm
            exact List.Perm.swap c a (u ++ v)
          exact (hswap.trans hperm).cons_inv
        have ih := ofDigits_le_of_pairwise_ge_of_perm hb htl_sort hperm'
        have hstep1 : Nat.ofDigits b (a :: tl₁) ≤ Nat.ofDigits b (a :: (u ++ c :: v)) := by
          rw [Nat.ofDigits_cons, Nat.ofDigits_cons]
          exact Nat.add_le_add_left (Nat.mul_le_mul_left b ih) a
        have hstep2 :
            Nat.ofDigits b (a :: (u ++ c :: v)) ≤ Nat.ofDigits b (c :: (u ++ a :: v)) := by
          simp only [Nat.ofDigits_cons, Nat.ofDigits_append]
          have hpow : 1 ≤ b ^ u.length := Nat.one_le_pow u.length b hb
          have hK : 1 ≤ b * b ^ u.length := by nlinarith
          nlinarith
        exact hstep1.trans hstep2

/-- Digit-multiset minimality of `greedyPreimage`: for $b > 1$ and any list $L$ that is a
permutation of `greedyDigits e b N`, `greedyPreimage e b N ≤ Nat.ofDigits b L`. -/
theorem greedyPreimage_le_ofDigits_of_perm {e b N : ℕ} (hb : 1 < b) {L : List ℕ}
    (hperm : L.Perm (greedyDigits e b N)) :
    greedyPreimage e b N ≤ Nat.ofDigits b L :=
  ofDigits_le_of_pairwise_ge_of_perm hb.le (pairwise_ge_greedyDigits e b N) hperm

/-- Every natural number $y$ whose base-$b$ digits ($b > 1$) are a permutation of
`greedyDigits e b N` satisfies `greedyPreimage e b N ≤ y`. -/
theorem greedyPreimage_le_of_digits_perm {e b N y : ℕ} (hb : 1 < b)
    (hperm : (Nat.digits b y).Perm (greedyDigits e b N)) :
    greedyPreimage e b N ≤ y :=
  (greedyPreimage_le_ofDigits_of_perm hb hperm).trans_eq (Nat.ofDigits_digits b y)

/-! ### Constructing $e$-power $b$-happy numbers of prescribed height -/

/-- Iterated greedy construction of an $e$-power $b$-happy number of height $h \ge 1$ starting from
a height-$1$ seed $N$, defined by applying `greedyPreimage e b` exactly $h - 1$ times to $N$. -/
def constructHappyOfHeight (e b N h : ℕ) : ℕ :=
  (greedyPreimage e b)^[h - 1] N

/-- Definitional expansion of `constructHappyOfHeight`. -/
theorem constructHappyOfHeight_def (e b N h : ℕ) :
    constructHappyOfHeight e b N h = (greedyPreimage e b)^[h - 1] N :=
  rfl

@[simp, grind =]
theorem constructHappyOfHeight_zero (e b N : ℕ) :
    constructHappyOfHeight e b N 0 = N :=
  rfl

@[simp, grind =]
theorem constructHappyOfHeight_one (e b N : ℕ) :
    constructHappyOfHeight e b N 1 = N :=
  rfl

/-- For $h \ge 1$, advancing from height $h$ to $h + 1$ applies `greedyPreimage e b` once. -/
theorem constructHappyOfHeight_succ (e b N : ℕ) {h : ℕ} (hh : 1 ≤ h) :
    constructHappyOfHeight e b N (h + 1) =
      greedyPreimage e b (constructHappyOfHeight e b N h) := by
  rw [constructHappyOfHeight_def, constructHappyOfHeight_def,
    show h + 1 - 1 = (h - 1) + 1 by omega, Function.iterate_succ_apply']

/-- For $e > 1$, $b > 1$, $N > 1$, and $h \ge 1$, `constructHappyOfHeight e b N h` exceeds $1$. -/
theorem one_lt_constructHappyOfHeight {e b N h : ℕ} (he : 1 < e) (hb : 1 < b)
    (hN : 1 < N) (hh : 1 ≤ h) :
    1 < constructHappyOfHeight e b N h := by
  induction h, hh using Nat.le_induction with
  | base => simpa using hN
  | succ k hk ih =>
    rw [constructHappyOfHeight_succ e b N hk]
    exact one_lt_greedyPreimage he hb ih

private lemma one_lt_of_happyHeight_eq_one {e b N : ℕ} (hN : IsHappyNumber e b N)
    (hN1 : happyHeight e b N = 1) : 1 < N := by
  have hpos : 0 < N := hN.pos
  have hne1 : N ≠ 1 := by
    intro rfl
    rw [happyHeight_one] at hN1
    omega
  omega

/-- Starting from any $e$-power $b$-happy number $N$ of height $1$ with $e > 1$ and $b > 1$,
`constructHappyOfHeight e b N h` is an $e$-power $b$-happy number for every $h \ge 1$. -/
theorem isHappyNumber_constructHappyOfHeight {e b N h : ℕ} (he : 1 < e) (hb : 1 < b)
    (hN : IsHappyNumber e b N) (hN1 : happyHeight e b N = 1) (hh : 1 ≤ h) :
    IsHappyNumber e b (constructHappyOfHeight e b N h) := by
  have hN_gt1 : 1 < N := one_lt_of_happyHeight_eq_one hN hN1
  induction h, hh using Nat.le_induction with
  | base => simpa using hN
  | succ k hk ih =>
    rw [constructHappyOfHeight_succ e b N hk]
    have hk_gt1 : 1 < constructHappyOfHeight e b N k :=
      one_lt_constructHappyOfHeight he hb hN_gt1 hk
    have hpos : 0 < greedyPreimage e b (constructHappyOfHeight e b N k) :=
      Nat.zero_lt_of_lt (one_lt_greedyPreimage he hb hk_gt1)
    rw [← isHappyNumber_happyFn_iff hb hpos, happyFn_greedyPreimage (Nat.zero_lt_of_lt he) hb]
    exact ih

/-- Starting from any $e$-power $b$-happy number $N$ of height $1$ with $e > 1$ and $b > 1$,
`constructHappyOfHeight e b N h` has happy height $h$ for every $h \ge 1$. -/
theorem happyHeight_constructHappyOfHeight {e b N h : ℕ} (he : 1 < e) (hb : 1 < b)
    (hN : IsHappyNumber e b N) (hN1 : happyHeight e b N = 1) (hh : 1 ≤ h) :
    happyHeight e b (constructHappyOfHeight e b N h) = h := by
  have hN_gt1 : 1 < N := one_lt_of_happyHeight_eq_one hN hN1
  induction h, hh using Nat.le_induction with
  | base => simpa using hN1
  | succ k hk ih =>
    have hhappy : IsHappyNumber e b (constructHappyOfHeight e b N (k + 1)) :=
      isHappyNumber_constructHappyOfHeight he hb hN hN1 (by omega)
    have hgt1 : 1 < constructHappyOfHeight e b N (k + 1) :=
      one_lt_constructHappyOfHeight he hb hN_gt1 (by omega)
    rw [happyHeight_eq_succ hb hhappy hgt1, constructHappyOfHeight_succ e b N hk,
      happyFn_greedyPreimage (Nat.zero_lt_of_lt he) hb, ih]

/-- Using the canonical seed $N = b = (10)_b$, `constructHappyOfHeight e b b h` is an $e$-power
$b$-happy number for all $e > 1$, $b > 1$, and $h \ge 1$. -/
theorem isHappyNumber_constructHappyOfHeight_base {e b h : ℕ} (he : 1 < e) (hb : 1 < b)
    (hh : 1 ≤ h) :
    IsHappyNumber e b (constructHappyOfHeight e b b h) :=
  isHappyNumber_constructHappyOfHeight he hb (isHappyNumber_base (Nat.zero_lt_of_lt he) hb)
    (happyHeight_base (Nat.zero_lt_of_lt he) hb) hh

/-- Using the canonical seed $N = b = (10)_b$, `constructHappyOfHeight e b b h` has happy height
$h$ for all $e > 1$, $b > 1$, and $h \ge 1$. -/
theorem happyHeight_constructHappyOfHeight_base {e b h : ℕ} (he : 1 < e) (hb : 1 < b)
    (hh : 1 ≤ h) :
    happyHeight e b (constructHappyOfHeight e b b h) = h :=
  happyHeight_constructHappyOfHeight he hb (isHappyNumber_base (Nat.zero_lt_of_lt he) hb)
    (happyHeight_base (Nat.zero_lt_of_lt he) hb) hh

/-- For every exponent $e > 1$, base $b > 1$, and height $h \in \mathbb{N}$, there exists an
$e$-power $b$-happy number of height $h$. -/
theorem exists_isHappyNumber_happyHeight_eq {e b : ℕ} (he : 1 < e) (hb : 1 < b) (h : ℕ) :
    ∃ n : ℕ, IsHappyNumber e b n ∧ happyHeight e b n = h := by
  rcases eq_or_ne h 0 with rfl | hh0
  · exact ⟨1, isHappyNumber_one e hb, happyHeight_one e b⟩
  · have hh : 1 ≤ h := Nat.pos_of_ne_zero hh0
    exact ⟨constructHappyOfHeight e b b h,
      isHappyNumber_constructHappyOfHeight_base he hb hh,
      happyHeight_constructHappyOfHeight_base he hb hh⟩

/-! ### Constructing $e$-power $b$-unhappy numbers of prescribed height -/

/-- Iterated greedy construction of an $e$-power $b$-unhappy number of height $h \ge 1$ starting
from an unhappy seed $N$ of height $1$, defined by applying `greedyPreimage e b` $h - 1$ times. -/
def constructUnhappyOfHeight (e b N h : ℕ) : ℕ :=
  (greedyPreimage e b)^[h - 1] N

/-- Definitional expansion of `constructUnhappyOfHeight`. -/
theorem constructUnhappyOfHeight_def (e b N h : ℕ) :
    constructUnhappyOfHeight e b N h = (greedyPreimage e b)^[h - 1] N :=
  rfl

@[simp, grind =]
theorem constructUnhappyOfHeight_zero (e b N : ℕ) :
    constructUnhappyOfHeight e b N 0 = N :=
  rfl

@[simp, grind =]
theorem constructUnhappyOfHeight_one (e b N : ℕ) :
    constructUnhappyOfHeight e b N 1 = N :=
  rfl

/-- For $h \ge 1$, advancing `constructUnhappyOfHeight` from $h$ to $h + 1$ applies
`greedyPreimage e b` once. -/
theorem constructUnhappyOfHeight_succ (e b N : ℕ) {h : ℕ} (hh : 1 ≤ h) :
    constructUnhappyOfHeight e b N (h + 1) =
      greedyPreimage e b (constructUnhappyOfHeight e b N h) := by
  rw [constructUnhappyOfHeight_def, constructUnhappyOfHeight_def,
    show h + 1 - 1 = (h - 1) + 1 by omega, Function.iterate_succ_apply']

/-- Starting from any $e$-power $b$-unhappy number $N$ with $e > 1$ and $b > 1$,
`constructUnhappyOfHeight e b N h` is $e$-power $b$-unhappy for every $h \ge 1$. -/
theorem isUnhappyNumber_constructUnhappyOfHeight {e b N h : ℕ} (he : 1 < e) (hb : 1 < b)
    (hN : IsUnhappyNumber e b N) (hh : 1 ≤ h) :
    IsUnhappyNumber e b (constructUnhappyOfHeight e b N h) := by
  induction h, hh using Nat.le_induction with
  | base => simpa using hN
  | succ k hk ih =>
    rw [constructUnhappyOfHeight_succ e b N hk]
    have hpos : 0 < greedyPreimage e b (constructUnhappyOfHeight e b N k) :=
      Nat.zero_lt_of_lt (one_lt_greedyPreimage he hb (ih.one_lt hb))
    rw [← isUnhappyNumber_happyFn_iff hb hpos, happyFn_greedyPreimage (Nat.zero_lt_of_lt he) hb]
    exact ih

/-- For $e > 0$ and $b > 1$, `constructUnhappyOfHeight e b N h` has the same limit cycle set as
$N$ for every $N$ and $h$. -/
theorem happyLimitCycleSet_constructUnhappyOfHeight {e b : ℕ} (he : 0 < e) (hb : 1 < b)
    (N h : ℕ) :
    happyLimitCycleSet e b (constructUnhappyOfHeight e b N h) = happyLimitCycleSet e b N := by
  rw [constructUnhappyOfHeight_def]
  induction h - 1 with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',
      ← happyLimitCycleSet_happyFn e b (greedyPreimage e b ((greedyPreimage e b)^[k] N)),
      happyFn_greedyPreimage he hb, ih]

/-- Starting from any $e$-power $b$-unhappy number $N$ of unhappy height $1$ with $e > 1$ and
$b > 1$, `constructUnhappyOfHeight e b N h` has unhappy height $h$ for every $h \ge 1$. -/
theorem unhappyHeight_constructUnhappyOfHeight {e b N h : ℕ} (he : 1 < e) (hb : 1 < b)
    (hN : IsUnhappyNumber e b N) (hN1 : unhappyHeight e b N = 1) (hh : 1 ≤ h) :
    unhappyHeight e b (constructUnhappyOfHeight e b N h) = h := by
  induction h, hh using Nat.le_induction with
  | base => simpa using hN1
  | succ k hk ih =>
    set M := constructUnhappyOfHeight e b N k
    have hM_unh : IsUnhappyNumber e b M :=
      isUnhappyNumber_constructUnhappyOfHeight he hb hN hk
    have hM_notMem : M ∉ happyLimitCycleSet e b M :=
      (unhappyHeight_pos_iff hb hM_unh).mp (by omega)
    have hsucc_unh : IsUnhappyNumber e b (constructUnhappyOfHeight e b N (k + 1)) :=
      isUnhappyNumber_constructUnhappyOfHeight he hb hN (by omega)
    have hsucc_notMem :
        constructUnhappyOfHeight e b N (k + 1) ∉
          happyLimitCycleSet e b (constructUnhappyOfHeight e b N (k + 1)) := by
      intro hmem
      have hfn_mem : happyFn e b (constructUnhappyOfHeight e b N (k + 1)) ∈
          happyLimitCycleSet e b (constructUnhappyOfHeight e b N (k + 1)) :=
        happyFn_mem_happyLimitCycleSet hb hmem
      rw [constructUnhappyOfHeight_succ e b N hk,
        ← happyLimitCycleSet_happyFn e b (greedyPreimage e b M),
        happyFn_greedyPreimage (Nat.zero_lt_of_lt he) hb] at hfn_mem
      exact hM_notMem hfn_mem
    rw [unhappyHeight_eq_succ hb hsucc_unh hsucc_notMem,
      constructUnhappyOfHeight_succ e b N hk,
      happyFn_greedyPreimage (Nat.zero_lt_of_lt he) hb, ih]

private lemma lt_pow_of_one_lt {b : ℕ} (hb : 1 < b) : ∀ s : ℕ, s < b ^ s
  | 0 => by simp
  | s + 1 => by
    have ih := lt_pow_of_one_lt hb s
    rw [pow_succ']
    have h1 : 2 * b ^ s ≤ b * b ^ s := Nat.mul_le_mul_right (b ^ s) hb
    have h2 : 1 ≤ b ^ s := Nat.one_le_pow s b (by omega)
    omega

/-- Given any $e$-power $b$-unhappy number $n$ ($e > 1$, $b > 1$) and any target height
$h \in \mathbb{N}$, there exists an $e$-power $b$-unhappy number $m$ reaching the exact same limit
cycle as $n$ with `unhappyHeight e b m = h`. -/
theorem exists_isUnhappyNumber_unhappyHeight_eq {e b n : ℕ} (he : 1 < e) (hb : 1 < b)
    (hn : IsUnhappyNumber e b n) (h : ℕ) :
    ∃ m : ℕ, IsUnhappyNumber e b m ∧
      happyLimitCycleSet e b m = happyLimitCycleSet e b n ∧
      unhappyHeight e b m = h := by
  obtain ⟨r, hr_mem⟩ := happyLimitCycleSet_nonempty hb hn
  obtain ⟨hr_per, l, hl⟩ := hr_mem
  have hr_unh : IsUnhappyNumber e b r := hr_per.isUnhappyNumber hb
  have hr_cyc : happyLimitCycleSet e b r = happyLimitCycleSet e b n := by
    rw [← hl, happyLimitCycleSet_iterate]
  have hr_self : r ∈ happyLimitCycleSet e b r :=
    (self_mem_happyLimitCycleSet_iff e b r).mpr hr_per
  rcases eq_or_ne h 0 with rfl | hh0
  · exact ⟨r, hr_unh, hr_cyc, (unhappyHeight_eq_zero_iff hb hr_unh).mpr hr_self⟩
  · have hh : 1 ≤ h := Nat.pos_of_ne_zero hh0
    set s := max n (b ^ ((b - 1) ^ e + 3)) + 1
    set N₀ := r * b ^ s
    have he0 : 0 < e := Nat.zero_lt_of_lt he
    have hN₀_unh : IsUnhappyNumber e b N₀ := isUnhappyNumber_mul_pow_base he0 hb hr_unh s
    have hN₀_cyc : happyLimitCycleSet e b N₀ = happyLimitCycleSet e b n :=
      (happyLimitCycleSet_mul_pow_base he0 hb s).trans hr_cyc
    have hN₀_notMem : N₀ ∉ happyLimitCycleSet e b N₀ := by
      rw [hN₀_cyc]
      rintro ⟨_, k, hk⟩
      have hbound : N₀ ≤ max n (b ^ ((b - 1) ^ e + 3)) := hk ▸ happyFn_iterate_le e hb n k
      have hs_lt : s < N₀ := by
        calc s < b ^ s := lt_pow_of_one_lt hb s
          _ = 1 * b ^ s := (one_mul _).symm
          _ ≤ r * b ^ s := Nat.mul_le_mul_right _ hr_unh.pos
      omega
    have hfn_r_mem : happyFn e b r ∈ happyLimitCycleSet e b (happyFn e b r) := by
      rw [happyLimitCycleSet_happyFn]
      exact happyFn_mem_happyLimitCycleSet hb hr_self
    have hfn_r_unh : IsUnhappyNumber e b (happyFn e b r) :=
      (isUnhappyNumber_happyFn_iff hb hr_unh.pos).mpr hr_unh
    have hN₀_ht1 : unhappyHeight e b N₀ = 1 := by
      rw [unhappyHeight_eq_succ hb hN₀_unh hN₀_notMem, happyFn_mul_pow_base he0 hb s,
        (unhappyHeight_eq_zero_iff hb hfn_r_unh).mpr hfn_r_mem]
    exact ⟨constructUnhappyOfHeight e b N₀ h,
      isUnhappyNumber_constructUnhappyOfHeight he hb hN₀_unh hh,
      (happyLimitCycleSet_constructUnhappyOfHeight he0 hb N₀ h).trans hN₀_cyc,
      unhappyHeight_constructUnhappyOfHeight he hb hN₀_unh hN₀_ht1 hh⟩

/-! ### Hexadecimal and base-$30$ examples -/

/-- For $N = 586$, base $b = 16$, and exponent $e = 2$, the greedy digit decomposition produces
`[15, 15, 11, 3, 2, 1, 1]`. -/
theorem greedyDigits_example_586 : greedyDigits 2 16 586 = [15, 15, 11, 3, 2, 1, 1] := by
  decide

/-- Ordering `[15, 15, 11, 3, 2, 1, 1]` from smallest to largest in hexadecimal yields
$(1123\mathrm{BFF})_{16} = 17972223$. -/
theorem greedyPreimage_example_586 : greedyPreimage 2 16 586 = 17972223 := by
  decide

/-- Evaluating $S_{2,16}$ on $(1123\mathrm{BFF})_{16} = 17972223$ recovers $586$. -/
theorem happyFn_example_17972223 : happyFn 2 16 17972223 = 586 := by
  rw [← greedyPreimage_example_586]
  exact happyFn_greedyPreimage (by omega) (by omega) 586

/-- Evaluating $S_{2,16}$ on $(5\mathrm{DEE})_{16} = 24046$ yields $586$. -/
theorem happyFn_example_24046 : happyFn 2 16 24046 = 586 := by
  decide

private lemma hex_three_squares_586 :
    ∀ i₀ : Fin 5, ∀ i₁ : Fin 5, ∀ i₂ : Fin 5,
      (i₀.val + 11) ^ 2 + (i₁.val + 11) ^ 2 + (i₂.val + 11) ^ 2 ≠ 586 ∧
      (i₀.val + 11) ^ 2 + (i₁.val + 11) ^ 2 + (i₂.val + 11) ^ 2 ≠ 585 ∧
      (i₀.val + 11) ^ 2 + (i₁.val + 11) ^ 2 + (i₂.val + 11) ^ 2 ≠ 582 ∧
      (i₀.val + 11) ^ 2 + (i₁.val + 11) ^ 2 + (i₂.val + 11) ^ 2 ≠ 577 ∧
      (i₀.val + 11) ^ 2 + (i₁.val + 11) ^ 2 + (i₂.val + 11) ^ 2 ≠ 570 ∧
      ((i₀.val + 11) ^ 2 + (i₁.val + 11) ^ 2 + (i₂.val + 11) ^ 2 = 561 →
        3566 ≤ (i₀.val + 11) + 16 * (i₁.val + 11) + 256 * (i₂.val + 11)) := by
  decide

private lemma hex_four_digits_ne_586 {d₀ d₁ d₂ d₃ : ℕ}
    (hd₀ : d₀ < 16) (hd₁ : d₁ < 16) (hd₂ : d₂ < 16) (hd₃ : d₃ < 6)
    (hlt : d₀ + 16 * (d₁ + 16 * (d₂ + 16 * d₃)) < 24046) :
    d₀ ^ 2 + (d₁ ^ 2 + (d₂ ^ 2 + d₃ ^ 2)) ≠ 586 := by
  intro heq
  have hd₀_sq : d₀ ^ 2 ≤ 225 := by nlinarith
  have hd₁_sq : d₁ ^ 2 ≤ 225 := by nlinarith
  have hd₂_sq : d₂ ^ 2 ≤ 225 := by nlinarith
  have hd₃_sq : d₃ ^ 2 ≤ 25 := by nlinarith
  have hd₀_ge : 11 ≤ d₀ := by nlinarith
  have hd₁_ge : 11 ≤ d₁ := by nlinarith
  have hd₂_ge : 11 ≤ d₂ := by nlinarith
  have hcheck := hex_three_squares_586
    ⟨d₀ - 11, by omega⟩ ⟨d₁ - 11, by omega⟩ ⟨d₂ - 11, by omega⟩
  simp only [Nat.sub_add_cancel hd₀_ge, Nat.sub_add_cancel hd₁_ge,
    Nat.sub_add_cancel hd₂_ge] at hcheck
  interval_cases d₃ <;> omega

/-- Minimality of $24046 = (5\mathrm{DEE})_{16}$: no positive integer $x < 24046$ satisfies
$S_{2,16}(x) = 586$. -/
theorem minimal_preimage_586 (x : ℕ) (hx0 : 0 < x) (hx : x < 24046) :
    happyFn 2 16 x ≠ 586 := by
  rcases lt_or_ge x 16 with hx16 | hx16
  · rw [happyFn_of_lt 2 hx0 hx16]
    intro heq
    nlinarith
  · have hx_decomp :
        x = x % 16 + 16 * ((x / 16) % 16 + 16 * ((x / 256) % 16 + 16 * (x / 4096))) := by
      omega
    have hfn :
        happyFn 2 16 x =
          (x % 16) ^ 2 + (((x / 16) % 16) ^ 2 + (((x / 256) % 16) ^ 2 + (x / 4096) ^ 2)) := by
      conv_lhs => rw [hx_decomp]
      rw [happyFn_add_mul (by omega) (by omega) (by omega),
        happyFn_add_mul (by omega) (by omega) (by omega),
        happyFn_add_mul (by omega) (by omega) (by omega),
        happyFn_of_lt_of_pos (by omega) (by omega)]
    rw [hfn]
    exact hex_four_digits_ne_586 (by omega) (by omega) (by omega) (by omega) (by omega)

/-- For $e = 2$, $b = 30$, and seed $N = 30$, the greedy height construction produces the sequence
$30, 965, 838259$ at heights $1, 2, 3$. -/
theorem constructHappyOfHeight_example_30 :
    constructHappyOfHeight 2 30 30 1 = 30 ∧
      constructHappyOfHeight 2 30 30 2 = 965 ∧
      constructHappyOfHeight 2 30 30 3 = 838259 := by
  decide

/-- Iterating $S_{2,30}$ on $838259$ yields $838259 \mapsto 965 \mapsto 30 \mapsto 1$. -/
theorem happyFn_example_838259 :
    happyFn 2 30 838259 = 965 ∧ happyFn 2 30 965 = 30 ∧ happyFn 2 30 30 = 1 := by
  decide

/-- The integer $838259$ is a $2$-power $30$-happy number of height $3$. -/
theorem isHappyNumber_838259_base30 :
    IsHappyNumber 2 30 838259 ∧ happyHeight 2 30 838259 = 3 := by
  rw [← constructHappyOfHeight_example_30.2.2]
  exact ⟨isHappyNumber_constructHappyOfHeight_base (by omega) (by omega) (by omega),
    happyHeight_constructHappyOfHeight_base (by omega) (by omega) (by omega)⟩

/-- In base $3$ (rather than base $30$), $838259$ reaches the fixed point $5$ under $S_{2,3}$ and
is therefore not $2$-power $3$-happy. -/
theorem not_isHappyNumber_838259_base3 : ¬ IsHappyNumber 2 3 838259 := by
  have h29 : IsUnhappyNumber 2 3 29 := by
    rw [← isUnhappyNumber_happyFn_iff (by omega) (by omega), show happyFn 2 3 29 = 5 by decide]
    exact isUnhappyNumber_two_three_five
  have h838259 : IsUnhappyNumber 2 3 838259 := by
    rw [← isUnhappyNumber_happyFn_iff (by omega) (by omega),
      show happyFn 2 3 838259 = 29 by decide]
    exact h29
  exact h838259.not_isHappyNumber

/-- The smaller integer $797 < 838259$ is also a $2$-power $30$-happy number of height $3$. -/
theorem isHappyNumber_797_base30 :
    IsHappyNumber 2 30 797 ∧ happyHeight 2 30 797 = 3 := by
  have hfn : happyFn 2 30 797 = 965 := by decide
  have h965_happy : IsHappyNumber 2 30 965 := by
    rw [← constructHappyOfHeight_example_30.2.1]
    exact isHappyNumber_constructHappyOfHeight_base (by omega) (by omega) (by omega)
  have h965_ht : happyHeight 2 30 965 = 2 := by
    rw [← constructHappyOfHeight_example_30.2.1]
    exact happyHeight_constructHappyOfHeight_base (by omega) (by omega) (by omega)
  have h797_happy : IsHappyNumber 2 30 797 := by
    rw [← isHappyNumber_happyFn_iff (by omega) (by omega), hfn]
    exact h965_happy
  refine ⟨h797_happy, ?_⟩
  rw [happyHeight_eq_succ (by omega) h797_happy (by omega), hfn, h965_ht]

end Papers.arxiv_2410_13990
