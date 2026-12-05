module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Andrews, "Strategies in a misère
   two-player tree search game", arXiv:2411.10502, https://arxiv.org/abs/2411.10502. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Rat.Cast.Order

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Recurrence Sequences and Exact Rational States for Path Tree Search

Kernel-reducible rational arithmetic, exact rational and real win-probability sequences `(p_n)`,
`(q_n)`, and weighted sums `(s_n)` for the exploitative strategy on path graphs, the third-order
linear recurrence `s_n = s_{n - 1} + (2 / (n - 2)) * s_{n - 3} + 2`, the two-parameter quadratic
solution family, and exact rational state evaluations up to `n = 45`.

## Main declarations

- `pairGcd`, `qVal`, `qNorm`, `qAdd`, `qMul`, `qDivNat`, `pairEq`, `pairLt`: kernel-reducible
  reduced rational arithmetic on `ℤ × ℕ`.
- `pathPairStep`, `pathPairLoop`, `pathFirstRat`, `pathSecondRat`, `pathWeightedSumRat`,
  `pathFirstSeq`, `pathSecondSeq`, `pathWeightedSum`: exact rational and real sequences
  `(p_n)`, `(q_n)`, and `s_n = ∑ i ≤ n, i * p_i`.
- `pathWeightedSumRat_rec`, `pathWeightedSum_rec`: recurrence for `s_n` (`n ≥ 3`).
- `quadraticSolution_rec`: verification that `a^* n^2 + (7a^* - 2) n + (6a^* - 2)` satisfies
  the weighted-sum recurrence for all `n ≠ 2`.

## Source correspondence

Formalizes the sequence definitions, Proposition 3.1 recurrence, Proposition 3.2 quadratic
solution family, and base-case evaluations of Ben Andrews, *Strategies in a misère two-player tree
search game* (`arXiv:2411.10502`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_10502

open Filter Finset

/-! ### 1. Kernel-reducible integer-pair arithmetic -/

/-- Bounded Euclidean common divisor (`> 0` whenever `b > 0`). -/
protected def pairGcd : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | fuel + 1, a, b =>
    let r := a % b
    if r = 0 then b else Papers.arxiv_2411_10502.pairGcd fuel b r

/-- Rational value `(n : ℚ) / (d : ℚ)` of an integer-denominator pair. -/
protected def qVal (x : ℤ × ℕ) : ℚ := (x.1 : ℚ) / (x.2 : ℚ)

/-- Definitional formula for `qVal`. -/
protected theorem qVal_def (x : ℤ × ℕ) :
    Papers.arxiv_2411_10502.qVal x = (x.1 : ℚ) / (x.2 : ℚ) := rfl

/-- GCD-reduced integer-denominator pair `(n, d)`. -/
protected def qNorm (n : ℤ) (d : ℕ) : ℤ × ℕ :=
  let g : ℕ := Papers.arxiv_2411_10502.pairGcd 128 (Int.natAbs n) d
  if g ≤ 1 then (n, d) else (n / (g : ℤ), d / g)

/-- Sum of two integer-denominator pairs. -/
protected def qAdd (x y : ℤ × ℕ) : ℤ × ℕ :=
  Papers.arxiv_2411_10502.qNorm (x.1 * (y.2 : ℤ) + y.1 * (x.2 : ℤ)) (x.2 * y.2)

/-- Product of two integer-denominator pairs. -/
protected def qMul (x y : ℤ × ℕ) : ℤ × ℕ :=
  Papers.arxiv_2411_10502.qNorm (x.1 * y.1) (x.2 * y.2)

/-- Division of an integer-denominator pair by a natural number `m`. -/
protected def qDivNat (x : ℤ × ℕ) (m : ℕ) : ℤ × ℕ :=
  Papers.arxiv_2411_10502.qNorm x.1 (x.2 * m)

/-- Decidable equality test on nonzero-denominator integer pairs. -/
def pairEq (x y : ℤ × ℕ) : Bool := decide (x.1 * (y.2 : ℤ) = y.1 * (x.2 : ℤ))

/-- Decidable strict order test on nonzero-denominator integer pairs. -/
def pairLt (x y : ℤ × ℕ) : Bool := decide (x.1 * (y.2 : ℤ) < y.1 * (x.2 : ℤ))

private lemma pairGcd_spec (fuel a b : ℕ) (hb : 0 < b) :
    let g := Papers.arxiv_2411_10502.pairGcd fuel a b; 0 < g ∧ g ∣ a ∧ g ∣ b := by
  induction fuel generalizing a b with
  | zero => exact ⟨one_pos, one_dvd a, one_dvd b⟩
  | succ fuel ih =>
    dsimp [Papers.arxiv_2411_10502.pairGcd]
    split_ifs with hr
    · exact ⟨hb, Nat.dvd_of_mod_eq_zero hr, dvd_rfl⟩
    · obtain ⟨hpos, h1, h2⟩ := ih b (a % b) (Nat.pos_of_ne_zero hr)
      refine ⟨hpos, ?_, h1⟩
      suffices hdvd : Papers.arxiv_2411_10502.pairGcd fuel b (a % b) ∣ b * (a / b) + a % b by
        rwa [Nat.div_add_mod] at hdvd
      exact Nat.dvd_add (Nat.mul_comm b (a / b) ▸ dvd_mul_of_dvd_right h1 (a / b)) h2

/-- `qNorm n d` has nonzero denominator whenever `d ≠ 0`. -/
lemma qNorm_den_ne_zero {n : ℤ} {d : ℕ} (hd : d ≠ 0) :
    (Papers.arxiv_2411_10502.qNorm n d).2 ≠ 0 := by
  dsimp [Papers.arxiv_2411_10502.qNorm]
  split_ifs with hg
  · exact hd
  · obtain ⟨hg_pos, _, k, hk⟩ := pairGcd_spec 128 (Int.natAbs n) d (Nat.pos_of_ne_zero hd)
    have hk0 : k ≠ 0 := by rintro rfl; rw [mul_zero] at hk; exact hd hk
    have hne : Papers.arxiv_2411_10502.pairGcd 128 (Int.natAbs n) d * k /
        Papers.arxiv_2411_10502.pairGcd 128 (Int.natAbs n) d ≠ 0 := by
      rw [Nat.mul_div_cancel_left k hg_pos]
      exact hk0
    change d / Papers.arxiv_2411_10502.pairGcd 128 (Int.natAbs n) d ≠ 0
    rwa [← hk] at hne

private lemma qAdd_den_ne_zero {x y : ℤ × ℕ} (hx : x.2 ≠ 0) (hy : y.2 ≠ 0) :
    (Papers.arxiv_2411_10502.qAdd x y).2 ≠ 0 :=
  qNorm_den_ne_zero (Nat.mul_ne_zero hx hy)

private lemma qMul_den_ne_zero {x y : ℤ × ℕ} (hx : x.2 ≠ 0) (hy : y.2 ≠ 0) :
    (Papers.arxiv_2411_10502.qMul x y).2 ≠ 0 :=
  qNorm_den_ne_zero (Nat.mul_ne_zero hx hy)

private lemma qVal_qNorm {n : ℤ} {d : ℕ} (hd : d ≠ 0) :
    Papers.arxiv_2411_10502.qVal (Papers.arxiv_2411_10502.qNorm n d) = (n : ℚ) / (d : ℚ) := by
  dsimp [Papers.arxiv_2411_10502.qNorm, Papers.arxiv_2411_10502.qVal]
  split_ifs with hg
  · rfl
  · obtain ⟨hg_pos, hgn, hgd⟩ := pairGcd_spec 128 (Int.natAbs n) d (Nat.pos_of_ne_zero hd)
    set g : ℕ := Papers.arxiv_2411_10502.pairGcd 128 (Int.natAbs n) d
    have hg_ne : (g : ℚ) ≠ 0 := by exact_mod_cast hg_pos.ne'
    have hd_ne : (d : ℚ) ≠ 0 := by exact_mod_cast hd
    have hgnQ : ((n / (g : ℤ) : ℤ) : ℚ) * (g : ℚ) = (n : ℚ) := by
      exact_mod_cast Int.ediv_mul_cancel (Int.ofNat_dvd_left.mpr hgn)
    have hgdQ : ((d / g : ℕ) : ℚ) * (g : ℚ) = (d : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hgd
    have hden_ne : ((d / g : ℕ) : ℚ) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hgdQ; exact hd_ne hgdQ.symm
    rw [div_eq_div_iff hden_ne hd_ne]
    calc ((n / (g : ℤ) : ℤ) : ℚ) * (d : ℚ)
        = ((n / (g : ℤ) : ℤ) : ℚ) * (((d / g : ℕ) : ℚ) * (g : ℚ)) := by rw [hgdQ]
      _ = (((n / (g : ℤ) : ℤ) : ℚ) * (g : ℚ)) * ((d / g : ℕ) : ℚ) := by ring
      _ = (n : ℚ) * ((d / g : ℕ) : ℚ) := by rw [hgnQ]

/-- Rational value of `qAdd x y`. -/
lemma qVal_qAdd {x y : ℤ × ℕ} (hx : x.2 ≠ 0) (hy : y.2 ≠ 0) :
    Papers.arxiv_2411_10502.qVal (Papers.arxiv_2411_10502.qAdd x y) =
      Papers.arxiv_2411_10502.qVal x + Papers.arxiv_2411_10502.qVal y := by
  rw [Papers.arxiv_2411_10502.qAdd, qVal_qNorm (Nat.mul_ne_zero hx hy)]
  have : (x.2 : ℚ) ≠ 0 := by exact_mod_cast hx
  have : (y.2 : ℚ) ≠ 0 := by exact_mod_cast hy
  simp only [Papers.arxiv_2411_10502.qVal]
  push_cast
  field_simp

/-- Rational value of `qMul x y`. -/
lemma qVal_qMul {x y : ℤ × ℕ} (hx : x.2 ≠ 0) (hy : y.2 ≠ 0) :
    Papers.arxiv_2411_10502.qVal (Papers.arxiv_2411_10502.qMul x y) =
      Papers.arxiv_2411_10502.qVal x * Papers.arxiv_2411_10502.qVal y := by
  rw [Papers.arxiv_2411_10502.qMul, qVal_qNorm (Nat.mul_ne_zero hx hy)]
  have : (x.2 : ℚ) ≠ 0 := by exact_mod_cast hx
  have : (y.2 : ℚ) ≠ 0 := by exact_mod_cast hy
  simp only [Papers.arxiv_2411_10502.qVal]
  push_cast
  field_simp

/-- Rational value of `qDivNat x m`. -/
lemma qVal_qDivNat {x : ℤ × ℕ} {m : ℕ} (hx : x.2 ≠ 0) (hm : m ≠ 0) :
    Papers.arxiv_2411_10502.qVal (Papers.arxiv_2411_10502.qDivNat x m) =
      Papers.arxiv_2411_10502.qVal x / (m : ℚ) := by
  rw [Papers.arxiv_2411_10502.qDivNat, qVal_qNorm (Nat.mul_ne_zero hx hm)]
  have : (x.2 : ℚ) ≠ 0 := by exact_mod_cast hx
  have : (m : ℚ) ≠ 0 := by exact_mod_cast hm
  simp only [Papers.arxiv_2411_10502.qVal]
  push_cast
  field_simp

/-- Equivalence between `pairEq x y = true` and `qVal x = qVal y`. -/
lemma pairEq_iff {x y : ℤ × ℕ} (hx : x.2 ≠ 0) (hy : y.2 ≠ 0) :
    pairEq x y = true ↔ Papers.arxiv_2411_10502.qVal x = Papers.arxiv_2411_10502.qVal y := by
  rw [pairEq, decide_eq_true_eq, Papers.arxiv_2411_10502.qVal, Papers.arxiv_2411_10502.qVal,
    div_eq_div_iff (by exact_mod_cast hx) (by exact_mod_cast hy)]
  exact_mod_cast Iff.rfl

/-- Equivalence between `pairLt x y = true` and `qVal x < qVal y`. -/
lemma pairLt_iff {x y : ℤ × ℕ} (hx : x.2 ≠ 0) (hy : y.2 ≠ 0) :
    pairLt x y = true ↔ Papers.arxiv_2411_10502.qVal x < Papers.arxiv_2411_10502.qVal y := by
  rw [pairLt, decide_eq_true_eq, Papers.arxiv_2411_10502.qVal, Papers.arxiv_2411_10502.qVal,
    div_lt_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hx)
      (by exact_mod_cast Nat.pos_of_ne_zero hy)]
  exact_mod_cast Iff.rfl

/-! ### 2. Exact rational and real path win-probability sequences -/

/-- Single step advancing `(p_n, q_n, q_{n-1}, s_n)`. -/
protected def pathPairStep (n : ℕ) (st : (ℤ × ℕ) × (ℤ × ℕ) × (ℤ × ℕ) × (ℤ × ℕ)) :
    (ℤ × ℕ) × (ℤ × ℕ) × (ℤ × ℕ) × (ℤ × ℕ) :=
  let m : ℕ := n + 1
  let p : ℤ × ℕ :=
    if m < 2 then (0, 1)
    else Papers.arxiv_2411_10502.qAdd (1, m)
      (Papers.arxiv_2411_10502.qMul ((m - 2 : ℤ), m) st.2.2.1)
  let q : ℤ × ℕ :=
    Papers.arxiv_2411_10502.qDivNat
      (Papers.arxiv_2411_10502.qAdd (1, 1) (Papers.arxiv_2411_10502.qMul (2, m) st.2.2.2)) m
  (p, q, st.2.1, Papers.arxiv_2411_10502.qAdd st.2.2.2 (Papers.arxiv_2411_10502.qMul (m, 1) p))

/-- Tail-recursive integer-pair state loop advancing `(p_n, q_n, q_{n-1}, s_n)`. -/
def pathPairLoop :
    ℕ → ℕ → (ℤ × ℕ) × (ℤ × ℕ) × (ℤ × ℕ) × (ℤ × ℕ) →
      (ℤ × ℕ) × (ℤ × ℕ) × (ℤ × ℕ) × (ℤ × ℕ)
  | 0, _, st => st
  | k + 1, n, st => pathPairLoop k (n + 1) (Papers.arxiv_2411_10502.pathPairStep n st)

/-- Base case `k = 0` for `pathPairLoop`. -/
@[simp] theorem pathPairLoop_zero (n : ℕ)
    (st : (ℤ × ℕ) × (ℤ × ℕ) × (ℤ × ℕ) × (ℤ × ℕ)) :
    pathPairLoop 0 n st = st := rfl

private lemma pathPairLoop_succ (k n : ℕ) (st : (ℤ × ℕ) × (ℤ × ℕ) × (ℤ × ℕ) × (ℤ × ℕ)) :
    pathPairLoop (k + 1) n st =
      Papers.arxiv_2411_10502.pathPairStep (n + k) (pathPairLoop k n st) := by
  induction k generalizing n st with
  | zero => rfl
  | succ k ih =>
    rw [pathPairLoop, ih (n + 1) (Papers.arxiv_2411_10502.pathPairStep n st)]
    simp only [Nat.add_assoc, Nat.add_comm 1 k]
    rfl

/-- Additive composition law for `pathPairLoop`. -/
lemma pathPairLoop_add (a b n : ℕ) (st : (ℤ × ℕ) × (ℤ × ℕ) × (ℤ × ℕ) × (ℤ × ℕ)) :
    pathPairLoop (a + b) n st = pathPairLoop b (n + a) (pathPairLoop a n st) := by
  induction a generalizing n st with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_add, pathPairLoop, pathPairLoop, ih]
    simp only [Nat.add_assoc, Nat.add_comm 1 a]

/-- Nonzero-denominator invariant for `pathPairLoop`. -/
lemma pathPairLoop_den_ne_zero (n : ℕ) :
    (pathPairLoop n 0 ((0, 1), (0, 1), (0, 1), (0, 1))).1.2 ≠ 0 ∧
      (pathPairLoop n 0 ((0, 1), (0, 1), (0, 1), (0, 1))).2.1.2 ≠ 0 ∧
      (pathPairLoop n 0 ((0, 1), (0, 1), (0, 1), (0, 1))).2.2.1.2 ≠ 0 ∧
      (pathPairLoop n 0 ((0, 1), (0, 1), (0, 1), (0, 1))).2.2.2.2 ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pathPairLoop_succ, Nat.zero_add]
    rcases ih with ⟨_, hq0, hqp0, hs0⟩
    dsimp [Papers.arxiv_2411_10502.pathPairStep]
    have hm0 : n + 1 ≠ 0 := by omega
    have hp1 : (if n + 1 < 2 then (0, 1)
        else Papers.arxiv_2411_10502.qAdd (1, n + 1)
          (Papers.arxiv_2411_10502.qMul ((↑(n + 1) - 2 : ℤ), n + 1)
            (pathPairLoop n 0 ((0, 1), (0, 1), (0, 1), (0, 1))).2.2.1)).2 ≠ 0 := by
      split_ifs
      · exact one_ne_zero
      · exact qAdd_den_ne_zero hm0 (qMul_den_ne_zero hm0 hqp0)
    exact ⟨hp1, qNorm_den_ne_zero (Nat.mul_ne_zero (qAdd_den_ne_zero one_ne_zero
      (qMul_den_ne_zero hm0 hs0)) hm0), hq0,
      qAdd_den_ne_zero hs0 (qMul_den_ne_zero one_ne_zero hp1)⟩

/-- Exact rational win probability `p_n` when the exploitative player starts on an `n`-vertex
path and guesses `2` or `n - 1`. -/
def pathFirstRat (n : ℕ) : ℚ :=
  Papers.arxiv_2411_10502.qVal (pathPairLoop n 0 ((0, 1), (0, 1), (0, 1), (0, 1))).1

/-- Exact rational win probability `q_n` when the random player starts on an `n`-vertex path
against the exploitative strategy. -/
def pathSecondRat (n : ℕ) : ℚ :=
  Papers.arxiv_2411_10502.qVal (pathPairLoop n 0 ((0, 1), (0, 1), (0, 1), (0, 1))).2.1

/-- Definitional formula for `pathSecondRat`. -/
theorem pathSecondRat_def (n : ℕ) :
    pathSecondRat n =
      Papers.arxiv_2411_10502.qVal (pathPairLoop n 0 ((0, 1), (0, 1), (0, 1), (0, 1))).2.1 := rfl

/-- Exact rational weighted sum `s_n = ∑ i ≤ n, i * p_i`. -/
def pathWeightedSumRat (n : ℕ) : ℚ :=
  ∑ i ∈ Finset.range (n + 1), (i : ℚ) * pathFirstRat i

/-- Definitional formula for `pathWeightedSumRat`. -/
lemma pathWeightedSumRat_def (n : ℕ) :
    pathWeightedSumRat n = ∑ i ∈ Finset.range (n + 1), (i : ℚ) * pathFirstRat i := rfl

/-- Step recurrence `s_{n+1} = s_n + (n + 1) * p_{n+1}` for `pathWeightedSumRat`. -/
lemma pathWeightedSumRat_succ (n : ℕ) :
    pathWeightedSumRat (n + 1) =
      pathWeightedSumRat n + ((n + 1 : ℕ) : ℚ) * pathFirstRat (n + 1) := by
  simp [pathWeightedSumRat_def, Finset.sum_range_succ]

/-- Loop invariant relating `pathPairLoop` coordinates to `pathWeightedSumRat` and
`pathSecondRat`. -/
lemma pathPairLoop_inv (n : ℕ) :
    Papers.arxiv_2411_10502.qVal
        (pathPairLoop n 0 ((0, 1), (0, 1), (0, 1), (0, 1))).2.2.2 = pathWeightedSumRat n ∧
      (1 ≤ n →
        Papers.arxiv_2411_10502.qVal
          (pathPairLoop n 0 ((0, 1), (0, 1), (0, 1), (0, 1))).2.2.1 =
          pathSecondRat (n - 1)) := by
  induction n with
  | zero =>
    simp [pathPairLoop, Papers.arxiv_2411_10502.qVal, pathWeightedSumRat_def, pathFirstRat]
  | succ n ih =>
    have hden := pathPairLoop_den_ne_zero n
    have hp_den : (Papers.arxiv_2411_10502.pathPairStep n
        (pathPairLoop n 0 ((0, 1), (0, 1), (0, 1), (0, 1)))).1.2 ≠ 0 := by
      have h1 := (pathPairLoop_den_ne_zero (n + 1)).1
      rwa [pathPairLoop_succ, Nat.zero_add] at h1
    have hp_eq : Papers.arxiv_2411_10502.qVal (Papers.arxiv_2411_10502.pathPairStep n
        (pathPairLoop n 0 ((0, 1), (0, 1), (0, 1), (0, 1)))).1 = pathFirstRat (n + 1) := by
      rw [pathFirstRat, pathPairLoop_succ, Nat.zero_add]
    rw [pathPairLoop_succ, Nat.zero_add]
    refine ⟨?_, fun _ ↦ rfl⟩
    dsimp [Papers.arxiv_2411_10502.pathPairStep] at hp_den hp_eq ⊢
    rw [qVal_qAdd hden.2.2.2 (qMul_den_ne_zero one_ne_zero hp_den),
      qVal_qMul one_ne_zero hp_den, hp_eq, ih.1, pathWeightedSumRat_succ]
    simp only [Papers.arxiv_2411_10502.qVal, Int.cast_add, Int.cast_natCast, Int.cast_one]
    push_cast
    ring

@[simp] theorem pathFirstRat_zero : pathFirstRat 0 = 0 := by
  simp [pathFirstRat, pathPairLoop, Papers.arxiv_2411_10502.qVal]

@[simp] theorem pathFirstRat_one : pathFirstRat 1 = 0 := by
  simp [pathFirstRat, pathPairLoop, Papers.arxiv_2411_10502.pathPairStep,
    Papers.arxiv_2411_10502.qVal]

/-- Rational recurrence `p_n = 1 / n + ((n - 2) / n) * q_{n-2}` for `n ≥ 2`. -/
theorem pathFirstRat_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    pathFirstRat n = 1 / (n : ℚ) + ((n - 2 : ℕ) : ℚ) / (n : ℚ) * pathSecondRat (n - 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  have hk0 : k + 1 ≠ 0 := by omega
  have hnot : ¬ (k + 1 < 2) := by omega
  have hden := pathPairLoop_den_ne_zero k
  rw [pathFirstRat, pathPairLoop_succ, Nat.zero_add]
  dsimp [Papers.arxiv_2411_10502.pathPairStep]
  split_ifs
  rw [qVal_qAdd hk0 (qMul_den_ne_zero hk0 hden.2.2.1),
    qVal_qMul hk0 hden.2.2.1, (pathPairLoop_inv k).2 (by omega),
    show (k + 1 - 2 : ℕ) = k - 1 by omega]
  simp only [Papers.arxiv_2411_10502.qVal, Int.cast_one, Int.cast_sub]
  rw [Nat.cast_sub (by omega : 1 ≤ k)]
  push_cast
  ring

@[simp] theorem pathSecondRat_zero : pathSecondRat 0 = 0 := by
  simp [pathSecondRat, pathPairLoop, Papers.arxiv_2411_10502.qVal]

/-- Rational recurrence `q_n = (1 / n) * (1 + (2 / n) * s_{n-1})` for `n ≥ 1`. -/
theorem pathSecondRat_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    pathSecondRat n = (1 / (n : ℚ)) * (1 + (2 / (n : ℚ)) * pathWeightedSumRat (n - 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  have hk0 : k + 1 ≠ 0 := by omega
  have hden := pathPairLoop_den_ne_zero k
  rw [pathSecondRat, pathPairLoop_succ, Nat.zero_add]
  dsimp [Papers.arxiv_2411_10502.pathPairStep]
  rw [qVal_qDivNat (qAdd_den_ne_zero one_ne_zero (qMul_den_ne_zero hk0 hden.2.2.2)) hk0,
    qVal_qAdd one_ne_zero (qMul_den_ne_zero hk0 hden.2.2.2),
    qVal_qMul hk0 hden.2.2.2, (pathPairLoop_inv k).1]
  simp only [Papers.arxiv_2411_10502.qVal, Int.cast_one, Int.cast_ofNat]
  push_cast
  ring

/-- Real win probability `p_n` when the exploitative player starts on an `n`-vertex path. -/
def pathFirstSeq (n : ℕ) : ℝ := (pathFirstRat n : ℝ)
/-- Real win probability `q_n` when the random player starts on an `n`-vertex path. -/
def pathSecondSeq (n : ℕ) : ℝ := (pathSecondRat n : ℝ)
/-- Real weighted sum `s_n = ∑ i ≤ n, i * p_i`. -/
def pathWeightedSum (n : ℕ) : ℝ := (pathWeightedSumRat n : ℝ)

lemma pathFirstSeq_def (n : ℕ) : pathFirstSeq n = (pathFirstRat n : ℝ) := rfl
lemma pathSecondSeq_def (n : ℕ) : pathSecondSeq n = (pathSecondRat n : ℝ) := rfl
lemma pathWeightedSum_def (n : ℕ) : pathWeightedSum n = (pathWeightedSumRat n : ℝ) := rfl

@[simp] theorem pathFirstSeq_zero : pathFirstSeq 0 = 0 := by simp [pathFirstSeq_def]
@[simp] theorem pathFirstSeq_one : pathFirstSeq 1 = 0 := by simp [pathFirstSeq_def]

/-- Real recurrence `p_n = 1 / n + ((n - 2) / n) * q_{n-2}` for `n ≥ 2`. -/
theorem pathFirstSeq_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    pathFirstSeq n = 1 / (n : ℝ) + ((n - 2 : ℕ) : ℝ) / (n : ℝ) * pathSecondSeq (n - 2) := by
  have h := congrArg ((↑) : ℚ → ℝ) (pathFirstRat_of_two_le hn)
  push_cast at h
  exact h

@[simp] theorem pathSecondSeq_zero : pathSecondSeq 0 = 0 := by simp [pathSecondSeq_def]

/-- Real recurrence `q_n = (1 / n) * (1 + (2 / n) * s_{n-1})` for `n ≥ 1`. -/
theorem pathSecondSeq_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    pathSecondSeq n = (1 / (n : ℝ)) * (1 + (2 / (n : ℝ)) * pathWeightedSum (n - 1)) := by
  have h := congrArg ((↑) : ℚ → ℝ) (pathSecondRat_of_one_le hn)
  push_cast at h
  exact h

/-- Summation formula `s_n = ∑ i ∈ range (n + 1), i * p_i`. -/
theorem pathWeightedSum_eq_sum (n : ℕ) :
    pathWeightedSum n = ∑ i ∈ Finset.range (n + 1), (i : ℝ) * pathFirstSeq i := by
  simp only [pathWeightedSum_def, pathFirstSeq_def, pathWeightedSumRat_def]
  push_cast
  rfl

/-- Step recurrence `s_{n+1} = s_n + (n + 1) * p_{n+1}` for `pathWeightedSum`. -/
theorem pathWeightedSum_succ (n : ℕ) :
    pathWeightedSum (n + 1) = pathWeightedSum n + ((n + 1 : ℕ) : ℝ) * pathFirstSeq (n + 1) := by
  simp only [pathWeightedSum_def, pathFirstSeq_def]
  exact_mod_cast pathWeightedSumRat_succ n

private lemma pathRat_bounds (n : ℕ) :
    0 ≤ pathFirstRat n ∧ pathFirstRat n ≤ 1 ∧ (2 ≤ n → pathFirstRat n < 1) ∧
      0 ≤ pathSecondRat n ∧ pathSecondRat n ≤ 1 ∧ (2 ≤ n → pathSecondRat n < 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n
    · norm_num
    · have hq1 : pathSecondRat 1 = 1 := by
        rw [pathSecondRat_of_one_le le_rfl, pathWeightedSumRat_def]
        norm_num
      norm_num [hq1]
    · set m : ℕ := n + 2
      have hm2 : 2 ≤ m := by omega
      have hqm2 := ih (m - 2) (by omega)
      have hp_eq := pathFirstRat_of_two_le hm2
      have hp_nn : 0 ≤ pathFirstRat m := by rw [hp_eq]; have := hqm2.2.2.2.1; positivity
      have hp_lt : pathFirstRat m < 1 := by
        rw [hp_eq]
        have h1 : ((m - 2 : ℕ) : ℚ) / (m : ℚ) * pathSecondRat (m - 2) ≤
            ((m - 2 : ℕ) : ℚ) / (m : ℚ) * 1 :=
          mul_le_mul_of_nonneg_left hqm2.2.2.2.2.1 (by positivity)
        have hm_pos : (0 : ℚ) < m := by exact_mod_cast (by omega : 0 < m)
        have hcastm : ((m - 2 : ℕ) : ℚ) = (m : ℚ) - 2 := by
          rw [Nat.cast_sub hm2]; norm_num
        rw [hcastm] at h1 ⊢
        have h2 : 1 / (m : ℚ) + ((m : ℚ) - 2) / (m : ℚ) * 1 = 1 - 1 / (m : ℚ) := by
          field_simp; ring
        have hpos_inv : (0 : ℚ) < 1 / (m : ℚ) := by positivity
        linarith
      have hsum_nn : 0 ≤ pathWeightedSumRat (m - 1) := by
        rw [pathWeightedSumRat_def]
        exact Finset.sum_nonneg fun i hi ↦
          mul_nonneg (Nat.cast_nonneg i) (ih i (Finset.mem_range.mp hi)).1
      have hsum_bound : ∀ k ≤ m, 2 * ∑ i ∈ Finset.range k, (i : ℚ) * pathFirstRat i ≤
            (k : ℚ) * ((k : ℚ) - 1) - (if 2 ≤ k then 2 else 0) := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [Finset.sum_range_succ, mul_add]
          have ih' := ihk (by omega)
          rcases lt_or_ge k 2 with hlt | hge
          · (obtain rfl | rfl : k = 0 ∨ k = 1 := by omega) <;> norm_num
          · have hk_le : (k : ℚ) * pathFirstRat k ≤ (k : ℚ) :=
              mul_le_of_le_one_right (Nat.cast_nonneg k) (ih k (by omega)).2.1
            have h2le : 2 ≤ k + 1 := by omega
            simp only [hge, ↓reduceIte, h2le] at ih' ⊢
            push_cast
            linarith
      have hsum_lt : 2 * pathWeightedSumRat (m - 1) < (m : ℚ) * ((m : ℚ) - 1) := by
        rw [pathWeightedSumRat_def, show m - 1 + 1 = m by omega]
        have hb := hsum_bound m le_rfl
        simp only [hm2, ↓reduceIte] at hb
        linarith
      have hq_eq := pathSecondRat_of_one_le (by omega : 1 ≤ m)
      have hq_nn : 0 ≤ pathSecondRat m := by rw [hq_eq]; positivity
      have hq_lt : pathSecondRat m < 1 := by
        rw [hq_eq]
        have hm_pos : (0 : ℚ) < m := by exact_mod_cast (by omega : 0 < m)
        rw [div_mul_eq_mul_div, one_mul, div_lt_one hm_pos]
        have hmul : (2 / (m : ℚ)) * pathWeightedSumRat (m - 1) < (m : ℚ) - 1 := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ hm_pos]
          linarith
        linarith
      exact ⟨hp_nn, hp_lt.le, fun _ ↦ hp_lt, hq_nn, hq_lt.le, fun _ ↦ hq_lt⟩

/-- Every term `pathFirstSeq n` is nonnegative. -/
theorem pathFirstSeq_nonneg (n : ℕ) : 0 ≤ pathFirstSeq n := by
  rw [pathFirstSeq_def]; exact_mod_cast (pathRat_bounds n).1

/-- Every term `pathFirstSeq n` is at most `1`. -/
theorem pathFirstSeq_le_one (n : ℕ) : pathFirstSeq n ≤ 1 := by
  rw [pathFirstSeq_def]; exact_mod_cast (pathRat_bounds n).2.1

/-- For `n ≥ 2`, `pathFirstSeq n < 1`. -/
theorem pathFirstSeq_lt_one {n : ℕ} (hn : 2 ≤ n) : pathFirstSeq n < 1 := by
  rw [pathFirstSeq_def]; exact_mod_cast (pathRat_bounds n).2.2.1 hn

/-- Every term `pathSecondSeq n` is nonnegative. -/
theorem pathSecondSeq_nonneg (n : ℕ) : 0 ≤ pathSecondSeq n := by
  rw [pathSecondSeq_def]; exact_mod_cast (pathRat_bounds n).2.2.2.1

/-- Every term `pathSecondSeq n` is at most `1`. -/
theorem pathSecondSeq_le_one (n : ℕ) : pathSecondSeq n ≤ 1 := by
  rw [pathSecondSeq_def]; exact_mod_cast (pathRat_bounds n).2.2.2.2.1

/-- For `n ≥ 2`, `pathSecondSeq n < 1`. -/
theorem pathSecondSeq_lt_one {n : ℕ} (hn : 2 ≤ n) : pathSecondSeq n < 1 := by
  rw [pathSecondSeq_def]; exact_mod_cast (pathRat_bounds n).2.2.2.2.2 hn

/-- Rational third-order linear recurrence for the weighted sum `s_n`. -/
theorem pathWeightedSumRat_rec {n : ℕ} (hn : 3 ≤ n) :
    pathWeightedSumRat n =
      pathWeightedSumRat (n - 1) + (2 / ((n : ℚ) - 2)) * pathWeightedSumRat (n - 3) + 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  have hk2 : 2 ≤ k + 1 := by omega
  rw [pathWeightedSumRat_succ, show k + 1 - 1 = k by omega, pathFirstRat_of_two_le hk2,
    pathSecondRat_of_one_le (by omega : 1 ≤ k + 1 - 2), show k + 1 - 2 - 1 = k + 1 - 3 by omega]
  have hn0 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : k + 1 ≠ 0)
  have hnm2 : ((k + 1 - 2 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : k + 1 - 2 ≠ 0)
  have hcast : ((k + 1 - 2 : ℕ) : ℚ) = ((k + 1 : ℕ) : ℚ) - 2 := by
    rw [Nat.cast_sub hk2]; norm_num
  rw [hcast] at hnm2 ⊢
  field_simp
  ring

/-- Real third-order linear recurrence for the weighted sum `s_n`. -/
theorem pathWeightedSum_rec {n : ℕ} (hn : 3 ≤ n) :
    pathWeightedSum n =
      pathWeightedSum (n - 1) + (2 / ((n : ℝ) - 2)) * pathWeightedSum (n - 3) + 2 := by
  simp only [pathWeightedSum_def]
  have hqr : (pathWeightedSumRat n : ℝ) =
      ((pathWeightedSumRat (n - 1) +
        (2 / ((n : ℚ) - 2)) * pathWeightedSumRat (n - 3) + 2 : ℚ) : ℝ) := by
    exact_mod_cast pathWeightedSumRat_rec hn
  push_cast at hqr
  exact hqr

/-- Every quadratic function `S(n) = a^* n^2 + (7a^* - 2) n + (6a^* - 2)` satisfies the weighted
sum recurrence for `n ≠ 2`. -/
theorem quadraticSolution_rec (aStar n : ℝ) (hn : n ≠ 2) :
    let S : ℝ → ℝ := fun x ↦ aStar * x ^ 2 + (7 * aStar - 2) * x + (6 * aStar - 2)
    S n = S (n - 1) + (2 / (n - 2)) * S (n - 3) + 2 := by
  intro S
  have hne : n - 2 ≠ 0 := sub_ne_zero.mpr hn
  dsimp [S]
  field_simp
  ring

/-! ### 3. Precomputed exact rational states up to `n = 45` -/

/-- Exact evaluation of `pathFirstSeq` from `pairEq` on `pathPairLoop`. -/
lemma pathFirstSeq_of_pairEq (n : ℕ) (a : ℤ) (b : ℕ) (hb : b ≠ 0)
    (h : pairEq (pathPairLoop n 0 ((0, 1), (0, 1), (0, 1), (0, 1))).1 (a, b) = true) :
    pathFirstSeq n = (a : ℝ) / (b : ℝ) := by
  have hq := (pairEq_iff (pathPairLoop_den_ne_zero n).1 hb).mp h
  rw [pathFirstSeq_def, pathFirstRat, hq, Papers.arxiv_2411_10502.qVal]
  push_cast
  rfl

/-- Exact evaluation of `pathSecondSeq` from `pairEq` on `pathPairLoop`. -/
lemma pathSecondSeq_of_pairEq (n : ℕ) (a : ℤ) (b : ℕ) (hb : b ≠ 0)
    (h : pairEq (pathPairLoop n 0 ((0, 1), (0, 1), (0, 1), (0, 1))).2.1 (a, b) = true) :
    pathSecondSeq n = (a : ℝ) / (b : ℝ) := by
  have hq := (pairEq_iff (pathPairLoop_den_ne_zero n).2.1 hb).mp h
  rw [pathSecondSeq_def, pathSecondRat, hq, Papers.arxiv_2411_10502.qVal]
  push_cast
  rfl

/-- Exact evaluation of `pathWeightedSum` from `pairEq` on `pathPairLoop`. -/
lemma pathWeightedSum_of_pairEq (n : ℕ) (a : ℤ) (b : ℕ) (hb : b ≠ 0)
    (h : pairEq (pathPairLoop n 0 ((0, 1), (0, 1), (0, 1), (0, 1))).2.2.2 (a, b) = true) :
    pathWeightedSum n = (a : ℝ) / (b : ℝ) := by
  have hq := (pairEq_iff (pathPairLoop_den_ne_zero n).2.2.2 hb).mp h
  rw [pathWeightedSum_def, ← (pathPairLoop_inv n).1, hq, Papers.arxiv_2411_10502.qVal]
  push_cast
  rfl

/-- Exact value `pathSecondSeq 1 = 1`. -/
theorem pathSecondSeq_one : pathSecondSeq 1 = 1 := by
  simpa using pathSecondSeq_of_pairEq 1 1 1 one_ne_zero rfl
/-- Exact value `pathWeightedSum 1 = 0`. -/
theorem pathWeightedSum_one : pathWeightedSum 1 = 0 := by
  simpa using pathWeightedSum_of_pairEq 1 0 1 one_ne_zero rfl
/-- Exact value `pathFirstSeq 2 = 1 / 2`. -/
theorem pathFirstSeq_two : pathFirstSeq 2 = 1 / 2 := by
  simpa using pathFirstSeq_of_pairEq 2 1 2 (by decide) rfl
/-- Exact value `pathSecondSeq 2 = 1 / 2`. -/
theorem pathSecondSeq_two : pathSecondSeq 2 = 1 / 2 := by
  simpa using pathSecondSeq_of_pairEq 2 1 2 (by decide) rfl
/-- Exact value `pathWeightedSum 2 = 1`. -/
theorem pathWeightedSum_two : pathWeightedSum 2 = 1 := by
  simpa using pathWeightedSum_of_pairEq 2 1 1 one_ne_zero rfl
/-- Exact value `pathFirstSeq 3 = 2 / 3`. -/
theorem pathFirstSeq_three : pathFirstSeq 3 = 2 / 3 := by
  simpa using pathFirstSeq_of_pairEq 3 2 3 (by decide) rfl
/-- Exact value `pathSecondSeq 3 = 5 / 9`. -/
theorem pathSecondSeq_three : pathSecondSeq 3 = 5 / 9 := by
  simpa using pathSecondSeq_of_pairEq 3 5 9 (by decide) rfl
/-- Exact value `pathWeightedSum 3 = 3`. -/
theorem pathWeightedSum_three : pathWeightedSum 3 = 3 := by
  simpa using pathWeightedSum_of_pairEq 3 3 1 one_ne_zero rfl
/-- Exact value `pathSecondSeq 4 = 5 / 8`. -/
theorem pathSecondSeq_four : pathSecondSeq 4 = 5 / 8 := by
  simpa using pathSecondSeq_of_pairEq 4 5 8 (by decide) rfl
/-- Exact value `pathSecondSeq 5 = 3 / 5`. -/
theorem pathSecondSeq_five : pathSecondSeq 5 = 3 / 5 := by
  simpa using pathSecondSeq_of_pairEq 5 3 5 (by decide) rfl
/-- Exact value `pathSecondSeq 6 = 16 / 27`. -/
theorem pathSecondSeq_six : pathSecondSeq 6 = 16 / 27 := by
  simpa using pathSecondSeq_of_pairEq 6 16 27 (by decide) rfl
/-- Exact value `pathSecondSeq 7 = 88 / 147`. -/
theorem pathSecondSeq_seven : pathSecondSeq 7 = 88 / 147 := by
  simpa using pathSecondSeq_of_pairEq 7 88 147 (by decide) rfl
/-- Exact value `pathSecondSeq 8 = 115 / 192`. -/
theorem pathSecondSeq_eight : pathSecondSeq 8 = 115 / 192 := by
  simpa using pathSecondSeq_of_pairEq 8 115 192 (by decide) rfl

lemma st5_eq : pathPairLoop 5 0 ((0, 1), (0, 1), (0, 1), (0, 1)) =
    ((8, 15), (3, 5), (5, 8), (23, 3)) := rfl
lemma st7_eq : pathPairLoop 7 0 ((0, 1), (0, 1), (0, 1), (0, 1)) =
    ((4, 7), (88, 147), (16, 27), (91, 6)) := by
  rw [show 7 = 5 + 2 by rfl, pathPairLoop_add, Nat.zero_add, st5_eq]; rfl
lemma st8_eq : pathPairLoop 8 0 ((0, 1), (0, 1), (0, 1), (0, 1)) =
    ((41, 72), (115, 192), (88, 147), (355, 18)) := by
  rw [show 8 = 7 + 1 by rfl, pathPairLoop_add, Nat.zero_add, st7_eq]; rfl
/-- Exact reduced integer-pair state `(p_9, q_9, q_8, s_9)`. -/
abbrev st9Val : (ℤ × ℕ) × (ℤ × ℕ) × (ℤ × ℕ) × (ℤ × ℕ) :=
  ((109, 189), (436, 729), (115, 192), (3139, 126))
lemma st9_eq : pathPairLoop 9 0 ((0, 1), (0, 1), (0, 1), (0, 1)) = st9Val := by
  rw [show 9 = 8 + 1 by rfl, pathPairLoop_add, Nat.zero_add, st8_eq]; rfl
lemma st10_eq : pathPairLoop 10 0 ((0, 1), (0, 1), (0, 1), (0, 1)) =
    ((139, 240), (3769, 6300), (436, 729), (15475, 504)) := by
  rw [show 10 = 9 + 1 by rfl, pathPairLoop_add, Nat.zero_add, st9_eq]; rfl
/-- Exact reduced integer-pair state `(p_{11}, q_{11}, q_{10}, s_{11})`. -/
abbrev st11Val : (ℤ × ℕ) × (ℤ × ℕ) × (ℤ × ℕ) × (ℤ × ℕ) :=
  ((47, 81), (18247, 30492), (3769, 6300), (168227, 4536))
lemma st11_eq : pathPairLoop 11 0 ((0, 1), (0, 1), (0, 1), (0, 1)) = st11Val := by
  rw [show 11 = 10 + 1 by rfl, pathPairLoop_add, Nat.zero_add, st10_eq]; rfl
/-- Exact reduced integer-pair state `(p_{13}, q_{13}, q_{12}, s_{13})`. -/
abbrev st13Val : (ℤ × ℕ) × (ℤ × ℕ) × (ℤ × ℕ) × (ℤ × ℕ) :=
  ((21019, 36036), (1146919, 1916460), (195443, 326592), (12886199, 249480))
lemma st13_eq : pathPairLoop 13 0 ((0, 1), (0, 1), (0, 1), (0, 1)) = st13Val := by
  rw [show 13 = 11 + 2 by rfl, pathPairLoop_add, Nat.zero_add, st11_eq]; rfl
/-- Exact reduced integer-pair state `(p_{15}, q_{15}, q_{14}, s_{15})`. -/
abbrev st15Val : (ℤ × ℕ) × (ℤ × ℕ) × (ℤ × ℕ) × (ℤ × ℕ) :=
  ((1294339, 2211300), (14398577, 24057000), (14632559, 24449040), (267035491, 3891888))
lemma st15_eq : pathPairLoop 15 0 ((0, 1), (0, 1), (0, 1), (0, 1)) = st15Val := by
  rw [show 15 = 13 + 2 by rfl, pathPairLoop_add, Nat.zero_add, st13_eq]; rfl
/-- Exact reduced integer-pair state `(p_{17}, q_{17}, q_{16}, s_{17})`. -/
abbrev st17Val : (ℤ × ℕ) × (ℤ × ℕ) × (ℤ × ℕ) × (ℤ × ℕ) :=
  ((16002377, 27264600), (11781634547, 19683223560),
    (298170595, 498161664), (179743996303, 2043241200))
lemma st17_eq : pathPairLoop 17 0 ((0, 1), (0, 1), (0, 1), (0, 1)) = st17Val := by
  rw [show 17 = 15 + 2 by rfl, pathPairLoop_add, Nat.zero_add, st15_eq]; rfl
/-- Exact reduced integer-pair state `(p_{19}, q_{19}, q_{18}, s_{19})`. -/
abbrev st19Val : (ℤ × ℕ) × (ℤ × ℕ) × (ℤ × ℕ) × (ℤ × ℕ) :=
  ((12939471227, 21998896920), (160556708509, 268221844800),
    (198133167103, 331005074400), (2345362304251, 21375446400))
lemma st19_eq : pathPairLoop 19 0 ((0, 1), (0, 1), (0, 1), (0, 1)) = st19Val := by
  rw [show 19 = 17 + 2 by rfl, pathPairLoop_add, Nat.zero_add, st17_eq]; rfl
/-- Exact reduced integer-pair state `(p_{20}, q_{20}, q_{19}, s_{20})`. -/
abbrev st20Val : (ℤ × ℕ) × (ℤ × ℕ) × (ℤ × ℕ) × (ℤ × ℕ) :=
  ((216522337903, 367783416000), (2559116768251, 4275089280000),
    (160556708509, 268221844800), (12154177102087, 100037089152))
lemma st20_eq : pathPairLoop 20 0 ((0, 1), (0, 1), (0, 1), (0, 1)) = st20Val := by
  rw [show 20 = 19 + 1 by rfl, pathPairLoop_add, Nat.zero_add, st19_eq]; rfl
lemma st21_eq : pathPairLoop 21 0 ((0, 1), (0, 1), (0, 1), (0, 1)) =
    ((174673647709, 296455723200), (13204566538183, 22058178158016),
      (2559116768251, 4275089280000), (908740803097117, 6788231049600)) := by
  rw [show 21 = 20 + 1 by rfl, pathPairLoop_add, Nat.zero_add, st20_eq]; rfl
lemma st22_eq : pathPairLoop 22 0 ((0, 1), (0, 1), (0, 1), (0, 1)) =
    ((2772871232251, 4702598208000), (983411344642717, 1642751914003200),
      (13204566538183, 22058178158016), (69775948966092163, 475176173472000)) := by
  rw [show 22 = 21 + 1 by rfl, pathPairLoop_add, Nat.zero_add, st21_eq]; rfl
lemma st23_eq : pathPairLoop 23 0 ((0, 1), (0, 1), (0, 1), (0, 1)) =
    ((14254955974279, 24158957030208), (75240474961020163, 125684097883344000),
      (983411344642717, 1642751914003200), (1600717010043585923, 9978699642912000)) := by
  rw [show 23 = 22 + 1 by rfl, pathPairLoop_add, Nat.zero_add, st22_eq]; rfl
lemma st24_eq : pathPairLoop 24 0 ((0, 1), (0, 1), (0, 1), (0, 1)) =
    ((1058081886188317, 1792092997094400), (1720461405758529923, 2873865497158656000),
      (75240474961020163, 125684097883344000), (1474097498705867011, 8443515082464000)) := by
  rw [show 24 = 23 + 1 by rfl, pathPairLoop_add, Nat.zero_add, st23_eq]; rfl
lemma st29_eq : pathPairLoop 29 0 ((0, 1), (0, 1), (0, 1), (0, 1)) =
    ((7020036385557998817659, 11860622523367345728000),
      (20829822155982457355797, 34791897691483732800000),
      (177747816957796043312411, 296894254735632153600000),
      (6148594537971813395823101, 24167412665168572800000)) := by
  rw [show 29 = 24 + 5 by rfl, pathPairLoop_add, Nat.zero_add, st24_eq]; rfl
lemma st34_eq : pathPairLoop 34 0 ((0, 1), (0, 1), (0, 1), (0, 1)) =
    ((34812528964566187112423121943, 58714825739677708291891200000),
      (17368309318654149548648958763591, 29008793592009517752962496000000),
      (40599338116933826843986215247, 67810144121721957363408000000),
      (280429578082514602607795387920951, 803011587322062775168512000000)) := by
  rw [show 34 = 29 + 5 by rfl, pathPairLoop_add, Nat.zero_add, st29_eq]; rfl
lemma st39_eq : pathPairLoop 39 0 ((0, 1), (0, 1), (0, 1), (0, 1)) =
    ((192961225237611131209232522839859863, 325028174601859111971369669888000000),
      (6801644207813728055622934293594061769, 11359804054008077355813019614720000000),
      (524308519203990133461703461132492479, 875682282871046405407165793280000000),
      (4819919271893269607884592895145408850987, 10500910256367755925228866257920000000)) := by
  rw [show 39 = 34 + 5 by rfl, pathPairLoop_add, Nat.zero_add, st34_eq]; rfl
lemma st43_eq : pathPairLoop 43 0 ((0, 1), (0, 1), (0, 1), (0, 1)) =
    ((1899957376542213424611842342692146328217, 3197718098705006547521739391286784000000),
      (1758080132989693468662296459288328227776163,
        2936202377641177490399876881586227200000000),
      (178663712197877482234739812336889998266197, 298391126477053186869757751706900480000000),
      (122683352539626596878812656545759811412528623,
        220019416895661236389226335021977600000000)) := by
  rw [show 43 = 39 + 4 by rfl, pathPairLoop_add, Nat.zero_add, st39_eq]; rfl
lemma st44_eq : pathPairLoop 44 0 ((0, 1), (0, 1), (0, 1), (0, 1)) =
    ((185768262828283510493543568329911438266197, 312600227737865243387365263692943360000000),
      (127523779711331144079375635916243318612528623,
        212978795555000076824771092301274316800000000),
      (1758080132989693468662296459288328227776163,
        2936202377641177490399876881586227200000000),
      (78217751133574024507105139535069854875930406827,
        133991824889457692961038838028384358400000000)) := by
  rw [show 44 = 43 + 1 by rfl, pathPairLoop_add, Nat.zero_add, st43_eq]; rfl
lemma st45_eq : pathPairLoop 45 0 ((0, 1), (0, 1), (0, 1), (0, 1)) =
    ((1826363909213906898671595921650798627776163,
        3072769930089604350418475806311168000000000),
      (81232567193586822598728513390708502939930406827,
        135666722700575914123051823503739162880000000000),
      (127523779711331144079375635916243318612528623,
        212978795555000076824771092301274316800000000),
      (636645833968386260651879261662453365842444267,
        1042832302307091547027089599134937088000000)) := by
  rw [show 45 = 44 + 1 by rfl, pathPairLoop_add, Nat.zero_add, st44_eq]; rfl

end Papers.arxiv_2411_10502
