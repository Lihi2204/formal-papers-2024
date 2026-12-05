module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Sowa, Anand Srivastav, "A
   Constructive Winning Maker Strategy in the Maker-Breaker $C_4$-Game", arXiv:2405.04462,
   https://arxiv.org/abs/2405.04462, DOI: https://doi.org/10.37236/13003. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_04462.Defs
import Papers.arxiv_2405_04462.PrimeFieldGraphs
import Papers.arxiv_2405_04462.Threats
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Affine-Incidence Asymptotic Counterexample to the Literal Double-Counting Bound

Formal asymptotic counterexample demonstrating that the literal form of part (v) of Lemma 2.7 in
Sowa and Srivastav, *A Constructive Winning Maker Strategy
in the Maker-Breaker $C_4$-Game* (`arXiv:2405.04462`), fails under all standing and
stopping-state hypotheses when non-integer degree-ceiling slack allows Maker vertices to reach
degree $\lceil \delta n^{1/3} \rceil = \delta n^{1/3} + O(1)$, proved under standard Lean axioms.

## Main results

- `lemma_dangerous_edges_v_counterexample`: exhibits explicit standing parameters
  `c = 15 / 100`, `δ = 101 / 100`, `β = 605 / 1000` (satisfying `0 < c`, `1 < δ`,
  `c * δ < 16 / 100`, `6 / 10 < β < 1 - √(c * δ)`) and arbitrarily large valid $C_4$-free
  stopping states `(n, q, M, B)` with `1 ≤ q ≤ c n^(2/3)`, `B.card ≤ q * M.card`,
  `deg_M(v) ≤ ⌈δ n^(1/3)⌉₊`, and `M ∈ partialMinDegFamily`, where
  `(B.card : ℝ) < (indirectlyDeactivated n δ q M B).card * (1 - c / δ^2 - n^(-2/3))`.

## Source correspondence

- `lemma_dangerous_edges_v_counterexample`: Lemma 2.7(v) (`C_4-Maker.tex:205,218-233`,
  `arXiv:2405.04462`).

## Formalization Notes

In `C_4-Maker.tex:218,230-233`, Maker's degree bound under the unrestricted
$(\delta n^{1/3})$-degree strategy is $\lceil \delta n^{1/3} \rceil$ rather than $\delta n^{1/3}$.
Taking $m$ disjoint prime-field blocks of degree $p - 1 = \lceil \delta n^{1/3} \rceil$ together
with an affine-incidence bipartite graph $(A', B')$ of degrees $p - 2$ and $p - 1$, where
$p - 1.91 \le \delta n^{1/3} < p - 1.54$, makes every $A'$-$V_S$ edge indirectly deactivated with
$|B|$ strictly smaller than $|D_i| (1 - c / \delta^2 - n^{-2/3})$ by $\Theta(p n)$.
-/

public section

namespace Papers.arxiv_2405_04462

open SimpleGraph

/-! ### 1. Cube-Root and Polynomial Inequalities -/

private theorem rpow_one_third_cube {a : ℝ} (ha : 0 ≤ a) :
    (a ^ ((1 : ℝ) / 3)) ^ 3 = a := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha]
  rw [show ((1 : ℝ) / 3) * ((3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]

private theorem rpow_two_thirds_eq_sq {a : ℝ} (ha : 0 ≤ a) :
    a ^ ((2 : ℝ) / 3) = (a ^ ((1 : ℝ) / 3)) ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha]
  congr 1
  norm_num

private theorem cube_sub_cube (u v : ℝ) :
    u ^ 3 - v ^ 3 = (u - v) * (u ^ 2 + u * v + v ^ 2) := by ring

private lemma p1_ineq (p : ℝ) (hp : 500 ≤ p) :
    0 < (p - 3) ^ 3 - ((101 : ℝ) / 100) ^ 3 * p ^ 2 := by
  obtain ⟨t, ht0, rfl⟩ : ∃ t : ℝ, 0 ≤ t ∧ p = t + 500 := ⟨p - 500, sub_nonneg.mpr hp, by ring⟩
  ring_nf
  positivity

private lemma p2_ineq (p : ℝ) (hp : 500 ≤ p) :
    0 < (p - 2) ^ 3 - ((p - 3) ^ 3 + ((101 : ℝ) / 100) ^ 3 * (2 * p ^ 2 - 3 * p)) := by
  obtain ⟨t, ht0, rfl⟩ : ∃ t : ℝ, 0 ≤ t ∧ p = t + 500 := ⟨p - 500, sub_nonneg.mpr hp, by ring⟩
  ring_nf
  positivity

private lemma p3_ineq (p : ℝ) (hp : 500 ≤ p) :
    0 < ((37 : ℝ) / 100) * (3 * (p - 3) ^ 2) - ((101 : ℝ) / 100) ^ 3 * p ^ 2 := by
  obtain ⟨t, ht0, rfl⟩ : ∃ t : ℝ, 0 ≤ t ∧ p = t + 500 := ⟨p - 500, sub_nonneg.mpr hp, by ring⟩
  ring_nf
  positivity

private lemma p4_ineq (p : ℝ) (hp : 500 ≤ p) :
    0 < (p - 2) * p - ((15 : ℝ) / 100) * ((p - (154 : ℝ) / 100) / ((101 : ℝ) / 100)) ^ 2 := by
  obtain ⟨t, ht0, rfl⟩ : ∃ t : ℝ, 0 ≤ t ∧ p = t + 500 := ⟨p - 500, sub_nonneg.mpr hp, by ring⟩
  ring_nf
  positivity

private lemma p5_ineq (p : ℝ) (hp : 500 ≤ p) :
    0 < (1 - (605 : ℝ) / 1000) * ((p - (191 : ℝ) / 100) / ((101 : ℝ) / 100)) ^ 3 -
      (p - 1) * p := by
  obtain ⟨t, ht0, rfl⟩ : ∃ t : ℝ, 0 ≤ t ∧ p = t + 500 := ⟨p - 500, sub_nonneg.mpr hp, by ring⟩
  ring_nf
  positivity

private lemma p6a_ineq (p : ℝ) (hp : 500 ≤ p) :
    0 < (((15 : ℝ) / 100) * ((p - (191 : ℝ) / 100) / ((101 : ℝ) / 100)) ^ 2 - 1) * (p - 2) / 2 -
      p ^ 2 - ((7 : ℝ) / 100) * p ^ 3 := by
  obtain ⟨t, ht0, rfl⟩ : ∃ t : ℝ, 0 ≤ t ∧ p = t + 500 := ⟨p - 500, sub_nonneg.mpr hp, by ring⟩
  ring_nf
  positivity

private lemma p6b_ineq (p : ℝ) (hp : 500 ≤ p) :
    0 < ((7 : ℝ) / 100) * p ^ 3 * ((p - (191 : ℝ) / 100) / ((101 : ℝ) / 100)) ^ 3 -
      p ^ 4 / 2 := by
  obtain ⟨t, ht0, rfl⟩ : ∃ t : ℝ, 0 ≤ t ∧ p = t + 500 := ⟨p - 500, sub_nonneg.mpr hp, by ring⟩
  ring_nf
  positivity

private lemma p7_ineq (p : ℝ) (hp : 500 ≤ p) :
    0 < (p - (191 : ℝ) / 100) ^ 2 *
        ((p - 1) * p * (1 - ((15 : ℝ) / 100) / ((101 : ℝ) / 100) ^ 2) - (p - 2) * p - 1 +
          (((15 : ℝ) / 100) / ((101 : ℝ) / 100) ^ 2) * (p - (191 : ℝ) / 100) ^ 2 -
          ((58 : ℝ) / 100) * p) -
        (p - 1) * p * ((101 : ℝ) / 100) ^ 2 := by
  obtain ⟨t, ht0, rfl⟩ : ∃ t : ℝ, 0 ≤ t ∧ p = t + 500 := ⟨p - 500, sub_nonneg.mpr hp, by ring⟩
  ring_nf
  positivity

private lemma p8_ineq (p : ℝ) (hp : 500 ≤ p) :
    0 < ((p - (191 : ℝ) / 100) / ((101 : ℝ) / 100)) ^ 3 - (2 * p ^ 2 - 3 * p) -
      ((95 : ℝ) / 100) * p ^ 3 := by
  obtain ⟨t, ht0, rfl⟩ : ∃ t : ℝ, 0 ≤ t ∧ p = t + 500 := ⟨p - 500, sub_nonneg.mpr hp, by ring⟩
  ring_nf
  positivity

private lemma p9_ineq (p : ℝ) (hp : 500 ≤ p) :
    0 < (p - 2) * (p - 1) - (p - (154 : ℝ) / 100) ^ 2 := by
  obtain ⟨t, ht0, rfl⟩ : ∃ t : ℝ, 0 ≤ t ∧ p = t + 500 := ⟨p - 500, sub_nonneg.mpr hp, by ring⟩
  ring_nf
  positivity

/-! ### 2. Prime-Field Window Selection and Asymptotic Bounds -/

private lemma exists_prime_window (N : ℕ) :
    ∃ p m : ℕ,
      N ≤ p ∧ 500 ≤ p ∧ p.Prime ∧ 1 ≤ m ∧
      p ≤ (m + 2) * p ^ 2 - 3 * p ∧
      ((p : ℝ) - (191 : ℝ) / 100) / ((101 : ℝ) / 100) ≤
        (((m + 2) * p ^ 2 - 3 * p : ℕ) : ℝ) ^ ((1 : ℝ) / 3) ∧
      (((m + 2) * p ^ 2 - 3 * p : ℕ) : ℝ) ^ ((1 : ℝ) / 3) <
        ((p : ℝ) - (154 : ℝ) / 100) / ((101 : ℝ) / 100) ∧
      ⌈((101 : ℝ) / 100) * (((m + 2) * p ^ 2 - 3 * p : ℕ) : ℝ) ^ ((1 : ℝ) / 3)⌉₊ = p - 1 := by
  obtain ⟨p, hpGe, hpPrime⟩ := Nat.exists_infinite_primes (max N 500)
  have hNp : N ≤ p := le_trans (le_max_left _ _) hpGe
  have hp500Nat : 500 ≤ p := le_trans (le_max_right _ _) hpGe
  have hp500 : (500 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp500Nat
  have hp3Nonneg : 0 ≤ (p : ℝ) - 3 := by linarith only [hp500]
  have hSpos : 0 < (p : ℝ) - (191 : ℝ) / 100 := by linarith only [hp500]
  have hP1 := p1_ineq (p : ℝ) hp500
  have hP2 := p2_ineq (p : ℝ) hp500
  have hP3 := p3_ineq (p : ℝ) hp500
  let nFn : ℕ → ℕ := fun k ↦ (k + 2) * p ^ 2 - 3 * p
  let b : ℕ → ℝ := fun k ↦ ((101 : ℝ) / 100) * (nFn k : ℝ) ^ ((1 : ℝ) / 3)
  have hnFnReal : ∀ k : ℕ,
      (nFn k : ℝ) = ((k : ℝ) + 2) * (p : ℝ) ^ 2 - 3 * (p : ℝ) := by
    intro k
    have hle : 3 * p ≤ (k + 2) * p ^ 2 := by nlinarith only [hp500Nat]
    dsimp [nFn]
    rw [Nat.cast_sub hle]
    push_cast
    ring
  have hbNonneg : ∀ k : ℕ, 0 ≤ b k := fun k ↦ by dsimp [b]; positivity
  have hbCube : ∀ k : ℕ,
      (b k) ^ 3 = ((101 : ℝ) / 100) ^ 3 * (((k : ℝ) + 2) * (p : ℝ) ^ 2 - 3 * (p : ℝ)) := by
    intro k
    dsimp [b]
    rw [mul_pow, rpow_one_third_cube (Nat.cast_nonneg _), hnFnReal k]
  have hbStrictMono : StrictMono b := by
    intro i j hij
    have hlt : (b i) ^ 3 < (b j) ^ 3 := by
      rw [hbCube i, hbCube j]
      have hijr : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
      have hPos : 0 < ((101 : ℝ) / 100) ^ 3 * (p : ℝ) ^ 2 := by positivity
      nlinarith only [hPos, hijr]
    exact (pow_lt_pow_iff_left₀ (hbNonneg i) (hbNonneg j) (by decide : 3 ≠ 0)).mp hlt
  let mLo : ℕ := ⌊((p : ℝ) - 3) ^ 3 / (((101 : ℝ) / 100) ^ 3 * (p : ℝ) ^ 2)⌋₊
  let mHi : ℕ := ⌈(p : ℝ) / ((101 : ℝ) / 100) ^ 3⌉₊
  have hmLoArgNonneg : 0 ≤ ((p : ℝ) - 3) ^ 3 / (((101 : ℝ) / 100) ^ 3 * (p : ℝ) ^ 2) := by
    positivity
  have hmLoGe1 : 1 ≤ mLo := by
    rw [Nat.le_floor_iff hmLoArgNonneg, Nat.cast_one]
    refine (one_le_div (by positivity)).mpr ?_
    linarith only [hP1]
  have hmLoLe : (mLo : ℝ) ≤ ((p : ℝ) - 3) ^ 3 / (((101 : ℝ) / 100) ^ 3 * (p : ℝ) ^ 2) :=
    Nat.floor_le hmLoArgNonneg
  have hmLoGt : ((p : ℝ) - 3) ^ 3 / (((101 : ℝ) / 100) ^ 3 * (p : ℝ) ^ 2) - 1 < (mLo : ℝ) := by
    have hFl := Nat.lt_floor_add_one
      (((p : ℝ) - 3) ^ 3 / (((101 : ℝ) / 100) ^ 3 * (p : ℝ) ^ 2))
    change _ < (mLo : ℝ) + 1 at hFl
    linarith only [hFl]
  have hbmLoGt : (p : ℝ) - 3 < b mLo := by
    have hCube : ((p : ℝ) - 3) ^ 3 < (b mLo) ^ 3 := by
      rw [hbCube mLo]
      have hδ3pos : (0 : ℝ) < ((101 : ℝ) / 100) ^ 3 := by norm_num
      have hp2pos : 0 < (p : ℝ) ^ 2 := by positivity
      have hDiv :
          ((p : ℝ) - 3) ^ 3 < ((101 : ℝ) / 100) ^ 3 * ((mLo : ℝ) + 1) * (p : ℝ) ^ 2 := by
        have hMul := mul_lt_mul_of_pos_right
          (show ((p : ℝ) - 3) ^ 3 / (((101 : ℝ) / 100) ^ 3 * (p : ℝ) ^ 2) <
            (mLo : ℝ) + 1 by linarith only [hmLoGt])
          (mul_pos hδ3pos hp2pos)
        rw [div_mul_cancel₀ _ (mul_pos hδ3pos hp2pos).ne'] at hMul
        linarith only [hMul]
      have hDiff : 0 < ((101 : ℝ) / 100) ^ 3 * ((p : ℝ) ^ 2 - 3 * (p : ℝ)) := by
        have hSub : 0 < (p : ℝ) ^ 2 - 3 * (p : ℝ) := by nlinarith only [hp500]
        exact mul_pos hδ3pos hSub
      linarith only [hDiv, hDiff]
    exact (pow_lt_pow_iff_left₀ hp3Nonneg (hbNonneg mLo) (by decide : 3 ≠ 0)).mp hCube
  have hbmLoLt : b mLo < (p : ℝ) - 2 := by
    have hCube : (b mLo) ^ 3 < ((p : ℝ) - 2) ^ 3 := by
      rw [hbCube mLo]
      have hδ3pos : (0 : ℝ) < ((101 : ℝ) / 100) ^ 3 := by norm_num
      have hp2pos : 0 < (p : ℝ) ^ 2 := by positivity
      have hMul := mul_le_mul_of_nonneg_right hmLoLe (mul_pos hδ3pos hp2pos).le
      rw [div_mul_cancel₀ _ (mul_pos hδ3pos hp2pos).ne'] at hMul
      linarith only [hMul, hP2]
    exact (pow_lt_pow_iff_left₀ (hbNonneg mLo) (by linarith only [hp500])
      (by decide : 3 ≠ 0)).mp hCube
  have hmHiGe : (p : ℝ) / ((101 : ℝ) / 100) ^ 3 ≤ (mHi : ℝ) := Nat.le_ceil _
  have hbmHiGe : (p : ℝ) - (191 : ℝ) / 100 ≤ b mHi := by
    have hCube : ((p : ℝ) - (191 : ℝ) / 100) ^ 3 ≤ (b mHi) ^ 3 := by
      rw [hbCube mHi]
      have hδ3pos : (0 : ℝ) < ((101 : ℝ) / 100) ^ 3 := by norm_num
      have hp2pos : 0 < (p : ℝ) ^ 2 := by positivity
      have hMul := mul_le_mul_of_nonneg_right hmHiGe (mul_pos hδ3pos hp2pos).le
      have hId : (p : ℝ) / ((101 : ℝ) / 100) ^ 3 * (((101 : ℝ) / 100) ^ 3 * (p : ℝ) ^ 2) =
          (p : ℝ) ^ 3 := by ring
      rw [hId] at hMul
      have hExtra : 0 < ((101 : ℝ) / 100) ^ 3 * (2 * (p : ℝ) ^ 2 - 3 * (p : ℝ)) := by
        have hSub : 0 < 2 * (p : ℝ) ^ 2 - 3 * (p : ℝ) := by nlinarith only [hp500]
        exact mul_pos hδ3pos hSub
      have hSp : ((p : ℝ) - (191 : ℝ) / 100) ^ 3 ≤ (p : ℝ) ^ 3 :=
        pow_le_pow_left₀ hSpos.le (by linarith) 3
      linarith only [hSp, hMul, hExtra]
    exact (pow_le_pow_iff_left₀ hSpos.le (hbNonneg mHi) (by decide : 3 ≠ 0)).mp hCube
  have hmLoLeHi : mLo ≤ mHi := by
    by_contra hGt
    push Not at hGt
    have hLt := hbStrictMono hGt
    linarith only [hLt, hbmLoLt, hbmHiGe]
  classical
  have hEx : ∃ k : ℕ, mLo ≤ k ∧ (p : ℝ) - (191 : ℝ) / 100 ≤ b k := ⟨mHi, hmLoLeHi, hbmHiGe⟩
  let m : ℕ := Nat.find hEx
  have hmspec : mLo ≤ m ∧ (p : ℝ) - (191 : ℝ) / 100 ≤ b m := Nat.find_spec hEx
  have hmGtLo : mLo < m := by
    rcases Nat.eq_or_lt_of_le hmspec.1 with hEq | hLt
    · exfalso; rw [← hEq] at hmspec; linarith only [hbmLoLt, hmspec.2]
    · exact hLt
  have hm1 : 1 ≤ m := by omega
  let k := m - 1
  have hkEq : k + 1 = m := Nat.sub_add_cancel hm1
  have hkGeLo : mLo ≤ k := by omega
  have hbkLtS : b k < (p : ℝ) - (191 : ℝ) / 100 := by
    have hnot := Nat.find_min hEx (show k < m by omega)
    push Not at hnot
    exact hnot hkGeLo
  have hbkGt : (p : ℝ) - 3 < b k := lt_of_lt_of_le hbmLoGt (hbStrictMono.le_iff_le.mpr hkGeLo)
  have hbmStep : b m - b k < (37 : ℝ) / 100 := by
    have hCubeDiff :
        (b m - b k) * (b m ^ 2 + b m * b k + b k ^ 2) = ((101 : ℝ) / 100) ^ 3 * (p : ℝ) ^ 2 := by
      rw [← cube_sub_cube, ← hkEq, hbCube (k + 1), hbCube k]
      push_cast
      ring
    have hbmGt : (p : ℝ) - 3 < b m := hbkGt.trans (hbStrictMono (by omega : k < m))
    have hDenomGt : 3 * ((p : ℝ) - 3) ^ 2 < b m ^ 2 + b m * b k + b k ^ 2 := by
      have h1 : ((p : ℝ) - 3) ^ 2 < b m ^ 2 :=
        pow_lt_pow_left₀ hbmGt hp3Nonneg (by decide : 2 ≠ 0)
      have h2 : ((p : ℝ) - 3) ^ 2 < b k ^ 2 :=
        pow_lt_pow_left₀ hbkGt hp3Nonneg (by decide : 2 ≠ 0)
      have h3 : ((p : ℝ) - 3) ^ 2 < b m * b k := by
        rw [sq]
        exact mul_lt_mul hbmGt (le_of_lt hbkGt) (by linarith only [hp500]) (hbNonneg m)
      linarith only [h1, h2, h3]
    have hDiffPos : 0 < b m - b k := sub_pos.mpr (hbStrictMono (by omega : k < m))
    nlinarith only [hCubeDiff, hDenomGt, hP3, hDiffPos]
  have hbmLt : b m < (p : ℝ) - (154 : ℝ) / 100 := by linarith only [hbkLtS, hbmStep]
  have hCeilBm : ⌈b m⌉₊ = p - 1 := by
    rw [Nat.ceil_eq_iff (by omega : p - 1 ≠ 0)]
    have hCastSub1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    have hCastSub2 : ((p - 1 - 1 : ℕ) : ℝ) = (p : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 1 ≤ p - 1), hCastSub1, Nat.cast_one]; ring
    rw [hCastSub1, hCastSub2]
    exact ⟨by linarith only [hmspec.2], by linarith only [hbmLt]⟩
  have hnGeP : p ≤ nFn m := by
    dsimp [nFn]
    have hm1' : 3 ≤ m + 2 := by omega
    have h1 : 3 * p ^ 2 ≤ (m + 2) * p ^ 2 := Nat.mul_le_mul_right _ hm1'
    have h2 : 4 * p ≤ 3 * p ^ 2 := by nlinarith only [hp500Nat]
    omega
  have hr₁Lb : ((p : ℝ) - (191 : ℝ) / 100) / ((101 : ℝ) / 100) ≤ (nFn m : ℝ) ^ ((1 : ℝ) / 3) :=
    (div_le_iff₀ (by norm_num)).mpr (by
      have h1 : (p : ℝ) - (191 : ℝ) / 100 ≤ ((101 : ℝ) / 100) * (nFn m : ℝ) ^ ((1 : ℝ) / 3) :=
        hmspec.2
      linarith only [h1])
  have hr₁Ub : (nFn m : ℝ) ^ ((1 : ℝ) / 3) < ((p : ℝ) - (154 : ℝ) / 100) / ((101 : ℝ) / 100) :=
    (lt_div_iff₀ (by norm_num)).mpr (by
      have h2 : ((101 : ℝ) / 100) * (nFn m : ℝ) ^ ((1 : ℝ) / 3) < (p : ℝ) - (154 : ℝ) / 100 :=
        hbmLt
      linarith only [h2])
  exact ⟨p, m, hNp, hp500Nat, hpPrime, hm1, hnGeP, hr₁Lb, hr₁Ub, hCeilBm⟩

private lemma b_card_le_qm_arith {p m q n bIntCard bExtCard bCard mCard : ℕ}
    (hp500 : (500 : ℝ) ≤ (p : ℝ))
    (hnReal : (n : ℝ) = ((m : ℝ) + 2) * (p : ℝ) ^ 2 - 3 * (p : ℝ))
    (hnPos : (0 : ℝ) < (n : ℝ))
    (hnLb : (((p : ℝ) - (191 : ℝ) / 100) / ((101 : ℝ) / 100)) ^ 3 ≤ (n : ℝ))
    (hqGt : ((15 : ℝ) / 100) * (n : ℝ) ^ ((2 : ℝ) / 3) - 1 < (q : ℝ))
    (hr₁Lb : ((p : ℝ) - (191 : ℝ) / 100) / ((101 : ℝ) / 100) ≤ (n : ℝ) ^ ((1 : ℝ) / 3))
    (hBintCardReal : (bIntCard : ℝ) ≤ (p : ℝ) ^ 4 / 2)
    (hBextCardReal :
      (bExtCard : ℝ) = (((p : ℝ) - 2) * (p : ℝ) - (q : ℝ)) * ((m : ℝ) * (p : ℝ) ^ 2))
    (hBcardReal : (bCard : ℝ) ≤ (bIntCard : ℝ) + (bExtCard : ℝ))
    (hMreal : (n : ℝ) * ((p : ℝ) - 2) ≤ 2 * (mCard : ℝ)) :
    bCard ≤ q * mCard := by
  have hmSqLeN : (m : ℝ) * (p : ℝ) ^ 2 ≤ (n : ℝ) := by
    rw [hnReal]
    have hSub : 0 ≤ 2 * (p : ℝ) ^ 2 - 3 * (p : ℝ) := by nlinarith only [hp500]
    linarith only [hSub]
  have hBextUb : (bExtCard : ℝ) ≤ (p : ℝ) ^ 2 * (n : ℝ) := by
    rw [hBextCardReal]
    have h1 : ((p : ℝ) - 2) * (p : ℝ) - (q : ℝ) ≤ (p : ℝ) ^ 2 := by
      have hqNonneg : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg _
      nlinarith only [hp500, hqNonneg]
    have hmNonneg : 0 ≤ (m : ℝ) * (p : ℝ) ^ 2 := by positivity
    calc (((p : ℝ) - 2) * (p : ℝ) - (q : ℝ)) * ((m : ℝ) * (p : ℝ) ^ 2)
        ≤ (p : ℝ) ^ 2 * ((m : ℝ) * (p : ℝ) ^ 2) := mul_le_mul_of_nonneg_right h1 hmNonneg
      _ ≤ (p : ℝ) ^ 2 * (n : ℝ) := mul_le_mul_of_nonneg_left hmSqLeN (by positivity)
  have hBintUb : (bIntCard : ℝ) ≤ ((7 : ℝ) / 100) * (p : ℝ) ^ 3 * (n : ℝ) := by
    have h1 : ((7 : ℝ) / 100) * (p : ℝ) ^ 3 *
          (((p : ℝ) - (191 : ℝ) / 100) / ((101 : ℝ) / 100)) ^ 3 ≤
        ((7 : ℝ) / 100) * (p : ℝ) ^ 3 * (n : ℝ) :=
      mul_le_mul_of_nonneg_left hnLb (by positivity)
    linarith only [hBintCardReal, p6b_ineq (p : ℝ) hp500, h1]
  have hqLb : ((15 : ℝ) / 100) * (((p : ℝ) - (191 : ℝ) / 100) / ((101 : ℝ) / 100)) ^ 2 - 1 <
      (q : ℝ) := by
    have h1 : (((p : ℝ) - (191 : ℝ) / 100) / ((101 : ℝ) / 100)) ^ 2 ≤
        ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 :=
      pow_le_pow_left₀ (by linarith only [hp500]) hr₁Lb 2
    rw [← rpow_two_thirds_eq_sq hnPos.le] at h1
    have h2 : ((15 : ℝ) / 100) * (((p : ℝ) - (191 : ℝ) / 100) / ((101 : ℝ) / 100)) ^ 2 ≤
        ((15 : ℝ) / 100) * (n : ℝ) ^ ((2 : ℝ) / 3) :=
      mul_le_mul_of_nonneg_left h1 (by norm_num)
    linarith only [hqGt, h2]
  have hMhalf : (n : ℝ) * ((p : ℝ) - 2) / 2 ≤ (mCard : ℝ) := by linarith only [hMreal]
  have hQMlb :
      ((((15 : ℝ) / 100) * (((p : ℝ) - (191 : ℝ) / 100) / ((101 : ℝ) / 100)) ^ 2 - 1) *
          ((p : ℝ) - 2) / 2) * (n : ℝ) ≤ (q : ℝ) * (mCard : ℝ) := by
    have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg _
    have h1 : (q : ℝ) * ((n : ℝ) * ((p : ℝ) - 2) / 2) ≤ (q : ℝ) * (mCard : ℝ) :=
      mul_le_mul_of_nonneg_left hMhalf hq0
    have hp2Pos : 0 < (n : ℝ) * ((p : ℝ) - 2) / 2 := by
      have : 0 < (p : ℝ) - 2 := by linarith only [hp500]
      positivity
    have h2 :
        (((15 : ℝ) / 100) * (((p : ℝ) - (191 : ℝ) / 100) / ((101 : ℝ) / 100)) ^ 2 - 1) *
            ((n : ℝ) * ((p : ℝ) - 2) / 2) ≤
          (q : ℝ) * ((n : ℝ) * ((p : ℝ) - 2) / 2) :=
      mul_le_mul_of_nonneg_right hqLb.le hp2Pos.le
    linarith only [h1, h2]
  have hCoefMul : ((7 : ℝ) / 100 * (p : ℝ) ^ 3 + (p : ℝ) ^ 2) * (n : ℝ) <
      ((((15 : ℝ) / 100) * (((p : ℝ) - (191 : ℝ) / 100) / ((101 : ℝ) / 100)) ^ 2 - 1) *
          ((p : ℝ) - 2) / 2) * (n : ℝ) :=
    mul_lt_mul_of_pos_right (by linarith only [p6a_ineq (p : ℝ) hp500]) hnPos
  have hReal : (bCard : ℝ) ≤ ((q * mCard : ℕ) : ℝ) := by
    rw [Nat.cast_mul]
    linarith only [hBcardReal, hBintUb, hBextUb, hCoefMul, hQMlb]
  exact_mod_cast hReal

private lemma final_gap_arith {p m q n bIntCard bExtCard bCard diCard : ℕ}
    (hp500 : (500 : ℝ) ≤ (p : ℝ))
    (hnReal : (n : ℝ) = ((m : ℝ) + 2) * (p : ℝ) ^ 2 - 3 * (p : ℝ))
    (hnPos : (0 : ℝ) < (n : ℝ))
    (hnLb : (((p : ℝ) - (191 : ℝ) / 100) / ((101 : ℝ) / 100)) ^ 3 ≤ (n : ℝ))
    (hr₁Lb : ((p : ℝ) - (191 : ℝ) / 100) / ((101 : ℝ) / 100) ≤ (n : ℝ) ^ ((1 : ℝ) / 3))
    (hqGt : ((15 : ℝ) / 100) * (n : ℝ) ^ ((2 : ℝ) / 3) - 1 < (q : ℝ))
    (hBintCardReal : (bIntCard : ℝ) ≤ (p : ℝ) ^ 4 / 2)
    (hBextCardReal :
      (bExtCard : ℝ) = (((p : ℝ) - 2) * (p : ℝ) - (q : ℝ)) * ((m : ℝ) * (p : ℝ) ^ 2))
    (hBcardReal : (bCard : ℝ) ≤ (bIntCard : ℝ) + (bExtCard : ℝ))
    (hDiCardGe : (((p : ℝ) - 1) * (p : ℝ)) * ((m : ℝ) * (p : ℝ) ^ 2) ≤ (diCard : ℝ)) :
    (bCard : ℝ) <
      (diCard : ℝ) *
        (1 - ((15 : ℝ) / 100) / ((101 : ℝ) / 100) ^ 2 - (n : ℝ) ^ (-(2 : ℝ) / 3)) := by
  let c : ℝ := (15 : ℝ) / 100
  let δ : ℝ := (101 : ℝ) / 100
  let S : ℝ := (p : ℝ) - (191 : ℝ) / 100
  let r₁ : ℝ := (n : ℝ) ^ ((1 : ℝ) / 3)
  have hSpos : 0 < S := by dsimp [S]; linarith only [hp500]
  have hr₁pos : 0 < r₁ := Real.rpow_pos_of_pos hnPos _
  have hr₁sq : r₁ ^ 2 = (n : ℝ) ^ ((2 : ℝ) / 3) := (rpow_two_thirds_eq_sq hnPos.le).symm
  have hFactorPos : 0 < 1 - c / δ ^ 2 - (n : ℝ) ^ (-(2 : ℝ) / 3) := by
    have hPowEq : (n : ℝ) ^ (-(2 : ℝ) / 3) * r₁ ^ 2 = 1 := by
      rw [hr₁sq, ← Real.rpow_add hnPos]
      norm_num
    have h160000 : (160000 : ℝ) ≤ r₁ ^ 2 := by
      have h498 : (498 : ℝ) ≤ (p : ℝ) - (191 : ℝ) / 100 := by linarith only [hp500]
      have h400 : (400 : ℝ) ≤ r₁ := le_trans (by linarith only [h498]) hr₁Lb
      have h1 : (400 : ℝ) ^ 2 ≤ r₁ ^ 2 := pow_le_pow_left₀ (by norm_num) h400 2
      linarith only [h1]
    have hInv : (n : ℝ) ^ (-(2 : ℝ) / 3) ≤ (1 : ℝ) / 160000 := by
      have h1 : (n : ℝ) ^ (-(2 : ℝ) / 3) = 1 / r₁ ^ 2 :=
        eq_div_of_mul_eq (pow_ne_zero 2 hr₁pos.ne') hPowEq
      rw [h1]
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h160000
    dsimp only [c, δ]
    linarith only [hInv]
  have hInvEq : (n : ℝ) ^ (-(2 : ℝ) / 3) = 1 / r₁ ^ 2 := by
    have hPowEq : (n : ℝ) ^ (-(2 : ℝ) / 3) * r₁ ^ 2 = 1 := by
      rw [hr₁sq, ← Real.rpow_add hnPos]
      norm_num
    exact eq_div_of_mul_eq (pow_ne_zero 2 hr₁pos.ne') hPowEq
  have hInvUb : (n : ℝ) ^ (-(2 : ℝ) / 3) ≤ δ ^ 2 / S ^ 2 := by
    rw [hInvEq]
    have h1 : (S / δ) ^ 2 ≤ r₁ ^ 2 := pow_le_pow_left₀ (by positivity) hr₁Lb 2
    have h2 : 1 / r₁ ^ 2 ≤ 1 / (S / δ) ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) h1
    have hId : 1 / (S / δ) ^ 2 = δ ^ 2 / S ^ 2 := by
      dsimp [δ]
      field_simp
    linarith only [h2, hId]
  have hqLbS : (c / δ ^ 2) * S ^ 2 - 1 < (q : ℝ) := by
    have h1 : (S / δ) ^ 2 ≤ r₁ ^ 2 := pow_le_pow_left₀ (by positivity) hr₁Lb 2
    rw [hr₁sq] at h1
    have h2 : c * (S / δ) ^ 2 ≤ c * (n : ℝ) ^ ((2 : ℝ) / 3) :=
      mul_le_mul_of_nonneg_left h1 (by dsimp [c]; norm_num)
    have hId : c * (S / δ) ^ 2 = (c / δ ^ 2) * S ^ 2 := by ring
    dsimp only [c] at h2 ⊢
    linarith only [hqGt, h2, hId]
  have hCoef : ((58 : ℝ) / 100) * (p : ℝ) <
      ((p : ℝ) - 1) * (p : ℝ) * (1 - c / δ ^ 2 - (n : ℝ) ^ (-(2 : ℝ) / 3)) -
        (((p : ℝ) - 2) * (p : ℝ) - (q : ℝ)) := by
    have h1 : ((p : ℝ) - 1) * (p : ℝ) * (δ ^ 2 / S ^ 2) ≥
        ((p : ℝ) - 1) * (p : ℝ) * (n : ℝ) ^ (-(2 : ℝ) / 3) := by
      refine mul_le_mul_of_nonneg_left hInvUb ?_
      have : 0 ≤ (p : ℝ) - 1 := by linarith only [hp500]
      positivity
    have h2 : ((58 : ℝ) / 100) * (p : ℝ) <
        ((p : ℝ) - 1) * (p : ℝ) * (1 - c / δ ^ 2) -
          ((p : ℝ) - 1) * (p : ℝ) * (δ ^ 2 / S ^ 2) -
          ((p : ℝ) - 2) * (p : ℝ) + ((c / δ ^ 2) * S ^ 2 - 1) := by
      have hS2 : 0 < S ^ 2 := sq_pos_of_pos hSpos
      have hMul : S ^ 2 * (((58 : ℝ) / 100) * (p : ℝ)) <
          S ^ 2 * (((p : ℝ) - 1) * (p : ℝ) * (1 - c / δ ^ 2) -
            ((p : ℝ) - 1) * (p : ℝ) * (δ ^ 2 / S ^ 2) -
            ((p : ℝ) - 2) * (p : ℝ) + ((c / δ ^ 2) * S ^ 2 - 1)) := by
        have hEq : S ^ 2 * (((p : ℝ) - 1) * (p : ℝ) * (1 - c / δ ^ 2) -
              ((p : ℝ) - 1) * (p : ℝ) * (δ ^ 2 / S ^ 2) -
              ((p : ℝ) - 2) * (p : ℝ) + ((c / δ ^ 2) * S ^ 2 - 1)) -
            S ^ 2 * (((58 : ℝ) / 100) * (p : ℝ)) =
            S ^ 2 * (((p : ℝ) - 1) * (p : ℝ) * (1 - c / δ ^ 2) -
              ((p : ℝ) - 2) * (p : ℝ) - 1 + (c / δ ^ 2) * S ^ 2 - ((58 : ℝ) / 100) * (p : ℝ)) -
              ((p : ℝ) - 1) * (p : ℝ) * δ ^ 2 := by
          field_simp [hSpos.ne']
          ring
        have hP7 := p7_ineq (p : ℝ) hp500
        dsimp only [c, δ, S] at hEq ⊢
        linarith only [hP7, hEq]
      exact lt_of_mul_lt_mul_left hMul hS2.le
    linarith only [h1, h2, hqLbS]
  have hmSqLb : ((95 : ℝ) / 100) * (p : ℝ) ^ 3 ≤ (m : ℝ) * (p : ℝ) ^ 2 := by
    have h1 : (S / δ) ^ 3 - (2 * (p : ℝ) ^ 2 - 3 * (p : ℝ)) ≤ (m : ℝ) * (p : ℝ) ^ 2 := by
      dsimp only [S, δ]
      linarith only [hnLb, hnReal]
    have hP8 := p8_ineq (p : ℝ) hp500
    dsimp only [S, δ] at h1 ⊢
    linarith only [hP8, h1]
  have hCoefNonneg :
      0 ≤ ((p : ℝ) - 1) * (p : ℝ) * (1 - c / δ ^ 2 - (n : ℝ) ^ (-(2 : ℝ) / 3)) -
        (((p : ℝ) - 2) * (p : ℝ) - (q : ℝ)) := by
    have h0 : (0 : ℝ) ≤ ((58 : ℝ) / 100) * (p : ℝ) := by linarith only [hp500]
    exact h0.trans hCoef.le
  have hIntLt : (bIntCard : ℝ) <
      (((p : ℝ) - 1) * (p : ℝ) * (1 - c / δ ^ 2 - (n : ℝ) ^ (-(2 : ℝ) / 3)) -
        (((p : ℝ) - 2) * (p : ℝ) - (q : ℝ))) * ((m : ℝ) * (p : ℝ) ^ 2) := by
    have hProd1 : ((58 : ℝ) / 100) * (p : ℝ) * (((95 : ℝ) / 100) * (p : ℝ) ^ 3) <
        (((p : ℝ) - 1) * (p : ℝ) * (1 - c / δ ^ 2 - (n : ℝ) ^ (-(2 : ℝ) / 3)) -
          (((p : ℝ) - 2) * (p : ℝ) - (q : ℝ))) * (((95 : ℝ) / 100) * (p : ℝ) ^ 3) :=
      mul_lt_mul_of_pos_right hCoef (by positivity)
    have hProd2 :
        (((p : ℝ) - 1) * (p : ℝ) * (1 - c / δ ^ 2 - (n : ℝ) ^ (-(2 : ℝ) / 3)) -
          (((p : ℝ) - 2) * (p : ℝ) - (q : ℝ))) * (((95 : ℝ) / 100) * (p : ℝ) ^ 3) ≤
        (((p : ℝ) - 1) * (p : ℝ) * (1 - c / δ ^ 2 - (n : ℝ) ^ (-(2 : ℝ) / 3)) -
          (((p : ℝ) - 2) * (p : ℝ) - (q : ℝ))) * ((m : ℝ) * (p : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hmSqLb hCoefNonneg
    have hHalf : (p : ℝ) ^ 4 / 2 <
        ((58 : ℝ) / 100) * (p : ℝ) * (((95 : ℝ) / 100) * (p : ℝ) ^ 3) := by
      have hp4pos : 0 < (p : ℝ) ^ 4 := by positivity
      nlinarith only [hp4pos]
    linarith only [hBintCardReal, hHalf, hProd1, hProd2]
  have hAdd : (bIntCard : ℝ) + (bExtCard : ℝ) <
      (((p : ℝ) - 1) * (p : ℝ) * ((m : ℝ) * (p : ℝ) ^ 2)) *
        (1 - c / δ ^ 2 - (n : ℝ) ^ (-(2 : ℝ) / 3)) := by
    rw [hBextCardReal]
    linarith only [hIntLt]
  have hDiMul : (((p : ℝ) - 1) * (p : ℝ) * ((m : ℝ) * (p : ℝ) ^ 2)) *
        (1 - c / δ ^ 2 - (n : ℝ) ^ (-(2 : ℝ) / 3)) ≤
      (diCard : ℝ) * (1 - c / δ ^ 2 - (n : ℝ) ^ (-(2 : ℝ) / 3)) :=
    mul_le_mul_of_nonneg_right hDiCardGe hFactorPos.le
  linarith only [hBcardReal, hAdd, hDiMul]

/-! ### 3. Asymptotic Counterexample to the Literal Double-Counting Bound -/

/-- Explicit asymptotic counterexample showing that under all standing and stopping-state
hypotheses of the unrestricted `δ * n^(1/3)`-degree strategy, Breaker's edge count can be
strictly less than `|D_i| * (1 - c / δ^2 - n^(-2/3))` for arbitrarily large `n`. -/
theorem lemma_dangerous_edges_v_counterexample :
    ∃ c δ β : ℝ,
      0 < c ∧ 1 < δ ∧ c * δ < (16 : ℝ) / 100 ∧
      (6 : ℝ) / 10 < β ∧ β < 1 - Real.sqrt (c * δ) ∧
      ∀ N : ℕ, ∃ (n q : ℕ) (M B : Finset (Sym2 (Fin n))),
        N ≤ n ∧
        1 ≤ q ∧
        (q : ℝ) ≤ c * (n : ℝ) ^ ((2 : ℝ) / 3) ∧
        M ⊆ completeEdgeFinset n ∧
        B ⊆ completeEdgeFinset n ∧
        Disjoint M B ∧
        (∀ v : Fin n, (edgeSetToGraph M).degree v ≤ ⌈δ * (n : ℝ) ^ ((1 : ℝ) / 3)⌉₊) ∧
        B.card ≤ q * M.card ∧
        (∀ e ∈ completeEdgeFinset n \ (M ∪ B),
          ¬ IsDegStrategyMove n (δ * (n : ℝ) ^ ((1 : ℝ) / 3)) M B e) ∧
        M ∉ c4WinningFamily n ∧
        M ∈ partialMinDegFamily n β (δ * (n : ℝ) ^ ((1 : ℝ) / 3)) ∧
        (B.card : ℝ) <
          ((indirectlyDeactivated n δ q M B).card : ℝ) *
            (1 - c / δ ^ 2 - (n : ℝ) ^ (-(2 : ℝ) / 3)) := by
  let c : ℝ := (15 : ℝ) / 100
  let δ : ℝ := (101 : ℝ) / 100
  let β : ℝ := (605 : ℝ) / 1000
  have hc0 : 0 < c := by dsimp [c]; norm_num
  have hδ1 : 1 < δ := by dsimp [δ]; norm_num
  have hcδ : c * δ < (16 : ℝ) / 100 := by dsimp [c, δ]; norm_num
  have hβ0 : (6 : ℝ) / 10 < β := by dsimp [β]; norm_num
  have hβ1 : β < 1 - Real.sqrt (c * δ) := by
    have hSq : c * δ < ((39 : ℝ) / 100) ^ 2 := by dsimp [c, δ]; norm_num
    have hRt : Real.sqrt (c * δ) < (39 : ℝ) / 100 := (Real.sqrt_lt' (by norm_num)).mpr hSq
    dsimp [β]
    linarith only [hRt]
  refine ⟨c, δ, β, hc0, hδ1, hcδ, hβ0, hβ1, fun N ↦ ?_⟩
  obtain ⟨p, m, hNp, hp500Nat, hpPrime, _hm1, hnGeP, hr₁Lb, hr₁Ub, hCeilBm⟩ :=
    exists_prime_window N
  let _ : Fact p.Prime := ⟨hpPrime⟩
  let _ : NeZero p := ⟨hpPrime.ne_zero⟩
  have hp500 : (500 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp500Nat
  let n : ℕ := (m + 2) * p ^ 2 - 3 * p
  have hnReal : (n : ℝ) = ((m : ℝ) + 2) * (p : ℝ) ^ 2 - 3 * (p : ℝ) := by
    have hle : 3 * p ≤ (m + 2) * p ^ 2 := by nlinarith only [hp500Nat]
    dsimp [n]
    rw [Nat.cast_sub hle]
    push_cast
    ring
  have hNn : N ≤ n := le_trans hNp hnGeP
  have hnPos : (0 : ℝ) < (n : ℝ) := by
    have hpPos : 0 < p := by omega
    exact_mod_cast lt_of_lt_of_le hpPos hnGeP
  let r₁ : ℝ := (n : ℝ) ^ ((1 : ℝ) / 3)
  have hr₁pos : 0 < r₁ := Real.rpow_pos_of_pos hnPos _
  have hr₁sq : r₁ ^ 2 = (n : ℝ) ^ ((2 : ℝ) / 3) := (rpow_two_thirds_eq_sq hnPos.le).symm
  have hr₁cube : r₁ ^ 3 = (n : ℝ) := rpow_one_third_cube hnPos.le
  have hbmLt : δ * r₁ < (p : ℝ) - (154 : ℝ) / 100 := by
    have h1 := mul_lt_mul_of_pos_left hr₁Ub (by dsimp [δ]; norm_num : 0 < δ)
    dsimp [δ] at h1 ⊢
    linarith only [h1]
  have hnLb : (((p : ℝ) - (191 : ℝ) / 100) / δ) ^ 3 ≤ (n : ℝ) := by
    rw [← hr₁cube]
    exact pow_le_pow_left₀ (by linarith only [hp500]) hr₁Lb 3
  let q : ℕ := ⌊c * (n : ℝ) ^ ((2 : ℝ) / 3)⌋₊
  have hqLe : (q : ℝ) ≤ c * (n : ℝ) ^ ((2 : ℝ) / 3) := Nat.floor_le (by positivity)
  have hqGt : c * (n : ℝ) ^ ((2 : ℝ) / 3) - 1 < (q : ℝ) := by
    have hFl := Nat.lt_floor_add_one (c * (n : ℝ) ^ ((2 : ℝ) / 3))
    change _ < (q : ℝ) + 1 at hFl
    linarith only [hFl]
  have hqGe1 : 1 ≤ q := by
    rw [Nat.le_floor_iff (by positivity), Nat.cast_one, ← hr₁sq]
    have hr₁400 : (400 : ℝ) ≤ r₁ := by
      have hDiv : (400 : ℝ) ≤ ((p : ℝ) - (191 : ℝ) / 100) / δ := by
        dsimp [δ]; linarith only [hp500]
      exact hDiv.trans hr₁Lb
    have h1 : (400 : ℝ) ^ 2 ≤ r₁ ^ 2 := pow_le_pow_left₀ (by norm_num) hr₁400 2
    dsimp [c]
    linarith only [h1]
  have hqLtProd : q ≤ (p - 2) * p := by
    have hReal : (q : ℝ) < (((p - 2) * p : ℕ) : ℝ) := by
      have hCast : (((p - 2) * p : ℕ) : ℝ) = ((p : ℝ) - 2) * (p : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ p)]
        push_cast
        rfl
      have hr₁sqLt : r₁ ^ 2 < (((p : ℝ) - (154 : ℝ) / 100) / δ) ^ 2 :=
        pow_lt_pow_left₀ hr₁Ub hr₁pos.le (by decide : 2 ≠ 0)
      have hcMul := mul_lt_mul_of_pos_left hr₁sqLt hc0
      rw [hr₁sq] at hcMul
      have hP4 := p4_ineq (p : ℝ) hp500
      dsimp only [c, δ] at hqLe hcMul ⊢
      linarith only [hqLe, hcMul, hP4, hCast]
    exact le_of_lt (by exact_mod_cast hReal)
  have hCardEq : Fintype.card (CE2Vert m p) = n := by
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      ZMod.card, card_zmod_ne_zero p, card_zmod_ne_zero_one p]
    dsimp [n]
    have hp2 : 2 ≤ p := by omega
    have hSub : 3 * p ≤ (m + 2) * p ^ 2 := by nlinarith only [hp500Nat]
    zify [hp2, (show 1 ≤ p by omega), hSub]
    ring
  let e : CE2Vert m p ≃ Fin n := Fintype.equivFinOfCardEq hCardEq
  let M : Finset (Sym2 (Fin n)) := embedEdges (ce2Graph m p) e
  have hMsub : M ⊆ completeEdgeFinset n := embedEdges_subset (ce2Graph m p) e
  have hMfree : M ∉ c4WinningFamily n :=
    embedEdges_not_mem_c4 (ce2Graph m p) e ce2Graph_no_common2
  have hDegInl : ∀ (k' : Fin m) (z : Fin p × ZMod p),
      (edgeSetToGraph M).degree (e (.inl (k', z))) = p - 1 := by
    intro k' z
    rw [embedEdges_degree, ce2Graph_degree_inl]
  have hDegA : ∀ (x : {x : ZMod p // x ≠ 0}) (y : ZMod p),
      (edgeSetToGraph M).degree (e (.inr (.inl (x, y)))) = p - 2 := by
    intro x y
    rw [embedEdges_degree, ce2Graph_degree_a]
  have hDegB : ∀ (a : {a : ZMod p // a ≠ 0 ∧ a ≠ 1}) (b' : ZMod p),
      (edgeSetToGraph M).degree (e (.inr (.inr (a, b')))) = p - 1 := by
    intro a b'
    rw [embedEdges_degree, ce2Graph_degree_b]
  have hDegLe : ∀ v : Fin n,
      (edgeSetToGraph M).degree v ≤ ⌈δ * (n : ℝ) ^ ((1 : ℝ) / 3)⌉₊ := by
    intro v
    obtain ⟨w, rfl⟩ := e.surjective v
    rw [show δ * (n : ℝ) ^ ((1 : ℝ) / 3) = ((101 : ℝ) / 100) * (n : ℝ) ^ ((1 : ℝ) / 3) by rfl,
      hCeilBm]
    rcases w with ⟨k', z⟩ | ⟨x, y⟩ | ⟨a, b'⟩
    · rw [hDegInl]
    · rw [hDegA]; omega
    · rw [hDegB]
  have hDegGe : ∀ v : Fin n, p - 2 ≤ (edgeSetToGraph M).degree v := by
    intro v
    obtain ⟨w, rfl⟩ := e.surjective v
    rcases w with ⟨k', z⟩ | ⟨x, y⟩ | ⟨a, b'⟩
    · rw [hDegInl]; omega
    · rw [hDegA]
    · rw [hDegB]; omega
  have hMcardGe : n * (p - 2) ≤ 2 * M.card := by
    rw [embedEdges_twice_card]
    calc n * (p - 2) = Fintype.card (CE2Vert m p) * (p - 2) := by rw [hCardEq]
      _ = ∑ _w : CE2Vert m p, (p - 2) := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ ≤ ∑ w : CE2Vert m p, (ce2Graph m p).degree w := by
          refine Finset.sum_le_sum fun w _ ↦ ?_
          rw [← embedEdges_degree (ce2Graph m p) e w]
          exact hDegGe (e w)
  let AVert := {x : ZMod p // x ≠ 0} × ZMod p
  let BVert := {a : ZMod p // a ≠ 0 ∧ a ≠ 1} × ZMod p
  let SVert := Fin m × (Fin p × ZMod p)
  have hCardAVert : Fintype.card AVert = (p - 1) * p := by
    rw [Fintype.card_prod, card_zmod_ne_zero p, ZMod.card]
  have hCardBVert : Fintype.card BVert = (p - 2) * p := by
    rw [Fintype.card_prod, card_zmod_ne_zero_one p, ZMod.card]
  have hCardSVert : Fintype.card SVert = m * p ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ZMod.card]
    ring
  have hqLeBVert : q ≤ (Finset.univ : Finset BVert).card := by
    rw [Finset.card_univ, hCardBVert]
    exact hqLtProd
  obtain ⟨K, _, hKcard⟩ := Finset.exists_subset_card_eq hqLeBVert
  let embA : AVert → Fin n := fun u ↦ e (.inr (.inl u))
  have hembAInj : Function.Injective embA :=
    fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj (e.injective h))
  let B_int : Finset (Sym2 (Fin n)) := (⊤ : SimpleGraph AVert).edgeFinset.image (Sym2.map embA)
  have hBintCardNat : B_int.card = ((p - 1) * p).choose 2 := by
    rw [Finset.card_image_of_injective _ (Sym2.map.injective hembAInj),
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two, hCardAVert]
  have hBintCardReal : (B_int.card : ℝ) ≤ (p : ℝ) ^ 4 / 2 := by
    have h2 : 2 * B_int.card ≤ p ^ 4 := by
      rw [hBintCardNat]
      have hMul : 2 * ((p - 1) * p).choose 2 = ((p - 1) * p) * ((p - 1) * p - 1) := by
        rw [Nat.choose_two_right,
          Nat.mul_div_cancel' (Nat.even_mul_pred_self ((p - 1) * p)).two_dvd]
      rw [hMul]
      have h1 : (p - 1) * p ≤ p * p := Nat.mul_le_mul_right p (Nat.sub_le p 1)
      have h2 : (p - 1) * p - 1 ≤ p * p := (Nat.sub_le _ 1).trans h1
      calc ((p - 1) * p) * ((p - 1) * p - 1) ≤ (p * p) * (p * p) := Nat.mul_le_mul h1 h2
        _ = p ^ 4 := by ring
    have h2r : (2 : ℝ) * (B_int.card : ℝ) ≤ (p : ℝ) ^ 4 := by exact_mod_cast h2
    linarith only [h2r]
  let B_extMap : BVert × SVert → Sym2 (Fin n) :=
    fun ((a, b'), v) ↦ s(e (.inr (.inr (a, b' - (v.2.1.1 : ZMod p)))), e (.inl v))
  have hBextInj : Function.Injective B_extMap := by
    rintro ⟨⟨a₁, b₁⟩, v₁⟩ ⟨⟨a₂, b₂⟩, v₂⟩ hEq
    dsimp [B_extMap] at hEq
    rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hv : v₁ = v₂ := Sum.inl.inj (e.injective h2)
      subst hv
      have hu := Prod.ext_iff.mp (Sum.inr.inj (Sum.inr.inj (e.injective h1)))
      have hb : b₁ = b₂ := sub_left_inj.mp hu.2
      exact Prod.ext (Prod.ext hu.1 hb) rfl
    · exact absurd (e.injective h1) (by simp)
  let B_ext : Finset (Sym2 (Fin n)) :=
    ((Finset.univ \ K) ×ˢ (Finset.univ : Finset SVert)).image B_extMap
  have hBextCardNat : B_ext.card = ((p - 2) * p - q) * (m * p ^ 2) := by
    rw [Finset.card_image_of_injective _ hBextInj, Finset.card_product,
      Finset.card_sdiff_of_subset (Finset.subset_univ K), Finset.card_univ, Finset.card_univ,
      hCardBVert, hCardSVert, hKcard]
  have hBextCardReal :
      (B_ext.card : ℝ) = (((p : ℝ) - 2) * (p : ℝ) - (q : ℝ)) * ((m : ℝ) * (p : ℝ) ^ 2) := by
    rw [hBextCardNat, Nat.cast_mul, Nat.cast_sub hqLtProd, Nat.cast_mul,
      Nat.cast_sub (by omega : 2 ≤ p)]
    push_cast
    rfl
  let B : Finset (Sym2 (Fin n)) := B_int ∪ B_ext
  have hBsub : B ⊆ completeEdgeFinset n := by
    intro f hf
    rcases Finset.mem_union.mp hf with hfInt | hfExt
    · rcases Finset.mem_image.mp hfInt with ⟨f', hf', rfl⟩
      induction f' using Sym2.ind with
      | _ u₁ u₂ =>
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
          SimpleGraph.top_adj] at hf'
        exact mk_mem_completeEdgeFinset.mpr (fun h ↦ hf' (hembAInj h))
    · rcases Finset.mem_image.mp hfExt with ⟨⟨⟨a, b'⟩, v⟩, _, rfl⟩
      exact mk_mem_completeEdgeFinset.mpr (fun h ↦ by cases e.injective h)
  have hDisj : Disjoint M B := by
    rw [Finset.disjoint_left]
    intro f hfM hfB
    rcases Finset.mem_union.mp hfB with hfInt | hfExt
    · rcases Finset.mem_image.mp hfInt with ⟨f', hf', rfl⟩
      induction f' using Sym2.ind with
      | _ u₁ u₂ =>
        rcases u₁ with ⟨x₁, y₁⟩
        have hadj : (edgeSetToGraph M).Adj (embA (x₁, y₁)) (embA u₂) :=
          (edgeSetToGraph_adj_iff_mem hMsub).mpr hfM
        rw [embedEdges_adj_iff, ce2Graph_adj_a_iff] at hadj
        rcases hadj with ⟨_, hEq⟩
        cases hEq
    · rcases Finset.mem_image.mp hfExt with ⟨⟨⟨a, b'⟩, v⟩, _, rfl⟩
      have hadj : (edgeSetToGraph M).Adj
          (e (.inr (.inr (a, b' - (v.2.1.1 : ZMod p))))) (e (.inl v)) :=
        (edgeSetToGraph_adj_iff_mem hMsub).mpr hfM
      rw [embedEdges_adj_iff, ce2Graph_adj_b_iff] at hadj
      rcases hadj with ⟨_, hEq⟩
      cases hEq
  have hBcardReal : (B.card : ℝ) ≤ (B_int.card : ℝ) + (B_ext.card : ℝ) := by
    exact_mod_cast Finset.card_union_le B_int B_ext
  have hMreal : (n : ℝ) * ((p : ℝ) - 2) ≤ 2 * (M.card : ℝ) := by
    have hSub : ((p - 2 : ℕ) : ℝ) = (p : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ p)]; norm_num
    rw [← hSub]
    exact_mod_cast hMcardGe
  have hBcardLeQM : B.card ≤ q * M.card :=
    b_card_le_qm_arith hp500 hnReal hnPos hnLb hqGt hr₁Lb hBintCardReal hBextCardReal
      hBcardReal hMreal
  have hp1Real : ((p - 1 : ℕ) : ℝ) + 1 = (p : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ p)
  have hBmLtP1 : δ * r₁ < ((p - 1 : ℕ) : ℝ) := by
    rw [eq_sub_of_add_eq hp1Real]
    exact hbmLt.trans (sub_lt_sub_left (by norm_num) (p : ℝ))
  have hStop : ∀ e' ∈ completeEdgeFinset n \ (M ∪ B),
      ¬ IsDegStrategyMove n (δ * (n : ℝ) ^ ((1 : ℝ) / 3)) M B e' := by
    intro e' heComp heMove
    rcases (isDegStrategyMove_iff.mp heMove) with ⟨_, hDegEnd⟩
    induction e' using Sym2.ind with
    | _ u v =>
      have huNotMem : u ≠ v := mk_mem_completeEdgeFinset.mp (Finset.mem_sdiff.mp heComp).1
      obtain ⟨wu, rfl⟩ := e.surjective u
      obtain ⟨wv, rfl⟩ := e.surjective v
      have hDegU := hDegEnd (e wu) (Sym2.mem_mk_left _ _)
      have hDegV := hDegEnd (e wv) (Sym2.mem_mk_right _ _)
      have hNotFull : ∀ w : CE2Vert m p,
          ((edgeSetToGraph M).degree (e w) : ℝ) < δ * r₁ → ∃ u : AVert, w = .inr (.inl u) := by
        intro w hw
        rcases w with ⟨k', z⟩ | u | ⟨a, b'⟩
        · exfalso
          rw [hDegInl] at hw
          linarith only [hw, hBmLtP1]
        · exact ⟨u, rfl⟩
        · exfalso
          rw [hDegB] at hw
          linarith only [hw, hBmLtP1]
      obtain ⟨ua, rfl⟩ := hNotFull wu hDegU
      obtain ⟨va, rfl⟩ := hNotFull wv hDegV
      have huvA : ua ≠ va := fun h ↦ huNotMem (congrArg embA h)
      have hMemInt : s(embA ua, embA va) ∈ B_int := by
        refine Finset.mem_image.mpr ⟨s(ua, va), ?_, rfl⟩
        simp [huvA]
      have hMemB : s(e (.inr (.inl ua)), e (.inr (.inl va))) ∈ B :=
        Finset.mem_union_left _ hMemInt
      exact (Finset.mem_sdiff.mp heComp).2 (Finset.mem_union_right _ hMemB)
  have hPMD : M ∈ partialMinDegFamily n β (δ * (n : ℝ) ^ ((1 : ℝ) / 3)) := by
    let X : Finset (Fin n) :=
      (Finset.univ : Finset SVert).image (fun z ↦ e (.inl z)) ∪
        (Finset.univ : Finset BVert).image (fun z ↦ e (.inr (.inr z)))
    have hDisjX : Disjoint
        ((Finset.univ : Finset SVert).image (fun z ↦ e (.inl z)))
        ((Finset.univ : Finset BVert).image (fun z ↦ e (.inr (.inr z)))) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      rcases Finset.mem_image.mp hw1 with ⟨z₁, _, rfl⟩
      rcases Finset.mem_image.mp hw2 with ⟨z₂, _, hEq⟩
      cases e.injective hEq
    have hXcardNat : X.card = n - (p - 1) * p := by
      rw [Finset.card_union_of_disjoint hDisjX,
        Finset.card_image_of_injective _ (fun _ _ h ↦ Sum.inl.inj (e.injective h)),
        Finset.card_image_of_injective _ (fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj (e.injective h))),
        Finset.card_univ, Finset.card_univ, hCardSVert, hCardBVert]
      dsimp [n]
      have h2 : 3 * p ≤ (m + 2) * p ^ 2 := by nlinarith only [hp500Nat]
      have h3 : (p - 1) * p ≤ (m + 2) * p ^ 2 - 3 * p := by
        have hSub1 : (p - 1) * p + 3 * p ≤ 2 * p ^ 2 := by
          have hpp : (p - 1) * p ≤ p * p := Nat.mul_le_mul_right p (Nat.sub_le p 1)
          have h3p : 3 * p ≤ p * p := by nlinarith only [hp500Nat]
          linarith only [hpp, h3p, show 2 * p ^ 2 = p * p + p * p by ring]
        have h2m : 2 * p ^ 2 ≤ (m + 2) * p ^ 2 := Nat.mul_le_mul_right _ (by omega)
        omega
      zify [show 1 ≤ p by omega, show 2 ≤ p by omega, h2, h3]
      ring
    refine mem_partialMinDegFamily.mpr ⟨X, ?_, fun w hw ↦ ?_⟩
    · have hSubNat : (p - 1) * p ≤ n := by
        have hpp : (p - 1) * p ≤ p ^ 2 :=
          (Nat.mul_le_mul_right p (Nat.sub_le p 1)).trans_eq (sq p).symm
        have hp2n : p ^ 2 ≤ n := by
          dsimp [n]
          have h1 : p ^ 2 + 3 * p ≤ 2 * p ^ 2 := by nlinarith only [hp500Nat]
          have h2 : 2 * p ^ 2 ≤ (m + 2) * p ^ 2 := Nat.mul_le_mul_right _ (by omega)
          omega
        exact hpp.trans hp2n
      have hXreal : (X.card : ℝ) = (n : ℝ) - ((p : ℝ) - 1) * (p : ℝ) := by
        rw [hXcardNat, Nat.cast_sub hSubNat, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p)]
        push_cast
        rfl
      rw [hXreal]
      have hβ0' : 0 ≤ 1 - β := by linarith only [hβ1, Real.sqrt_nonneg (c * δ)]
      have h1 : (1 - β) * (((p : ℝ) - (191 : ℝ) / 100) / δ) ^ 3 ≤ (1 - β) * (n : ℝ) :=
        mul_le_mul_of_nonneg_left hnLb hβ0'
      have hP5 := p5_ineq (p : ℝ) hp500
      dsimp only [β, δ] at h1 ⊢
      linarith only [h1, hP5]
    · rcases Finset.mem_union.mp hw with hw1 | hw2
      · rcases Finset.mem_image.mp hw1 with ⟨⟨k', z⟩, _, rfl⟩
        rw [hDegInl]
        exact le_of_lt hBmLtP1
      · rcases Finset.mem_image.mp hw2 with ⟨⟨a, b'⟩, _, rfl⟩
        rw [hDegB]
        exact le_of_lt hBmLtP1
  let diMap : AVert × SVert → Sym2 (Fin n) := fun (u, v) ↦ s(e (.inr (.inl u)), e (.inl v))
  have hDiInj : Function.Injective diMap := by
    rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ hEq
    dsimp [diMap] at hEq
    rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext (Sum.inl.inj (Sum.inr.inj (e.injective h1))) (Sum.inl.inj (e.injective h2))
    · exact absurd (e.injective h1) (by simp)
  let DiSub : Finset (Sym2 (Fin n)) := (Finset.univ : Finset (AVert × SVert)).image diMap
  have hDiSubCard : DiSub.card = (p - 1) * p * (m * p ^ 2) := by
    rw [Finset.card_image_of_injective _ hDiInj, Finset.card_univ, Fintype.card_prod,
      hCardAVert, hCardSVert]
  have hDiSub : DiSub ⊆ indirectlyDeactivated n δ q M B := by
    intro f hf
    rcases Finset.mem_image.mp hf with ⟨⟨⟨x, y⟩, ⟨k', ⟨xS, yS⟩⟩⟩, _, rfl⟩
    dsimp [diMap]
    have he'Comp : s(e (.inr (.inl (x, y))), e (.inl (k', (xS, yS)))) ∈ completeEdgeFinset n :=
      mk_mem_completeEdgeFinset.mpr (fun h ↦ by cases e.injective h)
    have he'NotM : s(e (.inr (.inl (x, y))), e (.inl (k', (xS, yS)))) ∉ M := by
      intro hMem
      have hadj : (edgeSetToGraph M).Adj (e (.inr (.inl (x, y)))) (e (.inl (k', (xS, yS)))) :=
        (edgeSetToGraph_adj_iff_mem hMsub).mpr hMem
      rw [embedEdges_adj_iff, ce2Graph_adj_a_iff] at hadj
      rcases hadj with ⟨_, hEq⟩
      cases hEq
    have hThEq := card_threats_eq_of_not_mem_c4 hMsub hMfree
      (mk_mem_completeEdgeFinset.mp he'Comp)
    have hCommon := card_inter_neighborFinset_le_one_of_not_mem_c4 hMfree
      (mk_mem_completeEdgeFinset.mp he'Comp)
    simp only [he'NotM, ↓reduceIte, Nat.sub_zero] at hThEq
    rw [hDegA, hDegInl] at hThEq
    have hThDanger : δ ^ 2 * (n : ℝ) ^ ((2 : ℝ) / 3) - 1 ≤
        ((threats M s(e (.inr (.inl (x, y))), e (.inl (k', (xS, yS))))).card : ℝ) := by
      have hNat : (p - 2) * (p - 1) - 1 ≤
          (threats M s(e (.inr (.inl (x, y))), e (.inl (k', (xS, yS))))).card := by
        rw [hThEq]
        exact Nat.sub_le_sub_left hCommon _
      have hReal1 : ((p : ℝ) - 2) * ((p : ℝ) - 1) - 1 ≤
          ((threats M s(e (.inr (.inl (x, y))), e (.inl (k', (xS, yS))))).card : ℝ) := by
        have hSub1 : 1 ≤ (p - 2) * (p - 1) := Nat.mul_pos (by omega) (by omega)
        have hCast : (((p - 2) * (p - 1) - 1 : ℕ) : ℝ) = ((p : ℝ) - 2) * ((p : ℝ) - 1) - 1 := by
          rw [Nat.cast_sub hSub1, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ p),
            Nat.cast_sub (by omega : 1 ≤ p)]
          push_cast
          norm_num
        rw [← hCast]
        exact_mod_cast hNat
      have hSqLt : δ ^ 2 * (n : ℝ) ^ ((2 : ℝ) / 3) < ((p : ℝ) - (154 : ℝ) / 100) ^ 2 := by
        rw [← hr₁sq, ← mul_pow]
        exact pow_lt_pow_left₀ hbmLt (by dsimp [δ]; positivity) (by decide : 2 ≠ 0)
      have hP9 := p9_ineq (p : ℝ) hp500
      linarith only [hSqLt, hP9, hReal1]
    have he'D : s(e (.inr (.inl (x, y))), e (.inl (k', (xS, yS)))) ∈ dangerousEdges n δ M :=
      mem_dangerousEdges.mpr ⟨he'Comp, hThDanger⟩
    let putBack : BVert → Sym2 (Fin n) := fun (a, b') ↦
      let xv : ZMod p := b' - (y - a.1 * x.1)
      s(e (.inr (.inr (a, y - a.1 * x.1))),
        e (.inl (k', (⟨xv.val, ZMod.val_lt xv⟩, (xS.1 : ZMod p) * xv - yS))))
    have hThSub : threats M s(e (.inr (.inl (x, y))), e (.inl (k', (xS, yS)))) \ B ⊆
        K.image putBack := by
      intro f hf
      rcases Finset.mem_sdiff.mp hf with ⟨hfTh, hfNotB⟩
      rcases mem_threats_mk.mp hfTh with ⟨_, _, w₁, w₂, rfl, hAdj1, hAdj2⟩
      obtain ⟨v₁, rfl⟩ := e.surjective w₁
      obtain ⟨v₂, rfl⟩ := e.surjective w₂
      rw [embedEdges_adj_iff] at hAdj1 hAdj2
      rcases ce2Graph_adj_a_iff.mp hAdj1 with ⟨a, rfl⟩
      rcases ce2Graph_adj_inl_iff.mp hAdj2 with ⟨⟨x₀, y₀⟩, rfl, hPF⟩
      rw [primeFieldGraph_adj] at hPF
      let b' : ZMod p := (y - a.1 * x.1) + (x₀.1 : ZMod p)
      have hb'K : (a, b') ∈ K := by
        by_contra hb'Not
        have hMemExt : B_extMap ((a, b'), (k', (x₀, y₀))) ∈ B_ext :=
          Finset.mem_image.mpr ⟨((a, b'), (k', (x₀, y₀))),
            Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hb'Not⟩,
              Finset.mem_univ _⟩, rfl⟩
        have hEqf : B_extMap ((a, b'), (k', (x₀, y₀))) =
            s(e (.inr (.inr (a, y - a.1 * x.1))), e (.inl (k', (x₀, y₀)))) := by
          dsimp [B_extMap]
          rw [show b' - (x₀.1 : ZMod p) = y - a.1 * x.1 by dsimp [b']; ring]
        exact hfNotB (Finset.mem_union_right _ (hEqf ▸ hMemExt))
      have hPutEq : putBack (a, b') =
          s(e (.inr (.inr (a, y - a.1 * x.1))), e (.inl (k', (x₀, y₀)))) := by
        have hxv : b' - (y - a.1 * x.1) = (x₀.1 : ZMod p) := by dsimp [b']; ring
        have hx₀ : (⟨((x₀.1 : ZMod p)).val, ZMod.val_lt _⟩ : Fin p) = x₀ :=
          Fin.ext (ZMod.val_natCast_of_lt x₀.isLt)
        have hy₀ : (xS.1 : ZMod p) * (x₀.1 : ZMod p) - yS = y₀ :=
          (eq_sub_of_add_eq' hPF.2).symm
        dsimp [putBack]
        rw [hxv, hx₀, hy₀]
      exact Finset.mem_image.mpr ⟨(a, b'), hb'K, hPutEq⟩
    have hThCard : (threats M s(e (.inr (.inl (x, y))), e (.inl (k', (xS, yS)))) \ B).card ≤ q :=
      (Finset.card_le_card hThSub).trans (Finset.card_image_le.trans hKcard.le)
    exact mem_indirectlyDeactivated.mpr ⟨he'D, hThCard⟩
  have hDiCardGe : (((p : ℝ) - 1) * (p : ℝ)) * ((m : ℝ) * (p : ℝ) ^ 2) ≤
      ((indirectlyDeactivated n δ q M B).card : ℝ) := by
    have hNat : (p - 1) * p * (m * p ^ 2) ≤ (indirectlyDeactivated n δ q M B).card := by
      rw [← hDiSubCard]
      exact Finset.card_le_card hDiSub
    have hReal : (((p - 1) * p * (m * p ^ 2) : ℕ) : ℝ) ≤
        ((indirectlyDeactivated n δ q M B).card : ℝ) := by exact_mod_cast hNat
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p)] at hReal
    push_cast at hReal
    exact hReal
  have hFinal :=
    final_gap_arith hp500 hnReal hnPos hnLb hr₁Lb hqGt hBintCardReal hBextCardReal
      hBcardReal hDiCardGe
  exact ⟨n, q, M, B, hNn, hqGe1, hqLe, hMsub, hBsub, hDisj, hDegLe, hBcardLeQM,
    hStop, hMfree, hPMD, hFinal⟩

end Papers.arxiv_2405_04462
