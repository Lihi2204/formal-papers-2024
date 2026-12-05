module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Raptis, "On the intimate association
   between even binary palindromic words and the Collatz-Hailstone iterations", arXiv:2408.00805
   (v1), https://arxiv.org/abs/2408.00805, DOI: https://doi.org/10.13140/RG.2.2.11363.36643.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.Nat.Palindrome
public import Papers.arxiv_2408_00805.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mersenne Intervals, Fixed-Length Binary Reflections, and TZS Sorting

This module formalizes Sections 3.1 and 3.2 (through Proposition 1 and Eq. (7)) of T. Raptis,
*On the intimate association between even binary palindromic words and the Collatz-Hailstone
iterations* (`arXiv:2408.00805v1`).

## Main declarations

- `Papers.arxiv_2408_00805.mersenne`, `Papers.arxiv_2408_00805.mersenneRange`:
  Mersenne numbers $M(L) = 2^L - 1$ and Mersenne intervals $s(L) = [0, 2^L - 1]$.
- `Papers.arxiv_2408_00805.BitWord`, `Papers.arxiv_2408_00805.encodeWord`,
  `Papers.arxiv_2408_00805.decodeWord`, `Papers.arxiv_2408_00805.bitWordEquiv`,
  `Papers.arxiv_2408_00805.patternMatrixEntry`:
  fixed-length binary words of length $L$, polynomial encoding/decoding bijection
  $S_L \simeq s(L)$, and the $L \times 2^L$ lexicographic bit-pattern matrix $S_{i,j}(L)$
  (Eq. (5)).
- `Papers.arxiv_2408_00805.reflect`, `Papers.arxiv_2408_00805.reflectEquiv`,
  `Papers.arxiv_2408_00805.bitComplement`, `Papers.arxiv_2408_00805.leadingZeros`,
  `Papers.arxiv_2408_00805.reflectList`:
  fixed-length binary reflection operator $\mathcal{R}_L$ (instantiated via `Nat.digitRev 2 L`),
  involutory permutation on $s(L)$, concatenation antihomomorphism, recursive scaling list
  generation $r(s(L))$, bitwise $2$-complement, and leading-zero count $L - l_2(x)$.
- `Papers.arxiv_2408_00805.bitLen_add_tzs_reflect`,
  `Papers.arxiv_2408_00805.bitLen_reflect_add_tzs`:
  the reflection duality identities
  $l_2(x) + t(\mathcal{R}_L(x)) = l_2(\mathcal{R}_L(x)) + t(x) = L$ for $1 \le x < 2^L$
  (Eq. (7)).
- `Papers.arxiv_2408_00805.tzs_reflect_perm`,
  `Papers.arxiv_2408_00805.tzs_reflect_antitoneOn`,
  `Papers.arxiv_2408_00805.tzs_reflect_pairwise_ge`:
  Proposition 1, proving that $(t \circ \mathcal{R}_L)$ is a permutation of $t$ over $s(L)$
  and is sorted in non-increasing order over $1 \le n < 2^L$.

## Source correspondence

- `Raptis-HailstoneV3-2024.tex` (`Sections 3.1–3.2`, lines 180–521):
  - Lines 191–232: Mersenne number $M(L)$, Mersenne interval $s(L)$, encoding $p(w)$, and
    decoding $p^{-1}$.
  - Lines 247–281 & Eq. (5): recursive interval doubling $\delta s(L)$ and lexicographic bit
    matrix $S_{i,j}(L) = \lfloor j / 2^i \rfloor \bmod 2$.
  - Lines 364–420: fixed-length reflector $\mathcal{R}_L$, involutory permutation property on
    $s(L)$, concatenation antihomomorphism, and iterative list concatenation $r(s(L+1))$.
  - Lines 457–459: leading zeros $c_m(n) = L - l_2(n)$.
  - Proposition 1 (lines 468–475): sorting permutation property of $t \circ \mathcal{R}_L$.
  - Eq. (7) (lines 516–520): $l_2(x) + t(\mathcal{R}_L(x)) = l_2(\mathcal{R}_L(x)) + t(x) = L$.

## Formalization notes

- In `Raptis-HailstoneV3-2024.tex` line 407 (`arXiv:2408.00805v1`), the concatenation
  antihomomorphism writes $\mathcal{R}_L(|x| + |y| 2^L)$ on the left-hand side for the
  length-$2L$ concatenation of two length-$L$ words; the exact outer reflection length is
  $L_1 + L_2$ (`reflect_add_two_pow_mul`).
- In Proposition 1 (lines 468–475), `tzs_reflect_perm` proves the permutation property over
  all of $s(L) = \mathrm{range}(2^L)$, while the non-increasing order (`tzs_reflect_antitoneOn`,
  `tzs_reflect_pairwise_ge`) restricts to $1 \le n < 2^L$ (excluding $n = 0$, where
  $t(\mathcal{R}_L(0)) = 0$).
- In Eq. (7) (line 517), $l_2(x) + t(\mathcal{R}_L(x)) = L$ holds for all $1 \le x < 2^L$,
  excluding $x = 0$ where $l_2(0) = t(0) = 0$. See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2408_00805

open Finset

/-! ### 1. Mersenne Intervals, Fixed-Length Binary Words, and Pattern Matrix $S_L$ -/

/-- The $L$-th Mersenne number $M(L) = 2^L - 1$ (line 191 of `arXiv:2408.00805v1`). -/
def mersenne (L : ℕ) : ℕ :=
  2 ^ L - 1

/-- Definitional unfolding of `mersenne`. -/
lemma mersenne_def (L : ℕ) : mersenne L = 2 ^ L - 1 :=
  rfl

/-- The Mersenne interval $s(L) = \{0, 1, \dots, 2^L - 1\}$ represented as
`Finset.range (2 ^ L)`. -/
def mersenneRange (L : ℕ) : Finset ℕ :=
  Finset.range (2 ^ L)

/-- Definitional unfolding of `mersenneRange`. -/
lemma mersenneRange_def (L : ℕ) : mersenneRange L = Finset.range (2 ^ L) :=
  rfl

@[simp, grind =]
theorem mem_mersenneRange {L x : ℕ} : x ∈ mersenneRange L ↔ x < 2 ^ L := by
  simp [mersenneRange_def]

/-- Self-similar doubling $\delta s(L) \to s(L + 1) = s(L) \cup (s(L) + 2^L)$ (line 247). -/
theorem mersenneRange_succ (L : ℕ) :
    mersenneRange (L + 1) = mersenneRange L ∪ (mersenneRange L).image (· + 2 ^ L) := by
  ext x
  simp only [mem_mersenneRange, mem_union, mem_image, pow_succ']
  constructor
  · intro hx
    by_cases hlt : x < 2 ^ L
    · exact Or.inl hlt
    · exact Or.inr ⟨x - 2 ^ L, by omega, by omega⟩
  · rintro (hlt | ⟨y, hy, rfl⟩) <;> omega

/-- Fixed-length binary words of length $L$: elements of $S_L = \{0, 1\}^L$. -/
abbrev BitWord (L : ℕ) : Type :=
  Fin L → Bool

/-- Polynomial binary encoding $p_L(w) = \sum_{i=0}^{L-1} a_i 2^i$ (line 224). -/
def encodeWord {L : ℕ} (w : BitWord L) : ℕ :=
  ∑ i ∈ univ, if w i then 2 ^ (i : ℕ) else 0

/-- Definitional unfolding of `encodeWord`. -/
lemma encodeWord_def {L : ℕ} (w : BitWord L) :
    encodeWord w = ∑ i ∈ univ, if w i then 2 ^ (i : ℕ) else 0 :=
  rfl

/-- Binary decoding $p_L^{-1}(x)$ extracting the lowest $L$ bits of `x` (line 230). -/
def decodeWord (L x : ℕ) : BitWord L :=
  fun i : Fin L ↦ decide ((x / 2 ^ (i : ℕ)) % 2 = 1)

/-- Definitional unfolding of `decodeWord`. -/
lemma decodeWord_def (L x : ℕ) :
    decodeWord L x = fun i : Fin L ↦ decide ((x / 2 ^ (i : ℕ)) % 2 = 1) :=
  rfl

private theorem testBit_eq_decide_div_pow_mod (x i : ℕ) :
    x.testBit i = decide ((x / 2 ^ i) % 2 = 1) := by
  induction i generalizing x with
  | zero =>
    simp [Nat.testBit_zero]
  | succ i ih =>
    rw [Nat.testBit_succ, ih (x / 2), Nat.div_div_eq_div_mul, pow_succ']

/-- Every encoded length-$L$ binary word satisfies `encodeWord w < 2 ^ L`. -/
theorem encodeWord_lt {L : ℕ} (w : BitWord L) : encodeWord w < 2 ^ L := by
  induction L with
  | zero =>
    simp [encodeWord_def]
  | succ L ih =>
    rw [encodeWord_def, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hhead : encodeWord (fun i : Fin L ↦ w i.castSucc) < 2 ^ L :=
      ih (fun i ↦ w i.castSucc)
    rw [encodeWord_def] at hhead
    have hlast : (if w (Fin.last L) then 2 ^ L else 0) ≤ 2 ^ L := by
      split_ifs <;> simp
    rw [pow_succ']
    omega

/-- Bit `j` of `encodeWord w` recovers `w j` for every `j : Fin L`. -/
theorem testBit_encodeWord {L : ℕ} (w : BitWord L) (j : Fin L) :
    (encodeWord w).testBit (j : ℕ) = w j := by
  induction L with
  | zero => exact Fin.elim0 j
  | succ L ih =>
    rw [encodeWord_def, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    set lo := encodeWord (fun i : Fin L ↦ w i.castSucc)
    have hlo : lo < 2 ^ L := encodeWord_lt _
    have hlo_eq : (∑ i : Fin L, if w i.castSucc then 2 ^ (i : ℕ) else 0) = lo := rfl
    rw [hlo_eq]
    refine Fin.lastCases ?_ ?_ j
    · simp only [Fin.val_last]
      by_cases hlast : w (Fin.last L) = true
      · simp only [hlast, ↓reduceIte, testBit_eq_decide_div_pow_mod]
        have hdiv : (lo + 2 ^ L) / 2 ^ L = 1 := by
          rw [Nat.add_div_right _ (pow_pos (by omega) L), Nat.div_eq_of_lt hlo]
        simp [hdiv]
      · have hf : w (Fin.last L) = false := Bool.eq_false_iff.mpr hlast
        simp only [hf, Bool.false_eq_true, ↓reduceIte, add_zero, testBit_eq_decide_div_pow_mod]
        rw [Nat.div_eq_of_lt hlo]
        decide
    · intro i
      simp only [Fin.val_castSucc]
      have hih : lo.testBit (i : ℕ) = w i.castSucc := ih (fun k : Fin L ↦ w k.castSucc) i
      by_cases hlast : w (Fin.last L) = true
      · simp only [hlast, ↓reduceIte, testBit_eq_decide_div_pow_mod] at hih ⊢
        have hpowL : 2 ^ L = 2 ^ (L - 1 - (i : ℕ) + 1) * 2 ^ (i : ℕ) := by
          rw [← pow_add]
          congr 1
          omega
        have hdiv : (lo + 2 ^ L) / 2 ^ (i : ℕ) =
            lo / 2 ^ (i : ℕ) + 2 ^ (L - 1 - (i : ℕ) + 1) := by
          rw [hpowL, Nat.add_mul_div_right _ _ (pow_pos (by omega) _)]
        have hmod : (lo / 2 ^ (i : ℕ) + 2 ^ (L - 1 - (i : ℕ) + 1)) % 2 =
            lo / 2 ^ (i : ℕ) % 2 := by
          rw [pow_succ', Nat.add_mul_mod_self_left]
        rw [hdiv, hmod, ← hih]
      · have hf : w (Fin.last L) = false := Bool.eq_false_iff.mpr hlast
        simp only [hf, Bool.false_eq_true, ↓reduceIte, add_zero]
        exact hih

/-- Encoding after decoding recovers `x` whenever `x < 2 ^ L`. -/
theorem encodeWord_decodeWord {L x : ℕ} (hx : x < 2 ^ L) :
    encodeWord (decodeWord L x) = x := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < L
  · have h := testBit_encodeWord (decodeWord L x) ⟨i, hi⟩
    simpa [testBit_eq_decide_div_pow_mod, decodeWord] using h
  · have hge : L ≤ i := Nat.not_lt.mp hi
    have hlt1 : encodeWord (decodeWord L x) < 2 ^ i :=
      lt_of_lt_of_le (encodeWord_lt _) (Nat.pow_le_pow_right (by omega) hge)
    have hlt2 : x < 2 ^ i :=
      lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hge)
    rw [Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2]

/-- Decoding after encoding is the identity on `BitWord L`. -/
theorem decodeWord_encodeWord {L : ℕ} (w : BitWord L) :
    decodeWord L (encodeWord w) = w := by
  funext j
  have h := testBit_encodeWord w j
  dsimp only [decodeWord]
  rw [← testBit_eq_decide_div_pow_mod]
  exact h

/-- Explicit $1$-$1$ correspondence `BitWord L ≃ Fin (2 ^ L)` between length-$L$ binary patterns
$S_L$ and the Mersenne interval $s(L)$ (lines 199–232). -/
def bitWordEquiv (L : ℕ) : BitWord L ≃ Fin (2 ^ L) where
  toFun w := ⟨encodeWord w, encodeWord_lt w⟩
  invFun n := decodeWord L n.1
  left_inv w := decodeWord_encodeWord w
  right_inv n := Fin.ext (encodeWord_decodeWord n.2)

/-- Entry $(i, j)$ of the lexicographically ordered $L \times 2^L$ pattern matrix $S_L$
(Eq. (5), line 278 of `arXiv:2408.00805v1`). -/
def patternMatrixEntry (i j : ℕ) : ℕ :=
  (j / 2 ^ i) % 2

/-- Definitional unfolding of `patternMatrixEntry`. -/
lemma patternMatrixEntry_def (i j : ℕ) : patternMatrixEntry i j = (j / 2 ^ i) % 2 :=
  rfl

/-- Equivalence of `patternMatrixEntry i j` with bitwise AND `(j &&& 2 ^ i) / 2 ^ i` (Eq. (5)). -/
theorem patternMatrixEntry_eq_and_div (i j : ℕ) :
    patternMatrixEntry i j = (j &&& 2 ^ i) / 2 ^ i := by
  rw [patternMatrixEntry_def, Nat.and_two_pow, testBit_eq_decide_div_pow_mod]
  rcases Nat.mod_two_eq_zero_or_one (j / 2 ^ i) with h0 | h1
  · simp [h0]
  · simp [h1, Nat.div_self (pow_pos zero_lt_two i)]

/-! ### 2. Fixed-Length Reflection Operator $\mathcal{R}_L$, Scaling Laws, and Complement -/

/-- The fixed-length binary reflection operator $\mathcal{R}_L(x)$ on $s(L)$ (line 392 of
`arXiv:2408.00805v1`), instantiated directly via `PaperLib.Data.Nat.Palindrome`'s
`Nat.digitRev 2 L x`. -/
def reflect (L x : ℕ) : ℕ :=
  Nat.digitRev 2 L x

/-- Definitional unfolding of `reflect`. -/
lemma reflect_def (L x : ℕ) : reflect L x = Nat.digitRev 2 L x :=
  rfl

/-- Sum formula for `reflect L x`. -/
theorem reflect_eq_sum (L x : ℕ) :
    reflect L x = ∑ i ∈ range L, (x / 2 ^ (L - 1 - i) % 2) * 2 ^ i := by
  rw [reflect_def, Nat.digitRev_def]

@[simp, grind =]
theorem reflect_zero_width (x : ℕ) : reflect 0 x = 0 := by
  rw [reflect_def, Nat.digitRev_zero_width]

@[simp, grind =]
theorem reflect_zero (L : ℕ) : reflect L 0 = 0 := by
  rw [reflect_def, Nat.digitRev_zero_val]

/-- Every reflected value lies strictly below $2^L$: $\mathcal{R}_L(x) \in s(L)$. -/
theorem reflect_lt (L x : ℕ) : reflect L x < 2 ^ L := by
  rw [reflect_def]
  exact Nat.digitRev_lt (by omega) L x

/-- Reflection is an involution on $s(L)$: $\mathcal{R}_L(\mathcal{R}_L(x)) = x$ for
$x < 2^L$ (lines 367–399). -/
theorem reflect_involutive {L x : ℕ} (hx : x < 2 ^ L) : reflect L (reflect L x) = x := by
  rw [reflect_def, reflect_def]
  exact Nat.digitRev_digitRev (by omega) hx

/-- Involutory permutation `Fin (2 ^ L) ≃ Fin (2 ^ L)` induced by `reflect L` on $s(L)$. -/
def reflectEquiv (L : ℕ) : Fin (2 ^ L) ≃ Fin (2 ^ L) where
  toFun x := ⟨reflect L x.1, reflect_lt L x.1⟩
  invFun x := ⟨reflect L x.1, reflect_lt L x.1⟩
  left_inv x := Fin.ext (reflect_involutive x.2)
  right_inv x := Fin.ext (reflect_involutive x.2)

/-- Bit extraction of `reflect L x`: bit $i$ of $\mathcal{R}_L(x)$ is bit $L - 1 - i$ of $x$. -/
theorem div_two_pow_mod_reflect (L x i : ℕ) :
    reflect L x / 2 ^ i % 2 = if i < L then x / 2 ^ (L - 1 - i) % 2 else 0 := by
  rw [reflect_def]
  exact Nat.div_pow_mod_digitRev (by omega) L x i

/-- Reflection of $1$ in width $L \ge 1$: $\mathcal{R}_L(1) = 2^{L - 1}$. -/
theorem reflect_one {L : ℕ} (hL : 1 ≤ L) : reflect L 1 = 2 ^ (L - 1) := by
  rw [reflect_eq_sum, Finset.sum_eq_single (L - 1)]
  · simp
  · intro i hi hne
    have hi' : i < L := mem_range.mp hi
    have hgt : 1 ≤ L - 1 - i := by omega
    have hdiv : 1 / 2 ^ (L - 1 - i) = 0 :=
      Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega))
    simp [hdiv]
  · intro hmem
    exfalso
    exact hmem (mem_range.mpr (by omega))

/-- Reflection of $2^k$ in width $L$ ($k < L$): $\mathcal{R}_L(2^k) = 2^{L - 1 - k}$. -/
theorem reflect_two_pow {L k : ℕ} (hk : k < L) : reflect L (2 ^ k) = 2 ^ (L - 1 - k) := by
  rw [reflect_eq_sum, Finset.sum_eq_single (L - 1 - k)]
  · have hidx : L - 1 - (L - 1 - k) = k := by omega
    simp [hidx]
  · intro i hi hne
    have hi' : i < L := mem_range.mp hi
    have hne' : L - 1 - i ≠ k := by omega
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · have hdiv : 2 ^ k / 2 ^ (L - 1 - i) = 2 ^ (k - (L - 1 - i)) :=
        Nat.pow_div (by omega) (by omega)
      have hpos : 1 ≤ k - (L - 1 - i) := by omega
      have hmod : 2 ^ (k - (L - 1 - i)) % 2 = 0 := by
        rw [show k - (L - 1 - i) = (k - (L - 1 - i) - 1) + 1 by omega, pow_succ]
        omega
      simp [hdiv, hmod]
    · have hdiv : 2 ^ k / 2 ^ (L - 1 - i) = 0 :=
        Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by omega) hgt)
      simp [hdiv]
  · intro hmem
    exfalso
    exact hmem (mem_range.mpr (by omega))

private theorem sum_range_two_pow (L : ℕ) : ∑ i ∈ range L, 2 ^ i = 2 ^ L - 1 := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, ih, pow_succ']
    have hpos : 1 ≤ 2 ^ L := Nat.one_le_two_pow
    omega

/-- Reflection fixes the Mersenne number $M(L) = 2^L - 1$ (line 389):
$\mathcal{R}_L(2^L - 1) = 2^L - 1$. -/
theorem reflect_mersenne (L : ℕ) : reflect L (mersenne L) = mersenne L := by
  rw [mersenne_def, reflect_eq_sum]
  have hbit : ∀ i ∈ range L, (2 ^ L - 1) / 2 ^ (L - 1 - i) % 2 = 1 := by
    intro i hi
    have hi' : i < L := mem_range.mp hi
    set m := L - 1 - i
    have hm : m < L := by omega
    have hdecomp : 2 ^ L - 1 = (2 ^ (L - m) - 1) * 2 ^ m + (2 ^ m - 1) := by
      have hpow : 2 ^ (L - m) * 2 ^ m = 2 ^ L := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      have h1 : 1 ≤ 2 ^ (L - m) := Nat.one_le_two_pow
      have h2 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      zify [h1, h2, (show 1 ≤ 2 ^ L from Nat.one_le_two_pow)] at hpow ⊢
      linarith
    have hdiv : (2 ^ L - 1) / 2 ^ m = 2 ^ (L - m) - 1 := by
      rw [hdecomp, mul_comm, Nat.mul_add_div (pow_pos (by omega) m),
        Nat.div_eq_of_lt (Nat.sub_lt (pow_pos (by omega) m) zero_lt_one), add_zero]
    rw [hdiv]
    have hge1 : 1 ≤ L - m := by omega
    have hpow2 : 2 ^ (L - m) = 2 * 2 ^ (L - m - 1) := by
      conv_lhs => rw [show L - m = (L - m - 1) + 1 by omega, pow_succ']
    have hpos2 : 1 ≤ 2 ^ (L - m - 1) := Nat.one_le_two_pow
    omega
  calc
    ∑ i ∈ range L, ((2 ^ L - 1) / 2 ^ (L - 1 - i) % 2) * 2 ^ i =
        ∑ i ∈ range L, 1 * 2 ^ i := sum_congr rfl fun i hi ↦ by rw [hbit i hi]
    _ = ∑ i ∈ range L, 2 ^ i := by simp
    _ = 2 ^ L - 1 := sum_range_two_pow L

/-- Concatenation antihomomorphism for fixed-length binary reflection (line 407):
for $x < 2^{L_1}$ and any $y$,
$$\mathcal{R}_{L_1 + L_2}(x + y \cdot 2^{L_1}) =
\mathcal{R}_{L_2}(y) + \mathcal{R}_{L_1}(x) \cdot 2^{L_2}.$$ -/
theorem reflect_add_two_pow_mul {L₁ L₂ x y : ℕ} (hx : x < 2 ^ L₁) :
    reflect (L₁ + L₂) (x + y * 2 ^ L₁) = reflect L₂ y + reflect L₁ x * 2 ^ L₂ := by
  rw [Nat.add_comm L₁ L₂, reflect_eq_sum, reflect_eq_sum, reflect_eq_sum, sum_range_add]
  congr 1
  · refine sum_congr rfl fun i hi ↦ ?_
    have hi' : i < L₂ := mem_range.mp hi
    have hsub : L₂ + L₁ - 1 - i = L₁ + (L₂ - 1 - i) := by omega
    rw [hsub, pow_add, ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_right _ _ (pow_pos (by omega) L₁), Nat.div_eq_of_lt hx, zero_add]
  · rw [sum_mul]
    refine sum_congr rfl fun i hi ↦ ?_
    have hi' : i < L₁ := mem_range.mp hi
    have hsub : L₂ + L₁ - 1 - (L₂ + i) = L₁ - 1 - i := by omega
    have hpowL₁ : 2 ^ L₁ = 2 ^ (i + 1) * 2 ^ (L₁ - 1 - i) := by
      rw [← pow_add, show i + 1 + (L₁ - 1 - i) = L₁ by omega]
    have hdiv : (x + y * 2 ^ L₁) / 2 ^ (L₁ - 1 - i) =
        x / 2 ^ (L₁ - 1 - i) + y * 2 ^ (i + 1) := by
      rw [hpowL₁, ← mul_assoc, Nat.add_mul_div_right _ _ (pow_pos (by omega) _)]
    have hmod : (x / 2 ^ (L₁ - 1 - i) + y * 2 ^ (i + 1)) % 2 =
        x / 2 ^ (L₁ - 1 - i) % 2 := by
      rw [pow_succ', show y * (2 * 2 ^ i) = (y * 2 ^ i) * 2 by ring,
        Nat.add_mul_mod_self_right]
    rw [hsub, hdiv, hmod, pow_add, mul_comm (2 ^ L₂) (2 ^ i), mul_assoc]

/-- Prepending a leading zero bit (`x < 2 ^ L` viewed at width `L + 1`) doubles `reflect L x`:
$\mathcal{R}_{L + 1}(x) = 2 \mathcal{R}_L(x)$. -/
theorem reflect_succ_of_lt {L x : ℕ} (hx : x < 2 ^ L) :
    reflect (L + 1) x = 2 * reflect L x := by
  have h := reflect_add_two_pow_mul (L₁ := L) (L₂ := 1) (x := x) (y := 0) hx
  simpa [mul_comm] using h

/-- Prepending a leading one bit (`x + 2 ^ L` for `x < 2 ^ L`) gives $2 \mathcal{R}_L(x) + 1$. -/
theorem reflect_succ_add_two_pow {L x : ℕ} (hx : x < 2 ^ L) :
    reflect (L + 1) (x + 2 ^ L) = 2 * reflect L x + 1 := by
  have h := reflect_add_two_pow_mul (L₁ := L) (L₂ := 1) (x := x) (y := 1) hx
  have hr1 : reflect 1 1 = 1 := by simpa using reflect_one (L := 1) le_rfl
  rw [one_mul, hr1, pow_one] at h
  rwa [add_comm 1 (reflect L x * 2), mul_comm (reflect L x) 2] at h

/-- Recursive list concatenation generating the reflected sequence $r(s(L))$ (lines 415–419). -/
def reflectList : ℕ → List ℕ
  | 0 => [0]
  | L + 1 => (reflectList L).map (2 * ·) ++ (reflectList L).map (2 * · + 1)

/-- `reflectList L` coincides with `[reflect L 0, ..., reflect L (2^L - 1)]`. -/
theorem reflectList_eq_map_reflect (L : ℕ) :
    reflectList L = (List.range (2 ^ L)).map (reflect L) := by
  induction L with
  | zero =>
    simp [reflectList]
  | succ L ih =>
    rw [reflectList, ih, pow_succ', two_mul, List.range_add, List.map_append,
      List.map_map, List.map_map, List.map_map]
    congr 1
    · refine List.map_congr_left fun x hx ↦ ?_
      rw [List.mem_range] at hx
      exact (reflect_succ_of_lt hx).symm
    · refine List.map_congr_left fun x hx ↦ ?_
      rw [List.mem_range] at hx
      dsimp only [Function.comp_apply]
      rw [Nat.add_comm (2 ^ L) x, reflect_succ_add_two_pow hx]

/-- Bitwise $2$-complement $\mathrm{NOT}(x, L) = 2^L - 1 - x$ on $s(L)$ (line 708). -/
def bitComplement (L x : ℕ) : ℕ :=
  2 ^ L - 1 - x

/-- Definitional unfolding of `bitComplement`. -/
lemma bitComplement_def (L x : ℕ) : bitComplement L x = 2 ^ L - 1 - x :=
  rfl

/-- `bitComplement L x < 2 ^ L` whenever `x < 2 ^ L`. -/
theorem bitComplement_lt {L x : ℕ} (hx : x < 2 ^ L) : bitComplement L x < 2 ^ L := by
  rw [bitComplement_def]
  omega

/-- `bitComplement L` is an involution on `x < 2 ^ L`. -/
theorem bitComplement_involutive {L x : ℕ} (hx : x < 2 ^ L) :
    bitComplement L (bitComplement L x) = x := by
  rw [bitComplement_def, bitComplement_def]
  omega

/-- Leading-zero count $c_m(x) = L - l_2(x)$ in width $L$ (line 458). -/
def leadingZeros (L x : ℕ) : ℕ :=
  L - bitLen x

/-- Definitional unfolding of `leadingZeros`. -/
lemma leadingZeros_def (L x : ℕ) : leadingZeros L x = L - bitLen x :=
  rfl

/-! ### 3. Reflection Duality (Eq. (7)) and TZS Sorting Permutation (Proposition 1) -/

/-- For every nonzero $x < 2^L$, `reflect L x` is nonzero: $1 \le \mathcal{R}_L(x)$. -/
theorem one_le_reflect {L x : ℕ} (hx1 : 1 ≤ x) (hxL : x < 2 ^ L) : 1 ≤ reflect L x := by
  by_contra h0
  have heq : reflect L x = 0 := by omega
  have hinv := reflect_involutive hxL
  rw [heq, reflect_zero] at hinv
  omega

/-- Exact valuation of a reflected nonzero element: $t(\mathcal{R}_L(x)) = L - l_2(x)$ for
$1 \le x < 2^L$. -/
theorem tzs_reflect_eq_sub_bitLen {L x : ℕ} (hx1 : 1 ≤ x) (hxL : x < 2 ^ L) :
    tzs (reflect L x) = L - bitLen x := by
  have hm_le : bitLen x ≤ L := (bitLen_le_iff_lt_two_pow x L).mpr hxL
  have hm_pos : 1 ≤ bitLen x := by
    have : 0 < bitLen x := (lt_bitLen_iff_two_pow_le x 0).mpr (by simpa using hx1)
    omega
  set m := bitLen x
  have hbounds : 2 ^ (m - 1) ≤ x ∧ x < 2 ^ m := two_pow_bitLen_sub_one_le_and_lt hx1
  have hr_pos : reflect L x ≠ 0 := by
    have := one_le_reflect hx1 hxL
    omega
  have hdvd : 2 ^ (L - m) ∣ reflect L x := by
    rw [reflect_eq_sum]
    refine Finset.dvd_sum fun i hi ↦ ?_
    have hi' : i < L := mem_range.mp hi
    by_cases hlt : i < L - m
    · have hge : m ≤ L - 1 - i := by omega
      have hdiv0 : x / 2 ^ (L - 1 - i) = 0 :=
        Nat.div_eq_of_lt (lt_of_lt_of_le hbounds.2 (Nat.pow_le_pow_right (by omega) hge))
      simp [hdiv0]
    · exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (by omega)) _
  have hndvd : ¬ (2 ^ (L - m + 1) ∣ reflect L x) := by
    intro hdvd'
    have hmod0 : reflect L x / 2 ^ (L - m) % 2 = 0 := by
      obtain ⟨q, hq⟩ := hdvd'
      rw [hq, pow_succ, mul_assoc, Nat.mul_div_cancel_left _ (pow_pos (by omega) _)]
      omega
    simp only [div_two_pow_mod_reflect, show L - m < L by omega, ↓reduceIte] at hmod0
    have hidx : L - 1 - (L - m) = m - 1 := by omega
    rw [hidx] at hmod0
    have hdiv1 : x / 2 ^ (m - 1) = 1 := by
      apply le_antisymm
      · rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (pow_pos (by omega) _)]
        have hpow : 2 * 2 ^ (m - 1) = 2 ^ m := by
          conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
        omega
      · exact Nat.div_pos hbounds.1 (pow_pos (by omega) _)
    rw [hdiv1] at hmod0
    omega
  apply le_antisymm
  · by_contra hgt
    have hle : L - m + 1 ≤ tzs (reflect L x) := by omega
    exact hndvd ((two_pow_dvd_iff_le_tzs hr_pos).mpr hle)
  · exact (two_pow_dvd_iff_le_tzs hr_pos).mp hdvd

/-- Reflection duality identity (Eq. (7), line 517 of `arXiv:2408.00805v1`): for all
$1 \le x < 2^L$,
$$l_2(x) + t(\mathcal{R}_L(x)) = L.$$ -/
theorem bitLen_add_tzs_reflect {L x : ℕ} (hx1 : 1 ≤ x) (hxL : x < 2 ^ L) :
    bitLen x + tzs (reflect L x) = L := by
  have hm_le : bitLen x ≤ L := (bitLen_le_iff_lt_two_pow x L).mpr hxL
  rw [tzs_reflect_eq_sub_bitLen hx1 hxL]
  omega

/-- Symmetric reflection duality identity (Eq. (7), line 517 of `arXiv:2408.00805v1`): for all
$1 \le x < 2^L$,
$$l_2(\mathcal{R}_L(x)) + t(x) = L.$$ -/
theorem bitLen_reflect_add_tzs {L x : ℕ} (hx1 : 1 ≤ x) (hxL : x < 2 ^ L) :
    bitLen (reflect L x) + tzs x = L := by
  have hr1 : 1 ≤ reflect L x := one_le_reflect hx1 hxL
  have hrL : reflect L x < 2 ^ L := reflect_lt L x
  have h := bitLen_add_tzs_reflect hr1 hrL
  rwa [reflect_involutive hxL] at h

private theorem map_val_finRange (n : ℕ) :
    (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem <;> simp

/-- Proposition 1 (Part I, lines 468–475 of `arXiv:2408.00805v1`): over the Mersenne interval
$s(L) = [0, 2^L - 1]$, the sequence $(t \circ \mathcal{R}_L)(n)$ is a permutation of $t(n)$. -/
theorem tzs_reflect_perm (L : ℕ) :
    ((List.range (2 ^ L)).map (fun n ↦ tzs (reflect L n))).Perm
      ((List.range (2 ^ L)).map tzs) := by
  have hperm_fin :
      ((List.finRange (2 ^ L)).map (reflectEquiv L)).Perm (List.finRange (2 ^ L)) := by
    refine List.perm_of_nodup_nodup_toFinset_eq ?_ ?_ ?_
    · exact (List.nodup_finRange _).map (reflectEquiv L).injective
    · exact List.nodup_finRange _
    · ext i
      simp only [List.mem_toFinset, List.mem_map, List.mem_finRange, true_and]
      refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
      exact ⟨(reflectEquiv L).symm i, (reflectEquiv L).apply_symm_apply i⟩
  have hmap := hperm_fin.map (fun i : Fin (2 ^ L) ↦ tzs i.1)
  have hlhs :
      ((List.finRange (2 ^ L)).map (reflectEquiv L)).map (fun i : Fin (2 ^ L) ↦ tzs i.1) =
        (List.range (2 ^ L)).map (fun n ↦ tzs (reflect L n)) := by
    rw [List.map_map, ← map_val_finRange, List.map_map]
    rfl
  have hrhs :
      (List.finRange (2 ^ L)).map (fun i : Fin (2 ^ L) ↦ tzs i.1) =
        (List.range (2 ^ L)).map tzs := by
    rw [← map_val_finRange, List.map_map]
    rfl
  rwa [hlhs, hrhs] at hmap

/-- Proposition 1 (Part II, lines 468–475 of `arXiv:2408.00805v1`): on $\{1, \dots, 2^L - 1\}$,
the sequence $n \mapsto t(\mathcal{R}_L(n))$ is sorted in non-increasing order. -/
theorem tzs_reflect_antitoneOn (L : ℕ) :
    AntitoneOn (fun n ↦ tzs (reflect L n)) {n | 1 ≤ n ∧ n < 2 ^ L} := by
  intro a ha b hb hab
  dsimp only
  rw [tzs_reflect_eq_sub_bitLen ha.1 ha.2, tzs_reflect_eq_sub_bitLen hb.1 hb.2]
  have hle : bitLen a ≤ bitLen b := by
    rw [bitLen_le_iff_lt_two_pow]
    exact lt_of_le_of_lt hab ((bitLen_le_iff_lt_two_pow b _).mp le_rfl)
  exact Nat.sub_le_sub_left hle L

/-- List-level non-increasing order of $(t \circ \mathcal{R}_L)$ over $n \in [1, 2^L - 1]$. -/
theorem tzs_reflect_pairwise_ge (L : ℕ) :
    ((List.range (2 ^ L)).tail.map (fun n ↦ tzs (reflect L n))).Pairwise (· ≥ ·) := by
  rw [List.pairwise_map]
  have htail_lt : (List.range (2 ^ L)).tail.Pairwise (· < ·) :=
    List.pairwise_lt_range.tail
  have htail_mem : ∀ n ∈ (List.range (2 ^ L)).tail, 1 ≤ n ∧ n < 2 ^ L := by
    intro n hn
    cases hpow : 2 ^ L with
    | zero =>
      rw [hpow] at hn
      simp at hn
    | succ m =>
      rw [hpow, List.range_succ_eq_map, List.tail_cons, List.mem_map] at hn
      obtain ⟨k, hk, rfl⟩ := hn
      rw [List.mem_range] at hk
      omega
  refine List.Pairwise.imp_of_mem ?_ htail_lt
  intro a b ha hb hlt
  exact tzs_reflect_antitoneOn L (htail_mem a ha) (htail_mem b hb) (le_of_lt hlt)

end Papers.arxiv_2408_00805
