module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, "Resolution of an Erd\H{o}s'
   problem on least common multiples", arXiv:2410.09138 (v1), https://arxiv.org/abs/2410.09138.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Order.Interval.Finset.Defs

import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Ring

/-!
# Introductory Examples, Stronger Conjecture, and Sieve-Style CRT Question

This module defines the least common multiple of $k$ consecutive natural numbers
$\mathrm{lcm}\{x, x+1, \dots, x+k-1\}$, the primes in $(\sqrt{k}, k)$, the stronger consecutive
$\mathrm{lcm}$ conjecture, and the sieve-style Chinese remainder theorem density question from
Section 1 of Stijn Cambie, *"Resolution of an Erd\H{o}s' problem on least common multiples"*,
`arXiv:2410.09138v1`, and proves all introductory numerical examples and observations.

## Main declarations

- `Papers.arxiv_2410_09138.consecLcm`: $\mathrm{lcm}\{x, x+1, \dots, x+k-1\}$.
- `Papers.arxiv_2410_09138.midPrimes`, `Papers.arxiv_2410_09138.midPrimeProd`,
  `Papers.arxiv_2410_09138.sieveInterval`: prime-set and interval carriers for the CRT sieve
  question.
- `Papers.arxiv_2410_09138.StrongerConsecutiveLcmConjecture`: Conjecture 2.
- `Papers.arxiv_2410_09138.SieveStyleCrtDensityQuestion`: Question 3.
- `Papers.arxiv_2410_09138.consecLcm_two_strictMono`,
  `Papers.arxiv_2410_09138.consecLcm_three_odd_and_even`,
  `Papers.arxiv_2410_09138.consecLcm_seven_chain`,
  `Papers.arxiv_2410_09138.consecLcm_large_example`,
  `Papers.arxiv_2410_09138.consecLcm_minimal_examples`: Section 1 observations and numerical
  witnesses.

## Source correspondence

- `main.tex` (`\label{sec:intro}`, lines 99–116):
  `consecLcm_two_strictMono`, `consecLcm_three_odd_and_even`, `consecLcm_seven_chain`,
  `consecLcm_large_example`, `consecLcm_minimal_examples`.
- `main.tex` (`\label{conj:main2}`, lines 134–138):
  `StrongerConsecutiveLcmConjecture`, `strongerConsecutiveLcmConjecture_iff`.
- `main.tex` (`\label{ques:sieve-styleQ}`, lines 142–152):
  `midPrimes`, `midPrimeProd`, `sieveInterval`, `SieveStyleCrtDensityQuestion`,
  `sieveStyleCrtDensityQuestion_iff`.

## Formalization Notes

Section 1 (line 102) reverses the parities of $x$ and $y$ in the $k = 3$ remark (`x` odd and `y`
even give $\mathrm{lcm}(x, x+1, x+2) = x(x+1)(x+2)$ and
$\mathrm{lcm}(y, y+1, y+2) = y(y+1)(y+2)/2$). See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2410_09138

open Finset

/-! ### Core Definitions -/

/-- Least common multiple of the $k$ consecutive natural numbers $\{x, x+1, \dots, x+k-1\}$. -/
def consecLcm (x k : ℕ) : ℕ :=
  (Finset.Ico x (x + k)).lcm id

/-- Definitional unfolding of `consecLcm`. -/
theorem consecLcm_def (x k : ℕ) :
    consecLcm x k = (Finset.Ico x (x + k)).lcm id :=
  rfl

@[simp]
theorem consecLcm_zero_right (x : ℕ) : consecLcm x 0 = 1 := by
  simp [consecLcm_def]

@[simp]
theorem consecLcm_one_right (x : ℕ) : consecLcm x 1 = x := by
  have h : Finset.Ico x (x + 1) = {x} := by
    ext z
    simp only [Finset.mem_Ico, Finset.mem_singleton]
    omega
  rw [consecLcm_def, h, Finset.lcm_singleton, id_eq, normalize_eq]

/-- Step recurrence appending $x + k$ to `consecLcm x k`. -/
theorem consecLcm_succ_right (x k : ℕ) :
    consecLcm x (k + 1) = Nat.lcm (consecLcm x k) (x + k) := by
  have h : Finset.Ico x (x + (k + 1)) = insert (x + k) (Finset.Ico x (x + k)) := by
    ext z
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  rw [consecLcm_def, h, Finset.lcm_insert, id_eq, ← consecLcm_def]
  exact Nat.lcm_comm (x + k) (consecLcm x k)

@[simp]
theorem consecLcm_two_right (x : ℕ) : consecLcm x 2 = Nat.lcm x (x + 1) := by
  rw [consecLcm_succ_right, consecLcm_one_right]

@[simp]
theorem consecLcm_three_right (x : ℕ) :
    consecLcm x 3 = Nat.lcm (Nat.lcm x (x + 1)) (x + 2) := by
  rw [consecLcm_succ_right, consecLcm_two_right]

/-- `consecLcm x k` is positive whenever `0 < x`. -/
theorem consecLcm_pos {x k : ℕ} (hx : 0 < x) : 0 < consecLcm x k := by
  rw [Nat.pos_iff_ne_zero, consecLcm_def, Finset.lcm_ne_zero_iff]
  intro z hz h0
  rw [Finset.mem_Ico] at hz
  dsimp only [id_eq] at h0
  omega

/-- Each element in `[x, x + k)` divides `consecLcm x k`. -/
theorem dvd_consecLcm {x k z : ℕ} (hz : z ∈ Finset.Ico x (x + k)) :
    z ∣ consecLcm x k :=
  Finset.dvd_lcm hz

/-- `consecLcm x k` divides `m` iff every `z ∈ [x, x + k)` divides `m`. -/
theorem consecLcm_dvd_iff {x k m : ℕ} :
    consecLcm x k ∣ m ↔ ∀ z ∈ Finset.Ico x (x + k), z ∣ m :=
  Finset.lcm_dvd_iff

/-- The finite set of primes strictly between $\sqrt{k}$ and $k$. -/
def midPrimes (k : ℕ) : Finset ℕ :=
  (Finset.Ioo k.sqrt k).filter Nat.Prime

/-- Membership characterization for `midPrimes k`. -/
@[simp]
theorem mem_midPrimes {k p : ℕ} :
    p ∈ midPrimes k ↔ k.sqrt < p ∧ p < k ∧ Nat.Prime p := by
  simp only [midPrimes, Finset.mem_filter, Finset.mem_Ioo]
  tauto

/-- Product $M = \prod_{\sqrt{k} < p < k} p$ of primes strictly between $\sqrt{k}$ and $k$. -/
def midPrimeProd (k : ℕ) : ℕ :=
  ∏ p ∈ midPrimes k, p

/-- `midPrimeProd k` is always positive. -/
theorem midPrimeProd_pos (k : ℕ) : 0 < midPrimeProd k :=
  Finset.prod_pos fun _ hp ↦ (mem_midPrimes.mp hp).2.2.pos

/-- Target residue interval $I_p = \{1, 2, \dots, \lceil p^{1-\delta} \rceil\}$ for a prime $p$
and exponent $\delta \in \mathbb{R}$. -/
noncomputable def sieveInterval (p : ℕ) (δ : ℝ) : Finset ℕ :=
  Finset.Icc 1 ⌈(p : ℝ) ^ (1 - δ)⌉₊

/-- Membership characterization for `sieveInterval p δ`. -/
@[simp]
theorem mem_sieveInterval {p : ℕ} {δ : ℝ} {r : ℕ} :
    r ∈ sieveInterval p δ ↔ 1 ≤ r ∧ r ≤ ⌈(p : ℝ) ^ (1 - δ)⌉₊ :=
  Finset.mem_Icc

/-! ### Conjecture 2 and Question 3 Statements -/

/-- Conjecture 2: for every integer constant $C \ge 1$, there exist
integers $k \ge 1$ and $0 < x < y$ with $y > x + k$ such that
$\mathrm{lcm}\{x, x+1, \dots, x+k-1\} > \mathrm{lcm}\{y, y+1, \dots, y+k+C-1\}$. -/
def StrongerConsecutiveLcmConjecture : Prop :=
  ∀ C : ℕ, 1 ≤ C →
    ∃ k x y : ℕ, 1 ≤ k ∧ 0 < x ∧ x < y ∧ x + k < y ∧
      consecLcm x k > consecLcm y (k + C)

/-- Unfolding characterization of `StrongerConsecutiveLcmConjecture`. -/
theorem strongerConsecutiveLcmConjecture_iff :
    StrongerConsecutiveLcmConjecture ↔
      ∀ C : ℕ, 1 ≤ C →
        ∃ k x y : ℕ, 1 ≤ k ∧ 0 < x ∧ x < y ∧ x + k < y ∧
          consecLcm x k > consecLcm y (k + C) :=
  Iff.rfl

/-- Question 3: for every $\varepsilon > 0$, there exists
$0 < \delta < \varepsilon$ such that for all sufficiently large $k$, letting
$M = \prod_{\sqrt{k} < p < k} p$ and $I_p = \{1, \dots, \lceil p^{1-\delta} \rceil\}$,
among every $\lceil M^\varepsilon \rceil$ consecutive integers there exists at least one $x$
whose residue $x \bmod p$ lies in $I_p$ for every prime $\sqrt{k} < p < k$. -/
def SieveStyleCrtDensityQuestion : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧
      ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k →
        ∀ a : ℤ, ∃ x ∈ Finset.Ico a (a + (⌈(midPrimeProd k : ℝ) ^ ε⌉₊ : ℤ)),
          ∀ p ∈ midPrimes k, x.natMod p ∈ sieveInterval p δ

/-- Unfolding characterization of `SieveStyleCrtDensityQuestion`. -/
theorem sieveStyleCrtDensityQuestion_iff :
    SieveStyleCrtDensityQuestion ↔
      ∀ ε : ℝ, 0 < ε →
        ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧
          ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k →
            ∀ a : ℤ, ∃ x ∈ Finset.Ico a (a + (⌈(midPrimeProd k : ℝ) ^ ε⌉₊ : ℤ)),
              ∀ p ∈ midPrimes k, x.natMod p ∈ sieveInterval p δ :=
  Iff.rfl

/-! ### Section 1 Observations and Numerical Examples -/

/-- For two consecutive natural numbers, $\mathrm{lcm}(x, x+1) = x(x+1)$, hence $x < y$ implies
$\mathrm{lcm}(x, x+1) < \mathrm{lcm}(y, y+1)$ (`\label{sec:intro}`, line 99). -/
theorem consecLcm_two_eq_mul (x : ℕ) : consecLcm x 2 = x * (x + 1) := by
  rw [consecLcm_two_right]
  exact (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right x)).lcm_eq_mul

/-- Strict monotonicity of $\mathrm{lcm}(x, x+1)$ for $x < y$ (`\label{sec:intro}`, line 99). -/
theorem consecLcm_two_strictMono {x y : ℕ} (hxy : x < y) :
    consecLcm x 2 < consecLcm y 2 := by
  rw [consecLcm_two_eq_mul, consecLcm_two_eq_mul]
  exact Nat.mul_lt_mul_of_lt_of_lt hxy (Nat.add_lt_add_right hxy 1)

/-- For three consecutive natural numbers, $\mathrm{lcm}(x, x+1, x+2) = x(x+1)(x+2)$ when $x$ is
odd, whereas $2 \cdot \mathrm{lcm}(y, y+1, y+2) = y(y+1)(y+2)$ when $y$ is even
(`\label{sec:intro}`, line 102, correcting the parity swap in the source prose). -/
theorem consecLcm_three_odd_and_even {x y : ℕ} (hx : Odd x) (hy : Even y) :
    consecLcm x 3 = x * (x + 1) * (x + 2) ∧
      2 * consecLcm y 3 = y * (y + 1) * (y + 2) := by
  constructor
  · rw [consecLcm_three_right]
    have h1 : Nat.lcm x (x + 1) = x * (x + 1) :=
      (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right x)).lcm_eq_mul
    have h2 : Nat.Coprime (x * (x + 1)) (x + 2) := by
      refine Nat.Coprime.mul_left ?_ ?_
      · obtain ⟨t, rfl⟩ := hx
        have h2t : Nat.Coprime (2 * t + 1) 2 :=
          (Nat.coprime_two_left.mpr ⟨t, rfl⟩).symm
        simpa [add_assoc] using Nat.coprime_self_add_right.mpr h2t
      · exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (x + 1))
    rw [h1, h2.lcm_eq_mul]
  · obtain ⟨t, rfl⟩ := hy
    have h1 : Nat.lcm (t + t) (t + t + 1) = (t + t) * (t + t + 1) :=
      (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (t + t))).lcm_eq_mul
    have hcop_t : Nat.Coprime t (t + 1) :=
      Nat.coprime_self_add_right.mpr (Nat.coprime_one_right t)
    have hcop_2t1 : Nat.Coprime (t + t + 1) (t + 1) := by
      have h : Nat.Coprime (t + 1) (t + t + 1) := by
        convert Nat.coprime_self_add_right.mpr hcop_t.symm using 1
        ring
      exact h.symm
    have hcop : Nat.Coprime (t * (t + t + 1)) (t + 1) :=
      hcop_t.mul_left hcop_2t1
    have hmul2_a : (t + t) * (t + t + 1) = 2 * (t * (t + t + 1)) := by ring
    have hmul2_b : t + t + 2 = 2 * (t + 1) := by ring
    rw [consecLcm_three_right, h1, hmul2_a, hmul2_b, Nat.lcm_mul_left, hcop.lcm_eq_mul]
    ring

private def evalConsecLcm : ℕ → ℕ → ℕ
  | _, 0 => 1
  | x, k + 1 => Nat.lcm (evalConsecLcm x k) (x + k)

private theorem consecLcm_eq_evalConsecLcm (x k : ℕ) :
    consecLcm x k = evalConsecLcm x k := by
  induction k with
  | zero => simp [evalConsecLcm]
  | succ k ih => rw [consecLcm_succ_right, ih]; rfl

private theorem coprime_list_prod_right {a : ℕ} {l : List ℕ}
    (h : ∀ x ∈ l, Nat.Coprime a x) : Nat.Coprime a l.prod := by
  induction l with
  | nil => simp
  | cons b t ih =>
    rw [List.prod_cons]
    exact (h b (by simp)).mul_right (ih fun x hx ↦ h x (by simp [hx]))

private theorem list_prod_dvd_of_pairwise_coprime {l : List ℕ} {m : ℕ}
    (hpw : l.Pairwise Nat.Coprime) (hdvd : ∀ q ∈ l, q ∣ m) :
    l.prod ∣ m := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.pairwise_cons] at hpw
    rw [List.prod_cons]
    exact (coprime_list_prod_right hpw.1).mul_dvd_of_dvd_of_dvd (hdvd a (by simp))
      (ih hpw.2 fun q hq ↦ hdvd q (by simp [hq]))

private def allDvd : ℕ → ℕ → ℕ → Bool
  | _, 0, _ => true
  | a, k + 1, m => (m % a == 0) && allDvd (a + 1) k m

private theorem allDvd_spec : ∀ a k m, allDvd a k m = true → ∀ z ∈ Finset.Ico a (a + k), z ∣ m
  | _, 0, _, _, z, hz => by
    rw [Finset.mem_Ico] at hz
    omega
  | a, k + 1, m, h, z, hz => by
    simp only [allDvd, Bool.and_eq_true, beq_iff_eq] at h
    rw [Finset.mem_Ico] at hz
    rcases Nat.eq_or_lt_of_le hz.1 with rfl | hgt
    · exact Nat.dvd_of_mod_eq_zero h.1
    · exact allDvd_spec (a + 1) k m h.2 z (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

private def existsDvd : ℕ → ℕ → ℕ → Bool
  | _, 0, _ => false
  | a, k + 1, q => (a % q == 0) || existsDvd (a + 1) k q

private theorem existsDvd_spec : ∀ a k q, existsDvd a k q = true → q ∣ consecLcm a k
  | _, 0, _, h => by simp [existsDvd] at h
  | a, k + 1, q, h => by
    simp only [existsDvd, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h0 | hrest
    · exact dvd_trans (Nat.dvd_of_mod_eq_zero h0)
        (dvd_consecLcm (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩))
    · have hsub : Finset.Ico (a + 1) (a + 1 + k) ⊆ Finset.Ico a (a + (k + 1)) := by
        intro z hz
        rw [Finset.mem_Ico] at hz ⊢
        omega
      exact dvd_trans (existsDvd_spec (a + 1) k q hrest)
        (consecLcm_dvd_iff.mpr fun z hz ↦ dvd_consecLcm (hsub hz))

/-- Explicit instance of the $k = 3$ non-monotonicity observation:
$\mathrm{lcm}(13, 14, 15) = 2730 > 1680 = \mathrm{lcm}(14, 15, 16)$ (`\label{sec:intro}`,
line 102). -/
theorem consecLcm_three_witness : consecLcm 13 3 > consecLcm 14 3 := by
  simp only [consecLcm_eq_evalConsecLcm]
  decide

/-- Non-monotonicity chain for $f(n) = \mathrm{lcm}\{n, n+1, \dots, n+6\}$:
$f(1) \le f(2) \le \dots \le f(7) \le f(8) > f(9)$ and
$f(7) = 2^3 \cdot 3^2 \cdot 5 \cdot 7 \cdot 11 \cdot 13 > f(10) = 2^4 \cdot 3 \cdot 5 \cdot 7
\cdot 11 \cdot 13$ (`\label{sec:intro}`, line 105). -/
theorem consecLcm_seven_chain :
    consecLcm 1 7 ≤ consecLcm 2 7 ∧
    consecLcm 2 7 ≤ consecLcm 3 7 ∧
    consecLcm 3 7 ≤ consecLcm 4 7 ∧
    consecLcm 4 7 ≤ consecLcm 5 7 ∧
    consecLcm 5 7 ≤ consecLcm 6 7 ∧
    consecLcm 6 7 ≤ consecLcm 7 7 ∧
    consecLcm 7 7 ≤ consecLcm 8 7 ∧
    consecLcm 8 7 > consecLcm 9 7 ∧
    consecLcm 7 7 = 2 ^ 3 * 3 ^ 2 * 5 * 7 * 11 * 13 ∧
    consecLcm 10 7 = 2 ^ 4 * 3 * 5 * 7 * 11 * 13 ∧
    consecLcm 7 7 > consecLcm 10 7 := by
  simp only [consecLcm_eq_evalConsecLcm]
  decide

/-- Large numerical comparison from Section 1 (`\label{sec:intro}`, line 112):
$\mathrm{lcm}\{676, 677, \dots, 773\} > \mathrm{lcm}\{798, 799, \dots, 903\}$. -/
theorem consecLcm_large_example :
    consecLcm 676 98 > consecLcm 798 106 := by
  let qs : List ℕ :=
    [256, 729, 125, 343, 121, 169, 17, 361, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
     73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 137, 139, 149, 151, 173, 179, 181, 191,
     193, 227, 229, 233, 239, 241, 251, 257, 347, 349, 353, 359, 367, 373, 379, 383, 677, 683,
     691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773]
  let rs : List ℕ :=
    [128, 81, 125, 49, 121, 169, 289, 19, 23, 841, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
     73, 79, 83, 89, 97, 101, 103, 107, 109, 127, 137, 139, 149, 163, 167, 173, 179, 211, 223,
     269, 271, 277, 281, 283, 293, 401, 409, 419, 421, 431, 433, 439, 443, 449, 809, 811, 821,
     823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887]
  have hpw : qs.Pairwise Nat.Coprime := by decide
  have hex : ∀ q ∈ qs, existsDvd 676 98 q = true := by decide
  have hqs_dvd : ∀ q ∈ qs, q ∣ consecLcm 676 98 := fun q hq ↦ existsDvd_spec 676 98 q (hex q hq)
  have hprod_le : qs.prod ≤ consecLcm 676 98 :=
    Nat.le_of_dvd (consecLcm_pos (by decide)) (list_prod_dvd_of_pairwise_coprime hpw hqs_dvd)
  have hall : allDvd 798 106 rs.prod = true := by decide
  have hR_dvd : consecLcm 798 106 ∣ rs.prod :=
    consecLcm_dvd_iff.mpr (allDvd_spec 798 106 rs.prod hall)
  have hR_pos : 0 < rs.prod := List.prod_pos (by decide)
  have hle_R : consecLcm 798 106 ≤ rs.prod := Nat.le_of_dvd hR_pos hR_dvd
  have hR_lt : rs.prod < qs.prod := by decide
  omega

/-- Minimal cardinality-$7$ and starting-point-$37$ examples from Section 1
(`\label{sec:intro}`, lines 115–116):
$\mathrm{lcm}\{53, \dots, 59\} > \mathrm{lcm}\{63, \dots, 70\}$ and
$\mathrm{lcm}\{37, \dots, 44\} > \mathrm{lcm}\{48, \dots, 56\}$. -/
theorem consecLcm_minimal_examples :
    consecLcm 53 7 > consecLcm 63 8 ∧ consecLcm 37 8 > consecLcm 48 9 := by
  simp only [consecLcm_eq_evalConsecLcm]
  decide

end Papers.arxiv_2410_09138
