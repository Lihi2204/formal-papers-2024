module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santak Panda, Kartikeya Rai, Amitabha
   Tripathi, "On the Frobenius Problem for Some Generalized Fibonacci Subsequences -- I",
   arXiv:2411.04465, https://arxiv.org/abs/2411.04465. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_04465.Identities
public import PaperLib.NumberTheory.NumericalSemigroup.SmallEmbeddingDim

import PaperLib.NumberTheory.NumericalSemigroup.Apery
import Mathlib.NumberTheory.FrobeniusNumber
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-Generator Numerical Semigroup Invariants and the Odd-Step Subsequence Case

This module formalizes Equation `\eqref{e(S)=2}` and Section 3 of Santak Panda,
Kartikeya Rai, and Amitabha Tripathi, *On the Frobenius Problem for Some Generalized Fibonacci
Subsequences -- I* (`arXiv:2411.04465`), establishing:
- the Apéry set, Frobenius number, Sylvester genus, minimal generators, embedding dimension, and
  pseudo-Frobenius set of two-generator numerical semigroups `⟨a, b⟩` (Equation `\eqref{e(S)=2}`);
- the collapse of `⟨V_n, V_{n + d}, V_{n + 2 d}, …⟩` to the two-generator submonoid
  `⟨V_n, V_{n + d}⟩` when `d` is odd (Theorem `\label{e(S)_odd}`);
- the resulting embedding dimension `e(S) = 2`, Frobenius number `(V_n - 1)(V_{n + d} - 1) - 1`,
  genus `(V_n - 1)(V_{n + d} - 1) / 2`, and pseudo-Frobenius set
  `{(V_n - 1)(V_{n + d} - 1) - 1}` in the odd-step case (Theorem `\label{odd_case}`).

## Main declarations

- `Papers.arxiv_2411_04465.aperySet_closure_pair_eq`,
  `Papers.arxiv_2411_04465.numericalFrobenius_closure_pair`,
  `Papers.arxiv_2411_04465.two_mul_numericalGenus_closure_pair`,
  `Papers.arxiv_2411_04465.numericalGenus_closure_pair_rat`,
  `Papers.arxiv_2411_04465.minimalGenerators_closure_pair`,
  `Papers.arxiv_2411_04465.embeddingDimension_closure_pair`,
  `Papers.arxiv_2411_04465.pseudoFrobeniusSet_closure_pair`: Equation `\eqref{e(S)=2}`.
- `Papers.arxiv_2411_04465.genFibSubseqSubmonoid_eq_closure_pair_of_odd`:
  Theorem `\label{e(S)_odd}`.
- `Papers.arxiv_2411_04465.embeddingDimension_genFibSubseqSubmonoid_of_odd`,
  `Papers.arxiv_2411_04465.numericalFrobenius_genFibSubseqSubmonoid_of_odd`,
  `Papers.arxiv_2411_04465.two_mul_numericalGenus_genFibSubseqSubmonoid_of_odd`,
  `Papers.arxiv_2411_04465.numericalGenus_genFibSubseqSubmonoid_of_odd_rat`,
  `Papers.arxiv_2411_04465.pseudoFrobeniusSet_genFibSubseqSubmonoid_of_odd`,
  `Papers.arxiv_2411_04465.odd_case_summary`: Theorem `\label{odd_case}`.

## Source correspondence

Source: `main.tex` (`arXiv:2411.04465`):
- Equation `\eqref{e(S)=2}` (lines 125--129): `aperySet_closure_pair_eq`,
  `numericalFrobenius_closure_pair`, `two_mul_numericalGenus_closure_pair`,
  `numericalGenus_closure_pair_rat`, `minimalGenerators_closure_pair`,
  `embeddingDimension_closure_pair`, `pseudoFrobeniusSet_closure_pair`.
- Theorem `\label{e(S)_odd}` (lines 269--272): `genFibSubseqSubmonoid_eq_closure_pair_of_odd`.
- Theorem `\label{odd_case}` (lines 278--290):
  - part (i): `embeddingDimension_genFibSubseqSubmonoid_of_odd`;
  - part (ii): `numericalFrobenius_genFibSubseqSubmonoid_of_odd`;
  - part (iii): `two_mul_numericalGenus_genFibSubseqSubmonoid_of_odd`,
    `numericalGenus_genFibSubseqSubmonoid_of_odd_rat`;
  - part (iv): `pseudoFrobeniusSet_genFibSubseqSubmonoid_of_odd`;
  - combined statement: `odd_case_summary`.

## Formalization Notes

None in Equation `\eqref{e(S)=2}` or Section 3.
-/

@[expose] public section

namespace Papers.arxiv_2411_04465

open AddSubmonoid

/-! ### Two-Generator Numerical Semigroup Invariants (`\eqref{e(S)=2}`) -/

private lemma closure_pair_eq_top_of_one_mem {a b : ℕ} (h1 : 1 ∈ ({a, b} : Set ℕ)) :
    AddSubmonoid.closure ({a, b} : Set ℕ) = ⊤ :=
  eq_top_iff.mpr fun n _ ↦ by simpa using nsmul_mem (AddSubmonoid.subset_closure h1) n

private lemma closure_pair_ne_top {a b : ℕ} (ha : 1 < a) (hb : 1 < b) :
    AddSubmonoid.closure ({a, b} : Set ℕ) ≠ ⊤ := by
  intro htop
  have h1 : (1 : ℕ) ∈ AddSubmonoid.closure ({a, b} : Set ℕ) := htop ▸ mem_top 1
  rw [mem_closure_pair] at h1
  obtain ⟨x, y, hxy⟩ := h1
  simp only [smul_eq_mul] at hxy
  rcases x with _ | x <;> rcases y with _ | y <;> nlinarith

/-- **Equation `\eqref{e(S)=2}`, Apéry set**: for coprime `a, b : ℕ`, the Apéry set of `⟨a, b⟩`
with respect to `a` is `{x * b | x < a}`. -/
theorem aperySet_closure_pair_eq {a b : ℕ} (hab : Nat.Coprime a b) :
    (AddSubmonoid.closure ({a, b} : Set ℕ)).aperySet a = (fun x ↦ x * b) '' Set.Iio a :=
  aperySet_closure_pair hab

/-- **Equation `\eqref{e(S)=2}`, Frobenius number**: for coprime `a, b : ℕ` (including `a = 1` or
`b = 1`), `F(⟨a, b⟩) = a * b - a - b` in `ℤ`. -/
theorem numericalFrobenius_closure_pair {a b : ℕ} (hab : Nat.Coprime a b) :
    (AddSubmonoid.closure ({a, b} : Set ℕ)).numericalFrobenius =
      (a : ℤ) * (b : ℤ) - (a : ℤ) - (b : ℤ) := by
  rcases eq_or_ne a 0 with rfl | ha0
  · have hb1 : b = 1 := by simpa using hab
    subst hb1
    rw [closure_pair_eq_top_of_one_mem (by simp), numericalFrobenius_top]
    norm_num
  rcases eq_or_ne b 0 with rfl | hb0
  · have ha1 : a = 1 := by simpa using hab
    subst ha1
    rw [closure_pair_eq_top_of_one_mem (by simp), numericalFrobenius_top]
    norm_num
  rcases eq_or_ne a 1 with rfl | ha1
  · rw [closure_pair_eq_top_of_one_mem (by simp), numericalFrobenius_top]
    ring
  rcases eq_or_ne b 1 with rfl | hb1
  · rw [closure_pair_eq_top_of_one_mem (by simp), numericalFrobenius_top]
    ring
  have ha_gt : 1 < a := by omega
  have hb_gt : 1 < b := by omega
  have hF : (AddSubmonoid.closure ({a, b} : Set ℕ)).numericalFrobenius =
      ((a * b - a - b : ℕ) : ℤ) := by
    rw [numericalFrobenius_eq_natCast_iff]
    exact frobeniusNumber_iff.mp (frobeniusNumber_pair hab ha_gt hb_gt)
  have hle : a + b ≤ a * b := Nat.add_le_mul ha_gt hb_gt
  have hle1 : a ≤ a * b := by omega
  have hle2 : b ≤ a * b - a := by omega
  rw [hF]
  zify [hle1, hle2]

/-- **Equation `\eqref{e(S)=2}`, genus (natural-number form)**: for coprime positive integers
`a, b`, `2 * g(⟨a, b⟩) = (a - 1) * (b - 1)`. -/
theorem two_mul_numericalGenus_closure_pair {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : Nat.Coprime a b) :
    2 * (AddSubmonoid.closure ({a, b} : Set ℕ)).numericalGenus = (a - 1) * (b - 1) := by
  rw [numericalGenus_closure_pair ha hb hab]
  have heven : 2 ∣ (a - 1) * (b - 1) := by
    have hnot_both : ¬ (2 ∣ a ∧ 2 ∣ b) := fun ⟨h2a, h2b⟩ ↦ by
      have hd : 2 ∣ Nat.gcd a b := Nat.dvd_gcd h2a h2b
      rw [hab.gcd_eq_one] at hd
      omega
    by_cases h2a : 2 ∣ a
    · have h2b : ¬ 2 ∣ b := fun h2b ↦ hnot_both ⟨h2a, h2b⟩
      exact dvd_mul_of_dvd_right ⟨b / 2, by omega⟩ _
    · exact dvd_mul_of_dvd_left ⟨a / 2, by omega⟩ _
  exact Nat.mul_div_cancel' heven

/-- **Equation `\eqref{e(S)=2}`, genus (rational form)**: for coprime positive integers `a, b`,
`(g(⟨a, b⟩) : ℚ) = ((a - 1) * (b - 1)) / 2`. -/
theorem numericalGenus_closure_pair_rat {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : Nat.Coprime a b) :
    ((AddSubmonoid.closure ({a, b} : Set ℕ)).numericalGenus : ℚ) =
      (((a : ℚ) - 1) * ((b : ℚ) - 1)) / 2 := by
  have h2g : ((2 * (AddSubmonoid.closure ({a, b} : Set ℕ)).numericalGenus : ℕ) : ℚ) =
      (((a - 1) * (b - 1) : ℕ) : ℚ) :=
    congrArg Nat.cast (two_mul_numericalGenus_closure_pair ha hb hab)
  push_cast [ha, hb] at h2g
  linarith

/-- **Equation `\eqref{e(S)=2}`, embedding dimension**: when `1 < a`, `1 < b`, and
`Nat.Coprime a b`, the numerical semigroup `⟨a, b⟩` has embedding dimension `2`. -/
theorem embeddingDimension_closure_pair {a b : ℕ} (ha : 1 < a) (hb : 1 < b)
    (hab : Nat.Coprime a b) :
    (AddSubmonoid.closure ({a, b} : Set ℕ)).embeddingDimension = 2 := by
  have hS : (AddSubmonoid.closure ({a, b} : Set ℕ)).IsNumericalSemigroup :=
    (isNumericalSemigroup_closure_pair_iff a b).mpr hab
  have hge : 2 ≤ (AddSubmonoid.closure ({a, b} : Set ℕ)).embeddingDimension :=
    two_le_embeddingDimension hS (closure_pair_ne_top ha hb)
  have hsub : (AddSubmonoid.closure ({a, b} : Set ℕ)).minimalGenerators ⊆ ({a, b} : Set ℕ) :=
    minimalGenerators_subset_of_closure_eq rfl
  have hle_set :
      (AddSubmonoid.closure ({a, b} : Set ℕ)).embeddingDimension ≤ ({a, b} : Set ℕ).ncard := by
    rw [embeddingDimension_def]
    exact Set.ncard_le_ncard hsub (Set.toFinite _)
  have hle_two : ({a, b} : Set ℕ).ncard ≤ 2 := by
    have h1 := Set.ncard_insert_le a ({b} : Set ℕ)
    rw [Set.ncard_singleton] at h1
    exact h1
  omega

/-- **Equation `\eqref{e(S)=2}`, minimal generating set**: when `1 < a`, `1 < b`, and
`Nat.Coprime a b`, `⟨a, b⟩.minimalGenerators = {a, b}`. -/
theorem minimalGenerators_closure_pair {a b : ℕ} (ha : 1 < a) (hb : 1 < b)
    (hab : Nat.Coprime a b) :
    (AddSubmonoid.closure ({a, b} : Set ℕ)).minimalGenerators = {a, b} := by
  have hsub : (AddSubmonoid.closure ({a, b} : Set ℕ)).minimalGenerators ⊆ ({a, b} : Set ℕ) :=
    minimalGenerators_subset_of_closure_eq rfl
  have hab_ne : a ≠ b := by
    rintro rfl
    rw [Nat.coprime_self] at hab
    omega
  have hcard :
      ({a, b} : Set ℕ).ncard ≤ (AddSubmonoid.closure ({a, b} : Set ℕ)).minimalGenerators.ncard := by
    rw [Set.ncard_pair hab_ne, ← embeddingDimension_def,
      embeddingDimension_closure_pair ha hb hab]
  exact Set.eq_of_subset_of_ncard_le hsub hcard (Set.toFinite _)

/-- **Equation `\eqref{e(S)=2}`, pseudo-Frobenius set**: for coprime positive integers `a, b`,
`PF(⟨a, b⟩) = {a * b - a - b}`. -/
theorem pseudoFrobeniusSet_closure_pair {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : Nat.Coprime a b) :
    (AddSubmonoid.closure ({a, b} : Set ℕ)).pseudoFrobeniusSet =
      {(a : ℤ) * (b : ℤ) - (a : ℤ) - (b : ℤ)} := by
  rcases eq_or_lt_of_le ha with rfl | ha1
  · rw [closure_pair_eq_top_of_one_mem (by simp), pseudoFrobeniusSet_top]
    ring_nf
  rcases eq_or_lt_of_le hb with rfl | hb1
  · rw [closure_pair_eq_top_of_one_mem (by simp), pseudoFrobeniusSet_top]
    ring_nf
  have hS : (AddSubmonoid.closure ({a, b} : Set ℕ)).IsNumericalSemigroup :=
    (isNumericalSemigroup_closure_pair_iff a b).mpr hab
  have he : (AddSubmonoid.closure ({a, b} : Set ℕ)).embeddingDimension = 2 :=
    embeddingDimension_closure_pair ha1 hb1 hab
  have hsym : (AddSubmonoid.closure ({a, b} : Set ℕ)).IsSymmetricNumerical :=
    isSymmetricNumerical_of_embeddingDimension_eq_two hS he
  rw [pseudoFrobeniusSet_eq_singleton_of_isSymmetricNumerical hsym,
    numericalFrobenius_closure_pair hab]

/-! ### Section 3: The Case Where `d` Is Odd -/

private lemma coprime_genFib_self_add_of_coprime_fib {a b n d : ℕ} (hab : Nat.Coprime a b)
    (hn : 1 ≤ n) (hfd : Nat.Coprime (genFib a b n) (Nat.fib d)) :
    Nat.Coprime (genFib a b n) (genFib a b (n + d)) := by
  rw [Nat.coprime_iff_gcd_eq_one, gcd_genFib_self_add_eq_gcd_fib hab hn d]
  exact hfd.gcd_eq_one

/-- **Theorem `\label{e(S)_odd}`**: when `d` is odd and `1 ≤ n`, the submonoid
`⟨V_n, V_{n + d}, V_{n + 2 d}, …⟩` coincides with the two-generator submonoid
`⟨V_n, V_{n + d}⟩`. -/
theorem genFibSubseqSubmonoid_eq_closure_pair_of_odd {a b n d : ℕ} (hn : 1 ≤ n) (hd : Odd d) :
    genFibSubseqSubmonoid a b n d =
      AddSubmonoid.closure ({genFib a b n, genFib a b (n + d)} : Set ℕ) := by
  have hd_pos : 1 ≤ d := Nat.succ_le_of_lt hd.pos
  have hpow : (-1 : ℤ) ^ (d - 1) = 1 := by
    obtain ⟨m, rfl⟩ := hd
    have hsub : 2 * m + 1 - 1 = 2 * m := by omega
    rw [hsub, pow_mul]
    norm_num
  apply le_antisymm
  · rw [genFibSubseqSubmonoid_def, AddSubmonoid.closure_le]
    rintro _ ⟨k, rfl⟩
    rcases k with _ | k
    · simpa using AddSubmonoid.subset_closure
        (by simp : genFib a b n ∈ ({genFib a b n, genFib a b (n + d)} : Set ℕ))
    · have hq := genFib_add_mul_eq_div a b (Nat.succ_pos k) hn hd_pos
      rw [hpow, one_mul] at hq
      have hnat : genFib a b (n + (k + 1) * d) =
          (Nat.fib ((k + 1 - 1) * d) / Nat.fib d) * genFib a b n +
            (Nat.fib ((k + 1) * d) / Nat.fib d) * genFib a b (n + d) := by
        exact_mod_cast hq
      dsimp only
      rw [hnat]
      have hmem0 :
          genFib a b n ∈ AddSubmonoid.closure ({genFib a b n, genFib a b (n + d)} : Set ℕ) :=
        AddSubmonoid.subset_closure (by simp)
      have hmem1 :
          genFib a b (n + d) ∈
            AddSubmonoid.closure ({genFib a b n, genFib a b (n + d)} : Set ℕ) :=
        AddSubmonoid.subset_closure (by simp)
      simpa [smul_eq_mul] using add_mem (nsmul_mem hmem0 _) (nsmul_mem hmem1 _)
  · rw [AddSubmonoid.closure_le]
    rintro x (rfl | rfl)
    · simpa using genFib_add_mul_mem_genFibSubseqSubmonoid a b n d 0
    · simpa using genFib_add_mul_mem_genFibSubseqSubmonoid a b n d 1

/-- **Theorem `\label{odd_case}` (i)**: when `d` is odd, `gcd(a, b) = 1`, `gcd(V_n, F_d) = 1`,
`1 ≤ n`, and `1 < V_n`, `1 < V_{n + d}`, the embedding dimension of
`S = ⟨V_n, V_{n + d}, V_{n + 2 d}, …⟩` is `2`. -/
theorem embeddingDimension_genFibSubseqSubmonoid_of_odd {a b n d : ℕ} (hab : Nat.Coprime a b)
    (hfd : Nat.Coprime (genFib a b n) (Nat.fib d)) (hn : 1 ≤ n) (hd : Odd d)
    (hn1 : 1 < genFib a b n) (hnd1 : 1 < genFib a b (n + d)) :
    (genFibSubseqSubmonoid a b n d).embeddingDimension = 2 := by
  rw [genFibSubseqSubmonoid_eq_closure_pair_of_odd hn hd]
  exact embeddingDimension_closure_pair hn1 hnd1
    (coprime_genFib_self_add_of_coprime_fib hab hn hfd)

/-- **Theorem `\label{odd_case}` (ii)**: when `d` is odd, `gcd(a, b) = 1`, `gcd(V_n, F_d) = 1`,
and `1 ≤ n`, the Frobenius number of `S = ⟨V_n, V_{n + d}, V_{n + 2 d}, …⟩` is
`(V_n - 1)(V_{n + d} - 1) - 1`. -/
theorem numericalFrobenius_genFibSubseqSubmonoid_of_odd {a b n d : ℕ} (hab : Nat.Coprime a b)
    (hfd : Nat.Coprime (genFib a b n) (Nat.fib d)) (hn : 1 ≤ n) (hd : Odd d) :
    (genFibSubseqSubmonoid a b n d).numericalFrobenius =
      ((genFib a b n : ℤ) - 1) * ((genFib a b (n + d) : ℤ) - 1) - 1 := by
  rw [genFibSubseqSubmonoid_eq_closure_pair_of_odd hn hd,
    numericalFrobenius_closure_pair (coprime_genFib_self_add_of_coprime_fib hab hn hfd)]
  ring

/-- **Theorem `\label{odd_case}` (iii), natural-number form**: when `d` is odd, `1 ≤ a`, `1 ≤ b`,
`1 ≤ n`, `gcd(a, b) = 1`, and `gcd(V_n, F_d) = 1`, twice the genus of
`S = ⟨V_n, V_{n + d}, V_{n + 2 d}, …⟩` equals `(V_n - 1)(V_{n + d} - 1)`. -/
theorem two_mul_numericalGenus_genFibSubseqSubmonoid_of_odd {a b n d : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : Nat.Coprime a b) (hfd : Nat.Coprime (genFib a b n) (Nat.fib d)) (hn : 1 ≤ n)
    (hd : Odd d) :
    2 * (genFibSubseqSubmonoid a b n d).numericalGenus =
      (genFib a b n - 1) * (genFib a b (n + d) - 1) := by
  rw [genFibSubseqSubmonoid_eq_closure_pair_of_odd hn hd]
  exact two_mul_numericalGenus_closure_pair (genFib_pos ha hb hn)
    (genFib_pos ha hb (by omega)) (coprime_genFib_self_add_of_coprime_fib hab hn hfd)

/-- **Theorem `\label{odd_case}` (iii), rational form**: when `d` is odd, `1 ≤ a`, `1 ≤ b`,
`1 ≤ n`, `gcd(a, b) = 1`, and `gcd(V_n, F_d) = 1`, the genus of
`S = ⟨V_n, V_{n + d}, V_{n + 2 d}, …⟩` equals `(V_n - 1)(V_{n + d} - 1) / 2` in `ℚ`. -/
theorem numericalGenus_genFibSubseqSubmonoid_of_odd_rat {a b n d : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : Nat.Coprime a b) (hfd : Nat.Coprime (genFib a b n) (Nat.fib d)) (hn : 1 ≤ n)
    (hd : Odd d) :
    ((genFibSubseqSubmonoid a b n d).numericalGenus : ℚ) =
      (((genFib a b n : ℚ) - 1) * ((genFib a b (n + d) : ℚ) - 1)) / 2 := by
  rw [genFibSubseqSubmonoid_eq_closure_pair_of_odd hn hd]
  exact numericalGenus_closure_pair_rat (genFib_pos ha hb hn)
    (genFib_pos ha hb (by omega)) (coprime_genFib_self_add_of_coprime_fib hab hn hfd)

/-- **Theorem `\label{odd_case}` (iv)**: when `d` is odd, `1 ≤ a`, `1 ≤ b`, `1 ≤ n`,
`gcd(a, b) = 1`, and `gcd(V_n, F_d) = 1`, the pseudo-Frobenius set of
`S = ⟨V_n, V_{n + d}, V_{n + 2 d}, …⟩` is `{(V_n - 1)(V_{n + d} - 1) - 1}`. -/
theorem pseudoFrobeniusSet_genFibSubseqSubmonoid_of_odd {a b n d : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : Nat.Coprime a b) (hfd : Nat.Coprime (genFib a b n) (Nat.fib d)) (hn : 1 ≤ n)
    (hd : Odd d) :
    (genFibSubseqSubmonoid a b n d).pseudoFrobeniusSet =
      {((genFib a b n : ℤ) - 1) * ((genFib a b (n + d) : ℤ) - 1) - 1} := by
  rw [genFibSubseqSubmonoid_eq_closure_pair_of_odd hn hd,
    pseudoFrobeniusSet_closure_pair (genFib_pos ha hb hn) (genFib_pos ha hb (by omega))
      (coprime_genFib_self_add_of_coprime_fib hab hn hfd)]
  ring_nf

/-- **Theorem `\label{odd_case}` (combined summary)**: for `d` odd, `1 ≤ a`, `1 ≤ b`, `1 ≤ n`,
`gcd(a, b) = 1`, `gcd(V_n, F_d) = 1`, and `1 < V_n`, `1 < V_{n + d}`, the numerical semigroup
`S = ⟨V_n, V_{n + d}, V_{n + 2 d}, …⟩` satisfies:
(i) `e(S) = 2`;
(ii) `F(S) = (V_n - 1)(V_{n + d} - 1) - 1`;
(iii) `g(S) = (V_n - 1)(V_{n + d} - 1) / 2` in `ℚ`;
(iv) `PF(S) = {(V_n - 1)(V_{n + d} - 1) - 1}`. -/
theorem odd_case_summary {a b n d : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : Nat.Coprime a b)
    (hfd : Nat.Coprime (genFib a b n) (Nat.fib d)) (hn : 1 ≤ n) (hd : Odd d)
    (hn1 : 1 < genFib a b n) (hnd1 : 1 < genFib a b (n + d)) :
    (genFibSubseqSubmonoid a b n d).embeddingDimension = 2 ∧
      (genFibSubseqSubmonoid a b n d).numericalFrobenius =
        ((genFib a b n : ℤ) - 1) * ((genFib a b (n + d) : ℤ) - 1) - 1 ∧
      ((genFibSubseqSubmonoid a b n d).numericalGenus : ℚ) =
        (((genFib a b n : ℚ) - 1) * ((genFib a b (n + d) : ℚ) - 1)) / 2 ∧
      (genFibSubseqSubmonoid a b n d).pseudoFrobeniusSet =
        {((genFib a b n : ℤ) - 1) * ((genFib a b (n + d) : ℤ) - 1) - 1} :=
  ⟨embeddingDimension_genFibSubseqSubmonoid_of_odd hab hfd hn hd hn1 hnd1,
    numericalFrobenius_genFibSubseqSubmonoid_of_odd hab hfd hn hd,
    numericalGenus_genFibSubseqSubmonoid_of_odd_rat ha hb hab hfd hn hd,
    pseudoFrobeniusSet_genFibSubseqSubmonoid_of_odd ha hb hab hfd hn hd⟩

/-! ### Non-Vacuity Witnesses -/

/-- Non-vacuous witness on the Fibonacci subsequence `⟨F_4, F_7, F_{10}, …⟩ = ⟨3, 13⟩`:
`e(S) = 2`, `F(S) = 23`, `g(S) = 12`, and `PF(S) = {23}`. -/
example :
    (genFibSubseqSubmonoid 1 1 4 3).embeddingDimension = 2 ∧
      (genFibSubseqSubmonoid 1 1 4 3).numericalFrobenius = 23 ∧
      ((genFibSubseqSubmonoid 1 1 4 3).numericalGenus : ℚ) = 12 ∧
      (genFibSubseqSubmonoid 1 1 4 3).pseudoFrobeniusSet = {23} := by
  have h := odd_case_summary (a := 1) (b := 1) (n := 4) (d := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  norm_num at h ⊢
  exact h

/-- Non-vacuous witness on the Lucas subsequence `⟨L_2, L_5, L_8, …⟩ = ⟨3, 11⟩`:
`e(S) = 2`, `F(S) = 19`, `g(S) = 10`, and `PF(S) = {19}`. -/
example :
    (genFibSubseqSubmonoid 1 3 2 3).embeddingDimension = 2 ∧
      (genFibSubseqSubmonoid 1 3 2 3).numericalFrobenius = 19 ∧
      ((genFibSubseqSubmonoid 1 3 2 3).numericalGenus : ℚ) = 10 ∧
      (genFibSubseqSubmonoid 1 3 2 3).pseudoFrobeniusSet = {19} := by
  have h := odd_case_summary (a := 1) (b := 3) (n := 2) (d := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  norm_num at h ⊢
  exact h

end Papers.arxiv_2411_04465
