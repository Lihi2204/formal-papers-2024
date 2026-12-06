module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santak Panda, Kartikeya Rai, Amitabha
   Tripathi, "On the Frobenius Problem for Some Generalized Fibonacci Subsequences -- I",
   arXiv:2411.04465v1, https://arxiv.org/abs/2411.04465. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_04465.GreedyEvenFib
public import PaperLib.NumberTheory.NumericalSemigroup.Apery
public import PaperLib.NumberTheory.NumericalSemigroup.PseudoFrobenius
public import PaperLib.AlgebraicGeometry.Singularity.WeierstrassSemigroup

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Apéry Set, Frobenius Number, Embedding Dimension, and Genus in the `d = 2` Case

This module formalizes the second half of Section 4 (`main.tex:530-724`) of Santak
Panda, Kartikeya Rai, and Amitabha Tripathi, *On the Frobenius Problem for Some Generalized
Fibonacci Subsequences -- I* (`arXiv:2411.04465v1`), determining the Apéry set, Frobenius number,
embedding dimension, and genus of `S = ⟨V_n, V_{n + 2}, V_{n + 4}, …⟩`:
- Theorem 4.6 (`aperySet_genFibSubseqSubmonoid_two`,
  `aperySet_genFibSubseqSubmonoid_two_union_zero`): `Ap(S, V_n) = {s(x) | 1 ≤ x ≤ V_n - 1} ∪ {0}`;
- Theorem 4.7 (`numericalFrobenius_genFibSubseqSubmonoid_two`,
  `two_mul_mul_numericalGenus_genFibSubseqSubmonoid_two`,
  `numericalGenus_genFibSubseqSubmonoid_two_rat`): general formulas for `F(S)` and `g(S)` in
  terms of `s(x)`;
- Corollary 4.8 (`numericalFrobenius_fibSubseq_two`,
  `numericalFrobenius_lucasSubseq_two`): explicit Frobenius numbers `F_{2n} - F_{n + 2}` for
  Fibonacci subsequences (`n ≥ 3`) and `L_{2n + 1} + L_{2n - 1} - L_{n + 2}` for Lucas
  subsequences (`n ≥ 4`);
- Theorem 4.9 (`minimalGenerators_genFibSubseqSubmonoid_two`,
  `embeddingDimension_genFibSubseqSubmonoid_two`): minimal generating set
  `{V_n, V_{n + 2}, …, V_{n + 2(κ - 1)}}` and embedding dimension `e(S) = κ` where
  `F_{2(κ - 1)} ≤ V_n - 1 < F_{2κ}`;
- Corollary 4.10 (`embeddingDimension_fibSubseq_two`,
  `embeddingDimension_lucasSubseq_two`): `e(S) = ⌊(n + 1) / 2⌋` for Fibonacci subsequences
  (`n ≥ 3`) and `e(S) = ⌊(n + 3) / 2⌋` for Lucas subsequences (`n ≥ 4`);
- Theorem 4.11 (`fibGenusSigma`, `fibGenusRho`,
  `numericalGenus_fibSubseq_two_nat`, `numericalGenus_fibSubseq_two`): closed recurrence formula
  for the genus of `⟨F_n, F_{n + 2}, F_{n + 4}, …⟩`.

## Main declarations

- `Papers.arxiv_2411_04465.aperySet_genFibSubseqSubmonoid_two`: Theorem 4.6 (`main.tex:530`).
- `Papers.arxiv_2411_04465.numericalFrobenius_genFibSubseqSubmonoid_two`,
  `Papers.arxiv_2411_04465.two_mul_mul_numericalGenus_genFibSubseqSubmonoid_two`,
  `Papers.arxiv_2411_04465.numericalGenus_genFibSubseqSubmonoid_two_rat`: Theorem 4.7
  (`main.tex:544`).
- `Papers.arxiv_2411_04465.numericalFrobenius_fibSubseq_two`,
  `Papers.arxiv_2411_04465.numericalFrobenius_lucasSubseq_two`: Corollary 4.8 (`main.tex:561`).
- `Papers.arxiv_2411_04465.minimalGenerators_genFibSubseqSubmonoid_two`,
  `Papers.arxiv_2411_04465.embeddingDimension_genFibSubseqSubmonoid_two`: Theorem 4.9
  (`main.tex:579`).
- `Papers.arxiv_2411_04465.embeddingDimension_fibSubseq_two`,
  `Papers.arxiv_2411_04465.embeddingDimension_lucasSubseq_two`: Corollary 4.10 (`main.tex:629`).
- `Papers.arxiv_2411_04465.fibGenusSigma`, `Papers.arxiv_2411_04465.fibGenusRho`,
  `Papers.arxiv_2411_04465.numericalGenus_fibSubseq_two_nat`,
  `Papers.arxiv_2411_04465.numericalGenus_fibSubseq_two`: Theorem 4.11 (`main.tex:653`).

## Formalization Notes

`numericalGenus_fibSubseq_two_nat` and `numericalGenus_fibSubseq_two` make explicit `3 ≤ n`
(matching Corollaries 4.8(i) and 4.10(i)) and define `fibGenusRho` uniformly for `k ≥ 1` so that
`n = 3` (`κ = 2`, `ρ_1 = F_{n+2}`) is covered.
-/

public section

namespace Papers.arxiv_2411_04465

open Finset AddSubmonoid

/-! ### Auxiliary Structural Lemmas for `S = ⟨V_n, V_{n + 2}, V_{n + 4}, …⟩` -/

/-- When `gcd(a, b) = 1` and `1 ≤ n`, `S = ⟨V_n, V_{n + 2}, V_{n + 4}, …⟩` is a numerical
semigroup (since `F_2 = 1`). -/
theorem isNumericalSemigroup_genFibSubseqSubmonoid_two {a b n : ℕ} (hab : Nat.Coprime a b)
    (hn : 1 ≤ n) :
    (genFibSubseqSubmonoid a b n 2).IsNumericalSemigroup :=
  (isNumericalSemigroup_genFibSubseqSubmonoid_iff hn (by omega : 1 ≤ 2)).mpr
    ⟨hab, by simp⟩

/-- When `gcd(a, b) = 1` and `1 ≤ n`, consecutive even-step terms satisfy
`gcd(V_n, V_{n + 2}) = 1`. -/
theorem coprime_genFib_self_add_two {a b n : ℕ} (hab : Nat.Coprime a b) (hn : 1 ≤ n) :
    Nat.Coprime (genFib a b n) (genFib a b (n + 2)) := by
  rw [Nat.coprime_iff_gcd_eq_one, gcd_genFib_self_add_eq_gcd_fib hab hn 2]
  simp

private lemma genFib_add_two_mul_mem (a b n i : ℕ) :
    genFib a b (n + 2 * i) ∈ genFibSubseqSubmonoid a b n 2 := by
  rw [Nat.mul_comm 2 i]
  exact genFib_add_mul_mem_genFibSubseqSubmonoid a b n 2 i

/-- Every greedy weight `s(x)` belongs to `S = ⟨V_n, V_{n + 2}, V_{n + 4}, …⟩`. -/
theorem greedyWeight_mem_genFibSubseqSubmonoid_two (a b n x : ℕ) :
    greedyWeight a b n x ∈ genFibSubseqSubmonoid a b n 2 := by
  rw [greedyWeight_def]
  refine sum_mem fun i _ ↦ ?_
  simpa [smul_eq_mul] using nsmul_mem (genFib_add_two_mul_mem a b n i) (greedyDigit x i)

private lemma mem_genFibSubseqSubmonoid_two_iff {a b n t : ℕ} :
    t ∈ genFibSubseqSubmonoid a b n 2 ↔
      ∃ (M : ℕ) (α : ℕ → ℕ),
        t = α 0 * genFib a b n + ∑ i ∈ Icc 1 M, α i * genFib a b (n + 2 * i) := by
  constructor
  · intro ht
    rw [genFibSubseqSubmonoid_def] at ht
    induction ht using AddSubmonoid.closure_induction with
    | mem _ hk =>
      obtain ⟨k, rfl⟩ := hk
      rcases eq_or_ne k 0 with rfl | hk0
      · exact ⟨0, fun _ ↦ 1, by simp⟩
      · refine ⟨k, fun i ↦ if i = k then 1 else 0, ?_⟩
        dsimp only
        have h0 : (if (0 : ℕ) = k then 1 else 0) = 0 :=
          ite_eq_right_iff.mpr fun h ↦ absurd h.symm hk0
        rw [h0, zero_mul, zero_add, sum_eq_single k, Nat.mul_comm k 2]
        · simp
        · intro i _ hne
          simp [hne]
        · intro hnot
          exfalso
          exact hnot (mem_Icc.mpr ⟨Nat.pos_of_ne_zero hk0, le_rfl⟩)
    | zero => exact ⟨0, fun _ ↦ 0, by simp⟩
    | add _ _ _ _ ih1 ih2 =>
      obtain ⟨M₁, α₁, rfl⟩ := ih1
      obtain ⟨M₂, α₂, rfl⟩ := ih2
      refine ⟨max M₁ M₂, fun i ↦ (if i ≤ M₁ then α₁ i else 0) + (if i ≤ M₂ then α₂ i else 0), ?_⟩
      dsimp only
      simp only [Nat.zero_le, ↓reduceIte]
      have h1 :
          ∑ i ∈ Icc 1 (max M₁ M₂), (if i ≤ M₁ then α₁ i else 0) * genFib a b (n + 2 * i) =
            ∑ i ∈ Icc 1 M₁, α₁ i * genFib a b (n + 2 * i) := by
        rw [← sum_subset (s₁ := Icc 1 M₁) (s₂ := Icc 1 (max M₁ M₂))]
        · apply sum_congr rfl
          intro i hi
          simp [(mem_Icc.mp hi).2]
        · intro i hi
          simp only [mem_Icc] at hi ⊢
          omega
        · intro i hi hnot
          simp only [mem_Icc] at hi hnot
          have hle : ¬ i ≤ M₁ := by omega
          simp [hle]
      have h2 :
          ∑ i ∈ Icc 1 (max M₁ M₂), (if i ≤ M₂ then α₂ i else 0) * genFib a b (n + 2 * i) =
            ∑ i ∈ Icc 1 M₂, α₂ i * genFib a b (n + 2 * i) := by
        rw [← sum_subset (s₁ := Icc 1 M₂) (s₂ := Icc 1 (max M₁ M₂))]
        · apply sum_congr rfl
          intro i hi
          simp [(mem_Icc.mp hi).2]
        · intro i hi
          simp only [mem_Icc] at hi ⊢
          omega
        · intro i hi hnot
          simp only [mem_Icc] at hi hnot
          have hle : ¬ i ≤ M₂ := by omega
          simp [hle]
      have hsplit :
          ∑ i ∈ Icc 1 (max M₁ M₂),
              ((if i ≤ M₁ then α₁ i else 0) + (if i ≤ M₂ then α₂ i else 0)) *
                genFib a b (n + 2 * i) =
            (∑ i ∈ Icc 1 (max M₁ M₂), (if i ≤ M₁ then α₁ i else 0) * genFib a b (n + 2 * i)) +
              ∑ i ∈ Icc 1 (max M₁ M₂), (if i ≤ M₂ then α₂ i else 0) * genFib a b (n + 2 * i) := by
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro i _
        ring
      rw [hsplit, h1, h2]
      ring
  · rintro ⟨M, α, rfl⟩
    refine add_mem ?_ (sum_mem fun i _ ↦ ?_)
    · simpa [smul_eq_mul] using
        nsmul_mem (genFib_add_mul_mem_genFibSubseqSubmonoid a b n 2 0) (α 0)
    · simpa [smul_eq_mul] using nsmul_mem (genFib_add_two_mul_mem a b n i) (α i)

private lemma sum_Icc_mul_genFib_modEq (a b : ℕ) {n : ℕ} (hn : 1 ≤ n) (M : ℕ) (α : ℕ → ℕ) :
    (∑ i ∈ Icc 1 M, α i * genFib a b (n + 2 * i)) ≡
      genFib a b (n + 2) * ∑ i ∈ Icc 1 M, α i * Nat.fib (2 * i) [MOD genFib a b n] := by
  have hsum :
      (∑ i ∈ Icc 1 M, α i * genFib a b (n + 2 * i)) ≡
        ∑ i ∈ Icc 1 M, α i * (genFib a b (n + 2) * Nat.fib (2 * i)) [MOD genFib a b n] := by
    induction M with
    | zero =>
      simp only [Icc_eq_empty_of_lt (by omega : 1 > 0), sum_empty]
      exact Nat.ModEq.refl 0
    | succ M ih =>
      have hIcc : Icc 1 (M + 1) = insert (M + 1) (Icc 1 M) := by
        ext i
        simp only [mem_Icc, mem_insert]
        omega
      rw [hIcc, sum_insert (by simp only [mem_Icc]; omega),
        sum_insert (by simp only [mem_Icc]; omega)]
      have hterm :=
        (genFib_add_mul_modEq a b hn (by omega : 1 ≤ M + 1) (by omega : 1 ≤ 2)).mul_left
          (α (M + 1))
      rw [Nat.mul_comm (M + 1) 2] at hterm
      exact hterm.add ih
  have hrhs :
      (∑ i ∈ Icc 1 M, α i * (genFib a b (n + 2) * Nat.fib (2 * i))) =
        genFib a b (n + 2) * ∑ i ∈ Icc 1 M, α i * Nat.fib (2 * i) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  rwa [hrhs] at hsum

private lemma greedyWeight_mem_aperySet_of_lt {a b n x : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : Nat.Coprime a b) (hn : 1 ≤ n) (hx : x < genFib a b n) :
    greedyWeight a b n x ∈ (genFibSubseqSubmonoid a b n 2).aperySet (genFib a b n) := by
  have hV_mem : genFib a b n ∈ genFibSubseqSubmonoid a b n 2 := by
    simpa using genFib_add_mul_mem_genFibSubseqSubmonoid a b n 2 0
  have hV_pos : 0 < genFib a b n := genFib_pos ha hb hn
  rw [mem_aperySet_iff_isLeast hV_mem hV_pos]
  refine ⟨⟨greedyWeight_mem_genFibSubseqSubmonoid_two a b n x, rfl⟩, fun t ⟨htS, htmod⟩ ↦ ?_⟩
  obtain ⟨M, α, rfl⟩ := mem_genFibSubseqSubmonoid_two_iff.mp htS
  set y := ∑ i ∈ Icc 1 M, α i * Nat.fib (2 * i)
  have ht_mod_sum :
      α 0 * genFib a b n + ∑ i ∈ Icc 1 M, α i * genFib a b (n + 2 * i) ≡
        ∑ i ∈ Icc 1 M, α i * genFib a b (n + 2 * i) [MOD genFib a b n] := by
    rw [Nat.ModEq, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod]
  have hy_mul_mod :
      genFib a b (n + 2) * y ≡ genFib a b (n + 2) * x [MOD genFib a b n] :=
    (sum_Icc_mul_genFib_modEq a b hn M α).symm.trans
      (ht_mod_sum.symm.trans (htmod.trans (greedyWeight_modEq a b hn x)))
  have hy_mod_x : y ≡ x [MOD genFib a b n] :=
    Nat.ModEq.cancel_left_of_coprime (coprime_genFib_self_add_two hab hn) hy_mul_mod
  have hxy : x ≤ y := by
    have hmod : y % genFib a b n = x := by
      rw [Nat.ModEq, Nat.mod_eq_of_lt hx] at hy_mod_x
      exact hy_mod_x
    rw [← hmod]
    exact Nat.mod_le y (genFib a b n)
  calc
    greedyWeight a b n x ≤ greedyWeight a b n y := (greedyWeight_strictMono ha hb hn).monotone hxy
    _ ≤ ∑ i ∈ Icc 1 M, α i * genFib a b (n + 2 * i) := greedyWeight_sum_mul_fib_le hn M α
    _ ≤ α 0 * genFib a b n + ∑ i ∈ Icc 1 M, α i * genFib a b (n + 2 * i) := Nat.le_add_left _ _

/-! ### Theorem 4.6 (`main.tex:530`): Apéry Set of `⟨V_n, V_{n + 2}, V_{n + 4}, …⟩` -/

/-- **Theorem 4.6 (`main.tex:530`)**: when `1 ≤ a`, `1 ≤ b`, `1 ≤ n`, and `gcd(a, b) = 1`, the
Apéry set of `S = ⟨V_n, V_{n + 2}, V_{n + 4}, …⟩` with respect to `V_n` is
`{s(x) | x < V_n}`. -/
theorem aperySet_genFibSubseqSubmonoid_two {a b n : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : Nat.Coprime a b) (hn : 1 ≤ n) :
    (genFibSubseqSubmonoid a b n 2).aperySet (genFib a b n) =
      (greedyWeight a b n) '' Set.Iio (genFib a b n) := by
  have hS : (genFibSubseqSubmonoid a b n 2).IsNumericalSemigroup :=
    isNumericalSemigroup_genFibSubseqSubmonoid_two hab hn
  have hV_mem : genFib a b n ∈ genFibSubseqSubmonoid a b n 2 := by
    simpa using genFib_add_mul_mem_genFibSubseqSubmonoid a b n 2 0
  have hfin := hS.finite_aperySet (genFib a b n)
  have hsub_fin :
      (Finset.range (genFib a b n)).image (greedyWeight a b n) ⊆ hfin.toFinset := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
    exact hfin.mem_toFinset.mpr
      (greedyWeight_mem_aperySet_of_lt ha hb hab hn (Finset.mem_range.mp hx))
  have hcard_eq :
      hfin.toFinset.card ≤ ((Finset.range (genFib a b n)).image (greedyWeight a b n)).card := by
    rw [Finset.card_image_of_injective _ (greedyWeight_strictMono ha hb hn).injective,
      Finset.card_range, hS.card_toFinset_aperySet hV_mem]
  have heq_fin :
      (Finset.range (genFib a b n)).image (greedyWeight a b n) = hfin.toFinset :=
    Finset.eq_of_subset_of_card_le hsub_fin hcard_eq
  ext w
  rw [← hfin.mem_toFinset, ← heq_fin, Finset.mem_image]
  simp only [Finset.mem_range, Set.mem_image, Set.mem_Iio]

/-- **Theorem 4.6 (`main.tex:530`, nonzero-range union form)**:
`Ap(S, V_n) = {s(x) | 1 ≤ x ≤ V_n - 1} ∪ {0}`. -/
theorem aperySet_genFibSubseqSubmonoid_two_union_zero {a b n : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : Nat.Coprime a b) (hn : 1 ≤ n) :
    (genFibSubseqSubmonoid a b n 2).aperySet (genFib a b n) =
      ((greedyWeight a b n) '' Set.Icc 1 (genFib a b n - 1)) ∪ {0} := by
  have hV_pos : 0 < genFib a b n := genFib_pos ha hb hn
  have hIio : Set.Iio (genFib a b n) = insert 0 (Set.Icc 1 (genFib a b n - 1)) := by
    ext x
    simp only [Set.mem_Iio, Set.mem_insert_iff, Set.mem_Icc]
    omega
  rw [aperySet_genFibSubseqSubmonoid_two ha hb hab hn, hIio, Set.image_insert_eq,
    greedyWeight_zero, Set.insert_eq, Set.union_comm]

/-! ### Theorem 4.7 (`main.tex:544`) and Corollary 4.8 (`main.tex:561`) -/

/-- **Theorem 4.7(i) (`main.tex:548`)**: when `1 ≤ a`, `1 ≤ b`, `1 ≤ n`, and `gcd(a, b) = 1`, the
Frobenius number of `S = ⟨V_n, V_{n + 2}, V_{n + 4}, …⟩` is `s(V_n - 1) - V_n`. -/
theorem numericalFrobenius_genFibSubseqSubmonoid_two {a b n : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : Nat.Coprime a b) (hn : 1 ≤ n) :
    (genFibSubseqSubmonoid a b n 2).numericalFrobenius =
      (greedyWeight a b n (genFib a b n - 1) : ℤ) - (genFib a b n : ℤ) := by
  have hS : (genFibSubseqSubmonoid a b n 2).IsNumericalSemigroup :=
    isNumericalSemigroup_genFibSubseqSubmonoid_two hab hn
  have hV_mem : genFib a b n ∈ genFibSubseqSubmonoid a b n 2 := by
    simpa using genFib_add_mul_mem_genFibSubseqSubmonoid a b n 2 0
  have hV_pos : 0 < genFib a b n := genFib_pos ha hb hn
  rw [numericalFrobenius_eq_sSup_aperySet_sub hS hV_mem hV_pos]
  congr 2
  rw [aperySet_genFibSubseqSubmonoid_two ha hb hab hn]
  apply le_antisymm
  · refine csSup_le ⟨0, ⟨0, hV_pos, greedyWeight_zero a b n⟩⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (greedyWeight_strictMono ha hb hn).monotone (Nat.le_sub_one_of_lt hx)
  · have hbdd : BddAbove ((greedyWeight a b n) '' Set.Iio (genFib a b n)) := by
      rw [← aperySet_genFibSubseqSubmonoid_two ha hb hab hn]
      exact (hS.finite_aperySet (genFib a b n)).bddAbove
    exact le_csSup hbdd ⟨genFib a b n - 1, Nat.sub_lt hV_pos Nat.one_pos, rfl⟩

/-- **Theorem 4.7(ii) (`main.tex:550`), natural-number form**:
`2 * V_n * g(S) + V_n * (V_n - 1) = 2 * ∑ x ∈ Icc 1 (V_n - 1), s(x)`. -/
theorem two_mul_mul_numericalGenus_genFibSubseqSubmonoid_two {a b n : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : Nat.Coprime a b) (hn : 1 ≤ n) :
    2 * genFib a b n * (genFibSubseqSubmonoid a b n 2).numericalGenus +
        genFib a b n * (genFib a b n - 1) =
      2 * ∑ x ∈ Icc 1 (genFib a b n - 1), greedyWeight a b n x := by
  have hS : (genFibSubseqSubmonoid a b n 2).IsNumericalSemigroup :=
    isNumericalSemigroup_genFibSubseqSubmonoid_two hab hn
  have hV_mem : genFib a b n ∈ genFibSubseqSubmonoid a b n 2 := by
    simpa using genFib_add_mul_mem_genFibSubseqSubmonoid a b n 2 0
  have hV_pos : 0 < genFib a b n := genFib_pos ha hb hn
  rw [two_mul_mul_numericalGenus_add hS hV_mem hV_pos]
  congr 1
  have hfin := hS.finite_aperySet (genFib a b n)
  have heq_fin :
      hfin.toFinset = (Finset.range (genFib a b n)).image (greedyWeight a b n) := by
    ext w
    rw [hfin.mem_toFinset, aperySet_genFibSubseqSubmonoid_two ha hb hab hn, Finset.mem_image]
    simp only [Set.mem_image, Set.mem_Iio, Finset.mem_range]
  rw [heq_fin, Finset.sum_image (greedyWeight_strictMono ha hb hn).injective.injOn]
  have hrange :
      Finset.range (genFib a b n) = insert 0 (Icc 1 (genFib a b n - 1)) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert, mem_Icc]
    omega
  rw [hrange, sum_insert (by simp), greedyWeight_zero, zero_add]

/-- **Theorem 4.7(ii) (`main.tex:550`), rational form**:
`g(S) = (∑_{x = 1}^{V_n - 1} s(x)) / V_n - (V_n - 1) / 2` in `ℚ`. -/
theorem numericalGenus_genFibSubseqSubmonoid_two_rat {a b n : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : Nat.Coprime a b) (hn : 1 ≤ n) :
    ((genFibSubseqSubmonoid a b n 2).numericalGenus : ℚ) =
      (∑ x ∈ Icc 1 (genFib a b n - 1), (greedyWeight a b n x : ℚ)) / (genFib a b n : ℚ) -
        ((genFib a b n : ℚ) - 1) / 2 := by
  have hV_pos : 0 < genFib a b n := genFib_pos ha hb hn
  have hV_ne : (genFib a b n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hV_pos.ne'
  have hmul :
      ((2 * genFib a b n * (genFibSubseqSubmonoid a b n 2).numericalGenus +
          genFib a b n * (genFib a b n - 1) : ℕ) : ℚ) =
        ((2 * ∑ x ∈ Icc 1 (genFib a b n - 1), greedyWeight a b n x : ℕ) : ℚ) := by
    rw [two_mul_mul_numericalGenus_genFibSubseqSubmonoid_two ha hb hab hn]
  push_cast [hV_pos] at hmul
  field_simp
  linarith

/-- **Corollary 4.8(i) (`main.tex:565`)**: for `n ≥ 3`, the Frobenius number of
`S = ⟨F_n, F_{n + 2}, F_{n + 4}, …⟩` is `F_{2n} - F_{n + 2}`. -/
theorem numericalFrobenius_fibSubseq_two {n : ℕ} (hn : 3 ≤ n) :
    (genFibSubseqSubmonoid 1 1 n 2).numericalFrobenius =
      (Nat.fib (2 * n) : ℤ) - (Nat.fib (n + 2) : ℤ) := by
  rw [numericalFrobenius_genFibSubseqSubmonoid_two le_rfl le_rfl (by decide) (by omega)]
  simp only [genFib_one_one_eq_fib]
  rw [greedyWeight_fib_sub_one (by omega : 1 ≤ n) (by omega : 2 < n)]
  simp only [genFib_one_one_eq_fib]
  have h2n : n + n = 2 * n := by omega
  have hle : Nat.fib (n + 1) ≤ Nat.fib (2 * n) := Nat.fib_mono (by omega)
  have hrec : (Nat.fib (n + 2) : ℤ) = (Nat.fib (n + 1) : ℤ) + (Nat.fib n : ℤ) := by
    exact_mod_cast (by rw [Nat.fib_add_two, Nat.add_comm] :
      Nat.fib (n + 2) = Nat.fib (n + 1) + Nat.fib n)
  rw [h2n, Nat.cast_sub hle]
  linarith

/-- **Corollary 4.8(ii) (`main.tex:567`)**: for `n ≥ 4`, the Frobenius number of
`S = ⟨L_n, L_{n + 2}, L_{n + 4}, …⟩` is `L_{2n + 1} + L_{2n - 1} - L_{n + 2}`. -/
theorem numericalFrobenius_lucasSubseq_two {n : ℕ} (hn : 4 ≤ n) :
    (genFibSubseqSubmonoid 1 3 n 2).numericalFrobenius =
      (lucasSeq (2 * n + 1) + lucasSeq (2 * n - 1) : ℤ) - (lucasSeq (n + 2) : ℤ) := by
  rw [numericalFrobenius_genFibSubseqSubmonoid_two le_rfl (by decide) (by decide) (by omega),
    genFib_one_three_eq_lucasSeq (by omega : 1 ≤ n),
    greedyWeight_lucasSeq_sub_one (by omega : 1 ≤ n) (by omega : 3 < n),
    genFib_one_three_eq_lucasSeq (by omega : 1 ≤ n + n + 1),
    genFib_one_three_eq_lucasSeq (by omega : 1 ≤ n + n - 1),
    genFib_one_three_eq_lucasSeq (by omega : 1 ≤ n + 1)]
  have hle : lucasSeq (n + 1) ≤ lucasSeq (n + n + 1) + lucasSeq (n + n - 1) := by
    have h1 : genFib 1 3 (n + 1) ≤ genFib 1 3 (n + n + 1) :=
      genFib_monoOn 1 3 (by omega : 2 ≤ n + 1) (by omega : 2 ≤ n + n + 1) (by omega)
    rw [genFib_one_three_eq_lucasSeq (by omega : 1 ≤ n + 1),
      genFib_one_three_eq_lucasSeq (by omega : 1 ≤ n + n + 1)] at h1
    omega
  have h2n1 : n + n + 1 = 2 * n + 1 := by omega
  have h2n2 : n + n - 1 = 2 * n - 1 := by omega
  have hrec : (lucasSeq (n + 2) : ℤ) = (lucasSeq (n + 1) : ℤ) + (lucasSeq n : ℤ) := by
    exact_mod_cast lucasSeq_add_two n
  rw [Nat.cast_sub hle, h2n1, h2n2]
  push_cast
  linarith

/-! ### Theorem 4.9 (`main.tex:579`) and Corollary 4.10 (`main.tex:629`) -/

/-- Characterization of `κ = evenFibIdx (V_n - 1) + 1`: `1 ≤ κ` and
`F_{2(κ - 1)} ≤ V_n - 1 < F_{2κ}`. -/
theorem evenFibIdx_sub_one_add_one_spec {a b n : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hn : 1 ≤ n) :
    let κ := evenFibIdx (genFib a b n - 1) + 1
    1 ≤ κ ∧ Nat.fib (2 * (κ - 1)) ≤ genFib a b n - 1 ∧ genFib a b n - 1 < Nat.fib (2 * κ) := by
  dsimp only
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (genFib_pos ha hb hn)) with hV1 | hV2
  · rw [← hV1]
    simp
  · have hx1 : 1 ≤ genFib a b n - 1 := by omega
    have hk1 : 1 ≤ evenFibIdx (genFib a b n - 1) := one_le_evenFibIdx hx1
    have hlo := fib_two_mul_evenFibIdx_le hx1
    have hhi := lt_fib_two_mul_evenFibIdx_add_two (genFib a b n - 1)
    have hidx : 2 * (evenFibIdx (genFib a b n - 1) + 1) =
        2 * evenFibIdx (genFib a b n - 1) + 2 := by omega
    rw [Nat.add_sub_cancel, hidx]
    exact ⟨by omega, hlo, hhi⟩

/-- Uniqueness characterization of `κ = evenFibIdx (V_n - 1) + 1`: for `1 ≤ κ`,
`evenFibIdx (V_n - 1) + 1 = κ ↔ F_{2(κ - 1)} ≤ V_n - 1 ∧ V_n - 1 < F_{2κ}`. -/
theorem evenFibIdx_sub_one_add_one_eq_iff {a b n κ : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hn : 1 ≤ n)
    (hκ : 1 ≤ κ) :
    evenFibIdx (genFib a b n - 1) + 1 = κ ↔
      Nat.fib (2 * (κ - 1)) ≤ genFib a b n - 1 ∧ genFib a b n - 1 < Nat.fib (2 * κ) := by
  constructor
  · rintro rfl
    exact ⟨(evenFibIdx_sub_one_add_one_spec ha hb hn).2.1,
      (evenFibIdx_sub_one_add_one_spec ha hb hn).2.2⟩
  · rintro ⟨hlo, hhi⟩
    rcases eq_or_lt_of_le hκ with rfl | hκ2
    · simp only [Nat.sub_self, Nat.mul_zero, Nat.fib_zero, Nat.mul_one] at hlo hhi
      have hfib2 : Nat.fib 2 = 1 := rfl
      have hsub0 : genFib a b n - 1 = 0 := by omega
      simp [hsub0]
    · have hiff := (evenFibIdx_eq_iff (x := genFib a b n - 1) (k := κ - 1) (by omega)).mpr
        ⟨hlo, by rwa [show 2 * (κ - 1) + 2 = 2 * κ by omega]⟩
      omega

private lemma genFib_lt_genFib_add_two_mul {a b n j : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hn : 1 ≤ n)
    (hj : 1 ≤ j) :
    genFib a b n < genFib a b (n + 2 * j) := by
  have h1 : genFib a b n < genFib a b (n + 2) := by
    rw [genFib_add_two a b hn]
    have hpos : 0 < genFib a b (n + 1) := genFib_pos ha hb (by omega)
    omega
  have h2 : genFib a b (n + 2) ≤ genFib a b (n + 2 * j) :=
    genFib_monoOn a b (by omega : 2 ≤ n + 2) (by omega : 2 ≤ n + 2 * j) (by omega)
  exact lt_of_lt_of_le h1 h2

private lemma genFib_add_two_mul_strictMono {a b n : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hn : 1 ≤ n) :
    StrictMono (fun i ↦ genFib a b (n + 2 * i)) := by
  intro i j hij
  dsimp only
  rcases eq_or_ne i 0 with rfl | hi0
  · simpa using genFib_lt_genFib_add_two_mul ha hb hn (by omega : 1 ≤ j)
  · exact genFib_strictMonoOn ha hb (by omega : 2 ≤ n + 2 * i) (by omega : 2 ≤ n + 2 * j)
      (by omega)

private lemma shift_one_fib_two_mul_add_one {k m : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ k - 1)
    (lam : ℕ → ℕ) (hlam_top : 1 ≤ lam (k - 1))
    (hlam_sum : ∑ j ∈ Icc 1 (k - 1), lam j * Nat.fib (2 * j) = Nat.fib (2 * k) - Nat.fib (2 * m)) :
    ∑ j ∈ Icc 1 (k - 1),
        (lam j - (if j = k - 1 then 1 else 0) + (if j = m then 1 else 0)) * Nat.fib (2 * j) =
      Nat.fib (2 * k - 1) := by
  have htop_mem : k - 1 ∈ Icc 1 (k - 1) := mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hm_mem : m ∈ Icc 1 (k - 1) := mem_Icc.mpr ⟨hm1, hmk⟩
  have hsplit :
      (∑ j ∈ Icc 1 (k - 1),
          (lam j - (if j = k - 1 then 1 else 0) + (if j = m then 1 else 0)) * Nat.fib (2 * j)) +
        Nat.fib (2 * (k - 1)) =
      (∑ j ∈ Icc 1 (k - 1), lam j * Nat.fib (2 * j)) + Nat.fib (2 * m) := by
    have hsub :
        (∑ j ∈ Icc 1 (k - 1),
            (lam j - (if j = k - 1 then 1 else 0) + (if j = m then 1 else 0)) * Nat.fib (2 * j)) +
          (∑ j ∈ Icc 1 (k - 1), (if j = k - 1 then 1 else 0) * Nat.fib (2 * j)) =
        (∑ j ∈ Icc 1 (k - 1), lam j * Nat.fib (2 * j)) +
          ∑ j ∈ Icc 1 (k - 1), (if j = m then 1 else 0) * Nat.fib (2 * j) := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      split_ifs with h1 h2
      · subst h1
        rw [Nat.sub_add_cancel hlam_top]
      · subst h1
        rw [add_zero, Nat.sub_mul, one_mul]
        have hle : Nat.fib (2 * (k - 1)) ≤ lam (k - 1) * Nat.fib (2 * (k - 1)) := by
          simpa using Nat.mul_le_mul_right (Nat.fib (2 * (k - 1))) hlam_top
        omega
      · simp only [Nat.sub_zero, add_mul, one_mul]
        omega
      · simp only [Nat.sub_zero, add_zero]
    have h1 :
        ∑ j ∈ Icc 1 (k - 1), (if j = k - 1 then 1 else 0) * Nat.fib (2 * j) =
          Nat.fib (2 * (k - 1)) := by
      rw [sum_eq_single (k - 1)]
      · simp
      · intro j _ hne
        simp [hne]
      · intro hnot
        exact absurd htop_mem hnot
    have h2 :
        ∑ j ∈ Icc 1 (k - 1), (if j = m then 1 else 0) * Nat.fib (2 * j) = Nat.fib (2 * m) := by
      rw [sum_eq_single m]
      · simp
      · intro j _ hne
        simp [hne]
      · intro hnot
        exact absurd hm_mem hnot
    rwa [h1, h2] at hsub
  have hfib_k : Nat.fib (2 * k) = Nat.fib (2 * (k - 1)) + Nat.fib (2 * k - 1) := by
    have hrec : Nat.fib (2 * (k - 1) + 2) =
        Nat.fib (2 * (k - 1)) + Nat.fib (2 * (k - 1) + 1) := Nat.fib_add_two
    have ha1 : 2 * (k - 1) + 2 = 2 * k := by omega
    have ha2 : 2 * (k - 1) + 1 = 2 * k - 1 := by omega
    rwa [ha1, ha2] at hrec
  have hfib_m_le : Nat.fib (2 * m) ≤ Nat.fib (2 * k) := Nat.fib_mono (by omega)
  omega

private lemma shift_one_genFib_two_mul {a b n k m : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ k - 1)
    (lam : ℕ → ℕ) (hlam_top : 1 ≤ lam (k - 1)) :
    (∑ j ∈ Icc 1 (k - 1),
        (lam j - (if j = k - 1 then 1 else 0) + (if j = m then 1 else 0)) *
          genFib a b (n + 2 * j)) +
      genFib a b (n + 2 * (k - 1)) =
    (∑ j ∈ Icc 1 (k - 1), lam j * genFib a b (n + 2 * j)) + genFib a b (n + 2 * m) := by
  have htop_mem : k - 1 ∈ Icc 1 (k - 1) := mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hm_mem : m ∈ Icc 1 (k - 1) := mem_Icc.mpr ⟨hm1, hmk⟩
  have hsub :
      (∑ j ∈ Icc 1 (k - 1),
          (lam j - (if j = k - 1 then 1 else 0) + (if j = m then 1 else 0)) *
            genFib a b (n + 2 * j)) +
        (∑ j ∈ Icc 1 (k - 1), (if j = k - 1 then 1 else 0) * genFib a b (n + 2 * j)) =
      (∑ j ∈ Icc 1 (k - 1), lam j * genFib a b (n + 2 * j)) +
        ∑ j ∈ Icc 1 (k - 1), (if j = m then 1 else 0) * genFib a b (n + 2 * j) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    split_ifs with h1 h2
    · subst h1
      rw [Nat.sub_add_cancel hlam_top]
    · subst h1
      rw [add_zero, Nat.sub_mul, one_mul]
      have hle :
          genFib a b (n + 2 * (k - 1)) ≤ lam (k - 1) * genFib a b (n + 2 * (k - 1)) := by
        simpa using Nat.mul_le_mul_right (genFib a b (n + 2 * (k - 1))) hlam_top
      omega
    · simp only [Nat.sub_zero, add_mul, one_mul]
      omega
    · simp only [Nat.sub_zero, add_zero]
  have h1 :
      ∑ j ∈ Icc 1 (k - 1), (if j = k - 1 then 1 else 0) * genFib a b (n + 2 * j) =
        genFib a b (n + 2 * (k - 1)) := by
    rw [sum_eq_single (k - 1)]
    · simp
    · intro j _ hne
      simp [hne]
    · intro hnot
      exact absurd htop_mem hnot
  have h2 :
      ∑ j ∈ Icc 1 (k - 1), (if j = m then 1 else 0) * genFib a b (n + 2 * j) =
        genFib a b (n + 2 * m) := by
    rw [sum_eq_single m]
    · simp
    · intro j _ hne
      simp [hne]
    · intro hnot
      exact absurd hm_mem hnot
  rwa [h1, h2] at hsub

private lemma not_mem_closure_lt_of_lt_κ {a b n k : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : Nat.Coprime a b) (hn : 1 ≤ n) (hk1 : 1 ≤ k)
    (hk_lt : k < evenFibIdx (genFib a b n - 1) + 1) :
    genFib a b (n + 2 * k) ∉
      AddSubmonoid.closure ((fun i ↦ genFib a b (n + 2 * i)) '' Set.Iio k) := by
  intro hmem
  have hex_all :
      ∀ w ∈ AddSubmonoid.closure ((fun i ↦ genFib a b (n + 2 * i)) '' Set.Iio k),
        ∃ (μ : ℕ → ℕ),
          w = μ 0 * genFib a b n + ∑ j ∈ Icc 1 (k - 1), μ j * genFib a b (n + 2 * j) := by
    intro w hw
    induction hw using AddSubmonoid.closure_induction with
    | mem _ hi =>
      obtain ⟨i, hi, rfl⟩ := hi
      rw [Set.mem_Iio] at hi
      rcases eq_or_ne i 0 with rfl | hi0
      · refine ⟨fun j ↦ if j = 0 then 1 else 0, ?_⟩
        dsimp only
        simp
      · refine ⟨fun j ↦ if j = i then 1 else 0, ?_⟩
        dsimp only
        have h0 : (if (0 : ℕ) = i then 1 else 0) = 0 :=
          ite_eq_right_iff.mpr fun h ↦ absurd h.symm hi0
        rw [h0, zero_mul, zero_add, sum_eq_single i]
        · simp
        · intro j _ hne
          simp [hne]
        · intro hnot
          exfalso
          exact hnot (mem_Icc.mpr ⟨Nat.pos_of_ne_zero hi0, by omega⟩)
    | zero => exact ⟨fun _ ↦ 0, by simp⟩
    | add _ _ _ _ ih1 ih2 =>
      obtain ⟨μ₁, h1⟩ := ih1
      obtain ⟨μ₂, h2⟩ := ih2
      refine ⟨fun j ↦ μ₁ j + μ₂ j, ?_⟩
      dsimp only
      have hsum :
          ∑ j ∈ Icc 1 (k - 1), (μ₁ j + μ₂ j) * genFib a b (n + 2 * j) =
            (∑ j ∈ Icc 1 (k - 1), μ₁ j * genFib a b (n + 2 * j)) +
              ∑ j ∈ Icc 1 (k - 1), μ₂ j * genFib a b (n + 2 * j) := by
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro j _
        ring
      rw [h1, h2, hsum]
      ring
  obtain ⟨μ, hμ_eq⟩ := hex_all _ hmem
  rcases evenFibIdx_sub_one_add_one_spec ha hb hn with ⟨-, hκ_lo, -⟩
  have hV_pos : 0 < genFib a b n := genFib_pos ha hb hn
  have hfib_2k_lt_V : Nat.fib (2 * k) < genFib a b n := by
    have hmono : Nat.fib (2 * k) ≤ Nat.fib (2 * ((evenFibIdx (genFib a b n - 1) + 1) - 1)) :=
      Nat.fib_mono (by omega)
    omega
  have hmod1 :
      genFib a b (n + 2) * Nat.fib (2 * k) ≡
        genFib a b (n + 2) * ∑ j ∈ Icc 1 (k - 1), μ j * Nat.fib (2 * j) [MOD genFib a b n] := by
    have hL :
        genFib a b (n + 2 * k) ≡ genFib a b (n + 2) * Nat.fib (2 * k) [MOD genFib a b n] := by
      simpa [Nat.mul_comm k 2] using genFib_add_mul_modEq a b hn hk1 (by omega : 1 ≤ 2)
    have hR :
        μ 0 * genFib a b n + ∑ j ∈ Icc 1 (k - 1), μ j * genFib a b (n + 2 * j) ≡
          ∑ j ∈ Icc 1 (k - 1), μ j * genFib a b (n + 2 * j) [MOD genFib a b n] := by
      rw [Nat.ModEq, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod]
    rw [hμ_eq] at hL
    exact hL.symm.trans (hR.trans (sum_Icc_mul_genFib_modEq a b hn (k - 1) μ))
  have hmod2 :
      Nat.fib (2 * k) ≡ ∑ j ∈ Icc 1 (k - 1), μ j * Nat.fib (2 * j) [MOD genFib a b n] :=
    Nat.ModEq.cancel_left_of_coprime (coprime_genFib_self_add_two hab hn) hmod1
  have hfib_le : Nat.fib (2 * k) ≤ ∑ j ∈ Icc 1 (k - 1), μ j * Nat.fib (2 * j) := by
    have hmod_eq :
        (∑ j ∈ Icc 1 (k - 1), μ j * Nat.fib (2 * j)) % genFib a b n = Nat.fib (2 * k) := by
      rw [Nat.ModEq, Nat.mod_eq_of_lt hfib_2k_lt_V] at hmod2
      exact hmod2.symm
    rw [← hmod_eq]
    exact Nat.mod_le _ (genFib a b n)
  have hchain_eq :
      greedyWeight a b n (Nat.fib (2 * k)) =
        greedyWeight a b n (∑ j ∈ Icc 1 (k - 1), μ j * Nat.fib (2 * j)) := by
    have h1 := (greedyWeight_strictMono ha hb hn).monotone hfib_le
    have h2 := greedyWeight_sum_mul_fib_le (a := a) (b := b) hn (k - 1) μ
    rw [greedyWeight_fib_even hk1] at h1 ⊢
    rw [hμ_eq] at h1
    omega
  have hfib_eq : ∑ j ∈ Icc 1 (k - 1), μ j * Nat.fib (2 * j) = Nat.fib (2 * k) :=
    ((greedyWeight_strictMono ha hb hn).injective hchain_eq).symm
  have hk2 : 2 ≤ k := by
    by_contra hlt2
    have hk_eq1 : k = 1 := by omega
    subst hk_eq1
    simp at hfib_eq
  let S_μ := (Icc 1 (k - 1)).filter (fun j ↦ 0 < μ j)
  have hSne : S_μ.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : ∑ j ∈ Icc 1 (k - 1), μ j * Nat.fib (2 * j) = 0 := by
      apply sum_eq_zero
      intro j hj
      have hnot : j ∉ S_μ := by simp [hemp]
      simp only [S_μ, mem_filter, hj, true_and, not_lt, Nat.le_zero] at hnot
      simp [hnot]
    have hpos_fk : 0 < Nat.fib (2 * k) := Nat.fib_pos.mpr (by omega)
    omega
  let m := S_μ.max' hSne
  have hm_mem : m ∈ S_μ := max'_mem S_μ hSne
  have hm_icc : 1 ≤ m ∧ m ≤ k - 1 := mem_Icc.mp (mem_filter.mp hm_mem).1
  have hμm : 1 ≤ μ m := (mem_filter.mp hm_mem).2
  have hfib_m : ∑ j ∈ Icc 1 m, μ j * Nat.fib (2 * j) = Nat.fib (2 * k) := by
    rw [← hfib_eq]
    apply sum_subset (fun j hj ↦ by simp only [mem_Icc] at hj ⊢; omega)
    intro j hj hnot
    simp only [mem_Icc] at hj hnot
    have hnot_S : j ∉ S_μ := fun hmemS ↦ by have := le_max' S_μ j hmemS; omega
    simp only [S_μ, mem_filter, mem_Icc, hj, and_self, true_and, not_lt, Nat.le_zero] at hnot_S
    simp [hnot_S]
  have hV_m_le :
      ∑ j ∈ Icc 1 m, μ j * genFib a b (n + 2 * j) ≤
        ∑ j ∈ Icc 1 (k - 1), μ j * genFib a b (n + 2 * j) :=
    sum_le_sum_of_subset_of_nonneg (fun j hj ↦ by simp only [mem_Icc] at hj ⊢; omega)
      (fun _ _ _ ↦ Nat.zero_le _)
  let μ' : ℕ → ℕ := Function.update μ m (μ m - 1)
  have hμ'_fib : ∑ j ∈ Icc 1 m, μ' j * Nat.fib (2 * j) = Nat.fib (2 * k) - Nat.fib (2 * m) := by
    have hIcc : Icc 1 m = insert m (Icc 1 (m - 1)) := by
      ext j
      simp only [mem_Icc, mem_insert]
      omega
    have h1 := hfib_m
    rw [hIcc, sum_insert (by simp only [mem_Icc]; omega)] at h1 ⊢
    have hlow :
        ∑ j ∈ Icc 1 (m - 1), μ' j * Nat.fib (2 * j) =
          ∑ j ∈ Icc 1 (m - 1), μ j * Nat.fib (2 * j) := by
      apply sum_congr rfl
      intro j hj
      simp only [mem_Icc] at hj
      simp [μ', show j ≠ m by omega]
    rw [hlow, show μ' m = μ m - 1 by simp [μ'], Nat.sub_mul, one_mul]
    have hle : Nat.fib (2 * m) ≤ μ m * Nat.fib (2 * m) := by
      simpa using Nat.mul_le_mul_right (Nat.fib (2 * m)) hμm
    omega
  have hμ'_V :
      (∑ j ∈ Icc 1 m, μ' j * genFib a b (n + 2 * j)) + genFib a b (n + 2 * m) =
        ∑ j ∈ Icc 1 m, μ j * genFib a b (n + 2 * j) := by
    have hIcc : Icc 1 m = insert m (Icc 1 (m - 1)) := by
      ext j
      simp only [mem_Icc, mem_insert]
      omega
    rw [hIcc, sum_insert (by simp only [mem_Icc]; omega),
      sum_insert (by simp only [mem_Icc]; omega)]
    have hlow :
        ∑ j ∈ Icc 1 (m - 1), μ' j * genFib a b (n + 2 * j) =
          ∑ j ∈ Icc 1 (m - 1), μ j * genFib a b (n + 2 * j) := by
      apply sum_congr rfl
      intro j hj
      simp only [mem_Icc] at hj
      simp [μ', show j ≠ m by omega]
    rw [hlow, show μ' m = μ m - 1 by simp [μ'], Nat.sub_mul, one_mul]
    have hle : genFib a b (n + 2 * m) ≤ μ m * genFib a b (n + 2 * m) := by
      simpa using Nat.mul_le_mul_right (genFib a b (n + 2 * m)) hμm
    omega
  have hopt1 := greedyWeight_sum_mul_fib_le (a := a) (b := b) hn m μ'
  rw [hμ'_fib] at hopt1
  set y := Nat.fib (2 * k) - Nat.fib (2 * m)
  have hfib_k_sub : Nat.fib (2 * k) = Nat.fib (2 * (k - 1)) + Nat.fib (2 * k - 1) := by
    have hrec : Nat.fib (2 * (k - 1) + 2) =
        Nat.fib (2 * (k - 1)) + Nat.fib (2 * (k - 1) + 1) := Nat.fib_add_two
    have ha1 : 2 * (k - 1) + 2 = 2 * k := by omega
    have ha2 : 2 * (k - 1) + 1 = 2 * k - 1 := by omega
    rwa [ha1, ha2] at hrec
  have hy_lo : Nat.fib (2 * (k - 1)) ≤ y := by
    have hmono1 : Nat.fib (2 * m) ≤ Nat.fib (2 * (k - 1)) := Nat.fib_mono (by omega)
    have hmono2 : Nat.fib (2 * (k - 1)) ≤ Nat.fib (2 * k - 1) := Nat.fib_mono (by omega)
    dsimp only [y]
    omega
  have hy_hi : y < Nat.fib (2 * (k - 1) + 2) := by
    have hpos_k : 0 < Nat.fib (2 * k) := Nat.fib_pos.mpr (by omega)
    have hpos_m : 0 < Nat.fib (2 * m) := Nat.fib_pos.mpr (by omega)
    rw [show 2 * (k - 1) + 2 = 2 * k by omega]
    exact Nat.sub_lt hpos_k hpos_m
  have hy_idx : evenFibIdx y = k - 1 :=
    (evenFibIdx_eq_iff (by omega : 1 ≤ k - 1)).mpr ⟨hy_lo, hy_hi⟩
  have hy_pos : 1 ≤ y := le_trans (Nat.fib_pos.mpr (by omega)) hy_lo
  have hdig_top : 1 ≤ greedyDigit y (k - 1) := by
    simpa [hy_idx] using one_le_greedyDigit_evenFibIdx hy_pos
  have hlam_sum : ∑ j ∈ Icc 1 (k - 1), greedyDigit y j * Nat.fib (2 * j) = y := by
    simpa [hy_idx] using sum_greedyDigit_mul_fib y
  let lam' : ℕ → ℕ := fun j ↦
    greedyDigit y j - (if j = k - 1 then 1 else 0) + (if j = m then 1 else 0)
  have hlam'_fib : ∑ j ∈ Icc 1 (k - 1), lam' j * Nat.fib (2 * j) = Nat.fib (2 * k - 1) :=
    shift_one_fib_two_mul_add_one hm_icc.1 hm_icc.2 (greedyDigit y) hdig_top hlam_sum
  have hlam'_V :
      (∑ j ∈ Icc 1 (k - 1), lam' j * genFib a b (n + 2 * j)) + genFib a b (n + 2 * (k - 1)) =
        greedyWeight a b n y + genFib a b (n + 2 * m) := by
    have h := shift_one_genFib_two_mul (a := a) (b := b) (n := n) hm_icc.1 hm_icc.2
      (greedyDigit y) hdig_top
    have hw : ∑ j ∈ Icc 1 (k - 1), greedyDigit y j * genFib a b (n + 2 * j) =
        greedyWeight a b n y := by
      simp [greedyWeight_def, hy_idx]
    rwa [hw] at h
  have hopt2 := greedyWeight_sum_mul_fib_le (a := a) (b := b) hn (k - 1) lam'
  rw [hlam'_fib] at hopt2
  have hodd_w :
      greedyWeight a b n (Nat.fib (2 * k - 1)) = genFib a b (n + 2 * k - 1) + genFib a b n := by
    have h := greedyWeight_fib_odd (a := a) (b := b) (k := k - 1) hn
    have ha1 : 2 * (k - 1) + 1 = 2 * k - 1 := by omega
    rw [ha1] at h
    have ha2 : n + (2 * k - 1) = n + 2 * k - 1 := by omega
    rwa [ha2] at h
  have hV_rec :
      genFib a b (n + 2 * k) = genFib a b (n + 2 * k - 1) + genFib a b (n + 2 * (k - 1)) := by
    have hrec : genFib a b ((n + 2 * (k - 1)) + 2) =
        genFib a b ((n + 2 * (k - 1)) + 1) + genFib a b (n + 2 * (k - 1)) :=
      genFib_add_two a b (by omega)
    have ha1 : (n + 2 * (k - 1)) + 2 = n + 2 * k := by omega
    have ha2 : (n + 2 * (k - 1)) + 1 = n + 2 * k - 1 := by omega
    rwa [ha1, ha2] at hrec
  rw [hμ_eq] at hV_rec
  omega

/-- **Theorem 4.9 (`main.tex:579`, minimal generating set)**: when `1 ≤ a`, `1 ≤ b`, `1 ≤ n`, and
`gcd(a, b) = 1`, the minimal generating set of `S = ⟨V_n, V_{n + 2}, V_{n + 4}, …⟩` is
`{V_n, V_{n + 2}, …, V_{n + 2(κ - 1)}}` where `κ = evenFibIdx (V_n - 1) + 1`. -/
theorem minimalGenerators_genFibSubseqSubmonoid_two {a b n : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : Nat.Coprime a b) (hn : 1 ≤ n) :
    (genFibSubseqSubmonoid a b n 2).minimalGenerators =
      (fun i ↦ genFib a b (n + 2 * i)) '' Set.Iio (evenFibIdx (genFib a b n - 1) + 1) := by
  set S := genFibSubseqSubmonoid a b n 2
  set V := genFib a b n
  set κ := evenFibIdx (V - 1) + 1
  set A := (fun i ↦ genFib a b (n + 2 * i)) '' Set.Iio κ
  have hS : S.IsNumericalSemigroup := isNumericalSemigroup_genFibSubseqSubmonoid_two hab hn
  have hV_mem : V ∈ S := by
    simpa [S, V] using genFib_add_mul_mem_genFibSubseqSubmonoid a b n 2 0
  have hV_pos : 0 < V := genFib_pos ha hb hn
  rcases evenFibIdx_sub_one_add_one_spec ha hb hn with ⟨hκ1, -, hκ_hi⟩
  have hclos : AddSubmonoid.closure A = S := by
    apply le_antisymm
    · rw [AddSubmonoid.closure_le]
      rintro _ ⟨i, _, rfl⟩
      exact genFib_add_two_mul_mem a b n i
    · intro s hs
      obtain ⟨p, ⟨hw_ap, rfl⟩, _⟩ := existsUnique_aperySet_decomp hV_mem hV_pos hs
      have hqV : p.1 * V ∈ AddSubmonoid.closure A := by
        have hV_A : V ∈ A := ⟨0, hκ1, by simp [V]⟩
        simpa [smul_eq_mul] using nsmul_mem (subset_closure hV_A) p.1
      rw [aperySet_genFibSubseqSubmonoid_two ha hb hab hn] at hw_ap
      obtain ⟨x, hxV, hxw⟩ := hw_ap
      rw [Set.mem_Iio] at hxV
      rw [← hxw]
      refine add_mem hqV ?_
      rw [greedyWeight_def]
      refine sum_mem fun i hi ↦ ?_
      simp only [mem_Icc] at hi
      have hx_pos : 1 ≤ x := by
        by_contra hx0
        have hx_eq0 : x = 0 := by omega
        subst hx_eq0
        simp at hi
        omega
      have hidx_lt : evenFibIdx x < κ := by
        have hfk_le : Nat.fib (2 * evenFibIdx x) ≤ x := fib_two_mul_evenFibIdx_le hx_pos
        have hx_lt_κ : x < Nat.fib (2 * κ) := lt_of_le_of_lt (Nat.le_sub_one_of_lt hxV) hκ_hi
        by_contra hge
        have hmono : Nat.fib (2 * κ) ≤ Nat.fib (2 * evenFibIdx x) := Nat.fib_mono (by omega)
        dsimp only [κ, V] at hmono ⊢
        omega
      have hi_mem : genFib a b (n + 2 * i) ∈ A :=
        ⟨i, Set.mem_Iio.mpr (lt_of_le_of_lt hi.2 hidx_lt), rfl⟩
      simpa [smul_eq_mul] using nsmul_mem (subset_closure hi_mem) (greedyDigit x i)
  apply Set.Subset.antisymm (minimalGenerators_subset_of_closure_eq hclos)
  rintro _ ⟨k, hk, hgk⟩
  dsimp only at hgk
  subst hgk
  rw [Set.mem_Iio] at hk
  rw [mem_minimalGenerators_iff, isMinimalGenerator_iff]
  refine ⟨genFib_add_two_mul_mem a b n k,
    genFib_pos ha hb (by omega), fun u hu v hv hupos hvpos heq ↦ ?_⟩
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [Nat.mul_zero, add_zero] at heq
    have hu_lt : u < V := by dsimp only [V]; omega
    have hu_ap : u ∈ S.aperySet V := mem_aperySet_iff_lt_or_sub.mpr ⟨hu, Or.inl hu_lt⟩
    rw [aperySet_genFibSubseqSubmonoid_two ha hb hab hn] at hu_ap
    obtain ⟨x, _, hxu⟩ := hu_ap
    rcases eq_or_ne x 0 with rfl | hx0
    · rw [greedyWeight_zero] at hxu
      omega
    · have h1_le : genFib a b (n + 2) ≤ u := by
        rw [← hxu, ← greedyWeight_one]
        exact (greedyWeight_strictMono ha hb hn).monotone (Nat.pos_of_ne_zero hx0)
      have hlt_V : V < genFib a b (n + 2) := by
        simpa using genFib_lt_genFib_add_two_mul ha hb hn (j := 1) le_rfl
      omega
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hstrict := genFib_add_two_mul_strictMono ha hb hn
    have hclos_k :
        AddSubmonoid.closure ((fun i ↦ genFib a b (n + 2 * i)) '' Set.Iio k) =
          AddSubmonoid.closure {g ∈ A | g < genFib a b (n + 2 * k)} := by
      congr 1
      ext g
      simp only [A, Set.mem_image, Set.mem_Iio, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨i, hik, rfl⟩
        exact ⟨⟨i, lt_trans hik hk, rfl⟩, hstrict hik⟩
      · rintro ⟨⟨i, hiκ, rfl⟩, hlt⟩
        refine ⟨i, ?_, rfl⟩
        by_contra hge
        have hle : genFib a b (n + 2 * k) ≤ genFib a b (n + 2 * i) := hstrict.monotone (by omega)
        omega
    have hmem_lt : ∀ w ∈ S, w < genFib a b (n + 2 * k) →
        w ∈ AddSubmonoid.closure {g ∈ A | g < genFib a b (n + 2 * k)} := by
      intro w hw
      rw [← hclos] at hw
      induction hw using AddSubmonoid.closure_induction with
      | mem g hg =>
        intro hglt
        exact subset_closure ⟨hg, hglt⟩
      | zero =>
        intro _
        exact zero_mem _
      | add x y _ _ ihx ihy =>
        intro hxylt
        exact add_mem (ihx (by omega)) (ihy (by omega))
    have hu_mem := hclos_k ▸ hmem_lt u hu (by omega)
    have hv_mem := hclos_k ▸ hmem_lt v hv (by omega)
    have hsum_mem : genFib a b (n + 2 * k) ∈
        AddSubmonoid.closure ((fun i ↦ genFib a b (n + 2 * i)) '' Set.Iio k) := by
      rw [heq]
      exact add_mem hu_mem hv_mem
    exact not_mem_closure_lt_of_lt_κ ha hb hab hn hk1 hk hsum_mem

/-- **Theorem 4.9 (`main.tex:579`, embedding dimension)**: when `1 ≤ a`, `1 ≤ b`, `1 ≤ n`, and
`gcd(a, b) = 1`, the embedding dimension of `S = ⟨V_n, V_{n + 2}, V_{n + 4}, …⟩` is
`κ = evenFibIdx (V_n - 1) + 1`. -/
theorem embeddingDimension_genFibSubseqSubmonoid_two {a b n : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : Nat.Coprime a b) (hn : 1 ≤ n) :
    (genFibSubseqSubmonoid a b n 2).embeddingDimension =
      evenFibIdx (genFib a b n - 1) + 1 := by
  rw [embeddingDimension_def, minimalGenerators_genFibSubseqSubmonoid_two ha hb hab hn,
    Set.ncard_image_of_injective _ (genFib_add_two_mul_strictMono ha hb hn).injective]
  have hcoe : (Finset.range (evenFibIdx (genFib a b n - 1) + 1) : Set ℕ) =
      Set.Iio (evenFibIdx (genFib a b n - 1) + 1) := Finset.coe_range _
  rw [← hcoe, Set.ncard_coe_finset, Finset.card_range]

/-- **Corollary 4.10(i) (`main.tex:633`)**: for `n ≥ 3`, the embedding dimension of
`S = ⟨F_n, F_{n + 2}, F_{n + 4}, …⟩` is `⌊(n + 1) / 2⌋`. -/
theorem embeddingDimension_fibSubseq_two {n : ℕ} (hn : 3 ≤ n) :
    (genFibSubseqSubmonoid 1 1 n 2).embeddingDimension = (n + 1) / 2 := by
  rw [embeddingDimension_genFibSubseqSubmonoid_two le_rfl le_rfl (by decide) (by omega),
    evenFibIdx_sub_one_add_one_eq_iff le_rfl le_rfl (by omega : 1 ≤ n) (by omega)]
  simp only [genFib_one_one_eq_fib]
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm2 : 2 ≤ m := by omega
    have hκ : (m + m + 1) / 2 = m := by omega
    rw [hκ]
    have hrec : Nat.fib (m + m) = Nat.fib (2 * (m - 1) + 1) + Nat.fib (2 * (m - 1)) := by
      rw [show m + m = 2 * (m - 1) + 2 by omega, Nat.fib_add_two, Nat.add_comm]
    have hpos_odd : 1 ≤ Nat.fib (2 * (m - 1) + 1) := Nat.fib_pos.mpr (by omega)
    have hpos_even : 1 ≤ Nat.fib (m + m) := Nat.fib_pos.mpr (by omega)
    rw [show 2 * m = m + m by omega]
    omega
  · have hm1 : 1 ≤ m := by omega
    have hκ : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    rw [hκ]
    have hrec1 : Nat.fib (2 * m + 1) = Nat.fib (2 * m) + Nat.fib (2 * m - 1) := by
      rw [show 2 * m + 1 = (2 * m - 1) + 2 by omega, Nat.fib_add_two,
        show 2 * m - 1 + 1 = 2 * m by omega, Nat.add_comm]
    have hpos_odd : 1 ≤ Nat.fib (2 * m - 1) := Nat.fib_pos.mpr (by omega)
    have hpos_even : 1 ≤ Nat.fib (2 * m) := Nat.fib_pos.mpr (by omega)
    have hrec2 : Nat.fib (2 * (m + 1)) = Nat.fib (2 * m + 1) + Nat.fib (2 * m) := by
      rw [show 2 * (m + 1) = (2 * m) + 2 by omega, Nat.fib_add_two, Nat.add_comm]
    rw [show m + 1 - 1 = m by omega]
    omega

/-- **Corollary 4.10(ii) (`main.tex:635`)**: for `n ≥ 4`, the embedding dimension of
`S = ⟨L_n, L_{n + 2}, L_{n + 4}, …⟩` is `⌊(n + 3) / 2⌋`. -/
theorem embeddingDimension_lucasSubseq_two {n : ℕ} (hn : 4 ≤ n) :
    (genFibSubseqSubmonoid 1 3 n 2).embeddingDimension = (n + 3) / 2 := by
  rw [embeddingDimension_genFibSubseqSubmonoid_two le_rfl (by decide) (by decide) (by omega),
    evenFibIdx_sub_one_add_one_eq_iff le_rfl (by decide) (by omega : 1 ≤ n) (by omega),
    genFib_one_three_eq_lucasSeq (by omega : 1 ≤ n)]
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm2 : 2 ≤ m := by omega
    have hκ : (m + m + 3) / 2 = m + 1 := by omega
    rw [hκ, show m + 1 - 1 = m by omega, show m + m = 2 * m by omega]
    have hL : lucasSeq (2 * m) = Nat.fib (2 * m + 1) + Nat.fib (2 * m - 1) :=
      lucasSeq_eq_fib_add_fib (by omega)
    have hmono1 : Nat.fib (2 * m) ≤ Nat.fib (2 * m + 1) := Nat.fib_mono (by omega)
    have hpos1 : 1 ≤ Nat.fib (2 * m - 1) := Nat.fib_pos.mpr (by omega)
    have hlt2 : Nat.fib (2 * m - 1) < Nat.fib (2 * m) := by
      have hrec : Nat.fib (2 * m) = Nat.fib (2 * m - 1) + Nat.fib (2 * m - 2) := by
        have h := Nat.fib_add_two (n := 2 * m - 2)
        rw [show 2 * m - 2 + 2 = 2 * m by omega,
          show 2 * m - 2 + 1 = 2 * m - 1 by omega, Nat.add_comm] at h
        exact h
      have hpos2 : 0 < Nat.fib (2 * m - 2) := Nat.fib_pos.mpr (by omega)
      omega
    have hrec : Nat.fib (2 * (m + 1)) = Nat.fib (2 * m + 1) + Nat.fib (2 * m) := by
      rw [show 2 * (m + 1) = (2 * m) + 2 by omega, Nat.fib_add_two, Nat.add_comm]
    omega
  · have hm2 : 2 ≤ m := by omega
    have hκ : (2 * m + 1 + 3) / 2 = m + 2 := by omega
    rw [hκ, show m + 2 - 1 = m + 1 by omega]
    have hL : lucasSeq (2 * m + 1) = Nat.fib (2 * (m + 1)) + Nat.fib (2 * m) := by
      have h := lucasSeq_eq_fib_add_fib (by omega : 1 ≤ 2 * m + 1)
      rwa [show 2 * m + 1 + 1 = 2 * (m + 1) by omega,
        show 2 * m + 1 - 1 = 2 * m by omega] at h
    have hpos_m : 1 ≤ Nat.fib (2 * m) := Nat.fib_pos.mpr (by omega)
    have hlt : Nat.fib (2 * m) < Nat.fib (2 * (m + 1) + 1) := by
      calc
        Nat.fib (2 * m) ≤ Nat.fib (2 * m + 1) := Nat.fib_mono (by omega)
        _ < Nat.fib (2 * (m + 1)) := by
          rw [show 2 * (m + 1) = (2 * m) + 2 by omega, Nat.fib_add_two, Nat.add_comm]
          have hpos : 0 < Nat.fib (2 * m) := Nat.fib_pos.mpr (by omega)
          omega
        _ ≤ Nat.fib (2 * (m + 1) + 1) := Nat.fib_mono (by omega)
    have hrec : Nat.fib (2 * (m + 2)) = Nat.fib (2 * (m + 1) + 1) + Nat.fib (2 * (m + 1)) := by
      rw [show 2 * (m + 2) = 2 * (m + 1) + 2 by omega, Nat.fib_add_two, Nat.add_comm]
    omega

/-! ### Theorem 4.11 (`main.tex:653`): Genus of Fibonacci Subsequences -/

/-- Auxiliary second-order recurrence `σ_k` (Eq. (13), `main.tex:703`) used to express the genus of
`⟨F_n, F_{n + 2}, F_{n + 4}, …⟩`:
`σ_0 = 0`, `σ_1 = 3 F_{n + 2}`, and
`σ_k = 3 σ_{k - 1} - σ_{k - 2} + F_{n + 4 k - 1} + F_{2 k - 1} F_{n + 2 k}` for `k ≥ 2`. -/
@[expose] def fibGenusSigma (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 3 * Nat.fib (n + 2)
  | k + 2 =>
      3 * fibGenusSigma n (k + 1) - fibGenusSigma n k +
        Nat.fib (n + 4 * (k + 2) - 1) + Nat.fib (2 * (k + 2) - 1) * Nat.fib (n + 2 * (k + 2))

/-- Definitional unfolding of `fibGenusSigma`. -/
theorem fibGenusSigma_def (n k : ℕ) :
    fibGenusSigma n k = match k with
      | 0 => 0
      | 1 => 3 * Nat.fib (n + 2)
      | m + 2 =>
          3 * fibGenusSigma n (m + 1) - fibGenusSigma n m +
            Nat.fib (n + 4 * (m + 2) - 1) +
            Nat.fib (2 * (m + 2) - 1) * Nat.fib (n + 2 * (m + 2)) := by
  cases k with
  | zero => rfl
  | succ k => cases k <;> rfl

@[simp, grind =]
theorem fibGenusSigma_zero (n : ℕ) : fibGenusSigma n 0 = 0 := rfl

@[simp, grind =]
theorem fibGenusSigma_one (n : ℕ) : fibGenusSigma n 1 = 3 * Nat.fib (n + 2) := rfl

@[simp, grind =]
theorem fibGenusSigma_add_two (n k : ℕ) :
    fibGenusSigma n (k + 2) =
      3 * fibGenusSigma n (k + 1) - fibGenusSigma n k +
        Nat.fib (n + 4 * (k + 2) - 1) +
        Nat.fib (2 * (k + 2) - 1) * Nat.fib (n + 2 * (k + 2)) := rfl

/-- Related sequence `ρ_k = σ_k - 2 σ_{k - 1} - F_{2 k + 1} F_{n + 2 k}` in Theorem 4.11
(`main.tex:657`). -/
@[expose] def fibGenusRho (n k : ℕ) : ℕ :=
  fibGenusSigma n k - 2 * fibGenusSigma n (k - 1) - Nat.fib (2 * k + 1) * Nat.fib (n + 2 * k)

/-- Definitional unfolding of `fibGenusRho`. -/
theorem fibGenusRho_def (n k : ℕ) :
    fibGenusRho n k =
      fibGenusSigma n k - 2 * fibGenusSigma n (k - 1) -
        Nat.fib (2 * k + 1) * Nat.fib (n + 2 * k) := rfl

private def fibWeightPartialSigma (n k : ℕ) : ℕ :=
  ∑ x ∈ Icc 1 (Nat.fib (2 * k + 2) - 1), greedyWeight 1 1 n x

private def fibWeightPartialRho (n k : ℕ) : ℕ :=
  ∑ x ∈ Icc (Nat.fib (2 * k)) (Nat.fib (2 * k + 1) - 1), greedyWeight 1 1 n x

private lemma fibWeightPartialSigma_zero (n : ℕ) : fibWeightPartialSigma n 0 = 0 := by
  simp [fibWeightPartialSigma]

private lemma fibWeightPartialSigma_one (n : ℕ) :
    fibWeightPartialSigma n 1 = 3 * Nat.fib (n + 2) := by
  have hIcc : Icc 1 (Nat.fib (2 * 1 + 2) - 1) = {1, 2} := by
    ext x
    simp only [mem_Icc, mem_insert, mem_singleton]
    have hfib4 : Nat.fib (2 * 1 + 2) = 3 := rfl
    omega
  rw [fibWeightPartialSigma, hIcc, sum_pair (by decide), greedyWeight_one, greedyWeight_two]
  simp only [genFib_one_one_eq_fib]
  ring

private lemma fibWeightPartialSigma_mono {n j k : ℕ} (hjk : j ≤ k) :
    fibWeightPartialSigma n j ≤ fibWeightPartialSigma n k := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro x hx
    simp only [mem_Icc] at hx ⊢
    have hmono : Nat.fib (2 * j + 2) ≤ Nat.fib (2 * k + 2) := Nat.fib_mono (by omega)
    omega
  · intro _ _ _
    exact Nat.zero_le _

private lemma fibWeightPartialSigma_eq_two_mul_add_rho (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    fibWeightPartialSigma n k =
      2 * fibWeightPartialSigma n (k - 1) + fibWeightPartialRho n k +
        Nat.fib (2 * k + 1) * Nat.fib (n + 2 * k) := by
  have hpos_2k : 1 ≤ Nat.fib (2 * k) := Nat.fib_pos.mpr (by omega)
  have hpos_2k1 : 1 ≤ Nat.fib (2 * k + 1) := Nat.fib_pos.mpr (by omega)
  have hfib_k2 : Nat.fib (2 * k + 2) = Nat.fib (2 * k + 1) + Nat.fib (2 * k) := by
    rw [Nat.fib_add_two, Nat.add_comm]
  have hidx_k1 : 2 * (k - 1) + 2 = 2 * k := by omega
  have hsplit1 :
      Icc 1 (Nat.fib (2 * k + 2) - 1) =
        Icc 1 (Nat.fib (2 * k) - 1) ∪ Icc (Nat.fib (2 * k)) (Nat.fib (2 * k + 2) - 1) := by
    ext x
    simp only [mem_Icc, mem_union]
    omega
  have hdisj1 :
      Disjoint (Icc 1 (Nat.fib (2 * k) - 1))
        (Icc (Nat.fib (2 * k)) (Nat.fib (2 * k + 2) - 1)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [mem_Icc] at hx1 hx2
    omega
  have hshift :
      ∑ x ∈ Icc (Nat.fib (2 * k)) (Nat.fib (2 * k + 2) - 1), greedyWeight 1 1 n x =
        ∑ y ∈ Icc 0 (Nat.fib (2 * k + 1) - 1),
          (Nat.fib (n + 2 * k) + greedyWeight 1 1 n y) := by
    refine sum_nbij (fun x ↦ x - Nat.fib (2 * k)) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [mem_Icc] at hx ⊢
      omega
    · intro x₁ hx₁ x₂ hx₂ heq
      have hx₁' := Finset.mem_coe.mp hx₁
      have hx₂' := Finset.mem_coe.mp hx₂
      simp only [mem_Icc] at hx₁' hx₂'
      dsimp only at heq
      omega
    · intro y hy
      have hy' := Finset.mem_coe.mp hy
      simp only [mem_Icc] at hy'
      refine ⟨y + Nat.fib (2 * k), Finset.mem_coe.mpr (mem_Icc.mpr ⟨by omega, by omega⟩), ?_⟩
      dsimp only
      omega
    · intro x hx
      simp only [mem_Icc] at hx
      have hstep := greedyWeight_eq_add_fib_two_mul hk hx.1 (by omega) 1 1 n
      simpa using hstep
  have hsum_const :
      ∑ y ∈ Icc 0 (Nat.fib (2 * k + 1) - 1), Nat.fib (n + 2 * k) =
        Nat.fib (2 * k + 1) * Nat.fib (n + 2 * k) := by
    rw [sum_const, Nat.card_Icc, smul_eq_mul]
    congr 1
    omega
  have hsplit2 :
      Icc 0 (Nat.fib (2 * k + 1) - 1) =
        insert 0 (Icc 1 (Nat.fib (2 * k) - 1) ∪
          Icc (Nat.fib (2 * k)) (Nat.fib (2 * k + 1) - 1)) := by
    ext y
    simp only [mem_Icc, mem_insert, mem_union]
    have hmono : Nat.fib (2 * k) ≤ Nat.fib (2 * k + 1) := Nat.fib_mono (by omega)
    omega
  have hdisj2 :
      Disjoint (Icc 1 (Nat.fib (2 * k) - 1))
        (Icc (Nat.fib (2 * k)) (Nat.fib (2 * k + 1) - 1)) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    simp only [mem_Icc] at hy1 hy2
    omega
  rw [fibWeightPartialSigma, hsplit1, sum_union hdisj1, hshift, sum_add_distrib, hsum_const,
    hsplit2, sum_insert (by simp only [mem_Icc, mem_union]; omega), sum_union hdisj2,
    greedyWeight_zero, zero_add]
  dsimp only [fibWeightPartialSigma, fibWeightPartialRho]
  rw [hidx_k1]
  ring

private lemma fibWeightPartialRho_eq_add_fib_mul (n : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    fibWeightPartialRho n k =
      fibWeightPartialSigma n (k - 2) + fibWeightPartialRho n (k - 1) +
        Nat.fib (2 * k - 1) * Nat.fib (n + 2 * k) := by
  have hpos_2k : 1 ≤ Nat.fib (2 * k) := Nat.fib_pos.mpr (by omega)
  have hpos_2k1 : 1 ≤ Nat.fib (2 * k - 1) := Nat.fib_pos.mpr (by omega)
  have hpos_2k2 : 1 ≤ Nat.fib (2 * (k - 1)) := Nat.fib_pos.mpr (by omega)
  have hfib_rec : Nat.fib (2 * k + 1) = Nat.fib (2 * k) + Nat.fib (2 * k - 1) := by
    rw [show 2 * k + 1 = (2 * k - 1) + 2 by omega, Nat.fib_add_two,
      show 2 * k - 1 + 1 = 2 * k by omega, Nat.add_comm]
  have hidx_k1 : 2 * (k - 1) + 1 = 2 * k - 1 := by omega
  have hidx_k2 : 2 * (k - 2) + 2 = 2 * (k - 1) := by omega
  have hshift :
      ∑ x ∈ Icc (Nat.fib (2 * k)) (Nat.fib (2 * k + 1) - 1), greedyWeight 1 1 n x =
        ∑ y ∈ Icc 0 (Nat.fib (2 * k - 1) - 1),
          (Nat.fib (n + 2 * k) + greedyWeight 1 1 n y) := by
    refine sum_nbij (fun x ↦ x - Nat.fib (2 * k)) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [mem_Icc] at hx ⊢
      omega
    · intro x₁ hx₁ x₂ hx₂ heq
      have hx₁' := Finset.mem_coe.mp hx₁
      have hx₂' := Finset.mem_coe.mp hx₂
      simp only [mem_Icc] at hx₁' hx₂'
      dsimp only at heq
      omega
    · intro y hy
      have hy' := Finset.mem_coe.mp hy
      simp only [mem_Icc] at hy'
      refine ⟨y + Nat.fib (2 * k), Finset.mem_coe.mpr (mem_Icc.mpr ⟨by omega, by omega⟩), ?_⟩
      dsimp only
      omega
    · intro x hx
      simp only [mem_Icc] at hx
      have hhi : x < Nat.fib (2 * k + 2) := by
        rw [Nat.fib_add_two, Nat.add_comm]
        omega
      have hstep := greedyWeight_eq_add_fib_two_mul (by omega : 1 ≤ k) hx.1 hhi 1 1 n
      simpa using hstep
  have hsum_const :
      ∑ y ∈ Icc 0 (Nat.fib (2 * k - 1) - 1), Nat.fib (n + 2 * k) =
        Nat.fib (2 * k - 1) * Nat.fib (n + 2 * k) := by
    rw [sum_const, Nat.card_Icc, smul_eq_mul]
    congr 1
    omega
  have hsplit :
      Icc 0 (Nat.fib (2 * k - 1) - 1) =
        insert 0 (Icc 1 (Nat.fib (2 * (k - 1)) - 1) ∪
          Icc (Nat.fib (2 * (k - 1))) (Nat.fib (2 * k - 1) - 1)) := by
    ext y
    simp only [mem_Icc, mem_insert, mem_union]
    have hmono : Nat.fib (2 * (k - 1)) ≤ Nat.fib (2 * k - 1) := Nat.fib_mono (by omega)
    omega
  have hdisj :
      Disjoint (Icc 1 (Nat.fib (2 * (k - 1)) - 1))
        (Icc (Nat.fib (2 * (k - 1))) (Nat.fib (2 * k - 1) - 1)) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    simp only [mem_Icc] at hy1 hy2
    omega
  rw [fibWeightPartialRho, hshift, sum_add_distrib, hsum_const, hsplit,
    sum_insert (by simp only [mem_Icc, mem_union]; omega), sum_union hdisj,
    greedyWeight_zero, zero_add]
  dsimp only [fibWeightPartialSigma, fibWeightPartialRho]
  rw [hidx_k1, hidx_k2]
  ring

private lemma fib_mul_fib_sub_mul_eq (n : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    Nat.fib (2 * k + 1) * Nat.fib (n + 2 * k) =
      Nat.fib (n + 4 * k - 1) + Nat.fib (2 * k - 1) * Nat.fib (n + 2 * k - 2) := by
  have h1 :
      Nat.fib (n + 4 * k) =
        Nat.fib (2 * k) * Nat.fib (n + 2 * k - 1) +
          Nat.fib (2 * k + 1) * Nat.fib (n + 2 * k) := by
    have h := genFib_add 1 1 (m := n + 2 * k - 1) (n := 2 * k + 1) (by omega) (by omega)
    simp only [genFib_one_one_eq_fib] at h
    rw [show (n + 2 * k - 1) + (2 * k + 1) = n + 4 * k by omega,
      show (2 * k + 1) - 1 = 2 * k by omega,
      show (n + 2 * k - 1) + 1 = n + 2 * k by omega] at h
    exact h
  have h2 :
      Nat.fib (n + 4 * k - 2) =
        Nat.fib (2 * k - 1) * Nat.fib (n + 2 * k - 2) +
          Nat.fib (2 * k) * Nat.fib (n + 2 * k - 1) := by
    have h := genFib_add 1 1 (m := n + 2 * k - 2) (n := 2 * k) (by omega) (by omega)
    simp only [genFib_one_one_eq_fib] at h
    rw [show (n + 2 * k - 2) + 2 * k = n + 4 * k - 2 by omega,
      show (n + 2 * k - 2) + 1 = n + 2 * k - 1 by omega] at h
    exact h
  have h3 : Nat.fib (n + 4 * k) = Nat.fib (n + 4 * k - 1) + Nat.fib (n + 4 * k - 2) := by
    have h := Nat.fib_add_two (n := n + 4 * k - 2)
    have ha1 : n + 4 * k - 2 + 2 = n + 4 * k := by omega
    have ha2 : n + 4 * k - 2 + 1 = n + 4 * k - 1 := by omega
    rw [ha1, ha2] at h
    omega
  omega

/-- Partial-sum identity for `fibGenusSigma` (Eq. (9), `main.tex:676`): for all `n, k : ℕ`,
`σ_k = ∑_{x = 1}^{F_{2 k + 2} - 1} s(x)`. -/
theorem fibGenusSigma_eq_sum (n k : ℕ) :
    fibGenusSigma n k = ∑ x ∈ Icc 1 (Nat.fib (2 * k + 2) - 1), greedyWeight 1 1 n x := by
  change fibGenusSigma n k = fibWeightPartialSigma n k
  induction k using Nat.twoStepInduction with
  | zero => rw [fibGenusSigma_zero, fibWeightPartialSigma_zero]
  | one => rw [fibGenusSigma_one, fibWeightPartialSigma_one]
  | more k ih0 ih1 =>
    rw [fibGenusSigma_add_two, ih0, ih1]
    have h1 := fibWeightPartialSigma_eq_two_mul_add_rho n (k := k + 2) (by omega)
    have h2 := fibWeightPartialSigma_eq_two_mul_add_rho n (k := k + 1) (by omega)
    have h3 := fibWeightPartialRho_eq_add_fib_mul n (k := k + 2) (by omega)
    have h4 := fib_mul_fib_sub_mul_eq n (k := k + 2) (by omega)
    have hmono := fibWeightPartialSigma_mono (n := n) (by omega : k ≤ k + 1)
    have ha1 : k + 2 - 1 = k + 1 := by omega
    have ha2 : k + 1 - 1 = k := by omega
    have ha3 : k + 2 - 2 = k := by omega
    have ha4 : n + 2 * (k + 2) - 2 = n + 2 * (k + 1) := by omega
    have ha5 : 2 * (k + 2) - 1 = 2 * (k + 1) + 1 := by omega
    rw [ha1] at h1
    rw [ha2] at h2
    rw [ha1, ha3] at h3
    rw [ha4, ha5] at h4
    omega

/-- Partial-sum identity for `fibGenusRho` (Eq. (9), `main.tex:676`): for `k ≥ 1`,
`ρ_k = ∑_{x = F_{2 k}}^{F_{2 k + 1} - 1} s(x)`. -/
theorem fibGenusRho_eq_sum (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    fibGenusRho n k =
      ∑ x ∈ Icc (Nat.fib (2 * k)) (Nat.fib (2 * k + 1) - 1), greedyWeight 1 1 n x := by
  change fibGenusRho n k = fibWeightPartialRho n k
  rw [fibGenusRho_def, fibGenusSigma_eq_sum, fibGenusSigma_eq_sum]
  change fibWeightPartialSigma n k - 2 * fibWeightPartialSigma n (k - 1) -
      Nat.fib (2 * k + 1) * Nat.fib (n + 2 * k) = fibWeightPartialRho n k
  have h1 := fibWeightPartialSigma_eq_two_mul_add_rho n hk
  omega

/-- **Theorem 4.11 (`main.tex:653`, natural-number form)**: for `n ≥ 3` and
`κ = (⟨F_n, F_{n + 2}, F_{n + 4}, …⟩).embeddingDimension`:
- if `n = 2 * κ - 1`, `2 * F_n * g(S) + F_n * (F_n - 1) = 2 * (σ_{κ - 2} + ρ_{κ - 1})`;
- if `n = 2 * κ`, `2 * F_n * g(S) + F_n * (F_n - 1) = 2 * σ_{κ - 1}`. -/
theorem numericalGenus_fibSubseq_two_nat {n : ℕ} (hn : 3 ≤ n) :
    let S := genFibSubseqSubmonoid 1 1 n 2
    let κ := S.embeddingDimension
    (n = 2 * κ - 1 →
      2 * Nat.fib n * S.numericalGenus + Nat.fib n * (Nat.fib n - 1) =
        2 * (fibGenusSigma n (κ - 2) + fibGenusRho n (κ - 1))) ∧
    (n = 2 * κ →
      2 * Nat.fib n * S.numericalGenus + Nat.fib n * (Nat.fib n - 1) =
        2 * fibGenusSigma n (κ - 1)) := by
  dsimp only
  set S := genFibSubseqSubmonoid 1 1 n 2
  set κ := S.embeddingDimension
  have hκ : κ = (n + 1) / 2 := embeddingDimension_fibSubseq_two hn
  have hκ2 : 2 ≤ κ := by omega
  have hgen := two_mul_mul_numericalGenus_genFibSubseqSubmonoid_two le_rfl le_rfl (by decide)
    (by omega : 1 ≤ n)
  simp only [genFib_one_one_eq_fib] at hgen
  refine ⟨fun hodd ↦ ?_, fun heven ↦ ?_⟩
  · rw [hgen]
    congr 1
    rw [fibGenusSigma_eq_sum, fibGenusRho_eq_sum n (by omega : 1 ≤ κ - 1)]
    have hpos_odd : 1 ≤ Nat.fib (2 * (κ - 1)) := Nat.fib_pos.mpr (by omega)
    have hpos_top : 1 ≤ Nat.fib (2 * (κ - 1) + 1) := Nat.fib_pos.mpr (by omega)
    have hmono : Nat.fib (2 * (κ - 1)) ≤ Nat.fib (2 * (κ - 1) + 1) := Nat.fib_mono (by omega)
    have hidx1 : 2 * (κ - 2) + 2 = 2 * (κ - 1) := by omega
    have hidx2 : 2 * (κ - 1) + 1 = n := by omega
    have hsplit :
        Icc 1 (Nat.fib n - 1) =
          Icc 1 (Nat.fib (2 * (κ - 1)) - 1) ∪
            Icc (Nat.fib (2 * (κ - 1))) (Nat.fib n - 1) := by
      rw [← hidx2]
      ext x
      simp only [mem_Icc, mem_union]
      omega
    have hdisj :
        Disjoint (Icc 1 (Nat.fib (2 * (κ - 1)) - 1))
          (Icc (Nat.fib (2 * (κ - 1))) (Nat.fib n - 1)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [mem_Icc] at hx1 hx2
      omega
    rw [hsplit, sum_union hdisj, hidx1, hidx2]
  · rw [hgen, fibGenusSigma_eq_sum]
    congr 2
    have hidx : 2 * (κ - 1) + 2 = n := by omega
    rw [hidx]

/-- **Theorem 4.11 (`main.tex:653`)**: for `n ≥ 3`, `S = ⟨F_n, F_{n + 2}, F_{n + 4}, …⟩`, and
`κ = S.embeddingDimension`:
- if `n = 2 * κ - 1`, `g(S) = (σ_{κ - 2} + ρ_{κ - 1}) / F_n - (F_n - 1) / 2` in `ℚ`;
- if `n = 2 * κ`, `g(S) = σ_{κ - 1} / F_n - (F_n - 1) / 2` in `ℚ`. -/
theorem numericalGenus_fibSubseq_two {n : ℕ} (hn : 3 ≤ n) :
    let S := genFibSubseqSubmonoid 1 1 n 2
    let κ := S.embeddingDimension
    (n = 2 * κ - 1 →
      (S.numericalGenus : ℚ) =
        ((fibGenusSigma n (κ - 2) + fibGenusRho n (κ - 1) : ℕ) : ℚ) / (Nat.fib n : ℚ) -
          ((Nat.fib n : ℚ) - 1) / 2) ∧
    (n = 2 * κ →
      (S.numericalGenus : ℚ) =
        (fibGenusSigma n (κ - 1) : ℚ) / (Nat.fib n : ℚ) - ((Nat.fib n : ℚ) - 1) / 2) := by
  dsimp only
  set S := genFibSubseqSubmonoid 1 1 n 2
  set κ := S.embeddingDimension
  have hfn_pos : 0 < Nat.fib n := Nat.fib_pos.mpr (by omega)
  have hfn_ne : (Nat.fib n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hfn_pos.ne'
  obtain ⟨hnat_odd, hnat_even⟩ := numericalGenus_fibSubseq_two_nat hn
  refine ⟨fun hodd ↦ ?_, fun heven ↦ ?_⟩
  · have hmul :
        ((2 * Nat.fib n * S.numericalGenus + Nat.fib n * (Nat.fib n - 1) : ℕ) : ℚ) =
          ((2 * (fibGenusSigma n (κ - 2) + fibGenusRho n (κ - 1)) : ℕ) : ℚ) := by
      rw [hnat_odd hodd]
    push_cast [hfn_pos] at hmul ⊢
    field_simp
    linarith
  · have hmul :
        ((2 * Nat.fib n * S.numericalGenus + Nat.fib n * (Nat.fib n - 1) : ℕ) : ℚ) =
          ((2 * fibGenusSigma n (κ - 1) : ℕ) : ℚ) := by
      rw [hnat_even heven]
    push_cast [hfn_pos] at hmul
    field_simp
    linarith

/-! ### Non-Vacuity Witnesses on Concrete Fibonacci and Lucas Subsequences -/

/-- Non-vacuous witness on `S = ⟨F_5, F_7, F_9, …⟩ = ⟨5, 13, 34⟩`:
`e(S) = 3`, `F(S) = 42`, and `g(S) = 22`. -/
example :
    (genFibSubseqSubmonoid 1 1 5 2).embeddingDimension = 3 ∧
      (genFibSubseqSubmonoid 1 1 5 2).numericalFrobenius = 42 ∧
      ((genFibSubseqSubmonoid 1 1 5 2).numericalGenus : ℚ) = 22 := by
  have he : (genFibSubseqSubmonoid 1 1 5 2).embeddingDimension = 3 :=
    embeddingDimension_fibSubseq_two (n := 5) (by decide)
  have hf : (genFibSubseqSubmonoid 1 1 5 2).numericalFrobenius = 42 := by
    rw [numericalFrobenius_fibSubseq_two (n := 5) (by decide)]
    decide
  have hg := (numericalGenus_fibSubseq_two (n := 5) (by decide)).1 (by rw [he])
  rw [he] at hg
  have hval :
      ((fibGenusSigma 5 (3 - 2) + fibGenusRho 5 (3 - 1) : ℕ) : ℚ) / (Nat.fib 5 : ℚ) -
        ((Nat.fib 5 : ℚ) - 1) / 2 = 22 := by
    norm_num [fibGenusSigma, fibGenusRho]
  exact ⟨he, hf, hg.trans hval⟩

/-- Non-vacuous witness on `S = ⟨L_4, L_6, L_8, …⟩ = ⟨7, 18, 47⟩`:
`e(S) = 3` and `F(S) = 87`. -/
example :
    (genFibSubseqSubmonoid 1 3 4 2).embeddingDimension = 3 ∧
      (genFibSubseqSubmonoid 1 3 4 2).numericalFrobenius = 87 := by
  refine ⟨embeddingDimension_lucasSubseq_two (n := 4) (by decide), ?_⟩
  rw [numericalFrobenius_lucasSubseq_two (n := 4) (by decide)]
  decide

end Papers.arxiv_2411_04465
