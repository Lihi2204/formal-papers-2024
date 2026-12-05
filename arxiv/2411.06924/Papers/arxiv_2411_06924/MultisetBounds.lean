module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kurt Mehlhorn, "Maximizing Nash Social
   Welfare in 2-Value Instances: A Simpler Proof for the Half-Integer Case", arXiv:2411.06924,
   https://arxiv.org/abs/2411.06924. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_06924.LargeBundles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Multiset Product Bounds, Heavy Capacities, and Local Rebalancing

This module formalizes Equation `(1)` (`main.tex:766`), Discrete Schur-Concavity for balanced
integer multisets, and three structural lemmas from Kurt Mehlhorn, *"Maximizing Nash Social
Welfare in 2-Value Instances: A Simpler Proof for the Half-Integer Case"* (`arXiv:2411.06924`):

* **Equation `(1)` (`main.tex:766`)**: among small-bundle allocations with values in
  `{x, x + 1/2, x + 1}` and fixed total value, maximizing Nash Social Welfare is equivalent to
  maximizing the count `m_{1/2}` of bundles of value `x + 1/2`.
* **Lemma `less-more` (`main.tex:805`)**: if `A` is suboptimal, any closest optimal allocation `O`
  has strictly more bundles of value `x + 1/2` in `N_s` than `A` and strictly fewer bundles of
  value `x + 1` in `N_s` than `A`.
* **Lemma `max number of heavy` (`main.tex:827–833`)**: exact characterization of the maximum
  heavy-good capacities `r_0`, `r_{1/2}`, `r_1` for bundles of values `x`, `x + 1/2`, `x + 1`.
* **Lemma `simple observation` (`main.tex:845`)**: transferring one heavy good from a heavier-degree
  agent `j` to a lighter-degree agent `i` with `w_i ≠ w_j` and redistributing their combined light
  goods greedily does not decrease Nash Social Welfare.

## Main definitions

* `Papers.arxiv_2411_06924.HalfIntInstance.valCount`: count of small agents with a given doubled
  bundle value.
* `Papers.arxiv_2411_06924.HalfIntInstance.topCount`: count of small agents with bundle value
  `x + 1`.
* `Papers.arxiv_2411_06924.HalfIntInstance.IsAchievableDoubled`: whether a doubled value `2w`
  can be realized as `(2s) r + 2 ℓ` for nonnegative integers `r, ℓ`.
* `Papers.arxiv_2411_06924.HalfIntInstance.maxHeavy`: closed-form maximum number of heavy goods
  a bundle of doubled value `2w` can contain.

## Main results

* `Papers.arxiv_2411_06924.prod_le_of_balanced_nat`: Discrete Schur-Concavity on `Finset`.
* `Papers.arxiv_2411_06924.doubledProd_le_iff_halfCount_le`: Equation `(1)` (`main.tex:766`).
* `Papers.arxiv_2411_06924.lemma_less_more`: Lemma `less-more` (`main.tex:805`).
* `Papers.arxiv_2411_06924.lemma_max_number_of_heavy`: Lemma `max number of heavy`
  (`main.tex:827–833`).
* `Papers.arxiv_2411_06924.lemma_simple_observation`: Lemma `simple observation`
  (`main.tex:845`).
-/

namespace Papers.arxiv_2411_06924

public section

open Cslib.GameTheory.FairDivision.Indivisible

/-! ### 1. Arithmetic & finite update helpers and Discrete Schur-Concavity -/

section MultisetUtilities

private theorem nat_move1_sq_prod {a b : ℕ} (h : a + 2 ≤ b) :
    (a + 1) ^ 2 + (b - 1) ^ 2 < a ^ 2 + b ^ 2 ∧ a * b < (a + 1) * (b - 1) := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + 2 + d := ⟨b - a - 2, by omega⟩
  rw [show a + 2 + d - 1 = a + 1 + d by omega]
  constructor
  · have h1 : (a + 1) ^ 2 + (a + 1 + d) ^ 2 + 2 * (d + 1) = a ^ 2 + (a + 2 + d) ^ 2 := by ring
    omega
  · have h2 : a * (a + 2 + d) + (d + 1) = (a + 1) * (a + 1 + d) := by ring
    omega

private theorem nat_move2_sq_prod {a b : ℕ} (h : a + 4 ≤ b) :
    (a + 2) ^ 2 + (b - 2) ^ 2 < a ^ 2 + b ^ 2 ∧ a * b < (a + 2) * (b - 2) := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + 4 + d := ⟨b - a - 4, by omega⟩
  rw [show a + 4 + d - 2 = a + 2 + d by omega]
  constructor
  · have h1 : (a + 2) ^ 2 + (a + 2 + d) ^ 2 + 4 * (d + 2) = a ^ 2 + (a + 4 + d) ^ 2 := by ring
    omega
  · have h2 : a * (a + 4 + d) + 2 * (d + 2) = (a + 2) * (a + 2 + d) := by ring
    omega

private theorem nat_triple_lo_sq_prod {t : ℕ} (ht : 1 ≤ t) :
    3 * t ^ 2 < (t - 1) ^ 2 + (t - 1) ^ 2 + (t + 2) ^ 2 ∧
    (t - 1) * (t - 1) * (t + 2) < t * t * t := by
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  rw [show k + 1 - 1 = k by omega]
  constructor
  · have h1 : 3 * (k + 1) ^ 2 + 6 = k ^ 2 + k ^ 2 + (k + 1 + 2) ^ 2 := by ring
    omega
  · have h2 : k * k * (k + 1 + 2) + (3 * k + 1) = (k + 1) * (k + 1) * (k + 1) := by ring
    omega

private theorem nat_triple_hi_sq_prod (t : ℕ) :
    3 * (t + 2) ^ 2 < (t + 3) ^ 2 + (t + 3) ^ 2 + t ^ 2 ∧
    (t + 3) * (t + 3) * t < (t + 2) * (t + 2) * (t + 2) := by
  constructor
  · have h1 : 3 * (t + 2) ^ 2 + 6 = (t + 3) ^ 2 + (t + 3) ^ 2 + t ^ 2 := by ring
    omega
  · have h2 : (t + 3) * (t + 3) * t + (3 * t + 8) = (t + 2) * (t + 2) * (t + 2) := by ring
    omega

variable {α : Type*}

/-- Sum, sum of squares, and product formulas after updating two distinct entries on a `Finset`. -/
private theorem update2_formulas [DecidableEq α] (S : Finset α) (g : α → ℕ) {i j : α}
    (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j) (a b : ℕ) :
    (∑ k ∈ S, Function.update (Function.update g i a) j b k + (g i + g j) =
      ∑ k ∈ S, g k + (a + b)) ∧
    (∑ k ∈ S, Function.update (Function.update g i a) j b k ^ 2 + (g i ^ 2 + g j ^ 2) =
      ∑ k ∈ S, g k ^ 2 + (a ^ 2 + b ^ 2)) ∧
    (∏ k ∈ S, Function.update (Function.update g i a) j b k =
      a * b * ∏ k ∈ (S.erase i).erase j, g k) ∧
    (∏ k ∈ S, g k = g i * g j * ∏ k ∈ (S.erase i).erase j, g k) := by
  set g' := Function.update (Function.update g i a) j b
  have hj' : j ∈ S.erase i := Finset.mem_erase.2 ⟨hij.symm, hj⟩
  have hg'i : g' i = a := by simp [g', hij]
  have hg'j : g' j = b := by simp [g']
  have hg'rest (k : α) (hk : k ∈ (S.erase i).erase j) : g' k = g k := by
    have hkj := (Finset.mem_erase.1 hk).1
    have hki := (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1
    simp [g', hki, hkj]
  have hsum (f : α → ℕ) :
      ∑ k ∈ S, f k = f i + f j + ∑ k ∈ (S.erase i).erase j, f k := by
    rw [← Finset.add_sum_erase S f hi, ← Finset.add_sum_erase (S.erase i) f hj']; omega
  have hprod (f : α → ℕ) :
      ∏ k ∈ S, f k = f i * f j * ∏ k ∈ (S.erase i).erase j, f k := by
    rw [← Finset.mul_prod_erase S f hi, ← Finset.mul_prod_erase (S.erase i) f hj', mul_assoc]
  refine ⟨?_, ?_, ?_, hprod g⟩
  · have hr : ∑ k ∈ (S.erase i).erase j, g' k = ∑ k ∈ (S.erase i).erase j, g k :=
      Finset.sum_congr rfl hg'rest
    rw [hsum g', hsum g, hg'i, hg'j, hr]; omega
  · have hr : ∑ k ∈ (S.erase i).erase j, g' k ^ 2 = ∑ k ∈ (S.erase i).erase j, g k ^ 2 :=
      Finset.sum_congr rfl fun k hk => by rw [hg'rest k hk]
    rw [hsum (fun k => g' k ^ 2), hsum (fun k => g k ^ 2), hg'i, hg'j, hr]; omega
  · rw [hprod g', hg'i, hg'j, Finset.prod_congr rfl hg'rest]

/-- Sum, sum of squares, and product formulas after updating three distinct entries on a
`Finset`. -/
private theorem update3_formulas [DecidableEq α] (S : Finset α) (g : α → ℕ) {i₁ i₂ j : α}
    (hi₁ : i₁ ∈ S) (hi₂ : i₂ ∈ S) (hj : j ∈ S)
    (h12 : i₁ ≠ i₂) (h1j : i₁ ≠ j) (h2j : i₂ ≠ j) (a b c : ℕ) :
    (∑ k ∈ S, Function.update (Function.update (Function.update g i₁ a) i₂ b) j c k +
      (g i₁ + g i₂ + g j) = ∑ k ∈ S, g k + (a + b + c)) ∧
    (∑ k ∈ S, Function.update (Function.update (Function.update g i₁ a) i₂ b) j c k ^ 2 +
      (g i₁ ^ 2 + g i₂ ^ 2 + g j ^ 2) = ∑ k ∈ S, g k ^ 2 + (a ^ 2 + b ^ 2 + c ^ 2)) ∧
    (∏ k ∈ S, Function.update (Function.update (Function.update g i₁ a) i₂ b) j c k =
      a * b * c * ∏ k ∈ ((S.erase i₁).erase i₂).erase j, g k) ∧
    (∏ k ∈ S, g k = g i₁ * g i₂ * g j * ∏ k ∈ ((S.erase i₁).erase i₂).erase j, g k) := by
  set g' := Function.update (Function.update (Function.update g i₁ a) i₂ b) j c
  have hi₂' : i₂ ∈ S.erase i₁ := Finset.mem_erase.2 ⟨h12.symm, hi₂⟩
  have hj' : j ∈ (S.erase i₁).erase i₂ :=
    Finset.mem_erase.2 ⟨h2j.symm, Finset.mem_erase.2 ⟨h1j.symm, hj⟩⟩
  have hg'1 : g' i₁ = a := by simp [g', h12, h1j]
  have hg'2 : g' i₂ = b := by simp [g', h2j]
  have hg'j : g' j = c := by simp [g']
  have hg'rest (k : α) (hk : k ∈ ((S.erase i₁).erase i₂).erase j) : g' k = g k := by
    have hkj := (Finset.mem_erase.1 hk).1
    have hk2 := (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1
    have hk1 := (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).2).1
    simp [g', hk1, hk2, hkj]
  have hsum (f : α → ℕ) :
      ∑ k ∈ S, f k = f i₁ + f i₂ + f j + ∑ k ∈ ((S.erase i₁).erase i₂).erase j, f k := by
    rw [← Finset.add_sum_erase S f hi₁, ← Finset.add_sum_erase (S.erase i₁) f hi₂',
      ← Finset.add_sum_erase ((S.erase i₁).erase i₂) f hj']; omega
  have hprod (f : α → ℕ) :
      ∏ k ∈ S, f k = f i₁ * f i₂ * f j * ∏ k ∈ ((S.erase i₁).erase i₂).erase j, f k := by
    rw [← Finset.mul_prod_erase S f hi₁, ← Finset.mul_prod_erase (S.erase i₁) f hi₂',
      ← Finset.mul_prod_erase ((S.erase i₁).erase i₂) f hj']; ring
  refine ⟨?_, ?_, ?_, hprod g⟩
  · have hr : ∑ k ∈ ((S.erase i₁).erase i₂).erase j, g' k =
        ∑ k ∈ ((S.erase i₁).erase i₂).erase j, g k := Finset.sum_congr rfl hg'rest
    rw [hsum g', hsum g, hg'1, hg'2, hg'j, hr]; omega
  · have hr : ∑ k ∈ ((S.erase i₁).erase i₂).erase j, g' k ^ 2 =
        ∑ k ∈ ((S.erase i₁).erase i₂).erase j, g k ^ 2 :=
      Finset.sum_congr rfl fun k hk => by rw [hg'rest k hk]
    rw [hsum (fun k => g' k ^ 2), hsum (fun k => g k ^ 2), hg'1, hg'2, hg'j, hr]; omega
  · rw [hprod g', hg'1, hg'2, hg'j, Finset.prod_congr rfl hg'rest]

/-- Sum and product decomposition of a function on `S` taking values in
`{twoX, twoX + 1, twoX + 2}`. -/
private theorem three_val_decomp (S : Finset α) (twoX : ℕ) (u : α → ℕ)
    (hu : ∀ i ∈ S, twoX ≤ u i ∧ u i ≤ twoX + 2) :
    let c0 := (S.filter fun i => u i = twoX).card
    let c1 := (S.filter fun i => u i = twoX + 1).card
    let c2 := (S.filter fun i => u i = twoX + 2).card
    c0 + c1 + c2 = S.card ∧
    c0 * twoX + c1 * (twoX + 1) + c2 * (twoX + 2) = ∑ i ∈ S, u i ∧
    ∏ i ∈ S, u i = twoX ^ c0 * (twoX + 1) ^ c1 * (twoX + 2) ^ c2 := by
  classical
  let S0 := S.filter fun i => u i = twoX
  let S1 := S.filter fun i => u i = twoX + 1
  let S2 := S.filter fun i => u i = twoX + 2
  have hd01 : Disjoint S0 S1 := Finset.disjoint_left.2 fun i h0 h1 => by
    have := (Finset.mem_filter.1 h0).2; have := (Finset.mem_filter.1 h1).2; omega
  have hd02 : Disjoint S0 S2 := Finset.disjoint_left.2 fun i h0 h2 => by
    have := (Finset.mem_filter.1 h0).2; have := (Finset.mem_filter.1 h2).2; omega
  have hd12 : Disjoint S1 S2 := Finset.disjoint_left.2 fun i h1 h2 => by
    have := (Finset.mem_filter.1 h1).2; have := (Finset.mem_filter.1 h2).2; omega
  have hd01_2 : Disjoint (S0 ∪ S1) S2 := Finset.disjoint_union_left.2 ⟨hd02, hd12⟩
  have hunion : S0 ∪ S1 ∪ S2 = S := by
    ext i
    simp only [S0, S1, S2, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((⟨hi, _⟩ | ⟨hi, _⟩) | ⟨hi, _⟩) <;> exact hi
    · intro hi
      have ⟨hlo, hhi⟩ := hu i hi
      by_cases h0 : u i = twoX
      · exact Or.inl (Or.inl ⟨hi, h0⟩)
      · by_cases h1 : u i = twoX + 1
        · exact Or.inl (Or.inr ⟨hi, h1⟩)
        · exact Or.inr ⟨hi, by omega⟩
  have hcard : S0.card + S1.card + S2.card = S.card := by
    rw [← Finset.card_union_of_disjoint hd01, ← Finset.card_union_of_disjoint hd01_2, hunion]
  have hs0 : ∑ i ∈ S0, u i = S0.card * twoX := by
    rw [Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.1 hi).2), Finset.sum_const,
      smul_eq_mul]
  have hs1 : ∑ i ∈ S1, u i = S1.card * (twoX + 1) := by
    rw [Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.1 hi).2), Finset.sum_const,
      smul_eq_mul]
  have hs2 : ∑ i ∈ S2, u i = S2.card * (twoX + 2) := by
    rw [Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.1 hi).2), Finset.sum_const,
      smul_eq_mul]
  have hsu : S0.card * twoX + S1.card * (twoX + 1) + S2.card * (twoX + 2) = ∑ i ∈ S, u i := by
    rw [← hunion, Finset.sum_union hd01_2, Finset.sum_union hd01, hs0, hs1, hs2]
  have hp0 : ∏ i ∈ S0, u i = twoX ^ S0.card := by
    rw [Finset.prod_congr rfl (fun i hi => (Finset.mem_filter.1 hi).2), Finset.prod_const]
  have hp1 : ∏ i ∈ S1, u i = (twoX + 1) ^ S1.card := by
    rw [Finset.prod_congr rfl (fun i hi => (Finset.mem_filter.1 hi).2), Finset.prod_const]
  have hp2 : ∏ i ∈ S2, u i = (twoX + 2) ^ S2.card := by
    rw [Finset.prod_congr rfl (fun i hi => (Finset.mem_filter.1 hi).2), Finset.prod_const]
  have hpr : ∏ i ∈ S, u i = twoX ^ S0.card * (twoX + 1) ^ S1.card * (twoX + 2) ^ S2.card := by
    rw [← hunion, Finset.prod_union hd01_2, Finset.prod_union hd01, hp0, hp1, hp2]
  exact ⟨hcard, hsu, hpr⟩

/-- Any two balanced functions (values differing by at most `1`) on `S` with the same sum have
the same product. -/
private theorem prod_eq_of_both_balanced (S : Finset α) (a b : α → ℕ)
    (hsum : ∑ i ∈ S, a i = ∑ i ∈ S, b i)
    (ha : ∀ i ∈ S, ∀ j ∈ S, a i ≤ a j + 1)
    (hb : ∀ i ∈ S, ∀ j ∈ S, b i ≤ b j + 1) :
    ∏ i ∈ S, b i = ∏ i ∈ S, a i := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  set T := ∑ i ∈ S, a i
  set k := S.card
  have hk_pos : 0 < k := Finset.card_pos.2 hne
  set v := T / k
  set r := T % k
  have hdiv : k * v + r = T := Nat.div_add_mod T k
  have hr_lt : r < k := Nat.mod_lt T hk_pos
  have hprod_eq (f : α → ℕ) (hfsum : ∑ i ∈ S, f i = T) (hf : ∀ i ∈ S, ∀ j ∈ S, f i ≤ f j + 1) :
      ∏ i ∈ S, f i = (v + 1) ^ r * v ^ (k - r) := by
    have hrange (i : α) (hi : i ∈ S) : f i = v ∨ f i = v + 1 := by
      have hge : v ≤ f i := by
        by_contra hlt
        have hall (j : α) (hj : j ∈ S) : f j ≤ v := by have := hf j hj i hi; omega
        have hsum_lt : ∑ j ∈ S, f j < ∑ _j ∈ S, v :=
          Finset.sum_lt_sum hall ⟨i, hi, by omega⟩
        rw [Finset.sum_const, smul_eq_mul] at hsum_lt
        have : S.card * v = k * v := rfl
        omega
      have hle : f i ≤ v + 1 := by
        by_contra hgt
        have hall (j : α) (hj : j ∈ S) : v + 1 ≤ f j := by have := hf i hi j hj; omega
        have hsum_ge : ∑ _j ∈ S, (v + 1) < ∑ j ∈ S, f j :=
          Finset.sum_lt_sum hall ⟨i, hi, by omega⟩
        rw [Finset.sum_const, smul_eq_mul] at hsum_ge
        have : S.card * (v + 1) = k * v + k := by dsimp [k]; ring
        omega
      omega
    let S1 := S.filter fun i => f i = v + 1
    let S0 := S.filter fun i => f i = v
    have hdisj : Disjoint S1 S0 :=
      Finset.disjoint_left.2 fun i h1 h0 => by
        have := (Finset.mem_filter.1 h1).2
        have := (Finset.mem_filter.1 h0).2
        omega
    have hunion : S1 ∪ S0 = S := by
      ext i
      simp only [S1, S0, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
      · intro hi
        rcases hrange i hi with h | h
        · exact Or.inr ⟨hi, h⟩
        · exact Or.inl ⟨hi, h⟩
    have hcard : S1.card + S0.card = k := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hs1 : ∑ i ∈ S1, f i = S1.card * (v + 1) := by
      rw [Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.1 hi).2), Finset.sum_const,
        smul_eq_mul]
    have hs0 : ∑ i ∈ S0, f i = S0.card * v := by
      rw [Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.1 hi).2), Finset.sum_const,
        smul_eq_mul]
    have hfsum' : S1.card * (v + 1) + S0.card * v = T := by
      rw [← hfsum, ← hunion, Finset.sum_union hdisj, hs1, hs0]
    have hS1 : S1.card = r := by
      have : S1.card * (v + 1) + S0.card * v = k * v + S1.card := by
        rw [← hcard]; ring
      omega
    have hS0 : S0.card = k - r := by omega
    rw [← hunion, Finset.prod_union hdisj]
    have hp1 : ∏ i ∈ S1, f i = (v + 1) ^ r := by
      rw [Finset.prod_congr rfl (fun i hi => (Finset.mem_filter.1 hi).2),
        Finset.prod_const, hS1]
    have hp0 : ∏ i ∈ S0, f i = v ^ (k - r) := by
      rw [Finset.prod_congr rfl (fun i hi => (Finset.mem_filter.1 hi).2),
        Finset.prod_const, hS0]
    rw [hp1, hp0]
  rw [hprod_eq b hsum.symm hb, hprod_eq a rfl ha]

/-- **Discrete Schur-Concavity**: among all `ℕ`-valued functions on a finite set `S` with fixed
sum, any balanced function (values differing by at most `1`) maximizes the product. -/
theorem prod_le_of_balanced_nat (S : Finset α) (a b : α → ℕ)
    (hsum : ∑ i ∈ S, a i = ∑ i ∈ S, b i)
    (ha : ∀ i ∈ S, ∀ j ∈ S, a i ≤ a j + 1) :
    ∏ i ∈ S, b i ≤ ∏ i ∈ S, a i := by
  classical
  have hind : ∀ M : ℕ, ∀ b : α → ℕ, ∑ i ∈ S, b i ^ 2 ≤ M →
      ∑ i ∈ S, a i = ∑ i ∈ S, b i → ∏ i ∈ S, b i ≤ ∏ i ∈ S, a i := by
    intro M
    induction M with
    | zero =>
      intro b hsq hsum'
      have hb0 (i : α) (hi : i ∈ S) : b i = 0 := by
        have hle : b i ^ 2 ≤ ∑ j ∈ S, b j ^ 2 :=
          Finset.single_le_sum (f := fun j => b j ^ 2) (fun _ _ => Nat.zero_le _) hi
        nlinarith
      exact (prod_eq_of_both_balanced S a b hsum' ha (fun i hi j hj => by
        rw [hb0 i hi, hb0 j hj]; omega)).le
    | succ M ih =>
      intro b hsq hsum'
      by_cases hbal : ∀ i ∈ S, ∀ j ∈ S, b i ≤ b j + 1
      · exact (prod_eq_of_both_balanced S a b hsum' ha hbal).le
      · push Not at hbal
        obtain ⟨i, hi, j, hj, hgap⟩ := hbal
        have hij : i ≠ j := by intro h; subst h; omega
        obtain ⟨hfsum, hfsq, hfp', hfp⟩ := update2_formulas S b hi hj hij (b i - 1) (b j + 1)
        obtain ⟨hsq_lt, hmul_lt⟩ := nat_move1_sq_prod (a := b j) (b := b i) (by omega)
        have hprod_le : ∏ k ∈ S, b k ≤
            ∏ k ∈ S, Function.update (Function.update b i (b i - 1)) j (b j + 1) k := by
          rw [hfp, hfp']
          exact Nat.mul_le_mul_right _
            (by rw [mul_comm (b i), mul_comm (b i - 1)]; exact hmul_lt.le)
        exact le_trans hprod_le
          (ih (Function.update (Function.update b i (b i - 1)) j (b j + 1))
            (by omega) (by omega))
  exact hind (∑ i ∈ S, b i ^ 2) b le_rfl hsum

/-- Strict Discrete Schur-Concavity: if `b` is strictly positive and unbalanced on `S`, then its
product is strictly smaller than that of any balanced `a` with the same sum. -/
theorem prod_lt_of_balanced_nat (S : Finset α) (a b : α → ℕ)
    (hsum : ∑ i ∈ S, a i = ∑ i ∈ S, b i)
    (ha : ∀ i ∈ S, ∀ j ∈ S, a i ≤ a j + 1)
    (hb_pos : ∀ i ∈ S, 0 < b i)
    (hunbal : ∃ i ∈ S, ∃ j ∈ S, b j + 2 ≤ b i) :
    ∏ i ∈ S, b i < ∏ i ∈ S, a i := by
  classical
  obtain ⟨i, hi, j, hj, hgap⟩ := hunbal
  have hij : i ≠ j := by intro h; subst h; omega
  obtain ⟨hfsum, _, hfp', hfp⟩ := update2_formulas S b hi hj hij (b i - 1) (b j + 1)
  obtain ⟨_, hmul_lt⟩ := nat_move1_sq_prod (a := b j) (b := b i) hgap
  have hprod_lt : ∏ k ∈ S, b k <
      ∏ k ∈ S, Function.update (Function.update b i (b i - 1)) j (b j + 1) k := by
    rw [hfp, hfp']
    have hrest_pos : 0 < ∏ k ∈ (S.erase i).erase j, b k :=
      Finset.prod_pos fun k hk =>
        hb_pos k (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).2
    refine Nat.mul_lt_mul_of_pos_right ?_ hrest_pos
    rw [mul_comm (b i), mul_comm (b i - 1)]; exact hmul_lt
  exact lt_of_lt_of_le hprod_lt
    (prod_le_of_balanced_nat S a (Function.update (Function.update b i (b i - 1)) j (b j + 1))
      (by omega) ha)

/-! ### 2. Equation `(1)` (`main.tex:766`) and Lemma `less-more` (`main.tex:805`) -/

/-- Three-value product comparison on `S` for values in `{twoX, twoX + 1, twoX + 2}`
(doubled-unit form of Equation `(1)`, `main.tex:766`). -/
theorem doubledProd_three_val_le_of_halfCount_le (S : Finset α) (twoX : ℕ) (f g : α → ℕ)
    (hf : ∀ i ∈ S, twoX ≤ f i ∧ f i ≤ twoX + 2)
    (hg : ∀ i ∈ S, twoX ≤ g i ∧ g i ≤ twoX + 2)
    (hsum : ∑ i ∈ S, f i = ∑ i ∈ S, g i)
    (hhalf : (S.filter fun i => f i = twoX + 1).card ≤
      (S.filter fun i => g i = twoX + 1).card) :
    ∏ i ∈ S, f i ≤ ∏ i ∈ S, g i := by
  obtain ⟨hcf, hsf, hpf⟩ := three_val_decomp S twoX f hf
  obtain ⟨hcg, hsg, hpg⟩ := three_val_decomp S twoX g hg
  set f0 := (S.filter fun i => f i = twoX).card
  set f1 := (S.filter fun i => f i = twoX + 1).card
  set f2 := (S.filter fun i => f i = twoX + 2).card
  set g0 := (S.filter fun i => g i = twoX).card
  set g1 := (S.filter fun i => g i = twoX + 1).card
  set g2 := (S.filter fun i => g i = twoX + 2).card
  have hrel : f1 + 2 * f2 = g1 + 2 * g2 := by
    have h1 : f0 * twoX + f1 * (twoX + 1) + f2 * (twoX + 2) =
        S.card * twoX + (f1 + 2 * f2) := by rw [← hcf]; ring
    have h2 : g0 * twoX + g1 * (twoX + 1) + g2 * (twoX + 2) =
        S.card * twoX + (g1 + 2 * g2) := by rw [← hcg]; ring
    omega
  set d := f2 - g2
  have hg1_eq : g1 = f1 + 2 * d := by omega
  have hf2_eq : f2 = g2 + d := by omega
  have hf0_eq : f0 = g0 + d := by omega
  rw [hpf, hpg, hg1_eq, hf2_eq, hf0_eq]
  have hbase : twoX * (twoX + 2) ≤ (twoX + 1) ^ 2 := by nlinarith
  have hpow : (twoX * (twoX + 2)) ^ d ≤ ((twoX + 1) ^ 2) ^ d := Nat.pow_le_pow_left hbase d
  have hlhs : twoX ^ (g0 + d) * (twoX + 1) ^ f1 * (twoX + 2) ^ (g2 + d) =
      (twoX * (twoX + 2)) ^ d * (twoX ^ g0 * (twoX + 1) ^ f1 * (twoX + 2) ^ g2) := by
    rw [pow_add, pow_add, mul_pow]; ring
  have hrhs : twoX ^ g0 * (twoX + 1) ^ (f1 + 2 * d) * (twoX + 2) ^ g2 =
      ((twoX + 1) ^ 2) ^ d * (twoX ^ g0 * (twoX + 1) ^ f1 * (twoX + 2) ^ g2) := by
    rw [pow_add, pow_mul]; ring
  rw [hlhs, hrhs]
  exact Nat.mul_le_mul_right _ hpow

/-- **Equation `(1)` (`main.tex:766`)** in `ℕ`: for `twoX > 0` and values in
`{twoX, twoX + 1, twoX + 2}` with equal sums, `∏ f ≤ ∏ g` iff `f` has at most as many `twoX + 1`
entries as `g`. -/
theorem doubledProd_le_iff_halfCount_le (S : Finset α) {twoX : ℕ} (htwoX : 0 < twoX)
    (f g : α → ℕ)
    (hf : ∀ i ∈ S, twoX ≤ f i ∧ f i ≤ twoX + 2)
    (hg : ∀ i ∈ S, twoX ≤ g i ∧ g i ≤ twoX + 2)
    (hsum : ∑ i ∈ S, f i = ∑ i ∈ S, g i) :
    ∏ i ∈ S, f i ≤ ∏ i ∈ S, g i ↔
      (S.filter fun i => f i = twoX + 1).card ≤ (S.filter fun i => g i = twoX + 1).card := by
  constructor
  · intro hle
    by_contra hgt
    have hlt : (S.filter fun i => g i = twoX + 1).card <
        (S.filter fun i => f i = twoX + 1).card := not_le.1 hgt
    obtain ⟨hcf, hsf, hpf⟩ := three_val_decomp S twoX f hf
    obtain ⟨hcg, hsg, hpg⟩ := three_val_decomp S twoX g hg
    set f0 := (S.filter fun i => f i = twoX).card
    set f1 := (S.filter fun i => f i = twoX + 1).card
    set f2 := (S.filter fun i => f i = twoX + 2).card
    set g0 := (S.filter fun i => g i = twoX).card
    set g1 := (S.filter fun i => g i = twoX + 1).card
    set g2 := (S.filter fun i => g i = twoX + 2).card
    have hrel : f1 + 2 * f2 = g1 + 2 * g2 := by
      have h1 : f0 * twoX + f1 * (twoX + 1) + f2 * (twoX + 2) =
          S.card * twoX + (f1 + 2 * f2) := by rw [← hcf]; ring
      have h2 : g0 * twoX + g1 * (twoX + 1) + g2 * (twoX + 2) =
          S.card * twoX + (g1 + 2 * g2) := by rw [← hcg]; ring
      omega
    set d := g2 - f2
    have hd_pos : 0 < d := by omega
    have hf1_eq : f1 = g1 + 2 * d := by omega
    have hg2_eq : g2 = f2 + d := by omega
    have hg0_eq : g0 = f0 + d := by omega
    have hbase : twoX * (twoX + 2) < (twoX + 1) ^ 2 := by nlinarith
    have hpow : (twoX * (twoX + 2)) ^ d < ((twoX + 1) ^ 2) ^ d :=
      Nat.pow_lt_pow_left hbase (Nat.ne_of_gt hd_pos)
    have hpos_common : 0 < twoX ^ f0 * (twoX + 1) ^ g1 * (twoX + 2) ^ f2 := by positivity
    have hlt_prod : ∏ i ∈ S, g i < ∏ i ∈ S, f i := by
      rw [hpg, hpf, hf1_eq, hg2_eq, hg0_eq]
      have hlhs : twoX ^ (f0 + d) * (twoX + 1) ^ g1 * (twoX + 2) ^ (f2 + d) =
          (twoX * (twoX + 2)) ^ d * (twoX ^ f0 * (twoX + 1) ^ g1 * (twoX + 2) ^ f2) := by
        rw [pow_add, pow_add, mul_pow]; ring
      have hrhs : twoX ^ f0 * (twoX + 1) ^ (g1 + 2 * d) * (twoX + 2) ^ f2 =
          ((twoX + 1) ^ 2) ^ d * (twoX ^ f0 * (twoX + 1) ^ g1 * (twoX + 2) ^ f2) := by
        rw [pow_add, pow_mul]; ring
      rw [hlhs, hrhs]
      exact Nat.mul_lt_mul_of_pos_right hpow hpos_common
    omega
  · exact doubledProd_three_val_le_of_halfCount_le S twoX f g hf hg hsum

/-- Part 1 of abstract **Lemma `less-more` (`main.tex:805`)**: strictly more `twoX + 1` entries. -/
private theorem less_more_halfCount (S : Finset α) {twoX : ℕ} (htwoX : 0 < twoX) (f g : α → ℕ)
    (hf : ∀ i ∈ S, twoX ≤ f i ∧ f i ≤ twoX + 2)
    (hsum : ∑ i ∈ S, f i = ∑ i ∈ S, g i)
    (hlt : ∏ i ∈ S, f i < ∏ i ∈ S, g i) :
    (S.filter fun i => f i = twoX + 1).card < (S.filter fun i => g i = twoX + 1).card := by
  classical
  set mHalf := (S.filter fun i => f i = twoX + 1).card
  by_contra hle
  have hle' : (S.filter fun i => g i = twoX + 1).card ≤ mHalf := not_lt.1 hle
  have hind : ∀ M : ℕ, ∀ u : α → ℕ, ∑ i ∈ S, u i ^ 2 ≤ M →
      ∑ i ∈ S, f i = ∑ i ∈ S, u i →
      (S.filter fun i => u i = twoX + 1).card ≤ mHalf →
      ∏ i ∈ S, f i < ∏ i ∈ S, u i → False := by
    intro M
    induction M with
    | zero =>
      intro u hsq _ _ hlt'
      rcases S.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
      · simp at hlt'
      · have hu0 : u i = 0 := by
          have : u i ^ 2 ≤ ∑ j ∈ S, u j ^ 2 :=
            Finset.single_le_sum (f := fun j => u j ^ 2) (fun _ _ => Nat.zero_le _) hi
          nlinarith
        have : ∏ j ∈ S, u j = 0 := Finset.prod_eq_zero hi hu0
        omega
    | succ M ih =>
      intro u hsq hsum' hnle hlt'
      have step2 (i j : α) (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j) (a b : ℕ)
          (hadd : a + b = u i + u j)
          (hsq_ab : a ^ 2 + b ^ 2 < u i ^ 2 + u j ^ 2)
          (hprod_ab : u i * u j ≤ a * b)
          (hhalf_ab : (S.filter fun k =>
            Function.update (Function.update u i a) j b k = twoX + 1).card ≤ mHalf) :
          False := by
        obtain ⟨hsu, hsq', hpr', hpr⟩ := update2_formulas S u hi hj hij a b
        have hprod_le : ∏ k ∈ S, u k ≤
            ∏ k ∈ S, Function.update (Function.update u i a) j b k := by
          rw [hpr, hpr']; exact Nat.mul_le_mul_right _ hprod_ab
        exact ih (Function.update (Function.update u i a) j b)
          (by omega) (by omega) hhalf_ab (by omega)
      have card_update2 (i j : α) (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j) (a b : ℕ) :
          (S.filter fun k =>
            Function.update (Function.update u i a) j b k = twoX + 1).card +
            (if u i = twoX + 1 then 1 else 0) + (if u j = twoX + 1 then 1 else 0) =
          (S.filter fun k => u k = twoX + 1).card +
            (if a = twoX + 1 then 1 else 0) + (if b = twoX + 1 then 1 else 0) := by
        set u' := Function.update (Function.update u i a) j b
        have hcard_eq (w : α → ℕ) :
            (S.filter fun k => w k = twoX + 1).card =
              ∑ k ∈ S, if w k = twoX + 1 then 1 else 0 := Finset.card_filter _ _
        have hj' : j ∈ S.erase i := Finset.mem_erase.2 ⟨hij.symm, hj⟩
        have hexp (w : α → ℕ) :
            ∑ k ∈ S, (if w k = twoX + 1 then 1 else 0) =
              (if w i = twoX + 1 then 1 else 0) + (if w j = twoX + 1 then 1 else 0) +
              ∑ k ∈ (S.erase i).erase j, if w k = twoX + 1 then 1 else 0 := by
          rw [← Finset.add_sum_erase S _ hi, ← Finset.add_sum_erase (S.erase i) _ hj']; omega
        rw [hcard_eq u', hcard_eq u, hexp u', hexp u]
        have hrest : ∑ k ∈ (S.erase i).erase j, (if u' k = twoX + 1 then 1 else 0) =
            ∑ k ∈ (S.erase i).erase j, (if u k = twoX + 1 then 1 else 0) :=
          Finset.sum_congr rfl fun k hk => by
            have hkj := (Finset.mem_erase.1 hk).1
            have hki := (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1
            simp [u', hki, hkj]
        have hu'i : u' i = a := by simp [u', hij]
        have hu'j : u' j = b := by simp [u']
        rw [hrest, hu'i, hu'j]; omega
      by_cases hall : ∀ i ∈ S, twoX ≤ u i ∧ u i ≤ twoX + 2
      · have hle_prod := doubledProd_three_val_le_of_halfCount_le S twoX u f hall hf
          hsum'.symm hnle
        omega
      have hex_out : (∃ e ∈ S, u e < twoX) ∨ (∃ d ∈ S, twoX + 2 < u d) := by
        push Not at hall
        obtain ⟨i, hi, hbad⟩ := hall
        by_cases hlt_i : u i < twoX
        · exact Or.inl ⟨i, hi, hlt_i⟩
        · exact Or.inr ⟨i, hi, hbad (not_lt.1 hlt_i)⟩
      -- Subcase A: `n_half > 0` -> 1-unit move decreases `n_half` by 1.
      by_cases hnh_pos : 0 < (S.filter fun k => u k = twoX + 1).card
      · obtain ⟨w, hw⟩ := Finset.card_pos.1 hnh_pos
        have hwS : w ∈ S := (Finset.mem_filter.1 hw).1
        have hwu : u w = twoX + 1 := (Finset.mem_filter.1 hw).2
        rcases hex_out with ⟨e, he, hue⟩ | ⟨d, hd, hud⟩
        · have hew : e ≠ w := by intro h; subst h; omega
          have hcu := card_update2 e w he hwS hew (u e + 1) (u w - 1)
          obtain ⟨hsq1, hpr1⟩ := nat_move1_sq_prod (a := u e) (b := u w) (by omega)
          exact step2 e w he hwS hew (u e + 1) (u w - 1) (by omega) hsq1 hpr1.le
            (by split_ifs at hcu <;> omega)
        · have hwd : w ≠ d := by intro h; subst h; omega
          have hcu := card_update2 w d hwS hd hwd (u w + 1) (u d - 1)
          obtain ⟨hsq1, hpr1⟩ := nat_move1_sq_prod (a := u w) (b := u d) (by omega)
          exact step2 w d hwS hd hwd (u w + 1) (u d - 1) (by omega) hsq1 hpr1.le
            (by split_ifs at hcu <;> omega)
      -- Now `n_half = 0`.
      have hnh0 : (S.filter fun k => u k = twoX + 1).card = 0 := by omega
      have hu_ne_half (k : α) (hk : k ∈ S) : u k ≠ twoX + 1 := by
        intro heq
        have hmem : k ∈ S.filter fun j => u j = twoX + 1 := Finset.mem_filter.2 ⟨hk, heq⟩
        have := Finset.card_pos.2 ⟨k, hmem⟩; omega
      have hsum_lo : S.card * twoX ≤ ∑ k ∈ S, u k := by
        rw [← hsum']
        calc S.card * twoX = ∑ _k ∈ S, twoX := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ k ∈ S, f k := Finset.sum_le_sum fun k hk => (hf k hk).1
      have hsum_hi : ∑ k ∈ S, u k ≤ S.card * (twoX + 2) := by
        rw [← hsum']
        calc ∑ k ∈ S, f k ≤ ∑ _k ∈ S, (twoX + 2) := Finset.sum_le_sum fun k hk => (hf k hk).2
          _ = S.card * (twoX + 2) := by rw [Finset.sum_const, smul_eq_mul]
      have hex_d_of_low (e : α) (he : e ∈ S) (hue : u e < twoX) :
          ∃ d ∈ S, twoX + 2 ≤ u d := by
        by_contra hno; push Not at hno
        have hall_le (k : α) (hk : k ∈ S) : u k ≤ twoX := by
          have := hno k hk; have := hu_ne_half k hk; omega
        have hlt_sum : ∑ k ∈ S, u k < ∑ _k ∈ S, twoX :=
          Finset.sum_lt_sum hall_le ⟨e, he, hue⟩
        rw [Finset.sum_const, smul_eq_mul] at hlt_sum; omega
      have hex_e_of_high (d : α) (hd : d ∈ S) (hud : twoX + 2 < u d) :
          ∃ e ∈ S, u e ≤ twoX := by
        by_contra hno; push Not at hno
        have hall_ge (k : α) (hk : k ∈ S) : twoX + 2 ≤ u k := by
          have := hno k hk; have := hu_ne_half k hk; omega
        have hgt_sum : ∑ _k ∈ S, (twoX + 2) < ∑ k ∈ S, u k :=
          Finset.sum_lt_sum hall_ge ⟨d, hd, hud⟩
        rw [Finset.sum_const, smul_eq_mul] at hgt_sum; omega
      -- Subcase B: `mHalf > 0` while `n_half = 0` -> 1-unit move yields `n_half' ≤ 1 ≤ mHalf`.
      by_cases hm_pos : 0 < mHalf
      · rcases hex_out with ⟨e, he, hue⟩ | ⟨d, hd, hud⟩
        · obtain ⟨d, hd, hud⟩ := hex_d_of_low e he hue
          have hed : e ≠ d := by intro h; subst h; omega
          have hcu := card_update2 e d he hd hed (u e + 1) (u d - 1)
          obtain ⟨hsq1, hpr1⟩ := nat_move1_sq_prod (a := u e) (b := u d) (by omega)
          exact step2 e d he hd hed (u e + 1) (u d - 1) (by omega) hsq1 hpr1.le
            (by split_ifs at hcu <;> omega)
        · obtain ⟨e, he, hue⟩ := hex_e_of_high d hd hud
          have hed : e ≠ d := by intro h; subst h; omega
          have hcu := card_update2 e d he hd hed (u e + 1) (u d - 1)
          obtain ⟨hsq1, hpr1⟩ := nat_move1_sq_prod (a := u e) (b := u d) (by omega)
          exact step2 e d he hd hed (u e + 1) (u d - 1) (by omega) hsq1 hpr1.le
            (by split_ifs at hcu <;> omega)
      -- Now `n_half = 0` and `mHalf = 0`.
      have hm0 : mHalf = 0 := by omega
      -- Subcase C: extreme entry `u e ≤ twoX - 2` or `u d ≥ twoX + 4` -> 1-unit or 2-unit move.
      by_cases hlow2 : ∃ e ∈ S, u e + 2 ≤ twoX
      · obtain ⟨e, he, hue⟩ := hlow2
        obtain ⟨d, hd, hud⟩ := hex_d_of_low e he (by omega)
        have hed : e ≠ d := by intro h; subst h; omega
        by_cases hd3 : twoX + 3 ≤ u d
        · have hcu := card_update2 e d he hd hed (u e + 1) (u d - 1)
          obtain ⟨hsq1, hpr1⟩ := nat_move1_sq_prod (a := u e) (b := u d) (by omega)
          exact step2 e d he hd hed (u e + 1) (u d - 1) (by omega) hsq1 hpr1.le
            (by split_ifs at hcu <;> omega)
        · have hcu := card_update2 e d he hd hed (u e + 2) (u d - 2)
          obtain ⟨hsq2, hpr2⟩ := nat_move2_sq_prod (a := u e) (b := u d) (by omega)
          exact step2 e d he hd hed (u e + 2) (u d - 2) (by omega) hsq2 hpr2.le
            (by split_ifs at hcu <;> omega)
      by_cases hhigh2 : ∃ d ∈ S, twoX + 4 ≤ u d
      · obtain ⟨d, hd, hud⟩ := hhigh2
        obtain ⟨e, he, hue⟩ := hex_e_of_high d hd (by omega)
        have hed : e ≠ d := by intro h; subst h; omega
        by_cases he1 : u e + 1 ≤ twoX
        · have hcu := card_update2 e d he hd hed (u e + 1) (u d - 1)
          obtain ⟨hsq1, hpr1⟩ := nat_move1_sq_prod (a := u e) (b := u d) (by omega)
          exact step2 e d he hd hed (u e + 1) (u d - 1) (by omega) hsq1 hpr1.le
            (by split_ifs at hcu <;> omega)
        · have hcu := card_update2 e d he hd hed (u e + 2) (u d - 2)
          obtain ⟨hsq2, hpr2⟩ := nat_move2_sq_prod (a := u e) (b := u d) (by omega)
          exact step2 e d he hd hed (u e + 2) (u d - 2) (by omega) hsq2 hpr2.le
            (by split_ifs at hcu <;> omega)
      push Not at hlow2 hhigh2
      -- Subcase D: both `twoX - 1` and `twoX + 3` appear.
      by_cases hboth : (∃ e ∈ S, u e = twoX - 1) ∧ (∃ d ∈ S, u d = twoX + 3)
      · obtain ⟨⟨e, he, hue⟩, ⟨d, hd, hud⟩⟩ := hboth
        have hed : e ≠ d := by intro h; subst h; omega
        have hcu := card_update2 e d he hd hed (u e + 1) (u d - 1)
        obtain ⟨hsq1, hpr1⟩ := nat_move1_sq_prod (a := u e) (b := u d) (by omega)
        exact step2 e d he hd hed (u e + 1) (u d - 1) (by omega) hsq1 hpr1.le
          (by split_ifs at hcu <;> omega)
      -- Parity of `∑ f`: since `mHalf = 0`, `∑ f ≡ S.card * twoX (mod 2)`.
      have hf_parity : (∑ k ∈ S, f k) % 2 = (S.card * twoX) % 2 := by
        obtain ⟨hcf, hsf, _⟩ := three_val_decomp S twoX f hf
        have h1 : (S.filter fun i => f i = twoX).card * twoX +
            (S.filter fun i => f i = twoX + 1).card * (twoX + 1) +
            (S.filter fun i => f i = twoX + 2).card * (twoX + 2) =
            S.card * twoX + ((S.filter fun i => f i = twoX + 1).card +
              2 * (S.filter fun i => f i = twoX + 2).card) := by
          rw [← hcf]; ring
        have hm0' : (S.filter fun i => f i = twoX + 1).card = 0 := hm0
        omega
      -- Helper for 3-element updates preserving `n_half = 0`.
      have step3 (i₁ i₂ j : α) (hi₁ : i₁ ∈ S) (hi₂ : i₂ ∈ S) (hj : j ∈ S)
          (h12 : i₁ ≠ i₂) (h1j : i₁ ≠ j) (h2j : i₂ ≠ j) (c : ℕ) (hc : c ≠ twoX + 1)
          (hadd : 3 * c = u i₁ + u i₂ + u j)
          (hsq_c : 3 * c ^ 2 < u i₁ ^ 2 + u i₂ ^ 2 + u j ^ 2)
          (hprod_c : u i₁ * u i₂ * u j ≤ c * c * c) : False := by
        obtain ⟨hsu, hsq', hpr', hpr⟩ := update3_formulas S u hi₁ hi₂ hj h12 h1j h2j c c c
        have hprod_le : ∏ k ∈ S, u k ≤
            ∏ k ∈ S, Function.update (Function.update (Function.update u i₁ c) i₂ c) j c k := by
          rw [hpr, hpr']; exact Nat.mul_le_mul_right _ hprod_c
        have hn'0 : (S.filter fun k =>
            Function.update (Function.update (Function.update u i₁ c) i₂ c) j c k =
              twoX + 1).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro k hk heq
          by_cases hkj : k = j
          · subst hkj; rw [Function.update_self] at heq; exact hc heq
          · by_cases hk2 : k = i₂
            · subst hk2; rw [Function.update_of_ne h2j, Function.update_self] at heq; exact hc heq
            · by_cases hk1 : k = i₁
              · subst hk1
                rw [Function.update_of_ne h1j, Function.update_of_ne h12,
                  Function.update_self] at heq
                exact hc heq
              · rw [Function.update_of_ne hkj, Function.update_of_ne hk2,
                  Function.update_of_ne hk1] at heq
                exact hu_ne_half k hk heq
        exact ih (Function.update (Function.update (Function.update u i₁ c) i₂ c) j c)
          (by omega) (by omega) (by omega) (by omega)
      -- Final split: either `twoX - 1` appears (triple `(twoX - 1, twoX - 1, twoX + 2) ↦ twoX`)
      -- or `twoX + 3` appears (triple `(twoX + 3, twoX + 3, twoX) ↦ twoX + 2`).
      rcases hex_out with ⟨e₀, he₀, hue₀⟩ | ⟨d₀, hd₀, hud₀⟩
      · have he₀_eq : u e₀ = twoX - 1 := by have := hlow2 e₀ he₀; omega
        have hno3 (k : α) (hk : k ∈ S) : u k ≠ twoX + 3 :=
          fun h => hboth ⟨⟨e₀, he₀, he₀_eq⟩, ⟨k, hk, h⟩⟩
        let Um1 := S.filter fun k => u k = twoX - 1
        let U0 := S.filter fun k => u k = twoX
        let U2 := S.filter fun k => u k = twoX + 2
        have hd10 : Disjoint Um1 U0 := Finset.disjoint_left.2 fun k h1 h2 => by
          have := (Finset.mem_filter.1 h1).2; have := (Finset.mem_filter.1 h2).2; omega
        have hd12 : Disjoint Um1 U2 := Finset.disjoint_left.2 fun k h1 h2 => by
          have := (Finset.mem_filter.1 h1).2; have := (Finset.mem_filter.1 h2).2; omega
        have hd02 : Disjoint U0 U2 := Finset.disjoint_left.2 fun k h1 h2 => by
          have := (Finset.mem_filter.1 h1).2; have := (Finset.mem_filter.1 h2).2; omega
        have hd10_2 : Disjoint (Um1 ∪ U0) U2 := Finset.disjoint_union_left.2 ⟨hd12, hd02⟩
        have hunion : Um1 ∪ U0 ∪ U2 = S := by
          ext k; simp only [Um1, U0, U2, Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro ((⟨hk, _⟩ | ⟨hk, _⟩) | ⟨hk, _⟩) <;> exact hk
          · intro hk
            have hlo := hlow2 k hk; have hhi := hhigh2 k hk
            have hne1 := hu_ne_half k hk; have hne3 := hno3 k hk
            by_cases hm : u k = twoX - 1
            · exact Or.inl (Or.inl ⟨hk, hm⟩)
            · by_cases h0 : u k = twoX
              · exact Or.inl (Or.inr ⟨hk, h0⟩)
              · exact Or.inr ⟨hk, by omega⟩
        have hcard : Um1.card + U0.card + U2.card = S.card := by
          rw [← Finset.card_union_of_disjoint hd10, ← Finset.card_union_of_disjoint hd10_2, hunion]
        have hs1 : ∑ k ∈ Um1, u k = Um1.card * (twoX - 1) := by
          rw [Finset.sum_congr rfl (fun k hk => (Finset.mem_filter.1 hk).2), Finset.sum_const,
            smul_eq_mul]
        have hs0 : ∑ k ∈ U0, u k = U0.card * twoX := by
          rw [Finset.sum_congr rfl (fun k hk => (Finset.mem_filter.1 hk).2), Finset.sum_const,
            smul_eq_mul]
        have hs2 : ∑ k ∈ U2, u k = U2.card * (twoX + 2) := by
          rw [Finset.sum_congr rfl (fun k hk => (Finset.mem_filter.1 hk).2), Finset.sum_const,
            smul_eq_mul]
        have hsumU : ∑ k ∈ S, u k =
            Um1.card * (twoX - 1) + U0.card * twoX + U2.card * (twoX + 2) := by
          rw [← hunion, Finset.sum_union hd10_2, Finset.sum_union hd10, hs1, hs0, hs2]
        have hrel_u : ∑ k ∈ S, u k + Um1.card = S.card * twoX + 2 * U2.card := by
          rw [hsumU, ← hcard]
          have h1 : Um1.card * (twoX - 1) + Um1.card = Um1.card * twoX := by
            have : (twoX - 1) + 1 = twoX := by omega
            calc Um1.card * (twoX - 1) + Um1.card = Um1.card * ((twoX - 1) + 1) := by ring
              _ = Um1.card * twoX := by rw [this]
          linarith
        have hUm1_pos : 0 < Um1.card := Finset.card_pos.2 ⟨e₀, Finset.mem_filter.2 ⟨he₀, he₀_eq⟩⟩
        have hUm1_gt1 : 1 < Um1.card := by omega
        have hU2_pos : 0 < U2.card := by omega
        obtain ⟨i₁, hi₁, i₂, hi₂, h12⟩ := Finset.one_lt_card.1 hUm1_gt1
        obtain ⟨j, hj⟩ := Finset.card_pos.1 hU2_pos
        have hi₁S := (Finset.mem_filter.1 hi₁).1; have hui₁ := (Finset.mem_filter.1 hi₁).2
        have hi₂S := (Finset.mem_filter.1 hi₂).1; have hui₂ := (Finset.mem_filter.1 hi₂).2
        have hjS := (Finset.mem_filter.1 hj).1; have huj := (Finset.mem_filter.1 hj).2
        have h1j : i₁ ≠ j := by intro h; subst h; omega
        have h2j : i₂ ≠ j := by intro h; subst h; omega
        obtain ⟨hsq3, hpr3⟩ := nat_triple_lo_sq_prod (t := twoX) (by omega)
        exact step3 i₁ i₂ j hi₁S hi₂S hjS h12 h1j h2j twoX (by omega) (by omega)
          (by rw [hui₁, hui₂, huj]; exact hsq3) (by rw [hui₁, hui₂, huj]; exact hpr3.le)
      · have hd₀_eq : u d₀ = twoX + 3 := by have := hhigh2 d₀ hd₀; omega
        have hnom1 (k : α) (hk : k ∈ S) : u k ≠ twoX - 1 :=
          fun h => hboth ⟨⟨k, hk, h⟩, ⟨d₀, hd₀, hd₀_eq⟩⟩
        let U0 := S.filter fun k => u k = twoX
        let U2 := S.filter fun k => u k = twoX + 2
        let U3 := S.filter fun k => u k = twoX + 3
        have hd02 : Disjoint U0 U2 := Finset.disjoint_left.2 fun k h1 h2 => by
          have := (Finset.mem_filter.1 h1).2; have := (Finset.mem_filter.1 h2).2; omega
        have hd03 : Disjoint U0 U3 := Finset.disjoint_left.2 fun k h1 h2 => by
          have := (Finset.mem_filter.1 h1).2; have := (Finset.mem_filter.1 h2).2; omega
        have hd23 : Disjoint U2 U3 := Finset.disjoint_left.2 fun k h1 h2 => by
          have := (Finset.mem_filter.1 h1).2; have := (Finset.mem_filter.1 h2).2; omega
        have hd02_3 : Disjoint (U0 ∪ U2) U3 := Finset.disjoint_union_left.2 ⟨hd03, hd23⟩
        have hunion : U0 ∪ U2 ∪ U3 = S := by
          ext k; simp only [U0, U2, U3, Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro ((⟨hk, _⟩ | ⟨hk, _⟩) | ⟨hk, _⟩) <;> exact hk
          · intro hk
            have hlo := hlow2 k hk; have hhi := hhigh2 k hk
            have hne1 := hu_ne_half k hk; have hnem1 := hnom1 k hk
            by_cases h0 : u k = twoX
            · exact Or.inl (Or.inl ⟨hk, h0⟩)
            · by_cases h2 : u k = twoX + 2
              · exact Or.inl (Or.inr ⟨hk, h2⟩)
              · exact Or.inr ⟨hk, by omega⟩
        have hcard : U0.card + U2.card + U3.card = S.card := by
          rw [← Finset.card_union_of_disjoint hd02, ← Finset.card_union_of_disjoint hd02_3, hunion]
        have hs0 : ∑ k ∈ U0, u k = U0.card * twoX := by
          rw [Finset.sum_congr rfl (fun k hk => (Finset.mem_filter.1 hk).2), Finset.sum_const,
            smul_eq_mul]
        have hs2 : ∑ k ∈ U2, u k = U2.card * (twoX + 2) := by
          rw [Finset.sum_congr rfl (fun k hk => (Finset.mem_filter.1 hk).2), Finset.sum_const,
            smul_eq_mul]
        have hs3 : ∑ k ∈ U3, u k = U3.card * (twoX + 3) := by
          rw [Finset.sum_congr rfl (fun k hk => (Finset.mem_filter.1 hk).2), Finset.sum_const,
            smul_eq_mul]
        have hsumU : ∑ k ∈ S, u k =
            U0.card * twoX + U2.card * (twoX + 2) + U3.card * (twoX + 3) := by
          rw [← hunion, Finset.sum_union hd02_3, Finset.sum_union hd02, hs0, hs2, hs3]
        have hrel1 : ∑ k ∈ S, u k = S.card * twoX + 2 * U2.card + 3 * U3.card := by
          rw [hsumU, ← hcard]; ring
        have hrel2 : ∑ k ∈ S, u k + 2 * U0.card = S.card * (twoX + 2) + U3.card := by
          rw [hsumU, ← hcard]; ring
        have hU3_pos : 0 < U3.card := Finset.card_pos.2 ⟨d₀, Finset.mem_filter.2 ⟨hd₀, hd₀_eq⟩⟩
        have hU3_gt1 : 1 < U3.card := by omega
        have hU0_pos : 0 < U0.card := by omega
        obtain ⟨i₁, hi₁, i₂, hi₂, h12⟩ := Finset.one_lt_card.1 hU3_gt1
        obtain ⟨j, hj⟩ := Finset.card_pos.1 hU0_pos
        have hi₁S := (Finset.mem_filter.1 hi₁).1; have hui₁ := (Finset.mem_filter.1 hi₁).2
        have hi₂S := (Finset.mem_filter.1 hi₂).1; have hui₂ := (Finset.mem_filter.1 hi₂).2
        have hjS := (Finset.mem_filter.1 hj).1; have huj := (Finset.mem_filter.1 hj).2
        have h1j : i₁ ≠ j := by intro h; subst h; omega
        have h2j : i₂ ≠ j := by intro h; subst h; omega
        obtain ⟨hsq3, hpr3⟩ := nat_triple_hi_sq_prod twoX
        exact step3 i₁ i₂ j hi₁S hi₂S hjS h12 h1j h2j (twoX + 2) (by omega) (by omega)
          (by rw [hui₁, hui₂, huj]; exact hsq3) (by rw [hui₁, hui₂, huj]; exact hpr3.le)
  exact hind (∑ i ∈ S, g i ^ 2) g le_rfl hsum hle' hlt

/-- Part 2 of abstract **Lemma `less-more` (`main.tex:805`)**: strictly fewer `twoX + 2` entries,
proved directly from Discrete Schur-Concavity (`prod_le_of_balanced_nat`). -/
private theorem less_more_topCount (S : Finset α) (twoX : ℕ) (f g : α → ℕ)
    (hf : ∀ i ∈ S, twoX ≤ f i ∧ f i ≤ twoX + 2)
    (hsum : ∑ i ∈ S, f i = ∑ i ∈ S, g i)
    (hlt : ∏ i ∈ S, f i < ∏ i ∈ S, g i) :
    (S.filter fun i => g i = twoX + 2).card < (S.filter fun i => f i = twoX + 2).card := by
  classical
  set mTop := (S.filter fun i => f i = twoX + 2).card
  by_contra hge
  have hle : mTop ≤ (S.filter fun i => g i = twoX + 2).card := not_lt.1 hge
  let F2 := S.filter fun i => f i = twoX + 2
  let G2 := S.filter fun i => g i = twoX + 2
  obtain ⟨T, hTG2, hTcard⟩ := Finset.exists_subset_card_eq hle
  have hTS : T ⊆ S := Finset.Subset.trans hTG2 (Finset.filter_subset _ _)
  have hF2S : F2 ⊆ S := Finset.filter_subset _ _
  let Sf := S \ F2
  let Sg := S \ T
  have hcard_eq : Sf.card = Sg.card := by
    have h1 : Sf.card + F2.card = S.card := Finset.card_sdiff_add_card_eq_card hF2S
    have h2 : Sg.card + T.card = S.card := Finset.card_sdiff_add_card_eq_card hTS
    have h3 : T.card = F2.card := hTcard
    omega
  have hsum_F2 : ∑ i ∈ F2, f i = mTop * (twoX + 2) := by
    rw [Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.1 hi).2),
      Finset.sum_const, smul_eq_mul]
  have hsum_T : ∑ i ∈ T, g i = mTop * (twoX + 2) := by
    rw [Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.1 (hTG2 hi)).2),
      Finset.sum_const, smul_eq_mul, hTcard]
  have hsum_rem : ∑ i ∈ Sf, f i = ∑ i ∈ Sg, g i := by
    have h1 : ∑ i ∈ Sf, f i + ∑ i ∈ F2, f i = ∑ i ∈ S, f i := Finset.sum_sdiff hF2S
    have h2 : ∑ i ∈ Sg, g i + ∑ i ∈ T, g i = ∑ i ∈ S, g i := Finset.sum_sdiff hTS
    omega
  let e : Sf ≃ Sg := Fintype.equivOfCardEq (by simp [hcard_eq])
  let fSub : Sf → ℕ := fun x => f x.1
  let gSub : Sf → ℕ := fun x => g (e x).1
  have hsum_sub : ∑ x ∈ (Finset.univ : Finset Sf), fSub x =
      ∑ x ∈ (Finset.univ : Finset Sf), gSub x := by
    have hf' : ∑ x ∈ (Finset.univ : Finset Sf), fSub x = ∑ i ∈ Sf, f i := by
      simpa [fSub] using (Finset.sum_coe_sort Sf f)
    have hg' : ∑ x ∈ (Finset.univ : Finset Sf), gSub x = ∑ i ∈ Sg, g i := by
      calc ∑ x ∈ (Finset.univ : Finset Sf), g (e x).1
          = ∑ y ∈ (Finset.univ : Finset Sg), g y.1 :=
            Fintype.sum_equiv e (fun x => g (e x).1) (fun y => g y.1) (fun _ => rfl)
        _ = ∑ i ∈ Sg, g i := Finset.sum_coe_sort Sg g
    rw [hf', hg', hsum_rem]
  have hf_bal : ∀ x ∈ (Finset.univ : Finset Sf), ∀ y ∈ (Finset.univ : Finset Sf),
      fSub x ≤ fSub y + 1 := by
    intro x _ y _
    have hxS : x.1 ∈ S := (Finset.mem_sdiff.1 x.2).1
    have hxNot : x.1 ∉ F2 := (Finset.mem_sdiff.1 x.2).2
    have hyS : y.1 ∈ S := (Finset.mem_sdiff.1 y.2).1
    have hxne : f x.1 ≠ twoX + 2 := fun h => hxNot (Finset.mem_filter.2 ⟨hxS, h⟩)
    have ⟨_, hxhi⟩ := hf x.1 hxS
    have ⟨hylo, _⟩ := hf y.1 hyS
    dsimp only [fSub]; omega
  have hprod_sub : ∏ x ∈ (Finset.univ : Finset Sf), gSub x ≤
      ∏ x ∈ (Finset.univ : Finset Sf), fSub x :=
    prod_le_of_balanced_nat Finset.univ fSub gSub hsum_sub hf_bal
  have hprod_rem : ∏ i ∈ Sg, g i ≤ ∏ i ∈ Sf, f i := by
    have hf' : ∏ x ∈ (Finset.univ : Finset Sf), fSub x = ∏ i ∈ Sf, f i := by
      simpa [fSub] using (Finset.prod_coe_sort Sf f)
    have hg' : ∏ x ∈ (Finset.univ : Finset Sf), gSub x = ∏ i ∈ Sg, g i := by
      calc ∏ x ∈ (Finset.univ : Finset Sf), g (e x).1
          = ∏ y ∈ (Finset.univ : Finset Sg), g y.1 :=
            Fintype.prod_equiv e (fun x => g (e x).1) (fun y => g y.1) (fun _ => rfl)
        _ = ∏ i ∈ Sg, g i := Finset.prod_coe_sort Sg g
    rwa [hf', hg'] at hprod_sub
  have hprod_F2 : ∏ i ∈ F2, f i = (twoX + 2) ^ mTop := by
    rw [Finset.prod_congr rfl (fun i hi => (Finset.mem_filter.1 hi).2), Finset.prod_const]
  have hprod_T : ∏ i ∈ T, g i = (twoX + 2) ^ mTop := by
    rw [Finset.prod_congr rfl (fun i hi => (Finset.mem_filter.1 (hTG2 hi)).2),
      Finset.prod_const, hTcard]
  have hprod_f : ∏ i ∈ S, f i = (∏ i ∈ Sf, f i) * (twoX + 2) ^ mTop := by
    rw [← hprod_F2, Finset.prod_sdiff hF2S]
  have hprod_g : ∏ i ∈ S, g i = (∏ i ∈ Sg, g i) * (twoX + 2) ^ mTop := by
    rw [← hprod_T, Finset.prod_sdiff hTS]
  have hge_prod : ∏ i ∈ S, g i ≤ ∏ i ∈ S, f i := by
    rw [hprod_g, hprod_f]; exact Nat.mul_le_mul_right _ hprod_rem
  omega

/-- Abstract multiset core of **Lemma `less-more` (`main.tex:805`)**: if `f` takes values in
`{twoX, twoX + 1, twoX + 2}` (`twoX > 0`), `g` has the same sum on `S`, and `∏ f < ∏ g`, then
`g` has strictly more `twoX + 1` entries and strictly fewer `twoX + 2` entries than `f`. -/
theorem less_more_abstract (S : Finset α) {twoX : ℕ} (htwoX : 0 < twoX) (f g : α → ℕ)
    (hf : ∀ i ∈ S, twoX ≤ f i ∧ f i ≤ twoX + 2)
    (hsum : ∑ i ∈ S, f i = ∑ i ∈ S, g i)
    (hlt : ∏ i ∈ S, f i < ∏ i ∈ S, g i) :
    (S.filter fun i => f i = twoX + 1).card < (S.filter fun i => g i = twoX + 1).card ∧
    (S.filter fun i => g i = twoX + 2).card < (S.filter fun i => f i = twoX + 2).card :=
  ⟨less_more_halfCount S htwoX f g hf hsum hlt, less_more_topCount S twoX f g hf hsum hlt⟩

end MultisetUtilities

/-! ### 3. Paper-level Equation `(1)`, Lemma `less-more`, and Lemma `max number of heavy` -/

section HalfIntMultisetBounds

variable {n m : ℕ} {I : HalfIntInstance n m}

/-- Count of small agents `i ∈ N_s` whose bundle in `X` has doubled value `v`. -/
def HalfIntInstance.valCount (I : HalfIntInstance n m) (B : BundleAllocation n m) (hn : 0 < n)
    (X : BundleAllocation n m) (v : ℕ) : ℕ :=
  ((I.smallAgents B hn).filter fun i => I.doubledVal X i = v).card

/-- Count of small agents `i ∈ N_s` whose bundle in `X` has value `x + 1`
(doubled value `minDoubledVal B hn + 2`). -/
def HalfIntInstance.topCount (I : HalfIntInstance n m) (B : BundleAllocation n m) (hn : 0 < n)
    (X : BundleAllocation n m) : ℕ :=
  I.valCount B hn X (I.minDoubledVal B hn + 2)

/-- Small agents whose bundle in `X` has doubled value `v`. -/
def HalfIntInstance.smallValSet (I : HalfIntInstance n m) (B : BundleAllocation n m) (hn : 0 < n)
    (X : BundleAllocation n m) (v : ℕ) : Finset (Fin n) :=
  (I.smallAgents B hn).filter fun i => I.doubledVal X i = v

@[simp]
theorem HalfIntInstance.mem_smallValSet {B X : BundleAllocation n m} {hn : 0 < n} {v : ℕ}
    {i : Fin n} :
    i ∈ I.smallValSet B hn X v ↔ i ∈ I.smallAgents B hn ∧ I.doubledVal X i = v := by
  simp [HalfIntInstance.smallValSet]

@[simp]
theorem HalfIntInstance.card_smallValSet {B X : BundleAllocation n m} {hn : 0 < n} {v : ℕ} :
    (I.smallValSet B hn X v).card = I.valCount B hn X v := by
  simp [HalfIntInstance.smallValSet, HalfIntInstance.valCount]

theorem HalfIntInstance.halfCount_eq_valCount {B X : BundleAllocation n m} {hn : 0 < n} :
    I.halfCount B hn X = I.valCount B hn X (I.minDoubledVal B hn + 1) := by
  simp [HalfIntInstance.halfCount_eq_card, HalfIntInstance.valCount]

/-- Unfolding lemma for `topCount` as the cardinality of small agents at value `x + 1`. -/
theorem HalfIntInstance.topCount_eq_card {B X : BundleAllocation n m} {hn : 0 < n} :
    I.topCount B hn X =
      ((I.smallAgents B hn).filter fun i => I.doubledVal X i = I.minDoubledVal B hn + 2).card := by
  simp [HalfIntInstance.topCount, HalfIntInstance.valCount]

/-- Total doubled value of bundles on `N_s` is invariant across allocations agreeing on
`largeAgents` (in particular, `A` and `O`). -/
theorem sum_doubledVal_smallAgents_eq {B A O : BundleAllocation n m} {hn : 0 < n}
    (hA : I.IsHeavyRespecting A) (hO : I.IsHeavyRespecting O)
    (hlarge : ∀ i ∈ I.largeAgents B hn, A.bundle i = O.bundle i) :
    ∑ i ∈ I.smallAgents B hn, I.doubledVal A i = ∑ i ∈ I.smallAgents B hn, I.doubledVal O i := by
  have htotA := I.sum_doubledVal hA.1
  have htotO := I.sum_doubledVal hO.1
  have hpart (X : BundleAllocation n m) :
      ∑ i ∈ I.smallAgents B hn, I.doubledVal X i + ∑ i ∈ I.largeAgents B hn, I.doubledVal X i =
      ∑ i : Fin n, I.doubledVal X i := by
    rw [← Finset.sum_union (I.disjoint_smallAgents_largeAgents B hn),
      I.smallAgents_union_largeAgents B hn]
  have hL : ∑ i ∈ I.largeAgents B hn, I.doubledVal A i =
      ∑ i ∈ I.largeAgents B hn, I.doubledVal O i :=
    Finset.sum_congr rfl fun i hi => by
      simp only [HalfIntInstance.doubledVal_eq_mul_add, HalfIntInstance.hdeg_eq_card,
        HalfIntInstance.ldeg_eq_card,
        hlarge i hi]
  have := hpart A; have := hpart O; omega

/-- **Equation `(1)` (`main.tex:766`)** for Phase 2 candidates: among small-bundle candidates `A₁`,
`A₂` for `(B, hn)` (with `minDoubledVal B hn > 0`), `A₁` has at most the Nash Social Welfare of
`A₂` iff `A₁` has at most as many bundles of value `x + 1/2` in `N_s` as `A₂`. -/
theorem nsw_le_iff_halfCount_le {B A₁ A₂ : BundleAllocation n m} {hn : 0 < n}
    (htwoX : 0 < I.minDoubledVal B hn)
    (hA₁ : I.IsSmallBundleCandidate B hn A₁) (hA₂ : I.IsSmallBundleCandidate B hn A₂) :
    I.nsw A₁ ≤ I.nsw A₂ ↔ I.halfCount B hn A₁ ≤ I.halfCount B hn A₂ := by
  rw [I.nsw_le_nsw_iff_doubledProd_le hn hA₁.1 hA₂.1]
  have hlarge (i : Fin n) (hi : i ∈ I.largeAgents B hn) : A₁.bundle i = A₂.bundle i :=
    (hA₁.2.1 i hi).trans (hA₂.2.1 i hi).symm
  have hsum := sum_doubledVal_smallAgents_eq hA₁.1 hA₂.1 hlarge
  have hprod_split (X : BundleAllocation n m) :
      I.doubledProd X = (∏ i ∈ I.smallAgents B hn, I.doubledVal X i) *
        (∏ i ∈ I.largeAgents B hn, I.doubledVal X i) := by
    simp only [HalfIntInstance.doubledProd_eq_prod]
    rw [← Finset.prod_union (I.disjoint_smallAgents_largeAgents B hn),
      I.smallAgents_union_largeAgents B hn]
  have hprodL_eq : ∏ i ∈ I.largeAgents B hn, I.doubledVal A₁ i =
      ∏ i ∈ I.largeAgents B hn, I.doubledVal A₂ i :=
    Finset.prod_congr rfl fun i hi => by
      simp only [HalfIntInstance.doubledVal_eq_mul_add, HalfIntInstance.hdeg_eq_card,
        HalfIntInstance.ldeg_eq_card,
        hlarge i hi]
  have hprodL_pos : 0 < ∏ i ∈ I.largeAgents B hn, I.doubledVal A₁ i :=
    Finset.prod_pos fun i hi => by
      have hdv : I.doubledVal A₁ i = I.doubledVal B i := by
        simp only [HalfIntInstance.doubledVal_eq_mul_add, HalfIntInstance.hdeg_eq_card,
          HalfIntInstance.ldeg_eq_card,
          hA₁.2.1 i hi]
      have hgt := I.mem_largeAgents.1 hi
      omega
  rw [hprod_split A₁, hprod_split A₂, ← hprodL_eq,
    Nat.mul_le_mul_right_iff hprodL_pos]
  exact doubledProd_le_iff_halfCount_le (I.smallAgents B hn) htwoX
    (I.doubledVal A₁) (I.doubledVal A₂) hA₁.2.2 hA₂.2.2 hsum

/-- **Lemma `less-more` (`main.tex:805`)**: if the Phase 2 output `A` is suboptimal (with
`minDoubledVal B hn > 0`), then for any closest optimal allocation `O`, the small-agent bundles
of `O` contain strictly more bundles of value `x + 1/2` than `A` and strictly fewer bundles of
value `x + 1` than `A`. -/
theorem lemma_less_more {H : HeavyAlloc I} {B A O : BundleAllocation n m} {hn : 0 < n}
    (hA : I.IsPhase2Output H B hn A) (hO : I.IsClosestOptimal A O)
    (htwoX : 0 < I.minDoubledVal B hn) (hsubopt : ¬ I.IsNSWOptimal A) :
    I.halfCount B hn A < I.halfCount B hn O ∧ I.topCount B hn O < I.topCount B hn A := by
  have ⟨_, _, hAcand, _, _⟩ := hA
  have hlt_prod : I.doubledProd A < I.doubledProd O := by
    have hle_nsw : I.nsw A ≤ I.nsw O := hO.1.2 A hAcand.1
    have hle_p : I.doubledProd A ≤ I.doubledProd O :=
      (I.nsw_le_nsw_iff_doubledProd_le hn hAcand.1 hO.1.1).1 hle_nsw
    by_contra hge
    have heq_p : I.doubledProd A = I.doubledProd O := by omega
    apply hsubopt
    refine ⟨hAcand.1, fun X hX => ?_⟩
    exact le_trans (hO.1.2 X hX)
      ((I.nsw_le_nsw_iff_doubledProd_le hn hO.1.1 hAcand.1).2 heq_p.ge)
  have hlarge := (lemma_agree_on_large hA hO htwoX).2
  have hsum := sum_doubledVal_smallAgents_eq hAcand.1 hO.1.1 hlarge
  have hprod_split (X : BundleAllocation n m) :
      I.doubledProd X = (∏ i ∈ I.smallAgents B hn, I.doubledVal X i) *
        (∏ i ∈ I.largeAgents B hn, I.doubledVal X i) := by
    simp only [HalfIntInstance.doubledProd_eq_prod]
    rw [← Finset.prod_union (I.disjoint_smallAgents_largeAgents B hn),
      I.smallAgents_union_largeAgents B hn]
  have hprodL_eq : ∏ i ∈ I.largeAgents B hn, I.doubledVal A i =
      ∏ i ∈ I.largeAgents B hn, I.doubledVal O i :=
    Finset.prod_congr rfl fun i hi => by
      simp only [HalfIntInstance.doubledVal_eq_mul_add, HalfIntInstance.hdeg_eq_card,
        HalfIntInstance.ldeg_eq_card,
        hlarge i hi]
  have hlt_small : ∏ i ∈ I.smallAgents B hn, I.doubledVal A i <
      ∏ i ∈ I.smallAgents B hn, I.doubledVal O i := by
    rw [hprod_split A, hprod_split O, hprodL_eq] at hlt_prod
    exact Nat.lt_of_mul_lt_mul_right hlt_prod
  exact less_more_abstract (I.smallAgents B hn) htwoX (I.doubledVal A) (I.doubledVal O)
    hAcand.2.2 hsum hlt_small

/-! ### 4. Heavy-good capacities and Lemma `max number of heavy` (`main.tex:827–833`) -/

/-- A doubled value `twoW` is achievable if there exist nonnegative integers `r, ℓ` with
`twoW = (2s) r + 2 ℓ`, i.e., `twoW / 2 - s r ∈ ℕ₀`. -/
def HalfIntInstance.IsAchievableDoubled (I : HalfIntInstance n m) (twoW : ℕ) : Prop :=
  ∃ r : ℕ, I.heavyDoubled * r ≤ twoW ∧ (twoW - I.heavyDoubled * r) % 2 = 0

/-- Closed-form maximum number of heavy goods `r_d = max { r ∈ ℕ₀ | w - s r ∈ ℕ₀ }` that a bundle
of doubled value `twoW` can contain. -/
def HalfIntInstance.maxHeavy (I : HalfIntInstance n m) (twoW : ℕ) : ℕ :=
  let d := twoW / I.heavyDoubled
  if d % 2 = twoW % 2 then d else d - 1

theorem HalfIntInstance.isAchievableDoubled_iff (twoW : ℕ) :
    I.IsAchievableDoubled twoW ↔ twoW % 2 = 0 ∨ I.heavyDoubled ≤ twoW := by
  have hodd : I.heavyDoubled % 2 = 1 := I.heavyDoubled_mod_two
  constructor
  · rintro ⟨r, hle, heven⟩
    by_cases hr0 : r = 0
    · subst hr0; simp only [mul_zero, Nat.sub_zero] at heven; exact Or.inl heven
    · have h1 : I.heavyDoubled * 1 ≤ I.heavyDoubled * r := Nat.mul_le_mul_left _ (by omega)
      exact Or.inr (by omega)
  · rintro (heven | hge)
    · exact ⟨0, by simp, by simpa⟩
    · by_cases hp : twoW % 2 = 0
      · exact ⟨0, by simp, by simpa⟩
      · refine ⟨1, by omega, ?_⟩
        rw [mul_one]; omega

theorem HalfIntInstance.isAchievableDoubled_of_doubledVal (X : BundleAllocation n m) (i : Fin n) :
    I.IsAchievableDoubled (I.doubledVal X i) :=
  ⟨I.hdeg X i, by simp only [HalfIntInstance.doubledVal_eq_mul_add]; omega,
    by simp only [HalfIntInstance.doubledVal_eq_mul_add]; omega⟩

/-- Exact specification of `I.maxHeavy twoW` whenever `twoW` is achievable. -/
theorem HalfIntInstance.maxHeavy_spec {twoW : ℕ} (hach : I.IsAchievableDoubled twoW) :
    I.heavyDoubled * I.maxHeavy twoW ≤ twoW ∧
    (twoW - I.heavyDoubled * I.maxHeavy twoW) % 2 = 0 ∧
    I.maxHeavy twoW % 2 = twoW % 2 ∧
    (∀ r : ℕ, I.heavyDoubled * r ≤ twoW → (twoW - I.heavyDoubled * r) % 2 = 0 →
      r ≤ I.maxHeavy twoW) := by
  have hhd_pos : 0 < I.heavyDoubled := by have := I.three_le_heavyDoubled; omega
  have hodd : I.heavyDoubled % 2 = 1 := I.heavyDoubled_mod_two
  set d := twoW / I.heavyDoubled
  have hdmul : I.heavyDoubled * d ≤ twoW := Nat.mul_div_le twoW I.heavyDoubled
  have hparity (r : ℕ) (hle : I.heavyDoubled * r ≤ twoW) :
      (twoW - I.heavyDoubled * r) % 2 = 0 ↔ r % 2 = twoW % 2 := by
    have hmul_mod : (I.heavyDoubled * r) % 2 = r % 2 := by
      rw [Nat.mul_mod, hodd, one_mul, Nat.mod_mod]
    omega
  have hd_pos_if_ne : d % 2 ≠ twoW % 2 → 1 ≤ d := by
    intro hne
    rcases (I.isAchievableDoubled_iff twoW).1 hach with heven | hge
    · rcases Nat.eq_zero_or_pos d with hd0 | hpos
      · rw [hd0] at hne; exact absurd heven.symm hne
      · exact hpos
    · exact Nat.div_pos hge hhd_pos
  have hmax_le : I.heavyDoubled * I.maxHeavy twoW ≤ twoW := by
    dsimp only [HalfIntInstance.maxHeavy]
    split_ifs
    · exact hdmul
    · exact le_trans (Nat.mul_le_mul_left _ (Nat.sub_le d 1)) hdmul
  have hmax_mod : I.maxHeavy twoW % 2 = twoW % 2 := by
    dsimp only [HalfIntInstance.maxHeavy]
    split_ifs with h
    · exact h
    · have := hd_pos_if_ne h; omega
  refine ⟨hmax_le, (hparity _ hmax_le).2 hmax_mod, hmax_mod, fun r hle heven => ?_⟩
  have hr_le_d : r ≤ d := (Nat.le_div_iff_mul_le hhd_pos).2 (by rw [mul_comm]; exact hle)
  have hr_mod : r % 2 = twoW % 2 := (hparity r hle).1 heven
  dsimp only [HalfIntInstance.maxHeavy]
  split_ifs with h
  · exact hr_le_d
  · have : r ≠ d := fun heq => h (by simpa [d, ← heq] using hr_mod)
    omega

theorem HalfIntInstance.hdeg_le_maxHeavy (X : BundleAllocation n m) (i : Fin n) :
    I.hdeg X i ≤ I.maxHeavy (I.doubledVal X i) :=
  (I.maxHeavy_spec (I.isAchievableDoubled_of_doubledVal X i)).2.2.2 (I.hdeg X i)
    (by simp only [HalfIntInstance.doubledVal_eq_mul_add]; omega)
    (by simp only [HalfIntInstance.doubledVal_eq_mul_add]; omega)

theorem HalfIntInstance.hdeg_mod_two_eq_maxHeavy (X : BundleAllocation n m) (i : Fin n) :
    I.hdeg X i % 2 = I.maxHeavy (I.doubledVal X i) % 2 := by
  have hodd : I.heavyDoubled % 2 = 1 := I.heavyDoubled_mod_two
  have hspec := (I.maxHeavy_spec (I.isAchievableDoubled_of_doubledVal X i)).2.2.1
  have hmul : (I.heavyDoubled * I.hdeg X i) % 2 = I.hdeg X i % 2 := by
    rw [Nat.mul_mod, hodd, one_mul, Nat.mod_mod]
  have hdv : I.doubledVal X i = I.heavyDoubled * I.hdeg X i + 2 * I.ldeg X i := rfl
  omega

/-- **Lemma `max number of heavy` (`main.tex:827–833`)**: given achievable doubled values `twoX`
and `twoX + 1` (so `twoX + 2` is automatically achievable), let `r₀ = maxHeavy twoX`,
`rHalf = maxHeavy (twoX + 1)`, and `r₁ = maxHeavy (twoX + 2)`. Then:
1. If `x + 1` is an integer multiple of `s` (i.e. `I.heavyDoubled ∣ twoX + 2`), then
   `r₀ = rHalf - 1`, `r₀ + 1 = rHalf`, and `r₁ = rHalf + 1`.
2. If `x + 1` is not an integer multiple of `s` and `x + 1 > (rHalf + 1) s`, then
   `r₁ = rHalf + 1` and `r₀ = rHalf + 1`.
3. If `x + 1` is not an integer multiple of `s` and `x + 1 < (rHalf + 1) s`, then
   `r₁ = rHalf - 1`, `r₀ = rHalf - 1`, and `1 ≤ rHalf`. -/
theorem lemma_max_number_of_heavy {twoX : ℕ}
    (hach0 : I.IsAchievableDoubled twoX) (hachHalf : I.IsAchievableDoubled (twoX + 1)) :
    let r₀ := I.maxHeavy twoX
    let rHalf := I.maxHeavy (twoX + 1)
    let r₁ := I.maxHeavy (twoX + 2)
    (I.heavyDoubled ∣ twoX + 2 → r₀ + 1 = rHalf ∧ r₀ = rHalf - 1 ∧ r₁ = rHalf + 1) ∧
    (¬ I.heavyDoubled ∣ twoX + 2 → (rHalf + 1) * I.heavyDoubled < twoX + 2 →
      r₁ = rHalf + 1 ∧ r₀ = rHalf + 1) ∧
    (¬ I.heavyDoubled ∣ twoX + 2 → twoX + 2 < (rHalf + 1) * I.heavyDoubled →
      r₁ = rHalf - 1 ∧ r₀ = rHalf - 1 ∧ 1 ≤ rHalf) := by
  intro r₀ rHalf r₁
  have hach1 : I.IsAchievableDoubled (twoX + 2) := by
    rw [I.isAchievableDoubled_iff] at hach0 ⊢
    rcases hach0 with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hspec0 := I.maxHeavy_spec hach0
  have hspecH := I.maxHeavy_spec hachHalf
  have hspec1 := I.maxHeavy_spec hach1
  dsimp only [r₀, rHalf, r₁]
  generalize I.maxHeavy twoX = a0 at hspec0 ⊢
  generalize I.maxHeavy (twoX + 1) = aH at hspecH ⊢
  generalize I.maxHeavy (twoX + 2) = a1 at hspec1 ⊢
  obtain ⟨h0_le, h0_ev, h0_mod, h0_max⟩ := hspec0
  obtain ⟨hh_le, hh_ev, hh_mod, hh_max⟩ := hspecH
  obtain ⟨h1_le, h1_ev, h1_mod, h1_max⟩ := hspec1
  have hodd : I.heavyDoubled % 2 = 1 := I.heavyDoubled_mod_two
  have h3 : 3 ≤ I.heavyDoubled := I.three_le_heavyDoubled
  set twoY := twoX + 1 - I.heavyDoubled * aH
  have htwoY_eq : twoX + 1 = I.heavyDoubled * aH + twoY := by omega
  have htwoY_ev : twoY % 2 = 0 := hh_ev
  have htwoY_lt : twoY < 2 * I.heavyDoubled := by
    by_contra hge
    have hle' : I.heavyDoubled * (aH + 2) ≤ twoX + 1 := by rw [mul_add]; omega
    have hev' : (twoX + 1 - I.heavyDoubled * (aH + 2)) % 2 = 0 := by
      have : twoX + 1 - I.heavyDoubled * (aH + 2) = twoY - 2 * I.heavyDoubled := by
        rw [mul_add]; omega
      omega
    have := hh_max (aH + 2) hle' hev'
    omega
  have hr0_le_r1 : a0 ≤ a1 := h1_max a0 (by omega) (by omega)
  have hr1_le_rh_add : a1 ≤ aH + 1 := by
    by_contra hgt
    have hr1_ge3 : aH + 3 ≤ a1 := by omega
    have hmul : I.heavyDoubled * (aH + 3) ≤ I.heavyDoubled * a1 :=
      Nat.mul_le_mul_left _ hr1_ge3
    rw [mul_add] at hmul
    omega
  have hmul_succ : (aH + 1) * I.heavyDoubled = I.heavyDoubled * aH + I.heavyDoubled := by
    ring
  refine ⟨?_, ?_, ?_⟩
  · -- Case 1: `I.heavyDoubled ∣ twoX + 2`.
    intro hdvd
    obtain ⟨k, hk⟩ := hdvd
    have htwoY1 : twoY + 1 = I.heavyDoubled := by
      have h1 : I.heavyDoubled * k = I.heavyDoubled * aH + (twoY + 1) := by omega
      have hlt_k : aH < k := by
        by_contra hle
        have : I.heavyDoubled * k ≤ I.heavyDoubled * aH :=
          Nat.mul_le_mul_left _ (not_lt.1 hle)
        omega
      have hk_le : k ≤ aH + 1 := by
        by_contra hgt
        have : I.heavyDoubled * (aH + 2) ≤ I.heavyDoubled * k :=
          Nat.mul_le_mul_left _ (by omega)
        rw [mul_add] at this; omega
      have hkeq : k = aH + 1 := by omega
      subst hkeq; rw [mul_add, mul_one] at h1; omega
    have hr1_eq : a1 = aH + 1 := by
      have hge : aH + 1 ≤ a1 := h1_max (aH + 1) (by rw [mul_add, mul_one]; omega)
        (by rw [mul_add, mul_one]; omega)
      omega
    have hrh_pos : 1 ≤ aH := by
      by_contra h0
      have hrh0 : aH = 0 := by omega
      rw [hrh0, mul_zero, zero_add] at htwoY_eq
      rcases (I.isAchievableDoubled_iff twoX).1 hach0 with hev | hge <;> omega
    have hr0_ge : aH - 1 ≤ a0 := by
      have hmul : I.heavyDoubled * (aH - 1) + I.heavyDoubled = I.heavyDoubled * aH := by
        have : (aH - 1) + 1 = aH := by omega
        calc I.heavyDoubled * (aH - 1) + I.heavyDoubled
            = I.heavyDoubled * ((aH - 1) + 1) := by ring
          _ = I.heavyDoubled * aH := by rw [this]
      refine h0_max (aH - 1) (by omega) ?_
      have : (I.heavyDoubled * (aH - 1)) % 2 = (aH - 1) % 2 := by
        rw [Nat.mul_mod, hodd, one_mul, Nat.mod_mod]
      omega
    have hr0_lt : a0 < aH + 1 := by
      by_contra hge
      have : I.heavyDoubled * (aH + 1) ≤ I.heavyDoubled * a0 :=
        Nat.mul_le_mul_left _ (by omega)
      rw [mul_add, mul_one] at this; omega
    omega
  · -- Case 2: `¬ I.heavyDoubled ∣ twoX + 2` and `(aH + 1) * I.heavyDoubled < twoX + 2`.
    intro _ hgt
    have htwoY_ge : I.heavyDoubled + 1 ≤ twoY := by omega
    have hr0_ge : aH + 1 ≤ a0 := by
      refine h0_max (aH + 1) (by rw [mul_add, mul_one]; omega) ?_
      have : (I.heavyDoubled * (aH + 1)) % 2 = (aH + 1) % 2 := by
        rw [Nat.mul_mod, hodd, one_mul, Nat.mod_mod]
      omega
    omega
  · -- Case 3: `¬ I.heavyDoubled ∣ twoX + 2` and `twoX + 2 < (aH + 1) * I.heavyDoubled`.
    intro _ hlt
    have hrh_pos : 1 ≤ aH := by
      by_contra h0
      have hrh0 : aH = 0 := by omega
      rw [hrh0, zero_add, one_mul] at hlt
      rcases (I.isAchievableDoubled_iff twoX).1 hach0 with hev | hge
      · rcases (I.isAchievableDoubled_iff (twoX + 1)).1 hachHalf with hev' | hge' <;> omega
      · omega
    have hr1_lt : a1 < aH + 1 := by
      by_contra hge
      have : I.heavyDoubled * (aH + 1) ≤ I.heavyDoubled * a1 :=
        Nat.mul_le_mul_left _ (by omega)
      rw [mul_comm] at hlt; omega
    have hr0_ge : aH - 1 ≤ a0 := by
      have hmul : I.heavyDoubled * (aH - 1) + I.heavyDoubled = I.heavyDoubled * aH := by
        have : (aH - 1) + 1 = aH := by omega
        calc I.heavyDoubled * (aH - 1) + I.heavyDoubled
            = I.heavyDoubled * ((aH - 1) + 1) := by ring
          _ = I.heavyDoubled * aH := by rw [this]
      refine h0_max (aH - 1) (by omega) ?_
      have : (I.heavyDoubled * (aH - 1)) % 2 = (aH - 1) % 2 := by
        rw [Nat.mul_mod, hodd, one_mul, Nat.mod_mod]
      omega
    omega

/-! ### 5. Lemma `simple observation` (`main.tex:845`) -/

/-- Numerical core of **Lemma `simple observation` (`main.tex:845`)**: transferring one heavy good
from `j` to `i` (with `h_i < h_j` and distinct initial doubled values) and redistributing the
combined `ℓ = ℓ_i + ℓ_j` light goods greedily yields new light counts `(ℓ_i', ℓ_j')` with
`ℓ_i' + ℓ_j' = ℓ_i + ℓ_j` and weakly larger product. -/
theorem simple_observation_pair_prod {s : ℕ} (hs_odd : s % 2 = 1)
    {hi hj li lj : ℕ} (hh : hi < hj) (hne : s * hi + 2 * li ≠ s * hj + 2 * lj) :
    ∃ li' lj' : ℕ, li' + lj' = li + lj ∧
      (s * hi + 2 * li) * (s * hj + 2 * lj) ≤
        (s * (hi + 1) + 2 * li') * (s * (hj - 1) + 2 * lj') := by
  set L := li + lj
  set Hi' := s * (hi + 1)
  set Hj' := s * (hj - 1)
  have hsum_H : Hi' + Hj' = s * hi + s * hj := by
    have : (hj - 1) + 1 = hj := by omega
    calc s * (hi + 1) + s * (hj - 1) = s * hi + s * ((hj - 1) + 1) := by ring
      _ = s * hi + s * hj := by rw [this]
  have hgoal (li' lj' : ℕ) (hL : li' + lj' = L)
      (hdiff : ((Hi' + 2 * li' : ℤ) - (Hj' + 2 * lj')) ^ 2 ≤
        ((s * hi + 2 * li : ℤ) - (s * hj + 2 * lj)) ^ 2) :
      (s * hi + 2 * li) * (s * hj + 2 * lj) ≤ (Hi' + 2 * li') * (Hj' + 2 * lj') := by
    have hsum_eq : (Hi' + 2 * li' : ℤ) + (Hj' + 2 * lj') =
        (s * hi + 2 * li : ℤ) + (s * hj + 2 * lj) := by
      have : (Hi' : ℤ) + Hj' = (s * hi : ℤ) + s * hj := by exact_mod_cast hsum_H
      omega
    zify
    nlinarith
  by_cases hstep1 : hj = hi + 1
  · refine ⟨lj, li, by omega, ?_⟩
    have h1 : Hi' = s * hj := by simp [Hi', hstep1]
    have h2 : Hj' = s * hi := by simp [Hj', hstep1]
    rw [h1, h2, mul_comm]
  have hge2 : hi + 2 ≤ hj := by omega
  have hHi'_le : Hi' ≤ Hj' := Nat.mul_le_mul_left s (by omega)
  set D' := Hj' - Hi'
  set D := s * hj - s * hi
  have hD_ge : D' + 2 * s = D := by
    have h1 : s * hi + D = s * hj := Nat.add_sub_of_le (Nat.mul_le_mul_left s hh.le)
    have h2 : Hi' + D' = Hj' := Nat.add_sub_of_le hHi'_le
    have h3 : Hi' = s * hi + s := by dsimp [Hi']; ring
    have h4 : Hj' + s = s * hj := by
      have : (hj - 1) + 1 = hj := by omega
      calc s * (hj - 1) + s = s * ((hj - 1) + 1) := by ring
        _ = s * hj := by rw [this]
    omega
  by_cases hsmallL : 2 * L ≤ D'
  · refine ⟨L, 0, by omega, hgoal L 0 (by omega) ?_⟩
    have h1 : (Hi' + 2 * L : ℤ) - (Hj' + 2 * (0 : ℕ)) = -((D' - 2 * L : ℕ) : ℤ) := by
      have : (Hi' : ℤ) + D' = Hj' := by exact_mod_cast Nat.add_sub_of_le hHi'_le
      omega
    have h2 : (s * hi + 2 * li : ℤ) - (s * hj + 2 * lj) ≤ -((D' - 2 * L : ℕ) : ℤ) := by
      have : (s * hi : ℤ) + D = s * hj := by
        exact_mod_cast Nat.add_sub_of_le (Nat.mul_le_mul_left s hh.le)
      omega
    rw [h1]; nlinarith
  set li' := (2 * L + D' + 2) / 4
  set lj' := L - li'
  have hli'_le : li' ≤ L := by omega
  refine ⟨li', lj', by omega, hgoal li' lj' (by omega) ?_⟩
  have hD'_eq : (Hj' : ℤ) - Hi' = D' := by
    have : (Hi' : ℤ) + D' = Hj' := by exact_mod_cast Nat.add_sub_of_le hHi'_le
    omega
  have hD_eq : (s * hj : ℤ) - s * hi = D := by
    have : (s * hi : ℤ) + D = s * hj := by
      exact_mod_cast Nat.add_sub_of_le (Nat.mul_le_mul_left s hh.le)
    omega
  have hnew_diff : (Hi' + 2 * li' : ℤ) - (Hj' + 2 * lj') = 4 * (li' : ℤ) - (2 * L + D') := by
    omega
  have hold_diff : (s * hi + 2 * li : ℤ) - (s * hj + 2 * lj) = 2 * (li : ℤ) - 2 * lj - D := by
    omega
  by_cases hD'_odd : D' % 2 = 1
  · have hnew_sq : ((Hi' + 2 * li' : ℤ) - (Hj' + 2 * lj')) ^ 2 = 1 := by
      rw [hnew_diff]
      have : 4 * (li' : ℤ) - (2 * L + D') = 1 ∨ 4 * (li' : ℤ) - (2 * L + D') = -1 := by omega
      rcases this with h | h <;> rw [h] <;> norm_num
    have hold_ne : (s * hi + 2 * li : ℤ) - (s * hj + 2 * lj) ≠ 0 := by omega
    have hold_sq : 1 ≤ ((s * hi + 2 * li : ℤ) - (s * hj + 2 * lj)) ^ 2 := by
      rcases lt_or_gt_of_ne hold_ne with h | h <;> nlinarith only [h]
    omega
  · have hnew_sq : ((Hi' + 2 * li' : ℤ) - (Hj' + 2 * lj')) ^ 2 ≤ 4 := by
      rw [hnew_diff]
      have : 4 * (li' : ℤ) - (2 * L + D') = 0 ∨ 4 * (li' : ℤ) - (2 * L + D') = 2 := by omega
      rcases this with h | h <;> rw [h] <;> norm_num
    have hD_even : D % 2 = 0 := by omega
    have hold_even : ∃ k : ℤ, (s * hi + 2 * li : ℤ) - (s * hj + 2 * lj) = 2 * k :=
      ⟨(li : ℤ) - lj - (D / 2 : ℕ), by omega⟩
    obtain ⟨k, hk⟩ := hold_even
    have hk_ne : k ≠ 0 := by omega
    have hold_sq : 4 ≤ ((s * hi + 2 * li : ℤ) - (s * hj + 2 * lj)) ^ 2 := by
      rw [hk]
      rcases lt_or_gt_of_ne hk_ne with h | h <;> nlinarith only [h]
    omega

/-- **Lemma `simple observation` (`main.tex:845`)**: if `O` is heavy-respecting,
`I.hdeg O i < I.hdeg O j`, `I.doubledVal O i ≠ I.doubledVal O j`, and `HO'` is a heavy allocation
obtained by effectively moving one heavy good from `j` to `i` (preserving all other heavy degrees),
then redistributing the combined light goods of `i` and `j` greedily produces a heavy-respecting
allocation `O'` with heavy part `HO'` and `I.doubledProd O ≤ I.doubledProd O'`. -/
theorem lemma_simple_observation {O : BundleAllocation n m} (hO : I.IsHeavyRespecting O)
    {i j : Fin n} (hh : I.hdeg O i < I.hdeg O j) (hne : I.doubledVal O i ≠ I.doubledVal O j)
    (HO' : HeavyAlloc I)
    (hHO'i : HO'.hdeg i = I.hdeg O i + 1)
    (hHO'j : HO'.hdeg j = I.hdeg O j - 1)
    (hHO'other : ∀ k : Fin n, k ≠ i → k ≠ j → HO'.hdeg k = I.hdeg O k) :
    ∃ O' : BundleAllocation n m,
      I.IsHeavyRespecting O' ∧
      (∀ g : { g : Fin m // I.IsHeavyGood g }, g.1 ∈ O'.bundle (HO'.owner g)) ∧
      (∀ k : Fin n, k ≠ i → k ≠ j → I.doubledVal O' k = I.doubledVal O k) ∧
      I.doubledProd O ≤ I.doubledProd O' := by
  have hij : i ≠ j := by intro h; subst h; omega
  have hodd : I.heavyDoubled % 2 = 1 := I.heavyDoubled_mod_two
  obtain ⟨li', lj', hLsum, hpair⟩ := simple_observation_pair_prod hodd hh hne
  let c : Fin n → ℕ := fun k => if k = i then li' else if k = j then lj' else I.ldeg O k
  have hsum_c : ∑ k : Fin n, c k = I.lightGoods.card := by
    rw [← I.sum_ldeg_eq_card_lightGoods hO.1]
    have hexp (f : Fin n → ℕ) :
        ∑ k : Fin n, f k = f i + f j + ∑ k ∈ (Finset.univ.erase i).erase j, f k := by
      have hj' : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩
      rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i),
        ← Finset.add_sum_erase (Finset.univ.erase i) f hj']; omega
    rw [hexp c, hexp (I.ldeg O)]
    have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, c k =
        ∑ k ∈ (Finset.univ.erase i).erase j, I.ldeg O k :=
      Finset.sum_congr rfl fun k hk => by
        have hkj := (Finset.mem_erase.1 hk).1
        have hki := (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1
        simp [c, hki, hkj]
    rw [hrest]; simp [c, hij.symm]; omega
  obtain ⟨O', hO'hr, hO'heavy, _, _, hO'dv⟩ := recombine_heavy_light HO' c hsum_c
  have hother (k : Fin n) (hki : k ≠ i) (hkj : k ≠ j) :
      I.doubledVal O' k = I.doubledVal O k := by
    rw [hO'dv k, hHO'other k hki hkj]
    simp only [c, hki, hkj, ↓reduceIte, HalfIntInstance.doubledVal_eq_mul_add]
  have hpair' : I.doubledVal O i * I.doubledVal O j ≤ I.doubledVal O' i * I.doubledVal O' j := by
    rw [hO'dv i, hO'dv j, hHO'i, hHO'j]
    simp only [c, ↓reduceIte, hij.symm]
    exact hpair
  exact ⟨O', hO'hr, hO'heavy, hother, doubledProd_le_of_pair hij hother hpair'⟩

end HalfIntMultisetBounds

end

end Papers.arxiv_2411_06924
