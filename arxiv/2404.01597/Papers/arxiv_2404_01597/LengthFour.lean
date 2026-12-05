module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junyao Pan, Pengfei Guo, "On the
   permutations that strongly avoid the pattern 312 or 231", arXiv:2404.01597 (v1),
   https://arxiv.org/abs/2404.01597v1, DOI: https://doi.org/10.1007/s00373-024-02881-7. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.Nat.Zeckendorf
public import Papers.arxiv_2404_01597.Preliminaries

/-!
# Strong 312- and 231-Avoidance with Length-4 Pattern Constraints

Exact enumeration of permutations strongly avoiding `312` (equivalently `231`) while
simultaneously avoiding one of the length-4 patterns `3214` (`1432`), `2314` (`1423`), `2134`
(`1243`), or `2143` (self-reverse-complement), proving Archer and Geary's Lucas conjecture and
all length-4 chain-avoidance theorems via block decomposition at the preimage of `0`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2404_01597`:
- **Lucas–ceiling guard and Archer–Geary conjecture**:
  `nat_ceil_div_two_add_one_le_lucas_succ`, `chainAvoidingCount_231_1432_eq_312_3214`,
  `chainAvoidingCount_231_1432_eq_lucas_sub_ceil_sub_one`.
- **Avoiding `1423` / `2314`**:
  `three_dvd_seven_mul_four_pow_sub_one`, `three_dvd_fourteen_mul_four_pow_sub_two`,
  `chainAvoidingCount_312_2314_sum_rec`, `chainAvoidingCount_312_2314_two_step_rec`,
  `chainAvoidingCount_231_1423_eq_312_2314_two_mul`,
  `chainAvoidingCount_231_1423_eq_312_2314_two_mul_rat`,
  `chainAvoidingCount_231_1423_eq_312_2314_two_mul_add_one`,
  `chainAvoidingCount_231_1423_eq_312_2314_two_mul_add_one_rat`,
  `chainAvoidingCount_231_1423_eq_312_2314`, `chainAvoidingCount_231_1423_eq_312_2314_rat`.
- **Avoiding `1243` / `2134`**:
  `chainAvoidingCount_231_1243_eq_312_2134_two_mul`,
  `chainAvoidingCount_231_1243_eq_312_2134_two_mul_rat`,
  `chainAvoidingCount_231_1243_eq_312_2134_two_mul_add_one`,
  `chainAvoidingCount_231_1243_eq_312_2134_two_mul_add_one_rat`,
  `chainAvoidingCount_231_1243_eq_312_2134`, `chainAvoidingCount_231_1243_eq_312_2134_rat`.
- **Avoiding `2143`**:
  `chainAvoidingCount_231_2143_eq_312_2143_two_mul`,
  `chainAvoidingCount_231_2143_eq_312_2143_two_mul_rat`,
  `chainAvoidingCount_231_2143_eq_312_2143_two_mul_add_one`,
  `chainAvoidingCount_231_2143_eq_312_2143_two_mul_add_one_rat`,
  `chainAvoidingCount_231_2143_eq_312_2143`, `chainAvoidingCount_231_2143_eq_312_2143_rat`.

## Source correspondence

Corresponds to Conjecture 1.1 and Section 4 of J. Pan and P. Guo, *On the permutations that
strongly avoid the pattern 312 or 231* (`arXiv:2404.01597v1`):
- `\label{pan1-1}`: `chainAvoidingCount_231_1432_eq_lucas_sub_ceil_sub_one`.
- `\label{pan4-1}`: `nat_ceil_div_two_add_one_le_lucas_succ`,
  `chainAvoidingCount_231_1432_eq_312_3214`.
- `\label{pan4-2}`: `three_dvd_seven_mul_four_pow_sub_one`,
  `three_dvd_fourteen_mul_four_pow_sub_two`, `chainAvoidingCount_312_2314_sum_rec`,
  `chainAvoidingCount_312_2314_two_step_rec`,
  `chainAvoidingCount_231_1423_eq_312_2314_two_mul`,
  `chainAvoidingCount_231_1423_eq_312_2314_two_mul_rat`,
  `chainAvoidingCount_231_1423_eq_312_2314_two_mul_add_one`,
  `chainAvoidingCount_231_1423_eq_312_2314_two_mul_add_one_rat`,
  `chainAvoidingCount_231_1423_eq_312_2314`, `chainAvoidingCount_231_1423_eq_312_2314_rat`.
- `\label{pan4-3}`: `chainAvoidingCount_231_1243_eq_312_2134_two_mul`,
  `chainAvoidingCount_231_1243_eq_312_2134_two_mul_rat`,
  `chainAvoidingCount_231_1243_eq_312_2134_two_mul_add_one`,
  `chainAvoidingCount_231_1243_eq_312_2134_two_mul_add_one_rat`,
  `chainAvoidingCount_231_1243_eq_312_2134`, `chainAvoidingCount_231_1243_eq_312_2134_rat`.
- `\label{pan4-4}`: `chainAvoidingCount_231_2143_eq_312_2143_two_mul`,
  `chainAvoidingCount_231_2143_eq_312_2143_two_mul_rat`,
  `chainAvoidingCount_231_2143_eq_312_2143_two_mul_add_one`,
  `chainAvoidingCount_231_2143_eq_312_2143_two_mul_add_one_rat`,
  `chainAvoidingCount_231_2143_eq_312_2143`, `chainAvoidingCount_231_2143_eq_312_2143_rat`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_01597

open Equiv Equiv.Perm PatternPerm

/-! ### Shared block-decomposition and telescoping helpers -/

section SharedHelpers

private lemma chainAvoidingCountAt_312_pair_eq_of_fst_eq {n : ℕ} (p : Fin n) (τ : PatternPerm)
    (σ₀ : Perm (Fin (p.val + 1))) (hσs : σ₀.StronglyAvoids perm312)
    (hσ0 : σ₀ (Fin.last p.val) = 0)
    (hiff : ∀ (σ : Perm (Fin (p.val + 1))) (μ : Perm (Fin (n - 1 - p.val))),
      σ.StronglyAvoids perm312 → σ (Fin.last p.val) = 0 → μ.StronglyAvoids perm312 →
        ((σ.directSum μ).AvoidsPattern τ ↔ σ = σ₀ ∧ μ.AvoidsPattern τ)) :
    chainAvoidingCountAt n p [{perm312, τ}, {perm312}] =
      chainAvoidingCount (n - 1 - p.val) [{perm312, τ}, {perm312}] := by
  rw [chainAvoidingCountAt_312_pair_eq_card p τ, chainAvoidingCount_def]
  refine Finset.card_bij (fun x _ ↦ x.2.1) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hμτ := ((hiff x.1.1 x.2.1 x.1.2.1 x.1.2.2 x.2.2).mp hx).2
    rw [mem_chainAvoidingSet, chainAvoids_pair_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    exact ⟨⟨x.2.2.1, hμτ⟩, x.2.2.2⟩
  · intro x₁ hx₁ x₂ hx₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
    have h1 := ((hiff x₁.1.1 x₁.2.1 x₁.1.2.1 x₁.1.2.2 x₁.2.2).mp hx₁).1
    have h2 := ((hiff x₂.1.1 x₂.2.1 x₂.1.2.1 x₂.1.2.2 x₂.2.2).mp hx₂).1
    exact Prod.ext (Subtype.ext (h1.trans h2.symm)) (Subtype.ext heq)
  · intro μ hμ
    rw [mem_chainAvoidingSet, chainAvoids_pair_iff] at hμ
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hμ
    have hμs : μ.StronglyAvoids perm312 := ⟨hμ.1.1, hμ.2⟩
    refine ⟨(⟨σ₀, hσs, hσ0⟩, ⟨μ, hμs⟩), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hiff σ₀ μ hσs hσ0 hμs).mpr ⟨rfl, hμ.1.2⟩

private lemma chainAvoidingCountAt_312_pair_eq_of_snd_eq {n : ℕ} (p : Fin n) (hp : 1 ≤ p.val)
    (τ : PatternPerm) (μ₀ : Perm (Fin (n - 1 - p.val))) (hμs : μ₀.StronglyAvoids perm312)
    (hiff : ∀ (σ : Perm (Fin (p.val + 1))) (μ : Perm (Fin (n - 1 - p.val))),
      σ.StronglyAvoids perm312 → σ (Fin.last p.val) = 0 → μ.StronglyAvoids perm312 →
        ((σ.directSum μ).AvoidsPattern τ ↔ μ = μ₀)) :
    chainAvoidingCountAt n p [{perm312, τ}, {perm312}] =
      (p.val + 1) - Nat.ceil (((p.val + 1 : ℕ) : ℚ) / 2) := by
  rw [chainAvoidingCountAt_312_pair_eq_card p τ]
  have hcount := chainAvoidingCountAt_last_strongly312 (Nat.succ_pos p.val)
  have hne : p.val + 1 ≠ 1 := by omega
  simp only [hne, ↓reduceIte] at hcount
  rw [← hcount, chainAvoidingCountAt_def]
  refine Finset.card_bij (fun x _ ↦ x.1.1) ?_ ?_ ?_
  · intro x _
    rw [mem_chainAvoidingSetAt, ← stronglyAvoids_iff_chainAvoids]
    have harg : (⟨(p.val + 1) - 1, Nat.sub_lt (Nat.succ_pos p.val) Nat.zero_lt_one⟩ :
        Fin (p.val + 1)) = Fin.last p.val := Fin.ext (by simp)
    have hlast : x.1.1 ⟨(p.val + 1) - 1, Nat.sub_lt (Nat.succ_pos p.val) Nat.zero_lt_one⟩ =
        ⟨0, Nat.succ_pos p.val⟩ := by
      rw [harg, x.1.2.2]
      rfl
    exact ⟨x.1.2.1, hlast⟩
  · intro x₁ hx₁ x₂ hx₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
    have h1 := (hiff x₁.1.1 x₁.2.1 x₁.1.2.1 x₁.1.2.2 x₁.2.2).mp hx₁
    have h2 := (hiff x₂.1.1 x₂.2.1 x₂.1.2.1 x₂.1.2.2 x₂.2.2).mp hx₂
    exact Prod.ext (Subtype.ext heq) (Subtype.ext (h1.trans h2.symm))
  · intro σ hσ
    rw [mem_chainAvoidingSetAt, ← stronglyAvoids_iff_chainAvoids] at hσ
    have harg : Fin.last p.val =
        (⟨(p.val + 1) - 1, Nat.sub_lt (Nat.succ_pos p.val) Nat.zero_lt_one⟩ :
          Fin (p.val + 1)) :=
      Fin.ext (by simp)
    have hlast : σ (Fin.last p.val) = 0 := by
      rw [harg, hσ.2]
      rfl
    refine ⟨(⟨σ, hσ.1, hlast⟩, ⟨μ₀, hμs⟩), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hiff σ μ₀ hσ.1 hlast hμs).mpr rfl

private lemma chainAvoidingCount_312_pair_telescopic_of_mid {τ : PatternPerm}
    (hτ0 : τ.perm ⟨0, τ.size_pos⟩ ≠ ⟨0, τ.size_pos⟩)
    (hτ_bs : ∀ (n k : ℕ) (hk : k ≤ n), 1 ≤ k → n ≤ 2 * k →
      (bonaSmithPerm n k hk).AvoidsPattern τ)
    (hτ_mid : ∀ {n : ℕ} (p : Fin n), 1 ≤ p.val → p.val < n - 1 →
      chainAvoidingCountAt n p [{perm312, τ}, {perm312}] =
        (p.val + 1) - Nat.ceil (((p.val + 1 : ℕ) : ℚ) / 2))
    {n : ℕ} (hn : 2 ≤ n) :
    chainAvoidingCount n [{perm312, τ}, {perm312}] =
      chainAvoidingCount (n - 1) [{perm312, τ}, {perm312}] +
        ∑ i ∈ Finset.Icc 2 n, (i - Nat.ceil ((i : ℚ) / 2)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [← sum_chainAvoidingCountAt_eq_chainAvoidingCount (by omega : 0 < m + 2),
    Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have h0 : chainAvoidingCountAt (m + 2) 0 [{perm312, τ}, {perm312}] =
      chainAvoidingCount (m + 1) [{perm312, τ}, {perm312}] := by
    simpa using chainAvoidingCountAt_zero_312_pair_of_perm_zero_ne_zero (by omega : 0 < m + 2) hτ0
  have hlast : chainAvoidingCountAt (m + 2) (Fin.last m).succ [{perm312, τ}, {perm312}] =
      (m + 2) - Nat.ceil (((m + 2 : ℕ) : ℚ) / 2) := by
    have heq : (Fin.last m).succ =
        ⟨(m + 2) - 1, Nat.sub_lt (by omega : 0 < m + 2) Nat.zero_lt_one⟩ := by
      ext; simp
    rw [heq, chainAvoidingCountAt_last_312_pair_eq_sub_ceil (by omega : 0 < m + 2)
      (fun k hk _ _ ↦ hτ_bs (m + 2) k hk (by omega) (by omega))]
    simp [show m + 2 ≠ 1 by omega]
  have hmid : ∑ i : Fin m,
        chainAvoidingCountAt (m + 2) i.castSucc.succ [{perm312, τ}, {perm312}] =
      ∑ i ∈ Finset.Ico 2 (m + 2), (i - Nat.ceil ((i : ℚ) / 2)) := by
    refine Finset.sum_bij (fun i _ ↦ i.val + 2) ?_ ?_ ?_ ?_
    · intro i _
      simp only [Finset.mem_Ico]
      exact ⟨by omega, by omega⟩
    · intro i₁ _ i₂ _ heq
      exact Fin.ext (by omega)
    · intro y hy
      simp only [Finset.mem_Ico] at hy
      exact ⟨⟨y - 2, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
    · intro i _
      have h1 : 1 ≤ i.castSucc.succ.val := by simp
      have h2 : i.castSucc.succ.val < (m + 2) - 1 := by simp
      rw [hτ_mid i.castSucc.succ h1 h2]
      simp [Nat.add_assoc]
  rw [h0, hlast, hmid, show (m + 2) - 1 = m + 1 by omega,
    ← Finset.sum_Ico_succ_top (by omega : 2 ≤ m + 2)]
  rfl

private lemma chainAvoidingCount_312_pair_double_sum_eq {τ : PatternPerm} (hτ_sz : 1 < τ.size)
    (hstep : ∀ {n : ℕ}, 2 ≤ n →
      chainAvoidingCount n [{perm312, τ}, {perm312}] =
        chainAvoidingCount (n - 1) [{perm312, τ}, {perm312}] +
          ∑ i ∈ Finset.Icc 2 n, (i - Nat.ceil ((i : ℚ) / 2)))
    {n : ℕ} (hn : 1 ≤ n) :
    chainAvoidingCount n [{perm312, τ}, {perm312}] =
      1 + ∑ j ∈ Finset.Icc 1 n, ∑ i ∈ Finset.Icc 1 j, (i - Nat.ceil ((i : ℚ) / 2)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [chainAvoidingCount_one_pair hτ_sz]
    have hc1 : Nat.ceil (((1 : ℕ) : ℚ) / 2) = 1 := by rw [nat_ceil_div_two_eq']
    simp only [Finset.Icc_self, Finset.sum_singleton, hc1, Nat.sub_self, add_zero]
  | succ m hm ih =>
    rw [hstep (by omega : 2 ≤ m + 1), Nat.add_sub_cancel, ih,
      sum_Icc_sub_ceil_div_two_from_two (m + 1), add_assoc,
      ← Finset.sum_Icc_succ_top (Nat.le_succ_of_le hm)]

private lemma chainAvoidingCount_231_eq_of_double_sum {τ τ' : PatternPerm}
    (hrc : τ'.revComplement = τ)
    (hdouble : ∀ {n : ℕ}, 1 ≤ n →
      chainAvoidingCount n [{perm312, τ}, {perm312}] =
        1 + ∑ j ∈ Finset.Icc 1 n, ∑ i ∈ Finset.Icc 1 j, (i - Nat.ceil ((i : ℚ) / 2))) :
    (∀ k : ℕ, 1 ≤ k →
      chainAvoidingCount (2 * k) [{perm231, τ'}, {perm231}] =
          chainAvoidingCount (2 * k) [{perm312, τ}, {perm312}] ∧
        chainAvoidingCount (2 * k) [{perm312, τ}, {perm312}] =
          (4 * k ^ 3 + 3 * k ^ 2 - k) / 6 + 1) ∧
    (∀ k : ℕ, 1 ≤ k →
      ((chainAvoidingCount (2 * k) [{perm231, τ'}, {perm231}] : ℕ) : ℚ) =
          ((chainAvoidingCount (2 * k) [{perm312, τ}, {perm312}] : ℕ) : ℚ) ∧
        ((chainAvoidingCount (2 * k) [{perm312, τ}, {perm312}] : ℕ) : ℚ) =
          (4 * (k : ℚ) ^ 3 + 3 * (k : ℚ) ^ 2 - k) / 6 + 1) ∧
    (∀ k : ℕ,
      chainAvoidingCount (2 * k + 1) [{perm231, τ'}, {perm231}] =
          chainAvoidingCount (2 * k + 1) [{perm312, τ}, {perm312}] ∧
        chainAvoidingCount (2 * k + 1) [{perm312, τ}, {perm312}] =
          (4 * k ^ 3 + 9 * k ^ 2 + 5 * k) / 6 + 1) ∧
    (∀ k : ℕ,
      ((chainAvoidingCount (2 * k + 1) [{perm231, τ'}, {perm231}] : ℕ) : ℚ) =
          ((chainAvoidingCount (2 * k + 1) [{perm312, τ}, {perm312}] : ℕ) : ℚ) ∧
        ((chainAvoidingCount (2 * k + 1) [{perm312, τ}, {perm312}] : ℕ) : ℚ) =
          (4 * (k : ℚ) ^ 3 + 9 * (k : ℚ) ^ 2 + 5 * k) / 6 + 1) := by
  have heq : ∀ n : ℕ, chainAvoidingCount n [{perm231, τ'}, {perm231}] =
      chainAvoidingCount n [{perm312, τ}, {perm312}] := fun n ↦ by
    rw [chainAvoidingCount_231_eq_312, hrc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk
    refine ⟨heq (2 * k), ?_⟩
    rw [hdouble (by omega : 1 ≤ 2 * k), sum_sum_Icc_sub_ceil_div_two_two_mul, add_comm]
  · intro k hk
    refine ⟨congrArg Nat.cast (heq (2 * k)), ?_⟩
    rw [hdouble (by omega : 1 ≤ 2 * k), Nat.cast_add, Nat.cast_one,
      sum_sum_Icc_sub_ceil_div_two_two_mul_rat, add_comm]
  · intro k
    refine ⟨heq (2 * k + 1), ?_⟩
    rw [hdouble (by omega : 1 ≤ 2 * k + 1), sum_sum_Icc_sub_ceil_div_two_two_mul_add_one, add_comm]
  · intro k
    refine ⟨congrArg Nat.cast (heq (2 * k + 1)), ?_⟩
    rw [hdouble (by omega : 1 ≤ 2 * k + 1), Nat.cast_add, Nat.cast_one,
      sum_sum_Icc_sub_ceil_div_two_two_mul_add_one_rat, add_comm]

private lemma chainAvoidingCount_231_eq_unified_of_double_sum {τ τ' : PatternPerm}
    (hrc : τ'.revComplement = τ)
    (hdouble : ∀ {n : ℕ}, 1 ≤ n →
      chainAvoidingCount n [{perm312, τ}, {perm312}] =
        1 + ∑ j ∈ Finset.Icc 1 n, ∑ i ∈ Finset.Icc 1 j, (i - Nat.ceil ((i : ℚ) / 2))) :
    (∀ {n : ℕ}, 1 ≤ n →
      chainAvoidingCount n [{perm231, τ'}, {perm231}] =
          chainAvoidingCount n [{perm312, τ}, {perm312}] ∧
        chainAvoidingCount n [{perm312, τ}, {perm312}] =
          if n % 2 = 0 then (4 * (n / 2) ^ 3 + 3 * (n / 2) ^ 2 - n / 2) / 6 + 1
          else (4 * (n / 2) ^ 3 + 9 * (n / 2) ^ 2 + 5 * (n / 2)) / 6 + 1) ∧
    (∀ {n : ℕ}, 1 ≤ n →
      ((chainAvoidingCount n [{perm231, τ'}, {perm231}] : ℕ) : ℚ) =
          ((chainAvoidingCount n [{perm312, τ}, {perm312}] : ℕ) : ℚ) ∧
        ((chainAvoidingCount n [{perm312, τ}, {perm312}] : ℕ) : ℚ) =
          if n % 2 = 0 then
            (4 * ((n / 2 : ℕ) : ℚ) ^ 3 + 3 * ((n / 2 : ℕ) : ℚ) ^ 2 - ((n / 2 : ℕ) : ℚ)) / 6 + 1
          else
            (4 * ((n / 2 : ℕ) : ℚ) ^ 3 + 9 * ((n / 2 : ℕ) : ℚ) ^ 2 +
              5 * ((n / 2 : ℕ) : ℚ)) / 6 + 1) := by
  have heq : ∀ n : ℕ, chainAvoidingCount n [{perm231, τ'}, {perm231}] =
      chainAvoidingCount n [{perm312, τ}, {perm312}] := fun n ↦ by
    rw [chainAvoidingCount_231_eq_312, hrc]
  refine ⟨fun {n} hn ↦ ⟨heq n, ?_⟩, fun {n} hn ↦ ⟨congrArg Nat.cast (heq n), ?_⟩⟩
  · by_cases hpar : n % 2 = 0
    · have hn2 : n = 2 * (n / 2) := by omega
      simp only [hpar, ↓reduceIte]
      conv_lhs => rw [hn2]
      rw [hdouble (by omega : 1 ≤ 2 * (n / 2)), sum_sum_Icc_sub_ceil_div_two_two_mul, add_comm]
    · have hn2 : n = 2 * (n / 2) + 1 := by omega
      simp only [hpar, ↓reduceIte]
      conv_lhs => rw [hn2]
      rw [hdouble (by omega : 1 ≤ 2 * (n / 2) + 1),
        sum_sum_Icc_sub_ceil_div_two_two_mul_add_one, add_comm]
  · by_cases hpar : n % 2 = 0
    · have hn2 : n = 2 * (n / 2) := by omega
      simp only [hpar, ↓reduceIte]
      conv_lhs => rw [hn2]
      rw [hdouble (by omega : 1 ≤ 2 * (n / 2)), Nat.cast_add, Nat.cast_one,
        sum_sum_Icc_sub_ceil_div_two_two_mul_rat, add_comm]
    · have hn2 : n = 2 * (n / 2) + 1 := by omega
      simp only [hpar, ↓reduceIte]
      conv_lhs => rw [hn2]
      rw [hdouble (by omega : 1 ≤ 2 * (n / 2) + 1), Nat.cast_add, Nat.cast_one,
        sum_sum_Icc_sub_ceil_div_two_two_mul_add_one_rat, add_comm]

private lemma directSum_castAdd_crossing {p m : ℕ} (hp : 1 ≤ p)
    {σ : Perm (Fin (p + 1))} (hσ0 : σ (Fin.last p) = 0) (μ : Perm (Fin m))
    {k' l' : Fin m} (hk'l' : k' < l') :
    let i : Fin ((p + 1) + m) := Fin.castAdd m 0
    let j : Fin ((p + 1) + m) := Fin.castAdd m (Fin.last p)
    let k : Fin ((p + 1) + m) := Fin.natAdd (p + 1) k'
    let l : Fin ((p + 1) + m) := Fin.natAdd (p + 1) l'
    i < j ∧ j < k ∧ k < l ∧
      (σ.directSum μ) j < (σ.directSum μ) i ∧
      (σ.directSum μ) i < (σ.directSum μ) k ∧
      (σ.directSum μ) i < (σ.directSum μ) l := by
  have h0ne : σ 0 ≠ 0 := fun h ↦ by
    have h0p : (0 : Fin (p + 1)) = Fin.last p := σ.injective (h.trans hσ0.symm)
    have hv := congrArg Fin.val h0p
    simp at hv
    omega
  refine ⟨(Fin.strictMono_castAdd m).lt_iff_lt.mpr (Fin.lt_def.mpr (by simp; omega)),
    Fin.lt_def.mpr (by simp; omega), by simpa using hk'l', ?_, ?_, ?_⟩
  · rw [directSum_apply_castAdd, directSum_apply_castAdd,
      (Fin.strictMono_castAdd m).lt_iff_lt, hσ0]
    exact Fin.pos_iff_ne_zero.mpr h0ne
  · rw [directSum_apply_castAdd, directSum_apply_natAdd]
    exact Fin.lt_def.mpr (by simp; omega)
  · rw [directSum_apply_castAdd, directSum_apply_natAdd]
    exact Fin.lt_def.mpr (by simp; omega)

end SharedHelpers

/-! ### Conjecture of Archer–Geary (`231, 1432 : 231` and `312, 3214 : 312`) -/

section Perm3214

private lemma add_one_le_lucas_succ (n : ℕ) : n + 1 ≤ Nat.lucas (n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [Nat.lucas_one]
  | one => simp
  | more n ih0 ih1 =>
    change n + 2 + 1 ≤ Nat.lucas (n + 3)
    rw [show n + 3 = (n + 1) + 2 from rfl, Nat.lucas_add_two]
    omega

/-- Guard inequality ensuring `Nat.lucas (n + 1) - Nat.ceil ((n : ℚ) / 2) - 1` is non-truncated
in `ℕ` for every `1 ≤ n`. -/
theorem nat_ceil_div_two_add_one_le_lucas_succ {n : ℕ} (hn : 1 ≤ n) :
    Nat.ceil ((n : ℚ) / 2) + 1 ≤ Nat.lucas (n + 1) := by
  rw [nat_ceil_div_two_eq']
  have h := add_one_le_lucas_succ n
  omega

private lemma chainAvoidingCount_312_3214_rec {m : ℕ} :
    chainAvoidingCount (m + 3) [{perm312, perm3214}, {perm312}] =
      chainAvoidingCount (m + 2) [{perm312, perm3214}, {perm312}] +
        chainAvoidingCount (m + 1) [{perm312, perm3214}, {perm312}] +
          ((m + 3) - Nat.ceil (((m + 3 : ℕ) : ℚ) / 2)) := by
  rw [← sum_chainAvoidingCountAt_eq_chainAvoidingCount (by omega : 0 < m + 3),
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have h0 : chainAvoidingCountAt (m + 3) 0 [{perm312, perm3214}, {perm312}] =
      chainAvoidingCount (m + 2) [{perm312, perm3214}, {perm312}] := by
    have hτ : perm3214.perm ⟨0, perm3214.size_pos⟩ ≠ ⟨0, perm3214.size_pos⟩ := by decide
    simpa using chainAvoidingCountAt_zero_312_pair_of_perm_zero_ne_zero (by omega : 0 < m + 3) hτ
  have h1 : chainAvoidingCountAt (m + 3) (0 : Fin (m + 2)).succ [{perm312, perm3214}, {perm312}] =
      chainAvoidingCount (m + 1) [{perm312, perm3214}, {perm312}] := by
    have hsucc0 : (0 : Fin (m + 2)).succ = ⟨1, by omega⟩ := Fin.ext (by simp)
    rw [hsucc0]
    have hval : (⟨1, by omega⟩ : Fin (m + 3)).val = 1 := rfl
    rw [chainAvoidingCountAt_312_pair_eq_of_fst_eq ⟨1, by omega⟩ perm3214 Fin.revPerm
      (fin_revPerm_stronglyAvoids_perm312 2) (by rw [Fin.revPerm_apply, Fin.rev_last])]
    · rw [hval, show (m + 3) - 1 - 1 = m + 1 by omega]
    · intro σ μ _ hσ0 _
      have hσ_eq : σ = Fin.revPerm := perm_fin2_eq_revPerm_of_last_eq_zero hσ0
      have hσ_av3214 : σ.AvoidsPattern perm3214 :=
        avoidsPattern_of_lt σ (by simp [size_perm3214])
      have hσ_av321 : σ.AvoidsPattern perm321 :=
        avoidsPattern_of_lt σ (by simp)
      rw [avoidsPattern_perm3214_directSum_iff]
      exact ⟨fun h ↦ ⟨hσ_eq, h.2.1⟩, fun ⟨_, hμ⟩ ↦ ⟨hσ_av3214, hμ, fun _ ↦ hσ_av321⟩⟩
  have hmid : ∑ i : Fin m,
        chainAvoidingCountAt (m + 3) i.castSucc.succ.succ [{perm312, perm3214}, {perm312}] = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [chainAvoidingCountAt_312_pair_eq_card]
    refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun x _ hx ↦ ?_)
    have hlen : 0 < (m + 3) - 1 - i.castSucc.succ.succ.val := by simp
    have h321 : x.1.1.AvoidsPattern perm321 :=
      ((avoidsPattern_perm3214_directSum_iff x.1.1 x.2.1).mp hx).2.2 hlen
    have harg : (⟨(i.castSucc.succ.succ.val + 1) - 1,
        Nat.sub_lt (Nat.succ_pos _) Nat.zero_lt_one⟩ : Fin (i.castSucc.succ.succ.val + 1)) =
        Fin.last i.castSucc.succ.succ.val := Fin.ext (by simp)
    have hlast : x.1.1 ⟨(i.castSucc.succ.succ.val + 1) - 1,
        Nat.sub_lt (Nat.succ_pos _) Nat.zero_lt_one⟩ = ⟨0, Nat.succ_pos _⟩ := by
      rw [harg, x.1.2.2]
      rfl
    exact not_stronglyAvoids_perm312_of_avoidsPattern_perm321_of_last_eq_zero
      (by simp : 3 ≤ i.castSucc.succ.succ.val + 1) hlast x.1.2.1 h321
  have hlast :
      chainAvoidingCountAt (m + 3) (Fin.last m).succ.succ [{perm312, perm3214}, {perm312}] =
        (m + 3) - Nat.ceil (((m + 3 : ℕ) : ℚ) / 2) := by
    have heq : (Fin.last m).succ.succ =
        ⟨(m + 3) - 1, Nat.sub_lt (by omega : 0 < m + 3) Nat.zero_lt_one⟩ := by
      ext; simp
    rw [heq, chainAvoidingCountAt_last_312_pair_eq_sub_ceil (by omega : 0 < m + 3)
      (fun k hk _ _ ↦ bonaSmithPerm_avoidsPattern_perm3214 hk)]
    simp [show m + 3 ≠ 1 by omega]
  rw [h0, h1, hmid, hlast]
  omega

private lemma chainAvoidingCount_312_3214_eq (k : ℕ) :
    chainAvoidingCount (k + 1) [{perm312, perm3214}, {perm312}] =
      Nat.lucas (k + 2) - Nat.ceil (((k + 1 : ℕ) : ℚ) / 2) - 1 := by
  induction k using Nat.twoStepInduction with
  | zero =>
    rw [zero_add, chainAvoidingCount_one_pair (by decide : 1 < perm3214.size)]
    have hc1 : Nat.ceil (((1 : ℕ) : ℚ) / 2) = 1 := by rw [nat_ceil_div_two_eq']
    rw [hc1, Nat.lucas_two]
  | one =>
    have hc2 : chainAvoidingCount 2 [{perm312, perm3214}, {perm312}] = 2 := by
      rw [chainAvoidingCount_def]
      decide
    have hL3 : Nat.lucas 3 = 4 := by
      rw [show (3 : ℕ) = 1 + 2 from rfl, Nat.lucas_add_two, Nat.lucas_one, Nat.lucas_two]
    have hc2_ceil : Nat.ceil ((2 : ℚ) / 2) = 1 := by norm_num
    rw [show 1 + 1 = 2 from rfl, hc2, show 1 + 2 = 3 from rfl, hL3,
      show ((2 : ℕ) : ℚ) = (2 : ℚ) from rfl, hc2_ceil]
  | more m ih0 ih1 =>
    rw [show m + 1 + 1 = m + 2 by omega] at ih0 ih1
    rw [show m + 2 + 1 = m + 3 by omega] at ih1 ⊢
    have hg1 := nat_ceil_div_two_add_one_le_lucas_succ (by omega : 1 ≤ m + 1)
    have hg2 := nat_ceil_div_two_add_one_le_lucas_succ (by omega : 1 ≤ m + 2)
    have hg3 := nat_ceil_div_two_add_one_le_lucas_succ (by omega : 1 ≤ m + 3)
    have hL : Nat.lucas (m + 4) = Nat.lucas (m + 2) + Nat.lucas (m + 3) :=
      Nat.lucas_add_two (m + 2)
    rw [show m + 3 + 1 = m + 4 by omega, hL]
    rw [show m + 1 + 1 = m + 2 by omega] at hg1
    rw [show m + 2 + 1 = m + 3 by omega] at hg2
    rw [show m + 3 + 1 = m + 4 by omega] at hg3
    rw [chainAvoidingCount_312_3214_rec, ih0, ih1]
    simp only [nat_ceil_div_two_eq'] at hg1 hg2 hg3 ⊢
    omega

/-- For every `1 ≤ n`, the count of `(231, 1432 : 231)`-chain-avoiding permutations equals the
count of `(312, 3214 : 312)`-chain-avoiding permutations, and both equal
`Nat.lucas (n + 1) - Nat.ceil ((n : ℚ) / 2) - 1`. -/
theorem chainAvoidingCount_231_1432_eq_312_3214 {n : ℕ} (hn : 1 ≤ n) :
    chainAvoidingCount n [{perm231, perm1432}, {perm231}] =
        chainAvoidingCount n [{perm312, perm3214}, {perm312}] ∧
      chainAvoidingCount n [{perm312, perm3214}, {perm312}] =
        Nat.lucas (n + 1) - Nat.ceil ((n : ℚ) / 2) - 1 := by
  have hsymm : chainAvoidingCount n [{perm231, perm1432}, {perm231}] =
      chainAvoidingCount n [{perm312, perm3214}, {perm312}] := by
    rw [chainAvoidingCount_231_eq_312, revComplement_perm1432]
  refine ⟨hsymm, ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show k + 1 + 1 = k + 2 by omega]
  exact chainAvoidingCount_312_3214_eq k

/-- Enumeration formula for `(231, 1432 : 231)`-chain-avoiding permutations for every `1 ≤ n`. -/
theorem chainAvoidingCount_231_1432_eq_lucas_sub_ceil_sub_one {n : ℕ} (hn : 1 ≤ n) :
    chainAvoidingCount n [{perm231, perm1432}, {perm231}] =
      Nat.lucas (n + 1) - Nat.ceil ((n : ℚ) / 2) - 1 :=
  (chainAvoidingCount_231_1432_eq_312_3214 hn).1.trans
    (chainAvoidingCount_231_1432_eq_312_3214 hn).2

end Perm3214

/-! ### Strong `231`-avoidance with `1423` (equivalently `312` with `2314`) -/

section Perm2314

/-- Divisibility `3 ∣ 7 * 4 ^ (k - 1) - 1` for all `1 ≤ k`. -/
theorem three_dvd_seven_mul_four_pow_sub_one {k : ℕ} (hk : 1 ≤ k) :
    3 ∣ 7 * 4 ^ (k - 1) - 1 := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rcases ih with ⟨q, hq⟩
    have hpow : 1 ≤ 4 ^ (m - 1) := Nat.one_le_pow _ _ (by decide)
    have hmul : 7 * (4 * 4 ^ (m - 1)) = 4 * (7 * 4 ^ (m - 1)) := by ring
    refine ⟨4 * q + 1, ?_⟩
    rw [show m + 1 - 1 = (m - 1) + 1 by omega, pow_succ', hmul]
    omega

/-- Divisibility `3 ∣ 14 * 4 ^ (k - 1) - 2` for all `1 ≤ k`. -/
theorem three_dvd_fourteen_mul_four_pow_sub_two {k : ℕ} (hk : 1 ≤ k) :
    3 ∣ 14 * 4 ^ (k - 1) - 2 := by
  have hmul : 14 * 4 ^ (k - 1) - 2 = 2 * (7 * 4 ^ (k - 1) - 1) := by
    have hpow : 1 ≤ 4 ^ (k - 1) := Nat.one_le_pow _ _ (by decide)
    omega
  rw [hmul]
  exact dvd_mul_of_dvd_right (three_dvd_seven_mul_four_pow_sub_one hk) 2

/-- Sum recurrence for `(312, 2314 : 312)`-chain-avoiding permutations for `2 ≤ n`. -/
theorem chainAvoidingCount_312_2314_sum_rec {n : ℕ} (hn : 2 ≤ n) :
    chainAvoidingCount n [{perm312, perm2314}, {perm312}] =
      (∑ j ∈ Finset.Ico 1 n, chainAvoidingCount j [{perm312, perm2314}, {perm312}]) +
        (n - Nat.ceil ((n : ℚ) / 2)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [← sum_chainAvoidingCountAt_eq_chainAvoidingCount (by omega : 0 < m + 2),
    Fin.sum_univ_castSucc]
  have hpref : ∑ p : Fin (m + 1),
        chainAvoidingCountAt (m + 2) p.castSucc [{perm312, perm2314}, {perm312}] =
      ∑ j ∈ Finset.Ico 1 (m + 2), chainAvoidingCount j [{perm312, perm2314}, {perm312}] := by
    refine Finset.sum_bij (fun p _ ↦ (m + 2) - 1 - p.val) ?_ ?_ ?_ ?_
    · intro p _
      simp only [Finset.mem_Ico]
      exact ⟨by omega, by omega⟩
    · intro p₁ _ p₂ _ heq
      exact Fin.ext (by omega)
    · intro y hy
      simp only [Finset.mem_Ico] at hy
      exact ⟨⟨m + 1 - y, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
    · intro p _
      rw [chainAvoidingCountAt_312_pair_eq_of_fst_eq p.castSucc perm2314 Fin.revPerm
        (fin_revPerm_stronglyAvoids_perm312 _) (by ext; simp [Fin.revPerm_apply])]
      · rfl
      · intro σ μ _ hσ0 _
        have hlen : 0 < (m + 2) - 1 - p.castSucc.val := by simp; omega
        have hrev231 : (Fin.revPerm : Perm (Fin (p.castSucc.val + 1))).AvoidsPattern perm231 :=
          fin_revPerm_avoidsPattern_of_perm12_le (by decide)
        have hrev2314 : (Fin.revPerm : Perm (Fin (p.castSucc.val + 1))).AvoidsPattern perm2314 :=
          fin_revPerm_avoidsPattern_of_perm12_le (by decide)
        rw [avoidsPattern_perm2314_directSum_iff]
        refine ⟨fun ⟨_, hμ, h231⟩ ↦ ?_, ?_⟩
        · exact ⟨perm_eq_fin_revPerm_of_avoidsPattern_perm231_of_last_eq_zero
            (Nat.succ_pos _) hσ0 (h231 hlen), hμ⟩
        · rintro ⟨rfl, hμ⟩
          exact ⟨hrev2314, hμ, fun _ ↦ hrev231⟩
  have hlast : chainAvoidingCountAt (m + 2) (Fin.last (m + 1)) [{perm312, perm2314}, {perm312}] =
      (m + 2) - Nat.ceil (((m + 2 : ℕ) : ℚ) / 2) := by
    have heq : Fin.last (m + 1) =
        ⟨(m + 2) - 1, Nat.sub_lt (by omega : 0 < m + 2) Nat.zero_lt_one⟩ := rfl
    rw [heq, chainAvoidingCountAt_last_312_pair_eq_sub_ceil (by omega : 0 < m + 2)
      (fun k hk _ _ ↦ bonaSmithPerm_avoidsPattern_perm2314 hk)]
    simp [show m + 2 ≠ 1 by omega]
  rw [hpref, hlast]

private lemma chainAvoidingCount_312_2314_one_step {n : ℕ} (hn : 2 ≤ n) :
    chainAvoidingCount (n + 1) [{perm312, perm2314}, {perm312}] =
      if n % 2 = 0 then 2 * chainAvoidingCount n [{perm312, perm2314}, {perm312}]
      else 2 * chainAvoidingCount n [{perm312, perm2314}, {perm312}] + 1 := by
  have hn1 := chainAvoidingCount_312_2314_sum_rec (by omega : 2 ≤ n + 1)
  have hn0 := chainAvoidingCount_312_2314_sum_rec hn
  rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ n)] at hn1
  rw [hn0] at hn1
  simp only [nat_ceil_div_two_eq'] at hn0 hn1
  split_ifs with hpar <;> omega

/-- Two-step recurrence for `(312, 2314 : 312)`-chain-avoiding permutations for `4 ≤ n`. -/
theorem chainAvoidingCount_312_2314_two_step_rec {n : ℕ} (hn : 4 ≤ n) :
    chainAvoidingCount n [{perm312, perm2314}, {perm312}] =
      4 * chainAvoidingCount (n - 2) [{perm312, perm2314}, {perm312}] +
        3 + 2 * Nat.ceil (((n - 2 : ℕ) : ℚ) / 2) -
          Nat.ceil (((n - 1 : ℕ) : ℚ) / 2) - Nat.ceil ((n : ℚ) / 2) := by
  have h1 := chainAvoidingCount_312_2314_one_step (by omega : 2 ≤ n - 1)
  have h2 := chainAvoidingCount_312_2314_one_step (by omega : 2 ≤ n - 2)
  rw [show (n - 1) + 1 = n by omega] at h1
  rw [show (n - 2) + 1 = n - 1 by omega] at h2
  simp only [nat_ceil_div_two_eq']
  split_ifs at h1 h2 <;> omega

private lemma chainAvoidingCount_312_2314_parity_pair {k : ℕ} (hk : 1 ≤ k) :
    chainAvoidingCount (2 * k) [{perm312, perm2314}, {perm312}] =
        (7 * 4 ^ (k - 1) - 1) / 3 ∧
      chainAvoidingCount (2 * k + 1) [{perm312, perm2314}, {perm312}] =
        (14 * 4 ^ (k - 1) - 2) / 3 := by
  induction k, hk using Nat.le_induction with
  | base =>
    have hc1 : chainAvoidingCount 1 [{perm312, perm2314}, {perm312}] = 1 :=
      chainAvoidingCount_one_pair (by decide : 1 < perm2314.size)
    have hc2 : chainAvoidingCount 2 [{perm312, perm2314}, {perm312}] = 2 := by
      have hsum := chainAvoidingCount_312_2314_sum_rec (le_refl 2)
      rw [show Finset.Ico 1 2 = {1} from rfl, Finset.sum_singleton, hc1,
        nat_ceil_div_two_eq'] at hsum
      omega
    have hc3 : chainAvoidingCount 3 [{perm312, perm2314}, {perm312}] = 4 := by
      have hstep := chainAvoidingCount_312_2314_one_step (le_refl 2)
      simpa [hc2] using hstep
    exact ⟨by simpa using hc2, by simpa using hc3⟩
  | succ m hm ih =>
    have hdvd1 : 3 ∣ 7 * 4 ^ (m - 1) - 1 := three_dvd_seven_mul_four_pow_sub_one hm
    have hpow : 1 ≤ 4 ^ (m - 1) := Nat.one_le_pow _ _ (by decide)
    have hodd : chainAvoidingCount (2 * m + 1) [{perm312, perm2314}, {perm312}] =
        (14 * 4 ^ (m - 1) - 2) / 3 := ih.2
    have hdiv2 : (14 * 4 ^ (m - 1) - 2) / 3 = 2 * ((7 * 4 ^ (m - 1) - 1) / 3) := by
      have hmul : 14 * 4 ^ (m - 1) - 2 = 2 * (7 * 4 ^ (m - 1) - 1) := by omega
      rw [hmul, Nat.mul_div_assoc _ hdvd1]
    have hstep1 := chainAvoidingCount_312_2314_one_step (by omega : 2 ≤ 2 * m + 1)
    have hmod1 : (2 * m + 1) % 2 ≠ 0 := by omega
    simp only [hmod1, ↓reduceIte, hodd, hdiv2,
      show (2 * m + 1) + 1 = 2 * (m + 1) by omega] at hstep1
    have hc_even : chainAvoidingCount (2 * (m + 1)) [{perm312, perm2314}, {perm312}] =
        (7 * 4 ^ (m + 1 - 1) - 1) / 3 := by
      rw [hstep1]
      have heq : 2 * (2 * ((7 * 4 ^ (m - 1) - 1) / 3)) + 1 =
          4 * ((7 * 4 ^ (m - 1) - 1) / 3) + 1 := by ring
      rw [heq]
      have hmul3 : 3 * (4 * ((7 * 4 ^ (m - 1) - 1) / 3) + 1) = 7 * 4 ^ (m + 1 - 1) - 1 := by
        have h3 := Nat.mul_div_cancel' hdvd1
        have h4 : 4 * (7 * 4 ^ (m - 1)) = 7 * 4 ^ (m + 1 - 1) := by
          rw [show m + 1 - 1 = (m - 1) + 1 by omega, pow_succ']
          ring
        omega
      rw [← hmul3, Nat.mul_div_right _ (by decide)]
    have hstep2 := chainAvoidingCount_312_2314_one_step (by omega : 2 ≤ 2 * (m + 1))
    have hmod2 : (2 * (m + 1)) % 2 = 0 := by omega
    simp only [hmod2, ↓reduceIte, hc_even] at hstep2
    have hc_odd : chainAvoidingCount (2 * (m + 1) + 1) [{perm312, perm2314}, {perm312}] =
        (14 * 4 ^ (m + 1 - 1) - 2) / 3 := by
      rw [hstep2]
      have hdvd' := three_dvd_seven_mul_four_pow_sub_one (by omega : 1 ≤ m + 1)
      have hpow' : 1 ≤ 4 ^ (m + 1 - 1) := Nat.one_le_pow _ _ (by decide)
      have hmul : 14 * 4 ^ (m + 1 - 1) - 2 = 2 * (7 * 4 ^ (m + 1 - 1) - 1) := by omega
      rw [hmul, Nat.mul_div_assoc _ hdvd']
    exact ⟨hc_even, hc_odd⟩

/-- Even-length natural-number enumeration for `(231, 1423 : 231)` and `(312, 2314 : 312)`
when `n = 2 * k` (`1 ≤ k`). -/
theorem chainAvoidingCount_231_1423_eq_312_2314_two_mul {k : ℕ} (hk : 1 ≤ k) :
    chainAvoidingCount (2 * k) [{perm231, perm1423}, {perm231}] =
        chainAvoidingCount (2 * k) [{perm312, perm2314}, {perm312}] ∧
      chainAvoidingCount (2 * k) [{perm312, perm2314}, {perm312}] =
        (7 * 4 ^ (k - 1) - 1) / 3 := by
  rw [chainAvoidingCount_231_eq_312, revComplement_perm1423]
  exact ⟨rfl, (chainAvoidingCount_312_2314_parity_pair hk).1⟩

/-- Even-length rational enumeration for `(231, 1423 : 231)` and `(312, 2314 : 312)` when
`n = 2 * k` (`1 ≤ k`). -/
theorem chainAvoidingCount_231_1423_eq_312_2314_two_mul_rat {k : ℕ} (hk : 1 ≤ k) :
    ((chainAvoidingCount (2 * k) [{perm231, perm1423}, {perm231}] : ℕ) : ℚ) =
        ((chainAvoidingCount (2 * k) [{perm312, perm2314}, {perm312}] : ℕ) : ℚ) ∧
      ((chainAvoidingCount (2 * k) [{perm312, perm2314}, {perm312}] : ℕ) : ℚ) =
        (7 / 3 : ℚ) * 4 ^ (k - 1) - 1 / 3 := by
  obtain ⟨heq, hnat⟩ := chainAvoidingCount_231_1423_eq_312_2314_two_mul hk
  refine ⟨congrArg Nat.cast heq, ?_⟩
  have h3 := congrArg (3 * ·) hnat
  rw [Nat.mul_div_cancel' (three_dvd_seven_mul_four_pow_sub_one hk)] at h3
  have hpow : 1 ≤ 4 ^ (k - 1) := Nat.one_le_pow _ _ (by decide)
  have hnat_eq : 3 * chainAvoidingCount (2 * k) [{perm312, perm2314}, {perm312}] + 1 =
      7 * 4 ^ (k - 1) := by omega
  have hq := congrArg (Nat.cast (R := ℚ)) hnat_eq
  push_cast at hq
  linarith

/-- Odd-length natural-number enumeration for `(231, 1423 : 231)` and `(312, 2314 : 312)` when
`n = 2 * k + 1` (`1 ≤ k`). -/
theorem chainAvoidingCount_231_1423_eq_312_2314_two_mul_add_one {k : ℕ} (hk : 1 ≤ k) :
    chainAvoidingCount (2 * k + 1) [{perm231, perm1423}, {perm231}] =
        chainAvoidingCount (2 * k + 1) [{perm312, perm2314}, {perm312}] ∧
      chainAvoidingCount (2 * k + 1) [{perm312, perm2314}, {perm312}] =
        (14 * 4 ^ (k - 1) - 2) / 3 := by
  rw [chainAvoidingCount_231_eq_312, revComplement_perm1423]
  exact ⟨rfl, (chainAvoidingCount_312_2314_parity_pair hk).2⟩

/-- Odd-length rational enumeration for `(231, 1423 : 231)` and `(312, 2314 : 312)` when
`n = 2 * k + 1` (`1 ≤ k`). -/
theorem chainAvoidingCount_231_1423_eq_312_2314_two_mul_add_one_rat {k : ℕ} (hk : 1 ≤ k) :
    ((chainAvoidingCount (2 * k + 1) [{perm231, perm1423}, {perm231}] : ℕ) : ℚ) =
        ((chainAvoidingCount (2 * k + 1) [{perm312, perm2314}, {perm312}] : ℕ) : ℚ) ∧
      ((chainAvoidingCount (2 * k + 1) [{perm312, perm2314}, {perm312}] : ℕ) : ℚ) =
        (14 / 3 : ℚ) * 4 ^ (k - 1) - 2 / 3 := by
  obtain ⟨heq, hnat⟩ := chainAvoidingCount_231_1423_eq_312_2314_two_mul_add_one hk
  refine ⟨congrArg Nat.cast heq, ?_⟩
  have h3 := congrArg (3 * ·) hnat
  rw [Nat.mul_div_cancel' (three_dvd_fourteen_mul_four_pow_sub_two hk)] at h3
  have hpow : 1 ≤ 4 ^ (k - 1) := Nat.one_le_pow _ _ (by decide)
  have hnat_eq : 3 * chainAvoidingCount (2 * k + 1) [{perm312, perm2314}, {perm312}] + 2 =
      14 * 4 ^ (k - 1) := by omega
  have hq := congrArg (Nat.cast (R := ℚ)) hnat_eq
  push_cast at hq
  linarith

/-- Unified natural-number enumeration for `(231, 1423 : 231)` and `(312, 2314 : 312)` for all
`1 < n`. -/
theorem chainAvoidingCount_231_1423_eq_312_2314 {n : ℕ} (hn : 1 < n) :
    chainAvoidingCount n [{perm231, perm1423}, {perm231}] =
        chainAvoidingCount n [{perm312, perm2314}, {perm312}] ∧
      chainAvoidingCount n [{perm312, perm2314}, {perm312}] =
        if n % 2 = 0 then (7 * 4 ^ (n / 2 - 1) - 1) / 3
        else (14 * 4 ^ (n / 2 - 1) - 2) / 3 := by
  by_cases hpar : n % 2 = 0
  · have hn2 : n = 2 * (n / 2) := by omega
    have hres := chainAvoidingCount_231_1423_eq_312_2314_two_mul (by omega : 1 ≤ n / 2)
    rw [← hn2] at hres
    simpa only [hpar, ↓reduceIte] using hres
  · have hn2 : n = 2 * (n / 2) + 1 := by omega
    have hres := chainAvoidingCount_231_1423_eq_312_2314_two_mul_add_one (by omega : 1 ≤ n / 2)
    rw [← hn2] at hres
    simpa only [hpar, ↓reduceIte] using hres

/-- Unified rational enumeration for `(231, 1423 : 231)` and `(312, 2314 : 312)` for all `1 < n`.
-/
theorem chainAvoidingCount_231_1423_eq_312_2314_rat {n : ℕ} (hn : 1 < n) :
    ((chainAvoidingCount n [{perm231, perm1423}, {perm231}] : ℕ) : ℚ) =
        ((chainAvoidingCount n [{perm312, perm2314}, {perm312}] : ℕ) : ℚ) ∧
      ((chainAvoidingCount n [{perm312, perm2314}, {perm312}] : ℕ) : ℚ) =
        if n % 2 = 0 then (7 / 3 : ℚ) * 4 ^ (n / 2 - 1) - 1 / 3
        else (14 / 3 : ℚ) * 4 ^ (n / 2 - 1) - 2 / 3 := by
  by_cases hpar : n % 2 = 0
  · have hn2 : n = 2 * (n / 2) := by omega
    have hres := chainAvoidingCount_231_1423_eq_312_2314_two_mul_rat (by omega : 1 ≤ n / 2)
    rw [← hn2] at hres
    simpa only [hpar, ↓reduceIte] using hres
  · have hn2 : n = 2 * (n / 2) + 1 := by omega
    have hres := chainAvoidingCount_231_1423_eq_312_2314_two_mul_add_one_rat (by omega : 1 ≤ n / 2)
    rw [← hn2] at hres
    simpa only [hpar, ↓reduceIte] using hres

end Perm2314

/-! ### Strong `231`-avoidance with `1243` (equivalently `312` with `2134`) -/

section Perm2134

private lemma avoidsPattern_perm2134_directSum_iff_of_stronglyAvoids_last_zero {p m : ℕ}
    (hp : 1 ≤ p) {σ : Perm (Fin (p + 1))} (hσs : σ.StronglyAvoids perm312)
    (hσ0 : σ (Fin.last p) = 0) (μ : Perm (Fin m)) :
    (σ.directSum μ).AvoidsPattern perm2134 ↔ μ = Fin.revPerm := by
  constructor
  · intro hω
    rw [← avoidsPattern_perm12_iff_eq_revPerm]
    intro hc
    rw [containsPattern_iff_exists_orderEmbedding] at hc
    rcases hc with ⟨e, hiso⟩
    let k' := e ⟨0, by decide⟩
    let l' := e ⟨1, by decide⟩
    have hk'l' : k' < l' :=
      e.strictMono (by decide : (⟨0, by decide⟩ : Fin perm12.size) < ⟨1, by decide⟩)
    have hμkl : μ k' < μ l' := (hiso ⟨0, by decide⟩ ⟨1, by decide⟩).mpr (by decide)
    obtain ⟨hij, hjk, hkl, hji, hik, _⟩ := directSum_castAdd_crossing hp hσ0 μ hk'l'
    have hklv : (σ.directSum μ) (Fin.natAdd (p + 1) k') <
        (σ.directSum μ) (Fin.natAdd (p + 1) l') := by
      rw [directSum_apply_natAdd, directSum_apply_natAdd, Fin.natAdd_lt_natAdd_iff]
      exact hμkl
    exact (avoidsPattern_perm2134_iff (σ.directSum μ)).mp hω _ _ _ _ hij hjk hkl ⟨hji, hik, hklv⟩
  · rintro rfl
    obtain ⟨r, hr, _, hσeq⟩ := (stronglyAvoids_perm312_fin_last_eq_zero_iff hσ0).mp hσs
    have hσ213 : σ.AvoidsPattern perm213 := hσeq ▸ bonaSmithPerm_avoidsPattern_perm213 hr
    rw [avoidsPattern_perm2134_iff]
    rintro i j k l hij hjk hkl ⟨hji, hik, hklv⟩
    have hk_lt : k.val < p + 1 := by
      by_contra! hk_ge
      have hl_ge : p + 1 ≤ l.val := hk_ge.trans hkl.le
      rw [directSum_apply_ge σ Fin.revPerm hk_ge, directSum_apply_ge σ Fin.revPerm hl_ge,
        Fin.natAdd_lt_natAdd_iff, Fin.revPerm_apply, Fin.revPerm_apply, Fin.rev_lt_rev] at hklv
      have hklv' : l.val - (p + 1) < k.val - (p + 1) := hklv
      have hkl' : k.val < l.val := hkl
      omega
    have hi_lt : i.val < p + 1 := lt_trans (lt_trans hij hjk) hk_lt
    have hj_lt : j.val < p + 1 := lt_trans hjk hk_lt
    rw [directSum_apply_lt σ Fin.revPerm hj_lt, directSum_apply_lt σ Fin.revPerm hi_lt,
      (Fin.strictMono_castAdd m).lt_iff_lt] at hji
    rw [directSum_apply_lt σ Fin.revPerm hi_lt, directSum_apply_lt σ Fin.revPerm hk_lt,
      (Fin.strictMono_castAdd m).lt_iff_lt] at hik
    exact (avoidsPattern_perm213_iff σ).mp hσ213
      ⟨i.val, hi_lt⟩ ⟨j.val, hj_lt⟩ ⟨k.val, hk_lt⟩ hij hjk ⟨hji, hik⟩

private lemma chainAvoidingCount_312_2134_double_sum {n : ℕ} (hn : 1 ≤ n) :
    chainAvoidingCount n [{perm312, perm2134}, {perm312}] =
      1 + ∑ j ∈ Finset.Icc 1 n, ∑ i ∈ Finset.Icc 1 j, (i - Nat.ceil ((i : ℚ) / 2)) := by
  refine chainAvoidingCount_312_pair_double_sum_eq (by decide : 1 < perm2134.size)
    (fun {m} hm ↦ ?_) hn
  refine chainAvoidingCount_312_pair_telescopic_of_mid (by decide)
    (fun _ k hk _ _ ↦ bonaSmithPerm_avoidsPattern_perm2134 hk) (fun {l} p hp1 hplt ↦ ?_) hm
  exact chainAvoidingCountAt_312_pair_eq_of_snd_eq p hp1 perm2134 Fin.revPerm
    (fin_revPerm_stronglyAvoids_perm312 _) fun σ μ hσs hσ0 _ ↦
      avoidsPattern_perm2134_directSum_iff_of_stronglyAvoids_last_zero hp1 hσs hσ0 μ

/-- Even-length natural-number enumeration for `(231, 1243 : 231)` and `(312, 2134 : 312)`
when `n = 2 * k` (`1 ≤ k`). -/
theorem chainAvoidingCount_231_1243_eq_312_2134_two_mul (k : ℕ) (hk : 1 ≤ k) :
    chainAvoidingCount (2 * k) [{perm231, perm1243}, {perm231}] =
        chainAvoidingCount (2 * k) [{perm312, perm2134}, {perm312}] ∧
      chainAvoidingCount (2 * k) [{perm312, perm2134}, {perm312}] =
        (4 * k ^ 3 + 3 * k ^ 2 - k) / 6 + 1 :=
  (chainAvoidingCount_231_eq_of_double_sum revComplement_perm1243
    chainAvoidingCount_312_2134_double_sum).1 k hk

/-- Even-length rational enumeration for `(231, 1243 : 231)` and `(312, 2134 : 312)` when
`n = 2 * k` (`1 ≤ k`). -/
theorem chainAvoidingCount_231_1243_eq_312_2134_two_mul_rat (k : ℕ) (hk : 1 ≤ k) :
    ((chainAvoidingCount (2 * k) [{perm231, perm1243}, {perm231}] : ℕ) : ℚ) =
        ((chainAvoidingCount (2 * k) [{perm312, perm2134}, {perm312}] : ℕ) : ℚ) ∧
      ((chainAvoidingCount (2 * k) [{perm312, perm2134}, {perm312}] : ℕ) : ℚ) =
        (4 * (k : ℚ) ^ 3 + 3 * (k : ℚ) ^ 2 - k) / 6 + 1 :=
  (chainAvoidingCount_231_eq_of_double_sum revComplement_perm1243
    chainAvoidingCount_312_2134_double_sum).2.1 k hk

/-- Odd-length natural-number enumeration for `(231, 1243 : 231)` and `(312, 2134 : 312)` when
`n = 2 * k + 1`. -/
theorem chainAvoidingCount_231_1243_eq_312_2134_two_mul_add_one (k : ℕ) :
    chainAvoidingCount (2 * k + 1) [{perm231, perm1243}, {perm231}] =
        chainAvoidingCount (2 * k + 1) [{perm312, perm2134}, {perm312}] ∧
      chainAvoidingCount (2 * k + 1) [{perm312, perm2134}, {perm312}] =
        (4 * k ^ 3 + 9 * k ^ 2 + 5 * k) / 6 + 1 :=
  (chainAvoidingCount_231_eq_of_double_sum revComplement_perm1243
    chainAvoidingCount_312_2134_double_sum).2.2.1 k

/-- Odd-length rational enumeration for `(231, 1243 : 231)` and `(312, 2134 : 312)` when
`n = 2 * k + 1`. -/
theorem chainAvoidingCount_231_1243_eq_312_2134_two_mul_add_one_rat (k : ℕ) :
    ((chainAvoidingCount (2 * k + 1) [{perm231, perm1243}, {perm231}] : ℕ) : ℚ) =
        ((chainAvoidingCount (2 * k + 1) [{perm312, perm2134}, {perm312}] : ℕ) : ℚ) ∧
      ((chainAvoidingCount (2 * k + 1) [{perm312, perm2134}, {perm312}] : ℕ) : ℚ) =
        (4 * (k : ℚ) ^ 3 + 9 * (k : ℚ) ^ 2 + 5 * k) / 6 + 1 :=
  (chainAvoidingCount_231_eq_of_double_sum revComplement_perm1243
    chainAvoidingCount_312_2134_double_sum).2.2.2 k

/-- Unified natural-number enumeration for `(231, 1243 : 231)` and `(312, 2134 : 312)` for all
`1 ≤ n`. -/
theorem chainAvoidingCount_231_1243_eq_312_2134 {n : ℕ} (hn : 1 ≤ n) :
    chainAvoidingCount n [{perm231, perm1243}, {perm231}] =
        chainAvoidingCount n [{perm312, perm2134}, {perm312}] ∧
      chainAvoidingCount n [{perm312, perm2134}, {perm312}] =
        if n % 2 = 0 then (4 * (n / 2) ^ 3 + 3 * (n / 2) ^ 2 - n / 2) / 6 + 1
        else (4 * (n / 2) ^ 3 + 9 * (n / 2) ^ 2 + 5 * (n / 2)) / 6 + 1 :=
  (chainAvoidingCount_231_eq_unified_of_double_sum revComplement_perm1243
    chainAvoidingCount_312_2134_double_sum).1 hn

/-- Unified rational enumeration for `(231, 1243 : 231)` and `(312, 2134 : 312)` for all `1 ≤ n`.
-/
theorem chainAvoidingCount_231_1243_eq_312_2134_rat {n : ℕ} (hn : 1 ≤ n) :
    ((chainAvoidingCount n [{perm231, perm1243}, {perm231}] : ℕ) : ℚ) =
        ((chainAvoidingCount n [{perm312, perm2134}, {perm312}] : ℕ) : ℚ) ∧
      ((chainAvoidingCount n [{perm312, perm2134}, {perm312}] : ℕ) : ℚ) =
        if n % 2 = 0 then
          (4 * ((n / 2 : ℕ) : ℚ) ^ 3 + 3 * ((n / 2 : ℕ) : ℚ) ^ 2 - ((n / 2 : ℕ) : ℚ)) / 6 + 1
        else
          (4 * ((n / 2 : ℕ) : ℚ) ^ 3 + 9 * ((n / 2 : ℕ) : ℚ) ^ 2 +
            5 * ((n / 2 : ℕ) : ℚ)) / 6 + 1 :=
  (chainAvoidingCount_231_eq_unified_of_double_sum revComplement_perm1243
    chainAvoidingCount_312_2134_double_sum).2 hn

end Perm2134

/-! ### Strong `231`-avoidance and `312`-avoidance with `2143` -/

section Perm2143

private lemma avoidsPattern_perm2143_directSum_iff_of_stronglyAvoids_last_zero {p m : ℕ}
    (hp : 1 ≤ p) {σ : Perm (Fin (p + 1))} (hσs : σ.StronglyAvoids perm312)
    (hσ0 : σ (Fin.last p) = 0) (μ : Perm (Fin m)) :
    (σ.directSum μ).AvoidsPattern perm2143 ↔ μ = 1 := by
  constructor
  · intro hω
    rw [← avoidsPattern_perm21_iff_eq_one]
    intro hc
    rw [containsPattern_iff_exists_orderEmbedding] at hc
    rcases hc with ⟨e, hiso⟩
    let k' := e ⟨0, by decide⟩
    let l' := e ⟨1, by decide⟩
    have hk'l' : k' < l' :=
      e.strictMono (by decide : (⟨0, by decide⟩ : Fin perm21.size) < ⟨1, by decide⟩)
    have hμlk : μ l' < μ k' := (hiso ⟨1, by decide⟩ ⟨0, by decide⟩).mpr (by decide)
    obtain ⟨hij, hjk, hkl, hji, _, hil⟩ := directSum_castAdd_crossing hp hσ0 μ hk'l'
    have hlkv : (σ.directSum μ) (Fin.natAdd (p + 1) l') <
        (σ.directSum μ) (Fin.natAdd (p + 1) k') := by
      rw [directSum_apply_natAdd, directSum_apply_natAdd, Fin.natAdd_lt_natAdd_iff]
      exact hμlk
    exact (avoidsPattern_perm2143_iff (σ.directSum μ)).mp hω _ _ _ _ hij hjk hkl ⟨hji, hil, hlkv⟩
  · rintro rfl
    obtain ⟨r, hr, _, hσeq⟩ := (stronglyAvoids_perm312_fin_last_eq_zero_iff hσ0).mp hσs
    have hσ2143 : σ.AvoidsPattern perm2143 := hσeq ▸ bonaSmithPerm_avoidsPattern_perm2143 hr
    rw [avoidsPattern_perm2143_iff]
    rintro i j k l hij hjk hkl ⟨hji, hil, hlkv⟩
    have hl_lt : l.val < p + 1 := by
      by_contra! hl_ge
      by_cases hk_ge : p + 1 ≤ k.val
      · rw [directSum_apply_ge σ (1 : Perm (Fin m)) hl_ge,
          directSum_apply_ge σ (1 : Perm (Fin m)) hk_ge, Fin.natAdd_lt_natAdd_iff] at hlkv
        have hlkv' : l.val - (p + 1) < k.val - (p + 1) := hlkv
        have hkl' : k.val < l.val := hkl
        omega
      · have hk_lt : k.val < p + 1 := not_le.mp hk_ge
        rw [directSum_apply_ge σ (1 : Perm (Fin m)) hl_ge,
          directSum_apply_lt σ (1 : Perm (Fin m)) hk_lt] at hlkv
        have h1 := (σ ⟨k.val, hk_lt⟩).isLt
        have hlt : ((Fin.natAdd (p + 1) ((1 : Perm (Fin m)) ⟨l.val - (p + 1), by omega⟩)).val) <
            (Fin.castAdd m (σ ⟨k.val, hk_lt⟩)).val := hlkv
        simp only [Fin.val_natAdd, Fin.val_castAdd] at hlt
        omega
    have hi_lt : i.val < p + 1 := lt_trans (lt_trans (lt_trans hij hjk) hkl) hl_lt
    have hj_lt : j.val < p + 1 := lt_trans (lt_trans hjk hkl) hl_lt
    have hk_lt : k.val < p + 1 := lt_trans hkl hl_lt
    rw [directSum_apply_lt σ (1 : Perm (Fin m)) hj_lt,
      directSum_apply_lt σ (1 : Perm (Fin m)) hi_lt,
      (Fin.strictMono_castAdd m).lt_iff_lt] at hji
    rw [directSum_apply_lt σ (1 : Perm (Fin m)) hi_lt,
      directSum_apply_lt σ (1 : Perm (Fin m)) hl_lt,
      (Fin.strictMono_castAdd m).lt_iff_lt] at hil
    rw [directSum_apply_lt σ (1 : Perm (Fin m)) hl_lt,
      directSum_apply_lt σ (1 : Perm (Fin m)) hk_lt,
      (Fin.strictMono_castAdd m).lt_iff_lt] at hlkv
    exact (avoidsPattern_perm2143_iff σ).mp hσ2143
      ⟨i.val, hi_lt⟩ ⟨j.val, hj_lt⟩ ⟨k.val, hk_lt⟩ ⟨l.val, hl_lt⟩ hij hjk hkl ⟨hji, hil, hlkv⟩

private lemma chainAvoidingCount_312_2143_double_sum {n : ℕ} (hn : 1 ≤ n) :
    chainAvoidingCount n [{perm312, perm2143}, {perm312}] =
      1 + ∑ j ∈ Finset.Icc 1 n, ∑ i ∈ Finset.Icc 1 j, (i - Nat.ceil ((i : ℚ) / 2)) := by
  refine chainAvoidingCount_312_pair_double_sum_eq (by decide : 1 < perm2143.size)
    (fun {m} hm ↦ ?_) hn
  refine chainAvoidingCount_312_pair_telescopic_of_mid (by decide)
    (fun _ k hk _ _ ↦ bonaSmithPerm_avoidsPattern_perm2143 hk) (fun {l} p hp1 hplt ↦ ?_) hm
  exact chainAvoidingCountAt_312_pair_eq_of_snd_eq p hp1 perm2143 1
    (one_stronglyAvoids_perm312 _) fun σ μ hσs hσ0 _ ↦
      avoidsPattern_perm2143_directSum_iff_of_stronglyAvoids_last_zero hp1 hσs hσ0 μ

/-- Even-length natural-number enumeration for `(231, 2143 : 231)` and `(312, 2143 : 312)`
when `n = 2 * k` (`1 ≤ k`). -/
theorem chainAvoidingCount_231_2143_eq_312_2143_two_mul (k : ℕ) (hk : 1 ≤ k) :
    chainAvoidingCount (2 * k) [{perm231, perm2143}, {perm231}] =
        chainAvoidingCount (2 * k) [{perm312, perm2143}, {perm312}] ∧
      chainAvoidingCount (2 * k) [{perm312, perm2143}, {perm312}] =
        (4 * k ^ 3 + 3 * k ^ 2 - k) / 6 + 1 :=
  (chainAvoidingCount_231_eq_of_double_sum revComplement_perm2143
    chainAvoidingCount_312_2143_double_sum).1 k hk

/-- Even-length rational enumeration for `(231, 2143 : 231)` and `(312, 2143 : 312)` when
`n = 2 * k` (`1 ≤ k`). -/
theorem chainAvoidingCount_231_2143_eq_312_2143_two_mul_rat (k : ℕ) (hk : 1 ≤ k) :
    ((chainAvoidingCount (2 * k) [{perm231, perm2143}, {perm231}] : ℕ) : ℚ) =
        ((chainAvoidingCount (2 * k) [{perm312, perm2143}, {perm312}] : ℕ) : ℚ) ∧
      ((chainAvoidingCount (2 * k) [{perm312, perm2143}, {perm312}] : ℕ) : ℚ) =
        (4 * (k : ℚ) ^ 3 + 3 * (k : ℚ) ^ 2 - k) / 6 + 1 :=
  (chainAvoidingCount_231_eq_of_double_sum revComplement_perm2143
    chainAvoidingCount_312_2143_double_sum).2.1 k hk

/-- Odd-length natural-number enumeration for `(231, 2143 : 231)` and `(312, 2143 : 312)` when
`n = 2 * k + 1`. -/
theorem chainAvoidingCount_231_2143_eq_312_2143_two_mul_add_one (k : ℕ) :
    chainAvoidingCount (2 * k + 1) [{perm231, perm2143}, {perm231}] =
        chainAvoidingCount (2 * k + 1) [{perm312, perm2143}, {perm312}] ∧
      chainAvoidingCount (2 * k + 1) [{perm312, perm2143}, {perm312}] =
        (4 * k ^ 3 + 9 * k ^ 2 + 5 * k) / 6 + 1 :=
  (chainAvoidingCount_231_eq_of_double_sum revComplement_perm2143
    chainAvoidingCount_312_2143_double_sum).2.2.1 k

/-- Odd-length rational enumeration for `(231, 2143 : 231)` and `(312, 2143 : 312)` when
`n = 2 * k + 1`. -/
theorem chainAvoidingCount_231_2143_eq_312_2143_two_mul_add_one_rat (k : ℕ) :
    ((chainAvoidingCount (2 * k + 1) [{perm231, perm2143}, {perm231}] : ℕ) : ℚ) =
        ((chainAvoidingCount (2 * k + 1) [{perm312, perm2143}, {perm312}] : ℕ) : ℚ) ∧
      ((chainAvoidingCount (2 * k + 1) [{perm312, perm2143}, {perm312}] : ℕ) : ℚ) =
        (4 * (k : ℚ) ^ 3 + 9 * (k : ℚ) ^ 2 + 5 * k) / 6 + 1 :=
  (chainAvoidingCount_231_eq_of_double_sum revComplement_perm2143
    chainAvoidingCount_312_2143_double_sum).2.2.2 k

/-- Unified natural-number enumeration for `(231, 2143 : 231)` and `(312, 2143 : 312)` for all
`1 ≤ n`. -/
theorem chainAvoidingCount_231_2143_eq_312_2143 {n : ℕ} (hn : 1 ≤ n) :
    chainAvoidingCount n [{perm231, perm2143}, {perm231}] =
        chainAvoidingCount n [{perm312, perm2143}, {perm312}] ∧
      chainAvoidingCount n [{perm312, perm2143}, {perm312}] =
        if n % 2 = 0 then (4 * (n / 2) ^ 3 + 3 * (n / 2) ^ 2 - n / 2) / 6 + 1
        else (4 * (n / 2) ^ 3 + 9 * (n / 2) ^ 2 + 5 * (n / 2)) / 6 + 1 :=
  (chainAvoidingCount_231_eq_unified_of_double_sum revComplement_perm2143
    chainAvoidingCount_312_2143_double_sum).1 hn

/-- Unified rational enumeration for `(231, 2143 : 231)` and `(312, 2143 : 312)` for all `1 ≤ n`.
-/
theorem chainAvoidingCount_231_2143_eq_312_2143_rat {n : ℕ} (hn : 1 ≤ n) :
    ((chainAvoidingCount n [{perm231, perm2143}, {perm231}] : ℕ) : ℚ) =
        ((chainAvoidingCount n [{perm312, perm2143}, {perm312}] : ℕ) : ℚ) ∧
      ((chainAvoidingCount n [{perm312, perm2143}, {perm312}] : ℕ) : ℚ) =
        if n % 2 = 0 then
          (4 * ((n / 2 : ℕ) : ℚ) ^ 3 + 3 * ((n / 2 : ℕ) : ℚ) ^ 2 - ((n / 2 : ℕ) : ℚ)) / 6 + 1
        else
          (4 * ((n / 2 : ℕ) : ℚ) ^ 3 + 9 * ((n / 2 : ℕ) : ℚ) ^ 2 +
            5 * ((n / 2 : ℕ) : ℚ)) / 6 + 1 :=
  (chainAvoidingCount_231_eq_unified_of_double_sum revComplement_perm2143
    chainAvoidingCount_312_2143_double_sum).2 hn

end Perm2143

end Papers.arxiv_2404_01597
