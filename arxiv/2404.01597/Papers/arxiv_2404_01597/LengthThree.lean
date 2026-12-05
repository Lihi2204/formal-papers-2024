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

public import Mathlib.Data.Nat.Fib.Basic
public import Papers.arxiv_2404_01597.Preliminaries

/-!
# Length-Three Pattern Avoidance in Strongly 312- and 231-Avoiding Permutations

Exact enumeration of `c_n(231, τ₁ : 231) = c_n(312, τ₂ : 312)` for all reverse-complement pairs
`(τ₁, τ₂)` of length-3 permutation patterns (`123`, `321`, `132`/`213`, `312`/`231`, and
`213`/`132`), obtained via reverse-complement symmetry, block decomposition of `312`-avoiding
permutations at `ω p = 0`, and the Bóna–Smith characterization of strongly `312`-avoiding
permutations ending in `0`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2404_01597`:
- **Pattern `123` (repaired enumeration and discrepancy witnesses)**:
  `chainAvoidingCount_231_123_eq`, `chainAvoidingCount_312_123_one`,
  `chainAvoidingCount_312_123_two`, `chainAvoidingCount_312_123_three`,
  `chainAvoidingCountAt_312_123_lt_sub_one`, `chainAvoidingCountAt_312_123_last_of_four_le`,
  `chainAvoidingCount_312_123_of_four_le`, `chainAvoidingCount_231_and_312_123_of_four_le`,
  `chainAvoidingCount_231_and_312_123_of_three_le`,
  `exists_ge_three_chainAvoidingCount_123_ne_two_mul_sub_three`,
  `chainAvoidingCountAt_312_123_proof_step_counterexample_at_five`.
- **Pattern `321` (Fibonacci enumeration)**:
  `chainAvoidingCount_231_321_eq`, `chainAvoidingCount_312_321_eq_fib`,
  `chainAvoidingCount_231_and_312_321_eq_fib`.
- **Patterns `132` and `213`**:
  `chainAvoidingCount_231_132_eq`, `chainAvoidingCount_231_132_eq_312_213`,
  `chainAvoidingCount_231_132_eq_312_213_two_mul`,
  `chainAvoidingCount_231_132_eq_312_213_two_mul_add_one`.
- **Patterns `312` and `231` (powers of `2`)**:
  `chainAvoidingCount_231_312_eq`, `chainAvoidingCount_231_312_eq_312_231`.
- **Patterns `213` and `132`**:
  `chainAvoidingCount_231_213_eq`, `chainAvoidingCount_231_213_eq_312_132`,
  `chainAvoidingCount_231_213_eq_312_132_two_mul`,
  `chainAvoidingCount_231_213_eq_312_132_two_mul_add_one`,
  `chainAvoidingCount_312_132_eq_312_213`.

## Source correspondence

Corresponds to Section 3 (and rows 1–5 of the summary table in Section 1) of J. Pan and P. Guo,
*On the permutations that strongly avoid the pattern 312 or 231* (`arXiv:2404.01597v1`):
- `\label{pan3-1}` (and Table row 1, `τ₁ = 123, τ₂ = 123`):
  `chainAvoidingCount_231_123_eq`, `chainAvoidingCount_312_123_one`,
  `chainAvoidingCount_312_123_two`, `chainAvoidingCount_312_123_three`,
  `chainAvoidingCount_312_123_of_four_le`, `chainAvoidingCount_231_and_312_123_of_four_le`,
  `chainAvoidingCount_231_and_312_123_of_three_le`.
- `\label{pan3-2}` (and Table row 2, `τ₁ = 321, τ₂ = 321`, where the source's `F_n` with `F₁ = 1`,
  `F₂ = 2`, `F₃ = 3` equals `Nat.fib (n + 1)`):
  `chainAvoidingCount_231_321_eq`, `chainAvoidingCount_312_321_eq_fib`,
  `chainAvoidingCount_231_and_312_321_eq_fib`.
- `\label{pan3-3}` (and Table row 3, `τ₁ = 132, τ₂ = 213`):
  `chainAvoidingCount_231_132_eq`, `chainAvoidingCount_231_132_eq_312_213`,
  `chainAvoidingCount_231_132_eq_312_213_two_mul`,
  `chainAvoidingCount_231_132_eq_312_213_two_mul_add_one`.
- `\label{pan3-4}` (and Table row 4, `τ₁ = 312, τ₂ = 231`):
  `chainAvoidingCount_231_312_eq`, `chainAvoidingCount_231_312_eq_312_231`.
- `\label{pan3-5}` (and Table row 5, `τ₁ = 213, τ₂ = 132`):
  `chainAvoidingCount_231_213_eq`, `chainAvoidingCount_231_213_eq_312_132`,
  `chainAvoidingCount_231_213_eq_312_132_two_mul`,
  `chainAvoidingCount_231_213_eq_312_132_two_mul_add_one`,
  `chainAvoidingCount_312_132_eq_312_213`.

## Formalization Notes

- **Statement discrepancy in `\label{pan3-1}` (`arXiv:2404.01597v1`, `main.tex:195,293-295`)**:
  the paper states `c_n(231, 123 : 231) = c_n(312, 123 : 312) = 2 * n - 3` for all `n ≥ 3`.
  While this holds for `n = 3` (`3`) and `n = 4` (`5`), for every `n ≥ 4` the exact value is
  `n + 1`, which differs from `2 * n - 3` for all `n ≥ 5` (witnessed at `n = 5`, where both
  counts equal `6 ≠ 7`, in `exists_ge_three_chainAvoidingCount_123_ne_two_mul_sub_three`).
- **Proof-step discrepancy in `\label{pan3-1}` (`arXiv:2404.01597v1`, `main.tex:298`)**:
  for `2 < i ≤ n - 1` (in 1-based indexing), the proof states that `π ∈ C_n^(i)(312, 123 : 312)`
  iff `π = σ ⊕ δ_{n - i}` with `σ ∈ C_i^(i)(312, 123 : 312)`, concluding `c_n^(i) = 2` for
  `3 < i ≤ n - 1`. When `σ` contains `12` (i.e., `σ ≠ δ_i`), appending any element of `δ_{n - i}`
  creates an occurrence of `123`; hence `c_n^(i) = 1` for all `1 ≤ i ≤ n - 1`. At `n = 5` and
  `i = 4` (0-based index `3`), `σ = 3421 = bonaSmithPerm 4 2` belongs to
  `C_4^(4)(312, 123 : 312)` and `δ_1 = 1`, yet `σ ⊕ 1 = 34215` contains `123` and
  `c_5^(4)(312, 123 : 312) = 1` (`chainAvoidingCountAt_312_123_proof_step_counterexample_at_five`).
-/

public section

namespace Papers.arxiv_2404_01597

open Equiv Equiv.Perm PatternPerm

private lemma exists_lt_of_ne_revPerm {l : ℕ} {σ : Perm (Fin l)} (h : σ ≠ Fin.revPerm) :
    ∃ i j : Fin l, i < j ∧ σ i < σ j := by
  have hc : σ.ContainsPattern perm12 := by
    by_contra hna
    exact h ((avoidsPattern_perm12_iff_eq_revPerm σ).mp hna)
  rw [containsPattern_iff_exists_orderEmbedding] at hc
  rcases hc with ⟨e, hiso⟩
  exact ⟨e ⟨0, by decide⟩, e ⟨1, by decide⟩, e.strictMono (by decide),
    (hiso ⟨0, by decide⟩ ⟨1, by decide⟩).mpr (by decide)⟩

private lemma exists_inv_of_ne_one {m : ℕ} {μ : Perm (Fin m)} (h : μ ≠ 1) :
    ∃ j k : Fin m, j < k ∧ μ k < μ j := by
  have hc : μ.ContainsPattern perm21 := by
    by_contra hna
    exact h ((avoidsPattern_perm21_iff_eq_one μ).mp hna)
  rw [containsPattern_iff_exists_orderEmbedding] at hc
  rcases hc with ⟨e, hiso⟩
  exact ⟨e ⟨0, by decide⟩, e ⟨1, by decide⟩, e.strictMono (by decide),
    (hiso ⟨1, by decide⟩ ⟨0, by decide⟩).mpr (by decide)⟩

private lemma avoidsPattern_directSum_subsingleton_right {l r : ℕ} (hr : r = 0)
    (σ : Perm (Fin l)) (μ : Perm (Fin r)) (π : PatternPerm) :
    (σ.directSum μ).AvoidsPattern π ↔ σ.AvoidsPattern π := by
  subst hr
  exact avoidsPattern_directSum_fin_zero_right σ μ π

private lemma perm_fin_eq_one_of_eq_zero {r : ℕ} (hr : r = 0) (μ : Perm (Fin r)) : μ = 1 := by
  subst hr
  exact Subsingleton.elim μ 1

private lemma fin_revPerm_last_eq_zero (m : ℕ) :
    (Fin.revPerm : Perm (Fin (m + 1))) (Fin.last m) = 0 := by
  ext
  simp [Fin.revPerm_apply]

/-! ### Pattern 123 -/

section Pattern123

private lemma avoidsPattern_perm123_directSum_iff {l m : ℕ} (hl : 0 < l) (hm : 0 < m)
    (σ : Perm (Fin l)) (μ : Perm (Fin m)) :
    (σ.directSum μ).AvoidsPattern perm123 ↔ σ = Fin.revPerm ∧ μ = Fin.revPerm := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · by_contra hne
      obtain ⟨i, j, hij, hval⟩ := exists_lt_of_ne_revPerm hne
      let k : Fin m := ⟨0, hm⟩
      have hij' : Fin.castAdd m i < Fin.castAdd m j := (Fin.strictMono_castAdd m).lt_iff_lt.mpr hij
      have hjk' : Fin.castAdd m j < Fin.natAdd l k := Fin.lt_def.mpr (by simp; omega)
      have hv1 : (σ.directSum μ) (Fin.castAdd m i) < (σ.directSum μ) (Fin.castAdd m j) := by
        rw [directSum_apply_castAdd, directSum_apply_castAdd, (Fin.strictMono_castAdd m).lt_iff_lt]
        exact hval
      have hv2 : (σ.directSum μ) (Fin.castAdd m j) < (σ.directSum μ) (Fin.natAdd l k) := by
        rw [directSum_apply_castAdd, directSum_apply_natAdd]
        exact Fin.lt_def.mpr (by simp; have := (σ j).isLt; omega)
      exact (avoidsPattern_perm123_iff _).mp h _ _ _ hij' hjk' ⟨hv1, hv2⟩
    · by_contra hne
      obtain ⟨j, k, hjk, hval⟩ := exists_lt_of_ne_revPerm hne
      let i : Fin l := ⟨0, hl⟩
      have hij' : Fin.castAdd m i < Fin.natAdd l j := Fin.lt_def.mpr (by simp; omega)
      have hjk' : Fin.natAdd l j < Fin.natAdd l k := by simpa using hjk
      have hv1 : (σ.directSum μ) (Fin.castAdd m i) < (σ.directSum μ) (Fin.natAdd l j) := by
        rw [directSum_apply_castAdd, directSum_apply_natAdd]
        exact Fin.lt_def.mpr (by simp; have := (σ i).isLt; omega)
      have hv2 : (σ.directSum μ) (Fin.natAdd l j) < (σ.directSum μ) (Fin.natAdd l k) := by
        rw [directSum_apply_natAdd, directSum_apply_natAdd, Fin.natAdd_lt_natAdd_iff]
        exact hval
      exact (avoidsPattern_perm123_iff _).mp h _ _ _ hij' hjk' ⟨hv1, hv2⟩
  · rintro ⟨rfl, rfl⟩
    rw [avoidsPattern_perm123_iff]
    rintro i j k hij hjk ⟨hvi, hvj⟩
    by_cases hj : j.val < l
    · have hi : i.val < l := lt_trans hij hj
      rw [directSum_apply_lt _ _ hi, directSum_apply_lt _ _ hj, Fin.lt_def,
        Fin.val_castAdd, Fin.val_castAdd, Fin.revPerm_apply, Fin.revPerm_apply,
        Fin.val_rev, Fin.val_rev] at hvi
      dsimp only at hvi
      have hijv : i.val < j.val := hij
      omega
    · have hjge : l ≤ j.val := le_of_not_gt hj
      have hkge : l ≤ k.val := hjge.trans (le_of_lt hjk)
      rw [directSum_apply_ge _ _ hjge, directSum_apply_ge _ _ hkge, Fin.lt_def,
        Fin.val_natAdd, Fin.val_natAdd, Fin.revPerm_apply, Fin.revPerm_apply,
        Fin.val_rev, Fin.val_rev] at hvj
      dsimp only at hvj
      have hjkv : j.val < k.val := hjk
      omega

/-- Reverse-complement symmetry equates `(231, 123 : 231)` and `(312, 123 : 312)` chain avoidance
for all `n`. -/
theorem chainAvoidingCount_231_123_eq (n : ℕ) :
    chainAvoidingCount n [{perm231, perm123}, {perm231}] =
      chainAvoidingCount n [{perm312, perm123}, {perm312}] := by
  simpa only [revComplement_perm123] using chainAvoidingCount_231_eq_312 n perm123

/-- At `n = 1`, there is `1` permutation avoiding `123` and strongly avoiding `312`. -/
theorem chainAvoidingCount_312_123_one :
    chainAvoidingCount 1 [{perm312, perm123}, {perm312}] = 1 :=
  chainAvoidingCount_one_pair (by decide)

/-- At `n = 2`, there are `2` permutations avoiding `123` and strongly avoiding `312`. -/
theorem chainAvoidingCount_312_123_two :
    chainAvoidingCount 2 [{perm312, perm123}, {perm312}] = 2 := by
  decide

/-- At `n = 3`, there are `3` permutations avoiding `123` and strongly avoiding `312`. -/
theorem chainAvoidingCount_312_123_three :
    chainAvoidingCount 3 [{perm312, perm123}, {perm312}] = 3 := by
  decide

/-- For every `p : Fin n` with `p.val < n - 1`, there is a unique permutation in
`chainAvoidingSetAt n p [{perm312, perm123}, {perm312}]` (namely `δ_{p+1} ⊕ δ_{n-1-p}`). -/
theorem chainAvoidingCountAt_312_123_lt_sub_one {n : ℕ} {p : Fin n} (hp : p.val < n - 1) :
    chainAvoidingCountAt n p [{perm312, perm123}, {perm312}] = 1 := by
  rw [chainAvoidingCountAt_312_pair_eq_card p perm123, Finset.card_eq_one]
  refine ⟨(⟨Fin.revPerm, fin_revPerm_stronglyAvoids_perm312 _, fin_revPerm_last_eq_zero p.val⟩,
    ⟨Fin.revPerm, fin_revPerm_stronglyAvoids_perm312 _⟩), ?_⟩
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  rw [avoidsPattern_perm123_directSum_iff (Nat.succ_pos p.val) (by omega)]
  constructor
  · rintro ⟨h1, h2⟩
    exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
  · rintro rfl
    exact ⟨rfl, rfl⟩

/-- For `n ≥ 4`, there are `2` permutations in
`chainAvoidingSetAt n ⟨n - 1, _⟩ [{perm312, perm123}, {perm312}]`
(namely `bonaSmithPerm n (n - 2)` and `bonaSmithPerm n (n - 1)`). -/
theorem chainAvoidingCountAt_312_123_last_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    chainAvoidingCountAt n ⟨n - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩
      [{perm312, perm123}, {perm312}] = 2 := by
  obtain ⟨m, hmn⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  subst hmn
  have hm3 : 3 ≤ m := by omega
  have hp_eq : (⟨(m + 1) - 1, Nat.sub_lt (Nat.succ_pos m) Nat.zero_lt_one⟩ : Fin (m + 1)) =
      Fin.last m := Fin.ext rfl
  rw [hp_eq, chainAvoidingCountAt_312_pair_eq_card (Fin.last m) perm123]
  simp only [Fin.val_last]
  have hm0 : m + 1 - 1 - m = 0 := Nat.sub_self m
  have hcard2 : ({m - 1, m} : Finset ℕ).card = 2 :=
    Finset.card_pair (by omega : m - 1 ≠ m)
  rw [← hcard2]
  symm
  refine Finset.card_bij
    (fun k hk ↦
      let hkn : k ≤ m + 1 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        omega
      let hn2k : m + 1 ≤ 2 * k := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl <;> omega
      let hk1 : 1 ≤ k := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        omega
      (⟨bonaSmithPerm (m + 1) k hkn,
        ⟨bonaSmithPerm_avoidsPattern_perm312 hkn,
          bonaSmithPerm_sq_avoidsPattern_perm312 hkn hn2k⟩,
        bonaSmithPerm_fin_last_eq_zero hk1 hkn⟩,
       ⟨1, one_stronglyAvoids_perm312 _⟩)) ?_ ?_ ?_
  · intro k hk
    have hkn : k ≤ m + 1 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      omega
    have hksub : m + 1 - k ≤ 2 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl <;> omega
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [avoidsPattern_directSum_subsingleton_right hm0]
    exact (bonaSmithPerm_avoidsPattern_perm123_iff hkn).mpr hksub
  · intro k₁ hk₁ k₂ hk₂ heq
    have hk₁_le : k₁ ≤ m + 1 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk₁
      omega
    have hk₂_le : k₂ ≤ m + 1 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk₂
      omega
    have hk₁_lt : k₁ < m + 1 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk₁
      omega
    have hk₂_lt : k₂ < m + 1 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk₂
      omega
    exact bonaSmithPerm_injective_on (hk₁ := hk₁_le) (hk₂ := hk₂_le) hk₁_lt hk₂_lt
      (congrArg (fun z ↦ z.1.1) heq)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [avoidsPattern_directSum_subsingleton_right hm0] at hx
    obtain ⟨k, hk, hn2k, hσ⟩ := (stronglyAvoids_perm312_fin_last_eq_zero_iff x.1.2.2).mp x.1.2.1
    have hksub : m + 1 - k ≤ 2 := by
      have hx' := hx
      rw [hσ, bonaSmithPerm_avoidsPattern_perm123_iff hk] at hx'
      exact hx'
    have hμ1 : x.2 = ⟨1, one_stronglyAvoids_perm312 _⟩ :=
      Subtype.ext (perm_fin_eq_one_of_eq_zero hm0 x.2.1)
    by_cases hk_lt : k < m + 1
    · have hk_mem : k ∈ ({m - 1, m} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      refine ⟨k, hk_mem, Prod.ext (Subtype.ext hσ.symm) hμ1.symm⟩
    · have hkm : k = m + 1 := by omega
      subst hkm
      have hrev : bonaSmithPerm (m + 1) m (Nat.le_succ m) = x.1.1 := by
        have hsub := bonaSmithPerm_sub_one_eq_revPerm (by omega : 0 < m + 1)
        simp only [Nat.add_sub_cancel] at hsub
        rw [hσ, bonaSmithPerm_n_eq_revPerm, hsub]
      exact ⟨m, Finset.mem_insert_of_mem (Finset.mem_singleton_self m),
        Prod.ext (Subtype.ext hrev) hμ1.symm⟩

/-- For `n ≥ 4`, the number of permutations on `Fin n` avoiding `123` and strongly avoiding `312`
equals `n + 1`. -/
theorem chainAvoidingCount_312_123_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    chainAvoidingCount n [{perm312, perm123}, {perm312}] = n + 1 := by
  have hpos : 0 < n := by omega
  rw [← sum_chainAvoidingCountAt_eq_chainAvoidingCount hpos]
  let last : Fin n := ⟨n - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last),
    chainAvoidingCountAt_312_123_last_of_four_le hn]
  have hrest : ∑ p ∈ Finset.univ.erase last,
      chainAvoidingCountAt n p [{perm312, perm123}, {perm312}] =
      ∑ _p ∈ Finset.univ.erase last, 1 := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hp
    have hpv : p.val < n - 1 :=
      lt_of_le_of_ne (Nat.le_pred_of_lt p.isLt) fun hv ↦ hp (Fin.ext hv)
    exact chainAvoidingCountAt_312_123_lt_sub_one hpv
  rw [hrest, Finset.sum_const, smul_eq_mul, mul_one,
    Finset.card_erase_of_mem (Finset.mem_univ last), Finset.card_univ, Fintype.card_fin]
  omega

/-- For `n ≥ 4`, both `(231, 123 : 231)` and `(312, 123 : 312)` chain-avoiding permutation counts
equal `n + 1`. -/
theorem chainAvoidingCount_231_and_312_123_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    chainAvoidingCount n [{perm231, perm123}, {perm231}] =
        chainAvoidingCount n [{perm312, perm123}, {perm312}] ∧
      chainAvoidingCount n [{perm312, perm123}, {perm312}] = n + 1 :=
  ⟨chainAvoidingCount_231_123_eq n, chainAvoidingCount_312_123_of_four_le hn⟩

/-- Sharp enumeration for `(231, 123 : 231)` and `(312, 123 : 312)` when `n ≥ 3`: the count is `3`
at `n = 3` and `n + 1` for all `n ≥ 4`. -/
theorem chainAvoidingCount_231_and_312_123_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    chainAvoidingCount n [{perm231, perm123}, {perm231}] =
        chainAvoidingCount n [{perm312, perm123}, {perm312}] ∧
      chainAvoidingCount n [{perm312, perm123}, {perm312}] = if n = 3 then 3 else n + 1 := by
  refine ⟨chainAvoidingCount_231_123_eq n, ?_⟩
  by_cases hn3 : n = 3
  · subst hn3
    simpa only [↓reduceIte] using chainAvoidingCount_312_123_three
  · simp only [hn3, ↓reduceIte]
    exact chainAvoidingCount_312_123_of_four_le (by omega)

/-- Witness at `n = 5` showing that for `n ≥ 3` the count of `(231, 123 : 231)`- and
`(312, 123 : 312)`-chain-avoiding permutations (`6`) differs from `2 * n - 3` (`7`). -/
theorem exists_ge_three_chainAvoidingCount_123_ne_two_mul_sub_three :
    ∃ n ≥ 3,
      chainAvoidingCount n [{perm231, perm123}, {perm231}] ≠ 2 * n - 3 ∧
        chainAvoidingCount n [{perm312, perm123}, {perm312}] ≠ 2 * n - 3 := by
  obtain ⟨heq, hval⟩ := chainAvoidingCount_231_and_312_123_of_four_le (n := 5) (by decide)
  exact ⟨5, by decide, by omega, by omega⟩

/-- Counterexample at `n = 5`, `p = 3` (1-based index `4`): `σ = bonaSmithPerm 4 2` (`3421`)
belongs to `chainAvoidingSetAt 4 (Fin.last 3) [{perm312, perm123}, {perm312}]` and `1` equals
`Fin.revPerm` on `Fin 1`, yet `ω = σ ⊕ 1` (`34215`) satisfies `ω 3 = 0` and fails to avoid `123`
(so `ω ∉ chainAvoidingSetAt 5 ⟨3, _⟩ [{perm312, perm123}, {perm312}]`), and the exact count
`chainAvoidingCountAt 5 ⟨3, _⟩ [{perm312, perm123}, {perm312}]` is `1`. -/
theorem chainAvoidingCountAt_312_123_proof_step_counterexample_at_five :
    bonaSmithPerm 4 2 (by decide) ∈
        chainAvoidingSetAt 4 (Fin.last 3) [{perm312, perm123}, {perm312}] ∧
      (1 : Perm (Fin 1)) = Fin.revPerm ∧
      ((bonaSmithPerm 4 2 (by decide)).directSum (1 : Perm (Fin 1))) ⟨3, by decide⟩ =
        ⟨0, by decide⟩ ∧
      ¬ ((bonaSmithPerm 4 2 (by decide)).directSum (1 : Perm (Fin 1))).AvoidsPattern perm123 ∧
      (bonaSmithPerm 4 2 (by decide)).directSum (1 : Perm (Fin 1)) ∉
        chainAvoidingSetAt 5 ⟨3, by decide⟩ [{perm312, perm123}, {perm312}] ∧
      chainAvoidingCountAt 5 ⟨3, by decide⟩ [{perm312, perm123}, {perm312}] = 1 := by
  let σ : Perm (Fin 4) := bonaSmithPerm 4 2 (by decide)
  let ω : Perm (Fin 5) := σ.directSum (1 : Perm (Fin 1))
  have hmem4 : σ ∈ chainAvoidingSetAt 4 (Fin.last 3) [{perm312, perm123}, {perm312}] := by
    decide
  have h1rev : (1 : Perm (Fin 1)) = Fin.revPerm := by decide
  have hω3 : ω ⟨3, by decide⟩ = ⟨0, by decide⟩ := by decide
  have hnot123 : ¬ ω.AvoidsPattern perm123 := by
    intro h
    have hlt1 : ω ⟨0, by decide⟩ < ω ⟨1, by decide⟩ := by decide
    have hlt2 : ω ⟨1, by decide⟩ < ω ⟨4, by decide⟩ := by decide
    exact (avoidsPattern_perm123_iff ω).mp h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨4, by decide⟩
      (by decide) (by decide) ⟨hlt1, hlt2⟩
  have hnotmem5 : ω ∉ chainAvoidingSetAt 5 ⟨3, by decide⟩ [{perm312, perm123}, {perm312}] := by
    intro hmem
    rw [mem_chainAvoidingSetAt, chainAvoids_pair_iff] at hmem
    exact hnot123 (hmem.1.1 perm123 (by simp))
  exact ⟨hmem4, h1rev, hω3, hnot123, hnotmem5,
    chainAvoidingCountAt_312_123_lt_sub_one (n := 5) (p := ⟨3, by decide⟩) (by decide)⟩

end Pattern123

/-! ### Pattern 321 -/

section Pattern321

/-- Reverse-complement symmetry equates `(231, 321 : 231)` and `(312, 321 : 312)` chain avoidance
for all `n`. -/
theorem chainAvoidingCount_231_321_eq (n : ℕ) :
    chainAvoidingCount n [{perm231, perm321}, {perm231}] =
      chainAvoidingCount n [{perm312, perm321}, {perm312}] := by
  simpa only [revComplement_perm321] using chainAvoidingCount_231_eq_312 n perm321

private lemma chainAvoidingCountAt_one_312_321 (m : ℕ) :
    chainAvoidingCountAt (m + 2) ⟨1, by omega⟩ [{perm312, perm321}, {perm312}] =
      chainAvoidingCount m [{perm312, perm321}, {perm312}] := by
  rw [chainAvoidingCountAt_312_pair_eq_card ⟨1, by omega⟩ perm321, chainAvoidingCount_def]
  have hlen : m + 2 - 1 - (⟨1, by omega⟩ : Fin (m + 2)).val = m := by simp
  refine Finset.card_bij (fun x _ ↦ permCongrCast hlen x.2.1) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hμ321 : x.2.1.AvoidsPattern perm321 :=
      ((avoidsPattern_perm321_directSum_iff x.1.1 x.2.1).mp hx).2
    rw [mem_chainAvoidingSet, chainAvoids_permCongrCast_iff, chainAvoids_pair_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    exact ⟨⟨x.2.2.1, hμ321⟩, x.2.2.2⟩
  · intro x₁ _ x₂ _ heq
    have h1 : x₁.1 = x₂.1 := Subtype.ext <|
      (perm_fin2_eq_revPerm_of_last_eq_zero x₁.1.2.2).trans
        (perm_fin2_eq_revPerm_of_last_eq_zero x₂.1.2.2).symm
    have h2 : x₁.2 = x₂.2 := Subtype.ext ((permCongrCast hlen).injective heq)
    exact Prod.ext h1 h2
  · intro μ hμ
    rw [mem_chainAvoidingSet, chainAvoids_pair_iff] at hμ
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hμ
    let μ' : Perm (Fin (m + 2 - 1 - (⟨1, by omega⟩ : Fin (m + 2)).val)) :=
      permCongrCast hlen.symm μ
    have hμ's : μ'.StronglyAvoids perm312 :=
      (stronglyAvoids_permCongrCast_iff hlen.symm μ perm312).mpr ⟨hμ.1.1, hμ.2⟩
    have hμ'321 : μ'.AvoidsPattern perm321 :=
      (avoidsPattern_permCongrCast_iff hlen.symm μ perm321).mpr hμ.1.2
    have hrev_last : (Fin.revPerm : Perm (Fin 2)) (Fin.last 1) = 0 := fin_revPerm_last_eq_zero 1
    refine ⟨(⟨Fin.revPerm, fin_revPerm_stronglyAvoids_perm312 2, hrev_last⟩, ⟨μ', hμ's⟩),
      ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [avoidsPattern_perm321_directSum_iff]
      exact ⟨avoidsPattern_of_lt _ (by decide), hμ'321⟩
    · dsimp only [μ']
      rw [← permCongrCast_symm hlen]
      exact (permCongrCast hlen).apply_symm_apply μ

private lemma chainAvoidingCountAt_ge_two_312_321 {m : ℕ} {p : Fin (m + 2)} (hp : 2 ≤ p.val) :
    chainAvoidingCountAt (m + 2) p [{perm312, perm321}, {perm312}] = 0 := by
  rw [chainAvoidingCountAt_312_pair_eq_card p perm321, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  intro x _ havoid
  have hσ321 : x.1.1.AvoidsPattern perm321 := avoidsPattern_of_directSum_left havoid
  exact not_stronglyAvoids_perm312_of_avoidsPattern_perm321_of_last_eq_zero
    (by omega : 3 ≤ p.val + 1) x.1.2.2 x.1.2.1 hσ321

private lemma chainAvoidingCount_312_321_add_two (m : ℕ) :
    chainAvoidingCount (m + 2) [{perm312, perm321}, {perm312}] =
      chainAvoidingCount (m + 1) [{perm312, perm321}, {perm312}] +
        chainAvoidingCount m [{perm312, perm321}, {perm312}] := by
  rw [← sum_chainAvoidingCountAt_eq_chainAvoidingCount (Nat.succ_pos (m + 1))]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  have h0 : chainAvoidingCountAt (m + 2) (0 : Fin (m + 2)) [{perm312, perm321}, {perm312}] =
      chainAvoidingCount (m + 1) [{perm312, perm321}, {perm312}] := by
    simpa using chainAvoidingCountAt_zero_312_pair_of_perm_zero_ne_zero (n := m + 2)
      (Nat.succ_pos (m + 1)) (τ := perm321) (by decide)
  have h1 : chainAvoidingCountAt (m + 2) ((0 : Fin (m + 1)).succ)
      [{perm312, perm321}, {perm312}] =
      chainAvoidingCount m [{perm312, perm321}, {perm312}] := by
    simpa using chainAvoidingCountAt_one_312_321 m
  have hrest : ∑ q : Fin m,
      chainAvoidingCountAt (m + 2) q.succ.succ [{perm312, perm321}, {perm312}] = 0 := by
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    exact chainAvoidingCountAt_ge_two_312_321 (by simp)
  rw [h0, h1, hrest, add_zero]

/-- For every `n : ℕ`, the number of permutations on `Fin n` avoiding `321` and strongly avoiding
`312` equals `Nat.fib (n + 1)`. -/
theorem chainAvoidingCount_312_321_eq_fib (n : ℕ) :
    chainAvoidingCount n [{perm312, perm321}, {perm312}] = Nat.fib (n + 1) := by
  have hpair : ∀ k : ℕ,
      chainAvoidingCount k [{perm312, perm321}, {perm312}] = Nat.fib (k + 1) ∧
        chainAvoidingCount (k + 1) [{perm312, perm321}, {perm312}] = Nat.fib (k + 2) := by
    intro k
    induction k with
    | zero =>
      exact ⟨by simpa using chainAvoidingCount_empty perm321,
        by simpa using chainAvoidingCount_one_pair (τ := perm321) (by decide)⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [chainAvoidingCount_312_321_add_two k, ih.2, ih.1, add_comm]
      exact (Nat.fib_add_two (n := k + 1)).symm
  exact (hpair n).1

/-- For `n ≥ 1`, both `(231, 321 : 231)` and `(312, 321 : 312)` chain-avoiding permutation counts
equal `Nat.fib (n + 1)`. -/
theorem chainAvoidingCount_231_and_312_321_eq_fib {n : ℕ} (hn : 1 ≤ n) :
    chainAvoidingCount n [{perm231, perm321}, {perm231}] =
        chainAvoidingCount n [{perm312, perm321}, {perm312}] ∧
      chainAvoidingCount n [{perm312, perm321}, {perm312}] = Nat.fib (n + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact ⟨chainAvoidingCount_231_321_eq (m + 1), chainAvoidingCount_312_321_eq_fib (m + 1)⟩

end Pattern321

/-! ### Common closed-form helper for `(312, 213 : 312)` and `(312, 132 : 312)` -/

section SubCeilRecurrence

private lemma eq_one_add_sum_Icc_sub_ceil_of_rec (f : ℕ → ℕ) (h1 : f 1 = 1)
    (hstep : ∀ m : ℕ, 1 ≤ m → f (m + 1) = f m + ((m + 1) - Nat.ceil (((m + 1 : ℕ) : ℚ) / 2)))
    {n : ℕ} (hn : 1 ≤ n) :
    f n = 1 + ∑ i ∈ Finset.Icc 1 n, (i - Nat.ceil ((i : ℚ) / 2)) := by
  have hIcc2 : f n = 1 + ∑ i ∈ Finset.Icc 2 n, (i - Nat.ceil ((i : ℚ) / 2)) := by
    induction n, hn using Nat.le_induction with
    | base => simp [h1]
    | succ m hm ih =>
      rw [hstep m hm, ih, Finset.sum_Icc_succ_top (by omega : 2 ≤ m + 1), add_assoc]
  rw [hIcc2, sum_Icc_sub_ceil_div_two_from_two]

private lemma eq_parity_formula_of_rec (f : ℕ → ℕ) (h1 : f 1 = 1)
    (hstep : ∀ m : ℕ, 1 ≤ m → f (m + 1) = f m + ((m + 1) - Nat.ceil (((m + 1 : ℕ) : ℚ) / 2)))
    {n : ℕ} (hn : 1 ≤ n) :
    f n = if n % 2 = 0 then (n / 2) ^ 2 + 1 else (n / 2) ^ 2 + n / 2 + 1 := by
  rw [eq_one_add_sum_Icc_sub_ceil_of_rec f h1 hstep hn]
  split_ifs with hpar
  · have hmul : n = 2 * (n / 2) := by omega
    conv_lhs => rw [hmul]
    rw [sum_Icc_sub_ceil_div_two_two_mul, add_comm]
  · have hmul : n = 2 * (n / 2) + 1 := by omega
    conv_lhs => rw [hmul]
    rw [sum_Icc_sub_ceil_div_two_two_mul_add_one]
    ring

private lemma eq_two_mul_formula_of_rec (f : ℕ → ℕ) (h1 : f 1 = 1)
    (hstep : ∀ m : ℕ, 1 ≤ m → f (m + 1) = f m + ((m + 1) - Nat.ceil (((m + 1 : ℕ) : ℚ) / 2)))
    {k : ℕ} (hk : 1 ≤ k) :
    f (2 * k) = k ^ 2 + 1 := by
  rw [eq_one_add_sum_Icc_sub_ceil_of_rec f h1 hstep (by omega : 1 ≤ 2 * k),
    sum_Icc_sub_ceil_div_two_two_mul, add_comm]

private lemma eq_two_mul_add_one_formula_of_rec (f : ℕ → ℕ) (h1 : f 1 = 1)
    (hstep : ∀ m : ℕ, 1 ≤ m → f (m + 1) = f m + ((m + 1) - Nat.ceil (((m + 1 : ℕ) : ℚ) / 2)))
    (k : ℕ) :
    f (2 * k + 1) = k ^ 2 + k + 1 := by
  rw [eq_one_add_sum_Icc_sub_ceil_of_rec f h1 hstep (by omega : 1 ≤ 2 * k + 1),
    sum_Icc_sub_ceil_div_two_two_mul_add_one]
  ring

end SubCeilRecurrence

/-! ### Patterns 132 and 213 -/

section Pattern132And213

/-- Reverse-complement symmetry equates `(231, 132 : 231)` and `(312, 213 : 312)` chain avoidance
for all `n`. -/
theorem chainAvoidingCount_231_132_eq (n : ℕ) :
    chainAvoidingCount n [{perm231, perm132}, {perm231}] =
      chainAvoidingCount n [{perm312, perm213}, {perm312}] := by
  simpa only [revComplement_perm132] using chainAvoidingCount_231_eq_312 n perm132

private lemma chainAvoidingCountAt_mid_312_213 {m : ℕ} {p : Fin (m + 2)}
    (hp1 : 1 ≤ p.val) (hp2 : p.val < m + 1) :
    chainAvoidingCountAt (m + 2) p [{perm312, perm213}, {perm312}] = 0 := by
  rw [chainAvoidingCountAt_312_pair_eq_card p perm213, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  intro x _ havoid
  let ω := x.1.1.directSum x.2.1
  let i : Fin ((p.val + 1) + (m + 2 - 1 - p.val)) :=
    Fin.castAdd (m + 2 - 1 - p.val) (0 : Fin (p.val + 1))
  let j : Fin ((p.val + 1) + (m + 2 - 1 - p.val)) :=
    Fin.castAdd (m + 2 - 1 - p.val) (Fin.last p.val)
  let k : Fin ((p.val + 1) + (m + 2 - 1 - p.val)) :=
    Fin.natAdd (p.val + 1) (⟨0, by omega⟩ : Fin (m + 2 - 1 - p.val))
  have hij : i < j := (Fin.strictMono_castAdd _).lt_iff_lt.mpr <|
    Fin.lt_def.mpr (by simp only [Fin.val_zero, Fin.val_last]; omega)
  have hjk : j < k := Fin.lt_def.mpr (by simp [j, k])
  have h0ne : (0 : Fin (p.val + 1)) ≠ Fin.last p.val := by
    intro heq
    have hv := congrArg Fin.val heq
    simp at hv
    omega
  have hσ0 : x.1.1 0 ≠ 0 := fun h ↦ h0ne (x.1.1.injective (h.trans x.1.2.2.symm))
  have hji : ω j < ω i := by
    dsimp only [ω, i, j]
    rw [directSum_apply_castAdd, directSum_apply_castAdd, x.1.2.2,
      (Fin.strictMono_castAdd _).lt_iff_lt]
    exact Fin.pos_iff_ne_zero.mpr hσ0
  have hik : ω i < ω k := by
    dsimp only [ω, i, k]
    rw [directSum_apply_castAdd, directSum_apply_natAdd]
    exact Fin.lt_def.mpr (by simp; have := (x.1.1 0).isLt; omega)
  exact (avoidsPattern_perm213_iff ω).mp havoid i j k hij hjk ⟨hji, hik⟩

private lemma chainAvoidingCount_312_213_succ {m : ℕ} (hm : 1 ≤ m) :
    chainAvoidingCount (m + 1) [{perm312, perm213}, {perm312}] =
      chainAvoidingCount m [{perm312, perm213}, {perm312}] +
        ((m + 1) - Nat.ceil (((m + 1 : ℕ) : ℚ) / 2)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [← sum_chainAvoidingCountAt_eq_chainAvoidingCount (Nat.succ_pos (k + 1))]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have h0 : chainAvoidingCountAt (k + 2) (0 : Fin (k + 2)) [{perm312, perm213}, {perm312}] =
      chainAvoidingCount (k + 1) [{perm312, perm213}, {perm312}] := by
    simpa using chainAvoidingCountAt_zero_312_pair_of_perm_zero_ne_zero (n := k + 2)
      (Nat.succ_pos (k + 1)) (τ := perm213) (by decide)
  have hmid : ∑ r : Fin k,
      chainAvoidingCountAt (k + 2) r.castSucc.succ [{perm312, perm213}, {perm312}] = 0 := by
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    exact chainAvoidingCountAt_mid_312_213 (by simp) (by simp)
  have hlast : chainAvoidingCountAt (k + 2) (Fin.last k).succ [{perm312, perm213}, {perm312}] =
      (k + 2) - Nat.ceil (((k + 2 : ℕ) : ℚ) / 2) := by
    have h := chainAvoidingCountAt_last_312_pair_eq_sub_ceil (n := k + 2) (Nat.succ_pos (k + 1))
      (τ := perm213) fun j hj _ _ ↦ bonaSmithPerm_avoidsPattern_perm213 hj
    have hne1 : k + 2 ≠ 1 := by omega
    simp only [hne1, ↓reduceIte] at h
    have hp_eq : (Fin.last k).succ =
        ⟨(k + 2) - 1, Nat.sub_lt (Nat.succ_pos (k + 1)) Nat.zero_lt_one⟩ := Fin.ext rfl
    rwa [hp_eq]
  rw [h0, hmid, hlast, zero_add]

/-- For `n ≥ 1`, both `(231, 132 : 231)` and `(312, 213 : 312)` chain-avoiding permutation counts
equal `(n / 2) ^ 2 + 1` when `n` is even and `(n / 2) ^ 2 + n / 2 + 1` when `n` is odd. -/
theorem chainAvoidingCount_231_132_eq_312_213 {n : ℕ} (hn : 1 ≤ n) :
    chainAvoidingCount n [{perm231, perm132}, {perm231}] =
        chainAvoidingCount n [{perm312, perm213}, {perm312}] ∧
      chainAvoidingCount n [{perm312, perm213}, {perm312}] =
        if n % 2 = 0 then (n / 2) ^ 2 + 1 else (n / 2) ^ 2 + n / 2 + 1 :=
  ⟨chainAvoidingCount_231_132_eq n,
    eq_parity_formula_of_rec (fun n ↦ chainAvoidingCount n [{perm312, perm213}, {perm312}])
      (chainAvoidingCount_one_pair (τ := perm213) (by decide))
      (fun _ hm ↦ chainAvoidingCount_312_213_succ hm) hn⟩

/-- Even-length (`n = 2 * k`, `k ≥ 1`) form of the `(231, 132 : 231)` / `(312, 213 : 312)`
enumeration: both counts equal `k ^ 2 + 1`. -/
theorem chainAvoidingCount_231_132_eq_312_213_two_mul {k : ℕ} (hk : 1 ≤ k) :
    chainAvoidingCount (2 * k) [{perm231, perm132}, {perm231}] =
        chainAvoidingCount (2 * k) [{perm312, perm213}, {perm312}] ∧
      chainAvoidingCount (2 * k) [{perm312, perm213}, {perm312}] = k ^ 2 + 1 :=
  ⟨chainAvoidingCount_231_132_eq (2 * k),
    eq_two_mul_formula_of_rec (fun n ↦ chainAvoidingCount n [{perm312, perm213}, {perm312}])
      (chainAvoidingCount_one_pair (τ := perm213) (by decide))
      (fun _ hm ↦ chainAvoidingCount_312_213_succ hm) hk⟩

/-- Odd-length (`n = 2 * k + 1`) form of the `(231, 132 : 231)` / `(312, 213 : 312)`
enumeration: both counts equal `k ^ 2 + k + 1`. -/
theorem chainAvoidingCount_231_132_eq_312_213_two_mul_add_one (k : ℕ) :
    chainAvoidingCount (2 * k + 1) [{perm231, perm132}, {perm231}] =
        chainAvoidingCount (2 * k + 1) [{perm312, perm213}, {perm312}] ∧
      chainAvoidingCount (2 * k + 1) [{perm312, perm213}, {perm312}] = k ^ 2 + k + 1 :=
  ⟨chainAvoidingCount_231_132_eq (2 * k + 1),
    eq_two_mul_add_one_formula_of_rec
      (fun n ↦ chainAvoidingCount n [{perm312, perm213}, {perm312}])
      (chainAvoidingCount_one_pair (τ := perm213) (by decide))
      (fun _ hm ↦ chainAvoidingCount_312_213_succ hm) k⟩

end Pattern132And213

/-! ### Patterns 312 and 231 -/

section Pattern312And231

/-- Reverse-complement symmetry equates `(231, 312 : 231)` and `(312, 231 : 312)` chain avoidance
for all `n`. -/
theorem chainAvoidingCount_231_312_eq (n : ℕ) :
    chainAvoidingCount n [{perm231, perm312}, {perm231}] =
      chainAvoidingCount n [{perm312, perm231}, {perm312}] := by
  simpa only [revComplement_perm312] using chainAvoidingCount_231_eq_312 n perm312

private lemma chainAvoidingCountAt_312_231 {n : ℕ} (p : Fin n) :
    chainAvoidingCountAt n p [{perm312, perm231}, {perm312}] =
      chainAvoidingCount (n - 1 - p.val) [{perm312, perm231}, {perm312}] := by
  rw [chainAvoidingCountAt_312_pair_eq_card p perm231, chainAvoidingCount_def]
  refine Finset.card_bij (fun x _ ↦ x.2.1) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hμ231 : x.2.1.AvoidsPattern perm231 :=
      ((avoidsPattern_perm231_directSum_iff x.1.1 x.2.1).mp hx).2
    rw [mem_chainAvoidingSet, chainAvoids_pair_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    exact ⟨⟨x.2.2.1, hμ231⟩, x.2.2.2⟩
  · intro x₁ hx₁ x₂ hx₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
    have hσ₁ : x₁.1.1 = Fin.revPerm := perm_eq_fin_revPerm_of_avoidsPattern_perm231_of_last_eq_zero
      (Nat.succ_pos p.val) x₁.1.2.2 ((avoidsPattern_perm231_directSum_iff x₁.1.1 x₁.2.1).mp hx₁).1
    have hσ₂ : x₂.1.1 = Fin.revPerm := perm_eq_fin_revPerm_of_avoidsPattern_perm231_of_last_eq_zero
      (Nat.succ_pos p.val) x₂.1.2.2 ((avoidsPattern_perm231_directSum_iff x₂.1.1 x₂.2.1).mp hx₂).1
    exact Prod.ext (Subtype.ext (hσ₁.trans hσ₂.symm)) (Subtype.ext heq)
  · intro μ hμ
    rw [mem_chainAvoidingSet, chainAvoids_pair_iff] at hμ
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hμ
    refine ⟨(⟨Fin.revPerm, fin_revPerm_stronglyAvoids_perm312 _, fin_revPerm_last_eq_zero p.val⟩,
      ⟨μ, hμ.1.1, hμ.2⟩), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [avoidsPattern_perm231_directSum_iff]
    exact ⟨fin_revPerm_avoidsPattern_of_perm12_le (by decide), hμ.1.2⟩

private lemma chainAvoidingCount_312_231_succ_eq_sum (m : ℕ) :
    chainAvoidingCount (m + 1) [{perm312, perm231}, {perm312}] =
      ∑ p : Fin (m + 1), chainAvoidingCount (m - p.val) [{perm312, perm231}, {perm312}] := by
  rw [← sum_chainAvoidingCountAt_eq_chainAvoidingCount (Nat.succ_pos m)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simpa using chainAvoidingCountAt_312_231 p

private lemma chainAvoidingCount_312_231_add_two (k : ℕ) :
    chainAvoidingCount (k + 2) [{perm312, perm231}, {perm312}] =
      2 * chainAvoidingCount (k + 1) [{perm312, perm231}, {perm312}] := by
  rw [chainAvoidingCount_312_231_succ_eq_sum (k + 1), Fin.sum_univ_succ]
  have h0 : chainAvoidingCount (k + 1 - (0 : Fin (k + 2)).val) [{perm312, perm231}, {perm312}] =
      chainAvoidingCount (k + 1) [{perm312, perm231}, {perm312}] := by
    simp
  have htail : ∑ q : Fin (k + 1),
      chainAvoidingCount (k + 1 - q.succ.val) [{perm312, perm231}, {perm312}] =
      chainAvoidingCount (k + 1) [{perm312, perm231}, {perm312}] := by
    rw [chainAvoidingCount_312_231_succ_eq_sum k]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp
  rw [h0, htail, two_mul]

/-- For `n ≥ 1`, both `(231, 312 : 231)` and `(312, 231 : 312)` chain-avoiding permutation counts
equal `2 ^ (n - 1)`. -/
theorem chainAvoidingCount_231_312_eq_312_231 {n : ℕ} (hn : 1 ≤ n) :
    chainAvoidingCount n [{perm231, perm312}, {perm231}] =
        chainAvoidingCount n [{perm312, perm231}, {perm312}] ∧
      chainAvoidingCount n [{perm312, perm231}, {perm312}] = 2 ^ (n - 1) := by
  refine ⟨chainAvoidingCount_231_312_eq n, ?_⟩
  induction n, hn using Nat.le_induction with
  | base => simp [chainAvoidingCount_one_pair (τ := perm231) (by decide)]
  | succ m hm ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [chainAvoidingCount_312_231_add_two k, ih]
    simp [pow_succ']

end Pattern312And231

/-! ### Patterns 213 and 132 -/

section Pattern213And132

/-- Reverse-complement symmetry equates `(231, 213 : 231)` and `(312, 132 : 312)` chain avoidance
for all `n`. -/
theorem chainAvoidingCount_231_213_eq (n : ℕ) :
    chainAvoidingCount n [{perm231, perm213}, {perm231}] =
      chainAvoidingCount n [{perm312, perm132}, {perm312}] := by
  simpa only [revComplement_perm213] using chainAvoidingCount_231_eq_312 n perm213

private lemma avoidsPattern_perm132_directSum_iff {l m : ℕ} (hl : 0 < l)
    (σ : Perm (Fin l)) (μ : Perm (Fin m)) :
    (σ.directSum μ).AvoidsPattern perm132 ↔ σ.AvoidsPattern perm132 ∧ μ = 1 := by
  by_cases hm : m = 0
  · rw [avoidsPattern_directSum_subsingleton_right hm, perm_fin_eq_one_of_eq_zero hm μ]
    simp
  · constructor
    · intro h
      refine ⟨avoidsPattern_of_directSum_left h, ?_⟩
      by_contra hne
      obtain ⟨j, k, hjk, hval⟩ := exists_inv_of_ne_one hne
      let i' : Fin (l + m) := Fin.castAdd m ⟨0, hl⟩
      let j' : Fin (l + m) := Fin.natAdd l j
      let k' : Fin (l + m) := Fin.natAdd l k
      have hij' : i' < j' := Fin.lt_def.mpr (by simp [i', j']; omega)
      have hjk' : j' < k' := by
        dsimp only [j', k']
        rw [Fin.natAdd_lt_natAdd_iff]
        exact hjk
      have hikv : (σ.directSum μ) i' < (σ.directSum μ) k' := by
        dsimp only [i', k']
        rw [directSum_apply_castAdd, directSum_apply_natAdd]
        exact Fin.lt_def.mpr (by simp; have := (σ ⟨0, hl⟩).isLt; omega)
      have hkjv : (σ.directSum μ) k' < (σ.directSum μ) j' := by
        dsimp only [j', k']
        rw [directSum_apply_natAdd, directSum_apply_natAdd, Fin.natAdd_lt_natAdd_iff]
        exact hval
      exact (avoidsPattern_perm132_iff _).mp h i' j' k' hij' hjk' ⟨hikv, hkjv⟩
    · rintro ⟨hσ, rfl⟩
      rw [avoidsPattern_perm132_iff]
      rintro i j k hij hjk ⟨hik, hkj⟩
      by_cases hj : j.val < l
      · have hi : i.val < l := lt_trans hij hj
        have hk : k.val < l := by
          by_contra! hkge
          rw [directSum_apply_lt _ _ hj, directSum_apply_ge _ _ hkge] at hkj
          have hlt : l + ((1 : Perm (Fin m)) ⟨k.val - l, by omega⟩).val <
              (σ ⟨j.val, hj⟩).val := hkj
          have := (σ ⟨j.val, hj⟩).isLt
          omega
        rw [directSum_apply_lt _ _ hi, directSum_apply_lt _ _ hk,
          (Fin.strictMono_castAdd m).lt_iff_lt] at hik
        rw [directSum_apply_lt _ _ hk, directSum_apply_lt _ _ hj,
          (Fin.strictMono_castAdd m).lt_iff_lt] at hkj
        exact (avoidsPattern_perm132_iff σ).mp hσ ⟨i.val, hi⟩ ⟨j.val, hj⟩ ⟨k.val, hk⟩
          (Fin.lt_def.mpr hij) (Fin.lt_def.mpr hjk) ⟨hik, hkj⟩
      · have hjge : l ≤ j.val := le_of_not_gt hj
        have hkge : l ≤ k.val := hjge.trans (le_of_lt hjk)
        rw [directSum_apply_ge _ _ hjge, directSum_apply_ge _ _ hkge,
          Fin.natAdd_lt_natAdd_iff] at hkj
        have hv : ((1 : Perm (Fin m)) ⟨k.val - l, by omega⟩).val <
            ((1 : Perm (Fin m)) ⟨j.val - l, by omega⟩).val := hkj
        simp only [Perm.one_apply, Fin.val_mk] at hv
        have hjkv : j.val < k.val := hjk
        omega

private lemma chainAvoidingCountAt_312_132 {n : ℕ} (p : Fin n) :
    chainAvoidingCountAt n p [{perm312, perm132}, {perm312}] =
      chainAvoidingCountAt (p.val + 1) (Fin.last p.val) [{perm312, perm132}, {perm312}] := by
  rw [chainAvoidingCountAt_312_pair_eq_card p perm132,
    chainAvoidingCountAt_312_pair_eq_card (Fin.last p.val) perm132]
  have hp0 : p.val + 1 - 1 - (Fin.last p.val).val = 0 := Nat.sub_self p.val
  refine Finset.card_bij
    (fun x _ ↦ (x.1, ⟨1, one_stronglyAvoids_perm312 _⟩)) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [avoidsPattern_perm132_directSum_iff (Nat.succ_pos p.val)] at hx
    rw [avoidsPattern_directSum_subsingleton_right hp0]
    exact hx.1
  · intro x₁ hx₁ x₂ hx₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
    rw [avoidsPattern_perm132_directSum_iff (Nat.succ_pos p.val)] at hx₁ hx₂
    have h1 : x₁.1 = x₂.1 := (Prod.ext_iff.mp heq).1
    exact Prod.ext h1 (Subtype.ext (hx₁.2.trans hx₂.2.symm))
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    rw [avoidsPattern_directSum_subsingleton_right hp0] at hy
    refine ⟨(y.1, ⟨1, one_stronglyAvoids_perm312 _⟩), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [avoidsPattern_perm132_directSum_iff (Nat.succ_pos p.val)]
      exact ⟨hy, rfl⟩
    · exact Prod.ext rfl (Subtype.ext (perm_fin_eq_one_of_eq_zero hp0 y.2.1).symm)

private lemma chainAvoidingCount_312_132_succ {m : ℕ} (hm : 1 ≤ m) :
    chainAvoidingCount (m + 1) [{perm312, perm132}, {perm312}] =
      chainAvoidingCount m [{perm312, perm132}, {perm312}] +
        ((m + 1) - Nat.ceil (((m + 1 : ℕ) : ℚ) / 2)) := by
  have hsum : ∀ k : ℕ, 0 < k →
      chainAvoidingCount k [{perm312, perm132}, {perm312}] =
        ∑ p : Fin k,
          chainAvoidingCountAt (p.val + 1) (Fin.last p.val) [{perm312, perm132}, {perm312}] := by
    intro k hk
    rw [← sum_chainAvoidingCountAt_eq_chainAvoidingCount hk]
    exact Finset.sum_congr rfl fun p _ ↦ chainAvoidingCountAt_312_132 p
  rw [hsum (m + 1) (Nat.succ_pos m), hsum m hm, Fin.sum_univ_castSucc]
  have hlast :
      chainAvoidingCountAt ((Fin.last m).val + 1) (Fin.last (Fin.last m).val)
          [{perm312, perm132}, {perm312}] =
        (m + 1) - Nat.ceil (((m + 1 : ℕ) : ℚ) / 2) := by
    simp only [Fin.val_last]
    have h := chainAvoidingCountAt_last_312_pair_eq_sub_ceil (n := m + 1) (Nat.succ_pos m)
      (τ := perm132) fun j hj _ _ ↦ bonaSmithPerm_avoidsPattern_perm132 hj
    have hne1 : m + 1 ≠ 1 := by omega
    simp only [hne1, ↓reduceIte] at h
    have hp_eq : Fin.last m = ⟨(m + 1) - 1, Nat.sub_lt (Nat.succ_pos m) Nat.zero_lt_one⟩ :=
      Fin.ext rfl
    rwa [hp_eq]
  rw [hlast]
  rfl

/-- For `n ≥ 1`, both `(231, 213 : 231)` and `(312, 132 : 312)` chain-avoiding permutation counts
equal `(n / 2) ^ 2 + 1` when `n` is even and `(n / 2) ^ 2 + n / 2 + 1` when `n` is odd. -/
theorem chainAvoidingCount_231_213_eq_312_132 {n : ℕ} (hn : 1 ≤ n) :
    chainAvoidingCount n [{perm231, perm213}, {perm231}] =
        chainAvoidingCount n [{perm312, perm132}, {perm312}] ∧
      chainAvoidingCount n [{perm312, perm132}, {perm312}] =
        if n % 2 = 0 then (n / 2) ^ 2 + 1 else (n / 2) ^ 2 + n / 2 + 1 :=
  ⟨chainAvoidingCount_231_213_eq n,
    eq_parity_formula_of_rec (fun n ↦ chainAvoidingCount n [{perm312, perm132}, {perm312}])
      (chainAvoidingCount_one_pair (τ := perm132) (by decide))
      (fun _ hm ↦ chainAvoidingCount_312_132_succ hm) hn⟩

/-- Even-length (`n = 2 * k`, `k ≥ 1`) form of the `(231, 213 : 231)` / `(312, 132 : 312)`
enumeration: both counts equal `k ^ 2 + 1`. -/
theorem chainAvoidingCount_231_213_eq_312_132_two_mul {k : ℕ} (hk : 1 ≤ k) :
    chainAvoidingCount (2 * k) [{perm231, perm213}, {perm231}] =
        chainAvoidingCount (2 * k) [{perm312, perm132}, {perm312}] ∧
      chainAvoidingCount (2 * k) [{perm312, perm132}, {perm312}] = k ^ 2 + 1 :=
  ⟨chainAvoidingCount_231_213_eq (2 * k),
    eq_two_mul_formula_of_rec (fun n ↦ chainAvoidingCount n [{perm312, perm132}, {perm312}])
      (chainAvoidingCount_one_pair (τ := perm132) (by decide))
      (fun _ hm ↦ chainAvoidingCount_312_132_succ hm) hk⟩

/-- Odd-length (`n = 2 * k + 1`) form of the `(231, 213 : 231)` / `(312, 132 : 312)`
enumeration: both counts equal `k ^ 2 + k + 1`. -/
theorem chainAvoidingCount_231_213_eq_312_132_two_mul_add_one (k : ℕ) :
    chainAvoidingCount (2 * k + 1) [{perm231, perm213}, {perm231}] =
        chainAvoidingCount (2 * k + 1) [{perm312, perm132}, {perm312}] ∧
      chainAvoidingCount (2 * k + 1) [{perm312, perm132}, {perm312}] = k ^ 2 + k + 1 :=
  ⟨chainAvoidingCount_231_213_eq (2 * k + 1),
    eq_two_mul_add_one_formula_of_rec
      (fun n ↦ chainAvoidingCount n [{perm312, perm132}, {perm312}])
      (chainAvoidingCount_one_pair (τ := perm132) (by decide))
      (fun _ hm ↦ chainAvoidingCount_312_132_succ hm) k⟩

/-- For all `n : ℕ`, `(312, 132 : 312)`- and `(312, 213 : 312)`-chain-avoiding permutations have the
same cardinality. -/
theorem chainAvoidingCount_312_132_eq_312_213 (n : ℕ) :
    chainAvoidingCount n [{perm312, perm132}, {perm312}] =
      chainAvoidingCount n [{perm312, perm213}, {perm312}] := by
  rcases n with _ | n
  · simp [chainAvoidingCount_empty]
  · exact (chainAvoidingCount_231_213_eq_312_132 (Nat.succ_pos n)).2.trans
      (chainAvoidingCount_231_132_eq_312_213 (Nat.succ_pos n)).2.symm

end Pattern213And132

end Papers.arxiv_2404_01597
