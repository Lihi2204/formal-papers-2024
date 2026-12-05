module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathanaël Hassler, Vincent Vajnovszki,
   Dennis Wong, "Greedy Gray Codes for some Restricted Classes of Binary Words",
   arXiv:2406.16405, https://arxiv.org/abs/2406.16405, DOI:
   https://doi.org/10.4204/EPTCS.403.23. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16405.FibonacciWords
public import Papers.arxiv_2406_16405.PrefixConstrainedWords

import Mathlib.Tactic.NormNum

/-!
# Boundary Cases, Exact Theorem Bundles, and $k = 0$ Counterexamples

This module complements `FibonacciWords.lean`, `RealPrefixConstrainedWords.lean`, and
`PrefixConstrainedWords.lean` for Hassler, Vajnovszki, and Wong (*Greedy Gray Codes for some
Restricted Classes of Binary Words*, `arXiv:2406.16405`, EPTCS 403, 2024, pp. 108–112):

1. **Exact generator bundles for $C_n(p,k)$**:
   - `alphaC_ne_gammaC_iff` and `getLast_greedyC_alphaC_eq_gammaC_iff`: exact boundary
     characterization for when $\alpha_{n,k}^{i,j} \ne \gamma_{n,k}$ and when
     $\mathcal{D}_p(\alpha_{n,k}^{i,j})$ ends with $\gamma_{n,k}$.
   - `theorem_3_6_part1_of_pos`, `theorem_3_6_part1_zero`, `theorem_3_6_part2`,
     `theorem_3_6_part3_i`, `theorem_3_6_part3_ii`, `theorem_3_6_part3_iii_of_pos`,
     `theorem_3_6_part3_iii_zero`, `theorem_3_6_part3_iv_of_pos`, and
     `theorem_3_6_part3_iv_zero`: packaged triples recording generator membership,
     suffix-partitioning, and terminal words.
2. **The $k = 0$ boundary in $F_n(2,k)$**:
   - `genF_zero`, `card_genF_zero`, `greedyFib_zero_singleton`, `getLast_greedyFib_zero`:
     complete characterization at $k = 0$.
   - `counterexample_theorem_3_2_k_zero` and `counterexample_prop_3_5_k_zero`: counterexamples
     showing the $k \ge 1$ assumption cannot be dropped from the `alphaFib` generator theorem
     or generator cardinality formula.
3. **The $k = 0$ boundary in $C_n(p,k)$**:
   - `genC_zero_weight`, `card_genC_zero_weight`, `genRealC_zero_weight`,
     `card_genRealC_zero_weight`: complete characterization at $k = 0$ for both $p \in \mathbb{N}$
     and $p \in \mathbb{R}$.
   - `counterexample_prop_3_9_k_zero` and `counterexample_thm_3_11_k_zero`: counterexamples
     showing the $k \ge 1$ assumption cannot be dropped from the $C_n(p,k)$ generator
     characterization and cardinality formulas.
4. **Intended-domain non-vacuity witnesses**:
   - `witness_theorem_3_2_and_prop_3_5`, `witness_theorem_3_6_and_prop_3_9`, and
     `witness_theorem_3_11_noninteger`: concrete multi-word instances exercising the main
     theorems on non-degenerate finite word classes.

## Source correspondence
- `abstract_tail_partitioned.tex`: `\label{greedy fib}` (lines
  181–191), `\label{generators F_n(2,k)}` (lines 208–212), `\label{main greedy C_n(p,k)}` (lines
  222–235), `\label{generators C_n(p,k)}` (lines 245–254), and Section 3.2.2 (lines 264–267).

## Formalization notes
See `Papers/arxiv-2406.16405/README.md` (`## Formalization Notes`) for the $(i, j) = (0, k)$
boundary discrepancy at $n = (p + 1)k$ and the $k = 0$ boundary characterizations. All results
are proved using only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2406_16405

/-! ## Exact Boundary and Generator Bundles for $C_n(p,k)$ -/

private lemma alphaC_one_eq_gammaC {p i : ℕ} (hi : i ≤ p) :
    alphaC (p + 1) p 1 i 1 = gammaC (p + 1) 1 := by
  have hn : p + 1 = (p + 1) * 1 := by omega
  rw [alphaC_last_eq_betaC_append_true le_rfl hi hn, betaC_def, gammaC_def]
  simp only [Nat.sub_self, Nat.mul_one, List.replicate_zero, List.append_nil]
  have hsub : p + 1 - 1 - (p - i) - 0 = i := by omega
  rw [hsub, ← List.replicate_add, show p - i + i = p + 1 - 1 by omega]
  rfl

private lemma eq_of_nodup_of_head?_of_getLast {α : Type*} {L : List α} {x y : α}
    (hne : L ≠ []) (hnodup : L.Nodup) (hhead : L.head? = some x) (hlast : L.getLast hne = x)
    (hy : y ∈ L) : y = x := by
  cases L with
  | nil => exact absurd rfl hne
  | cons a t =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases t with
    | nil => simpa using hy
    | cons b t' =>
      exfalso
      have hmem : a ∈ b :: t' := by
        rw [← hlast, List.getLast_cons (List.cons_ne_nil b t')]
        exact List.getLast_mem (List.cons_ne_nil b t')
      exact (List.nodup_cons.mp hnodup).1 hmem

private lemma getLast_greedyC_eq_of_eq {n p k : ℕ} {α β : List Bool}
    (hα : α ∈ prefixConstrainedWords n p k) (hβ : β ∈ prefixConstrainedWords n p k)
    (heq : α = β) :
    (greedyC n p k α).getLast (greedyList_ne_nil hα) =
      (greedyC n p k β).getLast (greedyList_ne_nil hβ) := by
  subst heq
  rfl

private lemma alphaC_ne_gammaC_of_lt {n p k i j : ℕ} (hk : 1 ≤ k) (hn : (p + 1) * k < n) :
    alphaC n p k i j ≠ gammaC n k := by
  have hle_n : k ≤ n := by have := Nat.mul_le_mul_right k (by omega : 1 ≤ p + 1); omega
  intro heq
  rw [alphaC_eq_append_false hn, gammaC_eq_append_true hk hle_n] at heq
  have h := List.append_inj_right' heq rfl
  simp at h

/-- Exact characterization of when $\alpha_{n,k}^{i,j} \ne \gamma_{n,k}$ for $p \ge 1$,
$k \ge 1$, $0 \le i < p$, $1 \le j \le k$, and $(p + 1)k \le n$. -/
theorem alphaC_ne_gammaC_iff {n p k i j : ℕ} (hp : 1 ≤ p) (hk : 1 ≤ k) (hi : i < p)
    (hj1 : 1 ≤ j) (hjk : j ≤ k) (hn : (p + 1) * k ≤ n) :
    alphaC n p k i j ≠ gammaC n k ↔ (p + 1) * k < n ∨ (1 < k ∧ (i, j) ≠ (0, k)) := by
  constructor
  · intro hne
    rcases eq_or_lt_of_le hn with hn_eq | hlt
    · rcases eq_or_lt_of_le hk with rfl | hk2
      · obtain rfl : j = 1 := by omega
        obtain rfl : n = p + 1 := by omega
        exact absurd (alphaC_one_eq_gammaC (Nat.le_of_lt hi)) hne
      · by_cases hij : (i, j) = (0, k)
        · have hi0 : i = 0 := congrArg Prod.fst hij
          have hj0 : j = k := congrArg Prod.snd hij
          subst hi0
          subst j
          exact absurd (alphaC_zero_last_eq_gammaC hk hn_eq.symm) hne
        · exact Or.inr ⟨hk2, hij⟩
    · exact Or.inl hlt
  · rintro (hlt | ⟨hk2, hij⟩)
    · exact alphaC_ne_gammaC_of_lt hk hlt
    · rcases eq_or_lt_of_le hn with hn_eq | hlt
      · have hle_n : k ≤ n := by have := Nat.mul_le_mul_right k (by omega : 1 ≤ p + 1); omega
        have hγ : gammaC n k = (gammaC (n - 2) (k - 2) ++ [true]) ++ [true] := by
          rw [gammaC_eq_append_true hk hle_n, gammaC_eq_append_true (by omega) (by omega),
            show n - 1 - 1 = n - 2 by omega, show k - 1 - 1 = k - 2 by omega]
        intro heq
        rcases lt_or_eq_of_le hjk with hjk_lt | hjk_eq
        · have hlt' : (p + 1) * (k - 1) < n - 1 := by
            have hmul : (p + 1) * k = (p + 1) * (k - 1) + (p + 1) := by
              conv_lhs => rw [← Nat.sub_add_cancel hk, Nat.mul_add, Nat.mul_one]
            omega
          have hα : alphaC n p k i j = (alphaC (n - 2) p (k - 1) i j ++ [false]) ++ [true] := by
            rw [alphaC_eq_append_true_of_lt hjk_lt hn_eq.symm, alphaC_eq_append_false hlt',
              show n - 1 - 1 = n - 2 by omega]
          rw [hα, hγ, List.append_assoc, List.append_assoc] at heq
          have h := List.append_inj_right' heq rfl
          simp at h
        · subst j
          have hi_pos : 1 ≤ i := by
            by_contra hi0
            exact hij (Prod.ext (by omega) rfl)
          have hlt' : (p * k - i) + (k - 1) < n - 1 := by
            have := Nat.mul_le_mul_left p hk
            have := Nat.add_one_mul p k
            omega
          have hα : alphaC n p k i k =
              (betaC (n - 2) (k - 1) (p * k - i) ++ [false]) ++ [true] := by
            rw [alphaC_last_eq_betaC_append_true hk (Nat.le_of_lt hi) hn_eq.symm,
              betaC_eq_append_false hlt', show n - 1 - 1 = n - 2 by omega]
          rw [hα, hγ, List.append_assoc, List.append_assoc] at heq
          have h := List.append_inj_right' heq rfl
          simp at h
      · exact alphaC_ne_gammaC_of_lt hk hlt

/-- Exact characterization of when the greedy Gray code starting at $\alpha_{n,k}^{i,j}$ ends
with $\gamma_{n,k}$ for $p \ge 1$, $k \ge 1$, $0 \le i < p$, $1 \le j \le k$, and
$(p + 1)k \le n$. -/
theorem getLast_greedyC_alphaC_eq_gammaC_iff {n p k i j : ℕ} (hp : 1 ≤ p) (hk : 1 ≤ k)
    (hi : i < p) (hj1 : 1 ≤ j) (hjk : j ≤ k) (hn : (p + 1) * k ≤ n) :
    (greedyC n p k (alphaC n p k i j)).getLast
      (greedyList_ne_nil (alphaC_mem_prefixConstrainedWords hj1 hjk (Nat.le_of_lt hi) hn)) =
      gammaC n k ↔ (p + 1) * k < n ∨ (i, j) ≠ (0, k) ∨ k = 1 := by
  constructor
  · intro hlast
    by_contra hnot
    have hn_eq : n = (p + 1) * k := by omega
    have hk2 : 2 ≤ k := by omega
    have hij : (i, j) = (0, k) := by
      by_contra hij'
      exact hnot (Or.inr (Or.inl hij'))
    have hi0 : i = 0 := congrArg Prod.fst hij
    have hj0 : j = k := congrArg Prod.snd hij
    subst i
    subst j
    have hγ_mem : gammaC n k ∈ prefixConstrainedWords n p k :=
      gammaC_mem_prefixConstrainedWords hn
    have hlast_γ :
        (greedyC n p k (gammaC n k)).getLast (greedyList_ne_nil hγ_mem) = gammaC n k :=
      (getLast_greedyC_eq_of_eq
        (alphaC_mem_prefixConstrainedWords hj1 hjk (Nat.zero_le p) hn) hγ_mem
        (alphaC_zero_last_eq_gammaC hk hn_eq)).symm.trans hlast
    have hnodup : (greedyC n p k (gammaC n k)).Nodup := nodup_greedyList _ _
    have hhead : (greedyC n p k (gammaC n k)).head? = some (gammaC n k) :=
      head?_greedyList hγ_mem
    have hmem_w0 : alphaC n p k 0 1 ∈ greedyC n p k (gammaC n k) :=
      (mem_genC_iff.mp (gammaC_mem_genC hk hn)).2 _
        (alphaC_mem_prefixConstrainedWords le_rfl hk (Nat.zero_le p) hn)
    have hne_w0 : alphaC n p k 0 1 ≠ gammaC n k :=
      (alphaC_ne_gammaC_iff hp hk hp le_rfl hk hn).mpr
        (Or.inr ⟨hk2, by simp; omega⟩)
    exact hne_w0 (eq_of_nodup_of_head?_of_getLast
      (greedyList_ne_nil hγ_mem) hnodup hhead hlast_γ hmem_w0)
  · rintro (hlt | hij | rfl)
    · exact getLast_greedyC_alphaC hj1 hjk (Nat.le_of_lt hi) hn
        ((alphaC_ne_gammaC_iff hp hk hi hj1 hjk hn).mpr (Or.inl hlt))
    · by_cases hk1 : k = 1
      · subst k
        rcases eq_or_lt_of_le hn with hn_eq | hlt
        · obtain rfl : j = 1 := by omega
          obtain rfl : n = p + 1 := by omega
          rw [getLast_greedyC_eq_of_eq
            (alphaC_mem_prefixConstrainedWords hj1 hjk (Nat.le_of_lt hi) hn)
            (gammaC_mem_prefixConstrainedWords hn)
            (alphaC_one_eq_gammaC (Nat.le_of_lt hi))]
          exact getLast_greedyC_gammaC_one_of_eq p
        · exact getLast_greedyC_alphaC hj1 hjk (Nat.le_of_lt hi) hn
            ((alphaC_ne_gammaC_iff hp hk hi hj1 hjk hn).mpr (Or.inl hlt))
      · exact getLast_greedyC_alphaC hj1 hjk (Nat.le_of_lt hi) hn
          ((alphaC_ne_gammaC_iff hp hk hi hj1 hjk hn).mpr (Or.inr ⟨by omega, hij⟩))
    · rcases eq_or_lt_of_le hn with hn_eq | hlt
      · obtain rfl : j = 1 := by omega
        obtain rfl : n = p + 1 := by omega
        rw [getLast_greedyC_eq_of_eq
          (alphaC_mem_prefixConstrainedWords hj1 hjk (Nat.le_of_lt hi) hn)
          (gammaC_mem_prefixConstrainedWords hn)
          (alphaC_one_eq_gammaC (Nat.le_of_lt hi))]
        exact getLast_greedyC_gammaC_one_of_eq p
      · exact getLast_greedyC_alphaC hj1 hjk (Nat.le_of_lt hi) hn
          ((alphaC_ne_gammaC_iff hp le_rfl hi hj1 hjk hn).mpr (Or.inl hlt))

/-- Packaged generator, suffix-partitioning, and boundary-conditioned terminal-word theorem for
$\alpha_{n,k}^{i,j}$ when $p \ge 1$. -/
theorem theorem_3_6_part1_of_pos {n p k i j : ℕ} (hp : 1 ≤ p) (hk : 1 ≤ k) (hi : i < p)
    (hj1 : 1 ≤ j) (hjk : j ≤ k) (hn : (p + 1) * k ≤ n) :
    alphaC n p k i j ∈ genC n p k ∧ IsSuffixPartitioned (greedyC n p k (alphaC n p k i j)) ∧
      ((p + 1) * k < n ∨ (i, j) ≠ (0, k) ∨ k = 1 →
        (greedyC n p k (alphaC n p k i j)).getLast
          (greedyList_ne_nil (alphaC_mem_prefixConstrainedWords hj1 hjk (Nat.le_of_lt hi) hn)) =
          gammaC n k) :=
  ⟨alphaC_mem_genC hj1 hjk (Nat.le_of_lt hi) hn,
    isSuffixPartitioned_greedyC hn
      (alphaC_mem_prefixConstrainedWords hj1 hjk (Nat.le_of_lt hi) hn),
    (getLast_greedyC_alphaC_eq_gammaC_iff hp hk hi hj1 hjk hn).mpr⟩

/-- Packaged generator, suffix-partitioning, and terminal-word theorem for $\alpha_{n,k}$ when
$p = 0$. -/
theorem theorem_3_6_part1_zero {n k : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) :
    alphaCZero n k ∈ genC n 0 k ∧ IsSuffixPartitioned (greedyC n 0 k (alphaCZero n k)) ∧
      (greedyC n 0 k (alphaCZero n k)).getLast
        (greedyList_ne_nil (alphaCZero_mem_prefixConstrainedWords hn)) = gammaC n k :=
  ⟨alphaCZero_mem_genC hk hn,
    isSuffixPartitioned_greedyC (by omega) (alphaCZero_mem_prefixConstrainedWords hn),
    getLast_greedyC_alphaCZero hk hn⟩

/-- Packaged generator, suffix-partitioning, and terminal-word theorem for $\beta_{n,k}^j$ when
$pk + 1 \le j \le n - k - 1$. -/
theorem theorem_3_6_part2 {n p k j : ℕ} (hk : 1 ≤ k) (hj1 : p * k + 1 ≤ j) (hj2 : j + k + 1 ≤ n) :
    betaC n k j ∈ genC n p k ∧ IsSuffixPartitioned (greedyC n p k (betaC n k j)) ∧
      (greedyC n p k (betaC n k j)).getLast
        (greedyList_ne_nil
          (betaC_mem_prefixConstrainedWords (by omega) (by omega))) = gammaC n k :=
  have hn : (p + 1) * k ≤ n := by have := Nat.add_one_mul p k; omega
  ⟨betaC_mem_genC hk (by omega) (by omega),
    isSuffixPartitioned_greedyC hn (betaC_mem_prefixConstrainedWords (by omega) (by omega)),
    getLast_greedyC_betaC hk (by omega) (by omega)⟩

/-- Packaged generator, suffix-partitioning, and terminal-word theorem for $\gamma_{p+1, 1}$. -/
theorem theorem_3_6_part3_i (p : ℕ) :
    gammaC (p + 1) 1 ∈ genC (p + 1) p 1 ∧
      IsSuffixPartitioned (greedyC (p + 1) p 1 (gammaC (p + 1) 1)) ∧
      (greedyC (p + 1) p 1 (gammaC (p + 1) 1)).getLast
        (greedyList_ne_nil (gammaC_mem_prefixConstrainedWords (by omega))) =
        List.replicate p false ++ [true] := by
  refine ⟨gammaC_mem_genC le_rfl (by omega),
    isSuffixPartitioned_greedyC (by omega) (gammaC_mem_prefixConstrainedWords (by omega)), ?_⟩
  rw [getLast_greedyC_gammaC_one_of_eq p, gammaC_def]
  simp

/-- Packaged generator, suffix-partitioning, and terminal-word theorem for $\gamma_{n,k}$ when
$k$ is odd and $(p + 1)k < n$. -/
theorem theorem_3_6_part3_ii {n p k : ℕ} (hodd : Odd k) (hn : (p + 1) * k < n) :
    gammaC n k ∈ genC n p k ∧ IsSuffixPartitioned (greedyC n p k (gammaC n k)) ∧
      (greedyC n p k (gammaC n k)).getLast
        (greedyList_ne_nil (gammaC_mem_prefixConstrainedWords (Nat.le_of_lt hn))) =
        betaC n k (n - 1 - k) :=
  have hk1 : 1 ≤ k := by rcases hodd with ⟨m, rfl⟩; omega
  ⟨gammaC_mem_genC hk1 (Nat.le_of_lt hn),
    isSuffixPartitioned_greedyC (Nat.le_of_lt hn)
      (gammaC_mem_prefixConstrainedWords (Nat.le_of_lt hn)),
    getLast_greedyC_gammaC_odd_of_lt hodd hn⟩

/-- Packaged generator, suffix-partitioning, and terminal-word theorem for $\gamma_{n,k}$ when
$p \ge 1$, $k \ge 3$ is odd, and $n = (p + 1)k$. -/
theorem theorem_3_6_part3_iii_of_pos {n p k : ℕ} (hp : 1 ≤ p) (hk : 3 ≤ k) (hodd : Odd k)
    (hn : n = (p + 1) * k) :
    gammaC n k ∈ genC n p k ∧ IsSuffixPartitioned (greedyC n p k (gammaC n k)) ∧
      (greedyC n p k (gammaC n k)).getLast
        (greedyList_ne_nil (gammaC_mem_prefixConstrainedWords (by omega))) =
        alphaC n p k 1 (k - 1) :=
  ⟨gammaC_mem_genC (by omega) (by omega),
    isSuffixPartitioned_greedyC (by omega) (gammaC_mem_prefixConstrainedWords (by omega)),
    getLast_greedyC_gammaC_odd_of_eq_of_pos hp hk hodd hn⟩

/-- Packaged generator, suffix-partitioning, and terminal-word theorem for $\gamma_{k,k}$ when
$p = 0$ and $k \ge 1$. -/
theorem theorem_3_6_part3_iii_zero {k : ℕ} (hk : 1 ≤ k) :
    gammaC k k ∈ genC k 0 k ∧ IsSuffixPartitioned (greedyC k 0 k (gammaC k k)) ∧
      (greedyC k 0 k (gammaC k k)).getLast
        (greedyList_ne_nil (gammaC_mem_prefixConstrainedWords (by omega))) = alphaCZero k k :=
  ⟨gammaC_mem_genC hk (by omega),
    isSuffixPartitioned_greedyC (by omega) (gammaC_mem_prefixConstrainedWords (by omega)),
    getLast_greedyC_zero_gammaC_of_eq hk⟩

/-- Packaged generator, suffix-partitioning, and terminal-word theorem for $\gamma_{n,k}$ when
$p \ge 1$, $k \ge 1$ is even, and $(p + 1)k \le n$. -/
theorem theorem_3_6_part3_iv_of_pos {n p k : ℕ} (hp : 1 ≤ p) (hk : 1 ≤ k) (heven : Even k)
    (hn : (p + 1) * k ≤ n) :
    gammaC n k ∈ genC n p k ∧ IsSuffixPartitioned (greedyC n p k (gammaC n k)) ∧
      (greedyC n p k (gammaC n k)).getLast
        (greedyList_ne_nil (gammaC_mem_prefixConstrainedWords hn)) = alphaC n p k 1 k :=
  ⟨gammaC_mem_genC hk hn,
    isSuffixPartitioned_greedyC hn (gammaC_mem_prefixConstrainedWords hn),
    getLast_greedyC_gammaC_even_of_pos hp hk heven hn⟩

/-- Packaged generator, suffix-partitioning, and terminal-word theorem for $\gamma_{n,k}$ when
$p = 0$, $k \ge 1$ is even, and $k \le n$. -/
theorem theorem_3_6_part3_iv_zero {n k : ℕ} (hk : 1 ≤ k) (heven : Even k) (hn : k ≤ n) :
    gammaC n k ∈ genC n 0 k ∧ IsSuffixPartitioned (greedyC n 0 k (gammaC n k)) ∧
      (greedyC n 0 k (gammaC n k)).getLast
        (greedyList_ne_nil (gammaC_mem_prefixConstrainedWords (by simpa using hn))) =
        alphaCZero n k :=
  ⟨gammaC_mem_genC hk (by simpa using hn),
    isSuffixPartitioned_greedyC (by simpa using hn)
      (gammaC_mem_prefixConstrainedWords (by simpa using hn)),
    getLast_greedyC_zero_gammaC_even hk heven hn⟩

/-! ## The $k = 0$ Boundary in $F_n(2,k)$ -/

private lemma gammaFib_zero_eq_replicate (n : ℕ) : gammaFib n 0 = List.replicate n false := by
  change List.replicate (n - 2 * 0) false ++ altZeroOne 0 = List.replicate n false
  simp

/-- At $k = 0$, $\textit{GenF}(n,0) = \{0^n\}$. -/
theorem genF_zero (n : ℕ) : genF n 0 = {List.replicate n false} := by
  ext α
  rw [mem_genF_iff, fibWeightWords_two_zero, Finset.mem_singleton]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun w hw ↦ ?_⟩⟩
  subst h
  rw [Finset.mem_singleton] at hw
  rw [hw]
  change List.replicate n false ∈ greedyList (fibWeightWords n 2 0) (List.replicate n false)
  exact mem_greedyList_self (by rw [fibWeightWords_two_zero, Finset.mem_singleton])

/-- At $k = 0$, $|\textit{GenF}(n,0)| = 1$. -/
theorem card_genF_zero (n : ℕ) : (genF n 0).card = 1 := by
  rw [genF_zero, Finset.card_singleton]

/-- At $k = 0$, $\mathcal{F}(\gamma_{n,0}) = [\gamma_{n,0}]$. -/
theorem greedyFib_zero_singleton (n : ℕ) : greedyFib n 0 (gammaFib n 0) = [gammaFib n 0] := by
  have hS : fibWeightWords n 2 0 = {gammaFib n 0} := by
    rw [fibWeightWords_two_zero, gammaFib_zero_eq_replicate]
  have hα : gammaFib n 0 ∈ fibWeightWords n 2 0 := by simp [hS]
  have hnone : greedyNext (fibWeightWords n 2 0) [gammaFib n 0] (gammaFib n 0) = none :=
    greedyNext_eq_none_iff.mpr fun _ _ _ hs ↦ by simp [hS] at hs; simp [hs]
  change greedyList (fibWeightWords n 2 0) (gammaFib n 0) = [gammaFib n 0]
  simp [greedyList_def, hα, greedyAux_of_greedyNext_eq_none _ hnone]

/-- At $k = 0$, the last word of $\mathcal{F}(\gamma_{n,0})$ is $\gamma_{n,0}$. -/
theorem getLast_greedyFib_zero (n : ℕ) :
    (greedyFib n 0 (gammaFib n 0)).getLast
      (greedyList_ne_nil (gammaFib_mem_fibWeightWords (Nat.zero_le n))) = gammaFib n 0 := by
  simp [greedyFib_zero_singleton]

/-- Counterexample showing that at $k = 0$ ($n = 2$, $i = 0$), $\alpha_{2,0}^0 = 1000$ fails to
lie in $F_2(2,0)$ or $\textit{GenF}(2,0)$, and $\mathcal{F}(\gamma_{2,0})$ ends at $\gamma_{2,0}
\ne \alpha_{2,0}^0$. -/
theorem counterexample_theorem_3_2_k_zero :
    (1 ≤ 2 ∧ 2 * 0 ≤ 2 ∧ 0 ≤ 2 - 2 * 0) ∧
      alphaFib 2 0 0 ∉ fibWeightWords 2 2 0 ∧
      alphaFib 2 0 0 ∉ genF 2 0 ∧
      (greedyFib 2 0 (gammaFib 2 0)).getLast
        (greedyList_ne_nil (gammaFib_mem_fibWeightWords (Nat.zero_le 2))) ≠ alphaFib 2 0 0 := by
  have hα : alphaFib 2 0 0 = [true, false, false, false] := by
    change List.replicate 0 false ++ [true] ++ altZeroOne (0 - 1) ++
      List.replicate (2 + 1 - 2 * 0 - 0) false = [true, false, false, false]
    simp
  refine ⟨by omega, ?_, ?_, ?_⟩
  · rw [hα, fibWeightWords_two_zero, Finset.mem_singleton]
    decide
  · rw [hα, genF_zero, Finset.mem_singleton]
    decide
  · rw [getLast_greedyFib_zero, gammaFib_zero_eq_replicate, hα]
    decide

/-- Counterexample showing that at $k = 0$ and $n = 1$, $n \ge 2k - 1$ holds while
$|\textit{GenF}(1,0)| = 1 \ne 1 - 2 \cdot 0 + 2$. -/
theorem counterexample_prop_3_5_k_zero :
    ((1 : ℤ) ≥ 2 * 0 - 1) ∧ ((genF 1 0).card : ℤ) ≠ 1 - 2 * 0 + 2 := by
  rw [card_genF_zero]
  norm_num

/-! ## The $k = 0$ Boundary in $C_n(p,k)$ -/

/-- At $k = 0$ and $p \in \mathbb{N}$, $\textit{Gen}_p(n,0) = \{0^n\}$. -/
theorem genC_zero_weight (n p : ℕ) : genC n p 0 = {List.replicate n false} := by
  ext α
  rw [mem_genC_iff, prefixConstrainedWords_zero_weight, Finset.mem_singleton]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun w hw ↦ ?_⟩⟩
  subst h
  rw [Finset.mem_singleton] at hw
  rw [hw]
  change List.replicate n false ∈
    greedyList (prefixConstrainedWords n p 0) (List.replicate n false)
  exact mem_greedyList_self (by simp)

/-- At $k = 0$ and $p \in \mathbb{N}$, $|\textit{Gen}_p(n,0)| = 1$. -/
theorem card_genC_zero_weight (n p : ℕ) : (genC n p 0).card = 1 := by
  rw [genC_zero_weight, Finset.card_singleton]

/-- At $k = 0$ and $p \in \mathbb{R}$, $\textit{Gen}_p(n,0) = \{0^n\}$. -/
theorem genRealC_zero_weight (n : ℕ) (p : ℝ) : genRealC n p 0 = {List.replicate n false} := by
  ext α
  rw [mem_genRealC_iff, realPrefixConstrainedWords_zero_weight, Finset.mem_singleton]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun w hw ↦ ?_⟩⟩
  subst h
  rw [Finset.mem_singleton] at hw
  rw [hw, greedyRealC_zero_weight, List.mem_singleton]

/-- At $k = 0$ and $p \in \mathbb{R}$, $|\textit{Gen}_p(n,0)| = 1$. -/
theorem card_genRealC_zero_weight (n : ℕ) (p : ℝ) : (genRealC n p 0).card = 1 := by
  rw [genRealC_zero_weight, Finset.card_singleton]

/-- Counterexamples at $k = 0$ showing that the $n - k + 1 - p$ cardinality formula and
set-decomposition formula for $\textit{Gen}_p(n,k)$ fail without $k \ge 1$. -/
theorem counterexample_prop_3_9_k_zero :
    ((1 : ℕ) ≥ (0 + 1) * 0 ∧ ((genC 1 0 0).card : ℤ) ≠ 1 - 0 + 1 - 0) ∧
      ((2 : ℕ) ≥ (1 + 1) * 0 ∧ ((genC 2 1 0).card : ℤ) ≠ 2 - 0 + 1 - 1) ∧
      ((0 : ℕ) ≥ (1 + 1) * 0 ∧
        genC 0 1 0 ≠
          ((Finset.Icc 1 0).biUnion fun j ↦
            (Finset.Ico 0 1).image fun i ↦ alphaC 0 1 0 i j) ∪
            ((Finset.Icc (1 * 0 + 1) (0 - 0)).image (betaC 0 0)) ∧
        ((genC 0 1 0).card : ℤ) ≠ 0 - 0 + 1 - 1) := by
  rw [card_genC_zero_weight 1 0, card_genC_zero_weight 2 1, card_genC_zero_weight 0 1,
    genC_zero_weight 0 1]
  refine ⟨⟨by omega, by norm_num⟩, ⟨by omega, by norm_num⟩, ⟨by omega, ?_, by norm_num⟩⟩
  have h1 : Finset.Icc 1 0 = ∅ := Finset.Icc_eq_empty (by omega)
  rw [h1]
  simp

/-- Counterexample at $k = 0$, $p = 1/2$, $n = 2$ showing that $0 < p$ and $(p + 1)k \le n$ hold
while $|\textit{Gen}_{1/2}(2, 0)| = 1 \ne 2 - 0 + 1 - \lceil 1/2 \rceil$. -/
theorem counterexample_thm_3_11_k_zero :
    (0 < (1 / 2 : ℝ)) ∧ ((1 / 2 : ℝ) + 1) * (0 : ℝ) ≤ (2 : ℝ) ∧
      ((genRealC 2 (1 / 2 : ℝ) 0).card : ℤ) ≠ (2 : ℤ) - 0 + 1 - ⌈(1 / 2 : ℝ)⌉₊ := by
  have hceil : ⌈(1 / 2 : ℝ)⌉₊ = 1 := by
    rw [Nat.ceil_eq_iff (by omega)]
    norm_num
  rw [card_genRealC_zero_weight, hceil]
  norm_num

/-! ## Intended-Domain Non-Vacuity Witnesses -/

/-- Concrete multi-word witness for Theorem 3.2 and Proposition 3.5 at $n = 5, k = 2$:
$|\textit{GenF}(5,2)| = 3$, with distinct generators $\alpha_{5,2}^0 \ne \gamma_{5,2}$ yielding
suffix-partitioned greedy Gray codes. -/
theorem witness_theorem_3_2_and_prop_3_5 :
    alphaFib 5 2 0 ∈ genF 5 2 ∧
      IsSuffixPartitioned (greedyFib 5 2 (alphaFib 5 2 0)) ∧
      gammaFib 5 2 ∈ genF 5 2 ∧
      IsSuffixPartitioned (greedyFib 5 2 (gammaFib 5 2)) ∧
      alphaFib 5 2 0 ≠ gammaFib 5 2 ∧
      (genF 5 2).card = 3 := by
  have h1 := theorem_3_2_part1 (n := 5) (k := 2) (i := 0) (by omega) (by omega) (by omega)
  have h2 := theorem_3_2_part2 (n := 5) (k := 2) (by omega) (by omega)
  have hc := card_genF (n := 5) (k := 2) (by omega) (by omega)
  refine ⟨h1.1, h1.2.1, h2.1, h2.2.1, ?_, by omega⟩
  change List.replicate 0 false ++ [true] ++ altZeroOne (2 - 1) ++
    List.replicate (5 + 1 - 2 * 2 - 0) false ≠
    List.replicate (5 - 2 * 2) false ++ altZeroOne 2
  decide

/-- Concrete multi-word witness for Theorem 3.6 and Proposition 3.9 at $n = 5, p = 1, k = 2$:
$|C_5(1,2)| = 5$, $|\textit{Gen}_1(5,2)| = 3$, and $\alpha_{5,2}^{0,1}, \gamma_{5,2}$ are distinct
generators producing suffix-partitioned greedy Gray codes. -/
theorem witness_theorem_3_6_and_prop_3_9 :
    (prefixConstrainedWords 5 1 2).card = 5 ∧
      alphaC 5 1 2 0 1 ∈ genC 5 1 2 ∧
      IsSuffixPartitioned (greedyC 5 1 2 (alphaC 5 1 2 0 1)) ∧
      gammaC 5 2 ∈ genC 5 1 2 ∧
      IsSuffixPartitioned (greedyC 5 1 2 (gammaC 5 2)) ∧
      alphaC 5 1 2 0 1 ≠ gammaC 5 2 ∧
      (genC 5 1 2).card = 3 := by
  have h1 := theorem_3_6_part1_of_pos (n := 5) (p := 1) (k := 2) (i := 0) (j := 1)
    le_rfl (by omega) (by omega) le_rfl (by omega) (by omega)
  have h3 := theorem_3_6_part3_iv_of_pos (n := 5) (p := 1) (k := 2)
    le_rfl (by omega) ⟨1, rfl⟩ (by omega)
  have hne : alphaC 5 1 2 0 1 ≠ gammaC 5 2 :=
    (alphaC_ne_gammaC_iff le_rfl (by omega) (by omega) le_rfl (by omega) (by omega)).mpr
      (Or.inl (by omega))
  have hcardC := card_prefixConstrainedWords 5 1 2 (by omega) (by omega)
  have hcardG := card_genC (n := 5) (p := 1) (k := 2) (by omega) (by omega)
  refine ⟨?_, h1.1, h1.2.1, h3.1, h3.2.1, hne, by omega⟩
  rw [hcardC]
  decide

/-- Concrete non-integer real-parameter witness for Theorem 3.11 at $p = 3/2, k = 2, n = 6$:
$0 \le p$, $(p + 1)k \le n$, $\gamma_{6,2} \in \textit{Gen}_{3/2}(6,2)$,
$\mathcal{D}_{3/2}(\gamma_{6,2})$ is suffix-partitioned, and $|\textit{Gen}_{3/2}(6,2)| = 3$. -/
theorem witness_theorem_3_11_noninteger :
    (0 : ℝ) ≤ (3 / 2 : ℝ) ∧
      ((3 / 2 : ℝ) + 1) * (2 : ℝ) ≤ (6 : ℝ) ∧
      gammaC 6 2 ∈ genRealC 6 (3 / 2 : ℝ) 2 ∧
      IsSuffixPartitioned (greedyRealC 6 (3 / 2 : ℝ) 2 (gammaC 6 2)) ∧
      (genRealC 6 (3 / 2 : ℝ) 2).card = 3 := by
  have hp : (0 : ℝ) ≤ (3 / 2 : ℝ) := by norm_num
  have hn : ((3 / 2 : ℝ) + 1) * (2 : ℝ) ≤ (6 : ℝ) := by norm_num
  have hmin : minPrefixLen (3 / 2 : ℝ) 2 ≤ 6 := (minPrefixLen_le_iff hp).mpr hn
  have hceil : ⌈(3 / 2 : ℝ)⌉₊ = 2 := by
    rw [Nat.ceil_eq_iff (by omega)]
    norm_num
  have hcard := card_genRealC (n := 6) (k := 2) (p := (3 / 2 : ℝ)) hp (by omega) hn
  rw [hceil] at hcard
  exact ⟨hp, hn, gammaC_mem_genRealC hp (by omega) hmin,
    isSuffixPartitioned_greedyRealC hp (gammaC_mem_realPrefixConstrainedWords hp hmin),
    by omega⟩

end Papers.arxiv_2406_16405
