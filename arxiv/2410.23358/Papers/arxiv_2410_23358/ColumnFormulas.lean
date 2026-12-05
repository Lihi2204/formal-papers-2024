module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Boalch, "Counting the fission trees
   and nonabelian Hodge graphs (untwisted case)", arXiv:2410.23358,
   https://arxiv.org/abs/2410.23358, DOI: https://doi.org/10.1016/j.geomphys.2025.105512.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_23358.FissionTreeEuler

/-!
# Explicit Column Formulas and Table 1 for Untwisted Multiplicity-1 Fission Trees

This module formalizes §2.3 (`lines 731–977`) and Appendix A (`\label{prop: sqsq}`,
`lines 1803–1888`) of Philip Boalch, *Counting the fission trees and nonabelian Hodge graphs*
(`arXiv:2410.23358v3`):

1. **Computable Euler-transform dynamic programming (`phiRowRevList`, `PhiTable`, `phiTable`)**:
   proves `Phi_eq_PhiTable` and `phi_eq_phiTable` via
   `Phi_eq_card_iteratedEulerSet_seedGradedSet`, `card_eulerSet_eq_weightedPartitionCount`, and
   `Combinatorics.weightedPartitionRevList_spec`.
2. **Closed-form column formulas for all $k \in \mathbb{N}$**:
   - Column $n = 2$ (App. A Lemma 18(1)): $\phi(k, 2) = 1$ for all $k \ge 1$.
   - Column $n = 3$ (App. A Lemma 18(2)): $\phi(k, 3) = k$ for all $k \in \mathbb{N}$.
   - Column $n = 4$ (§2.3 & App. A Proposition `\ref{prop: sqsq}`): $\phi(k, 4) = k^2$ for all
     $k \in \mathbb{N}$, together with the inductive tree-extension decomposition
     $k^2 = (k - 1)^2 + 1 + 2(k - 2) + 2$ for $k \ge 2$.
   - Column $n = 5$ (§2.3): $6\,\phi(k, 5) = k(5k^2 - 3k + 4)$ for all $k \in \mathbb{N}$.
   - Column $n = 6$ (§2.3): $3\,\phi(k, 6) = k(2k^3 - 2k^2 + 4k - 1)$ for all $k \in \mathbb{N}$.
3. **Table 1 (`0 ≤ k ≤ 10`, `1 ≤ n ≤ 10`) and double-partition counts (`\Phi(3, n)`)**:
   exact verification of all $11 \times 10$ entries of Table 1 and Cayley's double-partition
   sequence $1, 3, 6, 14, 27, 58, 111, 223, 424, 817$.
-/

@[expose] public section

namespace Papers.arxiv_2410_23358

/-! ### Computable quadratic-time Euler-transform table -/

/-- Reverse-ordered row list `[Φ(k, n), Φ(k, n - 1), ..., Φ(k, 1), *]` built by iterating
`Combinatorics.weightedPartitionRevList` `k` times from the seed `[0, ..., 0, 1, 0]`. -/
def phiRowRevList : ℕ → ℕ → List ℕ
  | 0, n => List.ofFn fun i : Fin (n + 1) ↦ if i.val + 1 = n then 1 else 0
  | k + 1, n =>
    let prev := phiRowRevList k n
    Combinatorics.weightedPartitionRevList (fun d ↦ prev.getD (n - d) 0) n

/-- Specification of `phiRowRevList k n`: length `n + 1` and entry `i < n` equal to
`Phi k (n - i)`. -/
theorem phiRowRevList_spec (k n : ℕ) :
    (phiRowRevList k n).length = n + 1 ∧
      ∀ i < n, (phiRowRevList k n).getD i 0 = Phi k (n - i) := by
  induction k with
  | zero =>
    refine ⟨by simp [phiRowRevList], fun i hi ↦ ?_⟩
    simp only [phiRowRevList, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    have hlt : i < n + 1 := by omega
    simp only [hlt, ↓reduceDIte, Option.getD_some]
    split_ifs with h
    · have h1 : n - i = 1 := by omega
      rw [h1, Phi_zero, phi_zero_one]
    · rw [Phi_zero, phi_zero_of_one_lt (by omega)]
  | succ k ih =>
    obtain ⟨hlen, hget⟩ := ih
    set prev := phiRowRevList k n
    have hprev_eq : ∀ d, 1 ≤ d → d ≤ n → prev.getD (n - d) 0 = Phi k d := by
      intro d hd1 hdn
      have h1 := hget (n - d) (by omega)
      have hsub : n - (n - d) = d := by omega
      rwa [hsub] at h1
    have hwp_eq : ∀ m, 1 ≤ m → m ≤ n →
        Combinatorics.weightedPartitionCount (fun d ↦ prev.getD (n - d) 0) m = Phi (k + 1) m := by
      intro m hm1 hmn
      let i : ℕ+ := ⟨m, hm1⟩
      change Combinatorics.weightedPartitionCount (fun d ↦ prev.getD (n - d) 0) (i : ℕ) =
        Phi (k + 1) (i : ℕ)
      rw [Phi_eq_card_iteratedEulerSet_seedGradedSet (k + 1) i, iteratedEulerSet_succ_apply,
        card_eulerSet_eq_weightedPartitionCount]
      refine Combinatorics.weightedPartitionCount_congr fun d hd1 hdm ↦ ?_
      rw [hprev_eq d hd1 (le_trans hdm hmn), gradedCount_def]
      rcases d with _ | d'
      · omega
      · dsimp only
        rw [← Phi_eq_card_iteratedEulerSet_seedGradedSet k ⟨d' + 1, Nat.succ_pos d'⟩]
        rfl
    have hspec := Combinatorics.weightedPartitionRevList_spec (fun d ↦ prev.getD (n - d) 0) n
    refine ⟨hspec.1, fun i hi ↦ ?_⟩
    rw [phiRowRevList, hspec.2 i (Nat.le_of_lt hi), hwp_eq (n - i) (by omega) (by omega)]

/-- Computable dynamic-programming evaluator for $\Phi(k, n)$. -/
def PhiTable (k n : ℕ) : ℕ :=
  if n = 0 then 0 else (phiRowRevList k n).getD 0 0

/-- Computable dynamic-programming evaluator for $\phi(k, n)$. -/
def phiTable (k n : ℕ) : ℕ :=
  match k with
  | 0 => PhiTable 0 n
  | k' + 1 => PhiTable (k' + 1) n - PhiTable k' n

/-- `PhiTable k n` equals `Phi k n` for all `k, n`. -/
theorem Phi_eq_PhiTable (k n : ℕ) : Phi k n = PhiTable k n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [PhiTable]
  · have h := (phiRowRevList_spec k n).2 0 hn
    have hne : n ≠ 0 := by omega
    simpa [PhiTable, hne] using h.symm

/-- `phiTable k n` equals `phi k n` for all `k, n`. -/
theorem phi_eq_phiTable (k n : ℕ) : phi k n = phiTable k n := by
  cases k with
  | zero => rw [← Phi_zero, Phi_eq_PhiTable, phiTable]
  | succ k' =>
    rw [phi_eq_Phi_sub_Phi_pred (Nat.succ_pos k'), Nat.succ_sub_one,
      Phi_eq_PhiTable (k' + 1) n, Phi_eq_PhiTable k' n, phiTable]

/-! ### Euler divisor-sum polynomial step formulas for small weights -/

private theorem Phi_succ_eq_weightedPartitionCount (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    Phi (k + 1) n = Combinatorics.weightedPartitionCount (Phi k) n := by
  let i : ℕ+ := ⟨n, hn⟩
  change Phi (k + 1) (i : ℕ) = Combinatorics.weightedPartitionCount (Phi k) (i : ℕ)
  rw [Phi_eq_card_iteratedEulerSet_seedGradedSet (k + 1) i, iteratedEulerSet_succ_apply,
    card_eulerSet_eq_weightedPartitionCount]
  refine Combinatorics.weightedPartitionCount_congr fun d hd1 _ ↦ ?_
  rw [gradedCount_def]
  rcases d with _ | d'
  · omega
  · dsimp only
    rw [← Phi_eq_card_iteratedEulerSet_seedGradedSet k ⟨d' + 1, Nat.succ_pos d'⟩]
    rfl

private theorem weightedDivisorSum_two_eq (α : ℕ → ℕ) :
    Combinatorics.weightedDivisorSum α 2 = α 1 + 2 * α 2 := by
  rw [Combinatorics.weightedDivisorSum_def, show (2 : ℕ).divisors = {1, 2} by decide,
    Finset.sum_pair (by decide)]
  ring

private theorem weightedDivisorSum_three_eq (α : ℕ → ℕ) :
    Combinatorics.weightedDivisorSum α 3 = α 1 + 3 * α 3 := by
  rw [Combinatorics.weightedDivisorSum_def, show (3 : ℕ).divisors = {1, 3} by decide,
    Finset.sum_pair (by decide)]
  ring

private theorem weightedDivisorSum_four_eq (α : ℕ → ℕ) :
    Combinatorics.weightedDivisorSum α 4 = α 1 + 2 * α 2 + 4 * α 4 := by
  rw [Combinatorics.weightedDivisorSum_def, show (4 : ℕ).divisors = {1, 2, 4} by decide,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  ring

private theorem weightedDivisorSum_five_eq (α : ℕ → ℕ) :
    Combinatorics.weightedDivisorSum α 5 = α 1 + 5 * α 5 := by
  rw [Combinatorics.weightedDivisorSum_def, show (5 : ℕ).divisors = {1, 5} by decide,
    Finset.sum_pair (by decide)]
  ring

private theorem weightedDivisorSum_six_eq (α : ℕ → ℕ) :
    Combinatorics.weightedDivisorSum α 6 = α 1 + 2 * α 2 + 3 * α 3 + 6 * α 6 := by
  rw [Combinatorics.weightedDivisorSum_def, show (6 : ℕ).divisors = {1, 2, 3, 6} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  ring

private theorem weightedPartitionCount_one_rat (α : ℕ → ℕ) :
    (Combinatorics.weightedPartitionCount α 1 : ℚ) = (α 1 : ℚ) := by
  have h := Combinatorics.mul_weightedPartitionCount_eq_sum_Icc α 1
  rw [show Finset.Icc 1 1 = {1} by decide, Finset.sum_singleton] at h
  simp only [Combinatorics.weightedDivisorSum_one, Combinatorics.weightedPartitionCount_zero,
    Nat.sub_self, one_mul, mul_one] at h
  exact_mod_cast h

private theorem weightedPartitionCount_two_rat (α : ℕ → ℕ) :
    (Combinatorics.weightedPartitionCount α 2 : ℚ) =
      (α 2 : ℚ) + (α 1 : ℚ) * ((α 1 : ℚ) + 1) / 2 := by
  have h := Combinatorics.mul_weightedPartitionCount_eq_sum_Icc α 2
  rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide)] at h
  simp only [Combinatorics.weightedDivisorSum_one, weightedDivisorSum_two_eq,
    Combinatorics.weightedPartitionCount_one, Combinatorics.weightedPartitionCount_zero,
    Nat.reduceSub, mul_one] at h
  have hq : (2 : ℚ) * (Combinatorics.weightedPartitionCount α 2 : ℚ) =
      (α 1 : ℚ) * (α 1 : ℚ) + ((α 1 : ℚ) + 2 * (α 2 : ℚ)) := by exact_mod_cast h
  linarith

private theorem weightedPartitionCount_three_rat (α : ℕ → ℕ) :
    (Combinatorics.weightedPartitionCount α 3 : ℚ) =
      (α 3 : ℚ) + (α 2 : ℚ) * (α 1 : ℚ) +
        (α 1 : ℚ) * ((α 1 : ℚ) + 1) * ((α 1 : ℚ) + 2) / 6 := by
  have h := Combinatorics.mul_weightedPartitionCount_eq_sum_Icc α 3
  rw [show Finset.Icc 1 3 = {1, 2, 3} by decide,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at h
  simp only [Combinatorics.weightedDivisorSum_one, weightedDivisorSum_two_eq,
    weightedDivisorSum_three_eq, Combinatorics.weightedPartitionCount_one,
    Combinatorics.weightedPartitionCount_zero, Nat.reduceSub, mul_one] at h
  have hnat : 3 * Combinatorics.weightedPartitionCount α 3 =
      α 1 * Combinatorics.weightedPartitionCount α 2 +
        (α 1 + 2 * α 2) * α 1 + (α 1 + 3 * α 3) := by linarith
  have hp2 := weightedPartitionCount_two_rat α
  have hq : (3 : ℚ) * (Combinatorics.weightedPartitionCount α 3 : ℚ) =
      (α 1 : ℚ) * (Combinatorics.weightedPartitionCount α 2 : ℚ) +
        ((α 1 : ℚ) + 2 * (α 2 : ℚ)) * (α 1 : ℚ) +
        ((α 1 : ℚ) + 3 * (α 3 : ℚ)) := by exact_mod_cast hnat
  rw [hp2] at hq
  linarith

private theorem weightedPartitionCount_four_rat (α : ℕ → ℕ) :
    (Combinatorics.weightedPartitionCount α 4 : ℚ) =
      (α 4 : ℚ) + (α 3 : ℚ) * (α 1 : ℚ) +
        (α 2 : ℚ) * ((α 2 : ℚ) + 1) / 2 +
        (α 2 : ℚ) * (α 1 : ℚ) * ((α 1 : ℚ) + 1) / 2 +
        (α 1 : ℚ) * ((α 1 : ℚ) + 1) * ((α 1 : ℚ) + 2) * ((α 1 : ℚ) + 3) / 24 := by
  have h := Combinatorics.mul_weightedPartitionCount_eq_sum_Icc α 4
  rw [show Finset.Icc 1 4 = {1, 2, 3, 4} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at h
  simp only [Combinatorics.weightedDivisorSum_one, weightedDivisorSum_two_eq,
    weightedDivisorSum_three_eq, weightedDivisorSum_four_eq,
    Combinatorics.weightedPartitionCount_one, Combinatorics.weightedPartitionCount_zero,
    Nat.reduceSub, mul_one] at h
  have hnat : 4 * Combinatorics.weightedPartitionCount α 4 =
      α 1 * Combinatorics.weightedPartitionCount α 3 +
        (α 1 + 2 * α 2) * Combinatorics.weightedPartitionCount α 2 +
        (α 1 + 3 * α 3) * α 1 + (α 1 + 2 * α 2 + 4 * α 4) := by linarith
  have hp2 := weightedPartitionCount_two_rat α
  have hp3 := weightedPartitionCount_three_rat α
  have hq : (4 : ℚ) * (Combinatorics.weightedPartitionCount α 4 : ℚ) =
      (α 1 : ℚ) * (Combinatorics.weightedPartitionCount α 3 : ℚ) +
        ((α 1 : ℚ) + 2 * (α 2 : ℚ)) * (Combinatorics.weightedPartitionCount α 2 : ℚ) +
        ((α 1 : ℚ) + 3 * (α 3 : ℚ)) * (α 1 : ℚ) +
        ((α 1 : ℚ) + 2 * (α 2 : ℚ) + 4 * (α 4 : ℚ)) := by exact_mod_cast hnat
  rw [hp2, hp3] at hq
  linarith

private theorem weightedPartitionCount_five_rat (α : ℕ → ℕ) :
    (Combinatorics.weightedPartitionCount α 5 : ℚ) =
      (α 5 : ℚ) + (α 4 : ℚ) * (α 1 : ℚ) + (α 3 : ℚ) * (α 2 : ℚ) +
        (α 3 : ℚ) * (α 1 : ℚ) * ((α 1 : ℚ) + 1) / 2 +
        (α 2 : ℚ) * ((α 2 : ℚ) + 1) / 2 * (α 1 : ℚ) +
        (α 2 : ℚ) * (α 1 : ℚ) * ((α 1 : ℚ) + 1) * ((α 1 : ℚ) + 2) / 6 +
        (α 1 : ℚ) * ((α 1 : ℚ) + 1) * ((α 1 : ℚ) + 2) *
          ((α 1 : ℚ) + 3) * ((α 1 : ℚ) + 4) / 120 := by
  have h := Combinatorics.mul_weightedPartitionCount_eq_sum_Icc α 5
  rw [show Finset.Icc 1 5 = {1, 2, 3, 4, 5} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at h
  simp only [Combinatorics.weightedDivisorSum_one, weightedDivisorSum_two_eq,
    weightedDivisorSum_three_eq, weightedDivisorSum_four_eq, weightedDivisorSum_five_eq,
    Combinatorics.weightedPartitionCount_one, Combinatorics.weightedPartitionCount_zero,
    Nat.reduceSub, mul_one] at h
  have hnat : 5 * Combinatorics.weightedPartitionCount α 5 =
      α 1 * Combinatorics.weightedPartitionCount α 4 +
        (α 1 + 2 * α 2) * Combinatorics.weightedPartitionCount α 3 +
        (α 1 + 3 * α 3) * Combinatorics.weightedPartitionCount α 2 +
        (α 1 + 2 * α 2 + 4 * α 4) * α 1 + (α 1 + 5 * α 5) := by linarith
  have hp2 := weightedPartitionCount_two_rat α
  have hp3 := weightedPartitionCount_three_rat α
  have hp4 := weightedPartitionCount_four_rat α
  have hq : (5 : ℚ) * (Combinatorics.weightedPartitionCount α 5 : ℚ) =
      (α 1 : ℚ) * (Combinatorics.weightedPartitionCount α 4 : ℚ) +
        ((α 1 : ℚ) + 2 * (α 2 : ℚ)) * (Combinatorics.weightedPartitionCount α 3 : ℚ) +
        ((α 1 : ℚ) + 3 * (α 3 : ℚ)) * (Combinatorics.weightedPartitionCount α 2 : ℚ) +
        ((α 1 : ℚ) + 2 * (α 2 : ℚ) + 4 * (α 4 : ℚ)) * (α 1 : ℚ) +
        ((α 1 : ℚ) + 5 * (α 5 : ℚ)) := by exact_mod_cast hnat
  rw [hp2, hp3, hp4] at hq
  linarith

private theorem weightedPartitionCount_six_rat (α : ℕ → ℕ) :
    (Combinatorics.weightedPartitionCount α 6 : ℚ) =
      (α 6 : ℚ) + (α 5 : ℚ) * (α 1 : ℚ) + (α 4 : ℚ) * (α 2 : ℚ) +
        (α 3 : ℚ) * ((α 3 : ℚ) + 1) / 2 +
        (α 4 : ℚ) * (α 1 : ℚ) * ((α 1 : ℚ) + 1) / 2 +
        (α 3 : ℚ) * (α 2 : ℚ) * (α 1 : ℚ) +
        (α 2 : ℚ) * ((α 2 : ℚ) + 1) * ((α 2 : ℚ) + 2) / 6 +
        (α 3 : ℚ) * (α 1 : ℚ) * ((α 1 : ℚ) + 1) * ((α 1 : ℚ) + 2) / 6 +
        (α 2 : ℚ) * ((α 2 : ℚ) + 1) / 2 * (α 1 : ℚ) * ((α 1 : ℚ) + 1) / 2 +
        (α 2 : ℚ) * (α 1 : ℚ) * ((α 1 : ℚ) + 1) * ((α 1 : ℚ) + 2) * ((α 1 : ℚ) + 3) / 24 +
        (α 1 : ℚ) * ((α 1 : ℚ) + 1) * ((α 1 : ℚ) + 2) *
          ((α 1 : ℚ) + 3) * ((α 1 : ℚ) + 4) * ((α 1 : ℚ) + 5) / 720 := by
  have h := Combinatorics.mul_weightedPartitionCount_eq_sum_Icc α 6
  rw [show Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at h
  simp only [Combinatorics.weightedDivisorSum_one, weightedDivisorSum_two_eq,
    weightedDivisorSum_three_eq, weightedDivisorSum_four_eq, weightedDivisorSum_five_eq,
    weightedDivisorSum_six_eq, Combinatorics.weightedPartitionCount_one,
    Combinatorics.weightedPartitionCount_zero, Nat.reduceSub, mul_one] at h
  have hnat : 6 * Combinatorics.weightedPartitionCount α 6 =
      α 1 * Combinatorics.weightedPartitionCount α 5 +
        (α 1 + 2 * α 2) * Combinatorics.weightedPartitionCount α 4 +
        (α 1 + 3 * α 3) * Combinatorics.weightedPartitionCount α 3 +
        (α 1 + 2 * α 2 + 4 * α 4) * Combinatorics.weightedPartitionCount α 2 +
        (α 1 + 5 * α 5) * α 1 + (α 1 + 2 * α 2 + 3 * α 3 + 6 * α 6) := by linarith
  have hp2 := weightedPartitionCount_two_rat α
  have hp3 := weightedPartitionCount_three_rat α
  have hp4 := weightedPartitionCount_four_rat α
  have hp5 := weightedPartitionCount_five_rat α
  have hq : (6 : ℚ) * (Combinatorics.weightedPartitionCount α 6 : ℚ) =
      (α 1 : ℚ) * (Combinatorics.weightedPartitionCount α 5 : ℚ) +
        ((α 1 : ℚ) + 2 * (α 2 : ℚ)) * (Combinatorics.weightedPartitionCount α 4 : ℚ) +
        ((α 1 : ℚ) + 3 * (α 3 : ℚ)) * (Combinatorics.weightedPartitionCount α 3 : ℚ) +
        ((α 1 : ℚ) + 2 * (α 2 : ℚ) + 4 * (α 4 : ℚ)) *
          (Combinatorics.weightedPartitionCount α 2 : ℚ) +
        ((α 1 : ℚ) + 5 * (α 5 : ℚ)) * (α 1 : ℚ) +
        ((α 1 : ℚ) + 2 * (α 2 : ℚ) + 3 * (α 3 : ℚ) + 6 * (α 6 : ℚ)) := by exact_mod_cast hnat
  rw [hp2, hp3, hp4, hp5] at hq
  linarith

/-! ### Closed-form column formulas (§2.3 & Appendix A) -/

/-- For every $k \in \mathbb{N}$, $\Phi(k, 1) = 1$. -/
theorem Phi_one_right (k : ℕ) : Phi k 1 = 1 := by
  induction k with
  | zero => rw [Phi_zero, phi_zero_one]
  | succ k ih =>
    have hq : (Phi (k + 1) 1 : ℚ) = (Phi k 1 : ℚ) := by
      rw [Phi_succ_eq_weightedPartitionCount k (by omega), weightedPartitionCount_one_rat]
    exact Nat.cast_injective hq |>.trans ih

/-- For every $k \in \mathbb{N}$, $\Phi(k, 2) = k$. -/
theorem Phi_two_right (k : ℕ) : Phi k 2 = k := by
  induction k with
  | zero => rw [Phi_zero, phi_zero_of_one_lt (by omega)]
  | succ k ih =>
    have h1 : (Phi k 1 : ℚ) = 1 := by exact_mod_cast Phi_one_right k
    have h2 : (Phi k 2 : ℚ) = (k : ℚ) := by exact_mod_cast ih
    have hq : (Phi (k + 1) 2 : ℚ) = ((k + 1 : ℕ) : ℚ) := by
      rw [Phi_succ_eq_weightedPartitionCount k (by omega), weightedPartitionCount_two_rat, h1, h2]
      push_cast; ring
    exact Nat.cast_injective hq

/-- **Appendix A, Lemma 18(1)**: for every $k \ge 1$, there is a unique isomorphism class of
untwisted multiplicity-1 fission trees with $2$ leaves and slope $k$, i.e. $\phi(k, 2) = 1$. -/
theorem phi_two_eq_one {k : ℕ} (hk : 1 ≤ k) : phi k 2 = 1 := by
  rw [phi_eq_Phi_sub_Phi_pred hk, Phi_two_right, Phi_two_right]
  omega

/-- For every $k \in \mathbb{N}$, $2\,\Phi(k, 3) = k(k + 1)$. -/
theorem two_mul_Phi_three_right (k : ℕ) : 2 * Phi k 3 = k * (k + 1) := by
  induction k with
  | zero => rw [Phi_zero, phi_zero_of_one_lt (by omega)]
  | succ k ih =>
    have h1 : (Phi k 1 : ℚ) = 1 := by exact_mod_cast Phi_one_right k
    have h2 : (Phi k 2 : ℚ) = (k : ℚ) := by exact_mod_cast Phi_two_right k
    have h3 : (Phi k 3 : ℚ) = (k : ℚ) * ((k : ℚ) + 1) / 2 := by
      have ihq : (2 : ℚ) * (Phi k 3 : ℚ) = (k : ℚ) * ((k : ℚ) + 1) := by exact_mod_cast ih
      linarith
    have hq : ((2 * Phi (k + 1) 3 : ℕ) : ℚ) = (((k + 1) * (k + 1 + 1) : ℕ) : ℚ) := by
      push_cast
      rw [Phi_succ_eq_weightedPartitionCount k (by omega), weightedPartitionCount_three_rat,
        h1, h2, h3]
      ring
    exact Nat.cast_injective hq

private theorem Phi_three_rat (k : ℕ) :
    (Phi k 3 : ℚ) = (k : ℚ) * ((k : ℚ) + 1) / 2 := by
  have h3' : (2 : ℚ) * (Phi k 3 : ℚ) = (k : ℚ) * ((k : ℚ) + 1) := by
    exact_mod_cast two_mul_Phi_three_right k
  linarith

/-- **Appendix A, Lemma 18(2) & §2.3**: for every $k \in \mathbb{N}$, there are exactly $k$
isomorphism classes of untwisted multiplicity-1 fission trees with $3$ leaves and slope $k$, i.e.
$\phi(k, 3) = k$. -/
theorem phi_three_eq (k : ℕ) : phi k 3 = k := by
  cases k with
  | zero => exact phi_zero_of_one_lt (by omega)
  | succ k' =>
    have h1 := two_mul_Phi_three_right (k' + 1)
    have h0 := two_mul_Phi_three_right k'
    rw [phi_eq_Phi_sub_Phi_pred (Nat.succ_pos k'), Nat.succ_sub_one]
    change Phi (k' + 1) 3 - Phi k' 3 = k' + 1
    have hle : Phi k' 3 ≤ Phi (k' + 1) 3 := by rw [Phi_succ]; exact Nat.le_add_right _ _
    zify [hle] at h1 h0 ⊢
    linarith

/-- For every $k \in \mathbb{N}$, $6\,\Phi(k, 4) = k(k + 1)(2k + 1)$. -/
theorem six_mul_Phi_four_right (k : ℕ) : 6 * Phi k 4 = k * (k + 1) * (2 * k + 1) := by
  induction k with
  | zero => rw [Phi_zero, phi_zero_of_one_lt (by omega)]
  | succ k ih =>
    have h1 : (Phi k 1 : ℚ) = 1 := by exact_mod_cast Phi_one_right k
    have h2 : (Phi k 2 : ℚ) = (k : ℚ) := by exact_mod_cast Phi_two_right k
    have h4 : (Phi k 4 : ℚ) = (k : ℚ) * ((k : ℚ) + 1) * (2 * (k : ℚ) + 1) / 6 := by
      have ihq : (6 : ℚ) * (Phi k 4 : ℚ) = (k : ℚ) * ((k : ℚ) + 1) * (2 * (k : ℚ) + 1) := by
        exact_mod_cast ih
      linarith
    have hq : ((6 * Phi (k + 1) 4 : ℕ) : ℚ) =
        (((k + 1) * (k + 1 + 1) * (2 * (k + 1) + 1) : ℕ) : ℚ) := by
      push_cast
      rw [Phi_succ_eq_weightedPartitionCount k (by omega), weightedPartitionCount_four_rat,
        h1, h2, Phi_three_rat k, h4]
      ring
    exact Nat.cast_injective hq

private theorem Phi_four_rat (k : ℕ) :
    (Phi k 4 : ℚ) = (k : ℚ) * ((k : ℚ) + 1) * (2 * (k : ℚ) + 1) / 6 := by
  have h4' : (6 : ℚ) * (Phi k 4 : ℚ) = (k : ℚ) * ((k : ℚ) + 1) * (2 * (k : ℚ) + 1) := by
    exact_mod_cast six_mul_Phi_four_right k
  linarith

/-- **§2.3 & Appendix A, Proposition 16 (`\label{prop: sqsq}`)**: for every $k \in \mathbb{N}$,
there are exactly $k^2$ isomorphism classes of untwisted multiplicity-1 fission trees with $4$
leaves and slope $k$, i.e. $\phi(k, 4) = k^2$. -/
theorem phi_four_eq_sq (k : ℕ) : phi k 4 = k ^ 2 := by
  cases k with
  | zero => exact phi_zero_of_one_lt (by omega)
  | succ k' =>
    have h1 := six_mul_Phi_four_right (k' + 1)
    have h0 := six_mul_Phi_four_right k'
    rw [phi_eq_Phi_sub_Phi_pred (Nat.succ_pos k'), Nat.succ_sub_one]
    change Phi (k' + 1) 4 - Phi k' 4 = (k' + 1) ^ 2
    have hle : Phi k' 4 ≤ Phi (k' + 1) 4 := by rw [Phi_succ]; exact Nat.le_add_right _ _
    have hdiff : 6 * (Phi (k' + 1) 4 - Phi k' 4) = 6 * (k' + 1) ^ 2 := by
      zify [hle] at h1 h0 ⊢
      linarith
    omega

/-- **Appendix A, Proposition 16 induction identity**: for every $k \ge 2$,
$\phi(k, 4) = \phi(k - 1, 4) + 1 + 2(k - 2) + 2$, decomposing $4$-leaf slope-$k$ fission trees
according to $|J_2| \in \{4, 3, 2\}$. -/
theorem phi_four_tree_extension_decomp {k : ℕ} (hk : 2 ≤ k) :
    phi k 4 = phi (k - 1) 4 + 1 + 2 * (k - 2) + 2 := by
  rw [phi_four_eq_sq k, phi_four_eq_sq (k - 1)]
  zify [hk, show 1 ≤ k by omega]
  ring

/-- **§2.3 column $n = 5$ formula**: for every $k \in \mathbb{N}$,
$6\,\phi(k, 5) = k(5k^2 - 3k + 4)$ (equivalently $\phi(k, 5) = k(5k^2 - 3k + 4)/6$). -/
theorem six_mul_phi_five_eq (k : ℕ) : 6 * phi k 5 = k * (5 * k ^ 2 - 3 * k + 4) := by
  cases k with
  | zero => rw [phi_zero_of_one_lt (by omega)]; simp
  | succ k =>
    have h1 : (Phi k 1 : ℚ) = 1 := by exact_mod_cast Phi_one_right k
    have h2 : (Phi k 2 : ℚ) = (k : ℚ) := by exact_mod_cast Phi_two_right k
    have hle : Phi k 5 ≤ Phi (k + 1) 5 := by
      rw [Phi_succ]; exact Nat.le_add_right _ _
    have hphi : phi (k + 1) 5 = Phi (k + 1) 5 - Phi k 5 := by
      rw [phi_eq_Phi_sub_Phi_pred (Nat.succ_pos k), Nat.succ_sub_one]
    rw [hphi]
    apply Nat.cast_injective (R := ℚ)
    have hge : 3 * (k + 1) ≤ 5 * (k + 1) ^ 2 := by nlinarith
    rw [Nat.cast_mul, Nat.cast_sub hle, Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_sub hge]
    push_cast
    rw [Phi_succ_eq_weightedPartitionCount k (by omega), weightedPartitionCount_five_rat,
      h1, h2, Phi_three_rat k, Phi_four_rat k]
    ring

/-- For every $k \in \mathbb{N}$, $24\,\Phi(k, 5) = k(k + 1)(5k^2 + k + 6)$. -/
theorem twentyfour_mul_Phi_five_right (k : ℕ) :
    24 * Phi k 5 = k * (k + 1) * (5 * k ^ 2 + k + 6) := by
  induction k with
  | zero => rw [Phi_zero, phi_zero_of_one_lt (by omega)]; simp
  | succ k ih =>
    rw [Phi_succ]
    have h5 := six_mul_phi_five_eq (k + 1)
    have hge : 3 * (k + 1) ≤ 5 * (k + 1) ^ 2 := by nlinarith
    zify [hge] at h5 ih ⊢
    linarith

/-- **§2.3 column $n = 6$ formula**: for every $k \in \mathbb{N}$,
$3\,\phi(k, 6) = k(2k^3 - 2k^2 + 4k - 1)$ (equivalently
$\phi(k, 6) = k(2k^3 - 2k^2 + 4k - 1)/3$). -/
theorem three_mul_phi_six_eq (k : ℕ) :
    3 * phi k 6 = k * (2 * k ^ 3 - 2 * k ^ 2 + 4 * k - 1) := by
  cases k with
  | zero => rw [phi_zero_of_one_lt (by omega)]; simp
  | succ k =>
    have h1 : (Phi k 1 : ℚ) = 1 := by exact_mod_cast Phi_one_right k
    have h2 : (Phi k 2 : ℚ) = (k : ℚ) := by exact_mod_cast Phi_two_right k
    have h5 : (Phi k 5 : ℚ) =
        (k : ℚ) * ((k : ℚ) + 1) * (5 * (k : ℚ) ^ 2 + (k : ℚ) + 6) / 24 := by
      have h5' : (24 : ℚ) * (Phi k 5 : ℚ) =
          (k : ℚ) * ((k : ℚ) + 1) * (5 * (k : ℚ) ^ 2 + (k : ℚ) + 6) := by
        exact_mod_cast twentyfour_mul_Phi_five_right k
      linarith
    have hle : Phi k 6 ≤ Phi (k + 1) 6 := by
      rw [Phi_succ]; exact Nat.le_add_right _ _
    have hphi : phi (k + 1) 6 = Phi (k + 1) 6 - Phi k 6 := by
      rw [phi_eq_Phi_sub_Phi_pred (Nat.succ_pos k), Nat.succ_sub_one]
    rw [hphi]
    apply Nat.cast_injective (R := ℚ)
    have hge1 : 2 * (k + 1) ^ 2 ≤ 2 * (k + 1) ^ 3 :=
      Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by omega) (by omega))
    have hge2 : 1 ≤ 2 * (k + 1) ^ 3 - 2 * (k + 1) ^ 2 + 4 * (k + 1) := by omega
    rw [Nat.cast_mul, Nat.cast_sub hle, Nat.cast_mul, Nat.cast_sub hge2,
      Nat.cast_add, Nat.cast_add, Nat.cast_sub hge1]
    push_cast
    rw [Phi_succ_eq_weightedPartitionCount k (by omega), weightedPartitionCount_six_rat,
      h1, h2, Phi_three_rat k, Phi_four_rat k, h5]
    ring

/-! ### Table 1 (`0 ≤ k ≤ 10`, `1 ≤ n ≤ 10`) and double-partition counts -/

/-- Row `k` (`1 ≤ n ≤ 10`) of Table 1 (`phi k 1, ..., phi k 10`). -/
def table1Row (k : ℕ) : List ℕ :=
  (List.range 10).map fun j ↦ phiTable k (j + 1)

/-- Exact verification of Table 1 (`0 ≤ k ≤ 10`, `1 ≤ n ≤ 10`) in Boalch §1 / §2.3. -/
theorem table1_rows_zero_to_ten :
    (List.range 11).map (fun k ↦ (List.range 10).map fun j ↦ phi k (j + 1)) =
      [ [1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        [0, 1, 1, 1, 1, 1, 1, 1, 1, 1],
        [0, 1, 2, 4, 6, 10, 14, 21, 29, 41],
        [0, 1, 3, 9, 20, 47, 96, 201, 394, 775],
        [0, 1, 4, 16, 48, 148, 407, 1121, 2933, 7612],
        [0, 1, 5, 25, 95, 365, 1271, 4383, 14479, 47198],
        [0, 1, 6, 36, 166, 766, 3237, 13466, 53933, 212645],
        [0, 1, 7, 49, 266, 1435, 7140, 34853, 164324, 761829],
        [0, 1, 8, 64, 400, 2472, 14162, 79430, 431242, 2301016],
        [0, 1, 9, 81, 573, 3993, 25893, 164157, 1009029, 6094011],
        [0, 1, 10, 100, 790, 6130, 44392, 314011, 2156113, 14544961] ] := by
  simp only [phi_eq_phiTable]
  decide

/-- Cayley's double-partition sequence $\Phi(3, n)$ (`OEIS A001970`) for $1 \le n \le 10$ (§2.3):
`1, 3, 6, 14, 27, 58, 111, 223, 424, 817`. -/
theorem Phi_three_one_to_ten :
    (List.range 10).map (fun j ↦ Phi 3 (j + 1)) =
      [1, 3, 6, 14, 27, 58, 111, 223, 424, 817] := by
  simp only [Phi_eq_PhiTable]
  decide

/-- Ordinary partition counts $p(n) = \Phi(2, n)$ (`OEIS A000041`) for $1 \le n \le 10$ (§2.3):
`1, 2, 3, 5, 7, 11, 15, 22, 30, 42`. -/
theorem Phi_two_one_to_ten :
    (List.range 10).map (fun j ↦ Phi 2 (j + 1)) =
      [1, 2, 3, 5, 7, 11, 15, 22, 30, 42] := by
  simp only [Phi_eq_PhiTable]
  decide

end Papers.arxiv_2410_23358
