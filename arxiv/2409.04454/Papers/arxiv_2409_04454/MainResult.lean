module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. K. Kozlov, "A note on Jordan-Kronecker
   invariants of semi-direct sums of sl(n) with a commutative ideal", arXiv:2409.04454v1,
   https://arxiv.org/abs/2409.04454v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.SemidirectKronecker
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Papers.arxiv_2409_04454.CoadjointInvariants

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import Papers.arxiv_2409_04454.Independence

/-!
# Kozlov's Theorem 1.1 and Conjecture 1.2 for $\mathfrak{sl}(n) \ltimes (\mathbb{C}^n)^k$

This module assembles the formal proof of Theorem 1.1 and the formalization of Conjecture 1.2 from
I. K. Kozlov, *"A note on Jordan–Kronecker invariants of semi-direct sums of $\mathrm{sl}(n)$
with a commutative ideal"* (`arXiv:2409.04454v1`):

1. **Exact index and degree-sum identities (proved under standard Lean axioms)**:
   combining the Schur block-step upper bound `index_le_of_rem_one_or_pred` with the algebraic
   independence of `kozlovInvariants` (`Independence.lean`) gives
   $\mathrm{ind}(\mathfrak{sl}_n(K) \ltimes (K^n)^k) = k$ and
   $\sum_{i=1}^k \deg f_i = \frac{1}{2}(\dim \mathfrak{g} + \mathrm{ind}\,\mathfrak{g})$
   whenever $k < n$, $n = kd + r$, and $r \in \{1, k - 1\}$.
2. **Main theorem (`main_theorem_general`, `main_theorem`)**:
   combining the index computation and degree-sum identity with Vorushilov's Kronecker-type
   theorem (`LieAlgebra.vorushilov_isKroneckerType_specialLinearSemidirect` in
   `PaperLib.Algebra.Lie.SemidirectKronecker`) and Bolsinov–Zhang Theorem 9
   (`LieAlgebra.hasJordanKroneckerInvariants_replicate_of_isKroneckerType`) shows that
   $\mathfrak{g} = \mathfrak{sl}_n(\mathbb{C}) \ltimes (\mathbb{C}^n)^k$ has generic
   Jordan–Kronecker invariants consisting of $k$ Kronecker blocks of size $(d + 1)(n + r) - 1$
   and zero Jordan blocks.
3. **Unconditional low-rank verification and non-vacuity witnesses (proved under standard Lean
   axioms)**: verifies the $(n, k) = (2, 1)$ case unconditionally without external axioms and
   checks joint satisfiability of all Theorem 1.1 and Conjecture 1.2 hypotheses on concrete
   non-abelian instances.
4. **Conjecture 1.2 bridge**: characterizes Kozlov's Conjecture 1.2 over $\mathbb{C}$ via
   `LieAlgebra.SpecialLinearSemidirectKroneckerConjecture ℂ`, together with block-count,
   dimension-sum, and conditional Kronecker-type consequences.

## Main declarations

* `Papers.arxiv_2409_04454.index_specialLinearSemidirect_eq`,
  `Papers.arxiv_2409_04454.index_semidirectSl_eq`: exact index $\mathrm{ind}\,\mathfrak{g} = k$.
* `Papers.arxiv_2409_04454.two_mul_k_mul_vorontsovDegree_eq`,
  `Papers.arxiv_2409_04454.sum_vorontsovDegree_eq`: degree-sum identity.
* `Papers.arxiv_2409_04454.main_theorem_general`,
  `Papers.arxiv_2409_04454.main_theorem`: Theorem 1.1 (proved under standard Lean axioms using
  `isKroneckerType_specialLinearSemidirect_of_rem_one_or_pred` when `0 < k`, and direct
  verification when `k = 0`).
* `Papers.arxiv_2409_04454.main_theorem_fin_two_one_unconditional`,
  `Papers.arxiv_2409_04454.main_theorem_nonvacuity_example`: unconditional low-rank verification
  and concrete domain witnesses.
* `Papers.arxiv_2409_04454.conjecture_one_iff`,
  `Papers.arxiv_2409_04454.conjecture_one_implies_isKroneckerType`,
  `Papers.arxiv_2409_04454.conjecture_one_block_count`,
  `Papers.arxiv_2409_04454.conjecture_one_block_sum`,
  `Papers.arxiv_2409_04454.conjecture_one_nonempty_witness`: Conjecture 1.2 over $\mathbb{C}$.

## Source correspondence

* Theorem 1.1 & proof (`main.tex`, lines 76–80):
  `index_semidirectSl_eq`, `sum_vorontsovDegree_eq`, `main_theorem`, `main_theorem_general`.
* Conjecture 1.2 (`main.tex`, lines 84–93):
  `conjecture_one_iff`, `conjecture_one_implies_isKroneckerType`,
  `conjecture_one_block_count`, `conjecture_one_block_sum`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_04454

open LieAlgebra LieAlgebra.SpecialLinearSemidirect
open PaperLib

/-! ### 6. Exact Index and Degree-Sum Identities (Standard Lean Axioms) -/

/-- Over any field `K` of characteristic zero, if `k < n`, `n = k * d + r`, and
`r = 1 ∨ r = k - 1`, then `LieAlgebra.index K (SpecialLinearSemidirect (Fin n) (Fin k) K) = k`.
Proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). -/
theorem index_specialLinearSemidirect_eq (K : Type*) [Field K] [CharZero K]
    {n k d r : ℕ} (hkn : k < n) (hn : n = k * d + r) (hr : r = 1 ∨ r = k - 1) :
    LieAlgebra.index K (SpecialLinearSemidirect (Fin n) (Fin k) K) = k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rcases hr with rfl | hr0
    · have hn1 : n = 1 := by omega
      subst hn1
      simpa using SpecialLinearSemidirect.index_eq_card_of_unique
        (ι := Fin 1) (κ := Fin 0) (K := K)
    · simp at hr0; omega
  · have hle := SpecialLinearSemidirect.index_le_of_rem_one_or_pred (K := K) hk hkn hn hr
    have hge := LieAlgebra.card_le_index_of_algebraicIndependent_lieInvariants
      (algebraicIndependent_kozlovInvariants K hk hkn hn hr)
      (kozlovInvariants_mem_lieInvariants K hk hn hr)
    rw [Fintype.card_fin] at hge
    omega

/-- Complex specialization of the index formula: `LieAlgebra.index ℂ (SemidirectSl n k) = k`
whenever `k < n`, `n = k * d + r`, and `r = 1 ∨ r = k - 1`. Proved under standard Lean axioms. -/
theorem index_semidirectSl_eq {n k d r : ℕ}
    (hkn : k < n) (hn : n = k * d + r) (hr : r = 1 ∨ r = k - 1) :
    LieAlgebra.index ℂ (SemidirectSl n k) = k :=
  index_specialLinearSemidirect_eq ℂ hkn hn hr

/-- Degree-sum identity (cleared of division by `2`): when `k < n`, `n = k * d + r`, and
`r = 1 ∨ r = k - 1`, twice the sum of the degrees of the $k$ Vorontsov invariants equals
$\dim_K \mathfrak{g} + \mathrm{ind}\,\mathfrak{g}$. Proved under standard Lean axioms. -/
theorem two_mul_k_mul_vorontsovDegree_eq (K : Type*) [Field K] [CharZero K]
    {n k d r : ℕ} (hkn : k < n) (hn : n = k * d + r) (hr : r = 1 ∨ r = k - 1) :
    2 * (k * ((d + 1) * (n + r) / 2)) =
      Module.finrank K (SpecialLinearSemidirect (Fin n) (Fin k) K) +
        LieAlgebra.index K (SpecialLinearSemidirect (Fin n) (Fin k) K) := by
  rw [index_specialLinearSemidirect_eq K hkn hn hr,
    SpecialLinearSemidirect.finrank_eq, Fintype.card_fin, Fintype.card_fin,
    mul_left_comm, two_mul_vorontsovDegree_eq hn]
  have hn1 : 1 ≤ n := by omega
  have hnsq : 1 ≤ n ^ 2 := by nlinarith
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rcases hr with rfl | hr0
    · have hn_eq : n = 1 := by omega
      subst hn_eq; simp
    · simp at hr0; omega
  · rcases hr with rfl | rfl
    · rw [hn] at hnsq ⊢
      zify [hnsq]; ring
    · have hle : 1 ≤ k := hk
      rw [hn] at hnsq ⊢
      zify [hnsq, hle]; ring

/-- Complex specialization of the degree-sum identity from Kozlov's proof of Theorem 1.1:
$\sum_{i=1}^k \deg f_i = \frac{1}{2}(\dim \mathfrak{g} + \mathrm{ind}\,\mathfrak{g})$.
Proved under standard Lean axioms. -/
theorem sum_vorontsovDegree_eq {n k d r : ℕ}
    (hkn : k < n) (hn : n = k * d + r) (hr : r = 1 ∨ r = k - 1) :
    ∑ _i : Fin k, ((d + 1) * (n + r) / 2) =
      (Module.finrank ℂ (SemidirectSl n k) + LieAlgebra.index ℂ (SemidirectSl n k)) / 2 := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    ← two_mul_k_mul_vorontsovDegree_eq ℂ hkn hn hr, Nat.mul_div_cancel_left _ (by omega)]

/-! ### 7. Main Theorem (Kozlov Theorem 1.1) -/

/-- **Kozlov's Theorem 1.1 (over an arbitrary algebraically closed field of characteristic zero)**:
for $\mathfrak{g} = \mathfrak{sl}_n(K) \ltimes (K^n)^k$ with $k < n$, $n = kd + r$, and
$r = 1$ or $r = k - 1$, we have $\mathrm{ind}\,\mathfrak{g} = k$ and the generic
Jordan–Kronecker invariants consist of $k$ equal Kronecker blocks of size $(d + 1)(n + r) - 1$
and zero Jordan blocks.

The proof invokes `LieAlgebra.isKroneckerType_specialLinearSemidirect_of_rem_one_or_pred`
(Vorushilov 2019, proved in `PaperLib.Algebra.Lie.SemidirectKronecker`) when `0 < k`, and proves
the degenerate case `k = 0` and all other steps (`kozlovInvariants` algebraic independence,
$\mathrm{ind}\,\mathfrak{g} = k$, the degree-sum identity, and Bolsinov–Zhang Theorem 9) under
standard Lean axioms. -/
theorem main_theorem_general (K : Type*) [Field K] [IsAlgClosed K] [CharZero K]
    {n k d r : ℕ} (hkn : k < n) (hn : n = k * d + r) (hr : r = 1 ∨ r = k - 1) :
    LieAlgebra.index K (SpecialLinearSemidirect (Fin n) (Fin k) K) = k ∧
      LieAlgebra.HasJordanKroneckerInvariants K
        (SpecialLinearSemidirect (Fin n) (Fin k) K)
        ⟨Multiset.replicate k ((d + 1) * (n + r) - 1), 0⟩ := by
  refine ⟨index_specialLinearSemidirect_eq K hkn hn hr, ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rcases hr with rfl | hr0
    · have hn1 : n = 1 := by omega
      subst hn1
      simpa using LieAlgebra.hasJordanKroneckerInvariants_specialLinearSemidirect_fin_one K 0
    · simp at hr0; omega
  · have hdeg : 1 ≤ (d + 1) * (n + r) / 2 := by
      refine (Nat.le_div_iff_mul_le (by omega : 0 < 2)).mpr ?_
      have hn2 : 2 ≤ n := by omega
      nlinarith
    have hkron := LieAlgebra.isKroneckerType_specialLinearSemidirect_of_rem_one_or_pred
      K hk hkn hn hr
    have hind := index_specialLinearSemidirect_eq K hkn hn hr
    have hsum := two_mul_k_mul_vorontsovDegree_eq K hkn hn hr
    have hbz := LieAlgebra.hasJordanKroneckerInvariants_replicate_of_isKroneckerType
      (K := K) (L := SpecialLinearSemidirect (Fin n) (Fin k) K)
      hind.symm hdeg hkron (algebraicIndependent_kozlovInvariants K hk hkn hn hr)
      (kozlovInvariants_mem_lieInvariants K hk hn hr)
      (kozlovInvariants_mem_homogeneousSubmodule K hk hn hr) hsum.le
    rwa [two_mul_vorontsovDegree_eq hn] at hbz

/-- **Kozlov's Theorem 1.1**: for $\mathfrak{g} = \mathfrak{sl}_n(\mathbb{C}) \ltimes
(\mathbb{C}^n)^k$ assuming $k < n$, $n = kd + r$, and $r = 1$ or $r = k - 1$, the index is
$\mathrm{ind}\,\mathfrak{g} = k$ and the generic Jordan–Kronecker invariants consist of $k$
equal Kronecker blocks of size $(d + 1)(n + r) - 1$ (no Jordan blocks). -/
theorem main_theorem {n k d r : ℕ}
    (hkn : k < n) (hn : n = k * d + r) (hr : r = 1 ∨ r = k - 1) :
    LieAlgebra.index ℂ (SemidirectSl n k) = k ∧
      LieAlgebra.HasJordanKroneckerInvariants ℂ (SemidirectSl n k)
        ⟨Multiset.replicate k ((d + 1) * (n + r) - 1), 0⟩ :=
  main_theorem_general ℂ hkn hn hr

/-! ### 8. Unconditional Verification and Joint Non-Vacuity Witnesses (Standard Lean Axioms) -/

/-- Unconditional verification of Theorem 1.1 for the 5-dimensional special affine Lie algebra
`SemidirectSl 2 1` (`n = 2, k = 1, d = 1, r = 1`): proved strictly under standard Lean axioms
via `hasJordanKroneckerInvariants_specialLinearSemidirect_fin_two_one`, confirming exact
agreement with `main_theorem`. -/
theorem main_theorem_fin_two_one_unconditional :
    LieAlgebra.index ℂ (SemidirectSl 2 1) = 1 ∧
      LieAlgebra.HasJordanKroneckerInvariants ℂ (SemidirectSl 2 1)
        ⟨Multiset.replicate 1 ((1 + 1) * (2 + 1) - 1), 0⟩ := by
  refine ⟨index_semidirectSl_eq (n := 2) (k := 1) (d := 1) (r := 1)
    (by decide) rfl (Or.inl rfl), ?_⟩
  simpa using LieAlgebra.hasJordanKroneckerInvariants_specialLinearSemidirect_fin_two_one ℂ

/-- Joint non-vacuity check on non-abelian intended-domain instances from both remainder branches
(`r = 1` at `(n, k, d, r) = (3, 2, 1, 1)` and `r = k - 1 ≠ 1` at `(n, k, d, r) = (5, 3, 1, 2)`):
confirms Theorem 1.1 hypotheses are jointly satisfiable with non-degenerate block profiles. -/
theorem main_theorem_nonvacuity_example :
    (Module.finrank ℂ (SemidirectSl 3 2) = 14 ∧
      LieAlgebra.index ℂ (SemidirectSl 3 2) = 2 ∧
      LieAlgebra.HasJordanKroneckerInvariants ℂ (SemidirectSl 3 2) ⟨{7, 7}, 0⟩) ∧
    (Module.finrank ℂ (SemidirectSl 5 3) = 39 ∧
      LieAlgebra.index ℂ (SemidirectSl 5 3) = 3 ∧
      LieAlgebra.HasJordanKroneckerInvariants ℂ (SemidirectSl 5 3) ⟨{13, 13, 13}, 0⟩) := by
  have hdim1 : Module.finrank ℂ (SemidirectSl 3 2) = 14 := by
    rw [SpecialLinearSemidirect.finrank_eq]; norm_num
  have h1 := main_theorem (n := 3) (k := 2) (d := 1) (r := 1) (by decide) rfl (Or.inl rfl)
  have hdim2 : Module.finrank ℂ (SemidirectSl 5 3) = 39 := by
    rw [SpecialLinearSemidirect.finrank_eq]; norm_num
  have h2 := main_theorem (n := 5) (k := 3) (d := 1) (r := 2) (by decide) rfl (Or.inr rfl)
  refine ⟨⟨hdim1, h1.1, ?_⟩, ⟨hdim2, h2.1, ?_⟩⟩
  · simpa [Multiset.replicate_succ, Multiset.replicate_zero] using h1.2
  · simpa [Multiset.replicate_succ, Multiset.replicate_zero] using h2.2

/-! ### 9. Conjecture 1.2 Over $\mathbb{C}$ (Standard Lean Axioms) -/

/-- Exact complex specialization of `LieAlgebra.SpecialLinearSemidirectKroneckerConjecture ℂ`,
matching Kozlov's Conjecture 1.2 statement for $\mathfrak{sl}_n(\mathbb{C}) \ltimes
(\mathbb{C}^n)^k$ in the intermediate-remainder regime $k < n$, $n = kd + r$, $1 < r < k - 1$. -/
theorem conjecture_one_iff :
    LieAlgebra.SpecialLinearSemidirectKroneckerConjecture ℂ ↔
      ∀ (n k d r : ℕ), k < n → n = k * d + r → 1 < r → r < k - 1 →
        let g := SemidirectSl n k
        let ind := k * r - r ^ 2 + 1
        let half := (Module.finrank ℂ g + ind) / 2
        LieAlgebra.index ℂ g = ind ∧
          LieAlgebra.HasJordanKroneckerInvariants ℂ g
            ⟨Multiset.replicate (half % ind) (2 * (half / ind) + 1) +
              Multiset.replicate (ind - half % ind) (2 * (half / ind) - 1), 0⟩ :=
  LieAlgebra.specialLinearSemidirectKroneckerConjecture_iff ℂ

/-- Assuming Conjecture 1.2 over $\mathbb{C}$, `SemidirectSl n k` is of Kronecker type in the
intermediate-remainder regime `k < n`, `n = k * d + r`, `1 < r < k - 1`.
Proved under standard Lean axioms. -/
theorem conjecture_one_implies_isKroneckerType
    (hconj : LieAlgebra.SpecialLinearSemidirectKroneckerConjecture ℂ)
    {n k d r : ℕ} (hkn : k < n) (hn : n = k * d + r) (hr1 : 1 < r) (hrk : r < k - 1) :
    LieAlgebra.IsKroneckerType ℂ (SemidirectSl n k) :=
  LieAlgebra.isKroneckerType_specialLinearSemidirect_of_conjecture ℂ hconj hkn hn hr1 hrk

/-- Block-count consistency for Conjecture 1.2 over $\mathbb{C}$: the total number of Kronecker
blocks in Conjecture 1.2 equals `k * r - r ^ 2 + 1`. Proved under standard Lean axioms. -/
theorem conjecture_one_block_count {n k r : ℕ} (hr1 : 1 < r) (hrk : r < k - 1) :
    let ind := k * r - r ^ 2 + 1
    let half := (Module.finrank ℂ (SemidirectSl n k) + ind) / 2
    (Multiset.replicate (half % ind) (2 * (half / ind) + 1) +
      Multiset.replicate (ind - half % ind) (2 * (half / ind) - 1)).card = ind :=
  LieAlgebra.card_conjectureBlocks_specialLinearSemidirect ℂ hr1 hrk

/-- Dimension-sum consistency for Conjecture 1.2 over $\mathbb{C}$: the sizes of the conjectured
Kronecker blocks sum to `Module.finrank ℂ (SemidirectSl n k)`.
Proved under standard Lean axioms. -/
theorem conjecture_one_block_sum {n k d r : ℕ}
    (hkn : k < n) (hn : n = k * d + r) (hr1 : 1 < r) (hrk : r < k - 1) :
    let g := SemidirectSl n k
    let ind := k * r - r ^ 2 + 1
    let half := (Module.finrank ℂ g + ind) / 2
    (Multiset.replicate (half % ind) (2 * (half / ind) + 1) +
      Multiset.replicate (ind - half % ind) (2 * (half / ind) - 1)).sum =
      Module.finrank ℂ g :=
  LieAlgebra.sum_conjectureBlocks_specialLinearSemidirect ℂ hkn hn hr1 hrk

/-- Non-vacuity witness for Conjecture 1.2 at `(n, k, d, r) = (6, 4, 1, 2)`: the hypotheses of
Conjecture 1.2 are jointly inhabited, yielding dimension `59`, index `5`, two blocks of size `13`,
and three blocks of size `11` (`2 * 13 + 3 * 11 = 59`). Proved under standard Lean axioms. -/
theorem conjecture_one_nonempty_witness
    (hconj : LieAlgebra.SpecialLinearSemidirectKroneckerConjecture ℂ) :
    Module.finrank ℂ (SemidirectSl 6 4) = 59 ∧
      LieAlgebra.index ℂ (SemidirectSl 6 4) = 5 ∧
      LieAlgebra.HasJordanKroneckerInvariants ℂ (SemidirectSl 6 4) ⟨{13, 13, 11, 11, 11}, 0⟩ := by
  have hdim : Module.finrank ℂ (SemidirectSl 6 4) = 59 := by
    rw [SpecialLinearSemidirect.finrank_eq]; norm_num
  obtain ⟨hind, hinv⟩ :=
    (conjecture_one_iff.mp hconj) 6 4 1 2 (by decide) rfl (by decide) (by decide)
  rw [hdim] at hinv
  norm_num at hind hinv
  refine ⟨hdim, hind, ?_⟩
  rw [show (11 ::ₘ 11 ::ₘ 13 ::ₘ 13 ::ₘ {11} : Multiset ℕ) = {13, 13, 11, 11, 11} by decide]
    at hinv
  exact hinv

end Papers.arxiv_2409_04454
