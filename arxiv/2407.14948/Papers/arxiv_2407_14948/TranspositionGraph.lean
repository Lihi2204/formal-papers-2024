module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artem Kravchuk, "One more proof about the
   spectrum of Transposition graph", arXiv:2407.14948 (v1), https://arxiv.org/abs/2407.14948v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.BipartiteSpectrum
public import PaperLib.Combinatorics.SpectralGraph.CayleySpectrum
public import Papers.arxiv_2407_14948.JucysMurphy

import TauCeti.Combinatorics.Young.OfRowLens
import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes

/-!
# Equivalence of $A_{T_n}$ and $J_\Sigma^n$, and the Spectrum of the Transposition Graph $T_n$

This module formalizes Section 4 (together with the structural and spectral properties in Section 1
and integer-gap witnesses for Section 5) of Artem Kravchuk, *"One more proof about the spectrum of
Transposition graph"* (`arXiv:2407.14948v1`), under standard Lean axioms. Rather than invoking
Zieschang's theorem on normal Cayley graphs, every spectral theorem for
`SimpleGraph.transpositionGraph n` is derived directly from the operator identity
$A_{T_n} = J_\Sigma^n$ and the Gelfand–Tsetlin / Jucys–Murphy spectral decomposition proved in
`Papers.arxiv_2407_14948.JucysMurphy`:

1. **Adjacency operator $A_{T_n}$ and operator identity $A_{T_n} = J_\Sigma^n$**:
   - Linear operator `transpositionAdjEnd n` on $\mathbb{C}[\mathfrak{S}_n]$ representing
     `(SimpleGraph.transpositionGraph n).adjMatrix ℂ` in the canonical permutation basis
     `permBasis n`, together with `toMatrix_transpositionAdjEnd`.
   - Basis action $A_{T_n}(e_\sigma) = \sum_{\tau : (\tau, \sigma) \in E(T_n)} e_\tau$, edge
     characterizations via left multiplication by transpositions $(j, i)\sigma$ with $i < j$, and
     rewritten sum $A_{T_n}(e_\sigma) = \sum_{i < j} e_{(j, i)\sigma}$.
   - Direct basis-extensionality proof of `transpositionAdjEnd_eq_jucysMurphySumEnd`
     ($A_{T_n} = J_\Sigma^n$) and matrix counterpart
     `adjMatrix_complex_transpositionGraph_eq_toMatrix_jucysMurphySumEnd`.
2. **Spectrum of `SimpleGraph.transpositionGraph n` via Jucys–Murphy elements**:
   - Diagonalization of `transpositionAdjEnd n` by `regularJucysMurphyBasis n`, complex
     characteristic polynomial, root multiset, and complex eigenspace dimensions.
   - Real adjacency characteristic polynomial `charpoly_adjMatrix_real_transpositionGraph` deduced
     from the complex characteristic polynomial by injectivity of `algebraMap ℝ ℂ`, real spectrum
     multiset `spectrumMultiset_transpositionGraph_eq_sum`, algebraic and geometric multiplicity
     formulas, spectral membership criterion, and end-to-end partition theorem
     `spectrum_transpositionGraph_of_partition`.
3. **Bipartiteness, spectral symmetry, extremal bounds, integrality, and concrete witnesses**:
   - Explicit permutation-sign bipartition `isBipartiteWith_transpositionGraph`,
     `isBipartite_transpositionGraph`, and exact $2$-chromatic threshold
     `chromaticNumber_transpositionGraph_eq_two_iff` ($\chi(T_n) = 2 \iff n \ge 2$).
   - Symmetry of the spectrum and eigenvalue multiplicities about $0$ proved directly from the
     Jucys–Murphy partition formula via partition conjugation, plus reversal symmetry of
     `adjEigenvalues`.
   - Largest eigenvalue $\binom{n}{2}$, least eigenvalue $-\binom{n}{2}$, spectral radius
     $\binom{n}{2}$, interval containment $[-\binom{n}{2}, \binom{n}{2}]$, and integrality of
     $\mathrm{Spec}(T_n)$.
   - Concrete witnesses at $n = 4$ (complete tableau counts $1, 3, 2, 3, 1$, full spectrum multiset
     $\{6\} + 9\cdot\{2\} + 4\cdot\{0\} + 9\cdot\{-2\} + \{-6\}$, and integer-gap witness
     $1 \notin \mathrm{Spec}(T_4)$), $n = 5$ ($-2 \in \mathrm{Spec}(T_5)$ with multiplicity
     $\ge 25$), and $n = 6$ ($3 \in \mathrm{Spec}(T_6)$ with coalesced multiplicity $\ge 125$).

## Main declarations

- `Papers.arxiv_2407_14948.transpositionAdjEnd`,
  `Papers.arxiv_2407_14948.toMatrix_transpositionAdjEnd`,
  `Papers.arxiv_2407_14948.transpositionAdjEnd_apply_permBasis`,
  `Papers.arxiv_2407_14948.transpositionGraph_adj_iff_exists_isSwap_mul`,
  `Papers.arxiv_2407_14948.transpositionGraph_adj_iff_exists_lt_swap_mul`,
  `Papers.arxiv_2407_14948.transpositionAdjEnd_apply_permBasis_sum_swap`,
  `Papers.arxiv_2407_14948.transpositionAdjEnd_apply_permBasis_transpositionPairs`,
  `Papers.arxiv_2407_14948.transpositionAdjEnd_eq_jucysMurphySumEnd`,
  `Papers.arxiv_2407_14948.adjMatrix_complex_transpositionGraph_eq_toMatrix_jucysMurphySumEnd`.
- `Papers.arxiv_2407_14948.charpoly_transpositionAdjEnd`,
  `Papers.arxiv_2407_14948.charpoly_adjMatrix_complex_transpositionGraph`,
  `Papers.arxiv_2407_14948.charpoly_adjMatrix_real_transpositionGraph`,
  `Papers.arxiv_2407_14948.spectrumMultiset_transpositionGraph_eq_sum`,
  `Papers.arxiv_2407_14948.eigenvalueMultiplicity_transpositionGraph_eq_sum`,
  `Papers.arxiv_2407_14948.eigenvalueMultiplicity_transpositionGraph_eta`,
  `Papers.arxiv_2407_14948.finrank_eigenspace_real_transpositionGraph_eta`,
  `Papers.arxiv_2407_14948.mem_spectrumMultiset_transpositionGraph_iff_exists_eta`,
  `Papers.arxiv_2407_14948.partitionEigenvalueEta_mem_spectrumMultiset_transpositionGraph`,
  `Papers.arxiv_2407_14948.spectrum_transpositionGraph_of_partition`.
- `Papers.arxiv_2407_14948.isBipartiteWith_transpositionGraph`,
  `Papers.arxiv_2407_14948.isBipartite_transpositionGraph`,
  `Papers.arxiv_2407_14948.chromaticNumber_transpositionGraph_eq_two_iff`,
  `Papers.arxiv_2407_14948.neg_mem_spectrumMultiset_transpositionGraph_iff_via_jucysMurphy`,
  `Papers.arxiv_2407_14948.eigenvalueMultiplicity_neg_transpositionGraph`,
  `Papers.arxiv_2407_14948.adjEigenvalues_rev_transpositionGraph`,
  `Papers.arxiv_2407_14948.isGreatest_spectrumMultiset_transpositionGraph`,
  `Papers.arxiv_2407_14948.isLeast_spectrumMultiset_transpositionGraph`,
  `Papers.arxiv_2407_14948.adjEigenvalues_zero_transpositionGraph`,
  `Papers.arxiv_2407_14948.adjSpectralRadius_transpositionGraph`,
  `Papers.arxiv_2407_14948.mem_Icc_choose_two_of_mem_spectrumMultiset_transpositionGraph`,
  `Papers.arxiv_2407_14948.exists_int_mem_Icc_of_mem_spectrumMultiset_transpositionGraph`,
  `Papers.arxiv_2407_14948.sytCount_partitions_four`,
  `Papers.arxiv_2407_14948.spectrumMultiset_transpositionGraph_four`,
  `Papers.arxiv_2407_14948.eigenvalueMultiplicity_transpositionGraph_four`,
  `Papers.arxiv_2407_14948.one_notMem_spectrumMultiset_transpositionGraph_four`,
  `Papers.arxiv_2407_14948.neg_two_mem_and_le_eigenvalueMultiplicity_transpositionGraph_five`,
  `Papers.arxiv_2407_14948.three_mem_and_le_eigenvalueMultiplicity_transpositionGraph_six`.

## Source correspondence

Source file: `main.tex`:

- Section 4 (`\label{sec4}`, lines 303–330; Lemma 4 `\label{eq-lemma}`, display `\label{adj_1}`):
  `transpositionAdjEnd`, `transpositionAdjEnd_def`, `toMatrix_transpositionAdjEnd`,
  `transpositionAdjEnd_apply_permBasis`, `transpositionAdjEnd_apply_permBasis_neighborFinset`,
  `transpositionGraph_adj_iff_exists_isSwap_mul`, `transpositionGraph_adj_iff_exists_lt_swap_mul`,
  `transpositionAdjEnd_apply_permBasis_sum_swap`,
  `transpositionAdjEnd_apply_permBasis_transpositionPairs`,
  `transpositionAdjEnd_eq_jucysMurphySumEnd`,
  `adjMatrix_complex_transpositionGraph_eq_toMatrix_jucysMurphySumEnd`.
- Section 4, line 331 combined with Section 3, Theorem 2 (`\label{js-th}`, lines 294–300):
  `transpositionAdjEnd_apply_regularJucysMurphyBasis`, `charpoly_transpositionAdjEnd`,
  `charpoly_adjMatrix_complex_transpositionGraph`,
  `roots_charpoly_adjMatrix_complex_transpositionGraph`, `hasEigenvalue_transpositionAdjEnd_iff`,
  `hasEigenvalue_transpositionAdjEnd_eta`, `finrank_eigenspace_transpositionAdjEnd`,
  `finrank_eigenspace_transpositionAdjEnd_eta`, `charpoly_adjMatrix_real_transpositionGraph`,
  `spectrumMultiset_transpositionGraph_eq_sum`,
  `eigenvalueMultiplicity_transpositionGraph_eq_sum`,
  `eigenvalueMultiplicity_transpositionGraph_eta`,
  `finrank_eigenspace_real_transpositionGraph_eta`,
  `mem_spectrumMultiset_transpositionGraph_iff_exists_eta`,
  `partitionEigenvalueEta_mem_spectrumMultiset_transpositionGraph`,
  `spectrum_transpositionGraph_of_partition`.
- Section 1 (`\label{intro}`, line 104) and Section 5 (lines 333–345):
  `isBipartiteWith_transpositionGraph`, `isBipartite_transpositionGraph`,
  `chromaticNumber_transpositionGraph_eq_two_iff`,
  `neg_mem_spectrumMultiset_transpositionGraph_iff_via_jucysMurphy`,
  `eigenvalueMultiplicity_neg_transpositionGraph`, `adjEigenvalues_rev_transpositionGraph`,
  `isGreatest_spectrumMultiset_transpositionGraph`, `isLeast_spectrumMultiset_transpositionGraph`,
  `adjEigenvalues_zero_transpositionGraph`, `adjSpectralRadius_transpositionGraph`,
  `mem_Icc_choose_two_of_mem_spectrumMultiset_transpositionGraph`,
  `exists_int_mem_Icc_of_mem_spectrumMultiset_transpositionGraph`,
  `sytCount_partitions_four`, `spectrumMultiset_transpositionGraph_four`,
  `eigenvalueMultiplicity_transpositionGraph_four`,
  `one_notMem_spectrumMultiset_transpositionGraph_four`,
  `neg_two_mem_and_le_eigenvalueMultiplicity_transpositionGraph_five`,
  `three_mem_and_le_eigenvalueMultiplicity_transpositionGraph_six`.

## Formalization Notes

- In Section 4, line 326 of `arXiv:2407.14948v1`, the intermediate Jucys–Murphy expansion writes
  $\sum_{i=2}^n \sum_{j=1}^i e_{(j, i)\sigma_k}$ before simplifying to the strict inequality sum
  $\sum_{j < i} e_{(j, i)\sigma_k}$; as documented in `Papers.arxiv_2407_14948.JucysMurphy`,
  the strict upper summation bound $j < i$ (`j ≤ i - 1`) is used throughout (`jucysMurphySumEnd`
  and `jucysMurphySumEnd_apply_permBasis`).
-/

public section

open scoped BigOperators Nat Matrix Polynomial

namespace Papers.arxiv_2407_14948

/-! ### 1. Adjacency Operator $A_{T_n}$ and Operator Identity $A_{T_n} = J_\Sigma^n$ -/

/-- **Adjacency linear operator $A_{T_n}$** of the transposition graph
`SimpleGraph.transpositionGraph n` acting on the complex regular representation
$\mathbb{C}[\mathfrak{S}_n]$ via its adjacency matrix in the canonical permutation basis
`permBasis n`. -/
noncomputable def transpositionAdjEnd (n : ℕ) :
    Module.End ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin n))) :=
  Matrix.toLin (permBasis n) (permBasis n) ((SimpleGraph.transpositionGraph n).adjMatrix ℂ)

/-- Explicit definition of `transpositionAdjEnd`. -/
theorem transpositionAdjEnd_def (n : ℕ) :
    transpositionAdjEnd n =
      Matrix.toLin (permBasis n) (permBasis n) ((SimpleGraph.transpositionGraph n).adjMatrix ℂ) :=
  (rfl)

/-- Representing `transpositionAdjEnd n` in the canonical permutation basis `permBasis n` recovers
the complex adjacency matrix `(SimpleGraph.transpositionGraph n).adjMatrix ℂ`. -/
@[simp, grind =]
theorem toMatrix_transpositionAdjEnd (n : ℕ) :
    LinearMap.toMatrix (permBasis n) (permBasis n) (transpositionAdjEnd n) =
      (SimpleGraph.transpositionGraph n).adjMatrix ℂ :=
  LinearMap.toMatrix_toLin (permBasis n) (permBasis n)
    ((SimpleGraph.transpositionGraph n).adjMatrix ℂ)

/-- **Action of $A_{T_n}$ on a permutation basis element**: for every $\sigma \in \mathfrak{S}_n$,
$$A_{T_n}(e_\sigma) = \sum_{\tau : (\tau, \sigma) \in E(T_n)} e_\tau.$$ -/
theorem transpositionAdjEnd_apply_permBasis {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    transpositionAdjEnd n (permBasis n σ) =
      ∑ τ ∈ Finset.univ.filter (fun τ ↦ (SimpleGraph.transpositionGraph n).Adj τ σ),
        permBasis n τ := by
  rw [transpositionAdjEnd_def, Matrix.toLin_self, Finset.sum_filter]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [SimpleGraph.adjMatrix_apply]
  split_ifs <;> simp

/-- Neighborhood-sum form of `transpositionAdjEnd_apply_permBasis` over
`(SimpleGraph.transpositionGraph n).neighborFinset σ`. -/
theorem transpositionAdjEnd_apply_permBasis_neighborFinset {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    transpositionAdjEnd n (permBasis n σ) =
      ∑ τ ∈ (SimpleGraph.transpositionGraph n).neighborFinset σ, permBasis n τ := by
  rw [transpositionAdjEnd_apply_permBasis]
  congr 1
  ext τ
  simp [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm]

/-- Two permutations $\tau, \sigma \in \mathfrak{S}_n$ are adjacent in
`SimpleGraph.transpositionGraph n` if and only if $\tau = s \sigma$ for some transposition
$s \in \mathfrak{S}_n$. -/
theorem transpositionGraph_adj_iff_exists_isSwap_mul {n : ℕ} (τ σ : Equiv.Perm (Fin n)) :
    (SimpleGraph.transpositionGraph n).Adj τ σ ↔
      ∃ s : Equiv.Perm (Fin n), s.IsSwap ∧ τ = s * σ := by
  rw [SimpleGraph.adj_comm, SimpleGraph.transpositionGraph_adj_iff_isSwap]
  constructor
  · intro h
    exact ⟨τ * σ⁻¹, h, (inv_mul_cancel_right τ σ).symm⟩
  · rintro ⟨s, hs, rfl⟩
    simpa only [mul_inv_cancel_right] using hs

/-- Ordered-pair edge characterization for `SimpleGraph.transpositionGraph n`: an edge
$(\tau, \sigma)$ belongs to $E(T_n)$ if and only if $\tau = (j, i)\sigma$ for some indices
$i < j$ in $\mathrm{Fin}\,n$. -/
theorem transpositionGraph_adj_iff_exists_lt_swap_mul {n : ℕ} (τ σ : Equiv.Perm (Fin n)) :
    (SimpleGraph.transpositionGraph n).Adj τ σ ↔
      ∃ i j : Fin n, i < j ∧ τ = Equiv.swap j i * σ := by
  rw [transpositionGraph_adj_iff_exists_isSwap_mul]
  constructor
  · rintro ⟨s, ⟨a, b, hab, rfl⟩, rfl⟩
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact ⟨a, b, hlt, by rw [Equiv.swap_comm]⟩
    · exact ⟨b, a, hgt, rfl⟩
  · rintro ⟨i, j, hij, rfl⟩
    exact ⟨Equiv.swap j i, ⟨j, i, hij.ne', rfl⟩, rfl⟩

private theorem swap_injOn_transpositionPairs (n : ℕ) :
    Set.InjOn (fun p : Fin n × Fin n ↦ Equiv.swap p.1 p.2) (Equiv.Perm.transpositionPairs n) := by
  intro p₁ hp₁ p₂ hp₂ heq
  dsimp only at heq
  have h1 := Equiv.Perm.mem_transpositionPairs_iff.mp hp₁
  have h2 := Equiv.Perm.mem_transpositionPairs_iff.mp hp₂
  have hsupp : ({p₁.1, p₁.2} : Finset (Fin n)) = {p₂.1, p₂.2} := by
    rw [← Equiv.Perm.support_swap h1.ne, heq, Equiv.Perm.support_swap h2.ne]
  have hm1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) := hsupp ▸ by simp
  have hm2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) := hsupp ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
  rcases hm1 with h11 | h12 <;> rcases hm2 with h21 | h22
  · exact absurd (h11.trans h21.symm) h1.ne
  · exact Prod.ext h11 h22
  · exact absurd (lt_trans (h12 ▸ h1) (h21 ▸ h2)) (lt_irrefl _)
  · exact absurd (h12.trans h22.symm) h1.ne

/-- **Ordered transposition-pair expansion of $A_{T_n}(e_\sigma)$**:
$$A_{T_n}(e_\sigma) = \sum_{i < j} e_{(j, i)\sigma}.$$ -/
theorem transpositionAdjEnd_apply_permBasis_sum_swap {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    transpositionAdjEnd n (permBasis n σ) =
      ∑ p ∈ Equiv.Perm.transpositionPairs n, permBasis n (Equiv.swap p.2 p.1 * σ) := by
  rw [transpositionAdjEnd_apply_permBasis]
  symm
  refine Finset.sum_bij (fun p _ ↦ Equiv.swap p.2 p.1 * σ) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro p hp
    have hlt := Equiv.Perm.mem_transpositionPairs_iff.mp hp
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _,
      (transpositionGraph_adj_iff_exists_lt_swap_mul _ σ).mpr ⟨p.1, p.2, hlt, rfl⟩⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    have hswap : Equiv.swap p₁.1 p₁.2 = Equiv.swap p₂.1 p₂.2 := by
      rw [Equiv.swap_comm p₁.1 p₁.2, Equiv.swap_comm p₂.1 p₂.2]
      exact mul_right_cancel heq
    exact swap_injOn_transpositionPairs n hp₁ hp₂ hswap
  · intro τ hτ
    have hadj := (Finset.mem_filter.mp hτ).2
    obtain ⟨i, j, hij, rfl⟩ := (transpositionGraph_adj_iff_exists_lt_swap_mul τ σ).mp hadj
    exact ⟨(i, j), Equiv.Perm.mem_transpositionPairs_iff.mpr hij, rfl⟩

/-- **Symmetric transposition-pair expansion of $A_{T_n}(e_\sigma)$**:
$$A_{T_n}(e_\sigma) = \sum_{(i, j) \in \mathrm{transpositionPairs}(n)} e_{(i, j)\sigma}.$$ -/
theorem transpositionAdjEnd_apply_permBasis_transpositionPairs {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    transpositionAdjEnd n (permBasis n σ) =
      ∑ p ∈ Equiv.Perm.transpositionPairs n, permBasis n (Equiv.swap p.1 p.2 * σ) := by
  rw [transpositionAdjEnd_apply_permBasis_sum_swap]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Equiv.swap_comm]

/-- **Equality of the adjacency operator $A_{T_n}$ and the Jucys–Murphy sum operator $J_\Sigma^n$**:
for every $n \in \mathbb{N}$, `transpositionAdjEnd n = jucysMurphySumEnd n` as linear endomorphisms
of $\mathbb{C}[\mathfrak{S}_n]$. -/
theorem transpositionAdjEnd_eq_jucysMurphySumEnd (n : ℕ) :
    transpositionAdjEnd n = jucysMurphySumEnd n := by
  refine (permBasis n).ext fun σ ↦ ?_
  rw [transpositionAdjEnd_apply_permBasis_transpositionPairs, jucysMurphySumEnd_apply_permBasis]

/-- **Matrix form of $A_{T_n} = J_\Sigma^n$**: the complex adjacency matrix of
`SimpleGraph.transpositionGraph n` equals the matrix of `jucysMurphySumEnd n` in the canonical
permutation basis `permBasis n`. -/
theorem adjMatrix_complex_transpositionGraph_eq_toMatrix_jucysMurphySumEnd (n : ℕ) :
    (SimpleGraph.transpositionGraph n).adjMatrix ℂ =
      LinearMap.toMatrix (permBasis n) (permBasis n) (jucysMurphySumEnd n) := by
  rw [← toMatrix_transpositionAdjEnd, transpositionAdjEnd_eq_jucysMurphySumEnd]

/-! ### 2. Spectrum of `SimpleGraph.transpositionGraph n` via Jucys–Murphy Elements -/

/-- **Diagonalization of $A_{T_n}$ in the regular Gelfand–Tsetlin / Jucys–Murphy basis**: every
basis vector `regularJucysMurphyBasis n idx` (`idx = ⟨lam, (j, t)⟩`) is an eigenvector of
`transpositionAdjEnd n` with integer eigenvalue `partitionEigenvalueEta idx.1` ($\eta_\lambda$). -/
theorem transpositionAdjEnd_apply_regularJucysMurphyBasis (n : ℕ) (idx : RegEigenIdx n) :
    transpositionAdjEnd n (regularJucysMurphyBasis n idx) =
      (partitionEigenvalueEta idx.1 : ℂ) • regularJucysMurphyBasis n idx := by
  rw [transpositionAdjEnd_eq_jucysMurphySumEnd]
  exact jucysMurphySumEnd_apply_regularJucysMurphyBasis n idx

/-- **Characteristic polynomial of the adjacency operator $A_{T_n}$**:
$$\chi_{A_{T_n}}(X) = \prod_{\lambda \vdash n} (X - \eta_\lambda)^{f_\lambda^2}.$$ -/
theorem charpoly_transpositionAdjEnd (n : ℕ) :
    (transpositionAdjEnd n).charpoly =
      ∏ lam : n.Partition,
        (Polynomial.X - Polynomial.C (partitionEigenvalueEta lam : ℂ)) ^ (sytCount lam ^ 2) := by
  rw [transpositionAdjEnd_eq_jucysMurphySumEnd, charpoly_jucysMurphySumEnd]

/-- **Complex adjacency characteristic polynomial of `SimpleGraph.transpositionGraph n`**, proved
via `transpositionAdjEnd_eq_jucysMurphySumEnd` and `charpoly_jucysMurphySumEnd`. -/
theorem charpoly_adjMatrix_complex_transpositionGraph (n : ℕ) :
    ((SimpleGraph.transpositionGraph n).adjMatrix ℂ).charpoly =
      ∏ lam : n.Partition,
        (Polynomial.X - Polynomial.C (partitionEigenvalueEta lam : ℂ)) ^ (sytCount lam ^ 2) := by
  have : Module.Finite ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin n))) :=
    Module.Finite.of_basis (permBasis n)
  rw [← toMatrix_transpositionAdjEnd,
    LinearMap.charpoly_toMatrix (transpositionAdjEnd n) (permBasis n),
    charpoly_transpositionAdjEnd]

/-- **Multiset of complex roots of the adjacency characteristic polynomial of $T_n$**:
$$\mathrm{roots}(\chi_{A_{T_n}}) = \sum_{\lambda \vdash n} f_\lambda^2 \cdot \{\eta_\lambda\}.$$ -/
theorem roots_charpoly_adjMatrix_complex_transpositionGraph (n : ℕ) :
    (((SimpleGraph.transpositionGraph n).adjMatrix ℂ).charpoly).roots =
      ∑ lam : n.Partition, (sytCount lam ^ 2) • {(partitionEigenvalueEta lam : ℂ)} := by
  have : Module.Finite ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin n))) :=
    Module.Finite.of_basis (permBasis n)
  rw [← toMatrix_transpositionAdjEnd,
    LinearMap.charpoly_toMatrix (transpositionAdjEnd n) (permBasis n),
    transpositionAdjEnd_eq_jucysMurphySumEnd, roots_charpoly_jucysMurphySumEnd]

/-- A complex scalar $\theta \in \mathbb{C}$ is an eigenvalue of `transpositionAdjEnd n` if and only
if $\theta = \eta_\lambda$ for some partition $\lambda \vdash n$. -/
theorem hasEigenvalue_transpositionAdjEnd_iff (n : ℕ) (θ : ℂ) :
    Module.End.HasEigenvalue (transpositionAdjEnd n) θ ↔
      ∃ lam : n.Partition, (partitionEigenvalueEta lam : ℂ) = θ := by
  rw [transpositionAdjEnd_eq_jucysMurphySumEnd, hasEigenvalue_jucysMurphySumEnd_iff]

/-- Every partition $\lambda \vdash n$ yields an eigenvalue $\eta_\lambda$ of
`transpositionAdjEnd n`. -/
theorem hasEigenvalue_transpositionAdjEnd_eta {n : ℕ} (lam : n.Partition) :
    Module.End.HasEigenvalue (transpositionAdjEnd n) (partitionEigenvalueEta lam : ℂ) := by
  rw [transpositionAdjEnd_eq_jucysMurphySumEnd]
  exact hasEigenvalue_jucysMurphySumEnd_eta lam

/-- Complex eigenspace dimension of `transpositionAdjEnd n` at any scalar $\theta \in \mathbb{C}$:
$$\dim_{\mathbb{C}} \ker(A_{T_n} - \theta I) =
  \sum_{\alpha \vdash n : \eta_\alpha = \theta} f_\alpha^2.$$ -/
theorem finrank_eigenspace_transpositionAdjEnd (n : ℕ) (θ : ℂ) :
    Module.finrank ℂ (Module.End.eigenspace (transpositionAdjEnd n) θ) =
      (let _ := Classical.propDecidable
       ∑ α : n.Partition, if (partitionEigenvalueEta α : ℂ) = θ then sytCount α ^ 2 else 0) := by
  rw [transpositionAdjEnd_eq_jucysMurphySumEnd, finrank_eigenspace_jucysMurphySumEnd]

/-- Complex eigenspace dimension of `transpositionAdjEnd n` at the partition eigenvalue
$\eta_\lambda$:
$$\dim_{\mathbb{C}} \ker(A_{T_n} - \eta_\lambda I) =
  \sum_{\alpha \vdash n : \eta_\alpha = \eta_\lambda} f_\alpha^2.$$ -/
theorem finrank_eigenspace_transpositionAdjEnd_eta {n : ℕ} (lam : n.Partition) :
    Module.finrank ℂ
        (Module.End.eigenspace (transpositionAdjEnd n) (partitionEigenvalueEta lam : ℂ)) =
      ∑ α : n.Partition,
        if partitionEigenvalueEta α = partitionEigenvalueEta lam then sytCount α ^ 2 else 0 := by
  rw [transpositionAdjEnd_eq_jucysMurphySumEnd, finrank_eigenspace_jucysMurphySumEnd_eta]

/-- **Real adjacency characteristic polynomial of `SimpleGraph.transpositionGraph n`**, deduced
from `charpoly_adjMatrix_complex_transpositionGraph` via base change along `algebraMap ℝ ℂ`:
$$\chi_{T_n}(X) = \prod_{\lambda \vdash n} (X - \eta_\lambda)^{f_\lambda^2}.$$ -/
theorem charpoly_adjMatrix_real_transpositionGraph (n : ℕ) :
    ((SimpleGraph.transpositionGraph n).adjMatrix ℝ).charpoly =
      ∏ lam : n.Partition,
        (Polynomial.X - Polynomial.C (partitionEigenvalueEta lam : ℝ)) ^ (sytCount lam ^ 2) := by
  refine Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective ?_
  have hmap :
      ((SimpleGraph.transpositionGraph n).adjMatrix ℝ).map (algebraMap ℝ ℂ) =
        (SimpleGraph.transpositionGraph n).adjMatrix ℂ := by
    ext u v
    simp only [Matrix.map_apply, SimpleGraph.adjMatrix_apply]
    split_ifs <;> simp
  rw [← Matrix.charpoly_map, hmap, charpoly_adjMatrix_complex_transpositionGraph,
    Polynomial.map_prod]
  refine Finset.prod_congr rfl fun lam _ ↦ ?_
  rw [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  simp

/-- **Real adjacency spectrum multiset of `SimpleGraph.transpositionGraph n`** obtained via the
Jucys–Murphy decomposition:
$$\mathrm{Spec}(T_n) = \sum_{\lambda \vdash n} f_\lambda^2 \cdot \{\eta_\lambda\}.$$ -/
theorem spectrumMultiset_transpositionGraph_eq_sum (n : ℕ) :
    (SimpleGraph.transpositionGraph n).spectrumMultiset =
      ∑ lam : n.Partition, (sytCount lam ^ 2) • {(partitionEigenvalueEta lam : ℝ)} := by
  rw [SimpleGraph.spectrumMultiset_def, charpoly_adjMatrix_real_transpositionGraph,
    Polynomial.roots_prod _ _
      (Finset.prod_ne_zero_iff.mpr fun lam _ ↦ pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  rw [Polynomial.roots_pow, Polynomial.roots_X_sub_C]

/-- **Eigenvalue multiplicity formula for `SimpleGraph.transpositionGraph n`** at any real scalar
$\theta \in \mathbb{R}$, proved via Jucys–Murphy elements:
$$\mathrm{mul}_{T_n}(\theta) = \sum_{\alpha \vdash n : \eta_\alpha = \theta} f_\alpha^2.$$ -/
theorem eigenvalueMultiplicity_transpositionGraph_eq_sum (n : ℕ) (θ : ℝ) :
    (SimpleGraph.transpositionGraph n).eigenvalueMultiplicity θ =
      (let _ := Classical.propDecidable
       ∑ α : n.Partition, if (partitionEigenvalueEta α : ℝ) = θ then sytCount α ^ 2 else 0) := by
  classical
  dsimp only
  rw [SimpleGraph.eigenvalueMultiplicity_def, spectrumMultiset_transpositionGraph_eq_sum,
    Multiset.count_sum']
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Multiset.count_nsmul, Multiset.count_singleton]
  by_cases h : (partitionEigenvalueEta α : ℝ) = θ
  · simp only [h, ↓reduceIte, mul_one]
  · have h' : ¬θ = (partitionEigenvalueEta α : ℝ) := fun heq ↦ h heq.symm
    simp only [h, h', ↓reduceIte, mul_zero]

/-- **Multiplicity of $\eta_\lambda$ in `SimpleGraph.transpositionGraph n`**:
$$\mathrm{mul}_{T_n}(\eta_\lambda) =
  \sum_{\alpha \vdash n : \eta_\alpha = \eta_\lambda} f_\alpha^2.$$ -/
theorem eigenvalueMultiplicity_transpositionGraph_eta {n : ℕ} (lam : n.Partition) :
    (SimpleGraph.transpositionGraph n).eigenvalueMultiplicity (partitionEigenvalueEta lam : ℝ) =
      ∑ α : n.Partition,
        if partitionEigenvalueEta α = partitionEigenvalueEta lam then sytCount α ^ 2 else 0 := by
  rw [eigenvalueMultiplicity_transpositionGraph_eq_sum]
  dsimp only
  classical
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp only [Int.cast_inj]

/-- **Real adjacency eigenspace dimension of `SimpleGraph.transpositionGraph n` at $\eta_\lambda$**:
$$\dim_{\mathbb{R}} \mathrm{eigenspace}_{T_n}(\eta_\lambda) =
  \sum_{\alpha \vdash n : \eta_\alpha = \eta_\lambda} f_\alpha^2.$$ -/
theorem finrank_eigenspace_real_transpositionGraph_eta {n : ℕ} (lam : n.Partition) :
    Module.finrank ℝ
        ((SimpleGraph.transpositionGraph n).eigenspace (partitionEigenvalueEta lam : ℝ)) =
      ∑ α : n.Partition,
        if partitionEigenvalueEta α = partitionEigenvalueEta lam then sytCount α ^ 2 else 0 := by
  rw [SimpleGraph.finrank_eigenspace_eq_eigenvalueMultiplicity,
    eigenvalueMultiplicity_transpositionGraph_eta]

/-- For every partition $\lambda \vdash n$, the integer $\eta_\lambda$ belongs to the real
adjacency spectrum multiset of `SimpleGraph.transpositionGraph n`. -/
theorem partitionEigenvalueEta_mem_spectrumMultiset_transpositionGraph {n : ℕ}
    (lam : n.Partition) :
    (partitionEigenvalueEta lam : ℝ) ∈ (SimpleGraph.transpositionGraph n).spectrumMultiset := by
  rw [SimpleGraph.mem_spectrumMultiset_iff_pos_eigenvalueMultiplicity,
    eigenvalueMultiplicity_transpositionGraph_eta]
  have hle := Finset.single_le_sum
    (f := fun α : n.Partition ↦
      if partitionEigenvalueEta α = partitionEigenvalueEta lam then sytCount α ^ 2 else 0)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ lam)
  simp only [↓reduceIte] at hle
  exact lt_of_lt_of_le (pow_pos (sytCount_pos lam) 2) hle

/-- **Spectral membership characterization for `SimpleGraph.transpositionGraph n` via Jucys–Murphy
eigenvalues**: a real number $\theta \in \mathbb{R}$ lies in $\mathrm{Spec}(T_n)$ if and only if
$\theta = \eta_\lambda$ for some partition $\lambda \vdash n$. -/
theorem mem_spectrumMultiset_transpositionGraph_iff_exists_eta (n : ℕ) (θ : ℝ) :
    θ ∈ (SimpleGraph.transpositionGraph n).spectrumMultiset ↔
      ∃ lam : n.Partition, (partitionEigenvalueEta lam : ℝ) = θ := by
  constructor
  · intro hθ
    rw [spectrumMultiset_transpositionGraph_eq_sum, Multiset.mem_sum] at hθ
    obtain ⟨lam, -, hmem⟩ := hθ
    have hpos : sytCount lam ^ 2 ≠ 0 := pow_ne_zero 2 (sytCount_pos lam).ne'
    rw [Multiset.mem_nsmul_of_ne_zero hpos, Multiset.mem_singleton] at hmem
    exact ⟨lam, hmem.symm⟩
  · rintro ⟨lam, rfl⟩
    exact partitionEigenvalueEta_mem_spectrumMultiset_transpositionGraph lam

/-- **End-to-end Jucys–Murphy spectral theorem for `SimpleGraph.transpositionGraph n`**: every
partition $\lambda = (n_1, \dots, n_k) \vdash n$ yields an adjacency eigenvalue $\eta_\lambda$ of
$T_n$ given by the closed row-length formula
$$\eta_\lambda = \sum_{j=1}^k \frac{n_j (n_j - 2j + 1)}{2}$$
with exact multiplicity $\sum_{\alpha \vdash n : \eta_\alpha = \eta_\lambda} f_\alpha^2$. -/
theorem spectrum_transpositionGraph_of_partition {n : ℕ} (lam : n.Partition) :
    (partitionEigenvalueEta lam : ℝ) ∈ (SimpleGraph.transpositionGraph n).spectrumMultiset ∧
      (partitionEigenvalueEta lam : ℝ) =
        (∑ r : Fin (lam.parts.sort (· ≥ ·)).length,
          (((lam.parts.sort (· ≥ ·))[r] : ℝ) *
            (((lam.parts.sort (· ≥ ·))[r] : ℝ) - 2 * ((r.val + 1 : ℕ) : ℝ) + 1)) / 2) ∧
      (SimpleGraph.transpositionGraph n).eigenvalueMultiplicity (partitionEigenvalueEta lam : ℝ) =
        ∑ α : n.Partition,
          if partitionEigenvalueEta α = partitionEigenvalueEta lam then sytCount α ^ 2 else 0 :=
  ⟨partitionEigenvalueEta_mem_spectrumMultiset_transpositionGraph lam,
    cast_real_partitionEigenvalueEta_eq_sum_fin lam,
    eigenvalueMultiplicity_transpositionGraph_eta lam⟩

/-! ### 3. Bipartiteness, Spectral Symmetry, Extremal Bounds, Integrality, and Witnesses -/

/-- **Explicit bipartition of `SimpleGraph.transpositionGraph n` by permutation parity**: even
permutations $\{\sigma \mid \mathrm{sgn}(\sigma) = 1\}$ and odd permutations
$\{\sigma \mid \mathrm{sgn}(\sigma) = -1\}$ form a bipartition of $T_n$. -/
theorem isBipartiteWith_transpositionGraph (n : ℕ) :
    (SimpleGraph.transpositionGraph n).IsBipartiteWith
      {σ : Equiv.Perm (Fin n) | Equiv.Perm.sign σ = 1}
      {σ : Equiv.Perm (Fin n) | Equiv.Perm.sign σ = -1} where
  disjoint := Set.disjoint_left.mpr fun _ h1 h2 ↦ by
    have heq : (1 : ℤˣ) = -1 := h1.symm.trans h2
    exact absurd heq (by decide)
  mem_of_adj u v huv := by
    have hsign : Equiv.Perm.sign (v * u⁻¹) = -1 :=
      Equiv.Perm.IsSwap.sign_eq ((SimpleGraph.transpositionGraph_adj_iff_isSwap u v).mp huv)
    have hv : Equiv.Perm.sign v = -Equiv.Perm.sign u := by
      calc Equiv.Perm.sign v = Equiv.Perm.sign ((v * u⁻¹) * u) := by simp
        _ = Equiv.Perm.sign (v * u⁻¹) * Equiv.Perm.sign u := map_mul _ _ _
        _ = -Equiv.Perm.sign u := by rw [hsign, neg_one_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign u) with hu | hu
    · exact Or.inl ⟨hu, by simp [hv, hu]⟩
    · exact Or.inr ⟨hu, by simp [hv, hu]⟩

/-- `SimpleGraph.transpositionGraph n` is bipartite for all $n \in \mathbb{N}$. -/
theorem isBipartite_transpositionGraph (n : ℕ) :
    (SimpleGraph.transpositionGraph n).IsBipartite :=
  (isBipartiteWith_transpositionGraph n).isBipartite

/-- `SimpleGraph.transpositionGraph n` has chromatic number $2$ (i.e., is bipartite with at least
one edge) if and only if $2 \le n$. -/
theorem chromaticNumber_transpositionGraph_eq_two_iff (n : ℕ) :
    (SimpleGraph.transpositionGraph n).chromaticNumber = 2 ↔ 2 ≤ n := by
  rw [SimpleGraph.chromaticNumber_eq_two_iff]
  refine ⟨fun ⟨_, hne⟩ ↦ ?_, fun hn ↦ ⟨isBipartite_transpositionGraph n, fun hbot ↦ ?_⟩⟩
  · by_contra! hlt
    apply hne
    ext u v
    simp only [SimpleGraph.bot_adj, iff_false, SimpleGraph.transpositionGraph_adj_iff_isSwap]
    rintro ⟨a, b, hab, _⟩
    have ha := a.isLt
    have hb := b.isLt
    exact hab (Fin.ext (by omega))
  · let a : Fin n := ⟨0, by omega⟩
    let b : Fin n := ⟨1, by omega⟩
    have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
    have hadj : (SimpleGraph.transpositionGraph n).Adj 1 (Equiv.swap a b) := by
      rw [SimpleGraph.transpositionGraph_adj_iff_isSwap, inv_one, mul_one]
      exact ⟨a, b, hab, rfl⟩
    rw [hbot] at hadj
    exact hadj

/-- **Symmetry of eigenvalue multiplicities about zero**, proved directly from the Jucys–Murphy
multiplicity formula via partition conjugation ($\eta_{\alpha'} = -\eta_\alpha$,
$f_{\alpha'} = f_\alpha$). -/
theorem eigenvalueMultiplicity_neg_transpositionGraph (n : ℕ) (θ : ℝ) :
    (SimpleGraph.transpositionGraph n).eigenvalueMultiplicity (-θ) =
      (SimpleGraph.transpositionGraph n).eigenvalueMultiplicity θ := by
  rw [eigenvalueMultiplicity_transpositionGraph_eq_sum,
    eigenvalueMultiplicity_transpositionGraph_eq_sum]
  dsimp only
  classical
  let ec : n.Partition ≃ n.Partition :=
    { toFun := Nat.Partition.conjugate
      invFun := Nat.Partition.conjugate
      left_inv := Nat.Partition.conjugate_conjugate
      right_inv := Nat.Partition.conjugate_conjugate }
  refine Fintype.sum_equiv ec _ _ fun α ↦ ?_
  have hec : ec α = α.conjugate := rfl
  simp only [hec, partitionEigenvalueEta_conjugate, Int.cast_neg, neg_eq_iff_eq_neg,
    sytCount_conjugate]

/-- **Symmetry of the spectrum of `SimpleGraph.transpositionGraph n` about zero**, deduced via
Jucys–Murphy eigenvalues and partition conjugation:
$-\theta \in \mathrm{Spec}(T_n) \iff \theta \in \mathrm{Spec}(T_n)$. -/
theorem neg_mem_spectrumMultiset_transpositionGraph_iff_via_jucysMurphy (n : ℕ) (θ : ℝ) :
    -θ ∈ (SimpleGraph.transpositionGraph n).spectrumMultiset ↔
      θ ∈ (SimpleGraph.transpositionGraph n).spectrumMultiset := by
  rw [SimpleGraph.mem_spectrumMultiset_iff_pos_eigenvalueMultiplicity,
    SimpleGraph.mem_spectrumMultiset_iff_pos_eigenvalueMultiplicity,
    eigenvalueMultiplicity_neg_transpositionGraph]

/-- Reversal symmetry of the ordered real eigenvalues of `SimpleGraph.transpositionGraph n`:
$\lambda_{n! - 1 - k}(T_n) = -\lambda_k(T_n)$. -/
theorem adjEigenvalues_rev_transpositionGraph (n : ℕ)
    (k : Fin (Fintype.card (Equiv.Perm (Fin n)))) :
    (SimpleGraph.transpositionGraph n).adjEigenvalues (Fin.rev k) =
      -(SimpleGraph.transpositionGraph n).adjEigenvalues k :=
  (isBipartite_transpositionGraph n).adjEigenvalues_rev k

/-- **Interval containment of the spectrum of `SimpleGraph.transpositionGraph n`**: every adjacency
eigenvalue $\theta \in \mathrm{Spec}(T_n)$ lies in the closed interval
$\bigl[-\binom{n}{2}, \binom{n}{2}\bigr]$. -/
theorem mem_Icc_choose_two_of_mem_spectrumMultiset_transpositionGraph {n : ℕ} {θ : ℝ}
    (hθ : θ ∈ (SimpleGraph.transpositionGraph n).spectrumMultiset) :
    θ ∈ Set.Icc (-(n.choose 2 : ℝ)) (n.choose 2 : ℝ) := by
  obtain ⟨lam, rfl⟩ := (mem_spectrumMultiset_transpositionGraph_iff_exists_eta n θ).mp hθ
  refine ⟨?_, ?_⟩
  · exact_mod_cast neg_choose_two_le_partitionEigenvalueEta lam
  · exact_mod_cast partitionEigenvalueEta_le_choose_two lam

/-- **Integrality and interval bound for `SimpleGraph.transpositionGraph n`**: every adjacency
eigenvalue $\theta \in \mathrm{Spec}(T_n)$ equals an integer $m \in \mathbb{Z}$ with
$-\binom{n}{2} \le m \le \binom{n}{2}$. -/
theorem exists_int_mem_Icc_of_mem_spectrumMultiset_transpositionGraph {n : ℕ} {θ : ℝ}
    (hθ : θ ∈ (SimpleGraph.transpositionGraph n).spectrumMultiset) :
    ∃ m : ℤ, (m : ℝ) = θ ∧ m ∈ Set.Icc (-(n.choose 2 : ℤ)) (n.choose 2 : ℤ) := by
  obtain ⟨lam, rfl⟩ := (mem_spectrumMultiset_transpositionGraph_iff_exists_eta n θ).mp hθ
  exact ⟨partitionEigenvalueEta lam, rfl,
    neg_choose_two_le_partitionEigenvalueEta lam, partitionEigenvalueEta_le_choose_two lam⟩

/-- **Largest eigenvalue of `SimpleGraph.transpositionGraph n`**: $\binom{n}{2}$ is the greatest
element of $\mathrm{Spec}(T_n)$ (attained at the single-row partition $(n)$). -/
theorem isGreatest_spectrumMultiset_transpositionGraph (n : ℕ) :
    IsGreatest {θ : ℝ | θ ∈ (SimpleGraph.transpositionGraph n).spectrumMultiset}
      (n.choose 2 : ℝ) := by
  refine ⟨?_, fun _ hθ ↦ (mem_Icc_choose_two_of_mem_spectrumMultiset_transpositionGraph hθ).2⟩
  have heta : (partitionEigenvalueEta (Nat.Partition.indiscrete n) : ℝ) = (n.choose 2 : ℝ) := by
    exact_mod_cast partitionEigenvalueEta_indiscrete n
  rw [← heta]
  exact partitionEigenvalueEta_mem_spectrumMultiset_transpositionGraph (Nat.Partition.indiscrete n)

/-- **Least eigenvalue of `SimpleGraph.transpositionGraph n`**: $-\binom{n}{2}$ is the least
element of $\mathrm{Spec}(T_n)$ (attained at the single-column partition $(1^n)$). -/
theorem isLeast_spectrumMultiset_transpositionGraph (n : ℕ) :
    IsLeast {θ : ℝ | θ ∈ (SimpleGraph.transpositionGraph n).spectrumMultiset}
      (-(n.choose 2 : ℝ)) := by
  refine ⟨?_, fun _ hθ ↦ (mem_Icc_choose_two_of_mem_spectrumMultiset_transpositionGraph hθ).1⟩
  have heta : (partitionEigenvalueEta (TauCeti.Nat.Partition.ones n) : ℝ) = -(n.choose 2 : ℝ) := by
    exact_mod_cast partitionEigenvalueEta_ones n
  rw [← heta]
  exact partitionEigenvalueEta_mem_spectrumMultiset_transpositionGraph
    (TauCeti.Nat.Partition.ones n)

/-- **Leading ordered eigenvalue of `SimpleGraph.transpositionGraph n`**:
$\lambda_0(T_n) = \binom{n}{2}$. -/
theorem adjEigenvalues_zero_transpositionGraph (n : ℕ) :
    (SimpleGraph.transpositionGraph n).adjEigenvalues ⟨0, Fintype.card_pos⟩ =
      (n.choose 2 : ℝ) := by
  have htop := isGreatest_spectrumMultiset_transpositionGraph n
  have hmem0 :
      (SimpleGraph.transpositionGraph n).adjEigenvalues ⟨0, Fintype.card_pos⟩ ∈
        (SimpleGraph.transpositionGraph n).spectrumMultiset := by
    rw [SimpleGraph.spectrumMultiset_eq_map_adjEigenvalues]
    exact Multiset.mem_map.mpr ⟨⟨0, Fintype.card_pos⟩, Finset.mem_def.mp (Finset.mem_univ _), rfl⟩
  have hle :
      (SimpleGraph.transpositionGraph n).adjEigenvalues ⟨0, Fintype.card_pos⟩ ≤
        (n.choose 2 : ℝ) :=
    htop.2 hmem0
  have hmem_c : (n.choose 2 : ℝ) ∈ (SimpleGraph.transpositionGraph n).spectrumMultiset := htop.1
  rw [SimpleGraph.spectrumMultiset_eq_map_adjEigenvalues, Multiset.mem_map] at hmem_c
  obtain ⟨k, -, hk⟩ := hmem_c
  have hge :
      (n.choose 2 : ℝ) ≤
        (SimpleGraph.transpositionGraph n).adjEigenvalues ⟨0, Fintype.card_pos⟩ := by
    rw [← hk]
    exact (SimpleGraph.transpositionGraph n).adjEigenvalues_antitone (Fin.zero_le k)
  exact le_antisymm hle hge

/-- **Adjacency spectral radius of `SimpleGraph.transpositionGraph n`**:
$\rho(T_n) = \binom{n}{2}$. -/
theorem adjSpectralRadius_transpositionGraph (n : ℕ) :
    (SimpleGraph.transpositionGraph n).adjSpectralRadius = (n.choose 2 : ℝ) := by
  rw [SimpleGraph.adjSpectralRadius_eq_adjEigenvalues_zero, adjEigenvalues_zero_transpositionGraph]

private theorem sytCount_mul_of_two_rows {n : ℕ} (lam : n.Partition) (a b : ℕ)
    (hab : b ≤ a) (hsum : a + b = n) (hsort : lam.parts.sort (· ≥ ·) = [a, b]) :
    sytCount lam * ((a + 1)! * b !) = n ! * (a + 1 - b) := by
  have hanti : Antitone (![a, b] : Fin 2 → ℕ) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  let μ := YoungDiagram.ofRowLensFin ![a, b] hanti
  have hcard : μ.card = n := by rw [YoungDiagram.card_ofRowLensFin]; simp [hsum]
  have hb0 : μ.betaNumber 2 0 = a + 1 := by
    rw [YoungDiagram.betaNumber_def]
    simpa [μ] using YoungDiagram.rowLen_ofRowLensFin ![a, b] hanti 0
  have hb1 : μ.betaNumber 2 1 = b := by
    rw [YoungDiagram.betaNumber_def]
    simpa [μ] using YoungDiagram.rowLen_ofRowLensFin ![a, b] hanti 1
  have h := TauCeti.standardCount_mul_prod_factorial_betaNumber μ
    (YoungDiagram.colLen_zero_ofRowLensFin_le ![a, b] hanti)
  rw [hcard] at h
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Finset.Ico_self,
    Finset.prod_empty, mul_one, show Finset.Ico 1 2 = {1} by decide, Finset.prod_singleton,
    hb0, hb1] at h
  have hμ : YoungDiagram.ofPartition lam = μ := by
    refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
    rw [YoungDiagram.rowLen_ofPartition, hsort]
    rcases i with _ | ⟨_ | i⟩
    · simpa [μ] using (YoungDiagram.rowLen_ofRowLensFin ![a, b] hanti 0).symm
    · simpa [μ] using (YoungDiagram.rowLen_ofRowLensFin ![a, b] hanti 1).symm
    · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le ![a, b] hanti (by omega)]; rfl
  rw [sytCount_eq_standardCount, hμ]
  exact h

private theorem partitions_four_notMem :
    partition4 ∉
        ({partition31, partition22, partition211, partition1111} : Finset (4 : ℕ).Partition) ∧
      partition31 ∉
        ({partition22, partition211, partition1111} : Finset (4 : ℕ).Partition) ∧
      partition22 ∉ ({partition211, partition1111} : Finset (4 : ℕ).Partition) ∧
      partition211 ∉ ({partition1111} : Finset (4 : ℕ).Partition) := by
  have heta := partitionEigenvalueEta_partitions_four
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
      (have hc := congrArg partitionEigenvalueEta h; omega)
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
      (have hc := congrArg partitionEigenvalueEta h; omega)
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
      (have hc := congrArg partitionEigenvalueEta h; omega)
  · rw [Finset.mem_singleton]
    intro h; have hc := congrArg partitionEigenvalueEta h; omega

/-- **Standard Young tableau counts across all five partitions of $4$**:
$f_{(4)} = 1$, $f_{(3, 1)} = 3$, $f_{(2, 2)} = 2$, $f_{(2, 1, 1)} = 3$, and
$f_{(1, 1, 1, 1)} = 1$. -/
theorem sytCount_partitions_four :
    sytCount partition4 = 1 ∧
      sytCount partition31 = 3 ∧
      sytCount partition22 = 2 ∧
      sytCount partition211 = 3 ∧
      sytCount partition1111 = 1 := by
  have hf4 : sytCount partition4 = 1 := by
    rw [partition4_eq_indiscrete, sytCount_eq_finrank_spechtModule,
      TauCeti.finrank_spechtModule_indiscrete]
  have hf31 : sytCount partition31 = 3 := by
    have h := sytCount_mul_of_two_rows partition31 3 1 (by decide) rfl sort_parts_partition31
    have hfac : ((3 + 1)! * 1!) = 24 ∧ 4! * (3 + 1 - 1) = 72 := by decide
    rw [hfac.1, hfac.2] at h
    omega
  have hf22 : sytCount partition22 = 2 := by
    have h := sytCount_mul_of_two_rows partition22 2 2 (by decide) rfl sort_parts_partition22
    have hfac : ((2 + 1)! * 2!) = 12 ∧ 4! * (2 + 1 - 2) = 24 := by decide
    rw [hfac.1, hfac.2] at h
    omega
  have hp1111 : partition1111 = TauCeti.Nat.Partition.ones 4 := by
    apply Nat.Partition.sort_parts_injective
    dsimp only
    rw [sort_parts_partition1111, TauCeti.Nat.Partition.ones_parts]
    have hrep : ∀ k : ℕ, (Multiset.replicate k (1 : ℕ)).sort (· ≥ ·) = List.replicate k 1 :=
      fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Multiset.replicate_succ, Multiset.sort_cons _ _ _
            (fun b hb ↦ by simp [Multiset.mem_replicate.mp hb]), ih]
          rfl
    exact (hrep 4).symm
  have hf1111 : sytCount partition1111 = 1 := by
    rw [hp1111, sytCount_eq_finrank_spechtModule, TauCeti.finrank_spechtModule_ones]
  have hf211 : sytCount partition211 = 3 := by
    obtain ⟨h4_ne, h31_ne, h22_ne, h211_ne⟩ := partitions_four_notMem
    have hsum := sum_sq_sytCount 4
    change ∑ lam ∈ (Finset.univ : Finset (4 : ℕ).Partition), sytCount lam ^ 2 = 4! at hsum
    rw [univ_partition_four, Finset.sum_insert h4_ne, Finset.sum_insert h31_ne,
      Finset.sum_insert h22_ne, Finset.sum_insert h211_ne, Finset.sum_singleton,
      hf4, hf31, hf22, hf1111, show 4! = 24 by decide] at hsum
    have hsq : sytCount partition211 ^ 2 = 9 := by omega
    nlinarith
  exact ⟨hf4, hf31, hf22, hf211, hf1111⟩

/-- **Complete spectrum multiset of `SimpleGraph.transpositionGraph 4`**:
$$\mathrm{Spec}(T_4) = \{6\} + 9\cdot\{2\} + 4\cdot\{0\} + 9\cdot\{-2\} + \{-6\}.$$ -/
theorem spectrumMultiset_transpositionGraph_four :
    (SimpleGraph.transpositionGraph 4).spectrumMultiset =
      {(6 : ℝ)} + 9 • {(2 : ℝ)} + 4 • {(0 : ℝ)} + 9 • {(-2 : ℝ)} + {(-6 : ℝ)} := by
  obtain ⟨he4, he31, he22, he211, he1111⟩ := partitionEigenvalueEta_partitions_four
  obtain ⟨hf4, hf31, hf22, hf211, hf1111⟩ := sytCount_partitions_four
  obtain ⟨h4_ne, h31_ne, h22_ne, h211_ne⟩ := partitions_four_notMem
  rw [spectrumMultiset_transpositionGraph_eq_sum, univ_partition_four, Finset.sum_insert h4_ne,
    Finset.sum_insert h31_ne, Finset.sum_insert h22_ne, Finset.sum_insert h211_ne,
    Finset.sum_singleton, he4, he31, he22, he211, he1111, hf4, hf31, hf22, hf211, hf1111]
  norm_num
  simp only [add_assoc]

/-- **Exact eigenvalue multiplicities of `SimpleGraph.transpositionGraph 4`**: the distinct
eigenvalues $6, 2, 0, -2, -6$ have multiplicities $1, 9, 4, 9, 1$ (summing to $4! = 24$). -/
theorem eigenvalueMultiplicity_transpositionGraph_four :
    (SimpleGraph.transpositionGraph 4).eigenvalueMultiplicity 6 = 1 ∧
      (SimpleGraph.transpositionGraph 4).eigenvalueMultiplicity 2 = 9 ∧
      (SimpleGraph.transpositionGraph 4).eigenvalueMultiplicity 0 = 4 ∧
      (SimpleGraph.transpositionGraph 4).eigenvalueMultiplicity (-2) = 9 ∧
      (SimpleGraph.transpositionGraph 4).eigenvalueMultiplicity (-6) = 1 := by
  have hm : ∀ θ : ℝ,
      (SimpleGraph.transpositionGraph 4).eigenvalueMultiplicity θ =
        Multiset.count θ
          ({(6 : ℝ)} + 9 • {(2 : ℝ)} + 4 • {(0 : ℝ)} + 9 • {(-2 : ℝ)} + {(-6 : ℝ)}) :=
    fun θ ↦ by rw [SimpleGraph.eigenvalueMultiplicity_def, spectrumMultiset_transpositionGraph_four]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [hm] <;>
    simp only [Multiset.count_add, Multiset.count_nsmul, Multiset.count_singleton] <;>
    norm_num

/-- **Integer spectral gap witness at $n = 4$**: although $1 \in \mathbb{Z}$ lies in the interval
$\bigl[-\binom{4}{2}, \binom{4}{2}\bigr] = [-6, 6]$, $1$ does not belong to the spectrum of
`SimpleGraph.transpositionGraph 4`. -/
theorem one_notMem_spectrumMultiset_transpositionGraph_four :
    (1 : ℝ) ∉ (SimpleGraph.transpositionGraph 4).spectrumMultiset := by
  rw [spectrumMultiset_transpositionGraph_four]
  simp only [Multiset.mem_add, Multiset.mem_nsmul, Multiset.mem_singleton]
  norm_num

/-- **Concrete spectral witness at $n = 5$**: the partition $(2, 2, 1) \vdash 5$ yields the
eigenvalue $-2 \in \mathrm{Spec}(T_5)$ with multiplicity at least $f_{(2, 2, 1)}^2 = 25$. -/
theorem neg_two_mem_and_le_eigenvalueMultiplicity_transpositionGraph_five :
    (-2 : ℝ) ∈ (SimpleGraph.transpositionGraph 5).spectrumMultiset ∧
      25 ≤ (SimpleGraph.transpositionGraph 5).eigenvalueMultiplicity (-2) := by
  have heta : (-2 : ℝ) = (partitionEigenvalueEta partition221 : ℝ) := by
    rw [partitionEigenvalueEta_partition221]; norm_num
  refine ⟨?_, ?_⟩
  · rw [heta]
    exact partitionEigenvalueEta_mem_spectrumMultiset_transpositionGraph partition221
  · rw [heta, eigenvalueMultiplicity_transpositionGraph_eta]
    have hle := Finset.single_le_sum
      (f := fun α : (5 : ℕ).Partition ↦
        if partitionEigenvalueEta α = partitionEigenvalueEta partition221 then
          sytCount α ^ 2
        else 0)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ partition221)
    simp only [↓reduceIte, sytCount_partition221] at hle
    omega

/-- **Concrete eigenvalue coalescence witness at $n = 6$**: the distinct partitions $(3, 3)$ and
$(4, 1, 1)$ both yield the eigenvalue $3 \in \mathrm{Spec}(T_6)$ and together contribute at least
$f_{(3, 3)}^2 + f_{(4, 1, 1)}^2 = 5^2 + 10^2 = 125$ to its multiplicity in $T_6$. -/
theorem three_mem_and_le_eigenvalueMultiplicity_transpositionGraph_six :
    (3 : ℝ) ∈ (SimpleGraph.transpositionGraph 6).spectrumMultiset ∧
      125 ≤ (SimpleGraph.transpositionGraph 6).eigenvalueMultiplicity 3 := by
  have heta : (3 : ℝ) = (partitionEigenvalueEta partition33 : ℝ) := by
    rw [partitionEigenvalueEta_partition33]; norm_num
  refine ⟨?_, ?_⟩
  · rw [heta]
    exact partitionEigenvalueEta_mem_spectrumMultiset_transpositionGraph partition33
  · rw [heta, eigenvalueMultiplicity_transpositionGraph_eta]
    have hne : partition33 ≠ partition411 := partition33_ne_partition411_and_contentSumS_eq.1
    have hsub : ({partition33, partition411} : Finset (6 : ℕ).Partition) ⊆ Finset.univ :=
      Finset.subset_univ _
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _)
    rw [Finset.sum_pair hne]
    simp only [partitionEigenvalueEta_partition33, partitionEigenvalueEta_partition411, ↓reduceIte,
      sytCount_partition33, sytCount_partition411]
    omega

end Papers.arxiv_2407_14948
