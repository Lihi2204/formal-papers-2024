/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slobodan Filipovski, "A partial proof of
   the Brouwer's conjecture", arXiv:2412.12952, https://arxiv.org/abs/2412.12952, DOI:
   https://doi.org/10.1016/j.laa.2026.05.024. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.BrouwerConjecture
public import PaperLib.Combinatorics.TopologicalIndex.DeCaen

import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Complementary Laplacian Spectrum and Partial Sum Bounds (`arXiv:2412.12952`)

Formalization under standard Lean axioms of Section 1 and the first half of Section 2 (through
Theorem 4) of Slobodan Filipovski, *A partial proof of the Brouwer's conjecture*
(`arXiv:2412.12952`):

1. **Complementary matrix $L'(G) = J - L(G)$**: defines
   `Papers.arxiv_2412_12952.onesSubLapMatrix` on finite simple graphs and establishes symmetry,
   Hermitianness over `ℝ`, the additive decomposition `L(G) + L'(G) = J`, and the trace formula
   $\mathrm{tr}(L'(G)) = \lvert V\rvert - 2\lvert E(G)\rvert$.
2. **Weyl bounds between $L(G)$ and $L'(G)$ (Lemma 2)**: applies Weyl's lower additive eigenvalue
   inequality to `L(G) + L'(G) = J` to obtain $\mu_i(G) + \mu'_{n - i}(G) \le 0$ for all
   $1 \le i < n$ (0-based indexing) and $\mu_0(G) + \mu'_0(G) \ge n$ by trace comparison.
3. **Partial Laplacian eigenvalue sum bounds (Theorem 4)**: proves the Frobenius/eigenvalue-square
   identity $\sum_i \mu_i^2 + \sum_i (\mu'_i)^2 = 2 M_1(G) + 4 m + n^2$, the normalized maximum
   eigenvalue bound $t = \mu_0(G) / n \in [0, 1]$, the tail sum-of-squares estimate, the
   Cauchy–Schwarz partial-sum bound in terms of $M_1(G)$ and $t$, its de Caen specialization, and
   the unconditional $(m, n, k)$ upper bound
   $$S_k(G) \le n + \sqrt{(k - 1)\left(\frac{2m^2}{n - 1} + mn + \frac{n^2}{4}\right)}.$$
4. **Connected $(m, n)$-graph realization and non-degenerate witness**: constructs connected
   simple graphs on `Fin n` for every admissible edge count $n - 1 \le m \le \binom{n}{2}$ (and
   strictly non-degenerate connected non-star, non-complete graphs for $n - 1 < m < \binom{n}{2}$),
   and verifies Lemma 2 and Theorem 4 at $k = 2$ on the $4$-cycle `cycleGraph 4`.

## Main declarations

- **Complementary Laplacian $L'(G) = J - L(G)$**:
  `Papers.arxiv_2412_12952.onesSubLapMatrix`,
  `Papers.arxiv_2412_12952.onesSubLapMatrix_def`,
  `Papers.arxiv_2412_12952.onesSubLapMatrix_apply`,
  `Papers.arxiv_2412_12952.isSymm_onesSubLapMatrix`,
  `Papers.arxiv_2412_12952.isHermitian_onesSubLapMatrix`,
  `Papers.arxiv_2412_12952.lapMatrix_add_onesSubLapMatrix`,
  `Papers.arxiv_2412_12952.trace_onesSubLapMatrix`.
- **Lemma 2 (Weyl inequalities for $L$ and $L'$)**:
  `Papers.arxiv_2412_12952.lapMatrix_eigenvalues₀_add_onesSubLapMatrix_le_allOnes`,
  `Papers.arxiv_2412_12952.lapMatrix_eigenvalues₀_add_onesSubLapMatrix_nonpos`,
  `Papers.arxiv_2412_12952.card_le_lapMatrix_eigenvalues₀_zero_add_onesSubLapMatrix_zero`,
  `Papers.arxiv_2412_12952.card_le_maxLapEigenvalue_add_onesSubLapMatrix_zero`.
- **Theorem 4 and intermediate spectral bounds**:
  `Papers.arxiv_2412_12952.sum_lapMatrix_eigenvalues₀_sq_add_onesSubLapMatrix_sq`,
  `Papers.arxiv_2412_12952.maxLapEigenvalue_div_card_mem_Icc`,
  `Papers.arxiv_2412_12952.sum_tail_lapMatrix_eigenvalues₀_sq_le`,
  `Papers.arxiv_2412_12952.laplacianEigenvalueSum_le_maxLapEigenvalue_add_sqrt_firstZagrebIndex`,
  `Papers.arxiv_2412_12952.laplacianEigenvalueSum_le_maxLapEigenvalue_add_sqrt_deCaen`,
  `Papers.arxiv_2412_12952.laplacianEigenvalueSum_le_card_add_sqrt`.
- **Connected $(m, n)$-graph realization & non-degenerate witness**:
  `Papers.arxiv_2412_12952.exists_connected_simpleGraph_fin_card_edgeFinset`,
  `Papers.arxiv_2412_12952.exists_connected_nondeg_simpleGraph_fin_card_edgeFinset`,
  `Papers.arxiv_2412_12952.cycleGraph_four_partial_sum_witness`.

## Source correspondence

Corresponds to `main.tex` (lines 101–201):
- Conjecture 1 (`main.tex` lines 109–112): canonical `Prop` predicates
  `SimpleGraph.SatisfiesBrouwerBound`, `SimpleGraph.SatisfiesBrouwerConjecture`, and
  `SimpleGraph.BrouwerConjecture` in `PaperLib.Combinatorics.SpectralGraph.BrouwerConjecture`.
- Complementary matrix $L' = J - L$ (`main.tex` lines 124–126): `onesSubLapMatrix`,
  `onesSubLapMatrix_def`, `onesSubLapMatrix_apply`, `isSymm_onesSubLapMatrix`,
  `isHermitian_onesSubLapMatrix`, `lapMatrix_add_onesSubLapMatrix`, `trace_onesSubLapMatrix`.
- Lemma 2 (`main.tex` lines 127–147):
  - `\eqref{prva}` (line 136): `lapMatrix_eigenvalues₀_add_onesSubLapMatrix_le_allOnes`.
  - Lemma 2a, `\eqref{druga}` (lines 129, 139–140):
    `lapMatrix_eigenvalues₀_add_onesSubLapMatrix_nonpos`.
  - Lemma 2b (lines 130, 142–145):
    `card_le_lapMatrix_eigenvalues₀_zero_add_onesSubLapMatrix_zero`,
    `card_le_maxLapEigenvalue_add_onesSubLapMatrix_zero`.
- Lemma 3 (`main.tex` lines 148–153, de Caen's bound and connected equality classification):
  reused directly from `PaperLib.Combinatorics.TopologicalIndex.DeCaen`
  (`SimpleGraph.firstZagrebIndex_le_deCaen` and
  `SimpleGraph.Connected.firstZagrebIndex_eq_deCaen_iff`).
- Theorem 4 (`main.tex` lines 156–200):
  - `\eqref{eigenvalues1}`–`\eqref{eigenvalues2}` (lines 160–170):
    `sum_lapMatrix_eigenvalues₀_sq_add_onesSubLapMatrix_sq`.
  - Normalized largest eigenvalue $t = \mu_1 / n \in [0, 1]$ (line 171):
    `maxLapEigenvalue_div_card_mem_Icc`.
  - `\eqref{glav}` (lines 172–182): `sum_tail_lapMatrix_eigenvalues₀_sq_le`.
  - `\eqref{arit}`–`\eqref{conclusion}` (lines 184–190):
    `laplacianEigenvalueSum_le_maxLapEigenvalue_add_sqrt_firstZagrebIndex`.
  - `\eqref{izvod}` (lines 192–194): `laplacianEigenvalueSum_le_maxLapEigenvalue_add_sqrt_deCaen`.
  - Theorem 4 main bound (lines 156–158, 195–197): `laplacianEigenvalueSum_le_card_add_sqrt`.
- Intended-domain realization & non-degenerate witness:
  `exists_connected_simpleGraph_fin_card_edgeFinset`,
  `exists_connected_nondeg_simpleGraph_fin_card_edgeFinset`,
  `cycleGraph_four_partial_sum_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_12952

open SimpleGraph
open scoped Finset Matrix

/-! ### 1. Complementary Matrix $L'(G) = J - L(G)$ -/

section OnesSubLapMatrix

/-- The complementary Laplacian matrix $L'(G) = J - L(G)$ obtained by subtracting the combinatorial
Laplacian `G.lapMatrix R` from the all-ones matrix `Matrix.of (fun _ _ : V ↦ (1 : R))`. -/
def onesSubLapMatrix (R : Type*) [Ring R] {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V R :=
  Matrix.of (fun _ _ : V ↦ (1 : R)) - G.lapMatrix R

/-- Definitional expansion of `onesSubLapMatrix`. -/
theorem onesSubLapMatrix_def (R : Type*) [Ring R] {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    onesSubLapMatrix R G = Matrix.of (fun _ _ : V ↦ (1 : R)) - G.lapMatrix R := by
  rfl

/-- Entrywise evaluation of `onesSubLapMatrix`. -/
@[simp, grind =]
theorem onesSubLapMatrix_apply (R : Type*) [Ring R] {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    onesSubLapMatrix R G u v = 1 - G.lapMatrix R u v := by
  rfl

/-- For every ring `R`, the complementary Laplacian matrix `onesSubLapMatrix R G` is symmetric. -/
theorem isSymm_onesSubLapMatrix (R : Type*) [Ring R] {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (onesSubLapMatrix R G).IsSymm := by
  exact (Matrix.IsSymm.ext fun _ _ ↦ rfl).sub (G.isSymm_lapMatrix R)

/-- Over `ℝ`, the complementary Laplacian matrix `onesSubLapMatrix ℝ G` is Hermitian. -/
theorem isHermitian_onesSubLapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (onesSubLapMatrix ℝ G).IsHermitian := by
  exact (Matrix.isHermitian_of_one V).sub (G.isHermitian_lapMatrix ℝ)

/-- Additive decomposition `G.lapMatrix R + onesSubLapMatrix R G = J`. -/
@[simp, grind =]
theorem lapMatrix_add_onesSubLapMatrix (R : Type*) [Ring R] {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.lapMatrix R + onesSubLapMatrix R G = Matrix.of (fun _ _ : V ↦ (1 : R)) := by
  exact add_sub_cancel _ _

/-- The trace of `onesSubLapMatrix ℝ G` equals `|V| - 2 |E(G)|`. -/
theorem trace_onesSubLapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (onesSubLapMatrix ℝ G).trace = (Fintype.card V : ℝ) - 2 * (#G.edgeFinset : ℝ) := by
  have hdeg : (∑ v : V, (G.degree v : ℝ)) = 2 * (#G.edgeFinset : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  rw [onesSubLapMatrix_def, Matrix.trace_sub, Matrix.trace_of_one, G.trace_lapMatrix_eq_sum_degree,
    hdeg]

end OnesSubLapMatrix

/-! ### 2. Weyl Inequalities for $L(G)$ and $L'(G)$ -/

section WeylBounds

private lemma eigenvalues₀_congr {V : Type*} [Fintype V] [DecidableEq V] {A B : Matrix V V ℝ}
    (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) (k : Fin (Fintype.card V)) :
    hA.eigenvalues₀ k = hB.eigenvalues₀ k := by
  subst h; rfl

private lemma trace_eq_sum_eigenvalues₀ {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) :
    A.trace = ∑ i : Fin (Fintype.card V), hA.eigenvalues₀ i := by
  rw [hA.trace_eq_sum_eigenvalues]
  symm
  exact Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V)))
    hA.eigenvalues₀ hA.eigenvalues fun i ↦ (hA.eigenvalues_apply_equivOfCardEq i).symm

private lemma sum_erase_zero_comp_sub {n : ℕ} (hn : 0 < n) (f : Fin n → ℝ) :
    ∑ i ∈ (Finset.univ : Finset (Fin n)).erase ⟨0, hn⟩, f i =
      ∑ i ∈ (Finset.univ : Finset (Fin n)).erase ⟨0, hn⟩,
        if hi : 1 ≤ (i : ℕ) then f ⟨n - (i : ℕ), Nat.sub_lt hn hi⟩ else 0 := by
  symm
  refine Finset.sum_bij
    (fun i hi ↦ ⟨n - (i : ℕ), Nat.sub_lt hn
      (Nat.pos_of_ne_zero fun h0 ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h0))⟩)
    (fun i hi ↦ by
      have hi1 : 1 ≤ (i : ℕ) :=
        Nat.pos_of_ne_zero fun h0 ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h0)
      have hilt := i.isLt
      exact Finset.mem_erase.mpr
        ⟨fun h ↦ by simp only [Fin.ext_iff] at h; omega, Finset.mem_univ _⟩)
    (fun i₁ hi₁ i₂ hi₂ heq ↦ by
      have h11 : 1 ≤ (i₁ : ℕ) :=
        Nat.pos_of_ne_zero fun h0 ↦ (Finset.mem_erase.mp hi₁).1 (Fin.ext h0)
      have h21 : 1 ≤ (i₂ : ℕ) :=
        Nat.pos_of_ne_zero fun h0 ↦ (Finset.mem_erase.mp hi₂).1 (Fin.ext h0)
      have h1 := i₁.isLt
      have h2 := i₂.isLt
      simp only [Fin.ext_iff] at heq ⊢
      omega)
    (fun j hj ↦ by
      have hj0 : 1 ≤ (j : ℕ) :=
        Nat.pos_of_ne_zero fun h0 ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h0)
      have hjlt := j.isLt
      refine ⟨⟨n - (j : ℕ), Nat.sub_lt hn hj0⟩,
        Finset.mem_erase.mpr
          ⟨fun h ↦ by simp only [Fin.ext_iff] at h; omega, Finset.mem_univ _⟩, ?_⟩
      ext; dsimp; omega)
    (fun i hi ↦ by
      have hi1 : 1 ≤ (i : ℕ) :=
        Nat.pos_of_ne_zero fun h0 ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h0)
      simp only [hi1, ↓reduceDIte])

/-- Weyl's lower additive eigenvalue inequality for `L(G) + L'(G) = J`: whenever
`k + |V| ≤ i + j + 1`, the sum of the `i`-th sorted eigenvalue of `G.lapMatrix ℝ` and the `j`-th
sorted eigenvalue of `onesSubLapMatrix ℝ G` is bounded above by the `k`-th sorted eigenvalue of
the all-ones matrix. -/
theorem lapMatrix_eigenvalues₀_add_onesSubLapMatrix_le_allOnes {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {i j k : Fin (Fintype.card V)} (hk : (k : ℕ) + Fintype.card V ≤ (i : ℕ) + (j : ℕ) + 1) :
    (G.isHermitian_lapMatrix ℝ).eigenvalues₀ i +
      (isHermitian_onesSubLapMatrix G).eigenvalues₀ j ≤
      (Matrix.isHermitian_of_one V).eigenvalues₀ k := by
  let hL := G.isHermitian_lapMatrix ℝ
  let hL' := isHermitian_onesSubLapMatrix G
  calc
    hL.eigenvalues₀ i + hL'.eigenvalues₀ j ≤ (hL.add hL').eigenvalues₀ k :=
      hL.le_eigenvalues₀_add hL' hk
    _ = (Matrix.isHermitian_of_one V).eigenvalues₀ k :=
      eigenvalues₀_congr (lapMatrix_add_onesSubLapMatrix ℝ G) (hL.add hL')
        (Matrix.isHermitian_of_one V) k

/-- For every sorted index `i` with `1 ≤ (i : ℕ)`, the sum of the `i`-th sorted eigenvalue of
`G.lapMatrix ℝ` and the `(|V| - i)`-th sorted eigenvalue of `onesSubLapMatrix ℝ G` is nonpositive.
-/
theorem lapMatrix_eigenvalues₀_add_onesSubLapMatrix_nonpos {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {i : Fin (Fintype.card V)} (hi : 1 ≤ (i : ℕ)) :
    (G.isHermitian_lapMatrix ℝ).eigenvalues₀ i +
      (isHermitian_onesSubLapMatrix G).eigenvalues₀
        ⟨Fintype.card V - (i : ℕ), Nat.sub_lt (Nat.zero_lt_of_lt i.isLt) hi⟩ ≤ 0 := by
  have hilt := i.isLt
  have hk1 : 1 < Fintype.card V := by omega
  have hweyl := lapMatrix_eigenvalues₀_add_onesSubLapMatrix_le_allOnes G
    (i := i) (j := ⟨Fintype.card V - (i : ℕ), Nat.sub_lt (Nat.zero_lt_of_lt hilt) hi⟩)
    (k := ⟨1, hk1⟩) (by dsimp; omega)
  rwa [Matrix.eigenvalues₀_of_one_of_pos V (i := ⟨1, hk1⟩) le_rfl] at hweyl

/-- On any nonempty finite vertex set, the sum of the largest sorted eigenvalues of `G.lapMatrix ℝ`
and `onesSubLapMatrix ℝ G` is at least `Fintype.card V`. -/
theorem card_le_lapMatrix_eigenvalues₀_zero_add_onesSubLapMatrix_zero {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (Fintype.card V : ℝ) ≤
      (G.isHermitian_lapMatrix ℝ).eigenvalues₀ ⟨0, Fintype.card_pos⟩ +
        (isHermitian_onesSubLapMatrix G).eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  let hL := G.isHermitian_lapMatrix ℝ
  let hL' := isHermitian_onesSubLapMatrix G
  let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  have htr : ∑ i : Fin (Fintype.card V), hL.eigenvalues₀ i +
      ∑ i : Fin (Fintype.card V), hL'.eigenvalues₀ i = (Fintype.card V : ℝ) := by
    rw [← trace_eq_sum_eigenvalues₀ hL, ← trace_eq_sum_eigenvalues₀ hL', ← Matrix.trace_add,
      lapMatrix_add_onesSubLapMatrix ℝ G, Matrix.trace_of_one]
  have hsplitL : ∑ i : Fin (Fintype.card V), hL.eigenvalues₀ i =
      hL.eigenvalues₀ i₀ + ∑ i ∈ Finset.univ.erase i₀, hL.eigenvalues₀ i :=
    (Finset.add_sum_erase Finset.univ hL.eigenvalues₀ (Finset.mem_univ i₀)).symm
  have hsplitL' : ∑ i : Fin (Fintype.card V), hL'.eigenvalues₀ i =
      hL'.eigenvalues₀ i₀ + ∑ i ∈ Finset.univ.erase i₀, hL'.eigenvalues₀ i :=
    (Finset.add_sum_erase Finset.univ hL'.eigenvalues₀ (Finset.mem_univ i₀)).symm
  let g : Fin (Fintype.card V) → ℝ := fun i ↦
    if hi : 1 ≤ (i : ℕ) then
      hL'.eigenvalues₀ ⟨Fintype.card V - (i : ℕ), Nat.sub_lt Fintype.card_pos hi⟩
    else 0
  have hrevL' : ∑ i ∈ Finset.univ.erase i₀, hL'.eigenvalues₀ i =
      ∑ i ∈ Finset.univ.erase i₀, g i :=
    sum_erase_zero_comp_sub Fintype.card_pos hL'.eigenvalues₀
  have htail_nonpos : ∑ i ∈ Finset.univ.erase i₀, (hL.eigenvalues₀ i + g i) ≤ 0 := by
    refine Finset.sum_nonpos fun i hi ↦ ?_
    have hi1 : 1 ≤ (i : ℕ) :=
      Nat.pos_of_ne_zero fun h0 ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h0)
    simpa [g, hi1] using lapMatrix_eigenvalues₀_add_onesSubLapMatrix_nonpos G hi1
  rw [Finset.sum_add_distrib] at htail_nonpos
  linarith

/-- On any nonempty finite vertex set, `G.maxLapEigenvalue` plus the largest sorted eigenvalue of
`onesSubLapMatrix ℝ G` is at least `Fintype.card V`. -/
theorem card_le_maxLapEigenvalue_add_onesSubLapMatrix_zero {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (Fintype.card V : ℝ) ≤
      G.maxLapEigenvalue + (isHermitian_onesSubLapMatrix G).eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  rw [G.maxLapEigenvalue_def]
  simp only [Fintype.card_pos, ↓reduceDIte]
  exact card_le_lapMatrix_eigenvalues₀_zero_add_onesSubLapMatrix_zero G

end WeylBounds

/-! ### 3. Spectral Moment Identities and Upper Bounds on `laplacianEigenvalueSum` -/

section PartialSumBounds

private lemma sum_eigenvalues₀_sq_eq_sum_entry_sq {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hSymm : A.IsSymm) (hA : A.IsHermitian) :
    ∑ i : Fin (Fintype.card V), hA.eigenvalues₀ i ^ 2 = ∑ u : V, ∑ v : V, A u v ^ 2 := by
  let U : Matrix V V ℝ := hA.eigenvectorUnitary
  let D : Matrix V V ℝ := Matrix.diagonal hA.eigenvalues
  have hspec : A = U * D * star U := by
    simpa [U, D, Unitary.conjStarAlgAut_apply] using hA.spectral_theorem
  have hUstarU : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hAA : A * A = U * (D * D) * star U := by
    calc
      A * A = (U * D * star U) * (U * D * star U) := by rw [← hspec]
      _ = U * D * (star U * U) * D * star U := by simp only [Matrix.mul_assoc]
      _ = U * (D * D) * star U := by rw [hUstarU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have htr_eig : (A * A).trace = ∑ i : Fin (Fintype.card V), hA.eigenvalues₀ i ^ 2 := by
    calc
      (A * A).trace = (U * (D * D) * star U).trace := by rw [hAA]
      _ = (star U * (U * (D * D))).trace := Matrix.trace_mul_comm _ _
      _ = ((star U * U) * (D * D)).trace := by rw [Matrix.mul_assoc]
      _ = (D * D).trace := by rw [hUstarU, Matrix.one_mul]
      _ = (Matrix.diagonal fun v ↦ hA.eigenvalues v ^ 2).trace := by
        simp [D, Matrix.diagonal_mul_diagonal, sq]
      _ = ∑ v : V, hA.eigenvalues v ^ 2 := Matrix.trace_diagonal _
      _ = ∑ i : Fin (Fintype.card V), hA.eigenvalues₀ i ^ 2 := by
        symm
        exact Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V)))
          (fun i ↦ hA.eigenvalues₀ i ^ 2) (fun v ↦ hA.eigenvalues v ^ 2)
          fun i ↦ by simp [hA.eigenvalues_apply_equivOfCardEq]
  have htr_ent : (A * A).trace = ∑ u : V, ∑ v : V, A u v ^ 2 := by
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [hSymm.apply v u, sq]
  exact htr_eig.symm.trans htr_ent

private lemma sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (#s : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * ((#s : ℝ) * ∑ i ∈ s, f i ^ 2 - (∑ i ∈ s, f i) ^ 2) := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, sq]
    ring
  linarith

/-- Sum-of-squares identity for the sorted spectra of `G.lapMatrix ℝ` and `onesSubLapMatrix ℝ G` in
terms of the first Zagreb index, edge count, and vertex count:
$\sum_i \mu_i^2 + \sum_i (\mu'_i)^2 = 2 M_1(G) + 4 \lvert E(G)\rvert + \lvert V\rvert^2$. -/
theorem sum_lapMatrix_eigenvalues₀_sq_add_onesSubLapMatrix_sq {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ i : Fin (Fintype.card V), (G.isHermitian_lapMatrix ℝ).eigenvalues₀ i ^ 2 +
      ∑ i : Fin (Fintype.card V), (isHermitian_onesSubLapMatrix G).eigenvalues₀ i ^ 2 =
      2 * G.firstZagrebIndex + 4 * (#G.edgeFinset : ℝ) + (Fintype.card V : ℝ) ^ 2 := by
  have hL_sq := sum_eigenvalues₀_sq_eq_sum_entry_sq (G.isSymm_lapMatrix ℝ)
    (G.isHermitian_lapMatrix ℝ)
  have hL'_sq := sum_eigenvalues₀_sq_eq_sum_entry_sq (isSymm_onesSubLapMatrix ℝ G)
    (isHermitian_onesSubLapMatrix G)
  have hL_tr : ∑ u : V, ∑ v : V, G.lapMatrix ℝ u v ^ 2 =
      G.firstZagrebIndex + 2 * (#G.edgeFinset : ℝ) := by
    have hdeg : (∑ v : V, (G.degree v : ℝ)) = 2 * (#G.edgeFinset : ℝ) := by
      exact_mod_cast G.sum_degrees_eq_twice_card_edges
    have htr : (G.lapMatrix ℝ * G.lapMatrix ℝ).trace =
        ∑ u : V, ∑ v : V, G.lapMatrix ℝ u v ^ 2 := by
      rw [Matrix.trace]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Matrix.diag_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun v _ ↦ by rw [(G.isSymm_lapMatrix ℝ).apply v u, sq]
    rw [← htr, G.trace_lapMatrix_sq_eq_sum_degree_sq_add_degree, Finset.sum_add_distrib,
      ← G.firstZagrebIndex_eq_sum_degree_sq, hdeg]
  have hrow : ∀ u : V, ∑ v : V, G.lapMatrix ℝ u v = 0 := fun u ↦ by
    simpa [Matrix.mulVec, dotProduct] using congr_fun (G.lapMatrix_mulVec_one_eq_zero ℝ) u
  have hL_sum : ∑ u : V, ∑ v : V, G.lapMatrix ℝ u v = 0 :=
    Finset.sum_eq_zero fun u _ ↦ hrow u
  rw [hL_sq, hL'_sq, ← Finset.sum_add_distrib]
  have hcomb : (∑ u : V, (∑ v : V, G.lapMatrix ℝ u v ^ 2 +
        ∑ v : V, (onesSubLapMatrix ℝ G u v) ^ 2)) =
      2 * (∑ u : V, ∑ v : V, G.lapMatrix ℝ u v ^ 2) -
        2 * (∑ u : V, ∑ v : V, G.lapMatrix ℝ u v) + (Fintype.card V : ℝ) ^ 2 := by
    simp_rw [← Finset.sum_add_distrib, onesSubLapMatrix_apply]
    have hpt : ∀ u v : V, G.lapMatrix ℝ u v ^ 2 + (1 - G.lapMatrix ℝ u v) ^ 2 =
        2 * G.lapMatrix ℝ u v ^ 2 - 2 * G.lapMatrix ℝ u v + 1 := fun _ _ ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [hcomb, hL_tr, hL_sum]
  ring

/-- On any nonempty finite vertex set, the normalized maximum Laplacian eigenvalue
`G.maxLapEigenvalue / (Fintype.card V : ℝ)` lies in `Set.Icc 0 1`. -/
theorem maxLapEigenvalue_div_card_mem_Icc {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    G.maxLapEigenvalue / (Fintype.card V : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨div_nonneg G.maxLapEigenvalue_nonneg (Nat.cast_nonneg _),
    (div_le_one (Nat.cast_pos.mpr Fintype.card_pos)).mpr G.maxLapEigenvalue_le_card⟩

/-- Upper bound on the sum of squares of the non-leading sorted eigenvalues of `G.lapMatrix ℝ` in
terms of the first Zagreb index, edge count, and normalized largest Laplacian eigenvalue
`t = G.maxLapEigenvalue / |V|`. -/
theorem sum_tail_lapMatrix_eigenvalues₀_sq_le {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ 1 ≤ (i : ℕ)),
      (G.isHermitian_lapMatrix ℝ).eigenvalues₀ i ^ 2 ≤
      G.firstZagrebIndex + 2 * (#G.edgeFinset : ℝ) +
        (Fintype.card V : ℝ) ^ 2 * (G.maxLapEigenvalue / (Fintype.card V : ℝ)) *
          (1 - G.maxLapEigenvalue / (Fintype.card V : ℝ)) := by
  let hL := G.isHermitian_lapMatrix ℝ
  let hL' := isHermitian_onesSubLapMatrix G
  set n : ℕ := Fintype.card V
  have hn_pos : 0 < n := Fintype.card_pos
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  let i₀ : Fin n := ⟨0, hn_pos⟩
  set t : ℝ := G.maxLapEigenvalue / (n : ℝ)
  have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := maxLapEigenvalue_div_card_mem_Icc G
  have hnt : (n : ℝ) * t = G.maxLapEigenvalue := mul_div_cancel₀ _ hn_ne
  have hi₀_eq : hL.eigenvalues₀ i₀ = G.maxLapEigenvalue := by
    rw [G.maxLapEigenvalue_def]
    simp only [Fintype.card_pos, ↓reduceDIte]
    rfl
  have hfilt : (Finset.univ.filter fun i : Fin n ↦ 1 ≤ (i : ℕ)) = Finset.univ.erase i₀ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
      Fin.ext_iff, and_true, i₀]
    omega
  have htop_sq : (n : ℝ) ^ 2 * (1 - 2 * t * (1 - t)) ≤
      hL.eigenvalues₀ i₀ ^ 2 + hL'.eigenvalues₀ i₀ ^ 2 := by
    have hsum0 := card_le_maxLapEigenvalue_add_onesSubLapMatrix_zero G
    have hL'0 : (n : ℝ) * (1 - t) ≤ hL'.eigenvalues₀ i₀ := by
      change (n : ℝ) ≤ G.maxLapEigenvalue + hL'.eigenvalues₀ i₀ at hsum0
      linarith
    have hnn : 0 ≤ (n : ℝ) * (1 - t) := mul_nonneg (Nat.cast_nonneg n) (by linarith [ht_mem.2])
    have hsq0 : ((n : ℝ) * (1 - t)) ^ 2 ≤ hL'.eigenvalues₀ i₀ ^ 2 :=
      pow_le_pow_left₀ hnn hL'0 2
    rw [hi₀_eq, ← hnt]
    nlinarith
  have htail_sq : ∑ i ∈ Finset.univ.erase i₀, hL.eigenvalues₀ i ^ 2 ≤
      ∑ i ∈ Finset.univ.erase i₀, hL'.eigenvalues₀ i ^ 2 := by
    rw [sum_erase_zero_comp_sub hn_pos (fun j ↦ hL'.eigenvalues₀ j ^ 2)]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi1 : 1 ≤ (i : ℕ) :=
      Nat.pos_of_ne_zero fun h0 ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h0)
    simp only [hi1, ↓reduceDIte]
    have hnonpos := lapMatrix_eigenvalues₀_add_onesSubLapMatrix_nonpos G hi1
    have hnn : 0 ≤ hL.eigenvalues₀ i := (G.posSemidef_lapMatrix ℝ).eigenvalues₀_nonneg i
    nlinarith
  have hfull := sum_lapMatrix_eigenvalues₀_sq_add_onesSubLapMatrix_sq G
  have hspL : ∑ i : Fin n, hL.eigenvalues₀ i ^ 2 =
      hL.eigenvalues₀ i₀ ^ 2 + ∑ i ∈ Finset.univ.erase i₀, hL.eigenvalues₀ i ^ 2 :=
    (Finset.add_sum_erase Finset.univ (fun i ↦ hL.eigenvalues₀ i ^ 2) (Finset.mem_univ i₀)).symm
  have hspL' : ∑ i : Fin n, hL'.eigenvalues₀ i ^ 2 =
      hL'.eigenvalues₀ i₀ ^ 2 + ∑ i ∈ Finset.univ.erase i₀, hL'.eigenvalues₀ i ^ 2 :=
    (Finset.add_sum_erase Finset.univ (fun i ↦ hL'.eigenvalues₀ i ^ 2) (Finset.mem_univ i₀)).symm
  rw [hfilt]
  change ∑ i : Fin n, hL.eigenvalues₀ i ^ 2 + ∑ i : Fin n, hL'.eigenvalues₀ i ^ 2 =
    2 * G.firstZagrebIndex + 4 * (#G.edgeFinset : ℝ) + (n : ℝ) ^ 2 at hfull
  linarith

/-- Upper bound on the `k`-th Laplacian eigenvalue partial sum (`1 ≤ k`) in terms of the first
Zagreb index `G.firstZagrebIndex` and `t = G.maxLapEigenvalue / |V|`. -/
theorem laplacianEigenvalueSum_le_maxLapEigenvalue_add_sqrt_firstZagrebIndex {V : Type*}
    [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) :
    G.laplacianEigenvalueSum k ≤
      (Fintype.card V : ℝ) * (G.maxLapEigenvalue / (Fintype.card V : ℝ)) +
        Real.sqrt (((k : ℝ) - 1) *
          (G.firstZagrebIndex + 2 * (#G.edgeFinset : ℝ) +
            (Fintype.card V : ℝ) ^ 2 * (G.maxLapEigenvalue / (Fintype.card V : ℝ)) *
              (1 - G.maxLapEigenvalue / (Fintype.card V : ℝ)))) := by
  let _inst : DecidableEq V := Classical.decEq V
  let hL := G.isHermitian_lapMatrix ℝ
  set n : ℕ := Fintype.card V
  have hn_pos : 0 < n := Fintype.card_pos
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  let i₀ : Fin n := ⟨0, hn_pos⟩
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ 1 ≤ (i : ℕ) ∧ (i : ℕ) < k
  have hsplit : G.laplacianEigenvalueSum k =
      G.maxLapEigenvalue + ∑ i ∈ S, hL.eigenvalues₀ i := by
    have hfilt : (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k) = insert i₀ S := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, S, i₀,
        Fin.ext_iff]
      omega
    have hnmem : i₀ ∉ S := by simp [S, i₀]
    rw [G.laplacianEigenvalueSum_def, hfilt, Finset.sum_insert hnmem, G.maxLapEigenvalue_def]
    simp only [Fintype.card_pos, ↓reduceDIte]
    rfl
  have hcardS : (#S : ℝ) ≤ (k : ℝ) - 1 := by
    have hnat : #S ≤ k - 1 := by
      calc
        #S = #(S.image Fin.val) := (Finset.card_image_of_injective S Fin.val_injective).symm
        _ ≤ #(Finset.Ico 1 k) := Finset.card_le_card fun m hm ↦ by
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
          exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hi).2
        _ = k - 1 := Nat.card_Ico 1 k
    rw [← Nat.cast_one, ← Nat.cast_sub hk]
    exact_mod_cast hnat
  have hsub : S ⊆ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ (i : ℕ)) := fun i hi ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2.1⟩
  have hS_sq_le : ∑ i ∈ S, hL.eigenvalues₀ i ^ 2 ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ (i : ℕ)), hL.eigenvalues₀ i ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
  have hS_nonneg : 0 ≤ ∑ i ∈ S, hL.eigenvalues₀ i :=
    Finset.sum_nonneg fun i _ ↦ (G.posSemidef_lapMatrix ℝ).eigenvalues₀_nonneg i
  have hk1_nn : 0 ≤ (k : ℝ) - 1 := by
    have hkr : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hcs : (∑ i ∈ S, hL.eigenvalues₀ i) ^ 2 ≤
      ((k : ℝ) - 1) *
        (G.firstZagrebIndex + 2 * (#G.edgeFinset : ℝ) +
          (n : ℝ) ^ 2 * (G.maxLapEigenvalue / (n : ℝ)) *
            (1 - G.maxLapEigenvalue / (n : ℝ))) := by
    calc
      (∑ i ∈ S, hL.eigenvalues₀ i) ^ 2
          ≤ (#S : ℝ) * ∑ i ∈ S, hL.eigenvalues₀ i ^ 2 := sq_sum_le_card_mul_sum_sq S _
      _ ≤ ((k : ℝ) - 1) *
            ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ (i : ℕ)), hL.eigenvalues₀ i ^ 2 :=
          mul_le_mul hcardS hS_sq_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hk1_nn
      _ ≤ ((k : ℝ) - 1) *
            (G.firstZagrebIndex + 2 * (#G.edgeFinset : ℝ) +
              (n : ℝ) ^ 2 * (G.maxLapEigenvalue / (n : ℝ)) *
                (1 - G.maxLapEigenvalue / (n : ℝ))) :=
          mul_le_mul_of_nonneg_left (sum_tail_lapMatrix_eigenvalues₀_sq_le G) hk1_nn
  have hsqrt : ∑ i ∈ S, hL.eigenvalues₀ i ≤
      Real.sqrt (((k : ℝ) - 1) *
        (G.firstZagrebIndex + 2 * (#G.edgeFinset : ℝ) +
          (n : ℝ) ^ 2 * (G.maxLapEigenvalue / (n : ℝ)) *
            (1 - G.maxLapEigenvalue / (n : ℝ)))) := by
    rw [← Real.sqrt_sq hS_nonneg]
    exact Real.sqrt_le_sqrt hcs
  rw [hsplit, mul_div_cancel₀ G.maxLapEigenvalue hn_ne]
  linarith

/-- De Caen specialization of the partial Laplacian eigenvalue sum upper bound: for every finite
simple graph on `2 ≤ |V|` vertices and `1 ≤ k`, bounds `G.laplacianEigenvalueSum k` purely in terms
of `|V|`, `#G.edgeFinset`, `k`, and `t = G.maxLapEigenvalue / |V|`. -/
theorem laplacianEigenvalueSum_le_maxLapEigenvalue_add_sqrt_deCaen {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 2 ≤ Fintype.card V) {k : ℕ} (hk : 1 ≤ k) :
    G.laplacianEigenvalueSum k ≤
      (Fintype.card V : ℝ) * (G.maxLapEigenvalue / (Fintype.card V : ℝ)) +
        Real.sqrt (((k : ℝ) - 1) *
          (2 * (#G.edgeFinset : ℝ) ^ 2 / ((Fintype.card V : ℝ) - 1) +
            (#G.edgeFinset : ℝ) * (Fintype.card V : ℝ) +
            (Fintype.card V : ℝ) ^ 2 * (G.maxLapEigenvalue / (Fintype.card V : ℝ)) *
              (1 - G.maxLapEigenvalue / (Fintype.card V : ℝ)))) := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hk1_nn : 0 ≤ (k : ℝ) - 1 := by
    have hkr : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hdeCaen := G.firstZagrebIndex_le_deCaen hn
  refine (laplacianEigenvalueSum_le_maxLapEigenvalue_add_sqrt_firstZagrebIndex G hk).trans ?_
  refine add_le_add le_rfl (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ hk1_nn))
  linarith

/-- Upper bound on the `k`-th Laplacian eigenvalue partial sum `G.laplacianEigenvalueSum k`
(`1 ≤ k`) for any finite simple graph on `2 ≤ |V|` vertices in terms of `|V|`, `#G.edgeFinset`,
and `k`:
$$S_k(G) \le \lvert V\rvert + \sqrt{(k - 1)\left(\frac{2\lvert E(G)\rvert^2}{\lvert V\rvert - 1} +
  \lvert E(G)\rvert\lvert V\rvert + \frac{\lvert V\rvert^2}{4}\right)}.$$ -/
theorem laplacianEigenvalueSum_le_card_add_sqrt {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 2 ≤ Fintype.card V) {k : ℕ} (hk : 1 ≤ k) :
    G.laplacianEigenvalueSum k ≤
      (Fintype.card V : ℝ) +
        Real.sqrt (((k : ℝ) - 1) *
          (2 * (#G.edgeFinset : ℝ) ^ 2 / ((Fintype.card V : ℝ) - 1) +
            (#G.edgeFinset : ℝ) * (Fintype.card V : ℝ) +
            (Fintype.card V : ℝ) ^ 2 / 4)) := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  set n : ℝ := (Fintype.card V : ℝ)
  set t : ℝ := G.maxLapEigenvalue / n
  have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := maxLapEigenvalue_div_card_mem_Icc G
  have hn_nn : 0 ≤ n := Nat.cast_nonneg _
  have hnt_le : n * t ≤ n := by nlinarith [ht_mem.2]
  have ht_quad : n ^ 2 * t * (1 - t) ≤ n ^ 2 / 4 := by
    have hq : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
    have hmul := mul_le_mul_of_nonneg_left hq (sq_nonneg n)
    linarith
  have hk1_nn : 0 ≤ (k : ℝ) - 1 := by
    have hkr : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  refine (laplacianEigenvalueSum_le_maxLapEigenvalue_add_sqrt_deCaen G hn hk).trans ?_
  refine add_le_add hnt_le (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ hk1_nn))
  linarith

end PartialSumBounds

/-! ### 4. Connected `(m, n)`-Graph Realization and Concrete Non-Degenerate Witness -/

section RealizationAndWitness

private lemma card_edgeFinset_starGraph_fin {n : ℕ} (r : Fin n) :
    #(starGraph r).edgeFinset = n - 1 := by
  have hsum := (starGraph r).sum_degrees_eq_twice_card_edges
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r), degree_starGraph_center,
    Finset.sum_congr rfl (fun v hv ↦ degree_starGraph_of_ne_center (Finset.ne_of_mem_erase hv)),
    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one] at hsum
  omega

private lemma natCard_edgeSet_eq_card_edgeFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Nat.card G.edgeSet = #G.edgeFinset := by
  rw [Nat.card_eq_fintype_card, ← G.edgeFinset_card]

/-- Every integer edge count `m` in the connected range `n - 1 ≤ m ≤ n.choose 2` (`1 ≤ n`) is
realized by a connected simple graph on `Fin n` equipped with decidable adjacency. -/
theorem exists_connected_simpleGraph_fin_card_edgeFinset {n m : ℕ} (hn : 1 ≤ n)
    (hm_lo : n - 1 ≤ m) (hm_hi : m ≤ n.choose 2) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.Connected ∧ #G.edgeFinset = m := by
  let r₀ : Fin n := ⟨0, hn⟩
  let S : SimpleGraph (Fin n) := starGraph r₀
  have hS_sub : S.edgeFinset ⊆ (⊤ : SimpleGraph (Fin n)).edgeFinset := edgeFinset_mono le_top
  have hS_card : #S.edgeFinset = n - 1 := card_edgeFinset_starGraph_fin r₀
  have htop_card : #(⊤ : SimpleGraph (Fin n)).edgeFinset = n.choose 2 := by
    rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  let R : Finset (Sym2 (Fin n)) := (⊤ : SimpleGraph (Fin n)).edgeFinset \ S.edgeFinset
  have hR_card : #R = n.choose 2 - (n - 1) := by
    rw [Finset.card_sdiff_of_subset hS_sub, htop_card, hS_card]
  obtain ⟨E, hER, hE_card⟩ :=
    Finset.exists_subset_card_eq (s := R) (n := m - (n - 1)) (by rw [hR_card]; omega)
  let H : SimpleGraph (Fin n) :=
    { Adj := fun u v ↦ u ≠ v ∧ s(u, v) ∈ E
      symm := ⟨fun _ _ ⟨hne, hmem⟩ ↦ ⟨hne.symm, by rwa [Sym2.eq_swap]⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
  let _ : DecidableRel H.Adj := fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ s(u, v) ∈ E))
  let G : SimpleGraph (Fin n) := S ⊔ H
  have hH_edge : H.edgeFinset = E := by
    ext e
    induction e using Sym2.ind with | _ u v =>
      rw [H.mem_edgeFinset]
      change (u ≠ v ∧ s(u, v) ∈ E) ↔ s(u, v) ∈ E
      refine ⟨And.right, fun hmem ↦ ⟨?_, hmem⟩⟩
      have htop_mem : s(u, v) ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset :=
        (Finset.mem_sdiff.mp (hER hmem)).1
      exact (⊤ : SimpleGraph (Fin n)).mem_edgeFinset.mp htop_mem
  have hG_union : G.edgeFinset = S.edgeFinset ∪ E := by
    ext e
    induction e using Sym2.ind with | _ u v =>
      rw [G.mem_edgeFinset, Finset.mem_union, S.mem_edgeFinset, ← hH_edge, H.mem_edgeFinset]
      rfl
  have hdisj : Disjoint S.edgeFinset E :=
    Finset.disjoint_left.mpr fun e heS heE ↦ (Finset.mem_sdiff.mp (hER heE)).2 heS
  have hG_card : #G.edgeFinset = m := by
    rw [hG_union, Finset.card_union_of_disjoint hdisj, hS_card, hE_card]
    omega
  exact ⟨G, inferInstance, (connected_starGraph r₀).mono le_sup_left, by convert hG_card⟩

/-- Every integer edge count `m` strictly inside the connected range (`n - 1 < m < n.choose 2` with
`1 ≤ n`) is realized by a connected simple graph on `Fin n` that is neither edgeless, nor complete,
nor a star graph. -/
theorem exists_connected_nondeg_simpleGraph_fin_card_edgeFinset {n m : ℕ} (hn : 1 ≤ n)
    (hm_lo : n - 1 < m) (hm_hi : m < n.choose 2) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.Connected ∧ #G.edgeFinset = m ∧ G ≠ ⊥ ∧ G ≠ ⊤ ∧ ∀ r : Fin n, G ≠ starGraph r := by
  obtain ⟨G, instG, hconn, hm⟩ :=
    exists_connected_simpleGraph_fin_card_edgeFinset hn hm_lo.le hm_hi.le
  refine ⟨G, instG, hconn, hm, ?_, ?_, ?_⟩
  · intro hbot
    have hc : Nat.card G.edgeSet = m := (natCard_edgeSet_eq_card_edgeFinset G).trans hm
    rw [hbot, edgeSet_bot, Nat.card_of_isEmpty] at hc
    omega
  · intro htop
    have hc : Nat.card G.edgeSet = m := (natCard_edgeSet_eq_card_edgeFinset G).trans hm
    rw [htop, natCard_edgeSet_eq_card_edgeFinset (⊤ : SimpleGraph (Fin n)),
      card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin] at hc
    omega
  · intro r hstar
    have hc : Nat.card G.edgeSet = m := (natCard_edgeSet_eq_card_edgeFinset G).trans hm
    rw [hstar, natCard_edgeSet_eq_card_edgeFinset (starGraph r),
      card_edgeFinset_starGraph_fin r] at hc
    omega

/-- Concrete non-degenerate `[Nontrivial]` witness on the $4$-cycle `cycleGraph 4` (`n = 4`,
`m = 4`, connected, non-edgeless, non-complete, and non-star): verifies the complementary Weyl
eigenvalue inequalities, evaluates `S₂(C₄) = 6`, and instantiates the partial-sum upper bound at
`k = 2`. -/
theorem cycleGraph_four_partial_sum_witness :
    (cycleGraph 4).Connected ∧
      cycleGraph 4 ≠ ⊥ ∧
      cycleGraph 4 ≠ ⊤ ∧
      (∀ r : Fin 4, cycleGraph 4 ≠ starGraph r) ∧
      (∀ (i : Fin (Fintype.card (Fin 4))) (hi : 1 ≤ (i : ℕ)),
        ((cycleGraph 4).isHermitian_lapMatrix ℝ).eigenvalues₀ i +
          (isHermitian_onesSubLapMatrix (cycleGraph 4)).eigenvalues₀
            ⟨Fintype.card (Fin 4) - (i : ℕ), Nat.sub_lt (Nat.zero_lt_of_lt i.isLt) hi⟩ ≤ 0) ∧
      ((Fintype.card (Fin 4) : ℝ) ≤
        (cycleGraph 4).maxLapEigenvalue +
          (isHermitian_onesSubLapMatrix (cycleGraph 4)).eigenvalues₀ ⟨0, Fintype.card_pos⟩) ∧
      (cycleGraph 4).laplacianEigenvalueSum 2 = 6 ∧
      (cycleGraph 4).laplacianEigenvalueSum 2 ≤
        (Fintype.card (Fin 4) : ℝ) +
          Real.sqrt (((2 : ℝ) - 1) *
            (2 * (#(cycleGraph 4).edgeFinset : ℝ) ^ 2 / ((Fintype.card (Fin 4) : ℝ) - 1) +
              (#(cycleGraph 4).edgeFinset : ℝ) * (Fintype.card (Fin 4) : ℝ) +
              (Fintype.card (Fin 4) : ℝ) ^ 2 / 4)) := by
  have hedge : #(cycleGraph 4).edgeFinset = 4 := by decide
  have hnat_edge : Nat.card (cycleGraph 4).edgeSet = 4 :=
    (natCard_edgeSet_eq_card_edgeFinset (cycleGraph 4)).trans hedge
  have hne_bot : cycleGraph 4 ≠ ⊥ := fun h ↦ by
    have hc := hnat_edge
    rw [h, edgeSet_bot, Nat.card_of_isEmpty] at hc
    omega
  have hne_top : cycleGraph 4 ≠ ⊤ := fun h ↦ by
    have hc := hnat_edge
    rw [h, natCard_edgeSet_eq_card_edgeFinset (⊤ : SimpleGraph (Fin 4)),
      card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin] at hc
    have hch : (4 : ℕ).choose 2 = 6 := by decide
    omega
  have hne_star : ∀ r : Fin 4, cycleGraph 4 ≠ starGraph r := fun r h ↦ by
    have hc := hnat_edge
    rw [h, natCard_edgeSet_eq_card_edgeFinset (starGraph r), card_edgeFinset_starGraph_fin r] at hc
    omega
  have halg : (cycleGraph 4).algebraicConnectivity = 2 := by
    rw [algebraicConnectivity_cycleGraph (by decide),
      show (2 * Real.pi / ((4 : ℕ) : ℝ)) = Real.pi / 2 by norm_num; ring, Real.cos_pi_div_two]
    norm_num
  have hsplit : (cycleGraph 4).laplacianEigenvalueSum 3 =
      (cycleGraph 4).laplacianEigenvalueSum 2 +
        ((cycleGraph 4).isHermitian_lapMatrix ℝ).eigenvalues₀ ⟨2, by decide⟩ := by
    have hfilt : (Finset.univ.filter fun i : Fin (Fintype.card (Fin 4)) ↦ (i : ℕ) < 3) =
        insert ⟨2, by decide⟩
          (Finset.univ.filter fun i : Fin (Fintype.card (Fin 4)) ↦ (i : ℕ) < 2) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnmem : (⟨2, by decide⟩ : Fin (Fintype.card (Fin 4))) ∉
        Finset.univ.filter (fun i : Fin (Fintype.card (Fin 4)) ↦ (i : ℕ) < 2) := by
      simp
    rw [laplacianEigenvalueSum_def, laplacianEigenvalueSum_def, hfilt,
      Finset.sum_insert hnmem, add_comm]
  have heig2 : ((cycleGraph 4).isHermitian_lapMatrix ℝ).eigenvalues₀ ⟨2, by decide⟩ = 2 := by
    have hrev : (⟨1, by decide⟩ : Fin (Fintype.card (Fin 4))).rev = ⟨2, by decide⟩ := by
      ext; decide
    rw [← hrev, ← (cycleGraph 4).ascLapEigenvalue_apply,
      ascLapEigenvalue_one_eq_algebraicConnectivity, halg]
  have hsum3 : (cycleGraph 4).laplacianEigenvalueSum 3 = 8 := by
    rw [show (3 : ℕ) = Fintype.card (Fin 4) - 1 from rfl,
      (cycleGraph 4).laplacianEigenvalueSum_card_sub_one, hedge]
    norm_num
  have hsum2 : (cycleGraph 4).laplacianEigenvalueSum 2 = 6 := by linarith
  have hconn : (cycleGraph 4).Connected := by
    have h01 : (cycleGraph 4).Reachable 0 1 := Adj.reachable (by decide)
    have h12 : (cycleGraph 4).Reachable 1 2 := Adj.reachable (by decide)
    have h23 : (cycleGraph 4).Reachable 2 3 := Adj.reachable (by decide)
    have h0 : ∀ v : Fin 4, (cycleGraph 4).Reachable 0 v := fun v ↦ by
      fin_cases v
      · exact Reachable.refl 0
      · exact h01
      · exact h01.trans h12
      · exact (h01.trans h12).trans h23
    exact ⟨fun u v ↦ (h0 u).symm.trans (h0 v)⟩
  exact ⟨hconn, hne_bot, hne_top, hne_star,
    fun i hi ↦ lapMatrix_eigenvalues₀_add_onesSubLapMatrix_nonpos (cycleGraph 4) hi,
    card_le_maxLapEigenvalue_add_onesSubLapMatrix_zero (cycleGraph 4),
    hsum2,
    laplacianEigenvalueSum_le_card_add_sqrt (cycleGraph 4)
      (by decide : 2 ≤ Fintype.card (Fin 4)) (k := 2) (by decide : 1 ≤ 2)⟩

end RealizationAndWitness

end Papers.arxiv_2412_12952
