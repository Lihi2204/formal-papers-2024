module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: EERO RÄTY, ISTVÁN TOMON, "Large cuts in
   hypergraphs via energy", arXiv:2410.01682, https://arxiv.org/abs/2410.01682, DOI:
   https://doi.org/10.1017/s0305004125000362. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.EnergySurplus
public import PaperLib.Combinatorics.Hypergraph.MaxCutUniform

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Spectral Eigenvalue Inequalities, Matrix Surplus, and Graph Energy

This module formalizes Section 2 (spectral preliminaries: `\label{Weyl}` and Cauchy interlacing,
lines 182–198) and Section 3 (`\label{sect:energy}`, *Surplus and Energy*, lines 301–381) of
Eero Räty and István Tomon, *Large Cuts in Hypergraphs via Energy* (`arXiv:2410.01682`), under
standard Lean axioms by uniting `TauCeti.Analysis.Matrix.Eigenvalues`,
`PaperLib.Analysis.Matrix.SymmetricGrothendieck`, `PaperLib.Analysis.Matrix.EnergySurplus`,
`PaperLib.Combinatorics.Hypergraph.MaxCut`, and
`PaperLib.Combinatorics.Hypergraph.MaxCutUniform`:

1. Weyl's additive and perturbation inequalities (`weyl_eigenvalues_add_le`,
   `le_weyl_eigenvalues_add`, `eigenvalue_abs_sub_le_l2_opNorm`).
2. Cauchy interlacing for principal submatrices (`cauchy_interlacing_submatrix`,
   `l2_opNorm_submatrix_le`, lines 193–198).
3. Multi-graph binary surplus, zero-diagonal matrix cut surplus (`cutSurplus`),
   `[-1, 1]^n` multilinear equivalence (`surplus_two_eq_half_cutSurplus`,
   `cutSurplus_eq_sSup_Icc`), and the `K_3` counterexample
   (`not_surplus_eq_cutSurplus_completeGraphThree`) to the unrepaired `sp(G) = sp(A)` identity.
4. SDP relaxation (`sdpSurplus`), Gram vector equivalence, and symmetric Grothendieck
   inequality (`sdpSurplus_eq_gram`, `cutSurplus_le_sdpSurplus`, `sdpSurplus_le_mul_log`).
5. Energy-to-SDP lower bound (`energy_div_four_le_sdpSurplus`), logarithmic energy-to-surplus
   bounds for matrices (`energy_div_log_le_cutSurplus`) and multi-graphs
   (`surplus_two_ge_energy_div_log`), and energy subadditivity
   (`energy_add_le`).

## Main declarations

- `Papers.arxiv_2410_01682.weyl_eigenvalues_add_le`,
  `Papers.arxiv_2410_01682.le_weyl_eigenvalues_add`,
  `Papers.arxiv_2410_01682.eigenvalue_abs_sub_le_l2_opNorm`
- `Papers.arxiv_2410_01682.cauchy_interlacing_submatrix`,
  `Papers.arxiv_2410_01682.l2_opNorm_submatrix_le`
- `Papers.arxiv_2410_01682.surplus_two_eq_half_cutSurplus`,
  `Papers.arxiv_2410_01682.completeGraphThree_surplus_values`,
  `Papers.arxiv_2410_01682.not_surplus_eq_cutSurplus_completeGraphThree`,
  `Papers.arxiv_2410_01682.cutSurplus_eq_sSup_Icc`,
  `Papers.arxiv_2410_01682.sdpSurplus_eq_gram`,
  `Papers.arxiv_2410_01682.symmQuadSDPSup_eq_gram`,
  `Papers.arxiv_2410_01682.cutSurplus_le_sdpSurplus`,
  `Papers.arxiv_2410_01682.symmQuad_grothendieck_le_mul_log`,
  `Papers.arxiv_2410_01682.sdpSurplus_le_mul_log`
- `Papers.arxiv_2410_01682.energy_div_four_le_sdpSurplus`,
  `Papers.arxiv_2410_01682.energy_div_log_le_cutSurplus`,
  `Papers.arxiv_2410_01682.surplus_two_ge_energy_div_log`,
  `Papers.arxiv_2410_01682.energy_add_le`

## Source correspondence

- `main.tex`:
  - Section 2 (lines 184–198): `\label{Weyl}` (`weyl_eigenvalues_add_le`,
    `le_weyl_eigenvalues_add`, `eigenvalue_abs_sub_le_l2_opNorm`) and Cauchy interlacing
    (`cauchy_interlacing_submatrix`, `l2_opNorm_submatrix_le`).
  - Section 3 (`\label{sect:energy}`, lines 301–381):
    `\label{equ:quadratic2}` (`surplus_two_eq_half_cutSurplus`, `completeGraphThree_surplus_values`,
    `not_surplus_eq_cutSurplus_completeGraphThree`, `cutSurplus_eq_sSup_Icc`),
    `\label{equ:semidefinite}`/`\label{equ:matrix}` (`sdpSurplus_eq_gram`),
    `\label{lemma:groth}` (`symmQuadSDPSup_eq_gram`, `symmQuad_grothendieck_le_mul_log`,
    `sdpSurplus_le_mul_log`), lines 348–361
    (`energy_div_four_le_sdpSurplus`), `\label{cor:surplus_energy}`
    (`energy_div_log_le_cutSurplus`, `surplus_two_ge_energy_div_log`), and
    `\label{lemma:energy_additive}` (`energy_add_le`).

## Formalization Notes

- In `main.tex` line 315, the text writes `\surp(G) = \surp(A)` for
  the adjacency matrix `A` of a multi-graph `G`. Because line 307 sums over unordered edges
  `uv ∈ E(G)` whereas line 313 sums over ordered pairs `(i, j)`, each
  edge contributes twice to `A.cutSurplus`, giving `A.cutSurplus = 2 * G.surplus 2 2`
  (`surplus_two_eq_half_cutSurplus`). Consequently `\surp(G) = \surp(A)` fails whenever
  `0 < G.surplus 2 2`, witnessed on `K_3` (`not_surplus_eq_cutSurplus_completeGraphThree`), and
  `surplus_two_ge_energy_div_log` carries the exact factor `1 / 480 = (1 / 2) * (1 / 240)`
  (see `README.md#formalization-notes`).
-/

public section

open scoped Finset InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2410_01682

section Preliminaries

/-- **Weyl's upper eigenvalue inequality**: for real symmetric `A, B` and indices
`i + j ≤ k`, `(hA.add hB).eigenvalues₀ k ≤ hA.eigenvalues₀ i + hB.eigenvalues₀ j`. -/
theorem weyl_eigenvalues_add_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {i j k : Fin (Fintype.card ι)} (hk : (i : ℕ) + j ≤ k) :
    (hA.add hB).eigenvalues₀ k ≤ hA.eigenvalues₀ i + hB.eigenvalues₀ j :=
  hA.eigenvalues₀_add_le hB hk

/-- **Weyl's lower eigenvalue inequality**: for real symmetric `A, B` and
`k + Fintype.card ι ≤ i + j + 1`, `hA.eigenvalues₀ i + hB.eigenvalues₀ j ≤
(hA.add hB).eigenvalues₀ k`. -/
theorem le_weyl_eigenvalues_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {i j k : Fin (Fintype.card ι)} (hk : (k : ℕ) + Fintype.card ι ≤ i + j + 1) :
    hA.eigenvalues₀ i + hB.eigenvalues₀ j ≤ (hA.add hB).eigenvalues₀ k :=
  hA.le_eigenvalues₀_add hB hk

/-- **Weyl spectral stability**: `|(hA.add hB).eigenvalues₀ i - hA.eigenvalues₀ i|
≤ ‖B‖` for real symmetric `A, B`. -/
theorem eigenvalue_abs_sub_le_l2_opNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (i : Fin (Fintype.card ι)) :
    |(hA.add hB).eigenvalues₀ i - hA.eigenvalues₀ i| ≤ ‖B‖ := by
  simpa using (hA.add hB).abs_eigenvalues₀_sub_le_norm hA i

/-- **Cauchy interlacing theorem** for principal submatrices of a real symmetric matrix `A`. -/
theorem cauchy_interlacing_submatrix {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {A : Matrix n n ℝ} (hA : A.IsHermitian) (f : m ↪ n)
    (i : Fin (Fintype.card m)) :
    hA.eigenvalues₀ (Fin.cast (Nat.add_sub_of_le (Fintype.card_le_of_embedding f))
      (i.addNat (Fintype.card n - Fintype.card m))) ≤ (hA.submatrix f).eigenvalues₀ i ∧
      (hA.submatrix f).eigenvalues₀ i ≤
        hA.eigenvalues₀ (Fin.castLE (Fintype.card_le_of_embedding f) i) :=
  ⟨hA.eigenvalues₀_le_eigenvalues₀_submatrix f i, hA.eigenvalues₀_submatrix_le f i⟩

/-- **Principal submatrix operator norm monotonicity**: `‖A.submatrix f f‖ ≤ ‖A‖`. -/
theorem l2_opNorm_submatrix_le {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {A : Matrix n n ℝ} (hA : A.IsHermitian) (f : m ↪ n) :
    ‖A.submatrix f f‖ ≤ ‖A‖ :=
  hA.l2_opNorm_submatrix_le f

end Preliminaries

section SurplusAndEnergy

/-- **Multi-graph surplus via adjacency cut surplus**: for any
`2`-uniform multi-hypergraph `G`, `G.surplus 2 2 = G.adjMatrix.cutSurplus / 2`. -/
theorem surplus_two_eq_half_cutSurplus {V E : Type*} {G : MultiHypergraph V E}
    (hG : G.IsUniform 2) : G.surplus 2 2 = G.adjMatrix.cutSurplus / 2 :=
  (G.half_mul_cutSurplus_adjMatrix hG).symm

/-- Explicit witness values on `G := MultiHypergraph.completeGraphThree` (`K_3`, `r = 2`),
showing `G.IsUniform 2`, `0 < G.surplus 2 2`, `G.surplus 2 2 = 1 / 2`, and
`G.adjMatrix.cutSurplus = 1`. -/
theorem completeGraphThree_surplus_values :
    MultiHypergraph.completeGraphThree.IsUniform 2 ∧
      0 < MultiHypergraph.completeGraphThree.surplus 2 2 ∧
      MultiHypergraph.completeGraphThree.surplus 2 2 = 1 / 2 ∧
      MultiHypergraph.completeGraphThree.adjMatrix.cutSurplus = 1 :=
  ⟨TauCeti.UniformHypergraph.isUniform_toMultiHypergraph _,
    by rw [MultiHypergraph.exists_maxCut_witnesses.2.1]; norm_num,
    MultiHypergraph.exists_maxCut_witnesses.2.1,
    MultiHypergraph.exists_maxCut_witnesses.2.2.1⟩

/-- On `K_3` (`MultiHypergraph.completeGraphThree`), `G.surplus 2 2 = 1 / 2` (strictly positive)
whereas `G.adjMatrix.cutSurplus = 1`, refuting `\surp(G) = \surp(A)` under the ordered-pair
definition of matrix cut surplus (`\label{sect:energy}`, line 315). -/
theorem not_surplus_eq_cutSurplus_completeGraphThree :
    MultiHypergraph.completeGraphThree.surplus 2 2 ≠
      MultiHypergraph.completeGraphThree.adjMatrix.cutSurplus := by
  obtain ⟨_, _, h1, h2⟩ := completeGraphThree_surplus_values; rw [h1, h2]; norm_num

/-- **Multilinear cube equivalence**: for zero-diagonal `A`,
`A.cutSurplus` equals the supremum of `-(1 / 2) ∑ᵢⱼ Aᵢⱼ xᵢ xⱼ` over `x ∈ [-1, 1] ^ n`. -/
theorem cutSurplus_eq_sSup_Icc {n : Type*} [Fintype n] (A : Matrix n n ℝ)
    (hdiag : ∀ i, A i i = 0) :
    A.cutSurplus = sSup { -(1 / 2 : ℝ) * ∑ i, ∑ j, A i j * x i * x j |
      (x : n → ℝ) (_ : ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) } :=
  A.cutSurplus_eq_sSup_Icc hdiag

/-- **Gram vector equivalence for SDP surplus** (`\label{equ:semidefinite}` and
`\label{equ:matrix}`). -/
theorem sdpSurplus_eq_gram {n : Type*} [Fintype n] (A : Matrix n n ℝ) :
    A.sdpSurplus = sSup { -(1 / 2 : ℝ) * ∑ i, ∑ j, A i j * ⟪z i, z j⟫_ℝ |
      (z : n → EuclideanSpace ℝ (Fin (Fintype.card n))) (_ : ∀ i, ‖z i‖ ≤ 1) } :=
  A.sdpSurplus_eq_sSup_inner

/-- **Gram vector equivalence for symmetric quadratic SDP supremum**. -/
theorem symmQuadSDPSup_eq_gram {n : Type*} [Fintype n] (M : Matrix n n ℝ) :
    M.symmQuadSDPSup = sSup { ∑ i, ∑ j, M i j * ⟪z i, z j⟫_ℝ |
      (z : n → EuclideanSpace ℝ (Fin (Fintype.card n))) (_ : ∀ i, ‖z i‖ ≤ 1) } :=
  M.symmQuadSDPSup_eq_sSup_inner

/-- Relaxation inequality `A.cutSurplus ≤ A.sdpSurplus`. -/
theorem cutSurplus_le_sdpSurplus {n : Type*} [Fintype n] (A : Matrix n n ℝ) :
    A.cutSurplus ≤ A.sdpSurplus :=
  A.cutSurplus_le_sdpSurplus

/-- **Symmetric Grothendieck inequality**: for `2 ≤ Fintype.card n` and
any real symmetric matrix `M : Matrix n n ℝ`,
`M.symmQuadCubeSup ≤ M.symmQuadSDPSup ≤ 60 * M.symmQuadCubeSup * Real.log (Fintype.card n)`. -/
theorem symmQuad_grothendieck_le_mul_log {n : Type*} [Fintype n] (M : Matrix n n ℝ)
    (hM : M.IsSymm) (hn : 2 ≤ Fintype.card n) :
    M.symmQuadCubeSup ≤ M.symmQuadSDPSup ∧
      M.symmQuadSDPSup ≤ 60 * M.symmQuadCubeSup * Real.log (Fintype.card n) :=
  ⟨M.symmQuadCubeSup_le_symmQuadSDPSup, M.symmQuadSDPSup_le_mul_log hM hn⟩

/-- **Symmetric Grothendieck inequality for cut surplus**: for
`2 ≤ Fintype.card n` and zero-diagonal `A`, `A.sdpSurplus ≤ 60 * A.cutSurplus * Real.log |n|`. -/
theorem sdpSurplus_le_mul_log {n : Type*} [Fintype n] (A : Matrix n n ℝ)
    (hdiag : ∀ i, A i i = 0) (hn : 2 ≤ Fintype.card n) :
    A.sdpSurplus ≤ 60 * A.cutSurplus * Real.log (Fintype.card n) :=
  A.sdpSurplus_le_mul_log hdiag hn

/-- **Energy lower bound for SDP surplus** (Section 3, lines 348–361): for traceless real
symmetric `A`, `(1 / 4 : ℝ) * hA.energy ≤ A.sdpSurplus`. -/
theorem energy_div_four_le_sdpSurplus {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (htr : A.trace = 0) :
    (1 / 4 : ℝ) * hA.energy ≤ A.sdpSurplus :=
  hA.energy_div_four_le_sdpSurplus htr

/-- **Energy-to-cut-surplus bound for zero-diagonal symmetric matrices**: `(1 / 240) *
(hA.energy / Real.log (Fintype.card n)) ≤ A.cutSurplus`
whenever `2 ≤ Fintype.card n`. -/
theorem energy_div_log_le_cutSurplus {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (hdiag : ∀ i, A i i = 0)
    (hn : 2 ≤ Fintype.card n) :
    (1 / 240 : ℝ) * (hA.energy / Real.log (Fintype.card n)) ≤ A.cutSurplus :=
  hA.energy_div_log_le_cutSurplus hdiag hn

/-- **Energy-to-surplus bound for multi-graphs**: every
`2`-uniform multi-hypergraph `G` with `2 ≤ #G.verts` satisfies
`(1 / 480 : ℝ) * (G.isHermitian_adjMatrix.energy / Real.log #G.verts) ≤ G.surplus 2 2`. -/
theorem surplus_two_ge_energy_div_log {V E : Type*} [DecidableEq V] (G : MultiHypergraph V E)
    (hG : G.IsUniform 2) (hV : 2 ≤ #G.verts) :
    (1 / 480 : ℝ) * (G.isHermitian_adjMatrix.energy / Real.log (#G.verts : ℝ)) ≤
      G.surplus 2 2 := by
  have h1 := G.isHermitian_adjMatrix.energy_div_log_le_cutSurplus G.adjMatrix_diag
    (by simpa [Fintype.card_coe] using hV)
  rw [Fintype.card_coe, G.cutSurplus_adjMatrix hG] at h1
  linarith

/-- **Weyl subadditivity of matrix energy**: for real symmetric
`A, B : Matrix n n ℝ`, `(hA.add hB).energy ≤ 4 * (hA.energy + hB.energy)`. -/
theorem energy_add_le {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (hA.add hB).energy ≤ 4 * (hA.energy + hB.energy) :=
  hA.energy_add_le hB

end SurplusAndEnergy

end Papers.arxiv_2410_01682
