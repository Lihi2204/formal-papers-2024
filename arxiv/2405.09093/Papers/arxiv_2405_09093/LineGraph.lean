module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saieed Akbari, Irena M. Jovanović, Johnny
   Lim, "Line graphs and Nordhaus-Gaddum-type bounds for self-loop graphs", arXiv:2405.09093,
   https://arxiv.org/abs/2405.09093. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2405_09093.Defs

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# The Line Graph of a Self-Loop Graph

Complete formalization under standard Lean axioms of Section 2 of
`arXiv:2405.09093` (*Line graphs and Nordhaus-Gaddum-type bounds for self-loop graphs*, by
Saieed Akbari, Irena M. Jovanović, and Johnny Lim):

1. **Day–So partitioned matrix singular-value inequality**: for any `2 × 2` block matrix
   `Matrix.fromBlocks A X Y B` with square diagonal blocks `A` and `B`,
   `A.traceNorm + B.traceNorm ≤ (Matrix.fromBlocks A X Y B).traceNorm`.
2. **Strict vertex-deletion energy bounds for independent sets and cliques**: if `S` is a nonempty
   proper independent set (or clique `Q`) in a finite simple graph `G` of order `n ≥ 2`, then
   `(G.induce Sᶜ).energy < G.selfLoopEnergy S` (and `(G.induce Qᶜ).energy < G.selfLoopEnergy Q`).
3. **Line-graph energy comparison and edgeless boundary analysis**: for any nonempty `S ⊆ V`,
   `G.lineGraph.energy < (selfLoopLineGraph G S).energy` holds if and only if `G ≠ ⊥`, together
   with the explicit edgeless counterexample on `⊥ : SimpleGraph (Fin 3)` and `S = {0, 1}`.
4. **Incidence-matrix factorizations and spectral lower bound `-2`**:
   `selfLoopIncMatrix G S R * (selfLoopIncMatrix G S R)ᵀ = selfLoopSignlessLapMatrix G S R`,
   `(selfLoopIncMatrix G S R)ᵀ * selfLoopIncMatrix G S R = (selfLoopLineGraph G S).adjMatrix R +
   2 • J_m`, and `-2 ≤ (selfLoopLineGraph G S).adjEigenvalues i` for every eigenvalue of `L(G_S)`.
5. **Schur-complement determinant formula and characteristic polynomial of `L(G_{Set.univ})`**:
   both the unconditional polynomial identity `mul_charpoly_selfLoopLineGraph_univ` in `ℝ[X]` and
   the rational evaluation identity `eval_charpoly_selfLoopLineGraph_univ` at `λ ≠ 0`, `λ ≠ 1`.

## Main declarations

- **Block trace-norm inequality**: `traceNorm_add_traceNorm_le_fromBlocks`,
  `sum_singularValues_add_le_fromBlocks`.
- **Independent-set and clique deletion energy bounds**:
  `adjEigenvalues_last_withLoops_nonpos`, `traceNorm_adjMatrix_withLoops_lt_selfLoopEnergy_add`,
  `energy_induce_compl_lt_selfLoopEnergy_of_isIndepSet`,
  `energy_induce_compl_lt_selfLoopEnergy_of_isClique`.
- **Self-loop line-graph energy comparison & counterexample**:
  `energy_selfLoopLineGraph_bot`, `energy_selfLoopLineGraph_empty`,
  `energy_lineGraph_lt_energy_selfLoopLineGraph`,
  `energy_lineGraph_lt_energy_selfLoopLineGraph_of_edgeFinset_nonempty`,
  `energy_lineGraph_lt_energy_loopedLineGraph`,
  `energy_lineGraph_lt_energy_selfLoopLineGraph_iff`,
  `counterexample_cor2_5_edgeless`.
- **Incidence factorizations & `-2` eigenvalue lower bound**:
  `edgeIncMatrix_mul_transpose`, `selfLoopIncMatrix_mul_transpose`,
  `transpose_edgeIncMatrix_mul_self`, `transpose_selfLoopIncMatrix_mul_self`,
  `posSemidef_selfLoopSignlessLapMatrix`, `posSemidef_transpose_selfLoopIncMatrix_mul_self`,
  `neg_two_le_adjEigenvalues_selfLoopLineGraph`,
  `neg_two_le_mem_roots_charpoly_selfLoopLineGraph`,
  `neg_two_le_adjEigenvalues_loopedLineGraph`,
  `neg_two_le_mem_roots_charpoly_loopedLineGraph`.
- **Schur determinant & `L(\widehat{G})` characteristic polynomial**:
  `det_fromBlocks_eq_mul_schur`, `reindex_adjMatrix_selfLoopLineGraph_univ`,
  `mul_charpoly_selfLoopLineGraph_univ`, `mul_charpoly_loopedLineGraph_univ`,
  `eval_charpoly_selfLoopLineGraph_univ`, `eval_charpoly_loopedLineGraph_univ`.

## Source correspondence

Corresponds to `main5.5_accepted_ver_May2024.tex`, Section 2
(`\label{Sec2}`, lines 388–583):
- Theorem 2.1 (`\label{Day&So}`, lines 396–406): `traceNorm_add_traceNorm_le_fromBlocks`,
  `sum_singularValues_add_le_fromBlocks`.
- Theorem 2.2 (`\label{independent}`, lines 411–436):
  `energy_induce_compl_lt_selfLoopEnergy_of_isIndepSet`.
- Theorem 2.3 (lines 441–443): `energy_induce_compl_lt_selfLoopEnergy_of_isClique`.
- Corollary 2.5 (lines 470–478): `energy_lineGraph_lt_energy_selfLoopLineGraph`,
  `energy_lineGraph_lt_energy_selfLoopLineGraph_iff`, `counterexample_cor2_5_edgeless`.
- Incidence identities (lines 482–537): `edgeIncMatrix_mul_transpose`,
  `selfLoopIncMatrix_mul_transpose`, `transpose_edgeIncMatrix_mul_self`,
  `transpose_selfLoopIncMatrix_mul_self`.
- Theorem 2.6 (lines 505–542): `neg_two_le_adjEigenvalues_selfLoopLineGraph`,
  `neg_two_le_adjEigenvalues_loopedLineGraph`.
- Lemma 2.7 (`\label{lemma}`, lines 546–555): `det_fromBlocks_eq_mul_schur`.
- Theorem 2.8 (`\label{characteristic_line}`, lines 558–582):
  `mul_charpoly_selfLoopLineGraph_univ`, `eval_charpoly_selfLoopLineGraph_univ`,
  `eval_charpoly_loopedLineGraph_univ`.

## Formalization Notes

- **Corollary 2.5 (`arXiv:2405.09093v1`, Section 2, lines 470–478)**: The stated inequality
  `\mathcal{E}(L(G)) < \mathcal{E}(L(G_S))` for a simple graph `G` of order `n ≥ 2` and nonempty
  `S ⊆ V(G)` omits the hypothesis that `G` has at least one edge (`G ≠ ⊥`). Its proof applies
  Theorem 2.2 to the independent set of `σ = |S|` loop vertices inside
  `L(G_S)`, which has `m + σ` vertices (`m = |E(G)|`), requiring `σ ≤ (m + σ) - 1`, i.e. `m ≥ 1`.
  When `G = ⊥` (for instance `G = ⊥` on `Fin 3` with `S = {0, 1}`), `L(G)` is the empty graph on
  `0` vertices with `\mathcal{E}(L(G)) = 0` while `L(G_S)` has adjacency matrix `I_σ` with all
  `σ` vertices looped, so `\mathcal{E}(L(G_S)) = 0` as well (`counterexample_cor2_5_edgeless`).
  Adding `G ≠ ⊥` makes the strict inequality both valid
  (`energy_lineGraph_lt_energy_selfLoopLineGraph`) and sharp
  (`energy_lineGraph_lt_energy_selfLoopLineGraph_iff`).
-/

@[expose] public section

open scoped Matrix Polynomial ComplexOrder

namespace Papers.arxiv_2405_09093

/-! ### 1. Day–So Partitioned Matrix Singular-Value Inequality -/

section DaySoBlock

/-- **Day–So partitioned matrix trace-norm inequality**: for any `2 × 2` block matrix
`Matrix.fromBlocks A X Y B` over an `RCLike` scalar field `𝕜` with square diagonal blocks `A` and
`B`, the sum of the trace norms of `A` and `B` is at most the trace norm of the block matrix. -/
theorem traceNorm_add_traceNorm_le_fromBlocks {m n 𝕜 : Type*} [Fintype m] [Fintype n]
    [RCLike 𝕜] (A : Matrix m m 𝕜) (X : Matrix m n 𝕜) (Y : Matrix n m 𝕜) (B : Matrix n n 𝕜) :
    A.traceNorm + B.traceNorm ≤ (Matrix.fromBlocks A X Y B).traceNorm := by
  classical
  obtain ⟨U, hU, hUA⟩ := Matrix.exists_unitary_mul_posSemidef A
  obtain ⟨V, hV, hVB⟩ := Matrix.exists_unitary_mul_posSemidef B
  let W : Matrix (m ⊕ n) (m ⊕ n) 𝕜 := Matrix.fromBlocks U 0 0 V
  have hW : W ∈ Matrix.unitaryGroup (m ⊕ n) 𝕜 := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    have hUU : U * Uᴴ = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hU
    have hVV : V * Vᴴ = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hV
    dsimp only [W]
    rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
    simp [hUU, hVV, Matrix.fromBlocks_one]
  have htr : (W * Matrix.fromBlocks A X Y B).trace = (U * A).trace + (V * B).trace := by
    dsimp only [W]
    rw [Matrix.fromBlocks_multiply]
    simp [Matrix.trace, Fintype.sum_sum_type]
  calc
    A.traceNorm + B.traceNorm
      = (U * A).traceNorm + (V * B).traceNorm := by
          rw [Matrix.traceNorm_unitary_mul ⟨U, hU⟩ A, Matrix.traceNorm_unitary_mul ⟨V, hV⟩ B]
    _ = RCLike.re (U * A).trace + RCLike.re (V * B).trace := by
          rw [hUA.traceNorm_eq_re_trace, hVB.traceNorm_eq_re_trace]
    _ = RCLike.re (W * Matrix.fromBlocks A X Y B).trace := by
          rw [htr, map_add]
    _ ≤ (Matrix.fromBlocks A X Y B).traceNorm :=
          Matrix.re_trace_unitary_mul_le_traceNorm (Matrix.fromBlocks A X Y B) hW

/-- Singular-value sum formulation of the Day–So partitioned matrix inequality: the singular values
of the diagonal blocks `A` and `B` sum to at most the singular-value sum of
`Matrix.fromBlocks A X Y B`. -/
theorem sum_singularValues_add_le_fromBlocks {m n 𝕜 : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [RCLike 𝕜] (A : Matrix m m 𝕜) (X : Matrix m n 𝕜)
    (Y : Matrix n m 𝕜) (B : Matrix n n 𝕜) :
    ∑ i : Fin (Fintype.card m), (Matrix.toEuclideanLin A).singularValues i +
      ∑ j : Fin (Fintype.card n), (Matrix.toEuclideanLin B).singularValues j ≤
    ∑ k : Fin (Fintype.card (m ⊕ n)),
      (Matrix.toEuclideanLin (Matrix.fromBlocks A X Y B)).singularValues k := by
  simpa only [← Matrix.traceNorm_eq_sum_singularValues] using
    traceNorm_add_traceNorm_le_fromBlocks A X Y B

end DaySoBlock

/-! ### 2. Strict Vertex-Deletion Energy Bounds for Independent Sets and Cliques -/

section DeletionEnergyBounds

private lemma traceNorm_adjMatrix_eq_energy {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] :
    (H.adjMatrix ℝ).traceNorm = H.energy := by
  rw [H.isHermitian_adjMatrix_real.traceNorm_eq_sum_abs_eigenvalues₀, SimpleGraph.energy_def,
    SimpleGraph.adjEigenvalues_def]

private lemma traceNorm_allOnes_real (ι : Type*) [Fintype ι] :
    (Matrix.allOnes ι ι ℝ).traceNorm = (Fintype.card ι : ℝ) := by
  have hpsd : (Matrix.allOnes ι ι ℝ).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr Matrix.isSymm_allOnes) fun x ↦ ?_
    rw [star_trivial]
    have hquad : x ⬝ᵥ (Matrix.allOnes ι ι ℝ *ᵥ x) = (∑ i : ι, x i) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Matrix.allOnes_apply, one_mul, ← Finset.sum_mul, sq]
    rw [hquad]
    exact sq_nonneg _
  rw [hpsd.traceNorm_eq_trace_real]
  simp [Matrix.trace]

/-- Whenever `S` is a proper subset of a finite vertex type `V` (`S.ncard < Fintype.card V`), the
least adjacency eigenvalue of `G.withLoops S` is non-positive. -/
theorem adjEigenvalues_last_withLoops_nonpos {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {S : Set V} (hlt : S.ncard < Fintype.card V) :
    (G.withLoops S).adjEigenvalues ⟨Fintype.card V - 1, by omega⟩ ≤ 0 := by
  have hex : ∃ v : V, v ∉ S := by
    by_contra hall
    push Not at hall
    have huniv : S = Set.univ := Set.eq_univ_of_forall hall
    rw [huniv, Set.ncard_univ, Nat.card_eq_fintype_card] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨v, hv⟩ := hex
  let f : Fin 1 ↪ V := ⟨fun _ ↦ v, fun i j _ ↦ Subsingleton.elim i j⟩
  have hloop : (loopedComap (G.withLoops S) f).loopSet = ∅ := by
    ext i
    rw [Set.mem_empty_iff_false, iff_false]
    change ¬ (G.withLoops S).Adj v v
    simp [hv]
  have hsum := (loopedComap (G.withLoops S) f).sum_adjEigenvalues_eq_ncard_loopSet
  have hcard1 : Fintype.card (Fin 1) = 1 := Fintype.card_fin 1
  let z0 : Fin (Fintype.card (Fin 1)) := ⟨0, by omega⟩
  have heig0 : (loopedComap (G.withLoops S) f).adjEigenvalues z0 = 0 := by
    have huniv_fin : (Finset.univ : Finset (Fin (Fintype.card (Fin 1)))) = {z0} := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Fin.ext (by have hj := j.2; omega)
    rw [huniv_fin, Finset.sum_singleton, hloop, Set.ncard_empty, Nat.cast_zero] at hsum
    exact hsum
  have hint := (interlacing_submatrix_loopedGraph (G.withLoops S) f z0).1
  have hidx :
      (⟨Fintype.card V - Fintype.card (Fin 1) + z0.1,
        by have := Fintype.card_le_of_embedding f; omega⟩ : Fin (Fintype.card V)) =
      ⟨Fintype.card V - 1, by omega⟩ := by
    ext
    simp [z0]
  rwa [heig0, hidx] at hint

/-- Strict triangle inequality relating the trace norm of `(G.withLoops S).adjMatrix ℝ` to the
Gutman self-loop energy `G.selfLoopEnergy S` whenever `1 ≤ S.ncard` and
`S.ncard < Fintype.card V`. -/
theorem traceNorm_adjMatrix_withLoops_lt_selfLoopEnergy_add {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) {S : Set V} (hpos : 1 ≤ S.ncard)
    (hlt : S.ncard < Fintype.card V) :
    ((G.withLoops S).adjMatrix ℝ).traceNorm < G.selfLoopEnergy S + (S.ncard : ℝ) := by
  set n := Fintype.card V
  set σ := S.ncard
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hσ_pos : (0 : ℝ) < (σ : ℝ) := Nat.cast_pos.mpr (by omega)
  let c : ℝ := (σ : ℝ) / (n : ℝ)
  have hc_pos : 0 < c := div_pos hσ_pos hn_pos
  let i₀ : Fin n := ⟨n - 1, by omega⟩
  have hnonpos : (G.withLoops S).adjEigenvalues i₀ ≤ 0 :=
    adjEigenvalues_last_withLoops_nonpos G hlt
  have hterm_le : ∀ i : Fin n,
      |(G.withLoops S).adjEigenvalues i| ≤ |(G.withLoops S).adjEigenvalues i - c| + c := by
    intro i
    calc
      |(G.withLoops S).adjEigenvalues i|
        = |((G.withLoops S).adjEigenvalues i - c) + c| := by ring_nf
      _ ≤ |(G.withLoops S).adjEigenvalues i - c| + |c| := abs_add_le _ _
      _ = |(G.withLoops S).adjEigenvalues i - c| + c := by rw [abs_of_pos hc_pos]
  have hterm_lt :
      |(G.withLoops S).adjEigenvalues i₀| < |(G.withLoops S).adjEigenvalues i₀ - c| + c := by
    rw [abs_of_nonpos hnonpos, abs_of_neg (by linarith)]
    linarith
  have hsum_lt :
      ∑ i : Fin n, |(G.withLoops S).adjEigenvalues i| <
        ∑ i : Fin n, (|(G.withLoops S).adjEigenvalues i - c| + c) :=
    Finset.sum_lt_sum (fun i _ ↦ hterm_le i) ⟨i₀, Finset.mem_univ i₀, hterm_lt⟩
  have htn : ((G.withLoops S).adjMatrix ℝ).traceNorm =
      ∑ i : Fin n, |(G.withLoops S).adjEigenvalues i| := by
    rw [(G.withLoops S).isHermitian_adjMatrix_real.traceNorm_eq_sum_abs_eigenvalues₀,
      LoopedGraph.adjEigenvalues_def]
  have hrhs :
      ∑ i : Fin n, (|(G.withLoops S).adjEigenvalues i - c| + c) =
        G.selfLoopEnergy S + (σ : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      SimpleGraph.selfLoopEnergy_def, LoopedGraph.energy_def, G.loopSet_withLoops]
    rw [mul_div_cancel₀ (σ : ℝ) hn_pos.ne']
  rwa [htn, ← hrhs]

private lemma reindex_adjMatrix_withLoops_compl {V : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) [DecidablePred (· ∈ S)] :
    Matrix.reindex
        (((Equiv.sumComm ↥Sᶜ ↥S).trans (Equiv.Set.sumCompl S)).symm)
        (((Equiv.sumComm ↥Sᶜ ↥S).trans (Equiv.Set.sumCompl S)).symm)
        ((G.withLoops S).adjMatrix ℝ) =
      Matrix.fromBlocks ((G.induce Sᶜ).adjMatrix ℝ)
        (Matrix.of fun u : ↥S ↦ fun w : ↥Sᶜ ↦ (G.withLoops S).adjMatrix ℝ u.1 w.1)ᵀ
        (Matrix.of fun u : ↥S ↦ fun w : ↥Sᶜ ↦ (G.withLoops S).adjMatrix ℝ u.1 w.1)
        (Matrix.of fun u₁ u₂ : ↥S ↦ (G.withLoops S).adjMatrix ℝ u₁.1 u₂.1) := by
  classical
  ext (w₁ | u₁) (w₂ | u₂)
  · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      Matrix.fromBlocks_apply₁₁]
    change (G.withLoops S).adjMatrix ℝ w₁.1 w₂.1 = (G.induce Sᶜ).adjMatrix ℝ w₁ w₂
    by_cases hw : w₁ = w₂
    · subst hw
      have hnadj : ¬ (G.withLoops S).Adj w₁.1 w₁.1 := by simp [show w₁.1 ∉ S from w₁.2]
      rw [LoopedGraph.adjMatrix_apply_of_not_adj hnadj]
      simp
    · have hne : w₁.1 ≠ w₂.1 := Subtype.coe_ne_coe.mpr hw
      by_cases hadj : G.Adj w₁.1 w₂.1
      · rw [LoopedGraph.adjMatrix_apply_of_adj ((G.withLoops_adj_of_ne S hne).mpr hadj)]
        simp [SimpleGraph.adjMatrix_apply, hadj]
      · have hL : ¬ (G.withLoops S).Adj w₁.1 w₂.1 :=
          fun h ↦ hadj ((G.withLoops_adj_of_ne S hne).mp h)
        rw [LoopedGraph.adjMatrix_apply_of_not_adj hL]
        simp [SimpleGraph.adjMatrix_apply, hadj]
  · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      Matrix.fromBlocks_apply₁₂, Matrix.transpose_apply, Matrix.of_apply]
    exact congrFun (congrFun ((G.withLoops S).transpose_adjMatrix ℝ) u₂.1) w₁.1
  · rfl
  · rfl

/-- **Independent-set vertex-deletion energy inequality**: if `G` is a finite simple graph on
`n ≥ 2` vertices and `S ⊆ V` is an independent set of size `1 ≤ |S| ≤ n - 1`, then the energy of
the induced subgraph `G \ S` is strictly less than the self-loop energy `G.selfLoopEnergy S`. -/
theorem energy_induce_compl_lt_selfLoopEnergy_of_isIndepSet {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {S : Set V} [Fintype ↥Sᶜ]
    (hn : 2 ≤ Fintype.card V) (hS : G.IsIndepSet S) (hσ1 : 1 ≤ S.ncard)
    (hσ2 : S.ncard ≤ Fintype.card V - 1) :
    (G.induce Sᶜ).energy < G.selfLoopEnergy S := by
  have hlt : S.ncard < Fintype.card V :=
    Nat.lt_of_le_pred (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) hσ2
  have hind_tn : (G.induce Sᶜ).energy = ((G.induce Sᶜ).adjMatrix ℝ).traceNorm :=
    (traceNorm_adjMatrix_eq_energy (G.induce Sᶜ)).symm
  classical
  let e : ↥Sᶜ ⊕ ↥S ≃ V := (Equiv.sumComm ↥Sᶜ ↥S).trans (Equiv.Set.sumCompl S)
  let M : Matrix ↥S ↥Sᶜ ℝ := Matrix.of fun u w ↦ (G.withLoops S).adjMatrix ℝ u.1 w.1
  have hblock₂₂ :
      (Matrix.of fun u₁ u₂ : ↥S ↦ (G.withLoops S).adjMatrix ℝ u₁.1 u₂.1) =
        (1 : Matrix ↥S ↥S ℝ) := by
    ext u₁ u₂
    by_cases hu : u₁ = u₂
    · subst hu; simp [u₁.2]
    · have hne : u₁.1 ≠ u₂.1 := Subtype.coe_ne_coe.mpr hu
      have hnadj_L : ¬ (G.withLoops S).Adj u₁.1 u₂.1 :=
        fun h ↦ hS u₁.2 u₂.2 hne ((G.withLoops_adj_of_ne S hne).mp h)
      rw [Matrix.of_apply, LoopedGraph.adjMatrix_apply_of_not_adj hnadj_L, Matrix.one_apply_ne hu]
  have hreind :
      Matrix.reindex e.symm e.symm ((G.withLoops S).adjMatrix ℝ) =
        Matrix.fromBlocks ((G.induce Sᶜ).adjMatrix ℝ) Mᵀ M (1 : Matrix ↥S ↥S ℝ) := by
    simpa only [e, M, hblock₂₂] using reindex_adjMatrix_withLoops_compl G S
  have hcardS : (Fintype.card ↥S : ℝ) = (S.ncard : ℝ) := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hday :
      (G.induce Sᶜ).energy + (S.ncard : ℝ) ≤ ((G.withLoops S).adjMatrix ℝ).traceNorm := by
    calc
      (G.induce Sᶜ).energy + (S.ncard : ℝ)
        = ((G.induce Sᶜ).adjMatrix ℝ).traceNorm + (1 : Matrix ↥S ↥S ℝ).traceNorm := by
            rw [hind_tn, Matrix.traceNorm_one, hcardS]
      _ ≤ (Matrix.fromBlocks ((G.induce Sᶜ).adjMatrix ℝ) Mᵀ M (1 : Matrix ↥S ↥S ℝ)).traceNorm :=
            traceNorm_add_traceNorm_le_fromBlocks _ _ _ _
      _ = ((G.withLoops S).adjMatrix ℝ).traceNorm := by
            rw [← hreind, Matrix.traceNorm_reindex]
  linarith [traceNorm_adjMatrix_withLoops_lt_selfLoopEnergy_add G hσ1 hlt]

/-- **Clique vertex-deletion energy inequality**: if `G` is a finite simple graph on `n ≥ 2`
vertices and `Q ⊆ V` is a clique of size `1 ≤ |Q| ≤ n - 1`, then the energy of the induced subgraph
`G \ Q` is strictly less than the self-loop energy `G.selfLoopEnergy Q`. -/
theorem energy_induce_compl_lt_selfLoopEnergy_of_isClique {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {Q : Set V} [Fintype ↥Qᶜ]
    (hn : 2 ≤ Fintype.card V) (hQ : G.IsClique Q) (hσ1 : 1 ≤ Q.ncard)
    (hσ2 : Q.ncard ≤ Fintype.card V - 1) :
    (G.induce Qᶜ).energy < G.selfLoopEnergy Q := by
  have hlt : Q.ncard < Fintype.card V :=
    Nat.lt_of_le_pred (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) hσ2
  have hind_tn : (G.induce Qᶜ).energy = ((G.induce Qᶜ).adjMatrix ℝ).traceNorm :=
    (traceNorm_adjMatrix_eq_energy (G.induce Qᶜ)).symm
  classical
  let e : ↥Qᶜ ⊕ ↥Q ≃ V := (Equiv.sumComm ↥Qᶜ ↥Q).trans (Equiv.Set.sumCompl Q)
  let M : Matrix ↥Q ↥Qᶜ ℝ := Matrix.of fun u w ↦ (G.withLoops Q).adjMatrix ℝ u.1 w.1
  have hblock₂₂ :
      (Matrix.of fun u₁ u₂ : ↥Q ↦ (G.withLoops Q).adjMatrix ℝ u₁.1 u₂.1) =
        Matrix.allOnes ↥Q ↥Q ℝ := by
    ext u₁ u₂
    by_cases hu : u₁ = u₂
    · subst hu; simp [u₁.2]
    · have hne : u₁.1 ≠ u₂.1 := Subtype.coe_ne_coe.mpr hu
      simp only [Matrix.of_apply, Matrix.allOnes_apply]
      exact LoopedGraph.adjMatrix_apply_of_adj
        ((G.withLoops_adj_of_ne Q hne).mpr (hQ u₁.2 u₂.2 hne))
  have hreind :
      Matrix.reindex e.symm e.symm ((G.withLoops Q).adjMatrix ℝ) =
        Matrix.fromBlocks ((G.induce Qᶜ).adjMatrix ℝ) Mᵀ M (Matrix.allOnes ↥Q ↥Q ℝ) := by
    simpa only [e, M, hblock₂₂] using reindex_adjMatrix_withLoops_compl G Q
  have hcardQ : (Fintype.card ↥Q : ℝ) = (Q.ncard : ℝ) := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hday :
      (G.induce Qᶜ).energy + (Q.ncard : ℝ) ≤ ((G.withLoops Q).adjMatrix ℝ).traceNorm := by
    calc
      (G.induce Qᶜ).energy + (Q.ncard : ℝ)
        = ((G.induce Qᶜ).adjMatrix ℝ).traceNorm + (Matrix.allOnes ↥Q ↥Q ℝ).traceNorm := by
            rw [hind_tn, traceNorm_allOnes_real, hcardQ]
      _ ≤ (Matrix.fromBlocks ((G.induce Qᶜ).adjMatrix ℝ) Mᵀ M
            (Matrix.allOnes ↥Q ↥Q ℝ)).traceNorm :=
            traceNorm_add_traceNorm_le_fromBlocks _ _ _ _
      _ = ((G.withLoops Q).adjMatrix ℝ).traceNorm := by
            rw [← hreind, Matrix.traceNorm_reindex]
  linarith [traceNorm_adjMatrix_withLoops_lt_selfLoopEnergy_add G hσ1 hlt]

end DeletionEnergyBounds

/-! ### 3. Line-Graph Energy Comparison and Edgeless Counterexample -/

section LineGraphEnergy

/-- Decidability of adjacency on the line graph of the edgeless graph `⊥ : SimpleGraph V`. -/
instance instDecidableRelLineGraphBotAdj (V : Type*) :
    DecidableRel (⊥ : SimpleGraph V).lineGraph.Adj :=
  fun ⟨_, ha⟩ _ ↦ False.elim (by simp at ha)

/-- Canonical looped-graph isomorphism identifying `selfLoopLineGraph (⊥ : SimpleGraph V) S` with
`((⊥ : SimpleGraph ↥S).withLoops Set.univ)`. -/
private def selfLoopLineGraphBotIso {V : Type*} (S : Set V) :
    (selfLoopLineGraph (⊥ : SimpleGraph V) S).Iso
      ((⊥ : SimpleGraph ↥S).withLoops Set.univ) where
  toFun
    | .inl ⟨_, ha⟩ => False.elim (by simp at ha)
    | .inr v => v
  invFun := Sum.inr
  left_inv := by rintro (⟨_, ha⟩ | v); exacts [False.elim (by simp at ha), rfl]
  right_inv _ := rfl
  map_rel_iff' := by
    rintro (⟨_, ha₁⟩ | v₁) (⟨_, ha₂⟩ | v₂)
    · exact False.elim (by simp at ha₁)
    · exact False.elim (by simp at ha₁)
    · exact False.elim (by simp at ha₂)
    · simp [SimpleGraph.withLoops_adj]

/-- For the edgeless graph `⊥ : SimpleGraph V` and any finite loop subset `S`, the Gutman self-loop
energy of `selfLoopLineGraph ⊥ S` vanishes. -/
@[simp]
theorem energy_selfLoopLineGraph_bot {V : Type*} [DecidableEq V] (S : Set V) [Fintype ↥S] :
    (selfLoopLineGraph (⊥ : SimpleGraph V) S).energy = 0 := by
  rw [(selfLoopLineGraphBotIso S).energy_eq, ← SimpleGraph.selfLoopEnergy_def,
    SimpleGraph.selfLoopEnergy_univ, SimpleGraph.energy_bot]

/-- Canonical looped-graph isomorphism identifying `selfLoopLineGraph G ∅` with
`G.lineGraph.toLoopedGraph`. -/
private def selfLoopLineGraphEmptyIso {V : Type*} (G : SimpleGraph V) :
    (selfLoopLineGraph G ∅).Iso G.lineGraph.toLoopedGraph where
  toFun
    | .inl e => e
    | .inr v => False.elim v.2
  invFun := Sum.inl
  left_inv := by rintro (e | v); exacts [rfl, False.elim v.2]
  right_inv _ := rfl
  map_rel_iff' := by
    rintro (e₁ | v₁) (e₂ | v₂)
    · simp
    · exact False.elim v₂.2
    · exact False.elim v₁.2
    · exact False.elim v₁.2

/-- When no self-loops are attached (`S = ∅`), the energy of `selfLoopLineGraph G ∅` coincides with
`G.lineGraph.energy`. -/
@[simp]
theorem energy_selfLoopLineGraph_empty {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel G.lineGraph.Adj] :
    (selfLoopLineGraph G ∅).energy = G.lineGraph.energy := by
  rw [(selfLoopLineGraphEmptyIso G).energy_eq, G.lineGraph.energy_toLoopedGraph]

/-- Any finite simple graph with at least one edge (`G ≠ ⊥`) has at least two vertices. -/
theorem two_le_card_of_ne_bot {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G ≠ ⊥) :
    2 ≤ Fintype.card V := by
  classical
  have hne : G.edgeFinset.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (mt G.edgeFinset_eq_empty.mp hG)
  obtain ⟨e, he⟩ := hne
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : G.Adj u v := G.mem_edgeFinset.mp he
    have huv : u ≠ v := G.ne_of_adj hadj
    exact Fintype.one_lt_card_iff.mpr ⟨u, v, huv⟩

/-- **Line-graph strict energy inequality** (with nonempty edge finset hypothesis): if `G` has at
least one edge (`G.edgeFinset.Nonempty`) and `S ⊆ V` is nonempty, then
`G.lineGraph.energy < (selfLoopLineGraph G S).energy`. -/
theorem energy_lineGraph_lt_energy_selfLoopLineGraph_of_edgeFinset_nonempty {V : Type*}
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel G.lineGraph.Adj] {S : Set V} [Fintype ↥S] (hS : S.Nonempty)
    (he : G.edgeFinset.Nonempty) :
    G.lineGraph.energy < (selfLoopLineGraph G S).energy := by
  classical
  let H : SimpleGraph (↥G.edgeSet ⊕ ↥S) := (selfLoopLineGraph G S).toSimpleGraph
  let T : Set (↥G.edgeSet ⊕ ↥S) := Set.range (Sum.inr : ↥S → ↥G.edgeSet ⊕ ↥S)
  have hm_pos : 1 ≤ Fintype.card ↥G.edgeSet := by
    rw [G.card_edgeSet]
    exact Finset.card_pos.mpr he
  have hσ_pos : 1 ≤ Fintype.card ↥S := Fintype.card_pos_iff.mpr hS.to_subtype
  have hcard_sum : Fintype.card (↥G.edgeSet ⊕ ↥S) = Fintype.card ↥G.edgeSet + Fintype.card ↥S :=
    Fintype.card_sum
  have hn_H : 2 ≤ Fintype.card (↥G.edgeSet ⊕ ↥S) := by omega
  have hT_ncard : T.ncard = Fintype.card ↥S := by
    have hloop : (selfLoopLineGraph G S).loopSet = T := loopSet_selfLoopLineGraph G S
    rw [← hloop, ncard_loopSet_selfLoopLineGraph, ← Nat.card_coe_set_eq,
      Nat.card_eq_fintype_card]
  have hT1 : 1 ≤ T.ncard := by omega
  have hT2 : T.ncard ≤ Fintype.card (↥G.edgeSet ⊕ ↥S) - 1 := by omega
  have hInd : H.IsIndepSet T := isIndepSet_loopSet_selfLoopLineGraph G S
  have hlt := energy_induce_compl_lt_selfLoopEnergy_of_isIndepSet H hn_H hInd hT1 hT2
  have h_ind_eq : (H.induce Tᶜ).energy = G.lineGraph.energy :=
    (induceComplLoopSetSelfLoopLineGraphIso G S).energy_eq
  have h_loop_eq : H.selfLoopEnergy T = (selfLoopLineGraph G S).energy := by
    have hT_eq : T = (selfLoopLineGraph G S).loopSet := (loopSet_selfLoopLineGraph G S).symm
    rw [SimpleGraph.selfLoopEnergy_def, hT_eq]
    dsimp only [H]
    rw [LoopedGraph.toSimpleGraph_withLoops_loopSet]
  rwa [h_ind_eq, h_loop_eq] at hlt

/-- **Line-graph strict energy inequality** (repaired statement): for any finite simple graph
`G ≠ ⊥` and any nonempty vertex subset `S ⊆ V`, the energy of `G.lineGraph` is strictly less than
the Gutman self-loop energy of `selfLoopLineGraph G S`. -/
theorem energy_lineGraph_lt_energy_selfLoopLineGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel G.lineGraph.Adj] {S : Set V}
    [Fintype ↥S] (hS : S.Nonempty) (hG : G ≠ ⊥) :
    G.lineGraph.energy < (selfLoopLineGraph G S).energy :=
  energy_lineGraph_lt_energy_selfLoopLineGraph_of_edgeFinset_nonempty G hS
    (Finset.nonempty_iff_ne_empty.mpr (mt G.edgeFinset_eq_empty.mp hG))

/-- Formulation of `energy_lineGraph_lt_energy_selfLoopLineGraph` on
`loopedLineGraph (G.withLoops S)` via `selfLoopLineGraphIso`. -/
theorem energy_lineGraph_lt_energy_loopedLineGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel G.lineGraph.Adj] {S : Set V}
    [Fintype ↥(G.withLoops S).toSimpleGraph.edgeSet]
    [Fintype ↥(G.withLoops S).loopSet] (hS : S.Nonempty) (hG : G ≠ ⊥) :
    G.lineGraph.energy < (loopedLineGraph (G.withLoops S)).energy := by
  let _ : Fintype ↥S := Fintype.ofFinite ↥S
  rw [← (selfLoopLineGraphIso G S).energy_eq]
  exact energy_lineGraph_lt_energy_selfLoopLineGraph G hS hG

/-- **Sharp characterization of the line-graph strict energy inequality**: for a finite simple
graph `G` and a nonempty loop set `S ⊆ V`, `G.lineGraph.energy < (selfLoopLineGraph G S).energy`
holds if and only if `G ≠ ⊥`. -/
theorem energy_lineGraph_lt_energy_selfLoopLineGraph_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel G.lineGraph.Adj] {S : Set V}
    [Fintype ↥S] (hS : S.Nonempty) :
    G.lineGraph.energy < (selfLoopLineGraph G S).energy ↔ G ≠ ⊥ := by
  refine ⟨fun hlt hbot ↦ ?_, energy_lineGraph_lt_energy_selfLoopLineGraph G hS⟩
  have h0 : G.lineGraph.energy = 0 := by
    rw [SimpleGraph.energy_eq_zero_iff_eq_bot, hbot, SimpleGraph.lineGraph_bot]
  rw [h0] at hlt
  subst hbot
  have hlt' : 0 < @LoopedGraph.energy _ (@instFintypeSum _ _ SimpleGraph.fintypeEdgeSetBot _) _
      (selfLoopLineGraph (⊥ : SimpleGraph V) S) := by
    convert hlt
  rw [energy_selfLoopLineGraph_bot] at hlt'
  exact lt_irrefl 0 hlt'

/-- Full joint characterization without assuming `S.Nonempty`:
`G.lineGraph.energy < (selfLoopLineGraph G S).energy` holds if and only if `S.Nonempty ∧ G ≠ ⊥`. -/
theorem energy_lineGraph_lt_energy_selfLoopLineGraph_iff_nonempty_and_ne_bot {V : Type*}
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel G.lineGraph.Adj] {S : Set V} [Fintype ↥S] :
    G.lineGraph.energy < (selfLoopLineGraph G S).energy ↔ S.Nonempty ∧ G ≠ ⊥ := by
  by_cases hS : S.Nonempty
  · simp [hS, energy_lineGraph_lt_energy_selfLoopLineGraph_iff G hS]
  · have hempty : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hS
    subst hempty
    rw [(selfLoopLineGraphEmptyIso G).energy_eq, G.lineGraph.energy_toLoopedGraph]
    simp

/-- **Counterexample to the unguarded edgeless case**: for the edgeless graph
`G := (⊥ : SimpleGraph (Fin 3))` of order `3 ≥ 2` and the nonempty loop subset
`S := ({0, 1} : Set (Fin 3))` of size `2`, `selfLoopLineGraph G S` has `2 ≥ 2` vertices while both
`G.lineGraph.energy` and `(selfLoopLineGraph G S).energy` equal `0`, falsifying
`G.lineGraph.energy < (selfLoopLineGraph G S).energy`. -/
theorem counterexample_cor2_5_edgeless :
    let G : SimpleGraph (Fin 3) := ⊥
    let S : Set (Fin 3) := {0, 1}
    2 ≤ Fintype.card (Fin 3) ∧
      S.Nonempty ∧
      2 ≤ Fintype.card (↥G.edgeSet ⊕ ↥S) ∧
      G.lineGraph.energy = 0 ∧
      (selfLoopLineGraph G S).energy = 0 ∧
      ¬ (G.lineGraph.energy < (selfLoopLineGraph G S).energy) := by
  dsimp only
  have hG0 : (⊥ : SimpleGraph (Fin 3)).lineGraph.energy = 0 := by
    rw [SimpleGraph.energy_eq_zero_iff_eq_bot, SimpleGraph.lineGraph_bot]
  have hGS0 : (selfLoopLineGraph (⊥ : SimpleGraph (Fin 3)) ({0, 1} : Set (Fin 3))).energy = 0 :=
    energy_selfLoopLineGraph_bot _
  have hcardS : Fintype.card ↥({0, 1} : Set (Fin 3)) = 2 := by decide
  have hcard_sum :
      2 ≤ Fintype.card (↥(⊥ : SimpleGraph (Fin 3)).edgeSet ⊕ ↥({0, 1} : Set (Fin 3))) := by
    rw [Fintype.card_sum, hcardS]
    omega
  refine ⟨by decide, ⟨0, by simp⟩, hcard_sum, hG0, hGS0, ?_⟩
  rw [hG0, hGS0]
  exact lt_irrefl 0

end LineGraphEnergy

/-! ### 4. Incidence Matrix Factorizations and Lower Eigenvalue Bound `-2` -/

section IncidenceAndEigenvalueBound

private lemma eq_of_mem_of_mem_edge {V : Type*} {G : SimpleGraph V} {e₁ e₂ : ↥G.edgeSet}
    (hne : e₁ ≠ e₂) {v w : V} (hv₁ : v ∈ (e₁ : Sym2 V)) (hv₂ : v ∈ (e₂ : Sym2 V))
    (hw₁ : w ∈ (e₁ : Sym2 V)) (hw₂ : w ∈ (e₂ : Sym2 V)) : v = w := by
  by_contra hvw
  have hpair : ∀ e : Sym2 V, v ∈ e → w ∈ e → s(v, w) = e := by
    intro e hve hwe
    induction e using Sym2.ind with
    | _ a b =>
      rcases Sym2.mem_iff.mp hve with rfl | rfl <;>
        rcases Sym2.mem_iff.mp hwe with rfl | rfl
      · exact absurd rfl hvw
      · rfl
      · exact Sym2.eq_swap
      · exact absurd rfl hvw
  have heq : (e₁ : Sym2 V) = (e₂ : Sym2 V) :=
    (hpair e₁.1 hv₁ hw₁).symm.trans (hpair e₂.1 hv₂ hw₂)
  exact hne (Subtype.ext heq)

/-- **Vertex-edge incidence factorization of the signless Laplacian**:
`edgeIncMatrix G R * (edgeIncMatrix G R)ᵀ = G.signlessLapMatrix R`. -/
theorem edgeIncMatrix_mul_transpose {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Type*) [Semiring R] :
    edgeIncMatrix G R * (edgeIncMatrix G R)ᵀ = G.signlessLapMatrix R := by
  have hprod : edgeIncMatrix G R * (edgeIncMatrix G R)ᵀ = G.incMatrix R * (G.incMatrix R)ᵀ := by
    ext u v
    rw [edgeIncMatrix_eq_submatrix_incMatrix, Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.submatrix_apply, Matrix.transpose_apply, id_eq]
    have hsub :
        ∑ x : ↥G.edgeSet, G.incMatrix R u x.1 * G.incMatrix R v x.1 =
          ∑ e ∈ G.edgeFinset, G.incMatrix R u e * G.incMatrix R v e := by
      refine Finset.sum_bij (fun x _ ↦ x.1) (fun x _ ↦ G.mem_edgeFinset.mpr x.2)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun e he ↦ ⟨⟨e, G.mem_edgeFinset.mp he⟩, Finset.mem_univ _, rfl⟩) fun _ _ ↦ rfl
    rw [hsub]
    refine Finset.sum_subset (Finset.subset_univ G.edgeFinset) fun e _ he ↦ ?_
    have hnot : e ∉ G.edgeSet := mt G.mem_edgeFinset.mpr he
    rw [G.incMatrix_of_notMem_incidenceSet (fun h ↦ hnot h.1), zero_mul]
  rw [hprod, G.incMatrix_mul_transpose]
  ext u v
  by_cases huv : u = v
  · subst huv
    simp
  · simp [huv]

/-- **Self-loop incidence factorization of the self-loop signless Laplacian**:
`selfLoopIncMatrix G S R * (selfLoopIncMatrix G S R)ᵀ = selfLoopSignlessLapMatrix G S R`. -/
theorem selfLoopIncMatrix_mul_transpose {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) [Fintype ↥S] (R : Type*) [Semiring R] :
    selfLoopIncMatrix G S R * (selfLoopIncMatrix G S R)ᵀ = selfLoopSignlessLapMatrix G S R := by
  rw [selfLoopIncMatrix_def, Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows,
    edgeIncMatrix_mul_transpose, loopIncMatrix_mul_transpose, selfLoopSignlessLapMatrix_def]

/-- **Edge-edge Gram identity for the incidence matrix**:
`(edgeIncMatrix G R)ᵀ * edgeIncMatrix G R = G.lineGraph.adjMatrix R + 2 • 1`. -/
theorem transpose_edgeIncMatrix_mul_self {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.lineGraph.Adj] (R : Type*) [Semiring R] :
    (edgeIncMatrix G R)ᵀ * edgeIncMatrix G R =
      G.lineGraph.adjMatrix R + 2 • (1 : Matrix ↥G.edgeSet ↥G.edgeSet R) := by
  ext e₁ e₂
  rw [Matrix.mul_apply]
  by_cases he : e₁ = e₂
  · subst he
    rcases e₁ with ⟨e, he_mem⟩
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := G.ne_of_adj he_mem
      have hterm : ∀ v : V,
          (edgeIncMatrix G R)ᵀ ⟨s(a, b), he_mem⟩ v * edgeIncMatrix G R v ⟨s(a, b), he_mem⟩ =
            if v = a ∨ v = b then (1 : R) else 0 := by
        intro v
        rw [Matrix.transpose_apply]
        split_ifs with hor
        · have hv : v ∈ (s(a, b) : Sym2 V) := Sym2.mem_iff.mpr hor
          rw [edgeIncMatrix_apply_of_mem hv, mul_one]
        · have hv : v ∉ (s(a, b) : Sym2 V) := fun h ↦ hor (Sym2.mem_iff.mp h)
          rw [edgeIncMatrix_apply_of_notMem hv, zero_mul]
      simp_rw [hterm]
      have hpair_sum :
          (∑ v : V, if v = a ∨ v = b then (1 : R) else 0) = (1 : R) + 1 := by
        have hfilt :
            (Finset.univ.filter fun v : V ↦ v = a ∨ v = b) = ({a, b} : Finset V) := by
          ext v; simp
        rw [Finset.sum_boole, hfilt, Finset.card_pair hab, Nat.cast_two, ← one_add_one_eq_two]
      rw [hpair_sum]
      simp [two_smul]
  · rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne he, smul_zero, add_zero]
    by_cases hadj : G.lineGraph.Adj e₁ e₂
    · obtain ⟨-, v₀, hv₀₁, hv₀₂⟩ := G.lineGraph_adj_iff_exists.mp hadj
      rw [Finset.sum_eq_single v₀]
      · rw [Matrix.transpose_apply, edgeIncMatrix_apply_of_mem hv₀₁,
          edgeIncMatrix_apply_of_mem hv₀₂, mul_one, SimpleGraph.adjMatrix_apply,
          ite_eq_left_iff.mpr fun h ↦ absurd hadj h]
      · intro v _ hv_ne
        rw [Matrix.transpose_apply]
        by_cases hv₁ : v ∈ (e₁ : Sym2 V)
        · have hv₂ : v ∉ (e₂ : Sym2 V) :=
            fun hv₂ ↦ hv_ne (eq_of_mem_of_mem_edge he hv₁ hv₂ hv₀₁ hv₀₂)
          rw [edgeIncMatrix_apply_of_notMem hv₂, mul_zero]
        · rw [edgeIncMatrix_apply_of_notMem hv₁, zero_mul]
      · intro hmem
        exact absurd (Finset.mem_univ v₀) hmem
    · rw [Finset.sum_eq_zero]
      · simp [SimpleGraph.adjMatrix_apply, hadj]
      · intro v _
        rw [Matrix.transpose_apply]
        by_cases hv₁ : v ∈ (e₁ : Sym2 V)
        · have hv₂ : v ∉ (e₂ : Sym2 V) :=
            fun hv₂ ↦ hadj (G.lineGraph_adj_iff_exists.mpr ⟨he, v, hv₁, hv₂⟩)
          rw [edgeIncMatrix_apply_of_notMem hv₂, mul_zero]
        · rw [edgeIncMatrix_apply_of_notMem hv₁, zero_mul]

/-- **Self-loop incidence Gram identity**:
`(selfLoopIncMatrix G S R)ᵀ * selfLoopIncMatrix G S R = (selfLoopLineGraph G S).adjMatrix R +
2 • Matrix.fromBlocks 1 0 0 0`. -/
theorem transpose_selfLoopIncMatrix_mul_self {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Set V) (R : Type*) [Semiring R] :
    (selfLoopIncMatrix G S R)ᵀ * selfLoopIncMatrix G S R =
      (selfLoopLineGraph G S).adjMatrix R +
        2 • Matrix.fromBlocks (1 : Matrix ↥G.edgeSet ↥G.edgeSet R) 0 0 (0 : Matrix ↥S ↥S R) := by
  classical
  have hBN : (edgeIncMatrix G R)ᵀ * loopIncMatrix S R = (loopEdgeAdjMatrix G S R)ᵀ := by
    ext e u
    rw [Matrix.mul_apply, Finset.sum_eq_single u.1]
    · rw [Matrix.transpose_apply, loopIncMatrix_apply_of_eq S R (u := u) rfl, mul_one,
        Matrix.transpose_apply]
      by_cases h : u.1 ∈ (e : Sym2 V) <;> simp [h]
    · intro v _ hvu
      rw [loopIncMatrix_apply_of_ne S R hvu, mul_zero]
    · intro hu
      exact absurd (Finset.mem_univ u.1) hu
  rw [selfLoopIncMatrix_def, Matrix.transpose_fromCols, Matrix.fromRows_mul_fromCols,
    transpose_edgeIncMatrix_mul_self, hBN, transpose_loopIncMatrix_mul_edgeIncMatrix,
    transpose_loopIncMatrix_mul_self, adjMatrix_selfLoopLineGraph, Matrix.fromBlocks_smul,
    Matrix.fromBlocks_add]
  simp

/-- The real self-loop signless Laplacian matrix `selfLoopSignlessLapMatrix G S ℝ` is positive
semidefinite. -/
theorem posSemidef_selfLoopSignlessLapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) :
    (selfLoopSignlessLapMatrix G S ℝ).PosSemidef := by
  classical
  rw [← selfLoopIncMatrix_mul_transpose G S ℝ, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_self_mul_conjTranspose (selfLoopIncMatrix G S ℝ)

/-- The real Gram matrix `(selfLoopIncMatrix G S ℝ)ᵀ * selfLoopIncMatrix G S ℝ` is positive
semidefinite. -/
theorem posSemidef_transpose_selfLoopIncMatrix_mul_self {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Set V) :
    ((selfLoopIncMatrix G S ℝ)ᵀ * selfLoopIncMatrix G S ℝ).PosSemidef := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_conjTranspose_mul_self (selfLoopIncMatrix G S ℝ)

/-- **Eigenvalue lower bound `-2` for self-loop line graphs**: every adjacency eigenvalue of
`selfLoopLineGraph G S` is at least `-2`. -/
theorem neg_two_le_adjEigenvalues_selfLoopLineGraph {V : Type*} [Finite V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype ↥G.edgeSet] (S : Set V) [Fintype ↥S]
    (i : Fin (Fintype.card (↥G.edgeSet ⊕ ↥S))) :
    -2 ≤ (selfLoopLineGraph G S).adjEigenvalues i := by
  let _ : Fintype V := Fintype.ofFinite V
  let W := ↥G.edgeSet ⊕ ↥S
  let hA := (selfLoopLineGraph G S).isHermitian_adjMatrix_real
  let w : W := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card W)) i
  have heig_eq : (selfLoopLineGraph G S).adjEigenvalues i = hA.eigenvalues w := by
    rw [LoopedGraph.adjEigenvalues_def, ← hA.eigenvalues_apply_equivOfCardEq i]
  rw [heig_eq]
  let x : W → ℝ := fun u ↦ (hA.eigenvectorBasis w).ofLp u
  have hx_mul : (selfLoopLineGraph G S).adjMatrix ℝ *ᵥ x = hA.eigenvalues w • x :=
    hA.mulVec_eigenvectorBasis w
  have hx_norm : x ⬝ᵥ x = 1 := by
    have horth := hA.eigenvectorBasis.orthonormal
    have h1 : ‖hA.eigenvectorBasis w‖ ^ 2 = 1 := by
      rw [horth.1 w, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at h1
    simp only [Real.norm_eq_abs, sq_abs] at h1
    simpa only [dotProduct, sq, x] using h1
  let B := selfLoopIncMatrix G S ℝ
  let Jm : Matrix W W ℝ :=
    Matrix.fromBlocks (1 : Matrix ↥G.edgeSet ↥G.edgeSet ℝ) 0 0 (0 : Matrix ↥S ↥S ℝ)
  have hgram_nn : 0 ≤ x ⬝ᵥ ((Bᵀ * B) *ᵥ x) := by
    simpa only [star_trivial] using
      (posSemidef_transpose_selfLoopIncMatrix_mul_self G S).dotProduct_mulVec_nonneg x
  have hgram_eq : Bᵀ * B = (selfLoopLineGraph G S).adjMatrix ℝ + 2 • Jm :=
    transpose_selfLoopIncMatrix_mul_self G S ℝ
  have hJm_le : x ⬝ᵥ (Jm *ᵥ x) ≤ 1 := by
    have hJm_eval : x ⬝ᵥ (Jm *ᵥ x) = ∑ e : ↥G.edgeSet, x (.inl e) * x (.inl e) := by
      rw [dotProduct, Fintype.sum_sum_type]
      have h1 : ∀ e : ↥G.edgeSet, (Jm *ᵥ x) (.inl e) = x (.inl e) := fun e ↦ by
        rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
        simp [Jm, Matrix.one_apply]
      have h2 : ∀ u : ↥S, (Jm *ᵥ x) (.inr u) = 0 := fun u ↦ by
        rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
        simp [Jm]
      simp [h1, h2]
    have hxx_eval : x ⬝ᵥ x =
        ∑ e : ↥G.edgeSet, x (.inl e) * x (.inl e) + ∑ u : ↥S, x (.inr u) * x (.inr u) := by
      rw [dotProduct, Fintype.sum_sum_type]
    have hrest_nn : 0 ≤ ∑ u : ↥S, x (.inr u) * x (.inr u) :=
      Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    linarith
  have hexp :
      x ⬝ᵥ ((Bᵀ * B) *ᵥ x) = hA.eigenvalues w + 2 * (x ⬝ᵥ (Jm *ᵥ x)) := by
    rw [hgram_eq, Matrix.add_mulVec, dotProduct_add, hx_mul, dotProduct_smul, smul_eq_mul, hx_norm,
      mul_one, Matrix.smul_mulVec, dotProduct_smul, nsmul_eq_mul, Nat.cast_ofNat]
  linarith

/-- Root-multiset form of the `-2` eigenvalue lower bound for `selfLoopLineGraph G S`. -/
theorem neg_two_le_mem_roots_charpoly_selfLoopLineGraph {V : Type*} [Finite V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype ↥G.edgeSet] (S : Set V) [Fintype ↥S]
    {μ : ℝ} (hμ : μ ∈ ((selfLoopLineGraph G S).adjMatrix ℝ).charpoly.roots) :
    -2 ≤ μ := by
  rw [(selfLoopLineGraph G S).roots_charpoly_adjMatrix_real, Multiset.mem_map] at hμ
  obtain ⟨i, -, rfl⟩ := hμ
  exact neg_two_le_adjEigenvalues_selfLoopLineGraph G S i

/-- Every adjacency eigenvalue of `loopedLineGraph L` is at least `-2` for any finite looped graph
`L`. -/
theorem neg_two_le_adjEigenvalues_loopedLineGraph {V : Type*} [Finite V] [DecidableEq V]
    (L : LoopedGraph V) [Fintype ↥L.toSimpleGraph.edgeSet] [Fintype ↥L.loopSet]
    (i : Fin (Fintype.card (↥L.toSimpleGraph.edgeSet ⊕ ↥L.loopSet))) :
    -2 ≤ (loopedLineGraph L).adjEigenvalues i := by
  have heq : loopedLineGraph L = selfLoopLineGraph L.toSimpleGraph L.loopSet := by
    ext (e₁ | v₁) (e₂ | v₂) <;> simp
  rw [heq]
  exact neg_two_le_adjEigenvalues_selfLoopLineGraph L.toSimpleGraph L.loopSet i

/-- Root-multiset form of the `-2` eigenvalue lower bound for `loopedLineGraph L`. -/
theorem neg_two_le_mem_roots_charpoly_loopedLineGraph {V : Type*} [Finite V] [DecidableEq V]
    (L : LoopedGraph V) [Fintype ↥L.toSimpleGraph.edgeSet] [Fintype ↥L.loopSet]
    {μ : ℝ} (hμ : μ ∈ ((loopedLineGraph L).adjMatrix ℝ).charpoly.roots) :
    -2 ≤ μ := by
  rw [(loopedLineGraph L).roots_charpoly_adjMatrix_real, Multiset.mem_map] at hμ
  obtain ⟨i, -, rfl⟩ := hμ
  exact neg_two_le_adjEigenvalues_loopedLineGraph L i

end IncidenceAndEigenvalueBound

/-! ### 5. Schur Determinant Identity and Characteristic Polynomial of `L(G_{Set.univ})` -/

section CharacteristicLineGraph

/-- **Schur-complement block determinant identity**: if `M` is a nonsingular square matrix over a
commutative ring `R` (`IsUnit M.det`), then
`(Matrix.fromBlocks M N P Q).det = M.det * (Q - P * M⁻¹ * N).det`. -/
theorem det_fromBlocks_eq_mul_schur {m n R : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [CommRing R] (M : Matrix m m R) (N : Matrix m n R)
    (P : Matrix n m R) (Q : Matrix n n R) (hM : IsUnit M.det) :
    (Matrix.fromBlocks M N P Q).det = M.det * (Q - P * M⁻¹ * N).det := by
  cases (M.isUnit_iff_isUnit_det.mpr hM).nonempty_invertible
  rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv]

/-- Canonical vertex equivalence `(↥G.edgeSet ⊕ ↥(Set.univ : Set V)) ≃ (V ⊕ ↥G.edgeSet)` placing
the `n` universal loop vertices before the `m` edges of `G`. -/
def selfLoopLineGraphUnivEquiv (V : Type*) (G : SimpleGraph V) :
    (↥G.edgeSet ⊕ ↥(Set.univ : Set V)) ≃ (V ⊕ ↥G.edgeSet) :=
  (Equiv.sumComm ↥G.edgeSet ↥(Set.univ : Set V)).trans
    (Equiv.sumCongr (Equiv.Set.univ V) (Equiv.refl ↥G.edgeSet))

theorem selfLoopLineGraphUnivEquiv_def (V : Type*) (G : SimpleGraph V) :
    selfLoopLineGraphUnivEquiv V G =
      (Equiv.sumComm ↥G.edgeSet ↥(Set.univ : Set V)).trans
        (Equiv.sumCongr (Equiv.Set.univ V) (Equiv.refl ↥G.edgeSet)) := rfl

/-- Reindexing `(selfLoopLineGraph G Set.univ).adjMatrix R` along `selfLoopLineGraphUnivEquiv V G`
yields the block matrix `[[I_n, B(G)], [B(G)ᵀ, A(L(G))]]`. -/
theorem reindex_adjMatrix_selfLoopLineGraph_univ {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.lineGraph.Adj] (R : Type*) [Zero R] [One R] :
    Matrix.reindex (selfLoopLineGraphUnivEquiv V G) (selfLoopLineGraphUnivEquiv V G)
        ((selfLoopLineGraph G Set.univ).adjMatrix R) =
      Matrix.fromBlocks (1 : Matrix V V R) (edgeIncMatrix G R)
        (edgeIncMatrix G R)ᵀ (G.lineGraph.adjMatrix R) := by
  ext (v₁ | e₁) (v₂ | e₂)
  · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, selfLoopLineGraphUnivEquiv_def,
      Equiv.symm_trans_apply, Equiv.sumCongr_symm, Equiv.refl_symm, Equiv.sumCongr_apply,
      Equiv.sumComm_symm, Equiv.sumComm_apply, Sum.map_inl, Sum.swap_inl,
      Matrix.fromBlocks_apply₁₁]
    by_cases hv : v₁ = v₂
    · subst hv; simp
    · have hnot : ¬ (selfLoopLineGraph G Set.univ).Adj
          (.inr ((Equiv.Set.univ V).symm v₁)) (.inr ((Equiv.Set.univ V).symm v₂)) := by
        simp [Subtype.ext_iff, hv]
      rw [LoopedGraph.adjMatrix_apply_of_not_adj hnot, Matrix.one_apply_ne hv]
  · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, selfLoopLineGraphUnivEquiv_def,
      Equiv.symm_trans_apply, Equiv.sumCongr_symm, Equiv.refl_symm, Equiv.sumCongr_apply,
      Equiv.sumComm_symm, Equiv.sumComm_apply, Sum.map_inl, Sum.map_inr, Equiv.refl_apply,
      Matrix.fromBlocks_apply₁₂]
    by_cases h : v₁ ∈ (e₂ : Sym2 V) <;> simp [h]
  · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, selfLoopLineGraphUnivEquiv_def,
      Equiv.symm_trans_apply, Equiv.sumCongr_symm, Equiv.refl_symm, Equiv.sumCongr_apply,
      Equiv.sumComm_symm, Equiv.sumComm_apply, Sum.map_inl, Sum.map_inr, Equiv.refl_apply,
      Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply]
    by_cases h : v₂ ∈ (e₁ : Sym2 V) <;> simp [h]
  · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, selfLoopLineGraphUnivEquiv_def,
      Equiv.symm_trans_apply, Equiv.sumCongr_symm, Equiv.refl_symm, Equiv.sumCongr_apply,
      Equiv.sumComm_symm, Equiv.sumComm_apply, Sum.map_inr, Equiv.refl_apply,
      Matrix.fromBlocks_apply₂₂]
    by_cases h : G.lineGraph.Adj e₁ e₂ <;> simp [h]

/-- Key Schur-complement evaluation at any real `lam ≠ 1`:
`(lam - 1) ^ m * P_{L(\widehat{G})}(lam) =
(lam - 1) ^ n * det((lam^2 - lam - 2) I_m - lam A(L(G)))`. -/
private lemma mul_eval_charpoly_selfLoopLineGraph_univ_of_ne_one {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel G.lineGraph.Adj]
    {lam : ℝ} (hlam1 : lam ≠ 1) :
    (lam - 1) ^ G.edgeFinset.card *
        ((selfLoopLineGraph G Set.univ).adjMatrix ℝ).charpoly.eval lam =
      (lam - 1) ^ Fintype.card V *
        ((lam ^ 2 - lam - 2) • (1 : Matrix ↥G.edgeSet ↥G.edgeSet ℝ) -
          lam • G.lineGraph.adjMatrix ℝ).det := by
  have hsub_ne : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam1
  let B := edgeIncMatrix G ℝ
  let AL := G.lineGraph.adjMatrix ℝ
  have hcp :
      ((selfLoopLineGraph G Set.univ).adjMatrix ℝ).charpoly =
        (Matrix.fromBlocks (1 : Matrix V V ℝ) B Bᵀ AL).charpoly := by
    rw [← reindex_adjMatrix_selfLoopLineGraph_univ G ℝ, Matrix.charpoly_reindex]
  have hshift :
      Matrix.scalar (V ⊕ ↥G.edgeSet) lam - Matrix.fromBlocks (1 : Matrix V V ℝ) B Bᵀ AL =
        Matrix.fromBlocks ((lam - 1) • (1 : Matrix V V ℝ)) (-B) (-Bᵀ)
          (lam • (1 : Matrix ↥G.edgeSet ↥G.edgeSet ℝ) - AL) := by
    ext (v₁ | e₁) (v₂ | e₂)
    · by_cases hv : v₁ = v₂
      · subst hv; simp [sub_smul]
      · simp [Matrix.diagonal_apply_ne _ (Sum.inl_injective.ne hv), Matrix.one_apply_ne hv]
    · simp
    · simp
    · by_cases he : e₁ = e₂
      · subst he; simp
      · simp [Matrix.diagonal_apply_ne _ (Sum.inr_injective.ne he), Matrix.one_apply_ne he]
  have hdet_M : (((lam - 1) • (1 : Matrix V V ℝ)).det) = (lam - 1) ^ Fintype.card V := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one]
  have hunit_M : IsUnit (((lam - 1) • (1 : Matrix V V ℝ)).det) := by
    rw [hdet_M]
    exact IsUnit.mk0 _ (pow_ne_zero _ hsub_ne)
  have hinv_M : ((lam - 1) • (1 : Matrix V V ℝ))⁻¹ = (lam - 1)⁻¹ • (1 : Matrix V V ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hsub_ne, one_smul, Matrix.mul_one]
  have heval :
      ((selfLoopLineGraph G Set.univ).adjMatrix ℝ).charpoly.eval lam =
        (lam - 1) ^ Fintype.card V *
          (lam • (1 : Matrix ↥G.edgeSet ↥G.edgeSet ℝ) - AL -
            (lam - 1)⁻¹ • (AL + 2 • (1 : Matrix ↥G.edgeSet ↥G.edgeSet ℝ))).det := by
    rw [hcp, Matrix.eval_charpoly, hshift,
      det_fromBlocks_eq_mul_schur _ _ _ _ hunit_M, hdet_M, hinv_M]
    congr 2
    rw [Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, transpose_edgeIncMatrix_mul_self G ℝ]
  have hmat_clear :
      (lam - 1) •
        (lam • (1 : Matrix ↥G.edgeSet ↥G.edgeSet ℝ) - AL -
          (lam - 1)⁻¹ • (AL + 2 • (1 : Matrix ↥G.edgeSet ↥G.edgeSet ℝ))) =
        (lam ^ 2 - lam - 2) • (1 : Matrix ↥G.edgeSet ↥G.edgeSet ℝ) - lam • AL := by
    rw [smul_sub, smul_sub, smul_smul, smul_smul, mul_inv_cancel₀ hsub_ne, one_smul]
    ext e₁ e₂
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, two_smul]
    ring
  have hdet_clear :
      (lam - 1) ^ G.edgeFinset.card *
        (lam • (1 : Matrix ↥G.edgeSet ↥G.edgeSet ℝ) - AL -
          (lam - 1)⁻¹ • (AL + 2 • (1 : Matrix ↥G.edgeSet ↥G.edgeSet ℝ))).det =
        ((lam ^ 2 - lam - 2) • (1 : Matrix ↥G.edgeSet ↥G.edgeSet ℝ) - lam • AL).det := by
    rw [← hmat_clear, Matrix.det_smul, G.card_edgeSet]
  rw [heval, ← mul_assoc, mul_comm ((lam - 1) ^ G.edgeFinset.card), mul_assoc, hdet_clear]

/-- **Polynomial characteristic identity for `L(G_{Set.univ})`**: for any finite simple graph `G`
of order `n = Fintype.card V` and size `m = G.edgeFinset.card`,
`(X - 1)^m P_{L(\widehat{G})}(X) = (X - 1)^n \det((X^2 - X - 2) I_m - X A(L(G)))` in `ℝ[X]`. -/
theorem mul_charpoly_selfLoopLineGraph_univ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel G.lineGraph.Adj] :
    ((Polynomial.X : ℝ[X]) - 1) ^ G.edgeFinset.card *
        ((selfLoopLineGraph G Set.univ).adjMatrix ℝ).charpoly =
      ((Polynomial.X : ℝ[X]) - 1) ^ Fintype.card V *
        (((Polynomial.X : ℝ[X]) ^ 2 - Polynomial.X - 2) •
          (1 : Matrix ↥G.edgeSet ↥G.edgeSet ℝ[X]) -
          (Polynomial.X : ℝ[X]) • (G.lineGraph.adjMatrix ℝ).map Polynomial.C).det := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ (k : ℝ) + 2)
    (fun a b hab ↦ Nat.cast_injective (R := ℝ) (by dsimp only at hab; linarith)) fun k ↦ ?_
  set lam : ℝ := (k : ℝ) + 2
  have hlam1 : lam ≠ 1 := by
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  simp only [Set.mem_ofPred_eq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_one]
  rw [mul_eval_charpoly_selfLoopLineGraph_univ_of_ne_one G hlam1]
  congr 1
  rw [← Polynomial.coe_evalRingHom lam, RingHom.map_det]
  congr 1
  ext e₁ e₂
  by_cases he : e₁ = e₂
  · subst he
    simp [Polynomial.coe_evalRingHom]
  · by_cases hadj : G.lineGraph.Adj e₁ e₂ <;>
      simp [Polynomial.coe_evalRingHom, Matrix.one_apply_ne he, hadj]

/-- Polynomial characteristic identity for `loopedLineGraph (G.withLoops Set.univ)` in `ℝ[X]`. -/
theorem mul_charpoly_loopedLineGraph_univ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel G.lineGraph.Adj]
    [Fintype ↥(G.withLoops Set.univ).toSimpleGraph.edgeSet]
    [Fintype ↥(G.withLoops Set.univ).loopSet] :
    ((Polynomial.X : ℝ[X]) - 1) ^ G.edgeFinset.card *
        ((loopedLineGraph (G.withLoops Set.univ)).adjMatrix ℝ).charpoly =
      ((Polynomial.X : ℝ[X]) - 1) ^ Fintype.card V *
        (((Polynomial.X : ℝ[X]) ^ 2 - Polynomial.X - 2) •
          (1 : Matrix ↥G.edgeSet ↥G.edgeSet ℝ[X]) -
          (Polynomial.X : ℝ[X]) • (G.lineGraph.adjMatrix ℝ).map Polynomial.C).det := by
  rw [← (selfLoopLineGraphIso G Set.univ).charpoly_adjMatrix_eq ℝ]
  exact mul_charpoly_selfLoopLineGraph_univ G

/-- **Rational evaluation formula for the characteristic polynomial of `L(G_{Set.univ})`**: for
every finite simple graph `G` of order `n = Fintype.card V` and size `m = G.edgeFinset.card` and
every real `lam` with `lam ≠ 0` and `lam ≠ 1`,
`P_{L(\widehat{G})}(lam) = (lam - 1)^{n - m} lam^m P_{L(G)}((lam^2 - lam - 2) / lam)`. -/
theorem eval_charpoly_selfLoopLineGraph_univ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel G.lineGraph.Adj]
    {lam : ℝ} (hlam0 : lam ≠ 0) (hlam1 : lam ≠ 1) :
    ((selfLoopLineGraph G Set.univ).adjMatrix ℝ).charpoly.eval lam =
      (lam - 1) ^ ((Fintype.card V : ℤ) - (G.edgeFinset.card : ℤ)) *
        lam ^ G.edgeFinset.card *
        (G.lineGraph.adjMatrix ℝ).charpoly.eval ((lam ^ 2 - lam - 2) / lam) := by
  have hsub_ne : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam1
  have hpow_ne : (lam - 1) ^ G.edgeFinset.card ≠ 0 := pow_ne_zero _ hsub_ne
  have hmul := mul_eval_charpoly_selfLoopLineGraph_univ_of_ne_one G hlam1
  have hscale :
      ((lam ^ 2 - lam - 2) • (1 : Matrix ↥G.edgeSet ↥G.edgeSet ℝ) -
          lam • G.lineGraph.adjMatrix ℝ) =
        lam • (Matrix.scalar ↥G.edgeSet ((lam ^ 2 - lam - 2) / lam) -
          G.lineGraph.adjMatrix ℝ) := by
    ext e₁ e₂
    by_cases he : e₁ = e₂
    · subst he
      simp [mul_div_cancel₀ _ hlam0]
    · simp [Matrix.diagonal_apply_ne _ he, Matrix.one_apply_ne he]
  have hdet_scale :
      ((lam ^ 2 - lam - 2) • (1 : Matrix ↥G.edgeSet ↥G.edgeSet ℝ) -
          lam • G.lineGraph.adjMatrix ℝ).det =
        lam ^ G.edgeFinset.card *
          (G.lineGraph.adjMatrix ℝ).charpoly.eval ((lam ^ 2 - lam - 2) / lam) := by
    rw [hscale, Matrix.det_smul, G.card_edgeSet, Matrix.eval_charpoly]
  have hzpow :
      (lam - 1) ^ G.edgeFinset.card *
          (lam - 1) ^ ((Fintype.card V : ℤ) - (G.edgeFinset.card : ℤ)) =
        (lam - 1) ^ Fintype.card V := by
    rw [← zpow_natCast (lam - 1) G.edgeFinset.card, ← zpow_natCast (lam - 1) (Fintype.card V),
      ← zpow_add₀ hsub_ne, add_sub_cancel]
  apply mul_left_cancel₀ hpow_ne
  calc
    (lam - 1) ^ G.edgeFinset.card *
        ((selfLoopLineGraph G Set.univ).adjMatrix ℝ).charpoly.eval lam
      = (lam - 1) ^ Fintype.card V *
          (lam ^ G.edgeFinset.card *
            (G.lineGraph.adjMatrix ℝ).charpoly.eval ((lam ^ 2 - lam - 2) / lam)) := by
          rw [hmul, hdet_scale]
    _ = ((lam - 1) ^ G.edgeFinset.card *
          (lam - 1) ^ ((Fintype.card V : ℤ) - (G.edgeFinset.card : ℤ))) *
          (lam ^ G.edgeFinset.card *
            (G.lineGraph.adjMatrix ℝ).charpoly.eval ((lam ^ 2 - lam - 2) / lam)) := by
          rw [hzpow]
    _ = (lam - 1) ^ G.edgeFinset.card *
          ((lam - 1) ^ ((Fintype.card V : ℤ) - (G.edgeFinset.card : ℤ)) *
            lam ^ G.edgeFinset.card *
            (G.lineGraph.adjMatrix ℝ).charpoly.eval ((lam ^ 2 - lam - 2) / lam)) := by
          ring

/-- Rational evaluation formula for the characteristic polynomial of
`loopedLineGraph (G.withLoops Set.univ)` at any real `lam ≠ 0`, `lam ≠ 1`. -/
theorem eval_charpoly_loopedLineGraph_univ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel G.lineGraph.Adj]
    [Fintype ↥(G.withLoops Set.univ).toSimpleGraph.edgeSet]
    [Fintype ↥(G.withLoops Set.univ).loopSet]
    {lam : ℝ} (hlam0 : lam ≠ 0) (hlam1 : lam ≠ 1) :
    ((loopedLineGraph (G.withLoops Set.univ)).adjMatrix ℝ).charpoly.eval lam =
      (lam - 1) ^ ((Fintype.card V : ℤ) - (G.edgeFinset.card : ℤ)) *
        lam ^ G.edgeFinset.card *
        (G.lineGraph.adjMatrix ℝ).charpoly.eval ((lam ^ 2 - lam - 2) / lam) := by
  rw [← (selfLoopLineGraphIso G Set.univ).charpoly_adjMatrix_eq ℝ]
  exact eval_charpoly_selfLoopLineGraph_univ G hlam0 hlam1

end CharacteristicLineGraph

/-! ### 6. Concrete Non-Vacuity Witnesses on `pathGraph 4` -/

section NonVacuityWitnesses

/-- Decidability of adjacency on `(SimpleGraph.pathGraph n).lineGraph`. -/
instance instDecidableRelLineGraphPathGraphAdj (n : ℕ) :
    DecidableRel (SimpleGraph.pathGraph n).lineGraph.Adj := fun e₁ e₂ ↦
  decidable_of_iff
    (e₁ ≠ e₂ ∧ ∃ v : Fin n, v ∈ (e₁ : Sym2 (Fin n)) ∧ v ∈ (e₂ : Sym2 (Fin n)))
    SimpleGraph.lineGraph_adj_iff_exists.symm

/-- Non-degenerate intended-domain witness on `SimpleGraph.pathGraph 4` jointly inhabiting the
independent-set deletion bound (`S = {0, 3}`), the clique deletion bound (`Q = {1, 2}`), the
repaired line-graph strict energy inequality, the `-2` eigenvalue lower bound, and the universal
self-loop line-graph characteristic polynomial formula. -/
theorem pathGraph_four_lineGraph_witness :
    let G := SimpleGraph.pathGraph 4
    let S : Set (Fin 4) := {0, 3}
    let Q : Set (Fin 4) := {1, 2}
    (G.induce Sᶜ).energy < G.selfLoopEnergy S ∧
      (G.induce Qᶜ).energy < G.selfLoopEnergy Q ∧
      G.lineGraph.energy < (selfLoopLineGraph G S).energy ∧
      (∀ i, -2 ≤ (selfLoopLineGraph G S).adjEigenvalues i) ∧
      ((selfLoopLineGraph G Set.univ).adjMatrix ℝ).charpoly.eval 2 =
        2 ^ G.edgeFinset.card * (G.lineGraph.adjMatrix ℝ).charpoly.eval 0 := by
  dsimp only
  let G := SimpleGraph.pathGraph 4
  let S : Set (Fin 4) := {0, 3}
  let Q : Set (Fin 4) := {1, 2}
  have hn : 2 ≤ Fintype.card (Fin 4) := by decide
  have hS_indep : G.IsIndepSet S := by
    rintro u (rfl | rfl) v (rfl | rfl) hne hadj
    · exact hne rfl
    · simp [G, SimpleGraph.pathGraph_adj] at hadj
    · simp [G, SimpleGraph.pathGraph_adj] at hadj
    · exact hne rfl
  have hS_ncard : S.ncard = 2 := by
    rw [Set.ncard_pair (by decide)]
  have hQ_clique : G.IsClique Q := by
    rintro u (rfl | rfl) v (rfl | rfl) hne
    · exact absurd rfl hne
    · simp [G, SimpleGraph.pathGraph_adj]
    · simp [G, SimpleGraph.pathGraph_adj]
    · exact absurd rfl hne
  have hQ_ncard : Q.ncard = 2 := by
    rw [Set.ncard_pair (by decide)]
  have hG_ne_bot : G ≠ ⊥ := by
    intro hbot
    have hadj01 : G.Adj 0 1 := by simp [G, SimpleGraph.pathGraph_adj]
    rw [hbot] at hadj01
    exact hadj01
  have hcard_edges : G.edgeFinset.card = 3 := by decide
  refine ⟨?_, ?_, ?_, neg_two_le_adjEigenvalues_selfLoopLineGraph G S, ?_⟩
  · exact energy_induce_compl_lt_selfLoopEnergy_of_isIndepSet G hn hS_indep
      (by rw [hS_ncard]; decide) (by rw [hS_ncard, Fintype.card_fin]; decide)
  · exact energy_induce_compl_lt_selfLoopEnergy_of_isClique G hn hQ_clique
      (by rw [hQ_ncard]; decide) (by rw [hQ_ncard, Fintype.card_fin]; decide)
  · exact energy_lineGraph_lt_energy_selfLoopLineGraph G ⟨0, by simp⟩ hG_ne_bot
  · have heval := eval_charpoly_selfLoopLineGraph_univ G (lam := 2) (by norm_num) (by norm_num)
    rw [Fintype.card_fin, hcard_edges] at heval
    change ((selfLoopLineGraph G Set.univ).adjMatrix ℝ).charpoly.eval 2 =
      2 ^ G.edgeFinset.card * (G.lineGraph.adjMatrix ℝ).charpoly.eval 0
    rw [hcard_edges]
    norm_num at heval ⊢
    exact heval

end NonVacuityWitnesses

end Papers.arxiv_2405_09093
