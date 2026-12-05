module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mandala von Westenholz, Martin Atzmueller,
   Tim Römer, "Simplicial complexes in network intrusion profiling", arXiv:2408.09788,
   https://arxiv.org/abs/2408.09788. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_09788.Adjacency
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

import Mathlib.Tactic.FinCases

/-!
# Simplicial Eigenvector Centrality

Formalizes Section 4.3 (`main.tex:874–1053`) of `arXiv:2408.09788`: the
irreducibility–connectivity equivalence for simple graph adjacency matrices, Perron–Frobenius
uniqueness for connected graphs, $p$-upper connectivity, $p$-adjacency matrices $A_p$,
Perron–Frobenius for $A_p$, $p$-eigenvector centrality and
maximal simplicial eigenvector centrality, the
inverse-eigenvalue neighbor-sum formula and graph agreement for $p = 1$, and Example 4.19.

## Main declarations

- `Papers.arxiv_2408_09788.isIrreducible_adjMatrix_iff_connected`,
  `Papers.arxiv_2408_09788.connected_iff_no_adjMatrix_cut`: irreducibility of `G.adjMatrix ℝ`,
  zero-adjacency cuts, and `G.Connected`.
- `Papers.arxiv_2408_09788.adjSpectralRadius_pos_of_ne_bot`,
  `Papers.arxiv_2408_09788.existsUnique_unit_nonneg_eigenvector_adjSpectralRadius`:
  Perron–Frobenius positivity and uniqueness for connected graphs with at least one edge.
- `Papers.arxiv_2408_09788.IsPUpperConnected`, `Papers.arxiv_2408_09788.pAdjacencyMatrix`,
  `Papers.arxiv_2408_09788.existsUnique_unit_nonneg_eigenvector_pAdjacencyMatrix`:
  $p$-upper connectivity, $p$-adjacency matrix $A_p$, and Perron–Frobenius theorem.
- `Papers.arxiv_2408_09788.eigenvectorCentrality`,
  `Papers.arxiv_2408_09788.maxEigenvectorCentrality`,
  `Papers.arxiv_2408_09788.graphEigenvectorCentrality`,
  `Papers.arxiv_2408_09788.eigenvectorCentrality_eq_inv_mul_sum`,
  `Papers.arxiv_2408_09788.eigenvectorCentrality_cliqueComplex_one`:
  $p$-eigenvector centrality, maximal centrality, neighbor-sum formula, and $p = 1$ agreement.
- `Papers.arxiv_2408_09788.exaEigComplex`, `Papers.arxiv_2408_09788.exaEigMatA1`,
  `Papers.arxiv_2408_09788.exaEigMatA2`,
  `Papers.arxiv_2408_09788.exaEigComplex_eigenvectorCentrality_witness`:
  Example 4.19 complex, matrices, and strict reversal of centrality rankings between $p = 1, 2$.

## Source correspondence

- `\label{lem: irreducible connected}` (`main.tex`, L879–885):
  `isIrreducible_adjMatrix_iff_connected`, `connected_iff_no_adjMatrix_cut`.
- `\label{Perron-Frobenius}` (`main.tex:891–899`): `adjSpectralRadius_pos_of_ne_bot`,
  `adjSpectralRadius_eq_maxEigenvalue_of_connected`,
  `pos_of_unit_nonneg_eigenvector_adjSpectralRadius`,
  `existsUnique_unit_nonneg_eigenvector_adjSpectralRadius`.
- $p$-upper connectivity and $A_p$ (`main.tex:903–925`): `IsPUpperConnected`, `pAdjacencyMatrix`.
- `\label{Cor: Perron-Frobenius}` (`main.tex:927–934`):
  `existsUnique_unit_nonneg_eigenvector_pAdjacencyMatrix`.
- `\label{Def: Eigenvector centrality}` and Remark (`main.tex:936–964`):
  `eigenvectorCentrality`, `maxEigenvectorCentrality`, `mulVec_eigenvectorCentrality`,
  `eigenvectorCentrality_eq_inv_mul_sum`, `graphEigenvectorCentrality`,
  `eigenvectorCentrality_cliqueComplex_one`.
- `\label{Exa: eigenvector centrality}` (`main.tex:969–1053`): `exaEigComplex`,
  `simplicialDim_exaEigComplex`, `exaEigMatA1`, `exaEigMatA2`,
  `pAdjacencyMatrix_exaEigComplex_one`, `pAdjacencyMatrix_exaEigComplex_two`,
  `exaEigComplex_eigenvectorCentrality_five_lt`, `exaEigComplex_eigenvectorCentrality_three_lt`,
  `exaEigComplex_eigenvectorCentrality_witness`.

## Formalization Notes

- In `\label{Exa: eigenvector centrality}` (`main.tex:1026–1052`), the matrix labels $A_1$
  (without the $(1, 6)$ edge) and $A_2$ (with the $(1, 6)$ edge) are swapped relative to
  $(p = 1, p = 2)$ and to the minimum-entry-normalized Perron eigenvectors $(v_1, v_2)$ ($v_1$
  corresponds to `exaEigMatA2` for $p = 1$, and $v_2$ to `exaEigMatA1` for $p = 2$). Since
  every $2$-simplex contains its $1$-faces (`pUpperAdjGraph_le_of_le`), `A_2 ≤ A_1` must hold:
  `pAdjacencyMatrix exaEigComplex 1 = exaEigMatA2` and
  `pAdjacencyMatrix exaEigComplex 2 = exaEigMatA1`. The TikZ drawing (`main.tex:973–1021`)
  draws $\{\sigma_1, \sigma_6\}$ (`(A) to (J)`), draws a spurious edge $\{\sigma_1, \sigma_4\}$
  (`(A) to (G)`), and omits $\{\sigma_1, \sigma_2\}$ (`%\draw (A) to (D);`) and
  $\{\sigma_2, \sigma_4\}$.
-/

public section

namespace Papers.arxiv_2408_09788

open scoped Matrix

section GraphPerronFrobenius

private noncomputable def adjQuiverPathToWalk {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v : V} (p : @Quiver.Path V (G.adjMatrix ℝ).toQuiver u v) :
    G.Walk u v := by
  let _ : Quiver V := (G.adjMatrix ℝ).toQuiver
  induction p with
  | nil => exact .nil
  | @cons b c _ e ih =>
    have hadj : G.Adj b c := by
      by_contra hn
      have hpos : (0 : ℝ) < G.adjMatrix ℝ b c := e.down
      simp only [SimpleGraph.adjMatrix_apply, hn, ↓reduceIte, lt_self_iff_false] at hpos
    exact ih.concat hadj

/-- `\label{lem: irreducible connected}` (`main.tex:879–885`): for a nontrivial vertex type `V`,
the real adjacency matrix `G.adjMatrix ℝ` is irreducible iff `G` is connected. -/
theorem isIrreducible_adjMatrix_iff_connected {V : Type*} [Nontrivial V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (G.adjMatrix ℝ).IsIrreducible ↔ G.Connected := by
  refine ⟨fun h ↦ ⟨fun u v ↦ ?_⟩, fun h ↦ h.isIrreducible_adjMatrix⟩
  let _ : Quiver V := (G.adjMatrix ℝ).toQuiver
  obtain ⟨p, -⟩ := h.connected u v
  exact ⟨adjQuiverPathToWalk G p⟩

/-- Bipartition characterization used in the proof of `\label{lem: irreducible connected}`
(`main.tex:883–885`): `G` is connected iff `V` is nonempty and admits no nonempty disjoint
partition `I, J` with `G.adjMatrix ℝ i j = 0` for all `(i, j) ∈ I × J`. -/
theorem connected_iff_no_adjMatrix_cut {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.Connected ↔ Nonempty V ∧ ¬ ∃ I J : Set V,
      I.Nonempty ∧ J.Nonempty ∧ Disjoint I J ∧ I ∪ J = Set.univ ∧
        ∀ i ∈ I, ∀ j ∈ J, G.adjMatrix ℝ i j = 0 := by
  refine ⟨fun hG ↦ ⟨hG.nonempty, ?_⟩, fun ⟨_, hno⟩ ↦ ⟨fun u v ↦ ?_⟩⟩
  · rintro ⟨I, J, ⟨u, hu⟩, ⟨v, hv⟩, hdis, huniv, hzero⟩
    obtain ⟨w⟩ := hG u v
    have hwalk : ∀ {a b : V}, G.Walk a b → a ∈ I → b ∈ I := fun w ha ↦ by
      induction w with
      | nil => exact ha
      | @cons a c _ hadj _ ih =>
        have hc : c ∈ I ∨ c ∈ J := by rw [← Set.mem_union, huniv]; trivial
        refine ih (hc.resolve_right fun hJ ↦ ?_)
        have hz := hzero a ha c hJ
        simp only [SimpleGraph.adjMatrix_apply, hadj, ↓reduceIte, one_ne_zero] at hz
    exact hdis.notMem_of_mem_left (hwalk w hu) hv
  · by_contra hnr
    refine hno ⟨{x | G.Reachable u x}, {x | ¬ G.Reachable u x},
      ⟨u, SimpleGraph.Reachable.refl u⟩, ⟨v, hnr⟩, disjoint_compl_right,
      Set.union_compl_self _, fun i hi j hj ↦ ?_⟩
    have hnadj : ¬ G.Adj i j := fun hadj ↦ hj (hi.trans hadj.reachable)
    simp only [SimpleGraph.adjMatrix_apply, hnadj, ↓reduceIte]

private lemma nontrivial_of_ne_bot {V : Type*} {G : SimpleGraph V} (hne : G ≠ ⊥) :
    Nontrivial V := by
  by_contra hnot; rw [not_nontrivial_iff_subsingleton] at hnot
  apply hne; ext u v; simp only [SimpleGraph.bot_adj, iff_false]
  exact fun hadj ↦ G.ne_of_adj hadj (Subsingleton.elim u v)

/-- A finite simple graph with at least one edge has `1 ≤ G.adjSpectralRadius`. -/
theorem one_le_adjSpectralRadius_of_ne_bot {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hne : G ≠ ⊥) :
    1 ≤ G.adjSpectralRadius := by
  classical
  have ⟨u, v, hadj⟩ : ∃ u v : V, G.Adj u v := by
    by_contra hex; push Not at hex; apply hne; ext a b; simp [hex a b]
  have huv : u ≠ v := G.ne_of_adj hadj
  let c : V → ℝ := Pi.single u 1 + Pi.single v 1
  have hc_ne : c ≠ 0 := fun h0 ↦ by have := congrFun h0 u; simp [c, huv] at this
  have hc_sq : c ⬝ᵥ c = 2 := by
    simp only [c, dotProduct_add, dotProduct_single, mul_one, Pi.add_apply, Pi.single_apply,
      huv, huv.symm, ↓reduceIte, add_zero, zero_add]
    norm_num
  have hGc : c ⬝ᵥ (G.adjMatrix ℝ *ᵥ c) = 2 := by
    simp only [c, Matrix.mulVec_add, Matrix.mulVec_single, dotProduct_add]
    simp [hadj, hadj.symm]; norm_num
  refine G.le_adjSpectralRadius_of_dotProduct_mulVec hc_ne ?_
  rw [hc_sq, hGc, one_mul]

/-- `\label{Perron-Frobenius}` (`main.tex:892`): a finite simple graph with at least one edge has
strictly positive adjacency spectral radius `0 < G.adjSpectralRadius`. -/
theorem adjSpectralRadius_pos_of_ne_bot {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hne : G ≠ ⊥) :
    0 < G.adjSpectralRadius :=
  lt_of_lt_of_le zero_lt_one (one_le_adjSpectralRadius_of_ne_bot G hne)

/-- For any connected finite simple graph, `G.adjSpectralRadius` equals the largest eigenvalue
`maxEigenvalue` of `G.adjMatrix ℝ`. -/
theorem adjSpectralRadius_eq_maxEigenvalue_of_connected {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) :
    G.adjSpectralRadius = (G.isSymm_adjMatrix (α := ℝ)).maxEigenvalue := by
  have : Nonempty V := hconn.nonempty
  exact G.adjSpectralRadius_eq_maxEigenvalue

/-- Any unit nonnegative eigenvector of the adjacency matrix of a connected finite simple graph
for `G.adjSpectralRadius` has strictly positive entries. -/
theorem pos_of_unit_nonneg_eigenvector_adjSpectralRadius {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) {v : V → ℝ}
    (hv_nn : ∀ i, 0 ≤ v i) (hv_norm : v ⬝ᵥ v = 1)
    (heig : G.adjMatrix ℝ *ᵥ v = G.adjSpectralRadius • v) (i : V) :
    0 < v i :=
  hconn.pos_of_adjMatrix_mulVec_eq_smul hv_nn (fun h0 ↦ by simp [h0] at hv_norm) heig i

/-- `\label{Perron-Frobenius}` (`main.tex:891–899`): every connected finite simple graph `G` with
at least one edge admits a unique unit nonnegative eigenvector for `G.adjSpectralRadius`. -/
theorem existsUnique_unit_nonneg_eigenvector_adjSpectralRadius {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) (hne : G ≠ ⊥) :
    ∃! v : V → ℝ, (∀ i, 0 ≤ v i) ∧ v ⬝ᵥ v = 1 ∧
      G.adjMatrix ℝ *ᵥ v = G.adjSpectralRadius • v := by
  have : Nontrivial V := nontrivial_of_ne_bot hne
  have hIrr : (G.adjMatrix ℝ).IsIrreducible := (isIrreducible_adjMatrix_iff_connected G).mpr hconn
  obtain ⟨v, hv_pos, hv1, heig⟩ := hconn.exists_pos_unit_eigenvector_adjSpectralRadius
  refine ⟨v, ⟨fun i ↦ (hv_pos i).le, hv1, heig⟩, fun w ⟨hw_nn, hw1, hweig⟩ ↦ ?_⟩
  have hw_ne : w ≠ 0 := fun h0 ↦ by simp [h0] at hw1
  obtain ⟨c, hc_pos, hwc⟩ :=
    hIrr.exists_pos_eq_smul_of_mulVec_eq_smul hv_pos heig hw_nn hw_ne hweig
  rw [hwc, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, hv1, mul_one] at hw1
  have hc_one : c = 1 := by nlinarith
  rw [hwc, hc_one, one_smul]

end GraphPerronFrobenius

section SimplicialEigenvectorCentrality

variable {V : Type*}

/-- A simplicial complex `Δ` is `p`-upper connected (`main.tex:903–913`) if any two vertices are
joined by a path in which consecutive vertices lie in a common `p`-simplex of `Δ`, i.e., if
`pUpperAdjGraph Δ p` is connected. -/
def IsPUpperConnected (Δ : AbstractSimplicialComplex V) (p : ℕ) : Prop :=
  (pUpperAdjGraph Δ p).Connected

/-- Definitional characterization of `IsPUpperConnected`. -/
theorem isPUpperConnected_def (Δ : AbstractSimplicialComplex V) (p : ℕ) :
    IsPUpperConnected Δ p = (pUpperAdjGraph Δ p).Connected := by rfl

/-- Characterization of `IsPUpperConnected`. -/
@[simp, grind =] theorem isPUpperConnected_iff {Δ : AbstractSimplicialComplex V} {p : ℕ} :
    IsPUpperConnected Δ p ↔ (pUpperAdjGraph Δ p).Connected := by rfl

/-- On a nontrivial vertex type, `IsPUpperConnected Δ p` forces `1 ≤ p`. -/
theorem IsPUpperConnected.one_le [Nontrivial V] {Δ : AbstractSimplicialComplex V} {p : ℕ}
    (h : IsPUpperConnected Δ p) : 1 ≤ p := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  obtain ⟨w⟩ := isPUpperConnected_iff.mp h u v
  cases w with
  | nil => exact False.elim (huv rfl)
  | cons hadj _ => rw [pUpperAdjGraph_adj] at hadj; exact hadj.one_le

/-- Monotonicity of `IsPUpperConnected` downward to smaller `1 ≤ q ≤ p`. -/
theorem IsPUpperConnected.mono {Δ : AbstractSimplicialComplex V} {q p : ℕ} (hq : 1 ≤ q)
    (hqp : q ≤ p) (h : IsPUpperConnected Δ p) : IsPUpperConnected Δ q :=
  (isPUpperConnected_iff.mp h).mono (pUpperAdjGraph_le_of_le Δ hq hqp)

/-- The `p`-adjacency matrix `A_p` of a simplicial complex `Δ` (`main.tex:915–925`), equal to the
real adjacency matrix of `pUpperAdjGraph Δ p`. -/
noncomputable def pAdjacencyMatrix (Δ : AbstractSimplicialComplex V) (p : ℕ) : Matrix V V ℝ :=
  let _ := Classical.decRel (pUpperAdjGraph Δ p).Adj
  (pUpperAdjGraph Δ p).adjMatrix ℝ

/-- Definitional equation for `pAdjacencyMatrix`. -/
theorem pAdjacencyMatrix_def (Δ : AbstractSimplicialComplex V) (p : ℕ) :
    pAdjacencyMatrix Δ p =
      let _ := Classical.decRel (pUpperAdjGraph Δ p).Adj
      (pUpperAdjGraph Δ p).adjMatrix ℝ := by rfl

/-- Identification of `pAdjacencyMatrix Δ p` with `(pUpperAdjGraph Δ p).adjMatrix ℝ` for any
`DecidableRel` instance. -/
theorem pAdjacencyMatrix_eq_adjMatrix (Δ : AbstractSimplicialComplex V) (p : ℕ)
    [DecidableRel (pUpperAdjGraph Δ p).Adj] :
    pAdjacencyMatrix Δ p = (pUpperAdjGraph Δ p).adjMatrix ℝ := by
  ext i j
  rw [pAdjacencyMatrix_def]
  simp only [SimpleGraph.adjMatrix_apply]
  split_ifs <;> rfl

/-- Entrywise evaluation of `pAdjacencyMatrix`. -/
theorem pAdjacencyMatrix_apply (Δ : AbstractSimplicialComplex V) (p : ℕ)
    [DecidableRel (pUpperAdjGraph Δ p).Adj] (i j : V) :
    pAdjacencyMatrix Δ p i j = if (pUpperAdjGraph Δ p).Adj i j then 1 else 0 := by
  rw [pAdjacencyMatrix_eq_adjMatrix, SimpleGraph.adjMatrix_apply]

/-- Characterization `pAdjacencyMatrix Δ p ≠ 0 ↔ pUpperAdjGraph Δ p ≠ ⊥`. -/
theorem pAdjacencyMatrix_ne_zero_iff (Δ : AbstractSimplicialComplex V) (p : ℕ) :
    pAdjacencyMatrix Δ p ≠ 0 ↔ pUpperAdjGraph Δ p ≠ ⊥ := by
  classical
  refine not_congr ⟨fun h0 ↦ ?_, fun hbot ↦ ?_⟩
  · ext i j; simp only [SimpleGraph.bot_adj, iff_false]; intro hadj
    have h1 := congrFun (congrFun h0 i) j
    simp only [pAdjacencyMatrix_apply, hadj, ↓reduceIte, Matrix.zero_apply, one_ne_zero] at h1
  · ext i j
    simp only [pAdjacencyMatrix_apply, hbot, SimpleGraph.bot_adj, ↓reduceIte, Matrix.zero_apply]

/-- `\label{Cor: Perron-Frobenius}` (`main.tex:927–934`): if `Δ` is `p`-upper connected and
`pAdjacencyMatrix Δ p ≠ 0`, then the spectral radius of `pUpperAdjGraph Δ p` is positive and
`pAdjacencyMatrix Δ p` has a unique normalized nonnegative eigenvector for it. -/
theorem existsUnique_unit_nonneg_eigenvector_pAdjacencyMatrix [Fintype V]
    (Δ : AbstractSimplicialComplex V) (p : ℕ) [DecidableRel (pUpperAdjGraph Δ p).Adj]
    (hconn : IsPUpperConnected Δ p) (hne : pAdjacencyMatrix Δ p ≠ 0) :
    0 < (pUpperAdjGraph Δ p).adjSpectralRadius ∧
      ∃! v : V → ℝ, (∀ i, 0 ≤ v i) ∧ v ⬝ᵥ v = 1 ∧
        pAdjacencyMatrix Δ p *ᵥ v = (pUpperAdjGraph Δ p).adjSpectralRadius • v := by
  have hne' : pUpperAdjGraph Δ p ≠ ⊥ := (pAdjacencyMatrix_ne_zero_iff Δ p).mp hne
  refine ⟨adjSpectralRadius_pos_of_ne_bot _ hne', ?_⟩
  simpa only [pAdjacencyMatrix_eq_adjMatrix] using
    existsUnique_unit_nonneg_eigenvector_adjSpectralRadius
      (pUpperAdjGraph Δ p) (isPUpperConnected_iff.mp hconn) hne'

/-- The `p`-eigenvector centrality `c_{σ}^{E^p}` of a vertex `v` in `Δ`
(`\label{Def: Eigenvector centrality}`, `main.tex:936–943`), equal to the `v`-coordinate of the
unique normalized nonnegative Perron eigenvector when `Δ` is `p`-upper connected and
`pUpperAdjGraph Δ p ≠ ⊥`, and `0` otherwise. -/
noncomputable def eigenvectorCentrality [Fintype V] (Δ : AbstractSimplicialComplex V) (p : ℕ)
    (v : V) : ℝ := by
  classical
  exact if h : IsPUpperConnected Δ p ∧ pUpperAdjGraph Δ p ≠ ⊥ then
    Classical.choose
      (existsUnique_unit_nonneg_eigenvector_pAdjacencyMatrix Δ p h.1
        ((pAdjacencyMatrix_ne_zero_iff Δ p).mpr h.2)).2.exists v
  else 0

private lemma eigenvectorCentrality_spec_classical [Fintype V] (Δ : AbstractSimplicialComplex V)
    (p : ℕ) (hconn : IsPUpperConnected Δ p) (hne : pUpperAdjGraph Δ p ≠ ⊥) :
    let _ : DecidableRel (pUpperAdjGraph Δ p).Adj := Classical.decRel _
    (∀ i, 0 ≤ eigenvectorCentrality Δ p i) ∧
      eigenvectorCentrality Δ p ⬝ᵥ eigenvectorCentrality Δ p = 1 ∧
      pAdjacencyMatrix Δ p *ᵥ eigenvectorCentrality Δ p =
        (pUpperAdjGraph Δ p).adjSpectralRadius • eigenvectorCentrality Δ p := by
  classical
  have h : IsPUpperConnected Δ p ∧ pUpperAdjGraph Δ p ≠ ⊥ := ⟨hconn, hne⟩
  have heq : eigenvectorCentrality Δ p = Classical.choose
      (existsUnique_unit_nonneg_eigenvector_pAdjacencyMatrix Δ p h.1
        ((pAdjacencyMatrix_ne_zero_iff Δ p).mpr h.2)).2.exists := by
    ext v; rw [eigenvectorCentrality]; split_ifs; rfl
  simpa only [← heq] using Classical.choose_spec
    (existsUnique_unit_nonneg_eigenvector_pAdjacencyMatrix Δ p h.1
      ((pAdjacencyMatrix_ne_zero_iff Δ p).mpr h.2)).2.exists

private lemma eigenvectorCentrality_spec [Fintype V] (Δ : AbstractSimplicialComplex V) (p : ℕ)
    [inst : DecidableRel (pUpperAdjGraph Δ p).Adj] (hconn : IsPUpperConnected Δ p)
    (hne : pUpperAdjGraph Δ p ≠ ⊥) :
    (∀ i, 0 ≤ eigenvectorCentrality Δ p i) ∧
      eigenvectorCentrality Δ p ⬝ᵥ eigenvectorCentrality Δ p = 1 ∧
      pAdjacencyMatrix Δ p *ᵥ eigenvectorCentrality Δ p =
        (pUpperAdjGraph Δ p).adjSpectralRadius • eigenvectorCentrality Δ p := by
  have hcl := eigenvectorCentrality_spec_classical Δ p hconn hne
  refine ⟨hcl.1, hcl.2.1, ?_⟩
  rw [SimpleGraph.adjSpectralRadius_congr inst (Classical.decRel _)]
  exact hcl.2.2

/-- Outside the connected nonzero regime, `eigenvectorCentrality` defaults to `0`. -/
theorem eigenvectorCentrality_eq_zero_of_not [Fintype V] (Δ : AbstractSimplicialComplex V)
    (p : ℕ) (hnot : ¬ (IsPUpperConnected Δ p ∧ pUpperAdjGraph Δ p ≠ ⊥)) (v : V) :
    eigenvectorCentrality Δ p v = 0 := by
  classical
  rw [eigenvectorCentrality]; split_ifs; rfl

/-- `eigenvectorCentrality Δ p` is entrywise nonnegative. -/
theorem eigenvectorCentrality_nonneg [Fintype V] (Δ : AbstractSimplicialComplex V) (p : ℕ)
    (v : V) : 0 ≤ eigenvectorCentrality Δ p v := by
  classical
  by_cases h : IsPUpperConnected Δ p ∧ pUpperAdjGraph Δ p ≠ ⊥
  · exact (eigenvectorCentrality_spec Δ p h.1 h.2).1 v
  · rw [eigenvectorCentrality_eq_zero_of_not Δ p h v]

/-- In the connected nonzero regime, `eigenvectorCentrality Δ p` has unit Euclidean norm. -/
theorem dotProduct_eigenvectorCentrality_self [Fintype V] (Δ : AbstractSimplicialComplex V)
    (p : ℕ) (hconn : IsPUpperConnected Δ p) (hne : pUpperAdjGraph Δ p ≠ ⊥) :
    eigenvectorCentrality Δ p ⬝ᵥ eigenvectorCentrality Δ p = 1 := by
  classical
  exact (eigenvectorCentrality_spec Δ p hconn hne).2.1

/-- In the connected nonzero regime, `eigenvectorCentrality Δ p` is an eigenvector of
`pAdjacencyMatrix Δ p` with eigenvalue `(pUpperAdjGraph Δ p).adjSpectralRadius`
(`main.tex:954–955`). -/
theorem mulVec_eigenvectorCentrality [Fintype V] (Δ : AbstractSimplicialComplex V) (p : ℕ)
    [DecidableRel (pUpperAdjGraph Δ p).Adj] (hconn : IsPUpperConnected Δ p)
    (hne : pUpperAdjGraph Δ p ≠ ⊥) :
    pAdjacencyMatrix Δ p *ᵥ eigenvectorCentrality Δ p =
      (pUpperAdjGraph Δ p).adjSpectralRadius • eigenvectorCentrality Δ p :=
  (eigenvectorCentrality_spec Δ p hconn hne).2.2

/-- Uniqueness characterization: any unit nonnegative eigenvector of `pAdjacencyMatrix Δ p` for
`(pUpperAdjGraph Δ p).adjSpectralRadius` equals `eigenvectorCentrality Δ p`. -/
theorem eigenvectorCentrality_eq_of_unit_nonneg_eigenvector [Fintype V]
    (Δ : AbstractSimplicialComplex V) (p : ℕ) [DecidableRel (pUpperAdjGraph Δ p).Adj]
    (hconn : IsPUpperConnected Δ p) (hne : pUpperAdjGraph Δ p ≠ ⊥) {w : V → ℝ}
    (hw_nn : ∀ i, 0 ≤ w i) (hw1 : w ⬝ᵥ w = 1)
    (heig : pAdjacencyMatrix Δ p *ᵥ w = (pUpperAdjGraph Δ p).adjSpectralRadius • w) :
    eigenvectorCentrality Δ p = w :=
  (existsUnique_unit_nonneg_eigenvector_pAdjacencyMatrix Δ p hconn
    ((pAdjacencyMatrix_ne_zero_iff Δ p).mpr hne)).2.unique
    (eigenvectorCentrality_spec Δ p hconn hne) ⟨hw_nn, hw1, heig⟩

/-- In the connected nonzero regime, every vertex has strictly positive
`eigenvectorCentrality`. -/
theorem eigenvectorCentrality_pos [Fintype V] (Δ : AbstractSimplicialComplex V) (p : ℕ)
    (hconn : IsPUpperConnected Δ p) (hne : pUpperAdjGraph Δ p ≠ ⊥) (v : V) :
    0 < eigenvectorCentrality Δ p v := by
  classical
  refine pos_of_unit_nonneg_eigenvector_adjSpectralRadius (pUpperAdjGraph Δ p)
    (isPUpperConnected_iff.mp hconn) (eigenvectorCentrality_nonneg Δ p)
    (dotProduct_eigenvectorCentrality_self Δ p hconn hne) ?_ v
  simpa only [pAdjacencyMatrix_eq_adjMatrix] using mulVec_eigenvectorCentrality Δ p hconn hne

/-- Neighbor-sum formula (`main.tex:960–961`):
`c_i^{E^p} = λ⁻¹ ∑_j a_{ij} c_j^{E^p}`. -/
theorem eigenvectorCentrality_eq_inv_mul_sum [Fintype V] (Δ : AbstractSimplicialComplex V) (p : ℕ)
    [DecidableRel (pUpperAdjGraph Δ p).Adj] (hconn : IsPUpperConnected Δ p)
    (hne : pUpperAdjGraph Δ p ≠ ⊥) (i : V) :
    eigenvectorCentrality Δ p i = (pUpperAdjGraph Δ p).adjSpectralRadius⁻¹ *
      ∑ j : V, pAdjacencyMatrix Δ p i j * eigenvectorCentrality Δ p j := by
  have hpos := adjSpectralRadius_pos_of_ne_bot (pUpperAdjGraph Δ p) hne
  have heig := congrFun (mulVec_eigenvectorCentrality Δ p hconn hne) i
  simp only [Pi.smul_apply, smul_eq_mul] at heig
  rw [show (pAdjacencyMatrix Δ p *ᵥ eigenvectorCentrality Δ p) i =
      ∑ j : V, pAdjacencyMatrix Δ p i j * eigenvectorCentrality Δ p j from rfl] at heig
  rw [heig, inv_mul_cancel_left₀ hpos.ne']

/-- Automorphism invariance: any graph automorphism of `pUpperAdjGraph Δ p` preserves
`eigenvectorCentrality Δ p`. -/
theorem eigenvectorCentrality_apply_eq_of_aut [Fintype V] {Δ : AbstractSimplicialComplex V}
    {p : ℕ} (e : pUpperAdjGraph Δ p ≃g pUpperAdjGraph Δ p) (i : V) :
    eigenvectorCentrality Δ p (e i) = eigenvectorCentrality Δ p i := by
  classical
  by_cases h : IsPUpperConnected Δ p ∧ pUpperAdjGraph Δ p ≠ ⊥
  · let w : V → ℝ := fun j ↦ eigenvectorCentrality Δ p (e j)
    have hw1 : w ⬝ᵥ w = 1 := by
      have hsum : w ⬝ᵥ w = eigenvectorCentrality Δ p ⬝ᵥ eigenvectorCentrality Δ p :=
        e.toEquiv.sum_comp (fun x ↦ eigenvectorCentrality Δ p x * eigenvectorCentrality Δ p x)
      rw [hsum, dotProduct_eigenvectorCentrality_self Δ p h.1 h.2]
    have hweig : pAdjacencyMatrix Δ p *ᵥ w = (pUpperAdjGraph Δ p).adjSpectralRadius • w := by
      ext j
      have hmul := congrFun (mulVec_eigenvectorCentrality Δ p h.1 h.2) (e j)
      simp only [Matrix.mulVec, dotProduct, pAdjacencyMatrix_apply, Pi.smul_apply,
        smul_eq_mul] at hmul ⊢
      have hcomp : (∑ k : V, (if (pUpperAdjGraph Δ p).Adj j k then (1 : ℝ) else 0) * w k) =
          ∑ k : V, (if (pUpperAdjGraph Δ p).Adj (e j) (e.toEquiv k) then (1 : ℝ) else 0) *
            eigenvectorCentrality Δ p (e.toEquiv k) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [w]; rw [← e.map_rel_iff]; rfl
      rw [hcomp, e.toEquiv.sum_comp
        (fun x ↦ (if (pUpperAdjGraph Δ p).Adj (e j) x then (1 : ℝ) else 0) *
          eigenvectorCentrality Δ p x), hmul]
    exact (congrFun (eigenvectorCentrality_eq_of_unit_nonneg_eigenvector Δ p h.1 h.2
      (fun j ↦ eigenvectorCentrality_nonneg Δ p (e j)) hw1 hweig) i).symm
  · rw [eigenvectorCentrality_eq_zero_of_not Δ p h (e i),
      eigenvectorCentrality_eq_zero_of_not Δ p h i]

/-- Maximal simplicial eigenvector centrality `c_v^{E^*} = ∑_{1 ≤ p ≤ dim Δ} c_v^{E^p}`
(`\label{Def: Eigenvector centrality}`, `main.tex:944–948`). -/
noncomputable def maxEigenvectorCentrality [Fintype V] (Δ : AbstractSimplicialComplex V)
    (v : V) : ℝ :=
  ∑ p ∈ Finset.Icc 1 (simplicialDim Δ), eigenvectorCentrality Δ p v

/-- Definitional equation for `maxEigenvectorCentrality`. -/
theorem maxEigenvectorCentrality_def [Fintype V] (Δ : AbstractSimplicialComplex V) (v : V) :
    maxEigenvectorCentrality Δ v =
      ∑ p ∈ Finset.Icc 1 (simplicialDim Δ), eigenvectorCentrality Δ p v := by rfl

/-- Standard graph eigenvector centrality for a finite simple graph `G`: the `v`-coordinate of
the unique normalized nonnegative Perron eigenvector when `G` is connected with `G ≠ ⊥`, and `0`
otherwise (`main.tex:963`). -/
noncomputable def graphEigenvectorCentrality [Fintype V] (G : SimpleGraph V) (v : V) : ℝ := by
  classical
  exact if h : G.Connected ∧ G ≠ ⊥ then
    Classical.choose
      (existsUnique_unit_nonneg_eigenvector_adjSpectralRadius G h.1 h.2).exists v
  else 0

private lemma graphEigenvectorCentrality_spec_classical [Fintype V] (G : SimpleGraph V)
    (hconn : G.Connected) (hne : G ≠ ⊥) :
    let _ : DecidableRel G.Adj := Classical.decRel _
    (∀ i, 0 ≤ graphEigenvectorCentrality G i) ∧
      graphEigenvectorCentrality G ⬝ᵥ graphEigenvectorCentrality G = 1 ∧
      G.adjMatrix ℝ *ᵥ graphEigenvectorCentrality G =
        G.adjSpectralRadius • graphEigenvectorCentrality G := by
  classical
  have h : G.Connected ∧ G ≠ ⊥ := ⟨hconn, hne⟩
  have heq : graphEigenvectorCentrality G = Classical.choose
      (existsUnique_unit_nonneg_eigenvector_adjSpectralRadius G h.1 h.2).exists := by
    ext v; rw [graphEigenvectorCentrality]; split_ifs; rfl
  simpa only [← heq] using Classical.choose_spec
    (existsUnique_unit_nonneg_eigenvector_adjSpectralRadius G h.1 h.2).exists

private lemma graphEigenvectorCentrality_spec [Fintype V] (G : SimpleGraph V)
    [inst : DecidableRel G.Adj] (hconn : G.Connected) (hne : G ≠ ⊥) :
    (∀ i, 0 ≤ graphEigenvectorCentrality G i) ∧
      graphEigenvectorCentrality G ⬝ᵥ graphEigenvectorCentrality G = 1 ∧
      G.adjMatrix ℝ *ᵥ graphEigenvectorCentrality G =
        G.adjSpectralRadius • graphEigenvectorCentrality G := by
  have hcl := graphEigenvectorCentrality_spec_classical G hconn hne
  refine ⟨hcl.1, hcl.2.1, ?_⟩
  have hmat : G.adjMatrix ℝ = (let _ := Classical.decRel G.Adj; G.adjMatrix ℝ) := by
    ext i j; simp only [SimpleGraph.adjMatrix_apply]; split_ifs <;> rfl
  rw [hmat, SimpleGraph.adjSpectralRadius_congr inst (Classical.decRel G.Adj)]
  exact hcl.2.2

/-- Outside the connected nonzero regime, `graphEigenvectorCentrality` defaults to `0`. -/
theorem graphEigenvectorCentrality_eq_zero_of_not [Fintype V] (G : SimpleGraph V)
    (hnot : ¬ (G.Connected ∧ G ≠ ⊥)) (v : V) :
    graphEigenvectorCentrality G v = 0 := by
  classical
  rw [graphEigenvectorCentrality]; split_ifs; rfl

/-- Uniqueness characterization for `graphEigenvectorCentrality`. -/
theorem graphEigenvectorCentrality_eq_of_unit_nonneg_eigenvector [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : G.Connected) (hne : G ≠ ⊥) {w : V → ℝ}
    (hw_nn : ∀ i, 0 ≤ w i) (hw1 : w ⬝ᵥ w = 1)
    (heig : G.adjMatrix ℝ *ᵥ w = G.adjSpectralRadius • w) :
    graphEigenvectorCentrality G = w :=
  (existsUnique_unit_nonneg_eigenvector_adjSpectralRadius G hconn hne).unique
    (graphEigenvectorCentrality_spec G hconn hne) ⟨hw_nn, hw1, heig⟩

/-- For `p = 1`, `eigenvectorCentrality Δ 1` agrees with
`graphEigenvectorCentrality Δ.oneSkeleton` (`main.tex:963`). -/
theorem eigenvectorCentrality_one_eq_graphEigenvectorCentrality [Fintype V]
    (Δ : AbstractSimplicialComplex V) :
    eigenvectorCentrality Δ 1 = graphEigenvectorCentrality Δ.oneSkeleton := by
  classical
  have hsk : pUpperAdjGraph Δ 1 = Δ.oneSkeleton := pUpperAdjGraph_one_eq_oneSkeleton Δ
  by_cases h : IsPUpperConnected Δ 1 ∧ pUpperAdjGraph Δ 1 ≠ ⊥
  · have h' : Δ.oneSkeleton.Connected ∧ Δ.oneSkeleton ≠ ⊥ := by
      rwa [← hsk, ← isPUpperConnected_iff]
    have heig := mulVec_eigenvectorCentrality Δ 1 h.1 h.2
    rw [pAdjacencyMatrix_eq_adjMatrix] at heig
    have hmat : Δ.oneSkeleton.adjMatrix ℝ = (pUpperAdjGraph Δ 1).adjMatrix ℝ := by
      ext i j; simp [SimpleGraph.adjMatrix_apply, hsk]
    have hspec : Δ.oneSkeleton.adjSpectralRadius = (pUpperAdjGraph Δ 1).adjSpectralRadius := by
      rw [SimpleGraph.adjSpectralRadius_def, SimpleGraph.adjSpectralRadius_def, hmat]
    rw [← hmat, ← hspec] at heig
    exact (graphEigenvectorCentrality_eq_of_unit_nonneg_eigenvector Δ.oneSkeleton h'.1 h'.2
      (eigenvectorCentrality_nonneg Δ 1) (dotProduct_eigenvectorCentrality_self Δ 1 h.1 h.2)
      heig).symm
  · have h' : ¬ (Δ.oneSkeleton.Connected ∧ Δ.oneSkeleton ≠ ⊥) := by
      rwa [← hsk, ← isPUpperConnected_iff]
    ext v; rw [eigenvectorCentrality_eq_zero_of_not Δ 1 h v,
      graphEigenvectorCentrality_eq_zero_of_not Δ.oneSkeleton h' v]

/-- For the clique complex `G.cliqueComplex` of any simple graph `G`, `1`-eigenvector centrality
equals `graphEigenvectorCentrality G` (`main.tex:963`). -/
theorem eigenvectorCentrality_cliqueComplex_one [Fintype V] (G : SimpleGraph V) :
    eigenvectorCentrality G.cliqueComplex 1 = graphEigenvectorCentrality G := by
  rw [eigenvectorCentrality_one_eq_graphEigenvectorCentrality,
    SimpleGraph.oneSkeleton_cliqueComplex]

end SimplicialEigenvectorCentrality

section Example419

/-- The 7-vertex simplicial complex of `\label{Exa: eigenvector centrality}` (`main.tex:969–1053`)
with maximal faces `{0, 1, 2}`, `{1, 3, 4}`, `{3, 5, 6}`, and `{0, 5}` (corresponding to
`σ₁, …, σ₇`). -/
def exaEigComplex : AbstractSimplicialComplex (Fin 7) where
  faces := {σ : Finset (Fin 7) |
    σ.Nonempty ∧ (σ ⊆ {0, 1, 2} ∨ σ ⊆ {1, 3, 4} ∨ σ ⊆ {3, 5, 6} ∨ σ ⊆ {0, 5})}
  isRelLowerSet_faces := fun {_} ⟨hσ, hsub⟩ ↦ ⟨hσ, fun _ hτσ hτ ↦ ⟨hτ, by
    rcases hsub with h | h | h | h
    exacts [Or.inl (hτσ.trans h), Or.inr (Or.inl (hτσ.trans h)),
      Or.inr (Or.inr (Or.inl (hτσ.trans h))), Or.inr (Or.inr (Or.inr (hτσ.trans h)))]⟩⟩
  singleton_mem i := by refine ⟨Finset.singleton_nonempty i, ?_⟩; fin_cases i <;> simp

/-- Membership characterization for `exaEigComplex`. -/
@[simp, grind =] theorem mem_exaEigComplex_iff {σ : Finset (Fin 7)} :
    σ ∈ exaEigComplex ↔
      σ.Nonempty ∧ (σ ⊆ {0, 1, 2} ∨ σ ⊆ {1, 3, 4} ∨ σ ⊆ {3, 5, 6} ∨ σ ⊆ {0, 5}) := by rfl

/-- `exaEigComplex` has combinatorial dimension `2`. -/
theorem simplicialDim_exaEigComplex : simplicialDim exaEigComplex = 2 := by
  apply le_antisymm
  · rw [simplicialDim_le_iff]
    rintro σ ⟨_, hsub | hsub | hsub | hsub⟩ <;> exact (Finset.card_le_card hsub).trans (by decide)
  · have hmem : ({0, 1, 2} : Finset (Fin 7)) ∈ exaEigComplex :=
      ⟨by decide, Or.inl Finset.Subset.rfl⟩
    simpa using card_sub_one_le_simplicialDim hmem

private lemma exaEigComplex_adj_two_iff (i j : Fin 7) :
    (pUpperAdjGraph exaEigComplex 2).Adj i j ↔
      i ≠ j ∧
        ((i ∈ ({0, 1, 2} : Finset (Fin 7)) ∧ j ∈ ({0, 1, 2} : Finset (Fin 7))) ∨
          (i ∈ ({1, 3, 4} : Finset (Fin 7)) ∧ j ∈ ({1, 3, 4} : Finset (Fin 7))) ∨
          (i ∈ ({3, 5, 6} : Finset (Fin 7)) ∧ j ∈ ({3, 5, 6} : Finset (Fin 7)))) := by
  rw [pUpperAdjGraph_adj, upperAdj_iff]
  constructor
  · rintro ⟨_, _, hne, τ, hτ, hcard, hi, hj⟩
    rw [mem_exaEigComplex_iff] at hτ
    refine ⟨Finset.singleton_inj.ne.mp hne, ?_⟩
    have him := Finset.singleton_subset_iff.mp hi
    have hjm := Finset.singleton_subset_iff.mp hj
    rcases hτ.2 with hsub | hsub | hsub | hsub
    · exact Or.inl ⟨hsub him, hsub hjm⟩
    · exact Or.inr (Or.inl ⟨hsub him, hsub hjm⟩)
    · exact Or.inr (Or.inr ⟨hsub him, hsub hjm⟩)
    · have := (Finset.card_le_card hsub).trans (by decide : ({0, 5} : Finset (Fin 7)).card ≤ 2)
      omega
  · rintro ⟨hij, ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩⟩ <;>
      refine ⟨exaEigComplex.singleton_mem i, exaEigComplex.singleton_mem j,
        Finset.singleton_inj.ne.mpr hij, _, ⟨by decide, by tauto⟩, by decide,
        Finset.singleton_subset_iff.mpr hi, Finset.singleton_subset_iff.mpr hj⟩

private lemma exaEigComplex_adj_one_iff (i j : Fin 7) :
    (pUpperAdjGraph exaEigComplex 1).Adj i j ↔
      i ≠ j ∧
        ((i ∈ ({0, 1, 2} : Finset (Fin 7)) ∧ j ∈ ({0, 1, 2} : Finset (Fin 7))) ∨
          (i ∈ ({1, 3, 4} : Finset (Fin 7)) ∧ j ∈ ({1, 3, 4} : Finset (Fin 7))) ∨
          (i ∈ ({3, 5, 6} : Finset (Fin 7)) ∧ j ∈ ({3, 5, 6} : Finset (Fin 7))) ∨
          (i ∈ ({0, 5} : Finset (Fin 7)) ∧ j ∈ ({0, 5} : Finset (Fin 7)))) := by
  rw [pUpperAdjGraph_adj, upperAdj_iff]
  constructor
  · rintro ⟨_, _, hne, τ, hτ, _, hi, hj⟩
    rw [mem_exaEigComplex_iff] at hτ
    refine ⟨Finset.singleton_inj.ne.mp hne, ?_⟩
    have him := Finset.singleton_subset_iff.mp hi
    have hjm := Finset.singleton_subset_iff.mp hj
    rcases hτ.2 with hsub | hsub | hsub | hsub
    exacts [Or.inl ⟨hsub him, hsub hjm⟩, Or.inr (Or.inl ⟨hsub him, hsub hjm⟩),
      Or.inr (Or.inr (Or.inl ⟨hsub him, hsub hjm⟩)),
      Or.inr (Or.inr (Or.inr ⟨hsub him, hsub hjm⟩))]
  · rintro ⟨hij, h⟩
    refine ⟨exaEigComplex.singleton_mem i, exaEigComplex.singleton_mem j,
      Finset.singleton_inj.ne.mpr hij, {i, j}, ⟨Finset.insert_nonempty i {j}, ?_⟩,
      Finset.card_pair hij, Finset.singleton_subset_iff.mpr (Finset.mem_insert_self i {j}),
      Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))⟩
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]; tauto

/-- `exaEigComplex` is `2`-upper connected. -/
theorem isPUpperConnected_exaEigComplex_two : IsPUpperConnected exaEigComplex 2 := by
  rw [isPUpperConnected_iff]
  have h13 : (pUpperAdjGraph exaEigComplex 2).Adj 1 3 :=
    (exaEigComplex_adj_two_iff 1 3).mpr (by decide)
  have hreach : ∀ x : Fin 7, (pUpperAdjGraph exaEigComplex 2).Reachable 1 x := fun x ↦ by
    fin_cases x
    · exact ((exaEigComplex_adj_two_iff 1 0).mpr (by decide)).reachable
    · exact SimpleGraph.Reachable.refl 1
    · exact ((exaEigComplex_adj_two_iff 1 2).mpr (by decide)).reachable
    · exact h13.reachable
    · exact ((exaEigComplex_adj_two_iff 1 4).mpr (by decide)).reachable
    · exact h13.reachable.trans ((exaEigComplex_adj_two_iff 3 5).mpr (by decide)).reachable
    · exact h13.reachable.trans ((exaEigComplex_adj_two_iff 3 6).mpr (by decide)).reachable
  exact ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩

/-- `exaEigComplex` is `1`-upper connected. -/
theorem isPUpperConnected_exaEigComplex_one : IsPUpperConnected exaEigComplex 1 :=
  isPUpperConnected_exaEigComplex_two.mono (by norm_num) (by norm_num)

/-- `pUpperAdjGraph exaEigComplex 2 ≠ ⊥`. -/
theorem pUpperAdjGraph_exaEigComplex_two_ne_bot : pUpperAdjGraph exaEigComplex 2 ≠ ⊥ := by
  intro h; have hadj := (exaEigComplex_adj_two_iff 0 1).mpr (by decide)
  rw [h] at hadj; exact hadj

/-- `pUpperAdjGraph exaEigComplex 1 ≠ ⊥`. -/
theorem pUpperAdjGraph_exaEigComplex_one_ne_bot : pUpperAdjGraph exaEigComplex 1 ≠ ⊥ := by
  intro h; have hadj := (exaEigComplex_adj_one_iff 0 1).mpr (by decide)
  rw [h] at hadj; exact hadj

/-- The matrix $A_1$ printed in `\label{Exa: eigenvector centrality}` (`main.tex:1028–1036`),
matching the `2`-adjacency matrix of `exaEigComplex`. -/
def exaEigMatA1 : Matrix (Fin 7) (Fin 7) ℝ :=
  Matrix.of ![![(0 : ℝ), 1, 1, 0, 0, 0, 0], ![1, 0, 1, 1, 1, 0, 0],
    ![1, 1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 1, 1, 1], ![0, 1, 0, 1, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 1], ![0, 0, 0, 1, 0, 1, 0]]

/-- Definitional equation for `exaEigMatA1`. -/
theorem exaEigMatA1_def :
    exaEigMatA1 = Matrix.of ![![(0 : ℝ), 1, 1, 0, 0, 0, 0], ![1, 0, 1, 1, 1, 0, 0],
      ![1, 1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 1, 1, 1], ![0, 1, 0, 1, 0, 0, 0],
      ![0, 0, 0, 1, 0, 0, 1], ![0, 0, 0, 1, 0, 1, 0]] := by rfl

/-- The matrix $A_2$ printed in `\label{Exa: eigenvector centrality}` (`main.tex:1037–1045`),
matching the `1`-adjacency matrix of `exaEigComplex`. -/
def exaEigMatA2 : Matrix (Fin 7) (Fin 7) ℝ :=
  Matrix.of ![![(0 : ℝ), 1, 1, 0, 0, 1, 0], ![1, 0, 1, 1, 1, 0, 0],
    ![1, 1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 1, 1, 1], ![0, 1, 0, 1, 0, 0, 0],
    ![1, 0, 0, 1, 0, 0, 1], ![0, 0, 0, 1, 0, 1, 0]]

/-- Definitional equation for `exaEigMatA2`. -/
theorem exaEigMatA2_def :
    exaEigMatA2 = Matrix.of ![![(0 : ℝ), 1, 1, 0, 0, 1, 0], ![1, 0, 1, 1, 1, 0, 0],
      ![1, 1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 1, 1, 1], ![0, 1, 0, 1, 0, 0, 0],
      ![1, 0, 0, 1, 0, 0, 1], ![0, 0, 0, 1, 0, 1, 0]] := by rfl

/-- In `exaEigComplex`, the `1`-adjacency matrix equals `exaEigMatA2` (recording the swapped label
in `main.tex:1026–1045`). -/
theorem pAdjacencyMatrix_exaEigComplex_one :
    pAdjacencyMatrix exaEigComplex 1 = exaEigMatA2 := by
  classical
  ext i j; rw [pAdjacencyMatrix_apply, exaEigMatA2_def, Matrix.of_apply]
  simp only [exaEigComplex_adj_one_iff]; fin_cases i <;> fin_cases j <;> simp

/-- In `exaEigComplex`, the `2`-adjacency matrix equals `exaEigMatA1` (recording the swapped label
in `main.tex:1026–1045`). -/
theorem pAdjacencyMatrix_exaEigComplex_two :
    pAdjacencyMatrix exaEigComplex 2 = exaEigMatA1 := by
  classical
  ext i j; rw [pAdjacencyMatrix_apply, exaEigMatA1_def, Matrix.of_apply]
  simp only [exaEigComplex_adj_two_iff]; fin_cases i <;> fin_cases j <;> simp

/-- `exaEigMatA1` and `exaEigMatA2` differ only at `(0, 5)` and `(5, 0)` (indices `(1, 6)` and
`(6, 1)` in 1-based numbering, `main.tex:1047`). -/
theorem exaEigMatA1_ne_exaEigMatA2_iff (i j : Fin 7) :
    exaEigMatA1 i j ≠ exaEigMatA2 i j ↔ (i = 0 ∧ j = 5) ∨ (i = 5 ∧ j = 0) := by
  rw [exaEigMatA1_def, exaEigMatA2_def]; fin_cases i <;> fin_cases j <;> simp

private def exaReflectFun : Fin 7 → Fin 7
  | 0 => 5 | 1 => 3 | 2 => 6 | 3 => 1 | 4 => 4 | 5 => 0 | 6 => 2

private lemma exaReflectFun_involutive : Function.Involutive exaReflectFun := fun i ↦ by
  fin_cases i <;> rfl

private def exaReflectEquiv : Equiv.Perm (Fin 7) :=
  exaReflectFun_involutive.toPerm exaReflectFun

private lemma exaTwo_eq_of_perm (f : Equiv.Perm (Fin 7))
    (hf : ∀ a b : Fin 7, (pUpperAdjGraph exaEigComplex 2).Adj (f a) (f b) ↔
      (pUpperAdjGraph exaEigComplex 2).Adj a b) (i : Fin 7) :
    eigenvectorCentrality exaEigComplex 2 (f i) = eigenvectorCentrality exaEigComplex 2 i :=
  eigenvectorCentrality_apply_eq_of_aut ⟨f, @hf⟩ i

private lemma exaEig_u_symm :
    let u := eigenvectorCentrality exaEigComplex 2
    u 2 = u 0 ∧ u 5 = u 0 ∧ u 6 = u 0 ∧ u 3 = u 1 := by
  have href : ∀ i : Fin 7, eigenvectorCentrality exaEigComplex 2 (exaReflectEquiv i) =
      eigenvectorCentrality exaEigComplex 2 i :=
    exaTwo_eq_of_perm exaReflectEquiv fun a b ↦ by
      simp only [exaEigComplex_adj_two_iff]; fin_cases a <;> fin_cases b <;> decide
  have h50 : eigenvectorCentrality exaEigComplex 2 5 =
      eigenvectorCentrality exaEigComplex 2 0 := by
    simpa [exaReflectEquiv, exaReflectFun] using href 0
  have h65 : eigenvectorCentrality exaEigComplex 2 6 =
      eigenvectorCentrality exaEigComplex 2 5 := by
    simpa using exaTwo_eq_of_perm (Equiv.swap (5 : Fin 7) 6) (fun a b ↦ by
      simp only [exaEigComplex_adj_two_iff]; fin_cases a <;> fin_cases b <;> decide) 5
  exact ⟨by simpa using exaTwo_eq_of_perm (Equiv.swap (0 : Fin 7) 2) (fun a b ↦ by
      simp only [exaEigComplex_adj_two_iff]; fin_cases a <;> fin_cases b <;> decide) 0,
    h50, h65.trans h50, by simpa [exaReflectEquiv, exaReflectFun] using href 1⟩

private lemma exaEig_v_symm :
    let v := eigenvectorCentrality exaEigComplex 1
    v 5 = v 0 ∧ v 3 = v 1 ∧ v 6 = v 2 := by
  let aut : pUpperAdjGraph exaEigComplex 1 ≃g pUpperAdjGraph exaEigComplex 1 :=
    ⟨exaReflectEquiv, fun {a b} ↦ by
      simp only [exaEigComplex_adj_one_iff]; fin_cases a <;> fin_cases b <;> decide⟩
  have h := fun i ↦ eigenvectorCentrality_apply_eq_of_aut aut i
  exact ⟨by simpa [aut, exaReflectEquiv, exaReflectFun] using h 0,
    by simpa [aut, exaReflectEquiv, exaReflectFun] using h 1,
    by simpa [aut, exaReflectEquiv, exaReflectFun] using h 2⟩

private lemma exaEig_two_algebra {a b c μ : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hμ_ge : (14 : ℝ) / 5 ≤ μ) (hb_eq : b + a = μ * a) (hrow1 : 2 * a + b + c = μ * b)
    (hc_eq : 2 * b = μ * c) (hnorm : 4 * a ^ 2 + 2 * b ^ 2 + c ^ 2 = 1) :
    a ^ 2 < 1 / 10 ∧ 1 / 4 < b ^ 2 := by
  have hb' : b = (μ - 1) * a := by linarith only [hb_eq]
  have hpoly_a : (μ ^ 3 - 2 * μ ^ 2 - 3 * μ + 2) * a = 0 := by
    calc (μ ^ 3 - 2 * μ ^ 2 - 3 * μ + 2) * a
        = (μ ^ 2 - μ - 2) * ((μ - 1) * a) - 2 * μ * a := by ring
      _ = μ ^ 2 * b - (2 * μ * a + μ * b + 2 * b) := by rw [← hb']; ring
      _ = μ * (μ * b - (2 * a + b + c)) := by rw [hc_eq]; ring
      _ = 0 := by rw [hrow1, sub_self, mul_zero]
  have hpoly : μ ^ 3 - 2 * μ ^ 2 - 3 * μ + 2 = 0 :=
    (mul_eq_zero.mp hpoly_a).resolve_right ha.ne'
  have hμ_lt3 : μ < 3 := by
    have hfac : (3 - μ) * (μ ^ 2 + μ) = 2 := by linear_combination -hpoly
    nlinarith only [hμ_ge, hfac]
  have hb_ge : 9 / 5 * a ≤ b := by nlinarith only [ha, hμ_ge, hb']
  have hc_gt : 6 / 5 * a < c := by nlinarith only [hb_ge, hc, hμ_lt3, hc_eq]
  have hc_le : c ≤ 5 / 7 * b := by nlinarith only [hc, hμ_ge, hc_eq]
  have hb2 : 81 / 25 * a ^ 2 ≤ b ^ 2 := by nlinarith only [ha, hb_ge]
  have hc2 : 36 / 25 * a ^ 2 < c ^ 2 := by nlinarith only [ha, hc, hc_gt]
  have ha2' : a ^ 2 ≤ 25 / 81 * b ^ 2 := by nlinarith only [ha, hb, hb_ge]
  have hc2' : c ^ 2 ≤ 25 / 49 * b ^ 2 := by nlinarith only [hb, hc, hc_le]
  exact ⟨by linarith only [hnorm, hb2, hc2],
    by linarith only [hnorm, ha2', hc2', sq_pos_of_pos hb]⟩

private lemma exaEig_one_algebra {x y z w lam : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hw : 0 < w) (hlam_ge : (3 : ℝ) ≤ lam) (hrow0 : y + z + x = lam * x)
    (hrow1 : x + z + y + w = lam * y) (hrow2 : x + y = lam * z) (hrow4 : 2 * y = lam * w)
    (hnorm : 2 * x ^ 2 + 2 * y ^ 2 + 2 * z ^ 2 + w ^ 2 = 1) :
    1 / 10 < x ^ 2 ∧ y ^ 2 < 1 / 4 := by
  have hlam_pos : 0 < lam := by linarith only [hlam_ge]
  have hy_eq : (lam + 1) * y = (lam ^ 2 - lam - 1) * x :=
    calc (lam + 1) * y = lam * y + (x + y) - x := by ring
      _ = lam * (y + z + x) - (lam + 1) * x := by rw [hrow2]; ring
      _ = (lam ^ 2 - lam - 1) * x := by rw [hrow0]; ring
  have hzx_eq : (lam + 1) * z = lam * x := by
    have h1 : lam * ((lam + 1) * z) = lam * (lam * x) :=
      calc lam * ((lam + 1) * z) = (lam + 1) * (lam * z) := by ring
        _ = (lam + 1) * (x + y) := by rw [← hrow2]
        _ = (lam + 1) * x + (lam ^ 2 - lam - 1) * x := by linear_combination hy_eq
        _ = lam * (lam * x) := by ring
    exact mul_left_cancel₀ hlam_pos.ne' h1
  have hxy : (2 * lam ^ 2 + lam) * x = (lam ^ 3 - 3 * lam - 2) * y :=
    calc (2 * lam ^ 2 + lam) * x = lam * (lam + 1) * x + lam * ((lam + 1) * z) := by
          rw [hzx_eq]; ring
      _ = lam * (lam + 1) * (x + z + y + w) - lam * (lam + 1) * y -
            (lam + 1) * (lam * w) := by ring
      _ = (lam ^ 3 - 3 * lam - 2) * y := by rw [hrow1, ← hrow4]; ring
  have hpoly_x : (lam + 1) * (lam ^ 4 - 2 * lam ^ 3 - 4 * lam ^ 2 + 2 * lam + 2) * x = 0 :=
    calc (lam + 1) * (lam ^ 4 - 2 * lam ^ 3 - 4 * lam ^ 2 + 2 * lam + 2) * x
        = (lam ^ 3 - 3 * lam - 2) * ((lam ^ 2 - lam - 1) * x) -
            (lam + 1) * ((2 * lam ^ 2 + lam) * x) := by ring
      _ = 0 := by rw [← hy_eq, hxy]; ring
  have hpoly : lam ^ 4 - 2 * lam ^ 3 - 4 * lam ^ 2 + 2 * lam + 2 = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp hpoly_x).resolve_right hx.ne')).resolve_left
      (by linarith only [hlam_ge])
  have hlam_le : lam ≤ 97 / 32 := by
    let t := lam - 3
    have ht0 : 0 ≤ t := sub_nonneg.mpr hlam_ge
    have ht_poly : t ^ 4 + 10 * t ^ 3 + 32 * t ^ 2 + 32 * t = 1 := by
      simp only [t]; linear_combination hpoly
    linarith only [show 32 * t ≤ 1 by nlinarith only [ht0, ht_poly]]
  have hy_le : y ≤ 4 / 3 * x := by
    have h1 : lam ^ 2 - lam - 1 ≤ 16 / 3 := by nlinarith only [hlam_ge, hlam_le]
    nlinarith only [hy, hx, hlam_ge, hy_eq, h1]
  have hz_le : z ≤ 4 / 5 * x := by nlinarith only [hz, hx, hlam_ge, hlam_le, hzx_eq]
  have hw_le : w ≤ 9 / 10 * x := by nlinarith only [hw, hlam_ge, hrow4, hy_le]
  have hz_ge_y : 5 / 9 * y ≤ z := by nlinarith only [hz, hx, hy, hlam_ge, hlam_le, hy_le, hzx_eq]
  have hw_ge_y : 5 / 8 * y ≤ w := by nlinarith only [hw, hlam_le, hrow4]
  have hy2 : y ^ 2 ≤ 16 / 9 * x ^ 2 := by nlinarith only [hx, hy, hy_le]
  have hz2 : z ^ 2 ≤ 16 / 25 * x ^ 2 := by nlinarith only [hx, hz, hz_le]
  have hw2 : w ^ 2 ≤ 81 / 100 * x ^ 2 := by nlinarith only [hx, hw, hw_le]
  have hx2' : 9 / 16 * y ^ 2 ≤ x ^ 2 := by nlinarith only [hx, hy, hy_le]
  have hz2' : 25 / 81 * y ^ 2 ≤ z ^ 2 := by nlinarith only [hz, hy, hz_ge_y]
  have hw2' : 25 / 64 * y ^ 2 ≤ w ^ 2 := by nlinarith only [hw, hy, hw_ge_y]
  exact ⟨by linarith only [hnorm, hy2, hz2, hw2, sq_pos_of_pos hx],
    by linarith only [hnorm, hx2', hz2', hw2', sq_pos_of_pos hy]⟩

private lemma exaEig_two_bounds :
    eigenvectorCentrality exaEigComplex 2 5 ^ 2 < 1 / 10 ∧
      1 / 4 < eigenvectorCentrality exaEigComplex 2 3 ^ 2 := by
  classical
  have hconn := isPUpperConnected_exaEigComplex_two
  have hne := pUpperAdjGraph_exaEigComplex_two_ne_bot
  have hu_pos := eigenvectorCentrality_pos exaEigComplex 2 hconn hne
  have hnorm := dotProduct_eigenvectorCentrality_self exaEigComplex 2 hconn hne
  have heig := mulVec_eigenvectorCentrality exaEigComplex 2 hconn hne
  rw [pAdjacencyMatrix_exaEigComplex_two, exaEigMatA1_def] at heig
  obtain ⟨hu20, hu50, hu60, hu31⟩ := exaEig_u_symm
  have hr0 := congrFun heig 0; have hr1 := congrFun heig 1; have hr4 := congrFun heig 4
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_seven, Matrix.of_apply, Pi.smul_apply,
    smul_eq_mul, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Matrix.cons_val] at hr0 hr1 hr4
  simp only [dotProduct, Fin.sum_univ_seven, Fin.isValue] at hnorm
  have hμ_ge : (14 : ℝ) / 5 ≤ (pUpperAdjGraph exaEigComplex 2).adjSpectralRadius := by
    let w : Fin 7 → ℝ := ![5, 9, 5, 9, 6, 5, 5]
    have hw_ne : w ≠ 0 := fun h0 ↦ by have := congrFun h0 0; norm_num [w] at this
    refine (pUpperAdjGraph exaEigComplex 2).le_adjSpectralRadius_of_dotProduct_mulVec hw_ne ?_
    have hmat : (pUpperAdjGraph exaEigComplex 2).adjMatrix ℝ = exaEigMatA1 := by
      simpa only [pAdjacencyMatrix_eq_adjMatrix] using pAdjacencyMatrix_exaEigComplex_two
    rw [hmat, exaEigMatA1_def]
    simp [w, Matrix.mulVec, dotProduct, Fin.sum_univ_seven, Matrix.of_apply]; norm_num
  rw [hu20] at hr0; rw [hu20, hu31] at hr1; rw [hu31] at hr4; rw [hu20, hu50, hu60, hu31] at hnorm
  have halg := exaEig_two_algebra (hu_pos 0) (hu_pos 1) (hu_pos 4) hμ_ge
    (by linarith only [hr0]) (by linarith only [hr1]) (by linarith only [hr4])
    (by linarith only [hnorm])
  exact ⟨by rw [hu50]; exact halg.1, by rw [hu31]; exact halg.2⟩

private lemma exaEig_one_bounds :
    1 / 10 < eigenvectorCentrality exaEigComplex 1 5 ^ 2 ∧
      eigenvectorCentrality exaEigComplex 1 3 ^ 2 < 1 / 4 := by
  classical
  have hconn := isPUpperConnected_exaEigComplex_one
  have hne := pUpperAdjGraph_exaEigComplex_one_ne_bot
  have hv_pos := eigenvectorCentrality_pos exaEigComplex 1 hconn hne
  have hnorm := dotProduct_eigenvectorCentrality_self exaEigComplex 1 hconn hne
  have heig := mulVec_eigenvectorCentrality exaEigComplex 1 hconn hne
  rw [pAdjacencyMatrix_exaEigComplex_one, exaEigMatA2_def] at heig
  obtain ⟨hv50, hv31, hv62⟩ := exaEig_v_symm
  have hr0 := congrFun heig 0; have hr1 := congrFun heig 1
  have hr2 := congrFun heig 2; have hr4 := congrFun heig 4
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_seven, Matrix.of_apply, Pi.smul_apply,
    smul_eq_mul, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Matrix.cons_val]
    at hr0 hr1 hr2 hr4
  simp only [dotProduct, Fin.sum_univ_seven, Fin.isValue] at hnorm
  have hlam_ge : (3 : ℝ) ≤ (pUpperAdjGraph exaEigComplex 1).adjSpectralRadius := by
    let c : Fin 7 → ℝ := ![4, 5, 3, 5, 3, 4, 3]
    have hc_ne : c ≠ 0 := fun h0 ↦ by have := congrFun h0 0; norm_num [c] at this
    refine (pUpperAdjGraph exaEigComplex 1).le_adjSpectralRadius_of_dotProduct_mulVec hc_ne ?_
    have hmat : (pUpperAdjGraph exaEigComplex 1).adjMatrix ℝ = exaEigMatA2 := by
      simpa only [pAdjacencyMatrix_eq_adjMatrix] using pAdjacencyMatrix_exaEigComplex_one
    rw [hmat, exaEigMatA2_def]
    simp [c, Matrix.mulVec, dotProduct, Fin.sum_univ_seven, Matrix.of_apply]; norm_num
  rw [hv50] at hr0; rw [hv31] at hr1 hr4; rw [hv50, hv31, hv62] at hnorm
  have halg := exaEig_one_algebra (hv_pos 0) (hv_pos 1) (hv_pos 2) (hv_pos 4) hlam_ge
    (by linarith only [hr0]) (by linarith only [hr1]) (by linarith only [hr2])
    (by linarith only [hr4]) (by linarith only [hnorm])
  exact ⟨by rw [hv50]; exact halg.1, by rw [hv31]; exact halg.2⟩

/-- Eigenvector centrality reversal (`\label{Exa: eigenvector centrality}`, `main.tex:969–1053`):
for vertex `5` (`σ₆`), `c_6^{E^2} < c_6^{E^1}`. -/
theorem exaEigComplex_eigenvectorCentrality_five_lt :
    eigenvectorCentrality exaEigComplex 2 5 < eigenvectorCentrality exaEigComplex 1 5 :=
  (sq_lt_sq₀ (eigenvectorCentrality_nonneg exaEigComplex 2 5)
    (eigenvectorCentrality_nonneg exaEigComplex 1 5)).mp
    (exaEig_two_bounds.1.trans exaEig_one_bounds.1)

/-- Eigenvector centrality reversal (`\label{Exa: eigenvector centrality}`, `main.tex:969–1053`):
for vertex `3` (`σ₄`), `c_4^{E^1} < c_4^{E^2}`. -/
theorem exaEigComplex_eigenvectorCentrality_three_lt :
    eigenvectorCentrality exaEigComplex 1 3 < eigenvectorCentrality exaEigComplex 2 3 :=
  (sq_lt_sq₀ (eigenvectorCentrality_nonneg exaEigComplex 1 3)
    (eigenvectorCentrality_nonneg exaEigComplex 2 3)).mp
    (exaEig_one_bounds.2.trans exaEig_two_bounds.2)

/-- Eigenvector centrality reversal (`\label{Exa: eigenvector centrality}`,
`main.tex:970–971, 1052`): in the `2`-upper connected complex `exaEigComplex`, there exist vertices
`σ, σ'` reversing the `1`- vs `2`-eigenvector centrality inequality (`σ = 5` and `σ' = 3`). -/
theorem exaEigComplex_eigenvectorCentrality_witness :
    ∃ σ σ' : Fin 7,
      eigenvectorCentrality exaEigComplex 2 σ < eigenvectorCentrality exaEigComplex 1 σ ∧
        eigenvectorCentrality exaEigComplex 1 σ' < eigenvectorCentrality exaEigComplex 2 σ' :=
  ⟨5, 3, exaEigComplex_eigenvectorCentrality_five_lt,
    exaEigComplex_eigenvectorCentrality_three_lt⟩

end Example419

end Papers.arxiv_2408_09788
