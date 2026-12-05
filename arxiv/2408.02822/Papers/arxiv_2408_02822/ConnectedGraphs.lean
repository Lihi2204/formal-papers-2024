module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bryce Alan Christopherson, Jack Baretz,
   "When do the Kahn-Kalai Bounds Provide Nontrivial Information?", arXiv:2408.02822,
   https://arxiv.org/abs/2408.02822, DOI: https://doi.org/10.1186/s13660-025-03272-z. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted from Bryce Alan Christopherson and Jack Baretz, "When do the Kahn-Kalai Bounds Provide
Nontrivial Information?", arXiv:2408.02822 (https://arxiv.org/abs/2408.02822), J. Inequal. Appl.
2025, 23 (2025), https://doi.org/10.1186/s13660-025-03272-z. Copyright (c) 2024-2025 Bryce Alan
Christopherson and Jack Baretz. Licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0): https://creativecommons.org/licenses/by/4.0/ (legal code:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5,
Disclaimer of Warranties). Modifications: AI-generated Lean 4 formalization adapted from the
source paper; no endorsement by the original authors or licensor is implied.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2408_02822.CoveringDimension
public import Papers.arxiv_2408_02822.PositiveCases

import PaperLib.Combinatorics.LabeledTree.Cayley

/-!
# Connected Spanning Subgraph Families, Covering Dimension, and Threshold Width

Formalization of the covering-dimension sufficient condition for asymptotically perfect Kahn–Kalai
bounds, the connected spanning subgraph property $\mathcal{F}_n$ of the complete graph $K_n$ on
$\mathrm{Fin}\,n$, its exact minimal-element structure (spanning trees enumerated by Cayley's
formula $n^{n - 2}$ and width $\ell(\mathcal{F}_n) = n - 1$), its exact covering dimension
$\mathrm{dim}(\mathcal{F}_n) = n - 1$, the resulting failure of the covering-dimension sufficient
condition on $\mathcal{F}_n$, the algebraic tree-count limit and direct probabilistic proof of
`BooleanFunction.ProvidesPerfectInfo` for $\mathcal{F}_{n + 3}$, and joint intended-domain
inhabitation of all main hypotheses of Christopherson and Baretz (`arXiv:2408.02822`).

## Main declarations

- `BooleanFunction.providesPerfectInfo_of_logb_ellParam_isLittleO_coveringDim`
- `BooleanFunction.spanningGraph`, `BooleanFunction.spanningGraph_adj`,
  `BooleanFunction.mkGraphEdge`, `BooleanFunction.spanningGraphOrderIso`,
  `BooleanFunction.card_spanningGraphOrderIso_symm`,
  `BooleanFunction.card_spanningGraphOrderIso_symm_of_isTree`
- `BooleanFunction.connectedSpanningFamily`, `BooleanFunction.connectedKnFamily`,
  `BooleanFunction.isUpperSet_connectedSpanningFamily`,
  `BooleanFunction.isNontrivialUpperSet_connectedSpanningFamily`,
  `BooleanFunction.isNontrivialUpperSet_connectedKnFamily`
- `BooleanFunction.mem_minimalElements_connectedSpanningFamily_iff`,
  `BooleanFunction.card_minimalElements_connectedSpanningFamily`,
  `BooleanFunction.card_minimalElements_connectedKnFamily`,
  `BooleanFunction.maxMinimalCard_connectedSpanningFamily`,
  `BooleanFunction.maxMinimalCard_connectedKnFamily`,
  `BooleanFunction.ellParam_connectedKnFamily`,
  `BooleanFunction.tendsto_ellParam_connectedKnFamily`
- `BooleanFunction.connected_spanningGraph_univ_sdiff`,
  `BooleanFunction.coveringDim_connectedSpanningFamily`,
  `BooleanFunction.coveringDim_connectedKnFamily`,
  `BooleanFunction.coveringDim_connectedKnFamily_lt_tree_count`,
  `BooleanFunction.coveringDim_connectedKnFamily_ne_tree_count`,
  `BooleanFunction.not_logb_ellParam_isLittleO_coveringDim_connectedKnFamily`
- `BooleanFunction.tendsto_logb_div_two_mul_tree_count_rpow_zero`,
  `BooleanFunction.tendsto_logb_ellParam_div_minimalElements_connectedKnFamily_zero`,
  `BooleanFunction.one_sub_pBiasedMeasure_connectedKnFamily_le`,
  `BooleanFunction.tendsto_expectationThreshold_mul_logb_connectedKnFamily_zero`,
  `BooleanFunction.logb_ellParam_isLittleO_inv_expectationThreshold_connectedKnFamily`,
  `BooleanFunction.providesPerfectInfo_connectedKnFamily`,
  `BooleanFunction.providesNontrivialInfo_connectedKnFamily`,
  `BooleanFunction.connectedKnFamily_satisfies_main_hypotheses`

## Source correspondence

- `newmain.tex`, Section 1, second remark (line 116):
  unboundedness of $\ell(\mathcal{F}_n)$ for the family of edge subsets of $K_n$ inducing
  connected spanning subgraphs (`ellParam_connectedKnFamily`,
  `tendsto_ellParam_connectedKnFamily`).
- `newmain.tex`, Section 5, first remark (line 249):
  sufficient condition $\log_2 \ell(\mathcal{F}_n) =
  o\bigl((2\,\mathrm{dim}\,\mathcal{F}_n)^{1/\ell(\mathcal{F}_n)}\bigr)$ for asymptotically perfect
  information (`providesPerfectInfo_of_logb_ellParam_isLittleO_coveringDim`).
- `newmain.tex`, Section 5, connected spanning subgraph example
  (lines 252–254): spanning-graph carrier and order isomorphism (`spanningGraph`,
  `spanningGraphOrderIso`), connected spanning subgraph property (`connectedSpanningFamily`,
  `connectedKnFamily`), minimal elements and Cayley count
  (`mem_minimalElements_connectedSpanningFamily_iff`, `card_minimalElements_connectedKnFamily`,
  `ellParam_connectedKnFamily`), exact covering dimension and comparison with $n^{n - 2}$
  (`coveringDim_connectedKnFamily`, `coveringDim_connectedKnFamily_lt_tree_count`,
  `not_logb_ellParam_isLittleO_coveringDim_connectedKnFamily`), algebraic tree-count limit
  (`tendsto_logb_div_two_mul_tree_count_rpow_zero`,
  `tendsto_logb_ellParam_div_minimalElements_connectedKnFamily_zero`), and asymptotically perfect
  Kahn–Kalai bounds (`one_sub_pBiasedMeasure_connectedKnFamily_le`,
  `providesPerfectInfo_connectedKnFamily`, `providesNontrivialInfo_connectedKnFamily`).
- Joint intended-domain non-vacuity of the main hypothesis bundle across Sections 1–5:
  `connectedKnFamily_satisfies_main_hypotheses`.

## Formalization Notes

- In the connected-subgraph example of Section 5 (lines 252–254), for the family $\mathcal{F}_n$
  of edge subsets of $K_n$ whose spanning subgraphs on $\mathrm{Fin}\,n$ are connected
  (`BooleanFunction.connectedKnFamily`), the minimal elements are the $n^{n - 2}$ labeled spanning
  trees (`BooleanFunction.mem_minimalElements_connectedSpanningFamily_iff`,
  `BooleanFunction.card_minimalElements_connectedKnFamily`), so $|(\mathcal{F}_n)_0| = n^{n - 2}$
  for $n \ge 1$ and $\ell(\mathcal{F}_n) = n - 1$ for $n \ge 3$
  (`BooleanFunction.ellParam_connectedKnFamily`). However, the covering dimension is
  $\mathrm{dim}(\mathcal{F}_n) = n - 1$ for $n \ge 2$
  (`BooleanFunction.coveringDim_connectedKnFamily`), witnessed from above by the star cover of
  $n - 1$ singleton edges at any fixed vertex and from below by the $(n - 1)$-edge-connectivity of
  $K_n$ (`BooleanFunction.connected_spanningGraph_univ_sdiff`), rather than $n^{n - 2}$
  (`BooleanFunction.coveringDim_connectedKnFamily_lt_tree_count` for $n \ge 3$). Consequently,
  $(2\,\mathrm{dim}\,\mathcal{F}_n)^{1/\ell(\mathcal{F}_n)} = (2(n - 1))^{1/(n - 1)} \le 4$ remains
  bounded while $\log_2 \ell(\mathcal{F}_n) = \log_2(n - 1) \to \infty$, so the sufficient
  condition
  $\log_2 \ell(\mathcal{F}_n) \ll (2\,\mathrm{dim}\,\mathcal{F}_n)^{1/\ell(\mathcal{F}_n)}$
  fails on $\mathcal{F}_n$
  (`BooleanFunction.not_logb_ellParam_isLittleO_coveringDim_connectedKnFamily`). Both the algebraic
  limit $\lim_{n \to \infty} \frac{\log_2(n - 1)}{(2 n^{n - 2})^{1/(n - 1)}} = 0$ obtained upon
  replacing $\mathrm{dim}(\mathcal{F}_n)$ by $|(\mathcal{F}_n)_0| = n^{n - 2}$
  (`BooleanFunction.tendsto_logb_div_two_mul_tree_count_rpow_zero`) and the qualitative conclusion
  `BooleanFunction.ProvidesPerfectInfo K (fun n ↦ connectedKnFamily (n + 3))`
  (`BooleanFunction.providesPerfectInfo_connectedKnFamily`) nevertheless hold.
-/

@[expose] public section
noncomputable section

namespace BooleanFunction

/-! ### Covering-Dimension Sufficient Condition for Asymptotically Perfect Information -/

section CoveringDimPerfectInfo

private lemma tendsto_kahnKalaiBound_zero_of_mul_logb_zero.{u} (K : ℝ)
    {X : ℕ → Type u} [∀ n, Fintype (X n)] {ℱ : ∀ n, Set (Finset (X n))}
    (hMul : Filter.Tendsto
      (fun n ↦ expectationThreshold (ℱ n) * Real.logb 2 (ellParam (ℱ n) : ℝ))
      Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n ↦ kahnKalaiBound K (ℱ n)) Filter.atTop (nhds 0) := by
  have hCMul := hMul.const_mul K
  rw [mul_zero] at hCMul
  exact hCMul.congr fun n ↦ by rw [kahnKalaiBound_def, mul_assoc]

private lemma providesPerfectInfo_of_tendsto_mul_logb_zero.{u} (K : ℝ)
    {X : ℕ → Type u} [∀ n, Fintype (X n)] {ℱ : ∀ n, Set (Finset (X n))}
    (hℱ : ∀ n, IsNontrivialUpperSet (ℱ n))
    (hMul : Filter.Tendsto
      (fun n ↦ expectationThreshold (ℱ n) * Real.logb 2 (ellParam (ℱ n) : ℝ))
      Filter.atTop (nhds 0)) :
    ProvidesPerfectInfo K ℱ := by
  have hq : Filter.Tendsto (fun n ↦ expectationThreshold (ℱ n)) Filter.atTop (nhds 0) :=
    squeeze_zero (fun n ↦ (expectationThreshold_pos (hℱ n)).le)
      (fun n ↦ le_mul_of_one_le_right (expectationThreshold_pos (hℱ n)).le
        (one_le_logb_two_ellParam (ℱ n))) hMul
  rw [providesPerfectInfo_def]
  simpa only [sub_zero, kahnKalaiWidth_def] using
    (tendsto_kahnKalaiBound_zero_of_mul_logb_zero K hMul).sub hq

/-- For any real constant $K$ and any sequence of nontrivial upper sets $\mathcal{F}_n$, if
$\log_2 \ell(\mathcal{F}_n) =
o\bigl((2\,\mathrm{dim}(\mathcal{F}_n))^{1/\ell(\mathcal{F}_n)}\bigr)$ as $n \to \infty$, then the
Kahn–Kalai bounds with constant $K$ provide asymptotically perfect information. -/
theorem providesPerfectInfo_of_logb_ellParam_isLittleO_coveringDim.{u} (K : ℝ)
    {X : ℕ → Type u} [∀ n, Fintype (X n)] {ℱ : ∀ n, Set (Finset (X n))}
    (hℱ : ∀ n, IsNontrivialUpperSet (ℱ n))
    (hLittleO : Asymptotics.IsLittleO Filter.atTop
      (fun n ↦ Real.logb 2 (ellParam (ℱ n) : ℝ))
      (fun n ↦ (2 * (coveringDim (ℱ n) : ℝ)) ^ (1 / (ellParam (ℱ n) : ℝ)))) :
    ProvidesPerfectInfo K ℱ := by
  have hInvLittleO := logb_ellParam_isLittleO_inv_expectationThreshold_of_coveringDim hℱ hLittleO
  have hInvNe : ∀ n, 1 / expectationThreshold (ℱ n) ≠ 0 :=
    fun n ↦ one_div_ne_zero (expectationThreshold_pos (hℱ n)).ne'
  have hRatio := (Asymptotics.isLittleO_iff_tendsto
    fun n hZero ↦ absurd hZero (hInvNe n)).mp hInvLittleO
  refine providesPerfectInfo_of_tendsto_mul_logb_zero K hℱ (hRatio.congr fun n ↦ ?_)
  rw [one_div, div_inv_eq_mul, mul_comm]

end CoveringDimPerfectInfo

/-! ### Spanning Simple Graphs and the Connected Spanning Subgraph Family -/

section SpanningGraphCarrier

/-- The spanning simple graph on vertex type $V$ determined by a finite set of undirected edges
$E \subseteq \binom{V}{2}$. -/
def spanningGraph {V : Type*} (E : Finset (GraphEdge V)) : SimpleGraph V where
  Adj u v := ∃ e ∈ E, (e : Sym2 V) = s(u, v)
  symm := ⟨fun _ _ ⟨e, he, hEq⟩ ↦ ⟨e, he, by rwa [Sym2.eq_swap]⟩⟩
  loopless := ⟨fun _ ⟨e, _, hEq⟩ ↦ e.2 (hEq ▸ Sym2.mk_isDiag_iff.mpr rfl)⟩
/-- Definitional unfolding of adjacency in `BooleanFunction.spanningGraph`. -/
lemma spanningGraph_def {V : Type*} (E : Finset (GraphEdge V)) (u v : V) :
    (spanningGraph E).Adj u v ↔ ∃ e ∈ E, (e : Sym2 V) = s(u, v) := Iff.rfl
@[simp, grind =] lemma spanningGraph_adj {V : Type*} {E : Finset (GraphEdge V)} {u v : V} :
    (spanningGraph E).Adj u v ↔ ∃ e ∈ E, (e : Sym2 V) = s(u, v) := Iff.rfl
/-- An undirected edge $e$ lies in $E$ if and only if its underlying pair belongs to the edge set
of `BooleanFunction.spanningGraph E`. -/
@[simp, grind =] lemma mem_edgeSet_spanningGraph_iff {V : Type*} {E : Finset (GraphEdge V)}
    {e : GraphEdge V} : (e : Sym2 V) ∈ (spanningGraph E).edgeSet ↔ e ∈ E := by
  induction hk : (e : Sym2 V) using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeSet, spanningGraph_adj]
    exact ⟨fun ⟨e', he', hEq⟩ ↦ Subtype.ext (hk.trans hEq.symm) ▸ he', fun he ↦ ⟨e, he, hk⟩⟩
/-- Monotonicity of `BooleanFunction.spanningGraph` with respect to edge-set inclusion. -/
lemma spanningGraph_mono {V : Type*} {E₁ E₂ : Finset (GraphEdge V)} (h : E₁ ⊆ E₂) :
    spanningGraph E₁ ≤ spanningGraph E₂ := fun _ _ ⟨e, he, hEq⟩ ↦ ⟨e, h he, hEq⟩
@[simp, grind =] lemma spanningGraph_empty (V : Type*) :
    spanningGraph (∅ : Finset (GraphEdge V)) = ⊥ := by ext u v; simp
@[simp, grind =] lemma spanningGraph_univ (V : Type*) [Fintype V] [DecidableEq V] :
    spanningGraph (Finset.univ : Finset (GraphEdge V)) = ⊤ := by
  ext u v; simp only [spanningGraph_adj, SimpleGraph.top_adj]
  exact ⟨fun ⟨e, _, hEq⟩ huv ↦ e.2 (hEq ▸ Sym2.mk_isDiag_iff.mpr huv),
    fun huv ↦ ⟨⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr huv⟩, Finset.mem_univ _, rfl⟩⟩

/-- The undirected edge $\{u, v\} \in \binom{V}{2}$ formed by two distinct vertices $u \ne v$. -/
def mkGraphEdge {V : Type*} {u v : V} (h : u ≠ v) : GraphEdge V :=
  ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr h⟩
/-- Definitional unfolding of `BooleanFunction.mkGraphEdge`. -/
lemma mkGraphEdge_def {V : Type*} {u v : V} (h : u ≠ v) :
    mkGraphEdge h = ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr h⟩ := rfl
@[simp, grind =] lemma coe_mkGraphEdge {V : Type*} {u v : V} (h : u ≠ v) :
    (mkGraphEdge h : Sym2 V) = s(u, v) := rfl
/-- Symmetry of `BooleanFunction.mkGraphEdge` under swapping its endpoints. -/
lemma mkGraphEdge_symm {V : Type*} {u v : V} (h : u ≠ v) :
    mkGraphEdge h.symm = mkGraphEdge h := Subtype.ext Sym2.eq_swap
@[simp, grind =] lemma mkGraphEdge_mem_iff_adj {V : Type*} {E : Finset (GraphEdge V)} {u v : V}
    (h : u ≠ v) : mkGraphEdge h ∈ E ↔ (spanningGraph E).Adj u v := by
  rw [← mem_edgeSet_spanningGraph_iff, coe_mkGraphEdge, SimpleGraph.mem_edgeSet]

/-- Order isomorphism between finite edge subsets $E \subseteq \binom{V}{2}$ and simple graphs on a
finite vertex type $V$. -/
def spanningGraphOrderIso {V : Type*} [Fintype V] : Finset (GraphEdge V) ≃o SimpleGraph V where
  toFun := spanningGraph
  invFun G := by
    classical exact Finset.univ.filter fun e : GraphEdge V ↦ (e : Sym2 V) ∈ G.edgeSet
  left_inv E := by
    ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_edgeSet_spanningGraph_iff]
  right_inv G := by
    ext u v; simp only [spanningGraph_adj, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨e, he, hEq⟩ ↦ G.mem_edgeSet.mp (hEq ▸ he), fun huv ↦
      ⟨⟨s(u, v), G.not_isDiag_of_mem_edgeSet (G.mem_edgeSet.mpr huv)⟩, G.mem_edgeSet.mpr huv, rfl⟩⟩
  map_rel_iff' := @fun E₁ E₂ ↦ ⟨fun hLe e he₁ ↦ by
    rw [← mem_edgeSet_spanningGraph_iff] at he₁ ⊢; exact SimpleGraph.edgeSet_mono hLe he₁,
    spanningGraph_mono⟩
@[simp, grind =] lemma spanningGraphOrderIso_apply {V : Type*} [Fintype V]
    (E : Finset (GraphEdge V)) : spanningGraphOrderIso E = spanningGraph E := rfl
@[simp, grind =] lemma mem_spanningGraphOrderIso_symm_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} {e : GraphEdge V} :
    e ∈ spanningGraphOrderIso.symm G ↔ (e : Sym2 V) ∈ G.edgeSet := by
  change e ∈ (by classical exact Finset.univ.filter fun e' : GraphEdge V ↦
    (e' : Sym2 V) ∈ G.edgeSet) ↔ (e : Sym2 V) ∈ G.edgeSet
  classical simp

/-- The inverse of `BooleanFunction.spanningGraphOrderIso` preserves edge cardinality:
$|(\mathrm{spanningGraphOrderIso}^{-1}(G))| = |E(G)|$. -/
theorem card_spanningGraphOrderIso_symm {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] : (spanningGraphOrderIso.symm G).card = G.edgeFinset.card := by
  refine Finset.card_bij (fun (e : GraphEdge V) _ ↦ (e : Sym2 V))
    (fun e he ↦ SimpleGraph.mem_edgeFinset.mpr (mem_spanningGraphOrderIso_symm_iff.mp he))
    (fun _ _ _ _ hEq ↦ Subtype.ext hEq) fun s hs ↦ ?_
  have hsSet : s ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp hs
  exact ⟨⟨s, G.not_isDiag_of_mem_edgeSet hsSet⟩, mem_spanningGraphOrderIso_symm_iff.mpr hsSet, rfl⟩

/-- Every spanning tree on a finite vertex type $V$ corresponds under
`BooleanFunction.spanningGraphOrderIso` to an edge set of cardinality $|V| - 1$. -/
theorem card_spanningGraphOrderIso_symm_of_isTree {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.IsTree) :
    (spanningGraphOrderIso.symm G).card = Fintype.card V - 1 := by
  classical rw [card_spanningGraphOrderIso_symm G]; have hCard := hG.card_edgeFinset; omega

/-- The monotone graph property of edge subsets $E \subseteq \binom{V}{2}$ whose spanning simple
graph on $V$ is connected. -/
def connectedSpanningFamily (V : Type*) : Set (Finset (GraphEdge V)) :=
  {E | (spanningGraph E).Connected}
/-- Definitional unfolding of `BooleanFunction.connectedSpanningFamily`. -/
lemma connectedSpanningFamily_def (V : Type*) :
    connectedSpanningFamily V = {E | (spanningGraph E).Connected} := rfl
@[simp, grind =] lemma mem_connectedSpanningFamily_iff {V : Type*} {E : Finset (GraphEdge V)} :
    E ∈ connectedSpanningFamily V ↔ (spanningGraph E).Connected := Iff.rfl

/-- The connected spanning subgraph family $\mathcal{F}_n$ of the complete graph $K_n$ on
$\mathrm{Fin}\,n$. -/
def connectedKnFamily (n : ℕ) : Set (Finset (GraphEdge (Fin n))) :=
  connectedSpanningFamily (Fin n)
/-- Definitional unfolding of `BooleanFunction.connectedKnFamily`. -/
lemma connectedKnFamily_def (n : ℕ) :
    connectedKnFamily n = connectedSpanningFamily (Fin n) := rfl
@[simp, grind =] lemma mem_connectedKnFamily_iff {n : ℕ} {E : Finset (GraphEdge (Fin n))} :
    E ∈ connectedKnFamily n ↔ (spanningGraph E).Connected := Iff.rfl

/-- `BooleanFunction.connectedSpanningFamily V` is upward closed under edge addition for every
vertex type $V$. -/
theorem isUpperSet_connectedSpanningFamily (V : Type*) :
    IsUpperSet (connectedSpanningFamily V) :=
  fun _ _ hSub hConn ↦ hConn.mono (spanningGraph_mono hSub)

/-- On any finite vertex type $V$ with $|V| \ge 2$, `BooleanFunction.connectedSpanningFamily V` is
a nontrivial upper set. -/
theorem isNontrivialUpperSet_connectedSpanningFamily {V : Type*} [Fintype V] [DecidableEq V]
    (hV : 2 ≤ Fintype.card V) :
    IsNontrivialUpperSet (connectedSpanningFamily V) := by
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  refine (isNontrivialUpperSet_iff _).mpr ⟨isUpperSet_connectedSpanningFamily V, ?_, ?_⟩
  · intro hEmpty
    rw [mem_connectedSpanningFamily_iff, spanningGraph_empty] at hEmpty
    obtain ⟨u, v, huv⟩ := exists_pair_ne V
    exact huv (SimpleGraph.reachable_bot.mp (hEmpty u v))
  · rw [mem_connectedSpanningFamily_iff, spanningGraph_univ]
    exact SimpleGraph.connected_top

/-- For $n \ge 2$, the connected spanning subgraph family `BooleanFunction.connectedKnFamily n` of
$K_n$ is a nontrivial upper set. -/
theorem isNontrivialUpperSet_connectedKnFamily {n : ℕ} (hn : 2 ≤ n) :
    IsNontrivialUpperSet (connectedKnFamily n) := by
  rw [connectedKnFamily_def]
  exact isNontrivialUpperSet_connectedSpanningFamily (by simpa using hn)

end SpanningGraphCarrier

/-! ### Minimal Elements, Cayley's Tree Count, and Minimal-Element Width -/

section MinimalElementsAndTrees

/-- An edge set $E \subseteq \binom{V}{2}$ is a minimal element of
`BooleanFunction.connectedSpanningFamily V` if and only if `BooleanFunction.spanningGraph E` is a
spanning tree on $V$. -/
theorem mem_minimalElements_connectedSpanningFamily_iff {V : Type*} [Fintype V] [DecidableEq V]
    {E : Finset (GraphEdge V)} :
    E ∈ minimalElements (connectedSpanningFamily V) ↔ (spanningGraph E).IsTree := by
  rw [mem_minimalElements_iff]
  refine ⟨fun ⟨hConn, hMin⟩ ↦ ?_, fun hTree ↦ ⟨hTree.connected, fun T hTConn hSub ↦ ?_⟩⟩
  · obtain ⟨G, hGLe, hGTree⟩ := hConn.exists_isTree_le
    let E₀ : Finset (GraphEdge V) := spanningGraphOrderIso.symm G
    have hSpanE₀ : spanningGraph E₀ = G := spanningGraphOrderIso.apply_symm_apply G
    have hE₀Sub : E₀ ⊆ E := spanningGraphOrderIso.map_rel_iff.mp (hSpanE₀.trans_le hGLe)
    have hE₀Eq : E₀ = E :=
      hMin E₀ (mem_connectedSpanningFamily_iff.mpr (hSpanE₀ ▸ hGTree.connected)) hE₀Sub
    exact hE₀Eq ▸ hSpanE₀.symm ▸ hGTree
  · let _ : Nonempty V := hTree.connected.nonempty
    obtain ⟨G, hGLe, hGTree⟩ := hTConn.exists_isTree_le
    let E₀ : Finset (GraphEdge V) := spanningGraphOrderIso.symm G
    have hSpanE₀ : spanningGraph E₀ = G := spanningGraphOrderIso.apply_symm_apply G
    have hE₀Sub : E₀ ⊆ T := spanningGraphOrderIso.map_rel_iff.mp (hSpanE₀.trans_le hGLe)
    have hCardE₀ : E₀.card = Fintype.card V - 1 := card_spanningGraphOrderIso_symm_of_isTree hGTree
    have hCardE : E.card = Fintype.card V - 1 := by
      have hSymmE : spanningGraphOrderIso.symm (spanningGraph E) = E :=
        spanningGraphOrderIso.symm_apply_apply E
      exact hSymmE ▸ card_spanningGraphOrderIso_symm_of_isTree hTree
    exact Finset.eq_of_subset_of_card_le hSub
      (hCardE.trans_le (hCardE₀.symm.trans_le (Finset.card_le_card hE₀Sub)))

/-- By Cayley's labeled tree formula, on any finite nonempty vertex type $V$ the number of minimal
elements of `BooleanFunction.connectedSpanningFamily V` equals $|V|^{|V| - 2}$. -/
theorem card_minimalElements_connectedSpanningFamily {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] :
    (minimalElements (connectedSpanningFamily V)).card =
      (Fintype.card V) ^ (Fintype.card V - 2) := by
  let e : {E : Finset (GraphEdge V) // E ∈ minimalElements (connectedSpanningFamily V)} ≃
      {T : SimpleGraph V // T.IsTree} :=
    Equiv.subtypeEquiv spanningGraphOrderIso.toEquiv
      fun E ↦ mem_minimalElements_connectedSpanningFamily_iff
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr e,
    SimpleGraph.natCard_isTree V, Nat.card_eq_fintype_card]

/-- For $n \ge 1$, the connected spanning subgraph family $\mathcal{F}_n$ on $K_n$ has exactly
$n^{n - 2}$ minimal elements (the $n^{n - 2}$ labeled spanning trees of $K_n$). -/
theorem card_minimalElements_connectedKnFamily {n : ℕ} (hn : 1 ≤ n) :
    (minimalElements (connectedKnFamily n)).card = n ^ (n - 2) := by
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rw [connectedKnFamily_def, card_minimalElements_connectedSpanningFamily, Fintype.card_fin]

/-- On any finite nonempty vertex type $V$, every minimal element of
`BooleanFunction.connectedSpanningFamily V` has $|V| - 1$ edges, so
$\ell_0(\mathcal{F}) = |V| - 1$. -/
theorem maxMinimalCard_connectedSpanningFamily {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] :
    maxMinimalCard (connectedSpanningFamily V) = Fintype.card V - 1 := by
  have hCardEach : ∀ E ∈ minimalElements (connectedSpanningFamily V),
      E.card = Fintype.card V - 1 := fun E hE ↦ by
    have hTree := mem_minimalElements_connectedSpanningFamily_iff.mp hE
    have hSymm : spanningGraphOrderIso.symm (spanningGraph E) = E :=
      spanningGraphOrderIso.symm_apply_apply E
    exact hSymm ▸ card_spanningGraphOrderIso_symm_of_isTree hTree
  have hNe : (minimalElements (connectedSpanningFamily V)).Nonempty := by
    refine Finset.card_pos.mp ?_
    rw [card_minimalElements_connectedSpanningFamily]
    exact Nat.pos_of_ne_zero (pow_ne_zero _ Fintype.card_pos.ne')
  obtain ⟨E₀, hE₀⟩ := hNe
  rw [maxMinimalCard_def]
  exact le_antisymm (Finset.sup_le fun E hE ↦ (hCardEach E hE).le)
    ((hCardEach E₀ hE₀).symm.trans_le (Finset.le_sup (f := Finset.card) hE₀))

/-- For $n \ge 1$, the maximum minimal-element cardinality of
`BooleanFunction.connectedKnFamily n` is $\ell_0(\mathcal{F}_n) = n - 1$. -/
theorem maxMinimalCard_connectedKnFamily {n : ℕ} (hn : 1 ≤ n) :
    maxMinimalCard (connectedKnFamily n) = n - 1 := by
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rw [connectedKnFamily_def, maxMinimalCard_connectedSpanningFamily, Fintype.card_fin]

/-- For $n \ge 3$, the floored minimal-element width of `BooleanFunction.connectedKnFamily n` is
$\ell(\mathcal{F}_n) = n - 1$. -/
theorem ellParam_connectedKnFamily {n : ℕ} (hn : 3 ≤ n) :
    ellParam (connectedKnFamily n) = n - 1 := by
  rw [ellParam_def, maxMinimalCard_connectedKnFamily (by omega)]; omega

/-- The minimal-element width $\ell(\mathcal{F}_{n + 3}) = n + 2$ of the connected spanning
subgraph property on $K_{n + 3}$ diverges to $\infty$ as $n \to \infty$. -/
theorem tendsto_ellParam_connectedKnFamily :
    Filter.Tendsto (fun n ↦ ellParam (connectedKnFamily (n + 3))) Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop.mpr fun B ↦ Filter.eventually_atTop.mpr ⟨B, fun n hn ↦ ?_⟩
  rw [ellParam_connectedKnFamily (by omega)]; omega

end MinimalElementsAndTrees

/-! ### Exact Covering Dimension $\mathrm{dim}(\mathcal{F}_n) = n - 1$ and Counterexample -/

section CoveringDimensionConnected

/-- Deleting at most $|V| - 2$ edges from the complete graph on a finite nonempty vertex type $V$
leaves a connected spanning simple graph. -/
theorem connected_spanningGraph_univ_sdiff {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {F : Finset (GraphEdge V)} (hF : F.card ≤ Fintype.card V - 2) :
    (spanningGraph (Finset.univ \ F)).Connected := by
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  rcases eq_or_ne u v with rfl | huv
  · exact SimpleGraph.Reachable.refl u
  · let e₀ : GraphEdge V := mkGraphEdge huv
    by_cases he₀ : e₀ ∈ F
    · have hCard3 : 3 ≤ Fintype.card V := by
        have hPos : 1 ≤ F.card := Finset.card_pos.mpr ⟨e₀, he₀⟩; omega
      let F' : Finset (GraphEdge V) := F.erase e₀
      have hF'Card : F'.card ≤ Fintype.card V - 3 := by rw [Finset.card_erase_of_mem he₀]; omega
      let W : Finset V := (Finset.univ.erase u).erase v
      have hWCard : W.card = Fintype.card V - 2 := by
        have hvMem : v ∈ (Finset.univ : Finset V).erase u :=
          Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
        rw [Finset.card_erase_of_mem hvMem, Finset.card_erase_of_mem (Finset.mem_univ u),
          Finset.card_univ]; omega
      have hwNe : ∀ w : {w : V // w ∈ W}, u ≠ w.1 ∧ v ≠ w.1 := fun w ↦
        ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp w.2).2).1.symm,
          (Finset.mem_erase.mp w.2).1.symm⟩
      have hExistsGood : ∃ w : {w : V // w ∈ W},
          mkGraphEdge (hwNe w).1 ∉ F' ∧ mkGraphEdge (hwNe w).2 ∉ F' := by
        by_contra hAllBad; push Not at hAllBad
        have hBadEx : ∀ w : {w : V // w ∈ W}, ∃ e : {e : GraphEdge V // e ∈ F'},
            (e.1 : Sym2 V) = s(u, w.1) ∨ (e.1 : Sym2 V) = s(v, w.1) := fun w ↦ by
          by_cases h1 : mkGraphEdge (hwNe w).1 ∈ F'
          · exact ⟨⟨mkGraphEdge (hwNe w).1, h1⟩, Or.inl rfl⟩
          · exact ⟨⟨mkGraphEdge (hwNe w).2, hAllBad w h1⟩, Or.inr rfl⟩
        choose badEdge hBadSpec using hBadEx
        have hInj : Function.Injective badEdge := fun w₁ w₂ hEq ↦ by
          have hSymEq : ((badEdge w₁).1 : Sym2 V) = ((badEdge w₂).1 : Sym2 V) :=
            congrArg (fun x : {e : GraphEdge V // e ∈ F'} ↦ (x.1 : Sym2 V)) hEq
          have hMem₁ : w₁.1 ∈ ((badEdge w₁).1 : Sym2 V) := by
            rcases hBadSpec w₁ with hL | hR <;> [rw [hL]; rw [hR]] <;> exact Sym2.mem_mk_right _ _
          rw [hSymEq] at hMem₁
          rcases hBadSpec w₂ with hL | hR
          · rw [hL, Sym2.mem_iff] at hMem₁
            exact Subtype.ext (hMem₁.resolve_left (hwNe w₁).1.symm)
          · rw [hR, Sym2.mem_iff] at hMem₁
            exact Subtype.ext (hMem₁.resolve_left (hwNe w₁).2.symm)
        have hCardLe := Fintype.card_le_of_injective badEdge hInj
        rw [Fintype.card_coe, Fintype.card_coe, hWCard] at hCardLe; omega
      obtain ⟨w, hwUNot, hwVNot⟩ := hExistsGood
      have heuNe : mkGraphEdge (hwNe w).1 ≠ e₀ := fun hEq ↦ by
        rcases Sym2.eq_iff.mp (congrArg Subtype.val hEq) with ⟨-, hwv⟩ | ⟨huv', -⟩
        · exact (hwNe w).2 hwv.symm
        · exact huv huv'
      have hevNe : mkGraphEdge (hwNe w).2 ≠ e₀ := fun hEq ↦ by
        rcases Sym2.eq_iff.mp (congrArg Subtype.val hEq) with ⟨hvu, -⟩ | ⟨-, hwu⟩
        · exact huv hvu.symm
        · exact (hwNe w).1 hwu.symm
      have heuMem : mkGraphEdge (hwNe w).1 ∈ Finset.univ \ F := Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ _, fun hMem ↦ hwUNot (Finset.mem_erase.mpr ⟨heuNe, hMem⟩)⟩
      have hevMem : mkGraphEdge (hwNe w).2 ∈ Finset.univ \ F := Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ _, fun hMem ↦ hwVNot (Finset.mem_erase.mpr ⟨hevNe, hMem⟩)⟩
      have hAdj₁ := (mkGraphEdge_mem_iff_adj (hwNe w).1).mp heuMem
      have hAdj₂ : (spanningGraph (Finset.univ \ F)).Adj w.1 v := by
        rw [SimpleGraph.adj_comm]; exact (mkGraphEdge_mem_iff_adj (hwNe w).2).mp hevMem
      exact hAdj₁.reachable.trans hAdj₂.reachable
    · exact ((mkGraphEdge_mem_iff_adj huv).mp
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, he₀⟩)).reachable

/-- Exact covering dimension of `BooleanFunction.connectedSpanningFamily V`: on any finite vertex
type $V$ with $|V| \ge 2$, $\mathrm{dim}(\mathcal{F}) = |V| - 1$. -/
theorem coveringDim_connectedSpanningFamily {V : Type*} [Fintype V]
    (hV : 2 ≤ Fintype.card V) :
    coveringDim (connectedSpanningFamily V) = Fintype.card V - 1 := by
  classical
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u₀, v₀, huv₀⟩ := exists_pair_ne V
  let starSet : {w : V // w ≠ u₀} → Finset (GraphEdge V) :=
    fun w ↦ {mkGraphEdge w.2.symm}
  have hStarInj : Function.Injective starSet := fun w₁ w₂ hEq ↦ by
    have hEdgeEq : mkGraphEdge w₁.2.symm = mkGraphEdge w₂.2.symm := Finset.singleton_injective hEq
    have hSymEq : s(u₀, w₁.1) = s(u₀, w₂.1) := congrArg Subtype.val hEdgeEq
    rcases Sym2.eq_iff.mp hSymEq with ⟨-, hw⟩ | ⟨huw, -⟩
    · exact Subtype.ext hw
    · exact absurd huw.symm w₂.2
  let 𝒢₀ : Finset (Finset (GraphEdge V)) := Finset.univ.image starSet
  have hCard₀ : 𝒢₀.card = Fintype.card V - 1 := by
    let _ : Unique {w : V // w = u₀} := ⟨⟨u₀, rfl⟩, fun ⟨_, hw⟩ ↦ Subtype.ext hw⟩
    rw [Finset.card_image_of_injective _ hStarInj, Finset.card_univ,
      Fintype.card_subtype_compl, @Fintype.card_unique {w : V // w = u₀} _ _]
  have hCov₀ : IsNontrivialCover (connectedSpanningFamily V) 𝒢₀ := by
    rw [isNontrivialCover_iff_empty_notMem]
    refine ⟨fun E hE ↦ ?_, fun hEmpty ↦ ?_⟩
    · obtain ⟨p⟩ := (mem_connectedSpanningFamily_iff.mp hE) u₀ v₀
      cases p with
      | nil => exact absurd rfl huv₀
      | @cons _ w _ hadj _ =>
        have hwu : w ≠ u₀ := hadj.ne'
        exact mem_upperClosureFamily_iff.mpr ⟨starSet ⟨w, hwu⟩,
          Finset.mem_image_of_mem _ (Finset.mem_univ _),
          Finset.singleton_subset_iff.mpr ((mkGraphEdge_mem_iff_adj hwu.symm).mpr hadj)⟩
    · obtain ⟨w, -, hEq⟩ := Finset.mem_image.mp hEmpty
      exact Finset.singleton_ne_empty _ hEq
  refine le_antisymm ((coveringDim_le_of_isNontrivialCover hCov₀).trans_eq hCard₀) ?_
  by_contra hLt
  have hUp := isNontrivialUpperSet_connectedSpanningFamily hV
  obtain ⟨𝒢, h𝒢, hCard⟩ := exists_isNontrivialCover_card_eq_coveringDim hUp
  obtain ⟨hCov, hEmpty⟩ := isNontrivialCover_iff_empty_notMem.mp h𝒢
  have hCardLe : 𝒢.card ≤ Fintype.card V - 2 := by omega
  have hPick : ∀ S : {S : Finset (GraphEdge V) // S ∈ 𝒢}, ∃ e : GraphEdge V, e ∈ S.1 :=
    fun S ↦ Finset.nonempty_iff_ne_empty.mpr fun hEq ↦ hEmpty (hEq ▸ S.2)
  choose pickEdge hPickMem using hPick
  let F : Finset (GraphEdge V) := 𝒢.attach.image pickEdge
  have hFCard : F.card ≤ Fintype.card V - 2 :=
    Finset.card_image_le.trans (Finset.card_attach.trans_le hCardLe)
  have hConn : Finset.univ \ F ∈ connectedSpanningFamily V :=
    connected_spanningGraph_univ_sdiff hFCard
  obtain ⟨S, hS𝒢, hSub⟩ := mem_upperClosureFamily_iff.mp (hCov hConn)
  have heInDiff : pickEdge ⟨S, hS𝒢⟩ ∈ Finset.univ \ F := hSub (hPickMem ⟨S, hS𝒢⟩)
  have heInF : pickEdge ⟨S, hS𝒢⟩ ∈ F :=
    Finset.mem_image_of_mem pickEdge (Finset.mem_attach 𝒢 ⟨S, hS𝒢⟩)
  exact (Finset.mem_sdiff.mp heInDiff).2 heInF

/-- For $n \ge 2$, the connected spanning subgraph family `BooleanFunction.connectedKnFamily n` on
$K_n$ has covering dimension $\mathrm{dim}(\mathcal{F}_n) = n - 1$. -/
theorem coveringDim_connectedKnFamily {n : ℕ} (hn : 2 ≤ n) :
    coveringDim (connectedKnFamily n) = n - 1 := by
  rw [connectedKnFamily_def, coveringDim_connectedSpanningFamily (by simpa using hn),
    Fintype.card_fin]

/-- For every $n \ge 3$, the covering dimension $\mathrm{dim}(\mathcal{F}_n) = n - 1$ of
`BooleanFunction.connectedKnFamily n` is strictly smaller than the labeled spanning-tree count
$n^{n - 2}$. -/
theorem coveringDim_connectedKnFamily_lt_tree_count {n : ℕ} (hn : 3 ≤ n) :
    coveringDim (connectedKnFamily n) < n ^ (n - 2) := by
  rw [coveringDim_connectedKnFamily (by omega)]
  calc n - 1 < n := by omega
    _ = n ^ 1 := (pow_one n).symm
    _ ≤ n ^ (n - 2) := Nat.pow_le_pow_right (by omega) (by omega)

/-- For every $n \ge 3$, $\mathrm{dim}(\mathcal{F}_n) \ne n^{n - 2}$. -/
theorem coveringDim_connectedKnFamily_ne_tree_count {n : ℕ} (hn : 3 ≤ n) :
    coveringDim (connectedKnFamily n) ≠ n ^ (n - 2) :=
  (coveringDim_connectedKnFamily_lt_tree_count hn).ne

private lemma two_mul_le_four_pow (m : ℕ) : 2 * m ≤ 4 ^ m := by
  induction m with
  | zero => norm_num
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · norm_num
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
      calc 2 * (k + 1) ≤ 4 * (2 * k) := by omega
        _ ≤ 4 * 4 ^ k := Nat.mul_le_mul_left 4 ih
        _ = 4 ^ (k + 1) := by ring

/-- The covering-dimension sufficient condition
$\log_2 \ell(\mathcal{F}_n) = o\bigl((2\,\mathrm{dim}(\mathcal{F}_n))^{1/\ell(\mathcal{F}_n)}\bigr)$
fails for the connected spanning subgraph sequence `n ↦ connectedKnFamily (n + 3)`, because
$(2\,\mathrm{dim}(\mathcal{F}_{n + 3}))^{1/\ell(\mathcal{F}_{n + 3})} =
(2(n + 2))^{1/(n + 2)} \le 4$ whereas $\log_2(n + 2) \to \infty$. -/
theorem not_logb_ellParam_isLittleO_coveringDim_connectedKnFamily :
    ¬ Asymptotics.IsLittleO Filter.atTop
      (fun n : ℕ ↦ Real.logb 2 (ellParam (connectedKnFamily (n + 3)) : ℝ))
      (fun n : ℕ ↦ (2 * (coveringDim (connectedKnFamily (n + 3)) : ℝ)) ^
        (1 / (ellParam (connectedKnFamily (n + 3)) : ℝ))) := by
  intro hLittleO
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (Asymptotics.isLittleO_iff.mp hLittleO (show (0 : ℝ) < 1 / 4 by norm_num))
  let n : ℕ := max N 2
  have hLe := hN n (le_max_left N 2)
  rw [ellParam_connectedKnFamily (by omega), coveringDim_connectedKnFamily (by omega)] at hLe
  set m : ℕ := n + 3 - 1
  have hm4 : 4 ≤ m := by have hn2 : 2 ≤ n := le_max_right N 2; omega
  have hmPos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hRpowLe4 : (2 * (m : ℝ)) ^ (1 / (m : ℝ)) ≤ 4 := by
    have hBaseLe : 2 * (m : ℝ) ≤ (4 : ℝ) ^ m := by exact_mod_cast two_mul_le_four_pow m
    calc (2 * (m : ℝ)) ^ (1 / (m : ℝ))
        ≤ ((4 : ℝ) ^ m) ^ (1 / (m : ℝ)) := Real.rpow_le_rpow (by positivity) hBaseLe (by positivity)
      _ = 4 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4),
            mul_one_div_cancel hmPos.ne', Real.rpow_one]
  have hLogGe2 : (2 : ℝ) ≤ Real.logb 2 (m : ℝ) := calc
    (2 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) := by
        rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two]; norm_num
    _ ≤ Real.logb 2 (m : ℝ) :=
        Real.logb_le_logb_of_le one_lt_two (by norm_num) (by norm_num; exact_mod_cast hm4)
  rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by positivity)] at hLe; linarith

end CoveringDimensionConnected

/-! ### Algebraic Tree-Count Limit, Connectivity Tail Bound, and Perfect Information -/

section RepairedExampleAndNonVacuity

private lemma tendsto_one_div_nat_rpow_zero {r : ℝ} (hr : 0 < r) :
    Filter.Tendsto (fun n : ℕ ↦ 1 / (n : ℝ) ^ r) Filter.atTop (nhds 0) := by
  refine tendsto_order.mpr ⟨fun a ha ↦ (Filter.eventually_ge_atTop 1).mono fun n hn ↦ ?_,
    fun b hb ↦ ?_⟩
  · have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    exact ha.trans_le (one_div_nonneg.mpr (Real.rpow_nonneg hnPos.le r))
  · refine (Filter.eventually_ge_atTop (Nat.ceil ((1 / b) ^ (1 / r)) + 1)).mono fun n hn ↦ ?_
    have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.succ_pos _).trans_le hn
    have hLtN : (1 / b) ^ (1 / r) < (n : ℝ) := by
      have hCeil : (1 / b) ^ (1 / r) ≤ (Nat.ceil ((1 / b) ^ (1 / r)) : ℝ) := Nat.le_ceil _
      have hMCast : (Nat.ceil ((1 / b) ^ (1 / r)) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hPow := Real.rpow_lt_rpow (by positivity) hLtN hr
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hr.ne', Real.rpow_one] at hPow
    rw [div_lt_iff₀ (Real.rpow_pos_of_pos hnPos r), mul_comm]
    exact (div_lt_iff₀ hb).mp hPow

private lemma log_div_rpow_le {x r : ℝ} (hx : 0 < x) (hr : 0 < r) :
    Real.log x / x ^ r ≤ (2 / r) * (1 / x ^ (r / 2)) := by
  have hLogHalf : (r / 2) * Real.log x ≤ x ^ (r / 2) := calc
    (r / 2) * Real.log x = Real.log (x ^ (r / 2)) := (Real.log_rpow hx (r / 2)).symm
    _ ≤ x ^ (r / 2) - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx (r / 2))
    _ ≤ x ^ (r / 2) := by linarith
  have hLogBound : Real.log x ≤ (2 / r) * x ^ (r / 2) := by
    have hMul := mul_le_mul_of_nonneg_left hLogHalf (by positivity : (0 : ℝ) ≤ 2 / r)
    have hCancel : (2 / r) * ((r / 2) * Real.log x) = Real.log x := by field_simp
    linarith
  have hHalfPos : 0 < x ^ (r / 2) := Real.rpow_pos_of_pos hx (r / 2)
  calc Real.log x / x ^ r
      ≤ ((2 / r) * x ^ (r / 2)) / (x ^ (r / 2) * x ^ (r / 2)) := by
        rw [← Real.rpow_add hx, add_halves]
        exact div_le_div_of_nonneg_right hLogBound (Real.rpow_pos_of_pos hx r).le
    _ = (2 / r) * (1 / x ^ (r / 2)) := by field_simp

/-- The algebraic limit $\lim_{n \to \infty} \frac{\log_2(n - 1)}{(2 n^{n - 2})^{1/(n - 1)}} = 0$,
obtained when substituting the spanning-tree count $|(\mathcal{F}_n)_0| = n^{n - 2}$ and width
$\ell(\mathcal{F}_n) = n - 1$. -/
theorem tendsto_logb_div_two_mul_tree_count_rpow_zero :
    Filter.Tendsto
      (fun n : ℕ ↦ Real.logb 2 ((n : ℝ) - 1) /
        (2 * ((n : ℝ) ^ (n - 2))) ^ (1 / ((n : ℝ) - 1)))
      Filter.atTop (nhds 0) := by
  have hUpper : Filter.Tendsto
      (fun n : ℕ ↦ (4 / Real.log 2) * (1 / (n : ℝ) ^ ((1 / 2 : ℝ) / 2)))
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_one_div_nat_rpow_zero (by norm_num : (0 : ℝ) < (1 / 2 : ℝ) / 2)).const_mul
        (4 / Real.log 2)
  refine squeeze_zero' ?_ ?_ hUpper
  · refine (Filter.eventually_ge_atTop 3).mono fun n hn ↦ ?_
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact div_nonneg (Real.logb_nonneg one_lt_two (by linarith))
      (Real.rpow_pos_of_pos (by positivity) _).le
  · refine (Filter.eventually_ge_atTop 3).mono fun n hn ↦ ?_
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hnPos : (0 : ℝ) < (n : ℝ) := by linarith
    have hn1Pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have hExpLe : ((n : ℝ) - 1) / 2 ≤ ((n - 2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 2 ≤ n)]; linarith
    have hPowGe : (n : ℝ) ^ (((n : ℝ) - 1) / 2) ≤ 2 * ((n : ℝ) ^ (n - 2)) := calc
      (n : ℝ) ^ (((n : ℝ) - 1) / 2) ≤ (n : ℝ) ^ ((n - 2 : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) hExpLe
      _ = (n : ℝ) ^ (n - 2) := Real.rpow_natCast (n : ℝ) (n - 2)
      _ ≤ 2 * ((n : ℝ) ^ (n - 2)) := by linarith [pow_nonneg hnPos.le (n - 2)]
    have hSqrtLe : (n : ℝ) ^ (1 / 2 : ℝ) ≤
        (2 * ((n : ℝ) ^ (n - 2))) ^ (1 / ((n : ℝ) - 1)) := calc
      (n : ℝ) ^ (1 / 2 : ℝ) = ((n : ℝ) ^ (((n : ℝ) - 1) / 2)) ^ (1 / ((n : ℝ) - 1)) := by
          rw [← Real.rpow_mul hnPos.le]; congr 1; field_simp
      _ ≤ (2 * ((n : ℝ) ^ (n - 2))) ^ (1 / ((n : ℝ) - 1)) :=
          Real.rpow_le_rpow (by positivity) hPowGe (by positivity)
    have hLogLe : Real.logb 2 ((n : ℝ) - 1) ≤ Real.log (n : ℝ) / Real.log 2 := by
      rw [← Real.log_div_log]; exact Real.logb_le_logb_of_le one_lt_two hn1Pos (by linarith)
    calc Real.logb 2 ((n : ℝ) - 1) / (2 * ((n : ℝ) ^ (n - 2))) ^ (1 / ((n : ℝ) - 1))
        ≤ Real.logb 2 ((n : ℝ) - 1) / (n : ℝ) ^ (1 / 2 : ℝ) :=
          div_le_div_of_nonneg_left (Real.logb_nonneg one_lt_two (by linarith))
            (Real.rpow_pos_of_pos hnPos _) hSqrtLe
      _ ≤ (Real.log (n : ℝ) / Real.log 2) / (n : ℝ) ^ (1 / 2 : ℝ) :=
          div_le_div_of_nonneg_right hLogLe (Real.rpow_pos_of_pos hnPos _).le
      _ = (1 / Real.log 2) * (Real.log (n : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ)) := by ring
      _ ≤ (1 / Real.log 2) * ((2 / (1 / 2 : ℝ)) * (1 / (n : ℝ) ^ ((1 / 2 : ℝ) / 2))) :=
          mul_le_mul_of_nonneg_left (log_div_rpow_le hnPos (by norm_num))
            (one_div_nonneg.mpr (Real.log_pos one_lt_two).le)
      _ = (4 / Real.log 2) * (1 / (n : ℝ) ^ ((1 / 2 : ℝ) / 2)) := by ring

/-- Sequential form of the minimal-element-count ratio limit for `connectedKnFamily (n + 3)`:
$\log_2 \ell(\mathcal{F}_{n + 3}) /
(2\,|(\mathcal{F}_{n + 3})_0|)^{1/\ell(\mathcal{F}_{n + 3})} \to 0$ as $n \to \infty$. -/
theorem tendsto_logb_ellParam_div_minimalElements_connectedKnFamily_zero :
    Filter.Tendsto
      (fun n : ℕ ↦ Real.logb 2 (ellParam (connectedKnFamily (n + 3)) : ℝ) /
        (2 * ((minimalElements (connectedKnFamily (n + 3))).card : ℝ)) ^
          (1 / (ellParam (connectedKnFamily (n + 3)) : ℝ)))
      Filter.atTop (nhds 0) := by
  refine (tendsto_logb_div_two_mul_tree_count_rpow_zero.comp
    (Filter.tendsto_add_atTop_nat 3)).congr fun n ↦ ?_
  dsimp only [Function.comp_def]
  rw [ellParam_connectedKnFamily (by omega), card_minimalElements_connectedKnFamily (by omega),
    Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ n + 3), Nat.cast_one]

private lemma pBiasedMeasure_forall_not_subset_of_pairwiseDisjoint {X : Type*} [Fintype X]
    (p : ℝ) {𝒮 : Finset (Finset X)} (hDisj : (𝒮 : Set (Finset X)).PairwiseDisjoint id) :
    pBiasedMeasure p {A : Finset X | ∀ S ∈ 𝒮, ¬ S ⊆ A} = ∏ S ∈ 𝒮, (1 - p ^ S.card) := by
  classical
  induction 𝒮 using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, show {A : Finset X | ∀ S ∈ (∅ : Finset (Finset X)), ¬ S ⊆ A} =
      Set.univ by ext A; simp, pBiasedMeasure_univ]
  | @insert S₀ s hNotMem ih =>
    have hsDisj : (s : Set (Finset X)).PairwiseDisjoint id :=
      hDisj.subset (Finset.subset_insert S₀ s)
    have hS₀Disj : ∀ S ∈ s, Disjoint S S₀ := fun S hS ↦
      hDisj (Finset.mem_insert_of_mem hS) (Finset.mem_insert_self S₀ s)
        (fun hEq ↦ hNotMem (hEq ▸ hS))
    let 𝒢 : Set (Finset X) := {A : Finset X | ∀ S ∈ s, ¬ S ⊆ A}
    let ℋ : Set (Finset X) := {A : Finset X | ∀ S ∈ insert S₀ s, ¬ S ⊆ A}
    have hUnion : ℋ ∪ {A : Finset X | A ∈ 𝒢 ∧ S₀ ⊆ A} = 𝒢 := by
      ext A; simp only [ℋ, 𝒢, Set.mem_union, Set.mem_ofPred_eq, Finset.forall_mem_insert]
      by_cases hSub : S₀ ⊆ A <;> tauto
    have hInter : ℋ ∩ {A : Finset X | A ∈ 𝒢 ∧ S₀ ⊆ A} = ∅ := by
      ext A; simp only [ℋ, 𝒢, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.forall_mem_insert,
        Set.mem_empty_iff_false, iff_false]; tauto
    have hSplit := pBiasedMeasure_union_add_inter p ℋ {A : Finset X | A ∈ 𝒢 ∧ S₀ ⊆ A}
    rw [hUnion, hInter, pBiasedMeasure_empty, add_zero, ← pBiasedCondMeasure_mul_pow p 𝒢 S₀,
      pBiasedCondMeasure_def] at hSplit
    have hCondEq : {A : Finset X | A ∪ S₀ ∈ 𝒢} = 𝒢 := by
      ext A; simp only [𝒢, Set.mem_ofPred_eq]
      refine forall₂_congr fun S hS ↦ not_congr ⟨fun hSub x hx ↦
        (Finset.mem_union.mp (hSub hx)).resolve_right
          (Finset.disjoint_left.mp (hS₀Disj S hS) hx),
        fun hSub ↦ hSub.trans Finset.subset_union_left⟩
    rw [hCondEq] at hSplit
    change pBiasedMeasure p ℋ = _
    rw [Finset.prod_insert hNotMem, ← ih hsDisj]; linarith

/-- Diameter-$2$ common-neighbor tail bound for the connected spanning subgraph property on $K_n$:
for $n \ge 3$ and $p \in [0, 1]$,
$1 - \mu_p(\mathcal{F}_n) \le n^2 (1 - p^2)^{n - 2}$. -/
theorem one_sub_pBiasedMeasure_connectedKnFamily_le {n : ℕ} (hn : 3 ≤ n) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    1 - pBiasedMeasure p (connectedKnFamily n) ≤
      (n : ℝ) ^ 2 * (1 - p ^ 2) ^ (n - 2) := by
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  let pairs : Finset {q : Fin n × Fin n // q.1 ≠ q.2} := Finset.univ
  let W : {q : Fin n × Fin n // q.1 ≠ q.2} → Finset (Fin n) :=
    fun q ↦ (Finset.univ.erase q.1.1).erase q.1.2
  have hWCard : ∀ q, (W q).card = n - 2 := fun q ↦ by
    have hvMem : q.1.2 ∈ (Finset.univ : Finset (Fin n)).erase q.1.1 :=
      Finset.mem_erase.mpr ⟨q.2.symm, Finset.mem_univ _⟩
    rw [Finset.card_erase_of_mem hvMem, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]; omega
  have hwNe : ∀ q (w : {w : Fin n // w ∈ W q}), q.1.1 ≠ w.1 ∧ q.1.2 ≠ w.1 := fun q w ↦
    ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp w.2).2).1.symm,
      (Finset.mem_erase.mp w.2).1.symm⟩
  let wedge : ∀ q, {w : Fin n // w ∈ W q} → Finset (GraphEdge (Fin n)) :=
    fun q w ↦ {mkGraphEdge (hwNe q w).1, mkGraphEdge (hwNe q w).2}
  have hWedgeCard : ∀ q w, (wedge q w).card = 2 := fun q w ↦
    Finset.card_pair fun hEq ↦ by
      rcases Sym2.eq_iff.mp (congrArg Subtype.val hEq) with ⟨huv, -⟩ | ⟨huw, -⟩
      · exact q.2 huv
      · exact (hwNe q w).1 huw
  have hWedgeOwner : ∀ q (w₁ w₂ : {w : Fin n // w ∈ W q}) {e : GraphEdge (Fin n)},
      e ∈ wedge q w₁ → e ∈ wedge q w₂ → w₁ = w₂ := fun q w₁ w₂ {e} he₁ he₂ ↦ by
    have hw₁Mem : w₁.1 ∈ (e : Sym2 (Fin n)) := by
      rcases Finset.mem_insert.mp he₁ with rfl | h
      · exact Sym2.mem_mk_right _ _
      · rw [Finset.mem_singleton.mp h]; exact Sym2.mem_mk_right _ _
    rcases Finset.mem_insert.mp he₂ with rfl | h
    · rw [coe_mkGraphEdge, Sym2.mem_iff] at hw₁Mem
      exact Subtype.ext (hw₁Mem.resolve_left (hwNe q w₁).1.symm)
    · rw [Finset.mem_singleton.mp h, coe_mkGraphEdge, Sym2.mem_iff] at hw₁Mem
      exact Subtype.ext (hw₁Mem.resolve_left (hwNe q w₁).2.symm)
  let wedgeFamily : {q : Fin n × Fin n // q.1 ≠ q.2} → Finset (Finset (GraphEdge (Fin n))) :=
    fun q ↦ Finset.univ.image (wedge q)
  let badEvent : {q : Fin n × Fin n // q.1 ≠ q.2} → Set (Finset (GraphEdge (Fin n))) :=
    fun q ↦ {E | ∀ S ∈ wedgeFamily q, ¬ S ⊆ E}
  have hBadMeas : ∀ q, pBiasedMeasure p (badEvent q) = (1 - p ^ 2) ^ (n - 2) := fun q ↦ by
    have hDisj : ((wedgeFamily q : Set (Finset (GraphEdge (Fin n))))).PairwiseDisjoint id := by
      intro S₁ hS₁ S₂ hS₂ hNe
      obtain ⟨w₁, -, rfl⟩ := Finset.mem_image.mp hS₁
      obtain ⟨w₂, -, rfl⟩ := Finset.mem_image.mp hS₂
      exact Finset.disjoint_left.mpr fun e he₁ he₂ ↦
        hNe (congrArg (wedge q) (hWedgeOwner q w₁ w₂ he₁ he₂))
    have hInj : Function.Injective (wedge q) := fun w₁ w₂ hEq ↦
      hWedgeOwner q w₁ w₂ (Finset.mem_insert_self _ _) (hEq ▸ Finset.mem_insert_self _ _)
    have hFamCard : (wedgeFamily q).card = n - 2 := by
      rw [Finset.card_image_of_injective _ hInj, Finset.card_univ, Fintype.card_coe, hWCard q]
    have hProd : ∏ S ∈ wedgeFamily q, (1 - p ^ S.card) = ∏ _S ∈ wedgeFamily q, (1 - p ^ 2) :=
      Finset.prod_congr rfl fun S hS ↦ by
        obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hS; rw [hWedgeCard q w]
    rw [pBiasedMeasure_forall_not_subset_of_pairwiseDisjoint p hDisj, hProd, Finset.prod_const,
      hFamCard]
  have hComplSub : (connectedKnFamily n)ᶜ ⊆ ⋃ q ∈ pairs, badEvent q := fun E hNotConn ↦ by
    rw [Set.mem_compl_iff, mem_connectedKnFamily_iff] at hNotConn
    have hNotAll : ∃ u v : Fin n, ¬ (spanningGraph E).Reachable u v := by
      by_contra hAll; push Not at hAll; exact hNotConn (SimpleGraph.Connected.mk hAll)
    obtain ⟨u, v, hNotReach⟩ := hNotAll
    have huv : u ≠ v := fun hEq ↦ hNotReach (hEq ▸ SimpleGraph.Reachable.refl u)
    let q₀ : {q : Fin n × Fin n // q.1 ≠ q.2} := ⟨(u, v), huv⟩
    refine Set.mem_biUnion (Finset.mem_univ q₀) fun S hS hSub ↦ ?_
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hS
    have hAdj₁ : (spanningGraph E).Adj u w.1 :=
      (mkGraphEdge_mem_iff_adj (hwNe q₀ w).1).mp (hSub (Finset.mem_insert_self _ _))
    have hAdj₂ : (spanningGraph E).Adj w.1 v := by
      rw [SimpleGraph.adj_comm]
      exact (mkGraphEdge_mem_iff_adj (hwNe q₀ w).2).mp
        (hSub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    exact hNotReach (hAdj₁.reachable.trans hAdj₂.reachable)
  have hPairsCard : (pairs.card : ℝ) ≤ (n : ℝ) ^ 2 := by
    exact_mod_cast (Finset.card_univ.trans_le ((Fintype.card_subtype_le _).trans_eq
      (by rw [Fintype.card_prod, Fintype.card_fin, sq])))
  have hTermNonneg : 0 ≤ (1 - p ^ 2) ^ (n - 2) :=
    pow_nonneg (sub_nonneg.mpr (pow_le_one₀ hp.1 hp.2)) _
  calc 1 - pBiasedMeasure p (connectedKnFamily n)
      = pBiasedMeasure p (connectedKnFamily n)ᶜ := (pBiasedMeasure_compl p _).symm
    _ ≤ pBiasedMeasure p (⋃ q ∈ pairs, badEvent q) := pBiasedMeasure_mono hp hComplSub
    _ ≤ ∑ q ∈ pairs, pBiasedMeasure p (badEvent q) := pBiasedMeasure_biUnion_le hp pairs badEvent
    _ = (pairs.card : ℝ) * (1 - p ^ 2) ^ (n - 2) := by
        simp_rw [hBadMeas]; rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n : ℝ) ^ 2 * (1 - p ^ 2) ^ (n - 2) :=
        mul_le_mul_of_nonneg_right hPairsCard hTermNonneg

private lemma expectationThreshold_connectedKnFamily_le_rpow {n : ℕ} (hn : 7681 ^ 2 ≤ n) :
    expectationThreshold (connectedKnFamily n) ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
  have hn3 : 3 ≤ n := by omega
  have hUp : IsNontrivialUpperSet (connectedKnFamily n) :=
    isNontrivialUpperSet_connectedKnFamily (by omega)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hnPos : (0 : ℝ) < (n : ℝ) := by positivity
  let p₀ : ℝ := (n : ℝ) ^ (-(1 / 4 : ℝ))
  have hp₀Icc : p₀ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Real.rpow_nonneg hnPos.le _, Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num)⟩
  have hp₀Sq : p₀ ^ 2 = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    dsimp only [p₀]; rw [← Real.rpow_natCast, ← Real.rpow_mul hnPos.le]; norm_num
  let u : ℝ := (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)
  have huPos : 0 < u := mul_pos (by norm_num) (Real.rpow_pos_of_pos hnPos _)
  have huGt : 3840 < u := by
    have hSqLe : (7681 : ℝ) ^ (2 : ℕ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hSqrtGe : (7681 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := calc
      (7681 : ℝ) = ((7681 : ℝ) ^ (2 : ℕ)) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 7681)]; norm_num
      _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hSqLe (by norm_num)
    dsimp only [u]; linarith
  have huSq : 4 * u ^ 2 = (n : ℝ) := by
    dsimp only [u]
    calc 4 * ((1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) ^ 2
        = ((n : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by ring
      _ = (n : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hnPos.le]; norm_num
  have huLe : u ≤ ((n - 2 : ℕ) : ℝ) * (p₀ ^ 2) := by
    have hSubGe : (1 / 2 : ℝ) * (n : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 2 ≤ n)]
      linarith [show (4 : ℝ) ≤ (n : ℝ) by exact_mod_cast (show 4 ≤ n by omega)]
    have hProd : (n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) = (n : ℝ) ^ (1 / 2 : ℝ) := calc
      (n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))
          = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_one]
      _ = (n : ℝ) ^ ((1 : ℝ) + -(1 / 2 : ℝ)) := (Real.rpow_add hnPos _ _).symm
      _ = (n : ℝ) ^ (1 / 2 : ℝ) := by norm_num
    rw [hp₀Sq]
    calc u = ((1 / 2 : ℝ) * (n : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
          dsimp only [u]; rw [mul_assoc, hProd]
      _ ≤ ((n - 2 : ℕ) : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right hSubGe (Real.rpow_nonneg hnPos.le _)
  have hPowExp : (1 - p₀ ^ 2) ^ (n - 2) ≤ (Real.exp u)⁻¹ := by
    have hStep1 : 1 - p₀ ^ 2 ≤ Real.exp (-(p₀ ^ 2)) := by
      linarith [Real.add_one_le_exp (-(p₀ ^ 2))]
    have hNonneg : 0 ≤ 1 - p₀ ^ 2 := sub_nonneg.mpr (pow_le_one₀ hp₀Icc.1 hp₀Icc.2)
    calc (1 - p₀ ^ 2) ^ (n - 2)
        ≤ (Real.exp (-(p₀ ^ 2))) ^ (n - 2) := pow_le_pow_left₀ hNonneg hStep1 (n - 2)
      _ = Real.exp (-(((n - 2 : ℕ) : ℝ) * (p₀ ^ 2))) := by rw [← Real.exp_nat_mul, mul_neg]
      _ ≤ Real.exp (-u) := Real.exp_le_exp.mpr (neg_le_neg huLe)
      _ = (Real.exp u)⁻¹ := Real.exp_neg u
  have hExpGePow5 : u ^ 5 / 120 ≤ Real.exp u := by
    have hTerm := Finset.single_le_sum (f := fun i : ℕ ↦ u ^ i / (i.factorial : ℝ))
      (fun i _ ↦ div_nonneg (pow_nonneg huPos.le i) (Nat.cast_nonneg _))
      (show 5 ∈ Finset.range 6 by decide)
    have hFac : (5 : ℕ).factorial = 120 := by decide
    rw [hFac, Nat.cast_ofNat] at hTerm
    exact hTerm.trans (Real.sum_le_exp_of_nonneg huPos.le 6)
  have hTailLtHalf : 1 - pBiasedMeasure p₀ (connectedKnFamily n) < 1 / 2 := by
    have hTail := one_sub_pBiasedMeasure_connectedKnFamily_le hn3 hp₀Icc
    have hnSq : (n : ℝ) ^ 2 = 16 * u ^ 4 := by rw [← huSq]; ring
    have hProdLt : (n : ℝ) ^ 2 * (Real.exp u)⁻¹ < 1 / 2 := calc
      (n : ℝ) ^ 2 * (Real.exp u)⁻¹ = 16 * u ^ 4 / Real.exp u := by rw [hnSq, div_eq_mul_inv]
      _ ≤ 16 * u ^ 4 / (u ^ 5 / 120) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hExpGePow5
      _ = 1920 / u := by field_simp; ring
      _ < 1 / 2 := by rw [div_lt_iff₀ huPos]; linarith
    exact (hTail.trans (mul_le_mul_of_nonneg_left hPowExp (by positivity))).trans_lt hProdLt
  exact (expectationThreshold_le_criticalProb hUp).trans
    ((criticalProb_le_iff hUp hp₀Icc).mpr (by linarith))

/-- For the connected spanning subgraph property $\mathcal{F}_{n + 3}$ on $K_{n + 3}$, the product
$q(\mathcal{F}_{n + 3})\,\log_2 \ell(\mathcal{F}_{n + 3})$ converges to $0$ as $n \to \infty$. -/
theorem tendsto_expectationThreshold_mul_logb_connectedKnFamily_zero :
    Filter.Tendsto
      (fun n : ℕ ↦ expectationThreshold (connectedKnFamily (n + 3)) *
        Real.logb 2 (ellParam (connectedKnFamily (n + 3)) : ℝ))
      Filter.atTop (nhds 0) := by
  have hBase : Filter.Tendsto
      (fun n : ℕ ↦ (8 / Real.log 2) * (1 / ((n + 3 : ℕ) : ℝ) ^ ((1 / 4 : ℝ) / 2)))
      Filter.atTop (nhds 0) := by
    have hComp := (tendsto_one_div_nat_rpow_zero
      (by norm_num : (0 : ℝ) < (1 / 4 : ℝ) / 2)).comp (Filter.tendsto_add_atTop_nat 3)
    simpa only [mul_zero, Function.comp_def] using hComp.const_mul (8 / Real.log 2)
  refine squeeze_zero' ?_ ?_ hBase
  · exact Filter.Eventually.of_forall fun n ↦ mul_nonneg
      (expectationThreshold_pos (isNontrivialUpperSet_connectedKnFamily (by omega))).le
      (logb_two_ellParam_pos _).le
  · refine (Filter.eventually_ge_atTop (7681 ^ 2)).mono fun n hn ↦ ?_
    have hqLe := expectationThreshold_connectedKnFamily_le_rpow (n := n + 3) (by omega)
    have hLogPos : 0 ≤ Real.logb 2 (ellParam (connectedKnFamily (n + 3)) : ℝ) :=
      (logb_two_ellParam_pos _).le
    have hn3Pos : (0 : ℝ) < ((n + 3 : ℕ) : ℝ) := by positivity
    have hEllLe : (ellParam (connectedKnFamily (n + 3)) : ℝ) ≤ ((n + 3 : ℕ) : ℝ) := by
      rw [ellParam_connectedKnFamily (by omega)]
      exact_mod_cast (show n + 3 - 1 ≤ n + 3 by omega)
    have hLogLe : Real.logb 2 (ellParam (connectedKnFamily (n + 3)) : ℝ) ≤
        Real.log ((n + 3 : ℕ) : ℝ) / Real.log 2 := by
      rw [← Real.log_div_log]
      exact Real.logb_le_logb_of_le one_lt_two
        (by exact_mod_cast lt_of_lt_of_le (by omega : 0 < 2) (two_le_ellParam _)) hEllLe
    calc expectationThreshold (connectedKnFamily (n + 3)) *
          Real.logb 2 (ellParam (connectedKnFamily (n + 3)) : ℝ)
        ≤ ((n + 3 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) * (Real.log ((n + 3 : ℕ) : ℝ) / Real.log 2) :=
          (mul_le_mul_of_nonneg_right hqLe hLogPos).trans
            (mul_le_mul_of_nonneg_left hLogLe (by positivity))
      _ = (1 / Real.log 2) *
            (Real.log ((n + 3 : ℕ) : ℝ) / ((n + 3 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) := by
          rw [Real.rpow_neg hn3Pos.le]; ring
      _ ≤ (1 / Real.log 2) *
            ((2 / (1 / 4 : ℝ)) * (1 / ((n + 3 : ℕ) : ℝ) ^ ((1 / 4 : ℝ) / 2))) :=
          mul_le_mul_of_nonneg_left (log_div_rpow_le hn3Pos (by norm_num)) (by positivity)
      _ = (8 / Real.log 2) * (1 / ((n + 3 : ℕ) : ℝ) ^ ((1 / 4 : ℝ) / 2)) := by ring

/-- For the connected spanning subgraph property $\mathcal{F}_{n + 3}$ on $K_{n + 3}$,
$\log_2 \ell(\mathcal{F}_{n + 3}) = o(1 / q(\mathcal{F}_{n + 3}))$ as $n \to \infty$. -/
theorem logb_ellParam_isLittleO_inv_expectationThreshold_connectedKnFamily :
    Asymptotics.IsLittleO Filter.atTop
      (fun n : ℕ ↦ Real.logb 2 (ellParam (connectedKnFamily (n + 3)) : ℝ))
      (fun n : ℕ ↦ 1 / expectationThreshold (connectedKnFamily (n + 3))) := by
  have hInvNe : ∀ n : ℕ, 1 / expectationThreshold (connectedKnFamily (n + 3)) ≠ 0 :=
    fun n ↦ one_div_ne_zero
      (expectationThreshold_pos (isNontrivialUpperSet_connectedKnFamily (by omega))).ne'
  rw [Asymptotics.isLittleO_iff_tendsto fun n hZero ↦ absurd hZero (hInvNe n)]
  refine tendsto_expectationThreshold_mul_logb_connectedKnFamily_zero.congr fun n ↦ ?_
  rw [one_div, div_inv_eq_mul, mul_comm]

/-- For every real constant $K$, the Kahn–Kalai bounds provide asymptotically perfect information
for the connected spanning subgraph sequence `n ↦ connectedKnFamily (n + 3)`. -/
theorem providesPerfectInfo_connectedKnFamily (K : ℝ) :
    ProvidesPerfectInfo K (fun n ↦ connectedKnFamily (n + 3)) :=
  providesPerfectInfo_of_tendsto_mul_logb_zero K
    (fun _ ↦ isNontrivialUpperSet_connectedKnFamily (by omega))
    tendsto_expectationThreshold_mul_logb_connectedKnFamily_zero

/-- For every real constant $K$, the Kahn–Kalai bounds provide nontrivial information for the
connected spanning subgraph sequence `n ↦ connectedKnFamily (n + 3)`. -/
theorem providesNontrivialInfo_connectedKnFamily (K : ℝ) :
    ProvidesNontrivialInfo K (fun n ↦ connectedKnFamily (n + 3)) := by
  rw [providesNontrivialInfo_iff_eventually]
  exact (tendsto_order.mp (tendsto_kahnKalaiBound_zero_of_mul_logb_zero K
    tendsto_expectationThreshold_mul_logb_connectedKnFamily_zero)).2 1 zero_lt_one

/-- Joint intended-domain non-vacuity witness on `connectedKnFamily (n + 3)`: for every universal
Park–Pham constant $K$, the connected spanning subgraph property of $K_{n + 3}$ simultaneously
satisfies `IsNontrivialUpperSet`, diverging minimal-element width $\ell(\mathcal{F}_{n + 3}) \to
\infty$, `ProvidesPerfectInfo K`, `ProvidesNontrivialInfo K`, diverging covering dimension
$\mathrm{dim}(\mathcal{F}_{n + 3}) \to \infty$, diverging minimal-element count
$|(\mathcal{F}_{n + 3})_0| \to \infty$, and eventual vanishing of all-but-$t$ elementary symmetric
intersections $\sigma_{|(\mathcal{F}_{n + 3})_0| - t}((\mathcal{F}_{n + 3})_0) = \emptyset$ for
every $t \in \mathbb{N}$. -/
theorem connectedKnFamily_satisfies_main_hypotheses {K : ℝ} (hK : IsParkPhamConstant.{0} K) :
    (∀ n : ℕ, IsNontrivialUpperSet (connectedKnFamily (n + 3))) ∧
      Filter.Tendsto (fun n ↦ ellParam (connectedKnFamily (n + 3)))
        Filter.atTop Filter.atTop ∧
      ProvidesPerfectInfo K (fun n ↦ connectedKnFamily (n + 3)) ∧
      ProvidesNontrivialInfo K (fun n ↦ connectedKnFamily (n + 3)) ∧
      Filter.Tendsto (fun n ↦ coveringDim (connectedKnFamily (n + 3)))
        Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun n ↦ (minimalElements (connectedKnFamily (n + 3))).card)
        Filter.atTop Filter.atTop ∧
      (∀ t : ℕ, ∃ N : ℕ, ∀ n ≥ N,
        finsetElemSymm (minimalElements (connectedKnFamily (n + 3)))
          ((minimalElements (connectedKnFamily (n + 3))).card - t) = ∅) := by
  have hUp : ∀ n : ℕ, IsNontrivialUpperSet (connectedKnFamily (n + 3)) :=
    fun _ ↦ isNontrivialUpperSet_connectedKnFamily (by omega)
  have hEll : Filter.Tendsto (fun n ↦ ellParam (connectedKnFamily (n + 3)))
      Filter.atTop Filter.atTop := tendsto_ellParam_connectedKnFamily
  have hPerf : ProvidesPerfectInfo K (fun n ↦ connectedKnFamily (n + 3)) :=
    providesPerfectInfo_connectedKnFamily K
  have hInfo : ProvidesNontrivialInfo K (fun n ↦ connectedKnFamily (n + 3)) :=
    providesNontrivialInfo_of_providesPerfectInfo hK hUp hPerf
  exact ⟨hUp, hEll, hPerf, hInfo,
    tendsto_coveringDim_atTop_of_providesNontrivialInfo hK hUp hEll hInfo,
    tendsto_card_minimalElements_atTop_of_providesNontrivialInfo hK hUp hEll hInfo,
    fun t ↦ eventually_finsetElemSymm_minimalElements_sub_eq_empty hK hUp hEll hInfo t⟩

end RepairedExampleAndNonVacuity

end BooleanFunction
