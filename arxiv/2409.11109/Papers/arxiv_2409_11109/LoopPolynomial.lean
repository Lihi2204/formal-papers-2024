module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iñaki Garay, Etera R. Livine, "Geometric
   Formula for 2d Ising Zeros: Examples & Numerics", arXiv:2409.11109v4,
   https://arxiv.org/abs/2409.11109v4, DOI: https://doi.org/10.1016/j.geomphys.2024.105406.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.Eulerian
public import PaperLib.Probability.StatisticalMechanics.IsingModel
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import TauCeti.Combinatorics.Graph.Regular

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import TauCeti.Combinatorics.Graph.Orientation.Subgraph

/-!
# Inhomogeneous Ising Partition Function and Multigraph Loop Polynomial

This module develops the multigraph high-temperature and low-temperature expansions of the
inhomogeneous Ising partition function, the even-subgraph loop polynomial, its universal
linearized spin-sum evaluation for arbitrary complex edge weights, and the vertex-disjoint cycle
decomposition of even spanning subgraphs on loopless multigraphs of maximum degree at most $3$
(in particular, $3$-regular multigraphs), using only standard Lean axioms.

## Main declarations

- `Papers.arxiv_2409_11109.edgeSpinProd`: orientation-independent unordered product
  $\sigma_{s(e)} \sigma_{t(e)} \in \{-1, 1\}$ along an actual multigraph edge $e \in E(G)$.
- `Papers.arxiv_2409_11109.isingPartition`: inhomogeneous Ising partition function
  $Z_G[\{y_e\}] = \sum_\sigma \prod_{e \in E(G)} \exp(y_e \sigma_{s(e)} \sigma_{t(e)})$
  for complex edge couplings $y : E(G) \to \mathbb{C}$.
- `Papers.arxiv_2409_11109.edgeFinsetSubgraph`,
  `Papers.arxiv_2409_11109.edgeFinsetSpanningEquiv`,
  `Papers.arxiv_2409_11109.evenEdgeFinsetEquiv`: canonical spanning-subgraph realization of
  edge subsets $F \subseteq E(G)$ and equivalence between even edge subsets and even spanning
  subgraphs $H \le_s G$.
- `Papers.arxiv_2409_11109.loopPolynomial`,
  `Papers.arxiv_2409_11109.loopPolynomial_const`: inhomogeneous multigraph loop polynomial
  $P_G(\{Y_e\}) = \sum_{F \subseteq E(G),\, \mathrm{IsEven}(G|_F)} \prod_{e \in F} Y_e$
  and its homogeneous specialization $\sum_{F \text{ even}} Y^{|F|}$.
- `Papers.arxiv_2409_11109.two_pow_mul_loopPolynomial_eq_sum_spin`,
  `Papers.arxiv_2409_11109.loopPolynomial_eq_inv_two_pow_mul_sum_spin`,
  `Papers.arxiv_2409_11109.loopPolynomial_eq_inv_two_pow_sum_univ`: universal linearized
  spin-sum evaluation of $P_G(\{Y_e\})$ for arbitrary complex edge weights $Y_e \in \mathbb{C}$
  without hyperbolic parametrization assumptions.
- `Papers.arxiv_2409_11109.exp_mul_isingSpin_eq_cosh_add_sinh`,
  `Papers.arxiv_2409_11109.isingPartition_eq_two_pow_mul_sum_even`,
  `Papers.arxiv_2409_11109.isingPartition_eq_two_pow_mul_prod_cosh_mul_loopPolynomial`,
  `Papers.arxiv_2409_11109.isingPartition_eq_zero_iff_loopPolynomial_eq_zero`,
  `Papers.arxiv_2409_11109.isingPartition_real_eq_two_pow_div_prod_sqrt_mul_loopPolynomial`:
  division-free, complex factored (away from $\cosh y_e = 0$), and real positive-square-root
  high-temperature expansions relating $Z_G[\{y_e\}]$ and $P_G(\{\tanh y_e\})$.
- `Papers.arxiv_2409_11109.isingPartition_eq_exp_sum_mul_sum_domainWall`: low-temperature
  domain-wall expansion of $Z_G[\{y_e\}]$ in powers of $\exp(-2 y_e)$ over frustrated edges
  $\sigma_{s(e)}\sigma_{t(e)} = -1$.
- `Papers.arxiv_2409_11109.isEven_iff_degree_zero_or_two_of_le_three`,
  `Papers.arxiv_2409_11109.isEven_iff_exists_vertexDisjoint_cycle_decomposition_of_le_three`,
  `Papers.arxiv_2409_11109.isEven_iff_exists_vertexDisjoint_cycle_decomposition_of_cubic`:
  on a finite loopless multigraph of maximum degree at most $3$ (in particular, any $3$-regular
  loopless multigraph), even spanning subgraphs have vertex degrees in $\{0, 2\}$ and decompose
  into pairwise vertex-disjoint and edge-disjoint cycles.

## Source correspondence

In `arXiv:2409.11109v4` (`IsingCheck-arxiv-vf.tex`):
- Section I, equation (1) (`\label{eq_partition1}`, lines 275–283): `edgeSpinProd`,
  `edgeSpinProd_eq_of_isLink`, `edgeSpinProd_orientation`, `edgeSpinProd_sq`,
  `edgeSpinProd_eq_one_or_neg_one`, `isingPartition`, `isingPartition_eq_sum_orientation`.
- Section I, equation (2) (`\label{eq:partition_looppol}`, lines 284–303) and Section I.B,
  Footnote 2 (lines 966–982): `exp_mul_isingSpin_eq_cosh_add_sinh`,
  `isingPartition_eq_two_pow_mul_sum_even`,
  `isingPartition_eq_two_pow_mul_prod_cosh_mul_loopPolynomial`,
  `isingPartition_eq_zero_iff_loopPolynomial_eq_zero`,
  `isingPartition_real_eq_two_pow_div_prod_sqrt_mul_loopPolynomial`,
  `two_pow_mul_loopPolynomial_eq_sum_spin`, `loopPolynomial_eq_inv_two_pow_mul_sum_spin`,
  `loopPolynomial_eq_inv_two_pow_sum_univ`.
- Section I, unnumbered loop-polynomial definition (lines 295–306) and Section I.A
  (`\label{sec:orientation}`, line 567): `edgeFinsetSubgraph`,
  `isEven_edgeFinsetSubgraph_empty`, `empty_mem_filter_isEven`, `edgeFinsetSpanningEquiv`,
  `evenEdgeFinsetEquiv`, `loopPolynomial`, `loopPolynomial_eq_sum_spanningSubgraph`,
  `loopPolynomial_const`, `loopPolynomial_zero`, `loopPolynomial_star`,
  `loopPolynomial_star_eq_zero_iff`, `isEven_iff_degree_zero_or_two_of_le_three`,
  `isEven_iff_exists_vertexDisjoint_cycle_decomposition_of_le_three`,
  `isEven_iff_exists_vertexDisjoint_cycle_decomposition_of_cubic`.
- Section I.B, Footnote 2 low-temperature expansion (lines 984–994):
  `isingPartition_eq_exp_sum_mul_sum_domainWall`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_11109

attribute [local instance 10] Classical.propDecidable

open Finset Function Set Graph

section EdgeSpinAndPartition

variable {V E : Type*}

/-- Unordered edge spin product $\sigma_{s(e)} \sigma_{t(e)} \in \{-1, 1\} \subseteq \mathbb{R}$
along an actual edge $e \in E(G)$ for a spin configuration $\sigma : V(G) \to \mathrm{Bool}$,
defined orientation-independently via `Sym2.lift` on `G.edgeEnds e`. -/
noncomputable def edgeSpinProd (G : Graph V E) (σ : V(G) → Bool) (e : E(G)) : ℝ :=
  Sym2.lift ⟨fun x y ↦ ProbabilityTheory.isingSpin (σ x) * ProbabilityTheory.isingSpin (σ y),
    fun _ _ ↦ mul_comm _ _⟩ (G.edgeEnds e)

/-- Definitional unfolding of `edgeSpinProd`. -/
theorem edgeSpinProd_def (G : Graph V E) (σ : V(G) → Bool) (e : E(G)) :
    edgeSpinProd G σ e =
      Sym2.lift ⟨fun x y ↦ ProbabilityTheory.isingSpin (σ x) * ProbabilityTheory.isingSpin (σ y),
        fun _ _ ↦ mul_comm _ _⟩ (G.edgeEnds e) := by rfl

/-- Along any link $G.\mathrm{IsLink}\; e\; x\; y$ between actual vertices $x, y \in V(G)$, the
unordered edge spin product equals $\sigma_x \sigma_y$. -/
theorem edgeSpinProd_eq_of_isLink (G : Graph V E) (σ : V(G) → Bool) {e : E(G)} {x y : V(G)}
    (h : G.IsLink e.1 x.1 y.1) :
    edgeSpinProd G σ e = ProbabilityTheory.isingSpin (σ x) * ProbabilityTheory.isingSpin (σ y) := by
  have he : G.edgeEnds e = s(x, y) := (G.edgeEnds_eq_iff_isLink e x y).mpr h
  rw [edgeSpinProd_def, he]; rfl

/-- For any orientation $o$ of $G$, the edge spin product on $e \in E(G)$ equals the product of the
spins at its chosen tail and head, showing independence of edge orientation. -/
theorem edgeSpinProd_orientation (G : Graph V E) (o : G.Orientation) (σ : V(G) → Bool)
    (e : E(G)) :
    edgeSpinProd G σ e =
      ProbabilityTheory.isingSpin (σ (o.tail e)) * ProbabilityTheory.isingSpin (σ (o.head e)) :=
  edgeSpinProd_eq_of_isLink G σ (o.isLink e)

/-- Every edge spin product squares to $1$. -/
@[simp, grind =] theorem edgeSpinProd_sq (G : Graph V E) (σ : V(G) → Bool) (e : E(G)) :
    edgeSpinProd G σ e ^ 2 = 1 := by
  rw [edgeSpinProd_orientation G (Orientation.ofEdgeEnds G), mul_pow,
    ProbabilityTheory.isingSpin_sq, ProbabilityTheory.isingSpin_sq, mul_one]

/-- Every edge spin product takes values in $\{1, -1\}$. -/
theorem edgeSpinProd_eq_one_or_neg_one (G : Graph V E) (σ : V(G) → Bool) (e : E(G)) :
    edgeSpinProd G σ e = 1 ∨ edgeSpinProd G σ e = -1 :=
  sq_eq_one_iff.mp (edgeSpinProd_sq G σ e)

/-- Global Boolean spin negation $\sigma \mapsto \neg\sigma$ preserves every unordered edge spin
product, reflecting the global $\mathbb{Z}_2$ symmetry of the zero-field Ising model. -/
theorem edgeSpinProd_not (G : Graph V E) (σ : V(G) → Bool) (e : E(G)) :
    edgeSpinProd G (fun v ↦ !σ v) e = edgeSpinProd G σ e := by
  rw [edgeSpinProd_orientation G (Orientation.ofEdgeEnds G),
    edgeSpinProd_orientation G (Orientation.ofEdgeEnds G)]
  cases σ ((Orientation.ofEdgeEnds G).tail e)
  · cases σ ((Orientation.ofEdgeEnds G).head e)
    · simp
    · simp
  · cases σ ((Orientation.ofEdgeEnds G).head e)
    · simp
    · simp

/-- Inhomogeneous Ising partition function
$Z_G[\{y_e\}] = \sum_\sigma \prod_{e \in E(G)} \exp(y_e \sigma_{s(e)} \sigma_{t(e)})$
on a finite multigraph $G$ with complex edge couplings $y : E(G) \to \mathbb{C}$. -/
noncomputable def isingPartition (G : Graph V E) [Fintype V(G)] [Fintype E(G)]
    (y : E(G) → ℂ) : ℂ :=
  ∑ σ : V(G) → Bool, ∏ e : E(G), Complex.exp (y e * (edgeSpinProd G σ e : ℂ))

/-- Definitional unfolding of `isingPartition`. -/
theorem isingPartition_def (G : Graph V E) [Fintype V(G)] [Fintype E(G)] (y : E(G) → ℂ) :
    isingPartition G y =
      ∑ σ : V(G) → Bool, ∏ e : E(G), Complex.exp (y e * (edgeSpinProd G σ e : ℂ)) := by rfl

/-- Evaluation of the inhomogeneous Ising partition function using any chosen multigraph orientation
$o$, witnessing complete independence of $Z_G[\{y_e\}]$ from edge orientations. -/
theorem isingPartition_eq_sum_orientation (G : Graph V E) [Fintype V(G)] [Fintype E(G)]
    (o : G.Orientation) (y : E(G) → ℂ) :
    isingPartition G y =
      ∑ σ : V(G) → Bool, ∏ e : E(G),
        Complex.exp (y e * ((ProbabilityTheory.isingSpin (σ (o.tail e)) : ℂ) *
          (ProbabilityTheory.isingSpin (σ (o.head e)) : ℂ))) := by
  rw [isingPartition_def]
  refine Finset.sum_congr rfl fun σ _ ↦ Finset.prod_congr rfl fun e _ ↦ ?_
  rw [edgeSpinProd_orientation G o σ e, Complex.ofReal_mul]

end EdgeSpinAndPartition

section SpanningAndLoopPolynomial

variable {V E : Type*}

/-- Spanning subgraph of $G$ retaining all vertices $V(G)$ and restricting the edges to the finite
subset $F \subseteq E(G)$. -/
def edgeFinsetSubgraph (G : Graph V E) (F : Finset E(G)) : Graph V E :=
  G.restrict (Subtype.val '' (F : Set E(G)))

/-- Definitional unfolding of `edgeFinsetSubgraph`. -/
theorem edgeFinsetSubgraph_def (G : Graph V E) (F : Finset E(G)) :
    edgeFinsetSubgraph G F = G.restrict (Subtype.val '' (F : Set E(G))) := by rfl

/-- `edgeFinsetSubgraph G F` is a spanning subgraph of `G`. -/
theorem edgeFinsetSubgraph_isSpanningSubgraph (G : Graph V E) (F : Finset E(G)) :
    edgeFinsetSubgraph G F ≤s G :=
  ⟨restrict_le, vertexSet_restrict G _⟩

/-- `edgeFinsetSubgraph G F` has the same vertex set as `G`. -/
@[simp, grind =] theorem vertexSet_edgeFinsetSubgraph (G : Graph V E) (F : Finset E(G)) :
    V(edgeFinsetSubgraph G F) = V(G) := by rfl

/-- The edge set of `edgeFinsetSubgraph G F` is the image of `F` in `E`. -/
@[simp, grind =] theorem edgeSet_edgeFinsetSubgraph (G : Graph V E) (F : Finset E(G)) :
    E(edgeFinsetSubgraph G F) = Subtype.val '' (F : Set E(G)) := by
  rw [edgeFinsetSubgraph_def, edgeSet_restrict, inter_eq_right]
  rintro _ ⟨e, _, rfl⟩; exact e.2

/-- Link relation in `edgeFinsetSubgraph G F`. -/
@[simp, grind =] theorem edgeFinsetSubgraph_isLink (G : Graph V E) (F : Finset E(G))
    {e : E} {x y : V} :
    (edgeFinsetSubgraph G F).IsLink e x y ↔
      e ∈ Subtype.val '' (F : Set E(G)) ∧ G.IsLink e x y := by
  rw [edgeFinsetSubgraph_def, restrict_isLink]

/-- The empty edge finset gives the edgeless spanning subgraph on `V(G)`. -/
@[simp, grind =] theorem edgeFinsetSubgraph_empty (G : Graph V E) :
    edgeFinsetSubgraph G ∅ = Graph.noEdge V(G) E :=
  Graph.ext (by simp) fun e x y ↦ by simp

/-- The empty edge subset always induces an even spanning subgraph. -/
theorem isEven_edgeFinsetSubgraph_empty (G : Graph V E) :
    (edgeFinsetSubgraph G ∅).IsEven := by
  simp [isEven_noEdge]

/-- The empty edge subset always belongs to the filtered finset of even spanning subgraphs. -/
theorem empty_mem_filter_isEven (G : Graph V E) [Fintype E(G)] :
    (∅ : Finset E(G)) ∈
      Finset.univ.filter (fun F : Finset E(G) ↦ (edgeFinsetSubgraph G F).IsEven) := by
  simp [isEven_noEdge]

/-- On a multigraph with finitely many actual edges, restricting to `Finset.univ` recovers `G`. -/
@[simp] theorem edgeFinsetSubgraph_univ (G : Graph V E) [Fintype E(G)] :
    edgeFinsetSubgraph G Finset.univ = G :=
  (edgeFinsetSubgraph_isSpanningSubgraph G Finset.univ).ext_of_edgeSet (by ext e; simp)

/-- Canonical equivalence between finite subsets of `E(G)` and spanning subgraphs `H ≤s G`. -/
noncomputable def edgeFinsetSpanningEquiv (G : Graph V E) [Fintype E(G)] :
    Finset E(G) ≃ {H : Graph V E // H ≤s G} where
  toFun F := ⟨edgeFinsetSubgraph G F, edgeFinsetSubgraph_isSpanningSubgraph G F⟩
  invFun H := Finset.univ.filter fun e : E(G) ↦ e.1 ∈ E(H.1)
  left_inv F := by ext e; simp
  right_inv := by
    rintro ⟨H, hHG⟩
    refine Subtype.ext <|
      (Compatible.of_le_le (edgeFinsetSubgraph_isSpanningSubgraph G _).le hHG.le).ext
        hHG.vertexSet_eq.symm ?_
    ext x
    rw [edgeSet_edgeFinsetSubgraph]
    exact ⟨by rintro ⟨e, heF, rfl⟩; simpa using heF,
      fun hxH ↦ ⟨⟨x, hHG.le.edgeSet_mono hxH⟩, by simp [hxH], rfl⟩⟩

/-- Forward application of `edgeFinsetSpanningEquiv`. -/
@[simp] theorem coe_edgeFinsetSpanningEquiv_apply (G : Graph V E) [Fintype E(G)]
    (F : Finset E(G)) :
    (edgeFinsetSpanningEquiv G F : Graph V E) = edgeFinsetSubgraph G F := by rfl

/-- Membership in the inverse of `edgeFinsetSpanningEquiv`. -/
@[simp] theorem mem_edgeFinsetSpanningEquiv_symm_iff (G : Graph V E) [Fintype E(G)]
    (H : {H : Graph V E // H ≤s G}) (e : E(G)) :
    e ∈ (edgeFinsetSpanningEquiv G).symm H ↔ e.1 ∈ E(H.1) := by simp [edgeFinsetSpanningEquiv]

/-- Canonical equivalence between edge finsets inducing an even spanning subgraph and even spanning
subgraphs `H ≤s G`. -/
noncomputable def evenEdgeFinsetEquiv (G : Graph V E) [Fintype E(G)] :
    {F : Finset E(G) // (edgeFinsetSubgraph G F).IsEven} ≃
      {H : Graph V E // H ≤s G ∧ H.IsEven} :=
  ((edgeFinsetSpanningEquiv G).subtypeEquiv (q := fun H ↦ H.1.IsEven) fun _ ↦ Iff.rfl).trans
    ⟨fun H ↦ ⟨H.1.1, H.1.2, H.2⟩, fun H ↦ ⟨⟨H.1, H.2.1⟩, H.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Forward coercion of `evenEdgeFinsetEquiv`. -/
@[simp] theorem coe_evenEdgeFinsetEquiv_apply (G : Graph V E) [Fintype E(G)]
    (F : {F : Finset E(G) // (edgeFinsetSubgraph G F).IsEven}) :
    (evenEdgeFinsetEquiv G F : Graph V E) = edgeFinsetSubgraph G F.1 := by rfl

/-- Membership in the inverse of `evenEdgeFinsetEquiv`. -/
@[simp] theorem mem_evenEdgeFinsetEquiv_symm_iff (G : Graph V E) [Fintype E(G)]
    (H : {H : Graph V E // H ≤s G ∧ H.IsEven}) (e : E(G)) :
    e ∈ ((evenEdgeFinsetEquiv G).symm H).1 ↔ e.1 ∈ E(H.1) := by
  change e ∈ (edgeFinsetSpanningEquiv G).symm ⟨H.1, H.2.1⟩ ↔ e.1 ∈ E(H.1)
  exact mem_edgeFinsetSpanningEquiv_symm_iff G ⟨H.1, H.2.1⟩ e

/-- Local finite-type instance on spanning subgraphs of a multigraph with finitely many edges. -/
noncomputable local instance instFintypeSpanningSubgraph (G : Graph V E) [Fintype E(G)] :
    Fintype {H : Graph V E // H ≤s G} :=
  Fintype.ofEquiv (Finset E(G)) (edgeFinsetSpanningEquiv G)

/-- Local finite-type instance on even spanning subgraphs of a multigraph with finitely many
edges. -/
noncomputable local instance instFintypeEvenSpanningSubgraph (G : Graph V E) [Fintype E(G)] :
    Fintype {H : Graph V E // H ≤s G ∧ H.IsEven} :=
  Fintype.ofEquiv _ (evenEdgeFinsetEquiv G)

/-- Inhomogeneous loop polynomial
$P_G(\{Y_e\}) = \sum_{F \subseteq E(G),\, \mathrm{IsEven}(G|_F)} \prod_{e \in F} Y_e$
of a multigraph $G$ with finitely many actual edges. -/
noncomputable def loopPolynomial (G : Graph V E) [Fintype E(G)] (Y : E(G) → ℂ) : ℂ :=
  ∑ F ∈ Finset.univ.filter (fun F : Finset E(G) ↦ (edgeFinsetSubgraph G F).IsEven),
    ∏ e ∈ F, Y e

/-- Definitional unfolding of `loopPolynomial`. -/
theorem loopPolynomial_def (G : Graph V E) [Fintype E(G)] (Y : E(G) → ℂ) :
    loopPolynomial G Y =
      ∑ F ∈ Finset.univ.filter (fun F : Finset E(G) ↦ (edgeFinsetSubgraph G F).IsEven),
        ∏ e ∈ F, Y e := by rfl

/-- Expansion of `loopPolynomial` directly over even spanning subgraphs `H ≤s G`. -/
theorem loopPolynomial_eq_sum_spanningSubgraph (G : Graph V E) [Fintype E(G)] (Y : E(G) → ℂ) :
    loopPolynomial G Y =
      ∑ H : {H : Graph V E // H ≤s G ∧ H.IsEven},
        ∏ e ∈ Finset.univ.filter (fun e : E(G) ↦ e.1 ∈ E(H.1)), Y e := by
  rw [loopPolynomial_def, ← Finset.sum_coe_sort]
  have hsub :
      (∑ F : (Finset.univ.filter fun F : Finset E(G) ↦ (edgeFinsetSubgraph G F).IsEven),
        ∏ e ∈ F.1, Y e) =
      ∑ F : {F : Finset E(G) // (edgeFinsetSubgraph G F).IsEven}, ∏ e ∈ F.1, Y e :=
    Fintype.sum_equiv (Equiv.subtypeEquivRight fun F ↦ by simp) _ _ fun _ ↦ rfl
  rw [hsub, ← (evenEdgeFinsetEquiv G).sum_comp]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  have hF : Finset.univ.filter (fun e : E(G) ↦ e.1 ∈ E((evenEdgeFinsetEquiv G F).1)) = F.1 := by
    ext e; simp
  rw [hF]

/-- Homogeneous-coupling evaluation of `loopPolynomial`: when every edge has weight $Y$, each even
edge subset $F \subseteq E(G)$ contributes $Y^{|F|}$. -/
theorem loopPolynomial_const (G : Graph V E) [Fintype E(G)] (Y : ℂ) :
    loopPolynomial G (fun _ ↦ Y) =
      ∑ F ∈ Finset.univ.filter (fun F : Finset E(G) ↦ (edgeFinsetSubgraph G F).IsEven),
        Y ^ F.card := by
  simp [loopPolynomial_def]

/-- Normalization $P_G(0) = 1$: only the empty spanning subgraph contributes at zero weights. -/
@[simp] theorem loopPolynomial_zero (G : Graph V E) [Fintype E(G)] :
    loopPolynomial G 0 = 1 := by
  rw [loopPolynomial_def]
  refine (Finset.sum_eq_single (∅ : Finset E(G)) (fun F _ hne ↦ ?_) (fun hnot ↦ ?_)).trans
    Finset.prod_empty
  · obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    exact Finset.prod_eq_zero he rfl
  · exact absurd (empty_mem_filter_isEven G) hnot

/-- Complex conjugation commutes with `loopPolynomial` because all coefficients of the loop
polynomial are equal to $1$ (real). -/
theorem loopPolynomial_star (G : Graph V E) [Fintype E(G)] (Y : E(G) → ℂ) :
    loopPolynomial G (fun e ↦ star (Y e)) = star (loopPolynomial G Y) := by
  rw [loopPolynomial_def, loopPolynomial_def, star_sum]
  exact Finset.sum_congr rfl fun F _ ↦ (star_prod F Y).symm

/-- Conjugation symmetry of the zero locus of `loopPolynomial`:
$P_G(\{\overline{Y_e}\}) = 0 \iff P_G(\{Y_e\}) = 0$. -/
theorem loopPolynomial_star_eq_zero_iff (G : Graph V E) [Fintype E(G)] (Y : E(G) → ℂ) :
    loopPolynomial G (fun e ↦ star (Y e)) = 0 ↔ loopPolynomial G Y = 0 := by
  rw [loopPolynomial_star, star_eq_zero]

end SpanningAndLoopPolynomial

section SpinSumAndHighTemp

variable {V E : Type*}

/-- Product of unordered edge spin products over $F \subseteq E(G)$ equals the product over vertices
$v \in V(G)$ of $\sigma_v^{\deg_{G|_F}(v)}$, where each loop in $F$ contributes $2$. -/
private lemma prod_edgeSpinProd_eq_prod_degree (G : Graph V E) [Fintype V(G)]
    (F : Finset E(G)) (σ : V(G) → Bool) :
    (∏ e ∈ F, (edgeSpinProd G σ e : ℂ)) =
      ∏ v : V(G), (ProbabilityTheory.isingSpin (σ v) : ℂ) ^
        ((edgeFinsetSubgraph G F).degree v.1) := by
  rw [edgeFinsetSubgraph_def]
  let H := G.restrict (Subtype.val '' (F : Set E(G)))
  have hHG : H ≤ G := restrict_le
  have hEH : E(H) = Subtype.val '' (F : Set E(G)) := edgeSet_edgeFinsetSubgraph G F
  let f : F → E(H) := fun e ↦ ⟨e.1.1, hEH ▸ ⟨e.1, e.2, rfl⟩⟩
  have hf_inj : Function.Injective f := fun a b h ↦
    Subtype.ext (Subtype.ext (congrArg (Subtype.val : E(H) → E) h))
  have hf_surj : Function.Surjective f := fun e ↦ by
    have he : e.1 ∈ Subtype.val '' (F : Set E(G)) := hEH ▸ e.2
    obtain ⟨a, haF, haEq⟩ := he
    exact ⟨⟨a, haF⟩, Subtype.ext haEq⟩
  let eEquiv : F ≃ E(H) := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  let _ : Fintype V(H) := ‹Fintype V(G)›
  let _ : Fintype E(H) := Fintype.ofEquiv F eEquiv
  let o := Orientation.ofEdgeEnds G
  let oH : H.Orientation := o.restrict hHG
  let g : V(H) → ℂ := fun v ↦ (ProbabilityTheory.isingSpin (σ v) : ℂ)
  have hhead : (∏ e : E(H), g (oH.head e)) = ∏ v : V(H), g v ^ oH.indegree v := by
    rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := oH.head) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    have hcongr : (∏ e ∈ Finset.univ.filter (fun e : E(H) ↦ oH.head e = v), g (oH.head e)) =
        ∏ _e ∈ Finset.univ.filter (fun e : E(H) ↦ oH.head e = v), g v :=
      Finset.prod_congr rfl fun e he ↦ by rw [(Finset.mem_filter.mp he).2]
    rw [hcongr, Finset.prod_const, ← oH.indegree_def]
  have htail : (∏ e : E(H), g (oH.tail e)) = ∏ v : V(H), g v ^ oH.outdegree v := by
    rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := oH.tail) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    have hcongr : (∏ e ∈ Finset.univ.filter (fun e : E(H) ↦ oH.tail e = v), g (oH.tail e)) =
        ∏ _e ∈ Finset.univ.filter (fun e : E(H) ↦ oH.tail e = v), g v :=
      Finset.prod_congr rfl fun e he ↦ by rw [(Finset.mem_filter.mp he).2]
    rw [hcongr, Finset.prod_const, ← oH.outdegree_def]
  have hdeg : (∏ v : V(G), (ProbabilityTheory.isingSpin (σ v) : ℂ) ^ (H.degree v.1)) =
      (∏ e : E(H), g (oH.tail e) * g (oH.head e)) := by
    calc
      (∏ v : V(H), g v ^ (H.degree v.1)) =
          ∏ v : V(H), (g v ^ oH.outdegree v * g v ^ oH.indegree v) :=
        Finset.prod_congr rfl fun v _ ↦ by
          rw [← oH.indegree_add_outdegree_eq_degree v, add_comm, pow_add]
      _ = (∏ v : V(H), g v ^ oH.outdegree v) * (∏ v : V(H), g v ^ oH.indegree v) :=
        Finset.prod_mul_distrib
      _ = (∏ e : E(H), g (oH.tail e)) * (∏ e : E(H), g (oH.head e)) := by rw [htail, hhead]
      _ = ∏ e : E(H), (g (oH.tail e) * g (oH.head e)) := Finset.prod_mul_distrib.symm
  rw [hdeg, ← eEquiv.prod_comp, ← Finset.prod_coe_sort F]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  have ht : (oH.tail (eEquiv e) : V(G)) = o.tail e.1 := Subtype.ext (o.coe_restrict_tail hHG _)
  have hh : (oH.head (eEquiv e) : V(G)) = o.head e.1 := Subtype.ext (o.coe_restrict_head hHG _)
  rw [edgeSpinProd_orientation G o σ e.1, Complex.ofReal_mul]
  dsimp only [g]
  rw [ht, hh]

/-- Summing $\prod_{e \in F} \sigma_{s(e)}\sigma_{t(e)}$ over all Boolean spin configurations gives
$2^{|V(G)|}$ when $G|_F$ is an even spanning subgraph and $0$ otherwise. -/
private lemma sum_spin_prod_edgeSpinProd (G : Graph V E) [Fintype V(G)] (F : Finset E(G)) :
    (∑ σ : V(G) → Bool, ∏ e ∈ F, (edgeSpinProd G σ e : ℂ)) =
      if (edgeFinsetSubgraph G F).IsEven then (2 : ℂ) ^ Fintype.card V(G) else 0 := by
  simp_rw [prod_edgeSpinProd_eq_prod_degree G F]
  rw [← Fintype.prod_sum
    (fun (v : V(G)) (b : Bool) ↦
      (ProbabilityTheory.isingSpin b : ℂ) ^ ((edgeFinsetSubgraph G F).degree v.1))]
  have hbool (d : ℕ) :
      (∑ b : Bool, (ProbabilityTheory.isingSpin b : ℂ) ^ d) = if Even d then 2 else 0 := by
    rw [Fintype.sum_bool, ProbabilityTheory.isingSpin_true, ProbabilityTheory.isingSpin_false,
      Complex.ofReal_one, Complex.ofReal_neg, Complex.ofReal_one, one_pow]
    by_cases hd : Even d
    · simp only [hd, ↓reduceIte, hd.neg_one_pow]
      norm_num
    · simp only [hd, ↓reduceIte, (Nat.not_even_iff_odd.mp hd).neg_one_pow, add_neg_cancel]
  simp_rw [hbool]
  have hfinE : Finite E(edgeFinsetSubgraph G F) := by
    rw [edgeSet_edgeFinsetSubgraph]
    exact Set.toFinite _
  have heven_iff :
      (edgeFinsetSubgraph G F).IsEven ↔
        ∀ v : V(G), Even ((edgeFinsetSubgraph G F).degree v.1) := by
    rw [isEven_iff_forall_even_degree]
    exact ⟨fun h v ↦ h v.1 v.2, fun h x hx ↦ h ⟨x, hx⟩⟩
  by_cases hEven : (edgeFinsetSubgraph G F).IsEven
  · simp only [hEven, ↓reduceIte]
    have hall := heven_iff.mp hEven
    calc
      (∏ v : V(G), if Even ((edgeFinsetSubgraph G F).degree v.1) then (2 : ℂ) else 0) =
          ∏ _v : V(G), (2 : ℂ) := Finset.prod_congr rfl fun v _ ↦ by simp [hall v]
      _ = (2 : ℂ) ^ Fintype.card V(G) := by simp
  · simp only [hEven, ↓reduceIte]
    rw [heven_iff, not_forall] at hEven
    obtain ⟨v, hv⟩ := hEven
    exact Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv])

/-- Master bilinear expansion of $\sum_\sigma \prod_e (A_e + B_e \sigma_{s(e)}\sigma_{t(e)})$ over
even spanning edge subsets $F \subseteq E(G)$. -/
private lemma sum_spin_prod_add_mul_edgeSpinProd (G : Graph V E) [Fintype V(G)] [Fintype E(G)]
    (A B : E(G) → ℂ) :
    (∑ σ : V(G) → Bool, ∏ e : E(G), (A e + B e * (edgeSpinProd G σ e : ℂ))) =
      (2 : ℂ) ^ Fintype.card V(G) *
        ∑ F ∈ Finset.univ.filter (fun F : Finset E(G) ↦ (edgeFinsetSubgraph G F).IsEven),
          (∏ e ∈ F, B e) * (∏ e ∈ Fᶜ, A e) := by
  have hexp (σ : V(G) → Bool) :
      (∏ e : E(G), (A e + B e * (edgeSpinProd G σ e : ℂ))) =
        ∑ F : Finset E(G),
          ((∏ e ∈ F, B e) * (∏ e ∈ Fᶜ, A e)) * ∏ e ∈ F, (edgeSpinProd G σ e : ℂ) := by
    calc
      (∏ e : E(G), (A e + B e * (edgeSpinProd G σ e : ℂ))) =
          ∏ e : E(G), (B e * (edgeSpinProd G σ e : ℂ) + A e) :=
        Finset.prod_congr rfl fun _ _ ↦ add_comm _ _
      _ = ∑ F : Finset E(G),
          (∏ e ∈ F, (B e * (edgeSpinProd G σ e : ℂ))) * (∏ e ∈ Fᶜ, A e) :=
        Fintype.prod_add _ _
      _ = ∑ F : Finset E(G),
          ((∏ e ∈ F, B e) * (∏ e ∈ Fᶜ, A e)) * ∏ e ∈ F, (edgeSpinProd G σ e : ℂ) := by
        refine Finset.sum_congr rfl fun F _ ↦ ?_
        rw [Finset.prod_mul_distrib]
        ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  calc
    (∑ F : Finset E(G), ∑ σ : V(G) → Bool,
        ((∏ e ∈ F, B e) * (∏ e ∈ Fᶜ, A e)) * ∏ e ∈ F, (edgeSpinProd G σ e : ℂ)) =
      ∑ F : Finset E(G),
        ((∏ e ∈ F, B e) * (∏ e ∈ Fᶜ, A e)) *
          (∑ σ : V(G) → Bool, ∏ e ∈ F, (edgeSpinProd G σ e : ℂ)) :=
      Finset.sum_congr rfl fun F _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ F : Finset E(G),
        if (edgeFinsetSubgraph G F).IsEven then
          (2 : ℂ) ^ Fintype.card V(G) * ((∏ e ∈ F, B e) * (∏ e ∈ Fᶜ, A e))
        else 0 := by
      refine Finset.sum_congr rfl fun F _ ↦ ?_
      rw [sum_spin_prod_edgeSpinProd G F]
      split_ifs <;> ring
    _ = (2 : ℂ) ^ Fintype.card V(G) *
        ∑ F ∈ Finset.univ.filter (fun F : Finset E(G) ↦ (edgeFinsetSubgraph G F).IsEven),
          (∏ e ∈ F, B e) * (∏ e ∈ Fᶜ, A e) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, ← Finset.mul_sum]

/-- Universal linearized spin-sum identity for the loop polynomial: for any complex edge weights
$Y : E(G) \to \mathbb{C}$,
$2^{|V(G)|} P_G(\{Y_e\}) = \sum_\sigma \prod_{e \in E(G)} (1 + Y_e \sigma_{s(e)}\sigma_{t(e)})$. -/
theorem two_pow_mul_loopPolynomial_eq_sum_spin (G : Graph V E) [Fintype V(G)] [Fintype E(G)]
    (Y : E(G) → ℂ) :
    ((2 : ℂ) ^ Fintype.card V(G)) * loopPolynomial G Y =
      ∑ σ : V(G) → Bool, ∏ e : E(G), (1 + Y e * (edgeSpinProd G σ e : ℂ)) := by
  rw [sum_spin_prod_add_mul_edgeSpinProd G (fun _ ↦ 1) Y, loopPolynomial_def]
  simp

/-- Normalized linearized spin-sum evaluation of `loopPolynomial` for arbitrary complex edge
weights $Y : E(G) \to \mathbb{C}$. -/
theorem loopPolynomial_eq_inv_two_pow_mul_sum_spin (G : Graph V E) [Fintype V(G)] [Fintype E(G)]
    (Y : E(G) → ℂ) :
    loopPolynomial G Y =
      ((2 : ℂ) ^ Fintype.card V(G))⁻¹ *
        ∑ σ : V(G) → Bool, ∏ e : E(G), (1 + Y e * (edgeSpinProd G σ e : ℂ)) := by
  have h2 : (2 : ℂ) ^ Fintype.card V(G) ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [← two_pow_mul_loopPolynomial_eq_sum_spin G Y, inv_mul_cancel_left₀ h2]

/-- Evaluation of `loopPolynomial` on a multigraph with $V(G) = \mathrm{Set.univ}$ and
$E(G) = \mathrm{Set.univ}$ given explicit endpoint maps $s, t : E \to V$. -/
theorem loopPolynomial_eq_inv_two_pow_sum_univ (G : Graph V E)
    [Fintype V] [Fintype E] [Fintype E(G)]
    (hV : V(G) = Set.univ) (hE : E(G) = Set.univ)
    (s t : E → V) (hst : ∀ e : E, G.IsLink e (s e) (t e)) (Y : E → ℂ) :
    loopPolynomial G (fun e : E(G) ↦ Y e.1) =
      ((2 : ℂ) ^ Fintype.card V)⁻¹ *
        ∑ σ : V → Bool, ∏ e : E,
          (1 + Y e * ((ProbabilityTheory.isingSpin (σ (s e)) : ℂ) *
            (ProbabilityTheory.isingSpin (σ (t e)) : ℂ))) := by
  let _ : Fintype V(G) := Fintype.ofFinite V(G)
  rw [loopPolynomial_eq_inv_two_pow_mul_sum_spin G]
  let vEquiv : V(G) ≃ V :=
    ⟨Subtype.val, fun x ↦ ⟨x, hV.symm ▸ mem_univ x⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let eEquiv : E(G) ≃ E :=
    ⟨Subtype.val, fun e ↦ ⟨e, hE.symm ▸ mem_univ e⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let σEquiv : (V(G) → Bool) ≃ (V → Bool) :=
    ⟨fun σ x ↦ σ (vEquiv.symm x), fun σ x ↦ σ (vEquiv x), fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Fintype.card_congr vEquiv, ← σEquiv.symm.sum_comp]
  congr 1
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [← eEquiv.symm.prod_comp]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  have hlink : G.IsLink (eEquiv.symm e).1 (vEquiv.symm (s e)).1 (vEquiv.symm (t e)).1 := hst e
  rw [edgeSpinProd_eq_of_isLink G (σEquiv.symm σ) hlink, Complex.ofReal_mul]; rfl

/-- Single-spin hyperbolic identity $\exp(y \sigma) = \cosh y + \sigma \sinh y$ for any complex
coupling $y \in \mathbb{C}$ and Boolean spin $b \in \mathrm{Bool}$. -/
theorem exp_mul_isingSpin_eq_cosh_add_sinh (y : ℂ) (b : Bool) :
    Complex.exp (y * (ProbabilityTheory.isingSpin b : ℂ)) =
      Complex.cosh y + (ProbabilityTheory.isingSpin b : ℂ) * Complex.sinh y := by
  cases b
  · rw [ProbabilityTheory.isingSpin_false, Complex.ofReal_neg, Complex.ofReal_one, mul_neg, mul_one,
      neg_one_mul, ← sub_eq_add_neg, Complex.cosh_sub_sinh]
  · rw [ProbabilityTheory.isingSpin_true, Complex.ofReal_one, mul_one, one_mul,
      Complex.cosh_add_sinh]

/-- Division-free high-temperature expansion of the inhomogeneous Ising partition function valid for
all complex edge couplings $y : E(G) \to \mathbb{C}$, including where $\cosh(y_e) = 0$. -/
theorem isingPartition_eq_two_pow_mul_sum_even (G : Graph V E) [Fintype V(G)] [Fintype E(G)]
    (y : E(G) → ℂ) :
    isingPartition G y =
      (2 : ℂ) ^ Fintype.card V(G) *
        ∑ F ∈ Finset.univ.filter (fun F : Finset E(G) ↦ (edgeFinsetSubgraph G F).IsEven),
          (∏ e ∈ F, Complex.sinh (y e)) * (∏ e ∈ Fᶜ, Complex.cosh (y e)) := by
  rw [isingPartition_def, ← sum_spin_prod_add_mul_edgeSpinProd G
    (fun e ↦ Complex.cosh (y e)) (fun e ↦ Complex.sinh (y e))]
  refine Finset.sum_congr rfl fun σ _ ↦ Finset.prod_congr rfl fun e _ ↦ ?_
  rcases edgeSpinProd_eq_one_or_neg_one G σ e with h1 | hm1
  · rw [h1, Complex.ofReal_one, mul_one, mul_one, Complex.cosh_add_sinh]
  · rw [hm1, Complex.ofReal_neg, Complex.ofReal_one, mul_neg, mul_one, mul_neg, mul_one,
      ← sub_eq_add_neg, Complex.cosh_sub_sinh]

/-- Factored high-temperature expansion relating $Z_G[\{y_e\}]$ to $P_G(\{\tanh y_e\})$ whenever
$\cosh(y_e) \neq 0$ for every edge $e \in E(G)$. -/
theorem isingPartition_eq_two_pow_mul_prod_cosh_mul_loopPolynomial (G : Graph V E)
    [Fintype V(G)] [Fintype E(G)] (y : E(G) → ℂ) (hc : ∀ e : E(G), Complex.cosh (y e) ≠ 0) :
    isingPartition G y =
      (2 : ℂ) ^ Fintype.card V(G) * (∏ e : E(G), Complex.cosh (y e)) *
        loopPolynomial G (fun e ↦ Complex.tanh (y e)) := by
  rw [isingPartition_eq_two_pow_mul_sum_even G y, loopPolynomial_def, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  rw [← Finset.prod_mul_prod_compl F (fun e ↦ Complex.cosh (y e)),
    mul_right_comm (∏ e ∈ F, Complex.cosh (y e)) (∏ e ∈ Fᶜ, Complex.cosh (y e))
      (∏ e ∈ F, Complex.tanh (y e)),
    ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  rw [Complex.tanh_eq_sinh_div_cosh, mul_div_cancel₀ _ (hc e)]

/-- Away from the poles $\cosh(y_e) = 0$, the inhomogeneous Ising partition function vanishes if
and only if the loop polynomial vanishes at $Y_e = \tanh(y_e)$. -/
theorem isingPartition_eq_zero_iff_loopPolynomial_eq_zero (G : Graph V E)
    [Fintype V(G)] [Fintype E(G)] (y : E(G) → ℂ) (hc : ∀ e : E(G), Complex.cosh (y e) ≠ 0) :
    isingPartition G y = 0 ↔ loopPolynomial G (fun e ↦ Complex.tanh (y e)) = 0 := by
  rw [isingPartition_eq_two_pow_mul_prod_cosh_mul_loopPolynomial G y hc]
  have hpre : (2 : ℂ) ^ Fintype.card V(G) * (∏ e : E(G), Complex.cosh (y e)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ two_ne_zero) (Finset.prod_ne_zero_iff.mpr fun e _ ↦ hc e)
  exact ⟨fun h ↦ (mul_eq_zero.mp h).resolve_left hpre, fun h ↦ by rw [h, mul_zero]⟩

/-- Every complex Boltzmann weight $w \in \mathbb{C} \setminus \{1, -1\}$ is realized as
$\tanh y$ for an explicit complex coupling $y \in \mathbb{C}$ with $\cosh y \neq 0$. -/
theorem exists_cosh_ne_zero_and_tanh_eq {w : ℂ} (h1 : w ≠ 1) (hm1 : w ≠ -1) :
    ∃ y : ℂ, Complex.cosh y ≠ 0 ∧ Complex.tanh y = w := by
  have h1mw : 1 - w ≠ 0 := sub_ne_zero.mpr h1.symm
  have h1pw : 1 + w ≠ 0 := fun h ↦ hm1 (eq_neg_of_add_eq_zero_right h)
  let z : ℂ := (1 + w) / (1 - w)
  let y : ℂ := Complex.log z / 2
  have hexp2 : Complex.exp (2 * y) = z := by
    rw [show 2 * y = Complex.log z from mul_div_cancel₀ _ two_ne_zero,
      Complex.exp_log (div_ne_zero h1pw h1mw)]
  have hzp1 : z + 1 = 2 / (1 - w) := by
    dsimp [z]
    field_simp [h1mw]
    ring
  have hzm1 : z - 1 = 2 * w / (1 - w) := by
    dsimp [z]
    field_simp [h1mw]
    ring
  have hch : 2 * Complex.cosh y = Complex.exp (-y) * (z + 1) := by
    rw [← hexp2, mul_add, mul_one, ← Complex.exp_add, show -y + 2 * y = y by ring, Complex.cosh]
    ring
  have hsh : 2 * Complex.sinh y = Complex.exp (-y) * (z - 1) := by
    rw [← hexp2, mul_sub, mul_one, ← Complex.exp_add, show -y + 2 * y = y by ring, Complex.sinh]
    ring
  have hcosh_ne : Complex.cosh y ≠ 0 := fun hc0 ↦
    mul_ne_zero (Complex.exp_ne_zero (-y)) (hzp1 ▸ div_ne_zero two_ne_zero h1mw)
      (by rw [← hch, hc0, mul_zero])
  refine ⟨y, hcosh_ne, (Complex.tanh_eq_sinh_div_cosh y).trans ((div_eq_iff hcosh_ne).mpr ?_)⟩
  refine mul_left_cancel₀ (two_ne_zero' ℂ) ?_
  calc
    2 * Complex.sinh y = (Complex.exp (-y) * (2 / (1 - w))) * w := by
      rw [hsh, hzm1]
      ring
    _ = 2 * (w * Complex.cosh y) := by
      rw [← hzp1, ← hch]
      ring

/-- Algebraic identity $1 - \tanh^2 y = (\cosh^2 y)^{-1}$ away from $\cosh y = 0$. -/
theorem one_sub_tanh_sq_eq_inv_cosh_sq {y : ℂ} (hc : Complex.cosh y ≠ 0) :
    1 - Complex.tanh y ^ 2 = (Complex.cosh y ^ 2)⁻¹ := by
  rw [Complex.tanh_eq_sinh_div_cosh, div_pow, one_sub_div (pow_ne_zero 2 hc),
    Complex.cosh_sq_sub_sinh_sq, one_div]

/-- Branch-free squared complex high-temperature expansion of Eq. (2), valid for all complex edge
couplings $y : E(G) \to \mathbb{C}$ with $\cosh(y_e) \neq 0$:
$Z_G[\{y_e\}]^2 = \frac{2^{2|V(G)|}}{\prod_{e \in E(G)} (1 - \tanh^2 y_e)} P_G(\{\tanh y_e\})^2$. -/
theorem isingPartition_sq_eq_div_prod_one_sub_tanh_sq_mul_loopPolynomial_sq (G : Graph V E)
    [Fintype V(G)] [Fintype E(G)] (y : E(G) → ℂ) (hc : ∀ e : E(G), Complex.cosh (y e) ≠ 0) :
    isingPartition G y ^ 2 =
      ((2 : ℂ) ^ (2 * Fintype.card V(G)) /
          ∏ e : E(G), (1 - Complex.tanh (y e) ^ 2)) *
        loopPolynomial G (fun e ↦ Complex.tanh (y e)) ^ 2 := by
  rw [isingPartition_eq_two_pow_mul_prod_cosh_mul_loopPolynomial G y hc, mul_pow, mul_pow]
  congr 1
  have hprod :
      (∏ e : E(G), (1 - Complex.tanh (y e) ^ 2)) =
        ((∏ e : E(G), Complex.cosh (y e)) ^ 2)⁻¹ := by
    have hcongr :
        (∏ e : E(G), (1 - Complex.tanh (y e) ^ 2)) =
          ∏ e : E(G), (Complex.cosh (y e) ^ 2)⁻¹ :=
      Finset.prod_congr rfl fun e _ ↦ one_sub_tanh_sq_eq_inv_cosh_sq (hc e)
    rw [hcongr, Finset.prod_inv_distrib, Finset.prod_pow]
  rw [hprod, div_inv_eq_mul, pow_mul']

/-- Real-coupling high-temperature expansion
$Z_G[\{y_e\}] = \frac{2^{|V(G)|}}{\prod_{e \in E(G)} \sqrt{1 - \tanh^2 y_e}} P_G(\{\tanh y_e\})$,
valid unconditionally for all real edge couplings $y : E(G) \to \mathbb{R}$. -/
theorem isingPartition_real_eq_two_pow_div_prod_sqrt_mul_loopPolynomial (G : Graph V E)
    [Fintype V(G)] [Fintype E(G)] (y : E(G) → ℝ) :
    isingPartition G (fun e ↦ (y e : ℂ)) =
      ((2 : ℂ) ^ Fintype.card V(G) /
          ∏ e : E(G), (Real.sqrt (1 - Real.tanh (y e) ^ 2) : ℂ)) *
        loopPolynomial G (fun e ↦ (Real.tanh (y e) : ℂ)) := by
  have hc (e : E(G)) : Complex.cosh (y e : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_cosh]
    exact Complex.ofReal_ne_zero.mpr (Real.cosh_pos (y e)).ne'
  rw [isingPartition_eq_two_pow_mul_prod_cosh_mul_loopPolynomial G _ hc]
  have htanh : (fun e : E(G) ↦ Complex.tanh (y e : ℂ)) = fun e ↦ (Real.tanh (y e) : ℂ) := by
    funext e
    exact (Complex.ofReal_tanh (y e)).symm
  rw [htanh]
  congr 1
  have hsqrt (e : E(G)) :
      (Real.sqrt (1 - Real.tanh (y e) ^ 2) : ℂ) = (Complex.cosh (y e : ℂ))⁻¹ := by
    have hch_pos : 0 < Real.cosh (y e) := Real.cosh_pos (y e)
    have hid : 1 - Real.tanh (y e) ^ 2 = ((Real.cosh (y e))⁻¹) ^ 2 := by
      rw [Real.tanh_eq_sinh_div_cosh, div_pow]
      have hsq := Real.cosh_sq_sub_sinh_sq (y e)
      field_simp [hch_pos.ne']
      linarith
    rw [hid, Real.sqrt_sq (inv_nonneg.mpr hch_pos.le), Complex.ofReal_inv, Complex.ofReal_cosh]
  simp_rw [hsqrt]
  rw [Finset.prod_inv_distrib, div_inv_eq_mul]

/-- Low-temperature domain-wall expansion of the inhomogeneous Ising partition function:
$Z_G[\{y_e\}] = \exp(\sum_e y_e) \sum_\sigma \prod_{e : \sigma_{s(e)}\sigma_{t(e)} = -1}
\exp(-2 y_e)$. -/
theorem isingPartition_eq_exp_sum_mul_sum_domainWall (G : Graph V E)
    [Fintype V(G)] [Fintype E(G)] (y : E(G) → ℂ) :
    isingPartition G y =
      Complex.exp (∑ e : E(G), y e) *
        ∑ σ : V(G) → Bool,
          ∏ e ∈ Finset.univ.filter (fun e : E(G) ↦ edgeSpinProd G σ e = -1),
            Complex.exp (-2 * y e) := by
  rw [isingPartition_def, Complex.exp_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Finset.prod_filter, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  rcases edgeSpinProd_eq_one_or_neg_one G σ e with h1 | hm1
  · have hne : (1 : ℝ) ≠ -1 := by norm_num
    simp only [h1, hne, ↓reduceIte, Complex.ofReal_one, mul_one]
  · simp only [hm1, ↓reduceIte, ← Complex.exp_add, Complex.ofReal_neg, Complex.ofReal_one]
    congr 1
    ring

end SpinSumAndHighTemp

section CubicCycleDecomposition

variable {V E : Type*}

/-- The first edge of any nonempty walk is incident to its starting vertex. -/
private lemma exists_inc_mem_edges_of_ne_nil {G : Graph V E} {x y : V} (p : G.Walk x y)
    (hp : ¬ p.Nil) : ∃ e ∈ p.edges, G.Inc e x := by
  cases p with
  | nil => exact absurd Walk.nil_nil hp
  | cons e h q => exact ⟨e, by simp, h.inc_left⟩

/-- In a loopless multigraph, every vertex visited by a cycle is incident to at least two distinct
edges of that cycle. -/
private lemma exists_two_inc_of_isCycle_loopless {H : Graph V E} [H.Loopless] {u v : V}
    {c : H.Walk u u} (hc : c.IsCycle) (hv : v ∈ c.support) :
    ∃ e₁ e₂ : E, e₁ ≠ e₂ ∧ e₁ ∈ c.edges ∧ e₂ ∈ c.edges ∧ H.Inc e₁ v ∧ H.Inc e₂ v := by
  cases c with
  | nil => exact absurd rfl hc.ne_nil
  | @cons _ w _ e₀ h₀ p =>
    obtain ⟨hp_path, he₀_not⟩ := (Walk.cons_isCycle_iff e₀ h₀ p).mp hc
    have hp_not_nil : ¬ p.Nil := by
      intro hnil
      exact H.not_isLoopAt e₀ u (hnil.eq ▸ h₀)
    by_cases hvu : v = u
    · subst v
      have hrev_not_nil : ¬ p.reverse.Nil := by
        intro hnil
        have hlen : p.length = 0 := by simpa using Walk.length_eq_zero_iff.mpr hnil
        exact hp_not_nil (Walk.length_eq_zero_iff.mp hlen)
      obtain ⟨e₁, he₁_rev, hinc₁⟩ := exists_inc_mem_edges_of_ne_nil p.reverse hrev_not_nil
      have he₁_p : e₁ ∈ p.edges := by simpa using he₁_rev
      exact ⟨e₀, e₁, fun hEq ↦ he₀_not (hEq ▸ he₁_p), by simp, by simp [he₁_p],
        h₀.inc_left, hinc₁⟩
    · have hv_p : v ∈ p.support := by simpa [hvu] using hv
      by_cases hvw : v = w
      · subst v
        obtain ⟨e₁, he₁_p, hinc₁⟩ := exists_inc_mem_edges_of_ne_nil p hp_not_nil
        exact ⟨e₀, e₁, fun hEq ↦ he₀_not (hEq ▸ he₁_p), by simp, by simp [he₁_p],
          h₀.inc_right, hinc₁⟩
      · obtain ⟨q, r, rfl⟩ := Walk.mem_support_iff_exists_append.mp hv_p
        have hqr_nodup : (q.edges ++ r.edges).Nodup := by
          simpa [Walk.isTrail_def, Walk.edges_append] using hp_path.isTrail
        have hdisj := (List.nodup_append.mp hqr_nodup).2.2
        have hq_rev_not_nil : ¬ q.reverse.Nil := fun hnil ↦ hvw hnil.eq
        have hr_not_nil : ¬ r.Nil := fun hnil ↦ hvu hnil.eq
        obtain ⟨e₁, he₁_qrev, hinc₁⟩ := exists_inc_mem_edges_of_ne_nil q.reverse hq_rev_not_nil
        obtain ⟨e₂, he₂_r, hinc₂⟩ := exists_inc_mem_edges_of_ne_nil r hr_not_nil
        have he₁_q : e₁ ∈ q.edges := by simpa using he₁_qrev
        exact ⟨e₁, e₂, hdisj e₁ he₁_q e₂ he₂_r,
          by simp [he₁_q], by simp [he₂_r], hinc₁, hinc₂⟩

/-- On a loopless multigraph with finitely many edges and maximum degree at most $3$, a spanning
subgraph $H \le_s G$ is even if and only if every vertex has degree $0$ or $2$ in $H$. -/
theorem isEven_iff_degree_zero_or_two_of_le_three (G : Graph V E) [G.Loopless] [Finite E(G)]
    (hdeg : ∀ x ∈ V(G), G.degree x ≤ 3) {H : Graph V E} (hHG : H ≤s G) :
    H.IsEven ↔ ∀ x ∈ V(G), H.degree x = 0 ∨ H.degree x = 2 := by
  have _ : Finite E(H) := Finite.Set.subset E(G) hHG.le.edgeSet_mono
  have _ : H.Loopless := Loopless.anti hHG.le
  rw [H.isEven_iff_forall_even_degree, hHG.vertexSet_eq]
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · have hsub : H.incidenceSet x ⊆ G.incidenceSet x := fun _ he ↦ he.mono hHG.le
    have hle : H.degree x ≤ G.degree x := by
      rw [H.degree_eq_incidenceCount x, G.degree_eq_incidenceCount x,
        H.incidenceCount_def, G.incidenceCount_def]
      exact Set.ncard_le_ncard hsub (G.finite_incidenceSet x)
    have hle3 : H.degree x ≤ 3 := hle.trans (hdeg x hx)
    obtain ⟨m, hm⟩ := h x hx
    omega
  · rcases h x hx with h0 | h2
    · rw [h0]; exact Even.zero
    · rw [h2]; exact even_two

/-- On a finite loopless multigraph of maximum degree at most $3$, a spanning subgraph $H \le_s G$
is even if and only if its edge set partitions into pairwise edge-disjoint and **vertex-disjoint**
cycles of $G$. -/
theorem isEven_iff_exists_vertexDisjoint_cycle_decomposition_of_le_three
    (G : Graph V E) [Finite V(G)] [Finite E(G)] [G.Loopless]
    (hdeg : ∀ x ∈ V(G), G.degree x ≤ 3) {H : Graph V E} (hHG : H ≤s G) :
    H.IsEven ↔
      ∃ (k : ℕ) (C : Fin k → Set E) (V_cyc : Fin k → Set V),
        Pairwise (Disjoint on C) ∧ Pairwise (Disjoint on V_cyc) ∧
        (⋃ i, C i) = E(H) ∧
        ∀ i, ∃ u ∈ V(G), ∃ c : G.Walk u u,
          c.IsCycle ∧ {e | e ∈ c.edges} = C i ∧ {x | x ∈ c.support} = V_cyc i := by
  have _ : Finite V(H) := hHG.vertexSet_eq ▸ inferInstance
  have _ : Finite E(H) := Finite.Set.subset E(G) hHG.le.edgeSet_mono
  have _ : H.Loopless := Loopless.anti hHG.le
  constructor
  · intro hEven
    obtain ⟨k, C, hdisjC, hcov, hcyc⟩ := H.isEven_iff_exists_cycle_decomposition.mp hEven
    choose u hu c hc hCi using hcyc
    refine ⟨k, C, fun i ↦ {x | x ∈ (c i).support}, hdisjC, ?_, hcov, fun i ↦ ?_⟩
    · intro i j hij
      dsimp only [Function.onFun]
      rw [Set.disjoint_left]
      intro v hvi hvj
      obtain ⟨e₁, e₂, he₁₂, he₁, he₂, hinc₁, hinc₂⟩ :=
        exists_two_inc_of_isCycle_loopless (hc i) hvi
      obtain ⟨f₁, f₂, hf₁₂, hf₁, hf₂, hinc₃, hinc₄⟩ :=
        exists_two_inc_of_isCycle_loopless (hc j) hvj
      have hvV : v ∈ V(G) := hHG.vertexSet_eq ▸ (c i).support_subset_vertexSet (hu i) v hvi
      have hne : ∀ {a b}, a ∈ (c i).edges → b ∈ (c j).edges → a ≠ b := fun {a b} ha hb hEq ↦
        Set.disjoint_left.mp (hdisjC hij)
          (hCi i ▸ show a ∈ {e | e ∈ (c i).edges} from ha)
          (hCi j ▸ show a ∈ {e | e ∈ (c j).edges} from hEq ▸ hb)
      let S : Finset E := {e₁, e₂, f₁, f₂}
      have hScard : S.card = 4 := by
        simp [S, he₁₂, hf₁₂, hne he₁ hf₁, hne he₁ hf₂, hne he₂ hf₁, hne he₂ hf₂]
      have hSsub : (S : Set E) ⊆ G.incidenceSet v := by
        intro e heS
        simp only [S, coe_insert, coe_singleton, mem_insert_iff, mem_singleton_iff] at heS
        rcases heS with rfl | rfl | rfl | rfl
        exacts [hinc₁.mono hHG.le, hinc₂.mono hHG.le, hinc₃.mono hHG.le, hinc₄.mono hHG.le]
      have hle4 : 4 ≤ G.degree v := by
        rw [G.degree_eq_incidenceCount v, G.incidenceCount_def, ← hScard, ← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard hSsub (G.finite_incidenceSet v)
      exact absurd (hle4.trans (hdeg v hvV)) (by omega)
    · refine ⟨u i, hHG.vertexSet_eq ▸ hu i, (c i).mapLe hHG.le,
        (Walk.isCycle_mapLe hHG.le (c i)).mpr (hc i), ?_, ?_⟩
      · simpa [Walk.edges_mapLe_eq_edges] using hCi i
      · simp [Walk.support_mapLe_eq_support]
  · rintro ⟨k, C, _, hdisjC, _, hcov, hcyc⟩
    refine H.isEven_iff_exists_cycle_decomposition.mpr ⟨k, C, hdisjC, hcov, fun i ↦ ?_⟩
    obtain ⟨u, hu, c, hc, hCi, _⟩ := hcyc i
    have hed : ∀ e, e ∈ c.edges → e ∈ E(H) := fun e he ↦
      hcov ▸ Set.mem_iUnion.mpr ⟨i, hCi ▸ he⟩
    refine ⟨u, hHG.vertexSet_eq.symm ▸ hu, c.transfer hHG.le hed,
      (Walk.isCycle_transfer hHG.le c hed).mpr hc, ?_⟩
    simpa [Walk.edges_transfer] using hCi

/-- Specialization to cubic ($3$-regular) finite loopless multigraphs: an even spanning subgraph is
precisely a disjoint union of pairwise vertex-disjoint and edge-disjoint cycles. -/
theorem isEven_iff_exists_vertexDisjoint_cycle_decomposition_of_cubic
    (G : Graph V E) [Finite V(G)] [Finite E(G)] [G.Loopless]
    (hreg : G.IsRegularOfDegree 3) {H : Graph V E} (hHG : H ≤s G) :
    H.IsEven ↔
      ∃ (k : ℕ) (C : Fin k → Set E) (V_cyc : Fin k → Set V),
        Pairwise (Disjoint on C) ∧ Pairwise (Disjoint on V_cyc) ∧
        (⋃ i, C i) = E(H) ∧
        ∀ i, ∃ u ∈ V(G), ∃ c : G.Walk u u,
          c.IsCycle ∧ {e | e ∈ c.edges} = C i ∧ {x | x ∈ c.support} = V_cyc i := by
  refine isEven_iff_exists_vertexDisjoint_cycle_decomposition_of_le_three G (fun x hx ↦ ?_) hHG
  rw [G.degree_eq_incidenceCount x, hreg.incidenceCount_eq hx]

end CubicCycleDecomposition

end Papers.arxiv_2409_11109
