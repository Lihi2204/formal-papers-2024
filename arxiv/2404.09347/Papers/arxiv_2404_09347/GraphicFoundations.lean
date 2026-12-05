module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Yu. Lerner, "Matroid variant of
   Matiyasevich formula and its application", arXiv:2404.09347,
   https://arxiv.org/abs/2404.09347. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Matroid.TuttePolynomial
public import PaperLib.Combinatorics.NowhereZeroFlow.GroupFlow
public import PaperLib.Combinatorics.SimpleGraph.ChromaticPolynomial
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Partition.Finpartition

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Graphic and Cographic Polynomials, Edge-Induced Subgraphs, and Faà di Bruno Partition Foundations

This module develops the multigraph chromatic and flow polynomial bridges to graphic and cographic
matroids, edge-induced subgraphs, and the integer-partition / Faà di Bruno enumeration and degree
bounds underlying Section 2.1 of E. Yu. Lerner, *Matroid variant of Matiyasevich formula and its
application* (`arXiv:2404.09347`), proved in Lean with standard Lean axioms:

1. **Multigraph Chromatic Polynomial and Graphic Matroid Bridge**:
   Defines proper vertex colorings `IsProperVertexColoring` and the multigraph chromatic polynomial
   `graphChromaticPoly G = X ^ G.componentCount * G.cycleMatroid.charPoly`, proves loop vanishing,
   the powerset inclusion-exclusion expansion, the proper `q`-coloring evaluation theorem
   `eval_graphChromaticPoly_natCast`, compatibility with `SimpleGraph.chromaticPolynomial`, and the
   falling-factorial closed form on complete multigraphs `completeGraph m`.
2. **Multigraph Flow Polynomial and Tutte's Cographic Flow-Counting Theorem**:
   Defines `graphFlowPoly G = G.bondMatroid.charPoly` and proves by deletion-contraction on
   `E(G).ncard` that `(graphFlowPoly G).eval |A| = G.flowCount A` for every finite-edge multigraph
   `G` and finite abelian group `A`, specializing to oriented `ZMod q` flows.
3. **Edge-Induced Subgraph $H(A)$**:
   Defines `edgeInducedVertices G A` and `edgeInducedSubgraph G A` for arbitrary `A ⊆ E(G)`,
   identifies `(edgeInducedSubgraph G A).cycleMatroid = G.cycleMatroid ↾ A`, and expresses the
   graphic rank, chromatic polynomial, and flow polynomial of `edgeInducedSubgraph G A`.
4. **Integer Partitions, Faà di Bruno Coefficients, and Degree Bounds**:
   Defines partition length `partLength`, intra-part complete-edge count `partEdgeSum`, factorial
   products `partFactProd` and `multFactProd`, the Faà di Bruno set-partition count
   `faaDiBrunoCoeff`, and the shape `finpartitionShape P` of a `Finpartition`; proves that
   `faaDiBrunoCoeff lam` counts `Finpartition`s of `Finset.univ` of shape `lam`, records a
   counterexample to the typographically inverted product printed on line 227, and proves the
   degree-gap bound `partEdgeSum lam + partLength lam ≤ (n - 1) * (n - 2) / 2 + 2` for every
   non-indiscrete partition of `n > 2`.

## Main declarations

* `Papers.arxiv_2404_09347.IsProperVertexColoring`,
  `Papers.arxiv_2404_09347.graphChromaticPoly`,
  `Papers.arxiv_2404_09347.graphChromaticPoly_eq_zero_of_isLoopAt`,
  `Papers.arxiv_2404_09347.graphChromaticPoly_eq_finsum_powerset`,
  `Papers.arxiv_2404_09347.eval_graphChromaticPoly_natCast`,
  `Papers.arxiv_2404_09347.graphChromaticPoly_ofSimpleGraph`,
  `Papers.arxiv_2404_09347.completeGraph`,
  `Papers.arxiv_2404_09347.graphChromaticPoly_completeGraph`.
* `Papers.arxiv_2404_09347.graphFlowPoly`,
  `Papers.arxiv_2404_09347.eval_graphFlowPoly_card`,
  `Papers.arxiv_2404_09347.eval_graphFlowPoly_zmod`.
* `Papers.arxiv_2404_09347.edgeInducedVertices`,
  `Papers.arxiv_2404_09347.edgeInducedSubgraph`,
  `Papers.arxiv_2404_09347.cycleMatroid_edgeInducedSubgraph`,
  `Papers.arxiv_2404_09347.graphFlowPoly_edgeInducedSubgraph`,
  `Papers.arxiv_2404_09347.cycleMatroid_rk_eq_edgeInducedSubgraph`,
  `Papers.arxiv_2404_09347.graphChromaticPoly_edgeInducedSubgraph`.
* `Papers.arxiv_2404_09347.partLength`, `Papers.arxiv_2404_09347.partEdgeSum`,
  `Papers.arxiv_2404_09347.partFactProd`, `Papers.arxiv_2404_09347.multFactProd`,
  `Papers.arxiv_2404_09347.faaDiBrunoCoeff`, `Papers.arxiv_2404_09347.printedFaaCoeff`,
  `Papers.arxiv_2404_09347.finpartitionShape`,
  `Papers.arxiv_2404_09347.card_finpartition_with_shape`,
  `Papers.arxiv_2404_09347.faaDiBrunoCoeff_mul_eq_factorial`,
  `Papers.arxiv_2404_09347.exists_partition_card_finpartition_ne_printedFaaCoeff`,
  `Papers.arxiv_2404_09347.partEdgeSum_add_partLength_le_of_ne_indiscrete`.

## Source correspondence

* Section 2.1 (`main.tex` lines 179–187, 193, 200, 205, 251): graphic and bond matroids,
  chromatic polynomial $P_G(x) = x^{c(G)} \chi_{M_G}(x)$, flow polynomial
  $F_G(x) = \chi_{M_G^*}(x)$, edge-induced subgraph $H(A)$ with $r(A) = |V(A)| - c(A)$, loop
  vanishing, and $P_{K_m}(x)$.
* Section 2.1, Lemma 1 (`\label{flambda}`, `main.tex` lines 219–236): partition statistics
  $\ell(\lambda)$, $s(\lambda)$, $\lambda!$, $|\lambda|!$, Faà di Bruno coefficient $f(\lambda)$,
  and enumeration of set partitions of prescribed block-size partition $\lambda$
  (`card_finpartition_with_shape`).
* Section 2.1, proof of Corollary 2 (`\label{concl2}`, `main.tex` lines 263–271): maximization of
  $g(\lambda) = s(\lambda) + \ell(\lambda)$ on partitions of $n > 2$
  (`partEdgeSum_add_partLength_le_of_ne_indiscrete`).

## Formalization Notes

* In `arXiv:2404.09347` (`main.tex` line 227), the displayed definition of the Faà di Bruno
  coefficient omits the numerator $n!$ and writes $f(\lambda) = \lambda! \times |\lambda|!$ instead
  of the standard quotient $f(\lambda) = n! / (\lambda! \cdot |\lambda|!)$ (cf. G. E. Andrews,
  *The Theory of Partitions*, Theorem 13.2, cited on line 231) required for Lemma 1
  (`\label{flambda}`, line 235). At $n = 3$ and $\lambda = (3)$, there is $1$ one-block partition
  of a $3$-element set whereas $\lambda! \times |\lambda|! = 3! \times 1! = 6$
  (`exists_partition_card_finpartition_ne_printedFaaCoeff`); the repaired definition
  `faaDiBrunoCoeff` satisfies Lemma 1 (`card_finpartition_with_shape`).
-/

public section

open Finset Function Polynomial Set
open scoped Graph Matroid Set.Notation

namespace Papers.arxiv_2404_09347

/-! ### 1. Multigraph Chromatic Polynomial and Graphic Matroid Bridge -/

section ChromaticPoly

variable {α β : Type*}

/-- A vertex coloring `c : V(G) → γ` of a multigraph `G` is proper if every link of `G` has
distinctly colored endpoints. In particular, a multigraph carrying a loop admits no proper vertex
coloring. -/
def IsProperVertexColoring (G : Graph α β) {γ : Type*} (c : V(G) → γ) : Prop :=
  ∀ ⦃e : β⦄ ⦃u v : V(G)⦄, G.IsLink e u.1 v.1 → c u ≠ c v

/-- Unfolding characterization of `IsProperVertexColoring`. -/
theorem isProperVertexColoring_def (G : Graph α β) {γ : Type*} (c : V(G) → γ) :
    IsProperVertexColoring G c ↔
      ∀ ⦃e : β⦄ ⦃u v : V(G)⦄, G.IsLink e u.1 v.1 → c u ≠ c v := by
  rfl

/-- The chromatic polynomial $P_G(X) \in \mathbb{Z}[X]$ of a multigraph `G`, defined via its
graphic cycle matroid as $X^{c(G)} \chi_{M(G)}(X)$. -/
noncomputable def graphChromaticPoly (G : Graph α β) : Polynomial ℤ :=
  Polynomial.X ^ G.componentCount * G.cycleMatroid.charPoly

/-- Unfolding characterization of `graphChromaticPoly`. -/
theorem graphChromaticPoly_def (G : Graph α β) :
    graphChromaticPoly G = Polynomial.X ^ G.componentCount * G.cycleMatroid.charPoly := by
  rfl

/-- If a finite-edge multigraph `G` contains a loop, its chromatic polynomial vanishes. -/
theorem graphChromaticPoly_eq_zero_of_isLoopAt {G : Graph α β} [Finite E(G)] {e : β} {v : α}
    (hl : G.IsLoopAt e v) : graphChromaticPoly G = 0 := by
  have hloop : G.cycleMatroid.IsLoop e := G.cycleMatroid_isLoop_iff_exists_isLoopAt.mpr ⟨v, hl⟩
  rw [graphChromaticPoly_def, hloop.charPoly_eq_zero, mul_zero]

/-- Subset inclusion-exclusion expansion of the multigraph chromatic polynomial over all edge
subsets `A ⊆ E(G)`. -/
theorem graphChromaticPoly_eq_finsum_powerset (G : Graph α β) [Finite V(G)] :
    graphChromaticPoly G =
      ∑ᶠ A ∈ 𝒫 E(G),
        (-1 : Polynomial ℤ) ^ A.ncard * Polynomial.X ^ (G.restrict A).componentCount := by
  have hchar : G.cycleMatroid.charPoly =
      ∑ᶠ A ∈ 𝒫 E(G), (-1 : Polynomial ℤ) ^ A.ncard * Polynomial.X ^ G.cycleMatroid.corank A := by
    rw [G.cycleMatroid.charPoly_def, ← G.cycleMatroid_ground]
    exact finsum_subtype_eq_finsum_cond
      (f := fun A ↦ (-1 : Polynomial ℤ) ^ A.ncard * Polynomial.X ^ G.cycleMatroid.corank A)
      (· ⊆ G.cycleMatroid.E)
  rw [graphChromaticPoly_def, hchar, mul_finsum_mem]
  refine finsum_mem_congr rfl fun A (hA : A ⊆ E(G)) ↦ ?_
  have _ : Finite V(G.restrict A) := by rw [Graph.vertexSet_restrict]; infer_instance
  have hrankG := G.cycleMatroid_rank_add_componentCount
  have hrankA := (G.restrict A).cycleMatroid_rank_add_componentCount
  rw [Graph.vertexSet_restrict, G.cycleMatroid_restrict hA] at hrankA
  have hrkA : (G.cycleMatroid ↾ A).rank = G.cycleMatroid.rk A := by
    rw [← Matroid.rk_ground, Matroid.restrict_ground_eq, Matroid.restrict_rk_eq _ Set.Subset.rfl]
  have hcorank := G.cycleMatroid.rk_add_corank A
  have hexp : G.componentCount + G.cycleMatroid.corank A = (G.restrict A).componentCount := by
    omega
  rw [← mul_left_comm, ← pow_add, hexp]

private def monochromaticEdgeSet (G : Graph α β) {γ : Type*} (c : V(G) → γ) : Set β :=
  {e ∈ E(G) | ∀ ⦃u v : V(G)⦄, G.IsLink e u.1 v.1 → c u = c v}

private theorem isProperVertexColoring_iff_monochromaticEdgeSet_eq_empty (G : Graph α β)
    {γ : Type*} (c : V(G) → γ) :
    IsProperVertexColoring G c ↔ monochromaticEdgeSet G c = ∅ := by
  rw [isProperVertexColoring_def, Set.eq_empty_iff_forall_notMem]
  refine ⟨fun h e ⟨he, hmono⟩ ↦ ?_, fun h e u v hlink hc ↦ h e ⟨hlink.edge_mem, ?_⟩⟩
  · obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet he
    exact h hxy (hmono (u := ⟨x, hxy.left_mem⟩) (v := ⟨y, hxy.right_mem⟩) hxy)
  · intro x y hxy
    rcases hlink.eq_and_eq_or_eq_and_eq hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact (congrArg c (Subtype.ext hx)).symm.trans (hc.trans (congrArg c (Subtype.ext hy)))
    · exact (congrArg c (Subtype.ext hy)).symm.trans (hc.symm.trans (congrArg c (Subtype.ext hx)))

private noncomputable def monochromaticColoringEquiv (G : Graph α β) {A : Set β} (hA : A ⊆ E(G))
    (γ : Type*) :
    {c : V(G) → γ // A ⊆ monochromaticEdgeSet G c} ≃
      ((G.restrict A).toSimpleGraph.ConnectedComponent → γ) := by
  let H := G.restrict A
  have hconst : ∀ (c : V(G) → γ), A ⊆ monochromaticEdgeSet G c →
      ∀ (u v : V(H)), H.toSimpleGraph.Walk u v → c ⟨u.1, u.2⟩ = c ⟨v.1, v.2⟩ := by
    intro c hc u v p
    induction p with
    | nil => rfl
    | @cons a b w hadj _ ih =>
      obtain ⟨_, e, heA, hlink⟩ := hadj
      exact ((hc heA).2 (u := ⟨a.1, a.2⟩) (v := ⟨b.1, b.2⟩) hlink).trans ih
  refine
    { toFun := fun ⟨c, hc⟩ ↦ SimpleGraph.ConnectedComponent.lift (fun u ↦ c ⟨u.1, u.2⟩)
        (fun u v p _ ↦ hconst c hc u v p)
      invFun := fun g ↦ ⟨fun u ↦ g (H.toSimpleGraph.connectedComponentMk ⟨u.1, u.2⟩),
        fun e heA ↦ ⟨hA heA, fun u v hlink ↦ by
          by_cases huv : (⟨u.1, u.2⟩ : V(H)) = ⟨v.1, v.2⟩
          · exact congrArg (fun z : V(H) ↦ g (H.toSimpleGraph.connectedComponentMk z)) huv
          · have hadj : H.toSimpleGraph.Adj ⟨u.1, u.2⟩ ⟨v.1, v.2⟩ := ⟨huv, e, heA, hlink⟩
            exact congrArg g (SimpleGraph.ConnectedComponent.sound hadj.reachable)⟩⟩
      left_inv := fun ⟨c, _⟩ ↦ Subtype.ext (funext fun _ ↦ rfl)
      right_inv := fun g ↦ funext fun C ↦ by
        induction C using SimpleGraph.ConnectedComponent.ind with | h u => rfl }

/-- Evaluating `graphChromaticPoly G` at any natural number `q` counts the proper vertex colorings
of `G` with `q` colors. -/
theorem eval_graphChromaticPoly_natCast (G : Graph α β) [Finite V(G)] [Finite E(G)] (q : ℕ) :
    (graphChromaticPoly G).eval (q : ℤ) =
      (Nat.card {c : V(G) → Fin q // IsProperVertexColoring G c} : ℤ) := by
  classical
  let _ : Fintype V(G) := Fintype.ofFinite V(G)
  have hEfin : E(G).Finite := Set.toFinite E(G)
  rw [graphChromaticPoly_eq_finsum_powerset G,
    finsum_mem_eq_finite_toFinset_sum _ hEfin.powerset, eval_finsetSum]
  have hterm : ∀ A ∈ hEfin.powerset.toFinset,
      ((-1 : Polynomial ℤ) ^ A.ncard * Polynomial.X ^ (G.restrict A).componentCount).eval (q : ℤ) =
        ∑ c : V(G) → Fin q, if A ⊆ monochromaticEdgeSet G c then (-1 : ℤ) ^ A.ncard else 0 := by
    intro A hAmem
    have hA : A ⊆ E(G) := hEfin.powerset.mem_toFinset.mp hAmem
    have _ : Finite V(G.restrict A) := by rw [Graph.vertexSet_restrict]; infer_instance
    have _ : Finite (G.restrict A).toSimpleGraph.ConnectedComponent :=
      Finite.of_surjective (G.restrict A).toSimpleGraph.connectedComponentMk
        fun C ↦ C.ind fun u ↦ ⟨u, rfl⟩
    simp only [eval_mul, eval_pow, eval_neg, eval_one, eval_X]
    have hcard : (q : ℤ) ^ (G.restrict A).componentCount =
        (Fintype.card {c : V(G) → Fin q // A ⊆ monochromaticEdgeSet G c} : ℤ) := by
      rw [← Nat.cast_pow, ← Nat.card_eq_fintype_card,
        Nat.card_congr (monochromaticColoringEquiv G hA (Fin q)),
        Nat.card_fun, Nat.card_fin, ← (G.restrict A).componentCount_eq_natCard_toSimpleGraph]
    rw [hcard, Fintype.card_subtype, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  have Dinner : ∀ c : V(G) → Fin q,
      (∑ A ∈ hEfin.powerset.toFinset,
          if A ⊆ monochromaticEdgeSet G c then (-1 : ℤ) ^ A.ncard else 0) =
        if IsProperVertexColoring G c then 1 else 0 := by
    intro c
    let M := monochromaticEdgeSet G c
    have hME : M ⊆ E(G) := fun _ he ↦ he.1
    have hMfin : M.Finite := hEfin.subset hME
    have hsub : hMfin.powerset.toFinset ⊆ hEfin.powerset.toFinset := fun A hA ↦
      hEfin.powerset.mem_toFinset.mpr ((hMfin.powerset.mem_toFinset.mp hA).trans hME)
    have hrestrict : ∑ A ∈ hEfin.powerset.toFinset,
        (if A ⊆ M then (-1 : ℤ) ^ A.ncard else 0) =
        ∑ A ∈ hMfin.powerset.toFinset, (-1 : ℤ) ^ A.ncard := by
      rw [← Finset.sum_subset (f := fun A ↦ if A ⊆ M then (-1 : ℤ) ^ A.ncard else 0) hsub
        (fun A _ hnot ↦ ite_eq_right_iff.mpr fun hAM ↦
          (hnot (hMfin.powerset.mem_toFinset.mpr hAM)).elim)]
      exact Finset.sum_congr rfl fun A hA ↦ ite_eq_left_iff.mpr fun hnot ↦
        (hnot (hMfin.powerset.mem_toFinset.mp hA)).elim
    change (∑ A ∈ hEfin.powerset.toFinset, if A ⊆ M then (-1 : ℤ) ^ A.ncard else 0) = _
    rw [hrestrict, isProperVertexColoring_iff_monochromaticEdgeSet_eq_empty]
    by_cases hM : M = ∅
    · have hMc : monochromaticEdgeSet G c = ∅ := hM
      have hsingle : hMfin.powerset.toFinset = {∅} := by ext A; simp [hM]
      simp [hsingle, hMc]
    · have hMc : monochromaticEdgeSet G c ≠ ∅ := hM
      simp only [hMc, ↓reduceIte]
      obtain ⟨e, heM⟩ := Set.nonempty_iff_ne_empty.mpr hM
      rw [← finsum_mem_eq_finite_toFinset_sum _ hMfin.powerset,
        finsum_mem_powerset_sdiff_elem hMfin heM]
      have hneg : ∀ A ∈ 𝒫 (M \ {e}),
          (-1 : ℤ) ^ (insert e A).ncard = (-1 : ℤ) * (-1 : ℤ) ^ A.ncard := fun A hA ↦ by
        rw [Set.ncard_insert_of_notMem (fun h ↦ (hA h).2 rfl) (hMfin.sdiff.subset hA), pow_succ']
      rw [finsum_mem_congr rfl hneg, ← mul_finsum_mem, neg_one_mul, add_neg_cancel]
  rw [Finset.sum_congr rfl fun c _ ↦ Dinner c]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun c _ ↦ by split_ifs <;> simp

/-- Viewing a finite simple graph `H` as a multigraph via `Graph.ofSimpleGraph` preserves the
chromatic polynomial. -/
theorem graphChromaticPoly_ofSimpleGraph {V : Type*} [Finite V] (H : SimpleGraph V) :
    graphChromaticPoly (Graph.ofSimpleGraph H) = H.chromaticPolynomial := by
  have _ : Finite V(Graph.ofSimpleGraph H) := by
    rw [Graph.vertexSet_ofSimpleGraph]; infer_instance
  have _ : Finite (Sym2 V) := Finite.of_surjective (fun p : V × V ↦ s(p.1, p.2))
    fun z ↦ Sym2.ind (fun a b ↦ ⟨(a, b), rfl⟩) z
  have _ : Finite E(Graph.ofSimpleGraph H) := Subtype.finite
  refine SimpleGraph.eq_chromaticPolynomial_of_eval_natCast_natCard fun q ↦ ?_
  rw [eval_graphChromaticPoly_natCast]
  have heqv : {c : V(Graph.ofSimpleGraph H) → Fin q //
      IsProperVertexColoring (Graph.ofSimpleGraph H) c} ≃ H.Coloring (Fin q) :=
    { toFun := fun ⟨c, hc⟩ ↦ SimpleGraph.Coloring.mk (fun v ↦ c ⟨v, Set.mem_univ v⟩)
        fun {u v} huv ↦ hc (e := s(u, v)) (u := ⟨u, Set.mem_univ u⟩) (v := ⟨v, Set.mem_univ v⟩)
          (by simp [H.mem_edgeSet.mpr huv])
      invFun := fun C ↦ ⟨fun u ↦ C u.1, fun e u v hlink ↦ by
        simp only [Graph.ofSimpleGraph_isLink] at hlink
        exact C.valid (H.mem_edgeSet.mp (hlink.1 ▸ hlink.2))⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (funext fun ⟨_, _⟩ ↦ rfl)
      right_inv := fun _ ↦ DFunLike.ext _ _ fun _ ↦ rfl }
  rw [Nat.card_congr heqv]

/-- The complete multigraph $K_n$ on `Fin n`, constructed from `⊤ : SimpleGraph (Fin n)`. -/
def completeGraph (n : ℕ) : Graph (Fin n) (Sym2 (Fin n)) :=
  Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin n))

/-- Unfolding characterization of `completeGraph`. -/
theorem completeGraph_def (n : ℕ) :
    completeGraph n = Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin n)) := by
  rfl

/-- The complete multigraph `completeGraph n` has `n` vertices. -/
@[simp]
theorem vertexSet_completeGraph_ncard (n : ℕ) : V(completeGraph n).ncard = n := by
  simp [completeGraph]

/-- The complete multigraph `completeGraph n` has `n * (n - 1) / 2` edges. -/
@[simp]
theorem edgeSet_completeGraph_ncard (n : ℕ) : E(completeGraph n).ncard = n * (n - 1) / 2 := by
  rw [completeGraph_def, Graph.edgeSet_ofSimpleGraph,
    ← (⊤ : SimpleGraph (Fin n)).coe_edgeFinset, Set.ncard_coe_finset,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin, Nat.choose_two_right]

/-- Falling-factorial product formula for the chromatic polynomial of `completeGraph m`. -/
theorem graphChromaticPoly_completeGraph (m : ℕ) :
    graphChromaticPoly (completeGraph m) =
      ∏ i ∈ Finset.range m, (Polynomial.X - (i : Polynomial ℤ)) := by
  rw [completeGraph_def, graphChromaticPoly_ofSimpleGraph, SimpleGraph.chromaticPolynomial_top,
    Fintype.card_fin]
  induction m with
  | zero => simp
  | succ k ih => rw [descPochhammer_succ_right, Finset.prod_range_succ, ih]

end ChromaticPoly

/-! ### 2. Multigraph Flow Polynomial and Tutte's Cographic Flow-Counting Theorem -/

section FlowPoly

universe u v

variable {α : Type u} {β : Type v}

/-- The flow polynomial $F_G(X) \in \mathbb{Z}[X]$ of a multigraph `G`, defined as the
characteristic polynomial of its cographic bond matroid `G.bondMatroid`. -/
noncomputable def graphFlowPoly (G : Graph α β) : Polynomial ℤ :=
  G.bondMatroid.charPoly

/-- Unfolding characterization of `graphFlowPoly`. -/
theorem graphFlowPoly_def (G : Graph α β) :
    graphFlowPoly G = G.bondMatroid.charPoly := by
  rfl

private theorem eval_graphFlowPoly_card_aux (A : Type*) [AddCommGroup A] [Fintype A] :
    ∀ (n : ℕ) {α' : Type u} (G : Graph α' β) [Finite E(G)],
      E(G).ncard = n → (graphFlowPoly G).eval (Fintype.card A : ℤ) = (G.flowCount A : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro α' G _ hn
    by_cases hE : E(G) = ∅
    · have hbond : G.bondMatroid = Matroid.emptyOn β :=
        Matroid.ground_eq_empty_iff.mp (G.bondMatroid_ground.trans hE)
      rw [graphFlowPoly_def, hbond, Matroid.emptyOn_charPoly, eval_one,
        G.flowCount_eq_one_of_edgeSet_empty hE A, Nat.cast_one]
    · obtain ⟨e, he⟩ := Set.nonempty_iff_ne_empty.mpr hE
      obtain ⟨x, y, hlink⟩ := G.exists_isLink_of_mem_edgeSet he
      have hdel_lt : E(G.deleteEdges {e}).ncard < n := by
        rw [Graph.edgeSet_deleteEdges, ← hn]
        exact Set.ncard_sdiff_singleton_lt_of_mem he (Set.toFinite _)
      by_cases hxy : x = y
      · subst hxy
        have hloopG : G.cycleMatroid.IsLoop e :=
          G.cycleMatroid_isLoop_iff_exists_isLoopAt.mpr ⟨x, hlink⟩
        have hcoloopB : G.bondMatroid.IsColoop e := by
          rw [Graph.bondMatroid_def, ← Matroid.dual_isLoop_iff_isColoop, Matroid.dual_dual]
          exact hloopG
        have hdel := ih E(G.deleteEdges {e}).ncard hdel_lt (G.deleteEdges {e}) rfl
        have hpos : 1 ≤ Fintype.card A := Fintype.card_pos
        rw [graphFlowPoly_def, hcoloopB.charPoly_eq, ← G.bondMatroid_deleteEdges {e},
          ← graphFlowPoly_def, eval_mul, eval_sub, eval_X, eval_one, hdel,
          G.flowCount_deleteEdges_isLoopAt hlink A, Nat.cast_mul, Nat.cast_sub hpos, Nat.cast_one]
      · by_cases hb : G.IsBridge e
        · have hloopB : G.bondMatroid.IsLoop e := by
            rw [Graph.bondMatroid_def, Matroid.dual_isLoop_iff_isColoop]
            exact G.cycleMatroid_isColoop_iff.mpr hb
          rw [graphFlowPoly_def, hloopB.charPoly_eq_zero, eval_zero,
            G.flowCount_eq_zero_of_isBridge hb A, Nat.cast_zero]
        · have hnotLoopG : ¬ G.cycleMatroid.IsLoop e := by
            rw [G.cycleMatroid_isLoop_iff_exists_isLoopAt]
            rintro ⟨z, hz⟩
            rcases hlink.eq_and_eq_or_eq_and_eq hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hxy rfl
          have hnotColoopB : ¬ G.bondMatroid.IsColoop e := by
            rw [Graph.bondMatroid_def, ← Matroid.dual_isLoop_iff_isColoop, Matroid.dual_dual]
            exact hnotLoopG
          have hnotLoopB : ¬ G.bondMatroid.IsLoop e := by
            rw [Graph.bondMatroid_def, Matroid.dual_isLoop_iff_isColoop,
              G.cycleMatroid_isColoop_iff]
            exact hb
          have hcon_lt : E(G.contractEdges {e}).ncard < n := by
            rw [Graph.edgeSet_contractEdges, ← hn]
            exact Set.ncard_sdiff_singleton_lt_of_mem he (Set.toFinite _)
          have hdel := ih E(G.deleteEdges {e}).ncard hdel_lt (G.deleteEdges {e}) rfl
          have hcon := ih E(G.contractEdges {e}).ncard hcon_lt (G.contractEdges {e}) rfl
          have heB : e ∈ G.bondMatroid.E := G.bondMatroid_ground.symm ▸ he
          rw [graphFlowPoly_def,
            Matroid.charPoly_eq_sub_of_not_isLoop_of_not_isColoop heB hnotLoopB hnotColoopB,
            ← G.bondMatroid_contractEdges {e}, ← G.bondMatroid_deleteEdges {e},
            ← graphFlowPoly_def, ← graphFlowPoly_def, eval_sub, hcon, hdel]
          have hfc := G.flowCount_contractEdges_eq_add_deleteEdges hlink hxy A
          omega

/-- **Tutte's Cographic Flow-Counting Theorem**: for any finite-edge multigraph `G` and finite
abelian group `A`, evaluating `graphFlowPoly G` at `Fintype.card A` counts the nowhere-zero
`A`-flows on `G`. -/
theorem eval_graphFlowPoly_card (G : Graph α β) [Finite E(G)] (A : Type*) [AddCommGroup A]
    [Fintype A] :
    (graphFlowPoly G).eval (Fintype.card A : ℤ) = (G.flowCount A : ℤ) :=
  eval_graphFlowPoly_card_aux A E(G).ncard G rfl

/-- Evaluating `graphFlowPoly G` at a positive integer `q` counts the nowhere-zero `ZMod q`-flows
with respect to any orientation `o` of `G`. -/
theorem eval_graphFlowPoly_zmod {G : Graph α β} [Finite E(G)] {q : ℕ} [NeZero q]
    (o : G.Orientation) :
    (graphFlowPoly G).eval (q : ℤ) = (o.flowCount (ZMod q) : ℤ) := by
  rw [o.flowCount_eq (ZMod q), ← eval_graphFlowPoly_card G (ZMod q), ZMod.card q]

end FlowPoly

/-! ### 3. Edge-Induced Subgraph $H(A)$ -/

section EdgeInducedSubgraph

variable {α β : Type*}

/-- The set of vertices $V(A)$ of `G` incident with at least one edge in `A ∩ E(G)`. -/
def edgeInducedVertices (G : Graph α β) (A : Set β) : Set α :=
  {v ∈ V(G) | ∃ e ∈ A ∩ E(G), G.Inc e v}

/-- Unfolding characterization of `edgeInducedVertices`. -/
theorem edgeInducedVertices_def (G : Graph α β) (A : Set β) :
    edgeInducedVertices G A = {v ∈ V(G) | ∃ e ∈ A ∩ E(G), G.Inc e v} := by
  rfl

/-- The subgraph $H(A)$ of `G` induced by an edge subset `A`, retaining only the endpoints of edges
in `A ∩ E(G)` and the edges in `A ∩ E(G)`. -/
def edgeInducedSubgraph (G : Graph α β) (A : Set β) : Graph α β :=
  (G.induce (edgeInducedVertices G A)).restrict A

/-- Unfolding characterization of `edgeInducedSubgraph`. -/
theorem edgeInducedSubgraph_def (G : Graph α β) (A : Set β) :
    edgeInducedSubgraph G A = (G.induce (edgeInducedVertices G A)).restrict A := by
  rfl

/-- The vertex set of `edgeInducedSubgraph G A` is `edgeInducedVertices G A`. -/
@[simp]
theorem vertexSet_edgeInducedSubgraph (G : Graph α β) (A : Set β) :
    V(edgeInducedSubgraph G A) = edgeInducedVertices G A := by
  simp [edgeInducedSubgraph]

/-- The edge set of `edgeInducedSubgraph G A` is `A ∩ E(G)`. -/
@[simp]
theorem edgeSet_edgeInducedSubgraph (G : Graph α β) (A : Set β) :
    E(edgeInducedSubgraph G A) = A ∩ E(G) := by
  ext e
  simp only [edgeInducedSubgraph, Graph.edgeSet_restrict, Graph.edgeSet_induce, Set.mem_inter_iff,
    Set.mem_ofPred_eq]
  refine ⟨fun ⟨⟨_, _, hxy, _, _⟩, heA⟩ ↦ ⟨heA, hxy.edge_mem⟩, fun ⟨heA, heE⟩ ↦ ⟨?_, heA⟩⟩
  obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet heE
  exact ⟨x, y, hxy, ⟨hxy.left_mem, e, ⟨heA, heE⟩, hxy.inc_left⟩,
    ⟨hxy.right_mem, e, ⟨heA, heE⟩, hxy.inc_right⟩⟩

private theorem edgeInducedVertices_subset (G : Graph α β) (A : Set β) :
    edgeInducedVertices G A ⊆ V(G) :=
  fun _ hv ↦ hv.1

/-- Vertex finiteness transfers from `G` to `edgeInducedSubgraph G A`. -/
instance instFiniteVertexSetEdgeInducedSubgraph {G : Graph α β} [Finite V(G)] (A : Set β) :
    Finite V(edgeInducedSubgraph G A) := by
  rw [vertexSet_edgeInducedSubgraph]
  exact ((Set.toFinite V(G)).subset (edgeInducedVertices_subset G A)).to_subtype

/-- Edge finiteness transfers from `G` to `edgeInducedSubgraph G A`. -/
instance instFiniteEdgeSetEdgeInducedSubgraph {G : Graph α β} [Finite E(G)] (A : Set β) :
    Finite E(edgeInducedSubgraph G A) := by
  rw [edgeSet_edgeInducedSubgraph]
  exact ((Set.toFinite E(G)).subset Set.inter_subset_right).to_subtype

/-- The cycle matroid of `edgeInducedSubgraph G A` equals `G.cycleMatroid ↾ (A ∩ E(G))`: discarding
isolated vertices outside `V(A)` does not alter forest independence. -/
theorem cycleMatroid_edgeInducedSubgraph (G : Graph α β) (A : Set β) :
    (edgeInducedSubgraph G A).cycleMatroid = G.cycleMatroid ↾ (A ∩ E(G)) := by
  refine Matroid.ext_indep (by simp) fun I hI ↦ ?_
  rw [Graph.cycleMatroid_ground, edgeSet_edgeInducedSubgraph] at hI
  have hIE : I ⊆ E(G) := hI.trans Set.inter_subset_right
  have hIH : I ⊆ E(edgeInducedSubgraph G A) := by rwa [edgeSet_edgeInducedSubgraph]
  rw [Graph.cycleMatroid_indep_iff, Matroid.restrict_indep_iff, Graph.cycleMatroid_indep_iff]
  simp only [hIH, hIE, hI, true_and, and_true]
  have hle : (edgeInducedSubgraph G A).restrict I ≤ G.restrict I :=
    Graph.restrict_mono_left
      (Graph.restrict_le.trans (Graph.induce_le (edgeInducedVertices_subset G A))) I
  refine ⟨fun hF ↦ Graph.isForest_def.mpr fun z c hc ↦ ?_, fun hF ↦ hF.anti hle⟩
  have hcE : ∀ f, f ∈ c.edges → f ∈ E((edgeInducedSubgraph G A).restrict I) := fun f hf ↦ by
    have hfI : f ∈ I := (c.edges_subset_edgeSet hf).2
    exact ⟨hIH hfI, hfI⟩
  exact Graph.isForest_def.mp hF (c.transfer hle hcE)
    ((Graph.Walk.isCycle_transfer hle c hcE).mpr hc)

/-- For `A ⊆ E(G)`, the flow polynomial of `edgeInducedSubgraph G A` equals the characteristic
polynomial of `(G.cycleMatroid ↾ A)✶`. -/
theorem graphFlowPoly_edgeInducedSubgraph {G : Graph α β} {A : Set β} (hA : A ⊆ E(G)) :
    graphFlowPoly (edgeInducedSubgraph G A) = (G.cycleMatroid ↾ A)✶.charPoly := by
  rw [graphFlowPoly_def, Graph.bondMatroid_def, cycleMatroid_edgeInducedSubgraph,
    Set.inter_eq_self_of_subset_left hA]

/-- Additive rank-component identity $r(A) + c(A) = |V(A)|$ for the edge-induced subgraph of
`A ⊆ E(G)`. -/
theorem cycleMatroid_rk_add_componentCount_edgeInducedSubgraph {G : Graph α β} [Finite V(G)]
    {A : Set β} (hA : A ⊆ E(G)) :
    G.cycleMatroid.rk A + (edgeInducedSubgraph G A).componentCount =
      V(edgeInducedSubgraph G A).ncard := by
  have h := (edgeInducedSubgraph G A).cycleMatroid_rank_add_componentCount
  rw [cycleMatroid_edgeInducedSubgraph, Set.inter_eq_self_of_subset_left hA] at h
  have hrk : (G.cycleMatroid ↾ A).rank = G.cycleMatroid.rk A := by
    rw [← Matroid.rk_ground, Matroid.restrict_ground_eq, Matroid.restrict_rk_eq _ Set.Subset.rfl]
  rwa [hrk] at h

/-- Graphic subset-rank formula $r(A) = |V(A)| - c(A)$ in terms of the vertex and component counts
of `edgeInducedSubgraph G A`. -/
theorem cycleMatroid_rk_eq_edgeInducedSubgraph {G : Graph α β} [Finite V(G)] {A : Set β}
    (hA : A ⊆ E(G)) :
    G.cycleMatroid.rk A =
      V(edgeInducedSubgraph G A).ncard - (edgeInducedSubgraph G A).componentCount := by
  have h := cycleMatroid_rk_add_componentCount_edgeInducedSubgraph hA
  omega

/-- For `A ⊆ E(G)`, the chromatic polynomial of `edgeInducedSubgraph G A` equals
`X ^ (edgeInducedSubgraph G A).componentCount * (G.cycleMatroid ↾ A).charPoly`. -/
theorem graphChromaticPoly_edgeInducedSubgraph {G : Graph α β} {A : Set β} (hA : A ⊆ E(G)) :
    graphChromaticPoly (edgeInducedSubgraph G A) =
      Polynomial.X ^ (edgeInducedSubgraph G A).componentCount * (G.cycleMatroid ↾ A).charPoly := by
  rw [graphChromaticPoly_def, cycleMatroid_edgeInducedSubgraph, Set.inter_eq_self_of_subset_left hA]

end EdgeInducedSubgraph

/-! ### 4. Integer Partitions, Faà di Bruno Coefficients, and Degree Bounds -/

section PartitionsAndFaaDiBruno

/-- The length $\ell(\lambda)$ (number of parts) of an integer partition `lam : n.Partition`. -/
def partLength {n : ℕ} (lam : n.Partition) : ℕ :=
  lam.parts.card

/-- Unfolding characterization of `partLength`. -/
theorem partLength_def {n : ℕ} (lam : n.Partition) :
    partLength lam = lam.parts.card := by
  rfl

/-- The sum $s(\lambda) = \sum_{i=1}^{\ell(\lambda)} \binom{\lambda_i}{2}$ of intra-part complete
edge counts across all parts of `lam : n.Partition`. -/
def partEdgeSum {n : ℕ} (lam : n.Partition) : ℕ :=
  (lam.parts.map fun k ↦ k * (k - 1) / 2).sum

/-- Unfolding characterization of `partEdgeSum`. -/
theorem partEdgeSum_def {n : ℕ} (lam : n.Partition) :
    partEdgeSum lam = (lam.parts.map fun k ↦ k * (k - 1) / 2).sum := by
  rfl

/-- The product $\lambda! = \prod_{j=1}^{\ell(\lambda)} \lambda_j!$ of the factorials of the parts
of `lam : n.Partition`. -/
def partFactProd {n : ℕ} (lam : n.Partition) : ℕ :=
  (lam.parts.map Nat.factorial).prod

/-- Unfolding characterization of `partFactProd`. -/
theorem partFactProd_def {n : ℕ} (lam : n.Partition) :
    partFactProd lam = (lam.parts.map Nat.factorial).prod := by
  rfl

/-- Multiplicity-grouped representation $\lambda! = \prod_{i=1}^n (i!)^{n_i}$ of `partFactProd`. -/
theorem partFactProd_eq_prod_count {n : ℕ} (lam : n.Partition) :
    partFactProd lam = ∏ i ∈ Finset.Icc 1 n, (i.factorial) ^ (lam.parts.count i) := by
  rw [partFactProd_def, Finset.prod_multiset_map_count]
  refine Finset.prod_subset (fun i hi ↦ ?_) (fun i _ hi ↦ ?_)
  · have hm : i ∈ lam.parts := Multiset.mem_toFinset.mp hi
    exact Finset.mem_Icc.mpr ⟨lam.parts_pos hm, lam.le_of_mem_parts hm⟩
  · have hc : lam.parts.count i = 0 :=
      Multiset.count_eq_zero.mpr (Multiset.mem_toFinset.not.mp hi)
    rw [hc, pow_zero]

/-- The product $|\lambda|! = \prod_{i=1}^n n_i!$ of the factorials of the part multiplicities
$n_i$ of `lam : n.Partition`. -/
def multFactProd {n : ℕ} (lam : n.Partition) : ℕ :=
  ∏ i ∈ Finset.Icc 1 n, (lam.parts.count i).factorial

/-- Unfolding characterization of `multFactProd`. -/
theorem multFactProd_def {n : ℕ} (lam : n.Partition) :
    multFactProd lam = ∏ i ∈ Finset.Icc 1 n, (lam.parts.count i).factorial := by
  rfl

/-- The Faà di Bruno set-partition coefficient $f(\lambda) = n! / (\lambda! \cdot |\lambda|!)$,
counting set partitions of an $n$-element set whose block sizes form the partition `lam`. -/
def faaDiBrunoCoeff {n : ℕ} (lam : n.Partition) : ℕ :=
  n.factorial / (partFactProd lam * multFactProd lam)

/-- Unfolding characterization of `faaDiBrunoCoeff`. -/
theorem faaDiBrunoCoeff_def {n : ℕ} (lam : n.Partition) :
    faaDiBrunoCoeff lam = n.factorial / (partFactProd lam * multFactProd lam) := by
  rfl

/-- The stabilizer factorial product $\lambda! \times |\lambda|!$ of an integer partition
`lam : n.Partition`, equal to $n! / f(\lambda)$. -/
def printedFaaCoeff {n : ℕ} (lam : n.Partition) : ℕ :=
  partFactProd lam * multFactProd lam

/-- Unfolding characterization of `printedFaaCoeff`. -/
theorem printedFaaCoeff_def {n : ℕ} (lam : n.Partition) :
    printedFaaCoeff lam = partFactProd lam * multFactProd lam := by
  rfl

/-- The integer partition of `Fintype.card α` formed by the block cardinalities of a finite set
partition `P : Finpartition (Finset.univ : Finset α)`. -/
def finpartitionShape {α : Type*} [Fintype α] [DecidableEq α]
    (P : Finpartition (Finset.univ : Finset α)) : (Fintype.card α).Partition where
  parts := P.parts.val.map Finset.card
  parts_pos {i} hi := by
    obtain ⟨S, hS, rfl⟩ := Multiset.mem_map.mp hi
    exact (P.nonempty_of_mem_parts hS).card_pos
  parts_sum := by
    change ∑ S ∈ P.parts, S.card = Fintype.card α
    rw [P.sum_card_parts, Finset.card_univ]

/-- The multiset of parts of `finpartitionShape P` is `P.parts.val.map Finset.card`. -/
@[simp]
theorem finpartitionShape_parts {α : Type*} [Fintype α] [DecidableEq α]
    (P : Finpartition (Finset.univ : Finset α)) :
    (finpartitionShape P).parts = P.parts.val.map Finset.card := by
  rfl

/-- The length of `finpartitionShape P` equals the number of blocks `P.parts.card`. -/
@[simp]
theorem partLength_finpartitionShape {α : Type*} [Fintype α] [DecidableEq α]
    (P : Finpartition (Finset.univ : Finset α)) :
    partLength (finpartitionShape P) = P.parts.card := by
  simp [partLength]

/-- The intra-part edge sum of `finpartitionShape P` equals
`∑ S ∈ P.parts, S.card * (S.card - 1) / 2`. -/
@[simp]
theorem partEdgeSum_finpartitionShape {α : Type*} [Fintype α] [DecidableEq α]
    (P : Finpartition (Finset.univ : Finset α)) :
    partEdgeSum (finpartitionShape P) = ∑ S ∈ P.parts, S.card * (S.card - 1) / 2 := by
  rw [partEdgeSum_def, finpartitionShape_parts, Multiset.map_map]
  rfl

private theorem partFactProd_pos {n : ℕ} (lam : n.Partition) : 0 < partFactProd lam := by
  rw [partFactProd_eq_prod_count]
  exact Finset.prod_pos fun i _ ↦ pow_pos (Nat.factorial_pos i) _

private theorem multFactProd_pos {n : ℕ} (lam : n.Partition) : 0 < multFactProd lam := by
  rw [multFactProd_def]
  exact Finset.prod_pos fun i _ ↦ Nat.factorial_pos _

private theorem exists_finpartition_of_list {β : Type*} [DecidableEq β] :
    ∀ (L : List ℕ) (s : Finset β), (∀ k ∈ L, 0 < k) → L.sum = s.card →
      ∃ P : Finpartition s, P.parts.val.map Finset.card = (L : Multiset ℕ)
  | [], s, _, hsum => by
      have hs : s = ∅ := Finset.card_eq_zero.mp hsum.symm
      subst hs
      exact ⟨Finpartition.empty (Finset β), rfl⟩
  | k :: L, s, hpos, hsum => by
      have hk : 0 < k := hpos k List.mem_cons_self
      rw [List.sum_cons] at hsum
      obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq (s := s) (n := k) (by omega)
      have ht_ne : t ≠ ∅ := (Finset.card_pos.mp (htc ▸ hk)).ne_empty
      have hcard_sdiff : L.sum = (s \ t).card := by
        rw [Finset.card_sdiff_of_subset hts]; omega
      obtain ⟨P', hP'⟩ := exists_finpartition_of_list L (s \ t)
        (fun x hx ↦ hpos x (List.mem_cons_of_mem k hx)) hcard_sdiff
      let P : Finpartition s :=
        P'.extend ht_ne disjoint_sdiff_self_left (Finset.sdiff_union_of_subset hts)
      have ht_notMem : t ∉ P'.parts := fun htP ↦
        ht_ne (disjoint_self.mp (disjoint_sdiff_self_left.mono_left (P'.le htP)))
      refine ⟨P, ?_⟩
      change (insert t P'.parts).val.map Finset.card = k ::ₘ (L : Multiset ℕ)
      rw [Finset.insert_val_of_notMem ht_notMem, Multiset.map_cons, htc, hP']

private theorem exists_finpartition_with_shape {β : Type*} [Fintype β] [DecidableEq β]
    (lam : (Fintype.card β).Partition) :
    ∃ P₀ : Finpartition (Finset.univ : Finset β), finpartitionShape P₀ = lam := by
  obtain ⟨P₀, hP₀⟩ := exists_finpartition_of_list lam.parts.toList (Finset.univ : Finset β)
    (fun k hk ↦ lam.parts_pos (Multiset.mem_toList.mp hk))
    (by rw [Multiset.sum_toList, lam.parts_sum, Finset.card_univ])
  refine ⟨P₀, Nat.Partition.ext ?_⟩
  rw [finpartitionShape_parts, hP₀, Multiset.coe_toList]

private def finsetOrderIso {α : Type*} (σ : Equiv.Perm α) : Finset α ≃o Finset α where
  toFun s := s.map σ.toEmbedding
  invFun t := t.map σ.symm.toEmbedding
  left_inv s := by ext x; simp
  right_inv t := by ext y; simp
  map_rel_iff' := Finset.map_subset_map

private def pushFinpartition {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (P₀ : Finpartition (Finset.univ : Finset α)) :
    Finpartition (Finset.univ : Finset α) :=
  (P₀.map (finsetOrderIso σ)).copy (by ext y; simp [finsetOrderIso])

private theorem mem_pushFinpartition_parts_iff {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (P₀ : Finpartition (Finset.univ : Finset α)) (C : Finset α) :
    C ∈ (pushFinpartition σ P₀).parts ↔ ∃ B ∈ P₀.parts, B.map σ.toEmbedding = C := by
  change C ∈ (P₀.map (finsetOrderIso σ)).parts ↔ _
  rw [Finpartition.parts_map, Finset.mem_map]
  rfl

private theorem finpartitionShape_pushFinpartition {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (P₀ : Finpartition (Finset.univ : Finset α)) :
    finpartitionShape (pushFinpartition σ P₀) = finpartitionShape P₀ := by
  ext i
  change ((P₀.map (finsetOrderIso σ)).parts.val.map Finset.card).count i =
    (P₀.parts.val.map Finset.card).count i
  rw [Finpartition.parts_map, Finset.map_val, Multiset.map_map]
  congr 1
  exact Multiset.map_congr rfl fun B _ ↦ Finset.card_map σ.toEmbedding

private theorem pushFinpartition_eq_iff {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (P₀ P : Finpartition (Finset.univ : Finset α)) :
    pushFinpartition σ P₀ = P ↔ ∀ B ∈ P₀.parts, B.map σ.toEmbedding ∈ P.parts := by
  refine ⟨fun h B hB ↦ h ▸ (mem_pushFinpartition_parts_iff σ P₀ _).mpr ⟨B, hB, rfl⟩, fun h ↦ ?_⟩
  ext C
  refine ⟨fun hC ↦ ?_, fun hC ↦ ?_⟩
  · obtain ⟨B, hB, rfl⟩ := (mem_pushFinpartition_parts_iff σ P₀ C).mp hC
    exact h B hB
  · obtain ⟨y, hyC⟩ := P.nonempty_of_mem_parts hC
    obtain ⟨C', hC', hyC'⟩ := (pushFinpartition σ P₀).exists_mem (Finset.mem_univ y)
    obtain ⟨B, hB, rfl⟩ := (mem_pushFinpartition_parts_iff σ P₀ C').mp hC'
    exact P.eq_of_mem_parts (h B hB) hC hyC' hyC ▸ hC'

private def univSigmaPartsEquiv {α : Type*} [Fintype α] [DecidableEq α]
    (P : Finpartition (Finset.univ : Finset α)) :
    α ≃ Σ B : P.parts, B.1 where
  toFun x := ⟨⟨P.part x, P.part_mem.mpr (Finset.mem_univ x)⟩, ⟨x, P.mem_part (Finset.mem_univ x)⟩⟩
  invFun p := p.2.1
  left_inv _ := rfl
  right_inv := fun ⟨⟨B, hB⟩, ⟨x, hx⟩⟩ ↦ by
    have hEq : P.part x = B := P.part_eq_of_mem hB hx
    cases hEq
    rfl

private theorem eval_part_equiv_eq {α : Type*} [Fintype α] [DecidableEq α]
    {P₀ P : Finpartition (Finset.univ : Finset α)} {φ : P₀.parts ≃ P.parts}
    (e : ∀ B : P₀.parts, B.1 ≃ (φ B).1) (B₁ B₂ : P₀.parts) (hB : B₁ = B₂)
    (z : α) (hz₁ : z ∈ B₁.1) (hz₂ : z ∈ B₂.1) :
    (e B₁ ⟨z, hz₁⟩).1 = (e B₂ ⟨z, hz₂⟩).1 := by
  subst hB
  rfl

private def pushFinpartitionFiberEquiv {α : Type*} [Fintype α] [DecidableEq α]
    (P₀ P : Finpartition (Finset.univ : Finset α)) :
    {σ : Equiv.Perm α // pushFinpartition σ P₀ = P} ≃
      Σ φ : P₀.parts ≃ P.parts, ∀ B : P₀.parts, B.1 ≃ (φ B).1 where
  toFun := fun ⟨σ, hσ⟩ ↦
    have hfwd : ∀ B : P₀.parts, B.1.map σ.toEmbedding ∈ P.parts :=
      fun B ↦ (pushFinpartition_eq_iff σ P₀ P).mp hσ B.1 B.2
    have hinv : ∀ C : P.parts, C.1.map σ.symm.toEmbedding ∈ P₀.parts := fun C ↦ by
      have hC : C.1 ∈ (pushFinpartition σ P₀).parts := hσ.symm ▸ C.2
      obtain ⟨B, hB, hBC⟩ := (mem_pushFinpartition_parts_iff σ P₀ C.1).mp hC
      have hEq : C.1.map σ.symm.toEmbedding = B := by
        rw [← hBC]; ext x; simp
      exact hEq ▸ hB
    ⟨{ toFun := fun B ↦ ⟨B.1.map σ.toEmbedding, hfwd B⟩
       invFun := fun C ↦ ⟨C.1.map σ.symm.toEmbedding, hinv C⟩
       left_inv := fun B ↦ Subtype.ext (by ext x; simp)
       right_inv := fun C ↦ Subtype.ext (by ext y; simp) },
     fun B ↦
       { toFun := fun x ↦ ⟨σ x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
         invFun := fun y ↦ ⟨σ.symm y.1, by
           obtain ⟨x, hx, hxy⟩ := Finset.mem_map.mp y.2
           rw [← hxy]; simpa using hx⟩
         left_inv := fun x ↦ Subtype.ext (σ.symm_apply_apply x.1)
         right_inv := fun y ↦ Subtype.ext (σ.apply_symm_apply y.1) }⟩
  invFun := fun ⟨φ, e⟩ ↦
    let σ : Equiv.Perm α :=
      (univSigmaPartsEquiv P₀).trans ((Equiv.sigmaCongr φ e).trans (univSigmaPartsEquiv P).symm)
    ⟨σ, (pushFinpartition_eq_iff σ P₀ P).mpr fun B hB ↦ by
      have hmap : B.map σ.toEmbedding = (φ ⟨B, hB⟩).1 := by
        ext y
        simp only [Finset.mem_map, Equiv.coe_toEmbedding]
        refine ⟨?_, fun hy ↦ ?_⟩
        · rintro ⟨x, hx, rfl⟩
          have hp : P₀.part x = B := P₀.part_eq_of_mem hB hx
          change (e ⟨P₀.part x, _⟩ ⟨x, _⟩).1 ∈ (φ ⟨B, hB⟩).1
          rw [eval_part_equiv_eq e ⟨P₀.part x, _⟩ ⟨B, hB⟩ (Subtype.ext hp) x
            (P₀.mem_part (Finset.mem_univ x)) hx]
          exact (e ⟨B, hB⟩ ⟨x, hx⟩).2
        · let xsub : B := (e ⟨B, hB⟩).symm ⟨y, hy⟩
          refine ⟨xsub.1, xsub.2, ?_⟩
          have hp : P₀.part xsub.1 = B := P₀.part_eq_of_mem hB xsub.2
          change (e ⟨P₀.part xsub.1, _⟩ ⟨xsub.1, _⟩).1 = y
          rw [eval_part_equiv_eq e ⟨P₀.part xsub.1, _⟩ ⟨B, hB⟩ (Subtype.ext hp) xsub.1
            (P₀.mem_part (Finset.mem_univ xsub.1)) xsub.2]
          exact congrArg Subtype.val ((e ⟨B, hB⟩).apply_symm_apply ⟨y, hy⟩)
      rw [hmap]
      exact (φ ⟨B, hB⟩).2⟩
  left_inv := fun ⟨σ, _⟩ ↦ Subtype.ext (Equiv.ext fun _ ↦ rfl)
  right_inv := fun ⟨φ, e⟩ ↦ by
    let σ : Equiv.Perm α :=
      (univSigmaPartsEquiv P₀).trans ((Equiv.sigmaCongr φ e).trans (univSigmaPartsEquiv P).symm)
    have hmap : ∀ B : P₀.parts, B.1.map σ.toEmbedding = (φ B).1 := fun ⟨B, hB⟩ ↦ by
      ext y
      simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      refine ⟨?_, fun hy ↦ ?_⟩
      · rintro ⟨x, hx, rfl⟩
        have hp : P₀.part x = B := P₀.part_eq_of_mem hB hx
        change (e ⟨P₀.part x, _⟩ ⟨x, _⟩).1 ∈ (φ ⟨B, hB⟩).1
        rw [eval_part_equiv_eq e ⟨P₀.part x, _⟩ ⟨B, hB⟩ (Subtype.ext hp) x
          (P₀.mem_part (Finset.mem_univ x)) hx]
        exact (e ⟨B, hB⟩ ⟨x, hx⟩).2
      · let xsub : B := (e ⟨B, hB⟩).symm ⟨y, hy⟩
        refine ⟨xsub.1, xsub.2, ?_⟩
        have hp : P₀.part xsub.1 = B := P₀.part_eq_of_mem hB xsub.2
        change (e ⟨P₀.part xsub.1, _⟩ ⟨xsub.1, _⟩).1 = y
        rw [eval_part_equiv_eq e ⟨P₀.part xsub.1, _⟩ ⟨B, hB⟩ (Subtype.ext hp) xsub.1
          (P₀.mem_part (Finset.mem_univ xsub.1)) xsub.2]
        exact congrArg Subtype.val ((e ⟨B, hB⟩).apply_symm_apply ⟨y, hy⟩)
    have hφ_eq : ∀ (ψ : P₀.parts ≃ P.parts) (hψ : ψ = φ)
        (f : ∀ B : P₀.parts, B.1 ≃ (ψ B).1)
        (hf : ∀ (B : P₀.parts) (x : B.1), (f B x).1 = (e B x).1),
        (⟨ψ, f⟩ : Σ ψ : P₀.parts ≃ P.parts, ∀ B : P₀.parts, B.1 ≃ (ψ B).1) = ⟨φ, e⟩ := by
      rintro _ rfl f hf
      congr 1; funext B; ext x; exact hf B x
    refine hφ_eq _ (Equiv.ext fun B ↦ Subtype.ext (hmap B)) _ fun ⟨B, hB⟩ ⟨x, hx⟩ ↦ ?_
    have hp : P₀.part x = B := P₀.part_eq_of_mem hB hx
    change (e ⟨P₀.part x, _⟩ ⟨x, _⟩).1 = (e ⟨B, hB⟩ ⟨x, hx⟩).1
    exact eval_part_equiv_eq e ⟨P₀.part x, _⟩ ⟨B, hB⟩ (Subtype.ext hp) x
      (P₀.mem_part (Finset.mem_univ x)) hx

private def fiberPreservingEquiv {X Y ι : Type*} (f : X → ι) (g : Y → ι) :
    {φ : X ≃ Y // ∀ x, g (φ x) = f x} ≃ (∀ i : ι, {x : X // f x = i} ≃ {y : Y // g y = i}) where
  toFun := fun ⟨φ, hφ⟩ i ↦
    { toFun := fun x ↦ ⟨φ x.1, (hφ x.1).trans x.2⟩
      invFun := fun y ↦ ⟨φ.symm y.1, by rw [← hφ (φ.symm y.1), φ.apply_symm_apply, y.2]⟩
      left_inv := fun x ↦ Subtype.ext (φ.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (φ.apply_symm_apply y.1) }
  invFun := fun ψ ↦
    let φ := (Equiv.sigmaFiberEquiv f).symm.trans
      ((Equiv.sigmaCongrRight ψ).trans (Equiv.sigmaFiberEquiv g))
    ⟨φ, fun x ↦ (ψ (f x) ⟨x, rfl⟩).2⟩
  left_inv := fun ⟨φ, _⟩ ↦ Subtype.ext (Equiv.ext fun _ ↦ rfl)
  right_inv := fun ψ ↦ funext fun i ↦ Equiv.ext fun ⟨x, hx⟩ ↦ by subst hx; rfl

private theorem card_equiv_of_card_eq {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (h : Fintype.card X = Fintype.card Y) :
    Fintype.card (X ≃ Y) = (Fintype.card X).factorial := by
  obtain ⟨e⟩ := Fintype.truncEquivOfCardEq h
  have hcongr : (X ≃ Y) ≃ Equiv.Perm X :=
    { toFun := fun f ↦ f.trans e.symm
      invFun := fun p ↦ p.trans e
      left_inv := fun f ↦ Equiv.ext fun x ↦ e.apply_symm_apply (f x)
      right_inv := fun p ↦ Equiv.ext fun x ↦ e.symm_apply_apply (p x) }
  rw [Fintype.card_congr hcongr, Fintype.card_perm]

private theorem card_parts_with_card {α : Type*} [Fintype α] [DecidableEq α]
    (P : Finpartition (Finset.univ : Finset α)) (i : ℕ) :
    Fintype.card {B : P.parts // B.1.card = i} = (finpartitionShape P).parts.count i := by
  have heqv : {B : P.parts // B.1.card = i} ≃ (P.parts.filter fun B ↦ B.card = i) :=
    { toFun := fun ⟨⟨B, hB⟩, hi⟩ ↦ ⟨B, Finset.mem_filter.mpr ⟨hB, hi⟩⟩
      invFun := fun ⟨B, hB⟩ ↦ ⟨⟨B, (Finset.mem_filter.mp hB).1⟩, (Finset.mem_filter.mp hB).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr heqv, Fintype.card_coe, finpartitionShape_parts,
    Multiset.count_map, Finset.card_def, Finset.filter_val]
  exact congrArg Multiset.card (Multiset.filter_congr fun _ _ ↦ eq_comm)

private theorem card_pushFinpartition_fiber {α : Type*} [Fintype α] [DecidableEq α]
    {lam : (Fintype.card α).Partition}
    {P₀ P : Finpartition (Finset.univ : Finset α)}
    (hP₀ : finpartitionShape P₀ = lam) (hP : finpartitionShape P = lam) :
    Fintype.card {σ : Equiv.Perm α // pushFinpartition σ P₀ = P} =
      partFactProd lam * multFactProd lam := by
  classical
  let n := Fintype.card α
  rw [Fintype.card_congr (pushFinpartitionFiberEquiv P₀ P), Fintype.card_sigma]
  have hinner : ∀ φ : P₀.parts ≃ P.parts,
      Fintype.card (∀ B : P₀.parts, B.1 ≃ (φ B).1) =
        if ∀ B : P₀.parts, (φ B).1.card = B.1.card then partFactProd lam else 0 := by
    intro φ
    split_ifs with hcard
    · rw [Fintype.card_pi]
      have hB : ∀ B : P₀.parts, Fintype.card (B.1 ≃ (φ B).1) = B.1.card.factorial := fun B ↦ by
        rw [card_equiv_of_card_eq (by simp [hcard B]), Fintype.card_coe]
      simp_rw [hB]
      rw [Finset.prod_coe_sort P₀.parts (fun B ↦ B.card.factorial),
        ← hP₀, partFactProd_def, finpartitionShape_parts, Multiset.map_map]
      rfl
    · push Not at hcard
      obtain ⟨B, hB⟩ := hcard
      have : IsEmpty (B.1 ≃ (φ B).1) := ⟨fun e ↦ hB (by simpa using (Fintype.card_congr e).symm)⟩
      have : IsEmpty (∀ B : P₀.parts, B.1 ≃ (φ B).1) := ⟨fun f ↦ IsEmpty.false (f B)⟩
      exact Fintype.card_eq_zero
  simp_rw [hinner]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_comm,
    ← Fintype.card_subtype]
  congr 1
  let f : P₀.parts → Finset.Icc 1 n := fun B ↦
    ⟨B.1.card, Finset.mem_Icc.mpr
      ⟨(P₀.nonempty_of_mem_parts B.2).card_pos, B.1.card_le_univ⟩⟩
  let g : P.parts → Finset.Icc 1 n := fun C ↦
    ⟨C.1.card, Finset.mem_Icc.mpr
      ⟨(P.nonempty_of_mem_parts C.2).card_pos, C.1.card_le_univ⟩⟩
  have hsub : {φ : P₀.parts ≃ P.parts // ∀ B : P₀.parts, (φ B).1.card = B.1.card} ≃
      {φ : P₀.parts ≃ P.parts // ∀ B : P₀.parts, g (φ B) = f B} :=
    Equiv.subtypeEquivRight fun φ ↦ forall_congr' fun _ ↦
      ⟨fun h ↦ Subtype.ext h, congrArg Subtype.val⟩
  rw [Fintype.card_congr (hsub.trans (fiberPreservingEquiv f g)), Fintype.card_pi,
    multFactProd_def,
    ← Finset.prod_coe_sort (Finset.Icc 1 n) (fun i ↦ (lam.parts.count i).factorial)]
  refine Fintype.prod_congr _ _ fun i ↦ ?_
  have heqv₀ : {x : P₀.parts // f x = i} ≃ {B : P₀.parts // B.1.card = i.1} :=
    Equiv.subtypeEquivRight fun _ ↦ Subtype.ext_iff
  have heqv₁ : {y : P.parts // g y = i} ≃ {C : P.parts // C.1.card = i.1} :=
    Equiv.subtypeEquivRight fun _ ↦ Subtype.ext_iff
  rw [Fintype.card_congr (Equiv.equivCongr heqv₀ heqv₁)]
  have hc₀ : Fintype.card {B : P₀.parts // B.1.card = i.1} = lam.parts.count i.1 := by
    rw [card_parts_with_card P₀ i.1, hP₀]
  have hc₁ : Fintype.card {C : P.parts // C.1.card = i.1} = lam.parts.count i.1 := by
    rw [card_parts_with_card P i.1, hP]
  rw [card_equiv_of_card_eq (hc₀.trans hc₁.symm), hc₀]

private theorem card_finpartition_with_shape_mul {α : Type*} [Fintype α] [DecidableEq α]
    (lam : (Fintype.card α).Partition) :
    (Finset.univ.filter fun P : Finpartition (Finset.univ : Finset α) ↦
        finpartitionShape P = lam).card *
      (partFactProd lam * multFactProd lam) = (Fintype.card α).factorial := by
  classical
  obtain ⟨P₀, hP₀⟩ := exists_finpartition_with_shape lam
  let S := Finset.univ.filter fun P : Finpartition (Finset.univ : Finset α) ↦
    finpartitionShape P = lam
  have hpush_mem : ∀ σ : Equiv.Perm α, pushFinpartition σ P₀ ∈ S := fun σ ↦ by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, (finpartitionShape_pushFinpartition σ P₀).trans hP₀⟩
  let totalEquiv : Equiv.Perm α ≃ Σ P : S, {σ : Equiv.Perm α // pushFinpartition σ P₀ = P.1} :=
    { toFun := fun σ ↦ ⟨⟨pushFinpartition σ P₀, hpush_mem σ⟩, ⟨σ, rfl⟩⟩
      invFun := fun p ↦ p.2.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨P, hP⟩, ⟨σ, hσ⟩⟩ ↦ by
        have hEq : (⟨pushFinpartition σ P₀, hpush_mem σ⟩ : S) = ⟨P, hP⟩ := Subtype.ext hσ
        cases hEq
        rfl }
  have hperm := Fintype.card_perm (α := α)
  rw [Fintype.card_congr totalEquiv, Fintype.card_sigma] at hperm
  have hfib : ∀ P : S,
      Fintype.card {σ : Equiv.Perm α // pushFinpartition σ P₀ = P.1} =
        partFactProd lam * multFactProd lam :=
    fun P ↦ card_pushFinpartition_fiber hP₀ (Finset.mem_filter.mp P.2).2
  simp_rw [hfib] at hperm
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul] at hperm
  exact hperm

/-- Exact divisibility identity $f(\lambda) \cdot (\lambda! \cdot |\lambda|!) = n!$ for the Faà di
Bruno set-partition coefficient of any partition `lam : n.Partition`. -/
theorem faaDiBrunoCoeff_mul_eq_factorial {n : ℕ} (lam : n.Partition) :
    faaDiBrunoCoeff lam * (partFactProd lam * multFactProd lam) = n.factorial := by
  let lamFin : (Fintype.card (Fin n)).Partition :=
    { parts := lam.parts
      parts_pos := lam.parts_pos
      parts_sum := lam.parts_sum.trans (Fintype.card_fin n).symm }
  have hmul := card_finpartition_with_shape_mul lamFin
  have hprod_eq : partFactProd lamFin * multFactProd lamFin =
      partFactProd lam * multFactProd lam := by
    simp [partFactProd, multFactProd, lamFin, Fintype.card_fin]
  have hfact : (Fintype.card (Fin n)).factorial = n.factorial :=
    congrArg Nat.factorial (Fintype.card_fin n)
  have hdiv : partFactProd lam * multFactProd lam ∣ n.factorial :=
    ⟨(Finset.univ.filter fun P : Finpartition (Finset.univ : Finset (Fin n)) ↦
        finpartitionShape P = lamFin).card,
      calc
        n.factorial = (Fintype.card (Fin n)).factorial := hfact.symm
        _ = (Finset.univ.filter fun P : Finpartition (Finset.univ : Finset (Fin n)) ↦
              finpartitionShape P = lamFin).card *
            (partFactProd lamFin * multFactProd lamFin) := hmul.symm
        _ = partFactProd lam * multFactProd lam *
            (Finset.univ.filter fun P : Finpartition (Finset.univ : Finset (Fin n)) ↦
              finpartitionShape P = lamFin).card := by
          rw [hprod_eq, mul_comm]⟩
  rw [faaDiBrunoCoeff_def]
  exact Nat.div_mul_cancel hdiv

/-- **Faà di Bruno Set-Partition Enumeration**: the number of finite set partitions of an
$n$-element type `α` whose block sizes form a given integer partition `lam` of `Fintype.card α`
equals `faaDiBrunoCoeff lam`. -/
theorem card_finpartition_with_shape {α : Type*} [Fintype α] [DecidableEq α]
    (lam : (Fintype.card α).Partition) :
    (Finset.univ.filter fun P : Finpartition (Finset.univ : Finset α) ↦
      finpartitionShape P = lam).card = faaDiBrunoCoeff lam := by
  have hpos : 0 < partFactProd lam * multFactProd lam :=
    mul_pos (partFactProd_pos lam) (multFactProd_pos lam)
  rw [faaDiBrunoCoeff_def]
  exact Nat.eq_div_of_mul_eq_left (Nat.ne_of_gt hpos) (card_finpartition_with_shape_mul lam)

/-- `Nat.card` form of `card_finpartition_with_shape`. -/
theorem natCard_finpartition_with_shape {α : Type*} [Fintype α] [DecidableEq α]
    (lam : (Fintype.card α).Partition) :
    Nat.card {P : Finpartition (Finset.univ : Finset α) // finpartitionShape P = lam} =
      faaDiBrunoCoeff lam := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_finpartition_with_shape]

/-- For `1 ≤ n`, the indiscrete one-part partition `(n)` has intra-part edge sum `n * (n - 1) / 2`.
-/
theorem partEdgeSum_indiscrete {n : ℕ} (hn : 1 ≤ n) :
    partEdgeSum (Nat.Partition.indiscrete n) = n * (n - 1) / 2 := by
  rw [partEdgeSum_def, Nat.Partition.indiscrete_parts (Nat.ne_zero_of_lt hn)]
  simp

/-- For `1 ≤ n`, the indiscrete one-part partition `(n)` has length `1`. -/
theorem partLength_indiscrete {n : ℕ} (hn : 1 ≤ n) :
    partLength (Nat.Partition.indiscrete n) = 1 := by
  rw [partLength_def, Nat.Partition.indiscrete_parts (Nat.ne_zero_of_lt hn)]
  simp

/-- For every `n : ℕ`, the indiscrete partition of `n` has Faà di Bruno coefficient `1`. -/
@[simp]
theorem faaDiBrunoCoeff_indiscrete (n : ℕ) :
    faaDiBrunoCoeff (Nat.Partition.indiscrete n) = 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [faaDiBrunoCoeff, partFactProd, multFactProd]
  · have hparts : (Nat.Partition.indiscrete n).parts = {n} :=
      Nat.Partition.indiscrete_parts (Nat.ne_of_gt hn)
    have hpf : partFactProd (Nat.Partition.indiscrete n) = n.factorial := by
      simp [partFactProd, hparts]
    have hmf : multFactProd (Nat.Partition.indiscrete n) = 1 := by
      rw [multFactProd_def, hparts]
      refine Finset.prod_eq_one fun i _ ↦ ?_
      by_cases hi : i = n <;> simp [hi]
    rw [faaDiBrunoCoeff_def, hpf, hmf, mul_one, Nat.div_self (Nat.factorial_pos n)]

/-- Counterexample on `Fin 3` to the un-inverted formula `printedFaaCoeff` ($\lambda! \times
|\lambda|!$): for the indiscrete partition $\lambda = (3)$ of $3$, there is $1$ partition of
`Fin 3` of shape $(3)$ whereas `printedFaaCoeff` evaluates to $6$. -/
theorem exists_partition_card_finpartition_ne_printedFaaCoeff :
    ∃ lam : (3 : ℕ).Partition,
      Nat.card {P : Finpartition (Finset.univ : Finset (Fin 3)) //
        finpartitionShape P = lam} ≠ printedFaaCoeff lam := by
  let lam : (Fintype.card (Fin 3)).Partition := Nat.Partition.indiscrete (Fintype.card (Fin 3))
  refine ⟨lam, ?_⟩
  rw [natCard_finpartition_with_shape lam]
  change faaDiBrunoCoeff (Nat.Partition.indiscrete 3) ≠
    printedFaaCoeff (Nat.Partition.indiscrete 3)
  rw [faaDiBrunoCoeff_indiscrete 3, printedFaaCoeff_def]
  have hpf : partFactProd (Nat.Partition.indiscrete 3) = 6 := by
    simp [partFactProd, Nat.factorial]
  have hmf : 1 ≤ multFactProd (Nat.Partition.indiscrete 3) :=
    multFactProd_pos (Nat.Partition.indiscrete 3)
  rw [hpf]
  omega

private theorem choose_two_merge_le {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    a * (a - 1) / 2 + b * (b - 1) / 2 + 1 ≤ (a + b) * (a + b - 1) / 2 := by
  have hev_a : 2 * (a * (a - 1) / 2) = a * (a - 1) :=
    Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self a)
  have hev_b : 2 * (b * (b - 1) / 2) = b * (b - 1) :=
    Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self b)
  have hev_ab : 2 * ((a + b) * (a + b - 1) / 2) = (a + b) * (a + b - 1) :=
    Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self (a + b))
  obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le' ha
  obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le' hb
  suffices h2 : 2 * ((a' + 1) * (a' + 1 - 1) / 2 + (b' + 1) * (b' + 1 - 1) / 2 + 1) ≤
      2 * ((a' + 1 + (b' + 1)) * (a' + 1 + (b' + 1) - 1) / 2) by omega
  have hmul : 2 * ((a' + 1) * (a' + 1 - 1) / 2 + (b' + 1) * (b' + 1 - 1) / 2 + 1) =
      (a' + 1) * (a' + 1 - 1) + (b' + 1) * (b' + 1 - 1) + 2 := by omega
  rw [hmul, hev_ab]
  simp only [Nat.add_sub_cancel, show a' + 1 + (b' + 1) - 1 = a' + b' + 1 by omega]
  nlinarith

private theorem list_edgeSum_add_length_le :
    ∀ (L : List ℕ), L ≠ [] → (∀ k ∈ L, 1 ≤ k) →
      (L.map fun k ↦ k * (k - 1) / 2).sum + L.length ≤ L.sum * (L.sum - 1) / 2 + 1
  | [], hne, _ => (hne rfl).elim
  | [b], _, _ => by simp
  | b :: c :: L', _, hpos => by
      have hb : 1 ≤ b := hpos b List.mem_cons_self
      have hc : 1 ≤ c := hpos c (List.mem_cons_of_mem b List.mem_cons_self)
      have htail_pos : ∀ k ∈ c :: L', 1 ≤ k :=
        fun k hk ↦ hpos k (List.mem_cons_of_mem b hk)
      have ih := list_edgeSum_add_length_le (c :: L') (List.cons_ne_nil c L') htail_pos
      have hsum_pos : 1 ≤ (c :: L').sum := by rw [List.sum_cons]; omega
      have hmerge := choose_two_merge_le hb hsum_pos
      simp only [List.map_cons, List.sum_cons, List.length_cons] at ih hmerge ⊢
      omega

/-- **Second-largest degree bound on partitions**: for `2 < n` and any partition `lam` of `n`
distinct from the one-part indiscrete partition `(n)`,
`partEdgeSum lam + partLength lam ≤ (n - 1) * (n - 2) / 2 + 2`. -/
theorem partEdgeSum_add_partLength_le_of_ne_indiscrete {n : ℕ} (hn : 2 < n)
    {lam : n.Partition} (hlam : lam ≠ Nat.Partition.indiscrete n) :
    partEdgeSum lam + partLength lam ≤ (n - 1) * (n - 2) / 2 + 2 := by
  have hn0 : n ≠ 0 := Nat.ne_zero_of_lt hn
  let L := lam.parts.toList
  have hLcoe : (L : Multiset ℕ) = lam.parts := Multiset.coe_toList lam.parts
  have hLpos : ∀ k ∈ L, 1 ≤ k := fun k hk ↦
    lam.parts_pos (by rwa [← hLcoe, Multiset.mem_coe])
  have hLsum : L.sum = n := by
    rw [← Multiset.sum_coe, hLcoe, lam.parts_sum]
  rcases L with _ | ⟨a, _ | ⟨b, L'⟩⟩
  · simp only [List.sum_nil] at hLsum
    exact (hn0 hLsum.symm).elim
  · simp only [List.sum_cons, List.sum_nil, add_zero] at hLsum
    subst hLsum
    refine (hlam (Nat.Partition.ext ?_)).elim
    rw [← hLcoe, Nat.Partition.indiscrete_parts hn0]
    rfl
  · have ha : 1 ≤ a := hLpos a List.mem_cons_self
    have htail : ∀ k ∈ b :: L', 1 ≤ k := fun k hk ↦ hLpos k (List.mem_cons_of_mem a hk)
    have htail_bound := list_edgeSum_add_length_le (b :: L') (List.cons_ne_nil b L') htail
    let s := (b :: L').sum
    have hs : 1 ≤ s := by
      have hb : 1 ≤ b := htail b List.mem_cons_self
      dsimp only [s]; rw [List.sum_cons]; omega
    have has : a + s = n := by simpa [s] using hLsum
    have hsplit : partEdgeSum lam + partLength lam ≤
        a * (a - 1) / 2 + s * (s - 1) / 2 + 2 := by
      have hpe : partEdgeSum lam =
          a * (a - 1) / 2 + ((b :: L').map fun k ↦ k * (k - 1) / 2).sum := by
        rw [partEdgeSum_def, ← hLcoe]; simp
      have hpl : partLength lam = (b :: L').length + 1 := by
        rw [partLength_def, ← hLcoe]; simp
      rw [hpe, hpl]
      dsimp only [s]
      omega
    have htwo : a * (a - 1) / 2 + s * (s - 1) / 2 ≤ (n - 1) * (n - 2) / 2 := by
      have hev_a : 2 * (a * (a - 1) / 2) = a * (a - 1) :=
        Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self a)
      have hev_s : 2 * (s * (s - 1) / 2) = s * (s - 1) :=
        Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self s)
      have hev_n : 2 * ((n - 1) * (n - 2) / 2) = (n - 1) * (n - 2) := by
        have hsub : n - 2 = (n - 1) - 1 := rfl
        rw [hsub]
        exact Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self (n - 1))
      obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le' ha
      obtain ⟨s', hs'⟩ := Nat.exists_eq_add_of_le' hs
      rw [hs'] at hev_s has ⊢
      simp only [Nat.add_sub_cancel] at hev_a hev_s ⊢
      suffices h2 : 2 * ((a' + 1) * a' / 2 + (s' + 1) * s' / 2) ≤
          2 * ((n - 1) * (n - 2) / 2) by omega
      have hmul : 2 * ((a' + 1) * a' / 2 + (s' + 1) * s' / 2) =
          (a' + 1) * a' + (s' + 1) * s' := by omega
      have hn1 : n - 1 = a' + s' + 1 := by omega
      have hn2 : n - 2 = a' + s' := by omega
      rw [hmul, hev_n, hn1, hn2]
      nlinarith
    omega

/-- Sharpness of `partEdgeSum_add_partLength_le_of_ne_indiscrete`: for every `2 < n`, the two-part
partition $(1, n - 1)$ of `n` is distinct from `(n)` and attains
`partEdgeSum lam + partLength lam = (n - 1) * (n - 2) / 2 + 2`. -/
theorem exists_ne_indiscrete_partEdgeSum_add_partLength_eq {n : ℕ} (hn : 2 < n) :
    ∃ lam : n.Partition, lam ≠ Nat.Partition.indiscrete n ∧
      partEdgeSum lam + partLength lam = (n - 1) * (n - 2) / 2 + 2 := by
  let lam : n.Partition :=
    { parts := {1, n - 1}
      parts_pos := fun {i} hi ↦ by
        rcases Multiset.mem_cons.mp hi with rfl | h
        · omega
        · rw [Multiset.mem_singleton.mp h]; omega
      parts_sum := by simp; omega }
  refine ⟨lam, fun heq ↦ ?_, ?_⟩
  · have hc := congrArg (fun p : n.Partition ↦ p.parts.card) heq
    simp [lam, Nat.Partition.indiscrete_parts (Nat.ne_zero_of_lt hn)] at hc
  · have hsub : n - 1 - 1 = n - 2 := by omega
    simp [partEdgeSum_def, partLength_def, lam, hsub]

end PartitionsAndFaaDiBruno

end Papers.arxiv_2404_09347
