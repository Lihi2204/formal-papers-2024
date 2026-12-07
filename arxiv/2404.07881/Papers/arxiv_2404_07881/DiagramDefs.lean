module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Lucas Pesenti, "Fourier
   Analysis of Iterative Algorithms", arXiv:2404.07881v2, https://arxiv.org/abs/2404.07881.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Sym.Sym2

import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

/-!
# Fourier Diagrams, Evaluation Maps, and Tree Operators

Formalizes the combinatorial objects and evaluation maps from Sections 3–4 (`diagram-calculus.tex`,
`asymptotic-operations-new.tex`, `results-statement.tex`) and Appendices A–B (`app-fourier.tex`,
`app-omitted-proofs.tex`, `app-scalars.tex`) of Jones and Pesenti, *"Fourier Analysis of Iterative
Algorithms"* (`arXiv:2404.07881v2`).

## Main definitions

- `VectorDiagram`, `ScalarDiagram`: concrete edge-labeled rooted and unrooted multigraphs without
  isolated non-root vertices (`def:diagram`, `def:scalar-diagrams`, `def:labeled-diagram`).
- `VectorDiagram.evalVector` ($Z_{\alpha, i}$), `ScalarDiagram.evalScalar` ($Z_\alpha$),
  `VectorDiagram.evalRepeated` ($\widetilde{Z}_{\alpha, i}$).
- `VectorDiagram.isolatedSet`, `ScalarDiagram.isolatedSet` ($I(\alpha)$, `def:isolated`).
- `FourierDiagram` ($\mathcal{A}$), `ScalarFourierDiagram` ($\mathcal{A}_{\mathrm{scalar}}$),
  `RootedTree` ($\mathcal{T}$), `OneBranchTree` ($\mathcal{S}$),
  `UnlabeledTree` ($\mathcal{T}_{\mathrm{scalar}}$), `RootedForest` ($\mathcal{F}$),
  `UnlabeledForest` ($\mathcal{F}_{\mathrm{scalar}}$).
- `VectorDiagram.extendRoot` ($\alpha^+$), `VectorDiagram.contractRoot` ($\sigma^-$),
  `extendRootEquiv` (`def:plus-minus-operators`, `lem:bijection`).

## Main results

- `VectorDiagram.Iso.evalVector_eq`, `VectorDiagram.evalVector_perm`: isomorphism invariance and
  $S_n$-equivariance of $Z_\alpha$.
- `extendRootEquiv_autCard`: the $+$ and $-$ operators are inverse bijections between $\mathcal{T}$
  and $\mathcal{S}$ preserving $|\mathrm{Aut}(\tau)|$ (`lem:bijection`).
- Helper lemmas `sym2_mem_map_of_mem` and `multiset_nodup_map_iff` for mapping edges under vertex
  embeddings.
-/

public section

noncomputable section

open Finset Set
open scoped BigOperators

namespace Papers.arxiv_2404_07881

/-! ### Section 1: Symmetrized Matrix Entry on Unordered Pairs -/

/-- Symmetrized matrix entry on an unordered pair $e \in \mathrm{Sym}^2(\mathrm{Fin}\,n)$.
Equals $A_{ij}$ whenever $A$ is symmetric. -/
@[expose] def sym2Entry {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Sym2 (Fin n) → ℝ :=
  Sym2.lift ⟨fun i j ↦ (A i j + A j i) / 2, fun i j ↦ by ring⟩

@[simp]
theorem sym2Entry_mk {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    sym2Entry A s(i, j) = (A i j + A j i) / 2 := rfl

theorem sym2Entry_eq_of_symm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, A i j = A j i) (i j : Fin n) :
    sym2Entry A s(i, j) = A i j := by
  simp [sym2Entry, hA i j]

theorem sym2Entry_submatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (π : Equiv.Perm (Fin n))
    (e : Sym2 (Fin n)) :
    sym2Entry (A.submatrix π π) e = sym2Entry A (e.map π) := by
  induction e using Sym2.ind with
  | _ u v => simp [sym2Entry]

theorem sym2_isDiag_map_iff {α β : Type*} {f : α → β} (hf : Function.Injective f)
    {e : Sym2 α} : (e.map f).IsDiag ↔ e.IsDiag := by
  induction e using Sym2.ind with
  | _ u v => simp [hf.eq_iff]

theorem sym2_mem_map_of_mem {α β : Type*} {f : α → β} {a : α} {e : Sym2 α} (h : a ∈ e) :
    f a ∈ e.map f :=
  Sym2.mem_map.mpr ⟨a, h, rfl⟩

theorem multiset_nodup_map_iff {α β : Type*} {f : α → β} (hf : Function.Injective f)
    (s : Multiset α) : (s.map f).Nodup ↔ s.Nodup :=
  Quotient.inductionOn s fun _ ↦ List.nodup_map_iff hf

theorem simpleGraphIso_connected {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (h : G.Connected) : H.Connected := by
  have : Nonempty W := h.nonempty.map e
  exact SimpleGraph.Connected.mk fun u v ↦ by
    obtain ⟨p⟩ := h.preconnected (e.symm u) (e.symm v)
    have h1 : e (e.symm u) = u := e.apply_symm_apply u
    have h2 : e (e.symm v) = v := e.apply_symm_apply v
    rw [← h1, ← h2]
    exact ⟨p.map e.toHom⟩

theorem simpleGraphIso_isTree {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (h : G.IsTree) : H.IsTree :=
  ⟨simpleGraphIso_connected e h.connected,
   fun _ c hc ↦ h.isAcyclic (c.map e.symm.toHom) (hc.map e.symm.injective)⟩

/-! ### Section 2: Concrete Vector and Scalar Fourier Diagrams -/

/-- A concrete (vertex-labeled) edge-labeled rooted Fourier diagram (`def:diagram`,
`def:labeled-diagram`). The vertex set is `Fin (numNonRoot + 1)` with root `0`, `edges1` is the
multiset $E_1(\alpha)$ of unlabeled edges, and `edges2` is the multiset $E_2(\alpha)$ of
2-labeled edges. No non-root vertex may be isolated. -/
@[ext]
structure VectorDiagram where
  /-- Number of non-root vertices (so $|V(\alpha)| = \text{numNonRoot} + 1$). -/
  numNonRoot : ℕ
  /-- Unlabeled undirected edges $E_1(\alpha)$. -/
  edges1 : Multiset (Sym2 (Fin (numNonRoot + 1)))
  /-- 2-labeled undirected edges $E_2(\alpha)$. -/
  edges2 : Multiset (Sym2 (Fin (numNonRoot + 1)))
  /-- Every non-root vertex is incident to at least one edge. -/
  no_isolated_nonroot : ∀ v : Fin (numNonRoot + 1), v ≠ 0 → ∃ e ∈ edges1 + edges2, v ∈ e

/-- A concrete (vertex-labeled) edge-labeled scalar Fourier diagram (`def:scalar-diagrams`).
The vertex set is `Fin numVerts`, and no vertex may be isolated. -/
@[ext]
structure ScalarDiagram where
  /-- Number of vertices $|V(\alpha)|$. -/
  numVerts : ℕ
  /-- Unlabeled undirected edges $E_1(\alpha)$. -/
  edges1 : Multiset (Sym2 (Fin numVerts))
  /-- 2-labeled undirected edges $E_2(\alpha)$. -/
  edges2 : Multiset (Sym2 (Fin numVerts))
  /-- Every vertex is incident to at least one edge. -/
  no_isolated : ∀ v : Fin numVerts, ∃ e ∈ edges1 + edges2, v ∈ e

namespace VectorDiagram

/-- Number of vertices $|V(\alpha)| = \text{numNonRoot} + 1$. -/
@[expose] def numVerts (α : VectorDiagram) : ℕ := α.numNonRoot + 1

/-- Combined multiset of all edges $E_1(\alpha) + E_2(\alpha)$ (treating 2-labeled edges as single
edges for multiplicity/isolation counts). -/
@[expose] def allEdges (α : VectorDiagram) : Multiset (Sym2 (Fin (α.numNonRoot + 1))) :=
  α.edges1 + α.edges2

theorem allEdges_eq (α : VectorDiagram) : α.allEdges = α.edges1 + α.edges2 := rfl

/-- Total edge degree $|E(\alpha)| = |E_1(\alpha)| + 2|E_2(\alpha)|$, counting each 2-labeled edge
twice (`def:labeled-diagram`). -/
@[expose] def edgeWeight (α : VectorDiagram) : ℕ :=
  α.edges1.card + 2 * α.edges2.card

theorem edgeWeight_eq (α : VectorDiagram) :
    α.edgeWeight = α.edges1.card + 2 * α.edges2.card := rfl

/-- The singleton vector diagram $\rootpic$ with 1 vertex (the root) and no edges. -/
@[expose] def singleton : VectorDiagram where
  numNonRoot := 0
  edges1 := 0
  edges2 := 0
  no_isolated_nonroot := fun v hv ↦ False.elim (hv (Fin.eq_zero v))

theorem singleton_numNonRoot : singleton.numNonRoot = 0 := rfl

theorem singleton_edges1 : singleton.edges1 = 0 := rfl

theorem singleton_edges2 : singleton.edges2 = 0 := rfl

/-- A vector diagram is *proper* if it has no 2-labeled edges, no multiedges, and no self-loops
(`diagram-calculus.tex`, Definition of proper Fourier diagram). -/
@[expose] def IsProper (α : VectorDiagram) : Prop :=
  α.edges2 = 0 ∧ α.edges1.Nodup ∧ ∀ e ∈ α.edges1, ¬ e.IsDiag

/-- The subset $I(\alpha)$ of non-root vertices all of whose incident edges have multiplicity
$\ge 2$ or are self-loops, treating 2-labeled edges as normal edges (`def:isolated` and
`app-omitted-proofs.tex:36-39`). -/
@[expose] def isolatedSet (α : VectorDiagram) : Finset (Fin (α.numNonRoot + 1)) :=
  Finset.univ.filter fun v ↦
    v ≠ 0 ∧ ∀ e ∈ α.allEdges, v ∈ e → e.IsDiag ∨ 2 ≤ α.allEdges.count e

theorem isolatedSet_eq (α : VectorDiagram) :
    α.isolatedSet = Finset.univ.filter fun v ↦
      v ≠ 0 ∧ ∀ e ∈ α.allEdges, v ∈ e → e.IsDiag ∨ 2 ≤ α.allEdges.count e := rfl

/-- The underlying simple graph of a vector diagram (forgetting multiplicities, labels, and
self-loops). -/
@[expose] def underlyingGraph (α : VectorDiagram) : SimpleGraph (Fin (α.numNonRoot + 1)) where
  Adj u v := u ≠ v ∧ s(u, v) ∈ α.allEdges
  symm := ⟨fun _ _ ⟨hne, hmem⟩ ↦ ⟨hne.symm, by rwa [Sym2.eq_swap]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

theorem underlyingGraph_adj_eq (α : VectorDiagram) (u v : Fin (α.numNonRoot + 1)) :
    α.underlyingGraph.Adj u v = (u ≠ v ∧ s(u, v) ∈ α.allEdges) := rfl

instance (α : VectorDiagram) : DecidableRel α.underlyingGraph.Adj := by
  intro u v
  change Decidable (u ≠ v ∧ s(u, v) ∈ α.allEdges)
  infer_instance

/-- A vector diagram is connected if its underlying simple graph is connected. -/
@[expose] def IsConnected (α : VectorDiagram) : Prop := α.underlyingGraph.Connected

/-- A vector diagram is a rooted tree ($\mathcal{T}$) if it is proper and its underlying simple
graph is a tree (`def:diagram-notations`). -/
@[expose] def IsTree (α : VectorDiagram) : Prop := α.IsProper ∧ α.underlyingGraph.IsTree

/-- A vector diagram is a one-branch rooted tree ($\mathcal{S}$) if it is a rooted tree whose root
has degree 1 (`def:diagram-notations`). -/
@[expose] def IsOneBranchTree (α : VectorDiagram) : Prop :=
  α.IsTree ∧ α.underlyingGraph.degree 0 = 1

theorem isOneBranchTree_eq (α : VectorDiagram) :
    α.IsOneBranchTree = (α.IsTree ∧ α.underlyingGraph.degree 0 = 1) := rfl

/-- A vector diagram is a rooted forest ($\mathcal{F}$) if it is proper and acyclic. -/
@[expose] def IsForest (α : VectorDiagram) : Prop := α.IsProper ∧ α.underlyingGraph.IsAcyclic

/-- The diagram vector evaluation $Z_{\alpha, i}(A)$ (`def:Zal`, `app-omitted-proofs.tex:27-30`). -/
@[expose] def evalVector (α : VectorDiagram) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℝ :=
  ∑ φ ∈ Finset.univ.filter (fun φ : Fin (α.numNonRoot + 1) ↪ Fin n ↦ φ 0 = i),
    (α.edges1.map (fun e ↦ sym2Entry A (e.map φ))).prod *
    (α.edges2.map (fun e ↦ sym2Entry A (e.map φ) ^ 2 - (n : ℝ)⁻¹)).prod

theorem evalVector_eq (α : VectorDiagram) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    α.evalVector A i =
      ∑ φ ∈ Finset.univ.filter (fun φ : Fin (α.numNonRoot + 1) ↪ Fin n ↦ φ 0 = i),
        (α.edges1.map (fun e ↦ sym2Entry A (e.map φ))).prod *
        (α.edges2.map (fun e ↦ sym2Entry A (e.map φ) ^ 2 - (n : ℝ)⁻¹)).prod := rfl

/-- The repeated-label diagram evaluation $\widetilde{Z}_{\alpha, i}(A)$
(`app-fourier.tex:187-191`). -/
@[expose] def evalRepeated (α : VectorDiagram) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℝ :=
  ∑ φ ∈ Finset.univ.filter (fun φ : Fin (α.numNonRoot + 1) → Fin n ↦ φ 0 = i),
    (α.edges1.map (fun e ↦ sym2Entry A (e.map φ))).prod *
    (α.edges2.map (fun e ↦ sym2Entry A (e.map φ) ^ 2 - (n : ℝ)⁻¹)).prod

theorem evalRepeated_eq (α : VectorDiagram) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    α.evalRepeated A i =
      ∑ φ ∈ Finset.univ.filter (fun φ : Fin (α.numNonRoot + 1) → Fin n ↦ φ 0 = i),
        (α.edges1.map (fun e ↦ sym2Entry A (e.map φ))).prod *
        (α.edges2.map (fun e ↦ sym2Entry A (e.map φ) ^ 2 - (n : ℝ)⁻¹)).prod := rfl

@[simp]
theorem evalVector_singleton {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    singleton.evalVector A i = 1 := by
  let φ₀ : Fin 1 ↪ Fin n := ⟨fun _ ↦ i, fun a b _ ↦ Subsingleton.elim a b⟩
  have hfilt : Finset.univ.filter (fun φ : Fin 1 ↪ Fin n ↦ φ 0 = i) = {φ₀} := by
    ext φ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h; ext x; rw [Fin.eq_zero x, h]; rfl
    · rintro rfl; rfl
  unfold evalVector
  change (∑ φ ∈ Finset.univ.filter (fun φ : Fin 1 ↪ Fin n ↦ φ 0 = i), _) = 1
  rw [hfilt]
  simp [singleton]

@[simp]
theorem evalRepeated_singleton {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    singleton.evalRepeated A i = 1 := by
  let φ₀ : Fin 1 → Fin n := fun _ ↦ i
  have hfilt : Finset.univ.filter (fun φ : Fin 1 → Fin n ↦ φ 0 = i) = {φ₀} := by
    ext φ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h; ext x; rw [Fin.eq_zero x, h]
    · rintro rfl; rfl
  unfold evalRepeated
  change (∑ φ ∈ Finset.univ.filter (fun φ : Fin 1 → Fin n ↦ φ 0 = i), _) = 1
  rw [hfilt]
  simp [singleton]

theorem evalVector_eq_zero_of_lt (α : VectorDiagram) {n : ℕ} (h : n < α.numVerts)
    (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    α.evalVector A i = 0 := by
  have hempty : Finset.univ.filter (fun φ : Fin (α.numNonRoot + 1) ↪ Fin n ↦ φ 0 = i) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro φ _
    have hle := Fintype.card_le_of_injective φ φ.injective
    simp only [Fintype.card_fin] at hle
    exact absurd hle (not_le.mpr h)
  simp [evalVector, hempty]

/-- $S_n$-equivariance of $Z_\alpha$ (`diagram-calculus.tex:105`):
$Z_{\alpha, i}(\pi(A)) = Z_{\alpha, \pi(i)}(A)$ for all $\pi \in S_n$. -/
theorem evalVector_perm (α : VectorDiagram) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (π : Equiv.Perm (Fin n)) (i : Fin n) :
    α.evalVector (A.submatrix π π) i = α.evalVector A (π i) := by
  unfold evalVector
  refine Finset.sum_nbij'
    (fun φ ↦ φ.trans π.toEmbedding)
    (fun ψ ↦ ψ.trans π.symm.toEmbedding)
    (fun φ hφ ↦ ?_) (fun ψ hψ ↦ ?_) (fun φ _ ↦ ?_) (fun ψ _ ↦ ?_) (fun φ _ ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hφ ⊢
    simp [hφ]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hψ ⊢
    simp [hψ]
  · ext x; simp
  · ext x; simp
  · congr 1
    · congr 1
      refine Multiset.map_congr rfl fun e _ ↦ ?_
      rw [sym2Entry_submatrix, Sym2.map_map]
      rfl
    · congr 1
      refine Multiset.map_congr rfl fun e _ ↦ ?_
      rw [sym2Entry_submatrix, Sym2.map_map]
      rfl

/-- A rooted isomorphism between two concrete vector diagrams. -/
@[ext]
structure Iso (α β : VectorDiagram) where
  /-- Bijection on vertex sets. -/
  toEquiv : Fin (α.numNonRoot + 1) ≃ Fin (β.numNonRoot + 1)
  /-- Preserves the root vertex `0`. -/
  map_root : toEquiv 0 = 0
  /-- Maps unlabeled edges to unlabeled edges. -/
  map_edges1 : α.edges1.map (Sym2.map toEquiv) = β.edges1
  /-- Maps 2-labeled edges to 2-labeled edges. -/
  map_edges2 : α.edges2.map (Sym2.map toEquiv) = β.edges2

namespace Iso

/-- Identity isomorphism. -/
def refl (α : VectorDiagram) : Iso α α where
  toEquiv := Equiv.refl _
  map_root := rfl
  map_edges1 := by simp [Sym2.map_id]
  map_edges2 := by simp [Sym2.map_id]

/-- Inverse isomorphism. -/
def symm {α β : VectorDiagram} (f : Iso α β) : Iso β α where
  toEquiv := f.toEquiv.symm
  map_root := f.toEquiv.symm_apply_eq.mpr f.map_root.symm
  map_edges1 := by
    rw [← f.map_edges1, Multiset.map_map]
    have hcomp : Sym2.map f.toEquiv.symm ∘ Sym2.map f.toEquiv = id := by
      ext e; induction e using Sym2.ind with | _ u v => simp
    rw [hcomp, Multiset.map_id]
  map_edges2 := by
    rw [← f.map_edges2, Multiset.map_map]
    have hcomp : Sym2.map f.toEquiv.symm ∘ Sym2.map f.toEquiv = id := by
      ext e; induction e using Sym2.ind with | _ u v => simp
    rw [hcomp, Multiset.map_id]

/-- Composition of isomorphisms. -/
def trans {α β γ : VectorDiagram} (f : Iso α β) (g : Iso β γ) : Iso α γ where
  toEquiv := f.toEquiv.trans g.toEquiv
  map_root := by simp [f.map_root, g.map_root]
  map_edges1 := by
    rw [← g.map_edges1, ← f.map_edges1, Multiset.map_map]
    refine Multiset.map_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with | _ u v => simp
  map_edges2 := by
    rw [← g.map_edges2, ← f.map_edges2, Multiset.map_map]
    refine Multiset.map_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with | _ u v => simp

theorem map_allEdges {α β : VectorDiagram} (f : Iso α β) :
    α.allEdges.map (Sym2.map f.toEquiv) = β.allEdges := by
  simp [allEdges, f.map_edges1, f.map_edges2]

theorem numNonRoot_eq {α β : VectorDiagram} (f : Iso α β) : α.numNonRoot = β.numNonRoot := by
  have h := Fintype.card_congr f.toEquiv
  simp only [Fintype.card_fin] at h
  omega

theorem edgeWeight_eq {α β : VectorDiagram} (f : Iso α β) : α.edgeWeight = β.edgeWeight := by
  simp only [edgeWeight, ← f.map_edges1, ← f.map_edges2, Multiset.card_map]

theorem isProper_iff {α β : VectorDiagram} (f : Iso α β) : α.IsProper ↔ β.IsProper := by
  have hinj : Function.Injective (Sym2.map f.toEquiv) := Sym2.map.injective f.toEquiv.injective
  simp only [IsProper, ← f.map_edges1, ← f.map_edges2, Multiset.map_eq_zero,
    multiset_nodup_map_iff hinj]
  constructor
  · rintro ⟨h2, hnd, hdiag⟩
    refine ⟨h2, hnd, fun e he ↦ ?_⟩
    obtain ⟨e₀, he₀, rfl⟩ := Multiset.mem_map.mp he
    intro hd
    exact hdiag e₀ he₀ ((sym2_isDiag_map_iff f.toEquiv.injective).mp hd)
  · rintro ⟨h2, hnd, hdiag⟩
    refine ⟨h2, hnd, fun e he hd ↦ ?_⟩
    exact hdiag (e.map f.toEquiv) (Multiset.mem_map_of_mem _ he)
      ((sym2_isDiag_map_iff f.toEquiv.injective).mpr hd)

/-- Induced simple graph isomorphism on underlying graphs. -/
@[expose] def toSimpleGraphIso {α β : VectorDiagram} (f : Iso α β) :
    α.underlyingGraph ≃g β.underlyingGraph where
  toEquiv := f.toEquiv
  map_rel_iff' := by
    intro u v
    change (f.toEquiv u ≠ f.toEquiv v ∧ s(f.toEquiv u, f.toEquiv v) ∈ β.allEdges) ↔
      (u ≠ v ∧ s(u, v) ∈ α.allEdges)
    rw [ne_eq, f.toEquiv.injective.eq_iff, ← f.map_allEdges,
      show s(f.toEquiv u, f.toEquiv v) = Sym2.map f.toEquiv s(u, v) from rfl,
      Multiset.mem_map_of_injective (Sym2.map.injective f.toEquiv.injective)]

theorem card_isolatedSet_eq {α β : VectorDiagram} (f : Iso α β) :
    α.isolatedSet.card = β.isolatedSet.card := by
  have hinj : Function.Injective (Sym2.map f.toEquiv) := Sym2.map.injective f.toEquiv.injective
  refine Finset.card_nbij' (fun v ↦ f.toEquiv v) (fun w ↦ f.toEquiv.symm w)
    (fun v hv ↦ ?_) (fun w hw ↦ ?_) (fun v _ ↦ f.toEquiv.symm_apply_apply v)
    (fun w _ ↦ f.toEquiv.apply_symm_apply w)
  · simp only [isolatedSet, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    refine ⟨fun h ↦ hv.1 (f.toEquiv.injective (h.trans f.map_root.symm)), fun e he hmem ↦ ?_⟩
    rw [← f.map_allEdges] at he ⊢
    obtain ⟨e₀, he₀, rfl⟩ := Multiset.mem_map.mp he
    have hv0 : v ∈ e₀ := by
      induction e₀ using Sym2.ind with
      | _ a b =>
        simp only [Sym2.map_mk, Sym2.mem_iff] at hmem ⊢
        exact hmem.imp (fun h ↦ f.toEquiv.injective h) (fun h ↦ f.toEquiv.injective h)
    rcases hv.2 e₀ he₀ hv0 with hd | hc
    · exact Or.inl ((sym2_isDiag_map_iff f.toEquiv.injective).mpr hd)
    · right
      rwa [Multiset.count_map_eq_count' _ _ hinj]
  · simp only [isolatedSet, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    refine ⟨fun h ↦ hw.1 (by rw [← f.map_root, ← h, f.toEquiv.apply_symm_apply]),
      fun e he hmem ↦ ?_⟩
    have he' : e.map f.toEquiv ∈ β.allEdges := by
      rw [← f.map_allEdges]; exact Multiset.mem_map_of_mem _ he
    have hw' : w ∈ e.map f.toEquiv := by
      rw [← f.toEquiv.apply_symm_apply w]
      exact sym2_mem_map_of_mem hmem
    rcases hw.2 (e.map f.toEquiv) he' hw' with hd | hc
    · exact Or.inl ((sym2_isDiag_map_iff f.toEquiv.injective).mp hd)
    · right
      rw [← f.map_allEdges, Multiset.count_map_eq_count' _ _ hinj] at hc
      exact hc

theorem evalVector_eq {α β : VectorDiagram} (f : Iso α β) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    α.evalVector A i = β.evalVector A i := by
  have hsym0 : f.toEquiv.symm 0 = 0 := f.toEquiv.symm_apply_eq.mpr f.map_root.symm
  unfold evalVector
  refine Finset.sum_nbij'
    (fun φ ↦ f.toEquiv.symm.toEmbedding.trans φ)
    (fun ψ ↦ f.toEquiv.toEmbedding.trans ψ)
    (fun φ hφ ↦ ?_) (fun ψ hψ ↦ ?_) (fun φ _ ↦ ?_) (fun ψ _ ↦ ?_) (fun φ _ ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hφ ⊢
    simp [hsym0, hφ]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hψ ⊢
    simp [f.map_root, hψ]
  · ext x; simp
  · ext x; simp
  · rw [← f.map_edges1, ← f.map_edges2, Multiset.map_map, Multiset.map_map]
    congr 1
    · congr 1
      refine Multiset.map_congr rfl fun e _ ↦ ?_
      simp only [Function.comp_apply, Sym2.map_map]
      congr 1
      induction e using Sym2.ind with | _ u v => simp
    · congr 1
      refine Multiset.map_congr rfl fun e _ ↦ ?_
      simp only [Function.comp_apply, Sym2.map_map]
      congr 2
      induction e using Sym2.ind with | _ u v => simp

theorem evalRepeated_eq {α β : VectorDiagram} (f : Iso α β) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    α.evalRepeated A i = β.evalRepeated A i := by
  have hsym0 : f.toEquiv.symm 0 = 0 := f.toEquiv.symm_apply_eq.mpr f.map_root.symm
  unfold evalRepeated
  refine Finset.sum_nbij'
    (fun φ ↦ φ ∘ f.toEquiv.symm)
    (fun ψ ↦ ψ ∘ f.toEquiv)
    (fun φ hφ ↦ ?_) (fun ψ hψ ↦ ?_) (fun φ _ ↦ ?_) (fun ψ _ ↦ ?_) (fun φ _ ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hφ ⊢
    simp [hsym0, hφ]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hψ ⊢
    simp [f.map_root, hψ]
  · ext x; simp
  · ext x; simp
  · rw [← f.map_edges1, ← f.map_edges2, Multiset.map_map, Multiset.map_map]
    congr 1
    · congr 1
      refine Multiset.map_congr rfl fun e _ ↦ ?_
      simp only [Function.comp_apply, Sym2.map_map]
      congr 1
      induction e using Sym2.ind with | _ u v => simp
    · congr 1
      refine Multiset.map_congr rfl fun e _ ↦ ?_
      simp only [Function.comp_apply, Sym2.map_map]
      congr 2
      induction e using Sym2.ind with | _ u v => simp

end Iso

/-- Automorphism type $\mathrm{Aut}(\alpha)$ of a vector diagram (fixing the root). -/
abbrev Aut (α : VectorDiagram) : Type := Iso α α

instance (α : VectorDiagram) : DecidableEq (Aut α) :=
  fun f g ↦ decidable_of_iff (f.toEquiv = g.toEquiv)
    ⟨fun h ↦ Iso.ext h, fun h ↦ congrArg Iso.toEquiv h⟩

instance (α : VectorDiagram) : Fintype (Aut α) :=
  Fintype.ofInjective
    (fun f : Aut α ↦ (f.toEquiv : Fin (α.numNonRoot + 1) → Fin (α.numNonRoot + 1)))
    fun _ _ h ↦ Iso.ext (Equiv.ext (congrFun h))

/-- Number of root-fixing automorphisms $|\mathrm{Aut}(\alpha)|$. -/
@[expose] def autCard (α : VectorDiagram) : ℕ := Fintype.card (Aut α)

theorem autCard_eq (α : VectorDiagram) : α.autCard = Fintype.card (Aut α) := rfl

theorem autCard_pos (α : VectorDiagram) : 0 < α.autCard :=
  Fintype.card_pos_iff.mpr ⟨Iso.refl α⟩

theorem Iso.autCard_eq {α β : VectorDiagram} (f : Iso α β) : α.autCard = β.autCard := by
  refine Fintype.card_congr
    { toFun := fun g ↦ (f.symm.trans g).trans f
      invFun := fun h ↦ (f.trans h).trans f.symm
      left_inv := fun g ↦ Iso.ext (Equiv.ext fun x ↦ by simp [Iso.trans, Iso.symm])
      right_inv := fun h ↦ Iso.ext (Equiv.ext fun x ↦ by simp [Iso.trans, Iso.symm]) }

/-- Isomorphism setoid on concrete vector diagrams. -/
@[expose] def isoSetoid : Setoid VectorDiagram where
  r α β := Nonempty (Iso α β)
  iseqv :=
    ⟨fun α ↦ ⟨Iso.refl α⟩,
     fun ⟨f⟩ ↦ ⟨f.symm⟩,
     fun ⟨f⟩ ⟨g⟩ ↦ ⟨f.trans g⟩⟩

/-- Extending the root of a vector diagram by one edge (`def:plus-minus-operators`, $\alpha^+$):
adds a new root vertex `0`, shifts existing vertices by `Fin.succ`, and connects `0` to `1`
(the old root). -/
abbrev extendRoot (α : VectorDiagram) : VectorDiagram where
  numNonRoot := α.numNonRoot + 1
  edges1 := s((0 : Fin (α.numNonRoot + 2)), (0 : Fin (α.numNonRoot + 1)).succ) ::ₘ
    α.edges1.map (Sym2.map Fin.succ)
  edges2 := α.edges2.map (Sym2.map Fin.succ)
  no_isolated_nonroot := by
    intro v hv
    refine Fin.cases (fun h0 ↦ False.elim (h0 rfl)) (fun u _ ↦ ?_) v hv
    by_cases hu : u = 0
    · subst hu
      exact ⟨s((0 : Fin (α.numNonRoot + 2)), (0 : Fin (α.numNonRoot + 1)).succ),
        Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)), by simp⟩
    · obtain ⟨e, he, hmem⟩ := α.no_isolated_nonroot u hu
      refine ⟨e.map Fin.succ, ?_, sym2_mem_map_of_mem hmem⟩
      rcases Multiset.mem_add.mp he with h1 | h2
      · exact Multiset.mem_add.mpr
          (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_map_of_mem _ h1)))
      · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_map_of_mem _ h2))

theorem extendRoot_numNonRoot (α : VectorDiagram) :
    α.extendRoot.numNonRoot = α.numNonRoot + 1 := rfl

theorem extendRoot_edges1 (α : VectorDiagram) :
    α.extendRoot.edges1 =
      s((0 : Fin (α.numNonRoot + 2)), (0 : Fin (α.numNonRoot + 1)).succ) ::ₘ
        α.edges1.map (Sym2.map Fin.succ) := rfl

theorem extendRoot_edges2 (α : VectorDiagram) :
    α.extendRoot.edges2 = α.edges2.map (Sym2.map Fin.succ) := rfl

theorem extendRoot_allEdges (α : VectorDiagram) :
    α.extendRoot.allEdges =
      s((0 : Fin (α.numNonRoot + 2)), (0 : Fin (α.numNonRoot + 1)).succ) ::ₘ
        α.allEdges.map (Sym2.map Fin.succ) := by
  change (s((0 : Fin (α.numNonRoot + 2)), (0 : Fin (α.numNonRoot + 1)).succ) ::ₘ
      α.edges1.map (Sym2.map Fin.succ)) + α.edges2.map (Sym2.map Fin.succ) =
    s((0 : Fin (α.numNonRoot + 2)), (0 : Fin (α.numNonRoot + 1)).succ) ::ₘ
      (α.edges1 + α.edges2).map (Sym2.map Fin.succ)
  rw [Multiset.map_add, Multiset.cons_add]

theorem extendRoot_edgeWeight (α : VectorDiagram) :
    α.extendRoot.edgeWeight = α.edgeWeight + 1 := by
  simp [extendRoot, edgeWeight]
  omega

theorem extendRoot_isolatedSet_card (α : VectorDiagram) :
    α.extendRoot.isolatedSet.card = α.isolatedSet.card := by
  have hinj : Function.Injective (Sym2.map (Fin.succ : Fin (α.numNonRoot + 1) → _)) :=
    Sym2.map.injective (Fin.succ_injective _)
  have h0_not_mem : ∀ e ∈ α.allEdges,
      s((0 : Fin (α.numNonRoot + 2)), (0 : Fin (α.numNonRoot + 1)).succ) ≠ e.map Fin.succ := by
    intro e _ h
    have h0 : (0 : Fin (α.numNonRoot + 2)) ∈ e.map Fin.succ := by rw [← h]; simp
    obtain ⟨u, _, hu⟩ := Sym2.mem_map.mp h0
    exact Fin.succ_ne_zero u hu
  have hall_eq := extendRoot_allEdges α
  symm
  refine Finset.card_nbij (fun u : Fin (α.numNonRoot + 1) ↦ u.succ) ?_ ?_ ?_
  · intro u hu
    simp only [isolatedSet, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    refine ⟨Fin.succ_ne_zero u, fun e he hmem ↦ ?_⟩
    rw [hall_eq] at he ⊢
    rcases Multiset.mem_cons.mp he with rfl | he'
    · exfalso
      simp only [Sym2.mem_iff] at hmem
      rcases hmem with h1 | h2
      · exact Fin.succ_ne_zero u h1
      · exact hu.1 (Fin.succ_inj.mp h2)
    · obtain ⟨e₀, he₀, rfl⟩ := Multiset.mem_map.mp he'
      have hu₀ : u ∈ e₀ := by
        obtain ⟨w, hw, hwu⟩ := Sym2.mem_map.mp hmem
        exact Fin.succ_inj.mp hwu ▸ hw
      rcases hu.2 e₀ he₀ hu₀ with hd | hc
      · exact Or.inl ((sym2_isDiag_map_iff (Fin.succ_injective _)).mpr hd)
      · right
        rw [Multiset.count_cons_of_ne (h0_not_mem e₀ he₀).symm,
          Multiset.count_map_eq_count' _ _ hinj]
        exact hc
  · intro u₁ _ u₂ _ h
    exact Fin.succ_inj.mp h
  · intro v hv
    simp only [isolatedSet, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨u, rfl⟩ := Fin.exists_succ_eq.mpr hv.1
    refine ⟨u, ?_, rfl⟩
    simp only [isolatedSet, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    have hu0 : u ≠ 0 := by
      intro h0
      have he_mem : s((0 : Fin (α.numNonRoot + 2)), (0 : Fin (α.numNonRoot + 1)).succ) ∈
          α.extendRoot.allEdges := by
        rw [hall_eq]; exact Multiset.mem_cons_self _ _
      have hu_in : u.succ ∈
          s((0 : Fin (α.numNonRoot + 2)), (0 : Fin (α.numNonRoot + 1)).succ) := by
        rw [h0]; exact Sym2.mem_mk_right _ _
      rcases hv.2 _ he_mem hu_in with hd | hc
      · simp only [Sym2.mk_isDiag_iff] at hd
        exact Fin.succ_ne_zero 0 hd.symm
      · rw [hall_eq, Multiset.count_cons_self] at hc
        have hc0 : Multiset.count
            s((0 : Fin (α.numNonRoot + 2)), (0 : Fin (α.numNonRoot + 1)).succ)
            (α.allEdges.map (Sym2.map Fin.succ)) = 0 := by
          rw [Multiset.count_eq_zero]
          intro hmem
          obtain ⟨e₀, he₀, heq⟩ := Multiset.mem_map.mp hmem
          exact h0_not_mem e₀ he₀ heq.symm
        omega
    refine ⟨hu0, fun e₀ he₀ hu₀ ↦ ?_⟩
    have he_mem : e₀.map Fin.succ ∈ α.extendRoot.allEdges := by
      rw [hall_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_map_of_mem _ he₀)
    rcases hv.2 (e₀.map Fin.succ) he_mem (sym2_mem_map_of_mem hu₀) with hd | hc
    · exact Or.inl ((sym2_isDiag_map_iff (Fin.succ_injective _)).mp hd)
    · right
      rw [hall_eq, Multiset.count_cons_of_ne (h0_not_mem e₀ he₀).symm,
        Multiset.count_map_eq_count' _ _ hinj] at hc
      exact hc

theorem extendRoot_adj_zero_iff (α : VectorDiagram) (v : Fin (α.numNonRoot + 2)) :
    α.extendRoot.underlyingGraph.Adj 0 v ↔ v = (0 : Fin (α.numNonRoot + 1)).succ := by
  change ((0 : Fin (α.numNonRoot + 2)) ≠ v ∧ s(0, v) ∈ α.extendRoot.allEdges) ↔ _
  rw [extendRoot_allEdges, Multiset.mem_cons]
  constructor
  · rintro ⟨_, heq | hmap⟩
    · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
      rcases heq with ⟨_, rfl⟩ | ⟨h0, _⟩
      · rfl
      · exact False.elim (Fin.succ_ne_zero 0 h0.symm)
    · obtain ⟨e₀, _, heq⟩ := Multiset.mem_map.mp hmap
      have h0 : (0 : Fin (α.numNonRoot + 2)) ∈ e₀.map Fin.succ := by rw [heq]; simp
      obtain ⟨w, _, hw⟩ := Sym2.mem_map.mp h0
      exact False.elim (Fin.succ_ne_zero w hw)
  · rintro rfl
    exact ⟨(Fin.succ_ne_zero 0).symm, Or.inl rfl⟩

theorem extendRoot_degree_zero (α : VectorDiagram) :
    α.extendRoot.underlyingGraph.degree 0 = 1 := by
  rw [SimpleGraph.degree, Finset.card_eq_one]
  refine ⟨(0 : Fin (α.numNonRoot + 1)).succ, ?_⟩
  ext v
  simp [SimpleGraph.mem_neighborFinset, extendRoot_adj_zero_iff]

theorem extendRoot_adj_succ_iff (α : VectorDiagram) (u v : Fin (α.numNonRoot + 1)) :
    α.extendRoot.underlyingGraph.Adj u.succ v.succ ↔ α.underlyingGraph.Adj u v := by
  change (u.succ ≠ v.succ ∧ s(u.succ, v.succ) ∈ α.extendRoot.allEdges) ↔
    (u ≠ v ∧ s(u, v) ∈ α.allEdges)
  have hne0 : s(u.succ, v.succ) ≠
      s((0 : Fin (α.numNonRoot + 2)), (0 : Fin (α.numNonRoot + 1)).succ) := by
    intro h
    have h0 : (0 : Fin (α.numNonRoot + 2)) ∈ s(u.succ, v.succ) := by rw [h]; simp
    simp only [Sym2.mem_iff] at h0
    exact h0.elim (fun h1 ↦ Fin.succ_ne_zero u h1.symm) (fun h2 ↦ Fin.succ_ne_zero v h2.symm)
  rw [extendRoot_allEdges, Multiset.mem_cons, or_iff_right hne0, ne_eq, Fin.succ_inj,
    show s(u.succ, v.succ) = Sym2.map Fin.succ s(u, v) from rfl,
    Multiset.mem_map_of_injective (Sym2.map.injective (Fin.succ_injective _))]

theorem extendRoot_isProper_iff (α : VectorDiagram) :
    α.extendRoot.IsProper ↔ α.IsProper := by
  have hinj : Function.Injective (Sym2.map (Fin.succ : Fin (α.numNonRoot + 1) → _)) :=
    Sym2.map.injective (Fin.succ_injective _)
  have h0_not_mem : s((0 : Fin (α.numNonRoot + 2)), (0 : Fin (α.numNonRoot + 1)).succ) ∉
      α.edges1.map (Sym2.map Fin.succ) := by
    intro h
    obtain ⟨e, _, he⟩ := Multiset.mem_map.mp h
    have h0 : (0 : Fin (α.numNonRoot + 2)) ∈ e.map Fin.succ := by rw [he]; simp
    obtain ⟨w, _, hw⟩ := Sym2.mem_map.mp h0
    exact Fin.succ_ne_zero w hw
  simp only [IsProper, extendRoot, Multiset.map_eq_zero, Multiset.nodup_cons, h0_not_mem,
    not_false_eq_true, true_and, multiset_nodup_map_iff hinj]
  constructor
  · rintro ⟨h2, hnd, hdiag⟩
    refine ⟨h2, hnd, fun e he hd ↦ ?_⟩
    exact hdiag (e.map Fin.succ) (Multiset.mem_cons_of_mem (Multiset.mem_map_of_mem _ he))
      ((sym2_isDiag_map_iff (Fin.succ_injective _)).mpr hd)
  · rintro ⟨h2, hnd, hdiag⟩
    refine ⟨h2, hnd, fun e he ↦ ?_⟩
    rcases Multiset.mem_cons.mp he with rfl | he'
    · simp only [Sym2.mk_isDiag_iff]
      exact (Fin.succ_ne_zero 0).symm
    · obtain ⟨e₀, he₀, rfl⟩ := Multiset.mem_map.mp he'
      intro hd
      exact hdiag e₀ he₀ ((sym2_isDiag_map_iff (Fin.succ_injective _)).mp hd)

theorem extendRoot_isConnected_iff (α : VectorDiagram) :
    α.extendRoot.IsConnected ↔ α.IsConnected := by
  constructor
  · intro hconn
    have hwalk : ∀ k (a b : Fin (α.numNonRoot + 2)) (ha : a ≠ 0) (hb : b ≠ 0)
        (p : α.extendRoot.underlyingGraph.Walk a b), p.length ≤ k →
        α.underlyingGraph.Reachable (a.pred ha) (b.pred hb) := by
      intro k
      induction k with
      | zero =>
        intro a b ha hb p hp
        cases p with
        | nil => exact SimpleGraph.Reachable.refl _
        | cons _ q => exact False.elim (Nat.not_succ_le_zero q.length hp)
      | succ k ih =>
        intro a b ha hb p hp
        cases p with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons _ w _ hadj q =>
          by_cases hw : w = 0
          · subst hw
            have ha1 : a = (0 : Fin (α.numNonRoot + 1)).succ :=
              (extendRoot_adj_zero_iff α a).mp hadj.symm
            cases q with
            | nil => exact False.elim (hb rfl)
            | @cons _ w' _ hadj' q' =>
              have hw' : w' = (0 : Fin (α.numNonRoot + 1)).succ :=
                (extendRoot_adj_zero_iff α w').mp hadj'
              have haw' : w' = a := hw'.trans ha1.symm
              subst haw'
              exact ih w' b ha hb q' (by
                have hlen : q'.length + 2 ≤ k + 1 := hp
                omega)
          · have hadj' : α.underlyingGraph.Adj (a.pred ha) (w.pred hw) := by
              rw [← extendRoot_adj_succ_iff, Fin.succ_pred, Fin.succ_pred]
              exact hadj
            exact hadj'.reachable.trans (ih w b hw hb q (by
              have hlen : q.length + 1 ≤ k + 1 := hp
              omega))
    refine SimpleGraph.Connected.mk fun u v ↦ ?_
    obtain ⟨p⟩ := hconn.preconnected u.succ v.succ
    simpa [Fin.pred_succ] using hwalk p.length u.succ v.succ
      (Fin.succ_ne_zero u) (Fin.succ_ne_zero v) p le_rfl
  · intro hconn
    let f : α.underlyingGraph →g α.extendRoot.underlyingGraph :=
      ⟨Fin.succ, fun {u v} h ↦ (extendRoot_adj_succ_iff α u v).mpr h⟩
    have hreach0 : ∀ v : Fin (α.numNonRoot + 2), α.extendRoot.underlyingGraph.Reachable 0 v := by
      intro v
      refine Fin.cases (SimpleGraph.Reachable.refl 0) (fun u ↦ ?_) v
      have h01 : α.extendRoot.underlyingGraph.Adj 0 (0 : Fin (α.numNonRoot + 1)).succ :=
        (extendRoot_adj_zero_iff α _).mpr rfl
      obtain ⟨p⟩ := hconn.preconnected 0 u
      exact h01.reachable.trans ⟨p.map f⟩
    exact SimpleGraph.Connected.mk fun u v ↦ (hreach0 u).symm.trans (hreach0 v)

theorem extendRoot_isTree_iff (α : VectorDiagram) :
    α.extendRoot.IsTree ↔ α.IsTree := by
  classical
  simp only [IsTree, extendRoot_isProper_iff, SimpleGraph.isTree_iff_connected_and_card,
    Nat.card_eq_fintype_card, Fintype.card_fin]
  have hedge_equiv : Option α.underlyingGraph.edgeSet ≃ α.extendRoot.underlyingGraph.edgeSet :=
    { toFun := fun o ↦
        match o with
        | none => ⟨s((0 : Fin (α.numNonRoot + 2)), (0 : Fin (α.numNonRoot + 1)).succ), by
            rw [SimpleGraph.mem_edgeSet]; exact (extendRoot_adj_zero_iff α _).mpr rfl⟩
        | some ⟨e, he⟩ => ⟨e.map Fin.succ, by
            induction e using Sym2.ind with
            | _ u v =>
              rw [Sym2.map_mk, SimpleGraph.mem_edgeSet, extendRoot_adj_succ_iff]
              exact he⟩
      invFun := fun ⟨e, he⟩ ↦
        if h0 : (0 : Fin (α.numNonRoot + 2)) ∈ e then none
        else some ⟨e.map (fun v ↦ if hv : v ≠ 0 then v.pred hv else 0), by
          induction e using Sym2.ind with
          | _ u v =>
            have hu : u ≠ 0 := fun h ↦ h0 (h ▸ Sym2.mem_mk_left u v)
            have hv : v ≠ 0 := fun h ↦ h0 (h ▸ Sym2.mem_mk_right u v)
            rw [Sym2.map_mk, SimpleGraph.mem_edgeSet]
            simp only [dite_eq_left hu, dite_eq_left hv]
            rw [← extendRoot_adj_succ_iff, Fin.succ_pred, Fin.succ_pred]
            exact he⟩
      left_inv := fun o ↦ by
        rcases o with _ | ⟨e, he⟩
        · simp
        · have h0 : (0 : Fin (α.numNonRoot + 2)) ∉ e.map Fin.succ := by
            intro h
            obtain ⟨w, _, hw⟩ := Sym2.mem_map.mp h
            exact Fin.succ_ne_zero w hw
          simp only [dite_eq_right h0, Option.some.injEq, Subtype.mk.injEq]
          induction e using Sym2.ind with
          | _ u v => simp [Fin.succ_ne_zero]
      right_inv := fun ⟨e, he⟩ ↦ by
        by_cases h0 : (0 : Fin (α.numNonRoot + 2)) ∈ e
        · simp only [dite_eq_left h0, Subtype.mk.injEq]
          induction e using Sym2.ind with
          | _ u v =>
            rw [SimpleGraph.mem_edgeSet] at he
            rcases Sym2.mem_iff.mp h0 with rfl | rfl
            · rw [(extendRoot_adj_zero_iff α v).mp he]
            · rw [Sym2.eq_swap, (extendRoot_adj_zero_iff α u).mp he.symm]
        · simp only [dite_eq_right h0]
          induction e using Sym2.ind with
          | _ u v =>
            have hu : u ≠ 0 := fun h ↦ h0 (h ▸ Sym2.mem_mk_left u v)
            have hv : v ≠ 0 := fun h ↦ h0 (h ▸ Sym2.mem_mk_right u v)
            ext
            simp [hu, hv] }
  have hcard : Fintype.card α.extendRoot.underlyingGraph.edgeSet =
      Fintype.card α.underlyingGraph.edgeSet + 1 := by
    rw [← Fintype.card_congr hedge_equiv, Fintype.card_option]
  have hconn := extendRoot_isConnected_iff α
  change (α.IsProper ∧ α.extendRoot.IsConnected ∧ _) ↔ (α.IsProper ∧ α.IsConnected ∧ _)
  rw [hconn, hcard]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ by omega

theorem extendRoot_isOneBranchTree_iff (α : VectorDiagram) :
    α.extendRoot.IsOneBranchTree ↔ α.IsTree := by
  simp only [IsOneBranchTree, extendRoot_isTree_iff, extendRoot_degree_zero, and_true]

/-- Extending the root induces a bijection on isomorphisms
(`Iso α β ≃ Iso α.extendRoot β.extendRoot`). -/
def extendRootIsoEquiv {α β : VectorDiagram} : Iso α β ≃ Iso α.extendRoot β.extendRoot where
  toFun f :=
    { toEquiv :=
        { toFun := Fin.cases 0 (fun u ↦ (f.toEquiv u).succ)
          invFun := Fin.cases 0 (fun v ↦ (f.toEquiv.symm v).succ)
          left_inv := fun x ↦ Fin.cases rfl (fun u ↦ by simp [Fin.cases_succ]) x
          right_inv := fun x ↦ Fin.cases rfl (fun v ↦ by simp [Fin.cases_succ]) x }
      map_root := rfl
      map_edges1 := by
        simp only [extendRoot, Multiset.map_cons, Multiset.map_map]
        congr 1
        · change s(0, (f.toEquiv 0).succ) = s(0, (0 : Fin (β.numNonRoot + 1)).succ)
          rw [f.map_root]
        · rw [← f.map_edges1, Multiset.map_map]
          refine Multiset.map_congr rfl fun e _ ↦ ?_
          induction e using Sym2.ind with | _ u v => simp [Fin.cases_succ]
      map_edges2 := by
        simp only [extendRoot, ← f.map_edges2, Multiset.map_map]
        refine Multiset.map_congr rfl fun e _ ↦ ?_
        induction e using Sym2.ind with | _ u v => simp [Fin.cases_succ] }
  invFun g :=
    have hsucc_ne : ∀ u : Fin (α.numNonRoot + 1), g.toEquiv u.succ ≠ 0 := fun u h ↦
      Fin.succ_ne_zero u (g.toEquiv.injective (h.trans g.map_root.symm))
    have hsymm_ne : ∀ v : Fin (β.numNonRoot + 1), g.toEquiv.symm v.succ ≠ 0 := fun v h ↦
      Fin.succ_ne_zero v (g.toEquiv.symm.injective (h.trans g.symm.map_root.symm))
    have hmap1 : g.toEquiv (0 : Fin (α.numNonRoot + 1)).succ =
        (0 : Fin (β.numNonRoot + 1)).succ := by
      have hadj : α.extendRoot.underlyingGraph.Adj 0 (0 : Fin (α.numNonRoot + 1)).succ :=
        (extendRoot_adj_zero_iff α _).mpr rfl
      have hadj' : β.extendRoot.underlyingGraph.Adj 0
          (g.toEquiv (0 : Fin (α.numNonRoot + 1)).succ) := by
        rw [← g.map_root]
        exact g.toSimpleGraphIso.map_adj_iff.mpr hadj
      exact (extendRoot_adj_zero_iff β _).mp hadj'
    have hcomm : ∀ u : Fin (α.numNonRoot + 1),
        ((g.toEquiv u.succ).pred (hsucc_ne u)).succ = g.toEquiv u.succ :=
      fun u ↦ Fin.succ_pred _ _
    { toEquiv :=
        { toFun := fun u ↦ (g.toEquiv u.succ).pred (hsucc_ne u)
          invFun := fun v ↦ (g.toEquiv.symm v.succ).pred (hsymm_ne v)
          left_inv := fun u ↦ by simp [Fin.succ_pred, Fin.pred_succ]
          right_inv := fun v ↦ by simp [Fin.succ_pred, Fin.pred_succ] }
      map_root := by
        simp only [Equiv.coe_fn_mk]
        exact Fin.succ_inj.mp (by rw [Fin.succ_pred, hmap1])
      map_edges1 := by
        have hcons := g.map_edges1
        simp only [extendRoot, Multiset.map_cons, Multiset.map_map] at hcons
        have h0eq : Sym2.map g.toEquiv
            s((0 : Fin (α.numNonRoot + 2)), (0 : Fin (α.numNonRoot + 1)).succ) =
            s((0 : Fin (β.numNonRoot + 2)), (0 : Fin (β.numNonRoot + 1)).succ) := by
          rw [Sym2.map_mk, g.map_root, hmap1]
        rw [h0eq] at hcons
        have hmap_eq := (Multiset.cons_inj_right _).mp hcons
        have hinj : Function.Injective (Sym2.map (Fin.succ : Fin (β.numNonRoot + 1) → _)) :=
          Sym2.map.injective (Fin.succ_injective _)
        apply Multiset.map_injective hinj
        rw [Multiset.map_map, ← hmap_eq]
        refine Multiset.map_congr rfl fun e _ ↦ ?_
        induction e using Sym2.ind with
        | _ u v =>
          simp only [Function.comp_apply, Sym2.map_mk, Equiv.coe_fn_mk, hcomm]
      map_edges2 := by
        have hmap_eq := g.map_edges2
        simp only [extendRoot, Multiset.map_map] at hmap_eq
        have hinj : Function.Injective (Sym2.map (Fin.succ : Fin (β.numNonRoot + 1) → _)) :=
          Sym2.map.injective (Fin.succ_injective _)
        apply Multiset.map_injective hinj
        rw [Multiset.map_map, ← hmap_eq]
        refine Multiset.map_congr rfl fun e _ ↦ ?_
        induction e using Sym2.ind with
        | _ u v =>
          simp only [Function.comp_apply, Sym2.map_mk, Equiv.coe_fn_mk, hcomm] }
  left_inv f := Iso.ext (Equiv.ext fun u ↦ by simp [Fin.cases_succ, Fin.pred_succ])
  right_inv g := Iso.ext (Equiv.ext fun x ↦
    Fin.cases (by simp [g.map_root]) (fun u ↦ by simp [Fin.cases_succ, Fin.succ_pred]) x)

theorem extendRoot_autCard (α : VectorDiagram) : α.extendRoot.autCard = α.autCard :=
  (Fintype.card_congr extendRootIsoEquiv).symm

/-- Contracting the root edge of a one-branch rooted tree (`def:plus-minus-operators`, $\sigma^-$):
deletes the root and its unique incident edge, re-rooting at the unique neighbor of the old root. -/
def contractRoot (σ : VectorDiagram) (h : σ.IsOneBranchTree) : VectorDiagram :=
  have hdeg1 : (σ.underlyingGraph.neighborFinset 0).card = 1 := h.2
  have hex : ∃ r₁, σ.underlyingGraph.neighborFinset 0 = {r₁} := Finset.card_eq_one.mp hdeg1
  let r₁ : Fin (σ.numNonRoot + 1) := Classical.choose hex
  have hr₁_spec : σ.underlyingGraph.neighborFinset 0 = {r₁} := Classical.choose_spec hex
  have hr₁_adj : σ.underlyingGraph.Adj 0 r₁ := by
    rw [← SimpleGraph.mem_neighborFinset, hr₁_spec]; exact Finset.mem_singleton_self r₁
  have hr₁_ne : r₁ ≠ 0 := hr₁_adj.ne.symm
  have hpos : 0 < σ.numNonRoot := by
    by_contra h0
    have h0' : σ.numNonRoot = 0 := by omega
    have : r₁ = 0 := by
      have := r₁.isLt; omega
    exact hr₁_ne this
  let k : ℕ := σ.numNonRoot - 1
  have hk : k + 1 = σ.numNonRoot := by omega
  let e₀ : Fin σ.numNonRoot ≃ { v : Fin (σ.numNonRoot + 1) // v ≠ 0 } :=
    { toFun := fun u ↦ ⟨u.succ, Fin.succ_ne_zero u⟩
      invFun := fun v ↦ v.1.pred v.2
      left_inv := fun u ↦ Fin.pred_succ u
      right_inv := fun v ↦ Subtype.ext (Fin.succ_pred v.1 v.2) }
  let i₁ : Fin σ.numNonRoot := e₀.symm ⟨r₁, hr₁_ne⟩
  let eVert : Fin (k + 1) ≃ { v : Fin (σ.numNonRoot + 1) // v ≠ 0 } :=
    (finCongr hk).trans ((Equiv.swap ⟨0, hpos⟩ i₁).trans e₀)
  let pullV : Fin (σ.numNonRoot + 1) → Fin (k + 1) :=
    fun v ↦ if hv : v ≠ 0 then eVert.symm ⟨v, hv⟩ else 0
  { numNonRoot := k
    edges1 := (σ.edges1.erase s(0, r₁)).map (Sym2.map pullV)
    edges2 := 0
    no_isolated_nonroot := by
      intro u hu
      have hne_r₁ : (eVert u).1 ≠ r₁ := by
        intro hEq
        have hcast0 : (finCongr hk) (0 : Fin (k + 1)) = ⟨0, hpos⟩ := Fin.ext rfl
        have h0eq : eVert 0 = ⟨r₁, hr₁_ne⟩ := by
          simp [eVert, i₁, hcast0]
        exact hu (eVert.injective (Subtype.ext hEq |>.trans h0eq.symm))
      obtain ⟨e, he, hmem⟩ := σ.no_isolated_nonroot (eVert u).1 (eVert u).2
      have he1 : e ∈ σ.edges1 := by
        simpa [allEdges, h.1.1.1] using he
      have he_ne : e ≠ s(0, r₁) := by
        intro hEq
        subst hEq
        rcases Sym2.mem_iff.mp hmem with h1 | h2
        · exact (eVert u).2 h1
        · exact hne_r₁ h2
      refine ⟨e.map pullV, Multiset.mem_add.mpr (Or.inl
        (Multiset.mem_map_of_mem _ ((Multiset.mem_erase_of_ne he_ne).mpr he1))), ?_⟩
      have hpu : pullV (eVert u).1 = u := by
        simp [pullV, (eVert u).2]
      rw [← hpu]
      exact sym2_mem_map_of_mem hmem }

/-- `(σ.contractRoot h).extendRoot ≅ σ` for any one-branch tree $\sigma \in \mathcal{S}$. -/
def extendRootContractRootIso (σ : VectorDiagram) (h : σ.IsOneBranchTree) :
    Iso (σ.contractRoot h).extendRoot σ := by
  have hdeg1 : (σ.underlyingGraph.neighborFinset 0).card = 1 := h.2
  have hex : ∃ r₁, σ.underlyingGraph.neighborFinset 0 = {r₁} := Finset.card_eq_one.mp hdeg1
  let r₁ : Fin (σ.numNonRoot + 1) := Classical.choose hex
  have hr₁_spec : σ.underlyingGraph.neighborFinset 0 = {r₁} := Classical.choose_spec hex
  have hr₁_adj : σ.underlyingGraph.Adj 0 r₁ := by
    rw [← SimpleGraph.mem_neighborFinset, hr₁_spec]; exact Finset.mem_singleton_self r₁
  have hr₁_ne : r₁ ≠ 0 := hr₁_adj.ne.symm
  have hpos : 0 < σ.numNonRoot := by
    by_contra h0
    have : r₁ = 0 := by have := r₁.isLt; omega
    exact hr₁_ne this
  let k : ℕ := σ.numNonRoot - 1
  have hk : k + 1 = σ.numNonRoot := by omega
  let e₀ : Fin σ.numNonRoot ≃ { v : Fin (σ.numNonRoot + 1) // v ≠ 0 } :=
    { toFun := fun u ↦ ⟨u.succ, Fin.succ_ne_zero u⟩
      invFun := fun v ↦ v.1.pred v.2
      left_inv := fun u ↦ Fin.pred_succ u
      right_inv := fun v ↦ Subtype.ext (Fin.succ_pred v.1 v.2) }
  let i₁ : Fin σ.numNonRoot := e₀.symm ⟨r₁, hr₁_ne⟩
  let eVert : Fin (k + 1) ≃ { v : Fin (σ.numNonRoot + 1) // v ≠ 0 } :=
    (finCongr hk).trans ((Equiv.swap ⟨0, hpos⟩ i₁).trans e₀)
  let pullV : Fin (σ.numNonRoot + 1) → Fin (k + 1) :=
    fun v ↦ if hv : v ≠ 0 then eVert.symm ⟨v, hv⟩ else 0
  have hcast0 : (finCongr hk) (0 : Fin (k + 1)) = ⟨0, hpos⟩ := Fin.ext rfl
  have heVert0 : (eVert 0).1 = r₁ := by simp [eVert, i₁, hcast0]
  have hmem_e0 : s(0, r₁) ∈ σ.edges1 := by
    have := hr₁_adj.2
    simpa [allEdges, h.1.1.1] using this
  have hno0 : ∀ e ∈ σ.edges1.erase s(0, r₁), (0 : Fin (σ.numNonRoot + 1)) ∉ e := by
    intro e he h0
    have hne : e ≠ s(0, r₁) := by
      intro hEq
      subst hEq
      have hnd := h.1.1.2.1
      exact (Multiset.nodup_iff_count_le_one.mp hnd s(0, r₁)).not_gt (by
        have hc := Multiset.count_pos.mpr he
        rw [Multiset.count_erase_self] at hc
        omega)
    have he1 : e ∈ σ.edges1 := Multiset.mem_of_mem_erase he
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := fun hEq ↦ h.1.1.2.2 s(a, b) he1 (by simp [hEq])
      rcases Sym2.mem_iff.mp h0 with rfl | rfl
      · have hadj : σ.underlyingGraph.Adj 0 b :=
          ⟨hab, by simpa [allEdges, h.1.1.1] using he1⟩
        have hb : b = r₁ := by
          have : b ∈ σ.underlyingGraph.neighborFinset 0 := by
            rw [SimpleGraph.mem_neighborFinset]; exact hadj
          rwa [hr₁_spec, Finset.mem_singleton] at this
        exact hne (by rw [hb])
      · have hadj : σ.underlyingGraph.Adj 0 a :=
          ⟨hab.symm, by simpa [allEdges, h.1.1.1, Sym2.eq_swap] using he1⟩
        have ha : a = r₁ := by
          have : a ∈ σ.underlyingGraph.neighborFinset 0 := by
            rw [SimpleGraph.mem_neighborFinset]; exact hadj
          rwa [hr₁_spec, Finset.mem_singleton] at this
        exact hne (by rw [ha, Sym2.eq_swap])
  let eIso : Fin (k + 2) ≃ Fin (σ.numNonRoot + 1) :=
    { toFun := Fin.cases 0 (fun u ↦ (eVert u).1)
      invFun := fun v ↦ if hv : v ≠ 0 then (eVert.symm ⟨v, hv⟩).succ else 0
      left_inv := fun x ↦
        Fin.cases (by simp) (fun u ↦ by
          dsimp only
          rw [Fin.cases_succ, dite_eq_left (eVert u).2]
          exact congrArg Fin.succ (eVert.symm_apply_apply u)) x
      right_inv := fun v ↦ by
        by_cases hv : v ≠ 0
        · dsimp only
          rw [dite_eq_left hv, Fin.cases_succ]
          exact congrArg Subtype.val (eVert.apply_symm_apply ⟨v, hv⟩)
        · push Not at hv; subst hv; simp }
  refine
    { toEquiv := eIso
      map_root := rfl
      map_edges1 := ?_
      map_edges2 := by simp [extendRoot, contractRoot, h.1.1.1] }
  change (s(0, (0 : Fin (k + 1)).succ) ::ₘ
      ((σ.edges1.erase s(0, r₁)).map (Sym2.map pullV)).map (Sym2.map Fin.succ)).map
      (Sym2.map (Fin.cases 0 (fun u ↦ (eVert u).1))) = σ.edges1
  rw [Multiset.map_cons, Multiset.map_map, Multiset.map_map]
  have h1 : Sym2.map (Fin.cases 0 (fun u ↦ (eVert u).1)) s(0, (0 : Fin (k + 1)).succ) =
      s(0, r₁) := by
    rw [Sym2.map_mk, Fin.cases_zero, Fin.cases_succ, heVert0]
  have h2 : (σ.edges1.erase s(0, r₁)).map
      ((Sym2.map (Fin.cases 0 (fun u ↦ (eVert u).1)) ∘ Sym2.map Fin.succ) ∘ Sym2.map pullV) =
      σ.edges1.erase s(0, r₁) := by
    conv_rhs => rw [← Multiset.map_id (σ.edges1.erase s(0, r₁))]
    refine Multiset.map_congr rfl fun e he ↦ ?_
    have h0 := hno0 e he
    induction e using Sym2.ind with
    | _ a b =>
      have ha : a ≠ 0 := fun hEq ↦ h0 (hEq ▸ Sym2.mem_mk_left a b)
      have hb : b ≠ 0 := fun hEq ↦ h0 (hEq ▸ Sym2.mem_mk_right a b)
      simp only [Function.comp_apply, Sym2.map_mk, pullV, dite_eq_left ha, dite_eq_left hb,
        Fin.cases_succ, id_eq]
      exact congrArg₂ (fun x y ↦ s(x, y)) (congrArg Subtype.val (eVert.apply_symm_apply ⟨a, ha⟩))
        (congrArg Subtype.val (eVert.apply_symm_apply ⟨b, hb⟩))
  rw [h1, h2, Multiset.cons_erase hmem_e0]

theorem contractRoot_isTree (σ : VectorDiagram) (h : σ.IsOneBranchTree) :
    (σ.contractRoot h).IsTree := by
  rw [← extendRoot_isTree_iff]
  have iso := extendRootContractRootIso σ h
  exact ⟨iso.isProper_iff.mpr h.1.1, simpleGraphIso_isTree iso.toSimpleGraphIso.symm h.1.2⟩

/-- `(α.extendRoot).contractRoot _ ≅ α` for any rooted tree $\alpha \in \mathcal{T}$. -/
def contractRootExtendRootIso (α : VectorDiagram) (h : α.IsTree) :
    Iso (α.extendRoot.contractRoot ((extendRoot_isOneBranchTree_iff α).mpr h)) α :=
  extendRootIsoEquiv.symm (extendRootContractRootIso α.extendRoot
    ((extendRoot_isOneBranchTree_iff α).mpr h))

/-- Grafting two vector diagrams at their roots (gluing `0` to `0`, keeping all non-root
vertices disjoint). -/
abbrev graft (α β : VectorDiagram) : VectorDiagram where
  numNonRoot := α.numNonRoot + β.numNonRoot
  edges1 :=
    α.edges1.map (Sym2.map (Fin.castLE (by omega))) +
    β.edges1.map (Sym2.map (Fin.cases 0 (fun v : Fin β.numNonRoot ↦
      ⟨α.numNonRoot + v.1 + 1, by omega⟩)))
  edges2 :=
    α.edges2.map (Sym2.map (Fin.castLE (by omega))) +
    β.edges2.map (Sym2.map (Fin.cases 0 (fun v : Fin β.numNonRoot ↦
      ⟨α.numNonRoot + v.1 + 1, by omega⟩)))
  no_isolated_nonroot := by
    intro v hv
    by_cases hlt : v.1 < α.numNonRoot + 1
    · let u : Fin (α.numNonRoot + 1) := ⟨v.1, hlt⟩
      have hu : u ≠ 0 := fun h ↦ hv (Fin.ext (by simpa [u] using congrArg Fin.val h))
      obtain ⟨e, he, hmem⟩ := α.no_isolated_nonroot u hu
      have hcast : Fin.castLE (by omega : α.numNonRoot + 1 ≤ α.numNonRoot + β.numNonRoot + 1) u =
          v := Fin.ext rfl
      refine ⟨e.map (Fin.castLE (by omega)), ?_, Sym2.mem_map.mpr ⟨u, hmem, hcast⟩⟩
      rcases Multiset.mem_add.mp he with h1 | h2
      · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr
          (Or.inl (Multiset.mem_map_of_mem _ h1))))
      · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr
          (Or.inl (Multiset.mem_map_of_mem _ h2))))
    · let w : Fin β.numNonRoot := ⟨v.1 - α.numNonRoot - 1, by omega⟩
      obtain ⟨e, he, hmem⟩ := β.no_isolated_nonroot w.succ (Fin.succ_ne_zero w)
      let fβ : Fin (β.numNonRoot + 1) → Fin (α.numNonRoot + β.numNonRoot + 1) :=
        Fin.cases 0 (fun x : Fin β.numNonRoot ↦ ⟨α.numNonRoot + x.1 + 1, by omega⟩)
      have hf : fβ w.succ = v := by
        simp only [fβ, Fin.cases_succ]
        ext; dsimp [w]; omega
      refine ⟨e.map fβ, ?_, Sym2.mem_map.mpr ⟨w.succ, hmem, hf⟩⟩
      rcases Multiset.mem_add.mp he with h1 | h2
      · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr
          (Or.inr (Multiset.mem_map_of_mem _ h1))))
      · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr
          (Or.inr (Multiset.mem_map_of_mem _ h2))))

theorem graft_evalRepeated (α β : VectorDiagram) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    (α.graft β).evalRepeated A i = α.evalRepeated A i * β.evalRepeated A i := by
  unfold evalRepeated
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  let fα : Fin (α.numNonRoot + 1) → Fin (α.numNonRoot + β.numNonRoot + 1) :=
    Fin.castLE (by omega)
  let fβ : Fin (β.numNonRoot + 1) → Fin (α.numNonRoot + β.numNonRoot + 1) :=
    Fin.cases 0 (fun x : Fin β.numNonRoot ↦ ⟨α.numNonRoot + x.1 + 1, by omega⟩)
  let split : (Fin (α.numNonRoot + β.numNonRoot + 1) → Fin n) →
      (Fin (α.numNonRoot + 1) → Fin n) × (Fin (β.numNonRoot + 1) → Fin n) :=
    fun φ ↦ (φ ∘ fα, φ ∘ fβ)
  let merge : (Fin (α.numNonRoot + 1) → Fin n) × (Fin (β.numNonRoot + 1) → Fin n) →
      (Fin (α.numNonRoot + β.numNonRoot + 1) → Fin n) :=
    fun p v ↦
      if h : v.1 < α.numNonRoot + 1 then p.1 ⟨v.1, h⟩
      else p.2 ⟨v.1 - α.numNonRoot, by omega⟩
  refine Finset.sum_nbij' split merge ?_ ?_ ?_ ?_ ?_
  · intro φ hφ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hφ
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, split,
      Function.comp_apply]
    exact ⟨by simpa [fα] using hφ, by simpa [fβ] using hφ⟩
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, merge]
    simpa using hp.1
  · intro φ _
    funext v
    dsimp only [merge, split, Function.comp_apply]
    split_ifs with h
    · rfl
    · congr 1
      have hsucc : (⟨v.1 - α.numNonRoot, by omega⟩ : Fin (β.numNonRoot + 1)) =
          (⟨v.1 - α.numNonRoot - 1, by omega⟩ : Fin β.numNonRoot).succ := by
        apply Fin.ext; simp; omega
      rw [hsucc]
      simp only [fβ, Fin.cases_succ]
      apply Fin.ext; dsimp only; omega
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    refine Prod.ext (funext fun u ↦ ?_) (funext fun u ↦ ?_)
    · simp only [split, merge, fα, Function.comp_apply, Fin.val_castLE, u.isLt, ↓reduceDIte,
        Fin.eta]
    · refine Fin.cases ?_ (fun x ↦ ?_) u
      · simp only [split, merge, fβ, Function.comp_apply, Fin.cases_zero, Fin.val_zero,
          Nat.zero_lt_succ, ↓reduceDIte]
        exact hp.1.trans hp.2.symm
      · dsimp only [split, merge, fβ, Function.comp_apply]
        rw [Fin.cases_succ]
        rw [dite_eq_right (by dsimp only; omega)]
        exact congrArg p.2 (Fin.ext (by simp; omega))
  · intro φ _
    simp only [graft, Multiset.map_add, Multiset.prod_add, Multiset.map_map, split]
    have hcomp : ∀ {k : ℕ} (f : Fin k → Fin (α.numNonRoot + β.numNonRoot + 1))
        (m : Multiset (Sym2 (Fin k))) (g : Sym2 (Fin n) → ℝ),
        (m.map ((fun e ↦ g (e.map φ)) ∘ Sym2.map f)).prod =
        (m.map (fun e ↦ g (e.map (φ ∘ f)))).prod := by
      intro k f m g
      congr 1
      refine Multiset.map_congr rfl fun e _ ↦ ?_
      induction e using Sym2.ind with | _ u v => simp
    rw [hcomp (g := sym2Entry A), hcomp (g := sym2Entry A),
      hcomp (g := fun s ↦ sym2Entry A s ^ 2 - (n : ℝ)⁻¹),
      hcomp (g := fun s ↦ sym2Entry A s ^ 2 - (n : ℝ)⁻¹)]
    dsimp only [fα, fβ]
    ring

end VectorDiagram

end Papers.arxiv_2404_07881
