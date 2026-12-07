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

public import Papers.arxiv_2404_07881.DiagramDefs

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm

/-!
# Scalar Fourier Diagrams, Unlabeled Quotients, and the Tree Bijection

Companion module to `DiagramDefs.lean`, containing:
- Concrete scalar diagram operations, evaluations, isomorphisms, and automorphisms
  (`def:scalar-diagrams`, `app-scalars.tex`).
- Unlabeled isomorphism-class quotients `FourierDiagram` ($\mathcal{A}$),
  `ScalarFourierDiagram` ($\mathcal{A}_{\mathrm{scalar}}$), `RootedTree` ($\mathcal{T}$),
  `OneBranchTree` ($\mathcal{S}$), `UnlabeledTree` ($\mathcal{T}_{\mathrm{scalar}}$),
  `RootedForest` ($\mathcal{F}$), and `UnlabeledForest` ($\mathcal{F}_{\mathrm{scalar}}$).
- Lemma `lem:bijection` (`extendRootEquiv` and `extendRootEquiv_autCard`): the $+$ and $-$
  operators are inverse bijections between $\mathcal{T}$ and $\mathcal{S}$ preserving
  $|\mathrm{Aut}(\tau)|$.
-/

public section

noncomputable section

open Finset Set
open scoped BigOperators

namespace Papers.arxiv_2404_07881

/-! ### Section 1: Concrete Scalar Fourier Diagrams -/

namespace ScalarDiagram

/-- Combined multiset of all edges $E_1(\alpha) + E_2(\alpha)$. -/
@[expose] def allEdges (α : ScalarDiagram) : Multiset (Sym2 (Fin α.numVerts)) :=
  α.edges1 + α.edges2

theorem allEdges_eq (α : ScalarDiagram) : α.allEdges = α.edges1 + α.edges2 := rfl

/-- Total edge weight $|E(\alpha)| = |E_1(\alpha)| + 2|E_2(\alpha)|$. -/
@[expose] def edgeWeight (α : ScalarDiagram) : ℕ :=
  α.edges1.card + 2 * α.edges2.card

theorem edgeWeight_eq (α : ScalarDiagram) :
    α.edgeWeight = α.edges1.card + 2 * α.edges2.card := rfl

/-- The empty scalar diagram (0 vertices, 0 edges), evaluating to $1$. -/
abbrev empty : ScalarDiagram where
  numVerts := 0
  edges1 := 0
  edges2 := 0
  no_isolated := fun v ↦ Fin.elim0 v

theorem empty_numVerts : empty.numVerts = 0 := rfl

theorem empty_edges1 : empty.edges1 = 0 := rfl

theorem empty_edges2 : empty.edges2 = 0 := rfl

/-- A scalar diagram is *proper* if it has no 2-labeled edges, no multiedges, and no self-loops. -/
@[expose] def IsProper (α : ScalarDiagram) : Prop :=
  α.edges2 = 0 ∧ α.edges1.Nodup ∧ ∀ e ∈ α.edges1, ¬ e.IsDiag

/-- The subset $I(\alpha)$ of vertices all of whose incident edges have multiplicity $\ge 2$ or
are self-loops (`app-scalars.tex:48-55`). -/
@[expose] def isolatedSet (α : ScalarDiagram) : Finset (Fin α.numVerts) :=
  Finset.univ.filter fun v ↦
    ∀ e ∈ α.allEdges, v ∈ e → e.IsDiag ∨ 2 ≤ α.allEdges.count e

theorem isolatedSet_eq (α : ScalarDiagram) :
    α.isolatedSet = Finset.univ.filter fun v ↦
      ∀ e ∈ α.allEdges, v ∈ e → e.IsDiag ∨ 2 ≤ α.allEdges.count e := rfl

/-- The underlying simple graph of a scalar diagram. -/
@[expose] def underlyingGraph (α : ScalarDiagram) : SimpleGraph (Fin α.numVerts) where
  Adj u v := u ≠ v ∧ s(u, v) ∈ α.allEdges
  symm := ⟨fun _ _ ⟨hne, hmem⟩ ↦ ⟨hne.symm, by rwa [Sym2.eq_swap]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

theorem underlyingGraph_adj_eq (α : ScalarDiagram) (u v : Fin α.numVerts) :
    α.underlyingGraph.Adj u v = (u ≠ v ∧ s(u, v) ∈ α.allEdges) := rfl

instance (α : ScalarDiagram) : DecidableRel α.underlyingGraph.Adj := by
  intro u v
  change Decidable (u ≠ v ∧ s(u, v) ∈ α.allEdges)
  infer_instance

/-- Connectedness of a scalar diagram. -/
@[expose] def IsConnected (α : ScalarDiagram) : Prop := α.underlyingGraph.Connected

/-- A scalar diagram is an unlabeled tree ($\mathcal{T}_{\mathrm{scalar}}$) if it is proper and
its underlying simple graph is a tree. -/
@[expose] def IsTree (α : ScalarDiagram) : Prop := α.IsProper ∧ α.underlyingGraph.IsTree

/-- A scalar diagram is an unlabeled forest ($\mathcal{F}_{\mathrm{scalar}}$) if it is proper and
acyclic. -/
@[expose] def IsForest (α : ScalarDiagram) : Prop := α.IsProper ∧ α.underlyingGraph.IsAcyclic

/-- Scalar diagram evaluation $Z_\alpha(A) = \sum_{\varphi : V(\alpha) \hookrightarrow [n]}
\prod_{e \in E_1} A_{\varphi(e)} \prod_{e \in E_2} (A_{\varphi(e)}^2 - n^{-1})$
(`def:scalar-diagrams`, `results-statement.tex:125-136`). -/
@[expose] def evalScalar (α : ScalarDiagram) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ φ : Fin α.numVerts ↪ Fin n,
    (α.edges1.map (fun e ↦ sym2Entry A (e.map φ))).prod *
    (α.edges2.map (fun e ↦ sym2Entry A (e.map φ) ^ 2 - (n : ℝ)⁻¹)).prod

theorem evalScalar_eq (α : ScalarDiagram) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) :
    α.evalScalar A =
      ∑ φ : Fin α.numVerts ↪ Fin n,
        (α.edges1.map (fun e ↦ sym2Entry A (e.map φ))).prod *
        (α.edges2.map (fun e ↦ sym2Entry A (e.map φ) ^ 2 - (n : ℝ)⁻¹)).prod := rfl

@[simp]
theorem evalScalar_empty {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    empty.evalScalar A = 1 := by
  simp only [evalScalar, empty, Multiset.map_zero, Multiset.prod_zero, mul_one,
    Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin,
    Nat.descFactorial_zero, Nat.cast_one]

/-- $S_n$-invariance of scalar diagram evaluation: $Z_\alpha(\pi(A)) = Z_\alpha(A)$. -/
theorem evalScalar_perm (α : ScalarDiagram) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (π : Equiv.Perm (Fin n)) :
    α.evalScalar (A.submatrix π π) = α.evalScalar A := by
  unfold evalScalar
  refine Finset.sum_nbij'
    (fun φ ↦ φ.trans π.toEmbedding)
    (fun ψ ↦ ψ.trans π.symm.toEmbedding)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
    (fun φ _ ↦ by ext x; simp) (fun ψ _ ↦ by ext x; simp) (fun φ _ ↦ ?_)
  congr 1
  · congr 1
    refine Multiset.map_congr rfl fun e _ ↦ ?_
    rw [sym2Entry_submatrix, Sym2.map_map]; rfl
  · congr 1
    refine Multiset.map_congr rfl fun e _ ↦ ?_
    rw [sym2Entry_submatrix, Sym2.map_map]; rfl

/-- An isomorphism between two concrete scalar diagrams. -/
@[ext]
structure Iso (α β : ScalarDiagram) where
  /-- Bijection on vertex sets. -/
  toEquiv : Fin α.numVerts ≃ Fin β.numVerts
  /-- Maps unlabeled edges to unlabeled edges. -/
  map_edges1 : α.edges1.map (Sym2.map toEquiv) = β.edges1
  /-- Maps 2-labeled edges to 2-labeled edges. -/
  map_edges2 : α.edges2.map (Sym2.map toEquiv) = β.edges2

namespace Iso

/-- Identity isomorphism. -/
def refl (α : ScalarDiagram) : Iso α α where
  toEquiv := Equiv.refl _
  map_edges1 := by simp [Sym2.map_id]
  map_edges2 := by simp [Sym2.map_id]

/-- Inverse isomorphism. -/
def symm {α β : ScalarDiagram} (f : Iso α β) : Iso β α where
  toEquiv := f.toEquiv.symm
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
def trans {α β γ : ScalarDiagram} (f : Iso α β) (g : Iso β γ) : Iso α γ where
  toEquiv := f.toEquiv.trans g.toEquiv
  map_edges1 := by
    rw [← g.map_edges1, ← f.map_edges1, Multiset.map_map]
    refine Multiset.map_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with | _ u v => simp
  map_edges2 := by
    rw [← g.map_edges2, ← f.map_edges2, Multiset.map_map]
    refine Multiset.map_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with | _ u v => simp

theorem map_allEdges {α β : ScalarDiagram} (f : Iso α β) :
    α.allEdges.map (Sym2.map f.toEquiv) = β.allEdges := by
  simp [allEdges, f.map_edges1, f.map_edges2]

theorem numVerts_eq {α β : ScalarDiagram} (f : Iso α β) : α.numVerts = β.numVerts := by
  have h := Fintype.card_congr f.toEquiv
  simpa only [Fintype.card_fin] using h

theorem edgeWeight_eq {α β : ScalarDiagram} (f : Iso α β) : α.edgeWeight = β.edgeWeight := by
  simp only [edgeWeight, ← f.map_edges1, ← f.map_edges2, Multiset.card_map]

theorem isProper_iff {α β : ScalarDiagram} (f : Iso α β) : α.IsProper ↔ β.IsProper := by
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
def toSimpleGraphIso {α β : ScalarDiagram} (f : Iso α β) :
    α.underlyingGraph ≃g β.underlyingGraph where
  toEquiv := f.toEquiv
  map_rel_iff' := by
    intro u v
    change (f.toEquiv u ≠ f.toEquiv v ∧ s(f.toEquiv u, f.toEquiv v) ∈ β.allEdges) ↔
      (u ≠ v ∧ s(u, v) ∈ α.allEdges)
    rw [ne_eq, f.toEquiv.injective.eq_iff, ← f.map_allEdges,
      show s(f.toEquiv u, f.toEquiv v) = Sym2.map f.toEquiv s(u, v) from rfl,
      Multiset.mem_map_of_injective (Sym2.map.injective f.toEquiv.injective)]

theorem card_isolatedSet_eq {α β : ScalarDiagram} (f : Iso α β) :
    α.isolatedSet.card = β.isolatedSet.card := by
  have hinj : Function.Injective (Sym2.map f.toEquiv) := Sym2.map.injective f.toEquiv.injective
  refine Finset.card_nbij' (fun v ↦ f.toEquiv v) (fun w ↦ f.toEquiv.symm w)
    (fun v hv ↦ ?_) (fun w hw ↦ ?_) (fun v _ ↦ f.toEquiv.symm_apply_apply v)
    (fun w _ ↦ f.toEquiv.apply_symm_apply w)
  · simp only [isolatedSet, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    intro e he hmem
    rw [← f.map_allEdges] at he ⊢
    obtain ⟨e₀, he₀, rfl⟩ := Multiset.mem_map.mp he
    have hv0 : v ∈ e₀ := by
      induction e₀ using Sym2.ind with
      | _ a b =>
        simp only [Sym2.map_mk, Sym2.mem_iff] at hmem ⊢
        exact hmem.imp (fun h ↦ f.toEquiv.injective h) (fun h ↦ f.toEquiv.injective h)
    rcases hv e₀ he₀ hv0 with hd | hc
    · exact Or.inl ((sym2_isDiag_map_iff f.toEquiv.injective).mpr hd)
    · right; rwa [Multiset.count_map_eq_count' _ _ hinj]
  · simp only [isolatedSet, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    intro e he hmem
    have he' : e.map f.toEquiv ∈ β.allEdges := by
      rw [← f.map_allEdges]; exact Multiset.mem_map_of_mem _ he
    have hw' : w ∈ e.map f.toEquiv := by
      rw [← f.toEquiv.apply_symm_apply w]
      exact sym2_mem_map_of_mem hmem
    rcases hw (e.map f.toEquiv) he' hw' with hd | hc
    · exact Or.inl ((sym2_isDiag_map_iff f.toEquiv.injective).mp hd)
    · right
      rw [← f.map_allEdges, Multiset.count_map_eq_count' _ _ hinj] at hc
      exact hc

theorem evalScalar_eq {α β : ScalarDiagram} (f : Iso α β) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) :
    α.evalScalar A = β.evalScalar A := by
  unfold evalScalar
  refine Finset.sum_nbij'
    (fun φ ↦ f.toEquiv.symm.toEmbedding.trans φ)
    (fun ψ ↦ f.toEquiv.toEmbedding.trans ψ)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
    (fun φ _ ↦ by ext x; simp) (fun ψ _ ↦ by ext x; simp) (fun φ _ ↦ ?_)
  rw [← f.map_edges1, ← f.map_edges2, Multiset.map_map, Multiset.map_map]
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

/-- Automorphism type $\mathrm{Aut}(\alpha)$ of a scalar diagram. -/
abbrev Aut (α : ScalarDiagram) : Type := Iso α α

instance (α : ScalarDiagram) : DecidableEq (Aut α) :=
  fun f g ↦ decidable_of_iff (f.toEquiv = g.toEquiv)
    ⟨fun h ↦ Iso.ext h, fun h ↦ congrArg Iso.toEquiv h⟩

instance (α : ScalarDiagram) : Fintype (Aut α) :=
  Fintype.ofInjective (fun f : Aut α ↦ (f.toEquiv : Fin α.numVerts → Fin α.numVerts))
    fun _ _ h ↦ Iso.ext (Equiv.ext (congrFun h))

/-- Number of automorphisms $|\mathrm{Aut}(\alpha)|$. -/
@[expose] def autCard (α : ScalarDiagram) : ℕ := Fintype.card (Aut α)

theorem autCard_eq (α : ScalarDiagram) : α.autCard = Fintype.card (Aut α) := rfl

theorem autCard_pos (α : ScalarDiagram) : 0 < α.autCard :=
  Fintype.card_pos_iff.mpr ⟨Iso.refl α⟩

theorem Iso.autCard_eq {α β : ScalarDiagram} (f : Iso α β) : α.autCard = β.autCard := by
  refine Fintype.card_congr
    { toFun := fun g ↦ (f.symm.trans g).trans f
      invFun := fun h ↦ (f.trans h).trans f.symm
      left_inv := fun g ↦ Iso.ext (Equiv.ext fun x ↦ by simp [Iso.trans, Iso.symm])
      right_inv := fun h ↦ Iso.ext (Equiv.ext fun x ↦ by simp [Iso.trans, Iso.symm]) }

/-- Isomorphism setoid on concrete scalar diagrams. -/
@[expose] def isoSetoid : Setoid ScalarDiagram where
  r α β := Nonempty (Iso α β)
  iseqv :=
    ⟨fun α ↦ ⟨Iso.refl α⟩,
     fun ⟨f⟩ ↦ ⟨f.symm⟩,
     fun ⟨f⟩ ⟨g⟩ ↦ ⟨f.trans g⟩⟩

end ScalarDiagram

/-! ### Section 2: Unlabeled Diagram Quotients and Tree Bijection (`lem:bijection`) -/

/-- The set $\mathcal{A}$ of isomorphism classes of vector Fourier diagrams. -/
abbrev FourierDiagram : Type := Quotient VectorDiagram.isoSetoid

instance : DecidableEq FourierDiagram := Classical.decEq _

/-- The set $\mathcal{A}_{\mathrm{scalar}}$ of isomorphism classes of scalar Fourier diagrams. -/
abbrev ScalarFourierDiagram : Type := Quotient ScalarDiagram.isoSetoid

instance : DecidableEq ScalarFourierDiagram := Classical.decEq _

namespace FourierDiagram

/-- Quotient projection from a concrete vector diagram. -/
@[expose] def mk (α : VectorDiagram) : FourierDiagram := Quotient.mk VectorDiagram.isoSetoid α

theorem mk_eq (α : VectorDiagram) : mk α = Quotient.mk VectorDiagram.isoSetoid α := rfl

/-- Singleton Fourier diagram $\rootpic$. -/
@[expose] def singleton : FourierDiagram := mk VectorDiagram.singleton

/-- Number of non-root vertices. -/
@[expose] def numNonRoot : FourierDiagram → ℕ :=
  Quotient.lift VectorDiagram.numNonRoot fun _ _ ⟨f⟩ ↦ f.numNonRoot_eq

/-- Number of vertices $|V(\alpha)|$. -/
@[expose] def numVerts (α : FourierDiagram) : ℕ := α.numNonRoot + 1

/-- Total edge weight $|E(\alpha)| = |E_1(\alpha)| + 2|E_2(\alpha)|$. -/
@[expose] def edgeWeight : FourierDiagram → ℕ :=
  Quotient.lift VectorDiagram.edgeWeight fun _ _ ⟨f⟩ ↦ f.edgeWeight_eq

/-- Number of isolated non-root vertices $|I(\alpha)|$. -/
@[expose] def isolatedCard : FourierDiagram → ℕ :=
  Quotient.lift (fun α ↦ α.isolatedSet.card) fun _ _ ⟨f⟩ ↦ f.card_isolatedSet_eq

/-- Number of root-fixing automorphisms $|\mathrm{Aut}(\alpha)|$. -/
@[expose] def autCard : FourierDiagram → ℕ :=
  Quotient.lift VectorDiagram.autCard fun _ _ ⟨f⟩ ↦ f.autCard_eq

theorem autCard_pos (α : FourierDiagram) : 0 < α.autCard :=
  Quotient.inductionOn α VectorDiagram.autCard_pos

/-- Properness predicate lifted to $\mathcal{A}$. -/
@[expose] def IsProper : FourierDiagram → Prop :=
  Quotient.lift VectorDiagram.IsProper fun _ _ ⟨f⟩ ↦ propext f.isProper_iff

/-- Connectedness predicate lifted to $\mathcal{A}$. -/
@[expose] def IsConnected : FourierDiagram → Prop :=
  Quotient.lift VectorDiagram.IsConnected fun _ _ ⟨f⟩ ↦
    propext ⟨fun h ↦ simpleGraphIso_connected f.toSimpleGraphIso h,
      fun h ↦ simpleGraphIso_connected f.toSimpleGraphIso.symm h⟩

/-- Rooted-tree predicate lifted to $\mathcal{A}$. -/
@[expose] def IsTree : FourierDiagram → Prop :=
  Quotient.lift VectorDiagram.IsTree fun _ _ ⟨f⟩ ↦
    propext ⟨fun ⟨hp, ht⟩ ↦ ⟨f.isProper_iff.mp hp, simpleGraphIso_isTree f.toSimpleGraphIso ht⟩,
      fun ⟨hp, ht⟩ ↦ ⟨f.isProper_iff.mpr hp, simpleGraphIso_isTree f.toSimpleGraphIso.symm ht⟩⟩

/-- One-branch rooted-tree predicate lifted to $\mathcal{A}$. -/
@[expose] def IsOneBranchTree : FourierDiagram → Prop :=
  Quotient.lift VectorDiagram.IsOneBranchTree fun α β ⟨f⟩ ↦ propext (by
    have hdeg : α.underlyingGraph.degree 0 = β.underlyingGraph.degree 0 := by
      rw [← f.map_root]
      exact (f.toSimpleGraphIso.degree_eq 0).symm
    have htree : α.IsTree ↔ β.IsTree :=
      ⟨fun ⟨hp, ht⟩ ↦ ⟨f.isProper_iff.mp hp, simpleGraphIso_isTree f.toSimpleGraphIso ht⟩,
        fun ⟨hp, ht⟩ ↦ ⟨f.isProper_iff.mpr hp, simpleGraphIso_isTree f.toSimpleGraphIso.symm ht⟩⟩
    simp only [VectorDiagram.isOneBranchTree_eq, htree, hdeg])

instance (α : FourierDiagram) : Decidable α.IsOneBranchTree := Classical.dec _

/-- Rooted-forest predicate lifted to $\mathcal{A}$. -/
@[expose] def IsForest : FourierDiagram → Prop :=
  Quotient.lift VectorDiagram.IsForest fun _ _ ⟨f⟩ ↦
    propext ⟨fun ⟨hp, ha⟩ ↦ ⟨f.isProper_iff.mp hp,
        fun _ c hc ↦ ha (c.map f.toSimpleGraphIso.symm.toHom)
          (hc.map f.toSimpleGraphIso.symm.injective)⟩,
      fun ⟨hp, ha⟩ ↦ ⟨f.isProper_iff.mpr hp,
        fun _ c hc ↦ ha (c.map f.toSimpleGraphIso.toHom)
          (hc.map f.toSimpleGraphIso.injective)⟩⟩

/-- Diagram evaluation $Z_{\alpha, i}(A)$ lifted to $\mathcal{A}$. -/
@[expose] def evalVector (α : FourierDiagram) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℝ :=
  Quotient.liftOn α (fun a ↦ a.evalVector A i) fun _ _ ⟨f⟩ ↦ f.evalVector_eq A i

/-- Repeated-label diagram evaluation $\widetilde{Z}_{\alpha, i}(A)$ lifted to $\mathcal{A}$. -/
@[expose] def evalRepeated (α : FourierDiagram) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℝ :=
  Quotient.liftOn α (fun a ↦ a.evalRepeated A i) fun _ _ ⟨f⟩ ↦ f.evalRepeated_eq A i

/-- The $+$ operator ($\alpha \mapsto \alpha^+$) lifted to $\mathcal{A}$. -/
@[expose] def extendRoot : FourierDiagram → FourierDiagram :=
  Quotient.map VectorDiagram.extendRoot fun _ _ ⟨f⟩ ↦ ⟨VectorDiagram.extendRootIsoEquiv f⟩

theorem extendRoot_autCard (α : FourierDiagram) : α.extendRoot.autCard = α.autCard :=
  Quotient.inductionOn α VectorDiagram.extendRoot_autCard

theorem extendRoot_isOneBranchTree_iff (α : FourierDiagram) :
    α.extendRoot.IsOneBranchTree ↔ α.IsTree :=
  Quotient.inductionOn α VectorDiagram.extendRoot_isOneBranchTree_iff

end FourierDiagram

namespace ScalarFourierDiagram

/-- Quotient projection from a concrete scalar diagram. -/
@[expose] def mk (α : ScalarDiagram) : ScalarFourierDiagram :=
  Quotient.mk ScalarDiagram.isoSetoid α

/-- Empty scalar diagram. -/
@[expose] def empty : ScalarFourierDiagram := mk ScalarDiagram.empty

/-- Number of vertices $|V(\alpha)|$. -/
@[expose] def numVerts : ScalarFourierDiagram → ℕ :=
  Quotient.lift ScalarDiagram.numVerts fun _ _ ⟨f⟩ ↦ f.numVerts_eq

/-- Total edge weight $|E(\alpha)|$. -/
@[expose] def edgeWeight : ScalarFourierDiagram → ℕ :=
  Quotient.lift ScalarDiagram.edgeWeight fun _ _ ⟨f⟩ ↦ f.edgeWeight_eq

/-- Number of isolated vertices $|I(\alpha)|$. -/
@[expose] def isolatedCard : ScalarFourierDiagram → ℕ :=
  Quotient.lift (fun α ↦ α.isolatedSet.card) fun _ _ ⟨f⟩ ↦ f.card_isolatedSet_eq

/-- Number of automorphisms $|\mathrm{Aut}(\alpha)|$. -/
@[expose] def autCard : ScalarFourierDiagram → ℕ :=
  Quotient.lift ScalarDiagram.autCard fun _ _ ⟨f⟩ ↦ f.autCard_eq

theorem autCard_pos (α : ScalarFourierDiagram) : 0 < α.autCard :=
  Quotient.inductionOn α ScalarDiagram.autCard_pos

/-- Properness predicate lifted to $\mathcal{A}_{\mathrm{scalar}}$. -/
@[expose] def IsProper : ScalarFourierDiagram → Prop :=
  Quotient.lift ScalarDiagram.IsProper fun _ _ ⟨f⟩ ↦ propext f.isProper_iff

/-- Connectedness predicate lifted to $\mathcal{A}_{\mathrm{scalar}}$. -/
@[expose] def IsConnected : ScalarFourierDiagram → Prop :=
  Quotient.lift ScalarDiagram.IsConnected fun _ _ ⟨f⟩ ↦
    propext ⟨fun h ↦ simpleGraphIso_connected f.toSimpleGraphIso h,
      fun h ↦ simpleGraphIso_connected f.toSimpleGraphIso.symm h⟩

/-- Tree predicate lifted to $\mathcal{A}_{\mathrm{scalar}}$. -/
@[expose] def IsTree : ScalarFourierDiagram → Prop :=
  Quotient.lift ScalarDiagram.IsTree fun _ _ ⟨f⟩ ↦
    propext ⟨fun ⟨hp, ht⟩ ↦ ⟨f.isProper_iff.mp hp, simpleGraphIso_isTree f.toSimpleGraphIso ht⟩,
      fun ⟨hp, ht⟩ ↦ ⟨f.isProper_iff.mpr hp, simpleGraphIso_isTree f.toSimpleGraphIso.symm ht⟩⟩

/-- Forest predicate lifted to $\mathcal{A}_{\mathrm{scalar}}$. -/
@[expose] def IsForest : ScalarFourierDiagram → Prop :=
  Quotient.lift ScalarDiagram.IsForest fun _ _ ⟨f⟩ ↦
    propext ⟨fun ⟨hp, ha⟩ ↦ ⟨f.isProper_iff.mp hp,
        fun _ c hc ↦ ha (c.map f.toSimpleGraphIso.symm.toHom)
          (hc.map f.toSimpleGraphIso.symm.injective)⟩,
      fun ⟨hp, ha⟩ ↦ ⟨f.isProper_iff.mpr hp,
        fun _ c hc ↦ ha (c.map f.toSimpleGraphIso.toHom)
          (hc.map f.toSimpleGraphIso.injective)⟩⟩

/-- Scalar diagram evaluation $Z_\alpha(A)$ lifted to $\mathcal{A}_{\mathrm{scalar}}$. -/
@[expose] def evalScalar (α : ScalarFourierDiagram) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Quotient.liftOn α (fun a ↦ a.evalScalar A) fun _ _ ⟨f⟩ ↦ f.evalScalar_eq A

end ScalarFourierDiagram

/-- The set $\mathcal{T}$ of unlabeled rooted trees (`def:diagram-notations`). -/
abbrev RootedTree : Type := { α : FourierDiagram // α.IsTree }

/-- The set $\mathcal{S}$ of unlabeled rooted trees whose root has degree 1
(`def:diagram-notations`). -/
abbrev OneBranchTree : Type := { α : FourierDiagram // α.IsOneBranchTree }

/-- The set $\mathcal{T}_{\mathrm{scalar}}$ of unlabeled trees (`def:diagram-notations`). -/
abbrev UnlabeledTree : Type := { α : ScalarFourierDiagram // α.IsTree }

/-- The set $\mathcal{F}$ of unlabeled rooted forests (`def:diagram-notations`). -/
abbrev RootedForest : Type := { α : FourierDiagram // α.IsForest }

/-- The set $\mathcal{F}_{\mathrm{scalar}}$ of unlabeled forests (`def:diagram-notations`). -/
abbrev UnlabeledForest : Type := { α : ScalarFourierDiagram // α.IsForest }

/-- **Bijection between $\mathcal{T}$ and $\mathcal{S}$** (`asymptotic-operations-new.tex`,
Lemma `lem:bijection`): the $+$ and $-$ operators are inverse bijections between rooted trees
$\mathcal{T}$ and one-branch rooted trees $\mathcal{S}$. -/
def extendRootEquiv : RootedTree ≃ OneBranchTree where
  toFun τ := ⟨τ.1.extendRoot, (FourierDiagram.extendRoot_isOneBranchTree_iff τ.1).mpr τ.2⟩
  invFun σ :=
    Quotient.hrecOn σ.1
      (fun a (ha : a.IsOneBranchTree) ↦
        (⟨FourierDiagram.mk (a.contractRoot ha), VectorDiagram.contractRoot_isTree a ha⟩ :
          RootedTree))
      (fun a b ⟨f⟩ ↦ by
        refine Function.hfunext (propext (by
          have hdeg : a.underlyingGraph.degree 0 = b.underlyingGraph.degree 0 := by
            rw [← f.map_root]; exact (f.toSimpleGraphIso.degree_eq 0).symm
          have htree : a.IsTree ↔ b.IsTree :=
            ⟨fun ⟨hp, ht⟩ ↦ ⟨f.isProper_iff.mp hp, simpleGraphIso_isTree f.toSimpleGraphIso ht⟩,
              fun ⟨hp, ht⟩ ↦ ⟨f.isProper_iff.mpr hp,
                simpleGraphIso_isTree f.toSimpleGraphIso.symm ht⟩⟩
          simp only [VectorDiagram.isOneBranchTree_eq, htree, hdeg])) fun ha hb _ ↦ ?_
        apply heq_of_eq
        refine Subtype.ext (Quotient.sound ⟨VectorDiagram.extendRootIsoEquiv.symm ?_⟩)
        exact ((VectorDiagram.extendRootContractRootIso a ha).trans f).trans
          (VectorDiagram.extendRootContractRootIso b hb).symm)
      σ.2
  left_inv τ := by
    rcases τ with ⟨α, hα⟩
    induction α using Quotient.ind with
    | _ a =>
      refine Subtype.ext (Quotient.sound ⟨VectorDiagram.contractRootExtendRootIso a hα⟩)
  right_inv σ := by
    rcases σ with ⟨α, hα⟩
    induction α using Quotient.ind with
    | _ a =>
      refine Subtype.ext (Quotient.sound ⟨VectorDiagram.extendRootContractRootIso a hα⟩)

/-- **Lemma `lem:bijection` (automorphism preservation)**: for every $\tau \in \mathcal{T}$,
$|\mathrm{Aut}(\tau^+)| = |\mathrm{Aut}(\tau)|$. -/
theorem extendRootEquiv_autCard (τ : RootedTree) :
    (extendRootEquiv τ).1.autCard = τ.1.autCard :=
  FourierDiagram.extendRoot_autCard τ.1

/-- Underlying diagram of `extendRootEquiv τ` is `τ.1.extendRoot`. -/
theorem extendRootEquiv_val (τ : RootedTree) :
    (extendRootEquiv τ).1 = τ.1.extendRoot := by rfl

end Papers.arxiv_2404_07881
