module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christopher Hojny, "Detecting and Handling Reflection Symmetries in Mixed-Integer (Nonlinear)
Programming", arXiv:2405.08379, https://arxiv.org/abs/2405.08379. Original paper copyright (c)
2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2405_08379.Defs
public import Papers.arxiv_2405_08379.VarTypes

/-!
# Colored Graphs and Abstract Symmetry Detection Graphs

This module formalizes node- and edge-colored simple graphs, color-preserving graph isomorphisms
and automorphisms, abstract symmetry detection graphs (SDGs), induced reflection-symmetry
homomorphisms, variable-color compatibility, reflected variable-edge restrictions, and walk
anchoring predicates from Christopher Hojny, *"Detecting and Handling Reflection Symmetries in
Mixed-Integer (Nonlinear) Programming"*
(`preprint_reflection_symmetries.tex`, `arXiv:2405.08379v1`)
under standard Lean axioms.

## Main declarations

- **Node- and edge-colored graphs and automorphisms** (`Papers.arxiv_2405_08379`):
  - `ColoredGraph`, `ColoredGraphIso` (`refl`, `symm`, `trans`, `mapWalk`), `ColoredGraphAut`
    (`instGroupColoredGraphAut`, `ColoredGraphAut.toPermHom`), `ColoredGraph.subdivideEdges`,
    `ColoredGraph.subdivideEdgesAutMulEquiv`: simple graphs equipped with node and symmetric edge
    colorings, color-preserving isomorphisms, walk transport, the automorphism group
    `ColoredGraphAut G`, and the edge-subdivision reduction to uncolored-edge graphs.
- **Symmetry detection graphs and induced symmetry homomorphisms** (`Papers.arxiv_2405_08379`):
  - `IsSDGCore`, `IsConnectedSDG`: algebraic core and connected symmetry detection graph predicates
    for an MINLP `P` with distinguished signed-variable nodes `SignedIdx n → V`.
  - `IsSDGCore.existsUnique_signedPerm`, `IsSDGCore.inducedSignedPerm`,
    `IsSDGCore.inducedSignedPermHom`, `IsSDGCore.autToSymmetryHom`: unique signed permutation
    induced by each color-preserving automorphism and the resulting group homomorphism
    `ColoredGraphAut G →* P.reflectionSymmetryGroup`.
- **Variable-color compatibility, reflected variable edges, and anchors**
  (`Papers.arxiv_2405_08379`):
  - `IsVarColorCompatible`, `HasOnlyReflectedVarEdges`,
    `aut_comm_neg_of_hasOnlyReflectedVarEdges`, `isSDGCore_of_varColorCompatible`: variable-type
    coloring compatibility, restriction of edges between distinguished variable nodes to reflected
    pairs `{v_i, v_{-i}}`, and the general criterion assembling `IsSDGCore`.
  - `IsNonDistNode`, `IsAnchored`, `IsStronglyAnchored` (`IsStronglyAnchored.isAnchored`,
    `IsStronglyAnchored.connected`): non-distinguished walk anchoring and strong walk anchoring.

## Source correspondence

Corresponds to `preprint_reflection_symmetries.tex`
(`arXiv:2405.08379v1`):
- Section 3 (lines 650–654) and Section 5.3 (lines 2323–2326):
  `ColoredGraph.subdivideEdges`, `ColoredGraph.subdivideEdgesAutMulEquiv`.
- Section 4, Definition 4.1 (lines 1121–1143): `ColoredGraph`,
  `ColoredGraphIso`, `ColoredGraphAut`, `IsSDGCore`, `IsConnectedSDG`,
  `IsSDGCore.existsUnique_signedPerm`, `IsSDGCore.inducedSignedPerm`,
  `IsSDGCore.inducedSignedPermHom`, `IsSDGCore.autToSymmetryHom`.
- Section 4 (lines 1182–1198) and Section 5.1 (Principles (P1)–(P2), Remark 5.1,
  lines 1998–2065): `IsVarColorCompatible`, `HasOnlyReflectedVarEdges`,
  `aut_comm_neg_of_hasOnlyReflectedVarEdges`, `isSDGCore_of_varColorCompatible`, `IsNonDistNode`,
  `IsAnchored`, `IsStronglyAnchored`, `IsStronglyAnchored.isAnchored`,
  `IsStronglyAnchored.connected`.
-/

@[expose] public section

namespace Papers.arxiv_2405_08379

section ColoredGraphs

/-- An undirected simple graph on vertex type `V` equipped with node colors in `NC` and symmetric
edge colors in `EC` (modeled as a function on unordered pairs `Sym2 V`). -/
@[ext]
structure ColoredGraph (V : Type*) (NC : Type*) (EC : Type*) where
  /-- Underlying undirected simple graph on `V`. -/
  graph : SimpleGraph V
  /-- Node coloring map `V → NC`. -/
  nodeColor : V → NC
  /-- Symmetric edge coloring map `Sym2 V → EC`. -/
  edgeColor : Sym2 V → EC

/-- A color-preserving graph isomorphism between colored graphs `G₁` and `G₂`: a vertex equivalence
preserving adjacency in both directions, node colors everywhere, and edge colors on all edges of
`G₁`. -/
structure ColoredGraphIso {V₁ V₂ NC EC : Type*}
    (G₁ : ColoredGraph V₁ NC EC) (G₂ : ColoredGraph V₂ NC EC) where
  /-- Underlying vertex equivalence `V₁ ≃ V₂`. -/
  toEquiv : V₁ ≃ V₂
  /-- Preservation and reflection of graph adjacency. -/
  map_adj_iff : ∀ {u v : V₁}, G₂.graph.Adj (toEquiv u) (toEquiv v) ↔ G₁.graph.Adj u v
  /-- Preservation of node colors on all vertices. -/
  map_nodeColor : ∀ v : V₁, G₂.nodeColor (toEquiv v) = G₁.nodeColor v
  /-- Preservation of edge colors on adjacent vertices of `G₁`. -/
  map_edgeColor : ∀ {u v : V₁}, G₁.graph.Adj u v →
    G₂.edgeColor s(toEquiv u, toEquiv v) = G₁.edgeColor s(u, v)

namespace ColoredGraphIso

variable {V₁ V₂ V₃ NC EC : Type*}
variable {G₁ : ColoredGraph V₁ NC EC} {G₂ : ColoredGraph V₂ NC EC} {G₃ : ColoredGraph V₃ NC EC}

/-- Coercion of a color-preserving graph isomorphism to its underlying vertex map `V₁ → V₂`. -/
instance instCoeFun : CoeFun (ColoredGraphIso G₁ G₂) (fun _ ↦ V₁ → V₂) where
  coe φ := φ.toEquiv

/-- Two color-preserving graph isomorphisms are equal iff they agree pointwise on all vertices. -/
@[ext]
theorem ext {φ ψ : ColoredGraphIso G₁ G₂} (h : ∀ v : V₁, φ v = ψ v) : φ = ψ := by
  have heq : φ.toEquiv = ψ.toEquiv := Equiv.ext h
  cases φ
  cases ψ
  congr

/-- Every color-preserving graph isomorphism is injective on vertices. -/
theorem injective (φ : ColoredGraphIso G₁ G₂) : Function.Injective φ :=
  φ.toEquiv.injective

/-- Every color-preserving graph isomorphism is surjective on vertices. -/
theorem surjective (φ : ColoredGraphIso G₁ G₂) : Function.Surjective φ :=
  φ.toEquiv.surjective

/-- Every color-preserving graph isomorphism is bijective on vertices. -/
theorem bijective (φ : ColoredGraphIso G₁ G₂) : Function.Bijective φ :=
  φ.toEquiv.bijective

/-- Identity color-preserving graph isomorphism on `G`. -/
def refl (G : ColoredGraph V₁ NC EC) : ColoredGraphIso G G where
  toEquiv := Equiv.refl V₁
  map_adj_iff := Iff.rfl
  map_nodeColor _ := rfl
  map_edgeColor _ := rfl

lemma refl_def (G : ColoredGraph V₁ NC EC) :
    ColoredGraphIso.refl G = ⟨Equiv.refl V₁, Iff.rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl
@[simp, grind =] lemma refl_apply (G : ColoredGraph V₁ NC EC) (v : V₁) :
    ColoredGraphIso.refl G v = v := rfl
@[simp, grind =] lemma refl_toEquiv (G : ColoredGraph V₁ NC EC) :
    (ColoredGraphIso.refl G).toEquiv = Equiv.refl V₁ := rfl

/-- Inverse of a color-preserving graph isomorphism. -/
def symm (φ : ColoredGraphIso G₁ G₂) : ColoredGraphIso G₂ G₁ where
  toEquiv := φ.toEquiv.symm
  map_adj_iff {u v} := by
    rw [← φ.map_adj_iff, φ.toEquiv.apply_symm_apply, φ.toEquiv.apply_symm_apply]
  map_nodeColor v := by
    have h := φ.map_nodeColor (φ.toEquiv.symm v)
    rw [φ.toEquiv.apply_symm_apply] at h; exact h.symm
  map_edgeColor {u v} hadj := by
    have hadj₁ : G₁.graph.Adj (φ.toEquiv.symm u) (φ.toEquiv.symm v) := by
      rwa [← φ.map_adj_iff, φ.toEquiv.apply_symm_apply, φ.toEquiv.apply_symm_apply]
    have hedge := φ.map_edgeColor hadj₁
    rw [φ.toEquiv.apply_symm_apply, φ.toEquiv.apply_symm_apply] at hedge; exact hedge.symm

@[simp, grind =] lemma symm_toEquiv (φ : ColoredGraphIso G₁ G₂) :
    φ.symm.toEquiv = φ.toEquiv.symm := rfl
@[grind =] lemma symm_apply_apply (φ : ColoredGraphIso G₁ G₂) (v : V₁) :
    φ.symm (φ v) = v := φ.toEquiv.symm_apply_apply v
@[grind =] lemma apply_symm_apply (φ : ColoredGraphIso G₁ G₂) (v : V₂) :
    φ (φ.symm v) = v := φ.toEquiv.apply_symm_apply v
@[simp, grind =] lemma symm_symm (φ : ColoredGraphIso G₁ G₂) : φ.symm.symm = φ := rfl

/-- Composition of color-preserving graph isomorphisms (`(φ₁.trans φ₂) v = φ₂ (φ₁ v)`). -/
def trans (φ₁ : ColoredGraphIso G₁ G₂) (φ₂ : ColoredGraphIso G₂ G₃) :
    ColoredGraphIso G₁ G₃ where
  toEquiv := φ₁.toEquiv.trans φ₂.toEquiv
  map_adj_iff := φ₂.map_adj_iff.trans φ₁.map_adj_iff
  map_nodeColor v := (φ₂.map_nodeColor (φ₁ v)).trans (φ₁.map_nodeColor v)
  map_edgeColor hadj :=
    (φ₂.map_edgeColor (φ₁.map_adj_iff.mpr hadj)).trans (φ₁.map_edgeColor hadj)

@[simp, grind =] lemma trans_toEquiv (φ₁ : ColoredGraphIso G₁ G₂) (φ₂ : ColoredGraphIso G₂ G₃) :
    (φ₁.trans φ₂).toEquiv = φ₁.toEquiv.trans φ₂.toEquiv := rfl
@[simp, grind =] lemma trans_apply (φ₁ : ColoredGraphIso G₁ G₂) (φ₂ : ColoredGraphIso G₂ G₃)
    (v : V₁) : (φ₁.trans φ₂) v = φ₂ (φ₁ v) := rfl

/-- Transports a walk in `G₁.graph` along a color-preserving isomorphism `φ` to a walk in
`G₂.graph`. -/
def mapWalk (φ : ColoredGraphIso G₁ G₂) {u v : V₁} :
    G₁.graph.Walk u v → G₂.graph.Walk (φ u) (φ v)
  | .nil => .nil
  | .cons hadj w => .cons (φ.map_adj_iff.mpr hadj) (φ.mapWalk w)

@[simp, grind =] lemma mapWalk_nil (φ : ColoredGraphIso G₁ G₂) (u : V₁) :
    φ.mapWalk (.nil : G₁.graph.Walk u u) = .nil := rfl
@[simp, grind =] lemma mapWalk_cons (φ : ColoredGraphIso G₁ G₂) {u v x : V₁}
    (hadj : G₁.graph.Adj u v) (w : G₁.graph.Walk v x) :
    φ.mapWalk (.cons hadj w) = .cons (φ.map_adj_iff.mpr hadj) (φ.mapWalk w) := rfl

/-- The vertex support of a transported walk `φ.mapWalk w` is `w.support.map φ`. -/
@[simp, grind =] theorem support_mapWalk (φ : ColoredGraphIso G₁ G₂) {u v : V₁}
    (w : G₁.graph.Walk u v) : (φ.mapWalk w).support = w.support.map φ := by
  induction w with
  | nil => rfl
  | cons hadj w ih => simp only [mapWalk_cons, SimpleGraph.Walk.support_cons, List.map_cons, ih]

end ColoredGraphIso

/-- Type of color-preserving automorphisms of a colored graph `G`. -/
abbrev ColoredGraphAut {V NC EC : Type*} (G : ColoredGraph V NC EC) := ColoredGraphIso G G

/-- Group structure on `ColoredGraphAut G` under function composition
(`(φ₁ * φ₂) v = φ₁ (φ₂ v)`). -/
instance instGroupColoredGraphAut {V NC EC : Type*} (G : ColoredGraph V NC EC) :
    Group (ColoredGraphAut G) where
  one := ColoredGraphIso.refl G
  mul φ₁ φ₂ := φ₂.trans φ₁
  inv φ := φ.symm
  mul_assoc _ _ _ := ColoredGraphIso.ext fun _ ↦ rfl
  one_mul _ := ColoredGraphIso.ext fun _ ↦ rfl
  mul_one _ := ColoredGraphIso.ext fun _ ↦ rfl
  inv_mul_cancel φ := ColoredGraphIso.ext φ.symm_apply_apply

@[simp, grind =] lemma aut_one_apply {V NC EC : Type*} {G : ColoredGraph V NC EC} (v : V) :
    (1 : ColoredGraphAut G) v = v := rfl
@[simp, grind =] lemma aut_mul_apply {V NC EC : Type*} {G : ColoredGraph V NC EC}
    (φ₁ φ₂ : ColoredGraphAut G) (v : V) : (φ₁ * φ₂) v = φ₁ (φ₂ v) := rfl
@[simp, grind =] lemma aut_inv_apply {V NC EC : Type*} {G : ColoredGraph V NC EC}
    (φ : ColoredGraphAut G) (v : V) : φ⁻¹ v = φ.symm v := rfl

/-- Canonical group homomorphism forgetting colors and adjacency to `Equiv.Perm V`. -/
def ColoredGraphAut.toPermHom {V NC EC : Type*} (G : ColoredGraph V NC EC) :
    ColoredGraphAut G →* Equiv.Perm V where
  toFun φ := φ.toEquiv
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp, grind =] lemma ColoredGraphAut.toPermHom_apply {V NC EC : Type*}
    (G : ColoredGraph V NC EC) (φ : ColoredGraphAut G) (v : V) :
    ColoredGraphAut.toPermHom G φ v = φ v := rfl

end ColoredGraphs

section SDGDefinition

variable {n m : ℕ} {V NC EC : Type*}

/-- Algebraic core of a symmetry detection graph (SDG) for an MINLP `P` with distinguished
signed-variable nodes `distNode : SignedIdx n → V`: distinguished nodes are pairwise distinct, and
every color-preserving automorphism `φ` preserves the set of distinguished nodes, commutes with
sign negation `SignedIdx.neg`, and induces a reflection symmetry of `P`. -/
def IsSDGCore (P : MINLP n m) (G : ColoredGraph V NC EC) (distNode : SignedIdx n → V) : Prop :=
  Function.Injective distNode ∧
    (∀ (φ : ColoredGraphAut G) (p : SignedIdx n),
      ∃ q : SignedIdx n, φ (distNode p) = distNode q) ∧
    (∀ (φ : ColoredGraphAut G) (p q : SignedIdx n),
      φ (distNode p) = distNode q →
        φ (distNode (SignedIdx.neg p)) = distNode (SignedIdx.neg q)) ∧
    (∀ (φ : ColoredGraphAut G) (γ : SignedPerm n),
      (∀ p : SignedIdx n, φ (distNode p) = distNode (toSignedEquiv γ p)) →
      P.IsReflectionSymmetry γ)

lemma isSDGCore_def (P : MINLP n m) (G : ColoredGraph V NC EC) (distNode : SignedIdx n → V) :
    IsSDGCore P G distNode =
      (Function.Injective distNode ∧
        (∀ (φ : ColoredGraphAut G) (p : SignedIdx n),
          ∃ q : SignedIdx n, φ (distNode p) = distNode q) ∧
        (∀ (φ : ColoredGraphAut G) (p q : SignedIdx n),
          φ (distNode p) = distNode q →
            φ (distNode (SignedIdx.neg p)) = distNode (SignedIdx.neg q)) ∧
        (∀ (φ : ColoredGraphAut G) (γ : SignedPerm n),
          (∀ p : SignedIdx n, φ (distNode p) = distNode (toSignedEquiv γ p)) →
          P.IsReflectionSymmetry γ)) := rfl

@[simp, grind =] lemma isSDGCore_iff (P : MINLP n m) (G : ColoredGraph V NC EC)
    (distNode : SignedIdx n → V) :
    IsSDGCore P G distNode ↔
      Function.Injective distNode ∧
        (∀ (φ : ColoredGraphAut G) (p : SignedIdx n),
          ∃ q : SignedIdx n, φ (distNode p) = distNode q) ∧
        (∀ (φ : ColoredGraphAut G) (p q : SignedIdx n),
          φ (distNode p) = distNode q →
            φ (distNode (SignedIdx.neg p)) = distNode (SignedIdx.neg q)) ∧
        (∀ (φ : ColoredGraphAut G) (γ : SignedPerm n),
          (∀ p : SignedIdx n, φ (distNode p) = distNode (toSignedEquiv γ p)) →
          P.IsReflectionSymmetry γ) := Iff.rfl

/-- Connected symmetry detection graph predicate for `P`, combining `G.graph.Connected` with
`IsSDGCore P G distNode`. -/
def IsConnectedSDG (P : MINLP n m) (G : ColoredGraph V NC EC)
    (distNode : SignedIdx n → V) : Prop :=
  G.graph.Connected ∧ IsSDGCore P G distNode

lemma isConnectedSDG_def (P : MINLP n m) (G : ColoredGraph V NC EC)
    (distNode : SignedIdx n → V) :
    IsConnectedSDG P G distNode = (G.graph.Connected ∧ IsSDGCore P G distNode) := rfl
@[simp, grind =] lemma isConnectedSDG_iff (P : MINLP n m) (G : ColoredGraph V NC EC)
    (distNode : SignedIdx n → V) :
    IsConnectedSDG P G distNode ↔ G.graph.Connected ∧ IsSDGCore P G distNode := Iff.rfl

namespace IsConnectedSDG

/-- Extracts graph connectivity from `IsConnectedSDG`. -/
theorem connected {P : MINLP n m} {G : ColoredGraph V NC EC} {distNode : SignedIdx n → V}
    (h : IsConnectedSDG P G distNode) : G.graph.Connected := h.1

/-- Extracts the algebraic SDG properties `IsSDGCore` from `IsConnectedSDG`. -/
theorem isSDGCore {P : MINLP n m} {G : ColoredGraph V NC EC} {distNode : SignedIdx n → V}
    (h : IsConnectedSDG P G distNode) : IsSDGCore P G distNode := h.2

end IsConnectedSDG

namespace IsSDGCore

variable {P : MINLP n m} {G : ColoredGraph V NC EC} {distNode : SignedIdx n → V}

/-- Distinguished variable nodes of an SDG are pairwise distinct. -/
theorem distNode_injective (h : IsSDGCore P G distNode) : Function.Injective distNode := h.1

/-- Every color-preserving automorphism of `G` maps each distinguished node to a distinguished
node. -/
theorem aut_maps_distNode (h : IsSDGCore P G distNode) (φ : ColoredGraphAut G)
    (p : SignedIdx n) : ∃ q : SignedIdx n, φ (distNode p) = distNode q := h.2.1 φ p

/-- Every color-preserving automorphism of `G` commutes with `SignedIdx.neg` on distinguished
nodes. -/
theorem aut_comm_neg (h : IsSDGCore P G distNode) (φ : ColoredGraphAut G) {p q : SignedIdx n}
    (hpq : φ (distNode p) = distNode q) :
    φ (distNode (SignedIdx.neg p)) = distNode (SignedIdx.neg q) := h.2.2.1 φ p q hpq

/-- Any signed permutation representing the action of an automorphism `φ` on `distNode` is a
reflection symmetry of `P`. -/
theorem aut_induces_reflectionSymmetry (h : IsSDGCore P G distNode) (φ : ColoredGraphAut G)
    {γ : SignedPerm n} (hγ : ∀ p : SignedIdx n, φ (distNode p) = distNode (toSignedEquiv γ p)) :
    P.IsReflectionSymmetry γ := h.2.2.2 φ γ hγ

/-- Well-definedness of induced signed permutations: for every color-preserving automorphism `φ` of
an SDG `G`, there exists a unique `γ : SignedPerm n` whose action on `SignedIdx n` matches `φ` on
`distNode`. -/
theorem existsUnique_signedPerm (h : IsSDGCore P G distNode) (φ : ColoredGraphAut G) :
    ∃! γ : SignedPerm n, ∀ p : SignedIdx n, φ (distNode p) = distNode (toSignedEquiv γ p) := by
  let fwd : SignedIdx n → SignedIdx n := fun p ↦ (h.aut_maps_distNode φ p).choose
  have hfwd : ∀ p, φ (distNode p) = distNode (fwd p) :=
    fun p ↦ (h.aut_maps_distNode φ p).choose_spec
  let bwd : SignedIdx n → SignedIdx n := fun p ↦ (h.aut_maps_distNode φ⁻¹ p).choose
  have hbwd : ∀ p, φ⁻¹ (distNode p) = distNode (bwd p) :=
    fun p ↦ (h.aut_maps_distNode φ⁻¹ p).choose_spec
  have hleft : Function.LeftInverse bwd fwd := fun p ↦
    h.distNode_injective (by rw [← hbwd (fwd p), ← hfwd p]; exact φ.symm_apply_apply (distNode p))
  have hright : Function.RightInverse bwd fwd := fun p ↦
    h.distNode_injective (by rw [← hfwd (bwd p), ← hbwd p]; exact φ.apply_symm_apply (distNode p))
  let e : Equiv.Perm (Bool × Fin n) := ⟨fwd, bwd, hleft, hright⟩
  have he_neg : ∀ p : Bool × Fin n, e (!p.1, p.2) = (!(e p).1, (e p).2) := fun p ↦ by
    have h1 : φ (distNode (SignedIdx.neg p)) = distNode (SignedIdx.neg (e p)) :=
      h.aut_comm_neg φ (hfwd p)
    have h2 : φ (distNode (SignedIdx.neg p)) = distNode (e (SignedIdx.neg p)) :=
      hfwd (SignedIdx.neg p)
    have h3 : e (SignedIdx.neg p) = SignedIdx.neg (e p) :=
      h.distNode_injective (h2.symm.trans h1)
    rw [← signedIdx_neg_def p]; exact h3.trans (signedIdx_neg_def (e p))
  let γ : SignedPerm n := equivSignedBijection.symm ⟨e, he_neg⟩
  have hγ_coe : toSignedEquiv γ = e := by
    have happ := equivSignedBijection.apply_symm_apply ⟨e, he_neg⟩
    exact (equivSignedBijection_apply_toPerm γ).symm.trans (congrArg SignedBijection.toPerm happ)
  refine ⟨γ, fun p ↦ hγ_coe ▸ hfwd p, fun γ' hγ' ↦ ?_⟩
  apply equivSignedBijection.injective
  ext p : 2
  change toSignedEquiv γ' p = toSignedEquiv γ p
  exact h.distNode_injective ((hγ' p).symm.trans (hγ_coe ▸ hfwd p))

/-- The unique signed permutation `γ : SignedPerm n` induced by a color-preserving automorphism `φ`
of an SDG `G`. -/
noncomputable def inducedSignedPerm (h : IsSDGCore P G distNode)
    (φ : ColoredGraphAut G) : SignedPerm n := (h.existsUnique_signedPerm φ).choose

lemma map_distNode_inducedSignedPerm (h : IsSDGCore P G distNode)
    (φ : ColoredGraphAut G) (p : SignedIdx n) :
    φ (distNode p) = distNode (toSignedEquiv (h.inducedSignedPerm φ) p) :=
  (h.existsUnique_signedPerm φ).choose_spec.1 p

/-- Uniqueness characterization of `IsSDGCore.inducedSignedPerm`. -/
theorem eq_inducedSignedPerm_of_map_distNode (h : IsSDGCore P G distNode) (φ : ColoredGraphAut G)
    {γ : SignedPerm n} (hγ : ∀ p : SignedIdx n, φ (distNode p) = distNode (toSignedEquiv γ p)) :
    γ = h.inducedSignedPerm φ :=
  (h.existsUnique_signedPerm φ).choose_spec.2 γ hγ

@[simp, grind =] theorem inducedSignedPerm_one (h : IsSDGCore P G distNode) :
    h.inducedSignedPerm 1 = 1 :=
  (h.eq_inducedSignedPerm_of_map_distNode 1 fun p ↦ by simp).symm

@[simp, grind =] theorem inducedSignedPerm_mul (h : IsSDGCore P G distNode)
    (φ₁ φ₂ : ColoredGraphAut G) :
    h.inducedSignedPerm (φ₁ * φ₂) = h.inducedSignedPerm φ₁ * h.inducedSignedPerm φ₂ := by
  symm; apply h.eq_inducedSignedPerm_of_map_distNode; intro p
  rw [aut_mul_apply, h.map_distNode_inducedSignedPerm φ₂, h.map_distNode_inducedSignedPerm φ₁,
    toSignedEquiv_mul, Equiv.Perm.mul_apply]

@[simp, grind =] theorem inducedSignedPerm_inv (h : IsSDGCore P G distNode)
    (φ : ColoredGraphAut G) : h.inducedSignedPerm φ⁻¹ = (h.inducedSignedPerm φ)⁻¹ := by
  apply mul_left_cancel (a := h.inducedSignedPerm φ)
  rw [← h.inducedSignedPerm_mul, mul_inv_cancel, h.inducedSignedPerm_one, mul_inv_cancel]

/-- For every color-preserving automorphism `φ` of `G`, `h.inducedSignedPerm φ` is a reflection
symmetry of `P`. -/
theorem inducedSignedPerm_isReflectionSymmetry (h : IsSDGCore P G distNode)
    (φ : ColoredGraphAut G) : P.IsReflectionSymmetry (h.inducedSignedPerm φ) :=
  h.aut_induces_reflectionSymmetry φ (h.map_distNode_inducedSignedPerm φ)

/-- Group homomorphism from `ColoredGraphAut G` to `SignedPerm n` sending each automorphism to its
induced signed permutation on `distNode`. -/
noncomputable def inducedSignedPermHom (h : IsSDGCore P G distNode) :
    ColoredGraphAut G →* SignedPerm n where
  toFun := h.inducedSignedPerm
  map_one' := h.inducedSignedPerm_one
  map_mul' := h.inducedSignedPerm_mul

@[simp, grind =] lemma inducedSignedPermHom_apply (h : IsSDGCore P G distNode)
    (φ : ColoredGraphAut G) : h.inducedSignedPermHom φ = h.inducedSignedPerm φ := rfl

/-- Canonical group homomorphism from `ColoredGraphAut G` into the reflection symmetry subgroup
`P.reflectionSymmetryGroup` of `P`. -/
noncomputable def autToSymmetryHom (h : IsSDGCore P G distNode) :
    ColoredGraphAut G →* P.reflectionSymmetryGroup where
  toFun φ := ⟨h.inducedSignedPerm φ,
    (P.mem_reflectionSymmetryGroup_iff _).mpr (h.inducedSignedPerm_isReflectionSymmetry φ)⟩
  map_one' := Subtype.ext h.inducedSignedPerm_one
  map_mul' φ₁ φ₂ := Subtype.ext (h.inducedSignedPerm_mul φ₁ φ₂)

@[simp, grind =] lemma autToSymmetryHom_coe (h : IsSDGCore P G distNode)
    (φ : ColoredGraphAut G) :
    ((h.autToSymmetryHom φ : P.reflectionSymmetryGroup) : SignedPerm n) =
      h.inducedSignedPerm φ := rfl

end IsSDGCore

end SDGDefinition

section CompatibilityAndAnchors

variable {n m : ℕ} {V NC EC : Type*}

/-- Variable-color compatibility of a colored graph `G` with distinguished nodes `distNode` for `P`
with respect to a color encoding `varColor : VarType → NC`: `varColor` is injective, each
distinguished node `distNode p` receives color `varColor (P.varType p)`, and no non-distinguished
node receives a color in the range of `varColor`. -/
def IsVarColorCompatible (P : MINLP n m) (G : ColoredGraph V NC EC) (distNode : SignedIdx n → V)
    (varColor : VarType → NC) : Prop :=
  Function.Injective varColor ∧
    (∀ p : SignedIdx n, G.nodeColor (distNode p) = varColor (P.varType p)) ∧
    (∀ v : V, v ∉ Set.range distNode → ∀ vt : VarType, G.nodeColor v ≠ varColor vt)

lemma isVarColorCompatible_def (P : MINLP n m) (G : ColoredGraph V NC EC)
    (distNode : SignedIdx n → V) (varColor : VarType → NC) :
    IsVarColorCompatible P G distNode varColor =
      (Function.Injective varColor ∧
        (∀ p : SignedIdx n, G.nodeColor (distNode p) = varColor (P.varType p)) ∧
        (∀ v : V, v ∉ Set.range distNode → ∀ vt : VarType, G.nodeColor v ≠ varColor vt)) := rfl

@[simp, grind =] lemma isVarColorCompatible_iff (P : MINLP n m) (G : ColoredGraph V NC EC)
    (distNode : SignedIdx n → V) (varColor : VarType → NC) :
    IsVarColorCompatible P G distNode varColor ↔
      Function.Injective varColor ∧
        (∀ p : SignedIdx n, G.nodeColor (distNode p) = varColor (P.varType p)) ∧
        (∀ v : V, v ∉ Set.range distNode → ∀ vt : VarType, G.nodeColor v ≠ varColor vt) := Iff.rfl

namespace IsVarColorCompatible

variable {P : MINLP n m} {G : ColoredGraph V NC EC} {distNode : SignedIdx n → V}
  {varColor : VarType → NC}

/-- Injectivity of the variable-type color encoding `varColor`. -/
theorem varColor_injective (h : IsVarColorCompatible P G distNode varColor) :
    Function.Injective varColor := h.1

/-- Node color of a distinguished variable node `distNode p`. -/
theorem distNode_color (h : IsVarColorCompatible P G distNode varColor) (p : SignedIdx n) :
    G.nodeColor (distNode p) = varColor (P.varType p) := h.2.1 p

/-- Non-distinguished nodes never receive variable colors. -/
theorem nonDist_color (h : IsVarColorCompatible P G distNode varColor) {v : V}
    (hv : v ∉ Set.range distNode) (vt : VarType) : G.nodeColor v ≠ varColor vt :=
  h.2.2 v hv vt

/-- Under variable-color compatibility, every color-preserving automorphism maps distinguished
variable nodes to distinguished variable nodes. -/
theorem aut_maps_distNode (h : IsVarColorCompatible P G distNode varColor)
    (φ : ColoredGraphAut G) (p : SignedIdx n) :
    ∃ q : SignedIdx n, φ (distNode p) = distNode q := by
  by_contra hnot
  have hmem : φ (distNode p) ∉ Set.range distNode := fun ⟨q, hq⟩ ↦ hnot ⟨q, hq.symm⟩
  exact h.nonDist_color hmem (P.varType p)
    ((φ.map_nodeColor (distNode p)).trans (h.distNode_color p))

/-- Under variable-color compatibility, every color-preserving automorphism maps non-distinguished
nodes to non-distinguished nodes. -/
theorem aut_maps_nonDist (h : IsVarColorCompatible P G distNode varColor)
    (φ : ColoredGraphAut G) {v : V} (hv : v ∉ Set.range distNode) :
    φ v ∉ Set.range distNode := by
  rintro ⟨q, hq⟩
  obtain ⟨p, hp⟩ := h.aut_maps_distNode φ⁻¹ q
  have h1 := congrArg (fun x ↦ φ⁻¹ x) hq
  simp only [aut_inv_apply, ColoredGraphIso.symm_apply_apply] at h1
  exact hv ⟨p, (h1.symm.trans hp).symm⟩

/-- Under variable-color compatibility, if `φ` maps `distNode p` to `distNode q`, then `q` and `p`
have identical `MINLP.varType`. -/
theorem varType_eq_of_map_distNode (h : IsVarColorCompatible P G distNode varColor)
    (φ : ColoredGraphAut G) {p q : SignedIdx n} (hpq : φ (distNode p) = distNode q) :
    P.varType q = P.varType p :=
  h.varColor_injective (by rw [← h.distNode_color q, ← hpq, φ.map_nodeColor, h.distNode_color p])

end IsVarColorCompatible

/-- Condition that the only edges between distinguished variable nodes in `G` are the reflected
pairs `{distNode p, distNode (SignedIdx.neg p)}` colored by `reflEdgeColor`. -/
def HasOnlyReflectedVarEdges (G : ColoredGraph V NC EC) (distNode : SignedIdx n → V)
    (reflEdgeColor : EC) : Prop :=
  (∀ p q : SignedIdx n, G.graph.Adj (distNode p) (distNode q) ↔ q = SignedIdx.neg p) ∧
    (∀ i : Fin n, G.edgeColor s(distNode (false, i), distNode (true, i)) = reflEdgeColor)

lemma hasOnlyReflectedVarEdges_def (G : ColoredGraph V NC EC) (distNode : SignedIdx n → V)
    (reflEdgeColor : EC) :
    HasOnlyReflectedVarEdges G distNode reflEdgeColor =
      ((∀ p q : SignedIdx n, G.graph.Adj (distNode p) (distNode q) ↔ q = SignedIdx.neg p) ∧
        (∀ i : Fin n, G.edgeColor s(distNode (false, i), distNode (true, i)) = reflEdgeColor)) :=
  rfl

@[simp, grind =] lemma hasOnlyReflectedVarEdges_iff (G : ColoredGraph V NC EC)
    (distNode : SignedIdx n → V) (reflEdgeColor : EC) :
    HasOnlyReflectedVarEdges G distNode reflEdgeColor ↔
      (∀ p q : SignedIdx n, G.graph.Adj (distNode p) (distNode q) ↔ q = SignedIdx.neg p) ∧
        (∀ i : Fin n, G.edgeColor s(distNode (false, i), distNode (true, i)) = reflEdgeColor) :=
  Iff.rfl

namespace HasOnlyReflectedVarEdges

variable {G : ColoredGraph V NC EC} {distNode : SignedIdx n → V} {reflEdgeColor : EC}

/-- Two distinguished variable nodes are adjacent iff one is the sign negation of the other. -/
theorem adj_distNode_iff (h : HasOnlyReflectedVarEdges G distNode reflEdgeColor)
    (p q : SignedIdx n) :
    G.graph.Adj (distNode p) (distNode q) ↔ q = SignedIdx.neg p := h.1 p q

/-- Edge color of `{distNode (false, i), distNode (true, i)}` equals `reflEdgeColor`. -/
theorem edgeColor_distNode (h : HasOnlyReflectedVarEdges G distNode reflEdgeColor) (i : Fin n) :
    G.edgeColor s(distNode (false, i), distNode (true, i)) = reflEdgeColor := h.2 i

/-- Edge color of `{distNode p, distNode (SignedIdx.neg p)}` equals `reflEdgeColor` for every
`p : SignedIdx n`. -/
theorem edgeColor_distNode_neg (h : HasOnlyReflectedVarEdges G distNode reflEdgeColor)
    (p : SignedIdx n) :
    G.edgeColor s(distNode p, distNode (SignedIdx.neg p)) = reflEdgeColor := by
  rcases p with ⟨b, i⟩; cases b
  · rw [signedIdx_neg_def]; exact h.edgeColor_distNode i
  · rw [signedIdx_neg_def, Sym2.eq_swap]; exact h.edgeColor_distNode i

end HasOnlyReflectedVarEdges

/-- Variable-color compatibility together with `HasOnlyReflectedVarEdges` ensures that every
color-preserving automorphism commutes with `SignedIdx.neg` on distinguished nodes. -/
theorem aut_comm_neg_of_hasOnlyReflectedVarEdges {P : MINLP n m} {G : ColoredGraph V NC EC}
    {distNode : SignedIdx n → V} {varColor : VarType → NC} {reflEdgeColor : EC}
    (hVar : IsVarColorCompatible P G distNode varColor)
    (hRefl : HasOnlyReflectedVarEdges G distNode reflEdgeColor)
    (φ : ColoredGraphAut G) {p q : SignedIdx n} (hpq : φ (distNode p) = distNode q) :
    φ (distNode (SignedIdx.neg p)) = distNode (SignedIdx.neg q) := by
  obtain ⟨q', hq'⟩ := hVar.aut_maps_distNode φ (SignedIdx.neg p)
  have hadj_p : G.graph.Adj (distNode p) (distNode (SignedIdx.neg p)) :=
    (hRefl.adj_distNode_iff p (SignedIdx.neg p)).mpr rfl
  have hadj_q : G.graph.Adj (distNode q) (distNode q') :=
    hpq ▸ hq' ▸ φ.map_adj_iff.mpr hadj_p
  exact hq'.trans (congrArg distNode ((hRefl.adj_distNode_iff q q').mp hadj_q))

/-- General criterion assembling `IsSDGCore P G distNode` from `IsVarColorCompatible`,
`HasOnlyReflectedVarEdges`, `P.IntegralBoundsOnIntVars`, and invariance of joint constraint
satisfaction `∀ k, P.g k _ ≤ 0` under automorphisms. -/
theorem isSDGCore_of_varColorCompatible {P : MINLP n m} {G : ColoredGraph V NC EC}
    {distNode : SignedIdx n → V} {varColor : VarType → NC} {reflEdgeColor : EC}
    (hInj : Function.Injective distNode)
    (hVar : IsVarColorCompatible P G distNode varColor)
    (hRefl : HasOnlyReflectedVarEdges G distNode reflEdgeColor)
    (hInt : P.IntegralBoundsOnIntVars)
    (hConstr : ∀ (φ : ColoredGraphAut G) (γ : SignedPerm n),
      (∀ p : SignedIdx n, φ (distNode p) = distNode (toSignedEquiv γ p)) →
      ∀ x : Fin n → ℝ,
        (∀ k : Fin m, P.g k (reflAction P.center γ x) ≤ 0) ↔ (∀ k : Fin m, P.g k x ≤ 0)) :
    IsSDGCore P G distNode := by
  refine ⟨hInj, hVar.aut_maps_distNode,
    fun φ p q hpq ↦ aut_comm_neg_of_hasOnlyReflectedVarEdges hVar hRefl φ hpq,
    fun φ γ hγ ↦ ?_⟩
  have hvt : ∀ p : SignedIdx n, P.varType (toSignedEquiv γ p) = P.varType p :=
    fun p ↦ hVar.varType_eq_of_map_distNode φ (hγ p)
  rw [P.isReflectionSymmetry_iff, P.isGeneralSymmetry_iff]
  refine ⟨fun x ↦ ?_, P.obj_reflAction_of_varType_eq hvt⟩
  simp only [P.isFeasible_iff]
  exact and_congr (hConstr φ γ hγ x)
    (and_congr (P.bounds_reflAction_iff_of_varType_eq hvt x)
      (P.intVars_reflAction_iff_of_intBounds hInt hvt x))

/-- Predicate stating that vertex `v` is not a distinguished variable node. -/
def IsNonDistNode (distNode : SignedIdx n → V) (v : V) : Prop := v ∉ Set.range distNode

lemma isNonDistNode_def (distNode : SignedIdx n → V) (v : V) :
    IsNonDistNode distNode v = (v ∉ Set.range distNode) := rfl
@[simp, grind =] lemma isNonDistNode_iff (distNode : SignedIdx n → V) (v : V) :
    IsNonDistNode distNode v ↔ v ∉ Set.range distNode := Iff.rfl

/-- Anchoring predicate on non-distinguished nodes: `a` is non-distinguished and every
non-distinguished vertex `v` is connected to `a` by a walk in `G.graph` avoiding distinguished
variable nodes. -/
def IsAnchored (G : ColoredGraph V NC EC) (distNode : SignedIdx n → V) (a : V) : Prop :=
  a ∉ Set.range distNode ∧
    ∀ v : V, v ∉ Set.range distNode →
      ∃ w : G.graph.Walk a v, ∀ u ∈ w.support, u ∉ Set.range distNode

lemma isAnchored_def (G : ColoredGraph V NC EC) (distNode : SignedIdx n → V) (a : V) :
    IsAnchored G distNode a =
      (a ∉ Set.range distNode ∧
        ∀ v : V, v ∉ Set.range distNode →
          ∃ w : G.graph.Walk a v, ∀ u ∈ w.support, u ∉ Set.range distNode) := rfl
@[simp, grind =] lemma isAnchored_iff (G : ColoredGraph V NC EC) (distNode : SignedIdx n → V)
    (a : V) :
    IsAnchored G distNode a ↔
      a ∉ Set.range distNode ∧
        ∀ v : V, v ∉ Set.range distNode →
          ∃ w : G.graph.Walk a v, ∀ u ∈ w.support, u ∉ Set.range distNode := Iff.rfl

/-- Strong anchoring predicate: `a` is non-distinguished and every vertex `v ≠ a` (including
distinguished variable nodes) is connected to `a` by a walk in `G.graph` whose interior vertices
`w.support.tail.dropLast` are all non-distinguished. -/
def IsStronglyAnchored (G : ColoredGraph V NC EC) (distNode : SignedIdx n → V) (a : V) : Prop :=
  a ∉ Set.range distNode ∧
    ∀ v : V, v ≠ a →
      ∃ w : G.graph.Walk a v, ∀ u ∈ w.support.tail.dropLast, u ∉ Set.range distNode

lemma isStronglyAnchored_def (G : ColoredGraph V NC EC) (distNode : SignedIdx n → V) (a : V) :
    IsStronglyAnchored G distNode a =
      (a ∉ Set.range distNode ∧
        ∀ v : V, v ≠ a →
          ∃ w : G.graph.Walk a v, ∀ u ∈ w.support.tail.dropLast, u ∉ Set.range distNode) := rfl
@[simp, grind =] lemma isStronglyAnchored_iff (G : ColoredGraph V NC EC)
    (distNode : SignedIdx n → V) (a : V) :
    IsStronglyAnchored G distNode a ↔
      a ∉ Set.range distNode ∧
        ∀ v : V, v ≠ a →
          ∃ w : G.graph.Walk a v, ∀ u ∈ w.support.tail.dropLast, u ∉ Set.range distNode :=
  Iff.rfl

private lemma walk_support_avoid_of_interior_avoid {G : SimpleGraph V} {s : Set V}
    {x y : V} (w : G.Walk x y) (hx : x ∉ s) (hy : y ∉ s)
    (hint : ∀ u ∈ w.support.tail.dropLast, u ∉ s) :
    ∀ u ∈ w.support, u ∉ s := by
  induction w with
  | nil =>
    intro u hu
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hu
    exact hu ▸ hx
  | @cons a b c hadj w' ih =>
    cases w' with
    | nil =>
      intro u hu
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · exact hx
      · exact hy
    | cons hadj₂ w'' =>
      have hdrop : (b :: w''.support).dropLast = b :: w''.support.dropLast :=
        List.dropLast_cons_of_ne_nil w''.support_ne_nil
      have hb : b ∉ s := hint b (by
        simp only [SimpleGraph.Walk.support_cons, List.tail_cons, hdrop]; exact List.mem_cons_self)
      have hint' : ∀ u ∈ (SimpleGraph.Walk.cons hadj₂ w'').support.tail.dropLast, u ∉ s :=
        fun u hu ↦ hint u (by
          simp only [SimpleGraph.Walk.support_cons, List.tail_cons] at hu ⊢
          rw [hdrop]; exact List.mem_cons_of_mem b hu)
      intro u hu
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hu
      rcases hu with rfl | hu'
      · exact hx
      · exact ih hb hy hint' u hu'

namespace IsStronglyAnchored

variable {G : ColoredGraph V NC EC} {distNode : SignedIdx n → V} {a : V}

/-- Every strongly anchored colored graph is anchored on non-distinguished nodes. -/
theorem isAnchored (h : IsStronglyAnchored G distNode a) : IsAnchored G distNode a := by
  refine ⟨h.1, fun v hv ↦ ?_⟩
  by_cases hva : v = a
  · subst hva
    exact ⟨.nil, fun u hu ↦ by
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hu; exact hu ▸ h.1⟩
  · obtain ⟨w, hw⟩ := h.2 v hva
    exact ⟨w, walk_support_avoid_of_interior_avoid w h.1 hv hw⟩

/-- Every strongly anchored colored graph has a connected underlying simple graph. -/
theorem connected (h : IsStronglyAnchored G distNode a) : G.graph.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨a, fun v ↦ ?_⟩
  by_cases hva : v = a
  · rw [hva]
  · obtain ⟨w, _⟩ := h.2 v hva; exact ⟨w⟩

end IsStronglyAnchored

end CompatibilityAndAnchors

end Papers.arxiv_2405_08379

end

public section

namespace Papers.arxiv_2405_08379

section EdgeSubdivision

variable {V NC EC : Type*}

/-- Post-processed colored graph replacing every colored edge `e ∈ G.graph.edgeSet` by a
subdivision vertex `.inr e` carrying node color `.inr (G.edgeColor e.val)` and uncolored (`Unit`)
incidence edges `{.inl v, .inr e}` for `v ∈ e.val`. -/
@[expose] def ColoredGraph.subdivideEdges (G : ColoredGraph V NC EC) :
    ColoredGraph (V ⊕ G.graph.edgeSet) (NC ⊕ EC) Unit where
  graph :=
    { Adj := fun
        | .inl v, .inr e => v ∈ e.val
        | .inr e, .inl v => v ∈ e.val
        | _, _ => False
      symm := ⟨fun a b h ↦ by rcases a with _ | _ <;> rcases b with _ | _ <;> exact h⟩
      loopless := ⟨fun a h ↦ by rcases a with _ | _ <;> exact h⟩ }
  nodeColor := fun
    | .inl v => .inl (G.nodeColor v)
    | .inr e => .inr (G.edgeColor e.val)
  edgeColor := fun _ ↦ ()

private def subdivideEdgeMap {G₁ G₂ : ColoredGraph V NC EC} (φ : ColoredGraphIso G₁ G₂)
    (e : G₁.graph.edgeSet) : G₂.graph.edgeSet :=
  ⟨Sym2.map φ e.val, by
    rcases e with ⟨s, hs⟩; revert hs
    refine Sym2.ind (fun u w h ↦ ?_) s
    exact φ.map_adj_iff.mpr h⟩

private def subdivideMapAut {G : ColoredGraph V NC EC} (φ : ColoredGraphAut G) :
    ColoredGraphAut G.subdivideEdges where
  toEquiv := φ.toEquiv.sumCongr
    { toFun := subdivideEdgeMap φ
      invFun := subdivideEdgeMap φ.symm
      left_inv := fun e ↦ Subtype.ext <| by
        change Sym2.map φ.symm (Sym2.map φ e.val) = e.val
        refine Sym2.ind (fun u w ↦ ?_) e.val
        change s(φ.symm (φ u), φ.symm (φ w)) = s(u, w)
        rw [φ.symm_apply_apply, φ.symm_apply_apply]
      right_inv := fun e ↦ Subtype.ext <| by
        change Sym2.map φ (Sym2.map φ.symm e.val) = e.val
        refine Sym2.ind (fun u w ↦ ?_) e.val
        change s(φ (φ.symm u), φ (φ.symm w)) = s(u, w)
        rw [φ.apply_symm_apply, φ.apply_symm_apply] }
  map_adj_iff {a b} := by
    rcases a with v | ⟨s, hs⟩ <;> rcases b with w | ⟨s', hs'⟩
    · exact Iff.rfl
    · revert hs'; refine Sym2.ind (fun x y _ ↦ ?_) s'
      change φ v ∈ s(φ x, φ y) ↔ v ∈ s(x, y)
      simp [Sym2.mem_iff, φ.injective.eq_iff]
    · revert hs; refine Sym2.ind (fun x y _ ↦ ?_) s
      change φ w ∈ s(φ x, φ y) ↔ w ∈ s(x, y)
      simp [Sym2.mem_iff, φ.injective.eq_iff]
    · exact Iff.rfl
  map_nodeColor := fun
    | .inl v => congrArg Sum.inl (φ.map_nodeColor v)
    | .inr ⟨s, hs⟩ => by
      revert hs; refine Sym2.ind (fun u w h ↦ ?_) s
      exact congrArg Sum.inr (φ.map_edgeColor h)
  map_edgeColor _ := rfl

private lemma sym2_eq_pair_of_mem_ne {x y : V} (hxy : x ≠ y) {s : Sym2 V}
    (hx : x ∈ s) (hy : y ∈ s) : s = s(x, y) := by
  revert hx hy; refine Sym2.ind (fun a b hx hy ↦ ?_) s
  rw [Sym2.mem_iff] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact absurd rfl hxy
  · rfl
  · exact Sym2.eq_swap
  · exact absurd rfl hxy

private lemma subdivideAut_maps_left {G : ColoredGraph V NC EC}
    (ψ : ColoredGraphAut G.subdivideEdges) (v : V) :
    ∃ v' : V, ψ (.inl v) = .inl v' := by
  rcases h : ψ (.inl v) with v' | e
  · exact ⟨v', rfl⟩
  · have hc := ψ.map_nodeColor (.inl v); rw [h] at hc; cases hc

private lemma subdivideAut_maps_right {G : ColoredGraph V NC EC}
    (ψ : ColoredGraphAut G.subdivideEdges) (e : G.graph.edgeSet) :
    ∃ e' : G.graph.edgeSet, ψ (.inr e) = .inr e' := by
  rcases h : ψ (.inr e) with v' | e'
  · have hc := ψ.map_nodeColor (.inr e); rw [h] at hc; cases hc
  · exact ⟨e', rfl⟩

private noncomputable def unsubdivideFun {G : ColoredGraph V NC EC}
    (ψ : ColoredGraphAut G.subdivideEdges) (v : V) : V :=
  (subdivideAut_maps_left ψ v).choose

private lemma unsubdivideFun_spec {G : ColoredGraph V NC EC}
    (ψ : ColoredGraphAut G.subdivideEdges) (v : V) :
    ψ (.inl v) = .inl (unsubdivideFun ψ v) :=
  (subdivideAut_maps_left ψ v).choose_spec

private lemma unsubdivideFun_symm_apply {G : ColoredGraph V NC EC}
    (ψ : ColoredGraphAut G.subdivideEdges) (v : V) :
    unsubdivideFun ψ.symm (unsubdivideFun ψ v) = v :=
  Sum.inl.inj <| by
    rw [← unsubdivideFun_spec ψ.symm, ← unsubdivideFun_spec ψ, ψ.symm_apply_apply]

private lemma subdivideAut_edge_image {G : ColoredGraph V NC EC}
    (ψ : ColoredGraphAut G.subdivideEdges) {u w : V} (hadj : G.graph.Adj u w) :
    ∃ (hadj' : G.graph.Adj (unsubdivideFun ψ u) (unsubdivideFun ψ w)),
      ψ (.inr ⟨s(u, w), hadj⟩) = .inr ⟨s(unsubdivideFun ψ u, unsubdivideFun ψ w), hadj'⟩ ∧
      G.edgeColor s(unsubdivideFun ψ u, unsubdivideFun ψ w) = G.edgeColor s(u, w) := by
  let e : G.graph.edgeSet := ⟨s(u, w), hadj⟩
  obtain ⟨e', he'⟩ := subdivideAut_maps_right ψ e
  have hu : G.subdivideEdges.graph.Adj (.inl u) (.inr e) := Sym2.mem_iff.mpr (Or.inl rfl)
  have hw : G.subdivideEdges.graph.Adj (.inl w) (.inr e) := Sym2.mem_iff.mpr (Or.inr rfl)
  have hu' := ψ.map_adj_iff.mpr hu; rw [unsubdivideFun_spec, he'] at hu'
  have hw' := ψ.map_adj_iff.mpr hw; rw [unsubdivideFun_spec, he'] at hw'
  have hne : unsubdivideFun ψ u ≠ unsubdivideFun ψ w := fun h ↦
    G.graph.ne_of_adj hadj (by
      rw [← unsubdivideFun_symm_apply ψ u, h, unsubdivideFun_symm_apply ψ w])
  have hval : e'.val = s(unsubdivideFun ψ u, unsubdivideFun ψ w) :=
    sym2_eq_pair_of_mem_ne hne hu' hw'
  have hmem : s(unsubdivideFun ψ u, unsubdivideFun ψ w) ∈ G.graph.edgeSet := hval ▸ e'.prop
  have hadj' : G.graph.Adj (unsubdivideFun ψ u) (unsubdivideFun ψ w) := hmem
  have hcol := ψ.map_nodeColor (.inr e); rw [he'] at hcol
  exact ⟨hadj', he'.trans (congrArg Sum.inr (Subtype.ext hval)),
    hval ▸ Sum.inr.inj hcol⟩

private noncomputable def unsubdivideAut {G : ColoredGraph V NC EC}
    (ψ : ColoredGraphAut G.subdivideEdges) : ColoredGraphAut G where
  toEquiv :=
    { toFun := unsubdivideFun ψ
      invFun := unsubdivideFun ψ.symm
      left_inv := unsubdivideFun_symm_apply ψ
      right_inv := fun v ↦ unsubdivideFun_symm_apply ψ.symm v }
  map_adj_iff {u w} :=
    ⟨fun h ↦ by
      change G.graph.Adj (unsubdivideFun ψ u) (unsubdivideFun ψ w) at h
      obtain ⟨h', _, _⟩ := subdivideAut_edge_image ψ.symm h
      rwa [unsubdivideFun_symm_apply, unsubdivideFun_symm_apply] at h',
     fun h ↦ (subdivideAut_edge_image ψ h).choose⟩
  map_nodeColor v := by
    have hc := ψ.map_nodeColor (.inl v); rw [unsubdivideFun_spec] at hc
    exact Sum.inl.inj hc
  map_edgeColor hadj := (subdivideAut_edge_image ψ hadj).choose_spec.2

/-- Group isomorphism between color-preserving automorphisms of `G` and color-preserving
automorphisms of its uncolored-edge subdivision `G.subdivideEdges`. -/
noncomputable def ColoredGraph.subdivideEdgesAutMulEquiv (G : ColoredGraph V NC EC) :
    ColoredGraphAut G ≃* ColoredGraphAut G.subdivideEdges where
  toFun := subdivideMapAut
  invFun := unsubdivideAut
  left_inv φ := ColoredGraphIso.ext fun v ↦
    Sum.inl.inj (unsubdivideFun_spec (subdivideMapAut φ) v).symm
  right_inv ψ := ColoredGraphIso.ext fun
    | .inl v => (unsubdivideFun_spec ψ v).symm
    | .inr ⟨s, hs⟩ => by
      revert hs; refine Sym2.ind (fun u w h ↦ ?_) s
      exact (subdivideAut_edge_image ψ h).choose_spec.1.symm
  map_mul' φ₁ φ₂ := ColoredGraphIso.ext fun
    | .inl _ => rfl
    | .inr ⟨s, hs⟩ => by
      revert hs; refine Sym2.ind (fun _ _ _ ↦ rfl) s

@[simp] lemma ColoredGraph.subdivideEdgesAutMulEquiv_apply_inl (G : ColoredGraph V NC EC)
    (φ : ColoredGraphAut G) (v : V) :
    G.subdivideEdgesAutMulEquiv φ (.inl v) = .inl (φ v) := by rfl

end EdgeSubdivision

end Papers.arxiv_2405_08379

end
