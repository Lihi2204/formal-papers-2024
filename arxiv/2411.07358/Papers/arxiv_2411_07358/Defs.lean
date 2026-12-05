module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan-Vanja Boroja, Damjana Kokol Bukovšek,
   Nik Stopar, "When does an infinite ring have a finite compressed commuting graph?",
   arXiv:2411.07358v1, https://arxiv.org/abs/2411.07358v1, DOI:
   https://doi.org/10.1142/s0219498826501483. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Unitization
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.NonUnitalSubring.Basic
public import Mathlib.SetTheory.Cardinal.Basic

import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Compressed Commuting Graphs and Ring Unitization

This module develops the foundational graph-theoretic and ring-theoretic constructions used to
study compressed commuting graphs of rings under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `LoopGraph`, `LoopGraph.completeLoopless`, `LoopGraph.completeLooped`, `LoopGraph.join`,
  `LoopGraph.sigma`, `LoopGraph.replicate`, `LoopGraphHom`, `LoopGraphIso`: undirected graphs
  allowing loops, graph operations, homomorphisms, embeddings, and isomorphisms.
* `CompressedCommutingVertex`, `compressedCommutingVertexEquivRange`, `compressedCommutingGraph`,
  `compressedCommutingGraphMap`, `compressedCommutingGraphMap_isEmbedding`: the nonunital
  compressed commuting graph $\Lambda(R)$, its functoriality, and embedding preservation.
* `UnitalCompressedCommutingVertex`, `unitalCompressedCommutingVertexEquivRange`,
  `unitalCompressedCommutingGraph`, `unitalCompressedCommutingGraphMap`,
  `unitalCompressedCommutingGraphMap_isEmbedding`: the unital compressed commuting graph
  $\Lambda^1(R)$, its functoriality, and embedding preservation.
* `nonUnitalRingChar`, `unitizeRing`, `unitizeInr`, `compressedCommutingGraphIsoUnitize`: the
  characteristic of a general ring, minimal unitization $R^1 = \mathbb{Z}_m \times R$, and the
  canonical graph isomorphism $\Lambda(R) \simeq \Lambda^1(R^1)$.

## Source correspondence

* `part2_arXiv.tex`, Section 2 (`\label{sec:prelim}`):
  - `\label{def:CCG}`: `compressedCommutingGraph`, `compressedCommutingGraphMap`,
    `compressedCommutingGraphMap_isEmbedding`.
  - `\label{def:UCCG}`: `unitalCompressedCommutingGraph`, `unitalCompressedCommutingGraphMap`,
    `unitalCompressedCommutingGraphMap_isEmbedding`.
  - `\label{prop:iso}`: `compressedCommutingGraphIsoUnitize`.
  - Graph operations ($K_n$, $K^\circ_n$, $G \vee H$, $tG$): `LoopGraph.completeLoopless`,
    `LoopGraph.completeLooped`, `LoopGraph.join`, `LoopGraph.replicate`, `LoopGraph.sigma`.
-/

@[expose] public section

namespace Papers.arxiv_2411_07358

universe u v w

open scoped Cardinal

/-! ### Undirected Graphs Allowing Loops -/

/-- An undirected graph on a vertex type `V` in which loops at vertices are permitted. -/
@[ext]
structure LoopGraph (V : Type u) where
  /-- The symmetric adjacency relation on vertices. -/
  Adj : V → V → Prop
  /-- Symmetry of the adjacency relation. -/
  symm : ∀ {a b : V}, Adj a b → Adj b a

namespace LoopGraph

/-- Symmetry of adjacency in a `LoopGraph` in dot-notation form. -/
@[symm]
theorem adj_symm {V : Type u} {G : LoopGraph V} {u v : V} (h : G.Adj u v) : G.Adj v u :=
  G.symm h

/-- Adjacency in a `LoopGraph` is symmetric as an equivalence. -/
theorem adj_comm {V : Type u} (G : LoopGraph V) (u v : V) : G.Adj u v ↔ G.Adj v u :=
  ⟨fun h ↦ G.symm h, fun h ↦ G.symm h⟩

/-- The complete graph without loops on a vertex type `V`. -/
def completeLoopless (V : Type u) : LoopGraph V where
  Adj a b := a ≠ b
  symm h := h.symm

/-- Two vertices are adjacent in `completeLoopless V` iff they are distinct. -/
@[simp]
theorem completeLoopless_adj (V : Type u) (a b : V) :
    (completeLoopless V).Adj a b ↔ a ≠ b :=
  Iff.rfl

/-- The complete graph with all loops on a vertex type `V`. -/
def completeLooped (V : Type u) : LoopGraph V where
  Adj _ _ := True
  symm _ := trivial

/-- Every pair of vertices is adjacent in `completeLooped V`. -/
@[simp]
theorem completeLooped_adj (V : Type u) (a b : V) : (completeLooped V).Adj a b ↔ True :=
  Iff.rfl

/-- The join `G ∨ H` of two looped graphs `G` on `V` and `H` on `W`. -/
def join {V : Type u} {W : Type v} (G : LoopGraph V) (H : LoopGraph W) : LoopGraph (V ⊕ W) where
  Adj
    | Sum.inl v₁, Sum.inl v₂ => G.Adj v₁ v₂
    | Sum.inr w₁, Sum.inr w₂ => H.Adj w₁ w₂
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inl _ => True
  symm := by
    rintro (v₁ | w₁) (v₂ | w₂) h
    · exact G.symm h
    · trivial
    · trivial
    · exact H.symm h

/-- Adjacency in `G.join H` between two left vertices agrees with `G.Adj`. -/
@[simp]
theorem join_adj_inl_inl {V : Type u} {W : Type v} (G : LoopGraph V) (H : LoopGraph W)
    (v₁ v₂ : V) : (G.join H).Adj (Sum.inl v₁) (Sum.inl v₂) ↔ G.Adj v₁ v₂ :=
  Iff.rfl

/-- Adjacency in `G.join H` between two right vertices agrees with `H.Adj`. -/
@[simp]
theorem join_adj_inr_inr {V : Type u} {W : Type v} (G : LoopGraph V) (H : LoopGraph W)
    (w₁ w₂ : W) : (G.join H).Adj (Sum.inr w₁) (Sum.inr w₂) ↔ H.Adj w₁ w₂ :=
  Iff.rfl

/-- Every left vertex is adjacent to every right vertex in `G.join H`. -/
@[simp]
theorem join_adj_inl_inr {V : Type u} {W : Type v} (G : LoopGraph V) (H : LoopGraph W)
    (v : V) (w : W) : (G.join H).Adj (Sum.inl v) (Sum.inr w) ↔ True :=
  Iff.rfl

/-- Every right vertex is adjacent to every left vertex in `G.join H`. -/
@[simp]
theorem join_adj_inr_inl {V : Type u} {W : Type v} (G : LoopGraph V) (H : LoopGraph W)
    (w : W) (v : V) : (G.join H).Adj (Sum.inr w) (Sum.inl v) ↔ True :=
  Iff.rfl

/-- The disjoint union of an indexed family of looped graphs. -/
def sigma {ι : Type u} {V : ι → Type v} (G : ∀ i, LoopGraph (V i)) : LoopGraph (Σ i, V i) where
  Adj x y := ∃ h : x.1 = y.1, (G y.1).Adj (h ▸ x.2) y.2
  symm := by
    rintro ⟨i, a⟩ ⟨j, b⟩ ⟨h, hab⟩
    dsimp at h
    subst h
    exact ⟨rfl, (G i).symm hab⟩

/-- Adjacency within the same fiber of `LoopGraph.sigma G` agrees with `(G i).Adj`. -/
@[simp]
theorem sigma_adj_mk {ι : Type u} {V : ι → Type v} (G : ∀ i, LoopGraph (V i)) (i : ι)
    (a b : V i) : (sigma G).Adj ⟨i, a⟩ ⟨i, b⟩ ↔ (G i).Adj a b :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨rfl, h⟩⟩

/-- Adjacency in `LoopGraph.sigma G` in general form. -/
theorem sigma_adj_iff {ι : Type u} {V : ι → Type v} (G : ∀ i, LoopGraph (V i))
    (x y : Σ i, V i) : (sigma G).Adj x y ↔ ∃ h : x.1 = y.1, (G y.1).Adj (h ▸ x.2) y.2 :=
  Iff.rfl

/-- The disjoint union of `ι`-indexed copies of a looped graph `G`. -/
def replicate (ι : Type u) {V : Type v} (G : LoopGraph V) : LoopGraph (ι × V) where
  Adj x y := x.1 = y.1 ∧ G.Adj x.2 y.2
  symm := by
    rintro ⟨i, a⟩ ⟨j, b⟩ ⟨hij, hab⟩
    exact ⟨hij.symm, G.symm hab⟩

/-- Adjacency in `G.replicate ι` holds iff the indices coincide and the vertices are adjacent. -/
@[simp]
theorem replicate_adj (ι : Type u) {V : Type v} (G : LoopGraph V) (x y : ι × V) :
    (G.replicate ι).Adj x y ↔ x.1 = y.1 ∧ G.Adj x.2 y.2 :=
  Iff.rfl

end LoopGraph

/-- A homomorphism of looped graphs preserving adjacency. -/
@[ext]
structure LoopGraphHom {V : Type u} {W : Type v} (G : LoopGraph V) (H : LoopGraph W) where
  /-- The underlying map on vertex sets. -/
  toFun : V → W
  /-- Preservation of adjacency. -/
  map_rel' : ∀ {a b : V}, G.Adj a b → H.Adj (toFun a) (toFun b)

/-- Scoped notation for homomorphisms of looped graphs. -/
scoped infixr:25 " →ₗᵍ " => LoopGraphHom

namespace LoopGraphHom

section

variable {V : Type u} {W : Type v} {U : Type w}
variable {G : LoopGraph V} {H : LoopGraph W} {K : LoopGraph U}

/-- `FunLike` instance for `LoopGraphHom`. -/
instance instFunLike : FunLike (G →ₗᵍ H) V W where
  coe := LoopGraphHom.toFun
  coe_injective f g h := by
    cases f
    cases g
    congr

/-- Applying a `LoopGraphHom` constructed via `mk` evaluates `toFun`. -/
@[simp]
theorem coe_mk (f : V → W) (hf : ∀ {a b : V}, G.Adj a b → H.Adj (f a) (f b)) :
    ⇑(LoopGraphHom.mk f hf) = f :=
  rfl

/-- Adjacency preservation along a `LoopGraphHom`. -/
theorem map_adj (f : G →ₗᵍ H) {a b : V} (h : G.Adj a b) : H.Adj (f a) (f b) :=
  f.map_rel' h

/-- The identity homomorphism on a looped graph `G`. -/
def id (G : LoopGraph V) : G →ₗᵍ G where
  toFun v := v
  map_rel' h := h

/-- Evaluation of `LoopGraphHom.id`. -/
@[simp]
theorem id_apply (G : LoopGraph V) (v : V) : LoopGraphHom.id G v = v :=
  rfl

/-- Composition of looped graph homomorphisms. -/
def comp (g : H →ₗᵍ K) (f : G →ₗᵍ H) : G →ₗᵍ K where
  toFun v := g (f v)
  map_rel' h := g.map_adj (f.map_adj h)

/-- Evaluation of `LoopGraphHom.comp`. -/
@[simp]
theorem comp_apply (g : H →ₗᵍ K) (f : G →ₗᵍ H) (v : V) : g.comp f v = g (f v) :=
  rfl

/-- A looped graph homomorphism is an embedding if it is injective on vertices and both
preserves and reflects adjacency. -/
def IsEmbedding (f : G →ₗᵍ H) : Prop :=
  Function.Injective f ∧ ∀ a b : V, H.Adj (f a) (f b) ↔ G.Adj a b

/-- Unfolding characterization of `LoopGraphHom.IsEmbedding`. -/
theorem isEmbedding_iff (f : G →ₗᵍ H) :
    f.IsEmbedding ↔ Function.Injective f ∧ ∀ a b : V, H.Adj (f a) (f b) ↔ G.Adj a b :=
  Iff.rfl

end

end LoopGraphHom

/-- An isomorphism between looped graphs. -/
@[ext]
structure LoopGraphIso {V : Type u} {W : Type v} (G : LoopGraph V) (H : LoopGraph W)
    extends V ≃ W where
  /-- Preservation and reflection of adjacency. -/
  map_rel_iff' : ∀ {a b : V}, H.Adj (toEquiv a) (toEquiv b) ↔ G.Adj a b

/-- Scoped notation for isomorphisms of looped graphs. -/
scoped infixl:25 " ≃ₗᵍ " => LoopGraphIso

namespace LoopGraphIso

section

variable {V : Type u} {W : Type v} {U : Type w}
variable {G : LoopGraph V} {H : LoopGraph W} {K : LoopGraph U}

/-- `EquivLike` instance for `LoopGraphIso`. -/
instance instEquivLike : EquivLike (G ≃ₗᵍ H) V W where
  coe e := e.toEquiv
  inv e := e.toEquiv.symm
  left_inv e := e.toEquiv.left_inv
  right_inv e := e.toEquiv.right_inv
  coe_injective' e₁ e₂ h₁ h₂ := by
    ext x
    · exact congrFun h₁ x
    · exact congrFun h₂ x

/-- Coercing a `LoopGraphIso` agrees with coercing its underlying equivalence. -/
@[simp]
theorem coe_toEquiv (e : G ≃ₗᵍ H) : ⇑e.toEquiv = e :=
  rfl

/-- An isomorphism preserves and reflects adjacency. -/
@[simp]
theorem map_adj_iff (e : G ≃ₗᵍ H) (a b : V) : H.Adj (e a) (e b) ↔ G.Adj a b :=
  e.map_rel_iff'

/-- View a looped graph isomorphism as a looped graph homomorphism. -/
def toLoopGraphHom (e : G ≃ₗᵍ H) : G →ₗᵍ H where
  toFun := e
  map_rel' h := (e.map_adj_iff _ _).mpr h

/-- Evaluation of `toLoopGraphHom`. -/
@[simp]
theorem toLoopGraphHom_apply (e : G ≃ₗᵍ H) (v : V) : e.toLoopGraphHom v = e v :=
  rfl

/-- Every looped graph isomorphism is an embedding. -/
theorem isEmbedding (e : G ≃ₗᵍ H) : e.toLoopGraphHom.IsEmbedding :=
  ⟨e.toEquiv.injective, fun a b ↦ e.map_adj_iff a b⟩

/-- The identity isomorphism on a looped graph `G`. -/
def refl (G : LoopGraph V) : G ≃ₗᵍ G where
  toEquiv := Equiv.refl V
  map_rel_iff' := Iff.rfl

/-- Evaluation of `LoopGraphIso.refl`. -/
@[simp]
theorem refl_apply (G : LoopGraph V) (v : V) : LoopGraphIso.refl G v = v :=
  rfl

/-- The inverse of a looped graph isomorphism. -/
def symm (e : G ≃ₗᵍ H) : H ≃ₗᵍ G where
  toEquiv := e.toEquiv.symm
  map_rel_iff' {a b} := by
    have h := e.map_rel_iff' (a := e.toEquiv.symm a) (b := e.toEquiv.symm b)
    simpa only [Equiv.apply_symm_apply] using h.symm

/-- Left inverse property of `LoopGraphIso.symm`. -/
@[simp]
theorem symm_apply_apply (e : G ≃ₗᵍ H) (v : V) : e.symm (e v) = v :=
  e.toEquiv.symm_apply_apply v

/-- Right inverse property of `LoopGraphIso.symm`. -/
@[simp]
theorem apply_symm_apply (e : G ≃ₗᵍ H) (w : W) : e (e.symm w) = w :=
  e.toEquiv.apply_symm_apply w

/-- Composition of looped graph isomorphisms. -/
def trans (e₁ : G ≃ₗᵍ H) (e₂ : H ≃ₗᵍ K) : G ≃ₗᵍ K where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_rel_iff' := (e₂.map_adj_iff _ _).trans (e₁.map_adj_iff _ _)

/-- Evaluation of `LoopGraphIso.trans`. -/
@[simp]
theorem trans_apply (e₁ : G ≃ₗᵍ H) (e₂ : H ≃ₗᵍ K) (v : V) : (e₁.trans e₂) v = e₂ (e₁ v) :=
  rfl

/-- Any bijection of vertex sets induces an isomorphism between complete looped graphs. -/
def ofCompleteLooped (e : V ≃ W) :
    LoopGraph.completeLooped V ≃ₗᵍ LoopGraph.completeLooped W where
  toEquiv := e
  map_rel_iff' := Iff.rfl

/-- Evaluation of `LoopGraphIso.ofCompleteLooped`. -/
@[simp]
theorem ofCompleteLooped_apply (e : V ≃ W) (v : V) : ofCompleteLooped e v = e v :=
  rfl

end

end LoopGraphIso

/-! ### Nonunital Compressed Commuting Graph $\Lambda(R)$ -/

/-- The equivalence relation on a nonunital ring `R` identifying elements that generate the
same nonunital subring. -/
def nonUnitalGenSetoid (R : Type u) [NonUnitalRing R] : Setoid R where
  r a b := NonUnitalSubring.closure ({a} : Set R) = NonUnitalSubring.closure ({b} : Set R)
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Characterization of `nonUnitalGenSetoid`. -/
@[simp]
theorem nonUnitalGenSetoid_iff {R : Type u} [NonUnitalRing R] (a b : R) :
    (nonUnitalGenSetoid R).r a b ↔
      NonUnitalSubring.closure ({a} : Set R) = NonUnitalSubring.closure ({b} : Set R) :=
  Iff.rfl

/-- The vertex type of the nonunital compressed commuting graph $\Lambda(R)$. -/
def CompressedCommutingVertex (R : Type u) [NonUnitalRing R] : Type u :=
  Quotient (nonUnitalGenSetoid R)

namespace CompressedCommutingVertex

/-- The equivalence class in `CompressedCommutingVertex R` represented by `a : R`. -/
def mk {R : Type u} [NonUnitalRing R] (a : R) : CompressedCommutingVertex R :=
  Quotient.mk (nonUnitalGenSetoid R) a

/-- Induction principle on `CompressedCommutingVertex R`. -/
@[elab_as_elim]
theorem inductionOn {R : Type u} [NonUnitalRing R]
    {motive : CompressedCommutingVertex R → Prop} (v : CompressedCommutingVertex R)
    (h : ∀ a : R, motive (mk a)) : motive v :=
  Quotient.inductionOn v h

/-- Two elements represent the same vertex in `CompressedCommutingVertex R` iff they generate
the same nonunital subring. -/
@[simp]
theorem mk_eq_iff {R : Type u} [NonUnitalRing R] (a b : R) :
    mk a = mk b ↔
      NonUnitalSubring.closure ({a} : Set R) = NonUnitalSubring.closure ({b} : Set R) :=
  Quotient.eq

end CompressedCommutingVertex

/-- Bijection between vertices of $\Lambda(R)$ and singly generated nonunital subrings of `R`. -/
noncomputable def compressedCommutingVertexEquivRange (R : Type u) [NonUnitalRing R] :
    CompressedCommutingVertex R ≃
      Set.range (fun a : R ↦ NonUnitalSubring.closure ({a} : Set R)) where
  toFun := Quotient.lift (fun a ↦ ⟨NonUnitalSubring.closure ({a} : Set R), ⟨a, rfl⟩⟩) fun _ _ h ↦
    Subtype.ext h
  invFun s := CompressedCommutingVertex.mk s.2.choose
  left_inv v := v.inductionOn fun a ↦ by
    change CompressedCommutingVertex.mk
      (⟨NonUnitalSubring.closure ({a} : Set R), ⟨a, rfl⟩⟩ :
        Set.range (fun x : R ↦ NonUnitalSubring.closure ({x} : Set R))).2.choose =
      CompressedCommutingVertex.mk a
    rw [CompressedCommutingVertex.mk_eq_iff]
    exact (⟨a, rfl⟩ : ∃ x : R, NonUnitalSubring.closure ({x} : Set R) =
      NonUnitalSubring.closure ({a} : Set R)).choose_spec
  right_inv s := Subtype.ext s.2.choose_spec

/-- Evaluation of `compressedCommutingVertexEquivRange` on `mk a`. -/
@[simp]
theorem compressedCommutingVertexEquivRange_apply_mk {R : Type u} [NonUnitalRing R] (a : R) :
    compressedCommutingVertexEquivRange R (.mk a) =
      ⟨NonUnitalSubring.closure ({a} : Set R), ⟨a, rfl⟩⟩ :=
  rfl

/-- Elements generating the same nonunital subrings preserve commutativity. -/
theorem commute_of_nonUnitalClosure_eq {R : Type u} [NonUnitalRing R]
    {a a' b b' : R}
    (ha : NonUnitalSubring.closure ({a} : Set R) = NonUnitalSubring.closure ({a'} : Set R))
    (hb : NonUnitalSubring.closure ({b} : Set R) = NonUnitalSubring.closure ({b'} : Set R))
    (hab : Commute a b) : Commute a' b' := by
  have h1 : Commute a b' := by
    have hb_mem : b ∈ NonUnitalSubring.centralizer ({a} : Set R) := by
      intro g hg
      rw [Set.mem_singleton_iff] at hg
      subst hg
      exact hab
    have hle : NonUnitalSubring.closure ({b'} : Set R) ≤
        NonUnitalSubring.centralizer ({a} : Set R) :=
      hb ▸ NonUnitalSubring.closure_le.mpr (Set.singleton_subset_iff.mpr hb_mem)
    have hb'_mem := hle (NonUnitalSubring.subset_closure rfl)
    exact hb'_mem a rfl
  have ha_mem : a ∈ NonUnitalSubring.centralizer ({b'} : Set R) := by
    intro g hg
    rw [Set.mem_singleton_iff] at hg
    subst hg
    exact h1.symm
  have hle' : NonUnitalSubring.closure ({a'} : Set R) ≤
      NonUnitalSubring.centralizer ({b'} : Set R) :=
    ha ▸ NonUnitalSubring.closure_le.mpr (Set.singleton_subset_iff.mpr ha_mem)
  exact (hle' (NonUnitalSubring.subset_closure rfl) b' rfl).symm

/-- The nonunital compressed commuting graph $\Lambda(R)$ of a nonunital ring `R`. -/
def compressedCommutingGraph (R : Type u) [NonUnitalRing R] :
    LoopGraph (CompressedCommutingVertex R) where
  Adj := Quotient.lift₂ Commute fun _ _ _ _ ha hb ↦
    propext ⟨commute_of_nonUnitalClosure_eq ha hb,
      commute_of_nonUnitalClosure_eq ha.symm hb.symm⟩
  symm {u v} := u.inductionOn fun _ ↦ v.inductionOn fun _ h ↦ h.symm

/-- Adjacency in $\Lambda(R)$ on representatives `mk a` and `mk b` is commutativity. -/
@[simp]
theorem compressedCommutingGraph_adj_mk {R : Type u} [NonUnitalRing R] (a b : R) :
    (compressedCommutingGraph R).Adj (.mk a) (.mk b) ↔ Commute a b :=
  Iff.rfl

/-- Every vertex of $\Lambda(R)$ has a loop. -/
@[simp]
theorem compressedCommutingGraph_adj_self {R : Type u} [NonUnitalRing R]
    (v : CompressedCommutingVertex R) : (compressedCommutingGraph R).Adj v v :=
  v.inductionOn fun a ↦ Commute.refl a

/-- The graph homomorphism $\Lambda(f) : \Lambda(R) \to \Lambda(S)$ induced by a nonunital ring
homomorphism `f : R →ₙ+* S`. -/
def compressedCommutingGraphMap {R : Type u} {S : Type v} [NonUnitalRing R] [NonUnitalRing S]
    (f : R →ₙ+* S) : compressedCommutingGraph R →ₗᵍ compressedCommutingGraph S where
  toFun := Quotient.map' f fun a b h ↦ by
    change NonUnitalSubring.closure ({f a} : Set S) = NonUnitalSubring.closure ({f b} : Set S)
    rw [← Set.image_singleton, ← NonUnitalRingHom.map_closure, h,
      NonUnitalRingHom.map_closure, Set.image_singleton]
  map_rel' {u v} := u.inductionOn fun a ↦ v.inductionOn fun b h ↦ by
    change Commute (f a) (f b)
    exact h.map f

/-- Evaluation of `compressedCommutingGraphMap f` on `mk a`. -/
@[simp]
theorem compressedCommutingGraphMap_apply_mk {R : Type u} {S : Type v}
    [NonUnitalRing R] [NonUnitalRing S] (f : R →ₙ+* S) (a : R) :
    compressedCommutingGraphMap f (.mk a) = .mk (f a) :=
  rfl

/-- Functoriality on identity morphisms: $\Lambda(\mathrm{id}_R) = \mathrm{id}_{\Lambda(R)}$. -/
@[simp]
theorem compressedCommutingGraphMap_id (R : Type u) [NonUnitalRing R] :
    compressedCommutingGraphMap (NonUnitalRingHom.id R) =
      LoopGraphHom.id (compressedCommutingGraph R) := by
  ext v
  exact v.inductionOn fun _ ↦ rfl

/-- Functoriality on compositions: $\Lambda(g \circ f) = \Lambda(g) \circ \Lambda(f)$. -/
theorem compressedCommutingGraphMap_comp {R : Type u} {S : Type v} {T : Type w}
    [NonUnitalRing R] [NonUnitalRing S] [NonUnitalRing T]
    (g : S →ₙ+* T) (f : R →ₙ+* S) :
    compressedCommutingGraphMap (g.comp f) =
      (compressedCommutingGraphMap g).comp (compressedCommutingGraphMap f) := by
  ext v
  exact v.inductionOn fun _ ↦ rfl

/-- An injective nonunital ring homomorphism induces a looped graph embedding
$\Lambda(f) : \Lambda(R) \to \Lambda(S)$. -/
theorem compressedCommutingGraphMap_isEmbedding {R : Type u} {S : Type v}
    [NonUnitalRing R] [NonUnitalRing S] {f : R →ₙ+* S} (hf : Function.Injective f) :
    (compressedCommutingGraphMap f).IsEmbedding := by
  refine ⟨?_, ?_⟩
  · intro u v
    refine u.inductionOn fun a ↦ v.inductionOn fun b h ↦ ?_
    simp only [compressedCommutingGraphMap_apply_mk, CompressedCommutingVertex.mk_eq_iff] at h ⊢
    rw [← Set.image_singleton, ← NonUnitalRingHom.map_closure,
      ← Set.image_singleton, ← NonUnitalRingHom.map_closure] at h
    ext x
    have hx : f x ∈ (NonUnitalSubring.closure ({a} : Set R)).map f ↔
        f x ∈ (NonUnitalSubring.closure ({b} : Set R)).map f := by
      rw [h]
    simpa [NonUnitalSubring.mem_map, hf.eq_iff] using hx
  · intro u v
    refine u.inductionOn fun a ↦ v.inductionOn fun b ↦ ?_
    simp only [compressedCommutingGraphMap_apply_mk, compressedCommutingGraph_adj_mk,
      commute_iff_eq, ← map_mul, hf.eq_iff]

/-! ### Unital Compressed Commuting Graph $\Lambda^1(R)$ -/

/-- The equivalence relation on a unital ring `R` identifying elements that generate the same
unital subring. -/
def unitalGenSetoid (R : Type u) [Ring R] : Setoid R where
  r a b := Subring.closure ({a} : Set R) = Subring.closure ({b} : Set R)
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Characterization of `unitalGenSetoid`. -/
@[simp]
theorem unitalGenSetoid_iff {R : Type u} [Ring R] (a b : R) :
    (unitalGenSetoid R).r a b ↔
      Subring.closure ({a} : Set R) = Subring.closure ({b} : Set R) :=
  Iff.rfl

/-- The vertex type of the unital compressed commuting graph $\Lambda^1(R)$. -/
def UnitalCompressedCommutingVertex (R : Type u) [Ring R] : Type u :=
  Quotient (unitalGenSetoid R)

namespace UnitalCompressedCommutingVertex

/-- The equivalence class in `UnitalCompressedCommutingVertex R` represented by `a : R`. -/
def mk {R : Type u} [Ring R] (a : R) : UnitalCompressedCommutingVertex R :=
  Quotient.mk (unitalGenSetoid R) a

/-- Induction principle on `UnitalCompressedCommutingVertex R`. -/
@[elab_as_elim]
theorem inductionOn {R : Type u} [Ring R]
    {motive : UnitalCompressedCommutingVertex R → Prop} (v : UnitalCompressedCommutingVertex R)
    (h : ∀ a : R, motive (mk a)) : motive v :=
  Quotient.inductionOn v h

/-- Two elements represent the same vertex in `UnitalCompressedCommutingVertex R` iff they
generate the same unital subring. -/
@[simp]
theorem mk_eq_iff {R : Type u} [Ring R] (a b : R) :
    mk a = mk b ↔ Subring.closure ({a} : Set R) = Subring.closure ({b} : Set R) :=
  Quotient.eq

end UnitalCompressedCommutingVertex

/-- Bijection between vertices of $\Lambda^1(R)$ and singly generated unital subrings of `R`. -/
noncomputable def unitalCompressedCommutingVertexEquivRange (R : Type u) [Ring R] :
    UnitalCompressedCommutingVertex R ≃
      Set.range (fun a : R ↦ Subring.closure ({a} : Set R)) where
  toFun := Quotient.lift (fun a ↦ ⟨Subring.closure ({a} : Set R), ⟨a, rfl⟩⟩) fun _ _ h ↦
    Subtype.ext h
  invFun s := UnitalCompressedCommutingVertex.mk s.2.choose
  left_inv v := v.inductionOn fun a ↦ by
    change UnitalCompressedCommutingVertex.mk
      (⟨Subring.closure ({a} : Set R), ⟨a, rfl⟩⟩ :
        Set.range (fun x : R ↦ Subring.closure ({x} : Set R))).2.choose =
      UnitalCompressedCommutingVertex.mk a
    rw [UnitalCompressedCommutingVertex.mk_eq_iff]
    exact (⟨a, rfl⟩ : ∃ x : R, Subring.closure ({x} : Set R) =
      Subring.closure ({a} : Set R)).choose_spec
  right_inv s := Subtype.ext s.2.choose_spec

/-- Evaluation of `unitalCompressedCommutingVertexEquivRange` on `mk a`. -/
@[simp]
theorem unitalCompressedCommutingVertexEquivRange_apply_mk {R : Type u} [Ring R] (a : R) :
    unitalCompressedCommutingVertexEquivRange R (.mk a) =
      ⟨Subring.closure ({a} : Set R), ⟨a, rfl⟩⟩ :=
  rfl

/-- Elements generating the same unital subrings preserve commutativity. -/
theorem commute_of_unitalClosure_eq {R : Type u} [Ring R] {a a' b b' : R}
    (ha : Subring.closure ({a} : Set R) = Subring.closure ({a'} : Set R))
    (hb : Subring.closure ({b} : Set R) = Subring.closure ({b'} : Set R))
    (hab : Commute a b) : Commute a' b' := by
  have h1 : Commute a b' := by
    have hb_mem : b ∈ Subring.centralizer ({a} : Set R) := by
      intro g hg
      rw [Set.mem_singleton_iff] at hg
      subst hg
      exact hab
    have hle : Subring.closure ({b'} : Set R) ≤ Subring.centralizer ({a} : Set R) :=
      hb ▸ Subring.closure_le.mpr (Set.singleton_subset_iff.mpr hb_mem)
    exact hle (Subring.subset_closure rfl) a rfl
  have ha_mem : a ∈ Subring.centralizer ({b'} : Set R) := by
    intro g hg
    rw [Set.mem_singleton_iff] at hg
    subst hg
    exact h1.symm
  have hle' : Subring.closure ({a'} : Set R) ≤ Subring.centralizer ({b'} : Set R) :=
    ha ▸ Subring.closure_le.mpr (Set.singleton_subset_iff.mpr ha_mem)
  exact (hle' (Subring.subset_closure rfl) b' rfl).symm

/-- The unital compressed commuting graph $\Lambda^1(R)$ of a unital ring `R`. -/
def unitalCompressedCommutingGraph (R : Type u) [Ring R] :
    LoopGraph (UnitalCompressedCommutingVertex R) where
  Adj := Quotient.lift₂ Commute fun _ _ _ _ ha hb ↦
    propext ⟨commute_of_unitalClosure_eq ha hb, commute_of_unitalClosure_eq ha.symm hb.symm⟩
  symm {u v} := u.inductionOn fun _ ↦ v.inductionOn fun _ h ↦ h.symm

/-- Adjacency in $\Lambda^1(R)$ on representatives `mk a` and `mk b` is commutativity. -/
@[simp]
theorem unitalCompressedCommutingGraph_adj_mk {R : Type u} [Ring R] (a b : R) :
    (unitalCompressedCommutingGraph R).Adj (.mk a) (.mk b) ↔ Commute a b :=
  Iff.rfl

/-- Every vertex of $\Lambda^1(R)$ has a loop. -/
@[simp]
theorem unitalCompressedCommutingGraph_adj_self {R : Type u} [Ring R]
    (v : UnitalCompressedCommutingVertex R) : (unitalCompressedCommutingGraph R).Adj v v :=
  v.inductionOn fun a ↦ Commute.refl a

/-- The graph homomorphism $\Lambda^1(f) : \Lambda^1(R) \to \Lambda^1(S)$ induced by a unital ring
homomorphism `f : R →+* S`. -/
def unitalCompressedCommutingGraphMap {R : Type u} {S : Type v} [Ring R] [Ring S] (f : R →+* S) :
    unitalCompressedCommutingGraph R →ₗᵍ unitalCompressedCommutingGraph S where
  toFun := Quotient.map' f fun a b h ↦ by
    change Subring.closure ({f a} : Set S) = Subring.closure ({f b} : Set S)
    rw [← Set.image_singleton, ← RingHom.map_closure, h, RingHom.map_closure,
      Set.image_singleton]
  map_rel' {u v} := u.inductionOn fun a ↦ v.inductionOn fun b h ↦ by
    change Commute (f a) (f b)
    exact h.map f

/-- Evaluation of `unitalCompressedCommutingGraphMap f` on `mk a`. -/
@[simp]
theorem unitalCompressedCommutingGraphMap_apply_mk {R : Type u} {S : Type v} [Ring R] [Ring S]
    (f : R →+* S) (a : R) :
    unitalCompressedCommutingGraphMap f (.mk a) = .mk (f a) :=
  rfl

/-- Functoriality on identity morphisms: $\Lambda^1(\mathrm{id}_R) = \mathrm{id}_{\Lambda^1(R)}$. -/
@[simp]
theorem unitalCompressedCommutingGraphMap_id (R : Type u) [Ring R] :
    unitalCompressedCommutingGraphMap (RingHom.id R) =
      LoopGraphHom.id (unitalCompressedCommutingGraph R) := by
  ext v
  exact v.inductionOn fun _ ↦ rfl

/-- Functoriality on compositions: $\Lambda^1(g \circ f) = \Lambda^1(g) \circ \Lambda^1(f)$. -/
theorem unitalCompressedCommutingGraphMap_comp {R : Type u} {S : Type v} {T : Type w}
    [Ring R] [Ring S] [Ring T] (g : S →+* T) (f : R →+* S) :
    unitalCompressedCommutingGraphMap (g.comp f) =
      (unitalCompressedCommutingGraphMap g).comp (unitalCompressedCommutingGraphMap f) := by
  ext v
  exact v.inductionOn fun _ ↦ rfl

/-- An injective unital ring homomorphism induces a looped graph embedding
$\Lambda^1(f) : \Lambda^1(R) \to \Lambda^1(S)$. -/
theorem unitalCompressedCommutingGraphMap_isEmbedding {R : Type u} {S : Type v}
    [Ring R] [Ring S] {f : R →+* S} (hf : Function.Injective f) :
    (unitalCompressedCommutingGraphMap f).IsEmbedding := by
  refine ⟨?_, ?_⟩
  · intro u v
    refine u.inductionOn fun a ↦ v.inductionOn fun b h ↦ ?_
    simp only [unitalCompressedCommutingGraphMap_apply_mk,
      UnitalCompressedCommutingVertex.mk_eq_iff] at h ⊢
    rw [← Set.image_singleton, ← RingHom.map_closure,
      ← Set.image_singleton, ← RingHom.map_closure] at h
    ext x
    have hx : f x ∈ (Subring.closure ({a} : Set R)).map f ↔
        f x ∈ (Subring.closure ({b} : Set R)).map f := by
      rw [h]
    simpa [Subring.mem_map, hf.eq_iff] using hx
  · intro u v
    refine u.inductionOn fun a ↦ v.inductionOn fun b ↦ ?_
    simp only [unitalCompressedCommutingGraphMap_apply_mk, unitalCompressedCommutingGraph_adj_mk,
      commute_iff_eq, ← map_mul, hf.eq_iff]

/-! ### Characteristic, Unitization $R^1$, and $\Lambda(R) \simeq \Lambda^1(R^1)$ -/

/-- The characteristic $\mathrm{char}\,R$ of a general (possibly nonunital) ring `R`: the least
positive integer `m` such that `m • x = 0` for all `x : R`, or `0` if no such `m` exists. -/
noncomputable def nonUnitalRingChar (R : Type u) [NonUnitalRing R] : ℕ := by
  classical
  exact if h : ∃ m : ℕ, 0 < m ∧ ∀ x : R, (m : ℤ) • x = 0 then Nat.find h else 0

/-- Scalar multiplication by `nonUnitalRingChar R` annihilates every element of `R`. -/
@[simp]
theorem nonUnitalRingChar_nsmul_eq_zero (R : Type u) [NonUnitalRing R] (x : R) :
    nonUnitalRingChar R • x = 0 := by
  classical
  unfold nonUnitalRingChar
  split_ifs with h
  · simpa [natCast_zsmul] using (Nat.find_spec h).2 x
  · exact zero_nsmul x

/-- Integer scalar multiplication by `(nonUnitalRingChar R : ℤ)` annihilates `R`. -/
theorem nonUnitalRingChar_zsmul_eq_zero (R : Type u) [NonUnitalRing R] (x : R) :
    (nonUnitalRingChar R : ℤ) • x = 0 := by
  rw [natCast_zsmul]
  exact nonUnitalRingChar_nsmul_eq_zero R x

/-- `nonUnitalRingChar R = 0` iff no positive integer annihilates `R`. -/
theorem nonUnitalRingChar_eq_zero_iff (R : Type u) [NonUnitalRing R] :
    nonUnitalRingChar R = 0 ↔ ∀ m : ℕ, 0 < m → ∃ x : R, m • x ≠ 0 := by
  classical
  unfold nonUnitalRingChar
  split_ifs with h
  · constructor
    · intro h0
      exact absurd h0 (Nat.ne_of_gt (Nat.find_spec h).1)
    · intro hall
      obtain ⟨hm0, hm⟩ := Nat.find_spec h
      obtain ⟨x, hx⟩ := hall (Nat.find h) hm0
      exact absurd (by simpa [natCast_zsmul] using hm x) hx
  · refine ⟨fun _ m hm0 ↦ ?_, fun _ ↦ rfl⟩
    by_contra! hall
    exact h ⟨m, hm0, fun x ↦ by simpa [natCast_zsmul] using hall x⟩

/-- Any integer `m` whose action annihilates `R` is divisible by `nonUnitalRingChar R`. -/
theorem nonUnitalRingChar_dvd_of_nsmul_eq_zero {R : Type u} [NonUnitalRing R] {m : ℕ}
    (hm : ∀ x : R, m • x = 0) : nonUnitalRingChar R ∣ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · exact dvd_zero _
  · classical
    have hex : ∃ k : ℕ, 0 < k ∧ ∀ x : R, (k : ℤ) • x = 0 :=
      ⟨m, hm0, fun x ↦ by rw [natCast_zsmul]; exact hm x⟩
    have hdef : nonUnitalRingChar R = Nat.find hex := by
      unfold nonUnitalRingChar
      split_ifs
      rfl
    rw [hdef]
    refine Nat.dvd_of_mod_eq_zero ?_
    by_contra hmod
    have hlt : m % Nat.find hex < Nat.find hex := Nat.mod_lt m (Nat.find_spec hex).1
    have hpos : 0 < m % Nat.find hex := Nat.pos_of_ne_zero hmod
    refine Nat.find_min hex hlt ⟨hpos, fun x ↦ ?_⟩
    rw [natCast_zsmul]
    have hdiv : (Nat.find hex * (m / Nat.find hex) + m % Nat.find hex) • x = 0 := by
      rw [Nat.div_add_mod, hm x]
    rw [add_nsmul, mul_nsmul', ← hdef, nonUnitalRingChar_nsmul_eq_zero, zero_add] at hdiv
    rwa [hdef] at hdiv

/-- For a unital ring `R`, `nonUnitalRingChar R` coincides with Mathlib's `ringChar R`. -/
@[simp]
theorem nonUnitalRingChar_eq_ringChar (R : Type u) [Ring R] :
    nonUnitalRingChar R = ringChar R := by
  have hdvd1 : nonUnitalRingChar R ∣ ringChar R :=
    nonUnitalRingChar_dvd_of_nsmul_eq_zero fun x ↦ by
      rw [nsmul_eq_mul, ringChar.Nat.cast_ringChar, zero_mul]
  have hdvd2 : ringChar R ∣ nonUnitalRingChar R := by
    rw [← CharP.cast_eq_zero_iff R (ringChar R), ← nsmul_one (nonUnitalRingChar R),
      nonUnitalRingChar_nsmul_eq_zero]
  exact Nat.dvd_antisymm hdvd1 hdvd2

/-- The canonical left `ZMod (nonUnitalRingChar R)`-module structure on a nonunital ring `R`. -/
noncomputable scoped instance instModuleZModNonUnitalRingChar (R : Type u) [NonUnitalRing R] :
    Module (ZMod (nonUnitalRingChar R)) R :=
  AddCommGroup.zmodModule (nonUnitalRingChar_nsmul_eq_zero R)

/-- Scalar tower compatibility for the `ZMod (nonUnitalRingChar R)`-action on `R`. -/
scoped instance instIsScalarTowerZModNonUnitalRingChar (R : Type u) [NonUnitalRing R] :
    IsScalarTower (ZMod (nonUnitalRingChar R)) R R where
  smul_assoc c x y := by
    rw [← ZMod.intCast_zmod_cast c, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
    change ((ZMod.cast c : ℤ) • x) * y = (ZMod.cast c : ℤ) • (x * y)
    have hnat (n : ℕ) : (n • x) * y = n • (x * y) := by
      induction n with
      | zero => simp
      | succ n ih => simp [add_nsmul, add_mul, ih]
    have hneg (n : ℕ) (a : R) : Int.negSucc n • a = -((n + 1) • a) := negSucc_zsmul a n
    cases (ZMod.cast c : ℤ) with
    | ofNat n => simpa using hnat n
    | negSucc n => rw [hneg, hneg, neg_mul, hnat]

/-- Right scalar commutativity for the `ZMod (nonUnitalRingChar R)`-action on `R`. -/
scoped instance instSMulCommClassZModNonUnitalRingChar (R : Type u) [NonUnitalRing R] :
    SMulCommClass (ZMod (nonUnitalRingChar R)) R R where
  smul_comm c x y := by
    rw [← ZMod.intCast_zmod_cast c, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
    change (ZMod.cast c : ℤ) • (x * y) = x * ((ZMod.cast c : ℤ) • y)
    have hnat (n : ℕ) : x * (n • y) = n • (x * y) := by
      induction n with
      | zero => simp
      | succ n ih => simp [add_nsmul, mul_add, ih]
    have hneg (n : ℕ) (a : R) : Int.negSucc n • a = -((n + 1) • a) := negSucc_zsmul a n
    cases (ZMod.cast c : ℤ) with
    | ofNat n => simpa using (hnat n).symm
    | negSucc n => rw [hneg, hneg, mul_neg, hnat]

/-- The minimal unitization $R^1 = \mathbb{Z}_m \times R$ of a nonunital ring `R`, where
$m = \mathrm{char}\,R$. -/
abbrev unitizeRing (R : Type u) [NonUnitalRing R] : Type u :=
  Unitization (ZMod (nonUnitalRingChar R)) R

/-- The canonical nonunital ring embedding $i : R \to R^1$ given by $r \mapsto (0, r)$. -/
noncomputable def unitizeInr (R : Type u) [NonUnitalRing R] : R →ₙ+* unitizeRing R where
  toFun r := Unitization.mk (0, r)
  map_zero' := Unitization.inr_zero (ZMod (nonUnitalRingChar R))
  map_add' := Unitization.inr_add (ZMod (nonUnitalRingChar R))
  map_mul' := Unitization.inr_mul (ZMod (nonUnitalRingChar R))

/-- Evaluation of `unitizeInr R`. -/
@[simp]
theorem unitizeInr_apply (R : Type u) [NonUnitalRing R] (r : R) :
    unitizeInr R r = Unitization.mk (0, r) :=
  rfl

/-- `unitizeInr R` is injective. -/
theorem unitizeInr_injective (R : Type u) [NonUnitalRing R] :
    Function.Injective (unitizeInr R) :=
  Unitization.inr_injective

/-- The unital characteristic of $R^1$ equals the nonunital characteristic of `R`. -/
@[simp]
theorem ringChar_unitizeRing (R : Type u) [NonUnitalRing R] :
    ringChar (unitizeRing R) = nonUnitalRingChar R := by
  have hchar : CharP (unitizeRing R) (nonUnitalRingChar R) := by
    refine ⟨fun k ↦ ?_⟩
    have hcast : (k : unitizeRing R) =
        Unitization.inl (k : ZMod (nonUnitalRingChar R)) := by
      rw [← Unitization.inlRingHom_apply (R := ZMod (nonUnitalRingChar R)) (A := R),
        map_natCast]
    rw [hcast, ← Unitization.inl_zero (A := R), Unitization.inl_inj,
      ZMod.natCast_eq_zero_iff]
  exact CharP.eq (unitizeRing R) (ringChar.charP (unitizeRing R)) hchar

/-- For an infinite ring `R`, the unitization $R^1$ has the same cardinality as `R`. -/
theorem mk_unitizeRing_of_infinite (R : Type u) [NonUnitalRing R] [Infinite R] :
    #(unitizeRing R) = #R := by
  simp only [Unitization.equiv.cardinal_eq, Cardinal.mk_prod, Cardinal.lift_id']
  have hpos : Cardinal.lift.{u} #(ZMod (nonUnitalRingChar R)) ≠ 0 := by
    simp
  have hle : Cardinal.lift.{u} #(ZMod (nonUnitalRingChar R)) ≤ #R := by
    refine le_trans ?_ (Cardinal.aleph0_le_mk R)
    rcases Nat.eq_zero_or_pos (nonUnitalRingChar R) with hm | hm
    · rw [hm]
      change Cardinal.lift.{u} #ℤ ≤ ℵ₀
      simp
    · have : NeZero (nonUnitalRingChar R) := ⟨Nat.ne_of_gt hm⟩
      exact le_of_lt (Cardinal.lift_lt_aleph0.mpr (Cardinal.lt_aleph0_of_finite _))
  exact Cardinal.mul_eq_right (Cardinal.aleph0_le_mk R) hle hpos

/-- The unital subring of $R^1$ consisting of elements whose $R$-component lies in the nonunital
subring generated by `a`. -/
def unitizeExtensionSubring {R : Type u} [NonUnitalRing R] (a : R) :
    Subring (unitizeRing R) where
  carrier := {x : unitizeRing R | x.snd ∈ NonUnitalSubring.closure ({a} : Set R)}
  mul_mem' {x y} hx hy := by
    change (x * y).snd ∈ NonUnitalSubring.closure ({a} : Set R)
    rw [Unitization.snd_mul]
    have h1 : x.fst • y.snd ∈ NonUnitalSubring.closure ({a} : Set R) := by
      rw [← ZMod.intCast_zmod_cast x.fst, Int.cast_smul_eq_zsmul]
      exact zsmul_mem hy _
    have h2 : y.fst • x.snd ∈ NonUnitalSubring.closure ({a} : Set R) := by
      rw [← ZMod.intCast_zmod_cast y.fst, Int.cast_smul_eq_zsmul]
      exact zsmul_mem hx _
    exact add_mem (add_mem h1 h2) (mul_mem hx hy)
  one_mem' := by
    change (1 : unitizeRing R).snd ∈ NonUnitalSubring.closure ({a} : Set R)
    exact zero_mem _
  add_mem' {x y} hx hy := by
    change (x + y).snd ∈ NonUnitalSubring.closure ({a} : Set R)
    exact add_mem hx hy
  zero_mem' := by
    change (0 : unitizeRing R).snd ∈ NonUnitalSubring.closure ({a} : Set R)
    exact zero_mem _
  neg_mem' {x} hx := by
    change (-x).snd ∈ NonUnitalSubring.closure ({a} : Set R)
    rw [Unitization.snd_neg]
    exact neg_mem hx

/-- Membership in `NonUnitalSubring.closure {a}` maps into `Subring.closure {unitizeInr R a}`. -/
theorem unitizeInr_mem_subring_closure {R : Type u} [NonUnitalRing R] {a r : R}
    (hr : r ∈ NonUnitalSubring.closure ({a} : Set R)) :
    unitizeInr R r ∈ Subring.closure ({unitizeInr R a} : Set (unitizeRing R)) := by
  induction hr using NonUnitalSubring.closure_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact Subring.subset_closure rfl
  | zero =>
    rw [map_zero]
    exact zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | neg x _ hx =>
    rw [map_neg]
    exact neg_mem hx
  | mul x y _ _ hx hy =>
    rw [map_mul]
    exact mul_mem hx hy

/-- Every scalar element `Unitization.inl c` belongs to every unital subring of $R^1$. -/
theorem unitizeInl_mem_subring {R : Type u} [NonUnitalRing R]
    (S : Subring (unitizeRing R)) (c : ZMod (nonUnitalRingChar R)) :
    (Unitization.inl c : unitizeRing R) ∈ S := by
  have hcast : (Unitization.inl c : unitizeRing R) = ((ZMod.cast c : ℤ) : unitizeRing R) := by
    conv_lhs => rw [← ZMod.intCast_zmod_cast c]
    rw [← Unitization.inlRingHom_apply (R := ZMod (nonUnitalRingChar R)) (A := R), map_intCast]
  rw [hcast]
  exact intCast_mem S (ZMod.cast c)

/-- Characterization of membership in the unital subring of $R^1$ generated by `unitizeInr R a`. -/
theorem mem_subring_closure_unitizeInr_iff {R : Type u} [NonUnitalRing R]
    (a : R) (x : unitizeRing R) :
    x ∈ Subring.closure ({unitizeInr R a} : Set (unitizeRing R)) ↔
      x.snd ∈ NonUnitalSubring.closure ({a} : Set R) := by
  constructor
  · intro hx
    have hle : Subring.closure ({unitizeInr R a} : Set (unitizeRing R)) ≤
        unitizeExtensionSubring a := by
      refine Subring.closure_le.mpr (Set.singleton_subset_iff.mpr ?_)
      dsimp only [unitizeExtensionSubring, Set.mem_ofPred_eq]
      exact NonUnitalSubring.subset_closure rfl
    exact hle hx
  · intro hx
    rw [← Unitization.inl_fst_add_inr_snd_eq x]
    exact add_mem (unitizeInl_mem_subring _ x.fst) (unitizeInr_mem_subring_closure hx)

/-- Every element `y : R^1` generates the same unital subring as its $R$-component
`unitizeInr R y.snd`. -/
theorem subring_closure_eq_subring_closure_unitizeInr {R : Type u} [NonUnitalRing R]
    (y : unitizeRing R) :
    Subring.closure ({y} : Set (unitizeRing R)) =
      Subring.closure ({unitizeInr R y.snd} : Set (unitizeRing R)) := by
  apply le_antisymm
  · rw [Subring.closure_le, Set.singleton_subset_iff]
    refine Eq.subst (motive := fun z ↦ z ∈ Subring.closure ({unitizeInr R y.snd} :
      Set (unitizeRing R))) (Unitization.inl_fst_add_inr_snd_eq y) ?_
    exact add_mem (unitizeInl_mem_subring _ y.fst)
      (Subring.subset_closure (Set.mem_singleton (unitizeInr R y.snd)))
  · rw [Subring.closure_le, Set.singleton_subset_iff]
    have heq : (unitizeInr R y.snd : unitizeRing R) = y - Unitization.inl y.fst :=
      eq_sub_of_add_eq' (Unitization.inl_fst_add_inr_snd_eq y)
    rw [heq]
    exact sub_mem (Subring.subset_closure (Set.mem_singleton y)) (unitizeInl_mem_subring _ y.fst)

/-- Two elements `a, b : R` generate the same nonunital subring of `R` iff `unitizeInr R a` and
`unitizeInr R b` generate the same unital subring of $R^1$. -/
theorem nonUnitalClosure_eq_iff_subringClosure_unitizeInr_eq {R : Type u}
    [NonUnitalRing R] (a b : R) :
    NonUnitalSubring.closure ({a} : Set R) = NonUnitalSubring.closure ({b} : Set R) ↔
      Subring.closure ({unitizeInr R a} : Set (unitizeRing R)) =
        Subring.closure ({unitizeInr R b} : Set (unitizeRing R)) := by
  constructor
  · intro h
    ext x
    simp only [mem_subring_closure_unitizeInr_iff a, mem_subring_closure_unitizeInr_iff b, h]
  · intro h
    ext r
    have hr := SetLike.ext_iff.mp h (unitizeInr R r)
    rw [mem_subring_closure_unitizeInr_iff a, mem_subring_closure_unitizeInr_iff b] at hr
    exact hr

/-- The canonical graph isomorphism $\Lambda(R) \simeq \Lambda^1(R^1)$ sending $[a]$ to
$[i(a)]_1$. -/
noncomputable def compressedCommutingGraphIsoUnitize (R : Type u) [NonUnitalRing R] :
    compressedCommutingGraph R ≃ₗᵍ unitalCompressedCommutingGraph (unitizeRing R) where
  toEquiv :=
    { toFun := Quotient.map' (unitizeInr R) fun a b h ↦
        (nonUnitalClosure_eq_iff_subringClosure_unitizeInr_eq a b).mp h
      invFun := Quotient.map' (fun y : unitizeRing R ↦ y.snd) fun y₁ y₂ h ↦ by
        change NonUnitalSubring.closure ({y₁.snd} : Set R) =
          NonUnitalSubring.closure ({y₂.snd} : Set R)
        rw [nonUnitalClosure_eq_iff_subringClosure_unitizeInr_eq,
          ← subring_closure_eq_subring_closure_unitizeInr y₁,
          ← subring_closure_eq_subring_closure_unitizeInr y₂]
        exact h
      left_inv := fun v ↦ v.inductionOn fun _ ↦ rfl
      right_inv := fun w ↦ w.inductionOn fun y ↦ by
        change UnitalCompressedCommutingVertex.mk (unitizeInr R y.snd) =
          UnitalCompressedCommutingVertex.mk y
        rw [UnitalCompressedCommutingVertex.mk_eq_iff]
        exact (subring_closure_eq_subring_closure_unitizeInr y).symm }
  map_rel_iff' {u v} := u.inductionOn fun a ↦ v.inductionOn fun b ↦ by
    change Commute (unitizeInr R a) (unitizeInr R b) ↔ Commute a b
    simp only [commute_iff_eq, ← map_mul, (unitizeInr_injective R).eq_iff]

/-- Evaluation of `compressedCommutingGraphIsoUnitize R` on `mk a`. -/
@[simp]
theorem compressedCommutingGraphIsoUnitize_apply (R : Type u) [NonUnitalRing R] (a : R) :
    compressedCommutingGraphIsoUnitize R (.mk a) = .mk (unitizeInr R a) :=
  rfl

end Papers.arxiv_2411_07358
