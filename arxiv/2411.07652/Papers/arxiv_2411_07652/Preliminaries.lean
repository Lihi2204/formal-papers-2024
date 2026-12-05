module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ted Dobson, Gregory Robson, "On the BCI
   Problem", arXiv:2411.07652, https://arxiv.org/abs/2411.07652. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Cayley
public import PaperLib.Combinatorics.Digraph.Twin
public import PaperLib.GroupTheory.Holomorph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.GroupTheory.GroupAction.Blocks
public import TauCeti.GroupTheory.Perm.Centralizer

/-!
# Preliminaries: Cayley Digraphs, Haar Graphs, and Block Systems

This module formalizes Section 1 of Dobson and Robson ("On the BCI Problem", arXiv:2411.07652v1) in
standard Lean axioms: Cayley digraphs (`Digraph.cayley`), left regular translations
(`leftTrans`, `leftRegSubgroup`), Haar (bi-Cayley) graphs `haarGraph G S` on `ZMod 2 × G`, their
natural bipartition `haarPart` / `haarBipartition` and bipartition stabilizer
`haarBipartitionStab`, semiregular left translations `haarLeftRegSubgroup`, and permutation-group
transitive constituents (`transitiveConstituent`) and block-system quotients (`IsBlockSystem`,
`blockFixSubgroup`, `blockQuotientGroup`).
-/

@[expose] public section

namespace Papers.arxiv_2411_07652

open scoped Pointwise

/-! ### Section 1: Preliminaries -/

section Section1

/-- Bridge identifying the arc relation of `Digraph.cayley G S` with right multiplication by a
connection-set element `s ∈ S`. -/
theorem cayley_adj_iff_exists_mul (G : Type*) [Group G] (S : Set G) (x y : G) :
    (Digraph.cayley G S).Adj x y ↔ ∃ s ∈ S, y = x * s := by
  rw [Digraph.cayley_adj]
  exact ⟨fun h ↦ ⟨x⁻¹ * y, h, (mul_inv_cancel_left x y).symm⟩,
    by rintro ⟨s, hs, rfl⟩; simpa using hs⟩

/-- Left translation `x ↦ g * x` as a permutation of `G`. -/
def leftTrans {G : Type*} [Group G] (g : G) : Equiv.Perm G :=
  Equiv.mulLeft g

/-- Definitional unfolding of `leftTrans`. -/
lemma leftTrans_def {G : Type*} [Group G] (g : G) :
    leftTrans g = Equiv.mulLeft g := rfl

/-- Evaluation of `leftTrans g` on `x : G`. -/
@[simp, grind =]
theorem leftTrans_apply {G : Type*} [Group G] (g x : G) :
    leftTrans g x = g * x := rfl

/-- Evaluation of `(leftTrans g)⁻¹` on `x : G`. -/
@[simp, grind =]
theorem leftTrans_inv_apply {G : Type*} [Group G] (g x : G) :
    (leftTrans g)⁻¹ x = g⁻¹ * x := rfl

/-- The left regular permutation representation `G →* Equiv.Perm G`. -/
def leftRegHom (G : Type*) [Group G] : G →* Equiv.Perm G where
  toFun := leftTrans
  map_one' := Equiv.mulLeft_one
  map_mul' a b := Equiv.mulLeft_mul a b

/-- Definitional unfolding of `leftRegHom`. -/
lemma leftRegHom_def (G : Type*) [Group G] (g : G) :
    leftRegHom G g = leftTrans g := rfl

/-- Evaluation of `leftRegHom G g` on `x : G`. -/
@[simp, grind =]
theorem leftRegHom_apply {G : Type*} [Group G] (g x : G) :
    leftRegHom G g x = g * x := rfl

/-- The left regular representation `leftRegHom G` is injective. -/
theorem leftRegHom_injective (G : Type*) [Group G] :
    Function.Injective (leftRegHom G) := by
  intro a b hab
  simpa using Equiv.congr_fun hab 1

/-- The left regular subgroup `G_L ≤ Equiv.Perm G` consisting of all left translations of `G`. -/
def leftRegSubgroup (G : Type*) [Group G] : Subgroup (Equiv.Perm G) :=
  (leftRegHom G).range

/-- Definitional unfolding of `leftRegSubgroup`. -/
lemma leftRegSubgroup_def (G : Type*) [Group G] :
    leftRegSubgroup G = (leftRegHom G).range := rfl

/-- Membership in `leftRegSubgroup G`. -/
@[simp, grind =]
theorem mem_leftRegSubgroup_iff {G : Type*} [Group G] {σ : Equiv.Perm G} :
    σ ∈ leftRegSubgroup G ↔ ∃ g : G, leftTrans g = σ := Iff.rfl

/-- Agreement between `leftRegSubgroup G` and `Holomorph.leftRegSubgroup G`. -/
theorem leftRegSubgroup_eq_holomorph (G : Type*) [Group G] :
    leftRegSubgroup G = Holomorph.leftRegSubgroup G := by
  ext σ
  simp [leftTrans_def]

/-- Explicit multiplicative isomorphism `G ≃* leftRegSubgroup G`. -/
noncomputable def mulEquivLeftRegSubgroup (G : Type*) [Group G] :
    G ≃* leftRegSubgroup G :=
  MonoidHom.ofInjective (leftRegHom_injective G)

/-- The left regular subgroup `leftRegSubgroup G` is isomorphic as a group to `G`. -/
theorem nonempty_mulEquiv_leftRegSubgroup (G : Type*) [Group G] :
    Nonempty (G ≃* leftRegSubgroup G) :=
  ⟨mulEquivLeftRegSubgroup G⟩

/-- The left regular subgroup acts pretransitively on `G`. -/
theorem isPretransitive_leftRegSubgroup (G : Type*) [Group G] :
    MulAction.IsPretransitive (leftRegSubgroup G) G :=
  ⟨fun x y ↦ ⟨⟨leftTrans (y * x⁻¹), y * x⁻¹, rfl⟩, by
    change (y * x⁻¹) * x = y
    exact inv_mul_cancel_right y x⟩⟩

/-- Left regular translations are automorphisms of every Cayley digraph `Digraph.cayley G S`. -/
theorem leftRegSubgroup_le_cayley_aut (G : Type*) [Group G] (S : Set G) :
    leftRegSubgroup G ≤ (Digraph.Iso.toPermHom (Digraph.cayley G S)).range := by
  rintro _ ⟨g, rfl⟩
  exact ⟨Digraph.cayleyLeftMulIso G S g, rfl⟩

/-- The Haar graph (bi-Cayley graph) on `ZMod 2 × G` with connection set `S : Set G`, having
undirected edges between `(0, x)` and `(1, y)` whenever `x⁻¹ * y ∈ S`. -/
def haarGraph (G : Type*) [Group G] (S : Set G) : SimpleGraph (ZMod 2 × G) where
  Adj p q :=
    (p.1 = 0 ∧ q.1 = 1 ∧ p.2⁻¹ * q.2 ∈ S) ∨
      (p.1 = 1 ∧ q.1 = 0 ∧ q.2⁻¹ * p.2 ∈ S)
  symm.symm := by
    rintro ⟨i, x⟩ ⟨j, y⟩ (⟨h0, h1, hS⟩ | ⟨h1, h0, hS⟩)
    · exact Or.inr ⟨h1, h0, hS⟩
    · exact Or.inl ⟨h0, h1, hS⟩
  loopless.irrefl := by
    rintro ⟨i, x⟩ (⟨h0, h1, _⟩ | ⟨h1, h0, _⟩) <;>
      exact zero_ne_one (h0.symm.trans h1)

/-- Definitional unfolding of `haarGraph`. -/
lemma haarGraph_def (G : Type*) [Group G] (S : Set G) :
    (haarGraph G S).Adj = fun p q ↦
      (p.1 = 0 ∧ q.1 = 1 ∧ p.2⁻¹ * q.2 ∈ S) ∨
        (p.1 = 1 ∧ q.1 = 0 ∧ q.2⁻¹ * p.2 ∈ S) := rfl

/-- Adjacency characterization for `haarGraph G S`. -/
@[simp, grind =]
theorem haarGraph_adj {G : Type*} [Group G] (S : Set G) (p q : ZMod 2 × G) :
    (haarGraph G S).Adj p q ↔
      (p.1 = 0 ∧ q.1 = 1 ∧ p.2⁻¹ * q.2 ∈ S) ∨
        (p.1 = 1 ∧ q.1 = 0 ∧ q.2⁻¹ * p.2 ∈ S) := Iff.rfl

/-- Adjacency from `(0, x)` to `(1, y)` in `haarGraph G S`. -/
theorem haarGraph_adj_zero_one {G : Type*} [Group G] (S : Set G) (x y : G) :
    (haarGraph G S).Adj (0, x) (1, y) ↔ x⁻¹ * y ∈ S := by
  simp [zero_ne_one]

/-- Adjacency from `(1, x)` to `(0, y)` in `haarGraph G S`. -/
theorem haarGraph_adj_one_zero {G : Type*} [Group G] (S : Set G) (x y : G) :
    (haarGraph G S).Adj (1, x) (0, y) ↔ y⁻¹ * x ∈ S := by
  simp [one_ne_zero]

/-- Two vertices in the same fiber `{i} × G` are never adjacent in `haarGraph G S`. -/
theorem haarGraph_not_adj_same {G : Type*} [Group G] (S : Set G) (i : ZMod 2) (x y : G) :
    ¬ (haarGraph G S).Adj (i, x) (i, y) := by
  intro hadj
  rcases hadj with ⟨h0, h1, _⟩ | ⟨h1, h0, _⟩
  · exact zero_ne_one (h0.symm.trans h1)
  · exact one_ne_zero (h1.symm.trans h0)

/-- The Haar graph with empty connection set is `⊥`. -/
@[simp]
theorem haarGraph_empty (G : Type*) [Group G] :
    haarGraph G (∅ : Set G) = ⊥ := by
  ext p q
  simp only [haarGraph_adj, Set.mem_empty_iff_false, and_false, or_self, SimpleGraph.bot_adj]

/-- Monotonicity of `haarGraph G` with respect to connection-set inclusion. -/
@[gcongr, mono]
theorem haarGraph_mono (G : Type*) [Group G] :
    Monotone (haarGraph G) := by
  intro S T hST p q hpq
  rcases hpq with ⟨h1, h2, hS⟩ | ⟨h1, h2, hS⟩
  · exact Or.inl ⟨h1, h2, hST hS⟩
  · exact Or.inr ⟨h1, h2, hST hS⟩

/-- The `i`-th part `B_i = {i} × G` of the natural bipartition of `ZMod 2 × G`. -/
def haarPart (G : Type*) (i : ZMod 2) : Set (ZMod 2 × G) :=
  {p | p.1 = i}

/-- Definitional unfolding of `haarPart`. -/
lemma haarPart_def (G : Type*) (i : ZMod 2) :
    haarPart G i = {p | p.1 = i} := rfl

/-- Membership in `haarPart G i`. -/
@[simp, grind =]
theorem mem_haarPart_iff {G : Type*} {i : ZMod 2} {p : ZMod 2 × G} :
    p ∈ haarPart G i ↔ p.1 = i := Iff.rfl

/-- Disjointness of the two parts `haarPart G 0` and `haarPart G 1`. -/
theorem disjoint_haarPart_zero_one (G : Type*) :
    Disjoint (haarPart G 0) (haarPart G 1) := by
  rw [Set.disjoint_left]
  intro p h0 h1
  exact zero_ne_one (h0.symm.trans h1)

/-- The two parts `haarPart G 0` and `haarPart G 1` cover `ZMod 2 × G`. -/
theorem haarPart_zero_union_one (G : Type*) :
    haarPart G 0 ∪ haarPart G 1 = Set.univ := by
  ext ⟨i, x⟩
  fin_cases i
  · exact iff_of_true (Or.inl rfl) trivial
  · exact iff_of_true (Or.inr rfl) trivial

/-- The natural bipartition `ℬ = {B_0, B_1}` of `ZMod 2 × G`. -/
def haarBipartition (G : Type*) : Set (Set (ZMod 2 × G)) :=
  {haarPart G 0, haarPart G 1}

/-- Definitional unfolding of `haarBipartition`. -/
lemma haarBipartition_def (G : Type*) :
    haarBipartition G = {haarPart G 0, haarPart G 1} := rfl

/-- Membership in `haarBipartition G`. -/
@[simp, grind =]
theorem mem_haarBipartition_iff {G : Type*} {B : Set (ZMod 2 × G)} :
    B ∈ haarBipartition G ↔ B = haarPart G 0 ∨ B = haarPart G 1 := by
  simp [haarBipartition]

/-- Every Haar graph `haarGraph G S` is bipartite with respect to `haarPart G 0` and
`haarPart G 1`. -/
theorem haarGraph_isBipartiteWith (G : Type*) [Group G] (S : Set G) :
    (haarGraph G S).IsBipartiteWith (haarPart G 0) (haarPart G 1) where
  disjoint := disjoint_haarPart_zero_one G
  mem_of_adj _ _ h := by
    rcases h with ⟨h0, h1, _⟩ | ⟨h1, h0, _⟩
    · exact Or.inl ⟨h0, h1⟩
    · exact Or.inr ⟨h1, h0⟩

/-- Every Haar graph `haarGraph G S` is bipartite (`Colorable 2`). -/
theorem haarGraph_isBipartite (G : Type*) [Group G] (S : Set G) :
    (haarGraph G S).IsBipartite :=
  ⟨SimpleGraph.Coloring.mk (fun p ↦ if p.1 = 0 then 0 else 1) (by
    rintro ⟨i, x⟩ ⟨j, y⟩ (⟨h0, h1, _⟩ | ⟨h1, h0, _⟩)
    · rw [h0, h1]; decide
    · rw [h0, h1]; decide)⟩

/-- Faithful group homomorphism embedding `Γ ≃g Γ` into `Equiv.Perm V`. -/
def graphAutToPermHom {V : Type*} (Γ : SimpleGraph V) :
    (Γ ≃g Γ) →* Equiv.Perm V where
  toFun e := e.toEquiv
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Definitional unfolding of `graphAutToPermHom`. -/
lemma graphAutToPermHom_def {V : Type*} (Γ : SimpleGraph V) (e : Γ ≃g Γ) :
    graphAutToPermHom Γ e = e.toEquiv := rfl

/-- Evaluation of `graphAutToPermHom Γ e`. -/
@[simp, grind =]
theorem graphAutToPermHom_apply {V : Type*} (Γ : SimpleGraph V) (e : Γ ≃g Γ) (v : V) :
    graphAutToPermHom Γ e v = e v := rfl

/-- Injectivity of `graphAutToPermHom Γ`. -/
theorem graphAutToPermHom_injective {V : Type*} (Γ : SimpleGraph V) :
    Function.Injective (graphAutToPermHom Γ) :=
  fun _ _ h ↦ RelIso.ext fun v ↦ Equiv.congr_fun h v

/-- The subgroup `F` of automorphisms of `haarGraph G S` fixing both `haarPart G 0` and
`haarPart G 1` setwise. -/
def haarBipartitionStab (G : Type*) [Group G] (S : Set G) :
    Subgroup (haarGraph G S ≃g haarGraph G S) where
  carrier := {φ | (φ : ZMod 2 × G → ZMod 2 × G) '' haarPart G 0 = haarPart G 0 ∧
    (φ : ZMod 2 × G → ZMod 2 × G) '' haarPart G 1 = haarPart G 1}
  one_mem' := by simp
  mul_mem' {φ ψ} hφ hψ := by
    refine ⟨?_, ?_⟩
    · rw [RelIso.coe_mul, Set.image_comp, hψ.1, hφ.1]
    · rw [RelIso.coe_mul, Set.image_comp, hψ.2, hφ.2]
  inv_mem' {φ} hφ := by
    have hpre (i : ZMod 2) (hi : (φ : ZMod 2 × G → ZMod 2 × G) '' haarPart G i = haarPart G i) :
        ((φ⁻¹ : haarGraph G S ≃g haarGraph G S) : ZMod 2 × G → ZMod 2 × G) '' haarPart G i =
          haarPart G i := by
      ext p
      constructor
      · rintro ⟨q, hq, rfl⟩
        have hmem : q ∈ (φ : ZMod 2 × G → ZMod 2 × G) '' haarPart G i := by
          rw [hi]
          exact hq
        rcases hmem with ⟨r, hr, hrq⟩
        change (φ⁻¹ q).1 = i
        rw [← hrq, RelIso.inv_apply_self]
        exact hr
      · intro hp
        have hmem : φ p ∈ haarPart G i := by
          rw [← hi]
          exact ⟨p, hp, rfl⟩
        exact ⟨φ p, hmem, RelIso.inv_apply_self φ p⟩
    exact ⟨hpre 0 hφ.1, hpre 1 hφ.2⟩

/-- Membership in `haarBipartitionStab G S`. -/
@[simp, grind =]
theorem mem_haarBipartitionStab_iff {G : Type*} [Group G] {S : Set G}
    {φ : haarGraph G S ≃g haarGraph G S} :
    φ ∈ haarBipartitionStab G S ↔
      (φ : ZMod 2 × G → ZMod 2 × G) '' haarPart G 0 = haarPart G 0 ∧
        (φ : ZMod 2 × G → ZMod 2 × G) '' haarPart G 1 = haarPart G 1 := Iff.rfl

/-- Characterization of `haarBipartitionStab G S` via preservation of the `ZMod 2` coordinate. -/
theorem mem_haarBipartitionStab_iff_fst {G : Type*} [Group G] {S : Set G}
    {φ : haarGraph G S ≃g haarGraph G S} :
    φ ∈ haarBipartitionStab G S ↔ ∀ p : ZMod 2 × G, (φ p).1 = p.1 := by
  constructor
  · rintro ⟨h0, h1⟩ ⟨i, x⟩
    fin_cases i
    · have : φ (0, x) ∈ haarPart G 0 := h0 ▸ ⟨(0, x), rfl, rfl⟩
      exact this
    · have : φ (1, x) ∈ haarPart G 1 := h1 ▸ ⟨(1, x), rfl, rfl⟩
      exact this
  · intro h
    have himg (i : ZMod 2) : (φ : ZMod 2 × G → ZMod 2 × G) '' haarPart G i = haarPart G i := by
      ext p
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact (h q).trans hq
      · intro hp
        refine ⟨φ⁻¹ p, ?_, φ.apply_inv_self p⟩
        have := h (φ⁻¹ p)
        rw [φ.apply_inv_self] at this
        exact this.symm.trans hp
    exact ⟨himg 0, himg 1⟩

/-- Left translation `(i, x) ↦ (i, g * x)` lifted to `ZMod 2 × G`. -/
def haarLeftTrans {G : Type*} [Group G] (g : G) : Equiv.Perm (ZMod 2 × G) :=
  Equiv.prodCongr (Equiv.refl (ZMod 2)) (Equiv.mulLeft g)

/-- Definitional unfolding of `haarLeftTrans`. -/
lemma haarLeftTrans_def {G : Type*} [Group G] (g : G) :
    haarLeftTrans g = Equiv.prodCongr (Equiv.refl (ZMod 2)) (Equiv.mulLeft g) := rfl

/-- Evaluation of `haarLeftTrans g` on `(i, x)`. -/
@[simp, grind =]
theorem haarLeftTrans_apply {G : Type*} [Group G] (g : G) (p : ZMod 2 × G) :
    haarLeftTrans g p = (p.1, g * p.2) := rfl

/-- Evaluation of `(haarLeftTrans g)⁻¹` on `p`. -/
@[simp, grind =]
theorem haarLeftTrans_inv_apply {G : Type*} [Group G] (g : G) (p : ZMod 2 × G) :
    (haarLeftTrans g)⁻¹ p = (p.1, g⁻¹ * p.2) := rfl

/-- Group homomorphism `G →* Equiv.Perm (ZMod 2 × G)` sending `g` to `haarLeftTrans g`. -/
def haarLeftRegHom (G : Type*) [Group G] : G →* Equiv.Perm (ZMod 2 × G) where
  toFun := haarLeftTrans
  map_one' := by ext ⟨i, x⟩ <;> simp
  map_mul' a b := by ext ⟨i, x⟩ <;> simp [mul_assoc]

/-- Definitional unfolding of `haarLeftRegHom`. -/
lemma haarLeftRegHom_def (G : Type*) [Group G] (g : G) :
    haarLeftRegHom G g = haarLeftTrans g := rfl

/-- Evaluation of `haarLeftRegHom G g`. -/
@[simp, grind =]
theorem haarLeftRegHom_apply {G : Type*} [Group G] (g : G) (p : ZMod 2 × G) :
    haarLeftRegHom G g p = (p.1, g * p.2) := rfl

/-- Injectivity of `haarLeftRegHom G`. -/
theorem haarLeftRegHom_injective (G : Type*) [Group G] :
    Function.Injective (haarLeftRegHom G) := by
  intro a b hab
  have h := Equiv.congr_fun hab (0, 1)
  simpa using congrArg Prod.snd h

/-- The semiregular left-translation subgroup `\widehat{G}_L ≤ Equiv.Perm (ZMod 2 × G)`. -/
def haarLeftRegSubgroup (G : Type*) [Group G] : Subgroup (Equiv.Perm (ZMod 2 × G)) :=
  (haarLeftRegHom G).range

/-- Definitional unfolding of `haarLeftRegSubgroup`. -/
lemma haarLeftRegSubgroup_def (G : Type*) [Group G] :
    haarLeftRegSubgroup G = (haarLeftRegHom G).range := rfl

/-- Membership in `haarLeftRegSubgroup G`. -/
@[simp, grind =]
theorem mem_haarLeftRegSubgroup_iff {G : Type*} [Group G] {φ : Equiv.Perm (ZMod 2 × G)} :
    φ ∈ haarLeftRegSubgroup G ↔ ∃ g : G, haarLeftTrans g = φ := Iff.rfl

/-- Explicit group isomorphism `G ≃* haarLeftRegSubgroup G`. -/
noncomputable def mulEquivHaarLeftRegSubgroup (G : Type*) [Group G] :
    G ≃* haarLeftRegSubgroup G :=
  MonoidHom.ofInjective (haarLeftRegHom_injective G)

/-- Left translation `haarLeftTrans g` as a graph automorphism of `haarGraph G S`. -/
def haarLeftTransAut (G : Type*) [Group G] (S : Set G) (g : G) :
    haarGraph G S ≃g haarGraph G S where
  toEquiv := haarLeftTrans g
  map_rel_iff' := by
    rintro ⟨i, x⟩ ⟨j, y⟩
    simp [mul_assoc]

/-- Evaluation of `haarLeftTransAut G S g`. -/
@[simp, grind =]
theorem haarLeftTransAut_apply {G : Type*} [Group G] (S : Set G) (g : G) (p : ZMod 2 × G) :
    haarLeftTransAut G S g p = (p.1, g * p.2) := rfl

/-- Every `haarLeftTrans g` underlies an automorphism of `haarGraph G S`. -/
theorem haarLeftTrans_isHaarAut (G : Type*) [Group G] (S : Set G) (g : G) :
    ∃ e : haarGraph G S ≃g haarGraph G S, e.toEquiv = haarLeftTrans g :=
  ⟨haarLeftTransAut G S g, rfl⟩

/-- The orbit of `(i, x)` under `haarLeftRegSubgroup G` is `haarPart G i`. -/
@[simp]
theorem orbit_haarLeftRegSubgroup (G : Type*) [Group G] (i : ZMod 2) (x : G) :
    MulAction.orbit (haarLeftRegSubgroup G) (i, x) = haarPart G i := by
  ext ⟨j, y⟩
  simp only [MulAction.mem_orbit_iff, Subtype.exists, mem_haarLeftRegSubgroup_iff, mem_haarPart_iff]
  constructor
  · rintro ⟨φ, ⟨g, rfl⟩, hg⟩
    have h1 : i = j := congrArg Prod.fst hg
    exact h1.symm
  · intro hji
    subst hji
    refine ⟨haarLeftTrans (y * x⁻¹), ⟨y * x⁻¹, rfl⟩, ?_⟩
    change (j, (y * x⁻¹) * x) = (j, y)
    rw [inv_mul_cancel_right]

/-- The set of orbits of `haarLeftRegSubgroup G` on `ZMod 2 × G` is precisely the natural
bipartition `haarBipartition G = {haarPart G 0, haarPart G 1}`. -/
theorem haarLeftRegSubgroup_orbits (G : Type*) [Group G] :
    Set.range (MulAction.orbit (haarLeftRegSubgroup G)) = haarBipartition G := by
  ext B
  simp only [Set.mem_range, Prod.exists, orbit_haarLeftRegSubgroup, mem_haarBipartition_iff]
  constructor
  · rintro ⟨i, _, rfl⟩
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨0, 1, rfl⟩
    · exact ⟨1, 1, rfl⟩

/-! ### Permutation-Group Constituents and Block Systems -/

/-- Restriction homomorphism `H →* Equiv.Perm O` induced on an `H`-invariant subset `O : Set X`. -/
def restrictPermHom {X : Type*} (H : Subgroup (Equiv.Perm X)) (O : Set X)
    (hO : ∀ g ∈ H, (g : X → X) '' O = O) : H →* Equiv.Perm O where
  toFun g := g.1.subtypePerm fun x ↦ by
    constructor
    · intro hgx
      have hinv := hO (g.1⁻¹) (H.inv_mem g.2)
      have hx : (g.1⁻¹ : Equiv.Perm X) (g.1 x) ∈ O := hinv ▸ ⟨g.1 x, hgx, rfl⟩
      simpa using hx
    · intro hx
      exact hO g.1 g.2 ▸ ⟨x, hx, rfl⟩
  map_one' := by ext x; rfl
  map_mul' f g := by ext x; rfl

/-- Evaluation of `restrictPermHom H O hO g` on `x : O`. -/
@[simp, grind =]
theorem restrictPermHom_apply_coe {X : Type*} {H : Subgroup (Equiv.Perm X)} {O : Set X}
    (hO : ∀ g ∈ H, (g : X → X) '' O = O) (g : H) (x : O) :
    ((restrictPermHom H O hO g x : O) : X) = g.1 x := rfl

/-- Every orbit `MulAction.orbit H x` of `H ≤ Equiv.Perm X` is `H`-invariant under set images. -/
theorem orbit_image_eq {X : Type*} (H : Subgroup (Equiv.Perm X)) (x : X) :
    ∀ g ∈ H, (g : X → X) '' MulAction.orbit H x = MulAction.orbit H x := by
  intro g hg
  ext y
  constructor
  · rintro ⟨z, ⟨k, rfl⟩, rfl⟩
    exact ⟨⟨g, hg⟩ * k, rfl⟩
  · rintro ⟨k, rfl⟩
    refine ⟨(g⁻¹ : Equiv.Perm X) (k • x), ⟨⟨g⁻¹, H.inv_mem hg⟩ * k, rfl⟩, ?_⟩
    simp

/-- The transitive constituent homomorphism `H →* Equiv.Perm (MulAction.orbit H x)` restricting `H`
to its orbit on `x`. -/
def transitiveConstituentHom {X : Type*} (H : Subgroup (Equiv.Perm X)) (x : X) :
    H →* Equiv.Perm (MulAction.orbit H x) :=
  restrictPermHom H (MulAction.orbit H x) (orbit_image_eq H x)

/-- Evaluation of `transitiveConstituentHom H x g`. -/
@[simp, grind =]
theorem transitiveConstituentHom_apply_coe {X : Type*} (H : Subgroup (Equiv.Perm X)) (x : X)
    (g : H) (y : MulAction.orbit H x) :
    ((transitiveConstituentHom H x g y : MulAction.orbit H x) : X) = g.1 y.1 := rfl

/-- The transitive constituent `H^O ≤ Equiv.Perm (MulAction.orbit H x)` of `H` on the orbit of
`x`. -/
def transitiveConstituent {X : Type*} (H : Subgroup (Equiv.Perm X)) (x : X) :
    Subgroup (Equiv.Perm (MulAction.orbit H x)) :=
  (transitiveConstituentHom H x).range

/-- Definitional unfolding of `transitiveConstituent`. -/
lemma transitiveConstituent_def {X : Type*} (H : Subgroup (Equiv.Perm X)) (x : X) :
    transitiveConstituent H x = (transitiveConstituentHom H x).range := rfl

/-- The transitive constituent `transitiveConstituent H x` acts pretransitively on the orbit of
`x`. -/
theorem isPretransitive_transitiveConstituent {X : Type*} (H : Subgroup (Equiv.Perm X)) (x : X) :
    MulAction.IsPretransitive (transitiveConstituent H x) (MulAction.orbit H x) where
  exists_smul_eq := by
    rintro ⟨y, g₁, rfl⟩ ⟨z, g₂, rfl⟩
    refine ⟨⟨transitiveConstituentHom H x (g₂ * g₁⁻¹), g₂ * g₁⁻¹, rfl⟩, ?_⟩
    apply Subtype.ext
    change ((g₂ * g₁⁻¹ : H).1) ((g₁ : H) • x) = (g₂ : H) • x
    change ((g₂ * g₁⁻¹ : H) * g₁) • x = g₂ • x
    simp

/-- A family `C : Set (Set X)` is a block system of `H ≤ Equiv.Perm X` if it is the `H`-orbit
`{g • B | g : H}` of a nonempty `H`-block `B`. -/
def IsBlockSystem {X : Type*} (H : Subgroup (Equiv.Perm X)) (C : Set (Set X)) : Prop :=
  ∃ B : Set X, MulAction.IsBlock H B ∧ B.Nonempty ∧ C = Set.range fun g : H ↦ g • B

/-- Definitional unfolding of `IsBlockSystem`. -/
lemma isBlockSystem_def {X : Type*} (H : Subgroup (Equiv.Perm X)) (C : Set (Set X)) :
    IsBlockSystem H C =
      ∃ B : Set X, MulAction.IsBlock H B ∧ B.Nonempty ∧ C = Set.range fun g : H ↦ g • B := rfl

/-- Under a pretransitive action of `H` on `X`, every `IsBlockSystem H C` forms a partition of `X`
into `H`-blocks (`MulAction.IsBlockSystem H C`). -/
theorem IsBlockSystem.toMulActionIsBlockSystem {X : Type*} {H : Subgroup (Equiv.Perm X)}
    [MulAction.IsPretransitive H X] {C : Set (Set X)} (hC : IsBlockSystem H C) :
    MulAction.IsBlockSystem H C := by
  rcases hC with ⟨B, hB, hne, rfl⟩
  exact hB.isBlockSystem hne

/-- Every member of a block system `C` is closed under setwise translation by `H`. -/
theorem IsBlockSystem.smul_mem {X : Type*} {H : Subgroup (Equiv.Perm X)} {C : Set (Set X)}
    (hC : IsBlockSystem H C) (g : H) {D : Set X} (hD : D ∈ C) :
    (g : Equiv.Perm X) '' D ∈ C := by
  rcases hC with ⟨B, _, _, rfl⟩
  rcases hD with ⟨k, rfl⟩
  refine ⟨g * k, ?_⟩
  change (g * k) • B = (g.1 : X → X) '' (k • B)
  rw [mul_smul]
  rfl

/-- The block-fixing subgroup `\mathrm{fix}_H(C) ≤ H` of elements fixing every block `D ∈ C`
setwise. -/
def blockFixSubgroup {X : Type*} (H : Subgroup (Equiv.Perm X)) (C : Set (Set X)) :
    Subgroup H where
  carrier := {g | ∀ D ∈ C, (g.1 : X → X) '' D = D}
  one_mem' _ _ := by simp
  mul_mem' {f g} hf hg D hD := by
    rw [Subgroup.coe_mul, Equiv.Perm.coe_mul, Set.image_comp, hg D hD, hf D hD]
  inv_mem' {g} hg D hD := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy' : y ∈ (g.1 : X → X) '' D := (hg D hD).symm ▸ hy
      rcases hy' with ⟨z, hz, rfl⟩
      simpa using hz
    · intro hx
      exact ⟨g.1 x, (hg D hD) ▸ ⟨x, hx, rfl⟩, by simp⟩

/-- Membership in `blockFixSubgroup H C`. -/
@[simp, grind =]
theorem mem_blockFixSubgroup_iff {X : Type*} {H : Subgroup (Equiv.Perm X)} {C : Set (Set X)}
    {g : H} :
    g ∈ blockFixSubgroup H C ↔ ∀ D ∈ C, (g.1 : X → X) '' D = D := Iff.rfl

/-- Induced permutation homomorphism `H →* Equiv.Perm C` on a block system `C`. -/
def blockQuotientHom {X : Type*} (H : Subgroup (Equiv.Perm X)) (C : Set (Set X))
    (hC : IsBlockSystem H C) : H →* Equiv.Perm C where
  toFun g :=
    { toFun := fun D ↦ ⟨(g.1 : X → X) '' D.1, hC.smul_mem g D.2⟩
      invFun := fun D ↦ ⟨((g⁻¹ : H).1 : X → X) '' D.1, hC.smul_mem g⁻¹ D.2⟩
      left_inv := fun D ↦ Subtype.ext <| by
        change ((g.1⁻¹ : Equiv.Perm X) : X → X) '' ((g.1 : X → X) '' D.1) = D.1
        rw [← Set.image_comp]
        simp
      right_inv := fun D ↦ Subtype.ext <| by
        change (g.1 : X → X) '' (((g.1⁻¹ : Equiv.Perm X) : X → X) '' D.1) = D.1
        rw [← Set.image_comp]
        simp }
  map_one' := by ext D x; simp
  map_mul' f g := by ext D x; simp [Set.image_comp]

/-- Evaluation of `blockQuotientHom H C hC g` on `D : C`. -/
@[simp, grind =]
theorem blockQuotientHom_apply_coe {X : Type*} {H : Subgroup (Equiv.Perm X)} {C : Set (Set X)}
    (hC : IsBlockSystem H C) (g : H) (D : C) :
    ((blockQuotientHom H C hC g D : C) : Set X) = (g.1 : X → X) '' D.1 := rfl

/-- The kernel of `blockQuotientHom H C hC` is precisely `blockFixSubgroup H C`. -/
@[simp]
theorem ker_blockQuotientHom {X : Type*} {H : Subgroup (Equiv.Perm X)} {C : Set (Set X)}
    (hC : IsBlockSystem H C) :
    (blockQuotientHom H C hC).ker = blockFixSubgroup H C := by
  ext g
  simp [MonoidHom.mem_ker, Equiv.ext_iff, Subtype.ext_iff]

/-- The quotient permutation group `H / C ≤ Equiv.Perm C` induced by `H` on a block system `C`. -/
def blockQuotientGroup {X : Type*} (H : Subgroup (Equiv.Perm X)) (C : Set (Set X))
    (hC : IsBlockSystem H C) : Subgroup (Equiv.Perm C) :=
  (blockQuotientHom H C hC).range

/-- Definitional unfolding of `blockQuotientGroup`. -/
lemma blockQuotientGroup_def {X : Type*} (H : Subgroup (Equiv.Perm X)) (C : Set (Set X))
    (hC : IsBlockSystem H C) :
    blockQuotientGroup H C hC = (blockQuotientHom H C hC).range := rfl

end Section1

end Papers.arxiv_2411_07652
