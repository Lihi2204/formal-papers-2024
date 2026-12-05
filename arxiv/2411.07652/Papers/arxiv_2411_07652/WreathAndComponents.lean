module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ted Dobson, Gregory Robson, "On the BCI
   Problem", arXiv:2411.07652, https://arxiv.org/abs/2411.07652. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07652.CombinatorialCI
public import Papers.arxiv_2411_07652.TwinWreath

import Mathlib.Data.Finite.Perm
import Mathlib.GroupTheory.OrderOfElement

/-!
# Wreath Products, Permutation Representations, and Cayley Semidirect Subgroups

This module develops the permutation-group and wreath-product infrastructure used in Section 4 of
Dobson and Robson ("On the BCI Problem", arXiv:2411.07652v1) under standard Lean axioms:

1. **Graph and permutation wreath products**:
   `graphWreath`, `permWreathSubgroup`, `wreathPerm`, `permWreathSubgroupEquiv`, and the
   cardinality formula `natCard_permWreathSubgroup`.
2. **Automorphism subgroups and wreath decompositions**:
   `graphAutPermSubgroup`, `digraphAutPermSubgroup`, the twin-wreath decomposition
   `graphAutPermSubgroup_lexProd_bot`, and the component-wreath decomposition
   `graphAutPermSubgroup_bot_lexProd`.
3. **Equivalent permutation representations and Cayley semidirect subgroups**:
   `AreEquivPermRep`, `haarStabAction`, `haarPartEquiv`, `haarStabPartAction`,
   `injective_haarStabAction_zero_iff_one`, `haarLiftCayleyAutSubgroup`,
   `haarCayleySemidirectSubgroup`, `natCard_haarCayleySemidirectSubgroup`, and
   `IsCayleySemidirectAut`.
4. **Disconnected Haar component wreath decomposition**:
   `haarComponentCosetEquiv`, `haarGraphSubsetIsoWreath`, `haarGraphDisconnectedIsoWreath`, and
   `haarGraph_disconnected_wreath_components`.

## Main declarations

* `Papers.«arxiv-2411.07652».graphWreath`,
  `Papers.«arxiv-2411.07652».permWreathSubgroup`,
  `Papers.«arxiv-2411.07652».graphAutPermSubgroup`,
  `Papers.«arxiv-2411.07652».digraphAutPermSubgroup`,
  `Papers.«arxiv-2411.07652».graphAutPermSubgroup_lexProd_bot`,
  `Papers.«arxiv-2411.07652».graphAutPermSubgroup_bot_lexProd`
* `Papers.«arxiv-2411.07652».AreEquivPermRep`,
  `Papers.«arxiv-2411.07652».haarStabAction`,
  `Papers.«arxiv-2411.07652».haarLiftCayleyAutSubgroup`,
  `Papers.«arxiv-2411.07652».haarCayleySemidirectSubgroup`,
  `Papers.«arxiv-2411.07652».IsCayleySemidirectAut`
* `Papers.«arxiv-2411.07652».haarComponentCosetEquiv`,
  `Papers.«arxiv-2411.07652».haarGraphSubsetIsoWreath`,
  `Papers.«arxiv-2411.07652».haarGraphDisconnectedIsoWreath`,
  `Papers.«arxiv-2411.07652».haarGraph_disconnected_wreath_components`

## Source correspondence

* `main.tex` (arXiv:2411.07652v1):
  * Section 4, Definitions 4.1–4.4 (L721–738): `graphWreath`, `permWreathSubgroup`,
    `AreEquivPermRep`, `haarStabAction`, `haarCayleySemidirectSubgroup`, `IsCayleySemidirectAut`.
  * Section 4, Lemma 4.21 (`\label{wreath components}`, L1038–1044):
    `haarGraphDisconnectedIsoWreath`, `haarGraph_disconnected_wreath_components`.

## Formalization notes

None (see `DobsonClassification.lean` for Section 4 Theorem 4.5 and Lemma 4.7 errata).
-/

@[expose] public section

namespace Papers.arxiv_2411_07652

open scoped Pointwise Papers.arxiv_2411_07652

lemma zmodTwo_cases (i : ZMod 2) : i = 0 ∨ i = 1 := by
  revert i; decide

lemma zmodTwo_add_one_add_one (i : ZMod 2) : i + 1 + 1 = i := by
  rcases zmodTwo_cases i with rfl | rfl <;> decide

lemma zmodTwo_eq_add_one_of_ne {i j : ZMod 2} (h : i ≠ j) : i = j + 1 := by
  rcases zmodTwo_cases i with rfl | rfl <;> rcases zmodTwo_cases j with rfl | rfl
  · exact (h rfl).elim
  · decide
  · decide
  · exact (h rfl).elim

/-! ### 1. Wreath Products, Permutation Representations, and Cayley Semidirect Subgroups -/

section WreathAndSemidirect

/-- The wreath (lexicographic) product `Γ₁ ≀ Γ₂` of two simple graphs `Γ₁` and `Γ₂` on
`V₁ × V₂`. -/
def graphWreath {V₁ V₂ : Type*} (Γ₁ : SimpleGraph V₁) (Γ₂ : SimpleGraph V₂) :
    SimpleGraph (V₁ × V₂) :=
  Γ₁.lexProd Γ₂

/-- Definitional unfolding of `graphWreath`. -/
lemma graphWreath_def {V₁ V₂ : Type*} (Γ₁ : SimpleGraph V₁) (Γ₂ : SimpleGraph V₂) :
    graphWreath Γ₁ Γ₂ = Γ₁.lexProd Γ₂ := rfl

/-- Adjacency in `graphWreath Γ₁ Γ₂`: either equal first coordinates and adjacent second
coordinates in `Γ₂`, or adjacent first coordinates in `Γ₁`. -/
@[simp, grind =]
theorem graphWreath_adj {V₁ V₂ : Type*} (Γ₁ : SimpleGraph V₁) (Γ₂ : SimpleGraph V₂)
    (p q : V₁ × V₂) :
    (graphWreath Γ₁ Γ₂).Adj p q ↔ (p.1 = q.1 ∧ Γ₂.Adj p.2 q.2) ∨ Γ₁.Adj p.1 q.1 := by
  rw [graphWreath_def, SimpleGraph.lexProd_adj, or_comm]

/-- The permutation wreath product `G ≀ H ≤ Equiv.Perm (X × Y)` of `G ≤ Equiv.Perm X` and
`H ≤ Equiv.Perm Y`, consisting of permutations `(x, y) ↦ (g x, h x y)` with `g ∈ G` and
`∀ x, h x ∈ H`. -/
def permWreathSubgroup {X Y : Type*} (G : Subgroup (Equiv.Perm X))
    (H : Subgroup (Equiv.Perm Y)) : Subgroup (Equiv.Perm (X × Y)) where
  carrier := {φ | ∃ (g : Equiv.Perm X) (h : X → Equiv.Perm Y),
    g ∈ G ∧ (∀ x, h x ∈ H) ∧ ∀ p : X × Y, φ p = (g p.1, h p.1 p.2)}
  one_mem' := ⟨1, fun _ ↦ 1, G.one_mem, fun _ ↦ H.one_mem, fun _ ↦ rfl⟩
  mul_mem' := by
    rintro φ₁ φ₂ ⟨g₁, h₁, hg₁, hh₁, hφ₁⟩ ⟨g₂, h₂, hg₂, hh₂, hφ₂⟩
    refine ⟨g₁ * g₂, fun x ↦ h₁ (g₂ x) * h₂ x, G.mul_mem hg₁ hg₂,
      fun x ↦ H.mul_mem (hh₁ (g₂ x)) (hh₂ x), fun p ↦ ?_⟩
    change φ₁ (φ₂ p) = _
    rw [hφ₂ p, hφ₁]
    rfl
  inv_mem' := by
    rintro φ ⟨g, h, hg, hh, hφ⟩
    refine ⟨g⁻¹, fun x ↦ (h (g⁻¹ x))⁻¹, G.inv_mem hg,
      fun x ↦ H.inv_mem (hh (g⁻¹ x)), fun p ↦ ?_⟩
    apply φ.injective
    have h1 : φ (φ⁻¹ p) = p := φ.apply_symm_apply p
    rw [h1, hφ]
    refine Prod.ext (g.apply_symm_apply p.1).symm ?_
    change p.2 = (h (g⁻¹ p.1, (h (g⁻¹ p.1))⁻¹ p.2).1) ((h (g⁻¹ p.1))⁻¹ p.2)
    have hg_eq : (g⁻¹ p.1, (h (g⁻¹ p.1))⁻¹ p.2).1 = g⁻¹ p.1 := rfl
    rw [hg_eq]
    exact ((h (g⁻¹ p.1)).apply_symm_apply p.2).symm

/-- Definitional unfolding of the carrier of `permWreathSubgroup`. -/
lemma permWreathSubgroup_def {X Y : Type*} (G : Subgroup (Equiv.Perm X))
    (H : Subgroup (Equiv.Perm Y)) :
    (permWreathSubgroup G H : Set (Equiv.Perm (X × Y))) =
      {φ | ∃ (g : Equiv.Perm X) (h : X → Equiv.Perm Y),
        g ∈ G ∧ (∀ x, h x ∈ H) ∧ ∀ p : X × Y, φ p = (g p.1, h p.1 p.2)} := rfl

/-- Membership characterization for `permWreathSubgroup`. -/
@[simp, grind =]
theorem mem_permWreathSubgroup_iff {X Y : Type*} {G : Subgroup (Equiv.Perm X)}
    {H : Subgroup (Equiv.Perm Y)} {φ : Equiv.Perm (X × Y)} :
    φ ∈ permWreathSubgroup G H ↔
      ∃ (g : Equiv.Perm X) (h : X → Equiv.Perm Y),
        g ∈ G ∧ (∀ x, h x ∈ H) ∧ ∀ p : X × Y, φ p = (g p.1, h p.1 p.2) := Iff.rfl

/-- Explicit permutation `(x, y) ↦ (g x, h x y)` constructed from `g : Equiv.Perm X` and
`h : X → Equiv.Perm Y`. -/
def wreathPerm {X Y : Type*} (g : Equiv.Perm X) (h : X → Equiv.Perm Y) :
    Equiv.Perm (X × Y) where
  toFun p := (g p.1, h p.1 p.2)
  invFun q := (g.symm q.1, (h (g.symm q.1)).symm q.2)
  left_inv := fun ⟨x, y⟩ ↦ by simp
  right_inv := fun ⟨x, y⟩ ↦ by simp

/-- Evaluation of `wreathPerm`. -/
@[simp, grind =]
theorem wreathPerm_apply {X Y : Type*} (g : Equiv.Perm X) (h : X → Equiv.Perm Y) (p : X × Y) :
    wreathPerm g h p = (g p.1, h p.1 p.2) := rfl

/-- When `Y` is nonempty, `permWreathSubgroup G H` is in bijection with `G × (X → H)`. -/
noncomputable def permWreathSubgroupEquiv {X Y : Type*} [Nonempty Y]
    (G : Subgroup (Equiv.Perm X)) (H : Subgroup (Equiv.Perm Y)) :
    permWreathSubgroup G H ≃ G × (X → H) where
  toFun φ :=
    ⟨⟨Classical.choose φ.2, (Classical.choose_spec (Classical.choose_spec φ.2)).1⟩,
      fun x ↦ ⟨Classical.choose (Classical.choose_spec φ.2) x,
        (Classical.choose_spec (Classical.choose_spec φ.2)).2.1 x⟩⟩
  invFun p :=
    ⟨wreathPerm p.1.1 (fun x ↦ (p.2 x).1),
      ⟨p.1.1, fun x ↦ (p.2 x).1, p.1.2, fun x ↦ (p.2 x).2, fun _ ↦ rfl⟩⟩
  left_inv φ := by
    obtain ⟨g, h, hg, hh, hφ⟩ := φ.2
    apply Subtype.ext
    ext ⟨x, y⟩
    · have hspec := (Classical.choose_spec (Classical.choose_spec φ.2)).2.2 (x, y)
      exact hspec.symm ▸ rfl
    · have hspec := (Classical.choose_spec (Classical.choose_spec φ.2)).2.2 (x, y)
      exact hspec.symm ▸ rfl
  right_inv p := by
    rcases p with ⟨⟨g, hg⟩, h⟩
    let φ : permWreathSubgroup G H :=
      ⟨wreathPerm g (fun x ↦ (h x).1), ⟨g, fun x ↦ (h x).1, hg, fun x ↦ (h x).2, fun _ ↦ rfl⟩⟩
    obtain ⟨y₀⟩ := ‹Nonempty Y›
    have hspec := (Classical.choose_spec (Classical.choose_spec φ.2)).2.2
    refine Prod.ext (Subtype.ext (Equiv.ext fun x ↦ ?_))
      (funext fun x ↦ Subtype.ext (Equiv.ext fun y ↦ ?_))
    · exact congrArg Prod.fst (hspec (x, y₀)).symm
    · exact congrArg Prod.snd (hspec (x, y)).symm

/-- Cardinality formula `|G ≀ H| = |G| * |H|^|X|` when `Y` is nonempty and `X` is finite. -/
theorem natCard_permWreathSubgroup {X Y : Type*} [Nonempty Y] [Finite X]
    (G : Subgroup (Equiv.Perm X)) (H : Subgroup (Equiv.Perm Y)) :
    Nat.card (permWreathSubgroup G H) = Nat.card G * Nat.card H ^ Nat.card X := by
  rw [Nat.card_congr (permWreathSubgroupEquiv G H), Nat.card_prod, Nat.card_fun]

/-- The automorphism subgroup `\mathrm{Aut}(Γ) ≤ Equiv.Perm V` of a simple graph `Γ`. -/
def graphAutPermSubgroup {V : Type*} (Γ : SimpleGraph V) : Subgroup (Equiv.Perm V) :=
  (graphAutToPermHom Γ).range

/-- Definitional unfolding of `graphAutPermSubgroup`. -/
lemma graphAutPermSubgroup_def {V : Type*} (Γ : SimpleGraph V) :
    graphAutPermSubgroup Γ = (graphAutToPermHom Γ).range := rfl

/-- Membership in `graphAutPermSubgroup Γ`. -/
@[simp, grind =]
theorem mem_graphAutPermSubgroup_iff {V : Type*} {Γ : SimpleGraph V} {σ : Equiv.Perm V} :
    σ ∈ graphAutPermSubgroup Γ ↔ ∃ e : Γ ≃g Γ, e.toEquiv = σ := Iff.rfl

/-- Agreement between `graphAutPermSubgroup Γ` and `objAutSubgroup Γ`. -/
theorem graphAutPermSubgroup_eq_objAutSubgroup {V : Type*} (Γ : SimpleGraph V) :
    graphAutPermSubgroup Γ = objAutSubgroup Γ := by
  ext σ
  exact (mem_objAutSubgroup_simpleGraph_iff Γ σ).symm

/-- Characterization of `graphAutPermSubgroup Γ` via `permMapGraph σ Γ = Γ`. -/
theorem mem_graphAutPermSubgroup_iff_permMapGraph {V : Type*} (Γ : SimpleGraph V)
    (σ : Equiv.Perm V) :
    σ ∈ graphAutPermSubgroup Γ ↔ permMapGraph σ Γ = Γ :=
  (permMapGraph_eq_self_iff σ Γ).symm

/-- Conjugation formula `\mathrm{Aut}(φ(Γ)) = φ \mathrm{Aut}(Γ) φ⁻¹`. -/
theorem graphAutPermSubgroup_permMapGraph {V : Type*} (φ : Equiv.Perm V) (Γ : SimpleGraph V) :
    graphAutPermSubgroup (permMapGraph φ Γ) =
      (graphAutPermSubgroup Γ).map (MulAut.conj φ).toMonoidHom := by
  rw [graphAutPermSubgroup_eq_objAutSubgroup, graphAutPermSubgroup_eq_objAutSubgroup,
    ← perm_smul_simpleGraph, objAutSubgroup_smul]

/-- Transport of `graphAutPermSubgroup` along a graph isomorphism `e : Γ₁ ≃g Γ₂`. -/
theorem graphAutPermSubgroup_eq_map_of_iso {V₁ V₂ : Type*} {Γ₁ : SimpleGraph V₁}
    {Γ₂ : SimpleGraph V₂} (e : Γ₁ ≃g Γ₂) :
    graphAutPermSubgroup Γ₁ =
      (graphAutPermSubgroup Γ₂).map (Equiv.permCongrHom e.toEquiv.symm).toMonoidHom := by
  ext σ
  simp only [mem_graphAutPermSubgroup_iff, Subgroup.mem_map, MulEquiv.coe_toMonoidHom,
    Equiv.permCongrHom_coe]
  constructor
  · rintro ⟨f, rfl⟩
    refine ⟨e.toEquiv.permCongr f.toEquiv, ⟨(e.symm.trans f).trans e, ?_⟩, ?_⟩
    · ext v; rfl
    · ext v
      change e.symm (e (f (e.symm (e v)))) = f v
      simp
  · rintro ⟨τ, ⟨g, rfl⟩, rfl⟩
    refine ⟨(e.trans g).trans e.symm, ?_⟩
    ext v; rfl

/-- The automorphism subgroup `\mathrm{Aut}(D) ≤ Equiv.Perm V` of a digraph `D`. -/
def digraphAutPermSubgroup {V : Type*} (D : Digraph V) : Subgroup (Equiv.Perm V) :=
  objAutSubgroup D

/-- Definitional unfolding of `digraphAutPermSubgroup`. -/
lemma digraphAutPermSubgroup_def {V : Type*} (D : Digraph V) :
    digraphAutPermSubgroup D = objAutSubgroup D := rfl

/-- Membership in `digraphAutPermSubgroup D` via `permMapDigraph σ D = D`. -/
@[simp, grind =]
theorem mem_digraphAutPermSubgroup_iff {V : Type*} {D : Digraph V} {σ : Equiv.Perm V} :
    σ ∈ digraphAutPermSubgroup D ↔ permMapDigraph σ D = D := Iff.rfl

/-- Membership in `digraphAutPermSubgroup D` via underlying `D.Iso D` equivalences. -/
theorem mem_digraphAutPermSubgroup_iff_iso {V : Type*} (D : Digraph V) (σ : Equiv.Perm V) :
    σ ∈ digraphAutPermSubgroup D ↔ ∃ e : D.Iso D, e.toEquiv = σ :=
  mem_objAutSubgroup_digraph_iff D σ

/-- **Twin Wreath Automorphism Decomposition** (`Γ.lexProd ⊥`): when `W` is nonempty and `Γ` is
twin-free, `\mathrm{Aut}(Γ \cdot \bar{K}_W) = \mathrm{Aut}(Γ) ≀ \mathrm{Sym}(W)`. -/
theorem graphAutPermSubgroup_lexProd_bot {V W : Type*} [Nonempty W] {Γ : SimpleGraph V}
    (htf : Γ.IsTwinFree) :
    graphAutPermSubgroup (Γ.lexProd (⊥ : SimpleGraph W)) =
      permWreathSubgroup (graphAutPermSubgroup Γ) ⊤ := by
  ext φ
  simp only [mem_graphAutPermSubgroup_iff, mem_permWreathSubgroup_iff, Subgroup.mem_top,
    implies_true, true_and]
  constructor
  · rintro ⟨Φ, rfl⟩
    obtain ⟨⟨σ, τ⟩, hΦ, _⟩ := lexProdBot_aut_decomp htf Φ
    refine ⟨σ.toEquiv, τ, ⟨σ, rfl⟩, fun p ↦ ?_⟩
    change Φ p = (σ p.1, τ p.1 p.2)
    rw [hΦ]
    rfl
  · rintro ⟨g, h, ⟨σ, rfl⟩, hφ⟩
    refine ⟨lexWreathAut σ h, ?_⟩
    ext p
    · exact (congrArg Prod.fst (hφ p)).symm
    · exact (congrArg Prod.snd (hφ p)).symm

/-- `graphWreath` reformulation of `graphAutPermSubgroup_lexProd_bot`. -/
theorem graphAutPermSubgroup_graphWreath_bot {V W : Type*} [Nonempty W] {Γ : SimpleGraph V}
    (htf : Γ.IsTwinFree) :
    graphAutPermSubgroup (graphWreath Γ (⊥ : SimpleGraph W)) =
      permWreathSubgroup (graphAutPermSubgroup Γ) ⊤ :=
  graphAutPermSubgroup_lexProd_bot htf

/-- Reachability in `(⊥ : SimpleGraph Q).lexProd Γ₀`: two vertices are in the same connected
component if and only if they lie in the same `Q`-fiber and their second coordinates are
reachable in `Γ₀`. -/
theorem lexProd_bot_left_reachable_iff {Q V₀ : Type*} (Γ₀ : SimpleGraph V₀)
    (p q : Q × V₀) :
    ((⊥ : SimpleGraph Q).lexProd Γ₀).Reachable p q ↔ p.1 = q.1 ∧ Γ₀.Reachable p.2 q.2 := by
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => exact ⟨rfl, SimpleGraph.Reachable.refl _⟩
    | cons hadj _ ih =>
      rcases hadj with hbot | ⟨hfst, hadj₀⟩
      · exact hbot.elim
      · exact ⟨hfst.trans ih.1, (SimpleGraph.Adj.reachable hadj₀).trans ih.2⟩
  · rintro ⟨hfst, ⟨w₀⟩⟩
    rcases p with ⟨q₁, u⟩
    rcases q with ⟨q₂, v⟩
    dsimp only at hfst
    subst hfst
    exact ⟨w₀.map (SimpleGraph.Embedding.lexProdFiber (⊥ : SimpleGraph Q) Γ₀ q₁).toHom⟩

/-- **Component Wreath Automorphism Decomposition** (`⊥.lexProd Γ₀`): when `Γ₀` is connected,
`\mathrm{Aut}(\bar{K}_Q \cdot Γ₀) = \mathrm{Sym}(Q) ≀ \mathrm{Aut}(Γ₀)`. -/
theorem graphAutPermSubgroup_bot_lexProd {Q V₀ : Type*} {Γ₀ : SimpleGraph V₀}
    (hconn : Γ₀.Connected) :
    graphAutPermSubgroup ((⊥ : SimpleGraph Q).lexProd Γ₀) =
      permWreathSubgroup ⊤ (graphAutPermSubgroup Γ₀) := by
  obtain ⟨v₀⟩ := hconn.nonempty
  let L := (⊥ : SimpleGraph Q).lexProd Γ₀
  have hfst_const : ∀ (Ψ : L ≃g L) (q : Q) (u : V₀), (Ψ (q, u)).1 = (Ψ (q, v₀)).1 := by
    intro Ψ q u
    have hr : L.Reachable (q, u) (q, v₀) :=
      (lexProd_bot_left_reachable_iff Γ₀ (q, u) (q, v₀)).mpr ⟨rfl, hconn.preconnected u v₀⟩
    obtain ⟨w⟩ := hr
    have hr' : L.Reachable (Ψ (q, u)) (Ψ (q, v₀)) := ⟨w.map Ψ.toHom⟩
    exact ((lexProd_bot_left_reachable_iff Γ₀ _ _).mp hr').1
  ext φ
  simp only [mem_graphAutPermSubgroup_iff, mem_permWreathSubgroup_iff, Subgroup.mem_top,
    true_and]
  constructor
  · rintro ⟨Φ, rfl⟩
    let g : Equiv.Perm Q :=
      { toFun := fun q ↦ (Φ (q, v₀)).1
        invFun := fun q ↦ (Φ.symm (q, v₀)).1
        left_inv := fun q ↦ by
          dsimp only
          have h1 := hfst_const Φ.symm (Φ (q, v₀)).1 (Φ (q, v₀)).2
          have h2 : ((Φ (q, v₀)).1, (Φ (q, v₀)).2) = Φ (q, v₀) := Prod.mk.eta
          rw [← h1, h2, Φ.symm_apply_apply]
        right_inv := fun q ↦ by
          dsimp only
          have h1 := hfst_const Φ (Φ.symm (q, v₀)).1 (Φ.symm (q, v₀)).2
          have h2 : ((Φ.symm (q, v₀)).1, (Φ.symm (q, v₀)).2) = Φ.symm (q, v₀) := Prod.mk.eta
          rw [← h1, h2, Φ.apply_symm_apply] }
    let hIso : Q → (Γ₀ ≃g Γ₀) := fun q ↦
      { toFun := fun u ↦ (Φ (q, u)).2
        invFun := fun u' ↦ (Φ.symm (g q, u')).2
        left_inv := fun u ↦ by
          dsimp only
          have h1 : (g q, (Φ (q, u)).2) = Φ (q, u) := Prod.ext (hfst_const Φ q u).symm rfl
          rw [h1, Φ.symm_apply_apply]
        right_inv := fun u' ↦ by
          dsimp only
          have h1 : (q, (Φ.symm (g q, u')).2) = Φ.symm (g q, u') := by
            refine Prod.ext ?_ rfl
            have hs : (Φ.symm (g q, u')).1 = g.symm (g q) := hfst_const Φ.symm (g q) u'
            rw [hs, g.symm_apply_apply]
          rw [h1, Φ.apply_symm_apply]
        map_rel_iff' := fun {u₁ u₂} ↦ by
          have h1 : (g q, (Φ (q, u₁)).2) = Φ (q, u₁) := Prod.ext (hfst_const Φ q u₁).symm rfl
          have h2 : (g q, (Φ (q, u₂)).2) = Φ (q, u₂) := Prod.ext (hfst_const Φ q u₂).symm rfl
          have hadj := Φ.map_rel_iff (a := (q, u₁)) (b := (q, u₂))
          change L.Adj (Φ (q, u₁)) (Φ (q, u₂)) ↔ L.Adj (q, u₁) (q, u₂) at hadj
          rw [← h1, ← h2] at hadj
          simpa [L, SimpleGraph.lexProd_adj] using hadj }
    refine ⟨g, fun q ↦ (hIso q).toEquiv, fun q ↦ ⟨hIso q, rfl⟩, fun ⟨q, u⟩ ↦ ?_⟩
    exact Prod.ext (hfst_const Φ q u) rfl
  · rintro ⟨g, h, hh, hφ⟩
    refine ⟨{ toEquiv := φ
              map_rel_iff' := fun {p₁ p₂} ↦ ?_ }, rfl⟩
    rcases p₁ with ⟨q₁, u₁⟩
    rcases p₂ with ⟨q₂, u₂⟩
    change L.Adj (φ (q₁, u₁)) (φ (q₂, u₂)) ↔ L.Adj (q₁, u₁) (q₂, u₂)
    rw [hφ (q₁, u₁), hφ (q₂, u₂)]
    simp only [L, SimpleGraph.lexProd_adj, SimpleGraph.bot_adj, false_or, g.injective.eq_iff]
    constructor
    · rintro ⟨rfl, hadj⟩
      obtain ⟨e, he⟩ := hh q₁
      have hadj' : Γ₀.Adj (e u₁) (e u₂) := by
        change Γ₀.Adj (e.toEquiv u₁) (e.toEquiv u₂)
        rwa [he]
      exact ⟨rfl, e.map_rel_iff.mp hadj'⟩
    · rintro ⟨rfl, hadj⟩
      obtain ⟨e, he⟩ := hh q₁
      refine ⟨rfl, ?_⟩
      rw [← he]
      exact e.map_rel_iff.mpr hadj

/-- `graphWreath` reformulation of `graphAutPermSubgroup_bot_lexProd`. -/
theorem graphAutPermSubgroup_bot_graphWreath {Q V₀ : Type*} {Γ₀ : SimpleGraph V₀}
    (hconn : Γ₀.Connected) :
    graphAutPermSubgroup (graphWreath (⊥ : SimpleGraph Q) Γ₀) =
      permWreathSubgroup ⊤ (graphAutPermSubgroup Γ₀) :=
  graphAutPermSubgroup_bot_lexProd hconn

/-- Two permutation representations `β : G →* Equiv.Perm X` and `δ : G →* Equiv.Perm Y` are
equivalent if some bijection `lam : X ≃ Y` intertwines the actions of every `g : G`. -/
def AreEquivPermRep {G X Y : Type*} [Group G] (β : G →* Equiv.Perm X)
    (δ : G →* Equiv.Perm Y) : Prop :=
  ∃ lam : X ≃ Y, ∀ (g : G) (x : X), lam (β g x) = δ g (lam x)

/-- Definitional unfolding of `AreEquivPermRep`. -/
lemma areEquivPermRep_def {G X Y : Type*} [Group G] (β : G →* Equiv.Perm X)
    (δ : G →* Equiv.Perm Y) :
    AreEquivPermRep β δ = ∃ lam : X ≃ Y, ∀ (g : G) (x : X), lam (β g x) = δ g (lam x) := rfl

/-- Reflexivity of `AreEquivPermRep`. -/
theorem AreEquivPermRep.refl {G X : Type*} [Group G] (β : G →* Equiv.Perm X) :
    AreEquivPermRep β β :=
  ⟨Equiv.refl X, fun _ _ ↦ rfl⟩

/-- Symmetry of `AreEquivPermRep`. -/
theorem AreEquivPermRep.symm {G X Y : Type*} [Group G] {β : G →* Equiv.Perm X}
    {δ : G →* Equiv.Perm Y} (h : AreEquivPermRep β δ) :
    AreEquivPermRep δ β := by
  rcases h with ⟨lam, hlam⟩
  refine ⟨lam.symm, fun g y ↦ ?_⟩
  apply lam.injective
  rw [lam.apply_symm_apply, hlam g (lam.symm y), lam.apply_symm_apply]

/-- Induced permutation representation of the bipartition stabilizer `haarBipartitionStab G S` on
`G` via the `i`-th part `B_i = {i} × G`. -/
def haarStabAction (G : Type*) [Group G] (S : Set G) (i : ZMod 2) :
    haarBipartitionStab G S →* Equiv.Perm G where
  toFun f :=
    { toFun := fun x ↦ (f.1 (i, x)).2
      invFun := fun x ↦ ((f⁻¹ : haarBipartitionStab G S).1 (i, x)).2
      left_inv := fun x ↦ by
        dsimp only
        have hfst : (f.1 (i, x)).1 = i :=
          (mem_haarBipartitionStab_iff_fst.mp f.2) (i, x)
        have hp : (i, (f.1 (i, x)).2) = f.1 (i, x) := Prod.ext hfst.symm rfl
        change (f.1.symm (i, (f.1 (i, x)).2)).2 = x
        rw [hp, f.1.symm_apply_apply]
      right_inv := fun x ↦ by
        dsimp only
        have hfst : ((f⁻¹ : haarBipartitionStab G S).1 (i, x)).1 = i :=
          (mem_haarBipartitionStab_iff_fst.mp (f⁻¹ : haarBipartitionStab G S).2) (i, x)
        have hp : (i, ((f⁻¹ : haarBipartitionStab G S).1 (i, x)).2) = f.1.symm (i, x) :=
          Prod.ext hfst.symm rfl
        rw [hp, f.1.apply_symm_apply] }
  map_one' := by ext x; rfl
  map_mul' f g := by
    ext x
    have hfst : (g.1 (i, x)).1 = i := (mem_haarBipartitionStab_iff_fst.mp g.2) (i, x)
    have hp : g.1 (i, x) = (i, (g.1 (i, x)).2) := Prod.ext hfst rfl
    change (f.1 (g.1 (i, x))).2 = (f.1 (i, (g.1 (i, x)).2)).2
    rw [hp]

/-- Definitional unfolding of `haarStabAction` on elements. -/
lemma haarStabAction_def (G : Type*) [Group G] (S : Set G) (i : ZMod 2)
    (f : haarBipartitionStab G S) (x : G) :
    haarStabAction G S i f x = (f.1 (i, x)).2 := rfl

/-- Evaluation of `haarStabAction G S i f` on `x : G`. -/
@[simp, grind =]
theorem haarStabAction_apply (G : Type*) [Group G] (S : Set G) (i : ZMod 2)
    (f : haarBipartitionStab G S) (x : G) :
    haarStabAction G S i f x = (f.1 (i, x)).2 := rfl

/-- Reconstructing `f.1 (i, x)` from `haarStabAction G S i f x`. -/
theorem haarBipartitionStab_apply_eq (G : Type*) [Group G] (S : Set G) (i : ZMod 2)
    (f : haarBipartitionStab G S) (x : G) :
    f.1 (i, x) = (i, haarStabAction G S i f x) :=
  Prod.ext ((mem_haarBipartitionStab_iff_fst.mp f.2) (i, x)) rfl

/-- Canonical identification `haarPart G i ≃ G` projecting onto the second coordinate. -/
def haarPartEquiv (G : Type*) (i : ZMod 2) : haarPart G i ≃ G where
  toFun p := p.1.2
  invFun x := ⟨(i, x), rfl⟩
  left_inv := fun ⟨⟨_, _⟩, hp⟩ ↦ Subtype.ext (Prod.ext hp.symm rfl)
  right_inv _ := rfl

/-- Induced permutation representation of `haarBipartitionStab G S` directly on the subtype
`haarPart G i`. -/
def haarStabPartAction (G : Type*) [Group G] (S : Set G) (i : ZMod 2) :
    haarBipartitionStab G S →* Equiv.Perm (haarPart G i) where
  toFun f :=
    { toFun := fun p ↦ ⟨f.1 p.1, ((mem_haarBipartitionStab_iff_fst.mp f.2) p.1).trans p.2⟩
      invFun := fun p ↦ ⟨(f⁻¹ : haarBipartitionStab G S).1 p.1,
        ((mem_haarBipartitionStab_iff_fst.mp (f⁻¹ : haarBipartitionStab G S).2) p.1).trans p.2⟩
      left_inv := fun p ↦ Subtype.ext (f.1.symm_apply_apply p.1)
      right_inv := fun p ↦ Subtype.ext (f.1.apply_symm_apply p.1) }
  map_one' := by
    ext p : 2
    change (1 : haarBipartitionStab G S).1 p.1 = p.1
    rfl
  map_mul' f g := by
    ext p : 2
    rfl

/-- `haarStabPartAction G S i` and `haarStabAction G S i` are equivalent permutation
representations via `haarPartEquiv G i`. -/
theorem areEquivPermRep_haarStabPartAction (G : Type*) [Group G] (S : Set G) (i : ZMod 2) :
    AreEquivPermRep (haarStabPartAction G S i) (haarStabAction G S i) :=
  ⟨haarPartEquiv G i, fun f p ↦ by
    rcases p with ⟨⟨j, x⟩, hp⟩
    have hj : j = i := hp
    subst hj
    rfl⟩

/-- On any commutative group `A`, faithfulness of `haarBipartitionStab A S` on `B_0` is equivalent
to faithfulness on `B_1` via conjugation by `haarInvSwapAut A S`. -/
theorem injective_haarStabAction_zero_iff_one (A : Type*) [CommGroup A] (S : Set A) :
    Function.Injective (haarStabAction A S 0) ↔ Function.Injective (haarStabAction A S 1) := by
  let ι := haarInvSwapAut A S
  have hconj_mem : ∀ f : haarBipartitionStab A S,
      ι * f.1 * ι⁻¹ ∈ haarBipartitionStab A S := fun f ↦ by
    rw [mem_haarBipartitionStab_iff_fst]
    rintro ⟨j, x⟩
    have hinv : ι⁻¹ (j, x) = (j + 1, x⁻¹) := rfl
    change (ι (f.1 (ι⁻¹ (j, x)))).1 = j
    rw [hinv, haarBipartitionStab_apply_eq A S (j + 1) f x⁻¹]
    exact zmodTwo_add_one_add_one j
  rw [← MonoidHom.ker_eq_bot_iff, ← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall,
    Subgroup.eq_bot_iff_forall]
  constructor
  · intro h0 f hf1
    rw [MonoidHom.mem_ker] at hf1
    let g : haarBipartitionStab A S := ⟨ι * f.1 * ι⁻¹, hconj_mem f⟩
    have hg0 : g ∈ (haarStabAction A S 0).ker := by
      rw [MonoidHom.mem_ker]
      ext x
      have hx : haarStabAction A S 1 f x⁻¹ = x⁻¹ := Equiv.congr_fun hf1 x⁻¹
      change (ι (f.1 (1, x⁻¹))).2 = x
      rw [haarBipartitionStab_apply_eq A S 1 f x⁻¹, hx]
      exact inv_inv x
    have hg_eq : g = 1 := h0 g hg0
    have hmul : ι * f.1 * ι⁻¹ = 1 := congrArg Subtype.val hg_eq
    apply Subtype.ext
    calc
      f.1 = ι⁻¹ * (ι * f.1 * ι⁻¹) * ι := by group
      _ = ι⁻¹ * 1 * ι := by rw [hmul]
      _ = 1 := by group
  · intro h1 f hf0
    rw [MonoidHom.mem_ker] at hf0
    let g : haarBipartitionStab A S := ⟨ι * f.1 * ι⁻¹, hconj_mem f⟩
    have hg1 : g ∈ (haarStabAction A S 1).ker := by
      rw [MonoidHom.mem_ker]
      ext x
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      have hx : haarStabAction A S 0 f x⁻¹ = x⁻¹ := Equiv.congr_fun hf0 x⁻¹
      change (ι (f.1 (1 + 1, x⁻¹))).2 = x
      rw [h11, haarBipartitionStab_apply_eq A S 0 f x⁻¹, hx]
      exact inv_inv x
    have hg_eq : g = 1 := h1 g hg1
    have hmul : ι * f.1 * ι⁻¹ = 1 := congrArg Subtype.val hg_eq
    apply Subtype.ext
    calc
      f.1 = ι⁻¹ * (ι * f.1 * ι⁻¹) * ι := by group
      _ = ι⁻¹ * 1 * ι := by rw [hmul]
      _ = 1 := by group

/-- A lifted permutation `haarLiftPerm σ` belongs to `graphAutPermSubgroup (haarGraph G T)` if and
only if `σ` belongs to `digraphAutPermSubgroup (Digraph.cayley G T)`. -/
theorem haarLiftPerm_mem_graphAutPermSubgroup_iff {G : Type*} [Group G] (T : Set G)
    (σ : Equiv.Perm G) :
    haarLiftPerm σ ∈ graphAutPermSubgroup (haarGraph G T) ↔
      σ ∈ digraphAutPermSubgroup (Digraph.cayley G T) := by
  rw [mem_graphAutPermSubgroup_iff_permMapGraph, mem_digraphAutPermSubgroup_iff]
  have hinv : (haarLiftPerm σ)⁻¹ = haarLiftPerm σ⁻¹ :=
    (map_inv (haarLiftPermHom G) σ).symm
  constructor
  · intro h
    ext x y
    have hxy := congrFun (congrFun (SimpleGraph.ext_iff.mp h) (0, x)) (1, y)
    rw [eq_iff_iff, permMapGraph_adj, hinv, haarLiftPerm_apply, haarLiftPerm_apply,
      haarGraph_adj_zero_one, haarGraph_adj_zero_one] at hxy
    exact hxy
  · intro h
    ext ⟨i, x⟩ ⟨j, y⟩
    rw [permMapGraph_adj, hinv, haarLiftPerm_apply, haarLiftPerm_apply]
    rcases zmodTwo_cases i with rfl | rfl <;> rcases zmodTwo_cases j with rfl | rfl
    · simp
    · rw [haarGraph_adj_zero_one, haarGraph_adj_zero_one]
      have hxy := congrFun (congrFun (Digraph.ext_iff.mp h) x) y
      rwa [eq_iff_iff] at hxy
    · rw [haarGraph_adj_one_zero, haarGraph_adj_one_zero]
      have hyx := congrFun (congrFun (Digraph.ext_iff.mp h) y) x
      rwa [eq_iff_iff] at hyx
    · simp

/-- Subgroup `\widehat{\mathrm{Aut}(\mathrm{Cay}(G, T))} ≤ Equiv.Perm (ZMod 2 × G)` of lifted
Cayley digraph automorphisms. -/
def haarLiftCayleyAutSubgroup (G : Type*) [Group G] (T : Set G) :
    Subgroup (Equiv.Perm (ZMod 2 × G)) where
  carrier := {φ | ∃ σ ∈ digraphAutPermSubgroup (Digraph.cayley G T), φ = haarLiftPerm σ}
  one_mem' := ⟨1, one_mem _, (map_one (haarLiftPermHom G)).symm⟩
  mul_mem' := by
    rintro _ _ ⟨σ₁, hσ₁, rfl⟩ ⟨σ₂, hσ₂, rfl⟩
    exact ⟨σ₁ * σ₂, mul_mem hσ₁ hσ₂, (map_mul (haarLiftPermHom G) σ₁ σ₂).symm⟩
  inv_mem' := by
    rintro _ ⟨σ, hσ, rfl⟩
    exact ⟨σ⁻¹, inv_mem hσ, (map_inv (haarLiftPermHom G) σ).symm⟩

/-- Definitional unfolding of the carrier of `haarLiftCayleyAutSubgroup`. -/
lemma haarLiftCayleyAutSubgroup_def (G : Type*) [Group G] (T : Set G) :
    (haarLiftCayleyAutSubgroup G T : Set (Equiv.Perm (ZMod 2 × G))) =
      {φ | ∃ σ ∈ digraphAutPermSubgroup (Digraph.cayley G T), φ = haarLiftPerm σ} := rfl

/-- Membership characterization for `haarLiftCayleyAutSubgroup`. -/
@[simp, grind =]
theorem mem_haarLiftCayleyAutSubgroup_iff {G : Type*} [Group G] {T : Set G}
    {φ : Equiv.Perm (ZMod 2 × G)} :
    φ ∈ haarLiftCayleyAutSubgroup G T ↔
      ∃ σ ∈ digraphAutPermSubgroup (Digraph.cayley G T), φ = haarLiftPerm σ := Iff.rfl

/-- Every lifted Cayley digraph automorphism is an automorphism of `haarGraph G T`. -/
theorem haarLiftCayleyAutSubgroup_le_graphAutPermSubgroup (G : Type*) [Group G] (T : Set G) :
    haarLiftCayleyAutSubgroup G T ≤ graphAutPermSubgroup (haarGraph G T) := by
  rintro _ ⟨σ, hσ, rfl⟩
  exact (haarLiftPerm_mem_graphAutPermSubgroup_iff T σ).mpr hσ

/-- Conjugating `haarLiftPerm σ` by `haarInvSwap A` yields
`haarLiftPerm (commInvMulAut A * σ * commInvMulAut A)`. -/
theorem haarInvSwap_conj_haarLiftPerm {A : Type*} [CommGroup A] (σ : Equiv.Perm A) :
    (haarInvSwap A)⁻¹ * haarLiftPerm σ * haarInvSwap A =
      haarLiftPerm (MulAut.toPerm A (commInvMulAut A) * σ *
        MulAut.toPerm A (commInvMulAut A)) := by
  ext ⟨i, x⟩
  · exact zmodTwo_add_one_add_one i
  · rfl

/-- On any commutative group `A`, conjugating a Cayley digraph automorphism `σ` of
`Digraph.cayley A T` by group inversion `commInvMulAut A` preserves `Digraph.cayley A T`. -/
theorem commInvMulAut_conj_mem_digraphAutPermSubgroup {A : Type*} [CommGroup A] (T : Set A)
    {σ : Equiv.Perm A} (hσ : σ ∈ digraphAutPermSubgroup (Digraph.cayley A T)) :
    MulAut.toPerm A (commInvMulAut A) * σ * MulAut.toPerm A (commInvMulAut A) ∈
      digraphAutPermSubgroup (Digraph.cayley A T) := by
  rw [mem_digraphAutPermSubgroup_iff] at hσ ⊢
  let ι : Equiv.Perm A := MulAut.toPerm A (commInvMulAut A)
  have hι_inv : ι⁻¹ = ι := by
    ext x
    change (commInvMulAut A).symm x = (commInvMulAut A) x
    rfl
  have hinv : (ι * σ * ι)⁻¹ = ι * σ⁻¹ * ι := by
    rw [mul_inv_rev, mul_inv_rev, hι_inv, mul_assoc]
  ext x y
  rw [permMapDigraph_adj, hinv, Digraph.cayley_adj, Digraph.cayley_adj]
  change ((σ⁻¹ x⁻¹)⁻¹)⁻¹ * (σ⁻¹ y⁻¹)⁻¹ ∈ T ↔ x⁻¹ * y ∈ T
  have halg1 : ((σ⁻¹ x⁻¹)⁻¹)⁻¹ * (σ⁻¹ y⁻¹)⁻¹ = (σ⁻¹ y⁻¹)⁻¹ * σ⁻¹ x⁻¹ := by
    rw [inv_inv, mul_comm]
  have hadj : (σ⁻¹ y⁻¹)⁻¹ * σ⁻¹ x⁻¹ ∈ T ↔ (y⁻¹)⁻¹ * x⁻¹ ∈ T := by
    have hxy := congrFun (congrFun (Digraph.ext_iff.mp hσ) y⁻¹) x⁻¹
    rwa [eq_iff_iff, permMapDigraph_adj, Digraph.cayley_adj, Digraph.cayley_adj] at hxy
  have halg2 : (y⁻¹)⁻¹ * x⁻¹ = x⁻¹ * y := by rw [inv_inv, mul_comm]
  rw [halg1, hadj, halg2]

/-- `haarInvSwap A` normalizes `haarLiftCayleyAutSubgroup A T` for every `T : Set A`. -/
theorem haarInvSwap_mem_normalizer_haarLiftCayleyAutSubgroup (A : Type*) [CommGroup A]
    (T : Set A) :
    haarInvSwap A ∈
      Subgroup.normalizer
        (haarLiftCayleyAutSubgroup A T : Set (Equiv.Perm (ZMod 2 × A))) := by
  have hself : haarInvSwap A * haarInvSwap A = 1 := by
    ext ⟨i, x⟩
    · exact zmodTwo_add_one_add_one i
    · exact inv_inv x
  rw [Subgroup.mem_normalizer_iff]
  intro φ
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    refine ⟨MulAut.toPerm A (commInvMulAut A) * σ * MulAut.toPerm A (commInvMulAut A),
      commInvMulAut_conj_mem_digraphAutPermSubgroup T hσ, ?_⟩
    exact haarInvSwap_conj_haarLiftPerm σ
  · intro hconj
    rcases hconj with ⟨σ, hσ, hσ_eq⟩
    refine ⟨MulAut.toPerm A (commInvMulAut A) * σ * MulAut.toPerm A (commInvMulAut A),
      commInvMulAut_conj_mem_digraphAutPermSubgroup T hσ, ?_⟩
    have h1 := haarInvSwap_conj_haarLiftPerm σ
    rw [haarInvSwap_inv] at h1 hσ_eq
    calc
      φ = (haarInvSwap A * haarInvSwap A) * φ * (haarInvSwap A * haarInvSwap A) := by
        rw [hself, one_mul, mul_one]
      _ = haarInvSwap A * (haarInvSwap A * φ * haarInvSwap A) * haarInvSwap A := by group
      _ = haarInvSwap A * haarLiftPerm σ * haarInvSwap A := by rw [hσ_eq]
      _ = haarLiftPerm (MulAut.toPerm A (commInvMulAut A) * σ *
            MulAut.toPerm A (commInvMulAut A)) := h1

/-- The Cayley semidirect subgroup `\mathbb{Z}_2 \ltimes \mathrm{Aut}(\mathrm{Cay}(A, T))` of
`Equiv.Perm (ZMod 2 × A)` generated by `haarInvSwap A` and `haarLiftCayleyAutSubgroup A T`. -/
def haarCayleySemidirectSubgroup (A : Type*) [CommGroup A] (T : Set A) :
    Subgroup (Equiv.Perm (ZMod 2 × A)) :=
  Subgroup.closure {haarInvSwap A} ⊔ haarLiftCayleyAutSubgroup A T

/-- Definitional unfolding of `haarCayleySemidirectSubgroup`. -/
lemma haarCayleySemidirectSubgroup_def (A : Type*) [CommGroup A] (T : Set A) :
    haarCayleySemidirectSubgroup A T =
      Subgroup.closure {haarInvSwap A} ⊔ haarLiftCayleyAutSubgroup A T := rfl

private lemma haarLiftPerm_mul {G : Type*} (σ₁ σ₂ : Equiv.Perm G) :
    haarLiftPerm σ₁ * haarLiftPerm σ₂ = haarLiftPerm (σ₁ * σ₂) :=
  (map_mul (haarLiftPermHom G) σ₁ σ₂).symm

private lemma haarLiftPerm_inv {G : Type*} (σ : Equiv.Perm G) :
    (haarLiftPerm σ)⁻¹ = haarLiftPerm σ⁻¹ :=
  (map_inv (haarLiftPermHom G) σ).symm

private lemma haarLiftPerm_one {G : Type*} :
    haarLiftPerm (1 : Equiv.Perm G) = 1 :=
  map_one (haarLiftPermHom G)

/-- Explicit elementwise characterization of `haarCayleySemidirectSubgroup A T`. -/
theorem mem_haarCayleySemidirectSubgroup_iff {A : Type*} [CommGroup A] (T : Set A)
    (φ : Equiv.Perm (ZMod 2 × A)) :
    φ ∈ haarCayleySemidirectSubgroup A T ↔
      ∃ (i : ZMod 2) (σ : Equiv.Perm A),
        σ ∈ digraphAutPermSubgroup (Digraph.cayley A T) ∧
          φ = (if i = 0 then 1 else haarInvSwap A) * haarLiftPerm σ := by
  have hself : haarInvSwap A * haarInvSwap A = 1 := by
    ext ⟨i, x⟩
    · exact zmodTwo_add_one_add_one i
    · exact inv_inv x
  have h0_if : (if (0 : ZMod 2) = 0 then (1 : Equiv.Perm (ZMod 2 × A)) else haarInvSwap A) = 1 :=
    ite_eq_left_of_eq_true _ _ (eq_true rfl)
  have h1_if : (if (1 : ZMod 2) = 0 then (1 : Equiv.Perm (ZMod 2 × A)) else haarInvSwap A) =
      haarInvSwap A :=
    ite_eq_right_of_eq_false _ _ (eq_false one_ne_zero)
  let Sset : Set (Equiv.Perm (ZMod 2 × A)) :=
    {φ | ∃ (i : ZMod 2) (σ : Equiv.Perm A),
      σ ∈ digraphAutPermSubgroup (Digraph.cayley A T) ∧
        φ = (if i = 0 then 1 else haarInvSwap A) * haarLiftPerm σ}
  let K : Subgroup (Equiv.Perm (ZMod 2 × A)) :=
    { carrier := Sset
      one_mem' := ⟨0, 1, one_mem _, by rw [h0_if, one_mul, haarLiftPerm_one]⟩
      mul_mem' := by
        rintro _ _ ⟨i₁, σ₁, hσ₁, rfl⟩ ⟨i₂, σ₂, hσ₂, rfl⟩
        rcases zmodTwo_cases i₁ with rfl | rfl <;> rcases zmodTwo_cases i₂ with rfl | rfl
        · refine ⟨0, σ₁ * σ₂, mul_mem hσ₁ hσ₂, ?_⟩
          rw [h0_if, one_mul, one_mul, one_mul, haarLiftPerm_mul]
        · refine ⟨1, MulAut.toPerm A (commInvMulAut A) * σ₁ *
            MulAut.toPerm A (commInvMulAut A) * σ₂,
            mul_mem (commInvMulAut_conj_mem_digraphAutPermSubgroup T hσ₁) hσ₂, ?_⟩
          have h1 := haarInvSwap_conj_haarLiftPerm σ₁
          rw [haarInvSwap_inv] at h1
          rw [h0_if, h1_if, one_mul, ← haarLiftPerm_mul, ← h1]
          calc
            haarLiftPerm σ₁ * (haarInvSwap A * haarLiftPerm σ₂)
                = (haarInvSwap A * haarInvSwap A) * haarLiftPerm σ₁ * haarInvSwap A *
                    haarLiftPerm σ₂ := by
                  rw [hself, one_mul]
                  group
            _ = haarInvSwap A * (haarInvSwap A * haarLiftPerm σ₁ * haarInvSwap A *
                  haarLiftPerm σ₂) := by group
        · refine ⟨1, σ₁ * σ₂, mul_mem hσ₁ hσ₂, ?_⟩
          rw [h1_if, h0_if, one_mul, mul_assoc, haarLiftPerm_mul]
        · refine ⟨0, MulAut.toPerm A (commInvMulAut A) * σ₁ *
            MulAut.toPerm A (commInvMulAut A) * σ₂,
            mul_mem (commInvMulAut_conj_mem_digraphAutPermSubgroup T hσ₁) hσ₂, ?_⟩
          have h1 := haarInvSwap_conj_haarLiftPerm σ₁
          rw [haarInvSwap_inv] at h1
          rw [h1_if, h0_if, one_mul, ← haarLiftPerm_mul, ← h1]
          group
      inv_mem' := by
        rintro _ ⟨i, σ, hσ, rfl⟩
        rcases zmodTwo_cases i with rfl | rfl
        · refine ⟨0, σ⁻¹, inv_mem hσ, ?_⟩
          rw [h0_if, one_mul, one_mul, haarLiftPerm_inv]
        · refine ⟨1, MulAut.toPerm A (commInvMulAut A) * σ⁻¹ *
            MulAut.toPerm A (commInvMulAut A),
            commInvMulAut_conj_mem_digraphAutPermSubgroup T (inv_mem hσ), ?_⟩
          have h1 := haarInvSwap_conj_haarLiftPerm σ⁻¹
          rw [haarInvSwap_inv] at h1
          rw [h1_if, mul_inv_rev, haarInvSwap_inv, haarLiftPerm_inv, ← h1]
          calc
            haarLiftPerm σ⁻¹ * haarInvSwap A
                = (haarInvSwap A * haarInvSwap A) * haarLiftPerm σ⁻¹ * haarInvSwap A := by
                  rw [hself, one_mul]
            _ = haarInvSwap A * (haarInvSwap A * haarLiftPerm σ⁻¹ * haarInvSwap A) := by
                  group }
  have heq : haarCayleySemidirectSubgroup A T = K := by
    apply le_antisymm
    · rw [haarCayleySemidirectSubgroup_def, sup_le_iff]
      refine ⟨?_, ?_⟩
      · rw [Subgroup.closure_le, Set.singleton_subset_iff]
        exact ⟨1, 1, one_mem _, by rw [h1_if, haarLiftPerm_one, mul_one]⟩
      · rintro _ ⟨σ, hσ, rfl⟩
        exact ⟨0, σ, hσ, by rw [h0_if, one_mul]⟩
    · rintro _ ⟨i, σ, hσ, rfl⟩
      refine mul_mem (Subgroup.mem_sup_left ?_) (Subgroup.mem_sup_right ⟨σ, hσ, rfl⟩)
      rcases zmodTwo_cases i with rfl | rfl
      · rw [h0_if]; exact one_mem _
      · rw [h1_if]; exact Subgroup.subset_closure rfl
  change φ ∈ haarCayleySemidirectSubgroup A T ↔ φ ∈ Sset
  rw [heq]
  rfl

/-- Every element of `haarCayleySemidirectSubgroup A T` is an automorphism of `haarGraph A T`. -/
theorem haarCayleySemidirectSubgroup_le_graphAutPermSubgroup (A : Type*) [CommGroup A]
    (T : Set A) :
    haarCayleySemidirectSubgroup A T ≤ graphAutPermSubgroup (haarGraph A T) := by
  rw [haarCayleySemidirectSubgroup_def, sup_le_iff, Subgroup.closure_le, Set.singleton_subset_iff]
  refine ⟨?_, haarLiftCayleyAutSubgroup_le_graphAutPermSubgroup A T⟩
  rw [SetLike.mem_coe, mem_graphAutPermSubgroup_iff_permMapGraph]
  exact permMapGraph_haarInvSwap T

/-- Explicit bijection `haarCayleySemidirectSubgroup A T ≃
ZMod 2 × digraphAutPermSubgroup (Digraph.cayley A T)`. -/
noncomputable def haarCayleySemidirectEquiv (A : Type*) [CommGroup A] (T : Set A) :
    haarCayleySemidirectSubgroup A T ≃
      ZMod 2 × digraphAutPermSubgroup (Digraph.cayley A T) where
  toFun φ :=
    let h := (mem_haarCayleySemidirectSubgroup_iff T φ.1).mp φ.2
    (Classical.choose h,
      ⟨Classical.choose (Classical.choose_spec h),
        (Classical.choose_spec (Classical.choose_spec h)).1⟩)
  invFun p :=
    ⟨(if p.1 = 0 then 1 else haarInvSwap A) * haarLiftPerm p.2.1,
      (mem_haarCayleySemidirectSubgroup_iff T _).mpr ⟨p.1, p.2.1, p.2.2, rfl⟩⟩
  left_inv φ := by
    apply Subtype.ext
    exact (Classical.choose_spec (Classical.choose_spec
      ((mem_haarCayleySemidirectSubgroup_iff T φ.1).mp φ.2))).2.symm
  right_inv p := by
    rcases p with ⟨i, ⟨σ, hσ⟩⟩
    let φ : haarCayleySemidirectSubgroup A T :=
      ⟨(if i = 0 then 1 else haarInvSwap A) * haarLiftPerm σ,
        (mem_haarCayleySemidirectSubgroup_iff T _).mpr ⟨i, σ, hσ, rfl⟩⟩
    let h := (mem_haarCayleySemidirectSubgroup_iff T φ.1).mp φ.2
    let i' : ZMod 2 := Classical.choose h
    let σ' : Equiv.Perm A := Classical.choose (Classical.choose_spec h)
    have hspec : φ.1 = (if i' = 0 then 1 else haarInvSwap A) * haarLiftPerm σ' :=
      (Classical.choose_spec (Classical.choose_spec h)).2
    have h0 : (φ.1 (0, 1)).1 =
        (((if i' = 0 then 1 else haarInvSwap A) * haarLiftPerm σ') (0, 1)).1 :=
      congrArg Prod.fst (Equiv.congr_fun hspec (0, 1))
    have hi : i' = i := by
      rcases zmodTwo_cases i' with hi0 | hi1 <;> rcases zmodTwo_cases i with rfl | rfl
      · exact hi0
      · exfalso
        change ((if (1 : ZMod 2) = 0 then 1 else haarInvSwap A) (haarLiftPerm σ (0, 1))).1 =
          ((if i' = 0 then 1 else haarInvSwap A) (haarLiftPerm σ' (0, 1))).1 at h0
        rw [hi0] at h0
        simp [one_ne_zero] at h0
      · exfalso
        change ((if (0 : ZMod 2) = 0 then 1 else haarInvSwap A) (haarLiftPerm σ (0, 1))).1 =
          ((if i' = 0 then 1 else haarInvSwap A) (haarLiftPerm σ' (0, 1))).1 at h0
        rw [hi1] at h0
        simp [one_ne_zero] at h0
      · exact hi1.trans rfl
    have hlift : haarLiftPerm σ' = haarLiftPerm σ := by
      rcases zmodTwo_cases i with rfl | rfl
      · have hL : (if i' = 0 then (1 : Equiv.Perm (ZMod 2 × A)) else haarInvSwap A) = 1 := by
          rw [hi]; simp
        have hR : (if (0 : ZMod 2) = 0 then (1 : Equiv.Perm (ZMod 2 × A)) else haarInvSwap A) =
            1 := by simp
        change (if (0 : ZMod 2) = 0 then 1 else haarInvSwap A) * haarLiftPerm σ =
          (if i' = 0 then 1 else haarInvSwap A) * haarLiftPerm σ' at hspec
        rw [hL, hR, one_mul, one_mul] at hspec
        exact hspec.symm
      · have hL : (if i' = 0 then (1 : Equiv.Perm (ZMod 2 × A)) else haarInvSwap A) =
            haarInvSwap A := by rw [hi]; simp [one_ne_zero]
        have hR : (if (1 : ZMod 2) = 0 then (1 : Equiv.Perm (ZMod 2 × A)) else haarInvSwap A) =
            haarInvSwap A := by simp [one_ne_zero]
        change (if (1 : ZMod 2) = 0 then 1 else haarInvSwap A) * haarLiftPerm σ =
          (if i' = 0 then 1 else haarInvSwap A) * haarLiftPerm σ' at hspec
        rw [hL, hR] at hspec
        exact mul_left_cancel hspec.symm
    exact Prod.ext hi (Subtype.ext (haarLiftPermHom_injective A hlift))

/-- Cardinality formula `|\mathbb{Z}_2 \ltimes \mathrm{Aut}(\mathrm{Cay}(A, T))| =
2 * |\mathrm{Aut}(\mathrm{Cay}(A, T))|`. -/
theorem natCard_haarCayleySemidirectSubgroup (A : Type*) [CommGroup A] (T : Set A) :
    Nat.card (haarCayleySemidirectSubgroup A T) =
      2 * Nat.card (digraphAutPermSubgroup (Digraph.cayley A T)) := by
  rw [Nat.card_congr (haarCayleySemidirectEquiv A T), Nat.card_prod, Nat.card_zmod]

/-- General-group predicate `\mathrm{Aut}(\mathrm{Haar}(G, T)) = \mathbb{Z}_2 \ltimes
\mathrm{Aut}(\mathrm{Cay}(G, T))`: there is an involution `κ ∈ \mathrm{Aut}(\mathrm{Haar}(G, T))`
swapping `B_0` and `B_1`, normalizing `haarLiftCayleyAutSubgroup G T`, and generating
`\mathrm{Aut}(\mathrm{Haar}(G, T))` together with `haarLiftCayleyAutSubgroup G T`. -/
def IsCayleySemidirectAut (G : Type*) [Group G] (T : Set G) : Prop :=
  ∃ κ ∈ graphAutPermSubgroup (haarGraph G T),
    κ * κ = 1 ∧
      (κ : ZMod 2 × G → ZMod 2 × G) '' haarPart G 0 = haarPart G 1 ∧
      (∀ ψ ∈ haarLiftCayleyAutSubgroup G T,
        κ * ψ * κ⁻¹ ∈ haarLiftCayleyAutSubgroup G T) ∧
      graphAutPermSubgroup (haarGraph G T) =
        Subgroup.closure {κ} ⊔ haarLiftCayleyAutSubgroup G T

/-- Definitional unfolding of `IsCayleySemidirectAut`. -/
lemma isCayleySemidirectAut_def (G : Type*) [Group G] (T : Set G) :
    IsCayleySemidirectAut G T =
      ∃ κ ∈ graphAutPermSubgroup (haarGraph G T),
        κ * κ = 1 ∧
          (κ : ZMod 2 × G → ZMod 2 × G) '' haarPart G 0 = haarPart G 1 ∧
          (∀ ψ ∈ haarLiftCayleyAutSubgroup G T,
            κ * ψ * κ⁻¹ ∈ haarLiftCayleyAutSubgroup G T) ∧
          graphAutPermSubgroup (haarGraph G T) =
            Subgroup.closure {κ} ⊔ haarLiftCayleyAutSubgroup G T := rfl

private lemma haarLiftPerm_image_haarPart {G : Type*} (σ : Equiv.Perm G) (i : ZMod 2) :
    (haarLiftPerm σ : ZMod 2 × G → ZMod 2 × G) '' haarPart G i = haarPart G i := by
  ext ⟨j, y⟩
  simp only [Set.mem_image, Prod.exists, mem_haarPart_iff, haarLiftPerm_apply, Prod.mk.injEq]
  constructor
  · rintro ⟨i', _, rfl, rfl, rfl⟩; rfl
  · rintro rfl; exact ⟨j, σ.symm y, rfl, rfl, σ.apply_symm_apply y⟩

private lemma semidirect_element_decomp {G : Type*} [Group G] {T : Set G}
    {κ : Equiv.Perm (ZMod 2 × G)} (hκ_sq : κ * κ = 1)
    (hnorm : ∀ ψ ∈ haarLiftCayleyAutSubgroup G T,
      κ * ψ * κ⁻¹ ∈ haarLiftCayleyAutSubgroup G T) :
    ∀ φ ∈ Subgroup.closure {κ} ⊔ haarLiftCayleyAutSubgroup G T,
      φ ∈ haarLiftCayleyAutSubgroup G T ∨
        ∃ ψ ∈ haarLiftCayleyAutSubgroup G T, φ = κ * ψ := by
  have hκ_inv : κ⁻¹ = κ := inv_eq_of_mul_eq_one_right hκ_sq
  let Sset : Set (Equiv.Perm (ZMod 2 × G)) :=
    {φ | φ ∈ haarLiftCayleyAutSubgroup G T ∨
      ∃ ψ ∈ haarLiftCayleyAutSubgroup G T, φ = κ * ψ}
  let K : Subgroup (Equiv.Perm (ZMod 2 × G)) :=
    { carrier := Sset
      one_mem' := Or.inl (one_mem _)
      mul_mem' := by
        rintro a b (ha | ⟨ψ₁, hψ₁, rfl⟩) (hb | ⟨ψ₂, hψ₂, rfl⟩)
        · exact Or.inl (mul_mem ha hb)
        · refine Or.inr ⟨(κ * a * κ⁻¹) * ψ₂, mul_mem (hnorm a ha) hψ₂, ?_⟩
          rw [hκ_inv]
          calc
            a * (κ * ψ₂) = (κ * κ) * a * (κ * ψ₂) := by rw [hκ_sq, one_mul]
            _ = κ * ((κ * a * κ) * ψ₂) := by group
        · exact Or.inr ⟨ψ₁ * b, mul_mem hψ₁ hb, mul_assoc κ ψ₁ b⟩
        · refine Or.inl ?_
          have hconj : κ * ψ₁ * κ⁻¹ ∈ haarLiftCayleyAutSubgroup G T := hnorm ψ₁ hψ₁
          rw [hκ_inv] at hconj
          have heq : (κ * ψ₁) * (κ * ψ₂) = (κ * ψ₁ * κ) * ψ₂ := by group
          rw [heq]
          exact mul_mem hconj hψ₂
      inv_mem' := by
        rintro a (ha | ⟨ψ, hψ, rfl⟩)
        · exact Or.inl (inv_mem ha)
        · refine Or.inr ⟨κ * ψ⁻¹ * κ⁻¹, hnorm ψ⁻¹ (inv_mem hψ), ?_⟩
          rw [mul_inv_rev, hκ_inv]
          calc
            ψ⁻¹ * κ = (κ * κ) * ψ⁻¹ * κ := by rw [hκ_sq, one_mul]
            _ = κ * (κ * ψ⁻¹ * κ) := by group }
  have hle : Subgroup.closure {κ} ⊔ haarLiftCayleyAutSubgroup G T ≤ K := by
    rw [sup_le_iff, Subgroup.closure_le, Set.singleton_subset_iff]
    exact ⟨Or.inr ⟨1, one_mem _, (mul_one κ).symm⟩, fun ψ hψ ↦ Or.inl hψ⟩
  intro φ hφ
  exact hle hφ

/-- Under `IsCayleySemidirectAut G T`, every automorphism of `haarGraph G T` preserves
`haarBipartition G`, and every automorphism fixing `haarPart G 0` setwise belongs to
`haarLiftCayleyAutSubgroup G T`. -/
theorem IsCayleySemidirectAut.bipartition_and_stab {G : Type*} [Group G] {T : Set G}
    (h : IsCayleySemidirectAut G T) :
    (∀ φ ∈ graphAutPermSubgroup (haarGraph G T),
      (φ : ZMod 2 × G → ZMod 2 × G) '' haarPart G 0 ∈ haarBipartition G) ∧
    (∀ φ ∈ graphAutPermSubgroup (haarGraph G T),
      (φ : ZMod 2 × G → ZMod 2 × G) '' haarPart G 0 = haarPart G 0 →
        φ ∈ haarLiftCayleyAutSubgroup G T) := by
  rcases h with ⟨κ, _, hκ_sq, hκ_img, hnorm, hAut⟩
  refine ⟨fun φ hφ ↦ ?_, fun φ hφ hfix ↦ ?_⟩
  · rw [hAut] at hφ
    rcases semidirect_element_decomp hκ_sq hnorm φ hφ with hψ | ⟨ψ, hψ, rfl⟩
    · obtain ⟨σ, _, rfl⟩ := hψ
      rw [haarLiftPerm_image_haarPart]
      exact (mem_haarBipartition_iff).mpr (Or.inl rfl)
    · obtain ⟨σ, _, rfl⟩ := hψ
      rw [Equiv.Perm.coe_mul, Set.image_comp, haarLiftPerm_image_haarPart, hκ_img]
      exact (mem_haarBipartition_iff).mpr (Or.inr rfl)
  · rw [hAut] at hφ
    rcases semidirect_element_decomp hκ_sq hnorm φ hφ with hψ | ⟨ψ, hψ, rfl⟩
    · exact hψ
    · obtain ⟨σ, _, rfl⟩ := hψ
      rw [Equiv.Perm.coe_mul, Set.image_comp, haarLiftPerm_image_haarPart, hκ_img] at hfix
      exfalso
      have h0 : (1, (1 : G)) ∈ haarPart G 0 := hfix ▸ rfl
      exact one_ne_zero h0

/-- For any commutative group `A` and `T : Set A`, `IsCayleySemidirectAut A T` is equivalent to
`graphAutPermSubgroup (haarGraph A T) = haarCayleySemidirectSubgroup A T`. -/
theorem isCayleySemidirectAut_iff_eq_haarCayleySemidirectSubgroup (A : Type*) [CommGroup A]
    (T : Set A) :
    IsCayleySemidirectAut A T ↔
      graphAutPermSubgroup (haarGraph A T) = haarCayleySemidirectSubgroup A T := by
  constructor
  · intro h
    obtain ⟨hbip, hstab⟩ := h.bipartition_and_stab
    apply le_antisymm _ (haarCayleySemidirectSubgroup_le_graphAutPermSubgroup A T)
    intro φ hφ
    rcases (mem_haarBipartition_iff).mp (hbip φ hφ) with h0 | h1
    · exact Subgroup.mem_sup_right (hstab φ hφ h0)
    · let ι := haarInvSwap A
      have hι_mem : ι ∈ graphAutPermSubgroup (haarGraph A T) := by
        rw [mem_graphAutPermSubgroup_iff_permMapGraph]
        exact permMapGraph_haarInvSwap T
      have hι_img : (ι : ZMod 2 × A → ZMod 2 × A) '' haarPart A 1 = haarPart A 0 := by
        ext ⟨j, x⟩
        simp only [Set.mem_image, Prod.exists, mem_haarPart_iff]
        constructor
        · rintro ⟨i', y, hi', hxy⟩
          change i' = 1 at hi'
          subst hi'
          have hfst := congrArg Prod.fst hxy
          change (1 : ZMod 2) + 1 = j at hfst
          rw [← hfst]
          decide
        · intro hj
          change j = 0 at hj
          subst hj
          refine ⟨1, x⁻¹, rfl, Prod.ext rfl (inv_inv x)⟩
      have hprod_fix : ((ι * φ : Equiv.Perm (ZMod 2 × A)) : ZMod 2 × A → ZMod 2 × A) ''
          haarPart A 0 = haarPart A 0 := by
        rw [Equiv.Perm.coe_mul, Set.image_comp, h1, hι_img]
      have hprod_mem : ι * φ ∈ haarLiftCayleyAutSubgroup A T :=
        hstab (ι * φ) (mul_mem hι_mem hφ) hprod_fix
      have hι_sup : ι ∈ haarCayleySemidirectSubgroup A T :=
        Subgroup.mem_sup_left (Subgroup.subset_closure rfl)
      have hmul_sup : ι * (ι * φ) ∈ haarCayleySemidirectSubgroup A T :=
        mul_mem hι_sup (Subgroup.mem_sup_right hprod_mem)
      have hself : ι * ι = 1 := by
        ext ⟨j, x⟩
        · exact zmodTwo_add_one_add_one j
        · exact inv_inv x
      rwa [← mul_assoc, hself, one_mul] at hmul_sup
  · intro heq
    refine ⟨haarInvSwap A, ?_, ?_, ?_, ?_, ?_⟩
    · rw [mem_graphAutPermSubgroup_iff_permMapGraph]
      exact permMapGraph_haarInvSwap T
    · ext ⟨j, x⟩
      · exact zmodTwo_add_one_add_one j
      · exact inv_inv x
    · ext ⟨j, x⟩
      simp only [Set.mem_image, Prod.exists, mem_haarPart_iff]
      constructor
      · rintro ⟨i', y, hi', hxy⟩
        change i' = 0 at hi'
        subst hi'
        have hfst := congrArg Prod.fst hxy
        change (0 : ZMod 2) + 1 = j at hfst
        rw [← hfst]
        decide
      · intro hj
        change j = 1 at hj
        subst hj
        refine ⟨0, x⁻¹, rfl, Prod.ext rfl (inv_inv x)⟩
    · intro ψ hψ
      have hnorm := haarInvSwap_mem_normalizer_haarLiftCayleyAutSubgroup A T
      rw [Subgroup.mem_normalizer_iff] at hnorm
      exact (hnorm ψ).mp hψ
    · exact heq

end WreathAndSemidirect

/-! ### 2. Disconnected Component Wreath Decomposition (Lemma 4.21) -/

section DisconnectedComponents

/-- Equivalence identifying `ZMod 2 × G` with `(G ⧸ H) × (ZMod 2 × H)` via `cosetProdEquiv H`. -/
noncomputable def haarComponentCosetEquiv {G : Type*} [Group G] (H : Subgroup G) :
    ZMod 2 × G ≃ (G ⧸ H) × (ZMod 2 × H) where
  toFun p := ((cosetProdEquiv H p.2).1, (p.1, (cosetProdEquiv H p.2).2))
  invFun q := (q.2.1, (cosetProdEquiv H).symm (q.1, q.2.2))
  left_inv p := Prod.ext rfl ((cosetProdEquiv H).symm_apply_apply p.2)
  right_inv q := by
    have h := (cosetProdEquiv H).apply_symm_apply (q.1, q.2.2)
    have h1 : (cosetProdEquiv H ((cosetProdEquiv H).symm (q.1, q.2.2))).1 = q.1 :=
      congrArg Prod.fst h
    have h2 : (cosetProdEquiv H ((cosetProdEquiv H).symm (q.1, q.2.2))).2 = q.2.2 :=
      congrArg Prod.snd h
    exact Prod.ext h1 (Prod.ext rfl h2)

/-- Evaluation of the first coordinate of `haarComponentCosetEquiv H`. -/
@[simp, grind =]
theorem haarComponentCosetEquiv_fst {G : Type*} [Group G] (H : Subgroup G) (p : ZMod 2 × G) :
    (haarComponentCosetEquiv H p).1 = QuotientGroup.mk p.2 := rfl

/-- Evaluation of `(haarComponentCosetEquiv H p).2.1`. -/
@[simp, grind =]
theorem haarComponentCosetEquiv_snd_fst {G : Type*} [Group G] (H : Subgroup G)
    (p : ZMod 2 × G) :
    (haarComponentCosetEquiv H p).2.1 = p.1 := rfl

private lemma cosetProdEquiv_snd_eq_iff {G : Type*} [Group G] (H : Subgroup G) {x y : G}
    (hcos : QuotientGroup.mk (s := H) x = QuotientGroup.mk (s := H) y) :
    ((cosetProdEquiv H x).2 : G)⁻¹ * (cosetProdEquiv H y).2 = x⁻¹ * y := by
  let rep : G := Quotient.out (QuotientGroup.mk (s := H) x)
  have hrep : Quotient.out (QuotientGroup.mk (s := H) y) = rep := congrArg Quotient.out hcos.symm
  change (rep⁻¹ * x)⁻¹ * ((Quotient.out (QuotientGroup.mk (s := H) y))⁻¹ * y) = x⁻¹ * y
  rw [hrep, mul_inv_rev, inv_inv, mul_assoc, ← mul_assoc rep, mul_inv_cancel, one_mul]

/-- Explicit graph isomorphism `haarGraph G T ≃g graphWreath (⊥ : SimpleGraph (G ⧸ H))
(haarGraph H (Subtype.val ⁻¹' T))` whenever `T ⊆ (H : Set G)`. -/
noncomputable def haarGraphSubsetIsoWreath {G : Type*} [Group G] {T : Set G} {H : Subgroup G}
    (hTH : T ⊆ (H : Set G)) :
    haarGraph G T ≃g
      graphWreath (⊥ : SimpleGraph (G ⧸ H)) (haarGraph H (Subtype.val ⁻¹' T)) where
  toEquiv := haarComponentCosetEquiv H
  map_rel_iff' := by
    rintro ⟨i, x⟩ ⟨j, y⟩
    rw [graphWreath_adj]
    simp only [SimpleGraph.bot_adj, or_false, haarComponentCosetEquiv_fst]
    constructor
    · rintro ⟨hcos, hadj⟩
      have heq := cosetProdEquiv_snd_eq_iff H hcos
      rcases zmodTwo_cases i with rfl | rfl <;> rcases zmodTwo_cases j with rfl | rfl
      · exact False.elim (haarGraph_not_adj_same _ 0 _ _ hadj)
      · rw [haarGraph_adj_zero_one]
        change (haarGraph H (Subtype.val ⁻¹' T)).Adj (0, (cosetProdEquiv H x).2)
          (1, (cosetProdEquiv H y).2) at hadj
        rw [haarGraph_adj_zero_one, Set.mem_preimage] at hadj
        change (((cosetProdEquiv H x).2 : G)⁻¹ * (cosetProdEquiv H y).2) ∈ T at hadj
        rwa [heq] at hadj
      · rw [haarGraph_adj_one_zero]
        change (haarGraph H (Subtype.val ⁻¹' T)).Adj (1, (cosetProdEquiv H x).2)
          (0, (cosetProdEquiv H y).2) at hadj
        rw [haarGraph_adj_one_zero, Set.mem_preimage] at hadj
        have heq' := cosetProdEquiv_snd_eq_iff H hcos.symm
        change (((cosetProdEquiv H y).2 : G)⁻¹ * (cosetProdEquiv H x).2) ∈ T at hadj
        rwa [heq'] at hadj
      · exact False.elim (haarGraph_not_adj_same _ 1 _ _ hadj)
    · intro hadj
      rcases hadj with ⟨rfl, rfl, hxy⟩ | ⟨rfl, rfl, hyx⟩
      · have hH : x⁻¹ * y ∈ H := hTH hxy
        have hcos : QuotientGroup.mk (s := H) x = QuotientGroup.mk (s := H) y :=
          QuotientGroup.eq.mpr hH
        refine ⟨hcos, ?_⟩
        change (haarGraph H (Subtype.val ⁻¹' T)).Adj (0, (cosetProdEquiv H x).2)
          (1, (cosetProdEquiv H y).2)
        rw [haarGraph_adj_zero_one, Set.mem_preimage]
        change (((cosetProdEquiv H x).2 : G)⁻¹ * (cosetProdEquiv H y).2) ∈ T
        rwa [cosetProdEquiv_snd_eq_iff H hcos]
      · have hH : y⁻¹ * x ∈ H := hTH hyx
        have hcos : QuotientGroup.mk (s := H) x = QuotientGroup.mk (s := H) y :=
          (QuotientGroup.eq.mpr hH).symm
        refine ⟨hcos, ?_⟩
        change (haarGraph H (Subtype.val ⁻¹' T)).Adj (1, (cosetProdEquiv H x).2)
          (0, (cosetProdEquiv H y).2)
        rw [haarGraph_adj_one_zero, Set.mem_preimage]
        change (((cosetProdEquiv H y).2 : G)⁻¹ * (cosetProdEquiv H x).2) ∈ T
        rwa [cosetProdEquiv_snd_eq_iff H hcos.symm]

private def haarWalkInv {A : Type*} [CommGroup A] (T : Set A) (p q : ZMod 2 × A) : Prop :=
  let K := Subgroup.closure (T * T⁻¹)
  (p.1 = q.1 ∧ p.2⁻¹ * q.2 ∈ K) ∨
    (p.1 = 0 ∧ q.1 = 1 ∧ p.2⁻¹ * q.2 ∈ T * (K : Set A)) ∨
    (p.1 = 1 ∧ q.1 = 0 ∧ q.2⁻¹ * p.2 ∈ T * (K : Set A))

private lemma haarWalkInv_of_walk {A : Type*} [CommGroup A] {T : Set A} :
    ∀ {p q : ZMod 2 × A}, (haarGraph A T).Walk p q → haarWalkInv T p q := by
  let K := Subgroup.closure (T * T⁻¹)
  intro p q w
  induction w with
  | nil => exact Or.inl ⟨rfl, by rw [inv_mul_cancel]; exact one_mem K⟩
  | @cons u v q hadj _ ih =>
    rcases hadj with ⟨hu0, hv1, huv⟩ | ⟨hu1, hv0, hvu⟩
    · rcases ih with ⟨hvq, hmem⟩ | ⟨hv0, _, _⟩ | ⟨_, hq0, t₁, ht₁, k, hk, heq⟩
      · refine Or.inr (Or.inl ⟨hu0, hvq.symm.trans hv1, ?_⟩)
        exact ⟨u.2⁻¹ * v.2, huv, v.2⁻¹ * q.2, hmem, by group⟩
      · exact False.elim (one_ne_zero (hv1.symm.trans hv0))
      · refine Or.inl ⟨hu0.trans hq0.symm, ?_⟩
        have hdiff : (u.2⁻¹ * v.2) * t₁⁻¹ ∈ K :=
          Subgroup.subset_closure ⟨u.2⁻¹ * v.2, huv, t₁⁻¹, Set.inv_mem_inv.mpr ht₁, rfl⟩
        have halg : u.2⁻¹ * q.2 = ((u.2⁻¹ * v.2) * t₁⁻¹) * k⁻¹ := by
          have h1 : u.2⁻¹ * q.2 = (u.2⁻¹ * v.2) * (q.2⁻¹ * v.2)⁻¹ := by group
          rw [h1, ← heq, mul_inv_rev, mul_comm k⁻¹, ← mul_assoc]
        rw [halg]
        exact K.mul_mem hdiff (K.inv_mem hk)
    · rcases ih with ⟨hvq, hmem⟩ | ⟨_, hq1, t₁, ht₁, k, hk, heq⟩ | ⟨hv1, _, _⟩
      · refine Or.inr (Or.inr ⟨hu1, hvq.symm.trans hv0, ?_⟩)
        refine ⟨v.2⁻¹ * u.2, hvu, (v.2⁻¹ * q.2)⁻¹, K.inv_mem hmem, ?_⟩
        calc
          (v.2⁻¹ * u.2) * (v.2⁻¹ * q.2)⁻¹
              = (v.2⁻¹ * q.2)⁻¹ * (v.2⁻¹ * u.2) := mul_comm _ _
          _ = q.2⁻¹ * u.2 := by group
      · refine Or.inl ⟨hu1.trans hq1.symm, ?_⟩
        have hdiff : t₁ * (v.2⁻¹ * u.2)⁻¹ ∈ K :=
          Subgroup.subset_closure ⟨t₁, ht₁, (v.2⁻¹ * u.2)⁻¹, Set.inv_mem_inv.mpr hvu, rfl⟩
        have halg : u.2⁻¹ * q.2 = (t₁ * (v.2⁻¹ * u.2)⁻¹) * k := by
          have h1 : u.2⁻¹ * q.2 = (v.2⁻¹ * u.2)⁻¹ * (v.2⁻¹ * q.2) := by group
          rw [h1, ← heq, ← mul_assoc, mul_comm (v.2⁻¹ * u.2)⁻¹ t₁]
        rw [halg]
        exact K.mul_mem hdiff hk
      · exact False.elim (zero_ne_one (hv0.symm.trans hv1))

lemma reachable_zero_of_mem_closure_mul_inv {G : Type*} [Group G] (T : Set G)
    {z : G} (hz : z ∈ Subgroup.closure (T * T⁻¹)) (x : G) :
    (haarGraph G T).Reachable (0, x) (0, x * z) := by
  have hgen : ∀ {u : G}, u ∈ Subgroup.closure (T * T⁻¹) →
      ∀ y : G, (haarGraph G T).Reachable (0, y) (0, y * u) := by
    intro u hu
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨s, hs, t, ht, rfl⟩ y
      have h1 : (haarGraph G T).Adj (0, y) (1, y * s) := by
        rw [haarGraph_adj_zero_one, inv_mul_cancel_left]; exact hs
      have h2 : (haarGraph G T).Adj (1, y * s) (0, y * (s * t)) := by
        rw [haarGraph_adj_one_zero]
        have heq : (y * (s * t))⁻¹ * (y * s) = t⁻¹ := by group
        rw [heq]
        exact ht
      exact (SimpleGraph.Adj.reachable h1).trans (SimpleGraph.Adj.reachable h2)
    · intro y
      simp
    · intro a b _ _ ha hb y
      have h2 := hb (y * a)
      rw [mul_assoc] at h2
      exact (ha y).trans h2
    · intro a _ ha y
      have h1 := ha (y * a⁻¹)
      rw [inv_mul_cancel_right] at h1
      exact h1.symm
  exact hgen hz x

private lemma mul_singleton_mul_inv_eq {A : Type*} [CommGroup A] (S : Set A) (a : A) :
    (S * {a}) * (S * {a})⁻¹ = S * S⁻¹ := by
  ext z
  simp only [Set.mem_mul, Set.mem_singleton_iff, Set.mem_inv]
  constructor
  · rintro ⟨u, ⟨s₁, hs₁, a₁, ha₁, rfl⟩, v, ⟨s₂, hs₂, a₂, ha₂, hv⟩, rfl⟩
    have ha₁' : a₁ = a := ha₁
    have ha₂' : a₂ = a := ha₂
    have hv' : v = (s₂ * a)⁻¹ := by
      have hv1 : v⁻¹ = s₂ * a := by
        rw [← ha₂']
        exact hv.symm
      exact (inv_eq_iff_eq_inv.mpr hv1.symm).symm
    rw [ha₁', hv']
    refine ⟨s₁, hs₁, s₂⁻¹, by simpa using hs₂, ?_⟩
    calc
      s₁ * s₂⁻¹ = (s₁ * s₂⁻¹) * (a * a⁻¹) := by simp
      _ = (s₁ * a) * (s₂ * a)⁻¹ := by rw [mul_inv_rev]; group
  · rintro ⟨s₁, hs₁, t, ht, rfl⟩
    refine ⟨s₁ * a, ⟨s₁, hs₁, a, rfl, rfl⟩, (t⁻¹ * a)⁻¹,
      ⟨t⁻¹, by simpa using ht, a, rfl, (inv_inv (t⁻¹ * a)).symm⟩, ?_⟩
    calc
      (s₁ * a) * (t⁻¹ * a)⁻¹ = (s₁ * t) * (a * a⁻¹) := by
        rw [mul_inv_rev, inv_inv]
        group
      _ = s₁ * t := by simp

lemma haarGraph_shift_subset_closure {A : Type*} [CommGroup A] {S : Set A} {a : A}
    (ha : (haarGraph A S).Reachable (0, 1) (1, a⁻¹)) :
    S * {a} ⊆ (Subgroup.closure ((S * {a}) * (S * {a})⁻¹) : Set A) := by
  rw [mul_singleton_mul_inv_eq]
  obtain ⟨w⟩ := ha
  have hinv := haarWalkInv_of_walk w
  rcases hinv with ⟨h01, _⟩ | ⟨_, _, s₀, hs₀, k₀, hk₀, heq⟩ | ⟨h10, _, _⟩
  · exact False.elim (zero_ne_one h01)
  · rintro _ ⟨s, hs, a', ha', rfl⟩
    have ha'' : a' = a := ha'
    have ha_eq : a = s₀⁻¹ * k₀⁻¹ := by
      have h1 : s₀ * k₀ = a⁻¹ := by simpa using heq
      have h2 := congrArg Inv.inv h1.symm
      rwa [inv_inv, mul_inv_rev, mul_comm] at h2
    have hss : s * s₀⁻¹ ∈ Subgroup.closure (S * S⁻¹) :=
      Subgroup.subset_closure ⟨s, hs, s₀⁻¹, Set.inv_mem_inv.mpr hs₀, rfl⟩
    change s * a' ∈ Subgroup.closure (S * S⁻¹)
    rw [ha'', ha_eq, ← mul_assoc]
    exact mul_mem hss (inv_mem hk₀)
  · exact False.elim (one_ne_zero h10.symm)

/-- Explicit coset-fiber wreath isomorphism `haarGraph A (S * {a}) ≃g graphWreath
(⊥ : SimpleGraph (A ⧸ H)) (haarGraph H (Subtype.val ⁻¹' (S * {a})))` for
`H = Subgroup.closure ((S * {a}) * (S * {a})⁻¹)` when `(haarGraph A S).Reachable (0, 1) (1, a⁻¹)`.
-/
noncomputable def haarGraphDisconnectedIsoWreath {A : Type*} [CommGroup A] {S : Set A} {a : A}
    (ha : (haarGraph A S).Reachable (0, 1) (1, a⁻¹)) :
    let S' := S * {a}
    let H : Subgroup A := Subgroup.closure (S' * S'⁻¹)
    haarGraph A S' ≃g
      graphWreath (⊥ : SimpleGraph (A ⧸ H)) (haarGraph H (Subtype.val ⁻¹' S')) :=
  haarGraphSubsetIsoWreath (haarGraph_shift_subset_closure ha)

/-- **Disconnected Component Wreath Decomposition**: if `A` is abelian, `S : Set A`
is nonempty, `haarGraph A S` is disconnected, and `(haarGraph A S).Reachable (0, 1) (1, a⁻¹)`,
then for `S' := S * {a}` and `H := Subgroup.closure (S' * S'⁻¹)`:
1. `S' ⊆ H`, `H = Subgroup.closure S'`, and `H < ⊤`,
2. `(haarGraph A S').Reachable p q ↔ p.2⁻¹ * q.2 ∈ H`,
3. `(haarGraph H (Subtype.val ⁻¹' S')).Connected`, and
4. `haarGraph A S'` is isomorphic via `haarGraphDisconnectedIsoWreath ha` to
   `graphWreath (⊥ : SimpleGraph (A ⧸ H)) (haarGraph H (Subtype.val ⁻¹' S'))`. -/
theorem haarGraph_disconnected_wreath_components {A : Type*} [CommGroup A] {S : Set A}
    (hS : S.Nonempty) (hdisc : ¬ (haarGraph A S).Connected) {a : A}
    (ha : (haarGraph A S).Reachable (0, 1) (1, a⁻¹)) :
    let S' := S * {a}
    let H : Subgroup A := Subgroup.closure (S' * S'⁻¹)
    (S' ⊆ (H : Set A) ∧ H = Subgroup.closure S' ∧ H < ⊤) ∧
      (∀ p q : ZMod 2 × A, (haarGraph A S').Reachable p q ↔ p.2⁻¹ * q.2 ∈ H) ∧
      (haarGraph H (Subtype.val ⁻¹' S')).Connected ∧
      Nonempty (haarGraph A S' ≃g
        graphWreath (⊥ : SimpleGraph (A ⧸ H)) (haarGraph H (Subtype.val ⁻¹' S'))) := by
  intro S' H
  have hsub : S' ⊆ (H : Set A) := haarGraph_shift_subset_closure ha
  have hH_eq : H = Subgroup.closure S' := by
    apply le_antisymm
    · rw [Subgroup.closure_le]
      rintro _ ⟨u, hu, v, hv, rfl⟩
      have hv' : v⁻¹ ∈ S' := by simpa using hv
      exact mul_mem (Subgroup.subset_closure hu)
        (by simpa using inv_mem (Subgroup.subset_closure hv'))
    · rw [Subgroup.closure_le]
      exact hsub
  obtain ⟨s₀, hs₀⟩ := hS
  have ht₀ : s₀ * a ∈ S' := ⟨s₀, hs₀, a, rfl, rfl⟩
  have ht₀_H : s₀ * a ∈ H := hsub ht₀
  have h01_shift : ∀ x : A, (haarGraph A S').Reachable (0, x) (1, x) := fun x ↦ by
    have hr0 : (haarGraph A S').Reachable (0, x) (0, x * (s₀ * a)⁻¹) :=
      reachable_zero_of_mem_closure_mul_inv S' (H.inv_mem ht₀_H) x
    have hadj : (haarGraph A S').Adj (0, x * (s₀ * a)⁻¹) (1, x) := by
      rw [haarGraph_adj_zero_one]
      have : (x * (s₀ * a)⁻¹)⁻¹ * x = s₀ * a := by group
      rw [this]
      exact ht₀
    exact hr0.trans (SimpleGraph.Adj.reachable hadj)
  have hreach : ∀ p q : ZMod 2 × A, (haarGraph A S').Reachable p q ↔ p.2⁻¹ * q.2 ∈ H := by
    rintro ⟨i, x⟩ ⟨j, y⟩
    constructor
    · rintro ⟨w⟩
      rcases haarWalkInv_of_walk w with ⟨_, hk⟩ | ⟨_, _, t, ht, k, hk, heq⟩ |
          ⟨_, _, t, ht, k, hk, heq⟩
      · exact hk
      · rw [← heq]
        exact H.mul_mem (hsub ht) hk
      · have hyx : y⁻¹ * x ∈ H := by
          rw [← heq]
          exact H.mul_mem (hsub ht) hk
        have hinv : (y⁻¹ * x)⁻¹ = x⁻¹ * y := by group
        rw [← hinv]
        exact H.inv_mem hyx
    · intro hxy
      have hr0 : (haarGraph A S').Reachable (0, x) (0, y) := by
        have h := reachable_zero_of_mem_closure_mul_inv S' hxy x
        rwa [mul_inv_cancel_left] at h
      rcases zmodTwo_cases i with rfl | rfl <;> rcases zmodTwo_cases j with rfl | rfl
      · exact hr0
      · exact hr0.trans (h01_shift y)
      · exact (h01_shift x).symm.trans hr0
      · exact ((h01_shift x).symm.trans hr0).trans (h01_shift y)
  have hlt_top : H < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    apply hdisc
    have hconn' : (haarGraph A S').Connected :=
      ⟨fun p q ↦ (hreach p q).mpr (htop ▸ Subgroup.mem_top _)⟩
    have hmap : haarGraph A S = permMapGraph (haarRightUpper a) (haarGraph A S') := by
      rw [← permMapGraph_haarRightUpper_inv a S, ← permMapGraph_mul, mul_inv_cancel,
        permMapGraph_one]
    rw [hmap]
    refine ⟨fun p q ↦ ?_⟩
    obtain ⟨w⟩ := hconn'.preconnected ((haarRightUpper a)⁻¹ p) ((haarRightUpper a)⁻¹ q)
    have hw := w.map (isoPermMapGraph (haarRightUpper a) (haarGraph A S')).toHom
    have hp1 : (haarRightUpper a) ((haarRightUpper a)⁻¹ p) = p :=
      (haarRightUpper a).apply_symm_apply p
    have hq1 : (haarRightUpper a) ((haarRightUpper a)⁻¹ q) = q :=
      (haarRightUpper a).apply_symm_apply q
    change (permMapGraph (haarRightUpper a) (haarGraph A S')).Walk
      ((haarRightUpper a) ((haarRightUpper a)⁻¹ p))
      ((haarRightUpper a) ((haarRightUpper a)⁻¹ q)) at hw
    rw [hp1, hq1] at hw
    exact ⟨hw⟩
  have hconn_H : (haarGraph H (Subtype.val ⁻¹' S')).Connected := by
    let SH : Set H := Subtype.val ⁻¹' S'
    have hSH_cl : ∀ h : H, h ∈ Subgroup.closure (SH * SH⁻¹) := by
      intro h
      have hh : (h : A) ∈ Subgroup.closure (S' * S'⁻¹) := h.2
      have hgen : ∀ {z : A} (hz : z ∈ Subgroup.closure (S' * S'⁻¹)),
          (⟨z, hz⟩ : H) ∈ Subgroup.closure (SH * SH⁻¹) := by
        intro z hz
        refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hz
        · rintro _ ⟨u, hu, v, hv, rfl⟩
          have hv' : v⁻¹ ∈ S' := by simpa using hv
          have hv_mem : v⁻¹ ∈ H := hsub hv'
          refine Subgroup.subset_closure ⟨⟨u, hsub hu⟩, hu, ⟨v⁻¹, hv_mem⟩⁻¹, ?_, ?_⟩
          · change (⟨v⁻¹, hv_mem⟩ : H)⁻¹⁻¹ ∈ SH
            rw [inv_inv]
            exact hv'
          · apply Subtype.ext
            change u * (v⁻¹)⁻¹ = u * v
            rw [inv_inv]
        · exact one_mem _
        · intro u v hu hv ihu ihv
          exact mul_mem ihu ihv
        · intro u hu ihu
          exact inv_mem ihu
      exact hgen hh
    have ht₀_SH : (⟨s₀ * a, ht₀_H⟩ : H) ∈ SH := ht₀
    have h01_H : ∀ x : H, (haarGraph H SH).Reachable (0, x) (1, x) := fun x ↦ by
      have hr0 : (haarGraph H SH).Reachable (0, x) (0, x * (⟨s₀ * a, ht₀_H⟩ : H)⁻¹) :=
        reachable_zero_of_mem_closure_mul_inv SH (hSH_cl _) x
      have hadj : (haarGraph H SH).Adj (0, x * (⟨s₀ * a, ht₀_H⟩ : H)⁻¹) (1, x) := by
        rw [haarGraph_adj_zero_one]
        have : (x * (⟨s₀ * a, ht₀_H⟩ : H)⁻¹)⁻¹ * x = ⟨s₀ * a, ht₀_H⟩ := by group
        rw [this]
        exact ht₀_SH
      exact hr0.trans (SimpleGraph.Adj.reachable hadj)
    refine ⟨fun ⟨i, x⟩ ⟨j, y⟩ ↦ ?_⟩
    have hr0 : (haarGraph H SH).Reachable (0, x) (0, y) := by
      have h := reachable_zero_of_mem_closure_mul_inv SH (hSH_cl (x⁻¹ * y)) x
      rwa [mul_inv_cancel_left] at h
    rcases zmodTwo_cases i with rfl | rfl <;> rcases zmodTwo_cases j with rfl | rfl
    · exact hr0
    · exact hr0.trans (h01_H y)
    · exact (h01_H x).symm.trans hr0
    · exact ((h01_H x).symm.trans hr0).trans (h01_H y)
  exact ⟨⟨hsub, hH_eq, hlt_top⟩, hreach, hconn_H, ⟨haarGraphDisconnectedIsoWreath ha⟩⟩

end DisconnectedComponents

end Papers.arxiv_2411_07652
