module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diane Castonguay, Elisângela S. Dias,
   Fernanda N. Mesquita, Julliano R. Nascimento, "Computing a 3-role assignment is
   polynomial-time solvable on complementary prisms", arXiv:2402.06068 (v1),
   https://arxiv.org/abs/2402.06068v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Caterpillar.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Combinatorics.SimpleGraph.Sum

import Mathlib.Tactic.FinCases

/-!
# Complementary Prisms, Role Assignments, and Small-Graph Witnesses

Defines the complementary prism `complementaryPrism G` of a simple graph `G`, `R`-role
assignments `IsRoleAssignment` / `HasRoleAssignment` onto a looped role graph `R : LoopedGraph W`,
$r$-role assignability `HasKRoleAssignment`, the ten canonical 3-vertex connected role graphs
`roleGraph3₁` through `roleGraph3₁₀` from Figure 1 (`Grafos_Hs.eps`), classification of connected
3-vertex role graphs, and the explicit role-assignment witnesses for $C_5\overline{C_5}$ and
$K_2^3\overline{K_2^3}$.

## Main declarations

* `complementaryPrism`, `complementaryPrism_adj_*`, `complementaryPrismComplIso`,
  `complementaryPrismIsoOfIso`, `connected_complementaryPrism`
* `loopedNeighborSet`, `IsRoleAssignment`, `HasRoleAssignment`, `HasKRoleAssignment`
* `roleGraph3₁` .. `roleGraph3₁₀`, `roleGraph3₁_adj`, `roleGraph3₂_adj`, `roleGraph3₃_adj`,
  `roleGraph3₄_adj`, `roleGraph3₅_adj`, `roleGraph3₆_adj`, `roleGraph3₇_adj`, `roleGraph3₈_adj`,
  `roleGraph3₉_adj`, `roleGraph3₁₀_adj`, `connected_roleGraph_fin_three_iso`
* `copiesK2`, `hasRoleAssignment_c5_roleGraph3₂`, `hasRoleAssignment_k2_three_roleGraph3₇`

## Source correspondence

Corresponds to `prisma_polinimial-dmtcs.tex` (`arXiv:2402.06068v1`,
Section 2 and Figures 1, 2, and 3).

## Formalization Notes

None. The text at lines 630–632 momentarily describes `R_{3,2}` as having loops at roles 2 and 3,
whereas Figure 1 (`Grafos_Hs.eps`) and line 450 establish that `R_{3,2}` has a self-loop only at
role 3 (while `R_{3,4}` has self-loops at roles 2 and 3). We follow Figure 1 consistently.
-/

public section

namespace Papers.arxiv_2402_06068

open SimpleGraph

/-- An undirected graph on vertex type `V` that may contain self-loops, encoded as a symmetric
adjacency relation `Adj : V → V → Prop`. -/
@[expose] def LoopedGraph (V : Type*) : Type _ :=
  { Adj : V → V → Prop // Std.Symm Adj }

namespace LoopedGraph

variable {V W : Type*}

/-- Adjacency relation of a looped graph. -/
@[expose] def Adj (R : LoopedGraph V) : V → V → Prop := R.1

/-- Symmetry of adjacency in a looped graph. -/
theorem adj_symm (R : LoopedGraph V) {u v : V} (h : R.Adj u v) : R.Adj v u := R.2.symm _ _ h

/-- Isomorphism of looped graphs as a relation isomorphism of adjacency relations. -/
abbrev Iso (R₁ : LoopedGraph V) (R₂ : LoopedGraph W) := RelIso R₁.Adj R₂.Adj

/-- Identity isomorphism of a looped graph. -/
abbrev Iso.refl {R : LoopedGraph V} : R.Iso R := RelIso.refl R.Adj

/-- Inverse isomorphism of looped graphs. -/
abbrev Iso.symm {R₁ : LoopedGraph V} {R₂ : LoopedGraph W} (f : R₁.Iso R₂) : R₂.Iso R₁ :=
  RelIso.symm f

/-- Adjacency-preservation characterization of looped-graph isomorphisms. -/
theorem Iso.map_adj_iff {R₁ : LoopedGraph V} {R₂ : LoopedGraph W} (f : R₁.Iso R₂) {u v : V} :
    R₂.Adj (f u) (f v) ↔ R₁.Adj u v := f.map_rel_iff

/-- The underlying loopless simple graph obtained by discarding self-loops. -/
@[expose] def toSimpleGraph (R : LoopedGraph V) : SimpleGraph V where
  Adj u v := R.Adj u v ∧ u ≠ v
  symm := ⟨fun _ _ h ↦ ⟨R.adj_symm h.1, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.2 rfl⟩

/-- Adjacency in `R.toSimpleGraph` holds iff `R.Adj u v ∧ u ≠ v`. -/
theorem toSimpleGraph_adj (R : LoopedGraph V) (u v : V) :
    R.toSimpleGraph.Adj u v ↔ R.Adj u v ∧ u ≠ v := Iff.rfl

/-- The set of vertices carrying a self-loop in `R`. -/
@[expose] def loopSet (R : LoopedGraph V) : Set V := {w | R.Adj w w}

/-- Membership in `R.loopSet` is equivalent to a self-loop `R.Adj w w`. -/
@[simp]
theorem mem_loopSet {R : LoopedGraph V} {w : V} : w ∈ R.loopSet ↔ R.Adj w w := Iff.rfl

end LoopedGraph

/-- Adjoins self-loops at vertices in `S` to a simple graph `G`. -/
@[expose] def withLoops {V : Type*} (G : SimpleGraph V) (S : Set V) : LoopedGraph V :=
  ⟨fun u v ↦ (u = v ∧ u ∈ S) ∨ G.Adj u v, ⟨by
    intro u v h
    rcases h with ⟨rfl, hu⟩ | huv
    · exact Or.inl ⟨rfl, hu⟩
    · exact Or.inr (G.adj_symm huv)⟩⟩

/-- Adjacency characterization for `withLoops G S`. -/
theorem withLoops_adj {V : Type*} {G : SimpleGraph V} {S : Set V} {u v : V} :
    (withLoops G S).Adj u v ↔ (u = v ∧ u ∈ S) ∨ G.Adj u v := Iff.rfl

/-- Reconstructing a looped graph from its underlying simple graph and loop set. -/
theorem LoopedGraph.toSimpleGraph_withLoops_loopSet {V : Type*} (R : LoopedGraph V) :
    withLoops R.toSimpleGraph R.loopSet = R := by
  apply Subtype.ext
  funext u v
  apply propext
  constructor
  · rintro (⟨rfl, hu⟩ | ⟨huv, _⟩)
    · exact hu
    · exact huv
  · intro huv
    by_cases h : u = v
    · exact Or.inl ⟨h, h ▸ huv⟩
    · exact Or.inr ⟨huv, h⟩

/-! ### 1. Complementary Prisms -/

section ComplementaryPrism

variable {V W : Type*}

/-- The complementary prism `G\overline{G}` of a simple graph `G : SimpleGraph V` on `V ⊕ V`,
combining `G` on `.inl` vertices, `Gᶜ` on `.inr` vertices, and the matching `{inl v, inr v}`. -/
@[expose] def complementaryPrism (G : SimpleGraph V) : SimpleGraph (V ⊕ V) where
  Adj
    | .inl u, .inl v => G.Adj u v
    | .inr u, .inr v => Gᶜ.Adj u v
    | .inl u, .inr v => u = v
    | .inr u, .inl v => u = v
  symm := ⟨by
    rintro (u | u) (v | v) h
    · exact G.adj_symm h
    · exact h.symm
    · exact h.symm
    · exact Gᶜ.adj_symm h⟩
  loopless := ⟨by
    rintro (v | v) h
    · exact G.loopless.irrefl v h
    · exact Gᶜ.loopless.irrefl v h⟩

/-- Definitional expansion of `complementaryPrism`. -/
theorem complementaryPrism_def (G : SimpleGraph V) :
    (complementaryPrism G).Adj = fun x y ↦ match x, y with
      | .inl u, .inl v => G.Adj u v
      | .inr u, .inr v => Gᶜ.Adj u v
      | .inl u, .inr v => u = v
      | .inr u, .inl v => u = v := rfl

@[simp, grind =]
theorem complementaryPrism_adj_inl_inl (G : SimpleGraph V) (u v : V) :
    (complementaryPrism G).Adj (.inl u) (.inl v) ↔ G.Adj u v := Iff.rfl

@[simp, grind =]
theorem complementaryPrism_adj_inr_inr (G : SimpleGraph V) (u v : V) :
    (complementaryPrism G).Adj (.inr u) (.inr v) ↔ Gᶜ.Adj u v := Iff.rfl

@[simp, grind =]
theorem complementaryPrism_adj_inl_inr (G : SimpleGraph V) (u v : V) :
    (complementaryPrism G).Adj (.inl u) (.inr v) ↔ u = v := Iff.rfl

@[simp, grind =]
theorem complementaryPrism_adj_inr_inl (G : SimpleGraph V) (u v : V) :
    (complementaryPrism G).Adj (.inr u) (.inl v) ↔ u = v := Iff.rfl

/-- Characterization of `(complementaryPrism G).neighborSet (.inl v)`. -/
theorem complementaryPrism_neighborSet_inl (G : SimpleGraph V) (v : V) :
    (complementaryPrism G).neighborSet (.inl v) =
      insert (.inr v) (Sum.inl '' G.neighborSet v) := by
  ext (w | w)
  · simp [SimpleGraph.mem_neighborSet]
  · simp [SimpleGraph.mem_neighborSet, eq_comm]

/-- Characterization of `(complementaryPrism G).neighborSet (.inr v)`. -/
theorem complementaryPrism_neighborSet_inr (G : SimpleGraph V) (v : V) :
    (complementaryPrism G).neighborSet (.inr v) =
      insert (.inl v) (Sum.inr '' Gᶜ.neighborSet v) := by
  ext (w | w)
  · simp [SimpleGraph.mem_neighborSet, eq_comm]
  · simp [SimpleGraph.mem_neighborSet]

/-- Canonical graph isomorphism between `Gᶜ\overline{Gᶜ}` and `G\overline{G}` swapping sides. -/
@[expose] def complementaryPrismComplIso (G : SimpleGraph V) :
    complementaryPrism Gᶜ ≃g complementaryPrism G where
  toEquiv := Equiv.sumComm V V
  map_rel_iff' {x y} := by
    rcases x with u | u <;> rcases y with v | v <;> simp [compl_compl]

@[simp]
theorem complementaryPrismComplIso_apply_inl (G : SimpleGraph V) (v : V) :
    complementaryPrismComplIso G (.inl v) = .inr v := rfl

@[simp]
theorem complementaryPrismComplIso_apply_inr (G : SimpleGraph V) (v : V) :
    complementaryPrismComplIso G (.inr v) = .inl v := rfl

/-- Graph isomorphism on `G` lifts functorially to an isomorphism of complementary prisms. -/
@[expose] def complementaryPrismIsoOfIso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    complementaryPrism G ≃g complementaryPrism H where
  toEquiv := e.toEquiv.sumCongr e.toEquiv
  map_rel_iff' {x y} := by
    rcases x with u | u <;> rcases y with v | v <;>
      simp [e.map_adj_iff, SimpleGraph.compl_adj, e.injective.eq_iff]

@[simp]
theorem complementaryPrismIsoOfIso_apply_inl {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) : complementaryPrismIsoOfIso e (.inl v) = .inl (e v) := rfl

@[simp]
theorem complementaryPrismIsoOfIso_apply_inr {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) : complementaryPrismIsoOfIso e (.inr v) = .inr (e v) := rfl

/-- For every nonempty simple graph `G`, its complementary prism `complementaryPrism G` is
connected. -/
theorem connected_complementaryPrism [Nonempty V] (G : SimpleGraph V) :
    (complementaryPrism G).Connected := by
  refine SimpleGraph.connected_iff _ |>.mpr ⟨fun x y ↦ ?_, ⟨.inl (Classical.arbitrary V)⟩⟩
  have hmatch : ∀ v : V, (complementaryPrism G).Reachable (.inl v) (.inr v) := fun v ↦
    ((complementaryPrism_adj_inl_inr G v v).mpr rfl).reachable
  have hleft : ∀ u v : V, (complementaryPrism G).Reachable (.inl u) (.inl v) := fun u v ↦ by
    by_cases huv : u = v
    · subst huv; exact SimpleGraph.Reachable.refl _
    · by_cases hadj : G.Adj u v
      · exact ((complementaryPrism_adj_inl_inl G u v).mpr hadj).reachable
      · have hcadj : (complementaryPrism G).Adj (.inr u) (.inr v) :=
          (complementaryPrism_adj_inr_inr G u v).mpr ⟨huv, hadj⟩
        exact (hmatch u).trans (hcadj.reachable.trans (hmatch v).symm)
  rcases x with u | u <;> rcases y with v | v
  · exact hleft u v
  · exact (hleft u v).trans (hmatch v)
  · exact (hmatch u).symm.trans (hleft u v)
  · exact (hmatch u).symm.trans ((hleft u v).trans (hmatch v))

end ComplementaryPrism

/-! ### 2. Role Assignments on Looped Graphs -/

section RoleAssignment

variable {U V W : Type*}

/-- The closed-with-loops neighborhood `{w | R.Adj r w}` of a vertex `r` in a looped graph `R`. -/
@[expose] def loopedNeighborSet (R : LoopedGraph W) (r : W) : Set W := {w | R.Adj r w}

theorem loopedNeighborSet_def (R : LoopedGraph W) (r : W) :
    loopedNeighborSet R r = {w | R.Adj r w} := rfl

@[simp, grind =]
theorem mem_loopedNeighborSet_iff {R : LoopedGraph W} {r w : W} :
    w ∈ loopedNeighborSet R r ↔ R.Adj r w := Iff.rfl

/-- An `R`-role assignment of a simple graph `G` onto a looped graph `R` is a surjective map
`p : V → W` such that `p '' G.neighborSet v = loopedNeighborSet R (p v)` for every vertex `v`. -/
@[expose] def IsRoleAssignment (G : SimpleGraph V) (R : LoopedGraph W) (p : V → W) : Prop :=
  Function.Surjective p ∧ ∀ v : V, p '' G.neighborSet v = loopedNeighborSet R (p v)

theorem isRoleAssignment_def (G : SimpleGraph V) (R : LoopedGraph W) (p : V → W) :
    IsRoleAssignment G R p =
      (Function.Surjective p ∧ ∀ v : V, p '' G.neighborSet v = loopedNeighborSet R (p v)) := rfl

@[simp, grind =]
theorem isRoleAssignment_iff {G : SimpleGraph V} {R : LoopedGraph W} {p : V → W} :
    IsRoleAssignment G R p ↔
      Function.Surjective p ∧ ∀ v : V, p '' G.neighborSet v = loopedNeighborSet R (p v) := Iff.rfl

/-- Convenience characterization of `IsRoleAssignment G R p` by explicit witnesses. -/
theorem isRoleAssignment_iff_forall {G : SimpleGraph V} {R : LoopedGraph W} {p : V → W} :
    IsRoleAssignment G R p ↔
      Function.Surjective p ∧
        (∀ u v : V, G.Adj u v → R.Adj (p u) (p v)) ∧
        (∀ v : V, ∀ w : W, R.Adj (p v) w → ∃ u : V, G.Adj v u ∧ p u = w) := by
  constructor
  · rintro ⟨hsurj, hN⟩
    refine ⟨hsurj, fun u v huv ↦ ?_, fun v w hr ↦ ?_⟩
    · have hmem : p v ∈ loopedNeighborSet R (p u) := by
        rw [← hN u]; exact ⟨v, huv, rfl⟩
      exact hmem
    · have hmem : w ∈ p '' G.neighborSet v := by
        rw [hN v]; exact hr
      exact hmem
  · rintro ⟨hsurj, hfwd, hback⟩
    refine ⟨hsurj, fun v ↦ Set.ext fun w ↦ ⟨?_, ?_⟩⟩
    · rintro ⟨u, hu, rfl⟩; exact hfwd v u hu
    · intro hr; exact hback v w hr

/-- A simple graph `G` has an `R`-role assignment if there exists `p : V → W` satisfying
`IsRoleAssignment G R p`. -/
@[expose] def HasRoleAssignment (G : SimpleGraph V) (R : LoopedGraph W) : Prop :=
  ∃ p : V → W, IsRoleAssignment G R p

theorem hasRoleAssignment_def (G : SimpleGraph V) (R : LoopedGraph W) :
    HasRoleAssignment G R = ∃ p : V → W, IsRoleAssignment G R p := rfl

@[simp, grind =]
theorem hasRoleAssignment_iff {G : SimpleGraph V} {R : LoopedGraph W} :
    HasRoleAssignment G R ↔ ∃ p : V → W, IsRoleAssignment G R p := Iff.rfl

/-- A simple graph `G` has an `r`-role assignment if it admits an `R`-role assignment for some
role graph `R : LoopedGraph (Fin r)`. -/
@[expose] def HasKRoleAssignment (G : SimpleGraph V) (r : ℕ) : Prop :=
  ∃ R : LoopedGraph (Fin r), HasRoleAssignment G R

theorem hasKRoleAssignment_def (G : SimpleGraph V) (r : ℕ) :
    HasKRoleAssignment G r = ∃ R : LoopedGraph (Fin r), HasRoleAssignment G R := rfl

@[simp, grind =]
theorem hasKRoleAssignment_iff {G : SimpleGraph V} {r : ℕ} :
    HasKRoleAssignment G r ↔ ∃ R : LoopedGraph (Fin r), HasRoleAssignment G R := Iff.rfl

/-- Transport of an `R`-role assignment along a graph isomorphism `e : G ≃g H` and a looped-graph
isomorphism `f : R.Iso R'`. -/
theorem IsRoleAssignment.comp_iso {G : SimpleGraph V} {H : SimpleGraph U}
    {R : LoopedGraph W} {R' : LoopedGraph W} (e : G ≃g H) (f : R.Iso R')
    {p : V → W} (hp : IsRoleAssignment G R p) :
    IsRoleAssignment H R' (fun x ↦ f (p (e.symm x))) := by
  rw [isRoleAssignment_iff_forall] at hp ⊢
  rcases hp with ⟨hsurj, hfwd, hback⟩
  refine ⟨f.surjective.comp (hsurj.comp e.symm.surjective), ?_, ?_⟩
  · intro u v huv
    exact f.map_adj_iff.mpr (hfwd _ _ (e.symm.map_adj_iff.mpr huv))
  · intro v w hr
    obtain ⟨u, hu, hpu⟩ := hback (e.symm v) (f.symm w) (f.map_adj_iff.mp (by simpa using hr))
    refine ⟨e u, ?_, by simp [hpu]⟩
    simpa using e.map_adj_iff.mpr hu

/-- Graph isomorphism invariance of `HasRoleAssignment G R`. -/
theorem hasRoleAssignment_iff_of_iso {G : SimpleGraph V} {H : SimpleGraph U} (e : G ≃g H)
    (R : LoopedGraph W) : HasRoleAssignment G R ↔ HasRoleAssignment H R := by
  refine ⟨fun ⟨p, hp⟩ ↦ ⟨fun x ↦ p (e.symm x), hp.comp_iso e LoopedGraph.Iso.refl⟩,
    fun ⟨q, hq⟩ ↦ ⟨fun x ↦ q (e x), ?_⟩⟩
  simpa using hq.comp_iso e.symm LoopedGraph.Iso.refl

/-- Looped-graph isomorphism invariance of `HasRoleAssignment G R` in the role graph. -/
theorem hasRoleAssignment_iff_of_roleIso (G : SimpleGraph V) {R₁ : LoopedGraph W}
    {R₂ : LoopedGraph U} (f : R₁.Iso R₂) : HasRoleAssignment G R₁ ↔ HasRoleAssignment G R₂ := by
  constructor
  · rintro ⟨p, hp⟩
    rw [isRoleAssignment_iff_forall] at hp
    refine ⟨f ∘ p, isRoleAssignment_iff_forall.mpr ⟨f.surjective.comp hp.1, ?_, ?_⟩⟩
    · intro u v huv; exact f.map_adj_iff.mpr (hp.2.1 u v huv)
    · intro v w hr
      obtain ⟨u, hu, hpu⟩ := hp.2.2 v (f.symm w) (f.map_adj_iff.mp (by simpa using hr))
      exact ⟨u, hu, by simp [hpu]⟩
  · rintro ⟨p, hp⟩
    rw [isRoleAssignment_iff_forall] at hp
    refine ⟨f.symm ∘ p, isRoleAssignment_iff_forall.mpr ⟨f.symm.surjective.comp hp.1, ?_, ?_⟩⟩
    · intro u v huv; exact f.symm.map_adj_iff.mpr (hp.2.1 u v huv)
    · intro v w hr
      obtain ⟨u, hu, hpu⟩ := hp.2.2 v (f w) (f.symm.map_adj_iff.mp (by simpa using hr))
      exact ⟨u, hu, by simp [hpu]⟩

/-- Graph isomorphism invariance of `HasKRoleAssignment G r`. -/
theorem hasKRoleAssignment_iff_of_iso {G : SimpleGraph V} {H : SimpleGraph U} (e : G ≃g H) (r : ℕ) :
    HasKRoleAssignment G r ↔ HasKRoleAssignment H r :=
  exists_congr fun R ↦ hasRoleAssignment_iff_of_iso e R

/-- Complement-symmetry of `r`-role assignability for complementary prisms:
`complementaryPrism Gᶜ` and `complementaryPrism G` have the same role assignments. -/
theorem hasRoleAssignment_compl_prism_iff (G : SimpleGraph V) (R : LoopedGraph W) :
    HasRoleAssignment (complementaryPrism Gᶜ) R ↔ HasRoleAssignment (complementaryPrism G) R :=
  hasRoleAssignment_iff_of_iso (complementaryPrismComplIso G) R

/-- Complement-symmetry of `r`-role assignability for complementary prisms. -/
theorem hasKRoleAssignment_compl_prism_iff (G : SimpleGraph V) (r : ℕ) :
    HasKRoleAssignment (complementaryPrism Gᶜ) r ↔ HasKRoleAssignment (complementaryPrism G) r :=
  hasKRoleAssignment_iff_of_iso (complementaryPrismComplIso G) r

/-- If `G` admits an `R`-role assignment and `G` is connected, then any two vertices of `W`
are reachable in `R.toSimpleGraph`, and `R.toSimpleGraph` is connected when `Nonempty W`. -/
theorem IsRoleAssignment.connected_toSimpleGraph {G : SimpleGraph V} {R : LoopedGraph W}
    {p : V → W} (hp : IsRoleAssignment G R p) (hG : G.Connected) :
    R.toSimpleGraph.Connected := by
  obtain ⟨v₀⟩ := hG.nonempty
  refine SimpleGraph.connected_iff _ |>.mpr ⟨fun a b ↦ ?_, ⟨p v₀⟩⟩
  obtain ⟨u, rfl⟩ := hp.1 a
  obtain ⟨v, rfl⟩ := hp.1 b
  obtain ⟨w⟩ := hG.preconnected u v
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons x y z hxy _ ih =>
    have hadj : R.Adj (p x) (p y) := (isRoleAssignment_iff_forall.mp hp).2.1 x y hxy
    by_cases heq : p x = p y
    · exact heq ▸ ih
    · exact ((R.toSimpleGraph_adj (p x) (p y)).mpr ⟨hadj, heq⟩).reachable.trans ih

/-- If `G` admits an `R`-role assignment where `R.toSimpleGraph` is bipartite and `R` has no
self-loops (`∀ w, ¬ R.Adj w w`), then `G` is bipartite. -/
theorem IsRoleAssignment.isBipartite_of_isBipartite {G : SimpleGraph V} {R : LoopedGraph W}
    {p : V → W} (hp : IsRoleAssignment G R p) (hR : R.toSimpleGraph.IsBipartite)
    (hloopless : ∀ w : W, ¬ R.Adj w w) : G.IsBipartite := by
  obtain ⟨c⟩ := hR
  refine ⟨⟨fun v ↦ c (p v), fun {u v} huv ↦ ?_⟩⟩
  have hadj : R.Adj (p u) (p v) := (isRoleAssignment_iff_forall.mp hp).2.1 u v huv
  have hne : p u ≠ p v := fun heq ↦ hloopless (p u) (heq ▸ hadj)
  exact c.valid ((R.toSimpleGraph_adj (p u) (p v)).mpr ⟨hadj, hne⟩)

end RoleAssignment

/-! ### 3. The Ten Connected Three-Vertex Role Graphs (Figure 1) -/

section RoleGraphs3

/-- The 3-vertex path graph `0 - 1 - 2` on `Fin 3` (`cycleGraph` or `starGraph 1`). -/
abbrev pathThreeGraph : SimpleGraph (Fin 3) := SimpleGraph.starGraph 1

/-- The 3-vertex complete graph `0 - 1 - 2 - 0` on `Fin 3`. -/
abbrev triangleThreeGraph : SimpleGraph (Fin 3) := ⊤

/-- `R_{3,1}`: path `0 - 1 - 2` with no self-loops. -/
def roleGraph3₁ : LoopedGraph (Fin 3) := withLoops pathThreeGraph ∅

/-- `R_{3,2}`: path `0 - 1 - 2` with a self-loop at `2` (role 3). -/
def roleGraph3₂ : LoopedGraph (Fin 3) := withLoops pathThreeGraph {2}

/-- `R_{3,3}`: path `0 - 1 - 2` with a self-loop at `1` (role 2). -/
def roleGraph3₃ : LoopedGraph (Fin 3) := withLoops pathThreeGraph {1}

/-- `R_{3,4}`: path `0 - 1 - 2` with self-loops at `1` and `2` (roles 2 and 3). -/
def roleGraph3₄ : LoopedGraph (Fin 3) := withLoops pathThreeGraph {1, 2}

/-- `R_{3,5}`: path `0 - 1 - 2` with self-loops at `0` and `2` (roles 1 and 3). -/
def roleGraph3₅ : LoopedGraph (Fin 3) := withLoops pathThreeGraph {0, 2}

/-- `R_{3,6}`: path `0 - 1 - 2` with self-loops at `0`, `1`, and `2`. -/
def roleGraph3₆ : LoopedGraph (Fin 3) := withLoops pathThreeGraph Set.univ

/-- `R_{3,7}`: triangle `0 - 1 - 2 - 0` with no self-loops. -/
def roleGraph3₇ : LoopedGraph (Fin 3) := withLoops triangleThreeGraph ∅

/-- `R_{3,8}`: triangle `0 - 1 - 2 - 0` with a self-loop at `1` (role 2). -/
def roleGraph3₈ : LoopedGraph (Fin 3) := withLoops triangleThreeGraph {1}

/-- `R_{3,9}`: triangle `0 - 1 - 2 - 0` with self-loops at `1` and `2` (roles 2 and 3). -/
def roleGraph3₉ : LoopedGraph (Fin 3) := withLoops triangleThreeGraph {1, 2}

/-- `R_{3,10}`: triangle `0 - 1 - 2 - 0` with self-loops at `0`, `1`, and `2`. -/
def roleGraph3₁₀ : LoopedGraph (Fin 3) := withLoops triangleThreeGraph Set.univ

lemma roleGraph3₁_adj (x y : Fin 3) :
    roleGraph3₁.Adj x y ↔ x ≠ y ∧ (x = 1 ∨ y = 1) := by
  simp [roleGraph3₁, withLoops_adj]

lemma roleGraph3₂_adj (x y : Fin 3) :
    roleGraph3₂.Adj x y ↔ (x = y ∧ x = 2) ∨ (x ≠ y ∧ (x = 1 ∨ y = 1)) := by
  simp [roleGraph3₂, withLoops_adj]

lemma roleGraph3₃_adj (x y : Fin 3) :
    roleGraph3₃.Adj x y ↔ (x = y ∧ x = 1) ∨ (x ≠ y ∧ (x = 1 ∨ y = 1)) := by
  simp [roleGraph3₃, withLoops_adj]

lemma roleGraph3₄_adj (x y : Fin 3) :
    roleGraph3₄.Adj x y ↔ (x = y ∧ (x = 1 ∨ x = 2)) ∨ (x ≠ y ∧ (x = 1 ∨ y = 1)) := by
  simp [roleGraph3₄, withLoops_adj]

lemma roleGraph3₅_adj (x y : Fin 3) :
    roleGraph3₅.Adj x y ↔ (x = y ∧ (x = 0 ∨ x = 2)) ∨ (x ≠ y ∧ (x = 1 ∨ y = 1)) := by
  simp [roleGraph3₅, withLoops_adj]

lemma roleGraph3₆_adj (x y : Fin 3) :
    roleGraph3₆.Adj x y ↔ x = y ∨ (x = 1 ∨ y = 1) := by
  simp [roleGraph3₆, withLoops_adj]; tauto

lemma roleGraph3₇_adj (x y : Fin 3) :
    roleGraph3₇.Adj x y ↔ x ≠ y := by
  simp [roleGraph3₇, withLoops_adj]

lemma roleGraph3₈_adj (x y : Fin 3) :
    roleGraph3₈.Adj x y ↔ (x = y ∧ x = 1) ∨ x ≠ y := by
  simp [roleGraph3₈, withLoops_adj]

lemma roleGraph3₉_adj (x y : Fin 3) :
    roleGraph3₉.Adj x y ↔ (x = y ∧ (x = 1 ∨ x = 2)) ∨ x ≠ y := by
  simp [roleGraph3₉, withLoops_adj]

lemma roleGraph3₁₀_adj (x y : Fin 3) : roleGraph3₁₀.Adj x y := by
  simp [roleGraph3₁₀, withLoops_adj]; tauto

private def swapFin3 (i j : Fin 3) : Equiv.Perm (Fin 3) := Equiv.swap i j

private lemma path_iso_of_adj_center (G : SimpleGraph (Fin 3))
    {c a b : Fin 3} (hca : c ≠ a) (hcb : c ≠ b) (hab : a ≠ b)
    (hc1 : G.Adj c a) (hc2 : G.Adj c b) (hno : ¬ G.Adj a b) :
    ∃ e : G ≃g pathThreeGraph, e c = 1 := by
  let f : Fin 3 → Fin 3 := fun x ↦ if x = c then 1 else if x = a then 0 else 2
  have hf_inj : Function.Injective f := by
    have haux : ∀ c a b x y : Fin 3, c ≠ a → c ≠ b → a ≠ b →
        (if x = c then (1 : Fin 3) else if x = a then 0 else 2) =
        (if y = c then 1 else if y = a then 0 else 2) → x = y := by decide
    exact fun x y hxy ↦ haux c a b x y hca hcb hab hxy
  let eqv : Fin 3 ≃ Fin 3 := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf_inj, rfl⟩)
  refine ⟨⟨eqv, ?_⟩, ?_⟩
  · intro x y
    have hfc : f c = 1 := by simp [f]
    have hfa : f a = 0 := by simp [f, hca.symm]
    have hfb : f b = 2 := by simp [f, hcb.symm, hab.symm]
    have hnot_yx : ¬ G.Adj b a := fun h ↦ hno h.symm
    have hall : ∀ c a b z : Fin 3, c ≠ a → c ≠ b → a ≠ b → z = c ∨ z = a ∨ z = b := by decide
    rcases hall c a b x hca hcb hab with hxc | hxa | hxb <;>
      rcases hall c a b y hca hcb hab with hyc | hya | hyb
    · simp [eqv, hxc, hyc, hfc]
    · simp [eqv, hxc, hya, hfc, hfa, hc1]
    · simp [eqv, hxc, hyb, hfc, hfb, hc2]
    · simp [eqv, hxa, hyc, hfa, hfc, hc1.symm]
    · simp [eqv, hxa, hya, hfa]
    · simp [eqv, hxa, hyb, hfa, hfb, hno]
    · simp [eqv, hxb, hyc, hfb, hfc, hc2.symm]
    · simp [eqv, hxb, hya, hfb, hfa, hnot_yx]
    · simp [eqv, hxb, hyb, hfb]
  · simp [eqv, f]

/-- Any connected 3-vertex looped graph `R : LoopedGraph (Fin 3)` is isomorphic to one of the
ten canonical role graphs `roleGraph3₁` through `roleGraph3₁₀`. -/
theorem connected_roleGraph_fin_three_iso (R : LoopedGraph (Fin 3))
    (hconn : R.toSimpleGraph.Connected) :
    Nonempty (R.Iso roleGraph3₁) ∨ Nonempty (R.Iso roleGraph3₂) ∨
    Nonempty (R.Iso roleGraph3₃) ∨ Nonempty (R.Iso roleGraph3₄) ∨
    Nonempty (R.Iso roleGraph3₅) ∨ Nonempty (R.Iso roleGraph3₆) ∨
    Nonempty (R.Iso roleGraph3₇) ∨ Nonempty (R.Iso roleGraph3₈) ∨
    Nonempty (R.Iso roleGraph3₉) ∨ Nonempty (R.Iso roleGraph3₁₀) := by
  classical
  let G := R.toSimpleGraph
  have hR_eq : R = withLoops G R.loopSet := R.toSimpleGraph_withLoops_loopSet.symm
  let liftIso {H : SimpleGraph (Fin 3)} {S : Set (Fin 3)}
      (e : G ≃g H) (he : e '' R.loopSet = S) : R.Iso (withLoops H S) :=
    { toEquiv := e.toEquiv
      map_rel_iff' := fun {u v} ↦ by
        rw [hR_eq, withLoops_adj, withLoops_adj]
        have hmem : e u ∈ S ↔ u ∈ R.loopSet := by
          rw [← he]; exact e.injective.mem_set_image
        simp [e.injective.eq_iff, hmem, e.map_adj_iff] }
  by_cases htop : G = ⊤
  · let eTop : G ≃g triangleThreeGraph := ⟨Equiv.refl _, fun {u v} ↦ by simp [htop]⟩
    have hcases : ∀ (l0 l1 l2 : Bool),
        (l0 = decide (R.Adj 0 0)) → (l1 = decide (R.Adj 1 1)) → (l2 = decide (R.Adj 2 2)) →
        Nonempty (R.Iso roleGraph3₇) ∨ Nonempty (R.Iso roleGraph3₈) ∨
        Nonempty (R.Iso roleGraph3₉) ∨ Nonempty (R.Iso roleGraph3₁₀) := by
      intro l0 l1 l2 h0 h1 h2
      let mkIso (σ : Equiv.Perm (Fin 3)) : G ≃g triangleThreeGraph :=
        eTop.trans ⟨σ, fun {u v} ↦ by simp⟩
      have img_loop (σ : Equiv.Perm (Fin 3)) :
          ((mkIso σ) '' R.loopSet) = {w | R.Adj (σ.symm w) (σ.symm w)} := by
        ext w
        simp only [Set.mem_image, RelIso.coe_fn_mk, mkIso, RelIso.trans_apply,
          eTop, Set.mem_ofPred_eq]
        exact ⟨fun ⟨x, hx, hxw⟩ ↦ hxw ▸ by simpa using hx,
          fun hw ↦ ⟨σ.symm w, hw, by simp⟩⟩
      have h0' : R.Adj 0 0 ↔ l0 = true := by simp [h0]
      have h1' : R.Adj 1 1 ↔ l1 = true := by simp [h1]
      have h2' : R.Adj 2 2 ↔ l2 = true := by simp [h2]
      have hfin : ∀ w : Fin 3, R.Adj w w ↔
          (match w with | 0 => l0 | 1 => l1 | 2 => l2) = true := by
        intro w; fin_cases w <;> simp [h0', h1', h2']
      have hclose : ∀ (σ : Equiv.Perm (Fin 3)) (S : Set (Fin 3)),
          (∀ w : Fin 3, (match σ.symm w with | 0 => l0 | 1 => l1 | 2 => l2) = true ↔ w ∈ S) →
          (mkIso σ) '' R.loopSet = S := by
        intro σ S hS
        ext w
        rw [img_loop, Set.mem_ofPred_eq, hfin, hS]
      cases l0 <;> cases l1 <;> cases l2
      · exact Or.inl ⟨liftIso (mkIso (Equiv.refl _))
          (hclose _ _ fun w ↦ by fin_cases w <;> simp)⟩
      · exact Or.inr (Or.inl ⟨liftIso (mkIso (Equiv.swap 1 2))
          (hclose _ _ fun w ↦ by fin_cases w <;> simp [Equiv.swap_apply_def])⟩)
      · exact Or.inr (Or.inl ⟨liftIso (mkIso (Equiv.refl _))
          (hclose _ _ fun w ↦ by fin_cases w <;> simp)⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨liftIso (mkIso (Equiv.refl _))
          (hclose _ _ fun w ↦ by fin_cases w <;> simp)⟩))
      · exact Or.inr (Or.inl ⟨liftIso (mkIso (Equiv.swap 0 1))
          (hclose _ _ fun w ↦ by fin_cases w <;> simp [Equiv.swap_apply_def])⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨liftIso (mkIso (Equiv.swap 0 1))
          (hclose _ _ fun w ↦ by fin_cases w <;> simp [Equiv.swap_apply_def])⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨liftIso (mkIso (Equiv.swap 0 2))
          (hclose _ _ fun w ↦ by fin_cases w <;> simp [Equiv.swap_apply_def])⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨liftIso (mkIso (Equiv.refl _))
          (hclose _ _ fun w ↦ by fin_cases w <;> simp)⟩))
    rcases hcases (decide (R.Adj 0 0)) (decide (R.Adj 1 1)) (decide (R.Adj 2 2)) rfl rfl rfl
      with h | h | h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))
  · have hntop : ∃ a b : Fin 3, a ≠ b ∧ ¬ G.Adj a b := by
      by_contra hnone; push Not at hnone
      apply htop; ext u v; exact ⟨fun h ↦ G.ne_of_adj h, fun huv ↦ hnone u v huv⟩
    obtain ⟨a, b, hab, hnab⟩ := hntop
    have hex_c : ∀ a b : Fin 3, a ≠ b → ∃ c : Fin 3, c ≠ a ∧ c ≠ b := by decide
    obtain ⟨c, hca, hcb⟩ := hex_c a b hab
    have hca_adj : G.Adj c a := by
      obtain ⟨w⟩ := hconn.preconnected c a
      by_contra hnca
      have hbad : ∀ {u v : Fin 3} (q : G.Walk u v), u ≠ a → v ≠ a := by
        intro u v q; induction q with
        | nil => exact id
        | @cons u x v hux _ ih =>
          intro hua; apply ih
          intro hva
          by_cases huc : u = c
          · exact hnca (huc ▸ hva ▸ hux)
          · have hthree : ∀ u c a b : Fin 3, c ≠ a → c ≠ b → a ≠ b → u ≠ a → u ≠ c → u = b := by
              decide
            exact hnab ((hthree u c a b hca hcb hab hua huc) ▸ hva ▸ hux.symm)
      exact hbad w hca rfl
    have hcb_adj : G.Adj c b := by
      by_contra hncb
      have hbad : ∀ {u v : Fin 3} (q : G.Walk u v), u ≠ b → v ≠ b := by
        intro u v q; induction q with
        | nil => exact id
        | @cons u x v hux _ ih =>
          intro hub; apply ih
          intro hvb
          by_cases huc : u = c
          · exact hncb (huc ▸ hvb ▸ hux)
          · have hthree : ∀ u c a b : Fin 3, c ≠ a → c ≠ b → a ≠ b → u ≠ b → u ≠ c → u = a := by
              decide
            exact hnab ((hthree u c a b hca hcb hab hub huc) ▸ hvb ▸ hux)
      exact hbad (hconn.preconnected c b).some hcb rfl
    obtain ⟨e0, _⟩ := path_iso_of_adj_center G hca hcb hab hca_adj hcb_adj hnab
    let swap02 : pathThreeGraph ≃g pathThreeGraph :=
      ⟨Equiv.swap 0 2, fun {u v} ↦ by revert u v; decide⟩
    have hset : ∀ (s0 s1 s2 : Bool),
        s0 = decide (e0.symm 0 ∈ R.loopSet) →
        s1 = decide (e0.symm 1 ∈ R.loopSet) →
        s2 = decide (e0.symm 2 ∈ R.loopSet) →
        Nonempty (R.Iso roleGraph3₁) ∨ Nonempty (R.Iso roleGraph3₂) ∨
        Nonempty (R.Iso roleGraph3₃) ∨ Nonempty (R.Iso roleGraph3₄) ∨
        Nonempty (R.Iso roleGraph3₅) ∨ Nonempty (R.Iso roleGraph3₆) := by
      intro s0 s1 s2 hs0 hs1 hs2
      have himg_false : e0 '' R.loopSet = {w | e0.symm w ∈ R.loopSet} := by
        ext w; simp only [Set.mem_image, Set.mem_ofPred_eq]
        exact ⟨fun ⟨x, hx, hxw⟩ ↦ hxw ▸ by simpa using hx, fun hw ↦ ⟨e0.symm w, hw, by simp⟩⟩
      have himg_true : (e0.trans swap02) '' R.loopSet =
          {w | e0.symm (Equiv.swap 0 2 w) ∈ R.loopSet} := by
        ext w; simp only [Set.mem_image, RelIso.coe_fn_mk, RelIso.trans_apply,
          swap02, Set.mem_ofPred_eq]
        exact ⟨fun ⟨x, hx, hxw⟩ ↦ hxw ▸ by simpa using hx,
          fun hw ↦ ⟨e0.symm (Equiv.swap 0 2 w), hw, by simp⟩⟩
      have hs0' : e0.symm 0 ∈ R.loopSet ↔ s0 = true := by simp [hs0]
      have hs1' : e0.symm 1 ∈ R.loopSet ↔ s1 = true := by simp [hs1]
      have hs2' : e0.symm 2 ∈ R.loopSet ↔ s2 = true := by simp [hs2]
      have hfin : ∀ w : Fin 3, e0.symm w ∈ R.loopSet ↔
          (match w with | 0 => s0 | 1 => s1 | 2 => s2) = true := by
        intro w; fin_cases w <;> simp [hs0', hs1', hs2']
      have hclose_false : ∀ S : Set (Fin 3),
          (∀ w : Fin 3, (match w with | 0 => s0 | 1 => s1 | 2 => s2) = true ↔ w ∈ S) →
          e0 '' R.loopSet = S := by
        intro S hS; ext w; rw [himg_false, Set.mem_ofPred_eq, hfin, hS]
      have hclose_true : ∀ S : Set (Fin 3),
          (∀ w : Fin 3,
            (match Equiv.swap 0 2 w with | 0 => s0 | 1 => s1 | 2 => s2) = true ↔ w ∈ S) →
          (e0.trans swap02) '' R.loopSet = S := by
        intro S hS; ext w; rw [himg_true, Set.mem_ofPred_eq, hfin, hS]
      cases s0 <;> cases s1 <;> cases s2
      · exact Or.inl ⟨liftIso e0
          (hclose_false _ fun w ↦ by fin_cases w <;> simp)⟩
      · exact Or.inr (Or.inl ⟨liftIso e0
          (hclose_false _ fun w ↦ by fin_cases w <;> simp)⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨liftIso e0
          (hclose_false _ fun w ↦ by fin_cases w <;> simp)⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨liftIso e0
          (hclose_false _ fun w ↦ by fin_cases w <;> simp)⟩)))
      · exact Or.inr (Or.inl ⟨liftIso (e0.trans swap02)
          (hclose_true _ fun w ↦ by fin_cases w <;> simp [Equiv.swap_apply_def])⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨liftIso e0
          (hclose_false _ fun w ↦ by fin_cases w <;> simp)⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨liftIso (e0.trans swap02)
          (hclose_true _ fun w ↦ by fin_cases w <;> simp [Equiv.swap_apply_def])⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨liftIso e0
          (hclose_false _ fun w ↦ by fin_cases w <;> simp)⟩))))
    rcases hset (decide (e0.symm 0 ∈ R.loopSet)) (decide (e0.symm 1 ∈ R.loopSet))
      (decide (e0.symm 2 ∈ R.loopSet)) rfl rfl rfl with h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))

/-- In every connected 3-vertex role graph `R : LoopedGraph (Fin 3)`, if we orient it to one of
`roleGraph3₁ .. roleGraph3₁₀`, role `1` is adjacent to roles `0` and `2`, and `R.Adj 0 0 →
R.Adj 2 2`. Moreover, `HasKRoleAssignment (complementaryPrism G) 3` with `[Nonempty V]` holds
iff it admits an `R`-role assignment onto one of the 10 canonical role graphs. -/
theorem hasKRoleAssignment_three_prism_iff_canonical {V : Type*} [Nonempty V] (G : SimpleGraph V) :
    HasKRoleAssignment (complementaryPrism G) 3 ↔
      HasRoleAssignment (complementaryPrism G) roleGraph3₁ ∨
      HasRoleAssignment (complementaryPrism G) roleGraph3₂ ∨
      HasRoleAssignment (complementaryPrism G) roleGraph3₃ ∨
      HasRoleAssignment (complementaryPrism G) roleGraph3₄ ∨
      HasRoleAssignment (complementaryPrism G) roleGraph3₅ ∨
      HasRoleAssignment (complementaryPrism G) roleGraph3₆ ∨
      HasRoleAssignment (complementaryPrism G) roleGraph3₇ ∨
      HasRoleAssignment (complementaryPrism G) roleGraph3₈ ∨
      HasRoleAssignment (complementaryPrism G) roleGraph3₉ ∨
      HasRoleAssignment (complementaryPrism G) roleGraph3₁₀ := by
  constructor
  · rintro ⟨R, p, hp⟩
    have hconn := hp.connected_toSimpleGraph (connected_complementaryPrism G)
    rcases connected_roleGraph_fin_three_iso R hconn with
      h | h | h | h | h | h | h | h | h | h
    · obtain ⟨e⟩ := h; exact Or.inl ((hasRoleAssignment_iff_of_roleIso _ e).mp ⟨p, hp⟩)
    · obtain ⟨e⟩ := h; exact Or.inr (Or.inl ((hasRoleAssignment_iff_of_roleIso _ e).mp ⟨p, hp⟩))
    · obtain ⟨e⟩ := h
      exact Or.inr (Or.inr (Or.inl ((hasRoleAssignment_iff_of_roleIso _ e).mp ⟨p, hp⟩)))
    · obtain ⟨e⟩ := h
      exact Or.inr (Or.inr (Or.inr (Or.inl ((hasRoleAssignment_iff_of_roleIso _ e).mp ⟨p, hp⟩))))
    · obtain ⟨e⟩ := h
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ((hasRoleAssignment_iff_of_roleIso _ e).mp ⟨p, hp⟩)))))
    · obtain ⟨e⟩ := h
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ((hasRoleAssignment_iff_of_roleIso _ e).mp ⟨p, hp⟩))))))
    · obtain ⟨e⟩ := h
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ((hasRoleAssignment_iff_of_roleIso _ e).mp ⟨p, hp⟩)))))))
    · obtain ⟨e⟩ := h
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ((hasRoleAssignment_iff_of_roleIso _ e).mp ⟨p, hp⟩))))))))
    · obtain ⟨e⟩ := h
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ((hasRoleAssignment_iff_of_roleIso _ e).mp ⟨p, hp⟩)))))))))
    · obtain ⟨e⟩ := h
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ((hasRoleAssignment_iff_of_roleIso _ e).mp ⟨p, hp⟩)))))))))
  · rintro (h | h | h | h | h | h | h | h | h | h)
    exacts [⟨_, h⟩, ⟨_, h⟩, ⟨_, h⟩, ⟨_, h⟩, ⟨_, h⟩, ⟨_, h⟩, ⟨_, h⟩, ⟨_, h⟩, ⟨_, h⟩, ⟨_, h⟩]

/-- Helper predicate identifying when a `roleGraph3ᵢ` belongs to `{R₁, R₂, R₃, R₄, R₅, R₆,
R₇, R₈, R₉, R₁₀}` and providing structural neighborhood properties shared by all 10 role graphs. -/
theorem canonical_role_adj_center {R : LoopedGraph (Fin 3)}
    (hR : R = roleGraph3₁ ∨ R = roleGraph3₂ ∨ R = roleGraph3₃ ∨ R = roleGraph3₄ ∨
          R = roleGraph3₅ ∨ R = roleGraph3₆ ∨ R = roleGraph3₇ ∨ R = roleGraph3₈ ∨
          R = roleGraph3₉ ∨ R = roleGraph3₁₀) :
    R.Adj 1 0 ∧ R.Adj 1 2 ∧ (R.Adj 0 0 → R.Adj 2 2) := by
  rcases hR with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [roleGraph3₁_adj, roleGraph3₂_adj, roleGraph3₃_adj, roleGraph3₄_adj, roleGraph3₅_adj,
      roleGraph3₆_adj, roleGraph3₇_adj, roleGraph3₈_adj, roleGraph3₉_adj, roleGraph3₁₀_adj]

end RoleGraphs3

/-! ### 4. Figure 2 and Figure 3 Concrete Witnesses -/

section Witnesses

/-- Disjoint union of `t` copies of `K₂` (`completeGraph (Fin 2)`), represented on `Fin t × Fin 2`.
-/
@[expose] def copiesK2 (t : ℕ) : SimpleGraph (Fin t × Fin 2) where
  Adj x y := x.1 = y.1 ∧ x.2 ≠ y.2
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.2 rfl⟩

lemma copiesK2_def (t : ℕ) :
    (copiesK2 t).Adj = fun x y ↦ x.1 = y.1 ∧ x.2 ≠ y.2 := rfl

@[simp, grind =]
lemma copiesK2_adj (t : ℕ) (x y : Fin t × Fin 2) :
    (copiesK2 t).Adj x y ↔ x.1 = y.1 ∧ x.2 ≠ y.2 := Iff.rfl

/-- Explicit `R_{3,2}`-role assignment on the complementary prism of `C₅` (`cycleGraph 5`). -/
theorem hasRoleAssignment_c5_roleGraph3₂ :
    HasRoleAssignment (complementaryPrism (cycleGraph 5)) roleGraph3₂ := by
  let pL : Fin 5 → Fin 3
    | 0 => 0
    | 1 | 4 => 1
    | 2 | 3 => 2
  let pR : Fin 5 → Fin 3
    | 0 => 1
    | _ => 2
  let p : Fin 5 ⊕ Fin 5 → Fin 3
    | .inl v => pL v
    | .inr v => pR v
  refine ⟨p, isRoleAssignment_iff_forall.mpr ⟨?_, ?_, ?_⟩⟩
  · decide
  · intro u v
    rcases u with u | u <;> rcases v with v | v
    · simp only [complementaryPrism_adj_inl_inl, roleGraph3₂_adj, cycleGraph_adj, ne_eq, p]
      revert u v; decide
    · simp only [complementaryPrism_adj_inl_inr, roleGraph3₂_adj, ne_eq, p]
      revert u v; decide
    · simp only [complementaryPrism_adj_inr_inl, roleGraph3₂_adj, ne_eq, p]
      revert u v; decide
    · simp only [complementaryPrism_adj_inr_inr, roleGraph3₂_adj, cycleGraph_adj, compl_adj,
        ne_eq, p]
      revert u v; decide
  · intro v w
    rcases v with v | v
    · have hL : ∀ (v : Fin 5) (w : Fin 3),
          roleGraph3₂.Adj (pL v) w →
            (∃ u : Fin 5, (cycleGraph 5).Adj v u ∧ pL u = w) ∨
            (∃ u : Fin 5, v = u ∧ pR u = w) := by
        simp only [roleGraph3₂_adj, cycleGraph_adj, ne_eq]; decide
      intro h; rcases hL v w h with ⟨u, hu1, hu2⟩ | ⟨u, hu1, hu2⟩
      · exact ⟨.inl u, hu1, hu2⟩
      · exact ⟨.inr u, hu1, hu2⟩
    · have hR : ∀ (v : Fin 5) (w : Fin 3),
          roleGraph3₂.Adj (pR v) w →
            (∃ u : Fin 5, v = u ∧ pL u = w) ∨
            (∃ u : Fin 5, (cycleGraph 5)ᶜ.Adj v u ∧ pR u = w) := by
        simp only [roleGraph3₂_adj, cycleGraph_adj, compl_adj, ne_eq]; decide
      intro h; rcases hR v w h with ⟨u, hu1, hu2⟩ | ⟨u, hu1, hu2⟩
      · exact ⟨.inl u, hu1, hu2⟩
      · exact ⟨.inr u, hu1, hu2⟩

/-- Explicit `R_{3,7}`-role assignment on the complementary prism of `K_2^3` (`copiesK2 3`). -/
theorem hasRoleAssignment_k2_three_roleGraph3₇ :
    HasRoleAssignment (complementaryPrism (copiesK2 3)) roleGraph3₇ := by
  let pL : Fin 3 × Fin 2 → Fin 3
    | (0, 0) | (2, 1) => 0
    | (1, 0) | (0, 1) => 1
    | (2, 0) | (1, 1) => 2
  let pR : Fin 3 × Fin 2 → Fin 3
    | (1, _) => 0
    | (2, _) => 1
    | (0, _) => 2
  let p : (Fin 3 × Fin 2) ⊕ (Fin 3 × Fin 2) → Fin 3
    | .inl v => pL v
    | .inr v => pR v
  refine ⟨p, isRoleAssignment_iff_forall.mpr ⟨?_, ?_, ?_⟩⟩
  · decide
  · intro u v
    rcases u with u | u <;> rcases v with v | v
    · simp only [complementaryPrism_adj_inl_inl, roleGraph3₇_adj, copiesK2_adj, ne_eq, p]
      revert u v; decide
    · simp only [complementaryPrism_adj_inl_inr, roleGraph3₇_adj, ne_eq, p]
      revert u v; decide
    · simp only [complementaryPrism_adj_inr_inl, roleGraph3₇_adj, ne_eq, p]
      revert u v; decide
    · simp only [complementaryPrism_adj_inr_inr, roleGraph3₇_adj, copiesK2_adj, compl_adj,
        ne_eq, p]
      revert u v; decide
  · intro v w
    rcases v with v | v
    · have hL : ∀ (v : Fin 3 × Fin 2) (w : Fin 3),
          roleGraph3₇.Adj (pL v) w →
            (∃ u : Fin 3 × Fin 2, (copiesK2 3).Adj v u ∧ pL u = w) ∨
            (∃ u : Fin 3 × Fin 2, v = u ∧ pR u = w) := by
        simp only [roleGraph3₇_adj, copiesK2_adj, ne_eq]; decide
      intro h; rcases hL v w h with ⟨u, hu1, hu2⟩ | ⟨u, hu1, hu2⟩
      · exact ⟨.inl u, hu1, hu2⟩
      · exact ⟨.inr u, hu1, hu2⟩
    · have hR : ∀ (v : Fin 3 × Fin 2) (w : Fin 3),
          roleGraph3₇.Adj (pR v) w →
            (∃ u : Fin 3 × Fin 2, v = u ∧ pL u = w) ∨
            (∃ u : Fin 3 × Fin 2, (copiesK2 3)ᶜ.Adj v u ∧ pR u = w) := by
        simp only [roleGraph3₇_adj, copiesK2_adj, compl_adj, ne_eq]; decide
      intro h; rcases hR v w h with ⟨u, hu1, hu2⟩ | ⟨u, hu1, hu2⟩
      · exact ⟨.inl u, hu1, hu2⟩
      · exact ⟨.inr u, hu1, hu2⟩

end Witnesses

end Papers.arxiv_2402_06068
