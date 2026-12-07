module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Cooley, Johannes Machata, Matija
   Pasch, "Loose Hamilton paths in the 3-uniform cube hypergraph", arXiv:2406.00401,
   https://arxiv.org/abs/2406.00401v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.LoosePath

/-!
# Cube Hypergraphs, Configurations, and Symmetries

This module defines the basic objects from Sections 1 and 2 of *Loose Hamilton paths in the
3-uniform cube hypergraph* (`arXiv:2406.00401`):

- `Papers.arxiv_2406_00401.Q3`: the $3$-uniform $d$-dimensional cube hypergraph $\mathcal{Q}_d^3$
  on `Fin d → Fin 3`, implemented directly via `Hypergraph.cubeHypergraph 3 d`, together with its
  recursive layer decomposition and lifting edges (`layerVert`, `liftEdge`, `layerLoosePath`).
- `Papers.arxiv_2406_00401.Config` and `Papers.arxiv_2406_00401.Config.Covered`: ordered
  $4$-tuples `(a, b, x, y)` of pairwise distinct vertices in `V_d` and the loose-path covering
  predicate from `a` to `b` omitting `x` and `y`.
- `Papers.arxiv_2406_00401.CubeSym` and `Papers.arxiv_2406_00401.SymEquiv`: hypergraph
  automorphisms combining coordinate permutations and coordinatewise value permutations, plus the
  optional swap of `(x, y)`, proved to preserve `Config.Covered`.

## Source correspondence

- `main.tex`:
  - `\label{def: 3-uniform hypercube}`: `Q3`, `mem_edgeSet_Q3_iff`.
  - Section 2.1 (`Remark`, lifting edges): `layerVert`, `liftEdge`, `liftEdge_mem_edgeSet_Q3`,
    `layerEdge_mem_edgeSet_Q3`, `layerLoosePath`.
  - Section 2.2: `CubeSym`, `CubeSym.toIso`, `SymEquiv`,
    `covered_applyConfig`, `symEquiv_iff_covered`.

## Formalization Notes

None in these definitions.
-/

public section

namespace Papers.arxiv_2406_00401

open Hypergraph

section CubeBasics

/-- The $3$-uniform $d$-dimensional cube hypergraph $\mathcal{Q}_d^3$ on `{0, 1, 2}^d`. -/
abbrev Q3 (d : ℕ) : Hypergraph (Fin d → Fin 3) :=
  Hypergraph.cubeHypergraph 3 d

theorem mem_Q3_vertexSet (d : ℕ) (v : Fin d → Fin 3) : v ∈ V(Q3 d) := by
  rw [cubeHypergraph_vertexSet]; exact Set.mem_univ _

theorem mem_edgeSet_Q3_iff {d : ℕ} {e : Set (Fin d → Fin 3)} :
    e ∈ E(Q3 d) ↔ ∃ (i : Fin d) (x : Fin d → Fin 3), e = cubeLineEdge 3 d i x := by
  simp [mem_cubeHypergraph_edgeSet_iff]

theorem Q3_order (d : ℕ) : (Q3 d).order = 3 ^ d :=
  cubeHypergraph_order 3 d

theorem Q3_size (d : ℕ) : (Q3 d).size = d * 3 ^ (d - 1) :=
  cubeHypergraph_size (by decide) d

theorem isUniform_Q3 (d : ℕ) : (Q3 d).IsUniform 3 :=
  isUniform_cubeHypergraph (by decide) d

theorem isLinear_Q3 (d : ℕ) : (Q3 d).IsLinear :=
  isLinear_cubeHypergraph (by decide) d

/-- Embed a vertex `v : Fin d → Fin 3` into layer `s : Fin 3` of `Q3 (d + 1)` by appending `s`
as the last coordinate (`v⟨s⟩` / `(v, s)`). -/
def layerVert {d : ℕ} (v : Fin d → Fin 3) (s : Fin 3) : Fin (d + 1) → Fin 3 :=
  Fin.snoc v s

lemma layerVert_def {d : ℕ} (v : Fin d → Fin 3) (s : Fin 3) :
    layerVert v s = Fin.snoc v s := by rfl

@[simp] theorem layerVert_castSucc {d : ℕ} (v : Fin d → Fin 3) (s : Fin 3) (i : Fin d) :
    layerVert v s i.castSucc = v i := by
  simp [layerVert]

@[simp] theorem layerVert_last {d : ℕ} (v : Fin d → Fin 3) (s : Fin 3) :
    layerVert v s (Fin.last d) = s := by
  simp [layerVert]

@[simp] theorem init_layerVert {d : ℕ} (v : Fin d → Fin 3) (s : Fin 3) :
    Fin.init (layerVert v s) = v := by
  funext i; simp [Fin.init, layerVert]

theorem layerVert_injective {d : ℕ} (s : Fin 3) :
    Function.Injective (fun v : Fin d → Fin 3 ↦ layerVert v s) := by
  intro u v h
  simpa using congrArg Fin.init h

theorem layerVert_inj {d : ℕ} {u v : Fin d → Fin 3} {s t : Fin 3} :
    layerVert u s = layerVert v t ↔ u = v ∧ s = t := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · simpa using congrArg Fin.init h
    · simpa using congrFun h (Fin.last d)
  · rintro ⟨rfl, rfl⟩; rfl

/-- The lifting edge `{v0, v1, v2}` in `Q3 (d + 1)` over base vertex `v : Fin d → Fin 3`. -/
def liftEdge {d : ℕ} (v : Fin d → Fin 3) : Set (Fin (d + 1) → Fin 3) :=
  cubeLineEdge 3 (d + 1) (Fin.last d) (layerVert v 0)

lemma liftEdge_def {d : ℕ} (v : Fin d → Fin 3) :
    liftEdge v = cubeLineEdge 3 (d + 1) (Fin.last d) (layerVert v 0) := by rfl

theorem liftEdge_mem_edgeSet_Q3 {d : ℕ} (v : Fin d → Fin 3) :
    liftEdge v ∈ E(Q3 (d + 1)) :=
  mem_edgeSet_Q3_iff.mpr ⟨Fin.last d, layerVert v 0, rfl⟩

@[simp] theorem mem_liftEdge_iff {d : ℕ} {v : Fin d → Fin 3} {w : Fin (d + 1) → Fin 3} :
    w ∈ liftEdge v ↔ Fin.init w = v := by
  rw [liftEdge_def, mem_cubeLineEdge_iff]
  constructor
  · intro hw
    funext i
    simpa [Fin.init] using hw i.castSucc (Fin.castSucc_ne_last i)
  · intro hw j hj
    obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr hj
    have hi : w i.castSucc = v i := by simpa [Fin.init] using congrFun hw i
    simpa using hi

theorem liftEdge_eq_range {d : ℕ} (v : Fin d → Fin 3) :
    liftEdge v = Set.range (fun s : Fin 3 ↦ layerVert v s) := by
  ext w; simp only [mem_liftEdge_iff, Set.mem_range]
  constructor
  · intro hw; exact ⟨w (Fin.last d), by rw [← hw]; exact Fin.snoc_init_self w⟩
  · rintro ⟨s, rfl⟩; simp

theorem layerEdge_mem_edgeSet_Q3 {d : ℕ} {e : Set (Fin d → Fin 3)} (he : e ∈ E(Q3 d))
    (s : Fin 3) : (fun v ↦ layerVert v s) '' e ∈ E(Q3 (d + 1)) := by
  obtain ⟨i, x, rfl⟩ := mem_edgeSet_Q3_iff.mp he
  refine mem_edgeSet_Q3_iff.mpr ⟨i.castSucc, layerVert x s, ?_⟩
  ext w; simp only [Set.mem_image, mem_cubeLineEdge_iff]
  constructor
  · rintro ⟨v, hv, rfl⟩ j hj
    refine Fin.lastCases (fun _ ↦ by simp) (fun k hk ↦ ?_) j hj
    have hki : k ≠ i := fun h ↦ hk (congrArg Fin.castSucc h)
    simpa using hv k hki
  · intro hw
    refine ⟨Fin.init w, fun k hk ↦ ?_, ?_⟩
    · have := hw k.castSucc (Fin.castSucc_injective d |>.ne hk)
      simpa [Fin.init] using this
    · have hlast : w (Fin.last d) = s := by
        simpa using hw (Fin.last d) (Fin.castSucc_ne_last i).symm
      funext j
      refine Fin.lastCases ?_ (fun k ↦ by simp [Fin.init]) j
      simpa using hlast.symm

/-- Embedding a loose path from `Q3 d` into layer `s : Fin 3` of `Q3 (d + 1)`. -/
def layerLoosePath {d ℓ : ℕ} (P : (Q3 d).LoosePath 3 ℓ) (s : Fin 3) :
    (Q3 (d + 1)).LoosePath 3 ℓ where
  two_le_k := P.two_le_k
  vertices i := layerVert (P.vertices i) s
  edges j := (fun v ↦ layerVert v s) '' P.edges j
  vertices_injective' := (layerVert_injective s).comp P.vertices_injective
  vertices_mem' _ := mem_Q3_vertexSet (d + 1) _
  edges_injective' := (Set.image_injective.mpr (layerVert_injective s)).comp P.edges_injective
  edges_mem' j := layerEdge_mem_edgeSet_Q3 (P.edges_mem j) s
  edge_eq' j := by rw [P.edge_eq j, ← Set.range_comp]; rfl

@[simp] theorem layerLoosePath_startVertex {d ℓ : ℕ} (P : (Q3 d).LoosePath 3 ℓ) (s : Fin 3) :
    (layerLoosePath P s).startVertex = layerVert P.startVertex s := by
  rw [LoosePath.startVertex_def, LoosePath.startVertex_def]; rfl

@[simp] theorem layerLoosePath_endVertex {d ℓ : ℕ} (P : (Q3 d).LoosePath 3 ℓ) (s : Fin 3) :
    (layerLoosePath P s).endVertex = layerVert P.endVertex s := by
  rw [LoosePath.endVertex_def, LoosePath.endVertex_def]; rfl

@[simp] theorem layerLoosePath_vertices {d ℓ : ℕ} (P : (Q3 d).LoosePath 3 ℓ) (s : Fin 3)
    (i : Fin (1 + 2 * ℓ)) :
    (layerLoosePath P s).vertices i = layerVert (P.vertices i) s := by rfl

@[simp] theorem layerLoosePath_edges {d ℓ : ℕ} (P : (Q3 d).LoosePath 3 ℓ) (s : Fin 3)
    (j : Fin ℓ) :
    (layerLoosePath P s).edges j = (fun v ↦ layerVert v s) '' P.edges j := by rfl

@[simp] theorem layerLoosePath_vertexSet {d ℓ : ℕ} (P : (Q3 d).LoosePath 3 ℓ) (s : Fin 3) :
    (layerLoosePath P s).vertexSet = (fun v ↦ layerVert v s) '' P.vertexSet := by
  ext w; simp only [LoosePath.mem_vertexSet_iff, Set.mem_image, layerLoosePath]
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨P.vertices i, ⟨i, rfl⟩, rfl⟩
  · rintro ⟨v, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩

end CubeBasics

section ConfigAndCovered

/-- A configuration of four pairwise distinct vertices `(a, b, x, y)` in `V_d = Fin d → Fin 3`. -/
@[ext]
structure Config (d : ℕ) where
  /-- Starting vertex of the desired loose path. -/
  a : Fin d → Fin 3
  /-- Ending vertex of the desired loose path. -/
  b : Fin d → Fin 3
  /-- First omitted vertex. -/
  x : Fin d → Fin 3
  /-- Second omitted vertex. -/
  y : Fin d → Fin 3
  /-- Distinctness of `a` and `b`. -/
  a_ne_b : a ≠ b
  /-- Distinctness of `a` and `x`. -/
  a_ne_x : a ≠ x
  /-- Distinctness of `a` and `y`. -/
  a_ne_y : a ≠ y
  /-- Distinctness of `b` and `x`. -/
  b_ne_x : b ≠ x
  /-- Distinctness of `b` and `y`. -/
  b_ne_y : b ≠ y
  /-- Distinctness of `x` and `y`. -/
  x_ne_y : x ≠ y

/-- View row `i : Fin d` of a configuration `c` as a 4-tuple `(a_i, b_i, x_i, y_i)`. -/
def Config.row {d : ℕ} (c : Config d) (i : Fin d) : Fin 4 → Fin 3 :=
  ![c.a i, c.b i, c.x i, c.y i]

@[simp] theorem Config.row_zero {d : ℕ} (c : Config d) (i : Fin d) : c.row i 0 = c.a i := by rfl
@[simp] theorem Config.row_one {d : ℕ} (c : Config d) (i : Fin d) : c.row i 1 = c.b i := by rfl
@[simp] theorem Config.row_two {d : ℕ} (c : Config d) (i : Fin d) : c.row i 2 = c.x i := by rfl
@[simp] theorem Config.row_three {d : ℕ} (c : Config d) (i : Fin d) : c.row i 3 = c.y i := by rfl

theorem Config.ext_row {d : ℕ} {c₁ c₂ : Config d} (h : ∀ i, c₁.row i = c₂.row i) :
    c₁ = c₂ := by
  apply Config.ext <;> funext i
  · exact congrFun (h i) 0
  · exact congrFun (h i) 1
  · exact congrFun (h i) 2
  · exact congrFun (h i) 3

/-- Swap the two omitted vertices `x` and `y` in a configuration `c`. -/
def Config.swapXY {d : ℕ} (c : Config d) : Config d where
  a := c.a
  b := c.b
  x := c.y
  y := c.x
  a_ne_b := c.a_ne_b
  a_ne_x := c.a_ne_y
  a_ne_y := c.a_ne_x
  b_ne_x := c.b_ne_y
  b_ne_y := c.b_ne_x
  x_ne_y := c.x_ne_y.symm

@[simp] theorem Config.swapXY_a {d : ℕ} (c : Config d) : c.swapXY.a = c.a := by rfl
@[simp] theorem Config.swapXY_b {d : ℕ} (c : Config d) : c.swapXY.b = c.b := by rfl
@[simp] theorem Config.swapXY_x {d : ℕ} (c : Config d) : c.swapXY.x = c.y := by rfl
@[simp] theorem Config.swapXY_y {d : ℕ} (c : Config d) : c.swapXY.y = c.x := by rfl
@[simp] theorem Config.swapXY_swapXY {d : ℕ} (c : Config d) : c.swapXY.swapXY = c := by rfl

/-- Reverse the endpoints `a` and `b` of a configuration `c`. -/
def Config.swapAB {d : ℕ} (c : Config d) : Config d where
  a := c.b
  b := c.a
  x := c.x
  y := c.y
  a_ne_b := c.a_ne_b.symm
  a_ne_x := c.b_ne_x
  a_ne_y := c.b_ne_y
  b_ne_x := c.a_ne_x
  b_ne_y := c.a_ne_y
  x_ne_y := c.x_ne_y

@[simp] theorem Config.swapAB_a {d : ℕ} (c : Config d) : c.swapAB.a = c.b := by rfl
@[simp] theorem Config.swapAB_b {d : ℕ} (c : Config d) : c.swapAB.b = c.a := by rfl
@[simp] theorem Config.swapAB_x {d : ℕ} (c : Config d) : c.swapAB.x = c.x := by rfl
@[simp] theorem Config.swapAB_y {d : ℕ} (c : Config d) : c.swapAB.y = c.y := by rfl
@[simp] theorem Config.swapAB_swapAB {d : ℕ} (c : Config d) : c.swapAB.swapAB = c := by rfl

/-- A configuration `c : Config d` is *covered* if `Q3 d` contains a loose path from `c.a` to
`c.b` omitting `c.x` and `c.y` and visiting every other vertex of `Q3 d`. -/
def Config.Covered {d : ℕ} (c : Config d) : Prop :=
  ∃ (ℓ : ℕ) (P : (Q3 d).LoosePath 3 ℓ),
    P.startVertex = c.a ∧ P.endVertex = c.b ∧ P.vertexSet = Set.univ \ {c.x, c.y}

lemma covered_def {d : ℕ} (c : Config d) :
    c.Covered ↔ ∃ (ℓ : ℕ) (P : (Q3 d).LoosePath 3 ℓ),
      P.startVertex = c.a ∧ P.endVertex = c.b ∧ P.vertexSet = Set.univ \ {c.x, c.y} := by rfl

theorem covered_swapXY_iff {d : ℕ} (c : Config d) : c.swapXY.Covered ↔ c.Covered := by
  constructor <;> rintro ⟨ℓ, P, ha, hb, hcov⟩ <;> exact ⟨ℓ, P, ha, hb, by rwa [Set.pair_comm]⟩

theorem covered_swapAB_iff {d : ℕ} (c : Config d) : c.swapAB.Covered ↔ c.Covered := by
  constructor <;> rintro ⟨ℓ, P, ha, hb, hcov⟩ <;>
    exact ⟨ℓ, P.reverse, by simpa using hb, by simpa using ha, by simpa using hcov⟩

theorem covered_length_eq {d ℓ : ℕ} {c : Config d} {P : (Q3 d).LoosePath 3 ℓ}
    (hcov : P.vertexSet = Set.univ \ {c.x, c.y}) :
    1 + 2 * ℓ = 3 ^ d - 2 := by
  have hcard := P.ncard_vertexSet
  rw [hcov] at hcard
  have hdiff := Set.ncard_sdiff (Set.subset_univ ({c.x, c.y} : Set (Fin d → Fin 3)))
    (Set.toFinite _)
  have hpair : ({c.x, c.y} : Set (Fin d → Fin 3)).ncard = 2 := by
    rw [Set.ncard_pair c.x_ne_y]
  have huniv : (Set.univ : Set (Fin d → Fin 3)).ncard = 3 ^ d := by simp
  omega

end ConfigAndCovered

section Symmetries

/-- A symmetry of the cube hypergraph `Q3 d`, combining a coordinate permutation `coordPerm` on
`Fin d` with coordinatewise value permutations `valPerm` on `Fin 3`. -/
@[ext]
structure CubeSym (d : ℕ) where
  /-- Permutation of the `d` coordinates. -/
  coordPerm : Equiv.Perm (Fin d)
  /-- Value permutation applied at each target coordinate `j`. -/
  valPerm : Fin d → Equiv.Perm (Fin 3)

/-- The identity cube symmetry. -/
def CubeSym.refl (d : ℕ) : CubeSym d where
  coordPerm := Equiv.refl (Fin d)
  valPerm _ := Equiv.refl (Fin 3)

/-- Action of a cube symmetry `g` on a vertex `v : Fin d → Fin 3`. -/
def CubeSym.apply {d : ℕ} (g : CubeSym d) (v : Fin d → Fin 3) : Fin d → Fin 3 :=
  fun j ↦ g.valPerm j (v (g.coordPerm.symm j))

@[simp] theorem CubeSym.apply_coord {d : ℕ} (g : CubeSym d) (v : Fin d → Fin 3) (j : Fin d) :
    g.apply v j = g.valPerm j (v (g.coordPerm.symm j)) := by rfl

/-- The inverse cube symmetry of `g`. -/
def CubeSym.symm {d : ℕ} (g : CubeSym d) : CubeSym d where
  coordPerm := g.coordPerm.symm
  valPerm i := (g.valPerm (g.coordPerm i)).symm

/-- Composition `g₂ ∘ g₁` of two cube symmetries (applying `g₁` first, then `g₂`). -/
def CubeSym.comp {d : ℕ} (g₂ g₁ : CubeSym d) : CubeSym d where
  coordPerm := g₁.coordPerm.trans g₂.coordPerm
  valPerm k := g₁.valPerm (g₂.coordPerm.symm k) |>.trans (g₂.valPerm k)

@[simp] theorem CubeSym.apply_refl {d : ℕ} (v : Fin d → Fin 3) :
    (CubeSym.refl d).apply v = v := by
  funext j; simp [CubeSym.refl]

@[simp] theorem CubeSym.apply_symm_apply {d : ℕ} (g : CubeSym d) (v : Fin d → Fin 3) :
    g.apply (g.symm.apply v) = v := by
  funext j; simp [CubeSym.symm]

@[simp] theorem CubeSym.symm_apply_apply {d : ℕ} (g : CubeSym d) (v : Fin d → Fin 3) :
    g.symm.apply (g.apply v) = v := by
  funext i; simp [CubeSym.symm]

@[simp] theorem CubeSym.apply_comp {d : ℕ} (g₂ g₁ : CubeSym d) (v : Fin d → Fin 3) :
    (g₂.comp g₁).apply v = g₂.apply (g₁.apply v) := by
  funext k; simp [CubeSym.comp]

theorem CubeSym.apply_injective {d : ℕ} (g : CubeSym d) : Function.Injective g.apply := by
  intro u v h
  simpa using congrArg g.symm.apply h

/-- The hypergraph automorphism of `Q3 d` induced by `g : CubeSym d`. -/
def CubeSym.toIso {d : ℕ} (g : CubeSym d) : (Q3 d).Iso (Q3 d) :=
  (cubeHypergraphCoordPermIso 3 d g.coordPerm).trans
    (cubeHypergraphCoordValuePermIso 3 d g.valPerm)

@[simp] theorem CubeSym.toIso_apply {d : ℕ} (g : CubeSym d) (v : V(Q3 d)) :
    g.toIso.apply v = g.apply v.1 := by
  rw [CubeSym.toIso, Iso.trans_apply, cubeHypergraphCoordValuePermIso_apply]
  funext j
  have h1 : ((cubeHypergraphCoordPermIso 3 d g.coordPerm).toEquiv v).1 =
      (cubeHypergraphCoordPermIso 3 d g.coordPerm).apply v := rfl
  rw [h1, cubeHypergraphCoordPermIso_apply]
  rfl

/-- Apply a cube symmetry `g` to a configuration `c`. -/
def CubeSym.applyConfig {d : ℕ} (g : CubeSym d) (c : Config d) : Config d where
  a := g.apply c.a
  b := g.apply c.b
  x := g.apply c.x
  y := g.apply c.y
  a_ne_b := g.apply_injective.ne c.a_ne_b
  a_ne_x := g.apply_injective.ne c.a_ne_x
  a_ne_y := g.apply_injective.ne c.a_ne_y
  b_ne_x := g.apply_injective.ne c.b_ne_x
  b_ne_y := g.apply_injective.ne c.b_ne_y
  x_ne_y := g.apply_injective.ne c.x_ne_y

@[simp] theorem CubeSym.applyConfig_a {d : ℕ} (g : CubeSym d) (c : Config d) :
    (g.applyConfig c).a = g.apply c.a := by rfl

@[simp] theorem CubeSym.applyConfig_b {d : ℕ} (g : CubeSym d) (c : Config d) :
    (g.applyConfig c).b = g.apply c.b := by rfl

@[simp] theorem CubeSym.applyConfig_x {d : ℕ} (g : CubeSym d) (c : Config d) :
    (g.applyConfig c).x = g.apply c.x := by rfl

@[simp] theorem CubeSym.applyConfig_y {d : ℕ} (g : CubeSym d) (c : Config d) :
    (g.applyConfig c).y = g.apply c.y := by rfl

@[simp] theorem CubeSym.applyConfig_swapXY {d : ℕ} (g : CubeSym d) (c : Config d) :
    (g.applyConfig c).swapXY = g.applyConfig c.swapXY := by rfl

@[simp] theorem CubeSym.applyConfig_refl {d : ℕ} (c : Config d) :
    (CubeSym.refl d).applyConfig c = c := by
  apply Config.ext <;> simp

@[simp] theorem CubeSym.applyConfig_symm_apply {d : ℕ} (g : CubeSym d) (c : Config d) :
    g.applyConfig (g.symm.applyConfig c) = c := by
  apply Config.ext <;> simp

@[simp] theorem CubeSym.symm_applyConfig_apply {d : ℕ} (g : CubeSym d) (c : Config d) :
    g.symm.applyConfig (g.applyConfig c) = c := by
  apply Config.ext <;> simp

@[simp] theorem CubeSym.applyConfig_comp {d : ℕ} (g₂ g₁ : CubeSym d) (c : Config d) :
    (g₂.comp g₁).applyConfig c = g₂.applyConfig (g₁.applyConfig c) := by
  apply Config.ext <;> simp

theorem CubeSym.applyConfig_row {d : ℕ} (g : CubeSym d) (c : Config d) (i : Fin d) :
    (g.applyConfig c).row i = fun t ↦ g.valPerm i (c.row (g.coordPerm.symm i) t) := by
  funext t; fin_cases t <;> rfl

theorem covered_applyConfig {d : ℕ} (g : CubeSym d) (c : Config d) :
    (g.applyConfig c).Covered ↔ c.Covered := by
  have hfwd : ∀ (g' : CubeSym d) (c' : Config d), c'.Covered → (g'.applyConfig c').Covered := by
    intro g' c' ⟨ℓ, P, ha, hb, hcov⟩
    refine ⟨ℓ, P.mapIso g'.toIso, ?_, ?_, ?_⟩
    · have h1 := g'.toIso_apply ⟨P.startVertex, P.startVertex_mem⟩
      rw [Iso.apply_def] at h1
      rw [LoosePath.mapIso_startVertex, h1, ha]; rfl
    · have h2 := g'.toIso_apply ⟨P.endVertex, P.endVertex_mem⟩
      rw [Iso.apply_def] at h2
      rw [LoosePath.mapIso_endVertex, h2, hb]; rfl
    · rw [LoosePath.mapIso_vertexSet, hcov]
      ext w
      simp only [mem_mapSet_iff, Set.mem_sdiff, Set.mem_univ, Set.mem_insert_iff,
        Set.mem_singleton_iff, true_and]
      constructor
      · rintro ⟨u, hu, huw⟩
        have hgw : g'.apply u.1 = w := by
          have := g'.toIso_apply u
          rw [Iso.apply_def] at this
          exact this.symm.trans huw
        subst hgw
        rw [not_or] at hu ⊢
        exact ⟨fun h ↦ hu.1 (g'.apply_injective h), fun h ↦ hu.2 (g'.apply_injective h)⟩
      · intro hw
        rw [not_or] at hw
        refine ⟨⟨g'.symm.apply w, mem_Q3_vertexSet d _⟩, not_or.mpr
          ⟨fun h ↦ hw.1 (by simpa using congrArg g'.apply h),
            fun h ↦ hw.2 (by simpa using congrArg g'.apply h)⟩, ?_⟩
        have h1 := g'.toIso_apply ⟨g'.symm.apply w, mem_Q3_vertexSet d _⟩
        rw [Iso.apply_def] at h1
        simpa using h1
  refine ⟨fun h ↦ ?_, hfwd g c⟩
  have h' := hfwd g.symm (g.applyConfig c) h
  rwa [CubeSym.symm_applyConfig_apply] at h'

/-- Two configurations `c₁, c₂ : Config d` are *symmetry-equivalent* if `c₂` is obtained from
`c₁` (or `c₁.swapXY`) by applying a cube symmetry `g : CubeSym d`. -/
def SymEquiv {d : ℕ} (c₁ c₂ : Config d) : Prop :=
  ∃ (g : CubeSym d) (sw : Bool), c₂ = g.applyConfig (if sw then c₁.swapXY else c₁)

lemma symEquiv_def {d : ℕ} {c₁ c₂ : Config d} :
    SymEquiv c₁ c₂ ↔
      ∃ (g : CubeSym d) (sw : Bool), c₂ = g.applyConfig (if sw then c₁.swapXY else c₁) := by rfl

theorem symEquiv_refl {d : ℕ} (c : Config d) : SymEquiv c c :=
  ⟨CubeSym.refl d, false, by simp⟩

theorem symEquiv_applyConfig {d : ℕ} (g : CubeSym d) (c : Config d) :
    SymEquiv c (g.applyConfig c) :=
  ⟨g, false, rfl⟩

theorem symEquiv_swapXY {d : ℕ} (c : Config d) : SymEquiv c c.swapXY :=
  ⟨CubeSym.refl d, true, by simp⟩

theorem symEquiv_symm {d : ℕ} {c₁ c₂ : Config d} (h : SymEquiv c₁ c₂) : SymEquiv c₂ c₁ := by
  obtain ⟨g, sw, rfl⟩ := h
  cases sw
  · exact ⟨g.symm, false, by simp⟩
  · refine ⟨g.symm, true, ?_⟩
    simp only [↓reduceIte, CubeSym.applyConfig_swapXY, CubeSym.symm_applyConfig_apply,
      Config.swapXY_swapXY]

theorem symEquiv_trans {d : ℕ} {c₁ c₂ c₃ : Config d}
    (h₁₂ : SymEquiv c₁ c₂) (h₂₃ : SymEquiv c₂ c₃) : SymEquiv c₁ c₃ := by
  obtain ⟨g₁, sw₁, rfl⟩ := h₁₂
  obtain ⟨g₂, sw₂, rfl⟩ := h₂₃
  refine ⟨g₂.comp g₁, xor sw₁ sw₂, ?_⟩
  cases sw₁ <;> cases sw₂ <;> simp

theorem symEquiv_iff_covered {d : ℕ} {c₁ c₂ : Config d} (h : SymEquiv c₁ c₂) :
    c₁.Covered ↔ c₂.Covered := by
  obtain ⟨g, sw, rfl⟩ := h
  rw [covered_applyConfig]
  cases sw
  · rfl
  · exact (covered_swapXY_iff c₁).symm

theorem Config.Covered.of_symEquiv {d : ℕ} {c₁ c₂ : Config d} (h : SymEquiv c₁ c₂)
    (hc : c₁.Covered) : c₂.Covered :=
  (symEquiv_iff_covered h).mp hc

end Symmetries

end Papers.arxiv_2406_00401
