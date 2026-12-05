module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Yu. Lerner, "The Heawood approach to
   Tait colorings and defining vertex sets", arXiv:2411.15992, https://arxiv.org/abs/2411.15992v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_15992.Holonomy

/-!
# Heawood's Bijection Between Tait Coloring Classes and Heawood Vectors

This module formalizes Section 2.1 of E. Yu. Lerner's paper (`arXiv:2411.15992v1`) under standard
Lean axioms: the medial graph, double (radial) bipartite graph, everywhere nonzero
`ZMod 3`-flows on the double graph, and Heawood's 1898 bijection between the quotient `K(G)` of
Tait colorings modulo cyclic shifts and the type of Heawood spin vectors `HeawoodVector R`.

## Main declarations

- `Papers.arxiv_2411_15992.medialGraph`: medial graph on `G.edgeSet` of a rotation scheme `R`.
- `Papers.arxiv_2411_15992.medialGraph_eq_lineGraph_of_cubic`: on a finite cubic graph,
  `medialGraph R = G.lineGraph`.
- `Papers.arxiv_2411_15992.doubleGraph`, `Papers.arxiv_2411_15992.isBipartiteWith_doubleGraph`:
  double (radial) bipartite graph on `V ⊕ Face R`.
- `Papers.arxiv_2411_15992.DoubleGraphFlow`,
  `Papers.arxiv_2411_15992.doubleGraphFlowEquivHeawood`: everywhere nonzero `ZMod 3`-flows on the
  double graph (directed from `V` to `Face R`) and their bijection with `HeawoodVector R`.
- `Papers.arxiv_2411_15992.taitToSpin`, `Papers.arxiv_2411_15992.isHeawoodVector_taitToSpin`,
  `Papers.arxiv_2411_15992.taitClassToHeawood`: canonical map from `K(G)` to `HeawoodVector R`.
- `Papers.arxiv_2411_15992.heawoodTaitEquiv`,
  `Papers.arxiv_2411_15992.card_taitColoringClass_eq`,
  `Papers.arxiv_2411_15992.taitColoringCount_eq_three_mul_card_heawood`: Heawood's bijection
  `TaitColoringClass G ≃ HeawoodVector R` and the resulting cardinality formulas.
- `Papers.arxiv_2411_15992.bipartiteSpin`,
  `Papers.arxiv_2411_15992.isHeawoodVector_bipartiteSpin`: explicit Heawood vector on any
  bipartite `2`-vertex-connected planar map.

## Source correspondence

- Theorem 1 (`th:heawood`, `main.tex`, lines 58–61) and its proof in
  Section 2.1 (lines 187–208): medial graph `H`, double (radial) bipartite graph `H^*`, everywhere
  nonzero `𝔽_3`-flows on `H^*` with vertex and face balance conditions, bijection `K(G) ≃` Heawood
  vectors, and explicit bipartite spin construction (`σ(v) = ±1` on the two parts).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_15992

open Finset Function SimpleGraph

/-! ### 1. Medial Graph, Double (Radial) Bipartite Graph, and Double-Graph Flows -/

section MedialAndDoubleGraph

variable {V : Type*}

/-- The medial graph `H` of `(G, R)` on vertex set `G.edgeSet`: two distinct edges are adjacent iff
some dart of one rotates directly to a dart of the other along a common face (`(R.facePerm d₁).edge
= e₂` or symmetric). -/
def medialGraph {G : SimpleGraph V} (R : G.RotationScheme) : SimpleGraph G.edgeSet where
  Adj e₁ e₂ := e₁ ≠ e₂ ∧
    ((∃ d : G.Dart, d.edge = e₁.1 ∧ (R.facePerm d).edge = e₂.1) ∨
      (∃ d : G.Dart, d.edge = e₂.1 ∧ (R.facePerm d).edge = e₁.1))
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.1 rfl

/-- Adjacency characterization in `medialGraph R`. -/
@[simp, grind =] theorem medialGraph_adj {G : SimpleGraph V} {R : G.RotationScheme}
    {e₁ e₂ : G.edgeSet} :
    (medialGraph R).Adj e₁ e₂ ↔ e₁ ≠ e₂ ∧
      ((∃ d : G.Dart, d.edge = e₁.1 ∧ (R.facePerm d).edge = e₂.1) ∨
        (∃ d : G.Dart, d.edge = e₂.1 ∧ (R.facePerm d).edge = e₁.1)) := Iff.rfl

/-- Every edge of `medialGraph R` is an edge of `G.lineGraph`. -/
theorem medialGraph_le_lineGraph {G : SimpleGraph V} (R : G.RotationScheme) :
    medialGraph R ≤ G.lineGraph := by
  intro e₁ e₂ ⟨hne, hdir⟩
  rw [lineGraph_adj_iff_exists]; refine ⟨hne, ?_⟩
  rcases hdir with ⟨d, hd1, hd2⟩ | ⟨d, hd2, hd1⟩
  · refine ⟨d.snd, ?_, ?_⟩
    · rw [← hd1]; exact Sym2.mem_mk_right d.fst d.snd
    · rw [← hd2, RotationScheme.facePerm_apply]
      have hfst : (R.rot d.symm).fst = d.snd := R.fst_rot d.symm
      rw [← hfst]; exact Sym2.mem_mk_left _ _
  · refine ⟨d.snd, ?_, ?_⟩
    · rw [← hd1, RotationScheme.facePerm_apply]
      have hfst : (R.rot d.symm).fst = d.snd := R.fst_rot d.symm
      rw [← hfst]; exact Sym2.mem_mk_left _ _
    · rw [← hd2]; exact Sym2.mem_mk_right d.fst d.snd

/-- On a finite cubic graph, `medialGraph R` coincides with `G.lineGraph`, so proper `3`-vertex
colorings of `medialGraph R` are literally Tait colorings of `G`. -/
theorem medialGraph_eq_lineGraph_of_cubic [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcub : G.IsRegularOfDegree 3) (R : G.RotationScheme) :
    medialGraph R = G.lineGraph := by
  refine le_antisymm (medialGraph_le_lineGraph R) fun e₁ e₂ hadj ↦ ?_
  rw [lineGraph_adj_iff_exists] at hadj
  obtain ⟨hne, v, hv1, hv2⟩ := hadj
  obtain ⟨w₁, hw₁⟩ : ∃ w₁, e₁.1 = s(v, w₁) := Sym2.mem_iff_exists.mp hv1
  obtain ⟨w₂, hw₂⟩ : ∃ w₂, e₂.1 = s(v, w₂) := Sym2.mem_iff_exists.mp hv2
  have hadj1 : G.Adj v w₁ := by have h := e₁.2; rw [hw₁] at h; exact h
  have hadj2 : G.Adj v w₂ := by have h := e₂.2; rw [hw₂] at h; exact h
  let d₁ : G.Dart := ⟨(v, w₁), hadj1⟩
  let d₂ : G.Dart := ⟨(v, w₂), hadj2⟩
  have hd₁_ne_d₂ : d₁ ≠ d₂ := fun h ↦ hne (Subtype.ext (by
    rw [hw₁, hw₂, show w₁ = w₂ from congrArg (fun d : G.Dart ↦ d.snd) h]))
  obtain ⟨_, _, _, hrot3, hout⟩ := outgoingDarts_cubic_orbit hcub R d₁
  have hd₂_mem : d₂ ∈ ({d' : G.Dart | d'.fst = d₁.fst} : Set G.Dart) := rfl
  rw [hout] at hd₂_mem
  refine ⟨hne, ?_⟩
  rcases hd₂_mem with hEq | hEq | hEq
  · exact (hd₁_ne_d₂ hEq.symm).elim
  · refine Or.inl ⟨d₁.symm, by simp [d₁, hw₁], ?_⟩
    rw [RotationScheme.facePerm_apply, Dart.symm_symm, ← hEq]; exact hw₂.symm
  · refine Or.inr ⟨d₂.symm, by simp [d₂, hw₂], ?_⟩
    rw [RotationScheme.facePerm_apply, Dart.symm_symm, hEq]
    have h3 : R.rot (R.rot (R.rot d₁)) = d₁ := by
      simpa [pow_succ', Equiv.Perm.mul_apply] using hrot3
    rw [h3]; exact hw₁.symm

/-- The double (radial) bipartite graph `doubleGraph R` on `V ⊕ Face R`: an edge joins `v ∈ V` and
`f ∈ Face R` iff `v ∈ faceVertSet R f`. -/
def doubleGraph {G : SimpleGraph V} (R : G.RotationScheme) : SimpleGraph (V ⊕ Face R) where
  Adj x y := match x, y with
    | Sum.inl v, Sum.inr f => v ∈ faceVertSet R f
    | Sum.inr f, Sum.inl v => v ∈ faceVertSet R f
    | _, _ => False
  symm.symm x y h := by cases x <;> cases y <;> exact h
  loopless.irrefl x h := by cases x <;> exact h

@[simp, grind =] theorem doubleGraph_adj_inl_inr {G : SimpleGraph V} (R : G.RotationScheme)
    (v : V) (f : Face R) : (doubleGraph R).Adj (Sum.inl v) (Sum.inr f) ↔ v ∈ faceVertSet R f := by
  rfl

@[simp, grind =] theorem doubleGraph_adj_inr_inl {G : SimpleGraph V} (R : G.RotationScheme)
    (f : Face R) (v : V) : (doubleGraph R).Adj (Sum.inr f) (Sum.inl v) ↔ v ∈ faceVertSet R f := by
  rfl

/-- `doubleGraph R` is bipartite between `Set.range Sum.inl` and `Set.range Sum.inr`. -/
theorem isBipartiteWith_doubleGraph {G : SimpleGraph V} (R : G.RotationScheme) :
    (doubleGraph R).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) where
  disjoint := Set.disjoint_left.mpr (by rintro _ ⟨v, rfl⟩ ⟨f, hf⟩; cases hf)
  mem_of_adj x y hadj := by
    cases x with
    | inl v =>
      cases y with
      | inl _ => exact False.elim hadj
      | inr f => exact Or.inl ⟨⟨v, rfl⟩, ⟨f, rfl⟩⟩
    | inr f =>
      cases y with
      | inl v => exact Or.inr ⟨⟨f, rfl⟩, ⟨v, rfl⟩⟩
      | inr _ => exact False.elim hadj

/-- Directed edges of the double graph oriented from `V` to `Face R`. -/
def DoubleGraphEdge {G : SimpleGraph V} (R : G.RotationScheme) : Type _ :=
  {p : V × Face R // p.1 ∈ faceVertSet R p.2}

/-- An everywhere nonzero `ZMod 3`-flow on `doubleGraph R` (with all edges directed from `V` to
`Face R`), satisfying the balance condition at every vertex `v ∈ V` and every face `f ∈ Face R`. -/
structure DoubleGraphFlow {G : SimpleGraph V} [Fintype V] (R : G.RotationScheme) where
  /-- Flow value on each directed edge `(v, f)` oriented from `V` to `Face R`. -/
  val : DoubleGraphEdge R → ZMod 3
  /-- Every edge carries a nonzero flow value in `ZMod 3`. -/
  ne_zero : ∀ e : DoubleGraphEdge R, val e ≠ 0
  /-- Kirchhoff balance at every vertex `v ∈ V`. -/
  vert_balance : ∀ v : V,
    (let _ : Fintype {f : Face R // v ∈ faceVertSet R f} := Fintype.ofFinite _
     ∑ f : {f : Face R // v ∈ faceVertSet R f}, val ⟨(v, f.1), f.2⟩ = 0)
  /-- Kirchhoff balance at every face `f ∈ Face R`. -/
  face_balance : ∀ f : Face R,
    (let _ : Fintype {v : V // v ∈ faceVertSet R f} := Fintype.ofFinite _
     ∑ v : {v : V // v ∈ faceVertSet R f}, val ⟨(v.1, f), v.2⟩ = 0)

@[ext] theorem DoubleGraphFlow.ext {G : SimpleGraph V} [Fintype V] {R : G.RotationScheme}
    {g₁ g₂ : DoubleGraphFlow R} (h : ∀ e, g₁.val e = g₂.val e) : g₁ = g₂ := by
  cases g₁; cases g₂; congr 1; exact funext h

private lemma zmod_three_sum_three_ne_zero_iff :
    ∀ a b c : ZMod 3, a ≠ 0 → b ≠ 0 → c ≠ 0 → (a + b + c = 0 ↔ a = b ∧ b = c) := by decide

private lemma doubleGraphFlow_const_at_vert [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h2 : G.IsVertexConnected 2) (hcub : G.IsRegularOfDegree 3)
    {R : G.RotationScheme} (hR : G.IsPlanarMap R) (g : DoubleGraphFlow R)
    (v : V) (f₁ f₂ : Face R) (h₁ : v ∈ faceVertSet R f₁) (h₂ : v ∈ faceVertSet R f₂) :
    g.val ⟨(v, f₁), h₁⟩ = g.val ⟨(v, f₂), h₂⟩ := by
  classical
  obtain ⟨w, hvw⟩ := (G.degree_pos_iff_exists_adj v).mp (by rw [hcub.degree_eq v]; decide)
  let d : G.Dart := ⟨(v, w), hvw⟩
  obtain ⟨hd12, hd13, hd23⟩ := three_faces_at_dart_distinct h2 hcub hR d
  let a₁ : DoubleGraphEdge R := ⟨(v, faceOf R d), ⟨d, rfl, rfl⟩⟩
  let a₂ : DoubleGraphEdge R := ⟨(v, faceOf R (R.rot d)), ⟨R.rot d, rfl, R.fst_rot d⟩⟩
  let a₃ : DoubleGraphEdge R :=
    ⟨(v, faceOf R (R.rot (R.rot d))),
      ⟨R.rot (R.rot d), rfl, (R.fst_rot (R.rot d)).trans (R.fst_rot d)⟩⟩
  let _ : Fintype {f : Face R // v ∈ faceVertSet R f} := Fintype.ofFinite _
  let S : Finset {f : Face R // v ∈ faceVertSet R f} :=
    {⟨a₁.1.2, a₁.2⟩, ⟨a₂.1.2, a₂.2⟩, ⟨a₃.1.2, a₃.2⟩}
  have hSuniv : S = Finset.univ := by
    ext ⟨f, hf⟩
    simp only [S, Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, iff_true,
      Subtype.mk.injEq]
    exact (mem_faceVertSet_iff_three_faces hcub R (d := d) rfl f).mp hf
  have hbal : ∑ x : {f : Face R // v ∈ faceVertSet R f}, g.val ⟨(v, x.1), x.2⟩ = 0 :=
    g.vert_balance v
  rw [← hSuniv] at hbal
  have h12' : (⟨a₁.1.2, a₁.2⟩ : {f : Face R // v ∈ faceVertSet R f}) ≠ ⟨a₂.1.2, a₂.2⟩ :=
    fun h ↦ hd12 (congrArg Subtype.val h)
  have h13' : (⟨a₁.1.2, a₁.2⟩ : {f : Face R // v ∈ faceVertSet R f}) ≠ ⟨a₃.1.2, a₃.2⟩ :=
    fun h ↦ hd13 (congrArg Subtype.val h)
  have h23' : (⟨a₂.1.2, a₂.2⟩ : {f : Face R // v ∈ faceVertSet R f}) ≠ ⟨a₃.1.2, a₃.2⟩ :=
    fun h ↦ hd23 (congrArg Subtype.val h)
  dsimp only [S] at hbal
  rw [Finset.sum_insert (by simp [h12', h13']), Finset.sum_insert (by simp [h23']),
    Finset.sum_singleton, ← add_assoc] at hbal
  obtain ⟨heq12, heq23⟩ := (zmod_three_sum_three_ne_zero_iff _ _ _
    (g.ne_zero a₁) (g.ne_zero a₂) (g.ne_zero a₃)).mp hbal
  have hall : ∀ (f : Face R) (hf : v ∈ faceVertSet R f), g.val ⟨(v, f), hf⟩ = g.val a₁ := by
    intro f hf
    rcases (mem_faceVertSet_iff_three_faces hcub R (d := d) rfl f).mp hf with rfl | rfl | rfl
    · rfl
    · exact heq12.symm
    · exact heq23.symm.trans heq12.symm
  exact (hall f₁ h₁).trans (hall f₂ h₂).symm

/-- On a finite `2`-vertex-connected cubic planar map, everywhere nonzero `ZMod 3`-flows on the
double graph are in canonical bijection with `HeawoodVector R`. -/
noncomputable def doubleGraphFlowEquivHeawood [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h2 : G.IsVertexConnected 2) (hcub : G.IsRegularOfDegree 3)
    {R : G.RotationScheme} (hR : G.IsPlanarMap R) :
    DoubleGraphFlow R ≃ HeawoodVector R where
  toFun g := ⟨fun v ↦
    let hw := (G.degree_pos_iff_exists_adj v).mp (by rw [hcub.degree_eq v]; decide)
    let d : G.Dart := ⟨(v, Classical.choose hw), Classical.choose_spec hw⟩
    g.val ⟨(v, faceOf R d), ⟨d, rfl, rfl⟩⟩, by
    refine ⟨fun v ↦ g.ne_zero _, fun f ↦ ?_⟩
    classical
    rw [isProperForFace_iff, faceSpinSum_def]
    let _ : Fintype {v : V // v ∈ faceVertSet R f} := Fintype.ofFinite _
    have hfb : ∑ v : {v : V // v ∈ faceVertSet R f}, g.val ⟨(v.1, f), v.2⟩ = 0 := g.face_balance f
    rw [← hfb]
    refine Finset.sum_bij (fun v hv ↦ (⟨v, (Finset.mem_filter.mp hv).2⟩ :
        {v : V // v ∈ faceVertSet R f}))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun ⟨v, hv⟩ _ ↦ ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩, rfl⟩) (fun v hv ↦ ?_)
    exact doubleGraphFlow_const_at_vert h2 hcub hR g v _ f _ (Finset.mem_filter.mp hv).2⟩
  invFun σ :=
    { val := fun e ↦ σ.val e.val.1
      ne_zero := fun e ↦ σ.prop.1 e.val.1
      vert_balance := fun v ↦ by
        dsimp only
        let _ : Fintype {f : Face R // v ∈ faceVertSet R f} := Fintype.ofFinite _
        have hc3 : Fintype.card {f : Face R // v ∈ faceVertSet R f} = 3 := by
          rw [← Nat.card_eq_fintype_card]
          exact card_faces_containing_vertex_eq_three h2 hcub hR v
        rw [Finset.sum_const, Finset.card_univ, hc3, nsmul_eq_mul,
          show ((3 : ℕ) : ZMod 3) = 0 by decide, zero_mul]
      face_balance := fun f ↦ by
        classical
        dsimp only
        let _ : Fintype {v : V // v ∈ faceVertSet R f} := Fintype.ofFinite _
        have hprop : faceSpinSum R σ.val f = 0 := σ.prop.2 f
        rw [faceSpinSum_def] at hprop; rw [← hprop]
        exact Finset.sum_bij (fun (v : {v : V // v ∈ faceVertSet R f}) _ ↦ v.1)
          (fun v _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ v.1, v.2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun v hv ↦ ⟨⟨v, (Finset.mem_filter.mp hv).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl) }
  left_inv g := by
    ext ⟨⟨v, f⟩, hvf⟩
    exact doubleGraphFlow_const_at_vert h2 hcub hR g v _ f _ hvf
  right_inv _ := rfl

end MedialAndDoubleGraph

/-! ### 2. Forward Map `K(G) → HeawoodVector R` and Injectivity -/

section HeawoodForward

variable {V : Type*}

private lemma zmod_three_cyclic_diff :
    ∀ a b c : ZMod 3, a ≠ b → a ≠ c → b ≠ c →
      b - a = c - b ∧ c - b = a - c ∧ b - a ≠ 0 := by decide

/-- Color of a dart's underlying undirected edge under an edge labeling. -/
def dartColor {G : SimpleGraph V} (c : G.EdgeLabeling (ZMod 3)) (d : G.Dart) : ZMod 3 :=
  c ⟨d.edge, d.edge_mem⟩

@[simp] theorem dartColor_symm {G : SimpleGraph V} (c : G.EdgeLabeling (ZMod 3)) (d : G.Dart) :
    dartColor c d.symm = dartColor c d := by simp [dartColor, Dart.edge_symm]

@[simp] theorem dartColor_shift {G : SimpleGraph V} (a : ZMod 3) (c : TaitColoring G)
    (d : G.Dart) : dartColor (shiftTaitColoring a c).val d = dartColor c.val d + a := rfl

private lemma list_range_sum_sub {G' : Type*} [AddCommGroup G'] (φ : ℕ → G') (n : ℕ) :
    ((List.range n).map (fun k ↦ φ (k + 1) - φ k)).sum = φ n - φ 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, List.map_singleton,
      List.sum_singleton]
    abel

/-- On a finite cubic graph, for any Tait coloring `c` and dart `d`, the step
`dartColor c.val (R.rot d) - dartColor c.val d` is nonzero and independent of the choice of dart
originating at `d.fst`. -/
theorem tait_step_at_dart_eq [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcub : G.IsRegularOfDegree 3) (R : G.RotationScheme) (c : TaitColoring G) :
    (∀ d : G.Dart, dartColor c.val (R.rot d) - dartColor c.val d ≠ 0) ∧
    (∀ d₁ d₂ : G.Dart, d₁.fst = d₂.fst →
      dartColor c.val (R.rot d₁) - dartColor c.val d₁ =
        dartColor c.val (R.rot d₂) - dartColor c.val d₂) := by
  have hdistinct : ∀ d : G.Dart,
      dartColor c.val d ≠ dartColor c.val (R.rot d) ∧
      dartColor c.val d ≠ dartColor c.val (R.rot (R.rot d)) ∧
      dartColor c.val (R.rot d) ≠ dartColor c.val (R.rot (R.rot d)) := by
    intro d
    obtain ⟨hd12, hd13, hd23, _, _⟩ := outgoingDarts_cubic_orbit hcub R d
    have hprop := isProperEdgeColoring_iff_forall_adj.mp c.prop
    have hdcol : ∀ d' : G.Dart, ∀ hfst : d'.fst = d.fst,
        dartColor c.val d' = c.val ⟨s(d.fst, d'.snd), hfst ▸ d'.adj⟩ :=
      fun d' hfst ↦ congrArg c.val (Subtype.ext (by dsimp only [Dart.edge]; rw [hfst]))
    refine ⟨fun heq ↦ hd12 ?_, fun heq ↦ hd13 ?_, fun heq ↦ hd23 ?_⟩
    · rw [hdcol d rfl, hdcol (R.rot d) (R.fst_rot d)] at heq
      exact Dart.ext _ _ (Prod.ext (R.fst_rot d).symm (hprop _ _ _ _ _ heq))
    · have hfst2 : (R.rot (R.rot d)).fst = d.fst := (R.fst_rot (R.rot d)).trans (R.fst_rot d)
      rw [hdcol d rfl, hdcol (R.rot (R.rot d)) hfst2] at heq
      exact Dart.ext _ _ (Prod.ext hfst2.symm (hprop _ _ _ _ _ heq))
    · have hcol1 : dartColor c.val (R.rot d) =
          c.val ⟨s((R.rot d).fst, (R.rot d).snd), (R.rot d).adj⟩ := rfl
      have hcol2 : dartColor c.val (R.rot (R.rot d)) =
          c.val ⟨s((R.rot d).fst, (R.rot (R.rot d)).snd),
            (R.fst_rot (R.rot d)) ▸ (R.rot (R.rot d)).adj⟩ :=
        congrArg c.val (Subtype.ext (by dsimp only [Dart.edge]; rw [R.fst_rot]))
      rw [hcol1, hcol2] at heq
      exact Dart.ext _ _ (Prod.ext (R.fst_rot (R.rot d)).symm (hprop _ _ _ _ _ heq))
  refine ⟨fun d ↦ (zmod_three_cyclic_diff _ _ _ (hdistinct d).1 (hdistinct d).2.1
      (hdistinct d).2.2).2.2, fun d₁ d₂ hfst ↦ ?_⟩
  obtain ⟨_, _, _, hrot3, hout⟩ := outgoingDarts_cubic_orbit hcub R d₁
  have h3 : R.rot (R.rot (R.rot d₁)) = d₁ := by
    simpa [pow_succ', Equiv.Perm.mul_apply] using hrot3
  obtain ⟨heq1, heq2, _⟩ := zmod_three_cyclic_diff _ _ _ (hdistinct d₁).1 (hdistinct d₁).2.1
    (hdistinct d₁).2.2
  have hd₂ : d₂ ∈ ({d' : G.Dart | d'.fst = d₁.fst} : Set G.Dart) := hfst.symm
  rw [hout] at hd₂
  rcases hd₂ with rfl | rfl | rfl
  · rfl
  · exact heq1
  · rw [h3]; exact heq1.trans heq2

/-- Spin vector associated to a Tait coloring `c` of a finite cubic graph `(G, R)`. -/
noncomputable def taitToSpin [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcub : G.IsRegularOfDegree 3) (R : G.RotationScheme) (c : TaitColoring G) (v : V) : ZMod 3 :=
  let hw := (G.degree_pos_iff_exists_adj v).mp (by rw [hcub.degree_eq v]; decide)
  let d : G.Dart := ⟨(v, Classical.choose hw), Classical.choose_spec hw⟩
  dartColor c.val (R.rot d) - dartColor c.val d

/-- Evaluation of `taitToSpin` at the tail `d.fst` of any dart `d`. -/
@[simp, grind =] theorem taitToSpin_fst [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcub : G.IsRegularOfDegree 3) (R : G.RotationScheme) (c : TaitColoring G) (d : G.Dart) :
    taitToSpin hcub R c d.fst = dartColor c.val (R.rot d) - dartColor c.val d :=
  (tait_step_at_dart_eq hcub R c).2 _ d rfl

/-- `taitToSpin` is invariant under cyclic color shifts `shiftTaitColoring a c`. -/
@[simp] theorem taitToSpin_shift [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcub : G.IsRegularOfDegree 3) (R : G.RotationScheme) (a : ZMod 3) (c : TaitColoring G) :
    taitToSpin hcub R (shiftTaitColoring a c) = taitToSpin hcub R c := by
  ext v
  obtain ⟨w, hvw⟩ := (G.degree_pos_iff_exists_adj v).mp (by rw [hcub.degree_eq v]; decide)
  let d : G.Dart := ⟨(v, w), hvw⟩
  change taitToSpin hcub R (shiftTaitColoring a c) d.fst = taitToSpin hcub R c d.fst
  rw [taitToSpin_fst, taitToSpin_fst, dartColor_shift, dartColor_shift]; ring

/-- On a `2`-vertex-connected finite cubic planar map, `taitToSpin hcub R c` is a Heawood vector
for every Tait coloring `c`. -/
theorem isHeawoodVector_taitToSpin [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h2 : G.IsVertexConnected 2) (hcub : G.IsRegularOfDegree 3)
    {R : G.RotationScheme} (hR : G.IsPlanarMap R) (c : TaitColoring G) :
    IsHeawoodVector R (taitToSpin hcub R c) := by
  refine ⟨fun v ↦ ?_, fun f ↦ ?_⟩
  · obtain ⟨w, hvw⟩ := (G.degree_pos_iff_exists_adj v).mp (by rw [hcub.degree_eq v]; decide)
    let d : G.Dart := ⟨(v, w), hvw⟩
    change taitToSpin hcub R c d.fst ≠ 0
    rw [taitToSpin_fst]; exact (tait_step_at_dart_eq hcub R c).1 d
  · obtain ⟨d₀, rfl⟩ := faceOf_surjective R f
    have hfin : R.HasFiniteFace d₀ := R.hasFiniteFace_of_finite d₀
    rw [isProperForFace_iff, faceSpinSum_eq_faceWalk_sum h2 hR _ d₀]
    have hrot_sum : (((R.faceWalk d₀).map (taitToSpin hcub R c)).sum) =
        ((rotateSeqWalk (R.faceWalk d₀)).map (taitToSpin hcub R c)).sum := by
      cases R.faceWalk d₀ with | nil => rfl | cons x xs => simp [rotateSeqWalk_cons, add_comm]
    rw [hrot_sum, ← R.faceWalk_facePerm hfin]
    change (((List.range (R.faceLen (R.facePerm d₀))).map
        (fun k ↦ ((R.facePerm ^ k) (R.facePerm d₀)).fst)).map (taitToSpin hcub R c)).sum = 0
    rw [R.faceLen_facePerm d₀, List.map_map]
    have hterm : ∀ k : ℕ,
        (taitToSpin hcub R c ∘ fun k ↦ ((R.facePerm ^ k) (R.facePerm d₀)).fst) k =
          dartColor c.val ((R.facePerm ^ (k + 1)) d₀) - dartColor c.val ((R.facePerm ^ k) d₀) := by
      intro k; dsimp only [Function.comp_apply]
      have hk1 : (R.facePerm ^ k) (R.facePerm d₀) = (R.facePerm ^ (k + 1)) d₀ := by
        rw [pow_succ]; rfl
      have hk_step : (R.facePerm ^ (k + 1)) d₀ = R.rot ((R.facePerm ^ k) d₀).symm := by
        rw [pow_succ', Equiv.Perm.mul_apply, RotationScheme.facePerm_apply]
      have hfst_eq : ((R.facePerm ^ k) (R.facePerm d₀)).fst = ((R.facePerm ^ k) d₀).symm.fst := by
        rw [hk1, hk_step, R.fst_rot]
      rw [hfst_eq, taitToSpin_fst, ← hk_step, dartColor_symm]
    rw [show List.map (taitToSpin hcub R c ∘ fun k ↦ ((R.facePerm ^ k) (R.facePerm d₀)).fst)
          (List.range (R.faceLen d₀)) =
        (List.range (R.faceLen d₀)).map
          (fun k ↦ dartColor c.val ((R.facePerm ^ (k + 1)) d₀) -
            dartColor c.val ((R.facePerm ^ k) d₀)) from
        List.map_congr_left fun k _ ↦ hterm k]
    rw [list_range_sum_sub (fun k ↦ dartColor c.val ((R.facePerm ^ k) d₀)) (R.faceLen d₀),
      R.pow_faceLen_facePerm hfin, pow_zero, Equiv.Perm.one_apply, sub_self]

/-- Canonical map `K(G) → HeawoodVector R` descending `taitToSpin` to cyclic-shift classes. -/
noncomputable def taitClassToHeawood [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h2 : G.IsVertexConnected 2) (hcub : G.IsRegularOfDegree 3)
    {R : G.RotationScheme} (hR : G.IsPlanarMap R) :
    TaitColoringClass G → HeawoodVector R :=
  Quotient.lift (fun c ↦ ⟨taitToSpin hcub R c, isHeawoodVector_taitToSpin h2 hcub hR c⟩)
    (fun c₁ c₂ ⟨a, ha⟩ ↦ Subtype.ext (by subst ha; exact (taitToSpin_shift hcub R a c₁).symm))

@[simp] theorem taitClassToHeawood_mk [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h2 : G.IsVertexConnected 2) (hcub : G.IsRegularOfDegree 3)
    {R : G.RotationScheme} (hR : G.IsPlanarMap R) (c : TaitColoring G) :
    (taitClassToHeawood h2 hcub hR (toTaitColoringClass c)).val = taitToSpin hcub R c := rfl

/-- On a finite connected cubic graph, if two Tait colorings induce the same spin vector, they lie
in the same cyclic-shift class in `K(G)`. -/
theorem toTaitColoringClass_eq_of_taitToSpin_eq [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hcub : G.IsRegularOfDegree 3)
    (R : G.RotationScheme) {c₁ c₂ : TaitColoring G}
    (hspin : taitToSpin hcub R c₁ = taitToSpin hcub R c₂) :
    toTaitColoringClass c₁ = toTaitColoringClass c₂ := by
  have hne : G.edgeSet.Nonempty := by
    obtain ⟨v₀⟩ := hconn.nonempty
    obtain ⟨w₀, hvw₀⟩ := (G.degree_pos_iff_exists_adj v₀).mp (by rw [hcub.degree_eq v₀]; decide)
    exact ⟨s(v₀, w₀), hvw₀⟩
  let δ : G.Dart → ZMod 3 := fun d ↦ dartColor c₂.val d - dartColor c₁.val d
  have hδ_symm : ∀ d : G.Dart, δ d.symm = δ d := fun d ↦ by simp [δ]
  have hδ_rot : ∀ d : G.Dart, δ (R.rot d) = δ d := fun d ↦ by
    have h1 := congrFun hspin d.fst
    rw [taitToSpin_fst, taitToSpin_fst] at h1
    dsimp only [δ]; exact sub_eq_zero.mp (by linear_combination -h1)
  have hδ_fst : ∀ d₁ d₂ : G.Dart, d₁.fst = d₂.fst → δ d₁ = δ d₂ := fun d₁ d₂ hfst ↦ by
    obtain ⟨_, _, _, _, hout⟩ := outgoingDarts_cubic_orbit hcub R d₁
    have hd₂ : d₂ ∈ ({d' : G.Dart | d'.fst = d₁.fst} : Set G.Dart) := hfst.symm
    rw [hout] at hd₂; rcases hd₂ with rfl | rfl | rfl
    · rfl
    · exact (hδ_rot d₁).symm
    · rw [hδ_rot (R.rot d₁), hδ_rot d₁]
  have hδ_walk : ∀ {u v : V} (p : G.Walk u v) (d₁ d₂ : G.Dart),
      d₁.fst = u → d₂.fst = v → δ d₁ = δ d₂ := by
    intro u v p; induction p with
    | nil => intro d₁ d₂ h1 h2; exact hδ_fst d₁ d₂ (h1.trans h2.symm)
    | @cons a b x hab q ih =>
      intro d₁ d₂ ha hx
      let dab : G.Dart := ⟨(a, b), hab⟩
      exact ((hδ_fst d₁ dab ha).trans (hδ_symm dab).symm).trans (ih dab.symm d₂ rfl hx)
  obtain ⟨e₀, he₀⟩ := hne
  induction e₀ using Sym2.ind with | _ u₀ v₀ =>
    let d₀ : G.Dart := ⟨(u₀, v₀), he₀⟩
    refine Quotient.sound ⟨δ d₀, ?_⟩
    ext ⟨e, he⟩
    induction e using Sym2.ind with | _ u v =>
      let d : G.Dart := ⟨(u, v), he⟩
      obtain ⟨p⟩ := hconn.preconnected u₀ u
      have hconst : δ d₀ = δ d := hδ_walk p d₀ d rfl rfl
      change dartColor c₁.val d + δ d₀ = dartColor c₂.val d
      rw [hconst]; dsimp only [δ]; ring

/-- Injectivity of `taitClassToHeawood` on any finite `2`-vertex-connected cubic planar map. -/
theorem injective_taitClassToHeawood [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h2 : G.IsVertexConnected 2) (hcub : G.IsRegularOfDegree 3)
    {R : G.RotationScheme} (hR : G.IsPlanarMap R) :
    Function.Injective (taitClassToHeawood h2 hcub hR) := by
  intro q₁ q₂ heq
  obtain ⟨c₁, hc₁⟩ := Quotient.exists_rep q₁; obtain ⟨c₂, hc₂⟩ := Quotient.exists_rep q₂
  have hq₁ : toTaitColoringClass c₁ = q₁ := hc₁; have hq₂ : toTaitColoringClass c₂ = q₂ := hc₂
  rw [← hq₁, ← hq₂] at heq ⊢
  exact toTaitColoringClass_eq_of_taitToSpin_eq (connected_of_twoConnected h2) hcub R
    (congrArg Subtype.val heq)

end HeawoodForward

/-! ### 3. Surjectivity and Heawood's Bijection -/

section HeawoodBijection

variable {V : Type*}

/-- Surjectivity of `taitClassToHeawood`: every Heawood vector on a finite `2`-vertex-connected
cubic planar map arises from a Tait coloring class in `K(G)`. -/
theorem surjective_taitClassToHeawood [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h2 : G.IsVertexConnected 2) (hcub : G.IsRegularOfDegree 3)
    {R : G.RotationScheme} (hR : G.IsPlanarMap R) :
    Function.Surjective (taitClassToHeawood h2 hcub hR) := by
  intro σ
  obtain ⟨e₀, he₀⟩ := edgeSet_nonempty_of_twoConnected h2
  induction e₀ using Sym2.ind with | _ u₀ v₀ =>
    let d₀ : G.Dart := ⟨(u₀, v₀), he₀⟩
    let c := heawoodToTait h2 hcub hR d₀ σ
    refine ⟨toTaitColoringClass c, Subtype.ext ?_⟩
    rw [taitClassToHeawood_mk]; ext v
    obtain ⟨w, hvw⟩ := (G.degree_pos_iff_exists_adj v).mp (by rw [hcub.degree_eq v]; decide)
    let d : G.Dart := ⟨(v, w), hvw⟩
    change taitToSpin hcub R c d.fst = σ.val d.fst
    rw [taitToSpin_fst]
    unfold dartColor
    rw [heawoodToTait_dartColor h2 hcub hR d₀ σ (R.rot d),
      heawoodToTait_dartColor h2 hcub hR d₀ σ d,
      heawood_colDart_step h2 hcub hR d₀ σ d]
    ring

/-- **Heawood's Theorem (1898)**: on any finite `2`-vertex-connected cubic planar map `(G, R)`,
`taitClassToHeawood` is a bijection between the set `K(G)` of Tait coloring classes modulo cyclic
color shifts and the set `HeawoodVector R` of Heawood spin vectors proper for all faces. -/
noncomputable def heawoodTaitEquiv [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h2 : G.IsVertexConnected 2) (hcub : G.IsRegularOfDegree 3)
    {R : G.RotationScheme} (hR : G.IsPlanarMap R) :
    TaitColoringClass G ≃ HeawoodVector R :=
  Equiv.ofBijective (taitClassToHeawood h2 hcub hR)
    ⟨injective_taitClassToHeawood h2 hcub hR, surjective_taitClassToHeawood h2 hcub hR⟩

@[simp] theorem heawoodTaitEquiv_apply [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h2 : G.IsVertexConnected 2) (hcub : G.IsRegularOfDegree 3)
    {R : G.RotationScheme} (hR : G.IsPlanarMap R) (q : TaitColoringClass G) :
    heawoodTaitEquiv h2 hcub hR q = taitClassToHeawood h2 hcub hR q := rfl

/-- Cardinality of `K(G)` equals the number of Heawood vectors on `(G, R)`. -/
theorem card_taitColoringClass_eq [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h2 : G.IsVertexConnected 2) (hcub : G.IsRegularOfDegree 3)
    {R : G.RotationScheme} (hR : G.IsPlanarMap R) :
    Nat.card (TaitColoringClass G) = Nat.card (HeawoodVector R) :=
  Nat.card_congr (heawoodTaitEquiv h2 hcub hR)

/-- On any finite `2`-vertex-connected cubic planar map `(G, R)`, the number of Tait colorings
satisfies `χ'_3(G) = 3 |HeawoodVector R|`. -/
theorem taitColoringCount_eq_three_mul_card_heawood [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h2 : G.IsVertexConnected 2) (hcub : G.IsRegularOfDegree 3)
    {R : G.RotationScheme} (hR : G.IsPlanarMap R) :
    taitColoringCount G = 3 * Nat.card (HeawoodVector R) := by
  rw [taitColoringCount_eq_three_mul_card_classes (edgeSet_nonempty_of_twoConnected h2),
    card_taitColoringClass_eq h2 hcub hR]

/-! ### 4. Explicit Heawood Vector in the Bipartite Case (Section 2.1 Remark) -/

/-- Spin assignment associated to a `2`-coloring `c : G.Coloring (Fin 2)` of a bipartite graph:
`+1` on color `0` and `-1` on color `1`. -/
def bipartiteSpin {G : SimpleGraph V} (c : G.Coloring (Fin 2)) (v : V) : ZMod 3 :=
  if c v = 0 then 1 else -1

@[simp, grind =] theorem bipartiteSpin_apply {G : SimpleGraph V} (c : G.Coloring (Fin 2))
    (v : V) : bipartiteSpin c v = if c v = 0 then 1 else -1 := rfl

private lemma alternating_pm_one_sum_eq_zero :
    ∀ (k : ℕ) (L : List (Fin 2)), L.length = 2 * k → L.IsChain (· ≠ ·) →
      (L.map (fun x : Fin 2 ↦ if x = 0 then (1 : ZMod 3) else -1)).sum = 0
  | 0, L, hlen, _ => by
    have : L = [] := List.eq_nil_of_length_eq_zero hlen
    subst this; rfl
  | k + 1, L, hlen, hc => by
    rcases L with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp at hlen
    · exfalso; simp at hlen; omega
    · obtain ⟨hab, hrest⟩ := List.isChain_cons_cons.mp hc
      have hrest' : rest.IsChain (· ≠ ·) := by
        cases rest with
        | nil => exact List.isChain_nil
        | cons x xs => exact (List.isChain_cons_cons.mp hrest).2
      have hpair : (if a = 0 then (1 : ZMod 3) else -1) +
          (if b = 0 then (1 : ZMod 3) else -1) = 0 := by
        fin_cases a <;> fin_cases b <;> first | exact (hab rfl).elim | decide
      simp only [List.map_cons, List.sum_cons, ← add_assoc, hpair, zero_add]
      exact alternating_pm_one_sum_eq_zero k rest (by simp at hlen; omega) hrest'

/-- On any finite `2`-vertex-connected planar map `(G, R)` with a `2`-vertex-coloring
`c : G.Coloring (Fin 2)`, `bipartiteSpin c` is a Heawood vector. -/
theorem isHeawoodVector_bipartiteSpin [Fintype V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) {R : G.RotationScheme} (hR : G.IsPlanarMap R)
    (c : G.Coloring (Fin 2)) :
    IsHeawoodVector R (bipartiteSpin c) := by
  refine ⟨fun v ↦ ?_, fun f ↦ ?_⟩
  · simp only [bipartiteSpin_apply]; split_ifs <;> decide
  · obtain ⟨d₀, rfl⟩ := faceOf_surjective R f
    have hfin : R.HasFiniteFace d₀ := R.hasFiniteFace_of_finite d₀
    rw [isProperForFace_iff, faceSpinSum_eq_faceWalk_sum h2 hR _ d₀]
    let W := R.faceWalk d₀
    have hW_ne : W ≠ [] := R.faceWalk_ne_nil hfin
    obtain ⟨_, hcW, hwrapW⟩ := R.isClosedSeqWalk_faceWalk hfin
    have hne_adj : ∀ {u v : V}, G.WalkStep u v → u ≠ v → c u ≠ c v :=
      fun hs hne ↦ c.valid (hs.resolve_left hne)
    obtain ⟨hnd, hlen_ge3⟩ := hR.faceWalk_nodup_of_twoConnected h2 d₀
    have hWlen : 3 ≤ W.length := hlen_ge3
    have hc_ne : (W.map c).IsChain (· ≠ ·) := by
      rw [List.isChain_map, List.isChain_iff_getElem]
      intro i hi
      have hne_i : W[i] ≠ W[i + 1] := fun heq ↦ by
        have := hnd.getElem_inj_iff.mp heq; omega
      exact hne_adj ((List.isChain_iff_getElem.mp hcW) i hi) hne_i
    have hWc_ne : W.map c ≠ [] := fun h ↦ hW_ne (List.map_eq_nil_iff.mp h)
    have hwrap_ne : (W.map c).head hWc_ne ≠ (W.map c).getLast hWc_ne := by
      rw [List.head_map, List.getLast_map]
      have hne_ends : W.head hW_ne ≠ W.getLast hW_ne := by
        rw [← List.getElem_zero (by omega), List.getLast_eq_getElem hW_ne]
        intro heq; have := hnd.getElem_inj_iff.mp heq; omega
      exact hne_adj hwrapW hne_ends
    have heven : Even (W.map c).length := by
      have halt : ∀ (M : List (Fin 2)) (hM : M ≠ []), M.IsChain (· ≠ ·) →
          (Even M.length ↔ M.head hM ≠ M.getLast hM) := by
        intro M; induction M with
        | nil => intro hM; exact (hM rfl).elim
        | cons x xs ih =>
          intro _ hcM
          cases xs with
          | nil => simp
          | cons y ys =>
            obtain ⟨hxy, hys⟩ := List.isChain_cons_cons.mp hcM
            have ih' := ih (List.cons_ne_nil y ys) hys
            simp only [List.length_cons, List.head_cons,
              List.getLast_cons (List.cons_ne_nil y ys)] at ih' ⊢
            have hpar : Even (ys.length + 1 + 1) ↔ ¬ Even (ys.length + 1) := by
              rcases Nat.even_or_odd (ys.length + 1) with he | ho
              · simp [he]
              · have hne : ¬ Even (ys.length + 1) := Nat.not_even_iff_odd.mpr ho
                have he2 : Even (ys.length + 1 + 1) := by
                  obtain ⟨m, hm⟩ := ho; exact ⟨m + 1, by omega⟩
                simp [hne, he2]
            rw [hpar, ih', not_ne_iff]
            generalize (y :: ys).getLast (List.cons_ne_nil y ys) = z
            fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all
      exact (halt (W.map c) hWc_ne hc_ne).mpr hwrap_ne
    obtain ⟨k, hk⟩ := heven
    have hmap_eq : W.map (bipartiteSpin c) =
        (W.map c).map (fun x : Fin 2 ↦ if x = 0 then (1 : ZMod 3) else -1) := by
      rw [List.map_map]; rfl
    rw [hmap_eq]
    exact alternating_pm_one_sum_eq_zero k (W.map c) (by omega) hc_ne

/-- Every finite `2`-vertex-connected bipartite planar map admits a Heawood vector. -/
theorem exists_heawoodVector_of_isBipartite [Fintype V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) {R : G.RotationScheme} (hR : G.IsPlanarMap R)
    (hbip : G.IsBipartite) : Nonempty (HeawoodVector R) := by
  obtain ⟨c⟩ := hbip
  exact ⟨⟨bipartiteSpin c, isHeawoodVector_bipartiteSpin h2 hR c⟩⟩

end HeawoodBijection

end Papers.arxiv_2411_15992
