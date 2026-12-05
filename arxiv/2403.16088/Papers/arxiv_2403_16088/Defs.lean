module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debra Boutin, Alice Dean, "Geochromatic
   Number when Crossings are Independent", arXiv:2403.16088, https://arxiv.org/abs/2403.16088.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Polygon.SignedArea
public import PaperLib.Topology.Dimension.GeneralPosition
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Metric

import Mathlib.Analysis.Convex.Segment

/-!
# Definitions and Crossing Relations for Geometric Graphs

Foundational definitions, morphisms, coloring parameters, and crossing-distance notions for
Boutin and Dean's study of geochromatic numbers under independent crossings.

## Main declarations

- `GeometricGraph`, `EdgesCross`, `IsCrossing`, `HasCrossing`: straight-line plane graphs in
  general position and edge crossings.
- `crossingEdist`, `AllCrossingsDistAtLeast`, `HasIndependentCrossings`: vertex graph-distance
  between crossings via `SimpleGraph.edist` and crossing independence.
- `GeoHom`, `GeometricIso`, `GeoColorable`, `geochromaticNumber`: geometric homomorphisms,
  isomorphisms, and the geochromatic number $X(\overline{G})$.
- `IsPseudoGeoColoring`, `PseudoGeoColorable`, `pseudoGeochromaticNumber`: pseudo-geochromatic
  colorings and $X'(\overline{G})$.

## Source correspondence

- `GeochromIndep.tex` lines 92–100 (Introduction definitions)
- `GeochromIndep.tex` lines 216–217 (Definition 1, $X(\overline{G})$)
- `GeochromIndep.tex` lines 244–247 (Definitions of crossing edge/vertex, distance, independence)
- `GeochromIndep.tex` line 477 (Pseudo-geochromatic number $X'(\overline{G})$)
- Source version: `arXiv:2403.16088` (2024-03-24).

## Formalization Notes

None for the definitions in this file.
-/

public section

namespace Papers.arxiv_2403_16088

open EuclideanGeometry Function Set

/-! ### Geometric graphs and oriented crossing criteria -/

/-- A straight-line geometric graph in the Euclidean plane with vertices in general position
(no three collinear). -/
@[ext]
structure GeometricGraph (V : Type*) where
  /-- The underlying abstract simple graph. -/
  graph : SimpleGraph V
  /-- The planar placement of the vertices. -/
  pos : V → EuclideanSpace ℝ (Fin 2)
  /-- General position of the vertex placement (every subset of at most 3 vertices is affinely
  independent). -/
  generalPosition : EuclideanSpace.InGeneralPosition pos

namespace GeometricGraph

variable {V W X : Type*}

/-- Every geometric graph has an injective vertex placement. -/
theorem pos_injective (Gbar : GeometricGraph V) : Injective Gbar.pos :=
  Gbar.generalPosition.injective Nat.two_pos

/-- Restrict a geometric graph to a subset of vertices. -/
def induce (Gbar : GeometricGraph V) (s : Set V) : GeometricGraph s where
  graph := Gbar.graph.induce s
  pos := fun v ↦ Gbar.pos v.1
  generalPosition := Gbar.generalPosition.comp_injective Subtype.val_injective

@[simp]
theorem induce_graph (Gbar : GeometricGraph V) (s : Set V) :
    (Gbar.induce s).graph = Gbar.graph.induce s := by rfl

@[simp]
theorem induce_pos (Gbar : GeometricGraph V) (s : Set V) (v : s) :
    (Gbar.induce s).pos v = Gbar.pos v.1 := by rfl

/-- Oriented signed area of `(a, b, x)` in the standard orientation of `ℝ²`. -/
noncomputable def orientedSide (a b x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  stdPlaneOrientation.areaForm (b -ᵥ a) (x -ᵥ a)

theorem orientedSide_def (a b x : EuclideanSpace ℝ (Fin 2)) :
    orientedSide a b x = stdPlaneOrientation.areaForm (b -ᵥ a) (x -ᵥ a) := by rfl

theorem orientedSide_eq_areaForm (a b x : EuclideanSpace ℝ (Fin 2)) :
    orientedSide a b x = (b 0 - a 0) * (x 1 - a 1) - (b 1 - a 1) * (x 0 - a 0) := by
  simp only [orientedSide, stdPlaneOrientation_areaForm_apply, vsub_eq_sub, PiLp.sub_apply]

@[simp]
theorem orientedSide_self_left (a b : EuclideanSpace ℝ (Fin 2)) :
    orientedSide a b a = 0 := by
  simp [orientedSide]

@[simp]
theorem orientedSide_self_right (a b : EuclideanSpace ℝ (Fin 2)) :
    orientedSide a b b = 0 := by
  simp [orientedSide_eq_areaForm]; ring

theorem orientedSide_swap (a b x : EuclideanSpace ℝ (Fin 2)) :
    orientedSide b a x = -orientedSide a b x := by
  simp [orientedSide_eq_areaForm]; ring

theorem orientedSide_cycle (a b c : EuclideanSpace ℝ (Fin 2)) :
    orientedSide a b c = orientedSide b c a := by
  simp [orientedSide_eq_areaForm]; ring

theorem orientedSide_ne_zero_iff_affineIndependent (a b c : EuclideanSpace ℝ (Fin 2)) :
    orientedSide a b c ≠ 0 ↔ AffineIndependent ℝ ![a, b, c] :=
  stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent a b c

theorem orientedSide_lineMap (a b x y : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    orientedSide a b ((1 - t) • x + t • y) =
      (1 - t) * orientedSide a b x + t * orientedSide a b y := by
  simp [orientedSide_eq_areaForm]; ring

theorem orientedSide_affineIndependent_of_three (Gbar : GeometricGraph V)
    {a b c : V} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    orientedSide (Gbar.pos a) (Gbar.pos b) (Gbar.pos c) ≠ 0 := by
  classical
  rw [orientedSide_ne_zero_iff_affineIndependent]
  let S : Finset V := {a, b, c}
  have hS : S.card ≤ 3 := by
    calc S.card ≤ ({b, c} : Finset V).card + 1 := Finset.card_insert_le _ _
      _ ≤ 3 := by
        have := Finset.card_insert_le b ({c} : Finset V)
        simp at this ⊢; omega
  let emb : Fin 3 → S := fun k ↦ match k with
    | 0 => ⟨a, by simp [S]⟩
    | 1 => ⟨b, by simp [S]⟩
    | 2 => ⟨c, by simp [S]⟩
  have hemb : Injective emb := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [emb, Subtype.mk.injEq] at hij <;>
      first | rfl | exact absurd hij hab | exact absurd hij hac |
        exact absurd hij hbc | exact absurd hij.symm hab | exact absurd hij.symm hac |
        exact absurd hij.symm hbc
  have hcomp : ![Gbar.pos a, Gbar.pos b, Gbar.pos c] =
      (fun i : S ↦ Gbar.pos i.1) ∘ emb := by
    ext i j; fin_cases i <;> rfl
  rw [hcomp]
  exact (Gbar.generalPosition.affineIndependent hS).comp_embedding ⟨emb, hemb⟩

/-- Two open segments `openSegment ℝ a b` and `openSegment ℝ c d` intersect whenever `(a, b)`
strictly separates `c, d` and `(c, d)` strictly separates `a, b`. -/
theorem openSegment_inter_of_orientedSide_mul_neg {a b c d : EuclideanSpace ℝ (Fin 2)}
    (hab : orientedSide a b c * orientedSide a b d < 0)
    (hcd : orientedSide c d a * orientedSide c d b < 0) :
    (openSegment ℝ a b ∩ openSegment ℝ c d).Nonempty := by
  have hsc_ne : orientedSide a b c - orientedSide a b d ≠ 0 := by
    intro h0
    have heq : orientedSide a b c = orientedSide a b d := sub_eq_zero.mp h0
    rw [heq] at hab
    linarith [mul_self_nonneg (orientedSide a b d)]
  have hsa_ne : orientedSide c d a - orientedSide c d b ≠ 0 := by
    intro h0
    have heq : orientedSide c d a = orientedSide c d b := sub_eq_zero.mp h0
    rw [heq] at hcd
    linarith [mul_self_nonneg (orientedSide c d b)]
  let t : ℝ := orientedSide a b c / (orientedSide a b c - orientedSide a b d)
  let s : ℝ := orientedSide c d a / (orientedSide c d a - orientedSide c d b)
  have ht0 : 0 < t := by
    dsimp [t]
    rcases mul_neg_iff.mp hab with ⟨hc, hd⟩ | ⟨hc, hd⟩
    · exact div_pos hc (by linarith)
    · exact div_pos_of_neg_of_neg hc (by linarith)
  have ht1 : t < 1 := by
    dsimp [t]
    rcases mul_neg_iff.mp hab with ⟨hc, hd⟩ | ⟨hc, hd⟩
    · rw [div_lt_one (by linarith)]; linarith
    · rw [div_lt_iff_of_neg (by linarith)]; linarith
  have hs0 : 0 < s := by
    dsimp [s]
    rcases mul_neg_iff.mp hcd with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact div_pos ha (by linarith)
    · exact div_pos_of_neg_of_neg ha (by linarith)
  have hs1 : s < 1 := by
    dsimp [s]
    rcases mul_neg_iff.mp hcd with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [div_lt_one (by linarith)]; linarith
    · rw [div_lt_iff_of_neg (by linarith)]; linarith
  have h0 : ((1 - s) • a + s • b) 0 = ((1 - t) • c + t • d) 0 := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t, s]
    field_simp [hsc_ne, hsa_ne]
    simp only [orientedSide_eq_areaForm]
    ring
  have h1 : ((1 - s) • a + s • b) 1 = ((1 - t) • c + t • d) 1 := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t, s]
    field_simp [hsc_ne, hsa_ne]
    simp only [orientedSide_eq_areaForm]
    ring
  have hp : (1 - s) • a + s • b = (1 - t) • c + t • d := by
    ext j
    fin_cases j
    · exact h0
    · exact h1
  refine ⟨(1 - s) • a + s • b, ?_, ?_⟩
  · rw [openSegment_eq_image]
    exact ⟨s, ⟨hs0, hs1⟩, rfl⟩
  · rw [hp, openSegment_eq_image]
    exact ⟨t, ⟨ht0, ht1⟩, rfl⟩

/-- If `openSegment ℝ a b` meets `openSegment ℝ c d` and neither endpoint of `{c, d}` is collinear
with `(a, b)`, then `(a, b)` strictly separates `c, d`. -/
theorem orientedSide_mul_neg_of_openSegment_inter {a b c d : EuclideanSpace ℝ (Fin 2)}
    (hinter : (openSegment ℝ a b ∩ openSegment ℝ c d).Nonempty)
    (hc : orientedSide a b c ≠ 0) :
    orientedSide a b c * orientedSide a b d < 0 := by
  rcases hinter with ⟨q, hq1, hq2⟩
  rw [openSegment_eq_image] at hq1 hq2
  rcases hq1 with ⟨s, _, rfl⟩
  rcases hq2 with ⟨t, ht, htq⟩
  dsimp at htq
  have h0 : orientedSide a b ((1 - t) • c + t • d) = 0 := by
    rw [htq, orientedSide_lineMap, orientedSide_self_left, orientedSide_self_right,
      mul_zero, mul_zero, add_zero]
  rw [orientedSide_lineMap] at h0
  have hd_eq : orientedSide a b d = -((1 - t) / t) * orientedSide a b c := by
    have ht0 : t ≠ 0 := ht.1.ne'
    field_simp [ht0]
    linarith
  rw [hd_eq]
  have hpos : 0 < (1 - t) / t := div_pos (sub_pos.mpr ht.2) ht.1
  nlinarith [sq_pos_of_ne_zero hc]

/-- Two edges `e₁, e₂ : Sym2 V` cross in `Gbar` if they are distinct edges of `Gbar.graph` whose
open straight-line segments intersect in `ℝ²`. -/
def EdgesCross (Gbar : GeometricGraph V) (e₁ e₂ : Sym2 V) : Prop :=
  ∃ u v x y : V,
    e₁ = s(u, v) ∧ e₂ = s(x, y) ∧
      Gbar.graph.Adj u v ∧ Gbar.graph.Adj x y ∧ e₁ ≠ e₂ ∧
        (openSegment ℝ (Gbar.pos u) (Gbar.pos v) ∩
          openSegment ℝ (Gbar.pos x) (Gbar.pos y)).Nonempty

theorem edgesCross_def (Gbar : GeometricGraph V) (e₁ e₂ : Sym2 V) :
    Gbar.EdgesCross e₁ e₂ =
      (∃ u v x y : V,
        e₁ = s(u, v) ∧ e₂ = s(x, y) ∧
          Gbar.graph.Adj u v ∧ Gbar.graph.Adj x y ∧ e₁ ≠ e₂ ∧
            (openSegment ℝ (Gbar.pos u) (Gbar.pos v) ∩
              openSegment ℝ (Gbar.pos x) (Gbar.pos y)).Nonempty) := by rfl

theorem edgesCross_iff {Gbar : GeometricGraph V} {e₁ e₂ : Sym2 V} :
    Gbar.EdgesCross e₁ e₂ ↔
      ∃ u v x y : V,
        e₁ = s(u, v) ∧ e₂ = s(x, y) ∧
          Gbar.graph.Adj u v ∧ Gbar.graph.Adj x y ∧ e₁ ≠ e₂ ∧
            (openSegment ℝ (Gbar.pos u) (Gbar.pos v) ∩
              openSegment ℝ (Gbar.pos x) (Gbar.pos y)).Nonempty := by rfl

theorem edgesCross_mk_iff {Gbar : GeometricGraph V} {u v x y : V} :
    Gbar.EdgesCross s(u, v) s(x, y) ↔
      Gbar.graph.Adj u v ∧ Gbar.graph.Adj x y ∧ s(u, v) ≠ s(x, y) ∧
        (openSegment ℝ (Gbar.pos u) (Gbar.pos v) ∩
          openSegment ℝ (Gbar.pos x) (Gbar.pos y)).Nonempty := by
  refine ⟨?_, fun h ↦ ⟨u, v, x, y, rfl, rfl, h⟩⟩
  rintro ⟨u', v', x', y', hu, hx, hadj1, hadj2, hne, hseg⟩
  have hadj1' : Gbar.graph.Adj u v := by
    rcases Sym2.eq_iff.mp hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hadj1
    · exact hadj1.symm
  have hadj2' : Gbar.graph.Adj x y := by
    rcases Sym2.eq_iff.mp hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hadj2
    · exact hadj2.symm
  have hseg' : (openSegment ℝ (Gbar.pos u) (Gbar.pos v) ∩
      openSegment ℝ (Gbar.pos x) (Gbar.pos y)).Nonempty := by
    rcases Sym2.eq_iff.mp hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases Sym2.eq_iff.mp hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hseg
    · simpa [openSegment_symm] using hseg
    · simpa [openSegment_symm] using hseg
    · simpa [openSegment_symm] using hseg
  exact ⟨hadj1', hadj2', hne, hseg'⟩

theorem edgesCross_symm {Gbar : GeometricGraph V} {e₁ e₂ : Sym2 V}
    (h : Gbar.EdgesCross e₁ e₂) : Gbar.EdgesCross e₂ e₁ := by
  rcases h with ⟨u, v, x, y, rfl, rfl, h1, h2, hne, q, hq1, hq2⟩
  exact ⟨x, y, u, v, rfl, rfl, h2, h1, hne.symm, q, hq2, hq1⟩

theorem edgesCross_comm {Gbar : GeometricGraph V} {e₁ e₂ : Sym2 V} :
    Gbar.EdgesCross e₁ e₂ ↔ Gbar.EdgesCross e₂ e₁ :=
  ⟨edgesCross_symm, edgesCross_symm⟩

theorem edgesCross_irrefl (Gbar : GeometricGraph V) (e : Sym2 V) :
    ¬ Gbar.EdgesCross e e := by
  rintro ⟨_, _, _, _, rfl, _, _, _, hne, _⟩
  exact hne rfl

theorem edgesCross_mem_edgeSet_left {Gbar : GeometricGraph V} {e₁ e₂ : Sym2 V}
    (h : Gbar.EdgesCross e₁ e₂) : e₁ ∈ Gbar.graph.edgeSet := by
  rcases h with ⟨u, v, _, _, rfl, _, h1, _, _, _⟩
  exact h1

theorem edgesCross_mem_edgeSet_right {Gbar : GeometricGraph V} {e₁ e₂ : Sym2 V}
    (h : Gbar.EdgesCross e₁ e₂) : e₂ ∈ Gbar.graph.edgeSet :=
  edgesCross_mem_edgeSet_left (edgesCross_symm h)

/-- Because vertices of a geometric graph are in general position, crossing edges cannot share an
endpoint. -/
theorem edgesCross_disjoint {Gbar : GeometricGraph V} {e₁ e₂ : Sym2 V}
    (h : Gbar.EdgesCross e₁ e₂) : ∀ w : V, ¬ (w ∈ e₁ ∧ w ∈ e₂) := by
  have hpair : ∀ {a b c : V}, a ≠ b → b ≠ c → a ≠ c →
      ¬ (openSegment ℝ (Gbar.pos a) (Gbar.pos b) ∩
          openSegment ℝ (Gbar.pos a) (Gbar.pos c)).Nonempty := by
    intro a b c hab hbc hac ⟨q, hq1, hq2⟩
    rw [openSegment_symm] at hq2
    have hside : orientedSide (Gbar.pos a) (Gbar.pos b) (Gbar.pos c) ≠ 0 :=
      orientedSide_affineIndependent_of_three Gbar hab hbc hac
    have hneg := orientedSide_mul_neg_of_openSegment_inter ⟨q, hq1, hq2⟩ hside
    rw [orientedSide_self_left, mul_zero] at hneg
    exact lt_irrefl (0 : ℝ) hneg
  rcases h with ⟨u, v, x, y, rfl, rfl, huv, hxy, hne, q, hq1, hq2⟩
  intro w ⟨hw1, hw2⟩
  have huv_ne : u ≠ v := Gbar.graph.ne_of_adj huv
  have hxy_ne : x ≠ y := Gbar.graph.ne_of_adj hxy
  rcases Sym2.mem_iff.mp hw1 with rfl | rfl <;> rcases Sym2.mem_iff.mp hw2 with hwx | hwy
  · subst hwx
    exact hpair huv_ne (fun hvy ↦ hne (by subst hvy; rfl)) hxy_ne ⟨q, hq1, hq2⟩
  · subst hwy
    rw [openSegment_symm] at hq2
    exact hpair huv_ne (fun hvx ↦ hne (by subst hvx; rw [Sym2.eq_swap])) hxy_ne.symm
      ⟨q, hq1, hq2⟩
  · subst hwx
    rw [openSegment_symm] at hq1
    exact hpair huv_ne.symm (fun huy ↦ hne (by subst huy; rw [Sym2.eq_swap])) hxy_ne
      ⟨q, hq1, hq2⟩
  · subst hwy
    rw [openSegment_symm] at hq1 hq2
    exact hpair huv_ne.symm (fun hux ↦ hne (by subst hux; rfl)) hxy_ne.symm ⟨q, hq1, hq2⟩

/-- In a geometric graph, two adjacent pairs `u ~ v` and `x ~ y` have crossing edges iff
`orientedSide (pos u) (pos v)` separates `x, y` and `orientedSide (pos x) (pos y)` separates
`u, v`. -/
theorem edgesCross_mk_iff_orientedSide {Gbar : GeometricGraph V} {u v x y : V}
    (huv : Gbar.graph.Adj u v) (hxy : Gbar.graph.Adj x y)
    (hdisj : u ≠ x ∧ u ≠ y ∧ v ≠ x ∧ v ≠ y) :
    Gbar.EdgesCross s(u, v) s(x, y) ↔
      orientedSide (Gbar.pos u) (Gbar.pos v) (Gbar.pos x) *
          orientedSide (Gbar.pos u) (Gbar.pos v) (Gbar.pos y) < 0 ∧
        orientedSide (Gbar.pos x) (Gbar.pos y) (Gbar.pos u) *
          orientedSide (Gbar.pos x) (Gbar.pos y) (Gbar.pos v) < 0 := by
  have hux : u ≠ x := hdisj.1
  have huy : u ≠ y := hdisj.2.1
  have hvx : v ≠ x := hdisj.2.2.1
  have hvy : v ≠ y := hdisj.2.2.2
  have hne : s(u, v) ≠ s(x, y) := by
    intro h
    have hx : x ∈ s(x, y) := Sym2.mem_mk_left x y
    rw [← h, Sym2.mem_iff] at hx
    rcases hx with rfl | rfl
    · exact hux rfl
    · exact hvx rfl
  rw [edgesCross_mk_iff]
  refine ⟨fun ⟨_, _, _, hinter⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · have hsux : orientedSide (Gbar.pos u) (Gbar.pos v) (Gbar.pos x) ≠ 0 :=
      Gbar.orientedSide_affineIndependent_of_three (Gbar.graph.ne_of_adj huv) hvx hux
    have hsxu : orientedSide (Gbar.pos x) (Gbar.pos y) (Gbar.pos u) ≠ 0 :=
      Gbar.orientedSide_affineIndependent_of_three (Gbar.graph.ne_of_adj hxy) huy.symm hux.symm
    refine ⟨orientedSide_mul_neg_of_openSegment_inter hinter hsux, ?_⟩
    rw [Set.inter_comm] at hinter
    exact orientedSide_mul_neg_of_openSegment_inter hinter hsxu
  · exact ⟨huv, hxy, hne, openSegment_inter_of_orientedSide_mul_neg h1 h2⟩

theorem orientedSide_mul_neg_of_edgesCross {Gbar : GeometricGraph V} {u v x y : V}
    (hc : Gbar.EdgesCross s(u, v) s(x, y)) :
    orientedSide (Gbar.pos u) (Gbar.pos v) (Gbar.pos x) *
      orientedSide (Gbar.pos u) (Gbar.pos v) (Gbar.pos y) < 0 := by
  have hdisj := edgesCross_disjoint hc
  have hd : u ≠ x ∧ u ≠ y ∧ v ≠ x ∧ v ≠ y :=
    ⟨fun h ↦ hdisj u ⟨Sym2.mem_mk_left _ _, h ▸ Sym2.mem_mk_left _ _⟩,
     fun h ↦ hdisj u ⟨Sym2.mem_mk_left _ _, h ▸ Sym2.mem_mk_right _ _⟩,
     fun h ↦ hdisj v ⟨Sym2.mem_mk_right _ _, h ▸ Sym2.mem_mk_left _ _⟩,
     fun h ↦ hdisj v ⟨Sym2.mem_mk_right _ _, h ▸ Sym2.mem_mk_right _ _⟩⟩
  have h12 := edgesCross_mk_iff.mp hc
  exact ((edgesCross_mk_iff_orientedSide h12.1 h12.2.1 hd).mp hc).1

/-- A geometric graph has a crossing if some pair of edges crosses. -/
def HasCrossing (Gbar : GeometricGraph V) : Prop :=
  ∃ e₁ e₂ : Sym2 V, Gbar.EdgesCross e₁ e₂

theorem hasCrossing_def (Gbar : GeometricGraph V) :
    Gbar.HasCrossing = ∃ e₁ e₂ : Sym2 V, Gbar.EdgesCross e₁ e₂ := by rfl

/-- An unordered pair of edges `c : Sym2 (Sym2 V)` is a crossing in `Gbar` if its two constituent
edges cross in `Gbar`. -/
def IsCrossing (Gbar : GeometricGraph V) (c : Sym2 (Sym2 V)) : Prop :=
  ∃ e₁ e₂ : Sym2 V, c = s(e₁, e₂) ∧ Gbar.EdgesCross e₁ e₂

theorem isCrossing_def (Gbar : GeometricGraph V) (c : Sym2 (Sym2 V)) :
    Gbar.IsCrossing c = ∃ e₁ e₂ : Sym2 V, c = s(e₁, e₂) ∧ Gbar.EdgesCross e₁ e₂ := by rfl

@[simp]
theorem isCrossing_mk_iff {Gbar : GeometricGraph V} {e₁ e₂ : Sym2 V} :
    Gbar.IsCrossing s(e₁, e₂) ↔ Gbar.EdgesCross e₁ e₂ := by
  refine ⟨?_, fun h ↦ ⟨e₁, e₂, rfl, h⟩⟩
  rintro ⟨e₁', e₂', heq, h⟩
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h
  · exact edgesCross_symm h

/-- The set of four vertices participating in a pair of edges `c : Sym2 (Sym2 V)`. -/
def crossingVertices (c : Sym2 (Sym2 V)) : Set V :=
  {v : V | ∃ e ∈ c, v ∈ e}

theorem crossingVertices_def (c : Sym2 (Sym2 V)) :
    crossingVertices c = {v : V | ∃ e ∈ c, v ∈ e} := by rfl

@[simp]
theorem mem_crossingVertices_iff {c : Sym2 (Sym2 V)} {v : V} :
    v ∈ crossingVertices c ↔ ∃ e ∈ c, v ∈ e := by rfl

theorem mem_crossingVertices_mk_iff {e₁ e₂ : Sym2 V} {v : V} :
    v ∈ crossingVertices s(e₁, e₂) ↔ v ∈ e₁ ∨ v ∈ e₂ := by
  simp [crossingVertices]

theorem crossingVertices_nonempty_of_isCrossing {Gbar : GeometricGraph V}
    {c : Sym2 (Sym2 V)} (hc : Gbar.IsCrossing c) : (crossingVertices c).Nonempty := by
  rcases hc with ⟨e₁, e₂, rfl, u, _, _, _, rfl, _, _, _, _⟩
  exact ⟨u, by simp⟩

/-- An edge is a crossing edge if it crosses some other edge in `Gbar`. -/
def IsCrossingEdge (Gbar : GeometricGraph V) (e : Sym2 V) : Prop :=
  ∃ e' : Sym2 V, Gbar.EdgesCross e e'

theorem isCrossingEdge_def (Gbar : GeometricGraph V) (e : Sym2 V) :
    Gbar.IsCrossingEdge e = ∃ e' : Sym2 V, Gbar.EdgesCross e e' := by rfl

/-- A vertex is a crossing vertex if it is incident to a crossing edge. -/
def IsCrossingVertex (Gbar : GeometricGraph V) (v : V) : Prop :=
  ∃ e : Sym2 V, v ∈ e ∧ Gbar.IsCrossingEdge e

theorem isCrossingVertex_def (Gbar : GeometricGraph V) (v : V) :
    Gbar.IsCrossingVertex v = ∃ e : Sym2 V, v ∈ e ∧ Gbar.IsCrossingEdge e := by rfl

theorem isCrossingVertex_iff_exists_isCrossing {Gbar : GeometricGraph V} {v : V} :
    Gbar.IsCrossingVertex v ↔ ∃ c : Sym2 (Sym2 V), Gbar.IsCrossing c ∧ v ∈ crossingVertices c := by
  constructor
  · rintro ⟨e, hve, e', hcross⟩
    exact ⟨s(e, e'), isCrossing_mk_iff.mpr hcross, by simp [hve]⟩
  · rintro ⟨c, ⟨e₁, e₂, rfl, hcross⟩, hv⟩
    rcases mem_crossingVertices_mk_iff.mp hv with h1 | h2
    · exact ⟨e₁, h1, e₂, hcross⟩
    · exact ⟨e₂, h2, e₁, edgesCross_symm hcross⟩

/-! ### Distance between crossings and independent crossings -/

/-- Minimum graph distance (`SimpleGraph.edist`) between vertices of two crossings `c₁` and
`c₂`. -/
noncomputable def crossingEdist (G : SimpleGraph V) (c₁ c₂ : Sym2 (Sym2 V)) : ℕ∞ :=
  ⨅ u ∈ crossingVertices c₁, ⨅ v ∈ crossingVertices c₂, G.edist u v

theorem crossingEdist_def (G : SimpleGraph V) (c₁ c₂ : Sym2 (Sym2 V)) :
    crossingEdist G c₁ c₂ =
      ⨅ u ∈ crossingVertices c₁, ⨅ v ∈ crossingVertices c₂, G.edist u v := by rfl

theorem crossingEdist_le {G : SimpleGraph V} {c₁ c₂ : Sym2 (Sym2 V)} {u v : V}
    (hu : u ∈ crossingVertices c₁) (hv : v ∈ crossingVertices c₂) :
    crossingEdist G c₁ c₂ ≤ G.edist u v :=
  iInf₂_le_of_le u hu (iInf₂_le v hv)

theorem le_crossingEdist_iff {G : SimpleGraph V} {c₁ c₂ : Sym2 (Sym2 V)} {d : ℕ∞} :
    d ≤ crossingEdist G c₁ c₂ ↔
      ∀ u ∈ crossingVertices c₁, ∀ v ∈ crossingVertices c₂, d ≤ G.edist u v := by
  simp [crossingEdist]

theorem one_le_crossingEdist_iff {G : SimpleGraph V} {c₁ c₂ : Sym2 (Sym2 V)} :
    1 ≤ crossingEdist G c₁ c₂ ↔ Disjoint (crossingVertices c₁) (crossingVertices c₂) := by
  rw [le_crossingEdist_iff, Set.disjoint_left]
  refine ⟨fun h u hu1 hu2 ↦ ?_, fun h u hu1 v hu2 ↦ ?_⟩
  · have := h u hu1 u hu2
    simp at this
  · have hne : u ≠ v := fun heq ↦ h hu1 (heq ▸ hu2)
    exact Order.one_le_iff_pos.mpr (G.edist_pos_of_ne hne)

theorem two_le_crossingEdist_iff {G : SimpleGraph V} {c₁ c₂ : Sym2 (Sym2 V)} :
    2 ≤ crossingEdist G c₁ c₂ ↔
      ∀ u ∈ crossingVertices c₁, ∀ v ∈ crossingVertices c₂, u ≠ v ∧ ¬ G.Adj u v := by
  rw [le_crossingEdist_iff]
  refine ⟨fun h u hu v hv ↦ ?_, fun h u hu v hv ↦ ?_⟩
  · have h2 := h u hu v hv
    have hnot : ¬ G.edist u v ≤ 1 := by
      intro hle
      have h12 : (2 : ℕ∞) ≤ 1 := h2.trans hle
      exact absurd h12 (by decide)
    rw [G.edist_le_one_iff_adj_or_eq, not_or] at hnot
    exact ⟨hnot.2, hnot.1⟩
  · obtain ⟨hne, hnadj⟩ := h u hu v hv
    by_contra hlt
    push Not at hlt
    have hle : G.edist u v ≤ 1 := by
      cases he : G.edist u v with
      | top => rw [he] at hlt; exact absurd hlt (by decide)
      | coe n =>
        rw [he] at hlt
        have hn : n < 2 := by exact_mod_cast hlt
        have hn1 : n ≤ 1 := by omega
        exact_mod_cast hn1
    rcases G.edist_le_one_iff_adj_or_eq.mp hle with hadj | rfl
    · exact hnadj hadj
    · exact hne rfl

/-- All pairs of distinct crossings in `Gbar` are at graph distance at least `d`. -/
def AllCrossingsDistAtLeast (Gbar : GeometricGraph V) (d : ℕ∞) : Prop :=
  ∀ c₁ c₂ : Sym2 (Sym2 V), Gbar.IsCrossing c₁ → Gbar.IsCrossing c₂ → c₁ ≠ c₂ →
    d ≤ crossingEdist Gbar.graph c₁ c₂

theorem allCrossingsDistAtLeast_def (Gbar : GeometricGraph V) (d : ℕ∞) :
    Gbar.AllCrossingsDistAtLeast d =
      (∀ c₁ c₂ : Sym2 (Sym2 V), Gbar.IsCrossing c₁ → Gbar.IsCrossing c₂ → c₁ ≠ c₂ →
        d ≤ crossingEdist Gbar.graph c₁ c₂) := by rfl

/-- All pairs of distinct crossings in `Gbar` are independent (vertex-disjoint, i.e. at distance
at least 1). -/
def HasIndependentCrossings (Gbar : GeometricGraph V) : Prop :=
  Gbar.AllCrossingsDistAtLeast 1

theorem hasIndependentCrossings_def (Gbar : GeometricGraph V) :
    Gbar.HasIndependentCrossings = Gbar.AllCrossingsDistAtLeast 1 := by rfl

theorem hasIndependentCrossings_iff_disjoint {Gbar : GeometricGraph V} :
    Gbar.HasIndependentCrossings ↔
      ∀ c₁ c₂ : Sym2 (Sym2 V), Gbar.IsCrossing c₁ → Gbar.IsCrossing c₂ → c₁ ≠ c₂ →
        Disjoint (crossingVertices c₁) (crossingVertices c₂) := by
  simp only [HasIndependentCrossings, AllCrossingsDistAtLeast, one_le_crossingEdist_iff]

theorem AllCrossingsDistAtLeast.mono {Gbar : GeometricGraph V} {d₁ d₂ : ℕ∞}
    (hd : d₁ ≤ d₂) (h : Gbar.AllCrossingsDistAtLeast d₂) : Gbar.AllCrossingsDistAtLeast d₁ :=
  fun c₁ c₂ hc1 hc2 hne ↦ hd.trans (h c₁ c₂ hc1 hc2 hne)

theorem AllCrossingsDistAtLeast.hasIndependentCrossings {Gbar : GeometricGraph V}
    {d : ℕ∞} (hd : 1 ≤ d) (h : Gbar.AllCrossingsDistAtLeast d) :
    Gbar.HasIndependentCrossings :=
  h.mono hd

/-- When crossings are independent, every crossing vertex lies in a unique crossing. -/
theorem HasIndependentCrossings.unique_crossing_of_vertex {Gbar : GeometricGraph V}
    (hind : Gbar.HasIndependentCrossings) {v : V} (hv : Gbar.IsCrossingVertex v) :
    ∃! c : Sym2 (Sym2 V), Gbar.IsCrossing c ∧ v ∈ crossingVertices c := by
  rcases isCrossingVertex_iff_exists_isCrossing.mp hv with ⟨c, hc, hvc⟩
  refine ⟨c, ⟨hc, hvc⟩, fun c' ⟨hc', hvc'⟩ ↦ ?_⟩
  by_contra hne
  have hdisj := hasIndependentCrossings_iff_disjoint.mp hind c' c hc' hc hne
  exact Set.disjoint_left.mp hdisj hvc' hvc

/-- When crossings are independent, every crossing edge belongs to a unique crossing. -/
theorem HasIndependentCrossings.unique_crossing_edge {Gbar : GeometricGraph V}
    (hind : Gbar.HasIndependentCrossings) {e e₁ e₂ : Sym2 V}
    (h1 : Gbar.EdgesCross e e₁) (h2 : Gbar.EdgesCross e e₂) : e₁ = e₂ := by
  by_contra hne
  have hc_ne : s(e, e₁) ≠ s(e, e₂) := by
    intro heq
    rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h₁, h₂⟩
    · exact hne h
    · exact hne (h₂.trans h₁)
  have hdisj := hasIndependentCrossings_iff_disjoint.mp hind s(e, e₁) s(e, e₂)
    (isCrossing_mk_iff.mpr h1) (isCrossing_mk_iff.mpr h2) hc_ne
  induction e using Sym2.ind with
  | _ a b =>
    have ha : a ∈ s(a, b) := Sym2.mem_mk_left a b
    have hL : a ∈ crossingVertices s(s(a, b), e₁) := mem_crossingVertices_mk_iff.mpr (Or.inl ha)
    have hR : a ∈ crossingVertices s(s(a, b), e₂) := mem_crossingVertices_mk_iff.mpr (Or.inl ha)
    exact Set.disjoint_left.mp hdisj hL hR

/-! ### Geometric homomorphisms, isomorphisms, and coloring numbers -/

/-- A geometric homomorphism between two geometric graphs is a graph homomorphism that preserves
edge crossings. -/
structure GeoHom (Gbar : GeometricGraph V) (Hbar : GeometricGraph W) where
  /-- The underlying vertex map. -/
  toFun : V → W
  /-- Preservation of graph adjacency. -/
  map_rel' : ∀ {u v : V}, Gbar.graph.Adj u v → Hbar.graph.Adj (toFun u) (toFun v)
  /-- Crossings of edges in `Gbar` are sent to crossings in `Hbar`. -/
  map_cross' : ∀ {e₁ e₂ : Sym2 V}, Gbar.EdgesCross e₁ e₂ →
    Hbar.EdgesCross (e₁.map toFun) (e₂.map toFun)

/-- Coercion of a geometric homomorphism to its underlying vertex map. -/
instance instFunLikeGeoHom {Gbar : GeometricGraph V} {Hbar : GeometricGraph W} :
    FunLike (GeoHom Gbar Hbar) V W where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Underlying abstract graph homomorphism of a `GeoHom`. -/
def GeoHom.toHom {Gbar : GeometricGraph V} {Hbar : GeometricGraph W}
    (f : GeoHom Gbar Hbar) : Gbar.graph →g Hbar.graph where
  toFun := f.toFun
  map_rel' := f.map_rel'

@[simp]
theorem GeoHom.toHom_apply {Gbar : GeometricGraph V} {Hbar : GeometricGraph W}
    (f : GeoHom Gbar Hbar) (v : V) : f.toHom v = f v := by rfl

theorem GeoHom.map_adj {Gbar : GeometricGraph V} {Hbar : GeometricGraph W}
    (f : GeoHom Gbar Hbar) {u v : V} (h : Gbar.graph.Adj u v) :
    Hbar.graph.Adj (f u) (f v) := f.map_rel' h

theorem GeoHom.map_cross {Gbar : GeometricGraph V} {Hbar : GeometricGraph W}
    (f : GeoHom Gbar Hbar) {e₁ e₂ : Sym2 V} (hc : Gbar.EdgesCross e₁ e₂) :
    Hbar.EdgesCross (e₁.map f) (e₂.map f) := f.map_cross' hc

@[ext]
theorem geoHom_ext {Gbar : GeometricGraph V} {Hbar : GeometricGraph W}
    {f g : GeoHom Gbar Hbar} (h : ∀ v, f v = g v) : f = g :=
  DFunLike.ext f g h

/-- Identity geometric homomorphism. -/
def GeoHom.id (Gbar : GeometricGraph V) : GeoHom Gbar Gbar where
  toFun := _root_.id
  map_rel' h := h
  map_cross' := by
    intro e₁ e₂ hc
    simpa using hc

/-- Composition of geometric homomorphisms. -/
def GeoHom.comp {Gbar : GeometricGraph V} {Hbar : GeometricGraph W} {Kbar : GeometricGraph X}
    (g : GeoHom Hbar Kbar) (f : GeoHom Gbar Hbar) : GeoHom Gbar Kbar where
  toFun v := g (f v)
  map_rel' h := g.map_adj (f.map_adj h)
  map_cross' := by
    intro e₁ e₂ hc
    simpa [Sym2.map_map] using g.map_cross (f.map_cross hc)

@[simp]
theorem GeoHom.comp_apply {Gbar : GeometricGraph V} {Hbar : GeometricGraph W}
    {Kbar : GeometricGraph X} (g : GeoHom Hbar Kbar) (f : GeoHom Gbar Hbar) (v : V) :
    (g.comp f) v = g (f v) := by rfl

/-- A geometric isomorphism between two geometric graphs is an abstract graph isomorphism that
preserves crossings in both directions. -/
structure GeometricIso (Gbar : GeometricGraph V) (Hbar : GeometricGraph W) extends
    Gbar.graph ≃g Hbar.graph where
  /-- Crossings are preserved forwards and backwards. -/
  map_cross_iff : ∀ {e₁ e₂ : Sym2 V},
    Hbar.EdgesCross (e₁.map toFun) (e₂.map toFun) ↔ Gbar.EdgesCross e₁ e₂

/-- A geometric graph is `n`-geocolorable if it admits a geometric homomorphism to some geometric
realization of the complete graph `K_n`. -/
def GeoColorable (Gbar : GeometricGraph V) (n : ℕ) : Prop :=
  ∃ Kbar : GeometricGraph (Fin n), Kbar.graph = ⊤ ∧ Nonempty (GeoHom Gbar Kbar)

theorem geoColorable_def (Gbar : GeometricGraph V) (n : ℕ) :
    Gbar.GeoColorable n =
      (∃ Kbar : GeometricGraph (Fin n), Kbar.graph = ⊤ ∧ Nonempty (GeoHom Gbar Kbar)) := by rfl

theorem GeoColorable.colorable {Gbar : GeometricGraph V} {n : ℕ}
    (h : Gbar.GeoColorable n) : Gbar.graph.Colorable n := by
  rcases h with ⟨Kbar, _, ⟨f⟩⟩
  refine ⟨SimpleGraph.Coloring.mk f fun {u v} hadj ↦ ?_⟩
  exact Kbar.graph.ne_of_adj (f.map_adj hadj)

theorem GeoColorable.of_geoHom {Gbar : GeometricGraph V} {Hbar : GeometricGraph W}
    {n : ℕ} (f : GeoHom Gbar Hbar) (hH : Hbar.GeoColorable n) : Gbar.GeoColorable n := by
  rcases hH with ⟨Kbar, hK, ⟨g⟩⟩
  exact ⟨Kbar, hK, ⟨g.comp f⟩⟩

/-- The geochromatic number $X(\overline{G})$ of a geometric graph $\overline{G}$, defined in `ℕ∞`
as the minimum $n$ for which $\overline{G}$ has a geometric homomorphism to some geometric
$n$-clique $\overline{K}_n$. For every nonempty geometric graph this equals the smallest positive
integer $n$ with a geometric homomorphism $\overline{G} \to \overline{K}_n$. -/
noncomputable def geochromaticNumber (Gbar : GeometricGraph V) : ℕ∞ :=
  ⨅ n ∈ Set.ofPred Gbar.GeoColorable, (n : ℕ∞)

theorem geochromaticNumber_def (Gbar : GeometricGraph V) :
    Gbar.geochromaticNumber = ⨅ n ∈ Set.ofPred Gbar.GeoColorable, (n : ℕ∞) := by rfl

theorem le_geochromaticNumber_iff {Gbar : GeometricGraph V} {n : ℕ∞} :
    n ≤ Gbar.geochromaticNumber ↔ ∀ m : ℕ, Gbar.GeoColorable m → n ≤ m := by
  simp [geochromaticNumber]

theorem GeoColorable.geochromaticNumber_le {Gbar : GeometricGraph V} {n : ℕ}
    (h : Gbar.GeoColorable n) : Gbar.geochromaticNumber ≤ n :=
  iInf₂_le n h

theorem geochromaticNumber_le_of_geoHom {Gbar : GeometricGraph V} {Hbar : GeometricGraph W}
    (f : GeoHom Gbar Hbar) : Gbar.geochromaticNumber ≤ Hbar.geochromaticNumber :=
  le_geochromaticNumber_iff.mpr fun _ hm ↦ (hm.of_geoHom f).geochromaticNumber_le

theorem chromaticNumber_le_geochromaticNumber (Gbar : GeometricGraph V) :
    Gbar.graph.chromaticNumber ≤ Gbar.geochromaticNumber := by
  rw [le_geochromaticNumber_iff]
  intro m hm
  exact hm.colorable.chromaticNumber_le

theorem geochromaticNumber_eq_zero_iff (Gbar : GeometricGraph V) :
    Gbar.geochromaticNumber = 0 ↔ IsEmpty V := by
  constructor
  · intro h
    have h0 : Gbar.graph.chromaticNumber = 0 := by
      have := Gbar.chromaticNumber_le_geochromaticNumber
      rw [h] at this
      exact le_bot_iff.mp this
    exact Gbar.graph.chromaticNumber_eq_zero_iff.mp h0
  · intro h
    have hcol : Gbar.GeoColorable 0 := by
      let K0 : GeometricGraph (Fin 0) :=
        { graph := ⊤
          pos := fun x ↦ Fin.elim0 x
          generalPosition := fun _ _ ↦ affineIndependent_of_subsingleton _ _ }
      refine ⟨K0, rfl, ⟨{ toFun := fun v ↦ False.elim (h.false v)
                          map_rel' := fun {u} _ ↦ False.elim (h.false u)
                          map_cross' := fun {e₁} _ hc ↦ by
                            rcases hc with ⟨u, _⟩
                            exact False.elim (h.false u) }⟩⟩
    exact le_bot_iff.mp hcol.geochromaticNumber_le

theorem GeoColorable.one_le_of_nonempty {Gbar : GeometricGraph V} [Nonempty V] {n : ℕ}
    (h : Gbar.GeoColorable n) : 1 ≤ n := by
  by_contra hn
  have hn0 : n = 0 := by omega
  subst hn0
  rcases h with ⟨_, _, ⟨f⟩⟩
  exact Fin.elim0 (f (Classical.arbitrary V))

/-- A pseudo-geochromatic coloring of `Gbar` assigns distinct colors to adjacent vertices and to all
pairs of vertices belonging to a crossing pair of edges. -/
def IsPseudoGeoColoring {α : Type*} (Gbar : GeometricGraph V) (c : V → α) : Prop :=
  (∀ ⦃u v : V⦄, Gbar.graph.Adj u v → c u ≠ c v) ∧
    (∀ ⦃e₁ e₂ : Sym2 V⦄, Gbar.EdgesCross e₁ e₂ → ∀ ⦃u v : V⦄, u ∈ e₁ → v ∈ e₂ → c u ≠ c v)

theorem isPseudoGeoColoring_def {α : Type*} (Gbar : GeometricGraph V) (c : V → α) :
    Gbar.IsPseudoGeoColoring c =
      ((∀ ⦃u v : V⦄, Gbar.graph.Adj u v → c u ≠ c v) ∧
        (∀ ⦃e₁ e₂ : Sym2 V⦄, Gbar.EdgesCross e₁ e₂ →
          ∀ ⦃u v : V⦄, u ∈ e₁ → v ∈ e₂ → c u ≠ c v)) := by rfl

/-- A geometric graph is `n`-pseudo-geocolorable if it admits an `n`-valued pseudo-geochromatic
coloring. -/
def PseudoGeoColorable (Gbar : GeometricGraph V) (n : ℕ) : Prop :=
  ∃ c : V → Fin n, Gbar.IsPseudoGeoColoring c

theorem pseudoGeoColorable_def (Gbar : GeometricGraph V) (n : ℕ) :
    Gbar.PseudoGeoColorable n = (∃ c : V → Fin n, Gbar.IsPseudoGeoColoring c) := by rfl

/-- The pseudo-geochromatic number $X'(\overline{G})$ of a geometric graph $\overline{G}$. -/
noncomputable def pseudoGeochromaticNumber (Gbar : GeometricGraph V) : ℕ∞ :=
  ⨅ n ∈ Set.ofPred Gbar.PseudoGeoColorable, (n : ℕ∞)

theorem pseudoGeochromaticNumber_def (Gbar : GeometricGraph V) :
    Gbar.pseudoGeochromaticNumber = ⨅ n ∈ Set.ofPred Gbar.PseudoGeoColorable, (n : ℕ∞) := by rfl

theorem le_pseudoGeochromaticNumber_iff {Gbar : GeometricGraph V} {n : ℕ∞} :
    n ≤ Gbar.pseudoGeochromaticNumber ↔ ∀ m : ℕ, Gbar.PseudoGeoColorable m → n ≤ m := by
  simp [pseudoGeochromaticNumber]

theorem PseudoGeoColorable.pseudoGeochromaticNumber_le {Gbar : GeometricGraph V} {n : ℕ}
    (h : Gbar.PseudoGeoColorable n) : Gbar.pseudoGeochromaticNumber ≤ n :=
  iInf₂_le n h

theorem GeoHom.isPseudoGeoColoring {Gbar : GeometricGraph V} {Hbar : GeometricGraph W}
    (f : GeoHom Gbar Hbar) : Gbar.IsPseudoGeoColoring f := by
  refine ⟨fun u v hadj ↦ Hbar.graph.ne_of_adj (f.map_adj hadj),
    fun e₁ e₂ hc u v hu hv heq ↦ ?_⟩
  have hc' := f.map_cross hc
  exact Hbar.edgesCross_disjoint hc' (f u)
    ⟨Sym2.mem_map.mpr ⟨u, hu, rfl⟩, Sym2.mem_map.mpr ⟨v, hv, heq.symm⟩⟩

theorem GeoColorable.pseudoGeoColorable {Gbar : GeometricGraph V} {n : ℕ}
    (h : Gbar.GeoColorable n) : Gbar.PseudoGeoColorable n := by
  rcases h with ⟨_, _, ⟨f⟩⟩
  exact ⟨f, f.isPseudoGeoColoring⟩

theorem pseudoGeochromaticNumber_le_geochromaticNumber (Gbar : GeometricGraph V) :
    Gbar.pseudoGeochromaticNumber ≤ Gbar.geochromaticNumber :=
  le_geochromaticNumber_iff.mpr fun _ hm ↦ hm.pseudoGeoColorable.pseudoGeochromaticNumber_le

end GeometricGraph

end Papers.arxiv_2403_16088
