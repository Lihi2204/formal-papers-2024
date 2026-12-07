module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iñaki Garay, Etera R. Livine, "Geometric
   Formula for 2d Ising Zeros: Examples & Numerics", arXiv:2409.11109v4,
   https://arxiv.org/abs/2409.11109v4, DOI: https://doi.org/10.1016/j.geomphys.2024.105406.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Graph.Simple
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Papers.arxiv_2409_11109.CirclePattern
public import Papers.arxiv_2409_11109.LoopPolynomial

import Mathlib.Geometry.Euclidean.Triangle

/-!
# Prismatic Torus Graph, 24-Edge Loop Polynomial, and 3D Circle-Pattern Couplings

Formalizes the toroidal graph carrier $C_3 \square C_4$, its 24-edge factored 5-parameter loop
polynomial, and the 3D prismatic torus circle-pattern geometry and
couplings in Section IV (*Topology matters: the Donut pitfall*,
`IsingCheck-arxiv-vf.tex` lines 2088–2243) of `arXiv:2409.11109v4`, under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations & source correspondence (`IsingCheck-arxiv-vf.tex`, Section IV)

* Lines 2122–2126: `prismaticTorusSimpleGraph`, `prismaticTorusGraph`,
  `prismaticTorusGraph_isRegularOfDegree`, `card_vertexSet_prismaticTorusGraph`,
  `card_edgeSet_prismaticTorusGraph`, `prismaticTorusEdgeWeight`.
* Lines 2128–2211: `prismaticTorusLoopPoly`,
  `loopPolynomial_prismaticTorusGraph`, `prismaticTorusLoopPoly_radial_only`.
* Lines 2212–2243: `torusInnerVertex`, `torusOuterVertex`,
  `torusTrapezoidCircle`, `torusRectCircle`, `signedDihedralAngle_torusRadial`,
  `signedDihedralAngle_torusInnerVert`, `signedDihedralAngle_torusOuterVert`,
  `signedDihedralAngle_torusInnerHoriz`, `signedDihedralAngle_torusOuterHoriz`,
  `torusCouplingY_eq`, `torusCouplingYvi_eq`, `torusCouplingYve_eq`, `torusCouplingYhi_eq`,
  `torusCouplingYhe_eq`, `prismaticTorusGeomWeight`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_11109

open Finset Function Set Graph
open scoped EuclideanGeometry InnerProductSpace

/-! ### 1. Toroidal Graph Carrier `C₃ □ C₄`, Regularity, and 5-Class Edge Weights -/

/-- Canonical toroidal simple graph `C₃ □ C₄` on `Fin 3 × Fin 4`. -/
abbrev prismaticTorusSimpleGraph : SimpleGraph (Fin 3 × Fin 4) :=
  (SimpleGraph.cycleGraph 3).boxProd (SimpleGraph.cycleGraph 4)

/-- Canonical multigraph lift `Graph.ofSimpleGraph (C₃ □ C₄)` of the prismatic torus graph. -/
def prismaticTorusGraph : Graph (Fin 3 × Fin 4) (Sym2 (Fin 3 × Fin 4)) :=
  Graph.ofSimpleGraph prismaticTorusSimpleGraph

/-- Definitional unfolding of `prismaticTorusGraph`. -/
theorem prismaticTorusGraph_def :
    prismaticTorusGraph = Graph.ofSimpleGraph prismaticTorusSimpleGraph := by rfl

/-- Finite vertex-set instance on `V(prismaticTorusGraph)`. -/
instance instFintypeVertexSetPrismaticTorusGraph : Fintype V(prismaticTorusGraph) :=
  inferInstanceAs (Fintype (Set.univ : Set (Fin 3 × Fin 4)))

/-- Finite edge-set instance on `E(prismaticTorusGraph)`. -/
noncomputable instance instFintypeEdgeSetPrismaticTorusGraph : Fintype E(prismaticTorusGraph) :=
  Fintype.ofFinite E(prismaticTorusGraph)

private def torusEdgeRaw : Bool × Fin 3 × Fin 4 → Sym2 (Fin 3 × Fin 4)
  | (false, i, j) => s((i, j), (i + 1, j))
  | (true, i, j) => s((i, j), (i, j + 1))

private lemma torusAdj_iff (u v : Fin 3 × Fin 4) : prismaticTorusSimpleGraph.Adj u v ↔
    ((u.1 - v.1 = 1 ∨ v.1 - u.1 = 1) ∧ u.2 = v.2) ∨
      ((u.2 - v.2 = 1 ∨ v.2 - u.2 = 1) ∧ u.1 = v.1) := by
  rw [SimpleGraph.boxProd_adj, SimpleGraph.cycleGraph_adj, SimpleGraph.cycleGraph_adj]

private lemma torusEdge_mem (b : Bool) (i : Fin 3) (j : Fin 4) :
    torusEdgeRaw (b, i, j) ∈ E(prismaticTorusGraph) := by
  cases b
  · change prismaticTorusSimpleGraph.Adj (i, j) (i + 1, j)
    rw [torusAdj_iff]
    exact Or.inl ⟨Or.inr (add_sub_cancel_left i 1), rfl⟩
  · change prismaticTorusSimpleGraph.Adj (i, j) (i, j + 1)
    rw [torusAdj_iff]
    exact Or.inr ⟨Or.inr (add_sub_cancel_left j 1), rfl⟩

private noncomputable def prismaticTorusEdgeEquiv :
    (Bool × Fin 3 × Fin 4) ≃ E(prismaticTorusGraph) :=
  Equiv.ofBijective (fun x ↦ ⟨torusEdgeRaw x, torusEdge_mem x.1 x.2.1 x.2.2⟩)
    ⟨fun _ _ h ↦ (by decide : Function.Injective torusEdgeRaw) (congrArg Subtype.val h),
      fun ⟨z, hz⟩ ↦ Sym2.ind (fun u v huv ↦ by
        have h' := (torusAdj_iff u v).mp huv
        have hx : ∃ x : Bool × Fin 3 × Fin 4, torusEdgeRaw x = s(u, v) := by
          clear huv hz
          revert u v h'
          decide
        exact let ⟨x, hx⟩ := hx; ⟨x, Subtype.ext hx⟩) z hz⟩

/-- Every vertex of `prismaticTorusGraph` has degree `4`. -/
theorem prismaticTorusGraph_isRegularOfDegree : prismaticTorusGraph.IsRegularOfDegree 4 := by
  let _ : ∀ v, Fintype (prismaticTorusSimpleGraph.neighborSet v) := fun _ ↦ Fintype.ofFinite _
  rw [prismaticTorusGraph_def, Graph.isRegularOfDegree_ofSimpleGraph_iff]
  intro v
  rw [SimpleGraph.degree_boxProd, SimpleGraph.cycleGraph_degree_three_le,
    SimpleGraph.cycleGraph_degree_three_le]

/-- `prismaticTorusGraph` has `12` vertices (`3` sectors of `4` faces). -/
theorem card_vertexSet_prismaticTorusGraph :
    Fintype.card V(prismaticTorusGraph) = 12 :=
  (Fintype.card_congr (Equiv.Set.univ (Fin 3 × Fin 4))).trans (by decide)

/-- `prismaticTorusGraph` has `24` edges (`12` longitudinal + `12` meridian). -/
theorem card_edgeSet_prismaticTorusGraph :
    Fintype.card E(prismaticTorusGraph) = 24 :=
  (Fintype.card_congr prismaticTorusEdgeEquiv.symm).trans (by decide)

/-- Symmetric 5-class edge-weight assignment on `prismaticTorusGraph`. -/
def prismaticTorusEdgeWeight (Y Yhi Yhe Yvi Yve : ℂ) (e : E(prismaticTorusGraph)) : ℂ :=
  Sym2.lift ⟨fun u v : Fin 3 × Fin 4 ↦ if u.2 = v.2 then (match u.2 with
      | 0 | 2 => Y | 1 => Yvi | 3 => Yve) else if u.2 = 1 ∨ v.2 = 1 then Yhi else Yhe,
    fun u v ↦ by
      by_cases h : u.2 = v.2
      · simp [h]
      · simp [h, Ne.symm h, or_comm]⟩ e.1

/-- Definitional unfolding of `prismaticTorusEdgeWeight`. -/
theorem prismaticTorusEdgeWeight_def (Y Yhi Yhe Yvi Yve : ℂ) (e : E(prismaticTorusGraph)) :
    prismaticTorusEdgeWeight Y Yhi Yhe Yvi Yve e = Sym2.lift ⟨fun u v : Fin 3 × Fin 4 ↦
      if u.2 = v.2 then (match u.2 with | 0 | 2 => Y | 1 => Yvi | 3 => Yve)
      else if u.2 = 1 ∨ v.2 = 1 then Yhi else Yhe,
      fun u v ↦ by
        by_cases h : u.2 = v.2
        · simp [h]
        · simp [h, Ne.symm h, or_comm]⟩ e.1 := by rfl

/-- Evaluation of `prismaticTorusEdgeWeight` on `s(u, v) ∈ E(prismaticTorusGraph)`. -/
@[simp, grind =] theorem prismaticTorusEdgeWeight_mk (Y Yhi Yhe Yvi Yve : ℂ)
    (u v : Fin 3 × Fin 4) (h : s(u, v) ∈ E(prismaticTorusGraph)) :
    prismaticTorusEdgeWeight Y Yhi Yhe Yvi Yve ⟨s(u, v), h⟩ = if u.2 = v.2 then
      (match u.2 with | 0 | 2 => Y | 1 => Yvi | 3 => Yve)
      else if u.2 = 1 ∨ v.2 = 1 then Yhi else Yhe := by rfl

/-! ### 2. Factored Torus Loop Polynomial Identity -/

/-- Auxiliary quadratic `(x - 1) * x + 1` entering `prismaticTorusLoopPoly`. -/
def tpC {α : Type*} [CommRing α] (x : α) : α := (x - 1) * x + 1

/-- Auxiliary cyclotomic quadratic `x ^ 2 + x + 1` entering `prismaticTorusLoopPoly`. -/
def tpP {α : Type*} [CommRing α] (x : α) : α := x ^ 2 + x + 1

/-- Auxiliary symmetric vertical factor entering `prismaticTorusLoopPoly`. -/
def tpSym {α : Type*} [CommRing α] (Yvi Yve : α) : α :=
  Yve * (Yvi * (Yve + Yvi + 2) + 1) + Yvi

/-- Auxiliary mixed polynomial factor entering `prismaticTorusLoopPoly`. -/
def tpMid {α : Type*} [CommRing α] (Y Yvi Yve : α) : α :=
  let qY := Y * (Y * ((Y - 2) * Y + 5) - 2) + 1
  let pY := ((Y - 5) * Y + 1) * tpC Y
  Yve ^ 2 * (Yvi * (qY * Yvi - pY) + qY) + Yve * (Yvi * (-pY * Yvi + 5 * qY) - pY) +
    Yvi * (qY * Yvi - pY) + qY

/-- Factored 5-parameter loop polynomial `P_torus[Y, Yhi, Yhe, Yvi, Yve]` of the prismatic torus
(`\label{eq:looppol_torus}`, lines 2129–2207). -/
def prismaticTorusLoopPoly (Y Yhi Yhe Yvi Yve : ℂ) : ℂ :=
  let cY := (Y - 1) * Y + 1
  let cYvi := (Yvi - 1) * Yvi + 1
  let cYve := (Yve - 1) * Yve + 1
  let pY2 := Y ^ 2 + Y + 1
  let qY := Y * (Y * ((Y - 2) * Y + 5) - 2) + 1
  let pY := ((Y - 5) * Y + 1) * cY
  let mid := Yve ^ 2 * (Yvi * (qY * Yvi - pY) + qY) + Yve * (Yvi * (-pY * Yvi + 5 * qY) - pY) +
    Yvi * (qY * Yvi - pY) + qY
  let symV := Yve * (Yvi * (Yve + Yvi + 2) + 1) + Yvi
  (Y + 1) ^ 2 * (Yve + 1) * (Yvi + 1) * (Yhe ^ 6 * Yhi ^ 2 * cYve *
    (cY ^ 2 * Yhi ^ 4 * cYvi + 6 * Y * cY * Yhi ^ 2 * Yvi + 3 * Y ^ 2 * (Yvi ^ 2 + Yvi + 1)) +
    3 * Yhe ^ 4 * (2 * Y * pY2 * Yhi ^ 2 * symV + 2 * Y * cY * Yhi ^ 6 * Yve * cYvi +
      Yhi ^ 4 * mid + Y ^ 2 * (Yve ^ 2 + Yve + 1) * cYvi) +
    3 * Yhe ^ 2 * (Y ^ 2 * Yhi ^ 6 * (Yve ^ 2 + Yve + 1) * cYvi + 2 * Y * pY2 * Yhi ^ 4 * symV +
      Yhi ^ 2 * mid + 2 * Y * cY * Yve * cYvi) +
    cYve * (3 * Y ^ 2 * Yhi ^ 4 * (Yvi ^ 2 + Yvi + 1) + 6 * Y * cY * Yhi ^ 2 * Yvi +
      cY ^ 2 * cYvi))

/-- Definitional unfolding of `prismaticTorusLoopPoly`. -/
theorem prismaticTorusLoopPoly_def (Y Yhi Yhe Yvi Yve : ℂ) :
    prismaticTorusLoopPoly Y Yhi Yhe Yvi Yve =
      let cY := (Y - 1) * Y + 1
      let cYvi := (Yvi - 1) * Yvi + 1
      let cYve := (Yve - 1) * Yve + 1
      let pY2 := Y ^ 2 + Y + 1
      let qY := Y * (Y * ((Y - 2) * Y + 5) - 2) + 1
      let pY := ((Y - 5) * Y + 1) * cY
      let mid := Yve ^ 2 * (Yvi * (qY * Yvi - pY) + qY) +
        Yve * (Yvi * (-pY * Yvi + 5 * qY) - pY) + Yvi * (qY * Yvi - pY) + qY
      let symV := Yve * (Yvi * (Yve + Yvi + 2) + 1) + Yvi
      (Y + 1) ^ 2 * (Yve + 1) * (Yvi + 1) * (Yhe ^ 6 * Yhi ^ 2 * cYve *
        (cY ^ 2 * Yhi ^ 4 * cYvi + 6 * Y * cY * Yhi ^ 2 * Yvi + 3 * Y ^ 2 * (Yvi ^ 2 + Yvi + 1)) +
        3 * Yhe ^ 4 * (2 * Y * pY2 * Yhi ^ 2 * symV + 2 * Y * cY * Yhi ^ 6 * Yve * cYvi +
          Yhi ^ 4 * mid + Y ^ 2 * (Yve ^ 2 + Yve + 1) * cYvi) +
        3 * Yhe ^ 2 * (Y ^ 2 * Yhi ^ 6 * (Yve ^ 2 + Yve + 1) * cYvi +
          2 * Y * pY2 * Yhi ^ 4 * symV + Yhi ^ 2 * mid + 2 * Y * cY * Yve * cYvi) +
        cYve * (3 * Y ^ 2 * Yhi ^ 4 * (Yvi ^ 2 + Yvi + 1) + 6 * Y * cY * Yhi ^ 2 * Yvi +
          cY ^ 2 * cYvi)) := by rfl

/-- Auxiliary decomposition of `prismaticTorusLoopPoly` via `tpC`, `tpP`, `tpSym`, and `tpMid`. -/
lemma prismaticTorusLoopPoly_eq_tp (Y Yhi Yhe Yvi Yve : ℂ) :
    prismaticTorusLoopPoly Y Yhi Yhe Yvi Yve = (Y + 1) ^ 2 * (Yve + 1) * (Yvi + 1) *
      (Yhe ^ 6 * Yhi ^ 2 * tpC Yve * (tpC Y ^ 2 * Yhi ^ 4 * tpC Yvi +
          6 * Y * tpC Y * Yhi ^ 2 * Yvi + 3 * Y ^ 2 * tpP Yvi) +
        3 * Yhe ^ 4 * (2 * Y * tpP Y * Yhi ^ 2 * tpSym Yvi Yve +
          2 * Y * tpC Y * Yhi ^ 6 * Yve * tpC Yvi + Yhi ^ 4 * tpMid Y Yvi Yve +
          Y ^ 2 * tpP Yve * tpC Yvi) +
        3 * Yhe ^ 2 * (Y ^ 2 * Yhi ^ 6 * tpP Yve * tpC Yvi +
          2 * Y * tpP Y * Yhi ^ 4 * tpSym Yvi Yve + Yhi ^ 2 * tpMid Y Yvi Yve +
          2 * Y * tpC Y * Yve * tpC Yvi) + tpC Yve * (3 * Y ^ 2 * Yhi ^ 4 * tpP Yvi +
            6 * Y * tpC Y * Yhi ^ 2 * Yvi + tpC Y ^ 2 * tpC Yvi)) := by rfl

/-- Specialization of `prismaticTorusLoopPoly` to radial couplings (`Yhi = Yhe = Yvi = Yve = 0`),
exhibiting the non-contractible longitudinal $Y^3$ cycle monomials noted in Section IV (line 2210):
`prismaticTorusLoopPoly Y 0 0 0 0 = 1 + 2 * Y ^ 3 + Y ^ 6`. -/
theorem prismaticTorusLoopPoly_radial_only (Y : ℂ) :
    prismaticTorusLoopPoly Y 0 0 0 0 = 1 + 2 * Y ^ 3 + Y ^ 6 := by
  rw [prismaticTorusLoopPoly_def]
  dsimp only
  ring

private abbrev B3 := Bool × Bool × Bool
private noncomputable def spC (b : Bool) : ℂ := ProbabilityTheory.isingSpin b
private lemma spC_true : spC true = 1 := by simp [spC]
private lemma spC_false : spC false = -1 := by simp [spC]
private lemma spC_not (b : Bool) : spC (!b) = -spC b := by
  cases b
  · simp [spC]
  · simp [spC]

private noncomputable def ringFactor (W : ℂ) (t : B3) : ℂ :=
  (1 + W * (spC t.1 * spC t.2.1)) * (1 + W * (spC t.2.1 * spC t.2.2)) *
    (1 + W * (spC t.2.2 * spC t.1))

private noncomputable def bridgeFactor (W : ℂ) (a b : B3) : ℂ :=
  (1 + W * (spC a.1 * spC b.1)) * (1 + W * (spC a.2.1 * spC b.2.1)) *
    (1 + W * (spC a.2.2 * spC b.2.2))

private noncomputable def sumRing (Wm Wl : ℂ) (a c : B3) : ℂ :=
  ∑ b : B3, ringFactor Wl b * bridgeFactor Wm a b * bridgeFactor Wm b c

private def neg3 (t : B3) : B3 := (!t.1, !t.2.1, !t.2.2)
private def rot3 (t : B3) : B3 := (t.2.1, t.2.2, t.1)
private def neg3Equiv : B3 ≃ B3 := ⟨neg3, neg3, fun _ ↦ by simp [neg3], fun _ ↦ by simp [neg3]⟩
private def rot3Equiv : B3 ≃ B3 := ⟨rot3, fun t ↦ (t.2.2, t.1, t.2.1), fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma sumRing_comm (Wm Wl : ℂ) (a c : B3) : sumRing Wm Wl c a = sumRing Wm Wl a c :=
  Finset.sum_congr rfl fun _ _ ↦ by
    dsimp only [bridgeFactor]
    ring

private lemma sumRing_neg3 (Wm Wl : ℂ) (a c : B3) :
    sumRing Wm Wl (neg3 a) (neg3 c) = sumRing Wm Wl a c :=
  (neg3Equiv.sum_comp _).symm.trans <| Finset.sum_congr rfl fun _ _ ↦ by
    change ringFactor Wl (neg3 _) * bridgeFactor Wm (neg3 a) (neg3 _) *
      bridgeFactor Wm (neg3 _) (neg3 c) = _
    dsimp only [ringFactor, bridgeFactor, neg3]
    simp only [spC_not]
    ring

private lemma sumRing_rot3 (Wm Wl : ℂ) (a c : B3) :
    sumRing Wm Wl (rot3 a) (rot3 c) = sumRing Wm Wl a c :=
  (rot3Equiv.sum_comp _).symm.trans <| Finset.sum_congr rfl fun _ _ ↦ by
    change ringFactor Wl (rot3 _) * bridgeFactor Wm (rot3 a) (rot3 _) *
      bridgeFactor Wm (rot3 _) (rot3 c) = _
    dsimp only [ringFactor, bridgeFactor, rot3]
    ring

private def torusBipartiteToSpin (pq : (B3 × B3) × (B3 × B3)) :
    V(prismaticTorusGraph) → Bool := fun ⟨(i, j), _⟩ ↦
  let r : B3 := match j with | 0 => pq.1.1 | 1 => pq.2.1 | 2 => pq.1.2 | 3 => pq.2.2
  match i with | 0 => r.1 | 1 => r.2.1 | 2 => r.2.2

private lemma sum_torusSpin {inst : Fintype (V(prismaticTorusGraph) → Bool)}
    (F : (V(prismaticTorusGraph) → Bool) → ℂ) :
    (@Finset.univ (V(prismaticTorusGraph) → Bool) inst).sum F =
      ∑ pq : (B3 × B3) × (B3 × B3), F (torusBipartiteToSpin pq) := by
  let e : ((B3 × B3) × (B3 × B3)) ≃ (V(prismaticTorusGraph) → Bool) :=
    ⟨torusBipartiteToSpin,
      fun σ ↦
        let g (i : Fin 3) (j : Fin 4) : Bool := σ ⟨(i, j), trivial⟩
        (((g 0 0, g 1 0, g 2 0), (g 0 2, g 1 2, g 2 2)),
         ((g 0 1, g 1 1, g 2 1), (g 0 3, g 1 3, g 2 3))),
      fun _ ↦ rfl,
      fun σ ↦ by
        ext ⟨⟨i, j⟩, _⟩
        fin_cases i
        · fin_cases j <;> rfl
        · fin_cases j <;> rfl
        · fin_cases j <;> rfl⟩
  rw [Subsingleton.elim inst inferInstance]
  exact (e.sum_comp F).symm

private lemma torusEdgeSpin_prod (Y Yhi Yhe Yvi Yve : ℂ) (pq : (B3 × B3) × (B3 × B3)) :
    (∏ e : E(prismaticTorusGraph), (1 + prismaticTorusEdgeWeight Y Yhi Yhe Yvi Yve e *
          (edgeSpinProd prismaticTorusGraph (torusBipartiteToSpin pq) e : ℂ))) =
      ringFactor Y pq.1.1 * ringFactor Y pq.1.2 *
        (ringFactor Yvi pq.2.1 * bridgeFactor Yhi pq.1.1 pq.2.1 *
          bridgeFactor Yhi pq.2.1 pq.1.2) *
        (ringFactor Yve pq.2.2 * bridgeFactor Yhe pq.1.2 pq.2.2 *
          bridgeFactor Yhe pq.2.2 pq.1.1) := by
  rw [← prismaticTorusEdgeEquiv.prod_comp, Fintype.prod_prod_type, Fintype.prod_bool,
    Fintype.prod_prod_type, Fintype.prod_prod_type]
  have hL (i : Fin 3) (j : Fin 4) :
      prismaticTorusEdgeWeight Y Yhi Yhe Yvi Yve (prismaticTorusEdgeEquiv (false, i, j)) *
        (edgeSpinProd prismaticTorusGraph (torusBipartiteToSpin pq)
          (prismaticTorusEdgeEquiv (false, i, j)) : ℂ) =
      (match j with | 0 | 2 => Y | 1 => Yvi | 3 => Yve) *
        (spC (torusBipartiteToSpin pq ⟨(i, j), trivial⟩) *
          spC (torusBipartiteToSpin pq ⟨(i + 1, j), trivial⟩)) := by
    have hm : s((i, j), (i + 1, j)) ∈ E(prismaticTorusGraph) := torusEdge_mem false i j
    have he : prismaticTorusEdgeEquiv (false, i, j) = ⟨s((i, j), (i + 1, j)), hm⟩ := Subtype.ext rfl
    have hl : prismaticTorusGraph.IsLink s((i, j), (i + 1, j))
        (⟨(i, j), trivial⟩ : V(prismaticTorusGraph)).1
        (⟨(i + 1, j), trivial⟩ : V(prismaticTorusGraph)).1 := ⟨rfl, hm⟩
    rw [he, prismaticTorusEdgeWeight_mk, edgeSpinProd_eq_of_isLink _ _ hl, Complex.ofReal_mul]
    simp only [↓reduceIte]
    rfl
  have hM (i : Fin 3) (j : Fin 4) :
      prismaticTorusEdgeWeight Y Yhi Yhe Yvi Yve (prismaticTorusEdgeEquiv (true, i, j)) *
        (edgeSpinProd prismaticTorusGraph (torusBipartiteToSpin pq)
          (prismaticTorusEdgeEquiv (true, i, j)) : ℂ) =
      (if j = 1 ∨ j + 1 = 1 then Yhi else Yhe) *
        (spC (torusBipartiteToSpin pq ⟨(i, j), trivial⟩) *
          spC (torusBipartiteToSpin pq ⟨(i, j + 1), trivial⟩)) := by
    have hm : s((i, j), (i, j + 1)) ∈ E(prismaticTorusGraph) := torusEdge_mem true i j
    have he : prismaticTorusEdgeEquiv (true, i, j) = ⟨s((i, j), (i, j + 1)), hm⟩ := Subtype.ext rfl
    have hl : prismaticTorusGraph.IsLink s((i, j), (i, j + 1))
        (⟨(i, j), trivial⟩ : V(prismaticTorusGraph)).1
        (⟨(i, j + 1), trivial⟩ : V(prismaticTorusGraph)).1 := ⟨rfl, hm⟩
    have hne : j ≠ j + 1 := (by decide : ∀ x : Fin 4, x ≠ x + 1) j
    rw [he, prismaticTorusEdgeWeight_mk, edgeSpinProd_eq_of_isLink _ _ hl, Complex.ofReal_mul]
    simp only [hne, ↓reduceIte]
    rfl
  simp_rw [hL, hM, Fin.prod_univ_three, Fin.prod_univ_four]
  simp only [Fin.isValue, show ((0 : Fin 4) + 1) = 1 from rfl, show ((1 : Fin 4) + 1) = 2 from rfl,
    show ((2 : Fin 4) + 1) = 3 from rfl, show ((3 : Fin 4) + 1) = 0 from rfl,
    show ((0 : Fin 3) + 1) = 1 from rfl, show ((1 : Fin 3) + 1) = 2 from rfl,
    show ((2 : Fin 3) + 1) = 0 from rfl, show ((2 : Fin 4) = 1 ∨ (3 : Fin 4) = 1) ↔ False by decide,
    show ((3 : Fin 4) = 1 ∨ (0 : Fin 4) = 1) ↔ False by decide, or_true, true_or, ite_true,
    ite_false]
  dsimp only [torusBipartiteToSpin, ringFactor, bridgeFactor]
  ac_rfl

private def evF {α : Type*} [CommRing α] (c b U : α) : α := c * (1 + U ^ 3) + b * (U + U ^ 2)
private def odF {α : Type*} [CommRing α] (c d U : α) : α := c * (1 - U ^ 3) + d * (U - U ^ 2)

private lemma sumRing_eval (Wm Wl : ℂ) :
    let t := (true, true, true)
    let a := (true, true, false)
    let b := (true, false, false)
    let f := (false, false, false)
    sumRing Wm Wl t t = 8 * (1 + Wl) * evF (tpC Wl) (3 * tpC Wl + 12 * Wl) (Wm ^ 2) ∧
    sumRing Wm Wl t a = 8 * (1 + Wl) * odF (tpC Wl) (tpC Wl + 4 * Wl) (Wm ^ 2) ∧
    sumRing Wm Wl t b = 8 * (1 + Wl) * evF (tpC Wl) (-tpC Wl) (Wm ^ 2) ∧
    sumRing Wm Wl t f = 8 * (1 + Wl) * odF (tpC Wl) (-3 * tpC Wl) (Wm ^ 2) ∧
    sumRing Wm Wl a a = 8 * (1 + Wl) * evF (tpC Wl) (3 * tpC Wl - 4 * Wl) (Wm ^ 2) ∧
    sumRing Wm Wl a (true, false, true) = 8 * (1 + Wl) * evF (tpC Wl) (-tpC Wl) (Wm ^ 2) ∧
    sumRing Wm Wl a b = 8 * (1 + Wl) * odF (tpC Wl) (tpC Wl - 4 * Wl) (Wm ^ 2) ∧
    sumRing Wm Wl a (false, false, true) = 8 * (1 + Wl) * odF (tpC Wl) (-3 * tpC Wl) (Wm ^ 2) := by
  simp only [sumRing, Fintype.sum_prod_type, Fintype.sum_bool, ringFactor, bridgeFactor,
    spC_true, spC_false, evF, odF, tpC]
  exact ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

private lemma torusSymmetry_sum (G : B3 → B3 → ℂ) (hC : ∀ a c, G c a = G a c)
    (hN : ∀ a c, G (neg3 a) (neg3 c) = G a c) (hR : ∀ a c, G (rot3 a) (rot3 c) = G a c) :
    let t := (true, true, true)
    let a := (true, true, false)
    let b := (true, false, false)
    let f := (false, false, false)
    (∑ u : B3, ∑ v : B3, G u v) = 2 * (G t t + 3 * G t a + 3 * G t b + G t f) +
      6 * (G a t + G a a + 2 * G a (true, false, true) + 2 * G a b +
        G a (false, false, true) + G a f) := by
  let S (a : B3) : ℂ := ∑ c : B3, G a c
  have hS_neg (a : B3) : S (neg3 a) = S a :=
    (neg3Equiv.sum_comp _).symm.trans <| Finset.sum_congr rfl fun c _ ↦ hN a c
  have hS_rot (a : B3) : S (rot3 a) = S a :=
    (rot3Equiv.sum_comp _).symm.trans <| Finset.sum_congr rfl fun c _ ↦ hR a c
  have hrow : (∑ a : B3, S a) = 2 * S (true, true, true) + 6 * S (true, true, false) := by
    have hFFF := hS_neg (true, true, true)
    have hTFT := hS_rot (true, true, false)
    have hFTT := (hS_rot (true, false, true)).trans hTFT
    have hFFT := hS_neg (true, true, false)
    have hFTF := (hS_neg (true, false, true)).trans hTFT
    have hTFF := (hS_neg (false, true, true)).trans hFTT
    simp only [neg3, rot3, Bool.not_true, Bool.not_false] at hFFF hTFT hFTT hFFT hFTF hTFF
    change (∑ a : B3, S a) = _
    simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
    rw [hFFF, hTFT, hFTT, hFFT, hFTF, hTFF]
    ring
  rw [hrow]
  dsimp only [S]
  simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
  have h1 := hR (true, true, true) (true, true, false)
  have h2 := (hR (true, true, true) (true, false, true)).trans h1
  have h3 := hR (true, true, true) (true, false, false)
  have h4 := (hR (true, true, true) (false, false, true)).trans h3
  have h5 := (hR (true, true, false) (false, true, true)).symm.trans (hC _ _)
  have h6 : G (true, true, false) (false, true, false) =
      G (true, true, false) (true, false, false) := by
    have ha := hN (true, true, false) (false, true, false)
    have hb := hR (false, false, true) (true, false, true)
    have hc := hR (false, true, false) (false, true, true)
    simp only [neg3, rot3, Bool.not_true, Bool.not_false] at ha hb hc
    exact ((ha.symm.trans hb.symm).trans hc.symm).trans (hC _ _)
  simp only [rot3] at h1 h2 h3 h4 h5
  rw [h1, h2, h3, h4, h5, h6]
  ring

private lemma poly_lhs_fac {α : Type*} [CommRing α] (Y Yvi Yve T0 T1 T2 T3 T4 T6 : α) :
    let e := (1 + Y) ^ 3
    let m := (1 + Y) * (1 - Y) ^ 2
    let f x := 8 * (1 + Yvi) * (8 * (1 + Yve) * x)
    2 * (e * e * f T0 + 3 * (e * m * f T1) + 3 * (e * m * f T2) + e * e * f T3) +
      6 * (m * e * f T1 + m * m * f T4 + 2 * (m * m * f T2) + 2 * (m * m * f T6) +
        m * m * f T3 + m * e * f T2) =
    64 * (Y + 1) ^ 2 * (Yve + 1) * (Yvi + 1) *
      ((2 * (1 + Y) ^ 4) * T0 + (12 * (1 + Y) ^ 2 * (1 - Y) ^ 2) * T1 +
       (12 * (1 + Y) ^ 2 * (1 - Y) ^ 2 + 12 * (1 - Y) ^ 4) * T2 +
       (2 * (1 + Y) ^ 4 + 6 * (1 - Y) ^ 4) * T3 + (6 * (1 - Y) ^ 4) * T4 +
       (12 * (1 - Y) ^ 4) * T6) := by
  dsimp only
  ring

private lemma prod_fac6_coef {α : Type*} [CommRing α] (Y Yvi Yve Uhi Uhe : α) :
    (2 * (1 + Y) ^ 4) * (evF (tpC Yvi) (3 * tpC Yvi + 12 * Yvi) Uhi *
        evF (tpC Yve) (3 * tpC Yve + 12 * Yve) Uhe) +
      (12 * (1 + Y) ^ 2 * (1 - Y) ^ 2) * (odF (tpC Yvi) (tpC Yvi + 4 * Yvi) Uhi *
        odF (tpC Yve) (tpC Yve + 4 * Yve) Uhe) +
      (12 * (1 + Y) ^ 2 * (1 - Y) ^ 2 + 12 * (1 - Y) ^ 4) *
        (evF (tpC Yvi) (-tpC Yvi) Uhi * evF (tpC Yve) (-tpC Yve) Uhe) +
      (2 * (1 + Y) ^ 4 + 6 * (1 - Y) ^ 4) *
        (odF (tpC Yvi) (-3 * tpC Yvi) Uhi * odF (tpC Yve) (-3 * tpC Yve) Uhe) +
      (6 * (1 - Y) ^ 4) * (evF (tpC Yvi) (3 * tpC Yvi - 4 * Yvi) Uhi *
        evF (tpC Yve) (3 * tpC Yve - 4 * Yve) Uhe) +
      (12 * (1 - Y) ^ 4) * (odF (tpC Yvi) (tpC Yvi - 4 * Yvi) Uhi *
        odF (tpC Yve) (tpC Yve - 4 * Yve) Uhe) =
    (2 : α) ^ 6 * (Uhe ^ 3 * Uhi * tpC Yve * (tpC Y ^ 2 * Uhi ^ 2 * tpC Yvi +
        6 * Y * tpC Y * Uhi * Yvi + 3 * Y ^ 2 * tpP Yvi) +
      3 * Uhe ^ 2 * (2 * Y * tpP Y * Uhi * tpSym Yvi Yve +
        2 * Y * tpC Y * Uhi ^ 3 * Yve * tpC Yvi + Uhi ^ 2 * tpMid Y Yvi Yve +
        Y ^ 2 * tpP Yve * tpC Yvi) +
      3 * Uhe * (Y ^ 2 * Uhi ^ 3 * tpP Yve * tpC Yvi + 2 * Y * tpP Y * Uhi ^ 2 * tpSym Yvi Yve +
        Uhi * tpMid Y Yvi Yve + 2 * Y * tpC Y * Yve * tpC Yvi) +
      tpC Yve * (3 * Y ^ 2 * Uhi ^ 2 * tpP Yvi + 6 * Y * tpC Y * Uhi * Yvi +
        tpC Y ^ 2 * tpC Yvi)) := by
  have he : (2 * (1 + Y) ^ 4) * (evF (tpC Yvi) (3 * tpC Yvi + 12 * Yvi) Uhi *
        evF (tpC Yve) (3 * tpC Yve + 12 * Yve) Uhe) +
      (12 * (1 + Y) ^ 2 * (1 - Y) ^ 2 + 12 * (1 - Y) ^ 4) *
        (evF (tpC Yvi) (-tpC Yvi) Uhi * evF (tpC Yve) (-tpC Yve) Uhe) +
      (6 * (1 - Y) ^ 4) * (evF (tpC Yvi) (3 * tpC Yvi - 4 * Yvi) Uhi *
        evF (tpC Yve) (3 * tpC Yve - 4 * Yve) Uhe) =
      32 * ((tpC Y ^ 2 * tpC Yvi * tpC Yve) * ((1 + Uhi ^ 3) * (1 + Uhe ^ 3)) +
        (6 * Y * tpC Y * Yve * tpC Yvi + 3 * Y ^ 2 * tpP Yve * tpC Yvi) *
          ((1 + Uhi ^ 3) * (Uhe + Uhe ^ 2)) +
        (6 * tpC Yve * Y * tpC Y * Yvi + 3 * tpC Yve * Y ^ 2 * tpP Yvi) *
          ((Uhi + Uhi ^ 2) * (1 + Uhe ^ 3)) +
        (3 * tpMid Y Yvi Yve + 6 * Y * tpP Y * tpSym Yvi Yve) *
          ((Uhi + Uhi ^ 2) * (Uhe + Uhe ^ 2))) := by
    simp only [evF, tpC, tpP, tpMid, tpSym]
    ring
  have ho : (12 * (1 + Y) ^ 2 * (1 - Y) ^ 2) * (odF (tpC Yvi) (tpC Yvi + 4 * Yvi) Uhi *
        odF (tpC Yve) (tpC Yve + 4 * Yve) Uhe) +
      (2 * (1 + Y) ^ 4 + 6 * (1 - Y) ^ 4) *
        (odF (tpC Yvi) (-3 * tpC Yvi) Uhi * odF (tpC Yve) (-3 * tpC Yve) Uhe) +
      (12 * (1 - Y) ^ 4) * (odF (tpC Yvi) (tpC Yvi - 4 * Yvi) Uhi *
        odF (tpC Yve) (tpC Yve - 4 * Yve) Uhe) =
      32 * ((tpC Y ^ 2 * tpC Yvi * tpC Yve) * ((1 - Uhi ^ 3) * (1 - Uhe ^ 3)) +
        (6 * Y * tpC Y * Yve * tpC Yvi - 3 * Y ^ 2 * tpP Yve * tpC Yvi) *
          ((1 - Uhi ^ 3) * (Uhe - Uhe ^ 2)) +
        (6 * tpC Yve * Y * tpC Y * Yvi - 3 * tpC Yve * Y ^ 2 * tpP Yvi) *
          ((Uhi - Uhi ^ 2) * (1 - Uhe ^ 3)) +
        (3 * tpMid Y Yvi Yve - 6 * Y * tpP Y * tpSym Yvi Yve) *
          ((Uhi - Uhi ^ 2) * (Uhe - Uhe ^ 2))) := by
    simp only [odF, tpC, tpP, tpMid, tpSym]
    ring
  linear_combination he + ho

/-- Exact evaluation of `loopPolynomial prismaticTorusGraph` to `prismaticTorusLoopPoly`
(`\label{eq:looppol_torus}`, lines 2129–2207). -/
theorem loopPolynomial_prismaticTorusGraph (Y Yhi Yhe Yvi Yve : ℂ) :
    loopPolynomial prismaticTorusGraph (prismaticTorusEdgeWeight Y Yhi Yhe Yvi Yve) =
      prismaticTorusLoopPoly Y Yhi Yhe Yvi Yve := by
  have hspin := two_pow_mul_loopPolynomial_eq_sum_spin prismaticTorusGraph
    (prismaticTorusEdgeWeight Y Yhi Yhe Yvi Yve)
  rw [card_vertexSet_prismaticTorusGraph] at hspin
  apply mul_left_cancel₀ (by norm_num : ((2 : ℂ) ^ 12) ≠ 0)
  rw [hspin, sum_torusSpin]
  simp_rw [torusEdgeSpin_prod]
  let G (a c : B3) : ℂ :=
    ringFactor Y a * ringFactor Y c * sumRing Yhi Yvi a c * sumRing Yhe Yve a c
  have hsum_q (a c : B3) : (∑ q : B3 × B3, ringFactor Y a * ringFactor Y c *
      (ringFactor Yvi q.1 * bridgeFactor Yhi a q.1 * bridgeFactor Yhi q.1 c) *
      (ringFactor Yve q.2 * bridgeFactor Yhe c q.2 * bridgeFactor Yhe q.2 a)) = G a c := by
    rw [Fintype.sum_prod_type]
    dsimp only
    simp_rw [show ∀ x y : B3, ringFactor Y a * ringFactor Y c *
        (ringFactor Yvi x * bridgeFactor Yhi a x * bridgeFactor Yhi x c) *
        (ringFactor Yve y * bridgeFactor Yhe c y * bridgeFactor Yhe y a) =
        (ringFactor Y a * ringFactor Y c) *
          ((ringFactor Yvi x * bridgeFactor Yhi a x * bridgeFactor Yhi x c) *
           (ringFactor Yve y * bridgeFactor Yhe c y * bridgeFactor Yhe y a)) from fun _ _ ↦ by ring,
      ← Finset.mul_sum, ← Finset.sum_mul]
    change ringFactor Y a * ringFactor Y c * (sumRing Yhi Yvi a c * sumRing Yhe Yve c a) = _
    rw [sumRing_comm Yhe Yve a c]
    dsimp only [G]
    ring
  rw [Fintype.sum_prod_type]
  dsimp only
  simp_rw [fun ac : B3 × B3 ↦ hsum_q ac.1 ac.2]
  rw [Fintype.sum_prod_type]
  dsimp only
  rw [torusSymmetry_sum G
    (fun a c ↦ by
      dsimp only [G]
      rw [sumRing_comm Yhi Yvi, sumRing_comm Yhe Yve]
      ring)
    (fun a c ↦ by
      dsimp only [G]
      rw [sumRing_neg3, sumRing_neg3]
      dsimp only [ringFactor, neg3]
      simp only [spC_not]
      ring)
    (fun a c ↦ by
      dsimp only [G]
      rw [sumRing_rot3, sumRing_rot3]
      dsimp only [ringFactor, rot3]
      ring)]
  obtain ⟨hi1, hi2, hi3, hi4, hi5, hi6, hi7, hi8⟩ := sumRing_eval Yhi Yvi
  obtain ⟨he1, he2, he3, he4, he5, he6, he7, he8⟩ := sumRing_eval Yhe Yve
  have hTF_FF (Wm Wl : ℂ) : sumRing Wm Wl (true, true, false) (false, false, false) =
      sumRing Wm Wl (true, true, true) (true, false, false) := by
    have h1 := sumRing_neg3 Wm Wl (true, true, false) (false, false, false)
    have h2 := sumRing_rot3 Wm Wl (true, false, false) (true, true, true)
    simp only [neg3, rot3, Bool.not_true, Bool.not_false] at h1 h2
    exact h1.symm.trans (h2.trans (sumRing_comm Wm Wl _ _))
  dsimp only [G]
  rw [sumRing_comm Yhi Yvi (true, true, true) (true, true, false),
    sumRing_comm Yhe Yve (true, true, true) (true, true, false),
    hTF_FF Yhi Yvi, hTF_FF Yhe Yve, hi1, hi2, hi3, hi4, hi5, hi6, hi7, hi8,
    he1, he2, he3, he4, he5, he6, he7, he8]
  have hr : ringFactor Y (true, true, true) = (1 + Y) ^ 3 ∧
      ringFactor Y (true, true, false) = (1 + Y) * (1 - Y) ^ 2 ∧
      ringFactor Y (true, false, true) = (1 + Y) * (1 - Y) ^ 2 ∧
      ringFactor Y (true, false, false) = (1 + Y) * (1 - Y) ^ 2 ∧
      ringFactor Y (false, false, true) = (1 + Y) * (1 - Y) ^ 2 ∧
      ringFactor Y (false, false, false) = (1 + Y) ^ 3 := by
    simp only [ringFactor, spC_true, spC_false]
    exact ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩
  rw [hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2, prismaticTorusLoopPoly_eq_tp]
  simp_rw [show ∀ a b c d e : ℂ, a * (8 * b * c) * (8 * d * e) = a * (8 * b * (8 * d * (c * e)))
    from fun _ _ _ _ _ ↦ by ring]
  rw [poly_lhs_fac, prod_fac6_coef, show Yhi ^ 4 = (Yhi ^ 2) ^ 2 by ring,
    show Yhi ^ 6 = (Yhi ^ 2) ^ 3 by ring, show Yhe ^ 4 = (Yhe ^ 2) ^ 2 by ring,
    show Yhe ^ 6 = (Yhe ^ 2) ^ 3 by ring]
  generalize Yhi ^ 2 = Uhi, Yhe ^ 2 = Uhe
  ring

/-! ### 3. 3D Prismatic Torus Geometry, Dihedral Angles, and Circle-Pattern Couplings -/

/-- Planar `x`-coordinate of the `k`-th equilateral triangle vertex direction (`0, 2π/3, 4π/3`). -/
noncomputable def torusDirX : Fin 3 → ℝ | 0 => 1 | 1 => -1 / 2 | 2 => -1 / 2

/-- Planar `y`-coordinate of the `k`-th equilateral triangle vertex direction (`0, 2π/3, 4π/3`). -/
noncomputable def torusDirY : Fin 3 → ℝ | 0 => 0 | 1 => Real.sqrt 3 / 2 | 2 => -Real.sqrt 3 / 2

/-- Inner 3D vertex `(r cos(2πk/3), r sin(2πk/3), z)` (`z = 0` or `z = h`). -/
noncomputable def torusInnerVertex (r h : ℝ) (k : Fin 3) (top : Bool) : EuclideanSpace ℝ (Fin 3) :=
  vec3 (r * torusDirX k) (r * torusDirY k) (if top then h else 0)

/-- Outer 3D vertex `(R cos(2πk/3), R sin(2πk/3), z)` (`z = 0` or `z = h`). -/
noncomputable def torusOuterVertex (R h : ℝ) (k : Fin 3) (top : Bool) : EuclideanSpace ℝ (Fin 3) :=
  vec3 (R * torusDirX k) (R * torusDirY k) (if top then h else 0)

/-- Definitional unfolding of `torusInnerVertex` and `torusOuterVertex`. -/
theorem torusVertex_defs (s h : ℝ) (k : Fin 3) (top : Bool) :
    torusInnerVertex s h k top = vec3 (s * torusDirX k) (s * torusDirY k) (if top then h else 0) ∧
      torusOuterVertex s h k top =
        vec3 (s * torusDirX k) (s * torusDirY k) (if top then h else 0) := ⟨rfl, rfl⟩

private lemma torusSq_sqrt3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
private lemma torusSqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)

private lemma torusDir_norm_sq (k : Fin 3) : torusDirX k ^ 2 + torusDirY k ^ 2 = 1 := by
  fin_cases k
  · simp [torusDirX, torusDirY]
  · simp [torusDirX, torusDirY]
    linear_combination (1 / 4 : ℝ) * torusSq_sqrt3
  · simp [torusDirX, torusDirY]
    linear_combination (1 / 4 : ℝ) * torusSq_sqrt3

private lemma torusDir_inner_succ (k : Fin 3) :
    torusDirX k * torusDirX (k + 1) + torusDirY k * torusDirY (k + 1) = -1 / 2 := by
  fin_cases k
  · simp [torusDirX, torusDirY, show ((0 : Fin 3) + 1) = 1 from rfl]
  · simp [torusDirX, torusDirY, show ((1 : Fin 3) + 1) = 2 from rfl]
    linear_combination -(1 / 4 : ℝ) * torusSq_sqrt3
  · simp [torusDirX, torusDirY, show ((2 : Fin 3) + 1) = 0 from rfl]

/-- Side lengths (`r√3`, `R√3`, `R - r`) and diagonals `√(r² + rR + R²)` of the horizontal
trapezoids. -/
theorem dist_torusHorizontalTrapezoid {r R : ℝ} (hr : 0 < r) (hrR : r < R) (h : ℝ)
    (k : Fin 3) (top : Bool) :
    dist (torusInnerVertex r h k top) (torusInnerVertex r h (k + 1) top) = r * Real.sqrt 3 ∧
      dist (torusOuterVertex R h k top) (torusOuterVertex R h (k + 1) top) = R * Real.sqrt 3 ∧
      dist (torusInnerVertex r h k top) (torusOuterVertex R h k top) = R - r ∧
      dist (torusInnerVertex r h k top) (torusOuterVertex R h (k + 1) top) =
        Real.sqrt (r ^ 2 + r * R + R ^ 2) ∧
      dist (torusInnerVertex r h (k + 1) top) (torusOuterVertex R h k top) =
        Real.sqrt (r ^ 2 + r * R + R ^ 2) := by
  have hR := hr.trans hrR
  have hn0 := torusDir_norm_sq k
  have hn1 := torusDir_norm_sq (k + 1)
  have hin := torusDir_inner_succ k
  have hchord (s : ℝ) (hs : 0 ≤ s) : Real.sqrt ((s * torusDirX k - s * torusDirX (k + 1)) ^ 2 +
      (s * torusDirY k - s * torusDirY (k + 1)) ^ 2 + 0 ^ 2) = s * Real.sqrt 3 := by
    rw [show (s * torusDirX k - s * torusDirX (k + 1)) ^ 2 +
        (s * torusDirY k - s * torusDirY (k + 1)) ^ 2 + 0 ^ 2 = (s * Real.sqrt 3) ^ 2 by
      linear_combination s ^ 2 * hn0 + s ^ 2 * hn1 - 2 * s ^ 2 * hin - s ^ 2 * torusSq_sqrt3,
      Real.sqrt_sq (by positivity)]
  simp only [(torusVertex_defs _ _ _ _).1, (torusVertex_defs _ _ _ _).2, dist_vec3, sub_self]
  exact ⟨hchord r hr.le, hchord R hR.le,
    by rw [show (r * torusDirX k - R * torusDirX k) ^ 2 +
        (r * torusDirY k - R * torusDirY k) ^ 2 + 0 ^ 2 = (R - r) ^ 2 by
      linear_combination (R - r) ^ 2 * hn0, Real.sqrt_sq (by linarith)],
    congrArg Real.sqrt (by linear_combination r ^ 2 * hn0 + R ^ 2 * hn1 - 2 * r * R * hin),
    congrArg Real.sqrt (by linear_combination r ^ 2 * hn1 + R ^ 2 * hn0 - 2 * r * R * hin)⟩

/-- Vertical edge height `h` and diagonals `√(h² + 3r²)`, `√(h² + 3R²)` of vertical rectangles. -/
theorem dist_torusVerticalRectangles {r R h : ℝ} (hh : 0 < h) (k : Fin 3) :
    dist (torusInnerVertex r h k false) (torusInnerVertex r h k true) = h ∧
      dist (torusOuterVertex R h k false) (torusOuterVertex R h k true) = h ∧
      dist (torusInnerVertex r h k false) (torusInnerVertex r h (k + 1) true) =
        Real.sqrt (h ^ 2 + 3 * r ^ 2) ∧
      dist (torusOuterVertex R h k false) (torusOuterVertex R h (k + 1) true) =
        Real.sqrt (h ^ 2 + 3 * R ^ 2) := by
  have hn0 := torusDir_norm_sq k
  have hn1 := torusDir_norm_sq (k + 1)
  have hin := torusDir_inner_succ k
  have hv (s : ℝ) : Real.sqrt ((s * torusDirX k - s * torusDirX k) ^ 2 +
      (s * torusDirY k - s * torusDirY k) ^ 2 + (0 - h) ^ 2) = h := by
    rw [show (s * torusDirX k - s * torusDirX k) ^ 2 + (s * torusDirY k - s * torusDirY k) ^ 2 +
        (0 - h) ^ 2 = h ^ 2 by ring, Real.sqrt_sq hh.le]
  have hd (s : ℝ) : Real.sqrt ((s * torusDirX k - s * torusDirX (k + 1)) ^ 2 +
      (s * torusDirY k - s * torusDirY (k + 1)) ^ 2 + (0 - h) ^ 2) =
        Real.sqrt (h ^ 2 + 3 * s ^ 2) :=
    congrArg Real.sqrt (by linear_combination s ^ 2 * hn0 + s ^ 2 * hn1 - 2 * s ^ 2 * hin)
  simp only [(torusVertex_defs _ _ _ _).1, (torusVertex_defs _ _ _ _).2, dist_vec3, ↓reduceIte,
    Bool.false_eq_true]
  exact ⟨hv r, hv R, hd r, hd R⟩

/-- Planar 2D coordinate vector constructor in `EuclideanSpace ℝ (Fin 2)`. -/
def torusVec2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, y]

private lemma norm_torusVec2 (x y : ℝ) : ‖torusVec2 x y‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp [torusVec2]

private lemma torusVec2_sub (x₁ y₁ x₂ y₂ : ℝ) :
    torusVec2 x₁ y₁ - torusVec2 x₂ y₂ = torusVec2 (x₁ - x₂) (y₁ - y₂) := by
  ext i
  fin_cases i <;> rfl

/-- Planar horizontal vertex `(s cos(2πk/3), s sin(2πk/3))` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def torusPlanarVertex (s : ℝ) (k : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  torusVec2 (s * torusDirX k) (s * torusDirY k)

/-- Circumscribed planar circle of radius `√(r² + rR + R²)` around the `k`-th trapezoid. -/
noncomputable def torusTrapezoidCircle (r R : ℝ) (k : Fin 3) :
    EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)) :=
  ⟨torusVec2 ((R + r) * (torusDirX k + torusDirX (k + 1)))
      ((R + r) * (torusDirY k + torusDirY (k + 1))), Real.sqrt (r ^ 2 + r * R + R ^ 2)⟩

/-- All four vertices of the `k`-th horizontal trapezoid lie on `torusTrapezoidCircle r R k`. -/
theorem torusPlanarVertex_mem_torusTrapezoidCircle (r R : ℝ) (k : Fin 3) :
    torusPlanarVertex r k ∈ torusTrapezoidCircle r R k ∧
      torusPlanarVertex r (k + 1) ∈ torusTrapezoidCircle r R k ∧
      torusPlanarVertex R (k + 1) ∈ torusTrapezoidCircle r R k ∧
      torusPlanarVertex R k ∈ torusTrapezoidCircle r R k := by
  have hn0 := torusDir_norm_sq k
  have hn1 := torusDir_norm_sq (k + 1)
  have hin := torusDir_inner_succ k
  have hc (x y : ℝ) (h : x ^ 2 + y ^ 2 = r ^ 2 + r * R + R ^ 2) := congrArg Real.sqrt h
  simp only [torusTrapezoidCircle, torusPlanarVertex, EuclideanGeometry.mem_sphere, dist_eq_norm,
    torusVec2_sub, norm_torusVec2]
  exact ⟨hc _ _ (by linear_combination R ^ 2 * hn0 + (R + r) ^ 2 * hn1 + 2 * R * (R + r) * hin),
    hc _ _ (by linear_combination (R + r) ^ 2 * hn0 + R ^ 2 * hn1 + 2 * R * (R + r) * hin),
    hc _ _ (by linear_combination (R + r) ^ 2 * hn0 + r ^ 2 * hn1 + 2 * r * (R + r) * hin),
    hc _ _ (by linear_combination r ^ 2 * hn0 + (R + r) ^ 2 * hn1 + 2 * r * (R + r) * hin)⟩

/-- Circumscribed planar circle of radius `√(h² + 3s²) / 2` around a vertical rectangle. -/
noncomputable def torusRectCircle (s h : ℝ) : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)) :=
  ⟨torusVec2 (s * Real.sqrt 3 / 2) (h / 2), Real.sqrt (h ^ 2 + 3 * s ^ 2) / 2⟩

/-- All four corners of a vertical rectangle lie on `torusRectCircle s h`. -/
theorem torusRectCorners_mem_torusRectCircle (s h : ℝ) :
    torusVec2 0 0 ∈ torusRectCircle s h ∧ torusVec2 (s * Real.sqrt 3) 0 ∈ torusRectCircle s h ∧
      torusVec2 (s * Real.sqrt 3) h ∈ torusRectCircle s h ∧
      torusVec2 0 h ∈ torusRectCircle s h := by
  have hrad (x y : ℝ) (hx : x ^ 2 = 3 * s ^ 2 / 4) (hy : y ^ 2 = h ^ 2 / 4) :
      Real.sqrt (x ^ 2 + y ^ 2) = Real.sqrt (h ^ 2 + 3 * s ^ 2) / 2 := by
    rw [hx, hy, show 3 * s ^ 2 / 4 + h ^ 2 / 4 = (h ^ 2 + 3 * s ^ 2) / 2 ^ 2 by ring,
      Real.sqrt_div (by positivity), Real.sqrt_sq (by norm_num)]
  have hx : (0 - s * Real.sqrt 3 / 2) ^ 2 = 3 * s ^ 2 / 4 := by
    linear_combination (1 / 4 : ℝ) * s ^ 2 * torusSq_sqrt3
  have hx2 : (s * Real.sqrt 3 - s * Real.sqrt 3 / 2) ^ 2 = 3 * s ^ 2 / 4 := by
    linear_combination (1 / 4 : ℝ) * s ^ 2 * torusSq_sqrt3
  simp only [torusRectCircle, EuclideanGeometry.mem_sphere, dist_eq_norm, torusVec2_sub,
    norm_torusVec2]
  exact ⟨hrad _ _ hx (by ring), hrad _ _ hx2 (by ring),
    hrad _ _ hx2 (by ring), hrad _ _ hx (by ring)⟩

private lemma vert_dihedral_aux {s h : ℝ} (hs : 0 < s) (hh : 0 < h) (b : Bool) :
    let v (k : Fin 3) (t : Bool) := vec3 (s * torusDirX k) (s * torusDirY k) (if t then h else 0)
    (if b then 0 < dihedralTripleProduct (v 0 b) (v 0 (!b)) (v 1 (!b)) (v 2 (!b))
      else dihedralTripleProduct (v 0 b) (v 0 (!b)) (v 1 (!b)) (v 2 (!b)) < 0) ∧
      signedDihedralAngle (v 0 b) (v 0 (!b)) (v 1 (!b)) (v 2 (!b)) =
        if b then 2 * Real.pi / 3 else -(2 * Real.pi / 3) := by
  dsimp only
  set σ : ℝ := if b then 1 else -1
  have hσ2 : σ ^ 2 = 1 := by
    cases b
    · norm_num [σ]
    · norm_num [σ]
  have hN1 : triangleNormal (vec3 (s * torusDirX 0) (s * torusDirY 0) (if b then h else 0))
      (vec3 (s * torusDirX 0) (s * torusDirY 0) (if !b then h else 0))
      (vec3 (s * torusDirX 1) (s * torusDirY 1) (if !b then h else 0)) =
      vec3 (σ * s * h * Real.sqrt 3 / 4) (σ * 3 * s * h / 4) 0 := by
    cases b
    · simp only [σ, torusDirX, torusDirY, triangleNormal_vec3, ↓reduceIte,
        Bool.false_eq_true, Bool.not_false]
      rw [vec3_inj]
      exact ⟨by ring, by ring, by ring⟩
    · simp only [σ, torusDirX, torusDirY, triangleNormal_vec3, ↓reduceIte,
        Bool.false_eq_true, Bool.not_true]
      rw [vec3_inj]
      exact ⟨by ring, by ring, by ring⟩
  have hN2 : triangleNormal (vec3 (s * torusDirX 0) (s * torusDirY 0) (if !b then h else 0))
      (vec3 (s * torusDirX 0) (s * torusDirY 0) (if b then h else 0))
      (vec3 (s * torusDirX 2) (s * torusDirY 2) (if !b then h else 0)) =
      vec3 (σ * s * h * Real.sqrt 3 / 4) (-σ * 3 * s * h / 4) 0 := by
    cases b
    · simp only [σ, torusDirX, torusDirY, triangleNormal_vec3, ↓reduceIte,
        Bool.false_eq_true, Bool.not_false]
      rw [vec3_inj]
      exact ⟨by ring, by ring, by ring⟩
    · simp only [σ, torusDirX, torusDirY, triangleNormal_vec3, ↓reduceIte,
        Bool.false_eq_true, Bool.not_true]
      rw [vec3_inj]
      exact ⟨by ring, by ring, by ring⟩
  have hT : dihedralTripleProduct (vec3 (s * torusDirX 0) (s * torusDirY 0) (if b then h else 0))
      (vec3 (s * torusDirX 0) (s * torusDirY 0) (if !b then h else 0))
      (vec3 (s * torusDirX 1) (s * torusDirY 1) (if !b then h else 0))
      (vec3 (s * torusDirX 2) (s * torusDirY 2) (if !b then h else 0)) =
      σ * (3 * Real.sqrt 3 * s ^ 2 * h ^ 3 / 8) := by
    rw [dihedralTripleProduct_def, hN1, hN2, vec3_sub, cross3_vec3, inner_vec3]
    cases b
    · simp [σ]
      ring
    · simp [σ]
      ring
  have hung : unsignedDihedralAngle (vec3 (s * torusDirX 0) (s * torusDirY 0) (if b then h else 0))
      (vec3 (s * torusDirX 0) (s * torusDirY 0) (if !b then h else 0))
      (vec3 (s * torusDirX 1) (s * torusDirY 1) (if !b then h else 0))
      (vec3 (s * torusDirX 2) (s * torusDirY 2) (if !b then h else 0)) = 2 * Real.pi / 3 := by
    have hcos : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_three]
      norm_num
    apply Real.injOn_cos ⟨unsignedDihedralAngle_nonneg _ _ _ _, unsignedDihedralAngle_le_pi _ _ _ _⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩
    rw [cos_unsignedDihedralAngle, hN1, hN2, inner_vec3, norm_vec3, norm_vec3, hcos]
    have hnorm (c : ℝ) (hc : c ^ 2 = 9 * s ^ 2 * h ^ 2 / 16) :
        Real.sqrt ((σ * s * h * Real.sqrt 3 / 4) ^ 2 + c ^ 2 + 0 ^ 2) =
          Real.sqrt 3 * s * h / 2 := by
      have hsq :
          (σ * s * h * Real.sqrt 3 / 4) ^ 2 + c ^ 2 + 0 ^ 2 = (Real.sqrt 3 * s * h / 2) ^ 2 := by
        rw [hc]
        ring_nf
        rw [hσ2, torusSq_sqrt3]
        ring
      rw [hsq, Real.sqrt_sq (by positivity)]
    rw [hnorm _ (by linear_combination (9 / 16 : ℝ) * s ^ 2 * h ^ 2 * hσ2),
      hnorm _ (by linear_combination (9 / 16 : ℝ) * s ^ 2 * h ^ 2 * hσ2),
      div_eq_iff (by positivity)]
    ring_nf
    rw [hσ2, torusSq_sqrt3]
    ring
  have hp : 0 < 3 * Real.sqrt 3 * s ^ 2 * h ^ 3 / 8 := by positivity
  cases b
  · refine ⟨lt_of_eq_of_lt hT (by simp [σ, hp]), ?_⟩
    rw [signedDihedralAngle_of_neg (lt_of_eq_of_lt hT (by simp [σ, hp])), hung]
    rfl
  · refine ⟨lt_of_lt_of_eq (by simp [σ, hp]) hT.symm, ?_⟩
    rw [signedDihedralAngle_of_nonneg (lt_of_lt_of_eq (by simp [σ, hp]) hT.symm).le, hung]
    rfl

/-- Signed dihedral angle `0` across a coplanar radial horizontal edge (`Y`). -/
theorem signedDihedralAngle_torusRadial {r R h : ℝ} (hr : 0 < r) (hrR : r < R) :
    dihedralTripleProduct (torusInnerVertex r h 0 true) (torusOuterVertex R h 0 true)
        (torusOuterVertex R h 1 true) (torusOuterVertex R h 2 true) = 0 ∧
      signedDihedralAngle (torusInnerVertex r h 0 true) (torusOuterVertex R h 0 true)
        (torusOuterVertex R h 1 true) (torusOuterVertex R h 2 true) = 0 := by
  have hR := hr.trans hrR
  have hN1 : triangleNormal (torusInnerVertex r h 0 true) (torusOuterVertex R h 0 true)
      (torusOuterVertex R h 1 true) = vec3 0 0 ((R - r) * R * Real.sqrt 3 / 4) := by
    simp only [(torusVertex_defs _ _ _ _).1, (torusVertex_defs _ _ _ _).2, torusDirX, torusDirY,
      ↓reduceIte, triangleNormal_vec3, vec3_inj]
    exact ⟨by ring, by ring, by ring⟩
  have hN2 : triangleNormal (torusOuterVertex R h 0 true) (torusInnerVertex r h 0 true)
      (torusOuterVertex R h 2 true) = vec3 0 0 ((R - r) * R * Real.sqrt 3 / 4) := by
    simp only [(torusVertex_defs _ _ _ _).1, (torusVertex_defs _ _ _ _).2, torusDirX, torusDirY,
      ↓reduceIte, triangleNormal_vec3, vec3_inj]
    exact ⟨by ring, by ring, by ring⟩
  have hT : dihedralTripleProduct (torusInnerVertex r h 0 true) (torusOuterVertex R h 0 true)
      (torusOuterVertex R h 1 true) (torusOuterVertex R h 2 true) = 0 := by
    rw [dihedralTripleProduct_def, hN1, hN2, InnerProductGeometry.cross3_self, inner_zero_left]
  have hne : vec3 0 0 ((R - r) * R * Real.sqrt 3 / 4) ≠ 0 := by
    rw [ne_eq, vec3_eq_zero_iff]
    rintro ⟨_, _, hz⟩
    linarith [mul_pos (mul_pos (sub_pos.mpr hrR) hR) torusSqrt3_pos]
  exact ⟨hT, by rw [signedDihedralAngle_of_nonneg (le_of_eq hT.symm), unsignedDihedralAngle_def,
    hN1, hN2, InnerProductGeometry.angle_self hne]⟩

/-- Concave signed dihedral angle `-2π/3` across an inner vertical edge (`Yvi`, line 2212). -/
theorem signedDihedralAngle_torusInnerVert {r h : ℝ} (hr : 0 < r) (hh : 0 < h) :
    dihedralTripleProduct (torusInnerVertex r h 0 false) (torusInnerVertex r h 0 true)
        (torusInnerVertex r h 1 true) (torusInnerVertex r h 2 true) < 0 ∧
      signedDihedralAngle (torusInnerVertex r h 0 false) (torusInnerVertex r h 0 true)
        (torusInnerVertex r h 1 true) (torusInnerVertex r h 2 true) = -(2 * Real.pi / 3) := by
  simpa [torusVertex_defs] using vert_dihedral_aux hr hh false

/-- Convex signed dihedral angle `+2π/3` across an outer vertical edge (`Yve`). -/
theorem signedDihedralAngle_torusOuterVert {R h : ℝ} (hR : 0 < R) (hh : 0 < h) :
    0 < dihedralTripleProduct (torusOuterVertex R h 0 true) (torusOuterVertex R h 0 false)
        (torusOuterVertex R h 1 false) (torusOuterVertex R h 2 false) ∧
      signedDihedralAngle (torusOuterVertex R h 0 true) (torusOuterVertex R h 0 false)
        (torusOuterVertex R h 1 false) (torusOuterVertex R h 2 false) = 2 * Real.pi / 3 := by
  simpa [torusVertex_defs] using vert_dihedral_aux hR hh true

private lemma ortho_dihedral_aux {A B C D : EuclideanSpace ℝ (Fin 3)} {x y z dx dy : ℝ}
    (hN1 : triangleNormal A B C = vec3 0 0 z) (hN2 : triangleNormal B A D = vec3 x y 0)
    (hBA : B - A = vec3 dx dy 0) (hpos : 0 < z * (x * dy - y * dx)) :
    0 < dihedralTripleProduct A B C D ∧ signedDihedralAngle A B C D = Real.pi / 2 := by
  have hT : 0 < dihedralTripleProduct A B C D := by
    rw [dihedralTripleProduct_def, hN1, hN2, hBA, cross3_vec3, inner_vec3]
    rwa [show (0 * 0 - z * y) * dx + (z * x - 0 * 0) * dy + (0 * y - 0 * x) * 0 =
      z * (x * dy - y * dx) by ring]
  refine ⟨hT, ?_⟩
  rw [signedDihedralAngle_of_nonneg hT.le, unsignedDihedralAngle_def, hN1, hN2,
    ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two, inner_vec3]
  ring

/-- Convex orthogonal signed dihedral angle `+π/2` across a horizontal inner edge (`Yhi`). -/
theorem signedDihedralAngle_torusInnerHoriz {r R h : ℝ} (hr : 0 < r) (hrR : r < R) (hh : 0 < h) :
    0 < dihedralTripleProduct (torusInnerVertex r h 1 true) (torusInnerVertex r h 0 true)
        (torusOuterVertex R h 0 true) (torusInnerVertex r h 0 false) ∧
      signedDihedralAngle (torusInnerVertex r h 1 true) (torusInnerVertex r h 0 true)
        (torusOuterVertex R h 0 true) (torusInnerVertex r h 0 false) = Real.pi / 2 := by
  refine ortho_dihedral_aux (z := r * (R - r) * Real.sqrt 3 / 4) (x := -r * h * Real.sqrt 3 / 4)
    (y := -3 * r * h / 4) (dx := 3 * r / 2) (dy := -(r * Real.sqrt 3 / 2))
    (by
      simp only [(torusVertex_defs _ _ _ _).1, (torusVertex_defs _ _ _ _).2, torusDirX,
        torusDirY, ↓reduceIte, triangleNormal_vec3, vec3_inj]
      exact ⟨by ring, by ring, by ring⟩)
    (by
      simp only [(torusVertex_defs _ _ _ _).1, torusDirX, torusDirY, ↓reduceIte,
        Bool.false_eq_true, triangleNormal_vec3, vec3_inj]
      exact ⟨by ring, by ring, by ring⟩)
    (by
      simp only [(torusVertex_defs _ _ _ _).1, torusDirX, torusDirY, ↓reduceIte, vec3_sub,
        vec3_inj]
      exact ⟨by ring, by ring, by ring⟩) ?_
  rw [show (r * (R - r) * Real.sqrt 3 / 4) * ((-r * h * Real.sqrt 3 / 4) * -(r * Real.sqrt 3 / 2)
      - (-3 * r * h / 4) * (3 * r / 2)) = 3 * Real.sqrt 3 * r ^ 3 * (R - r) * h / 8 by
    linear_combination (1 / 32 : ℝ) * r ^ 3 * (R - r) * h * Real.sqrt 3 * torusSq_sqrt3]
  exact div_pos (mul_pos (mul_pos (by positivity) (sub_pos.mpr hrR)) hh) (by norm_num)

/-- Convex orthogonal signed dihedral angle `+π/2` across a horizontal outer edge (`Yhe`). -/
theorem signedDihedralAngle_torusOuterHoriz {r R h : ℝ} (hr : 0 < r) (hrR : r < R) (hh : 0 < h) :
    0 < dihedralTripleProduct (torusOuterVertex R h 0 true) (torusOuterVertex R h 1 true)
        (torusInnerVertex r h 0 true) (torusOuterVertex R h 0 false) ∧
      signedDihedralAngle (torusOuterVertex R h 0 true) (torusOuterVertex R h 1 true)
        (torusInnerVertex r h 0 true) (torusOuterVertex R h 0 false) = Real.pi / 2 := by
  have hR := hr.trans hrR
  refine ortho_dihedral_aux (z := R * (R - r) * Real.sqrt 3 / 4) (x := R * h * Real.sqrt 3 / 4)
    (y := 3 * R * h / 4) (dx := -(3 * R / 2)) (dy := R * Real.sqrt 3 / 2)
    (by
      simp only [(torusVertex_defs _ _ _ _).1, (torusVertex_defs _ _ _ _).2, torusDirX,
        torusDirY, ↓reduceIte, triangleNormal_vec3, vec3_inj]
      exact ⟨by ring, by ring, by ring⟩)
    (by
      simp only [(torusVertex_defs _ _ _ _).2, torusDirX, torusDirY, ↓reduceIte,
        Bool.false_eq_true, triangleNormal_vec3, vec3_inj]
      exact ⟨by ring, by ring, by ring⟩)
    (by
      simp only [(torusVertex_defs _ _ _ _).2, torusDirX, torusDirY, ↓reduceIte, vec3_sub,
        vec3_inj]
      exact ⟨by ring, by ring, by ring⟩) ?_
  rw [show (R * (R - r) * Real.sqrt 3 / 4) * ((R * h * Real.sqrt 3 / 4) * (R * Real.sqrt 3 / 2) -
      (3 * R * h / 4) * -(3 * R / 2)) = 3 * Real.sqrt 3 * R ^ 3 * (R - r) * h / 8 by
    linear_combination (1 / 32 : ℝ) * R ^ 3 * (R - r) * h * Real.sqrt 3 * torusSq_sqrt3]
  exact div_pos (mul_pos (mul_pos (by positivity) (sub_pos.mpr hrR)) hh) (by norm_num)

/-- Geometric circle-pattern coupling `Y^(0)` across a radial horizontal edge (Eq. 2214). -/
noncomputable def torusCouplingY (r R : ℝ) : ℂ :=
  edgeGeometricCoupling (torusInnerVertex r 1 0 true) (torusOuterVertex R 1 0 true)
    (torusOuterVertex R 1 1 true) (torusOuterVertex R 1 2 true)

/-- Geometric circle-pattern coupling `Y_vi^(0)` across an inner vertical edge (Eq. 2220). -/
noncomputable def torusCouplingYvi (r h : ℝ) : ℂ :=
  edgeGeometricCoupling (torusInnerVertex r h 0 false) (torusInnerVertex r h 0 true)
    (torusInnerVertex r h 1 true) (torusInnerVertex r h 2 true)

/-- Geometric circle-pattern coupling `Y_hi^(0)` across an inner horizontal edge (Eq. 2225). -/
noncomputable def torusCouplingYhi (r R h : ℝ) : ℂ :=
  edgeGeometricCoupling (torusInnerVertex r h 1 true) (torusInnerVertex r h 0 true)
    (torusOuterVertex R h 0 true) (torusInnerVertex r h 0 false)

/-- Geometric circle-pattern coupling `Y_ve^(0)` across an outer vertical edge (Eq. 2233). -/
noncomputable def torusCouplingYve (R h : ℝ) : ℂ :=
  edgeGeometricCoupling (torusOuterVertex R h 0 true) (torusOuterVertex R h 0 false)
    (torusOuterVertex R h 1 false) (torusOuterVertex R h 2 false)

/-- Geometric circle-pattern coupling `Y_he^(0)` across an outer horizontal edge (Eq. 2238). -/
noncomputable def torusCouplingYhe (r R h : ℝ) : ℂ :=
  edgeGeometricCoupling (torusOuterVertex R h 0 true) (torusOuterVertex R h 1 true)
    (torusInnerVertex r h 0 true) (torusOuterVertex R h 0 false)

/-- Definitional unfolding of the five geometric circle-pattern couplings on
`prismaticTorusGraph`. -/
theorem torusCoupling_defs (r R h : ℝ) :
    torusCouplingY r R = edgeGeometricCoupling (torusInnerVertex r 1 0 true)
        (torusOuterVertex R 1 0 true) (torusOuterVertex R 1 1 true)
        (torusOuterVertex R 1 2 true) ∧
      torusCouplingYvi r h = edgeGeometricCoupling (torusInnerVertex r h 0 false)
        (torusInnerVertex r h 0 true) (torusInnerVertex r h 1 true)
        (torusInnerVertex r h 2 true) ∧
      torusCouplingYhi r R h = edgeGeometricCoupling (torusInnerVertex r h 1 true)
        (torusInnerVertex r h 0 true) (torusOuterVertex R h 0 true)
        (torusInnerVertex r h 0 false) ∧
      torusCouplingYve R h = edgeGeometricCoupling (torusOuterVertex R h 0 true)
        (torusOuterVertex R h 0 false) (torusOuterVertex R h 1 false)
        (torusOuterVertex R h 2 false) ∧
      torusCouplingYhe r R h = edgeGeometricCoupling (torusOuterVertex R h 0 true)
        (torusOuterVertex R h 1 true) (torusInnerVertex r h 0 true)
        (torusOuterVertex R h 0 false) := ⟨rfl, rfl, rfl, rfl, rfl⟩

private lemma tan_half_of_fac {V P Q : EuclideanSpace ℝ (Fin 3)}
    (a b c k num den denom : ℝ) (hN : triangleNormal V P Q ≠ 0)
    (ha : dist V P = a) (hb : dist V Q = b) (hc : dist P Q = c)
    (hnum : c ^ 2 - (a - b) ^ 2 = k * num) (hden : (a + b) ^ 2 - c ^ 2 = k * den)
    (hfac : num * den = denom ^ 2) (hpos : 0 < k * den) (h0 : 0 ≤ num / denom) (hd0 : denom ≠ 0) :
    Real.tan (∠ P V Q / 2) = num / denom := by
  rw [tan_half_angle_eq_sqrt_side_lengths (triangleNormal_ne_zero_iff.mp hN), ha, hb, hc,
    (div_eq_iff (hden ▸ hpos).ne').mpr (show c ^ 2 - (a - b) ^ 2 =
      (num / denom) ^ 2 * ((a + b) ^ 2 - c ^ 2) by
    rw [hnum, hden, div_pow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero 2 hd0), ← hfac]
    ring),
    Real.sqrt_sq h0]

private lemma tan_half_rect_horiz {s h : ℝ} (hs : 0 < s) (hh : 0 < h)
    {V P Q : EuclideanSpace ℝ (Fin 3)} (hN : triangleNormal V P Q ≠ 0) (hVP : dist V P = h)
    (hVQ : dist V Q = Real.sqrt (h ^ 2 + 3 * s ^ 2)) (hPQ : dist P Q = s * Real.sqrt 3) :
    Real.tan (∠ P V Q / 2) = (-h + Real.sqrt (h ^ 2 + 3 * s ^ 2)) / (Real.sqrt 3 * s) := by
  set dr := Real.sqrt (h ^ 2 + 3 * s ^ 2)
  have hdr_pos : 0 < dr := Real.sqrt_pos.mpr (by positivity)
  have hdr_sq : dr ^ 2 = h ^ 2 + 3 * s ^ 2 := Real.sq_sqrt (by positivity)
  exact tan_half_of_fac h dr (s * Real.sqrt 3) (2 * h) (-h + dr) (h + dr) (Real.sqrt 3 * s) hN
    hVP hVQ hPQ (by linear_combination -hdr_sq + s ^ 2 * torusSq_sqrt3)
    (by linear_combination hdr_sq - s ^ 2 * torusSq_sqrt3)
    (by linear_combination hdr_sq - s ^ 2 * torusSq_sqrt3) (by positivity)
    (div_nonneg (by nlinarith [hdr_sq, hdr_pos]) (by positivity)) (by positivity)

private lemma geomCoupling_prod_sqrt {θ φ₁ φ₂ a b den : ℝ} (hθ : θ = Real.pi / 2)
    (h₁ : Real.tan (φ₁ / 2) = a / den) (h₂ : Real.tan (φ₂ / 2) = b / den)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 < den) : geometricCoupling θ φ₁ φ₂ =
      Complex.exp (Complex.I * (Real.pi / 4)) * ((Real.sqrt (b * a) / den : ℝ) : ℂ) := by
  rw [geometricCoupling_def, hθ, h₁, h₂, show (a / den) * (b / den) = (b * a) / den ^ 2 by ring,
    Real.sqrt_div (mul_nonneg hb ha), Real.sqrt_sq hd.le]
  congr 1
  congr 1
  push_cast
  ring

private lemma horiz_normal_ne {r R h : ℝ} (hs : 0 < R - r) (ht : 0 < R) :
    triangleNormal (torusInnerVertex r h 0 true) (torusOuterVertex R h 0 true)
      (torusOuterVertex R h 1 true) ≠ 0 ∧
    triangleNormal (torusInnerVertex r h 0 true) (torusOuterVertex R h 0 true)
      (torusOuterVertex R h 2 true) ≠ 0 := by
  constructor
  · simp only [(torusVertex_defs _ _ _ _).1, (torusVertex_defs _ _ _ _).2,
      torusDirX, torusDirY, ↓reduceIte, triangleNormal_vec3, ne_eq, vec3_eq_zero_iff]
    rintro ⟨_, _, hz⟩
    have hpos := mul_pos (mul_pos hs ht) torusSqrt3_pos
    ring_nf at hz hpos
    linarith
  · simp only [(torusVertex_defs _ _ _ _).1, (torusVertex_defs _ _ _ _).2,
      torusDirX, torusDirY, ↓reduceIte, triangleNormal_vec3, ne_eq, vec3_eq_zero_iff]
    rintro ⟨_, _, hz⟩
    have hpos := mul_pos (mul_pos hs ht) torusSqrt3_pos
    ring_nf at hz hpos
    linarith

private lemma rect_normal_ne {s h : ℝ} (hs : 0 < s) (hh : 0 < h) :
    triangleNormal (torusInnerVertex s h 0 false) (torusInnerVertex s h 0 true)
      (torusInnerVertex s h 1 true) ≠ 0 := by
  simp only [(torusVertex_defs _ _ _ _).1, torusDirX, torusDirY, ↓reduceIte, Bool.false_eq_true,
    triangleNormal_vec3, ne_eq, vec3_eq_zero_iff]
  rintro ⟨_, hy, _⟩
  linarith [mul_pos hs hh]

/-- Exact closed-form formula for `torusCouplingY r R` (Eq. 2214). -/
theorem torusCouplingY_eq {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    torusCouplingY r R =
      (((2 * Real.sqrt (r ^ 2 + r * R + R ^ 2) - Real.sqrt 3 * (R + r)) / (R - r) : ℝ) : ℂ) := by
  have hR := hr.trans hrR
  set d := Real.sqrt (r ^ 2 + r * R + R ^ 2)
  have hd_pos : 0 < d := Real.sqrt_pos.mpr (by positivity)
  have hd_sq : d ^ 2 = r ^ 2 + r * R + R ^ 2 := Real.sq_sqrt (by positivity)
  have ht_pos : 0 < (2 * d - Real.sqrt 3 * (R + r)) / (R - r) := div_pos (sub_pos.mpr
    (by nlinarith [sq_nonneg (R - r), torusSq_sqrt3, hd_sq, torusSqrt3_pos, hd_pos]))
    (sub_pos.mpr hrR)
  have hd0 := dist_torusHorizontalTrapezoid hr hrR 1 0 true
  have hd2 := dist_torusHorizontalTrapezoid hr hrR 1 2 true
  have ⟨hNa, hNb⟩ := horiz_normal_ne (sub_pos.mpr hrR) hR (h := 1)
  have hN1 : triangleNormal (torusOuterVertex R 1 1 true) (torusInnerVertex r 1 0 true)
      (torusOuterVertex R 1 0 true) ≠ 0 := by rwa [triangleNormal_perm_CAB]
  have hN2 : triangleNormal (torusOuterVertex R 1 2 true) (torusInnerVertex r 1 0 true)
      (torusOuterVertex R 1 0 true) ≠ 0 := by rwa [triangleNormal_perm_CAB]
  have htan (Q : EuclideanSpace ℝ (Fin 3)) (hNQ : triangleNormal Q (torusInnerVertex r 1 0 true)
      (torusOuterVertex R 1 0 true) ≠ 0) (h1 : dist Q (torusInnerVertex r 1 0 true) = d)
      (h2 : dist Q (torusOuterVertex R 1 0 true) = R * Real.sqrt 3) :
      Real.tan (∠ (torusInnerVertex r 1 0 true) Q (torusOuterVertex R 1 0 true) / 2) =
        (2 * d - Real.sqrt 3 * (R + r)) / (R - r) :=
    tan_half_of_fac d (R * Real.sqrt 3) (R - r) (R * Real.sqrt 3)
      (2 * d - Real.sqrt 3 * (R + r)) (2 * d + Real.sqrt 3 * (R + r)) (R - r) hNQ h1 h2
      hd0.2.2.1 (by linear_combination -hd_sq + R * r * torusSq_sqrt3)
      (by linear_combination hd_sq - R * r * torusSq_sqrt3)
      (by linear_combination 4 * hd_sq - (R + r) ^ 2 * torusSq_sqrt3) (by positivity)
      ht_pos.le (sub_pos.mpr hrR).ne'
  have htan1 := htan _ hN1 (by rw [dist_comm]; exact hd0.2.2.2.1) (by rw [dist_comm]; exact hd0.2.1)
  have htan2 := htan _ hN2 (by rw [dist_comm]; exact hd2.2.2.2.2)
    (by simpa [show ((2 : Fin 3) + 1) = 0 from rfl] using hd2.2.1)
  rw [EuclideanGeometry.angle_comm (torusInnerVertex r 1 0 true)] at htan2
  rw [(torusCoupling_defs r R 1).1, edgeGeometricCoupling_def,
    (signedDihedralAngle_torusRadial hr hrR).2, geometricCoupling_def, htan1, htan2,
    Real.sqrt_mul_self ht_pos.le]
  simp

private lemma vert_normal_ne {s h : ℝ} (hs : 0 < s) (hh : 0 < h) (k : Fin 3)
    (hk : k = 1 ∨ k = 2) (b : Bool) :
    let v (k : Fin 3) (t : Bool) := vec3 (s * torusDirX k) (s * torusDirY k) (if t then h else 0)
    triangleNormal (v k (!b)) (v 0 (!b)) (v 0 b) ≠ 0 := by
  dsimp only
  intro hz
  rcases hk with rfl | rfl
  · cases b
    · simp only [torusDirX, torusDirY, ↓reduceIte, Bool.false_eq_true, Bool.not_false,
        triangleNormal_vec3, vec3_eq_zero_iff] at hz
      rcases hz with ⟨_, hy, _⟩
      linarith [mul_pos hs hh]
    · simp only [torusDirX, torusDirY, ↓reduceIte, Bool.false_eq_true,
        Bool.not_true, triangleNormal_vec3, vec3_eq_zero_iff] at hz
      rcases hz with ⟨_, hy, _⟩
      linarith [mul_pos hs hh]
  · cases b
    · simp only [torusDirX, torusDirY, ↓reduceIte, Bool.false_eq_true, Bool.not_false,
        triangleNormal_vec3, vec3_eq_zero_iff] at hz
      rcases hz with ⟨_, hy, _⟩
      linarith [mul_pos hs hh]
    · simp only [torusDirX, torusDirY, ↓reduceIte, Bool.false_eq_true,
        Bool.not_true, triangleNormal_vec3, vec3_eq_zero_iff] at hz
      rcases hz with ⟨_, hy, _⟩
      linarith [mul_pos hs hh]

private lemma vert_coupling_aux {s h : ℝ} (hs : 0 < s) (hh : 0 < h) (b : Bool) :
    let v (k : Fin 3) (t : Bool) := vec3 (s * torusDirX k) (s * torusDirY k) (if t then h else 0)
    edgeGeometricCoupling (v 0 b) (v 0 (!b)) (v 1 (!b)) (v 2 (!b)) =
      Complex.exp (Complex.I * (((if b then 2 * Real.pi / 3 else -(2 * Real.pi / 3)) / 2 : ℝ) : ℂ))
        * (((Real.sqrt (h ^ 2 + 3 * s ^ 2) - Real.sqrt 3 * s) / h : ℝ) : ℂ) := by
  dsimp only
  let v (k : Fin 3) (t : Bool) := vec3 (s * torusDirX k) (s * torusDirY k) (if t then h else 0)
  have hdist (k : Fin 3) (hk : k = 1 ∨ k = 2) : dist (v k (!b)) (v 0 (!b)) = s * Real.sqrt 3 ∧
      dist (v k (!b)) (v 0 b) = Real.sqrt (h ^ 2 + 3 * s ^ 2) ∧ dist (v 0 (!b)) (v 0 b) = h := by
    have hz : ((if !b then h else 0) - (if b then h else 0)) ^ 2 = h ^ 2 := by
      cases b
      · simp
      · simp
    have hxy (c : ℝ) (hc : c = Real.sqrt 3 / 2 ∨ c = -Real.sqrt 3 / 2) :
        (s * (-1 / 2) - s * 1) ^ 2 + (s * c - s * 0) ^ 2 = 3 * s ^ 2 := by
      rcases hc with rfl | rfl
      · ring_nf
        rw [torusSq_sqrt3]
        ring
      · ring_nf
        rw [torusSq_sqrt3]
        ring
    have h3 : 3 * s ^ 2 = (s * Real.sqrt 3) ^ 2 := by linear_combination -s ^ 2 * torusSq_sqrt3
    rcases hk with rfl | rfl
    · simp only [v, torusDirX, torusDirY, dist_vec3, sub_self, zero_pow two_ne_zero, zero_add,
        add_zero]
      exact ⟨by rw [hxy _ (Or.inl rfl), h3, Real.sqrt_sq (by positivity)],
        by rw [hxy _ (Or.inl rfl), hz, add_comm], by rw [hz, Real.sqrt_sq hh.le]⟩
    · simp only [v, torusDirX, torusDirY, dist_vec3, sub_self, zero_pow two_ne_zero, zero_add,
        add_zero]
      exact ⟨by rw [hxy _ (Or.inr rfl), h3, Real.sqrt_sq (by positivity)],
        by rw [hxy _ (Or.inr rfl), hz, add_comm], by rw [hz, Real.sqrt_sq hh.le]⟩
  have ⟨hd1a, hd1b, h0⟩ := hdist 1 (Or.inl rfl)
  have ⟨hd2a, hd2b, _⟩ := hdist 2 (Or.inr rfl)
  set dr := Real.sqrt (h ^ 2 + 3 * s ^ 2)
  have hdr_pos : 0 < dr := Real.sqrt_pos.mpr (by positivity)
  have hdr_sq : dr ^ 2 = h ^ 2 + 3 * s ^ 2 := Real.sq_sqrt (by positivity)
  have ht0 : 0 ≤ (dr - Real.sqrt 3 * s) / h :=
    div_nonneg (sub_nonneg.mpr (by nlinarith [hdr_sq, torusSq_sqrt3, hdr_pos, torusSqrt3_pos]))
      hh.le
  have htan (k : Fin 3) (hN : triangleNormal (v k (!b)) (v 0 (!b)) (v 0 b) ≠ 0)
      (h1 : dist (v k (!b)) (v 0 (!b)) = s * Real.sqrt 3) (h2 : dist (v k (!b)) (v 0 b) = dr) :
      Real.tan (∠ (v 0 (!b)) (v k (!b)) (v 0 b) / 2) = (dr - Real.sqrt 3 * s) / h :=
    tan_half_of_fac (s * Real.sqrt 3) dr h (2 * s * Real.sqrt 3)
      (dr - Real.sqrt 3 * s) (dr + Real.sqrt 3 * s) h hN h1 h2 h0
      (by linear_combination -hdr_sq + s ^ 2 * torusSq_sqrt3)
      (by linear_combination hdr_sq - s ^ 2 * torusSq_sqrt3)
      (by linear_combination hdr_sq - s ^ 2 * torusSq_sqrt3) (by positivity) ht0 hh.ne'
  have htan1 := htan 1 (vert_normal_ne hs hh 1 (Or.inl rfl) b) hd1a hd1b
  have htan2 := htan 2 (vert_normal_ne hs hh 2 (Or.inr rfl) b) hd2a hd2b
  rw [EuclideanGeometry.angle_comm] at htan1
  rw [edgeGeometricCoupling_def, (vert_dihedral_aux hs hh b).2, geometricCoupling_def, htan1,
    htan2, Real.sqrt_mul_self ht0]

/-- Exact closed-form formula for `torusCouplingYvi r h` (Eq. 2220). -/
theorem torusCouplingYvi_eq {r h : ℝ} (hr : 0 < r) (hh : 0 < h) :
    torusCouplingYvi r h = Complex.exp (-Complex.I * (Real.pi / 3)) *
      (((Real.sqrt (h ^ 2 + 3 * r ^ 2) - Real.sqrt 3 * r) / h : ℝ) : ℂ) := by
  have hv := vert_coupling_aux hr hh false
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hv
  rw [(torusCoupling_defs r 1 h).2.1]
  change edgeGeometricCoupling (vec3 (r * torusDirX 0)
    (r * torusDirY 0) 0) (vec3 (r * torusDirX 0) (r * torusDirY 0) h) (vec3 (r * torusDirX 1)
    (r * torusDirY 1) h) (vec3 (r * torusDirX 2) (r * torusDirY 2) h) = _
  rw [hv]
  congr 2
  push_cast
  ring

/-- Exact closed-form formula for `torusCouplingYve R h` (Eq. 2233). -/
theorem torusCouplingYve_eq {R h : ℝ} (hR : 0 < R) (hh : 0 < h) :
    torusCouplingYve R h = Complex.exp (Complex.I * (Real.pi / 3)) *
      (((Real.sqrt (h ^ 2 + 3 * R ^ 2) - Real.sqrt 3 * R) / h : ℝ) : ℂ) := by
  have hv := vert_coupling_aux hR hh true
  simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true] at hv
  rw [(torusCoupling_defs 1 R h).2.2.2.1]
  change edgeGeometricCoupling (vec3 (R * torusDirX 0)
    (R * torusDirY 0) h) (vec3 (R * torusDirX 0) (R * torusDirY 0) 0) (vec3 (R * torusDirX 1)
    (R * torusDirY 1) 0) (vec3 (R * torusDirX 2) (R * torusDirY 2) 0) = _
  rw [hv]
  congr 2
  push_cast
  ring

/-- Exact closed-form formula for `torusCouplingYhi r R h` (Eq. 2225). -/
theorem torusCouplingYhi_eq {r R h : ℝ} (hr : 0 < r) (hrR : r < R) (hh : 0 < h) :
    torusCouplingYhi r R h = Complex.exp (Complex.I * (Real.pi / 4)) *
      ((Real.sqrt ((-h + Real.sqrt (h ^ 2 + 3 * r ^ 2)) *
          (-r - 2 * R + 2 * Real.sqrt (r ^ 2 + r * R + R ^ 2))) / (Real.sqrt 3 * r) : ℝ) : ℂ) := by
  have hR := hr.trans hrR
  set d := Real.sqrt (r ^ 2 + r * R + R ^ 2)
  have hd_pos : 0 < d := Real.sqrt_pos.mpr (by positivity)
  have hd_sq : d ^ 2 = r ^ 2 + r * R + R ^ 2 := Real.sq_sqrt (by positivity)
  have hd0 := dist_torusHorizontalTrapezoid hr hrR h 0 true
  have hv0 := dist_torusVerticalRectangles (r := r) (R := R) hh 0
  have hN1 : triangleNormal (torusOuterVertex R h 0 true) (torusInnerVertex r h 1 true)
      (torusInnerVertex r h 0 true) ≠ 0 := by
    rw [triangleNormal_perm_BCA]
    simp only [(torusVertex_defs _ _ _ _).1,
      (torusVertex_defs _ _ _ _).2, torusDirX, torusDirY, ↓reduceIte, triangleNormal_vec3, ne_eq,
      vec3_eq_zero_iff]
    rintro ⟨_, _, hz⟩
    linarith [mul_pos (mul_pos hr (sub_pos.mpr hrR)) torusSqrt3_pos]
  have h2d : r + 2 * R ≤ 2 * d := by nlinarith [hd_sq, hd_pos, hr, hrR]
  have htan1 := tan_half_of_fac d (R - r) (r * Real.sqrt 3) (R - r)
    (-r - 2 * R + 2 * d) (r + 2 * R + 2 * d) (Real.sqrt 3 * r) hN1
    (by rw [dist_comm]; exact hd0.2.2.2.2) (by rw [dist_comm]; exact hd0.2.2.1)
    (by rw [dist_comm]; exact hd0.1) (by linear_combination -hd_sq + r ^ 2 * torusSq_sqrt3)
    (by linear_combination hd_sq - r ^ 2 * torusSq_sqrt3)
    (by linear_combination 4 * hd_sq - r ^ 2 * torusSq_sqrt3)
    (mul_pos (sub_pos.mpr hrR) (by positivity)) (div_nonneg (by linarith) (by positivity))
    (by positivity)
  have htan2 := tan_half_rect_horiz hr hh (rect_normal_ne hr hh) hv0.1 hv0.2.2.1 hd0.1
  have ht2 : 0 ≤ -h + Real.sqrt (h ^ 2 + 3 * r ^ 2) := by
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ h ^ 2 + 3 * r ^ 2),
      Real.sqrt_pos.mpr (by positivity : 0 < h ^ 2 + 3 * r ^ 2)]
  rw [(torusCoupling_defs r R h).2.2.1, edgeGeometricCoupling_def]
  exact geomCoupling_prod_sqrt (signedDihedralAngle_torusInnerHoriz hr hrR hh).2 htan1 htan2
    (by linarith) ht2 (by positivity)

/-- Exact closed-form formula for `torusCouplingYhe r R h` (Eq. 2238). -/
theorem torusCouplingYhe_eq {r R h : ℝ} (hr : 0 < r) (hrR : r < R) (hh : 0 < h) :
    torusCouplingYhe r R h = Complex.exp (Complex.I * (Real.pi / 4)) *
      ((Real.sqrt ((-h + Real.sqrt (h ^ 2 + 3 * R ^ 2)) *
          (2 * r + R + 2 * Real.sqrt (r ^ 2 + r * R + R ^ 2))) / (Real.sqrt 3 * R) : ℝ) : ℂ) := by
  have hR := hr.trans hrR
  set d := Real.sqrt (r ^ 2 + r * R + R ^ 2)
  have hd_pos : 0 < d := Real.sqrt_pos.mpr (by positivity)
  have hd_sq : d ^ 2 = r ^ 2 + r * R + R ^ 2 := Real.sq_sqrt (by positivity)
  have hd0 := dist_torusHorizontalTrapezoid hr hrR h 0 true
  have hv0 := dist_torusVerticalRectangles (r := r) (R := R) hh 0
  have hN1 := (horiz_normal_ne (sub_pos.mpr hrR) hR (h := h)).1
  have hN2 : triangleNormal (torusOuterVertex R h 0 false) (torusOuterVertex R h 0 true)
      (torusOuterVertex R h 1 true) ≠ 0 := rect_normal_ne hR hh
  have h2d : R + 2 * r < 2 * d := by nlinarith [hd_sq, hd_pos, hr, hrR]
  have htan1 := tan_half_of_fac (R - r) d (R * Real.sqrt 3) (R - r)
    (2 * r + R + 2 * d) (2 * d - R - 2 * r) (Real.sqrt 3 * R) hN1 hd0.2.2.1 hd0.2.2.2.1 hd0.2.1
    (by linear_combination -hd_sq + R ^ 2 * torusSq_sqrt3)
    (by linear_combination hd_sq - R ^ 2 * torusSq_sqrt3)
    (by linear_combination 4 * hd_sq - R ^ 2 * torusSq_sqrt3)
    (mul_pos (sub_pos.mpr hrR) (by linarith)) (by positivity) (by positivity)
  have htan2 := tan_half_rect_horiz hR hh hN2 hv0.2.1 hv0.2.2.2 hd0.2.1
  rw [EuclideanGeometry.angle_comm] at htan2
  have ht2 : 0 ≤ -h + Real.sqrt (h ^ 2 + 3 * R ^ 2) := by
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ h ^ 2 + 3 * R ^ 2),
      Real.sqrt_pos.mpr (by positivity : 0 < h ^ 2 + 3 * R ^ 2)]
  rw [(torusCoupling_defs r R h).2.2.2.2, edgeGeometricCoupling_def]
  exact geomCoupling_prod_sqrt (signedDihedralAngle_torusOuterHoriz hr hrR hh).2 htan1 htan2
    (by positivity) ht2 (by positivity)

/-- Geometric circle-pattern edge-weight assignment on `prismaticTorusGraph`. -/
noncomputable def prismaticTorusGeomWeight (r R h : ℝ) (e : E(prismaticTorusGraph)) : ℂ :=
  prismaticTorusEdgeWeight (torusCouplingY r R) (torusCouplingYhi r R h) (torusCouplingYhe r R h)
    (torusCouplingYvi r h) (torusCouplingYve R h) e

/-- Definitional unfolding of `prismaticTorusGeomWeight`. -/
theorem prismaticTorusGeomWeight_def (r R h : ℝ) :
    prismaticTorusGeomWeight r R h =
      prismaticTorusEdgeWeight (torusCouplingY r R) (torusCouplingYhi r R h)
        (torusCouplingYhe r R h) (torusCouplingYvi r h) (torusCouplingYve R h) := by rfl

/-- Pointwise evaluation of `prismaticTorusGeomWeight`. -/
@[simp, grind =] theorem prismaticTorusGeomWeight_apply (r R h : ℝ) (e : E(prismaticTorusGraph)) :
    prismaticTorusGeomWeight r R h e =
      prismaticTorusEdgeWeight (torusCouplingY r R) (torusCouplingYhi r R h)
        (torusCouplingYhe r R h) (torusCouplingYvi r h) (torusCouplingYve R h) e := by rfl

end Papers.arxiv_2409_11109
