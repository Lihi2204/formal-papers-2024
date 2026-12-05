module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. R. Musawi, S. H. Jafari, "Connectivity
   of $3$-distance graphs", arXiv:2403.06132v1, https://arxiv.org/abs/2403.06132v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_06132.SmallCycleProjection

import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Tactic.Linarith
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Three-Distance Neighborhoods $N_3(a)$ and $C_3$-Unicyclic Pattern Graphs $F_1, F_t$

Formalization under standard Lean axioms of $3$-distance neighborhoods $N_3(a)$ and the
parametric $C_3$-unicyclic pattern graphs $F_1$ and $F_t$ (together with their unicyclicity,
radius, and $3$-distance connectivity characterization) from S. R. Musawi and S. H. Jafari,
*Connectivity of $3$-distance graphs* (`arXiv:2403.06132v1`).

## Main declarations

- $3$-distance neighborhood $N_3(a)$: `distThreeSet`, `distThreeSet_def`,
  `mem_distThreeSet_iff`, `distThreeSet_eq_neighborSet_distGraph`.
- Pattern graph $F_1$: `c3F1Pairs`, `c3F1Graph`, `c3F1Graph_def`, `c3F1Graph_adj`,
  `c3F1Graph_isUnicyclic`, `distGraph_three_c3F1Graph_connected`, `c3F1Graph_rad`.
- Parametric pattern graph $F_t$: `C3FtVert`, `c3FtVertEquiv`, `card_c3FtVert`, `c3FtAdj`,
  `c3FtGraph`, `c3FtGraph_def`, `c3FtGraph_adj`, `c3FtProj`, `c3FtCoord`, `c3FtLeaf`,
  `c3FtDist`, `c3FtGraph_dist_eq`, `c3FtGraph_connected`, `c3FtGraph_isUnicyclic`,
  `distGraph_three_c3FtGraph_connected`, `distGraph_three_c3FtGraph_connected_iff`,
  `c3FtGraph_rad`.

## Source correspondence

Section 2 (`main.tex`, lines 507–539):
- $N_3(a)$ (line 507): `distThreeSet`, `distThreeSet_eq_neighborSet_distGraph`.
- `\label{the216}` (lines 510–539): `c3F1Graph`, `c3FtGraph`,
  `distGraph_three_c3FtGraph_connected_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_06132

open SimpleGraph

/-! ### 1. Three-Distance Neighborhoods $N_3(a)$ -/

section DistThreeNeighborhoods

/-- The $3$-distance neighborhood $N_3(a) = \{x \in V(G) : d_G(a, x) = 3\}$ of a vertex `a`.
Note that `G.dist a x = 3 ↔ G.edist a x = 3` unconditionally (even when `G` is disconnected). -/
def distThreeSet {V : Type*} (G : SimpleGraph V) (a : V) : Set V :=
  {x : V | G.dist a x = 3}

/-- Definitional expansion of `distThreeSet`. -/
theorem distThreeSet_def {V : Type*} (G : SimpleGraph V) (a : V) :
    distThreeSet G a = {x : V | G.dist a x = 3} := rfl

@[simp, grind =]
theorem mem_distThreeSet_iff {V : Type*} (G : SimpleGraph V) (a x : V) :
    x ∈ distThreeSet G a ↔ G.dist a x = 3 := Iff.rfl

/-- `distThreeSet G a` equals the neighbor set of `a` in `G.distGraph 3`. -/
theorem distThreeSet_eq_neighborSet_distGraph {V : Type*} (G : SimpleGraph V) (a : V) :
    distThreeSet G a = (G.distGraph 3).neighborSet a := by
  ext x
  simp only [mem_distThreeSet_iff, mem_neighborSet, distGraph_adj]
  refine ⟨fun h ↦ ⟨fun hax ↦ by subst hax; simp at h, ?_⟩, fun ⟨_, hed⟩ ↦ ?_⟩
  · by_cases htop : G.edist a x = ⊤
    · simp [SimpleGraph.dist, htop] at h
    · have hc := ENat.natCast_toNat htop
      change (G.dist a x : ℕ∞) = G.edist a x at hc
      rw [← hc, h]
  · simp [SimpleGraph.dist, hed]

end DistThreeNeighborhoods

/-! ### 2. Pattern Graphs $F_1$ and $F_t$ -/

section C3PatternGraphs

/-- Explicit generating edges of the $8$-vertex $C_3$ pattern graph $F_1$. -/
def c3F1Pairs : List (Fin 8 × Fin 8) :=
  [(0, 1), (1, 2), (2, 0), (0, 3), (3, 4), (1, 5), (5, 6), (1, 7)]

/-- Definitional expansion of `c3F1Pairs`. -/
theorem c3F1Pairs_def : c3F1Pairs =
    [(0, 1), (1, 2), (2, 0), (0, 3), (3, 4), (1, 5), (5, 6), (1, 7)] := rfl

/-- The $8$-vertex $C_3$-unicyclic pattern graph $F_1$. -/
def c3F1Graph : SimpleGraph (Fin 8) where
  Adj u v := pairAdjBool c3F1Pairs u v = true
  symm := ⟨fun u v h ↦ by
    rw [pairAdjBool_iff] at h ⊢
    rwa [Sym2.eq_swap]⟩
  loopless := ⟨fun u h ↦ by
    rw [pairAdjBool_iff] at h
    fin_cases u <;> simp_all [c3F1Pairs]⟩

/-- Definitional expansion of `c3F1Graph.Adj`. -/
theorem c3F1Graph_def {u v : Fin 8} :
    c3F1Graph.Adj u v ↔ pairAdjBool c3F1Pairs u v = true := Iff.rfl

@[simp, grind =]
theorem c3F1Graph_adj {u v : Fin 8} :
    c3F1Graph.Adj u v ↔ pairAdjBool c3F1Pairs u v = true := Iff.rfl

/-- Decidable adjacency instance for `c3F1Graph`. -/
instance instDecidableRelC3F1GraphAdj : DecidableRel c3F1Graph.Adj := fun u v ↦
  inferInstanceAs (Decidable (pairAdjBool c3F1Pairs u v = true))

/-- `c3F1Graph` is unicyclic. -/
theorem c3F1Graph_isUnicyclic : c3F1Graph.IsUnicyclic :=
  isUnicyclic_of_finDegBool (fun _ _ ↦ Iff.rfl)
    (connected_of_chainBool (fun _ _ h ↦ h) 0 [1, 2, 0, 3, 4, 3, 0, 1, 5, 6, 5, 1, 7]
      (by decide) (fun x ↦ by fin_cases x <;> decide))
    (by decide)

/-- The $3$-distance graph of `c3F1Graph` is connected. -/
theorem distGraph_three_c3F1Graph_connected : (c3F1Graph.distGraph 3).Connected :=
  fin_distGraph_three_connected_of_chainBool (fun _ _ ↦ Iff.rfl)
    0 [6, 2, 4, 1, 4, 2, 6, 7, 3, 5] (by decide) (fun x ↦ by fin_cases x <;> decide)

/-- Vertex type of the parametric $C_3$ pattern graph $F_t$ (`t : ℕ`), consisting of the
triangle $x_1, x_2, x_3$, path $a, b$ at $x_2$, $0$-indexed spine `.u 0, …, .u (t + 1)` at $x_1$
(at distances $1, \dots, t + 2$ from $x_1$), and pendant leaf `c` attached to `.u ⟨t - 1, _⟩`
(at distance $t$ from $x_1$, or attached directly to $x_1$ when $t = 0$). -/
inductive C3FtVert (t : ℕ) : Type
  | x1 | x2 | x3 | a | b | c | u (i : Fin (t + 2))
  deriving DecidableEq

/-- Nonempty instance on `C3FtVert t`. -/
instance instNonemptyC3FtVert (t : ℕ) : Nonempty (C3FtVert t) := ⟨.x1⟩

/-- Nontriviality instance on `C3FtVert t`. -/
instance instNontrivialC3FtVert (t : ℕ) : Nontrivial (C3FtVert t) := ⟨⟨.x1, .x2, nofun⟩⟩

/-- Canonical equivalence `C3FtVert t ≃ Fin (t + 2) ⊕ Fin 6`. -/
def c3FtVertEquiv (t : ℕ) : C3FtVert t ≃ Fin (t + 2) ⊕ Fin 6 where
  toFun
    | .u i => .inl i | .x1 => .inr 0 | .x2 => .inr 1 | .x3 => .inr 2
    | .a => .inr 3 | .b => .inr 4 | .c => .inr 5
  invFun
    | .inl i => .u i | .inr 0 => .x1 | .inr 1 => .x2 | .inr 2 => .x3
    | .inr 3 => .a | .inr 4 => .b | .inr 5 => .c
  left_inv x := by cases x <;> rfl
  right_inv y := by
    rcases y with i | j
    · rfl
    · fin_cases j <;> rfl

/-- Finite type instance on `C3FtVert t`. -/
instance instFintypeC3FtVert (t : ℕ) : Fintype (C3FtVert t) :=
  Fintype.ofEquiv _ (c3FtVertEquiv t).symm

@[simp]
theorem card_c3FtVert (t : ℕ) : Fintype.card (C3FtVert t) = t + 8 := by
  rw [Fintype.card_congr (c3FtVertEquiv t), Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]

/-- Underlying symmetric irreflexive adjacency relation of $F_t$. -/
def c3FtAdj (t : ℕ) : C3FtVert t → C3FtVert t → Prop
  | .x1, .x2 | .x2, .x1 | .x2, .x3 | .x3, .x2 | .x3, .x1 | .x1, .x3 => True
  | .x2, .a | .a, .x2 | .a, .b | .b, .a => True
  | .x1, .u i | .u i, .x1 => i.1 = 0
  | .u i, .u j => i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
  | .c, .x1 | .x1, .c => t = 0
  | .c, .u i | .u i, .c => 1 ≤ t ∧ i.1 + 1 = t
  | _, _ => False

/-- Decidable adjacency relation for `c3FtAdj t`. -/
instance instDecidableRelC3FtAdj (t : ℕ) : DecidableRel (c3FtAdj t) := fun x y ↦ by
  cases x <;> cases y <;> unfold c3FtAdj <;> infer_instance

/-- The parametric $C_3$-unicyclic pattern graph $F_t$ (`t : ℕ`). -/
def c3FtGraph (t : ℕ) : SimpleGraph (C3FtVert t) where
  Adj := c3FtAdj t
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> simp only [c3FtAdj, or_comm] at h ⊢ <;> exact h⟩
  loopless := ⟨fun x h ↦ by cases x <;> simp only [c3FtAdj] at h; omega⟩

/-- Definitional expansion of `c3FtGraph`. -/
theorem c3FtGraph_def (t : ℕ) : (c3FtGraph t).Adj = c3FtAdj t := rfl

@[simp, grind =]
theorem c3FtGraph_adj {t : ℕ} {x y : C3FtVert t} :
    (c3FtGraph t).Adj x y ↔ c3FtAdj t x y := Iff.rfl

/-- Decidable adjacency instance for `c3FtGraph t`. -/
instance instDecidableRelC3FtGraphAdj (t : ℕ) : DecidableRel (c3FtGraph t).Adj :=
  instDecidableRelC3FtAdj t

/-- Adjacency `x1 ~ x2` in `c3FtAdj t`. -/
@[simp] theorem c3FtAdj_x1_x2 (t : ℕ) : c3FtAdj t .x1 .x2 := trivial
/-- Adjacency `x2 ~ x1` in `c3FtAdj t`. -/
@[simp] theorem c3FtAdj_x2_x1 (t : ℕ) : c3FtAdj t .x2 .x1 := trivial
/-- Adjacency `x2 ~ x3` in `c3FtAdj t`. -/
@[simp] theorem c3FtAdj_x2_x3 (t : ℕ) : c3FtAdj t .x2 .x3 := trivial
/-- Adjacency `x3 ~ x2` in `c3FtAdj t`. -/
@[simp] theorem c3FtAdj_x3_x2 (t : ℕ) : c3FtAdj t .x3 .x2 := trivial
/-- Adjacency `x3 ~ x1` in `c3FtAdj t`. -/
@[simp] theorem c3FtAdj_x3_x1 (t : ℕ) : c3FtAdj t .x3 .x1 := trivial
/-- Adjacency `x1 ~ x3` in `c3FtAdj t`. -/
@[simp] theorem c3FtAdj_x1_x3 (t : ℕ) : c3FtAdj t .x1 .x3 := trivial
/-- Adjacency `x2 ~ a` in `c3FtAdj t`. -/
@[simp] theorem c3FtAdj_x2_a (t : ℕ) : c3FtAdj t .x2 .a := trivial
/-- Adjacency `a ~ x2` in `c3FtAdj t`. -/
@[simp] theorem c3FtAdj_a_x2 (t : ℕ) : c3FtAdj t .a .x2 := trivial
/-- Adjacency `a ~ b` in `c3FtAdj t`. -/
@[simp] theorem c3FtAdj_a_b (t : ℕ) : c3FtAdj t .a .b := trivial
/-- Adjacency `b ~ a` in `c3FtAdj t`. -/
@[simp] theorem c3FtAdj_b_a (t : ℕ) : c3FtAdj t .b .a := trivial
/-- Adjacency `x1 ~ u i` in `c3FtAdj t`. -/
@[simp, grind =] theorem c3FtAdj_x1_u {t : ℕ} (i : Fin (t + 2)) :
    c3FtAdj t .x1 (.u i) ↔ i.1 = 0 := Iff.rfl
/-- Adjacency `u i ~ x1` in `c3FtAdj t`. -/
@[simp, grind =] theorem c3FtAdj_u_x1 {t : ℕ} (i : Fin (t + 2)) :
    c3FtAdj t (.u i) .x1 ↔ i.1 = 0 := Iff.rfl
/-- Adjacency `u i ~ u j` in `c3FtAdj t`. -/
@[simp, grind =] theorem c3FtAdj_u_u {t : ℕ} (i j : Fin (t + 2)) :
    c3FtAdj t (.u i) (.u j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 := Iff.rfl
/-- Adjacency `c ~ x1` in `c3FtAdj t`. -/
@[simp, grind =] theorem c3FtAdj_c_x1 (t : ℕ) : c3FtAdj t .c .x1 ↔ t = 0 := Iff.rfl
/-- Adjacency `x1 ~ c` in `c3FtAdj t`. -/
@[simp, grind =] theorem c3FtAdj_x1_c (t : ℕ) : c3FtAdj t .x1 .c ↔ t = 0 := Iff.rfl
/-- Adjacency `c ~ u i` in `c3FtAdj t`. -/
@[simp, grind =] theorem c3FtAdj_c_u {t : ℕ} (i : Fin (t + 2)) :
    c3FtAdj t .c (.u i) ↔ 1 ≤ t ∧ i.1 + 1 = t := Iff.rfl
/-- Adjacency `u i ~ c` in `c3FtAdj t`. -/
@[simp, grind =] theorem c3FtAdj_u_c {t : ℕ} (i : Fin (t + 2)) :
    c3FtAdj t (.u i) .c ↔ 1 ≤ t ∧ i.1 + 1 = t := Iff.rfl

/-- Characterization of `c3FtAdj t x y` as explicit constructor pairs. -/
theorem c3FtAdj_iff {t : ℕ} {x y : C3FtVert t} :
    c3FtAdj t x y ↔
      (x = .x1 ∧ y = .x2) ∨ (x = .x2 ∧ y = .x1) ∨
      (x = .x2 ∧ y = .x3) ∨ (x = .x3 ∧ y = .x2) ∨
      (x = .x3 ∧ y = .x1) ∨ (x = .x1 ∧ y = .x3) ∨
      (x = .x2 ∧ y = .a) ∨ (x = .a ∧ y = .x2) ∨
      (x = .a ∧ y = .b) ∨ (x = .b ∧ y = .a) ∨
      (∃ i : Fin (t + 2), i.1 = 0 ∧ ((x = .x1 ∧ y = .u i) ∨ (x = .u i ∧ y = .x1))) ∨
      (∃ i j : Fin (t + 2), (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) ∧ x = .u i ∧ y = .u j) ∨
      (t = 0 ∧ ((x = .c ∧ y = .x1) ∨ (x = .x1 ∧ y = .c))) ∨
      (∃ i : Fin (t + 2), 1 ≤ t ∧ i.1 + 1 = t ∧ ((x = .c ∧ y = .u i) ∨ (x = .u i ∧ y = .c))) := by
  cases x <;> cases y <;> simp [c3FtAdj]

/-- Fiber index (`0` on $x_1$-tree, `1` on $x_2$-tree, `2` on $x_3$). -/
def c3FtProj {t : ℕ} : C3FtVert t → Fin 3
  | .x1 | .u _ | .c => 0 | .x2 | .a | .b => 1 | .x3 => 2

/-- Projection of `x1`. -/
@[simp, grind =] theorem c3FtProj_x1 {t : ℕ} : c3FtProj (.x1 : C3FtVert t) = 0 := rfl
/-- Projection of `x2`. -/
@[simp, grind =] theorem c3FtProj_x2 {t : ℕ} : c3FtProj (.x2 : C3FtVert t) = 1 := rfl
/-- Projection of `x3`. -/
@[simp, grind =] theorem c3FtProj_x3 {t : ℕ} : c3FtProj (.x3 : C3FtVert t) = 2 := rfl
/-- Projection of `a`. -/
@[simp, grind =] theorem c3FtProj_a {t : ℕ} : c3FtProj (.a : C3FtVert t) = 1 := rfl
/-- Projection of `b`. -/
@[simp, grind =] theorem c3FtProj_b {t : ℕ} : c3FtProj (.b : C3FtVert t) = 1 := rfl
/-- Projection of `c`. -/
@[simp, grind =] theorem c3FtProj_c {t : ℕ} : c3FtProj (.c : C3FtVert t) = 0 := rfl
/-- Projection of `u i`. -/
@[simp, grind =] theorem c3FtProj_u {t : ℕ} (i : Fin (t + 2)) : c3FtProj (.u i) = 0 := rfl

/-- Coordinate along each projection fiber (`c` projected onto its attachment coordinate `t`). -/
def c3FtCoord {t : ℕ} : C3FtVert t → ℕ
  | .x1 | .x2 | .x3 => 0 | .a => 1 | .b => 2 | .u i => i.1 + 1 | .c => t

/-- Coordinate of `x1`. -/
@[simp, grind =] theorem c3FtCoord_x1 {t : ℕ} : c3FtCoord (.x1 : C3FtVert t) = 0 := rfl
/-- Coordinate of `x2`. -/
@[simp, grind =] theorem c3FtCoord_x2 {t : ℕ} : c3FtCoord (.x2 : C3FtVert t) = 0 := rfl
/-- Coordinate of `x3`. -/
@[simp, grind =] theorem c3FtCoord_x3 {t : ℕ} : c3FtCoord (.x3 : C3FtVert t) = 0 := rfl
/-- Coordinate of `a`. -/
@[simp, grind =] theorem c3FtCoord_a {t : ℕ} : c3FtCoord (.a : C3FtVert t) = 1 := rfl
/-- Coordinate of `b`. -/
@[simp, grind =] theorem c3FtCoord_b {t : ℕ} : c3FtCoord (.b : C3FtVert t) = 2 := rfl
/-- Coordinate of `c`. -/
@[simp, grind =] theorem c3FtCoord_c {t : ℕ} : c3FtCoord (.c : C3FtVert t) = t := rfl
/-- Coordinate of `u i`. -/
@[simp, grind =] theorem c3FtCoord_u {t : ℕ} (i : Fin (t + 2)) : c3FtCoord (.u i) = i.1 + 1 := rfl

/-- Pendant offset (`1` for `c`, `0` otherwise). -/
def c3FtLeaf {t : ℕ} : C3FtVert t → ℕ
  | .c => 1 | _ => 0

/-- Leaf offset of `x1`. -/
@[simp, grind =] theorem c3FtLeaf_x1 {t : ℕ} : c3FtLeaf (.x1 : C3FtVert t) = 0 := rfl
/-- Leaf offset of `x2`. -/
@[simp, grind =] theorem c3FtLeaf_x2 {t : ℕ} : c3FtLeaf (.x2 : C3FtVert t) = 0 := rfl
/-- Leaf offset of `x3`. -/
@[simp, grind =] theorem c3FtLeaf_x3 {t : ℕ} : c3FtLeaf (.x3 : C3FtVert t) = 0 := rfl
/-- Leaf offset of `a`. -/
@[simp, grind =] theorem c3FtLeaf_a {t : ℕ} : c3FtLeaf (.a : C3FtVert t) = 0 := rfl
/-- Leaf offset of `b`. -/
@[simp, grind =] theorem c3FtLeaf_b {t : ℕ} : c3FtLeaf (.b : C3FtVert t) = 0 := rfl
/-- Leaf offset of `c`. -/
@[simp, grind =] theorem c3FtLeaf_c {t : ℕ} : c3FtLeaf (.c : C3FtVert t) = 1 := rfl
/-- Leaf offset of `u i`. -/
@[simp, grind =] theorem c3FtLeaf_u {t : ℕ} (i : Fin (t + 2)) : c3FtLeaf (.u i) = 0 := rfl

/-- Closed-form distance function on `C3FtVert t`. -/
def c3FtDist {t : ℕ} (x y : C3FtVert t) : ℕ :=
  if x = y then 0
  else if c3FtProj x = c3FtProj y then
    c3FtLeaf x + c3FtLeaf y + ((c3FtCoord x : ℤ) - c3FtCoord y).natAbs
  else c3FtCoord x + c3FtLeaf x + 1 + c3FtCoord y + c3FtLeaf y

private lemma c3FtGraph_walk_to_x1 {t : ℕ} :
    ∀ x : C3FtVert t, ∃ w : (c3FtGraph t).Walk x .x1,
      w.length = (if c3FtProj x = 0 then c3FtCoord x + c3FtLeaf x
        else c3FtCoord x + c3FtLeaf x + 1) := by
  intro x
  cases x with
  | x1 => exact ⟨Walk.nil, rfl⟩
  | x2 => exact ⟨(by simp [c3FtAdj] : (c3FtGraph t).Adj .x2 .x1).toWalk, rfl⟩
  | x3 => exact ⟨(by simp [c3FtAdj] : (c3FtGraph t).Adj .x3 .x1).toWalk, rfl⟩
  | a =>
    refine ⟨Walk.cons (by simp [c3FtAdj] : (c3FtGraph t).Adj .a .x2)
      (by simp [c3FtAdj] : (c3FtGraph t).Adj .x2 .x1).toWalk, rfl⟩
  | b =>
    refine ⟨Walk.cons (by simp [c3FtAdj] : (c3FtGraph t).Adj .b .a)
      (Walk.cons (by simp [c3FtAdj] : (c3FtGraph t).Adj .a .x2)
        (by simp [c3FtAdj] : (c3FtGraph t).Adj .x2 .x1).toWalk), rfl⟩
  | c =>
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · exact ⟨(show (c3FtGraph 0).Adj .c .x1 by simp [c3FtAdj]).toWalk, rfl⟩
    · have hu : (c3FtGraph t).Adj .c (.u ⟨t - 1, by omega⟩) := by simp [c3FtAdj]; omega
      suffices ∀ k : ℕ, (hk : k < t + 2) →
          ∃ w : (c3FtGraph t).Walk (.u ⟨k, hk⟩) .x1, w.length = k + 1 by
        obtain ⟨w, hw⟩ := this (t - 1) (by omega)
        refine ⟨Walk.cons hu w, by simp [c3FtProj, c3FtCoord, c3FtLeaf, hw]; omega⟩
      intro k; induction k with
      | zero =>
        intro hk
        exact ⟨(show (c3FtGraph t).Adj (.u ⟨0, hk⟩) .x1 by simp [c3FtAdj]).toWalk, rfl⟩
      | succ k ih =>
        intro hk; obtain ⟨w, hw⟩ := ih (by omega)
        have hstep : (c3FtGraph t).Adj (.u ⟨k + 1, hk⟩) (.u ⟨k, by omega⟩) := by simp [c3FtAdj]
        exact ⟨Walk.cons hstep w, by simp [hw]⟩
  | u i =>
    rcases i with ⟨k, hk⟩
    suffices ∀ m : ℕ, (hm : m < t + 2) →
        ∃ w : (c3FtGraph t).Walk (.u ⟨m, hm⟩) .x1, w.length = m + 1 by
      obtain ⟨w, hw⟩ := this k hk
      exact ⟨w, by simpa [c3FtProj, c3FtCoord, c3FtLeaf] using hw⟩
    intro m; induction m with
    | zero =>
      intro hm
      exact ⟨(show (c3FtGraph t).Adj (.u ⟨0, hm⟩) .x1 by simp [c3FtAdj]).toWalk, rfl⟩
    | succ m ih =>
      intro hm; obtain ⟨w, hw⟩ := ih (by omega)
      have hstep : (c3FtGraph t).Adj (.u ⟨m + 1, hm⟩) (.u ⟨m, by omega⟩) := by simp [c3FtAdj]
      exact ⟨Walk.cons hstep w, by simp [hw]⟩

private lemma c3FtGraph_walk_u_le {t : ℕ} (a' b' : ℕ) (ha : a' < t + 2) (hb : b' < t + 2)
    (hab : a' ≤ b') :
    ∃ w : (c3FtGraph t).Walk (.u ⟨a', ha⟩) (.u ⟨b', hb⟩), w.length = b' - a' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction k with
  | zero => exact ⟨Walk.nil, by simp⟩
  | succ k ih =>
    obtain ⟨w, hw⟩ := ih (by omega)
    have hadj : (c3FtGraph t).Adj (.u ⟨a' + k, by omega⟩) (.u ⟨a' + k + 1, hb⟩) := by
      simp [c3FtAdj]
    exact ⟨w.concat hadj, by rw [Walk.length_concat, hw]; omega⟩

private lemma c3FtGraph_exists_walk_eq_dist {t : ℕ} (x y : C3FtVert t) :
    ∃ w : (c3FtGraph t).Walk x y, w.length = c3FtDist x y := by
  have sym : ∀ a' b' : C3FtVert t, c3FtDist a' b' = c3FtDist b' a' := fun a' b' ↦ by
    dsimp only [c3FtDist]
    split_ifs <;> try omega
    all_goals (exfalso; subst_vars; contradiction)
  by_cases hxy : x = y
  · subst hxy; exact ⟨Walk.nil, by simp [c3FtDist]⟩
  by_cases hp : c3FtProj x = c3FtProj y
  · have walk_fiber0 : ∀ {p q : C3FtVert t}, c3FtProj p = 0 → c3FtProj q = 0 → p ≠ q →
        ∃ w : (c3FtGraph t).Walk p q, w.length = c3FtDist p q := by
      suffices ∀ {p q : C3FtVert t}, c3FtProj p = 0 → c3FtProj q = 0 → p ≠ q →
          c3FtCoord p ≤ c3FtCoord q →
          ∃ w : (c3FtGraph t).Walk p q, w.length = c3FtDist p q by
        intro p q hp0 hq0 hpq
        rcases le_total (c3FtCoord p) (c3FtCoord q) with hle | hle
        · exact this hp0 hq0 hpq hle
        · obtain ⟨w, hw⟩ := this hq0 hp0 (Ne.symm hpq) hle
          exact ⟨w.reverse, by rw [Walk.length_reverse, hw, sym]⟩
      intro p q hp0 hq0 hpq hle
      have hx1_u : ∀ m : ℕ, (hm : m < t + 2) →
          ∃ w : (c3FtGraph t).Walk .x1 (.u ⟨m, hm⟩), w.length = m + 1 := fun m hm ↦ by
        obtain ⟨w, hw⟩ := c3FtGraph_walk_u_le 0 m (by omega) hm (Nat.zero_le _)
        have h0 : (c3FtGraph t).Adj .x1 (.u ⟨0, by omega⟩) := by simp [c3FtAdj]
        refine ⟨Walk.cons h0 w, ?_⟩
        rw [Walk.length_cons, hw]; omega
      cases p with
      | x1 =>
        cases q with
        | x1 => exact absurd rfl hpq
        | x2 | x3 | a | b => simp [c3FtProj] at hq0
        | u i =>
          obtain ⟨w, hw⟩ := hx1_u i.1 i.2
          refine ⟨w, by rw [hw]; simp [c3FtDist, c3FtProj, c3FtCoord, c3FtLeaf]; omega⟩
        | c =>
          rcases Nat.eq_zero_or_pos t with rfl | ht
          · exact ⟨(show (c3FtGraph 0).Adj .x1 .c by simp [c3FtAdj]).toWalk,
              by simp [c3FtDist, c3FtProj, c3FtCoord, c3FtLeaf]⟩
          · obtain ⟨w, hw⟩ := hx1_u (t - 1) (by omega)
            have huc : (c3FtGraph t).Adj (.u ⟨t - 1, by omega⟩) .c := by simp [c3FtAdj]; omega
            refine ⟨w.concat huc, ?_⟩
            rw [Walk.length_concat, hw]
            simp [c3FtDist, c3FtProj, c3FtCoord, c3FtLeaf]; omega
      | x2 | x3 | a | b => simp [c3FtProj] at hp0
      | u i =>
        cases q with
        | x1 => simp [c3FtCoord] at hle
        | x2 | x3 | a | b => simp [c3FtProj] at hq0
        | u j =>
          simp only [c3FtCoord] at hle
          obtain ⟨w, hw⟩ := c3FtGraph_walk_u_le i.1 j.1 i.2 j.2 (by omega)
          refine ⟨w, ?_⟩
          rw [hw]; dsimp only [c3FtDist]
          split_ifs with h1 h2
          · exact absurd h1 hpq
          · dsimp [c3FtCoord, c3FtLeaf]; omega
          · exact absurd rfl h2
        | c =>
          simp only [c3FtCoord] at hle
          have ht : 1 ≤ t := by omega
          obtain ⟨w, hw⟩ := c3FtGraph_walk_u_le i.1 (t - 1) i.2 (by omega) (by omega)
          have huc : (c3FtGraph t).Adj (.u ⟨t - 1, by omega⟩) .c := by simp [c3FtAdj]; omega
          refine ⟨w.concat huc, ?_⟩
          rw [Walk.length_concat, hw]
          simp [c3FtDist, c3FtProj, c3FtCoord, c3FtLeaf]; omega
      | c =>
        cases q with
        | x1 =>
          simp only [c3FtCoord] at hle
          rcases Nat.eq_zero_or_pos t with rfl | ht
          · exact ⟨(show (c3FtGraph 0).Adj .c .x1 by simp [c3FtAdj]).toWalk,
              by simp [c3FtDist, c3FtProj, c3FtCoord, c3FtLeaf]⟩
          · omega
        | x2 | x3 | a | b => simp [c3FtProj] at hq0
        | u j =>
          simp only [c3FtCoord] at hle
          rcases Nat.eq_zero_or_pos t with rfl | ht
          · obtain ⟨w, hw⟩ := hx1_u j.1 j.2
            refine ⟨Walk.cons (by simp [c3FtAdj] : (c3FtGraph 0).Adj .c .x1) w, ?_⟩
            rw [Walk.length_cons, hw]
            simp [c3FtDist, c3FtProj, c3FtCoord, c3FtLeaf]; omega
          · have hcu : (c3FtGraph t).Adj .c (.u ⟨t - 1, by omega⟩) := by simp [c3FtAdj]; omega
            obtain ⟨w, hw⟩ := c3FtGraph_walk_u_le (t - 1) j.1 (by omega) j.2 (by omega)
            refine ⟨Walk.cons hcu w, ?_⟩
            rw [Walk.length_cons, hw]
            simp [c3FtDist, c3FtProj, c3FtCoord, c3FtLeaf]; omega
        | c => exact absurd rfl hpq
    by_cases hx0 : c3FtProj x = 0
    · exact walk_fiber0 hx0 (hx0 ▸ hp.symm) hxy
    · cases x <;> cases y <;> simp [c3FtProj] at hp hx0 <;> try exact absurd rfl hxy
      · exact ⟨(by simp [c3FtAdj] : (c3FtGraph t).Adj .x2 .a).toWalk,
          by simp [c3FtDist, c3FtProj, c3FtCoord, c3FtLeaf]⟩
      · refine ⟨Walk.cons (by simp [c3FtAdj] : (c3FtGraph t).Adj .x2 .a)
          (by simp [c3FtAdj] : (c3FtGraph t).Adj .a .b).toWalk,
          by simp [c3FtDist, c3FtProj, c3FtCoord, c3FtLeaf]⟩
      · exact ⟨(by simp [c3FtAdj] : (c3FtGraph t).Adj .a .x2).toWalk,
          by simp [c3FtDist, c3FtProj, c3FtCoord, c3FtLeaf]⟩
      · exact ⟨(by simp [c3FtAdj] : (c3FtGraph t).Adj .a .b).toWalk,
          by simp [c3FtDist, c3FtProj, c3FtCoord, c3FtLeaf]⟩
      · refine ⟨Walk.cons (by simp [c3FtAdj] : (c3FtGraph t).Adj .b .a)
          (by simp [c3FtAdj] : (c3FtGraph t).Adj .a .x2).toWalk,
          by simp [c3FtDist, c3FtProj, c3FtCoord, c3FtLeaf]⟩
      · exact ⟨(by simp [c3FtAdj] : (c3FtGraph t).Adj .b .a).toWalk,
          by simp [c3FtDist, c3FtProj, c3FtCoord, c3FtLeaf]⟩
  · have walk_to_root : ∀ z : C3FtVert t, ∃ r : C3FtVert t, c3FtProj r = c3FtProj z ∧
        (r = .x1 ∨ r = .x2 ∨ r = .x3) ∧
        ∃ w : (c3FtGraph t).Walk z r, w.length = c3FtCoord z + c3FtLeaf z := by
      intro z
      cases hz : z with
      | x1 => exact ⟨.x1, rfl, Or.inl rfl, Walk.nil, rfl⟩
      | x2 => exact ⟨.x2, rfl, Or.inr (Or.inl rfl), Walk.nil, rfl⟩
      | x3 => exact ⟨.x3, rfl, Or.inr (Or.inr rfl), Walk.nil, rfl⟩
      | a =>
        exact ⟨.x2, rfl, Or.inr (Or.inl rfl),
          (by simp [c3FtAdj] : (c3FtGraph t).Adj .a .x2).toWalk, rfl⟩
      | b =>
        exact ⟨.x2, rfl, Or.inr (Or.inl rfl),
          Walk.cons (by simp [c3FtAdj] : (c3FtGraph t).Adj .b .a)
            (by simp [c3FtAdj] : (c3FtGraph t).Adj .a .x2).toWalk, rfl⟩
      | u i =>
        obtain ⟨w, hw⟩ := c3FtGraph_walk_to_x1 (.u i)
        exact ⟨.x1, rfl, Or.inl rfl, w, by simpa [c3FtProj, c3FtCoord, c3FtLeaf] using hw⟩
      | c =>
        obtain ⟨w, hw⟩ := c3FtGraph_walk_to_x1 (.c : C3FtVert t)
        exact ⟨.x1, rfl, Or.inl rfl, w, by simpa [c3FtProj, c3FtCoord, c3FtLeaf] using hw⟩
    obtain ⟨rx, hrx_p, hrx_cyc, wx, hwx⟩ := walk_to_root x
    obtain ⟨ry, hry_p, hry_cyc, wy, hwy⟩ := walk_to_root y
    have hrxry : rx ≠ ry := fun h ↦ hp (by rw [← hrx_p, h, hry_p])
    have hadj_r : (c3FtGraph t).Adj rx ry := by
      rcases hrx_cyc with rfl | rfl | rfl <;> rcases hry_cyc with rfl | rfl | rfl <;>
        first | exact absurd rfl hrxry | simp [c3FtAdj]
    refine ⟨(wx.concat hadj_r).append wy.reverse, ?_⟩
    rw [Walk.length_append, Walk.length_concat, Walk.length_reverse, hwx, hwy]
    simp only [c3FtDist, hxy, hp, ↓reduceIte]; omega

private lemma c3FtDist_adj_le {t : ℕ} (u x y : C3FtVert t) (hadj : (c3FtGraph t).Adj x y) :
    c3FtDist u y ≤ c3FtDist u x + 1 := by
  have step_le : ∀ {a' b' : C3FtVert t}, c3FtAdj t a' b' →
      c3FtDist u b' ≤ c3FtDist u a' + 1 := by
    intro a' b' hab
    cases a' <;> cases b' <;> simp only [c3FtAdj] at hab
    all_goals
      cases u <;> simp only [c3FtDist, c3FtProj, c3FtCoord, c3FtLeaf,
          C3FtVert.u.injEq, Fin.ext_iff, reduceCtorEq, ↓reduceIte] <;>
        (try split_ifs) <;> omega
  exact step_le hadj

private lemma c3FtDist_le_walk_length {t : ℕ} {x y : C3FtVert t} (w : (c3FtGraph t).Walk x y) :
    c3FtDist x y ≤ w.length := by
  suffices ∀ {a' b' : C3FtVert t} (p : (c3FtGraph t).Walk a' b'),
      c3FtDist x b' ≤ c3FtDist x a' + p.length by
    simpa [c3FtDist] using this w
  intro a' b' p; induction p with
  | nil => simp
  | @cons a' a'' b' hadj _ ih =>
    have hstep := c3FtDist_adj_le x a' a'' hadj
    rw [Walk.length_cons]; omega

/-- Exact closed-form distance on `c3FtGraph t`. -/
theorem c3FtGraph_dist_eq {t : ℕ} (x y : C3FtVert t) :
    (c3FtGraph t).dist x y = c3FtDist x y := by
  obtain ⟨w, hw⟩ := c3FtGraph_exists_walk_eq_dist x y
  refine le_antisymm ((c3FtGraph t).dist_le w |>.trans_eq hw) ?_
  obtain ⟨q, hq⟩ := Reachable.exists_walk_length_eq_dist ⟨w⟩
  exact (c3FtDist_le_walk_length q).trans_eq hq

/-- `c3FtGraph t` is connected for every `t : ℕ`. -/
theorem c3FtGraph_connected (t : ℕ) : (c3FtGraph t).Connected :=
  ⟨fun x y ↦ ⟨(c3FtGraph_exists_walk_eq_dist x y).choose⟩⟩

private def c3FtTreeHeight {t : ℕ} : C3FtVert t → ℕ
  | .x2 => 0
  | .x3 | .a => 1
  | .x1 | .b => 2
  | .u i => i.1 + 3
  | .c => if t = 0 then 3 else t + 3

/-- `c3FtGraph t` is unicyclic for every `t : ℕ`. -/
theorem c3FtGraph_isUnicyclic (t : ℕ) : (c3FtGraph t).IsUnicyclic := by
  classical
  let e₀ : Sym2 (C3FtVert t) := s(.x1, .x2)
  let T : SimpleGraph (C3FtVert t) := (c3FtGraph t).deleteEdges {e₀}
  have hT_adj : ∀ u v : C3FtVert t, T.Adj u v ↔ c3FtAdj t u v ∧ s(u, v) ≠ e₀ :=
    fun u v ↦ by simp [T, e₀]
  have hAcyc : T.IsAcyclic := by
    have parent_eq : ∀ v x : C3FtVert t, T.Adj v x →
        c3FtTreeHeight x ≤ c3FtTreeHeight v →
        x = match v with
          | .x2 => .x2
          | .x3 | .a => .x2
          | .x1 => .x3
          | .b => .a
          | .u i => if h : i.1 = 0 then .x1 else .u ⟨i.1 - 1, by omega⟩
          | .c => if h : t = 0 then .x1 else .u ⟨t - 1, by omega⟩ := by
      intro v x hvx hx
      rw [hT_adj] at hvx
      rcases hvx with ⟨hvx1, hvx2⟩
      have he₀_12 : s((.x1 : C3FtVert t), .x2) = e₀ := rfl
      have he₀_21 : s((.x2 : C3FtVert t), .x1) = e₀ := Sym2.eq_swap
      cases v with
      | x2 =>
        cases x with
        | x1 => exact False.elim (hvx2 he₀_21)
        | x3 | a => dsimp only [c3FtTreeHeight] at hx; omega
        | _ => exact False.elim hvx1
      | x3 =>
        cases x with
        | x2 => rfl
        | x1 => dsimp only [c3FtTreeHeight] at hx; omega
        | _ => exact False.elim hvx1
      | a =>
        cases x with
        | x2 => rfl
        | b => dsimp only [c3FtTreeHeight] at hx; omega
        | _ => exact False.elim hvx1
      | x1 =>
        cases x with
        | x2 => exact False.elim (hvx2 he₀_12)
        | x3 => rfl
        | u i => dsimp only [c3FtTreeHeight] at hx; omega
        | c => dsimp only [c3FtTreeHeight] at hx; split_ifs at hx <;> omega
        | _ => exact False.elim hvx1
      | b =>
        cases x with
        | a => rfl
        | _ => exact False.elim hvx1
      | c =>
        cases x with
        | x1 =>
          dsimp only [c3FtAdj, c3FtTreeHeight] at hvx1 hx ⊢
          simp only [hvx1, ↓reduceDIte]
        | u i =>
          dsimp only [c3FtAdj, c3FtTreeHeight] at hvx1 hx ⊢
          have ht0 : t ≠ 0 := by omega
          simp only [ht0, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp; omega
        | _ => exact False.elim hvx1
      | u i =>
        cases x with
        | x1 =>
          dsimp only [c3FtAdj, c3FtTreeHeight] at hvx1 hx ⊢
          simp only [hvx1, ↓reduceDIte]
        | c =>
          dsimp only [c3FtAdj, c3FtTreeHeight] at hvx1 hx ⊢
          have ht0 : t ≠ 0 := by omega
          simp only [ht0, ↓reduceIte] at hx; omega
        | u j =>
          dsimp only [c3FtAdj, c3FtTreeHeight] at hvx1 hx ⊢
          have hi0 : i.1 ≠ 0 := by omega
          simp only [hi0, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp; omega
        | _ => exact False.elim hvx1
    refine SimpleGraph.isAcyclic_of_forall_adj_le_eq (c3FtTreeHeight (t := t)) ?_
    intro v u w hvu hvw hu hv
    exact (parent_eq v u hvu hu).trans (parent_eq v w hvw hv).symm
  have hConnT : T.Connected := by
    have reach_x2 : ∀ v : C3FtVert t, T.Reachable v .x2 := by
      intro v
      have hx3 : T.Adj .x3 .x2 := (hT_adj .x3 .x2).mpr ⟨by simp [c3FtAdj], by simp [e₀]⟩
      have ha : T.Adj .a .x2 := (hT_adj .a .x2).mpr ⟨by simp [c3FtAdj], by simp [e₀]⟩
      have hx1 : T.Adj .x1 .x3 := (hT_adj .x1 .x3).mpr ⟨by simp [c3FtAdj], by simp [e₀]⟩
      have hb : T.Adj .b .a := (hT_adj .b .a).mpr ⟨by simp [c3FtAdj], by simp [e₀]⟩
      have hxu : ∀ k : ℕ, (hk : k < t + 2) → T.Reachable (.u ⟨k, hk⟩) .x1 := by
        intro k; induction k with
        | zero =>
          intro hk
          exact ((hT_adj (.u ⟨0, hk⟩) .x1).mpr ⟨by simp [c3FtAdj], by simp [e₀]⟩).reachable
        | succ k ih =>
          intro hk
          have hstep : T.Adj (.u ⟨k + 1, hk⟩) (.u ⟨k, by omega⟩) :=
            (hT_adj _ _).mpr ⟨by simp [c3FtAdj], by simp [e₀]⟩
          exact hstep.reachable.trans (ih (by omega))
      cases v with
      | x2 => exact Reachable.refl _
      | x3 => exact hx3.reachable
      | a => exact ha.reachable
      | x1 => exact hx1.reachable.trans hx3.reachable
      | b => exact hb.reachable.trans ha.reachable
      | u i => exact (hxu i.1 i.2).trans (hx1.reachable.trans hx3.reachable)
      | c =>
        rcases Nat.eq_zero_or_pos t with rfl | ht
        · have hc : T.Adj .c .x1 := (hT_adj .c .x1).mpr ⟨by simp [c3FtAdj], by simp [e₀]⟩
          exact hc.reachable.trans (hx1.reachable.trans hx3.reachable)
        · have hne : s((.c : C3FtVert t), .u ⟨t - 1, by omega⟩) ≠ e₀ := by simp [e₀]
          have hc : T.Adj .c (.u ⟨t - 1, by omega⟩) :=
            (hT_adj .c (.u ⟨t - 1, by omega⟩)).mpr ⟨by simp [c3FtAdj]; omega, hne⟩
          exact hc.reachable.trans ((hxu (t - 1) (by omega)).trans
            (hx1.reachable.trans hx3.reachable))
    exact ⟨fun x y ↦ (reach_x2 x).trans (reach_x2 y).symm⟩
  have hTree : T.IsTree := ⟨hConnT, hAcyc⟩
  have hcardT := hTree.card_edgeFinset
  have he₀ : e₀ ∈ (c3FtGraph t).edgeFinset := by
    rw [mem_edgeFinset]; change (c3FtGraph t).Adj .x1 .x2; simp [c3FtAdj]
  have hT_edges : T.edgeFinset = (c3FtGraph t).edgeFinset.erase e₀ := by
    ext e; induction e using Sym2.ind with | _ x y => simp [T, e₀, and_comm]
  have hcardG : (c3FtGraph t).edgeFinset.card = Fintype.card (C3FtVert t) := by
    have h1 : (c3FtGraph t).edgeFinset.card = T.edgeFinset.card + 1 := by
      rw [hT_edges, Finset.card_erase_of_mem he₀]
      have hpos : 0 < (c3FtGraph t).edgeFinset.card := Finset.card_pos.mpr ⟨e₀, he₀⟩
      omega
    omega
  exact ⟨c3FtGraph_connected t, hcardG⟩

/-- For `t ≡ 0 (mod 3)` or `t ≡ 2 (mod 3)`, `D_3(F_t)` is connected. -/
theorem distGraph_three_c3FtGraph_connected {t : ℕ} (ht : t % 3 = 0 ∨ t % 3 = 2) :
    ((c3FtGraph t).distGraph 3).Connected := by
  have adj3 : ∀ x y : C3FtVert t, c3FtDist x y = 3 → ((c3FtGraph t).distGraph 3).Adj x y :=
    fun x y h ↦ by
      rw [← c3FtGraph_dist_eq] at h
      exact ((c3FtGraph_connected t).distGraph_adj_iff_of_pos (by omega)).mpr h
  rcases (by omega : t = 0 ∨ t = 2 ∨ 3 ≤ t) with rfl | rfl | ht3
  · have step : ∀ x y : C3FtVert 0, c3FtDist x y = 3 →
        ((c3FtGraph 0).distGraph 3).Reachable x y := fun x y h ↦ (adj3 x y h).reachable
    have r_x1_b : ((c3FtGraph 0).distGraph 3).Reachable .x1 .b := step _ _ (by decide)
    have r_b_x3 : ((c3FtGraph 0).distGraph 3).Reachable .b .x3 := step _ _ (by decide)
    have r_x3_u1 : ((c3FtGraph 0).distGraph 3).Reachable .x3 (.u 1) := step _ _ (by decide)
    have r_u1_x2 : ((c3FtGraph 0).distGraph 3).Reachable (.u 1) .x2 := step _ _ (by decide)
    have r_u1_c : ((c3FtGraph 0).distGraph 3).Reachable (.u 1) .c := step _ _ (by decide)
    have r_c_a : ((c3FtGraph 0).distGraph 3).Reachable .c .a := step _ _ (by decide)
    have r_a_u0 : ((c3FtGraph 0).distGraph 3).Reachable .a (.u 0) := step _ _ (by decide)
    have reach_x1 : ∀ v : C3FtVert 0, ((c3FtGraph 0).distGraph 3).Reachable v .x1 := fun v ↦ by
      cases v with
      | x1 => exact Reachable.refl _
      | b => exact r_x1_b.symm
      | x3 => exact (r_x1_b.trans r_b_x3).symm
      | x2 => exact (r_x1_b.trans r_b_x3 |>.trans r_x3_u1 |>.trans r_u1_x2).symm
      | c => exact (r_x1_b.trans r_b_x3 |>.trans r_x3_u1 |>.trans r_u1_c).symm
      | a => exact (r_x1_b.trans r_b_x3 |>.trans r_x3_u1 |>.trans r_u1_c |>.trans r_c_a).symm
      | u i =>
        fin_cases i
        · exact (r_x1_b.trans r_b_x3 |>.trans r_x3_u1 |>.trans r_u1_c |>.trans r_c_a |>.trans
            r_a_u0).symm
        · exact (r_x1_b.trans r_b_x3 |>.trans r_x3_u1).symm
    exact ⟨fun x y ↦ (reach_x1 x).trans (reach_x1 y).symm⟩
  · have step : ∀ x y : C3FtVert 2, c3FtDist x y = 3 →
        ((c3FtGraph 2).distGraph 3).Reachable x y := fun x y h ↦ (adj3 x y h).reachable
    have r_x1_b : ((c3FtGraph 2).distGraph 3).Reachable .x1 .b := step _ _ (by decide)
    have r_b_x3 : ((c3FtGraph 2).distGraph 3).Reachable .b .x3 := step _ _ (by decide)
    have r_x3_u1 : ((c3FtGraph 2).distGraph 3).Reachable .x3 (.u 1) := step _ _ (by decide)
    have r_u1_x2 : ((c3FtGraph 2).distGraph 3).Reachable (.u 1) .x2 := step _ _ (by decide)
    have r_x1_u2 : ((c3FtGraph 2).distGraph 3).Reachable .x1 (.u 2) := step _ _ (by decide)
    have r_x1_c : ((c3FtGraph 2).distGraph 3).Reachable .x1 .c := step _ _ (by decide)
    have r_c_u3 : ((c3FtGraph 2).distGraph 3).Reachable .c (.u 3) := step _ _ (by decide)
    have r_u3_u0 : ((c3FtGraph 2).distGraph 3).Reachable (.u 3) (.u 0) := step _ _ (by decide)
    have r_u0_a : ((c3FtGraph 2).distGraph 3).Reachable (.u 0) .a := step _ _ (by decide)
    have reach_x1 : ∀ v : C3FtVert 2, ((c3FtGraph 2).distGraph 3).Reachable v .x1 := fun v ↦ by
      cases v with
      | x1 => exact Reachable.refl _
      | b => exact r_x1_b.symm
      | x3 => exact (r_x1_b.trans r_b_x3).symm
      | x2 => exact (r_x1_b.trans r_b_x3 |>.trans r_x3_u1 |>.trans r_u1_x2).symm
      | c => exact r_x1_c.symm
      | a => exact (r_x1_c.trans r_c_u3 |>.trans r_u3_u0 |>.trans r_u0_a).symm
      | u i =>
        fin_cases i
        · exact (r_x1_c.trans r_c_u3 |>.trans r_u3_u0).symm
        · exact (r_x1_b.trans r_b_x3 |>.trans r_x3_u1).symm
        · exact r_x1_u2.symm
        · exact (r_x1_c.trans r_c_u3).symm
    exact ⟨fun x y ↦ (reach_x1 x).trans (reach_x1 y).symm⟩
  · have step : ∀ x y : C3FtVert t, c3FtDist x y = 3 →
        ((c3FtGraph t).distGraph 3).Reachable x y := fun x y h ↦ (adj3 x y h).reachable
    have r_u0_a : ((c3FtGraph t).distGraph 3).Reachable (.u ⟨0, by omega⟩) .a :=
      step _ _ (by simp [c3FtDist, c3FtProj, c3FtCoord, c3FtLeaf])
    have r_x1_b : ((c3FtGraph t).distGraph 3).Reachable .x1 .b :=
      step _ _ (by simp [c3FtDist, c3FtProj, c3FtCoord, c3FtLeaf])
    have r_b_x3 : ((c3FtGraph t).distGraph 3).Reachable .b .x3 :=
      step _ _ (by simp [c3FtDist, c3FtProj, c3FtCoord, c3FtLeaf])
    have r_x3_u1 : ((c3FtGraph t).distGraph 3).Reachable .x3 (.u ⟨1, by omega⟩) :=
      step _ _ (by simp [c3FtDist, c3FtProj, c3FtCoord, c3FtLeaf])
    have r_u1_x2 : ((c3FtGraph t).distGraph 3).Reachable (.u ⟨1, by omega⟩) .x2 :=
      step _ _ (by simp [c3FtDist, c3FtProj, c3FtCoord, c3FtLeaf])
    have r_x1_u2 : ((c3FtGraph t).distGraph 3).Reachable .x1 (.u ⟨2, by omega⟩) :=
      step _ _ (by simp [c3FtDist, c3FtProj, c3FtCoord, c3FtLeaf])
    have ru_step : ∀ k : ℕ, (hk : k + 3 < t + 2) →
        ((c3FtGraph t).distGraph 3).Reachable (.u ⟨k, by omega⟩) (.u ⟨k + 3, hk⟩) := by
      intro k hk
      exact step _ _ (by simp [c3FtDist, c3FtProj, c3FtCoord, c3FtLeaf, Fin.ext_iff])
    have ru_mod : ∀ k : ℕ, (hk : k < t + 2) →
        ((c3FtGraph t).distGraph 3).Reachable (.u ⟨k, hk⟩) (.u ⟨k % 3, by omega⟩) := by
      intro k
      induction k using Nat.strongRecOn with
      | ind k ih =>
        intro hk
        rcases lt_or_ge k 3 with hk3 | hk3
        · have heq : (⟨k % 3, by omega⟩ : Fin (t + 2)) = ⟨k, hk⟩ :=
            Fin.ext (Nat.mod_eq_of_lt hk3)
          rw [heq]
        · have hsub := (ru_step (k - 3) (by omega)).symm
          have hmod_eq : (k - 3) % 3 = k % 3 := by omega
          have heq1 : (⟨k - 3 + 3, by omega⟩ : Fin (t + 2)) = ⟨k, hk⟩ :=
            Fin.ext (Nat.sub_add_cancel hk3)
          rw [heq1] at hsub
          have hih := ih (k - 3) (by omega) (by omega)
          have heq2 : (⟨(k - 3) % 3, by omega⟩ : Fin (t + 2)) = ⟨k % 3, by omega⟩ :=
            Fin.ext hmod_eq
          rw [heq2] at hih
          exact hsub.trans hih
    have r_u1_x1 : ((c3FtGraph t).distGraph 3).Reachable (.u ⟨1, by omega⟩) .x1 :=
      (r_x1_b.trans r_b_x3 |>.trans r_x3_u1).symm
    have r_u2_x1 : ((c3FtGraph t).distGraph 3).Reachable (.u ⟨2, by omega⟩) .x1 := r_x1_u2.symm
    have r_c_utp1 : ((c3FtGraph t).distGraph 3).Reachable .c (.u ⟨t + 1, by omega⟩) :=
      step _ _ (by simp [c3FtDist, c3FtProj, c3FtCoord, c3FtLeaf]; omega)
    have r_c_utm3 : ((c3FtGraph t).distGraph 3).Reachable .c (.u ⟨t - 3, by omega⟩) :=
      step _ _ (by simp [c3FtDist, c3FtProj, c3FtCoord, c3FtLeaf]; omega)
    have r_u0_x1 : ((c3FtGraph t).distGraph 3).Reachable (.u ⟨0, by omega⟩) .x1 := by
      rcases ht with h0 | h2
      · have hmod1 : (t + 1) % 3 = 1 := by omega
        have hmod0 : (t - 3) % 3 = 0 := by omega
        have hA : ((c3FtGraph t).distGraph 3).Reachable (.u ⟨0, by omega⟩) .c := by
          have := ru_mod (t - 3) (by omega); simp only [hmod0] at this
          exact this.symm.trans r_c_utm3.symm
        have hB : ((c3FtGraph t).distGraph 3).Reachable .c .x1 := by
          have := ru_mod (t + 1) (by omega); simp only [hmod1] at this
          exact r_c_utp1.trans this |>.trans r_u1_x1
        exact hA.trans hB
      · have hmod0 : (t + 1) % 3 = 0 := by omega
        have hmod2 : (t - 3) % 3 = 2 := by omega
        have hA : ((c3FtGraph t).distGraph 3).Reachable (.u ⟨0, by omega⟩) .c := by
          have := ru_mod (t + 1) (by omega); simp only [hmod0] at this
          exact this.symm.trans r_c_utp1.symm
        have hB : ((c3FtGraph t).distGraph 3).Reachable .c .x1 := by
          have := ru_mod (t - 3) (by omega); simp only [hmod2] at this
          exact r_c_utm3.trans this |>.trans r_u2_x1
        exact hA.trans hB
    have reach_x1 : ∀ v : C3FtVert t, ((c3FtGraph t).distGraph 3).Reachable v .x1 := fun v ↦ by
      cases v with
      | x1 => exact Reachable.refl _
      | b => exact r_x1_b.symm
      | x3 => exact (r_x1_b.trans r_b_x3).symm
      | x2 => exact r_u1_x2.symm.trans r_u1_x1
      | a => exact r_u0_a.symm.trans r_u0_x1
      | c =>
        exact r_c_utp1.trans (ru_mod (t + 1) (by omega)) |>.trans (by
          rcases (by omega : (t + 1) % 3 = 0 ∨ (t + 1) % 3 = 1) with hm | hm <;>
            simp only [hm]
          · exact r_u0_x1
          · exact r_u1_x1)
      | u i =>
        have hrm := ru_mod i.1 i.2
        rcases (by omega : i.1 % 3 = 0 ∨ i.1 % 3 = 1 ∨ i.1 % 3 = 2) with hm | hm | hm <;>
          simp only [hm] at hrm
        · exact hrm.trans r_u0_x1
        · exact hrm.trans r_u1_x1
        · exact hrm.trans r_u2_x1
    exact ⟨fun x y ↦ (reach_x1 x).trans (reach_x1 y).symm⟩

/-- For `t : ℕ`, `D_3(F_t)` is connected if and only if `t % 3 = 0 ∨ t % 3 = 2`. -/
theorem distGraph_three_c3FtGraph_connected_iff {t : ℕ} :
    ((c3FtGraph t).distGraph 3).Connected ↔ t % 3 = 0 ∨ t % 3 = 2 := by
  refine ⟨fun hD3 ↦ ?_, distGraph_three_c3FtGraph_connected⟩
  by_contra hnot
  have h1 : t % 3 = 1 := by omega
  let S0 : C3FtVert t → Prop := fun v ↦
    v = .a ∨ ∃ i : Fin (t + 2), v = .u i ∧ i.1 % 3 = 0
  have hS0_a : S0 .a := Or.inl rfl
  have hS0_x1 : ¬S0 .x1 := by rintro (h | ⟨_, h, _⟩) <;> cases h
  have hClosed : ∀ ⦃x y : C3FtVert t⦄, ((c3FtGraph t).distGraph 3).Adj x y → S0 x → S0 y := by
    intro x y hxy hx
    have hd : c3FtDist x y = 3 := by
      rw [← c3FtGraph_dist_eq]
      exact ((c3FtGraph_connected t).distGraph_adj_iff_of_pos (by omega)).mp hxy
    rcases hx with rfl | ⟨i, rfl, hi⟩
    · cases y with
      | x1 | x2 | x3 | a | b =>
        simp [c3FtDist, c3FtProj, c3FtCoord, c3FtLeaf] at hd
      | c =>
        simp [c3FtDist, c3FtProj, c3FtCoord, c3FtLeaf] at hd; omega
      | u j =>
        simp [c3FtDist, c3FtProj, c3FtCoord, c3FtLeaf] at hd
        have : j.1 = 0 := by omega
        exact Or.inr ⟨j, rfl, by omega⟩
    · cases y with
      | x2 | x3 =>
        simp [c3FtDist, c3FtProj, c3FtCoord, c3FtLeaf] at hd; omega
      | b =>
        simp [c3FtDist, c3FtProj, c3FtCoord, c3FtLeaf] at hd
      | x1 | c =>
        simp [c3FtDist, c3FtProj, c3FtCoord, c3FtLeaf] at hd; omega
      | a => exact Or.inl rfl
      | u j =>
        simp only [c3FtDist, c3FtProj, c3FtCoord, c3FtLeaf, C3FtVert.u.injEq, Fin.ext_iff,
          ↓reduceIte] at hd
        by_cases heq : i.1 = j.1
        · simp only [heq, ↓reduceIte] at hd; omega
        · simp only [heq, ↓reduceIte] at hd
          have : i.1 + 1 + 3 = j.1 + 1 ∨ j.1 + 1 + 3 = i.1 + 1 := by omega
          exact Or.inr ⟨j, rfl, by omega⟩
  exact not_connected_of_closed_pred S0 hS0_a hS0_x1 hClosed hD3

private def c3F1CycleEmb : cycleGraph 3 ↪g c3F1Graph where
  toFun i := ⟨i.1, by omega⟩
  inj' i j hij := Fin.ext (by simpa using hij)
  map_rel_iff' {i j} := by fin_cases i <;> fin_cases j <;> decide

/-- Radius condition on `cycleVerts c3F1Graph` for isometric unicyclic transfer. -/
theorem c3F1Graph_rad :
    ∀ w ∈ cycleVerts c3F1Graph,
      ∃ u : Fin 8, unicyclicProj c3F1Graph_isUnicyclic u ≠ w ∧ 2 ≤ c3F1Graph.dist w u := by
  let fc := c3F1CycleEmb
  intro w hw
  obtain ⟨i, rfl⟩ := exists_index_of_mem_cycleVerts c3F1Graph_isUnicyclic (n := 0) fc hw
  have hCV := mem_cycleVerts_cycleEmbedding c3F1Graph_isUnicyclic (n := 0) fc
  have h6 : unicyclicProj c3F1Graph_isUnicyclic 6 = fc 1 ∧ c3F1Graph.dist 6 (fc 1) = 2 := by
    have h5_not : (5 : Fin 8) ∉ cycleVerts c3F1Graph := by
      rw [cycleVerts_eq_range_cycleEmbedding c3F1Graph_isUnicyclic (n := 0) fc]
      rintro ⟨j, hj⟩; fin_cases j <;> exact absurd hj (by decide)
    have h := offCycle_two_step_proj_and_dist c3F1Graph_isUnicyclic (hCV 1) h5_not
      (show c3F1Graph.Adj (fc 1) 5 by decide) (show (6 : Fin 8) ≠ fc 1 by decide)
      (show c3F1Graph.Adj 5 6 by decide)
    exact ⟨h.2.2.1, h.2.2.2⟩
  have h4 : unicyclicProj c3F1Graph_isUnicyclic 4 = fc 0 ∧ c3F1Graph.dist 4 (fc 0) = 2 := by
    have h3_not : (3 : Fin 8) ∉ cycleVerts c3F1Graph := by
      rw [cycleVerts_eq_range_cycleEmbedding c3F1Graph_isUnicyclic (n := 0) fc]
      rintro ⟨j, hj⟩; fin_cases j <;> exact absurd hj (by decide)
    have h := offCycle_two_step_proj_and_dist c3F1Graph_isUnicyclic (hCV 0) h3_not
      (show c3F1Graph.Adj (fc 0) 3 by decide) (show (4 : Fin 8) ≠ fc 0 by decide)
      (show c3F1Graph.Adj 3 4 by decide)
    exact ⟨h.2.2.1, h.2.2.2⟩
  have hd06 : c3F1Graph.dist (fc 0) 6 = 3 := by
    rw [SimpleGraph.dist_comm, unicyclic_dist_eq_of_proj_ne c3F1Graph_isUnicyclic (by
      rw [h6.1, unicyclicProj_eq_self_of_mem c3F1Graph_isUnicyclic (hCV 0)]
      exact fc.injective.ne (by decide)), h6.1,
      unicyclicProj_eq_self_of_mem c3F1Graph_isUnicyclic (hCV 0), h6.2,
      SimpleGraph.dist_self, add_zero, dist_eq_one_iff_adj.mpr (fc.map_rel_iff.mpr (by decide))]
  have hd14 : c3F1Graph.dist (fc 1) 4 = 3 := by
    rw [SimpleGraph.dist_comm, unicyclic_dist_eq_of_proj_ne c3F1Graph_isUnicyclic (by
      rw [h4.1, unicyclicProj_eq_self_of_mem c3F1Graph_isUnicyclic (hCV 1)]
      exact fc.injective.ne (by decide)), h4.1,
      unicyclicProj_eq_self_of_mem c3F1Graph_isUnicyclic (hCV 1), h4.2,
      SimpleGraph.dist_self, add_zero, dist_eq_one_iff_adj.mpr (fc.map_rel_iff.mpr (by decide))]
  have hd24 : c3F1Graph.dist (fc 2) 4 = 3 := by
    rw [SimpleGraph.dist_comm, unicyclic_dist_eq_of_proj_ne c3F1Graph_isUnicyclic (by
      rw [h4.1, unicyclicProj_eq_self_of_mem c3F1Graph_isUnicyclic (hCV 2)]
      exact fc.injective.ne (by decide)), h4.1,
      unicyclicProj_eq_self_of_mem c3F1Graph_isUnicyclic (hCV 2), h4.2,
      SimpleGraph.dist_self, add_zero, dist_eq_one_iff_adj.mpr (fc.map_rel_iff.mpr (by decide))]
  fin_cases i
  · refine ⟨6, by rw [h6.1]; exact fc.injective.ne (by decide), ?_⟩
    change 2 ≤ c3F1Graph.dist (fc 0) 6; omega
  · refine ⟨4, by rw [h4.1]; exact fc.injective.ne (by decide), ?_⟩
    change 2 ≤ c3F1Graph.dist (fc 1) 4; omega
  · refine ⟨4, by rw [h4.1]; exact fc.injective.ne (by decide), ?_⟩
    change 2 ≤ c3F1Graph.dist (fc 2) 4; omega

private def c3FtCycleFun (t : ℕ) : Fin 3 → C3FtVert t
  | 0 => .x1
  | 1 => .x2
  | 2 => .x3

private def c3FtCycleEmb (t : ℕ) : cycleGraph 3 ↪g c3FtGraph t where
  toFun := c3FtCycleFun t
  inj' i j hij := by fin_cases i <;> fin_cases j <;> cases hij <;> rfl
  map_rel_iff' {i j} := by
    by_cases hij : i = j
    · subst hij
      exact ⟨fun h ↦ False.elim ((c3FtGraph t).loopless.irrefl _ h),
        fun h ↦ False.elim ((cycleGraph 3).loopless.irrefl _ h)⟩
    · refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
      · fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
      · fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact True.intro

/-- Radius condition on `cycleVerts (c3FtGraph t)` for isometric unicyclic transfer. -/
theorem c3FtGraph_rad (t : ℕ) :
    ∀ w ∈ cycleVerts (c3FtGraph t),
      ∃ u : C3FtVert t, unicyclicProj (c3FtGraph_isUnicyclic t) u ≠ w ∧
        2 ≤ (c3FtGraph t).dist w u := by
  let hU := c3FtGraph_isUnicyclic t
  let fc := c3FtCycleEmb t
  intro w hw
  obtain ⟨i, rfl⟩ := exists_index_of_mem_cycleVerts hU (n := 0) fc hw
  have hCV := mem_cycleVerts_cycleEmbedding hU (n := 0) fc
  have hb : unicyclicProj hU .b = fc 1 ∧ (c3FtGraph t).dist .b (fc 1) = 2 := by
    have ha_not : (.a : C3FtVert t) ∉ cycleVerts (c3FtGraph t) := by
      rw [cycleVerts_eq_range_cycleEmbedding hU (n := 0) fc]
      rintro ⟨j, hj⟩; fin_cases j <;> cases hj
    have h := offCycle_two_step_proj_and_dist hU (hCV 1) ha_not
      (show (c3FtGraph t).Adj .x2 .a by simp [c3FtAdj])
      (fun h : (.b : C3FtVert t) = .x2 ↦ by cases h)
      (show (c3FtGraph t).Adj .a .b by simp [c3FtAdj])
    exact ⟨h.2.2.1, h.2.2.2⟩
  have hu1 : unicyclicProj hU (.u ⟨1, by omega⟩) = fc 0 ∧
      (c3FtGraph t).dist (.u ⟨1, by omega⟩) (fc 0) = 2 := by
    have hu0_not : (.u ⟨0, by omega⟩ : C3FtVert t) ∉ cycleVerts (c3FtGraph t) := by
      rw [cycleVerts_eq_range_cycleEmbedding hU (n := 0) fc]
      rintro ⟨j, hj⟩; fin_cases j <;> cases hj
    have h := offCycle_two_step_proj_and_dist hU (hCV 0) hu0_not
      (show (c3FtGraph t).Adj .x1 (.u ⟨0, by omega⟩) by simp [c3FtAdj])
      (fun h : (.u ⟨1, by omega⟩ : C3FtVert t) = .x1 ↦ by cases h)
      (show (c3FtGraph t).Adj (.u ⟨0, by omega⟩) (.u ⟨1, by omega⟩) by simp [c3FtAdj])
    exact ⟨h.2.2.1, h.2.2.2⟩
  fin_cases i
  · refine ⟨.b, by rw [hb.1]; exact fc.injective.ne (by decide), ?_⟩
    rw [c3FtGraph_dist_eq]
    change 2 ≤ c3FtDist C3FtVert.x1 C3FtVert.b
    simp [c3FtDist, c3FtProj, c3FtCoord, c3FtLeaf]
  · refine ⟨.u ⟨1, by omega⟩, by rw [hu1.1]; exact fc.injective.ne (by decide), ?_⟩
    rw [c3FtGraph_dist_eq]
    change 2 ≤ c3FtDist C3FtVert.x2 (C3FtVert.u ⟨1, by omega⟩)
    simp [c3FtDist, c3FtProj, c3FtCoord, c3FtLeaf]
  · refine ⟨.b, by rw [hb.1]; exact fc.injective.ne (by decide), ?_⟩
    rw [c3FtGraph_dist_eq]
    change 2 ≤ c3FtDist C3FtVert.x3 C3FtVert.b
    simp [c3FtDist, c3FtProj, c3FtCoord, c3FtLeaf]

end C3PatternGraphs

end Papers.arxiv_2403_06132
