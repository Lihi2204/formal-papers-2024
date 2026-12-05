module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Prabhu, D. Sagaya Rani Jeba, Paul
   Manuel, Akbar Davoodi, "Metric Dimension of Villarceau Grids", arXiv:2410.08662,
   https://arxiv.org/abs/2410.08662. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.MetricDimension
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum

/-!
# Villarceau Grids: Definitions, Combinatorial Invariants, and Chebyshev Metric

This module formalizes the two families of Villarceau grid graphs $VG^1_{m,n}$ and $VG^2_{m,n}$
introduced in Section 2 of Prabhu, Jeba, Manuel, and Davoodi, *"Metric Dimension of Villarceau
Grids"* (`arXiv:2410.08662`), together with their basic combinatorial and metric properties:

1. **Villarceau grid Type I (`VG1`)**: for $1 \le m \le n$, `VG1Vertex m n` consists of the
   integer lattice points $(x, y) \in [0, 2n] \times [0, 2m]$ with $x + y$ odd, and `vg1Graph m n`
   joins pairs at $\ell_\infty$-step $(|x_1 - x_2|, |y_1 - y_2|) = (1, 1)$.
2. **Villarceau grid Type II (`VG2`)**: for $1 \le m < n$, `VG2Vertex m n` consists of the
   integer lattice points $(x, y) \in [0, 2n - 2] \times [0, 2m]$ with $x + y$ even, and
   `vg2Graph m n` joins pairs at $(|x_1 - x_2|, |y_1 - y_2|) = (1, 1)$.
3. **Chebyshev ($\ell_\infty$) shortest-path metric and connectedness**: a general box-parity
   geodesic lemma on diagonal-step graphs in $[0, X] \times [0, Y]$ ($X, Y \ge 2$) yields
   connectedness of `vg1Graph m n` ($1 \le m \le n$) and `vg2Graph m n` ($1 \le m < n$), the
   exact shortest-path distance formula
   $$\mathrm{dist}(u, v) = \max(|u_x - v_x|, |u_y - v_y|),$$
   and exact diameters $2n$ for $VG^1_{m,n}$ and $2n - 2$ for $VG^2_{m,n}$.
4. **Combinatorial invariants**: explicit bijections and degree characterizations establishing
   $|V(VG^1_{m,n})| = 2mn + m + n$, $|E(VG^1_{m,n})| = 4mn$, vertex degrees in $\{2, 4\}$ for
   $VG^1_{m,n}$, $|V(VG^2_{m,n})| = 2mn - m + n$, $|E(VG^2_{m,n})| = 4m(n - 1)$, and vertex
   degrees in $\{1, 2, 4\}$ for $VG^2_{m,n}$.
5. **Reflection automorphisms**: horizontal and vertical coordinate reflections `vg1ReflectX`,
   `vg1ReflectY`, `vg2ReflectX`, and `vg2ReflectY`.

## Main declarations

* `Papers.arxiv_2410_08662.isVG1Vertex`, `Papers.arxiv_2410_08662.VG1Vertex`,
  `Papers.arxiv_2410_08662.vg1Graph`.
* `Papers.arxiv_2410_08662.isVG2Vertex`, `Papers.arxiv_2410_08662.VG2Vertex`,
  `Papers.arxiv_2410_08662.vg2Graph`.
* `Papers.arxiv_2410_08662.connected_vg1Graph`, `Papers.arxiv_2410_08662.vg1Graph_dist`,
  `Papers.arxiv_2410_08662.vg1Graph_dist_le`,
  `Papers.arxiv_2410_08662.exists_vg1Graph_dist_eq_two_mul`,
  `Papers.arxiv_2410_08662.ediam_vg1Graph`, `Papers.arxiv_2410_08662.diam_vg1Graph`.
* `Papers.arxiv_2410_08662.connected_vg2Graph`, `Papers.arxiv_2410_08662.vg2Graph_dist`,
  `Papers.arxiv_2410_08662.vg2Graph_dist_le`,
  `Papers.arxiv_2410_08662.exists_vg2Graph_dist_eq_two_mul_sub_two`,
  `Papers.arxiv_2410_08662.ediam_vg2Graph`, `Papers.arxiv_2410_08662.diam_vg2Graph`.
* `Papers.arxiv_2410_08662.card_vg1Vertex`, `Papers.arxiv_2410_08662.card_vg2Vertex`,
  `Papers.arxiv_2410_08662.vg1Graph_degree_mem`,
  `Papers.arxiv_2410_08662.card_edgeFinset_vg1Graph`,
  `Papers.arxiv_2410_08662.vg2Graph_degree_mem`,
  `Papers.arxiv_2410_08662.card_edgeFinset_vg2Graph`.
* `Papers.arxiv_2410_08662.vg1ReflectX`, `Papers.arxiv_2410_08662.vg1ReflectY`,
  `Papers.arxiv_2410_08662.vg2ReflectX`, `Papers.arxiv_2410_08662.vg2ReflectY`.

## Source correspondence

* `MDVG22.tex`, Section 2 (definitions of $VG^1_{m,n}$ and
  $VG^2_{m,n}$, and the structural invariants summarized in the architecture comparison table).

## Formalization Notes

* In Section 2 of `MDVG22.tex`, the comparison table lists the diameter of $VG^2_{m,n}$ as $2n$.
  For all $1 \le m < n$, the first coordinate ranges over $[0, 2n - 2]$ and the second coordinate
  ranges over $[0, 2m] \subseteq [0, 2n - 2]$, so the exact diameter under the shortest-path
  Chebyshev metric is $2n - 2$ (attained by $(0, 0)$ and $(2n - 2, 0)$).
-/

@[expose] public section

namespace Papers.arxiv_2410_08662

private lemma natAbs_sub_comm (a b : ℤ) : Int.natAbs (a - b) = Int.natAbs (b - a) := by omega

private lemma sym2_mk_eq_swap {α : Type*} {a b u v : α} (ha : a = v) (hb : b = u) :
    s(a, b) = s(u, v) := by
  subst ha hb
  exact Sym2.eq_swap

/-! ### Villarceau Grid Type I (`VG1`) -/

section VG1

/-- Predicate characterizing vertices of the Type I Villarceau grid $VG^1_{m,n}$ in $\mathbb{Z}^2$:
points of the form $(2i, 2j + 1)$ with $0 \le i \le n$, $0 \le j < m$, or $(2i + 1, 2j)$ with
$0 \le i < n$, $0 \le j \le m$. -/
def isVG1Vertex (m n : ℕ) (p : ℤ × ℤ) : Prop :=
  (∃ i : ℕ, i ≤ n ∧ ∃ j : ℕ, j < m ∧ p.1 = 2 * i ∧ p.2 = 2 * j + 1) ∨
    (∃ i : ℕ, i < n ∧ ∃ j : ℕ, j ≤ m ∧ p.1 = 2 * i + 1 ∧ p.2 = 2 * j)

/-- Definitional expansion of `isVG1Vertex`. -/
theorem isVG1Vertex_def (m n : ℕ) (p : ℤ × ℤ) :
    isVG1Vertex m n p ↔
      (∃ i : ℕ, i ≤ n ∧ ∃ j : ℕ, j < m ∧ p.1 = 2 * i ∧ p.2 = 2 * j + 1) ∨
        (∃ i : ℕ, i < n ∧ ∃ j : ℕ, j ≤ m ∧ p.1 = 2 * i + 1 ∧ p.2 = 2 * j) :=
  Iff.rfl

/-- Coordinate-box and odd-parity characterization of `isVG1Vertex`: a point $p \in \mathbb{Z}^2$
lies in $VG^1_{m,n}$ if and only if $0 \le p_1 \le 2n$, $0 \le p_2 \le 2m$, and
$(p_1 + p_2) \bmod 2 = 1$. -/
@[simp, grind =]
theorem isVG1Vertex_iff (m n : ℕ) (p : ℤ × ℤ) :
    isVG1Vertex m n p ↔
      0 ≤ p.1 ∧ p.1 ≤ 2 * n ∧ 0 ≤ p.2 ∧ p.2 ≤ 2 * m ∧ (p.1 + p.2) % 2 = 1 := by
  constructor
  · rintro (⟨i, hi, j, hj, hx, hy⟩ | ⟨i, hi, j, hj, hx, hy⟩) <;> omega
  · rintro ⟨hx0, hxn, hy0, hym, hpar⟩
    by_cases hxp : p.1 % 2 = 0
    · refine Or.inl ⟨p.1.toNat / 2, by omega, p.2.toNat / 2, by omega, by omega, by omega⟩
    · refine Or.inr ⟨p.1.toNat / 2, by omega, p.2.toNat / 2, by omega, by omega, by omega⟩

instance instDecidablePredIsVG1Vertex (m n : ℕ) : DecidablePred (isVG1Vertex m n) :=
  fun p ↦ decidable_of_iff' _ (isVG1Vertex_iff m n p)

/-- Vertex type of the Type I Villarceau grid $VG^1_{m,n}$. -/
def VG1Vertex (m n : ℕ) : Type :=
  { p : ℤ × ℤ // isVG1Vertex m n p }

/-- Extensionality for `VG1Vertex`: vertices with equal coordinates in $\mathbb{Z}^2$ are equal. -/
@[ext]
theorem VG1Vertex.ext {m n : ℕ} {u v : VG1Vertex m n} (h : u.1 = v.1) : u = v :=
  Subtype.ext h

instance instDecidableEqVG1Vertex (m n : ℕ) : DecidableEq (VG1Vertex m n) :=
  fun u v ↦ decidable_of_iff (u.1 = v.1) ⟨VG1Vertex.ext, fun h ↦ h ▸ rfl⟩

/-- Construct a vertex of `VG1Vertex m n` from integer coordinates satisfying the bounding-box and
odd-sum conditions. -/
def VG1Vertex.mkOfCoords {m n : ℕ} (x y : ℤ)
    (hx0 : 0 ≤ x) (hxn : x ≤ 2 * n) (hy0 : 0 ≤ y) (hym : y ≤ 2 * m)
    (hpar : (x + y) % 2 = 1) : VG1Vertex m n :=
  ⟨(x, y), (isVG1Vertex_iff m n (x, y)).mpr ⟨hx0, hxn, hy0, hym, hpar⟩⟩

/-- First coordinate of `VG1Vertex.mkOfCoords`. -/
@[simp, grind =]
theorem VG1Vertex.mkOfCoords_fst {m n : ℕ} (x y : ℤ)
    (hx0 : 0 ≤ x) (hxn : x ≤ 2 * n) (hy0 : 0 ≤ y) (hym : y ≤ 2 * m)
    (hpar : (x + y) % 2 = 1) :
    (VG1Vertex.mkOfCoords x y hx0 hxn hy0 hym hpar).1.1 = x := rfl

/-- Second coordinate of `VG1Vertex.mkOfCoords`. -/
@[simp, grind =]
theorem VG1Vertex.mkOfCoords_snd {m n : ℕ} (x y : ℤ)
    (hx0 : 0 ≤ x) (hxn : x ≤ 2 * n) (hy0 : 0 ≤ y) (hym : y ≤ 2 * m)
    (hpar : (x + y) % 2 = 1) :
    (VG1Vertex.mkOfCoords x y hx0 hxn hy0 hym hpar).1.2 = y := rfl

/-- Explicit equivalence between `VG1Vertex m n` and the disjoint union
$\mathrm{Fin}(n + 1) \times \mathrm{Fin}\,m \oplus \mathrm{Fin}\,n \times \mathrm{Fin}(m + 1)$. -/
def vg1VertexEquiv (m n : ℕ) :
    VG1Vertex m n ≃ Fin (n + 1) × Fin m ⊕ Fin n × Fin (m + 1) where
  toFun u :=
    have hu := (isVG1Vertex_iff m n u.1).mp u.2
    if _ : u.1.1 % 2 = 0 then
      Sum.inl (⟨u.1.1.toNat / 2, by omega⟩, ⟨u.1.2.toNat / 2, by omega⟩)
    else
      Sum.inr (⟨u.1.1.toNat / 2, by omega⟩, ⟨u.1.2.toNat / 2, by omega⟩)
  invFun
    | Sum.inl (i, j) =>
      ⟨(2 * i.1, 2 * j.1 + 1), Or.inl ⟨i.1, Nat.lt_succ_iff.mp i.2, j.1, j.2, rfl, rfl⟩⟩
    | Sum.inr (i, j) =>
      ⟨(2 * i.1 + 1, 2 * j.1), Or.inr ⟨i.1, i.2, j.1, Nat.lt_succ_iff.mp j.2, rfl, rfl⟩⟩
  left_inv u := by
    have hu := (isVG1Vertex_iff m n u.1).mp u.2
    dsimp
    split_ifs <;> apply VG1Vertex.ext <;> ext <;> simp <;> omega
  right_inv
    | Sum.inl (i, j) => by
      dsimp
      split_ifs with h
      · have h1 : (2 * (i.1 : ℤ)).toNat / 2 = i.1 := by omega
        have h2 : (2 * (j.1 : ℤ) + 1).toNat / 2 = j.1 := by omega
        exact congrArg Sum.inl (Prod.ext (Fin.ext h1) (Fin.ext h2))
      · omega
    | Sum.inr (i, j) => by
      dsimp
      split_ifs with h
      · omega
      · have h1 : (2 * (i.1 : ℤ) + 1).toNat / 2 = i.1 := by omega
        have h2 : (2 * (j.1 : ℤ)).toNat / 2 = j.1 := by omega
        exact congrArg Sum.inr (Prod.ext (Fin.ext h1) (Fin.ext h2))

instance instFintypeVG1Vertex (m n : ℕ) : Fintype (VG1Vertex m n) :=
  Fintype.ofEquiv _ (vg1VertexEquiv m n).symm

/-- The Type I Villarceau grid graph `vg1Graph m n`, where two vertices are adjacent if and only
if their coordinates differ by $1$ in both directions. -/
def vg1Graph (m n : ℕ) : SimpleGraph (VG1Vertex m n) where
  Adj u v := Int.natAbs (u.1.1 - v.1.1) = 1 ∧ Int.natAbs (u.1.2 - v.1.2) = 1
  symm := by
    constructor
    intro u v h
    exact ⟨natAbs_sub_comm _ _ ▸ h.1, natAbs_sub_comm _ _ ▸ h.2⟩
  loopless := by
    constructor
    intro u h
    simp at h

/-- Definitional expansion of adjacency in `vg1Graph`. -/
theorem vg1Graph_def (m n : ℕ) (u v : VG1Vertex m n) :
    (vg1Graph m n).Adj u v ↔
      Int.natAbs (u.1.1 - v.1.1) = 1 ∧ Int.natAbs (u.1.2 - v.1.2) = 1 :=
  Iff.rfl

/-- Adjacency characterization in `vg1Graph`. -/
@[simp, grind =]
theorem vg1Graph_adj (m n : ℕ) (u v : VG1Vertex m n) :
    (vg1Graph m n).Adj u v ↔
      Int.natAbs (u.1.1 - v.1.1) = 1 ∧ Int.natAbs (u.1.2 - v.1.2) = 1 :=
  Iff.rfl

instance instDecidableRelVg1GraphAdj (m n : ℕ) : DecidableRel (vg1Graph m n).Adj :=
  fun u v ↦ decidable_of_iff' _ (vg1Graph_adj m n u v)

end VG1

/-! ### Villarceau Grid Type II (`VG2`) -/

section VG2

/-- Predicate characterizing vertices of the Type II Villarceau grid $VG^2_{m,n}$ in
$\mathbb{Z}^2$: points of the form $(2i + 1, 2j + 1)$ with $0 \le i < n - 1$, $0 \le j < m$, or
$(2i, 2j)$ with $0 \le i < n$, $0 \le j \le m$. -/
def isVG2Vertex (m n : ℕ) (p : ℤ × ℤ) : Prop :=
  (∃ i : ℕ, i + 1 < n ∧ ∃ j : ℕ, j < m ∧ p.1 = 2 * i + 1 ∧ p.2 = 2 * j + 1) ∨
    (∃ i : ℕ, i < n ∧ ∃ j : ℕ, j ≤ m ∧ p.1 = 2 * i ∧ p.2 = 2 * j)

/-- Definitional expansion of `isVG2Vertex`. -/
theorem isVG2Vertex_def (m n : ℕ) (p : ℤ × ℤ) :
    isVG2Vertex m n p ↔
      (∃ i : ℕ, i + 1 < n ∧ ∃ j : ℕ, j < m ∧ p.1 = 2 * i + 1 ∧ p.2 = 2 * j + 1) ∨
        (∃ i : ℕ, i < n ∧ ∃ j : ℕ, j ≤ m ∧ p.1 = 2 * i ∧ p.2 = 2 * j) :=
  Iff.rfl

/-- Coordinate-box and even-parity characterization of `isVG2Vertex`: a point
$p \in \mathbb{Z}^2$ lies in $VG^2_{m,n}$ if and only if $0 \le p_1 \le 2n - 2$,
$0 \le p_2 \le 2m$, and $(p_1 + p_2) \bmod 2 = 0$. -/
@[simp, grind =]
theorem isVG2Vertex_iff (m n : ℕ) (p : ℤ × ℤ) :
    isVG2Vertex m n p ↔
      0 ≤ p.1 ∧ p.1 ≤ 2 * n - 2 ∧ 0 ≤ p.2 ∧ p.2 ≤ 2 * m ∧ (p.1 + p.2) % 2 = 0 := by
  constructor
  · rintro (⟨i, hi, j, hj, hx, hy⟩ | ⟨i, hi, j, hj, hx, hy⟩) <;> omega
  · rintro ⟨hx0, hxn, hy0, hym, hpar⟩
    by_cases hxp : p.1 % 2 = 0
    · refine Or.inr ⟨p.1.toNat / 2, by omega, p.2.toNat / 2, by omega, by omega, by omega⟩
    · refine Or.inl ⟨p.1.toNat / 2, by omega, p.2.toNat / 2, by omega, by omega, by omega⟩

instance instDecidablePredIsVG2Vertex (m n : ℕ) : DecidablePred (isVG2Vertex m n) :=
  fun p ↦ decidable_of_iff' _ (isVG2Vertex_iff m n p)

/-- Vertex type of the Type II Villarceau grid $VG^2_{m,n}$. -/
def VG2Vertex (m n : ℕ) : Type :=
  { p : ℤ × ℤ // isVG2Vertex m n p }

/-- Extensionality for `VG2Vertex`: vertices with equal coordinates in $\mathbb{Z}^2$ are equal. -/
@[ext]
theorem VG2Vertex.ext {m n : ℕ} {u v : VG2Vertex m n} (h : u.1 = v.1) : u = v :=
  Subtype.ext h

instance instDecidableEqVG2Vertex (m n : ℕ) : DecidableEq (VG2Vertex m n) :=
  fun u v ↦ decidable_of_iff (u.1 = v.1) ⟨VG2Vertex.ext, fun h ↦ h ▸ rfl⟩

/-- Construct a vertex of `VG2Vertex m n` from integer coordinates satisfying the bounding-box and
even-sum conditions. -/
def VG2Vertex.mkOfCoords {m n : ℕ} (x y : ℤ)
    (hx0 : 0 ≤ x) (hxn : x ≤ 2 * n - 2) (hy0 : 0 ≤ y) (hym : y ≤ 2 * m)
    (hpar : (x + y) % 2 = 0) : VG2Vertex m n :=
  ⟨(x, y), (isVG2Vertex_iff m n (x, y)).mpr ⟨hx0, hxn, hy0, hym, hpar⟩⟩

/-- First coordinate of `VG2Vertex.mkOfCoords`. -/
@[simp, grind =]
theorem VG2Vertex.mkOfCoords_fst {m n : ℕ} (x y : ℤ)
    (hx0 : 0 ≤ x) (hxn : x ≤ 2 * n - 2) (hy0 : 0 ≤ y) (hym : y ≤ 2 * m)
    (hpar : (x + y) % 2 = 0) :
    (VG2Vertex.mkOfCoords x y hx0 hxn hy0 hym hpar).1.1 = x := rfl

/-- Second coordinate of `VG2Vertex.mkOfCoords`. -/
@[simp, grind =]
theorem VG2Vertex.mkOfCoords_snd {m n : ℕ} (x y : ℤ)
    (hx0 : 0 ≤ x) (hxn : x ≤ 2 * n - 2) (hy0 : 0 ≤ y) (hym : y ≤ 2 * m)
    (hpar : (x + y) % 2 = 0) :
    (VG2Vertex.mkOfCoords x y hx0 hxn hy0 hym hpar).1.2 = y := rfl

/-- Explicit equivalence between `VG2Vertex m n` and the disjoint union
$\mathrm{Fin}(n - 1) \times \mathrm{Fin}\,m \oplus \mathrm{Fin}\,n \times \mathrm{Fin}(m + 1)$. -/
def vg2VertexEquiv (m n : ℕ) :
    VG2Vertex m n ≃ Fin (n - 1) × Fin m ⊕ Fin n × Fin (m + 1) where
  toFun u :=
    have hu := (isVG2Vertex_iff m n u.1).mp u.2
    if _ : u.1.1 % 2 = 0 then
      Sum.inr (⟨u.1.1.toNat / 2, by omega⟩, ⟨u.1.2.toNat / 2, by omega⟩)
    else
      Sum.inl (⟨u.1.1.toNat / 2, by omega⟩, ⟨u.1.2.toNat / 2, by omega⟩)
  invFun
    | Sum.inl (i, j) =>
      ⟨(2 * i.1 + 1, 2 * j.1 + 1), Or.inl ⟨i.1, by omega, j.1, j.2, rfl, rfl⟩⟩
    | Sum.inr (i, j) =>
      ⟨(2 * i.1, 2 * j.1), Or.inr ⟨i.1, i.2, j.1, Nat.lt_succ_iff.mp j.2, rfl, rfl⟩⟩
  left_inv u := by
    have hu := (isVG2Vertex_iff m n u.1).mp u.2
    dsimp
    split_ifs <;> apply VG2Vertex.ext <;> ext <;> simp <;> omega
  right_inv
    | Sum.inl (i, j) => by
      dsimp
      split_ifs with h
      · omega
      · have h1 : (2 * (i.1 : ℤ) + 1).toNat / 2 = i.1 := by omega
        have h2 : (2 * (j.1 : ℤ) + 1).toNat / 2 = j.1 := by omega
        exact congrArg Sum.inl (Prod.ext (Fin.ext h1) (Fin.ext h2))
    | Sum.inr (i, j) => by
      dsimp
      split_ifs with h
      · have h1 : (2 * (i.1 : ℤ)).toNat / 2 = i.1 := by omega
        have h2 : (2 * (j.1 : ℤ)).toNat / 2 = j.1 := by omega
        exact congrArg Sum.inr (Prod.ext (Fin.ext h1) (Fin.ext h2))
      · omega

instance instFintypeVG2Vertex (m n : ℕ) : Fintype (VG2Vertex m n) :=
  Fintype.ofEquiv _ (vg2VertexEquiv m n).symm

/-- The Type II Villarceau grid graph `vg2Graph m n`, where two vertices are adjacent if and only
if their coordinates differ by $1$ in both directions. -/
def vg2Graph (m n : ℕ) : SimpleGraph (VG2Vertex m n) where
  Adj u v := Int.natAbs (u.1.1 - v.1.1) = 1 ∧ Int.natAbs (u.1.2 - v.1.2) = 1
  symm := by
    constructor
    intro u v h
    exact ⟨natAbs_sub_comm _ _ ▸ h.1, natAbs_sub_comm _ _ ▸ h.2⟩
  loopless := by
    constructor
    intro u h
    simp at h

/-- Definitional expansion of adjacency in `vg2Graph`. -/
theorem vg2Graph_def (m n : ℕ) (u v : VG2Vertex m n) :
    (vg2Graph m n).Adj u v ↔
      Int.natAbs (u.1.1 - v.1.1) = 1 ∧ Int.natAbs (u.1.2 - v.1.2) = 1 :=
  Iff.rfl

/-- Adjacency characterization in `vg2Graph`. -/
@[simp, grind =]
theorem vg2Graph_adj (m n : ℕ) (u v : VG2Vertex m n) :
    (vg2Graph m n).Adj u v ↔
      Int.natAbs (u.1.1 - v.1.1) = 1 ∧ Int.natAbs (u.1.2 - v.1.2) = 1 :=
  Iff.rfl

instance instDecidableRelVg2GraphAdj (m n : ℕ) : DecidableRel (vg2Graph m n).Adj :=
  fun u v ↦ decidable_of_iff' _ (vg2Graph_adj m n u v)

end VG2

/-! ### Chebyshev ($\ell_\infty$) Metric, Connectedness, and Diameter Bounds -/

section ChebyshevMetric

private lemma boxParity_coord_step (x₁ x₂ X : ℤ) (D : ℕ)
    (hX : 2 ≤ X) (hx₁0 : 0 ≤ x₁) (hx₁X : x₁ ≤ X) (hx₂0 : 0 ≤ x₂) (hx₂X : x₂ ≤ X)
    (hDx : Int.natAbs (x₁ - x₂) ≤ D) (hD : 2 ≤ D ∨ x₁ ≠ x₂) :
    ∃ x' : ℤ, 0 ≤ x' ∧ x' ≤ X ∧
      Int.natAbs (x₁ - x') = 1 ∧ Int.natAbs (x' - x₂) ≤ D - 1 := by
  rcases lt_trichotomy x₁ x₂ with hlt | rfl | hgt
  · exact ⟨x₁ + 1, by omega, by omega, by omega, by omega⟩
  · by_cases hx0 : x₁ = 0
    · exact ⟨1, by omega, by omega, by omega, by omega⟩
    · exact ⟨x₁ - 1, by omega, by omega, by omega, by omega⟩
  · exact ⟨x₁ - 1, by omega, by omega, by omega, by omega⟩

private lemma boxParity_exists_walk_of_le {V : Type*} (G : SimpleGraph V) (coord : V → ℤ × ℤ)
    (hcoord_inj : Function.Injective coord) (X Y : ℤ) (p : ℤ)
    (hX : 2 ≤ X) (hY : 2 ≤ Y)
    (hmem : ∀ v : V, 0 ≤ (coord v).1 ∧ (coord v).1 ≤ X ∧
      0 ≤ (coord v).2 ∧ (coord v).2 ≤ Y ∧ ((coord v).1 + (coord v).2) % 2 = p)
    (hstep : ∀ u : V, ∀ q : ℤ × ℤ, 0 ≤ q.1 → q.1 ≤ X → 0 ≤ q.2 → q.2 ≤ Y →
      ((q.1 + q.2) % 2 = p) →
      Int.natAbs ((coord u).1 - q.1) = 1 → Int.natAbs ((coord u).2 - q.2) = 1 →
      ∃ v : V, coord v = q ∧ G.Adj u v) :
    ∀ (k : ℕ) (u v : V),
      max (Int.natAbs ((coord u).1 - (coord v).1))
        (Int.natAbs ((coord u).2 - (coord v).2)) ≤ k →
      ∃ w : G.Walk u v, w.length ≤ k
  | 0, u, v, hk => by
    have h1 : (coord u).1 = (coord v).1 := by omega
    have h2 : (coord u).2 = (coord v).2 := by omega
    obtain rfl : u = v := hcoord_inj (Prod.ext h1 h2)
    exact ⟨.nil, by simp⟩
  | k + 1, u, v, hk => by
    set D : ℕ := max (Int.natAbs ((coord u).1 - (coord v).1))
      (Int.natAbs ((coord u).2 - (coord v).2))
    by_cases hle : D ≤ k
    · obtain ⟨w, hw⟩ :=
        boxParity_exists_walk_of_le G coord hcoord_inj X Y p hX hY hmem hstep k u v hle
      exact ⟨w, by omega⟩
    · have hDeq : D = k + 1 := by omega
      obtain ⟨hx₁0, hx₁X, hy₁0, hy₁Y, hp₁⟩ := hmem u
      obtain ⟨hx₂0, hx₂X, hy₂0, hy₂Y, hp₂⟩ := hmem v
      have hDx_guard : 2 ≤ D ∨ (coord u).1 ≠ (coord v).1 := by
        by_cases heq : (coord u).1 = (coord v).1
        · left; rw [heq] at hp₁; omega
        · exact Or.inr heq
      have hDy_guard : 2 ≤ D ∨ (coord u).2 ≠ (coord v).2 := by
        by_cases heq : (coord u).2 = (coord v).2
        · left; rw [heq] at hp₁; omega
        · exact Or.inr heq
      obtain ⟨x', hx'0, hx'X, hdx, hdx'⟩ := boxParity_coord_step (coord u).1 (coord v).1 X D
        hX hx₁0 hx₁X hx₂0 hx₂X (le_max_left _ _) hDx_guard
      obtain ⟨y', hy'0, hy'X, hdy, hdy'⟩ := boxParity_coord_step (coord u).2 (coord v).2 Y D
        hY hy₁0 hy₁Y hy₂0 hy₂Y (le_max_right _ _) hDy_guard
      have hp' : (x' + y') % 2 = p := by omega
      obtain ⟨u', hu'c, hadj⟩ := hstep u (x', y') hx'0 hx'X hy'0 hy'X hp' hdx hdy
      have hk' : max (Int.natAbs ((coord u').1 - (coord v).1))
          (Int.natAbs ((coord u').2 - (coord v).2)) ≤ k := by
        rw [hu'c]; dsimp; omega
      obtain ⟨w', hw'⟩ := boxParity_exists_walk_of_le G coord hcoord_inj X Y p hX hY hmem hstep
        k u' v hk'
      exact ⟨.cons hadj w', by simp; omega⟩

private lemma boxParity_walk_lower_bound {V : Type*} (G : SimpleGraph V) (coord : V → ℤ × ℤ)
    (hadj : ∀ u v : V, G.Adj u v →
      Int.natAbs ((coord u).1 - (coord v).1) = 1 ∧
        Int.natAbs ((coord u).2 - (coord v).2) = 1)
    {u v : V} (w : G.Walk u v) :
    max (Int.natAbs ((coord u).1 - (coord v).1))
      (Int.natAbs ((coord u).2 - (coord v).2)) ≤ w.length := by
  induction w with
  | nil => simp
  | @cons a b c hab w' ih =>
    obtain ⟨h1, h2⟩ := hadj a b hab
    simp only [SimpleGraph.Walk.length_cons]
    omega

/-- General box-parity geodesic theorem for diagonal-step graphs: if `G` embeds into
$[0, X] \times [0, Y] \cap \{(x, y) : (x + y) \bmod 2 = p\}$ with $X, Y \ge 2$ such that
every unit diagonal step inside the box and parity class is an edge and every edge is a unit
diagonal step, then `G` is preconnected and its shortest-path distance equals the Chebyshev
($\ell_\infty$) distance. -/
theorem boxParity_preconnected_and_dist {V : Type*} (G : SimpleGraph V) (coord : V → ℤ × ℤ)
    (hcoord_inj : Function.Injective coord) (X Y : ℤ) (p : ℤ)
    (hX : 2 ≤ X) (hY : 2 ≤ Y)
    (hmem : ∀ v : V, 0 ≤ (coord v).1 ∧ (coord v).1 ≤ X ∧
      0 ≤ (coord v).2 ∧ (coord v).2 ≤ Y ∧ ((coord v).1 + (coord v).2) % 2 = p)
    (hstep : ∀ u : V, ∀ q : ℤ × ℤ, 0 ≤ q.1 → q.1 ≤ X → 0 ≤ q.2 → q.2 ≤ Y →
      ((q.1 + q.2) % 2 = p) →
      Int.natAbs ((coord u).1 - q.1) = 1 → Int.natAbs ((coord u).2 - q.2) = 1 →
      ∃ v : V, coord v = q ∧ G.Adj u v)
    (hadj : ∀ u v : V, G.Adj u v →
      Int.natAbs ((coord u).1 - (coord v).1) = 1 ∧
        Int.natAbs ((coord u).2 - (coord v).2) = 1) :
    G.Preconnected ∧ ∀ u v : V, G.dist u v =
      max (Int.natAbs ((coord u).1 - (coord v).1))
        (Int.natAbs ((coord u).2 - (coord v).2)) := by
  have hpre : G.Preconnected := fun u v ↦ by
    obtain ⟨w, -⟩ := boxParity_exists_walk_of_le G coord hcoord_inj X Y p hX hY hmem hstep _ u v
      le_rfl
    exact ⟨w⟩
  refine ⟨hpre, fun u v ↦ le_antisymm ?_ ?_⟩
  · obtain ⟨w, hw⟩ := boxParity_exists_walk_of_le G coord hcoord_inj X Y p hX hY hmem hstep _ u v
      le_rfl
    exact (SimpleGraph.dist_le w).trans hw
  · obtain ⟨w, hw⟩ := (hpre u v).exists_walk_length_eq_dist
    exact hw ▸ boxParity_walk_lower_bound G coord hadj w

private lemma vg1_boxParity_spec {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    (vg1Graph m n).Preconnected ∧ ∀ u v : VG1Vertex m n,
      (vg1Graph m n).dist u v =
        max (Int.natAbs (u.1.1 - v.1.1)) (Int.natAbs (u.1.2 - v.1.2)) := by
  refine boxParity_preconnected_and_dist (vg1Graph m n) Subtype.val Subtype.val_injective
    (2 * n) (2 * m) 1 (by omega) (by omega)
    (fun v ↦ (isVG1Vertex_iff m n v.1).mp v.2)
    (fun _u q hx0 hxn hy0 hym hpar hdx hdy ↦
      ⟨VG1Vertex.mkOfCoords q.1 q.2 hx0 hxn hy0 hym hpar, rfl,
        (vg1Graph_adj m n _ _).mpr ⟨hdx, hdy⟩⟩)
    (fun u v h ↦ (vg1Graph_adj m n u v).mp h)

private lemma vg2_boxParity_spec {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    (vg2Graph m n).Preconnected ∧ ∀ u v : VG2Vertex m n,
      (vg2Graph m n).dist u v =
        max (Int.natAbs (u.1.1 - v.1.1)) (Int.natAbs (u.1.2 - v.1.2)) := by
  refine boxParity_preconnected_and_dist (vg2Graph m n) Subtype.val Subtype.val_injective
    (2 * n - 2) (2 * m) 0 (by omega) (by omega)
    (fun v ↦ (isVG2Vertex_iff m n v.1).mp v.2)
    (fun _u q hx0 hxn hy0 hym hpar hdx hdy ↦
      ⟨VG2Vertex.mkOfCoords q.1 q.2 hx0 hxn hy0 hym hpar, rfl,
        (vg2Graph_adj m n _ _).mpr ⟨hdx, hdy⟩⟩)
    (fun u v h ↦ (vg2Graph_adj m n u v).mp h)

/-- For all $1 \le m \le n$, the Type I Villarceau grid `vg1Graph m n` is connected. -/
theorem connected_vg1Graph {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    (vg1Graph m n).Connected := by
  have : Nonempty (VG1Vertex m n) :=
    ⟨VG1Vertex.mkOfCoords 0 1 (by omega) (by omega) (by omega) (by omega) (by omega)⟩
  exact ⟨(vg1_boxParity_spec hm hmn).1⟩

/-- Exact shortest-path Chebyshev ($\ell_\infty$) metric on `vg1Graph m n` for $1 \le m \le n$:
the graph distance between `u` and `v` equals $\max(|u_1 - v_1|, |u_2 - v_2|)$. -/
theorem vg1Graph_dist {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (u v : VG1Vertex m n) :
    (vg1Graph m n).dist u v =
      max (Int.natAbs (u.1.1 - v.1.1)) (Int.natAbs (u.1.2 - v.1.2)) :=
  (vg1_boxParity_spec hm hmn).2 u v

/-- For all $1 \le m < n$, the Type II Villarceau grid `vg2Graph m n` is connected. -/
theorem connected_vg2Graph {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    (vg2Graph m n).Connected := by
  have : Nonempty (VG2Vertex m n) :=
    ⟨VG2Vertex.mkOfCoords 0 0 (by omega) (by omega) (by omega) (by omega) (by omega)⟩
  exact ⟨(vg2_boxParity_spec hm hmn).1⟩

/-- Exact shortest-path Chebyshev ($\ell_\infty$) metric on `vg2Graph m n` for $1 \le m < n$:
the graph distance between `u` and `v` equals $\max(|u_1 - v_1|, |u_2 - v_2|)$. -/
theorem vg2Graph_dist {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) (u v : VG2Vertex m n) :
    (vg2Graph m n).dist u v =
      max (Int.natAbs (u.1.1 - v.1.1)) (Int.natAbs (u.1.2 - v.1.2)) :=
  (vg2_boxParity_spec hm hmn).2 u v

/-- Diameter upper bound for `vg1Graph m n`: for $1 \le m \le n$, all pairwise distances are at
most $2n$. -/
theorem vg1Graph_dist_le {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (u v : VG1Vertex m n) :
    (vg1Graph m n).dist u v ≤ 2 * n := by
  rw [vg1Graph_dist hm hmn]
  have hu := (isVG1Vertex_iff m n u.1).mp u.2
  have hv := (isVG1Vertex_iff m n v.1).mp v.2
  omega

/-- Diameter attainment for `vg1Graph m n`: for $1 \le m \le n$, there exist vertices at
shortest-path distance $2n$, namely $(0, 1)$ and $(2n, 1)$. -/
theorem exists_vg1Graph_dist_eq_two_mul {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    ∃ u v : VG1Vertex m n, (vg1Graph m n).dist u v = 2 * n := by
  refine ⟨VG1Vertex.mkOfCoords 0 1 (by omega) (by omega) (by omega) (by omega) (by omega),
    VG1Vertex.mkOfCoords (2 * n) 1 (by omega) (by omega) (by omega) (by omega) (by omega), ?_⟩
  rw [vg1Graph_dist hm hmn]
  simp
  omega

/-- Diameter upper bound for `vg2Graph m n`: for $1 \le m < n$, all pairwise distances are at
most $2n - 2$. -/
theorem vg2Graph_dist_le {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) (u v : VG2Vertex m n) :
    (vg2Graph m n).dist u v ≤ 2 * n - 2 := by
  rw [vg2Graph_dist hm hmn]
  have hu := (isVG2Vertex_iff m n u.1).mp u.2
  have hv := (isVG2Vertex_iff m n v.1).mp v.2
  omega

/-- Diameter attainment for `vg2Graph m n`: for $1 \le m < n$, there exist vertices at
shortest-path distance $2n - 2$, namely $(0, 0)$ and $(2n - 2, 0)$. -/
theorem exists_vg2Graph_dist_eq_two_mul_sub_two {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    ∃ u v : VG2Vertex m n, (vg2Graph m n).dist u v = 2 * n - 2 := by
  refine ⟨VG2Vertex.mkOfCoords 0 0 (by omega) (by omega) (by omega) (by omega) (by omega),
    VG2Vertex.mkOfCoords (2 * n - 2) 0 (by omega) (by omega) (by omega) (by omega) (by omega), ?_⟩
  rw [vg2Graph_dist hm hmn]
  simp
  omega

/-- Exact extended diameter of `vg1Graph m n`: for $1 \le m \le n$,
`(vg1Graph m n).ediam = 2 * n`. -/
theorem ediam_vg1Graph {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    (vg1Graph m n).ediam = 2 * n := by
  have hconn := connected_vg1Graph hm hmn
  apply le_antisymm
  · refine SimpleGraph.ediam_le_of_edist_le fun u v ↦ ?_
    rw [← (hconn u v).coe_dist_eq_edist]
    exact_mod_cast vg1Graph_dist_le hm hmn u v
  · obtain ⟨u, v, huv⟩ := exists_vg1Graph_dist_eq_two_mul hm hmn
    calc ((2 * n : ℕ) : ℕ∞)
        = ((vg1Graph m n).dist u v : ℕ∞) := by rw [huv]
      _ = (vg1Graph m n).edist u v := (hconn u v).coe_dist_eq_edist
      _ ≤ (vg1Graph m n).ediam := SimpleGraph.edist_le_ediam

/-- Exact diameter of `vg1Graph m n`: for $1 \le m \le n$, `(vg1Graph m n).diam = 2 * n`. -/
theorem diam_vg1Graph {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    (vg1Graph m n).diam = 2 * n := by
  have hed := ediam_vg1Graph hm hmn
  have hne : (vg1Graph m n).ediam ≠ ⊤ := by rw [hed]; exact WithTop.natCast_ne_top _
  have hcast : ((vg1Graph m n).diam : ℕ∞) = 2 * n :=
    ((vg1Graph m n).natCast_diam_eq_ediam_iff.mpr hne).trans hed
  exact_mod_cast hcast

/-- Exact extended diameter of `vg2Graph m n`: for $1 \le m < n$,
`(vg2Graph m n).ediam = 2 * n - 2`. -/
theorem ediam_vg2Graph {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    (vg2Graph m n).ediam = ((2 * n - 2 : ℕ) : ℕ∞) := by
  have hconn := connected_vg2Graph hm hmn
  apply le_antisymm
  · refine SimpleGraph.ediam_le_of_edist_le fun u v ↦ ?_
    rw [← (hconn u v).coe_dist_eq_edist]
    exact_mod_cast vg2Graph_dist_le hm hmn u v
  · obtain ⟨u, v, huv⟩ := exists_vg2Graph_dist_eq_two_mul_sub_two hm hmn
    calc ((2 * n - 2 : ℕ) : ℕ∞)
        = ((vg2Graph m n).dist u v : ℕ∞) := by rw [huv]
      _ = (vg2Graph m n).edist u v := (hconn u v).coe_dist_eq_edist
      _ ≤ (vg2Graph m n).ediam := SimpleGraph.edist_le_ediam

/-- Exact diameter of `vg2Graph m n`: for $1 \le m < n$, `(vg2Graph m n).diam = 2 * n - 2`. -/
theorem diam_vg2Graph {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    (vg2Graph m n).diam = 2 * n - 2 := by
  have hed := ediam_vg2Graph hm hmn
  have hne : (vg2Graph m n).ediam ≠ ⊤ := by rw [hed]; exact WithTop.natCast_ne_top _
  have hcast : ((vg2Graph m n).diam : ℕ∞) = ((2 * n - 2 : ℕ) : ℕ∞) :=
    ((vg2Graph m n).natCast_diam_eq_ediam_iff.mpr hne).trans hed
  exact Nat.cast_injective hcast

end ChebyshevMetric

/-! ### Vertex Counts, Edge Counts, and Vertex Degrees -/

section CombinatorialInvariants

/-- Exact vertex count of $VG^1_{m,n}$: $|V(VG^1_{m,n})| = 2mn + m + n$. -/
theorem card_vg1Vertex (m n : ℕ) :
    Fintype.card (VG1Vertex m n) = 2 * m * n + m + n := by
  rw [Fintype.card_congr (vg1VertexEquiv m n)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- Exact vertex count of $VG^2_{m,n}$: for $1 \le m < n$, $|V(VG^2_{m,n})| = 2mn - m + n$. -/
theorem card_vg2Vertex {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    Fintype.card (VG2Vertex m n) = 2 * m * n - m + n := by
  rw [Fintype.card_congr (vg2VertexEquiv m n)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have hn1 : 1 ≤ n := by omega
  have hmn2 : m ≤ 2 * m * n := by nlinarith
  zify [hn1, hmn2]
  ring

private lemma card_unit_interval_neighbors (z Z : ℤ) :
    ((if 0 < z then ({z - 1} : Finset ℤ) else ∅) ∪
      (if z < Z then ({z + 1} : Finset ℤ) else ∅)).card =
      (if 0 < z then 1 else 0) + (if z < Z then 1 else 0) := by
  by_cases h1 : 0 < z <;> by_cases h2 : z < Z
  · simp only [h1, h2, ↓reduceIte, Finset.singleton_union]
    exact Finset.card_pair (by omega)
  · simp only [h1, h2, ↓reduceIte, Finset.union_empty, Finset.card_singleton]
  · simp only [h1, h2, ↓reduceIte, Finset.empty_union, Finset.card_singleton]
  · simp only [h1, h2, ↓reduceIte, Finset.union_empty, Finset.card_empty]

private lemma boxParity_degree_eq {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (coord : V → ℤ × ℤ)
    (hcoord_inj : Function.Injective coord) (X Y : ℤ) (p : ℤ)
    (hmem : ∀ v : V, 0 ≤ (coord v).1 ∧ (coord v).1 ≤ X ∧
      0 ≤ (coord v).2 ∧ (coord v).2 ≤ Y ∧ ((coord v).1 + (coord v).2) % 2 = p)
    (hadj_iff : ∀ u v : V, G.Adj u v ↔
      Int.natAbs ((coord u).1 - (coord v).1) = 1 ∧
        Int.natAbs ((coord u).2 - (coord v).2) = 1)
    (hstep : ∀ u : V, ∀ q : ℤ × ℤ, 0 ≤ q.1 → q.1 ≤ X → 0 ≤ q.2 → q.2 ≤ Y →
      ((q.1 + q.2) % 2 = p) →
      Int.natAbs ((coord u).1 - q.1) = 1 → Int.natAbs ((coord u).2 - q.2) = 1 →
      ∃ v : V, coord v = q ∧ G.Adj u v)
    (v : V) :
    G.degree v =
      ((if 0 < (coord v).1 then 1 else 0) + (if (coord v).1 < X then 1 else 0)) *
        ((if 0 < (coord v).2 then 1 else 0) + (if (coord v).2 < Y then 1 else 0)) := by
  classical
  obtain ⟨hx0, hxX, hy0, hyY, hp⟩ := hmem v
  let Sx : Finset ℤ :=
    (if 0 < (coord v).1 then {(coord v).1 - 1} else ∅) ∪
      (if (coord v).1 < X then {(coord v).1 + 1} else ∅)
  let Sy : Finset ℤ :=
    (if 0 < (coord v).2 then {(coord v).2 - 1} else ∅) ∪
      (if (coord v).2 < Y then {(coord v).2 + 1} else ∅)
  have himg : (G.neighborFinset v).image coord = Sx ×ˢ Sy := by
    ext ⟨qx, qy⟩
    have hmemSx : qx ∈ Sx ↔
        (0 < (coord v).1 ∧ qx = (coord v).1 - 1) ∨ ((coord v).1 < X ∧ qx = (coord v).1 + 1) := by
      dsimp [Sx]
      split_ifs <;> simp <;> omega
    have hmemSy : qy ∈ Sy ↔
        (0 < (coord v).2 ∧ qy = (coord v).2 - 1) ∨ ((coord v).2 < Y ∧ qy = (coord v).2 + 1) := by
      dsimp [Sy]
      split_ifs <;> simp <;> omega
    rw [Finset.mem_image, Finset.mem_product, hmemSx, hmemSy]
    simp only [SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨w, hvw, hwc⟩
      obtain ⟨hwx0, hwxX, hwy0, hwyY, _⟩ := hmem w
      obtain ⟨hdx, hdy⟩ := (hadj_iff v w).mp hvw
      have hwx : (coord w).1 = qx := congrArg Prod.fst hwc
      have hwy : (coord w).2 = qy := congrArg Prod.snd hwc
      refine ⟨?_, ?_⟩
      · by_cases hlt : (coord w).1 < (coord v).1
        · exact Or.inl ⟨by omega, by omega⟩
        · exact Or.inr ⟨by omega, by omega⟩
      · by_cases hlt : (coord w).2 < (coord v).2
        · exact Or.inl ⟨by omega, by omega⟩
        · exact Or.inr ⟨by omega, by omega⟩
    · rintro ⟨⟨hxlt, hx1⟩ | ⟨hxlt, hx1⟩, ⟨hylt, hy1⟩ | ⟨hylt, hy1⟩⟩
      all_goals
        obtain ⟨w, hwc, hvw⟩ := hstep v (qx, qy) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega)
        exact ⟨w, hvw, hwc⟩
  rw [← G.card_neighborFinset_eq_degree, ← Finset.card_image_of_injective _ hcoord_inj,
    himg, Finset.card_product,
    card_unit_interval_neighbors (coord v).1 X,
    card_unit_interval_neighbors (coord v).2 Y]

/-- Product formula for the vertex degree in `vg1Graph m n`. -/
theorem vg1Graph_degree_eq (m n : ℕ) (v : VG1Vertex m n) :
    (vg1Graph m n).degree v =
      ((if 0 < v.1.1 then 1 else 0) + (if v.1.1 < 2 * n then 1 else 0)) *
        ((if 0 < v.1.2 then 1 else 0) + (if v.1.2 < 2 * m then 1 else 0)) :=
  boxParity_degree_eq (vg1Graph m n) Subtype.val Subtype.val_injective (2 * n) (2 * m) 1
    (fun u ↦ (isVG1Vertex_iff m n u.1).mp u.2)
    (vg1Graph_adj m n)
    (fun _u q hx0 hxn hy0 hym hpar hdx hdy ↦
      ⟨VG1Vertex.mkOfCoords q.1 q.2 hx0 hxn hy0 hym hpar, rfl,
        (vg1Graph_adj m n _ _).mpr ⟨hdx, hdy⟩⟩)
    v

/-- Every vertex of `vg1Graph m n` ($1 \le m \le n$) has degree $2$ or $4$. -/
theorem vg1Graph_degree_mem {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (v : VG1Vertex m n) :
    (vg1Graph m n).degree v = 2 ∨ (vg1Graph m n).degree v = 4 := by
  rw [vg1Graph_degree_eq]
  have hv := (isVG1Vertex_iff m n v.1).mp v.2
  split_ifs <;> omega

/-- Boundary characterization of vertices of degree at most $3$ in `vg1Graph m n` ($1 \le m \le n$):
a vertex has degree at most $3$ (equivalently degree $2$) if and only if it lies on the boundary
of the bounding rectangle $[0, 2n] \times [0, 2m]$. -/
theorem vg1Graph_degree_le_three_iff {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (v : VG1Vertex m n) :
    (vg1Graph m n).degree v ≤ 3 ↔
      v.1.1 = 0 ∨ v.1.1 = 2 * n ∨ v.1.2 = 0 ∨ v.1.2 = 2 * m := by
  rw [vg1Graph_degree_eq]
  have hv := (isVG1Vertex_iff m n v.1).mp v.2
  split_ifs <;> omega

/-- For $1 \le m \le n$, `vg1Graph m n` contains a vertex of degree $2$, namely $(0, 1)$. -/
theorem exists_vg1Graph_degree_eq_two {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    ∃ v : VG1Vertex m n, (vg1Graph m n).degree v = 2 := by
  refine ⟨VG1Vertex.mkOfCoords 0 1 (by omega) (by omega) (by omega) (by omega) (by omega), ?_⟩
  rw [vg1Graph_degree_eq]
  have h1 : (0 : ℤ) < 2 * n := by omega
  have h2 : (1 : ℤ) < 2 * m := by omega
  simp [h1, h2]

/-- For $1 \le m$ and $2 \le n$, `vg1Graph m n` contains a vertex of degree $4$, namely
$(2, 1)$. -/
theorem exists_vg1Graph_degree_eq_four {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n) :
    ∃ v : VG1Vertex m n, (vg1Graph m n).degree v = 4 := by
  refine ⟨VG1Vertex.mkOfCoords 2 1 (by omega) (by omega) (by omega) (by omega) (by omega), ?_⟩
  rw [vg1Graph_degree_eq]
  have h1 : (2 : ℤ) < 2 * n := by omega
  have h2 : (1 : ℤ) < 2 * m := by omega
  simp [h1, h2]

private lemma vg1Vertex_eq_mkOfCoords {m n : ℕ} (u : VG1Vertex m n) {x y : ℤ}
    (hx0 : 0 ≤ x) (hxn : x ≤ 2 * n) (hy0 : 0 ≤ y) (hym : y ≤ 2 * m)
    (hpar : (x + y) % 2 = 1) (hx : x = u.1.1) (hy : y = u.1.2) :
    VG1Vertex.mkOfCoords x y hx0 hxn hy0 hym hpar = u :=
  VG1Vertex.ext (Prod.ext hx hy)

/-- Explicit equivalence between the edge set of `vg1Graph m n` and the unit squares
$\mathrm{Fin}(2n) \times \mathrm{Fin}(2m)$ of the bounding box. -/
def vg1GraphEdgeEquiv (m n : ℕ) :
    (vg1Graph m n).edgeSet ≃ Fin (2 * n) × Fin (2 * m) where
  toFun e :=
    let p : ℕ × ℕ := Sym2.lift ⟨fun u v : VG1Vertex m n ↦
      (min u.1.1.toNat v.1.1.toNat, min u.1.2.toNat v.1.2.toNat),
      fun _ _ ↦ Prod.ext (min_comm _ _) (min_comm _ _)⟩ e.1
    have hp : p.1 < 2 * n ∧ p.2 < 2 * m := by
      rcases e with ⟨s, hs⟩
      induction s using Sym2.ind with
      | _ u v =>
        have hu := (isVG1Vertex_iff m n u.1).mp u.2
        have hv := (isVG1Vertex_iff m n v.1).mp v.2
        have hadj := (vg1Graph_adj m n u v).mp ((vg1Graph m n).mem_edgeSet.mp hs)
        dsimp [p]
        omega
    (⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩)
  invFun
    | (k, l) =>
      if hpar : ((k.1 : ℤ) + (l.1 : ℤ)) % 2 = 1 then
        let u := VG1Vertex.mkOfCoords k.1 l.1 (by omega) (by omega) (by omega) (by omega) hpar
        let v := VG1Vertex.mkOfCoords (k.1 + 1) (l.1 + 1)
          (by omega) (by omega) (by omega) (by omega) (by omega)
        ⟨s(u, v), (vg1Graph m n).mem_edgeSet.mpr ((vg1Graph_adj m n u v).mpr (by simp [u, v]))⟩
      else
        let u := VG1Vertex.mkOfCoords (k.1 + 1) l.1
          (by omega) (by omega) (by omega) (by omega) (by omega)
        let v := VG1Vertex.mkOfCoords k.1 (l.1 + 1)
          (by omega) (by omega) (by omega) (by omega) (by omega)
        ⟨s(u, v), (vg1Graph m n).mem_edgeSet.mpr ((vg1Graph_adj m n u v).mpr (by simp [u, v]))⟩
  left_inv e := by
    rcases e with ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ u v =>
      have hu := (isVG1Vertex_iff m n u.1).mp u.2
      have hv := (isVG1Vertex_iff m n v.1).mp v.2
      have hadj := (vg1Graph_adj m n u v).mp ((vg1Graph m n).mem_edgeSet.mp hs)
      dsimp
      have hkx : ((min u.1.1.toNat v.1.1.toNat : ℕ) : ℤ) = min u.1.1 v.1.1 := by omega
      have hky : ((min u.1.2.toNat v.1.2.toNat : ℕ) : ℤ) = min u.1.2 v.1.2 := by omega
      split_ifs with hpar
      · by_cases hlt : u.1.1 < v.1.1
        · refine Subtype.ext_iff.mpr (congrArg₂ (fun x y : VG1Vertex m n ↦ s(x, y)) ?_ ?_) <;>
            exact vg1Vertex_eq_mkOfCoords _ _ _ _ _ _ (by omega) (by omega)
        · refine Subtype.ext_iff.mpr (sym2_mk_eq_swap ?_ ?_) <;>
            exact vg1Vertex_eq_mkOfCoords _ _ _ _ _ _ (by omega) (by omega)
      · by_cases hlt : v.1.1 < u.1.1
        · refine Subtype.ext_iff.mpr (congrArg₂ (fun x y : VG1Vertex m n ↦ s(x, y)) ?_ ?_) <;>
            exact vg1Vertex_eq_mkOfCoords _ _ _ _ _ _ (by omega) (by omega)
        · refine Subtype.ext_iff.mpr (sym2_mk_eq_swap ?_ ?_) <;>
            exact vg1Vertex_eq_mkOfCoords _ _ _ _ _ _ (by omega) (by omega)
  right_inv
    | (k, l) => by
      dsimp
      split_ifs with hpar
      · refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
        · dsimp only [Sym2.lift_mk, VG1Vertex.mkOfCoords_fst]; omega
        · dsimp only [Sym2.lift_mk, VG1Vertex.mkOfCoords_snd]; omega
      · refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
        · dsimp only [Sym2.lift_mk, VG1Vertex.mkOfCoords_fst]; omega
        · dsimp only [Sym2.lift_mk, VG1Vertex.mkOfCoords_snd]; omega

/-- Exact edge count of $VG^1_{m,n}$: $|E(VG^1_{m,n})| = 4mn$. -/
theorem card_edgeFinset_vg1Graph (m n : ℕ) :
    (vg1Graph m n).edgeFinset.card = 4 * m * n := by
  rw [SimpleGraph.edgeFinset, Set.toFinset_card, Fintype.card_congr (vg1GraphEdgeEquiv m n)]
  simp only [Fintype.card_prod, Fintype.card_fin]
  ring

/-- Product formula for the vertex degree in `vg2Graph m n`. -/
theorem vg2Graph_degree_eq (m n : ℕ) (v : VG2Vertex m n) :
    (vg2Graph m n).degree v =
      ((if 0 < v.1.1 then 1 else 0) + (if v.1.1 < 2 * n - 2 then 1 else 0)) *
        ((if 0 < v.1.2 then 1 else 0) + (if v.1.2 < 2 * m then 1 else 0)) :=
  boxParity_degree_eq (vg2Graph m n) Subtype.val Subtype.val_injective (2 * n - 2) (2 * m) 0
    (fun u ↦ (isVG2Vertex_iff m n u.1).mp u.2)
    (vg2Graph_adj m n)
    (fun _u q hx0 hxn hy0 hym hpar hdx hdy ↦
      ⟨VG2Vertex.mkOfCoords q.1 q.2 hx0 hxn hy0 hym hpar, rfl,
        (vg2Graph_adj m n _ _).mpr ⟨hdx, hdy⟩⟩)
    v

/-- Every vertex of `vg2Graph m n` ($1 \le m < n$) has degree $1$, $2$, or $4$. -/
theorem vg2Graph_degree_mem {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) (v : VG2Vertex m n) :
    (vg2Graph m n).degree v = 1 ∨
      (vg2Graph m n).degree v = 2 ∨
      (vg2Graph m n).degree v = 4 := by
  rw [vg2Graph_degree_eq]
  have hv := (isVG2Vertex_iff m n v.1).mp v.2
  split_ifs <;> omega

/-- Boundary characterization of vertices of degree at most $3$ in `vg2Graph m n` ($1 \le m < n$):
a vertex has degree at most $3$ (equivalently degree $1$ or $2$) if and only if it lies on the
boundary of the bounding rectangle $[0, 2n - 2] \times [0, 2m]$. -/
theorem vg2Graph_degree_le_three_iff {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) (v : VG2Vertex m n) :
    (vg2Graph m n).degree v ≤ 3 ↔
      v.1.1 = 0 ∨ v.1.1 = 2 * n - 2 ∨ v.1.2 = 0 ∨ v.1.2 = 2 * m := by
  rw [vg2Graph_degree_eq]
  have hv := (isVG2Vertex_iff m n v.1).mp v.2
  split_ifs <;> omega

/-- For $1 \le m < n$, `vg2Graph m n` contains a vertex of degree $1$, namely $(0, 0)$. -/
theorem exists_vg2Graph_degree_eq_one {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    ∃ v : VG2Vertex m n, (vg2Graph m n).degree v = 1 := by
  have hn2 : 2 ≤ n := by omega
  refine ⟨VG2Vertex.mkOfCoords 0 0 (by omega) (by omega) (by omega) (by omega) (by omega), ?_⟩
  rw [vg2Graph_degree_eq]
  have h1 : (0 : ℤ) < 2 * n - 2 := by omega
  have h2 : (0 : ℤ) < 2 * m := by omega
  simp only [VG2Vertex.mkOfCoords_fst, VG2Vertex.mkOfCoords_snd, lt_self_iff_false,
    ↓reduceIte, h1, h2]

/-- For $1 \le m < n$, `vg2Graph m n` contains a vertex of degree $4$, namely $(1, 1)$. -/
theorem exists_vg2Graph_degree_eq_four {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    ∃ v : VG2Vertex m n, (vg2Graph m n).degree v = 4 := by
  have hn2 : 2 ≤ n := by omega
  refine ⟨VG2Vertex.mkOfCoords 1 1 (by omega) (by omega) (by omega) (by omega) (by omega), ?_⟩
  rw [vg2Graph_degree_eq]
  have h0 : (0 : ℤ) < 1 := by omega
  have h1 : (1 : ℤ) < 2 * n - 2 := by omega
  have h2 : (1 : ℤ) < 2 * m := by omega
  simp only [VG2Vertex.mkOfCoords_fst, VG2Vertex.mkOfCoords_snd, h0, h1, h2, ↓reduceIte]

/-- For $1 \le m$ and $3 \le n$, `vg2Graph m n` contains a vertex of degree $2$, namely
$(2, 0)$. -/
theorem exists_vg2Graph_degree_eq_two {m n : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n) :
    ∃ v : VG2Vertex m n, (vg2Graph m n).degree v = 2 := by
  refine ⟨VG2Vertex.mkOfCoords 2 0 (by omega) (by omega) (by omega) (by omega) (by omega), ?_⟩
  rw [vg2Graph_degree_eq]
  have h0 : (0 : ℤ) < 2 := by omega
  have h1 : (2 : ℤ) < 2 * n - 2 := by omega
  have h2 : (0 : ℤ) < 2 * m := by omega
  simp only [VG2Vertex.mkOfCoords_fst, VG2Vertex.mkOfCoords_snd, lt_self_iff_false,
    ↓reduceIte, h0, h1, h2]

private lemma vg2Vertex_eq_mkOfCoords {m n : ℕ} (u : VG2Vertex m n) {x y : ℤ}
    (hx0 : 0 ≤ x) (hxn : x ≤ 2 * n - 2) (hy0 : 0 ≤ y) (hym : y ≤ 2 * m)
    (hpar : (x + y) % 2 = 0) (hx : x = u.1.1) (hy : y = u.1.2) :
    VG2Vertex.mkOfCoords x y hx0 hxn hy0 hym hpar = u :=
  VG2Vertex.ext (Prod.ext hx hy)

/-- Explicit equivalence between the edge set of `vg2Graph m n` and the unit squares
$\mathrm{Fin}(2n - 2) \times \mathrm{Fin}(2m)$ of the bounding box. -/
def vg2GraphEdgeEquiv (m n : ℕ) :
    (vg2Graph m n).edgeSet ≃ Fin (2 * n - 2) × Fin (2 * m) where
  toFun e :=
    let p : ℕ × ℕ := Sym2.lift ⟨fun u v : VG2Vertex m n ↦
      (min u.1.1.toNat v.1.1.toNat, min u.1.2.toNat v.1.2.toNat),
      fun _ _ ↦ Prod.ext (min_comm _ _) (min_comm _ _)⟩ e.1
    have hp : p.1 < 2 * n - 2 ∧ p.2 < 2 * m := by
      rcases e with ⟨s, hs⟩
      induction s using Sym2.ind with
      | _ u v =>
        have hu := (isVG2Vertex_iff m n u.1).mp u.2
        have hv := (isVG2Vertex_iff m n v.1).mp v.2
        have hadj := (vg2Graph_adj m n u v).mp ((vg2Graph m n).mem_edgeSet.mp hs)
        dsimp [p]
        omega
    (⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩)
  invFun
    | (k, l) =>
      if hpar : ((k.1 : ℤ) + (l.1 : ℤ)) % 2 = 0 then
        let u := VG2Vertex.mkOfCoords k.1 l.1 (by omega) (by omega) (by omega) (by omega) hpar
        let v := VG2Vertex.mkOfCoords (k.1 + 1) (l.1 + 1)
          (by omega) (by omega) (by omega) (by omega) (by omega)
        ⟨s(u, v), (vg2Graph m n).mem_edgeSet.mpr ((vg2Graph_adj m n u v).mpr (by simp [u, v]))⟩
      else
        let u := VG2Vertex.mkOfCoords (k.1 + 1) l.1
          (by omega) (by omega) (by omega) (by omega) (by omega)
        let v := VG2Vertex.mkOfCoords k.1 (l.1 + 1)
          (by omega) (by omega) (by omega) (by omega) (by omega)
        ⟨s(u, v), (vg2Graph m n).mem_edgeSet.mpr ((vg2Graph_adj m n u v).mpr (by simp [u, v]))⟩
  left_inv e := by
    rcases e with ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ u v =>
      have hu := (isVG2Vertex_iff m n u.1).mp u.2
      have hv := (isVG2Vertex_iff m n v.1).mp v.2
      have hadj := (vg2Graph_adj m n u v).mp ((vg2Graph m n).mem_edgeSet.mp hs)
      dsimp
      have hkx : ((min u.1.1.toNat v.1.1.toNat : ℕ) : ℤ) = min u.1.1 v.1.1 := by omega
      have hky : ((min u.1.2.toNat v.1.2.toNat : ℕ) : ℤ) = min u.1.2 v.1.2 := by omega
      split_ifs with hpar
      · by_cases hlt : u.1.1 < v.1.1
        · refine Subtype.ext_iff.mpr (congrArg₂ (fun x y : VG2Vertex m n ↦ s(x, y)) ?_ ?_) <;>
            exact vg2Vertex_eq_mkOfCoords _ _ _ _ _ _ (by omega) (by omega)
        · refine Subtype.ext_iff.mpr (sym2_mk_eq_swap ?_ ?_) <;>
            exact vg2Vertex_eq_mkOfCoords _ _ _ _ _ _ (by omega) (by omega)
      · by_cases hlt : v.1.1 < u.1.1
        · refine Subtype.ext_iff.mpr (congrArg₂ (fun x y : VG2Vertex m n ↦ s(x, y)) ?_ ?_) <;>
            exact vg2Vertex_eq_mkOfCoords _ _ _ _ _ _ (by omega) (by omega)
        · refine Subtype.ext_iff.mpr (sym2_mk_eq_swap ?_ ?_) <;>
            exact vg2Vertex_eq_mkOfCoords _ _ _ _ _ _ (by omega) (by omega)
  right_inv
    | (k, l) => by
      dsimp
      split_ifs with hpar
      · refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
        · dsimp only [Sym2.lift_mk, VG2Vertex.mkOfCoords_fst]; omega
        · dsimp only [Sym2.lift_mk, VG2Vertex.mkOfCoords_snd]; omega
      · refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
        · dsimp only [Sym2.lift_mk, VG2Vertex.mkOfCoords_fst]; omega
        · dsimp only [Sym2.lift_mk, VG2Vertex.mkOfCoords_snd]; omega

/-- Exact edge count of $VG^2_{m,n}$: for $1 \le n$, $|E(VG^2_{m,n})| = 4m(n - 1)$. -/
theorem card_edgeFinset_vg2Graph {m n : ℕ} (hn : 1 ≤ n) :
    (vg2Graph m n).edgeFinset.card = 4 * m * (n - 1) := by
  rw [SimpleGraph.edgeFinset, Set.toFinset_card, Fintype.card_congr (vg2GraphEdgeEquiv m n)]
  simp only [Fintype.card_prod, Fintype.card_fin]
  have hn2 : 2 ≤ 2 * n := by omega
  zify [hn, hn2]
  ring

end CombinatorialInvariants

/-! ### Reflection Automorphisms -/

section Automorphisms

/-- Horizontal reflection automorphism $(x, y) \mapsto (2n - x, y)$ of `vg1Graph m n`. -/
def vg1ReflectX (m n : ℕ) : vg1Graph m n ≃g vg1Graph m n where
  toFun v :=
    have hv := (isVG1Vertex_iff m n v.1).mp v.2
    VG1Vertex.mkOfCoords (2 * n - v.1.1) v.1.2
      (by omega) (by omega) (by omega) (by omega) (by omega)
  invFun v :=
    have hv := (isVG1Vertex_iff m n v.1).mp v.2
    VG1Vertex.mkOfCoords (2 * n - v.1.1) v.1.2
      (by omega) (by omega) (by omega) (by omega) (by omega)
  left_inv v := by
    apply VG1Vertex.ext; ext <;> simp
  right_inv v := by
    apply VG1Vertex.ext; ext <;> simp
  map_rel_iff' {u v} := by
    simp only [Equiv.coe_fn_mk, vg1Graph_adj, VG1Vertex.mkOfCoords_fst, VG1Vertex.mkOfCoords_snd]
    have hsub : 2 * (n : ℤ) - u.1.1 - (2 * (n : ℤ) - v.1.1) = v.1.1 - u.1.1 := by ring
    rw [hsub, natAbs_sub_comm v.1.1 u.1.1]

/-- Coordinate evaluation of `vg1ReflectX`. -/
@[simp, grind =]
theorem vg1ReflectX_apply (m n : ℕ) (v : VG1Vertex m n) :
    (vg1ReflectX m n v).1 = (2 * (n : ℤ) - v.1.1, v.1.2) := rfl

/-- Involution identity for `vg1ReflectX`. -/
@[simp]
theorem vg1ReflectX_symm (m n : ℕ) :
    (vg1ReflectX m n).symm = vg1ReflectX m n := rfl

/-- Vertical reflection automorphism $(x, y) \mapsto (x, 2m - y)$ of `vg1Graph m n`. -/
def vg1ReflectY (m n : ℕ) : vg1Graph m n ≃g vg1Graph m n where
  toFun v :=
    have hv := (isVG1Vertex_iff m n v.1).mp v.2
    VG1Vertex.mkOfCoords v.1.1 (2 * m - v.1.2)
      (by omega) (by omega) (by omega) (by omega) (by omega)
  invFun v :=
    have hv := (isVG1Vertex_iff m n v.1).mp v.2
    VG1Vertex.mkOfCoords v.1.1 (2 * m - v.1.2)
      (by omega) (by omega) (by omega) (by omega) (by omega)
  left_inv v := by
    apply VG1Vertex.ext; ext <;> simp
  right_inv v := by
    apply VG1Vertex.ext; ext <;> simp
  map_rel_iff' {u v} := by
    simp only [Equiv.coe_fn_mk, vg1Graph_adj, VG1Vertex.mkOfCoords_fst, VG1Vertex.mkOfCoords_snd]
    have hsub : 2 * (m : ℤ) - u.1.2 - (2 * (m : ℤ) - v.1.2) = v.1.2 - u.1.2 := by ring
    rw [hsub, natAbs_sub_comm v.1.2 u.1.2]

/-- Coordinate evaluation of `vg1ReflectY`. -/
@[simp, grind =]
theorem vg1ReflectY_apply (m n : ℕ) (v : VG1Vertex m n) :
    (vg1ReflectY m n v).1 = (v.1.1, 2 * (m : ℤ) - v.1.2) := rfl

/-- Involution identity for `vg1ReflectY`. -/
@[simp]
theorem vg1ReflectY_symm (m n : ℕ) :
    (vg1ReflectY m n).symm = vg1ReflectY m n := rfl

/-- Horizontal reflection automorphism $(x, y) \mapsto (2n - 2 - x, y)$ of `vg2Graph m n`. -/
def vg2ReflectX (m n : ℕ) : vg2Graph m n ≃g vg2Graph m n where
  toFun v :=
    have hv := (isVG2Vertex_iff m n v.1).mp v.2
    VG2Vertex.mkOfCoords (2 * n - 2 - v.1.1) v.1.2
      (by omega) (by omega) (by omega) (by omega) (by omega)
  invFun v :=
    have hv := (isVG2Vertex_iff m n v.1).mp v.2
    VG2Vertex.mkOfCoords (2 * n - 2 - v.1.1) v.1.2
      (by omega) (by omega) (by omega) (by omega) (by omega)
  left_inv v := by
    apply VG2Vertex.ext; ext <;> simp
  right_inv v := by
    apply VG2Vertex.ext; ext <;> simp
  map_rel_iff' {u v} := by
    simp only [Equiv.coe_fn_mk, vg2Graph_adj, VG2Vertex.mkOfCoords_fst, VG2Vertex.mkOfCoords_snd]
    have hsub : 2 * (n : ℤ) - 2 - u.1.1 - (2 * (n : ℤ) - 2 - v.1.1) = v.1.1 - u.1.1 := by ring
    rw [hsub, natAbs_sub_comm v.1.1 u.1.1]

/-- Coordinate evaluation of `vg2ReflectX`. -/
@[simp, grind =]
theorem vg2ReflectX_apply (m n : ℕ) (v : VG2Vertex m n) :
    (vg2ReflectX m n v).1 = (2 * (n : ℤ) - 2 - v.1.1, v.1.2) := rfl

/-- Involution identity for `vg2ReflectX`. -/
@[simp]
theorem vg2ReflectX_symm (m n : ℕ) :
    (vg2ReflectX m n).symm = vg2ReflectX m n := rfl

/-- Vertical reflection automorphism $(x, y) \mapsto (x, 2m - y)$ of `vg2Graph m n`. -/
def vg2ReflectY (m n : ℕ) : vg2Graph m n ≃g vg2Graph m n where
  toFun v :=
    have hv := (isVG2Vertex_iff m n v.1).mp v.2
    VG2Vertex.mkOfCoords v.1.1 (2 * m - v.1.2)
      (by omega) (by omega) (by omega) (by omega) (by omega)
  invFun v :=
    have hv := (isVG2Vertex_iff m n v.1).mp v.2
    VG2Vertex.mkOfCoords v.1.1 (2 * m - v.1.2)
      (by omega) (by omega) (by omega) (by omega) (by omega)
  left_inv v := by
    apply VG2Vertex.ext; ext <;> simp
  right_inv v := by
    apply VG2Vertex.ext; ext <;> simp
  map_rel_iff' {u v} := by
    simp only [Equiv.coe_fn_mk, vg2Graph_adj, VG2Vertex.mkOfCoords_fst, VG2Vertex.mkOfCoords_snd]
    have hsub : 2 * (m : ℤ) - u.1.2 - (2 * (m : ℤ) - v.1.2) = v.1.2 - u.1.2 := by ring
    rw [hsub, natAbs_sub_comm v.1.2 u.1.2]

/-- Coordinate evaluation of `vg2ReflectY`. -/
@[simp, grind =]
theorem vg2ReflectY_apply (m n : ℕ) (v : VG2Vertex m n) :
    (vg2ReflectY m n v).1 = (v.1.1, 2 * (m : ℤ) - v.1.2) := rfl

/-- Involution identity for `vg2ReflectY`. -/
@[simp]
theorem vg2ReflectY_symm (m n : ℕ) :
    (vg2ReflectY m n).symm = vg2ReflectY m n := rfl

end Automorphisms

end Papers.arxiv_2410_08662
