module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Pasupathi, "Box dimension of fractal
   functions on attractors", arXiv:2410.03144 (v1), https://arxiv.org/abs/2410.03144. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.IteratedFunctionSystem.PostCriticallyFinite
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.Topology.MetricSpace.HausdorffDimension

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Data.Set.Card

/-!
# Rectangular Grid Partitions and Signed Coordinate IFS Maps

This module develops rectangular grid partitions on $m$-dimensional boxes
$K = \prod_{u=1}^m [x_{u,0}, x_{u,n_u}] \subseteq \mathbb{R}^m$ and their signed coordinate-wise
affine IFS branches $l_i : \mathbb{R}^m \to \mathbb{R}^m$, including self-tiling, hyperbolicity,
contracting similarities, and the one-dimensional post-critically finite (p.c.f.) boundary
theorem.

## Main declarations

- `Papers.«arxiv-2410.03144».CubeGrid`, `Papers.«arxiv-2410.03144».uniformCubeGrid`,
  `Papers.«arxiv-2410.03144».unitSquareGrid`, `Papers.«arxiv-2410.03144».unitIntervalGrid`,
  `Papers.«arxiv-2410.03144».intervalCubeGrid`, `Papers.«arxiv-2410.03144».CubeIndex`:
  rectangular grid partitions on $\mathbb{R}^m$, concrete constructors, and sub-box indices.
- `Papers.«arxiv-2410.03144».cubeLeftEndpoint`, `Papers.«arxiv-2410.03144».cubeRightEndpoint`,
  `Papers.«arxiv-2410.03144».cubeSideLength`, `Papers.«arxiv-2410.03144».cubeMinSide`,
  `Papers.«arxiv-2410.03144».cubeBox`, `Papers.«arxiv-2410.03144».cubeCorners`,
  `Papers.«arxiv-2410.03144».cubeGridSet`, `Papers.«arxiv-2410.03144».dimH_cubeBox`:
  box geometry, corner set $V_0$, grid vertex set $V$, compactness, connectedness, and exact
  Hausdorff dimension $\dim_{\mathrm{H}}(K) = m$.
- `Papers.«arxiv-2410.03144».cubeCoordRatio`, `Papers.«arxiv-2410.03144».cubeCoordMap`,
  `Papers.«arxiv-2410.03144».cubeCoordInvMap`, `Papers.«arxiv-2410.03144».cubeIFSMap`,
  `Papers.«arxiv-2410.03144».cubeIFSInvMap`: signed coordinate maps $l_{u,i_u}$ and product
  branches $l_i$ with inverses, self-tiling $K = \bigcup_i l_i(K)$ and $V = \bigcup_i l_i(V_0)$,
  hyperbolicity, contracting-similarity characterizations, and the one-dimensional p.c.f.
  boundary theorem ($V_0^* = \{x_{1,0}, x_{1,n_1}\}$).

## Source correspondence

- `arXiv:2410.03144v1`, Section 3, Case 2 (`boxdimfifa.tex`, lines 262–296): rectangular grid
  data $V$, corner set $V_0$, domain $K = \prod_{u=1}^m [x_{u,0}, x_{u,n_u}]$, signed coordinate
  maps $l_{u,i_u}$ and product maps $l_i$, and Case 2(i) one-dimensional p.c.f. self-similar
  interval structure.
- `arXiv:2410.03144v1`, Section 4, Theorem 4.2 and Corollary 4.1 (`boxdimfifa.tex`,
  lines 460–505): minimum box side length $|K|_0$ and coordinate ratios $r_{u,i_u}$.

-/

@[expose] public section

namespace Papers.arxiv_2410_03144

open Set TopologicalSpace Metric MeasureTheory
open scoped NNReal ENNReal

section CubeGridAndGeometry

/-- Rectangular grid partition of $K = \prod_{u=1}^m [x_{u,0}, x_{u,n_u}] \subseteq \mathbb{R}^m$
with $n_u \ge 1$ subintervals and strictly increasing nodes $x_{u,0} < \dots < x_{u,n_u}$. -/
structure CubeGrid (m : ℕ) where
  /-- Number $n_u \ge 1$ of grid subintervals along coordinate $u$. -/
  subdiv : Fin m → ℕ
  /-- Positivity $1 \le n_u$ of the subdivision count in every coordinate. -/
  one_le_subdiv : ∀ u : Fin m, 1 ≤ subdiv u
  /-- Strictly increasing coordinate nodes $x_{u,0} < \dots < x_{u,n_u}$. -/
  nodes : ∀ u : Fin m, Fin (subdiv u + 1) → ℝ
  /-- Strict monotonicity of the node sequence along each coordinate axis. -/
  strictMono_nodes : ∀ u : Fin m, StrictMono (nodes u)

/-- Uniform $n$-subdivision rectangular grid on $\prod_{u=1}^m [a_u, b_u]$ with $n \ge 1$ and
$a_u < b_u$ for every $u \in \mathrm{Fin}\,m$. -/
noncomputable def uniformCubeGrid (m n : ℕ) (hn : 1 ≤ n) (a b : Fin m → ℝ)
    (hab : ∀ u : Fin m, a u < b u) : CubeGrid m where
  subdiv := fun _ ↦ n
  one_le_subdiv := fun _ ↦ hn
  nodes := fun u k ↦ a u + (k : ℝ) * (b u - a u) / (n : ℝ)
  strictMono_nodes := fun u j₁ j₂ hj ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hn).bot_lt
    have hlt : (j₁ : ℝ) * (b u - a u) < (j₂ : ℝ) * (b u - a u) :=
      mul_lt_mul_of_pos_right (by exact_mod_cast hj) (sub_pos.mpr (hab u))
    have hdiv := add_lt_add_right (div_lt_div_of_pos_right hlt hn_pos) (a u)
    change a u + (j₁ : ℝ) * (b u - a u) / (n : ℝ) < a u + (j₂ : ℝ) * (b u - a u) / (n : ℝ)
    linarith

@[simp, grind =]
lemma uniformCubeGrid_subdiv (m n : ℕ) (hn : 1 ≤ n) (a b : Fin m → ℝ)
    (hab : ∀ u : Fin m, a u < b u) (u : Fin m) :
    (uniformCubeGrid m n hn a b hab).subdiv u = n := rfl

@[simp, grind =]
lemma uniformCubeGrid_nodes (m n : ℕ) (hn : 1 ≤ n) (a b : Fin m → ℝ)
    (hab : ∀ u : Fin m, a u < b u) (u : Fin m) (k : Fin (n + 1)) :
    (uniformCubeGrid m n hn a b hab).nodes u k = a u + (k : ℝ) * (b u - a u) / (n : ℝ) := rfl

/-- Canonical $2 \times 2$ uniform grid on the unit square $[0, 1]^2 \subseteq \mathbb{R}^2$. -/
noncomputable def unitSquareGrid : CubeGrid 2 :=
  uniformCubeGrid 2 2 (by omega) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ by norm_num)

/-- Uniform $n$-subdivision grid on the unit interval $[0, 1] \subseteq \mathbb{R}^1$. -/
noncomputable def unitIntervalGrid (n : ℕ) (hn : 1 ≤ n) : CubeGrid 1 :=
  uniformCubeGrid 1 n hn (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ by norm_num)

/-- One-dimensional grid on $[p_0, p_n] \subseteq \mathbb{R}^1$ from strictly increasing nodes. -/
def intervalCubeGrid (n : ℕ) (hn : 1 ≤ n) (p : Fin (n + 1) → ℝ) (hp : StrictMono p) :
    CubeGrid 1 where
  subdiv := fun _ ↦ n
  one_le_subdiv := fun _ ↦ hn
  nodes := fun _ ↦ p
  strictMono_nodes := fun _ ↦ hp

/-- Multi-index type $\mathcal{N} = \prod_{u=1}^m \mathrm{Fin}(n_u)$ of sub-boxes of `G`. -/
abbrev CubeIndex {m : ℕ} (G : CubeGrid m) : Type :=
  ∀ u : Fin m, Fin (G.subdiv u)

/-- Every coordinate subinterval index type `Fin (G.subdiv u)` is nonempty. -/
theorem nonempty_cubeSubdiv {m : ℕ} (G : CubeGrid m) (u : Fin m) :
    Nonempty (Fin (G.subdiv u)) :=
  ⟨⟨0, Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp (G.one_le_subdiv u))⟩⟩

/-- The sub-box index set `CubeIndex G` is nonempty for every `G : CubeGrid m`. -/
theorem nonempty_cubeIndex {m : ℕ} (G : CubeGrid m) : Nonempty (CubeIndex G) :=
  ⟨fun u ↦ ⟨0, Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp (G.one_le_subdiv u))⟩⟩

namespace CubeGridScopes

/-- Scoped `Nonempty` instance for the sub-box index set `CubeIndex G`. -/
scoped instance instNonemptyCubeIndex {m : ℕ} (G : CubeGrid m) : Nonempty (CubeIndex G) :=
  nonempty_cubeIndex G

end CubeGridScopes

/-- Exact cardinality $|\mathcal{N}| = \prod_{u=1}^m n_u$ of `CubeIndex G`. -/
theorem card_cubeIndex {m : ℕ} (G : CubeGrid m) :
    Fintype.card (CubeIndex G) = ∏ u : Fin m, G.subdiv u := by
  simp [CubeIndex]

/-- Left coordinate endpoint $x_{u,0}$ of the box along axis $u$. -/
def cubeLeftEndpoint {m : ℕ} (G : CubeGrid m) (u : Fin m) : ℝ := G.nodes u 0

lemma cubeLeftEndpoint_def {m : ℕ} (G : CubeGrid m) (u : Fin m) :
    cubeLeftEndpoint G u = G.nodes u 0 := rfl

/-- Right coordinate endpoint $x_{u,n_u}$ of the box along axis $u$. -/
def cubeRightEndpoint {m : ℕ} (G : CubeGrid m) (u : Fin m) : ℝ :=
  G.nodes u (Fin.last (G.subdiv u))

lemma cubeRightEndpoint_def {m : ℕ} (G : CubeGrid m) (u : Fin m) :
    cubeRightEndpoint G u = G.nodes u (Fin.last (G.subdiv u)) := rfl

/-- Coordinate side length $x_{u,n_u} - x_{u,0} > 0$ along axis $u$. -/
def cubeSideLength {m : ℕ} (G : CubeGrid m) (u : Fin m) : ℝ :=
  cubeRightEndpoint G u - cubeLeftEndpoint G u

lemma cubeSideLength_def {m : ℕ} (G : CubeGrid m) (u : Fin m) :
    cubeSideLength G u = cubeRightEndpoint G u - cubeLeftEndpoint G u := rfl

/-- Strict inequality $x_{u,0} < x_{u,n_u}$ between left and right endpoints. -/
theorem cubeLeftEndpoint_lt_cubeRightEndpoint {m : ℕ} (G : CubeGrid m) (u : Fin m) :
    cubeLeftEndpoint G u < cubeRightEndpoint G u :=
  G.strictMono_nodes u (Fin.lt_def.mpr (Nat.pos_of_ne_zero
    (Nat.one_le_iff_ne_zero.mp (G.one_le_subdiv u))))

/-- Weak inequality $x_{u,0} \le x_{u,n_u}$ between left and right endpoints. -/
lemma cubeLeftEndpoint_le_cubeRightEndpoint {m : ℕ} (G : CubeGrid m) (u : Fin m) :
    cubeLeftEndpoint G u ≤ cubeRightEndpoint G u :=
  (cubeLeftEndpoint_lt_cubeRightEndpoint G u).le

/-- Positivity $0 < x_{u,n_u} - x_{u,0}$ of every coordinate side length. -/
theorem cubeSideLength_pos {m : ℕ} (G : CubeGrid m) (u : Fin m) : 0 < cubeSideLength G u :=
  sub_pos.mpr (cubeLeftEndpoint_lt_cubeRightEndpoint G u)

/-- Every coordinate side length `cubeSideLength G u` is nonzero. -/
lemma cubeSideLength_ne_zero {m : ℕ} (G : CubeGrid m) (u : Fin m) : cubeSideLength G u ≠ 0 :=
  (cubeSideLength_pos G u).ne'

/-- Left endpoint of `uniformCubeGrid` along coordinate `u` equals `a u`. -/
@[simp, grind =]
lemma cubeLeftEndpoint_uniformCubeGrid (m n : ℕ) (hn : 1 ≤ n) (a b : Fin m → ℝ)
    (hab : ∀ u, a u < b u) (u : Fin m) :
    cubeLeftEndpoint (uniformCubeGrid m n hn a b hab) u = a u := by
  simp [cubeLeftEndpoint, uniformCubeGrid]

/-- Right endpoint of `uniformCubeGrid` along coordinate `u` equals `b u`. -/
@[simp, grind =]
lemma cubeRightEndpoint_uniformCubeGrid (m n : ℕ) (hn : 1 ≤ n) (a b : Fin m → ℝ)
    (hab : ∀ u, a u < b u) (u : Fin m) :
    cubeRightEndpoint (uniformCubeGrid m n hn a b hab) u = b u := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.one_le_iff_ne_zero.mp hn
  simp [cubeRightEndpoint, uniformCubeGrid, Fin.last, mul_div_cancel_left₀ _ hn0]

/-- Side length of `uniformCubeGrid` along coordinate `u` equals `b u - a u`. -/
@[simp, grind =]
lemma cubeSideLength_uniformCubeGrid (m n : ℕ) (hn : 1 ≤ n) (a b : Fin m → ℝ)
    (hab : ∀ u, a u < b u) (u : Fin m) :
    cubeSideLength (uniformCubeGrid m n hn a b hab) u = b u - a u := by
  simp [cubeSideLength]

/-- Minimum side length $|K|_0 = \min_{u \in \mathrm{Fin}\,m} (x_{u,n_u} - x_{u,0})$ of the
rectangular box $K$ (defined to be $0$ when $m = 0$). -/
noncomputable def cubeMinSide {m : ℕ} (G : CubeGrid m) : ℝ :=
  if h : (Finset.univ : Finset (Fin m)).Nonempty then
    Finset.univ.inf' h (cubeSideLength G)
  else 0

lemma cubeMinSide_def {m : ℕ} (G : CubeGrid m) :
    cubeMinSide G =
      if h : (Finset.univ : Finset (Fin m)).Nonempty then
        Finset.univ.inf' h (cubeSideLength G)
      else 0 := rfl

/-- When $1 \le m$, the minimum side length `cubeMinSide G` is strictly positive. -/
theorem cubeMinSide_pos {m : ℕ} (G : CubeGrid m) (hm : 1 ≤ m) :
    0 < cubeMinSide G := by
  rw [cubeMinSide]
  split_ifs with hne
  · exact (Finset.lt_inf'_iff hne).mpr fun u _ ↦ cubeSideLength_pos G u
  · exact (hne ⟨⟨0, hm⟩, Finset.mem_univ _⟩).elim

/-- Nonnegativity $0 \le |K|_0$ of `cubeMinSide G` in every dimension $m$. -/
lemma cubeMinSide_nonneg {m : ℕ} (G : CubeGrid m) : 0 ≤ cubeMinSide G := by
  rw [cubeMinSide]
  split_ifs with hne
  · exact le_of_lt ((Finset.lt_inf'_iff hne).mpr fun u _ ↦ cubeSideLength_pos G u)
  · exact le_rfl

/-- Lower bound $|K|_0 \le x_{u,n_u} - x_{u,0}$ for every coordinate axis
$u \in \mathrm{Fin}\,m$. -/
theorem cubeMinSide_le_cubeSideLength {m : ℕ} (G : CubeGrid m) (u : Fin m) :
    cubeMinSide G ≤ cubeSideLength G u := by
  rw [cubeMinSide]
  split_ifs with hne
  · exact Finset.inf'_le (cubeSideLength G) (Finset.mem_univ u)
  · exact (hne ⟨u, Finset.mem_univ u⟩).elim

/-- Every grid node $x_{u,k}$ lies in $[x_{u,0}, x_{u,n_u}]$. -/
lemma nodes_mem_Icc {m : ℕ} (G : CubeGrid m) (u : Fin m) (k : Fin (G.subdiv u + 1)) :
    G.nodes u k ∈ Icc (cubeLeftEndpoint G u) (cubeRightEndpoint G u) :=
  ⟨(G.strictMono_nodes u).monotone (Fin.zero_le k),
    (G.strictMono_nodes u).monotone (Fin.le_last k)⟩

/-- Closed $m$-dimensional rectangular box $K = \prod_{u=1}^m [x_{u,0}, x_{u,n_u}]$. -/
def cubeBox {m : ℕ} (G : CubeGrid m) : Set (EuclideanSpace ℝ (Fin m)) :=
  {x | ∀ u : Fin m, x u ∈ Icc (cubeLeftEndpoint G u) (cubeRightEndpoint G u)}

@[simp, grind =]
lemma mem_cubeBox_iff {m : ℕ} {G : CubeGrid m} {x : EuclideanSpace ℝ (Fin m)} :
    x ∈ cubeBox G ↔ ∀ u : Fin m, x u ∈ Icc (cubeLeftEndpoint G u) (cubeRightEndpoint G u) :=
  Iff.rfl

/-- Open interior box $\prod_{u=1}^m (x_{u,0}, x_{u,n_u}) \subseteq \mathbb{R}^m$. -/
def cubeOpenBox {m : ℕ} (G : CubeGrid m) : Set (EuclideanSpace ℝ (Fin m)) :=
  {x | ∀ u : Fin m, x u ∈ Ioo (cubeLeftEndpoint G u) (cubeRightEndpoint G u)}

@[simp, grind =]
lemma mem_cubeOpenBox_iff {m : ℕ} {G : CubeGrid m} {x : EuclideanSpace ℝ (Fin m)} :
    x ∈ cubeOpenBox G ↔ ∀ u : Fin m, x u ∈ Ioo (cubeLeftEndpoint G u) (cubeRightEndpoint G u) :=
  Iff.rfl

/-- Corner vertex set $V_0 = \prod_{u=1}^m \{x_{u,0}, x_{u,n_u}\} \subseteq \mathbb{R}^m$. -/
def cubeCorners {m : ℕ} (G : CubeGrid m) : Set (EuclideanSpace ℝ (Fin m)) :=
  {x | ∀ u : Fin m, x u = cubeLeftEndpoint G u ∨ x u = cubeRightEndpoint G u}

@[simp, grind =]
lemma mem_cubeCorners_iff {m : ℕ} {G : CubeGrid m} {x : EuclideanSpace ℝ (Fin m)} :
    x ∈ cubeCorners G ↔
      ∀ u : Fin m, x u = cubeLeftEndpoint G u ∨ x u = cubeRightEndpoint G u :=
  Iff.rfl

/-- Explicit corner point in `EuclideanSpace ℝ (Fin m)` indexed by `b : Fin m → Bool`. -/
def cubeCornerPoint {m : ℕ} (G : CubeGrid m) (b : Fin m → Bool) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun u ↦ if b u then cubeRightEndpoint G u else cubeLeftEndpoint G u)

@[simp, grind =]
lemma cubeCornerPoint_apply {m : ℕ} (G : CubeGrid m) (b : Fin m → Bool) (u : Fin m) :
    cubeCornerPoint G b u = if b u then cubeRightEndpoint G u else cubeLeftEndpoint G u := rfl

lemma cubeCornerPoint_mem_cubeCorners {m : ℕ} (G : CubeGrid m) (b : Fin m → Bool) :
    cubeCornerPoint G b ∈ cubeCorners G := fun u ↦ by
  by_cases hb : b u <;> simp [hb]

lemma range_cubeCornerPoint {m : ℕ} (G : CubeGrid m) :
    Set.range (cubeCornerPoint G) = cubeCorners G := by
  ext x
  constructor
  · rintro ⟨b, rfl⟩; exact cubeCornerPoint_mem_cubeCorners G b
  · intro hx
    classical
    refine ⟨fun u ↦ decide (x u = cubeRightEndpoint G u), ?_⟩
    ext u
    rcases hx u with hL | hR
    · have hne : x u ≠ cubeRightEndpoint G u :=
        hL ▸ (cubeLeftEndpoint_lt_cubeRightEndpoint G u).ne
      rw [cubeCornerPoint_apply]
      split_ifs with hd
      · exact (hne (of_decide_eq_true hd)).elim
      · exact hL.symm
    · rw [cubeCornerPoint_apply]
      split_ifs with hd
      · exact hR.symm
      · exact absurd hR (of_decide_eq_false (Bool.eq_false_iff.mpr hd))

/-- Full grid vertex set $V = \prod_{u=1}^m \{x_{u,0}, \dots, x_{u,n_u}\}$. -/
def cubeGridSet {m : ℕ} (G : CubeGrid m) : Set (EuclideanSpace ℝ (Fin m)) :=
  {x | ∀ u : Fin m, x u ∈ Set.range (G.nodes u)}

@[simp, grind =]
lemma mem_cubeGridSet_iff {m : ℕ} {G : CubeGrid m} {x : EuclideanSpace ℝ (Fin m)} :
    x ∈ cubeGridSet G ↔ ∀ u : Fin m, x u ∈ Set.range (G.nodes u) :=
  Iff.rfl

/-- Inclusion $V_0 \subseteq V$ of box corners into grid vertices. -/
theorem cubeCorners_subset_cubeGridSet {m : ℕ} (G : CubeGrid m) :
    cubeCorners G ⊆ cubeGridSet G := fun _ hx u ↦
  (hx u).elim (fun hL ↦ ⟨0, hL.symm⟩) (fun hR ↦ ⟨Fin.last (G.subdiv u), hR.symm⟩)

/-- Inclusion $V \subseteq K$ of grid vertices into the closed rectangular box. -/
theorem cubeGridSet_subset_cubeBox {m : ℕ} (G : CubeGrid m) :
    cubeGridSet G ⊆ cubeBox G := fun _ hx u ↦ by
  rcases hx u with ⟨k, hk⟩
  exact hk ▸ nodes_mem_Icc G u k

/-- Inclusion $V_0 \subseteq K$ of box corners into the closed rectangular box. -/
lemma cubeCorners_subset_cubeBox {m : ℕ} (G : CubeGrid m) :
    cubeCorners G ⊆ cubeBox G :=
  (cubeCorners_subset_cubeGridSet G).trans (cubeGridSet_subset_cubeBox G)

/-- Finiteness of the corner set $V_0$. -/
theorem finite_cubeCorners {m : ℕ} (G : CubeGrid m) : (cubeCorners G).Finite :=
  range_cubeCornerPoint G ▸ Set.finite_range _

/-- Nonemptiness of the corner set $V_0$. -/
theorem cubeCorners_nonempty {m : ℕ} (G : CubeGrid m) : (cubeCorners G).Nonempty :=
  ⟨cubeCornerPoint G (fun _ ↦ false), cubeCornerPoint_mem_cubeCorners G _⟩

/-- Finiteness of the full grid vertex set $V$. -/
theorem finite_cubeGridSet {m : ℕ} (G : CubeGrid m) : (cubeGridSet G).Finite := by
  let f : (∀ u : Fin m, Fin (G.subdiv u + 1)) → EuclideanSpace ℝ (Fin m) :=
    fun idx ↦ WithLp.toLp 2 (fun u ↦ G.nodes u (idx u))
  refine (Set.finite_range f).subset fun x hx ↦ ?_
  choose idx hidx using hx
  exact ⟨idx, by ext u; exact hidx u⟩

/-- Compactness of the closed rectangular box $K \subseteq \mathbb{R}^m$. -/
theorem isCompact_cubeBox {m : ℕ} (G : CubeGrid m) : IsCompact (cubeBox G) := by
  let e := EuclideanSpace.equiv (Fin m) ℝ
  have heq : cubeBox G =
      e.symm '' (Set.pi Set.univ fun u : Fin m ↦
        Icc (cubeLeftEndpoint G u) (cubeRightEndpoint G u)) := by
    ext x
    exact ⟨fun hx ↦ ⟨e x, fun u _ ↦ hx u, e.symm_apply_apply x⟩,
      fun ⟨_, hy, hxy⟩ u ↦ hxy ▸ hy u (mem_univ u)⟩
  rw [heq]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image e.symm.continuous

/-- `CompactSpace` instance on `cubeBox G` induced by `isCompact_cubeBox`. -/
instance instCompactSpaceCubeBox {m : ℕ} (G : CubeGrid m) : CompactSpace (cubeBox G) :=
  isCompact_iff_compactSpace.mp (isCompact_cubeBox G)

/-- Nonemptiness of the closed rectangular box $K \subseteq \mathbb{R}^m$. -/
theorem cubeBox_nonempty {m : ℕ} (G : CubeGrid m) : (cubeBox G).Nonempty :=
  (cubeCorners_nonempty G).mono (cubeCorners_subset_cubeBox G)

/-- Convexity of the closed rectangular box $K \subseteq \mathbb{R}^m$. -/
theorem convex_cubeBox {m : ℕ} (G : CubeGrid m) : Convex ℝ (cubeBox G) :=
  fun _ hx _ hy _ _ ha hb hab u ↦
    convex_Icc (cubeLeftEndpoint G u) (cubeRightEndpoint G u) (hx u) (hy u) ha hb hab

/-- Connectedness of the closed rectangular box $K \subseteq \mathbb{R}^m$. -/
theorem isConnected_cubeBox {m : ℕ} (G : CubeGrid m) : IsConnected (cubeBox G) :=
  (convex_cubeBox G).isConnected (cubeBox_nonempty G)

/-- Openness of the interior box `cubeOpenBox G`. -/
theorem isOpen_cubeOpenBox {m : ℕ} (G : CubeGrid m) : IsOpen (cubeOpenBox G) := by
  have heq : cubeOpenBox G =
      ⋂ u : Fin m, (EuclideanSpace.proj u : EuclideanSpace ℝ (Fin m) → ℝ) ⁻¹'
        Ioo (cubeLeftEndpoint G u) (cubeRightEndpoint G u) := by
    ext x; simp [cubeOpenBox]
  rw [heq]
  exact isOpen_iInter_of_finite fun u ↦ isOpen_Ioo.preimage (EuclideanSpace.proj u).continuous

/-- Nonemptiness of the open box `cubeOpenBox G`. -/
theorem cubeOpenBox_nonempty {m : ℕ} (G : CubeGrid m) : (cubeOpenBox G).Nonempty := by
  refine ⟨WithLp.toLp 2 (fun u ↦ (cubeLeftEndpoint G u + cubeRightEndpoint G u) / 2), fun u ↦ ?_⟩
  have hlt := cubeLeftEndpoint_lt_cubeRightEndpoint G u
  exact ⟨by change _ < (_ + _) / 2; linarith, by change (_ + _) / 2 < _; linarith⟩

/-- Inclusion of the open box `cubeOpenBox G` into the closed box `cubeBox G`. -/
lemma cubeOpenBox_subset_cubeBox {m : ℕ} (G : CubeGrid m) : cubeOpenBox G ⊆ cubeBox G :=
  fun _ hx u ↦ Ioo_subset_Icc_self (hx u)

/-- Exact Hausdorff dimension $\dim_{\mathrm{H}}(K) = m$ of any $m$-dimensional rectangular box
`cubeBox G`. -/
theorem dimH_cubeBox {m : ℕ} (G : CubeGrid m) : dimH (cubeBox G) = (m : ℝ≥0∞) := by
  have hint : (interior (cubeBox G)).Nonempty :=
    (cubeOpenBox_nonempty G).mono
      (interior_maximal (cubeOpenBox_subset_cubeBox G) (isOpen_cubeOpenBox G))
  rw [Real.dimH_of_nonempty_interior hint, finrank_euclideanSpace_fin]

end CubeGridAndGeometry

open scoped CubeGridScopes

section SignedCoordinateMaps

/-- Contraction ratio $r_{u,j} = \frac{x_{u,j+1} - x_{u,j}}{x_{u,n_u} - x_{u,0}}$ along axis $u$. -/
noncomputable def cubeCoordRatio {m : ℕ} (G : CubeGrid m) (u : Fin m)
    (j : Fin (G.subdiv u)) : ℝ :=
  (G.nodes u j.succ - G.nodes u j.castSucc) / cubeSideLength G u

lemma cubeCoordRatio_def {m : ℕ} (G : CubeGrid m) (u : Fin m) (j : Fin (G.subdiv u)) :
    cubeCoordRatio G u j = (G.nodes u j.succ - G.nodes u j.castSucc) / cubeSideLength G u := rfl

/-- Strict positivity $0 < r_{u,j}$ of every coordinate subinterval contraction ratio. -/
theorem cubeCoordRatio_pos {m : ℕ} (G : CubeGrid m) (u : Fin m) (j : Fin (G.subdiv u)) :
    0 < cubeCoordRatio G u j :=
  div_pos (sub_pos.mpr (G.strictMono_nodes u j.castSucc_lt_succ)) (cubeSideLength_pos G u)

/-- Every coordinate subinterval contraction ratio `cubeCoordRatio G u j` is nonzero. -/
lemma cubeCoordRatio_ne_zero {m : ℕ} (G : CubeGrid m) (u : Fin m) (j : Fin (G.subdiv u)) :
    cubeCoordRatio G u j ≠ 0 :=
  (cubeCoordRatio_pos G u j).ne'

private lemma sum_sub_nodes_eq (n : ℕ) (f : Fin (n + 1) → ℝ) :
    ∑ j : Fin n, (f j.succ - f j.castSucc) = f (Fin.last n) - f 0 := by
  induction n with
  | zero => simp [Fin.last]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hrec : ∑ j : Fin n, (f j.castSucc.succ - f j.castSucc.castSucc) =
        f (Fin.last n).castSucc - f 0 := by
      simpa using ih fun k ↦ f k.castSucc
    rw [hrec]
    simp [Fin.last]

/-- Partition-of-unity identity $\sum_{j=0}^{n_u - 1} r_{u,j} = 1$ along each coordinate axis. -/
theorem sum_cubeCoordRatio {m : ℕ} (G : CubeGrid m) (u : Fin m) :
    ∑ j : Fin (G.subdiv u), cubeCoordRatio G u j = 1 := by
  simp only [cubeCoordRatio, ← Finset.sum_div]
  rw [sum_sub_nodes_eq, cubeSideLength, cubeRightEndpoint, cubeLeftEndpoint,
    div_self (by simpa [cubeSideLength, cubeRightEndpoint, cubeLeftEndpoint] using
      cubeSideLength_ne_zero G u)]

/-- Upper bound $r_{u,j} \le 1$ on every coordinate subinterval contraction ratio. -/
lemma cubeCoordRatio_le_one {m : ℕ} (G : CubeGrid m) (u : Fin m) (j : Fin (G.subdiv u)) :
    cubeCoordRatio G u j ≤ 1 := by
  rw [← sum_cubeCoordRatio G u]
  exact Finset.single_le_sum (fun k _ ↦ (cubeCoordRatio_pos G u k).le) (Finset.mem_univ j)

/-- A coordinate subinterval ratio satisfies $r_{u,j} < 1$ if and only if $2 \le n_u$. -/
theorem cubeCoordRatio_lt_one_iff {m : ℕ} (G : CubeGrid m) (u : Fin m)
    (j : Fin (G.subdiv u)) :
    cubeCoordRatio G u j < 1 ↔ 2 ≤ G.subdiv u := by
  constructor
  · intro hlt
    by_contra hlt2
    have h1 : G.subdiv u = 1 := by have := G.one_le_subdiv u; omega
    have hj0 : j.1 = 0 := by omega
    have hsucc : j.succ = Fin.last (G.subdiv u) := by ext; simp [Fin.last, hj0, h1]
    have hcast : j.castSucc = 0 := by ext; simp [hj0]
    have heq : cubeCoordRatio G u j = 1 := by
      rw [cubeCoordRatio, hsucc, hcast, ← cubeRightEndpoint, ← cubeLeftEndpoint,
        ← cubeSideLength, div_self (cubeSideLength_ne_zero G u)]
    linarith
  · intro h2
    obtain ⟨k, hk⟩ : ∃ k : Fin (G.subdiv u), k ≠ j := by
      by_cases hj0 : j.1 = 0
      · exact ⟨⟨1, by omega⟩, fun h ↦ by have := congr_arg Fin.val h; dsimp at this; omega⟩
      · exact ⟨⟨0, by omega⟩, fun h ↦ by have := congr_arg Fin.val h; dsimp at this; omega⟩
    have hsum := sum_cubeCoordRatio G u
    have hle : cubeCoordRatio G u j + cubeCoordRatio G u k ≤
        ∑ idx : Fin (G.subdiv u), cubeCoordRatio G u idx := by
      simpa [Finset.sum_pair hk.symm] using
        Finset.sum_le_sum_of_subset_of_nonneg (s := {j, k}) (t := Finset.univ)
          (Finset.subset_univ _) (fun idx _ _ ↦ (cubeCoordRatio_pos G u idx).le)
    linarith [cubeCoordRatio_pos G u k]

/-- For `uniformCubeGrid m n hn a b hab`, every coordinate ratio equals $1 / n$. -/
@[simp, grind =]
theorem cubeCoordRatio_uniformCubeGrid (m n : ℕ) (hn : 1 ≤ n) (a b : Fin m → ℝ)
    (hab : ∀ u, a u < b u) (u : Fin m)
    (j : Fin ((uniformCubeGrid m n hn a b hab).subdiv u)) :
    cubeCoordRatio (uniformCubeGrid m n hn a b hab) u j = 1 / (n : ℝ) := by
  have hba : b u - a u ≠ 0 := (sub_pos.mpr (hab u)).ne'
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.one_le_iff_ne_zero.mp hn
  rw [cubeCoordRatio, cubeSideLength_uniformCubeGrid]
  change ((a u + ((j.1 + 1 : ℕ) : ℝ) * (b u - a u) / (n : ℝ)) -
      (a u + (j.1 : ℝ) * (b u - a u) / (n : ℝ))) / (b u - a u) = 1 / (n : ℝ)
  push_cast
  field_simp
  ring

/-- Signed affine coordinate map $l_{u,j} : \mathbb{R} \to \mathbb{R}$ associated with signature
$\varepsilon : \forall u,\, \mathrm{Fin}(n_u) \to \mathrm{Bool}$. -/
noncomputable def cubeCoordMap {m : ℕ} (G : CubeGrid m)
    (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool) (u : Fin m) (j : Fin (G.subdiv u)) (t : ℝ) : ℝ :=
  let xStart := if ε u j then G.nodes u j.succ else G.nodes u j.castSucc
  let xEnd := if ε u j then G.nodes u j.castSucc else G.nodes u j.succ
  ((xEnd - xStart) / cubeSideLength G u) * t +
    (xStart * cubeRightEndpoint G u - xEnd * cubeLeftEndpoint G u) / cubeSideLength G u

lemma cubeCoordMap_def {m : ℕ} (G : CubeGrid m)
    (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool) (u : Fin m) (j : Fin (G.subdiv u)) (t : ℝ) :
    cubeCoordMap G ε u j t =
      ((if ε u j then G.nodes u j.castSucc else G.nodes u j.succ) -
        (if ε u j then G.nodes u j.succ else G.nodes u j.castSucc)) / cubeSideLength G u * t +
        ((if ε u j then G.nodes u j.succ else G.nodes u j.castSucc) * cubeRightEndpoint G u -
          (if ε u j then G.nodes u j.castSucc else G.nodes u j.succ) * cubeLeftEndpoint G u) /
          cubeSideLength G u := rfl

@[fun_prop]
lemma continuous_cubeCoordMap {m : ℕ} (G : CubeGrid m)
    (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool) (u : Fin m) (j : Fin (G.subdiv u)) :
    Continuous (cubeCoordMap G ε u j) := by
  unfold cubeCoordMap; fun_prop

/-- Explicit inverse $l_{u,j}^{-1} : \mathbb{R} \to \mathbb{R}$ of `cubeCoordMap G ε u j`. -/
noncomputable def cubeCoordInvMap {m : ℕ} (G : CubeGrid m)
    (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool) (u : Fin m) (j : Fin (G.subdiv u)) (s : ℝ) : ℝ :=
  let xStart := if ε u j then G.nodes u j.succ else G.nodes u j.castSucc
  let xEnd := if ε u j then G.nodes u j.castSucc else G.nodes u j.succ
  cubeLeftEndpoint G u + (s - xStart) * cubeSideLength G u / (xEnd - xStart)

@[fun_prop]
lemma continuous_cubeCoordInvMap {m : ℕ} (G : CubeGrid m)
    (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool) (u : Fin m) (j : Fin (G.subdiv u)) :
    Continuous (cubeCoordInvMap G ε u j) := by
  unfold cubeCoordInvMap; fun_prop

/-- Bundled `AffineMap ℝ ℝ ℝ` representation of `cubeCoordMap G ε u j`. -/
noncomputable def cubeCoordAffineMap {m : ℕ} (G : CubeGrid m)
    (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool) (u : Fin m) (j : Fin (G.subdiv u)) :
    ℝ →ᵃ[ℝ] ℝ where
  toFun := cubeCoordMap G ε u j
  linear :=
    (((if ε u j then G.nodes u j.castSucc else G.nodes u j.succ) -
        (if ε u j then G.nodes u j.succ else G.nodes u j.castSucc)) / cubeSideLength G u) •
      (LinearMap.id : ℝ →ₗ[ℝ] ℝ)
  map_vadd' p v := by
    simp only [cubeCoordMap, vadd_eq_add, LinearMap.smul_apply, LinearMap.id_coe, id_eq,
      smul_eq_mul]
    ring

@[simp, grind =]
lemma coe_cubeCoordAffineMap {m : ℕ} (G : CubeGrid m)
    (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool) (u : Fin m) (j : Fin (G.subdiv u)) :
    (cubeCoordAffineMap G ε u j : ℝ → ℝ) = cubeCoordMap G ε u j := rfl

/-- Action of `cubeCoordMap` on the left box endpoint $x_{u,0}$. -/
@[simp, grind =]
theorem cubeCoordMap_leftEndpoint {m : ℕ} (G : CubeGrid m)
    (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool) (u : Fin m) (j : Fin (G.subdiv u)) :
    cubeCoordMap G ε u j (cubeLeftEndpoint G u) =
      if ε u j then G.nodes u j.succ else G.nodes u j.castSucc := by
  have hne := cubeSideLength_ne_zero G u
  rw [cubeCoordMap]
  simp only [cubeSideLength] at hne ⊢
  field_simp
  ring

/-- Action of `cubeCoordMap` on the right box endpoint $x_{u,n_u}$. -/
@[simp, grind =]
theorem cubeCoordMap_rightEndpoint {m : ℕ} (G : CubeGrid m)
    (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool) (u : Fin m) (j : Fin (G.subdiv u)) :
    cubeCoordMap G ε u j (cubeRightEndpoint G u) =
      if ε u j then G.nodes u j.castSucc else G.nodes u j.succ := by
  have hne := cubeSideLength_ne_zero G u
  rw [cubeCoordMap]
  simp only [cubeSideLength] at hne ⊢
  field_simp
  ring

/-- Affine combination preservation for `cubeCoordMap`:
$l_{u,j}((1 - \mu) t_1 + \mu t_2) = (1 - \mu) l_{u,j}(t_1) + \mu l_{u,j}(t_2)$. -/
theorem cubeCoordMap_comb {m : ℕ} (G : CubeGrid m)
    (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool) (u : Fin m) (j : Fin (G.subdiv u))
    (μ t₁ t₂ : ℝ) :
    cubeCoordMap G ε u j ((1 - μ) * t₁ + μ * t₂) =
      (1 - μ) * cubeCoordMap G ε u j t₁ + μ * cubeCoordMap G ε u j t₂ := by
  simp only [cubeCoordMap]; ring

/-- Signed difference formula for `cubeCoordMap`:
$l_{u,j}(t_1) - l_{u,j}(t_2) = \pm r_{u,j} (t_1 - t_2)$. -/
theorem cubeCoordMap_sub {m : ℕ} (G : CubeGrid m)
    (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool) (u : Fin m) (j : Fin (G.subdiv u))
    (t₁ t₂ : ℝ) :
    cubeCoordMap G ε u j t₁ - cubeCoordMap G ε u j t₂ =
      (if ε u j then -cubeCoordRatio G u j else cubeCoordRatio G u j) * (t₁ - t₂) := by
  by_cases hε : ε u j
  · simp only [cubeCoordMap, cubeCoordRatio, hε, ↓reduceIte]; ring
  · simp only [cubeCoordMap, cubeCoordRatio, hε, Bool.false_eq_true, ↓reduceIte]; ring

/-- Exact 1D similarity scaling $|l_{u,j}(t_1) - l_{u,j}(t_2)| = r_{u,j} |t_1 - t_2|$. -/
theorem abs_cubeCoordMap_sub {m : ℕ} (G : CubeGrid m)
    (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool) (u : Fin m) (j : Fin (G.subdiv u))
    (t₁ t₂ : ℝ) :
    |cubeCoordMap G ε u j t₁ - cubeCoordMap G ε u j t₂| =
      cubeCoordRatio G u j * |t₁ - t₂| := by
  rw [cubeCoordMap_sub, abs_mul]
  congr 1
  by_cases hε : ε u j
  · simp [hε, abs_of_pos (cubeCoordRatio_pos G u j)]
  · simp [hε, abs_of_pos (cubeCoordRatio_pos G u j)]

/-- Metric distance scaling $\mathrm{dist}(l_{u,j}(t_1), l_{u,j}(t_2)) =
r_{u,j} \mathrm{dist}(t_1, t_2)$. -/
theorem dist_cubeCoordMap {m : ℕ} (G : CubeGrid m)
    (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool) (u : Fin m) (j : Fin (G.subdiv u))
    (t₁ t₂ : ℝ) :
    dist (cubeCoordMap G ε u j t₁) (cubeCoordMap G ε u j t₂) =
      cubeCoordRatio G u j * dist t₁ t₂ := by
  simpa only [Real.dist_eq] using abs_cubeCoordMap_sub G ε u j t₁ t₂

/-- Left inverse identity $l_{u,j}^{-1}(l_{u,j}(t)) = t$ on $\mathbb{R}$. -/
@[simp, grind =]
theorem cubeCoordInvMap_cubeCoordMap {m : ℕ} (G : CubeGrid m)
    (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool) (u : Fin m) (j : Fin (G.subdiv u)) (t : ℝ) :
    cubeCoordInvMap G ε u j (cubeCoordMap G ε u j t) = t := by
  have hside := cubeSideLength_ne_zero G u
  have hsub_pos : 0 < G.nodes u j.succ - G.nodes u j.castSucc :=
    sub_pos.mpr (G.strictMono_nodes u j.castSucc_lt_succ)
  have hdiff : ((if ε u j then G.nodes u j.castSucc else G.nodes u j.succ) -
      (if ε u j then G.nodes u j.succ else G.nodes u j.castSucc)) ≠ 0 := by
    by_cases hε : ε u j <;> simp [hε] <;> linarith
  rw [cubeCoordInvMap, cubeCoordMap]
  simp only [cubeSideLength] at hside ⊢
  field_simp
  ring

/-- Right inverse identity $l_{u,j}(l_{u,j}^{-1}(s)) = s$ on $\mathbb{R}$. -/
@[simp, grind =]
theorem cubeCoordMap_cubeCoordInvMap {m : ℕ} (G : CubeGrid m)
    (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool) (u : Fin m) (j : Fin (G.subdiv u)) (s : ℝ) :
    cubeCoordMap G ε u j (cubeCoordInvMap G ε u j s) = s := by
  have hside := cubeSideLength_ne_zero G u
  have hsub_pos : 0 < G.nodes u j.succ - G.nodes u j.castSucc :=
    sub_pos.mpr (G.strictMono_nodes u j.castSucc_lt_succ)
  have hdiff : ((if ε u j then G.nodes u j.castSucc else G.nodes u j.succ) -
      (if ε u j then G.nodes u j.succ else G.nodes u j.castSucc)) ≠ 0 := by
    by_cases hε : ε u j <;> simp [hε] <;> linarith
  rw [cubeCoordMap, cubeCoordInvMap]
  simp only [cubeSideLength] at hside ⊢
  field_simp
  ring

/-- Every signed coordinate map `cubeCoordMap G ε u j` is injective on $\mathbb{R}$. -/
theorem injective_cubeCoordMap {m : ℕ} (G : CubeGrid m)
    (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool) (u : Fin m) (j : Fin (G.subdiv u)) :
    Function.Injective (cubeCoordMap G ε u j) :=
  Function.LeftInverse.injective (cubeCoordInvMap_cubeCoordMap G ε u j)

/-- Every signed coordinate map `cubeCoordMap G ε u j` is bijective on $\mathbb{R}$. -/
theorem bijective_cubeCoordMap {m : ℕ} (G : CubeGrid m)
    (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool) (u : Fin m) (j : Fin (G.subdiv u)) :
    Function.Bijective (cubeCoordMap G ε u j) :=
  ⟨injective_cubeCoordMap G ε u j,
    Function.RightInverse.surjective (cubeCoordMap_cubeCoordInvMap G ε u j)⟩

private lemma strictMono_or_strictAnti_cubeCoordMap {m : ℕ} (G : CubeGrid m)
    (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool) (u : Fin m) (j : Fin (G.subdiv u)) :
    if ε u j then StrictAnti (cubeCoordMap G ε u j) else StrictMono (cubeCoordMap G ε u j) := by
  have hr := cubeCoordRatio_pos G u j
  by_cases hε : ε u j
  · simp only [hε, ↓reduceIte]
    intro t₁ t₂ ht
    have hdiff : cubeCoordMap G ε u j t₂ - cubeCoordMap G ε u j t₁ =
        -(cubeCoordRatio G u j * (t₂ - t₁)) := by
      simp only [cubeCoordMap, cubeCoordRatio, hε, ↓reduceIte]; ring
    linarith [mul_pos hr (sub_pos.mpr ht)]
  · simp only [hε, Bool.false_eq_true, ↓reduceIte]
    intro t₁ t₂ ht
    have hdiff : cubeCoordMap G ε u j t₂ - cubeCoordMap G ε u j t₁ =
        cubeCoordRatio G u j * (t₂ - t₁) := by
      simp only [cubeCoordMap, cubeCoordRatio, hε, Bool.false_eq_true, ↓reduceIte]; ring
    linarith [mul_pos hr (sub_pos.mpr ht)]

/-- Image of an arbitrary closed interval $[a, b]$ under `cubeCoordMap G ε u j`. -/
lemma image_cubeCoordMap_Icc_of_le {m : ℕ} (G : CubeGrid m)
    (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool) (u : Fin m) (j : Fin (G.subdiv u)) (a b : ℝ) :
    cubeCoordMap G ε u j '' Icc a b =
      if ε u j then Icc (cubeCoordMap G ε u j b) (cubeCoordMap G ε u j a)
      else Icc (cubeCoordMap G ε u j a) (cubeCoordMap G ε u j b) := by
  have hmono := strictMono_or_strictAnti_cubeCoordMap G ε u j
  by_cases hε : ε u j
  · simp only [hε, ↓reduceIte] at hmono ⊢
    ext s; constructor
    · rintro ⟨t, ⟨hta, htb⟩, rfl⟩; exact ⟨hmono.antitone htb, hmono.antitone hta⟩
    · rintro ⟨hsb, hsa⟩
      refine ⟨cubeCoordInvMap G ε u j s, ⟨?_, ?_⟩, cubeCoordMap_cubeCoordInvMap G ε u j s⟩ <;>
        (by_contra hlt; push Not at hlt;
          linarith [hmono hlt, cubeCoordMap_cubeCoordInvMap G ε u j s])
  · simp only [hε, Bool.false_eq_true, ↓reduceIte] at hmono ⊢
    ext s; constructor
    · rintro ⟨t, ⟨hta, htb⟩, rfl⟩; exact ⟨hmono.monotone hta, hmono.monotone htb⟩
    · rintro ⟨hsa, hsb⟩
      refine ⟨cubeCoordInvMap G ε u j s, ⟨?_, ?_⟩, cubeCoordMap_cubeCoordInvMap G ε u j s⟩ <;>
        (by_contra hlt; push Not at hlt;
          linarith [hmono hlt, cubeCoordMap_cubeCoordInvMap G ε u j s])

/-- Image of an arbitrary open interval $(a, b)$ under `cubeCoordMap G ε u j`. -/
lemma image_cubeCoordMap_Ioo_of_lt {m : ℕ} (G : CubeGrid m)
    (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool) (u : Fin m) (j : Fin (G.subdiv u)) (a b : ℝ) :
    cubeCoordMap G ε u j '' Ioo a b =
      if ε u j then Ioo (cubeCoordMap G ε u j b) (cubeCoordMap G ε u j a)
      else Ioo (cubeCoordMap G ε u j a) (cubeCoordMap G ε u j b) := by
  have hmono := strictMono_or_strictAnti_cubeCoordMap G ε u j
  by_cases hε : ε u j
  · simp only [hε, ↓reduceIte] at hmono ⊢
    ext s; constructor
    · rintro ⟨t, ⟨hta, htb⟩, rfl⟩; exact ⟨hmono htb, hmono hta⟩
    · rintro ⟨hsb, hsa⟩
      refine ⟨cubeCoordInvMap G ε u j s, ⟨?_, ?_⟩, cubeCoordMap_cubeCoordInvMap G ε u j s⟩ <;>
        (by_contra hle; push Not at hle;
          linarith [hmono.antitone hle, cubeCoordMap_cubeCoordInvMap G ε u j s])
  · simp only [hε, Bool.false_eq_true, ↓reduceIte] at hmono ⊢
    ext s; constructor
    · rintro ⟨t, ⟨hta, htb⟩, rfl⟩; exact ⟨hmono hta, hmono htb⟩
    · rintro ⟨hsa, hsb⟩
      refine ⟨cubeCoordInvMap G ε u j s, ⟨?_, ?_⟩, cubeCoordMap_cubeCoordInvMap G ε u j s⟩ <;>
        (by_contra hle; push Not at hle;
          linarith [hmono.monotone hle, cubeCoordMap_cubeCoordInvMap G ε u j s])

/-- Subinterval mapping identity $l_{u,j}([x_{u,0}, x_{u,n_u}]) = [x_{u,j}, x_{u,j+1}]$. -/
@[simp, grind =]
theorem image_cubeCoordMap_Icc {m : ℕ} (G : CubeGrid m)
    (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool) (u : Fin m) (j : Fin (G.subdiv u)) :
    cubeCoordMap G ε u j '' Icc (cubeLeftEndpoint G u) (cubeRightEndpoint G u) =
      Icc (G.nodes u j.castSucc) (G.nodes u j.succ) := by
  rw [image_cubeCoordMap_Icc_of_le G ε u j, cubeCoordMap_leftEndpoint, cubeCoordMap_rightEndpoint]
  by_cases hε : ε u j <;> simp [hε]

/-- Open subinterval mapping identity $l_{u,j}((x_{u,0}, x_{u,n_u})) = (x_{u,j}, x_{u,j+1})$. -/
@[simp, grind =]
theorem image_cubeCoordMap_Ioo {m : ℕ} (G : CubeGrid m)
    (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool) (u : Fin m) (j : Fin (G.subdiv u)) :
    cubeCoordMap G ε u j '' Ioo (cubeLeftEndpoint G u) (cubeRightEndpoint G u) =
      Ioo (G.nodes u j.castSucc) (G.nodes u j.succ) := by
  rw [image_cubeCoordMap_Ioo_of_lt G ε u j, cubeCoordMap_leftEndpoint, cubeCoordMap_rightEndpoint]
  by_cases hε : ε u j <;> simp [hε]

/-- Image of $\{x_{u,0}, x_{u,n_u}\}$ under `cubeCoordMap G ε u j` equals
$\{x_{u,j}, x_{u,j+1}\}$. -/
theorem image_cubeCoordMap_endpoints {m : ℕ} (G : CubeGrid m)
    (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool) (u : Fin m) (j : Fin (G.subdiv u)) :
    cubeCoordMap G ε u j '' ({cubeLeftEndpoint G u, cubeRightEndpoint G u} : Set ℝ) =
      {G.nodes u j.castSucc, G.nodes u j.succ} := by
  rw [image_pair, cubeCoordMap_leftEndpoint, cubeCoordMap_rightEndpoint]
  by_cases hε : ε u j <;> simp [hε, pair_comm]

private lemma iUnion_Icc_fin_succ {n : ℕ} (hn : 1 ≤ n) {f : Fin (n + 1) → ℝ} (hf : StrictMono f) :
    (⋃ j : Fin n, Icc (f j.castSucc) (f j.succ)) = Icc (f 0) (f (Fin.last n)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn_pos
    · ext x; simp [Fin.exists_fin_one, Fin.last]
    · ext x
      rw [mem_iUnion, Fin.exists_fin_succ']
      have hf' : StrictMono (fun k : Fin (n + 1) ↦ f k.castSucc) :=
        fun _ _ hlt ↦ hf (Fin.castSucc_lt_castSucc_iff.mpr hlt)
      have hrec := Set.ext_iff.mp (ih (Nat.succ_le_of_lt hn_pos) hf') x
      rw [mem_iUnion] at hrec
      simp only [Fin.castSucc_zero, Fin.castSucc_succ] at hrec
      rw [hrec]
      simp only [mem_Icc, Fin.succ_last]
      constructor
      · rintro (⟨hx0, hxn⟩ | ⟨hxn, hxn1⟩)
        · exact ⟨hx0, hxn.trans (hf.monotone (Fin.le_last _))⟩
        · exact ⟨(hf.monotone (Fin.zero_le _)).trans hxn, hxn1⟩
      · rintro ⟨hx0, hxn1⟩
        by_cases hx : x ≤ f (Fin.last n).castSucc
        · exact Or.inl ⟨hx0, hx⟩
        · exact Or.inr ⟨le_of_not_ge hx, hxn1⟩

/-- Coordinate interval tiling
$\bigcup_{j=0}^{n_u - 1} [x_{u,j}, x_{u,j+1}] = [x_{u,0}, x_{u,n_u}]$. -/
theorem iUnion_Icc_nodes_eq {m : ℕ} (G : CubeGrid m) (u : Fin m) :
    (⋃ j : Fin (G.subdiv u), Icc (G.nodes u j.castSucc) (G.nodes u j.succ)) =
      Icc (cubeLeftEndpoint G u) (cubeRightEndpoint G u) :=
  iUnion_Icc_fin_succ (G.one_le_subdiv u) (G.strictMono_nodes u)

/-- Multivariate signed IFS branch $l_i : \mathbb{R}^m \to \mathbb{R}^m$ defined coordinate-wise by
$l_i(x)_u = l_{u,i_u}(x_u)$ for $i \in \mathcal{N}$. -/
noncomputable def cubeIFSMap {m : ℕ} (G : CubeGrid m)
    (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool) (i : CubeIndex G)
    (x : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun u ↦ cubeCoordMap G ε u (i u) (x u))

@[simp, grind =]
lemma cubeIFSMap_apply {m : ℕ} (G : CubeGrid m)
    (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool) (i : CubeIndex G)
    (x : EuclideanSpace ℝ (Fin m)) (u : Fin m) :
    cubeIFSMap G ε i x u = cubeCoordMap G ε u (i u) (x u) := rfl

@[fun_prop]
lemma continuous_cubeIFSMap {m : ℕ} (G : CubeGrid m)
    (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool) (i : CubeIndex G) :
    Continuous (cubeIFSMap G ε i) := by
  let e := EuclideanSpace.equiv (Fin m) ℝ
  change Continuous (fun x ↦ e.symm (fun u ↦ cubeCoordMap G ε u (i u) (e x u)))
  exact e.symm.continuous.comp (continuous_pi fun u ↦
    (continuous_cubeCoordMap G ε u (i u)).comp ((continuous_apply u).comp e.continuous))

/-- Coordinate-wise inverse $l_i^{-1} : \mathbb{R}^m \to \mathbb{R}^m$ of `cubeIFSMap G ε i`. -/
noncomputable def cubeIFSInvMap {m : ℕ} (G : CubeGrid m)
    (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool) (i : CubeIndex G)
    (y : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun u ↦ cubeCoordInvMap G ε u (i u) (y u))

@[simp, grind =]
lemma cubeIFSInvMap_apply {m : ℕ} (G : CubeGrid m)
    (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool) (i : CubeIndex G)
    (y : EuclideanSpace ℝ (Fin m)) (u : Fin m) :
    cubeIFSInvMap G ε i y u = cubeCoordInvMap G ε u (i u) (y u) := rfl

@[fun_prop]
lemma continuous_cubeIFSInvMap {m : ℕ} (G : CubeGrid m)
    (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool) (i : CubeIndex G) :
    Continuous (cubeIFSInvMap G ε i) := by
  let e := EuclideanSpace.equiv (Fin m) ℝ
  change Continuous (fun y ↦ e.symm (fun u ↦ cubeCoordInvMap G ε u (i u) (e y u)))
  exact e.symm.continuous.comp (continuous_pi fun u ↦
    (continuous_cubeCoordInvMap G ε u (i u)).comp ((continuous_apply u).comp e.continuous))

/-- Left inverse identity $l_i^{-1}(l_i(x)) = x$ on `EuclideanSpace ℝ (Fin m)`. -/
@[simp, grind =]
theorem cubeIFSInvMap_cubeIFSMap {m : ℕ} (G : CubeGrid m)
    (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool) (i : CubeIndex G)
    (x : EuclideanSpace ℝ (Fin m)) :
    cubeIFSInvMap G ε i (cubeIFSMap G ε i x) = x := by
  ext u; simp

/-- Right inverse identity $l_i(l_i^{-1}(y)) = y$ on `EuclideanSpace ℝ (Fin m)`. -/
@[simp, grind =]
theorem cubeIFSMap_cubeIFSInvMap {m : ℕ} (G : CubeGrid m)
    (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool) (i : CubeIndex G)
    (y : EuclideanSpace ℝ (Fin m)) :
    cubeIFSMap G ε i (cubeIFSInvMap G ε i y) = y := by
  ext u; simp

/-- Every branch `cubeIFSMap G ε i` is injective on `EuclideanSpace ℝ (Fin m)`. -/
theorem injective_cubeIFSMap {m : ℕ} (G : CubeGrid m)
    (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool) (i : CubeIndex G) :
    Function.Injective (cubeIFSMap G ε i) :=
  Function.LeftInverse.injective (cubeIFSInvMap_cubeIFSMap G ε i)

/-- The IFS family `cubeIFSMap G ε` satisfies `Dynamics.IsInjectiveIFS`. -/
theorem isInjectiveIFS_cubeIFSMap {m : ℕ} (G : CubeGrid m)
    (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool) :
    Dynamics.IsInjectiveIFS (cubeIFSMap G ε) :=
  fun i ↦ injective_cubeIFSMap G ε i

/-- Affine combination identity $l_i((1 - \mu) x + \mu y) = (1 - \mu) l_i(x) + \mu l_i(y)$ on
`EuclideanSpace ℝ (Fin m)`. -/
theorem cubeIFSMap_comb {m : ℕ} (G : CubeGrid m)
    (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool) (i : CubeIndex G)
    (μ : ℝ) (x y : EuclideanSpace ℝ (Fin m)) :
    cubeIFSMap G ε i ((1 - μ) • x + μ • y) =
      (1 - μ) • cubeIFSMap G ε i x + μ • cubeIFSMap G ε i y := by
  ext u; simpa using cubeCoordMap_comb G ε u (i u) μ (x u) (y u)

/-- Bundled `AffineMap` structure for `cubeIFSMap G ε i` on `EuclideanSpace ℝ (Fin m)`. -/
noncomputable def cubeIFSAffineMap {m : ℕ} (G : CubeGrid m)
    (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool) (i : CubeIndex G) :
    EuclideanSpace ℝ (Fin m) →ᵃ[ℝ] EuclideanSpace ℝ (Fin m) where
  toFun := cubeIFSMap G ε i
  linear :=
    { toFun := fun v ↦ WithLp.toLp 2 fun u ↦
        (((if ε u (i u) then G.nodes u (i u).castSucc else G.nodes u (i u).succ) -
            (if ε u (i u) then G.nodes u (i u).succ else G.nodes u (i u).castSucc)) /
          cubeSideLength G u) * v u
      map_add' := fun v w ↦ by ext u; simp [mul_add]
      map_smul' := fun c v ↦ by ext u; simp [mul_left_comm] }
  map_vadd' p v := by
    ext u
    change cubeCoordMap G ε u (i u) (v u + p u) =
      (((if ε u (i u) then G.nodes u (i u).castSucc else G.nodes u (i u).succ) -
          (if ε u (i u) then G.nodes u (i u).succ else G.nodes u (i u).castSucc)) /
        cubeSideLength G u) * v u + cubeCoordMap G ε u (i u) (p u)
    simp only [cubeCoordMap]
    ring

@[simp, grind =]
lemma coe_cubeIFSAffineMap {m : ℕ} (G : CubeGrid m)
    (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool) (i : CubeIndex G) :
    (cubeIFSAffineMap G ε i : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) =
      cubeIFSMap G ε i := rfl

/-- Image of the rectangular box $K$ under branch $l_i$ equals the closed sub-box
$\prod_{u=1}^m [x_{u,i_u}, x_{u,i_u+1}]$. -/
theorem image_cubeIFSMap_cubeBox {m : ℕ} (G : CubeGrid m)
    (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool) (i : CubeIndex G) :
    cubeIFSMap G ε i '' cubeBox G =
      {y | ∀ u : Fin m, y u ∈ Icc (G.nodes u (i u).castSucc) (G.nodes u (i u).succ)} := by
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩ u
    rw [cubeIFSMap_apply, ← image_cubeCoordMap_Icc G ε u (i u)]
    exact mem_image_of_mem _ (hx u)
  · intro hy
    refine ⟨cubeIFSInvMap G ε i y, fun u ↦ ?_, cubeIFSMap_cubeIFSInvMap G ε i y⟩
    have hmem : y u ∈ cubeCoordMap G ε u (i u) ''
        Icc (cubeLeftEndpoint G u) (cubeRightEndpoint G u) := by
      rw [image_cubeCoordMap_Icc G ε u (i u)]; exact hy u
    rcases hmem with ⟨t, ht, hty⟩
    have ht_eq : cubeCoordInvMap G ε u (i u) (y u) = t := by
      rw [← hty, cubeCoordInvMap_cubeCoordMap]
    simpa [ht_eq] using ht

/-- Self-tiling identity $\bigcup_{i \in \mathcal{N}} l_i(K) = K$ for the rectangular box. -/
@[simp]
theorem iUnion_cubeIFSMap_cubeBox {m : ℕ} (G : CubeGrid m)
    (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool) :
    (⋃ i : CubeIndex G, cubeIFSMap G ε i '' cubeBox G) = cubeBox G := by
  ext y
  simp only [mem_iUnion, image_cubeIFSMap_cubeBox, Set.mem_ofPred, mem_cubeBox_iff]
  constructor
  · rintro ⟨i, hi⟩ u
    have hmem : y u ∈ ⋃ j : Fin (G.subdiv u), Icc (G.nodes u j.castSucc) (G.nodes u j.succ) :=
      mem_iUnion.mpr ⟨i u, hi u⟩
    rwa [iUnion_Icc_nodes_eq G u] at hmem
  · intro hy
    have hex : ∀ u : Fin m, ∃ j : Fin (G.subdiv u),
        y u ∈ Icc (G.nodes u j.castSucc) (G.nodes u j.succ) := fun u ↦ by
      have hmem := hy u
      rwa [← iUnion_Icc_nodes_eq G u, mem_iUnion] at hmem
    choose i hi using hex
    exact ⟨i, hi⟩

/-- Grid vertex generation identity $\bigcup_{i \in \mathcal{N}} l_i(V_0) = V$. -/
@[simp]
theorem iUnion_cubeIFSMap_cubeCorners {m : ℕ} (G : CubeGrid m)
    (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool) :
    (⋃ i : CubeIndex G, cubeIFSMap G ε i '' cubeCorners G) = cubeGridSet G := by
  ext y
  simp only [mem_iUnion, mem_image, mem_cubeCorners_iff, mem_cubeGridSet_iff]
  constructor
  · rintro ⟨i, x, hx, rfl⟩ u
    rcases hx u with hL | hR
    · rw [cubeIFSMap_apply, hL, cubeCoordMap_leftEndpoint]
      by_cases hε : ε u (i u) <;> simp [hε]
    · rw [cubeIFSMap_apply, hR, cubeCoordMap_rightEndpoint]
      by_cases hε : ε u (i u) <;> simp [hε]
  · intro hy
    have hex : ∀ u : Fin m, ∃ (j : Fin (G.subdiv u)) (t : ℝ),
        (t = cubeLeftEndpoint G u ∨ t = cubeRightEndpoint G u) ∧
          cubeCoordMap G ε u j t = y u := fun u ↦ by
      rcases hy u with ⟨k, hk⟩
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ k.2) with hlast | hlt
      · let jLast : Fin (G.subdiv u) := ⟨G.subdiv u - 1, by have := G.one_le_subdiv u; omega⟩
        have hk_eq : k = jLast.succ := by
          ext; simp [jLast]; have := G.one_le_subdiv u; omega
        rw [hk_eq] at hk
        by_cases hε : ε u jLast
        · exact ⟨jLast, cubeLeftEndpoint G u, Or.inl rfl, by rw [← hk]; simp [hε]⟩
        · exact ⟨jLast, cubeRightEndpoint G u, Or.inr rfl, by rw [← hk]; simp [hε]⟩
      · let jCur : Fin (G.subdiv u) := ⟨k.1, hlt⟩
        have hk_eq : k = jCur.castSucc := rfl
        rw [hk_eq] at hk
        by_cases hε : ε u jCur
        · exact ⟨jCur, cubeRightEndpoint G u, Or.inr rfl, by rw [← hk]; simp [hε]⟩
        · exact ⟨jCur, cubeLeftEndpoint G u, Or.inl rfl, by rw [← hk]; simp [hε]⟩
    choose i t ht hmap using hex
    exact ⟨i, WithLp.toLp 2 t, ht, by ext u; exact hmap u⟩

/-- Maximum coordinate contraction ratio $\max_{u, j} r_{u,j} \in \mathbb{R}_{\ge 0}$. -/
noncomputable def cubeMaxRatio {m : ℕ} (G : CubeGrid m) : ℝ≥0 :=
  Finset.univ.sup fun p : Σ u : Fin m, Fin (G.subdiv u) ↦
    Real.toNNReal (cubeCoordRatio G p.1 p.2)

lemma cubeCoordRatio_le_cubeMaxRatio {m : ℕ} (G : CubeGrid m) (u : Fin m)
    (j : Fin (G.subdiv u)) :
    cubeCoordRatio G u j ≤ (cubeMaxRatio G : ℝ) := by
  have hle : Real.toNNReal (cubeCoordRatio G u j) ≤ cubeMaxRatio G :=
    Finset.le_sup (f := fun p : Σ u : Fin m, Fin (G.subdiv u) ↦
      Real.toNNReal (cubeCoordRatio G p.1 p.2)) (Finset.mem_univ ⟨u, j⟩)
  exact (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.mpr hle)

/-- When every coordinate has at least $2$ subintervals, `cubeMaxRatio G < 1`. -/
theorem cubeMaxRatio_lt_one {m : ℕ} (G : CubeGrid m) (h2 : ∀ u : Fin m, 2 ≤ G.subdiv u) :
    cubeMaxRatio G < 1 := by
  rw [cubeMaxRatio, Finset.sup_lt_iff (bot_lt_iff_ne_bot.mpr one_ne_zero)]
  rintro ⟨u, j⟩ _
  exact Real.toNNReal_lt_one.mpr ((cubeCoordRatio_lt_one_iff G u j).mpr (h2 u))

/-- Euclidean Lipschitz contraction bound $\mathrm{dist}(l_i(x), l_i(y)) \le
\mathrm{cubeMaxRatio}(G)\, \mathrm{dist}(x, y)$ for every branch $i \in \mathcal{N}$. -/
theorem dist_cubeIFSMap_le {m : ℕ} (G : CubeGrid m)
    (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool) (i : CubeIndex G)
    (x y : EuclideanSpace ℝ (Fin m)) :
    dist (cubeIFSMap G ε i x) (cubeIFSMap G ε i y) ≤ (cubeMaxRatio G : ℝ) * dist x y := by
  have hsq : dist (cubeIFSMap G ε i x) (cubeIFSMap G ε i y) ^ 2 ≤
      ((cubeMaxRatio G : ℝ) * dist x y) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, mul_pow, EuclideanSpace.dist_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    rw [cubeIFSMap_apply, cubeIFSMap_apply, dist_cubeCoordMap, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (cubeCoordRatio_pos G u (i u)).le
        (cubeCoordRatio_le_cubeMaxRatio G u (i u)) 2)
      (sq_nonneg _)
  exact le_of_sq_le_sq hsq (mul_nonneg (NNReal.coe_nonneg _) dist_nonneg)

/-- When $2 \le n_u$ for every coordinate $u$, `cubeIFSMap G ε` is hyperbolic with factor
`cubeMaxRatio G`. -/
theorem isHyperbolicIFSWith_cubeIFSMap {m : ℕ} (G : CubeGrid m)
    (h2 : ∀ u : Fin m, 2 ≤ G.subdiv u) (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool) :
    Dynamics.IsHyperbolicIFSWith (cubeMaxRatio G) (cubeIFSMap G ε) :=
  ⟨cubeMaxRatio_lt_one G h2,
    fun i ↦ LipschitzWith.of_dist_le_mul (dist_cubeIFSMap_le G ε i)⟩

/-- When $2 \le n_u$ for every coordinate $u$, `cubeIFSMap G ε` is a hyperbolic IFS. -/
theorem isHyperbolicIFS_cubeIFSMap {m : ℕ} (G : CubeGrid m)
    (h2 : ∀ u : Fin m, 2 ≤ G.subdiv u) (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool) :
    Dynamics.IsHyperbolicIFS (cubeIFSMap G ε) :=
  (isHyperbolicIFSWith_cubeIFSMap G h2 ε).isHyperbolicIFS

/-- Closed rectangular box `cubeBox G` bundled as an element of `NonemptyCompacts`. -/
def cubeBoxCompacts {m : ℕ} (G : CubeGrid m) : NonemptyCompacts (EuclideanSpace ℝ (Fin m)) where
  carrier := cubeBox G
  isCompact' := isCompact_cubeBox G
  nonempty' := cubeBox_nonempty G

@[simp, norm_cast, grind =]
lemma coe_cubeBoxCompacts {m : ℕ} (G : CubeGrid m) :
    (cubeBoxCompacts G : Set (EuclideanSpace ℝ (Fin m))) = cubeBox G := rfl

/-- When $2 \le n_u$ for every coordinate $u$, `cubeBoxCompacts G` is the unique compact
Hutchinson–Barnsley attractor of `cubeIFSMap G ε`. -/
theorem cubeBoxCompacts_eq_attractor {m : ℕ} (G : CubeGrid m)
    (h2 : ∀ u : Fin m, 2 ≤ G.subdiv u) (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool) :
    cubeBoxCompacts G = (isHyperbolicIFS_cubeIFSMap G h2 ε).attractor :=
  Dynamics.eq_attractor_of_iUnion_image_eq (isHyperbolicIFS_cubeIFSMap G h2 ε)
    (iUnion_cubeIFSMap_cubeBox G ε)

/-- Set-level identification of the attractor of `cubeIFSMap G ε` with `cubeBox G`. -/
@[simp]
theorem coe_attractor_cubeIFSMap {m : ℕ} (G : CubeGrid m)
    (h2 : ∀ u : Fin m, 2 ≤ G.subdiv u) (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool) :
    ((isHyperbolicIFS_cubeIFSMap G h2 ε).attractor : Set (EuclideanSpace ℝ (Fin m))) =
      cubeBox G := by
  rw [← cubeBoxCompacts_eq_attractor G h2 ε, coe_cubeBoxCompacts]

/-- Whenever all coordinates share contraction ratio $r \in (0, 1)$ for branch $i$,
`cubeIFSMap G ε i` is a contracting Euclidean similarity with ratio $r$. -/
theorem isContractingSimilarity_cubeIFSMap_of_eq {m : ℕ} (G : CubeGrid m)
    (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool) {i : CubeIndex G} {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (heq : ∀ u : Fin m, cubeCoordRatio G u (i u) = r) :
    Dynamics.IsContractingSimilarity r (cubeIFSMap G ε i) := by
  rw [Dynamics.isContractingSimilarity_iff]
  refine ⟨hr0, hr1, fun x y ↦ ?_⟩
  have hsq : dist (cubeIFSMap G ε i x) (cubeIFSMap G ε i y) ^ 2 = (r * dist x y) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, mul_pow, EuclideanSpace.dist_sq_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [cubeIFSMap_apply, cubeIFSMap_apply, dist_cubeCoordMap, heq u, mul_pow]
  exact le_antisymm
    (le_of_sq_le_sq hsq.le (mul_nonneg hr0.le dist_nonneg))
    (le_of_sq_le_sq hsq.ge dist_nonneg)

/-- In dimension $m = 1$ with $2 \le n_0$, every branch `cubeIFSMap G ε i` of any (possibly
non-uniform) grid `G : CubeGrid 1` is a contracting similarity with ratio
`cubeCoordRatio G 0 (i 0)`. -/
theorem isContractingSimilarity_cubeIFSMap_dim_one (G : CubeGrid 1) (h2 : 2 ≤ G.subdiv 0)
    (ε : ∀ u : Fin 1, Fin (G.subdiv u) → Bool) (i : CubeIndex G) :
    Dynamics.IsContractingSimilarity (cubeCoordRatio G 0 (i 0)) (cubeIFSMap G ε i) :=
  isContractingSimilarity_cubeIFSMap_of_eq G ε (cubeCoordRatio_pos G 0 (i 0))
    ((cubeCoordRatio_lt_one_iff G 0 (i 0)).mpr h2)
    (fun u ↦ by rw [Subsingleton.elim u 0])

/-- For any uniform rectangular grid `uniformCubeGrid m n hn a b hab` with $2 \le n$, every
branch `cubeIFSMap` is a contracting Euclidean similarity with ratio $1 / n$. -/
theorem isContractingSimilarity_cubeIFSMap_uniformCubeGrid (m n : ℕ) (hn : 1 ≤ n) (h2 : 2 ≤ n)
    (a b : Fin m → ℝ) (hab : ∀ u, a u < b u)
    (ε : ∀ u : Fin m, Fin ((uniformCubeGrid m n hn a b hab).subdiv u) → Bool)
    (i : CubeIndex (uniformCubeGrid m n hn a b hab)) :
    Dynamics.IsContractingSimilarity (1 / (n : ℝ))
      (cubeIFSMap (uniformCubeGrid m n hn a b hab) ε i) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hn).bot_lt
  have h1n_lt : 1 / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr (by exact_mod_cast h2)
  exact isContractingSimilarity_cubeIFSMap_of_eq (uniformCubeGrid m n hn a b hab) ε
    (div_pos one_pos hn_pos) h1n_lt
    (fun u ↦ cubeCoordRatio_uniformCubeGrid m n hn a b hab u (i u))

/-! ### One-dimensional p.c.f. self-similar structure and boundary (`Case 2(i)`) -/

private lemma eq_corner_of_mem_criticalOverlap_dim_one (G : CubeGrid 1)
    (ε : ∀ u : Fin 1, Fin (G.subdiv u) → Bool)
    {i₁ i₂ : CubeIndex G} (hne : i₁ ≠ i₂)
    {x₁ x₂ : EuclideanSpace ℝ (Fin 1)} (hx₁ : x₁ ∈ cubeBox G) (hx₂ : x₂ ∈ cubeBox G)
    (heq : cubeIFSMap G ε i₁ x₁ = cubeIFSMap G ε i₂ x₂) :
    x₁ ∈ cubeCorners G := by
  intro u; rw [Subsingleton.elim u 0]
  have hj_ne : i₁ 0 ≠ i₂ 0 := fun h ↦ hne (funext fun v ↦ by rw [Subsingleton.elim v 0]; exact h)
  have hval : cubeCoordMap G ε 0 (i₁ 0) (x₁ 0) = cubeCoordMap G ε 0 (i₂ 0) (x₂ 0) :=
    congr_arg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) heq
  have hm₁ : cubeCoordMap G ε 0 (i₁ 0) (x₁ 0) ∈
      Icc (G.nodes 0 (i₁ 0).castSucc) (G.nodes 0 (i₁ 0).succ) := by
    rw [← image_cubeCoordMap_Icc G ε 0 (i₁ 0)]; exact mem_image_of_mem _ (hx₁ 0)
  have hm₂ : cubeCoordMap G ε 0 (i₁ 0) (x₁ 0) ∈
      Icc (G.nodes 0 (i₂ 0).castSucc) (G.nodes 0 (i₂ 0).succ) := by
    rw [hval, ← image_cubeCoordMap_Icc G ε 0 (i₂ 0)]; exact mem_image_of_mem _ (hx₂ 0)
  have hnode : cubeCoordMap G ε 0 (i₁ 0) (x₁ 0) = G.nodes 0 (i₁ 0).castSucc ∨
      cubeCoordMap G ε 0 (i₁ 0) (x₁ 0) = G.nodes 0 (i₁ 0).succ := by
    rcases lt_or_gt_of_ne hj_ne with hlt | hgt
    · right; have hle := (G.strictMono_nodes 0).monotone (Fin.succ_le_castSucc_iff.mpr hlt)
      linarith [hm₁.2, hm₂.1]
    · left; have hle := (G.strictMono_nodes 0).monotone (Fin.succ_le_castSucc_iff.mpr hgt)
      linarith [hm₁.1, hm₂.2]
  rcases hnode with hcast | hsucc
  · by_cases hε : ε 0 (i₁ 0)
    · exact Or.inr (injective_cubeCoordMap G ε 0 (i₁ 0) (by simp [hε, hcast]))
    · exact Or.inl (injective_cubeCoordMap G ε 0 (i₁ 0) (by simp [hε, hcast]))
  · by_cases hε : ε 0 (i₁ 0)
    · exact Or.inl (injective_cubeCoordMap G ε 0 (i₁ 0) (by simp [hε, hsucc]))
    · exact Or.inr (injective_cubeCoordMap G ε 0 (i₁ 0) (by simp [hε, hsucc]))

private lemma step_corner_preimage_dim_one (G : CubeGrid 1)
    (ε : ∀ u : Fin 1, Fin (G.subdiv u) → Bool)
    {i : CubeIndex G} {y : EuclideanSpace ℝ (Fin 1)} (hy : y ∈ cubeBox G) :
    (cubeIFSMap G ε i y 0 = cubeLeftEndpoint G 0 →
      (i 0).1 = 0 ∧
        y 0 = (if ε 0 (i 0) then cubeRightEndpoint G 0 else cubeLeftEndpoint G 0)) ∧
    (cubeIFSMap G ε i y 0 = cubeRightEndpoint G 0 →
      (i 0).1 = G.subdiv 0 - 1 ∧
        y 0 = (if ε 0 (i 0) then cubeLeftEndpoint G 0 else cubeRightEndpoint G 0)) := by
  have hm : cubeCoordMap G ε 0 (i 0) (y 0) ∈
      Icc (G.nodes 0 (i 0).castSucc) (G.nodes 0 (i 0).succ) := by
    rw [← image_cubeCoordMap_Icc G ε 0 (i 0)]; exact mem_image_of_mem _ (hy 0)
  constructor
  · intro hL
    rw [cubeIFSMap_apply] at hL
    have hle : G.nodes 0 (i 0).castSucc ≤ G.nodes 0 0 := by
      simpa [hL, cubeLeftEndpoint] using hm.1
    have hi0 : (i 0).castSucc = 0 :=
      le_antisymm ((G.strictMono_nodes 0).le_iff_le.mp hle) (Fin.zero_le _)
    refine ⟨congr_arg Fin.val hi0, injective_cubeCoordMap G ε 0 (i 0) ?_⟩
    rw [hL, cubeLeftEndpoint, ← hi0]
    by_cases hε : ε 0 (i 0)
    · have h1 := cubeCoordMap_rightEndpoint G ε 0 (i 0)
      simp only [hε, ↓reduceIte] at h1 ⊢
      exact h1.symm
    · have h1 := cubeCoordMap_leftEndpoint G ε 0 (i 0)
      have hL0 : G.nodes 0 (i 0).castSucc = cubeLeftEndpoint G 0 := by
        rw [hi0, cubeLeftEndpoint]
      simp only [hε, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      rw [hL0]
      exact (hL0 ▸ h1).symm
  · intro hR
    rw [cubeIFSMap_apply] at hR
    have hge : G.nodes 0 (Fin.last (G.subdiv 0)) ≤ G.nodes 0 (i 0).succ := by
      simpa [hR, cubeRightEndpoint] using hm.2
    have hilast : (i 0).succ = Fin.last (G.subdiv 0) :=
      le_antisymm (Fin.le_last _) ((G.strictMono_nodes 0).le_iff_le.mp hge)
    have hval_last : (i 0).1 + 1 = G.subdiv 0 := congr_arg Fin.val hilast
    refine ⟨by omega, injective_cubeCoordMap G ε 0 (i 0) ?_⟩
    rw [hR, cubeRightEndpoint, ← hilast]
    by_cases hε : ε 0 (i 0)
    · have h1 := cubeCoordMap_leftEndpoint G ε 0 (i 0)
      simp only [hε, ↓reduceIte] at h1 ⊢
      exact h1.symm
    · have h1 := cubeCoordMap_rightEndpoint G ε 0 (i 0)
      have hR0 : G.nodes 0 (i 0).succ = cubeRightEndpoint G 0 := by
        rw [hilast, cubeRightEndpoint]
      simp only [hε, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      rw [hR0]
      exact (hR0 ▸ h1).symm

private lemma preimage_mem_cubeCorners_dim_one (G : CubeGrid 1)
    (ε : ∀ u : Fin 1, Fin (G.subdiv u) → Bool)
    {i : CubeIndex G} {y : EuclideanSpace ℝ (Fin 1)} (hy : y ∈ cubeBox G)
    (hmap : cubeIFSMap G ε i y ∈ cubeCorners G) :
    y ∈ cubeCorners G := by
  have hc := step_corner_preimage_dim_one G ε (i := i) hy
  intro u; rw [Subsingleton.elim u 0]
  rcases hmap 0 with hL | hR
  · have hy0 := (hc.1 hL).2
    by_cases hε : ε 0 (i 0)
    · exact Or.inr (by simpa [hε] using hy0)
    · exact Or.inl (by simpa [hε] using hy0)
  · have hy0 := (hc.2 hR).2
    by_cases hε : ε 0 (i 0)
    · exact Or.inl (by simpa [hε] using hy0)
    · exact Or.inr (by simpa [hε] using hy0)

private lemma unique_branch_of_corner_dim_one (G : CubeGrid 1)
    (ε : ∀ u : Fin 1, Fin (G.subdiv u) → Bool)
    {i₁ i₂ : CubeIndex G} {y₁ y₂ : EuclideanSpace ℝ (Fin 1)}
    (hy₁ : y₁ ∈ cubeBox G) (hy₂ : y₂ ∈ cubeBox G)
    (heq : cubeIFSMap G ε i₁ y₁ = cubeIFSMap G ε i₂ y₂)
    (hcorn : cubeIFSMap G ε i₁ y₁ ∈ cubeCorners G) :
    i₁ = i₂ := by
  have hc₁ := step_corner_preimage_dim_one G ε (i := i₁) hy₁
  have hc₂ := step_corner_preimage_dim_one G ε (i := i₂) hy₂
  have hval0 : cubeIFSMap G ε i₁ y₁ 0 = cubeIFSMap G ε i₂ y₂ 0 :=
    congr_arg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) heq
  ext u; rw [Subsingleton.elim u 0]
  rcases hcorn 0 with hL | hR
  · exact (hc₁.1 hL).1.trans (hc₂.1 (hval0 ▸ hL)).1.symm
  · exact (hc₁.2 hR).1.trans (hc₂.2 (hval0 ▸ hR)).1.symm

private lemma unique_coding_of_mem_cubeCorners_dim_one (G : CubeGrid 1)
    (ε : ∀ u : Fin 1, Fin (G.subdiv u) → Bool)
    {π : (ℕ → CubeIndex G) → EuclideanSpace ℝ (Fin 1)}
    (hπ : Dynamics.IsCodingMap (cubeIFSMap G ε) (cubeBox G) π)
    {ω₁ ω₂ : ℕ → CubeIndex G} {v : EuclideanSpace ℝ (Fin 1)}
    (hv : v ∈ cubeCorners G) (h₁ : π ω₁ = v) (h₂ : π ω₂ = v) :
    ω₁ = ω₂ := by
  have hstep : ∀ n : ℕ,
      π (Dynamics.seqShift^[n] ω₁) = π (Dynamics.seqShift^[n] ω₂) ∧
        π (Dynamics.seqShift^[n] ω₁) ∈ cubeCorners G := by
    intro n
    induction n with
    | zero => exact ⟨h₁.trans h₂.symm, h₁.symm ▸ hv⟩
    | succ n ih =>
      rcases ih with ⟨heq_n, hcorn_n⟩
      set τ₁ := Dynamics.seqShift^[n] ω₁
      set τ₂ := Dynamics.seqShift^[n] ω₂
      have hp₁ : π τ₁ = cubeIFSMap G ε (τ₁ 0) (π (Dynamics.seqShift τ₁)) := by
        rw [← hπ.map_seqPrepend, Dynamics.seqPrepend_zero_seqShift]
      have hp₂ : π τ₂ = cubeIFSMap G ε (τ₂ 0) (π (Dynamics.seqShift τ₂)) := by
        rw [← hπ.map_seqPrepend, Dynamics.seqPrepend_zero_seqShift]
      have hmap_eq : cubeIFSMap G ε (τ₁ 0) (π (Dynamics.seqShift τ₁)) =
          cubeIFSMap G ε (τ₂ 0) (π (Dynamics.seqShift τ₂)) :=
        hp₁.symm.trans (heq_n.trans hp₂)
      have hmap_corn : cubeIFSMap G ε (τ₁ 0) (π (Dynamics.seqShift τ₁)) ∈ cubeCorners G :=
        hp₁ ▸ hcorn_n
      have ht0 : τ₁ 0 = τ₂ 0 :=
        unique_branch_of_corner_dim_one G ε (hπ.mem_attractor _) (hπ.mem_attractor _)
          hmap_eq hmap_corn
      have heq_succ : π (Dynamics.seqShift τ₁) = π (Dynamics.seqShift τ₂) :=
        injective_cubeIFSMap G ε (τ₁ 0) (hmap_eq.trans (by rw [ht0]))
      have hc_succ : π (Dynamics.seqShift τ₁) ∈ cubeCorners G :=
        preimage_mem_cubeCorners_dim_one G ε (hπ.mem_attractor _) hmap_corn
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact ⟨heq_succ, hc_succ⟩
  funext n
  rcases hstep n with ⟨heq_n, hcorn_n⟩
  set τ₁ := Dynamics.seqShift^[n] ω₁
  set τ₂ := Dynamics.seqShift^[n] ω₂
  have hp₁ : π τ₁ = cubeIFSMap G ε (τ₁ 0) (π (Dynamics.seqShift τ₁)) := by
    rw [← hπ.map_seqPrepend, Dynamics.seqPrepend_zero_seqShift]
  have hp₂ : π τ₂ = cubeIFSMap G ε (τ₂ 0) (π (Dynamics.seqShift τ₂)) := by
    rw [← hπ.map_seqPrepend, Dynamics.seqPrepend_zero_seqShift]
  have ht0 : τ₁ 0 = τ₂ 0 :=
    unique_branch_of_corner_dim_one G ε (hπ.mem_attractor _) (hπ.mem_attractor _)
      (hp₁.symm.trans (heq_n.trans hp₂)) (hp₁ ▸ hcorn_n)
  simpa [τ₁, τ₂, Dynamics.seqShift_iterate] using ht0

private lemma postCritical_image_subset_cubeCorners_dim_one (G : CubeGrid 1)
    (ε : ∀ u : Fin 1, Fin (G.subdiv u) → Bool)
    {π : (ℕ → CubeIndex G) → EuclideanSpace ℝ (Fin 1)}
    (hπ : Dynamics.IsCodingMap (cubeIFSMap G ε) (cubeBox G) π) :
    Dynamics.ifsBoundary (cubeIFSMap G ε) (cubeBox G) π ⊆ cubeCorners G := by
  rw [Dynamics.ifsBoundary_def]
  rintro _ ⟨ω, hω, rfl⟩
  rw [Dynamics.mem_postCriticalSet_iff] at hω
  rcases hω with ⟨m, τ, hτ, rfl⟩
  rw [Dynamics.mem_criticalSet_iff, Dynamics.mem_criticalOverlap_iff] at hτ
  rcases hτ with ⟨i₁, i₂, hne, ⟨x₁, hx₁, hmap₁⟩, ⟨x₂, hx₂, hmap₂⟩⟩
  have hshift1 : π (Dynamics.seqShift τ) ∈ cubeCorners G := by
    have hp : π τ = cubeIFSMap G ε (τ 0) (π (Dynamics.seqShift τ)) := by
      rw [← hπ.map_seqPrepend, Dynamics.seqPrepend_zero_seqShift]
    by_cases h0 : τ 0 = i₁
    · subst h0
      exact eq_corner_of_mem_criticalOverlap_dim_one G ε hne
        (hπ.mem_attractor _) hx₂ (hp.symm.trans hmap₂.symm)
    · exact eq_corner_of_mem_criticalOverlap_dim_one G ε h0
        (hπ.mem_attractor _) hx₁ (hp.symm.trans hmap₁.symm)
  clear hmap₁ hmap₂ hx₁ hx₂ hne i₁ i₂
  induction m with
  | zero => simpa using hshift1
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    set σ := Dynamics.seqShift^[m + 1] τ
    have hp : π σ = cubeIFSMap G ε (σ 0) (π (Dynamics.seqShift σ)) := by
      rw [← hπ.map_seqPrepend, Dynamics.seqPrepend_zero_seqShift]
    exact preimage_mem_cubeCorners_dim_one G ε (hπ.mem_attractor _) (hp ▸ ih)

/-- In dimension $m = 1$ with $2 \le n_0$, for any symbolic coding map $\pi$ onto `cubeBox G`, the
Kigami boundary `Dynamics.ifsBoundary` equals `cubeCorners G = {x_{0,0}, x_{0,n_0}}`. -/
theorem ifsBoundary_cubeIFSMap_dim_one (G : CubeGrid 1) (h2 : 2 ≤ G.subdiv 0)
    (ε : ∀ u : Fin 1, Fin (G.subdiv u) → Bool)
    {π : (ℕ → CubeIndex G) → EuclideanSpace ℝ (Fin 1)}
    (hπ : Dynamics.IsCodingMap (cubeIFSMap G ε) (cubeBox G) π) :
    Dynamics.ifsBoundary (cubeIFSMap G ε) (cubeBox G) π = cubeCorners G := by
  refine Subset.antisymm (postCritical_image_subset_cubeCorners_dim_one G ε hπ) ?_
  let vL : EuclideanSpace ℝ (Fin 1) := cubeCornerPoint G (fun _ ↦ false)
  let vR : EuclideanSpace ℝ (Fin 1) := cubeCornerPoint G (fun _ ↦ true)
  have hvL_corn : vL ∈ cubeCorners G := cubeCornerPoint_mem_cubeCorners G _
  have hvR_corn : vR ∈ cubeCorners G := cubeCornerPoint_mem_cubeCorners G _
  have hvL_box : vL ∈ cubeBox G := cubeCorners_subset_cubeBox G hvL_corn
  have hvR_box : vR ∈ cubeBox G := cubeCorners_subset_cubeBox G hvR_corn
  rcases hπ.range_eq ▸ hvL_box with ⟨ωL, hωL⟩
  rcases hπ.range_eq ▸ hvR_box with ⟨ωR, hωR⟩
  let i₀ : CubeIndex G := fun u ↦ (Subsingleton.elim u 0).symm ▸ ⟨0, by omega⟩
  let i₁ : CubeIndex G := fun u ↦ (Subsingleton.elim u 0).symm ▸ ⟨1, h2⟩
  let iLast : CubeIndex G := fun u ↦ (Subsingleton.elim u 0).symm ▸ ⟨G.subdiv 0 - 1, by omega⟩
  let iPrev : CubeIndex G := fun u ↦ (Subsingleton.elim u 0).symm ▸ ⟨G.subdiv 0 - 2, by omega⟩
  have hne01 : i₀ ≠ i₁ := fun h ↦ by
    have : (0 : ℕ) = 1 := congr_arg Fin.val (congr_fun h 0); omega
  have hnePL : iPrev ≠ iLast := fun h ↦ by
    have : G.subdiv 0 - 2 = G.subdiv 0 - 1 := congr_arg Fin.val (congr_fun h 0); omega
  have hs01 : (i₀ 0).succ = (i₁ 0).castSucc := by ext; simp [i₀, i₁]
  have hsPL : (iPrev 0).succ = (iLast 0).castSucc := by ext; simp [iPrev, iLast]; omega
  have hcrit_of_branch : ∀ (j₁ j₂ : CubeIndex G), j₁ ≠ j₂ →
      ∀ (x : EuclideanSpace ℝ (Fin 1)) (ω : ℕ → CubeIndex G),
        x ∈ cubeBox G → π ω ∈ cubeBox G →
        cubeIFSMap G ε j₁ (π ω) = cubeIFSMap G ε j₂ x →
        π ω ∈ Dynamics.ifsBoundary (cubeIFSMap G ε) (cubeBox G) π := by
    intro j₁ j₂ hne x ω hx hω_box heq
    rw [Dynamics.mem_ifsBoundary_iff]
    refine ⟨ω, ?_, rfl⟩
    rw [Dynamics.mem_postCriticalSet_iff]
    refine ⟨0, Dynamics.seqPrepend j₁ ω, ?_, by simp⟩
    rw [Dynamics.mem_criticalSet_iff, hπ.map_seqPrepend, Dynamics.mem_criticalOverlap_iff]
    exact ⟨j₁, j₂, hne, ⟨π ω, hω_box, rfl⟩, ⟨x, hx, heq.symm⟩⟩
  have hshift_boundary : ∀ ω : ℕ → CubeIndex G,
      π ω ∈ Dynamics.ifsBoundary (cubeIFSMap G ε) (cubeBox G) π →
      π ω ∈ cubeCorners G →
      π (Dynamics.seqShift ω) ∈ Dynamics.ifsBoundary (cubeIFSMap G ε) (cubeBox G) π := by
    intro ω hmem hcorn
    rw [Dynamics.mem_ifsBoundary_iff] at hmem ⊢
    rcases hmem with ⟨τ, hτ, hτ_eq⟩
    have hωτ : ω = τ := unique_coding_of_mem_cubeCorners_dim_one G ε hπ hcorn rfl hτ_eq
    subst hωτ
    exact ⟨Dynamics.seqShift ω, Dynamics.seqShift_mem_postCriticalSet hτ, rfl⟩
  have hadj : ∀ (j₁ j₂ : CubeIndex G), (j₁ 0).succ = (j₂ 0).castSucc →
      cubeIFSMap G ε j₁ (if ε 0 (j₁ 0) then vL else vR) =
        cubeIFSMap G ε j₂ (if ε 0 (j₂ 0) then vR else vL) := by
    intro j₁ j₂ hjs
    ext u; rw [Subsingleton.elim u 0, cubeIFSMap_apply, cubeIFSMap_apply]
    by_cases h₁ : ε 0 (j₁ 0) <;> by_cases h₂ : ε 0 (j₂ 0)
    · simp [h₁, h₂, vL, vR, hjs]
    · simp [h₁, h₂, vL, hjs]
    · simp [h₁, h₂, vR, hjs]
    · simp [h₁, h₂, vL, vR, hjs]
  have hstepL_to_R : ε 0 (i₀ 0) = true → vL ∈ Dynamics.ifsBoundary (cubeIFSMap G ε) (cubeBox G) π →
      vR ∈ Dynamics.ifsBoundary (cubeIFSMap G ε) (cubeBox G) π := by
    intro hε0 hvL
    have hpL : π ωL = cubeIFSMap G ε (ωL 0) (π (Dynamics.seqShift ωL)) := by
      rw [← hπ.map_seqPrepend, Dynamics.seqPrepend_zero_seqShift]
    have hcL := (step_corner_preimage_dim_one G ε (i := ωL 0) (hπ.mem_attractor _)).1
      (by rw [← hpL, hωL]; simp [vL])
    have hiL0 : ωL 0 0 = i₀ 0 := Fin.ext (hcL.1.trans (by simp [i₀]))
    have hsh_eq : π (Dynamics.seqShift ωL) = vR := by
      ext u; rw [Subsingleton.elim u 0, hcL.2, hiL0]; simp [vR, hε0]
    rw [← hsh_eq]
    exact hshift_boundary ωL (hωL.symm ▸ hvL) (hωL.symm ▸ hvL_corn)
  have hstepR_to_L : ε 0 (iLast 0) = true →
      vR ∈ Dynamics.ifsBoundary (cubeIFSMap G ε) (cubeBox G) π →
      vL ∈ Dynamics.ifsBoundary (cubeIFSMap G ε) (cubeBox G) π := by
    intro hεL hvR
    have hpR : π ωR = cubeIFSMap G ε (ωR 0) (π (Dynamics.seqShift ωR)) := by
      rw [← hπ.map_seqPrepend, Dynamics.seqPrepend_zero_seqShift]
    have hcR := (step_corner_preimage_dim_one G ε (i := ωR 0) (hπ.mem_attractor _)).2
      (by rw [← hpR, hωR]; simp [vR])
    have hiR0 : ωR 0 0 = iLast 0 := Fin.ext (hcR.1.trans (by simp [iLast]))
    have hsh_eq : π (Dynamics.seqShift ωR) = vL := by
      ext u; rw [Subsingleton.elim u 0, hcR.2, hiR0]; simp [vL, hεL]
    rw [← hsh_eq]
    exact hshift_boundary ωR (hωR.symm ▸ hvR) (hωR.symm ▸ hvR_corn)
  have hmem_of_hit : ∀ (j₁ j₂ : CubeIndex G), j₁ ≠ j₂ → (j₁ 0).succ = (j₂ 0).castSucc →
      (if ε 0 (j₁ 0) then vL else vR) ∈ Dynamics.ifsBoundary (cubeIFSMap G ε) (cubeBox G) π ∧
        (if ε 0 (j₂ 0) then vR else vL) ∈ Dynamics.ifsBoundary (cubeIFSMap G ε) (cubeBox G) π := by
    intro j₁ j₂ hne hjs
    constructor
    · by_cases h₁ : ε 0 (j₁ 0)
      · simp only [h₁, ↓reduceIte]
        rw [← hωL]
        refine hcrit_of_branch j₁ j₂ hne (if ε 0 (j₂ 0) then vR else vL) ωL
          (by split_ifs <;> assumption) (hωL.symm ▸ hvL_box) ?_
        simpa [hωL, h₁] using hadj j₁ j₂ hjs
      · simp only [h₁, Bool.false_eq_true, ↓reduceIte]
        rw [← hωR]
        refine hcrit_of_branch j₁ j₂ hne (if ε 0 (j₂ 0) then vR else vL) ωR
          (by split_ifs <;> assumption) (hωR.symm ▸ hvR_box) ?_
        simpa [hωR, h₁] using hadj j₁ j₂ hjs
    · by_cases h₂ : ε 0 (j₂ 0)
      · simp only [h₂, ↓reduceIte]
        rw [← hωR]
        refine hcrit_of_branch j₂ j₁ hne.symm (if ε 0 (j₁ 0) then vL else vR) ωR
          (by split_ifs <;> assumption) (hωR.symm ▸ hvR_box) ?_
        simpa [hωR, h₂] using (hadj j₁ j₂ hjs).symm
      · simp only [h₂, Bool.false_eq_true, ↓reduceIte]
        rw [← hωL]
        refine hcrit_of_branch j₂ j₁ hne.symm (if ε 0 (j₁ 0) then vL else vR) ωL
          (by split_ifs <;> assumption) (hωL.symm ▸ hvL_box) ?_
        simpa [hωL, h₂] using (hadj j₁ j₂ hjs).symm
  have h01 := hmem_of_hit i₀ i₁ hne01 hs01
  have hPL := hmem_of_hit iPrev iLast hnePL hsPL
  have hvL_mem : vL ∈ Dynamics.ifsBoundary (cubeIFSMap G ε) (cubeBox G) π := by
    by_cases hε0 : ε 0 (i₀ 0)
    · simpa [hε0] using h01.1
    · by_cases hε1 : ε 0 (i₁ 0)
      · have hvR_mem0 : vR ∈ Dynamics.ifsBoundary (cubeIFSMap G ε) (cubeBox G) π := by
          simpa [hε0] using h01.1
        by_cases hεL : ε 0 (iLast 0)
        · exact hstepR_to_L hεL hvR_mem0
        · simpa [hεL] using hPL.2
      · simpa [hε1] using h01.2
  have hvR_mem : vR ∈ Dynamics.ifsBoundary (cubeIFSMap G ε) (cubeBox G) π := by
    by_cases hεL : ε 0 (iLast 0)
    · simpa [hεL] using hPL.2
    · by_cases hε0 : ε 0 (i₀ 0)
      · exact hstepL_to_R hε0 hvL_mem
      · simpa [hε0] using h01.1
  intro x hx
  rcases hx 0 with hL | hR
  · exact (show x = vL from by ext u; rw [Subsingleton.elim u 0]; simpa [vL] using hL) ▸ hvL_mem
  · exact (show x = vR from by ext u; rw [Subsingleton.elim u 0]; simpa [vR] using hR) ▸ hvR_mem

/-- In dimension $m = 1$ with $2 \le n_0$, for any symbolic coding map $\pi$ onto `cubeBox G`,
`(cubeIFSMap G ε, cubeBox G, π)` is a post-critically finite (p.c.f.) self-similar system with
contraction factor `cubeMaxRatio G`. -/
theorem isPcfIFS_cubeIFSMap_dim_one (G : CubeGrid 1) (h2 : 2 ≤ G.subdiv 0)
    (ε : ∀ u : Fin 1, Fin (G.subdiv u) → Bool)
    {π : (ℕ → CubeIndex G) → EuclideanSpace ℝ (Fin 1)}
    (hπ : Dynamics.IsCodingMap (cubeIFSMap G ε) (cubeBox G) π) :
    Dynamics.IsPcfIFS (cubeMaxRatio G) (cubeIFSMap G ε) (cubeBox G) π := by
  rw [Dynamics.isPcfIFS_iff]
  refine ⟨isHyperbolicIFSWith_cubeIFSMap G (fun u ↦ by rw [Subsingleton.elim u 0]; exact h2) ε,
    isInjectiveIFS_cubeIFSMap G ε, hπ, ?_⟩
  have hsub : ∀ ω ∈ Dynamics.postCriticalSet (cubeIFSMap G ε) (cubeBox G) π,
      π ω ∈ cubeCorners G := fun ω hω ↦
    postCritical_image_subset_cubeCorners_dim_one G ε hπ ⟨ω, hω, rfl⟩
  have hinj : Set.InjOn π (Dynamics.postCriticalSet (cubeIFSMap G ε) (cubeBox G) π) :=
    fun ω₁ hω₁ _ _ heq ↦ unique_coding_of_mem_cubeCorners_dim_one G ε hπ (hsub ω₁ hω₁) rfl heq.symm
  exact ((finite_cubeCorners G).subset
    (postCritical_image_subset_cubeCorners_dim_one G ε hπ)).of_finite_image hinj

/-- Existential p.c.f. theorem for Case 2(i): every one-dimensional grid `G : CubeGrid 1` with
$2 \le n_0$ admits a coding map making `(cubeIFSMap G ε, cubeBox G, π)` a p.c.f. self-similar set
with boundary `cubeCorners G = {x_{0,0}, x_{0,n_0}}`. -/
theorem exists_isPcfIFS_cubeIFSMap_dim_one (G : CubeGrid 1) (h2 : 2 ≤ G.subdiv 0)
    (ε : ∀ u : Fin 1, Fin (G.subdiv u) → Bool) :
    ∃ π : (ℕ → CubeIndex G) → EuclideanSpace ℝ (Fin 1),
      Dynamics.IsPcfIFS (cubeMaxRatio G) (cubeIFSMap G ε) (cubeBox G) π ∧
        Dynamics.ifsBoundary (cubeIFSMap G ε) (cubeBox G) π = cubeCorners G := by
  have h2' : ∀ u : Fin 1, 2 ≤ G.subdiv u := fun u ↦ by rw [Subsingleton.elim u 0]; exact h2
  have hhyp := isHyperbolicIFSWith_cubeIFSMap G h2' ε
  rcases Dynamics.existsUnique_codingMap hhyp with ⟨π, hπ, _⟩
  rw [hhyp.attractor_eq, coe_attractor_cubeIFSMap G h2' ε] at hπ
  exact ⟨π, isPcfIFS_cubeIFSMap_dim_one G h2 ε hπ, ifsBoundary_cubeIFSMap_dim_one G h2 ε hπ⟩

end SignedCoordinateMaps

end Papers.arxiv_2410_03144
