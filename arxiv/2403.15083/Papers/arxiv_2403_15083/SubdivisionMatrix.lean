module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rocio Gonzalez-Diaz, Miguel A.
   Gutiérrez-Naranjo, Eduardo Paluzo-Hidalgo, "SIMAP: A simplicial-map layer for neural
   networks", arXiv:2403.15083 (v1), https://arxiv.org/abs/2403.15083v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.AffineSpace.SimplexFace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Enclosing Simplex, Barycentric Coordinates, and Barycentric Subdivision Matrices

This module formalizes Subsections 3.1 and 3.2 (`\label{subsec:poly}` and
`\label{subsec:subdivision}`) of Gonzalez-Diaz, Gutiérrez-Naranjo, and Paluzo-Hidalgo,
*SIMAP: A simplicial-map layer for neural networks* (`arXiv:2403.15083v1`), in Lean with standard
axioms:

1. **Unit hypercube and enclosing $n$-simplex**:
   - The $n$-dimensional unit hypercube $\mathcal{H} = [0, 1]^n \subset \mathbb{R}^n$
     (`unitHypercube`) and its $2^n$ binary corners (`hypercubeCorner`).
   - The $(n + 1) \times n$ vertex coordinate matrix $S$ (`enclosingSimplexMatrix`) whose rows
     $v^0 = 0$ and $v^{i+1} = n e_i$ ($0 \le i < n$) are affinely independent in $\mathbb{R}^n$
     for every $n \in \mathbb{N}$ (`linearIndependent_enclosingSimplexVertices`), defining the
     enclosing $n$-simplex $\sigma$ (`enclosingSimplex`).
   - Explicit convex combination representation of every corner of $\mathcal{H}$ in the vertices of
     $\sigma$ (`hypercubeCorner_eq_sum_enclosingSimplexVertices`) and the containment
     $\mathcal{H} \subseteq |\sigma|$ (`unitHypercube_subset_enclosingSimplex`) for all
     $n \in \mathbb{N}$.

2. **Augmented matrix $T$, coordinate matrix $M$, and barycentric coordinates**:
   - The $(n + 1) \times (n + 1)$ augmented matrix $T = (\mathbf{1} \mid S)$
     (`augmentedSimplexMatrix`) and its explicit inverse $M$ (`barycentricCoordMatrix`) for
     $n \ge 1$ (`augmentedSimplexMatrix_mul_barycentricCoordMatrix`,
     `barycentricCoordMatrix_mul_augmentedSimplexMatrix`).
   - The linear barycentric coordinate map $x \mapsto (1, x_1, \dots, x_n) M$
     (`enclosingBarycentricCoords`), its closed-form entries
     $b_0(x) = 1 - \frac{1}{n} \sum_{i=1}^n x_i$ and $b_{i+1}(x) = x_i / n$, simplex membership
     equivalence (`enclosingBarycentricCoords_nonneg_iff_mem_closedSimplex`), and uniqueness
     (`barycentricCoords_enclosingSimplex_eq`).

3. **Ordered barycentric subdivision simplices and transition matrices $Q, P$
   (`\label{lem:P}` and Lemma 3.5)**:
   - For any $n$-simplex $\sigma$ in a real vector space $V$ and any vertex permutation
     $\pi \in S_{n+1}$, the ordered barycenter vertices
     $w^k = \frac{1}{k+1} \sum_{j=0}^k v^{\pi(j)}$ (`orderedSubdivVertices`), their affine
     independence for all $n \in \mathbb{N}$ (`affineIndependent_orderedSubdivVertices`), and the
     maximal subdivision $n$-simplex $\sigma^{\pi}$ (`orderedSubdivSimplex`).
   - The lower-triangular averaging matrix $Q$ (`subdivMatrix`) and bidiagonal inverse matrix $P$
     (`subdivInvMatrix`), their mutual inverse identities $Q P = I$ and $P Q = I$ for all
     $n \in \mathbb{N}$ (`subdivMatrix_mul_subdivInvMatrix`, `subdivInvMatrix_mul_subdivMatrix`),
     and the barycentric coordinate transformation formulas $b^1(x) Q = (b_{\pi(0)}(x), \dots,
     b_{\pi(n)}(x))$ and $b^1(x) = (b_{\pi(0)}(x), \dots, b_{\pi(n)}(x)) P$
     (`subdivBarycentricCoords_eq_mulVec`).
   - The chamber membership characterization $x \in |\sigma^{\pi}| \iff b_{\pi(0)}(x) \ge \dots
     \ge b_{\pi(n)}(x)$ (`mem_orderedSubdivSimplex_iff_antitone`), the chamber union covering
     $\bigcup_{\pi \in S_{n+1}} |\sigma^{\pi}| = |\sigma|$
     (`iUnion_orderedSubdivSimplex_eq_closedSimplex`), and a concrete two-dimensional benchmark
     check matching the paper's worked example.

## Main declarations

- `Papers.arxiv_2403_15083.unitHypercube`: the $n$-dimensional unit hypercube $[0, 1]^n$ in
  $\mathbb{R}^n$.
- `Papers.arxiv_2403_15083.hypercubeCorner`: the corner of $[0, 1]^n$ supported on a subset
  $I \subseteq \mathrm{Fin}\,n$.
- `Papers.arxiv_2403_15083.enclosingSimplexMatrix`: the $(n + 1) \times n$ matrix $S$ whose
  rows are the vertices of the enclosing $n$-simplex.
- `Papers.arxiv_2403_15083.enclosingSimplexVertices`: the vertex family $v^0 = 0$,
  $v^{i+1} = n e_i$ in $\mathbb{R}^n$.
- `Papers.arxiv_2403_15083.enclosingSimplex`: the enclosing $n$-simplex $\sigma$ in
  $\mathbb{R}^n$.
- `Papers.arxiv_2403_15083.hypercubeCorner_eq_sum_enclosingSimplexVertices`: explicit convex
  combination expressing each hypercube corner in the vertices of `enclosingSimplex`.
- `Papers.arxiv_2403_15083.unitHypercube_subset_enclosingSimplex`: containment of the unit
  hypercube in the closed simplex of `enclosingSimplex`.
- `Papers.arxiv_2403_15083.augmentedSimplexMatrix`: the $(n + 1) \times (n + 1)$ matrix
  $T = (\mathbf{1} \mid S)$.
- `Papers.arxiv_2403_15083.barycentricCoordMatrix`: the $(n + 1) \times (n + 1)$ barycentric
  coordinate matrix $M$.
- `Papers.arxiv_2403_15083.augmentedSimplexMatrix_mul_barycentricCoordMatrix`: matrix inverse
  identity $T M = I$ for $n \ge 1$.
- `Papers.arxiv_2403_15083.enclosingBarycentricCoords`: barycentric coordinates of $x \in
  \mathbb{R}^n$ with respect to `enclosingSimplex` computed via $(1, x) M$.
- `Papers.arxiv_2403_15083.enclosingBarycentricCoords_nonneg_iff_mem_closedSimplex`:
  characterization of membership in `(enclosingSimplex n).closedSimplex` by non-negativity of
  `enclosingBarycentricCoords`.
- `Papers.arxiv_2403_15083.barycentricCoords_enclosingSimplex_eq`: uniqueness of barycentric
  coordinates on `enclosingSimplex` for $n \ge 1$.
- `Papers.arxiv_2403_15083.orderedSubdivVertices`: ordered barycenter vertex family of a
  maximal simplex in the barycentric subdivision.
- `Papers.arxiv_2403_15083.orderedSubdivSimplex`: maximal $n$-simplex $\sigma^{\pi}$ of the
  barycentric subdivision of $\sigma$ associated with a permutation $\pi$.
- `Papers.arxiv_2403_15083.subdivMatrix`: lower-triangular averaging matrix $Q$ of size
  $(n + 1) \times (n + 1)$.
- `Papers.arxiv_2403_15083.subdivInvMatrix`: bidiagonal transition matrix $P$ of size
  $(n + 1) \times (n + 1)$.
- `Papers.arxiv_2403_15083.subdivMatrix_mul_subdivInvMatrix`: matrix inverse identity $Q P = I$.
- `Papers.arxiv_2403_15083.subdivBarycentricCoords_eq_mulVec`: transition formulas relating
  barycentric coordinates before and after barycentric subdivision via $Q$ and $P$.
- `Papers.arxiv_2403_15083.mem_orderedSubdivSimplex_iff_antitone`: characterization of
  membership in `orderedSubdivSimplex` via non-increasing permuted barycentric coordinates.
- `Papers.arxiv_2403_15083.iUnion_orderedSubdivSimplex_eq_closedSimplex`: covering of the
  closed simplex by its $(n + 1)!$ barycentric subdivision chambers.

## Source correspondence

- `main.tex` (`arXiv:2403.15083v1`), Section `\label{subsec:tetra}`:
  - Subsection `\label{subsec:poly}` (lines 303–371):
    - Definition of $\mathcal{H}$ and corners: `unitHypercube`, `hypercubeCorner`.
    - Lemma `\label{lemma_tetra}` (lines 311–335): `enclosingSimplexMatrix`,
      `enclosingSimplexVertices`, `enclosingSimplex`,
      `hypercubeCorner_eq_sum_enclosingSimplexVertices`, `unitHypercube_subset_enclosingSimplex`.
    - Lemma `\label{lemma:barycentric_comp}` (lines 344–371): `augmentedSimplexMatrix`,
      `barycentricCoordMatrix`, `augmentedSimplexMatrix_mul_barycentricCoordMatrix`,
      `barycentricCoordMatrix_mul_augmentedSimplexMatrix`, `enclosingBarycentricCoords`,
      `enclosingBarycentricCoords_apply_zero`, `enclosingBarycentricCoords_apply_succ`,
      `sum_enclosingBarycentricCoords`, `sum_enclosingBarycentricCoords_smul`,
      `enclosingBarycentricCoords_nonneg_iff_mem_closedSimplex`,
      `vecMul_enclosingBarycentricCoords_augmentedSimplexMatrix`,
      `barycentricCoords_enclosingSimplex_eq`.
  - Subsection `\label{subsec:subdivision}` (lines 373–463):
    - Ordered subdivision simplex $\sigma^{i_0 \cdots i_n}$: `orderedSubdivVertices`,
      `affineIndependent_orderedSubdivVertices`, `orderedSubdivSimplex`.
    - Lemma `\label{lem:P}` (lines 396–448): `subdivMatrix`, `subdivInvMatrix`,
      `subdivMatrix_mul_subdivInvMatrix`, `subdivInvMatrix_mul_subdivMatrix`,
      `subdivBarycentricCoords_eq_mulVec`.
    - Lemma 3.5 (lines 453–463): `mem_orderedSubdivSimplex_iff_antitone`,
      `mem_orderedSubdivSimplex_enclosingSimplex_iff_antitone`,
      `iUnion_orderedSubdivSimplex_eq_closedSimplex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_15083

open scoped Finset

/-! ### 1. Unit Hypercube and Enclosing Simplex -/

section UnitHypercubeAndEnclosingSimplex

/-- The $n$-dimensional unit hypercube $\mathcal{H} = [0, 1]^n \subseteq \mathbb{R}^n$. -/
def unitHypercube (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, x i ∈ Set.Icc 0 1}

/-- Definitional unfolding of `unitHypercube`. -/
theorem unitHypercube_def (n : ℕ) :
    unitHypercube n = {x | ∀ i, x i ∈ Set.Icc 0 1} :=
  rfl

/-- Membership characterization for `unitHypercube`. -/
@[simp, grind =]
theorem mem_unitHypercube_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ unitHypercube n ↔ ∀ i, x i ∈ Set.Icc 0 1 :=
  Iff.rfl

/-- The unit hypercube `unitHypercube n` is convex in $\mathbb{R}^n$. -/
theorem convex_unitHypercube (n : ℕ) : Convex ℝ (unitHypercube n) := by
  intro x hx y hy a b ha hb hab i
  exact convex_Icc (0 : ℝ) 1 (hx i) (hy i) ha hb hab

/-- The origin belongs to `unitHypercube n` for every $n \in \mathbb{N}$. -/
theorem zero_mem_unitHypercube (n : ℕ) : (0 : EuclideanSpace ℝ (Fin n)) ∈ unitHypercube n := by
  intro i
  simp

/-- The corner of the $n$-dimensional unit hypercube whose $i$-th coordinate is $1$ for $i \in I$
and $0$ otherwise. -/
noncomputable def hypercubeCorner (n : ℕ) (I : Finset (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ if i ∈ I then (1 : ℝ) else 0)

/-- Definitional unfolding of `hypercubeCorner`. -/
theorem hypercubeCorner_def (n : ℕ) (I : Finset (Fin n)) :
    hypercubeCorner n I = WithLp.toLp 2 (fun i : Fin n ↦ if i ∈ I then (1 : ℝ) else 0) :=
  rfl

/-- Coordinate evaluation of `hypercubeCorner`. -/
@[simp, grind =]
theorem hypercubeCorner_apply (n : ℕ) (I : Finset (Fin n)) (i : Fin n) :
    hypercubeCorner n I i = if i ∈ I then 1 else 0 :=
  rfl

/-- The corner indexed by the empty set is the origin. -/
@[simp, grind =]
theorem hypercubeCorner_empty (n : ℕ) : hypercubeCorner n ∅ = 0 := by
  ext i
  simp

/-- Every corner `hypercubeCorner n I` belongs to `unitHypercube n`. -/
theorem hypercubeCorner_mem_unitHypercube (n : ℕ) (I : Finset (Fin n)) :
    hypercubeCorner n I ∈ unitHypercube n := by
  intro i
  simp only [hypercubeCorner_apply]
  split_ifs <;> norm_num

/-- The $(n + 1) \times n$ matrix $S$ whose first row is $0$ and whose $(r + 1)$-st row is
$n e_r$ for $r \in \mathrm{Fin}\,n$. -/
def enclosingSimplexMatrix (n : ℕ) : Matrix (Fin (n + 1)) (Fin n) ℝ :=
  Matrix.of (Fin.cases (fun _ ↦ 0) (fun r c ↦ if c = r then (n : ℝ) else 0))

/-- Definitional unfolding of `enclosingSimplexMatrix`. -/
theorem enclosingSimplexMatrix_def (n : ℕ) :
    enclosingSimplexMatrix n =
      Matrix.of (Fin.cases (fun _ ↦ 0) (fun r c ↦ if c = r then (n : ℝ) else 0)) :=
  rfl

/-- Row $0$ of `enclosingSimplexMatrix n` is identically zero. -/
@[simp, grind =]
theorem enclosingSimplexMatrix_zero_row (n : ℕ) (c : Fin n) :
    enclosingSimplexMatrix n 0 c = 0 :=
  rfl

/-- Row $r + 1$ of `enclosingSimplexMatrix n` has $n$ in column $r$ and $0$ elsewhere. -/
@[simp, grind =]
theorem enclosingSimplexMatrix_succ_row (n : ℕ) (r c : Fin n) :
    enclosingSimplexMatrix n r.succ c = if c = r then (n : ℝ) else 0 :=
  rfl

/-- Diagonal entry $(r + 1, r)$ of `enclosingSimplexMatrix n` equals $n$. -/
theorem enclosingSimplexMatrix_succ_self (n : ℕ) (r : Fin n) :
    enclosingSimplexMatrix n r.succ r = n := by
  simp

/-- Off-diagonal entry $(r + 1, c)$ ($c \ne r$) of `enclosingSimplexMatrix n` equals $0$. -/
theorem enclosingSimplexMatrix_succ_of_ne (n : ℕ) {r c : Fin n} (h : c ≠ r) :
    enclosingSimplexMatrix n r.succ c = 0 := by
  simp [h]

/-- The vertex family $v^0, \dots, v^n \in \mathbb{R}^n$ given by the rows of
`enclosingSimplexMatrix n`, with $v^0 = 0$ and $v^{r+1} = n e_r$. -/
noncomputable def enclosingSimplexVertices (n : ℕ) (r : Fin (n + 1)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun c : Fin n ↦ enclosingSimplexMatrix n r c)

/-- Definitional unfolding of `enclosingSimplexVertices`. -/
theorem enclosingSimplexVertices_def (n : ℕ) (r : Fin (n + 1)) :
    enclosingSimplexVertices n r = WithLp.toLp 2 (fun c : Fin n ↦ enclosingSimplexMatrix n r c) :=
  rfl

/-- Coordinate evaluation of `enclosingSimplexVertices`. -/
@[simp, grind =]
theorem enclosingSimplexVertices_apply (n : ℕ) (r : Fin (n + 1)) (c : Fin n) :
    enclosingSimplexVertices n r c = enclosingSimplexMatrix n r c :=
  rfl

/-- The $0$-th vertex of `enclosingSimplexVertices n` is $0$. -/
@[simp, grind =]
theorem enclosingSimplexVertices_zero (n : ℕ) :
    enclosingSimplexVertices n 0 = 0 := by
  ext c
  simp

/-- The $(r + 1)$-st vertex of `enclosingSimplexVertices n` is $n e_r$. -/
@[simp, grind =]
theorem enclosingSimplexVertices_succ (n : ℕ) (r : Fin n) :
    enclosingSimplexVertices n r.succ = (n : ℝ) • EuclideanSpace.single r (1 : ℝ) := by
  ext c
  simp

/-- For every $n \in \mathbb{N}$, the edge vectors $v^{r+1} - v^0 = n e_r$ ($r \in \mathrm{Fin}\,n$)
of `enclosingSimplexVertices n` are linearly independent over $\mathbb{R}$. -/
theorem linearIndependent_enclosingSimplexVertices (n : ℕ) :
    LinearIndependent ℝ
      (fun r : Fin n ↦ enclosingSimplexVertices n r.succ - enclosingSimplexVertices n 0) := by
  refine Fintype.linearIndependent_iff.mpr fun g hg r ↦ ?_
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp r.pos)
  have hgr : g r * (n : ℝ) = 0 := by
    simpa [Pi.single_apply] using congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp r) hg
  exact (mul_eq_zero.mp hgr).resolve_right hn

/-- The enclosing $n$-simplex $\sigma$ in $\mathbb{R}^n$ with vertices $v^0 = 0$ and
$v^{r+1} = n e_r$ ($r \in \mathrm{Fin}\,n$). -/
noncomputable def enclosingSimplex (n : ℕ) :
    Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n :=
  Affine.Simplex.ofLinearIndependentSubZero (enclosingSimplexVertices n)
    (linearIndependent_enclosingSimplexVertices n)

/-- Definitional unfolding of `enclosingSimplex`. -/
theorem enclosingSimplex_def (n : ℕ) :
    enclosingSimplex n =
      Affine.Simplex.ofLinearIndependentSubZero (enclosingSimplexVertices n)
        (linearIndependent_enclosingSimplexVertices n) :=
  rfl

/-- The vertex family of `enclosingSimplex n` is `enclosingSimplexVertices n`. -/
theorem enclosingSimplex_points (n : ℕ) :
    (enclosingSimplex n).points = enclosingSimplexVertices n :=
  rfl

/-- The $0$-th vertex of `enclosingSimplex n` is $0$. -/
@[simp, grind =]
theorem enclosingSimplex_points_zero (n : ℕ) :
    (enclosingSimplex n).points 0 = 0 :=
  enclosingSimplexVertices_zero n

/-- The $(r + 1)$-st vertex of `enclosingSimplex n` is $n e_r$. -/
@[simp, grind =]
theorem enclosingSimplex_points_succ (n : ℕ) (r : Fin n) :
    (enclosingSimplex n).points r.succ = (n : ℝ) • EuclideanSpace.single r (1 : ℝ) :=
  enclosingSimplexVertices_succ n r

/-- Each corner `hypercubeCorner n I` of the unit hypercube is the convex combination of the
vertices of `enclosingSimplex n` with weight $1 - |I| / n$ on $v^0$ and weight $1 / n$ on
$v^{i+1}$ for each $i \in I$. -/
theorem hypercubeCorner_eq_sum_enclosingSimplexVertices (n : ℕ) (I : Finset (Fin n)) :
    hypercubeCorner n I =
      (1 - (#I : ℝ) / n) • enclosingSimplexVertices n 0 +
        ∑ i ∈ I, ((1 : ℝ) / n) • enclosingSimplexVertices n i.succ := by
  ext c
  simp only [hypercubeCorner_apply, enclosingSimplexVertices_zero, smul_zero, zero_add,
    enclosingSimplexVertices_succ, one_div, WithLp.ofLp_sum, WithLp.ofLp_smul, PiLp.ofLp_single,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq]
  split_ifs with hc
  · have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp c.pos)
    exact (inv_mul_cancel₀ hn).symm
  · rfl

/-- For every $n \in \mathbb{N}$, the unit hypercube `unitHypercube n` is contained in the closed
simplex of `enclosingSimplex n`. -/
theorem unitHypercube_subset_enclosingSimplex (n : ℕ) :
    unitHypercube n ⊆ (enclosingSimplex n).closedSimplex := by
  intro x hx
  rcases n with _ | n
  · have hx0 : x = (enclosingSimplex 0).points 0 := by
      ext i
      exact Fin.elim0 i
    rw [hx0]
    exact (enclosingSimplex 0).point_mem_closedSimplex 0
  · let b : Fin (n + 2) → ℝ :=
      Fin.cases (1 - (∑ i : Fin (n + 1), x i) / (n + 1 : ℕ))
        (fun i ↦ x i / (n + 1 : ℕ))
    have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    have hn_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := hn_pos.ne'
    refine (enclosingSimplex (n + 1)).mem_closedSimplex_iff.mpr ⟨b, ?_, ?_, ?_⟩
    · intro j
      refine Fin.cases ?_ (fun i ↦ ?_) j
      · dsimp [b]
        rw [sub_nonneg, div_le_one hn_pos]
        calc
          ∑ i : Fin (n + 1), x i ≤ ∑ _ : Fin (n + 1), (1 : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ (hx i).2
          _ = (n + 1 : ℕ) := by simp
      · dsimp [b]
        exact div_nonneg (hx i).1 hn_pos.le
    · rw [Fin.sum_univ_succ]
      dsimp [b]
      simp only [← Finset.sum_div, sub_add_cancel]
    · rw [Fin.sum_univ_succ]
      dsimp [b]
      simp only [enclosingSimplex_points_zero, smul_zero, zero_add, enclosingSimplex_points_succ,
        smul_smul, div_mul_cancel₀ _ hn_ne]
      ext c
      simp [Pi.single_apply]

end UnitHypercubeAndEnclosingSimplex

/-! ### 2. Matrices $T$ and $M$ and Barycentric Coordinates -/

section AugmentedAndBarycentricMatrices

/-- The $(n + 1) \times (n + 1)$ augmented matrix $T = (\mathbf{1} \mid S)$ obtained by
prepending an all-ones column to `enclosingSimplexMatrix n`. -/
def augmentedSimplexMatrix (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun r ↦ Fin.cases 1 (fun c ↦ enclosingSimplexMatrix n r c)

/-- Definitional unfolding of `augmentedSimplexMatrix`. -/
theorem augmentedSimplexMatrix_def (n : ℕ) :
    augmentedSimplexMatrix n =
      Matrix.of fun r ↦ Fin.cases 1 (fun c ↦ enclosingSimplexMatrix n r c) :=
  rfl

/-- Column $0$ of `augmentedSimplexMatrix n` is identically $1$. -/
@[simp, grind =]
theorem augmentedSimplexMatrix_apply_zero (n : ℕ) (r : Fin (n + 1)) :
    augmentedSimplexMatrix n r 0 = 1 :=
  rfl

/-- Column $c + 1$ of `augmentedSimplexMatrix n` agrees with column $c$ of
`enclosingSimplexMatrix n`. -/
@[simp, grind =]
theorem augmentedSimplexMatrix_apply_succ (n : ℕ) (r : Fin (n + 1)) (c : Fin n) :
    augmentedSimplexMatrix n r c.succ = enclosingSimplexMatrix n r c :=
  rfl

/-- The $(n + 1) \times (n + 1)$ barycentric coordinate matrix $M$ with $M_{0,0} = 1$,
$M_{0,c+1} = 0$, $M_{r+1,0} = -1/n$, and $M_{r+1,c+1} = \delta_{r,c}/n$. -/
noncomputable def barycentricCoordMatrix (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of <| Fin.cases
    (Fin.cases 1 (fun _ ↦ 0))
    (fun r ↦ Fin.cases (-(1 : ℝ) / n) (fun c ↦ if c = r then (1 : ℝ) / n else 0))

/-- Definitional unfolding of `barycentricCoordMatrix`. -/
theorem barycentricCoordMatrix_def (n : ℕ) :
    barycentricCoordMatrix n =
      Matrix.of (Fin.cases
        (Fin.cases 1 (fun _ ↦ 0))
        (fun r ↦ Fin.cases (-(1 : ℝ) / n) (fun c ↦ if c = r then (1 : ℝ) / n else 0))) :=
  rfl

/-- Entry $(0, 0)$ of `barycentricCoordMatrix n` is $1$. -/
@[simp, grind =]
theorem barycentricCoordMatrix_zero_zero (n : ℕ) :
    barycentricCoordMatrix n 0 0 = 1 :=
  rfl

/-- Entry $(0, c + 1)$ of `barycentricCoordMatrix n` is $0$. -/
@[simp, grind =]
theorem barycentricCoordMatrix_zero_succ (n : ℕ) (c : Fin n) :
    barycentricCoordMatrix n 0 c.succ = 0 :=
  rfl

/-- Entry $(r + 1, 0)$ of `barycentricCoordMatrix n` is $-1 / n$. -/
@[simp, grind =]
theorem barycentricCoordMatrix_succ_zero (n : ℕ) (r : Fin n) :
    barycentricCoordMatrix n r.succ 0 = -(1 : ℝ) / n :=
  rfl

/-- Entry $(r + 1, c + 1)$ of `barycentricCoordMatrix n` is $1 / n$ when $c = r$ and $0$
otherwise. -/
@[simp, grind =]
theorem barycentricCoordMatrix_succ_succ (n : ℕ) (r c : Fin n) :
    barycentricCoordMatrix n r.succ c.succ = if c = r then (1 : ℝ) / n else 0 :=
  rfl

/-- For every $n \ge 1$, `augmentedSimplexMatrix n * barycentricCoordMatrix n = 1`. -/
theorem augmentedSimplexMatrix_mul_barycentricCoordMatrix (n : ℕ) (hn : 1 ≤ n) :
    augmentedSimplexMatrix n * barycentricCoordMatrix n = 1 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun r ↦ ?_) i <;> refine Fin.cases ?_ (fun c ↦ ?_) j
  · simp
  · simp [(Fin.succ_ne_zero c).symm]
  · simp only [augmentedSimplexMatrix_apply_zero, barycentricCoordMatrix_zero_zero, mul_one,
      augmentedSimplexMatrix_apply_succ, enclosingSimplexMatrix_succ_row,
      barycentricCoordMatrix_succ_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Matrix.one_apply, Fin.succ_ne_zero]
    field_simp [hn0]
    ring
  · simp only [augmentedSimplexMatrix_apply_zero, barycentricCoordMatrix_zero_succ, mul_zero,
      zero_add, augmentedSimplexMatrix_apply_succ, enclosingSimplexMatrix_succ_row,
      barycentricCoordMatrix_succ_succ, Matrix.one_apply, Fin.succ_inj]
    rw [Finset.sum_eq_single r]
    · rcases eq_or_ne c r with rfl | hcr
      · simp [hn0]
      · simp [hcr, hcr.symm]
    · intro k _ hkr
      simp [hkr]
    · intro hnot
      exact (hnot (Finset.mem_univ r)).elim

/-- For every $n \ge 1$, `barycentricCoordMatrix n * augmentedSimplexMatrix n = 1`. -/
theorem barycentricCoordMatrix_mul_augmentedSimplexMatrix (n : ℕ) (hn : 1 ≤ n) :
    barycentricCoordMatrix n * augmentedSimplexMatrix n = 1 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun r ↦ ?_) i <;> refine Fin.cases ?_ (fun c ↦ ?_) j
  · simp
  · simp [(Fin.succ_ne_zero c).symm]
  · simp only [barycentricCoordMatrix_succ_zero, augmentedSimplexMatrix_apply_zero, mul_one,
      barycentricCoordMatrix_succ_succ, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Matrix.one_apply, Fin.succ_ne_zero]
    ring
  · simp only [barycentricCoordMatrix_succ_zero, augmentedSimplexMatrix_apply_succ,
      enclosingSimplexMatrix_zero_row, mul_zero, zero_add, barycentricCoordMatrix_succ_succ,
      enclosingSimplexMatrix_succ_row, Matrix.one_apply, Fin.succ_inj]
    rw [Finset.sum_eq_single r]
    · rcases eq_or_ne c r with rfl | hcr
      · simp [hn0]
      · simp [hcr, hcr.symm]
    · intro k _ hkr
      simp [hkr]
    · intro hnot
      exact (hnot (Finset.mem_univ r)).elim

/-- Barycentric coordinates of $x \in \mathbb{R}^n$ with respect to `enclosingSimplex n`, computed
by multiplying $(1, x_0, \dots, x_{n-1})$ on the right by `barycentricCoordMatrix n`. -/
noncomputable def enclosingBarycentricCoords (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    Fin (n + 1) → ℝ :=
  Matrix.vecMul (Fin.cons 1 (fun i ↦ x i)) (barycentricCoordMatrix n)

/-- Definitional unfolding of `enclosingBarycentricCoords`. -/
theorem enclosingBarycentricCoords_def (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    enclosingBarycentricCoords n x =
      Matrix.vecMul (Fin.cons 1 (fun i ↦ x i)) (barycentricCoordMatrix n) :=
  rfl

/-- The $0$-th coordinate of `enclosingBarycentricCoords n x` equals
$1 - \frac{1}{n} \sum_{i=0}^{n-1} x_i$. -/
@[simp, grind =]
theorem enclosingBarycentricCoords_apply_zero (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    enclosingBarycentricCoords n x 0 = 1 - (∑ i : Fin n, x i) / n := by
  rw [enclosingBarycentricCoords_def, Matrix.vecMul_apply_eq_sum, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, barycentricCoordMatrix_zero_zero, mul_one, Fin.cons_succ,
    barycentricCoordMatrix_succ_zero]
  rw [Finset.sum_div, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  refine congrArg (1 + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  ring

/-- The $(r + 1)$-st coordinate of `enclosingBarycentricCoords n x` equals $x_r / n$. -/
@[simp, grind =]
theorem enclosingBarycentricCoords_apply_succ (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (r : Fin n) :
    enclosingBarycentricCoords n x r.succ = x r / n := by
  rw [enclosingBarycentricCoords_def, Matrix.vecMul_apply_eq_sum, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, barycentricCoordMatrix_zero_succ, mul_zero, zero_add, Fin.cons_succ,
    barycentricCoordMatrix_succ_succ, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]
  ring

/-- The entries of `enclosingBarycentricCoords n x` sum to $1$ for every $x \in \mathbb{R}^n$. -/
theorem sum_enclosingBarycentricCoords (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ∑ j : Fin (n + 1), enclosingBarycentricCoords n x j = 1 := by
  rw [Fin.sum_univ_succ]
  simp [← Finset.sum_div]

/-- The weighted sum of the vertices of `enclosingSimplex n` with weights
`enclosingBarycentricCoords n x` recovers $x$ for every $x \in \mathbb{R}^n$. -/
theorem sum_enclosingBarycentricCoords_smul (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ∑ j : Fin (n + 1), enclosingBarycentricCoords n x j • (enclosingSimplex n).points j = x := by
  rcases n with _ | n
  · ext i
    exact Fin.elim0 i
  · have hn0 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    rw [Fin.sum_univ_succ]
    simp only [enclosingBarycentricCoords_apply_zero, enclosingSimplex_points_zero, smul_zero,
      zero_add, enclosingBarycentricCoords_apply_succ, enclosingSimplex_points_succ, smul_smul,
      div_mul_cancel₀ _ hn0]
    ext c
    simp [Pi.single_apply]

/-- A point $x \in \mathbb{R}^n$ belongs to `(enclosingSimplex n).closedSimplex` if and only if
all entries of `enclosingBarycentricCoords n x` are non-negative. -/
theorem enclosingBarycentricCoords_nonneg_iff_mem_closedSimplex
    (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ (enclosingSimplex n).closedSimplex ↔ ∀ j, 0 ≤ enclosingBarycentricCoords n x j := by
  constructor
  · intro hx
    obtain ⟨b, hb0, hb1, hbx⟩ := (enclosingSimplex n).mem_closedSimplex_iff.mp hx
    have hbeq : b = enclosingBarycentricCoords n x :=
      (enclosingSimplex n).barycentric_coords_injective hb1
        (sum_enclosingBarycentricCoords n x)
        (hbx.trans (sum_enclosingBarycentricCoords_smul n x).symm)
    simpa [hbeq] using hb0
  · intro hnonneg
    exact (enclosingSimplex n).mem_closedSimplex_iff.mpr
      ⟨enclosingBarycentricCoords n x, hnonneg, sum_enclosingBarycentricCoords n x,
        sum_enclosingBarycentricCoords_smul n x⟩

/-- Multiplying any affine weight tuple $b$ for $x$ with respect to `enclosingSimplex n` on the
right by `augmentedSimplexMatrix n` yields $(1, x_0, \dots, x_{n-1})$. -/
theorem vecMul_augmentedSimplexMatrix_of_barycentric {n : ℕ} {b : Fin (n + 1) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hb1 : ∑ j, b j = 1)
    (hbx : ∑ j, b j • (enclosingSimplex n).points j = x) :
    Matrix.vecMul b (augmentedSimplexMatrix n) = Fin.cons 1 (fun i ↦ x i) := by
  ext j
  refine Fin.cases ?_ (fun c ↦ ?_) j
  · rw [Matrix.vecMul_apply_eq_sum]
    simpa [augmentedSimplexMatrix_apply_zero] using hb1
  · rw [Matrix.vecMul_apply_eq_sum, Fin.cons_succ, ← hbx, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp [Pi.single_apply]

/-- Multiplying `enclosingBarycentricCoords n x` on the right by `augmentedSimplexMatrix n` yields
$(1, x_0, \dots, x_{n-1})$. -/
theorem vecMul_enclosingBarycentricCoords_augmentedSimplexMatrix
    (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    Matrix.vecMul (enclosingBarycentricCoords n x) (augmentedSimplexMatrix n) =
      Fin.cons 1 (fun i ↦ x i) :=
  vecMul_augmentedSimplexMatrix_of_barycentric
    (sum_enclosingBarycentricCoords n x)
    (sum_enclosingBarycentricCoords_smul n x)

/-- For $n \ge 1$, any weight tuple $b$ summing to $1$ and representing $x$ in the vertices of
`enclosingSimplex n` coincides with `enclosingBarycentricCoords n x`. -/
theorem barycentricCoords_enclosingSimplex_eq {n : ℕ} (hn : 1 ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} {b : Fin (n + 1) → ℝ}
    (hb1 : ∑ j, b j = 1) (hbx : ∑ j, b j • (enclosingSimplex n).points j = x) :
    b = enclosingBarycentricCoords n x := by
  calc
    b = Matrix.vecMul b 1 := (Matrix.vecMul_one b).symm
    _ = Matrix.vecMul b (augmentedSimplexMatrix n * barycentricCoordMatrix n) := by
      rw [augmentedSimplexMatrix_mul_barycentricCoordMatrix n hn]
    _ = Matrix.vecMul (Matrix.vecMul b (augmentedSimplexMatrix n)) (barycentricCoordMatrix n) :=
      (Matrix.vecMul_vecMul b (augmentedSimplexMatrix n) (barycentricCoordMatrix n)).symm
    _ = enclosingBarycentricCoords n x := by
      rw [vecMul_augmentedSimplexMatrix_of_barycentric hb1 hbx, enclosingBarycentricCoords_def]

end AugmentedAndBarycentricMatrices

/-! ### 3. Ordered Barycentric Subdivision and Transition Matrices $Q$ and $P$ -/

section BarycentricSubdivision

/-- The lower-triangular averaging matrix $Q$ of size $(n + 1) \times (n + 1)$ with
$Q_{k, j} = (k + 1)^{-1}$ for $j \le k$ and $0$ otherwise. -/
noncomputable def subdivMatrix (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun k j ↦ if j ≤ k then (k.val + 1 : ℝ)⁻¹ else 0

/-- Definitional unfolding of `subdivMatrix`. -/
theorem subdivMatrix_def (n : ℕ) :
    subdivMatrix n = Matrix.of fun k j ↦ if j ≤ k then (k.val + 1 : ℝ)⁻¹ else 0 :=
  rfl

/-- Entry evaluation of `subdivMatrix`. -/
@[simp, grind =]
theorem subdivMatrix_apply (n : ℕ) (k j : Fin (n + 1)) :
    subdivMatrix n k j = if j ≤ k then (k.val + 1 : ℝ)⁻¹ else 0 :=
  rfl

/-- Each row of `subdivMatrix n` sums to $1$. -/
theorem sum_subdivMatrix_row (n : ℕ) (k : Fin (n + 1)) :
    ∑ j : Fin (n + 1), subdivMatrix n k j = 1 := by
  have hk : (k.val + 1 : ℝ) ≠ 0 := by positivity
  simp only [subdivMatrix_apply, ← Finset.sum_filter]
  have hfilter : Finset.univ.filter (fun j : Fin (n + 1) ↦ j ≤ k) = Finset.Iic k := by
    ext j
    simp
  rw [hfilter, Finset.sum_const, Fin.card_Iic, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  exact mul_inv_cancel₀ hk

/-- The bidiagonal transition matrix $P$ of size $(n + 1) \times (n + 1)$ with
$P_{r, r} = r + 1$, $P_{r, r - 1} = -r$ (for $r \ge 1$), and $0$ elsewhere. -/
def subdivInvMatrix (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun r c ↦
    if c.val = r.val then (r.val : ℝ) + 1
    else if c.val + 1 = r.val then -(r.val : ℝ)
    else 0

/-- Definitional unfolding of `subdivInvMatrix`. -/
theorem subdivInvMatrix_def (n : ℕ) :
    subdivInvMatrix n =
      Matrix.of fun r c ↦
        if c.val = r.val then (r.val : ℝ) + 1
        else if c.val + 1 = r.val then -(r.val : ℝ)
        else 0 :=
  rfl

/-- Entry evaluation of `subdivInvMatrix`. -/
@[simp, grind =]
theorem subdivInvMatrix_apply (n : ℕ) (r c : Fin (n + 1)) :
    subdivInvMatrix n r c =
      if c.val = r.val then (r.val : ℝ) + 1
      else if c.val + 1 = r.val then -(r.val : ℝ)
      else 0 :=
  rfl

/-- Entry $(0, 0)$ of `subdivInvMatrix n` is $1$. -/
theorem subdivInvMatrix_zero_zero (n : ℕ) :
    subdivInvMatrix n 0 0 = 1 := by
  simp

/-- Entry $(0, c + 1)$ of `subdivInvMatrix n` is $0$. -/
theorem subdivInvMatrix_zero_succ (n : ℕ) (c : Fin n) :
    subdivInvMatrix n 0 c.succ = 0 := by
  simp

/-- Subdiagonal entry $(m + 1, m)$ of `subdivInvMatrix n` is $-(m + 1)$. -/
theorem subdivInvMatrix_succ_castSucc (n : ℕ) (m : Fin n) :
    subdivInvMatrix n m.succ m.castSucc = -((m.val : ℝ) + 1) := by
  simp only [subdivInvMatrix_apply, Fin.val_castSucc, Fin.val_succ, ↓reduceIte, Nat.cast_add,
    Nat.cast_one]
  split_ifs with h
  · omega
  · rfl

/-- Diagonal entry $(m + 1, m + 1)$ of `subdivInvMatrix n` is $m + 2$. -/
theorem subdivInvMatrix_succ_succ (n : ℕ) (m : Fin n) :
    subdivInvMatrix n m.succ m.succ = (m.val : ℝ) + 2 := by
  simp only [subdivInvMatrix_apply, Fin.val_succ, ↓reduceIte, Nat.cast_add, Nat.cast_one]
  ring

/-- Each row of `subdivInvMatrix n` sums to $1$. -/
theorem sum_subdivInvMatrix_row (n : ℕ) (r : Fin (n + 1)) :
    ∑ c : Fin (n + 1), subdivInvMatrix n r c = 1 := by
  refine Fin.cases ?_ (fun m ↦ ?_) r
  · rw [Finset.sum_eq_single 0]
    · simp
    · intro c _ hc0
      obtain ⟨c', rfl⟩ := Fin.exists_succ_eq.mpr hc0
      simp
    · intro hnot
      exact (hnot (Finset.mem_univ 0)).elim
  · rw [Finset.sum_eq_add m.castSucc m.succ m.castSucc_lt_succ.ne]
    · simp only [subdivInvMatrix_succ_castSucc, subdivInvMatrix_succ_succ]
      ring
    · intro c _ ⟨h1, h2⟩
      have hval1 : c.val ≠ m.val := fun h ↦ h1 (Fin.ext h)
      have hval2 : c.val ≠ m.val + 1 := fun h ↦ h2 (Fin.ext h)
      simp only [subdivInvMatrix_apply, Fin.val_succ, hval2, ↓reduceIte, Nat.add_right_cancel_iff,
        hval1]
    · simp
    · simp

/-- For every $n \in \mathbb{N}$, `subdivMatrix n * subdivInvMatrix n = 1`. -/
theorem subdivMatrix_mul_subdivInvMatrix (n : ℕ) :
    subdivMatrix n * subdivInvMatrix n = 1 := by
  ext r c
  rw [Matrix.mul_apply]
  by_cases hlast : c = Fin.last n
  · subst hlast
    rw [Finset.sum_eq_single (Fin.last n)]
    · simp only [subdivMatrix_apply, subdivInvMatrix_apply, Fin.val_last, ↓reduceIte,
        Matrix.one_apply]
      by_cases hreq : r = Fin.last n
      · subst hreq
        have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
        simp only [le_refl, ↓reduceIte]
        exact inv_mul_cancel₀ hn
      · have hnotle : ¬ Fin.last n ≤ r := fun h ↦ hreq (le_antisymm (Fin.le_last r) h)
        simp [hnotle, hreq]
    · intro k _ hk
      have hval : k.val < n := lt_of_le_of_ne (Fin.is_le k) (Fin.val_ne_of_ne hk)
      have h1 : n ≠ k.val := by omega
      have h2 : n + 1 ≠ k.val := by omega
      simp [subdivInvMatrix_apply, h1, h2]
    · intro hnot
      exact (hnot (Finset.mem_univ (Fin.last n))).elim
  · have hclt : c.val < n := lt_of_le_of_ne (Fin.is_le c) (Fin.val_ne_of_ne hlast)
    let m : Fin n := ⟨c.val, hclt⟩
    have hc_eq : c = m.castSucc := Fin.ext rfl
    rw [hc_eq, Finset.sum_eq_add m.castSucc m.succ m.castSucc_lt_succ.ne]
    · rw [subdivInvMatrix_succ_castSucc]
      have hdiag : subdivInvMatrix n m.castSucc m.castSucc = (m.val : ℝ) + 1 := by simp
      rw [hdiag]
      have hm_ne : ((m.val : ℝ) + 1) ≠ 0 := by positivity
      simp only [subdivMatrix_apply, Matrix.one_apply]
      rcases lt_trichotomy r.val m.val with hlt | heq | hgt
      · have h1 : ¬ m.castSucc ≤ r := by simp [Fin.le_def, not_le.mpr hlt]
        have h2 : ¬ m.succ ≤ r := by simp [Fin.le_def]; omega
        have h3 : r ≠ m.castSucc := fun h ↦ hlt.ne (congrArg Fin.val h)
        simp [h1, h2, h3]
      · have hr_eq : r = m.castSucc := Fin.ext heq
        subst hr_eq
        have h2 : ¬ m.succ ≤ m.castSucc := by simp [Fin.le_def]
        simp only [le_refl, ↓reduceIte, h2, zero_mul, add_zero, Fin.val_castSucc]
        exact inv_mul_cancel₀ hm_ne
      · have h1 : m.castSucc ≤ r := by simp [Fin.le_def, hgt.le]
        have h2 : m.succ ≤ r := by simp [Fin.le_def]; omega
        have h3 : r ≠ m.castSucc := fun h ↦ hgt.ne' (congrArg Fin.val h)
        simp only [h1, ↓reduceIte, h2, h3]
        ring
    · intro k _ ⟨hk1, hk2⟩
      have hval1 : m.val ≠ k.val := fun h ↦ hk1 (Fin.ext h.symm)
      have hval2 : m.val + 1 ≠ k.val := fun h ↦ hk2 (Fin.ext h.symm)
      simp [subdivInvMatrix_apply, hval1, hval2]
    · simp
    · simp

/-- For every $n \in \mathbb{N}$, `subdivInvMatrix n * subdivMatrix n = 1`. -/
theorem subdivInvMatrix_mul_subdivMatrix (n : ℕ) :
    subdivInvMatrix n * subdivMatrix n = 1 := by
  ext r c
  rw [Matrix.mul_apply]
  refine Fin.cases ?_ (fun m ↦ ?_) r
  · rw [Finset.sum_eq_single 0]
    · refine Fin.cases ?_ (fun c' ↦ ?_) c
      · simp
      · have hnotle : ¬ c'.succ ≤ (0 : Fin (n + 1)) := by simp
        simp [hnotle, (Fin.succ_ne_zero c').symm]
    · intro k _ hk0
      obtain ⟨k', rfl⟩ := Fin.exists_succ_eq.mpr hk0
      simp
    · intro hnot
      exact (hnot (Finset.mem_univ 0)).elim
  · rw [Finset.sum_eq_add m.castSucc m.succ m.castSucc_lt_succ.ne]
    · rw [subdivInvMatrix_succ_castSucc, subdivInvMatrix_succ_succ]
      simp only [subdivMatrix_apply, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one,
        Matrix.one_apply]
      have hm1 : ((m.val : ℝ) + 1) ≠ 0 := by positivity
      have hm2 : ((m.val : ℝ) + 1 + 1) ≠ 0 := by positivity
      rcases lt_trichotomy c.val (m.val + 1) with hlt | heq | hgt
      · have h1 : c ≤ m.castSucc := by simp [Fin.le_def]; omega
        have h2 : c ≤ m.succ := by simp [Fin.le_def]; omega
        have h3 : m.succ ≠ c := fun h ↦ hlt.ne' (congrArg Fin.val h)
        simp only [h1, ↓reduceIte, h2, h3]
        rw [neg_mul, mul_inv_cancel₀ hm1]
        have hinv : ((m.val : ℝ) + 2) * ((m.val : ℝ) + 1 + 1)⁻¹ = 1 := by
          have : (m.val : ℝ) + 2 = (m.val : ℝ) + 1 + 1 := by ring
          rw [this, mul_inv_cancel₀ hm2]
        linarith
      · have hc_eq : c = m.succ := Fin.ext heq
        subst hc_eq
        have h1 : ¬ m.succ ≤ m.castSucc := by simp [Fin.le_def]
        simp only [h1, ↓reduceIte, mul_zero, le_refl, zero_add]
        have : (m.val : ℝ) + 2 = (m.val : ℝ) + 1 + 1 := by ring
        rw [this, mul_inv_cancel₀ hm2]
      · have h1 : ¬ c ≤ m.castSucc := by simp [Fin.le_def]; omega
        have h2 : ¬ c ≤ m.succ := by simp [Fin.le_def]; omega
        have h3 : m.succ ≠ c := fun h ↦ hgt.ne (congrArg Fin.val h)
        simp [h1, h2, h3]
    · intro k _ ⟨hk1, hk2⟩
      have hval1 : k.val ≠ m.val := fun h ↦ hk1 (Fin.ext h)
      have hval2 : k.val ≠ m.val + 1 := fun h ↦ hk2 (Fin.ext h)
      simp only [subdivInvMatrix_apply, Fin.val_succ, hval2, ↓reduceIte, Nat.add_right_cancel_iff,
        hval1, zero_mul]
    · simp
    · simp

section OrderedSubdivisionSimplex

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}

/-- Given an $n$-simplex $\sigma$ in a real vector space $V$ and a permutation
$\pi \in S_{n+1}$, the ordered barycenter vertex family $w^0, \dots, w^n$ defined by
$w^k = \frac{1}{k+1} \sum_{j=0}^k \sigma.\mathrm{points}(\pi(j))$. -/
noncomputable def orderedSubdivVertices (σ : Affine.Simplex ℝ V n)
    (π : Equiv.Perm (Fin (n + 1))) (k : Fin (n + 1)) : V :=
  (k.val + 1 : ℝ)⁻¹ • ∑ j ∈ Finset.Iic k, σ.points (π j)

/-- Definitional unfolding of `orderedSubdivVertices`. -/
theorem orderedSubdivVertices_def (σ : Affine.Simplex ℝ V n)
    (π : Equiv.Perm (Fin (n + 1))) (k : Fin (n + 1)) :
    orderedSubdivVertices σ π k = (k.val + 1 : ℝ)⁻¹ • ∑ j ∈ Finset.Iic k, σ.points (π j) :=
  rfl

/-- Evaluation of `orderedSubdivVertices` at $k \in \mathrm{Fin}(n + 1)$. -/
@[simp, grind =]
theorem orderedSubdivVertices_apply (σ : Affine.Simplex ℝ V n)
    (π : Equiv.Perm (Fin (n + 1))) (k : Fin (n + 1)) :
    orderedSubdivVertices σ π k = (k.val + 1 : ℝ)⁻¹ • ∑ j ∈ Finset.Iic k, σ.points (π j) :=
  rfl

/-- The $0$-th vertex of `orderedSubdivVertices σ π` is $\sigma.\mathrm{points}(\pi(0))$. -/
theorem orderedSubdivVertices_zero (σ : Affine.Simplex ℝ V n)
    (π : Equiv.Perm (Fin (n + 1))) :
    orderedSubdivVertices σ π 0 = σ.points (π 0) := by
  have hiic : Finset.Iic (0 : Fin (n + 1)) = {0} := by
    ext j
    simp
  simp [hiic]

/-- The last vertex of `orderedSubdivVertices σ π` is the barycenter `σ.centroid` of $\sigma$. -/
theorem orderedSubdivVertices_last (σ : Affine.Simplex ℝ V n)
    (π : Equiv.Perm (Fin (n + 1))) :
    orderedSubdivVertices σ π (Fin.last n) = σ.centroid := by
  have hiic : Finset.Iic (Fin.last n) = Finset.univ := by
    ext j
    simp [Fin.le_last]
  rw [orderedSubdivVertices_def, hiic, Fin.val_last, Equiv.sum_comp π, σ.centroid_eq_smul_sum]

/-- Expressing each vertex of `orderedSubdivVertices σ π` as a linear combination of the permuted
vertices of $\sigma$ via `subdivMatrix n`. -/
private theorem orderedSubdivVertices_eq_sum_subdivMatrix (σ : Affine.Simplex ℝ V n)
    (π : Equiv.Perm (Fin (n + 1))) (k : Fin (n + 1)) :
    orderedSubdivVertices σ π k = ∑ j : Fin (n + 1), subdivMatrix n k j • σ.points (π j) := by
  rw [orderedSubdivVertices_def, Finset.smul_sum]
  simp only [subdivMatrix_apply, ite_smul, zero_smul, ← Finset.sum_filter]
  have hfilter : Finset.univ.filter (fun j : Fin (n + 1) ↦ j ≤ k) = Finset.Iic k := by
    ext j
    simp
  rw [hfilter]

/-- Rewriting a weighted sum of `orderedSubdivVertices σ π` as a weighted sum of the permuted
vertices of $\sigma$ using `Matrix.vecMul · (subdivMatrix n)`. -/
private theorem sum_smul_orderedSubdivVertices (σ : Affine.Simplex ℝ V n)
    (π : Equiv.Perm (Fin (n + 1))) (w : Fin (n + 1) → ℝ) :
    ∑ k : Fin (n + 1), w k • orderedSubdivVertices σ π k =
      ∑ j : Fin (n + 1), Matrix.vecMul w (subdivMatrix n) j • σ.points (π j) := by
  simp_rw [orderedSubdivVertices_eq_sum_subdivMatrix, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.vecMul_apply_eq_sum, Finset.sum_smul]

/-- Every vertex of `orderedSubdivVertices σ π` belongs to `σ.closedSimplex`. -/
theorem orderedSubdivVertices_mem_closedSimplex (σ : Affine.Simplex ℝ V n)
    (π : Equiv.Perm (Fin (n + 1))) (k : Fin (n + 1)) :
    orderedSubdivVertices σ π k ∈ σ.closedSimplex := by
  have hcard : #((Finset.Iic k).map π.toEmbedding) = k.val + 1 := by
    rw [Finset.card_map, Fin.card_Iic]
  have hne : ((Finset.Iic k).map π.toEmbedding).Nonempty :=
    Finset.card_pos.mp (by omega)
  have hcent : σ.faceCentroid ((Finset.Iic k).map π.toEmbedding) = orderedSubdivVertices σ π k := by
    rw [σ.faceCentroid_eq_smul_sum, hcard, Nat.cast_add, Nat.cast_one, Finset.sum_map]
    rfl
  rw [← hcent]
  exact σ.faceCentroid_mem_closedSimplex hne

/-- For every $n \in \mathbb{N}$, every $n$-simplex $\sigma$, and every permutation
$\pi \in S_{n+1}$, the ordered barycenter vertices `orderedSubdivVertices σ π` are affinely
independent over $\mathbb{R}$. -/
theorem affineIndependent_orderedSubdivVertices (σ : Affine.Simplex ℝ V n)
    (π : Equiv.Perm (Fin (n + 1))) :
    AffineIndependent ℝ (orderedSubdivVertices σ π) := by
  rw [affineIndependent_iff_eq_of_fintype_affineCombination_eq]
  intro α β hα hβ hcomb
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hα,
    Finset.affineCombination_eq_linear_combination _ _ _ hβ,
    sum_smul_orderedSubdivVertices, sum_smul_orderedSubdivVertices] at hcomb
  have hαQ_sum : ∑ j : Fin (n + 1), Matrix.vecMul α (subdivMatrix n) j = 1 := by
    simp_rw [Matrix.vecMul_apply_eq_sum]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sum_subdivMatrix_row, mul_one]
    exact hα
  have hβQ_sum : ∑ j : Fin (n + 1), Matrix.vecMul β (subdivMatrix n) j = 1 := by
    simp_rw [Matrix.vecMul_apply_eq_sum]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sum_subdivMatrix_row, mul_one]
    exact hβ
  have hindπ : AffineIndependent ℝ (σ.points ∘ π) :=
    σ.independent.comp_embedding π.toEmbedding
  have hcomb' :
      Finset.univ.affineCombination ℝ (σ.points ∘ π) (Matrix.vecMul α (subdivMatrix n)) =
        Finset.univ.affineCombination ℝ (σ.points ∘ π) (Matrix.vecMul β (subdivMatrix n)) := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hαQ_sum,
      Finset.affineCombination_eq_linear_combination _ _ _ hβQ_sum]
    exact hcomb
  have hvec : Matrix.vecMul α (subdivMatrix n) = Matrix.vecMul β (subdivMatrix n) :=
    (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ (σ.points ∘ π)).mp hindπ
      _ _ hαQ_sum hβQ_sum hcomb'
  calc
    α = Matrix.vecMul α 1 := (Matrix.vecMul_one α).symm
    _ = Matrix.vecMul α (subdivMatrix n * subdivInvMatrix n) := by
      rw [subdivMatrix_mul_subdivInvMatrix n]
    _ = Matrix.vecMul (Matrix.vecMul α (subdivMatrix n)) (subdivInvMatrix n) :=
      (Matrix.vecMul_vecMul α (subdivMatrix n) (subdivInvMatrix n)).symm
    _ = Matrix.vecMul (Matrix.vecMul β (subdivMatrix n)) (subdivInvMatrix n) := by
      rw [hvec]
    _ = Matrix.vecMul β (subdivMatrix n * subdivInvMatrix n) :=
      Matrix.vecMul_vecMul β (subdivMatrix n) (subdivInvMatrix n)
    _ = β := by
      rw [subdivMatrix_mul_subdivInvMatrix n, Matrix.vecMul_one]

/-- The maximal $n$-simplex $\sigma^{\pi}$ of the barycentric subdivision of $\sigma$ associated
with a vertex permutation $\pi \in S_{n+1}$. -/
noncomputable def orderedSubdivSimplex (σ : Affine.Simplex ℝ V n)
    (π : Equiv.Perm (Fin (n + 1))) : Affine.Simplex ℝ V n where
  points := orderedSubdivVertices σ π
  independent := affineIndependent_orderedSubdivVertices σ π

/-- Definitional unfolding of `orderedSubdivSimplex`. -/
theorem orderedSubdivSimplex_def (σ : Affine.Simplex ℝ V n)
    (π : Equiv.Perm (Fin (n + 1))) :
    orderedSubdivSimplex σ π =
      ⟨orderedSubdivVertices σ π, affineIndependent_orderedSubdivVertices σ π⟩ :=
  rfl

/-- The vertex family of `orderedSubdivSimplex σ π` is `orderedSubdivVertices σ π`. -/
theorem orderedSubdivSimplex_points (σ : Affine.Simplex ℝ V n)
    (π : Equiv.Perm (Fin (n + 1))) :
    (orderedSubdivSimplex σ π).points = orderedSubdivVertices σ π :=
  rfl

/-- Vertex evaluation of `orderedSubdivSimplex σ π`. -/
@[simp, grind =]
theorem orderedSubdivSimplex_points_apply (σ : Affine.Simplex ℝ V n)
    (π : Equiv.Perm (Fin (n + 1))) (k : Fin (n + 1)) :
    (orderedSubdivSimplex σ π).points k =
      (k.val + 1 : ℝ)⁻¹ • ∑ j ∈ Finset.Iic k, σ.points (π j) :=
  rfl

/-- The closed simplex of `orderedSubdivSimplex σ π` is contained in `σ.closedSimplex`. -/
theorem orderedSubdivSimplex_closedSimplex_subset (σ : Affine.Simplex ℝ V n)
    (π : Equiv.Perm (Fin (n + 1))) :
    (orderedSubdivSimplex σ π).closedSimplex ⊆ σ.closedSimplex := by
  rw [Affine.Simplex.closedSimplex_def]
  refine convexHull_min ?_ σ.convex_closedSimplex
  rintro _ ⟨k, rfl⟩
  exact orderedSubdivVertices_mem_closedSimplex σ π k

/-- If $b$ and $b^1$ are barycentric coordinate tuples of the same point $x$ with respect to
$\sigma$ and $\sigma^{\pi}$ respectively, then $b^1 Q = b \circ \pi$ and
$b^1 = (b \circ \pi) P$. -/
theorem subdivBarycentricCoords_eq_mulVec (σ : Affine.Simplex ℝ V n)
    (π : Equiv.Perm (Fin (n + 1))) {x : V} {b b1 : Fin (n + 1) → ℝ}
    (hb1 : ∑ i, b i = 1) (hbx : ∑ i, b i • σ.points i = x)
    (hb1_sum : ∑ k, b1 k = 1)
    (hb1_x : ∑ k, b1 k • (orderedSubdivSimplex σ π).points k = x) :
    Matrix.vecMul b1 (subdivMatrix n) = b ∘ π ∧
      b1 = Matrix.vecMul (b ∘ π) (subdivInvMatrix n) := by
  have hbπ_sum : ∑ j : Fin (n + 1), (b ∘ π) j = 1 :=
    (Equiv.sum_comp π b).trans hb1
  have hbπ_x : ∑ j : Fin (n + 1), (b ∘ π) j • σ.points (π j) = x :=
    (Equiv.sum_comp π (fun i ↦ b i • σ.points i)).trans hbx
  have hQ_sum : ∑ j : Fin (n + 1), Matrix.vecMul b1 (subdivMatrix n) j = 1 := by
    simp_rw [Matrix.vecMul_apply_eq_sum]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sum_subdivMatrix_row, mul_one]
    exact hb1_sum
  have hQ_x : ∑ j : Fin (n + 1), Matrix.vecMul b1 (subdivMatrix n) j • σ.points (π j) = x := by
    rw [← sum_smul_orderedSubdivVertices]
    exact hb1_x
  have hindπ : AffineIndependent ℝ (σ.points ∘ π) :=
    σ.independent.comp_embedding π.toEmbedding
  have hcomb :
      Finset.univ.affineCombination ℝ (σ.points ∘ π) (Matrix.vecMul b1 (subdivMatrix n)) =
        Finset.univ.affineCombination ℝ (σ.points ∘ π) (b ∘ π) := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hQ_sum,
      Finset.affineCombination_eq_linear_combination _ _ _ hbπ_sum]
    exact hQ_x.trans hbπ_x.symm
  have hvec : Matrix.vecMul b1 (subdivMatrix n) = b ∘ π :=
    (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ (σ.points ∘ π)).mp hindπ
      _ _ hQ_sum hbπ_sum hcomb
  refine ⟨hvec, ?_⟩
  calc
    b1 = Matrix.vecMul b1 1 := (Matrix.vecMul_one b1).symm
    _ = Matrix.vecMul b1 (subdivMatrix n * subdivInvMatrix n) := by
      rw [subdivMatrix_mul_subdivInvMatrix n]
    _ = Matrix.vecMul (Matrix.vecMul b1 (subdivMatrix n)) (subdivInvMatrix n) :=
      (Matrix.vecMul_vecMul b1 (subdivMatrix n) (subdivInvMatrix n)).symm
    _ = Matrix.vecMul (b ∘ π) (subdivInvMatrix n) := by
      rw [hvec]

/-- Evaluation of `Matrix.vecMul w (subdivInvMatrix n)` at `m.castSucc`
($m \in \mathrm{Fin}\,n$). -/
private theorem vecMul_subdivInvMatrix_castSucc (w : Fin (n + 1) → ℝ) (m : Fin n) :
    Matrix.vecMul w (subdivInvMatrix n) m.castSucc =
      ((m.val : ℝ) + 1) * (w m.castSucc - w m.succ) := by
  rw [Matrix.vecMul_apply_eq_sum,
    Finset.sum_eq_add m.castSucc m.succ m.castSucc_lt_succ.ne]
  · have hdiag : subdivInvMatrix n m.castSucc m.castSucc = (m.val : ℝ) + 1 := by simp
    rw [hdiag, subdivInvMatrix_succ_castSucc]
    ring
  · intro r _ ⟨hr1, hr2⟩
    have hval1 : m.val ≠ r.val := fun h ↦ hr1 (Fin.ext h.symm)
    have hval2 : m.val + 1 ≠ r.val := fun h ↦ hr2 (Fin.ext h.symm)
    simp [subdivInvMatrix_apply, hval1, hval2]
  · simp
  · simp

/-- Evaluation of `Matrix.vecMul w (subdivInvMatrix n)` at `Fin.last n`. -/
private theorem vecMul_subdivInvMatrix_last (w : Fin (n + 1) → ℝ) :
    Matrix.vecMul w (subdivInvMatrix n) (Fin.last n) =
      ((n : ℝ) + 1) * w (Fin.last n) := by
  rw [Matrix.vecMul_apply_eq_sum, Finset.sum_eq_single (Fin.last n)]
  · simp [subdivInvMatrix_apply]
    ring
  · intro r _ hr
    have hval : r.val < n := lt_of_le_of_ne (Fin.is_le r) (Fin.val_ne_of_ne hr)
    have h1 : n ≠ r.val := by omega
    have h2 : n + 1 ≠ r.val := by omega
    simp [subdivInvMatrix_apply, h1, h2]
  · intro hnot
    exact (hnot (Finset.mem_univ (Fin.last n))).elim

/-- A point $x \in |\sigma|$ with barycentric coordinates $b$ lies in the closed subdivision
simplex $|\sigma^{\pi}|$ if and only if the permuted coordinate tuple $b \circ \pi$ is
non-increasing (`Antitone`). -/
theorem mem_orderedSubdivSimplex_iff_antitone (σ : Affine.Simplex ℝ V n)
    (π : Equiv.Perm (Fin (n + 1))) {x : V} {b : Fin (n + 1) → ℝ}
    (hb0 : ∀ i, 0 ≤ b i) (hb1 : ∑ i, b i = 1) (hbx : ∑ i, b i • σ.points i = x) :
    x ∈ (orderedSubdivSimplex σ π).closedSimplex ↔ Antitone (b ∘ π) := by
  let b1 : Fin (n + 1) → ℝ := Matrix.vecMul (b ∘ π) (subdivInvMatrix n)
  have hb1_sum : ∑ k : Fin (n + 1), b1 k = 1 := by
    dsimp [b1]
    simp_rw [Matrix.vecMul_apply_eq_sum]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sum_subdivInvMatrix_row, mul_one]
    exact (Equiv.sum_comp π b).trans hb1
  have hb1_x : ∑ k : Fin (n + 1), b1 k • (orderedSubdivSimplex σ π).points k = x := by
    rw [orderedSubdivSimplex_points, sum_smul_orderedSubdivVertices]
    dsimp [b1]
    rw [Matrix.vecMul_vecMul, subdivInvMatrix_mul_subdivMatrix, Matrix.vecMul_one]
    exact (Equiv.sum_comp π (fun i ↦ b i • σ.points i)).trans hbx
  constructor
  · intro hx
    obtain ⟨b1', hb1'_nonneg, hb1'_sum, hb1'_x⟩ :=
      (orderedSubdivSimplex σ π).mem_closedSimplex_iff.mp hx
    have hb1'_eq : b1' = b1 :=
      (subdivBarycentricCoords_eq_mulVec σ π hb1 hbx hb1'_sum hb1'_x).2
    refine Fin.antitone_iff_succ_le.mpr fun m ↦ ?_
    have hnonneg : 0 ≤ b1 m.castSucc := by
      rw [← hb1'_eq]
      exact hb1'_nonneg m.castSucc
    dsimp [b1] at hnonneg
    rw [vecMul_subdivInvMatrix_castSucc] at hnonneg
    have hm_pos : (0 : ℝ) < (m.val : ℝ) + 1 := by positivity
    have hdiff : 0 ≤ (b ∘ π) m.castSucc - (b ∘ π) m.succ :=
      nonneg_of_mul_nonneg_right hnonneg hm_pos
    exact sub_nonneg.mp hdiff
  · intro hant
    refine (orderedSubdivSimplex σ π).mem_closedSimplex_iff.mpr ⟨b1, ?_, hb1_sum, hb1_x⟩
    intro k
    by_cases hlast : k = Fin.last n
    · subst hlast
      dsimp [b1]
      rw [vecMul_subdivInvMatrix_last]
      exact mul_nonneg (by positivity) (hb0 (π (Fin.last n)))
    · have hklt : k.val < n := lt_of_le_of_ne (Fin.is_le k) (Fin.val_ne_of_ne hlast)
      let m : Fin n := ⟨k.val, hklt⟩
      have hk_eq : k = m.castSucc := Fin.ext rfl
      rw [hk_eq]
      dsimp [b1]
      rw [vecMul_subdivInvMatrix_castSucc]
      have hle : (b ∘ π) m.succ ≤ (b ∘ π) m.castSucc :=
        hant (Fin.castSucc_le_succ m)
      exact mul_nonneg (by positivity) (sub_nonneg.mpr hle)

/-- For every $n$-simplex $\sigma$ in a real vector space $V$, the closed simplex
$\sigma.\mathrm{closedSimplex}$ is the union of the closed subdivision simplices
`(orderedSubdivSimplex σ π).closedSimplex` over all $\pi \in S_{n+1}$. -/
theorem iUnion_orderedSubdivSimplex_eq_closedSimplex (σ : Affine.Simplex ℝ V n) :
    (⋃ π : Equiv.Perm (Fin (n + 1)), (orderedSubdivSimplex σ π).closedSimplex) =
      σ.closedSimplex := by
  ext x
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨π, hxπ⟩
    exact orderedSubdivSimplex_closedSimplex_subset σ π hxπ
  · intro hx
    obtain ⟨b, hb0, hb1, hbx⟩ := σ.mem_closedSimplex_iff.mp hx
    refine ⟨Tuple.sortDesc b, ?_⟩
    exact (mem_orderedSubdivSimplex_iff_antitone σ (Tuple.sortDesc b) hb0 hb1 hbx).mpr
      (Tuple.antitone_sortDesc b)

end OrderedSubdivisionSimplex

/-- Specialization of `mem_orderedSubdivSimplex_iff_antitone` to the enclosing $n$-simplex
`enclosingSimplex n` and its coordinate formula `enclosingBarycentricCoords n x`. -/
theorem mem_orderedSubdivSimplex_enclosingSimplex_iff_antitone {n : ℕ}
    (π : Equiv.Perm (Fin (n + 1))) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ (enclosingSimplex n).closedSimplex) :
    x ∈ (orderedSubdivSimplex (enclosingSimplex n) π).closedSimplex ↔
      Antitone (enclosingBarycentricCoords n x ∘ π) :=
  mem_orderedSubdivSimplex_iff_antitone (enclosingSimplex n) π
    ((enclosingBarycentricCoords_nonneg_iff_mem_closedSimplex n x).mp hx)
    (sum_enclosingBarycentricCoords n x)
    (sum_enclosingBarycentricCoords_smul n x)

end BarycentricSubdivision

/-! ### 4. Two-Dimensional Benchmark Witness -/

section BenchmarkWitness

/-- The two-dimensional point $(1/2, 1/2) \in \mathbb{R}^2$ belongs to `unitHypercube 2`. -/
theorem half_mem_unitHypercube_two :
    WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) ∈ unitHypercube 2 := by
  intro i
  simp only [Set.mem_Icc]
  norm_num

/-- In dimension $2$, the point $(1/2, 1/2)$ has barycentric coordinates $(1/2, 1/4, 1/4)$ with
respect to `enclosingSimplex 2` and $(1/4, 0, 3/4)$ with respect to the identity-ordered
barycentric subdivision simplex. -/
theorem enclosingBarycentricCoords_half_two :
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 / 2 : ℝ))
    enclosingBarycentricCoords 2 x 0 = 1 / 2 ∧
      enclosingBarycentricCoords 2 x 1 = 1 / 4 ∧
      enclosingBarycentricCoords 2 x 2 = 1 / 4 ∧
      x ∈ (orderedSubdivSimplex (enclosingSimplex 2) 1).closedSimplex ∧
      Matrix.vecMul (enclosingBarycentricCoords 2 x) (subdivInvMatrix 2) 0 = 1 / 4 ∧
      Matrix.vecMul (enclosingBarycentricCoords 2 x) (subdivInvMatrix 2) 1 = 0 ∧
      Matrix.vecMul (enclosingBarycentricCoords 2 x) (subdivInvMatrix 2) 2 = 3 / 4 := by
  dsimp only
  set x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 / 2 : ℝ))
  have hb0 : enclosingBarycentricCoords 2 x 0 = 1 / 2 := by
    rw [enclosingBarycentricCoords_apply_zero, Fin.sum_univ_two]
    norm_num [x]
  have hb1 : enclosingBarycentricCoords 2 x 1 = 1 / 4 := by
    change enclosingBarycentricCoords 2 x (0 : Fin 2).succ = 1 / 4
    rw [enclosingBarycentricCoords_apply_succ]
    norm_num [x]
  have hb2 : enclosingBarycentricCoords 2 x 2 = 1 / 4 := by
    change enclosingBarycentricCoords 2 x (1 : Fin 2).succ = 1 / 4
    rw [enclosingBarycentricCoords_apply_succ]
    norm_num [x]
  have hx_mem : x ∈ (enclosingSimplex 2).closedSimplex :=
    unitHypercube_subset_enclosingSimplex 2 half_mem_unitHypercube_two
  have hant : Antitone (enclosingBarycentricCoords 2 x ∘ (1 : Equiv.Perm (Fin 3))) := by
    refine Fin.antitone_iff_succ_le.mpr fun m ↦ ?_
    fin_cases m
    · change enclosingBarycentricCoords 2 x 1 ≤ enclosingBarycentricCoords 2 x 0
      rw [hb0, hb1]
      norm_num
    · change enclosingBarycentricCoords 2 x 2 ≤ enclosingBarycentricCoords 2 x 1
      rw [hb1, hb2]
  have hx_sub : x ∈ (orderedSubdivSimplex (enclosingSimplex 2) 1).closedSimplex :=
    (mem_orderedSubdivSimplex_enclosingSimplex_iff_antitone 1 hx_mem).mpr hant
  have hsub0 : Matrix.vecMul (enclosingBarycentricCoords 2 x) (subdivInvMatrix 2) 0 = 1 / 4 := by
    rw [Matrix.vecMul_apply_eq_sum, Fin.sum_univ_three]
    simp [subdivInvMatrix_apply, hb0, hb1, hb2]
    norm_num
  have hsub1 : Matrix.vecMul (enclosingBarycentricCoords 2 x) (subdivInvMatrix 2) 1 = 0 := by
    rw [Matrix.vecMul_apply_eq_sum, Fin.sum_univ_three]
    simp [subdivInvMatrix_apply, hb0, hb1, hb2]
    norm_num
  have hsub2 : Matrix.vecMul (enclosingBarycentricCoords 2 x) (subdivInvMatrix 2) 2 = 3 / 4 := by
    rw [Matrix.vecMul_apply_eq_sum, Fin.sum_univ_three]
    simp [subdivInvMatrix_apply, hb0, hb1, hb2]
    norm_num
  exact ⟨hb0, hb1, hb2, hx_sub, hsub0, hsub1, hsub2⟩

end BenchmarkWitness

end Papers.arxiv_2403_15083
