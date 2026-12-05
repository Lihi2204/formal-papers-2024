module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
David Allen, José J. La Luz, Guarionex Salivia, and Jonathan Hardwick, "Non-detectable Patterns
Hidden within Sequences of Bits", arXiv:2405.03587 (v1), https://arxiv.org/abs/2405.03587.
Original paper copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.SimplePolytope.GTheorem
public import Papers.arxiv_2405_03587.SimplicialCone

import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.HVector

/-!
# Dual Polyhedra, McMullen's $g$-Theorem, Non-Simplicity of Cones, and Symmetrical Complexes

Formalizes Section 2 (*Main Results*) and Section 4 (*Dual Polyhedra and Symmetry*) of David
Allen, José J. La Luz, Guarionex Salivia, and Jonathan Hardwick, *Non-detectable Patterns Hidden
within Sequences of Bits* (`arXiv:2405.03587v1`, `part_2_prng.tex`).

Building on `Convex`, `CombPolytope`, `CombPolytope.IsSimpleCombPolytope`, `GeomHPolytope`,
`GeomHPolytope.stdSimplex`, `CombPolytope.IsMcMullenFVector`, and
`GeomHPolytope.billera_lee_stanley_g_theorem` (`PaperLib.Combinatorics.SimplePolytope.GTheorem`),
this module formalizes:
- the finite convex-combination characterization of convex sets
  (`Convex.convex_iff_convexCombination`),
- concrete face-vector and $h$-vector calculations for squares, 3-cubes, 4-cubes, and standard
  simplices,
- Dehn–Sommerville symmetry (`CombPolytope.IsSimpleCombPolytope.dehnSommerville`) and the
  vertex-sum relation (`CombPolytope.sum_hVector_eq_fVector_zero`),
- McMullen's $g$-theorem characterization (`GeomHPolytope.billera_lee_stanley_g_theorem`) and
  Barnette's lower bound (`CombPolytope.lowerBound_f0_of_isMcMullenFVector`), together with the
  4-cube strict-inequality witness (`CombPolytope.not_f0_eq_lowerBound_cube_four`),
- Proposition 2.1 / 4.15 (`\label{No g Theorem}`): iterated cones of any finite simple graph fail
  McMullen's conditions (and hence are not dual to any geometric compact simple $H$-polytope,
  via `SimpleGraph.exists_not_dual_isCompactSimpleHPolytope_iterCone`) for sufficiently large $j$
  and in fact for every $j \ge 1$ (`SimpleGraph.not_dual_isMcMullenFVector_iterCone_of_pos` and
  `SimpleGraph.not_isEulerianSphere_iterCone_of_pos`),
- Definition 4.16 (`\label{symmetrical}`) and Theorem 2.2 / 4.17 (`\label{N simplex}`):
  every simple polytope whose $h$-vector is all ones has a symmetrical dual simplicial complex
  whose $f$-vector entries lie in the $(n + 1)$-st row of Pascal's triangle, instantiated on
  `CombPolytope.simplexCombPolytope` and `GeomHPolytope.stdSimplex`.

## Main declarations

- `Convex.convex_iff_convexCombination`: finite convex-combination characterization of convexity.
- `CombPolytope.fVector_cubeCombPolytope_two`, `CombPolytope.hVector_cubeCombPolytope_two`,
  `CombPolytope.fVector_cubeCombPolytope_three`, `CombPolytope.fVector_cubeCombPolytope_four`:
  concrete square and hypercube face/$h$-vectors.
- `CombPolytope.IsSimpleCombPolytope.dehnSommerville`,
  `CombPolytope.sum_hVector_eq_fVector_zero`: Dehn–Sommerville symmetry and $h$-vector vertex sum.
- `PreAbstractSimplicialComplex.dualPolytopeFVector`,
  `PreAbstractSimplicialComplex.dualPolytopeFVector_def`,
  `PreAbstractSimplicialComplex.dualPolytopeFVector_self`,
  `PreAbstractSimplicialComplex.dualPolytopeFVector_zero`,
  `PreAbstractSimplicialComplex.dualPolytopeFVector_sub_one`,
  `PreAbstractSimplicialComplex.dualPolytopeFVector_eq_zero_of_gt`: dual polytope face vector
  of a simplicial precomplex (guarded to `0` for `k > n`).
- `SimpleGraph.exists_not_dual_isMcMullenFVector_iterCone`,
  `SimpleGraph.not_dual_isMcMullenFVector_iterCone_of_pos`,
  `SimpleGraph.not_isEulerianSphere_iterCone_of_pos`,
  `SimpleGraph.exists_not_dual_isCompactSimpleHPolytope_iterCone`,
  `SimpleGraph.not_dual_isMcMullenFVector_completeGraph_two`: non-simplicity of iterated graph
  cones (including the $s = 2$ case $K_2$).
- `PreAbstractSimplicialComplex.IsSymmetrical`,
  `PreAbstractSimplicialComplex.isSymmetrical_def`,
  `PreAbstractSimplicialComplex.isSymmetrical_iff`,
  `PreAbstractSimplicialComplex.faceCount_eq_choose_of_hNumber_eq_one`,
  `PreAbstractSimplicialComplex.isSymmetrical_of_hNumber_eq_one`,
  `PreAbstractSimplicialComplex.not_isSymmetrical_exampleOneComplex`: symmetrical complexes and
  Pascal-row face counts.
- `CombPolytope.IsSimpleCombPolytope.isSymmetrical_dual_of_hVector_eq_one`,
  `CombPolytope.IsSimpleCombPolytope.faceCount_dual_eq_choose_of_hVector_eq_one`,
  `CombPolytope.isSymmetrical_dual_simplexCombPolytope`,
  `CombPolytope.geomNerve_stdSimplex_card_eq_choose`: all-ones $h$-vector symmetry theorem and
  standard-simplex instantiations.

## Source correspondence

- `part_2_prng.tex` (`arXiv:2405.03587v1`):
  - Section 4, Theorem 4.1 (lines 296–301): `Convex.convex_iff_convexCombination`.
  - Section 4, Example 4.3 (lines 388–405): `GeomHPolytope.stdSimplex`,
    `CombPolytope.simplexCombPolytope`, `CombPolytope.geomNerve_stdSimplex_card_eq_choose`.
  - Section 4, Example 4.5 (`\label{Dual Square}`, lines 414–443), Example 4.6 (lines 447–515),
    and Example 4.8 (lines 546–550): `CombPolytope.fVector_cubeCombPolytope_two`,
    `CombPolytope.hVector_cubeCombPolytope_two`, `CombPolytope.fVector_cubeCombPolytope_three`.
  - Section 4, Theorem 4.9 (`\label{Dehn}`, lines 554–556):
    `CombPolytope.IsSimpleCombPolytope.dehnSommerville`.
  - Section 4, Example 4.10 (lines 559–564): `CombPolytope.hVector_simplexCombPolytope`,
    `CombPolytope.sum_hVector_eq_fVector_zero`.
  - Section 4, Theorem 4.11 (`\label{MM condition}`, lines 568–596):
    `GeomHPolytope.billera_lee_stanley_g_theorem`, `CombPolytope.IsMcMullenFVector`,
    `CombPolytope.f0_eq_sum_mcmullenG`, `CombPolytope.lowerBound_f0_of_isMcMullenFVector`,
    `CombPolytope.not_f0_eq_lowerBound_cube_four`.
  - Section 2, Proposition 2.1 & Section 4, Proposition 4.15 (`\label{No g Theorem}`,
    lines 99–101, 624–647): `SimpleGraph.exists_not_dual_isMcMullenFVector_iterCone`,
    `SimpleGraph.not_dual_isMcMullenFVector_iterCone_of_pos`,
    `SimpleGraph.not_isEulerianSphere_iterCone_of_pos`,
    `SimpleGraph.exists_not_dual_isCompactSimpleHPolytope_iterCone`.
  - Section 4, Definition 4.16 (`\label{symmetrical}`, lines 690–692):
    `PreAbstractSimplicialComplex.IsSymmetrical`.
  - Section 2, Theorem 2.2 & Section 4, Theorem 4.17 (`\label{N simplex}`, lines 104–106,
    694–728): `PreAbstractSimplicialComplex.faceCount_eq_choose_of_hNumber_eq_one`,
    `PreAbstractSimplicialComplex.isSymmetrical_of_hNumber_eq_one`,
    `CombPolytope.IsSimpleCombPolytope.isSymmetrical_dual_of_hVector_eq_one`,
    `CombPolytope.isSymmetrical_dual_simplexCombPolytope`.

-/

@[expose] public section

namespace Papers.arxiv_2405_03587

/-! ### 1. Convex sets and convex combinations -/

namespace Convex

section Convexity

/-- A subset `C` of Euclidean space `Fin d → ℝ` is convex if and only if every finite convex
combination of points of `C` belongs to `C`. -/
theorem convex_iff_convexCombination {d : ℕ} {C : Set (Fin d → ℝ)} :
    _root_.Convex ℝ C ↔
      ∀ (m : ℕ) (x : Fin m → (Fin d → ℝ)) (c : Fin m → ℝ),
        (∀ i, x i ∈ C) → (∀ i, 0 ≤ c i) → ∑ i, c i = 1 →
        (∑ i, c i • x i) ∈ C := by
  constructor
  · intro hC m x c hx hc hsum
    exact hC.sum_mem (fun i _ ↦ hc i) hsum (fun i _ ↦ hx i)
  · intro h x hx y hy a b ha hb hab
    have h2 := h 2 ![x, y] ![a, b]
      (fun i ↦ by fin_cases i <;> assumption)
      (fun i ↦ by fin_cases i <;> assumption)
      (by simp [Fin.sum_univ_two, hab])
    simpa [Fin.sum_univ_two] using h2

end Convexity

end Convex

/-! ### 2. Concrete polytope face/$h$-vectors and Dehn–Sommerville symmetry -/

namespace CombPolytope

open _root_.CombPolytope

section PolytopeExamples

/-- The 2-dimensional square `cubeCombPolytope 2` has 4 vertices ($f_0 = 4$) and 4 edges
($f_1 = 4$). -/
theorem fVector_cubeCombPolytope_two :
    (cubeCombPolytope 2).fVector 0 = 4 ∧ (cubeCombPolytope 2).fVector 1 = 4 := by
  have hexp : (cubeCombPolytope 2).fPoly = Polynomial.X ^ 2 + 4 * Polynomial.X + 4 := by
    rw [fPoly_cubeCombPolytope]; ring
  have h0 : ((cubeCombPolytope 2).fVector 0 : ℤ) = 4 := by
    rw [← coeff_fPoly, hexp]; simp
  have h1 : ((cubeCombPolytope 2).fVector 1 : ℤ) = 4 := by
    rw [← coeff_fPoly, hexp]
    simp [Polynomial.coeff_X, Polynomial.coeff_X_pow]
  exact ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩

/-- The 2-dimensional square `cubeCombPolytope 2` has $h$-vector $(1, 2, 1)$. -/
theorem hVector_cubeCombPolytope_two :
    (cubeCombPolytope 2).hVector 0 = 1 ∧
      (cubeCombPolytope 2).hVector 1 = 2 ∧
      (cubeCombPolytope 2).hVector 2 = 1 := by
  have hexp : (cubeCombPolytope 2).hPoly = Polynomial.X ^ 2 + 2 * Polynomial.X + 1 := by
    rw [hPoly_cubeCombPolytope]; ring
  refine ⟨?_, ?_, ?_⟩ <;> rw [hVector_def, hexp]
  · simp
  · simp [Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_one]
  · simp [Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_one]

/-- The 3-dimensional cube `cubeCombPolytope 3` has $f$-vector $(8, 12, 6)$ (vertices, edges,
facets). -/
theorem fVector_cubeCombPolytope_three :
    (cubeCombPolytope 3).fVector 0 = 8 ∧
      (cubeCombPolytope 3).fVector 1 = 12 ∧
      (cubeCombPolytope 3).fVector 2 = 6 := by
  have hexp : (cubeCombPolytope 3).fPoly =
      Polynomial.X ^ 3 + 6 * Polynomial.X ^ 2 + 12 * Polynomial.X + 8 := by
    rw [fPoly_cubeCombPolytope]; ring
  have h0 : ((cubeCombPolytope 3).fVector 0 : ℤ) = 8 := by
    rw [← coeff_fPoly, hexp]; simp
  have h1 : ((cubeCombPolytope 3).fVector 1 : ℤ) = 12 := by
    rw [← coeff_fPoly, hexp]
    simp [Polynomial.coeff_X, Polynomial.coeff_X_pow]
  have h2 : ((cubeCombPolytope 3).fVector 2 : ℤ) = 6 := by
    rw [← coeff_fPoly, hexp]
    simp [Polynomial.coeff_X, Polynomial.coeff_X_pow]
  exact ⟨by exact_mod_cast h0, by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- The 4-dimensional cube `cubeCombPolytope 4` has 16 vertices ($f_0 = 16$) and 8 facets
($f_3 = 8$). -/
theorem fVector_cubeCombPolytope_four :
    (cubeCombPolytope 4).fVector 0 = 16 ∧ (cubeCombPolytope 4).fVector 3 = 8 := by
  have hexp : (cubeCombPolytope 4).fPoly =
      Polynomial.X ^ 4 + 8 * Polynomial.X ^ 3 + 24 * Polynomial.X ^ 2 +
        32 * Polynomial.X + 16 := by
    rw [fPoly_cubeCombPolytope]; ring
  have h0 : ((cubeCombPolytope 4).fVector 0 : ℤ) = 16 := by
    rw [← coeff_fPoly, hexp]; simp
  have h3 : ((cubeCombPolytope 4).fVector 3 : ℤ) = 8 := by
    rw [← coeff_fPoly, hexp]
    simp [Polynomial.coeff_X, Polynomial.coeff_X_pow]
  exact ⟨by exact_mod_cast h0, by exact_mod_cast h3⟩

/-- Dehn–Sommerville symmetry: the $h$-vector of any combinatorial simple $n$-polytope satisfies
$h_{n - i}(P) = h_i(P)$ for every $0 \le i \le n$. -/
theorem IsSimpleCombPolytope.dehnSommerville {F : Type*} [DecidableEq F]
    {P : _root_.CombPolytope F} (hP : P.IsSimpleCombPolytope) {i : ℕ} (hi : i ≤ P.dim) :
    P.hVector (P.dim - i) = P.hVector i :=
  hP.hVector_sub_eq hi

/-- The sum of the $h$-vector entries of a combinatorial polytope equals its vertex count
$f_0(P)$: $\sum_{i = 0}^n h_i(P) = f_0(P)$. -/
theorem sum_hVector_eq_fVector_zero {F : Type*} (P : _root_.CombPolytope F) :
    ∑ i ∈ Finset.range (P.dim + 1), P.hVector i = (P.fVector 0 : ℤ) := by
  rw [← hPoly_eval_one_eq_fVector_zero, hPoly_eq_sum_hVector, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

end PolytopeExamples

end CombPolytope

/-! ### 3. Dual polytope face vector of a simplicial complex -/

namespace PreAbstractSimplicialComplex

open _root_.PreAbstractSimplicialComplex

section DualFVector

/-- The dual polytope face vector of an `(n - 1)`-dimensional simplicial precomplex `K`:
equals `K.augFaceCount (n - k)` for `k ≤ n` (so $f_k(P) = f_{n - 1 - k}(K)$ for $k < n$ and
$f_n(P) = f_{-1}(K) = 1$), and `0` for `n < k` (matching `CombPolytope.fVector`). -/
noncomputable def dualPolytopeFVector {ι : Type*} (K : _root_.PreAbstractSimplicialComplex ι)
    (n k : ℕ) : ℤ :=
  if k ≤ n then (K.augFaceCount (n - k) : ℤ) else 0

/-- Definitional unfolding of `PreAbstractSimplicialComplex.dualPolytopeFVector`. -/
theorem dualPolytopeFVector_def {ι : Type*} (K : _root_.PreAbstractSimplicialComplex ι)
    (n k : ℕ) :
    dualPolytopeFVector K n k = if k ≤ n then (K.augFaceCount (n - k) : ℤ) else 0 := rfl

/-- Out-of-range vanishing: `dualPolytopeFVector K n k = 0` for `n < k`. -/
theorem dualPolytopeFVector_eq_zero_of_gt {ι : Type*} (K : _root_.PreAbstractSimplicialComplex ι)
    {n k : ℕ} (hk : n < k) : dualPolytopeFVector K n k = 0 := by
  rw [dualPolytopeFVector_def, ite_eq_right (not_le.mpr hk)]

/-- Top entry: `dualPolytopeFVector K n n = 1`. -/
@[simp, grind =]
theorem dualPolytopeFVector_self {ι : Type*} (K : _root_.PreAbstractSimplicialComplex ι) (n : ℕ) :
    dualPolytopeFVector K n n = 1 := by
  simp [dualPolytopeFVector_def]

/-- Dual vertex count: `dualPolytopeFVector K n 0 = f_{n - 1}(K)` for `1 ≤ n`. -/
theorem dualPolytopeFVector_zero {ι : Type*} (K : _root_.PreAbstractSimplicialComplex ι) {n : ℕ}
    (hn : 1 ≤ n) : dualPolytopeFVector K n 0 = (K.faceCount (n - 1) : ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp [dualPolytopeFVector_def]

/-- Dual facet count: `dualPolytopeFVector K n (n - 1) = f_0(K)` for `1 ≤ n`. -/
theorem dualPolytopeFVector_sub_one {ι : Type*} (K : _root_.PreAbstractSimplicialComplex ι) {n : ℕ}
    (hn : 1 ≤ n) : dualPolytopeFVector K n (n - 1) = (K.faceCount 0 : ℤ) := by
  rw [dualPolytopeFVector_def, ite_eq_left (Nat.sub_le n 1), show n - (n - 1) = 1 by omega,
    augFaceCount_succ]

/-- For every downward-closed `CombPolytope P` with `∅ ∈ P.nerve`, the dual polytope face vector
of its underlying simplicial complex coincides identically with `P.fVector` for all `k : ℕ`. -/
theorem dualPolytopeFVector_toPreAbstractSimplicialComplex {F : Type*}
    {P : _root_.CombPolytope F} (h0 : ∅ ∈ P.nerve) (hP : P.IsDownwardClosed) (k : ℕ) :
    dualPolytopeFVector (P.toPreAbstractSimplicialComplex hP) P.dim k = (P.fVector k : ℤ) := by
  rw [dualPolytopeFVector_def]
  by_cases hk : k ≤ P.dim
  · rw [ite_eq_left hk, _root_.CombPolytope.augFaceCount_toPreAbstractSimplicialComplex h0 hP
      (Nat.sub_le P.dim k), Nat.sub_sub_self hk]
  · rw [ite_eq_right hk, _root_.CombPolytope.fVector_eq_zero_of_gt P (not_le.mp hk), Nat.cast_zero]

end DualFVector

end PreAbstractSimplicialComplex

/-! ### 4. Iterated cones of graphs are not dual to simple polytopes -/

namespace SimpleGraph

open _root_.SimpleGraph

section NonDualPolytope

/-- For every finite simple graph `G` (in particular every graph with $f_1(G) \ne 0$), there
exists `J : ℕ` such that for all `j ≥ J`, the dual face vector of the iterated cone $C^j(G)$ fails
McMullen's conditions (`CombPolytope.IsMcMullenFVector (j + 2)`).

Indeed, for every $j \ge f_1(G)$, the dual vertex count is $f_0(P) = f_{j + 1}(C^j(G)) = f_1(G)$,
contradicting the lower bound $f_0(P) \ge d + 1 = j + 3$. -/
theorem exists_not_dual_isMcMullenFVector_iterCone {V : Type*} [Finite V]
    (G : _root_.SimpleGraph V) :
    ∃ J : ℕ, ∀ j ≥ J,
      ¬ _root_.CombPolytope.IsMcMullenFVector (j + 2)
        (PreAbstractSimplicialComplex.dualPolytopeFVector
          (PreAbstractSimplicialComplex.iterCone (toSimplicialComplex G) j) (j + 2)) := by
  refine ⟨(toSimplicialComplex G).faceCount 1, fun j hj hMM ↦ ?_⟩
  have hlb := _root_.CombPolytope.dim_add_one_le_f0_of_isMcMullenFVector hMM
  have hf0 : PreAbstractSimplicialComplex.dualPolytopeFVector
      (PreAbstractSimplicialComplex.iterCone (toSimplicialComplex G) j) (j + 2) 0 =
      ((toSimplicialComplex G).faceCount 1 : ℤ) := by
    rw [PreAbstractSimplicialComplex.dualPolytopeFVector_zero _ (by omega),
      show j + 2 - 1 = j + 1 by omega, faceCount_iterCone_top G j]
  rw [hf0] at hlb
  omega

/-- For every finite simple graph `G` and every `j ≥ 1`, the iterated cone $C^j(G)$ is collapsible
with reduced Euler characteristic `0`, hence `h_{j + 2}(C^j(G)) = 0 ≠ 1 = h_0(C^j(G))` and
$C^j(G)$ is never an Eulerian sphere complex of rank `j + 2`. -/
theorem not_isEulerianSphere_iterCone_of_pos {V : Type*} [Finite V]
    (G : _root_.SimpleGraph V) {j : ℕ} (hj : 1 ≤ j)
    [DecidableEq (PreAbstractSimplicialComplex.IterConeVert V j)] :
    ¬ (PreAbstractSimplicialComplex.iterCone (toSimplicialComplex G) j).IsEulerianSphere
      (j + 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  intro hSph
  have hfin_k := PreAbstractSimplicialComplex.finite_faces_iterCone
    (finite_faces_toSimplicialComplex G) k
  have hfin := PreAbstractSimplicialComplex.finite_faces_iterCone
    (finite_faces_toSimplicialComplex G) (k + 1)
  have hcard : ∀ σ ∈ PreAbstractSimplicialComplex.iterCone (toSimplicialComplex G) (k + 1),
      σ.card ≤ k + 1 + 2 := fun σ hσ ↦ by
    have := PreAbstractSimplicialComplex.card_le_of_mem_iterCone
      (fun _ h ↦ card_le_two_of_mem_toSimplicialComplex h) (k + 1) σ hσ
    omega
  have hsym := hSph.hNumber_sub_eq (Nat.zero_le (k + 1 + 2))
  rw [Nat.sub_zero, _root_.PreAbstractSimplicialComplex.hNumber_zero,
    _root_.PreAbstractSimplicialComplex.hNumber_self hfin hcard,
    PreAbstractSimplicialComplex.iterCone_succ,
    _root_.PreAbstractSimplicialComplex.reducedEulerChar_cone hfin_k, mul_zero] at hsym
  norm_num at hsym

/-- For every finite simple graph `G` and every `j ≥ 1`, the dual face vector of $C^j(G)$ already
violates `CombPolytope.IsMcMullenFVector (j + 2)` at Dehn–Sommerville symmetry $g_0 = 1$, because
$g_0 = h_{j + 2}(C^j(G)) = (-1)^{j + 3} \tilde{\chi}(C^j(G)) = 0 \ne 1$. -/
theorem not_dual_isMcMullenFVector_iterCone_of_pos {V : Type*} [Finite V]
    (G : _root_.SimpleGraph V) {j : ℕ} (hj : 1 ≤ j) :
    ¬ _root_.CombPolytope.IsMcMullenFVector (j + 2)
      (PreAbstractSimplicialComplex.dualPolytopeFVector
        (PreAbstractSimplicialComplex.iterCone (toSimplicialComplex G) j) (j + 2)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  intro hMM
  set K := PreAbstractSimplicialComplex.iterCone (toSimplicialComplex G) (k + 1)
  have hfin_k := PreAbstractSimplicialComplex.finite_faces_iterCone
    (finite_faces_toSimplicialComplex G) k
  have hfin : K.faces.Finite := _root_.PreAbstractSimplicialComplex.finite_faces_cone hfin_k
  have hcard : ∀ σ ∈ K, σ.card ≤ k + 1 + 2 := fun σ hσ ↦ by
    have := PreAbstractSimplicialComplex.card_le_of_mem_iterCone
      (fun _ h ↦ card_le_two_of_mem_toSimplicialComplex h) (k + 1) σ hσ
    omega
  have hg0_eq : _root_.CombPolytope.mcmullenG (k + 1 + 2)
      (PreAbstractSimplicialComplex.dualPolytopeFVector K (k + 1 + 2)) 0 =
      K.hNumber (k + 1 + 2) (k + 1 + 2) := by
    rw [_root_.CombPolytope.mcmullenG_def,
      _root_.PreAbstractSimplicialComplex.hNumber_eq_sum (le_refl (k + 1 + 2))]
    refine Finset.sum_bij (fun j _ ↦ k + 1 + 2 - j)
      (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))
      (fun j₁ hj₁ j₂ hj₂ h ↦ by
        have := Finset.mem_range.mp hj₁; have := Finset.mem_range.mp hj₂; omega)
      (fun i hi ↦ ⟨k + 1 + 2 - i, Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega),
        by have := Finset.mem_range.mp hi; omega⟩)
      (fun j hj ↦ ?_)
    have hjle : j ≤ k + 1 + 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp [PreAbstractSimplicialComplex.dualPolytopeFVector_def, hjle, Nat.sub_sub_self hjle]
  have hchi : K.reducedEulerChar = 0 :=
    _root_.PreAbstractSimplicialComplex.reducedEulerChar_cone hfin_k
  have hg0_one := hMM.g_zero_eq_one
  rw [hg0_eq, _root_.PreAbstractSimplicialComplex.hNumber_self hfin hcard, hchi,
    mul_zero] at hg0_one
  norm_num at hg0_one

/-- Geometric non-duality via the Billera–Lee–Stanley $g$-theorem: for every finite simple graph
`G`, there exists `J : ℕ` (in fact `J = 1` suffices) such that for all `j ≥ J`, no compact simple
$H$-polytope `P : GeomHPolytope (Fin m) (j + 2)` realizes the dual $f$-vector of $C^j(G)$. -/
theorem exists_not_dual_isCompactSimpleHPolytope_iterCone {V : Type*} [Finite V]
    (G : _root_.SimpleGraph V) :
    ∃ J : ℕ, ∀ j ≥ J,
      ¬ ∃ (m : ℕ) (P : GeomHPolytope (Fin m) (j + 2)),
        P.IsCompactSimpleHPolytope ∧
          ∀ k ≤ j + 2, (P.fVector k : ℤ) =
            PreAbstractSimplicialComplex.dualPolytopeFVector
              (PreAbstractSimplicialComplex.iterCone (toSimplicialComplex G) j) (j + 2) k := by
  refine ⟨1, fun j hj hEx ↦ ?_⟩
  exact not_dual_isMcMullenFVector_iterCone_of_pos G hj
    ((GeomHPolytope.billera_lee_stanley_g_theorem (by omega : 1 ≤ j + 2) _).mpr hEx)

/-- Concrete witness for the $s = 2$ edge case ($K_2 = \top$ on `Fin 2`, where $f_0(K_2) = 2$ and
$f_1(K_2) = 1 \ne 0$): for every $j \ge 1$, the dual $f$-vector of $C^j(K_2)$ violates McMullen's
conditions. -/
theorem not_dual_isMcMullenFVector_completeGraph_two {j : ℕ} (hj : 1 ≤ j) :
    (toSimplicialComplex (⊤ : _root_.SimpleGraph (Fin 2))).faceCount 0 = 2 ∧
    (toSimplicialComplex (⊤ : _root_.SimpleGraph (Fin 2))).faceCount 1 = 1 ∧
    ¬ _root_.CombPolytope.IsMcMullenFVector (j + 2)
      (PreAbstractSimplicialComplex.dualPolytopeFVector
        (PreAbstractSimplicialComplex.iterCone
          (toSimplicialComplex (⊤ : _root_.SimpleGraph (Fin 2))) j)
        (j + 2)) := by
  refine ⟨by rw [faceCount_toSimplicialComplex_zero]; decide, ?_,
    not_dual_isMcMullenFVector_iterCone_of_pos (⊤ : _root_.SimpleGraph (Fin 2)) hj⟩
  rw [faceCount_toSimplicialComplex_one]
  have hedge : (⊤ : _root_.SimpleGraph (Fin 2)).edgeSet = {s((0 : Fin 2), 1)} := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [mem_edgeSet, top_adj, Set.mem_singleton_iff]
      fin_cases u <;> fin_cases v <;> decide
  rw [hedge, Set.ncard_singleton]

end NonDualPolytope

end SimpleGraph

/-! ### 5. Symmetrical simplicial complexes and the all-ones $h$-vector theorem -/

namespace PreAbstractSimplicialComplex

open _root_.PreAbstractSimplicialComplex

section Symmetrical

variable {ι : Type*}

/-- An `(n - 1)`-dimensional simplicial precomplex `K` is *symmetrical* (at rank `n`) if
`f_j(K) = f_{n - j - 1}(K)` for every `0 ≤ j < n`. -/
def IsSymmetrical (K : _root_.PreAbstractSimplicialComplex ι) (n : ℕ) : Prop :=
  ∀ j < n, K.faceCount j = K.faceCount (n - j - 1)

/-- Definitional unfolding of `PreAbstractSimplicialComplex.IsSymmetrical`. -/
theorem isSymmetrical_def (K : _root_.PreAbstractSimplicialComplex ι) (n : ℕ) :
    IsSymmetrical K n = ∀ j < n, K.faceCount j = K.faceCount (n - j - 1) := rfl

/-- Characterization of `PreAbstractSimplicialComplex.IsSymmetrical`. -/
@[simp, grind =]
theorem isSymmetrical_iff {K : _root_.PreAbstractSimplicialComplex ι} {n : ℕ} :
    IsSymmetrical K n ↔ ∀ j < n, K.faceCount j = K.faceCount (n - j - 1) := Iff.rfl

/-- If a simplicial precomplex `K` has $h_i(K, n) = 1$ for all $0 \le i \le n$, then its face
counts lie in the $(n + 1)$-st row of Pascal's triangle:
$f_j(K) = \binom{n + 1}{j + 1}$ for all $0 \le j < n$. -/
theorem faceCount_eq_choose_of_hNumber_eq_one {K : _root_.PreAbstractSimplicialComplex ι} {n : ℕ}
    (hh : ∀ i ≤ n, K.hNumber n i = 1) {j : ℕ} (hj : j < n) :
    K.faceCount j = (n + 1).choose (j + 1) := by
  have haug := augFaceCount_eq_sum_hNumber (K := K) (d := n) (j := j + 1) (by omega)
  rw [augFaceCount_succ] at haug
  have hsum_eq : ∑ k ∈ Finset.range (j + 1 + 1), ((n - k).choose (j + 1 - k) : ℤ) * K.hNumber n k =
      ((∑ q ∈ Finset.Icc (n - j - 1) n, q.choose (n - j - 1) : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_bij (fun k _ ↦ n - k)
      (fun k hk ↦ Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hk; omega))
      (fun k₁ hk₁ k₂ hk₂ h ↦ by
        have := Finset.mem_range.mp hk₁; have := Finset.mem_range.mp hk₂; omega)
      (fun q hq ↦ ⟨n - q, Finset.mem_range.mpr (by
        have := Finset.mem_Icc.mp hq; omega),
        by have := Finset.mem_Icc.mp hq; omega⟩)
      (fun k hk ↦ ?_)
    have hkle : k ≤ j + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [hh k (by omega), mul_one, ← Nat.choose_symm (by omega : j + 1 - k ≤ n - k),
      show n - k - (j + 1 - k) = n - j - 1 by omega]
  rw [hsum_eq, Nat.sum_Icc_choose n (n - j - 1),
    show n - j - 1 + 1 = n - j by omega,
    ← Nat.choose_symm (by omega : n - j ≤ n + 1),
    show n + 1 - (n - j) = j + 1 by omega] at haug
  exact_mod_cast haug

/-- Symmetry from an all-ones $h$-vector: if $h_i(K, n) = 1$ for all $0 \le i \le n$, then `K`
is symmetrical at rank `n`: $f_j(K) = f_{n - j - 1}(K)$ for all $0 \le j < n$. -/
theorem isSymmetrical_of_hNumber_eq_one {K : _root_.PreAbstractSimplicialComplex ι} {n : ℕ}
    (hh : ∀ i ≤ n, K.hNumber n i = 1) : IsSymmetrical K n := by
  intro j hj
  rw [faceCount_eq_choose_of_hNumber_eq_one hh hj,
    faceCount_eq_choose_of_hNumber_eq_one hh (by omega : n - j - 1 < n),
    show n - j - 1 + 1 = n - j by omega,
    ← Nat.choose_symm (by omega : n - j ≤ n + 1),
    show n + 1 - (n - j) = j + 1 by omega]

/-- Non-symmetry witness: `exampleOneComplex` has $f$-vector $(3, 1)$, so it is not symmetrical at
rank `2` (`f_0 = 3 ≠ 1 = f_1`). -/
theorem not_isSymmetrical_exampleOneComplex : ¬ IsSymmetrical exampleOneComplex 2 := by
  intro hsym
  have h := hsym 0 (by decide)
  rw [show 2 - 0 - 1 = 1 by decide, faceCount_exampleOneComplex_zero,
    faceCount_exampleOneComplex_one] at h
  omega

end Symmetrical

end PreAbstractSimplicialComplex

namespace CombPolytope

open _root_.CombPolytope

section NSimplexTheorem

/-- If `P` is a combinatorial simple $n$-polytope whose $h$-vector is all ones
($h_i(P) = 1$ for all $0 \le i \le n$), then its dual simplicial complex
`P.toPreAbstractSimplicialComplex hP.isDownwardClosed` is symmetrical
($f_j(\mathcal{K}_P) = f_{n - j - 1}(\mathcal{K}_P)$ for $0 \le j < n$). -/
theorem IsSimpleCombPolytope.isSymmetrical_dual_of_hVector_eq_one {F : Type*} [DecidableEq F]
    {P : _root_.CombPolytope F} (hP : P.IsSimpleCombPolytope)
    (hh : ∀ i ≤ P.dim, P.hVector i = 1) :
    PreAbstractSimplicialComplex.IsSymmetrical
      (P.toPreAbstractSimplicialComplex hP.isDownwardClosed) P.dim := by
  refine PreAbstractSimplicialComplex.isSymmetrical_of_hNumber_eq_one fun i hi ↦ ?_
  rw [← hP.hVector_eq_hNumber i, hh i hi]

/-- Exact Pascal-row formula for the dual simplicial complex of a simple polytope with all-ones
$h$-vector: $f_j(\mathcal{K}_P) = \binom{n + 1}{j + 1}$ for $0 \le j < n$. -/
theorem IsSimpleCombPolytope.faceCount_dual_eq_choose_of_hVector_eq_one {F : Type*} [DecidableEq F]
    {P : _root_.CombPolytope F} (hP : P.IsSimpleCombPolytope)
    (hh : ∀ i ≤ P.dim, P.hVector i = 1) {j : ℕ} (hj : j < P.dim) :
    (P.toPreAbstractSimplicialComplex hP.isDownwardClosed).faceCount j =
      (P.dim + 1).choose (j + 1) := by
  refine PreAbstractSimplicialComplex.faceCount_eq_choose_of_hNumber_eq_one (fun i hi ↦ ?_) hj
  rw [← hP.hVector_eq_hNumber i, hh i hi]

/-- Intended-domain instantiation on the standard $n$-simplex $\Delta^n$: for every `n : ℕ`,
`simplexCombPolytope n` is a combinatorial simple $n$-polytope with $h$-vector $(1, \dots, 1)$,
and its dual simplicial complex is symmetrical with $f_j = \binom{n + 1}{j + 1}$. -/
theorem isSymmetrical_dual_simplexCombPolytope (n : ℕ) :
    PreAbstractSimplicialComplex.IsSymmetrical
      ((simplexCombPolytope n).toPreAbstractSimplicialComplex
        (isSimpleCombPolytope_simplexCombPolytope n).isDownwardClosed) n := by
  have h := IsSimpleCombPolytope.isSymmetrical_dual_of_hVector_eq_one
    (isSimpleCombPolytope_simplexCombPolytope n)
    (fun i hi ↦ by
      rw [dim_simplexCombPolytope] at hi
      rw [hVector_simplexCombPolytope, ite_eq_left hi])
  simpa [dim_simplexCombPolytope] using h

/-- Face counts of the geometric $n$-simplex's facet nerve `GeomHPolytope.stdSimplex n` equal the
binomial coefficients $\binom{n + 1}{k + 1}$ for $k < n$. -/
theorem geomNerve_stdSimplex_card_eq_choose {n k : ℕ} (hk : k < n) :
    ((GeomHPolytope.stdSimplex n).geomNerve.filter fun σ ↦ σ.card = k + 1).card =
      (n + 1).choose (k + 1) := by
  have hfilt : ((GeomHPolytope.stdSimplex n).geomNerve.filter fun σ ↦ σ.card = k + 1) =
      Finset.powersetCard (k + 1) (Finset.univ : Finset (Fin (n + 1))) := by
    ext σ
    simp only [Finset.mem_filter, GeomHPolytope.mem_geomNerve_stdSimplex_iff_card_le,
      Finset.mem_powersetCard, Finset.subset_univ, true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨by omega, h⟩⟩
  rw [hfilt, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

end NSimplexTheorem

end CombPolytope

end Papers.arxiv_2405_03587
