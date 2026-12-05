module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Forrest Laine, "Mathematical Program
   Networks", arXiv:2404.03767, https://arxiv.org/abs/2404.03767. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Papers.arxiv_2404_03767.EquilibriumSearch
public import Papers.arxiv_2404_03767.Formulation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Mathematical Program Networks: Simple Bilevel and Robust Polyhedral Avoidance Examples

Formalizes Section 6.1 (`examples/ridge.tex`) and Section 6.3 (`examples/robust_avoid.tex`) of
Forrest Laine, *Mathematical Program Networks* (`arXiv:2404.03767v2`), under standard Lean axioms:

- **Example 6.1 — Simple Bilevel QPN (`simpleBilevelMPN`)**: 2-node
  bilevel QPN on `ℝ^4`, acyclicity, QPN structure, uniqueness of `simpleBilevelDepthMap`, exact
  solution graphs of Node 2 and Node 1, equilibrium-set reduction, and origin equilibrium `0 ∈ ℝ^4`.
- **Example 6.3 — Robust Polyhedral Avoidance (`robustAvoidanceMPN`)**: `(2M + 1)`-node
  three-layer QPN on `ℝ^{2d + M(3d + 1)}`,
  depth-3 topological depth mapping, QPN structure, positive-expansion ↔ polyhedral-disjointness
  equivalence on leaf solution graphs and network equilibria, and a concrete planar (`d = 2`,
  `M = 1`) collision-free equilibrium.

## Main declarations

- `Papers.arxiv_2404_03767.simpleBilevelMPN`, `Papers.arxiv_2404_03767.simpleBilevelDepthMap`,
  `Papers.arxiv_2404_03767.isTopologicalDepthMap_simpleBilevelDepthMap`,
  `Papers.arxiv_2404_03767.isTopologicalDepthMap_simpleBilevelMPN_iff`,
  `Papers.arxiv_2404_03767.eq_two_of_isTopologicalDepthMap_simpleBilevelMPN`,
  `Papers.arxiv_2404_03767.isAcyclic_simpleBilevelMPN`,
  `Papers.arxiv_2404_03767.isQPN_simpleBilevelMPN`,
  `Papers.arxiv_2404_03767.solutionGraph_simpleBilevelMPN_one`,
  `Papers.arxiv_2404_03767.solutionGraph_simpleBilevelMPN_zero`,
  `Papers.arxiv_2404_03767.equilibriumSet_simpleBilevelMPN`,
  `Papers.arxiv_2404_03767.zero_mem_equilibriumSet_simpleBilevelMPN`.
- `Papers.arxiv_2404_03767.robustAvoidDim`, `Papers.arxiv_2404_03767.peCoord`,
  `Papers.arxiv_2404_03767.ueCoord`, `Papers.arxiv_2404_03767.poCoord`,
  `Papers.arxiv_2404_03767.uoCoord`, `Papers.arxiv_2404_03767.qCoord`,
  `Papers.arxiv_2404_03767.epsCoord`, `Papers.arxiv_2404_03767.robustAvoidanceMPN`,
  `Papers.arxiv_2404_03767.robustAvoidDepthMap`,
  `Papers.arxiv_2404_03767.isTopologicalDepthMap_robustAvoidDepthMap`,
  `Papers.arxiv_2404_03767.isAcyclic_robustAvoidanceMPN`,
  `Papers.arxiv_2404_03767.isQPN_robustAvoidanceMPN`,
  `Papers.arxiv_2404_03767.egoPolyhedron`, `Papers.arxiv_2404_03767.obsPolyhedron`,
  `Papers.arxiv_2404_03767.epsCoord_pos_iff_disjoint_of_mem_leaf_solutionGraph`,
  `Papers.arxiv_2404_03767.epsCoord_pos_iff_disjoint_of_mem_equilibriumSet`,
  `Papers.arxiv_2404_03767.exists_planar_robustAvoidance_equilibrium`.

## Source correspondence

- `examples/ridge.tex:13-122`: `simpleBilevelMPN`,
  `simpleBilevelDepthMap`, `isTopologicalDepthMap_simpleBilevelMPN_iff`,
  `eq_two_of_isTopologicalDepthMap_simpleBilevelMPN`, `isQPN_simpleBilevelMPN`,
  `solutionGraph_simpleBilevelMPN_one`, `solutionGraph_simpleBilevelMPN_zero`,
  `equilibriumSet_simpleBilevelMPN`, `zero_mem_equilibriumSet_simpleBilevelMPN`.
- `examples/robust_avoid.tex:5-69`: `robustAvoidDim`, `peCoord`,
  `ueCoord`, `poCoord`, `uoCoord`, `qCoord`, `epsCoord`, `robustAvoidanceMPN`,
  `robustAvoidDepthMap`, `isTopologicalDepthMap_robustAvoidDepthMap`,
  `isAcyclic_robustAvoidanceMPN`, `isQPN_robustAvoidanceMPN`, `egoPolyhedron`, `obsPolyhedron`,
  `epsCoord_pos_iff_disjoint_of_mem_leaf_solutionGraph`,
  `epsCoord_pos_iff_disjoint_of_mem_equilibriumSet`, `exists_planar_robustAvoidance_equilibrium`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_03767

open Relation Set
open scoped RealInnerProductSpace

private lemma convexOn_comp_recombineByIndices' {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (I : Finset (Fin n)) (xStar : EuclideanSpace ℝ (Fin n)) :
    ConvexOn ℝ Set.univ (fun x ↦ f (recombineByIndices I x xStar)) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  have hc : recombineByIndices I (a • u + b • v) xStar =
      a • recombineByIndices I u xStar + b • recombineByIndices I v xStar := by
    ext k; by_cases hk : k ∈ I <;> simp [hk, ← add_mul, hab]
  dsimp only; rw [hc]; exact hf.2 (mem_univ _) (mem_univ _) ha hb hab

private lemma cost_le_of_mem_subvectorSolGraph_convex {n : ℕ} {I : Finset (Fin n)}
    {c : EuclideanSpace ℝ (Fin n) → ℝ} {F : Set (EuclideanSpace ℝ (Fin n))}
    {xStar y : EuclideanSpace ℝ (Fin n)} (hc : ConvexOn ℝ Set.univ c) (hF : Convex ℝ F)
    (hx : xStar ∈ subvectorSolGraph c F I) (hy : recombineByIndices I y xStar ∈ F) :
    c xStar ≤ c (recombineByIndices I y xStar) := by
  obtain ⟨hx_feas, ε, hε, hopt⟩ := mem_subvectorSolGraph_iff.mp hx
  set z := recombineByIndices I y xStar
  by_contra hlt; push Not at hlt
  let D := ‖z - xStar‖ + 1; have hD : 0 < D := by positivity
  let t := min (1 / 2 : ℝ) (ε / (2 * D))
  have ht : 0 < t := lt_min (by norm_num) (div_pos hε (by positivity))
  have ht1 : 0 ≤ 1 - t := by linarith [min_le_left (1 / 2 : ℝ) (ε / (2 * D))]
  let yt := (1 - t) • xStar + t • z
  have hrec : recombineByIndices I yt xStar = yt := by
    ext k; by_cases hk : k ∈ I
    · simp [yt, z, hk]
    · simp [yt, z, hk]; ring
  have hnorm : ‖recombineByIndices I yt xStar - xStar‖ < ε := by
    rw [hrec, show yt - xStar = t • (z - xStar) by ext k; simp [yt]; ring,
      norm_smul, Real.norm_of_nonneg ht.le]
    have htd : t * D ≤ ε / 2 :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hD.le).trans_eq (by field_simp [hD.ne'])
    nlinarith [mul_le_mul_of_nonneg_left (show ‖z - xStar‖ ≤ D by dsimp [D]; linarith) ht.le]
  have hineq := hopt yt hnorm (by rw [hrec]; exact hF hx_feas hy ht1 ht.le (by ring))
  have hconv := hc.2 (mem_univ xStar) (mem_univ z) ht1 ht.le (by ring)
  rw [hrec] at hineq; dsimp only [yt] at hineq; simp only [smul_eq_mul] at hconv
  nlinarith [mul_pos ht (sub_pos.mpr hlt)]

/-! ### 1. Example 6.1: Simple Bilevel QPN -/

/-- The 2-node parametric bilevel QPN on `ℝ^4` with leader `0` controlling `x_2`, follower `1`
controlling `x_3 ≥ 0`, parameters `(x_0, x_1)`, and single directed edge `0 → 1`. -/
noncomputable def simpleBilevelMPN : MPN 2 4 where
  nodes i := if i = 0 then
    { cost := fun x ↦ (1 / 2 : ℝ) * (x 2 - x 0) ^ 2 + (1 / 2 : ℝ) * (x 3 - x 1) ^ 2
      feasibleSet := Set.univ, decisionIndices := {2} }
  else
    { cost := fun x ↦ (1 / 2 : ℝ) * (x 3 - x 2) ^ 2
      feasibleSet := {x | 0 ≤ x 3}, decisionIndices := {3} }
  graph := { Adj := fun i j ↦ i = 0 ∧ j = 1 }

@[simp, grind =] theorem simpleBilevelMPN_adj_iff {i j : Fin 2} :
    simpleBilevelMPN.graph.Adj i j ↔ i = 0 ∧ j = 1 := by rfl
@[simp] theorem simpleBilevelMPN_nodes_zero_cost (x : EuclideanSpace ℝ (Fin 4)) :
    (simpleBilevelMPN.nodes 0).cost x =
      (1 / 2 : ℝ) * (x 2 - x 0) ^ 2 + (1 / 2 : ℝ) * (x 3 - x 1) ^ 2 := by rfl
@[simp] theorem simpleBilevelMPN_nodes_zero_feasibleSet :
    (simpleBilevelMPN.nodes 0).feasibleSet = Set.univ := by rfl
@[simp] theorem simpleBilevelMPN_nodes_zero_decisionIndices :
    (simpleBilevelMPN.nodes 0).decisionIndices = {2} := by rfl
@[simp] theorem simpleBilevelMPN_nodes_one_cost (x : EuclideanSpace ℝ (Fin 4)) :
    (simpleBilevelMPN.nodes 1).cost x = (1 / 2 : ℝ) * (x 3 - x 2) ^ 2 := by rfl
@[simp] theorem simpleBilevelMPN_nodes_one_feasibleSet :
    (simpleBilevelMPN.nodes 1).feasibleSet = {x | 0 ≤ x 3} := by rfl
@[simp] theorem simpleBilevelMPN_nodes_one_decisionIndices :
    (simpleBilevelMPN.nodes 1).decisionIndices = {3} := by rfl

/-- Depth-2 topological depth mapping `0 ↦ {0}`, `1 ↦ {1}` for `simpleBilevelMPN`. -/
def simpleBilevelDepthMap : Fin 2 → Finset (Fin 2) := fun d ↦ {d}
theorem simpleBilevelDepthMap_def :
    simpleBilevelDepthMap = fun d : Fin 2 ↦ ({d} : Finset (Fin 2)) := by rfl
@[simp, grind =] theorem simpleBilevelDepthMap_apply (d : Fin 2) :
    simpleBilevelDepthMap d = {d} := by rfl

/-- `simpleBilevelDepthMap` is a valid topological depth mapping of `simpleBilevelMPN`. -/
theorem isTopologicalDepthMap_simpleBilevelDepthMap :
    simpleBilevelMPN.IsTopologicalDepthMap simpleBilevelDepthMap := by
  rw [MPN.isTopologicalDepthMap_iff]
  refine ⟨fun i ↦ ⟨i, by simp, fun _ hd ↦ (Finset.mem_singleton.mp hd).symm⟩,
    fun _ _ _ _ hi hj hadj ↦ ?_⟩
  rcases Finset.mem_singleton.mp hi with rfl; rcases Finset.mem_singleton.mp hj with rfl
  rcases simpleBilevelMPN_adj_iff.mp hadj with ⟨rfl, rfl⟩; decide

/-- `simpleBilevelMPN` is acyclic. -/
theorem isAcyclic_simpleBilevelMPN : simpleBilevelMPN.IsAcyclic :=
  isTopologicalDepthMap_simpleBilevelDepthMap.isAcyclic

/-- `simpleBilevelDepthMap` is the unique depth-2 topological depth mapping of
`simpleBilevelMPN`. -/
theorem isTopologicalDepthMap_simpleBilevelMPN_iff {L : Fin 2 → Finset (Fin 2)} :
    simpleBilevelMPN.IsTopologicalDepthMap L ↔ L = simpleBilevelDepthMap := by
  refine ⟨fun hL ↦ ?_, fun h ↦ h ▸ isTopologicalDepthMap_simpleBilevelDepthMap⟩
  rw [MPN.isTopologicalDepthMap_iff] at hL
  obtain ⟨d₀, hd₀, hu₀⟩ := hL.1 0; obtain ⟨d₁, hd₁, hu₁⟩ := hL.1 1
  have hlt : d₀ < d₁ := hL.2 hd₀ hd₁ ⟨rfl, rfl⟩
  have hd₀_eq : d₀ = 0 := by
    fin_cases d₀ <;> fin_cases d₁ <;> first | rfl | exact absurd hlt (by decide)
  have hd₁_eq : d₁ = 1 := by
    fin_cases d₀ <;> fin_cases d₁ <;> first | rfl | exact absurd hlt (by decide)
  subst hd₀_eq hd₁_eq; ext d i; fin_cases d <;> fin_cases i
  · simp [hd₀]
  · simp [show (1 : Fin 2) ∉ L 0 from fun h ↦ by have := hu₁ 0 h; norm_num at this]
  · simp [show (0 : Fin 2) ∉ L 1 from fun h ↦ by have := hu₀ 1 h; norm_num at this]
  · simp [hd₁]

/-- Every topological depth mapping of `simpleBilevelMPN` with nonempty layers has depth `2`. -/
theorem eq_two_of_isTopologicalDepthMap_simpleBilevelMPN {D : ℕ} {L : Fin D → Finset (Fin 2)}
    (hL : simpleBilevelMPN.IsTopologicalDepthMap L) (hne : ∀ d : Fin D, (L d).Nonempty) :
    D = 2 := by
  rw [MPN.isTopologicalDepthMap_iff] at hL
  obtain ⟨d₀, hd₀, _⟩ := hL.1 0; obtain ⟨d₁, hd₁, _⟩ := hL.1 1
  have hlt : d₀ < d₁ := hL.2 hd₀ hd₁ ⟨rfl, rfl⟩
  choose f hf using hne
  have hinj : Function.Injective f := fun a b hab ↦
    let ⟨_, _, hu⟩ := hL.1 (f a); (hu a (hf a)).trans (hu b (hab ▸ hf b)).symm
  have hle : D ≤ 2 := by simpa using Fintype.card_le_of_injective f hinj
  omega

private lemma isQuadraticFunc_half_sub_sq {n : ℕ} (i j : Fin n) :
    IsQuadraticFunc (fun x : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * (x i - x j) ^ 2) := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj i - EuclideanSpace.proj j
  convert IsQuadraticFunc.smul (1 / 2 : ℝ)
    (isQuadraticFunc_norm_sq_comp L.toContinuousAffineMap) using 1
  ext x; simp [L, Real.norm_eq_abs, sq_abs]

private lemma convexOn_bilevel_zero : ConvexOn ℝ Set.univ (simpleBilevelMPN.nodes 0).cost := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [simpleBilevelMPN_nodes_zero_cost, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hb_eq : b = 1 - a := by linarith
  subst hb_eq
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg ((u 2 - u 0) - (v 2 - v 0))),
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg ((u 3 - u 1) - (v 3 - v 1)))]

private lemma convexOn_bilevel_one : ConvexOn ℝ Set.univ (simpleBilevelMPN.nodes 1).cost := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [simpleBilevelMPN_nodes_one_cost, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hb_eq : b = 1 - a := by linarith
  subst hb_eq; nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg ((u 3 - u 2) - (v 3 - v 2)))]

private lemma isMixedPolyhedron_bilevel_one :
    Convex.IsMixedPolyhedron (simpleBilevelMPN.nodes 1).feasibleSet := by
  have heq : (simpleBilevelMPN.nodes 1).feasibleSet =
      halfspaceGe (EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) 0 := by
    ext x; simp [mem_halfspaceGe_iff, EuclideanSpace.inner_single_left]
  exact heq ▸ isMixedPolyhedron_halfspaceGe _ _

/-- `simpleBilevelMPN` is a Quadratic Program Network. -/
theorem isQPN_simpleBilevelMPN : simpleBilevelMPN.IsQPN := by
  rw [MPN.isQPN_iff, Fin.forall_fin_two]
  refine ⟨⟨(isQuadraticFunc_half_sub_sq 2 0).add (isQuadraticFunc_half_sub_sq 3 1),
      fun xStar ↦ ?_, by simpa using Convex.isMixedPolyhedron_univ⟩,
    ⟨isQuadraticFunc_half_sub_sq 3 2, fun xStar ↦ ?_, isMixedPolyhedron_bilevel_one⟩⟩ <;>
    simp only [MPN.recombine_def]
  · exact convexOn_comp_recombineByIndices' convexOn_bilevel_zero _ xStar
  · exact convexOn_comp_recombineByIndices' convexOn_bilevel_one _ xStar

private lemma descendantDecisionIndices_simpleBilevelMPN_one :
    simpleBilevelMPN.descendantDecisionIndices 1 = {3} := by
  ext k; simp only [MPN.mem_descendantDecisionIndices_iff, MPN.mem_descendants_iff,
    MPN.reachable_iff]
  have hno : ∀ j : Fin 2, ¬ TransGen simpleBilevelMPN.graph.Adj 1 j := fun _ hj ↦
    let ⟨_, hu, _⟩ := TransGen.head'_iff.mp hj; (by decide : (1 : Fin 2) ≠ 0) hu.1
  simp [hno]

private lemma descendantDecisionIndices_simpleBilevelMPN_zero :
    simpleBilevelMPN.descendantDecisionIndices 0 = {2, 3} := by
  ext k; simp only [MPN.mem_descendantDecisionIndices_iff, MPN.mem_descendants_iff,
    MPN.reachable_iff]
  refine ⟨fun ⟨j, _, hjk⟩ ↦ by fin_cases j <;> simp_all, fun hk ↦ ?_⟩
  rcases Finset.mem_insert.mp hk with rfl | hk3
  · exact ⟨0, Or.inl rfl, by simp⟩
  · exact ⟨1, Or.inr (TransGen.single ⟨rfl, rfl⟩), by simp [Finset.mem_singleton.mp hk3]⟩

/-- Exact solution graph of follower Node 2 (`index 1`) in `simpleBilevelMPN`:
`S^2 = {x | x_3 = 0 ∧ x_2 ≤ 0} ∪ {x | x_3 = x_2 ∧ 0 ≤ x_2}`. -/
theorem solutionGraph_simpleBilevelMPN_one :
    simpleBilevelMPN.solutionGraph isAcyclic_simpleBilevelMPN 1 =
      {x | x 3 = 0 ∧ x 2 ≤ 0} ∪ {x | x 3 = x 2 ∧ 0 ≤ x 2} := by
  rw [simpleBilevelMPN.solutionGraph_eq_nodeSolGraphStep isAcyclic_simpleBilevelMPN 1,
    MPN.nodeSolGraphStep_def, descendantDecisionIndices_simpleBilevelMPN_one]
  have hnf : simpleBilevelMPN.nodeFeasibleSet
      (simpleBilevelMPN.solutionGraph isAcyclic_simpleBilevelMPN) 1 =
      (simpleBilevelMPN.nodes 1).feasibleSet := by ext x; simp [MPN.mem_nodeFeasibleSet_iff]
  rw [hnf]; ext xStar; constructor
  · intro hx
    have hx3 : 0 ≤ xStar 3 := (mem_subvectorSolGraph_iff.mp hx).1
    have hglob : ∀ v : ℝ, 0 ≤ v → (xStar 3 - xStar 2) ^ 2 ≤ (v - xStar 2) ^ 2 := fun v hv ↦ by
      let y : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![xStar 0, xStar 1, xStar 2, v]
      have h := cost_le_of_mem_subvectorSolGraph_convex convexOn_bilevel_one
        isMixedPolyhedron_bilevel_one.convex hx (y := y) (by simp [y, hv])
      simp only [simpleBilevelMPN_nodes_one_cost, recombineByIndices_apply, Finset.mem_singleton,
        Fin.reduceEq, ↓reduceIte, y, Matrix.cons_val] at h
      linarith
    by_cases hx2 : xStar 2 ≤ 0
    · exact Or.inl ⟨by nlinarith [hglob 0 le_rfl], hx2⟩
    · push Not at hx2; exact Or.inr ⟨by nlinarith [hglob (xStar 2) hx2.le], hx2.le⟩
  · rintro (⟨hx3, hx2⟩ | ⟨hx3, _⟩) <;> rw [mem_subvectorSolGraph_iff]
    · refine ⟨by simp [hx3], 1, zero_lt_one, fun x _ hx_feas ↦ ?_⟩
      simp only [simpleBilevelMPN_nodes_one_cost, simpleBilevelMPN_nodes_one_feasibleSet,
        mem_ofPred_eq, recombineByIndices_apply, Finset.mem_singleton, Fin.reduceEq,
        ↓reduceIte, hx3] at hx_feas ⊢
      nlinarith [sq_nonneg (x 3), mul_nonpos_of_nonneg_of_nonpos hx_feas hx2]
    · refine ⟨by simp [hx3]; linarith, 1, zero_lt_one, fun x _ _ ↦ ?_⟩
      simp only [simpleBilevelMPN_nodes_one_cost, recombineByIndices_apply, Finset.mem_singleton,
        Fin.reduceEq, ↓reduceIte, hx3]
      nlinarith [sq_nonneg (x 3 - xStar 2)]

/-- Exact solution graph of leader Node 1 (`index 0`) in `simpleBilevelMPN`:
`S^1 = {x | x_2 = x_0 ∧ x_3 = 0 ∧ x_0 < 0}
     ∪ {x | x_2 = (x_0 + x_1)/2 ∧ x_3 = (x_0 + x_1)/2 ∧ 0 < x_0 + x_1}
     ∪ {x | x_2 = 0 ∧ x_3 = 0 ∧ 0 ≤ x_0 ∧ x_0 + x_1 ≤ 0}`. -/
theorem solutionGraph_simpleBilevelMPN_zero :
    simpleBilevelMPN.solutionGraph isAcyclic_simpleBilevelMPN 0 =
      {x | x 2 = x 0 ∧ x 3 = 0 ∧ x 0 < 0} ∪
      {x | x 2 = (x 0 + x 1) / 2 ∧ x 3 = (x 0 + x 1) / 2 ∧ 0 < x 0 + x 1} ∪
      {x | x 2 = 0 ∧ x 3 = 0 ∧ 0 ≤ x 0 ∧ x 0 + x 1 ≤ 0} := by
  rw [simpleBilevelMPN.solutionGraph_eq_nodeSolGraphStep isAcyclic_simpleBilevelMPN 0,
    MPN.nodeSolGraphStep_def, descendantDecisionIndices_simpleBilevelMPN_zero]
  let SA : Set (EuclideanSpace ℝ (Fin 4)) := {x | x 3 = 0 ∧ x 2 ≤ 0}
  let SB : Set (EuclideanSpace ℝ (Fin 4)) := {x | x 3 = x 2 ∧ 0 ≤ x 2}
  have hnf : simpleBilevelMPN.nodeFeasibleSet
      (simpleBilevelMPN.solutionGraph isAcyclic_simpleBilevelMPN) 0 = SA ∪ SB := by
    ext x; simp only [MPN.mem_nodeFeasibleSet_iff, simpleBilevelMPN_nodes_zero_feasibleSet,
      mem_univ, true_and, simpleBilevelMPN_adj_iff]
    exact ⟨fun h ↦ solutionGraph_simpleBilevelMPN_one ▸ h 1 rfl,
      fun h j hj ↦ by subst hj; rwa [solutionGraph_simpleBilevelMPN_one]⟩
  have hSA : Convex ℝ SA := fun _ hx _ hy _ _ ha hb _ ↦
    ⟨by simp [hx.1, hy.1], by simp; nlinarith [hx.2, hy.2]⟩
  have hSB : Convex ℝ SB := fun _ hx _ hy _ _ ha hb _ ↦
    ⟨by simp [hx.1, hy.1], by simp; nlinarith [hx.2, hy.2]⟩
  rw [hnf]; ext xStar; constructor
  · intro hx
    obtain ⟨hx_feas, ε, hε, hopt⟩ := mem_subvectorSolGraph_iff.mp hx
    have hglobA : xStar ∈ SA → ∀ u ≤ 0, (xStar 2 - xStar 0) ^ 2 ≤ (u - xStar 0) ^ 2 :=
      fun hxA u hu ↦ by
        let y : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![xStar 0, xStar 1, u, 0]
        have hsub : xStar ∈ subvectorSolGraph (simpleBilevelMPN.nodes 0).cost SA {2, 3} :=
          mem_subvectorSolGraph_iff.mpr ⟨hxA, ε, hε, fun z hn hz ↦ hopt z hn (Or.inl hz)⟩
        have h := cost_le_of_mem_subvectorSolGraph_convex convexOn_bilevel_zero hSA hsub
          (y := y) (by simp [SA, y, hu])
        simp only [simpleBilevelMPN_nodes_zero_cost, recombineByIndices_apply, Finset.mem_insert,
          Finset.mem_singleton, Fin.reduceEq, or_self, or_true, true_or, ↓reduceIte,
          y, Matrix.cons_val, hxA.1] at h
        linarith
    have hglobB : xStar ∈ SB → ∀ u ≥ 0,
        (xStar 2 - xStar 0) ^ 2 + (xStar 2 - xStar 1) ^ 2 ≤
          (u - xStar 0) ^ 2 + (u - xStar 1) ^ 2 := fun hxB u hu ↦ by
      let y : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![xStar 0, xStar 1, u, u]
      have hsub : xStar ∈ subvectorSolGraph (simpleBilevelMPN.nodes 0).cost SB {2, 3} :=
        mem_subvectorSolGraph_iff.mpr ⟨hxB, ε, hε, fun z hn hz ↦ hopt z hn (Or.inr hz)⟩
      have h := cost_le_of_mem_subvectorSolGraph_convex convexOn_bilevel_zero hSB hsub
        (y := y) (by simp [SB, y, hu])
      simp only [simpleBilevelMPN_nodes_zero_cost, recombineByIndices_apply, Finset.mem_insert,
        Finset.mem_singleton, Fin.reduceEq, or_self, or_true, true_or, ↓reduceIte,
        y, Matrix.cons_val, hxB.1] at h
      linarith
    rcases lt_trichotomy (xStar 2) 0 with hu_neg | hu_zero | hu_pos
    · have hv0 : xStar 3 = 0 := by rcases hx_feas with ⟨hv, _⟩ | ⟨_, hge⟩ <;> linarith
      have hxA : xStar ∈ SA := ⟨hv0, hu_neg.le⟩
      have hx0 : xStar 0 < 0 := by nlinarith [hglobA hxA 0 le_rfl]
      exact Or.inl (Or.inl ⟨by nlinarith [hglobA hxA (xStar 0) hx0.le], hv0, hx0⟩)
    · have hv0 : xStar 3 = 0 := by rcases hx_feas with ⟨hv, _⟩ | ⟨hv, _⟩ <;> linarith
      refine Or.inr ⟨hu_zero, hv0, ?_, ?_⟩
      · by_contra hx0; push Not at hx0
        have := hglobA ⟨hv0, hu_zero.le⟩ (xStar 0) hx0.le; rw [hu_zero] at this; nlinarith
      · by_contra hs; push Not at hs
        have := hglobB ⟨hv0.trans hu_zero.symm, hu_zero.ge⟩ ((xStar 0 + xStar 1) / 2) (by linarith)
        rw [hu_zero] at this; nlinarith
    · have hvu : xStar 3 = xStar 2 := by rcases hx_feas with ⟨_, hle⟩ | ⟨hv, _⟩ <;> linarith
      have hxB : xStar ∈ SB := ⟨hvu, hu_pos.le⟩
      have hs : 0 < xStar 0 + xStar 1 := by nlinarith [hglobB hxB 0 le_rfl]
      have hu_eq : xStar 2 = (xStar 0 + xStar 1) / 2 := by
        nlinarith [hglobB hxB ((xStar 0 + xStar 1) / 2) (by linarith)]
      exact Or.inl (Or.inr ⟨hu_eq, hvu.trans hu_eq, hs⟩)
  · rintro ((⟨hu, hv, hx0⟩ | ⟨hu, hv, hsum⟩) | ⟨hu, hv, hx0, hsum⟩) <;>
      rw [mem_subvectorSolGraph_iff]
    · refine ⟨Or.inl ⟨hv, by linarith⟩, -xStar 0, by linarith, fun x hnorm hx_feas ↦ ?_⟩
      have hsq : ‖recombineByIndices {2, 3} x xStar - xStar‖ ^ 2 < (-xStar 0) ^ 2 := by
        nlinarith [norm_nonneg (recombineByIndices {2, 3} x xStar - xStar)]
      rw [norm_recombineByIndices_sub_sq, Finset.sum_pair (by decide), hu] at hsq
      have hx2_neg : x 2 < 0 := by nlinarith [sq_nonneg (x 3 - xStar 3)]
      simp only [SA, SB, mem_union, mem_ofPred_eq, simpleBilevelMPN_nodes_zero_cost,
        recombineByIndices_apply, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
        or_self, or_true, true_or, ↓reduceIte] at hx_feas ⊢
      have hx3_zero : x 3 = 0 := by rcases hx_feas with ⟨h3, _⟩ | ⟨_, h2⟩ <;> linarith
      rw [hu, hv, hx3_zero]; nlinarith [sq_nonneg (x 2 - xStar 0)]
    · refine ⟨Or.inr ⟨hv.trans hu.symm, by linarith⟩, (xStar 0 + xStar 1) / 2, by linarith,
        fun x hnorm hx_feas ↦ ?_⟩
      have hsq : ‖recombineByIndices {2, 3} x xStar - xStar‖ ^ 2 <
          ((xStar 0 + xStar 1) / 2) ^ 2 := by
        nlinarith [norm_nonneg (recombineByIndices {2, 3} x xStar - xStar)]
      rw [norm_recombineByIndices_sub_sq, Finset.sum_pair (by decide), hu] at hsq
      have hx2_pos : 0 < x 2 := by nlinarith [sq_nonneg (x 3 - xStar 3)]
      simp only [SA, SB, mem_union, mem_ofPred_eq, simpleBilevelMPN_nodes_zero_cost,
        recombineByIndices_apply, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
        or_self, or_true, true_or, ↓reduceIte] at hx_feas ⊢
      have hx3_eq : x 3 = x 2 := by rcases hx_feas with ⟨_, h2⟩ | ⟨h3, _⟩ <;> linarith
      rw [hu, hv, hx3_eq]; nlinarith [sq_nonneg (x 2 - (xStar 0 + xStar 1) / 2)]
    · refine ⟨Or.inl ⟨hv, by linarith⟩, 1, zero_lt_one, fun x _ hx_feas ↦ ?_⟩
      simp only [SA, SB, mem_union, mem_ofPred_eq, simpleBilevelMPN_nodes_zero_cost,
        recombineByIndices_apply, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
        or_self, or_true, true_or, ↓reduceIte] at hx_feas ⊢
      rcases hx_feas with ⟨h3, h2⟩ | ⟨h3, h2⟩ <;> rw [hu, hv, h3]
      · nlinarith [sq_nonneg (x 2), mul_nonpos_of_nonpos_of_nonneg h2 hx0]
      · nlinarith [sq_nonneg (x 2), mul_nonpos_of_nonneg_of_nonpos h2 hsum]

/-- Because Node `0` is the unique source node of `simpleBilevelMPN`, the equilibrium set equals
Node `0`'s solution graph. -/
theorem equilibriumSet_simpleBilevelMPN :
    simpleBilevelMPN.equilibriumSet isAcyclic_simpleBilevelMPN =
      simpleBilevelMPN.solutionGraph isAcyclic_simpleBilevelMPN 0 := by
  have hsub := (simpleBilevelMPN.isSolutionGraphFamily_solutionGraph
    isAcyclic_simpleBilevelMPN).subset_of_adj (i := 0) (j := 1) ⟨rfl, rfl⟩
  ext x; simp only [MPN.mem_equilibriumSet_iff, Fin.forall_fin_two]
  exact ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, hsub hx⟩⟩

/-- The origin `0 ∈ ℝ^4` is an equilibrium of `simpleBilevelMPN`. -/
theorem zero_mem_equilibriumSet_simpleBilevelMPN :
    (0 : EuclideanSpace ℝ (Fin 4)) ∈
      simpleBilevelMPN.equilibriumSet isAcyclic_simpleBilevelMPN := by
  rw [equilibriumSet_simpleBilevelMPN, solutionGraph_simpleBilevelMPN_zero]
  exact Or.inr ⟨by simp, by simp, by simp, by simp⟩

/-! ### 2. Example 6.3: Robust Polyhedral Avoidance -/

/-- Total decision-vector dimension `2d + M(3d + 1)` of the `M`-obstacle robust polyhedral
avoidance MPN in `ℝ^d`. -/
def robustAvoidDim (M d : ℕ) : ℕ := 2 * d + M * (3 * d + 1)
theorem robustAvoidDim_def (M d : ℕ) : robustAvoidDim M d = 2 * d + M * (3 * d + 1) := by rfl

private lemma robustAvoid_block_bound {M d : ℕ} (k : Fin M) :
    2 * d + k.1 * (3 * d + 1) + (3 * d + 1) ≤ robustAvoidDim M d := by
  rw [robustAvoidDim_def]
  linarith [Nat.mul_le_mul_right (3 * d + 1) k.2, Nat.succ_mul k.1 (3 * d + 1)]

/-- Coordinate index of component `c` of the ego initial position `p^e ∈ ℝ^d`. -/
def peIdx (M : ℕ) {d : ℕ} (c : Fin d) : Fin (robustAvoidDim M d) :=
  ⟨c.1, by rw [robustAvoidDim_def]; omega⟩
/-- Coordinate index of component `c` of the ego displacement `u^e ∈ ℝ^d`. -/
def ueIdx (M : ℕ) {d : ℕ} (c : Fin d) : Fin (robustAvoidDim M d) :=
  ⟨d + c.1, by rw [robustAvoidDim_def]; omega⟩
/-- Coordinate index of component `c` of obstacle `k`'s initial position `p^{o_k} ∈ ℝ^d`. -/
def poIdx {M d : ℕ} (k : Fin M) (c : Fin d) : Fin (robustAvoidDim M d) :=
  ⟨2 * d + k.1 * (3 * d + 1) + c.1, lt_of_lt_of_le (by omega) (robustAvoid_block_bound k)⟩
/-- Coordinate index of component `c` of obstacle `k`'s displacement `u^{o_k} ∈ ℝ^d`. -/
def uoIdx {M d : ℕ} (k : Fin M) (c : Fin d) : Fin (robustAvoidDim M d) :=
  ⟨2 * d + k.1 * (3 * d + 1) + (d + c.1), lt_of_lt_of_le (by omega) (robustAvoid_block_bound k)⟩
/-- Coordinate index of component `c` of collision witness point `q^k ∈ ℝ^d`. -/
def qIdx {M d : ℕ} (k : Fin M) (c : Fin d) : Fin (robustAvoidDim M d) :=
  ⟨2 * d + k.1 * (3 * d + 1) + (2 * d + c.1),
    lt_of_lt_of_le (by omega) (robustAvoid_block_bound k)⟩
/-- Coordinate index of collision-expansion scalar `ε^k ∈ ℝ`. -/
def epsIdx {M : ℕ} (d : ℕ) (k : Fin M) : Fin (robustAvoidDim M d) :=
  ⟨2 * d + k.1 * (3 * d + 1) + 3 * d, lt_of_lt_of_le (by omega) (robustAvoid_block_bound k)⟩

private noncomputable def coordGatherCLM {n m : ℕ} (idx : Fin m → Fin n) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 fun c ↦ x (idx c)
      map_add' := fun _ _ ↦ by ext c; simp
      map_smul' := fun _ _ ↦ by ext c; simp }

/-- Continuous linear extractor for the ego initial position `p^e ∈ ℝ^d`. -/
noncomputable def peCoord {M d : ℕ} :
    EuclideanSpace ℝ (Fin (robustAvoidDim M d)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  coordGatherCLM (peIdx M)
/-- Continuous linear extractor for the ego displacement `u^e ∈ ℝ^d`. -/
noncomputable def ueCoord {M d : ℕ} :
    EuclideanSpace ℝ (Fin (robustAvoidDim M d)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  coordGatherCLM (ueIdx M)
/-- Continuous linear extractor for obstacle `k`'s initial position `p^{o_k} ∈ ℝ^d`. -/
noncomputable def poCoord {M d : ℕ} (k : Fin M) :
    EuclideanSpace ℝ (Fin (robustAvoidDim M d)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  coordGatherCLM (poIdx k)
/-- Continuous linear extractor for obstacle `k`'s displacement `u^{o_k} ∈ ℝ^d`. -/
noncomputable def uoCoord {M d : ℕ} (k : Fin M) :
    EuclideanSpace ℝ (Fin (robustAvoidDim M d)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  coordGatherCLM (uoIdx k)
/-- Continuous linear extractor for witness point `q^k ∈ ℝ^d`. -/
noncomputable def qCoord {M d : ℕ} (k : Fin M) :
    EuclideanSpace ℝ (Fin (robustAvoidDim M d)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  coordGatherCLM (qIdx k)
/-- Continuous linear extractor for expansion scalar `ε^k ∈ ℝ`. -/
noncomputable def epsCoord {M d : ℕ} (k : Fin M) :
    EuclideanSpace ℝ (Fin (robustAvoidDim M d)) →L[ℝ] ℝ :=
  EuclideanSpace.proj (epsIdx d k)

@[simp, grind =] theorem peCoord_apply {M d : ℕ}
    (x : EuclideanSpace ℝ (Fin (robustAvoidDim M d))) (c : Fin d) :
    peCoord x c = x (peIdx M c) := by rfl
@[simp, grind =] theorem ueCoord_apply {M d : ℕ}
    (x : EuclideanSpace ℝ (Fin (robustAvoidDim M d))) (c : Fin d) :
    ueCoord x c = x (ueIdx M c) := by rfl
@[simp, grind =] theorem poCoord_apply {M d : ℕ} (k : Fin M)
    (x : EuclideanSpace ℝ (Fin (robustAvoidDim M d))) (c : Fin d) :
    poCoord k x c = x (poIdx k c) := by rfl
@[simp, grind =] theorem uoCoord_apply {M d : ℕ} (k : Fin M)
    (x : EuclideanSpace ℝ (Fin (robustAvoidDim M d))) (c : Fin d) :
    uoCoord k x c = x (uoIdx k c) := by rfl
@[simp, grind =] theorem qCoord_apply {M d : ℕ} (k : Fin M)
    (x : EuclideanSpace ℝ (Fin (robustAvoidDim M d))) (c : Fin d) :
    qCoord k x c = x (qIdx k c) := by rfl
@[simp, grind =] theorem epsCoord_apply {M d : ℕ} (k : Fin M)
    (x : EuclideanSpace ℝ (Fin (robustAvoidDim M d))) :
    epsCoord k x = x (epsIdx d k) := by rfl

/-- Private decision-variable indices of ego leader Node `0` (`u^e`). -/
def ueDecisionIndices (M d : ℕ) : Finset (Fin (robustAvoidDim M d)) := Finset.univ.image (ueIdx M)
/-- Private decision-variable indices of adversary Node `1 + k` (`u^{o_k}`). -/
def uoDecisionIndices {M : ℕ} (d : ℕ) (k : Fin M) : Finset (Fin (robustAvoidDim M d)) :=
  Finset.univ.image (uoIdx k)
/-- Private decision-variable indices of collision-expansion leaf Node `1 + M + k` (`ε^k, q^k`). -/
def leafDecisionIndices {M : ℕ} (d : ℕ) (k : Fin M) : Finset (Fin (robustAvoidDim M d)) :=
  insert (epsIdx d k) (Finset.univ.image (qIdx k))
/-- Node index `1 + k ∈ Fin (2 * M + 1)` of adversary `k`. -/
def robustAvoidAdvNode {M : ℕ} (k : Fin M) : Fin (2 * M + 1) := ⟨1 + k.1, by omega⟩
/-- Node index `1 + M + k ∈ Fin (2 * M + 1)` of collision-expansion leaf `k`. -/
def robustAvoidLeafNode {M : ℕ} (k : Fin M) : Fin (2 * M + 1) := ⟨1 + M + k.1, by omega⟩

private def varKind {M d : ℕ} (idx : Fin (robustAvoidDim M d)) : ℕ :=
  if idx.1 < d then 0 else if idx.1 < 2 * d then 1 else
    let off := (idx.1 - 2 * d) % (3 * d + 1)
    if off < d then 2 else if off < 2 * d then 3 else if off < 3 * d then 4 else 5

private lemma block_rem_mod {M d : ℕ} (k : Fin M) (off : ℕ) (hoff : off < 3 * d + 1) :
    2 * d + k.1 * (3 * d + 1) + off - 2 * d = k.1 * (3 * d + 1) + off ∧
      (k.1 * (3 * d + 1) + off) % (3 * d + 1) = off :=
  ⟨by omega, by rw [mul_comm k.1, Nat.mul_add_mod, Nat.mod_eq_of_lt hoff]⟩

private lemma varKind_peIdx {M d : ℕ} (c : Fin d) : varKind (peIdx M c) = 0 := by
  simp [varKind, peIdx, c.2]
private lemma varKind_ueIdx {M d : ℕ} (c : Fin d) : varKind (ueIdx M c) = 1 := by
  dsimp [varKind, ueIdx]; split_ifs <;> omega
private lemma varKind_poIdx {M d : ℕ} (k : Fin M) (c : Fin d) : varKind (poIdx k c) = 2 := by
  obtain ⟨hrem, hmod⟩ := block_rem_mod (d := d) k c.1 (by omega)
  dsimp [varKind, poIdx]; rw [hrem, hmod]; split_ifs <;> omega
private lemma varKind_uoIdx {M d : ℕ} (k : Fin M) (c : Fin d) : varKind (uoIdx k c) = 3 := by
  obtain ⟨hrem, hmod⟩ := block_rem_mod (d := d) k (d + c.1) (by omega)
  dsimp [varKind, uoIdx]; rw [hrem, hmod]; split_ifs <;> omega
private lemma varKind_qIdx {M d : ℕ} (k : Fin M) (c : Fin d) : varKind (qIdx k c) = 4 := by
  obtain ⟨hrem, hmod⟩ := block_rem_mod (d := d) k (2 * d + c.1) (by omega)
  dsimp [varKind, qIdx]; rw [hrem, hmod]; split_ifs <;> omega
private lemma varKind_epsIdx {M d : ℕ} (k : Fin M) : varKind (epsIdx d k) = 5 := by
  obtain ⟨hrem, hmod⟩ := block_rem_mod (d := d) k (3 * d) (by omega)
  dsimp [varKind, epsIdx]; rw [hrem, hmod]; split_ifs <;> omega

private lemma varKind_of_mem_leafDecisionIndices {M d : ℕ} {k : Fin M}
    {idx : Fin (robustAvoidDim M d)} (h : idx ∈ leafDecisionIndices d k) :
    4 ≤ varKind idx := by
  rcases Finset.mem_insert.mp h with rfl | hq
  · rw [varKind_epsIdx]; omega
  · obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hq; rw [varKind_qIdx]

/-- The `(2M + 1)`-node Robust Polyhedral Avoidance MPN in `ℝ^d`.
-/
noncomputable def robustAvoidanceMPN {d M me : ℕ} {mo : Fin M → ℕ}
    (fEgo : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (Ue : Set (EuclideanSpace ℝ (Fin d))) (Uo : Fin M → Set (EuclideanSpace ℝ (Fin d)))
    (Ae : Matrix (Fin me) (Fin d) ℝ) (be : Fin me → ℝ)
    (Ao : ∀ k : Fin M, Matrix (Fin (mo k)) (Fin d) ℝ)
    (bo : ∀ k : Fin M, Fin (mo k) → ℝ) : MPN (2 * M + 1) (robustAvoidDim M d) where
  nodes i :=
    if _ : i.1 = 0 then
      { cost := fun x ↦ fEgo (peCoord x, ueCoord x)
        feasibleSet := {x | (∀ k : Fin M, 0 ≤ epsCoord k x) ∧ ueCoord x ∈ Ue}
        decisionIndices := ueDecisionIndices M d }
    else if h1 : i.1 < 1 + M then
      let k : Fin M := ⟨i.1 - 1, by omega⟩
      { cost := fun x ↦ epsCoord k x, feasibleSet := {x | uoCoord k x ∈ Uo k}
        decisionIndices := uoDecisionIndices d k }
    else
      let k : Fin M := ⟨i.1 - 1 - M, by omega⟩
      { cost := fun x ↦ epsCoord k x
        feasibleSet := {x |
          (∀ r : Fin me, 0 ≤ Ae.mulVec (peCoord x + ueCoord x + qCoord k x).ofLp r +
            be r + epsCoord k x) ∧
          ∀ r : Fin (mo k), 0 ≤ (Ao k).mulVec (poCoord k x + uoCoord k x + qCoord k x).ofLp r +
            bo k r + epsCoord k x}
        decisionIndices := leafDecisionIndices d k }
  graph := { Adj := fun i j ↦
    (i = 0 ∧ ∃ k : Fin M, j = robustAvoidAdvNode k) ∨
    ∃ k : Fin M, i = robustAvoidAdvNode k ∧ j = robustAvoidLeafNode k }

@[simp, grind =] theorem robustAvoidanceMPN_adj_iff {d M me : ℕ} {mo : Fin M → ℕ}
    {fEgo : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {Ue : Set (EuclideanSpace ℝ (Fin d))} {Uo : Fin M → Set (EuclideanSpace ℝ (Fin d))}
    {Ae : Matrix (Fin me) (Fin d) ℝ} {be : Fin me → ℝ}
    {Ao : ∀ k : Fin M, Matrix (Fin (mo k)) (Fin d) ℝ}
    {bo : ∀ k : Fin M, Fin (mo k) → ℝ} {i j : Fin (2 * M + 1)} :
    (robustAvoidanceMPN fEgo Ue Uo Ae be Ao bo).graph.Adj i j ↔
      (i = 0 ∧ ∃ k : Fin M, j = robustAvoidAdvNode k) ∨
        ∃ k : Fin M, i = robustAvoidAdvNode k ∧ j = robustAvoidLeafNode k := by rfl

section RobustAvoidAPI

variable {d M me : ℕ} {mo : Fin M → ℕ}
  (fEgo : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
  (Ue : Set (EuclideanSpace ℝ (Fin d))) (Uo : Fin M → Set (EuclideanSpace ℝ (Fin d)))
  (Ae : Matrix (Fin me) (Fin d) ℝ) (be : Fin me → ℝ)
  (Ao : ∀ k : Fin M, Matrix (Fin (mo k)) (Fin d) ℝ) (bo : ∀ k : Fin M, Fin (mo k) → ℝ)

private lemma robustAvoidNode_cases (i : Fin (2 * M + 1)) :
    i = 0 ∨ (∃ k : Fin M, i = robustAvoidAdvNode k) ∨ ∃ k : Fin M, i = robustAvoidLeafNode k := by
  by_cases h0 : i.1 = 0
  · exact Or.inl (Fin.ext h0)
  · by_cases h1 : i.1 < 1 + M
    · exact Or.inr (Or.inl ⟨⟨i.1 - 1, by omega⟩, Fin.ext (by simp [robustAvoidAdvNode]; omega)⟩)
    · exact Or.inr (Or.inr
        ⟨⟨i.1 - 1 - M, by omega⟩, Fin.ext (by simp [robustAvoidLeafNode]; omega)⟩)

@[simp] theorem robustAvoidanceMPN_nodes_zero :
    (robustAvoidanceMPN fEgo Ue Uo Ae be Ao bo).nodes 0 =
      { cost := fun x ↦ fEgo (peCoord x, ueCoord x)
        feasibleSet := {x | (∀ k : Fin M, 0 ≤ epsCoord k x) ∧ ueCoord x ∈ Ue}
        decisionIndices := ueDecisionIndices M d } := by simp [robustAvoidanceMPN]

@[simp] theorem robustAvoidanceMPN_nodes_adv (k : Fin M) :
    (robustAvoidanceMPN fEgo Ue Uo Ae be Ao bo).nodes (robustAvoidAdvNode k) =
      { cost := fun x ↦ epsCoord k x, feasibleSet := {x | uoCoord k x ∈ Uo k}
        decisionIndices := uoDecisionIndices d k } := by
  dsimp only [robustAvoidanceMPN, robustAvoidAdvNode]; split_ifs <;> first | omega | simp

@[simp] theorem robustAvoidanceMPN_nodes_leaf (k : Fin M) :
    (robustAvoidanceMPN fEgo Ue Uo Ae be Ao bo).nodes (robustAvoidLeafNode k) =
      { cost := fun x ↦ epsCoord k x
        feasibleSet := {x |
          (∀ r : Fin me, 0 ≤ Ae.mulVec (peCoord x + ueCoord x + qCoord k x).ofLp r +
            be r + epsCoord k x) ∧
          ∀ r : Fin (mo k), 0 ≤ (Ao k).mulVec (poCoord k x + uoCoord k x + qCoord k x).ofLp r +
            bo k r + epsCoord k x}
        decisionIndices := leafDecisionIndices d k } := by
  dsimp only [robustAvoidanceMPN, robustAvoidLeafNode]
  split_ifs with h0 h1
  · omega
  · omega
  · have hk : (⟨1 + M + k.1 - 1 - M, by omega⟩ : Fin M) = k := Fin.ext (by simp; omega)
    rw [hk]

private def nodeDepth {M' : ℕ} (i : Fin (2 * M' + 1)) : Fin 3 :=
  if i.1 = 0 then 0 else if i.1 < 1 + M' then 1 else 2

@[simp] private lemma nodeDepth_zero {M' : ℕ} : nodeDepth (0 : Fin (2 * M' + 1)) = 0 := rfl
@[simp] private lemma nodeDepth_adv {M' : ℕ} (k : Fin M') :
    nodeDepth (robustAvoidAdvNode k) = 1 := by simp [nodeDepth, robustAvoidAdvNode]
@[simp] private lemma nodeDepth_leaf {M' : ℕ} (k : Fin M') :
    nodeDepth (robustAvoidLeafNode k) = 2 := by
  simp [nodeDepth, robustAvoidLeafNode, show ¬ (1 + M' + k.1 < 1 + M') by omega]

/-- Three-layer topological depth mapping for `robustAvoidanceMPN`:
`0 ↦ {0}`, `1 ↦ {1, ..., M}`, `2 ↦ {1 + M, ..., 2M}`. -/
def robustAvoidDepthMap (M : ℕ) (l : Fin 3) : Finset (Fin (2 * M + 1)) :=
  Finset.univ.filter fun i ↦ nodeDepth i = l

private lemma mem_robustAvoidDepthMap_iff {M' : ℕ} {l : Fin 3} {i : Fin (2 * M' + 1)} :
    i ∈ robustAvoidDepthMap M' l ↔ nodeDepth i = l := by simp [robustAvoidDepthMap]

@[simp] theorem robustAvoidDepthMap_zero (M : ℕ) : robustAvoidDepthMap M 0 = {0} := by
  ext i; rcases robustAvoidNode_cases i with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · simp [mem_robustAvoidDepthMap_iff]
  · simp only [mem_robustAvoidDepthMap_iff, nodeDepth_adv, Fin.reduceEq, Finset.mem_singleton,
      false_iff]; simp [robustAvoidAdvNode, Fin.ext_iff]
  · simp only [mem_robustAvoidDepthMap_iff, nodeDepth_leaf, Fin.reduceEq, Finset.mem_singleton,
      false_iff]; simp [robustAvoidLeafNode, Fin.ext_iff]

@[simp] theorem robustAvoidDepthMap_one (M : ℕ) :
    robustAvoidDepthMap M 1 = Finset.univ.image robustAvoidAdvNode := by
  ext i; rcases robustAvoidNode_cases i with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · simp [mem_robustAvoidDepthMap_iff, robustAvoidAdvNode, Fin.ext_iff]
  · simp [mem_robustAvoidDepthMap_iff]
  · simp only [mem_robustAvoidDepthMap_iff, nodeDepth_leaf, Fin.reduceEq, Finset.mem_image,
      Finset.mem_univ, true_and, false_iff, not_exists]
    intro k'; simp [robustAvoidAdvNode, robustAvoidLeafNode, Fin.ext_iff]; omega

@[simp] theorem robustAvoidDepthMap_two (M : ℕ) :
    robustAvoidDepthMap M 2 = Finset.univ.image robustAvoidLeafNode := by
  ext i; rcases robustAvoidNode_cases i with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · simp [mem_robustAvoidDepthMap_iff, robustAvoidLeafNode, Fin.ext_iff]
  · simp only [mem_robustAvoidDepthMap_iff, nodeDepth_adv, Fin.reduceEq, Finset.mem_image,
      Finset.mem_univ, true_and, false_iff, not_exists]
    intro k'; simp [robustAvoidAdvNode, robustAvoidLeafNode, Fin.ext_iff]; omega
  · simp [mem_robustAvoidDepthMap_iff]

/-- `robustAvoidDepthMap M` is a depth-3 topological depth mapping of `robustAvoidanceMPN`. -/
theorem isTopologicalDepthMap_robustAvoidDepthMap :
    (robustAvoidanceMPN fEgo Ue Uo Ae be Ao bo).IsTopologicalDepthMap
      (robustAvoidDepthMap M) := by
  rw [MPN.isTopologicalDepthMap_iff]
  refine ⟨fun i ↦ ⟨nodeDepth i, mem_robustAvoidDepthMap_iff.mpr rfl,
    fun _ hl ↦ (mem_robustAvoidDepthMap_iff.mp hl).symm⟩, fun _ _ _ _ hi hj hadj ↦ ?_⟩
  obtain rfl := mem_robustAvoidDepthMap_iff.mp hi
  obtain rfl := mem_robustAvoidDepthMap_iff.mp hj
  rcases robustAvoidanceMPN_adj_iff.mp hadj with ⟨rfl, k, rfl⟩ | ⟨k, rfl, rfl⟩ <;> simp

/-- When `0 < M`, all three layers of `robustAvoidDepthMap M` are nonempty. -/
theorem nonempty_robustAvoidDepthMap (hM : 0 < M) (l : Fin 3) :
    (robustAvoidDepthMap M l).Nonempty := by
  fin_cases l
  · exact ⟨0, by simp⟩
  · exact ⟨robustAvoidAdvNode ⟨0, hM⟩, mem_robustAvoidDepthMap_iff.mpr (by simp)⟩
  · exact ⟨robustAvoidLeafNode ⟨0, hM⟩, mem_robustAvoidDepthMap_iff.mpr (by simp)⟩

/-- `robustAvoidanceMPN` is acyclic for every `M` and `d`. -/
theorem isAcyclic_robustAvoidanceMPN :
    (robustAvoidanceMPN fEgo Ue Uo Ae be Ao bo).IsAcyclic :=
  (isTopologicalDepthMap_robustAvoidDepthMap fEgo Ue Uo Ae be Ao bo).isAcyclic

private lemma one_le_varKind_of_mem_decisionIndices {i : Fin (2 * M + 1)}
    {idx : Fin (robustAvoidDim M d)}
    (h : idx ∈ ((robustAvoidanceMPN fEgo Ue Uo Ae be Ao bo).nodes i).decisionIndices) :
    varKind idx = 1 ∨ 3 ≤ varKind idx := by
  rcases robustAvoidNode_cases i with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [robustAvoidanceMPN_nodes_zero] at h
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp h; exact Or.inl (varKind_ueIdx c)
  · rw [robustAvoidanceMPN_nodes_adv] at h
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp h; right; rw [varKind_uoIdx]
  · rw [robustAvoidanceMPN_nodes_leaf] at h
    exact Or.inr (le_trans (by decide) (varKind_of_mem_leafDecisionIndices h))

@[simp] theorem peCoord_recombine_robustAvoidanceMPN (i : Fin (2 * M + 1))
    (x xStar : EuclideanSpace ℝ (Fin (robustAvoidDim M d))) :
    peCoord ((robustAvoidanceMPN fEgo Ue Uo Ae be Ao bo).recombine i x xStar) =
      peCoord xStar := by
  ext c; simp [show peIdx M c ∉
      (robustAvoidanceMPN fEgo Ue Uo Ae be Ao bo).descendantDecisionIndices i from fun h ↦ by
    obtain ⟨u, _, hu⟩ := MPN.mem_descendantDecisionIndices_iff.mp h
    have hk := one_le_varKind_of_mem_decisionIndices fEgo Ue Uo Ae be Ao bo hu
    rw [varKind_peIdx] at hk; omega]

@[simp] theorem poCoord_recombine_robustAvoidanceMPN (i : Fin (2 * M + 1)) (k : Fin M)
    (x xStar : EuclideanSpace ℝ (Fin (robustAvoidDim M d))) :
    poCoord k ((robustAvoidanceMPN fEgo Ue Uo Ae be Ao bo).recombine i x xStar) =
      poCoord k xStar := by
  ext c; simp [show poIdx k c ∉
      (robustAvoidanceMPN fEgo Ue Uo Ae be Ao bo).descendantDecisionIndices i from fun h ↦ by
    obtain ⟨u, _, hu⟩ := MPN.mem_descendantDecisionIndices_iff.mp h
    have hk := one_le_varKind_of_mem_decisionIndices fEgo Ue Uo Ae be Ao bo hu
    rw [varKind_poIdx] at hk; omega]

@[simp] theorem ueCoord_recombine_adv_robustAvoidanceMPN (k : Fin M)
    (x xStar : EuclideanSpace ℝ (Fin (robustAvoidDim M d))) :
    ueCoord ((robustAvoidanceMPN fEgo Ue Uo Ae be Ao bo).recombine
      (robustAvoidAdvNode k) x xStar) = ueCoord xStar := by
  ext c
  have hnot : ueIdx M c ∉
      (robustAvoidanceMPN fEgo Ue Uo Ae be Ao bo).descendantDecisionIndices
        (robustAvoidAdvNode k) := by
    rw [MPN.mem_descendantDecisionIndices_iff]; rintro ⟨u, hu_desc, hu_dec⟩
    rcases robustAvoidNode_cases u with rfl | ⟨k', rfl⟩ | ⟨k', rfl⟩
    · rcases MPN.mem_descendants_iff.mp hu_desc with h0 | hreach
      · simp [robustAvoidAdvNode, Fin.ext_iff] at h0; omega
      · have hlt :=
          (isTopologicalDepthMap_robustAvoidDepthMap fEgo Ue Uo Ae be Ao bo).lt_of_reachable
            (mem_robustAvoidDepthMap_iff.mpr (by simp) : _ ∈ robustAvoidDepthMap M 1)
            (mem_robustAvoidDepthMap_iff.mpr rfl : (0 : Fin (2 * M + 1)) ∈ robustAvoidDepthMap M 0)
            hreach
        omega
    · rw [robustAvoidanceMPN_nodes_adv] at hu_dec
      obtain ⟨c', _, hc'⟩ := Finset.mem_image.mp hu_dec
      have := congr_arg varKind hc'; rw [varKind_uoIdx, varKind_ueIdx] at this; omega
    · rw [robustAvoidanceMPN_nodes_leaf] at hu_dec
      have := varKind_of_mem_leafDecisionIndices hu_dec; rw [varKind_ueIdx] at this; omega
  simp [hnot]

private lemma isQuadraticFunc_linear (L : EuclideanSpace ℝ (Fin (robustAvoidDim M d)) →L[ℝ] ℝ) :
    IsQuadraticFunc (fun x ↦ L x) := by
  rw [isQuadraticFunc_iff]
  let riesz := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (robustAvoidDim M d)))
  exact ⟨0, riesz.symm L, 0, fun _ _ ↦ by simp,
    fun x ↦ by simp [riesz, InnerProductSpace.toDual_symm_apply]⟩

private lemma isMixedPolyhedron_leaf_feasibleSet (k : Fin M) :
    Convex.IsMixedPolyhedron
      ((robustAvoidanceMPN fEgo Ue Uo Ae be Ao bo).nodes (robustAvoidLeafNode k)).feasibleSet := by
  rw [robustAvoidanceMPN_nodes_leaf]
  let rowCLM {m : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (r : Fin m) :
      EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ A.mulVec v.ofLp r
        map_add' := fun _ _ ↦ by simp [Matrix.mulVec_add]
        map_smul' := fun _ _ ↦ by simp [Matrix.mulVec_smul] }
  let ge : Fin me → EuclideanSpace ℝ (Fin (robustAvoidDim M d)) →ᴬ[ℝ] ℝ := fun r ↦
    ContinuousAffineMap.const ℝ _ (-be r) -
      ((rowCLM Ae r).comp (peCoord + ueCoord + qCoord k) + epsCoord k).toContinuousAffineMap
  let go : Fin (mo k) → EuclideanSpace ℝ (Fin (robustAvoidDim M d)) →ᴬ[ℝ] ℝ := fun r ↦
    ContinuousAffineMap.const ℝ _ (-bo k r) -
      ((rowCLM (Ao k) r).comp (poCoord k + uoCoord k + qCoord k) + epsCoord k).toContinuousAffineMap
  have heq : {x : EuclideanSpace ℝ (Fin (robustAvoidDim M d)) |
      (∀ r : Fin me, 0 ≤ Ae.mulVec (peCoord x + ueCoord x + qCoord k x).ofLp r +
        be r + epsCoord k x) ∧
      ∀ r : Fin (mo k), 0 ≤ (Ao k).mulVec (poCoord k x + uoCoord k x + qCoord k x).ofLp r +
        bo k r + epsCoord k x} =
      {x | ∀ u : Fin me ⊕ Fin (mo k), Sum.elim ge go u x ≤ 0} := by
    ext x; simp only [mem_ofPred_eq, Sum.forall, Sum.elim_inl, Sum.elim_inr, ge, go, rowCLM,
      ContinuousAffineMap.sub_apply, ContinuousAffineMap.coe_const, Function.const_apply,
      ContinuousLinearMap.coe_toContinuousAffineMap, add_apply, ContinuousLinearMap.comp_apply,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
    exact and_congr (forall_congr' fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩)
      (forall_congr' fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩)
  exact heq ▸ Convex.IsMixedPolyhedron.of_isConvexPolyhedron
    (TauCeti.isConvexPolyhedron_setOf_forall _)

/-- Under quadraticity of `fEgo` on the `L^2` state-control product, convexity of
`ue ↦ fEgo (pe, ue)`, and mixed-polyhedral control sets `Ue` and `Uo k`, `robustAvoidanceMPN` is a
Quadratic Program Network. -/
theorem isQPN_robustAvoidanceMPN
    (hf_quad : IsQuadraticFunc
      (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦ fEgo z.ofLp))
    (hf_conv : ∀ pe : EuclideanSpace ℝ (Fin d), ConvexOn ℝ Set.univ (fun ue ↦ fEgo (pe, ue)))
    (hUe : Convex.IsMixedPolyhedron Ue)
    (hUo : ∀ k : Fin M, Convex.IsMixedPolyhedron (Uo k)) :
    (robustAvoidanceMPN fEgo Ue Uo Ae be Ao bo).IsQPN := by
  rw [MPN.isQPN_iff]; intro i; rcases robustAvoidNode_cases i with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [robustAvoidanceMPN_nodes_zero]; refine ⟨?_, fun xStar ↦ ?_, ?_⟩
    · let egoPairCLM : EuclideanSpace ℝ (Fin (robustAvoidDim M d)) →L[ℝ]
          WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
        LinearMap.toContinuousLinearMap
          { toFun := fun x ↦ WithLp.toLp 2 (peCoord x, ueCoord x)
            map_add' := fun x y ↦ congr_arg (WithLp.toLp 2)
              (Prod.ext (map_add _ x y) (map_add _ x y))
            map_smul' := fun s x ↦ congr_arg (WithLp.toLp 2)
              (Prod.ext (map_smul _ s x) (map_smul _ s x)) }
      exact hf_quad.comp_continuousAffineMap egoPairCLM.toContinuousAffineMap
    · have hue : ∀ x, ueCoord ((robustAvoidanceMPN fEgo Ue Uo Ae be Ao bo).recombine 0 x xStar) =
          ueCoord x := fun x ↦ by
        ext c
        have hm : ueIdx M c ∈
            (robustAvoidanceMPN fEgo Ue Uo Ae be Ao bo).descendantDecisionIndices 0 :=
          MPN.mem_descendantDecisionIndices_iff.mpr ⟨0, MPN.self_mem_descendants _ 0,
            by simp [ueDecisionIndices, Finset.mem_image_of_mem _ (Finset.mem_univ c)]⟩
        simp [hm]
      dsimp only
      have hfun : (fun x ↦ fEgo
          (peCoord ((robustAvoidanceMPN fEgo Ue Uo Ae be Ao bo).recombine 0 x xStar),
           ueCoord ((robustAvoidanceMPN fEgo Ue Uo Ae be Ao bo).recombine 0 x xStar))) =
          fun x ↦ fEgo (peCoord xStar, ueCoord x) := by ext x; simp [hue x]
      rw [hfun]; refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
      simpa only [map_add, map_smul] using
        (hf_conv (peCoord xStar)).2 (mem_univ _) (mem_univ _) ha hb hab
    · have heq : {x : EuclideanSpace ℝ (Fin (robustAvoidDim M d)) |
          ∀ k : Fin M, 0 ≤ epsCoord k x} =
          {x | ∀ k : Fin M, (-epsCoord k).toContinuousAffineMap x ≤ 0} := by ext x; simp
      exact (heq ▸ Convex.IsMixedPolyhedron.of_isConvexPolyhedron
        (TauCeti.isConvexPolyhedron_setOf_forall _)).inter
        (hUe.preimage ueCoord.toContinuousAffineMap)
  · rw [robustAvoidanceMPN_nodes_adv]
    refine ⟨isQuadraticFunc_linear (epsCoord k), fun xStar ↦ ?_,
      (hUo k).preimage (uoCoord k).toContinuousAffineMap⟩
    dsimp only; simp_rw [MPN.recombine_def]
    exact convexOn_comp_recombineByIndices'
      (LinearMap.convexOn (epsCoord k).toLinearMap convex_univ) _ xStar
  · refine ⟨?_, fun xStar ↦ ?_, isMixedPolyhedron_leaf_feasibleSet fEgo Ue Uo Ae be Ao bo k⟩
    · rw [robustAvoidanceMPN_nodes_leaf]; exact isQuadraticFunc_linear (epsCoord k)
    · rw [robustAvoidanceMPN_nodes_leaf]; dsimp only; simp_rw [MPN.recombine_def]
      exact convexOn_comp_recombineByIndices'
        (LinearMap.convexOn (epsCoord k).toLinearMap convex_univ) _ xStar

/-- Displaced ego polyhedron `{q ∈ ℝ^d | Ae (p^e + u^e + q) + be ≥ 0}`. -/
def egoPolyhedron {d me : ℕ} (Ae : Matrix (Fin me) (Fin d) ℝ) (be : Fin me → ℝ)
    (pe ue : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {q | ∀ r : Fin me, 0 ≤ Ae.mulVec (pe + ue + q).ofLp r + be r}
theorem egoPolyhedron_def {d me : ℕ} (Ae : Matrix (Fin me) (Fin d) ℝ) (be : Fin me → ℝ)
    (pe ue : EuclideanSpace ℝ (Fin d)) :
    egoPolyhedron Ae be pe ue =
      {q | ∀ r : Fin me, 0 ≤ Ae.mulVec (pe + ue + q).ofLp r + be r} := by rfl
@[simp, grind =] theorem mem_egoPolyhedron_iff {d me : ℕ} {Ae : Matrix (Fin me) (Fin d) ℝ}
    {be : Fin me → ℝ} {pe ue q : EuclideanSpace ℝ (Fin d)} :
    q ∈ egoPolyhedron Ae be pe ue ↔
      ∀ r : Fin me, 0 ≤ Ae.mulVec (pe + ue + q).ofLp r + be r := by rfl

/-- Displaced obstacle polyhedron `{q ∈ ℝ^d | Ao_k (p^{o_k} + u^{o_k} + q) + bo_k ≥ 0}`. -/
def obsPolyhedron {d mok : ℕ} (Aok : Matrix (Fin mok) (Fin d) ℝ) (bok : Fin mok → ℝ)
    (pok uok : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {q | ∀ r : Fin mok, 0 ≤ Aok.mulVec (pok + uok + q).ofLp r + bok r}
theorem obsPolyhedron_def {d mok : ℕ} (Aok : Matrix (Fin mok) (Fin d) ℝ) (bok : Fin mok → ℝ)
    (pok uok : EuclideanSpace ℝ (Fin d)) :
    obsPolyhedron Aok bok pok uok =
      {q | ∀ r : Fin mok, 0 ≤ Aok.mulVec (pok + uok + q).ofLp r + bok r} := by rfl
@[simp, grind =] theorem mem_obsPolyhedron_iff {d mok : ℕ} {Aok : Matrix (Fin mok) (Fin d) ℝ}
    {bok : Fin mok → ℝ} {pok uok q : EuclideanSpace ℝ (Fin d)} :
    q ∈ obsPolyhedron Aok bok pok uok ↔
      ∀ r : Fin mok, 0 ≤ Aok.mulVec (pok + uok + q).ofLp r + bok r := by rfl

private lemma leaf_solGraph_unfold (k : Fin M) :
    (robustAvoidanceMPN fEgo Ue Uo Ae be Ao bo).solutionGraph
      (isAcyclic_robustAvoidanceMPN fEgo Ue Uo Ae be Ao bo) (robustAvoidLeafNode k) =
      subvectorSolGraph
        ((robustAvoidanceMPN fEgo Ue Uo Ae be Ao bo).nodes (robustAvoidLeafNode k)).cost
        ((robustAvoidanceMPN fEgo Ue Uo Ae be Ao bo).nodes (robustAvoidLeafNode k)).feasibleSet
        (leafDecisionIndices d k) := by
  let Mnet := robustAvoidanceMPN fEgo Ue Uo Ae be Ao bo
  let hacyc := isAcyclic_robustAvoidanceMPN fEgo Ue Uo Ae be Ao bo
  rw [Mnet.solutionGraph_eq_nodeSolGraphStep hacyc (robustAvoidLeafNode k),
    MPN.nodeSolGraphStep_def]
  have hno : ∀ j, ¬ Mnet.graph.Adj (robustAvoidLeafNode k) j := fun _ hj ↦ by
    rcases robustAvoidanceMPN_adj_iff.mp hj with ⟨h0, _⟩ | ⟨k', hk', _⟩
    · simp [robustAvoidLeafNode, Fin.ext_iff] at h0
    · simp [robustAvoidLeafNode, robustAvoidAdvNode, Fin.ext_iff] at hk'; omega
  have hdesc : Mnet.descendantDecisionIndices (robustAvoidLeafNode k) =
      leafDecisionIndices d k := by
    ext idx; simp only [MPN.mem_descendantDecisionIndices_iff, MPN.mem_descendants_iff,
      MPN.reachable_iff]
    have htr : ∀ j, ¬ TransGen Mnet.graph.Adj (robustAvoidLeafNode k) j := fun _ ht ↦
      let ⟨_, hu, _⟩ := TransGen.head'_iff.mp ht; hno _ hu
    simp [htr, Mnet]
  have hnf : Mnet.nodeFeasibleSet (Mnet.solutionGraph hacyc) (robustAvoidLeafNode k) =
      (Mnet.nodes (robustAvoidLeafNode k)).feasibleSet := by
    ext z; simp [MPN.mem_nodeFeasibleSet_iff, hno]
  rw [hdesc, hnf]

private lemma coord_recombine_leaf {M' d' : ℕ} (k : Fin M')
    (x xStar : EuclideanSpace ℝ (Fin (robustAvoidDim M' d'))) :
    peCoord (recombineByIndices (leafDecisionIndices d' k) x xStar) = peCoord xStar ∧
      ueCoord (recombineByIndices (leafDecisionIndices d' k) x xStar) = ueCoord xStar ∧
      poCoord k (recombineByIndices (leafDecisionIndices d' k) x xStar) = poCoord k xStar ∧
      uoCoord k (recombineByIndices (leafDecisionIndices d' k) x xStar) = uoCoord k xStar ∧
      qCoord k (recombineByIndices (leafDecisionIndices d' k) x xStar) = qCoord k x ∧
      epsCoord k (recombineByIndices (leafDecisionIndices d' k) x xStar) = epsCoord k x := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext c; simp [show peIdx M' c ∉ leafDecisionIndices d' k from fun h ↦ by
      have := varKind_of_mem_leafDecisionIndices h; rw [varKind_peIdx] at this; omega]
  · ext c; simp [show ueIdx M' c ∉ leafDecisionIndices d' k from fun h ↦ by
      have := varKind_of_mem_leafDecisionIndices h; rw [varKind_ueIdx] at this; omega]
  · ext c; simp [show poIdx k c ∉ leafDecisionIndices d' k from fun h ↦ by
      have := varKind_of_mem_leafDecisionIndices h; rw [varKind_poIdx] at this; omega]
  · ext c; simp [show uoIdx k c ∉ leafDecisionIndices d' k from fun h ↦ by
      have := varKind_of_mem_leafDecisionIndices h; rw [varKind_uoIdx] at this; omega]
  · ext c
    have hm : qIdx k c ∈ leafDecisionIndices d' k :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ c))
    simp [hm]
  · have hm : epsIdx d' k ∈ leafDecisionIndices d' k := Finset.mem_insert_self _ _
    simp [hm]

/-- **Positive-Expansion ↔ Non-Collision on Leaf Solution Graphs (`examples/robust_avoid.tex:65`)**:
For any point `xStar` in leaf node `1 + M + k`'s solution graph, the expansion `epsCoord k xStar`
is strictly positive if and only if the displaced ego polyhedron and displaced obstacle `k`
polyhedron are disjoint. -/
theorem epsCoord_pos_iff_disjoint_of_mem_leaf_solutionGraph (k : Fin M)
    {xStar : EuclideanSpace ℝ (Fin (robustAvoidDim M d))}
    (hx : xStar ∈ (robustAvoidanceMPN fEgo Ue Uo Ae be Ao bo).solutionGraph
      (isAcyclic_robustAvoidanceMPN fEgo Ue Uo Ae be Ao bo) (robustAvoidLeafNode k)) :
    0 < epsCoord k xStar ↔
      Disjoint (egoPolyhedron Ae be (peCoord xStar) (ueCoord xStar))
        (obsPolyhedron (Ao k) (bo k) (poCoord k xStar) (uoCoord k xStar)) := by
  let Mnet := robustAvoidanceMPN fEgo Ue Uo Ae be Ao bo
  rw [leaf_solGraph_unfold] at hx
  have hconv_c : ConvexOn ℝ Set.univ (Mnet.nodes (robustAvoidLeafNode k)).cost := by
    rw [robustAvoidanceMPN_nodes_leaf]
    exact LinearMap.convexOn (epsCoord k).toLinearMap convex_univ
  have hconv_f : Convex ℝ (Mnet.nodes (robustAvoidLeafNode k)).feasibleSet :=
    (isMixedPolyhedron_leaf_feasibleSet fEgo Ue Uo Ae be Ao bo k).convex
  constructor
  · intro heps_pos; rw [Set.disjoint_left]; intro q₀ hq_e hq_o
    let y₀ : EuclideanSpace ℝ (Fin (robustAvoidDim M d)) := WithLp.toLp 2 fun idx ↦
      if h : idx.1 - (2 * d + k.1 * (3 * d + 1) + 2 * d) < d then q₀ ⟨_, h⟩ else 0
    have hy₀_q : qCoord k y₀ = q₀ := by
      ext c; rw [qCoord_apply]; dsimp only [y₀, PiLp.toLp_apply, qIdx]
      have hsub : 2 * d + k.1 * (3 * d + 1) + (2 * d + c.1) -
          (2 * d + k.1 * (3 * d + 1) + 2 * d) = c.1 := by omega
      simp only [hsub, c.2, ↓reduceDIte, Fin.eta]
    have hy₀_eps : epsCoord k y₀ = 0 := by
      rw [epsCoord_apply]; dsimp only [y₀, PiLp.toLp_apply, epsIdx]
      simp only [show ¬ (2 * d + k.1 * (3 * d + 1) + 3 * d -
        (2 * d + k.1 * (3 * d + 1) + 2 * d) < d) by omega, ↓reduceDIte]
    obtain ⟨hc_pe, hc_ue, hc_po, hc_uo, hc_q, hc_eps⟩ := coord_recombine_leaf k y₀ xStar
    have hy₀_feas : recombineByIndices (leafDecisionIndices d k) y₀ xStar ∈
        (Mnet.nodes (robustAvoidLeafNode k)).feasibleSet := by
      rw [robustAvoidanceMPN_nodes_leaf]
      simp only [mem_ofPred_eq, hc_pe, hc_ue, hc_po, hc_uo, hc_q, hc_eps, hy₀_q, hy₀_eps]
      exact ⟨fun r ↦ by linarith [mem_egoPolyhedron_iff.mp hq_e r],
        fun r ↦ by linarith [mem_obsPolyhedron_iff.mp hq_o r]⟩
    have hle := cost_le_of_mem_subvectorSolGraph_convex hconv_c hconv_f hx hy₀_feas
    rw [robustAvoidanceMPN_nodes_leaf] at hle
    dsimp only at hle; rw [hc_eps, hy₀_eps] at hle; linarith
  · intro hdisj; by_contra hle; push Not at hle
    have hfeas := (mem_subvectorSolGraph_iff.mp hx).1
    rw [robustAvoidanceMPN_nodes_leaf] at hfeas
    exact Set.disjoint_left.mp hdisj
      (mem_egoPolyhedron_iff.mpr fun r ↦ by linarith [hfeas.1 r])
      (mem_obsPolyhedron_iff.mpr fun r ↦ by linarith [hfeas.2 r])

/-- **Positive-Expansion ↔ Non-Collision at Equilibrium (`examples/robust_avoid.tex:65`)**:
At any equilibrium `xStar` of `robustAvoidanceMPN`, `0 < epsCoord k xStar` holds if and only if
the displaced ego polyhedron and displaced obstacle `k` polyhedron are disjoint. -/
theorem epsCoord_pos_iff_disjoint_of_mem_equilibriumSet (k : Fin M)
    {xStar : EuclideanSpace ℝ (Fin (robustAvoidDim M d))}
    (hx : xStar ∈ (robustAvoidanceMPN fEgo Ue Uo Ae be Ao bo).equilibriumSet
      (isAcyclic_robustAvoidanceMPN fEgo Ue Uo Ae be Ao bo)) :
    0 < epsCoord k xStar ↔
      Disjoint (egoPolyhedron Ae be (peCoord xStar) (ueCoord xStar))
        (obsPolyhedron (Ao k) (bo k) (poCoord k xStar) (uoCoord k xStar)) :=
  epsCoord_pos_iff_disjoint_of_mem_leaf_solutionGraph fEgo Ue Uo Ae be Ao bo k
    (MPN.mem_equilibriumSet_iff.mp hx (robustAvoidLeafNode k))

end RobustAvoidAPI

/-- Concrete non-degenerate planar (`d = 2`, `M = 1`) instance of `robustAvoidanceMPN` with
full-dimensional unit-square polygons (`me = 4`, `mo 0 = 4`), `L^∞` box control sets, and a
strictly convex quadratic ego objective admitting a collision-free equilibrium `xStar` with
`0 < epsCoord 0 xStar`. -/
theorem exists_planar_robustAvoidance_equilibrium :
    ∃ (fEgo : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ)
      (Ue : Set (EuclideanSpace ℝ (Fin 2))) (Uo : Fin 1 → Set (EuclideanSpace ℝ (Fin 2)))
      (Ae : Matrix (Fin 4) (Fin 2) ℝ) (be : Fin 4 → ℝ)
      (Ao : ∀ _ : Fin 1, Matrix (Fin 4) (Fin 2) ℝ) (bo : ∀ _ : Fin 1, Fin 4 → ℝ)
      (xStar : EuclideanSpace ℝ (Fin (robustAvoidDim 1 2))),
      (robustAvoidanceMPN fEgo Ue Uo Ae be Ao bo).IsQPN ∧
      xStar ∈ (robustAvoidanceMPN fEgo Ue Uo Ae be Ao bo).equilibriumSet
        (isAcyclic_robustAvoidanceMPN fEgo Ue Uo Ae be Ao bo) ∧
      0 < epsCoord 0 xStar ∧
      (egoPolyhedron Ae be (peCoord xStar) (ueCoord xStar)).Nonempty ∧
      (obsPolyhedron (Ao 0) (bo 0) (poCoord 0 xStar) (uoCoord 0 xStar)).Nonempty ∧
      Disjoint (egoPolyhedron Ae be (peCoord xStar) (ueCoord xStar))
        (obsPolyhedron (Ao 0) (bo 0) (poCoord 0 xStar) (uoCoord 0 xStar)) := by
  let fEgo : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun z ↦ (1 / 2 : ℝ) * (z.2 0 - 1) ^ 2 + (1 / 2 : ℝ) * (z.2 1) ^ 2
  let Ae : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of ![![1, 0], ![-1, 0], ![0, 1], ![0, -1]]
  let be : Fin 4 → ℝ := fun _ ↦ 1
  let boxQP : QuadraticProgram 2 4 := { Q := 0, q := 0, A := Ae, b := be, decisionIndices := ∅ }
  let box := boxQP.feasibleSet; let Ao := fun _ : Fin 1 ↦ Ae; let bo := fun _ : Fin 1 ↦ be
  let xStar : EuclideanSpace ℝ (Fin (robustAvoidDim 1 2)) :=
    WithLp.toLp 2 ![-5, 0, 1, 0, 0, 0, -1, 0, 5 / 2, 0, 1 / 2]
  have hx_pe : peCoord xStar = WithLp.toLp 2 ![-5, 0] := by ext c; fin_cases c <;> rfl
  have hx_ue : ueCoord xStar = WithLp.toLp 2 ![1, 0] := by ext c; fin_cases c <;> rfl
  have hx_po : poCoord 0 xStar = WithLp.toLp 2 ![0, 0] := by ext c; fin_cases c <;> rfl
  have hx_uo : uoCoord 0 xStar = WithLp.toLp 2 ![-1, 0] := by ext c; fin_cases c <;> rfl
  have hx_q : qCoord 0 xStar = WithLp.toLp 2 ![5 / 2, 0] := by ext c; fin_cases c <;> rfl
  have hx_eps : epsCoord 0 xStar = 1 / 2 := rfl
  have hAe_eval : ∀ v : EuclideanSpace ℝ (Fin 2),
      Ae.mulVec v.ofLp 0 = v 0 ∧ Ae.mulVec v.ofLp 1 = -v 0 ∧
      Ae.mulVec v.ofLp 2 = v 1 ∧ Ae.mulVec v.ofLp 3 = -v 1 := fun v ↦ by
    simp [Ae, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hf_quad : IsQuadraticFunc
      (fun z : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ↦ fEgo z.ofLp) := by
    let L (c : Fin 2) : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun z ↦ z.ofLp.2 c, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have h0 := IsQuadraticFunc.smul (1 / 2 : ℝ)
      (isQuadraticFunc_norm_sq_comp ((L 0).toContinuousAffineMap - ContinuousAffineMap.const ℝ _ 1))
    have h1 := IsQuadraticFunc.smul (1 / 2 : ℝ)
      (isQuadraticFunc_norm_sq_comp (L 1).toContinuousAffineMap)
    convert h0.add h1 using 1; ext z; simp [fEgo, L, Real.norm_eq_abs, sq_abs]
  have hf_conv : ∀ pe : EuclideanSpace ℝ (Fin 2),
      ConvexOn ℝ Set.univ (fun ue ↦ fEgo (pe, ue)) := fun _ ↦ by
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    simp only [fEgo, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hb_eq : b = 1 - a := by linarith
    subst hb_eq; nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u 0 - v 0)),
      mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u 1 - v 1))]
  have hqpn : (robustAvoidanceMPN fEgo box (fun _ ↦ box) Ae be Ao bo).IsQPN :=
    isQPN_robustAvoidanceMPN fEgo box (fun _ ↦ box) Ae be Ao bo hf_quad hf_conv
      boxQP.isMixedPolyhedron_feasibleSet (fun _ ↦ boxQP.isMixedPolyhedron_feasibleSet)
  let Mnet := robustAvoidanceMPN fEgo box (fun _ ↦ box) Ae be Ao bo
  let hacyc := isAcyclic_robustAvoidanceMPN fEgo box (fun _ ↦ box) Ae be Ao bo
  have hx_leaf_sol : xStar ∈ Mnet.solutionGraph hacyc (robustAvoidLeafNode 0) := by
    rw [leaf_solGraph_unfold, mem_subvectorSolGraph_iff]
    refine ⟨?_, 1, zero_lt_one, fun x _ hy_feas ↦ ?_⟩
    · rw [robustAvoidanceMPN_nodes_leaf]
      simp only [mem_ofPred_eq, hx_pe, hx_ue, hx_po, hx_uo, hx_q, hx_eps, Ao, bo]
      refine ⟨fun r ↦ ?_, fun r ↦ ?_⟩ <;> fin_cases r <;>
        norm_num [Ae, be, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · obtain ⟨hc_pe, hc_ue, hc_po, hc_uo, _, hc_eps⟩ := coord_recombine_leaf 0 x xStar
      rw [robustAvoidanceMPN_nodes_leaf] at hy_feas ⊢
      have he0 := hy_feas.1 0; have ho1 := hy_feas.2 1
      rw [(hAe_eval _).1] at he0; simp only [Ao, (hAe_eval _).2.1, bo] at ho1
      simp only [hc_pe, hc_ue, hc_po, hc_uo, hc_eps, hx_pe, hx_ue, hx_po, hx_uo, hx_eps,
        be, PiLp.add_apply, Matrix.cons_val_zero] at he0 ho1 ⊢
      linarith
  have hx_adv_sol : xStar ∈ Mnet.solutionGraph hacyc (robustAvoidAdvNode 0) := by
    rw [Mnet.solutionGraph_eq_nodeSolGraphStep hacyc (robustAvoidAdvNode 0),
      MPN.nodeSolGraphStep_def, mem_subvectorSolGraph_iff]
    refine ⟨MPN.mem_nodeFeasibleSet_iff.mpr ⟨?_, fun j hj ↦ ?_⟩, 1, zero_lt_one,
      fun x _ hy_nf ↦ ?_⟩
    · rw [robustAvoidanceMPN_nodes_adv]
      simp only [mem_ofPred_eq, hx_uo, box, boxQP, QuadraticProgram.mem_feasibleSet_iff]
      intro r; fin_cases r <;> simp [Ae, be, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · rcases robustAvoidanceMPN_adj_iff.mp hj with ⟨h0, _⟩ | ⟨k, _, rfl⟩
      · simp [robustAvoidAdvNode] at h0
      · obtain rfl := Subsingleton.elim k 0; exact hx_leaf_sol
    · rw [← Mnet.recombine_def] at hy_nf ⊢
      obtain ⟨hy_adv_feas, hy_children⟩ := MPN.mem_nodeFeasibleSet_iff.mp hy_nf
      let y := Mnet.recombine (robustAvoidAdvNode 0) x xStar
      have hy_leaf_feas : y ∈ (Mnet.nodes (robustAvoidLeafNode 0)).feasibleSet :=
        (Mnet.isSolutionGraphFamily_solutionGraph hacyc).subset_feasibleSet (robustAvoidLeafNode 0)
          (hy_children (robustAvoidLeafNode 0) (Or.inr ⟨0, rfl, rfl⟩))
      rw [robustAvoidanceMPN_nodes_adv] at hy_adv_feas ⊢
      rw [robustAvoidanceMPN_nodes_leaf] at hy_leaf_feas
      have huo0 : 0 ≤ Ae.mulVec (uoCoord 0 y).ofLp 0 + be 0 :=
        QuadraticProgram.mem_feasibleSet_iff.mp hy_adv_feas 0
      have he0 := hy_leaf_feas.1 0; have ho1 := hy_leaf_feas.2 1
      rw [(hAe_eval _).1] at huo0 he0; simp only [Ao, (hAe_eval _).2.1, bo] at ho1
      simp only [y, Mnet, peCoord_recombine_robustAvoidanceMPN,
        ueCoord_recombine_adv_robustAvoidanceMPN, poCoord_recombine_robustAvoidanceMPN,
        hx_pe, hx_ue, hx_po, hx_eps, be, PiLp.add_apply, Matrix.cons_val_zero] at huo0 he0 ho1 ⊢
      linarith
  have hx_zero_sol : xStar ∈ Mnet.solutionGraph hacyc 0 := by
    rw [Mnet.solutionGraph_eq_nodeSolGraphStep hacyc 0, MPN.nodeSolGraphStep_def,
      mem_subvectorSolGraph_iff]
    refine ⟨MPN.mem_nodeFeasibleSet_iff.mpr ⟨?_, fun j hj ↦ ?_⟩, 1, zero_lt_one, fun x _ _ ↦ ?_⟩
    · rw [robustAvoidanceMPN_nodes_zero]; refine ⟨fun k ↦ ?_, ?_⟩
      · obtain rfl := Subsingleton.elim k 0; linarith [hx_eps]
      · simp only [hx_ue, box, boxQP, QuadraticProgram.mem_feasibleSet_iff]
        intro r; fin_cases r <;> simp [Ae, be, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · rcases robustAvoidanceMPN_adj_iff.mp hj with ⟨_, k, rfl⟩ | ⟨_, hk, _⟩
      · obtain rfl := Subsingleton.elim k 0; exact hx_adv_sol
      · simp [robustAvoidAdvNode] at hk
    · rw [robustAvoidanceMPN_nodes_zero]
      simp only [fEgo, hx_ue, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [sq_nonneg (ueCoord (recombineByIndices (Mnet.descendantDecisionIndices 0) x xStar)
          0 - 1),
        sq_nonneg (ueCoord (recombineByIndices (Mnet.descendantDecisionIndices 0) x xStar) 1)]
  have hx_eq : xStar ∈ Mnet.equilibriumSet hacyc := MPN.mem_equilibriumSet_iff.mpr fun i ↦ by
    rcases robustAvoidNode_cases i with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact hx_zero_sol
    · obtain rfl := Subsingleton.elim k 0; exact hx_adv_sol
    · obtain rfl := Subsingleton.elim k 0; exact hx_leaf_sol
  have heps_pos : 0 < epsCoord 0 xStar := by linarith [hx_eps]
  have hdisj := (epsCoord_pos_iff_disjoint_of_mem_equilibriumSet fEgo box (fun _ ↦ box)
    Ae be Ao bo 0 hx_eq).mp heps_pos
  have hego_ne : (egoPolyhedron Ae be (peCoord xStar) (ueCoord xStar)).Nonempty :=
    ⟨-(peCoord xStar + ueCoord xStar), mem_egoPolyhedron_iff.mpr fun r ↦ by
      fin_cases r <;> simp [Ae, be, Matrix.mulVec, dotProduct]⟩
  have hobs_ne : (obsPolyhedron (Ao 0) (bo 0) (poCoord 0 xStar) (uoCoord 0 xStar)).Nonempty :=
    ⟨-(poCoord 0 xStar + uoCoord 0 xStar), mem_obsPolyhedron_iff.mpr fun r ↦ by
      fin_cases r <;> simp [Ao, bo, Ae, be, Matrix.mulVec, dotProduct]⟩
  exact ⟨fEgo, box, fun _ ↦ box, Ae, be, Ao, bo, xStar, hqpn, hx_eq, heps_pos,
    hego_ne, hobs_ne, hdisj⟩

end Papers.arxiv_2404_03767
