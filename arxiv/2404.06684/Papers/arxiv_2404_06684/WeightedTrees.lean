module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Doust, Anthony Weston, "Beyond trees:
   the metric geometry of subsets of weighted Hamming cubes", arXiv:2404.06684 (v2),
   https://arxiv.org/abs/2404.06684, DOI: https://doi.org/10.1007/s00010-025-01254-6. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_06684.Defs
public import Papers.arxiv_2404_06684.Background
public import Papers.arxiv_2404_06684.HammingDeterminants
public import Papers.arxiv_2404_06684.PolygonalEqualities
public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import PaperLib.Combinatorics.WeightedGraph.Metric
public import PaperLib.Geometry.Metric.TreeMetric.Basic

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Weighted Metric Trees: Isometric Cube Embeddings, Matrix Invariants, and $1$-Gap

This module formalizes all weighted metric tree results in Ian Doust and Anthony Weston, *Beyond
trees: the metric geometry of subsets of weighted Hamming cubes*, `arXiv:2404.06684v2`, proved
under standard Lean axioms on canonical `SimpleGraph.WeightedMetric`:

1. **Undirected edge weights and rooted bijections**: `edgeWeightSym2`, `rootedEdgeEquiv`,
   `treeEdgeWeights`, and sum/product transfers to `T.edgeFinset`.
2. **Canonical isometric cube embedding**: `treeCubeEmbed`, exact `Isometry` into
   `PiLp 1 (fun _ : Fin n ↦ ℝ)` inside `weightedHammingCube`, unit determinant of
   `unweightedRowMatrix` via topological depth sorting (`Tuple.sort`), and `AffineIndependent ℝ`.
3. **Tree invariants**: strict `1`-negative type, Bapat–Kirkland–Neumann determinant
   (`\label{det-w-tree}`) and unweighted Graham–Pollak corollary, quadratic `M`-constant, inverse
   distance matrix all-ones pairing, and cofactor sum.
4. **Doust–Weston `1`-negative type gap (`\label{1-gap}`)**:
   `Γ_1(T) = (∑ e ∈ T.edgeFinset, w(e)⁻¹)⁻¹` via sector sums, Cauchy–Schwarz, and alternating
   sharpness vector.
5. **Cube volume and integrality**: `cubeBoxVolume`, `cubeTotalFaceVolume`, integrality of
   `(∏ w_k) / Γ_1(T)` for integer weights, and the face-volume ratio identity.
6. **Non-degenerate witness**: verification of all invariants on `pathGraph 3`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2404.06684v2`):
* Introductory tree invariants and cube embedding (`main.tex` lines 161, 170–178, 192).
* Strict `1`-negative type, `1`-gap `\label{1-gap}`, and `\label{det-w-tree}` (`main.tex` lines
  278–295, 528–534).
* Quadratic `M`-constant (`main.tex` lines 789–791) and volume/integrality (`main.tex` lines
  1246–1251).
-/

public section

namespace Papers.arxiv_2404_06684

open scoped ENNReal InnerProductSpace Matrix

/-- Scoped `Fintype` instance on `G.WeightedMetric w hG hw` induced by `G.toWeightedMetric`. -/
scoped instance instFintypeWeightedMetric {V : Type*} [Fintype V] {G : SimpleGraph V}
    {w : V → V → ℝ} {hG : G.Connected} {hw : G.IsPosEdgeWeight w} :
    Fintype (G.WeightedMetric w hG hw) :=
  Fintype.ofEquiv V (G.toWeightedMetric w hG hw)

/-- Scoped `DecidableEq` instance on `G.WeightedMetric w hG hw` induced by `G.toWeightedMetric`. -/
scoped instance instDecidableEqWeightedMetric {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {w : V → V → ℝ} {hG : G.Connected} {hw : G.IsPosEdgeWeight w} :
    DecidableEq (G.WeightedMetric w hG hw) :=
  (G.toWeightedMetric w hG hw).symm.decidableEq

/-! ### 1. Undirected Edge Weights and Rooted Tree Bijections -/

/-- The undirected edge weight function on `Sym2 V` induced by a symmetric positive edge weight
`w : V → V → ℝ` on a simple graph `T`. -/
def edgeWeightSym2 {V : Type*} {T : SimpleGraph V} (w : V → V → ℝ)
    (hw : T.IsPosEdgeWeight w) : Sym2 V → ℝ :=
  Sym2.lift ⟨w, hw.symm⟩

theorem edgeWeightSym2_def {V : Type*} {T : SimpleGraph V} (w : V → V → ℝ)
    (hw : T.IsPosEdgeWeight w) : edgeWeightSym2 w hw = Sym2.lift ⟨w, hw.symm⟩ := by rfl

@[simp, grind =]
theorem edgeWeightSym2_mk {V : Type*} {T : SimpleGraph V} (w : V → V → ℝ)
    (hw : T.IsPosEdgeWeight w) (u v : V) :
    edgeWeightSym2 w hw s(u, v) = w u v := by rfl

/-- Positivity of `edgeWeightSym2 w hw` on edges of `T`. -/
theorem edgeWeightSym2_pos {V : Type*} {T : SimpleGraph V} {w : V → V → ℝ}
    (hw : T.IsPosEdgeWeight w) {edge : Sym2 V} (hedge : edge ∈ T.edgeSet) :
    0 < edgeWeightSym2 w hw edge := by
  induction edge using Sym2.ind with | _ u v => exact hw.pos (T.mem_edgeSet.mp hedge)

/-- Positivity of `edgeWeightSym2 w hw` on `T.edgeFinset`. -/
theorem edgeWeightSym2_pos_of_mem_edgeFinset {V : Type*} {T : SimpleGraph V} [Fintype T.edgeSet]
    {w : V → V → ℝ} (hw : T.IsPosEdgeWeight w) {edge : Sym2 V} (hedge : edge ∈ T.edgeFinset) :
    0 < edgeWeightSym2 w hw edge :=
  edgeWeightSym2_pos hw (T.mem_edgeFinset.mp hedge)

/-- Nonzeroness of `edgeWeightSym2 w hw` on `T.edgeFinset`. -/
theorem edgeWeightSym2_ne_zero_of_mem_edgeFinset {V : Type*} {T : SimpleGraph V}
    [Fintype T.edgeSet] {w : V → V → ℝ} (hw : T.IsPosEdgeWeight w) {edge : Sym2 V}
    (hedge : edge ∈ T.edgeFinset) : edgeWeightSym2 w hw edge ≠ 0 :=
  (edgeWeightSym2_pos_of_mem_edgeFinset hw hedge).ne'

/-- Nonnegativity of `edgeWeightSym2 w hw` on `T.edgeFinset`. -/
theorem edgeWeightSym2_nonneg_of_mem_edgeFinset {V : Type*} {T : SimpleGraph V}
    [Fintype T.edgeSet] {w : V → V → ℝ} (hw : T.IsPosEdgeWeight w) {edge : Sym2 V}
    (hedge : edge ∈ T.edgeFinset) : 0 ≤ edgeWeightSym2 w hw edge :=
  (edgeWeightSym2_pos_of_mem_edgeFinset hw hedge).le

private lemma edgeWeightSym2_const_one {V : Type*} {T : SimpleGraph V} [Fintype T.edgeSet] :
    ∀ edge ∈ T.edgeFinset,
      edgeWeightSym2 (fun _ _ ↦ (1 : ℝ)) (T.isPosEdgeWeight_const one_pos) edge = 1 := by
  intro edge _; induction edge using Sym2.ind with | _ _ _ => rfl

/-- Canonical bijection between non-root vertices `{u : V // u ≠ v₀}` of a rooted tree `(T, v₀)`
and `T.edgeFinset`, sending `u` to `s(treeParent v₀ u, u)`. -/
noncomputable def rootedEdgeEquiv {V : Type*} {T : SimpleGraph V} [Fintype T.edgeSet]
    (hT : T.IsTree) (v₀ : V) : {u : V // u ≠ v₀} ≃ T.edgeFinset :=
  Equiv.ofBijective
    (fun u ↦ ⟨s(hT.treeParent v₀ u.1, u.1), T.mem_edgeFinset.mpr (hT.adj_treeParent u.2)⟩)
    ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ h ↦ by
      have heq : s(hT.treeParent v₀ u, u) = s(hT.treeParent v₀ v, v) := congrArg Subtype.val h
      rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨h1, h2⟩
      · rfl
      · have := hT.vertexLength_treeParent_add_one hu
        have := hT.vertexLength_treeParent_add_one hv
        rw [h1] at *; rw [← h2] at *; omega,
     fun ⟨edge, hedge⟩ ↦ by
      induction edge using Sym2.ind with
      | _ x y =>
        rcases (hT.adj_iff_isChild_or_isChild (o := v₀)).mp (T.mem_edgeSet.mp
          (T.mem_edgeFinset.mp hedge)) with hxy | hyx
        · exact ⟨⟨y, hxy.ne_root⟩, Subtype.ext (by simp [hT.isAncestor_treeParent_of_isChild hxy])⟩
        · exact ⟨⟨x, hyx.ne_root⟩, Subtype.ext (by
            simp [hT.isAncestor_treeParent_of_isChild hyx, Sym2.eq_swap])⟩⟩

theorem rootedEdgeEquiv_def {V : Type*} {T : SimpleGraph V} [Fintype T.edgeSet]
    (hT : T.IsTree) (v₀ : V) (u : {u : V // u ≠ v₀}) :
    (rootedEdgeEquiv hT v₀ u).1 = s(hT.treeParent v₀ u.1, u.1) := by rfl

@[simp, grind =]
theorem val_rootedEdgeEquiv_apply {V : Type*} {T : SimpleGraph V} [Fintype T.edgeSet]
    (hT : T.IsTree) (v₀ : V) (u : {u : V // u ≠ v₀}) :
    (rootedEdgeEquiv hT v₀ u).1 = s(hT.treeParent v₀ u.1, u.1) := by rfl

/-- Cardinality of `T.edgeFinset` equals `n` when `Fintype.card V = n + 1`. -/
theorem card_edgeFinset_of_card_eq_succ {V : Type*} [Fintype V] {T : SimpleGraph V}
    [Fintype T.edgeSet] (hT : T.IsTree) {n : ℕ} (hcard : Fintype.card V = n + 1) :
    T.edgeFinset.card = n := by
  have := hT.card_edgeFinset; omega

/-- Existence of a bijection `Fin n ≃ {u : V // u ≠ v₀}` whenever `Fintype.card V = n + 1`. -/
theorem exists_nonRootEquiv_of_card_eq_succ {V : Type*} [Fintype V]
    {n : ℕ} (hcard : Fintype.card V = n + 1) (v₀ : V) :
    Nonempty (Fin n ≃ {u : V // u ≠ v₀}) := by
  classical
  exact ⟨(Fintype.equivFinOfCardEq (by simp [Fintype.card_subtype_compl, hcard])).symm⟩

/-- Existence of a bijection `Fin n ≃ T.edgeFinset` whenever `Fintype.card V = n + 1`. -/
theorem exists_edgeEquiv_of_card_eq_succ {V : Type*} [Fintype V] {T : SimpleGraph V}
    [Fintype T.edgeSet] (hT : T.IsTree) {n : ℕ} (hcard : Fintype.card V = n + 1) :
    Nonempty (Fin n ≃ T.edgeFinset) :=
  ⟨(Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe]; exact card_edgeFinset_of_card_eq_succ hT hcard)).symm⟩

/-- Rooted edge-weight vector `Fin n → ℝ` induced by `e : Fin n ≃ {u : V // u ≠ v₀}`. -/
noncomputable def treeEdgeWeights {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (v₀ : V)
    (w : V → V → ℝ) {n : ℕ} (e : Fin n ≃ {u : V // u ≠ v₀}) : Fin n → ℝ :=
  fun k ↦ w (hT.treeParent v₀ (e k).1) (e k).1

theorem treeEdgeWeights_def {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (v₀ : V)
    (w : V → V → ℝ) {n : ℕ} (e : Fin n ≃ {u : V // u ≠ v₀}) :
    treeEdgeWeights hT v₀ w e = fun k ↦ w (hT.treeParent v₀ (e k).1) (e k).1 := by rfl

@[simp, grind =]
theorem treeEdgeWeights_apply {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (v₀ : V)
    (w : V → V → ℝ) {n : ℕ} (e : Fin n ≃ {u : V // u ≠ v₀}) (k : Fin n) :
    treeEdgeWeights hT v₀ w e k = w (hT.treeParent v₀ (e k).1) (e k).1 := by rfl

/-- The rooted edge-weight vector `treeEdgeWeights hT v₀ w e` is strictly positive. -/
theorem isPosWeight_treeEdgeWeights {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (v₀ : V)
    {w : V → V → ℝ} (hw : T.IsPosEdgeWeight w) {n : ℕ} (e : Fin n ≃ {u : V // u ≠ v₀}) :
    IsPosWeight (treeEdgeWeights hT v₀ w e) :=
  isPosWeight_iff.mpr fun k ↦ hw.pos (hT.adj_treeParent (e k).2)

/-- Product of `treeEdgeWeights` equals the product of `edgeWeightSym2` over `T.edgeFinset`. -/
theorem prod_treeEdgeWeights_eq_prod_edgeFinset {V : Type*} {T : SimpleGraph V}
    [Fintype T.edgeSet] (hT : T.IsTree) (v₀ : V) {w : V → V → ℝ} (hw : T.IsPosEdgeWeight w)
    {n : ℕ} (e : Fin n ≃ {u : V // u ≠ v₀}) :
    ∏ k : Fin n, treeEdgeWeights hT v₀ w e k =
      ∏ edge ∈ T.edgeFinset, edgeWeightSym2 w hw edge := by
  rw [← Finset.prod_coe_sort T.edgeFinset (edgeWeightSym2 w hw),
    ← (e.trans (rootedEdgeEquiv hT v₀)).prod_comp (fun x : T.edgeFinset ↦ edgeWeightSym2 w hw x.1)]
  exact Finset.prod_congr rfl fun k _ ↦ by simp

/-- Sum of `treeEdgeWeights` equals the sum of `edgeWeightSym2` over `T.edgeFinset`. -/
theorem sum_treeEdgeWeights_eq_sum_edgeFinset {V : Type*} {T : SimpleGraph V}
    [Fintype T.edgeSet] (hT : T.IsTree) (v₀ : V) {w : V → V → ℝ} (hw : T.IsPosEdgeWeight w)
    {n : ℕ} (e : Fin n ≃ {u : V // u ≠ v₀}) :
    ∑ k : Fin n, treeEdgeWeights hT v₀ w e k =
      ∑ edge ∈ T.edgeFinset, edgeWeightSym2 w hw edge := by
  rw [← Finset.sum_coe_sort T.edgeFinset (edgeWeightSym2 w hw),
    ← (e.trans (rootedEdgeEquiv hT v₀)).sum_comp (fun x : T.edgeFinset ↦ edgeWeightSym2 w hw x.1)]
  exact Finset.sum_congr rfl fun k _ ↦ by simp

/-- Sum of inverse `treeEdgeWeights` equals the sum of inverse `edgeWeightSym2` over
`T.edgeFinset`. -/
theorem sum_inv_treeEdgeWeights_eq_sum_inv_edgeFinset {V : Type*} {T : SimpleGraph V}
    [Fintype T.edgeSet] (hT : T.IsTree) (v₀ : V) {w : V → V → ℝ} (hw : T.IsPosEdgeWeight w)
    {n : ℕ} (e : Fin n ≃ {u : V // u ≠ v₀}) :
    ∑ k : Fin n, (treeEdgeWeights hT v₀ w e k)⁻¹ =
      ∑ edge ∈ T.edgeFinset, (edgeWeightSym2 w hw edge)⁻¹ := by
  rw [← Finset.sum_coe_sort T.edgeFinset (fun edge ↦ (edgeWeightSym2 w hw edge)⁻¹),
    ← (e.trans (rootedEdgeEquiv hT v₀)).sum_comp
      (fun x : T.edgeFinset ↦ (edgeWeightSym2 w hw x.1)⁻¹)]
  exact Finset.sum_congr rfl fun k _ ↦ by simp

/-! ### 2. Canonical Isometric Embedding of a Weighted Tree into `weightedHammingCube` -/

/-- Canonical embedding of a finite weighted metric tree `T.WeightedMetric w hT.connected hw`
into `(ℝ^n, ‖·‖₁)` inside `weightedHammingCube (treeEdgeWeights hT v₀ w e)`, mapping each
vertex `x` to the weighted indicator of its non-root ancestors relative to root `v₀`. -/
noncomputable def treeCubeEmbed {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (v₀ : V)
    (w : V → V → ℝ) (hw : T.IsPosEdgeWeight w) {n : ℕ} (e : Fin n ≃ {u : V // u ≠ v₀}) :
    T.WeightedMetric w hT.connected hw → PiLp 1 (fun _ : Fin n ↦ ℝ) := by
  classical
  exact fun x ↦ WithLp.toLp 1 (fun k ↦
    if hT.IsAncestor v₀ (e k).1 x.val then treeEdgeWeights hT v₀ w e k else 0)

theorem treeCubeEmbed_def {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (v₀ : V)
    (w : V → V → ℝ) (hw : T.IsPosEdgeWeight w) {n : ℕ} (e : Fin n ≃ {u : V // u ≠ v₀})
    (x : T.WeightedMetric w hT.connected hw) (k : Fin n) :
    treeCubeEmbed hT v₀ w hw e x k =
      @ite ℝ (hT.IsAncestor v₀ (e k).1 x.val) (Classical.dec _)
        (treeEdgeWeights hT v₀ w e k) 0 := by rfl

@[simp, grind =]
theorem treeCubeEmbed_apply_of_isAncestor {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (v₀ : V) (w : V → V → ℝ) (hw : T.IsPosEdgeWeight w) {n : ℕ} (e : Fin n ≃ {u : V // u ≠ v₀})
    (x : T.WeightedMetric w hT.connected hw) {k : Fin n} (hk : hT.IsAncestor v₀ (e k).1 x.val) :
    treeCubeEmbed hT v₀ w hw e x k = treeEdgeWeights hT v₀ w e k := by
  simp [treeCubeEmbed_def, hk]

@[simp, grind =]
theorem treeCubeEmbed_apply_of_not_isAncestor {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (v₀ : V) (w : V → V → ℝ) (hw : T.IsPosEdgeWeight w) {n : ℕ} (e : Fin n ≃ {u : V // u ≠ v₀})
    (x : T.WeightedMetric w hT.connected hw) {k : Fin n}
    (hk : ¬ hT.IsAncestor v₀ (e k).1 x.val) :
    treeCubeEmbed hT v₀ w hw e x k = 0 := by
  simp [treeCubeEmbed_def, hk]

theorem treeCubeEmbed_apply {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (v₀ : V)
    (w : V → V → ℝ) (hw : T.IsPosEdgeWeight w) {n : ℕ} (e : Fin n ≃ {u : V // u ≠ v₀})
    (x : T.WeightedMetric w hT.connected hw)
    [DecidablePred (fun k ↦ hT.IsAncestor v₀ (e k).1 x.val)] (k : Fin n) :
    treeCubeEmbed hT v₀ w hw e x k =
      if hT.IsAncestor v₀ (e k).1 x.val then treeEdgeWeights hT v₀ w e k else 0 := by
  by_cases hk : hT.IsAncestor v₀ (e k).1 x.val <;> simp [hk]

/-- Every vertex image under `treeCubeEmbed` belongs to `weightedHammingCube`. -/
theorem treeCubeEmbed_mem_weightedHammingCube {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (v₀ : V) (w : V → V → ℝ) (hw : T.IsPosEdgeWeight w) {n : ℕ}
    (e : Fin n ≃ {u : V // u ≠ v₀}) (x : T.WeightedMetric w hT.connected hw) :
    treeCubeEmbed hT v₀ w hw e x ∈ weightedHammingCube (treeEdgeWeights hT v₀ w e) := by
  rw [mem_weightedHammingCube]; intro k
  by_cases hk : hT.IsAncestor v₀ (e k).1 x.val
  · exact Or.inr (treeCubeEmbed_apply_of_isAncestor hT v₀ w hw e x hk)
  · exact Or.inl (treeCubeEmbed_apply_of_not_isAncestor hT v₀ w hw e x hk)

/-- The root vertex `v₀` maps to the origin `0` under `treeCubeEmbed`. -/
@[simp]
theorem treeCubeEmbed_root {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (v₀ : V)
    (w : V → V → ℝ) (hw : T.IsPosEdgeWeight w) {n : ℕ} (e : Fin n ≃ {u : V // u ≠ v₀}) :
    treeCubeEmbed hT v₀ w hw e (T.toWeightedMetric w hT.connected hw v₀) = 0 := by
  ext k
  have hnot : ¬ hT.IsAncestor v₀ (e k).1 (T.toWeightedMetric w hT.connected hw v₀).val :=
    fun h ↦ (e k).2 (hT.isAncestor_root_iff.mp (by simpa using h))
  rw [treeCubeEmbed_apply_of_not_isAncestor hT v₀ w hw e _ hnot, PiLp.zero_apply]

private noncomputable def vertexFinEquiv {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (v₀ : V)
    {w : V → V → ℝ} (hw : T.IsPosEdgeWeight w) {n : ℕ} (e : Fin n ≃ {u : V // u ≠ v₀}) :
    Fin (n + 1) ≃ T.WeightedMetric w hT.connected hw where
  toFun := Fin.cons (T.toWeightedMetric w hT.connected hw v₀)
    (fun i ↦ T.toWeightedMetric w hT.connected hw (e i).1)
  invFun := fun x ↦ by
    classical
    exact if hx : x.val = v₀ then 0 else (e.symm ⟨x.val, hx⟩).succ
  left_inv := fun i ↦ by
    classical
    refine Fin.cases (by simp) (fun j ↦ by simp [(e j).2]) i
  right_inv := fun x ↦ by
    classical
    refine SimpleGraph.WeightedMetric.ext ?_
    dsimp only
    split_ifs with hx
    · simp only [Fin.cons_zero, SimpleGraph.toWeightedMetric_val, hx]
    · simp only [Fin.cons_succ, SimpleGraph.toWeightedMetric_val, Equiv.apply_symm_apply]

private lemma treeCubeEmbed_cons_eq {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (v₀ : V)
    (w : V → V → ℝ) (hw : T.IsPosEdgeWeight w) {n : ℕ} (e : Fin n ≃ {u : V // u ≠ v₀}) :
    treeCubeEmbed hT v₀ w hw e ∘ vertexFinEquiv hT v₀ hw e =
      Fin.cons (0 : PiLp 1 (fun _ : Fin n ↦ ℝ))
        (fun i ↦ treeCubeEmbed hT v₀ w hw e (T.toWeightedMetric w hT.connected hw (e i).1)) := by
  ext i k; refine Fin.cases ?_ (fun j ↦ rfl) i; simp [vertexFinEquiv]

private lemma sum_nonroot_eq_sum_erase {V : Type*} [Fintype V] [DecidableEq V] (v₀ : V)
    (f : V → ℝ) :
    (∑ x : {v : V // v ≠ v₀}, f x.1) = ∑ x ∈ (Finset.univ : Finset V).erase v₀, f x :=
  (Finset.sum_subtype ((Finset.univ : Finset V).erase v₀)
    (fun x ↦ Finset.mem_erase.trans (and_iff_left (Finset.mem_univ x))) f).symm

private lemma uniquePath_weight_eq_sum_nonroot_ancestors {V : Type*} [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (v₀ : V) (w : V → V → ℝ) :
    ∀ (k : ℕ) (v : V), T.vertexLength v₀ v = k →
      (hT.uniquePath v₀ v).weight w =
        ∑ x ∈ (hT.ancestorFinset v₀ v).erase v₀, w (hT.treeParent v₀ x) x := by
  intro k
  induction k with
  | zero => intro v hv; rw [hT.vertexLength_eq_zero_iff.mp hv]; simp
  | succ k ih =>
    intro v hv
    have hvne : v ≠ v₀ := fun h ↦ by rw [h, SimpleGraph.vertexLength_self] at hv; omega
    let p := hT.treeParent v₀ v
    have hchild : hT.IsChild v₀ p v := hT.isChild_treeParent hvne
    have hlen_p : T.vertexLength v₀ p = k := by
      have := hT.vertexLength_treeParent_add_one hvne; dsimp only [p] at *; omega
    have hconcat : hT.uniquePath v₀ v = (hT.uniquePath v₀ p).concat hchild.adj :=
      hT.isAcyclic.path_concat (hT.uniquePath_isPath v₀ p) (hT.uniquePath_isPath v₀ v)
        hchild.adj hchild.isAncestor
    have heq_anc : (hT.ancestorFinset v₀ v).erase v₀ =
        insert v ((hT.ancestorFinset v₀ p).erase v₀) := by
      ext x; simp only [Finset.mem_erase, hT.mem_ancestorFinset_iff, Finset.mem_insert,
        hT.isAncestor_iff_eq_or_isAncestor_treeParent (u := x) hvne]
      by_cases hx : x = v <;> simp [hx, hvne, p]
    have hv_not_mem : v ∉ (hT.ancestorFinset v₀ p).erase v₀ := fun hmem ↦ by
      have := hT.vertexLength_le_of_isAncestor
        (hT.mem_ancestorFinset_iff.mp (Finset.mem_of_mem_erase hmem))
      omega
    rw [hconcat, SimpleGraph.Walk.weight_concat, ih p hlen_p, heq_anc,
      Finset.sum_insert hv_not_mem, add_comm]

private lemma weightedDist_root_eq_sum_nonroot_ancestors {V : Type*} [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (v₀ : V) {w : V → V → ℝ}
    (hw : T.IsPosEdgeWeight w) (v : V) :
    T.weightedDist w v₀ v =
      ∑ x ∈ (hT.ancestorFinset v₀ v).erase v₀, w (hT.treeParent v₀ x) x := by
  rw [hT.weightedDist_eq_uniquePath_weight (fun _ _ h ↦ hw.nonneg h) v₀ v]
  exact uniquePath_weight_eq_sum_nonroot_ancestors hT v₀ w (T.vertexLength v₀ v) v rfl

private lemma isAncestor_both_of_mem_uniquePath_tree {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {v₀ a u z : V} (ha : hT.IsAncestor v₀ a u)
    (hz : z ∈ (hT.uniquePath a u).support) :
    hT.IsAncestor v₀ a z ∧ hT.IsAncestor v₀ z u := by
  have hzu : hT.IsAncestor v₀ z u := by
    rw [hT.isAncestor_def, ← hT.uniquePath_append_of_mem_support ha]
    exact (SimpleGraph.Walk.mem_support_append_iff _ _).mpr (Or.inr hz)
  have hcat : ((hT.uniquePath v₀ a).append (hT.uniquePath a z)).IsPath := by
    have hfull : ((hT.uniquePath v₀ a).append
        ((hT.uniquePath a z).append (hT.uniquePath z u))).IsPath := by
      rw [hT.uniquePath_append_of_mem_support hz, hT.uniquePath_append_of_mem_support ha]
      exact hT.uniquePath_isPath v₀ u
    rw [SimpleGraph.Walk.append_assoc] at hfull; exact hfull.of_append_left
  rw [hT.isAncestor_def, ← hT.uniquePath_eq_of_isPath hcat]
  exact ⟨(SimpleGraph.Walk.mem_support_append_iff _ _).mpr
    (Or.inl (hT.uniquePath v₀ a).end_mem_support), hzu⟩

private lemma weightedDist_split_lca {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) (v₀ : V) {w : V → V → ℝ} (hw : T.IsPosEdgeWeight w) (u y : V) :
    ∃ z : V, hT.IsAncestor v₀ z u ∧ hT.IsAncestor v₀ z y ∧
      (hT.ancestorFinset v₀ u).erase v₀ ∩ (hT.ancestorFinset v₀ y).erase v₀ =
        (hT.ancestorFinset v₀ z).erase v₀ ∧
      T.weightedDist w u y = T.weightedDist w z u + T.weightedDist w z y := by
  let I : Finset V := hT.ancestorFinset v₀ u ∩ hT.ancestorFinset v₀ y
  obtain ⟨z, hzI, hz_max⟩ := I.exists_max_image (fun x ↦ T.dist v₀ x) ⟨v₀, Finset.mem_inter.mpr
    ⟨hT.mem_ancestorFinset_iff.mpr (hT.isAncestor_root v₀ u),
     hT.mem_ancestorFinset_iff.mpr (hT.isAncestor_root v₀ y)⟩⟩
  have hzu : hT.IsAncestor v₀ z u := hT.mem_ancestorFinset_iff.mp (Finset.mem_inter.mp hzI).1
  have hzy : hT.IsAncestor v₀ z y := hT.mem_ancestorFinset_iff.mp (Finset.mem_inter.mp hzI).2
  have hI_eq : I = hT.ancestorFinset v₀ z := by
    ext x; simp only [I, Finset.mem_inter, hT.mem_ancestorFinset_iff]
    refine ⟨fun ⟨hxu, hxy⟩ ↦ ?_,
      fun hxz ↦ ⟨hT.isAncestor_trans hxz hzu, hT.isAncestor_trans hxz hzy⟩⟩
    have hx_le := hz_max x (Finset.mem_inter.mpr
      ⟨hT.mem_ancestorFinset_iff.mpr hxu, hT.mem_ancestorFinset_iff.mpr hxy⟩)
    rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp
        (by rw [hT.uniquePath_append_of_mem_support hzu]; exact hxu) with hxz | hzx
    · exact hxz
    · have := hT.dist_add_dist_eq_of_mem_uniquePath_support hzx
      have := hT.isAncestor_iff_dist_add_dist_eq.mp hzu
      have := hT.isAncestor_iff_dist_add_dist_eq.mp hxu
      have hzx_eq : z = x := hT.connected.dist_eq_zero_iff.mp (by omega)
      subst hzx_eq; exact hT.isAncestor_refl v₀ z
  have hinter : (hT.ancestorFinset v₀ u).erase v₀ ∩ (hT.ancestorFinset v₀ y).erase v₀ =
      (hT.ancestorFinset v₀ z).erase v₀ := by
    ext x; have hmem := Finset.ext_iff.mp hI_eq x
    simp only [I, Finset.mem_inter, Finset.mem_erase] at hmem ⊢; tauto
  let p₁ := hT.uniquePath z u; let p₂ := hT.uniquePath z y
  have hdisj : p₁.reverse.support.Disjoint p₂.support.tail := fun x hx1 hx2 ↦ by
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hx1
    have hxz_ne : x ≠ z := fun hxe ↦ by
      have hnd : p₂.support.Nodup := (hT.uniquePath_isPath z y).support_nodup
      cases hq : p₂ with
      | nil => simp [hq] at hx2
      | cons _ _ =>
        have hnd' := hq ▸ hnd; rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd'
        rw [hq, SimpleGraph.Walk.support_cons, List.tail_cons] at hx2; exact hnd'.1 (hxe ▸ hx2)
    have hxz : hT.IsAncestor v₀ x z := (hT.mem_ancestorFinset_iff).mp (hI_eq ▸ Finset.mem_inter.mpr
      ⟨hT.mem_ancestorFinset_iff.mpr (isAncestor_both_of_mem_uniquePath_tree hT hzu hx1).2,
       hT.mem_ancestorFinset_iff.mpr (isAncestor_both_of_mem_uniquePath_tree hT hzy
         (List.mem_of_mem_tail hx2)).2⟩)
    exact hxz_ne (hT.isAncestor_antisymm hxz (isAncestor_both_of_mem_uniquePath_tree hT hzu hx1).1)
  have htail_path : p₂.tail.IsPath := by
    have hnd : p₂.support.Nodup := (hT.uniquePath_isPath z y).support_nodup
    cases hq : p₂ with
    | nil => exact SimpleGraph.Walk.IsPath.nil
    | cons _ _ =>
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_tail_of_not_nil _
        SimpleGraph.Walk.not_nil_cons]
      exact (hq ▸ hnd).tail
  have heq : p₁.reverse.append p₂ = hT.uniquePath u y := hT.uniquePath_eq_of_isPath
    ((SimpleGraph.Walk.isPath_append p₁.reverse p₂).mpr
      ⟨(hT.uniquePath_isPath z u).reverse, htail_path, hdisj⟩)
  refine ⟨z, hzu, hzy, hinter, ?_⟩
  rw [hT.weightedDist_eq_uniquePath_weight (fun _ _ h ↦ hw.nonneg h) u y,
    hT.weightedDist_eq_uniquePath_weight (fun _ _ h ↦ hw.nonneg h) z u,
    hT.weightedDist_eq_uniquePath_weight (fun _ _ h ↦ hw.nonneg h) z y,
    ← heq, SimpleGraph.Walk.weight_append, SimpleGraph.Walk.weight_reverse hw.symm]

private lemma weightedDist_eq_sum_sdiff {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) (v₀ : V) {w : V → V → ℝ} (hw : T.IsPosEdgeWeight w) {z a b : V}
    (hza : hT.IsAncestor v₀ z a)
    (hinter : (hT.ancestorFinset v₀ a).erase v₀ ∩ (hT.ancestorFinset v₀ b).erase v₀ =
      (hT.ancestorFinset v₀ z).erase v₀) :
    T.weightedDist w z a =
      ∑ x ∈ (hT.ancestorFinset v₀ a).erase v₀ \ (hT.ancestorFinset v₀ b).erase v₀,
        w (hT.treeParent v₀ x) x := by
  have hsub : (hT.ancestorFinset v₀ z).erase v₀ ⊆ (hT.ancestorFinset v₀ a).erase v₀ := fun x hx ↦
    Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, hT.mem_ancestorFinset_iff.mpr
      (hT.isAncestor_trans (hT.mem_ancestorFinset_iff.mp (Finset.mem_of_mem_erase hx)) hza)⟩
  have := hT.weightedDist_add_eq_of_mem_uniquePath (fun _ _ h ↦ hw.nonneg h) hza
  have := weightedDist_root_eq_sum_nonroot_ancestors hT v₀ hw a
  have := weightedDist_root_eq_sum_nonroot_ancestors hT v₀ hw z
  have := Finset.sum_sdiff hsub (f := fun x ↦ w (hT.treeParent v₀ x) x)
  rw [show (hT.ancestorFinset v₀ a).erase v₀ \ (hT.ancestorFinset v₀ b).erase v₀ =
      (hT.ancestorFinset v₀ a).erase v₀ \ (hT.ancestorFinset v₀ z).erase v₀ by
    rw [← hinter, Finset.sdiff_inter_self_left]]
  linarith

/-- Exact isometry: `treeCubeEmbed hT v₀ w hw e` embeds `T.WeightedMetric w hT.connected hw`
isometrically into `(ℝ^n, ‖·‖₁)` (with image in `weightedHammingCube (treeEdgeWeights ...)`). -/
theorem isometry_treeCubeEmbed {V : Type*} {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (v₀ : V) (w : V → V → ℝ) (hw : T.IsPosEdgeWeight w) {n : ℕ}
    (e : Fin n ≃ {u : V // u ≠ v₀}) :
    Isometry (treeCubeEmbed hT v₀ w hw e) := by
  classical
  let instFinSub : Fintype {v : V // v ≠ v₀} := Fintype.ofEquiv (Fin n) e
  let eqvV : Option {v : V // v ≠ v₀} ≃ V :=
    { toFun := fun o ↦ match o with | none => v₀ | some u => u.1
      invFun := fun v ↦ if h : v = v₀ then none else some ⟨v, h⟩
      left_inv := fun o ↦ by rcases o with _ | ⟨v, hv⟩ <;> [simp; simp [hv]]
      right_inv := fun v ↦ by by_cases h : v = v₀ <;> simp [h] }
  let _ : Fintype V := @Fintype.ofEquiv _ _ (@instFintypeOption _ instFinSub) eqvV
  refine Isometry.of_dist_eq fun u y ↦ ?_
  let wEdge : V → ℝ := fun x ↦ w (hT.treeParent v₀ x) x
  let anc : V → Finset V := fun v ↦ (hT.ancestorFinset v₀ v).erase v₀
  have hdist_L1 : dist (treeCubeEmbed hT v₀ w hw e u) (treeCubeEmbed hT v₀ w hw e y) =
      ∑ x ∈ anc u.val \ anc y.val, wEdge x + ∑ x ∈ anc y.val \ anc u.val, wEdge x := by
    rw [PiLp.dist_eq_of_L1]
    have he_term : ∀ k : Fin n,
        dist (treeCubeEmbed hT v₀ w hw e u k) (treeCubeEmbed hT v₀ w hw e y k) =
          if (e k).1 ∈ anc u.val \ anc y.val ∨ (e k).1 ∈ anc y.val \ anc u.val then
            wEdge (e k).1 else 0 := fun k ↦ by
      have hpos : 0 < wEdge (e k).1 := hw.pos (hT.adj_treeParent (e k).2)
      by_cases hu : hT.IsAncestor v₀ (e k).1 u.val <;>
        by_cases hy : hT.IsAncestor v₀ (e k).1 y.val
      · rw [treeCubeEmbed_apply_of_isAncestor hT v₀ w hw e u hu,
          treeCubeEmbed_apply_of_isAncestor hT v₀ w hw e y hy]; simp [anc, hu, hy]
      · rw [treeCubeEmbed_apply_of_isAncestor hT v₀ w hw e u hu,
          treeCubeEmbed_apply_of_not_isAncestor hT v₀ w hw e y hy]
        simp [anc, wEdge, hu, hy, (e k).2, abs_of_pos hpos]
      · rw [treeCubeEmbed_apply_of_not_isAncestor hT v₀ w hw e u hu,
          treeCubeEmbed_apply_of_isAncestor hT v₀ w hw e y hy]
        simp [anc, wEdge, hu, hy, (e k).2, abs_of_pos hpos]
      · rw [treeCubeEmbed_apply_of_not_isAncestor hT v₀ w hw e u hu,
          treeCubeEmbed_apply_of_not_isAncestor hT v₀ w hw e y hy]; simp [anc, hu, hy]
    have hsum_nonroot :
        (∑ k : Fin n, dist (treeCubeEmbed hT v₀ w hw e u k) (treeCubeEmbed hT v₀ w hw e y k)) =
          ∑ x ∈ (Finset.univ : Finset V).erase v₀,
            if x ∈ anc u.val \ anc y.val ∨ x ∈ anc y.val \ anc u.val then wEdge x else 0 := by
      simp_rw [he_term]
      rw [e.sum_comp (fun x : {v : V // v ≠ v₀} ↦
        if x.1 ∈ anc u.val \ anc y.val ∨ x.1 ∈ anc y.val \ anc u.val then wEdge x.1 else 0)]
      convert sum_nonroot_eq_sum_erase v₀
        (fun x ↦ if x ∈ anc u.val \ anc y.val ∨ x ∈ anc y.val \ anc u.val then wEdge x else 0)
    have hfilt : ((Finset.univ : Finset V).erase v₀).filter
        (fun x ↦ x ∈ anc u.val \ anc y.val ∨ x ∈ anc y.val \ anc u.val) =
        (anc u.val \ anc y.val) ∪ (anc y.val \ anc u.val) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
        Finset.mem_union, Finset.mem_sdiff, anc]; tauto
    rw [hsum_nonroot, ← Finset.sum_filter, hfilt, Finset.sum_union]
    exact Finset.disjoint_left.mpr fun x h1 h2 ↦
      (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  obtain ⟨z, hzu, hzy, hinter, hsplit⟩ := weightedDist_split_lca hT v₀ hw u.val y.val
  have hdu := weightedDist_eq_sum_sdiff hT v₀ hw hzu hinter
  have hdy := weightedDist_eq_sum_sdiff hT v₀ hw hzy (by rwa [Finset.inter_comm])
  dsimp only [anc, wEdge] at hdist_L1; rw [hdist_L1, ← hdu, ← hdy, ← hsplit]; rfl

/-- Topological depth-ordered bijection `Fin n ≃ {u : V // u ≠ v₀}` obtained by sorting
`T.vertexLength v₀` nondecreasingly via `Tuple.sort`. -/
noncomputable def sortedNonRootEquiv {V : Type*} (T : SimpleGraph V) (v₀ : V) {n : ℕ}
    (e : Fin n ≃ {u : V // u ≠ v₀}) : Fin n ≃ {u : V // u ≠ v₀} :=
  (Tuple.sort (fun i : Fin n ↦ T.vertexLength v₀ (e i).1)).trans e

theorem sortedNonRootEquiv_def {V : Type*} (T : SimpleGraph V) (v₀ : V) {n : ℕ}
    (e : Fin n ≃ {u : V // u ≠ v₀}) :
    sortedNonRootEquiv T v₀ e =
      (Tuple.sort (fun i : Fin n ↦ T.vertexLength v₀ (e i).1)).trans e := by rfl

/-- The depth sequence `i ↦ T.vertexLength v₀ (sortedNonRootEquiv T v₀ e i).1` is monotone. -/
theorem monotone_vertexLength_sortedNonRootEquiv {V : Type*} (T : SimpleGraph V) (v₀ : V)
    {n : ℕ} (e : Fin n ≃ {u : V // u ≠ v₀}) :
    Monotone (fun i : Fin n ↦ T.vertexLength v₀ (sortedNonRootEquiv T v₀ e i).1) :=
  Tuple.monotone_sort (fun i : Fin n ↦ T.vertexLength v₀ (e i).1)

/-- For any depth-monotone ordering `e : Fin n ≃ {u : V // u ≠ v₀}`, the unweighted row matrix
of the cube-embedded vertices is lower triangular with unit diagonal. -/
theorem isLowerTriangular_unweightedRowMatrix_of_monotone {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) (v₀ : V) (w : V → V → ℝ) (hw : T.IsPosEdgeWeight w)
    {n : ℕ} (e : Fin n ≃ {u : V // u ≠ v₀})
    (hmono : Monotone (fun i : Fin n ↦ T.vertexLength v₀ (e i).1)) :
    let x : Fin (n + 1) → PiLp 1 (fun _ : Fin n ↦ ℝ) :=
      Fin.cons (0 : PiLp 1 (fun _ : Fin n ↦ ℝ))
        (fun i ↦ treeCubeEmbed hT v₀ w hw e (T.toWeightedMetric w hT.connected hw (e i).1))
    (unweightedRowMatrix (treeEdgeWeights hT v₀ w e) x).IsLowerTriangular ∧
      ∀ i : Fin n, unweightedRowMatrix (treeEdgeWeights hT v₀ w e) x i i = 1 := by
  classical
  intro x
  have hwPos := isPosWeight_treeEdgeWeights hT v₀ hw e
  have hentry : ∀ i k : Fin n,
      unweightedRowMatrix (treeEdgeWeights hT v₀ w e) x i k =
        if hT.IsAncestor v₀ (e k).1 (e i).1 then (1 : ℝ) else 0 := fun i k ↦ by
    rw [unweightedRowMatrix_apply, unweightVec_apply]
    change (treeEdgeWeights hT v₀ w e k)⁻¹ *
      treeCubeEmbed hT v₀ w hw e (T.toWeightedMetric w hT.connected hw (e i).1) k = _
    by_cases hk : hT.IsAncestor v₀ (e k).1 (e i).1
    · rw [treeCubeEmbed_apply_of_isAncestor hT v₀ w hw e _ (by simpa using hk),
        ite_eq_left_iff.mpr (fun h ↦ absurd hk h), inv_mul_cancel₀ (hwPos.ne_zero k)]
    · rw [treeCubeEmbed_apply_of_not_isAncestor hT v₀ w hw e _ (by simpa using hk),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hk), mul_zero]
  refine ⟨fun i k hik ↦ ?_, fun i ↦ ?_⟩
  · have hlt : i < k := hik
    rw [hentry i k, ite_eq_right_iff.mpr]
    intro hanc
    have hlt_len := hT.vertexLength_lt_of_isAncestor_ne hanc
      (fun h ↦ hlt.ne' (e.injective (Subtype.ext h)))
    have hle_len : T.vertexLength v₀ (e i).1 ≤ T.vertexLength v₀ (e k).1 := hmono hlt.le
    omega
  · rw [hentry i i, ite_eq_left_iff.mpr (fun h ↦ absurd (hT.isAncestor_refl v₀ (e i).1) h)]

/-- For any depth-monotone ordering `e : Fin n ≃ {u : V // u ≠ v₀}`, the unweighted row matrix
of `treeCubeEmbed` has determinant `1`. -/
theorem det_unweightedRowMatrix_treeCubeEmbed_of_monotone {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) (v₀ : V) (w : V → V → ℝ) (hw : T.IsPosEdgeWeight w)
    {n : ℕ} (e : Fin n ≃ {u : V // u ≠ v₀})
    (hmono : Monotone (fun i : Fin n ↦ T.vertexLength v₀ (e i).1)) :
    (unweightedRowMatrix (treeEdgeWeights hT v₀ w e)
      (Fin.cons (0 : PiLp 1 (fun _ : Fin n ↦ ℝ)) (fun i ↦
        treeCubeEmbed hT v₀ w hw e (T.toWeightedMetric w hT.connected hw (e i).1)))).det = 1 := by
  obtain ⟨hlow, hdiag⟩ := isLowerTriangular_unweightedRowMatrix_of_monotone hT v₀ w hw e hmono
  rw [Matrix.det_of_isLowerTriangular _ hlow]; exact Finset.prod_eq_one fun i _ ↦ hdiag i

/-- For any bijection `e : Fin n ≃ {u : V // u ≠ v₀}`, the unweighted row matrix of
`treeCubeEmbed` (ordered along `e`) has determinant `1`. -/
theorem det_unweightedRowMatrix_treeCubeEmbed {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) (v₀ : V) (w : V → V → ℝ) (hw : T.IsPosEdgeWeight w)
    {n : ℕ} (e : Fin n ≃ {u : V // u ≠ v₀}) :
    (unweightedRowMatrix (treeEdgeWeights hT v₀ w e)
      (Fin.cons (0 : PiLp 1 (fun _ : Fin n ↦ ℝ)) (fun i ↦
        treeCubeEmbed hT v₀ w hw e (T.toWeightedMetric w hT.connected hw (e i).1)))).det = 1 := by
  let σ := Tuple.sort (fun i : Fin n ↦ T.vertexLength v₀ (e i).1)
  let eOrd := sortedNonRootEquiv T v₀ e
  let x : Fin (n + 1) → PiLp 1 (fun _ : Fin n ↦ ℝ) :=
    Fin.cons (0 : PiLp 1 (fun _ : Fin n ↦ ℝ)) (fun i : Fin n ↦
      treeCubeEmbed hT v₀ w hw e (T.toWeightedMetric w hT.connected hw (e i).1))
  let xOrd : Fin (n + 1) → PiLp 1 (fun _ : Fin n ↦ ℝ) :=
    Fin.cons (0 : PiLp 1 (fun _ : Fin n ↦ ℝ)) (fun i : Fin n ↦
      treeCubeEmbed hT v₀ w hw eOrd (T.toWeightedMetric w hT.connected hw (eOrd i).1))
  have hsub : (unweightedRowMatrix (treeEdgeWeights hT v₀ w e) x).submatrix σ σ =
      unweightedRowMatrix (treeEdgeWeights hT v₀ w eOrd) xOrd := by
    ext i k
    rw [Matrix.submatrix_apply, unweightedRowMatrix_apply, unweightedRowMatrix_apply,
      unweightVec_apply, unweightVec_apply]
    change (treeEdgeWeights hT v₀ w e (σ k))⁻¹ *
        treeCubeEmbed hT v₀ w hw e (T.toWeightedMetric w hT.connected hw (e (σ i)).1) (σ k) =
      (treeEdgeWeights hT v₀ w eOrd k)⁻¹ *
        treeCubeEmbed hT v₀ w hw eOrd (T.toWeightedMetric w hT.connected hw (eOrd i).1) k
    have hwt : treeEdgeWeights hT v₀ w eOrd k = treeEdgeWeights hT v₀ w e (σ k) := rfl
    rw [hwt]
    by_cases hk : hT.IsAncestor v₀ (e (σ k)).1 (e (σ i)).1
    · rw [treeCubeEmbed_apply_of_isAncestor hT v₀ w hw e _ hk,
        treeCubeEmbed_apply_of_isAncestor hT v₀ w hw eOrd _ hk, hwt]
    · rw [treeCubeEmbed_apply_of_not_isAncestor hT v₀ w hw e _ hk,
        treeCubeEmbed_apply_of_not_isAncestor hT v₀ w hw eOrd _ hk]
  rw [← Matrix.det_submatrix_equiv_self σ (unweightedRowMatrix (treeEdgeWeights hT v₀ w e) x),
    hsub]
  exact det_unweightedRowMatrix_treeCubeEmbed_of_monotone hT v₀ w hw eOrd
    (monotone_vertexLength_sortedNonRootEquiv T v₀ e)

/-- For any vertex bijection `g : Fin (n + 1) ≃ V` sending `0` to `v₀` and any edge bijection
`e : Fin n ≃ {u : V // u ≠ v₀}`, the squared determinant of the unweighted row matrix equals `1`.
-/
theorem det_sq_unweightedRowMatrix_treeCubeEmbed_of_equiv {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) (v₀ : V) (w : V → V → ℝ) (hw : T.IsPosEdgeWeight w)
    {n : ℕ} (e : Fin n ≃ {u : V // u ≠ v₀}) (g : Fin (n + 1) ≃ V) (hg0 : g 0 = v₀) :
    (unweightedRowMatrix (treeEdgeWeights hT v₀ w e)
      (fun i ↦ treeCubeEmbed hT v₀ w hw e (T.toWeightedMetric w hT.connected hw (g i)))).det ^
        2 = 1 := by
  have hg_ne : ∀ i : Fin n, g i.succ ≠ v₀ := fun i h ↦
    Fin.succ_ne_zero i (g.injective (h.trans hg0.symm))
  have he_ne : ∀ j : Fin n, g.symm (e j).1 ≠ 0 := fun j h ↦
    (e j).2 ((g.apply_symm_apply (e j).1).symm.trans ((congrArg g h).trans hg0))
  let τ : Equiv.Perm (Fin n) :=
    { toFun := fun i ↦ e.symm ⟨g i.succ, hg_ne i⟩
      invFun := fun j ↦ (g.symm (e j).1).pred (he_ne j)
      left_inv := fun i ↦ by simp
      right_inv := fun j ↦ by simp }
  let M_g := unweightedRowMatrix (treeEdgeWeights hT v₀ w e)
    (fun i ↦ treeCubeEmbed hT v₀ w hw e (T.toWeightedMetric w hT.connected hw (g i)))
  let M_e := unweightedRowMatrix (treeEdgeWeights hT v₀ w e)
    (Fin.cons (0 : PiLp 1 (fun _ : Fin n ↦ ℝ)) (fun i ↦
      treeCubeEmbed hT v₀ w hw e (T.toWeightedMetric w hT.connected hw (e i).1)))
  have hsub : M_g = M_e.submatrix τ id := by
    ext i k; simp only [M_g, M_e, Matrix.submatrix_apply, id_eq, unweightedRowMatrix_apply,
      unweightVec_apply, Fin.cons_succ]
    rw [show (e (τ i)).1 = g i.succ by simp [τ]]
  change M_g.det ^ 2 = 1
  rw [hsub, Matrix.det_permute, mul_pow, det_unweightedRowMatrix_treeCubeEmbed, one_pow, mul_one,
    ← Int.cast_pow, ← Units.val_pow_eq_pow_val, Int.units_sq]
  norm_num

/-- Affine independence: the cube-embedded vertices `treeCubeEmbed hT v₀ w hw e` are affinely
independent over `ℝ` in `PiLp 1 (fun _ : Fin n ↦ ℝ)`. -/
theorem affineIndependent_treeCubeEmbed {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) (v₀ : V) (w : V → V → ℝ) (hw : T.IsPosEdgeWeight w) {n : ℕ}
    (e : Fin n ≃ {u : V // u ≠ v₀}) :
    AffineIndependent ℝ (treeCubeEmbed hT v₀ w hw e) := by
  let g := vertexFinEquiv hT v₀ hw e
  let x : Fin (n + 1) → PiLp 1 (fun _ : Fin n ↦ ℝ) := treeCubeEmbed hT v₀ w hw e ∘ g
  have hx_eq := treeCubeEmbed_cons_eq hT v₀ w hw e
  have hdet_hat : (unweightedRowMatrix (treeEdgeWeights hT v₀ w e) x).det = 1 := by
    rw [show x = _ from hx_eq]; exact det_unweightedRowMatrix_treeCubeEmbed hT v₀ w hw e
  have hwPos := isPosWeight_treeEdgeWeights hT v₀ hw e
  have hdet_B : (rowMatrix x).det ≠ 0 := by
    rw [rowMatrix_eq_unweightedRowMatrix_mul_diagonal hwPos x, Matrix.det_mul, Matrix.det_diagonal,
      hdet_hat, one_mul]
    exact hwPos.prod_ne_zero
  let eLp : PiLp 1 (fun _ : Fin n ↦ ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
    WithLp.linearEquiv 1 ℝ (Fin n → ℝ)
  have hlin_row := Matrix.linearIndependent_rows_of_det_ne_zero hdet_B
  have hrow : (rowMatrix x).row = fun i : Fin n ↦ eLp (x i.succ) := by
    ext i k
    rw [Matrix.row_apply, rowMatrix_apply]
    rfl
  rw [hrow] at hlin_row
  have hlin_succ : LinearIndependent ℝ (fun i : Fin n ↦ x i.succ) :=
    (LinearMap.linearIndependent_iff eLp.toLinearMap eLp.ker).mp hlin_row
  have hx0 : x 0 = 0 := by simp [x, g, vertexFinEquiv]
  let esucc : Fin n ≃ {i : Fin (n + 1) // i ≠ 0} :=
    { toFun := fun i ↦ ⟨i.succ, Fin.succ_ne_zero i⟩, invFun := fun i ↦ i.1.pred i.2,
      left_inv := fun i ↦ Fin.pred_succ i,
      right_inv := fun ⟨i, hi⟩ ↦ Subtype.ext (Fin.succ_pred i hi) }
  have haff_x : AffineIndependent ℝ x := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ x 0, ← linearIndependent_equiv esucc]
    have hfun : (fun i : {i : Fin (n + 1) // i ≠ 0} ↦ x i.1 -ᵥ x 0) ∘ esucc =
        fun i : Fin n ↦ x i.succ := by ext i k; simp [esucc, hx0, vsub_eq_sub]
    rwa [hfun]
  exact (affineIndependent_equiv g).mp haff_x

/-! ### 3. Strict $1$-Negative Type, Determinant, $M$-Constant, Inverse Sum, and Cofactor Sum -/

/-- Hjorth et al. characterization for weighted trees: every finite weighted metric tree
`T.WeightedMetric w hT.connected hw` has strict `1`-negative type. -/
theorem isStrictPNegativeType_one_weightedTree {V : Type*} [Finite V] {T : SimpleGraph V}
    [T.LocallyFinite] (hT : T.IsTree) {w : V → V → ℝ} (hw : T.IsPosEdgeWeight w) :
    Metric.IsStrictPNegativeType 1 (T.WeightedMetric w hT.connected hw) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have : Nonempty V := hT.connected.nonempty
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let n : ℕ := Fintype.card V - 1
  have hcard : Fintype.card V = n + 1 := by have := Fintype.card_pos (α := V); omega
  obtain ⟨e⟩ := exists_nonRootEquiv_of_card_eq_succ hcard v₀
  exact Metric.isStrictPNegativeType_one_of_affineIndependent_piLp
    (isometry_treeCubeEmbed hT v₀ w hw e) (affineIndependent_treeCubeEmbed hT v₀ w hw e)

/-- Bapat–Kirkland–Neumann theorem (`\label{det-w-tree}`): for any finite tree on `n + 1`
vertices with positive symmetric edge weights `w`,
`det(D_T) = (-1)^n * 2^(n - 1) * (∏ e ∈ T.edgeFinset, w(e)) * (∑ e ∈ T.edgeFinset, w(e))`. -/
theorem det_distMatrix_weightedTree {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [T.LocallyFinite] [Fintype T.edgeSet] (hT : T.IsTree)
    {w : V → V → ℝ} (hw : T.IsPosEdgeWeight w) {n : ℕ} (hcard : Fintype.card V = n + 1) :
    (Metric.distMatrix (T.WeightedMetric w hT.connected hw)).det =
      (-1 : ℝ) ^ n * (2 : ℝ) ^ (n - 1) *
        (∏ edge ∈ T.edgeFinset, edgeWeightSym2 w hw edge) *
        (∑ edge ∈ T.edgeFinset, edgeWeightSym2 w hw edge) := by
  obtain ⟨v₀⟩ := hT.connected.nonempty
  obtain ⟨e⟩ := exists_nonRootEquiv_of_card_eq_succ hcard v₀
  let g := vertexFinEquiv hT v₀ hw e
  let x : Fin (n + 1) → PiLp 1 (fun _ : Fin n ↦ ℝ) := treeCubeEmbed hT v₀ w hw e ∘ g
  have hx_eq := treeCubeEmbed_cons_eq hT v₀ w hw e
  have hx0 : x 0 = 0 := by simp [x, g, vertexFinEquiv]
  have hx_mem : ∀ i, x i ∈ weightedHammingCube (treeEdgeWeights hT v₀ w e) := fun i ↦
    treeCubeEmbed_mem_weightedHammingCube hT v₀ w hw e (g i)
  have haff_x : AffineIndependent ℝ x :=
    (affineIndependent_equiv g).mpr (affineIndependent_treeCubeEmbed hT v₀ w hw e)
  have hiso := isometry_treeCubeEmbed hT v₀ w hw e
  have hsub : (Metric.distMatrix (T.WeightedMetric w hT.connected hw)).submatrix g g =
      Matrix.of fun i j : Fin (n + 1) ↦ dist (x i) (x j) := by
    ext i j; simp [Matrix.submatrix_apply, Metric.distMatrix_apply, x, hiso.dist_eq]
  rw [← Matrix.det_submatrix_equiv_self g (Metric.distMatrix _), hsub,
    det_distMatrix_full_dim (isPosWeight_treeEdgeWeights hT v₀ hw e) hx0 hx_mem haff_x]
  have hdet_one : (unweightedRowMatrix (treeEdgeWeights hT v₀ w e) x).det = 1 := by
    rw [show x = _ from hx_eq]; exact det_unweightedRowMatrix_treeCubeEmbed hT v₀ w hw e
  rw [hdet_one, one_pow, mul_one, prod_treeEdgeWeights_eq_prod_edgeFinset hT v₀ hw e,
    sum_treeEdgeWeights_eq_sum_edgeFinset hT v₀ hw e]

/-- Enumerated edge-weight version of the Bapat–Kirkland–Neumann theorem (`\label{det-w-tree}`)
for any bijection `e : Fin n ≃ T.edgeFinset`. -/
theorem det_distMatrix_weightedTree_of_edgeEquiv {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [T.LocallyFinite] [Fintype T.edgeSet] (hT : T.IsTree)
    {w : V → V → ℝ} (hw : T.IsPosEdgeWeight w) {n : ℕ} (e : Fin n ≃ T.edgeFinset) :
    (Metric.distMatrix (T.WeightedMetric w hT.connected hw)).det =
      (-1 : ℝ) ^ n * (2 : ℝ) ^ (n - 1) *
        (∏ k : Fin n, edgeWeightSym2 w hw (e k).1) *
        (∑ k : Fin n, edgeWeightSym2 w hw (e k).1) := by
  have hcard : Fintype.card V = n + 1 := by
    have := hT.card_edgeFinset
    have : T.edgeFinset.card = n := by
      rw [← Fintype.card_coe T.edgeFinset, Fintype.card_congr e.symm, Fintype.card_fin]
    omega
  rw [det_distMatrix_weightedTree hT hw hcard,
    ← Finset.prod_coe_sort T.edgeFinset (edgeWeightSym2 w hw),
    ← e.prod_comp (fun x : T.edgeFinset ↦ edgeWeightSym2 w hw x.1),
    ← Finset.sum_coe_sort T.edgeFinset (edgeWeightSym2 w hw),
    ← e.sum_comp (fun x : T.edgeFinset ↦ edgeWeightSym2 w hw x.1)]

/-- Graham–Pollak theorem for unweighted metric trees: when `w ≡ 1` and `Fintype.card V = n + 1`,
`det(D_T) = (-1)^n * n * 2^(n - 1)`. -/
theorem det_distMatrix_unweightedTree {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [T.LocallyFinite] (hT : T.IsTree)
    {n : ℕ} (hcard : Fintype.card V = n + 1) :
    (Metric.distMatrix
      (T.WeightedMetric (fun _ _ ↦ 1) hT.connected (T.isPosEdgeWeight_const one_pos))).det =
      (-1 : ℝ) ^ n * (n : ℝ) * (2 : ℝ) ^ (n - 1) := by
  let _ : Fintype T.edgeSet := Fintype.ofFinite _
  rw [det_distMatrix_weightedTree hT (T.isPosEdgeWeight_const one_pos) hcard,
    Finset.prod_eq_one edgeWeightSym2_const_one, mul_one,
    Finset.sum_congr rfl edgeWeightSym2_const_one, Finset.sum_const, nsmul_eq_mul, mul_one,
    card_edgeFinset_of_card_eq_succ hT hcard]
  ring

/-- Quadratic `M`-constant of a weighted tree: for any finite weighted metric tree,
`M(T) < ∞` and `M_fin(T) = (1 / 2) * ∑ e ∈ T.edgeFinset, w(e)`. -/
theorem quadMConstant_weightedTree {V : Type*} [Fintype V] {T : SimpleGraph V}
    [T.LocallyFinite] [Fintype T.edgeSet] (hT : T.IsTree) {w : V → V → ℝ}
    (hw : T.IsPosEdgeWeight w) :
    Metric.quadMConstant (T.WeightedMetric w hT.connected hw) < ⊤ ∧
      Metric.finiteQuadMConstant (T.WeightedMetric w hT.connected hw) =
        (1 / 2 : ℝ) * ∑ edge ∈ T.edgeFinset, edgeWeightSym2 w hw edge := by
  classical
  have : Nonempty V := hT.connected.nonempty
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have : Nonempty (T.WeightedMetric w hT.connected hw) := ⟨T.toWeightedMetric w hT.connected hw v₀⟩
  let n : ℕ := Fintype.card V - 1
  have hcard : Fintype.card V = n + 1 := by have := Fintype.card_pos (α := V); omega
  obtain ⟨e⟩ := exists_nonRootEquiv_of_card_eq_succ hcard v₀
  let wVec := treeEdgeWeights hT v₀ w e
  have hwVec := isPosWeight_treeEdgeWeights hT v₀ hw e
  let ι : T.WeightedMetric w hT.connected hw → EuclideanSpace ℝ (Fin n) :=
    naturalSEmbedding wVec ∘ treeCubeEmbed hT v₀ w hw e
  have hiso := isometry_treeCubeEmbed hT v₀ w hw e
  have hι : Metric.IsSqrtEmbedding ι := Metric.isSqrtEmbedding_iff_norm_sub_sq.mpr fun x y ↦ by
    dsimp only [ι, Function.comp_apply]
    rw [norm_naturalSEmbedding_sub_sq hwVec (treeCubeEmbed_mem_weightedHammingCube hT v₀ w hw e x)
      (treeCubeEmbed_mem_weightedHammingCube hT v₀ w hw e y), hiso.dist_eq x y]
  have hsphere : ∀ x : T.WeightedMetric w hT.connected hw,
      ‖ι x - halfSqrtCenter wVec‖ = Real.sqrt ((1 / 4 : ℝ) * ∑ k : Fin n, wVec k) := fun x ↦
    norm_naturalSEmbedding_sub_halfSqrtCenter hwVec
      (treeCubeEmbed_mem_weightedHammingCube hT v₀ w hw e x)
  have haff_ι : AffineIndependent ℝ ι :=
    (affineIndependent_naturalSEmbedding_comp_iff hwVec (treeCubeEmbed hT v₀ w hw e)).mpr
      (affineIndependent_treeCubeEmbed hT v₀ w hw e)
  have hcard_X : Fintype.card (T.WeightedMetric w hT.connected hw) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) + 1 := by
    rw [Fintype.card_congr (T.toWeightedMetric w hT.connected hw).symm, hcard,
      finrank_euclideanSpace_fin]
  have hh : halfSqrtCenter wVec ∈ affineSpan ℝ (Set.range ι) := by
    rw [(haff_ι.affineSpan_eq_top_iff_card_eq_finrank_add_one).mpr hcard_X]; trivial
  refine ⟨Metric.quadMConstant_lt_top_of_isSqrtEmbedding_sphere hι hsphere, ?_⟩
  rw [Metric.finiteQuadMConstant_eq_two_mul_radius_sq hι hsphere hh,
    Real.sq_sqrt (mul_nonneg (by norm_num) hwVec.sum_nonneg),
    ← sum_treeEdgeWeights_eq_sum_edgeFinset hT v₀ hw e]
  change 2 * ((1 / 4 : ℝ) * ∑ k : Fin n, wVec k) = (1 / 2 : ℝ) * ∑ k : Fin n, wVec k; ring

/-- `EReal` form of `quadMConstant_weightedTree`. -/
theorem quadMConstant_weightedTree_eq_coe {V : Type*} [Fintype V] {T : SimpleGraph V}
    [T.LocallyFinite] [Fintype T.edgeSet] (hT : T.IsTree) {w : V → V → ℝ}
    (hw : T.IsPosEdgeWeight w) :
    Metric.quadMConstant (T.WeightedMetric w hT.connected hw) =
      (((1 / 2 : ℝ) * ∑ edge ∈ T.edgeFinset, edgeWeightSym2 w hw edge : ℝ) : EReal) := by
  obtain ⟨v₀⟩ := hT.connected.nonempty
  have : Nonempty (T.WeightedMetric w hT.connected hw) := ⟨T.toWeightedMetric w hT.connected hw v₀⟩
  obtain ⟨hlt, hfin⟩ := quadMConstant_weightedTree hT hw
  rw [Metric.quadMConstant_eq_coe_finiteQuadMConstant hlt, hfin]

/-- Unweighted `M`-constant of a metric tree on `n + 1` vertices: `M_fin(T) = n / 2`. -/
theorem finiteQuadMConstant_unweightedTree {V : Type*} [Fintype V] {T : SimpleGraph V}
    [T.LocallyFinite] (hT : T.IsTree) {n : ℕ} (hcard : Fintype.card V = n + 1) :
    Metric.finiteQuadMConstant
      (T.WeightedMetric (fun _ _ ↦ 1) hT.connected (T.isPosEdgeWeight_const one_pos)) =
      (n : ℝ) / 2 := by
  classical
  let _ : Fintype T.edgeSet := Fintype.ofFinite _
  rw [(quadMConstant_weightedTree hT (T.isPosEdgeWeight_const one_pos)).2,
    Finset.sum_congr rfl edgeWeightSym2_const_one, Finset.sum_const, nsmul_eq_mul, mul_one,
    card_edgeFinset_of_card_eq_succ hT hcard]; ring

private lemma sum_edgeFinset_pos_of_one_le {V : Type*} [Fintype V] {T : SimpleGraph V}
    [Fintype T.edgeSet] (hT : T.IsTree) {w : V → V → ℝ} (hw : T.IsPosEdgeWeight w)
    {n : ℕ} (hn : 1 ≤ n) (hcard : Fintype.card V = n + 1) :
    0 < ∑ edge ∈ T.edgeFinset, edgeWeightSym2 w hw edge := by
  have := card_edgeFinset_of_card_eq_succ hT hcard
  obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (by omega : 0 < T.edgeFinset.card)
  exact lt_of_lt_of_le (edgeWeightSym2_pos_of_mem_edgeFinset hw he₀)
    (Finset.single_le_sum (fun edge hedge ↦ edgeWeightSym2_nonneg_of_mem_edgeFinset hw hedge) he₀)

/-- Sum of entries of the inverse distance matrix of a nontrivial weighted tree: for `1 ≤ n`,
`⟪D_T⁻¹ 1, 1⟫_ℝ = 2 / ∑ e ∈ T.edgeFinset, w(e)`. -/
theorem inner_inv_distMatrix_allOnes_weightedTree {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [T.LocallyFinite] [Fintype T.edgeSet] (hT : T.IsTree)
    {w : V → V → ℝ} (hw : T.IsPosEdgeWeight w) {n : ℕ} (hn : 1 ≤ n)
    (hcard : Fintype.card V = n + 1) :
    ⟪Matrix.toEuclideanLin (Metric.distMatrix (T.WeightedMetric w hT.connected hw))⁻¹
        (EuclideanSpace.allOnes (T.WeightedMetric w hT.connected hw)),
      EuclideanSpace.allOnes (T.WeightedMetric w hT.connected hw)⟫_ℝ =
      2 / ∑ edge ∈ T.edgeFinset, edgeWeightSym2 w hw edge := by
  have : Nontrivial (T.WeightedMetric w hT.connected hw) := Fintype.one_lt_card_iff_nontrivial.mp
    (by rw [Fintype.card_congr (T.toWeightedMetric w hT.connected hw).symm, hcard]; omega)
  obtain ⟨_, _, hM_eq, _⟩ :=
    doustWolf_strict_inv_formula (isStrictPNegativeType_one_weightedTree hT hw)
  have hS_pos := sum_edgeFinset_pos_of_one_le hT hw hn hcard
  rw [(quadMConstant_weightedTree hT hw).2] at hM_eq
  have hinv := congrArg Inv.inv hM_eq; rw [inv_inv] at hinv
  rw [← hinv]; field_simp [hS_pos.ne']

/-- Sum of entries of `D_T⁻¹` for a nontrivial unweighted metric tree (`1 ≤ n`): `2 / n`. -/
theorem inner_inv_distMatrix_allOnes_unweightedTree {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [T.LocallyFinite] (hT : T.IsTree)
    {n : ℕ} (hn : 1 ≤ n) (hcard : Fintype.card V = n + 1) :
    ⟪Matrix.toEuclideanLin
        (Metric.distMatrix
          (T.WeightedMetric (fun _ _ ↦ 1) hT.connected (T.isPosEdgeWeight_const one_pos)))⁻¹
        (EuclideanSpace.allOnes _),
      EuclideanSpace.allOnes _⟫_ℝ = 2 / (n : ℝ) := by
  let _ : Fintype T.edgeSet := Fintype.ofFinite _
  rw [inner_inv_distMatrix_allOnes_weightedTree hT (T.isPosEdgeWeight_const one_pos) hn hcard,
    Finset.sum_congr rfl edgeWeightSym2_const_one, Finset.sum_const, nsmul_eq_mul, mul_one,
    card_edgeFinset_of_card_eq_succ hT hcard]

/-- Cofactor sum of the distance matrix of a weighted tree:
`cof(D_T) = (-1)^n * 2^n * ∏ e ∈ T.edgeFinset, w(e)`. -/
theorem cofSum_distMatrix_weightedTree {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [T.LocallyFinite] [Fintype T.edgeSet] (hT : T.IsTree)
    {w : V → V → ℝ} (hw : T.IsPosEdgeWeight w) {n : ℕ} (hcard : Fintype.card V = n + 1) :
    cofSum (Metric.distMatrix (T.WeightedMetric w hT.connected hw)) =
      (-1 : ℝ) ^ n * (2 : ℝ) ^ n * ∏ edge ∈ T.edgeFinset, edgeWeightSym2 w hw edge := by
  rcases n with _ | k
  · have hcard_X : Fintype.card (T.WeightedMetric w hT.connected hw) = 1 := by
      rw [Fintype.card_congr (T.toWeightedMetric w hT.connected hw).symm, hcard]
    have hedge_empty : T.edgeFinset = ∅ :=
      Finset.card_eq_zero.mp (card_edgeFinset_of_card_eq_succ hT hcard)
    let g : Fin 1 ≃ T.WeightedMetric w hT.connected hw := (Fintype.equivFinOfCardEq hcard_X).symm
    have hcof : cofSum (Metric.distMatrix (T.WeightedMetric w hT.connected hw)) =
        ∑ i : Fin 1, ∑ j : Fin 1,
          ((Metric.distMatrix (T.WeightedMetric w hT.connected hw)).submatrix g g).cofactor
            i j := by
      rw [cofSum_def, ← g.sum_comp]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← g.sum_comp]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.cofactor_submatrix_equiv_self g]; rfl
    rw [hcof, Fin.sum_univ_one, Fin.sum_univ_one, Matrix.cofactor_eq_sign_mul_minor_det,
      Matrix.det_isEmpty, hedge_empty, Finset.prod_empty]; norm_num
  · have hn : 1 ≤ k + 1 := by omega
    have : Nontrivial (T.WeightedMetric w hT.connected hw) := Fintype.one_lt_card_iff_nontrivial.mp
      (by rw [Fintype.card_congr (T.toWeightedMetric w hT.connected hw).symm, hcard]; omega)
    have hdet_unit :=
      (doustWolf_strict_inv_formula (isStrictPNegativeType_one_weightedTree hT hw)).1
    have hS_ne := (sum_edgeFinset_pos_of_one_le hT hw hn hcard).ne'
    rw [← det_mul_inner_inv_allOnes_eq_cofSum _ hdet_unit,
      det_distMatrix_weightedTree hT hw hcard,
      inner_inv_distMatrix_allOnes_weightedTree hT hw hn hcard, Nat.add_sub_cancel]
    field_simp [hS_ne]; ring

/-- Cofactor sum of an unweighted metric tree on `n + 1` vertices: `cof(D_T) = (-2)^n`. -/
theorem cofSum_distMatrix_unweightedTree {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [T.LocallyFinite] (hT : T.IsTree)
    {n : ℕ} (hcard : Fintype.card V = n + 1) :
    cofSum (Metric.distMatrix
      (T.WeightedMetric (fun _ _ ↦ 1) hT.connected (T.isPosEdgeWeight_const one_pos))) =
      (-2 : ℝ) ^ n := by
  let _ : Fintype T.edgeSet := Fintype.ofFinite _
  rw [cofSum_distMatrix_weightedTree hT (T.isPosEdgeWeight_const one_pos) hcard,
    Finset.prod_eq_one edgeWeightSym2_const_one, mul_one, ← mul_pow]; norm_num

/-! ### 4. Doust–Weston $1$-Negative Type Gap of a Weighted Tree -/

private noncomputable def sectorFinset {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (v₀ u : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun v ↦ hT.IsAncestor v₀ u v)

private lemma mem_sectorFinset_iff {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {v₀ u v : V} : v ∈ sectorFinset hT v₀ u ↔ hT.IsAncestor v₀ u v := by
  classical
  simp [sectorFinset]

private lemma sectorFinset_root {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (v₀ : V) : sectorFinset hT v₀ v₀ = Finset.univ := by
  ext v; simp [mem_sectorFinset_iff]

private lemma sectorSum_eq_self_add_sum_children {V : Type*} [Fintype V]
    {T : SimpleGraph V} [T.LocallyFinite] (hT : T.IsTree) (v₀ : V) (f : V → ℝ) (u : V) :
    (∑ v ∈ sectorFinset hT v₀ u, f v) =
      f u + ∑ c ∈ hT.childrenFinset v₀ u, ∑ v ∈ sectorFinset hT v₀ c, f v := by
  classical
  have heq : sectorFinset hT v₀ u =
      insert u ((hT.childrenFinset v₀ u).biUnion (sectorFinset hT v₀)) := by
    ext v; simp only [mem_sectorFinset_iff, Finset.mem_insert, Finset.mem_biUnion,
      hT.mem_childrenFinset_iff]
    simpa only [hT.mem_sector_iff, Set.mem_insert_iff, Set.mem_iUnion, exists_prop,
      hT.mem_children_iff] using Set.ext_iff.mp (hT.sector_eq_insert_biUnion_children v₀ u) v
  have hnot : u ∉ (hT.childrenFinset v₀ u).biUnion (sectorFinset hT v₀) := by
    simp only [Finset.mem_biUnion, hT.mem_childrenFinset_iff, mem_sectorFinset_iff]
    rintro ⟨c, huc, hcu⟩; exact hT.notMem_sector_of_isChild huc (hT.mem_sector_iff.mpr hcu)
  have hdisj : ((hT.childrenFinset v₀ u : Finset V) : Set V).PairwiseDisjoint
      (sectorFinset hT v₀) := fun c₁ hc₁ c₂ hc₂ hne ↦ by
    rw [Function.onFun, Finset.disjoint_left]; intro v hv₁ hv₂
    rw [mem_sectorFinset_iff] at hv₁ hv₂
    exact Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne
      (hT.mem_childrenFinset_iff.mp hc₁) (hT.mem_childrenFinset_iff.mp hc₂) hne) hv₁ hv₂
  rw [heq, Finset.sum_insert hnot, Finset.sum_biUnion hdisj]

private lemma sum_childrenFinset_eq_sum_erase {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [T.LocallyFinite] (hT : T.IsTree) (v₀ : V) (g : V → ℝ) :
    (∑ u : V, ∑ c ∈ hT.childrenFinset v₀ u, g c) =
      ∑ c ∈ (Finset.univ : Finset V).erase v₀, g c := by
  have hbi : (Finset.univ : Finset V).biUnion (hT.childrenFinset v₀) =
      (Finset.univ : Finset V).erase v₀ := by
    ext c; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, hT.mem_childrenFinset_iff,
      Finset.mem_erase]
    exact ⟨fun ⟨_, huc⟩ ↦ ⟨huc.ne_root, trivial⟩,
      fun ⟨hc, _⟩ ↦ ⟨hT.treeParent v₀ c, hT.isChild_treeParent hc⟩⟩
  have hdisj : ((Finset.univ : Finset V) : Set V).PairwiseDisjoint (hT.childrenFinset v₀) :=
    fun u₁ _ u₂ _ hne ↦ by
      rw [Function.onFun, Finset.disjoint_left]; intro c hc₁ hc₂
      exact hne ((hT.mem_childrenFinset_iff.mp hc₁).unique_parent
        (hT.mem_childrenFinset_iff.mp hc₂))
  rw [← hbi, Finset.sum_biUnion hdisj]

private lemma sectorSum_diff_children_eq_self {V : Type*} [Fintype V]
    {T : SimpleGraph V} [T.LocallyFinite] (hT : T.IsTree) (v₀ : V) (g : V → ℝ) (u : V) :
    (∑ v ∈ sectorFinset hT v₀ u, (g v - ∑ c ∈ hT.childrenFinset v₀ v, g c)) = g u := by
  classical
  have hstrong : ∀ m : ℕ, ∀ u : V, (sectorFinset hT v₀ u).card = m →
      (∑ v ∈ sectorFinset hT v₀ u, (g v - ∑ c ∈ hT.childrenFinset v₀ v, g c)) = g u := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro u hm; rw [sectorSum_eq_self_add_sum_children hT v₀ _ u]
      have hchild : ∀ c ∈ hT.childrenFinset v₀ u,
          (∑ v ∈ sectorFinset hT v₀ c, (g v - ∑ d ∈ hT.childrenFinset v₀ v, g d)) = g c :=
        fun c hc ↦ by
          have hc' := hT.mem_childrenFinset_iff.mp hc
          have hsub : sectorFinset hT v₀ c ⊂ sectorFinset hT v₀ u := by
            rw [Finset.ssubset_iff_of_subset]
            · exact ⟨u, (mem_sectorFinset_iff hT).mpr (hT.isAncestor_refl v₀ u), fun huc ↦
                hT.notMem_sector_of_isChild hc' ((mem_sectorFinset_iff hT).mp huc)⟩
            · intro v hv; rw [mem_sectorFinset_iff] at hv ⊢
              exact hT.isAncestor_trans hc'.isAncestor hv
          exact ih _ (hm ▸ Finset.card_lt_card hsub) c rfl
      rw [Finset.sum_congr rfl hchild]; ring
  exact hstrong (sectorFinset hT v₀ u).card u rfl

private lemma inner_pDistLin_one_weightedTree {V : Type*} [Fintype V]
    {T : SimpleGraph V} [T.LocallyFinite] (hT : T.IsTree) (v₀ : V) {w : V → V → ℝ}
    (hw : T.IsPosEdgeWeight w) {n : ℕ} (e : Fin n ≃ {u : V // u ≠ v₀})
    {ξ : EuclideanSpace ℝ (T.WeightedMetric w hT.connected hw)}
    (hξ : ξ ∈ EuclideanSpace.zeroSumSubmodule (T.WeightedMetric w hT.connected hw)) :
    let wVec := treeEdgeWeights hT v₀ w e
    let s : Fin n → ℝ := fun k ↦
      ∑ v ∈ sectorFinset hT v₀ (e k).1, ξ.ofLp (T.toWeightedMetric w hT.connected hw v);
    -2 * ⟪Metric.pDistLin 1 (T.WeightedMetric w hT.connected hw) ξ, ξ⟫_ℝ =
      4 * ∑ k : Fin n, wVec k * (s k) ^ 2 := by
  classical
  intro wVec s
  have hwVec := isPosWeight_treeEdgeWeights hT v₀ hw e
  let ι : T.WeightedMetric w hT.connected hw → EuclideanSpace ℝ (Fin n) :=
    naturalSEmbedding wVec ∘ treeCubeEmbed hT v₀ w hw e
  have hiso := isometry_treeCubeEmbed hT v₀ w hw e
  have hι : Metric.IsSqrtEmbedding ι := Metric.isSqrtEmbedding_iff_norm_sub_sq.mpr fun x y ↦ by
    dsimp only [ι, Function.comp_apply]
    rw [norm_naturalSEmbedding_sub_sq hwVec (treeCubeEmbed_mem_weightedHammingCube hT v₀ w hw e x)
      (treeCubeEmbed_mem_weightedHammingCube hT v₀ w hw e y), hiso.dist_eq x y]
  have hcoord : ∀ k : Fin n,
      (∑ x : T.WeightedMetric w hT.connected hw, ξ.ofLp x • ι x).ofLp k =
        Real.sqrt (wVec k) * s k := fun k ↦ by
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [PiLp.smul_apply, smul_eq_mul, ι, Function.comp_apply, naturalSEmbedding_apply]
    rw [← (T.toWeightedMetric w hT.connected hw).sum_comp]
    have hsqrt : (Real.sqrt (wVec k))⁻¹ * wVec k = Real.sqrt (wVec k) := by
      have hsq : wVec k = Real.sqrt (wVec k) * Real.sqrt (wVec k) :=
        (Real.mul_self_sqrt (hwVec.nonneg k)).symm
      calc (Real.sqrt (wVec k))⁻¹ * wVec k
          = (Real.sqrt (wVec k))⁻¹ * (Real.sqrt (wVec k) * Real.sqrt (wVec k)) := by
              conv_lhs => rhs; rw [hsq]
        _ = Real.sqrt (wVec k) := inv_mul_cancel_left₀ (hwVec.sqrt_ne_zero k) _
    have hterm : ∀ v : V,
        ξ.ofLp (T.toWeightedMetric w hT.connected hw v) * ((Real.sqrt (wVec k))⁻¹ *
            treeCubeEmbed hT v₀ w hw e (T.toWeightedMetric w hT.connected hw v) k) =
          if v ∈ sectorFinset hT v₀ (e k).1 then
            Real.sqrt (wVec k) * ξ.ofLp (T.toWeightedMetric w hT.connected hw v) else 0 :=
      fun v ↦ by
        by_cases hv : hT.IsAncestor v₀ (e k).1 v
        · have hmem : v ∈ sectorFinset hT v₀ (e k).1 := (mem_sectorFinset_iff hT).mpr hv
          rw [treeCubeEmbed_apply_of_isAncestor hT v₀ w hw e _ (by simpa using hv),
            ite_eq_left_iff.mpr (fun h ↦ absurd hmem h)]
          change ξ.ofLp (T.toWeightedMetric w hT.connected hw v) *
              ((Real.sqrt (wVec k))⁻¹ * wVec k) = _
          rw [hsqrt, mul_comm]
        · have hnot : v ∉ sectorFinset hT v₀ (e k).1 := fun h ↦
            hv ((mem_sectorFinset_iff hT).mp h)
          rw [treeCubeEmbed_apply_of_not_isAncestor hT v₀ w hw e _ (by simpa using hv),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), mul_zero, mul_zero]
    simp_rw [hterm]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.mul_sum]
  rw [inner_pDistLin_one_eq_neg_two_mul_norm_sum_sq_of_isSqrtEmbedding ℝ hι hξ]
  have hnorm : ‖∑ x : T.WeightedMetric w hT.connected hw, ξ.ofLp x • ι x‖ ^ 2 =
      ∑ k : Fin n, wVec k * (s k) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    change ((∑ x, ξ.ofLp x • ι x).ofLp k) ^ 2 = wVec k * (s k) ^ 2
    rw [hcoord k, mul_pow, Real.sq_sqrt (hwVec.nonneg k)]
  rw [hnorm]; ring

private lemma sum_abs_weightedTree_le {V : Type*} [Fintype V]
    {T : SimpleGraph V} [T.LocallyFinite] (hT : T.IsTree) (v₀ : V) {w : V → V → ℝ}
    (hw : T.IsPosEdgeWeight w) {n : ℕ} (e : Fin n ≃ {u : V // u ≠ v₀})
    {ξ : EuclideanSpace ℝ (T.WeightedMetric w hT.connected hw)}
    (hξ : ξ ∈ EuclideanSpace.zeroSumSubmodule (T.WeightedMetric w hT.connected hw)) :
    ∑ x : T.WeightedMetric w hT.connected hw, |ξ.ofLp x| ≤
      2 * ∑ k : Fin n, |∑ v ∈ sectorFinset hT v₀ (e k).1,
        ξ.ofLp (T.toWeightedMetric w hT.connected hw v)| := by
  classical
  let ξ_v : V → ℝ := fun v ↦ ξ.ofLp (T.toWeightedMetric w hT.connected hw v)
  let s_v : V → ℝ := fun u ↦ ∑ v ∈ sectorFinset hT v₀ u, ξ_v v
  have hsv₀ : s_v v₀ = 0 := by
    dsimp only [s_v]; rw [sectorFinset_root]
    simpa [ξ_v] using (T.toWeightedMetric w hT.connected hw).sum_comp ξ.ofLp |>.trans
      (EuclideanSpace.mem_zeroSumSubmodule_iff.mp hξ)
  have habs_le : ∀ v : V, |ξ_v v| ≤ |s_v v| + ∑ c ∈ hT.childrenFinset v₀ v, |s_v c| := fun v ↦ by
    rw [show ξ_v v = s_v v - ∑ c ∈ hT.childrenFinset v₀ v, s_v c by
      linarith [sectorSum_eq_self_add_sum_children hT v₀ ξ_v v]]
    exact (abs_sub _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
  rw [← (T.toWeightedMetric w hT.connected hw).sum_comp]
  calc ∑ v : V, |ξ_v v|
      ≤ ∑ v : V, (|s_v v| + ∑ c ∈ hT.childrenFinset v₀ v, |s_v c|) :=
        Finset.sum_le_sum fun v _ ↦ habs_le v
    _ = (∑ v : V, |s_v v|) + ∑ v : V, ∑ c ∈ hT.childrenFinset v₀ v, |s_v c| :=
        Finset.sum_add_distrib
    _ = 2 * ∑ v ∈ (Finset.univ : Finset V).erase v₀, |s_v v| := by
        rw [← Finset.add_sum_erase Finset.univ (fun v ↦ |s_v v|) (Finset.mem_univ v₀),
          hsv₀, abs_zero, zero_add, sum_childrenFinset_eq_sum_erase hT v₀ (fun v ↦ |s_v v|)]; ring
    _ = 2 * ∑ k : Fin n, |s_v (e k).1| := by
        rw [← sum_nonroot_eq_sum_erase v₀ (fun v ↦ |s_v v|),
          ← e.sum_comp (fun u : {u : V // u ≠ v₀} ↦ |s_v u.1|)]

/-- Doust–Weston `1`-negative type gap formula (`\label{1-gap}`), rooted weight-vector form:
for `1 ≤ n` and any non-root bijection `e : Fin n ≃ {u : V // u ≠ v₀}`,
`Γ_1(T) = (∑ k, (treeEdgeWeights hT v₀ w e k)⁻¹)⁻¹`. -/
theorem pNegativeTypeGap_one_weightedTree_of_weights {V : Type*} [Fintype V]
    {T : SimpleGraph V} [T.LocallyFinite] (hT : T.IsTree) (v₀ : V) {w : V → V → ℝ}
    (hw : T.IsPosEdgeWeight w) {n : ℕ} (hn : 1 ≤ n) (e : Fin n ≃ {u : V // u ≠ v₀}) :
    Metric.pNegativeTypeGap 1 (T.WeightedMetric w hT.connected hw) =
      (∑ k : Fin n, (treeEdgeWeights hT v₀ w e k)⁻¹)⁻¹ := by
  classical
  let wVec := treeEdgeWeights hT v₀ w e
  have hwVec := isPosWeight_treeEdgeWeights hT v₀ hw e
  let Sinv : ℝ := ∑ k : Fin n, (wVec k)⁻¹
  have hSinv_pos : 0 < Sinv := let k₀ : Fin n := ⟨0, hn⟩; lt_of_lt_of_le (hwVec.inv_pos k₀)
    (Finset.single_le_sum (fun k _ ↦ (hwVec.inv_pos k).le) (Finset.mem_univ k₀))
  have hnt : Nontrivial (T.WeightedMetric w hT.connected hw) := let k₀ : Fin n := ⟨0, hn⟩
    ⟨⟨T.toWeightedMetric w hT.connected hw v₀, T.toWeightedMetric w hT.connected hw (e k₀).1,
      fun h ↦ (e k₀).2 (congrArg SimpleGraph.WeightedMetric.val h).symm⟩⟩
  have hnt_1 := isPNegativeType_one_of_isometry_piLp (isometry_treeCubeEmbed hT v₀ w hw e)
  refine le_antisymm ?_ ?_
  · let g : V → ℝ := fun v ↦
      if hv : v = v₀ then 0 else (-1 : ℝ) ^ (T.vertexLength v₀ v) * (w (hT.treeParent v₀ v) v)⁻¹
    let ξ_v : V → ℝ := fun v ↦ g v - ∑ c ∈ hT.childrenFinset v₀ v, g c
    let ξ₀ : EuclideanSpace ℝ (T.WeightedMetric w hT.connected hw) :=
      WithLp.toLp 2 (fun x ↦ ξ_v x.val)
    have hξ₀_mem : ξ₀ ∈ EuclideanSpace.zeroSumSubmodule (T.WeightedMetric w hT.connected hw) := by
      rw [EuclideanSpace.mem_zeroSumSubmodule_iff,
        ← (T.toWeightedMetric w hT.connected hw).sum_comp]
      change ∑ v : V, (g v - ∑ c ∈ hT.childrenFinset v₀ v, g c) = 0
      rw [← sectorFinset_root hT v₀, sectorSum_diff_children_eq_self hT v₀ g v₀]
      simp [g]
    have hquad := inner_pDistLin_one_weightedTree hT v₀ hw e hξ₀_mem
    have hquad_val : -2 * ⟪Metric.pDistLin 1 (T.WeightedMetric w hT.connected hw) ξ₀, ξ₀⟫_ℝ =
        4 * Sinv := by
      rw [hquad]; refine congrArg (4 * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
      have hsec : (∑ v ∈ sectorFinset hT v₀ (e k).1,
          ξ₀.ofLp (T.toWeightedMetric w hT.connected hw v)) = g (e k).1 :=
        sectorSum_diff_children_eq_self hT v₀ g (e k).1
      dsimp only; rw [hsec]; simp only [g, (e k).2, ↓reduceDIte]
      change wVec k * ((-1 : ℝ) ^ T.vertexLength v₀ (e k).1 * (wVec k)⁻¹) ^ 2 = (wVec k)⁻¹
      rw [mul_pow, pow_right_comm, neg_one_pow_two, one_pow, one_mul, sq, ← mul_assoc,
        mul_inv_cancel₀ (hwVec.ne_zero k), one_mul]
    have habs_v : ∀ v : V, |ξ_v v| = |g v| + ∑ c ∈ hT.childrenFinset v₀ v, |g c| := fun v ↦ by
      have hc_eq : ∀ c ∈ hT.childrenFinset v₀ v,
          g c = - ((-1 : ℝ) ^ (T.vertexLength v₀ v) * (w (hT.treeParent v₀ c) c)⁻¹) :=
        fun c hc ↦ by
          have hc' := hT.mem_childrenFinset_iff.mp hc
          simp only [g, hc'.ne_root, ↓reduceDIte, hc'.vertexLength_eq, pow_succ]; ring
      have hsum_c : (∑ c ∈ hT.childrenFinset v₀ v, |g c|) =
          ∑ c ∈ hT.childrenFinset v₀ v, (w (hT.treeParent v₀ c) c)⁻¹ :=
        Finset.sum_congr rfl fun c hc ↦ by
          have hpos_c : 0 < (w (hT.treeParent v₀ c) c)⁻¹ :=
            inv_pos.mpr (hw.pos (hT.adj_treeParent (hT.mem_childrenFinset_iff.mp hc).ne_root))
          simp only [g, (hT.mem_childrenFinset_iff.mp hc).ne_root, ↓reduceDIte, abs_mul, abs_pow,
            abs_neg, abs_one, one_pow, one_mul, abs_of_pos hpos_c]
      have hsum_neg : (∑ c ∈ hT.childrenFinset v₀ v, g c) =
          - ((-1 : ℝ) ^ (T.vertexLength v₀ v) *
            ∑ c ∈ hT.childrenFinset v₀ v, (w (hT.treeParent v₀ c) c)⁻¹) := by
        rw [Finset.sum_congr rfl hc_eq, Finset.sum_neg_distrib, ← Finset.mul_sum]
      have hnn : 0 ≤ ∑ c ∈ hT.childrenFinset v₀ v, (w (hT.treeParent v₀ c) c)⁻¹ :=
        Finset.sum_nonneg fun c hc ↦
          inv_nonneg.mpr (hw.nonneg (hT.adj_treeParent (hT.mem_childrenFinset_iff.mp hc).ne_root))
      by_cases hv : v = v₀
      · have hg0 : g v = 0 := by simp [g, hv]
        have hξ0 : ξ_v v = ∑ c ∈ hT.childrenFinset v₀ v, (w (hT.treeParent v₀ c) c)⁻¹ := by
          dsimp only [ξ_v]; rw [hg0, hsum_neg, hv, SimpleGraph.vertexLength_self]; ring
        rw [hξ0, abs_of_nonneg hnn, hg0, abs_zero, zero_add, hsum_c]
      · have hpos_v : 0 < (w (hT.treeParent v₀ v) v)⁻¹ :=
          inv_pos.mpr (hw.pos (hT.adj_treeParent hv))
        have hξ_fac : ξ_v v = (-1 : ℝ) ^ (T.vertexLength v₀ v) *
            ((w (hT.treeParent v₀ v) v)⁻¹ +
              ∑ c ∈ hT.childrenFinset v₀ v, (w (hT.treeParent v₀ c) c)⁻¹) := by
          dsimp only [ξ_v]; rw [hsum_neg, sub_neg_eq_add]; simp only [g, hv, ↓reduceDIte]; ring
        rw [hξ_fac, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (add_nonneg hpos_v.le hnn), hsum_c]
        simp [g, hv, abs_of_pos hpos_v]
    have hl1 : ∑ x : T.WeightedMetric w hT.connected hw, |ξ₀.ofLp x| = 2 * Sinv := by
      rw [← (T.toWeightedMetric w hT.connected hw).sum_comp]
      change ∑ v : V, |ξ_v v| = 2 * Sinv
      simp_rw [habs_v, Finset.sum_add_distrib,
        sum_childrenFinset_eq_sum_erase hT v₀ (fun v ↦ |g v|)]
      have hsplit_v₀ : (∑ v : V, |g v|) = ∑ v ∈ (Finset.univ : Finset V).erase v₀, |g v| := by
        rw [← Finset.add_sum_erase Finset.univ (fun v ↦ |g v|) (Finset.mem_univ v₀)]; simp [g]
      have herase_eq : ∑ v ∈ (Finset.univ : Finset V).erase v₀, |g v| = Sinv := by
        rw [← sum_nonroot_eq_sum_erase v₀ (fun v ↦ |g v|),
          ← e.sum_comp (fun u : {u : V // u ≠ v₀} ↦ |g u.1|)]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [g, (e k).2, ↓reduceDIte, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        exact abs_of_pos (hwVec.inv_pos k)
      rw [hsplit_v₀, herase_eq]; ring
    have hgap := Metric.pNegativeTypeGap_mul_sum_abs_sq_add_le_zero hnt_1 hξ₀_mem
    rw [hl1] at hgap
    have h4 : Metric.pNegativeTypeGap 1 (T.WeightedMetric w hT.connected hw) * (4 * Sinv ^ 2) ≤
        4 * Sinv := by linarith [hquad_val]
    calc Metric.pNegativeTypeGap 1 (T.WeightedMetric w hT.connected hw)
        ≤ (4 * Sinv) / (4 * Sinv ^ 2) := (le_div_iff₀ (by positivity)).mpr h4
      _ = Sinv⁻¹ := by field_simp [hSinv_pos.ne']
  · refine Metric.le_pNegativeTypeGap_of_forall fun ξ hξ ↦ ?_
    let s : Fin n → ℝ := fun k ↦
      ∑ v ∈ sectorFinset hT v₀ (e k).1, ξ.ofLp (T.toWeightedMetric w hT.connected hw v)
    have hl1_sq : (∑ x : T.WeightedMetric w hT.connected hw, |ξ.ofLp x|) ^ 2 ≤
        4 * (∑ k : Fin n, |s k|) ^ 2 := by
      have h := (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        (mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))).mpr
        (sum_abs_weightedTree_le hT v₀ hw e hξ)
      linarith [show (2 * ∑ k : Fin n, |s k|) ^ 2 = 4 * (∑ k : Fin n, |s k|) ^ 2 by ring]
    have hcs : (∑ k : Fin n, |s k|) ^ 2 ≤ Sinv * ∑ k : Fin n, wVec k * (s k) ^ 2 := by
      have hfg := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
        (fun k ↦ (Real.sqrt (wVec k))⁻¹) (fun k ↦ Real.sqrt (wVec k) * |s k|)
      have hl : (∑ k : Fin n, (Real.sqrt (wVec k))⁻¹ * (Real.sqrt (wVec k) * |s k|)) =
          ∑ k : Fin n, |s k| :=
        Finset.sum_congr rfl fun k _ ↦ inv_mul_cancel_left₀ (hwVec.sqrt_ne_zero k) _
      have hr1 : (∑ k : Fin n, ((Real.sqrt (wVec k))⁻¹) ^ 2) = Sinv :=
        Finset.sum_congr rfl fun k _ ↦ by rw [inv_pow, Real.sq_sqrt (hwVec.nonneg k)]
      have hr2 : (∑ k : Fin n, (Real.sqrt (wVec k) * |s k|) ^ 2) =
          ∑ k : Fin n, wVec k * (s k) ^ 2 :=
        Finset.sum_congr rfl fun k _ ↦ by rw [mul_pow, Real.sq_sqrt (hwVec.nonneg k), sq_abs]
      simpa only [hl, hr1, hr2] using hfg
    have hdiv : Sinv⁻¹ * (∑ k : Fin n, |s k|) ^ 2 ≤ ∑ k : Fin n, wVec k * (s k) ^ 2 :=
      (mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hSinv_pos.le)).trans_eq
        (inv_mul_cancel_left₀ hSinv_pos.ne' _)
    have h4s : Sinv⁻¹ * (∑ x : T.WeightedMetric w hT.connected hw, |ξ.ofLp x|) ^ 2 ≤
        4 * ∑ k : Fin n, wVec k * (s k) ^ 2 :=
      (mul_le_mul_of_nonneg_left hl1_sq (inv_nonneg.mpr hSinv_pos.le)).trans
        (by linarith [mul_le_mul_of_nonneg_left hdiv (by norm_num : (0 : ℝ) ≤ 4)])
    linarith [inner_pDistLin_one_weightedTree hT v₀ hw e hξ]

/-- Doust–Weston `1`-negative type gap formula (`\label{1-gap}`): for any nontrivial finite
weighted metric tree `T`, `Γ_1(T) = (∑ e ∈ T.edgeFinset, w(e)⁻¹)⁻¹`. -/
theorem pNegativeTypeGap_one_weightedTree {V : Type*} [Fintype V] [Nontrivial V]
    {T : SimpleGraph V} [T.LocallyFinite] [Fintype T.edgeSet] (hT : T.IsTree)
    {w : V → V → ℝ} (hw : T.IsPosEdgeWeight w) :
    Metric.pNegativeTypeGap 1 (T.WeightedMetric w hT.connected hw) =
      (∑ edge ∈ T.edgeFinset, (edgeWeightSym2 w hw edge)⁻¹)⁻¹ := by
  classical
  obtain ⟨v₀⟩ := hT.connected.nonempty
  have : 1 < Fintype.card V := Fintype.one_lt_card
  let n : ℕ := Fintype.card V - 1
  obtain ⟨e⟩ := exists_nonRootEquiv_of_card_eq_succ (by omega : Fintype.card V = n + 1) v₀
  rw [pNegativeTypeGap_one_weightedTree_of_weights hT v₀ hw (by omega) e,
    sum_inv_treeEdgeWeights_eq_sum_inv_edgeFinset hT v₀ hw e]

/-- Enumerated edge-weight version of the Doust–Weston `1`-negative type gap formula
(`\label{1-gap}`) for `1 ≤ n` and `e : Fin n ≃ T.edgeFinset`. -/
theorem pNegativeTypeGap_one_weightedTree_of_edgeEquiv {V : Type*} [Fintype V]
    {T : SimpleGraph V} [T.LocallyFinite] [Fintype T.edgeSet] (hT : T.IsTree)
    {w : V → V → ℝ} (hw : T.IsPosEdgeWeight w) {n : ℕ} (hn : 1 ≤ n)
    (e : Fin n ≃ T.edgeFinset) :
    Metric.pNegativeTypeGap 1 (T.WeightedMetric w hT.connected hw) =
      (∑ k : Fin n, (edgeWeightSym2 w hw (e k).1)⁻¹)⁻¹ := by
  have : T.edgeFinset.card = n := by
    rw [← Fintype.card_coe T.edgeFinset, Fintype.card_congr e.symm, Fintype.card_fin]
  have : Nontrivial V :=
    Fintype.one_lt_card_iff_nontrivial.mp (by have := hT.card_edgeFinset; omega)
  rw [pNegativeTypeGap_one_weightedTree hT hw,
    ← Finset.sum_coe_sort T.edgeFinset (fun edge ↦ (edgeWeightSym2 w hw edge)⁻¹),
    ← e.sum_comp (fun x : T.edgeFinset ↦ (edgeWeightSym2 w hw x.1)⁻¹)]

/-- Unweighted `1`-negative type gap of a nontrivial metric tree on `n + 1` vertices (`1 ≤ n`):
`Γ_1(T) = n⁻¹`. -/
theorem pNegativeTypeGap_one_unweightedTree {V : Type*} [Fintype V] {T : SimpleGraph V}
    [T.LocallyFinite] (hT : T.IsTree) {n : ℕ} (hn : 1 ≤ n)
    (hcard : Fintype.card V = n + 1) :
    Metric.pNegativeTypeGap 1
      (T.WeightedMetric (fun _ _ ↦ 1) hT.connected (T.isPosEdgeWeight_const one_pos)) =
      (n : ℝ)⁻¹ := by
  classical
  let _ : Fintype T.edgeSet := Fintype.ofFinite _
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  rw [pNegativeTypeGap_one_weightedTree hT (T.isPosEdgeWeight_const one_pos)]
  have hsum : (∑ edge ∈ T.edgeFinset,
      (edgeWeightSym2 (fun _ _ ↦ (1 : ℝ)) (T.isPosEdgeWeight_const one_pos) edge)⁻¹) = n := by
    rw [Finset.sum_congr rfl (fun edge hedge ↦ by
        rw [edgeWeightSym2_const_one edge hedge, inv_one]),
      Finset.sum_const, nsmul_eq_mul, mul_one, card_edgeFinset_of_card_eq_succ hT hcard]
  rw [hsum]

/-! ### 5. Cube Volume, Face Volume, and Integer-Weight Gap Integrality -/

/-- The `n`-dimensional Euclidean box volume `∏ k, w k` of the weighted Hamming cube `[0, w_1] ×
⋯ × [0, w_n]`. -/
def cubeBoxVolume {n : ℕ} (w : Fin n → ℝ) : ℝ := ∏ k : Fin n, w k

theorem cubeBoxVolume_def {n : ℕ} (w : Fin n → ℝ) :
    cubeBoxVolume w = ∏ k : Fin n, w k := by rfl

/-- The total `(n - 1)`-dimensional face volume `2 * ∑ j, ∏ k ≠ j, w k` of the weighted
Hamming cube box `[0, w_1] × ⋯ × [0, w_n]`. -/
def cubeTotalFaceVolume {n : ℕ} (w : Fin n → ℝ) : ℝ :=
  2 * ∑ j : Fin n, ∏ k ∈ Finset.univ.erase j, w k

theorem cubeTotalFaceVolume_def {n : ℕ} (w : Fin n → ℝ) :
    cubeTotalFaceVolume w = 2 * ∑ j : Fin n, ∏ k ∈ Finset.univ.erase j, w k := by rfl

private lemma prod_mul_sum_inv_eq_sum_erase {n : ℕ} {w : Fin n → ℝ} (hw : IsPosWeight w) :
    (∏ k : Fin n, w k) * ∑ j : Fin n, (w j)⁻¹ = ∑ j : Fin n, ∏ k ∈ Finset.univ.erase j, w k := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.mul_prod_erase Finset.univ w (Finset.mem_univ j), mul_assoc,
    mul_comm (∏ k ∈ Finset.univ.erase j, w k), ← mul_assoc, mul_inv_cancel₀ (hw.ne_zero j),
    one_mul]

/-- Exact quotient identity `(∏ w_k) / Γ_1(T) = ∑ j, ∏ k ≠ j, w_k` for a nontrivial weighted
metric tree (`1 ≤ n`). -/
theorem cubeBoxVolume_div_pNegativeTypeGap_eq_sum_erase {V : Type*} [Fintype V]
    {T : SimpleGraph V} [T.LocallyFinite] (hT : T.IsTree) (v₀ : V) {w : V → V → ℝ}
    (hw : T.IsPosEdgeWeight w) {n : ℕ} (hn : 1 ≤ n) (e : Fin n ≃ {u : V // u ≠ v₀}) :
    cubeBoxVolume (treeEdgeWeights hT v₀ w e) /
        Metric.pNegativeTypeGap 1 (T.WeightedMetric w hT.connected hw) =
      ∑ j : Fin n, ∏ k ∈ Finset.univ.erase j, treeEdgeWeights hT v₀ w e k := by
  rw [pNegativeTypeGap_one_weightedTree_of_weights hT v₀ hw hn e, div_inv_eq_mul,
    cubeBoxVolume_def]
  exact prod_mul_sum_inv_eq_sum_erase (isPosWeight_treeEdgeWeights hT v₀ hw e)

/-- Edge-finset quotient identity `(∏ e, w(e)) / Γ_1(T) = ∑ e₀, ∏ e₁ ≠ e₀, w(e₁)` for a
nontrivial finite weighted metric tree. -/
theorem prod_edgeWeights_div_pNegativeTypeGap_eq_sum_erase {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [T.LocallyFinite] [Nontrivial V] [Fintype T.edgeSet] (hT : T.IsTree)
    {w : V → V → ℝ} (hw : T.IsPosEdgeWeight w) :
    (∏ edge ∈ T.edgeFinset, edgeWeightSym2 w hw edge) /
        Metric.pNegativeTypeGap 1 (T.WeightedMetric w hT.connected hw) =
      ∑ e₀ ∈ T.edgeFinset, ∏ e₁ ∈ T.edgeFinset.erase e₀, edgeWeightSym2 w hw e₁ := by
  rw [pNegativeTypeGap_one_weightedTree hT hw, div_inv_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e₀ he₀ ↦ ?_
  rw [← Finset.mul_prod_erase T.edgeFinset (edgeWeightSym2 w hw) he₀, mul_assoc,
    mul_comm (∏ e₁ ∈ T.edgeFinset.erase e₀, edgeWeightSym2 w hw e₁), ← mul_assoc,
    mul_inv_cancel₀ (edgeWeightSym2_ne_zero_of_mem_edgeFinset hw he₀), one_mul]

/-- Integrality of `(∏ w_k) / Γ_1(T)` for a nontrivial weighted tree with integer edge weights.
-/
theorem cubeBoxVolume_div_pNegativeTypeGap_mem_range_int {V : Type*} [Fintype V]
    {T : SimpleGraph V} [T.LocallyFinite] (hT : T.IsTree) (v₀ : V) {w : V → V → ℝ}
    (hw : T.IsPosEdgeWeight w) {n : ℕ} (hn : 1 ≤ n) (e : Fin n ≃ {u : V // u ≠ v₀})
    (hint : ∀ k : Fin n, ∃ z : ℤ, treeEdgeWeights hT v₀ w e k = z) :
    cubeBoxVolume (treeEdgeWeights hT v₀ w e) /
        Metric.pNegativeTypeGap 1 (T.WeightedMetric w hT.connected hw) ∈
      Set.range ((↑) : ℤ → ℝ) := by
  rw [cubeBoxVolume_div_pNegativeTypeGap_eq_sum_erase hT v₀ hw hn e]
  choose z hz using hint
  refine ⟨∑ j : Fin n, ∏ k ∈ Finset.univ.erase j, z k, ?_⟩; push_cast; simp_rw [hz]

/-- Edge-finset integrality of `(∏ e, w(e)) / Γ_1(T)` when all edge weights of a nontrivial tree
are integers. -/
theorem prod_edgeWeights_div_pNegativeTypeGap_mem_range_int {V : Type*} [Fintype V]
    {T : SimpleGraph V} [T.LocallyFinite] [Nontrivial V] [Fintype T.edgeSet]
    (hT : T.IsTree) {w : V → V → ℝ} (hw : T.IsPosEdgeWeight w)
    (hint : ∀ edge ∈ T.edgeFinset, ∃ z : ℤ, edgeWeightSym2 w hw edge = z) :
    (∏ edge ∈ T.edgeFinset, edgeWeightSym2 w hw edge) /
        Metric.pNegativeTypeGap 1 (T.WeightedMetric w hT.connected hw) ∈
      Set.range ((↑) : ℤ → ℝ) := by
  classical
  rw [prod_edgeWeights_div_pNegativeTypeGap_eq_sum_erase hT hw]
  let z : Sym2 V → ℤ := fun edge ↦ if h : edge ∈ T.edgeFinset then (hint edge h).choose else 0
  refine ⟨∑ e₀ ∈ T.edgeFinset, ∏ e₁ ∈ T.edgeFinset.erase e₀, z e₁, ?_⟩; push_cast
  refine Finset.sum_congr rfl fun e₀ _ ↦ Finset.prod_congr rfl fun e₁ he₁ ↦ ?_
  have he₁' : e₁ ∈ T.edgeFinset := Finset.mem_of_mem_erase he₁
  dsimp only [z]; split_ifs; exact (hint e₁ he₁').choose_spec.symm

/-- Cube volume to face-volume ratio identity:
`Γ_1(T) / 2 = cubeBoxVolume wVec / cubeTotalFaceVolume wVec` for `1 ≤ n`. -/
theorem pNegativeTypeGap_div_two_eq_cubeBoxVolume_div_cubeTotalFaceVolume {V : Type*} [Fintype V]
    {T : SimpleGraph V} [T.LocallyFinite] (hT : T.IsTree) (v₀ : V)
    {w : V → V → ℝ} (hw : T.IsPosEdgeWeight w) {n : ℕ} (hn : 1 ≤ n)
    (e : Fin n ≃ {u : V // u ≠ v₀}) :
    Metric.pNegativeTypeGap 1 (T.WeightedMetric w hT.connected hw) / 2 =
      cubeBoxVolume (treeEdgeWeights hT v₀ w e) /
        cubeTotalFaceVolume (treeEdgeWeights hT v₀ w e) := by
  let wVec := treeEdgeWeights hT v₀ w e
  have hwVec := isPosWeight_treeEdgeWeights hT v₀ hw e
  have hSinv_pos : 0 < ∑ k : Fin n, (wVec k)⁻¹ := let k₀ : Fin n := ⟨0, hn⟩
    lt_of_lt_of_le (hwVec.inv_pos k₀)
      (Finset.single_le_sum (fun k _ ↦ (hwVec.inv_pos k).le) (Finset.mem_univ k₀))
  have hface_pos : 0 < cubeTotalFaceVolume wVec := by
    rw [cubeTotalFaceVolume_def, ← prod_mul_sum_inv_eq_sum_erase hwVec]
    exact mul_pos zero_lt_two (mul_pos hwVec.prod_pos hSinv_pos)
  rw [pNegativeTypeGap_one_weightedTree_of_weights hT v₀ hw hn e]
  change (∑ k : Fin n, (wVec k)⁻¹)⁻¹ / 2 = cubeBoxVolume wVec / cubeTotalFaceVolume wVec
  have hid : 2 * (cubeBoxVolume wVec * ∑ k : Fin n, (wVec k)⁻¹) = cubeTotalFaceVolume wVec := by
    rw [cubeTotalFaceVolume_def, cubeBoxVolume_def, prod_mul_sum_inv_eq_sum_erase hwVec]
  field_simp [hSinv_pos.ne', hface_pos.ne']; rw [← hid]; simp only [one_div]; ring

/-! ### 6. Non-Degenerate Concrete Witness on `pathGraph 3` -/

private lemma pathGraph_three_edgeFinset :
    (SimpleGraph.pathGraph 3).edgeFinset = {s((0 : Fin 3), 1), s(1, 2)} := by
  ext e; induction e using Sym2.ind with | _ i j =>
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj,
      Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
    fin_cases i <;> fin_cases j <;> decide

private lemma pathGraphThree_sums :
    (∑ edge ∈ (SimpleGraph.pathGraph 3).edgeFinset,
        edgeWeightSym2 SimpleGraph.pathGraphThreeWeight
          SimpleGraph.isPosEdgeWeight_pathGraphThreeWeight edge = 5) ∧
    (∏ edge ∈ (SimpleGraph.pathGraph 3).edgeFinset,
        edgeWeightSym2 SimpleGraph.pathGraphThreeWeight
          SimpleGraph.isPosEdgeWeight_pathGraphThreeWeight edge = 6) ∧
    (∑ edge ∈ (SimpleGraph.pathGraph 3).edgeFinset,
        (edgeWeightSym2 SimpleGraph.pathGraphThreeWeight
          SimpleGraph.isPosEdgeWeight_pathGraphThreeWeight edge)⁻¹ = 5 / 6) := by
  have hne : s((0 : Fin 3), 1) ≠ s(1, 2) := by decide
  rw [pathGraph_three_edgeFinset, Finset.sum_pair hne, Finset.prod_pair hne, Finset.sum_pair hne]
  simp only [edgeWeightSym2_mk, SimpleGraph.pathGraphThreeWeight_def]
  norm_num

/-- Non-degenerate witness: `(pathGraph 3).WeightedMetric pathGraphThreeWeight` has strict
`1`-negative type and exact distance determinant `60`, `M`-constant `5 / 2`, inverse sum `2 / 5`,
cofactor sum `24`, and `1`-gap `6 / 5`. -/
theorem weightedTree_invariants_pathGraphThree :
    let P := (SimpleGraph.pathGraph 3).WeightedMetric SimpleGraph.pathGraphThreeWeight
      (SimpleGraph.isTree_pathGraph_add_one 2).connected
      SimpleGraph.isPosEdgeWeight_pathGraphThreeWeight
    Metric.IsStrictPNegativeType 1 P ∧
      (Metric.distMatrix P).det = 60 ∧
      Metric.finiteQuadMConstant P = 5 / 2 ∧
      ⟪Matrix.toEuclideanLin (Metric.distMatrix P)⁻¹ (EuclideanSpace.allOnes P),
          EuclideanSpace.allOnes P⟫_ℝ = 2 / 5 ∧
      cofSum (Metric.distMatrix P) = 24 ∧
      Metric.pNegativeTypeGap 1 P = 6 / 5 ∧
      (∏ edge ∈ (SimpleGraph.pathGraph 3).edgeFinset,
          edgeWeightSym2 SimpleGraph.pathGraphThreeWeight
            SimpleGraph.isPosEdgeWeight_pathGraphThreeWeight edge) /
        Metric.pNegativeTypeGap 1 P = ((5 : ℤ) : ℝ) := by
  intro P
  have hT := SimpleGraph.isTree_pathGraph_add_one 2
  have hw := SimpleGraph.isPosEdgeWeight_pathGraphThreeWeight
  have hcard : Fintype.card (Fin 3) = 2 + 1 := Fintype.card_fin 3
  obtain ⟨hs, hp, hi⟩ := pathGraphThree_sums
  refine ⟨isStrictPNegativeType_one_weightedTree hT hw, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [det_distMatrix_weightedTree hT hw hcard, hp, hs]; norm_num
  · rw [(quadMConstant_weightedTree hT hw).2, hs]; norm_num
  · rw [inner_inv_distMatrix_allOnes_weightedTree hT hw (by omega) hcard, hs]
  · rw [cofSum_distMatrix_weightedTree hT hw hcard, hp]; norm_num
  · rw [pNegativeTypeGap_one_weightedTree hT hw, hi]; norm_num
  · rw [pNegativeTypeGap_one_weightedTree hT hw, hp, hi]; norm_num

end Papers.arxiv_2404_06684
