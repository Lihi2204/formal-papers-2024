module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sawyer Jack Robertson, "A Comparative Study of Curvature on Trees", arXiv:2412.20661
(source file version_2_rev2.tex, 2025-10-31), https://arxiv.org/abs/2412.20661. Original paper
copyright (c) 2025 Sawyer Jack Robertson, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import PaperLib.Combinatorics.VertexSpan.BridgeMetric
public import Papers.arxiv_2412_20661.Defs

import PaperLib.Combinatorics.SimpleGraph.TreeSplitting

/-!
# Beckmann Flow Formula for 1-Wasserstein Distance on Trees

This module proves that on a finite tree `T`, the oriented incidence matrix `orientedIncMatrix T`
is injective, the linear system `orientedIncMatrix T *ᵥ J = μ - ν` has the unique solution
`J = treePotentialFlow T μ - treePotentialFlow T ν` built from subtree masses across deleted edges,
and consequently the shortest-path 1-Wasserstein distance `T.graphTransportDist μ ν` equals the
`ℓ₁`-norm of this unique edge flow. It also establishes orientation-free forms over `T.edgeFinset`
and ordered adjacent vertex pairs that require no `LinearOrder V`.

## Main declarations

- **Subtree mass and tree potential flow**: `Papers.arxiv_2412_20661.subtreeMass`,
  `Papers.arxiv_2412_20661.subtreeMass_def`, `Papers.arxiv_2412_20661.subtreeMass_eq_sum_ite`,
  `Papers.arxiv_2412_20661.subtreeMass_eq_zero_of_forall`,
  `Papers.arxiv_2412_20661.subtreeMass_eq_sum_of_forall_notMem`,
  `Papers.arxiv_2412_20661.subtreeMass_add_swap`, `Papers.arxiv_2412_20661.subtreeMass_sub_swap`,
  `Papers.arxiv_2412_20661.abs_subtreeMass_sub_comm`,
  `Papers.arxiv_2412_20661.sum_subtreeMass_neighborFinset`,
  `Papers.arxiv_2412_20661.treePotentialFlow`, `Papers.arxiv_2412_20661.treePotentialFlow_def`,
  `Papers.arxiv_2412_20661.treePotentialFlow_apply`.
- **Injectivity of the oriented incidence matrix**:
  `Papers.arxiv_2412_20661.IsTree.orientedIncMatrix_mulVec_injective`.
- **Tree Beckmann flow formula**:
  `Papers.arxiv_2412_20661.IsTree.orientedIncMatrix_mulVec_treePotentialFlow_sub`,
  `Papers.arxiv_2412_20661.IsTree.orientedIncMatrix_mulVec_eq_iff`,
  `Papers.arxiv_2412_20661.IsTree.existsUnique_orientedIncMatrix_mulVec_eq`,
  `Papers.arxiv_2412_20661.IsTree.beckmannFlowDist_eq_sum_abs_treePotentialFlow_sub`,
  `Papers.arxiv_2412_20661.IsTree.graphTransportDist_eq_sum_abs_treePotentialFlow_sub`.
- **Orientation-free edge-sum formulas**: `Papers.arxiv_2412_20661.edgeSubtreeFlowAbs`,
  `Papers.arxiv_2412_20661.edgeSubtreeFlowAbs_def`,
  `Papers.arxiv_2412_20661.edgeSubtreeFlowAbs_mk`,
  `Papers.arxiv_2412_20661.edgeSubtreeFlowAbs_mk_of_adj`,
  `Papers.arxiv_2412_20661.edgeSubtreeFlowAbs_comm`,
  `Papers.arxiv_2412_20661.edgeSubtreeFlowAbs_nonneg`,
  `Papers.arxiv_2412_20661.sum_edgeFinset_edgeSubtreeFlowAbs_eq_half_sum_adj`,
  `Papers.arxiv_2412_20661.IsTree.graphTransportDist_eq_sum_edgeFinset_abs_subtreeMass_sub`,
  `Papers.arxiv_2412_20661.IsTree.graphTransportDist_eq_half_sum_adj_abs_subtreeMass_sub`.

## Source correspondence

Corresponds to `version_2_rev2.tex` (arXiv:2412.20661), Section 3
(`\label{sec:transportation}`):
- `\label{prop:tree-beckmann}`: `subtreeMass`, `treePotentialFlow`,
  `IsTree.orientedIncMatrix_mulVec_injective`,
  `IsTree.orientedIncMatrix_mulVec_treePotentialFlow_sub`,
  `IsTree.orientedIncMatrix_mulVec_eq_iff`,
  `IsTree.existsUnique_orientedIncMatrix_mulVec_eq`,
  `IsTree.beckmannFlowDist_eq_sum_abs_treePotentialFlow_sub`, and
  `IsTree.graphTransportDist_eq_sum_abs_treePotentialFlow_sub`, together with the orientation-free
  restatements `IsTree.graphTransportDist_eq_sum_edgeFinset_abs_subtreeMass_sub` and
  `IsTree.graphTransportDist_eq_half_sum_adj_abs_subtreeMass_sub`.

-/

@[expose] public section

open scoped Matrix
open SimpleGraph

namespace Papers.arxiv_2412_20661

/-! ### 1. Subtree Mass and Tree Potential Flow -/

section SubtreeMass

variable {V : Type*}

/-- The **subtree mass** of `μ : V → ℝ` on the bridge reachability set `T.bridgeReachSet u v` in a
finite graph `T`, defined as the sum of `μ k` over all `k ∈ T.bridgeReachSet u v`. -/
noncomputable def subtreeMass (T : SimpleGraph V) [Fintype V] (μ : V → ℝ) (u v : V) : ℝ := by
  classical
  exact ∑ k ∈ Finset.univ.filter (· ∈ T.bridgeReachSet u v), μ k

/-- Definitional formula for `subtreeMass` with a decidable membership predicate on
`T.bridgeReachSet u v`. -/
theorem subtreeMass_def (T : SimpleGraph V) [Fintype V] (μ : V → ℝ) (u v : V)
    [DecidablePred (· ∈ T.bridgeReachSet u v)] :
    subtreeMass T μ u v = ∑ k ∈ Finset.univ.filter (· ∈ T.bridgeReachSet u v), μ k := by
  unfold subtreeMass
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext k
  simp

/-- Indicator-sum formula for `subtreeMass`. -/
theorem subtreeMass_eq_sum_ite (T : SimpleGraph V) [Fintype V] (μ : V → ℝ) (u v : V)
    [DecidablePred (· ∈ T.bridgeReachSet u v)] :
    subtreeMass T μ u v = ∑ k : V, if k ∈ T.bridgeReachSet u v then μ k else 0 := by
  rw [subtreeMass_def T, Finset.sum_filter]

/-- If `μ` vanishes on `T.bridgeReachSet u v`, then `subtreeMass T μ u v = 0`. -/
theorem subtreeMass_eq_zero_of_forall {T : SimpleGraph V} [Fintype V] {μ : V → ℝ} {u v : V}
    (h : ∀ k ∈ T.bridgeReachSet u v, μ k = 0) :
    subtreeMass T μ u v = 0 := by
  classical
  rw [subtreeMass_def T]
  exact Finset.sum_eq_zero fun k hk ↦ h k (Finset.mem_filter.mp hk).2

/-- If `μ` vanishes outside `T.bridgeReachSet u v`, then `subtreeMass T μ u v` equals the total
mass `∑ k : V, μ k`. -/
theorem subtreeMass_eq_sum_of_forall_notMem {T : SimpleGraph V} [Fintype V] {μ : V → ℝ} {u v : V}
    (h : ∀ k : V, k ∉ T.bridgeReachSet u v → μ k = 0) :
    subtreeMass T μ u v = ∑ k : V, μ k := by
  classical
  rw [subtreeMass_eq_sum_ite T]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : k ∈ T.bridgeReachSet u v
  · simp [hk]
  · simp [hk, h k hk]

/-- In a finite tree `T`, the subtree masses of `μ` on the two sides of any edge `u ~ v` sum to
the total mass `∑ k : V, μ k`. -/
theorem subtreeMass_add_swap {T : SimpleGraph V} [Fintype V] (hT : T.IsTree) (μ : V → ℝ)
    {u v : V} (huv : T.Adj u v) :
    subtreeMass T μ u v + subtreeMass T μ v u = ∑ k : V, μ k := by
  classical
  have hbr : T.IsBridge s(u, v) := hT.isBridge_of_adj huv
  rw [subtreeMass_eq_sum_ite T, subtreeMass_eq_sum_ite T, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr k]
  split_ifs <;> ring

/-- In a finite tree `T`, if `μ` and `ν` have equal total mass over `V`, then swapping the
endpoints of an edge `u ~ v` negates the subtree mass difference
`subtreeMass T μ u v - subtreeMass T ν u v`. -/
theorem subtreeMass_sub_swap {T : SimpleGraph V} [Fintype V] (hT : T.IsTree) {μ ν : V → ℝ}
    (hsum : ∑ k : V, μ k = ∑ k : V, ν k) {u v : V} (huv : T.Adj u v) :
    subtreeMass T μ u v - subtreeMass T ν u v =
      -(subtreeMass T μ v u - subtreeMass T ν v u) := by
  have hμ := subtreeMass_add_swap hT μ huv
  have hν := subtreeMass_add_swap hT ν huv
  linarith

/-- In a finite tree `T`, if `μ` and `ν` have equal total mass over `V`, then the absolute subtree
mass difference `|subtreeMass T μ u v - subtreeMass T ν u v|` is invariant under swapping the
endpoints of an edge `u ~ v`. -/
theorem abs_subtreeMass_sub_comm {T : SimpleGraph V} [Fintype V] (hT : T.IsTree) {μ ν : V → ℝ}
    (hsum : ∑ k : V, μ k = ∑ k : V, ν k) {u v : V} (huv : T.Adj u v) :
    |subtreeMass T μ u v - subtreeMass T ν u v| =
      |subtreeMass T μ v u - subtreeMass T ν v u| := by
  rw [subtreeMass_sub_swap hT hsum huv, abs_neg]

/-- In a finite tree `T`, the sum of `subtreeMass T μ y x` over all neighbors `y` of `x` equals
the total mass `∑ k : V, μ k` minus `μ x`. -/
theorem sum_subtreeMass_neighborFinset {T : SimpleGraph V} [Fintype V] (hT : T.IsTree)
    (μ : V → ℝ) (x : V) [Fintype (T.neighborSet x)] :
    ∑ y ∈ T.neighborFinset x, subtreeMass T μ y x = (∑ k : V, μ k) - μ x := by
  classical
  let f : V → Finset V := fun y ↦ Finset.univ.filter (· ∈ T.bridgeReachSet y x)
  have hdisj : Set.PairwiseDisjoint (T.neighborFinset x : Set V) f := by
    intro y₁ hy₁ y₂ hy₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro k hk₁ hk₂
    have h1 : T.Adj x y₁ := (mem_neighborFinset T x y₁).mp hy₁
    have h2 : T.Adj x y₂ := (mem_neighborFinset T x y₂).mp hy₂
    have hd := hT.pairwise_disjoint_bridgeReachSet_neighborSet x
      (i := ⟨y₁, h1⟩) (j := ⟨y₂, h2⟩) (fun h ↦ hne (congrArg Subtype.val h))
    exact Set.disjoint_left.mp hd (Finset.mem_filter.mp hk₁).2 (Finset.mem_filter.mp hk₂).2
  have hbiUnion : (T.neighborFinset x).biUnion f = Finset.univ.erase x := by
    ext k
    simp only [Finset.mem_biUnion, mem_neighborFinset, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_erase, and_true, f]
    have h := Set.ext_iff.mp (hT.biUnion_bridgeReachSet_neighborSet x) k
    simpa [Set.mem_iUnion, mem_neighborSet] using h
  have hsum : ∑ y ∈ T.neighborFinset x, subtreeMass T μ y x =
      ∑ k ∈ Finset.univ.erase x, μ k := by
    rw [← hbiUnion, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    exact subtreeMass_def T μ y x
  rw [hsum, Finset.sum_erase_eq_sub (Finset.mem_univ x)]

/-- The **tree potential flow** `K_μ : OrientedEdge T → ℝ` associated with `μ : V → ℝ` on a finite
linearly ordered graph `T`, assigning to each oriented edge `e = (i, j)` the subtree mass
`subtreeMass T μ i j`. -/
noncomputable def treePotentialFlow (T : SimpleGraph V) [Fintype V] [LinearOrder V]
    (μ : V → ℝ) (e : OrientedEdge T) : ℝ :=
  subtreeMass T μ e.1.1 e.1.2

/-- Definitional equation for `treePotentialFlow`. -/
theorem treePotentialFlow_def (T : SimpleGraph V) [Fintype V] [LinearOrder V] (μ : V → ℝ) :
    treePotentialFlow T μ = fun e ↦ subtreeMass T μ e.1.1 e.1.2 := rfl

/-- Evaluation of `treePotentialFlow` on an oriented edge. -/
@[simp, grind =]
theorem treePotentialFlow_apply (T : SimpleGraph V) [Fintype V] [LinearOrder V]
    (μ : V → ℝ) (e : OrientedEdge T) :
    treePotentialFlow T μ e = subtreeMass T μ e.1.1 e.1.2 := rfl

end SubtreeMass

/-! ### 2. Injectivity of the Oriented Incidence Matrix on Trees -/

section IncidenceInjectivity

variable {V : Type*}

/-- On a finite linearly ordered tree `T`, the oriented incidence matrix `orientedIncMatrix T`
acts injectively on edge flows `OrientedEdge T → ℝ`. -/
theorem IsTree.orientedIncMatrix_mulVec_injective [Fintype V] [LinearOrder V]
    {T : SimpleGraph V} (hT : T.IsTree) :
    Function.Injective (orientedIncMatrix T).mulVec := by
  classical
  let L : (V → ℝ) →ₗ[ℝ] (OrientedEdge T → ℝ) := (orientedIncMatrix T)ᵀ.mulVecLin
  have hker : LinearMap.ker L = Submodule.span ℝ {fun _ : V ↦ (1 : ℝ)} := by
    ext f
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply,
      Connected.orientedIncMatrix_transpose_mulVec_eq_zero_iff hT.connected,
      Submodule.mem_span_singleton]
    constructor
    · intro hconst
      obtain ⟨v₀⟩ := hT.connected.nonempty
      refine ⟨f v₀, ?_⟩
      ext u
      simp [hconst v₀ u]
    · rintro ⟨c, rfl⟩ u v
      simp
  have hone_ne : (fun _ : V ↦ (1 : ℝ)) ≠ 0 := by
    obtain ⟨v₀⟩ := hT.connected.nonempty
    intro h
    exact one_ne_zero (congrFun h v₀)
  have hker_rank : Module.finrank ℝ (LinearMap.ker L) = 1 := by
    rw [hker, finrank_span_singleton hone_ne]
  have hrn := LinearMap.finrank_range_add_finrank_ker L
  rw [hker_rank, Module.finrank_fintype_fun_eq_card] at hrn
  have hcard : Fintype.card (OrientedEdge T) + 1 = Fintype.card V := by
    rw [card_orientedEdge_eq_card_edgeFinset T]
    exact hT.card_edgeFinset
  have hrange_rank : Module.finrank ℝ (LinearMap.range L) =
      Module.finrank ℝ (OrientedEdge T → ℝ) := by
    rw [Module.finrank_fintype_fun_eq_card]
    omega
  have hrange_top : LinearMap.range L = ⊤ := Submodule.eq_top_of_finrank_eq hrange_rank
  intro J₁ J₂ hJeq
  have hzero : orientedIncMatrix T *ᵥ (J₁ - J₂) = 0 := by
    rw [Matrix.mulVec_sub, hJeq, sub_self]
  apply sub_eq_zero.mp
  ext e
  have hmem : (fun e' : OrientedEdge T ↦ if e' = e then (1 : ℝ) else 0) ∈ LinearMap.range L :=
    hrange_top ▸ Submodule.mem_top
  obtain ⟨f, hf⟩ := LinearMap.mem_range.mp hmem
  have hf' : (orientedIncMatrix T)ᵀ *ᵥ f = fun e' ↦ if e' = e then (1 : ℝ) else 0 := hf
  have hcalc : (J₁ - J₂) e = ∑ i : V, f i * (orientedIncMatrix T *ᵥ (J₁ - J₂)) i := by
    rw [dotProduct_orientedIncMatrix_mulVec T f (J₁ - J₂)]
    calc (J₁ - J₂) e
        = ∑ e' : OrientedEdge T, (if e' = e then (1 : ℝ) else 0) * (J₁ - J₂) e' := by
          simp
      _ = ∑ e' : OrientedEdge T, ((orientedIncMatrix T)ᵀ *ᵥ f) e' * (J₁ - J₂) e' := by
          simp_rw [hf']
      _ = ∑ e' : OrientedEdge T, (f e'.1.1 - f e'.1.2) * (J₁ - J₂) e' := by
          simp_rw [orientedIncMatrix_transpose_mulVec_apply T]
  rw [hcalc, hzero]
  simp

end IncidenceInjectivity

/-! ### 3. Tree Beckmann Transportation Formula -/

section TreeBeckmannFormula

variable {V : Type*}

/-- On a finite linearly ordered tree `T`, if `μ` and `ν` have equal total mass
`∑ k : V, μ k = ∑ k : V, ν k`, then `treePotentialFlow T μ - treePotentialFlow T ν` satisfies
`orientedIncMatrix T *ᵥ (treePotentialFlow T μ - treePotentialFlow T ν) = μ - ν`. -/
theorem IsTree.orientedIncMatrix_mulVec_treePotentialFlow_sub [Fintype V] [LinearOrder V]
    {T : SimpleGraph V} (hT : T.IsTree) {μ ν : V → ℝ}
    (hsum : ∑ k : V, μ k = ∑ k : V, ν k) :
    orientedIncMatrix T *ᵥ (treePotentialFlow T μ - treePotentialFlow T ν) = μ - ν := by
  classical
  ext i
  rw [orientedIncMatrix_mulVec_apply T, Pi.sub_apply]
  have hout :
      ∑ e ∈ Finset.univ.filter (fun e : OrientedEdge T ↦ e.1.1 = i),
          (treePotentialFlow T μ - treePotentialFlow T ν) e =
        ∑ x ∈ (T.neighborFinset i).filter (fun x ↦ i < x),
          -(subtreeMass T μ x i - subtreeMass T ν x i) := by
    refine Finset.sum_nbij (fun e : OrientedEdge T ↦ e.1.2) ?_ ?_ ?_ ?_
    · intro e he
      have h1 : e.1.1 = i := (Finset.mem_filter.mp he).2
      rw [Finset.mem_filter, mem_neighborFinset]
      exact ⟨h1 ▸ e.2.1, h1 ▸ e.2.2⟩
    · intro e₁ he₁ e₂ he₂ h2
      have h1₁ : e₁.1.1 = i := (Finset.mem_filter.mp he₁).2
      have h1₂ : e₂.1.1 = i := (Finset.mem_filter.mp he₂).2
      exact Subtype.ext (Prod.ext (h1₁.trans h1₂.symm) h2)
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_filter, mem_neighborFinset] at hx
      refine ⟨⟨(i, x), hx.1, hx.2⟩, ?_, rfl⟩
      simp
    · intro e he
      have h1 : e.1.1 = i := (Finset.mem_filter.mp he).2
      rw [Pi.sub_apply, treePotentialFlow_apply, treePotentialFlow_apply, h1]
      exact subtreeMass_sub_swap hT hsum (h1 ▸ e.2.1)
  have hin :
      ∑ e ∈ Finset.univ.filter (fun e : OrientedEdge T ↦ e.1.2 = i),
          (treePotentialFlow T μ - treePotentialFlow T ν) e =
        ∑ x ∈ (T.neighborFinset i).filter (fun x ↦ x < i),
          (subtreeMass T μ x i - subtreeMass T ν x i) := by
    refine Finset.sum_nbij (fun e : OrientedEdge T ↦ e.1.1) ?_ ?_ ?_ ?_
    · intro e he
      have h2 : e.1.2 = i := (Finset.mem_filter.mp he).2
      rw [Finset.mem_filter, mem_neighborFinset]
      exact ⟨(h2 ▸ e.2.1).symm, h2 ▸ e.2.2⟩
    · intro e₁ he₁ e₂ he₂ h1
      have h2₁ : e₁.1.2 = i := (Finset.mem_filter.mp he₁).2
      have h2₂ : e₂.1.2 = i := (Finset.mem_filter.mp he₂).2
      exact Subtype.ext (Prod.ext h1 (h2₁.trans h2₂.symm))
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_filter, mem_neighborFinset] at hx
      refine ⟨⟨(x, i), hx.1.symm, hx.2⟩, ?_, rfl⟩
      simp
    · intro e he
      have h2 : e.1.2 = i := (Finset.mem_filter.mp he).2
      rw [Pi.sub_apply, treePotentialFlow_apply, treePotentialFlow_apply, h2]
  have hdisj : Disjoint ((T.neighborFinset i).filter (fun x ↦ i < x))
      ((T.neighborFinset i).filter (fun x ↦ x < i)) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    exact lt_asymm (Finset.mem_filter.mp hx₁).2 (Finset.mem_filter.mp hx₂).2
  have hunion : (T.neighborFinset i).filter (fun x ↦ i < x) ∪
      (T.neighborFinset i).filter (fun x ↦ x < i) = T.neighborFinset i := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, mem_neighborFinset]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      rcases lt_or_gt_of_ne (T.ne_of_adj h) with hlt | hgt
      · exact Or.inl ⟨h, hlt⟩
      · exact Or.inr ⟨h, hgt⟩
  rw [hout, hin, Finset.sum_neg_distrib]
  have hsplit :
      ∑ x ∈ T.neighborFinset i, (subtreeMass T μ x i - subtreeMass T ν x i) =
        (∑ x ∈ (T.neighborFinset i).filter (fun x ↦ i < x),
            (subtreeMass T μ x i - subtreeMass T ν x i)) +
          ∑ x ∈ (T.neighborFinset i).filter (fun x ↦ x < i),
            (subtreeMass T μ x i - subtreeMass T ν x i) := by
    rw [← Finset.sum_union hdisj, hunion]
  have hcomb :
      -(∑ x ∈ (T.neighborFinset i).filter (fun x ↦ i < x),
          (subtreeMass T μ x i - subtreeMass T ν x i)) -
        ∑ x ∈ (T.neighborFinset i).filter (fun x ↦ x < i),
          (subtreeMass T μ x i - subtreeMass T ν x i) =
        -∑ x ∈ T.neighborFinset i, (subtreeMass T μ x i - subtreeMass T ν x i) := by
    rw [hsplit]
    ring
  rw [hcomb, Finset.sum_sub_distrib,
    sum_subtreeMass_neighborFinset hT μ i, sum_subtreeMass_neighborFinset hT ν i]
  linarith

/-- On a finite linearly ordered tree `T`, for any `μ, ν : V → ℝ` with equal total mass, an edge
flow `J` satisfies `orientedIncMatrix T *ᵥ J = μ - ν` if and only if
`J = treePotentialFlow T μ - treePotentialFlow T ν`. -/
theorem IsTree.orientedIncMatrix_mulVec_eq_iff [Fintype V] [LinearOrder V]
    {T : SimpleGraph V} (hT : T.IsTree) {μ ν : V → ℝ}
    (hsum : ∑ k : V, μ k = ∑ k : V, ν k) (J : OrientedEdge T → ℝ) :
    orientedIncMatrix T *ᵥ J = μ - ν ↔ J = treePotentialFlow T μ - treePotentialFlow T ν := by
  constructor
  · intro hJ
    exact IsTree.orientedIncMatrix_mulVec_injective hT
      (hJ.trans (IsTree.orientedIncMatrix_mulVec_treePotentialFlow_sub hT hsum).symm)
  · rintro rfl
    exact IsTree.orientedIncMatrix_mulVec_treePotentialFlow_sub hT hsum

/-- On a finite linearly ordered tree `T`, the linear system `orientedIncMatrix T *ᵥ J = μ - ν`
admits a unique solution `J` for any two probability weight vectors `μ` and `ν`. -/
theorem IsTree.existsUnique_orientedIncMatrix_mulVec_eq [Fintype V] [LinearOrder V]
    {T : SimpleGraph V} (hT : T.IsTree) {μ ν : V → ℝ}
    (hμ : MeasureTheory.IsWeightVec μ) (hν : MeasureTheory.IsWeightVec ν) :
    ∃! J : OrientedEdge T → ℝ, orientedIncMatrix T *ᵥ J = μ - ν := by
  have hsum : ∑ k : V, μ k = ∑ k : V, ν k := hμ.sum_eq_one.trans hν.sum_eq_one.symm
  exact ⟨treePotentialFlow T μ - treePotentialFlow T ν,
    IsTree.orientedIncMatrix_mulVec_treePotentialFlow_sub hT hsum,
    fun J hJ ↦ (IsTree.orientedIncMatrix_mulVec_eq_iff hT hsum J).mp hJ⟩

/-- On a finite linearly ordered tree `T`, the Beckmann minimum-cost flow distance between any
`μ, ν : V → ℝ` with equal total mass equals the `ℓ₁` norm of
`treePotentialFlow T μ - treePotentialFlow T ν`. -/
theorem IsTree.beckmannFlowDist_eq_sum_abs_treePotentialFlow_sub [Fintype V] [LinearOrder V]
    {T : SimpleGraph V} (hT : T.IsTree) {μ ν : V → ℝ}
    (hsum : ∑ k : V, μ k = ∑ k : V, ν k) :
    beckmannFlowDist T μ ν =
      ∑ e : OrientedEdge T, |treePotentialFlow T μ e - treePotentialFlow T ν e| := by
  rw [beckmannFlowDist_def T]
  have hset :
      { r : ℝ | ∃ J : OrientedEdge T → ℝ, orientedIncMatrix T *ᵥ J = μ - ν ∧
          r = ∑ e : OrientedEdge T, |J e| } =
        {∑ e : OrientedEdge T, |treePotentialFlow T μ e - treePotentialFlow T ν e|} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨J, hJ, rfl⟩
      rw [(IsTree.orientedIncMatrix_mulVec_eq_iff hT hsum J).mp hJ]
      simp only [Pi.sub_apply]
    · rintro rfl
      refine ⟨treePotentialFlow T μ - treePotentialFlow T ν,
        IsTree.orientedIncMatrix_mulVec_treePotentialFlow_sub hT hsum, ?_⟩
      simp only [Pi.sub_apply]
  rw [hset, csInf_singleton]

/-- **Tree Beckmann transportation formula**: on a finite linearly ordered tree `T`, the
shortest-path 1-Wasserstein distance between two probability weight vectors `μ` and `ν` equals
`∑ e : OrientedEdge T, |treePotentialFlow T μ e - treePotentialFlow T ν e|`. -/
theorem IsTree.graphTransportDist_eq_sum_abs_treePotentialFlow_sub [Fintype V] [LinearOrder V]
    {T : SimpleGraph V} (hT : T.IsTree) {μ ν : V → ℝ}
    (hμ : MeasureTheory.IsWeightVec μ) (hν : MeasureTheory.IsWeightVec ν) :
    T.graphTransportDist μ ν =
      ∑ e : OrientedEdge T, |treePotentialFlow T μ e - treePotentialFlow T ν e| := by
  rw [← Connected.beckmannFlowDist_eq_graphTransportDist hT.connected hμ hν]
  exact IsTree.beckmannFlowDist_eq_sum_abs_treePotentialFlow_sub hT
    (hμ.sum_eq_one.trans hν.sum_eq_one.symm)

end TreeBeckmannFormula

/-! ### 4. Orientation-Free Edge-Sum Formulas -/

section OrientationFree

variable {V : Type*}

/-- The **symmetrized absolute subtree mass difference** across an unordered pair `e = s(u, v)`
in a finite graph `T`, defined as half the sum of `|subtreeMass T μ u v - subtreeMass T ν u v|`
and `|subtreeMass T μ v u - subtreeMass T ν v u|`. On an edge of a tree with equal total masses
`∑ k, μ k = ∑ k, ν k`, this coincides with `|subtreeMass T μ u v - subtreeMass T ν u v|`. -/
noncomputable def edgeSubtreeFlowAbs (T : SimpleGraph V) [Fintype V] (μ ν : V → ℝ)
    (e : Sym2 V) : ℝ :=
  Sym2.lift
    ⟨fun u v ↦
      (1 / 2 : ℝ) *
        (|subtreeMass T μ u v - subtreeMass T ν u v| +
          |subtreeMass T μ v u - subtreeMass T ν v u|),
      fun u v ↦ by ring⟩
    e

/-- Definitional equation for `edgeSubtreeFlowAbs`. -/
theorem edgeSubtreeFlowAbs_def (T : SimpleGraph V) [Fintype V] (μ ν : V → ℝ) (e : Sym2 V) :
    edgeSubtreeFlowAbs T μ ν e =
      Sym2.lift
        ⟨fun u v ↦
          (1 / 2 : ℝ) *
            (|subtreeMass T μ u v - subtreeMass T ν u v| +
              |subtreeMass T μ v u - subtreeMass T ν v u|),
          fun u v ↦ by ring⟩
        e := rfl

/-- Evaluation of `edgeSubtreeFlowAbs` on an unordered pair `s(u, v)`. -/
@[simp, grind =]
theorem edgeSubtreeFlowAbs_mk (T : SimpleGraph V) [Fintype V] (μ ν : V → ℝ) (u v : V) :
    edgeSubtreeFlowAbs T μ ν s(u, v) =
      (1 / 2 : ℝ) *
        (|subtreeMass T μ u v - subtreeMass T ν u v| +
          |subtreeMass T μ v u - subtreeMass T ν v u|) := rfl

/-- On any edge `u ~ v` of a finite tree `T`, if `μ` and `ν` have equal total mass over `V`, then
`edgeSubtreeFlowAbs T μ ν s(u, v)` equals `|subtreeMass T μ u v - subtreeMass T ν u v|`. -/
theorem edgeSubtreeFlowAbs_mk_of_adj {T : SimpleGraph V} [Fintype V] (hT : T.IsTree)
    {μ ν : V → ℝ} (hsum : ∑ k : V, μ k = ∑ k : V, ν k) {u v : V} (huv : T.Adj u v) :
    edgeSubtreeFlowAbs T μ ν s(u, v) = |subtreeMass T μ u v - subtreeMass T ν u v| := by
  rw [edgeSubtreeFlowAbs_mk, abs_subtreeMass_sub_comm hT hsum huv]
  ring

/-- Symmetry of `edgeSubtreeFlowAbs` in `μ` and `ν`. -/
theorem edgeSubtreeFlowAbs_comm (T : SimpleGraph V) [Fintype V] (μ ν : V → ℝ) (e : Sym2 V) :
    edgeSubtreeFlowAbs T μ ν e = edgeSubtreeFlowAbs T ν μ e := by
  induction e using Sym2.ind with
  | _ u v =>
    simp only [edgeSubtreeFlowAbs_mk, abs_sub_comm]

/-- Nonnegativity of `edgeSubtreeFlowAbs`. -/
theorem edgeSubtreeFlowAbs_nonneg (T : SimpleGraph V) [Fintype V] (μ ν : V → ℝ) (e : Sym2 V) :
    0 ≤ edgeSubtreeFlowAbs T μ ν e := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [edgeSubtreeFlowAbs_mk]
    positivity

/-- Double-counting identity: on any finite graph `T`, the sum of `edgeSubtreeFlowAbs T μ ν e`
over `T.edgeFinset` equals half the sum of `|subtreeMass T μ u v - subtreeMass T ν u v|` over
all ordered adjacent vertex pairs `(u, v)`. -/
theorem sum_edgeFinset_edgeSubtreeFlowAbs_eq_half_sum_adj [Fintype V] (T : SimpleGraph V)
    [Fintype T.edgeSet] [DecidableRel T.Adj] (μ ν : V → ℝ) :
    ∑ e ∈ T.edgeFinset, edgeSubtreeFlowAbs T μ ν e =
      (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
        if T.Adj u v then |subtreeMass T μ u v - subtreeMass T ν u v| else 0 := by
  classical
  have hdouble :
      ∑ u : V, ∑ v : V,
          (if T.Adj u v then |subtreeMass T μ u v - subtreeMass T ν u v| else 0) =
        ∑ p ∈ (Finset.univ : Finset (V × V)).filter (fun p ↦ T.Adj p.1 p.2),
          |subtreeMass T μ p.1 p.2 - subtreeMass T ν p.1 p.2| := by
    rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
  rw [hdouble]
  have hmaps : ∀ p ∈ (Finset.univ : Finset (V × V)).filter (fun p ↦ T.Adj p.1 p.2),
      s(p.1, p.2) ∈ T.edgeFinset := by
    intro p hp
    exact (T.mem_edgeFinset).mpr (Finset.mem_filter.mp hp).2
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ a b =>
    have hab : T.Adj a b := (T.mem_edgeFinset).mp he
    have hne : a ≠ b := T.ne_of_adj hab
    have hfib : ((Finset.univ : Finset (V × V)).filter (fun p ↦ T.Adj p.1 p.2)).filter
        (fun p ↦ s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
      constructor
      · exact fun h ↦ h.2
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨hab, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨hab.symm, Or.inr ⟨rfl, rfl⟩⟩
    rw [hfib, Finset.sum_pair (by intro h; exact hne (Prod.mk.inj h).1), edgeSubtreeFlowAbs_mk]

/-- Orientation-free tree Beckmann formula over `T.edgeFinset`: on a finite tree `T` (with no
linear order assumed on `V`), the shortest-path 1-Wasserstein distance between probability weight
vectors `μ` and `ν` equals `∑ e ∈ T.edgeFinset, edgeSubtreeFlowAbs T μ ν e`. -/
theorem IsTree.graphTransportDist_eq_sum_edgeFinset_abs_subtreeMass_sub [Fintype V]
    {T : SimpleGraph V} [Fintype T.edgeSet] (hT : T.IsTree) {μ ν : V → ℝ}
    (hμ : MeasureTheory.IsWeightVec μ) (hν : MeasureTheory.IsWeightVec ν) :
    T.graphTransportDist μ ν = ∑ e ∈ T.edgeFinset, edgeSubtreeFlowAbs T μ ν e := by
  have heV : Nonempty (V ≃ Fin (Fintype.card V)) := by
    classical
    exact ⟨Fintype.equivFin V⟩
  obtain ⟨eV⟩ := heV
  let _ : LinearOrder V := LinearOrder.lift' eV eV.injective
  have hsum : ∑ k : V, μ k = ∑ k : V, ν k := hμ.sum_eq_one.trans hν.sum_eq_one.symm
  rw [IsTree.graphTransportDist_eq_sum_abs_treePotentialFlow_sub hT hμ hν]
  have hval : ∀ e : OrientedEdge T,
      |treePotentialFlow T μ e - treePotentialFlow T ν e| =
        edgeSubtreeFlowAbs T μ ν (orientedEdgeEquivEdgeSet T e).1 := by
    intro e
    rw [treePotentialFlow_apply, treePotentialFlow_apply, orientedEdgeEquivEdgeSet_apply,
      edgeSubtreeFlowAbs_mk_of_adj hT hsum e.2.1]
  calc ∑ e : OrientedEdge T, |treePotentialFlow T μ e - treePotentialFlow T ν e|
      = ∑ e : OrientedEdge T, edgeSubtreeFlowAbs T μ ν (orientedEdgeEquivEdgeSet T e).1 :=
        Finset.sum_congr rfl fun e _ ↦ hval e
    _ = ∑ e : T.edgeSet, edgeSubtreeFlowAbs T μ ν e.1 :=
        Fintype.sum_equiv (orientedEdgeEquivEdgeSet T) _ _ fun _ ↦ rfl
    _ = ∑ e ∈ T.edgeFinset, edgeSubtreeFlowAbs T μ ν e := by
        refine Finset.sum_nbij (fun e : T.edgeSet ↦ e.1) ?_ ?_ ?_ fun _ _ ↦ rfl
        · exact fun e _ ↦ (T.mem_edgeFinset).mpr e.2
        · exact fun e₁ _ e₂ _ h ↦ Subtype.ext h
        · exact fun e he ↦ ⟨⟨e, (T.mem_edgeFinset).mp he⟩, Finset.mem_univ _, rfl⟩

/-- Orientation-free tree Beckmann formula over ordered adjacent pairs: on a finite tree `T`
(with no linear order assumed on `V`), the shortest-path 1-Wasserstein distance between probability
weight vectors `μ` and `ν` equals half the sum of `|subtreeMass T μ u v - subtreeMass T ν u v|`
over all adjacent pairs `(u, v)`. -/
theorem IsTree.graphTransportDist_eq_half_sum_adj_abs_subtreeMass_sub [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {μ ν : V → ℝ}
    (hμ : MeasureTheory.IsWeightVec μ) (hν : MeasureTheory.IsWeightVec ν) :
    T.graphTransportDist μ ν =
      (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
        if T.Adj u v then |subtreeMass T μ u v - subtreeMass T ν u v| else 0 := by
  have hfin : Nonempty (Fintype T.edgeSet) := by
    classical
    exact ⟨inferInstance⟩
  obtain ⟨_⟩ := hfin
  rw [IsTree.graphTransportDist_eq_sum_edgeFinset_abs_subtreeMass_sub hT hμ hν,
    sum_edgeFinset_edgeSubtreeFlowAbs_eq_half_sum_adj T]

end OrientationFree

end Papers.arxiv_2412_20661
