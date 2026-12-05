module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rayan Harfouche, Giovanni Piccioli, and Lenka Zdeborová, "Integer Traffic Assignment Problem:
Algorithms and Insights on Random Graphs", arXiv:2405.10763 (v1), https://arxiv.org/abs/2405.10763,
DOI 10.1103/PhysRevE.111.014316 (Physical Review E 111.1, 2025: 014316). Original paper copyright
(c) 2024 the authors, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2405_10763.Defs
public import Mathlib.Analysis.Convex.Function

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Topology.Order.Compact

/-!
# Convexity and Concavity Properties of TAP and ITAP

This module formalizes the convex (repulsive) and concave (attractive) structural results for the
Traffic Assignment Problem (TAP) and Integer Traffic Assignment Problem (ITAP) from Sections 1.3.1
and 1.3.2 of Harfouche, Piccioli, and Zdeborová (`arXiv:2405.10763v1`):

- **Repulsive / Convex Case**:
  - Convexity of the congestion energy `energy G φ` on the nonnegative orthant (`energy_convexOn`)
    and on TAP feasible edge flows (`energy_convexOn_tapFeasible`).
  - Equivalence between TAP local and global minima under convex edge costs
    (`isTapGlobalMin_of_isTapLocalMin_of_convex`), and existence of TAP global minima for
    continuous edge costs via compactness of the feasible path-flow polytope
    (`exists_tapGlobalMin`).
  - Uniqueness of optimal TAP edge flows under strict convexity
    (`tapGlobalMin_edgeFlow_eqOn_of_strictConvex`, `tapGlobalMin_edgeFlow_eq_of_strictConvex`),
    together with a linear convex increasing counterexample on `C_4` showing edge-flow
    non-uniqueness when strict convexity is omitted
    (`tapOptimalEdgeFlow_nonunique_of_convex_counterexample`), and a quadratic strictly convex
    example on `C_4` exhibiting non-unique optimal path flows
    (`tapOptimalPathFlow_nonunique_quadratic`).
- **Attractive / Concave Case**:
  - Concavity of `energy G φ` on the nonnegative orthant (`energy_concaveOn`) and absence of path
    splitting (`supportPathCount h x y = 1` and `∃! p, 0 < h.flow x y p`) at any TAP local minimum
    under strict concavity (`tapLocalMin_no_splitting_of_strictConcave`,
    `tapLocalMin_existsUnique_pos_flow_of_strictConcave`), together with a linear concave
    counterexample on `C_4` when strict concavity is omitted
    (`tapLocalMin_splitting_of_concave_counterexample`).
  - Single-path integer domination of arbitrary continuous TAP path flows under general concavity
    (`exists_singlePath_tapPathFlow_le_of_concave`), yielding equality of ITAP and TAP global
    optima (`exists_itapGlobalMin_eq_tapGlobalMin_of_concave`).

## Main declarations

- `Papers.arxiv_2405_10763.energy_convexOn`
- `Papers.arxiv_2405_10763.energy_concaveOn`
- `Papers.arxiv_2405_10763.energy_convexOn_tapFeasible`
- `Papers.arxiv_2405_10763.isTapGlobalMin_of_isTapLocalMin_of_convex`
- `Papers.arxiv_2405_10763.exists_tapGlobalMin`
- `Papers.arxiv_2405_10763.tapGlobalMin_edgeFlow_eqOn_of_strictConvex`
- `Papers.arxiv_2405_10763.tapGlobalMin_edgeFlow_eq_of_strictConvex`
- `Papers.arxiv_2405_10763.tapOptimalEdgeFlow_nonunique_of_convex_counterexample`
- `Papers.arxiv_2405_10763.tapOptimalPathFlow_nonunique_quadratic`
- `Papers.arxiv_2405_10763.tapLocalMin_no_splitting_of_strictConcave`
- `Papers.arxiv_2405_10763.tapLocalMin_existsUnique_pos_flow_of_strictConcave`
- `Papers.arxiv_2405_10763.tapLocalMin_splitting_of_concave_counterexample`
- `Papers.arxiv_2405_10763.exists_singlePath_tapPathFlow_le_of_concave`
- `Papers.arxiv_2405_10763.exists_itapGlobalMin_eq_tapGlobalMin_of_concave`

## Source correspondence

From `main.tex` (`arXiv:2405.10763v1`, Sections 1.3.1–1.3.2):
- Section 1.3.1 (Theorem 1.3.1(1)): `Papers.arxiv_2405_10763.energy_convexOn`,
  `Papers.arxiv_2405_10763.energy_convexOn_tapFeasible`,
  `Papers.arxiv_2405_10763.isTapGlobalMin_of_isTapLocalMin_of_convex`,
  `Papers.arxiv_2405_10763.exists_tapGlobalMin`
- Section 1.3.1 (Theorem 1.3.1(3)):
  `Papers.arxiv_2405_10763.tapOptimalPathFlow_nonunique_quadratic`
- Section 1.3.1 (Theorem 1.3.1(4), repaired & sharpness counterexample):
  `Papers.arxiv_2405_10763.tapGlobalMin_edgeFlow_eqOn_of_strictConvex`,
  `Papers.arxiv_2405_10763.tapGlobalMin_edgeFlow_eq_of_strictConvex`,
  `Papers.arxiv_2405_10763.tapOptimalEdgeFlow_nonunique_of_convex_counterexample`
- Section 1.3.2 (`\label{prop:no_flow_splitting_concave}`, repaired & sharpness counterexample):
  `Papers.arxiv_2405_10763.tapLocalMin_no_splitting_of_strictConcave`,
  `Papers.arxiv_2405_10763.tapLocalMin_existsUnique_pos_flow_of_strictConcave`,
  `Papers.arxiv_2405_10763.tapLocalMin_splitting_of_concave_counterexample`
- Section 1.3.2 (TAP = ITAP under concavity):
  `Papers.arxiv_2405_10763.exists_singlePath_tapPathFlow_le_of_concave`,
  `Papers.arxiv_2405_10763.exists_itapGlobalMin_eq_tapGlobalMin_of_concave`

## Formalization Notes

- In Section 1.3.1 (`arXiv:2405.10763v1`), part (4) of the convexity theorem asserts uniqueness of
  optimal TAP edge flows for arbitrary convex `φ`; this requires strict convexity of `φ` on
  `[0, ∞)` (`tapGlobalMin_edgeFlow_eq_of_strictConvex`) and fails for linear `φ(x) = x`
  (`tapOptimalEdgeFlow_nonunique_of_convex_counterexample`).
- In Section 1.3.2 (`arXiv:2405.10763v1`), `\label{prop:no_flow_splitting_concave}` asserts that
  every TAP local minimum has `R_{xy} = 1` for arbitrary concave `φ`; this requires strict
  concavity of `φ` on `[0, ∞)` (`tapLocalMin_no_splitting_of_strictConcave`) and fails for
  linear `φ(x) = x` (`tapLocalMin_splitting_of_concave_counterexample`). For general concave `φ`,
  every TAP assignment is still dominated in energy by a single-path ITAP assignment
  (`exists_singlePath_tapPathFlow_le_of_concave`), so TAP and ITAP share a common global minimizer
  (`exists_itapGlobalMin_eq_tapGlobalMin_of_concave`).
-/

@[expose] public section

open Finset
open Papers.arxiv_2405_10763

/-! ### Convexity and concavity of congestion energy -/

private lemma Papers.arxiv_2405_10763.nonnegOnEdges_convex
    {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    Convex ℝ {I : Sym2 V → ℝ | ∀ e ∈ G.edgeFinset, 0 ≤ I e} := by
  intro I₁ hI₁ I₂ hI₂ a b ha hb _ e he
  exact add_nonneg (mul_nonneg ha (hI₁ e he)) (mul_nonneg hb (hI₂ e he))

/-- If the edge-cost nonlinearity `φ` is convex on `[0, ∞)`, then the total congestion energy
`energy G φ` is convex on the cone of edge flows that are nonnegative on `G.edgeFinset`. -/
theorem Papers.arxiv_2405_10763.energy_convexOn
    {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] {φ : ℝ → ℝ}
    (hφ : ConvexOn ℝ (Set.Ici 0) φ) :
    ConvexOn ℝ {I : Sym2 V → ℝ | ∀ e ∈ G.edgeFinset, 0 ≤ I e} (energy G φ) := by
  refine ⟨nonnegOnEdges_convex G, fun I₁ hI₁ I₂ hI₂ a b ha hb hab ↦ ?_⟩
  simp only [energy_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun e he ↦ hφ.2 (hI₁ e he) (hI₂ e he) ha hb hab

/-- If the edge-cost nonlinearity `φ` is concave on `[0, ∞)`, then the total congestion energy
`energy G φ` is concave on the cone of edge flows that are nonnegative on `G.edgeFinset`. -/
theorem Papers.arxiv_2405_10763.energy_concaveOn
    {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] {φ : ℝ → ℝ}
    (hφ : ConcaveOn ℝ (Set.Ici 0) φ) :
    ConcaveOn ℝ {I : Sym2 V → ℝ | ∀ e ∈ G.edgeFinset, 0 ≤ I e} (energy G φ) := by
  refine ⟨nonnegOnEdges_convex G, fun I₁ hI₁ I₂ hI₂ a b ha hb hab ↦ ?_⟩
  simp only [energy_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun e he ↦ hφ.2 (hI₁ e he) (hI₂ e he) ha hb hab

/-- If `φ` is convex on `[0, ∞)`, then `energy G φ` is convex on the set of TAP feasible edge
flows `{I | IsTapFeasibleEdgeFlow G D I}`. -/
theorem Papers.arxiv_2405_10763.energy_convexOn_tapFeasible
    {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (D : V → V → ℝ) {φ : ℝ → ℝ} (hφ : ConvexOn ℝ (Set.Ici 0) φ) :
    ConvexOn ℝ {I : Sym2 V → ℝ | IsTapFeasibleEdgeFlow G D I} (energy G φ) := by
  refine (energy_convexOn G hφ).subset ?_ (isTapFeasibleEdgeFlow_convex G D)
  rintro I ⟨h, rfl⟩ e _
  exact h.edgeFlow_nonneg e

/-- Under convex edge costs `φ` on `[0, ∞)`, every TAP local minimum of `energy G φ` is a TAP
global minimum. -/
theorem Papers.arxiv_2405_10763.isTapGlobalMin_of_isTapLocalMin_of_convex
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {φ : ℝ → ℝ} {D : V → V → ℝ} {I : Sym2 V → ℝ}
    (hφ : ConvexOn ℝ (Set.Ici 0) φ) (hloc : IsTapLocalMin G φ D I) :
    IsTapGlobalMin G φ D I := by
  rw [IsTapLocalMin_def] at hloc
  rw [IsTapGlobalMin_def]
  refine ⟨hloc.1, fun I' hI' ↦ ?_⟩
  obtain ⟨ε, hε_pos, hε_le, hle⟩ := hloc.2 I' hI'
  have hconv := (energy_convexOn_tapFeasible G D hφ).2 hI' hloc.1 hε_pos.le (sub_nonneg.mpr hε_le)
    (add_sub_cancel ε 1)
  have heq : ε • I' + (1 - ε) • I = fun e ↦ ε * I' e + (1 - ε) * I e := rfl
  rw [heq] at hconv
  simp only [smul_eq_mul] at hconv
  have hmul : ε * energy G φ I ≤ ε * energy G φ I' := by linarith
  exact le_of_mul_le_mul_left hmul hε_pos

/-- Whenever `φ` is continuous on `[0, ∞)`, `D` is entrywise nonnegative, and every positive-demand
origin-destination pair is connected by a simple path in `G`, there exists a TAP global minimum of
the congestion energy `energy G φ`. -/
theorem Papers.arxiv_2405_10763.exists_tapGlobalMin
    {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (φ : ℝ → ℝ) (D : V → V → ℝ)
    (hφ : ContinuousOn φ (Set.Ici 0))
    (hD_nonneg : ∀ x y : V, 0 ≤ D x y)
    (hD_conn : ∀ x y : V, 0 < D x y → Nonempty (G.Path x y)) :
    ∃ I : Sym2 V → ℝ, IsTapGlobalMin G φ D I := by
  classical
  let P := (x : V) × (y : V) × G.Path x y
  let K : Set (P → ℝ) :=
    {f : P → ℝ | (∀ z : P, 0 ≤ f z) ∧ ∀ x y : V, ∑ p : G.Path x y, f ⟨x, y, p⟩ = D x y}
  have hKB : K ⊆ Set.pi Set.univ (fun z : P ↦ Set.Icc (0 : ℝ) (D z.1 z.2.1)) := by
    rintro f ⟨hf_nonneg, hf_sum⟩ ⟨x, y, p⟩ _
    refine ⟨hf_nonneg ⟨x, y, p⟩, ?_⟩
    calc
      f ⟨x, y, p⟩ ≤ ∑ q : G.Path x y, f ⟨x, y, q⟩ :=
        Finset.single_le_sum (fun q _ ↦ hf_nonneg ⟨x, y, q⟩) (Finset.mem_univ p)
      _ = D x y := hf_sum x y
  have hK_closed : IsClosed K := by
    have h1 : IsClosed {f : P → ℝ | ∀ z : P, 0 ≤ f z} := by
      rw [show {f : P → ℝ | ∀ z : P, 0 ≤ f z} = ⋂ z : P, {f : P → ℝ | 0 ≤ f z} by ext; simp]
      exact isClosed_iInter fun z ↦ isClosed_le continuous_const (continuous_apply z)
    have h2 : IsClosed {f : P → ℝ | ∀ x y : V, ∑ p : G.Path x y, f ⟨x, y, p⟩ = D x y} := by
      rw [show {f : P → ℝ | ∀ x y : V, ∑ p : G.Path x y, f ⟨x, y, p⟩ = D x y} =
          ⋂ x : V, ⋂ y : V, {f : P → ℝ | ∑ p : G.Path x y, f ⟨x, y, p⟩ = D x y} by ext; simp]
      exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
        isClosed_eq (continuous_finsetSum _ fun p _ ↦ continuous_apply _) continuous_const
    exact h1.inter h2
  have hK_compact : IsCompact K :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hK_closed hKB
  let f₀ : P → ℝ := fun ⟨x, y, p⟩ ↦
    if hpos : 0 < D x y then
      if p = Classical.choice (hD_conn x y hpos) then D x y else 0
    else 0
  have hf₀_mem : f₀ ∈ K := by
    refine ⟨fun ⟨x, y, p⟩ ↦ ?_, fun x y ↦ ?_⟩
    · dsimp only [f₀]
      split_ifs
      · exact hD_nonneg x y
      · exact le_rfl
      · exact le_rfl
    · by_cases hpos : 0 < D x y
      · let p₀ := Classical.choice (hD_conn x y hpos)
        have hcongr :
            (∑ p : G.Path x y, f₀ ⟨x, y, p⟩) =
              ∑ p : G.Path x y, if p = p₀ then D x y else 0 :=
          Finset.sum_congr rfl fun p _ ↦ by simp [f₀, hpos, p₀]
        rw [hcongr, Finset.sum_ite_eq' Finset.univ p₀ (fun _ ↦ D x y)]
        simp
      · have hzero : D x y = 0 := le_antisymm (not_lt.mp hpos) (hD_nonneg x y)
        simp [f₀, hzero]
  let edgeFlowVec : (P → ℝ) → Sym2 V → ℝ := fun f e ↦
    ∑ x : V, ∑ y : V, ∑ p : G.Path x y, pathEdgeIndicator p e * f ⟨x, y, p⟩
  have hedge_cont : ∀ e : Sym2 V, Continuous (fun f : P → ℝ ↦ edgeFlowVec f e) := fun e ↦
    continuous_finsetSum _ fun x _ ↦ continuous_finsetSum _ fun y _ ↦
      continuous_finsetSum _ fun p _ ↦ continuous_const.mul (continuous_apply (⟨x, y, p⟩ : P))
  have hedge_maps : ∀ e : Sym2 V, Set.MapsTo (fun f : P → ℝ ↦ edgeFlowVec f e) K (Set.Ici 0) := by
    intro e f hf
    refine Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦ Finset.sum_nonneg fun p _ ↦ ?_
    exact mul_nonneg (pathEdgeIndicator_nonneg p e) (hf.1 ⟨x, y, p⟩)
  have henergy_cont : ContinuousOn (fun f : P → ℝ ↦ energy G φ (edgeFlowVec f)) K := by
    simp_rw [energy_def]
    exact continuousOn_finsetSum _ fun e _ ↦
      hφ.comp (hedge_cont e).continuousOn (hedge_maps e)
  obtain ⟨fStar, hfStar_mem, hfStar_min⟩ :=
    hK_compact.exists_isMinOn ⟨f₀, hf₀_mem⟩ henergy_cont
  let hStar : TapPathFlow G D := {
    flow := fun x y p ↦ fStar ⟨x, y, p⟩
    nonneg := fun x y p ↦ hfStar_mem.1 ⟨x, y, p⟩
    demand_eq := hfStar_mem.2
  }
  have hedgeStar : hStar.edgeFlow = edgeFlowVec fStar := by
    ext e
    rw [TapPathFlow.edgeFlow_def]
  refine ⟨hStar.edgeFlow, ⟨hStar, rfl⟩, fun I' hI' ↦ ?_⟩
  obtain ⟨h', rfl⟩ := (IsTapFeasibleEdgeFlow_def G D I').mp hI'
  let f' : P → ℝ := fun z ↦ h'.flow z.1 z.2.1 z.2.2
  have hf'_mem : f' ∈ K := ⟨fun z ↦ h'.nonneg z.1 z.2.1 z.2.2, h'.demand_eq⟩
  have hedge' : h'.edgeFlow = edgeFlowVec f' := by
    ext e
    rw [TapPathFlow.edgeFlow_def]
  rw [hedgeStar, hedge']
  exact hfStar_min hf'_mem

/-- Under strictly convex edge costs `φ` on `[0, ∞)`, any two TAP global minima agree on every edge
in `G.edgeFinset`. -/
theorem Papers.arxiv_2405_10763.tapGlobalMin_edgeFlow_eqOn_of_strictConvex
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {φ : ℝ → ℝ} {D : V → V → ℝ} {I₁ I₂ : Sym2 V → ℝ}
    (hφ : StrictConvexOn ℝ (Set.Ici 0) φ)
    (h₁ : IsTapGlobalMin G φ D I₁) (h₂ : IsTapGlobalMin G φ D I₂) :
    ∀ e ∈ G.edgeFinset, I₁ e = I₂ e := by
  by_contra hne
  push Not at hne
  obtain ⟨e₀, he₀, he₀_ne⟩ := hne
  obtain ⟨p₁, rfl⟩ := h₁.1
  obtain ⟨p₂, rfl⟩ := h₂.1
  let Imid : Sym2 V → ℝ := (1 / 2 : ℝ) • p₁.edgeFlow + (1 / 2 : ℝ) • p₂.edgeFlow
  have hImid_feas : IsTapFeasibleEdgeFlow G D Imid :=
    (isTapFeasibleEdgeFlow_convex G D)
      ⟨p₁, rfl⟩ ⟨p₂, rfl⟩ (by norm_num) (by norm_num) (by norm_num)
  have hstrict : energy G φ Imid < (1 / 2 : ℝ) * energy G φ p₁.edgeFlow +
      (1 / 2 : ℝ) * energy G φ p₂.edgeFlow := by
    rw [energy_def, energy_def, energy_def, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_lt_sum (fun e _ ↦ ?_) ⟨e₀, he₀, ?_⟩
    · simp only [Imid, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact hφ.convexOn.2 (p₁.edgeFlow_nonneg e) (p₂.edgeFlow_nonneg e)
        (by norm_num) (by norm_num) (by norm_num)
    · simp only [Imid, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact hφ.2 (p₁.edgeFlow_nonneg e₀) (p₂.edgeFlow_nonneg e₀) he₀_ne
        (by norm_num) (by norm_num) (by norm_num)
  have hle1 : energy G φ p₁.edgeFlow ≤ energy G φ Imid := h₁.2 Imid hImid_feas
  have hle2 : energy G φ p₂.edgeFlow ≤ energy G φ Imid := h₂.2 Imid hImid_feas
  linarith

/-- Under strictly convex edge costs `φ` on `[0, ∞)`, the TAP global minimum edge flow is unique.
This repairs the unguarded uniqueness claim for general convex costs. -/
theorem Papers.arxiv_2405_10763.tapGlobalMin_edgeFlow_eq_of_strictConvex
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {φ : ℝ → ℝ} {D : V → V → ℝ} {I₁ I₂ : Sym2 V → ℝ}
    (hφ : StrictConvexOn ℝ (Set.Ici 0) φ)
    (h₁ : IsTapGlobalMin G φ D I₁) (h₂ : IsTapGlobalMin G φ D I₂) :
    I₁ = I₂ := by
  have hon := tapGlobalMin_edgeFlow_eqOn_of_strictConvex hφ h₁ h₂
  obtain ⟨p₁, rfl⟩ := h₁.1
  obtain ⟨p₂, rfl⟩ := h₂.1
  ext e
  by_cases he : e ∈ G.edgeFinset
  · exact hon e he
  · rw [p₁.edgeFlow_eq_zero_of_notMem_edgeFinset he, p₂.edgeFlow_eq_zero_of_notMem_edgeFinset he]

/-! ### Four-cycle witnesses and sharpness counterexamples -/

private def Papers.arxiv_2405_10763.c4Path012 : (SimpleGraph.cycleGraph 4).Path 0 2 :=
  ⟨@SimpleGraph.Walk.cons _ _ 0 1 2 (by decide)
    (@SimpleGraph.Walk.cons _ _ 1 2 2 (by decide) SimpleGraph.Walk.nil),
    by simp [SimpleGraph.Walk.cons_isPath_iff]⟩

private def Papers.arxiv_2405_10763.c4Path032 : (SimpleGraph.cycleGraph 4).Path 0 2 :=
  ⟨@SimpleGraph.Walk.cons _ _ 0 3 2 (by decide)
    (@SimpleGraph.Walk.cons _ _ 3 2 2 (by decide) SimpleGraph.Walk.nil),
    by simp [SimpleGraph.Walk.cons_isPath_iff]⟩

private def Papers.arxiv_2405_10763.c4Path210 : (SimpleGraph.cycleGraph 4).Path 2 0 :=
  ⟨c4Path012.1.reverse, c4Path012.2.reverse⟩

private def Papers.arxiv_2405_10763.c4Path230 : (SimpleGraph.cycleGraph 4).Path 2 0 :=
  ⟨c4Path032.1.reverse, c4Path032.2.reverse⟩

private lemma Papers.arxiv_2405_10763.c4Path_0_2_eq
    (p : (SimpleGraph.cycleGraph 4).Path 0 2) :
    p = c4Path012 ∨ p = c4Path032 := by
  rcases p with ⟨w, hw⟩
  cases w with
  | @cons _ v₁ _ hadj₁ w₁ =>
    cases w₁ with
    | nil => exact False.elim ((by decide : ¬ (SimpleGraph.cycleGraph 4).Adj 0 2) hadj₁)
    | @cons _ v₂ _ hadj₂ w₂ =>
      have h0_not : (0 : Fin 4) ∉ (SimpleGraph.Walk.cons hadj₂ w₂).support :=
        (SimpleGraph.Walk.cons_isPath_iff hadj₁ _).mp hw |>.2
      have hw₂ : w₂.IsPath := hw.of_cons.of_cons
      fin_cases v₁
      · exact False.elim ((by decide : ¬ (SimpleGraph.cycleGraph 4).Adj 0 0) hadj₁)
      · fin_cases v₂
        · exact False.elim (h0_not (by simp))
        · exact False.elim ((by decide : ¬ (SimpleGraph.cycleGraph 4).Adj 1 1) hadj₂)
        · obtain rfl : w₂ = SimpleGraph.Walk.nil :=
            Subtype.ext_iff.mp (SimpleGraph.Path.loop_eq ⟨w₂, hw₂⟩)
          exact Or.inl rfl
        · exact False.elim ((by decide : ¬ (SimpleGraph.cycleGraph 4).Adj 1 3) hadj₂)
      · exact False.elim ((by decide : ¬ (SimpleGraph.cycleGraph 4).Adj 0 2) hadj₁)
      · fin_cases v₂
        · exact False.elim (h0_not (by simp))
        · exact False.elim ((by decide : ¬ (SimpleGraph.cycleGraph 4).Adj 3 1) hadj₂)
        · obtain rfl : w₂ = SimpleGraph.Walk.nil :=
            Subtype.ext_iff.mp (SimpleGraph.Path.loop_eq ⟨w₂, hw₂⟩)
          exact Or.inr rfl
        · exact False.elim ((by decide : ¬ (SimpleGraph.cycleGraph 4).Adj 3 3) hadj₂)

private lemma Papers.arxiv_2405_10763.c4Path_2_0_eq
    (p : (SimpleGraph.cycleGraph 4).Path 2 0) :
    p = c4Path210 ∨ p = c4Path230 := by
  have hrev : (⟨p.1.reverse, p.2.reverse⟩ : (SimpleGraph.cycleGraph 4).Path 0 2) = c4Path012 ∨
      (⟨p.1.reverse, p.2.reverse⟩ : (SimpleGraph.cycleGraph 4).Path 0 2) = c4Path032 :=
    c4Path_0_2_eq ⟨p.1.reverse, p.2.reverse⟩
  rcases hrev with h | h
  · left
    ext1
    simpa [c4Path210] using congrArg (fun q : (SimpleGraph.cycleGraph 4).Path 0 2 ↦ q.1.reverse) h
  · right
    ext1
    simpa [c4Path230] using congrArg (fun q : (SimpleGraph.cycleGraph 4).Path 0 2 ↦ q.1.reverse) h

private lemma Papers.arxiv_2405_10763.c4_edgeFinset_eq :
    (SimpleGraph.cycleGraph 4).edgeFinset = {s(0, 1), s(1, 2), s(2, 3), s(3, 0)} := by
  ext e
  induction e using Sym2.ind with
  | _ a b => fin_cases a <;> fin_cases b <;> decide

private lemma Papers.arxiv_2405_10763.c4_sum_edges (f : Sym2 (Fin 4) → ℝ) :
    ∑ e ∈ (SimpleGraph.cycleGraph 4).edgeFinset, f e =
      f s(0, 1) + f s(1, 2) + f s(2, 3) + f s(3, 0) := by
  rw [c4_edgeFinset_eq]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

private lemma Papers.arxiv_2405_10763.c4_card_edgeFinset :
    (SimpleGraph.cycleGraph 4).edgeFinset.card = 4 := by
  rw [c4_edgeFinset_eq]
  rw [Finset.card_insert_of_notMem (by decide), Finset.card_insert_of_notMem (by decide),
    Finset.card_insert_of_notMem (by decide), Finset.card_singleton]

private lemma Papers.arxiv_2405_10763.c4Path012_ne_c4Path032 :
    c4Path012 ≠ c4Path032 := by
  intro h
  have hsnd := congrArg (fun p : (SimpleGraph.cycleGraph 4).Path 0 2 ↦ p.1.snd) h
  simp [c4Path012, c4Path032] at hsnd

private lemma Papers.arxiv_2405_10763.c4Path210_ne_c4Path230 :
    c4Path210 ≠ c4Path230 := by
  intro h
  have hsnd := congrArg (fun p : (SimpleGraph.cycleGraph 4).Path 2 0 ↦ p.1.snd) h
  simp [c4Path210, c4Path230, c4Path012, c4Path032] at hsnd

private lemma Papers.arxiv_2405_10763.c4_sum_path_0_2
    (f : (SimpleGraph.cycleGraph 4).Path 0 2 → ℝ) :
    ∑ p : (SimpleGraph.cycleGraph 4).Path 0 2, f p = f c4Path012 + f c4Path032 := by
  classical
  have huniv :
      (Finset.univ : Finset ((SimpleGraph.cycleGraph 4).Path 0 2)) = {c4Path012, c4Path032} := by
    ext p
    simp [c4Path_0_2_eq p]
  have hcongr :
      (∑ p : (SimpleGraph.cycleGraph 4).Path 0 2, f p) =
        ∑ p ∈ ({c4Path012, c4Path032} : Finset ((SimpleGraph.cycleGraph 4).Path 0 2)), f p := by
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    rw [← huniv]
  rw [hcongr, Finset.sum_pair c4Path012_ne_c4Path032]

private lemma Papers.arxiv_2405_10763.c4_sum_path_2_0
    (f : (SimpleGraph.cycleGraph 4).Path 2 0 → ℝ) :
    ∑ p : (SimpleGraph.cycleGraph 4).Path 2 0, f p = f c4Path210 + f c4Path230 := by
  classical
  have huniv :
      (Finset.univ : Finset ((SimpleGraph.cycleGraph 4).Path 2 0)) = {c4Path210, c4Path230} := by
    ext p
    simp [c4Path_2_0_eq p]
  have hcongr :
      (∑ p : (SimpleGraph.cycleGraph 4).Path 2 0, f p) =
        ∑ p ∈ ({c4Path210, c4Path230} : Finset ((SimpleGraph.cycleGraph 4).Path 2 0)), f p := by
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    rw [← huniv]
  rw [hcongr, Finset.sum_pair c4Path210_ne_c4Path230]

private lemma Papers.arxiv_2405_10763.pathEdgeIndicator_c4Path210 (e : Sym2 (Fin 4)) :
    pathEdgeIndicator c4Path210 e = pathEdgeIndicator c4Path012 e := by
  classical
  rw [pathEdgeIndicator_eq_ite, pathEdgeIndicator_eq_ite]
  have heq : (e ∈ (c4Path210 : (SimpleGraph.cycleGraph 4).Walk 2 0).edges) ↔
      (e ∈ (c4Path012 : (SimpleGraph.cycleGraph 4).Walk 0 2).edges) := by
    simp [c4Path210]
  simp [heq]

private lemma Papers.arxiv_2405_10763.pathEdgeIndicator_c4Path230 (e : Sym2 (Fin 4)) :
    pathEdgeIndicator c4Path230 e = pathEdgeIndicator c4Path032 e := by
  classical
  rw [pathEdgeIndicator_eq_ite, pathEdgeIndicator_eq_ite]
  have heq : (e ∈ (c4Path230 : (SimpleGraph.cycleGraph 4).Walk 2 0).edges) ↔
      (e ∈ (c4Path032 : (SimpleGraph.cycleGraph 4).Walk 0 2).edges) := by
    simp [c4Path230]
  simp [heq]

private def Papers.arxiv_2405_10763.c4TapFlow
    (D : Fin 4 → Fin 4 → ℝ) (w012 w032 w210 w230 : ℝ)
    (hw012 : 0 ≤ w012) (hw032 : 0 ≤ w032) (hw210 : 0 ≤ w210) (hw230 : 0 ≤ w230)
    (hD02 : w012 + w032 = D 0 2) (hD20 : w210 + w230 = D 2 0)
    (hD_other : ∀ x y : Fin 4, ¬ (x = 0 ∧ y = 2) → ¬ (x = 2 ∧ y = 0) → D x y = 0) :
    TapPathFlow (SimpleGraph.cycleGraph 4) D where
  flow x y p :=
    if hx : x = 0 then
      if hy : y = 2 then
        if hx ▸ hy ▸ p = c4Path012 then w012 else w032
      else 0
    else if hx2 : x = 2 then
      if hy0 : y = 0 then
        if hx2 ▸ hy0 ▸ p = c4Path210 then w210 else w230
      else 0
    else 0
  nonneg x y p := by
    split_ifs <;> first | exact hw012 | exact hw032 | exact hw210 | exact hw230 | exact le_rfl
  demand_eq x y := by
    by_cases h02 : x = 0 ∧ y = 2
    · obtain ⟨rfl, rfl⟩ := h02
      rw [c4_sum_path_0_2]
      simp [c4Path012_ne_c4Path032.symm, hD02]
    · by_cases h20 : x = 2 ∧ y = 0
      · obtain ⟨rfl, rfl⟩ := h20
        rw [c4_sum_path_2_0]
        simp [c4Path210_ne_c4Path230.symm, hD20]
      · have hzero : D x y = 0 := hD_other x y h02 h20
        rw [hzero]
        refine Finset.sum_eq_zero fun p _ ↦ ?_
        by_cases hx0 : x = 0
        · subst hx0
          have hy2 : y ≠ 2 := fun hy ↦ h02 ⟨rfl, hy⟩
          simp [hy2]
        · by_cases hx2 : x = 2
          · subst hx2
            have hy0 : y ≠ 0 := fun hy ↦ h20 ⟨rfl, hy⟩
            simp [hx0, hy0]
          · simp [hx0, hx2]

private lemma Papers.arxiv_2405_10763.c4TapFlow_edgeFlow
    (D : Fin 4 → Fin 4 → ℝ) (w012 w032 w210 w230 : ℝ)
    (hw012 : 0 ≤ w012) (hw032 : 0 ≤ w032) (hw210 : 0 ≤ w210) (hw230 : 0 ≤ w230)
    (hD02 : w012 + w032 = D 0 2) (hD20 : w210 + w230 = D 2 0)
    (hD_other : ∀ x y : Fin 4, ¬ (x = 0 ∧ y = 2) → ¬ (x = 2 ∧ y = 0) → D x y = 0)
    (e : Sym2 (Fin 4)) :
    (c4TapFlow D w012 w032 w210 w230 hw012 hw032 hw210 hw230 hD02 hD20 hD_other).edgeFlow e =
      (w012 + w210) * pathEdgeIndicator c4Path012 e +
        (w032 + w230) * pathEdgeIndicator c4Path032 e := by
  let h := c4TapFlow D w012 w032 w210 w230 hw012 hw032 hw210 hw230 hD02 hD20 hD_other
  rw [TapPathFlow.edgeFlow_def]
  have hx_split : ∀ g : Fin 4 → ℝ, (∑ x : Fin 4, g x) = g 0 + g 2 + (g 1 + g 3) := by
    intro g
    rw [Fin.sum_univ_four]
    ring
  have h10 : (1 : Fin 4) ≠ 0 := by decide
  have h12 : (1 : Fin 4) ≠ 2 := by decide
  have h30 : (3 : Fin 4) ≠ 0 := by decide
  have h32 : (3 : Fin 4) ≠ 2 := by decide
  have h20 : (2 : Fin 4) ≠ 0 := by decide
  have h1 : ∀ y : Fin 4, (∑ p : (SimpleGraph.cycleGraph 4).Path 1 y,
      pathEdgeIndicator p e * h.flow 1 y p) = 0 := fun y ↦
    Finset.sum_eq_zero fun p _ ↦ by simp [h, c4TapFlow, h10, h12]
  have h3 : ∀ y : Fin 4, (∑ p : (SimpleGraph.cycleGraph 4).Path 3 y,
      pathEdgeIndicator p e * h.flow 3 y p) = 0 := fun y ↦
    Finset.sum_eq_zero fun p _ ↦ by simp [h, c4TapFlow, h30, h32]
  have h0_other : ∀ y : Fin 4, y ≠ 2 → (∑ p : (SimpleGraph.cycleGraph 4).Path 0 y,
      pathEdgeIndicator p e * h.flow 0 y p) = 0 := fun y hy ↦
    Finset.sum_eq_zero fun p _ ↦ by simp [h, c4TapFlow, hy]
  have h2_other : ∀ y : Fin 4, y ≠ 0 → (∑ p : (SimpleGraph.cycleGraph 4).Path 2 y,
      pathEdgeIndicator p e * h.flow 2 y p) = 0 := fun y hy ↦
    Finset.sum_eq_zero fun p _ ↦ by simp [h, c4TapFlow, h20, hy]
  have h0 : (∑ y : Fin 4, ∑ p : (SimpleGraph.cycleGraph 4).Path 0 y,
      pathEdgeIndicator p e * h.flow 0 y p) =
      pathEdgeIndicator c4Path012 e * w012 + pathEdgeIndicator c4Path032 e * w032 := by
    rw [Finset.sum_eq_single (2 : Fin 4) (fun y _ hy ↦ h0_other y hy) (by simp)]
    rw [c4_sum_path_0_2]
    simp [h, c4TapFlow, c4Path012_ne_c4Path032.symm]
  have h2 : (∑ y : Fin 4, ∑ p : (SimpleGraph.cycleGraph 4).Path 2 y,
      pathEdgeIndicator p e * h.flow 2 y p) =
      pathEdgeIndicator c4Path012 e * w210 + pathEdgeIndicator c4Path032 e * w230 := by
    rw [Finset.sum_eq_single (0 : Fin 4) (fun y _ hy ↦ h2_other y hy) (by simp)]
    rw [c4_sum_path_2_0, pathEdgeIndicator_c4Path210, pathEdgeIndicator_c4Path230]
    simp [h, c4TapFlow, h20, c4Path210_ne_c4Path230.symm]
  have h1_sum : (∑ y : Fin 4, ∑ p : (SimpleGraph.cycleGraph 4).Path 1 y,
      pathEdgeIndicator p e * h.flow 1 y p) = 0 := Finset.sum_eq_zero fun y _ ↦ h1 y
  have h3_sum : (∑ y : Fin 4, ∑ p : (SimpleGraph.cycleGraph 4).Path 3 y,
      pathEdgeIndicator p e * h.flow 3 y p) = 0 := Finset.sum_eq_zero fun y _ ↦ h3 y
  rw [hx_split, h0, h2, h1_sum, h3_sum]
  ring

private lemma Papers.arxiv_2405_10763.c4_single_od_sum_edgeFlow
    (h : TapPathFlow (SimpleGraph.cycleGraph 4) (fun x y ↦ if x = 0 ∧ y = 2 then 1 else 0)) :
    ∑ e ∈ (SimpleGraph.cycleGraph 4).edgeFinset, h.edgeFlow e = 2 := by
  rw [h.sum_edgeFlow_eq]
  have h0_other : ∀ y : Fin 4, y ≠ 2 → (∑ p : (SimpleGraph.cycleGraph 4).Path 0 y,
      ((p : (SimpleGraph.cycleGraph 4).Walk 0 y).length : ℝ) * h.flow 0 y p) = 0 := by
    intro y hy
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    have hzero : h.flow 0 y p = 0 := by
      have hsum : ∑ q : (SimpleGraph.cycleGraph 4).Path 0 y, h.flow 0 y q = 0 := by
        simpa [hy] using h.demand_eq 0 y
      exact Finset.sum_eq_zero_iff_of_nonneg (fun q _ ↦ h.nonneg 0 y q) |>.mp hsum p
        (Finset.mem_univ p)
    simp [hzero]
  have hx_other : ∀ x : Fin 4, x ≠ 0 → (∑ y : Fin 4, ∑ p : (SimpleGraph.cycleGraph 4).Path x y,
      ((p : (SimpleGraph.cycleGraph 4).Walk x y).length : ℝ) * h.flow x y p) = 0 := by
    intro x hx
    refine Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun p _ ↦ ?_
    have hzero : h.flow x y p = 0 := by
      have hsum : ∑ q : (SimpleGraph.cycleGraph 4).Path x y, h.flow x y q = 0 := by
        simpa [hx] using h.demand_eq x y
      exact Finset.sum_eq_zero_iff_of_nonneg (fun q _ ↦ h.nonneg x y q) |>.mp hsum p
        (Finset.mem_univ p)
    simp [hzero]
  rw [Finset.sum_eq_single (0 : Fin 4) (fun x _ hx ↦ hx_other x hx) (by simp)]
  rw [Finset.sum_eq_single (2 : Fin 4) (fun y _ hy ↦ h0_other y hy) (by simp)]
  rw [c4_sum_path_0_2]
  have hlen1 : ((c4Path012 : (SimpleGraph.cycleGraph 4).Walk 0 2).length : ℝ) = 2 := by
    norm_num [c4Path012]
  have hlen2 : ((c4Path032 : (SimpleGraph.cycleGraph 4).Walk 0 2).length : ℝ) = 2 := by
    norm_num [c4Path032]
  have hdem : h.flow 0 2 c4Path012 + h.flow 0 2 c4Path032 = 1 := by
    rw [← c4_sum_path_0_2]
    simpa using h.demand_eq 0 2
  rw [hlen1, hlen2]
  linarith

/-- Counterexample to the unguarded edge-flow uniqueness statement when `φ` is merely convex
rather than strictly convex: on `SimpleGraph.cycleGraph 4` with linear convex strictly increasing
`φ(x) = x` (`φ(0) = 0`) and unit demand between antipodal vertices `0` and `2`, two distinct edge
flows both attain the global minimum energy. -/
theorem Papers.arxiv_2405_10763.tapOptimalEdgeFlow_nonunique_of_convex_counterexample :
    let G := SimpleGraph.cycleGraph 4
    let φ : ℝ → ℝ := fun x ↦ x
    let D : Fin 4 → Fin 4 → ℝ := fun x y ↦ if x = 0 ∧ y = 2 then 1 else 0
    ConvexOn ℝ (Set.Ici 0) φ ∧
      StrictMonoOn φ (Set.Ici 0) ∧
      φ 0 = 0 ∧
      ∃ I₁ I₂ : Sym2 (Fin 4) → ℝ,
        IsTapGlobalMin G φ D I₁ ∧ IsTapGlobalMin G φ D I₂ ∧ I₁ ≠ I₂ := by
  intro G φ D
  refine ⟨convexOn_id (convex_Ici 0), fun _ _ _ _ h ↦ h, rfl, ?_⟩
  let h₁ := c4TapFlow D 1 0 0 0 zero_le_one le_rfl le_rfl le_rfl
    (by simp [D]) (by simp [D]) (fun x y h02 _ ↦ by simp [D, h02])
  let h₂ := c4TapFlow D 0 1 0 0 le_rfl zero_le_one le_rfl le_rfl
    (by simp [D]) (by simp [D]) (fun x y h02 _ ↦ by simp [D, h02])
  have henergy : ∀ I', IsTapFeasibleEdgeFlow G D I' → energy G φ I' = 2 := by
    rintro I' ⟨h', rfl⟩
    rw [energy_def]
    exact c4_single_od_sum_edgeFlow h'
  have hmin1 : IsTapGlobalMin G φ D h₁.edgeFlow :=
    ⟨⟨h₁, rfl⟩, fun I' hI' ↦ by rw [henergy _ ⟨h₁, rfl⟩, henergy _ hI']⟩
  have hmin2 : IsTapGlobalMin G φ D h₂.edgeFlow :=
    ⟨⟨h₂, rfl⟩, fun I' hI' ↦ by rw [henergy _ ⟨h₂, rfl⟩, henergy _ hI']⟩
  refine ⟨h₁.edgeFlow, h₂.edgeFlow, hmin1, hmin2, ?_⟩
  intro heq
  have h01 := congrFun heq s(0, 1)
  have he1 : h₁.edgeFlow s(0, 1) = 1 := by
    rw [c4TapFlow_edgeFlow]
    have hp1 : pathEdgeIndicator c4Path012 s(0, 1) = 1 :=
      pathEdgeIndicator_of_mem (by simp [c4Path012])
    have hp2 : pathEdgeIndicator c4Path032 s(0, 1) = 0 :=
      pathEdgeIndicator_of_notMem (by decide)
    rw [hp1, hp2]
    ring
  have he2 : h₂.edgeFlow s(0, 1) = 0 := by
    rw [c4TapFlow_edgeFlow]
    have hp1 : pathEdgeIndicator c4Path012 s(0, 1) = 1 :=
      pathEdgeIndicator_of_mem (by simp [c4Path012])
    have hp2 : pathEdgeIndicator c4Path032 s(0, 1) = 0 :=
      pathEdgeIndicator_of_notMem (by decide)
    rw [hp1, hp2]
    ring
  linarith

/-- Non-uniqueness of optimal TAP path flows under strictly convex costs: on
`SimpleGraph.cycleGraph 4` with strictly convex `φ(x) = x ^ 2` and unit demands between `(0, 2)`
and `(2, 0)`, two distinct `TapPathFlow` assignments achieve the global minimum energy. -/
theorem Papers.arxiv_2405_10763.tapOptimalPathFlow_nonunique_quadratic :
    let G := SimpleGraph.cycleGraph 4
    let φ : ℝ → ℝ := fun x ↦ x ^ 2
    let D : Fin 4 → Fin 4 → ℝ := fun x y ↦ if (x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 0) then 1 else 0
    StrictConvexOn ℝ (Set.Ici 0) φ ∧
      ∃ h₁ h₂ : TapPathFlow G D,
        IsTapGlobalMin G φ D h₁.edgeFlow ∧ IsTapGlobalMin G φ D h₂.edgeFlow ∧ h₁ ≠ h₂ := by
  intro G φ D
  refine ⟨strictConvexOn_pow (by norm_num : 2 ≤ 2), ?_⟩
  let h₁ := c4TapFlow D 1 0 0 1 zero_le_one le_rfl le_rfl zero_le_one
    (by simp [D]) (by simp [D]) (fun x y h02 h20 ↦ by simp [D, h02, h20])
  let h₂ := c4TapFlow D 0 1 1 0 le_rfl zero_le_one zero_le_one le_rfl
    (by simp [D]) (by simp [D]) (fun x y h02 h20 ↦ by simp [D, h02, h20])
  have hlower : ∀ I', IsTapFeasibleEdgeFlow G D I' → 4 ≤ energy G φ I' := by
    rintro I' ⟨h', rfl⟩
    have hsum : ∑ e ∈ G.edgeFinset, h'.edgeFlow e = 4 := by
      rw [h'.sum_edgeFlow_eq]
      have hx_split : ∀ g : Fin 4 → ℝ, (∑ x : Fin 4, g x) = g 0 + g 2 + (g 1 + g 3) := by
        intro g
        rw [Fin.sum_univ_four]
        ring
      have hzero_pair : ∀ x y : Fin 4, ¬ (x = 0 ∧ y = 2) → ¬ (x = 2 ∧ y = 0) →
          (∑ p : G.Path x y, ((p : G.Walk x y).length : ℝ) * h'.flow x y p) = 0 := by
        intro x y h02 h20
        refine Finset.sum_eq_zero fun p _ ↦ ?_
        have hsum0 : ∑ q : G.Path x y, h'.flow x y q = 0 := by
          simpa [D, h02, h20] using h'.demand_eq x y
        have hp0 : h'.flow x y p = 0 :=
          Finset.sum_eq_zero_iff_of_nonneg (fun q _ ↦ h'.nonneg x y q) |>.mp hsum0 p
            (Finset.mem_univ p)
        simp [hp0]
      have h0 : (∑ y : Fin 4, ∑ p : G.Path 0 y,
          ((p : G.Walk 0 y).length : ℝ) * h'.flow 0 y p) = 2 := by
        rw [Finset.sum_eq_single (2 : Fin 4)
          (fun y _ hy ↦ hzero_pair 0 y (fun h02 ↦ hy h02.2) (fun h20 ↦ by cases h20.1))
          (by simp)]
        rw [c4_sum_path_0_2]
        have hlen1 : ((c4Path012 : G.Walk 0 2).length : ℝ) = 2 := by norm_num [c4Path012]
        have hlen2 : ((c4Path032 : G.Walk 0 2).length : ℝ) = 2 := by norm_num [c4Path032]
        have hdem : h'.flow 0 2 c4Path012 + h'.flow 0 2 c4Path032 = 1 := by
          rw [← c4_sum_path_0_2]
          simpa [D] using h'.demand_eq 0 2
        rw [hlen1, hlen2]
        linarith
      have h2 : (∑ y : Fin 4, ∑ p : G.Path 2 y,
          ((p : G.Walk 2 y).length : ℝ) * h'.flow 2 y p) = 2 := by
        rw [Finset.sum_eq_single (0 : Fin 4)
          (fun y _ hy ↦ hzero_pair 2 y (fun h02 ↦ by cases h02.1) (fun h20 ↦ hy h20.2))
          (by simp)]
        rw [c4_sum_path_2_0]
        have hlen1 : ((c4Path210 : G.Walk 2 0).length : ℝ) = 2 := by
          norm_num [c4Path210, c4Path012]
        have hlen2 : ((c4Path230 : G.Walk 2 0).length : ℝ) = 2 := by
          norm_num [c4Path230, c4Path032]
        have hdem : h'.flow 2 0 c4Path210 + h'.flow 2 0 c4Path230 = 1 := by
          rw [← c4_sum_path_2_0]
          simpa [D] using h'.demand_eq 2 0
        rw [hlen1, hlen2]
        linarith
      have h1 : (∑ y : Fin 4, ∑ p : G.Path 1 y,
          ((p : G.Walk 1 y).length : ℝ) * h'.flow 1 y p) = 0 :=
        Finset.sum_eq_zero fun y _ ↦ hzero_pair 1 y (by simp) (by simp)
      have h3 : (∑ y : Fin 4, ∑ p : G.Path 3 y,
          ((p : G.Walk 3 y).length : ℝ) * h'.flow 3 y p) = 0 :=
        Finset.sum_eq_zero fun y _ ↦ hzero_pair 3 y (by simp) (by simp)
      rw [hx_split, h0, h2, h1, h3]
      norm_num
    have hcs : (∑ e ∈ G.edgeFinset, h'.edgeFlow e) ^ 2 ≤
        (G.edgeFinset.card : ℝ) * ∑ e ∈ G.edgeFinset, h'.edgeFlow e ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    have henergy_eq : energy G φ h'.edgeFlow = ∑ e ∈ G.edgeFinset, h'.edgeFlow e ^ 2 :=
      energy_def G φ h'.edgeFlow
    rw [hsum, c4_card_edgeFinset, ← henergy_eq] at hcs
    norm_num at hcs ⊢
    linarith
  have hp1_01 : pathEdgeIndicator c4Path012 s(0, 1) = 1 :=
    pathEdgeIndicator_of_mem (by simp [c4Path012])
  have hp1_12 : pathEdgeIndicator c4Path012 s(1, 2) = 1 :=
    pathEdgeIndicator_of_mem (by simp [c4Path012])
  have hp1_23 : pathEdgeIndicator c4Path012 s(2, 3) = 0 :=
    pathEdgeIndicator_of_notMem (by decide)
  have hp1_30 : pathEdgeIndicator c4Path012 s(3, 0) = 0 :=
    pathEdgeIndicator_of_notMem (by decide)
  have hp2_01 : pathEdgeIndicator c4Path032 s(0, 1) = 0 :=
    pathEdgeIndicator_of_notMem (by decide)
  have hp2_12 : pathEdgeIndicator c4Path032 s(1, 2) = 0 :=
    pathEdgeIndicator_of_notMem (by decide)
  have hp2_23 : pathEdgeIndicator c4Path032 s(2, 3) = 1 :=
    pathEdgeIndicator_of_mem (by simp [c4Path032, Sym2.eq_swap])
  have hp2_30 : pathEdgeIndicator c4Path032 s(3, 0) = 1 :=
    pathEdgeIndicator_of_mem (by simp [c4Path032, Sym2.eq_swap])
  have he1 : energy G φ h₁.edgeFlow = 4 := by
    rw [energy_def, c4_sum_edges]
    dsimp only [φ, h₁]
    simp_rw [c4TapFlow_edgeFlow]
    rw [hp1_01, hp1_12, hp1_23, hp1_30, hp2_01, hp2_12, hp2_23, hp2_30]
    norm_num
  have he2 : energy G φ h₂.edgeFlow = 4 := by
    rw [energy_def, c4_sum_edges]
    dsimp only [φ, h₂]
    simp_rw [c4TapFlow_edgeFlow]
    rw [hp1_01, hp1_12, hp1_23, hp1_30, hp2_01, hp2_12, hp2_23, hp2_30]
    norm_num
  refine ⟨h₁, h₂, ⟨⟨h₁, rfl⟩, fun I' hI' ↦ he1 ▸ hlower I' hI'⟩,
    ⟨⟨h₂, rfl⟩, fun I' hI' ↦ he2 ▸ hlower I' hI'⟩, ?_⟩
  intro heq
  have hflow := congrArg (fun f : TapPathFlow G D ↦ f.flow 0 2 c4Path012) heq
  simp [h₁, h₂, c4TapFlow] at hflow

/-! ### Attractive / concave case: no path splitting and TAP = ITAP equivalence -/

private noncomputable def Papers.arxiv_2405_10763.tapConcentratePair
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {D : V → V → ℝ}
    (h : TapPathFlow G D) (x y : V) (p₀ p₁ : G.Path x y) (hp : p₀ ≠ p₁) :
    TapPathFlow G D where
  flow x' y' q := by
    classical
    exact if hx : x' = x then
      if hy : y' = y then
        if hx ▸ hy ▸ q = p₀ then h.flow x y p₀ + h.flow x y p₁
        else if hx ▸ hy ▸ q = p₁ then 0
        else h.flow x' y' q
      else h.flow x' y' q
    else h.flow x' y' q
  nonneg x' y' q := by
    classical
    split_ifs
    · exact add_nonneg (h.nonneg x y p₀) (h.nonneg x y p₁)
    · exact le_rfl
    · exact h.nonneg x' y' q
    · exact h.nonneg x' y' q
    · exact h.nonneg x' y' q
  demand_eq x' y' := by
    classical
    by_cases hx : x' = x
    · subst hx
      by_cases hy : y' = y
      · subst hy
        simp only [↓reduceDIte]
        have hp₁_mem : p₁ ∈ Finset.univ.erase p₀ :=
          Finset.mem_erase.mpr ⟨hp.symm, Finset.mem_univ _⟩
        have hL :
            (∑ q : G.Path x' y',
              if q = p₀ then h.flow x' y' p₀ + h.flow x' y' p₁
              else if q = p₁ then 0 else h.flow x' y' q) =
              (h.flow x' y' p₀ + h.flow x' y' p₁) +
                (0 + ∑ q ∈ (Finset.univ.erase p₀).erase p₁, h.flow x' y' q) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p₀)]
          simp only [↓reduceIte]
          congr 1
          rw [← Finset.add_sum_erase _ _ hp₁_mem]
          simp only [hp.symm, ↓reduceIte]
          congr 1
          refine Finset.sum_congr rfl fun q hq ↦ ?_
          have hq1 : q ≠ p₁ := (Finset.mem_erase.mp hq).1
          have hq0 : q ≠ p₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1
          simp [hq0, hq1]
        have hR : D x' y' = h.flow x' y' p₀ +
            (h.flow x' y' p₁ + ∑ q ∈ (Finset.univ.erase p₀).erase p₁, h.flow x' y' q) := by
          rw [← h.demand_eq x' y', ← Finset.add_sum_erase _ _ (Finset.mem_univ p₀),
            ← Finset.add_sum_erase _ _ hp₁_mem]
        rw [hL, hR]
        ring
      · have hcongr : (∑ q : G.Path x' y',
            if hx' : x' = x' then
              if hy' : y' = y then
                if hx' ▸ hy' ▸ q = p₀ then h.flow x' y p₀ + h.flow x' y p₁
                else if hx' ▸ hy' ▸ q = p₁ then 0
                else h.flow x' y' q
              else h.flow x' y' q
            else h.flow x' y' q) = ∑ q : G.Path x' y', h.flow x' y' q :=
          Finset.sum_congr rfl fun q _ ↦ by simp [hy]
        rw [hcongr, h.demand_eq]
    · have hcongr : (∑ q : G.Path x' y',
          if hx' : x' = x then
            if hy' : y' = y then
              if hx' ▸ hy' ▸ q = p₀ then h.flow x y p₀ + h.flow x y p₁
              else if hx' ▸ hy' ▸ q = p₁ then 0
              else h.flow x' y' q
            else h.flow x' y' q
          else h.flow x' y' q) = ∑ q : G.Path x' y', h.flow x' y' q :=
        Finset.sum_congr rfl fun q _ ↦ by simp [hx]
      rw [hcongr, h.demand_eq]

private lemma Papers.arxiv_2405_10763.tapConcentratePair_flow_ne_left
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {D : V → V → ℝ} (h : TapPathFlow G D) (x y : V) (p₀ p₁ : G.Path x y) {hp : p₀ ≠ p₁}
    (x' y' : V) (hx : x' ≠ x) (q : G.Path x' y') :
    (tapConcentratePair h x y p₀ p₁ hp).flow x' y' q = h.flow x' y' q := by
  classical
  dsimp only [tapConcentratePair]
  simp [hx]

private lemma Papers.arxiv_2405_10763.tapConcentratePair_flow_ne_right
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {D : V → V → ℝ} (h : TapPathFlow G D) (x y : V) (p₀ p₁ : G.Path x y) {hp : p₀ ≠ p₁}
    (y' : V) (hy : y' ≠ y) (q : G.Path x y') :
    (tapConcentratePair h x y p₀ p₁ hp).flow x y' q = h.flow x y' q := by
  classical
  dsimp only [tapConcentratePair]
  simp [hy]

private lemma Papers.arxiv_2405_10763.tapConcentratePair_flow_self
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {D : V → V → ℝ} (h : TapPathFlow G D) (x y : V) (p₀ p₁ : G.Path x y) {hp : p₀ ≠ p₁}
    (q : G.Path x y) :
    (tapConcentratePair h x y p₀ p₁ hp).flow x y q = by
      classical
      exact if q = p₀ then h.flow x y p₀ + h.flow x y p₁
      else if q = p₁ then 0
      else h.flow x y q := by
  classical
  dsimp only [tapConcentratePair]
  simp only [↓reduceDIte]

private lemma Papers.arxiv_2405_10763.tapConcentratePair_combo
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {D : V → V → ℝ}
    (h : TapPathFlow G D) (x y : V) (p₀ p₁ : G.Path x y) (hp : p₀ ≠ p₁)
    (hc_pos : 0 < h.flow x y p₀ + h.flow x y p₁) (e : Sym2 V) :
    let h₀ := tapConcentratePair h x y p₀ p₁ hp
    let h₁ := tapConcentratePair h x y p₁ p₀ hp.symm
    let c := h.flow x y p₀ + h.flow x y p₁
    (h.flow x y p₀ / c) * h₀.edgeFlow e + (h.flow x y p₁ / c) * h₁.edgeFlow e = h.edgeFlow e := by
  classical
  intro h₀ h₁ c
  rw [TapPathFlow.edgeFlow_def, TapPathFlow.edgeFlow_def, TapPathFlow.edgeFlow_def,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x' _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y' _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hc_ne : c ≠ 0 := hc_pos.ne'
  by_cases hx : x' = x
  · subst hx
    by_cases hy : y' = y
    · subst hy
      dsimp only [h₀, h₁]
      rw [tapConcentratePair_flow_self, tapConcentratePair_flow_self]
      by_cases hq0 : q = p₀
      · subst hq0
        simp only [↓reduceIte, hp, c]
        field_simp [hc_ne]
        ring
      · by_cases hq1 : q = p₁
        · subst hq1
          simp only [↓reduceIte, hp.symm, c]
          field_simp [hc_ne]
          ring
        · simp only [hq0, ↓reduceIte, hq1, c]
          field_simp [hc_ne]
    · dsimp only [h₀, h₁]
      rw [tapConcentratePair_flow_ne_right h _ y p₀ p₁ y' hy q,
        tapConcentratePair_flow_ne_right h _ y p₁ p₀ y' hy q]
      simp only [c]
      field_simp [hc_ne]
  · dsimp only [h₀, h₁]
    rw [tapConcentratePair_flow_ne_left h x y p₀ p₁ x' y' hx q,
      tapConcentratePair_flow_ne_left h x y p₁ p₀ x' y' hx q]
    simp only [c]
    field_simp [hc_ne]

private lemma Papers.arxiv_2405_10763.tapConcentratePair_sub
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {D : V → V → ℝ}
    (h : TapPathFlow G D) (x y : V) (p₀ p₁ : G.Path x y) (hp : p₀ ≠ p₁) (e : Sym2 V) :
    let h₀ := tapConcentratePair h x y p₀ p₁ hp
    let h₁ := tapConcentratePair h x y p₁ p₀ hp.symm
    h₀.edgeFlow e - h₁.edgeFlow e =
      (h.flow x y p₀ + h.flow x y p₁) * (pathEdgeIndicator p₀ e - pathEdgeIndicator p₁ e) := by
  classical
  intro h₀ h₁
  rw [TapPathFlow.edgeFlow_def, TapPathFlow.edgeFlow_def]
  simp_rw [← Finset.sum_sub_distrib]
  have hx_other : ∀ x' : V, x' ≠ x → (∑ y' : V, ∑ q : G.Path x' y',
      (pathEdgeIndicator q e * h₀.flow x' y' q - pathEdgeIndicator q e * h₁.flow x' y' q)) = 0 :=
    fun x' hx' ↦ Finset.sum_eq_zero fun y' _ ↦ Finset.sum_eq_zero fun q _ ↦ by
      dsimp only [h₀, h₁]
      rw [tapConcentratePair_flow_ne_left h x y p₀ p₁ x' y' hx' q,
        tapConcentratePair_flow_ne_left h x y p₁ p₀ x' y' hx' q, sub_self]
  have hy_other : ∀ y' : V, y' ≠ y → (∑ q : G.Path x y',
      (pathEdgeIndicator q e * h₀.flow x y' q - pathEdgeIndicator q e * h₁.flow x y' q)) = 0 :=
    fun y' hy' ↦ Finset.sum_eq_zero fun q _ ↦ by
      dsimp only [h₀, h₁]
      rw [tapConcentratePair_flow_ne_right h x y p₀ p₁ y' hy' q,
        tapConcentratePair_flow_ne_right h x y p₁ p₀ y' hy' q, sub_self]
  rw [Finset.sum_eq_single x (fun x' _ hx' ↦ hx_other x' hx') (by simp)]
  rw [Finset.sum_eq_single y (fun y' _ hy' ↦ hy_other y' hy') (by simp)]
  have hp₁_mem : p₁ ∈ Finset.univ.erase p₀ := Finset.mem_erase.mpr ⟨hp.symm, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p₀), ← Finset.add_sum_erase _ _ hp₁_mem]
  have hrest : (∑ q ∈ (Finset.univ.erase p₀).erase p₁,
      (pathEdgeIndicator q e * h₀.flow x y q - pathEdgeIndicator q e * h₁.flow x y q)) = 0 := by
    refine Finset.sum_eq_zero fun q hq ↦ ?_
    have hq1 : q ≠ p₁ := (Finset.mem_erase.mp hq).1
    have hq0 : q ≠ p₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1
    dsimp only [h₀, h₁]
    rw [tapConcentratePair_flow_self, tapConcentratePair_flow_self]
    simp [hq0, hq1]
  rw [hrest]
  dsimp only [h₀, h₁]
  rw [tapConcentratePair_flow_self, tapConcentratePair_flow_self,
    tapConcentratePair_flow_self, tapConcentratePair_flow_self]
  simp [hp, hp.symm]
  ring

/-- Under strictly concave edge costs `φ` on `[0, ∞)`, no TAP local minimum splits positive
demand across multiple paths: for every `(x, y)` with `0 < D x y`, `supportPathCount h x y = 1`.
This repairs the unguarded no-splitting claim for general concave costs. -/
theorem Papers.arxiv_2405_10763.tapLocalMin_no_splitting_of_strictConcave
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {φ : ℝ → ℝ} {D : V → V → ℝ}
    (hφ : StrictConcaveOn ℝ (Set.Ici 0) φ)
    (h : TapPathFlow G D) (hloc : IsTapLocalMin G φ D h.edgeFlow)
    {x y : V} (hxy : 0 < D x y) :
    supportPathCount h x y = 1 := by
  classical
  rw [supportPathCount_def]
  let S : Finset (G.Path x y) := Finset.univ.filter (fun p : G.Path x y ↦ 0 < h.flow x y p)
  have hS_pos : 0 < S.card := by
    by_contra hzero
    have hcard0 : S.card = 0 := Nat.eq_zero_of_not_pos hzero
    have hS_empty : S = ∅ := Finset.card_eq_zero.mp hcard0
    have hall0 : ∀ p : G.Path x y, h.flow x y p = 0 := by
      intro p
      have hp_not : p ∉ S := hS_empty ▸ Finset.notMem_empty p
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hp_not
      exact le_antisymm hp_not (h.nonneg x y p)
    have hsum0 : D x y = 0 := by
      rw [← h.demand_eq x y]
      exact Finset.sum_eq_zero fun p _ ↦ hall0 p
    linarith
  have hS_le : S.card ≤ 1 := by
    by_contra hgt
    obtain ⟨p₀, hp₀, p₁, hp₁, hp_ne⟩ := Finset.one_lt_card.mp (Nat.lt_of_not_ge hgt)
    have hc₀ : 0 < h.flow x y p₀ := (Finset.mem_filter.mp hp₀).2
    have hc₁ : 0 < h.flow x y p₁ := (Finset.mem_filter.mp hp₁).2
    have hc_pos : 0 < h.flow x y p₀ + h.flow x y p₁ := add_pos hc₀ hc₁
    have hex_edge : ∃ e₀ ∈ G.edgeFinset, pathEdgeIndicator p₀ e₀ ≠ pathEdgeIndicator p₁ e₀ := by
      by_contra hall
      push Not at hall
      apply hp_ne
      refine path_eq_of_pathEdgeIndicator_eq fun e ↦ ?_
      by_cases he : e ∈ G.edgeFinset
      · exact hall e he
      · rw [pathEdgeIndicator_eq_zero_of_notMem_edgeFinset p₀ he,
          pathEdgeIndicator_eq_zero_of_notMem_edgeFinset p₁ he]
    obtain ⟨e₀, he₀, he₀_ne⟩ := hex_edge
    let h₀ := tapConcentratePair h x y p₀ p₁ hp_ne
    let h₁ := tapConcentratePair h x y p₁ p₀ hp_ne.symm
    obtain ⟨ε₀, hε₀_pos, hε₀_le, hle₀⟩ := hloc.2 h₀.edgeFlow ⟨h₀, rfl⟩
    obtain ⟨ε₁, hε₁_pos, hε₁_le, hle₁⟩ := hloc.2 h₁.edgeFlow ⟨h₁, rfl⟩
    let J₀ : Sym2 V → ℝ := fun e ↦ ε₀ * h₀.edgeFlow e + (1 - ε₀) * h.edgeFlow e
    let J₁ : Sym2 V → ℝ := fun e ↦ ε₁ * h₁.edgeFlow e + (1 - ε₁) * h.edgeFlow e
    have hJ₀_nonneg : ∀ e : Sym2 V, 0 ≤ J₀ e := fun e ↦
      add_nonneg (mul_nonneg hε₀_pos.le (h₀.edgeFlow_nonneg e))
        (mul_nonneg (sub_nonneg.mpr hε₀_le) (h.edgeFlow_nonneg e))
    have hJ₁_nonneg : ∀ e : Sym2 V, 0 ≤ J₁ e := fun e ↦
      add_nonneg (mul_nonneg hε₁_pos.le (h₁.edgeFlow_nonneg e))
        (mul_nonneg (sub_nonneg.mpr hε₁_le) (h.edgeFlow_nonneg e))
    let c := h.flow x y p₀ + h.flow x y p₁
    let a := h.flow x y p₀ / c
    let b := h.flow x y p₁ / c
    have ha_pos : 0 < a := div_pos hc₀ hc_pos
    have hb_pos : 0 < b := div_pos hc₁ hc_pos
    have hab : a + b = 1 := by
      simp only [a, b, c]
      rw [← add_div, div_self hc_pos.ne']
    let w₀ := ε₁ * a
    let w₁ := ε₀ * b
    have hw₀_pos : 0 < w₀ := mul_pos hε₁_pos ha_pos
    have hw₁_pos : 0 < w₁ := mul_pos hε₀_pos hb_pos
    have hw_pos : 0 < w₀ + w₁ := add_pos hw₀_pos hw₁_pos
    let α := w₀ / (w₀ + w₁)
    let β := w₁ / (w₀ + w₁)
    have hα_pos : 0 < α := div_pos hw₀_pos hw_pos
    have hβ_pos : 0 < β := div_pos hw₁_pos hw_pos
    have hαβ : α + β = 1 := by
      simp only [α, β]
      rw [← add_div, div_self hw_pos.ne']
    have hcombo_J : ∀ e : Sym2 V, α * J₀ e + β * J₁ e = h.edgeFlow e := by
      intro e
      have hcomb := tapConcentratePair_combo h x y p₀ p₁ hp_ne hc_pos e
      have hcomb' : a * h₀.edgeFlow e + b * h₁.edgeFlow e = h.edgeFlow e := hcomb
      have hw_ne : w₀ + w₁ ≠ 0 := hw_pos.ne'
      simp only [α, β, w₀, w₁, J₀, J₁]
      calc
        ε₁ * a / (ε₁ * a + ε₀ * b) * (ε₀ * h₀.edgeFlow e + (1 - ε₀) * h.edgeFlow e) +
            ε₀ * b / (ε₁ * a + ε₀ * b) * (ε₁ * h₁.edgeFlow e + (1 - ε₁) * h.edgeFlow e)
          = (ε₁ * a * (1 - ε₀) + ε₀ * b * (1 - ε₁)) / (ε₁ * a + ε₀ * b) * h.edgeFlow e +
              (ε₀ * ε₁) / (ε₁ * a + ε₀ * b) * (a * h₀.edgeFlow e + b * h₁.edgeFlow e) := by
                ring
        _ = (ε₁ * a * (1 - ε₀) + ε₀ * b * (1 - ε₁)) / (ε₁ * a + ε₀ * b) * h.edgeFlow e +
              (ε₀ * ε₁) / (ε₁ * a + ε₀ * b) * h.edgeFlow e := by rw [hcomb']
        _ = ((ε₁ * a + ε₀ * b + ε₀ * ε₁ * (1 - (a + b))) / (ε₁ * a + ε₀ * b)) * h.edgeFlow e := by
              ring
        _ = h.edgeFlow e := by rw [hab, sub_self, mul_zero, add_zero, div_self hw_ne, one_mul]
    have hJ_ne : J₀ e₀ ≠ J₁ e₀ := by
      intro hJeq
      have hcomb := tapConcentratePair_combo h x y p₀ p₁ hp_ne hc_pos e₀
      have hcomb' : a * h₀.edgeFlow e₀ + b * h₁.edgeFlow e₀ = h.edgeFlow e₀ := hcomb
      have hdiff_J : J₀ e₀ - J₁ e₀ = (w₀ + w₁) * (h₀.edgeFlow e₀ - h₁.edgeFlow e₀) := by
        simp only [J₀, J₁, w₀, w₁]
        have h1 : h.edgeFlow e₀ = a * h₀.edgeFlow e₀ + b * h₁.edgeFlow e₀ := hcomb'.symm
        rw [h1]
        have h2 : a + b = 1 := hab
        calc
          ε₀ * h₀.edgeFlow e₀ + (1 - ε₀) * (a * h₀.edgeFlow e₀ + b * h₁.edgeFlow e₀) -
              (ε₁ * h₁.edgeFlow e₀ + (1 - ε₁) * (a * h₀.edgeFlow e₀ + b * h₁.edgeFlow e₀))
            = (ε₀ * (1 - a) + ε₁ * a) * h₀.edgeFlow e₀ -
                (ε₀ * b + ε₁ * (1 - b)) * h₁.edgeFlow e₀ := by ring
          _ = (ε₀ * b + ε₁ * a) * h₀.edgeFlow e₀ - (ε₀ * b + ε₁ * a) * h₁.edgeFlow e₀ := by
                rw [show 1 - a = b by linarith, show 1 - b = a by linarith]
          _ = (ε₁ * a + ε₀ * b) * (h₀.edgeFlow e₀ - h₁.edgeFlow e₀) := by ring
      have hsub_zero : J₀ e₀ - J₁ e₀ = 0 := sub_eq_zero.mpr hJeq
      rw [hdiff_J, mul_eq_zero] at hsub_zero
      rcases hsub_zero with hw0 | hflow0
      · exact hw_pos.ne' hw0
      · have hsub_flow := tapConcentratePair_sub h x y p₀ p₁ hp_ne e₀
        dsimp only at hsub_flow
        rw [hflow0, zero_eq_mul] at hsub_flow
        rcases hsub_flow with hc0 | hind0
        · exact hc_pos.ne' hc0
        · exact he₀_ne (sub_eq_zero.mp hind0)
    have hstrict : α * energy G φ J₀ + β * energy G φ J₁ < energy G φ h.edgeFlow := by
      rw [energy_def, energy_def, energy_def, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_lt_sum (fun e _ ↦ ?_) ⟨e₀, he₀, ?_⟩
      · rw [← hcombo_J e]
        exact hφ.concaveOn.2 (hJ₀_nonneg e) (hJ₁_nonneg e) hα_pos.le hβ_pos.le hαβ
      · rw [← hcombo_J e₀]
        exact hφ.2 (hJ₀_nonneg e₀) (hJ₁_nonneg e₀) hJ_ne hα_pos hβ_pos hαβ
    have hle_sum : energy G φ h.edgeFlow ≤ α * energy G φ J₀ + β * energy G φ J₁ := by
      calc
        energy G φ h.edgeFlow = (α + β) * energy G φ h.edgeFlow := by rw [hαβ, one_mul]
        _ = α * energy G φ h.edgeFlow + β * energy G φ h.edgeFlow := add_mul _ _ _
        _ ≤ α * energy G φ J₀ + β * energy G φ J₁ :=
          add_le_add (mul_le_mul_of_nonneg_left hle₀ hα_pos.le)
            (mul_le_mul_of_nonneg_left hle₁ hβ_pos.le)
    linarith
  exact Nat.le_antisymm hS_le hS_pos

/-- Under strictly concave edge costs `φ` on `[0, ∞)`, for every `(x, y)` with `0 < D x y`,
any TAP local minimum routes positive flow along a unique simple path `p : G.Path x y`. -/
theorem Papers.arxiv_2405_10763.tapLocalMin_existsUnique_pos_flow_of_strictConcave
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {φ : ℝ → ℝ} {D : V → V → ℝ}
    (hφ : StrictConcaveOn ℝ (Set.Ici 0) φ)
    (h : TapPathFlow G D) (hloc : IsTapLocalMin G φ D h.edgeFlow)
    {x y : V} (hxy : 0 < D x y) :
    ∃! p : G.Path x y, 0 < h.flow x y p := by
  classical
  have hcount := tapLocalMin_no_splitting_of_strictConcave hφ h hloc hxy
  rw [supportPathCount_def] at hcount
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hcount
  refine ⟨p, ?_, ?_⟩
  · have hmem : p ∈ Finset.univ.filter (fun q : G.Path x y ↦ 0 < h.flow x y q) := by
      rw [hp]
      exact Finset.mem_singleton_self p
    exact (Finset.mem_filter.mp hmem).2
  · intro q hq
    have hmem : q ∈ Finset.univ.filter (fun r : G.Path x y ↦ 0 < h.flow x y r) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq⟩
    rw [hp, Finset.mem_singleton] at hmem
    exact hmem

/-- Counterexample to the unguarded no-splitting proposition when `φ` is merely concave rather than
strictly concave: on `SimpleGraph.cycleGraph 4` with linear concave strictly increasing `φ(x) = x`
(`φ(0) = 0`) and unit demand between `0` and `2`, splitting flow equally across the two paths gives
a TAP local minimum with `supportPathCount h 0 2 = 2`. -/
theorem Papers.arxiv_2405_10763.tapLocalMin_splitting_of_concave_counterexample :
    let G := SimpleGraph.cycleGraph 4
    let φ : ℝ → ℝ := fun x ↦ x
    let D : Fin 4 → Fin 4 → ℝ := fun x y ↦ if x = 0 ∧ y = 2 then 1 else 0
    ConcaveOn ℝ (Set.Ici 0) φ ∧
      StrictMonoOn φ (Set.Ici 0) ∧
      φ 0 = 0 ∧
      ∃ h : TapPathFlow G D,
        IsTapLocalMin G φ D h.edgeFlow ∧ supportPathCount h 0 2 = 2 := by
  intro G φ D
  refine ⟨concaveOn_id (convex_Ici 0), fun _ _ _ _ h ↦ h, rfl, ?_⟩
  let h := c4TapFlow D (1 / 2) (1 / 2) 0 0 (by norm_num) (by norm_num) le_rfl le_rfl
    (by simp [D]; norm_num) (by simp [D]) (fun x y h02 _ ↦ by simp [D, h02])
  have henergy : ∀ I', IsTapFeasibleEdgeFlow G D I' → energy G φ I' = 2 := by
    rintro I' ⟨h', rfl⟩
    rw [energy_def]
    exact c4_single_od_sum_edgeFlow h'
  have hglobal : IsTapGlobalMin G φ D h.edgeFlow :=
    ⟨⟨h, rfl⟩, fun I' hI' ↦ by rw [henergy _ ⟨h, rfl⟩, henergy _ hI']⟩
  refine ⟨h, hglobal.isTapLocalMin, ?_⟩
  classical
  rw [supportPathCount_def]
  have huniv :
      (Finset.univ : Finset (G.Path 0 2)) = {c4Path012, c4Path032} := by
    ext p
    simp [G, c4Path_0_2_eq p]
  have hp1 : 0 < h.flow 0 2 c4Path012 := by
    simp [h, c4TapFlow]
  have hp2 : 0 < h.flow 0 2 c4Path032 := by
    simp [h, c4TapFlow]
  have hfilt :
      Finset.univ.filter (fun p : G.Path 0 2 ↦ 0 < h.flow 0 2 p) = Finset.univ := by
    refine Finset.filter_true_of_mem fun p _ ↦ ?_
    rcases c4Path_0_2_eq p with rfl | rfl
    · exact hp1
    · exact hp2
  rw [hfilt, huniv, Finset.card_pair c4Path012_ne_c4Path032]

private lemma Papers.arxiv_2405_10763.exists_tapPathFlow_concentrated_on_finset
    {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ (Set.Ici 0) φ) (D : V → V → ℕ)
    (h : TapPathFlow G (fun x y ↦ (D x y : ℝ))) (s : Finset (V × V)) :
    ∃ h' : TapPathFlow G (fun x y ↦ (D x y : ℝ)),
      energy G φ h'.edgeFlow ≤ energy G φ h.edgeFlow ∧
        ∀ z ∈ s, ∀ q : G.Path z.1 z.2,
          h'.flow z.1 z.2 q = 0 ∨ h'.flow z.1 z.2 q = (D z.1 z.2 : ℝ) := by
  classical
  induction s using Finset.induction with
  | empty =>
    exact ⟨h, le_rfl, fun _ hz ↦ False.elim (Finset.notMem_empty _ hz)⟩
  | @insert z₀ s hz₀ ih =>
    obtain ⟨h₁, hle₁, hconc₁⟩ := ih
    rcases z₀ with ⟨x₀, y₀⟩
    by_cases hD0 : D x₀ y₀ = 0
    · refine ⟨h₁, hle₁, fun z hz q ↦ ?_⟩
      rcases Finset.mem_insert.mp hz with rfl | hz_s
      · left
        have hsum : ∑ r : G.Path x₀ y₀, h₁.flow x₀ y₀ r = 0 := by
          simpa [hD0] using h₁.demand_eq x₀ y₀
        exact Finset.sum_eq_zero_iff_of_nonneg (fun r _ ↦ h₁.nonneg x₀ y₀ r) |>.mp hsum q
          (Finset.mem_univ q)
      · exact hconc₁ z hz_s q
    · have hD_pos : (0 : ℝ) < (D x₀ y₀ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hD0)
      let T : Finset (G.Path x₀ y₀) :=
        Finset.univ.filter (fun p : G.Path x₀ y₀ ↦ 0 < h₁.flow x₀ y₀ p)
      have hT_ne : T.Nonempty := by
        by_contra hT_empty
        rw [Finset.not_nonempty_iff_eq_empty] at hT_empty
        have hall0 : ∀ p : G.Path x₀ y₀, h₁.flow x₀ y₀ p = 0 := by
          intro p
          have hp_not : p ∉ T := hT_empty ▸ Finset.notMem_empty p
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hp_not
          exact le_antisymm hp_not (h₁.nonneg x₀ y₀ p)
        have hsum0 : (D x₀ y₀ : ℝ) = 0 := by
          rw [← h₁.demand_eq x₀ y₀]
          exact Finset.sum_eq_zero fun p _ ↦ hall0 p
        linarith
      let concFlow : G.Path x₀ y₀ → TapPathFlow G (fun x y ↦ (D x y : ℝ)) := fun p ↦ {
        flow := fun x y q ↦ by
          classical
          exact if hx : x = x₀ then
            if hy : y = y₀ then
              if hx ▸ hy ▸ q = p then (D x y : ℝ) else 0
            else h₁.flow x y q
          else h₁.flow x y q
        nonneg := fun x y q ↦ by
          classical
          split_ifs
          · exact Nat.cast_nonneg _
          · exact le_rfl
          · exact h₁.nonneg x y q
          · exact h₁.nonneg x y q
        demand_eq := fun x y ↦ by
          classical
          by_cases hx : x = x₀
          · subst hx
            by_cases hy : y = y₀
            · subst hy
              simp only [↓reduceDIte]
              rw [Finset.sum_ite_eq' Finset.univ p (fun _ ↦ (D x y : ℝ))]
              simp
            · have hcongr : (∑ q : G.Path x y,
                  if hx' : x = x then
                    if hy' : y = y₀ then
                      if hx' ▸ hy' ▸ q = p then (D x y : ℝ) else 0
                    else h₁.flow x y q
                  else h₁.flow x y q) = ∑ q : G.Path x y, h₁.flow x y q :=
                Finset.sum_congr rfl fun q _ ↦ by simp [hy]
              rw [hcongr, h₁.demand_eq]
          · have hcongr : (∑ q : G.Path x y,
                if hx' : x = x₀ then
                  if hy' : y = y₀ then
                    if hx' ▸ hy' ▸ q = p then (D x y : ℝ) else 0
                  else h₁.flow x y q
                else h₁.flow x y q) = ∑ q : G.Path x y, h₁.flow x y q :=
              Finset.sum_congr rfl fun q _ ↦ by simp [hx]
            rw [hcongr, h₁.demand_eq]
      }
      have hconc_self : ∀ (p : G.Path x₀ y₀) (q : G.Path x₀ y₀),
          (concFlow p).flow x₀ y₀ q = by
            classical
            exact if q = p then (D x₀ y₀ : ℝ) else 0 := fun p q ↦ by
        classical
        dsimp only [concFlow]
        simp only [↓reduceDIte]
      have hconc_ne_left : ∀ (p : G.Path x₀ y₀) {x y : V} (hx : x ≠ x₀) (q : G.Path x y),
          (concFlow p).flow x y q = h₁.flow x y q := fun p x y hx q ↦ by
        classical
        dsimp only [concFlow]
        simp [hx]
      have hconc_ne_right : ∀ (p : G.Path x₀ y₀) {y : V} (hy : y ≠ y₀) (q : G.Path x₀ y),
          (concFlow p).flow x₀ y q = h₁.flow x₀ y q := fun p y hy q ↦ by
        classical
        dsimp only [concFlow]
        simp [hy]
      let w : G.Path x₀ y₀ → ℝ := fun p ↦ h₁.flow x₀ y₀ p / (D x₀ y₀ : ℝ)
      have hw_nonneg : ∀ p ∈ T, 0 ≤ w p := fun p _ ↦
        div_nonneg (h₁.nonneg x₀ y₀ p) (Nat.cast_nonneg _)
      have hw_sum : ∑ p ∈ T, w p = 1 := by
        have hsum_T : ∑ p ∈ T, h₁.flow x₀ y₀ p = ∑ p : G.Path x₀ y₀, h₁.flow x₀ y₀ p := by
          refine Finset.sum_subset (Finset.filter_subset _ _) fun p _ hpT ↦ ?_
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hpT
          exact le_antisymm hpT (h₁.nonneg x₀ y₀ p)
        simp only [w, div_eq_mul_inv, ← Finset.sum_mul, hsum_T, h₁.demand_eq x₀ y₀]
        exact mul_inv_cancel₀ hD_pos.ne'
      have hcombo_edge : (∑ p ∈ T, w p • (concFlow p).edgeFlow) = h₁.edgeFlow := by
        ext e
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, TapPathFlow.edgeFlow_def]
        have hswap :
            (∑ p ∈ T, w p * ∑ x : V, ∑ y : V, ∑ q : G.Path x y,
              pathEdgeIndicator q e * (concFlow p).flow x y q) =
              ∑ x : V, ∑ y : V, ∑ p ∈ T, w p * ∑ q : G.Path x y,
                pathEdgeIndicator q e * (concFlow p).flow x y q := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.sum_comm]
        rw [hswap]
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        by_cases hx : x = x₀
        · subst hx
          by_cases hy : y = y₀
          · subst hy
            have hterm : ∀ p : G.Path x y,
                (∑ q : G.Path x y, pathEdgeIndicator q e * (concFlow p).flow x y q) =
                  pathEdgeIndicator p e * (D x y : ℝ) := by
              intro p
              have hcongr :
                  (∑ q : G.Path x y, pathEdgeIndicator q e * (concFlow p).flow x y q) =
                    ∑ q : G.Path x y,
                      if q = p then pathEdgeIndicator p e * (D x y : ℝ) else 0 :=
                Finset.sum_congr rfl fun q _ ↦ by
                  rw [hconc_self]
                  by_cases hqp : q = p
                  · subst hqp
                    simp
                  · simp [hqp]
              rw [hcongr,
                Finset.sum_ite_eq' Finset.univ p (fun _ ↦ pathEdgeIndicator p e * (D x y : ℝ))]
              simp
            simp_rw [hterm]
            have hcancel : ∀ p : G.Path x y,
                w p * (pathEdgeIndicator p e * (D x y : ℝ)) =
                  pathEdgeIndicator p e * h₁.flow x y p := by
              intro p
              simp only [w]
              field_simp [hD_pos.ne']
            simp_rw [hcancel]
            refine Finset.sum_subset (Finset.filter_subset _ _) fun p _ hpT ↦ ?_
            simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hpT
            have hp0 : h₁.flow x y p = 0 := le_antisymm hpT (h₁.nonneg x y p)
            simp [hp0]
          · have hterm : ∀ p : G.Path x y₀,
                (∑ q : G.Path x y, pathEdgeIndicator q e * (concFlow p).flow x y q) =
                  ∑ q : G.Path x y, pathEdgeIndicator q e * h₁.flow x y q := fun p ↦
              Finset.sum_congr rfl fun q _ ↦ by rw [hconc_ne_right p hy q]
            simp_rw [hterm, ← Finset.sum_mul, hw_sum, one_mul]
        · have hterm : ∀ p : G.Path x₀ y₀,
              (∑ q : G.Path x y, pathEdgeIndicator q e * (concFlow p).flow x y q) =
                ∑ q : G.Path x y, pathEdgeIndicator q e * h₁.flow x y q := fun p ↦
            Finset.sum_congr rfl fun q _ ↦ by rw [hconc_ne_left p hx q]
          simp_rw [hterm, ← Finset.sum_mul, hw_sum, one_mul]
      have hjensen :
          ∑ p ∈ T, w p * energy G φ (concFlow p).edgeFlow ≤ energy G φ h₁.edgeFlow := by
        have hmem : ∀ p ∈ T, (concFlow p).edgeFlow ∈
            {I : Sym2 V → ℝ | ∀ e ∈ G.edgeFinset, 0 ≤ I e} := fun p _ e _ ↦
          (concFlow p).edgeFlow_nonneg e
        have hle := (energy_concaveOn G hφ).le_map_sum hw_nonneg hw_sum hmem
        simpa [hcombo_edge, smul_eq_mul] using hle
      have hex_p : ∃ pStar ∈ T, energy G φ (concFlow pStar).edgeFlow ≤ energy G φ h₁.edgeFlow := by
        by_contra hnone
        push Not at hnone
        obtain ⟨p₀, hp₀⟩ := hT_ne
        have hw₀_pos : 0 < w p₀ := div_pos (Finset.mem_filter.mp hp₀).2 hD_pos
        have hstrict :
            ∑ p ∈ T, w p * energy G φ h₁.edgeFlow <
              ∑ p ∈ T, w p * energy G φ (concFlow p).edgeFlow := by
          refine Finset.sum_lt_sum (fun p hp ↦ ?_) ⟨p₀, hp₀, ?_⟩
          · exact mul_le_mul_of_nonneg_left (hnone p hp).le (hw_nonneg p hp)
          · exact mul_lt_mul_of_pos_left (hnone p₀ hp₀) hw₀_pos
        rw [← Finset.sum_mul, hw_sum, one_mul] at hstrict
        linarith
      obtain ⟨pStar, _, hpStar_le⟩ := hex_p
      refine ⟨concFlow pStar, hpStar_le.trans hle₁, fun z hz q ↦ ?_⟩
      rcases Finset.mem_insert.mp hz with rfl | hz_s
      · rw [hconc_self]
        split_ifs
        · exact Or.inr rfl
        · exact Or.inl rfl
      · have hne_pair : z ≠ (x₀, y₀) := fun heq ↦ hz₀ (heq ▸ hz_s)
        have hsame : (concFlow pStar).flow z.1 z.2 q = h₁.flow z.1 z.2 q := by
          by_cases hx : z.1 = x₀
          · have hy : z.2 ≠ y₀ := fun hy_eq ↦ hne_pair (Prod.ext hx hy_eq)
            rcases z with ⟨z1, z2⟩
            dsimp only at hx hy ⊢
            subst hx
            exact hconc_ne_right pStar hy q
          · exact hconc_ne_left pStar hx q
        rw [hsame]
        exact hconc₁ z hz_s q

/-- Under general concave edge costs `φ` on `[0, ∞)` and integer demand `D`, every continuous
TAP path flow `h` is dominated in congestion energy by an integer single-path ITAP assignment
`hItap : ItapPathFlow G D` satisfying `itapSupportPathCount hItap x y ≤ 1` for all `x, y`. -/
theorem Papers.arxiv_2405_10763.exists_singlePath_tapPathFlow_le_of_concave
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ (Set.Ici 0) φ)
    {D : V → V → ℕ} (hD_conn : ∀ x y : V, 0 < D x y → Nonempty (G.Path x y))
    (h : TapPathFlow G (fun x y ↦ (D x y : ℝ))) :
    ∃ hItap : ItapPathFlow G D,
      (∀ x y : V, itapSupportPathCount hItap x y ≤ 1) ∧
        energy G φ hItap.edgeFlow ≤ energy G φ h.edgeFlow := by
  classical
  obtain ⟨h', hle, hconc⟩ :=
    exists_tapPathFlow_concentrated_on_finset G hφ D h (Finset.univ : Finset (V × V))
  have hsingle : ∀ x y : V, 0 < D x y → ∃ p : G.Path x y, h'.flow x y p = (D x y : ℝ) := by
    intro x y hxy
    by_contra hnone
    push Not at hnone
    have hall0 : ∀ p : G.Path x y, h'.flow x y p = 0 := by
      intro p
      rcases hconc (x, y) (Finset.mem_univ (x, y)) p with h0 | hD
      · exact h0
      · exact False.elim (hnone p hD)
    have hsum0 : (D x y : ℝ) = 0 := by
      rw [← h'.demand_eq x y]
      exact Finset.sum_eq_zero fun p _ ↦ hall0 p
    have hpos : (0 : ℝ) < (D x y : ℝ) := Nat.cast_pos.mpr hxy
    linarith
  let chosen : ∀ x y : V, 0 < D x y → G.Path x y := fun x y hxy ↦
    if hex : ∃ p : G.Path x y, h'.flow x y p = (D x y : ℝ) then
      Classical.choose hex
    else
      Classical.choice (hD_conn x y hxy)
  have hchosen_spec : ∀ (x y : V) (hxy : 0 < D x y),
      h'.flow x y (chosen x y hxy) = (D x y : ℝ) := by
    intro x y hxy
    have hex : ∃ p : G.Path x y, h'.flow x y p = (D x y : ℝ) := hsingle x y hxy
    simp only [chosen, hex, ↓reduceDIte]
    exact Classical.choose_spec hex
  let hItap : ItapPathFlow G D := {
    flow := fun x y p ↦
      if hxy : 0 < D x y then if p = chosen x y hxy then D x y else 0 else 0
    demand_eq := fun x y ↦ by
      by_cases hxy : 0 < D x y
      · have hcongr :
            (∑ p : G.Path x y,
              if hxy' : 0 < D x y then if p = chosen x y hxy' then D x y else 0 else 0) =
              ∑ p : G.Path x y, if p = chosen x y hxy then D x y else 0 :=
          Finset.sum_congr rfl fun p _ ↦ by simp [hxy]
        rw [hcongr, Finset.sum_ite_eq' Finset.univ (chosen x y hxy) (fun _ ↦ D x y)]; simp
      · simp [Nat.eq_zero_of_not_pos hxy]
  }
  have hedge : hItap.edgeFlow = h'.edgeFlow := by
    ext e; rw [← ItapPathFlow.edgeFlow_toTapPathFlow]; congr 2; ext x y p
    rw [ItapPathFlow.toTapPathFlow_flow]
    by_cases hxy : 0 < D x y
    · by_cases hp : p = chosen x y hxy
      · subst hp; simp [hItap, hxy, hchosen_spec x y hxy]
      · have hp_mem : p ∈ Finset.univ.erase (chosen x y hxy) :=
          Finset.mem_erase.mpr ⟨hp, Finset.mem_univ p⟩
        have hle_sum : h'.flow x y (chosen x y hxy) + h'.flow x y p ≤ (D x y : ℝ) := by
          rw [← h'.demand_eq x y, ← Finset.add_sum_erase _ _ (Finset.mem_univ (chosen x y hxy)),
            ← Finset.add_sum_erase _ _ hp_mem]
          linarith [Finset.sum_nonneg fun q (_ : q ∈ (Finset.univ.erase (chosen x y hxy)).erase p) ↦
            h'.nonneg x y q]
        rw [hchosen_spec x y hxy] at hle_sum
        have hp0 : h'.flow x y p = 0 := le_antisymm (by linarith) (h'.nonneg x y p)
        simp [hItap, hxy, hp, hp0]
    · have hzero : D x y = 0 := Nat.eq_zero_of_not_pos hxy
      have hsum0 : ∑ q : G.Path x y, h'.flow x y q = 0 := by simpa [hzero] using h'.demand_eq x y
      have hp0 : h'.flow x y p = 0 :=
        Finset.sum_eq_zero_iff_of_nonneg (fun q _ ↦ h'.nonneg x y q) |>.mp hsum0 p
          (Finset.mem_univ p)
      simp [hItap, hxy, hp0]
  refine ⟨hItap, fun x y ↦ ?_, hedge ▸ hle⟩
  rw [itapSupportPathCount_def]
  by_cases hxy : 0 < D x y
  · have hsub :
        Finset.univ.filter (fun p : G.Path x y ↦ 0 < hItap.flow x y p) ⊆ {chosen x y hxy} := by
      intro p hp
      have hpos := (Finset.mem_filter.mp hp).2
      dsimp only [hItap] at hpos; simp only [hxy, ↓reduceDIte] at hpos
      split_ifs at hpos with heq
      · exact Finset.mem_singleton.mpr heq
      · exact False.elim (Nat.lt_irrefl 0 hpos)
    exact (Finset.card_le_card hsub).trans (Finset.card_singleton _).le
  · have hemp : Finset.univ.filter (fun p : G.Path x y ↦ 0 < hItap.flow x y p) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro p _; simp [hItap, hxy]
    rw [hemp, Finset.card_empty]; exact Nat.zero_le 1

/-- Under general concave edge costs `φ` on `[0, ∞)` and integer demand `D`, there exists an
integer path flow `hItap : ItapPathFlow G D` whose induced edge flow is simultaneously an ITAP
global minimum and a continuous TAP global minimum (`TAP = ITAP` optimal value equality). -/
theorem Papers.arxiv_2405_10763.exists_itapGlobalMin_eq_tapGlobalMin_of_concave
    {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ (Set.Ici 0) φ)
    (D : V → V → ℕ) (hD_conn : ∀ x y : V, 0 < D x y → Nonempty (G.Path x y)) :
    ∃ hItap : ItapPathFlow G D,
      IsItapGlobalMin G φ D hItap.edgeFlow ∧
        IsTapGlobalMin G φ (fun x y ↦ (D x y : ℝ)) hItap.edgeFlow := by
  classical
  let h₀ : ItapPathFlow G D := {
    flow := fun x y p ↦
      if hxy : 0 < D x y then if p = Classical.choice (hD_conn x y hxy) then D x y else 0 else 0
    demand_eq := fun x y ↦ by
      by_cases hxy : 0 < D x y
      · let p₀ := Classical.choice (hD_conn x y hxy)
        have hcongr :
            (∑ p : G.Path x y,
              if hxy' : 0 < D x y then
                if p = Classical.choice (hD_conn x y hxy') then D x y else 0
              else 0) = ∑ p : G.Path x y, if p = p₀ then D x y else 0 :=
          Finset.sum_congr rfl fun p _ ↦ by simp [hxy, p₀]
        rw [hcongr, Finset.sum_ite_eq' Finset.univ p₀ (fun _ ↦ D x y)]; simp
      · simp [Nat.eq_zero_of_not_pos hxy]
  }
  let toFin : ItapPathFlow G D → (x : V) → (y : V) → G.Path x y → Fin (D x y + 1) :=
    fun h x y p ↦ ⟨h.flow x y p, Nat.lt_succ_of_le (by
      rw [← h.demand_eq x y]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p))⟩
  have hfin_inj : Function.Injective toFin := fun h₁ h₂ heq ↦ by
    ext x y p; exact Fin.ext_iff.mp (congrFun (congrFun (congrFun heq x) y) p)
  have hfinite : Finite (ItapPathFlow G D) := Finite.of_injective toFin hfin_inj
  let instFin : Fintype (ItapPathFlow G D) := Fintype.ofFinite (ItapPathFlow G D)
  let vals : Finset ℝ :=
    (@Finset.univ (ItapPathFlow G D) instFin).image (fun h ↦ energy G φ h.edgeFlow)
  have hvals_ne : vals.Nonempty := (@Finset.univ_nonempty (ItapPathFlow G D) instFin ⟨h₀⟩).image _
  obtain ⟨hStar, _, hhStar_eq⟩ := Finset.mem_image.mp (Finset.min'_mem vals hvals_ne)
  have hitap_min : IsItapGlobalMin G φ D hStar.edgeFlow := by
    refine ⟨⟨hStar, rfl⟩, fun I' hI' ↦ ?_⟩
    obtain ⟨h', rfl⟩ := (IsItapFeasibleEdgeFlow_def G D I').mp hI'
    rw [hhStar_eq]
    exact Finset.min'_le vals _ (Finset.mem_image_of_mem _ (@Finset.mem_univ _ instFin h'))
  refine ⟨hStar, hitap_min, ⟨hStar.toTapPathFlow, rfl⟩, fun I' hI' ↦ ?_⟩
  obtain ⟨h', rfl⟩ := (IsTapFeasibleEdgeFlow_def G (fun x y ↦ (D x y : ℝ)) I').mp hI'
  obtain ⟨hItap', _, hle'⟩ := exists_singlePath_tapPathFlow_le_of_concave hφ hD_conn h'
  exact (hitap_min.2 hItap'.edgeFlow ⟨hItap', rfl⟩).trans hle'

end
