module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeev Nutov, "Improved approximation ratio
   for covering pliable set families", arXiv:2404.00683, https://arxiv.org/abs/2404.00683.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2404_00683.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2404_00683.CoreDegreeBound

/-!
# Primal-dual algorithm and Theorem `t:main` (10-approximation)

This module formalizes the LP relaxation **(P)** and dual **(D)** (`main.tex:301-314`),
Weak Duality (`main.tex:329-330`), the two-phase WGMV primal-dual algorithm with reverse
delete (`main.tex:316-327`), and Theorem `t:main` (`main.tex:246-249`) of Zeev Nutov,
*"Improved approximation ratio for covering pliable set families"* (`arXiv:2404.00683`):
the Set Family Edge Cover problem with a $\gamma$-pliable set family admits
approximation ratio `10`.

## Main definitions

* `Papers.arxiv_2404_00683.primalObj`, `Papers.arxiv_2404_00683.edgeCost`,
  `Papers.arxiv_2404_00683.dualObj`, `Papers.arxiv_2404_00683.dualEdgeLoad`:
  LP objectives and dual loads for **(P)** and **(D)**.
* `Papers.arxiv_2404_00683.IsPrimalFeasible`, `Papers.arxiv_2404_00683.IsDualFeasible`,
  `Papers.arxiv_2404_00683.IsTightEdge`: feasibility and tightness for **(P)** and **(D)**.
* `Papers.arxiv_2404_00683.wgmvPhase1`, `Papers.arxiv_2404_00683.reverseDelete`,
  `Papers.arxiv_2404_00683.wgmvCover`, `Papers.arxiv_2404_00683.wgmvDual`:
  the two-phase WGMV primal-dual algorithm.

## Main results

* `Papers.arxiv_2404_00683.weak_duality`,
  `Papers.arxiv_2404_00683.dualObj_le_edgeCost_of_isCover`: Weak LP Duality (`main.tex:330`).
* `Papers.arxiv_2404_00683.wgmv_approx_ratio_ten`: Theorem `t:main` (`main.tex:246-249`),
  proving that the WGMV algorithm outputs an inclusion-minimal cover of cost at most `10`
  times the dual solution, hence at most `10` times any fractional LP solution and at most
  `10` times any feasible edge cover, in at most `|E|` Phase-1 iterations.
-/

public section

namespace Papers.arxiv_2404_00683

open Finset

section LinearProgram

section Objectives

/-- Cost $\sum_{e \in J} c_e$ of an edge set $J \subseteq E$. -/
def edgeCost {E : Type*} (c : E → ℝ) (J : Finset E) : ℝ :=
  ∑ e ∈ J, c e

/-- Objective $\sum_{e \in E} c_e x_e$ of the primal LP **(P)** (`main.tex:304`). -/
def primalObj {E : Type*} [Fintype E] (c x : E → ℝ) : ℝ :=
  ∑ e : E, c e * x e

/-- Objective $\sum_{S \in \mathcal{F}} y_S$ of the dual LP **(D)** (`main.tex:305`). -/
def dualObj {V : Type*} (F : Finset (Finset V)) (y : Finset V → ℝ) : ℝ :=
  ∑ S ∈ F, y S

/-- Characterization of `edgeCost`. -/
theorem edgeCost_eq_sum {E : Type*} (c : E → ℝ) (J : Finset E) :
    edgeCost c J = ∑ e ∈ J, c e := by rfl

/-- Characterization of `primalObj`. -/
theorem primalObj_eq_sum {E : Type*} [Fintype E] (c x : E → ℝ) :
    primalObj c x = ∑ e : E, c e * x e := by rfl

/-- Characterization of `dualObj`. -/
theorem dualObj_eq_sum {V : Type*} (F : Finset (Finset V)) (y : Finset V → ℝ) :
    dualObj F y = ∑ S ∈ F, y S := by rfl

/-- `edgeCost` is monotone for nonnegative edge costs. -/
theorem edgeCost_mono {E : Type*} {c : E → ℝ} (hc : ∀ e, 0 ≤ c e) {J₁ J₂ : Finset E}
    (hJ : J₁ ⊆ J₂) : edgeCost c J₁ ≤ edgeCost c J₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg hJ fun e _ _ ↦ hc e

/-- `edgeCost` on a union is at most the sum of edge costs for nonnegative costs. -/
theorem edgeCost_union_le {E : Type*} [DecidableEq E] {c : E → ℝ} (hc : ∀ e, 0 ≤ c e)
    (J₁ J₂ : Finset E) : edgeCost c (J₁ ∪ J₂) ≤ edgeCost c J₁ + edgeCost c J₂ := by
  simp only [edgeCost]
  have := Finset.sum_union_inter (s₁ := J₁) (s₂ := J₂) (f := c)
  have hnonneg : 0 ≤ ∑ e ∈ J₁ ∩ J₂, c e := Finset.sum_nonneg fun e _ ↦ hc e
  linarith

end Objectives

section PrimalFeas

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

/-- Primal LP feasibility for **(P)** (`main.tex:306-308`). -/
def IsPrimalFeasible (ends : E → Sym2 V) (F : Finset (Finset V)) (x : E → ℝ) : Prop :=
  (∀ e : E, 0 ≤ x e) ∧ ∀ S ∈ F, 1 ≤ ∑ e ∈ Cslib.Multigraph.edgeCut ends S, x e

/-- Characterization of `IsPrimalFeasible`. -/
theorem isPrimalFeasible_iff {ends : E → Sym2 V} {F : Finset (Finset V)} {x : E → ℝ} :
    IsPrimalFeasible ends F x ↔
      (∀ e : E, 0 ≤ x e) ∧ ∀ S ∈ F, 1 ≤ ∑ e ∈ Cslib.Multigraph.edgeCut ends S, x e := Iff.rfl

end PrimalFeas

section Duality

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Total dual load $\sum_{S \in \mathcal{F} : e \in \delta(S)} y_S$ on edge `e`
(`main.tex:307`). -/
def dualEdgeLoad (ends : E → Sym2 V) (F : Finset (Finset V)) (y : Finset V → ℝ) (e : E) : ℝ :=
  ∑ S ∈ F.filter (fun S ↦ e ∈ Cslib.Multigraph.edgeCut ends S), y S

/-- Dual LP feasibility for **(D)** (`main.tex:307-309`). -/
def IsDualFeasible (ends : E → Sym2 V) (F : Finset (Finset V)) (c : E → ℝ)
    (y : Finset V → ℝ) : Prop :=
  (∀ S ∈ F, 0 ≤ y S) ∧ ∀ e : E, dualEdgeLoad ends F y e ≤ c e

/-- An edge `e` is tight for a dual solution `y` if its dual constraint holds with equality
(`main.tex:313-314`). -/
def IsTightEdge (ends : E → Sym2 V) (F : Finset (Finset V)) (c : E → ℝ)
    (y : Finset V → ℝ) (e : E) : Prop :=
  dualEdgeLoad ends F y e = c e

/-- Characterization of `IsDualFeasible`. -/
theorem isDualFeasible_iff {ends : E → Sym2 V} {F : Finset (Finset V)} {c : E → ℝ}
    {y : Finset V → ℝ} :
    IsDualFeasible ends F c y ↔
      (∀ S ∈ F, 0 ≤ y S) ∧ ∀ e : E, dualEdgeLoad ends F y e ≤ c e := Iff.rfl

/-- Weak LP Duality (`main.tex:330`): any feasible dual solution `y` has objective value at most
that of any feasible primal solution `x`. -/
theorem weak_duality {ends : E → Sym2 V} {F : Finset (Finset V)} {c x : E → ℝ}
    {y : Finset V → ℝ} (hx : IsPrimalFeasible ends F x) (hy : IsDualFeasible ends F c y) :
    dualObj F y ≤ primalObj c x := by
  have hstep1 :
      ∑ S ∈ F, y S ≤ ∑ S ∈ F, y S * ∑ e ∈ Cslib.Multigraph.edgeCut ends S, x e := by
    refine Finset.sum_le_sum fun S hS ↦ ?_
    have h1 := hx.2 S hS
    have hy0 := hy.1 S hS
    nlinarith
  have hswap :
      ∑ S ∈ F, y S * ∑ e ∈ Cslib.Multigraph.edgeCut ends S, x e =
        ∑ e : E, x e * dualEdgeLoad ends F y e := by
    have hL : ∀ S ∈ F,
        y S * ∑ e ∈ Cslib.Multigraph.edgeCut ends S, x e =
          ∑ e : E, if e ∈ Cslib.Multigraph.edgeCut ends S then y S * x e else 0 := by
      intro S _
      rw [Finset.mul_sum, ← Finset.sum_filter]
      congr 1
      ext e
      simp
    have hR : ∀ e : E,
        x e * dualEdgeLoad ends F y e =
          ∑ S ∈ F, if e ∈ Cslib.Multigraph.edgeCut ends S then y S * x e else 0 := by
      intro e
      rw [dualEdgeLoad, Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ ↦ mul_comm _ _
    rw [Finset.sum_congr rfl hL, Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ ↦ (hR e).symm
  have hstep2 : ∑ e : E, x e * dualEdgeLoad ends F y e ≤ ∑ e : E, c e * x e := by
    refine Finset.sum_le_sum fun e _ ↦ ?_
    have hx0 := hx.1 e
    have hd := hy.2 e
    nlinarith
  exact hstep1.trans (hswap.le.trans hstep2)

/-- The indicator vector of any cover `J` is primal feasible with objective equal to
`edgeCost c J`. -/
theorem isPrimalFeasible_indicator_of_isCover {ends : E → Sym2 V} {F : Finset (Finset V)}
    {J : Finset E} (hJ : IsCover ends F J) :
    IsPrimalFeasible ends F (fun e ↦ if e ∈ J then (1 : ℝ) else 0) := by
  refine ⟨fun e ↦ by dsimp only; split_ifs <;> norm_num, fun S hS ↦ ?_⟩
  have hdeg : 1 ≤ cutDeg ends J S := hJ.one_le_cutDeg hS
  have hsum :
      ∑ e ∈ Cslib.Multigraph.edgeCut ends S, (if e ∈ J then (1 : ℝ) else 0) =
        (cutDeg ends J S : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, cutDeg_eq_card,
      cutEdges_eq_inter]
    congr 2
    ext e
    simp [and_comm]
  rw [hsum]
  exact_mod_cast hdeg

/-- Weak duality against integer covers: any dual feasible `y` satisfies
`dualObj F y ≤ edgeCost c J` for every cover `J` of `F`. -/
theorem dualObj_le_edgeCost_of_isCover {ends : E → Sym2 V} {F : Finset (Finset V)} {c : E → ℝ}
    {y : Finset V → ℝ} {J : Finset E} (hJ : IsCover ends F J) (hy : IsDualFeasible ends F c y) :
    dualObj F y ≤ edgeCost c J := by
  have hwd := weak_duality (isPrimalFeasible_indicator_of_isCover hJ) hy
  have hobj : primalObj c (fun e ↦ if e ∈ J then (1 : ℝ) else 0) = edgeCost c J := by
    simp only [primalObj, edgeCost, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, univ_inter]
  exact hobj ▸ hwd

/-- Order-of-summation identity (`main.tex:335-342`): if every edge of `I` is tight for `y`, then
$\sum_{e \in I} c_e = \sum_{S \in \mathcal{F}} d_I(S) y_S$. -/
theorem edgeCost_eq_sum_cutDeg_mul_of_tight {ends : E → Sym2 V} {F : Finset (Finset V)}
    {c : E → ℝ} {y : Finset V → ℝ} {I : Finset E}
    (htight : ∀ e ∈ I, IsTightEdge ends F c y e) :
    edgeCost c I = ∑ S ∈ F, (cutDeg ends I S : ℝ) * y S := by
  rw [edgeCost]
  have h1 : ∑ e ∈ I, c e = ∑ e ∈ I, dualEdgeLoad ends F y e :=
    Finset.sum_congr rfl fun e he ↦ (htight e he).symm
  rw [h1]
  have h2 : ∀ e ∈ I,
      dualEdgeLoad ends F y e =
        ∑ S ∈ F, if e ∈ Cslib.Multigraph.edgeCut ends S then y S else 0 := by
    intro e _
    rw [dualEdgeLoad, Finset.sum_filter]
  rw [Finset.sum_congr rfl h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, cutDeg_eq_card, cutEdges_eq_inter]
  congr 2

end Duality

end LinearProgram

section WGMVAlgorithm

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Record of one Phase-1 iteration of the WGMV primal-dual algorithm (`main.tex:318-322`). -/
structure Phase1Step (V E : Type*) where
  /-- Edges already added prior to this iteration. -/
  prevEdges : Finset E
  /-- Cores of the residual family raised uniformly in this iteration. -/
  stepCores : Finset (Finset V)
  /-- Uniform dual raise $\varepsilon \ge 0$ applied to `stepCores`. -/
  eps : ℝ
  /-- Tight edge added to the partial cover at the end of this iteration. -/
  addedEdge : E

/-- Candidate edges in `E \ I` that cover at least one core of `residualFamily ends F I`. -/
private def phase1Candidates (ends : E → Sym2 V) (F : Finset (Finset V)) (I : Finset E) :
    Finset E :=
  (Finset.univ \ I).filter fun e ↦
    ∃ C ∈ cores (residualFamily ends F I), e ∈ Cslib.Multigraph.edgeCut ends C

/-- Maximum uniform dual raise on the current cores before edge `e` becomes tight. -/
private noncomputable def phase1Ratio (ends : E → Sym2 V) (F : Finset (Finset V)) (c : E → ℝ)
    (I : Finset E) (y : Finset V → ℝ) (e : E) : ℝ :=
  (c e - dualEdgeLoad ends F y e) / (coreCoverCount ends (residualFamily ends F I) e : ℝ)

private theorem card_sdiff_insert_lt {I : Finset E} {e : E} (he : e ∈ Finset.univ \ I) :
    (Finset.univ \ insert e I).card < (Finset.univ \ I).card := by
  have hss : Finset.univ \ insert e I ⊂ Finset.univ \ I := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨sdiff_subset_sdiff Subset.rfl (subset_insert e I), fun h ↦ ?_⟩
    have : e ∈ Finset.univ \ insert e I := h ▸ he
    exact (mem_sdiff.mp this).2 (mem_insert_self e I)
  exact card_lt_card hss

/-- Recursive Phase-1 primal-dual growth loop (`main.tex:318-322`), terminating by decrease of
`#(univ \ I)`. -/
private noncomputable def wgmvPhase1Aux (ends : E → Sym2 V) (F : Finset (Finset V)) (c : E → ℝ)
    (I : Finset E) (y : Finset V → ℝ) : List (Phase1Step V E) × (Finset V → ℝ) := by
  classical
  exact if h : (phase1Candidates ends F I).Nonempty then
    let eStar : E :=
      Classical.choose (Finset.exists_min_image (phase1Candidates ends F I)
        (phase1Ratio ends F c I y) h)
    let C : Finset (Finset V) := cores (residualFamily ends F I)
    let eps : ℝ := phase1Ratio ends F c I y eStar
    let y' : Finset V → ℝ := fun S ↦ y S + if S ∈ C then eps else 0
    have heStar : eStar ∈ Finset.univ \ I :=
      (mem_filter.mp (Classical.choose_spec
        (Finset.exists_min_image (phase1Candidates ends F I)
          (phase1Ratio ends F c I y) h)).1).1
    have _hdec : (Finset.univ \ insert eStar I).card < (Finset.univ \ I).card :=
      card_sdiff_insert_lt heStar
    let recRes := wgmvPhase1Aux ends F c (insert eStar I) y'
    (⟨I, C, eps, eStar⟩ :: recRes.1, recRes.2)
  else
    ([], y)
termination_by (Finset.univ \ I).card

/-- Phase 1 of the WGMV primal-dual algorithm (`main.tex:318-322`), starting from `I = ∅` and
`y = 0`, returning the chronological list of added edges and final dual solution `y`. -/
noncomputable def wgmvPhase1 (ends : E → Sym2 V) (F : Finset (Finset V)) (c : E → ℝ) :
    List E × (Finset V → ℝ) :=
  let res := wgmvPhase1Aux ends F c ∅ (fun _ ↦ 0)
  (res.1.map (·.addedEdge), res.2)

/-- Phase-2 reverse-delete loop (`main.tex:324-327`), processing edges in reverse chronological
order and deleting each edge whose removal preserves coverage of `F`. -/
def reverseDeleteLoop (ends : E → Sym2 V) (F : Finset (Finset V)) :
    List E → Finset E → Finset E
  | [], curr => curr
  | e :: rest, curr =>
      if IsCover ends F (curr.erase e) then
        reverseDeleteLoop ends F rest (curr.erase e)
      else
        reverseDeleteLoop ends F rest curr

/-- Phase 2 (`main.tex:324-327`): reverse delete applied to the Phase-1 edge list `added`. -/
def reverseDelete (ends : E → Sym2 V) (F : Finset (Finset V)) (added : List E) : Finset E :=
  reverseDeleteLoop ends F added.reverse added.toFinset

/-- The edge cover produced by the two-phase WGMV primal-dual algorithm (`main.tex:316-327`). -/
noncomputable def wgmvCover (ends : E → Sym2 V) (F : Finset (Finset V)) (c : E → ℝ) : Finset E :=
  reverseDelete ends F (wgmvPhase1 ends F c).1

/-- The dual solution produced by Phase 1 of the WGMV algorithm (`main.tex:318-322`). -/
noncomputable def wgmvDual (ends : E → Sym2 V) (F : Finset (Finset V)) (c : E → ℝ) :
    Finset V → ℝ :=
  (wgmvPhase1 ends F c).2

/-! ### Phase 1 invariants -/

private theorem dualEdgeLoad_raise_cores (ends : E → Sym2 V) (F : Finset (Finset V))
    (I : Finset E) (y : Finset V → ℝ) (eps : ℝ) (e : E) :
    dualEdgeLoad ends F (fun S ↦ y S + if S ∈ cores (residualFamily ends F I) then eps else 0) e =
      dualEdgeLoad ends F y e +
        (coreCoverCount ends (residualFamily ends F I) e : ℝ) * eps := by
  rw [dualEdgeLoad, dualEdgeLoad, Finset.sum_add_distrib]
  congr 1
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, coreCoverCount_eq_card]
  congr 3
  ext S
  simp only [mem_filter]
  constructor
  · rintro ⟨⟨_, he⟩, hC⟩
    exact ⟨hC, he⟩
  · rintro ⟨hC, he⟩
    have hres : S ∈ residualFamily ends F I := cores_subset _ hC
    exact ⟨⟨(mem_residualFamily.mp hres).1, he⟩, hC⟩

private theorem coreCoverCount_eq_zero_of_mem_residual (ends : E → Sym2 V) (F : Finset (Finset V))
    {I : Finset E} {e : E} (heI : e ∈ I) :
    coreCoverCount ends (residualFamily ends F I) e = 0 := by
  rw [coreCoverCount_eq_card, card_eq_zero, eq_empty_iff_forall_notMem]
  intro C hC
  rw [mem_filter] at hC
  have hres := mem_residualFamily.mp (cores_subset _ hC.1)
  have h0 : cutEdges ends I C = ∅ := cutDeg_eq_zero_iff.mp hres.2
  have hmem : e ∈ cutEdges ends I C := mem_cutEdges.mpr ⟨heI, hC.2⟩
  rw [h0] at hmem
  exact notMem_empty e hmem

private theorem wgmvPhase1Aux_invariants {ends : E → Sym2 V} {F : Finset (Finset V)} {c : E → ℝ}
    (hfeas : IsCover ends F Finset.univ) :
    ∀ (I : Finset E) (y : Finset V → ℝ),
      IsDualFeasible ends F c y →
      (∀ e ∈ I, IsTightEdge ends F c y e) →
      let res := wgmvPhase1Aux ends F c I y
      let added := res.1.map (·.addedEdge)
      added.Nodup ∧
      (∀ e ∈ added, e ∉ I) ∧
      res.1.length ≤ (Finset.univ \ I).card ∧
      IsCover ends F (I ∪ added.toFinset) ∧
      IsDualFeasible ends F c res.2 ∧
      (∀ e ∈ I ∪ added.toFinset, IsTightEdge ends F c res.2 e) ∧
      (∀ S ∈ F, res.2 S = y S + (res.1.map fun st ↦ if S ∈ st.stepCores then st.eps else 0).sum) ∧
      (∀ (k : ℕ) (hk : k < res.1.length),
        let st := res.1[k]
        st.prevEdges = I ∪ ((added.take k).toFinset) ∧
        st.stepCores = cores (residualFamily ends F st.prevEdges) ∧
        0 ≤ st.eps ∧
        (residualFamily ends F st.prevEdges).Nonempty) := by
  classical
  intro I
  induction hn : (Finset.univ \ I).card using Nat.strong_induction_on generalizing I with
  | ind n ih =>
    intro y hy htight
    by_cases hcand : (phase1Candidates ends F I).Nonempty
    · -- Nonempty candidate set: unfold one step of `wgmvPhase1Aux`
      have hspec := Classical.choose_spec
        (Finset.exists_min_image (phase1Candidates ends F I) (phase1Ratio ends F c I y) hcand)
      let eStar : E := Classical.choose
        (Finset.exists_min_image (phase1Candidates ends F I) (phase1Ratio ends F c I y) hcand)
      let C : Finset (Finset V) := cores (residualFamily ends F I)
      let eps : ℝ := phase1Ratio ends F c I y eStar
      let y' : Finset V → ℝ := fun S ↦ y S + if S ∈ C then eps else 0
      have heStar_cand : eStar ∈ phase1Candidates ends F I := hspec.1
      have heStar_sdiff : eStar ∈ Finset.univ \ I := (mem_filter.mp heStar_cand).1
      have heStar_notI : eStar ∉ I := (mem_sdiff.mp heStar_sdiff).2
      have heStar_cov : ∃ S ∈ C, eStar ∈ Cslib.Multigraph.edgeCut ends S :=
        (mem_filter.mp heStar_cand).2
      have hres_ne : (residualFamily ends F I).Nonempty := by
        obtain ⟨S, hSC, _⟩ := heStar_cov
        exact ⟨S, cores_subset _ hSC⟩
      have hcnt_pos : ∀ e ∈ phase1Candidates ends F I,
          0 < (coreCoverCount ends (residualFamily ends F I) e : ℝ) := by
        intro e he
        obtain ⟨S, hSC, heS⟩ := (mem_filter.mp he).2
        have hpos : 0 < coreCoverCount ends (residualFamily ends F I) e := by
          rw [coreCoverCount_eq_card]
          exact card_pos.mpr ⟨S, mem_filter.mpr ⟨hSC, heS⟩⟩
        exact_mod_cast hpos
      have heps_nonneg : 0 ≤ eps := by
        have hnum : 0 ≤ c eStar - dualEdgeLoad ends F y eStar := sub_nonneg.mpr (hy.2 eStar)
        have hden : 0 < (coreCoverCount ends (residualFamily ends F I) eStar : ℝ) :=
          hcnt_pos eStar heStar_cand
        exact div_nonneg hnum hden.le
      have hy'_feas : IsDualFeasible ends F c y' := by
        refine ⟨fun S hS ↦ ?_, fun e ↦ ?_⟩
        · have hy0 := hy.1 S hS
          change 0 ≤ y S + if S ∈ C then eps else 0
          split_ifs <;> linarith
        · rw [dualEdgeLoad_raise_cores]
          by_cases heI : e ∈ I
          · rw [coreCoverCount_eq_zero_of_mem_residual ends F heI]
            simp only [Nat.cast_zero, zero_mul, add_zero]
            exact hy.2 e
          · by_cases he_cand : e ∈ phase1Candidates ends F I
            · have hle_ratio : eps ≤ phase1Ratio ends F c I y e := hspec.2 e he_cand
              have hden : 0 < (coreCoverCount ends (residualFamily ends F I) e : ℝ) :=
                hcnt_pos e he_cand
              have hmul : (coreCoverCount ends (residualFamily ends F I) e : ℝ) * eps ≤
                  c e - dualEdgeLoad ends F y e := by
                have h := mul_le_mul_of_nonneg_left hle_ratio hden.le
                rwa [phase1Ratio, mul_div_cancel₀ _ hden.ne'] at h
              linarith
            · have hcnt0 : coreCoverCount ends (residualFamily ends F I) e = 0 := by
                rw [coreCoverCount_eq_card, card_eq_zero, eq_empty_iff_forall_notMem]
                intro S hS
                rw [mem_filter] at hS
                exact he_cand (mem_filter.mpr
                  ⟨mem_sdiff.mpr ⟨mem_univ e, heI⟩, ⟨S, hS.1, hS.2⟩⟩)
              rw [hcnt0]
              simp only [Nat.cast_zero, zero_mul, add_zero]
              exact hy.2 e
      have htight' : ∀ e ∈ insert eStar I, IsTightEdge ends F c y' e := by
        intro e he
        rw [mem_insert] at he
        rcases he with rfl | heI
        · rw [IsTightEdge, dualEdgeLoad_raise_cores]
          have hden : (coreCoverCount ends (residualFamily ends F I) eStar : ℝ) ≠ 0 :=
            (hcnt_pos eStar heStar_cand).ne'
          simp only [eps, phase1Ratio]
          rw [mul_div_cancel₀ _ hden]
          ring
        · rw [IsTightEdge, dualEdgeLoad_raise_cores,
            coreCoverCount_eq_zero_of_mem_residual ends F heI]
          simp only [Nat.cast_zero, zero_mul, add_zero]
          exact htight e heI
      have hdec : (Finset.univ \ insert eStar I).card < n := hn ▸ card_sdiff_insert_lt heStar_sdiff
      have hrec := ih _ hdec (insert eStar I) rfl y' hy'_feas htight'
      have hstep_eq : wgmvPhase1Aux ends F c I y =
          (⟨I, C, eps, eStar⟩ :: (wgmvPhase1Aux ends F c (insert eStar I) y').1,
            (wgmvPhase1Aux ends F c (insert eStar I) y').2) := by
        rw [wgmvPhase1Aux]
        simp only [hcand, ↓reduceDIte]
        rfl
      dsimp only at hrec ⊢
      rw [hstep_eq]
      dsimp only
      obtain ⟨hnd, hnotmem, hlen, hcov, hfeas_end, htight_end, hsum_end, hsteps⟩ := hrec
      refine ⟨?_, ?_, ?_, ?_, hfeas_end, ?_, ?_, ?_⟩
      · rw [List.map_cons, List.nodup_cons]
        exact ⟨fun hmem ↦ hnotmem eStar hmem (mem_insert_self eStar I), hnd⟩
      · intro e he
        rw [List.map_cons, List.mem_cons] at he
        rcases he with rfl | he'
        · exact heStar_notI
        · exact fun hI ↦ hnotmem e he' (mem_insert_of_mem hI)
      · rw [List.length_cons]
        have hlt_card : (Finset.univ \ insert eStar I).card < (Finset.univ \ I).card :=
          card_sdiff_insert_lt heStar_sdiff
        omega
      · have hunion : I ∪ (List.map (·.addedEdge)
            (⟨I, C, eps, eStar⟩ :: (wgmvPhase1Aux ends F c (insert eStar I) y').1)).toFinset =
            insert eStar I ∪
              (List.map (·.addedEdge) (wgmvPhase1Aux ends F c (insert eStar I) y').1).toFinset := by
          ext e
          simp only [List.map_cons, List.toFinset_cons, mem_union, mem_insert]
          tauto
        rw [hunion]
        exact hcov
      · intro e he
        have hunion : I ∪ (List.map (·.addedEdge)
            (⟨I, C, eps, eStar⟩ :: (wgmvPhase1Aux ends F c (insert eStar I) y').1)).toFinset =
            insert eStar I ∪
              (List.map (·.addedEdge) (wgmvPhase1Aux ends F c (insert eStar I) y').1).toFinset := by
          ext x
          simp only [List.map_cons, List.toFinset_cons, mem_union, mem_insert]
          tauto
        rw [hunion] at he
        exact htight_end e he
      · intro S hS
        rw [hsum_end S hS, List.map_cons, List.sum_cons]
        simp only [y']
        ring
      · intro k hk
        cases k with
        | zero =>
          simp only [List.getElem_cons_zero, List.take_zero, List.toFinset_nil, union_empty]
          exact ⟨trivial, rfl, heps_nonneg, hres_ne⟩
        | succ m =>
          have hm : m < (wgmvPhase1Aux ends F c (insert eStar I) y').1.length := by
            simp only [List.length_cons] at hk
            omega
          obtain ⟨hprev, hsc, heps', hne'⟩ := hsteps m hm
          simp only [List.getElem_cons_succ]
          refine ⟨?_, hsc, heps', hne'⟩
          rw [hprev]
          ext e
          simp only [List.map_cons, List.take_succ_cons, List.toFinset_cons, mem_union, mem_insert]
          tauto
    · -- Empty candidate set: `I` already covers `F`!
      have hstep_eq : wgmvPhase1Aux ends F c I y = ([], y) := by
        rw [wgmvPhase1Aux]
        simp only [hcand, ↓reduceDIte]
      dsimp only
      rw [hstep_eq]
      dsimp only
      have hcovI : IsCover ends F I := by
        rw [isCover_iff_residualFamily_eq_empty]
        by_contra hne_res
        obtain ⟨S, hSC⟩ := cores_nonempty_iff.mpr (nonempty_iff_ne_empty.mpr hne_res)
        have hSres := mem_residualFamily.mp (cores_subset _ hSC)
        obtain ⟨e, he⟩ := one_le_cutDeg_iff.mp (hfeas.one_le_cutDeg hSres.1)
        have he_cut : e ∈ Cslib.Multigraph.edgeCut ends S := (mem_cutEdges.mp he).2
        have he_notI : e ∉ I := by
          intro heI
          have h0 : cutEdges ends I S = ∅ := cutDeg_eq_zero_iff.mp hSres.2
          have hmem : e ∈ cutEdges ends I S := mem_cutEdges.mpr ⟨heI, he_cut⟩
          rw [h0] at hmem
          exact notMem_empty e hmem
        exact hcand ⟨e, mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ e, he_notI⟩, ⟨S, hSC, he_cut⟩⟩⟩
      refine ⟨List.nodup_nil, fun _ h ↦ absurd h (List.not_mem_nil), Nat.zero_le _, ?_, hy, ?_,
        fun _ _ ↦ by simp, fun k hk ↦ absurd hk (Nat.not_lt_zero k)⟩
      · simpa using hcovI
      · intro e he
        simpa using htight e (by simpa using he)

/-! ### Phase 2 (Reverse Delete) invariants -/

private theorem reverseDeleteLoop_subset (ends : E → Sym2 V) (F : Finset (Finset V))
    (rev : List E) (curr : Finset E) :
    reverseDeleteLoop ends F rev curr ⊆ curr := by
  induction rev generalizing curr with
  | nil => exact Subset.rfl
  | cons a rest ih =>
    simp only [reverseDeleteLoop]
    split_ifs
    · exact (ih (curr.erase a)).trans (erase_subset a curr)
    · exact ih curr

private theorem reverseDeleteLoop_isCover {ends : E → Sym2 V} {F : Finset (Finset V)}
    (rev : List E) {curr : Finset E} (hcov : IsCover ends F curr) :
    IsCover ends F (reverseDeleteLoop ends F rev curr) := by
  induction rev generalizing curr with
  | nil => exact hcov
  | cons a rest ih =>
    simp only [reverseDeleteLoop]
    split_ifs with h
    · exact ih h
    · exact ih hcov

private theorem reverseDeleteLoop_not_isCover_after {ends : E → Sym2 V} {F : Finset (Finset V)}
    (rev : List E) (hnd : rev.Nodup) {curr : Finset E} (hsub : rev.toFinset ⊆ curr)
    {k : ℕ} (hk : k < rev.length)
    (he_kept : rev[k] ∈ reverseDeleteLoop ends F rev curr) :
    ¬IsCover ends F
      ((curr \ rev.toFinset) ∪ (rev.drop (k + 1)).toFinset ∪
        ((reverseDeleteLoop ends F rev curr).erase rev[k])) := by
  induction rev generalizing curr k with
  | nil => exact absurd hk (Nat.not_lt_zero k)
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    have ha_sub : rest.toFinset ⊆ curr.erase a := by
      intro x hx
      rw [mem_erase]
      refine ⟨fun hxa ↦ hnd.1 (hxa ▸ List.mem_toFinset.mp hx),
        hsub (List.mem_toFinset.mpr (List.mem_cons_of_mem a (List.mem_toFinset.mp hx)))⟩
    simp only [reverseDeleteLoop] at he_kept ⊢
    split_ifs at he_kept ⊢ with hdel
    · -- `a` was deleted, so `k` must be `m + 1`
      cases k with
      | zero =>
        exfalso
        have hsub_out := reverseDeleteLoop_subset ends F rest (curr.erase a)
        exact (mem_erase.mp (hsub_out he_kept)).1 rfl
      | succ m =>
        have hm : m < rest.length := by simp only [List.length_cons] at hk; omega
        have hih := ih hnd.2 ha_sub hm he_kept
        intro hcov_big
        apply hih
        refine hcov_big.mono ?_
        intro x hx
        simp only [List.getElem_cons_succ, List.drop_succ_cons, mem_union, mem_sdiff,
          List.toFinset_cons, mem_insert, mem_erase] at hx ⊢
        rcases hx with (⟨hxc, hnot⟩ | hxdrop) | hxkept
        · exact Or.inl (Or.inl ⟨⟨(not_or.mp hnot).1, hxc⟩, (not_or.mp hnot).2⟩)
        · exact Or.inl (Or.inr hxdrop)
        · exact Or.inr hxkept
    · -- `a` was kept (`¬IsCover ends F (curr.erase a)`)
      cases k with
      | zero =>
        intro hcov_big
        apply hdel
        refine hcov_big.mono ?_
        intro x hx
        simp only [List.getElem_cons_zero, List.drop_succ_cons, List.drop_zero, mem_union,
          mem_sdiff, List.toFinset_cons, mem_insert, mem_erase] at hx ⊢
        rcases hx with (⟨hxc, hnot⟩ | hxrest) | ⟨hxne, hxout⟩
        · exact ⟨fun hxa ↦ hnot (Or.inl hxa), hxc⟩
        · exact mem_erase.mp (ha_sub hxrest)
        · exact ⟨hxne, reverseDeleteLoop_subset ends F rest curr hxout⟩
      | succ m =>
        have hm : m < rest.length := by simp only [List.length_cons] at hk; omega
        have hsub_rest : rest.toFinset ⊆ curr := fun x hx ↦
          hsub (List.mem_toFinset.mpr (List.mem_cons_of_mem a (List.mem_toFinset.mp hx)))
        have hih := ih hnd.2 hsub_rest hm he_kept
        intro hcov_big
        apply hih
        refine hcov_big.mono ?_
        intro x hx
        simp only [List.getElem_cons_succ, List.drop_succ_cons, mem_union, mem_sdiff,
          List.toFinset_cons, mem_insert, mem_erase] at hx ⊢
        rcases hx with (⟨hxc, hnot⟩ | hxdrop) | hxkept
        · exact Or.inl (Or.inl ⟨hxc, (not_or.mp hnot).2⟩)
        · exact Or.inl (Or.inr hxdrop)
        · exact Or.inr hxkept

/-- Suffix-minimality property of reverse delete (`main.tex:352-355`): for every prefix
`I_t = (added.take t).toFinset` of a nodup cover `added`, the surviving suffix
`I_out \ I_t` is an inclusion-minimal cover of the residual family `residualFamily ends F I_t`. -/
private theorem reverseDelete_suffix_isMinimalCover {ends : E → Sym2 V} {F : Finset (Finset V)}
    {added : List E} (hnd : added.Nodup) (hcov : IsCover ends F added.toFinset) (t : ℕ) :
    let I_out := reverseDelete ends F added
    let I_t := (added.take t).toFinset
    IsMinimalCover ends (residualFamily ends F I_t) (I_out \ I_t) := by
  intro I_out I_t
  have hI_out_sub : I_out ⊆ added.toFinset :=
    reverseDeleteLoop_subset ends F added.reverse added.toFinset
  have hI_out_cov : IsCover ends F I_out :=
    reverseDeleteLoop_isCover added.reverse hcov
  rw [isMinimalCover_iff]
  refine ⟨?_, ?_⟩
  · -- `I_out \ I_t` covers `residualFamily ends F I_t`
    rw [isCover_iff]
    intro S hS
    rw [mem_residualFamily] at hS
    obtain ⟨e, he⟩ := one_le_cutDeg_iff.mp (hI_out_cov.one_le_cutDeg hS.1)
    have he_notIt : e ∉ I_t := by
      intro heIt
      have h0 : cutEdges ends I_t S = ∅ := cutDeg_eq_zero_iff.mp hS.2
      have hmem : e ∈ cutEdges ends I_t S := mem_cutEdges.mpr ⟨heIt, (mem_cutEdges.mp he).2⟩
      rw [h0] at hmem
      exact notMem_empty e hmem
    exact one_le_cutDeg_iff.mpr
      ⟨e, mem_cutEdges.mpr ⟨mem_sdiff.mpr ⟨(mem_cutEdges.mp he).1, he_notIt⟩,
        (mem_cutEdges.mp he).2⟩⟩
  · -- Deleting any `e ∈ I_out \ I_t` leaves some set in `residualFamily ends F I_t` uncovered
    intro e he
    rw [mem_sdiff] at he
    have he_added : e ∈ added := List.mem_toFinset.mp (hI_out_sub he.1)
    obtain ⟨m, hm, hme⟩ := List.getElem_of_mem he_added
    have htm : t ≤ m := by
      by_contra hlt
      have hm_lt : m < t := by omega
      have : e ∈ added.take t := by
        rw [← hme]
        have : m < (added.take t).length := by simp [List.length_take]; omega
        have hget : (added.take t)[m] = added[m] := List.getElem_take
        exact hget ▸ List.getElem_mem this
      exact he.2 (List.mem_toFinset.mpr this)
    -- Index of `e` in `added.reverse` is `k = added.length - 1 - m`
    let k : ℕ := added.length - 1 - m
    have hk : k < added.reverse.length := by simp [k]; omega
    have hk_eq : added.reverse[k] = e := by
      rw [List.getElem_reverse]
      have hidx : added.length - 1 - k = m := by omega
      simp only [hidx, hme]
    have hnd_rev : added.reverse.Nodup := List.nodup_reverse.mpr hnd
    have hsub_rev : added.reverse.toFinset ⊆ added.toFinset := by
      intro x hx
      simpa using hx
    have hnotcov := reverseDeleteLoop_not_isCover_after added.reverse hnd_rev hsub_rev hk
      (hk_eq.symm ▸ he.1)
    -- `I_t ⊆ (added.reverse.drop (k + 1)).toFinset` because `added.reverse.drop (k + 1)`
    -- equals `(added.take m).reverse`
    have hdrop_eq : added.reverse.drop (k + 1) = (added.take m).reverse := by
      rw [List.drop_reverse]
      congr 2
      dsimp only [k]
      omega
    have hIt_sub : I_t ⊆ (added.reverse.drop (k + 1)).toFinset := by
      rw [hdrop_eq]
      intro x hx
      rw [List.mem_toFinset, List.mem_reverse]
      exact List.take_subset_take_left _ htm (List.mem_toFinset.mp hx)
    have hsub_union : I_t ∪ ((I_out \ I_t).erase e) ⊆
        (added.toFinset \ added.reverse.toFinset) ∪ (added.reverse.drop (k + 1)).toFinset ∪
          (I_out.erase added.reverse[k]) := by
      intro x hx
      rw [mem_union] at hx
      rcases hx with hxIt | hxdel
      · exact mem_union_left _ (mem_union_right _ (hIt_sub hxIt))
      · rw [mem_erase, mem_sdiff] at hxdel
        exact mem_union_right _ (mem_erase.mpr ⟨hk_eq.symm ▸ hxdel.1, hxdel.2.1⟩)
    -- Extract `S ∈ F` uncovered by the union, hence in `residualFamily ends F I_t` and uncovered
    -- by `(I_out \ I_t).erase e`
    have hnot_union : ¬IsCover ends F (I_t ∪ ((I_out \ I_t).erase e)) :=
      fun h ↦ hnotcov (h.mono hsub_union)
    rw [isCover_iff] at hnot_union
    push Not at hnot_union
    obtain ⟨S, hSF, hlt⟩ := hnot_union
    have hdeg0 : cutDeg ends (I_t ∪ ((I_out \ I_t).erase e)) S = 0 := by omega
    rw [cutDeg_union_eq_zero_iff] at hdeg0
    intro hcov_res
    have h1 := hcov_res.one_le_cutDeg (mem_residualFamily.mpr ⟨hSF, hdeg0.1⟩)
    omega

/-! ### Reduction from arbitrary minimal cover `I'` to core-touching minimal cover `I''` -/

/-- Removing from an inclusion-minimal cover `I'` all edges that cover no core of `F'` and
passing to the corresponding residual family preserves $\gamma$-pliability, `cores`,
inclusion-minimality, and core degrees, allowing direct application of Lemma `l:2C`. -/
private theorem sum_cutDeg_cores_le_ten_mul_card {ends : E → Sym2 V} {F' : Finset (Finset V)}
    {I' : Finset E} (hF' : IsGammaPliable ends F') (hF'ne : F'.Nonempty)
    (hI' : IsMinimalCover ends F' I') :
    ∑ C ∈ cores F', cutDeg ends I' C ≤ 10 * (cores F').card := by
  let I₀ : Finset E := I'.filter fun e ↦ ∀ C ∈ cores F', e ∉ Cslib.Multigraph.edgeCut ends C
  let I'' : Finset E := I' \ I₀
  let F'' : Finset (Finset V) := residualFamily ends F' I₀
  have hI₀_sub : I₀ ⊆ I' := filter_subset _ I'
  have hI''_eq : ∀ e, e ∈ I'' ↔ e ∈ I' ∧ ∃ C ∈ cores F', e ∈ Cslib.Multigraph.edgeCut ends C := by
    intro e
    simp only [I'', I₀, mem_sdiff, mem_filter]
    constructor
    · rintro ⟨he, hnot⟩
      refine ⟨he, ?_⟩
      by_contra hno
      push Not at hno
      exact hnot ⟨he, hno⟩
    · rintro ⟨he, C, hC, heC⟩
      exact ⟨he, fun h ↦ h.2 C hC heC⟩
  have hcores_in_F'' : ∀ C ∈ cores F', C ∈ F'' := by
    intro C hC
    rw [mem_residualFamily]
    refine ⟨cores_subset F' hC, cutDeg_eq_zero_iff.mpr ?_⟩
    rw [eq_empty_iff_forall_notMem]
    intro e he
    rw [mem_cutEdges] at he
    exact (mem_filter.mp he.1).2 C hC he.2
  have hcores_eq : cores F'' = cores F' := by
    ext C
    rw [mem_cores, mem_cores]
    constructor
    · rintro ⟨hCF'', hmin⟩
      have hCF' : C ∈ F' := (mem_residualFamily.mp hCF'').1
      obtain ⟨C₀, hC₀, hC₀C⟩ := exists_core_subset hCF'
      have heq : C₀ = C := hmin C₀ (hcores_in_F'' C₀ hC₀) hC₀C
      exact heq ▸ (mem_cores.mp hC₀)
    · rintro ⟨hCF', hmin⟩
      exact ⟨hcores_in_F'' C (mem_cores.mpr ⟨hCF', hmin⟩),
        fun S hSF'' hSC ↦ hmin S (mem_residualFamily.mp hSF'').1 hSC⟩
  have hF''ne : F''.Nonempty := by
    obtain ⟨C, hC⟩ := cores_nonempty_iff.mpr hF'ne
    exact ⟨C, hcores_in_F'' C hC⟩
  have hI''_min : IsMinimalCover ends F'' I'' := by
    rw [isMinimalCover_iff]
    refine ⟨?_, ?_⟩
    · rw [isCover_iff]
      intro S hS
      rw [mem_residualFamily] at hS
      obtain ⟨e, he⟩ := one_le_cutDeg_iff.mp (hI'.isCover.one_le_cutDeg hS.1)
      have he_notI₀ : e ∉ I₀ := by
        intro heI₀
        have h0 : cutEdges ends I₀ S = ∅ := cutDeg_eq_zero_iff.mp hS.2
        have hmem : e ∈ cutEdges ends I₀ S := mem_cutEdges.mpr ⟨heI₀, (mem_cutEdges.mp he).2⟩
        rw [h0] at hmem
        exact notMem_empty e hmem
      exact one_le_cutDeg_iff.mpr
        ⟨e, mem_cutEdges.mpr ⟨mem_sdiff.mpr ⟨(mem_cutEdges.mp he).1, he_notI₀⟩,
          (mem_cutEdges.mp he).2⟩⟩
    · intro e he
      have heI' : e ∈ I' := (hI''_eq e).mp he |>.1
      obtain ⟨S, hSF', hSe⟩ := hI'.exists_witnessSet heI'
      have hSF'' : S ∈ F'' := by
        rw [mem_residualFamily]
        refine ⟨hSF', cutDeg_eq_zero_iff.mpr ?_⟩
        rw [eq_empty_iff_forall_notMem]
        intro g hg
        rw [mem_cutEdges] at hg
        have hge : g = e := hSe.eq_of_mem_cutEdges (mem_cutEdges.mpr ⟨hI₀_sub hg.1, hg.2⟩)
        exact (mem_sdiff.mp he).2 (hge ▸ hg.1)
      intro hcov_del
      obtain ⟨g, hg⟩ := one_le_cutDeg_iff.mp (hcov_del.one_le_cutDeg hSF'')
      rw [mem_cutEdges, mem_erase, mem_sdiff] at hg
      have hge : g = e := hSe.eq_of_mem_cutEdges (mem_cutEdges.mpr ⟨hg.1.2.1, hg.2⟩)
      exact hg.1.1 hge
  have hcov_core : ∀ e ∈ I'', ∃ C ∈ cores F'', e ∈ Cslib.Multigraph.edgeCut ends C := by
    intro e he
    rw [hcores_eq]
    exact (hI''_eq e).mp he |>.2
  have hdeg_eq : ∀ C ∈ cores F', cutDeg ends I' C = cutDeg ends I'' C := by
    intro C hC
    rw [cutDeg_eq_card, cutDeg_eq_card]
    congr 1
    ext e
    simp only [mem_cutEdges, hI''_eq]
    constructor
    · rintro ⟨heI', heC⟩
      exact ⟨⟨heI', C, hC, heC⟩, heC⟩
    · rintro ⟨⟨heI', _⟩, heC⟩
      exact ⟨heI', heC⟩
  have h2C := sum_cutDeg_cores_le (hF'.residual I₀) hF''ne hI''_min hcov_core
  rw [hcores_eq] at h2C
  rw [Finset.sum_congr rfl hdeg_eq]
  exact h2C.trans (by omega)

/-- Reindex the sum of a mapped list as a `Fin` sum. -/
private theorem list_map_sum_eq_fin_sum {α : Type*} (l : List α) (f : α → ℝ) :
    (l.map f).sum = ∑ k : Fin l.length, f l[k.val] := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [List.map_cons, List.sum_cons, ih]
    exact (Fin.sum_univ_succ fun k : Fin (a :: rest).length ↦ f (a :: rest)[k.val]).symm

/-! ### Main Theorem (`t:main`) -/

/-- Theorem `t:main` (`main.tex:246-249`): the two-phase WGMV primal-dual algorithm with reverse
delete achieves approximation ratio `10` for Set Family Edge Cover on any feasible
$\gamma$-pliable set family `F` with nonnegative edge costs `c`.

Specifically, it produces an inclusion-minimal cover `I = wgmvCover ends F c` and a dual-feasible
solution `y = wgmvDual ends F c` (in at most `|E|` Phase-1 iterations) such that:
1. `edgeCost c I ≤ 10 * dualObj F y`,
2. `edgeCost c I ≤ 10 * primalObj c x` for every primal LP-feasible `x`,
3. `edgeCost c I ≤ 10 * edgeCost c J` for every feasible edge cover `J` of `F`. -/
theorem wgmv_approx_ratio_ten {ends : E → Sym2 V} {F : Finset (Finset V)} {c : E → ℝ}
    (hF : IsGammaPliable ends F) (hfeas : IsCover ends F Finset.univ) (hc : ∀ e, 0 ≤ c e) :
    IsMinimalCover ends F (wgmvCover ends F c) ∧
    IsDualFeasible ends F c (wgmvDual ends F c) ∧
    edgeCost c (wgmvCover ends F c) ≤ 10 * dualObj F (wgmvDual ends F c) ∧
    (∀ x : E → ℝ, IsPrimalFeasible ends F x →
      edgeCost c (wgmvCover ends F c) ≤ 10 * primalObj c x) ∧
    (∀ J : Finset E, IsCover ends F J →
      edgeCost c (wgmvCover ends F c) ≤ 10 * edgeCost c J) ∧
    (wgmvPhase1 ends F c).1.length ≤ Fintype.card E := by
  have hy0 : IsDualFeasible ends F c (fun _ ↦ 0) := by
    refine ⟨fun _ _ ↦ le_rfl, fun e ↦ ?_⟩
    simp only [dualEdgeLoad, Finset.sum_const_zero]
    exact hc e
  have htight0 : ∀ e ∈ (∅ : Finset E), IsTightEdge ends F c (fun _ ↦ 0) e :=
    fun _ h ↦ absurd h (notMem_empty _)
  have hinv := wgmvPhase1Aux_invariants hfeas ∅ (fun _ ↦ 0) hy0 htight0
  dsimp only at hinv
  obtain ⟨hnd, _, hlen, hcov1, hdual_feas, htight_all, hy_sum, hsteps⟩ := hinv
  let res := wgmvPhase1Aux ends F c ∅ (fun _ ↦ 0)
  let added : List E := res.1.map (·.addedEdge)
  let I_out : Finset E := reverseDelete ends F added
  let y_end : Finset V → ℝ := res.2
  have hcov_added : IsCover ends F added.toFinset := by
    simpa [added, res] using hcov1
  have hI_out_sub : I_out ⊆ added.toFinset :=
    reverseDeleteLoop_subset ends F added.reverse added.toFinset
  have hI_out_min : IsMinimalCover ends F I_out := by
    have h0 := reverseDelete_suffix_isMinimalCover hnd hcov_added 0
    simpa [I_out] using h0
  have htight_out : ∀ e ∈ I_out, IsTightEdge ends F c y_end e := fun e he ↦
    htight_all e (by simpa [added, res] using hI_out_sub he)
  -- Per-iteration bound: `∑ C ∈ st.stepCores, d_{I_out}(C) ≤ 10 * st.stepCores.card`
  have hstep_bound : ∀ (k : ℕ) (hk : k < res.1.length),
      (∑ C ∈ (res.1[k]).stepCores, (cutDeg ends I_out C : ℝ)) ≤
        10 * ((res.1[k]).stepCores.card : ℝ) := by
    intro k hk
    obtain ⟨hprev, hsc, _, hne_res⟩ := hsteps k hk
    have hprev_eq : (res.1[k]).prevEdges = (added.take k).toFinset := by
      simpa [added, res] using hprev
    let I_k : Finset E := (added.take k).toFinset
    let F_k : Finset (Finset V) := residualFamily ends F I_k
    have hI_k_min : IsMinimalCover ends F_k (I_out \ I_k) :=
      reverseDelete_suffix_isMinimalCover hnd hcov_added k
    have hF_k_ne : F_k.Nonempty := by
      simpa [F_k, I_k, ← hprev_eq] using hne_res
    have hnat_le := sum_cutDeg_cores_le_ten_mul_card (hF.residual I_k) hF_k_ne hI_k_min
    have hdeg_same : ∀ C ∈ cores F_k, cutDeg ends I_out C = cutDeg ends (I_out \ I_k) C := by
      intro C hC
      have hC_res := mem_residualFamily.mp (cores_subset _ hC)
      have h0 : cutEdges ends I_k C = ∅ := cutDeg_eq_zero_iff.mp hC_res.2
      rw [cutDeg_eq_card, cutDeg_eq_card]
      congr 1
      ext e
      simp only [mem_cutEdges, mem_sdiff]
      constructor
      · rintro ⟨he_out, he_cut⟩
        refine ⟨⟨he_out, fun he_Ik ↦ ?_⟩, he_cut⟩
        have hmem : e ∈ cutEdges ends I_k C := mem_cutEdges.mpr ⟨he_Ik, he_cut⟩
        rw [h0] at hmem
        exact notMem_empty e hmem
      · rintro ⟨⟨he_out, _⟩, he_cut⟩
        exact ⟨he_out, he_cut⟩
    have hnat_out : ∑ C ∈ cores F_k, cutDeg ends I_out C ≤ 10 * (cores F_k).card := by
      rw [Finset.sum_congr rfl hdeg_same]
      exact hnat_le
    rw [hsc, hprev_eq]
    exact_mod_cast hnat_out
  -- Main inequality: `edgeCost c I_out ≤ 10 * dualObj F y_end`
  have hcost_le_dual : edgeCost c I_out ≤ 10 * dualObj F y_end := by
    rw [edgeCost_eq_sum_cutDeg_mul_of_tight htight_out, dualObj]
    have hhy : ∀ S ∈ F,
        y_end S = ∑ k : Fin res.1.length,
          if S ∈ (res.1[k.val]).stepCores then (res.1[k.val]).eps else 0 := by
      intro S hS
      have hs := hy_sum S hS
      simp only [zero_add] at hs
      change (wgmvPhase1Aux ends F c ∅ (fun _ ↦ 0)).2 S = _
      rw [hs, list_map_sum_eq_fin_sum]
    have hLHS :
        ∑ S ∈ F, (cutDeg ends I_out S : ℝ) * y_end S =
          ∑ k : Fin res.1.length,
            (res.1[k.val]).eps * ∑ C ∈ (res.1[k.val]).stepCores, (cutDeg ends I_out C : ℝ) := by
      calc
        ∑ S ∈ F, (cutDeg ends I_out S : ℝ) * y_end S
            = ∑ S ∈ F, ∑ k : Fin res.1.length,
                (cutDeg ends I_out S : ℝ) *
                  (if S ∈ (res.1[k.val]).stepCores then (res.1[k.val]).eps else 0) := by
              refine Finset.sum_congr rfl fun S hS ↦ ?_
              rw [hhy S hS, Finset.mul_sum]
        _ = ∑ k : Fin res.1.length, ∑ S ∈ F,
              if S ∈ (res.1[k.val]).stepCores then
                (res.1[k.val]).eps * (cutDeg ends I_out S : ℝ)
              else 0 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun S _ ↦ ?_
              split_ifs <;> ring
        _ = ∑ k : Fin res.1.length,
              (res.1[k.val]).eps * ∑ C ∈ (res.1[k.val]).stepCores, (cutDeg ends I_out C : ℝ) := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [← Finset.sum_filter, Finset.mul_sum]
              have hsub : (res.1[k.val]).stepCores ⊆ F := by
                have hsc := (hsteps k.val k.isLt).2.1
                rw [hsc]
                exact fun S hS ↦ (mem_residualFamily.mp (cores_subset _ hS)).1
              congr 1
              ext S
              simp only [mem_filter]
              exact ⟨fun h ↦ h.2, fun h ↦ ⟨hsub h, h⟩⟩
    have hRHS :
        10 * ∑ S ∈ F, y_end S =
          ∑ k : Fin res.1.length,
            (res.1[k.val]).eps * (10 * ((res.1[k.val]).stepCores.card : ℝ)) := by
      calc
        10 * ∑ S ∈ F, y_end S
            = 10 * ∑ S ∈ F, ∑ k : Fin res.1.length,
                if S ∈ (res.1[k.val]).stepCores then (res.1[k.val]).eps else 0 := by
              congr 1
              exact Finset.sum_congr rfl hhy
        _ = 10 * ∑ k : Fin res.1.length,
              (res.1[k.val]).eps * ((res.1[k.val]).stepCores.card : ℝ) := by
              congr 1
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
              have hsub : (res.1[k.val]).stepCores ⊆ F := by
                have hsc := (hsteps k.val k.isLt).2.1
                rw [hsc]
                exact fun S hS ↦ (mem_residualFamily.mp (cores_subset _ hS)).1
              congr 3
              ext S
              simp only [mem_filter]
              exact ⟨fun h ↦ h.2, fun h ↦ ⟨hsub h, h⟩⟩
        _ = ∑ k : Fin res.1.length,
              (res.1[k.val]).eps * (10 * ((res.1[k.val]).stepCores.card : ℝ)) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hLHS, hRHS]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have heps0 : 0 ≤ (res.1[k.val]).eps := (hsteps k.val k.isLt).2.2.1
    exact mul_le_mul_of_nonneg_left (hstep_bound k.val k.isLt) heps0
  have hlen_E : (wgmvPhase1 ends F c).1.length ≤ Fintype.card E := by
    have : (Finset.univ \ (∅ : Finset E)).card = Fintype.card E := by simp
    rw [wgmvPhase1, List.length_map]
    exact this ▸ hlen
  refine ⟨hI_out_min, hdual_feas, hcost_le_dual, ?_, ?_, hlen_E⟩
  · intro x hx
    exact hcost_le_dual.trans
      (mul_le_mul_of_nonneg_left (weak_duality hx hdual_feas) (by norm_num))
  · intro J hJ
    exact hcost_le_dual.trans
      (mul_le_mul_of_nonneg_left (dualObj_le_edgeCost_of_isCover hJ hdual_feas) (by norm_num))

end WGMVAlgorithm

end Papers.arxiv_2404_00683
