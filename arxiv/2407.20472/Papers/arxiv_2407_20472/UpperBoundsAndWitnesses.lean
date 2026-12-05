module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satoshi Sugiura, "English version of
   "Screen-line counter location problem with O/D cut selection approach"", arXiv:2407.20472,
   https://arxiv.org/abs/2407.20472, DOI: https://doi.org/10.2208/jscejj.23-00244. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2407_20472.CSPFormulations
public import Papers.arxiv_2407_20472.PathAndNonlinearSCLP

import Mathlib.Tactic.Linarith

/-!
# Cross-Formulation Equivalences, Star Upper Bounds, Cut Filtering, and Witnesses

This module establishes the full equivalence across the path-based (`SCLP1`, `SCLP2`), nonlinear
cut-selection (`NCSP1`, `NCSP2`), and mixed-integer linear cut-selection (`CSP1`, `CSP2`)
formulations, proves the out-star and in-star upper bounds on `CSP1`, develops cut filtering theory
for `CSP1`, and provides concrete witnesses for joint feasibility, relaxation gaps, filter
suboptimality, and the `SCLP2` source erratum, under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Cross-formulation equivalences (`CSP1` ↔ `NCSP1` ↔ `SCLP1` and `CSP2` ↔ `NCSP2` ↔ `SCLP2`)**:
   feasibility equivalences `exists_isCSP1BinaryFeasible_iff_isSCLP1Feasible` and
   `exists_isCSP1BinaryFeasible_iff_isNCSP1Feasible`, together with optimal-value equalities
   `csp1BinaryMinValue_unit_eq_ncsp1MinValue`, `csp1MILPMinValue_unit_eq_sclp1MinValue`,
   `csp2BinaryMaxValue_unit_eq_ncsp2MaxValue`, and `csp2MILPMaxValue_unit_eq_sclp2MaxValue`.
2. **Out-star and in-star upper bounds on `CSP1`**:
   centroid star indicator vectors `outStarLinkVec` and `inStarLinkVec`, binary feasibility
   `exists_isCSP1BinaryFeasible_outStarLinkVec` and `exists_isCSP1BinaryFeasible_inStarLinkVec`,
   weighted upper bounds `csp1BinaryMinValue_le_sum_outArcs` and
   `csp1BinaryMinValue_le_sum_inArcs`, and unit-cost degree bounds for binary and MILP optimal
   values and solutions.
3. **Cut filtering theory for `CSP1`**:
   filtered feasibility `IsFilteredCSP1BinaryFeasible` and minimum value `filteredCSP1MinValue`,
   existence of filtered optima `exists_isFilteredCSP1Optimal`, lower bound
   `csp1BinaryMinValue_le_filteredCSP1MinValue`, origin-degree filtering (`originDegreeFilter`,
   `originDegreeFilter_outArcs`, `originDegreeFilteredCSP1MinValue_bounds`), and exact global-bound
   filtering (`globalBoundFilter`, `IsCSP1BinaryOptimal.isFiltered_globalBound`,
   `globalBoundFilteredCSP1MinValue_eq`).
4. **Non-vacuity, relaxation separation, suboptimality, and errata witnesses**:
   six-vertex three-centroid benchmark network `sampleSixDigraph` and joint witness
   `sampleSixDigraph_joint_witness`, strict suboptimality of origin-degree filtering
   `originDegreeFilter_strict_suboptimal_witness`, full LP relaxation gap for `CSP1`
   (`csp1_fullLP_strictly_smaller_witness`), non-integral LP relaxation gap for `CSP2`
   (`csp2_linear_relaxation_nonintegral_witness`), and the `SCLP2` source erratum separation
   `literalSCLP2_vs_repairedSCLP2_counterexample`.

## Main declarations

- `Papers.arxiv_2407_20472.exists_isCSP1BinaryFeasible_iff_isNCSP1Feasible`,
  `Papers.arxiv_2407_20472.exists_isCSP1BinaryFeasible_iff_isSCLP1Feasible`,
  `Papers.arxiv_2407_20472.csp1BinaryMinValue_unit_eq_ncsp1MinValue`,
  `Papers.arxiv_2407_20472.csp1MILPMinValue_unit_eq_sclp1MinValue`,
  `Papers.arxiv_2407_20472.csp2BinaryMaxValue_unit_eq_ncsp2MaxValue`,
  `Papers.arxiv_2407_20472.csp2MILPMaxValue_unit_eq_sclp2MaxValue`
- `Papers.arxiv_2407_20472.outStarLinkVec`, `Papers.arxiv_2407_20472.inStarLinkVec`,
  `Papers.arxiv_2407_20472.exists_isCSP1BinaryFeasible_outStarLinkVec`,
  `Papers.arxiv_2407_20472.exists_isCSP1BinaryFeasible_inStarLinkVec`,
  `Papers.arxiv_2407_20472.csp1BinaryMinValue_le_sum_outArcs`,
  `Papers.arxiv_2407_20472.csp1BinaryMinValue_le_sum_inArcs`,
  `Papers.arxiv_2407_20472.csp1BinaryMinValue_le_sum_outDegree`,
  `Papers.arxiv_2407_20472.csp1BinaryMinValue_le_sum_inDegree`,
  `Papers.arxiv_2407_20472.csp1MILPMinValue_le_sum_outDegree`,
  `Papers.arxiv_2407_20472.csp1MILPMinValue_le_sum_inDegree`,
  `Papers.arxiv_2407_20472.IsCSP1BinaryOptimal.obj_le_sum_outDegree`,
  `Papers.arxiv_2407_20472.IsCSP1BinaryOptimal.obj_le_sum_inDegree`,
  `Papers.arxiv_2407_20472.IsCSP1MILPOptimal.obj_le_sum_outDegree`,
  `Papers.arxiv_2407_20472.IsCSP1MILPOptimal.obj_le_sum_inDegree`
- `Papers.arxiv_2407_20472.IsFilteredCSP1BinaryFeasible`,
  `Papers.arxiv_2407_20472.filteredCSP1MinValue`,
  `Papers.arxiv_2407_20472.IsFilteredCSP1BinaryFeasible.isCSP1BinaryFeasible`,
  `Papers.arxiv_2407_20472.IsFilteredCSP1BinaryFeasible.isSCLP1Feasible`,
  `Papers.arxiv_2407_20472.exists_isFilteredCSP1Optimal`,
  `Papers.arxiv_2407_20472.csp1BinaryMinValue_le_filteredCSP1MinValue`,
  `Papers.arxiv_2407_20472.originDegreeFilter`,
  `Papers.arxiv_2407_20472.originDegreeFilter_outArcs`,
  `Papers.arxiv_2407_20472.originDegreeFilteredCSP1MinValue_bounds`,
  `Papers.arxiv_2407_20472.globalBoundFilter`,
  `Papers.arxiv_2407_20472.IsCSP1BinaryOptimal.isFiltered_globalBound`,
  `Papers.arxiv_2407_20472.globalBoundFilteredCSP1MinValue_eq`
- `Papers.arxiv_2407_20472.sampleSixDigraph`,
  `Papers.arxiv_2407_20472.sampleSixDigraph_joint_witness`,
  `Papers.arxiv_2407_20472.originDegreeFilter_strict_suboptimal_witness`,
  `Papers.arxiv_2407_20472.csp1_fullLP_strictly_smaller_witness`,
  `Papers.arxiv_2407_20472.csp2_linear_relaxation_nonintegral_witness`,
  `Papers.arxiv_2407_20472.literalSCLP2_vs_repairedSCLP2_counterexample`

## Source correspondence

- `tslp_csp_eng.tex`:
  - Equivalence across `SCLP1`/`NCSP1`/`CSP1` and `SCLP2`/`NCSP2`/`CSP2`:
    `exists_isCSP1BinaryFeasible_iff_isSCLP1Feasible`,
    `exists_isCSP1BinaryFeasible_iff_isNCSP1Feasible`,
    `csp1BinaryMinValue_unit_eq_ncsp1MinValue`, `csp1MILPMinValue_unit_eq_sclp1MinValue`,
    `csp2BinaryMaxValue_unit_eq_ncsp2MaxValue`, `csp2MILPMaxValue_unit_eq_sclp2MaxValue`.
  - Out-star and in-star upper bounds on `CSP1`: `outStarLinkVec`, `inStarLinkVec`,
    `exists_isCSP1BinaryFeasible_outStarLinkVec`, `exists_isCSP1BinaryFeasible_inStarLinkVec`,
    `csp1BinaryMinValue_le_sum_outArcs`, `csp1BinaryMinValue_le_sum_inArcs`,
    `csp1BinaryMinValue_le_sum_outDegree`, `csp1BinaryMinValue_le_sum_inDegree`,
    `csp1MILPMinValue_le_sum_outDegree`, `csp1MILPMinValue_le_sum_inDegree`,
    `IsCSP1BinaryOptimal.obj_le_sum_outDegree`, `IsCSP1BinaryOptimal.obj_le_sum_inDegree`,
    `IsCSP1MILPOptimal.obj_le_sum_outDegree`, `IsCSP1MILPOptimal.obj_le_sum_inDegree`.
  - Cut filtering for `CSP1`: `IsFilteredCSP1BinaryFeasible`, `filteredCSP1MinValue`,
    `exists_isFilteredCSP1Optimal`, `csp1BinaryMinValue_le_filteredCSP1MinValue`,
    `originDegreeFilter`, `originDegreeFilter_outArcs`,
    `originDegreeFilteredCSP1MinValue_bounds`, `globalBoundFilter`,
    `IsCSP1BinaryOptimal.isFiltered_globalBound`, `globalBoundFilteredCSP1MinValue_eq`.

## Formalization Notes

- `literalSCLP2_vs_repairedSCLP2_counterexample` separates the literal `SCLP2` transcription
  (`IsLiteralSCLP2Feasible`, which vanishes identically) from the repaired `SCLP2`, `NCSP2`, and
  `CSP2` formulations (which attain `1` at budget `1` on the two-vertex single-arc digraph).
-/

@[expose] public section

namespace Papers.arxiv_2407_20472

/-! ### Section 1: Cross-Formulation Equivalences -/

section CrossFormulationEquivalences

private lemma supportArcs_coe_eq_setOf_eq_one {V : Type*} [Fintype V] (G : Digraph V)
    (x : Arc G → ℝ) :
    (supportArcs G x : Set (Arc G)) = {e : Arc G | x e = 1} := by
  ext e
  simp [mem_supportArcs_iff]

private lemma csp1Obj_unit_eq_ncsp1Obj {V : Type*} [Fintype V] (G : Digraph V)
    (x : Arc G → ℝ) :
    csp1Obj (1 : Arc G → ℝ) x = ncsp1Obj G x := by
  classical
  rw [csp1Obj_apply, ncsp1Obj_def]
  simp

private lemma csp1Obj_unit_eq_sclp1Obj {V : Type*} [Fintype V] (G : Digraph V)
    (x : Arc G → ℝ) :
    csp1Obj (1 : Arc G → ℝ) x = sclp1Obj G x := by
  classical
  rw [csp1Obj_apply, sclp1Obj_def]
  simp

/-- A binary link vector `x` admits a cut-selection vector `y` making `(y, x)` binary-feasible
for `CSP1` if and only if `x` is feasible for `SCLP1`. -/
theorem exists_isCSP1BinaryFeasible_iff_isSCLP1Feasible {V : Type*} [Fintype V]
    (G : Digraph V) (W : Finset (V × V)) {x : Arc G → ℝ} (hx : Optimization.IsBinaryVec x) :
    (∃ y : CutNode G W → ℝ, IsCSP1BinaryFeasible G W y x) ↔ IsSCLP1Feasible G W x := by
  rw [exists_isCSP1BinaryFeasible_iff_forall_isSTCut G W hx,
    isSCLP1Feasible_iff_forall_isSTCut, supportArcs_coe_eq_setOf_eq_one]
  exact ⟨fun h ↦ ⟨hx, h⟩, fun h ↦ h.2⟩

/-- A binary link vector `x` admits a cut-selection vector `y` making `(y, x)` binary-feasible
for `CSP1` if and only if `x` is feasible for `NCSP1`. -/
theorem exists_isCSP1BinaryFeasible_iff_isNCSP1Feasible {V : Type*} [Fintype V]
    (G : Digraph V) (W : Finset (V × V)) {x : Arc G → ℝ} (hx : Optimization.IsBinaryVec x) :
    (∃ y : CutNode G W → ℝ, IsCSP1BinaryFeasible G W y x) ↔ IsNCSP1Feasible G W x :=
  (exists_isCSP1BinaryFeasible_iff_isSCLP1Feasible G W hx).trans
    (isNCSP1Feasible_iff_isSCLP1Feasible G W x).symm

/-- For unit link weights, the optimal binary objective value of `CSP1` equals the optimal
objective value of `NCSP1`. -/
theorem csp1BinaryMinValue_unit_eq_ncsp1MinValue {V : Type*} [Fintype V]
    (G : Digraph V) (W : Finset (V × V)) :
    csp1BinaryMinValue G W 1 = ncsp1MinValue G W := by
  rw [csp1BinaryMinValue_def, ncsp1MinValue_def]
  congr 1; ext v; simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, x, hbin, rfl⟩
    exact ⟨x, (exists_isCSP1BinaryFeasible_iff_isNCSP1Feasible G W hbin.1.2.1).1 ⟨y, hbin⟩,
      (csp1Obj_unit_eq_ncsp1Obj G x).symm⟩
  · rintro ⟨x, hncsp, rfl⟩
    have hx := (isNCSP1Feasible_iff G W x).1 hncsp |>.1
    obtain ⟨y, hy⟩ := (exists_isCSP1BinaryFeasible_iff_isNCSP1Feasible G W hx).2 hncsp
    exact ⟨y, x, hy, csp1Obj_unit_eq_ncsp1Obj G x⟩

/-- When all O/D pairs in `W` have distinct endpoints, the MILP relaxation of `CSP1` with unit
link weights attains the exact same minimum value as `SCLP1`. -/
theorem csp1MILPMinValue_unit_eq_sclp1MinValue {V : Type*} [Fintype V]
    (G : Digraph V) (W : Finset (V × V)) (hdistinct : ∀ w ∈ W, w.1 ≠ w.2) :
    csp1MILPMinValue G W 1 = sclp1MinValue G W := by
  rw [csp1MILPMinValue_eq_csp1BinaryMinValue G W hdistinct
    (t := (1 : Arc G → ℝ)) (fun _ ↦ zero_le_one),
    csp1BinaryMinValue_unit_eq_ncsp1MinValue, ncsp1MinValue_eq_sclp1MinValue]

/-- For any nonnegative link budget `0 ≤ K` and unit O/D weights, the binary maximum objective
value of `CSP2` equals the optimal objective value of `NCSP2`. -/
theorem csp2BinaryMaxValue_unit_eq_ncsp2MaxValue {V : Type*} [Fintype V]
    (G : Digraph V) (W : Finset (V × V)) {K : ℝ} (hK : 0 ≤ K) :
    csp2BinaryMaxValue G W K 1 = ncsp2MaxValue G W K := by
  obtain ⟨yC, xC, hCopt, _, hCval⟩ := exists_isCSP2Optimal G W hK (1 : CutNode G W → ℝ)
  obtain ⟨xN, hNopt, hNval⟩ := exists_isNCSP2Optimal G W hK
  refine le_antisymm ?_ ?_
  · have hCfeas := (isCSP2BinaryFeasible_iff G W K yC xC).1 hCopt.1
    have hobs : csp2Obj (1 : CutNode G W → ℝ) yC ≤ ncsp2Obj G W xC := by
      rw [ncsp2Obj_eq_card_observed G W hCfeas.1.2.1, supportArcs_coe_eq_setOf_eq_one]
      exact csp2_unit_le_card_observed G W K hCopt.1
    rw [← hCval, ← hNval]
    have hxC_ncsp : IsNCSP2Feasible G K xC :=
      (isNCSP2Feasible_iff G K xC).2 ⟨hCfeas.1.2.1, hCfeas.2.2⟩
    exact hobs.trans (hNopt.2 xC hxC_ncsp)
  · have hNfeas := (isNCSP2Feasible_iff G K xN).1 hNopt.1
    obtain ⟨y', hy'feas, hy'obj⟩ :=
      exists_isCSP2BinaryFeasible_unit_eq_card_observed G W K hNfeas.1 hNfeas.2
    have hobs : ncsp2Obj G W xN = csp2Obj (1 : CutNode G W → ℝ) y' := by
      rw [ncsp2Obj_eq_card_observed G W hNfeas.1, supportArcs_coe_eq_setOf_eq_one]
      exact hy'obj.symm
    rw [← hNval, ← hCval, hobs]
    exact hCopt.2 y' xN hy'feas

/-- For any nonnegative link budget `0 ≤ K` and unit O/D weights, the MILP relaxation of `CSP2`
attains the exact same maximum value as the repaired path-based formulation `SCLP2`. -/
theorem csp2MILPMaxValue_unit_eq_sclp2MaxValue {V : Type*} [Fintype V]
    (G : Digraph V) (W : Finset (V × V)) {K : ℝ} (hK : 0 ≤ K) :
    csp2MILPMaxValue G W K 1 = sclp2MaxValue G W K := by
  rw [csp2MILPMaxValue_eq_csp2BinaryMaxValue G W K 1,
    csp2BinaryMaxValue_unit_eq_ncsp2MaxValue G W hK, ncsp2MaxValue_eq_sclp2MaxValue G W hK]

end CrossFormulationEquivalences

/-! ### Section 2: Out-Star and In-Star Upper Bounds on CSP1 -/

section StarUpperBounds

/-- Binary link indicator vector selecting all outgoing links from vertices in `Q`. -/
noncomputable def outStarLinkVec {V : Type*} [Fintype V] (G : Digraph V) (Q : Finset V) :
    Arc G → ℝ := by
  classical exact arcIndicator G (Q.biUnion (outArcs G))

/-- Definitional unfolding of `outStarLinkVec`. -/
lemma outStarLinkVec_def {V : Type*} [Fintype V] (G : Digraph V) (Q : Finset V) :
    outStarLinkVec G Q = by classical exact arcIndicator G (Q.biUnion (outArcs G)) :=
  rfl

/-- Coordinate evaluation of `outStarLinkVec`. -/
@[simp, grind =]
theorem outStarLinkVec_apply {V : Type*} [Fintype V] (G : Digraph V) (Q : Finset V) (e : Arc G) :
    outStarLinkVec G Q e = by classical exact if e.1.1 ∈ Q then 1 else 0 := by
  classical
  rw [outStarLinkVec_def, arcIndicator_def]
  simp [Finset.mem_biUnion, mem_outArcs_iff]

/-- Binary link indicator vector selecting all incoming links to vertices in `Q`. -/
noncomputable def inStarLinkVec {V : Type*} [Fintype V] (G : Digraph V) (Q : Finset V) :
    Arc G → ℝ := by
  classical exact arcIndicator G (Q.biUnion (inArcs G))

/-- Definitional unfolding of `inStarLinkVec`. -/
lemma inStarLinkVec_def {V : Type*} [Fintype V] (G : Digraph V) (Q : Finset V) :
    inStarLinkVec G Q = by classical exact arcIndicator G (Q.biUnion (inArcs G)) :=
  rfl

/-- Coordinate evaluation of `inStarLinkVec`. -/
@[simp, grind =]
theorem inStarLinkVec_apply {V : Type*} [Fintype V] (G : Digraph V) (Q : Finset V) (e : Arc G) :
    inStarLinkVec G Q e = by classical exact if e.1.2 ∈ Q then 1 else 0 := by
  classical
  rw [inStarLinkVec_def, arcIndicator_def]
  simp [Finset.mem_biUnion, mem_inArcs_iff]

private lemma isBinaryVec_outStarLinkVec {V : Type*} [Fintype V] (G : Digraph V)
    (Q : Finset V) : Optimization.IsBinaryVec (outStarLinkVec G Q) := by
  classical rw [outStarLinkVec_def]; exact isBinaryVec_arcIndicator G _

private lemma isBinaryVec_inStarLinkVec {V : Type*} [Fintype V] (G : Digraph V)
    (Q : Finset V) : Optimization.IsBinaryVec (inStarLinkVec G Q) := by
  classical rw [inStarLinkVec_def]; exact isBinaryVec_arcIndicator G _

/-- When every O/D pair in `W` has distinct endpoints in `Q`, the out-star indicator vector
`outStarLinkVec G Q` admits a binary cut-selection vector making it `CSP1`-feasible. -/
theorem exists_isCSP1BinaryFeasible_outStarLinkVec {V : Type*} [Fintype V]
    (G : Digraph V) (Q : Finset V) (W : Finset (V × V))
    (hWQ : ∀ w ∈ W, w.1 ∈ Q ∧ w.2 ∈ Q ∧ w.1 ≠ w.2) :
    ∃ y : CutNode G W → ℝ, IsCSP1BinaryFeasible G W y (outStarLinkVec G Q) := by
  rw [exists_isCSP1BinaryFeasible_iff_forall_isSTCut G W (isBinaryVec_outStarLinkVec G Q)]
  intro w hw; rcases hWQ w hw with ⟨hw1, _, hne⟩
  refine IsSTCut.mono ?_ (outArcs_isSTCut G hne)
  intro e he; rw [Finset.mem_coe, mem_outArcs_iff] at he; simp [he, hw1]

/-- When every O/D pair in `W` has distinct endpoints in `Q`, the in-star indicator vector
`inStarLinkVec G Q` admits a binary cut-selection vector making it `CSP1`-feasible. -/
theorem exists_isCSP1BinaryFeasible_inStarLinkVec {V : Type*} [Fintype V]
    (G : Digraph V) (Q : Finset V) (W : Finset (V × V))
    (hWQ : ∀ w ∈ W, w.1 ∈ Q ∧ w.2 ∈ Q ∧ w.1 ≠ w.2) :
    ∃ y : CutNode G W → ℝ, IsCSP1BinaryFeasible G W y (inStarLinkVec G Q) := by
  rw [exists_isCSP1BinaryFeasible_iff_forall_isSTCut G W (isBinaryVec_inStarLinkVec G Q)]
  intro w hw; rcases hWQ w hw with ⟨_, hw2, hne⟩
  refine IsSTCut.mono ?_ (inArcs_isSTCut G hne)
  intro e he; rw [Finset.mem_coe, mem_inArcs_iff] at he; simp [he, hw2]

private lemma csp1Obj_outStarLinkVec {V : Type*} [Fintype V] (G : Digraph V) (Q : Finset V)
    (t : Arc G → ℝ) :
    csp1Obj t (outStarLinkVec G Q) = ∑ s ∈ Q, ∑ r ∈ outArcs G s, t r := by
  classical
  rw [csp1Obj_apply, outStarLinkVec_def]
  have hcongr : (∑ r : Arc G, t r * arcIndicator G (Q.biUnion (outArcs G)) r) =
      ∑ r : Arc G, (if r ∈ Q.biUnion (outArcs G) then t r else 0) :=
    Finset.sum_congr rfl fun r _ ↦ by
      by_cases hr : r ∈ Q.biUnion (outArcs G) <;> simp [hr]
  rw [hcongr, ← Finset.sum_filter, Finset.filter_univ_mem]
  exact Finset.sum_biUnion fun s₁ _ s₂ _ hne ↦ pairwise_disjoint_outArcs G hne

private lemma csp1Obj_inStarLinkVec {V : Type*} [Fintype V] (G : Digraph V) (Q : Finset V)
    (t : Arc G → ℝ) :
    csp1Obj t (inStarLinkVec G Q) = ∑ t₀ ∈ Q, ∑ r ∈ inArcs G t₀, t r := by
  classical
  rw [csp1Obj_apply, inStarLinkVec_def]
  have hcongr : (∑ r : Arc G, t r * arcIndicator G (Q.biUnion (inArcs G)) r) =
      ∑ r : Arc G, (if r ∈ Q.biUnion (inArcs G) then t r else 0) :=
    Finset.sum_congr rfl fun r _ ↦ by
      by_cases hr : r ∈ Q.biUnion (inArcs G) <;> simp [hr]
  rw [hcongr, ← Finset.sum_filter, Finset.filter_univ_mem]
  exact Finset.sum_biUnion fun t₁ _ t₂ _ hne ↦ pairwise_disjoint_inArcs G hne

private lemma bddBelow_csp1Binary_of_nonneg {V : Type*} [Fintype V] (G : Digraph V)
    (W : Finset (V × V)) {t : Arc G → ℝ} (ht : ∀ r, 0 ≤ t r) :
    BddBelow {v : ℝ | ∃ y x, IsCSP1BinaryFeasible G W y x ∧ csp1Obj t x = v} := by
  classical
  refine ⟨0, ?_⟩
  rintro _ ⟨y, x, hbin, rfl⟩
  rw [csp1Obj_apply]
  exact Finset.sum_nonneg fun r _ ↦ mul_nonneg (ht r) (hbin.1.2.1 r).nonneg

/-- For nonnegative link costs `t`, the optimal binary value of `CSP1` is bounded above by the
total outgoing link cost across all centroids `s ∈ Q`. -/
theorem csp1BinaryMinValue_le_sum_outArcs {V : Type*} [Fintype V]
    (G : Digraph V) (Q : Finset V) (W : Finset (V × V))
    (hWQ : ∀ w ∈ W, w.1 ∈ Q ∧ w.2 ∈ Q ∧ w.1 ≠ w.2)
    {t : Arc G → ℝ} (ht : ∀ r, 0 ≤ t r) :
    csp1BinaryMinValue G W t ≤ ∑ s ∈ Q, ∑ r ∈ outArcs G s, t r := by
  obtain ⟨y, hy⟩ := exists_isCSP1BinaryFeasible_outStarLinkVec G Q W hWQ
  rw [← csp1Obj_outStarLinkVec G Q t, csp1BinaryMinValue_def]
  exact csInf_le (bddBelow_csp1Binary_of_nonneg G W ht) ⟨y, outStarLinkVec G Q, hy, rfl⟩

/-- For nonnegative link costs `t`, the optimal binary value of `CSP1` is bounded above by the
total incoming link cost across all centroids `t₀ ∈ Q`. -/
theorem csp1BinaryMinValue_le_sum_inArcs {V : Type*} [Fintype V]
    (G : Digraph V) (Q : Finset V) (W : Finset (V × V))
    (hWQ : ∀ w ∈ W, w.1 ∈ Q ∧ w.2 ∈ Q ∧ w.1 ≠ w.2)
    {t : Arc G → ℝ} (ht : ∀ r, 0 ≤ t r) :
    csp1BinaryMinValue G W t ≤ ∑ t₀ ∈ Q, ∑ r ∈ inArcs G t₀, t r := by
  obtain ⟨y, hy⟩ := exists_isCSP1BinaryFeasible_inStarLinkVec G Q W hWQ
  rw [← csp1Obj_inStarLinkVec G Q t, csp1BinaryMinValue_def]
  exact csInf_le (bddBelow_csp1Binary_of_nonneg G W ht) ⟨y, inStarLinkVec G Q, hy, rfl⟩

private lemma sum_outArcs_unit_eq_sum_outDegree {V : Type*} [Fintype V] (G : Digraph V)
    (Q : Finset V) :
    (∑ s ∈ Q, ∑ r ∈ outArcs G s, (1 : Arc G → ℝ) r) =
      ((∑ s ∈ Q, G.outDegree s : ℕ) : ℝ) := by
  simp only [Pi.one_apply, Finset.sum_const, nsmul_eq_mul, mul_one, card_outArcs_eq_outDegree,
    Nat.cast_sum]

private lemma sum_inArcs_unit_eq_sum_inDegree {V : Type*} [Fintype V] (G : Digraph V)
    (Q : Finset V) :
    (∑ t₀ ∈ Q, ∑ r ∈ inArcs G t₀, (1 : Arc G → ℝ) r) =
      ((∑ t₀ ∈ Q, G.inDegree t₀ : ℕ) : ℝ) := by
  simp only [Pi.one_apply, Finset.sum_const, nsmul_eq_mul, mul_one, card_inArcs_eq_inDegree,
    Nat.cast_sum]

/-- For unit link weights, the optimal binary value of `CSP1` is at most the sum of outdegrees
over all centroids `s ∈ Q`. -/
theorem csp1BinaryMinValue_le_sum_outDegree {V : Type*} [Fintype V]
    (G : Digraph V) (Q : Finset V) (W : Finset (V × V))
    (hWQ : ∀ w ∈ W, w.1 ∈ Q ∧ w.2 ∈ Q ∧ w.1 ≠ w.2) :
    csp1BinaryMinValue G W 1 ≤ ((∑ s ∈ Q, G.outDegree s : ℕ) : ℝ) := by
  have h := csp1BinaryMinValue_le_sum_outArcs G Q W hWQ (t := 1) (fun _ ↦ zero_le_one)
  rwa [sum_outArcs_unit_eq_sum_outDegree] at h

/-- For unit link weights, the optimal binary value of `CSP1` is at most the sum of indegrees
over all centroids `t₀ ∈ Q`. -/
theorem csp1BinaryMinValue_le_sum_inDegree {V : Type*} [Fintype V]
    (G : Digraph V) (Q : Finset V) (W : Finset (V × V))
    (hWQ : ∀ w ∈ W, w.1 ∈ Q ∧ w.2 ∈ Q ∧ w.1 ≠ w.2) :
    csp1BinaryMinValue G W 1 ≤ ((∑ t₀ ∈ Q, G.inDegree t₀ : ℕ) : ℝ) := by
  have h := csp1BinaryMinValue_le_sum_inArcs G Q W hWQ (t := 1) (fun _ ↦ zero_le_one)
  rwa [sum_inArcs_unit_eq_sum_inDegree] at h

/-- For unit link weights, the optimal MILP value of `CSP1` is at most the sum of outdegrees
over all centroids `s ∈ Q`. -/
theorem csp1MILPMinValue_le_sum_outDegree {V : Type*} [Fintype V]
    (G : Digraph V) (Q : Finset V) (W : Finset (V × V))
    (hWQ : ∀ w ∈ W, w.1 ∈ Q ∧ w.2 ∈ Q ∧ w.1 ≠ w.2) :
    csp1MILPMinValue G W 1 ≤ ((∑ s ∈ Q, G.outDegree s : ℕ) : ℝ) := by
  rw [csp1MILPMinValue_eq_csp1BinaryMinValue G W (fun w hw ↦ (hWQ w hw).2.2)
    (t := (1 : Arc G → ℝ)) (fun _ ↦ zero_le_one)]
  exact csp1BinaryMinValue_le_sum_outDegree G Q W hWQ

/-- For unit link weights, the optimal MILP value of `CSP1` is at most the sum of indegrees
over all centroids `t₀ ∈ Q`. -/
theorem csp1MILPMinValue_le_sum_inDegree {V : Type*} [Fintype V]
    (G : Digraph V) (Q : Finset V) (W : Finset (V × V))
    (hWQ : ∀ w ∈ W, w.1 ∈ Q ∧ w.2 ∈ Q ∧ w.1 ≠ w.2) :
    csp1MILPMinValue G W 1 ≤ ((∑ t₀ ∈ Q, G.inDegree t₀ : ℕ) : ℝ) := by
  rw [csp1MILPMinValue_eq_csp1BinaryMinValue G W (fun w hw ↦ (hWQ w hw).2.2)
    (t := (1 : Arc G → ℝ)) (fun _ ↦ zero_le_one)]
  exact csp1BinaryMinValue_le_sum_inDegree G Q W hWQ

/-- Every binary-optimal solution of unit-cost `CSP1` uses at most `∑ s ∈ Q, G.outDegree s`
links. -/
theorem IsCSP1BinaryOptimal.obj_le_sum_outDegree {V : Type*} [Fintype V] {G : Digraph V}
    {W : Finset (V × V)} {y : CutNode G W → ℝ} {x : Arc G → ℝ}
    (hopt : IsCSP1BinaryOptimal G W 1 y x) {Q : Finset V}
    (hWQ : ∀ w ∈ W, w.1 ∈ Q ∧ w.2 ∈ Q ∧ w.1 ≠ w.2) :
    csp1Obj 1 x ≤ ((∑ s ∈ Q, G.outDegree s : ℕ) : ℝ) := by
  obtain ⟨y', hy'⟩ := exists_isCSP1BinaryFeasible_outStarLinkVec G Q W hWQ
  have hle := hopt.2 y' (outStarLinkVec G Q) hy'
  rwa [csp1Obj_outStarLinkVec, sum_outArcs_unit_eq_sum_outDegree] at hle

/-- Every binary-optimal solution of unit-cost `CSP1` uses at most `∑ t₀ ∈ Q, G.inDegree t₀`
links. -/
theorem IsCSP1BinaryOptimal.obj_le_sum_inDegree {V : Type*} [Fintype V] {G : Digraph V}
    {W : Finset (V × V)} {y : CutNode G W → ℝ} {x : Arc G → ℝ}
    (hopt : IsCSP1BinaryOptimal G W 1 y x) {Q : Finset V}
    (hWQ : ∀ w ∈ W, w.1 ∈ Q ∧ w.2 ∈ Q ∧ w.1 ≠ w.2) :
    csp1Obj 1 x ≤ ((∑ t₀ ∈ Q, G.inDegree t₀ : ℕ) : ℝ) := by
  obtain ⟨y', hy'⟩ := exists_isCSP1BinaryFeasible_inStarLinkVec G Q W hWQ
  have hle := hopt.2 y' (inStarLinkVec G Q) hy'
  rwa [csp1Obj_inStarLinkVec, sum_inArcs_unit_eq_sum_inDegree] at hle

/-- Every MILP-optimal solution of unit-cost `CSP1` has objective at most
`∑ s ∈ Q, G.outDegree s`. -/
theorem IsCSP1MILPOptimal.obj_le_sum_outDegree {V : Type*} [Fintype V] {G : Digraph V}
    {W : Finset (V × V)} {y : CutNode G W → ℝ} {x : Arc G → ℝ}
    (hopt : IsCSP1MILPOptimal G W 1 y x) {Q : Finset V}
    (hWQ : ∀ w ∈ W, w.1 ∈ Q ∧ w.2 ∈ Q ∧ w.1 ≠ w.2) :
    csp1Obj 1 x ≤ ((∑ s ∈ Q, G.outDegree s : ℕ) : ℝ) := by
  obtain ⟨y', hy'⟩ := exists_isCSP1BinaryFeasible_outStarLinkVec G Q W hWQ
  have hle := hopt.2 y' (outStarLinkVec G Q) hy'.isCSP1MILPFeasible
  rwa [csp1Obj_outStarLinkVec, sum_outArcs_unit_eq_sum_outDegree] at hle

/-- Every MILP-optimal solution of unit-cost `CSP1` has objective at most
`∑ t₀ ∈ Q, G.inDegree t₀`. -/
theorem IsCSP1MILPOptimal.obj_le_sum_inDegree {V : Type*} [Fintype V] {G : Digraph V}
    {W : Finset (V × V)} {y : CutNode G W → ℝ} {x : Arc G → ℝ}
    (hopt : IsCSP1MILPOptimal G W 1 y x) {Q : Finset V}
    (hWQ : ∀ w ∈ W, w.1 ∈ Q ∧ w.2 ∈ Q ∧ w.1 ≠ w.2) :
    csp1Obj 1 x ≤ ((∑ t₀ ∈ Q, G.inDegree t₀ : ℕ) : ℝ) := by
  obtain ⟨y', hy'⟩ := exists_isCSP1BinaryFeasible_inStarLinkVec G Q W hWQ
  have hle := hopt.2 y' (inStarLinkVec G Q) hy'.isCSP1MILPFeasible
  rwa [csp1Obj_inStarLinkVec, sum_inArcs_unit_eq_sum_inDegree] at hle

end StarUpperBounds

/-! ### Section 3: Cut Filtering Theory for CSP1 -/

section CutFiltering

/-- Filtered binary feasibility for `CSP1`: `(y, x)` is binary-feasible for `CSP1` and only
selects cuts `l` satisfying the per-O/D filter predicate `P l.1 l.2.1`. -/
def IsFilteredCSP1BinaryFeasible {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V))
    (P : W → Finset (Arc G) → Prop) (y : CutNode G W → ℝ) (x : Arc G → ℝ) : Prop :=
  IsCSP1BinaryFeasible G W y x ∧ ∀ l : CutNode G W, ¬ P l.1 l.2.1 → y l = 0

/-- Definitional unfolding of `IsFilteredCSP1BinaryFeasible`. -/
lemma isFilteredCSP1BinaryFeasible_def {V : Type*} [Fintype V] (G : Digraph V)
    (W : Finset (V × V)) (P : W → Finset (Arc G) → Prop) (y : CutNode G W → ℝ)
    (x : Arc G → ℝ) :
    IsFilteredCSP1BinaryFeasible G W P y x =
      (IsCSP1BinaryFeasible G W y x ∧ ∀ l : CutNode G W, ¬ P l.1 l.2.1 → y l = 0) :=
  rfl

/-- Characterization of `IsFilteredCSP1BinaryFeasible`. -/
@[simp, grind =]
theorem isFilteredCSP1BinaryFeasible_iff {V : Type*} [Fintype V] (G : Digraph V)
    (W : Finset (V × V)) (P : W → Finset (Arc G) → Prop) (y : CutNode G W → ℝ)
    (x : Arc G → ℝ) :
    IsFilteredCSP1BinaryFeasible G W P y x ↔
      IsCSP1BinaryFeasible G W y x ∧ ∀ l : CutNode G W, ¬ P l.1 l.2.1 → y l = 0 :=
  Iff.rfl

/-- Optimal binary objective value of `CSP1` restricted to cuts passing filter `P`. -/
noncomputable def filteredCSP1MinValue {V : Type*} [Fintype V] (G : Digraph V)
    (W : Finset (V × V)) (P : W → Finset (Arc G) → Prop) (t : Arc G → ℝ) : ℝ :=
  sInf {v : ℝ | ∃ y x, IsFilteredCSP1BinaryFeasible G W P y x ∧ csp1Obj t x = v}

/-- Definitional unfolding of `filteredCSP1MinValue`. -/
lemma filteredCSP1MinValue_def {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V))
    (P : W → Finset (Arc G) → Prop) (t : Arc G → ℝ) :
    filteredCSP1MinValue G W P t =
      sInf {v : ℝ | ∃ y x, IsFilteredCSP1BinaryFeasible G W P y x ∧ csp1Obj t x = v} :=
  rfl

/-- Every filtered binary-feasible solution of `CSP1` is binary-feasible for `CSP1`. -/
theorem IsFilteredCSP1BinaryFeasible.isCSP1BinaryFeasible {V : Type*} [Fintype V] {G : Digraph V}
    {W : Finset (V × V)} {P : W → Finset (Arc G) → Prop} {y : CutNode G W → ℝ}
    {x : Arc G → ℝ} (h : IsFilteredCSP1BinaryFeasible G W P y x) :
    IsCSP1BinaryFeasible G W y x :=
  h.1

/-- The link vector of any filtered binary-feasible `CSP1` solution is `SCLP1`-feasible. -/
theorem IsFilteredCSP1BinaryFeasible.isSCLP1Feasible {V : Type*} [Fintype V] {G : Digraph V}
    {W : Finset (V × V)} {P : W → Finset (Arc G) → Prop} {y : CutNode G W → ℝ}
    {x : Arc G → ℝ} (h : IsFilteredCSP1BinaryFeasible G W P y x) :
    IsSCLP1Feasible G W x :=
  (exists_isCSP1BinaryFeasible_iff_isSCLP1Feasible G W h.1.1.2.1).1 ⟨y, h.1⟩

private lemma bddBelow_csp1Binary {V : Type*} [Fintype V] (G : Digraph V)
    (W : Finset (V × V)) (t : Arc G → ℝ) :
    BddBelow {v : ℝ | ∃ y x, IsCSP1BinaryFeasible G W y x ∧ csp1Obj t x = v} := by
  classical
  refine ⟨∑ r : Arc G, min (t r) 0, ?_⟩
  rintro _ ⟨y, x, hbin, rfl⟩
  rw [csp1Obj_apply]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  rcases hbin.1.2.1 r with h0 | h1 <;> [change x r = 0 at h0; change x r = 1 at h1] <;> simp [*]

private lemma bddBelow_filteredCSP1Binary {V : Type*} [Fintype V] (G : Digraph V)
    (W : Finset (V × V)) (P : W → Finset (Arc G) → Prop) (t : Arc G → ℝ) :
    BddBelow {v : ℝ | ∃ y x, IsFilteredCSP1BinaryFeasible G W P y x ∧ csp1Obj t x = v} := by
  obtain ⟨b, hb⟩ := bddBelow_csp1Binary G W t
  exact ⟨b, fun v ⟨y, x, hfeas, hv⟩ ↦ hb ⟨y, x, hfeas.isCSP1BinaryFeasible, hv⟩⟩

/-- When every O/D pair `w : W` admits at least one `(w.1, w.2)`-cut satisfying `P w`, filtered
`CSP1` admits an optimal binary solution attaining `filteredCSP1MinValue G W P t`. -/
theorem exists_isFilteredCSP1Optimal {V : Type*} [Fintype V] (G : Digraph V)
    (W : Finset (V × V)) (P : W → Finset (Arc G) → Prop)
    (hP : ∀ w : W, ∃ c ∈ stCuts G w.1.1 w.1.2, P w c) (t : Arc G → ℝ) :
    ∃ y : CutNode G W → ℝ, ∃ x : Arc G → ℝ,
      IsFilteredCSP1BinaryFeasible G W P y x ∧
        (∀ y' x', IsFilteredCSP1BinaryFeasible G W P y' x' → csp1Obj t x ≤ csp1Obj t x') ∧
        csp1Obj t x = filteredCSP1MinValue G W P t := by
  classical
  let chosen : W → CutNode G W :=
    fun w ↦ ⟨w, Classical.choose (hP w), (Classical.choose_spec (hP w)).1⟩
  let y₀ : CutNode G W → ℝ := fun l ↦ if l = chosen l.1 then 1 else 0
  have hy₀_filt : IsFilteredCSP1BinaryFeasible G W P y₀ 1 := by
    rw [isFilteredCSP1BinaryFeasible_iff, isCSP1BinaryFeasible_iff, isMWCPBinaryFeasible_iff]
    refine ⟨⟨⟨fun l ↦ Optimization.isBinary_ite _, Optimization.isBinaryVec_one,
      fun l _ _ ↦ by dsimp only [y₀]; split_ifs <;> norm_num⟩, fun w ↦ ?_⟩, fun l hnot ↦ ?_⟩
    · have hcongr : ∑ l ∈ odCutNodes G W w, (if l = chosen l.1 then (1 : ℝ) else 0) =
          ∑ l ∈ odCutNodes G W w, (if chosen w = l then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun l hl ↦ by
          rw [(mem_odCutNodes_iff G W w l).1 hl]; exact if_congr eq_comm rfl rfl
      rw [hcongr]
      exact Finset.sum_ite_eq_of_mem (odCutNodes G W w) (chosen w) (fun _ ↦ (1 : ℝ))
        ((mem_odCutNodes_iff G W w (chosen w)).2 rfl)
    · refine ite_eq_right_iff.mpr fun hlc ↦ False.elim (hnot ?_)
      have hcut_eq : l.2.1 = (chosen l.1).2.1 := by rw [hlc]
      rw [hcut_eq]; exact (Classical.choose_spec (hP l.1)).2
  let F : Set ((CutNode G W → ℝ) × (Arc G → ℝ)) :=
    {p | IsFilteredCSP1BinaryFeasible G W P p.1 p.2}
  let φ : (CutNode G W → Bool) × (Arc G → Bool) → (CutNode G W → ℝ) × (Arc G → ℝ) :=
    fun b ↦ (fun l ↦ if b.1 l then 1 else 0, fun r ↦ if b.2 r then 1 else 0)
  have hF_sub : F ⊆ Set.range φ := by
    rintro ⟨y, x⟩ ⟨⟨⟨hy, hx, _⟩, _⟩, _⟩
    refine ⟨(fun l ↦ decide (y l = 1), fun r ↦ decide (x r = 1)), Prod.ext ?_ ?_⟩
    · ext l; rcases hy l with h | h <;> [change y l = 0 at h; change y l = 1 at h] <;> simp [φ, h]
    · ext r; rcases hx r with h | h <;> [change x r = 0 at h; change x r = 1 at h] <;> simp [φ, h]
  have hF_fin : F.Finite := (Set.finite_range φ).subset hF_sub
  obtain ⟨⟨yStar, xStar⟩, hp_mem, hp_min⟩ := Finset.exists_min_image hF_fin.toFinset
    (fun p ↦ csp1Obj t p.2) ⟨(y₀, 1), hF_fin.mem_toFinset.mpr hy₀_filt⟩
  rw [hF_fin.mem_toFinset] at hp_mem
  have hmin : ∀ y' x', IsFilteredCSP1BinaryFeasible G W P y' x' →
      csp1Obj t xStar ≤ csp1Obj t x' :=
    fun y' x' h' ↦ hp_min (y', x') (hF_fin.mem_toFinset.mpr h')
  refine ⟨yStar, xStar, hp_mem, hmin, le_antisymm ?_ ?_⟩
  · exact le_csInf ⟨csp1Obj t xStar, yStar, xStar, hp_mem, rfl⟩
      (by rintro _ ⟨y', x', h', rfl⟩; exact hmin y' x' h')
  · exact csInf_le ⟨csp1Obj t xStar, by rintro _ ⟨y', x', h', rfl⟩; exact hmin y' x' h'⟩
      ⟨yStar, xStar, hp_mem, rfl⟩

/-- Filtering cuts never decreases the minimum binary objective value of `CSP1`. -/
theorem csp1BinaryMinValue_le_filteredCSP1MinValue {V : Type*} [Fintype V] (G : Digraph V)
    (W : Finset (V × V)) (P : W → Finset (Arc G) → Prop)
    (hP : ∀ w : W, ∃ c ∈ stCuts G w.1.1 w.1.2, P w c) (t : Arc G → ℝ) :
    csp1BinaryMinValue G W t ≤ filteredCSP1MinValue G W P t := by
  obtain ⟨yStar, xStar, hfilt, _, hval⟩ := exists_isFilteredCSP1Optimal G W P hP t
  rw [← hval, csp1BinaryMinValue_def]
  exact csInf_le (bddBelow_csp1Binary G W t) ⟨yStar, xStar, hfilt.isCSP1BinaryFeasible, rfl⟩

/-- Origin-degree cut filter: retains `(w.1, w.2)`-cuts `c` whose cardinality does not exceed
the outdegree `G.outDegree w.1` of the origin centroid. -/
def originDegreeFilter {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V))
    (w : W) (c : Finset (Arc G)) : Prop :=
  c.card ≤ G.outDegree w.1.1

/-- Definitional unfolding of `originDegreeFilter`. -/
lemma originDegreeFilter_def {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V))
    (w : W) (c : Finset (Arc G)) :
    originDegreeFilter G W w c = (c.card ≤ G.outDegree w.1.1) :=
  rfl

/-- Characterization of `originDegreeFilter`. -/
@[simp, grind =]
theorem originDegreeFilter_iff {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V))
    (w : W) (c : Finset (Arc G)) :
    originDegreeFilter G W w c ↔ c.card ≤ G.outDegree w.1.1 :=
  Iff.rfl

/-- When all O/D pairs in `W` have distinct endpoints, the outgoing star `outArcs G w.1.1` is a
valid `(w.1.1, w.1.2)`-cut passing `originDegreeFilter`. -/
theorem originDegreeFilter_outArcs {V : Type*} [Fintype V] (G : Digraph V)
    (W : Finset (V × V)) (hdistinct : ∀ w ∈ W, w.1 ≠ w.2) :
    ∀ w : W, ∃ c ∈ stCuts G w.1.1 w.1.2, originDegreeFilter G W w c := by
  intro w
  refine ⟨outArcs G w.1.1, (mem_stCuts_iff G w.1.1 w.1.2 _).2
    (outArcs_isSTCut G (hdistinct w.1 w.2)), ?_⟩
  rw [originDegreeFilter_iff, card_outArcs_eq_outDegree]

/-- Two-sided bounds for origin-degree-filtered unit-cost `CSP1`: the filtered optimum lies
between the unfiltered `CSP1` minimum value and the sum of centroid outdegrees. -/
theorem originDegreeFilteredCSP1MinValue_bounds {V : Type*} [Fintype V] (G : Digraph V)
    (Q : Finset V) (W : Finset (V × V))
    (hWQ : ∀ w ∈ W, w.1 ∈ Q ∧ w.2 ∈ Q ∧ w.1 ≠ w.2) :
    csp1BinaryMinValue G W 1 ≤ filteredCSP1MinValue G W (originDegreeFilter G W) 1 ∧
      filteredCSP1MinValue G W (originDegreeFilter G W) 1 ≤
        ((∑ s ∈ Q, G.outDegree s : ℕ) : ℝ) := by
  have hdistinct : ∀ w ∈ W, w.1 ≠ w.2 := fun w hw ↦ (hWQ w hw).2.2
  refine ⟨csp1BinaryMinValue_le_filteredCSP1MinValue G W (originDegreeFilter G W)
    (originDegreeFilter_outArcs G W hdistinct) 1, ?_⟩
  classical
  let chosen : W → CutNode G W := fun w ↦
    ⟨w, outArcs G w.1.1, (mem_stCuts_iff G w.1.1 w.1.2 _).2 (outArcs_isSTCut G (hdistinct w.1 w.2))⟩
  let y₀ : CutNode G W → ℝ := fun l ↦ if l = chosen l.1 then 1 else 0
  have hy₀_filt : IsFilteredCSP1BinaryFeasible G W (originDegreeFilter G W) y₀
      (outStarLinkVec G Q) := by
    rw [isFilteredCSP1BinaryFeasible_iff, isCSP1BinaryFeasible_iff, isMWCPBinaryFeasible_iff]
    refine ⟨⟨⟨fun l ↦ Optimization.isBinary_ite _, isBinaryVec_outStarLinkVec G Q,
      fun l r hlr ↦ ?_⟩, fun w ↦ ?_⟩, fun l hnot ↦ ?_⟩
    · dsimp only [y₀]
      split_ifs with hl
      · have hr1 : r ∈ (chosen l.1).2.1 := by have hr' := (cspAdj_iff l r).1 hlr; rwa [hl] at hr'
        have hr_tail : r.1.1 = l.1.1.1 := (mem_outArcs_iff G l.1.1.1 r).1 hr1
        simp [hr_tail ▸ (hWQ l.1.1 l.1.2).1]
      · exact (isBinaryVec_outStarLinkVec G Q r).nonneg
    · have hcongr : ∑ l ∈ odCutNodes G W w, (if l = chosen l.1 then (1 : ℝ) else 0) =
          ∑ l ∈ odCutNodes G W w, (if chosen w = l then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun l hl ↦ by
          rw [(mem_odCutNodes_iff G W w l).1 hl]; exact if_congr eq_comm rfl rfl
      rw [hcongr]
      exact Finset.sum_ite_eq_of_mem (odCutNodes G W w) (chosen w) (fun _ ↦ (1 : ℝ))
        ((mem_odCutNodes_iff G W w (chosen w)).2 rfl)
    · refine ite_eq_right_iff.mpr fun hlc ↦ False.elim (hnot ?_)
      have hcut_eq : l.2.1 = (chosen l.1).2.1 := by rw [hlc]
      rw [originDegreeFilter_iff, hcut_eq]; exact (card_outArcs_eq_outDegree G l.1.1.1).le
  rw [filteredCSP1MinValue_def, ← sum_outArcs_unit_eq_sum_outDegree, ← csp1Obj_outStarLinkVec]
  exact csInf_le (bddBelow_filteredCSP1Binary G W (originDegreeFilter G W) 1)
    ⟨y₀, outStarLinkVec G Q, hy₀_filt, rfl⟩

/-- Global upper-bound cut filter: retains cuts `c` whose cardinality is at most
`min (∑ s ∈ Q, G.outDegree s) (∑ t₀ ∈ Q, G.inDegree t₀)`. -/
def globalBoundFilter {V : Type*} [Fintype V] (G : Digraph V) (Q : Finset V)
    (W : Finset (V × V)) (_ : W) (c : Finset (Arc G)) : Prop :=
  c.card ≤ min (∑ s ∈ Q, G.outDegree s) (∑ t₀ ∈ Q, G.inDegree t₀)

/-- Definitional unfolding of `globalBoundFilter`. -/
lemma globalBoundFilter_def {V : Type*} [Fintype V] (G : Digraph V) (Q : Finset V)
    (W : Finset (V × V)) (w : W) (c : Finset (Arc G)) :
    globalBoundFilter G Q W w c =
      (c.card ≤ min (∑ s ∈ Q, G.outDegree s) (∑ t₀ ∈ Q, G.inDegree t₀)) :=
  rfl

/-- Characterization of `globalBoundFilter`. -/
@[simp, grind =]
theorem globalBoundFilter_iff {V : Type*} [Fintype V] (G : Digraph V) (Q : Finset V)
    (W : Finset (V × V)) (w : W) (c : Finset (Arc G)) :
    globalBoundFilter G Q W w c ↔
      c.card ≤ min (∑ s ∈ Q, G.outDegree s) (∑ t₀ ∈ Q, G.inDegree t₀) :=
  Iff.rfl

/-- Every binary-optimal solution of unit-cost `CSP1` automatically satisfies the global
upper-bound filter `globalBoundFilter G Q W`. -/
theorem IsCSP1BinaryOptimal.isFiltered_globalBound {V : Type*} [Fintype V] {G : Digraph V}
    {W : Finset (V × V)} {y : CutNode G W → ℝ} {x : Arc G → ℝ}
    (hopt : IsCSP1BinaryOptimal G W 1 y x) {Q : Finset V}
    (hWQ : ∀ w ∈ W, w.1 ∈ Q ∧ w.2 ∈ Q ∧ w.1 ≠ w.2) :
    IsFilteredCSP1BinaryFeasible G W (globalBoundFilter G Q W) y x := by
  classical
  rw [isFilteredCSP1BinaryFeasible_iff]
  refine ⟨hopt.1, fun l hnot ↦ ?_⟩
  by_contra hne
  have hy1 : y l = 1 := (hopt.1.1.1 l).eq_one_of_ne_zero hne
  have hsub : l.2.1 ⊆ supportArcs G x := fun r hr ↦ by
    have hle : y l ≤ x r := hopt.1.1.2.2 l r ((cspAdj_iff l r).2 hr)
    rw [hy1] at hle
    exact (mem_supportArcs_iff G x r).2 (le_antisymm (hopt.1.1.2.1 r).le_one hle)
  have hcard_le : (l.2.1.card : ℝ) ≤ csp1Obj 1 x := by
    rw [csp1Obj_unit_eq_sclp1Obj, ← card_supportArcs_eq_sclp1Obj G hopt.1.1.2.1]
    exact Nat.cast_le.mpr (Finset.card_le_card hsub)
  exact hnot ((globalBoundFilter_iff G Q W l.1 l.2.1).2 (le_min
    (Nat.cast_le.mp (hcard_le.trans (hopt.obj_le_sum_outDegree hWQ)))
    (Nat.cast_le.mp (hcard_le.trans (hopt.obj_le_sum_inDegree hWQ)))))

/-- Filtering unit-cost `CSP1` by `globalBoundFilter G Q W` preserves the exact binary optimal
value. -/
theorem globalBoundFilteredCSP1MinValue_eq {V : Type*} [Fintype V] (G : Digraph V)
    (Q : Finset V) (W : Finset (V × V))
    (hWQ : ∀ w ∈ W, w.1 ∈ Q ∧ w.2 ∈ Q ∧ w.1 ≠ w.2) :
    filteredCSP1MinValue G W (globalBoundFilter G Q W) 1 = csp1BinaryMinValue G W 1 := by
  obtain ⟨yStar, xStar, hopt, hval⟩ :=
    exists_isCSP1Optimal G W (fun w hw ↦ (hWQ w hw).2.2) 1
  have hfilt : IsFilteredCSP1BinaryFeasible G W (globalBoundFilter G Q W) yStar xStar :=
    hopt.isFiltered_globalBound hWQ
  rw [← hval, filteredCSP1MinValue_def]
  exact le_antisymm
    (csInf_le (bddBelow_filteredCSP1Binary G W (globalBoundFilter G Q W) 1)
      ⟨yStar, xStar, hfilt, rfl⟩)
    (le_csInf ⟨csp1Obj 1 xStar, yStar, xStar, hfilt, rfl⟩
      (by rintro _ ⟨y', x', h', rfl⟩; exact hopt.2 y' x' h'.isCSP1BinaryFeasible))

end CutFiltering

/-! ### Section 4: Non-Vacuity, Relaxation Separation, Suboptimality, and Errata Witnesses -/

section Witnesses

private lemma two_le_card_of_mem_disjoint {α : Type*} {S A B : Finset α}
    (hdisj : Disjoint A B) (ha : ∃ a ∈ A, a ∈ S) (hb : ∃ b ∈ B, b ∈ S) : 2 ≤ S.card := by
  classical
  obtain ⟨a, haA, haS⟩ := ha; obtain ⟨b, hbB, hbS⟩ := hb
  have hab : a ≠ b := fun h ↦ Finset.disjoint_left.mp hdisj haA (h ▸ hbB)
  have hsub : {a, b} ⊆ S := by
    intro e he; rcases Finset.mem_insert.mp he with rfl | he1
    · exact haS
    · rw [Finset.mem_singleton.mp he1]; exact hbS
  simpa [Finset.card_pair hab] using Finset.card_le_card hsub

private lemma three_le_card_of_mem_disjoint {α : Type*} {S A B : Finset α} {x : α}
    (hxS : x ∈ S) (hxA : x ∉ A) (hxB : x ∉ B) (hdisj : Disjoint A B)
    (ha : ∃ a ∈ A, a ∈ S) (hb : ∃ b ∈ B, b ∈ S) : 3 ≤ S.card := by
  classical
  obtain ⟨a, haA, haS⟩ := ha; obtain ⟨b, hbB, hbS⟩ := hb
  have hab : x ≠ a := fun h ↦ hxA (h ▸ haA)
  have hac : x ≠ b := fun h ↦ hxB (h ▸ hbB)
  have hbc : a ≠ b := fun h ↦ Finset.disjoint_left.mp hdisj haA (h ▸ hbB)
  have hsub : {x, a, b} ⊆ S := by
    intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> assumption
  have hcard : ({x, a, b} : Finset α).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
  exact hcard ▸ Finset.card_le_card hsub

private lemma arc_ne_of_fst_ne {V : Type*} {G : Digraph V} {a b : Arc G} (h : a.1 ≠ b.1) :
    a ≠ b :=
  fun hab ↦ h (congrArg Subtype.val hab)

private lemma isLoopless_of_decide {V : Type*} (G : Digraph V) (h : ∀ v : V, ¬ G.Adj v v) :
    G.IsLoopless :=
  h

@[reducible] private def mkArc {V : Type*} (G : Digraph V) (u v : V)
    (h : G.Adj u v := by decide) : Arc G :=
  ⟨(u, v), h⟩

/-- Six-vertex directed road network with centroids `{0, 1, 5}`, intermediate nodes `{2, 3, 4}`,
and seven directed links `(0, 2)`, `(2, 3)`, `(2, 4)`, `(1, 3)`, `(1, 4)`, `(3, 5)`, `(4, 5)`. -/
def sampleSixDigraph : Digraph (Fin 6) where
  Adj u v :=
    (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 2 ∧ v = 4) ∨
      (u = 1 ∧ v = 3) ∨ (u = 1 ∧ v = 4) ∨ (u = 3 ∧ v = 5) ∨ (u = 4 ∧ v = 5)

/-- Definitional unfolding of `sampleSixDigraph`. -/
lemma sampleSixDigraph_def :
    sampleSixDigraph = ⟨fun u v : Fin 6 ↦
      (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 2 ∧ v = 4) ∨
        (u = 1 ∧ v = 3) ∨ (u = 1 ∧ v = 4) ∨ (u = 3 ∧ v = 5) ∨ (u = 4 ∧ v = 5)⟩ :=
  rfl

/-- Adjacency characterization for `sampleSixDigraph`. -/
@[simp, grind =]
theorem sampleSixDigraph_adj (u v : Fin 6) :
    sampleSixDigraph.Adj u v ↔
      (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 2 ∧ v = 4) ∨
        (u = 1 ∧ v = 3) ∨ (u = 1 ∧ v = 4) ∨ (u = 3 ∧ v = 5) ∨ (u = 4 ∧ v = 5) :=
  Iff.rfl

instance : DecidableRel sampleSixDigraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable
    ((u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 2 ∧ v = 4) ∨
      (u = 1 ∧ v = 3) ∨ (u = 1 ∧ v = 4) ∨ (u = 3 ∧ v = 5) ∨ (u = 4 ∧ v = 5)))

private lemma sampleSix_inArcs5_eq :
    ({mkArc sampleSixDigraph 3 5, mkArc sampleSixDigraph 4 5} : Finset (Arc sampleSixDigraph)) =
      inArcs sampleSixDigraph 5 := by
  ext ⟨⟨u, v⟩, hadj⟩; rw [mem_inArcs_iff]; simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨by rintro (h | h) <;> exact congrArg (fun a : Arc sampleSixDigraph ↦ a.1.2) h, ?_⟩
  intro h5; change v = 5 at h5; subst h5; have hu : u = 3 ∨ u = 4 := by revert u hadj; decide
  rcases hu with rfl | rfl <;> [exact Or.inl (Subtype.ext rfl); exact Or.inr (Subtype.ext rfl)]

private lemma sampleSix_cut15_hits {S : Finset (Arc sampleSixDigraph)}
    (hcut : IsSTCut sampleSixDigraph 1 5 (S : Set (Arc sampleSixDigraph))) :
    (∃ a ∈ ({mkArc sampleSixDigraph 1 3, mkArc sampleSixDigraph 3 5} :
        Finset (Arc sampleSixDigraph)), a ∈ S) ∧
      (∃ b ∈ ({mkArc sampleSixDigraph 1 4, mkArc sampleSixDigraph 4 5} :
        Finset (Arc sampleSixDigraph)), b ∈ S) := by
  refine ⟨?_, ?_⟩
  · by_contra hnot; push Not at hnot
    exact hcut ((Relation.ReflTransGen.single
        ⟨(mkArc sampleSixDigraph 1 3).2, hnot _ (by simp)⟩).trans
      (Relation.ReflTransGen.single ⟨(mkArc sampleSixDigraph 3 5).2, hnot _ (by simp)⟩))
  · by_contra hnot; push Not at hnot
    exact hcut ((Relation.ReflTransGen.single
        ⟨(mkArc sampleSixDigraph 1 4).2, hnot _ (by simp)⟩).trans
      (Relation.ReflTransGen.single ⟨(mkArc sampleSixDigraph 4 5).2, hnot _ (by simp)⟩))

private lemma sampleSix_isSTCut_empty_of_head_zero_one {u v : Fin 6} (hne : u ≠ v)
    (hv : v = 0 ∨ v = 1) : IsSTCut sampleSixDigraph u v ∅ := by
  intro hreach
  have hhead : ∀ {a b : Fin 6}, Relation.ReflTransGen sampleSixDigraph.Adj a b →
      a = b ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 := by
    intro a b hab; induction hab with
    | refl => exact Or.inl rfl
    | @tail x y _ hxy _ =>
      rcases hxy with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
        ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> tauto
  rcases hhead (Relation.ReflTransGen.mono (deleteArcs_le sampleSixDigraph ∅) _ _ hreach) with
    rfl | h | h | h | h
  · exact hne rfl
  all_goals rcases hv with rfl | rfl <;> exact absurd h (by decide)

private lemma sampleSix_isSTCut_inArcs5 {w : Fin 6 × Fin 6}
    (hwQ2 : w.2 ∈ ({0, 1, 5} : Finset (Fin 6))) (hne : w.1 ≠ w.2) :
    IsSTCut sampleSixDigraph w.1 w.2 (inArcs sampleSixDigraph 5 : Set (Arc sampleSixDigraph)) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hwQ2
  rcases hwQ2 with h0 | h1 | h5
  · exact IsSTCut.mono (Set.empty_subset _)
      (sampleSix_isSTCut_empty_of_head_zero_one hne (Or.inl h0))
  · exact IsSTCut.mono (Set.empty_subset _)
      (sampleSix_isSTCut_empty_of_head_zero_one hne (Or.inr h1))
  · rw [h5]; exact inArcs_isSTCut sampleSixDigraph (h5 ▸ hne)

private lemma sampleSix_isSTCut_05_singleton02 :
    IsSTCut sampleSixDigraph 0 5
      (({mkArc sampleSixDigraph 0 2} : Finset (Arc sampleSixDigraph)) :
        Set (Arc sampleSixDigraph)) := by
  intro h
  have h0 : ∀ v : Fin 6, Relation.ReflTransGen (deleteArcs sampleSixDigraph
      ({mkArc sampleSixDigraph 0 2} : Finset (Arc sampleSixDigraph))).Adj 0 v → v = 0 := by
    intro v hv; induction hv with
    | refl => rfl
    | @tail b c _ hbc ih =>
      subst ih; rcases hbc with ⟨hadj, hnot⟩
      rcases hadj with ⟨_, rfl⟩ | ⟨h02, _⟩ | ⟨h02, _⟩ | ⟨h01, _⟩ | ⟨h01, _⟩ |
        ⟨h03, _⟩ | ⟨h04, _⟩
      · exact absurd (by simp : mkArc sampleSixDigraph 0 2 ∈ _) hnot
      all_goals exact absurd ‹_› (by decide +revert)
  exact absurd (h0 5 h) (by decide)

private lemma sum_ite_mem_le_one {V : Type*} [Fintype V] (G : Digraph V) [DecidableEq (Arc G)]
    (S : Finset (Arc G)) (hcard : S.card = 2) :
    (by classical exact (∑ r : Arc G, if r ∈ S then (1 / 2 : ℝ) else 0 : ℝ)) ≤ (1 : ℝ) := by
  classical
  rw [← Finset.sum_filter, Finset.filter_univ_mem, Finset.sum_const, hcard, nsmul_eq_mul]; norm_num

private lemma sum_one_le_of_card_eq_one {V : Type*} [Fintype V] (G : Digraph V)
    (h : ∀ inst : Fintype (Arc G), @Fintype.card (Arc G) inst = 1) :
    (by classical exact (∑ _ : Arc G, (1 : ℝ) : ℝ)) ≤ (1 : ℝ) := by
  classical rw [Finset.sum_const, Finset.card_univ, h _]; norm_num

private lemma sum_odCutNodes_eq_of_two {V : Type*} [Fintype V] (G : Digraph V)
    (W : Finset (V × V)) (w : W) {l₁ l₂ : CutNode G W} (hne : l₁ ≠ l₂)
    (hl₁ : l₁.1 = w) (hl₂ : l₂.1 = w) (f : CutNode G W → ℝ)
    (hf : ∀ l, l.1 = w → f l = by classical exact if l = l₁ ∨ l = l₂ then 1 / 2 else 0) :
    ∑ l ∈ odCutNodes G W w, f l = 1 := by
  classical
  have hcongr : ∑ l ∈ odCutNodes G W w, f l =
      ∑ l ∈ odCutNodes G W w, (if l = l₁ ∨ l = l₂ then (1 / 2 : ℝ) else 0) :=
    Finset.sum_congr rfl fun l hl ↦ hf l ((mem_odCutNodes_iff G W w l).1 hl)
  have hfilt : (odCutNodes G W w).filter (fun l ↦ l = l₁ ∨ l = l₂) = {l₁, l₂} := by
    ext l; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨_, h⟩ ↦ h, ?_⟩; rintro (rfl | rfl)
    · exact ⟨(mem_odCutNodes_iff G W w _).2 hl₁, Or.inl rfl⟩
    · exact ⟨(mem_odCutNodes_iff G W w _).2 hl₂, Or.inr rfl⟩
  rw [hcongr, ← Finset.sum_filter, hfilt, Finset.sum_pair hne]; norm_num

private lemma sum_odCutNodes_eq_of_one {V : Type*} [Fintype V] (G : Digraph V)
    (W : Finset (V × V)) (w : W) (l₀ : CutNode G W) (hl₀ : l₀.1 = w)
    (f : CutNode G W → ℝ) (hf : ∀ l, l.1 = w → f l = by classical exact if l₀ = l then 1 else 0) :
    ∑ l ∈ odCutNodes G W w, f l = 1 := by
  classical
  rw [Finset.sum_congr rfl fun l hl ↦ hf l ((mem_odCutNodes_iff G W w l).1 hl)]
  exact Finset.sum_ite_eq_of_mem (odCutNodes G W w) l₀ (fun _ ↦ (1 : ℝ))
    ((mem_odCutNodes_iff G W w l₀).2 hl₀)

private lemma sampleSix_sum_outDegree :
    ∑ s ∈ ({0, 1, 5} : Finset (Fin 6)), sampleSixDigraph.outDegree s = 3 := by
  have h0 : sampleSixDigraph.outDegree 0 = 1 := by rw [Digraph.outDegree_eq_card_filter]; decide
  have h1 : sampleSixDigraph.outDegree 1 = 2 := by rw [Digraph.outDegree_eq_card_filter]; decide
  have h5 : sampleSixDigraph.outDegree 5 = 0 := by rw [Digraph.outDegree_eq_card_filter]; decide
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    h0, h1, h5]; rfl

private lemma sampleSix_sum_inDegree :
    ∑ t₀ ∈ ({0, 1, 5} : Finset (Fin 6)), sampleSixDigraph.inDegree t₀ = 2 := by
  have h0 : sampleSixDigraph.inDegree 0 = 0 := by rw [Digraph.inDegree_eq_card_filter]; decide
  have h1 : sampleSixDigraph.inDegree 1 = 0 := by rw [Digraph.inDegree_eq_card_filter]; decide
  have h5 : sampleSixDigraph.inDegree 5 = 2 := by rw [Digraph.inDegree_eq_card_filter]; decide
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    h0, h1, h5]; rfl

/-- Joint non-vacuity and bound witness on `sampleSixDigraph`: verifies looplessness, exactness
across `CSP1`, `SCLP1`, `NCSP1`, and `globalBoundFilter` with optimal value `2`, strict out-star
upper bound `2 < 3`, tight in-star upper bound `2 ≤ 2`, and `CSP2` max coverage `5` at budget `1`
and `6` at budget `2`. -/
theorem sampleSixDigraph_joint_witness :
    let Q : Finset (Fin 6) := {0, 1, 5}
    let W : Finset (Fin 6 × Fin 6) := (Q ×ˢ Q).filter fun w ↦ w.1 ≠ w.2
    sampleSixDigraph.IsLoopless ∧
      (∀ w ∈ W, w.1 ∈ Q ∧ w.2 ∈ Q ∧ w.1 ≠ w.2) ∧
      csp1BinaryMinValue sampleSixDigraph W 1 = 2 ∧
      csp1MILPMinValue sampleSixDigraph W 1 = 2 ∧
      sclp1MinValue sampleSixDigraph W = 2 ∧
      ncsp1MinValue sampleSixDigraph W = 2 ∧
      ((∑ s ∈ Q, sampleSixDigraph.outDegree s : ℕ) : ℝ) = 3 ∧
      csp1BinaryMinValue sampleSixDigraph W 1 <
        ((∑ s ∈ Q, sampleSixDigraph.outDegree s : ℕ) : ℝ) ∧
      ((∑ t₀ ∈ Q, sampleSixDigraph.inDegree t₀ : ℕ) : ℝ) = 2 ∧
      csp1BinaryMinValue sampleSixDigraph W 1 ≤
        ((∑ t₀ ∈ Q, sampleSixDigraph.inDegree t₀ : ℕ) : ℝ) ∧
      filteredCSP1MinValue sampleSixDigraph W (globalBoundFilter sampleSixDigraph Q W) 1 = 2 ∧
      csp2BinaryMaxValue sampleSixDigraph W 1 1 = 5 ∧
      csp2BinaryMaxValue sampleSixDigraph W 2 1 = 6 := by
  intro Q W
  have hWQ : ∀ w ∈ W, w.1 ∈ Q ∧ w.2 ∈ Q ∧ w.1 ≠ w.2 := fun w hw ↦ by
    simp only [W, Finset.mem_filter, Finset.mem_product] at hw; exact ⟨hw.1.1, hw.1.2, hw.2⟩
  have hdistinct : ∀ w ∈ W, w.1 ≠ w.2 := fun w hw ↦ (hWQ w hw).2.2
  let xIn5 : Arc sampleSixDigraph → ℝ :=
    arcIndicator sampleSixDigraph {mkArc sampleSixDigraph 3 5, mkArc sampleSixDigraph 4 5}
  have hxIn5_bin : Optimization.IsBinaryVec xIn5 := isBinaryVec_arcIndicator _ _
  have hxIn5_supp : supportArcs sampleSixDigraph xIn5 =
      {mkArc sampleSixDigraph 3 5, mkArc sampleSixDigraph 4 5} :=
    supportArcs_arcIndicator sampleSixDigraph _
  have hxIn5_obj : sclp1Obj sampleSixDigraph xIn5 = 2 := by
    rw [← card_supportArcs_eq_sclp1Obj sampleSixDigraph hxIn5_bin, hxIn5_supp,
      Finset.card_pair (arc_ne_of_fst_ne (by decide))]; norm_num
  have hxIn5_sclp1 : IsSCLP1Feasible sampleSixDigraph W xIn5 := by
    rw [isSCLP1Feasible_iff_forall_isSTCut]
    refine ⟨hxIn5_bin, fun w hw ↦ ?_⟩
    rw [hxIn5_supp, sampleSix_inArcs5_eq]
    exact sampleSix_isSTCut_inArcs5 (hWQ w hw).2.1 (hWQ w hw).2.2
  have hsclp1_eq : sclp1MinValue sampleSixDigraph W = 2 := by
    obtain ⟨xMin, hxMinOpt, _⟩ := exists_isSCLP1Optimal sampleSixDigraph W hdistinct
    have hle1 : sclp1Obj sampleSixDigraph xMin ≤ 2 := hxIn5_obj ▸ hxMinOpt.2 xIn5 hxIn5_sclp1
    have hle2 : (2 : ℝ) ≤ sclp1Obj sampleSixDigraph xMin := by
      have hfeas := (isSCLP1Feasible_iff_forall_isSTCut sampleSixDigraph W xMin).1 hxMinOpt.1
      obtain ⟨h1, h2⟩ := sampleSix_cut15_hits (hfeas.2 (1, 5) (by decide))
      have hcard : (2 : ℝ) ≤ ((supportArcs sampleSixDigraph xMin).card : ℝ) := by
        exact_mod_cast two_le_card_of_mem_disjoint (by decide) h1 h2
      rwa [card_supportArcs_eq_sclp1Obj sampleSixDigraph hfeas.1] at hcard
    linarith
  have hncsp1_eq : ncsp1MinValue sampleSixDigraph W = 2 := by
    rw [ncsp1MinValue_eq_sclp1MinValue, hsclp1_eq]
  have hcsp1Bin_eq : csp1BinaryMinValue sampleSixDigraph W 1 = 2 := by
    rw [csp1BinaryMinValue_unit_eq_ncsp1MinValue, hncsp1_eq]
  have hcsp1MILP_eq : csp1MILPMinValue sampleSixDigraph W 1 = 2 := by
    rw [csp1MILPMinValue_unit_eq_sclp1MinValue sampleSixDigraph W hdistinct, hsclp1_eq]
  have hout_eq : ((∑ s ∈ Q, sampleSixDigraph.outDegree s : ℕ) : ℝ) = 3 := by
    exact_mod_cast sampleSix_sum_outDegree
  have hin_eq : ((∑ t₀ ∈ Q, sampleSixDigraph.inDegree t₀ : ℕ) : ℝ) = 2 := by
    exact_mod_cast sampleSix_sum_inDegree
  have hglob_eq :
      filteredCSP1MinValue sampleSixDigraph W (globalBoundFilter sampleSixDigraph Q W) 1 = 2 := by
    rw [globalBoundFilteredCSP1MinValue_eq sampleSixDigraph Q W hWQ, hcsp1Bin_eq]
  have hcards : (W.erase (1, 5)).card = 5 ∧ W.card = 6 := by decide
  have hcsp2_1 : csp2BinaryMaxValue sampleSixDigraph W 1 1 = 5 := by
    classical
    rw [csp2BinaryMaxValue_unit_eq_ncsp2MaxValue sampleSixDigraph W (by norm_num)]
    obtain ⟨x1, hx1Opt, _⟩ := exists_isNCSP2Optimal sampleSixDigraph W (K := 1) (by norm_num)
    have hle5 : ncsp2Obj sampleSixDigraph W x1 ≤ 5 := by
      have hx1Feas := (isNCSP2Feasible_iff sampleSixDigraph 1 x1).1 hx1Opt.1
      have hnotcut15 : ¬ IsSTCut sampleSixDigraph 1 5
          (supportArcs sampleSixDigraph x1 : Set (Arc sampleSixDigraph)) := fun hcut15 ↦ by
        obtain ⟨h1, h2⟩ := sampleSix_cut15_hits hcut15
        have hcard : (2 : ℝ) ≤ ((supportArcs sampleSixDigraph x1).card : ℝ) := by
          exact_mod_cast two_le_card_of_mem_disjoint (by decide) h1 h2
        rw [card_supportArcs_eq_sum sampleSixDigraph hx1Feas.1] at hcard; linarith [hx1Feas.2]
      have hsub : (W.filter fun w ↦ IsSTCut sampleSixDigraph w.1 w.2
          (supportArcs sampleSixDigraph x1 : Set (Arc sampleSixDigraph))) ⊆ W.erase (1, 5) := by
        intro w hw; rcases Finset.mem_filter.1 hw with ⟨hw1, hw2⟩
        exact Finset.mem_erase.2 ⟨fun h ↦ by rw [h] at hw2; exact hnotcut15 hw2, hw1⟩
      rw [ncsp2Obj_eq_card_observed sampleSixDigraph W hx1Feas.1]
      exact_mod_cast (Finset.card_le_card hsub).trans hcards.1.le
    have hge5 : 5 ≤ ncsp2Obj sampleSixDigraph W x1 := by
      let x02 : Arc sampleSixDigraph → ℝ :=
        arcIndicator sampleSixDigraph {mkArc sampleSixDigraph 0 2}
      have hx02_bin : Optimization.IsBinaryVec x02 := isBinaryVec_arcIndicator _ _
      have hx02_supp : supportArcs sampleSixDigraph x02 = {mkArc sampleSixDigraph 0 2} :=
        supportArcs_arcIndicator sampleSixDigraph _
      have hx02_feas : IsNCSP2Feasible sampleSixDigraph 1 x02 := by
        rw [isNCSP2Feasible_iff, ← card_supportArcs_eq_sum sampleSixDigraph hx02_bin, hx02_supp]
        exact ⟨hx02_bin, by norm_num⟩
      have hsub : W.erase (1, 5) ⊆ W.filter fun w ↦ IsSTCut sampleSixDigraph w.1 w.2
          (supportArcs sampleSixDigraph x02 : Set (Arc sampleSixDigraph)) := by
        intro w hw; rw [Finset.mem_erase] at hw; refine Finset.mem_filter.2 ⟨hw.2, ?_⟩
        rw [hx02_supp]; have hwQ := hWQ w hw.2; have hw1 := hwQ.1; have hw2 := hwQ.2.1
        simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hw1 hw2
        rcases hw2 with h20 | h21 | h25
        · exact IsSTCut.mono (Set.empty_subset _)
            (sampleSix_isSTCut_empty_of_head_zero_one hwQ.2.2 (Or.inl h20))
        · exact IsSTCut.mono (Set.empty_subset _)
            (sampleSix_isSTCut_empty_of_head_zero_one hwQ.2.2 (Or.inr h21))
        · rcases hw1 with h10 | h11 | h15
          · rw [h10, h25]; exact sampleSix_isSTCut_05_singleton02
          · exact absurd (Prod.ext h11 h25) hw.1
          · exact absurd (h15.trans h25.symm) hwQ.2.2
      have hle_opt := hx1Opt.2 x02 hx02_feas
      rw [ncsp2Obj_eq_card_observed sampleSixDigraph W hx02_bin] at hle_opt
      exact (show (5 : ℝ) ≤ _ by exact_mod_cast hcards.1 ▸ Finset.card_le_card hsub).trans hle_opt
    linarith
  have hcsp2_2 : csp2BinaryMaxValue sampleSixDigraph W 2 1 = 6 := by
    classical
    rw [csp2BinaryMaxValue_unit_eq_ncsp2MaxValue sampleSixDigraph W (by norm_num)]
    obtain ⟨x2, hx2Opt, _⟩ := exists_isNCSP2Optimal sampleSixDigraph W (K := 2) (by norm_num)
    have hle6 : ncsp2Obj sampleSixDigraph W x2 ≤ 6 := by
      rw [ncsp2Obj_eq_card_observed sampleSixDigraph W hx2Opt.1.1]
      exact_mod_cast (Finset.card_filter_le _ _).trans hcards.2.le
    have hge6 : 6 ≤ ncsp2Obj sampleSixDigraph W x2 := by
      have hle_opt := hx2Opt.2 xIn5 ((isNCSP2Feasible_iff sampleSixDigraph 2 xIn5).2
        ⟨hxIn5_bin, by rw [← sclp1Obj_def]; linarith⟩)
      rw [ncsp2Obj_eq_card_observed sampleSixDigraph W hxIn5_bin] at hle_opt
      have hfilt : (W.filter fun w ↦ IsSTCut sampleSixDigraph w.1 w.2
          (supportArcs sampleSixDigraph xIn5 : Set (Arc sampleSixDigraph))) = W := by
        rw [Finset.filter_eq_self]; intro w hw; rw [hxIn5_supp, sampleSix_inArcs5_eq]
        exact sampleSix_isSTCut_inArcs5 (hWQ w hw).2.1 (hWQ w hw).2.2
      rw [hfilt, hcards.2] at hle_opt; simpa using hle_opt
    linarith
  exact ⟨isLoopless_of_decide sampleSixDigraph (by decide), hWQ, hcsp1Bin_eq, hcsp1MILP_eq,
    hsclp1_eq, hncsp1_eq, hout_eq, by linarith, hin_eq, by linarith, hglob_eq, hcsp2_1, hcsp2_2⟩

/-- Strict suboptimality of origin-degree cut filtering on `sampleSixDigraph`: restricting each
O/D pair to cuts of size at most its origin outdegree forces `(0, 2)` to be selected for `(0, 5)`,
raising the filtered minimum objective to `3` while the unfiltered `CSP1` optimum is `2`. -/
theorem originDegreeFilter_strict_suboptimal_witness :
    let Q : Finset (Fin 6) := {0, 1, 5}
    let W : Finset (Fin 6 × Fin 6) := (Q ×ˢ Q).filter fun w ↦ w.1 ≠ w.2
    filteredCSP1MinValue sampleSixDigraph W (originDegreeFilter sampleSixDigraph W) 1 = 3 ∧
      csp1BinaryMinValue sampleSixDigraph W 1 <
        filteredCSP1MinValue sampleSixDigraph W (originDegreeFilter sampleSixDigraph W) 1 := by
  intro Q W
  have hjoint := sampleSixDigraph_joint_witness
  have hWQ := hjoint.2.1; have hcsp1_eq := hjoint.2.2.1
  have hub := (originDegreeFilteredCSP1MinValue_bounds sampleSixDigraph Q W hWQ).2
  have hout_eq := hjoint.2.2.2.2.2.2.1
  have hdistinct : ∀ w ∈ W, w.1 ≠ w.2 := fun w hw ↦ (hWQ w hw).2.2
  have hdeg0 : sampleSixDigraph.outDegree 0 = 1 := by rw [Digraph.outDegree_eq_card_filter]; decide
  obtain ⟨yStar, xStar, hfilt, _, hval⟩ :=
    exists_isFilteredCSP1Optimal sampleSixDigraph W (originDegreeFilter sampleSixDigraph W)
      (originDegreeFilter_outArcs sampleSixDigraph W hdistinct) 1
  have hlb : (3 : ℝ) ≤
      filteredCSP1MinValue sampleSixDigraph W (originDegreeFilter sampleSixDigraph W) 1 := by
    classical
    rw [← hval]
    have hbin := hfilt.isCSP1BinaryFeasible
    have hx_bin : Optimization.IsBinaryVec xStar := hbin.1.2.1
    let w05 : W := ⟨(0, 5), by decide⟩
    have hex05 : ∃ l ∈ odCutNodes sampleSixDigraph W w05, yStar l ≠ 0 := by
      by_contra hnone; push Not at hnone
      have hsum := hbin.2 w05; rw [Finset.sum_eq_zero hnone] at hsum; exact zero_ne_one hsum
    obtain ⟨⟨w0', c0, hc0⟩, hl0_mem, hl0_ne⟩ := hex05
    have hl0_1 : yStar ⟨w0', c0, hc0⟩ = 1 := (hbin.1.1 ⟨w0', c0, hc0⟩).eq_one_of_ne_zero hl0_ne
    have hl0_w : w0' = w05 := (mem_odCutNodes_iff sampleSixDigraph W w05 ⟨w0', c0, hc0⟩).1 hl0_mem
    subst hl0_w
    have hc0_deg : c0.card ≤ 1 := by
      have hP : originDegreeFilter sampleSixDigraph W w05 c0 := by
        by_contra hnot; exact hl0_ne (hfilt.2 ⟨w05, c0, hc0⟩ hnot)
      rw [originDegreeFilter_iff] at hP; exact hP.trans hdeg0.le
    have hc0_cut : IsSTCut sampleSixDigraph 0 5 (c0 : Set (Arc sampleSixDigraph)) :=
      (mem_stCuts_iff sampleSixDigraph 0 5 c0).1 hc0
    have ha02_mem_cut : (⟨(0, 2), by decide⟩ : Arc sampleSixDigraph) ∈ c0 := by
      by_contra hnot02
      have hpath3 : ∃ a ∈ ({mkArc sampleSixDigraph 2 3, mkArc sampleSixDigraph 3 5} :
          Finset (Arc sampleSixDigraph)), a ∈ c0 := by
        by_contra hnot3; push Not at hnot3
        exact hc0_cut (((Relation.ReflTransGen.single (b := (2 : Fin 6)) ⟨by decide, hnot02⟩).trans
          (Relation.ReflTransGen.single ⟨(mkArc sampleSixDigraph 2 3).2, hnot3 _ (by simp)⟩)).trans
          (Relation.ReflTransGen.single ⟨(mkArc sampleSixDigraph 3 5).2, hnot3 _ (by simp)⟩))
      have hpath4 : ∃ b ∈ ({mkArc sampleSixDigraph 2 4, mkArc sampleSixDigraph 4 5} :
          Finset (Arc sampleSixDigraph)), b ∈ c0 := by
        by_contra hnot4; push Not at hnot4
        exact hc0_cut (((Relation.ReflTransGen.single (b := (2 : Fin 6)) ⟨by decide, hnot02⟩).trans
          (Relation.ReflTransGen.single ⟨(mkArc sampleSixDigraph 2 4).2, hnot4 _ (by simp)⟩)).trans
          (Relation.ReflTransGen.single ⟨(mkArc sampleSixDigraph 4 5).2, hnot4 _ (by simp)⟩))
      have h2le : 2 ≤ c0.card := two_le_card_of_mem_disjoint (by decide) hpath3 hpath4; omega
    have h02_supp : (⟨(0, 2), by decide⟩ : Arc sampleSixDigraph) ∈
        supportArcs sampleSixDigraph xStar := by
      have hle : yStar ⟨w05, c0, hc0⟩ ≤ xStar ⟨(0, 2), by decide⟩ :=
        hbin.1.2.2 ⟨w05, c0, hc0⟩ ⟨(0, 2), by decide⟩
          ((cspAdj_iff ⟨w05, c0, hc0⟩ ⟨(0, 2), by decide⟩).2 ha02_mem_cut)
      rw [hl0_1] at hle
      exact (mem_supportArcs_iff sampleSixDigraph xStar ⟨(0, 2), by decide⟩).2
        (le_antisymm (hx_bin ⟨(0, 2), by decide⟩).le_one hle)
    have hcut15 : IsSTCut sampleSixDigraph 1 5
        (supportArcs sampleSixDigraph xStar : Set (Arc sampleSixDigraph)) := by
      rw [supportArcs_coe_eq_setOf_eq_one]
      exact (exists_isCSP1BinaryFeasible_iff_forall_isSTCut sampleSixDigraph W hx_bin).1
        ⟨yStar, hbin⟩ (1, 5) (by decide)
    obtain ⟨h13, h14⟩ := sampleSix_cut15_hits hcut15
    have hcardR : (3 : ℝ) ≤ ((supportArcs sampleSixDigraph xStar).card : ℝ) := by
      exact_mod_cast three_le_card_of_mem_disjoint h02_supp (by decide) (by decide)
        (by decide) h13 h14
    rwa [card_supportArcs_eq_sclp1Obj sampleSixDigraph hx_bin,
      ← csp1Obj_unit_eq_sclp1Obj] at hcardR
  exact ⟨by linarith, by linarith⟩

private def lpGapDigraph : Digraph (Fin 6) where
  Adj u v :=
    (u = 0 ∧ v = 2) ∨ (u = 0 ∧ v = 4) ∨ (u = 1 ∧ v = 2) ∨
      (u = 1 ∧ v = 4) ∨ (u = 2 ∧ v = 3) ∨ (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 3)

private instance : DecidableRel lpGapDigraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable
    ((u = 0 ∧ v = 2) ∨ (u = 0 ∧ v = 4) ∨ (u = 1 ∧ v = 2) ∨
      (u = 1 ∧ v = 4) ∨ (u = 2 ∧ v = 3) ∨ (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 3)))

private lemma lpGap_cut03_card_ge_two {S : Finset (Arc lpGapDigraph)}
    (hcut : IsSTCut lpGapDigraph 0 3 (S : Set (Arc lpGapDigraph))) : 2 ≤ S.card := by
  have h1 : ∃ a ∈ ({mkArc lpGapDigraph 0 2, mkArc lpGapDigraph 2 3} :
      Finset (Arc lpGapDigraph)), a ∈ S := by
    by_contra hnot; push Not at hnot
    exact hcut ((Relation.ReflTransGen.single
        ⟨(mkArc lpGapDigraph 0 2).2, hnot _ (by simp)⟩).trans
      (Relation.ReflTransGen.single ⟨(mkArc lpGapDigraph 2 3).2, hnot _ (by simp)⟩))
  have h2 : ∃ b ∈ ({mkArc lpGapDigraph 0 4, mkArc lpGapDigraph 4 5, mkArc lpGapDigraph 5 3} :
      Finset (Arc lpGapDigraph)), b ∈ S := by
    by_contra hnot; push Not at hnot
    exact hcut (((Relation.ReflTransGen.single
        ⟨(mkArc lpGapDigraph 0 4).2, hnot _ (by simp)⟩).trans
      (Relation.ReflTransGen.single ⟨(mkArc lpGapDigraph 4 5).2, hnot _ (by simp)⟩)).trans
      (Relation.ReflTransGen.single ⟨(mkArc lpGapDigraph 5 3).2, hnot _ (by simp)⟩))
  exact two_le_card_of_mem_disjoint (by decide) h1 h2

private lemma lpGap_isSTCut_empty_of_head_zero_one {u v : Fin 6} (hne : u ≠ v)
    (hv : v = 0 ∨ v = 1) : IsSTCut lpGapDigraph u v ∅ := by
  intro hreach
  have hhead : ∀ {a b : Fin 6}, Relation.ReflTransGen lpGapDigraph.Adj a b →
      a = b ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 := by
    intro a b hab; induction hab with
    | refl => exact Or.inl rfl
    | @tail x y _ hxy _ =>
      rcases hxy with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
        ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> tauto
  rcases hhead (Relation.ReflTransGen.mono (deleteArcs_le lpGapDigraph ∅) _ _ hreach) with
    rfl | h | h | h | h
  · exact hne rfl
  all_goals rcases hv with rfl | rfl <;> exact absurd h (by decide)

private lemma lpGap_isSTCut_c1 {s : Fin 6} (hs : s = 0 ∨ s = 1) :
    IsSTCut lpGapDigraph s 3
      (({mkArc lpGapDigraph 2 3, mkArc lpGapDigraph 4 5} : Finset (Arc lpGapDigraph)) :
        Set (Arc lpGapDigraph)) := by
  intro hreach
  have hinv : ∀ v : Fin 6,
      Relation.ReflTransGen (deleteArcs lpGapDigraph ({mkArc lpGapDigraph 2 3,
        mkArc lpGapDigraph 4 5} : Finset (Arc lpGapDigraph))).Adj s v → v = s ∨ v = 2 ∨ v = 4 := by
    intro v hv; induction hv with
    | refl => exact Or.inl rfl
    | @tail b c _ hbc _ =>
      rcases hbc with ⟨hadj, hnot⟩
      rcases hadj with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨rfl, hc3⟩ |
        ⟨rfl, hc5⟩ | ⟨h53, _⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · subst hc3; exact absurd (Finset.mem_coe.2 (Finset.mem_insert_self _ _)) hnot
      · subst hc5; exact absurd
          (Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) hnot
      · rcases ‹b = s ∨ b = 2 ∨ b = 4› with rfl | h2 | h4
        · rcases hs with rfl | rfl <;> exact absurd h53 (by decide)
        · exact absurd (h2.symm.trans h53) (by decide)
        · exact absurd (h4.symm.trans h53) (by decide)
  rcases hinv 3 hreach with h3 | h3 | h3
  · rcases hs with rfl | rfl <;> exact absurd h3 (by decide)
  · exact absurd h3 (by decide)
  · exact absurd h3 (by decide)

private lemma lpGap_inArcs3_eq :
    ({mkArc lpGapDigraph 2 3, mkArc lpGapDigraph 5 3} : Finset (Arc lpGapDigraph)) =
      inArcs lpGapDigraph 3 := by
  ext e; rw [mem_inArcs_iff]; simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨by rintro (rfl | rfl) <;> rfl, fun h3 ↦ ?_⟩
  rcases e with ⟨⟨u, v⟩, hadj⟩; change v = 3 at h3; subst h3
  have hu : u = 2 ∨ u = 5 := by revert u hadj; decide
  rcases hu with rfl | rfl <;> [exact Or.inl (Subtype.ext rfl); exact Or.inr (Subtype.ext rfl)]

private lemma lpGap_isSTCut_c2 {s : Fin 6} (hs : s = 0 ∨ s = 1) :
    IsSTCut lpGapDigraph s 3
      (({mkArc lpGapDigraph 2 3, mkArc lpGapDigraph 5 3} : Finset (Arc lpGapDigraph)) :
        Set (Arc lpGapDigraph)) := by
  rw [lpGap_inArcs3_eq]; rcases hs with rfl | rfl <;> exact inArcs_isSTCut lpGapDigraph (by decide)

/-- Linear-programming relaxation gap witness for `CSP1`: on a loopless six-vertex three-centroid
network, relaxing both cut-selection variables `y` and link variables `x` to `[0, 1]` yields a
fractional solution of objective `3 / 2`, strictly smaller than `csp1MILPMinValue = 2`. -/
theorem csp1_fullLP_strictly_smaller_witness :
    ∃ (G : Digraph (Fin 6)) (Q : Finset (Fin 6)) (y : CutNode G ((Q ×ˢ Q).filter
      fun w ↦ w.1 ≠ w.2) → ℝ) (x : Arc G → ℝ),
      let W := (Q ×ˢ Q).filter fun w ↦ w.1 ≠ w.2
      G.IsLoopless ∧ Q.card = 3 ∧
        Optimization.IsUnitIntervalVec y ∧ Optimization.IsUnitIntervalVec x ∧
        (∀ l r, cspAdj l r → y l ≤ x r) ∧
        (∀ w : W, ∑ l ∈ odCutNodes G W w, y l = 1) ∧
        csp1Obj 1 x = 3 / 2 ∧ csp1MILPMinValue G W 1 = 2 ∧
        csp1Obj 1 x < csp1MILPMinValue G W 1 := by
  let Q : Finset (Fin 6) := {0, 1, 3}
  let W : Finset (Fin 6 × Fin 6) := (Q ×ˢ Q).filter fun w ↦ w.1 ≠ w.2
  let c₁ : Finset (Arc lpGapDigraph) := {mkArc lpGapDigraph 2 3, mkArc lpGapDigraph 4 5}
  let c₂ : Finset (Arc lpGapDigraph) := {mkArc lpGapDigraph 2 3, mkArc lpGapDigraph 5 3}
  have hc₁₂_ne : c₁ ≠ c₂ := fun heq ↦ by
    have hmem : mkArc lpGapDigraph 4 5 ∈ c₂ :=
      heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [c₂, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h2
    · exact arc_ne_of_fst_ne (by decide) h1
    · exact arc_ne_of_fst_ne (by decide) h2
  have hc₁_cut : ∀ w ∈ W, IsSTCut lpGapDigraph w.1 w.2 (c₁ : Set (Arc lpGapDigraph)) := by
    rintro ⟨u, v⟩ hw
    simp only [W, Q, Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
      Finset.mem_singleton] at hw
    rcases hw with ⟨⟨hw1, hw2⟩, hne⟩
    rcases hw2 with rfl | rfl | rfl
    · exact IsSTCut.mono (Set.empty_subset _)
        (lpGap_isSTCut_empty_of_head_zero_one hne (Or.inl rfl))
    · exact IsSTCut.mono (Set.empty_subset _)
        (lpGap_isSTCut_empty_of_head_zero_one hne (Or.inr rfl))
    · rcases hw1 with rfl | rfl | rfl
      · exact lpGap_isSTCut_c1 (Or.inl rfl)
      · exact lpGap_isSTCut_c1 (Or.inr rfl)
      · exact absurd rfl hne
  have hdistinct : ∀ w ∈ W, w.1 ≠ w.2 := fun w hw ↦ (Finset.mem_filter.1 hw).2
  have hmilp_eq : csp1MILPMinValue lpGapDigraph W 1 = 2 := by
    rw [csp1MILPMinValue_eq_csp1BinaryMinValue lpGapDigraph W hdistinct
      (t := (1 : Arc lpGapDigraph → ℝ)) (fun _ ↦ zero_le_one)]
    let x1 : Arc lpGapDigraph → ℝ := arcIndicator lpGapDigraph c₁
    have hx1_bin : Optimization.IsBinaryVec x1 := isBinaryVec_arcIndicator _ _
    have hx1_supp : supportArcs lpGapDigraph x1 = c₁ := supportArcs_arcIndicator lpGapDigraph _
    obtain ⟨y1, hy1⟩ : ∃ y1, IsCSP1BinaryFeasible lpGapDigraph W y1 x1 := by
      rw [exists_isCSP1BinaryFeasible_iff_forall_isSTCut lpGapDigraph W hx1_bin]
      intro w hw; rw [← supportArcs_coe_eq_setOf_eq_one, hx1_supp]; exact hc₁_cut w hw
    have hx1_obj : csp1Obj (1 : Arc lpGapDigraph → ℝ) x1 = 2 := by
      rw [csp1Obj_unit_eq_sclp1Obj, ← card_supportArcs_eq_sclp1Obj lpGapDigraph hx1_bin,
        hx1_supp, Finset.card_pair (arc_ne_of_fst_ne (by decide))]; norm_num
    obtain ⟨yMin, xMin, hMinOpt, _⟩ := exists_isCSP1Optimal lpGapDigraph W hdistinct 1
    have hle1 : csp1Obj (1 : Arc lpGapDigraph → ℝ) xMin ≤ 2 := hx1_obj ▸ hMinOpt.2 y1 x1 hy1
    have hle2 : (2 : ℝ) ≤ csp1Obj (1 : Arc lpGapDigraph → ℝ) xMin := by
      have hxMin_bin := hMinOpt.1.1.2.1
      have hcut03 : IsSTCut lpGapDigraph 0 3
          (supportArcs lpGapDigraph xMin : Set (Arc lpGapDigraph)) := by
        rw [supportArcs_coe_eq_setOf_eq_one]
        exact (exists_isCSP1BinaryFeasible_iff_forall_isSTCut lpGapDigraph W hxMin_bin).1
          ⟨yMin, hMinOpt.1⟩ (0, 3) (by decide)
      have hcard : (2 : ℝ) ≤ ((supportArcs lpGapDigraph xMin).card : ℝ) := by
        exact_mod_cast lpGap_cut03_card_ge_two hcut03
      rwa [card_supportArcs_eq_sclp1Obj lpGapDigraph hxMin_bin,
        ← csp1Obj_unit_eq_sclp1Obj] at hcard
    linarith
  let xLP : Arc lpGapDigraph → ℝ := fun r ↦
    if r ∈ ({mkArc lpGapDigraph 2 3, mkArc lpGapDigraph 4 5, mkArc lpGapDigraph 5 3} :
      Finset (Arc lpGapDigraph)) then 1 / 2 else 0
  let yLP : CutNode lpGapDigraph W → ℝ := fun l ↦
    if l.1.1 = (0, 3) ∨ l.1.1 = (1, 3) then
      if l.2.1 = c₁ ∨ l.2.1 = c₂ then 1 / 2 else 0
    else
      if l.2.1 = ∅ then 1 else 0
  have hyLP_unit : Optimization.IsUnitIntervalVec yLP := fun l ↦ by
    dsimp only [yLP]; split_ifs <;> constructor <;> norm_num
  have hxLP_unit : Optimization.IsUnitIntervalVec xLP := fun r ↦ by
    dsimp only [xLP]; split_ifs <;> constructor <;> norm_num
  have hadjLP : ∀ l r, cspAdj l r → yLP l ≤ xLP r := by
    intro l r hlr; have hr_mem : r ∈ l.2.1 := (cspAdj_iff l r).1 hlr; dsimp only [yLP]
    split_ifs with hw hc h0
    · have hrS : r ∈ ({mkArc lpGapDigraph 2 3, mkArc lpGapDigraph 4 5, mkArc lpGapDigraph 5 3} :
          Finset (Arc lpGapDigraph)) := by
        rcases hc with h1 | h2
        · rw [h1] at hr_mem; simp only [c₁, Finset.mem_insert, Finset.mem_singleton] at hr_mem
          rcases hr_mem with rfl | rfl <;> simp
        · rw [h2] at hr_mem; simp only [c₂, Finset.mem_insert, Finset.mem_singleton] at hr_mem
          rcases hr_mem with rfl | rfl <;> simp
      dsimp only [xLP]; rw [ite_eq_left hrS]
    · exact (hxLP_unit r).1
    · rw [h0] at hr_mem; exact absurd hr_mem (Finset.notMem_empty _)
    · exact (hxLP_unit r).1
  have hsumLP : ∀ w : W, ∑ l ∈ odCutNodes lpGapDigraph W w, yLP l = 1 := by
    classical
    intro w; have hw_mem := w.2
    simp only [W, Q, Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
      Finset.mem_singleton] at hw_mem
    rcases hw_mem with ⟨⟨hw1, hw2⟩, hne⟩
    by_cases h03 : w.1 = (0, 3) ∨ w.1 = (1, 3)
    · have hc₁_w : c₁ ∈ stCuts lpGapDigraph w.1.1 w.1.2 :=
        (mem_stCuts_iff lpGapDigraph w.1.1 w.1.2 c₁).2 (hc₁_cut w.1 w.2)
      have hc₂_w : c₂ ∈ stCuts lpGapDigraph w.1.1 w.1.2 := by
        rw [mem_stCuts_iff]
        rcases h03 with h0 | h1 <;> [rw [h0]; rw [h1]] <;> exact lpGap_isSTCut_c2 (by simp)
      let l₁ : CutNode lpGapDigraph W := ⟨w, c₁, hc₁_w⟩
      let l₂ : CutNode lpGapDigraph W := ⟨w, c₂, hc₂_w⟩
      have hl₁₂_ne : l₁ ≠ l₂ :=
        fun heq ↦ hc₁₂_ne (congrArg (fun l : CutNode lpGapDigraph W ↦ l.2.1) heq)
      refine sum_odCutNodes_eq_of_two lpGapDigraph W w hl₁₂_ne rfl rfl yLP fun l hl ↦ ?_
      dsimp only [yLP]; rw [ite_eq_left (hl ▸ h03)]
      rcases l with ⟨w', c, hc⟩; change w' = w at hl; subst hl
      exact by classical simp only [l₁, l₂, Sigma.mk.inj_iff, heq_eq_eq,
        Subtype.mk.injEq, true_and]
    · have h0_w : (∅ : Finset (Arc lpGapDigraph)) ∈ stCuts lpGapDigraph w.1.1 w.1.2 := by
        rw [mem_stCuts_iff, Finset.coe_empty]
        rcases hw2 with h20 | h21 | h23
        · exact lpGap_isSTCut_empty_of_head_zero_one hne (Or.inl h20)
        · exact lpGap_isSTCut_empty_of_head_zero_one hne (Or.inr h21)
        · rcases hw1 with h10 | h11 | h13
          · exact absurd (Prod.ext h10 h23) (not_or.1 h03).1
          · exact absurd (Prod.ext h11 h23) (not_or.1 h03).2
          · exact absurd (h13.trans h23.symm) hne
      let l₀ : CutNode lpGapDigraph W := ⟨w, ∅, h0_w⟩
      refine sum_odCutNodes_eq_of_one lpGapDigraph W w l₀ rfl yLP fun l hl ↦ ?_
      dsimp only [yLP]; rw [ite_eq_right (hl ▸ h03)]
      rcases l with ⟨w', c, hc⟩; change w' = w at hl; subst hl
      exact by classical simp only [l₀, Sigma.mk.inj_iff, heq_eq_eq,
        Subtype.mk.injEq, true_and, eq_comm]
  have hxLP_obj : csp1Obj (1 : Arc lpGapDigraph → ℝ) xLP = 3 / 2 := by
    rw [csp1Obj_apply]
    have hsum_dec : (∑ r : Arc lpGapDigraph, (1 : Arc lpGapDigraph → ℝ) r * xLP r) = 3 / 2 := by
      simp only [Pi.one_apply, one_mul, xLP]
      rw [← Finset.sum_filter, Finset.filter_univ_mem, Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]; norm_num
    convert hsum_dec
  exact ⟨lpGapDigraph, Q, yLP, xLP, isLoopless_of_decide lpGapDigraph (by decide), by decide,
    hyLP_unit, hxLP_unit, hadjLP, hsumLP, hxLP_obj, hmilp_eq, by linarith⟩

private def diamond3Digraph : Digraph (Fin 3) where
  Adj u v := u.val < v.val

private instance : DecidableRel diamond3Digraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u.val < v.val))

private lemma diamond3_cut02_card_ge_two {S : Finset (Arc diamond3Digraph)}
    (hcut : IsSTCut diamond3Digraph 0 2 (S : Set (Arc diamond3Digraph))) : 2 ≤ S.card := by
  have he02 : ∃ a ∈ ({mkArc diamond3Digraph 0 2} : Finset (Arc diamond3Digraph)), a ∈ S := by
    by_contra hnot; push Not at hnot
    exact hcut (Relation.ReflTransGen.single ⟨(mkArc diamond3Digraph 0 2).2, hnot _ (by simp)⟩)
  have he01_12 : ∃ b ∈ ({mkArc diamond3Digraph 0 1, mkArc diamond3Digraph 1 2} :
      Finset (Arc diamond3Digraph)), b ∈ S := by
    by_contra hnot; push Not at hnot
    exact hcut ((Relation.ReflTransGen.single
        ⟨(mkArc diamond3Digraph 0 1).2, hnot _ (by simp)⟩).trans
      (Relation.ReflTransGen.single ⟨(mkArc diamond3Digraph 1 2).2, hnot _ (by simp)⟩))
  exact two_le_card_of_mem_disjoint (by decide) he02 he01_12

/-- Linear-programming relaxation gap witness for `CSP2`: on the loopless three-vertex diamond
network with budget `K = 1` where every `(0, 2)`-cut has size at least `2`, relaxing `(y, x)` to
`[0, 1]` yields a fractional feasible solution with objective `1 / 2 > 0 = csp2BinaryMaxValue`. -/
theorem csp2_linear_relaxation_nonintegral_witness :
    ∃ (G : Digraph (Fin 3)) (W : Finset (Fin 3 × Fin 3))
      (y : CutNode G W → ℝ) (x : Arc G → ℝ),
      G.IsLoopless ∧
        Optimization.IsUnitIntervalVec y ∧ Optimization.IsUnitIntervalVec x ∧
        (∀ l r, cspAdj l r → y l ≤ x r) ∧
        (∀ w : W, ∑ l ∈ odCutNodes G W w, y l ≤ 1) ∧
        (by classical exact ∑ r : Arc G, x r) ≤ (1 : ℝ) ∧
        csp2Obj 1 y = 1 / 2 ∧ csp2BinaryMaxValue G W 1 1 = 0 ∧
        csp2BinaryMaxValue G W 1 1 < csp2Obj 1 y := by
  let W : Finset (Fin 3 × Fin 3) := {(0, 2)}
  let c₀ : Finset (Arc diamond3Digraph) := by classical exact outArcs diamond3Digraph 0
  have hc₀_cut : c₀ ∈ stCuts diamond3Digraph 0 2 :=
    (mem_stCuts_iff diamond3Digraph 0 2 c₀).2 (outArcs_isSTCut diamond3Digraph (by decide))
  let l₀ : CutNode diamond3Digraph W := ⟨⟨(0, 2), Finset.mem_singleton_self _⟩, c₀, hc₀_cut⟩
  let yLP : CutNode diamond3Digraph W → ℝ := by classical exact fun l ↦ if l = l₀ then 1 / 2 else 0
  let xLP : Arc diamond3Digraph → ℝ := fun r ↦ if r ∈ c₀ then 1 / 2 else 0
  have hyLP_unit : Optimization.IsUnitIntervalVec yLP := fun l ↦ by
    classical dsimp only [yLP]; split_ifs <;> constructor <;> norm_num
  have hxLP_unit : Optimization.IsUnitIntervalVec xLP := fun r ↦ by
    dsimp only [xLP]; split_ifs <;> constructor <;> norm_num
  have hadjLP : ∀ l r, cspAdj l r → yLP l ≤ xLP r := by
    classical
    intro l r hlr; dsimp only [yLP]; split_ifs with hl
    · have hr : r ∈ c₀ := by have hr' := (cspAdj_iff l r).1 hlr; rwa [hl] at hr'
      dsimp only [xLP]; rw [ite_eq_left hr]
    · exact (hxLP_unit r).1
  have hsumLP : ∀ w : W, ∑ l ∈ odCutNodes diamond3Digraph W w, yLP l ≤ 1 := by
    classical
    intro w; have hw : w = l₀.1 := Subtype.ext (Finset.mem_singleton.1 w.2); subst hw
    have hcongr : ∑ l ∈ odCutNodes diamond3Digraph W l₀.1, yLP l =
        ∑ l ∈ odCutNodes diamond3Digraph W l₀.1, (if l₀ = l then (1 / 2 : ℝ) else 0) :=
      Finset.sum_congr rfl fun l _ ↦ if_congr eq_comm rfl rfl
    rw [hcongr, Finset.sum_ite_eq_of_mem (odCutNodes diamond3Digraph W l₀.1) l₀
      (fun _ ↦ (1 / 2 : ℝ)) ((mem_odCutNodes_iff diamond3Digraph W l₀.1 l₀).2 rfl)]; norm_num
  have hc₀_card : c₀.card = 2 := by
    dsimp only [c₀]; rw [card_outArcs_eq_outDegree, Digraph.outDegree_eq_card_filter]; decide
  have hyLP_obj : csp2Obj 1 yLP = 1 / 2 := by
    classical rw [csp2Obj_apply]
    have hcongr : (∑ l : CutNode diamond3Digraph W,
          (1 : CutNode diamond3Digraph W → ℝ) l * yLP l) =
        ∑ l : CutNode diamond3Digraph W, (if l₀ = l then (1 / 2 : ℝ) else 0) :=
      Finset.sum_congr rfl fun l _ ↦ by
        simp only [Pi.one_apply, one_mul, yLP]; exact if_congr eq_comm rfl rfl
    rw [hcongr, Finset.sum_ite_eq_of_mem Finset.univ l₀ (fun _ ↦ (1 / 2 : ℝ)) (Finset.mem_univ l₀)]
  have hbin_max : csp2BinaryMaxValue diamond3Digraph W 1 1 = 0 := by
    classical
    rw [csp2BinaryMaxValue_unit_eq_ncsp2MaxValue diamond3Digraph W (by norm_num)]
    obtain ⟨x1, hx1Opt, hx1Val⟩ := exists_isNCSP2Optimal diamond3Digraph W (K := 1) (by norm_num)
    have hx1Feas := (isNCSP2Feasible_iff diamond3Digraph 1 x1).1 hx1Opt.1
    have hnotcut : ¬ IsSTCut diamond3Digraph 0 2
        (supportArcs diamond3Digraph x1 : Set (Arc diamond3Digraph)) := fun hcut ↦ by
      have hcard : (2 : ℝ) ≤ ((supportArcs diamond3Digraph x1).card : ℝ) := by
        exact_mod_cast diamond3_cut02_card_ge_two hcut
      rw [card_supportArcs_eq_sum diamond3Digraph hx1Feas.1] at hcard; linarith [hx1Feas.2]
    rw [← hx1Val, ncsp2Obj_eq_card_observed diamond3Digraph W hx1Feas.1]
    have hfilt : (W.filter fun w ↦ IsSTCut diamond3Digraph w.1 w.2
        (supportArcs diamond3Digraph x1 : Set (Arc diamond3Digraph))) = ∅ := by
      ext w; simp only [W, Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty,
        iff_false, not_and]; rintro rfl; exact hnotcut
    rw [hfilt]; simp
  exact ⟨diamond3Digraph, W, yLP, xLP, isLoopless_of_decide diamond3Digraph (by decide),
    hyLP_unit, hxLP_unit, hadjLP, hsumLP, sum_ite_mem_le_one diamond3Digraph c₀ hc₀_card,
    hyLP_obj, hbin_max, by linarith⟩

private def twoVertexDigraph : Digraph (Fin 2) where
  Adj u v := u = 0 ∧ v = 1

private instance : DecidableRel twoVertexDigraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u = 0 ∧ v = 1))

private lemma twoVertex_isSTCut_univ :
    IsSTCut twoVertexDigraph 0 1
      ((Finset.univ : Finset (Arc twoVertexDigraph)) : Set (Arc twoVertexDigraph)) := by
  intro h; rcases h.cases_head with h01 | ⟨u, ⟨_, hnot⟩, _⟩
  · exact absurd h01 (by decide)
  · exact hnot (Finset.mem_coe.2 (Finset.mem_univ _))

private lemma supportArcs_one_eq_univ {V : Type*} [Fintype V] (G : Digraph V)
    [DecidableRel G.Adj] : supportArcs G (1 : Arc G → ℝ) = Finset.univ := by
  ext e; simp [mem_supportArcs_iff]

/-- Separation witness between literal and repaired `SCLP2`: on the two-vertex single-arc digraph
`0 → 1` with `W = {(0, 1)}` and budget `K = 1`, repaired `SCLP2`, `NCSP2`, `CSP2` binary, and
`CSP2` MILP all attain maximum coverage `1`, whereas under literal `SCLP2`
(`IsLiteralSCLP2Feasible`) every feasible solution has objective `0`. -/
theorem literalSCLP2_vs_repairedSCLP2_counterexample :
    ∃ (G : Digraph (Fin 2)) (W : Finset (Fin 2 × Fin 2)),
      G.IsLoopless ∧ W = {(0, 1)} ∧
        sclp2MaxValue G W 1 = 1 ∧
        ncsp2MaxValue G W 1 = 1 ∧
        csp2BinaryMaxValue G W 1 1 = 1 ∧
        csp2MILPMaxValue G W 1 1 = 1 ∧
        (∃ x α, IsLiteralSCLP2Feasible G W x α) ∧
        ∀ x α, IsLiteralSCLP2Feasible G W x α → sclp2Obj W α = 0 := by
  let W : Finset (Fin 2 × Fin 2) := {(0, 1)}
  let instDec : Fintype (Arc twoVertexDigraph) := inferInstance
  have hcard_arc : @Fintype.card (Arc twoVertexDigraph) instDec = 1 := by decide
  have hcard_all : ∀ inst : Fintype (Arc twoVertexDigraph),
      @Fintype.card (Arc twoVertexDigraph) inst = 1 := fun inst ↦ by
    rw [@Fintype.card_congr _ _ inst instDec (Equiv.refl _)]; exact hcard_arc
  have hncsp2_eq : ncsp2MaxValue twoVertexDigraph W 1 = 1 := by
    classical
    obtain ⟨x1, hx1Opt, _⟩ := exists_isNCSP2Optimal twoVertexDigraph W (K := 1) (by norm_num)
    have hle1 : ncsp2Obj twoVertexDigraph W x1 ≤ 1 := by
      rw [ncsp2Obj_eq_card_observed twoVertexDigraph W hx1Opt.1.1]
      exact_mod_cast (show (W.filter _).card ≤ W.card from Finset.card_filter_le _ _)
    have hge1 : 1 ≤ ncsp2Obj twoVertexDigraph W x1 := by
      have hle := hx1Opt.2 (1 : Arc twoVertexDigraph → ℝ)
        ((isNCSP2Feasible_iff twoVertexDigraph 1 _).2
          ⟨Optimization.isBinaryVec_one, sum_one_le_of_card_eq_one twoVertexDigraph hcard_all⟩)
      rw [ncsp2Obj_eq_card_observed twoVertexDigraph W Optimization.isBinaryVec_one] at hle
      have hfilt : (W.filter fun w ↦ IsSTCut twoVertexDigraph w.1 w.2
          (supportArcs twoVertexDigraph (1 : Arc twoVertexDigraph → ℝ) :
            Set (Arc twoVertexDigraph))) = W := by
        rw [Finset.filter_eq_self]; intro w hw
        rw [Finset.mem_singleton.1 hw, supportArcs_one_eq_univ]; exact twoVertex_isSTCut_univ
      rw [hfilt] at hle; simpa [W] using hle
    linarith
  have hsclp2_eq : sclp2MaxValue twoVertexDigraph W 1 = 1 := by
    rw [← ncsp2MaxValue_eq_sclp2MaxValue twoVertexDigraph W (by norm_num), hncsp2_eq]
  have hcsp2Bin_eq : csp2BinaryMaxValue twoVertexDigraph W 1 1 = 1 := by
    rw [csp2BinaryMaxValue_unit_eq_ncsp2MaxValue twoVertexDigraph W (by norm_num), hncsp2_eq]
  have hcsp2MILP_eq : csp2MILPMaxValue twoVertexDigraph W 1 1 = 1 := by
    rw [csp2MILPMaxValue_unit_eq_sclp2MaxValue twoVertexDigraph W (by norm_num), hsclp2_eq]
  have hlit_inhab : ∃ x α, IsLiteralSCLP2Feasible twoVertexDigraph W x α := by
    classical
    have hsclp1 : IsSCLP1Feasible twoVertexDigraph W (1 : Arc twoVertexDigraph → ℝ) := by
      rw [isSCLP1Feasible_iff_forall_isSTCut]; refine ⟨Optimization.isBinaryVec_one, fun w hw ↦ ?_⟩
      rw [Finset.mem_singleton.1 hw, supportArcs_one_eq_univ]; exact twoVertex_isSTCut_univ
    rw [isSCLP1Feasible_iff] at hsclp1; refine ⟨1, 0, ?_⟩; rw [isLiteralSCLP2Feasible_iff]
    refine ⟨Optimization.isBinaryVec_one, fun w hw ↦ ?_, hsclp1.2⟩
    split_ifs with hex
    · obtain ⟨P, hP, _⟩ := hex; have h1 := hsclp1.2 w hw P hP; linarith
    · rfl
  exact ⟨twoVertexDigraph, W, isLoopless_of_decide twoVertexDigraph (by decide), rfl,
    hsclp2_eq, hncsp2_eq, hcsp2Bin_eq, hcsp2MILP_eq, hlit_inhab,
    fun x α h ↦ literalSCLP2_obj_eq_zero twoVertexDigraph W h⟩

end Witnesses

end Papers.arxiv_2407_20472
