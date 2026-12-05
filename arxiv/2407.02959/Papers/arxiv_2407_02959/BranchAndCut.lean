module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Álvarez-Miranda, Markus Sinnl,
   Kübra Tanınmış, "Competing for the most profitable tour: The orienteering interdiction game",
   arXiv:2407.02959, https://arxiv.org/abs/2407.02959. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.SpanningTree
public import Papers.arxiv_2407_02959.Model
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Flow

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Branch-and-Cut Inequalities, Exact & Heuristic Separation, and Finite Exactness

This module formalizes Sections 2.2–2.3 of Eduardo Álvarez-Miranda, Markus Sinnl, and Kübra
Tanınmış (`arXiv:2407.02959`), covering the `(Logical)` and `(CC)` cycle-cover valid inequalities
for the follower separation problem `(SEP)`, $O(|E|)$ enumeration for `(Logical)` cuts,
max-flow/min-cut separation of `(SEC.2)` on the support graph and integer exactness of `(SEP)`,
the maximum-weight spanning-tree heuristic for `(CC)` cuts, the B&C subproblem LP relaxation
`BCRelaxFeasible`, lower cutoff pruning, leader-vector invariance of follower cut and solution
pools, and finite exactness of the bilevel branch-and-cut algorithm.

## Main declarations

- **Logical valid inequalities**: `LogicalValid`, `logicalValid_def`, `logicalValid_iff`,
  `logicalValid_tourInd`, `le_two_mul_of_satisfiesSEC1_of_nonneg`,
  `logicalValid_of_satisfiesSEC1_of_isBinaryVec`, `logicalViolations`,
  `logicalViolations_eq_empty_iff`, `card_logicalViolations_le`.
- **Cycle cover inequalities `(CC)`**: `CycleCoverValid`, `cycleCoverValid_def`,
  `cycleCoverValid_iff`, `cycleCoverValid_tourInd_of_feasibleTour`,
  `cycleCoverValid_of_satisfiesSEPBinary`, `not_cycleCoverValid_self`.
- **Flow separation & integer exactness**: `supportGraph`, `supportGraph_adj`,
  `exists_minCut_flow_eq_pairCutCapacity`, `not_satisfiesSEC2_iff_exists_flow_lt`,
  `satisfiesSEPBinary_iff_sec1_sec3_no_sec2_violation`.
- **Spanning-tree `(CC)` heuristic**: `maxWeightSpanningTree`, `isSpanningTree_maxWeight`,
  `sum_le_sum_maxWeightSpanningTree`, `fundamentalCycle`, `mem_fundamentalCycle_edges_self`,
  `fundamentalCycle_edges_subset`, `fundamentalCycle_weight_le_of_mem`, `ccSeparationCheck`,
  `ccSeparationCheck_sound`.
- **B&C relaxations, enhancements & finite exactness**: `BCRelaxFeasible`,
  `oigs_feasible_imp_bcRelaxFeasible`, `lowerCutoff_le_valueFn`, `lowerCutoff_sup'_le_valueFn`,
  `prunedTours_preserve_valueFn_and_violation`, `solutionPool_icut_valid_forall_z`,
  `cutPool_valid_forall_z`, `bcExactness_of_integer_separated`,
  `not_bcRelaxFeasible_of_isOptimalSEP_of_lt`, `bcSeparation_sequence_bounds`.
- **Non-vacuity & sharpness witnesses**: fractional `(SEC)` point cut off by `(Logical)`,
  over-budget cycle cut off by `(CC)`, `fundamentalCycle` detection, B&C lower cutoff, and
  separation exactness on `modelWitnessInst`.

## Source correspondence

Corresponds to Section 2.2 (valid inequalities `(Logical)` and `(CC)`, flow separation for
`(SEC.2)`, $O(|E|)$ enumeration for `(Logical)`, Kruskal spanning-tree heuristic for `(CC)`,
and integer separation exactness) and Section 2.3 (lower cutoff, cut pool, solution pool, and
branch-and-cut exactness) of `IOG.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_02959

/-! ### `(Logical)` valid inequalities and $O(|E|)$ separation -/

section LogicalInequalities

variable {V : Type*}

/-- Logical valid inequality `(Logical)` for `(SEP)`: every non-diagonal edge incident to vertex
`j` satisfies `x e ≤ y j`. -/
def LogicalValid (x : Sym2 V → ℝ) (y : V → ℝ) : Prop :=
  ∀ j : V, ∀ e : Sym2 V, ¬ e.IsDiag → j ∈ e → x e ≤ y j

lemma logicalValid_def (x : Sym2 V → ℝ) (y : V → ℝ) :
    LogicalValid x y = (∀ j : V, ∀ e : Sym2 V, ¬ e.IsDiag → j ∈ e → x e ≤ y j) := rfl

@[simp, grind =]
lemma logicalValid_iff (x : Sym2 V → ℝ) (y : V → ℝ) :
    LogicalValid x y ↔ ∀ j : V, ∀ e : Sym2 V, ¬ e.IsDiag → j ∈ e → x e ≤ y j := Iff.rfl

/-- The edge and vertex indicators of any unoriented simple cycle satisfy `LogicalValid`. -/
theorem logicalValid_tourInd {G : SimpleGraph V} (γ : SimpleGraph.SimpleCycle G) :
    LogicalValid (tourEdgeInd γ) (tourVertInd γ) := by
  intro j e _ hje
  by_cases he : e ∈ γ.edges
  · have hj : j ∈ tourVertSet γ := (mem_tourVertSet_iff γ j).mpr ⟨e, he, hje⟩
    rw [tourEdgeInd_of_mem he, tourVertInd_of_mem hj]
  · rw [tourEdgeInd_of_notMem he]
    exact (isBinaryVec_tourVertInd γ j).nonneg

private lemma crosses_singleton_of_not_isDiag_of_mem {j : V} {e : Sym2 V}
    (he : ¬ e.IsDiag) (hje : j ∈ e) : e.Crosses ({j} : Set V) := by
  induction e using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp he
    rw [Sym2.crosses_mk_iff]
    rcases Sym2.mem_iff.mp hje with rfl | rfl
    · exact Or.inl ⟨rfl, hab.symm⟩
    · exact Or.inr ⟨rfl, hab⟩

/-- For nonnegative `x`, `(SEC.1)` alone only enforces `x e ≤ 2 * y j` on incident edges, which
is why fractional solutions satisfying `(SEC.1)` can still violate `LogicalValid`. -/
theorem le_two_mul_of_satisfiesSEC1_of_nonneg [Fintype V] {x : Sym2 V → ℝ} {y : V → ℝ}
    (hx : ∀ p, 0 ≤ x p) (hsec1 : SatisfiesSEC1 x y) {j : V} {e : Sym2 V}
    (he : ¬ e.IsDiag) (hje : j ∈ e) : x e ≤ 2 * y j := by
  classical
  have hcross : e.Crosses ({j} : Set V) := crosses_singleton_of_not_isDiag_of_mem he hje
  have hsingle :
      x e ≤ ∑ p : Sym2 V, if p.Crosses (({j} : Finset V) : Set V) then x p else 0 := by
    have hle := Finset.single_le_sum
      (f := fun p : Sym2 V ↦ if p.Crosses (({j} : Finset V) : Set V) then x p else 0)
      (fun p _ ↦ by split_ifs <;> [exact hx p; exact le_rfl]) (Finset.mem_univ e)
    simpa [hcross] using hle
  calc
    x e ≤ ∑ p : Sym2 V, if p.Crosses (({j} : Finset V) : Set V) then x p else 0 := hsingle
    _ = TauCeti.pairCutCapacity x {j} := (TauCeti.pairCutCapacity_def x {j}).symm
    _ = 2 * y j := hsec1 j

/-- For binary vectors `(x, y)`, `(SEC.1)` implies `LogicalValid x y`. -/
theorem logicalValid_of_satisfiesSEC1_of_isBinaryVec [Fintype V]
    {x : Sym2 V → ℝ} {y : V → ℝ} (hx : Optimization.IsBinaryVec x)
    (hy : Optimization.IsBinaryVec y) (hsec1 : SatisfiesSEC1 x y) :
    LogicalValid x y := by
  intro j e he hje
  have hle : x e ≤ 2 * y j :=
    le_two_mul_of_satisfiesSEC1_of_nonneg (fun p ↦ (hx p).nonneg) hsec1 he hje
  rcases hy j with hy0 | hy1
  · rw [hy0, mul_zero] at hle
    rwa [hy0]
  · rw [hy1]
    exact (hx e).le_one

/-- Enumerated finite set of violated `(Logical)` node-edge pairs `(j, e)` with `e` non-diagonal,
`j ∈ e`, and `y j < x e`. -/
noncomputable def logicalViolations [Fintype V] (x : Sym2 V → ℝ) (y : V → ℝ) :
    Finset (V × Sym2 V) := by
  classical
  exact (Finset.univ ×ˢ (⊤ : SimpleGraph V).edgeFinset).filter
    fun p ↦ p.1 ∈ p.2 ∧ y p.1 < x p.2

lemma logicalViolations_def [Fintype V] (x : Sym2 V → ℝ) (y : V → ℝ) :
    logicalViolations x y = by
      classical
      exact (Finset.univ ×ˢ (⊤ : SimpleGraph V).edgeFinset).filter
        fun p ↦ p.1 ∈ p.2 ∧ y p.1 < x p.2 := rfl

/-- Membership characterization for `logicalViolations`. -/
@[simp, grind =]
lemma mem_logicalViolations_iff [Fintype V] (x : Sym2 V → ℝ) (y : V → ℝ) (p : V × Sym2 V) :
    p ∈ logicalViolations x y ↔ ¬ p.2.IsDiag ∧ p.1 ∈ p.2 ∧ y p.1 < x p.2 := by
  classical
  rw [logicalViolations_def, Finset.mem_filter, Finset.mem_product]
  simp only [Finset.mem_univ, true_and, SimpleGraph.mem_edgeFinset]
  constructor
  · rintro ⟨hp2, hmem, hlt⟩
    refine ⟨?_, hmem, hlt⟩
    induction e : p.2 using Sym2.ind with
    | _ a b =>
      rw [e] at hp2
      exact Sym2.mk_isDiag_iff.not.mpr hp2
  · rintro ⟨hnd, hmem, hlt⟩
    refine ⟨?_, hmem, hlt⟩
    induction e : p.2 using Sym2.ind with
    | _ a b =>
      rw [e] at hnd
      exact Sym2.mk_isDiag_iff.not.mp hnd

/-- Complete $O(|E|)$ enumeration finds no violations iff `LogicalValid x y` holds. -/
theorem logicalViolations_eq_empty_iff [Fintype V] (x : Sym2 V → ℝ) (y : V → ℝ) :
    logicalViolations x y = ∅ ↔ LogicalValid x y := by
  rw [Finset.eq_empty_iff_forall_notMem, logicalValid_iff]
  constructor
  · intro h j e he hje
    have hnot := h (j, e)
    rw [mem_logicalViolations_iff] at hnot
    exact not_lt.mp fun hlt ↦ hnot ⟨he, hje, hlt⟩
  · intro h ⟨j, e⟩ hmem
    rw [mem_logicalViolations_iff] at hmem
    exact not_le_of_gt hmem.2.2 (h j e hmem.1 hmem.2.1)

/-- At most `2 * |E(K_V)|` node-edge pairs can appear in `logicalViolations x y`, validating the
$O(|E|)$ enumeration complexity. -/
theorem card_logicalViolations_le [Fintype V] [DecidableEq V] (x : Sym2 V → ℝ) (y : V → ℝ) :
    (logicalViolations x y).card ≤ 2 * (⊤ : SimpleGraph V).edgeFinset.card := by
  classical
  let incid : Finset (V × Sym2 V) :=
    (⊤ : SimpleGraph V).edgeFinset.biUnion fun e ↦
      e.toFinset.map ⟨fun j ↦ (j, e), fun j₁ j₂ h ↦ (Prod.ext_iff.mp h).1⟩
  have hsub : logicalViolations x y ⊆ incid := by
    intro ⟨j, e⟩ hmem
    rw [mem_logicalViolations_iff] at hmem
    rw [Finset.mem_biUnion]
    refine ⟨e, ?_, Finset.mem_map.mpr ⟨j, Sym2.mem_toFinset.mpr hmem.2.1, rfl⟩⟩
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]
      exact Sym2.mk_isDiag_iff.not.mp hmem.1
  have hle_incid : incid.card ≤ 2 * (⊤ : SimpleGraph V).edgeFinset.card := by
    calc
      incid.card ≤ ∑ e ∈ (⊤ : SimpleGraph V).edgeFinset,
          (e.toFinset.map ⟨fun j ↦ (j, e), fun j₁ j₂ h ↦ (Prod.ext_iff.mp h).1⟩).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ (⊤ : SimpleGraph V).edgeFinset, 2 := by
        refine Finset.sum_le_sum fun e _ ↦ ?_
        rw [Finset.card_map]
        induction e using Sym2.ind with
        | _ a b =>
          rw [Sym2.toFinset_mk_eq]
          exact Finset.card_le_two
      _ = 2 * (⊤ : SimpleGraph V).edgeFinset.card := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
  exact (Finset.card_le_card hsub).trans hle_incid

end LogicalInequalities

/-! ### `(CC)` cycle cover valid inequalities -/

section CycleCoverInequalities

variable {V : Type*}

/-- Cycle cover valid inequality `(CC)` associated with a simple cycle `τ`:
`∑ e ∈ τ.edges, x e ≤ ∑ j ∈ tourVertSet τ, y j - 1`. -/
def CycleCoverValid (τ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V))
    (x : Sym2 V → ℝ) (y : V → ℝ) : Prop :=
  ∑ e ∈ τ.edges, x e ≤ ∑ j ∈ tourVertSet τ, y j - 1

lemma cycleCoverValid_def (τ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V))
    (x : Sym2 V → ℝ) (y : V → ℝ) :
    CycleCoverValid τ x y = (∑ e ∈ τ.edges, x e ≤ ∑ j ∈ tourVertSet τ, y j - 1) := rfl

@[simp, grind =]
lemma cycleCoverValid_iff (τ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V))
    (x : Sym2 V → ℝ) (y : V → ℝ) :
    CycleCoverValid τ x y ↔ ∑ e ∈ τ.edges, x e ≤ ∑ j ∈ tourVertSet τ, y j - 1 := Iff.rfl

private lemma walk_edges_subset_of_simpleCycle_edges_subset {G : SimpleGraph V}
    {γ τ : SimpleGraph.SimpleCycle G} (hsub : γ.edges ⊆ τ.edges) {a b : V}
    (p : G.Walk a b) (ha : a ∈ tourVertSet γ) (hp : ∀ e ∈ p.edges, e ∈ τ.edges) :
    ∀ e ∈ p.edges, e ∈ γ.edges := by
  classical
  induction p with
  | nil => intro e he; simp at he
  | @cons x y z hadj q ih =>
    have hxy_τ : s(x, y) ∈ τ.edges := hp s(x, y) (List.mem_cons_self ..)
    have hx_τ : x ∈ tourVertSet τ := (mem_tourVertSet_iff τ x).mpr ⟨s(x, y), hxy_τ,
      Sym2.mem_mk_left x y⟩
    have hfilt_sub : γ.edges.filter (fun e ↦ x ∈ e) ⊆ τ.edges.filter (fun e ↦ x ∈ e) := by
      intro e he
      rw [Finset.mem_filter] at he ⊢
      exact ⟨hsub he.1, he.2⟩
    have hcard_γ : (γ.edges.filter (fun e ↦ x ∈ e)).card = 2 :=
      γ.card_edges_incident_of_mem ((mem_tourVertSet_iff γ x).mp ha)
    have hcard_τ : (τ.edges.filter (fun e ↦ x ∈ e)).card = 2 :=
      τ.card_edges_incident_of_mem ((mem_tourVertSet_iff τ x).mp hx_τ)
    have hfilt_eq : γ.edges.filter (fun e ↦ x ∈ e) = τ.edges.filter (fun e ↦ x ∈ e) :=
      Finset.eq_of_subset_of_card_le hfilt_sub (by omega)
    have hxy_γ : s(x, y) ∈ γ.edges := by
      have hm : s(x, y) ∈ τ.edges.filter (fun e ↦ x ∈ e) :=
        Finset.mem_filter.mpr ⟨hxy_τ, Sym2.mem_mk_left x y⟩
      rw [← hfilt_eq, Finset.mem_filter] at hm
      exact hm.1
    have hy : y ∈ tourVertSet γ := (mem_tourVertSet_iff γ y).mpr ⟨s(x, y), hxy_γ,
      Sym2.mem_mk_right x y⟩
    have hq : ∀ e ∈ q.edges, e ∈ γ.edges :=
      ih hy fun e he ↦ hp e (List.mem_cons_of_mem _ he)
    intro e he
    rcases List.mem_cons.mp he with rfl | heq
    · exact hxy_γ
    · exact hq e heq

private lemma simpleCycle_eq_of_edges_subset {G : SimpleGraph V}
    {γ τ : SimpleGraph.SimpleCycle G} (hsub : γ.edges ⊆ τ.edges) : γ = τ := by
  classical
  obtain ⟨v₀, hv₀⟩ := tourVertSet_nonempty γ
  obtain ⟨e₀, he₀, hv₀e⟩ := (mem_tourVertSet_iff γ v₀).mp hv₀
  have hv₀_τ : v₀ ∈ tourVertSet τ := (mem_tourVertSet_iff τ v₀).mpr ⟨e₀, hsub he₀, hv₀e⟩
  obtain ⟨u, c₀, hc₀, hτ⟩ := τ.exists_ofWalk_eq
  obtain ⟨e₁, he₁, hv₀e₁⟩ : ∃ e ∈ c₀.edges, v₀ ∈ e := by
    simpa [← hτ] using (mem_tourVertSet_iff τ v₀).mp hv₀_τ
  have hv₀_supp : v₀ ∈ c₀.support := by
    induction e₁ using Sym2.ind with
    | _ a b =>
      rcases Sym2.mem_iff.mp hv₀e₁ with rfl | rfl
      · exact c₀.fst_mem_support_of_mem_edges he₁
      · exact c₀.snd_mem_support_of_mem_edges he₁
  let c : G.Walk v₀ v₀ := c₀.rotate v₀ hv₀_supp
  have hc : c.IsCycle := hc₀.rotate hv₀_supp
  have hτ_rot : SimpleGraph.SimpleCycle.ofWalk c hc = τ :=
    (SimpleGraph.SimpleCycle.ofWalk_rotate c₀ hc₀ hv₀_supp).trans hτ
  have hc_sub : ∀ e ∈ c.edges, e ∈ τ.edges := fun e he ↦ by
    rwa [← hτ_rot, SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff]
  have hτ_sub_γ : τ.edges ⊆ γ.edges := by
    intro e he
    rw [← hτ_rot, SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff] at he
    exact walk_edges_subset_of_simpleCycle_edges_subset hsub c hv₀ hc_sub e he
  exact SimpleGraph.SimpleCycle.ext (Finset.Subset.antisymm hsub hτ_sub_γ)

/-- Validity of a `(CC)` cycle cover inequality for any tour `τ` visiting `inst.depot` with
distance exceeding `inst.distBudget`, evaluated at any `FeasibleTour γ`. -/
theorem cycleCoverValid_tourInd_of_feasibleTour [Fintype V] {inst : OIGInstance V}
    {τ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)} (hτ_dep : inst.depot ∈ tourVertSet τ)
    (hτ_dist : inst.distBudget < inst.tourDist τ)
    {γ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)} (hγ : inst.FeasibleTour γ) :
    CycleCoverValid τ (tourEdgeInd γ) (tourVertInd γ) := by
  classical
  rw [cycleCoverValid_iff]
  let A : Finset (Sym2 V) := γ.edges ∩ τ.edges
  let W : Finset V := tourVertSet γ ∩ tourVertSet τ
  have hne_cycles : γ ≠ τ := by
    intro heq
    subst heq
    linarith [hγ.2, hτ_dist]
  have hnot_sub : ¬ γ.edges ⊆ τ.edges := fun hsub ↦
    hne_cycles (simpleCycle_eq_of_edges_subset hsub)
  have hA_ssub : A ⊂ γ.edges := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, fun heq ↦ hnot_sub ?_⟩
    rw [← heq]
    exact Finset.inter_subset_right
  let H : SimpleGraph V := SimpleGraph.fromEdgeSet (A : Set (Sym2 V))
  have hdj : Disjoint (A : Set (Sym2 V)) Sym2.diagSet :=
    Set.disjoint_left.mpr fun e he ↦
      γ.not_isDiag_of_mem_edges (Finset.inter_subset_left (Finset.mem_coe.mp he))
  have hA_acyc : H.IsAcyclic := by
    intro u c hc
    let c' : (⊤ : SimpleGraph V).Walk u u := c.mapLe le_top
    let σ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V) :=
      SimpleGraph.SimpleCycle.ofWalk c' (hc.mapLe le_top)
    have hσ_sub_A : σ.edges ⊆ A := by
      intro e he
      rw [SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff] at he
      change e ∈ (c.mapLe le_top).edges at he
      rw [SimpleGraph.Walk.edges_mapLe_eq_edges] at he
      have heH : e ∈ H.edgeSet := c.edges_subset_edgeSet he
      rw [SimpleGraph.edgeSet_fromEdgeSet] at heH
      exact Finset.mem_coe.mp heH.1
    have hσ_eq : σ = γ := simpleCycle_eq_of_edges_subset (hσ_sub_A.trans Finset.inter_subset_left)
    have hγ_sub_A : γ.edges ⊆ A := hσ_eq ▸ hσ_sub_A
    exact hA_ssub.not_subset hγ_sub_A
  have hrank : A.card + Nat.card H.ConnectedComponent = Fintype.card V :=
    SimpleGraph.card_add_card_connectedComponent_fromEdgeSet_fintype hdj hA_acyc
  have hiso : ∀ v ∉ W, ∀ x : V, H.Reachable v x → x = v := by
    intro v hvW x hrx
    obtain ⟨p⟩ := hrx
    cases p with
    | nil => rfl
    | @cons _ w _ hadj _ =>
      have hed : s(v, w) ∈ H.edgeSet := H.mem_edgeSet.mpr hadj
      rw [SimpleGraph.edgeSet_fromEdgeSet] at hed
      have heA : s(v, w) ∈ A := Finset.mem_coe.mp hed.1
      have hvW' : v ∈ W := Finset.mem_inter.mpr
        ⟨(mem_tourVertSet_iff γ v).mpr ⟨s(v, w), (Finset.mem_inter.mp heA).1,
            Sym2.mem_mk_left v w⟩,
          (mem_tourVertSet_iff τ v).mpr ⟨s(v, w), (Finset.mem_inter.mp heA).2,
            Sym2.mem_mk_left v w⟩⟩
      exact (hvW hvW').elim
  have hdepW : inst.depot ∈ W := Finset.mem_inter.mpr ⟨hγ.1, hτ_dep⟩
  let Scomp : Finset H.ConnectedComponent :=
    insert (H.connectedComponentMk inst.depot)
      ((Finset.univ \ W).image H.connectedComponentMk)
  have hdep_notMem : H.connectedComponentMk inst.depot ∉
      (Finset.univ \ W).image H.connectedComponentMk := by
    rw [Finset.mem_image]
    rintro ⟨v, hv, heq⟩
    have hvW : v ∉ W := (Finset.mem_sdiff.mp hv).2
    have hreach : H.Reachable v inst.depot := SimpleGraph.ConnectedComponent.eq.mp heq
    exact hvW ((hiso v hvW inst.depot hreach) ▸ hdepW)
  have hinj : Set.InjOn H.connectedComponentMk ((Finset.univ \ W : Finset V) : Set V) := by
    intro u hu v hv heq
    have huW : u ∉ W := (Finset.mem_sdiff.mp (Finset.mem_coe.mp hu)).2
    have hreach : H.Reachable u v := SimpleGraph.ConnectedComponent.eq.mp heq
    exact (hiso u huW v hreach).symm
  have hScomp_card : Scomp.card = (Finset.univ \ W).card + 1 := by
    rw [Finset.card_insert_of_notMem hdep_notMem, Finset.card_image_of_injOn hinj]
  have hcomp_ge : (Finset.univ \ W).card + 1 ≤ Nat.card H.ConnectedComponent := by
    rw [← hScomp_card, ← Set.ncard_coe_finset Scomp, ← Set.ncard_univ H.ConnectedComponent]
    exact Set.ncard_le_ncard (Set.subset_univ _)
  have hsdiff_card : (Finset.univ \ W).card = Fintype.card V - W.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  have hW_le : W.card ≤ Fintype.card V := Finset.card_le_univ W
  have hA_nat : A.card + 1 ≤ W.card := by omega
  have hA_real : (A.card : ℝ) ≤ (W.card : ℝ) - 1 := by
    have h1 : (A.card : ℝ) + 1 ≤ (W.card : ℝ) := by exact_mod_cast hA_nat
    linarith
  have hlhs : ∑ e ∈ τ.edges, tourEdgeInd γ e = (A.card : ℝ) := by
    simp_rw [tourEdgeInd_apply]
    rw [Finset.sum_boole]
    have hfilt : τ.edges.filter (· ∈ γ.edges) = A := by
      ext e
      simp only [A, Finset.mem_filter, Finset.mem_inter]
      exact and_comm
    rw [hfilt]
  have hrhs : ∑ j ∈ tourVertSet τ, tourVertInd γ j = (W.card : ℝ) := by
    simp_rw [tourVertInd_apply]
    rw [Finset.sum_boole]
    have hfilt : (tourVertSet τ).filter (· ∈ tourVertSet γ) = W := by
      ext j
      simp only [W, Finset.mem_filter, Finset.mem_inter]
      exact and_comm
    rw [hfilt]
  rw [hlhs, hrhs]
  exact hA_real

/-- Any binary solution `(x, y)` of `(SEP)` satisfies every valid `(CC)` inequality. -/
theorem cycleCoverValid_of_satisfiesSEPBinary [Fintype V] {inst : OIGInstance V}
    {τ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)} (hτ_dep : inst.depot ∈ tourVertSet τ)
    (hτ_dist : inst.distBudget < inst.tourDist τ) {x : Sym2 V → ℝ} {y : V → ℝ}
    (hsep : inst.SatisfiesSEPBinary x y) : CycleCoverValid τ x y := by
  obtain ⟨γ, ⟨hγ, hγx, hγy⟩, -⟩ := inst.existsUnique_feasibleTour_of_satisfiesSEPBinary hsep
  rw [← hγx, ← hγy]
  exact cycleCoverValid_tourInd_of_feasibleTour hτ_dep hτ_dist hγ

/-- Every unoriented simple cycle `τ` violates its own `(CC)` inequality at
`(tourEdgeInd τ, tourVertInd τ)`. -/
theorem not_cycleCoverValid_self (τ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)) :
    ¬ CycleCoverValid τ (tourEdgeInd τ) (tourVertInd τ) := by
  classical
  rw [cycleCoverValid_iff]
  have hlhs : ∑ e ∈ τ.edges, tourEdgeInd τ e = (τ.length : ℝ) := by
    have hcongr : ∑ e ∈ τ.edges, tourEdgeInd τ e = ∑ _ ∈ τ.edges, (1 : ℝ) :=
      Finset.sum_congr rfl fun e he ↦ tourEdgeInd_of_mem he
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one, SimpleGraph.SimpleCycle.length_def]
  have hrhs : ∑ j ∈ tourVertSet τ, tourVertInd τ j = (τ.length : ℝ) := by
    have hcongr : ∑ j ∈ tourVertSet τ, tourVertInd τ j = ∑ _ ∈ tourVertSet τ, (1 : ℝ) :=
      Finset.sum_congr rfl fun j hj ↦ tourVertInd_of_mem hj
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one, card_tourVertSet_eq_length]
  rw [hlhs, hrhs]
  linarith

end CycleCoverInequalities

/-! ### Support graph, max-flow / min-cut `(SEC.2)` separation, and integer exactness -/

section FlowSeparation

variable {V : Type*}

/-- Support simple graph of an edge-weight vector `x`, retaining non-diagonal pairs with `0 < x e`.
-/
def supportGraph (x : Sym2 V → ℝ) : SimpleGraph V :=
  TauCeti.capacitySupport x

lemma supportGraph_def (x : Sym2 V → ℝ) : supportGraph x = TauCeti.capacitySupport x := rfl

@[simp, grind =]
lemma supportGraph_adj (x : Sym2 V → ℝ) (u v : V) :
    (supportGraph x).Adj u v ↔ u ≠ v ∧ 0 < x s(u, v) :=
  TauCeti.capacitySupport_adj x u v

/-- Under `LogicalValid x y`, any edge in `supportGraph x` forces both endpoints to have strictly
positive `y` value. -/
theorem pos_of_supportGraph_adj_of_logicalValid {x : Sym2 V → ℝ} {y : V → ℝ}
    (hlog : LogicalValid x y) {u v : V} (hadj : (supportGraph x).Adj u v) :
    0 < y u ∧ 0 < y v := by
  rw [supportGraph_adj] at hadj
  have hnd : ¬ s(u, v).IsDiag := Sym2.mk_isDiag_iff.not.mpr hadj.1
  exact ⟨lt_of_lt_of_le hadj.2 (hlog u s(u, v) hnd (Sym2.mem_mk_left u v)),
    lt_of_lt_of_le hadj.2 (hlog v s(u, v) hnd (Sym2.mem_mk_right u v))⟩

/-- Under `LogicalValid x y`, every non-isolated vertex `v` of `supportGraph x` satisfies `0 < y v`.
-/
theorem not_isIsolated_supportGraph_imp_pos_of_logicalValid {x : Sym2 V → ℝ} {y : V → ℝ}
    (hlog : LogicalValid x y) {v : V} (hv : ¬ (supportGraph x).IsIsolated v) : 0 < y v := by
  obtain ⟨w, hadj⟩ := (supportGraph x).exists_adj_iff_not_isIsolated.mpr hv
  exact (pos_of_supportGraph_adj_of_logicalValid hlog hadj).1

private lemma supportGraph_edge_nonneg {x : Sym2 V → ℝ} :
    ∀ p ∈ (supportGraph x).edgeSet, 0 ≤ x p := by
  intro p hp
  induction p using Sym2.ind with
  | _ a b =>
    rw [SimpleGraph.mem_edgeSet, supportGraph_adj] at hp
    exact hp.2.le

private lemma supportGraph_offDiag_eq_zero {x : Sym2 V → ℝ} (hx : ∀ p, 0 ≤ x p) :
    ∀ p, ¬ p.IsDiag → p ∉ (supportGraph x).edgeSet → x p = 0 := by
  intro p hnd hp
  induction p using Sym2.ind with
  | _ a b =>
    rw [SimpleGraph.mem_edgeSet, supportGraph_adj] at hp
    have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp hnd
    have hle : x s(a, b) ≤ 0 := not_lt.mp fun hlt ↦ hp ⟨hab, hlt⟩
    exact le_antisymm hle (hx s(a, b))

/-- Max-flow / min-cut theorem on `supportGraph x`: for nonnegative `x` and `depot ≠ j`, there
exists an acyclic `depot`-to-`j` flow `f` in the bidirected support network whose value equals the
minimum `(depot, j)`-cut capacity `TauCeti.pairCutCapacity x S`. -/
theorem exists_minCut_flow_eq_pairCutCapacity [Fintype V] {depot j : V} (hne : depot ≠ j)
    {x : Sym2 V → ℝ} (hx : ∀ p, 0 ≤ x p) :
    ∃ f : TauCeti.Flow
        ((Graph.ofSimpleGraph (supportGraph x)).bidirectedCapacity
          ((supportGraph x).ofSimpleGraphCapacity x))
        ((supportGraph x).toOfSimpleGraphVertex depot)
        ((supportGraph x).toOfSimpleGraphVertex j),
      f.toFun.IsAcyclic ∧
      ∃ S : Finset V, depot ∈ S ∧ j ∉ S ∧
        f.val = TauCeti.pairCutCapacity x S ∧
        ∀ S' : Finset V, depot ∈ S' → j ∉ S' →
          TauCeti.pairCutCapacity x S ≤ TauCeti.pairCutCapacity x S' := by
  have hsupp := supportGraph_offDiag_eq_zero hx
  obtain ⟨f, hfacyc, S, hdep, hj, hval⟩ :=
    (supportGraph x).exists_flow_val_eq_pairCutCapacity x hne supportGraph_edge_nonneg hsupp
  refine ⟨f, hfacyc, S, hdep, hj, hval, fun S' hdep' hj' ↦ ?_⟩
  rw [← hval]
  exact TauCeti.Flow.val_le_pairCutCapacity f hsupp hdep' hj'

private lemma pairCutCapacity_nonneg_of_nonneg [Fintype V] {x : Sym2 V → ℝ}
    (hx : ∀ p, 0 ≤ x p) (S : Finset V) : 0 ≤ TauCeti.pairCutCapacity x S := by
  classical
  rw [TauCeti.pairCutCapacity_def]
  exact Finset.sum_nonneg fun p _ ↦ by split_ifs <;> [exact hx p; exact le_rfl]

/-- For nonnegative `x`, any vertex `j` with `y j ≤ 0` automatically satisfies the `(SEC.2)` cut
bound across every cut. -/
theorem two_mul_le_pairCutCapacity_of_nonpos [Fintype V] {x : Sym2 V → ℝ}
    (hx : ∀ p, 0 ≤ x p) {y : V → ℝ} {j : V} (hj : y j ≤ 0) (S : Finset V) :
    2 * y j ≤ TauCeti.pairCutCapacity x S :=
  le_trans (by linarith) (pairCutCapacity_nonneg_of_nonneg hx S)

/-- Exact max-flow / min-cut separation equivalence for `(SEC.2)`: for nonnegative `x`,
`¬ SatisfiesSEC2 depot x y` holds iff some non-depot node `j` with `0 < y j` has minimum
`(depot, j)`-flow / cut capacity strictly below `2 * y j`. -/
theorem not_satisfiesSEC2_iff_exists_flow_lt [Fintype V] (depot : V) {x : Sym2 V → ℝ}
    (hx : ∀ p, 0 ≤ x p) (y : V → ℝ) :
    ¬ SatisfiesSEC2 depot x y ↔
      ∃ j : V, depot ≠ j ∧ 0 < y j ∧
        ∃ f : TauCeti.Flow
            ((Graph.ofSimpleGraph (supportGraph x)).bidirectedCapacity
              ((supportGraph x).ofSimpleGraphCapacity x))
            ((supportGraph x).toOfSimpleGraphVertex depot)
            ((supportGraph x).toOfSimpleGraphVertex j),
          f.toFun.IsAcyclic ∧
          ∃ S : Finset V, depot ∈ S ∧ j ∉ S ∧
            f.val = TauCeti.pairCutCapacity x S ∧
            (∀ S' : Finset V, depot ∈ S' → j ∉ S' →
              TauCeti.pairCutCapacity x S ≤ TauCeti.pairCutCapacity x S') ∧
            f.val < 2 * y j := by
  constructor
  · intro hnot
    rw [satisfiesSEC2_iff] at hnot
    push Not at hnot
    obtain ⟨S', hdep', j, hj', hlt'⟩ := hnot
    have hne : depot ≠ j := fun heq ↦ hj' (heq ▸ hdep')
    obtain ⟨f, hfacyc, S, hdep, hj, hval, hmin⟩ :=
      exists_minCut_flow_eq_pairCutCapacity hne hx
    have hf_lt : f.val < 2 * y j := by
      rw [hval]
      exact (hmin S' hdep' hj').trans_lt hlt'
    have hcap_nn : 0 ≤ TauCeti.pairCutCapacity x S := pairCutCapacity_nonneg_of_nonneg hx S
    have hyj_pos : 0 < y j := by linarith
    exact ⟨j, hne, hyj_pos, f, hfacyc, S, hdep, hj, hval, hmin, hf_lt⟩
  · rintro ⟨j, _, _, f, _, S, hdep, hj, hval, _, hflt⟩ hsec2
    have hle := hsec2 S hdep j hj
    linarith

/-- Integer `(SEP)` separation exactness: for any binary pair `(x, y)` with `x s(v, v) = 0`,
`SatisfiesDBudget x`, `SatisfiesSEC1 x y`, and `SatisfiesSEC3 inst.depot y`, `LogicalValid x y`
holds automatically and `SatisfiesSEPBinary` holds iff `SatisfiesSEC2` holds (equivalently, no
`(depot, j)` max-flow cut is strictly below `2 * y j`), which characterizes a unique feasible
follower tour `γ`. -/
theorem satisfiesSEPBinary_iff_sec1_sec3_no_sec2_violation [Fintype V] (inst : OIGInstance V)
    {x : Sym2 V → ℝ} {y : V → ℝ} (hx : Optimization.IsBinaryVec x)
    (hy : Optimization.IsBinaryVec y) (hdiag : ∀ v : V, x s(v, v) = 0)
    (hbud : inst.SatisfiesDBudget x) (hsec1 : SatisfiesSEC1 x y)
    (hsec3 : SatisfiesSEC3 inst.depot y) :
    LogicalValid x y ∧
      (inst.SatisfiesSEPBinary x y ↔ SatisfiesSEC2 inst.depot x y) ∧
      (inst.SatisfiesSEPBinary x y ↔
        ¬ ∃ j : V, inst.depot ≠ j ∧ 0 < y j ∧
          ∃ f : TauCeti.Flow
              ((Graph.ofSimpleGraph (supportGraph x)).bidirectedCapacity
                ((supportGraph x).ofSimpleGraphCapacity x))
              ((supportGraph x).toOfSimpleGraphVertex inst.depot)
              ((supportGraph x).toOfSimpleGraphVertex j),
            f.toFun.IsAcyclic ∧
            ∃ S : Finset V, inst.depot ∈ S ∧ j ∉ S ∧
              f.val = TauCeti.pairCutCapacity x S ∧
              (∀ S' : Finset V, inst.depot ∈ S' → j ∉ S' →
                TauCeti.pairCutCapacity x S ≤ TauCeti.pairCutCapacity x S') ∧
              f.val < 2 * y j) ∧
      (inst.SatisfiesSEPBinary x y ↔
        ∃! γ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V),
          inst.FeasibleTour γ ∧ tourEdgeInd γ = x ∧ tourVertInd γ = y) := by
  have hlog : LogicalValid x y := logicalValid_of_satisfiesSEC1_of_isBinaryVec hx hy hsec1
  have hsep_sec2 : inst.SatisfiesSEPBinary x y ↔ SatisfiesSEC2 inst.depot x y := by
    rw [inst.satisfiesSEPBinary_iff, satisfiesSEC_iff]
    exact ⟨fun h ↦ h.2.2.2.2.2.1, fun h2 ↦ ⟨hx, hy, hdiag, hbud, hsec1, h2, hsec3⟩⟩
  have hsec2_flow :
      SatisfiesSEC2 inst.depot x y ↔
        ¬ ∃ j : V, inst.depot ≠ j ∧ 0 < y j ∧
          ∃ f : TauCeti.Flow
              ((Graph.ofSimpleGraph (supportGraph x)).bidirectedCapacity
                ((supportGraph x).ofSimpleGraphCapacity x))
              ((supportGraph x).toOfSimpleGraphVertex inst.depot)
              ((supportGraph x).toOfSimpleGraphVertex j),
            f.toFun.IsAcyclic ∧
            ∃ S : Finset V, inst.depot ∈ S ∧ j ∉ S ∧
              f.val = TauCeti.pairCutCapacity x S ∧
              (∀ S' : Finset V, inst.depot ∈ S' → j ∉ S' →
                TauCeti.pairCutCapacity x S ≤ TauCeti.pairCutCapacity x S') ∧
              f.val < 2 * y j := by
    rw [← not_iff_not, not_not]
    exact not_satisfiesSEC2_iff_exists_flow_lt inst.depot (fun p ↦ (hx p).nonneg) y
  have hsep_tour :
      inst.SatisfiesSEPBinary x y ↔
        ∃! γ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V),
          inst.FeasibleTour γ ∧ tourEdgeInd γ = x ∧ tourVertInd γ = y :=
    ⟨inst.existsUnique_feasibleTour_of_satisfiesSEPBinary,
      fun ⟨γ, ⟨hγ, hγx, hγy⟩, _⟩ ↦ hγx ▸ hγy ▸ inst.satisfiesSEPBinary_tourInd hγ⟩
  exact ⟨hlog, hsep_sec2, hsep_sec2.trans hsec2_flow, hsep_tour⟩

end FlowSeparation

/-! ### Maximum-weight spanning-tree heuristic for `(CC)` separation -/

section SpanningTreeHeuristic

variable {V : Type*}

/-- Canonical maximum-weight spanning tree `T` of the complete graph `⊤` on a nonempty finite
vertex type `V` with respect to edge weights `xBar`, constructed via Kruskal's greedy algorithm
along an `xBar`-nonincreasing edge ordering. -/
noncomputable def maxWeightSpanningTree [Fintype V] [DecidableEq V]
    (xBar : Sym2 V → ℝ) : Finset (Sym2 V) :=
  (⊤ : SimpleGraph V).kruskalFinset
    (Classical.choose
      (exists_equiv_antitone (fun e : ↥(⊤ : SimpleGraph V).edgeFinset ↦ xBar e.1)))

/-- `maxWeightSpanningTree xBar` is a spanning tree of `⊤ : SimpleGraph V`. -/
theorem isSpanningTree_maxWeight [Fintype V] [Nonempty V] [DecidableEq V]
    (xBar : Sym2 V → ℝ) :
    (⊤ : SimpleGraph V).IsSpanningTree (maxWeightSpanningTree xBar) :=
  SimpleGraph.connected_top.isSpanningTree_kruskalFinset _

/-- `maxWeightSpanningTree xBar` maximizes total edge weight `∑ e ∈ T', xBar e` over all spanning
trees `T'` of `⊤ : SimpleGraph V`. -/
theorem sum_le_sum_maxWeightSpanningTree [Fintype V] [DecidableEq V] (xBar : Sym2 V → ℝ)
    {T' : Finset (Sym2 V)} (hT' : (⊤ : SimpleGraph V).IsSpanningTree T') :
    ∑ e ∈ T', xBar e ≤ ∑ e ∈ maxWeightSpanningTree xBar, xBar e :=
  (⊤ : SimpleGraph V).sum_le_sum_kruskalFinset_of_isSpanningForest
    (Classical.choose_spec
      (exists_equiv_antitone (fun e : ↥(⊤ : SimpleGraph V).edgeFinset ↦ xBar e.1)))
    hT'.isSpanningForest

/-- General Kruskal maximum-weight spanning tree optimality for any `xBar`-nonincreasing ordering
`σ`. -/
theorem sum_le_sum_kruskal_of_antitone [Fintype V] [DecidableEq V] {xBar : Sym2 V → ℝ} {m : ℕ}
    {σ : Fin m ≃ ↥(⊤ : SimpleGraph V).edgeFinset}
    (hσ : Antitone (fun i ↦ xBar (σ i).1)) {T' : Finset (Sym2 V)}
    (hT' : (⊤ : SimpleGraph V).IsSpanningTree T') :
    ∑ e ∈ T', xBar e ≤ ∑ e ∈ (⊤ : SimpleGraph V).kruskalFinset σ, xBar e :=
  (⊤ : SimpleGraph V).sum_le_sum_kruskalFinset_of_isSpanningForest hσ hT'.isSpanningForest

/-- Fundamental cycle `fundamentalCycle T hT huv heT` formed by adding a non-tree chord `s(u, v)`
to the unique `u`–`v` path in the spanning tree `T`. -/
noncomputable def fundamentalCycle (T : Finset (Sym2 V))
    (hT : (⊤ : SimpleGraph V).IsSpanningTree T) {u v : V} (huv : u ≠ v)
    (heT : s(u, v) ∉ T) : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V) :=
  let H : SimpleGraph V := SimpleGraph.fromEdgeSet (T : Set (Sym2 V))
  let p : H.Walk u v := Classical.choose (hT.2.existsUnique_path u v)
  let q : (⊤ : SimpleGraph V).Walk v u := p.reverse.mapLe le_top
  SimpleGraph.SimpleCycle.ofWalk
    (SimpleGraph.Walk.cons (show (⊤ : SimpleGraph V).Adj u v from huv) q)
    (by
      have hp : p.IsPath := (Classical.choose_spec (hT.2.existsUnique_path u v)).1
      have hq : q.IsPath := hp.reverse.mapLe le_top
      refine (SimpleGraph.Walk.cons_isCycle_iff q
        (show (⊤ : SimpleGraph V).Adj u v from huv)).mpr ⟨hq, fun hmem ↦ ?_⟩
      change s(u, v) ∈ (p.reverse.mapLe le_top).edges at hmem
      rw [SimpleGraph.Walk.edges_mapLe_eq_edges, SimpleGraph.Walk.edges_reverse,
        List.mem_reverse] at hmem
      have heH : s(u, v) ∈ H.edgeSet := p.edges_subset_edgeSet hmem
      rw [SimpleGraph.edgeSet_fromEdgeSet] at heH
      exact heT heH.1)

/-- The non-tree chord `s(u, v)` always belongs to `fundamentalCycle T hT huv heT`. -/
theorem mem_fundamentalCycle_edges_self (T : Finset (Sym2 V))
    (hT : (⊤ : SimpleGraph V).IsSpanningTree T) {u v : V} (huv : u ≠ v)
    (heT : s(u, v) ∉ T) :
    s(u, v) ∈ (fundamentalCycle T hT huv heT).edges := by
  change s(u, v) ∈ (SimpleGraph.Walk.cons _ _).edges
  simp

/-- Every edge of `fundamentalCycle T hT huv heT` is either the chord `s(u, v)` or a tree edge in
`T`. -/
theorem mem_fundamentalCycle_edges_imp (T : Finset (Sym2 V))
    (hT : (⊤ : SimpleGraph V).IsSpanningTree T) {u v : V} (huv : u ≠ v)
    (heT : s(u, v) ∉ T) {e : Sym2 V}
    (he : e ∈ (fundamentalCycle T hT huv heT).edges) :
    e = s(u, v) ∨ e ∈ T := by
  change e ∈ (SimpleGraph.Walk.cons _ _).edges at he
  simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
  rcases he with rfl | heq
  · exact Or.inl rfl
  · rw [SimpleGraph.Walk.edges_mapLe_eq_edges, SimpleGraph.Walk.edges_reverse,
      List.mem_reverse] at heq
    have heH := (Classical.choose (hT.2.existsUnique_path u v)).edges_subset_edgeSet heq
    rw [SimpleGraph.edgeSet_fromEdgeSet] at heH
    exact Or.inr heH.1

/-- Finset-inclusion form of `mem_fundamentalCycle_edges_imp`. -/
theorem fundamentalCycle_edges_subset [DecidableEq V] (T : Finset (Sym2 V))
    (hT : (⊤ : SimpleGraph V).IsSpanningTree T) {u v : V} (huv : u ≠ v)
    (heT : s(u, v) ∉ T) :
    (fundamentalCycle T hT huv heT).edges ⊆ insert s(u, v) T := by
  intro e he
  rw [Finset.mem_insert]
  exact mem_fundamentalCycle_edges_imp T hT huv heT he

/-- Cycle-weight dominance along fundamental paths for any Kruskal maximum-weight spanning tree
`T = (⊤ : SimpleGraph V).kruskalFinset σ` ordered nonincreasingly by `xBar`. -/
theorem fundamentalCycle_weight_le_of_antitone [Fintype V] [Nonempty V] [DecidableEq V]
    {xBar : Sym2 V → ℝ} {m : ℕ} {σ : Fin m ≃ ↥(⊤ : SimpleGraph V).edgeFinset}
    (hσ : Antitone (fun i ↦ xBar (σ i).1)) {u v : V} (huv : u ≠ v)
    (heT : s(u, v) ∉ (⊤ : SimpleGraph V).kruskalFinset σ) {e : Sym2 V}
    (he : e ∈ (fundamentalCycle ((⊤ : SimpleGraph V).kruskalFinset σ)
      (SimpleGraph.connected_top.isSpanningTree_kruskalFinset σ) huv heT).edges) :
    xBar s(u, v) ≤ xBar e := by
  let T := (⊤ : SimpleGraph V).kruskalFinset σ
  have hT := SimpleGraph.connected_top.isSpanningTree_kruskalFinset σ
  let p := Classical.choose (hT.2.existsUnique_path u v)
  have hp : p.IsPath := (Classical.choose_spec (hT.2.existsUnique_path u v)).1
  change e ∈ (SimpleGraph.Walk.cons _ _).edges at he
  simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
  rcases he with rfl | heq
  · exact le_rfl
  · rw [SimpleGraph.Walk.edges_mapLe_eq_edges, SimpleGraph.Walk.edges_reverse,
      List.mem_reverse] at heq
    have hmin : ∀ T' : Finset (Sym2 V), (⊤ : SimpleGraph V).IsSpanningTree T' →
        ∑ f ∈ T, -xBar f ≤ ∑ f ∈ T', -xBar f := fun T' hT' ↦ by
      simp only [Finset.sum_neg_distrib, neg_le_neg_iff]
      exact sum_le_sum_kruskal_of_antitone hσ hT'
    have hcyc := (SimpleGraph.spanning_tree_min_cost_iff_cycle_optimality
      (G := (⊤ : SimpleGraph V)) (fun f ↦ -xBar f) hT.1 hT.2).mp hmin
    have huv_mem : s(u, v) ∈ (⊤ : SimpleGraph V).edgeSet \ (T : Set (Sym2 V)) :=
      ⟨(⊤ : SimpleGraph V).mem_edgeSet.mpr huv, heT⟩
    have hle := hcyc huv_mem p hp e heq
    linarith

/-- Cycle-weight dominance along fundamental paths of `maxWeightSpanningTree xBar`: every edge
on the fundamental cycle of a chord `s(u, v) ∉ T` has weight at least `xBar s(u, v)`. -/
theorem fundamentalCycle_weight_le_of_mem [Fintype V] [Nonempty V] [DecidableEq V]
    (xBar : Sym2 V → ℝ) {u v : V} (huv : u ≠ v)
    (heT : s(u, v) ∉ maxWeightSpanningTree xBar) {e : Sym2 V}
    (he : e ∈ (fundamentalCycle (maxWeightSpanningTree xBar)
      (isSpanningTree_maxWeight xBar) huv heT).edges) :
    xBar s(u, v) ≤ xBar e :=
  fundamentalCycle_weight_le_of_antitone
    (Classical.choose_spec
      (exists_equiv_antitone (fun e : ↥(⊤ : SimpleGraph V).edgeFinset ↦ xBar e.1)))
    huv heT he

/-- Heuristic `(CC)` separation check for a candidate cycle `γ` at fractional point
`(xBar, yBar)`: verifies depot membership, distance-budget violation, and `(CC)` cut violation.
-/
def ccSeparationCheck [Fintype V] (inst : OIGInstance V) (xBar : Sym2 V → ℝ)
    (yBar : V → ℝ) (γ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)) : Prop :=
  inst.depot ∈ tourVertSet γ ∧ inst.distBudget < inst.tourDist γ ∧
    ∑ j ∈ tourVertSet γ, yBar j - 1 < ∑ e ∈ γ.edges, xBar e

lemma ccSeparationCheck_def [Fintype V] (inst : OIGInstance V) (xBar : Sym2 V → ℝ)
    (yBar : V → ℝ) (γ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)) :
    ccSeparationCheck inst xBar yBar γ =
      (inst.depot ∈ tourVertSet γ ∧ inst.distBudget < inst.tourDist γ ∧
        ∑ j ∈ tourVertSet γ, yBar j - 1 < ∑ e ∈ γ.edges, xBar e) := rfl

@[simp, grind =]
lemma ccSeparationCheck_iff [Fintype V] (inst : OIGInstance V) (xBar : Sym2 V → ℝ)
    (yBar : V → ℝ) (γ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)) :
    ccSeparationCheck inst xBar yBar γ ↔
      inst.depot ∈ tourVertSet γ ∧ inst.distBudget < inst.tourDist γ ∧
        ∑ j ∈ tourVertSet γ, yBar j - 1 < ∑ e ∈ γ.edges, xBar e := Iff.rfl

/-- Soundness of `ccSeparationCheck`: any cycle `γ` passing the check is violated at
`(xBar, yBar)` and yields a valid `(CC)` inequality for every `FeasibleTour` and every
`SatisfiesSEPBinary` solution. -/
theorem ccSeparationCheck_sound [Fintype V] {inst : OIGInstance V} {xBar : Sym2 V → ℝ}
    {yBar : V → ℝ} {γ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)}
    (hchk : ccSeparationCheck inst xBar yBar γ) :
    ¬ CycleCoverValid γ xBar yBar ∧
      (∀ τ, inst.FeasibleTour τ → CycleCoverValid γ (tourEdgeInd τ) (tourVertInd τ)) ∧
      (∀ x y, inst.SatisfiesSEPBinary x y → CycleCoverValid γ x y) :=
  ⟨not_le_of_gt hchk.2.2,
    fun _ hτ ↦ cycleCoverValid_tourInd_of_feasibleTour hchk.1 hchk.2.1 hτ,
    fun _ _ hsep ↦ cycleCoverValid_of_satisfiesSEPBinary hchk.1 hchk.2.1 hsep⟩

end SpanningTreeHeuristic

/-! ### B&C subproblems, lower cutoff, pools, and finite exactness -/

section BranchAndCutExactness

variable {V : Type*} [Fintype V]

/-- LP relaxation feasibility of a B&C node subproblem $\overline{\mathrm{OIGS}}$ with active
interdiction-cut tour subset `cutTours` and variable-branching fixings `fixedZero`/`fixedOne`. -/
def BCRelaxFeasible (inst : OIGInstance V)
    (cutTours : Finset (SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)))
    (fixedZero fixedOne : Finset V) (t : ℝ) (z : V → ℝ) : Prop :=
  Optimization.IsUnitIntervalVec z ∧
    ∑ v : V, z v ≤ inst.leaderBudget ∧
    (∀ v ∈ fixedZero, z v = 0) ∧
    (∀ v ∈ fixedOne, z v = 1) ∧
    ∀ γ ∈ cutTours, ∑ v : V, inst.prize v * (1 - z v) * tourVertInd γ v ≤ t

lemma bcRelaxFeasible_def (inst : OIGInstance V)
    (cutTours : Finset (SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)))
    (fixedZero fixedOne : Finset V) (t : ℝ) (z : V → ℝ) :
    BCRelaxFeasible inst cutTours fixedZero fixedOne t z =
      (Optimization.IsUnitIntervalVec z ∧
        ∑ v : V, z v ≤ inst.leaderBudget ∧
        (∀ v ∈ fixedZero, z v = 0) ∧
        (∀ v ∈ fixedOne, z v = 1) ∧
        ∀ γ ∈ cutTours, ∑ v : V, inst.prize v * (1 - z v) * tourVertInd γ v ≤ t) := rfl

@[simp, grind =]
lemma bcRelaxFeasible_iff (inst : OIGInstance V)
    (cutTours : Finset (SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)))
    (fixedZero fixedOne : Finset V) (t : ℝ) (z : V → ℝ) :
    BCRelaxFeasible inst cutTours fixedZero fixedOne t z ↔
      Optimization.IsUnitIntervalVec z ∧
        ∑ v : V, z v ≤ inst.leaderBudget ∧
        (∀ v ∈ fixedZero, z v = 0) ∧
        (∀ v ∈ fixedOne, z v = 1) ∧
        ∀ γ ∈ cutTours, ∑ v : V, inst.prize v * (1 - z v) * tourVertInd γ v ≤ t := Iff.rfl

/-- Characterization of `BCRelaxFeasible` expressing the interdiction cuts via `inst.tourProfit`.
-/
theorem bcRelaxFeasible_iff_tourProfit (inst : OIGInstance V)
    (cutTours : Finset (SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)))
    (fixedZero fixedOne : Finset V) (t : ℝ) (z : V → ℝ) :
    BCRelaxFeasible inst cutTours fixedZero fixedOne t z ↔
      Optimization.IsUnitIntervalVec z ∧
        ∑ v : V, z v ≤ inst.leaderBudget ∧
        (∀ v ∈ fixedZero, z v = 0) ∧
        (∀ v ∈ fixedOne, z v = 1) ∧
        ∀ γ ∈ cutTours, inst.tourProfit z γ ≤ t := by
  simp only [bcRelaxFeasible_iff, inst.tourProfit_eq_sum_mul_tourVertInd]

/-- Relaxation soundness: every `(OIGS)`-feasible solution `(t, z)` whose binary coordinates
respect the branching fixings `fixedZero` and `fixedOne` satisfies `BCRelaxFeasible` for any
`cutTours ⊆ inst.feasibleTourFinset`. -/
theorem oigs_feasible_imp_bcRelaxFeasible {inst : OIGInstance V}
    {cutTours : Finset (SimpleGraph.SimpleCycle (⊤ : SimpleGraph V))}
    (hsub : cutTours ⊆ inst.feasibleTourFinset) {fixedZero fixedOne : Finset V}
    {t : ℝ} {z : V → ℝ} (hoigs : inst.IsFeasibleOIGS t z)
    (hz0 : ∀ v ∈ fixedZero, z v = 0) (hz1 : ∀ v ∈ fixedOne, z v = 1) :
    BCRelaxFeasible inst cutTours fixedZero fixedOne t z :=
  ⟨hoigs.1.1.isUnitIntervalVec, hoigs.1.2, hz0, hz1, fun γ hγ ↦
    hoigs.2 γ ((inst.mem_feasibleTourFinset_iff γ).mp (hsub hγ))⟩

/-- Adding cuts or branching fixings shrinks the `BCRelaxFeasible` region. -/
theorem bcRelaxFeasible_mono {inst : OIGInstance V}
    {cutTours₁ cutTours₂ : Finset (SimpleGraph.SimpleCycle (⊤ : SimpleGraph V))}
    {fZero₁ fZero₂ fOne₁ fOne₂ : Finset V} (hcuts : cutTours₁ ⊆ cutTours₂)
    (hf0 : fZero₁ ⊆ fZero₂) (hf1 : fOne₁ ⊆ fOne₂) {t : ℝ} {z : V → ℝ}
    (h : BCRelaxFeasible inst cutTours₂ fZero₂ fOne₂ t z) :
    BCRelaxFeasible inst cutTours₁ fZero₁ fOne₁ t z :=
  ⟨h.1, h.2.1, fun v hv ↦ h.2.2.1 v (hf0 hv), fun v hv ↦ h.2.2.2.1 v (hf1 hv),
    fun γ hγ ↦ h.2.2.2.2 γ (hcuts hγ)⟩

/-- Direct lower-cutoff bound when `tBar` is the finite maximum over a nonempty subset
`cutTours ⊆ inst.feasibleTourFinset`. -/
theorem lowerCutoff_sup'_le_valueFn {inst : OIGInstance V}
    {cutTours : Finset (SimpleGraph.SimpleCycle (⊤ : SimpleGraph V))}
    (hsub : cutTours ⊆ inst.feasibleTourFinset) (hne : cutTours.Nonempty) (zBar : V → ℝ) :
    cutTours.sup' hne (inst.tourProfit zBar) ≤ inst.valueFn zBar :=
  Finset.sup'_le hne _ fun γ hγ ↦
    inst.tourProfit_le_valueFn ((inst.mem_feasibleTourFinset_iff γ).mp (hsub hγ))

/-- **Lower Cutoff (Subproblem Optimality Form)**: if `cutTours ⊆ inst.feasibleTourFinset` and
`(tBar, zBar)` minimizes `t` over `BCRelaxFeasible`, then `cutTours` is nonempty, `tBar` equals the
finite maximum `cutTours.sup' hne (inst.tourProfit zBar)`, and `tBar ≤ inst.valueFn zBar`. -/
theorem eq_sup'_and_lowerCutoff_le_valueFn {inst : OIGInstance V}
    {cutTours : Finset (SimpleGraph.SimpleCycle (⊤ : SimpleGraph V))}
    (hsub : cutTours ⊆ inst.feasibleTourFinset) {fixedZero fixedOne : Finset V}
    {tBar : ℝ} {zBar : V → ℝ}
    (hfeas : BCRelaxFeasible inst cutTours fixedZero fixedOne tBar zBar)
    (hopt : ∀ t z, BCRelaxFeasible inst cutTours fixedZero fixedOne t z → tBar ≤ t) :
    ∃ hne : cutTours.Nonempty,
      tBar = cutTours.sup' hne (inst.tourProfit zBar) ∧ tBar ≤ inst.valueFn zBar := by
  have hne : cutTours.Nonempty := by
    by_contra hnot
    have hempty : cutTours = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnot
    have hfeas' : BCRelaxFeasible inst cutTours fixedZero fixedOne (tBar - 1) zBar := by
      rw [hempty]
      exact ⟨hfeas.1, hfeas.2.1, hfeas.2.2.1, hfeas.2.2.2.1,
        fun _ hγ ↦ (Finset.notMem_empty _ hγ).elim⟩
    linarith [hopt (tBar - 1) zBar hfeas']
  let m : ℝ := cutTours.sup' hne (inst.tourProfit zBar)
  have hm_le : m ≤ tBar := Finset.sup'_le hne _ fun γ hγ ↦ by
    have h := hfeas.2.2.2.2 γ hγ
    rwa [← inst.tourProfit_eq_sum_mul_tourVertInd zBar γ] at h
  have hfeas_m : BCRelaxFeasible inst cutTours fixedZero fixedOne m zBar := by
    refine ⟨hfeas.1, hfeas.2.1, hfeas.2.2.1, hfeas.2.2.2.1, fun γ hγ ↦ ?_⟩
    rw [← inst.tourProfit_eq_sum_mul_tourVertInd zBar γ]
    exact Finset.le_sup' (inst.tourProfit zBar) hγ
  have hteq : tBar = m := le_antisymm (hopt m zBar hfeas_m) hm_le
  exact ⟨hne, hteq, hteq ▸ lowerCutoff_sup'_le_valueFn hsub hne zBar⟩

/-- **Lower Cutoff**: if `cutTours ⊆ inst.feasibleTourFinset` and `(tBar, zBar)` is optimal among
`(t, z)` satisfying `BCRelaxFeasible`, then `tBar ≤ inst.valueFn zBar`. -/
theorem lowerCutoff_le_valueFn {inst : OIGInstance V}
    {cutTours : Finset (SimpleGraph.SimpleCycle (⊤ : SimpleGraph V))}
    (hsub : cutTours ⊆ inst.feasibleTourFinset) {fixedZero fixedOne : Finset V}
    {tBar : ℝ} {zBar : V → ℝ}
    (hfeas : BCRelaxFeasible inst cutTours fixedZero fixedOne tBar zBar)
    (hopt : ∀ t z, BCRelaxFeasible inst cutTours fixedZero fixedOne t z → tBar ≤ t) :
    tBar ≤ inst.valueFn zBar :=
  (eq_sup'_and_lowerCutoff_le_valueFn hsub hfeas hopt).choose_spec.2

/-- **Lower Cutoff Pruning Soundness**: whenever `tBar ≤ inst.valueFn zBar` and a feasible tour
exists, pruning all tours with `inst.tourProfit zBar γ < tBar` preserves nonemptiness, the exact
value function `inst.valueFn zBar`, and all `(ICUT)` cut violations `tBar < inst.tourProfit zBar γ`.
-/
theorem prunedTours_preserve_valueFn_and_violation (inst : OIGInstance V)
    (hft : inst.feasibleTourFinset.Nonempty) {tBar : ℝ} {zBar : V → ℝ}
    (hle : tBar ≤ inst.valueFn zBar) :
    let prunedTours := inst.feasibleTourFinset.filter fun γ ↦ tBar ≤ inst.tourProfit zBar γ
    ∃ hne : prunedTours.Nonempty,
      prunedTours.sup' hne (inst.tourProfit zBar) = inst.valueFn zBar ∧
      (∀ γ, inst.FeasibleTour γ → tBar < inst.tourProfit zBar γ → γ ∈ prunedTours) ∧
      (tBar < inst.valueFn zBar ↔ ∃ γ ∈ prunedTours, tBar < inst.tourProfit zBar γ) := by
  classical
  intro prunedTours
  obtain ⟨γStar, hγStar, hprof⟩ := inst.exists_feasibleTour_tourProfit_eq_valueFn zBar hft
  have hmem : γStar ∈ prunedTours :=
    Finset.mem_filter.mpr ⟨(inst.mem_feasibleTourFinset_iff γStar).mpr hγStar, hprof ▸ hle⟩
  have hne : prunedTours.Nonempty := ⟨γStar, hmem⟩
  have hsup : prunedTours.sup' hne (inst.tourProfit zBar) = inst.valueFn zBar := by
    refine le_antisymm ?_ ?_
    · exact Finset.sup'_le hne _ fun γ hγ ↦
        inst.tourProfit_le_valueFn ((inst.mem_feasibleTourFinset_iff γ).mp
          (Finset.mem_filter.mp hγ).1)
    · rw [← hprof]
      exact Finset.le_sup' (inst.tourProfit zBar) hmem
  refine ⟨hne, hsup, fun γ hγ hlt ↦
    Finset.mem_filter.mpr ⟨(inst.mem_feasibleTourFinset_iff γ).mpr hγ, hlt.le⟩, ?_⟩
  constructor
  · intro hlt
    exact ⟨γStar, hmem, hprof ▸ hlt⟩
  · rintro ⟨γ, hγ, hlt⟩
    exact hlt.trans_le (inst.tourProfit_le_valueFn
      ((inst.mem_feasibleTourFinset_iff γ).mp (Finset.mem_filter.mp hγ).1))

/-- **`z`-Invariance of Solution Pool**: every tour in a solution pool
`C ⊆ inst.feasibleTourFinset` yields a valid `(ICUT)` cut for every leader vector `z` (and any
`(SEP)`-optimal tour found at `z₁` remains feasible and cut-producing for every `z₂`). -/
theorem solutionPool_icut_valid_forall_z (inst : OIGInstance V)
    {C : Finset (SimpleGraph.SimpleCycle (⊤ : SimpleGraph V))}
    (hC : C ⊆ inst.feasibleTourFinset) :
    (∀ z₁ z₂ : V → ℝ, ∀ γ, inst.IsOptimalSEP z₁ γ →
        γ ∈ inst.feasibleTourFinset ∧
        (∀ t, inst.SatisfiesICUT t z₂ → inst.tourProfit z₂ γ ≤ t)) ∧
      (∀ z : V → ℝ, ∀ t : ℝ, inst.SatisfiesICUT t z → ∀ γ ∈ C, inst.tourProfit z γ ≤ t) ∧
      (∀ z : V → ℝ, ∀ t : ℝ, (∃ γ ∈ C, t < inst.tourProfit z γ) → ¬ inst.SatisfiesICUT t z) := by
  refine ⟨fun z₁ z₂ γ hopt ↦ ⟨(inst.mem_feasibleTourFinset_iff γ).mpr hopt.1,
      fun t hicut ↦ (inst.satisfiesICUT_iff_forall_tourProfit t z₂).mp hicut γ hopt.1⟩,
    fun z t hicut γ hγ ↦ (inst.satisfiesICUT_iff_forall_tourProfit t z).mp hicut γ
      ((inst.mem_feasibleTourFinset_iff γ).mp (hC hγ)),
    fun z t ⟨γ, hγ, hlt⟩ hicut ↦ not_le_of_gt hlt
      ((inst.satisfiesICUT_iff_forall_tourProfit t z).mp hicut γ
        ((inst.mem_feasibleTourFinset_iff γ).mp (hC hγ)))⟩

/-- **`z`-Invariance of Follower Cut Pool**: `(CC)` inequalities (`CycleCoverValid`), `(Logical)`
inequalities, and `(SEC.1)`–`(SEC.3)` cuts are completely independent of the leader vector `z`.
Any cut pool `(poolCC, poolGSEC)` valid for the follower's constraints remains simultaneously valid
across all leader vectors `z₁, z₂`, all `(SEP)`-optimal tours at `z₁` and `z₂`, and all
`SatisfiesSEPBinary` solutions. -/
theorem cutPool_valid_forall_z (inst : OIGInstance V)
    {poolCC : Finset (SimpleGraph.SimpleCycle (⊤ : SimpleGraph V))}
    {poolGSEC : Finset (Finset V)}
    (hCC : ∀ τ ∈ poolCC, inst.depot ∈ tourVertSet τ ∧ inst.distBudget < inst.tourDist τ)
    (hGSEC : ∀ S ∈ poolGSEC, inst.depot ∈ S) :
    (∀ z₁ z₂ : V → ℝ, ∀ γ₁ γ₂ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V),
      inst.IsOptimalSEP z₁ γ₁ → inst.IsOptimalSEP z₂ γ₂ →
        (LogicalValid (tourEdgeInd γ₁) (tourVertInd γ₁) ∧
          LogicalValid (tourEdgeInd γ₂) (tourVertInd γ₂)) ∧
        (SatisfiesSEC inst.depot (tourEdgeInd γ₁) (tourVertInd γ₁) ∧
          SatisfiesSEC inst.depot (tourEdgeInd γ₂) (tourVertInd γ₂)) ∧
        (∀ τ ∈ poolCC, CycleCoverValid τ (tourEdgeInd γ₁) (tourVertInd γ₁) ∧
          CycleCoverValid τ (tourEdgeInd γ₂) (tourVertInd γ₂)) ∧
        (∀ S ∈ poolGSEC, ∀ j ∉ S,
          2 * tourVertInd γ₁ j ≤ TauCeti.pairCutCapacity (tourEdgeInd γ₁) S ∧
          2 * tourVertInd γ₂ j ≤ TauCeti.pairCutCapacity (tourEdgeInd γ₂) S)) ∧
      (∀ x y, inst.SatisfiesSEPBinary x y →
        LogicalValid x y ∧ SatisfiesSEC inst.depot x y ∧
        (∀ τ ∈ poolCC, CycleCoverValid τ x y) ∧
        (∀ S ∈ poolGSEC, ∀ j ∉ S, 2 * y j ≤ TauCeti.pairCutCapacity x S)) := by
  refine ⟨fun z₁ z₂ γ₁ γ₂ h₁ h₂ ↦ ?_, fun x y hsep ↦ ?_⟩
  · have hsec₁ := satisfiesSEC_tourInd h₁.1.1
    have hsec₂ := satisfiesSEC_tourInd h₂.1.1
    refine ⟨⟨logicalValid_tourInd γ₁, logicalValid_tourInd γ₂⟩, ⟨hsec₁, hsec₂⟩,
      fun τ hτ ↦ ⟨cycleCoverValid_tourInd_of_feasibleTour (hCC τ hτ).1 (hCC τ hτ).2 h₁.1,
        cycleCoverValid_tourInd_of_feasibleTour (hCC τ hτ).1 (hCC τ hτ).2 h₂.1⟩,
      fun S hS j hjS ↦ ⟨hsec₁.2.1 S (hGSEC S hS) j hjS, hsec₂.2.1 S (hGSEC S hS) j hjS⟩⟩
  · have hlog := logicalValid_of_satisfiesSEC1_of_isBinaryVec hsep.1 hsep.2.1 hsep.2.2.2.2.1
    refine ⟨hlog, hsep.2.2.2.2,
      fun τ hτ ↦ cycleCoverValid_of_satisfiesSEPBinary (hCC τ hτ).1 (hCC τ hτ).2 hsep,
      fun S hS j hjS ↦ hsep.2.2.2.2.2.1 S (hGSEC S hS) j hjS⟩

/-- **Exactness of B&C upon Integer Separation**: if `cutTours ⊆ inst.feasibleTourFinset`
separates all binary points (no integer `(t, z)` satisfies `BCRelaxFeasible` with
`t < inst.valueFn z`), then the integer feasible region of `BCRelaxFeasible inst cutTours ∅ ∅`
coincides with `inst.IsFeasibleOIGS`, and its minimum equals `inst.optValOIGS` and
`inst.optValOIGB`. -/
theorem bcExactness_of_integer_separated (inst : OIGInstance V)
    {cutTours : Finset (SimpleGraph.SimpleCycle (⊤ : SimpleGraph V))}
    (hsub : cutTours ⊆ inst.feasibleTourFinset)
    (hsep : ¬ ∃ (t : ℝ) (z : V → ℝ),
      Optimization.IsBinaryVec z ∧ BCRelaxFeasible inst cutTours ∅ ∅ t z ∧ t < inst.valueFn z) :
    inst.feasibleTourFinset.Nonempty ∧
      (∀ t z, (Optimization.IsBinaryVec z ∧ BCRelaxFeasible inst cutTours ∅ ∅ t z) ↔
        inst.IsFeasibleOIGS t z) ∧
      (∃ tStar zStar, Optimization.IsBinaryVec zStar ∧
        BCRelaxFeasible inst cutTours ∅ ∅ tStar zStar ∧
        (∀ t z, Optimization.IsBinaryVec z →
          BCRelaxFeasible inst cutTours ∅ ∅ t z → tStar ≤ t) ∧
        inst.IsOptimalOIGS tStar zStar ∧ inst.IsOptimalOIGB zStar ∧
        tStar = inst.optValOIGS ∧ tStar = inst.optValOIGB) ∧
      sInf {t : ℝ | ∃ z, Optimization.IsBinaryVec z ∧
        BCRelaxFeasible inst cutTours ∅ ∅ t z} = inst.optValOIGS ∧
      sInf {t : ℝ | ∃ z, Optimization.IsBinaryVec z ∧
        BCRelaxFeasible inst cutTours ∅ ∅ t z} = inst.optValOIGB := by
  have hft : inst.feasibleTourFinset.Nonempty := by
    by_contra hnot
    have hempty : inst.feasibleTourFinset = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnot
    have hcuts0 : cutTours = ∅ := Finset.subset_empty.mp (hempty ▸ hsub)
    have hset0 : {γ | inst.FeasibleTour γ} = ∅ := by
      ext γ
      rw [Set.mem_ofPred_eq, ← inst.mem_feasibleTourFinset_iff γ, hempty]
      simp
    have hval0 : inst.valueFn 0 = 0 := by
      rw [inst.valueFn_def, hset0, Set.image_empty]
      simp
    have hfeas0 : BCRelaxFeasible inst cutTours ∅ ∅ (-1) 0 := by
      rw [hcuts0]
      refine ⟨Optimization.isBinaryVec_zero.isUnitIntervalVec,
        by simpa using inst.leaderBudget_nonneg,
        fun _ h ↦ (Finset.notMem_empty _ h).elim, fun _ h ↦ (Finset.notMem_empty _ h).elim,
        fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
    exact hsep ⟨-1, 0, Optimization.isBinaryVec_zero, hfeas0, by linarith⟩
  have hequiv : ∀ t z,
      (Optimization.IsBinaryVec z ∧ BCRelaxFeasible inst cutTours ∅ ∅ t z) ↔
        inst.IsFeasibleOIGS t z := by
    intro t z
    constructor
    · rintro ⟨hzbin, hbc⟩
      have hle : inst.valueFn z ≤ t := not_lt.mp fun hlt ↦ hsep ⟨t, z, hzbin, hbc, hlt⟩
      exact (inst.isFeasibleOIGS_iff_valueFn_le hft t z).mpr ⟨⟨hzbin, hbc.2.1⟩, hle⟩
    · intro hoigs
      exact ⟨hoigs.1.1, oigs_feasible_imp_bcRelaxFeasible hsub hoigs
        (fun _ h ↦ (Finset.notMem_empty _ h).elim) (fun _ h ↦ (Finset.notMem_empty _ h).elim)⟩
  have hset_eq :
      {t : ℝ | ∃ z, Optimization.IsBinaryVec z ∧ BCRelaxFeasible inst cutTours ∅ ∅ t z} =
        {t : ℝ | ∃ z, inst.IsFeasibleOIGS t z} := by
    ext t
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨z, hz, hbc⟩; exact ⟨z, (hequiv t z).mp ⟨hz, hbc⟩⟩
    · rintro ⟨z, hoigs⟩; exact ⟨z, (hequiv t z).mpr hoigs⟩
  obtain ⟨tStar, zStar, hoptS⟩ := inst.exists_isOptimalOIGS hft
  have hoptB : inst.IsOptimalOIGB zStar :=
    ((inst.isOptimalOIGS_iff_isOptimalOIGB hft tStar zStar).mp hoptS).1
  have hvalS : tStar = inst.optValOIGS := by
    rw [inst.optValOIGS_eq_optValOIGB hft, ← hoptB.valueFn_eq_optValOIGB]
    exact ((inst.isOptimalOIGS_iff_isOptimalOIGB hft tStar zStar).mp hoptS).2
  have hvalB : tStar = inst.optValOIGB :=
    hvalS.trans (inst.optValOIGS_eq_optValOIGB hft)
  refine ⟨hft, hequiv, ⟨tStar, zStar, hoptS.1.1.1, ((hequiv tStar zStar).mpr hoptS.1).2,
    fun t z hz hbc ↦ hoptS.2 t z ((hequiv t z).mp ⟨hz, hbc⟩), hoptS, hoptB, hvalS, hvalB⟩,
    ?_, ?_⟩
  · rw [hset_eq, ← inst.optValOIGS_def]
  · rw [hset_eq, ← inst.optValOIGS_def, inst.optValOIGS_eq_optValOIGB hft]

/-- Adding a violated tour `γ` cuts off `(t, z)` from `BCRelaxFeasible`. -/
theorem not_bcRelaxFeasible_of_mem_cutTours_of_lt {inst : OIGInstance V}
    {cutTours : Finset (SimpleGraph.SimpleCycle (⊤ : SimpleGraph V))}
    {fixedZero fixedOne : Finset V} {t : ℝ} {z : V → ℝ}
    {γ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)} (hγ : γ ∈ cutTours)
    (hlt : t < inst.tourProfit z γ) :
    ¬ BCRelaxFeasible inst cutTours fixedZero fixedOne t z := by
  intro hbc
  have hle : inst.tourProfit z γ ≤ t := by
    rw [inst.tourProfit_eq_sum_mul_tourVertInd]
    exact hbc.2.2.2.2 γ hγ
  linarith

/-- Adding an `(SEP)`-optimal tour `γ` for `z` cuts off every pair `(t, z)` with
`t < inst.valueFn z`. -/
theorem not_bcRelaxFeasible_of_isOptimalSEP_of_lt {inst : OIGInstance V}
    {cutTours : Finset (SimpleGraph.SimpleCycle (⊤ : SimpleGraph V))}
    {fixedZero fixedOne : Finset V} {t : ℝ} {z : V → ℝ}
    {γ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)} (hγ : γ ∈ cutTours)
    (hopt : inst.IsOptimalSEP z γ) (hlt : t < inst.valueFn z) :
    ¬ BCRelaxFeasible inst cutTours fixedZero fixedOne t z := by
  have hft : inst.feasibleTourFinset.Nonempty := ⟨γ, (inst.mem_feasibleTourFinset_iff γ).mpr hopt.1⟩
  have hprof : inst.tourProfit z γ = inst.valueFn z :=
    ((inst.isOptimalSEP_iff_tourProfit_eq_valueFn hft z γ).mp hopt).2
  exact not_bcRelaxFeasible_of_mem_cutTours_of_lt hγ (hprof ▸ hlt)

/-- **Finite Termination Bounds for B&C Interdiction-Cut Separation**: along any sequence of
integer `BCRelaxFeasible` points `(t k, z k)` separated by adding `(SEP)`-optimal tours `γ k`
cumulatively into `cutTours`, every added tour `γ k` is distinct, every separated leader vector
`z k` is distinct, every previously separated pair `(t j, z j)` (`j < k`) is cut off from
`BCRelaxFeasible` at step `k`, and the sequence length `m` is bounded above by both
`inst.feasibleTourFinset.card` and `inst.leaderFeasibleSubsets.card`. -/
theorem bcSeparation_sequence_bounds (inst : OIGInstance V) {m : ℕ}
    (cutTours : Fin m → Finset (SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)))
    (t : Fin m → ℝ) (z : Fin m → (V → ℝ))
    (γ : Fin m → SimpleGraph.SimpleCycle (⊤ : SimpleGraph V))
    (hz_bin : ∀ k : Fin m, Optimization.IsBinaryVec (z k))
    (hfeas : ∀ k : Fin m, BCRelaxFeasible inst (cutTours k) ∅ ∅ (t k) (z k))
    (hopt : ∀ k : Fin m, inst.IsOptimalSEP (z k) (γ k))
    (hlt : ∀ k : Fin m, t k < inst.tourProfit (z k) (γ k))
    (hcum : ∀ j k : Fin m, j < k → γ j ∈ cutTours k) :
    Function.Injective γ ∧
      Function.Injective z ∧
      (∀ j k : Fin m, j < k → ¬ BCRelaxFeasible inst (cutTours k) ∅ ∅ (t j) (z j)) ∧
      m ≤ inst.feasibleTourFinset.card ∧
      m ≤ inst.leaderFeasibleSubsets.card := by
  have hcut_prev : ∀ j k : Fin m, j < k →
      ¬ BCRelaxFeasible inst (cutTours k) ∅ ∅ (t j) (z j) :=
    fun j k hjk ↦ not_bcRelaxFeasible_of_mem_cutTours_of_lt (hcum j k hjk) (hlt j)
  have hinj_γ : Function.Injective γ := by
    intro j k heq
    rcases lt_trichotomy j k with hjk | rfl | hkj
    · exfalso
      have hle : inst.tourProfit (z k) (γ j) ≤ t k := by
        rw [inst.tourProfit_eq_sum_mul_tourVertInd]
        exact (hfeas k).2.2.2.2 (γ j) (hcum j k hjk)
      rw [heq] at hle
      linarith [hlt k]
    · rfl
    · exfalso
      have hle : inst.tourProfit (z j) (γ k) ≤ t j := by
        rw [inst.tourProfit_eq_sum_mul_tourVertInd]
        exact (hfeas j).2.2.2.2 (γ k) (hcum k j hkj)
      rw [← heq] at hle
      linarith [hlt j]
  have hinj_z : Function.Injective z := by
    intro j k heq
    rcases lt_trichotomy j k with hjk | rfl | hkj
    · exfalso
      have hle_cut : inst.tourProfit (z k) (γ j) ≤ t k := by
        rw [inst.tourProfit_eq_sum_mul_tourVertInd]
        exact (hfeas k).2.2.2.2 (γ j) (hcum j k hjk)
      have hle_opt : inst.tourProfit (z j) (γ k) ≤ inst.tourProfit (z j) (γ j) :=
        (hopt j).2 (γ k) (hopt k).1
      rw [heq] at hle_opt
      linarith [hlt k]
    · rfl
    · exfalso
      have hle_cut : inst.tourProfit (z j) (γ k) ≤ t j := by
        rw [inst.tourProfit_eq_sum_mul_tourVertInd]
        exact (hfeas j).2.2.2.2 (γ k) (hcum k j hkj)
      have hle_opt : inst.tourProfit (z k) (γ j) ≤ inst.tourProfit (z k) (γ k) :=
        (hopt k).2 (γ j) (hopt j).1
      rw [← heq] at hle_opt
      linarith [hlt j]
  have hm_tour : m ≤ inst.feasibleTourFinset.card := by
    let f : Fin m → ↥inst.feasibleTourFinset := fun k ↦
      ⟨γ k, (inst.mem_feasibleTourFinset_iff (γ k)).mpr (hopt k).1⟩
    have hf : Function.Injective f := fun j k heq ↦
      hinj_γ (congrArg Subtype.val heq)
    simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective f hf
  have hm_lead : m ≤ inst.leaderFeasibleSubsets.card := by
    have hsub : ∀ k : Fin m, ∃ I ∈ inst.leaderFeasibleSubsets, z k = leaderSetInd I := fun k ↦
      (inst.leaderFeasible_iff_exists_subset (z k)).mp ⟨hz_bin k, (hfeas k).2.1⟩
    let g : Fin m → ↥inst.leaderFeasibleSubsets := fun k ↦
      ⟨Classical.choose (hsub k), (Classical.choose_spec (hsub k)).1⟩
    have hg : Function.Injective g := fun j k heq ↦ by
      have hI : Classical.choose (hsub j) = Classical.choose (hsub k) := congrArg Subtype.val heq
      apply hinj_z
      rw [(Classical.choose_spec (hsub j)).2, (Classical.choose_spec (hsub k)).2, hI]
    simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective g hg
  exact ⟨hinj_γ, hinj_z, hcut_prev, hm_tour, hm_lead⟩

end BranchAndCutExactness

/-! ### Non-vacuity and sharpness witnesses for Section 2.2–2.3 -/

section BranchAndCutWitnesses

private def walk0123 : (⊤ : SimpleGraph (Fin 4)).Walk 0 0 :=
  SimpleGraph.Walk.cons (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 0 1)
    (SimpleGraph.Walk.cons (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 1 2)
      (SimpleGraph.Walk.cons (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 2 3)
        (SimpleGraph.Walk.cons (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 3 0)
          SimpleGraph.Walk.nil)))

private def cycle0123 : SimpleGraph.SimpleCycle (⊤ : SimpleGraph (Fin 4)) :=
  SimpleGraph.SimpleCycle.ofWalk walk0123 (by
    classical
    exact (SimpleGraph.Walk.cons_isCycle_iff _ _).mpr
      ⟨SimpleGraph.Walk.IsPath.mk' (by decide), by decide⟩)

private def walk023' : (⊤ : SimpleGraph (Fin 4)).Walk 0 0 :=
  SimpleGraph.Walk.cons (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 0 2)
    (SimpleGraph.Walk.cons (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 2 3)
      (SimpleGraph.Walk.cons (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 3 0)
        SimpleGraph.Walk.nil))

private def cycle023' : SimpleGraph.SimpleCycle (⊤ : SimpleGraph (Fin 4)) :=
  SimpleGraph.SimpleCycle.ofWalk walk023' (by
    classical
    exact (SimpleGraph.Walk.cons_isCycle_iff _ _).mpr
      ⟨SimpleGraph.Walk.IsPath.mk' (by decide), by decide⟩)

private def walk012' : (⊤ : SimpleGraph (Fin 4)).Walk 0 0 :=
  SimpleGraph.Walk.cons (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 0 1)
    (SimpleGraph.Walk.cons (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 1 2)
      (SimpleGraph.Walk.cons (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 2 0)
        SimpleGraph.Walk.nil))

private def cycle012' : SimpleGraph.SimpleCycle (⊤ : SimpleGraph (Fin 4)) :=
  SimpleGraph.SimpleCycle.ofWalk walk012' (by
    classical
    exact (SimpleGraph.Walk.cons_isCycle_iff _ _).mpr
      ⟨SimpleGraph.Walk.IsPath.mk' (by decide), by decide⟩)

private def bcWitnessInst : OIGInstance (Fin 4) where
  depot := 0
  prize v := (v.val : ℝ) + 1
  dist _ := 1
  leaderBudget := 1
  distBudget := 3
  prize_pos v := by positivity
  leaderBudget_nonneg := by norm_num

private noncomputable def fracXFin3 (e : Sym2 (Fin 3)) : ℝ :=
  if e = s(0, 1) ∨ e = s(0, 2) then 1 else 0

private noncomputable def fracYFin3 (v : Fin 3) : ℝ :=
  if v = 0 then 1 else 1 / 2

private lemma pairCutCapacity_fracXFin3_eq (S : Finset (Fin 3)) :
    TauCeti.pairCutCapacity fracXFin3 S =
      (if (0 : Fin 3) ∈ S ↔ (1 : Fin 3) ∉ S then 1 else 0) +
      (if (0 : Fin 3) ∈ S ↔ (2 : Fin 3) ∉ S then 1 else 0) := by
  classical
  rw [TauCeti.pairCutCapacity_def]
  let P : Finset (Sym2 (Fin 3)) := {s(0, 1), s(0, 2)}
  have hsub : P ⊆ Finset.univ := Finset.subset_univ P
  have hsum :
      (∑ p : Sym2 (Fin 3), if p.Crosses (S : Set (Fin 3)) then fracXFin3 p else 0) =
        ∑ p ∈ P, if p.Crosses (S : Set (Fin 3)) then fracXFin3 p else 0 := by
    symm
    refine Finset.sum_subset hsub fun p _ hpP ↦ ?_
    have hp12 : ¬ (p = s(0, 1) ∨ p = s(0, 2)) := by
      simpa [P] using hpP
    simp [fracXFin3, hp12]
  rw [hsum, Finset.sum_pair (by decide : s((0 : Fin 3), 1) ≠ s(0, 2))]
  have h1 : fracXFin3 s(0, 1) = 1 := by simp [fracXFin3]
  have h2 : fracXFin3 s(0, 2) = 1 := by simp [fracXFin3]
  simp only [Sym2.crosses_mk_iff, Finset.mem_coe, h1, h2]
  by_cases h0 : (0 : Fin 3) ∈ S <;> by_cases h1m : (1 : Fin 3) ∈ S <;>
    by_cases h2m : (2 : Fin 3) ∈ S <;> simp [h0, h1m, h2m]

private lemma satisfiesSEC_fracFin3 : SatisfiesSEC (0 : Fin 3) fracXFin3 fracYFin3 := by
  refine ⟨fun j ↦ ?_, fun S h0 j hjS ↦ ?_, by norm_num [fracYFin3]⟩
  · fin_cases j <;> simp [pairCutCapacity_fracXFin3_eq, fracYFin3]; norm_num
  · rw [pairCutCapacity_fracXFin3_eq]
    have h0S : (0 : Fin 3) ∈ S := h0
    fin_cases j
    · exact absurd h0 hjS
    · have h1 : (0 : Fin 3) ∈ S ↔ (1 : Fin 3) ∉ S := iff_of_true h0S hjS
      have hy : fracYFin3 ⟨1, by decide⟩ = 1 / 2 := by simp [fracYFin3]
      simp only [h1, ↓reduceIte, hy]
      split_ifs <;> norm_num
    · have h2 : (0 : Fin 3) ∈ S ↔ (2 : Fin 3) ∉ S := iff_of_true h0S hjS
      have hy : fracYFin3 ⟨2, by decide⟩ = 1 / 2 := by simp [fracYFin3]
      simp only [h2, ↓reduceIte, hy]
      split_ifs <;> norm_num

private lemma isSpanningTree_path0123 :
    (⊤ : SimpleGraph (Fin 4)).IsSpanningTree
      ({s(0, 1), s(1, 2), s(2, 3)} : Finset (Sym2 (Fin 4))) := by
  let T : Set (Sym2 (Fin 4)) := ({s(0, 1), s(1, 2), s(2, 3)} : Finset (Sym2 (Fin 4)))
  let H : SimpleGraph (Fin 4) := SimpleGraph.fromEdgeSet T
  have hsub : T ⊆ (⊤ : SimpleGraph (Fin 4)).edgeSet := by
    intro e he
    simp only [T, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl <;> decide
  have hdj : Disjoint T Sym2.diagSet :=
    Set.disjoint_left.mpr fun e he ↦ (⊤ : SimpleGraph (Fin 4)).not_isDiag_of_mem_edgeSet (hsub he)
  have h01 : H.Adj 0 1 := by simp [H, T, SimpleGraph.fromEdgeSet_adj]
  have h12 : H.Adj 1 2 := by simp [H, T, SimpleGraph.fromEdgeSet_adj]
  have h23 : H.Adj 2 3 := by simp [H, T, SimpleGraph.fromEdgeSet_adj]
  have h0v : ∀ v : Fin 4, H.Reachable 0 v := fun v ↦ by
    fin_cases v
    · exact .rfl
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact h01.reachable.trans (h12.reachable.trans h23.reachable)
  have hconn : H.Connected := ⟨fun u v ↦ (h0v u).symm.trans (h0v v)⟩
  refine ⟨hsub, SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, ?_⟩⟩
  rw [SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left.mpr hdj, Nat.card_coe_set_eq,
    Set.ncard_coe_finset, Nat.card_eq_fintype_card]
  decide

/-- Non-vacuity and sharpness witnesses for branch-and-cut separation and exactness:
1. A fractional point `(xFrac, yFrac)` on `K_3` satisfying `SatisfiesSEC 0` that violates
   `LogicalValid` and is enumerated in `logicalViolations`;
2. A spanning tree `T` with fundamental cycle `τ` on `s(0, 3)` and an over-budget 4-cycle `c4`
   passing `ccSeparationCheck`, valid for a feasible 3-cycle `γ`, and cutting off `c4` itself;
3. `BCRelaxFeasible` lower-cutoff sharpness (`(6, 0)` feasible under `{γ}`, separated by `γ₂`
   with `8 > 6`, and cut off once `γ₂` is added) and relaxation soundness on `modelWitnessInst`.
-/
theorem exists_bc_separation_witnesses :
    (∃ (xFrac : Sym2 (Fin 3) → ℝ) (yFrac : Fin 3 → ℝ),
      SatisfiesSEC (0 : Fin 3) xFrac yFrac ∧
      ¬ LogicalValid xFrac yFrac ∧
      ((1 : Fin 3), s((0 : Fin 3), 1)) ∈ logicalViolations xFrac yFrac ∧
      (logicalViolations xFrac yFrac).card ≤
        2 * (⊤ : SimpleGraph (Fin 3)).edgeFinset.card) ∧
    (∃ (inst : OIGInstance (Fin 4)) (T : Finset (Sym2 (Fin 4)))
      (hT : (⊤ : SimpleGraph (Fin 4)).IsSpanningTree T) (heT : s((0 : Fin 4), 3) ∉ T)
      (γ c4 : SimpleGraph.SimpleCycle (⊤ : SimpleGraph (Fin 4))),
      let τ := fundamentalCycle T hT (by decide : (0 : Fin 4) ≠ 3) heT
      s((0 : Fin 4), 3) ∈ τ.edges ∧
      τ.edges ⊆ insert s((0 : Fin 4), 3) T ∧
      LogicalValid (tourEdgeInd γ) (tourVertInd γ) ∧
      CycleCoverValid c4 (tourEdgeInd γ) (tourVertInd γ) ∧
      ccSeparationCheck inst (tourEdgeInd c4) (tourVertInd c4) c4 ∧
      ¬ CycleCoverValid c4 (tourEdgeInd c4) (tourVertInd c4)) ∧
    (∃ (inst : OIGInstance (Fin 4))
      (γ₀ γ₂ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph (Fin 4))),
      BCRelaxFeasible inst {γ₀} ∅ ∅ 6 0 ∧
      ¬ BCRelaxFeasible inst {γ₀, γ₂} ∅ ∅ 6 0 ∧
      BCRelaxFeasible modelWitnessInst {modelWitnessTour} ∅ ∅ 6 modelWitnessLeader ∧
      6 ≤ modelWitnessInst.valueFn modelWitnessLeader) := by
  have hnlog : ¬ LogicalValid fracXFin3 fracYFin3 := by
    intro hlog
    have hle := hlog 1 s(0, 1) (by decide) (by simp)
    norm_num [fracXFin3, fracYFin3] at hle
  have hmemv : ((1 : Fin 3), s((0 : Fin 3), 1)) ∈ logicalViolations fracXFin3 fracYFin3 := by
    rw [mem_logicalViolations_iff]
    exact ⟨by decide, by simp, by norm_num [fracXFin3, fracYFin3]⟩
  have hvis0123 : tourVertSet cycle0123 = ({0, 1, 2, 3} : Finset (Fin 4)) := by
    ext v
    simp only [mem_tourVertSet_iff, cycle0123, walk0123,
      SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff, SimpleGraph.Walk.edges_cons,
      SimpleGraph.Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false]
    fin_cases v <;> decide
  have hvis012 : tourVertSet cycle012' = ({0, 1, 2} : Finset (Fin 4)) := by
    ext v
    simp only [mem_tourVertSet_iff, cycle012', walk012',
      SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff, SimpleGraph.Walk.edges_cons,
      SimpleGraph.Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false]
    fin_cases v <;> decide
  have hvis023 : tourVertSet cycle023' = ({0, 2, 3} : Finset (Fin 4)) := by
    ext v
    simp only [mem_tourVertSet_iff, cycle023', walk023',
      SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff, SimpleGraph.Walk.edges_cons,
      SimpleGraph.Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false]
    fin_cases v <;> decide
  have hdist_fin4 : ∀ γ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph (Fin 4)),
      bcWitnessInst.tourDist γ = (γ.length : ℝ) := fun γ ↦ by
    rw [OIGInstance.tourDist_def, SimpleGraph.SimpleCycle.length_def]
    simp [bcWitnessInst]
  have hdist0123 : bcWitnessInst.distBudget < bcWitnessInst.tourDist cycle0123 := by
    rw [hdist_fin4]
    have hlen : cycle0123.length = 4 := by simp [cycle0123, walk0123]
    rw [hlen]; dsimp [bcWitnessInst]; norm_num
  have hdep0123 : bcWitnessInst.depot ∈ tourVertSet cycle0123 := by
    rw [hvis0123]; decide
  have hfeas012 : bcWitnessInst.FeasibleTour cycle012' := by
    refine ⟨by rw [hvis012]; decide, ?_⟩
    rw [hdist_fin4]; have hlen : cycle012'.length = 3 := by simp [cycle012', walk012']
    rw [hlen]; dsimp [bcWitnessInst]; norm_num
  have hchk0123 :
      ccSeparationCheck bcWitnessInst (tourEdgeInd cycle0123) (tourVertInd cycle0123)
        cycle0123 := by
    refine ⟨hdep0123, hdist0123, ?_⟩
    have hlhs : ∑ e ∈ cycle0123.edges, tourEdgeInd cycle0123 e = 4 := by
      have hcongr : ∑ e ∈ cycle0123.edges, tourEdgeInd cycle0123 e =
          ∑ _ ∈ cycle0123.edges, (1 : ℝ) :=
        Finset.sum_congr rfl fun e he ↦ tourEdgeInd_of_mem he
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one, ← SimpleGraph.SimpleCycle.length_def]
      have hlen : cycle0123.length = 4 := by simp [cycle0123, walk0123]
      rw [hlen]; norm_num
    have hrhs : ∑ j ∈ tourVertSet cycle0123, tourVertInd cycle0123 j = 4 := by
      have hcongr : ∑ j ∈ tourVertSet cycle0123, tourVertInd cycle0123 j =
          ∑ _ ∈ tourVertSet cycle0123, (1 : ℝ) :=
        Finset.sum_congr rfl fun j hj ↦ tourVertInd_of_mem hj
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one, card_tourVertSet_eq_length]
      have hlen : cycle0123.length = 4 := by simp [cycle0123, walk0123]
      rw [hlen]; norm_num
    linarith
  have hprof012_0 : bcWitnessInst.tourProfit 0 cycle012' = 6 := by
    rw [OIGInstance.tourProfit_def, hvis012]
    dsimp [bcWitnessInst]; norm_num
  have hprof023_0 : bcWitnessInst.tourProfit 0 cycle023' = 8 := by
    rw [OIGInstance.tourProfit_def, hvis023]
    dsimp [bcWitnessInst]; norm_num
  have hbc0 : BCRelaxFeasible bcWitnessInst {cycle012'} ∅ ∅ 6 0 := by
    refine ⟨Optimization.isBinaryVec_zero.isUnitIntervalVec, by simpa using
      bcWitnessInst.leaderBudget_nonneg, fun _ h ↦ (Finset.notMem_empty _ h).elim,
      fun _ h ↦ (Finset.notMem_empty _ h).elim, fun γ hγ ↦ ?_⟩
    rw [Finset.mem_singleton] at hγ
    subst hγ
    rw [← bcWitnessInst.tourProfit_eq_sum_mul_tourVertInd 0 cycle012', hprof012_0]
  have hnbc0 : ¬ BCRelaxFeasible bcWitnessInst {cycle012', cycle023'} ∅ ∅ 6 0 :=
    not_bcRelaxFeasible_of_mem_cutTours_of_lt (γ := cycle023') (by simp) (by linarith)
  have hsub_mw : ({modelWitnessTour} :
      Finset (SimpleGraph.SimpleCycle (⊤ : SimpleGraph (Fin 4)))) ⊆
      modelWitnessInst.feasibleTourFinset := by
    intro γ hγ
    rw [Finset.mem_singleton] at hγ
    subst hγ
    exact (modelWitnessInst.mem_feasibleTourFinset_iff modelWitnessTour).mpr
      isOptimalSEP_modelWitness.1
  have hbc_opt : BCRelaxFeasible modelWitnessInst {modelWitnessTour} ∅ ∅ 6 modelWitnessLeader :=
    oigs_feasible_imp_bcRelaxFeasible hsub_mw isOptimalOIGS_modelWitness.1
      (fun _ h ↦ (Finset.notMem_empty _ h).elim) (fun _ h ↦ (Finset.notMem_empty _ h).elim)
  have hval_le : 6 ≤ modelWitnessInst.valueFn modelWitnessLeader := by
    have heq := isOptimalOIGB_modelWitness.valueFn_eq_optValOIGB
    rw [optVal_modelWitness.1] at heq
    linarith
  refine ⟨⟨fracXFin3, fracYFin3, satisfiesSEC_fracFin3, hnlog, hmemv,
      card_logicalViolations_le fracXFin3 fracYFin3⟩,
    ⟨bcWitnessInst, {s(0, 1), s(1, 2), s(2, 3)}, isSpanningTree_path0123, by decide,
      cycle012', cycle0123,
      mem_fundamentalCycle_edges_self _ isSpanningTree_path0123 (by decide) (by decide),
      fundamentalCycle_edges_subset _ isSpanningTree_path0123 (by decide) (by decide),
      logicalValid_tourInd cycle012',
      cycleCoverValid_tourInd_of_feasibleTour hdep0123 hdist0123 hfeas012,
      hchk0123, not_cycleCoverValid_self cycle0123⟩,
    ⟨bcWitnessInst, cycle012', cycle023', hbc0, hnbc0, hbc_opt, hval_le⟩⟩

end BranchAndCutWitnesses

end Papers.arxiv_2407_02959
