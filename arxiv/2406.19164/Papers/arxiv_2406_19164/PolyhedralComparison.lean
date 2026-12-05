module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fritz Bökler, Markus Chimani, Henning
   Jasper, Mirko H. Wagner, "Exact Minimum Weight Spanners via Column Generation",
   arXiv:2406.19164 (v1), https://arxiv.org/abs/2406.19164v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_19164.ArcFormulation

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Polyhedral Strength Comparison Between `(PB)` and `(AB)`

Formalization of the polyhedral comparison results between the path-based LP relaxation `(PB)`
and the arc-based multicommodity flow LP relaxation `(AB)` under standard Lean axioms:

1. **General LP domination `(PB) ≥ (AB)` (including unreachable and mandatory variable fixing)**:
   `IsABMandatoryFixed`, `isABMandatoryFixed_of_isABIntegralFeasible`, `ab_opt_metricize_eq`,
   `isABFractionalFeasible_of_isPBFractionalFeasible`,
   `isABFractionalFeasible_with_fixing_of_isPBFractionalFeasible`,
   `abObjective_inf_le_pbObjective_inf`, and `ab_both_fixed_opt_le_pb_opt`.
2. **Unweighted `α = 2` LP equivalence on `K = E`**:
   `isPBFractionalFeasible_of_isABFractionalFeasible_two` and `ab_fixed_opt_eq_pb_opt_two` prove
   that for `w ≡ 1`, `α = 2`, and `K = adjTerminalPairs G`, enforcing `IsABUnreachableFixed` makes
   `(AB)` and `(PB)` share the exact same `x`-projection and LP optimal value (extended to general
   terminal sets `K` in `TwoSpannerEquivalence`).

## Source correspondence

Formalizes Section 4, lines 389–407 of `paper.tex`
(`arXiv:2406.19164v1`).

## Formalization Notes

None for these general theorems; see `README.md#formalization-notes` for the Section 4 `C_4`
and subdivided-`K_5` example discrepancies (addressed in `GapExamples` and `PolyhedralGap`).
-/

@[expose] public section

namespace Papers.arxiv_2406_19164

open SimpleGraph

variable {V : Type*}

section PolyhedralComparison

variable (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- **Path-to-arc projection for `(PB)` fractional LP solutions**: every fractional LP solution
`(x, y)` of `(PB)` induces a fractional LP solution `(x, f)` of `(AB)` with the identical `x`
variables (satisfying all `(AB)` constraints including outflow `≤ 1_{i ≠ v}` and unreachable
variable fixing). -/
theorem isABFractionalFeasible_of_isPBFractionalFeasible
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {α : ℝ} {K : Finset (Sym2 V)}
    {x : Sym2 V → ℝ} {y : Sym2 V → Finset (Sym2 V) → ℝ}
    (hpb : IsPBFractionalFeasible G w α K x y) :
    ∃ f : Sym2 V → V → V → ℝ,
      IsABFractionalFeasible G w hw.symm α K x f ∧ IsABUnreachableFixed G w α K f := by
  classical
  have hS_pos : ∀ k ∈ K, 0 < ∑ Q ∈ pbPairPaths G w α k, y k Q := fun k hk ↦
    lt_of_lt_of_le zero_lt_one (hpb.2.2.1 k hk)
  let y' : Sym2 V → Finset (Sym2 V) → ℝ :=
    fun k P ↦ y k P / ∑ Q ∈ pbPairPaths G w α k, y k Q
  have hy'_nonneg : ∀ k ∈ K, ∀ P ∈ pbPairPaths G w α k, 0 ≤ y' k P := fun k hk P hP ↦
    div_nonneg (hpb.2.1 k hk P hP).1 (hS_pos k hk).le
  have hy'_sum : ∀ k ∈ K, ∑ P ∈ pbPairPaths G w α k, y' k P = 1 := fun k hk ↦ by
    dsimp only [y']
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← div_eq_mul_inv]
    exact div_self (hS_pos k hk).ne'
  have hy'_le_y : ∀ k ∈ K, ∀ P ∈ pbPairPaths G w α k, y' k P ≤ y k P := fun k hk P hP ↦
    div_le_self (hpb.2.1 k hk P hP).1 (hpb.2.2.1 k hk)
  let pathOf : ∀ k (P : Finset (Sym2 V)), P ∈ pbPairPaths G w α k → G.Path k.out.1 k.out.2 :=
    fun k P hP ↦ Classical.choose ((mem_pbPaths_iff G w α k.out.1 k.out.2 P).mp hP)
  have hpathOf_wt : ∀ k P (hP : P ∈ pbPairPaths G w α k),
      (pathOf k P hP).val.weight w ≤ α * G.weightedDist w k.out.1 k.out.2 :=
    fun k P hP ↦ (Classical.choose_spec ((mem_pbPaths_iff G w α k.out.1 k.out.2 P).mp hP)).1
  have hpathOf_edges : ∀ k P (hP : P ∈ pbPairPaths G w α k),
      (pathOf k P hP).val.edges.toFinset = P :=
    fun k P hP ↦ (Classical.choose_spec ((mem_pbPaths_iff G w α k.out.1 k.out.2 P).mp hP)).2
  let f : Sym2 V → V → V → ℝ := fun k i j ↦
    ∑ P ∈ (pbPairPaths G w α k).attach,
      y' k P.1 * walkArcIndicator (pathOf k P.1 P.2).val i j
  refine ⟨f, ⟨hpb.1, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro k hk i j _
    refine ⟨Finset.sum_nonneg fun P _ ↦
      mul_nonneg (hy'_nonneg k hk P.1 P.2) (walkArcIndicator_nonneg _ _ _), ?_⟩
    calc f k i j
        ≤ ∑ P ∈ (pbPairPaths G w α k).attach, y' k P.1 :=
            Finset.sum_le_sum fun P _ ↦
              mul_le_of_le_one_right (hy'_nonneg k hk P.1 P.2) (walkArcIndicator_le_one _ _ _)
      _ = ∑ P ∈ pbPairPaths G w α k, y' k P := Finset.sum_attach _ _
      _ = 1 := hy'_sum k hk
  · intro k hk i
    have hcomm :
        (∑ j ∈ G.neighborFinset i, (f k i j - f k j i)) =
          ∑ P ∈ (pbPairPaths G w α k).attach,
            y' k P.1 * ∑ j ∈ G.neighborFinset i,
              (walkArcIndicator (pathOf k P.1 P.2).val i j -
                walkArcIndicator (pathOf k P.1 P.2).val j i) := by
      have hsum_P : ∀ j, f k i j - f k j i =
          ∑ P ∈ (pbPairPaths G w α k).attach,
            y' k P.1 * (walkArcIndicator (pathOf k P.1 P.2).val i j -
              walkArcIndicator (pathOf k P.1 P.2).val j i) := fun j ↦ by
        simp only [f]
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun P _ ↦ (mul_sub _ _ _).symm
      rw [Finset.sum_congr rfl fun j _ ↦ hsum_P j, Finset.sum_comm]
      exact Finset.sum_congr rfl fun P _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hcomm]
    have hinner :
        (∑ P ∈ (pbPairPaths G w α k).attach,
          y' k P.1 * ∑ j ∈ G.neighborFinset i,
            (walkArcIndicator (pathOf k P.1 P.2).val i j -
              walkArcIndicator (pathOf k P.1 P.2).val j i)) =
        ∑ P ∈ (pbPairPaths G w α k).attach,
          y' k P.1 * ((if i = k.out.1 then (1 : ℝ) else 0) -
            (if i = k.out.2 then 1 else 0)) :=
      Finset.sum_congr rfl fun P _ ↦ by
        rw [walk_kirchhoff_ind G _ (pathOf k P.1 P.2).2 i]
    rw [hinner, ← Finset.sum_mul, Finset.sum_attach (f := fun P ↦ y' k P), hy'_sum k hk, one_mul]
  · intro k hk i j hij
    have hsum :
        f k i j + f k j i =
          ∑ P ∈ (pbPairPaths G w α k).attach,
            if s(i, j) ∈ P.1 then y' k P.1 else 0 := by
      simp only [f, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun P _ ↦ ?_
      rw [← mul_add]
      have hed : s(i, j) ∈ P.1 ↔ s(i, j) ∈ (pathOf k P.1 P.2).val.edges :=
        (Iff.of_eq (congrArg (s(i, j) ∈ ·) (hpathOf_edges k P.1 P.2).symm)).trans
          List.mem_toFinset
      by_cases hmem : s(i, j) ∈ (pathOf k P.1 P.2).val.edges
      · have hmemP : s(i, j) ∈ P.1 := hed.mpr hmem
        rw [walkArcIndicator_add_symm_of_mem (pathOf k P.1 P.2).2.isTrail hmem, mul_one,
          ite_eq_left hmemP]
      · have hnotP : s(i, j) ∉ P.1 := fun h ↦ hmem (hed.mp h)
        rw [walkArcIndicator_add_symm_of_notMem hmem, mul_zero, ite_eq_right hnotP]
    rw [hsum]
    have hat :
        (∑ P ∈ (pbPairPaths G w α k).attach, if s(i, j) ∈ P.1 then y' k P.1 else 0) =
          ∑ P ∈ pbPairPaths G w α k, if s(i, j) ∈ P then y' k P else 0 :=
      Finset.sum_attach (pbPairPaths G w α k) (fun P ↦ if s(i, j) ∈ P then y' k P else 0)
    have hle_sum :
        (∑ P ∈ pbPairPaths G w α k, if s(i, j) ∈ P then y' k P else 0) ≤
          ∑ P ∈ (pbPairPaths G w α k).filter (fun P ↦ s(i, j) ∈ P), y k P := by
      rw [← Finset.sum_filter]
      exact Finset.sum_le_sum fun P hP ↦ hy'_le_y k hk P (Finset.mem_filter.mp hP).1
    have heG : s(i, j) ∈ G.edgeFinset := mem_edgeFinset.mpr hij
    exact (hat ▸ hle_sum).trans (hpb.2.2.2 k hk s(i, j) heG)
  · intro k hk
    rw [abFlowStretch_def]
    let stretchEdge : (P : ↥(pbPairPaths G w α k)) → Sym2 V → ℝ := fun P ↦
      Sym2.lift ⟨fun i j ↦
        w i j * (walkArcIndicator (pathOf k P.1 P.2).val i j +
          walkArcIndicator (pathOf k P.1 P.2).val j i),
        fun i j ↦ by dsimp only; rw [hw.symm i j, add_comm]⟩
    have hcomm :
        (∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun i j ↦ w i j * (f k i j + f k j i),
          fun i j ↦ by dsimp only; rw [hw.symm i j, add_comm]⟩ e) =
        ∑ P ∈ (pbPairPaths G w α k).attach, y' k P.1 * ∑ e ∈ G.edgeFinset, stretchEdge P e := by
      have hterm : ∀ e ∈ G.edgeFinset,
          Sym2.lift ⟨fun i j ↦ w i j * (f k i j + f k j i),
            fun i j ↦ by dsimp only; rw [hw.symm i j, add_comm]⟩ e =
          ∑ P ∈ (pbPairPaths G w α k).attach, y' k P.1 * stretchEdge P e := by
        intro e _
        induction e using Sym2.ind with
        | _ i j =>
          dsimp only [f, stretchEdge]
          simp only [Sym2.lift_mk]
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun P _ ↦ ?_
          rw [← mul_add]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      exact Finset.sum_congr rfl fun P _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hcomm]
    calc (∑ P ∈ (pbPairPaths G w α k).attach, y' k P.1 * ∑ e ∈ G.edgeFinset, stretchEdge P e)
        = ∑ P ∈ (pbPairPaths G w α k).attach, y' k P.1 * (pathOf k P.1 P.2).val.weight w :=
            Finset.sum_congr rfl fun P _ ↦ by
              dsimp only [stretchEdge]
              rw [abFlowStretch_walk_indicator G (pathOf k P.1 P.2) w hw.symm]
      _ ≤ ∑ P ∈ (pbPairPaths G w α k).attach, y' k P.1 * (α * G.weightedDist w k.out.1 k.out.2) :=
            Finset.sum_le_sum fun P _ ↦
              mul_le_mul_of_nonneg_left (hpathOf_wt k P.1 P.2) (hy'_nonneg k hk P.1 P.2)
      _ = α * G.weightedDist w k.out.1 k.out.2 := by
            rw [← Finset.sum_mul, Finset.sum_attach (f := fun P ↦ y' k P), hy'_sum k hk, one_mul]
  · intro k hk i
    have hcomm :
        (∑ j ∈ G.neighborFinset i, f k i j) =
          ∑ P ∈ (pbPairPaths G w α k).attach,
            y' k P.1 * ∑ j ∈ G.neighborFinset i,
              walkArcIndicator (pathOf k P.1 P.2).val i j := by
      simp only [f]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun P _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hcomm]
    calc (∑ P ∈ (pbPairPaths G w α k).attach,
            y' k P.1 * ∑ j ∈ G.neighborFinset i, walkArcIndicator (pathOf k P.1 P.2).val i j)
        ≤ ∑ P ∈ (pbPairPaths G w α k).attach,
            y' k P.1 * if i ≠ k.out.2 then (1 : ℝ) else 0 :=
            Finset.sum_le_sum fun P _ ↦
              mul_le_mul_of_nonneg_left
                (walk_outflow_le_ind G _ (pathOf k P.1 P.2).2 i) (hy'_nonneg k hk P.1 P.2)
      _ = if i ≠ k.out.2 then 1 else 0 := by
            rw [← Finset.sum_mul, Finset.sum_attach (f := fun P ↦ y' k P), hy'_sum k hk, one_mul]
  · intro k hk i j _ hgt
    refine Finset.sum_eq_zero fun P _ ↦ ?_
    by_cases hdir : dirEdgeInWalk i j (pathOf k P.1 P.2).val
    · rcases hgt with hnr1 | hnr2 | hgt
      · exact absurd (reachable_of_dirEdgeInWalk (pathOf k P.1 P.2).val hdir) hnr1
      · exact absurd (reachable_snd_of_dirEdgeInWalk (pathOf k P.1 P.2).val hdir) hnr2
      · have hle := weightedDist_add_weight_add_weightedDist_le_of_dirEdgeInWalk
          (fun _ _ h ↦ hw.nonneg h) (pathOf k P.1 P.2).val hdir
        have hwt := hpathOf_wt k P.1 P.2
        linarith
    · rw [walkArcIndicator_of_neg hdir, mul_zero]

/-- The LP relaxation optimal objective of `(AB)` (even with unreachable variable fixing) is at most
that of `(PB)`, whenever `(PB)` has at least one feasible fractional solution. -/
theorem abObjective_inf_le_pbObjective_inf
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {α : ℝ} {K : Finset (Sym2 V)}
    (hne : ∃ x y, IsPBFractionalFeasible G w α K x y) :
    sInf {c : ℝ | ∃ x f, IsABFractionalFeasible G w hw.symm α K x f ∧
        IsABUnreachableFixed G w α K f ∧ pbObjective G w hw.symm x = c} ≤
      sInf {c : ℝ | ∃ x y, IsPBFractionalFeasible G w α K x y ∧
        pbObjective G w hw.symm x = c} := by
  have hbdd : BddBelow {c : ℝ | ∃ x f, IsABFractionalFeasible G w hw.symm α K x f ∧
      IsABUnreachableFixed G w α K f ∧ pbObjective G w hw.symm x = c} := by
    refine ⟨0, ?_⟩
    rintro c ⟨x, f, hfeas, _, rfl⟩
    rw [pbObjective_def]
    refine Finset.sum_nonneg fun e he ↦ ?_
    have hw0 : 0 ≤ Sym2.lift ⟨w, hw.symm⟩ e := by
      induction e using Sym2.ind with
      | _ a b => rw [mem_edgeFinset, mem_edgeSet] at he; exact hw.nonneg he
    exact mul_nonneg hw0 (hfeas.1 e he).1
  obtain ⟨x₀, y₀, hpb₀⟩ := hne
  obtain ⟨f₀, hab₀, hfix₀⟩ := isABFractionalFeasible_of_isPBFractionalFeasible G hw hpb₀
  refine le_csInf ⟨pbObjective G w hw.symm x₀, x₀, y₀, hpb₀, rfl⟩ ?_
  rintro _ ⟨x, y, hpb, rfl⟩
  obtain ⟨f, hab, hfix⟩ := isABFractionalFeasible_of_isPBFractionalFeasible G hw hpb
  exact csInf_le hbdd ⟨x, f, hab, hfix, rfl⟩

private lemma unfixed_arc_cases_two
    {f : Sym2 V → V → V → ℝ}
    (hfix : IsABUnreachableFixed G (fun _ _ ↦ (1 : ℝ)) 2 (adjTerminalPairs G) f)
    {k : Sym2 V} (hk : k ∈ adjTerminalPairs G)
    (hk_dist1 : G.weightedDist (fun _ _ ↦ (1 : ℝ)) k.out.1 k.out.2 = 1)
    {a b : V} (hab_adj : G.Adj a b) (hne0 : f k a b ≠ 0) :
    (a = k.out.1 ∧ b = k.out.2) ∨
    (a = k.out.1 ∧ b ∈ G.neighborFinset k.out.1 ∩ G.neighborFinset k.out.2) ∨
    (a ∈ G.neighborFinset k.out.1 ∩ G.neighborFinset k.out.2 ∧ b = k.out.2) := by
  have hcond : ¬ (¬ G.Reachable k.out.1 a ∨ ¬ G.Reachable b k.out.2 ∨
      G.weightedDist (fun _ _ ↦ (1 : ℝ)) k.out.1 a + 1 +
        G.weightedDist (fun _ _ ↦ (1 : ℝ)) b k.out.2 >
      2 * G.weightedDist (fun _ _ ↦ (1 : ℝ)) k.out.1 k.out.2) :=
    fun hgt ↦ hne0 (hfix k hk a b hab_adj hgt)
  push Not at hcond
  rcases hcond with ⟨hr_ua, hr_bv, hle⟩
  rw [hk_dist1, weightedDist_const_one_eq_dist hr_ua,
    weightedDist_const_one_eq_dist hr_bv] at hle
  norm_num at hle
  have hdist_le : G.dist k.out.1 a + G.dist b k.out.2 ≤ 1 :=
    Nat.cast_le (α := ℝ).mp (by push_cast; linarith)
  by_cases ha : G.dist k.out.1 a = 0
  · have hau : a = k.out.1 := (hr_ua.dist_eq_zero_iff.mp ha).symm
    subst hau
    by_cases hb : G.dist b k.out.2 = 0
    · exact Or.inl ⟨rfl, hr_bv.dist_eq_zero_iff.mp hb⟩
    · have hb1 : G.dist b k.out.2 = 1 := by omega
      have hbv_adj : G.Adj b k.out.2 := G.dist_eq_one_iff_adj.mp hb1
      exact Or.inr (Or.inl ⟨rfl, Finset.mem_inter.mpr
        ⟨(mem_neighborFinset G k.out.1 b).mpr hab_adj,
          (mem_neighborFinset G k.out.2 b).mpr hbv_adj.symm⟩⟩)
  · have ha1 : G.dist k.out.1 a = 1 := by omega
    have hb0 : G.dist b k.out.2 = 0 := by omega
    have hbv : b = k.out.2 := hr_bv.dist_eq_zero_iff.mp hb0
    subst hbv
    have hua_adj : G.Adj k.out.1 a := G.dist_eq_one_iff_adj.mp ha1
    exact Or.inr (Or.inr ⟨Finset.mem_inter.mpr
      ⟨(mem_neighborFinset G k.out.1 a).mpr hua_adj,
        (mem_neighborFinset G k.out.2 a).mpr hab_adj.symm⟩, rfl⟩)

/-- **Unweighted `α = 2` LP equivalence with unreachable fixing**: for an unweighted graph
(`w ≡ 1`), `α = 2`, and `K = adjTerminalPairs G`, every fractional `(AB)` solution `(x, f)`
satisfying `IsABUnreachableFixed` induces a fractional `(PB)` solution `(x, y)` with the identical
`x` variables. -/
theorem isPBFractionalFeasible_of_isABFractionalFeasible_two
    {x : Sym2 V → ℝ} {f : Sym2 V → V → V → ℝ}
    (hab : IsABFractionalFeasible G (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl) 2
      (adjTerminalPairs G) x f)
    (hfix : IsABUnreachableFixed G (fun _ _ ↦ (1 : ℝ)) 2 (adjTerminalPairs G) f) :
    ∃ y : Sym2 V → Finset (Sym2 V) → ℝ,
      IsPBFractionalFeasible G (fun _ _ ↦ (1 : ℝ)) 2 (adjTerminalPairs G) x y := by
  classical
  let w₁ : V → V → ℝ := fun _ _ ↦ 1
  have hk_adj : ∀ k ∈ adjTerminalPairs G, G.Adj k.out.1 k.out.2 := fun k hk ↦ by
    have hk_eq : s(k.out.1, k.out.2) = k := Quot.out_eq k
    rw [mem_adjTerminalPairs, mem_edgeFinset, ← hk_eq, mem_edgeSet] at hk
    exact hk
  have hk_dist1 : ∀ k ∈ adjTerminalPairs G, G.weightedDist w₁ k.out.1 k.out.2 = 1 := fun k hk ↦ by
    have hadj := hk_adj k hk
    rw [weightedDist_const_one_eq_dist hadj.reachable,
      SimpleGraph.dist_eq_one_iff_adj.mpr hadj, Nat.cast_one]
  let N : Sym2 V → Finset V := fun k ↦
    G.neighborFinset k.out.1 ∩ G.neighborFinset k.out.2
  let W : Sym2 V → V → Finset (Sym2 V) := fun k z ↦ {s(k.out.1, z), s(z, k.out.2)}
  have hmem_edge : ∀ k ∈ adjTerminalPairs G,
      ({s(k.out.1, k.out.2)} : Finset (Sym2 V)) ∈ pbPairPaths G w₁ 2 k := fun k hk ↦ by
    rw [pbPairPaths_def, mem_pbPaths_iff]
    refine ⟨⟨Walk.cons (hk_adj k hk) Walk.nil,
      Walk.IsPath.cons Walk.IsPath.nil (by simp [G.ne_of_adj (hk_adj k hk)])⟩, ?_, by simp⟩
    rw [Walk.weight_cons, Walk.weight_nil, add_zero, hk_dist1 k hk]
    norm_num
  have hmem_wedge : ∀ k ∈ adjTerminalPairs G, ∀ z ∈ N k, W k z ∈ pbPairPaths G w₁ 2 k := by
    intro k hk z hz
    rw [Finset.mem_inter, mem_neighborFinset, mem_neighborFinset] at hz
    have hne_uv : k.out.1 ≠ k.out.2 := G.ne_of_adj (hk_adj k hk)
    have hne_uz : k.out.1 ≠ z := G.ne_of_adj hz.1
    have hne_zv : z ≠ k.out.2 := G.ne_of_adj hz.2.symm
    let q : G.Walk k.out.1 k.out.2 := Walk.cons hz.1 (Walk.cons hz.2.symm Walk.nil)
    have hq_path : q.IsPath := Walk.IsPath.mk' (by simp [q, hne_uz, hne_uv, hne_zv])
    rw [pbPairPaths_def, mem_pbPaths_iff]
    refine ⟨⟨q, hq_path⟩, ?_, ?_⟩
    · rw [hk_dist1 k hk]; simp [q, w₁]; norm_num
    · simp [q, W]
  have hW_ne_edge : ∀ k ∈ adjTerminalPairs G, ∀ z ∈ N k,
      W k z ≠ ({s(k.out.1, k.out.2)} : Finset (Sym2 V)) := by
    intro k hk z hz heq
    have hz_v : z ≠ k.out.2 := G.ne_of_adj ((mem_neighborFinset G k.out.2 z).mp
      (Finset.mem_inter.mp hz).2).symm
    have hm : s(k.out.1, z) ∈ ({s(k.out.1, k.out.2)} : Finset (Sym2 V)) :=
      heq ▸ Finset.mem_insert_self _ _
    simp only [Finset.mem_singleton, Sym2.eq_iff] at hm
    rcases hm with ⟨_, hzv⟩ | ⟨huv, _⟩
    · exact hz_v hzv
    · exact G.ne_of_adj (hk_adj k hk) huv
  have hW_inj : ∀ k ∈ adjTerminalPairs G, ∀ z₁ ∈ N k, ∀ z₂ ∈ N k,
      W k z₁ = W k z₂ → z₁ = z₂ := by
    intro k hk z₁ hz₁ z₂ hz₂ heq
    have hm : s(k.out.1, z₁) ∈ W k z₂ := heq ▸ Finset.mem_insert_self _ _
    simp only [W, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hm
    have hz₂_u : k.out.1 ≠ z₂ := G.ne_of_adj ((mem_neighborFinset G k.out.1 z₂).mp
      (Finset.mem_inter.mp hz₂).1)
    have huv : k.out.1 ≠ k.out.2 := G.ne_of_adj (hk_adj k hk)
    rcases hm with (⟨_, rfl⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩)
    · rfl
    · exact absurd h hz₂_u
    · exact absurd h hz₂_u
    · exact absurd h huv
  have h_kirch_z : ∀ k ∈ adjTerminalPairs G, ∀ z ∈ N k, f k z k.out.2 = f k k.out.1 z := by
    intro k hk z hz
    have hzu : z ≠ k.out.1 := G.ne_of_adj ((mem_neighborFinset G k.out.1 z).mp
      (Finset.mem_inter.mp hz).1).symm
    have hzv : z ≠ k.out.2 := G.ne_of_adj ((mem_neighborFinset G k.out.2 z).mp
      (Finset.mem_inter.mp hz).2).symm
    have hk_eq := hab.2.2.1 k hk z
    rw [ite_eq_right hzu, ite_eq_right hzv, sub_self] at hk_eq
    have hv_mem : k.out.2 ∈ G.neighborFinset z :=
      (mem_neighborFinset G z k.out.2).mpr ((mem_neighborFinset G k.out.2 z).mp
        (Finset.mem_inter.mp hz).2).symm
    have hu_mem : k.out.1 ∈ G.neighborFinset z :=
      (mem_neighborFinset G z k.out.1).mpr ((mem_neighborFinset G k.out.1 z).mp
        (Finset.mem_inter.mp hz).1).symm
    have hout : (∑ j ∈ G.neighborFinset z, f k z j) = f k z k.out.2 := by
      refine Finset.sum_eq_single k.out.2 (fun j hj hjv ↦ ?_) (fun h ↦ absurd hv_mem h)
      by_contra hne0
      have hj_adj : G.Adj z j := (mem_neighborFinset G z j).mp hj
      rcases unfixed_arc_cases_two G hfix hk (hk_dist1 k hk) hj_adj hne0 with
        ⟨hzu', _⟩ | ⟨hzu', _⟩ | ⟨_, rfl⟩
      · exact hzu hzu'
      · exact hzu hzu'
      · exact hjv rfl
    have hin : (∑ j ∈ G.neighborFinset z, f k j z) = f k k.out.1 z := by
      refine Finset.sum_eq_single k.out.1 (fun j hj hju ↦ ?_) (fun h ↦ absurd hu_mem h)
      by_contra hne0
      have hj_adj : G.Adj j z := ((mem_neighborFinset G z j).mp hj).symm
      rcases unfixed_arc_cases_two G hfix hk (hk_dist1 k hk) hj_adj hne0 with
        ⟨_, hzv'⟩ | ⟨rfl, _⟩ | ⟨_, hzv'⟩
      · exact hzv hzv'
      · exact hju rfl
      · exact hzv hzv'
    rw [Finset.sum_sub_distrib, hout, hin] at hk_eq
    linarith
  have h_kirch_u : ∀ k ∈ adjTerminalPairs G,
      f k k.out.1 k.out.2 + ∑ z ∈ N k, f k k.out.1 z = 1 := by
    intro k hk
    have huv : k.out.1 ≠ k.out.2 := G.ne_of_adj (hk_adj k hk)
    have hk_eq := hab.2.2.1 k hk k.out.1
    rw [ite_eq_left rfl, ite_eq_right huv, sub_zero] at hk_eq
    have hin0 : (∑ j ∈ G.neighborFinset k.out.1, f k j k.out.1) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      by_contra hne0
      have hj_adj : G.Adj j k.out.1 := ((mem_neighborFinset G k.out.1 j).mp hj).symm
      rcases unfixed_arc_cases_two G hfix hk (hk_dist1 k hk) hj_adj hne0 with
        ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
      · exact huv h
      · exact G.loopless.irrefl k.out.1 ((mem_neighborFinset G k.out.1 k.out.1).mp
          (Finset.mem_inter.mp h).1)
      · exact huv h
    have hv_not_N : k.out.2 ∉ N k := fun h ↦
      G.loopless.irrefl k.out.2 ((mem_neighborFinset G k.out.2 k.out.2).mp
        (Finset.mem_inter.mp h).2)
    have hv_mem : k.out.2 ∈ G.neighborFinset k.out.1 :=
      (mem_neighborFinset G k.out.1 k.out.2).mpr (hk_adj k hk)
    have hout : (∑ j ∈ G.neighborFinset k.out.1, f k k.out.1 j) =
        f k k.out.1 k.out.2 + ∑ z ∈ N k, f k k.out.1 z := by
      have hdisj : insert k.out.2 (N k) ⊆ G.neighborFinset k.out.1 :=
        Finset.insert_subset_iff.mpr ⟨hv_mem, Finset.inter_subset_left⟩
      rw [← Finset.sum_subset hdisj, Finset.sum_insert hv_not_N]
      intro j hj hnot
      by_contra hne0
      have hj_adj : G.Adj k.out.1 j := (mem_neighborFinset G k.out.1 j).mp hj
      rcases unfixed_arc_cases_two G hfix hk (hk_dist1 k hk) hj_adj hne0 with
        ⟨_, rfl⟩ | ⟨_, hjN⟩ | ⟨huN, _⟩
      · exact hnot (Finset.mem_insert_self _ _)
      · exact hnot (Finset.mem_insert_of_mem hjN)
      · exact G.loopless.irrefl k.out.1 ((mem_neighborFinset G k.out.1 k.out.1).mp
          (Finset.mem_inter.mp huN).1)
    rw [Finset.sum_sub_distrib, hout, hin0, sub_zero] at hk_eq
    exact hk_eq
  let y : Sym2 V → Finset (Sym2 V) → ℝ := fun k P ↦
    (if P = {s(k.out.1, k.out.2)} then f k k.out.1 k.out.2 else 0) +
      ∑ z ∈ N k, if P = W k z then f k k.out.1 z else 0
  have hy_nonneg : ∀ k ∈ adjTerminalPairs G, ∀ P, 0 ≤ y k P := fun k hk P ↦ by
    refine add_nonneg ?_ (Finset.sum_nonneg fun z hz ↦ ?_)
    · split_ifs
      · exact (hab.2.1 k hk _ _ (hk_adj k hk)).1
      · exact le_rfl
    · split_ifs
      · exact (hab.2.1 k hk _ _ ((mem_neighborFinset G k.out.1 z).mp
          (Finset.mem_inter.mp hz).1)).1
      · exact le_rfl
  refine ⟨y, hab.1, ?_, ?_, ?_⟩
  · intro k hk P _
    refine ⟨hy_nonneg k hk P, ?_⟩
    by_cases hP0 : P = {s(k.out.1, k.out.2)}
    · have hzero : ∑ z ∈ N k, (if P = W k z then f k k.out.1 z else 0) = 0 :=
        Finset.sum_eq_zero fun z hz ↦
          ite_eq_right (fun h ↦ hW_ne_edge k hk z hz (hP0 ▸ h).symm)
      dsimp only [y]
      rw [ite_eq_left hP0, hzero, add_zero]
      exact (hab.2.1 k hk _ _ (hk_adj k hk)).2
    · by_cases hex : ∃ z₀ ∈ N k, P = W k z₀
      · obtain ⟨z₀, hz₀, rfl⟩ := hex
        have hsum_z : (∑ z ∈ N k, if W k z₀ = W k z then f k k.out.1 z else 0) =
            f k k.out.1 z₀ := by
          rw [Finset.sum_eq_single z₀]
          · simp
          · intro z hz hne; rw [ite_eq_right fun h ↦ hne (hW_inj k hk z₀ hz₀ z hz h).symm]
          · intro h; exact absurd hz₀ h
        dsimp only [y]
        rw [ite_eq_right hP0, zero_add, hsum_z]
        exact (hab.2.1 k hk _ _ ((mem_neighborFinset G k.out.1 z₀).mp
          (Finset.mem_inter.mp hz₀).1)).2
      · push Not at hex
        have hzero : ∑ z ∈ N k, (if P = W k z then f k k.out.1 z else 0) = 0 :=
          Finset.sum_eq_zero fun z hz ↦ ite_eq_right (hex z hz)
        dsimp only [y]
        rw [ite_eq_right hP0, hzero, add_zero]
        exact zero_le_one
  · intro k hk
    have hsub : insert {s(k.out.1, k.out.2)} ((N k).image (W k)) ⊆ pbPairPaths G w₁ 2 k := by
      rw [Finset.insert_subset_iff, Finset.image_subset_iff]
      exact ⟨hmem_edge k hk, fun z hz ↦ hmem_wedge k hk z hz⟩
    have hnot_mem : ({s(k.out.1, k.out.2)} : Finset (Sym2 V)) ∉ (N k).image (W k) := by
      rw [Finset.mem_image]
      rintro ⟨z, hz, heq⟩
      exact hW_ne_edge k hk z hz heq
    have hsum_edge : y k {s(k.out.1, k.out.2)} = f k k.out.1 k.out.2 := by
      dsimp only [y]
      rw [ite_eq_left rfl]
      have hzero : ∑ z ∈ N k, (if ({s(k.out.1, k.out.2)} : Finset (Sym2 V)) = W k z
          then f k k.out.1 z else 0) = 0 :=
        Finset.sum_eq_zero fun z hz ↦ ite_eq_right (hW_ne_edge k hk z hz).symm
      rw [hzero, add_zero]
    have hsum_wedge : ∀ z ∈ N k, y k (W k z) = f k k.out.1 z := fun z₀ hz₀ ↦ by
      dsimp only [y]
      rw [ite_eq_right (hW_ne_edge k hk z₀ hz₀), zero_add, Finset.sum_eq_single z₀]
      · simp
      · intro z hz hne; rw [ite_eq_right fun h ↦ hne (hW_inj k hk z₀ hz₀ z hz h).symm]
      · intro h; exact absurd hz₀ h
    have hsum_img : (∑ P ∈ (N k).image (W k), y k P) = ∑ z ∈ N k, f k k.out.1 z := by
      rw [Finset.sum_image fun z₁ hz₁ z₂ hz₂ h ↦ hW_inj k hk z₁ hz₁ z₂ hz₂ h]
      exact Finset.sum_congr rfl fun z hz ↦ hsum_wedge z hz
    calc (1 : ℝ) = f k k.out.1 k.out.2 + ∑ z ∈ N k, f k k.out.1 z := (h_kirch_u k hk).symm
      _ = ∑ P ∈ insert {s(k.out.1, k.out.2)} ((N k).image (W k)), y k P := by
          rw [Finset.sum_insert hnot_mem, hsum_edge, hsum_img]
      _ ≤ ∑ P ∈ pbPairPaths G w₁ 2 k, y k P :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun P _ _ ↦ hy_nonneg k hk P
  · intro k hk e he
    let F : Finset (Finset (Sym2 V)) := (pbPairPaths G w₁ 2 k).filter (fun P ↦ e ∈ P)
    have hF_split : (∑ P ∈ F, y k P) =
        (if ({s(k.out.1, k.out.2)} : Finset (Sym2 V)) ∈ F then f k k.out.1 k.out.2 else 0) +
        ∑ z ∈ N k, if W k z ∈ F then f k k.out.1 z else 0 := by
      dsimp only [y]
      rw [Finset.sum_add_distrib, Finset.sum_comm]
      congr 1
      · by_cases hmem : ({s(k.out.1, k.out.2)} : Finset (Sym2 V)) ∈ F
        · rw [ite_eq_left hmem, Finset.sum_eq_single {s(k.out.1, k.out.2)}]
          · simp
          · intro P _ hne; exact ite_eq_right hne
          · intro h; exact absurd hmem h
        · rw [ite_eq_right hmem]
          exact Finset.sum_eq_zero fun P hP ↦ ite_eq_right fun heq ↦ hmem (by rw [← heq]; exact hP)
      · refine Finset.sum_congr rfl fun z _ ↦ ?_
        by_cases hmem : W k z ∈ F
        · rw [ite_eq_left hmem, Finset.sum_eq_single (W k z)]
          · simp
          · intro P _ hne; exact ite_eq_right hne
          · intro h; exact absurd hmem h
        · rw [ite_eq_right hmem]
          exact Finset.sum_eq_zero fun P hP ↦ ite_eq_right fun heq ↦ hmem (by rw [← heq]; exact hP)
    rw [hF_split]
    have hux_nonneg : ∀ a b, G.Adj a b → 0 ≤ f k a b := fun a b hadj ↦
      (hab.2.1 k hk a b hadj).1
    have huv_ne : k.out.1 ≠ k.out.2 := G.ne_of_adj (hk_adj k hk)
    by_cases he_uv : e = s(k.out.1, k.out.2)
    · subst he_uv
      have hzero : ∑ z ∈ N k, (if W k z ∈ F then f k k.out.1 z else 0) = 0 := by
        refine Finset.sum_eq_zero fun z hz ↦ ite_eq_right fun hmem ↦ ?_
        have heW : s(k.out.1, k.out.2) ∈ W k z := (Finset.mem_filter.mp hmem).2
        simp only [W, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at heW
        have hzu : z ≠ k.out.1 := G.ne_of_adj ((mem_neighborFinset G k.out.1 z).mp
          (Finset.mem_inter.mp hz).1).symm
        have hzv : z ≠ k.out.2 := G.ne_of_adj ((mem_neighborFinset G k.out.2 z).mp
          (Finset.mem_inter.mp hz).2).symm
        rcases heW with (⟨_, h⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩)
        · exact hzv h.symm
        · exact hzu h.symm
        · exact hzu h.symm
        · exact huv_ne h
      rw [hzero, add_zero]
      have hle_f : (if ({s(k.out.1, k.out.2)} : Finset (Sym2 V)) ∈ F then
          f k k.out.1 k.out.2 else 0) ≤ f k k.out.1 k.out.2 := by
        split_ifs
        · exact le_rfl
        · exact hux_nonneg _ _ (hk_adj k hk)
      have hcap := hab.2.2.2.1 k hk k.out.1 k.out.2 (hk_adj k hk)
      have hfvu := hux_nonneg _ _ (hk_adj k hk).symm
      linarith
    · have hfirst0 : ({s(k.out.1, k.out.2)} : Finset (Sym2 V)) ∉ F := fun hmem ↦
        he_uv (Finset.mem_singleton.mp (Finset.mem_filter.mp hmem).2)
      rw [ite_eq_right hfirst0, zero_add]
      by_cases hex_u : ∃ z₀ ∈ N k, e = s(k.out.1, z₀)
      · obtain ⟨z₀, hz₀, rfl⟩ := hex_u
        have hsum_le : (∑ z ∈ N k, if W k z ∈ F then f k k.out.1 z else 0) ≤
            f k k.out.1 z₀ := by
          rw [← Finset.add_sum_erase (N k) _ hz₀]
          have hrest0 : ∑ z ∈ (N k).erase z₀,
              (if W k z ∈ F then f k k.out.1 z else 0) = 0 := by
            refine Finset.sum_eq_zero fun z hz ↦ ite_eq_right fun hmem ↦ ?_
            obtain ⟨hz_ne, hz_N⟩ := Finset.mem_erase.mp hz
            have heW : s(k.out.1, z₀) ∈ W k z := (Finset.mem_filter.mp hmem).2
            simp only [W, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at heW
            have hz_u : k.out.1 ≠ z := G.ne_of_adj ((mem_neighborFinset G k.out.1 z).mp
              (Finset.mem_inter.mp hz_N).1)
            rcases heW with (⟨_, rfl⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩)
            · exact hz_ne rfl
            · exact hz_u h
            · exact hz_u h
            · exact huv_ne h
          rw [hrest0, add_zero]
          split_ifs
          · exact le_rfl
          · exact hux_nonneg _ _ ((mem_neighborFinset G k.out.1 z₀).mp
              (Finset.mem_inter.mp hz₀).1)
        have hcap := hab.2.2.2.1 k hk k.out.1 z₀ ((mem_neighborFinset G k.out.1 z₀).mp
          (Finset.mem_inter.mp hz₀).1)
        have hfzu := hux_nonneg _ _ ((mem_neighborFinset G k.out.1 z₀).mp
          (Finset.mem_inter.mp hz₀).1).symm
        linarith
      · by_cases hex_v : ∃ z₀ ∈ N k, e = s(z₀, k.out.2)
        · obtain ⟨z₀, hz₀, rfl⟩ := hex_v
          have hsum_le : (∑ z ∈ N k, if W k z ∈ F then f k k.out.1 z else 0) ≤
              f k k.out.1 z₀ := by
            rw [← Finset.add_sum_erase (N k) _ hz₀]
            have hrest0 : ∑ z ∈ (N k).erase z₀,
                (if W k z ∈ F then f k k.out.1 z else 0) = 0 := by
              refine Finset.sum_eq_zero fun z hz ↦ ite_eq_right fun hmem ↦ ?_
              obtain ⟨hz_ne, hz_N⟩ := Finset.mem_erase.mp hz
              have heW : s(z₀, k.out.2) ∈ W k z := (Finset.mem_filter.mp hmem).2
              simp only [W, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at heW
              have hz₀_u : z₀ ≠ k.out.1 := G.ne_of_adj ((mem_neighborFinset G k.out.1 z₀).mp
                (Finset.mem_inter.mp hz₀).1).symm
              have hz_v : z ≠ k.out.2 := G.ne_of_adj ((mem_neighborFinset G k.out.2 z).mp
                (Finset.mem_inter.mp hz_N).2).symm
              rcases heW with (⟨h, _⟩ | ⟨_, h⟩) | (⟨rfl, _⟩ | ⟨_, h⟩)
              · exact hz₀_u h
              · exact huv_ne h.symm
              · exact hz_ne rfl
              · exact hz_v h.symm
            rw [hrest0, add_zero]
            split_ifs
            · exact le_rfl
            · exact hux_nonneg _ _ ((mem_neighborFinset G k.out.1 z₀).mp
                (Finset.mem_inter.mp hz₀).1)
          have hzv_adj : G.Adj z₀ k.out.2 := ((mem_neighborFinset G k.out.2 z₀).mp
            (Finset.mem_inter.mp hz₀).2).symm
          have hcap := hab.2.2.2.1 k hk z₀ k.out.2 hzv_adj
          have hfvz := hux_nonneg _ _ hzv_adj.symm
          have heq_kirch := h_kirch_z k hk z₀ hz₀
          linarith
        · push Not at hex_u hex_v
          have hzero : ∑ z ∈ N k, (if W k z ∈ F then f k k.out.1 z else 0) = 0 := by
            refine Finset.sum_eq_zero fun z hz ↦ ite_eq_right fun hmem ↦ ?_
            have heW : e ∈ W k z := (Finset.mem_filter.mp hmem).2
            simp only [W, Finset.mem_insert, Finset.mem_singleton] at heW
            rcases heW with h | h
            · exact hex_u z hz h
            · exact hex_v z hz h
          rw [hzero]
          exact (hab.1 e he).1

/-- **Unweighted `α = 2` LP-relaxation equivalence under unreachable fixing**: for an unweighted
graph (`w ≡ 1`), `α = 2`, and `K = adjTerminalPairs G`, the LP relaxation optimal objective of
`(AB)` with `IsABUnreachableFixed` equals that of `(PB)`. -/
theorem ab_fixed_opt_eq_pb_opt_two :
    sInf {c : ℝ | ∃ x f,
      IsABFractionalFeasible G (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl) 2
        (adjTerminalPairs G) x f ∧
      IsABUnreachableFixed G (fun _ _ ↦ (1 : ℝ)) 2 (adjTerminalPairs G) f ∧
      pbObjective G (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl) x = c} =
    sInf {c : ℝ | ∃ x y,
      IsPBFractionalFeasible G (fun _ _ ↦ (1 : ℝ)) 2 (adjTerminalPairs G) x y ∧
      pbObjective G (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl) x = c} := by
  let w₁ : V → V → ℝ := fun _ _ ↦ 1
  have hw₁ : G.IsPosEdgeWeight w₁ := isPosEdgeWeight_const G zero_lt_one
  obtain ⟨_, x₀, y₀, _, hrmp₀, _⟩ :=
    kSP1Init_feasible G hw₁ (by norm_num : (1 : ℝ) ≤ 2)
      (fun _ hk ↦ reachable_of_mem_adjTerminalPairs G hk)
  have hpb_ne : ∃ x y, IsPBFractionalFeasible G w₁ 2 (adjTerminalPairs G) x y :=
    ⟨x₀, fun k P ↦ if P ∈ _ then y₀ k P else 0, isPBFractionalFeasible_extendRMPY G hrmp₀.1⟩
  have hle := abObjective_inf_le_pbObjective_inf G hw₁ hpb_ne
  obtain ⟨x_init, y_init, hpb_init⟩ := hpb_ne
  obtain ⟨f_init, hab_init, hfix_init⟩ :=
    isABFractionalFeasible_of_isPBFractionalFeasible G hw₁ hpb_init
  have hpb_bdd : BddBelow {c : ℝ | ∃ x y,
      IsPBFractionalFeasible G w₁ 2 (adjTerminalPairs G) x y ∧
      pbObjective G w₁ hw₁.symm x = c} := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, y, hfeas, rfl⟩
    rw [pbObjective_def]
    refine Finset.sum_nonneg fun e he ↦ mul_nonneg ?_ (hfeas.1 e he).1
    induction e using Sym2.ind with
    | _ a b => simp [w₁]
  have hge : sInf {c : ℝ | ∃ x y,
      IsPBFractionalFeasible G w₁ 2 (adjTerminalPairs G) x y ∧
      pbObjective G w₁ hw₁.symm x = c} ≤
      sInf {c : ℝ | ∃ x f,
        IsABFractionalFeasible G w₁ hw₁.symm 2 (adjTerminalPairs G) x f ∧
        IsABUnreachableFixed G w₁ 2 (adjTerminalPairs G) f ∧
        pbObjective G w₁ hw₁.symm x = c} := by
    refine le_csInf ⟨_, x_init, f_init, hab_init, hfix_init, rfl⟩ ?_
    rintro _ ⟨x, f, hab, hfix, rfl⟩
    obtain ⟨y, hy⟩ := isPBFractionalFeasible_of_isABFractionalFeasible_two G hab hfix
    exact csInf_le hpb_bdd ⟨x, y, hy, rfl⟩
  exact le_antisymm hle hge

/-- **Mandatory variable fixing constraint** for `(AB)`: for every `k ∈ K` and every directed arc
`(i, j)` that is mandatory for `k` at stretch `α`, both `f k i j = 1` and `x s(i, j) = 1` hold. -/
def IsABMandatoryFixed {V₀ : Type*} (G₀ : SimpleGraph V₀) (w : V₀ → V₀ → ℝ) (α : ℝ)
    (K : Finset (Sym2 V₀)) (x : Sym2 V₀ → ℝ) (f : Sym2 V₀ → V₀ → V₀ → ℝ) : Prop :=
  ∀ k ∈ K, ∀ i j : V₀, IsABMandatoryEdgeDir G₀ w α k i j → f k i j = 1 ∧ x s(i, j) = 1

/-- Definitional expansion of `IsABMandatoryFixed`. -/
lemma isABMandatoryFixed_def {V₀ : Type*} (G₀ : SimpleGraph V₀) (w : V₀ → V₀ → ℝ) (α : ℝ)
    (K : Finset (Sym2 V₀)) (x : Sym2 V₀ → ℝ) (f : Sym2 V₀ → V₀ → V₀ → ℝ) :
    IsABMandatoryFixed G₀ w α K x f =
      (∀ k ∈ K, ∀ i j : V₀, IsABMandatoryEdgeDir G₀ w α k i j → f k i j = 1 ∧ x s(i, j) = 1) :=
  rfl

/-- Logical characterization of `IsABMandatoryFixed`. -/
@[simp, grind =]
lemma isABMandatoryFixed_iff {V₀ : Type*} (G₀ : SimpleGraph V₀) (w : V₀ → V₀ → ℝ) (α : ℝ)
    (K : Finset (Sym2 V₀)) (x : Sym2 V₀ → ℝ) (f : Sym2 V₀ → V₀ → V₀ → ℝ) :
    IsABMandatoryFixed G₀ w α K x f ↔
      ∀ k ∈ K, ∀ i j : V₀, IsABMandatoryEdgeDir G₀ w α k i j → f k i j = 1 ∧ x s(i, j) = 1 :=
  Iff.rfl

/-- Every integral feasible `(AB)` solution automatically satisfies `IsABMandatoryFixed`. -/
theorem isABMandatoryFixed_of_isABIntegralFeasible
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {α : ℝ} {K : Finset (Sym2 V)}
    {x : Sym2 V → ℝ} {f : Sym2 V → V → V → ℝ}
    (hfeas : IsABIntegralFeasible G w hw.symm α K x f) :
    IsABMandatoryFixed G w α K x f :=
  fun _ hk _ _ hmand ↦ ab_mandatory_var_fixing G hw hfeas hk hmand

/-- **Metrication invariance of `(AB)`**: for positive symmetric edge weights and `1 ≤ α`,
removing non-metric edges (`G.metricize w`) preserves the optimal integer objective value of
`(AB)`. -/
theorem ab_opt_metricize_eq
    {w : V → V → ℝ} [DecidableRel (G.metricize w).Adj]
    (hw : G.IsPosEdgeWeight w) {α : ℝ} (hα : 1 ≤ α) :
    sInf {c : ℝ | ∃ (x : Sym2 V → ℝ) (f : Sym2 V → V → V → ℝ),
      IsABIntegralFeasible (G.metricize w) w hw.symm α (adjTerminalPairs (G.metricize w)) x f ∧
        pbObjective (G.metricize w) w hw.symm x = c} =
    sInf {c : ℝ | ∃ (x : Sym2 V → ℝ) (f : Sym2 V → V → V → ℝ),
      IsABIntegralFeasible G w hw.symm α (adjTerminalPairs G) x f ∧
        pbObjective G w hw.symm x = c} := by
  have hwM : (G.metricize w).IsPosEdgeWeight w :=
    ⟨fun _ _ h ↦ hw.pos (G.metricize_le w h), hw.symm⟩
  obtain ⟨H₀, hH₀⟩ := exists_isMinWeightSpanner G hw.symm (fun _ _ h ↦ hw.nonneg h) hα
  have hH₀M : (G.metricize w).IsMinWeightSpanner w hw.symm α H₀ :=
    (isMinWeightSpanner_metricize_iff hw hα).mpr hH₀
  rw [ab_opt_eq_totalEdgeWeight_of_isMinWeightSpanner (G.metricize w) hwM hα hH₀M,
    ab_opt_eq_totalEdgeWeight_of_isMinWeightSpanner G hw hα hH₀]

/-- **Path-to-arc projection with both unreachable and mandatory variable fixing**: every
fractional `(PB)` solution `(x, y)` induces a fractional `(AB)` solution `(x, f)` with identical
`x` variables satisfying both `IsABUnreachableFixed` and `IsABMandatoryFixed`. -/
theorem isABFractionalFeasible_with_fixing_of_isPBFractionalFeasible
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {α : ℝ} {K : Finset (Sym2 V)}
    {x : Sym2 V → ℝ} {y : Sym2 V → Finset (Sym2 V) → ℝ}
    (hpb : IsPBFractionalFeasible G w α K x y) :
    ∃ f : Sym2 V → V → V → ℝ,
      IsABFractionalFeasible G w hw.symm α K x f ∧
      IsABUnreachableFixed G w α K f ∧
      IsABMandatoryFixed G w α K x f := by
  classical
  have hS_pos : ∀ k ∈ K, 0 < ∑ Q ∈ pbPairPaths G w α k, y k Q := fun k hk ↦
    lt_of_lt_of_le zero_lt_one (hpb.2.2.1 k hk)
  let y' : Sym2 V → Finset (Sym2 V) → ℝ :=
    fun k P ↦ y k P / ∑ Q ∈ pbPairPaths G w α k, y k Q
  have hy'_nonneg : ∀ k ∈ K, ∀ P ∈ pbPairPaths G w α k, 0 ≤ y' k P := fun k hk P hP ↦
    div_nonneg (hpb.2.1 k hk P hP).1 (hS_pos k hk).le
  have hy'_sum : ∀ k ∈ K, ∑ P ∈ pbPairPaths G w α k, y' k P = 1 := fun k hk ↦ by
    dsimp only [y']
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← div_eq_mul_inv]
    exact div_self (hS_pos k hk).ne'
  have hy'_le_y : ∀ k ∈ K, ∀ P ∈ pbPairPaths G w α k, y' k P ≤ y k P := fun k hk P hP ↦
    div_le_self (hpb.2.1 k hk P hP).1 (hpb.2.2.1 k hk)
  let pathOf : ∀ k (P : Finset (Sym2 V)), P ∈ pbPairPaths G w α k → G.Path k.out.1 k.out.2 :=
    fun k P hP ↦ Classical.choose ((mem_pbPaths_iff G w α k.out.1 k.out.2 P).mp hP)
  have hpathOf_wt : ∀ k P (hP : P ∈ pbPairPaths G w α k),
      (pathOf k P hP).val.weight w ≤ α * G.weightedDist w k.out.1 k.out.2 :=
    fun k P hP ↦ (Classical.choose_spec ((mem_pbPaths_iff G w α k.out.1 k.out.2 P).mp hP)).1
  have hpathOf_edges : ∀ k P (hP : P ∈ pbPairPaths G w α k),
      (pathOf k P hP).val.edges.toFinset = P :=
    fun k P hP ↦ (Classical.choose_spec ((mem_pbPaths_iff G w α k.out.1 k.out.2 P).mp hP)).2
  let ps : ∀ k : Sym2 V, Fin (pbPairPaths G w α k).card → G.Path k.out.1 k.out.2 :=
    fun k t ↦
      let P := (pbPairPaths G w α k).equivFin.symm t
      pathOf k P.1 P.2
  let μ : ∀ k : Sym2 V, Fin (pbPairPaths G w α k).card → ℝ :=
    fun k t ↦ y' k ((pbPairPaths G w α k).equivFin.symm t).1
  have hμ_sum : ∀ k ∈ K, ∑ t, μ k t = 1 := fun k hk ↦ by
    dsimp only [μ]
    rw [((pbPairPaths G w α k).equivFin.symm).sum_comp (fun P ↦ y' k P.1),
      Finset.sum_coe_sort (pbPairPaths G w α k) (y' k)]
    exact hy'_sum k hk
  refine ⟨fun k i j ↦ ∑ t, μ k t * walkArcIndicator (ps k t).val i j,
    isABFractionalFeasible_of_commodityFlows G hpb.1 fun k hk ↦ ?_,
    fun k hk ↦ isABCommodityUnreachableFixed_convexCombPaths (μ k) (ps k) fun t i j hdir ↦ ?_,
    fun k hk i j hmand ↦ ?_⟩
  · refine isABCommodityFlow_convexCombPaths G hw.symm (μ k) (ps k)
      (fun t ↦ hy'_nonneg k hk _ ((pbPairPaths G w α k).equivFin.symm t).2)
      (hμ_sum k hk) ?_ ?_
    · calc (∑ t, μ k t * (ps k t).val.weight w)
          ≤ ∑ t, μ k t * (α * G.weightedDist w k.out.1 k.out.2) :=
            Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left
              (hpathOf_wt k _ ((pbPairPaths G w α k).equivFin.symm t).2)
              (hy'_nonneg k hk _ ((pbPairPaths G w α k).equivFin.symm t).2)
        _ = (∑ t, μ k t) * (α * G.weightedDist w k.out.1 k.out.2) := (Finset.sum_mul _ _ _).symm
        _ = α * G.weightedDist w k.out.1 k.out.2 := by rw [hμ_sum k hk, one_mul]
    · intro e he
      calc (∑ t ∈ Finset.univ.filter (fun t ↦ e ∈ (ps k t).val.edges), μ k t)
          = ∑ t, if e ∈ (ps k t).val.edges then μ k t else 0 := Finset.sum_filter _ _
        _ = ∑ P : ↥(pbPairPaths G w α k),
              if e ∈ (pathOf k P.1 P.2).val.edges then y' k P.1 else 0 := by
            dsimp only [ps, μ]
            exact ((pbPairPaths G w α k).equivFin.symm).sum_comp
              (fun P ↦ if e ∈ (pathOf k P.1 P.2).val.edges then y' k P.1 else 0)
        _ = ∑ P : ↥(pbPairPaths G w α k), if e ∈ P.1 then y' k P.1 else 0 :=
            Finset.sum_congr rfl fun P _ ↦ by
              have hed : e ∈ (pathOf k P.1 P.2).val.edges ↔ e ∈ P.1 :=
                List.mem_toFinset.symm.trans
                  (Iff.of_eq (congrArg (e ∈ ·) (hpathOf_edges k P.1 P.2)))
              simp [hed]
        _ = ∑ P ∈ (pbPairPaths G w α k).filter (fun P ↦ e ∈ P), y' k P := by
            rw [Finset.sum_coe_sort (pbPairPaths G w α k)
              (fun P ↦ if e ∈ P then y' k P else 0), ← Finset.sum_filter]
        _ ≤ ∑ P ∈ (pbPairPaths G w α k).filter (fun P ↦ e ∈ P), y k P :=
            Finset.sum_le_sum fun P hP ↦ hy'_le_y k hk P (Finset.mem_filter.mp hP).1
        _ ≤ x e := hpb.2.2.2 k hk e he
  · exact (weightedDist_add_weight_add_weightedDist_le_of_dirEdgeInWalk
      (fun _ _ h ↦ hw.nonneg h) (ps k t).val hdir).trans
      (hpathOf_wt k _ ((pbPairPaths G w α k).equivFin.symm t).2)
  · rw [isABMandatoryEdgeDir_def] at hmand
    have hall_dir : ∀ t, dirEdgeInWalk i j (ps k t).val :=
      fun t ↦ hmand.2 (ps k t) (hpathOf_wt k _ ((pbPairPaths G w α k).equivFin.symm t).2)
    have hf1 : (∑ t, μ k t * walkArcIndicator (ps k t).val i j) = 1 := by
      have h1 : ∀ t ∈ (Finset.univ : Finset (Fin (pbPairPaths G w α k).card)),
          μ k t * walkArcIndicator (ps k t).val i j = μ k t :=
        fun t _ ↦ by rw [walkArcIndicator_of_pos (hall_dir t), mul_one]
      rw [Finset.sum_congr rfl h1, hμ_sum k hk]
    have heG : s(i, j) ∈ G.edgeFinset := mem_edgeFinset.mpr hmand.1
    have hfilt : (pbPairPaths G w α k).filter (fun P ↦ s(i, j) ∈ P) = pbPairPaths G w α k := by
      ext P
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hP
      rw [← hpathOf_edges k P hP, List.mem_toFinset]
      exact dirEdgeInWalk_mem_edges (hmand.2 (pathOf k P hP) (hpathOf_wt k P hP))
    have hx_ge : 1 ≤ x s(i, j) := by
      have hxy := hpb.2.2.2 k hk s(i, j) heG
      rw [hfilt] at hxy
      exact (hpb.2.2.1 k hk).trans hxy
    exact ⟨hf1, le_antisymm (hpb.1 s(i, j) heG).2 hx_ge⟩

/-- The LP relaxation optimal objective of `(AB)` with both unreachable and mandatory variable
fixing is at most that of `(PB)`, whenever `(PB)` has at least one feasible fractional solution. -/
theorem ab_both_fixed_opt_le_pb_opt
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {α : ℝ} {K : Finset (Sym2 V)}
    (hne : ∃ x y, IsPBFractionalFeasible G w α K x y) :
    sInf {c : ℝ | ∃ x f, IsABFractionalFeasible G w hw.symm α K x f ∧
        IsABUnreachableFixed G w α K f ∧ IsABMandatoryFixed G w α K x f ∧
        pbObjective G w hw.symm x = c} ≤
      sInf {c : ℝ | ∃ x y, IsPBFractionalFeasible G w α K x y ∧
        pbObjective G w hw.symm x = c} := by
  have hbdd : BddBelow {c : ℝ | ∃ x f, IsABFractionalFeasible G w hw.symm α K x f ∧
      IsABUnreachableFixed G w α K f ∧ IsABMandatoryFixed G w α K x f ∧
      pbObjective G w hw.symm x = c} := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, f, hfeas, _, _, rfl⟩
    rw [pbObjective_def]
    refine Finset.sum_nonneg fun e he ↦ ?_
    have hw0 : 0 ≤ Sym2.lift ⟨w, hw.symm⟩ e := by
      induction e using Sym2.ind with
      | _ a b => rw [mem_edgeFinset, mem_edgeSet] at he; exact hw.nonneg he
    exact mul_nonneg hw0 (hfeas.1 e he).1
  obtain ⟨x₀, y₀, hpb₀⟩ := hne
  refine le_csInf ⟨pbObjective G w hw.symm x₀, x₀, y₀, hpb₀, rfl⟩ ?_
  rintro _ ⟨x, y, hpb, rfl⟩
  obtain ⟨f, hab, hfix, hmand⟩ :=
    isABFractionalFeasible_with_fixing_of_isPBFractionalFeasible G hw hpb
  exact csInf_le hbdd ⟨x, f, hab, hfix, hmand, rfl⟩

end PolyhedralComparison

end Papers.arxiv_2406_19164
