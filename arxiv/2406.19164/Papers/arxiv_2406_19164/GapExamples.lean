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

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Papers.arxiv_2406_19164.SubdividedK5

import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Polyhedral Gap Graph Witnesses and Source Discrepancy Counterexamples

Concrete graph constructions and verified counterexamples accompanying Section 2 and Section 4
of `paper.tex` (`arXiv:2406.19164v1`) under standard Lean axioms:

1. **Dual `(PB-D)` counterexample on `K_2`** (`pb_dual_literal_violates_weak_duality`):
   under the literally printed dual constraint `\sum_{e \in P} \pi^{uv}_e \le \sigma_{uv}`
   (`paper.tex:258`) and reduced cost `\sigma_{uv} - \sum_{e \in P} \pi^{uv}_e`
   (`paper.tex:265`), weak LP duality fails on `completeGraph (Fin 2)` (`w ≡ 1, α = 1`).
2. **`C_4` witness at `α = 2`** (`c4_ab_unfixed_feasible_two`, `c4_pbPairPaths_singleton`,
   `c4_pb_opt_eq_four_ne_three`):
   without unreachable variable fixing, `(AB)` attains objective `2` via `x_e = 1/2` for any
   `K ⊆ allTerminalPairs (Fin 4)`, while `(PB)` forces `x_e = 1` on all four edges (`opt = 4 ≠ 3`
   for any reachable terminal set `K ⊇ adjTerminalPairs (cycleGraph 4)`, correcting
   `paper.tex:406`).
3. **Subdivided `K_5` (`subdividedK5 : SimpleGraph (Fin 10)`) unfixed witness vs fixed
   infeasibility**: reusing `subdividedK5` from `SubdividedK5`,
   `subdividedK5_paper_assignment_unfixed_feasible_five` proves that `x_C = 1/2, x_chord = 0` is
   fractionally feasible for unfixed `(AB)` at `α = 5` with objective `5`, whereas
   `subdividedK5_exists_unreachable_cycle_arc` and
   `subdividedK5_paper_assignment_infeasible_under_fixing` exhibit an unreachable cycle arc
   `{4, 8}` for pair `{0, 5}` (distance sum `6 > 5`) and prove infeasibility under
   `IsABUnreachableFixed` (correcting `paper.tex:413-414`).

## Source correspondence

Formalizes `paper.tex:258, 265, 406, 411-414` (`arXiv:2406.19164v1`).

## Formalization Notes

Documents all three compiled-source discrepancies via Lean counterexamples; see
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2406_19164

open SimpleGraph

/-! ### Shared constant-unit walk weight helper -/

private lemma walk_const_one_weight {V₀ : Type*} {G : SimpleGraph V₀} :
    ∀ {a b : V₀} (q : G.Walk a b), q.weight (fun _ _ ↦ (1 : ℝ)) = (q.length : ℝ)
  | _, _, .nil => by simp
  | _, _, .cons _ q => by simp [Walk.weight_cons, walk_const_one_weight q]; ring

/-! ### Counterexample 1: literally printed `(PB-D)` inequality violates weak duality on `K_2` -/

section K2DualCounterexample

/-- Under the literally printed `(PB-D)` dual inequality and reduced cost expression, weak LP
duality fails on the two-vertex complete graph with unit weights and stretch `1`: primal `(PB)`
has objective `1`, whereas `(σ, π) = (2, 0)` satisfies the reversed dual inequalities with dual
objective `2 > 1` and strictly positive reduced cost `2 > 0`. -/
theorem pb_dual_literal_violates_weak_duality :
    let G := completeGraph (Fin 2)
    let w₁ : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
    let K := adjTerminalPairs G
    ∃ (x : Sym2 (Fin 2) → ℝ) (y : Sym2 (Fin 2) → Finset (Sym2 (Fin 2)) → ℝ)
      (σ : Sym2 (Fin 2) → ℝ) (π : Sym2 (Fin 2) → Sym2 (Fin 2) → ℝ),
      IsPBFractionalFeasible G w₁ 1 K x y ∧
      (∀ k ∈ K, 0 ≤ σ k) ∧
      (∀ k ∈ K, ∀ e ∈ G.edgeFinset, 0 ≤ π k e) ∧
      (∀ e ∈ G.edgeFinset, (∑ k ∈ K, π k e) ≤ Sym2.lift ⟨w₁, fun _ _ ↦ rfl⟩ e) ∧
      (∀ k ∈ K, ∀ P ∈ pbPairPaths G w₁ 1 k, (∑ e ∈ P, π k e) ≤ σ k) ∧
      pbObjective G w₁ (fun _ _ ↦ rfl) x < pbDualObjective K σ ∧
      ∀ k ∈ K, ∀ P ∈ pbPairPaths G w₁ 1 k, 0 < σ k - ∑ e ∈ P, π k e := by
  classical
  dsimp only
  let G := completeGraph (Fin 2)
  let w₁ : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
  let K := adjTerminalPairs G
  have hw₁ : G.IsPosEdgeWeight w₁ := isPosEdgeWeight_const G zero_lt_one
  have hK_eq : K = {s((0 : Fin 2), 1)} := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [K, mem_adjTerminalPairs, mem_edgeFinset, mem_edgeSet, G, completeGraph,
        Finset.mem_singleton, Sym2.eq_iff]
      fin_cases a <;> fin_cases b <;> decide
  have hspan : G.IsWeightedMultSpanner w₁ 1 G :=
    isWeightedMultSpanner_self G le_rfl (fun _ _ h ↦ hw₁.nonneg h)
  obtain ⟨x, y, hpb_int, hobj⟩ := exists_isPBIntegralFeasible_of_isWeightedMultSpanner G hw₁ hspan
    (fun _ hk ↦ reachable_of_mem_adjTerminalPairs G hk)
  have htotal : G.totalEdgeWeight (Sym2.lift ⟨w₁, fun _ _ ↦ rfl⟩) = 1 := by
    rw [totalEdgeWeight_eq_sum]
    have hE : G.edgeFinset = {s((0 : Fin 2), 1)} := hK_eq
    rw [hE, Finset.sum_singleton, Sym2.lift_mk]
  let σ : Sym2 (Fin 2) → ℝ := fun _ ↦ 2
  let π : Sym2 (Fin 2) → Sym2 (Fin 2) → ℝ := fun _ _ ↦ 0
  refine ⟨x, y, σ, π, hpb_int.1, fun _ _ ↦ by norm_num, fun _ _ _ _ ↦ le_rfl,
    fun e _ ↦ ?_, fun _ _ _ _ ↦ ?_, ?_, ?_⟩
  · induction e using Sym2.ind with
    | _ a b => simp only [π, Finset.sum_const_zero, Sym2.lift_mk]; norm_num [w₁]
  · simp [π, σ]
  · rw [hobj, htotal, pbDualObjective_def]
    have hK_eq' : adjTerminalPairs (completeGraph (Fin 2)) = {s((0 : Fin 2), 1)} := hK_eq
    rw [hK_eq', Finset.sum_singleton]
    norm_num [σ]
  · intro _ _ _ _
    simp [π, σ]

end K2DualCounterexample

/-! ### Counterexample 2: `C_4` at `α = 2` (`(AB)` without fixing `= 2`, `(PB) = 4 ≠ 3`) -/

section C4Counterexample

private lemma c4_edgeFinset_eq :
    (cycleGraph 4).edgeFinset = {s(0, 1), s(1, 2), s(2, 3), s(3, 0)} := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    simp only [mem_edgeFinset, mem_edgeSet, Finset.mem_insert, Finset.mem_singleton,
      cycleGraph_adj]
    fin_cases a <;> fin_cases b <;> decide

private lemma c4_adj_cases {u v : Fin 4} (h : (cycleGraph 4).Adj u v) :
    v = u + 1 ∨ u = v + 1 := by
  revert u v h
  decide

private lemma c4_no_triangle {u z v : Fin 4} (h1 : (cycleGraph 4).Adj u z)
    (h2 : (cycleGraph 4).Adj z v) (h0 : (cycleGraph 4).Adj u v) : False := by
  revert u z v h1 h2 h0
  decide

private lemma c4_preconnected : (cycleGraph 4).Preconnected := fun u v ↦ by
  have h01 : (cycleGraph 4).Adj 0 1 := by decide
  have h12 : (cycleGraph 4).Adj 1 2 := by decide
  have h23 : (cycleGraph 4).Adj 2 3 := by decide
  have h30 : (cycleGraph 4).Adj 3 0 := by decide
  fin_cases u <;> fin_cases v
  · exact Reachable.refl _
  · exact h01.reachable
  · exact h01.reachable.trans h12.reachable
  · exact h30.symm.reachable
  · exact h01.symm.reachable
  · exact Reachable.refl _
  · exact h12.reachable
  · exact h12.reachable.trans h23.reachable
  · exact h12.symm.reachable.trans h01.symm.reachable
  · exact h12.symm.reachable
  · exact Reachable.refl _
  · exact h23.reachable
  · exact h30.reachable
  · exact h23.symm.reachable.trans h12.symm.reachable
  · exact h23.symm.reachable
  · exact Reachable.refl _

private lemma c4_pair_paths_exist {u v : Fin 4} (hne : u ≠ v) :
    ∃ p₁ p₂ : (cycleGraph 4).Path u v,
      p₁.val.length + p₂.val.length = 4 ∧
      Disjoint p₁.val.edges.toFinset p₂.val.edges.toFinset ∧
      ((cycleGraph 4).Adj u v → (cycleGraph 4).weightedDist (fun _ _ ↦ (1 : ℝ)) u v = 1) ∧
      (¬ (cycleGraph 4).Adj u v → (cycleGraph 4).weightedDist (fun _ _ ↦ (1 : ℝ)) u v = 2) := by
  have hreach : (cycleGraph 4).Reachable u v := c4_preconnected u v
  have h12 : ∀ a b : Fin 4, ¬ (cycleGraph 4).Adj a b → a ≠ b → b = a + 2 := by decide
  by_cases hadj : (cycleGraph 4).Adj u v
  · have hd1 : (cycleGraph 4).weightedDist (fun _ _ ↦ (1 : ℝ)) u v = 1 := by
      rw [weightedDist_const_one_eq_dist hreach,
        SimpleGraph.dist_eq_one_iff_adj.mpr hadj, Nat.cast_one]
    let p₁ : (cycleGraph 4).Path u v :=
      ⟨Walk.cons hadj Walk.nil, Walk.IsPath.cons Walk.IsPath.nil (by simp [hne])⟩
    have hcomp : ∃ p₂ : (cycleGraph 4).Path u v,
        p₂.val.length = 3 ∧ s(u, v) ∉ p₂.val.edges := by
      rcases c4_adj_cases hadj with rfl | rfl
      · have h1 : (cycleGraph 4).Adj u (u - 1) := by fin_cases u <;> decide
        have h2 : (cycleGraph 4).Adj (u - 1) (u - 2) := by fin_cases u <;> decide
        have h3 : (cycleGraph 4).Adj (u - 2) (u + 1) := by fin_cases u <;> decide
        let q : (cycleGraph 4).Walk u (u + 1) :=
          Walk.cons h1 (Walk.cons h2 (Walk.cons h3 Walk.nil))
        exact ⟨⟨q, Walk.IsPath.mk' (by fin_cases u <;> simp [q])⟩, rfl,
          by fin_cases u <;> simp [q]⟩
      · have h1 : (cycleGraph 4).Adj (v + 1) (v + 2) := by fin_cases v <;> decide
        have h2 : (cycleGraph 4).Adj (v + 2) (v + 3) := by fin_cases v <;> decide
        have h3 : (cycleGraph 4).Adj (v + 3) v := by fin_cases v <;> decide
        let q : (cycleGraph 4).Walk (v + 1) v :=
          Walk.cons h1 (Walk.cons h2 (Walk.cons h3 Walk.nil))
        exact ⟨⟨q, Walk.IsPath.mk' (by fin_cases v <;> simp [q])⟩, rfl,
          by fin_cases v <;> simp [q]⟩
    obtain ⟨p₂, hp₂_len, hp₂_not⟩ := hcomp
    refine ⟨p₁, p₂, ?_, ?_, fun _ ↦ hd1, fun h ↦ (h hadj).elim⟩
    · change 1 + p₂.val.length = 4; omega
    · rw [Finset.disjoint_left]
      intro e he1 he2
      have heeq : e = s(u, v) := by simpa [p₁] using he1
      rw [heeq, List.mem_toFinset] at he2
      exact hp₂_not he2
  · have hv2 : v = u + 2 := h12 u v hadj hne
    subst hv2
    have h1 : (cycleGraph 4).Adj u (u + 1) := by fin_cases u <;> decide
    have h2 : (cycleGraph 4).Adj (u + 1) (u + 2) := by fin_cases u <;> decide
    have h3 : (cycleGraph 4).Adj u (u + 3) := by fin_cases u <;> decide
    have h4 : (cycleGraph 4).Adj (u + 3) (u + 2) := by fin_cases u <;> decide
    let q₁ : (cycleGraph 4).Walk u (u + 2) := Walk.cons h1 (Walk.cons h2 Walk.nil)
    let q₂ : (cycleGraph 4).Walk u (u + 2) := Walk.cons h3 (Walk.cons h4 Walk.nil)
    have hdisj : Disjoint q₁.edges.toFinset q₂.edges.toFinset := by
      rw [Finset.disjoint_left]; fin_cases u <;> simp [q₁, q₂]
    have hd2 : (cycleGraph 4).weightedDist (fun _ _ ↦ (1 : ℝ)) u (u + 2) = 2 := by
      rw [weightedDist_const_one_eq_dist hreach]
      have hle : (cycleGraph 4).dist u (u + 2) ≤ 2 := by
        simpa [q₁] using (cycleGraph 4).dist_le q₁
      have hne0 : (cycleGraph 4).dist u (u + 2) ≠ 0 :=
        fun h0 ↦ hne (hreach.dist_eq_zero_iff.mp h0)
      have hne1 : (cycleGraph 4).dist u (u + 2) ≠ 1 :=
        fun h1' ↦ hadj (SimpleGraph.dist_eq_one_iff_adj.mp h1')
      have hdist_eq : (cycleGraph 4).dist u (u + 2) = 2 := by omega
      rw [hdist_eq]; norm_num
    exact ⟨⟨q₁, Walk.IsPath.mk' (by fin_cases u <;> simp [q₁])⟩,
      ⟨q₂, Walk.IsPath.mk' (by fin_cases u <;> simp [q₂])⟩,
      rfl, hdisj, fun h ↦ (hadj h).elim, fun _ ↦ hd2⟩

/-- Without unreachable variable fixing, `(AB)` on the unweighted 4-cycle at stretch `2` admits a
fractional feasible solution with `x e = 1 / 2` on every edge and objective value `2`, for every
terminal pair subset `K ⊆ allTerminalPairs (Fin 4)` (in particular both `adjTerminalPairs` and
`allTerminalPairs`). -/
theorem c4_ab_unfixed_feasible_two {K : Finset (Sym2 (Fin 4))}
    (hK : K ⊆ allTerminalPairs (Fin 4)) :
    let G := cycleGraph 4
    let w₁ : Fin 4 → Fin 4 → ℝ := fun _ _ ↦ 1
    ∃ (x : Sym2 (Fin 4) → ℝ) (f : Sym2 (Fin 4) → Fin 4 → Fin 4 → ℝ),
      IsABFractionalFeasible G w₁ (fun _ _ ↦ rfl) 2 K x f ∧
      (∀ e ∈ G.edgeFinset, x e = 1 / 2) ∧
      pbObjective G w₁ (fun _ _ ↦ rfl) x = 2 := by
  classical
  dsimp only
  let G := cycleGraph 4
  let w₁ : Fin 4 → Fin 4 → ℝ := fun _ _ ↦ 1
  let x : Sym2 (Fin 4) → ℝ := fun _ ↦ 1 / 2
  have hflow : ∀ k ∈ K, ∃ g : Fin 4 → Fin 4 → ℝ,
      IsABCommodityFlow G w₁ (fun _ _ ↦ rfl) 2 x k.out.1 k.out.2 g := by
    intro k hk
    have hk_ne : k.out.1 ≠ k.out.2 := by
      have hnd : ¬ k.IsDiag := (mem_allTerminalPairs k).mp (hK hk)
      have hkeq : s(k.out.1, k.out.2) = k := Quot.out_eq k
      intro heq
      apply hnd
      rw [← hkeq, heq]
      simp
    obtain ⟨p₁, p₂, hlen, hdisj, hd1, hd2⟩ := c4_pair_paths_exist hk_ne
    let ps : Fin 2 → G.Path k.out.1 k.out.2 := ![p₁, p₂]
    let μ : Fin 2 → ℝ := fun _ ↦ 1 / 2
    refine ⟨fun i j ↦ ∑ t : Fin 2, μ t * walkArcIndicator (ps t).val i j, ?_⟩
    refine isABCommodityFlow_convexCombPaths G (fun _ _ ↦ rfl) μ ps
      (fun _ ↦ by norm_num) (by norm_num [μ]) ?_ ?_
    · have hsum_wt : (∑ t : Fin 2, μ t * (ps t).val.weight w₁) = 2 := by
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, μ, ps]
        rw [walk_const_one_weight, walk_const_one_weight]
        have hlenR : ((p₁.val.length : ℝ) + (p₂.val.length : ℝ)) = 4 := by exact_mod_cast hlen
        linarith
      rw [hsum_wt]
      by_cases hadj : G.Adj k.out.1 k.out.2
      · rw [hd1 hadj]; norm_num
      · rw [hd2 hadj]; norm_num
    · intro e _
      have hle1 : (Finset.univ.filter (fun t : Fin 2 ↦ e ∈ (ps t).val.edges)).card ≤ 1 := by
        by_contra hgt
        have hcard2 : (Finset.univ.filter (fun t : Fin 2 ↦ e ∈ (ps t).val.edges)).card = 2 := by
          have hle2 : (Finset.univ.filter (fun t : Fin 2 ↦ e ∈ (ps t).val.edges)).card ≤ 2 :=
            (Finset.card_filter_le _ _).trans_eq (by simp)
          omega
        have huniv : Finset.univ.filter (fun t : Fin 2 ↦ e ∈ (ps t).val.edges) = Finset.univ :=
          Finset.eq_univ_of_card _ (by simp [hcard2])
        have h0 : (0 : Fin 2) ∈ Finset.univ.filter (fun t : Fin 2 ↦ e ∈ (ps t).val.edges) := by
          rw [huniv]; exact Finset.mem_univ (0 : Fin 2)
        have h1 : (1 : Fin 2) ∈ Finset.univ.filter (fun t : Fin 2 ↦ e ∈ (ps t).val.edges) := by
          rw [huniv]; exact Finset.mem_univ (1 : Fin 2)
        have he1 : e ∈ p₁.val.edges.toFinset := by
          simpa [ps, List.mem_toFinset] using (Finset.mem_filter.mp h0).2
        have he2 : e ∈ p₂.val.edges.toFinset := by
          simpa [ps, List.mem_toFinset] using (Finset.mem_filter.mp h1).2
        exact (Finset.disjoint_left.mp hdisj he1) he2
      simp only [μ, Finset.sum_const, nsmul_eq_mul]
      have hle1R : ((Finset.univ.filter (fun t : Fin 2 ↦ e ∈ (ps t).val.edges)).card : ℝ) ≤ 1 :=
        by exact_mod_cast hle1
      linarith
  have horient : ∀ k ∈ K, s((k.out).1, (k.out).2) = k := fun k _ ↦ Quot.out_eq k
  obtain ⟨f, hfeas⟩ :=
    (isABFractionalFeasible_unfixed_orient_iff G (fun _ _ ↦ rfl) (fun k ↦ k.out) horient).mpr
      ⟨fun _ _ ↦ ⟨by norm_num [x], by norm_num [x]⟩, hflow⟩
  refine ⟨x, f, hfeas, fun _ _ ↦ rfl, ?_⟩
  rw [pbObjective_def, c4_edgeFinset_eq]
  have hc : ∀ (a b : Fin 4), s(a, b) ∉ ({} : Finset (Sym2 (Fin 4))) := by simp
  simp only [x]
  norm_num [Finset.sum_insert]

/-- On the unweighted 4-cycle at stretch `2`, every edge `k ∈ adjTerminalPairs (cycleGraph 4)`
has a unique stretch-feasible simple path `{k}` in `pbPairPaths`. -/
theorem c4_pbPairPaths_singleton {k : Sym2 (Fin 4)}
    (hk : k ∈ adjTerminalPairs (cycleGraph 4)) :
    pbPairPaths (cycleGraph 4) (fun _ _ ↦ (1 : ℝ)) 2 k = { {k} } := by
  let G := cycleGraph 4
  let w₁ : Fin 4 → Fin 4 → ℝ := fun _ _ ↦ 1
  have hk_eq : s(k.out.1, k.out.2) = k := Quot.out_eq k
  have hk_adj : G.Adj k.out.1 k.out.2 := by
    rw [mem_adjTerminalPairs, mem_edgeFinset, ← hk_eq, mem_edgeSet] at hk
    exact hk
  have hk_dist1 : G.weightedDist w₁ k.out.1 k.out.2 = 1 := by
    rw [weightedDist_const_one_eq_dist hk_adj.reachable,
      SimpleGraph.dist_eq_one_iff_adj.mpr hk_adj, Nat.cast_one]
  ext P
  rw [pbPairPaths_def, mem_pbPaths_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨p, hp_wt, rfl⟩
    rw [walk_const_one_weight, hk_dist1] at hp_wt
    have hlen_le : p.val.length ≤ 2 := by
      have hreal : (p.val.length : ℝ) ≤ ((2 : ℕ) : ℝ) := by rw [Nat.cast_ofNat]; linarith
      exact_mod_cast hreal
    have hne : k.out.1 ≠ k.out.2 := G.ne_of_adj hk_adj
    rcases p with ⟨pw, hpw⟩
    have hlen_pw : pw.length ≤ 2 := hlen_le
    change pw.edges.toFinset = {k}
    generalize h_u : k.out.1 = u at pw hk_adj hne
    generalize h_v : k.out.2 = v at pw hk_adj hne
    rcases pw with _ | ⟨h1, q⟩
    · exact absurd rfl hne
    · rcases q with _ | ⟨h2, r⟩
      · simp only [Walk.edges_cons, Walk.edges_nil, List.toFinset_cons, List.toFinset_nil,
          insert_empty_eq]
        congr 1
        simpa [← h_u, ← h_v] using hk_eq
      · rcases r with _ | ⟨_, _⟩
        · exact absurd (c4_no_triangle h1 h2 hk_adj) False.elim
        · simp only [Walk.length_cons] at hlen_pw
          omega
  · rintro rfl
    refine ⟨⟨Walk.cons hk_adj Walk.nil,
      Walk.IsPath.cons Walk.IsPath.nil (by simp [G.ne_of_adj hk_adj])⟩, ?_, ?_⟩
    · rw [walk_const_one_weight, hk_dist1]; norm_num
    · simp [hk_eq]

/-- On the unweighted 4-cycle at stretch `2`, the LP relaxation optimal objective of `(PB)` equals
`4` (both for adjacent pairs `E` and for all unordered pairs), disproving the value `3`. -/
theorem c4_pb_opt_eq_four_ne_three {K : Finset (Sym2 (Fin 4))}
    (hsub : adjTerminalPairs (cycleGraph 4) ⊆ K)
    (hreach : ∀ k ∈ K, (cycleGraph 4).Reachable k.out.1 k.out.2) :
    sInf {c : ℝ | ∃ x y,
      IsPBFractionalFeasible (cycleGraph 4) (fun _ _ ↦ (1 : ℝ)) 2 K x y ∧
      pbObjective (cycleGraph 4) (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl) x = c} = 4 ∧
    (4 : ℝ) ≠ 3 := by
  let G := cycleGraph 4
  let w₁ : Fin 4 → Fin 4 → ℝ := fun _ _ ↦ 1
  have hw₁ : G.IsPosEdgeWeight w₁ := isPosEdgeWeight_const G zero_lt_one
  have hobj_all : ∀ x y, IsPBFractionalFeasible G w₁ 2 K x y →
      pbObjective G w₁ (fun _ _ ↦ rfl) x = 4 := by
    intro x y hfeas
    have hx1 : ∀ e ∈ G.edgeFinset, x e = 1 := fun e he ↦
      (pb_mandatory_var_fixing G hfeas (hsub he) (c4_pbPairPaths_singleton he)).2 e
        (Finset.mem_singleton_self e) he
    rw [pbObjective_def]
    have hsum1 : (∑ e ∈ G.edgeFinset, Sym2.lift ⟨w₁, fun _ _ ↦ rfl⟩ e * x e) =
        ∑ e ∈ G.edgeFinset, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun e he ↦ ?_
      rw [hx1 e he, mul_one]
      induction e using Sym2.ind with
      | _ a b => rfl
    rw [hsum1, Finset.sum_const, nsmul_eq_mul, mul_one, c4_edgeFinset_eq]
    norm_num [Finset.card_insert_of_notMem]
  obtain ⟨x₀, y₀, hpb_int, _⟩ := exists_isPBIntegralFeasible_of_isWeightedMultSpanner G hw₁
    (isWeightedMultSpanner_self G (by norm_num : (1 : ℝ) ≤ 2) (fun _ _ h ↦ hw₁.nonneg h)) hreach
  have hmem : (4 : ℝ) ∈ {c : ℝ | ∃ x y,
      IsPBFractionalFeasible G w₁ 2 K x y ∧
      pbObjective G w₁ (fun _ _ ↦ rfl) x = c} :=
    ⟨x₀, y₀, hpb_int.1, hobj_all x₀ y₀ hpb_int.1⟩
  refine ⟨le_antisymm (csInf_le ⟨4, fun c ⟨x, y, hf, hc⟩ ↦ (hc ▸ hobj_all x y hf).ge⟩ hmem)
    (le_csInf ⟨4, hmem⟩ fun c ⟨x, y, hf, hc⟩ ↦ (hc ▸ hobj_all x y hf).ge), by norm_num⟩

end C4Counterexample

/-! ### Counterexample 3: `subdividedK5` at `α = 5` (unfixed `5` vs fixed infeasibility) -/

section SubdividedK5GapExamples

private def cycVert (i : Fin 10) : Fin 10 :=
  #[0, 5, 1, 6, 2, 7, 3, 8, 4, 9][i.val]

private lemma cycVert_adj (i : Fin 10) :
    subdividedK5.Adj (cycVert i) (cycVert (i + 1)) := by
  fin_cases i <;> decide

private lemma cycVert_edge_mem_cEdges (i : Fin 10) :
    s(cycVert i, cycVert (i + 1)) ∈ cEdges := by
  fin_cases i <;> decide

private lemma cycVert_inj : Function.Injective cycVert := by decide
private lemma cycVert_surj : Function.Surjective cycVert := by decide

private lemma cycVert_edge_inj :
    Function.Injective (fun i : Fin 10 ↦ s(cycVert i, cycVert (i + 1))) := by decide

private def cycArcWalk : ∀ (len : ℕ) (a : Fin 10),
    subdividedK5.Walk (cycVert a) (cycVert (a + ⟨len % 10, Nat.mod_lt _ (by omega)⟩))
  | 0, a =>
    Walk.nil.copy rfl (congrArg cycVert (by ext; simp))
  | len + 1, a =>
    have hidx : (a + 1) + ⟨len % 10, Nat.mod_lt _ (by omega)⟩ =
        a + ⟨(len + 1) % 10, Nat.mod_lt _ (by omega)⟩ := by
      ext; simp only [Fin.val_add, Fin.val_one]; omega
    (Walk.cons (cycVert_adj a) (cycArcWalk len (a + 1))).copy rfl (congrArg cycVert hidx)

private lemma cycArcWalk_length :
    ∀ (len : ℕ) (a : Fin 10), (cycArcWalk len a).length = len
  | 0, _ => by simp [cycArcWalk]
  | len + 1, a => by simp [cycArcWalk, cycArcWalk_length len (a + 1)]

private lemma cycArcWalk_edges :
    ∀ (len : ℕ) (a : Fin 10) {e : Sym2 (Fin 10)},
      e ∈ (cycArcWalk len a).edges ↔
        ∃ j : ℕ, j < len ∧
          e = s(cycVert (a + ⟨j % 10, Nat.mod_lt _ (by omega)⟩),
            cycVert (a + ⟨j % 10, Nat.mod_lt _ (by omega)⟩ + 1))
  | 0, a, e => by simp [cycArcWalk]
  | len + 1, a, e => by
    rw [cycArcWalk, Walk.edges_copy, Walk.edges_cons, List.mem_cons,
      cycArcWalk_edges len (a + 1)]
    have hstep : ∀ j : ℕ, (a + 1) + ⟨j % 10, Nat.mod_lt _ (by omega)⟩ =
        a + ⟨(j + 1) % 10, Nat.mod_lt _ (by omega)⟩ := fun j ↦ by
      ext; simp only [Fin.val_add, Fin.val_one]; omega
    constructor
    · rintro (rfl | ⟨j, hj, hje⟩)
      · exact ⟨0, Nat.zero_lt_succ len, by simp⟩
      · exact ⟨j + 1, Nat.succ_lt_succ hj, by rw [hje, hstep j]⟩
    · rintro ⟨j, hj, hje⟩
      rcases j with _ | j
      · left; simpa using hje
      · right; exact ⟨j, Nat.lt_of_succ_lt_succ hj, by rw [hje, hstep j]⟩

private lemma cycArcWalk_mem_support :
    ∀ (m : ℕ) (x v : Fin 10),
      v ∈ (cycArcWalk m x).support →
        ∃ t : ℕ, t ≤ m ∧ v = cycVert (x + ⟨t % 10, Nat.mod_lt _ (by omega)⟩)
  | 0, x, v, h => by
    rw [cycArcWalk, Walk.support_copy, Walk.support_nil, List.mem_singleton] at h
    exact ⟨0, le_rfl, by simpa using h⟩
  | m + 1, x, v, h => by
    rw [cycArcWalk, Walk.support_copy, Walk.support_cons, List.mem_cons] at h
    rcases h with rfl | htail
    · exact ⟨0, Nat.zero_le _, by simp⟩
    · obtain ⟨t, ht, hvt⟩ := cycArcWalk_mem_support m (x + 1) v htail
      refine ⟨t + 1, Nat.succ_le_succ ht, ?_⟩
      rw [hvt]
      have hstep : (x + 1) + ⟨t % 10, Nat.mod_lt _ (by omega)⟩ =
          x + ⟨(t + 1) % 10, Nat.mod_lt _ (by omega)⟩ := by
        ext; simp only [Fin.val_add, Fin.val_one]; omega
      rw [hstep]

private lemma cycArcWalk_isPath (len : ℕ) (hlen : len ≤ 9) (a : Fin 10) :
    (cycArcWalk len a).IsPath := by
  have hsupport : ∀ m : ℕ, m ≤ 9 → ∀ x : Fin 10,
      ((cycArcWalk m x).support).Nodup := by
    intro m hm
    induction m with
    | zero => intro x; simp [cycArcWalk]
    | succ m ih =>
      intro x
      rw [cycArcWalk, Walk.support_copy, Walk.support_cons, List.nodup_cons]
      refine ⟨?_, ih (by omega) (x + 1)⟩
      intro hmem
      obtain ⟨t, ht, hvt⟩ := cycArcWalk_mem_support m (x + 1) (cycVert x) hmem
      have hidx : x = (x + 1) + ⟨t % 10, Nat.mod_lt _ (by omega)⟩ := cycVert_inj hvt
      have hstep : (x + 1) + ⟨t % 10, Nat.mod_lt _ (by omega)⟩ =
          x + ⟨(t + 1) % 10, Nat.mod_lt _ (by omega)⟩ := by
        ext; simp only [Fin.val_add, Fin.val_one]; omega
      rw [hstep] at hidx
      have hzero : (⟨(t + 1) % 10, Nat.mod_lt _ (by omega)⟩ : Fin 10) = 0 := by
        have h := congrArg (· - x) hidx
        simpa using h.symm
      have hval : (t + 1) % 10 = 0 := congrArg Fin.val hzero
      omega
  exact Walk.IsPath.mk' (hsupport len hlen a)

private lemma cycVert_pair_paths_exist {u v : Fin 10} (hne : u ≠ v) :
    ∃ p₁ p₂ : subdividedK5.Path u v,
      p₁.val.length + p₂.val.length = 10 ∧
      Disjoint p₁.val.edges.toFinset p₂.val.edges.toFinset ∧
      (∀ e ∈ p₁.val.edges, e ∈ cEdges) ∧
      (∀ e ∈ p₂.val.edges, e ∈ cEdges) := by
  obtain ⟨a, rfl⟩ := cycVert_surj u
  obtain ⟨b, rfl⟩ := cycVert_surj v
  have hab : a ≠ b := fun h ↦ hne (congrArg cycVert h)
  let d : ℕ := (b - a).val
  have hd_pos : 0 < d := by
    by_contra hd0
    exact hab (sub_eq_zero.mp (Fin.ext (by omega))).symm
  have hd_lt : d < 10 := (b - a).isLt
  have hlen1 : d ≤ 9 := by omega
  have hlen2 : 10 - d ≤ 9 := by omega
  have hba : a + ⟨d % 10, Nat.mod_lt _ (by omega)⟩ = b := by
    ext; simp only [Fin.val_add, d, Fin.val_sub]; omega
  have hab2 : b + ⟨(10 - d) % 10, Nat.mod_lt _ (by omega)⟩ = a := by
    ext; simp only [Fin.val_add, d, Fin.val_sub]; omega
  let p₁ : subdividedK5.Path (cycVert a) (cycVert b) :=
    ⟨(cycArcWalk d a).copy rfl (congrArg cycVert hba),
      by rw [Walk.isPath_copy]; exact cycArcWalk_isPath d hlen1 a⟩
  let p₂ : subdividedK5.Path (cycVert a) (cycVert b) :=
    ⟨((cycArcWalk (10 - d) b).reverse).copy (congrArg cycVert hab2) rfl,
      by rw [Walk.isPath_copy]; exact (cycArcWalk_isPath (10 - d) hlen2 b).reverse⟩
  refine ⟨p₁, p₂, ?_, ?_, ?_, ?_⟩
  · simp only [p₁, p₂, Walk.length_copy, Walk.length_reverse, cycArcWalk_length]; omega
  · rw [Finset.disjoint_left]
    intro e he1 he2
    simp only [p₁, List.mem_toFinset, Walk.edges_copy, cycArcWalk_edges] at he1
    simp only [p₂, List.mem_toFinset, Walk.edges_copy, Walk.edges_reverse, List.mem_reverse,
      cycArcWalk_edges] at he2
    obtain ⟨j₁, hj₁, hj₁_eq⟩ := he1
    obtain ⟨j₂, hj₂, hj₂_eq⟩ := he2
    have hidx : a + ⟨j₁ % 10, Nat.mod_lt _ (by omega)⟩ =
        b + ⟨j₂ % 10, Nat.mod_lt _ (by omega)⟩ :=
      cycVert_edge_inj (hj₁_eq.symm.trans hj₂_eq)
    have hdiff : (⟨j₁ % 10, Nat.mod_lt _ (by omega)⟩ : Fin 10) =
        (b - a) + ⟨j₂ % 10, Nat.mod_lt _ (by omega)⟩ := by
      have hsub := congrArg (· - a) hidx
      simpa only [add_sub_cancel_left] using hsub.trans (add_sub_right_comm b _ a)
    have hval := congrArg Fin.val hdiff
    have hj₁_lt : j₁ < 10 := by omega
    have hj₂_lt : j₂ < 10 := by omega
    simp only [Fin.val_add, Nat.mod_eq_of_lt hj₁_lt, Nat.mod_eq_of_lt hj₂_lt] at hval
    have hsum_lt : (b - a).val + j₂ < 10 := by change d + j₂ < 10; omega
    rw [Nat.mod_eq_of_lt hsum_lt] at hval
    have hj₁_eq_d : j₁ = (b - a).val + j₂ := hval
    have hd_eq : (b - a).val = d := rfl
    omega
  · intro e he
    simp only [p₁, Walk.edges_copy, cycArcWalk_edges] at he
    obtain ⟨j, _, rfl⟩ := he
    exact cycVert_edge_mem_cEdges _
  · intro e he
    simp only [p₂, Walk.edges_copy, Walk.edges_reverse, List.mem_reverse,
      cycArcWalk_edges] at he
    obtain ⟨j, _, rfl⟩ := he
    exact cycVert_edge_mem_cEdges _

/-- Without unreachable variable fixing, the assignment `x_paper e = 1 / 2` on `cEdges` and `0` on
`chordEdges` is fractionally feasible for unfixed `(AB)` on `subdividedK5` at stretch `5`, with
objective value `5`, for every terminal pair subset `K ⊆ allTerminalPairs (Fin 10)` (in particular
both `adjTerminalPairs` and `allTerminalPairs`). -/
theorem subdividedK5_paper_assignment_unfixed_feasible_five
    {K : Finset (Sym2 (Fin 10))} (hK : K ⊆ allTerminalPairs (Fin 10)) :
    let x_paper : Sym2 (Fin 10) → ℝ := fun e ↦ if e ∈ cEdges then 1 / 2 else 0
    ∃ f : Sym2 (Fin 10) → Fin 10 → Fin 10 → ℝ,
      IsABFractionalFeasible subdividedK5 (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl) 5 K x_paper f ∧
      pbObjective subdividedK5 (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl) x_paper = 5 := by
  classical
  dsimp only
  let G := subdividedK5
  let w₁ : Fin 10 → Fin 10 → ℝ := fun _ _ ↦ 1
  let x_paper : Sym2 (Fin 10) → ℝ := fun e ↦ if e ∈ cEdges then 1 / 2 else 0
  have hflow : ∀ k ∈ K, ∃ g : Fin 10 → Fin 10 → ℝ,
      IsABCommodityFlow G w₁ (fun _ _ ↦ rfl) 5 x_paper k.out.1 k.out.2 g := by
    intro k hk
    have hk_ne : k.out.1 ≠ k.out.2 := by
      have hnd : ¬ k.IsDiag := (mem_allTerminalPairs k).mp (hK hk)
      have hkeq : s(k.out.1, k.out.2) = k := Quot.out_eq k
      intro heq
      apply hnd
      rw [← hkeq, heq]
      simp
    obtain ⟨p₁, p₂, hlen, hdisj, hc1, hc2⟩ := cycVert_pair_paths_exist hk_ne
    let ps : Fin 2 → G.Path k.out.1 k.out.2 := ![p₁, p₂]
    let μ : Fin 2 → ℝ := fun _ ↦ 1 / 2
    refine ⟨fun i j ↦ ∑ t : Fin 2, μ t * walkArcIndicator (ps t).val i j, ?_⟩
    refine isABCommodityFlow_convexCombPaths G (fun _ _ ↦ rfl) μ ps
      (fun _ ↦ by norm_num) (by norm_num [μ]) ?_ ?_
    · have hsum_wt : (∑ t : Fin 2, μ t * (ps t).val.weight w₁) = 5 := by
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, μ, ps]
        rw [walk_const_one_weight, walk_const_one_weight]
        have hlenR : ((p₁.val.length : ℝ) + (p₂.val.length : ℝ)) = 10 := by exact_mod_cast hlen
        linarith
      have hd_ge : (1 : ℝ) ≤ G.weightedDist w₁ k.out.1 k.out.2 := by
        rw [subdividedK5_weightedDist_eq]
        have hd_pos : 1 ≤ subdividedK5Dist k.out.1 k.out.2 := by
          rw [← subdividedK5_dist_eq]
          by_contra hlt
          have h0 : subdividedK5.dist k.out.1 k.out.2 = 0 := by omega
          exact hk_ne ((subdividedK5_preconnected k.out.1 k.out.2).dist_eq_zero_iff.mp h0)
        exact_mod_cast hd_pos
      linarith
    · intro e _
      by_cases heC : e ∈ cEdges
      · have hxC : x_paper e = 1 / 2 := ite_eq_left heC
        have hle1 : (Finset.univ.filter (fun t : Fin 2 ↦ e ∈ (ps t).val.edges)).card ≤ 1 := by
          by_contra hgt
          have hcard2 : (Finset.univ.filter (fun t : Fin 2 ↦ e ∈ (ps t).val.edges)).card = 2 := by
            have hle2 : (Finset.univ.filter (fun t : Fin 2 ↦ e ∈ (ps t).val.edges)).card ≤ 2 :=
              (Finset.card_filter_le _ _).trans_eq (by simp)
            omega
          have huniv : Finset.univ.filter (fun t : Fin 2 ↦ e ∈ (ps t).val.edges) = Finset.univ :=
            Finset.eq_univ_of_card _ (by simp [hcard2])
          have h0 : (0 : Fin 2) ∈ Finset.univ.filter (fun t : Fin 2 ↦ e ∈ (ps t).val.edges) := by
            rw [huniv]; exact Finset.mem_univ (0 : Fin 2)
          have h1 : (1 : Fin 2) ∈ Finset.univ.filter (fun t : Fin 2 ↦ e ∈ (ps t).val.edges) := by
            rw [huniv]; exact Finset.mem_univ (1 : Fin 2)
          have he1 : e ∈ p₁.val.edges.toFinset := by
            simpa [ps, List.mem_toFinset] using (Finset.mem_filter.mp h0).2
          have he2 : e ∈ p₂.val.edges.toFinset := by
            simpa [ps, List.mem_toFinset] using (Finset.mem_filter.mp h1).2
          exact (Finset.disjoint_left.mp hdisj he1) he2
        simp only [μ, Finset.sum_const, nsmul_eq_mul, hxC]
        have hle1R : ((Finset.univ.filter (fun t : Fin 2 ↦ e ∈ (ps t).val.edges)).card : ℝ) ≤ 1 :=
          by exact_mod_cast hle1
        linarith
      · have hempty : Finset.univ.filter (fun t : Fin 2 ↦ e ∈ (ps t).val.edges) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro t _
          fin_cases t
          · exact fun hmem ↦ heC (hc1 e hmem)
          · exact fun hmem ↦ heC (hc2 e hmem)
        rw [hempty, Finset.sum_empty]
        dsimp only [x_paper]
        split_ifs ; norm_num
  have horient : ∀ k ∈ K, s((k.out).1, (k.out).2) = k := fun k _ ↦ Quot.out_eq k
  have hx_bounds : ∀ e ∈ G.edgeFinset, 0 ≤ x_paper e ∧ x_paper e ≤ 1 := fun e _ ↦ by
    dsimp only [x_paper]
    split_ifs <;> norm_num
  obtain ⟨f, hfeas⟩ :=
    (isABFractionalFeasible_unfixed_orient_iff G (fun _ _ ↦ rfl) (fun k ↦ k.out) horient).mpr
      ⟨hx_bounds, hflow⟩
  refine ⟨f, hfeas, ?_⟩
  rw [pbObjective_def, show G.edgeFinset = cEdges ∪ chordEdges from subdividedK5_edgeFinset_eq,
    Finset.sum_union disjoint_cEdges_chordEdges]
  have hsumC : (∑ e ∈ cEdges, Sym2.lift ⟨w₁, fun _ _ ↦ rfl⟩ e * x_paper e) = 5 := by
    have hterm : ∀ e ∈ cEdges,
        Sym2.lift ⟨w₁, fun _ _ ↦ rfl⟩ e * x_paper e = (1 / 2 : ℝ) := fun e he ↦ by
      have hw : Sym2.lift ⟨w₁, fun _ _ ↦ rfl⟩ e = 1 := by
        induction e using Sym2.ind with | _ a b => rfl
      dsimp only [x_paper]
      rw [hw, ite_eq_left he, one_mul]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, cEdges_card, nsmul_eq_mul]
    norm_num
  have hsumCh : (∑ e ∈ chordEdges, Sym2.lift ⟨w₁, fun _ _ ↦ rfl⟩ e * x_paper e) = 0 := by
    refine Finset.sum_eq_zero fun e he ↦ ?_
    dsimp only [x_paper]
    rw [ite_eq_right (Finset.disjoint_right.mp disjoint_cEdges_chordEdges he), mul_zero]
  rw [hsumC, hsumCh, add_zero]

/-- On `subdividedK5` at `α = 5`, for the terminal pair `s(0, 5) ∈ adjTerminalPairs subdividedK5`
and the cycle edge `s(4, 8) ∈ cEdges`, the shortest-path traversal sum through `{4, 8}` equals
`6`, exceeding `5 * d(0, 5) = 5`. Consequently, any flow `f` satisfying `IsABUnreachableFixed`
fixes either `f s(0, 5) 4 8 = 0` or `f s(0, 5) 8 4 = 0` (matching the orientation of
`(s(0, 5)).out`). -/
theorem subdividedK5_exists_unreachable_cycle_arc {K : Finset (Sym2 (Fin 10))}
    (hk05 : s((0 : Fin 10), 5) ∈ K) (f : Sym2 (Fin 10) → Fin 10 → Fin 10 → ℝ)
    (hfix : IsABUnreachableFixed subdividedK5 (fun _ _ ↦ (1 : ℝ)) 5 K f) :
    subdividedK5.Adj 4 8 ∧
    s((4 : Fin 10), 8) ∈ cEdges ∧
    subdividedK5.weightedDist (fun _ _ ↦ (1 : ℝ)) 0 4 + 1 +
      subdividedK5.weightedDist (fun _ _ ↦ (1 : ℝ)) 8 5 = 6 ∧
    5 * subdividedK5.weightedDist (fun _ _ ↦ (1 : ℝ)) 0 5 = 5 ∧
    (f s(0, 5) 4 8 = 0 ∨ f s(0, 5) 8 4 = 0) := by
  have hadj48 : subdividedK5.Adj 4 8 := by decide
  have hc48 : s((4 : Fin 10), 8) ∈ cEdges := by decide
  have hsum6 : subdividedK5.weightedDist (fun _ _ ↦ (1 : ℝ)) 0 4 + 1 +
      subdividedK5.weightedDist (fun _ _ ↦ (1 : ℝ)) 8 5 = 6 := by
    rw [subdividedK5_weightedDist_eq, subdividedK5_weightedDist_eq]
    have hd04 : subdividedK5Dist 0 4 = 2 := by decide
    have hd85 : subdividedK5Dist 8 5 = 3 := by decide
    rw [hd04, hd85]
    norm_num
  have h5d : 5 * subdividedK5.weightedDist (fun _ _ ↦ (1 : ℝ)) 0 5 = 5 := by
    rw [subdividedK5_weightedDist_eq]
    have hd05 : subdividedK5Dist 0 5 = 1 := by decide
    rw [hd05]
    norm_num
  refine ⟨hadj48, hc48, hsum6, h5d, ?_⟩
  have hk_eq : s((s((0 : Fin 10), 5)).out.1, (s((0 : Fin 10), 5)).out.2) = s(0, 5) :=
    Quot.out_eq s(0, 5)
  rcases Sym2.eq_iff.mp hk_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    refine hfix s(0, 5) hk05 4 8 hadj48 (Or.inr (Or.inr ?_))
    rw [h1, h2, hsum6, h5d]
    norm_num
  · right
    refine hfix s(0, 5) hk05 8 4 hadj48.symm (Or.inr (Or.inr ?_))
    rw [h1, h2, subdividedK5_weightedDist_eq, subdividedK5_weightedDist_eq,
      subdividedK5_weightedDist_eq]
    have hd58 : subdividedK5Dist 5 8 = 3 := by decide
    have hd40 : subdividedK5Dist 4 0 = 2 := by decide
    have hd50 : subdividedK5Dist 5 0 = 1 := by decide
    rw [hd58, hd40, hd50]
    norm_num

/-- Under `IsABUnreachableFixed`, the assignment `x_paper e = 1 / 2` on `cEdges` and `0` on
`chordEdges` is infeasible for `(AB)` at `α = 5` on `subdividedK5` whenever `s(0, 5) ∈ K`
(including both `adjTerminalPairs subdividedK5` and `allTerminalPairs (Fin 10)`). Summing
Kirchhoff flow conservation over `{0, 9, 4}` yields a contradiction because chord arcs vanish and
one direction of `{4, 8}` is fixed to `0`, leaving at most `1 / 2` net outflow capacity on
`{0, 5}`. -/
theorem subdividedK5_paper_assignment_infeasible_under_fixing {K : Finset (Sym2 (Fin 10))}
    (hk05 : s((0 : Fin 10), 5) ∈ K) :
    let x_paper : Sym2 (Fin 10) → ℝ := fun e ↦ if e ∈ cEdges then 1 / 2 else 0
    ¬ ∃ f : Sym2 (Fin 10) → Fin 10 → Fin 10 → ℝ,
      IsABFractionalFeasible subdividedK5 (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl) 5 K x_paper f ∧
      IsABUnreachableFixed subdividedK5 (fun _ _ ↦ (1 : ℝ)) 5 K f := by
  rintro x_paper ⟨f, hab, hfix⟩
  let k : Sym2 (Fin 10) := s(0, 5)
  have hchords0 : ∀ a b : Fin 10, subdividedK5.Adj a b → s(a, b) ∈ chordEdges →
      f k a b = 0 ∧ f k b a = 0 := by
    intro a b hadj hch
    have hnotC : s(a, b) ∉ cEdges := Finset.disjoint_right.mp disjoint_cEdges_chordEdges hch
    have hle := hab.2.2.2.1 k hk05 a b hadj
    have h1 : 0 ≤ f k a b := (hab.2.1 k hk05 a b hadj).1
    have h2 : 0 ≤ f k b a := (hab.2.1 k hk05 b a hadj.symm).1
    have hx0 : x_paper s(a, b) = 0 := by dsimp only [x_paper]; exact ite_eq_right hnotC
    constructor <;> linarith
  have hkirch_sum :
      (∑ i ∈ ({0, 9, 4} : Finset (Fin 10)),
        ∑ j ∈ subdividedK5.neighborFinset i, (f k i j - f k j i)) =
      (f k 0 5 - f k 5 0) + (f k 0 2 - f k 2 0) + (f k 0 3 - f k 3 0) +
      (f k 4 8 - f k 8 4) + (f k 4 1 - f k 1 4) + (f k 4 2 - f k 2 4) := by
    have hn0 : subdividedK5.neighborFinset 0 = {2, 3, 5, 9} := by decide
    have hn9 : subdividedK5.neighborFinset 9 = {0, 4} := by decide
    have hn4 : subdividedK5.neighborFinset 4 = {1, 2, 8, 9} := by decide
    have hsum3 : (∑ i ∈ ({0, 9, 4} : Finset (Fin 10)),
        ∑ j ∈ subdividedK5.neighborFinset i, (f k i j - f k j i)) =
        (∑ j ∈ ({2, 3, 5, 9} : Finset (Fin 10)), (f k 0 j - f k j 0)) +
        (∑ j ∈ ({0, 4} : Finset (Fin 10)), (f k 9 j - f k j 9)) +
        (∑ j ∈ ({1, 2, 8, 9} : Finset (Fin 10)), (f k 4 j - f k j 4)) := by
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
        hn0, hn9, hn4]
      ring
    rw [hsum3]
    have h09 : (0 : Fin 10) ∉ ({4} : Finset (Fin 10)) := by decide
    have h2359 : (2 : Fin 10) ∉ ({3, 5, 9} : Finset (Fin 10)) ∧
        (3 : Fin 10) ∉ ({5, 9} : Finset (Fin 10)) ∧
        (5 : Fin 10) ∉ ({9} : Finset (Fin 10)) := by decide
    have h1289 : (1 : Fin 10) ∉ ({2, 8, 9} : Finset (Fin 10)) ∧
        (2 : Fin 10) ∉ ({8, 9} : Finset (Fin 10)) ∧
        (8 : Fin 10) ∉ ({9} : Finset (Fin 10)) := by decide
    rw [Finset.sum_insert h2359.1, Finset.sum_insert h2359.2.1,
      Finset.sum_insert h2359.2.2, Finset.sum_singleton,
      Finset.sum_insert h09, Finset.sum_singleton,
      Finset.sum_insert h1289.1, Finset.sum_insert h1289.2.1,
      Finset.sum_insert h1289.2.2, Finset.sum_singleton]
    ring
  have hf02 := hchords0 0 2 (by decide) (by decide)
  have hf03 := hchords0 0 3 (by decide) (by decide)
  have hf41 := hchords0 4 1 (by decide) (by decide)
  have hf42 := hchords0 4 2 (by decide) (by decide)
  have h05_adj : subdividedK5.Adj 0 5 := by decide
  have h48_adj : subdividedK5.Adj 4 8 := by decide
  have hx05 : x_paper s(0, 5) = 1 / 2 := by
    dsimp only [x_paper]; exact ite_eq_left (by decide)
  have hcap05 := hab.2.2.2.1 k hk05 0 5 h05_adj
  have hf05_nonneg := (hab.2.1 k hk05 0 5 h05_adj).1
  have hf50_nonneg := (hab.2.1 k hk05 5 0 h05_adj.symm).1
  have hk_eq : s(k.out.1, k.out.2) = s((0 : Fin 10), 5) := Quot.out_eq k
  rcases Sym2.eq_iff.mp hk_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hfix48 : f k 4 8 = 0 := by
      refine hfix k hk05 4 8 h48_adj (Or.inr (Or.inr ?_))
      rw [h1, h2, subdividedK5_weightedDist_eq, subdividedK5_weightedDist_eq,
        subdividedK5_weightedDist_eq]
      have hd04 : subdividedK5Dist 0 4 = 2 := by decide
      have hd85 : subdividedK5Dist 8 5 = 3 := by decide
      have hd05 : subdividedK5Dist 0 5 = 1 := by decide
      rw [hd04, hd85, hd05]
      norm_num
    have hrhs : (∑ i ∈ ({0, 9, 4} : Finset (Fin 10)),
        ∑ j ∈ subdividedK5.neighborFinset i, (f k i j - f k j i)) = 1 := by
      have hcongr : (∑ i ∈ ({0, 9, 4} : Finset (Fin 10)),
          ∑ j ∈ subdividedK5.neighborFinset i, (f k i j - f k j i)) =
          ∑ i ∈ ({0, 9, 4} : Finset (Fin 10)),
            ((if i = k.out.1 then (1 : ℝ) else 0) - (if i = k.out.2 then 1 else 0)) :=
        Finset.sum_congr rfl fun i _ ↦ hab.2.2.1 k hk05 i
      rw [hcongr, h1, h2]
      simp
    have hf84_nonneg := (hab.2.1 k hk05 8 4 h48_adj.symm).1
    linarith
  · have hfix84 : f k 8 4 = 0 := by
      refine hfix k hk05 8 4 h48_adj.symm (Or.inr (Or.inr ?_))
      rw [h1, h2, subdividedK5_weightedDist_eq, subdividedK5_weightedDist_eq,
        subdividedK5_weightedDist_eq]
      have hd58 : subdividedK5Dist 5 8 = 3 := by decide
      have hd40 : subdividedK5Dist 4 0 = 2 := by decide
      have hd50 : subdividedK5Dist 5 0 = 1 := by decide
      rw [hd58, hd40, hd50]
      norm_num
    have hrhs : (∑ i ∈ ({0, 9, 4} : Finset (Fin 10)),
        ∑ j ∈ subdividedK5.neighborFinset i, (f k i j - f k j i)) = -1 := by
      have hcongr : (∑ i ∈ ({0, 9, 4} : Finset (Fin 10)),
          ∑ j ∈ subdividedK5.neighborFinset i, (f k i j - f k j i)) =
          ∑ i ∈ ({0, 9, 4} : Finset (Fin 10)),
            ((if i = k.out.1 then (1 : ℝ) else 0) - (if i = k.out.2 then 1 else 0)) :=
        Finset.sum_congr rfl fun i _ ↦ hab.2.2.1 k hk05 i
      rw [hcongr, h1, h2]
      simp
    have hf48_nonneg := (hab.2.1 k hk05 4 8 h48_adj).1
    linarith

end SubdividedK5GapExamples

end Papers.arxiv_2406_19164
