module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Böhm, Zachary Friggstad, Tobias
   Mömke, Joachim Spoerhase, "Approximating Traveling Salesman Problems Using a Bridge Lemma",
   arXiv:2405.12876, https://arxiv.org/abs/2405.12876. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_12876.Defs

import CslibFrontier.Algorithms.Lean.Euler.Circuit
import CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2405_12876.DirectedForest
import Papers.arxiv_2405_12876.EulerianTours
import Papers.arxiv_2405_12876.PreflowDecomposition
import Papers.arxiv_2405_12876.RootedForest

/-!
# LP Relaxation `(LP-kTSPP)`: Validity, Structural Properties, Attainment, and Counterexample

Formalizes the linear programming relaxation `(LP-kTSPP)` (`main.tex:167-175`) and its structural
properties used in Sections 3 and 4 of Böhm–Friggstad–Mömke–Spoerhase (`arXiv:2405.12876`).

## Main results

- `inCutSum_sub_outCutSum_eq_sum_deg_diff`: flow-cut balance on `bidirectedComplete V`.
- `isPreflow_of_isLPFeasible`, `rootConnectivity_dst_eq_one`, `z_le_rootConnectivity`,
  `rootConnectivity_le_one`: each `x_i` is an `s_i`-preflow with unit `s_i`-`t_i` connectivity and
  `z_{i,v} ≤ rootConnectivity ≤ 1`.
- `cost_dst_le_arcVecCost`, `directCost_le_lpObj`, `exists_tau_of_lp`: `Δ ≤ OPT_LP` and existence
  of `τ ∈ [0, 1]` with `(1 - τ) * OPT_LP = Δ` (`main.tex:364`).
- `undirected_of_directedRootedSpanningForest`, `minRootedForestCost_le_lpObj`: `c_T ≤ OPT_LP` via
  Lemma 2 (`lem:mcdsf`, `main.tex:331`).
- `exists_lpFeasible_of_ktspp`, `exists_opt_lp_solution`: LP validity for `k`-TSPP with distinct
  endpoints and attainment of an optimal LP solution via `Matrix.exists_isGreatest_of_bddAbove`.
- `literal_lp_counterexample`: 4-vertex witness showing that the literal displayed constraints
  `IsLiteralLPFeasible` (`main.tex:169-174`), which omit flow conservation at other terminals, admit
  a zero-cost solution when `Δ = 20` and violate the `s_i`-preflow condition.
-/

public section

namespace Papers.arxiv_2405_12876

open scoped BigOperators Matrix

section LPProperties

private theorem cost_head_last_le_pathCost' {V : Type*} {c : V → V → ℝ} (hc : IsPseudometric c) :
    ∀ {w : List V} {s t : V}, w.head? = some s → w.getLast? = some t → c s t ≤ pathCost c w
  | [], _, _, hs, _ => by simp at hs
  | [a], s, t, hs, ht => by
    simp only [List.head?_cons, Option.some.injEq] at hs
    simp only [List.getLast?_singleton, Option.some.injEq] at ht
    subst hs; subst ht; simp [hc.self_eq_zero]
  | a :: b :: rest, s, t, hs, ht => by
    simp only [List.head?_cons, Option.some.injEq] at hs
    subst hs
    have ht' : (b :: rest).getLast? = some t := by simpa using ht
    have ih := cost_head_last_le_pathCost' hc (w := b :: rest) rfl ht'
    rw [pathCost_cons_cons]
    linarith [hc.triangle a b t]

variable {V : Type*} [Fintype V]

/-- Flow-cut balance identity on the complete loopless bidirected digraph. -/
theorem inCutSum_sub_outCutSum_eq_sum_deg_diff {x : V × V → ℝ} (hloop : ∀ v, x (v, v) = 0)
    (U : Finset V) :
    inCutSum (bidirectedComplete V) x U - outCutSum (bidirectedComplete V) x U =
      ∑ v ∈ U, (inDegSum (bidirectedComplete V) x v - outDegSum (bidirectedComplete V) x v) := by
  classical
  have hL : inCutSum (bidirectedComplete V) x U - outCutSum (bidirectedComplete V) x U =
      ∑ p : V × V, x p * ((if p.2 ∈ U then (1 : ℝ) else 0) - if p.1 ∈ U then 1 else 0) := by
    rw [inCutSum_eq_sum, outCutSum_eq_sum, Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hne : p.1 ≠ p.2
    · by_cases h1 : p.1 ∈ U <;> by_cases h2 : p.2 ∈ U <;>
        simp [bidirectedComplete_adj, hne, h1, h2]
    · push Not at hne
      have h0 : x p = 0 := by rcases p with ⟨a, b⟩; dsimp at hne; subst hne; exact hloop a
      simp [bidirectedComplete_adj, hne, h0]
  have hdeg : ∀ v : V,
      inDegSum (bidirectedComplete V) x v - outDegSum (bidirectedComplete V) x v =
        ∑ p : V × V, x p * ((if p.2 = v then (1 : ℝ) else 0) - if p.1 = v then 1 else 0) := by
    intro v
    rw [inDegSum_eq, outDegSum_eq, inCutSum_eq_sum, outCutSum_eq_sum,
      Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hne : p.1 ≠ p.2
    · by_cases h1 : p.1 = v
      · have h2 : p.2 ≠ v := fun h ↦ hne (h1.trans h.symm)
        simp [bidirectedComplete_adj, h1, h2, h2.symm]
      · by_cases h2 : p.2 = v <;> simp [bidirectedComplete_adj, h1, h2]
    · push Not at hne
      have h0 : x p = 0 := by rcases p with ⟨a, b⟩; dsimp at hne; subst hne; exact hloop a
      simp [bidirectedComplete_adj, hne, h0]
  rw [hL]
  simp_rw [hdeg]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  have hs1 : (∑ v ∈ U, if p.2 = v then (1 : ℝ) else 0) = if p.2 ∈ U then 1 else 0 := by
    rw [← Finset.sum_filter]
    by_cases h : p.2 ∈ U
    · have hf : U.filter (fun v ↦ p.2 = v) = {p.2} := by
        ext v; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun hv ↦ hv.2.symm, fun hEq ↦ ⟨hEq ▸ h, hEq.symm⟩⟩
      simp [h, hf]
    · have hf : U.filter (fun v ↦ p.2 = v) = ∅ := by
        ext v; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hv hEq; exact h (hEq ▸ hv)
      simp [h, hf]
  have hs2 : (∑ v ∈ U, if p.1 = v then (1 : ℝ) else 0) = if p.1 ∈ U then 1 else 0 := by
    rw [← Finset.sum_filter]
    by_cases h : p.1 ∈ U
    · have hf : U.filter (fun v ↦ p.1 = v) = {p.1} := by
        ext v; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun hv ↦ hv.2.symm, fun hEq ↦ ⟨hEq ▸ h, hEq.symm⟩⟩
      simp [h, hf]
    · have hf : U.filter (fun v ↦ p.1 = v) = ∅ := by
        ext v; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hv hEq; exact h (hEq ▸ hv)
      simp [h, hf]
  rw [hs1, hs2]

/-- Convert a directed `T`-rooted spanning forest `F_dir` of `bidirectedComplete V` into an
undirected `T`-rooted spanning forest `F` of `⊤` with the same total edge cost. -/
theorem undirected_of_directedRootedSpanningForest {c : V → V → ℝ} (hc : IsPseudometric c)
    {T : Finset V} {F_dir : Digraph V}
    (hF : IsDirectedRootedSpanningForest (bidirectedComplete V) T F_dir) :
    ∃ F : SimpleGraph V, IsRootedSpanningForest ⊤ T F ∧
      forestCost (edgeCostOfMetric c hc) F = digraphArcCost c F_dir := by
  classical
  let F : SimpleGraph V := SimpleGraph.fromRel F_dir.Adj
  have hacyc : F.IsAcyclic := hF.isBranching.toSimpleGraph_isAcyclic
  let depth : V → ℕ := fun v ↦ (Finset.univ.filter fun u ↦ Relation.TransGen F_dir.Adj u v).card
  have hdepth_lt : ∀ {u v : V}, F_dir.Adj u v → depth u < depth v := by
    intro u v huv
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ _, .single huv⟩, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact @hF.isBranching.acyclic u
    · intro w hw
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
        Relation.TransGen.tail (Finset.mem_filter.1 hw).2 huv⟩
  have huniq_dir : ∀ n : ℕ, ∀ v : V, depth v ≤ n →
      ∃! r : V, r ∈ T ∧ Relation.ReflTransGen F_dir.Adj r v := by
    intro n
    induction n with
    | zero =>
      intro v hdv
      obtain ⟨r, hrT, hrv⟩ := hF.reachable v
      have hr_eq : r = v := by
        rcases Relation.ReflTransGen.cases_tail hrv with rfl | ⟨u, _, huv⟩
        · rfl
        · have := hdepth_lt huv; omega
      subst hr_eq
      refine ⟨r, ⟨hrT, .refl⟩, ?_⟩
      rintro r' ⟨_, hr'v⟩
      rcases Relation.ReflTransGen.cases_tail hr'v with rfl | ⟨u, _, huv⟩
      · rfl
      · have := hdepth_lt huv; omega
    | succ n ih =>
      intro v hdv
      by_cases hvT : v ∈ T
      · refine ⟨v, ⟨hvT, .refl⟩, ?_⟩
        rintro r' ⟨_, hr'v⟩
        rcases Relation.ReflTransGen.cases_tail hr'v with rfl | ⟨u, _, huv⟩
        · rfl
        · exact (hF.no_in_terminal v hvT u huv).elim
      · obtain ⟨r₀, hr₀T, hr₀v⟩ := hF.reachable v
        rcases Relation.ReflTransGen.cases_tail hr₀v with rfl | ⟨u₀, _, hu₀v⟩
        · exact (hvT hr₀T).elim
        · have hdu : depth u₀ ≤ n := by have := hdepth_lt hu₀v; omega
          obtain ⟨r, ⟨hrT, hru⟩, hruniq⟩ := ih u₀ hdu
          refine ⟨r, ⟨hrT, hru.tail hu₀v⟩, ?_⟩
          rintro r' ⟨hr'T, hr'v⟩
          rcases Relation.ReflTransGen.cases_tail hr'v with rfl | ⟨u', hr'u', hu'v⟩
          · exact (hvT hr'T).elim
          · have hu_eq : u' = u₀ := hF.isBranching.in_unique hu'v hu₀v
            subst hu_eq
            exact hruniq r' ⟨hr'T, hr'u'⟩
  let rootOf : V → V := fun v ↦ (huniq_dir (depth v) v le_rfl).choose
  have hroot_spec : ∀ v, rootOf v ∈ T ∧ Relation.ReflTransGen F_dir.Adj (rootOf v) v :=
    fun v ↦ (huniq_dir (depth v) v le_rfl).choose_spec.1
  have hroot_uniq : ∀ v r, r ∈ T → Relation.ReflTransGen F_dir.Adj r v → r = rootOf v :=
    fun v r hrT hrv ↦ (huniq_dir (depth v) v le_rfl).choose_spec.2 r ⟨hrT, hrv⟩
  have hroot_adj : ∀ {u v : V}, F.Adj u v → rootOf u = rootOf v := by
    intro u v huv
    rcases (SimpleGraph.fromRel_adj F_dir.Adj u v).1 huv |>.2 with hdir | hdir
    · exact hroot_uniq v (rootOf u) (hroot_spec u).1 ((hroot_spec u).2.tail hdir)
    · exact (hroot_uniq u (rootOf v) (hroot_spec v).1 ((hroot_spec v).2.tail hdir)).symm
  have hroot_reach : ∀ {u v : V}, F.Reachable u v → rootOf u = rootOf v := by
    intro u v ⟨walk⟩
    induction walk with
    | nil => rfl
    | @cons a b d hab _ ih => exact (hroot_adj hab).trans ih
  have hF_rsf : IsRootedSpanningForest ⊤ T F := by
    refine ⟨le_top, hacyc, fun v ↦ ?_⟩
    refine ⟨rootOf v, ⟨(hroot_spec v).1, ?_⟩, ?_⟩
    · have hdir := (hroot_spec v).2
      have hreach_dir : ∀ {a b : V}, Relation.ReflTransGen F_dir.Adj a b → F.Reachable a b := by
        intro a b hab
        induction hab with
        | refl => exact SimpleGraph.Reachable.refl _
        | @tail x y _ hxy ih =>
          have hne : x ≠ y := (bidirectedComplete_adj x y).1 (hF.le hxy)
          exact ih.trans (SimpleGraph.Adj.reachable
            ((SimpleGraph.fromRel_adj F_dir.Adj x y).2 ⟨hne, Or.inl hxy⟩))
      exact (hreach_dir hdir).symm
    · rintro t ⟨htT, hvt⟩
      have h1 : rootOf t = t := (hroot_uniq t t htT .refl).symm
      rw [← h1, ← hroot_reach hvt]
  refine ⟨F, hF_rsf, ?_⟩
  rw [forestCost_eq_sum, digraphArcCost_eq_sum]
  refine (Finset.sum_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_ ?_).symm
  · intro p hp
    have hadj : F_dir.Adj p.1 p.2 := (Finset.mem_filter.1 hp).2
    have hne : p.1 ≠ p.2 := (bidirectedComplete_adj p.1 p.2).1 (hF.le hadj)
    exact SimpleGraph.mem_edgeFinset.2
      ((SimpleGraph.fromRel_adj F_dir.Adj p.1 p.2).2 ⟨hne, Or.inl hadj⟩)
  · intro p₁ hp₁ p₂ hp₂ hEq
    have h1 : F_dir.Adj p₁.1 p₁.2 := (Finset.mem_filter.1 hp₁).2
    have h2 : F_dir.Adj p₂.1 p₂.2 := (Finset.mem_filter.1 hp₂).2
    rcases Sym2.eq_iff.1 hEq with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Prod.ext ha hb
    · exfalso
      have hd1 := hdepth_lt h1
      have hd2 := hdepth_lt h2
      rw [ha, hb] at hd1
      omega
  · intro e he
    have hadj : e ∈ F.edgeSet := SimpleGraph.mem_edgeFinset.1 he
    obtain ⟨⟨u, v⟩, rfl⟩ := Sym2.mk_surjective e
    rcases (SimpleGraph.fromRel_adj F_dir.Adj u v).1 hadj |>.2 with huv | hvu
    · exact ⟨(u, v), Finset.mem_filter.2 ⟨Finset.mem_univ _, huv⟩, rfl⟩
    · exact ⟨(v, u), Finset.mem_filter.2 ⟨Finset.mem_univ _, hvu⟩, Sym2.eq_swap⟩
  · intro p _; simp

variable [DecidableEq V]

/-- Every commodity `x i` of a feasible LP solution is an `s i`-preflow. -/
theorem isPreflow_of_isLPFeasible {k : ℕ} {s t : Fin k → V}
    {x : Fin k → V × V → ℝ} {z : Fin k → V → ℝ} (hLP : IsLPFeasible s t x z) (i : Fin k) :
    IsPreflow (bidirectedComplete V) (s i) (x i) where
  nonneg := hLP.x_nonneg i
  support := by
    intro p hna
    rcases p with ⟨u, v⟩
    dsimp only at hna
    rw [bidirectedComplete_adj, not_not] at hna
    subst hna
    exact hLP.x_loopless i u
  excess := by
    intro v hvs
    by_cases hvt : v = t i
    · rw [hvt, hLP.out_dst i, hLP.in_dst i]; norm_num
    · rw [hLP.conserve i v hvs hvt]

/-- Net flow entering any vertex subset `U` under commodity `x i`. -/
theorem inCutSum_sub_outCutSum_of_isLPFeasible {k : ℕ} {s t : Fin k → V}
    (hdist : DistinctEndpoints s t) {x : Fin k → V × V → ℝ} {z : Fin k → V → ℝ}
    (hLP : IsLPFeasible s t x z) (i : Fin k) (U : Finset V) :
    inCutSum (bidirectedComplete V) (x i) U - outCutSum (bidirectedComplete V) (x i) U =
      (if t i ∈ U then (1 : ℝ) else 0) - if s i ∈ U then 1 else 0 := by
  rw [inCutSum_sub_outCutSum_eq_sum_deg_diff (hLP.x_loopless i) U]
  have hterm : ∀ v : V,
      inDegSum (bidirectedComplete V) (x i) v - outDegSum (bidirectedComplete V) (x i) v =
        (if v = t i then (1 : ℝ) else 0) - if v = s i then 1 else 0 := by
    intro v
    have hst : s i ≠ t i := hdist.disjoint i i
    by_cases hvs : v = s i
    · subst hvs; rw [hLP.in_src i, hLP.out_src i]; simp [hst]
    · by_cases hvt : v = t i
      · subst hvt; rw [hLP.in_dst i, hLP.out_dst i]; simp [hvs]
      · rw [hLP.conserve i v hvs hvt]; simp [hvs, hvt]
  simp_rw [hterm, Finset.sum_sub_distrib]
  have hs1 : (∑ v ∈ U, if v = t i then (1 : ℝ) else 0) = if t i ∈ U then 1 else 0 := by
    rw [← Finset.sum_filter]
    by_cases h : t i ∈ U
    · have hf : U.filter (fun v ↦ v = t i) = {t i} := by
        ext v; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun hv ↦ hv.2, fun hEq ↦ ⟨hEq ▸ h, hEq⟩⟩
      simp [h, hf]
    · have hf : U.filter (fun v ↦ v = t i) = ∅ := by
        ext v; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hv hEq; exact h (hEq ▸ hv)
      simp [h, hf]
  have hs2 : (∑ v ∈ U, if v = s i then (1 : ℝ) else 0) = if s i ∈ U then 1 else 0 := by
    rw [← Finset.sum_filter]
    by_cases h : s i ∈ U
    · have hf : U.filter (fun v ↦ v = s i) = {s i} := by
        ext v; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun hv ↦ hv.2, fun hEq ↦ ⟨hEq ▸ h, hEq⟩⟩
      simp [h, hf]
    · have hf : U.filter (fun v ↦ v = s i) = ∅ := by
        ext v; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hv hEq; exact h (hEq ▸ hv)
      simp [h, hf]
  rw [hs1, hs2]

/-- Every commodity `x i` has unit `s i`-`t i` connectivity. -/
theorem rootConnectivity_dst_eq_one {k : ℕ} {s t : Fin k → V} (hdist : DistinctEndpoints s t)
    {x : Fin k → V × V → ℝ} {z : Fin k → V → ℝ} (hLP : IsLPFeasible s t x z) (i : Fin k) :
    rootConnectivity (bidirectedComplete V) (s i) (x i) (t i) = 1 := by
  have hts : t i ≠ s i := (hdist.disjoint i i).symm
  refine le_antisymm ?_ ?_
  · have h1 := rootConnectivity_le_inCutSum (D := bidirectedComplete V) (r := s i) (v := t i)
      (x i) (S := {t i}) (Finset.mem_singleton_self _) (by simp [hts.symm])
    rwa [← inDegSum_eq, hLP.in_dst i] at h1
  · rw [le_rootConnectivity_iff hts]
    intro U htU hsU
    have hbal := inCutSum_sub_outCutSum_of_isLPFeasible hdist hLP i U
    simp only [htU, hsU, ↓reduceIte, sub_zero] at hbal
    have hout_nn : 0 ≤ outCutSum (bidirectedComplete V) (x i) U := by
      classical
      rw [outCutSum_eq_sum]
      exact Finset.sum_nonneg fun p _ ↦ hLP.x_nonneg i p
    linarith

/-- For every non-terminal `v ∉ T`, `z i v ≤ rootConnectivity ... v`. -/
theorem z_le_rootConnectivity {k : ℕ} {s t : Fin k → V}
    {x : Fin k → V × V → ℝ} {z : Fin k → V → ℝ} (hLP : IsLPFeasible s t x z)
    (i : Fin k) {v : V} (hv : v ∉ terminalSet s t) :
    z i v ≤ rootConnectivity (bidirectedComplete V) (s i) (x i) v := by
  have hvs : v ≠ s i := fun h ↦ hv (mem_terminalSet.2 (Or.inl ⟨i, h.symm⟩))
  rw [le_rootConnectivity_iff hvs]
  exact fun S hvS hsS ↦ hLP.cut_nonterm i v hv S hvS hsS

/-- Every vertex has `s i`-connectivity at most `1` under commodity `x i`. -/
theorem rootConnectivity_le_one {k : ℕ} {s t : Fin k → V}
    {x : Fin k → V × V → ℝ} {z : Fin k → V → ℝ} (hLP : IsLPFeasible s t x z)
    (i : Fin k) (v : V) :
    rootConnectivity (bidirectedComplete V) (s i) (x i) v ≤ 1 := by
  classical
  by_cases hvs : v = s i
  · rw [hvs, rootConnectivity_self]
  · have h1 := rootConnectivity_le_inCutSum (D := bidirectedComplete V) (r := s i) (v := v)
      (x i) (S := Finset.univ.erase (s i)) (Finset.mem_erase.2 ⟨hvs, Finset.mem_univ _⟩)
      (Finset.notMem_erase _ _)
    have heq : inCutSum (bidirectedComplete V) (x i) (Finset.univ.erase (s i)) =
        outDegSum (bidirectedComplete V) (x i) (s i) := by
      rw [inCutSum_eq_sum, outDegSum_eq, outCutSum_eq_sum]
      congr 1; ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, bidirectedComplete_adj,
        Finset.mem_erase, Finset.mem_singleton, not_not]
    rw [heq, hLP.out_src i] at h1
    exact h1

/-- Since `x i` is a unit `s i`-`t i` flow, `c (s i) (t i)` is at most the arc cost of `x i`
(`main.tex:364`). -/
theorem cost_dst_le_arcVecCost {k : ℕ} {c : V → V → ℝ} (hc : IsPseudometric c)
    {s t : Fin k → V} (hdist : DistinctEndpoints s t)
    {x : Fin k → V × V → ℝ} {z : Fin k → V → ℝ} (hLP : IsLPFeasible s t x z) (i : Fin k) :
    c (s i) (t i) ≤ arcVecCost (bidirectedComplete V) c (x i) := by
  classical
  have hpf := isPreflow_of_isLPFeasible hLP i
  have hle1 : ∀ v, v ≠ s i → rootConnectivity (bidirectedComplete V) (s i) (x i) v ≤ 1 :=
    fun v _ ↦ rootConnectivity_le_one hLP i v
  obtain ⟨q, B, lam, hB, hlam_nn, hlam_sum, hlam_arc, hlam_cov⟩ :=
    exists_branching_decomposition_of_preflow hpf hle1
  have hcov_t : 1 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ t i ∈ branchingVerts (s i) (B j)),
      lam j := by
    rw [← rootConnectivity_dst_eq_one hdist hLP i]
    exact hlam_cov (t i)
  have hpos_cov : ∀ j : Fin q, 0 < lam j → t i ∈ branchingVerts (s i) (B j) := by
    intro j hj
    by_contra hnot
    have hsub : (Finset.univ : Finset (Fin q)).filter
        (fun l ↦ t i ∈ branchingVerts (s i) (B l)) ⊆ Finset.univ.erase j := by
      intro l hl
      refine Finset.mem_erase.2 ⟨fun hEq ↦ hnot (hEq ▸ (Finset.mem_filter.1 hl).2),
        Finset.mem_univ _⟩
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun l _ _ ↦ hlam_nn l)
    have her : ∑ l ∈ (Finset.univ : Finset (Fin q)).erase j, lam l = 1 - lam j := by
      linarith [Finset.add_sum_erase (Finset.univ : Finset (Fin q)) lam (Finset.mem_univ j)]
    linarith
  have hbr_ge : ∀ j : Fin q, 0 < lam j → c (s i) (t i) ≤ digraphArcCost c (B j) := by
    intro j hj
    obtain ⟨P, hPh, hPl, _, hPcost⟩ := branching_to_path hc (hB j) (hpos_cov j hj)
    have htri := cost_head_last_le_pathCost' hc hPh hPl
    linarith
  have havg_le : ∑ j : Fin q, lam j * digraphArcCost c (B j) ≤
      arcVecCost (bidirectedComplete V) c (x i) := by
    rw [arcVecCost_eq_sum]
    have hL : ∑ j : Fin q, lam j * digraphArcCost c (B j) =
        ∑ p ∈ (Finset.univ : Finset (V × V)).filter (fun p ↦ (bidirectedComplete V).Adj p.1 p.2),
          c p.1 p.2 * ∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ (B j).Adj p.1 p.2), lam j := by
      calc
        ∑ j : Fin q, lam j * digraphArcCost c (B j)
          = ∑ j : Fin q, ∑ p ∈ (Finset.univ : Finset (V × V)).filter
                (fun p ↦ (bidirectedComplete V).Adj p.1 p.2),
              if (B j).Adj p.1 p.2 then lam j * c p.1 p.2 else 0 := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [digraphArcCost_eq_sum, Finset.mul_sum, ← Finset.sum_filter]
              refine Finset.sum_congr ?_ fun _ _ ↦ rfl
              ext p
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun h ↦ ⟨(hB j).le h, h⟩, fun h ↦ h.2⟩
        _ = ∑ p ∈ (Finset.univ : Finset (V × V)).filter
                (fun p ↦ (bidirectedComplete V).Adj p.1 p.2),
              c p.1 p.2 * ∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ (B j).Adj p.1 p.2), lam j := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              rw [Finset.sum_filter, Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
    rw [hL]
    exact Finset.sum_le_sum fun p _ ↦
      mul_le_mul_of_nonneg_left (hlam_arc p.1 p.2) (hc.nonneg p.1 p.2)
  calc
    c (s i) (t i) = ∑ j : Fin q, lam j * c (s i) (t i) := by
      rw [← Finset.sum_mul, hlam_sum, one_mul]
    _ ≤ ∑ j : Fin q, lam j * digraphArcCost c (B j) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        by_cases hpos : 0 < lam j
        · exact mul_le_mul_of_nonneg_left (hbr_ge j hpos) hpos.le
        · have h0 : lam j = 0 := le_antisymm (not_lt.1 hpos) (hlam_nn j)
          rw [h0, zero_mul, zero_mul]
    _ ≤ arcVecCost (bidirectedComplete V) c (x i) := havg_le

/-- Sum of direct endpoint distances is at most the LP objective: `Δ ≤ OPT_LP` (`main.tex:364`). -/
theorem directCost_le_lpObj {k : ℕ} {c : V → V → ℝ} (hc : IsPseudometric c)
    {s t : Fin k → V} (hdist : DistinctEndpoints s t)
    {x : Fin k → V × V → ℝ} {z : Fin k → V → ℝ} (hLP : IsLPFeasible s t x z) :
    directCost c s t ≤ lpObj c x := by
  rw [directCost_eq_sum, lpObj_eq_sum]
  exact Finset.sum_le_sum fun i _ ↦ cost_dst_le_arcVecCost hc hdist hLP i

/-- Existence of `τ ∈ [0, 1]` satisfying `(1 - τ) * OPT_LP = Δ` (`main.tex:364`). -/
theorem exists_tau_of_lp {k : ℕ} {c : V → V → ℝ} (hc : IsPseudometric c)
    {s t : Fin k → V} (hdist : DistinctEndpoints s t)
    {x : Fin k → V × V → ℝ} {z : Fin k → V → ℝ} (hLP : IsLPFeasible s t x z) :
    ∃ τ : ℝ, 0 ≤ τ ∧ τ ≤ 1 ∧ (1 - τ) * lpObj c x = directCost c s t := by
  have hnn : 0 ≤ directCost c s t := directCost_nonneg hc.nonneg s t
  have hle : directCost c s t ≤ lpObj c x := directCost_le_lpObj hc hdist hLP
  by_cases h0 : lpObj c x = 0
  · refine ⟨0, le_rfl, zero_le_one, ?_⟩
    rw [h0] at hle ⊢
    linarith
  · have hpos : 0 < lpObj c x := lt_of_le_of_ne (hnn.trans hle) (Ne.symm h0)
    refine ⟨1 - directCost c s t / lpObj c x, ?_, ?_, ?_⟩
    · have hdiv : directCost c s t / lpObj c x ≤ 1 := (div_le_one hpos).2 hle
      linarith
    · have hdiv : 0 ≤ directCost c s t / lpObj c x := div_nonneg hnn hpos.le
      linarith
    · field_simp [hpos.ne']
      ring

/-- **LP lower bound on `c_T`** (`main.tex:331`): `minRootedForestCost ⊤ c T ≤ lpObj c x` via
Lemma 2 (`lem:mcdsf`, `exists_directedRootedSpanningForest_cost_le`). -/
theorem minRootedForestCost_le_lpObj {k : ℕ} (hk : 0 < k) {c : V → V → ℝ} (hc : IsPseudometric c)
    {s t : Fin k → V} {x : Fin k → V × V → ℝ} {z : Fin k → V → ℝ}
    (hLP : IsLPFeasible s t x z) :
    minRootedForestCost ⊤ (edgeCostOfMetric c hc) (terminalSet s t) ≤ lpObj c x := by
  classical
  let T := terminalSet s t
  have hT_ne : T.Nonempty := ⟨s ⟨0, hk⟩, mem_terminalSet.2 (Or.inl ⟨⟨0, hk⟩, rfl⟩)⟩
  let xSum : V × V → ℝ := fun p ↦ ∑ i : Fin k, x i p
  have hxSum_mem : xSum ∈ bidirectedCutPolyhedron (bidirectedComplete V) T := by
    rw [mem_bidirectedCutPolyhedron]
    refine ⟨fun p ↦ Finset.sum_nonneg fun i _ ↦ hLP.x_nonneg i p, fun p hna ↦ ?_, ?_⟩
    · rcases p with ⟨u, v⟩
      dsimp only at hna
      rw [bidirectedComplete_adj, not_not] at hna
      subst hna
      exact Finset.sum_eq_zero fun i _ ↦ hLP.x_loopless i u
    · intro U hUne hdisj
      obtain ⟨v, hvU⟩ := hUne
      have hvT : v ∉ T := Finset.disjoint_left.1 hdisj hvU
      have hcut_eq : inCutSum (bidirectedComplete V) xSum U =
          ∑ i : Fin k, inCutSum (bidirectedComplete V) (x i) U := by
        simp_rw [inCutSum_eq_sum]
        exact Finset.sum_comm
      rw [hcut_eq, ← hLP.cover_nonterm v hvT]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hsi_notU : s i ∉ U := fun h ↦
        (Finset.disjoint_left.1 hdisj h) (mem_terminalSet.2 (Or.inl ⟨i, rfl⟩))
      exact hLP.cut_nonterm i v hvT U hvU hsi_notU
  obtain ⟨F_dir, hF_dir, hF_cost⟩ :=
    exists_directedRootedSpanningForest_cost_le hxSum_mem hc.nonneg
  obtain ⟨F, hF, hF_eq⟩ := undirected_of_directedRootedSpanningForest hc hF_dir
  have hcost_xSum : arcVecCost (bidirectedComplete V) c xSum = lpObj c x := by
    rw [arcVecCost_eq_sum, lpObj_eq_sum]
    simp_rw [arcVecCost_eq_sum, xSum, Finset.mul_sum]
    exact Finset.sum_comm
  have : Nonempty V := ⟨s ⟨0, hk⟩⟩
  have hmin := exists_isMinRootedSpanningForest (G := (⊤ : SimpleGraph V))
    (edgeCostOfMetric c hc)
    (exists_isRootedSpanningForest_of_connected SimpleGraph.connected_top hT_ne)
  have hle := minRootedForestCost_le hF hmin
  linarith

end LPProperties

section LPValidityAndAttainment

private theorem exists_crossing_pair_of_walk {V : Type*} {U : Finset V} :
    ∀ {w : List V} {a b : V}, w.head? = some a → a ∉ U → b ∈ w → b ∈ U →
      ∃ p ∈ w.consecutivePairs, p.1 ∉ U ∧ p.2 ∈ U
  | [], _, _, ha, _, _, _ => by simp at ha
  | [x], a, b, ha, haU, hbw, hbU => by
    simp only [List.head?_cons, Option.some.injEq] at ha
    subst ha
    rcases List.mem_singleton.1 hbw with rfl
    exact (haU hbU).elim
  | x :: y :: rest, a, b, ha, haU, hbw, hbU => by
    simp only [List.head?_cons, Option.some.injEq] at ha
    subst ha
    by_cases hyU : y ∈ U
    · exact ⟨(x, y), by rw [List.consecutivePairs_cons_cons]; exact List.mem_cons_self, haU, hyU⟩
    · rcases List.mem_cons.1 hbw with rfl | hb'
      · exact (haU hbU).elim
      · obtain ⟨p, hp, h1, h2⟩ := exists_crossing_pair_of_walk (w := y :: rest) rfl hyU hb' hbU
        exact ⟨p, by rw [List.consecutivePairs_cons_cons]; exact List.mem_cons_of_mem _ hp, h1, h2⟩

private theorem card_in_consecutivePairs_of_nodup {V : Type*} [DecidableEq V] :
    ∀ {w : List V}, w.Nodup → w ≠ [] → ∀ v : V,
      (w.consecutivePairs.toFinset.filter fun p ↦ p.2 = v).card =
        if v ∈ w ∧ w.head? ≠ some v then 1 else 0
  | [], _, hne, _ => (hne rfl).elim
  | [a], _, _, v => by
    have hcp : ([a] : List V).consecutivePairs = [] := rfl
    simp only [hcp, List.toFinset_nil, Finset.filter_empty, Finset.card_empty, List.mem_singleton,
      List.head?_cons, ne_eq, Option.some.injEq]
    split_ifs with h
    · exact (h.2 h.1.symm).elim
    · rfl
  | a :: b :: rest, hnd, _, v => by
    rw [List.nodup_cons] at hnd
    have ih := card_in_consecutivePairs_of_nodup hnd.2 (List.cons_ne_nil b rest) v
    have hmem_iff : ∀ p : V × V, p ∈ (a :: b :: rest).consecutivePairs.toFinset ↔
        p = (a, b) ∨ p ∈ (b :: rest).consecutivePairs.toFinset := by
      intro p
      simp [List.consecutivePairs_cons_cons]
    have hnot_ab : (a, b) ∉ (b :: rest).consecutivePairs.toFinset := by
      intro hmem
      have h1 := (Cslib.Algorithms.Lean.Euler.mem_of_mem_consecutivePairs
        (List.mem_toFinset.1 hmem)).1
      exact hnd.1 h1
    have hfilt : ((a :: b :: rest).consecutivePairs.toFinset.filter fun p ↦ p.2 = v) =
        (if b = v then {(a, b)} else ∅) ∪
          ((b :: rest).consecutivePairs.toFinset.filter fun p ↦ p.2 = v) := by
      ext p
      simp only [Finset.mem_filter, hmem_iff, Finset.mem_union]
      split_ifs with hbv
      · subst hbv; simp only [Finset.mem_singleton]; constructor
        · rintro ⟨rfl | h2, hEq⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨h2, hEq⟩
        · rintro (rfl | ⟨h2, hEq⟩)
          · exact ⟨Or.inl rfl, rfl⟩
          · exact ⟨Or.inr h2, hEq⟩
      · simp only [Finset.notMem_empty, false_or]; constructor
        · rintro ⟨rfl | h2, hEq⟩
          · exact (hbv hEq).elim
          · exact ⟨h2, hEq⟩
        · rintro ⟨h2, hEq⟩; exact ⟨Or.inr h2, hEq⟩
    rw [hfilt, Finset.card_union_of_disjoint]
    · rw [ih]
      by_cases hbv : b = v
      · subst hbv
        have hab : a ≠ b := fun h ↦ hnd.1 (h ▸ List.mem_cons_self)
        simp [hab]
      · by_cases hav : a = v
        · subst hav
          have hnot_in : a ∉ b :: rest := hnd.1
          simp [hbv, hnot_in]
        · simp [hbv, hav, Ne.symm hav]
    · rw [Finset.disjoint_left]
      intro p hp1 hp2
      split_ifs at hp1 with hbv
      · rw [Finset.mem_singleton.1 hp1] at hp2
        exact hnot_ab (Finset.mem_filter.1 hp2).1
      · exact (Finset.notMem_empty p hp1).elim

private theorem card_out_consecutivePairs_of_nodup {V : Type*} [DecidableEq V] :
    ∀ {w : List V}, w.Nodup → w ≠ [] → ∀ v : V,
      (w.consecutivePairs.toFinset.filter fun p ↦ p.1 = v).card =
        if v ∈ w ∧ w.getLast? ≠ some v then 1 else 0
  | [], _, hne, _ => (hne rfl).elim
  | [a], _, _, v => by
    have hcp : ([a] : List V).consecutivePairs = [] := rfl
    simp only [hcp, List.toFinset_nil, Finset.filter_empty, Finset.card_empty, List.mem_singleton,
      List.getLast?_singleton, ne_eq, Option.some.injEq]
    split_ifs with h
    · exact (h.2 h.1.symm).elim
    · rfl
  | a :: b :: rest, hnd, _, v => by
    rw [List.nodup_cons] at hnd
    have ih := card_out_consecutivePairs_of_nodup hnd.2 (List.cons_ne_nil b rest) v
    have hnot_ab : (a, b) ∉ (b :: rest).consecutivePairs.toFinset := by
      intro hmem
      have h1 := (Cslib.Algorithms.Lean.Euler.mem_of_mem_consecutivePairs
        (List.mem_toFinset.1 hmem)).1
      exact hnd.1 h1
    have hfilt : ((a :: b :: rest).consecutivePairs.toFinset.filter fun p ↦ p.1 = v) =
        (if a = v then {(a, b)} else ∅) ∪
          ((b :: rest).consecutivePairs.toFinset.filter fun p ↦ p.1 = v) := by
      ext p
      simp only [Finset.mem_filter, List.consecutivePairs_cons_cons, List.toFinset_cons,
        Finset.mem_insert, Finset.mem_union]
      split_ifs with hav
      · subst hav; simp only [Finset.mem_singleton]; constructor
        · rintro ⟨rfl | h2, hEq⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨h2, hEq⟩
        · rintro (rfl | ⟨h2, hEq⟩)
          · exact ⟨Or.inl rfl, rfl⟩
          · exact ⟨Or.inr h2, hEq⟩
      · simp only [Finset.notMem_empty, false_or]; constructor
        · rintro ⟨rfl | h2, hEq⟩
          · exact (hav hEq).elim
          · exact ⟨h2, hEq⟩
        · rintro ⟨h2, hEq⟩; exact ⟨Or.inr h2, hEq⟩
    rw [hfilt, Finset.card_union_of_disjoint]
    · rw [ih]
      by_cases hav : a = v
      · subst hav
        have hnot_in : a ∉ b :: rest := hnd.1
        have hlast_ne : (b :: rest).getLast? ≠ some a := fun h ↦
          hnot_in (List.mem_of_mem_getLast? h)
        simp [hnot_in, hlast_ne]
      · simp [hav, Ne.symm hav]
    · rw [Finset.disjoint_left]
      intro p hp1 hp2
      split_ifs at hp1 with hav
      · rw [Finset.mem_singleton.1 hp1] at hp2
        exact hnot_ab (Finset.mem_filter.1 hp2).1
      · exact (Finset.notMem_empty p hp1).elim

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **LP validity for `k`-TSPP** (`main.tex:167-175`): for any feasible `k`-TSPP solution on an
instance with distinct endpoints, shortcutting gives a feasible `(LP-kTSPP)` solution of cost at
most `ktsppCost c paths`. -/
theorem exists_lpFeasible_of_ktspp {k : ℕ} {c : V → V → ℝ} (hc : IsPseudometric c)
    {s t : Fin k → V} (hdist : DistinctEndpoints s t)
    {paths : Fin k → List V} (hsol : IsKTSPPSolution s t paths) :
    ∃ (x : Fin k → V × V → ℝ) (z : Fin k → V → ℝ),
      IsLPFeasible s t x z ∧ lpObj c x ≤ ktsppCost c paths := by
  classical
  let owner : V → Fin k := fun v ↦ (hsol.covers v).choose
  have howner : ∀ v : V, v ∈ paths (owner v) := fun v ↦ (hsol.covers v).choose_spec
  have hdecomp : ∀ i : Fin k, ∃ mid : List V, paths i = s i :: (mid ++ [t i]) := by
    intro i
    obtain ⟨tail, htail⟩ := List.head?_eq_some_iff.1 (hsol.head i)
    have htail_ne : tail ≠ [] := by
      intro h0
      rw [h0] at htail
      have hl := hsol.last i
      rw [htail, List.getLast?_singleton, Option.some.injEq] at hl
      exact hdist.disjoint i i hl
    obtain ⟨mid, hmid⟩ := List.getLast?_eq_some_iff.1 (by
      have hl := hsol.last i
      rwa [htail, List.getLast?_cons_of_ne_nil htail_ne] at hl)
    exact ⟨mid, by rw [htail, hmid]⟩
  let mid : Fin k → List V := fun i ↦ (hdecomp i).choose
  have hmid_eq : ∀ i, paths i = s i :: (mid i ++ [t i]) := fun i ↦ (hdecomp i).choose_spec
  let clean : Fin k → List V := fun i ↦
    ((mid i).filter fun v ↦ decide (v ∉ terminalSet s t ∧ owner v = i)).dedup
  let Q : Fin k → List V := fun i ↦ s i :: (clean i ++ [t i])
  have hQ_sub : ∀ i, (Q i).Sublist (paths i) := fun i ↦ by
    rw [hmid_eq i]
    exact List.Sublist.cons_cons (s i)
      (((List.dedup_sublist _).trans (List.filter_sublist)).append (List.Sublist.refl [t i]))
  have hQ_head : ∀ i, (Q i).head? = some (s i) := fun _ ↦ rfl
  have hQ_last : ∀ i, (Q i).getLast? = some (t i) := fun i ↦ by
    dsimp only [Q]
    rw [List.getLast?_cons_of_ne_nil (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)),
      List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton]
  have hQ_cost : ∀ i, pathCost c (Q i) ≤ pathCost c (paths i) := fun i ↦
    pathCost_le_of_sublist_endpoints hc (hQ_sub i)
      ((hQ_head i).trans (hsol.head i).symm) ((hQ_last i).trans (hsol.last i).symm)
  have hQ_nodup : ∀ i, (Q i).Nodup := by
    intro i
    have hclean_nd : (clean i).Nodup := List.nodup_dedup _
    have hs_not : s i ∉ clean i := by
      intro h
      have h1 := (List.mem_filter.1 (List.mem_dedup.1 h)).2
      simp only [decide_eq_true_eq] at h1
      exact h1.1 (mem_terminalSet.2 (Or.inl ⟨i, rfl⟩))
    have ht_not : t i ∉ clean i := by
      intro h
      have h1 := (List.mem_filter.1 (List.mem_dedup.1 h)).2
      simp only [decide_eq_true_eq] at h1
      exact h1.1 (mem_terminalSet.2 (Or.inr ⟨i, rfl⟩))
    have hst : s i ≠ t i := hdist.disjoint i i
    rw [show Q i = s i :: (clean i ++ [t i]) from rfl, List.nodup_cons]
    refine ⟨by simp [hs_not, hst], ?_⟩
    rw [List.nodup_append]
    exact ⟨hclean_nd, List.nodup_singleton _,
      fun x hx y hy hEq ↦ ht_not (List.mem_singleton.1 hy ▸ hEq ▸ hx)⟩
  have hQ_nonterm : ∀ i v, v ∉ terminalSet s t → (v ∈ Q i ↔ owner v = i) := by
    intro i v hvT
    have hvs : v ≠ s i := fun h ↦ hvT (mem_terminalSet.2 (Or.inl ⟨i, h.symm⟩))
    have hvt : v ≠ t i := fun h ↦ hvT (mem_terminalSet.2 (Or.inr ⟨i, h.symm⟩))
    have hmemQ : v ∈ Q i ↔ v ∈ clean i := by simp [Q, hvs, hvt]
    rw [hmemQ]
    simp only [clean, List.mem_dedup, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨_, _, hown⟩; exact hown
    · rintro rfl
      have hmem : v ∈ paths (owner v) := howner v
      rw [hmid_eq (owner v), List.mem_cons, List.mem_append, List.mem_singleton] at hmem
      rcases hmem with h1 | h2 | h3
      · exact (hvs h1).elim
      · exact ⟨h2, hvT, rfl⟩
      · exact (hvt h3).elim
  let x : Fin k → V × V → ℝ := fun i p ↦ if p ∈ (Q i).consecutivePairs.toFinset then 1 else 0
  let z : Fin k → V → ℝ := fun i v ↦ if v ∈ Q i then 1 else 0
  have hx_loopless : ∀ i v, x i (v, v) = 0 := by
    intro i v
    dsimp only [x]
    have hnot : (v, v) ∉ (Q i).consecutivePairs.toFinset := by
      intro hmem
      have hcp := List.mem_toFinset.1 hmem
      have hnd := hQ_nodup i
      generalize hL : Q i = L at hcp hnd
      clear hL
      induction L with
      | nil => simp [List.consecutivePairs] at hcp
      | cons a l ih =>
        cases l with
        | nil => simp [List.consecutivePairs] at hcp
        | cons b bs =>
          rw [List.nodup_cons] at hnd
          rw [List.consecutivePairs_cons_cons] at hcp
          rcases List.mem_cons.1 hcp with hEq | hcp'
          · injection hEq with h1 h2
            exact hnd.1 (by rw [← h1, h2]; exact List.mem_cons_self)
          · exact ih hcp' hnd.2
    simp [hnot]
  have hx_inDeg : ∀ i v, inDegSum (bidirectedComplete V) (x i) v =
      if v ∈ Q i ∧ (Q i).head? ≠ some v then 1 else 0 := by
    intro i v
    rw [inDegSum_eq, inCutSum_eq_sum]
    have hfilt : ((Finset.univ : Finset (V × V)).filter
        fun p ↦ (bidirectedComplete V).Adj p.1 p.2 ∧ p.1 ∉ ({v} : Finset V) ∧
          p.2 ∈ ({v} : Finset V)) =
        (Finset.univ : Finset (V × V)).filter (fun p ↦ p.1 ≠ v ∧ p.2 = v) := by
      ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, bidirectedComplete_adj,
        Finset.mem_singleton]
      constructor
      · rintro ⟨_, h1, rfl⟩; exact ⟨h1, rfl⟩
      · rintro ⟨h1, rfl⟩; exact ⟨h1, h1, rfl⟩
    rw [hfilt]
    have hsum_eq : ∑ p ∈ (Finset.univ : Finset (V × V)).filter (fun p ↦ p.1 ≠ v ∧ p.2 = v), x i p =
        (((Q i).consecutivePairs.toFinset.filter fun p ↦ p.2 = v).card : ℝ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum]
      simp only [Nat.cast_one, x]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨_, h2⟩, hcp⟩; exact ⟨hcp, h2⟩
      · rintro ⟨hcp, h2⟩
        have hne : p.1 ≠ v := by
          intro hEq
          have h0 := hx_loopless i v
          have hpv : p = (v, v) := Prod.ext hEq h2
          simp only [x, List.mem_toFinset, ite_eq_right_iff, one_ne_zero, imp_false] at h0
          exact h0 (hpv ▸ List.mem_toFinset.1 hcp)
        exact ⟨⟨hne, h2⟩, hcp⟩
    rw [hsum_eq, card_in_consecutivePairs_of_nodup (hQ_nodup i) (List.cons_ne_nil _ _) v]
    split_ifs <;> simp
  have hx_outDeg : ∀ i v, outDegSum (bidirectedComplete V) (x i) v =
      if v ∈ Q i ∧ (Q i).getLast? ≠ some v then 1 else 0 := by
    intro i v
    rw [outDegSum_eq, outCutSum_eq_sum]
    have hfilt : ((Finset.univ : Finset (V × V)).filter
        fun p ↦ (bidirectedComplete V).Adj p.1 p.2 ∧ p.1 ∈ ({v} : Finset V) ∧
          p.2 ∉ ({v} : Finset V)) =
        (Finset.univ : Finset (V × V)).filter (fun p ↦ p.1 = v ∧ p.2 ≠ v) := by
      ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, bidirectedComplete_adj,
        Finset.mem_singleton]
      constructor
      · rintro ⟨_, rfl, h2⟩; exact ⟨rfl, h2⟩
      · rintro ⟨rfl, h2⟩; exact ⟨h2.symm, rfl, h2⟩
    rw [hfilt]
    have hsum_eq : ∑ p ∈ (Finset.univ : Finset (V × V)).filter (fun p ↦ p.1 = v ∧ p.2 ≠ v), x i p =
        (((Q i).consecutivePairs.toFinset.filter fun p ↦ p.1 = v).card : ℝ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum]
      simp only [Nat.cast_one, x]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨h1, _⟩, hcp⟩; exact ⟨hcp, h1⟩
      · rintro ⟨hcp, h1⟩
        have hne : p.2 ≠ v := by
          intro hEq
          have h0 := hx_loopless i v
          have hpv : p = (v, v) := Prod.ext h1 hEq
          simp only [x, List.mem_toFinset, ite_eq_right_iff, one_ne_zero, imp_false] at h0
          exact h0 (hpv ▸ List.mem_toFinset.1 hcp)
        exact ⟨⟨h1, hne⟩, hcp⟩
    rw [hsum_eq, card_out_consecutivePairs_of_nodup (hQ_nodup i) (List.cons_ne_nil _ _) v]
    split_ifs <;> simp
  have hLP : IsLPFeasible s t x z := by
    refine ⟨fun i p ↦ by dsimp [x]; split_ifs <;> norm_num, hx_loopless,
      fun i v ↦ by dsimp [z]; split_ifs <;> norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      rw [hx_outDeg, hQ_last i]
      have hs_mem : s i ∈ Q i := List.mem_cons_self
      have hne : t i ≠ s i := (hdist.disjoint i i).symm
      simp [hs_mem, hne]
    · intro i
      rw [hx_inDeg, hQ_head i]
      have ht_mem : t i ∈ Q i := by simp [Q]
      have hne : s i ≠ t i := hdist.disjoint i i
      simp [ht_mem, hne]
    · intro i; rw [hx_inDeg, hQ_head i]; simp
    · intro i; rw [hx_outDeg, hQ_last i]; simp
    · intro i v hvs hvt
      rw [hx_inDeg, hx_outDeg, hQ_head i, hQ_last i]
      simp [Ne.symm hvs, Ne.symm hvt]
    · intro i v hvT
      have hvs : v ≠ s i := fun h ↦ hvT (mem_terminalSet.2 (Or.inl ⟨i, h.symm⟩))
      rw [hx_inDeg, hQ_head i]
      simp [z, Ne.symm hvs]
    · intro i v _ U hvU hsU
      dsimp only [z]
      by_cases hvQ : v ∈ Q i
      · simp only [hvQ, ↓reduceIte]
        obtain ⟨p, hp, h1, h2⟩ := exists_crossing_pair_of_walk (hQ_head i) hsU hvQ hvU
        rw [inCutSum_eq_sum]
        have hne : p.1 ≠ p.2 := fun h ↦ h1 (h ▸ h2)
        have hmem : p ∈ (Finset.univ : Finset (V × V)).filter
            (fun q ↦ (bidirectedComplete V).Adj q.1 q.2 ∧ q.1 ∉ U ∧ q.2 ∈ U) :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, (bidirectedComplete_adj p.1 p.2).2 hne, h1, h2⟩
        have hle := Finset.single_le_sum (f := x i)
          (fun q _ ↦ by dsimp [x]; split_ifs <;> norm_num) hmem
        have hxp : x i p = 1 := by simp [x, hp]
        rwa [hxp] at hle
      · simp only [hvQ, ↓reduceIte]
        rw [inCutSum_eq_sum]
        exact Finset.sum_nonneg fun q _ ↦ by dsimp [x]; split_ifs <;> norm_num
    · intro v hvT
      have hfilt : (Finset.univ : Finset (Fin k)).filter (fun i ↦ v ∈ Q i) = {owner v} := by
        ext i; simp [hQ_nonterm i v hvT, eq_comm]
      dsimp only [z]
      rw [← Finset.sum_filter, hfilt, Finset.sum_singleton]
  refine ⟨x, z, hLP, ?_⟩
  rw [lpObj_eq_sum, ktsppCost_eq_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have harc : arcVecCost (bidirectedComplete V) c (x i) = pathCost c (Q i) := by
    rw [arcVecCost_eq_sum]
    have hnd_cp : (Q i).consecutivePairs.Nodup := by
      have hmap : ∀ L : List V, L.consecutivePairs.map Prod.fst = L.dropLast := by
        intro L
        induction L with
        | nil => simp [List.consecutivePairs]
        | cons a l ih =>
          cases l with
          | nil => simp [List.consecutivePairs]
          | cons b bs => rw [List.consecutivePairs_cons_cons, List.map_cons, ih]; simp
      exact List.Nodup.of_map Prod.fst (hmap (Q i) ▸ (hQ_nodup i).sublist (List.dropLast_sublist _))
    have hpc : pathCost c (Q i) = ∑ p ∈ (Q i).consecutivePairs.toFinset, c p.1 p.2 := by
      have hsum : ∀ L : List V, pathCost c L = (L.consecutivePairs.map fun e ↦ c e.1 e.2).sum := by
        intro L
        induction L with
        | nil => simp [List.consecutivePairs]
        | cons a l ih =>
          cases l with
          | nil => simp [List.consecutivePairs]
          | cons b bs =>
            rw [pathCost_cons_cons, List.consecutivePairs_cons_cons, List.map_cons,
              List.sum_cons, ih]
      rw [hsum (Q i), List.sum_toFinset _ hnd_cp]
    rw [hpc]
    symm
    rw [← Finset.sum_subset (s₁ := (Q i).consecutivePairs.toFinset)
      (s₂ := (Finset.univ : Finset (V × V)).filter (fun p ↦ (bidirectedComplete V).Adj p.1 p.2))]
    · refine Finset.sum_congr rfl fun p hp ↦ by
        simp [x, List.mem_toFinset.1 hp]
    · intro p hp
      have hne : p.1 ≠ p.2 := by
        intro hEq
        have h0 := hx_loopless i p.1
        have hp' : p = (p.1, p.1) := Prod.ext rfl hEq.symm
        simp only [x, List.mem_toFinset, ite_eq_right_iff, one_ne_zero, imp_false] at h0
        exact h0 (hp' ▸ List.mem_toFinset.1 hp)
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (bidirectedComplete_adj p.1 p.2).2 hne⟩
    · intro p _ hpnot
      have hp' : p ∉ (Q i).consecutivePairs := fun h ↦ hpnot (List.mem_toFinset.2 h)
      simp [x, hp']
  rw [harc]
  exact hQ_cost i

/-- **LP optimum attainment**: whenever `(LP-kTSPP)` is feasible under nonnegative edge costs `c`,
there exists an optimal feasible solution `(x*, z*)` minimizing `lpObj c`. -/
theorem exists_opt_lp_solution {k : ℕ} {c : V → V → ℝ} (hc : ∀ u v, 0 ≤ c u v)
    {s t : Fin k → V} (hfeas : ∃ x z, IsLPFeasible s t x z) :
    ∃ (xStar : Fin k → V × V → ℝ) (zStar : Fin k → V → ℝ),
      IsLPFeasible s t xStar zStar ∧
      ∀ x z, IsLPFeasible s t x z → lpObj c xStar ≤ lpObj c x := by
  classical
  let κ := (Fin k × (V × V)) ⊕ (Fin k × V)
  let nonterm := { v : V // v ∉ terminalSet s t }
  let cutIdx := { q : Fin k × nonterm × Finset V // q.2.1.1 ∈ q.2.2 ∧ s q.1 ∉ q.2.2 }
  let consIdx := { q : Fin k × V // q.2 ≠ s q.1 ∧ q.2 ≠ t q.1 }
  -- Balanced sum tree of depth ≤ 4 indexing all linear constraints of `IsLPFeasible`.
  let ιL1 := (Fin k × (V × V)) ⊕ ((Fin k × V) ⊕ (Fin k × V))
  let ιL2 := ((Fin k ⊕ Fin k) ⊕ (Fin k ⊕ Fin k)) ⊕ ((Fin k ⊕ Fin k) ⊕ (Fin k ⊕ Fin k))
  let ιR1 := (consIdx ⊕ consIdx) ⊕ ((Fin k × nonterm) ⊕ (Fin k × nonterm))
  let ιR2 := cutIdx ⊕ (nonterm ⊕ nonterm)
  let ι := (ιL1 ⊕ ιL2) ⊕ (ιR1 ⊕ ιR2)
  let pack : (Fin k → V × V → ℝ) → (Fin k → V → ℝ) → (κ → ℝ) :=
    fun x z u ↦ match u with | Sum.inl (i, p) => x i p | Sum.inr (i, v) => z i v
  let inCoeff (i : Fin k) (U : Finset V) (u : κ) : ℝ :=
    match u with
    | Sum.inl (j, p) => if j = i ∧ p.1 ≠ p.2 ∧ p.1 ∉ U ∧ p.2 ∈ U then 1 else 0
    | Sum.inr _ => 0
  let outCoeff (i : Fin k) (U : Finset V) (u : κ) : ℝ :=
    match u with
    | Sum.inl (j, p) => if j = i ∧ p.1 ≠ p.2 ∧ p.1 ∈ U ∧ p.2 ∉ U then 1 else 0
    | Sum.inr _ => 0
  let zCoeff (i : Fin k) (v : V) (u : κ) : ℝ :=
    match u with | Sum.inl _ => 0 | Sum.inr (j, w) => if j = i ∧ w = v then 1 else 0
  let sumZCoeff (v : V) (u : κ) : ℝ :=
    match u with | Sum.inl _ => 0 | Sum.inr (_, w) => if w = v then 1 else 0
  let A : Matrix ι κ ℝ := fun row u ↦
    match row with
    | Sum.inl (Sum.inl (Sum.inl (i, p))) =>
        match u with | Sum.inl (j, q) => if j = i ∧ q = p then -1 else 0 | _ => 0
    | Sum.inl (Sum.inl (Sum.inr (Sum.inl (i, v)))) =>
        match u with | Sum.inl (j, q) => if j = i ∧ q = (v, v) then 1 else 0 | _ => 0
    | Sum.inl (Sum.inl (Sum.inr (Sum.inr (i, v)))) => -zCoeff i v u
    | Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl i)))) => outCoeff i {s i} u
    | Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr i)))) => -outCoeff i {s i} u
    | Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl i)))) => inCoeff i {t i} u
    | Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr i)))) => -inCoeff i {t i} u
    | Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl i)))) => inCoeff i {s i} u
    | Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr i)))) => -inCoeff i {s i} u
    | Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))) => outCoeff i {t i} u
    | Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))) => -outCoeff i {t i} u
    | Sum.inr (Sum.inl (Sum.inl (Sum.inl q))) =>
        inCoeff q.1.1 {q.1.2} u - outCoeff q.1.1 {q.1.2} u
    | Sum.inr (Sum.inl (Sum.inl (Sum.inr q))) =>
        outCoeff q.1.1 {q.1.2} u - inCoeff q.1.1 {q.1.2} u
    | Sum.inr (Sum.inl (Sum.inr (Sum.inl (i, v)))) => inCoeff i {v.1} u - zCoeff i v.1 u
    | Sum.inr (Sum.inl (Sum.inr (Sum.inr (i, v)))) => zCoeff i v.1 u - inCoeff i {v.1} u
    | Sum.inr (Sum.inr (Sum.inl q)) => zCoeff q.1.1 q.1.2.1.1 u - inCoeff q.1.1 q.1.2.2 u
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl v))) => sumZCoeff v.1 u
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr v))) => -sumZCoeff v.1 u
  let b : ι → ℝ := fun row ↦
    match row with
    | Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl _)))) => 1
    | Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr _)))) => -1
    | Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl _)))) => 1
    | Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr _)))) => -1
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => 1
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => -1
    | _ => 0
  let obj : κ → ℝ := fun u ↦
    match u with
    | Sum.inl (_, p) => if p.1 ≠ p.2 then -c p.1 p.2 else 0
    | Sum.inr _ => 0
  have hdot_in : ∀ (x : Fin k → V × V → ℝ) (z : Fin k → V → ℝ) (i : Fin k) (U : Finset V),
      (inCoeff i U) ⬝ᵥ pack x z = inCutSum (bidirectedComplete V) (x i) U := by
    intro x z i U
    simp only [dotProduct, κ, Fintype.sum_sum_type, inCoeff, pack, zero_mul, Finset.sum_const_zero,
      add_zero]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
    · rw [inCutSum_eq_sum, Finset.sum_filter]
      exact Finset.sum_congr rfl fun p _ ↦ by simp [bidirectedComplete_adj]
    · intro j _ hji; exact Finset.sum_eq_zero fun p _ ↦ by simp [hji]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hdot_out : ∀ (x : Fin k → V × V → ℝ) (z : Fin k → V → ℝ) (i : Fin k) (U : Finset V),
      (outCoeff i U) ⬝ᵥ pack x z = outCutSum (bidirectedComplete V) (x i) U := by
    intro x z i U
    simp only [dotProduct, κ, Fintype.sum_sum_type, outCoeff, pack, zero_mul, Finset.sum_const_zero,
      add_zero]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
    · rw [outCutSum_eq_sum, Finset.sum_filter]
      exact Finset.sum_congr rfl fun p _ ↦ by simp [bidirectedComplete_adj]
    · intro j _ hji; exact Finset.sum_eq_zero fun p _ ↦ by simp [hji]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hdot_z : ∀ (x : Fin k → V × V → ℝ) (z : Fin k → V → ℝ) (i : Fin k) (v : V),
      (zCoeff i v) ⬝ᵥ pack x z = z i v := by
    intro x z i v
    simp only [dotProduct, κ, Fintype.sum_sum_type, zCoeff, pack, zero_mul, Finset.sum_const_zero,
      zero_add]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single v]
      · simp
      · intro w _ hw; simp [hw]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro j _ hji; exact Finset.sum_eq_zero fun w _ ↦ by simp [hji]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hdot_sum_z : ∀ (x : Fin k → V × V → ℝ) (z : Fin k → V → ℝ) (v : V),
      (sumZCoeff v) ⬝ᵥ pack x z = ∑ i : Fin k, z i v := by
    intro x z v
    simp only [dotProduct, κ, Fintype.sum_sum_type, sumZCoeff, pack, zero_mul,
      Finset.sum_const_zero, zero_add]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single v]
    · simp
    · intro w _ hw; simp [hw]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hdot_obj : ∀ x z, obj ⬝ᵥ pack x z = -lpObj c x := by
    intro x z
    rw [lpObj_eq_sum]
    simp only [dotProduct, κ, Fintype.sum_sum_type, obj, pack, zero_mul, Finset.sum_const_zero,
      add_zero]
    rw [Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [arcVecCost_eq_sum, Finset.sum_filter, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by
      simp only [bidirectedComplete_adj]; split_ifs <;> ring
  have hpack_iff : ∀ x z, A *ᵥ pack x z ≤ b ↔ IsLPFeasible s t x z := by
    intro x z
    have hrow_xnn : ∀ i p, (A *ᵥ pack x z) (Sum.inl (Sum.inl (Sum.inl (i, p)))) = -x i p := by
      intro i p
      simp only [Matrix.mulVec, dotProduct, κ, Fintype.sum_sum_type, A, pack, zero_mul,
        Finset.sum_const_zero, add_zero]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single p]
        · simp
        · intro q _ hq; simp [hq]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro j _ hji; exact Finset.sum_eq_zero fun q _ ↦ by simp [hji]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hrow_loop : ∀ i v,
        (A *ᵥ pack x z) (Sum.inl (Sum.inl (Sum.inr (Sum.inl (i, v))))) = x i (v, v) := by
      intro i v
      simp only [Matrix.mulVec, dotProduct, κ, Fintype.sum_sum_type, A, pack, zero_mul,
        Finset.sum_const_zero, add_zero]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single (v, v)]
        · simp
        · intro q _ hq; simp [hq]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro j _ hji; exact Finset.sum_eq_zero fun q _ ↦ by simp [hji]
      · intro h; exact (h (Finset.mem_univ _)).elim
    constructor
    · intro hle
      have hxnn : ∀ i p, 0 ≤ x i p := fun i p ↦ by
        have h := hle (Sum.inl (Sum.inl (Sum.inl (i, p))))
        rw [hrow_xnn] at h; dsimp [b] at h; linarith
      have hxloop : ∀ i v, x i (v, v) = 0 := fun i v ↦ by
        have h := hle (Sum.inl (Sum.inl (Sum.inr (Sum.inl (i, v)))))
        rw [hrow_loop] at h; dsimp [b] at h; linarith [hxnn i (v, v)]
      have hznn : ∀ i v, 0 ≤ z i v := fun i v ↦ by
        have h := hle (Sum.inl (Sum.inl (Sum.inr (Sum.inr (i, v)))))
        change (-zCoeff i v) ⬝ᵥ pack x z ≤ 0 at h
        rw [neg_dotProduct, hdot_z] at h; linarith
      refine ⟨hxnn, hxloop, hznn, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i
        have h1 := hle (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl i)))))
        have h2 := hle (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr i)))))
        change outCoeff i {s i} ⬝ᵥ pack x z ≤ 1 at h1
        change (-outCoeff i {s i}) ⬝ᵥ pack x z ≤ -1 at h2
        rw [hdot_out, ← outDegSum_eq] at h1
        rw [neg_dotProduct, hdot_out, ← outDegSum_eq] at h2
        linarith
      · intro i
        have h1 := hle (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl i)))))
        have h2 := hle (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr i)))))
        change inCoeff i {t i} ⬝ᵥ pack x z ≤ 1 at h1
        change (-inCoeff i {t i}) ⬝ᵥ pack x z ≤ -1 at h2
        rw [hdot_in, ← inDegSum_eq] at h1
        rw [neg_dotProduct, hdot_in, ← inDegSum_eq] at h2
        linarith
      · intro i
        have h1 := hle (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl i)))))
        have h2 := hle (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr i)))))
        change inCoeff i {s i} ⬝ᵥ pack x z ≤ 0 at h1
        change (-inCoeff i {s i}) ⬝ᵥ pack x z ≤ 0 at h2
        rw [hdot_in, ← inDegSum_eq] at h1
        rw [neg_dotProduct, hdot_in, ← inDegSum_eq] at h2
        linarith
      · intro i
        have h1 := hle (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))
        have h2 := hle (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))))
        change outCoeff i {t i} ⬝ᵥ pack x z ≤ 0 at h1
        change (-outCoeff i {t i}) ⬝ᵥ pack x z ≤ 0 at h2
        rw [hdot_out, ← outDegSum_eq] at h1
        rw [neg_dotProduct, hdot_out, ← outDegSum_eq] at h2
        linarith
      · intro i v hvs hvt
        let q : consIdx := ⟨(i, v), hvs, hvt⟩
        have h1 := hle (Sum.inr (Sum.inl (Sum.inl (Sum.inl q))))
        have h2 := hle (Sum.inr (Sum.inl (Sum.inl (Sum.inr q))))
        change (inCoeff i {v} - outCoeff i {v}) ⬝ᵥ pack x z ≤ 0 at h1
        change (outCoeff i {v} - inCoeff i {v}) ⬝ᵥ pack x z ≤ 0 at h2
        rw [sub_dotProduct, hdot_in, hdot_out, ← inDegSum_eq, ← outDegSum_eq] at h1 h2
        linarith
      · intro i v hvT
        have h1 := hle (Sum.inr (Sum.inl (Sum.inr (Sum.inl (i, ⟨v, hvT⟩)))))
        have h2 := hle (Sum.inr (Sum.inl (Sum.inr (Sum.inr (i, ⟨v, hvT⟩)))))
        change (inCoeff i {v} - zCoeff i v) ⬝ᵥ pack x z ≤ 0 at h1
        change (zCoeff i v - inCoeff i {v}) ⬝ᵥ pack x z ≤ 0 at h2
        rw [sub_dotProduct, hdot_in, hdot_z, ← inDegSum_eq] at h1 h2
        linarith
      · intro i v hvT U hvU hsU
        let q : cutIdx := ⟨(i, ⟨v, hvT⟩, U), hvU, hsU⟩
        have h1 := hle (Sum.inr (Sum.inr (Sum.inl q)))
        change (zCoeff i v - inCoeff i U) ⬝ᵥ pack x z ≤ 0 at h1
        rw [sub_dotProduct, hdot_z, hdot_in] at h1
        linarith
      · intro v hvT
        have h1 := hle (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨v, hvT⟩))))
        have h2 := hle (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨v, hvT⟩))))
        change sumZCoeff v ⬝ᵥ pack x z ≤ 1 at h1
        change (-sumZCoeff v) ⬝ᵥ pack x z ≤ -1 at h2
        rw [hdot_sum_z] at h1
        rw [neg_dotProduct, hdot_sum_z] at h2
        linarith
    · intro hLP row
      match row with
      | Sum.inl (Sum.inl (Sum.inl (i, p))) =>
        rw [hrow_xnn]; dsimp [b]; linarith [hLP.x_nonneg i p]
      | Sum.inl (Sum.inl (Sum.inr (Sum.inl (i, v)))) =>
        rw [hrow_loop]; dsimp [b]; linarith [hLP.x_loopless i v]
      | Sum.inl (Sum.inl (Sum.inr (Sum.inr (i, v)))) =>
        change (-zCoeff i v) ⬝ᵥ pack x z ≤ 0
        rw [neg_dotProduct, hdot_z]; linarith [hLP.z_nonneg i v]
      | Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl i)))) =>
        change outCoeff i {s i} ⬝ᵥ pack x z ≤ 1; rw [hdot_out, ← outDegSum_eq, hLP.out_src i]
      | Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr i)))) =>
        change (-outCoeff i {s i}) ⬝ᵥ pack x z ≤ -1
        rw [neg_dotProduct, hdot_out, ← outDegSum_eq, hLP.out_src i]
      | Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl i)))) =>
        change inCoeff i {t i} ⬝ᵥ pack x z ≤ 1; rw [hdot_in, ← inDegSum_eq, hLP.in_dst i]
      | Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr i)))) =>
        change (-inCoeff i {t i}) ⬝ᵥ pack x z ≤ -1
        rw [neg_dotProduct, hdot_in, ← inDegSum_eq, hLP.in_dst i]
      | Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl i)))) =>
        change inCoeff i {s i} ⬝ᵥ pack x z ≤ 0; rw [hdot_in, ← inDegSum_eq, hLP.in_src i]
      | Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr i)))) =>
        change (-inCoeff i {s i}) ⬝ᵥ pack x z ≤ 0
        rw [neg_dotProduct, hdot_in, ← inDegSum_eq, hLP.in_src i]; norm_num
      | Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))) =>
        change outCoeff i {t i} ⬝ᵥ pack x z ≤ 0; rw [hdot_out, ← outDegSum_eq, hLP.out_dst i]
      | Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))) =>
        change (-outCoeff i {t i}) ⬝ᵥ pack x z ≤ 0
        rw [neg_dotProduct, hdot_out, ← outDegSum_eq, hLP.out_dst i]; norm_num
      | Sum.inr (Sum.inl (Sum.inl (Sum.inl ⟨(i, v), hvs, hvt⟩))) =>
        change (inCoeff i {v} - outCoeff i {v}) ⬝ᵥ pack x z ≤ 0
        rw [sub_dotProduct, hdot_in, hdot_out, ← inDegSum_eq, ← outDegSum_eq,
          hLP.conserve i v hvs hvt]; norm_num
      | Sum.inr (Sum.inl (Sum.inl (Sum.inr ⟨(i, v), hvs, hvt⟩))) =>
        change (outCoeff i {v} - inCoeff i {v}) ⬝ᵥ pack x z ≤ 0
        rw [sub_dotProduct, hdot_out, hdot_in, ← outDegSum_eq, ← inDegSum_eq,
          hLP.conserve i v hvs hvt]; norm_num
      | Sum.inr (Sum.inl (Sum.inr (Sum.inl (i, ⟨v, hvT⟩)))) =>
        change (inCoeff i {v} - zCoeff i v) ⬝ᵥ pack x z ≤ 0
        rw [sub_dotProduct, hdot_in, hdot_z, ← inDegSum_eq, hLP.in_nonterm i v hvT]; norm_num
      | Sum.inr (Sum.inl (Sum.inr (Sum.inr (i, ⟨v, hvT⟩)))) =>
        change (zCoeff i v - inCoeff i {v}) ⬝ᵥ pack x z ≤ 0
        rw [sub_dotProduct, hdot_z, hdot_in, ← inDegSum_eq, hLP.in_nonterm i v hvT]; norm_num
      | Sum.inr (Sum.inr (Sum.inl ⟨(i, ⟨v, hvT⟩, U), hvU, hsU⟩)) =>
        change (zCoeff i v - inCoeff i U) ⬝ᵥ pack x z ≤ 0
        rw [sub_dotProduct, hdot_z, hdot_in]; linarith [hLP.cut_nonterm i v hvT U hvU hsU]
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨v, hvT⟩))) =>
        change sumZCoeff v ⬝ᵥ pack x z ≤ 1; rw [hdot_sum_z, hLP.cover_nonterm v hvT]
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨v, hvT⟩))) =>
        change (-sumZCoeff v) ⬝ᵥ pack x z ≤ -1
        rw [neg_dotProduct, hdot_sum_z, hLP.cover_nonterm v hvT]
  have hunpack : ∀ w : κ → ℝ, w = pack (fun i p ↦ w (Sum.inl (i, p)))
      (fun i v ↦ w (Sum.inr (i, v))) := by
    intro w; ext u; rcases u with ⟨i, p⟩ | ⟨i, v⟩ <;> rfl
  obtain ⟨x₀, z₀, hLP₀⟩ := hfeas
  have hP : ∃ w : κ → ℝ, A *ᵥ w ≤ b := ⟨pack x₀ z₀, (hpack_iff x₀ z₀).2 hLP₀⟩
  have hbdd : BddAbove ((obj ⬝ᵥ ·) '' {w | A *ᵥ w ≤ b}) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    rw [hunpack w] at hw ⊢
    have hLPw := (hpack_iff _ _).1 hw
    dsimp only
    rw [hdot_obj]
    linarith [lpObj_nonneg hc hLPw.x_nonneg]
  obtain ⟨wStar, hwStar, hgreat⟩ := Matrix.exists_isGreatest_of_bddAbove A b obj hP hbdd
  let xStar : Fin k → V × V → ℝ := fun i p ↦ wStar (Sum.inl (i, p))
  let zStar : Fin k → V → ℝ := fun i v ↦ wStar (Sum.inr (i, v))
  have hwStar_eq : wStar = pack xStar zStar := hunpack wStar
  rw [hwStar_eq] at hwStar
  refine ⟨xStar, zStar, (hpack_iff xStar zStar).1 hwStar, fun x z hLP ↦ ?_⟩
  have hmem : obj ⬝ᵥ pack x z ∈ (obj ⬝ᵥ ·) '' {w | A *ᵥ w ≤ b} :=
    ⟨pack x z, (hpack_iff x z).2 hLP, rfl⟩
  have hle := hgreat.2 hmem
  rw [hwStar_eq, hdot_obj, hdot_obj] at hle
  linarith

end LPValidityAndAttainment

section LiteralLPCounterexample

/-- **Counterexample to literal `(LP-kTSPP)` without flow conservation at other terminals**
(`main.tex:169-174`): on 4 vertices `Fin 4` with `k = 2`, distinct terminals
`s = ![0, 2], t = ![1, 3]` (so `T = Fin 4`, zero non-terminals), and pseudometric `c` with
`c(0, 2) = c(1, 3) = 0` and `c(0, 1) = c(2, 3) = 10` (`Δ = 20`), the literal LP constraints admit
a feasible solution `x` of cost `0 < 20 = Δ` whose commodity `x 0` fails to be an `s 0`-preflow. -/
theorem literal_lp_counterexample :
    ∃ (c : Fin 4 → Fin 4 → ℝ) (s t : Fin 2 → Fin 4)
      (x : Fin 2 → Fin 4 × Fin 4 → ℝ) (z : Fin 2 → Fin 4 → ℝ),
      IsPseudometric c ∧ DistinctEndpoints s t ∧ IsLiteralLPFeasible s t x z ∧
      lpObj c x = 0 ∧ directCost c s t = 20 ∧
      ¬ IsPreflow (bidirectedComplete (Fin 4)) (s 0) (x 0) := by
  classical
  let cls : Fin 4 → Bool := fun v ↦ v == 0 || v == 2
  let c : Fin 4 → Fin 4 → ℝ := fun u v ↦ if cls u = cls v then 0 else 10
  let s : Fin 2 → Fin 4 := ![0, 2]
  let t : Fin 2 → Fin 4 := ![1, 3]
  let x : Fin 2 → Fin 4 × Fin 4 → ℝ := fun i p ↦
    if i = 0 then (if p = (0, 2) ∨ p = (3, 1) then 1 else 0)
    else (if p = (2, 0) ∨ p = (1, 3) then 1 else 0)
  let z : Fin 2 → Fin 4 → ℝ := fun _ _ ↦ 0
  have hc : IsPseudometric c := by
    refine ⟨fun u v ↦ by dsimp [c]; split_ifs <;> norm_num,
      fun u ↦ by simp [c],
      fun u v ↦ by
        dsimp [c]
        by_cases h : cls u = cls v
        · rw [h]
        · simp [h, Ne.symm h],
      fun u v w ↦ by
        dsimp [c]
        by_cases h1 : cls u = cls v <;> by_cases h2 : cls v = cls w
        · simp [h1, h2]
        · rw [h1]; simp [h2]
        · rw [h2]; simp
        · split_ifs <;> norm_num⟩
  have hdist : DistinctEndpoints s t := by
    refine ⟨?_, ?_, ?_⟩ <;> decide
  have hallT : ∀ v : Fin 4, v ∈ terminalSet s t := by
    intro v
    rw [mem_terminalSet]
    fin_cases v
    · exact Or.inl ⟨0, rfl⟩
    · exact Or.inr ⟨0, rfl⟩
    · exact Or.inl ⟨1, rfl⟩
    · exact Or.inr ⟨1, rfl⟩
  have hlit : IsLiteralLPFeasible s t x z := by
    refine ⟨fun i p ↦ by dsimp [x]; split_ifs <;> norm_num,
      fun i v ↦ by fin_cases i <;> fin_cases v <;> simp [x],
      fun _ _ ↦ le_rfl, ?_, ?_, ?_, ?_,
      fun _ v hv ↦ (hv (hallT v)).elim,
      fun _ v hv ↦ (hv (hallT v)).elim,
      fun v hv ↦ (hv (hallT v)).elim⟩
    · intro i
      rw [outDegSum_eq, outCutSum_eq_sum, Finset.sum_filter, Fintype.sum_prod_type]
      fin_cases i <;> simp [Fin.sum_univ_four, bidirectedComplete_adj, s, x]
    · intro i
      rw [inDegSum_eq, inCutSum_eq_sum, Finset.sum_filter, Fintype.sum_prod_type]
      fin_cases i <;> simp [Fin.sum_univ_four, bidirectedComplete_adj, t, x]
    · intro i
      rw [inDegSum_eq, inCutSum_eq_sum, Finset.sum_filter, Fintype.sum_prod_type]
      fin_cases i <;> simp [Fin.sum_univ_four, bidirectedComplete_adj, s, x]
    · intro i
      rw [outDegSum_eq, outCutSum_eq_sum, Finset.sum_filter, Fintype.sum_prod_type]
      fin_cases i <;> simp [Fin.sum_univ_four, bidirectedComplete_adj, t, x]
  have hobj : lpObj c x = 0 := by
    rw [lpObj_eq_sum, Fin.sum_univ_two]
    simp_rw [arcVecCost_eq_sum, Finset.sum_filter, Fintype.sum_prod_type]
    simp [Fin.sum_univ_four, bidirectedComplete_adj, c, cls, x]
  have hdir : directCost c s t = 20 := by
    simp [directCost_eq_sum, Fin.sum_univ_two, c, cls, s, t]; norm_num
  have hnot_pf : ¬ IsPreflow (bidirectedComplete (Fin 4)) (s 0) (x 0) := by
    intro hpf
    have hex := hpf.excess 3 (by decide)
    have hin : inDegSum (bidirectedComplete (Fin 4)) (x 0) 3 = 0 := by
      rw [inDegSum_eq, inCutSum_eq_sum, Finset.sum_filter, Fintype.sum_prod_type]
      simp [Fin.sum_univ_four, bidirectedComplete_adj, x]
    have hout : outDegSum (bidirectedComplete (Fin 4)) (x 0) 3 = 1 := by
      rw [outDegSum_eq, outCutSum_eq_sum, Finset.sum_filter, Fintype.sum_prod_type]
      simp [Fin.sum_univ_four, bidirectedComplete_adj, x]
    linarith
  exact ⟨c, s, t, x, z, hc, hdist, hlit, hobj, hdir, hnot_pf⟩

end LiteralLPCounterexample

end Papers.arxiv_2405_12876
