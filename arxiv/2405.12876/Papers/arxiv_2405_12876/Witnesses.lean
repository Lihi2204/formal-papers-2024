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

public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2405_12876.Defs
public import Papers.arxiv_2405_12876.KTSPP
public import Papers.arxiv_2405_12876.OTSP

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Papers.arxiv_2405_12876.BridgeLemma
import Papers.arxiv_2405_12876.LPRelaxation
import Papers.arxiv_2405_12876.PreflowDecomposition
import Papers.arxiv_2405_12876.RootedForest

/-!
# Counterexample to Unscaled Lemma 11 and Non-Vacuity Witnesses

Contains:
1. `lem_ktspp2_forest_unscaled_false`: 3-vertex strict-metric counterexample to the literal
   unscaled statement `${\bf E}[c(F_{T'})] \le e^{-\gamma}$` of Lemma 11 (`main.tex:464`), which
   omits the `OPT_LP` factor (restored in `ktspp_final_expected_forest_cost_le`).
2. `nonvacuity_otsp_witness`, `nonvacuity_ktspp_witness`, `nonvacuity_bridge_witness`,
   `nonvacuity_preflow_witness`: unconditional non-degenerate joint-hypothesis witnesses for
   Theorems 1–4.
-/

public section

namespace Papers.arxiv_2405_12876

open scoped BigOperators ENNReal

section LemmaElevenCounterexample

private theorem isPseudometric_uniform {V : Type*} [DecidableEq V] {d : ℝ} (hd : 0 ≤ d) :
    IsPseudometric (fun u v : V ↦ if u = v then (0 : ℝ) else d) := by
  refine ⟨fun u v ↦ by split_ifs <;> linarith, fun u ↦ by simp, fun u v ↦ by
      by_cases h : u = v
      · rw [h]
      · simp [h, Ne.symm h],
    fun u v w ↦ by
      by_cases h1 : u = v <;> by_cases h2 : v = w
      · simp [h1, h2]
      · rw [h1]; simp [h2]
      · rw [h2]; simp
      · split_ifs <;> linarith⟩

/-- **Counterexample to the literal unscaled display of Lemma 11 (`main.tex:464`)**:
`main.tex:464` states `${\bf E}[c(F_{T'})] \le e^{-\gamma}$` without the factor `OPT_LP`.
On 3 vertices `Fin 3` with uniform strict metric `c(u, v) = 10` (`u ≠ v`), `k = 1`, `s = ![0]`,
`t = ![1]`, the optimal `(LP-kTSPP)` solution has `OPT_LP = 20`, `Δ = 10`, `τ = 1 / 2`,
`γ = log 2 ∈ (0, 1)`, and single branching `0 → 2 → 1` (`λ = 1`). Under Algorithm 3's coin-flip
distribution, `E[c(F_{T'})] = 10 * (1 - log 2) > 1 / 2 = e^{-γ}`
(while `≤ e^{-γ} * OPT_LP = 10`). -/
theorem lem_ktspp2_forest_unscaled_false :
    ∃ (c : Fin 3 → Fin 3 → ℝ) (hc : IsPseudometric c) (s t : Fin 1 → Fin 3)
      (x : Fin 1 → Fin 3 × Fin 3 → ℝ) (z : Fin 1 → Fin 3 → ℝ)
      (B : Fin 1 → Fin 1 → Digraph (Fin 3)) (lam : Fin 1 → Fin 1 → ℝ)
      (hlam_nn : ∀ i j, 0 ≤ lam i j) (hlam_sum : ∀ i, ∑ j : Fin 1, lam i j = 1)
      (τ : ℝ) (hτ1 : τ ≤ 1),
      (∀ u v, c u v = 0 ↔ u = v) ∧ DistinctEndpoints s t ∧
      IsLPFeasible s t x z ∧
      (∀ x' z', IsLPFeasible s t x' z' → lpObj c x ≤ lpObj c x') ∧
      (0 ≤ τ ∧ (1 - τ) * lpObj c x = directCost c s t) ∧
      0 < ktsppGamma τ ∧ ktsppGamma τ < 1 ∧
      (∀ i j, IsRootedBranching (bidirectedComplete (Fin 3)) (s i) (B i j)) ∧
      (∀ i u v,
        ∑ j ∈ @Finset.filter _ (fun j ↦ (B i j).Adj u v) (Classical.decPred _)
          (Finset.univ : Finset (Fin 1)), lam i j ≤ x i (u, v)) ∧
      (∀ i v,
        rootConnectivity (bidirectedComplete (Fin 3)) (s i) (x i) v ≤
          ∑ j ∈ (Finset.univ : Finset (Fin 1)).filter
            (fun j ↦ v ∈ branchingVerts (s i) (B i j)), lam i j) ∧
      Real.exp (-ktsppGamma τ) <
        ∑ ω : Fin 1 → Option (Fin 1),
          (Cslib.Probability.PMF.pi (fun i ↦ pmfOfWeights (coinFlipWeights (ktsppGamma τ) (lam i))
            (coinFlipWeights_nonneg (ktsppGamma_mem_Icc hτ1).1
              (ktsppGamma_mem_Icc hτ1).2 (hlam_nn i))
            (coinFlipWeights_sum (ktsppGamma τ) (hlam_sum i))) ω).toReal *
            minRootedForestCost ⊤ (edgeCostOfMetric c hc)
              (terminalSet s t ∪ Finset.univ.biUnion fun i ↦
                match ω i with
                | none => ({s i, t i} : Finset (Fin 3))
                | some j => branchingVerts (s i) (B i j)) := by
  classical
  let c : Fin 3 → Fin 3 → ℝ := fun u v ↦ if u = v then 0 else 10
  let s : Fin 1 → Fin 3 := ![0]
  let t : Fin 1 → Fin 3 := ![1]
  let x : Fin 1 → Fin 3 × Fin 3 → ℝ := fun _ p ↦ if p = (0, 2) ∨ p = (2, 1) then 1 else 0
  let z : Fin 1 → Fin 3 → ℝ := fun _ v ↦ if v = 2 then 1 else 0
  let B0 : Digraph (Fin 3) := { Adj := fun u v ↦ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 1) }
  let B : Fin 1 → Fin 1 → Digraph (Fin 3) := fun _ _ ↦ B0
  let lam : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
  have hc : IsPseudometric c := isPseudometric_uniform (by norm_num)
  have hc_strict : ∀ u v, c u v = 0 ↔ u = v := fun u v ↦ by
    dsimp [c]; split_ifs with h <;> simp [h]
  have hdist : DistinctEndpoints s t := by refine ⟨?_, ?_, ?_⟩ <;> decide
  have hnt_eq : ∀ v : Fin 3, v ∉ terminalSet s t ↔ v = 2 := by
    intro v; rw [mem_terminalSet]
    fin_cases v <;> simp [s, t]
  have hLP : IsLPFeasible s t x z := by
    refine ⟨fun _ p ↦ by dsimp [x]; split_ifs <;> norm_num,
      fun _ v ↦ by fin_cases v <;> simp [x],
      fun _ v ↦ by dsimp [z]; split_ifs <;> norm_num,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i; fin_cases i
      rw [outDegSum_eq, outCutSum_eq_sum, Finset.sum_filter, Fintype.sum_prod_type]
      simp [Fin.sum_univ_three, bidirectedComplete_adj, s, x]
    · intro i; fin_cases i
      rw [inDegSum_eq, inCutSum_eq_sum, Finset.sum_filter, Fintype.sum_prod_type]
      simp [Fin.sum_univ_three, bidirectedComplete_adj, t, x]
    · intro i; fin_cases i
      rw [inDegSum_eq, inCutSum_eq_sum, Finset.sum_filter, Fintype.sum_prod_type]
      simp [Fin.sum_univ_three, bidirectedComplete_adj, s, x]
    · intro i; fin_cases i
      rw [outDegSum_eq, outCutSum_eq_sum, Finset.sum_filter, Fintype.sum_prod_type]
      simp [Fin.sum_univ_three, bidirectedComplete_adj, t, x]
    · intro i v hvs hvt; fin_cases i; fin_cases v
      · exact (hvs rfl).elim
      · exact (hvt rfl).elim
      · rw [inDegSum_eq, outDegSum_eq, inCutSum_eq_sum, outCutSum_eq_sum,
          Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
        simp [Fin.sum_univ_three, bidirectedComplete_adj, x]
    · intro i v hvT; fin_cases i
      have hv2 : v = 2 := (hnt_eq v).1 hvT
      subst hv2
      rw [inDegSum_eq, inCutSum_eq_sum, Finset.sum_filter, Fintype.sum_prod_type]
      simp [Fin.sum_univ_three, bidirectedComplete_adj, x, z]
    · intro i v hvT U hvU hsU; fin_cases i
      have hv2 : v = 2 := (hnt_eq v).1 hvT
      subst hv2
      have h0not : (0 : Fin 3) ∉ U := hsU
      rw [inCutSum_eq_sum]
      have hmem : (0, 2) ∈ (Finset.univ : Finset (Fin 3 × Fin 3)).filter
          (fun p ↦ (bidirectedComplete (Fin 3)).Adj p.1 p.2 ∧ p.1 ∉ U ∧ p.2 ∈ U) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, (bidirectedComplete_adj 0 2).2 (by decide),
          h0not, hvU⟩
      have hle := Finset.single_le_sum (f := x 0)
        (fun p _ ↦ by dsimp [x]; split_ifs <;> norm_num) hmem
      have hx02 : x 0 (0, 2) = 1 := by simp [x]
      have hz02 : z 0 2 = 1 := by simp [z]
      linarith
    · intro v hvT
      have hv2 : v = 2 := (hnt_eq v).1 hvT
      subst hv2; simp [z]
  have hobj_val : lpObj c x = 20 := by
    rw [lpObj_eq_sum, Fin.sum_univ_one, arcVecCost_eq_sum, Finset.sum_filter,
      Fintype.sum_prod_type]
    simp [Fin.sum_univ_three, bidirectedComplete_adj, c, x]; norm_num
  have hdir_val : directCost c s t = 10 := by
    simp [directCost_eq_sum, c, s, t]
  have hopt : ∀ x' z', IsLPFeasible s t x' z' → lpObj c x ≤ lpObj c x' := by
    intro x' z' hLP'
    have h2nt : (2 : Fin 3) ∉ terminalSet s t := (hnt_eq 2).2 rfl
    have hz2 : z' 0 2 = 1 := by simpa [Fin.sum_univ_one] using hLP'.cover_nonterm 2 h2nt
    have hin2 : inDegSum (bidirectedComplete (Fin 3)) (x' 0) 2 = 1 := by
      rw [hLP'.in_nonterm 0 2 h2nt, hz2]
    have hout2 : outDegSum (bidirectedComplete (Fin 3)) (x' 0) 2 = 1 := by
      rw [← hLP'.conserve 0 2 (by decide) (by decide), hin2]
    rw [hobj_val, lpObj_eq_sum, Fin.sum_univ_one, arcVecCost_eq_sum]
    have hsum_all : ∑ p ∈ (Finset.univ : Finset (Fin 3 × Fin 3)).filter
          (fun p ↦ (bidirectedComplete (Fin 3)).Adj p.1 p.2), c p.1 p.2 * x' 0 p =
        10 * ∑ p ∈ (Finset.univ : Finset (Fin 3 × Fin 3)).filter
          (fun p ↦ (bidirectedComplete (Fin 3)).Adj p.1 p.2), x' 0 p := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hne : p.1 ≠ p.2 := (bidirectedComplete_adj p.1 p.2).1 (Finset.mem_filter.1 hp).2
      simp [c, hne]
    rw [hsum_all]
    have hin_sub : ((Finset.univ : Finset (Fin 3 × Fin 3)).filter
          fun p ↦ (bidirectedComplete (Fin 3)).Adj p.1 p.2 ∧ p.1 ∉ ({2} : Finset (Fin 3)) ∧
            p.2 ∈ ({2} : Finset (Fin 3))) ∪
        ((Finset.univ : Finset (Fin 3 × Fin 3)).filter
          fun p ↦ (bidirectedComplete (Fin 3)).Adj p.1 p.2 ∧ p.1 ∈ ({2} : Finset (Fin 3)) ∧
            p.2 ∉ ({2} : Finset (Fin 3))) ⊆
        (Finset.univ : Finset (Fin 3 × Fin 3)).filter
          (fun p ↦ (bidirectedComplete (Fin 3)).Adj p.1 p.2) := by
      intro p hp
      rcases Finset.mem_union.1 hp with h1 | h2
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 h1).2.1⟩
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 h2).2.1⟩
    have hdisj : Disjoint
        ((Finset.univ : Finset (Fin 3 × Fin 3)).filter
          fun p ↦ (bidirectedComplete (Fin 3)).Adj p.1 p.2 ∧ p.1 ∉ ({2} : Finset (Fin 3)) ∧
            p.2 ∈ ({2} : Finset (Fin 3)))
        ((Finset.univ : Finset (Fin 3 × Fin 3)).filter
          fun p ↦ (bidirectedComplete (Fin 3)).Adj p.1 p.2 ∧ p.1 ∈ ({2} : Finset (Fin 3)) ∧
            p.2 ∉ ({2} : Finset (Fin 3))) := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      exact (Finset.mem_filter.1 h1).2.2.1 (Finset.mem_filter.1 h2).2.2.1
    have hge := Finset.sum_le_sum_of_subset_of_nonneg hin_sub (fun p _ _ ↦ hLP'.x_nonneg 0 p)
    rw [Finset.sum_union hdisj, ← inCutSum_eq_sum, ← outCutSum_eq_sum,
      ← inDegSum_eq, ← outDegSum_eq, hin2, hout2] at hge
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < 3 / 4 := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) 3
    have hval : (∑ i ∈ Finset.range 3, (3 / 4 : ℝ) ^ i / (i.factorial : ℝ)) = 65 / 32 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    rw [hval] at hsum
    have h2lt : (2 : ℝ) < Real.exp (3 / 4) := by linarith
    have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 2) h2lt
    rwa [Real.log_exp] at h
  have hγ_eq : ktsppGamma (1 / 2 : ℝ) = Real.log 2 := by
    rw [ktsppGamma_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hneg : -Real.log (1 / 2 : ℝ) = Real.log 2 := by
      rw [one_div, Real.log_inv, neg_neg]
    rw [hneg]
    exact min_eq_right (by linarith)
  have hB_rb : ∀ i j, IsRootedBranching (bidirectedComplete (Fin 3)) (s i) (B i j) := by
    intro i j; fin_cases i; fin_cases j
    refine ⟨fun u v huv ↦ ?_, ⟨?_, ?_⟩, fun u hu ↦ ?_, fun u v huv ↦ ?_⟩
    · rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact (bidirectedComplete_adj _ _).2 (by decide)
    · intro u v₁ v₂ h1 h2
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
        first | rfl | contradiction
    · intro v hv
      have hrank : ∀ a b : Fin 3, Relation.TransGen B0.Adj a b →
          (if a = 0 then (0 : ℕ) else if a = 2 then 1 else 2) <
          (if b = 0 then 0 else if b = 2 then 1 else 2) := by
        intro a b hab
        induction hab with
        | single h => rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
        | tail _ h ih =>
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (fin_cases a <;> simp at ih ⊢)
      have := hrank v v hv; omega
    · rcases hu with ⟨_, h⟩ | ⟨_, h⟩ <;> exact absurd h (by decide)
    · rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .refl
      · exact .single (Or.inl ⟨rfl, rfl⟩)
  have hB_all : ∀ v : Fin 3, v ∈ branchingVerts (s 0) B0 := by
    intro v; rw [mem_branchingVerts]
    fin_cases v
    · exact .refl
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.single (Or.inl ⟨rfl, rfl⟩))
        (Or.inr ⟨rfl, rfl⟩)
    · exact .single (Or.inl ⟨rfl, rfl⟩)
  have hc_none : minRootedForestCost ⊤ (edgeCostOfMetric c hc) ({0, 1} : Finset (Fin 3)) = 10 := by
    have hTne : ({0, 1} : Finset (Fin 3)).Nonempty := ⟨0, by simp⟩
    obtain ⟨F, hFmin⟩ := exists_isMinRootedSpanningForest (G := (⊤ : SimpleGraph (Fin 3)))
      (edgeCostOfMetric c hc)
      (exists_isRootedSpanningForest_of_connected SimpleGraph.connected_top hTne)
    rw [← hFmin.forestCost_eq]
    refine le_antisymm ?_ ?_
    · let F₁ : SimpleGraph (Fin 3) := SimpleGraph.fromEdgeSet {s(0, 2)}
      have hF₁ : IsRootedSpanningForest ⊤ ({0, 1} : Finset (Fin 3)) F₁ := by
        refine ⟨le_top, ?_, fun v ↦ ?_⟩
        · intro u p hp
          have h1 : ∀ {a b : Fin 3}, F₁.Adj a b → (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) := by
            intro a b hab
            rw [SimpleGraph.fromEdgeSet_adj] at hab
            rcases Sym2.eq_iff.1 (Set.mem_singleton_iff.1 hab.1) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl⟩
          have hlen : 3 ≤ p.length := hp.three_le_length
          cases p with
          | nil => simp at hlen
          | cons hab p1 =>
            cases p1 with
            | nil => simp at hlen
            | cons hbc p2 =>
              have hnd := hp.edges_nodup
              simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons, List.mem_cons] at hnd
              rcases h1 hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                rcases h1 hbc with ⟨h', rfl⟩ | ⟨h', rfl⟩ <;>
                first | contradiction | exact hnd.1 (Or.inl Sym2.eq_swap)
        · have hadj02 : F₁.Adj 0 2 :=
            (SimpleGraph.fromEdgeSet_adj {s((0 : Fin 3), 2)}).2 ⟨Set.mem_singleton _, by decide⟩
          have hno1 : ∀ w : Fin 3, ¬ F₁.Adj 1 w := by
            intro w hw
            rw [SimpleGraph.fromEdgeSet_adj] at hw
            rcases Sym2.eq_iff.1 (Set.mem_singleton_iff.1 hw.1) with ⟨h, _⟩ | ⟨h, _⟩ <;>
              exact absurd h (by decide)
          have hreach1 : ∀ w : Fin 3, F₁.Reachable 1 w → w = 1 := by
            rintro w ⟨p⟩
            cases p with
            | nil => rfl
            | cons h _ => exact (hno1 _ h).elim
          fin_cases v
          · refine ⟨0, ⟨by simp, .refl _⟩, ?_⟩
            rintro r ⟨hrT, hr⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hrT
            rcases hrT with rfl | rfl
            · rfl
            · exact absurd (hreach1 0 hr.symm) (by decide)
          · refine ⟨1, ⟨by simp, .refl _⟩, ?_⟩
            rintro r ⟨_, hr⟩; exact hreach1 r hr
          · refine ⟨0, ⟨by simp, hadj02.symm.reachable⟩, ?_⟩
            rintro r ⟨hrT, hr⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hrT
            rcases hrT with rfl | rfl
            · rfl
            · exact absurd (hreach1 2 hr.symm) (by decide)
      have hcost1 : forestCost (edgeCostOfMetric c hc) F₁ = 10 := by
        rw [forestCost_eq_sum]
        have he : F₁.edgeFinset = {s(0, 2)} := by
          ext e
          simp only [SimpleGraph.mem_edgeFinset, Finset.mem_singleton]
          obtain ⟨⟨a, b⟩, rfl⟩ := Sym2.mk_surjective e
          change F₁.Adj a b ↔ s(a, b) = s(0, 2)
          rw [SimpleGraph.fromEdgeSet_adj]
          constructor
          · exact fun h ↦ h.1
          · intro h; refine ⟨h, ?_⟩
            rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
        rw [he, Finset.sum_singleton, edgeCostOfMetric_mk]
        simp [c]
      linarith [hFmin.min_cost F₁ hF₁]
    · obtain ⟨r, ⟨hrT, hr⟩, _⟩ := hFmin.isForest.existsUnique_terminal 2
      have hr_ne : r ≠ 2 := by intro hEq; subst hEq; simp at hrT
      obtain ⟨p⟩ := hr
      cases p with
      | nil => exact (hr_ne rfl).elim
      | @cons _ w _ hadj _ =>
        have hmem : s(2, w) ∈ F.edgeFinset := SimpleGraph.mem_edgeFinset.2 hadj
        rw [forestCost_eq_sum]
        have hle := Finset.single_le_sum (f := edgeCostOfMetric c hc)
          (fun e _ ↦ edgeCostOfMetric_nonneg c hc e) hmem
        have h2w : (2 : Fin 3) ≠ w := hadj.ne
        rw [edgeCostOfMetric_mk] at hle
        simpa [c, h2w] using hle
  have hc_some : minRootedForestCost ⊤ (edgeCostOfMetric c hc) Finset.univ = 0 := by
    have hbot : IsRootedSpanningForest (⊤ : SimpleGraph (Fin 3)) Finset.univ ⊥ := by
      refine ⟨le_top,
        fun _ p hp ↦ by cases p with | nil => exact hp.ne_nil rfl | cons h _ => exact h,
        fun v ↦ ⟨v, ⟨Finset.mem_univ _, .refl _⟩, fun r ⟨_, hr⟩ ↦ by
          obtain ⟨p⟩ := hr; cases p with | nil => rfl | cons h _ => exact h.elim⟩⟩
    obtain ⟨F, hFmin⟩ := exists_isMinRootedSpanningForest (G := (⊤ : SimpleGraph (Fin 3)))
      (edgeCostOfMetric c hc) ⟨⊥, hbot⟩
    refine le_antisymm ?_ ?_
    · have hle := minRootedForestCost_le hbot ⟨F, hFmin⟩
      have h0 : forestCost (edgeCostOfMetric c hc) (⊥ : SimpleGraph (Fin 3)) = 0 := by
        rw [forestCost_eq_sum]; simp
      linarith
    · rw [← hFmin.forestCost_eq]
      exact forestCost_nonneg (edgeCostOfMetric_nonneg c hc) F
  have hlam_nn : ∀ i j, 0 ≤ lam i j := fun _ _ ↦ zero_le_one
  have hlam_sum : ∀ i, ∑ j : Fin 1, lam i j = 1 := fun _ ↦ by simp [lam]
  have hτ1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  refine ⟨c, hc, s, t, x, z, B, lam, hlam_nn, hlam_sum, 1 / 2, hτ1, hc_strict, hdist, hLP, hopt,
    ⟨by norm_num, by rw [hobj_val, hdir_val]; norm_num⟩,
    by rw [hγ_eq]; exact hlog2_pos, by rw [hγ_eq]; linarith, hB_rb, ?_, ?_, ?_⟩
  · intro i u v; fin_cases i
    simp only [Finset.sum_filter, Fin.sum_univ_one, B, lam, B0, x]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exfalso; rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact h2 (by simp)
    · norm_num
    · exact le_rfl
  · intro i v
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    have hle1 := rootConnectivity_le_one hLP 0 v
    have hmem : v ∈ branchingVerts (s 0) (B 0 0) := hB_all v
    rw [Finset.sum_filter, Fin.sum_univ_one]
    simp only [hmem, ↓reduceIte, lam]
    exact hle1
  · let γ := ktsppGamma (1 / 2 : ℝ)
    let p : ∀ i : Fin 1, PMF (Option (Fin 1)) := fun i ↦
      pmfOfWeights (coinFlipWeights γ (lam i))
        (coinFlipWeights_nonneg (ktsppGamma_mem_Icc hτ1).1
          (ktsppGamma_mem_Icc hτ1).2 (hlam_nn i))
        (coinFlipWeights_sum γ (hlam_sum i))
    let eOpt : (∀ _ : Fin 1, Option (Fin 1)) ≃ Option (Fin 1) :=
      { toFun := fun ω ↦ ω 0
        invFun := fun a _ ↦ a
        left_inv := fun ω ↦ by ext i; fin_cases i; rfl
        right_inv := fun _ ↦ rfl }
    have hsum_eq : (∑ ω : Fin 1 → Option (Fin 1),
        (Cslib.Probability.PMF.pi p ω).toReal *
          minRootedForestCost ⊤ (edgeCostOfMetric c hc)
            (terminalSet s t ∪ Finset.univ.biUnion fun i ↦
              match ω i with
              | none => ({s i, t i} : Finset (Fin 3))
              | some j => branchingVerts (s i) (B i j))) =
        (1 - γ) * 10 := by
      rw [Fintype.sum_equiv eOpt _ (fun a : Option (Fin 1) ↦
        (p 0 a).toReal * minRootedForestCost ⊤ (edgeCostOfMetric c hc)
          (terminalSet s t ∪ match a with
            | none => ({s 0, t 0} : Finset (Fin 3))
            | some j => branchingVerts (s 0) (B 0 j))) (fun ω ↦ by
          have hpi : Cslib.Probability.PMF.pi p ω = p 0 (ω 0) := by
            rw [Cslib.Probability.PMF.pi_apply, Fin.prod_univ_one]
          have hbi : (Finset.univ.biUnion fun i : Fin 1 ↦
              match ω i with
              | none => ({s i, t i} : Finset (Fin 3))
              | some j => branchingVerts (s i) (B i j)) =
              match ω 0 with
              | none => ({s 0, t 0} : Finset (Fin 3))
              | some j => branchingVerts (s 0) (B 0 j) := by
            ext v; simp
          rw [hpi, hbi]; rfl)]
      rw [Fintype.sum_option, Fin.sum_univ_one]
      have hset0 : terminalSet s t ∪ ({s 0, t 0} : Finset (Fin 3)) = {0, 1} := by
        ext v; rw [Finset.mem_union, mem_terminalSet]
        fin_cases v <;> simp [s, t]
      have hset1 : terminalSet s t ∪ branchingVerts (s 0) (B 0 0) = Finset.univ := by
        ext v; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
        exact Or.inr (hB_all v)
      rw [hset0, hset1, hc_none, hc_some, mul_zero, add_zero, pmfOfWeights_toReal]
      rfl
    have hexp_val : Real.exp (-γ) = 1 / 2 := by
      dsimp only [γ]; rw [hγ_eq, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      norm_num
    change Real.exp (-γ) < _
    rw [hsum_eq, hexp_val]
    dsimp only [γ]; rw [hγ_eq]
    linarith [hlog2_lt]

end LemmaElevenCounterexample

section NonVacuityWitnesses

/-- Unconditional non-degenerate joint-hypothesis witness for **Theorem 2**
(`otsp_randomized_approx`) on `Fin 4` with `k = 2` ordered terminals and positive unit metric. -/
theorem nonvacuity_otsp_witness :
    ∃ (I : OTSPInstance (Fin 4) 2) (tourOpt : List (Fin 4)) (μ : PMF (List (Fin 4))),
      IsOTSPTour I.ordered tourOpt ∧ tourCost I.cost tourOpt = 4 ∧
      μ.support.Finite ∧ (∀ tour ∈ μ.support, IsOTSPTour I.ordered tour) ∧
      (∑' tour : List (Fin 4), (μ tour).toReal * tourCost I.cost tour) ≤
        (3 / 2 + Real.exp (-1)) * tourCost I.cost tourOpt := by
  let c : Fin 4 → Fin 4 → ℝ := fun u v ↦ if u = v then 0 else 1
  have hc : IsPseudometric c := isPseudometric_uniform (by norm_num)
  let I : OTSPInstance (Fin 4) 2 :=
    { cost := c
      isPseudometric := hc
      hk := by decide
      ordered := ![0, 2]
      ordered_injective := by decide }
  let tourOpt : List (Fin 4) := [0, 1, 2, 3]
  have hord : (List.ofFn (![(0 : Fin 4), 2])).Sublist (tourOpt.rotate 0) := by decide
  have htour : IsOTSPTour I.ordered tourOpt :=
    ⟨by decide, fun v ↦ by fin_cases v <;> decide, ⟨0, Or.inl hord⟩⟩
  have hcost : tourCost I.cost tourOpt = 4 := by
    simp [tourOpt, I, c, tourCost_cons]; norm_num
  obtain ⟨μ, hfin, hsupp, hexp⟩ := otsp_randomized_approx I
  exact ⟨I, tourOpt, μ, htour, hcost, hfin, hsupp, hexp tourOpt htour⟩

/-- Unconditional non-degenerate joint-hypothesis witness for **Theorem 1**
(`ktspp_randomized_approx`) on `Fin 4` with `k = 2` distinct endpoints and positive unit metric. -/
theorem nonvacuity_ktspp_witness :
    ∃ (I : KTSPPInstance (Fin 4) 2) (solOpt : Fin 2 → List (Fin 4))
      (μ : PMF (Fin 2 → List (Fin 4))),
      DistinctEndpoints I.src I.dst ∧ IsKTSPPSolution I.src I.dst solOpt ∧
      ktsppCost I.cost solOpt = 2 ∧
      μ.support.Finite ∧ (∀ sol ∈ μ.support, IsKTSPPSolution I.src I.dst sol) ∧
      (∑' sol : Fin 2 → List (Fin 4), (μ sol).toReal * ktsppCost I.cost sol) ≤
        (1 + 2 * Real.exp (-(1 / 2 : ℝ))) * ktsppCost I.cost solOpt := by
  let c : Fin 4 → Fin 4 → ℝ := fun u v ↦ if u = v then 0 else 1
  have hc : IsPseudometric c := isPseudometric_uniform (by norm_num)
  let s0 : Fin 2 → Fin 4 := ![0, 2]
  let t0 : Fin 2 → Fin 4 := ![1, 3]
  have hdist0 : DistinctEndpoints s0 t0 := by refine ⟨?_, ?_, ?_⟩ <;> decide
  let I : KTSPPInstance (Fin 4) 2 :=
    { cost := c
      isPseudometric := hc
      hk := by decide
      src := s0
      dst := t0 }
  let solOpt : Fin 2 → List (Fin 4) := fun i ↦ [I.src i, I.dst i]
  have hsol : IsKTSPPSolution I.src I.dst solOpt := by
    refine ⟨fun _ ↦ rfl, fun _ ↦ by simp [solOpt], fun v ↦ ?_⟩
    fin_cases v
    · exact ⟨0, by simp [solOpt, I, s0]⟩
    · exact ⟨0, by simp [solOpt, I, t0]⟩
    · exact ⟨1, by simp [solOpt, I, s0]⟩
    · exact ⟨1, by simp [solOpt, I, t0]⟩
  have hcost : ktsppCost I.cost solOpt = 2 := by
    simp [ktsppCost_eq_sum, Fin.sum_univ_two, solOpt, I, s0, t0, c]; norm_num
  obtain ⟨μ, hfin, hsupp, hexp⟩ := ktspp_randomized_approx_distinct I hdist0
  exact ⟨I, solOpt, μ, hdist0, hsol, hcost, hfin, hsupp, hexp solOpt hsol⟩

/-- Unconditional non-degenerate joint-hypothesis witness for **Theorem 3 (`thm:bridge`,
`expected_minRootedForestCost_le_rat`)** on `⊤ : SimpleGraph (Fin 4)` with `T = {0}`, unit edge
costs, and uniform rational distribution over `{1, 2}` and `{2, 3}` (`γ = 1 / 2`). -/
theorem nonvacuity_bridge_witness :
    ∃ (c : Sym2 (Fin 4) → ℝ) (T : Finset (Fin 4)) (μ : Finset (Fin 4) → ℚ),
      (∀ e, 0 ≤ c e) ∧ T.Nonempty ∧ (∀ S, 0 ≤ μ S) ∧ ∑ S : Finset (Fin 4), μ S = 1 ∧
      (∀ v : Fin 4, v ∉ T →
        (∑ S ∈ (Finset.univ : Finset (Finset (Fin 4))).filter (fun S ↦ v ∉ S), (μ S : ℝ)) ≤
          (1 / 2 : ℝ)) ∧
      (∑ S : Finset (Fin 4), (μ S : ℝ) * minRootedForestCost ⊤ c (T ∪ S)) ≤
        (1 / 2 : ℝ) * minRootedForestCost ⊤ c T := by
  classical
  let c : Sym2 (Fin 4) → ℝ := fun _ ↦ 1
  let T : Finset (Fin 4) := {0}
  let S₁ : Finset (Fin 4) := {1, 2}
  let S₂ : Finset (Fin 4) := {2, 3}
  have hS_ne : S₁ ≠ S₂ := by decide
  let μ : Finset (Fin 4) → ℚ := fun S ↦ if S = S₁ ∨ S = S₂ then 1 / 2 else 0
  have hμ_nn : ∀ S, 0 ≤ μ S := fun S ↦ by dsimp [μ]; split_ifs <;> norm_num
  have hμ_sum : ∑ S : Finset (Fin 4), μ S = 1 := by
    have hfilt : (Finset.univ : Finset (Finset (Fin 4))).filter (fun S ↦ S = S₁ ∨ S = S₂) =
        {S₁, S₂} := by ext S; simp
    dsimp only [μ]
    rw [← Finset.sum_filter, hfilt, Finset.sum_pair hS_ne]
    norm_num
  have hγ : ∀ v : Fin 4, v ∉ T →
      (∑ S ∈ (Finset.univ : Finset (Finset (Fin 4))).filter (fun S ↦ v ∉ S), (μ S : ℝ)) ≤
        (1 / 2 : ℝ) := by
    intro v hvT
    have hsub : (Finset.univ : Finset (Finset (Fin 4))).filter (fun S ↦ v ∉ S) ∩ {S₁, S₂} ⊆
        if v = 1 then {S₂} else if v = 3 then {S₁} else ∅ := by
      intro S hS
      have h1 := (Finset.mem_filter.1 (Finset.mem_inter.1 hS).1).2
      have h2 := Finset.mem_inter.1 hS |>.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at h2
      fin_cases v
      · exact (hvT (by simp [T])).elim
      · rcases h2 with rfl | rfl
        · exact (h1 (by decide)).elim
        · simp
      · rcases h2 with rfl | rfl <;> exact (h1 (by decide)).elim
      · rcases h2 with rfl | rfl
        · simp
        · exact (h1 (by decide)).elim
    have heq : (∑ S ∈ (Finset.univ : Finset (Finset (Fin 4))).filter (fun S ↦ v ∉ S), (μ S : ℝ)) =
        ∑ S ∈ ((Finset.univ : Finset (Finset (Fin 4))).filter (fun S ↦ v ∉ S)) ∩ {S₁, S₂},
          (μ S : ℝ) := by
      symm
      refine Finset.sum_subset Finset.inter_subset_left fun S hS hnot ↦ ?_
      have hnotpair : S ∉ ({S₁, S₂} : Finset (Finset (Fin 4))) := fun hp ↦
        hnot (Finset.mem_inter.2 ⟨hS, hp⟩)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnotpair
      simp [μ, hnotpair.1, hnotpair.2]
    rw [heq]
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun S : Finset (Fin 4) ↦ (μ S : ℝ))
      hsub (fun S _ _ ↦ by exact_mod_cast hμ_nn S)
    split_ifs at hle
    · rw [Finset.sum_singleton] at hle
      have : (μ S₂ : ℝ) = 1 / 2 := by simp [μ]
      linarith
    · rw [Finset.sum_singleton] at hle
      have : (μ S₁ : ℝ) = 1 / 2 := by simp [μ]
      linarith
    · rw [Finset.sum_empty] at hle; linarith
  exact ⟨c, T, μ, fun _ ↦ zero_le_one, ⟨0, by simp [T]⟩, hμ_nn, hμ_sum, hγ,
    expected_minRootedForestCost_le_rat SimpleGraph.connected_top (fun _ ↦ zero_le_one)
      ⟨0, by simp [T]⟩ μ hμ_nn hμ_sum hγ⟩

/-- Unconditional non-degenerate joint-hypothesis witness for **Theorem 4 (`thm:bj`,
`exists_branching_decomposition_of_preflow`)** on `bidirectedComplete (Fin 4)` with positive
non-trivial fractional preflow `x` (`rootConnectivity = 1` at `1` and `1/2` at `2, 3`). -/
theorem nonvacuity_preflow_witness :
    ∃ (x : Fin 4 × Fin 4 → ℝ) (q : ℕ) (B : Fin q → Digraph (Fin 4)) (lam : Fin q → ℝ),
      IsPreflow (bidirectedComplete (Fin 4)) 0 x ∧
      (∀ v : Fin 4, v ≠ 0 → rootConnectivity (bidirectedComplete (Fin 4)) 0 x v ≤ 1) ∧
      0 < rootConnectivity (bidirectedComplete (Fin 4)) 0 x 1 ∧
      (∀ j, IsRootedBranching (bidirectedComplete (Fin 4)) 0 (B j)) ∧
      (∀ j, 0 ≤ lam j) ∧ (∑ j : Fin q, lam j = 1) ∧
      (∀ u v,
        ∑ j ∈ @Finset.filter _ (fun j ↦ (B j).Adj u v) (Classical.decPred _)
          (Finset.univ : Finset (Fin q)), lam j ≤ x (u, v)) ∧
      (∀ v, rootConnectivity (bidirectedComplete (Fin 4)) 0 x v ≤
        ∑ j ∈ (Finset.univ : Finset (Fin q)).filter
          (fun j ↦ v ∈ branchingVerts 0 (B j)), lam j) := by
  classical
  let x : Fin 4 × Fin 4 → ℝ := fun p ↦
    if p = (0, 2) ∨ p = (0, 3) ∨ p = (2, 1) ∨ p = (3, 1) then 1 / 2 else 0
  have hpf : IsPreflow (bidirectedComplete (Fin 4)) 0 x := by
    refine ⟨fun p ↦ by dsimp [x]; split_ifs <;> norm_num, ?_, ?_⟩
    · intro p hna; rcases p with ⟨u, v⟩; dsimp only at hna
      rw [bidirectedComplete_adj, not_not] at hna; subst hna
      fin_cases u <;> simp [x]
    · intro v hv0
      rw [inDegSum_eq, outDegSum_eq, inCutSum_eq_sum, outCutSum_eq_sum,
        Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
      fin_cases v
      · exact (hv0 rfl).elim
      · simp [Fin.sum_univ_four, bidirectedComplete_adj, x]
      · simp [Fin.sum_univ_four, bidirectedComplete_adj, x]
      · simp [Fin.sum_univ_four, bidirectedComplete_adj, x]
  have hle1 : ∀ v : Fin 4, v ≠ 0 → rootConnectivity (bidirectedComplete (Fin 4)) 0 x v ≤ 1 := by
    intro v hv0
    have h1 := rootConnectivity_le_inCutSum (D := bidirectedComplete (Fin 4)) (r := 0) (v := v) x
      (S := Finset.univ.erase 0) (Finset.mem_erase.2 ⟨hv0, Finset.mem_univ _⟩)
      (Finset.notMem_erase _ _)
    have hcut : inCutSum (bidirectedComplete (Fin 4)) x (Finset.univ.erase 0) = 1 := by
      rw [inCutSum_eq_sum, Finset.sum_filter, Fintype.sum_prod_type]
      simp [Fin.sum_univ_four, bidirectedComplete_adj, x]; norm_num
    linarith
  have hpos1 : 0 < rootConnectivity (bidirectedComplete (Fin 4)) 0 x 1 := by
    have hge : (1 : ℝ) ≤ rootConnectivity (bidirectedComplete (Fin 4)) 0 x 1 := by
      rw [le_rootConnectivity_iff (by decide : (1 : Fin 4) ≠ 0)]
      intro U h1U h0U
      have hbal := inCutSum_sub_outCutSum_eq_sum_deg_diff (x := x)
        (fun u ↦ by fin_cases u <;> simp [x]) U
      have hdeg : ∀ v : Fin 4,
          inDegSum (bidirectedComplete (Fin 4)) x v - outDegSum (bidirectedComplete (Fin 4)) x v =
            if v = 1 then 1 else if v = 0 then -1 else 0 := by
        intro v
        rw [inDegSum_eq, outDegSum_eq, inCutSum_eq_sum, outCutSum_eq_sum,
          Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
        fin_cases v <;> simp [Fin.sum_univ_four, bidirectedComplete_adj, x] <;> norm_num
      simp_rw [hdeg] at hbal
      have hsumU : (∑ v ∈ U, if v = (1 : Fin 4) then (1 : ℝ) else if v = 0 then -1 else 0) = 1 := by
        rw [Finset.sum_eq_single (1 : Fin 4)]
        · simp
        · intro v hvU hv1
          have hv0 : v ≠ 0 := fun h ↦ h0U (h ▸ hvU)
          simp [hv1, hv0]
        · intro h; exact (h h1U).elim
      have hout_nn : 0 ≤ outCutSum (bidirectedComplete (Fin 4)) x U := by
        rw [outCutSum_eq_sum]; exact Finset.sum_nonneg fun p _ ↦ hpf.nonneg p
      linarith
    linarith
  obtain ⟨q, B, lam, hB, hlam_nn, hlam_sum, hlam_arc, hlam_cov⟩ :=
    exists_branching_decomposition_of_preflow hpf hle1
  exact ⟨x, q, B, lam, hpf, hle1, hpos1, hB, hlam_nn, hlam_sum, hlam_arc, hlam_cov⟩

end NonVacuityWitnesses

end Papers.arxiv_2405_12876
