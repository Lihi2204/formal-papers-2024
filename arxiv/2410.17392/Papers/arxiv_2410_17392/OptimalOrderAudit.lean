module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Rios, Jie Xu, "Experimental
   Designs for Optimizing Last-Mile Delivery", arXiv:2410.17392 (v1),
   https://arxiv.org/abs/2410.17392. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_17392.OptimalOrder
public import Papers.arxiv_2410_17392.FullDesignOptimality

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Audit of Theorem 4 Assumptions, Literal Algorithm 4, and Joint Non-Vacuity Witnesses

Companion audit to `Papers/arxiv_2410_17392/OptimalOrder.lean` for Section 3.3, Algorithm 4, and
Theorem 4 of Nicholas Rios and Jie
Xu, *Experimental Designs for Optimizing Last-Mile Delivery* (`arXiv:2410.17392v1`):

1. **Incompatibility of Unconstrained Hamiltonian Circuit Designs with Assumption (a)**:
   For `m ≥ 3`, every limiting moment matrix `Q` of designs consisting of Hamiltonian circuits has
   `incDiffVec v₁ v₂` in its nullspace and therefore cannot be positive definite
   (`not_posDef_limit_of_hamiltonianDesign`). Moreover, zeroing out all edges incident to a depot
   vertex under the metric triangle inequality forces `β_star = 0`
   (`eq_zero_of_depot_zero_and_triangle`).
2. **Literal Algorithm 4 (`\label{Alg:getoptpath}`, `main.tex:272-288`) with Arbitrary Step-2
   Vertex**:
   Formalization of `IsLiteralAlg4Output` (greedy steps from index `1` onward with an arbitrary
   first step from the depot), a concrete 7-vertex metric counterexample
   (`exists_literalAlg4_exceeds_rslApproxFactor_fin7`) whose literal Algorithm 4 tour achieves
   cost `34 > 32 = rslApproxFactor 7 * 16`, the sharp general approximation factor
   `literalAlg4ApproxFactor m = (1 / 2) * ⌈log₂ (m - 1)⌉ + 1`
   (`trueRouteCost_le_literalAlg4ApproxFactor_mul`), finite-gap stability
   (`exists_pos_gap_isLiteralAlg4Output`), and convergence in probability
   (`thm_minproblimit_literalAlg4_eps_prob`).
3. **Single-Edge Designs, Concrete `bayesEstimator` Boundary Counterexample (`main.tex:535`),
   and Full Joint Non-Vacuity Witness on `Fin 4`**:
   Construction of `singleEdgeWalk`, `singleEdgeDesign`, and `repeatedSingleEdgeDesign` yielding
   constant positive-definite moment matrix `(Fintype.card (EdgePair m))⁻¹ • 1`; a concrete
   `bayesEstimator` instantiation showing that Theorem 4's unshifted boundary claim fails with
   probability `1` for every `k` (`exists_boundary_shrinkage_bayesEstimator_prob_zero`); and a
   full joint non-vacuity witness on `Fin 4` inhabiting all hypotheses of `thm_minproblimit_prob`
   and `thm_minproblimit_eps_prob` simultaneously
   (`exists_thm_minproblimit_prob_full_witness_fin4`).
-/

public section

open Filter MeasureTheory
open scoped BigOperators Matrix Topology ENNReal

namespace Papers.arxiv_2410_17392

/-! ### 1. Incompatibility of Unconstrained Hamiltonian Designs with Assumption (a) -/

private lemma tendsto_finsetSum_audit {α β M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] (s : Finset β) {f : β → α → M} {l : Filter α} {a : β → M}
    (hf : ∀ b ∈ s, Tendsto (f b) l (𝓝 (a b))) :
    Tendsto (fun x ↦ ∑ b ∈ s, f b x) l (𝓝 (∑ b ∈ s, a b)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert b s hb ih =>
    simp only [Finset.sum_insert hb]
    exact (hf b (Finset.mem_insert_self b s)).add
      (ih fun c hc ↦ hf c (Finset.mem_insert_of_mem hc))

private lemma tendsto_mulVec_const_audit {κ : Type*} [Fintype κ]
    {A : ℕ → Matrix κ κ ℝ} {M : Matrix κ κ ℝ} (u : κ → ℝ)
    (hA : Tendsto A atTop (𝓝 M)) :
    Tendsto (fun k ↦ A k *ᵥ u) atTop (𝓝 (M *ᵥ u)) := by
  rw [tendsto_pi_nhds]
  intro i
  simp only [Matrix.mulVec, dotProduct]
  exact tendsto_finsetSum_audit Finset.univ fun j _ ↦
    (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hA i) j).mul tendsto_const_nhds

/-- **Incompatibility of Unconstrained Hamiltonian Circuit Designs with `Q.PosDef`**:
for `m ≥ 3`, if a sequence of designs `D k : Fin (n k) → Equiv.Perm (Fin m)` consists solely of
Hamiltonian circuits and its normalized moment matrix `designMomentMatrix` converges to `Q`, then
`Q` is not positive definite (because every vertex-incidence difference vector `incDiffVec v₁ v₂`
lies in the nullspace of `designMomentMatrix (D k)` for all `k` and hence of `Q`). -/
theorem not_posDef_limit_of_hamiltonianDesign {m : ℕ} (hm : 3 ≤ m)
    {n : ℕ → ℕ} (D : ∀ k, Fin (n k) → Equiv.Perm (Fin m))
    {Q : Matrix (EdgePair m) (EdgePair m) ℝ}
    (hM : Tendsto (fun k ↦ designMomentMatrix (fun i ↦ (D k i : Fin m → Fin m)))
      atTop (𝓝 Q)) :
    ¬ Q.PosDef := by
  intro hQ
  let v₁ : Fin m := ⟨0, by omega⟩
  let v₂ : Fin m := ⟨1, by omega⟩
  have hne : v₁ ≠ v₂ := by
    intro h
    have : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  let u : EdgePair m → ℝ := incDiffVec v₁ v₂
  have hu_ne : u ≠ 0 := incDiffVec_ne_zero hm hne
  have hzero_k : ∀ k : ℕ,
      designMomentMatrix (fun i ↦ (D k i : Fin m → Fin m)) *ᵥ u = 0 := by
    intro k
    rw [designMomentMatrix_def, Matrix.smul_mulVec,
      designGramMatrix_mulVec_incDiffVec_eq_zero hm (D k) v₁ v₂, smul_zero]
  have ht_Q : Tendsto (fun k ↦ designMomentMatrix (fun i ↦ (D k i : Fin m → Fin m)) *ᵥ u)
      atTop (𝓝 (Q *ᵥ u)) :=
    tendsto_mulVec_const_audit u hM
  have ht_0 : Tendsto (fun k ↦ designMomentMatrix (fun i ↦ (D k i : Fin m → Fin m)) *ᵥ u)
      atTop (𝓝 (0 : EdgePair m → ℝ)) := by
    simp_rw [hzero_k]
    exact tendsto_const_nhds
  have hQu : Q *ᵥ u = 0 := tendsto_nhds_unique ht_Q ht_0
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hQ).2 hu_ne
  rw [hQu, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

/-- **Depot-Edge Zeroing Collapses Metric Edge Costs**: if a nonnegative edge-cost vector
`β_star : EdgePair m → ℝ` satisfies the metric triangle inequality and vanishes on every edge
incident to a fixed vertex `depot : Fin m`, then `β_star = 0`. -/
theorem eq_zero_of_depot_zero_and_triangle {m : ℕ} (_hm : 0 < m) (depot : Fin m)
    {β_star : EdgePair m → ℝ}
    (htri : SatisfiesEdgeTriangleInequality β_star)
    (hdepot : ∀ e : EdgePair m, e.Inc depot → β_star e = 0) :
    β_star = 0 := by
  rcases (satisfiesEdgeTriangleInequality_iff β_star).mp htri with ⟨hnonneg_all, htri_all⟩
  have hcost_depot : ∀ w : Fin m, edgeCostFn β_star w depot = 0 := by
    intro w
    by_cases hw : w = depot
    · subst hw; exact edgeCostFn_self β_star w
    · rw [edgeCostFn_of_ne β_star hw]
      exact hdepot (mkEdgePair hw) ((EdgePair.inc_mkEdgePair_iff hw depot).mpr (Or.inr rfl))
  ext e
  have hnonneg : 0 ≤ β_star e := hnonneg_all e
  have hle : β_star e ≤ 0 := by
    have heq : edgeCostFn β_star e.1.1 e.1.2 = β_star e := by
      rw [edgeCostFn_of_ne β_star (ne_of_lt e.2), mkEdgePair_eta]
    rw [← heq]
    have hstep := htri_all e.1.1 depot e.1.2
    rw [hcost_depot e.1.1, edgeCostFn_symm β_star depot e.1.2, hcost_depot e.1.2,
      add_zero] at hstep
    exact hstep
  exact le_antisymm hle hnonneg

/-! ### 2. Literal Algorithm 4 (`\label{Alg:getoptpath}`, `main.tex:272-288`) -/

/-- Literal output predicate for Algorithm 4 (`\label{Alg:getoptpath}`, `main.tex:272-288`):
`a_hat` is a Hamiltonian tour starting at `depot` whose step-2 vertex `a_hat 1` is arbitrary and
whose subsequent steps `i ≥ 1` (`i + 1 < m`) greedily minimize
`edgeCostFn β_hat (a_hat i) (a_hat j)` over all remaining unvisited positions `j > i`. -/
def IsLiteralAlg4Output {m : ℕ} (hm : 0 < m) (depot : Fin m)
    (β_hat : EdgePair m → ℝ) (a_hat : Fin m → Fin m) : Prop :=
  Function.Bijective a_hat ∧
    a_hat ⟨0, hm⟩ = depot ∧
    ∀ i j : Fin m, 1 ≤ i.1 → i.1 + 1 < m → i < j →
      Optimization.tourStepCost (edgeCostFn β_hat) a_hat i ≤
        edgeCostFn β_hat (a_hat i) (a_hat j)

theorem isLiteralAlg4Output_def {m : ℕ} (hm : 0 < m) (depot : Fin m)
    (β_hat : EdgePair m → ℝ) (a_hat : Fin m → Fin m) :
    IsLiteralAlg4Output hm depot β_hat a_hat =
      (Function.Bijective a_hat ∧
        a_hat ⟨0, hm⟩ = depot ∧
        ∀ i j : Fin m, 1 ≤ i.1 → i.1 + 1 < m → i < j →
          Optimization.tourStepCost (edgeCostFn β_hat) a_hat i ≤
            edgeCostFn β_hat (a_hat i) (a_hat j)) := by
  rfl

@[simp]
theorem isLiteralAlg4Output_iff {m : ℕ} (hm : 0 < m) (depot : Fin m)
    (β_hat : EdgePair m → ℝ) (a_hat : Fin m → Fin m) :
    IsLiteralAlg4Output hm depot β_hat a_hat ↔
      Function.Bijective a_hat ∧
        a_hat ⟨0, hm⟩ = depot ∧
        ∀ i j : Fin m, 1 ≤ i.1 → i.1 + 1 < m → i < j →
          Optimization.tourStepCost (edgeCostFn β_hat) a_hat i ≤
            edgeCostFn β_hat (a_hat i) (a_hat j) := by
  rfl

theorem isHamiltonianTour_of_isLiteralAlg4Output {m : ℕ} {hm : 0 < m} {depot : Fin m}
    {β_hat : EdgePair m → ℝ} {a_hat : Fin m → Fin m}
    (h : IsLiteralAlg4Output hm depot β_hat a_hat) :
    IsHamiltonianTour a_hat := by
  rw [isHamiltonianTour_iff]
  exact h.1

/-- Every full nearest-neighbor tour (`IsAlg4Output`) starting at `depot` satisfies the literal
Algorithm 4 predicate `IsLiteralAlg4Output`. -/
theorem isLiteralAlg4Output_of_isAlg4Output {m : ℕ} (hm : 0 < m) (depot : Fin m)
    {β_hat : EdgePair m → ℝ} {a_hat : Fin m → Fin m}
    (h0 : a_hat ⟨0, hm⟩ = depot) (h : IsAlg4Output β_hat a_hat) :
    IsLiteralAlg4Output hm depot β_hat a_hat := by
  rcases (isAlg4Output_iff β_hat a_hat).mp h with ⟨hbij, hgreedy⟩
  exact ⟨hbij, h0, fun i j _ hi hij ↦ hgreedy i j hi hij⟩

/-- Integer-valued symmetric 7-vertex metric distance table underlying
`literalAlg4CounterexampleBeta`. -/
def literalAlg4CounterexampleNat : Fin 7 → Fin 7 → ℕ
  | 0, 0 => 0 | 0, 1 => 7 | 0, 2 => 6 | 0, 3 => 4 | 0, 4 => 4 | 0, 5 => 0 | 0, 6 => 8
  | 1, 0 => 7 | 1, 1 => 0 | 1, 2 => 1 | 1, 3 => 3 | 1, 4 => 3 | 1, 5 => 7 | 1, 6 => 1
  | 2, 0 => 6 | 2, 1 => 1 | 2, 2 => 0 | 2, 3 => 2 | 2, 4 => 2 | 2, 5 => 6 | 2, 6 => 2
  | 3, 0 => 4 | 3, 1 => 3 | 3, 2 => 2 | 3, 3 => 0 | 3, 4 => 4 | 3, 5 => 4 | 3, 6 => 4
  | 4, 0 => 4 | 4, 1 => 3 | 4, 2 => 2 | 4, 3 => 4 | 4, 4 => 0 | 4, 5 => 4 | 4, 6 => 4
  | 5, 0 => 0 | 5, 1 => 7 | 5, 2 => 6 | 5, 3 => 4 | 5, 4 => 4 | 5, 5 => 0 | 5, 6 => 8
  | 6, 0 => 8 | 6, 1 => 1 | 6, 2 => 2 | 6, 3 => 4 | 6, 4 => 4 | 6, 5 => 8 | 6, 6 => 0

private lemma literalAlg4CounterexampleNat_self (u : Fin 7) :
    literalAlg4CounterexampleNat u u = 0 := by
  revert u; decide

private lemma literalAlg4CounterexampleNat_symm (u v : Fin 7) :
    literalAlg4CounterexampleNat u v = literalAlg4CounterexampleNat v u := by
  revert u v; decide

private lemma literalAlg4CounterexampleNat_tri (u v w : Fin 7) :
    literalAlg4CounterexampleNat u w ≤
      literalAlg4CounterexampleNat u v + literalAlg4CounterexampleNat v w := by
  revert u v w; decide

private lemma literalAlg4CounterexampleNat_greedy :
    ∀ i j : Fin 7, 1 ≤ i.1 → i.1 + 1 < 7 → i < j →
      literalAlg4CounterexampleNat i ⟨(i.1 + 1) % 7, Nat.mod_lt _ i.pos⟩ ≤
        literalAlg4CounterexampleNat i j := by
  decide

/-- Symmetric 7-vertex integer metric edge-cost vector on `EdgePair 7` showing that literal
Algorithm 4 with an arbitrary step-2 vertex can exceed `rslApproxFactor 7 = 2`. -/
def literalAlg4CounterexampleBeta : EdgePair 7 → ℝ :=
  fun e ↦ (literalAlg4CounterexampleNat e.1.1 e.1.2 : ℝ)

theorem literalAlg4CounterexampleBeta_def :
    literalAlg4CounterexampleBeta =
      fun e ↦ (literalAlg4CounterexampleNat e.1.1 e.1.2 : ℝ) := by
  rfl

@[simp]
theorem literalAlg4CounterexampleBeta_apply (e : EdgePair 7) :
    literalAlg4CounterexampleBeta e = (literalAlg4CounterexampleNat e.1.1 e.1.2 : ℝ) := by
  rfl

/-- Reference Hamiltonian tour `0 → 4 → 2 → 1 → 6 → 3 → 5 → 0` of cost `16` on `Fin 7` under
`literalAlg4CounterexampleBeta`. -/
def literalAlg4CounterexampleOptTour : Fin 7 → Fin 7 :=
  ![0, 4, 2, 1, 6, 3, 5]

theorem literalAlg4CounterexampleOptTour_def :
    literalAlg4CounterexampleOptTour = ![0, 4, 2, 1, 6, 3, 5] := by
  rfl

private lemma edgeCostFn_literalAlg4CounterexampleBeta (u v : Fin 7) :
    edgeCostFn literalAlg4CounterexampleBeta u v = (literalAlg4CounterexampleNat u v : ℝ) := by
  by_cases h : u = v
  · subst h
    rw [edgeCostFn_self, literalAlg4CounterexampleNat_self, Nat.cast_zero]
  · rw [edgeCostFn_of_ne literalAlg4CounterexampleBeta h]
    rcases lt_or_gt_of_ne h with hlt | hgt
    · rw [mkEdgePair_of_lt hlt, literalAlg4CounterexampleBeta_apply]
    · rw [mkEdgePair_of_gt hgt, literalAlg4CounterexampleBeta_apply,
        literalAlg4CounterexampleNat_symm v u]

/-- **Counterexample to the Rosenkrantz–Stearns–Lewis Ratio for Literal Algorithm 4**:
on `Fin 7` under the symmetric metric `literalAlg4CounterexampleBeta`, the identity tour `id`
satisfies `IsLiteralAlg4Output` from depot `0` with cost `34`, whereas
`literalAlg4CounterexampleOptTour` is a Hamiltonian tour of cost `16`, violating
`trueRouteCost ≤ rslApproxFactor 7 * OPT` since `rslApproxFactor 7 * 16 = 2 * 16 = 32 < 34`. -/
theorem exists_literalAlg4_exceeds_rslApproxFactor_fin7 :
    SatisfiesEdgeTriangleInequality literalAlg4CounterexampleBeta ∧
    IsLiteralAlg4Output (by decide : 0 < 7) 0 literalAlg4CounterexampleBeta (id : Fin 7 → Fin 7) ∧
    IsHamiltonianTour literalAlg4CounterexampleOptTour ∧
    trueRouteCost literalAlg4CounterexampleBeta (id : Fin 7 → Fin 7) = 34 ∧
    trueRouteCost literalAlg4CounterexampleBeta literalAlg4CounterexampleOptTour = 16 ∧
    rslApproxFactor 7 *
        trueRouteCost literalAlg4CounterexampleBeta literalAlg4CounterexampleOptTour <
      trueRouteCost literalAlg4CounterexampleBeta (id : Fin 7 → Fin 7) := by
  have htri : SatisfiesEdgeTriangleInequality literalAlg4CounterexampleBeta := by
    rw [satisfiesEdgeTriangleInequality_iff]
    refine ⟨fun e ↦ Nat.cast_nonneg _, fun u v w ↦ ?_⟩
    rw [edgeCostFn_literalAlg4CounterexampleBeta, edgeCostFn_literalAlg4CounterexampleBeta,
      edgeCostFn_literalAlg4CounterexampleBeta]
    exact_mod_cast literalAlg4CounterexampleNat_tri u v w
  have hlit : IsLiteralAlg4Output (by decide : 0 < 7) 0 literalAlg4CounterexampleBeta
      (id : Fin 7 → Fin 7) := by
    rw [isLiteralAlg4Output_iff]
    refine ⟨Function.bijective_id, rfl, fun i j hi1 hi hij ↦ ?_⟩
    rw [Optimization.tourStepCost_def, Optimization.cyclicNext_def,
      edgeCostFn_literalAlg4CounterexampleBeta, edgeCostFn_literalAlg4CounterexampleBeta]
    exact_mod_cast literalAlg4CounterexampleNat_greedy i j hi1 hi hij
  have hopt_ham : IsHamiltonianTour literalAlg4CounterexampleOptTour := by
    rw [isHamiltonianTour_iff, Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, rfl⟩
    intro a b hab
    revert a b hab
    decide
  have hcost_id : trueRouteCost literalAlg4CounterexampleBeta (id : Fin 7 → Fin 7) = 34 := by
    rw [trueRouteCost_eq_cyclicTourCost_of_isHamiltonianTour (by decide : 3 ≤ 7)
        literalAlg4CounterexampleBeta (isHamiltonianTour_iff _ |>.mpr Function.bijective_id),
      Optimization.cyclicTourCost_def]
    simp_rw [Optimization.tourStepCost_def, edgeCostFn_literalAlg4CounterexampleBeta,
      Optimization.cyclicNext_def, id_eq]
    have hnat :
        (∑ i : Fin 7,
          literalAlg4CounterexampleNat i ⟨(i.1 + 1) % 7, Nat.mod_lt _ i.pos⟩) = 34 := by
      decide
    exact_mod_cast hnat
  have hcost_opt :
      trueRouteCost literalAlg4CounterexampleBeta literalAlg4CounterexampleOptTour = 16 := by
    rw [trueRouteCost_eq_cyclicTourCost_of_isHamiltonianTour (by decide : 3 ≤ 7)
        literalAlg4CounterexampleBeta hopt_ham,
      Optimization.cyclicTourCost_def]
    simp_rw [Optimization.tourStepCost_def, edgeCostFn_literalAlg4CounterexampleBeta,
      Optimization.cyclicNext_def]
    have hnat :
        (∑ i : Fin 7,
          literalAlg4CounterexampleNat (literalAlg4CounterexampleOptTour i)
            (literalAlg4CounterexampleOptTour ⟨(i.1 + 1) % 7, Nat.mod_lt _ i.pos⟩)) = 16 := by
      decide
    exact_mod_cast hnat
  have hrsl7 : rslApproxFactor 7 = 2 := by
    rw [rslApproxFactor_def, Optimization.ceil_logb_two_eq_clog_two (by decide : 1 ≤ 7)]
    have hclog : Nat.clog 2 7 = 3 := by decide
    rw [hclog]
    norm_num
  refine ⟨htri, hlit, hopt_ham, hcost_id, hcost_opt, ?_⟩
  rw [hrsl7, hcost_opt, hcost_id]
  norm_num

/-- Sharp general approximation factor
$\frac{1}{2} \lceil \log_2 (m - 1) \rceil + 1$ for literal Algorithm 4
with an arbitrary step-2 vertex. -/
noncomputable def literalAlg4ApproxFactor (m : ℕ) : ℝ :=
  (1 / 2 : ℝ) * (⌈Real.logb 2 ((m - 1 : ℕ) : ℝ)⌉ : ℝ) + 1

theorem literalAlg4ApproxFactor_def (m : ℕ) :
    literalAlg4ApproxFactor m =
      (1 / 2 : ℝ) * (⌈Real.logb 2 ((m - 1 : ℕ) : ℝ)⌉ : ℝ) + 1 := by
  rfl

private lemma literalAlg4_subset_double_bound {m : ℕ} {V : Type*} {c : V → V → ℝ}
    (h_self : ∀ v, c v v = 0) (h_symm : ∀ u v, c u v = c v u)
    (h_tri : ∀ u v w, c u w ≤ c u v + c v w)
    {τ σ : Fin m → V} (hτ_bij : Function.Bijective τ)
    (hτ_greedy : ∀ i j : Fin m, 1 ≤ i.1 → i.1 + 1 < m → i < j →
      Optimization.tourStepCost c τ i ≤ c (τ i) (τ j))
    (hσ : Function.Bijective σ)
    (S : Finset (Fin m)) (hS_ge1 : ∀ s ∈ S, 1 ≤ s.1) (hS : 2 ≤ S.card) :
    ∃ a : Fin S.card → Fin m,
      (∀ j : Fin S.card, a j ∈ S) ∧
      (∀ s ∈ S, (Finset.univ.filter (fun j : Fin S.card ↦ a j = s)).card ≤ 2) ∧
      (∑ j : Fin S.card, Optimization.tourStepCost c τ (a j)) ≤
        Optimization.cyclicTourCost c σ := by
  classical
  let eτ : Fin m ≃ V := Equiv.ofBijective τ hτ_bij
  let eσ : Fin m ≃ V := Equiv.ofBijective σ hσ
  let e : Fin m ≃ Fin m := eτ.trans eσ.symm
  have hσe : ∀ x : Fin m, σ (e x) = τ x := fun x ↦ Equiv.apply_symm_apply eσ (τ x)
  let T : Finset (Fin m) := S.map e.toEmbedding
  have hTcard : T.card = S.card := Finset.card_map e.toEmbedding
  let p : Fin S.card ↪o Fin m := T.orderEmbOfFin hTcard
  let w : Fin S.card → Fin m := fun j ↦ e.symm (p j)
  have hw_inj : Function.Injective w := e.symm.injective.comp p.injective
  have hw_mem : ∀ j : Fin S.card, w j ∈ S := by
    intro j
    have hpj : p j ∈ T := Finset.orderEmbOfFin_mem T hTcard j
    rcases Finset.mem_map.mp hpj with ⟨s, hsS, hes⟩
    have : w j = s := by
      dsimp [w]
      rw [← hes]
      exact e.symm_apply_apply s
    rwa [this]
  have hτw : ∀ j : Fin S.card, τ (w j) = σ (p j) := by
    intro j
    dsimp [w]
    rw [← hσe (e.symm (p j)), e.apply_symm_apply]
  let a : Fin S.card → Fin m := fun j ↦ min (w j) (w (Optimization.cyclicNext j))
  refine ⟨a, ?_, ?_, ?_⟩
  · intro j
    dsimp [a]
    rcases min_choice (w j) (w (Optimization.cyclicNext j)) with hmin | hmin <;>
      rw [hmin] <;> exact hw_mem _
  · intro s hs
    have hes : e s ∈ T := Finset.mem_map.mpr ⟨s, hs, rfl⟩
    have hrange : Set.range p = (T : Set (Fin m)) := Finset.range_orderEmbOfFin T hTcard
    have hes_range : e s ∈ Set.range p := by rwa [hrange]
    rcases hes_range with ⟨j₀, hj₀⟩
    have hwj₀ : w j₀ = s := by
      dsimp [w]
      rw [hj₀, e.symm_apply_apply]
    have hsub :
        Finset.univ.filter (fun j : Fin S.card ↦ a j = s) ⊆ {j₀, cyclicPrev j₀} := by
      intro j hj
      have haj : a j = s := (Finset.mem_filter.mp hj).2
      dsimp [a] at haj
      rcases min_choice (w j) (w (Optimization.cyclicNext j)) with hmin | hmin
      · rw [hmin, ← hwj₀] at haj
        have hjeq : j = j₀ := hw_inj haj
        exact Finset.mem_insert.mpr (Or.inl hjeq)
      · rw [hmin, ← hwj₀] at haj
        have hnext_eq : cyclicNext j = j₀ := by
          rw [← optimization_cyclicNext_eq]
          exact hw_inj haj
        have hjeq : j = cyclicPrev j₀ := by
          rw [← hnext_eq, cyclicPrev_cyclicNext]
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hjeq))
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · have hstep_le : ∀ j : Fin S.card,
        Optimization.tourStepCost c τ (a j) ≤
          c (σ (p j)) (σ (p (Optimization.cyclicNext j))) := by
      intro j
      have hne : w j ≠ w (Optimization.cyclicNext j) := by
        rw [optimization_cyclicNext_eq]
        exact hw_inj.ne (cyclicNext_ne_self hS j).symm
      rw [← hτw j, ← hτw (Optimization.cyclicNext j)]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hmin : a j = w j := min_eq_left (le_of_lt hlt)
        have hlt_m : (w j).1 + 1 < m := by
          have : (w j).1 < (w (Optimization.cyclicNext j)).1 := hlt
          have := (w (Optimization.cyclicNext j)).2
          omega
        rw [hmin]
        exact hτ_greedy (w j) (w (Optimization.cyclicNext j)) (hS_ge1 _ (hw_mem j)) hlt_m hlt
      · have hmin : a j = w (Optimization.cyclicNext j) := min_eq_right (le_of_lt hgt)
        have hlt_m : (w (Optimization.cyclicNext j)).1 + 1 < m := by
          have : (w (Optimization.cyclicNext j)).1 < (w j).1 := hgt
          have := (w j).2
          omega
        rw [hmin, h_symm (τ (w j)) (τ (w (Optimization.cyclicNext j)))]
        exact hτ_greedy (w (Optimization.cyclicNext j)) (w j)
          (hS_ge1 _ (hw_mem (Optimization.cyclicNext j))) hlt_m hgt
    exact (Finset.sum_le_sum fun j _ ↦ hstep_le j).trans
      (Optimization.subcycle_cost_le_cyclicTourCost (by omega : 0 < S.card)
        h_self h_tri σ p.strictMono)

private lemma literalAlg4_even_split_block_bound {m : ℕ} {V : Type*} {c : V → V → ℝ}
    (h_self : ∀ v, c v v = 0) (h_symm : ∀ u v, c u v = c v u)
    (h_tri : ∀ u v w, c u w ≤ c u v + c v w)
    {τ σ : Fin m → V} (hτ_bij : Function.Bijective τ)
    (hτ_greedy : ∀ i j : Fin m, 1 ≤ i.1 → i.1 + 1 < m → i < j →
      Optimization.tourStepCost c τ i ≤ c (τ i) (τ j))
    (hσ : Function.Bijective σ)
    {S₁ S₂ : Finset (Fin m)} (hS₁_ge1 : ∀ s ∈ S₁, 1 ≤ s.1) (hS₂_ge1 : ∀ s ∈ S₂, 1 ≤ s.1)
    (hdisj : Disjoint S₁ S₂) (hcard : S₁.card = S₂.card) (hpos : 1 ≤ S₂.card)
    (M : ℝ) (hS₁ : ∀ s ∈ S₁, M ≤ Optimization.tourStepCost c τ s)
    (hS₂ : ∀ s ∈ S₂, Optimization.tourStepCost c τ s ≤ M) :
    2 * (∑ s ∈ S₂, Optimization.tourStepCost c τ s) ≤ Optimization.cyclicTourCost c σ := by
  classical
  let S := S₁ ∪ S₂
  have hScard : S.card = 2 * S₂.card := by
    dsimp [S]
    rw [Finset.card_union_of_disjoint hdisj, hcard, two_mul]
  have hS_ge1 : ∀ s ∈ S, 1 ≤ s.1 := by
    intro s hs
    rcases Finset.mem_union.mp hs with h1 | h2
    · exact hS₁_ge1 s h1
    · exact hS₂_ge1 s h2
  obtain ⟨a, ha_mem, ha_mult, ha_sum⟩ :=
    literalAlg4_subset_double_bound h_self h_symm h_tri hτ_bij hτ_greedy hσ S hS_ge1
      (by omega : 2 ≤ S.card)
  let f : Fin m → ℝ := Optimization.tourStepCost c τ
  let mult : Fin m → ℕ := fun s ↦ (Finset.univ.filter (fun j : Fin S.card ↦ a j = s)).card
  have hfiber_sum : (∑ s ∈ S, (mult s : ℝ) * f s) = ∑ j : Fin S.card, f (a j) := by
    have h1 := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := S)
      (g := a) (f := fun j ↦ f (a j)) (fun j _ ↦ ha_mem j)
    rw [← h1]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hconst :
        (∑ j ∈ Finset.univ.filter (fun j : Fin S.card ↦ a j = s), f (a j)) =
          ∑ _j ∈ Finset.univ.filter (fun j : Fin S.card ↦ a j = s), f s :=
      Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
  have hmult_total : (∑ s ∈ S, (mult s : ℝ)) = 2 * (S₂.card : ℝ) := by
    have hnat : (∑ s ∈ S, mult s) = S.card := by
      have h2 := Finset.card_eq_sum_card_fiberwise
        (f := a) (s := Finset.univ) (t := S) (fun j _ ↦ ha_mem j)
      simpa [mult] using h2.symm
    have hcast : (∑ s ∈ S, (mult s : ℝ)) = ((∑ s ∈ S, mult s : ℕ) : ℝ) := by
      push_cast; rfl
    rw [hcast, hnat, hScard]
    push_cast; ring
  have hmult_split :
      (∑ s ∈ S₁, (mult s : ℝ)) + (∑ s ∈ S₂, (mult s : ℝ)) = 2 * (S₂.card : ℝ) := by
    rw [← Finset.sum_union hdisj]
    exact hmult_total
  have hbound₁ : (∑ s ∈ S₁, (mult s : ℝ) * M) ≤ ∑ s ∈ S₁, (mult s : ℝ) * f s :=
    Finset.sum_le_sum fun s hs ↦ mul_le_mul_of_nonneg_left (hS₁ s hs) (Nat.cast_nonneg _)
  have hbound₂ :
      (∑ s ∈ S₂, (2 * f s - (2 - (mult s : ℝ)) * M)) ≤ ∑ s ∈ S₂, (mult s : ℝ) * f s := by
    refine Finset.sum_le_sum fun s hs ↦ ?_
    have hm_le : (mult s : ℝ) ≤ 2 := by
      exact_mod_cast ha_mult s (Finset.mem_union_right S₁ hs)
    have hmul : (2 - (mult s : ℝ)) * f s ≤ (2 - (mult s : ℝ)) * M :=
      mul_le_mul_of_nonneg_left (hS₂ s hs) (by linarith)
    linarith
  have hsum_S₁ : (∑ s ∈ S₁, (mult s : ℝ) * M) = (∑ s ∈ S₁, (mult s : ℝ)) * M := by
    rw [← Finset.sum_mul]
  have hsum_S₂ :
      (∑ s ∈ S₂, (2 * f s - (2 - (mult s : ℝ)) * M)) =
        2 * (∑ s ∈ S₂, f s) + (∑ s ∈ S₂, (mult s : ℝ)) * M - 2 * (S₂.card : ℝ) * M := by
    have hsub :
        (∑ s ∈ S₂, (2 - (mult s : ℝ)) * M) =
          2 * (S₂.card : ℝ) * M - (∑ s ∈ S₂, (mult s : ℝ)) * M := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsub]
    ring
  have hmult_M :
      (∑ s ∈ S₁, (mult s : ℝ)) * M + (∑ s ∈ S₂, (mult s : ℝ)) * M =
        2 * (S₂.card : ℝ) * M := by
    rw [← add_mul, hmult_split]
  rw [hsum_S₁] at hbound₁
  rw [hsum_S₂] at hbound₂
  have htotal_le : 2 * (∑ s ∈ S₂, f s) ≤ ∑ s ∈ S, (mult s : ℝ) * f s := by
    rw [Finset.sum_union hdisj]
    linarith
  exact htotal_le.trans (hfiber_sum.le.trans ha_sum)

private lemma card_filter_lt_fin_audit {k t : ℕ} (ht : t ≤ k) :
    (Finset.univ.filter (fun i : Fin k ↦ i.1 < t)).card = t := by
  let emb : Fin t ↪ Fin k :=
    ⟨fun i ↦ ⟨i.1, lt_of_lt_of_le i.2 ht⟩, fun a b h ↦ by
      have := congrArg Fin.val h
      exact Fin.ext this⟩
  have heq : Finset.univ.filter (fun i : Fin k ↦ i.1 < t) = Finset.univ.map emb := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
  rw [heq, Finset.card_map, Finset.card_fin]

private lemma card_filter_Ico_fin_audit {k r t : ℕ} (hrt : r + t ≤ k) :
    (Finset.univ.filter (fun i : Fin k ↦ r ≤ i.1 ∧ i.1 < r + t)).card = t := by
  let emb : Fin t ↪ Fin k :=
    ⟨fun i ↦ ⟨r + i.1, by omega⟩, fun a b h ↦ by
      have := congrArg Fin.val h
      ext; dsimp at this; omega⟩
  have heq :
      Finset.univ.filter (fun i : Fin k ↦ r ≤ i.1 ∧ i.1 < r + t) = Finset.univ.map emb := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨⟨i.1 - r, by omega⟩, ?_⟩
      ext
      exact Nat.add_sub_of_le h1
    · rintro ⟨j, rfl⟩
      exact ⟨Nat.le_add_right r j.1, Nat.add_lt_add_left j.2 r⟩
  rw [heq, Finset.card_map, Finset.card_fin]

private lemma sum_dyadic_blocks_audit {k : ℕ} (hk : 0 < k) (g : Fin k → ℝ) :
    ∀ L : ℕ,
      g ⟨0, hk⟩ +
          (∑ s ∈ Finset.range L,
            ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ 2 ^ s ≤ i.1 ∧ i.1 < 2 ^ (s + 1)), g i) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < 2 ^ L), g i
  | 0 => by
    rw [Finset.range_zero, Finset.sum_empty, add_zero, pow_zero]
    have h0 : Finset.univ.filter (fun i : Fin k ↦ i.1 < 1) = {⟨0, hk⟩} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      omega
    rw [h0, Finset.sum_singleton]
  | L + 1 => by
    rw [Finset.sum_range_succ, ← add_assoc, sum_dyadic_blocks_audit hk g L]
    have hdisj :
        Disjoint (Finset.univ.filter (fun i : Fin k ↦ i.1 < 2 ^ L))
          (Finset.univ.filter (fun i : Fin k ↦ 2 ^ L ≤ i.1 ∧ i.1 < 2 ^ (L + 1))) := by
      rw [Finset.disjoint_filter]
      intro i _ h1 h2
      omega
    have hunion :
        Finset.univ.filter (fun i : Fin k ↦ i.1 < 2 ^ L) ∪
            Finset.univ.filter (fun i : Fin k ↦ 2 ^ L ≤ i.1 ∧ i.1 < 2 ^ (L + 1)) =
          Finset.univ.filter (fun i : Fin k ↦ i.1 < 2 ^ (L + 1)) := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      have hpow : 2 ^ L ≤ 2 ^ (L + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ L)
      omega
    rw [← Finset.sum_union hdisj, hunion]

private lemma literalAlg4_cyclicTourCost_bound {k : ℕ} (hk : 1 ≤ k) {V : Type*} {c : V → V → ℝ}
    (h_self : ∀ v, c v v = 0) (h_nonneg : ∀ u v, 0 ≤ c u v)
    (h_symm : ∀ u v, c u v = c v u) (h_tri : ∀ u v w, c u w ≤ c u v + c v w)
    {τ σ : Fin (k + 1) → V} (hτ_bij : Function.Bijective τ)
    (hτ_greedy : ∀ i j : Fin (k + 1), 1 ≤ i.1 → i.1 + 1 < k + 1 → i < j →
      Optimization.tourStepCost c τ i ≤ c (τ i) (τ j))
    (hσ : Function.Bijective σ) :
    Optimization.cyclicTourCost c τ ≤
      ((1 / 2 : ℝ) * (Nat.clog 2 k : ℝ) + 1) * Optimization.cyclicTourCost c σ := by
  classical
  have hk_pos : 0 < k := by omega
  let f : Fin (k + 1) → ℝ := Optimization.tourStepCost c τ
  let g : Fin k → ℝ := fun i ↦ f i.succ
  let π : Equiv.Perm (Fin k) := Tuple.sort (fun i ↦ -g i)
  have hπ_anti : ∀ {i j : Fin k}, i ≤ j → g (π j) ≤ g (π i) := fun hij ↦
    neg_le_neg_iff.mp (Tuple.monotone_sort (fun x ↦ -g x) hij)
  have hstep0 : f 0 ≤ (1 / 2 : ℝ) * Optimization.cyclicTourCost c σ :=
    Optimization.tourStepCost_le_half_cyclicTourCost h_self h_symm h_tri τ hσ.2 0
  have htop : g (π ⟨0, hk_pos⟩) ≤ (1 / 2 : ℝ) * Optimization.cyclicTourCost c σ :=
    Optimization.tourStepCost_le_half_cyclicTourCost h_self h_symm h_tri τ hσ.2
      (π ⟨0, hk_pos⟩).succ
  let emb : Fin k ↪ Fin (k + 1) :=
    ⟨fun i ↦ (π i).succ, fun a b h ↦ π.injective (Fin.succ_injective k h)⟩
  have hblock_bound : ∀ s : ℕ,
      (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ 2 ^ s ≤ i.1 ∧ i.1 < 2 ^ (s + 1)), g (π i)) ≤
        (1 / 2 : ℝ) * Optimization.cyclicTourCost c σ := by
    intro s
    let r : ℕ := 2 ^ s
    let t : ℕ := min (2 ^ (s + 1)) k - 2 ^ s
    rcases Nat.eq_zero_or_pos t with ht0 | ht_pos
    · have hempty :
          Finset.univ.filter (fun i : Fin k ↦ 2 ^ s ≤ i.1 ∧ i.1 < 2 ^ (s + 1)) = ∅ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        have hi := i.2
        have hmin : min (2 ^ (s + 1)) k ≤ 2 ^ s := Nat.sub_eq_zero_iff_le.mp ht0
        omega
      rw [hempty, Finset.sum_empty]
      exact mul_nonneg (by norm_num) (Optimization.cyclicTourCost_nonneg h_nonneg σ)
    · have hr_le_min : r ≤ min (2 ^ (s + 1)) k := by omega
      have hrt_eq : r + t = min (2 ^ (s + 1)) k := Nat.add_sub_of_le hr_le_min
      have hrt_le_k : r + t ≤ k := hrt_eq ▸ Nat.min_le_right _ _
      have ht_le_r : t ≤ r := by
        have h1 : r + t ≤ 2 ^ (s + 1) := hrt_eq ▸ Nat.min_le_left _ _
        have h2 : 2 ^ (s + 1) = r + r := by dsimp [r]; rw [pow_succ, mul_two]
        omega
      let I₁ : Finset (Fin k) := Finset.univ.filter (fun i : Fin k ↦ i.1 < t)
      let I₂ : Finset (Fin k) := Finset.univ.filter (fun i : Fin k ↦ r ≤ i.1 ∧ i.1 < r + t)
      have hI₂_eq :
          Finset.univ.filter (fun i : Fin k ↦ 2 ^ s ≤ i.1 ∧ i.1 < 2 ^ (s + 1)) = I₂ := by
        ext i
        simp only [I₂, Finset.mem_filter, Finset.mem_univ, true_and, hrt_eq, lt_min_iff]
        have hi := i.2
        dsimp [r]
        tauto
      have hI_disj : Disjoint I₁ I₂ := by
        rw [Finset.disjoint_filter]
        intro i _ hi1 hi2
        omega
      let S₁ : Finset (Fin (k + 1)) := I₁.map emb
      let S₂ : Finset (Fin (k + 1)) := I₂.map emb
      have hS₁_ge1 : ∀ x ∈ S₁, 1 ≤ x.1 := by
        intro x hx
        rcases Finset.mem_map.mp hx with ⟨i, _, rfl⟩
        exact Nat.succ_le_succ (Nat.zero_le (π i).1)
      have hS₂_ge1 : ∀ x ∈ S₂, 1 ≤ x.1 := by
        intro x hx
        rcases Finset.mem_map.mp hx with ⟨i, _, rfl⟩
        exact Nat.succ_le_succ (Nat.zero_le (π i).1)
      have hS_disj : Disjoint S₁ S₂ := (Finset.disjoint_map emb).mpr hI_disj
      have hS_card : S₁.card = S₂.card := by
        rw [Finset.card_map, Finset.card_map, card_filter_lt_fin_audit (by omega),
          card_filter_Ico_fin_audit hrt_le_k]
      have hS₂_pos : 1 ≤ S₂.card := by
        rw [Finset.card_map, card_filter_Ico_fin_audit hrt_le_k]
        exact ht_pos
      let r_fin : Fin k := ⟨r, by omega⟩
      let M : ℝ := g (π r_fin)
      have hM_S₁ : ∀ x ∈ S₁, M ≤ f x := by
        intro x hx
        rcases Finset.mem_map.mp hx with ⟨i, hiI₁, rfl⟩
        have hi_lt : i.1 < t := (Finset.mem_filter.mp hiI₁).2
        have hi_le_r : i ≤ r_fin := Fin.le_def.mpr (le_trans (le_of_lt hi_lt) ht_le_r)
        exact hπ_anti hi_le_r
      have hM_S₂ : ∀ x ∈ S₂, f x ≤ M := by
        intro x hx
        rcases Finset.mem_map.mp hx with ⟨i, hiI₂, rfl⟩
        have hr_le_i : r_fin ≤ i := Fin.le_def.mpr (Finset.mem_filter.mp hiI₂).2.1
        exact hπ_anti hr_le_i
      have h2 := literalAlg4_even_split_block_bound h_self h_symm h_tri hτ_bij hτ_greedy hσ
        hS₁_ge1 hS₂_ge1 hS_disj hS_card hS₂_pos M hM_S₁ hM_S₂
      rw [Finset.sum_map] at h2
      rw [hI₂_eq]
      change 2 * (∑ i ∈ I₂, g (π i)) ≤ Optimization.cyclicTourCost c σ at h2
      linarith
  let L : ℕ := Nat.clog 2 k
  have hsum_rest :
      g (π ⟨0, hk_pos⟩) +
          (∑ s ∈ Finset.range L,
            ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ 2 ^ s ≤ i.1 ∧ i.1 < 2 ^ (s + 1)),
              g (π i)) =
        ∑ i : Fin k, g i := by
    rw [sum_dyadic_blocks_audit hk_pos (fun i ↦ g (π i)) L]
    have hpow : k ≤ 2 ^ L := Nat.le_pow_clog (by decide) k
    have huniv : Finset.univ.filter (fun i : Fin k ↦ i.1 < 2 ^ L) = Finset.univ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact lt_of_lt_of_le i.2 hpow
    rw [huniv]
    exact Equiv.sum_comp π g
  have hrange_bound :
      (∑ s ∈ Finset.range L,
          ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ 2 ^ s ≤ i.1 ∧ i.1 < 2 ^ (s + 1)),
            g (π i)) ≤
        (L : ℝ) * ((1 / 2 : ℝ) * Optimization.cyclicTourCost c σ) := by
    refine (Finset.sum_le_sum fun s _ ↦ hblock_bound s).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsplit : Optimization.cyclicTourCost c τ = f 0 + ∑ i : Fin k, g i := by
    rw [Optimization.cyclicTourCost_def, Fin.sum_univ_succ]
  linarith

/-- **Sharp General Approximation Bound for Literal Algorithm 4**:
for `m ≥ 3`, if `β_star` satisfies the metric triangle inequality, then every literal Algorithm 4
output `a_nn` from `depot` and every Hamiltonian tour `a_star` satisfy
`trueRouteCost β_star a_nn ≤ literalAlg4ApproxFactor m * trueRouteCost β_star a_star`, where
`literalAlg4ApproxFactor m = (1 / 2) * ⌈log₂ (m - 1)⌉ + 1`. -/
theorem trueRouteCost_le_literalAlg4ApproxFactor_mul {m : ℕ} (hm : 3 ≤ m) (depot : Fin m)
    {β_star : EdgePair m → ℝ} (htri : SatisfiesEdgeTriangleInequality β_star)
    {a_nn a_star : Fin m → Fin m}
    (hnn : IsLiteralAlg4Output (by omega : 0 < m) depot β_star a_nn)
    (hstar : IsHamiltonianTour a_star) :
    trueRouteCost β_star a_nn ≤ literalAlg4ApproxFactor m * trueRouteCost β_star a_star := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rcases (satisfiesEdgeTriangleInequality_iff β_star).mp htri with ⟨hnonneg, htri_all⟩
  rw [trueRouteCost_eq_cyclicTourCost_of_isHamiltonianTour hm β_star
      (isHamiltonianTour_of_isLiteralAlg4Output hnn),
    trueRouteCost_eq_cyclicTourCost_of_isHamiltonianTour hm β_star hstar,
    literalAlg4ApproxFactor_def]
  have hsub : k + 1 - 1 = k := Nat.add_sub_cancel k 1
  rw [hsub, Optimization.ceil_logb_two_eq_clog_two (by omega : 1 ≤ k), Int.cast_natCast]
  exact literalAlg4_cyclicTourCost_bound (by omega : 1 ≤ k) (edgeCostFn_self β_star)
    (edgeCostFn_nonneg hnonneg) (edgeCostFn_symm β_star) htri_all
    hnn.1 hnn.2.2 ((isHamiltonianTour_iff a_star).mp hstar)

private lemma exists_pos_lower_bound_of_finite_audit {α : Type*} [Finite α] (f : α → ℝ) :
    ∃ δ > 0, ∀ a : α, 0 < f a → 2 * δ ≤ f a := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let S : Finset ℝ := (Finset.univ.image f).filter (fun x ↦ 0 < x)
  by_cases hS : S.Nonempty
  · refine ⟨S.min' hS / 2, ?_, ?_⟩
    · have hpos : 0 < S.min' hS := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
      linarith
    · intro a ha
      have haS : f a ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f (Finset.mem_univ a), ha⟩
      have hle : S.min' hS ≤ f a := Finset.min'_le S (f a) haS
      linarith
  · refine ⟨1, by norm_num, ?_⟩
    intro a ha
    have haS : f a ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f (Finset.mem_univ a), ha⟩
    exact absurd ⟨f a, haS⟩ hS

/-- **Finite-Gap Stability of Literal Algorithm 4 Tours**: for any `β_star : EdgePair m → ℝ`,
there exists `δ > 0` such that whenever `∀ e, |β_hat e - β_star e| < δ`, every literal
Algorithm 4 output `a_hat` under `β_hat` is also a literal Algorithm 4 output under `β_star`. -/
theorem exists_pos_gap_isLiteralAlg4Output {m : ℕ} (hm : 0 < m) (depot : Fin m)
    (β_star : EdgePair m → ℝ) :
    ∃ δ > 0, ∀ β_hat : EdgePair m → ℝ,
      (∀ e : EdgePair m, |β_hat e - β_star e| < δ) →
        ∀ a_hat : Fin m → Fin m,
          IsLiteralAlg4Output hm depot β_hat a_hat →
            IsLiteralAlg4Output hm depot β_star a_hat := by
  obtain ⟨δ, hδ_pos, hδ_gap⟩ := exists_pos_lower_bound_of_finite_audit
    (fun p : (Fin m × Fin m) × (Fin m × Fin m) ↦
      edgeCostFn β_star p.1.1 p.1.2 - edgeCostFn β_star p.2.1 p.2.2)
  refine ⟨δ, hδ_pos, fun β_hat hβ a_hat ha ↦ ⟨ha.1, ha.2.1, fun i j hi1 hi hij ↦ ?_⟩⟩
  have hstep_hat := ha.2.2 i j hi1 hi hij
  rw [Optimization.tourStepCost_def] at hstep_hat ⊢
  by_contra hlt
  push Not at hlt
  have hgap := hδ_gap ((a_hat i, a_hat (Optimization.cyclicNext i)), (a_hat i, a_hat j))
    (sub_pos.mpr hlt)
  dsimp only at hgap
  have h1 := (abs_lt.mp (abs_edgeCostFn_sub_lt hδ_pos hβ
    (a_hat i) (a_hat (Optimization.cyclicNext i)))).1
  have h2 := (abs_lt.mp (abs_edgeCostFn_sub_lt hδ_pos hβ (a_hat i) (a_hat j))).2
  linarith

/-- **Theorem 4 Analogue for Literal Algorithm 4**: under Theorem 4(a)–(b) (`3 ≤ m`), any sequence
of literal Algorithm 4 outputs `a_hat k ω` from `depot` converges in probability to the sharp
approximation bound `literalAlg4ApproxFactor m * trueRouteCost β_star a_star` for `trueRouteCost`,
and to `literalAlg4ApproxFactor m * trueRouteCost β_star a_star + ε_tol` for `predictedRouteCost`
and every `ε_tol > 0`. -/
theorem thm_minproblimit_literalAlg4_eps_prob
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {m : ℕ} (hm : 3 ≤ m)
    (depot : Fin m)
    {n : ℕ → ℕ} (hn : Tendsto (fun k ↦ (n k : ℝ)) atTop atTop)
    (D : ∀ k, Fin (n k) → (Fin m → Fin m))
    (R : Matrix (EdgePair m) (EdgePair m) ℝ)
    (μ β_star : EdgePair m → ℝ)
    (ε : ∀ k, Ω → Fin (n k) → ℝ)
    {Q : Matrix (EdgePair m) (EdgePair m) ℝ} (hQ : Q.PosDef)
    (hM : Tendsto (fun k ↦ designMomentMatrix (D k)) atTop (𝓝 Q))
    (hε : ∀ η > 0, Tendsto
      (fun k ↦ P {ω | ∃ e : EdgePair m,
        η ≤ |((n k : ℝ)⁻¹ • ((designMatrix (D k))ᵀ *ᵥ ε k ω)) e|})
      atTop (𝓝 0))
    (htri : SatisfiesEdgeTriangleInequality β_star)
    {a_star : Fin m → Fin m} (hstar : IsOptimalCircuit β_star (hamiltonianTours m) a_star)
    {a_hat : ℕ → Ω → (Fin m → Fin m)}
    (ha_hat : ∀ k ω, IsLiteralAlg4Output (by omega : 0 < m) depot
      (bayesEstimator (designMatrix (D k)) R μ (observedCostVec (D k) β_star (ε k ω)))
      (a_hat k ω)) :
    Tendsto
      (fun k ↦ P {ω |
        literalAlg4ApproxFactor m * trueRouteCost β_star a_star <
          trueRouteCost β_star (a_hat k ω)})
      atTop (𝓝 0) ∧
    ∀ ε_tol > 0, Tendsto
      (fun k ↦ P {ω |
        literalAlg4ApproxFactor m * trueRouteCost β_star a_star + ε_tol <
          predictedRouteCost
            (bayesEstimator (designMatrix (D k)) R μ (observedCostVec (D k) β_star (ε k ω)))
            (a_hat k ω)})
      atTop (𝓝 0) := by
  have hm0 : 0 < m := by omega
  obtain ⟨δ₀, hδ₀_pos, hδ₀_stab⟩ := exists_pos_gap_isLiteralAlg4Output hm0 depot β_star
  have hstar_ham : IsHamiltonianTour a_star :=
    (mem_hamiltonianTours_iff a_star).mp ((isOptimalCircuit_iff _ _ _).mp hstar).1
  refine ⟨?_, fun ε_tol hε_tol ↦ ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_measure_bayesEstimator_dist_gt_zero P hn D R μ β_star ε hQ hM hε hδ₀_pos)
      (Eventually.of_forall (fun _ ↦ zero_le)) (Eventually.of_forall fun k ↦ ?_)
    refine measure_mono fun ω hω ↦ ?_
    rw [Set.mem_ofPred] at hω ⊢
    by_contra hnot
    push Not at hnot
    have hnn_star : IsLiteralAlg4Output hm0 depot β_star (a_hat k ω) :=
      hδ₀_stab _ hnot (a_hat k ω) (ha_hat k ω)
    have hle := trueRouteCost_le_literalAlg4ApproxFactor_mul hm depot htri hnn_star hstar_ham
    exact not_le_of_gt hω hle
  · have hcard_pos : (0 : ℝ) < (Fintype.card (EdgePair m) : ℝ) + 1 := by positivity
    let δ : ℝ := min δ₀ (ε_tol / ((Fintype.card (EdgePair m) : ℝ) + 1))
    have hδ_pos : 0 < δ := lt_min hδ₀_pos (div_pos hε_tol hcard_pos)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_measure_bayesEstimator_dist_gt_zero P hn D R μ β_star ε hQ hM hε hδ_pos)
      (Eventually.of_forall (fun _ ↦ zero_le)) (Eventually.of_forall fun k ↦ ?_)
    refine measure_mono fun ω hω ↦ ?_
    rw [Set.mem_ofPred] at hω ⊢
    by_contra hnot
    push Not at hnot
    let β_hat := bayesEstimator (designMatrix (D k)) R μ (observedCostVec (D k) β_star (ε k ω))
    have hnn_star : IsLiteralAlg4Output hm0 depot β_star (a_hat k ω) :=
      hδ₀_stab β_hat (fun e ↦ lt_of_lt_of_le (hnot e) (min_le_left _ _))
        (a_hat k ω) (ha_hat k ω)
    have htrue_le := trueRouteCost_le_literalAlg4ApproxFactor_mul hm depot htri hnn_star hstar_ham
    have hdiff := abs_predictedRouteCost_sub_trueRouteCost_le β_hat β_star (a_hat k ω)
    have hsum_le : (∑ e : EdgePair m, |β_hat e - β_star e|) ≤ ε_tol := by
      calc
        (∑ e : EdgePair m, |β_hat e - β_star e|)
          ≤ ∑ _e : EdgePair m, (ε_tol / ((Fintype.card (EdgePair m) : ℝ) + 1)) :=
          Finset.sum_le_sum fun e _ ↦ le_of_lt (lt_of_lt_of_le (hnot e) (min_le_right _ _))
        _ = (Fintype.card (EdgePair m) : ℝ) *
            (ε_tol / ((Fintype.card (EdgePair m) : ℝ) + 1)) := by simp
        _ ≤ ((Fintype.card (EdgePair m) : ℝ) + 1) *
            (ε_tol / ((Fintype.card (EdgePair m) : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right (by linarith) (le_of_lt (div_pos hε_tol hcard_pos))
        _ = ε_tol := mul_div_cancel₀ ε_tol (ne_of_gt hcard_pos)
    have hpred_le := (abs_le.mp (hdiff.trans hsum_le)).2
    linarith

/-- **Theorem 4, Probability-1 Convergence Form for Literal Algorithm 4**: on a probability
space `(Ω, P)` (`[IsProbabilityMeasure P]`, `3 ≤ m`),
under Assumptions (a) and (b), both
$P(\tau(\hat{\mathbf{a}}) \le C' \tau(\mathbf{a}^*)) \to 1$ and, for every $\varepsilon > 0$,
$P(\hat{y}(\hat{\mathbf{a}}) \le C' \tau(\mathbf{a}^*) + \varepsilon) \to 1$ as $n \to \infty$,
where $C' = \frac{1}{2}\lceil \log_2(m - 1) \rceil + 1$. -/
theorem thm_minproblimit_literalAlg4_eps_prob_one
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {m : ℕ} (hm : 3 ≤ m) (depot : Fin m)
    {n : ℕ → ℕ} (hn : Tendsto (fun k ↦ (n k : ℝ)) atTop atTop)
    (D : ∀ k, Fin (n k) → (Fin m → Fin m))
    (R : Matrix (EdgePair m) (EdgePair m) ℝ)
    (μ β_star : EdgePair m → ℝ)
    (ε : ∀ k, Ω → Fin (n k) → ℝ)
    {Q : Matrix (EdgePair m) (EdgePair m) ℝ} (hQ : Q.PosDef)
    (hM : Tendsto (fun k ↦ designMomentMatrix (D k)) atTop (𝓝 Q))
    (hε : ∀ η > 0, Tendsto
      (fun k ↦ P {ω | ∃ e : EdgePair m,
        η ≤ |((n k : ℝ)⁻¹ • ((designMatrix (D k))ᵀ *ᵥ ε k ω)) e|})
      atTop (𝓝 0))
    (htri : SatisfiesEdgeTriangleInequality β_star)
    {a_star : Fin m → Fin m} (hstar : IsOptimalCircuit β_star (hamiltonianTours m) a_star)
    {a_hat : ℕ → Ω → (Fin m → Fin m)}
    (ha_hat : ∀ k ω, IsLiteralAlg4Output (by omega : 0 < m) depot
      (bayesEstimator (designMatrix (D k)) R μ (observedCostVec (D k) β_star (ε k ω)))
      (a_hat k ω)) :
    Tendsto
      (fun k ↦ P {ω |
        trueRouteCost β_star (a_hat k ω) ≤
          literalAlg4ApproxFactor m * trueRouteCost β_star a_star})
      atTop (𝓝 1) ∧
    ∀ ε_tol > 0, Tendsto
      (fun k ↦ P {ω |
        predictedRouteCost
          (bayesEstimator (designMatrix (D k)) R μ (observedCostVec (D k) β_star (ε k ω)))
          (a_hat k ω) ≤
          literalAlg4ApproxFactor m * trueRouteCost β_star a_star + ε_tol})
      atTop (𝓝 1) := by
  have h0 := thm_minproblimit_literalAlg4_eps_prob P hm depot hn D R μ β_star ε hQ hM hε htri
    hstar ha_hat
  have hcomp : ∀ (f : ℕ → Ω → ℝ) (c : ℝ),
      Tendsto (fun k ↦ P {ω | c < f k ω}) atTop (𝓝 0) →
      Tendsto (fun k ↦ P {ω | f k ω ≤ c}) atTop (𝓝 1) := by
    intro f c hbad
    have hsub : Tendsto (fun k ↦ (1 : ℝ≥0∞) - P {ω | c < f k ω}) atTop (𝓝 1) := by
      have h := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞))) hbad
        (Or.inl ENNReal.one_ne_top)
      rwa [tsub_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hsub tendsto_const_nhds
      (Eventually.of_forall fun k ↦ ?_) (Eventually.of_forall fun k ↦ ?_)
    · rw [tsub_le_iff_right]
      have hunion : Set.univ = {ω | f k ω ≤ c} ∪ {ω | c < f k ω} := by
        ext ω
        simp only [Set.mem_univ, Set.mem_union, Set.mem_ofPred, true_iff]
        exact le_or_gt _ _
      calc
        (1 : ℝ≥0∞) = P Set.univ := measure_univ.symm
        _ = P ({ω | f k ω ≤ c} ∪ {ω | c < f k ω}) := by rw [hunion]
        _ ≤ P {ω | f k ω ≤ c} + P {ω | c < f k ω} := measure_union_le _ _
    · calc
        P {ω | f k ω ≤ c} ≤ P Set.univ := measure_mono (Set.subset_univ _)
        _ = 1 := measure_univ
  exact ⟨hcomp (fun k ω ↦ trueRouteCost β_star (a_hat k ω)) _ h0.1,
    fun ε_tol hε_tol ↦ hcomp (fun k ω ↦ predictedRouteCost
      (bayesEstimator (designMatrix (D k)) R μ (observedCostVec (D k) β_star (ε k ω)))
      (a_hat k ω)) _ (h0.2 ε_tol hε_tol)⟩

/-! ### 3. Single-Edge Designs, Concrete Boundary Counterexample, and Full `Fin 4` Witness -/

/-- Closed walk on `Fin m` traversing the single undirected edge `e : EdgePair m` by visiting
`e.1.1` at position `0` and `e.1.2` at all remaining positions. -/
def singleEdgeWalk {m : ℕ} (e : EdgePair m) : Fin m → Fin m :=
  fun r ↦ if r.1 = 0 then e.1.1 else e.1.2

theorem singleEdgeWalk_def {m : ℕ} (e : EdgePair m) :
    singleEdgeWalk e = fun r ↦ if r.1 = 0 then e.1.1 else e.1.2 := by
  rfl

@[simp]
theorem singleEdgeWalk_apply {m : ℕ} (e : EdgePair m) (r : Fin m) :
    singleEdgeWalk e r = if r.1 = 0 then e.1.1 else e.1.2 := by
  rfl

/-- For `m ≥ 2`, `singleEdgeWalk e` traverses an undirected edge `e' : EdgePair m` if and only if
`e' = e`. -/
theorem tourHasEdge_singleEdgeWalk_iff {m : ℕ} (hm : 2 ≤ m) (e e' : EdgePair m) :
    tourHasEdge (singleEdgeWalk e) e' ↔ e' = e := by
  rw [tourHasEdge_iff]
  constructor
  · rintro ⟨r, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · have hmem : ∀ x : Fin m, singleEdgeWalk e x = e.1.1 ∨ singleEdgeWalk e x = e.1.2 := by
        intro x; rw [singleEdgeWalk_apply]; split_ifs <;> simp
      rcases hmem r with hr | hr <;> rcases hmem (cyclicNext r) with hn | hn
      · exact absurd ((h1.symm.trans hr).trans (hn.symm.trans h2)) (ne_of_lt e'.2)
      · exact Subtype.ext (Prod.ext (h1.symm.trans hr) (h2.symm.trans hn))
      · have hlt : e.1.2 < e.1.1 := by rw [← hr, h1, ← hn, h2]; exact e'.2
        exact absurd hlt (not_lt_of_gt e.2)
      · exact absurd ((h1.symm.trans hr).trans (hn.symm.trans h2)) (ne_of_lt e'.2)
    · have hmem : ∀ x : Fin m, singleEdgeWalk e x = e.1.1 ∨ singleEdgeWalk e x = e.1.2 := by
        intro x; rw [singleEdgeWalk_apply]; split_ifs <;> simp
      rcases hmem r with hr | hr <;> rcases hmem (cyclicNext r) with hn | hn
      · exact absurd ((h1.symm.trans hr).trans (hn.symm.trans h2)) (ne_of_gt e'.2)
      · have hlt : e.1.2 < e.1.1 := by rw [← hn, h2, ← hr, h1]; exact e'.2
        exact absurd hlt (not_lt_of_gt e.2)
      · exact Subtype.ext (Prod.ext (h2.symm.trans hn) (h1.symm.trans hr))
      · exact absurd ((h1.symm.trans hr).trans (hn.symm.trans h2)) (ne_of_gt e'.2)
  · rintro rfl
    refine ⟨⟨0, by omega⟩, Or.inl ⟨?_, ?_⟩⟩
    · simp
    · rw [singleEdgeWalk_apply, cyclicNext_def]
      have hne : (0 + 1) % m ≠ 0 := by
        rw [zero_add, Nat.mod_eq_of_lt (by omega : 1 < m)]
        omega
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hne

/-- For `m ≥ 2`, the coded regressor vector `codeVec (singleEdgeWalk e)` is the standard basis
vector `Pi.single e 1`. -/
theorem codeVec_singleEdgeWalk {m : ℕ} (hm : 2 ≤ m) (e : EdgePair m) :
    codeVec (singleEdgeWalk e) = Pi.single e (1 : ℝ) := by
  ext e'
  rw [codeVec_apply, edgeIndicator_apply, Pi.single_apply]
  by_cases h : e' = e
  · subst h
    have hhas : tourHasEdge (singleEdgeWalk e') e' :=
      (tourHasEdge_singleEdgeWalk_iff hm e' e').mpr rfl
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hhas hn),
      ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn)]
  · have hnot : ¬ tourHasEdge (singleEdgeWalk e) e' :=
      fun ht ↦ h ((tourHasEdge_singleEdgeWalk_iff hm e e').mp ht)
    rw [ite_eq_right_iff.mpr (fun ht ↦ absurd ht hnot),
      ite_eq_right_iff.mpr (fun ht ↦ absurd ht h)]

/-- Enumeration of all single-edge walks on `Fin m`, yielding an orthogonal design with identity
Gram matrix. -/
noncomputable def singleEdgeDesign (m : ℕ) :
    Fin (Fintype.card (EdgePair m)) → (Fin m → Fin m) :=
  fun i ↦ singleEdgeWalk ((Fintype.equivFin (EdgePair m)).symm i)

theorem singleEdgeDesign_def (m : ℕ) :
    singleEdgeDesign m =
      fun i ↦ singleEdgeWalk ((Fintype.equivFin (EdgePair m)).symm i) := by
  rfl

@[simp]
theorem singleEdgeDesign_apply (m : ℕ) (i : Fin (Fintype.card (EdgePair m))) :
    singleEdgeDesign m i = singleEdgeWalk ((Fintype.equivFin (EdgePair m)).symm i) := by
  rfl

/-- For `m ≥ 2`, the unnormalized Gram matrix of `singleEdgeDesign m` is the identity matrix. -/
theorem designGramMatrix_singleEdgeDesign {m : ℕ} (hm : 2 ≤ m) :
    designGramMatrix (singleEdgeDesign m) = (1 : Matrix (EdgePair m) (EdgePair m) ℝ) := by
  ext e₁ e₂
  rw [designGramMatrix_apply, Matrix.one_apply]
  have hcomp := Equiv.sum_comp (Fintype.equivFin (EdgePair m)).symm
    (fun e : EdgePair m ↦ edgeIndicator (singleEdgeWalk e) e₁ * edgeIndicator (singleEdgeWalk e) e₂)
  simp_rw [singleEdgeDesign_apply]
  rw [hcomp]
  have hterm : ∀ e : EdgePair m,
      edgeIndicator (singleEdgeWalk e) e₁ * edgeIndicator (singleEdgeWalk e) e₂ =
        if e = e₁ then (if e₁ = e₂ then 1 else 0) else 0 := by
    intro e
    have h1 : edgeIndicator (singleEdgeWalk e) e₁ = if e₁ = e then 1 else 0 := by
      have := congrFun (codeVec_singleEdgeWalk hm e) e₁
      rwa [codeVec_apply, Pi.single_apply] at this
    have h2 : edgeIndicator (singleEdgeWalk e) e₂ = if e₂ = e then 1 else 0 := by
      have := congrFun (codeVec_singleEdgeWalk hm e) e₂
      rwa [codeVec_apply, Pi.single_apply] at this
    rw [h1, h2]
    by_cases h1e : e₁ = e
    · subst h1e
      by_cases h12 : e₁ = e₂
      · subst h12; simp
      · have h21 : e₂ ≠ e₁ := Ne.symm h12
        simp [h12, h21]
    · have hne : e ≠ e₁ := Ne.symm h1e
      simp [h1e, hne]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- For `m ≥ 2`, the normalized moment matrix of `singleEdgeDesign m` is
`(Fintype.card (EdgePair m) : ℝ)⁻¹ • 1`. -/
theorem designMomentMatrix_singleEdgeDesign {m : ℕ} (hm : 2 ≤ m) :
    designMomentMatrix (singleEdgeDesign m) =
      (Fintype.card (EdgePair m) : ℝ)⁻¹ • (1 : Matrix (EdgePair m) (EdgePair m) ℝ) := by
  rw [designMomentMatrix_def, designGramMatrix_singleEdgeDesign hm]

private lemma card_edgePair_pos {m : ℕ} (hm : 2 ≤ m) : 0 < Fintype.card (EdgePair m) := by
  rw [card_edgePair]
  exact Nat.choose_pos hm

/-- For `m ≥ 2`, `designMomentMatrix (singleEdgeDesign m)` is positive definite. -/
theorem designMomentMatrix_singleEdgeDesign_posDef {m : ℕ} (hm : 2 ≤ m) :
    (designMomentMatrix (singleEdgeDesign m)).PosDef := by
  rw [designMomentMatrix_singleEdgeDesign hm]
  have hpos : (0 : ℝ) < (Fintype.card (EdgePair m) : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr (card_edgePair_pos hm))
  exact Matrix.PosDef.one.smul hpos

/-- `(k + 1)`-fold replication of `singleEdgeDesign m`, indexed by
`Fin ((k + 1) * Fintype.card (EdgePair m))`. -/
noncomputable def repeatedSingleEdgeDesign (m k : ℕ) :
    Fin ((k + 1) * Fintype.card (EdgePair m)) → (Fin m → Fin m) :=
  fun idx ↦ singleEdgeDesign m (finProdFinEquiv.symm idx).2

theorem repeatedSingleEdgeDesign_def (m k : ℕ) :
    repeatedSingleEdgeDesign m k =
      fun idx ↦ singleEdgeDesign m (finProdFinEquiv.symm idx).2 := by
  rfl

@[simp]
theorem repeatedSingleEdgeDesign_apply (m k : ℕ)
    (idx : Fin ((k + 1) * Fintype.card (EdgePair m))) :
    repeatedSingleEdgeDesign m k idx = singleEdgeDesign m (finProdFinEquiv.symm idx).2 := by
  rfl

/-- For `m ≥ 2` and every `k : ℕ`, the Gram matrix of `repeatedSingleEdgeDesign m k` is
`(k + 1 : ℝ) • 1`. -/
theorem designGramMatrix_repeatedSingleEdgeDesign {m : ℕ} (hm : 2 ≤ m) (k : ℕ) :
    designGramMatrix (repeatedSingleEdgeDesign m k) =
      (k + 1 : ℝ) • (1 : Matrix (EdgePair m) (EdgePair m) ℝ) := by
  ext e₁ e₂
  rw [designGramMatrix_apply, Matrix.smul_apply, smul_eq_mul]
  have hcomp := Equiv.sum_comp finProdFinEquiv
    (fun idx : Fin ((k + 1) * Fintype.card (EdgePair m)) ↦
      edgeIndicator (repeatedSingleEdgeDesign m k idx) e₁ *
        edgeIndicator (repeatedSingleEdgeDesign m k idx) e₂)
  rw [← hcomp]
  simp only [repeatedSingleEdgeDesign_apply, Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type]
  have hinner : ∀ _r : Fin (k + 1),
      (∑ j : Fin (Fintype.card (EdgePair m)),
        edgeIndicator (singleEdgeDesign m j) e₁ * edgeIndicator (singleEdgeDesign m j) e₂) =
        (1 : Matrix (EdgePair m) (EdgePair m) ℝ) e₁ e₂ := by
    intro _r
    rw [← designGramMatrix_apply, designGramMatrix_singleEdgeDesign hm]
  rw [Finset.sum_congr rfl fun r _ ↦ hinner r, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

/-- For `m ≥ 2` and every `k : ℕ`, the moment matrix of `repeatedSingleEdgeDesign m k` is
constant and equal to `(Fintype.card (EdgePair m) : ℝ)⁻¹ • 1`. -/
theorem designMomentMatrix_repeatedSingleEdgeDesign {m : ℕ} (hm : 2 ≤ m) (k : ℕ) :
    designMomentMatrix (repeatedSingleEdgeDesign m k) =
      (Fintype.card (EdgePair m) : ℝ)⁻¹ • (1 : Matrix (EdgePair m) (EdgePair m) ℝ) := by
  rw [designMomentMatrix_def, designGramMatrix_repeatedSingleEdgeDesign hm k, smul_smul]
  congr 1
  have hk_ne : (k + 1 : ℝ) ≠ 0 := by positivity
  push_cast
  rw [mul_inv, mul_comm, mul_inv_cancel_left₀ hk_ne]

private lemma inv_smul_one_audit {κ : Type*} [Fintype κ] [DecidableEq κ] {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix κ κ ℝ))⁻¹ = c⁻¹ • (1 : Matrix κ κ ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul, Matrix.one_mul]

/-- Exact closed form of `bayesEstimator` under `repeatedSingleEdgeDesign m k` with unit prior
precision `R = 1` and zero noise `ε = 0`. -/
theorem bayesEstimator_repeatedSingleEdgeDesign_zero {m : ℕ} (hm : 2 ≤ m) (k : ℕ)
    (μ β_star : EdgePair m → ℝ) :
    bayesEstimator (designMatrix (repeatedSingleEdgeDesign m k)) 1 μ
        (observedCostVec (repeatedSingleEdgeDesign m k) β_star 0) =
      ((k + 1 : ℝ) + 1)⁻¹ • ((k + 1 : ℝ) • β_star + μ) := by
  have hgram :
      (designMatrix (repeatedSingleEdgeDesign m k))ᵀ *
          designMatrix (repeatedSingleEdgeDesign m k) =
        (k + 1 : ℝ) • (1 : Matrix (EdgePair m) (EdgePair m) ℝ) := by
    rw [← designGramMatrix_eq_transpose_mul, designGramMatrix_repeatedSingleEdgeDesign hm k]
  have hmat :
      (designMatrix (repeatedSingleEdgeDesign m k))ᵀ *
          designMatrix (repeatedSingleEdgeDesign m k) + 1 =
        ((k + 1 : ℝ) + 1) • (1 : Matrix (EdgePair m) (EdgePair m) ℝ) := by
    rw [hgram]
    conv_rhs => rw [add_smul, one_smul]
  have hc_ne : (k + 1 : ℝ) + 1 ≠ 0 := by positivity
  rw [bayesEstimator_def, hmat, inv_smul_one_audit hc_ne, observedCostVec_def, add_zero,
    Matrix.mulVec_mulVec, hgram, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec]

private lemma tendsto_repeatedSingleEdgeDesign_card {m : ℕ} (hm : 2 ≤ m) :
    Tendsto (fun k : ℕ ↦ (((k + 1) * Fintype.card (EdgePair m) : ℕ) : ℝ)) atTop atTop := by
  have hcard : (1 : ℝ) ≤ (Fintype.card (EdgePair m) : ℝ) := by
    exact_mod_cast card_edgePair_pos hm
  refine tendsto_atTop_mono (fun k : ℕ ↦ ?_) tendsto_natCast_atTop_atTop
  push_cast
  nlinarith

private lemma isAlg4Output_const_cost {m : ℕ} (hm : 2 ≤ m) (c : ℝ)
    {a : Fin m → Fin m} (ha : IsHamiltonianTour a) :
    IsAlg4Output (fun _ : EdgePair m ↦ c) a := by
  rw [isAlg4Output_iff]
  have hbij : Function.Bijective a := (isHamiltonianTour_iff a).mp ha
  refine ⟨hbij, fun i j _ hij ↦ ?_⟩
  rw [Optimization.tourStepCost_def, optimization_cyclicNext_eq]
  have hne1 : a i ≠ a (cyclicNext i) := hbij.1.ne (cyclicNext_ne_self hm i).symm
  have hne2 : a i ≠ a j := hbij.1.ne (ne_of_lt hij)
  rw [edgeCostFn_of_ne _ hne1, edgeCostFn_of_ne _ hne2]

/-- **Concrete `bayesEstimator` Boundary Counterexample (`main.tex:535`)**:
for every `m ≥ 3` and every probability space `(Ω, P)`, taking
`D k = repeatedSingleEdgeDesign m k`, `Q = (Fintype.card (EdgePair m))⁻¹ • 1`, `R = 1`,
`μ = fun _ ↦ 1`, `β_star = 0`, and `ε = 0` satisfies ALL hypotheses of Theorem 4(a)–(b) (and makes
every Hamiltonian tour an Algorithm 4 output under the posterior estimate `β_hat k`), yet for EVERY
`k : ℕ` and EVERY Hamiltonian tour `a_hat k ω`,
`rslApproxFactor m * trueRouteCost 0 a_star < predictedRouteCost (β_hat k) (a_hat k ω)`.
Consequently, the event `{ω | predictedRouteCost (β_hat k) (a_hat k ω) ≤ C * τ(a_star)}` has
probability `0` for every `k` and does not converge to `1`. -/
theorem exists_boundary_shrinkage_bayesEstimator_prob_zero
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {m : ℕ} (hm : 3 ≤ m)
    {a_star : Fin m → Fin m} (hstar : IsHamiltonianTour a_star)
    {a_hat : ℕ → Ω → (Fin m → Fin m)}
    (ha_hat : ∀ k ω, IsHamiltonianTour (a_hat k ω)) :
    let n : ℕ → ℕ := fun k ↦ (k + 1) * Fintype.card (EdgePair m)
    let D : ∀ k, Fin (n k) → (Fin m → Fin m) := repeatedSingleEdgeDesign m
    let Q : Matrix (EdgePair m) (EdgePair m) ℝ :=
      (Fintype.card (EdgePair m) : ℝ)⁻¹ • (1 : Matrix (EdgePair m) (EdgePair m) ℝ)
    let R : Matrix (EdgePair m) (EdgePair m) ℝ := 1
    let μ : EdgePair m → ℝ := fun _ ↦ 1
    let β_star : EdgePair m → ℝ := 0
    let ε : ∀ k, Ω → Fin (n k) → ℝ := fun _ _ ↦ 0
    Tendsto (fun k ↦ (n k : ℝ)) atTop atTop ∧
    Q.PosDef ∧
    Tendsto (fun k ↦ designMomentMatrix (D k)) atTop (𝓝 Q) ∧
    (∀ η > 0, Tendsto
      (fun k ↦ P {ω | ∃ e : EdgePair m,
        η ≤ |((n k : ℝ)⁻¹ • ((designMatrix (D k))ᵀ *ᵥ ε k ω)) e|})
      atTop (𝓝 0)) ∧
    SatisfiesEdgeTriangleInequality β_star ∧
    IsOptimalCircuit β_star (hamiltonianTours m) a_star ∧
    (∀ k ω, IsAlg4Output
      (bayesEstimator (designMatrix (D k)) R μ (observedCostVec (D k) β_star (ε k ω)))
      (a_hat k ω)) ∧
    (∀ k ω,
      rslApproxFactor m * trueRouteCost β_star a_star <
        predictedRouteCost
          (bayesEstimator (designMatrix (D k)) R μ (observedCostVec (D k) β_star (ε k ω)))
          (a_hat k ω)) ∧
    (∀ k,
      P {ω |
        rslApproxFactor m * trueRouteCost β_star a_star <
          predictedRouteCost
            (bayesEstimator (designMatrix (D k)) R μ (observedCostVec (D k) β_star (ε k ω)))
            (a_hat k ω)} = 1) ∧
    (∀ k,
      P {ω |
        predictedRouteCost
          (bayesEstimator (designMatrix (D k)) R μ (observedCostVec (D k) β_star (ε k ω)))
          (a_hat k ω) ≤
          rslApproxFactor m * trueRouteCost β_star a_star} = 0) ∧
    ¬ Tendsto
      (fun k ↦ P {ω |
        predictedRouteCost
          (bayesEstimator (designMatrix (D k)) R μ (observedCostVec (D k) β_star (ε k ω)))
          (a_hat k ω) ≤
          rslApproxFactor m * trueRouteCost β_star a_star})
      atTop (𝓝 1) := by
  have hm2 : 2 ≤ m := by omega
  dsimp only
  have hQ : ((Fintype.card (EdgePair m) : ℝ)⁻¹ •
      (1 : Matrix (EdgePair m) (EdgePair m) ℝ)).PosDef := by
    rw [← designMomentMatrix_singleEdgeDesign hm2]
    exact designMomentMatrix_singleEdgeDesign_posDef hm2
  have hM : Tendsto (fun k ↦ designMomentMatrix (repeatedSingleEdgeDesign m k)) atTop
      (𝓝 ((Fintype.card (EdgePair m) : ℝ)⁻¹ •
        (1 : Matrix (EdgePair m) (EdgePair m) ℝ))) := by
    simp_rw [designMomentMatrix_repeatedSingleEdgeDesign hm2]
    exact tendsto_const_nhds
  have hε : ∀ η > 0, Tendsto
      (fun k ↦ P {ω | ∃ e : EdgePair m,
        η ≤ |((((k + 1) * Fintype.card (EdgePair m) : ℕ) : ℝ)⁻¹ •
          ((designMatrix (repeatedSingleEdgeDesign m k))ᵀ *ᵥ (0 : Fin _ → ℝ))) e|})
      atTop (𝓝 0) := by
    intro η hη
    have hempty : ∀ k : ℕ,
        {ω : Ω | ∃ e : EdgePair m,
          η ≤ |((((k + 1) * Fintype.card (EdgePair m) : ℕ) : ℝ)⁻¹ •
            ((designMatrix (repeatedSingleEdgeDesign m k))ᵀ *ᵥ (0 : Fin _ → ℝ))) e|} = ∅ := by
      intro k
      ext ω
      simp only [Matrix.mulVec_zero, smul_zero, Pi.zero_apply, abs_zero, Set.mem_ofPred_eq,
        Set.mem_empty_iff_false, iff_false, not_exists, not_le]
      exact fun _ ↦ hη
    simp_rw [hempty, measure_empty]
    exact tendsto_const_nhds
  have hβ_eq : ∀ k : ℕ,
      bayesEstimator (designMatrix (repeatedSingleEdgeDesign m k)) 1 (fun _ ↦ 1)
          (observedCostVec (repeatedSingleEdgeDesign m k) 0 0) =
        fun _ : EdgePair m ↦ ((k + 1 : ℝ) + 1)⁻¹ := by
    intro k
    rw [bayesEstimator_repeatedSingleEdgeDesign_zero hm2 k (fun _ ↦ 1) 0]
    ext e
    simp
  have htri : SatisfiesEdgeTriangleInequality (0 : EdgePair m → ℝ) :=
    (boundary_shrinkage_predictedRouteCost_gt hm (by norm_num : (0 : ℝ) < 1)
      a_star (1 : Equiv.Perm (Fin m))).1
  have hopt : IsOptimalCircuit (0 : EdgePair m → ℝ) (hamiltonianTours m) a_star := by
    rw [isOptimalCircuit_iff]
    refine ⟨(mem_hamiltonianTours_iff a_star).mpr hstar, fun a _ ↦ ?_⟩
    simp [trueRouteCost_apply]
  have halg4 : ∀ k ω,
      IsAlg4Output
        (bayesEstimator (designMatrix (repeatedSingleEdgeDesign m k)) 1 (fun _ ↦ 1)
          (observedCostVec (repeatedSingleEdgeDesign m k) 0 0))
        (a_hat k ω) := by
    intro k ω
    rw [hβ_eq k]
    exact isAlg4Output_const_cost hm2 (((k + 1 : ℝ) + 1)⁻¹) (ha_hat k ω)
  have hgt : ∀ k ω,
      rslApproxFactor m * trueRouteCost (0 : EdgePair m → ℝ) a_star <
        predictedRouteCost
          (bayesEstimator (designMatrix (repeatedSingleEdgeDesign m k)) 1 (fun _ ↦ 1)
            (observedCostVec (repeatedSingleEdgeDesign m k) 0 0))
          (a_hat k ω) := by
    intro k ω
    rw [hβ_eq k]
    let σ : Equiv.Perm (Fin m) :=
      Equiv.ofBijective (a_hat k ω) ((isHamiltonianTour_iff _).mp (ha_hat k ω))
    have hσ : (σ : Fin m → Fin m) = a_hat k ω := rfl
    rw [← hσ]
    exact (boundary_shrinkage_predictedRouteCost_gt hm (by positivity : (0 : ℝ) < (k + 1 : ℝ))
      a_star σ).2.2.2
  have hprob1 : ∀ k : ℕ,
      P {ω |
        rslApproxFactor m * trueRouteCost (0 : EdgePair m → ℝ) a_star <
          predictedRouteCost
            (bayesEstimator (designMatrix (repeatedSingleEdgeDesign m k)) 1 (fun _ ↦ 1)
              (observedCostVec (repeatedSingleEdgeDesign m k) 0 0))
            (a_hat k ω)} = 1 := by
    intro k
    have huniv :
        {ω : Ω |
          rslApproxFactor m * trueRouteCost (0 : EdgePair m → ℝ) a_star <
            predictedRouteCost
              (bayesEstimator (designMatrix (repeatedSingleEdgeDesign m k)) 1 (fun _ ↦ 1)
                (observedCostVec (repeatedSingleEdgeDesign m k) 0 0))
              (a_hat k ω)} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact hgt k ω
    rw [huniv, measure_univ]
  have hprob0 : ∀ k : ℕ,
      P {ω |
        predictedRouteCost
          (bayesEstimator (designMatrix (repeatedSingleEdgeDesign m k)) 1 (fun _ ↦ 1)
            (observedCostVec (repeatedSingleEdgeDesign m k) 0 0))
          (a_hat k ω) ≤
          rslApproxFactor m * trueRouteCost (0 : EdgePair m → ℝ) a_star} = 0 := by
    intro k
    have hempty :
        {ω : Ω |
          predictedRouteCost
            (bayesEstimator (designMatrix (repeatedSingleEdgeDesign m k)) 1 (fun _ ↦ 1)
              (observedCostVec (repeatedSingleEdgeDesign m k) 0 0))
            (a_hat k ω) ≤
            rslApproxFactor m * trueRouteCost (0 : EdgePair m → ℝ) a_star} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact hgt k ω
    rw [hempty, measure_empty]
  have hnot_tendsto :
      ¬ Tendsto
        (fun k ↦ P {ω |
          predictedRouteCost
            (bayesEstimator (designMatrix (repeatedSingleEdgeDesign m k)) 1 (fun _ ↦ 1)
              (observedCostVec (repeatedSingleEdgeDesign m k) 0 0))
            (a_hat k ω) ≤
            rslApproxFactor m * trueRouteCost (0 : EdgePair m → ℝ) a_star})
        atTop (𝓝 1) := by
    intro ht
    simp_rw [hprob0] at ht
    have h01 : (0 : ℝ≥0∞) = 1 := tendsto_nhds_unique tendsto_const_nhds ht
    exact zero_ne_one h01
  exact ⟨tendsto_repeatedSingleEdgeDesign_card hm2, hQ, hM, hε, htri, hopt, halg4, hgt, hprob1,
    hprob0, hnot_tendsto⟩

private lemma isAlg4Output_smul {m : ℕ} {c : ℝ} (hc : 0 ≤ c)
    {β : EdgePair m → ℝ} {a : Fin m → Fin m} (h : IsAlg4Output β a) :
    IsAlg4Output (c • β) a := by
  have hedge : ∀ u v : Fin m, edgeCostFn (c • β) u v = c * edgeCostFn β u v := by
    intro u v
    by_cases huv : u = v
    · subst huv; simp [edgeCostFn_self]
    · rw [edgeCostFn_of_ne (c • β) huv, edgeCostFn_of_ne β huv, Pi.smul_apply, smul_eq_mul]
  rw [isAlg4Output_iff] at h ⊢
  refine ⟨h.1, fun i j hi hij ↦ ?_⟩
  rw [Optimization.tourStepCost_def, hedge, hedge]
  exact mul_le_mul_of_nonneg_left (h.2 i j hi hij) hc

/-- **Full Joint Non-Vacuity Witness for `thm_minproblimit_prob` and `thm_minproblimit_eps_prob`
on `Fin 4`**: instantiating `(Ω, P) = (Unit, Measure.dirac ())`,
`D k = repeatedSingleEdgeDesign 4 k`, `Q = (Fintype.card (EdgePair 4))⁻¹ • 1`, `R = 1`, `μ = 0`,
`β_star = fin4WitnessBeta`, `ε = 0`, `a_star = Optimization.nnWitnessOptTour`, and `a_hat k _ = id`
inhabits ALL hypotheses of `thm_minproblimit_prob` and `thm_minproblimit_eps_prob` jointly and
yields their convergence-in-probability conclusions directly. -/
theorem exists_thm_minproblimit_prob_full_witness_fin4 :
    let P : Measure Unit := Measure.dirac ()
    let n : ℕ → ℕ := fun k ↦ (k + 1) * Fintype.card (EdgePair 4)
    let D : ∀ k, Fin (n k) → (Fin 4 → Fin 4) := repeatedSingleEdgeDesign 4
    let Q : Matrix (EdgePair 4) (EdgePair 4) ℝ :=
      (Fintype.card (EdgePair 4) : ℝ)⁻¹ • (1 : Matrix (EdgePair 4) (EdgePair 4) ℝ)
    let R : Matrix (EdgePair 4) (EdgePair 4) ℝ := 1
    let μ : EdgePair 4 → ℝ := 0
    let β_star : EdgePair 4 → ℝ := fin4WitnessBeta
    let ε : ∀ k, Unit → Fin (n k) → ℝ := fun _ _ ↦ 0
    let a_star : Fin 4 → Fin 4 := Optimization.nnWitnessOptTour
    let a_hat : ℕ → Unit → (Fin 4 → Fin 4) := fun _ _ ↦ (id : Fin 4 → Fin 4)
    Tendsto (fun k ↦ (n k : ℝ)) atTop atTop ∧
    Q.PosDef ∧
    Tendsto (fun k ↦ designMomentMatrix (D k)) atTop (𝓝 Q) ∧
    (∀ η > 0, Tendsto
      (fun k ↦ P {ω | ∃ e : EdgePair 4,
        η ≤ |((n k : ℝ)⁻¹ • ((designMatrix (D k))ᵀ *ᵥ ε k ω)) e|})
      atTop (𝓝 0)) ∧
    SatisfiesEdgeTriangleInequality β_star ∧
    IsOptimalCircuit β_star (hamiltonianTours 4) a_star ∧
    (∀ a_nn : Fin 4 → Fin 4, IsAlg4Output β_star a_nn →
      trueRouteCost β_star a_nn < rslApproxFactor 4 * trueRouteCost β_star a_star) ∧
    (∀ k ω, IsAlg4Output
      (bayesEstimator (designMatrix (D k)) R μ (observedCostVec (D k) β_star (ε k ω)))
      (a_hat k ω)) ∧
    Tendsto
      (fun k ↦ P {ω |
        rslApproxFactor 4 * trueRouteCost β_star a_star <
          predictedRouteCost
            (bayesEstimator (designMatrix (D k)) R μ (observedCostVec (D k) β_star (ε k ω)))
            (a_hat k ω)})
      atTop (𝓝 0) ∧
    Tendsto
      (fun k ↦ P {ω |
        predictedRouteCost
          (bayesEstimator (designMatrix (D k)) R μ (observedCostVec (D k) β_star (ε k ω)))
          (a_hat k ω) ≤
          rslApproxFactor 4 * trueRouteCost β_star a_star})
      atTop (𝓝 1) ∧
    Tendsto
      (fun k ↦ P {ω |
        rslApproxFactor 4 * trueRouteCost β_star a_star <
          trueRouteCost β_star (a_hat k ω)})
      atTop (𝓝 0) ∧
    (∀ ε_tol > 0, Tendsto
      (fun k ↦ P {ω |
        rslApproxFactor 4 * trueRouteCost β_star a_star + ε_tol <
          predictedRouteCost
            (bayesEstimator (designMatrix (D k)) R μ (observedCostVec (D k) β_star (ε k ω)))
            (a_hat k ω)})
      atTop (𝓝 0)) := by
  dsimp only
  have hm2 : 2 ≤ 4 := by decide
  have hm3 : 3 ≤ 4 := by decide
  have hn : Tendsto (fun k : ℕ ↦ (((k + 1) * Fintype.card (EdgePair 4) : ℕ) : ℝ)) atTop atTop :=
    tendsto_repeatedSingleEdgeDesign_card hm2
  have hQ : ((Fintype.card (EdgePair 4) : ℝ)⁻¹ •
      (1 : Matrix (EdgePair 4) (EdgePair 4) ℝ)).PosDef := by
    rw [← designMomentMatrix_singleEdgeDesign hm2]
    exact designMomentMatrix_singleEdgeDesign_posDef hm2
  have hM : Tendsto (fun k ↦ designMomentMatrix (repeatedSingleEdgeDesign 4 k)) atTop
      (𝓝 ((Fintype.card (EdgePair 4) : ℝ)⁻¹ •
        (1 : Matrix (EdgePair 4) (EdgePair 4) ℝ))) := by
    simp_rw [designMomentMatrix_repeatedSingleEdgeDesign hm2]
    exact tendsto_const_nhds
  have hε : ∀ η > 0, Tendsto
      (fun k ↦ (Measure.dirac ()) {ω | ∃ e : EdgePair 4,
        η ≤ |((((k + 1) * Fintype.card (EdgePair 4) : ℕ) : ℝ)⁻¹ •
          ((designMatrix (repeatedSingleEdgeDesign 4 k))ᵀ *ᵥ (0 : Fin _ → ℝ))) e|})
      atTop (𝓝 0) := by
    intro η hη
    have hempty : ∀ k : ℕ,
        {ω : Unit | ∃ e : EdgePair 4,
          η ≤ |((((k + 1) * Fintype.card (EdgePair 4) : ℕ) : ℝ)⁻¹ •
            ((designMatrix (repeatedSingleEdgeDesign 4 k))ᵀ *ᵥ (0 : Fin _ → ℝ))) e|} = ∅ := by
      intro k
      ext ω
      simp only [Matrix.mulVec_zero, smul_zero, Pi.zero_apply, abs_zero, Set.mem_ofPred_eq,
        Set.mem_empty_iff_false, iff_false, not_exists, not_le]
      exact fun _ ↦ hη
    simp_rw [hempty, measure_empty]
    exact tendsto_const_nhds
  rcases exists_thm_minproblimit_joint_witness_fin4 with
    ⟨htri, hopt, _, halg4_id, _, hslack⟩
  have ha_hat : ∀ (k : ℕ) (ω : Unit),
      IsAlg4Output
        (bayesEstimator (designMatrix (repeatedSingleEdgeDesign 4 k)) 1 0
          (observedCostVec (repeatedSingleEdgeDesign 4 k) fin4WitnessBeta 0))
        (id : Fin 4 → Fin 4) := by
    intro k _
    rw [bayesEstimator_repeatedSingleEdgeDesign_zero hm2 k 0 fin4WitnessBeta, add_zero, smul_smul]
    exact isAlg4Output_smul (by positivity) halg4_id
  have hprob := thm_minproblimit_prob (Measure.dirac ()) hn (repeatedSingleEdgeDesign 4) 1 0
    fin4WitnessBeta (fun _ _ ↦ 0) hQ hM hε hslack ha_hat
  have heps := thm_minproblimit_eps_prob (Measure.dirac ()) hm3 hn (repeatedSingleEdgeDesign 4) 1 0
    fin4WitnessBeta (fun _ _ ↦ 0) hQ hM hε htri hopt ha_hat
  exact ⟨hn, hQ, hM, hε, htri, hopt, hslack, ha_hat, hprob.1, hprob.2, heps.1, heps.2⟩

end Papers.arxiv_2410_17392
