module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Benvenuti, Brendan Bialy, Miriam
   Dennis, Matthew Hale, "Guaranteed Feasibility in Differentially Private Linearly Constrained
   Convex Optimization", arXiv:2409.08364 (v1), https://arxiv.org/abs/2409.08364. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.MarkovDecisionProcess.LinearProgramming
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2409_08364.AccuracyBounds

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Application to Policy Synthesis in Constrained Markov Decision Processes

Formalization of Section 5 (`\label{sec:cmdp}`) and Figure 1 (`Figures/safety_MDP_grid.tex`) of
Benvenuti, Bialy, Dennis, and Hale, *Guaranteed Feasibility in Differentially Private Linearly
Constrained Convex Optimization* (`arXiv:2409.08364v1`).

## Main declarations

- `Papers.«arxiv-2409.08364».ConstrainedMDP`, `cmdpOccupancySet`, `cmdpPrivateOccupancySet`,
  `cmdpConstraintMatrix`, `cmdpConstraintMatrixFin`, `cmdpOccupancySetFin`,
  `cmdpPrivateOccupancySetFin`, `cmdpObjective`, `cmdpObjectiveFin`, `cmdpRewardNorm`,
  `isLipschitzConcaveOn_cmdpObjectiveFin`: CMDPs (`\label{def:cmdp}`) and occupancy LP
  `\eqref{opt:MDP-D}`.
- `Papers.«arxiv-2409.08364».policyFromOccupancy`, `sum_cmdpOccupancyFlow_mul_eq_randPolicyValue`,
  `cmdpObjective_eq_randPolicyValue`, `cmdpCost_le_of_mem_cmdpOccupancySet`: policy extraction and
  value/cost equivalence via `ProbabilityTheory.randPolicyValue`.
- `Papers.«arxiv-2409.08364».hazardCostMatrix`, `costOfPrivacyPercent`, `cmdpPrivatize_dp`,
  `cmdpPrivatize_solution_dp`, `cmdpPrivatize_policy_dp`, `cmdpPrivatized_feasible_and_attained`:
  hazard costs, cost of privacy, and privacy/feasibility/attainment of privatized CMDP synthesis.
- `Papers.«arxiv-2409.08364».GridAction`, `gridActionEquiv`, `gridworldCMDP`, `gridworldCMDPFin`,
  `gridworldCMDPFin'`, `gridworldHazardFamily`, `gridworldCMDPFin_privatize_dp`,
  `gridworldCMDPFin_privatized_feasible_and_attained`, `gridworldStayFlow_mem_cmdpOccupancySet`,
  `witnessSolve`, `witness_algorithm1_privacy`, `witness_privatizedProblem_feasible_and_attained`,
  `witness_expected_objective_gap_le_of_slaterMargin`: `6 × 6` gridworld CMDP
  (`Figures/safety_MDP_grid.tex`) and `2 × 2` witness for Assumptions 1–4 and Theorems 1–3.

## Source correspondence

- `main.tex` (`\label{sec:cmdp}`): `\label{def:cmdp}` (`ConstrainedMDP`), `\eqref{opt:MDP-D}`
  (`cmdpOccupancySet`, `cmdpPrivateOccupancySet`, `cmdpConstraintMatrix`, `cmdpConstraintMatrixFin`,
  `cmdpOccupancySetFin`, `cmdpPrivateOccupancySetFin`, `cmdpObjective`, `cmdpObjectiveFin`,
  `isLipschitzConcaveOn_cmdpObjectiveFin`), policy extraction (`policyFromOccupancy`,
  `sum_cmdpOccupancyFlow_mul_eq_randPolicyValue`, `cmdpCost_le_of_mem_cmdpOccupancySet`), hazard
  costs & privacy (`hazardCostMatrix`, `costOfPrivacyPercent`, `cmdpPrivatize_dp`,
  `cmdpPrivatize_policy_dp`, `cmdpPrivatized_feasible_and_attained`), and `6 × 6` gridworld
  instantiation (`gridworldCMDPFin`, `gridworldHazardFamily`, `gridworldCMDPFin_privatize_dp`,
  `gridworldCMDPFin_privatized_feasible_and_attained`).
- `Figures/safety_MDP_grid.tex` (`\label{fig:safety_grid}`): `GridAction`, `gridworldHazardous`,
  `gridworldCMDP`, `gridworldCMDPFin`, `gridworldStayFlow_mem_cmdpOccupancySet`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory LinearProgramming Set
open scoped BigOperators Matrix NNReal ENNReal

namespace Papers.arxiv_2409_08364

/-! ### Constrained Markov Decision Processes and Occupancy Linear Program `(MDP-D)` -/

section CmdpDefs

/-- A finite-state, finite-action discounted Constrained Markov Decision Process
(`\label{def:cmdp}`) with kernel `transition`, reward `reward`, discount `discount ∈ [0, 1)`,
initial distribution `initDist`, and `N` immediate costs `cost` with thresholds `costBound`. -/
@[ext]
structure ConstrainedMDP (S A : Type*) [Fintype S] [Fintype A] (N : ℕ) where
  /-- Transition probability kernel `T(s, a) ∈ Δ(S)`. -/
  transition : S → A → PMF S
  /-- Immediate reward function `r : S × A → ℝ`. -/
  reward : S → A → ℝ
  /-- Discount factor `γ`. -/
  discount : ℝ
  /-- Nonnegativity `0 ≤ γ`. -/
  discount_nonneg : 0 ≤ discount
  /-- Strict contractivity `γ < 1`. -/
  discount_lt_one : discount < 1
  /-- Initial state distribution `μ ∈ Δ(S)`. -/
  initDist : PMF S
  /-- Immediate constraint cost functions `f_i : S × A → ℝ` for `i : Fin N`. -/
  cost : Fin N → S → A → ℝ
  /-- Expected discounted cost thresholds `f_{0,i} ∈ ℝ` for `i : Fin N`. -/
  costBound : Fin N → ℝ

section GenericCmdp

variable {S A : Type*} [Fintype S] [Fintype A] {N : ℕ}

lemma ConstrainedMDP.one_sub_discount_pos (M : ConstrainedMDP S A N) : 0 < 1 - M.discount :=
  sub_pos.mpr M.discount_lt_one

lemma ConstrainedMDP.sum_initDist_toReal (M : ConstrainedMDP S A N) :
    ∑ s : S, (M.initDist s).toReal = 1 :=
  PMF.sum_toReal_eq_one M.initDist

/-- Dual LP objective `∑ s, ∑ a, M.reward s a * x (s, a)` in `\eqref{opt:MDP-D}`. -/
def cmdpObjective (M : ConstrainedMDP S A N) (x : S × A → ℝ) : ℝ :=
  ∑ s : S, ∑ a : A, M.reward s a * x (s, a)

lemma cmdpObjective_eq_sum_mul (M : ConstrainedMDP S A N) (x : S × A → ℝ) :
    cmdpObjective M x = ∑ s : S, ∑ a : A, x (s, a) * M.reward s a :=
  Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Constraint coefficient matrix `A ∈ ℝ^{N × (S × A)}` with `A i (s, a) = M.cost i s a`. -/
def cmdpConstraintMatrix (M : ConstrainedMDP S A N) : Matrix (Fin N) (S × A) ℝ :=
  Matrix.of fun i sa ↦ M.cost i sa.1 sa.2

@[simp, grind =]
lemma cmdpConstraintMatrix_apply (M : ConstrainedMDP S A N) (i : Fin N) (sa : S × A) :
    cmdpConstraintMatrix M i sa = M.cost i sa.1 sa.2 := rfl

/-- Feasible occupancy measure set of `(MDP-D)` (`\eqref{opt:MDP-D}`). -/
def cmdpOccupancySet (M : ConstrainedMDP S A N) : Set (S × A → ℝ) :=
  {x | IsBellmanOccupancyFlow M.transition M.discount (fun s ↦ (M.initDist s).toReal) x ∧
    ∀ i : Fin N, ∑ s : S, ∑ a : A, M.cost i s a * x (s, a) ≤ M.costBound i}

@[simp, grind =]
lemma mem_cmdpOccupancySet_iff {M : ConstrainedMDP S A N} {x : S × A → ℝ} :
    x ∈ cmdpOccupancySet M ↔
      IsBellmanOccupancyFlow M.transition M.discount (fun s ↦ (M.initDist s).toReal) x ∧
        ∀ i : Fin N, ∑ s : S, ∑ a : A, M.cost i s a * x (s, a) ≤ M.costBound i := Iff.rfl

/-- Feasible occupancy measure set for a CMDP with matrix `Ahat` replacing `M.cost`. -/
def cmdpPrivateOccupancySet (M : ConstrainedMDP S A N) (Ahat : Matrix (Fin N) (S × A) ℝ) :
    Set (S × A → ℝ) :=
  {x | IsBellmanOccupancyFlow M.transition M.discount (fun s ↦ (M.initDist s).toReal) x ∧
    ∀ i : Fin N, ∑ s : S, ∑ a : A, Ahat i (s, a) * x (s, a) ≤ M.costBound i}

@[simp, grind =]
lemma mem_cmdpPrivateOccupancySet_iff {M : ConstrainedMDP S A N}
    {Ahat : Matrix (Fin N) (S × A) ℝ} {x : S × A → ℝ} :
    x ∈ cmdpPrivateOccupancySet M Ahat ↔
      IsBellmanOccupancyFlow M.transition M.discount (fun s ↦ (M.initDist s).toReal) x ∧
        ∀ i : Fin N, ∑ s : S, ∑ a : A, Ahat i (s, a) * x (s, a) ≤ M.costBound i := Iff.rfl

@[simp]
lemma cmdpPrivateOccupancySet_cmdpConstraintMatrix (M : ConstrainedMDP S A N) :
    cmdpPrivateOccupancySet M (cmdpConstraintMatrix M) = cmdpOccupancySet M := rfl

end GenericCmdp

section FinIndexedCmdp

variable {p q N : ℕ}

/-- Flattened constraint matrix `A ∈ ℝ^{N × (pq)}` for a `Fin`-indexed CMDP via
`finProdFinEquiv`. -/
def cmdpConstraintMatrixFin (M : ConstrainedMDP (Fin p) (Fin q) N) :
    Matrix (Fin N) (Fin (p * q)) ℝ :=
  Matrix.of fun i k ↦ M.cost i (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

@[simp, grind =]
lemma cmdpConstraintMatrixFin_apply (M : ConstrainedMDP (Fin p) (Fin q) N) (i : Fin N)
    (k : Fin (p * q)) :
    cmdpConstraintMatrixFin M i k =
      M.cost i (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := rfl

lemma cmdpConstraintMatrixFin_apply_pair (M : ConstrainedMDP (Fin p) (Fin q) N) (i : Fin N)
    (s : Fin p) (a : Fin q) :
    cmdpConstraintMatrixFin M i (finProdFinEquiv (s, a)) = M.cost i s a := by
  simp [cmdpConstraintMatrixFin_apply]

/-- Flattened CMDP objective on `Fin (p * q) → ℝ`. -/
def cmdpObjectiveFin (M : ConstrainedMDP (Fin p) (Fin q) N) (x : Fin (p * q) → ℝ) : ℝ :=
  cmdpObjective M (x ∘ finProdFinEquiv)

lemma continuous_cmdpObjectiveFin (M : ConstrainedMDP (Fin p) (Fin q) N) :
    Continuous (cmdpObjectiveFin M) := by
  have heq : cmdpObjectiveFin M = fun x : Fin (p * q) → ℝ ↦
      ∑ s : Fin p, ∑ a : Fin q, M.reward s a * x (finProdFinEquiv (s, a)) := rfl
  rw [heq]; fun_prop

/-- Euclidean norm `‖M.reward‖₂` serving as the Assumption 4 Lipschitz constant of
`cmdpObjectiveFin M`. -/
def cmdpRewardNorm (M : ConstrainedMDP (Fin p) (Fin q) N) : ℝ≥0 :=
  ⟨Real.sqrt (∑ s : Fin p, ∑ a : Fin q, (M.reward s a) ^ 2), Real.sqrt_nonneg _⟩

@[simp]
lemma coe_cmdpRewardNorm (M : ConstrainedMDP (Fin p) (Fin q) N) :
    (cmdpRewardNorm M : ℝ) = Real.sqrt (∑ s : Fin p, ∑ a : Fin q, (M.reward s a) ^ 2) :=
  rfl

/-- Flattened CMDP objective `cmdpObjectiveFin M` satisfies `IsLipschitzConcaveOn` with Lipschitz
constant `cmdpRewardNorm M` (`\label{ass:lips}`). -/
theorem isLipschitzConcaveOn_cmdpObjectiveFin (M : ConstrainedMDP (Fin p) (Fin q) N) :
    IsLipschitzConcaveOn (cmdpRewardNorm M) (cmdpObjectiveFin M) := by
  rw [isLipschitzConcaveOn_iff]
  refine ⟨lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_, convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩
  · rw [Real.dist_eq, dist_eq_norm, coe_cmdpRewardNorm]
    have hsub : cmdpObjectiveFin M x.ofLp - cmdpObjectiveFin M y.ofLp =
        ∑ k : Fin (p * q), M.reward (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 *
          (x.ofLp k - y.ofLp k) := by
      simp only [cmdpObjectiveFin, cmdpObjective, Function.comp_apply]
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ by simp; ring
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
      (fun k : Fin (p * q) ↦
        |M.reward (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2|)
      (fun k : Fin (p * q) ↦ |x.ofLp k - y.ofLp k|)
    have hr_sq :
        ∑ k : Fin (p * q), |M.reward (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2| ^ 2 =
          ∑ s : Fin p, ∑ a : Fin q, (M.reward s a) ^ 2 := by
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
      simp [sq_abs]
    have hx_norm :
        Real.sqrt (∑ k : Fin (p * q), |x.ofLp k - y.ofLp k| ^ 2) = ‖x - y‖ := by
      rw [EuclideanSpace.norm_eq]
      exact congrArg Real.sqrt (Finset.sum_congr rfl fun k _ ↦ by simp [Real.norm_eq_abs])
    rw [hsub]
    calc |∑ k : Fin (p * q), M.reward (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 *
            (x.ofLp k - y.ofLp k)|
        ≤ ∑ k : Fin (p * q), |M.reward (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 *
            (x.ofLp k - y.ofLp k)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : Fin (p * q), |M.reward (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2| *
            |x.ofLp k - y.ofLp k| := Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
      _ ≤ Real.sqrt (∑ k : Fin (p * q),
            |M.reward (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2| ^ 2) *
            Real.sqrt (∑ k : Fin (p * q), |x.ofLp k - y.ofLp k| ^ 2) := hcs
      _ = Real.sqrt (∑ s : Fin p, ∑ a : Fin q, (M.reward s a) ^ 2) * ‖x - y‖ := by
          rw [hr_sq, hx_norm]
  · simp only [cmdpObjectiveFin, cmdpObjective, Function.comp_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    refine le_of_eq ?_
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring)
      (Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring)

/-- Flattened feasible occupancy set in `Fin (p * q) → ℝ` with matrix
`Ahat : Matrix (Fin N) (Fin (p * q)) ℝ`. -/
def cmdpPrivateOccupancySetFin (M : ConstrainedMDP (Fin p) (Fin q) N)
    (Ahat : Matrix (Fin N) (Fin (p * q)) ℝ) : Set (Fin (p * q) → ℝ) :=
  {x | IsBellmanOccupancyFlow M.transition M.discount (fun s ↦ (M.initDist s).toReal)
      (x ∘ finProdFinEquiv) ∧ Ahat *ᵥ x ≤ M.costBound}

@[simp, grind =]
lemma mem_cmdpPrivateOccupancySetFin_iff {M : ConstrainedMDP (Fin p) (Fin q) N}
    {Ahat : Matrix (Fin N) (Fin (p * q)) ℝ} {x : Fin (p * q) → ℝ} :
    x ∈ cmdpPrivateOccupancySetFin M Ahat ↔
      IsBellmanOccupancyFlow M.transition M.discount (fun s ↦ (M.initDist s).toReal)
        (x ∘ finProdFinEquiv) ∧ Ahat *ᵥ x ≤ M.costBound := Iff.rfl

/-- Flattened nominal feasible occupancy set of `(MDP-D)` in `Fin (p * q) → ℝ`. -/
def cmdpOccupancySetFin (M : ConstrainedMDP (Fin p) (Fin q) N) : Set (Fin (p * q) → ℝ) :=
  cmdpPrivateOccupancySetFin M (cmdpConstraintMatrixFin M)

@[simp, grind =]
lemma mem_cmdpOccupancySetFin_iff {M : ConstrainedMDP (Fin p) (Fin q) N} {x : Fin (p * q) → ℝ} :
    x ∈ cmdpOccupancySetFin M ↔
      IsBellmanOccupancyFlow M.transition M.discount (fun s ↦ (M.initDist s).toReal)
        (x ∘ finProdFinEquiv) ∧ cmdpConstraintMatrixFin M *ᵥ x ≤ M.costBound := Iff.rfl

lemma mem_cmdpOccupancySetFin_iff_comp {M : ConstrainedMDP (Fin p) (Fin q) N}
    {x : Fin (p * q) → ℝ} :
    x ∈ cmdpOccupancySetFin M ↔ x ∘ finProdFinEquiv ∈ cmdpOccupancySet M := by
  rw [mem_cmdpOccupancySetFin_iff, mem_cmdpOccupancySet_iff]
  refine and_congr Iff.rfl (forall_congr' fun i ↦ ?_)
  have heq : (cmdpConstraintMatrixFin M *ᵥ x) i =
      ∑ s : Fin p, ∑ a : Fin q, M.cost i s a * x (finProdFinEquiv (s, a)) := by
    simp only [Matrix.mulVec, dotProduct]
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ by simp
  rw [heq]; rfl

lemma cmdpPrivateOccupancySetFin_subset_primalFeasibleSet
    (M : ConstrainedMDP (Fin p) (Fin q) N) (Ahat : Matrix (Fin N) (Fin (p * q)) ℝ) :
    cmdpPrivateOccupancySetFin M Ahat ⊆ primalFeasibleSet Ahat M.costBound := by
  intro x hx
  rw [mem_cmdpPrivateOccupancySetFin_iff] at hx
  rw [mem_primalFeasibleSet_iff]
  refine ⟨hx.2, fun k ↦ ?_⟩
  simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
    hx.1.nonneg (finProdFinEquiv.symm k)

end FinIndexedCmdp

end CmdpDefs

/-! ### Stochastic Policy Extraction and Value/Cost Equivalence -/

section PolicyExtraction

section PolicyDef

variable {S A : Type*} [Fintype A]

/-- Stochastic policy extracted from an occupancy flow `x : S × A → ℝ` (`main.tex:315-319`):
normalizes `x (s, a) / ∑ a', x (s, a')` via `PMF.ofFintype` whenever `0 < ∑ a', x (s, a')` and
`∀ a, 0 ≤ x (s, a)`, and falls back to `fallback s` otherwise. -/
def policyFromOccupancy (fallback : S → PMF A) (x : S × A → ℝ) : S → PMF A :=
  fun s ↦
    @dite (PMF A) (0 < ∑ a' : A, x (s, a') ∧ ∀ a : A, 0 ≤ x (s, a)) (Classical.propDecidable _)
      (fun h ↦
        PMF.ofFintype (fun a : A ↦ ENNReal.ofReal (x (s, a) / ∑ a' : A, x (s, a')))
          (by
            have hnn : ∀ a : A, 0 ≤ x (s, a) / ∑ a' : A, x (s, a') :=
              fun a ↦ div_nonneg (h.2 a) h.1.le
            rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ hnn a, ← Finset.sum_div,
              div_self h.1.ne', ENNReal.ofReal_one]))
      (fun _ ↦ fallback s)

/-- At a state `s` with positive total action occupancy and nonnegative flows,
`policyFromOccupancy` assigns probability `x (s, a) / ∑ a', x (s, a')`. -/
lemma policyFromOccupancy_apply_toReal_of_pos (fallback : S → PMF A)
    {x : S × A → ℝ} {s : S} (hpos : 0 < ∑ a' : A, x (s, a'))
    (hnn : ∀ a : A, 0 ≤ x (s, a)) (a : A) :
    (policyFromOccupancy fallback x s a).toReal = x (s, a) / ∑ a' : A, x (s, a') := by
  dsimp [policyFromOccupancy]
  split_ifs with h
  · simp [PMF.ofFintype_apply, ENNReal.toReal_ofReal (div_nonneg (hnn a) hpos.le)]
  · exact absurd ⟨hpos, hnn⟩ h

private lemma eq_stateMarginal_mul_policyFromOccupancy (fallback : S → PMF A)
    {x : S × A → ℝ} (hx_nonneg : ∀ sa, 0 ≤ x sa) (s : S) (a : A) :
    x (s, a) = (∑ a' : A, x (s, a')) * (policyFromOccupancy fallback x s a).toReal := by
  have hnn : ∀ a' : A, 0 ≤ x (s, a') := fun a' ↦ hx_nonneg (s, a')
  rcases lt_or_eq_of_le (Finset.sum_nonneg fun a' _ ↦ hnn a') with hpos | hzero
  · rw [policyFromOccupancy_apply_toReal_of_pos fallback hpos hnn a, mul_div_cancel₀ _ hpos.ne']
  · have hzero_a : x (s, a) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a' _ ↦ hnn a').mp hzero.symm a (Finset.mem_univ a)
    rw [← hzero, zero_mul, hzero_a]

end PolicyDef

variable {S A : Type*} [Fintype S] [Fintype A]

/-- Strictly positive initial state probability implies strictly positive state occupancy sum. -/
lemma sum_action_pos_of_initDist_pos {N : ℕ} (M : ConstrainedMDP S A N) {x : S × A → ℝ}
    (hx : IsBellmanOccupancyFlow M.transition M.discount (fun s ↦ (M.initDist s).toReal) x)
    {s : S} (hinit : 0 < (M.initDist s).toReal) : 0 < ∑ a : A, x (s, a) := by
  have hflow := hx.flow_eq s
  have hnonneg :
      0 ≤ M.discount * ∑ s₀ : S, ∑ a : A, x (s₀, a) * (M.transition s₀ a s).toReal :=
    mul_nonneg M.discount_nonneg
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (hx.nonneg _) ENNReal.toReal_nonneg)
  linarith

/-- For any Bellman occupancy flow `x` of `M`, extracting `policyFromOccupancy fallback x` yields
exact discounted return equivalence for any state-action function `r' : S → A → ℝ`. -/
theorem sum_cmdpOccupancyFlow_mul_eq_randPolicyValue {N : ℕ}
    (M : ConstrainedMDP S A N) (fallback : S → PMF A) {x : S × A → ℝ}
    (hx : IsBellmanOccupancyFlow M.transition M.discount (fun s ↦ (M.initDist s).toReal) x)
    (r' : S → A → ℝ) :
    ∑ s : S, ∑ a : A, x (s, a) * r' s a =
      ∑ s : S, (M.initDist s).toReal *
        randPolicyValue M.transition r' M.discount_nonneg M.discount_lt_one
          (policyFromOccupancy fallback x) s := by
  have hx_eq : ∀ s a,
      x (s, a) = (∑ a' : A, x (s, a')) * (policyFromOccupancy fallback x s a).toReal :=
    fun s a ↦ eq_stateMarginal_mul_policyFromOccupancy fallback hx.nonneg s a
  refine sum_policy_occupancy_mul_reward_eq M.transition r' M.discount_nonneg M.discount_lt_one
    (fun s ↦ (M.initDist s).toReal) (policyFromOccupancy fallback x) hx_eq fun s' ↦ ?_
  have hsum :
      ∑ s : S, ∑ a : A, (∑ a' : A, x (s, a')) * (policyFromOccupancy fallback x s a).toReal *
          (M.transition s a s').toReal =
      ∑ s : S, ∑ a : A, x (s, a) * (M.transition s a s').toReal :=
    Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ by rw [← hx_eq s a]
  rw [hsum]; exact hx.flow_eq s'

/-- Return equivalence for the CMDP objective under `policyFromOccupancy`. -/
theorem cmdpObjective_eq_randPolicyValue {N : ℕ} (M : ConstrainedMDP S A N)
    (fallback : S → PMF A) {x : S × A → ℝ}
    (hx : IsBellmanOccupancyFlow M.transition M.discount (fun s ↦ (M.initDist s).toReal) x) :
    cmdpObjective M x =
      ∑ s : S, (M.initDist s).toReal *
        randPolicyValue M.transition M.reward M.discount_nonneg M.discount_lt_one
          (policyFromOccupancy fallback x) s := by
  rw [cmdpObjective_eq_sum_mul]
  exact sum_cmdpOccupancyFlow_mul_eq_randPolicyValue M fallback hx M.reward

/-- Any feasible occupancy flow `x ∈ cmdpOccupancySet M` yields an extracted policy
`policyFromOccupancy fallback x` satisfying all `N` expected discounted cost constraints. -/
theorem cmdpCost_le_of_mem_cmdpOccupancySet {N : ℕ} (M : ConstrainedMDP S A N)
    (fallback : S → PMF A) {x : S × A → ℝ} (hx : x ∈ cmdpOccupancySet M) (i : Fin N) :
    ∑ s : S, (M.initDist s).toReal *
        randPolicyValue M.transition (M.cost i) M.discount_nonneg M.discount_lt_one
          (policyFromOccupancy fallback x) s ≤ M.costBound i := by
  rw [mem_cmdpOccupancySet_iff] at hx
  rw [← sum_cmdpOccupancyFlow_mul_eq_randPolicyValue M fallback hx.1 (M.cost i)]
  have hcomm : ∑ s : S, ∑ a : A, x (s, a) * M.cost i s a =
      ∑ s : S, ∑ a : A, M.cost i s a * x (s, a) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hcomm]; exact hx.2 i

end PolicyExtraction

/-! ### Hazard Constraints, Cost of Privacy, and Privatized CMDP Guarantees -/

section HazardAndPrivatizedCmdp

/-- Single-row hazard constraint matrix (`main.tex:335-340`) assigning `hazardVal s * γ` to
state-action pairs `(s, a)` with `s ∈ hazardous` and `0` otherwise. -/
def hazardCostMatrix {S A : Type*} (hazardous : Set S)
    [DecidablePred (· ∈ hazardous)] (hazardVal : S → ℝ) (γ : ℝ) : Matrix (Fin 1) (S × A) ℝ :=
  Matrix.of fun _ sa ↦ if sa.1 ∈ hazardous then hazardVal sa.1 * γ else 0

@[simp, grind =]
lemma hazardCostMatrix_apply {S A : Type*} (hazardous : Set S)
    [DecidablePred (· ∈ hazardous)] (hazardVal : S → ℝ) (γ : ℝ) (i : Fin 1) (sa : S × A) :
    hazardCostMatrix (A := A) hazardous hazardVal γ i sa =
      if sa.1 ∈ hazardous then hazardVal sa.1 * γ else 0 := rfl

/-- Nonzero hazard values on `hazardous` with `γ ≠ 0` yield shared zero support. -/
theorem sameZeroSupport_hazardCostMatrix {p q : ℕ} (hazardous : Set (Fin p))
    [DecidablePred (· ∈ hazardous)] {hazardVal₁ hazardVal₂ : Fin p → ℝ}
    (hv₁ : ∀ s ∈ hazardous, hazardVal₁ s ≠ 0) (hv₂ : ∀ s ∈ hazardous, hazardVal₂ s ≠ 0)
    {γ : ℝ} (hγ : γ ≠ 0) :
    SameZeroSupport
      (Matrix.of fun i k ↦
        hazardCostMatrix (A := Fin q) hazardous hazardVal₁ γ i (finProdFinEquiv.symm k))
      (Matrix.of fun i k ↦
        hazardCostMatrix (A := Fin q) hazardous hazardVal₂ γ i (finProdFinEquiv.symm k)) := by
  rw [sameZeroSupport_iff]
  intro i k
  simp only [Matrix.of_apply, hazardCostMatrix_apply]
  by_cases hs : (finProdFinEquiv.symm k).1 ∈ hazardous
  · have hs' : k.divNat ∈ hazardous := hs
    simp [hs', hv₁ _ hs', hv₂ _ hs', hγ]
  · have hs' : k.divNat ∉ hazardous := hs
    simp [hs']

/-- Percent cost of privacy `((vNom - vPriv) / vNom) * 100` (`main.tex:355`). -/
def costOfPrivacyPercent (vNom vPriv : ℝ) : ℝ := ((vNom - vPriv) / vNom) * 100

@[simp]
lemma costOfPrivacyPercent_self (v : ℝ) : costOfPrivacyPercent v v = 0 := by
  simp [costOfPrivacyPercent]

/-- When `0 < vNom` and `vPriv ≤ vNom`, the percent cost of privacy is nonnegative. -/
theorem costOfPrivacyPercent_nonneg {vNom vPriv : ℝ} (hv : 0 < vNom) (hle : vPriv ≤ vNom) :
    0 ≤ costOfPrivacyPercent vNom vPriv :=
  mul_nonneg (div_nonneg (sub_nonneg.mpr hle) hv.le) (by norm_num)

section PrivatizedCmdp

variable {p q N : ℕ}

/-- **Privacy for privatized CMDP constraint matrices.** Applying Algorithm 1 to
`cmdpConstraintMatrixFin M` preserves `(ε, δ)`-DP across `matrixAdjacent k` CMDP instances sharing
the same zero support. -/
theorem cmdpPrivatize_dp (𝒜 : Set (Matrix (Fin N) (Fin (p * q)) ℝ))
    {M M' : ConstrainedMDP (Fin p) (Fin q) N}
    (hsupp : SameZeroSupport (cmdpConstraintMatrixFin M) (cmdpConstraintMatrixFin M'))
    {k ε δ : ℝ} (hk : 0 < k) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hadj : matrixAdjacent k (cmdpConstraintMatrixFin M) (cmdpConstraintMatrixFin M')) :
    IsApproxIndistinguishable ε δ
      (privatizeMatrixMeasure (cmdpConstraintMatrixFin M) (supremumMatrix 𝒜) k ε δ)
      (privatizeMatrixMeasure (cmdpConstraintMatrixFin M') (supremumMatrix 𝒜) k ε δ) :=
  algorithm1_privacy 𝒜 hsupp hk hε hδ0 hδ1 hadj

/-- **Privacy for privatized CMDP occupancy solvers.** Releasing the solution of any measurable
solver `solve` applied to the privatized constraint matrix remains `(ε, δ)`-DP. -/
theorem cmdpPrivatize_solution_dp (𝒜 : Set (Matrix (Fin N) (Fin (p * q)) ℝ))
    {solve : Matrix (Fin N) (Fin (p * q)) ℝ → Fin (p * q) → ℝ} (hsolve : Measurable solve)
    {M M' : ConstrainedMDP (Fin p) (Fin q) N}
    (hsupp : SameZeroSupport (cmdpConstraintMatrixFin M) (cmdpConstraintMatrixFin M'))
    {k ε δ : ℝ} (hk : 0 < k) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hadj : matrixAdjacent k (cmdpConstraintMatrixFin M) (cmdpConstraintMatrixFin M')) :
    IsApproxIndistinguishable ε δ
      ((privatizeMatrixMeasure (cmdpConstraintMatrixFin M) (supremumMatrix 𝒜) k ε δ).map solve)
      ((privatizeMatrixMeasure (cmdpConstraintMatrixFin M') (supremumMatrix 𝒜) k ε δ).map
        solve) :=
  algorithm1_solution_privacy 𝒜 hsolve hsupp hk hε hδ0 hδ1 hadj

/-- Extracting action probabilities from a flattened occupancy vector is Borel measurable. -/
theorem measurable_policyFromOccupancy_toReal
    (fallback : Fin p → PMF (Fin q)) :
    Measurable (fun x : Fin (p * q) → ℝ ↦ fun s a ↦
      (policyFromOccupancy fallback (x ∘ finProdFinEquiv) s a).toReal) := by
  classical
  refine measurable_pi_iff.mpr fun s ↦ measurable_pi_iff.mpr fun a ↦ ?_
  let denom (x : Fin (p * q) → ℝ) : ℝ := ∑ a' : Fin q, x (finProdFinEquiv (s, a'))
  have hdenom : Measurable denom :=
    Finset.measurable_sum Finset.univ fun a' _ ↦ measurable_pi_apply (finProdFinEquiv (s, a'))
  let Sgood : Set (Fin (p * q) → ℝ) :=
    {x | 0 < denom x} ∩ ⋂ a' : Fin q, {x | 0 ≤ x (finProdFinEquiv (s, a'))}
  have hSgood : MeasurableSet Sgood :=
    (measurableSet_Ioi.preimage hdenom).inter
      (MeasurableSet.iInter fun a' ↦
        measurableSet_Ici.preimage (measurable_pi_apply (finProdFinEquiv (s, a'))))
  have hite : (fun x : Fin (p * q) → ℝ ↦
      (policyFromOccupancy fallback (x ∘ finProdFinEquiv) s a).toReal) =
      fun x ↦
        if x ∈ Sgood then x (finProdFinEquiv (s, a)) / denom x else (fallback s a).toReal := by
    ext x
    by_cases hx : x ∈ Sgood
    · have hpos : 0 < ∑ a' : Fin q, (x ∘ finProdFinEquiv) (s, a') := hx.1
      have hnn : ∀ a' : Fin q, 0 ≤ (x ∘ finProdFinEquiv) (s, a') := by simpa [Sgood] using hx.2
      simp only [hx, ↓reduceIte]
      exact policyFromOccupancy_apply_toReal_of_pos fallback hpos hnn a
    · simp only [hx, ↓reduceIte]
      dsimp [policyFromOccupancy]
      split_ifs with h
      · exact False.elim (hx ⟨h.1, by simpa [Sgood] using h.2⟩)
      · rfl
  rw [hite]
  exact ((measurable_pi_apply (finProdFinEquiv (s, a))).div hdenom).ite hSgood measurable_const

/-- **Privacy for extracted CMDP policies.** Releasing extracted policy probabilities produced from
any measurable solver `solve` is `(ε, δ)`-differentially private. -/
theorem cmdpPrivatize_policy_dp (𝒜 : Set (Matrix (Fin N) (Fin (p * q)) ℝ))
    (fallback : Fin p → PMF (Fin q))
    {solve : Matrix (Fin N) (Fin (p * q)) ℝ → Fin (p * q) → ℝ} (hsolve : Measurable solve)
    {M M' : ConstrainedMDP (Fin p) (Fin q) N}
    (hsupp : SameZeroSupport (cmdpConstraintMatrixFin M) (cmdpConstraintMatrixFin M'))
    {k ε δ : ℝ} (hk : 0 < k) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hadj : matrixAdjacent k (cmdpConstraintMatrixFin M) (cmdpConstraintMatrixFin M')) :
    let extract : Matrix (Fin N) (Fin (p * q)) ℝ → Fin p → Fin q → ℝ :=
      fun Ahat s a ↦ (policyFromOccupancy fallback (solve Ahat ∘ finProdFinEquiv) s a).toReal
    IsApproxIndistinguishable ε δ
      ((privatizeMatrixMeasure (cmdpConstraintMatrixFin M) (supremumMatrix 𝒜) k ε δ).map extract)
      ((privatizeMatrixMeasure (cmdpConstraintMatrixFin M') (supremumMatrix 𝒜) k ε δ).map
        extract) := by
  intro extract
  exact (cmdpPrivatize_dp 𝒜 hsupp hk hε hδ0 hδ1 hadj).map
    ((measurable_policyFromOccupancy_toReal fallback).comp hsolve)

/-- For every `Z ∈ noiseSupportBox`, every occupancy flow feasible for the privatized CMDP
constraints is feasible for the original CMDP constraints. -/
theorem cmdpPrivateOccupancySetFin_privatized_subset_original
    {𝒜 : Set (Matrix (Fin N) (Fin (p * q)) ℝ)} (hbdd : IsBoundedMatrixFamily 𝒜)
    {M : ConstrainedMDP (Fin p) (Fin q) N} (hM : cmdpConstraintMatrixFin M ∈ 𝒜)
    {k ε δ : ℝ} {Z : Matrix (Fin N) (Fin (p * q)) ℝ}
    (hZ : Z ∈ noiseSupportBox (cmdpConstraintMatrixFin M) k ε δ) :
    cmdpPrivateOccupancySetFin M
        (perturbMatrix (cmdpConstraintMatrixFin M) (supremumMatrix 𝒜) k ε δ Z) ⊆
      cmdpOccupancySetFin M := by
  intro x hx
  rw [mem_cmdpPrivateOccupancySetFin_iff] at hx
  rw [mem_cmdpOccupancySetFin_iff]
  have hfeas := cmdpPrivateOccupancySetFin_subset_primalFeasibleSet M _ hx
  exact ⟨hx.1, (primalFeasibleSet_privatized_subset_original hbdd hM M.costBound hZ hfeas).1⟩

/-- Any privatized feasible occupancy vector extracts to a policy satisfying all original CMDP
expected discounted cost constraints. -/
theorem policyFromOccupancy_feasible_of_mem_privatized
    {𝒜 : Set (Matrix (Fin N) (Fin (p * q)) ℝ)} (hbdd : IsBoundedMatrixFamily 𝒜)
    {M : ConstrainedMDP (Fin p) (Fin q) N} (hM : cmdpConstraintMatrixFin M ∈ 𝒜)
    (fallback : Fin p → PMF (Fin q)) {k ε δ : ℝ} {Z : Matrix (Fin N) (Fin (p * q)) ℝ}
    (hZ : Z ∈ noiseSupportBox (cmdpConstraintMatrixFin M) k ε δ) {x : Fin (p * q) → ℝ}
    (hx : x ∈ cmdpPrivateOccupancySetFin M
      (perturbMatrix (cmdpConstraintMatrixFin M) (supremumMatrix 𝒜) k ε δ Z))
    (i : Fin N) :
    ∑ s : Fin p, (M.initDist s).toReal *
        randPolicyValue M.transition (M.cost i) M.discount_nonneg M.discount_lt_one
          (policyFromOccupancy fallback (x ∘ finProdFinEquiv)) s ≤ M.costBound i :=
  cmdpCost_le_of_mem_cmdpOccupancySet M fallback
    (mem_cmdpOccupancySetFin_iff_comp.mp
      (cmdpPrivateOccupancySetFin_privatized_subset_original hbdd hM hZ hx)) i

/-- The flattened feasible occupancy set `cmdpPrivateOccupancySetFin M Ahat` is compact. -/
theorem isCompact_cmdpPrivateOccupancySetFin (M : ConstrainedMDP (Fin p) (Fin q) N)
    (Ahat : Matrix (Fin N) (Fin (p * q)) ℝ) :
    IsCompact (cmdpPrivateOccupancySetFin M Ahat) := by
  let B : ℝ := (1 - M.discount)⁻¹
  have hsub : cmdpPrivateOccupancySetFin M Ahat ⊆
      Set.pi Set.univ (fun _ : Fin (p * q) ↦ Set.Icc (0 : ℝ) B) := by
    intro x hx k _
    rw [mem_cmdpPrivateOccupancySetFin_iff] at hx
    have hflow := hx.1
    have hk_nonneg : ∀ sa, 0 ≤ (x ∘ finProdFinEquiv) sa := hflow.nonneg
    have hmass := hflow.one_sub_mul_sum_eq
    simp only [M.sum_initDist_toReal] at hmass
    have hsum_eq : ∑ s : Fin p, ∑ a : Fin q, (x ∘ finProdFinEquiv) (s, a) = B := by
      calc ∑ s : Fin p, ∑ a : Fin q, (x ∘ finProdFinEquiv) (s, a)
        _ = B * ((1 - M.discount) * ∑ s : Fin p, ∑ a : Fin q, (x ∘ finProdFinEquiv) (s, a)) := by
            rw [← mul_assoc, inv_mul_cancel₀ M.one_sub_discount_pos.ne', one_mul]
        _ = B := by rw [hmass, mul_one]
    have hk_lo : 0 ≤ x k := by
      have h0 := hk_nonneg (finProdFinEquiv.symm k)
      rwa [Function.comp_apply, Equiv.apply_symm_apply] at h0
    refine ⟨hk_lo, ?_⟩
    have hk_eq : x k = (x ∘ finProdFinEquiv) (finProdFinEquiv.symm k) := by
      rw [Function.comp_apply, Equiv.apply_symm_apply]
    rw [hk_eq, ← hsum_eq]
    let sa := finProdFinEquiv.symm k
    exact (Finset.single_le_sum (fun a _ ↦ hk_nonneg (sa.1, a)) (Finset.mem_univ sa.2)).trans
      (Finset.single_le_sum (fun s _ ↦ Finset.sum_nonneg fun a _ ↦ hk_nonneg (s, a))
        (Finset.mem_univ sa.1))
  have hclosed_flow : IsClosed {x : Fin (p * q) → ℝ |
      IsBellmanOccupancyFlow M.transition M.discount (fun s ↦ (M.initDist s).toReal)
        (x ∘ finProdFinEquiv)} := by
    have heq : {x : Fin (p * q) → ℝ |
        IsBellmanOccupancyFlow M.transition M.discount (fun s ↦ (M.initDist s).toReal)
          (x ∘ finProdFinEquiv)} =
        (⋂ sa : Fin p × Fin q, {x : Fin (p * q) → ℝ | 0 ≤ x (finProdFinEquiv sa)}) ∩
          ⋂ s' : Fin p, {x : Fin (p * q) → ℝ |
            ∑ a : Fin q, x (finProdFinEquiv (s', a)) -
              M.discount * ∑ s : Fin p, ∑ a : Fin q,
                x (finProdFinEquiv (s, a)) * (M.transition s a s').toReal =
              (M.initDist s').toReal} := by
      ext x; simp [Set.mem_ofPred_eq, isBellmanOccupancyFlow_iff]
    rw [heq]
    exact (isClosed_iInter fun sa ↦
      isClosed_le continuous_const (continuous_apply (finProdFinEquiv sa))).inter
      (isClosed_iInter fun _ ↦ isClosed_eq (by fun_prop) continuous_const)
  have hclosed : IsClosed (cmdpPrivateOccupancySetFin M Ahat) := by
    have heq : cmdpPrivateOccupancySetFin M Ahat =
        {x : Fin (p * q) → ℝ |
          IsBellmanOccupancyFlow M.transition M.discount (fun s ↦ (M.initDist s).toReal)
            (x ∘ finProdFinEquiv)} ∩
          primalFeasibleSet Ahat M.costBound :=
      Set.Subset.antisymm (fun x hx ↦ ⟨hx.1,
        cmdpPrivateOccupancySetFin_subset_primalFeasibleSet M Ahat hx⟩)
        (fun x hx ↦ ⟨hx.1, hx.2.1⟩)
    rw [heq]
    exact hclosed_flow.inter (isClosed_primalFeasibleSet Ahat M.costBound)
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hclosed hsub

/-- **Guaranteed feasibility and attainment for privatized CMDP synthesis.** When `𝒜` is bounded,
`cmdpConstraintMatrixFin M ∈ 𝒜`, and `supremumMatrix 𝒜` has a feasible occupancy flow, for every
`Z ∈ noiseSupportBox` the privatized CMDP is feasible, attains a maximizer `xTilde`, and `xTilde`
satisfies the original CMDP constraints. -/
theorem cmdpPrivatized_feasible_and_attained {𝒜 : Set (Matrix (Fin N) (Fin (p * q)) ℝ)}
    (hbdd : IsBoundedMatrixFamily 𝒜) {M : ConstrainedMDP (Fin p) (Fin q) N}
    (hM : cmdpConstraintMatrixFin M ∈ 𝒜)
    (hne_sup : (cmdpPrivateOccupancySetFin M (supremumMatrix 𝒜)).Nonempty)
    (k ε δ : ℝ) {Z : Matrix (Fin N) (Fin (p * q)) ℝ}
    (hZ : Z ∈ noiseSupportBox (cmdpConstraintMatrixFin M) k ε δ) :
    let Atilde := perturbMatrix (cmdpConstraintMatrixFin M) (supremumMatrix 𝒜) k ε δ Z
    (cmdpPrivateOccupancySetFin M Atilde).Nonempty ∧
      ∃ xTilde : Fin (p * q) → ℝ,
        IsMaximizerOn (cmdpPrivateOccupancySetFin M Atilde) (cmdpObjectiveFin M) xTilde ∧
          xTilde ∈ cmdpOccupancySetFin M := by
  intro Atilde
  have hsub_sup :
      cmdpPrivateOccupancySetFin M (supremumMatrix 𝒜) ⊆ cmdpPrivateOccupancySetFin M Atilde := by
    intro x hx
    have hfeas_sup := cmdpPrivateOccupancySetFin_subset_primalFeasibleSet M (supremumMatrix 𝒜) hx
    exact ⟨hx.1, (primalFeasibleSet_supremumMatrix_subset_privatized
      hbdd hM M.costBound k ε δ Z hfeas_sup).1⟩
  have hne : (cmdpPrivateOccupancySetFin M Atilde).Nonempty := hne_sup.mono hsub_sup
  obtain ⟨xTilde, hx_mem, hmax⟩ :=
    (isCompact_cmdpPrivateOccupancySetFin M Atilde).exists_isMaxOn hne
      (continuous_cmdpObjectiveFin M).continuousOn
  exact ⟨hne, xTilde, ⟨hx_mem, fun y hy ↦ hmax hy⟩,
    cmdpPrivateOccupancySetFin_privatized_subset_original hbdd hM hZ hx_mem⟩

/-- Almost-sure feasibility and attainment of privatized CMDP synthesis under
`noiseMatrixMeasure (cmdpConstraintMatrixFin M) k ε δ`. -/
theorem ae_cmdpPrivatized_feasible_and_attained {𝒜 : Set (Matrix (Fin N) (Fin (p * q)) ℝ)}
    (hbdd : IsBoundedMatrixFamily 𝒜) {M : ConstrainedMDP (Fin p) (Fin q) N}
    (hM : cmdpConstraintMatrixFin M ∈ 𝒜)
    (hne_sup : (cmdpPrivateOccupancySetFin M (supremumMatrix 𝒜)).Nonempty)
    {k ε δ : ℝ} (hk : 0 < k) (hε : 0 < ε) (hδ0 : 0 < δ) :
    ∀ᵐ Z ∂noiseMatrixMeasure (cmdpConstraintMatrixFin M) k ε δ,
      ∃ xTilde : Fin (p * q) → ℝ,
        IsMaximizerOn (cmdpPrivateOccupancySetFin M
          (perturbMatrix (cmdpConstraintMatrixFin M) (supremumMatrix 𝒜) k ε δ Z))
          (cmdpObjectiveFin M) xTilde ∧ xTilde ∈ cmdpOccupancySetFin M := by
  filter_upwards [ae_mem_noiseSupportBox (cmdpConstraintMatrixFin M) hk hε hδ0] with Z hZ
  exact (cmdpPrivatized_feasible_and_attained hbdd hM hne_sup k ε δ hZ).2

end PrivatizedCmdp

end HazardAndPrivatizedCmdp

/-! ### Concrete Intended-Domain Instantiations -/

section ConcreteInstantiations

/-- Five cardinal/stay actions for the `6 × 6` gridworld CMDP (`Figures/safety_MDP_grid.tex`). -/
inductive GridAction : Type
  | north | south | east | west | stay
  deriving DecidableEq

/-- Equivalence between `GridAction` and `Fin 5`. -/
def gridActionEquiv : GridAction ≃ Fin 5 where
  toFun
    | .north => 0 | .south => 1 | .east => 2 | .west => 3 | .stay => 4
  invFun
    | 0 => .north | 1 => .south | 2 => .east | 3 => .west | 4 => .stay
  left_inv a := by cases a <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Finite type instance on `GridAction`. -/
instance instFintypeGridAction : Fintype GridAction :=
  Fintype.ofEquiv (Fin 5) gridActionEquiv.symm

/-- Nonemptiness instance on `GridAction`. -/
instance instNonemptyGridAction : Nonempty GridAction := ⟨.stay⟩

/-- Deterministic gridworld transition step on `Fin 6 × Fin 6` clamped at grid boundaries. -/
def gridworldStep (s : Fin 6 × Fin 6) : GridAction → Fin 6 × Fin 6
  | .north => (s.1, if h : s.2.val < 5 then ⟨s.2.val + 1, by omega⟩ else s.2)
  | .south => (s.1, if h : 0 < s.2.val then ⟨s.2.val - 1, by omega⟩ else s.2)
  | .east => (if h : s.1.val < 5 then ⟨s.1.val + 1, by omega⟩ else s.1, s.2)
  | .west => (if h : 0 < s.1.val then ⟨s.1.val - 1, by omega⟩ else s.1, s.2)
  | .stay => s

/-- Hazardous cells matching `Figures/safety_MDP_grid.tex` lines 19–27: rows `y ∈ {1,2,3,4}`
excluding `(2, 1)` and `(2, 4)`. -/
def gridworldHazardous : Set (Fin 6 × Fin 6) :=
  {s | 1 ≤ s.2.val ∧ s.2.val ≤ 4 ∧ s ≠ ((2 : Fin 6), (1 : Fin 6)) ∧
    s ≠ ((2 : Fin 6), (4 : Fin 6))}

/-- Decidability instance for membership in `gridworldHazardous`. -/
instance instDecidablePredGridworldHazardous : DecidablePred (· ∈ gridworldHazardous) :=
  fun s ↦ show Decidable (1 ≤ s.2.val ∧ s.2.val ≤ 4 ∧
    s ≠ ((2 : Fin 6), (1 : Fin 6)) ∧ s ≠ ((2 : Fin 6), (4 : Fin 6))) from inferInstance

@[simp]
lemma mem_gridworldHazardous_iff {s : Fin 6 × Fin 6} :
    s ∈ gridworldHazardous ↔
      1 ≤ s.2.val ∧ s.2.val ≤ 4 ∧ s ≠ ((2 : Fin 6), (1 : Fin 6)) ∧
        s ≠ ((2 : Fin 6), (4 : Fin 6)) := Iff.rfl

/-- Sanity check on key cells of `Figures/safety_MDP_grid.tex`. -/
lemma gridworldHazardous_corners_and_corridor :
    ((0 : Fin 6), (0 : Fin 6)) ∉ gridworldHazardous ∧
      ((5 : Fin 6), (5 : Fin 6)) ∉ gridworldHazardous ∧
      ((2 : Fin 6), (1 : Fin 6)) ∉ gridworldHazardous ∧
      ((2 : Fin 6), (4 : Fin 6)) ∉ gridworldHazardous ∧
      ((2 : Fin 6), (2 : Fin 6)) ∈ gridworldHazardous := by
  decide

/-- The `6 × 6` safety gridworld CMDP (`main.tex:357-358`, `Figures/safety_MDP_grid.tex`) with
initial state `(0, 0)`, goal reward at `(5, 5)`, `β_s = 1`, and discount `9 / 10`. -/
def gridworldCMDP : ConstrainedMDP (Fin 6 × Fin 6) GridAction 1 where
  transition s a := PMF.pure (gridworldStep s a)
  reward s _ := if s = ((5 : Fin 6), (5 : Fin 6)) then 1 else 0
  discount := 9 / 10
  discount_nonneg := by norm_num
  discount_lt_one := by norm_num
  initDist := PMF.pure ((0 : Fin 6), (0 : Fin 6))
  cost i s a := hazardCostMatrix (A := GridAction) gridworldHazardous (fun _ ↦ 1) (9 / 10) i (s, a)
  costBound _ := 1

/-- Stationary occupancy flow staying permanently at `(0, 0)` with total discounted mass `10`. -/
def gridworldStayFlow : (Fin 6 × Fin 6) × GridAction → ℝ :=
  fun sa ↦ if sa = (((0 : Fin 6), (0 : Fin 6)), GridAction.stay) then 10 else 0

private lemma gridworldStayFlow_isBellmanOccupancyFlow :
    IsBellmanOccupancyFlow gridworldCMDP.transition gridworldCMDP.discount
      (fun s ↦ (gridworldCMDP.initDist s).toReal) gridworldStayFlow := by
  classical
  rw [isBellmanOccupancyFlow_iff]
  refine ⟨fun sa ↦ by dsimp [gridworldStayFlow]; split_ifs <;> norm_num, fun s' ↦ ?_⟩
  have hleft : ∑ a : GridAction, gridworldStayFlow (s', a) =
      if s' = ((0 : Fin 6), (0 : Fin 6)) then 10 else 0 := by
    by_cases hs : s' = ((0 : Fin 6), (0 : Fin 6))
    · subst hs; simp only [↓reduceIte]
      rw [Finset.sum_eq_single GridAction.stay]
      · simp [gridworldStayFlow]
      · intro a _ ha; simp [gridworldStayFlow, ha]
      · simp
    · simp only [hs, ↓reduceIte]
      exact Finset.sum_eq_zero fun a _ ↦ by simp [gridworldStayFlow, hs]
  have hright :
      ∑ s : Fin 6 × Fin 6, ∑ a : GridAction,
          gridworldStayFlow (s, a) * (gridworldCMDP.transition s a s').toReal =
        if s' = ((0 : Fin 6), (0 : Fin 6)) then 10 else 0 := by
    rw [Finset.sum_eq_single ((0 : Fin 6), (0 : Fin 6))]
    · rw [Finset.sum_eq_single GridAction.stay]
      · dsimp [gridworldStayFlow, gridworldCMDP, gridworldStep]
        by_cases hs' : s' = ((0 : Fin 6), (0 : Fin 6)) <;> simp [hs']
      · intro a _ ha; simp [gridworldStayFlow, ha]
      · simp
    · intro s _ hs; exact Finset.sum_eq_zero fun a _ ↦ by simp [gridworldStayFlow, hs]
    · simp
  rw [hleft, hright]
  dsimp [gridworldCMDP]
  by_cases hs' : s' = ((0 : Fin 6), (0 : Fin 6))
  · simp [hs']; norm_num
  · simp [hs']

private lemma gridworldStayFlow_sum_cost_eq_zero (c : Fin 6 × Fin 6 → GridAction → ℝ)
    (hc : c ((0 : Fin 6), (0 : Fin 6)) GridAction.stay = 0) :
    ∑ s : Fin 6 × Fin 6, ∑ a : GridAction, c s a * gridworldStayFlow (s, a) = 0 := by
  refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun a _ ↦ ?_
  by_cases hsa : (s, a) = (((0 : Fin 6), (0 : Fin 6)), GridAction.stay)
  · have hs : s = ((0 : Fin 6), (0 : Fin 6)) := (Prod.ext_iff.mp hsa).1
    have ha : a = GridAction.stay := (Prod.ext_iff.mp hsa).2
    subst hs; subst ha; simp [hc]
  · simp [gridworldStayFlow, hsa]

/-- `gridworldStayFlow` is feasible for `gridworldCMDP` and incurs zero hazard cost. -/
theorem gridworldStayFlow_mem_cmdpOccupancySet :
    gridworldStayFlow ∈ cmdpOccupancySet gridworldCMDP := by
  rw [mem_cmdpOccupancySet_iff]
  refine ⟨gridworldStayFlow_isBellmanOccupancyFlow, fun i ↦ ?_⟩
  rw [gridworldStayFlow_sum_cost_eq_zero (gridworldCMDP.cost i)
    (by simp [gridworldCMDP, hazardCostMatrix_apply])]
  norm_num [gridworldCMDP]

/-- `gridworldStayFlow` also remains feasible under the worst-case supremum hazard matrix
with entry `3` on hazardous cells (`main.tex:358`). -/
theorem gridworldStayFlow_mem_supremumHazardSet :
    gridworldStayFlow ∈ cmdpPrivateOccupancySet gridworldCMDP
      (hazardCostMatrix (A := GridAction) gridworldHazardous (fun _ ↦ 10 / 3) (9 / 10)) := by
  rw [mem_cmdpPrivateOccupancySet_iff]
  refine ⟨gridworldStayFlow_isBellmanOccupancyFlow, fun i ↦ ?_⟩
  rw [gridworldStayFlow_sum_cost_eq_zero
    (fun s a ↦ hazardCostMatrix (A := GridAction) gridworldHazardous (fun _ ↦ 10 / 3) (9 / 10) i
      (s, a))
    (by simp [hazardCostMatrix_apply])]
  norm_num [gridworldCMDP]

/-- State in `Fin 6 × Fin 6` corresponding to flattened state-action index `k : Fin (36 * 5)`. -/
def gridworldStateOfIndex (k : Fin (36 * 5)) : Fin 6 × Fin 6 :=
  (finProdFinEquiv : Fin 6 × Fin 6 ≃ Fin 36).symm
    ((finProdFinEquiv : Fin 36 × Fin 5 ≃ Fin (36 * 5)).symm k).1

/-- Flattened `Fin 36 × Fin 5` representation of `gridworldCMDP` (`Figures/safety_MDP_grid.tex`). -/
def gridworldCMDPFin : ConstrainedMDP (Fin 36) (Fin 5) 1 where
  transition s a :=
    PMF.pure ((finProdFinEquiv : Fin 6 × Fin 6 ≃ Fin 36)
      (gridworldStep ((finProdFinEquiv : Fin 6 × Fin 6 ≃ Fin 36).symm s)
        (gridActionEquiv.symm a)))
  reward s a :=
    gridworldCMDP.reward ((finProdFinEquiv : Fin 6 × Fin 6 ≃ Fin 36).symm s)
      (gridActionEquiv.symm a)
  discount := 9 / 10
  discount_nonneg := by norm_num
  discount_lt_one := by norm_num
  initDist := PMF.pure ((finProdFinEquiv : Fin 6 × Fin 6 ≃ Fin 36) ((0 : Fin 6), (0 : Fin 6)))
  cost i s a :=
    gridworldCMDP.cost i ((finProdFinEquiv : Fin 6 × Fin 6 ≃ Fin 36).symm s)
      (gridActionEquiv.symm a)
  costBound _ := 1

/-- Adjacent `Fin 36 × Fin 5` gridworld CMDP increasing the hazard cost at `((2, 2), stay)`
from `9 / 10` to `19 / 10` (`‖A - A'‖_1 = 1` with identical zero support). -/
def gridworldCMDPFin' : ConstrainedMDP (Fin 36) (Fin 5) 1 where
  transition := gridworldCMDPFin.transition
  reward := gridworldCMDPFin.reward
  discount := 9 / 10
  discount_nonneg := by norm_num
  discount_lt_one := by norm_num
  initDist := gridworldCMDPFin.initDist
  cost i s a :=
    if ((finProdFinEquiv : Fin 6 × Fin 6 ≃ Fin 36).symm s, gridActionEquiv.symm a) =
        (((2 : Fin 6), (2 : Fin 6)), GridAction.stay) then (19 / 10 : ℝ)
    else gridworldCMDPFin.cost i s a
  costBound := gridworldCMDPFin.costBound

/-- Sensitivity family `\mathscr{A}` for the `6 × 6` gridworld (`main.tex:358`): non-hazardous
entries vanish and hazardous entries lie in `[9 / 10, 3]`, giving `supremumMatrix = 3` on
hazardous states. -/
def gridworldHazardFamily : Set (Matrix (Fin 1) (Fin (36 * 5)) ℝ) :=
  {A | ∀ k : Fin (36 * 5),
    if gridworldStateOfIndex k ∈ gridworldHazardous then A 0 k ∈ Set.Icc (9 / 10 : ℝ) 3
    else A 0 k = 0}

lemma gridworldHazardFamily_bounded : IsBoundedMatrixFamily gridworldHazardFamily := by
  rw [isBoundedMatrixFamily_iff]
  refine ⟨3, fun A hA i k ↦ ?_⟩
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  have hk := hA k
  by_cases h : gridworldStateOfIndex k ∈ gridworldHazardous
  · rw [ite_eq_left h] at hk
    rw [abs_of_nonneg (le_trans (by norm_num) hk.1)]
    exact hk.2
  · rw [ite_eq_right h] at hk
    rw [hk, abs_zero]
    norm_num

lemma supremumMatrix_gridworldHazardFamily (i : Fin 1) (k : Fin (36 * 5)) :
    supremumMatrix gridworldHazardFamily i k =
      if gridworldStateOfIndex k ∈ gridworldHazardous then (3 : ℝ) else 0 := by
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  let Amax : Matrix (Fin 1) (Fin (36 * 5)) ℝ :=
    Matrix.of fun _ j ↦ if gridworldStateOfIndex j ∈ gridworldHazardous then 3 else 0
  have hAmax : Amax ∈ gridworldHazardFamily := fun j ↦ by
    dsimp only [Amax]
    rw [Matrix.of_apply]
    by_cases h : gridworldStateOfIndex j ∈ gridworldHazardous
    · rw [ite_eq_left h, ite_eq_left h]
      norm_num
    · rw [ite_eq_right h, ite_eq_right h]
  rw [supremumMatrix_apply]
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨Amax 0 k, ⟨Amax, hAmax, rfl⟩⟩ ?_
    rintro _ ⟨A, hA, rfl⟩
    have hk := hA k
    by_cases h : gridworldStateOfIndex k ∈ gridworldHazardous
    · rw [ite_eq_left h] at hk ⊢; exact hk.2
    · rw [ite_eq_right h] at hk ⊢; exact hk.le
  · have hmem : (if gridworldStateOfIndex k ∈ gridworldHazardous then (3 : ℝ) else 0) ∈
        (fun A : Matrix (Fin 1) (Fin (36 * 5)) ℝ ↦ A 0 k) '' gridworldHazardFamily :=
      ⟨Amax, hAmax, by simp [Amax]⟩
    exact le_csSup (bddAbove_entry_of_isBoundedMatrixFamily gridworldHazardFamily_bounded 0 k) hmem

lemma cmdpConstraintMatrixFin_gridworldCMDPFin_mem :
    cmdpConstraintMatrixFin gridworldCMDPFin ∈ gridworldHazardFamily := by
  intro k
  simp only [cmdpConstraintMatrixFin_apply, gridworldCMDPFin, gridworldCMDP, hazardCostMatrix_apply]
  by_cases h : gridworldStateOfIndex k ∈ gridworldHazardous
  · rw [ite_eq_left h]
    have h' : (finProdFinEquiv : Fin 6 × Fin 6 ≃ Fin 36).symm
        ((finProdFinEquiv : Fin 36 × Fin 5 ≃ Fin (36 * 5)).symm k).1 ∈ gridworldHazardous := h
    split_ifs
    norm_num
  · rw [ite_eq_right h]
    have h' : (finProdFinEquiv : Fin 6 × Fin 6 ≃ Fin 36).symm
        ((finProdFinEquiv : Fin 36 × Fin 5 ≃ Fin (36 * 5)).symm k).1 ∉ gridworldHazardous := h
    split_ifs
    rfl

lemma cmdpConstraintMatrixFin_gridworldCMDPFin'_mem :
    cmdpConstraintMatrixFin gridworldCMDPFin' ∈ gridworldHazardFamily := by
  intro k
  simp only [cmdpConstraintMatrixFin_apply, gridworldCMDPFin', gridworldCMDPFin, gridworldCMDP,
    hazardCostMatrix_apply]
  by_cases h : gridworldStateOfIndex k ∈ gridworldHazardous
  · rw [ite_eq_left h]
    have h' : (finProdFinEquiv : Fin 6 × Fin 6 ≃ Fin 36).symm
        ((finProdFinEquiv : Fin 36 × Fin 5 ≃ Fin (36 * 5)).symm k).1 ∈ gridworldHazardous := h
    split_ifs <;> norm_num
  · rw [ite_eq_right h]
    have h' : (finProdFinEquiv : Fin 6 × Fin 6 ≃ Fin 36).symm
        ((finProdFinEquiv : Fin 36 × Fin 5 ≃ Fin (36 * 5)).symm k).1 ∉ gridworldHazardous := h
    have hneq :
        ((finProdFinEquiv : Fin 6 × Fin 6 ≃ Fin 36).symm
            ((finProdFinEquiv : Fin 36 × Fin 5 ≃ Fin (36 * 5)).symm k).1,
          gridActionEquiv.symm
            ((finProdFinEquiv : Fin 36 × Fin 5 ≃ Fin (36 * 5)).symm k).2) ≠
          (((2 : Fin 6), (2 : Fin 6)), GridAction.stay) := by
      intro heq
      have h1 : (finProdFinEquiv : Fin 6 × Fin 6 ≃ Fin 36).symm
          ((finProdFinEquiv : Fin 36 × Fin 5 ≃ Fin (36 * 5)).symm k).1 = (2, 2) :=
        congrArg Prod.fst heq
      exact h' (h1 ▸ gridworldHazardous_corners_and_corridor.2.2.2.2)
    rw [ite_eq_right hneq]
    split_ifs
    rfl

lemma gridworldCMDPFin_sameZeroSupport :
    SameZeroSupport (cmdpConstraintMatrixFin gridworldCMDPFin)
      (cmdpConstraintMatrixFin gridworldCMDPFin') := by
  rw [sameZeroSupport_iff]
  intro i k
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  simp only [cmdpConstraintMatrixFin_apply, gridworldCMDPFin', gridworldCMDPFin, gridworldCMDP,
    hazardCostMatrix_apply]
  by_cases heq :
      ((finProdFinEquiv : Fin 6 × Fin 6 ≃ Fin 36).symm
          ((finProdFinEquiv : Fin 36 × Fin 5 ≃ Fin (36 * 5)).symm k).1,
        gridActionEquiv.symm
          ((finProdFinEquiv : Fin 36 × Fin 5 ≃ Fin (36 * 5)).symm k).2) =
        (((2 : Fin 6), (2 : Fin 6)), GridAction.stay)
  · have hfst : (finProdFinEquiv : Fin 6 × Fin 6 ≃ Fin 36).symm
        ((finProdFinEquiv : Fin 36 × Fin 5 ≃ Fin (36 * 5)).symm k).1 = (2, 2) :=
      congrArg Prod.fst heq
    have h22 : ((2 : Fin 6), (2 : Fin 6)) ∈ gridworldHazardous :=
      gridworldHazardous_corners_and_corridor.2.2.2.2
    rw [ite_eq_left heq, ite_eq_left (hfst ▸ h22)]
    constructor <;> intro h0 <;> norm_num at h0
  · rw [ite_eq_right heq]

lemma gridworldCMDPFin_matrixAdjacent :
    matrixAdjacent 1 (cmdpConstraintMatrixFin gridworldCMDPFin)
      (cmdpConstraintMatrixFin gridworldCMDPFin') := by
  rw [matrixAdjacent_iff_entry]
  let s₀ : Fin 36 := (finProdFinEquiv : Fin 6 × Fin 6 ≃ Fin 36) ((2 : Fin 6), (2 : Fin 6))
  let a₀ : Fin 5 := gridActionEquiv GridAction.stay
  let k₀ : Fin (36 * 5) := (finProdFinEquiv : Fin 36 × Fin 5 ≃ Fin (36 * 5)) (s₀, a₀)
  refine ⟨0, k₀, fun i k hik ↦ ?_, ?_⟩
  · have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    have hk_ne : k ≠ k₀ := fun hk ↦ hik (by subst hk; rfl)
    have hp_ne :
        ((finProdFinEquiv : Fin 6 × Fin 6 ≃ Fin 36).symm
            ((finProdFinEquiv : Fin 36 × Fin 5 ≃ Fin (36 * 5)).symm k).1,
          gridActionEquiv.symm
            ((finProdFinEquiv : Fin 36 × Fin 5 ≃ Fin (36 * 5)).symm k).2) ≠
          (((2 : Fin 6), (2 : Fin 6)), GridAction.stay) := by
      intro heq
      apply hk_ne
      apply (finProdFinEquiv : Fin 36 × Fin 5 ≃ Fin (36 * 5)).symm.injective
      apply Prod.ext
      · simpa [k₀, s₀] using
          congrArg (finProdFinEquiv : Fin 6 × Fin 6 ≃ Fin 36) (congrArg Prod.fst heq)
      · simpa [k₀, a₀] using congrArg gridActionEquiv (congrArg Prod.snd heq)
    simp only [cmdpConstraintMatrixFin_apply, gridworldCMDPFin']
    rw [ite_eq_right hp_ne]
  · have hp_eq :
        ((finProdFinEquiv : Fin 6 × Fin 6 ≃ Fin 36).symm
            ((finProdFinEquiv : Fin 36 × Fin 5 ≃ Fin (36 * 5)).symm k₀).1,
          gridActionEquiv.symm
            ((finProdFinEquiv : Fin 36 × Fin 5 ≃ Fin (36 * 5)).symm k₀).2) =
          (((2 : Fin 6), (2 : Fin 6)), GridAction.stay) := by
      simp [k₀, s₀, a₀]
    have h22 : ((2 : Fin 6), (2 : Fin 6)) ∈ gridworldHazardous :=
      gridworldHazardous_corners_and_corridor.2.2.2.2
    simp only [cmdpConstraintMatrixFin_apply, gridworldCMDPFin', gridworldCMDPFin, gridworldCMDP,
      hazardCostMatrix_apply]
    have hp_fst : (finProdFinEquiv : Fin 6 × Fin 6 ≃ Fin 36).symm
        ((finProdFinEquiv : Fin 36 × Fin 5 ≃ Fin (36 * 5)).symm k₀).1 = (2, 2) :=
      congrArg Prod.fst hp_eq
    rw [ite_eq_left hp_eq, ite_eq_left (hp_fst ▸ h22)]
    norm_num

/-- Stationary occupancy flow for `gridworldCMDPFin` staying at `(0, 0)` with total mass `10`. -/
def gridworldStayFlowFin : Fin (36 * 5) → ℝ :=
  fun k ↦ gridworldStayFlow (gridworldStateOfIndex k,
    gridActionEquiv.symm ((finProdFinEquiv : Fin 36 × Fin 5 ≃ Fin (36 * 5)).symm k).2)

private lemma gridworldStayFlowFin_mem_supremumHazardSetFin :
    gridworldStayFlowFin ∈
      cmdpPrivateOccupancySetFin gridworldCMDPFin (supremumMatrix gridworldHazardFamily) := by
  rw [mem_cmdpPrivateOccupancySetFin_iff]
  have hcomp : ∀ s a,
      (gridworldStayFlowFin ∘ (finProdFinEquiv : Fin 36 × Fin 5 ≃ Fin (36 * 5))) (s, a) =
        gridworldStayFlow ((finProdFinEquiv : Fin 6 × Fin 6 ≃ Fin 36).symm s,
          gridActionEquiv.symm a) := fun s a ↦ by
    simp [gridworldStayFlowFin, gridworldStateOfIndex]
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [isBellmanOccupancyFlow_iff]
    refine ⟨fun sa ↦ ?_, fun s' ↦ ?_⟩
    · rw [hcomp]
      exact gridworldStayFlow_isBellmanOccupancyFlow.nonneg _
    · let u' : Fin 6 × Fin 6 := (finProdFinEquiv : Fin 6 × Fin 6 ≃ Fin 36).symm s'
      have hflow := gridworldStayFlow_isBellmanOccupancyFlow.flow_eq u'
      have hleft :
          ∑ a : Fin 5,
              (gridworldStayFlowFin ∘
                (finProdFinEquiv : Fin 36 × Fin 5 ≃ Fin (36 * 5))) (s', a) =
            ∑ a : GridAction, gridworldStayFlow (u', a) := by
        simp_rw [hcomp]
        exact Equiv.sum_comp gridActionEquiv.symm fun a ↦ gridworldStayFlow (u', a)
      have hright :
          ∑ s : Fin 36, ∑ a : Fin 5,
              (gridworldStayFlowFin ∘
                (finProdFinEquiv : Fin 36 × Fin 5 ≃ Fin (36 * 5))) (s, a) *
                (gridworldCMDPFin.transition s a s').toReal =
            ∑ u : Fin 6 × Fin 6, ∑ b : GridAction,
              gridworldStayFlow (u, b) * (gridworldCMDP.transition u b u').toReal := by
        have htrans (s : Fin 36) (a : Fin 5) :
            (gridworldCMDPFin.transition s a s').toReal =
              (gridworldCMDP.transition ((finProdFinEquiv : Fin 6 × Fin 6 ≃ Fin 36).symm s)
                (gridActionEquiv.symm a) u').toReal := by
          dsimp [gridworldCMDPFin, gridworldCMDP, u']
          rw [← (finProdFinEquiv : Fin 6 × Fin 6 ≃ Fin 36).symm_apply_eq]
        simp_rw [hcomp, htrans]
        rw [Equiv.sum_comp (finProdFinEquiv : Fin 6 × Fin 6 ≃ Fin 36).symm
          fun u ↦ ∑ a : Fin 5, gridworldStayFlow (u, gridActionEquiv.symm a) *
            (gridworldCMDP.transition u (gridActionEquiv.symm a) u').toReal]
        exact Finset.sum_congr rfl fun u _ ↦
          Equiv.sum_comp gridActionEquiv.symm
            fun b ↦ gridworldStayFlow (u, b) * (gridworldCMDP.transition u b u').toReal
      have hinit : (gridworldCMDPFin.initDist s').toReal = (gridworldCMDP.initDist u').toReal := by
        dsimp [gridworldCMDPFin, gridworldCMDP, u']
        rw [← (finProdFinEquiv : Fin 6 × Fin 6 ≃ Fin 36).symm_apply_eq]
      rw [hleft, hright, hinit]
      exact hflow
  · have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    have hzero : (supremumMatrix gridworldHazardFamily *ᵥ gridworldStayFlowFin) 0 = 0 := by
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [supremumMatrix_gridworldHazardFamily]
      by_cases h00 : gridworldStateOfIndex k = ((0 : Fin 6), (0 : Fin 6))
      · have hnot : gridworldStateOfIndex k ∉ gridworldHazardous :=
          h00 ▸ gridworldHazardous_corners_and_corridor.1
        simp [hnot]
      · simp [gridworldStayFlowFin, gridworldStayFlow, h00]
    rw [hzero]
    norm_num [gridworldCMDPFin]

/-- **Theorem 1 (`cmdpPrivatize_dp`) instantiated on the `6 × 6` gridworld CMDP.** -/
theorem gridworldCMDPFin_privatize_dp :
    IsApproxIndistinguishable 1 (1 / 4)
      (privatizeMatrixMeasure (cmdpConstraintMatrixFin gridworldCMDPFin)
        (supremumMatrix gridworldHazardFamily) 1 1 (1 / 4))
      (privatizeMatrixMeasure (cmdpConstraintMatrixFin gridworldCMDPFin')
        (supremumMatrix gridworldHazardFamily) 1 1 (1 / 4)) :=
  cmdpPrivatize_dp gridworldHazardFamily gridworldCMDPFin_sameZeroSupport
    one_pos one_pos (by norm_num) (by norm_num) gridworldCMDPFin_matrixAdjacent

/-- **Theorem 2 (`cmdpPrivatized_feasible_and_attained`) instantiated on `gridworldCMDPFin`.** -/
theorem gridworldCMDPFin_privatized_feasible_and_attained
    {Z : Matrix (Fin 1) (Fin (36 * 5)) ℝ}
    (hZ : Z ∈ noiseSupportBox (cmdpConstraintMatrixFin gridworldCMDPFin) 1 1 (1 / 4)) :
    let Atilde :=
      perturbMatrix (cmdpConstraintMatrixFin gridworldCMDPFin)
        (supremumMatrix gridworldHazardFamily) 1 1 (1 / 4) Z
    (cmdpPrivateOccupancySetFin gridworldCMDPFin Atilde).Nonempty ∧
      ∃ xTilde : Fin (36 * 5) → ℝ,
        IsMaximizerOn (cmdpPrivateOccupancySetFin gridworldCMDPFin Atilde)
          (cmdpObjectiveFin gridworldCMDPFin) xTilde ∧
          xTilde ∈ cmdpOccupancySetFin gridworldCMDPFin :=
  cmdpPrivatized_feasible_and_attained gridworldHazardFamily_bounded
    cmdpConstraintMatrixFin_gridworldCMDPFin_mem
    ⟨gridworldStayFlowFin, gridworldStayFlowFin_mem_supremumHazardSetFin⟩ 1 1 (1 / 4) hZ

/-- First `2 × 2` constraint matrix `[[2, 1], [1, 2]]` for the 2D intended-domain witness. -/
def witnessMat0 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 1

/-- Second `2 × 2` constraint matrix `[[3, 1], [1, 2]]` differing from `witnessMat0` at `(0, 0)`. -/
def witnessMat1 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if (i, j) = (0, 0) then 3 else if i = j then 2 else 1

/-- Nontrivial two-matrix family `{witnessMat0, witnessMat1}` (`A₀ ≠ A₁`). -/
def witnessFamily : Set (Matrix (Fin 2) (Fin 2) ℝ) := {witnessMat0, witnessMat1}

/-- Positive right-hand side `b = (4, 4)` for the 2D witness. -/
def witnessRHS : Fin 2 → ℝ := fun _ ↦ 4

/-- Non-constant linear objective `g(x) = x₀ + x₁` for the 2D witness. -/
def witnessObj : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0 + x 1

lemma witnessMat0_ne_witnessMat1 : witnessMat0 ≠ witnessMat1 := by
  intro h; have h00 := congr_fun (congr_fun h 0) 0; norm_num [witnessMat0, witnessMat1] at h00

lemma witnessObj_nonconst : witnessObj (fun _ ↦ 0) ≠ witnessObj (fun _ ↦ 1) := by
  norm_num [witnessObj]

lemma witnessMat0_le_witnessMat1 (i j : Fin 2) : witnessMat0 i j ≤ witnessMat1 i j := by
  (fin_cases i <;> fin_cases j <;> simp [witnessMat0, witnessMat1]); norm_num

lemma witnessMat0_sameZeroSupport : SameZeroSupport witnessMat0 witnessMat1 := by
  rw [sameZeroSupport_iff]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [witnessMat0, witnessMat1]

lemma witnessMat0_matrixAdjacent : matrixAdjacent 1 witnessMat0 witnessMat1 := by
  rw [matrixAdjacent_iff_entry]
  refine ⟨0, 0, fun i j hij ↦ ?_, by norm_num [witnessMat0, witnessMat1]⟩
  fin_cases i <;> fin_cases j <;> simp [witnessMat0, witnessMat1] at hij ⊢

lemma supremumMatrix_witnessFamily : supremumMatrix witnessFamily = witnessMat1 := by
  ext i j; rw [supremumMatrix_apply]
  have himg : ((fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A i j) '' witnessFamily) =
      {witnessMat0 i j, witnessMat1 i j} := by simp [witnessFamily]
  rw [himg, csSup_pair, max_eq_right (witnessMat0_le_witnessMat1 i j)]

/-- Assumption 1 holds for `witnessFamily` with entry bound `C = 3`. -/
theorem witnessFamily_bounded : IsBoundedMatrixFamily witnessFamily := by
  rw [isBoundedMatrixFamily_iff]
  refine ⟨3, fun A hA i j ↦ ?_⟩
  rcases hA with rfl | rfl <;> fin_cases i <;> fin_cases j <;> norm_num [witnessMat0, witnessMat1]

private lemma witness_strict_feasible (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A ∈ witnessFamily)
    (i : Fin 2) : (A *ᵥ (fun _ : Fin 2 ↦ (1 / 2 : ℝ))) i < witnessRHS i := by
  rcases hA with rfl | rfl <;> fin_cases i <;>
    norm_num [Matrix.mulVec, dotProduct, witnessMat0, witnessMat1, witnessRHS]

/-- Assumption 2 holds for `witnessFamily` and `witnessRHS`: each feasible halfspace has
nonempty interior (containing `(1/2, 1/2)`). -/
theorem witnessFamily_nonemptyInterior :
    HasNonemptyInteriorFeasible witnessFamily witnessRHS := by
  rw [hasNonemptyInteriorFeasible_def]; intro A hA
  let U : Set (Fin 2 → ℝ) := {x | ∀ i : Fin 2, (A *ᵥ x) i < witnessRHS i}
  have hU_open : IsOpen U := by
    have heq : U = ⋂ i : Fin 2, {x : Fin 2 → ℝ | (A *ᵥ x) i < witnessRHS i} := by ext x; simp [U]
    rw [heq]; refine isOpen_iInter_of_finite fun i ↦ isOpen_lt ?_ continuous_const
    change Continuous fun x : Fin 2 → ℝ ↦ ∑ j : Fin 2, A i j * x j; fun_prop
  have hU_sub : U ⊆ A.halfspacePolyhedron witnessRHS := fun x hx ↦
    Matrix.mem_halfspacePolyhedron_iff.mpr fun i ↦ (hx i).le
  exact ⟨fun _ ↦ 1 / 2, interior_maximal hU_sub hU_open (witness_strict_feasible A hA)⟩

/-- Assumption 3 holds for `witnessFamily` and `witnessRHS`. -/
theorem witnessFamily_commonFeasible : HasCommonPrimalFeasible witnessFamily witnessRHS := by
  rw [hasCommonPrimalFeasible_iff]
  refine ⟨fun _ ↦ 1 / 2, fun A hA ↦ ?_⟩
  rw [mem_primalFeasibleSet_iff]
  exact ⟨fun i ↦ (witness_strict_feasible A hA i).le, fun _ ↦ by norm_num⟩

/-- `primalFeasibleSet witnessMat0 witnessRHS` is compact. -/
theorem witnessMat0_isCompact : IsCompact (primalFeasibleSet witnessMat0 witnessRHS) := by
  have hsub : primalFeasibleSet witnessMat0 witnessRHS ⊆
      Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 4) := by
    intro x hx j _; rw [mem_primalFeasibleSet_iff] at hx
    have hx0 := hx.2 0; have hx1 := hx.2 1
    have hrow0 : 2 * x 0 + x 1 ≤ 4 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, witnessMat0, witnessRHS] using hx.1 0
    have hrow1 : x 0 + 2 * x 1 ≤ 4 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, witnessMat0, witnessRHS] using hx.1 1
    match j with | 0 => exact ⟨hx0, by linarith⟩ | 1 => exact ⟨hx1, by linarith⟩
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
    (isClosed_primalFeasibleSet witnessMat0 witnessRHS) hsub

/-- The supremum matrix feasible region `primalFeasibleSet (supremumMatrix witnessFamily) b`
is nonempty. -/
theorem witnessSupremum_nonempty :
    (primalFeasibleSet (supremumMatrix witnessFamily) witnessRHS).Nonempty := by
  rw [supremumMatrix_witnessFamily]; refine ⟨fun _ ↦ 1 / 2, ?_⟩
  rw [mem_primalFeasibleSet_iff]
  exact ⟨fun i ↦ (witness_strict_feasible witnessMat1 (Or.inr rfl) i).le, fun _ ↦ by norm_num⟩

/-- Assumption 4 holds for `witnessObj` with Euclidean Lipschitz constant `L = 2`. -/
theorem witnessObj_isLipschitzConcaveOn : IsLipschitzConcaveOn (2 : ℝ≥0) witnessObj := by
  rw [isLipschitzConcaveOn_iff]
  refine ⟨lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_, convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩
  · rw [Real.dist_eq, dist_eq_norm]
    have h0 : |x.ofLp 0 - y.ofLp 0| ≤ ‖x - y‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0
    have h1 : |x.ofLp 1 - y.ofLp 1| ≤ ‖x - y‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 1
    have hsub : witnessObj x.ofLp - witnessObj y.ofLp =
        (x.ofLp 0 - y.ofLp 0) + (x.ofLp 1 - y.ofLp 1) := by dsimp [witnessObj]; ring
    rw [hsub]
    calc |(x.ofLp 0 - y.ofLp 0) + (x.ofLp 1 - y.ofLp 1)|
      _ ≤ |x.ofLp 0 - y.ofLp 0| + |x.ofLp 1 - y.ofLp 1| := abs_add_le _ _
      _ ≤ ‖x - y‖ + ‖x - y‖ := add_le_add h0 h1
      _ = ((2 : ℝ≥0) : ℝ) * ‖x - y‖ := by norm_num; ring
  · dsimp [witnessObj]
    change a * (x 0 + x 1) + b * (y 0 + y 1) ≤ a * x 0 + b * y 0 + (a * x 1 + b * y 1)
    linarith

/-- Theorem 1 (`algorithm1_privacy`) instantiated on `(witnessFamily, witnessMat0, witnessMat1)`
with `k = 1`, `ε = 1`, and `δ = 1 / 4`. -/
theorem witness_algorithm1_privacy :
    IsApproxIndistinguishable 1 (1 / 4)
      (privatizeMatrixMeasure witnessMat0 (supremumMatrix witnessFamily) 1 1 (1 / 4))
      (privatizeMatrixMeasure witnessMat1 (supremumMatrix witnessFamily) 1 1 (1 / 4)) :=
  algorithm1_privacy witnessFamily witnessMat0_sameZeroSupport
    one_pos one_pos (by norm_num) (by norm_num) witnessMat0_matrixAdjacent

/-- Theorem 2 (`privatizedProblem_feasible_and_attained`) instantiated on `witnessFamily` at
zero noise draw `Z = 0`. -/
theorem witness_privatizedProblem_feasible_and_attained :
    (primalFeasibleSet (perturbMatrix witnessMat0 (supremumMatrix witnessFamily) 1 1 (1 / 4) 0)
      witnessRHS).Nonempty ∧
      ∃ xTilde : Fin 2 → ℝ,
        xTilde ∈ primalOptimalSet
          (perturbMatrix witnessMat0 (supremumMatrix witnessFamily) 1 1 (1 / 4) 0)
          witnessRHS witnessObj ∧
          xTilde ∈ primalFeasibleSet witnessMat0 witnessRHS := by
  have hZ : (0 : Matrix (Fin 2) (Fin 2) ℝ) ∈ noiseSupportBox witnessMat0 1 1 (1 / 4) := by
    rw [mem_noiseSupportBox_iff]; intro i _
    have hs : 0 ≤ rowTruncationRadius 1 1 (1 / 4) (rowNonzeroCount witnessMat0 i) :=
      rowTruncationRadius_nonneg zero_le_one one_pos (by norm_num) _
    exact ⟨neg_nonpos.mpr hs, hs⟩
  exact privatizedProblem_feasible_and_attained witnessFamily_bounded (Or.inl rfl) witnessRHS
    witnessObj_isLipschitzConcaveOn witnessSupremum_nonempty witnessMat0_isCompact 1 1 (1 / 4) hZ

private def witnessOptStar : Fin 2 → ℝ := fun _ ↦ 4 / 3

private lemma witnessOptStar_mem :
    witnessOptStar ∈ primalOptimalSet witnessMat0 witnessRHS witnessObj := by
  rw [mem_primalOptimalSet_iff, isMaximizerOn_iff]
  refine ⟨mem_primalFeasibleSet_iff.mpr ⟨fun i ↦ ?_, fun _ ↦ by norm_num [witnessOptStar]⟩,
    fun y hy ↦ ?_⟩
  · fin_cases i <;>
      norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, witnessMat0, witnessRHS,
        witnessOptStar]
  · rw [mem_primalFeasibleSet_iff] at hy
    have h0 : 2 * y 0 + y 1 ≤ 4 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, witnessMat0, witnessRHS] using hy.1 0
    have h1 : y 0 + 2 * y 1 ≤ 4 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, witnessMat0, witnessRHS] using hy.1 1
    dsimp [witnessObj, witnessOptStar]
    linarith

/-- Explicit optimal selector on `perturbMatrix witnessMat0 (supremumMatrix witnessFamily) 1 1
(1 / 4) Z` for the 2D witness linear program. -/
def witnessSolve (Atilde : Matrix (Fin 2) (Fin 2) ℝ) : Fin 2 → ℝ :=
  fun j ↦ if j = 0 then 4 / (2 * Atilde 0 0 - 1) else (4 * Atilde 0 0 - 4) / (2 * Atilde 0 0 - 1)

private lemma measurable_witnessSolve : Measurable witnessSolve := by
  refine measurable_pi_iff.mpr fun j ↦ ?_
  fin_cases j
  · exact measurable_const.div ((measurable_const.mul Matrix.measurable_apply).sub measurable_const)
  · exact ((measurable_const.mul Matrix.measurable_apply).sub measurable_const).div
      ((measurable_const.mul Matrix.measurable_apply).sub measurable_const)

/-- Theorem 3 (`expected_objective_gap_le_of_slaterMargin`) instantiated on `witnessFamily` with
explicit optimal selector `witnessSolve`, Slater point `(1/2, 1/2)`, and margin `η = 2`. -/
theorem witness_expected_objective_gap_le_of_slaterMargin :
    let xStar : Fin 2 → ℝ := fun _ ↦ 4 / 3
    let xSlater : Fin 2 → ℝ := fun _ ↦ 1 / 2
    ∫ Z, |witnessObj xStar -
        witnessObj (witnessSolve (perturbMatrix witnessMat0 (supremumMatrix witnessFamily) 1 1
          (1 / 4) Z))|
      ∂noiseMatrixMeasure witnessMat0 1 1 (1 / 4) ≤
      (((2 : ℝ≥0) : ℝ) * Real.sqrt (∑ j : Fin 2, (xStar j - xSlater j) ^ 2) / 2) *
        Real.sqrt (∑ j : Fin 2, (xStar j) ^ 2) *
        xiBound witnessMat0 (supremumMatrix witnessFamily) 1 1 (1 / 4) := by
  intro xStar xSlater
  have hxSlater_slack :
      ∀ i : Fin 2, (supremumMatrix witnessFamily *ᵥ xSlater) i + 2 ≤ witnessRHS i := by
    intro i; rw [supremumMatrix_witnessFamily]
    fin_cases i <;>
      norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, witnessMat1, witnessRHS, xSlater]
  have hmeas : Measurable (fun Z : Matrix (Fin 2) (Fin 2) ℝ ↦
      witnessSolve (perturbMatrix witnessMat0 (supremumMatrix witnessFamily) 1 1 (1 / 4) Z)) := by
    refine measurable_witnessSolve.comp ?_
    rw [show perturbMatrix witnessMat0 (supremumMatrix witnessFamily) 1 1 (1 / 4) =
        clampMatrix (fun i j ↦ witnessMat0 i j = 0) (supremumMatrix witnessFamily) ∘
          perturbMatrixRaw witnessMat0 1 1 (1 / 4) from
      funext fun Z ↦ perturbMatrix_eq_clampMatrix _ _ _ _ _ Z]
    refine (measurable_clampMatrix _ _).comp (Measurable.of_eval_matrix _ fun i j ↦ ?_)
    change Measurable fun Z : Matrix (Fin 2) (Fin 2) ℝ ↦
      if witnessMat0 i j = 0 then 0
      else witnessMat0 i j + rowTruncationRadius 1 1 (1 / 4) (rowNonzeroCount witnessMat0 i) + Z i j
    by_cases h0 : witnessMat0 i j = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]; exact measurable_const.add Matrix.measurable_apply
  refine expected_objective_gap_le_of_slaterMargin witnessFamily_bounded (Or.inl rfl)
    witnessObj_isLipschitzConcaveOn witnessOptStar_mem (fun _ ↦ by norm_num [xSlater])
    (by norm_num) hxSlater_slack one_pos one_pos (by norm_num) hmeas fun Z hZ ↦ ?_
  set Atilde := perturbMatrix witnessMat0 (supremumMatrix witnessFamily) 1 1 (1 / 4) Z
  have hle_sup : ∀ i j, witnessMat0 i j ≤ supremumMatrix witnessFamily i j :=
    entry_le_supremumMatrix witnessFamily_bounded (Or.inl rfl)
  have h00_lo : witnessMat0 0 0 ≤ Atilde 0 0 := entry_le_perturbMatrix hle_sup hZ 0 0
  have ha_lo : 2 ≤ Atilde 0 0 := by simpa [witnessMat0] using h00_lo
  have h00_hi : Atilde 0 0 ≤ supremumMatrix witnessFamily 0 0 :=
    perturbMatrix_le_upper hle_sup 1 1 (1 / 4) Z 0 0
  have ha_hi : Atilde 0 0 ≤ 3 := by
    rw [supremumMatrix_witnessFamily] at h00_hi
    simpa [witnessMat1] using h00_hi
  have hAtilde_entry (i j : Fin 2) (hij : (i, j) ≠ (0, 0)) :
      Atilde i j = witnessMat1 i j := by
    have hhi : Atilde i j ≤ supremumMatrix witnessFamily i j :=
      perturbMatrix_le_upper hle_sup 1 1 (1 / 4) Z i j
    have hlo : witnessMat0 i j ≤ Atilde i j := entry_le_perturbMatrix hle_sup hZ i j
    have heq : witnessMat0 i j = witnessMat1 i j := by
      fin_cases i <;> fin_cases j <;> simp [witnessMat0, witnessMat1] at hij ⊢
    rw [supremumMatrix_witnessFamily] at hhi
    rw [heq] at hlo
    exact le_antisymm hhi hlo
  have h01 : Atilde 0 1 = 1 := by simp [hAtilde_entry 0 1 (by decide), witnessMat1]
  have h10 : Atilde 1 0 = 1 := by simp [hAtilde_entry 1 0 (by decide), witnessMat1]
  have h11 : Atilde 1 1 = 2 := by simp [hAtilde_entry 1 1 (by decide), witnessMat1]
  have hden : 0 < 2 * Atilde 0 0 - 1 := by linarith
  rw [mem_primalOptimalSet_iff, isMaximizerOn_iff]
  refine ⟨mem_primalFeasibleSet_iff.mpr ⟨fun i ↦ ?_, fun j ↦ ?_⟩, fun y hy ↦ ?_⟩
  · match i with
    | 0 =>
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, witnessSolve, witnessRHS, h01]
      simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
      rw [show Atilde 0 0 * (4 / (2 * Atilde 0 0 - 1)) +
          1 * ((4 * Atilde 0 0 - 4) / (2 * Atilde 0 0 - 1)) =
            (4 * (2 * Atilde 0 0 - 1)) / (2 * Atilde 0 0 - 1) by ring,
        mul_div_cancel_right₀ _ hden.ne']
    | 1 =>
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, witnessSolve, witnessRHS, h10, h11]
      simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
      rw [show 1 * (4 / (2 * Atilde 0 0 - 1)) +
          2 * ((4 * Atilde 0 0 - 4) / (2 * Atilde 0 0 - 1)) =
            (4 * (2 * Atilde 0 0 - 1)) / (2 * Atilde 0 0 - 1) by ring,
        mul_div_cancel_right₀ _ hden.ne']
  · match j with
    | 0 =>
      simp only [witnessSolve, Fin.isValue, ↓reduceIte]
      exact div_nonneg (by norm_num) hden.le
    | 1 =>
      simp only [witnessSolve, Fin.isValue, one_ne_zero, ↓reduceIte]
      exact div_nonneg (by linarith) hden.le
  · rw [mem_primalFeasibleSet_iff] at hy
    have hr0 : Atilde 0 0 * y 0 + y 1 ≤ 4 := by
      have hi0 := hy.1 0
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h01] at hi0
      simpa [witnessRHS] using hi0
    have hr1 : y 0 + 2 * y 1 ≤ 4 := by
      have hi1 := hy.1 1
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h10, h11] at hi1
      simpa [witnessRHS] using hi1
    have hcomb : (2 * Atilde 0 0 - 1) * (y 0 + y 1) ≤ 4 * Atilde 0 0 := by
      have ha1 : 0 ≤ Atilde 0 0 - 1 := by linarith
      have hmul := mul_le_mul_of_nonneg_left hr1 ha1
      linarith
    have hdiv : y 0 + y 1 ≤ (4 * Atilde 0 0) / (2 * Atilde 0 0 - 1) :=
      (le_div_iff₀ hden).mpr (by linarith [hcomb])
    have hsum :
        witnessObj (witnessSolve Atilde) = (4 * Atilde 0 0) / (2 * Atilde 0 0 - 1) := by
      simp only [witnessObj, witnessSolve, Fin.isValue, ↓reduceIte, one_ne_zero]
      field_simp [hden.ne']; ring
    change y 0 + y 1 ≤ witnessObj (witnessSolve Atilde)
    linarith [hdiv, hsum]

end ConcreteInstantiations

end Papers.arxiv_2409_08364

end
end
