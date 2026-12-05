module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erhan Bayraktar, Ali D. Kara, "Learning
   with Linear Function Approximations in Mean-Field Control", arXiv:2408.00991,
   https://arxiv.org/abs/2408.00991. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_00991.Defs
public import PaperLib.Probability.Coupling.DoeblinMinorization
public import PaperLib.Probability.ProbabilityMassFunction.ProductDistribution

import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Stability Bounds and Counterexamples for Mean-Field Control

Dobrushin contraction bounds, Lipschitz stability of the deterministic mean-field dynamics and
stage cost, and motivating counterexamples from Sections 1.2--1.3, Section 1.6, and Section 4.1
of Erhan Bayraktar and Ali D. Kara, *Learning with Linear Function Approximations in Mean-Field
Control*, `arXiv:2408.00991` (JMLR 26 (2025), 1--38).

## Main declarations

- **Sharpness & Dobrushin contraction**: `counterexample_signed_expectation_tvDist`,
  `pmfTvDist_bind_policyStepKernel_le`, `mfcDobrushinCoeff_le_one_sub_of_minorized`,
  `counterexample_dobrushin_lt_one_sub`.
- **One-step stability**: `pmfTvDist_meanFieldStep_le`, `abs_meanFieldCost_sub_le_of_nonneg`,
  `abs_meanFieldCost_sub_le`.
- **Two-agent coordination counterexample (`\label{counter_ex}`)**: `ex1Cost`, `ex1T`,
  `ex1InitState`, `ex1AsymG1`, `ex1AsymG2`, `ex1AsymTraj`, `ex1AsymStageCost`, `ex1AsymDiscCost`,
  `ex1AsymStageCost_zero`, `ex1AsymStageCost_succ`, `ex1AsymDiscCost_eq`, `ex1SymChain`,
  `ex1ExpectedStageCost`, `ex1SymDiscCost`, `ex1ExpectedStageCost_prodPMF`, `ex1SymDiscCost_gt`.
- **Decentralization counterexample (`\label{dec_counter}`)**: `ex2Cost`, `ex2T`, `ex2Mu0`,
  `ex2Gamma1`, `ex2Gamma2`, `ex2GammaHat`, `ex2G1`, `ex2G2`, `ex2GHat`, `ex2Cost_eq_min`,
  `ex2Cost_isLipschitzCost`, `infPolicyCost_ex2G1_eq_zero`, `infPolicyCost_ex2G2_eq_zero`,
  `toReal_ex2GammaHat_zero`, `mfTraj_ex2GHat_succ`, `infPolicyCost_ex2GHat_eq`,
  `infPolicyCost_ex2GHat_pos`, `ex2_typo_witness`.
- **Failure of value-function Lipschitz continuity**: `ex3T`, `ex3Cost`, `ex3T_isLipschitzKernel`,
  `ex3T_mfcDobrushinCoeff_eq_zero`, `mfTraj_ex3T_apply_zero`, `infPolicyCost_ex3T_eq`,
  `ex3_not_lipschitz_infPolicyCost`.
-/

public section

namespace Papers.arxiv_2408_00991

open ProbabilityTheory Set
open scoped BigOperators ENNReal

section StabilityBounds

/-- Counterexample showing the factor of `2` is sharp for signed observables: on `Fin 2` with
`g 0 = 1`, `g 1 = -1` (`|g| ≤ 1`), `μ = PMF.pure 0`, and `ν = PMF.pure 1`, the expectation
difference equals `2 > 1 = 1 * pmfTvDist μ ν`. -/
theorem counterexample_signed_expectation_tvDist :
    let g : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
    let μ : PMF (Fin 2) := PMF.pure 0
    let ν : PMF (Fin 2) := PMF.pure 1
    (∀ x, |g x| ≤ 1) ∧ pmfTvDist μ ν = 1 ∧
      |∑ x : Fin 2, (μ x).toReal * g x - ∑ x : Fin 2, (ν x).toReal * g x| = 2 ∧
      1 * pmfTvDist μ ν <
        |∑ x : Fin 2, (μ x).toReal * g x - ∑ x : Fin 2, (ν x).toReal * g x| := by
  refine ⟨fun x ↦ by fin_cases x <;> norm_num, ?_, ?_, ?_⟩
  · rw [pmfTvDist_fin_two]; simp
  · simp [Fin.sum_univ_two]; norm_num
  · rw [pmfTvDist_fin_two]; simp [Fin.sum_univ_two]; norm_num

/-- Dobrushin contraction for binding against `policyStepKernel T ν γ`. -/
theorem pmfTvDist_bind_policyStepKernel_le {X U : Type*} [Fintype X]
    (T : X → U → PMF X → PMF X) (μ μ' ν : PMF X) (γ : X → PMF U) :
    pmfTvDist (μ.bind (policyStepKernel T ν γ)) (μ'.bind (policyStepKernel T ν γ)) ≤
      mfcDobrushinCoeff T * pmfTvDist μ μ' :=
  pmfTvDist_bind_right_le μ μ' (policyStepKernel T ν γ) (pmfTvDist_policyStepKernel_le T ν γ)

/-- Minorization bound: if some state `xstar` receives mass at least `α` from every `T x u μ`,
then `mfcDobrushinCoeff T ≤ 1 - α`. -/
theorem mfcDobrushinCoeff_le_one_sub_of_minorized
    {X U : Type*} [Fintype X] [Finite U] [Nonempty U]
    {T : X → U → PMF X → PMF X} {α : ℝ}
    (hmin : ∃ xstar : X, ∀ x u μ, α ≤ (T x u μ xstar).toReal) :
    mfcDobrushinCoeff T ≤ 1 - α := by
  let _ := Fintype.ofFinite U
  obtain ⟨xstar, hxstar⟩ := hmin
  have hne : {d | ∃ (μ : PMF X) (γ : X → PMF U) (x x' : X),
      d = pmfTvDist (policyStepKernel T μ γ x) (policyStepKernel T μ γ x')}.Nonempty :=
    ⟨0, PMF.pure xstar, fun _ ↦ PMF.pure (Classical.arbitrary U), xstar, xstar,
      (pmfTvDist_self _).symm⟩
  rw [mfcDobrushinCoeff_def]
  refine csSup_le hne ?_
  rintro _ ⟨μ, γ, x, x', rfl⟩
  rw [pmfTvDist_eq_one_sub_sum_min]
  have hpt (z : X) : α ≤ (policyStepKernel T μ γ z xstar).toReal := by
    rw [toReal_policyStepKernel_apply]
    exact (by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul] :
      α = ∑ u : U, (γ z u).toReal * α).trans_le
      (Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left (hxstar z u μ) ENNReal.toReal_nonneg)
  have hsum : α ≤ ∑ y : X,
      min (policyStepKernel T μ γ x y).toReal (policyStepKernel T μ γ x' y).toReal :=
    (le_min (hpt x) (hpt x')).trans (Finset.single_le_sum
      (fun _ _ ↦ le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Finset.mem_univ xstar))
  linarith

/-- Counterexample showing that `(T x u μ 0).toReal < 1 - 1 / 2` for all `x, u, μ` does not
imply `mfcDobrushinCoeff T ≤ 1 - 1 / 2`: on `X = Fin 3`, `U = Fin 1`, `0 ↦ δ_1` and
`1, 2 ↦ δ_2` satisfies `(T x u μ 0).toReal = 0 < 1 - 1 / 2` everywhere yet has
`mfcDobrushinCoeff T = 1`. -/
theorem counterexample_dobrushin_lt_one_sub :
    let T : Fin 3 → Fin 1 → PMF (Fin 3) → PMF (Fin 3) :=
      fun x _ _ ↦ if x = 0 then PMF.pure 1 else PMF.pure 2
    (∀ x u μ, (T x u μ 0).toReal < 1 - 1 / 2) ∧ mfcDobrushinCoeff T = 1 := by
  intro T
  refine ⟨fun x u μ ↦ by by_cases hx : x = 0 <;> simp [T, hx] <;> norm_num,
    le_antisymm (mfcDobrushinCoeff_le_one T) ?_⟩
  let μ₀ : PMF (Fin 3) := PMF.pure 0
  let γ₀ : Fin 3 → PMF (Fin 1) := fun _ ↦ PMF.pure 0
  have h1 : pmfTvDist (policyStepKernel T μ₀ γ₀ 0) (policyStepKernel T μ₀ γ₀ 1) = 1 := by
    have hk0 : policyStepKernel T μ₀ γ₀ 0 = PMF.pure 1 := by simp [policyStepKernel_def, γ₀, T]
    have hk1 : policyStepKernel T μ₀ γ₀ 1 = PMF.pure 2 := by simp [policyStepKernel_def, γ₀, T]
    rw [hk0, hk1, pmfTvDist_def, Fin.sum_univ_three]; simp; norm_num
  exact h1 ▸ pmfTvDist_policyStepKernel_le T μ₀ γ₀ 0 1

/-- Lipschitz stability of `meanFieldStep`:
`pmfTvDist (meanFieldStep T μ γ) (meanFieldStep T μ' γ) ≤ (K_f + δ_T) * pmfTvDist μ μ'`. -/
theorem pmfTvDist_meanFieldStep_le {X U : Type*} [Fintype X] [Finite U]
    {T : X → U → PMF X → PMF X} {K_f : ℝ} (hT : IsLipschitzKernel T K_f)
    (μ μ' : PMF X) (γ : X → PMF U) :
    pmfTvDist (meanFieldStep T μ γ) (meanFieldStep T μ' γ) ≤
      (K_f + mfcDobrushinCoeff T) * pmfTvDist μ μ' := by
  let _ := Fintype.ofFinite U
  rw [isLipschitzKernel_iff] at hT
  have hrow (x : X) : pmfTvDist (policyStepKernel T μ γ x) (policyStepKernel T μ' γ x) ≤
      K_f * pmfTvDist μ μ' := by
    rw [policyStepKernel_def, policyStepKernel_def]
    exact (pmfTvDist_bind_left_le (γ x) _ _).trans
      ((Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left (hT x u μ μ')
        ENNReal.toReal_nonneg).trans_eq
        (by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]))
  have h1 : pmfTvDist (μ.bind (policyStepKernel T μ γ)) (μ.bind (policyStepKernel T μ' γ)) ≤
      K_f * pmfTvDist μ μ' := (pmfTvDist_bind_left_le μ _ _).trans
    ((Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hrow x)
      ENNReal.toReal_nonneg).trans_eq (by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]))
  have h2 := pmfTvDist_bind_policyStepKernel_le T μ μ' μ' γ
  have htri := pmfTvDist_triangle (meanFieldStep T μ γ)
    (μ.bind (policyStepKernel T μ' γ)) (meanFieldStep T μ' γ)
  rw [meanFieldStep_def, meanFieldStep_def] at htri ⊢; linarith

/-- Lipschitz stability of `meanFieldCost` for nonnegative bounded costs `0 ≤ c ≤ M_c`:
`|meanFieldCost c μ γ - meanFieldCost c μ' γ| ≤ (M_c + K_c) * pmfTvDist μ μ'`. -/
theorem abs_meanFieldCost_sub_le_of_nonneg {X U : Type*} [Fintype X] [Fintype U]
    {c : X → U → PMF X → ℝ} {K_c M_c : ℝ}
    (hc : IsLipschitzCost c K_c) (hbd : ∀ x u ν, 0 ≤ c x u ν ∧ c x u ν ≤ M_c)
    (μ μ' : PMF X) (γ : X → PMF U) :
    |meanFieldCost c μ γ - meanFieldCost c μ' γ| ≤ (M_c + K_c) * pmfTvDist μ μ' := by
  rw [isLipschitzCost_iff] at hc
  let g : PMF X → X → ℝ := fun ν x ↦ ∑ u : U, (γ x u).toReal * c x u ν
  have hg_bd (x : X) : 0 ≤ g μ x ∧ g μ x ≤ M_c :=
    ⟨Finset.sum_nonneg fun u _ ↦ mul_nonneg ENNReal.toReal_nonneg (hbd x u μ).1,
     (Finset.sum_le_sum fun u _ ↦
        mul_le_mul_of_nonneg_left (hbd x u μ).2 ENNReal.toReal_nonneg).trans_eq
      (by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul])⟩
  have h1 := abs_expectation_sub_le_sup_mul_pmfTvDist_of_nonneg μ μ' hg_bd
  have hpt (x : X) : |g μ x - g μ' x| ≤ K_c * pmfTvDist μ μ' := by
    dsimp only [g]; rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ u : U, |(γ x u).toReal * c x u μ - (γ x u).toReal * c x u μ'|
        ≤ ∑ u : U, (γ x u).toReal * (K_c * pmfTvDist μ μ') := Finset.sum_le_sum fun u _ ↦ by
            rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
            exact mul_le_mul_of_nonneg_left (hc x u μ μ') ENNReal.toReal_nonneg
      _ = K_c * pmfTvDist μ μ' := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  have h2 : |∑ x : X, (μ' x).toReal * g μ x - ∑ x : X, (μ' x).toReal * g μ' x| ≤
      K_c * pmfTvDist μ μ' := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ x : X, |(μ' x).toReal * g μ x - (μ' x).toReal * g μ' x|
        ≤ ∑ x : X, (μ' x).toReal * (K_c * pmfTvDist μ μ') := Finset.sum_le_sum fun x _ ↦ by
            rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
            exact mul_le_mul_of_nonneg_left (hpt x) ENNReal.toReal_nonneg
      _ = K_c * pmfTvDist μ μ' := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  have hsplit : meanFieldCost c μ γ - meanFieldCost c μ' γ =
      (∑ x : X, (μ x).toReal * g μ x - ∑ x : X, (μ' x).toReal * g μ x) +
        (∑ x : X, (μ' x).toReal * g μ x - ∑ x : X, (μ' x).toReal * g μ' x) := by
    simp only [meanFieldCost_def, g]; ring
  rw [hsplit]; exact (abs_add_le _ _).trans (by linarith)

/-- Lipschitz stability of `meanFieldCost` for general bounded costs `|c| ≤ M_c`:
`|meanFieldCost c μ γ - meanFieldCost c μ' γ| ≤ (2 * M_c + K_c) * pmfTvDist μ μ'`. -/
theorem abs_meanFieldCost_sub_le {X U : Type*} [Fintype X] [Fintype U]
    {c : X → U → PMF X → ℝ} {K_c M_c : ℝ}
    (hc : IsLipschitzCost c K_c) (hbd : IsBoundedCost c M_c)
    (μ μ' : PMF X) (γ : X → PMF U) :
    |meanFieldCost c μ γ - meanFieldCost c μ' γ| ≤ (2 * M_c + K_c) * pmfTvDist μ μ' := by
  rw [isLipschitzCost_iff] at hc
  rw [isBoundedCost_iff] at hbd
  let cPos : X → U → PMF X → ℝ := fun x u ν ↦ c x u ν + M_c
  have hcPos : IsLipschitzCost cPos K_c :=
    (isLipschitzCost_iff cPos K_c).mpr fun x u ν ν' ↦ by simpa [cPos] using hc x u ν ν'
  have hbdPos : ∀ x u ν, 0 ≤ cPos x u ν ∧ cPos x u ν ≤ 2 * M_c := fun x u ν ↦ by
    have h := abs_le.mp (hbd x u ν)
    exact ⟨by dsimp only [cPos]; linarith, by dsimp only [cPos]; linarith⟩
  have hshift (ν : PMF X) : meanFieldCost cPos ν γ = meanFieldCost c ν γ + M_c := by
    simp only [meanFieldCost_def, cPos, mul_add, Finset.sum_add_distrib]
    have h1 (x : X) : ∑ u : U, (γ x u).toReal * M_c = M_c := by
      rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    simp_rw [h1, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  have hdiff := abs_meanFieldCost_sub_le_of_nonneg hcPos hbdPos μ μ' γ
  rwa [hshift μ, hshift μ', add_sub_add_right_eq_sub] at hdiff

end StabilityBounds

section Examples

/-! ### Asymmetric Optimal Coordination for Finite `N = 2` -/

/-- Stage-wise cost in the two-agent coordination counterexample: `‖μ - uniformFin2‖_{TV}`. -/
noncomputable def ex1Cost (_ _ : Fin 2) (μ : PMF (Fin 2)) : ℝ := pmfTvDist μ uniformFin2

/-- Deterministic transition kernel `x_{t+1} = u_t` in the two-agent coordination example. -/
noncomputable def ex1T (_ u : Fin 2) (_ : PMF (Fin 2)) : PMF (Fin 2) := PMF.pure u

/-- Initial state `x_0 = (0, 0)` in the two-agent coordination example. -/
def ex1InitState : Fin 2 → Fin 2 := fun _ ↦ 0

/-- First agent's asymmetric optimal deterministic feedback policy. -/
def ex1AsymG1 (x : Fin 2 → Fin 2) : Fin 2 := x 0

/-- Second agent's asymmetric optimal deterministic feedback policy. -/
def ex1AsymG2 (x : Fin 2 → Fin 2) : Fin 2 := if x 0 = 0 then 1 else 0

/-- Deterministic two-agent state trajectory under `(ex1AsymG1, ex1AsymG2)`. -/
def ex1AsymTraj : ℕ → Fin 2 → Fin 2
  | 0 => ex1InitState
  | t + 1 => fun i ↦ if i = 0 then ex1AsymG1 (ex1AsymTraj t) else ex1AsymG2 (ex1AsymTraj t)

/-- Team stage cost along the asymmetric trajectory. -/
noncomputable def ex1AsymStageCost (t : ℕ) : ℝ :=
  pmfTvDist (empiricalPMF (ex1AsymTraj t)) uniformFin2

/-- Infinite-horizon `β`-discounted cost along the asymmetric trajectory. -/
noncomputable def ex1AsymDiscCost (β : ℝ) : ℝ := ∑' t : ℕ, β ^ t * ex1AsymStageCost t

private lemma empiricalPMF_fin2_const (c : Fin 2) :
    empiricalPMF (fun _ : Fin 2 ↦ c) = PMF.pure c := by
  ext a; fin_cases c <;> fin_cases a <;>
    simp [empiricalPMF_apply, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

private lemma empiricalPMF_fin2_spread {x : Fin 2 → Fin 2} (hne : x 0 ≠ x 1) :
    empiricalPMF x = uniformFin2 := by
  ext a; rw [empiricalPMF_apply, uniformFin2_apply]
  have hcard : (Finset.univ.filter fun i : Fin 2 ↦ x i = a).card = 1 := by
    rw [Finset.card_filter, Fin.sum_univ_two]
    rcases Fin.exists_fin_two.mp ⟨x 0, rfl⟩ with h0 | h0 <;>
      rcases Fin.exists_fin_two.mp ⟨x 1, rfl⟩ with h1 | h1
    · exact absurd (h0.trans h1.symm) hne
    · rw [h0, h1]; fin_cases a <;> simp
    · rw [h0, h1]; fin_cases a <;> simp
    · exact absurd (h0.trans h1.symm) hne
  rw [hcard, Nat.cast_one, mul_one]; norm_cast

/-- At `t = 0`, the initial state `(0, 0)` incurs stage cost `1 / 2`. -/
lemma ex1AsymStageCost_zero : ex1AsymStageCost 0 = 1 / 2 := by
  change pmfTvDist (empiricalPMF ex1InitState) uniformFin2 = 1 / 2
  rw [show ex1InitState = fun _ : Fin 2 ↦ (0 : Fin 2) from rfl,
    empiricalPMF_fin2_const 0, pmfTvDist_fin_two]; simp; norm_num

/-- At every `t ≥ 1`, the asymmetric policy gives zero stage cost. -/
lemma ex1AsymStageCost_succ (t : ℕ) : ex1AsymStageCost (t + 1) = 0 := by
  rw [ex1AsymStageCost, empiricalPMF_fin2_spread]
  · exact pmfTvDist_self uniformFin2
  · simp [ex1AsymTraj, ex1AsymG1, ex1AsymG2]; split_ifs with h <;> simp [h]

/-- The asymmetric policy achieves total discounted cost `1 / 2` for every `β`. -/
theorem ex1AsymDiscCost_eq (β : ℝ) : ex1AsymDiscCost β = 1 / 2 := by
  rw [ex1AsymDiscCost, tsum_eq_single 0]
  · rw [pow_zero, one_mul, ex1AsymStageCost_zero]
  · rintro (_ | t) ht
    · exact absurd rfl ht
    · rw [ex1AsymStageCost_succ, mul_zero]

/-- Two-agent Markov chain induced by a symmetric randomized Markov policy `g` from `(0, 0)`. -/
noncomputable def ex1SymChain (g : Fin 2 → Fin 2 → PMF (Fin 2)) : ℕ → PMF (Fin 2 → Fin 2)
  | 0 => PMF.pure ex1InitState
  | t + 1 => (ex1SymChain g t).bind fun x ↦ prodPMF (fun _ : Fin 2 ↦ g (x 0) (x 1))

/-- Expected team stage cost under a distribution `ρ` over two-agent joint states. -/
noncomputable def ex1ExpectedStageCost (ρ : PMF (Fin 2 → Fin 2)) : ℝ :=
  ∑ x : Fin 2 → Fin 2, (ρ x).toReal * pmfTvDist (empiricalPMF x) uniformFin2

/-- Infinite-horizon `β`-discounted expected cost of a symmetric randomized Markov policy `g`. -/
noncomputable def ex1SymDiscCost (g : Fin 2 → Fin 2 → PMF (Fin 2)) (β : ℝ) : ℝ :=
  ∑' t : ℕ, β ^ t * ex1ExpectedStageCost (ex1SymChain g t)

/-- At `q × q`, the expected team stage cost equals `1 / 4 + ((q 0).toReal - 1 / 2) ^ 2`. -/
theorem ex1ExpectedStageCost_prodPMF (q : PMF (Fin 2)) :
    ex1ExpectedStageCost (prodPMF (fun _ : Fin 2 ↦ q)) = 1 / 4 + ((q 0).toReal - 1 / 2) ^ 2 := by
  have hq1 : (q 1).toReal = 1 - (q 0).toReal := by
    have hsum := PMF.sum_toReal_eq_one q; rw [Fin.sum_univ_two] at hsum; linarith
  have h00 : pmfTvDist (empiricalPMF ![0, 0]) uniformFin2 = 1 / 2 := by
    rw [show (![0, 0] : Fin 2 → Fin 2) = fun _ ↦ 0 by ext i; fin_cases i <;> rfl,
      empiricalPMF_fin2_const 0, pmfTvDist_fin_two]; simp; norm_num
  have h11 : pmfTvDist (empiricalPMF ![1, 1]) uniformFin2 = 1 / 2 := by
    rw [show (![1, 1] : Fin 2 → Fin 2) = fun _ ↦ 1 by ext i; fin_cases i <;> rfl,
      empiricalPMF_fin2_const 1, pmfTvDist_fin_two]; simp
  have h01 : pmfTvDist (empiricalPMF ![0, 1]) uniformFin2 = 0 := by
    rw [empiricalPMF_fin2_spread (by decide), pmfTvDist_self]
  have h10 : pmfTvDist (empiricalPMF ![1, 0]) uniformFin2 = 0 := by
    rw [empiricalPMF_fin2_spread (by decide), pmfTvDist_self]
  let e : (Fin 2 × Fin 2) ≃ (Fin 2 → Fin 2) :=
    { toFun := fun a ↦ ![a.1, a.2], invFun := fun f ↦ (f 0, f 1),
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun f ↦ by ext i; fin_cases i <;> rfl }
  rw [ex1ExpectedStageCost, ← e.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [e, Equiv.coe_fn_mk, h00, h01, h10, h11, mul_zero, add_zero, zero_add,
    toReal_prodPMF_apply, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hq1]
  ring

/-- Any symmetric randomized Markov policy `g` incurs expected stage cost `≥ 1 / 4` at `t = 1`,
and strictly worse discounted cost than `1 / 2` for every `0 < β < 1`. -/
theorem ex1SymDiscCost_gt (g : Fin 2 → Fin 2 → PMF (Fin 2)) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) :
    1 / 4 ≤ ex1ExpectedStageCost (ex1SymChain g 1) ∧
      1 / 2 + β * (1 / 4) ≤ ex1SymDiscCost g β ∧ (0 < β → 1 / 2 < ex1SymDiscCost g β) := by
  have h0 : ex1ExpectedStageCost (ex1SymChain g 0) = 1 / 2 := by
    rw [ex1SymChain, ex1ExpectedStageCost, Finset.sum_eq_single ex1InitState
      (fun x _ hx ↦ by simp [PMF.pure_apply_of_ne _ _ hx])
      (fun hx ↦ absurd (Finset.mem_univ ex1InitState) hx)]
    simpa [ex1AsymStageCost, ex1AsymTraj] using ex1AsymStageCost_zero
  have h1_eq :
      ex1ExpectedStageCost (ex1SymChain g 1) = 1 / 4 + ((g 0 0 0).toReal - 1 / 2) ^ 2 := by
    rw [show ex1SymChain g 1 = prodPMF (fun _ : Fin 2 ↦ g 0 0) by
      simp [ex1SymChain, ex1InitState], ex1ExpectedStageCost_prodPMF]
  have h1_ge : 1 / 4 ≤ ex1ExpectedStageCost (ex1SymChain g 1) := by
    rw [h1_eq]; linarith [sq_nonneg ((g 0 0 0).toReal - 1 / 2)]
  have hbd (t : ℕ) : 0 ≤ ex1ExpectedStageCost (ex1SymChain g t) ∧
      ex1ExpectedStageCost (ex1SymChain g t) ≤ 1 :=
    ⟨Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (pmfTvDist_nonneg _ _),
     (Finset.sum_le_sum fun _ _ ↦ mul_le_mul_of_nonneg_left (pmfTvDist_le_one _ _)
        ENNReal.toReal_nonneg).trans_eq
        (by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul])⟩
  have hsum : Summable (fun t : ℕ ↦ β ^ t * ex1ExpectedStageCost (ex1SymChain g t)) :=
    ((summable_geometric_of_lt_one hβ0 hβ1).mul_right 1).of_norm_bounded fun t ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ0 t), abs_of_nonneg (hbd t).1]
      exact mul_le_mul_of_nonneg_left (hbd t).2 (pow_nonneg hβ0 t)
  have hsplit := hsum.sum_add_tsum_nat_add 2
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hsplit
  have htail : 0 ≤ ∑' k : ℕ, β ^ (k + 2) * ex1ExpectedStageCost (ex1SymChain g (k + 2)) :=
    tsum_nonneg fun _ ↦ mul_nonneg (pow_nonneg hβ0 _) (hbd _).1
  have hdisc : 1 / 2 + β * (1 / 4) ≤ ex1SymDiscCost g β := by
    rw [ex1SymDiscCost, ← hsplit, pow_zero, one_mul, pow_one, h0]
    linarith [mul_le_mul_of_nonneg_left h1_ge hβ0]
  exact ⟨h1_ge, hdisc, fun hβpos ↦ by linarith⟩

/-! ### Limitations of Full Decentralization -/

/-- Piecewise stage-wise cost in the decentralization counterexample. -/
noncomputable def ex2Cost (_ _ : Fin 2) (μ : PMF (Fin 2)) : ℝ :=
  if (μ 0).toReal ≤ 3 / 4 then pmfTvDist μ uniformFin2 else pmfTvDist μ (PMF.pure 0)

/-- Deterministic dynamics `x_{t+1} = u_t` in the decentralization counterexample. -/
noncomputable def ex2T (_ u : Fin 2) (_ : PMF (Fin 2)) : PMF (Fin 2) := PMF.pure u

/-- Initial distribution `μ_0 = (1 / 2, 1 / 2)` in the decentralization counterexample. -/
noncomputable def ex2Mu0 : PMF (Fin 2) := uniformFin2

/-- First optimal agent policy `γ_1(· | x) = (1 / 2, 1 / 2)`. -/
noncomputable def ex2Gamma1 (_ : Fin 2) : PMF (Fin 2) := uniformFin2

/-- Second optimal agent policy `γ_2(· | x) = δ_0`. -/
noncomputable def ex2Gamma2 (_ : Fin 2) : PMF (Fin 2) := PMF.pure 0

/-- Uncoordinated 50/50 mixture policy `γ̂ = (1 / 2) γ_1 + (1 / 2) γ_2`. -/
noncomputable def ex2GammaHat (_ : Fin 2) : PMF (Fin 2) :=
  uniformFin2.bind fun i ↦ if i = 0 then uniformFin2 else PMF.pure 0

/-- Stationary policy lifting `ex2Gamma1`. -/
noncomputable def ex2G1 (_ : PMF (Fin 2)) : Fin 2 → PMF (Fin 2) := ex2Gamma1

/-- Stationary policy lifting `ex2Gamma2`. -/
noncomputable def ex2G2 (_ : PMF (Fin 2)) : Fin 2 → PMF (Fin 2) := ex2Gamma2

/-- Stationary policy lifting `ex2GammaHat`. -/
noncomputable def ex2GHat (_ : PMF (Fin 2)) : Fin 2 → PMF (Fin 2) := ex2GammaHat

/-- On `Fin 2`, `ex2Cost` equals `min (pmfTvDist μ uniformFin2) (pmfTvDist μ (PMF.pure 0))`. -/
lemma ex2Cost_eq_min (x u : Fin 2) (μ : PMF (Fin 2)) :
    ex2Cost x u μ = min (pmfTvDist μ uniformFin2) (pmfTvDist μ (PMF.pure 0)) := by
  have h1 : pmfTvDist μ uniformFin2 = |(μ 0).toReal - 1 / 2| := by
    rw [pmfTvDist_fin_two, toReal_uniformFin2_apply]
  have h2 : pmfTvDist μ (PMF.pure 0) = 1 - (μ 0).toReal := by
    rw [pmfTvDist_fin_two]; simp only [PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one]
    have hle1 : (μ 0).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (μ.coe_le_one 0)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle1)]
  have h0 : 0 ≤ (μ 0).toReal := ENNReal.toReal_nonneg
  rw [ex2Cost, h1, h2]
  split_ifs with hle
  · rw [min_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)]
  · push Not at hle; rw [min_eq_right]; rw [abs_of_nonneg (by linarith)]; linarith

/-- The piecewise cost `ex2Cost` satisfies the Lipschitz assumption with `K_c = 1`. -/
theorem ex2Cost_isLipschitzCost : IsLipschitzCost ex2Cost 1 := by
  rw [isLipschitzCost_iff]
  intro x u μ μ'
  rw [ex2Cost_eq_min, ex2Cost_eq_min, one_mul]
  have htri (ν : PMF (Fin 2)) : |pmfTvDist μ ν - pmfTvDist μ' ν| ≤ pmfTvDist μ μ' :=
    abs_sub_le_iff.mpr ⟨by linarith [pmfTvDist_triangle μ μ' ν],
      by linarith [pmfTvDist_triangle μ' μ ν, pmfTvDist_comm μ μ']⟩
  have ha := abs_le.mp (htri uniformFin2)
  have hb := abs_le.mp (htri (PMF.pure 0))
  refine abs_le.mpr ⟨?_, ?_⟩
  · have h1 : pmfTvDist μ' uniformFin2 - pmfTvDist μ μ' ≤ pmfTvDist μ uniformFin2 := by
      linarith [ha.1]
    have h2 : pmfTvDist μ' (PMF.pure 0) - pmfTvDist μ μ' ≤ pmfTvDist μ (PMF.pure 0) := by
      linarith [hb.1]
    have h := (min_sub_sub_right (pmfTvDist μ' uniformFin2) (pmfTvDist μ' (PMF.pure 0))
      (pmfTvDist μ μ')).symm.trans_le (min_le_min h1 h2)
    linarith
  · have h1 : pmfTvDist μ uniformFin2 ≤ pmfTvDist μ' uniformFin2 + pmfTvDist μ μ' := by
      linarith [ha.2]
    have h2 : pmfTvDist μ (PMF.pure 0) ≤ pmfTvDist μ' (PMF.pure 0) + pmfTvDist μ μ' := by
      linarith [hb.2]
    have h := (min_le_min h1 h2).trans_eq (min_add_add_right _ _ _)
    linarith

private lemma meanFieldStep_ex2T_const (μ q : PMF (Fin 2)) :
    meanFieldStep ex2T μ (fun _ ↦ q) = q := by
  have hk : policyStepKernel ex2T μ (fun _ ↦ q) = fun _ ↦ q := by
    ext x y; simp [policyStepKernel_def, ex2T]
  rw [meanFieldStep_def, hk, PMF.bind_const]

private lemma ex2Cost_uniformFin2 (x u : Fin 2) : ex2Cost x u uniformFin2 = 0 := by
  rw [ex2Cost, toReal_uniformFin2_apply]
  split_ifs with h
  · exact pmfTvDist_self _
  · norm_num at h

/-- Coordinated application of `ex2G1` achieves infinite-horizon cost `0`. -/
theorem infPolicyCost_ex2G1_eq_zero (β : ℝ) : infPolicyCost ex2T ex2Cost β ex2Mu0 ex2G1 = 0 := by
  have htraj (t : ℕ) : mfTraj ex2T ex2G1 ex2Mu0 t = uniformFin2 := by
    induction t with
    | zero => rw [mfTraj_zero, ex2Mu0]
    | succ _ _ => rw [mfTraj_succ]; exact meanFieldStep_ex2T_const _ _
  simp [infPolicyCost_def, htraj, meanFieldCost_def, ex2Cost_uniformFin2]

/-- Coordinated application of `ex2G2` achieves infinite-horizon cost `0`. -/
theorem infPolicyCost_ex2G2_eq_zero (β : ℝ) : infPolicyCost ex2T ex2Cost β ex2Mu0 ex2G2 = 0 := by
  have hcost (t : ℕ) : meanFieldCost ex2Cost (mfTraj ex2T ex2G2 ex2Mu0 t)
      (ex2G2 (mfTraj ex2T ex2G2 ex2Mu0 t)) = 0 := by
    cases t with
    | zero => simp [ex2Mu0, meanFieldCost_def, ex2Cost_uniformFin2]
    | succ t =>
      have htraj : mfTraj ex2T ex2G2 ex2Mu0 (t + 1) = PMF.pure 0 := by
        rw [mfTraj_succ]; exact meanFieldStep_ex2T_const _ _
      have hpt (x u : Fin 2) : ex2Cost x u (PMF.pure 0) = 0 := by
        rw [ex2Cost]; simp only [PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one]
        split_ifs with h <;> [norm_num at h; exact pmfTvDist_self _]
      rw [htraj, meanFieldCost_def]; simp [hpt]
  simp [infPolicyCost_def, hcost]

/-- Mass placed on state `0` by the uncoordinated mixture policy `ex2GammaHat`. -/
@[simp] lemma toReal_ex2GammaHat_zero (x : Fin 2) : (ex2GammaHat x 0).toReal = 3 / 4 := by
  rw [ex2GammaHat, PMF.bind_apply, tsum_fintype, Fin.sum_univ_two]
  simp only [Fin.isValue, uniformFin2_apply, ↓reduceIte, Fin.one_eq_zero_iff]
  split_ifs with h
  · exact absurd h (by decide)
  · rw [PMF.pure_apply_self, mul_one,
      ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) (by simp)) (by simp), ENNReal.toReal_mul]
    norm_num

/-- Under `ex2GHat`, the mean-field distribution for every `t ≥ 1` equals `ex2GammaHat 0`. -/
lemma mfTraj_ex2GHat_succ (t : ℕ) :
    mfTraj ex2T ex2GHat ex2Mu0 (t + 1) = ex2GammaHat 0 := by
  rw [mfTraj_succ]; exact meanFieldStep_ex2T_const _ (ex2GammaHat 0)

/-- The uncoordinated mixture policy `ex2GHat` incurs exact discounted cost `β / (4 * (1 - β))`
for `0 ≤ β < 1`, which is strictly positive when `0 < β < 1`. -/
theorem infPolicyCost_ex2GHat_eq {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    infPolicyCost ex2T ex2Cost β ex2Mu0 ex2GHat = β / (4 * (1 - β)) := by
  have hcost0 : meanFieldCost ex2Cost (mfTraj ex2T ex2GHat ex2Mu0 0)
      (ex2GHat (mfTraj ex2T ex2GHat ex2Mu0 0)) = 0 := by
    simp [ex2Mu0, meanFieldCost_def, ex2Cost_uniformFin2]
  have hcost_succ (t : ℕ) : meanFieldCost ex2Cost (mfTraj ex2T ex2GHat ex2Mu0 (t + 1))
      (ex2GHat (mfTraj ex2T ex2GHat ex2Mu0 (t + 1))) = 1 / 4 := by
    have hpt (x u : Fin 2) : ex2Cost x u (ex2GammaHat 0) = 1 / 4 := by
      rw [ex2Cost, toReal_ex2GammaHat_zero]; split_ifs with h
      · rw [pmfTvDist_fin_two, toReal_ex2GammaHat_zero, toReal_uniformFin2_apply]; norm_num
      · norm_num at h
    have hin (x : Fin 2) :
        ∑ u : Fin 2, (ex2GammaHat x u).toReal * ex2Cost x u (ex2GammaHat 0) = 1 / 4 := by
      simp_rw [hpt]; rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    rw [mfTraj_ex2GHat_succ, meanFieldCost_def]
    change ∑ x : Fin 2, (ex2GammaHat 0 x).toReal *
      ∑ u : Fin 2, (ex2GammaHat x u).toReal * ex2Cost x u (ex2GammaHat 0) = 1 / 4
    simp_rw [hin, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  have hsum : Summable (fun t : ℕ ↦
      β ^ t * meanFieldCost ex2Cost (mfTraj ex2T ex2GHat ex2Mu0 t)
        (ex2GHat (mfTraj ex2T ex2GHat ex2Mu0 t))) :=
    ((summable_geometric_of_lt_one hβ0 hβ1).mul_right 1).of_norm_bounded fun t ↦ by
      cases t with
      | zero => rw [hcost0]; norm_num
      | succ t =>
        rw [hcost_succ, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ0 _), mul_one]
        exact mul_le_of_le_one_right (pow_nonneg hβ0 _) (by norm_num)
  rw [infPolicyCost_def, ← hsum.sum_add_tsum_nat_add 1, Finset.sum_range_one, pow_zero, one_mul,
    hcost0, zero_add]
  simp_rw [hcost_succ, pow_succ', mul_assoc]
  rw [tsum_mul_left, tsum_mul_right, tsum_geometric_of_lt_one hβ0 hβ1]
  field_simp [(sub_pos.mpr hβ1).ne']

/-- Positivity of `infPolicyCost` under `ex2GHat` for `0 < β < 1`. -/
theorem infPolicyCost_ex2GHat_pos {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    0 < infPolicyCost ex2T ex2Cost β ex2Mu0 ex2GHat := by
  rw [infPolicyCost_ex2GHat_eq hβ0.le hβ1]
  exact div_pos hβ0 (mul_pos (by norm_num) (sub_pos.mpr hβ1))

/-- Numerical check at `β = 1 / 2` distinguishing `β / (4 * (1 - β))` from `β / (1 - 4 * β)`. -/
theorem ex2_typo_witness :
    infPolicyCost ex2T ex2Cost (1 / 2) ex2Mu0 ex2GHat = 1 / 4 ∧
      (1 / 4 : ℝ) ≠ (1 / 2) / (1 - 4 * (1 / 2)) :=
  ⟨by rw [infPolicyCost_ex2GHat_eq (by norm_num) (by norm_num)]; norm_num, by norm_num⟩

/-! ### Failure of Value-Function Lipschitz Continuity When `β K ≥ 1` -/

/-- State-independent quadratic transition kernel `T(0 | x, u, μ) = (μ 0)^2` on `Fin 2`. -/
noncomputable def ex3T (_ : Fin 2) (_ : Unit) (μ : PMF (Fin 2)) : PMF (Fin 2) :=
  bernoulliPMF ((μ 0).toReal ^ 2)

/-- Linear stage cost `c(x, u, μ) = (μ 0).toReal` on `Fin 2`. -/
noncomputable def ex3Cost (_ : Fin 2) (_ : Unit) (μ : PMF (Fin 2)) : ℝ := (μ 0).toReal

/-- `ex3T` satisfies the Lipschitz kernel bound with `K_f = 2`. -/
theorem ex3T_isLipschitzKernel : IsLipschitzKernel ex3T 2 := by
  rw [isLipschitzKernel_iff]
  intro x u μ μ'
  have hbd (ν : PMF (Fin 2)) : 0 ≤ (ν 0).toReal ∧ (ν 0).toReal ≤ 1 :=
    ⟨ENNReal.toReal_nonneg,
      by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (ν.coe_le_one 0)⟩
  rw [ex3T, ex3T, pmfTvDist_fin_two, toReal_bernoulliPMF_zero (sq_nonneg _)
      (by nlinarith [(hbd μ).1, (hbd μ).2]),
    toReal_bernoulliPMF_zero (sq_nonneg _) (by nlinarith [(hbd μ').1, (hbd μ').2]),
    pmfTvDist_fin_two]
  have hfac : (μ 0).toReal ^ 2 - (μ' 0).toReal ^ 2 =
      ((μ 0).toReal + (μ' 0).toReal) * ((μ 0).toReal - (μ' 0).toReal) := by ring
  rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (hbd μ).1 (hbd μ').1)]
  exact mul_le_mul_of_nonneg_right (by linarith [(hbd μ).2, (hbd μ').2]) (abs_nonneg _)

/-- Since `ex3T` is independent of `x, u`, its Dobrushin coefficient vanishes (`δ_T = 0`). -/
theorem ex3T_mfcDobrushinCoeff_eq_zero : mfcDobrushinCoeff ex3T = 0 := by
  refine le_antisymm ?_ (mfcDobrushinCoeff_nonneg ex3T)
  have hne : {d | ∃ (μ : PMF (Fin 2)) (γ : Fin 2 → PMF Unit) (x x' : Fin 2),
      d = pmfTvDist (policyStepKernel ex3T μ γ x) (policyStepKernel ex3T μ γ x')}.Nonempty :=
    ⟨0, bernoulliPMF 0, fun _ ↦ PMF.pure (), 0, 0, (pmfTvDist_self _).symm⟩
  rw [mfcDobrushinCoeff_def]
  refine csSup_le hne ?_
  rintro _ ⟨μ, γ, x, x', rfl⟩
  have hconst (z : Fin 2) : policyStepKernel ex3T μ γ z = bernoulliPMF ((μ 0).toReal ^ 2) := by
    rw [policyStepKernel_def]
    exact (γ z).bind_const (bernoulliPMF ((μ 0).toReal ^ 2))
  rw [hconst x, hconst x', pmfTvDist_self]

/-- Along any policy `g` from `bernoulliPMF a` (`a ∈ [0, 1]`), state-`0` mass at `t` is
`a ^ (2 ^ t)`. -/
theorem mfTraj_ex3T_apply_zero (g : PMF (Fin 2) → Fin 2 → PMF Unit) {a : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (t : ℕ) :
    (mfTraj ex3T g (bernoulliPMF a) t 0).toReal = a ^ (2 ^ t) := by
  induction t with
  | zero => simp [ha0, ha1]
  | succ t ih =>
    have hstep (μ : PMF (Fin 2)) (γ : Fin 2 → PMF Unit) :
        meanFieldStep ex3T μ γ = bernoulliPMF ((μ 0).toReal ^ 2) := by
      have hk : policyStepKernel ex3T μ γ = fun _ ↦ bernoulliPMF ((μ 0).toReal ^ 2) := by
        ext x y; rw [policyStepKernel_def]
        exact congrArg (fun p : PMF (Fin 2) ↦ p y)
          ((γ x).bind_const (bernoulliPMF ((μ 0).toReal ^ 2)))
      rw [meanFieldStep_def, hk, PMF.bind_const]
    have hpow0 : 0 ≤ a ^ (2 ^ t) := pow_nonneg ha0 _
    have hpow1 : a ^ (2 ^ t) ≤ 1 := pow_le_one₀ ha0 ha1
    rw [mfTraj_succ, hstep, ih, toReal_bernoulliPMF_zero (sq_nonneg _) (by nlinarith),
      ← pow_mul, pow_succ]

/-- Explicit series formula `∑' t, β ^ t * a ^ (2 ^ t)` for `infPolicyCost` of the quadratic
kernel model. -/
theorem infPolicyCost_ex3T_eq (g : PMF (Fin 2) → Fin 2 → PMF Unit) (β : ℝ) {a : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    infPolicyCost ex3T ex3Cost β (bernoulliPMF a) g = ∑' t : ℕ, β ^ t * a ^ (2 ^ t) := by
  rw [infPolicyCost_def]; refine tsum_congr fun t ↦ ?_
  have hin (x : Fin 2) : ∑ u : Unit, (g (mfTraj ex3T g (bernoulliPMF a) t) x u).toReal *
      ex3Cost x u (mfTraj ex3T g (bernoulliPMF a) t) = a ^ (2 ^ t) := by
    simp_rw [ex3Cost, mfTraj_ex3T_apply_zero g ha0 ha1 t, ← Finset.sum_mul, PMF.sum_toReal_eq_one,
      one_mul]
  rw [meanFieldCost_def]; simp_rw [hin, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

/-- When `1 / 2 ≤ β < 1` (`β * (K_f + δ_T) ≥ 1`), `a ↦ infPolicyCost ... (bernoulliPMF a)`
is not Lipschitz continuous on `[0, 1]`. -/
theorem ex3_not_lipschitz_infPolicyCost (g : PMF (Fin 2) → Fin 2 → PMF Unit)
    {β : ℝ} (hβ0 : 1 / 2 ≤ β) (hβ1 : β < 1) :
    ¬ ∃ L : ℝ, ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1,
      |infPolicyCost ex3T ex3Cost β (bernoulliPMF a) g -
        infPolicyCost ex3T ex3Cost β (bernoulliPMF b) g| ≤ L * |a - b| := by
  rintro ⟨L, hL⟩
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * L)
  let δ : ℝ := 1 / (2 * (2 ^ M : ℝ))
  have h2M_pos : (0 : ℝ) < (2 ^ M : ℝ) := by positivity
  have h2M_ge1 : (1 : ℝ) ≤ (2 ^ M : ℝ) := by exact_mod_cast Nat.one_le_two_pow
  have hδpos : 0 < δ := by positivity
  have hδle : δ ≤ 1 / 2 := by
    dsimp only [δ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  let a : ℝ := 1 - δ
  have ha0 : 0 ≤ a := by dsimp only [a]; linarith
  have ha1 : a ≤ 1 := by dsimp only [a]; linarith
  have hbern : 1 / 2 ≤ a ^ (2 ^ M) := by
    have h := one_add_mul_le_pow (a := -δ) (by linarith) (2 ^ M)
    have hrhs : 1 + ((2 ^ M : ℕ) : ℝ) * (-δ) = 1 / 2 := by
      dsimp only [δ]; push_cast; field_simp [h2M_pos.ne']; ring
    have hlhs : 1 + (-δ) = a := by dsimp only [a]; ring
    rw [hrhs, hlhs] at h; exact h
  have hβ_nonneg : 0 ≤ β := by linarith
  have hsum1 : Summable (fun t : ℕ ↦ β ^ t * (1 : ℝ) ^ (2 ^ t)) := by
    simpa using summable_geometric_of_lt_one hβ_nonneg hβ1
  have hsum_a : Summable (fun t : ℕ ↦ β ^ t * a ^ (2 ^ t)) :=
    (summable_geometric_of_lt_one hβ_nonneg hβ1).of_norm_bounded fun t ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ_nonneg t),
        abs_of_nonneg (pow_nonneg ha0 _)]
      exact mul_le_of_le_one_right (pow_nonneg hβ_nonneg t) (pow_le_one₀ ha0 ha1)
  have hterm_ge {t : ℕ} (ht : t < M) : δ / 2 ≤ β ^ t * (1 - a ^ (2 ^ t)) := by
    have ha_sum : ((2 ^ t : ℕ) : ℝ) * (1 / 2) ≤ ∑ k ∈ Finset.range (2 ^ t), a ^ k :=
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] :
        ((2 ^ t : ℕ) : ℝ) * (1 / 2) = ∑ _k ∈ Finset.range (2 ^ t), (1 / 2 : ℝ)).trans_le
        (Finset.sum_le_sum fun k hk ↦ hbern.trans (pow_le_pow_of_le_one ha0 ha1
          ((Finset.mem_range.mp hk).trans (Nat.pow_lt_pow_right (by norm_num) ht)).le))
    have hprod : ((2 ^ t : ℕ) : ℝ) * (δ / 2) ≤ 1 - a ^ (2 ^ t) := by
      rw [← geom_sum_mul_neg a (2 ^ t), show (1 - a : ℝ) = δ by dsimp only [a]; ring]
      linarith [mul_le_mul_of_nonneg_right ha_sum hδpos.le]
    have hcancel : (1 / 2 : ℝ) ^ t * (((2 ^ t : ℕ) : ℝ) * (δ / 2)) = δ / 2 := by
      push_cast; rw [← mul_assoc, one_div, inv_pow, inv_mul_cancel₀ (by positivity), one_mul]
    calc δ / 2 = (1 / 2 : ℝ) ^ t * (((2 ^ t : ℕ) : ℝ) * (δ / 2)) := hcancel.symm
      _ ≤ β ^ t * (((2 ^ t : ℕ) : ℝ) * (δ / 2)) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hβ0 t) (by positivity)
      _ ≤ β ^ t * (1 - a ^ (2 ^ t)) := mul_le_mul_of_nonneg_left hprod (pow_nonneg hβ_nonneg t)
  have hdiff_ge : (M : ℝ) * (δ / 2) ≤
      infPolicyCost ex3T ex3Cost β (bernoulliPMF 1) g -
        infPolicyCost ex3T ex3Cost β (bernoulliPMF a) g := by
    rw [infPolicyCost_ex3T_eq g β zero_le_one le_rfl,
      infPolicyCost_ex3T_eq g β ha0 ha1, ← hsum1.tsum_sub hsum_a]
    have hsub_eq (t : ℕ) : β ^ t * (1 : ℝ) ^ (2 ^ t) - β ^ t * a ^ (2 ^ t) =
        β ^ t * (1 - a ^ (2 ^ t)) := by rw [one_pow, mul_one, mul_sub, mul_one]
    simp_rw [hsub_eq]
    have hsum_diff : Summable (fun t : ℕ ↦ β ^ t * (1 - a ^ (2 ^ t))) := by
      simpa only [hsub_eq] using hsum1.sub hsum_a
    calc (M : ℝ) * (δ / 2) = ∑ _t ∈ Finset.range M, (δ / 2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ t ∈ Finset.range M, β ^ t * (1 - a ^ (2 ^ t)) :=
          Finset.sum_le_sum fun t ht ↦ hterm_ge (Finset.mem_range.mp ht)
      _ ≤ ∑' t : ℕ, β ^ t * (1 - a ^ (2 ^ t)) :=
          hsum_diff.sum_le_tsum (Finset.range M) fun t _ ↦
            mul_nonneg (pow_nonneg hβ_nonneg t) (sub_nonneg.mpr (pow_le_one₀ ha0 ha1))
  have habs1a : |1 - a| = δ := by
    rw [show (1 - a : ℝ) = δ by dsimp only [a]; ring, abs_of_pos hδpos]
  have hle_L : (M : ℝ) * (δ / 2) ≤ L * δ := hdiff_ge.trans
    ((le_abs_self _).trans ((hL 1 ⟨zero_le_one, le_rfl⟩ a ⟨ha0, ha1⟩).trans_eq (by rw [habs1a])))
  nlinarith

end Examples

end Papers.arxiv_2408_00991

end
