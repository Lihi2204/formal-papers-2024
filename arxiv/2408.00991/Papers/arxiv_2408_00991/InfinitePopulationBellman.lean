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

public import Papers.arxiv_2408_00991.BasicStabilityAndExamples

import PaperLib.Probability.ProbabilityMassFunction.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Infinite-Population Bellman Theory, Regularity, and Optimal Stationary Policies

Dynamic programming equations, automatic stage-cost boundedness, uniform model-mismatch bounds,
value-function equicontinuity and Lipschitz regularity, and existence of optimal stationary
policies for infinite-population mean-field control from Sections 1.5 and 4.1 of Erhan Bayraktar
and Ali D. Kara, *Learning with Linear Function Approximations in Mean-Field Control*,
`arXiv:2408.00991` (JMLR 26 (2025), 1--38).

## Main declarations

- **Boundedness & mismatch**: `lipschitzCostBound`, `IsLipschitzCost.exists_isBoundedCost`,
  `IsModelMismatch`, `abs_meanFieldCost_sub_meanFieldCost_le`,
  `pmfTvDist_meanFieldStep_meanFieldStep_le`, `shift_cost_nonneg_hypotheses`.
- **Bellman equations**: `infPolicyCost_bellman`, `consPolicy`, `infOpenCost_bellman`,
  `infOptCost_bellman`, `infPolicyCost_eq_infOptCost_of_bellman`.
- **Regularity & optimal stationary policies**: `pmfTvDist_mfTrajOpen_le`,
  `abs_infOptCost_sub_le_of_nonneg`, `abs_infOptCost_sub_le`,
  `exists_delta_abs_infOpenCost_sub_lt`, `exists_delta_abs_infOptCost_sub_lt`,
  `uniformContinuous_infOptCost_pmfTvDist`, `counterexample_signed_infOptCost_lipschitz`,
  `exists_optimal_stationary_policy`, `infOptStationaryCost_eq_infOptCost`.

## Formalization notes

Signed costs `|c| ≤ M_c` require Lipschitz factor `2 * M_c + K_c` rather than `M_c + K_c`
(`counterexample_signed_infOptCost_lipschitz`).
-/

public section

namespace Papers.arxiv_2408_00991

open ProbabilityTheory Set
open scoped BigOperators ENNReal

section AutomaticCostBoundedness

variable {X U : Type*}

/-- Explicit uniform stage-cost bound associated with a `K_c`-Lipschitz cost `c`. -/
noncomputable def lipschitzCostBound [Fintype X] [Fintype U]
    (c : X → U → PMF X → ℝ) (K_c : ℝ) : ℝ :=
  (∑ x : X, ∑ u : U, |c x u (PMF.pure x)|) + max K_c 0

/-- Unfolding formula for `lipschitzCostBound`. -/
lemma lipschitzCostBound_def [Fintype X] [Fintype U] (c : X → U → PMF X → ℝ) (K_c : ℝ) :
    lipschitzCostBound c K_c = (∑ x : X, ∑ u : U, |c x u (PMF.pure x)|) + max K_c 0 := (rfl)

@[simp] lemma lipschitzCostBound_nonneg [Fintype X] [Fintype U]
    (c : X → U → PMF X → ℝ) (K_c : ℝ) : 0 ≤ lipschitzCostBound c K_c :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (le_max_right K_c 0)

/-- Every `K_c`-Lipschitz cost `c` on finite `X, U` is bounded by `lipschitzCostBound c K_c`. -/
theorem IsLipschitzCost.isBoundedCost_lipschitzCostBound [Fintype X] [Fintype U]
    {c : X → U → PMF X → ℝ} {K_c : ℝ} (hc : IsLipschitzCost c K_c) :
    IsBoundedCost c (lipschitzCostBound c K_c) := by
  rw [isLipschitzCost_iff] at hc; rw [isBoundedCost_iff]; intro x u μ; rw [lipschitzCostBound_def]
  have hbase : |c x u (PMF.pure x)| ≤ ∑ x' : X, ∑ u' : U, |c x' u' (PMF.pure x')| :=
    (Finset.single_le_sum (f := fun u' ↦ |c x u' (PMF.pure x)|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ u)).trans
      (Finset.single_le_sum (f := fun x' ↦ ∑ u' : U, |c x' u' (PMF.pure x')|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ x))
  have hlip : |c x u μ - c x u (PMF.pure x)| ≤ max K_c 0 :=
    (hc x u μ (PMF.pure x)).trans ((mul_le_mul_of_nonneg_right (le_max_left K_c 0)
      (pmfTvDist_nonneg μ _)).trans (mul_le_of_le_one_right (le_max_right K_c 0)
      (pmfTvDist_le_one μ _)))
  calc |c x u μ| = |(c x u μ - c x u (PMF.pure x)) + c x u (PMF.pure x)| := by ring_nf
    _ ≤ |c x u μ - c x u (PMF.pure x)| + |c x u (PMF.pure x)| := abs_add_le _ _
    _ ≤ (∑ x' : X, ∑ u' : U, |c x' u' (PMF.pure x')|) + max K_c 0 := by linarith

/-- Automatic uniform boundedness of any Lipschitz stage-wise cost on finite `X` and `U`. -/
theorem IsLipschitzCost.exists_isBoundedCost [Fintype X] [Finite U]
    {c : X → U → PMF X → ℝ} {K_c : ℝ} (hc : IsLipschitzCost c K_c) :
    ∃ M_c : ℝ, 0 ≤ M_c ∧ IsBoundedCost c M_c := by
  let _ := Fintype.ofFinite U
  exact ⟨lipschitzCostBound c K_c, lipschitzCostBound_nonneg c K_c,
    hc.isBoundedCost_lipschitzCostBound⟩

end AutomaticCostBoundedness

section ModelMismatch

variable {X U : Type*}

/-- Uniform model mismatch between `(T, c)` and `(THat, cHat)` with bound `lam`:
`|c(x, u, μ) - cHat(x, u, μ)| ≤ lam` and `pmfTvDist (T x u μ) (THat x u μ) ≤ lam` everywhere. -/
def IsModelMismatch [Fintype X] (T THat : X → U → PMF X → PMF X)
    (c cHat : X → U → PMF X → ℝ) (lam : ℝ) : Prop :=
  (∀ x u μ, |c x u μ - cHat x u μ| ≤ lam) ∧ (∀ x u μ, pmfTvDist (T x u μ) (THat x u μ) ≤ lam)

/-- Unfolding formula for `IsModelMismatch`. -/
lemma isModelMismatch_def [Fintype X] (T THat : X → U → PMF X → PMF X)
    (c cHat : X → U → PMF X → ℝ) (lam : ℝ) :
    IsModelMismatch T THat c cHat lam = ((∀ x u μ, |c x u μ - cHat x u μ| ≤ lam) ∧
      (∀ x u μ, pmfTvDist (T x u μ) (THat x u μ) ≤ lam)) := (rfl)

@[simp, grind =] lemma isModelMismatch_iff [Fintype X] (T THat : X → U → PMF X → PMF X)
    (c cHat : X → U → PMF X → ℝ) (lam : ℝ) :
    IsModelMismatch T THat c cHat lam ↔ ((∀ x u μ, |c x u μ - cHat x u μ| ≤ lam) ∧
      (∀ x u μ, pmfTvDist (T x u μ) (THat x u μ) ≤ lam)) := Iff.rfl

/-- Any model mismatch constant `lam` is nonnegative when `X` and `U` are nonempty. -/
lemma IsModelMismatch.nonneg [Fintype X] [Nonempty X] [Nonempty U]
    {T THat : X → U → PMF X → PMF X} {c cHat : X → U → PMF X → ℝ} {lam : ℝ}
    (h : IsModelMismatch T THat c cHat lam) : 0 ≤ lam :=
  (abs_nonneg _).trans (((isModelMismatch_iff T THat c cHat lam).mp h).1
    (Classical.arbitrary X) (Classical.arbitrary U) (PMF.pure (Classical.arbitrary X)))

/-- An approximate cost within uniform mismatch `lam` of an `M_c`-bounded cost is bounded by
`M_c + lam`. -/
lemma IsModelMismatch.isBoundedCost_hat [Fintype X]
    {T THat : X → U → PMF X → PMF X} {c cHat : X → U → PMF X → ℝ} {M_c lam : ℝ}
    (hc : IsBoundedCost c M_c) (hmis : IsModelMismatch T THat c cHat lam) :
    IsBoundedCost cHat (M_c + lam) := by
  rw [isBoundedCost_iff] at hc ⊢; rw [isModelMismatch_iff] at hmis; intro x u μ
  calc |cHat x u μ| = |c x u μ - (c x u μ - cHat x u μ)| := by ring_nf
    _ ≤ |c x u μ| + |c x u μ - cHat x u μ| := abs_sub _ _
    _ ≤ M_c + lam := add_le_add (hc x u μ) (hmis.1 x u μ)

/-- Shifting both `c` and `cHat` by the same constant preserves `IsModelMismatch`. -/
lemma IsModelMismatch.shift_const [Fintype X]
    {T THat : X → U → PMF X → PMF X} {c cHat : X → U → PMF X → ℝ} {lam : ℝ}
    (hmis : IsModelMismatch T THat c cHat lam) (a : ℝ) :
    IsModelMismatch T THat (fun x u μ ↦ c x u μ + a) (fun x u μ ↦ cHat x u μ + a) lam := by
  rw [isModelMismatch_iff] at hmis ⊢; exact ⟨fun x u μ ↦ by simpa using hmis.1 x u μ, hmis.2⟩

/-- Stage-wise cost discrepancy under uniform model mismatch:
`|meanFieldCost c μ γ - meanFieldCost cHat μ γ| ≤ lam`. -/
theorem abs_meanFieldCost_sub_meanFieldCost_le [Fintype X] [Fintype U]
    {T THat : X → U → PMF X → PMF X} {c cHat : X → U → PMF X → ℝ} {lam : ℝ}
    (hmis : IsModelMismatch T THat c cHat lam) (μ : PMF X) (γ : X → PMF U) :
    |meanFieldCost c μ γ - meanFieldCost cHat μ γ| ≤ lam := by
  rw [isModelMismatch_iff] at hmis
  have hin (x : X) :
      |∑ u : U, (γ x u).toReal * c x u μ - ∑ u : U, (γ x u).toReal * cHat x u μ| ≤ lam := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun u _ ↦ ?_).trans_eq
      (by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one (γ x), one_mul]))
    rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left (hmis.1 x u μ) ENNReal.toReal_nonneg
  rw [meanFieldCost_def, meanFieldCost_def, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun x _ ↦ ?_).trans_eq
    (by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one μ, one_mul]))
  rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_left (hin x) ENNReal.toReal_nonneg

/-- Stage-wise mean-field transition discrepancy under uniform model mismatch:
`pmfTvDist (meanFieldStep T μ γ) (meanFieldStep THat μ γ) ≤ lam`. -/
theorem pmfTvDist_meanFieldStep_meanFieldStep_le [Fintype X] [Finite U]
    {T THat : X → U → PMF X → PMF X} {c cHat : X → U → PMF X → ℝ} {lam : ℝ}
    (hmis : IsModelMismatch T THat c cHat lam) (μ : PMF X) (γ : X → PMF U) :
    pmfTvDist (meanFieldStep T μ γ) (meanFieldStep THat μ γ) ≤ lam := by
  let _ := Fintype.ofFinite U; rw [isModelMismatch_iff] at hmis
  have hrow (x : X) :
      pmfTvDist (policyStepKernel T μ γ x) (policyStepKernel THat μ γ x) ≤ lam := by
    rw [policyStepKernel_def, policyStepKernel_def]
    exact (pmfTvDist_bind_left_le (γ x) _ _).trans ((Finset.sum_le_sum fun u _ ↦
      mul_le_mul_of_nonneg_left (hmis.2 x u μ) ENNReal.toReal_nonneg).trans_eq
      (by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one (γ x), one_mul]))
  rw [meanFieldStep_def, meanFieldStep_def]
  exact (pmfTvDist_bind_left_le μ _ _).trans ((Finset.sum_le_sum fun x _ ↦
    mul_le_mul_of_nonneg_left (hrow x) ENNReal.toReal_nonneg).trans_eq
    (by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one μ, one_mul]))

end ModelMismatch

section ConstantShiftHelpers

variable {X U : Type*}

/-- Any nonnegative cost bounded above by `M_c` satisfies `IsBoundedCost c M_c`. -/
lemma isBoundedCost_of_nonneg {c : X → U → PMF X → ℝ} {M_c : ℝ}
    (hbd : ∀ x u ν, 0 ≤ c x u ν ∧ c x u ν ≤ M_c) : IsBoundedCost c M_c :=
  (isBoundedCost_iff c M_c).mpr fun x u ν ↦
    abs_le.mpr ⟨by linarith [(hbd x u ν).1, (hbd x u ν).2], (hbd x u ν).2⟩

/-- Adding a constant `a` to the stage-wise cost shifts `meanFieldCost` by `a`. -/
lemma meanFieldCost_add_const [Fintype X] [Fintype U]
    (c : X → U → PMF X → ℝ) (a : ℝ) (μ : PMF X) (γ : X → PMF U) :
    meanFieldCost (fun x u ν ↦ c x u ν + a) μ γ = meanFieldCost c μ γ + a := by
  simp only [meanFieldCost_def, mul_add, Finset.sum_add_distrib]
  have hin (x : X) : ∑ u : U, (γ x u).toReal * a = a := by
    rw [← Finset.sum_mul, PMF.sum_toReal_eq_one (γ x), one_mul]
  simp_rw [hin, ← Finset.sum_mul, PMF.sum_toReal_eq_one μ, one_mul]

/-- Adding a constant `a` to the stage-wise cost shifts `infOpenCost` by `a / (1 - β)`. -/
lemma infOpenCost_add_const [Fintype X] [Fintype U]
    (T : X → U → PMF X → PMF X) {c : X → U → PMF X → ℝ} {M_c β : ℝ} (hc : IsBoundedCost c M_c)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (a : ℝ) (μ₀ : PMF X) (γSeq : ℕ → X → PMF U) :
    infOpenCost T (fun x u ν ↦ c x u ν + a) β μ₀ γSeq =
      infOpenCost T c β μ₀ γSeq + a / (1 - β) := by
  have hs1 := summable_infOpenCost T hc hβ0 hβ1 μ₀ γSeq
  have hs2 := (summable_geometric_of_lt_one hβ0 hβ1).mul_right a
  rw [infOpenCost_def, infOpenCost_def]; simp_rw [meanFieldCost_add_const, mul_add]
  rw [hs1.tsum_add hs2, tsum_mul_right, tsum_geometric_of_lt_one hβ0 hβ1, div_eq_inv_mul, mul_comm]

/-- Adding a constant `a` to the stage-wise cost shifts `infPolicyCost` by `a / (1 - β)`. -/
lemma infPolicyCost_add_const [Fintype X] [Fintype U]
    (T : X → U → PMF X → PMF X) {c : X → U → PMF X → ℝ} {M_c β : ℝ} (hc : IsBoundedCost c M_c)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (a : ℝ) (μ₀ : PMF X) (g : PMF X → X → PMF U) :
    infPolicyCost T (fun x u ν ↦ c x u ν + a) β μ₀ g =
      infPolicyCost T c β μ₀ g + a / (1 - β) := by
  rw [infPolicyCost_eq_infOpenCost, infPolicyCost_eq_infOpenCost]
  exact infOpenCost_add_const T hc hβ0 hβ1 a μ₀ _

/-- Lower-bound criterion for `infOptCost` when `U` is nonempty. -/
lemma le_infOptCost [Fintype X] [Fintype U] [Nonempty U]
    (T : X → U → PMF X → PMF X) (c : X → U → PMF X → ℝ) (β : ℝ) (μ : PMF X) {b : ℝ}
    (hb : ∀ γSeq : ℕ → X → PMF U, b ≤ infOpenCost T c β μ γSeq) : b ≤ infOptCost T c β μ := by
  rw [infOptCost_def]
  exact le_csInf ⟨_, fun _ _ ↦ PMF.pure (Classical.arbitrary U), rfl⟩ fun _ ⟨γ, h⟩ ↦ h ▸ hb γ

/-- Adding a constant `a` to the stage-wise cost shifts `infOptCost` by `a / (1 - β)`. -/
lemma infOptCost_add_const [Fintype X] [Fintype U] [Nonempty U]
    (T : X → U → PMF X → PMF X) {c : X → U → PMF X → ℝ} {M_c β : ℝ}
    (hc : IsBoundedCost c M_c) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (a : ℝ) (μ₀ : PMF X) :
    infOptCost T (fun x u ν ↦ c x u ν + a) β μ₀ = infOptCost T c β μ₀ + a / (1 - β) := by
  let c' : X → U → PMF X → ℝ := fun x u ν ↦ c x u ν + a
  have hc_iff := (isBoundedCost_iff c M_c).mp hc
  have hc' : IsBoundedCost c' (M_c + |a|) := (isBoundedCost_iff c' (M_c + |a|)).mpr fun x u ν ↦
    (abs_add_le _ _).trans (add_le_add (hc_iff x u ν) le_rfl)
  have hle1 : infOptCost T c β μ₀ + a / (1 - β) ≤ infOptCost T c' β μ₀ :=
    le_infOptCost T c' β μ₀ fun γSeq ↦ by
      rw [infOpenCost_add_const T hc hβ0 hβ1 a μ₀ γSeq]
      linarith [infOptCost_le_infOpenCost T hc hβ0 hβ1 μ₀ γSeq]
  have hle2 : infOptCost T c' β μ₀ ≤ infOptCost T c β μ₀ + a / (1 - β) := by
    rw [← sub_le_iff_le_add]; refine le_infOptCost T c β μ₀ fun γSeq ↦ ?_
    have hlo := infOptCost_le_infOpenCost T hc' hβ0 hβ1 μ₀ γSeq
    rw [infOpenCost_add_const T hc hβ0 hβ1 a μ₀ γSeq] at hlo; linarith
  exact le_antisymm hle2 hle1

/-- Shifting signed bounded costs `c` and `cHat` by `M_c` produces nonnegative `[0, 2 * M_c]`
costs preserving Lipschitz and mismatch bounds. -/
lemma shift_cost_nonneg_hypotheses [Fintype X]
    {T THat : X → U → PMF X → PMF X} {c cHat : X → U → PMF X → ℝ}
    {K_c M_c lam : ℝ} (hc : IsLipschitzCost c K_c) (hbd : IsBoundedCost c M_c)
    (hmis : IsModelMismatch T THat c cHat lam) :
    IsLipschitzCost (fun x u ν ↦ c x u ν + M_c) K_c ∧
      (∀ x u ν, 0 ≤ c x u ν + M_c ∧ c x u ν + M_c ≤ 2 * M_c) ∧
      IsModelMismatch T THat (fun x u ν ↦ c x u ν + M_c) (fun x u ν ↦ cHat x u ν + M_c) lam ∧
      IsBoundedCost cHat (M_c + lam) := by
  have hc_iff := (isLipschitzCost_iff c K_c).mp hc; have hbd_iff := (isBoundedCost_iff c M_c).mp hbd
  exact ⟨(isLipschitzCost_iff _ K_c).mpr fun x u ν ν' ↦ by simpa using hc_iff x u ν ν',
    fun x u ν ↦ ⟨by linarith [(abs_le.mp (hbd_iff x u ν)).1],
      by linarith [(abs_le.mp (hbd_iff x u ν)).2]⟩,
    hmis.shift_const M_c, hmis.isBoundedCost_hat hbd⟩

end ConstantShiftHelpers

section BellmanEquations

variable {X U : Type*}

/-- Shifting a closed-loop trajectory by one step equals starting from
`meanFieldStep T μ₀ (g μ₀)`. -/
lemma mfTraj_succ_eq (T : X → U → PMF X → PMF X) (g : PMF X → X → PMF U) (μ₀ : PMF X) (t : ℕ) :
    mfTraj T g μ₀ (t + 1) = mfTraj T g (meanFieldStep T μ₀ (g μ₀)) t := by
  induction t with
  | zero => rw [mfTraj_succ, mfTraj_zero, mfTraj_zero]
  | succ t ih => rw [mfTraj_succ, ih, mfTraj_succ]

/-- Exact Bellman equation for the infinite-horizon discounted cost of a stationary policy `g`. -/
theorem infPolicyCost_bellman [Fintype X] [Fintype U]
    (T : X → U → PMF X → PMF X) {c : X → U → PMF X → ℝ} {M_c β : ℝ}
    (hc : IsBoundedCost c M_c) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (μ : PMF X) (g : PMF X → X → PMF U) :
    infPolicyCost T c β μ g =
      meanFieldCost c μ (g μ) + β * infPolicyCost T c β (meanFieldStep T μ (g μ)) g := by
  have hs := summable_infPolicyCost T hc hβ0 hβ1 μ g
  rw [infPolicyCost_def, ← hs.sum_add_tsum_nat_add 1, Finset.sum_range_one, pow_zero, one_mul,
    mfTraj_zero]
  congr 1; simp_rw [mfTraj_succ_eq, pow_succ', mul_assoc, tsum_mul_left]; rw [← infPolicyCost_def]

/-- Prepend a single-step policy `γ` to an open-loop policy sequence `γSeq`. -/
def consPolicy (γ : X → PMF U) (γSeq : ℕ → X → PMF U) : ℕ → X → PMF U
  | 0 => γ
  | t + 1 => γSeq t

/-- Unfolding formula for `consPolicy`. -/
lemma consPolicy_def (γ : X → PMF U) (γSeq : ℕ → X → PMF U) (t : ℕ) :
    consPolicy γ γSeq t = match t with | 0 => γ | k + 1 => γSeq k := (rfl)

@[simp] lemma consPolicy_zero (γ : X → PMF U) (γSeq : ℕ → X → PMF U) : consPolicy γ γSeq 0 = γ :=
  (rfl)

@[simp] lemma consPolicy_succ (γ : X → PMF U) (γSeq : ℕ → X → PMF U) (t : ℕ) :
    consPolicy γ γSeq (t + 1) = γSeq t := (rfl)

/-- Shifting an open-loop trajectory by one step equals starting from `meanFieldStep T μ₀ (γSeq 0)`
with tail policy sequence `fun k ↦ γSeq (k + 1)`. -/
lemma mfTrajOpen_succ_eq (T : X → U → PMF X → PMF X) (γSeq : ℕ → X → PMF U) (μ₀ : PMF X) (t : ℕ) :
    mfTrajOpen T γSeq μ₀ (t + 1) =
      mfTrajOpen T (fun k ↦ γSeq (k + 1)) (meanFieldStep T μ₀ (γSeq 0)) t := by
  induction t with
  | zero => rw [mfTrajOpen_succ, mfTrajOpen_zero, mfTrajOpen_zero]
  | succ t ih => rw [mfTrajOpen_succ, ih, mfTrajOpen_succ]

/-- One-step Bellman decomposition for `infOpenCost`. -/
theorem infOpenCost_bellman [Fintype X] [Fintype U]
    (T : X → U → PMF X → PMF X) {c : X → U → PMF X → ℝ} {M_c β : ℝ}
    (hc : IsBoundedCost c M_c) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (μ : PMF X) (γSeq : ℕ → X → PMF U) :
    infOpenCost T c β μ γSeq = meanFieldCost c μ (γSeq 0) +
      β * infOpenCost T c β (meanFieldStep T μ (γSeq 0)) (fun t ↦ γSeq (t + 1)) := by
  have hs := summable_infOpenCost T hc hβ0 hβ1 μ γSeq
  rw [infOpenCost_def, ← hs.sum_add_tsum_nat_add 1, Finset.sum_range_one, pow_zero, one_mul,
    mfTrajOpen_zero]
  congr 1; simp_rw [mfTrajOpen_succ_eq, pow_succ', mul_assoc, tsum_mul_left]; rw [← infOpenCost_def]

/-- Evaluating `infOpenCost` on `consPolicy γ γSeq`. -/
theorem infOpenCost_consPolicy [Fintype X] [Fintype U]
    (T : X → U → PMF X → PMF X) {c : X → U → PMF X → ℝ} {M_c β : ℝ} (hc : IsBoundedCost c M_c)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (μ : PMF X) (γ : X → PMF U) (γSeq : ℕ → X → PMF U) :
    infOpenCost T c β μ (consPolicy γ γSeq) =
      meanFieldCost c μ γ + β * infOpenCost T c β (meanFieldStep T μ γ) γSeq := by
  simpa using infOpenCost_bellman T hc hβ0 hβ1 μ (consPolicy γ γSeq)

/-- Uniform bound `|infOptCost T c β μ| ≤ M_c / (1 - β)` for `0 ≤ β < 1` and `|c| ≤ M_c`. -/
theorem abs_infOptCost_le [Fintype X] [Fintype U] [Nonempty U]
    (T : X → U → PMF X → PMF X) {c : X → U → PMF X → ℝ} {M_c β : ℝ}
    (hc : IsBoundedCost c M_c) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (μ : PMF X) :
    |infOptCost T c β μ| ≤ M_c / (1 - β) := by
  let S : Set ℝ := {v | ∃ γSeq : ℕ → X → PMF U, v = infOpenCost T c β μ γSeq}
  have hne : S.Nonempty := ⟨_, fun _ _ ↦ PMF.pure (Classical.arbitrary U), rfl⟩
  have hlo : ∀ v ∈ S, -(M_c / (1 - β)) ≤ v := fun _ ⟨γ, h⟩ ↦
    h ▸ (abs_le.mp (abs_infOpenCost_le T hc hβ0 hβ1 μ γ)).1
  have hhi : ∀ v ∈ S, v ≤ M_c / (1 - β) := fun _ ⟨γ, h⟩ ↦
    h ▸ (abs_le.mp (abs_infOpenCost_le T hc hβ0 hβ1 μ γ)).2
  rw [infOptCost_def]; exact abs_le.mpr ⟨le_csInf hne hlo,
    (csInf_le ⟨-(M_c / (1 - β)), hlo⟩ hne.some_mem).trans (hhi _ hne.some_mem)⟩

/-- Bellman optimality upper bound: for any single-step policy `γ`,
`infOptCost T c β μ ≤ meanFieldCost c μ γ + β * infOptCost T c β (meanFieldStep T μ γ)`. -/
theorem infOptCost_le_bellman [Fintype X] [Fintype U] [Nonempty U]
    (T : X → U → PMF X → PMF X) {c : X → U → PMF X → ℝ} {M_c β : ℝ}
    (hc : IsBoundedCost c M_c) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (μ : PMF X) (γ : X → PMF U) :
    infOptCost T c β μ ≤ meanFieldCost c μ γ + β * infOptCost T c β (meanFieldStep T μ γ) := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  let μ' := meanFieldStep T μ γ
  let S' : Set ℝ := {v | ∃ γSeq' : ℕ → X → PMF U, v = infOpenCost T c β μ' γSeq'}
  have hne' : S'.Nonempty := ⟨_, fun _ _ ↦ PMF.pure (Classical.arbitrary U), rfl⟩
  have hlt := lt_add_of_pos_right (infOptCost T c β μ') (div_pos hε (by linarith : 0 < β + 1))
  rw [infOptCost_def] at hlt; obtain ⟨_, ⟨γSeq', rfl⟩, hv⟩ := exists_lt_of_csInf_lt hne' hlt
  rw [← infOptCost_def] at hv
  have hle1 := infOptCost_le_infOpenCost T hc hβ0 hβ1 μ (consPolicy γ γSeq')
  rw [infOpenCost_consPolicy T hc hβ0 hβ1 μ γ γSeq'] at hle1
  have hβ_mul := mul_le_mul_of_nonneg_left hv.le hβ0
  have hβ_eps : β * (ε / (β + 1)) < ε := by
    have h1 : β / (β + 1) < 1 := (div_lt_one (by linarith)).mpr (lt_add_one β)
    calc β * (ε / (β + 1)) = (β / (β + 1)) * ε := by ring
      _ < 1 * ε := mul_lt_mul_of_pos_right h1 hε
      _ = ε := one_mul ε
  dsimp only [μ'] at hv hβ_mul; linarith

/-- Exact Bellman optimality equation for `infOptCost`. -/
theorem infOptCost_bellman [Fintype X] [Fintype U] [Nonempty U]
    (T : X → U → PMF X → PMF X) {c : X → U → PMF X → ℝ} {M_c β : ℝ}
    (hc : IsBoundedCost c M_c) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (μ : PMF X) :
    infOptCost T c β μ = sInf {v | ∃ γ : X → PMF U,
      v = meanFieldCost c μ γ + β * infOptCost T c β (meanFieldStep T μ γ)} := by
  let B : Set ℝ :=
    {v | ∃ γ : X → PMF U, v = meanFieldCost c μ γ + β * infOptCost T c β (meanFieldStep T μ γ)}
  have hneB : B.Nonempty := ⟨_, fun _ ↦ PMF.pure (Classical.arbitrary U), rfl⟩
  have hbddB : BddBelow B := by
    refine ⟨-(M_c / (1 - β)), ?_⟩; rintro _ ⟨γ, rfl⟩
    have hc1 := (abs_le.mp (abs_meanFieldCost_le hc μ γ)).1
    have hv1 := (abs_le.mp (abs_infOptCost_le T hc hβ0 hβ1 (meanFieldStep T μ γ))).1
    have hid : -M_c + β * (-(M_c / (1 - β))) = -(M_c / (1 - β)) := by
      field_simp [(sub_pos.mpr hβ1).ne']; ring
    linarith [mul_le_mul_of_nonneg_left hv1 hβ0]
  have hle1 : infOptCost T c β μ ≤ sInf B :=
    le_csInf hneB fun _ ⟨γ, hγ⟩ ↦ hγ ▸ infOptCost_le_bellman T hc hβ0 hβ1 μ γ
  have hle2 : sInf B ≤ infOptCost T c β μ := le_infOptCost T c β μ fun γSeq ↦ by
    rw [infOpenCost_bellman T hc hβ0 hβ1 μ γSeq]
    have htail := infOptCost_le_infOpenCost T hc hβ0 hβ1 (meanFieldStep T μ (γSeq 0))
      (fun t ↦ γSeq (t + 1))
    linarith [csInf_le hbddB ⟨γSeq 0, rfl⟩, mul_le_mul_of_nonneg_left htail hβ0]
  exact le_antisymm hle1 hle2

/-- Any stationary policy `g` attaining the Bellman minimum at every `μ` achieves `infOptCost`. -/
theorem infPolicyCost_eq_infOptCost_of_bellman [Fintype X] [Fintype U] [Nonempty U]
    (T : X → U → PMF X → PMF X) {c : X → U → PMF X → ℝ} {M_c β : ℝ}
    (hc : IsBoundedCost c M_c) (hβ0 : 0 ≤ β) (hβ1 : β < 1) {g : PMF X → X → PMF U}
    (hg : ∀ μ, meanFieldCost c μ (g μ) + β * infOptCost T c β (meanFieldStep T μ (g μ)) =
      infOptCost T c β μ) (μ : PMF X) :
    infPolicyCost T c β μ g = infOptCost T c β μ := by
  have hstep (ν : PMF X) : |infPolicyCost T c β ν g - infOptCost T c β ν| =
      β * |infPolicyCost T c β (meanFieldStep T ν (g ν)) g -
        infOptCost T c β (meanFieldStep T ν (g ν))| := by
    have h1 := infPolicyCost_bellman T hc hβ0 hβ1 ν g; have h2 := hg ν
    rw [show infPolicyCost T c β ν g - infOptCost T c β ν =
      β * (infPolicyCost T c β (meanFieldStep T ν (g ν)) g -
        infOptCost T c β (meanFieldStep T ν (g ν))) by linarith, abs_mul, abs_of_nonneg hβ0]
  have hiter (n : ℕ) (ν : PMF X) :
      |infPolicyCost T c β ν g - infOptCost T c β ν| ≤ β ^ n * (2 * (M_c / (1 - β))) := by
    induction n generalizing ν with
    | zero =>
      rw [pow_zero, one_mul]; exact (abs_sub _ _).trans (by
        linarith [abs_infPolicyCost_le T hc hβ0 hβ1 ν g, abs_infOptCost_le T hc hβ0 hβ1 ν])
    | succ n ih =>
      rw [hstep ν, pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih (meanFieldStep T ν (g ν))) hβ0
  have htend : Filter.Tendsto (fun n : ℕ ↦ β ^ n * (2 * (M_c / (1 - β))))
      Filter.atTop (nhds 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1).mul_const (2 * (M_c / (1 - β)))
  have hzero := ge_of_tendsto htend (Filter.Eventually.of_forall fun n ↦ hiter n μ)
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hzero (abs_nonneg _)))

end BellmanEquations

section ValueLipschitz

variable {X U : Type*}

private lemma IsLipschitzKernel.max_zero [Fintype X]
    {T : X → U → PMF X → PMF X} {K_f : ℝ} (hT : IsLipschitzKernel T K_f) :
    IsLipschitzKernel T (max K_f 0) :=
  (isLipschitzKernel_iff T (max K_f 0)).mpr fun x u μ μ' ↦
    ((isLipschitzKernel_iff T K_f).mp hT x u μ μ').trans
      (mul_le_mul_of_nonneg_right (le_max_left K_f 0) (pmfTvDist_nonneg μ μ'))

private lemma IsLipschitzCost.max_zero [Fintype X]
    {c : X → U → PMF X → ℝ} {K_c : ℝ} (hc : IsLipschitzCost c K_c) :
    IsLipschitzCost c (max K_c 0) :=
  (isLipschitzCost_iff c (max K_c 0)).mpr fun x u μ μ' ↦
    ((isLipschitzCost_iff c K_c).mp hc x u μ μ').trans
      (mul_le_mul_of_nonneg_right (le_max_left K_c 0) (pmfTvDist_nonneg μ μ'))

private lemma shift_cost_nonneg [Fintype X] {c : X → U → PMF X → ℝ} {K_c M_c : ℝ}
    (hc : IsLipschitzCost c K_c) (hbd : IsBoundedCost c M_c) :
    IsLipschitzCost (fun x u ν ↦ c x u ν + M_c) K_c ∧
      (∀ x u ν, 0 ≤ c x u ν + M_c ∧ c x u ν + M_c ≤ 2 * M_c) := by
  have hc_iff := (isLipschitzCost_iff c K_c).mp hc; have hbd_iff := (isBoundedCost_iff c M_c).mp hbd
  exact ⟨(isLipschitzCost_iff _ K_c).mpr fun x u ν ν' ↦ by simpa using hc_iff x u ν ν',
    fun x u ν ↦ ⟨by linarith [(abs_le.mp (hbd_iff x u ν)).1],
      by linarith [(abs_le.mp (hbd_iff x u ν)).2]⟩⟩

/-- Multi-step Lipschitz trajectory bound for open-loop mean-field trajectories:
`pmfTvDist (mfTrajOpen T γSeq μ t) (mfTrajOpen T γSeq μ' t) ≤ K ^ t * pmfTvDist μ μ'`
where `K = K_f + mfcDobrushinCoeff T`. -/
theorem pmfTvDist_mfTrajOpen_le [Fintype X] [Finite U]
    {T : X → U → PMF X → PMF X} {K_f : ℝ} (hT : IsLipschitzKernel T K_f)
    (hKf : 0 ≤ K_f) (γSeq : ℕ → X → PMF U) (μ μ' : PMF X) (t : ℕ) :
    pmfTvDist (mfTrajOpen T γSeq μ t) (mfTrajOpen T γSeq μ' t) ≤
      (K_f + mfcDobrushinCoeff T) ^ t * pmfTvDist μ μ' := by
  have hK : 0 ≤ K_f + mfcDobrushinCoeff T := add_nonneg hKf (mfcDobrushinCoeff_nonneg T)
  induction t with
  | zero => simp
  | succ t ih =>
    rw [mfTrajOpen_succ, mfTrajOpen_succ, pow_succ', mul_assoc]
    exact (pmfTvDist_meanFieldStep_le hT _ _ _).trans (mul_le_mul_of_nonneg_left ih hK)

/-- Lipschitz continuity of `infOpenCost` for nonnegative bounded costs `0 ≤ c ≤ M_c` when
`β * (K_f + mfcDobrushinCoeff T) < 1`: constant `C / (1 - β * K)` with `C = M_c + K_c`. -/
theorem abs_infOpenCost_sub_le_of_nonneg [Fintype X] [Fintype U]
    {T : X → U → PMF X → PMF X} {c : X → U → PMF X → ℝ} {K_f K_c M_c β : ℝ}
    (hT : IsLipschitzKernel T K_f) (hc : IsLipschitzCost c K_c)
    (hbd : ∀ x u ν, 0 ≤ c x u ν ∧ c x u ν ≤ M_c)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hβK : β * (K_f + mfcDobrushinCoeff T) < 1)
    (μ μ' : PMF X) (γSeq : ℕ → X → PMF U) :
    |infOpenCost T c β μ γSeq - infOpenCost T c β μ' γSeq| ≤
      ((M_c + K_c) / (1 - β * (K_f + mfcDobrushinCoeff T))) * pmfTvDist μ μ' := by
  rcases eq_or_ne μ μ' with rfl | hne
  · simp
  · have hpos : 0 < pmfTvDist μ μ' :=
      (pmfTvDist_nonneg μ μ').lt_of_ne' fun h ↦ hne ((pmfTvDist_eq_zero_iff μ μ').mp h)
    have hx0 : X := Classical.choice (PMF.support_nonempty μ).nonempty
    have hu0 : U := Classical.choice (PMF.support_nonempty (γSeq 0 hx0)).nonempty
    have hKf : 0 ≤ K_f := by nlinarith [pmfTvDist_nonneg (T hx0 hu0 μ) (T hx0 hu0 μ'),
      (isLipschitzKernel_iff T K_f).mp hT hx0 hu0 μ μ']
    have hKc : 0 ≤ K_c := by nlinarith [abs_nonneg (c hx0 hu0 μ - c hx0 hu0 μ'),
      (isLipschitzCost_iff c K_c).mp hc hx0 hu0 μ μ']
    have hMc : 0 ≤ M_c := (hbd hx0 hu0 μ).1.trans (hbd hx0 hu0 μ).2
    let K := K_f + mfcDobrushinCoeff T; let C := M_c + K_c
    have hK0 : 0 ≤ K := add_nonneg hKf (mfcDobrushinCoeff_nonneg T)
    have hC0 : 0 ≤ C := add_nonneg hMc hKc
    have hbc : IsBoundedCost c M_c := isBoundedCost_of_nonneg hbd
    let term (ν : PMF X) (t : ℕ) := β ^ t * meanFieldCost c (mfTrajOpen T γSeq ν t) (γSeq t)
    have hs1 := summable_infOpenCost T hbc hβ0 hβ1 μ γSeq
    have hs2 := summable_infOpenCost T hbc hβ0 hβ1 μ' γSeq
    have hterm (t : ℕ) : |term μ t - term μ' t| ≤ (β * K) ^ t * (C * pmfTvDist μ μ') := by
      dsimp only [term]; rw [← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg hβ0 t)]
      calc β ^ t * |meanFieldCost c (mfTrajOpen T γSeq μ t) (γSeq t) -
              meanFieldCost c (mfTrajOpen T γSeq μ' t) (γSeq t)|
          ≤ β ^ t * (C * pmfTvDist (mfTrajOpen T γSeq μ t) (mfTrajOpen T γSeq μ' t)) :=
              mul_le_mul_of_nonneg_left (abs_meanFieldCost_sub_le_of_nonneg hc hbd _ _ _)
                (pow_nonneg hβ0 t)
        _ ≤ β ^ t * (C * (K ^ t * pmfTvDist μ μ')) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (pmfTvDist_mfTrajOpen_le hT hKf γSeq μ μ' t) hC0)
              (pow_nonneg hβ0 t)
        _ = (β * K) ^ t * (C * pmfTvDist μ μ') := by rw [mul_pow]; ring
    have hs_diff := hs1.sub hs2
    have hs_geom := (summable_geometric_of_lt_one (mul_nonneg hβ0 hK0) hβK).mul_right
      (C * pmfTvDist μ μ')
    rw [infOpenCost_def, infOpenCost_def]; change |∑' t, term μ t - ∑' t, term μ' t| ≤ _
    rw [← hs1.tsum_sub hs2]
    calc |∑' t : ℕ, (term μ t - term μ' t)|
        ≤ ∑' t : ℕ, |term μ t - term μ' t| := by
            simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs_diff.norm
      _ ≤ ∑' t : ℕ, (β * K) ^ t * (C * pmfTvDist μ μ') := hs_diff.abs.tsum_le_tsum hterm hs_geom
      _ = (C / (1 - β * K)) * pmfTvDist μ μ' := by
            rw [tsum_mul_right, tsum_geometric_of_lt_one (mul_nonneg hβ0 hK0) hβK]; ring

/-- Lipschitz continuity of `infOptCost` for nonnegative bounded costs `0 ≤ c ≤ M_c` when
`β * (K_f + mfcDobrushinCoeff T) < 1`: constant `C / (1 - β * K)` with `C = M_c + K_c`. -/
theorem abs_infOptCost_sub_le_of_nonneg [Fintype X] [Fintype U] [Nonempty U]
    {T : X → U → PMF X → PMF X} {c : X → U → PMF X → ℝ} {K_f K_c M_c β : ℝ}
    (hT : IsLipschitzKernel T K_f) (hc : IsLipschitzCost c K_c)
    (hbd : ∀ x u ν, 0 ≤ c x u ν ∧ c x u ν ≤ M_c)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hβK : β * (K_f + mfcDobrushinCoeff T) < 1) (μ μ' : PMF X) :
    |infOptCost T c β μ - infOptCost T c β μ'| ≤
      ((M_c + K_c) / (1 - β * (K_f + mfcDobrushinCoeff T))) * pmfTvDist μ μ' := by
  let L := ((M_c + K_c) / (1 - β * (K_f + mfcDobrushinCoeff T))) * pmfTvDist μ μ'
  have hbc := isBoundedCost_of_nonneg hbd
  have hside (ν ν' : PMF X) (hdist : pmfTvDist ν ν' = pmfTvDist μ μ') :
      infOptCost T c β ν - infOptCost T c β ν' ≤ L := by
    have hlo := le_infOptCost T c β ν' (b := infOptCost T c β ν - L) fun γSeq ↦ by
      have h2 := (abs_le.mp (abs_infOpenCost_sub_le_of_nonneg hT hc hbd hβ0 hβ1 hβK ν ν' γSeq)).2
      rw [hdist] at h2; linarith [infOptCost_le_infOpenCost T hbc hβ0 hβ1 ν γSeq]
    linarith
  exact abs_le.mpr ⟨by linarith [hside μ' μ (pmfTvDist_comm μ' μ)], hside μ μ' rfl⟩

/-- Lipschitz continuity of `infOpenCost` for general bounded costs `|c| ≤ M_c` when
`β * (K_f + mfcDobrushinCoeff T) < 1`: constant `(2 * M_c + K_c) / (1 - β * K)`. -/
theorem abs_infOpenCost_sub_le [Fintype X] [Fintype U]
    {T : X → U → PMF X → PMF X} {c : X → U → PMF X → ℝ} {K_f K_c M_c β : ℝ}
    (hT : IsLipschitzKernel T K_f) (hc : IsLipschitzCost c K_c) (hbd : IsBoundedCost c M_c)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hβK : β * (K_f + mfcDobrushinCoeff T) < 1)
    (μ μ' : PMF X) (γSeq : ℕ → X → PMF U) :
    |infOpenCost T c β μ γSeq - infOpenCost T c β μ' γSeq| ≤
      ((2 * M_c + K_c) / (1 - β * (K_f + mfcDobrushinCoeff T))) * pmfTvDist μ μ' := by
  obtain ⟨hcPos, hbdPos⟩ := shift_cost_nonneg hc hbd
  have hdiff := abs_infOpenCost_sub_le_of_nonneg hT hcPos hbdPos hβ0 hβ1 hβK μ μ' γSeq
  rwa [infOpenCost_add_const T hbd hβ0 hβ1 M_c μ γSeq,
    infOpenCost_add_const T hbd hβ0 hβ1 M_c μ' γSeq, add_sub_add_right_eq_sub] at hdiff

/-- Lipschitz continuity of `infOptCost` for general bounded costs `|c| ≤ M_c` when
`β * (K_f + mfcDobrushinCoeff T) < 1`: constant `(2 * M_c + K_c) / (1 - β * K)`. -/
theorem abs_infOptCost_sub_le [Fintype X] [Fintype U] [Nonempty U]
    {T : X → U → PMF X → PMF X} {c : X → U → PMF X → ℝ} {K_f K_c M_c β : ℝ}
    (hT : IsLipschitzKernel T K_f) (hc : IsLipschitzCost c K_c) (hbd : IsBoundedCost c M_c)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hβK : β * (K_f + mfcDobrushinCoeff T) < 1) (μ μ' : PMF X) :
    |infOptCost T c β μ - infOptCost T c β μ'| ≤
      ((2 * M_c + K_c) / (1 - β * (K_f + mfcDobrushinCoeff T))) * pmfTvDist μ μ' := by
  obtain ⟨hcPos, hbdPos⟩ := shift_cost_nonneg hc hbd
  have hdiff := abs_infOptCost_sub_le_of_nonneg hT hcPos hbdPos hβ0 hβ1 hβK μ μ'
  rwa [infOptCost_add_const T hbd hβ0 hβ1 M_c μ,
    infOptCost_add_const T hbd hβ0 hβ1 M_c μ', add_sub_add_right_eq_sub] at hdiff

/-- Uniform equicontinuity of `μ ↦ infOpenCost T c β μ γSeq` across all open-loop policy
sequences `γSeq` and all discount factors `0 ≤ β < 1` when `T` and `c` are Lipschitz in `μ`
(without requiring `β * (K_f + mfcDobrushinCoeff T) < 1`). -/
theorem exists_delta_abs_infOpenCost_sub_lt [Fintype X] [Fintype U]
    {T : X → U → PMF X → PMF X} {c : X → U → PMF X → ℝ} {K_f K_c β ε : ℝ}
    (hT : IsLipschitzKernel T K_f) (hc : IsLipschitzCost c K_c)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hε : 0 < ε) :
    ∃ δ > 0, ∀ (μ μ' : PMF X) (γSeq : ℕ → X → PMF U),
      pmfTvDist μ μ' < δ → |infOpenCost T c β μ γSeq - infOpenCost T c β μ' γSeq| < ε := by
  let K_f' := max K_f 0; let K_c' := max K_c 0; have hT' := hT.max_zero; have hc' := hc.max_zero
  let M_c := lipschitzCostBound c K_c'; have hMc : 0 ≤ M_c := lipschitzCostBound_nonneg c K_c'
  have hbd := hc'.isBoundedCost_lipschitzCostBound
  let K := K_f' + mfcDobrushinCoeff T; let C := 2 * M_c + K_c'
  have hK0 : 0 ≤ K := add_nonneg (le_max_right K_f 0) (mfcDobrushinCoeff_nonneg T)
  have hC0 : 0 ≤ C := add_nonneg (by linarith) (le_max_right K_c 0)
  have htend : Filter.Tendsto (fun H : ℕ ↦ β ^ H * ((2 * M_c) / (1 - β)))
      Filter.atTop (nhds 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1).mul_const ((2 * M_c) / (1 - β))
  obtain ⟨H, hH⟩ := ((tendsto_order.mp htend).2 (ε / 2) (half_pos hε)).exists
  let S_H : ℝ := ∑ t ∈ Finset.range H, (β * K) ^ t * C
  have hSH0 := Finset.sum_nonneg fun t (_ : t ∈ Finset.range H) ↦
    mul_nonneg (pow_nonneg (mul_nonneg hβ0 hK0) t) hC0
  let A : ℝ := S_H + 1; have hA_pos : 0 < A := by linarith
  refine ⟨(ε / 2) / A, div_pos (half_pos hε) hA_pos, fun μ μ' γSeq hdist ↦ ?_⟩
  let term (ν : PMF X) (t : ℕ) := β ^ t * meanFieldCost c (mfTrajOpen T γSeq ν t) (γSeq t)
  have hs1 := summable_infOpenCost T hbd hβ0 hβ1 μ γSeq
  have hs2 := summable_infOpenCost T hbd hβ0 hβ1 μ' γSeq
  have hs := hs1.sub hs2; have hsplit := hs.sum_add_tsum_nat_add H
  have hterm_lip (t : ℕ) : |term μ t - term μ' t| ≤ ((β * K) ^ t * C) * pmfTvDist μ μ' := by
    dsimp only [term]; rw [← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg hβ0 t)]
    calc β ^ t * |meanFieldCost c (mfTrajOpen T γSeq μ t) (γSeq t) -
            meanFieldCost c (mfTrajOpen T γSeq μ' t) (γSeq t)|
        ≤ β ^ t * (C * pmfTvDist (mfTrajOpen T γSeq μ t) (mfTrajOpen T γSeq μ' t)) :=
            mul_le_mul_of_nonneg_left (abs_meanFieldCost_sub_le hc' hbd _ _ _) (pow_nonneg hβ0 t)
      _ ≤ β ^ t * (C * (K ^ t * pmfTvDist μ μ')) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (pmfTvDist_mfTrajOpen_le hT' (le_max_right K_f 0)
              γSeq μ μ' t) hC0) (pow_nonneg hβ0 t)
      _ = ((β * K) ^ t * C) * pmfTvDist μ μ' := by rw [mul_pow]; ring
  have hpref : |∑ t ∈ Finset.range H, (term μ t - term μ' t)| < ε / 2 := by
    have h1 : |∑ t ∈ Finset.range H, (term μ t - term μ' t)| ≤ S_H * pmfTvDist μ μ' :=
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ ↦ hterm_lip t)).trans_eq
        (Finset.sum_mul _ _ _).symm
    have h2 := mul_le_mul_of_nonneg_right (by dsimp only [A]; linarith : S_H ≤ A)
      (pmfTvDist_nonneg μ μ')
    have h3 := (mul_lt_mul_of_pos_left hdist hA_pos).trans_eq (mul_div_cancel₀ (ε / 2) hA_pos.ne')
    linarith
  have hs_tail := (summable_nat_add_iff H).mpr hs
  have htail_bd (k : ℕ) : |term μ (k + H) - term μ' (k + H)| ≤ β ^ k * (β ^ H * (2 * M_c)) := by
    dsimp only [term]; rw [← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg hβ0 (k + H))]
    have h2m : |meanFieldCost c (mfTrajOpen T γSeq μ (k + H)) (γSeq (k + H)) -
        meanFieldCost c (mfTrajOpen T γSeq μ' (k + H)) (γSeq (k + H))| ≤ 2 * M_c :=
      (abs_sub _ _).trans (by
        linarith [abs_meanFieldCost_le hbd (mfTrajOpen T γSeq μ (k + H)) (γSeq (k + H)),
          abs_meanFieldCost_le hbd (mfTrajOpen T γSeq μ' (k + H)) (γSeq (k + H))])
    exact (mul_le_mul_of_nonneg_left h2m (pow_nonneg hβ0 (k + H))).trans_eq
      (by rw [pow_add, mul_assoc])
  have htail : |∑' k : ℕ, (term μ (k + H) - term μ' (k + H))| ≤ β ^ H * ((2 * M_c) / (1 - β)) := by
    calc |∑' k : ℕ, (term μ (k + H) - term μ' (k + H))|
        ≤ ∑' k : ℕ, |term μ (k + H) - term μ' (k + H)| := by
            simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs_tail.norm
      _ ≤ ∑' k : ℕ, β ^ k * (β ^ H * (2 * M_c)) :=
            hs_tail.abs.tsum_le_tsum htail_bd ((summable_geometric_of_lt_one hβ0 hβ1).mul_right _)
      _ = β ^ H * ((2 * M_c) / (1 - β)) := by
            rw [tsum_mul_right, tsum_geometric_of_lt_one hβ0 hβ1]; ring
  rw [infOpenCost_def, infOpenCost_def]; change |∑' t, term μ t - ∑' t, term μ' t| < ε
  rw [← hs1.tsum_sub hs2, ← hsplit]; exact (abs_add_le _ _).trans_lt (by linarith)

/-- Uniform continuity of `μ ↦ infOptCost T c β μ` with respect to `pmfTvDist` for all `0 ≤ β < 1`
when `T` and `c` are Lipschitz in `μ` (without requiring `β * (K_f + mfcDobrushinCoeff T) < 1`). -/
theorem exists_delta_abs_infOptCost_sub_lt [Fintype X] [Fintype U]
    {T : X → U → PMF X → PMF X} {c : X → U → PMF X → ℝ} {K_f K_c β ε : ℝ}
    (hT : IsLipschitzKernel T K_f) (hc : IsLipschitzCost c K_c)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hε : 0 < ε) :
    ∃ δ > 0, ∀ μ μ' : PMF X,
      pmfTvDist μ μ' < δ → |infOptCost T c β μ - infOptCost T c β μ'| < ε := by
  by_cases hU : Nonempty U
  · obtain ⟨δ, hδ_pos, hδ⟩ := exists_delta_abs_infOpenCost_sub_lt hT hc hβ0 hβ1 (half_pos hε)
    have hbd := hc.isBoundedCost_lipschitzCostBound
    refine ⟨δ, hδ_pos, fun μ μ' hdist ↦ ?_⟩
    have hside (ν ν' : PMF X) (hd : pmfTvDist ν ν' < δ) :
        infOptCost T c β ν - infOptCost T c β ν' ≤ ε / 2 := by
      have hlo := le_infOptCost T c β ν' (b := infOptCost T c β ν - ε / 2) fun γSeq ↦ by
        linarith [infOptCost_le_infOpenCost T hbd hβ0 hβ1 ν γSeq,
          (abs_lt.mp (hδ ν ν' γSeq hd)).2.le]
      linarith
    have hle : |infOptCost T c β μ - infOptCost T c β μ'| ≤ ε / 2 :=
      abs_le.mpr ⟨by linarith [hside μ' μ (by rwa [pmfTvDist_comm])], hside μ μ' hdist⟩
    linarith
  · refine ⟨1, zero_lt_one, fun μ μ' _ ↦ ?_⟩
    have hempty (ν : PMF X) : {v | ∃ γSeq : ℕ → X → PMF U, v = infOpenCost T c β ν γSeq} = ∅ := by
      ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
      rintro γSeq _; have hx0 : X := Classical.choice (PMF.support_nonempty ν).nonempty
      exact hU ⟨Classical.choice (PMF.support_nonempty (γSeq 0 hx0)).nonempty⟩
    rw [infOptCost_def, infOptCost_def, hempty μ, hempty μ', sub_self, abs_zero]; exact hε

/-- Quantified `ε`-`δ` uniform continuity of `infOptCost` with respect to `pmfTvDist` under
Lipschitz `T, c` and `0 ≤ β < 1`. -/
theorem uniformContinuous_infOptCost_pmfTvDist [Fintype X] [Fintype U]
    {T : X → U → PMF X → PMF X} {c : X → U → PMF X → ℝ} {K_f K_c β : ℝ}
    (hT : IsLipschitzKernel T K_f) (hc : IsLipschitzCost c K_c) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∀ ε > 0, ∃ δ > 0, ∀ μ μ' : PMF X,
      pmfTvDist μ μ' < δ → |infOptCost T c β μ - infOptCost T c β μ'| < ε :=
  fun _ hε ↦ exists_delta_abs_infOptCost_sub_lt hT hc hβ0 hβ1 hε

private noncomputable def ceSignedCost (x : Fin 2) (_ : Unit) (_ : PMF (Fin 2)) : ℝ :=
  if x = 0 then 1 else -1
private noncomputable def ceConstKernel (q : PMF (Fin 2)) (_ : Fin 2) (_ : Unit)
    (_ : PMF (Fin 2)) : PMF (Fin 2) := q

private lemma ceConstKernel_step (q μ : PMF (Fin 2)) (γ : Fin 2 → PMF Unit) :
    meanFieldStep (ceConstKernel q) μ γ = q := by
  have hk : policyStepKernel (ceConstKernel q) μ γ = fun _ ↦ q := by
    ext z y; rw [policyStepKernel_def]; exact congrArg (fun p ↦ p y) ((γ z).bind_const q)
  rw [meanFieldStep_def, hk, PMF.bind_const]

private lemma ceConstKernel_dob (q : PMF (Fin 2)) : mfcDobrushinCoeff (ceConstKernel q) = 0 := by
  refine le_antisymm ?_ (mfcDobrushinCoeff_nonneg _); rw [mfcDobrushinCoeff_def]
  refine csSup_le ⟨0, PMF.pure 0, fun _ ↦ PMF.pure (), 0, 0, (pmfTvDist_self _).symm⟩ ?_
  rintro _ ⟨μ, γ, x, x', rfl⟩
  have hc (z : Fin 2) : policyStepKernel (ceConstKernel q) μ γ z = q := by
    rw [policyStepKernel_def]; exact (γ z).bind_const q
  rw [hc x, hc x', pmfTvDist_self]

private lemma toReal_unit_pmf (q : PMF Unit) : (q ()).toReal = 1 := by
  simpa using PMF.sum_toReal_eq_one q
private lemma ceSignedCost_pure0 (γ : Fin 2 → PMF Unit) :
    meanFieldCost ceSignedCost (PMF.pure 0) γ = 1 := by
  simp [meanFieldCost_def, ceSignedCost, PMF.pure_apply, Fin.sum_univ_two, toReal_unit_pmf]
private lemma ceSignedCost_pure1 (γ : Fin 2 → PMF Unit) :
    meanFieldCost ceSignedCost (PMF.pure 1) γ = -1 := by
  simp [meanFieldCost_def, ceSignedCost, PMF.pure_apply, Fin.sum_univ_two, toReal_unit_pmf]

/-- Counterexample showing nonnegativity `0 ≤ c` (or the factor `2 * M_c`) is necessary in the
value-function Lipschitz bound: on `X = Fin 2`, `U = Unit`, with
`c(x, u, μ) = if x = 0 then 1 else -1` (`|c| ≤ 1`, `K_c = 0`) and `T(·|x, u, μ) = PMF.pure 0`
(`K_f = 0`, `δ_T = 0`), `|infOptCost T c β (PMF.pure 0) - infOptCost T c β (PMF.pure 1)| = 2 > 1`
for all `0 ≤ β < 1`. -/
theorem counterexample_signed_infOptCost_lipschitz {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    let c : Fin 2 → Unit → PMF (Fin 2) → ℝ := fun x _ _ ↦ if x = 0 then 1 else -1
    let T : Fin 2 → Unit → PMF (Fin 2) → PMF (Fin 2) := fun _ _ _ ↦ PMF.pure 0
    IsBoundedCost c 1 ∧ IsLipschitzCost c 0 ∧ IsLipschitzKernel T 0 ∧ mfcDobrushinCoeff T = 0 ∧
      |infOptCost T c β (PMF.pure 0) - infOptCost T c β (PMF.pure 1)| = 2 ∧
      ((1 + 0) / (1 - β * (0 + mfcDobrushinCoeff T))) *
        pmfTvDist (PMF.pure (0 : Fin 2)) (PMF.pure (1 : Fin 2)) <
        |infOptCost T c β (PMF.pure 0) - infOptCost T c β (PMF.pure 1)| := by
  intro c T
  have hc_eq : c = ceSignedCost := rfl; have hT_eq : T = ceConstKernel (PMF.pure 0) := rfl
  rw [hc_eq, hT_eq]
  have hc_bd := (isBoundedCost_iff ceSignedCost 1).mpr fun x _ _ ↦ by
    fin_cases x <;> simp [ceSignedCost]
  have hc_lip := (isLipschitzCost_iff ceSignedCost 0).mpr fun x _ _ _ ↦ by simp [ceSignedCost]
  have hT_lip := (isLipschitzKernel_iff (ceConstKernel (PMF.pure 0)) 0).mpr fun _ _ _ _ ↦ by
    simp [ceConstKernel]
  have hdob := ceConstKernel_dob (PMF.pure 0)
  have hopen (μ : PMF (Fin 2)) (γSeq : ℕ → Fin 2 → PMF Unit) :
      infOpenCost (ceConstKernel (PMF.pure 0)) ceSignedCost β μ γSeq =
        meanFieldCost ceSignedCost μ (γSeq 0) + β / (1 - β) := by
    rw [infOpenCost_bellman _ hc_bd hβ0 hβ1 μ γSeq, ceConstKernel_step]; congr 1
    have hconst (t : ℕ) : meanFieldCost ceSignedCost
        (mfTrajOpen (ceConstKernel (PMF.pure 0)) (fun k ↦ γSeq (k + 1)) (PMF.pure 0) t)
        (γSeq (t + 1)) = 1 := by
      cases t with
      | zero => rw [mfTrajOpen_zero]; exact ceSignedCost_pure0 _
      | succ t => rw [mfTrajOpen_succ, ceConstKernel_step]; exact ceSignedCost_pure0 _
    rw [infOpenCost_def]; simp_rw [hconst, mul_one]
    rw [tsum_geometric_of_lt_one hβ0 hβ1, div_eq_mul_inv]
  have hopt_eq (μ : PMF (Fin 2)) (v₀ : ℝ) (hv₀ : ∀ γ, meanFieldCost ceSignedCost μ γ = v₀) :
      infOptCost (ceConstKernel (PMF.pure 0)) ceSignedCost β μ = v₀ + β / (1 - β) := by
    rw [infOptCost_def]
    have heq : {v | ∃ γSeq, v = infOpenCost (ceConstKernel (PMF.pure 0)) ceSignedCost β μ γSeq} =
        {v₀ + β / (1 - β)} := by
      ext v; exact ⟨fun ⟨γSeq, h⟩ ↦ h ▸ by rw [hopen, hv₀]; rfl,
        fun h ↦ h ▸ ⟨fun _ _ ↦ PMF.pure (), by rw [hopen, hv₀]⟩⟩
    rw [heq, csInf_singleton]
  have hdiff : |infOptCost (ceConstKernel (PMF.pure 0)) ceSignedCost β (PMF.pure 0) -
      infOptCost (ceConstKernel (PMF.pure 0)) ceSignedCost β (PMF.pure 1)| = 2 := by
    rw [hopt_eq (PMF.pure 0) 1 ceSignedCost_pure0, hopt_eq (PMF.pure 1) (-1) ceSignedCost_pure1,
      show 1 + β / (1 - β) - (-1 + β / (1 - β)) = (2 : ℝ) by ring]; norm_num
  have htv : pmfTvDist (PMF.pure (0 : Fin 2)) (PMF.pure (1 : Fin 2)) = 1 := by
    rw [pmfTvDist_fin_two]; simp
  refine ⟨hc_bd, hc_lip, hT_lip, hdob, hdiff, ?_⟩; rw [hdob, hdiff, htv]; norm_num

end ValueLipschitz

section OptimalStationaryPolicy

variable {X U : Type*}

/-- Existence of an optimal stationary policy `g : PMF X → X → PMF U` attaining `infOptCost`
uniformly across all initial distributions whenever `T` and `c` are Lipschitz in `μ` and
`0 ≤ β < 1` (without requiring `β * (K_f + mfcDobrushinCoeff T) < 1` or a separate boundedness
hypothesis on `c`). -/
theorem exists_optimal_stationary_policy [Fintype X] [Fintype U] [Nonempty U]
    {T : X → U → PMF X → PMF X} {c : X → U → PMF X → ℝ} {K_f K_c β : ℝ}
    (hT : IsLipschitzKernel T K_f) (hc : IsLipschitzCost c K_c) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∃ g : PMF X → X → PMF U, ∀ μ : PMF X, infPolicyCost T c β μ g = infOptCost T c β μ := by
  classical
  have hbd := hc.isBoundedCost_lipschitzCostBound
  let W := X → Convexity.StdSimplex ℝ U
  let toPolicy : W → X → PMF U := fun w x ↦ (isProbDist_weights (w x)).toPMF
  have hsurj (γ : X → PMF U) : ∃ w : W, toPolicy w = γ := by
    have hx (x : X) : ∃ t : Convexity.StdSimplex ℝ U, (t.weights : U → ℝ) = (γ x).toProbDist :=
      isProbDist_iff_mem_stdSimplex.mp (γ x).isProbDist_toProbDist
    refine ⟨fun x ↦ (hx x).choose, funext fun x ↦ ?_⟩
    have hw : (isProbDist_weights ((hx x).choose)).toPMF = ((γ x).isProbDist_toProbDist).toPMF := by
      ext u; rw [IsProbDist.toPMF_apply, IsProbDist.toPMF_apply, (hx x).choose_spec]
    exact hw.trans (γ x).toPMF_toProbDist
  have hcoord_cont (x : X) (u : U) : Continuous (fun w : W ↦ (w x).weights u) :=
    (continuous_apply u).comp
      ((Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ U).continuous.comp
        (continuous_apply x))
  have htoReal_pol (w : W) (x : X) (u : U) : ((toPolicy w x) u).toReal = (w x).weights u :=
    IsProbDist.toReal_toPMF_apply (isProbDist_weights (w x)) u
  have hcost_cont (μ : PMF X) : Continuous (fun w : W ↦ meanFieldCost c μ (toPolicy w)) := by
    have heq : (fun w : W ↦ meanFieldCost c μ (toPolicy w)) = fun w : W ↦
        ∑ x : X, (μ x).toReal * ∑ u : U, (w x).weights u * c x u μ := funext fun w ↦ by
      rw [meanFieldCost_def]; exact Finset.sum_congr rfl fun x _ ↦ by
        congr 1; exact Finset.sum_congr rfl fun u _ ↦ by rw [htoReal_pol]
    rw [heq]; refine continuous_finsetSum _ fun x _ ↦ continuous_const.mul ?_
    exact continuous_finsetSum _ fun u _ ↦ (hcoord_cont x u).mul continuous_const
  have hstep_coord_cont (μ : PMF X) (y : X) :
      Continuous (fun w : W ↦ (meanFieldStep T μ (toPolicy w) y).toReal) := by
    have heq : (fun w : W ↦ (meanFieldStep T μ (toPolicy w) y).toReal) = fun w : W ↦
        ∑ x : X, (μ x).toReal * ∑ u : U, (w x).weights u * (T x u μ y).toReal := funext fun w ↦ by
      rw [meanFieldStep_def, PMF.bind_apply, tsum_fintype,
        ENNReal.toReal_sum fun x _ ↦ ENNReal.mul_ne_top (μ.apply_ne_top x)
          ((policyStepKernel T μ (toPolicy w) x).apply_ne_top y)]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [ENNReal.toReal_mul, toReal_policyStepKernel_apply]
      congr 1; exact Finset.sum_congr rfl fun u _ ↦ by rw [htoReal_pol]
    rw [heq]; refine continuous_finsetSum _ fun x _ ↦ continuous_const.mul ?_
    exact continuous_finsetSum _ fun u _ ↦ (hcoord_cont x u).mul continuous_const
  have hV_cont (μ : PMF X) :
      Continuous (fun w : W ↦ infOptCost T c β (meanFieldStep T μ (toPolicy w))) := by
    rw [continuous_iff_continuousAt]; intro w₀; rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := exists_delta_abs_infOptCost_sub_lt hT hc hβ0 hβ1 hε
    have hd_cont : Continuous (fun w : W ↦
        pmfTvDist (meanFieldStep T μ (toPolicy w)) (meanFieldStep T μ (toPolicy w₀))) := by
      have heq : (fun w : W ↦
          pmfTvDist (meanFieldStep T μ (toPolicy w)) (meanFieldStep T μ (toPolicy w₀))) =
          fun w : W ↦ (1 / 2 : ℝ) * ∑ y : X, |(meanFieldStep T μ (toPolicy w) y).toReal -
            (meanFieldStep T μ (toPolicy w₀) y).toReal| := funext fun _ ↦ pmfTvDist_def _ _
      rw [heq]; exact continuous_const.mul
        (continuous_finsetSum _ fun y _ ↦ ((hstep_coord_cont μ y).sub continuous_const).abs)
    have hev := hd_cont.continuousAt.eventually (gt_mem_nhds (by dsimp only; rwa [pmfTvDist_self]))
    exact hev.mono fun w hw ↦ by rw [Real.dist_eq]; exact hδ _ _ hw
  have hmin (μ : PMF X) : ∃ γ : X → PMF U,
      meanFieldCost c μ γ + β * infOptCost T c β (meanFieldStep T μ γ) = infOptCost T c β μ := by
    let f : W → ℝ := fun w ↦
      meanFieldCost c μ (toPolicy w) + β * infOptCost T c β (meanFieldStep T μ (toPolicy w))
    have hf_cont : Continuous f := (hcost_cont μ).add (continuous_const.mul (hV_cont μ))
    have : Nonempty W := ⟨fun _ ↦ Convexity.StdSimplex.single (Classical.arbitrary U)⟩
    obtain ⟨w₀, _, hw₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf_cont.continuousOn
    refine ⟨toPolicy w₀, le_antisymm ?_ (infOptCost_le_bellman T hbd hβ0 hβ1 μ (toPolicy w₀))⟩
    rw [infOptCost_bellman T hbd hβ0 hβ1 μ]
    refine le_csInf ⟨_, ⟨fun _ ↦ PMF.pure (Classical.arbitrary U), rfl⟩⟩ ?_
    rintro _ ⟨γ, rfl⟩; obtain ⟨w, rfl⟩ := hsurj γ; exact hw₀ (Set.mem_univ w)
  exact ⟨fun μ ↦ (hmin μ).choose, fun μ ↦
    infPolicyCost_eq_infOptCost_of_bellman T hbd hβ0 hβ1 (fun ν ↦ (hmin ν).choose_spec) μ⟩

/-- When `T` and `c` are Lipschitz in `μ` and `0 ≤ β < 1`, the stationary optimal value equals
the general open-loop optimal value: `infOptStationaryCost T c β μ = infOptCost T c β μ`. -/
theorem infOptStationaryCost_eq_infOptCost [Fintype X] [Fintype U] [Nonempty U]
    {T : X → U → PMF X → PMF X} {c : X → U → PMF X → ℝ} {K_f K_c β : ℝ}
    (hT : IsLipschitzKernel T K_f) (hc : IsLipschitzCost c K_c)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (μ : PMF X) :
    infOptStationaryCost T c β μ = infOptCost T c β μ := by
  have hbd : IsBoundedCost c (lipschitzCostBound c K_c) := hc.isBoundedCost_lipschitzCostBound
  obtain ⟨g, hg⟩ := exists_optimal_stationary_policy hT hc hβ0 hβ1
  refine le_antisymm ?_ (infOptCost_le_infOptStationaryCost T hbd hβ0 hβ1 μ)
  exact (infOptStationaryCost_le_infPolicyCost T hbd hβ0 hβ1 μ g).trans_eq (hg μ)

end OptimalStationaryPolicy

end Papers.arxiv_2408_00991

end
