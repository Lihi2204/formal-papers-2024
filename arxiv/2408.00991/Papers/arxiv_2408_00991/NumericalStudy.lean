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

public import Papers.arxiv_2408_00991.IndependentLearning
public import Papers.arxiv_2408_00991.InfinitePopulationError

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Numerical Study: Binary Taxi Service Model

Formalization of the Section 5 binary taxi service numerical study from Erhan Bayraktar and
Ali D. Kara, *Learning with Linear Function Approximations in Mean-Field Control*,
`arXiv:2408.00991` (JMLR 26 (2025), 1--38).

## Main declarations

- **Binary taxi model & regularity**: `taxiR`, `taxiS`, `taxiBeta`, `taxiCost`, `taxiProb1`,
  `taxiKernel`, `taxi_regularity`, `taxi_inf_lipschitz_and_opt`.
- **Polynomial exact recovery vs. 6-bin discretization**: `taxiQuadBasis`, `taxiPolyBasis`,
  `taxiQuadTheta`, `taxiQuadQ`, `taxiPolyTheta`, `taxiPolyQ`, `taxi_exact_linear_repr`,
  `taxiTrainSeq`, `taxi_coord_exact_recovery`, `taxiPolyBasis_linearIndependent_Icc`, `taxiBins`,
  `taxiDisc_uniform_error_of_measure`, `taxiDisc_uniform_error`, `taxiDisc_not_exact`.
- **Independent vs. common-noise exploration**: `taxiGammaUnif`, `taxiGammaCommon`,
  `taxi_indep_explore_collapse`, `taxi_commonNoise_exploration_contrast`.
-/

public section

namespace Papers.arxiv_2408_00991

noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix Topology

section TaxiModel

/-- Relocation movement cost parameter `R = 1` in the Section 5 taxi service model. -/
def taxiR : ℝ := 1
/-- Non-surge lost-earnings cost parameter `S = 7` in the Section 5 taxi service model. -/
def taxiS : ℝ := 7
/-- Discount factor `β = 0.7` in the Section 5 taxi service model. -/
def taxiBeta : ℝ := 7 / 10

lemma taxiR_def : taxiR = 1 := (rfl)
lemma taxiS_def : taxiS = 7 := (rfl)
lemma taxiBeta_def : taxiBeta = 7 / 10 := (rfl)

/-- Stage-wise cost `c(x, u, μ) = S 1_{x=1} + R 1_{u=1} + 10 (μ(0) - 0.4)^2`. -/
def taxiCost (x u : Fin 2) (μ : PMF (Fin 2)) : ℝ :=
  (if x = 1 then taxiS else 0) + (if u = 1 then taxiR else 0) + 10 * ((μ 0).toReal - 2 / 5) ^ 2

lemma taxiCost_def (x u : Fin 2) (μ : PMF (Fin 2)) :
    taxiCost x u μ =
      (if x = 1 then taxiS else 0) + (if u = 1 then taxiR else 0) +
        10 * ((μ 0).toReal - 2 / 5) ^ 2 := (rfl)

/-- Next-step non-surge probability `Pr(X_{t+1} = 1 | x, u, μ)`. -/
def taxiProb1 (x u : Fin 2) (μ : PMF (Fin 2)) : ℝ :=
  if x = u then (7 / 10) * (μ 0).toReal + 1 / 5 else 4 / 5

lemma taxiProb1_def (x u : Fin 2) (μ : PMF (Fin 2)) :
    taxiProb1 x u μ = if x = u then (7 / 10) * (μ 0).toReal + 1 / 5 else 4 / 5 := (rfl)

/-- Binary taxi transition kernel `T(· | x, u, μ) = Bernoulli(1 - taxiProb1 x u μ)`. -/
def taxiKernel (x u : Fin 2) (μ : PMF (Fin 2)) : PMF (Fin 2) :=
  bernoulliPMF (1 - taxiProb1 x u μ)

lemma taxiKernel_def (x u : Fin 2) (μ : PMF (Fin 2)) :
    taxiKernel x u μ = bernoulliPMF (1 - taxiProb1 x u μ) := (rfl)

private lemma pmf_fin2_zero_mem_Icc (μ : PMF (Fin 2)) : 0 ≤ (μ 0).toReal ∧ (μ 0).toReal ≤ 1 :=
  ⟨ENNReal.toReal_nonneg,
    (ENNReal.toReal_mono ENNReal.one_ne_top (μ.coe_le_one 0)).trans_eq ENNReal.toReal_one⟩

private lemma pmf_fin2_one_eq (μ : PMF (Fin 2)) : (μ 1).toReal = 1 - (μ 0).toReal := by
  have hsum := μ.sum_toReal_eq_one; rw [Fin.sum_univ_two] at hsum; linarith

private lemma pmf_fin2_eq_of_zero_eq {μ ν : PMF (Fin 2)}
    (h : (μ 0).toReal = (ν 0).toReal) : μ = ν := by
  ext j; refine (ENNReal.toReal_eq_toReal_iff' (μ.apply_ne_top j) (ν.apply_ne_top j)).mp ?_
  rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
  · exact h
  · rw [pmf_fin2_one_eq, pmf_fin2_one_eq, h]

private lemma pmf_fin2_eq_bernoulliPMF {μ : PMF (Fin 2)} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (h : (μ 0).toReal = p) : μ = bernoulliPMF p :=
  pmf_fin2_eq_of_zero_eq (by rw [h, toReal_bernoulliPMF_zero hp0 hp1])

/-- Uniform probability bounds `1 / 5 ≤ taxiProb1 x u μ ≤ 9 / 10`. -/
lemma taxiProb1_bounds (x u : Fin 2) (μ : PMF (Fin 2)) :
    1 / 5 ≤ taxiProb1 x u μ ∧ taxiProb1 x u μ ≤ 9 / 10 := by
  have hμ := pmf_fin2_zero_mem_Icc μ; rw [taxiProb1_def]
  split_ifs <;> exact ⟨by linarith, by linarith⟩

/-- Surge-zone next-step probability `(taxiKernel x u μ 0).toReal = 1 - taxiProb1 x u μ`. -/
@[simp] lemma toReal_taxiKernel_zero (x u : Fin 2) (μ : PMF (Fin 2)) :
    (taxiKernel x u μ 0).toReal = 1 - taxiProb1 x u μ :=
  let h := taxiProb1_bounds x u μ
  by rw [taxiKernel_def, toReal_bernoulliPMF_zero (by linarith) (by linarith)]

/-- Non-surge next-step probability `(taxiKernel x u μ 1).toReal = taxiProb1 x u μ`. -/
@[simp] lemma toReal_taxiKernel_one (x u : Fin 2) (μ : PMF (Fin 2)) :
    (taxiKernel x u μ 1).toReal = taxiProb1 x u μ :=
  let h := taxiProb1_bounds x u μ
  by rw [taxiKernel_def, toReal_bernoulliPMF_one (by linarith) (by linarith)]; ring

/-- Uniform entrywise positivity `(taxiKernel x u μ y).toReal ≥ 1 / 10`. -/
lemma toReal_taxiKernel_ge (x u : Fin 2) (μ : PMF (Fin 2)) (y : Fin 2) :
    (1 / 10 : ℝ) ≤ (taxiKernel x u μ y).toReal := by
  have hbd := taxiProb1_bounds x u μ
  rcases Fin.exists_fin_two.mp ⟨y, rfl⟩ with rfl | rfl <;>
    [rw [toReal_taxiKernel_zero]; rw [toReal_taxiKernel_one]] <;> linarith

/-- Regularity constants of the binary taxi model: `K_f = 7/10`, `δ_T = 3/5`,
`β (K_f + δ_T) = 91/100 < 1`, `K_c = 12`, and `0 ≤ c ≤ 58/5`. -/
theorem taxi_regularity :
    IsLipschitzKernel taxiKernel (7 / 10) ∧ mfcDobrushinCoeff taxiKernel = 3 / 5 ∧
    taxiBeta * (7 / 10 + mfcDobrushinCoeff taxiKernel) = 91 / 100 ∧
    taxiBeta * (7 / 10 + mfcDobrushinCoeff taxiKernel) < 1 ∧ IsLipschitzCost taxiCost 12 ∧
    ∀ x u μ, 0 ≤ taxiCost x u μ ∧ taxiCost x u μ ≤ 58 / 5 := by
  have hKf : IsLipschitzKernel taxiKernel (7 / 10) :=
    (isLipschitzKernel_iff _ _).mpr fun x u μ μ' ↦ by
      rw [pmfTvDist_fin_two, pmfTvDist_fin_two, toReal_taxiKernel_zero, toReal_taxiKernel_zero,
        taxiProb1_def, taxiProb1_def]
      split_ifs
      · rw [show 1 - (7 / 10 * (μ 0).toReal + 1 / 5) - (1 - (7 / 10 * (μ' 0).toReal + 1 / 5)) =
          -(7 / 10) * ((μ 0).toReal - (μ' 0).toReal) by ring,
          abs_mul, abs_neg, abs_of_nonneg (by norm_num)]
      · simp
  have hdob : mfcDobrushinCoeff taxiKernel = 3 / 5 := by
    refine le_antisymm ?_ ?_
    · rw [mfcDobrushinCoeff_def]
      refine csSup_le ⟨0, PMF.pure 0, fun _ ↦ PMF.pure 0, 0, 0, (pmfTvDist_self _).symm⟩ ?_
      rintro _ ⟨μ, γ, x, x', rfl⟩
      have hpol (z : Fin 2) : (policyStepKernel taxiKernel μ γ z 0).toReal = 1 / 5 +
          (if z = 0 then (γ 0 0).toReal else (γ 1 1).toReal) *
            (3 / 5 - 7 / 10 * (μ 0).toReal) := by
        rw [toReal_policyStepKernel_apply, Fin.sum_univ_two, toReal_taxiKernel_zero,
          toReal_taxiKernel_zero, taxiProb1_def, taxiProb1_def]
        have h0 := pmf_fin2_one_eq (γ 0); have h1 := pmf_fin2_one_eq (γ 1)
        rcases Fin.exists_fin_two.mp ⟨z, rfl⟩ with rfl | rfl <;>
          [simp only [↓reduceIte, zero_ne_one]; simp only [one_ne_zero, ↓reduceIte]] <;> linarith
      rw [pmfTvDist_fin_two, hpol x, hpol x']
      rw [show (1 / 5 + (if x = 0 then (γ 0 0).toReal else (γ 1 1).toReal) *
            (3 / 5 - 7 / 10 * (μ 0).toReal)) -
          (1 / 5 + (if x' = 0 then (γ 0 0).toReal else (γ 1 1).toReal) *
            (3 / 5 - 7 / 10 * (μ 0).toReal)) =
          ((if x = 0 then (γ 0 0).toReal else (γ 1 1).toReal) -
            (if x' = 0 then (γ 0 0).toReal else (γ 1 1).toReal)) *
            (3 / 5 - 7 / 10 * (μ 0).toReal) by ring, abs_mul]
      have ha := pmf_fin2_zero_mem_Icc (γ 0); have hb := pmf_fin2_zero_mem_Icc (γ 1)
      have hb1 := pmf_fin2_one_eq (γ 1); have hμ := pmf_fin2_zero_mem_Icc μ
      exact (mul_le_mul (abs_le.mpr ⟨by split_ifs <;> linarith, by split_ifs <;> linarith⟩)
        (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    · have hpt : pmfTvDist (policyStepKernel taxiKernel (PMF.pure 1) (fun _ ↦ PMF.pure 0) 0)
          (policyStepKernel taxiKernel (PMF.pure 1) (fun _ ↦ PMF.pure 0) 1) = 3 / 5 := by
        rw [pmfTvDist_fin_two, toReal_policyStepKernel_apply, toReal_policyStepKernel_apply,
          Fin.sum_univ_two, Fin.sum_univ_two]
        simp [toReal_taxiKernel_zero, taxiProb1_def]; norm_num
      exact hpt ▸ pmfTvDist_policyStepKernel_le taxiKernel (PMF.pure 1) (fun _ ↦ PMF.pure 0) 0 1
  have hKc : IsLipschitzCost taxiCost 12 := (isLipschitzCost_iff _ _).mpr fun x u μ μ' ↦ by
    rw [taxiCost_def, taxiCost_def, pmfTvDist_fin_two]
    have hμ := pmf_fin2_zero_mem_Icc μ; have hμ' := pmf_fin2_zero_mem_Icc μ'
    rw [show ((if x = 1 then taxiS else 0) + (if u = 1 then taxiR else 0) +
          10 * ((μ 0).toReal - 2 / 5) ^ 2) - ((if x = 1 then taxiS else 0) +
          (if u = 1 then taxiR else 0) + 10 * ((μ' 0).toReal - 2 / 5) ^ 2) =
        10 * ((μ 0).toReal + (μ' 0).toReal - 4 / 5) * ((μ 0).toReal - (μ' 0).toReal) by ring,
      abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _)
  have hbd : ∀ x u μ, 0 ≤ taxiCost x u μ ∧ taxiCost x u μ ≤ 58 / 5 := fun x u μ ↦ by
    have hμ := pmf_fin2_zero_mem_Icc μ
    have hsq : 0 ≤ ((μ 0).toReal - 2 / 5) ^ 2 ∧ ((μ 0).toReal - 2 / 5) ^ 2 ≤ 9 / 25 :=
      ⟨sq_nonneg _, by nlinarith⟩
    rw [taxiCost_def, taxiS_def, taxiR_def]; split_ifs <;> exact ⟨by linarith, by linarith⟩
  exact ⟨hKf, hdob, by rw [taxiBeta_def, hdob]; norm_num,
    by rw [taxiBeta_def, hdob]; norm_num, hKc, hbd⟩

/-- Existence of an optimal stationary policy and Lipschitz regularity of `infOptCost` with exact
constant `2360 / 9 = (58 / 5 + 12) / (1 - 91 / 100)` for the binary taxi service model. -/
theorem taxi_inf_lipschitz_and_opt :
    (∃ g : PMF (Fin 2) → Fin 2 → PMF (Fin 2),
      ∀ μ : PMF (Fin 2),
        infPolicyCost taxiKernel taxiCost taxiBeta μ g =
          infOptCost taxiKernel taxiCost taxiBeta μ) ∧
    (∀ μ μ' : PMF (Fin 2),
      |infOptCost taxiKernel taxiCost taxiBeta μ -
        infOptCost taxiKernel taxiCost taxiBeta μ'| ≤ (2360 / 9) * pmfTvDist μ μ') := by
  obtain ⟨hKf, _, hprod, hlt, hKc, hbd⟩ := taxi_regularity
  have hβ0 : 0 ≤ taxiBeta := by rw [taxiBeta_def]; norm_num
  have hβ1 : taxiBeta < 1 := by rw [taxiBeta_def]; norm_num
  refine ⟨exists_optimal_stationary_policy hKf hKc hβ0 hβ1, fun μ μ' ↦ ?_⟩
  have hlip := abs_infOptCost_sub_le_of_nonneg hKf hKc hbd hβ0 hβ1 hlt μ μ'
  rwa [hprod, show (58 / 5 + 12 : ℝ) / (1 - 91 / 100) = 2360 / 9 by norm_num] at hlip

end TaxiModel

section BasisAndDiscretization

/-- Three-term quadratic feature basis `[1, μ(0), μ(0)^2]`. -/
def taxiQuadBasis (μ : PMF (Fin 2)) : Fin 3 → ℝ := ![1, (μ 0).toReal, (μ 0).toReal ^ 2]

/-- Six-term Section 5 feature basis `[1, μ(0), μ(0)^2, μ(0)^3, sin(μ(0)), cos(μ(0))]`. -/
def taxiPolyBasis (μ : PMF (Fin 2)) : Fin 6 → ℝ :=
  ![1, (μ 0).toReal, (μ 0).toReal ^ 2, (μ 0).toReal ^ 3,
    Real.sin (μ 0).toReal, Real.cos (μ 0).toReal]

lemma taxiQuadBasis_def (μ : PMF (Fin 2)) :
    taxiQuadBasis μ = ![1, (μ 0).toReal, (μ 0).toReal ^ 2] := (rfl)

lemma taxiPolyBasis_def (μ : PMF (Fin 2)) :
    taxiPolyBasis μ = ![1, (μ 0).toReal, (μ 0).toReal ^ 2, (μ 0).toReal ^ 3,
      Real.sin (μ 0).toReal, Real.cos (μ 0).toReal] := (rfl)

/-- Uniform feature bound `|taxiQuadBasis μ k| ≤ 1`. -/
lemma abs_taxiQuadBasis_le_one (μ : PMF (Fin 2)) (k : Fin 3) : |taxiQuadBasis μ k| ≤ 1 := by
  have hμ := pmf_fin2_zero_mem_Icc μ
  fin_cases k <;> simp [taxiQuadBasis_def, abs_of_nonneg, hμ.1, hμ.2, pow_le_one₀]

/-- Uniform feature bound `|taxiPolyBasis μ k| ≤ 1` (boundedness assumption on features). -/
lemma abs_taxiPolyBasis_le_one (μ : PMF (Fin 2)) (k : Fin 6) : |taxiPolyBasis μ k| ≤ 1 := by
  have hμ := pmf_fin2_zero_mem_Icc μ
  fin_cases k <;> simp [taxiPolyBasis_def, abs_of_nonneg, hμ.1, hμ.2, pow_le_one₀,
    Real.abs_sin_le_one, Real.abs_cos_le_one]

/-- Exact cost regression vector for `taxiQuadBasis`. -/
def taxiQuadTheta (x u : Fin 2) : Fin 3 → ℝ :=
  ![(if x = 1 then taxiS else 0) + (if u = 1 then taxiR else 0) + 8 / 5, -8, 10]

/-- Exact transition kernel matrix for `taxiQuadBasis`. -/
def taxiQuadQ (x u : Fin 2) : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun k j ↦ match k.val, j.val with
    | 0, 0 => if x = u then 4 / 5 else 1 / 5 | 0, 1 => if x = u then 1 / 5 else 4 / 5
    | 1, 0 => if x = u then -(7 / 10) else 0 | 1, 1 => if x = u then 7 / 10 else 0
    | _, _ => 0

/-- Exact cost regression vector for `taxiPolyBasis`. -/
def taxiPolyTheta (x u : Fin 2) : Fin 6 → ℝ :=
  ![(if x = 1 then taxiS else 0) + (if u = 1 then taxiR else 0) + 8 / 5, -8, 10, 0, 0, 0]

/-- Exact transition kernel matrix for `taxiPolyBasis`. -/
def taxiPolyQ (x u : Fin 2) : Matrix (Fin 6) (Fin 2) ℝ :=
  Matrix.of fun k j ↦ if hk : k.val < 3 then taxiQuadQ x u ⟨k.val, hk⟩ j else 0

/-- Exact linear representation of `taxiCost` and `taxiKernel` under both `taxiQuadBasis` and
`taxiPolyBasis`. -/
theorem taxi_exact_linear_repr (x u : Fin 2) (μ : PMF (Fin 2)) :
    taxiCost x u μ = ∑ k, taxiQuadBasis μ k * taxiQuadTheta x u k ∧
    taxiCost x u μ = ∑ k, taxiPolyBasis μ k * taxiPolyTheta x u k ∧
    (∀ j, (taxiKernel x u μ j).toReal = ∑ k, taxiQuadBasis μ k * taxiQuadQ x u k j) ∧
    (∀ j, (taxiKernel x u μ j).toReal = ∑ k, taxiPolyBasis μ k * taxiPolyQ x u k j) := by
  have hTQ : ∀ j, (taxiKernel x u μ j).toReal = ∑ k, taxiQuadBasis μ k * taxiQuadQ x u k j := by
    intro j; rw [Fin.sum_univ_three]
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;>
      · simp only [toReal_taxiKernel_zero, toReal_taxiKernel_one, taxiProb1_def,
          taxiQuadBasis_def, taxiQuadQ, Matrix.of_apply, Fin.val_zero, Fin.val_one,
          Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        split_ifs <;> ring
  refine ⟨by rw [taxiCost_def, Fin.sum_univ_three]; simp [taxiQuadBasis_def, taxiQuadTheta]; ring,
    by rw [taxiCost_def, Fin.sum_univ_six]; simp [taxiPolyBasis_def, taxiPolyTheta]; ring,
    hTQ, fun j ↦ by
      rw [hTQ j, Fin.sum_univ_six, Fin.sum_univ_three]
      simp [taxiPolyBasis_def, taxiQuadBasis_def, taxiPolyQ]⟩

/-- Concrete 4-point training sequence `![δ₀, δ₁, uniformFin2, Bernoulli(1/4)]`. -/
def taxiTrainSeq : Fin 4 → PMF (Fin 2) :=
  ![PMF.pure 0, PMF.pure 1, uniformFin2, bernoulliPMF (1 / 4)]

/-- Exact coordinated least-squares model recovery (`λ = 0`) for `taxiQuadBasis` on
`taxiTrainSeq`, yielding exact attainment of `infOptCost` via closed-loop and open-loop error
bounds. -/
theorem taxi_coord_exact_recovery :
    let Φ : Fin 2 → Fin 2 → PMF (Fin 2) → Fin 3 → ℝ := fun _ _ ↦ taxiQuadBasis
    let μTrain := posTrainingSeq taxiTrainSeq
    let cHat : Fin 2 → Fin 2 → PMF (Fin 2) → ℝ :=
      fun x u μ ↦ ∑ k, Φ x u μ k * coordLsCoeff Φ taxiCost (μTrain x) x u k
    let THat : Fin 2 → Fin 2 → PMF (Fin 2) → PMF (Fin 2) := fun x u μ ↦
      simplexProj (fun j ↦ ∑ k, Φ x u μ k * coordLsKernel Φ taxiKernel (μTrain x) x u k j)
    (∀ x u, coordLsCoeff Φ taxiCost (μTrain x) x u = taxiQuadTheta x u ∧
      coordLsKernel Φ taxiKernel (μTrain x) x u = taxiQuadQ x u) ∧
    (∀ x u μ, cHat x u μ = taxiCost x u μ ∧ THat x u μ = taxiKernel x u μ) ∧
    IsModelMismatch taxiKernel THat taxiCost cHat 0 ∧
    ∀ gHat : PMF (Fin 2) → Fin 2 → PMF (Fin 2),
      (∀ μ, infPolicyCost THat cHat taxiBeta μ gHat = infOptCost THat cHat taxiBeta μ) →
      ∀ μ₀ : PMF (Fin 2),
        infPolicyCost taxiKernel taxiCost taxiBeta μ₀ gHat =
          infOptCost taxiKernel taxiCost taxiBeta μ₀ ∧
        infOpenCost taxiKernel taxiCost taxiBeta μ₀ (openLoopPolicySeq THat gHat μ₀) =
          infOptCost taxiKernel taxiCost taxiBeta μ₀ := by
  intro Φ μTrain cHat THat
  have hA : ∀ x u, LinearIndependent ℝ (coordDesignMatrix Φ (μTrain x) x u).col := by
    intro x u; rw [Fintype.linearIndependent_iff]; intro v hv
    have hpt (μ : PMF (Fin 2)) (hm : μ ∈ posTrainingSet taxiTrainSeq x) :
        v 0 + v 1 * (μ 0).toReal + v 2 * (μ 0).toReal ^ 2 = 0 := by
      rw [← range_posTrainingSeq taxiTrainSeq x] at hm; obtain ⟨s, rfl⟩ := hm
      have h := congr_fun hv s
      simp only [Fin.sum_univ_three, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply,
        Matrix.col_apply, coordDesignMatrix_apply, smul_eq_mul, Φ, taxiQuadBasis_def,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
      linarith
    have e2 := hpt uniformFin2 ((mem_posTrainingSet_iff _ _ _).mpr ⟨⟨2, rfl⟩, by simp⟩)
    rw [toReal_uniformFin2_apply] at e2
    have e3 := hpt (bernoulliPMF (1 / 4)) ((mem_posTrainingSet_iff _ _ _).mpr ⟨⟨3, rfl⟩, by
      rcases Fin.exists_fin_two.mp ⟨x, rfl⟩ with rfl | rfl <;>
        [rw [toReal_bernoulliPMF_zero (by norm_num) (by norm_num)];
         rw [toReal_bernoulliPMF_one (by norm_num) (by norm_num)]] <;> norm_num⟩)
    rw [toReal_bernoulliPMF_zero (by norm_num) (by norm_num)] at e3
    have e01 : v 0 + v 1 * (if x = 0 then (1 : ℝ) else 0) +
        v 2 * (if x = 0 then (1 : ℝ) else 0) ^ 2 = 0 := by
      rcases Fin.exists_fin_two.mp ⟨x, rfl⟩ with rfl | rfl
      · simpa using hpt (PMF.pure 0) ((mem_posTrainingSet_iff _ _ _).mpr ⟨⟨0, rfl⟩, by simp⟩)
      · simpa using hpt (PMF.pure 1) ((mem_posTrainingSet_iff _ _ _).mpr ⟨⟨1, rfl⟩, by simp⟩)
    rcases Fin.exists_fin_two.mp ⟨x, rfl⟩ with rfl | rfl <;> norm_num at e01 <;>
      · have ⟨h0, h1, h2⟩ : v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 := ⟨by linarith, by linarith, by linarith⟩
        intro k; fin_cases k <;> assumption
  have hrec := posTrainingSeq_exact_linear_model_recovery taxiTrainSeq Φ hA
    (fun x u μ ↦ (taxi_exact_linear_repr x u μ).1)
    (fun x u μ j ↦ (taxi_exact_linear_repr x u μ).2.2.1 j)
  have hmodel : ∀ x u μ, cHat x u μ = taxiCost x u μ ∧ THat x u μ = taxiKernel x u μ :=
    fun x u μ ↦ ⟨(hrec x u).2.2.1 μ, (hrec x u).2.2.2.2 μ⟩
  have hmis : IsModelMismatch taxiKernel THat taxiCost cHat 0 :=
    (isModelMismatch_iff _ _ _ _ _).mpr ⟨fun x u μ ↦ by rw [(hmodel x u μ).1, sub_self, abs_zero],
      fun x u μ ↦ by rw [(hmodel x u μ).2, pmfTvDist_self]⟩
  obtain ⟨hKf, _, _, hlt, hKc, hbd⟩ := taxi_regularity
  have hbc : IsBoundedCost taxiCost (58 / 5) := (isBoundedCost_iff taxiCost (58 / 5)).mpr
    fun x u μ ↦ abs_le.mpr ⟨by linarith [(hbd x u μ).1], (hbd x u μ).2⟩
  have hβ0 : 0 ≤ taxiBeta := by rw [taxiBeta_def]; norm_num
  have hβ1 : taxiBeta < 1 := by rw [taxiBeta_def]; norm_num
  refine ⟨fun x u ↦ ⟨(hrec x u).1, (hrec x u).2.1⟩, hmodel, hmis, fun gHat hgHat μ₀ ↦ ?_⟩
  have hcl := closed_loop_inf_error_bound_of_nonneg hKf hKc (by norm_num) hbd hmis
    hβ0 hβ1 hlt gHat hgHat μ₀
  have hol := open_loop_inf_error_bound_of_nonneg hKf (by norm_num) hKc (by norm_num) hbd hmis
    hβ0 hβ1 hlt gHat μ₀ (hgHat μ₀)
  simp only [mul_zero, zero_mul] at hcl hol
  have hle1 : infOptCost taxiKernel taxiCost taxiBeta μ₀ ≤
      infPolicyCost taxiKernel taxiCost taxiBeta μ₀ gHat := by
    rw [infPolicyCost_eq_infOpenCost]
    exact infOptCost_le_infOpenCost taxiKernel hbc hβ0 hβ1 μ₀ _
  have hle2 := infOptCost_le_infOpenCost taxiKernel hbc hβ0 hβ1 μ₀
    (openLoopPolicySeq THat gHat μ₀)
  exact ⟨by linarith, by linarith⟩

private lemma deriv_eq_zero_on_Ioo {f : ℝ → ℝ} (hf : ∀ t ∈ Set.Ioo (0 : ℝ) 1, f t = 0)
    (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) : deriv f t = 0 := by
  have hev : f =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) hf
  rw [hev.deriv_eq, deriv_const]

/-- Linear independence of `taxiPolyBasis` on `{bernoulliPMF t | t ∈ [0, 1]}`. -/
theorem taxiPolyBasis_linearIndependent_Icc (w : Fin 6 → ℝ)
    (hw : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∑ k : Fin 6, w k * taxiPolyBasis (bernoulliPMF t) k = 0) :
    w = 0 := by
  let g0 : ℝ → ℝ := fun t ↦
    w 0 + w 1 * t + w 2 * t ^ 2 + w 3 * t ^ 3 + w 4 * Real.sin t + w 5 * Real.cos t
  let g1 : ℝ → ℝ := fun t ↦
    w 1 + 2 * w 2 * t + 3 * w 3 * t ^ 2 + w 4 * Real.cos t - w 5 * Real.sin t
  let g2 : ℝ → ℝ := fun t ↦ 2 * w 2 + 6 * w 3 * t - w 4 * Real.sin t - w 5 * Real.cos t
  let g3 : ℝ → ℝ := fun t ↦ 6 * w 3 - w 4 * Real.cos t + w 5 * Real.sin t
  let g4 : ℝ → ℝ := fun t ↦ w 4 * Real.sin t + w 5 * Real.cos t
  let g5 : ℝ → ℝ := fun t ↦ w 4 * Real.cos t - w 5 * Real.sin t
  have hg0 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, g0 t = 0 := fun t ht ↦ by
    have hsum := hw t ⟨ht.1.le, ht.2.le⟩; rw [Fin.sum_univ_six] at hsum
    simpa [g0, taxiPolyBasis_def, toReal_bernoulliPMF_zero ht.1.le ht.2.le, mul_comm] using hsum
  have hd01 : ∀ t, deriv g0 t = g1 t := fun t ↦ HasDerivAt.deriv <|
    ((((((hasDerivAt_const t (w 0)).fun_add ((hasDerivAt_id' t).const_mul (w 1))).fun_add
      ((hasDerivAt_pow 2 t).const_mul (w 2))).fun_add ((hasDerivAt_pow 3 t).const_mul
        (w 3))).fun_add ((Real.hasDerivAt_sin t).const_mul (w 4))).fun_add
      ((Real.hasDerivAt_cos t).const_mul (w 5))).congr_deriv (by ring)
  have hd12 : ∀ t, deriv g1 t = g2 t := fun t ↦ HasDerivAt.deriv <|
    (((((hasDerivAt_const t (w 1)).fun_add ((hasDerivAt_id' t).const_mul (2 * w 2))).fun_add
      ((hasDerivAt_pow 2 t).const_mul (3 * w 3))).fun_add
      ((Real.hasDerivAt_cos t).const_mul (w 4))).fun_sub
      ((Real.hasDerivAt_sin t).const_mul (w 5))).congr_deriv (by ring)
  have hd23 : ∀ t, deriv g2 t = g3 t := fun t ↦ HasDerivAt.deriv <|
    ((((hasDerivAt_const t (2 * w 2)).fun_add ((hasDerivAt_id' t).const_mul (6 * w 3))).fun_sub
      ((Real.hasDerivAt_sin t).const_mul (w 4))).fun_sub
      ((Real.hasDerivAt_cos t).const_mul (w 5))).congr_deriv (by ring)
  have hd34 : ∀ t, deriv g3 t = g4 t := fun t ↦ HasDerivAt.deriv <|
    (((hasDerivAt_const t (6 * w 3)).fun_sub ((Real.hasDerivAt_cos t).const_mul (w 4))).fun_add
      ((Real.hasDerivAt_sin t).const_mul (w 5))).congr_deriv (by ring)
  have hd45 : ∀ t, deriv g4 t = g5 t := fun t ↦ HasDerivAt.deriv <|
    (((Real.hasDerivAt_sin t).const_mul (w 4)).fun_add
      ((Real.hasDerivAt_cos t).const_mul (w 5))).congr_deriv (by ring)
  have hg1 := fun t ht ↦ (hd01 t).symm.trans (deriv_eq_zero_on_Ioo hg0 t ht)
  have hg2 := fun t ht ↦ (hd12 t).symm.trans (deriv_eq_zero_on_Ioo hg1 t ht)
  have hg3 := fun t ht ↦ (hd23 t).symm.trans (deriv_eq_zero_on_Ioo hg2 t ht)
  have hg4 := fun t ht ↦ (hd34 t).symm.trans (deriv_eq_zero_on_Ioo hg3 t ht)
  have hg5 := fun t ht ↦ (hd45 t).symm.trans (deriv_eq_zero_on_Ioo hg4 t ht)
  have hmid : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have e4 := hg4 (1 / 2) hmid; have e5 := hg5 (1 / 2) hmid
  dsimp only [g4, g5] at e4 e5; have hsc := Real.sin_sq_add_cos_sq (1 / 2)
  have hw4 : w 4 = 0 := by
    linear_combination Real.sin (1 / 2) * e4 + Real.cos (1 / 2) * e5 - w 4 * hsc
  have hw5 : w 5 = 0 := by
    linear_combination Real.cos (1 / 2) * e4 - Real.sin (1 / 2) * e5 - w 5 * hsc
  have e3 := hg3 (1 / 2) hmid; have e2 := hg2 (1 / 2) hmid
  have e1 := hg1 (1 / 2) hmid; have e0 := hg0 (1 / 2) hmid
  dsimp only [g3, g2, g1, g0] at e3 e2 e1 e0; rw [hw4, hw5] at e3 e2 e1 e0
  have ⟨hw0, hw1, hw2, hw3⟩ : w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0 ∧ w 3 = 0 :=
    ⟨by linarith, by linarith, by linarith, by linarith⟩
  ext k; fin_cases k <;> assumption

/-- Six-bin uniform partition of `PMF (Fin 2)` by `(μ 0).toReal ∈ [0, 1]`. -/
def taxiBins (i : Fin 6) : Set (PMF (Fin 2)) :=
  if i.val < 5 then
    {μ | (i.val : ℝ) / 6 ≤ (μ 0).toReal ∧ (μ 0).toReal < ((i.val : ℝ) + 1) / 6}
  else {μ | (5 : ℝ) / 6 ≤ (μ 0).toReal ∧ (μ 0).toReal ≤ 1}

lemma taxiBins_def (i : Fin 6) :
    taxiBins i = if i.val < 5 then
      {μ | (i.val : ℝ) / 6 ≤ (μ 0).toReal ∧ (μ 0).toReal < ((i.val : ℝ) + 1) / 6}
    else {μ | (5 : ℝ) / 6 ≤ (μ 0).toReal ∧ (μ 0).toReal ≤ 1} := (rfl)

/-- Pairwise disjointness of `taxiBins`. -/
lemma taxiBins_pairwise_disjoint : Pairwise (Disjoint on taxiBins) := fun i j hij ↦ by
  rw [Function.onFun, Set.disjoint_left]; intro μ hμi hμj
  fin_cases i <;> fin_cases j <;> simp_all [taxiBins_def] <;> linarith

/-- Coverage `⋃ i, taxiBins i = Set.univ`. -/
lemma taxiBins_iUnion_eq_univ : ⋃ i, taxiBins i = Set.univ := by
  ext μ; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  have hμ := pmf_fin2_zero_mem_Icc μ
  by_cases h5 : ⌊6 * (μ 0).toReal⌋₊ < 5
  · refine ⟨⟨⌊6 * (μ 0).toReal⌋₊, by omega⟩, ?_⟩
    rw [taxiBins_def]; split_ifs with hlt
    · have h1 := Nat.floor_le (show 0 ≤ 6 * (μ 0).toReal by linarith)
      have h2 := Nat.lt_floor_add_one (6 * (μ 0).toReal); exact ⟨by linarith, by linarith⟩
    · exact False.elim (hlt h5)
  · refine ⟨5, ?_⟩
    rw [taxiBins_def]; split_ifs with hlt
    · exact False.elim (Nat.not_lt.mpr le_rfl hlt)
    · have h1 : (5 : ℝ) ≤ ⌊6 * (μ 0).toReal⌋₊ := by exact_mod_cast Nat.le_of_not_lt h5
      have h2 := Nat.floor_le (show 0 ≤ 6 * (μ 0).toReal by linarith); exact ⟨by linarith, hμ.2⟩

/-- Each bin of `taxiBins` has `pmfTvDist` diameter at most `1 / 6`. -/
lemma taxiBins_diam (i : Fin 6) {μ ν : PMF (Fin 2)} (hμ : μ ∈ taxiBins i) (hν : ν ∈ taxiBins i) :
    pmfTvDist μ ν ≤ 1 / 6 := by
  rw [pmfTvDist_fin_two]
  fin_cases i <;> simp only [taxiBins_def, Nat.reduceLT, ↓reduceIte, Set.mem_ofPred_eq,
    lt_self_iff_false] at hμ hν <;> exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Uniform discretization approximation bounds (`≤ 2` cost mismatch and `≤ 7/60` kernel mismatch)
for any positive-bin-mass finite measure `P` making `μ ↦ (μ 0).toReal` measurable. -/
theorem taxiDisc_uniform_error_of_measure (m : MeasurableSpace (PMF (Fin 2)))
    (hm : @Measurable (PMF (Fin 2)) ℝ m _ (fun μ : PMF (Fin 2) ↦ (μ 0).toReal))
    (P : @Measure (PMF (Fin 2)) m) (hP : @IsFiniteMeasure (PMF (Fin 2)) m P)
    (hB_pos : ∀ i : Fin 6, 0 < (P (taxiBins i)).toReal) :
    ∀ (x u : Fin 2) (μ : PMF (Fin 2)),
      |taxiCost x u μ - ∑ i, discBasis taxiBins μ i *
        @discCostAvg (PMF (Fin 2)) m P 6 taxiBins (taxiCost x u) i| ≤ 2 ∧
      halfL1Dist (fun j ↦ (taxiKernel x u μ j).toReal) (fun j ↦ ∑ i, discBasis taxiBins μ i *
        @discKernelAvg (PMF (Fin 2)) (Fin 2) m P 6 taxiBins (taxiKernel x u) i j) ≤ 7 / 60 := by
  let _ := m
  have hB_meas : ∀ i : Fin 6, MeasurableSet (taxiBins i) := fun i ↦ by
    rw [taxiBins_def]; split_ifs
    · exact (hm measurableSet_Ici).inter (hm measurableSet_Iio)
    · exact (hm measurableSet_Ici).inter (hm measurableSet_Iic)
  obtain ⟨hKf, _, _, _, hKc, _⟩ := taxi_regularity
  intro x u μ
  have hc_meas : Measurable (taxiCost x u) :=
    measurable_const.add ((hm.sub measurable_const).pow_const 2 |>.const_mul 10)
  have hT_meas : ∀ j : Fin 2, Measurable (fun ν ↦ (taxiKernel x u ν j).toReal) := fun j ↦ by
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;>
      [simp_rw [toReal_taxiKernel_zero, taxiProb1_def];
       simp_rw [toReal_taxiKernel_one, taxiProb1_def]] <;>
      split_ifs <;> first
        | exact measurable_const
        | exact measurable_const.sub ((hm.const_mul (7 / 10)).add measurable_const)
        | exact (hm.const_mul (7 / 10)).add measurable_const
  have hres := uniform_error_discretization taxiBins_pairwise_disjoint taxiBins_iUnion_eq_univ
    hB_meas hB_pos pmfTvDist (by norm_num) (by norm_num) hc_meas hT_meas
    (fun ν ν' ↦ (isLipschitzCost_iff _ _).mp hKc x u ν ν')
    (fun ν ν' ↦ (isLipschitzKernel_iff _ _).mp hKf x u ν ν')
    (fun i ν hν ν' hν' ↦ taxiBins_diam i hν hν') μ
  norm_num at hres; exact hres

section LocalPMFFin2

@[instance_reducible]
private def pmfFin2MeasurableSpace : MeasurableSpace (PMF (Fin 2)) :=
  MeasurableSpace.comap (fun μ : PMF (Fin 2) ↦ fun j : Fin 2 ↦ (μ j).toReal) inferInstance

attribute [local instance] pmfFin2MeasurableSpace

private lemma measurable_pmfFin2_coord (j : Fin 2) :
    Measurable (fun μ : PMF (Fin 2) ↦ (μ j).toReal) :=
  @Measurable.comp (PMF (Fin 2)) (Fin 2 → ℝ) ℝ pmfFin2MeasurableSpace MeasurableSpace.pi
    Real.measurableSpace (fun f ↦ f j) (fun μ j ↦ (μ j).toReal) (measurable_pi_apply j)
    (@measurable_iff_comap_le _ _ pmfFin2MeasurableSpace _ _ |>.mpr le_rfl)

/-- Concrete 6-point uniform training measure witness yielding 6-bin discretization error bounds
`≤ 2` on `taxiCost` and `≤ 7 / 60` on `taxiKernel`. -/
theorem taxiDisc_uniform_error :
    ∃ (m : MeasurableSpace (PMF (Fin 2))) (P : @Measure (PMF (Fin 2)) m)
      (_ : @IsProbabilityMeasure (PMF (Fin 2)) m P),
      (∀ i : Fin 6, (P (taxiBins i)).toReal = 1 / 6) ∧
      ∀ (x u : Fin 2) (μ : PMF (Fin 2)),
        |taxiCost x u μ - ∑ i, discBasis taxiBins μ i *
          @discCostAvg (PMF (Fin 2)) m P 6 taxiBins (taxiCost x u) i| ≤ 2 ∧
        halfL1Dist (fun j ↦ (taxiKernel x u μ j).toReal) (fun j ↦ ∑ i, discBasis taxiBins μ i *
          @discKernelAvg (PMF (Fin 2)) (Fin 2) m P 6 taxiBins (taxiKernel x u) i j) ≤ 7 / 60 := by
  let pt : Fin 6 → PMF (Fin 2) := fun i ↦ bernoulliPMF ((2 * (i.val : ℝ) + 1) / 12)
  let P : Measure (PMF (Fin 2)) :=
    Measure.sum fun i : Fin 6 ↦ (1 / 6 : ℝ≥0∞) • Measure.dirac (pt i)
  have hP_prob : IsProbabilityMeasure P := ⟨by
    rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    simp only [smul_apply, measure_univ, smul_eq_mul, mul_one, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul, one_div]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)⟩
  have hm0 := measurable_pmfFin2_coord 0
  have hB_meas : ∀ i : Fin 6, MeasurableSet (taxiBins i) := fun i ↦ by
    rw [taxiBins_def]; split_ifs
    · exact (hm0 measurableSet_Ici).inter (hm0 measurableSet_Iio)
    · exact (hm0 measurableSet_Ici).inter (hm0 measurableSet_Iic)
  have hpt_mem : ∀ i j : Fin 6, pt j ∈ taxiBins i ↔ j = i := fun i j ↦ by
    have hj : (j.val : ℝ) ≤ 5 := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    have hval : (pt j 0).toReal = (2 * (j.val : ℝ) + 1) / 12 :=
      toReal_bernoulliPMF_zero (by positivity) (by linarith)
    rw [taxiBins_def]; split_ifs with hi <;> simp only [Set.mem_ofPred_eq, hval]
    · refine ⟨fun ⟨a, b⟩ ↦ Fin.ext ?_, fun h ↦ by subst h; exact ⟨by linarith, by linarith⟩⟩
      have : 2 * i.val ≤ 2 * j.val + 1 ∧ 2 * j.val + 1 < 2 * i.val + 2 :=
        ⟨by exact_mod_cast (by linarith : (2 * (i.val : ℝ)) ≤ 2 * j.val + 1),
         by exact_mod_cast (by linarith : 2 * (j.val : ℝ) + 1 < 2 * i.val + 2)⟩
      omega
    · have hi5 : i.val = 5 := by omega
      refine ⟨fun ⟨a, _⟩ ↦ Fin.ext ?_, fun h ↦ by subst h; rw [hi5]; norm_num⟩
      have : 10 ≤ 2 * j.val + 1 := by exact_mod_cast (by linarith : (10 : ℝ) ≤ 2 * j.val + 1)
      omega
  have hbin_mass : ∀ i : Fin 6, (P (taxiBins i)).toReal = 1 / 6 := fun i ↦ by
    rw [Measure.sum_apply _ (hB_meas i), tsum_fintype]
    simp only [smul_apply, Measure.dirac_apply' _ (hB_meas i), smul_eq_mul]
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hpt_mem i j, hj])
      (fun hi ↦ absurd (Finset.mem_univ i) hi), Set.indicator_of_mem ((hpt_mem i i).mpr rfl)]
    simp
  exact ⟨pmfFin2MeasurableSpace, P, hP_prob, hbin_mass,
    taxiDisc_uniform_error_of_measure pmfFin2MeasurableSpace hm0 P inferInstance
      fun i ↦ by rw [hbin_mass i]; norm_num⟩

end LocalPMFFin2

/-- Non-exactness of 6-bin piecewise-constant approximations: on bin `0`, `taxiCost 0 0` and
`taxiKernel 0 0` vary between `PMF.pure 1` and `bernoulliPMF (1 / 12)`, so no bin-constant model
achieves zero mismatch. -/
theorem taxiDisc_not_exact :
    PMF.pure 1 ∈ taxiBins 0 ∧ bernoulliPMF (1 / 12) ∈ taxiBins 0 ∧
    taxiCost 0 0 (PMF.pure 1) ≠ taxiCost 0 0 (bernoulliPMF (1 / 12)) ∧
    taxiKernel 0 0 (PMF.pure 1) ≠ taxiKernel 0 0 (bernoulliPMF (1 / 12)) ∧
    (∀ θ : Fin 6 → ℝ, ∃ μ ∈ taxiBins 0, taxiCost 0 0 μ ≠ ∑ i, discBasis taxiBins μ i * θ i) ∧
    (∀ Q : Fin 6 → Fin 2 → ℝ, ∃ μ ∈ taxiBins 0, ∃ j : Fin 2,
      (taxiKernel 0 0 μ j).toReal ≠ ∑ i, discBasis taxiBins μ i * Q i j) := by
  have hb0 : (bernoulliPMF (1 / 12) 0).toReal = 1 / 12 :=
    toReal_bernoulliPMF_zero (by norm_num) (by norm_num)
  have hm0 : PMF.pure (1 : Fin 2) ∈ taxiBins 0 := by rw [taxiBins_def]; simp
  have hm1 : bernoulliPMF (1 / 12) ∈ taxiBins 0 := by
    rw [taxiBins_def]; simp only [Fin.val_zero, Nat.reduceLT, ↓reduceIte, Set.mem_ofPred_eq, hb0]
    norm_num
  have hcost_ne : taxiCost 0 0 (PMF.pure 1) ≠ taxiCost 0 0 (bernoulliPMF (1 / 12)) := by
    rw [taxiCost_def, taxiCost_def, hb0]; simp; norm_num
  have hker_one_ne : (taxiKernel 0 0 (PMF.pure 1) 1).toReal ≠
      (taxiKernel 0 0 (bernoulliPMF (1 / 12)) 1).toReal := by
    rw [toReal_taxiKernel_one, toReal_taxiKernel_one, taxiProb1_def, taxiProb1_def, hb0]; norm_num
  refine ⟨hm0, hm1, hcost_ne, fun h ↦ hker_one_ne (congrArg (fun ν ↦ (ν 1).toReal) h),
    fun θ ↦ ?_, fun Q ↦ ?_⟩
  · by_cases h : taxiCost 0 0 (PMF.pure 1) = ∑ i, discBasis taxiBins (PMF.pure 1) i * θ i
    · refine ⟨bernoulliPMF (1 / 12), hm1, fun h' ↦ hcost_ne ?_⟩
      rw [h, h', sum_discBasis_mul_eq_of_mem taxiBins_pairwise_disjoint hm0 θ,
        sum_discBasis_mul_eq_of_mem taxiBins_pairwise_disjoint hm1 θ]
    · exact ⟨PMF.pure 1, hm0, h⟩
  · by_cases h : (taxiKernel 0 0 (PMF.pure 1) 1).toReal =
        ∑ i, discBasis taxiBins (PMF.pure 1) i * Q i 1
    · refine ⟨bernoulliPMF (1 / 12), hm1, 1, fun h' ↦ hker_one_ne ?_⟩
      rw [h, h', sum_discBasis_mul_eq_of_mem taxiBins_pairwise_disjoint hm0 (fun i ↦ Q i 1),
        sum_discBasis_mul_eq_of_mem taxiBins_pairwise_disjoint hm1 (fun i ↦ Q i 1)]
    · exact ⟨PMF.pure 1, hm0, 1, h⟩

end BasisAndDiscretization

section ExplorationContrast

/-- Independent uniform exploration policy `γ(· | x) = uniformFin2`. -/
def taxiGammaUnif : Fin 2 → PMF (Fin 2) := fun _ ↦ uniformFin2

/-- Common-noise pure exploration policy `γ(· | x, w) = δ_w`. -/
def taxiGammaCommon (w : Fin 2) : Fin 2 → PMF (Fin 2) :=
  fun _ ↦ if w = 0 then PMF.pure 0 else PMF.pure 1

/-- Independent uniform exploration collapses the single-agent kernel to a state-independent
Bernoulli transition and contracts the mean-field trajectory geometrically (`(7 / 20) ^ t`) to
`bernoulliPMF (10 / 27)`. -/
theorem taxi_indep_explore_collapse :
    (∀ μ x, policyStepKernel taxiKernel μ taxiGammaUnif x =
      bernoulliPMF (1 / 2 - (7 / 20) * (μ 0).toReal)) ∧
    (avgExplorePolicy uniformFin2 taxiGammaCommon = taxiGammaUnif) ∧
    (∀ μ, meanFieldStep taxiKernel μ taxiGammaUnif =
      bernoulliPMF (1 / 2 - (7 / 20) * (μ 0).toReal)) ∧
    (meanFieldStep taxiKernel (bernoulliPMF (10 / 27)) taxiGammaUnif = bernoulliPMF (10 / 27)) ∧
    (∀ μ₀ t,
      pmfTvDist (mfTraj taxiKernel (fun _ ↦ taxiGammaUnif) μ₀ t) (bernoulliPMF (10 / 27)) ≤
        (7 / 20) ^ t * pmfTvDist μ₀ (bernoulliPMF (10 / 27))) ∧
    (∀ μ₀, Tendsto (fun t ↦
      pmfTvDist (mfTraj taxiKernel (fun _ ↦ taxiGammaUnif) μ₀ t) (bernoulliPMF (10 / 27)))
      atTop (𝓝 0)) := by
  have hpol : ∀ μ x, policyStepKernel taxiKernel μ taxiGammaUnif x =
      bernoulliPMF (1 / 2 - (7 / 20) * (μ 0).toReal) := fun μ x ↦ by
    have hμ := pmf_fin2_zero_mem_Icc μ
    refine pmf_fin2_eq_bernoulliPMF (by linarith) (by linarith) ?_
    rw [toReal_policyStepKernel_apply, Fin.sum_univ_two]
    rcases Fin.exists_fin_two.mp ⟨x, rfl⟩ with rfl | rfl <;>
      · simp [taxiGammaUnif, toReal_taxiKernel_zero, taxiProb1_def]; ring
  have havg : avgExplorePolicy uniformFin2 taxiGammaCommon = taxiGammaUnif := by
    funext x; refine pmf_fin2_eq_of_zero_eq ?_
    rw [avgExplorePolicy_def, PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum (fun _ _ ↦ ENNReal.mul_ne_top (uniformFin2.apply_ne_top _)
        ((taxiGammaCommon _ _).apply_ne_top _)), Fin.sum_univ_two]
    simp [taxiGammaCommon, taxiGammaUnif]
  have hstep : ∀ μ, meanFieldStep taxiKernel μ taxiGammaUnif =
      bernoulliPMF (1 / 2 - (7 / 20) * (μ 0).toReal) := fun μ ↦ by
    rw [meanFieldStep_def, show policyStepKernel taxiKernel μ taxiGammaUnif =
      fun _ ↦ bernoulliPMF (1 / 2 - (7 / 20) * (μ 0).toReal) from funext (hpol μ), PMF.bind_const]
  have hfix : meanFieldStep taxiKernel (bernoulliPMF (10 / 27)) taxiGammaUnif =
      bernoulliPMF (10 / 27) := by
    rw [hstep, toReal_bernoulliPMF_zero (by norm_num) (by norm_num)]; congr 1; norm_num
  have htraj : ∀ μ₀ t,
      pmfTvDist (mfTraj taxiKernel (fun _ ↦ taxiGammaUnif) μ₀ t) (bernoulliPMF (10 / 27)) ≤
        (7 / 20) ^ t * pmfTvDist μ₀ (bernoulliPMF (10 / 27)) := fun μ₀ t ↦ by
    let traj := mfTraj taxiKernel (fun _ ↦ taxiGammaUnif) μ₀
    induction t with
    | zero => simp
    | succ t ih =>
      rw [mfTraj_succ, hstep, pmfTvDist_fin_two, pow_succ', mul_assoc]
      have hμt := pmf_fin2_zero_mem_Icc (traj t)
      rw [toReal_bernoulliPMF_zero (by linarith) (by linarith),
        toReal_bernoulliPMF_zero (by norm_num) (by norm_num),
        show 1 / 2 - 7 / 20 * (traj t 0).toReal - 10 / 27 =
          -(7 / 20) * ((traj t 0).toReal - 10 / 27) by ring,
        abs_mul, abs_neg, abs_of_nonneg (by norm_num)]
      rw [pmfTvDist_fin_two, toReal_bernoulliPMF_zero (by norm_num) (by norm_num)] at ih
      exact mul_le_mul_of_nonneg_left ih (by norm_num)
  refine ⟨hpol, havg, hstep, hfix, htraj, fun μ₀ ↦ squeeze_zero (fun _ ↦ pmfTvDist_nonneg _ _)
    (htraj μ₀) ?_⟩
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 7 / 20)
    (by norm_num : (7 / 20 : ℝ) < 1)).mul_const (pmfTvDist μ₀ (bernoulliPMF (10 / 27)))

/-- Common-noise action splitting and finite-population Doeblin minorization contrast:
1. `taxiGammaCommon 0` and `taxiGammaCommon 1` induce distinct mean-field steps unless
   `μ(0) ∈ {1 / 2, 6 / 7}`, splitting `bernoulliPMF (10 / 27)` into `1189 / 3645` and
   `1511 / 3645`.
2. For every `N ≥ 1`, `finAgentExploreKernel N taxiKernel (fun _ ↦ taxiGammaUnif)` is uniformly
   Doeblin minorized with constant `(1 / 10) ^ N > 0` by `PMF.pure (fun _ ↦ 0)` and is
   uniformly geometrically ergodic. -/
theorem taxi_commonNoise_exploration_contrast :
    (∀ μ : PMF (Fin 2),
      meanFieldStep taxiKernel μ (taxiGammaCommon 0) =
        meanFieldStep taxiKernel μ (taxiGammaCommon 1) ↔
      (μ 0).toReal = 1 / 2 ∨ (μ 0).toReal = 6 / 7) ∧
    (let μStar := bernoulliPMF (10 / 27)
     meanFieldStep taxiKernel μStar (taxiGammaCommon 0) = bernoulliPMF (1189 / 3645) ∧
     meanFieldStep taxiKernel μStar (taxiGammaCommon 1) = bernoulliPMF (1511 / 3645) ∧
     meanFieldStep taxiKernel μStar (taxiGammaCommon 0) ≠
       meanFieldStep taxiKernel μStar (taxiGammaCommon 1) ∧
     meanFieldStep taxiKernel μStar (taxiGammaCommon 0) ≠ μStar ∧
     meanFieldStep taxiKernel μStar (taxiGammaCommon 1) ≠ μStar) ∧
    (∀ (N : ℕ) [NeZero N],
      let κ := finAgentExploreKernel N taxiKernel (fun _ ↦ taxiGammaUnif)
      IsDoeblinMinorized κ ((1 / 10 : ℝ) ^ N) (PMF.pure (fun _ : Fin N ↦ (0 : Fin 2))).toMeasure ∧
      0 < (1 / 10 : ℝ) ^ N ∧ 0 ≤ 1 - (1 / 10 : ℝ) ^ N ∧ 1 - (1 / 10 : ℝ) ^ N < 1 ∧
      (∃! πVec : Measure (Fin N → Fin 2), IsProbabilityMeasure πVec ∧ κ.Invariant πVec) ∧
      ∀ πVec : Measure (Fin N → Fin 2), IsProbabilityMeasure πVec → κ.Invariant πVec →
        ∀ (t : ℕ) (xVec : Fin N → Fin 2),
          tvDist ((κ ^ t) xVec) πVec ≤ 2 * (1 - (1 / 10 : ℝ) ^ N) ^ t) := by
  have hstep_pure (w : Fin 2) (μ : PMF (Fin 2)) :
      (meanFieldStep taxiKernel μ (taxiGammaCommon w) 0).toReal =
        (μ 0).toReal * (taxiKernel 0 w μ 0).toReal +
          (1 - (μ 0).toReal) * (taxiKernel 1 w μ 0).toReal := by
    rw [meanFieldStep_def, PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum (fun x _ ↦ ENNReal.mul_ne_top (μ.apply_ne_top x)
        ((policyStepKernel _ _ _ _).apply_ne_top 0)), Fin.sum_univ_two]
    simp_rw [ENNReal.toReal_mul, toReal_policyStepKernel_apply, Fin.sum_univ_two]
    rw [pmf_fin2_one_eq μ]
    rcases Fin.exists_fin_two.mp ⟨w, rfl⟩ with rfl | rfl <;> simp [taxiGammaCommon]
  have hstep0 (μ : PMF (Fin 2)) : (meanFieldStep taxiKernel μ (taxiGammaCommon 0) 0).toReal =
      1 / 5 + (3 / 5) * (μ 0).toReal - (7 / 10) * (μ 0).toReal ^ 2 := by
    rw [hstep_pure]; simp [toReal_taxiKernel_zero, taxiProb1_def]; ring
  have hstep1 (μ : PMF (Fin 2)) : (meanFieldStep taxiKernel μ (taxiGammaCommon 1) 0).toReal =
      4 / 5 - (13 / 10) * (μ 0).toReal + (7 / 10) * (μ 0).toReal ^ 2 := by
    rw [hstep_pure]; simp [toReal_taxiKernel_zero, taxiProb1_def]; ring
  have hiff : ∀ μ : PMF (Fin 2),
      meanFieldStep taxiKernel μ (taxiGammaCommon 0) =
        meanFieldStep taxiKernel μ (taxiGammaCommon 1) ↔
      (μ 0).toReal = 1 / 2 ∨ (μ 0).toReal = 6 / 7 := fun μ ↦ by
    have hdiff_eq : (meanFieldStep taxiKernel μ (taxiGammaCommon 0) 0).toReal -
        (meanFieldStep taxiKernel μ (taxiGammaCommon 1) 0).toReal =
        -(1 / 10) * (2 * (μ 0).toReal - 1) * (7 * (μ 0).toReal - 6) := by
      rw [hstep0, hstep1]; ring
    refine ⟨fun h ↦ ?_, fun hr ↦ pmf_fin2_eq_of_zero_eq (sub_eq_zero.mp (by
      rw [hdiff_eq]; rcases hr with h | h <;> rw [h] <;> norm_num))⟩
    have h0 : -(1 / 10) * (2 * (μ 0).toReal - 1) * (7 * (μ 0).toReal - 6) = 0 := by
      rw [← hdiff_eq, h, sub_self]
    rcases mul_eq_zero.mp h0 with h1 | h2
    · rcases mul_eq_zero.mp h1 with h1a | h1b <;> [norm_num at h1a; exact Or.inl (by linarith)]
    · exact Or.inr (by linarith)
  refine ⟨hiff, ?_, fun N _ ↦ ?_⟩
  · intro μStar
    have hμs : (μStar 0).toReal = 10 / 27 := toReal_bernoulliPMF_zero (by norm_num) (by norm_num)
    have hp0 : (meanFieldStep taxiKernel μStar (taxiGammaCommon 0) 0).toReal = 1189 / 3645 := by
      rw [hstep0, hμs]; norm_num
    have hp1 : (meanFieldStep taxiKernel μStar (taxiGammaCommon 1) 0).toReal = 1511 / 3645 := by
      rw [hstep1, hμs]; norm_num
    exact ⟨pmf_fin2_eq_bernoulliPMF (by norm_num) (by norm_num) hp0,
      pmf_fin2_eq_bernoulliPMF (by norm_num) (by norm_num) hp1,
      ne_of_apply_ne (fun ν : PMF (Fin 2) ↦ (ν 0).toReal) (by rw [hp0, hp1]; norm_num),
      ne_of_apply_ne (fun ν : PMF (Fin 2) ↦ (ν 0).toReal) (by rw [hp0, hμs]; norm_num),
      ne_of_apply_ne (fun ν : PMF (Fin 2) ↦ (ν 0).toReal) (by rw [hp1, hμs]; norm_num)⟩
  · have hdoeb := isDoeblinMinorized_finAgentExploreKernel N taxiKernel (fun _ ↦ taxiGammaUnif)
      (x' := 0) (ε := 1 / 10) (by norm_num) fun x u μ _ ↦ toReal_taxiKernel_ge x u μ 0
    rw [← PMF.toMeasure_pure] at hdoeb
    exact ⟨hdoeb, existsUnique_invariant_and_ergodic_finAgentExploreKernel N
      taxiKernel (fun _ ↦ taxiGammaUnif) (x' := 0) (ε := 1 / 10) (by norm_num)
      fun x u μ _ ↦ toReal_taxiKernel_ge x u μ 0⟩

end ExplorationContrast

end

end Papers.arxiv_2408_00991

end
