module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yinchao Yang, Mohammad Shikh-Bahaei,
Zhaohui Yang, Chongwen Huang, Wei Xu, Zhaoyang Zhang, "Joint Semantic Communication and Target
Sensing for 6G Communication System", arXiv:2401.17108 (v1), https://arxiv.org/abs/2401.17108.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2401_17108.ProblemAndSurrogate

import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# ISSC Alternating Optimization Subproblems (Steps 1–3) and Algorithm 1 Monotonicity

Formalization of the alternating optimization subproblems (`\label{eq37}`–`\label{eq39}`) and
iterative update structure in Section III-B of `arXiv:2401.17108v1`:

1. **Step 1**: joint communication and radar beamforming subproblem for fixed
   $(\rho, \lambda)$, linearized eavesdropper SNR equivalence, feasible-set convexity, and
   concavity of the Step 1 maximization objective (`concaveOn_step1BeamformingObjective`).
2. **Step 2**: auxiliary slack variable subproblem, feasible-set convexity,
   concavity of the affine objective (`concaveOn_step2SlackObjective`), closed-form global optimal
   slack profile $\lambda_k^\star = \max_{l \in \mathcal{L}} \Gamma_{l|k}$, and global optimality.
3. **Step 3**: semantic extraction ratio subproblem, linear QoS reformulation,
   feasible-set convexity, and sharp convexity/concavity characterization of the Step 3 objective
   $\sum_{k=1}^K \frac{1}{\rho_k}(\log_2 A_k - \log_2 B_k - \log_2 C_k)$: the objective is convex
   (not concave) when secrecy margins are nonnegative, concave under the nonpositive-margin
   condition `concaveOn_step3ExtractionObjective_of_nonpos`, and strictly non-concave whenever any
   user has positive secrecy margin and two distinct feasible extraction ratios (see
   `README.md#formalization-notes`).
4. **Algorithm 1 Monotone Improvement**: preservation of SDR feasibility and
   non-decreasing `slackSecrecyObjective` across Step 1, Step 2, Step 3, and a full outer
   alternating-optimization iteration.

## Main declarations

- `Papers.arxiv_2401_17108.step1BeamformingObjective`,
  `Papers.arxiv_2401_17108.IsStep1BeamformingFeasible`,
  `Papers.arxiv_2401_17108.linearizedEavesdropperSNR_iff`,
  `Papers.arxiv_2401_17108.convex_setOf_isStep1BeamformingFeasible`,
  `Papers.arxiv_2401_17108.concaveOn_step1BeamformingObjective`.
- `Papers.arxiv_2401_17108.step2SlackObjective`,
  `Papers.arxiv_2401_17108.IsStep2SlackFeasible`,
  `Papers.arxiv_2401_17108.convex_setOf_isStep2SlackFeasible`,
  `Papers.arxiv_2401_17108.concaveOn_step2SlackObjective`,
  `Papers.arxiv_2401_17108.optimalSlackLambda`,
  `Papers.arxiv_2401_17108.isStep2SlackFeasible_optimalSlackLambda`,
  `Papers.arxiv_2401_17108.step2SlackObjective_le_optimalSlackLambda`.
- `Papers.arxiv_2401_17108.step3ExtractionObjective`,
  `Papers.arxiv_2401_17108.IsStep3ExtractionFeasible`,
  `Papers.arxiv_2401_17108.step3QoS_iff_le`,
  `Papers.arxiv_2401_17108.convex_setOf_isStep3ExtractionFeasible`,
  `Papers.arxiv_2401_17108.convexOn_step3ExtractionObjective`,
  `Papers.arxiv_2401_17108.concaveOn_step3ExtractionObjective_of_nonpos`,
  `Papers.arxiv_2401_17108.not_concaveOn_step3ExtractionObjective_of_pos`.
- `Papers.arxiv_2401_17108.slackSecrecyObjective_le_of_step1_update`,
  `Papers.arxiv_2401_17108.slackSecrecyObjective_le_of_step2_update`,
  `Papers.arxiv_2401_17108.slackSecrecyObjective_le_of_step3_update`,
  `Papers.arxiv_2401_17108.slackSecrecyObjective_le_of_alg1_iteration`.

## Source correspondence

- `\label{eq37}`, `\label{eq37a}`–`\label{eq37g}`: `step1BeamformingObjective`,
  `step1BeamformingObjective_eq_surrogateSDRObjective_self`, `IsStep1BeamformingFeasible`,
  `linearizedEavesdropperSNR_iff`, `convex_setOf_isStep1BeamformingFeasible`,
  `concaveOn_step1BeamformingObjective`.
- `\label{eq38}`, `\label{eq38a}`: `step2SlackObjective`, `IsStep2SlackFeasible`,
  `convex_setOf_isStep2SlackFeasible`, `concaveOn_step2SlackObjective`, `optimalSlackLambda`,
  `isStep2SlackFeasible_optimalSlackLambda`, `step2SlackObjective_le_optimalSlackLambda`.
- `\label{eq39}`, `\label{eq39d}`:
  `step3ExtractionObjective`, `step3ExtractionObjective_eq_slackSecrecyObjective`,
  `IsStep3ExtractionFeasible`, `step3QoS_iff_le`, `convex_setOf_isStep3ExtractionFeasible`,
  `convexOn_step3ExtractionObjective`, `concaveOn_step3ExtractionObjective_of_nonpos`,
  `not_concaveOn_step3ExtractionObjective_of_pos`.
- `\label{alg:1}`: `slackSecrecyObjective_le_of_step1_update`,
  `slackSecrecyObjective_le_of_step2_update`, `slackSecrecyObjective_le_of_step3_update`,
  `slackSecrecyObjective_le_of_alg1_iteration`.
-/

@[expose] public section

open scoped ComplexConjugate ComplexOrder Matrix

namespace Papers.arxiv_2401_17108

/-! ### Step 1: Joint Communication and Radar Beamforming Subproblem -/

section Step1Beamforming

/-- Objective function of the Step 1 joint communication and radar beamforming subproblem for
fixed extraction ratios `ρ`, slack variables `lam_aux`, and Taylor expansion
points `B_iter`. -/
noncomputable def step1BeamformingObjective {N K L : ℕ} (h : Fin K → Fin N → ℂ)
    (σ_c_sq : ℝ) (B_iter ρ lam_aux : Fin K → ℝ)
    (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  ∑ k : Fin K,
    (surrogateSemanticRate (ρ k) (cuTotalPower h W_mat R_mat σ_c_sq k)
        (cuInterferencePlusNoise h W_mat R_mat σ_c_sq k) (B_iter k) -
      (1 / ρ k) * Real.logb 2 (1 + lam_aux k))
lemma step1BeamformingObjective_def {N K L : ℕ} (h : Fin K → Fin N → ℂ)
    (σ_c_sq : ℝ) (B_iter ρ lam_aux : Fin K → ℝ)
    (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) :
    step1BeamformingObjective h σ_c_sq B_iter ρ lam_aux W_mat R_mat =
      ∑ k : Fin K,
        (surrogateSemanticRate (ρ k) (cuTotalPower h W_mat R_mat σ_c_sq k)
            (cuInterferencePlusNoise h W_mat R_mat σ_c_sq k) (B_iter k) -
          (1 / ρ k) * Real.logb 2 (1 + lam_aux k)) := rfl

/-- When $C_k^i = 1 + \lambda_k$, `step1BeamformingObjective` coincides with
`surrogateSDRObjective`. -/
theorem step1BeamformingObjective_eq_surrogateSDRObjective_self {N K L : ℕ}
    (h : Fin K → Fin N → ℂ) (σ_c_sq : ℝ) (B_iter ρ lam_aux : Fin K → ℝ)
    (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) :
    step1BeamformingObjective h σ_c_sq B_iter ρ lam_aux W_mat R_mat =
      surrogateSDRObjective h W_mat R_mat σ_c_sq B_iter (fun k ↦ 1 + lam_aux k) ρ lam_aux := by
  rw [step1BeamformingObjective_def, surrogateSDRObjective_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [surrogateNegEavesdropperLog_self]
  ring

/-- Feasibility predicate for the Step 1 joint communication and radar beamforming subproblem
(`\label{eq37b}`–`\label{eq37g}`) with fixed `ρ`, `lam_aux`, and `B_iter`. -/
def IsStep1BeamformingFeasible {N K L : ℕ} (h : Fin K → Fin N → ℂ)
    (h_eav : Fin L → Fin N → ℂ) (ς F P_t : ℝ) (R_d : Matrix (Fin N) (Fin N) ℂ)
    (ξ σ_c_sq σ_r_sq : ℝ) (B_iter ρ lam_aux : Fin K → ℝ)
    (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) : Prop :=
  (∀ k : Fin K,
    ς ≤ surrogateSemanticRate (ρ k) (cuTotalPower h W_mat R_mat σ_c_sq k)
      (cuInterferencePlusNoise h W_mat R_mat σ_c_sq k) (B_iter k)) ∧
  (∀ k : Fin K, ∀ l : Fin L,
    channelQuadPower (h_eav l) (W_mat k) -
      lam_aux k * eavesdropperInterferencePlusNoise h_eav R_mat σ_r_sq l ≤ 0) ∧
  satisfiesPowerBudget F ρ W_mat R_mat P_t ∧
  satisfiesBeampatternMismatch R_d W_mat R_mat ξ ∧
  (∀ k : Fin K, (W_mat k).PosSemidef ∧ (W_mat k).IsHermitian) ∧
  (∀ l : Fin L, (R_mat l).PosSemidef ∧ (R_mat l).IsHermitian)

lemma isStep1BeamformingFeasible_def {N K L : ℕ} (h : Fin K → Fin N → ℂ)
    (h_eav : Fin L → Fin N → ℂ) (ς F P_t : ℝ) (R_d : Matrix (Fin N) (Fin N) ℂ)
    (ξ σ_c_sq σ_r_sq : ℝ) (B_iter ρ lam_aux : Fin K → ℝ)
    (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) :
    IsStep1BeamformingFeasible h h_eav ς F P_t R_d ξ σ_c_sq σ_r_sq B_iter ρ lam_aux W_mat R_mat =
      ((∀ k : Fin K,
        ς ≤ surrogateSemanticRate (ρ k) (cuTotalPower h W_mat R_mat σ_c_sq k)
          (cuInterferencePlusNoise h W_mat R_mat σ_c_sq k) (B_iter k)) ∧
      (∀ k : Fin K, ∀ l : Fin L,
        channelQuadPower (h_eav l) (W_mat k) -
          lam_aux k * eavesdropperInterferencePlusNoise h_eav R_mat σ_r_sq l ≤ 0) ∧
      satisfiesPowerBudget F ρ W_mat R_mat P_t ∧
      satisfiesBeampatternMismatch R_d W_mat R_mat ξ ∧
      (∀ k : Fin K, (W_mat k).PosSemidef ∧ (W_mat k).IsHermitian) ∧
      (∀ l : Fin L, (R_mat l).PosSemidef ∧ (R_mat l).IsHermitian)) := rfl

@[simp, grind =] lemma isStep1BeamformingFeasible_iff {N K L : ℕ} (h : Fin K → Fin N → ℂ)
    (h_eav : Fin L → Fin N → ℂ) (ς F P_t : ℝ) (R_d : Matrix (Fin N) (Fin N) ℂ)
    (ξ σ_c_sq σ_r_sq : ℝ) (B_iter ρ lam_aux : Fin K → ℝ)
    (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) :
    IsStep1BeamformingFeasible h h_eav ς F P_t R_d ξ σ_c_sq σ_r_sq B_iter ρ lam_aux W_mat R_mat ↔
      (∀ k : Fin K,
        ς ≤ surrogateSemanticRate (ρ k) (cuTotalPower h W_mat R_mat σ_c_sq k)
          (cuInterferencePlusNoise h W_mat R_mat σ_c_sq k) (B_iter k)) ∧
      (∀ k : Fin K, ∀ l : Fin L,
        channelQuadPower (h_eav l) (W_mat k) -
          lam_aux k * eavesdropperInterferencePlusNoise h_eav R_mat σ_r_sq l ≤ 0) ∧
      satisfiesPowerBudget F ρ W_mat R_mat P_t ∧
      satisfiesBeampatternMismatch R_d W_mat R_mat ξ ∧
      (∀ k : Fin K, (W_mat k).PosSemidef ∧ (W_mat k).IsHermitian) ∧
      (∀ l : Fin L, (R_mat l).PosSemidef ∧ (R_mat l).IsHermitian) := .rfl

/-- **Equivalence of Linearized and Fractional Eavesdropper SNR Constraints**:
For positive semidefinite radar beamforming matrices and $\sigma_r^2 > 0$,
$\mathrm{Tr}(\mathbf{h}_l\mathbf{h}_l^H \mathbf{W}_k) -
\lambda_k (\sum_{l'=1}^L \mathrm{Tr}(\mathbf{h}_l\mathbf{h}_l^H \mathbf{R}_{l'}) + \sigma_r^2)
\leq 0 \iff \Gamma_{l|k} \leq \lambda_k$. -/
theorem linearizedEavesdropperSNR_iff {N K L : ℕ} (h_eav : Fin L → Fin N → ℂ)
    (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    {R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ} {σ_r_sq : ℝ}
    (hR : ∀ l', (R_mat l').PosSemidef) (hσ_r : 0 < σ_r_sq)
    (lam_aux : Fin K → ℝ) (k : Fin K) (l : Fin L) :
    channelQuadPower (h_eav l) (W_mat k) -
        lam_aux k * eavesdropperInterferencePlusNoise h_eav R_mat σ_r_sq l ≤ 0 ↔
      eavesdropperSNR h_eav W_mat R_mat σ_r_sq l k ≤ lam_aux k := by
  have hD : 0 < eavesdropperInterferencePlusNoise h_eav R_mat σ_r_sq l :=
    eavesdropperInterferencePlusNoise_pos h_eav hR hσ_r l
  rw [eavesdropperSNR_def, sub_nonpos, div_le_iff₀ hD]

private lemma eavesdropperInterferencePlusNoise_convex_comb {N L : ℕ}
    (h_eav : Fin L → Fin N → ℂ)
    (R₁ R₂ : Fin L → Matrix (Fin N) (Fin N) ℂ) (σ_r_sq : ℝ) (l : Fin L)
    {a b : ℝ} (hab : a + b = 1) :
    eavesdropperInterferencePlusNoise h_eav (a • R₁ + b • R₂) σ_r_sq l =
      a * eavesdropperInterferencePlusNoise h_eav R₁ σ_r_sq l +
        b * eavesdropperInterferencePlusNoise h_eav R₂ σ_r_sq l := by
  have hσ : σ_r_sq = a * σ_r_sq + b * σ_r_sq := by rw [← add_mul, hab, one_mul]
  simp only [eavesdropperInterferencePlusNoise_def, Pi.add_apply, Pi.smul_apply,
    channelQuadPower_add, channelQuadPower_smul, Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith

/-- **Convexity of the Step 1 Beamforming Subproblem Feasible Set**:
For $\rho_k > 0$, $\xi \geq 0$, and $\sigma_c^2 > 0$, the Step 1 feasible set of communication and
radar beamforming matrix tuples `(W_mat, R_mat)` is convex. -/
theorem convex_setOf_isStep1BeamformingFeasible {N K L : ℕ}
    (h : Fin K → Fin N → ℂ) (h_eav : Fin L → Fin N → ℂ)
    (ς F P_t : ℝ) (R_d : Matrix (Fin N) (Fin N) ℂ)
    {ξ σ_c_sq : ℝ} (σ_r_sq : ℝ) (B_iter : Fin K → ℝ)
    {ρ : Fin K → ℝ} (lam_aux : Fin K → ℝ)
    (hρ : ∀ k : Fin K, 0 < ρ k) (hξ : 0 ≤ ξ) (hσ_c : 0 < σ_c_sq) :
    Convex ℝ {p : (Fin K → Matrix (Fin N) (Fin N) ℂ) × (Fin L → Matrix (Fin N) (Fin N) ℂ) |
      IsStep1BeamformingFeasible h h_eav ς F P_t R_d ξ σ_c_sq σ_r_sq B_iter ρ lam_aux p.1 p.2} := by
  intro ⟨W₁, R₁⟩ h₁ ⟨W₂, R₂⟩ h₂ a b ha hb hab
  rcases h₁ with ⟨hQoS₁, hEav₁, hPow₁, hBeam₁, hW₁, hR₁⟩
  rcases h₂ with ⟨hQoS₂, hEav₂, hPow₂, hBeam₂, hW₂, hR₂⟩
  have hW_comb : ∀ k, ((a • W₁ + b • W₂) k).PosSemidef ∧ ((a • W₁ + b • W₂) k).IsHermitian :=
    fun k ↦ let hpsd := ((hW₁ k).1.smul ha).add ((hW₂ k).1.smul hb); ⟨hpsd, hpsd.isHermitian⟩
  have hR_comb : ∀ l, ((a • R₁ + b • R₂) l).PosSemidef ∧ ((a • R₁ + b • R₂) l).IsHermitian :=
    fun l ↦ let hpsd := ((hR₁ l).1.smul ha).add ((hR₂ l).1.smul hb); ⟨hpsd, hpsd.isHermitian⟩
  refine ⟨fun k ↦ ?_, fun k l ↦ ?_, ?_, ?_, hW_comb, hR_comb⟩
  · simp only [Prod.smul_mk, Prod.mk_add_mk]
    rw [cuTotalPower_convex_comb h W₁ W₂ R₁ R₂ σ_c_sq k hab,
      cuInterferencePlusNoise_convex_comb h W₁ W₂ R₁ R₂ σ_c_sq k hab]
    have hA₁ := cuTotalPower_pos h (fun k' ↦ (hW₁ k').1) (fun l ↦ (hR₁ l).1) hσ_c k
    have hA₂ := cuTotalPower_pos h (fun k' ↦ (hW₂ k').1) (fun l ↦ (hR₂ l).1) hσ_c k
    calc ς = a * ς + b * ς := by rw [← add_mul, hab, one_mul]
      _ ≤ a * surrogateSemanticRate (ρ k) (cuTotalPower h W₁ R₁ σ_c_sq k)
            (cuInterferencePlusNoise h W₁ R₁ σ_c_sq k) (B_iter k) +
          b * surrogateSemanticRate (ρ k) (cuTotalPower h W₂ R₂ σ_c_sq k)
            (cuInterferencePlusNoise h W₂ R₂ σ_c_sq k) (B_iter k) :=
          add_le_add (mul_le_mul_of_nonneg_left (hQoS₁ k) ha)
            (mul_le_mul_of_nonneg_left (hQoS₂ k) hb)
      _ ≤ _ := concave_surrogateSemanticRate_of_comb (hρ k) hA₁ hA₂ ha hb hab
  · simp only [Prod.smul_mk, Prod.mk_add_mk, Pi.add_apply, Pi.smul_apply, channelQuadPower_add,
      channelQuadPower_smul,
      eavesdropperInterferencePlusNoise_convex_comb h_eav R₁ R₂ σ_r_sq l hab]
    nlinarith [hEav₁ k l, hEav₂ k l]
  · simp only [Prod.smul_mk, Prod.mk_add_mk, satisfiesPowerBudget_iff,
      commSensingPower_eq_sum_trace, Pi.add_apply, Pi.smul_apply, Matrix.trace_add,
      Matrix.trace_smul, Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum] at hPow₁ hPow₂ ⊢
    have hcomp : semanticCompPower F ρ = a * semanticCompPower F ρ + b * semanticCompPower F ρ := by
      rw [← add_mul, hab, one_mul]
    have hPt : P_t = a * P_t + b * P_t := by rw [← add_mul, hab, one_mul]
    nlinarith
  · exact convex_setOf_satisfiesBeampatternMismatch R_d hξ hBeam₁ hBeam₂ ha hb hab

/-- **Concavity of the Step 1 Beamforming Maximization Objective**:
For $\rho_k > 0$, $\xi \geq 0$, and $\sigma_c^2 > 0$, the Step 1 objective
`step1BeamformingObjective` is concave on its convex feasible set, establishing that
Problem `\label{eq37}` is a convex optimization problem. -/
theorem concaveOn_step1BeamformingObjective {N K L : ℕ}
    (h : Fin K → Fin N → ℂ) (h_eav : Fin L → Fin N → ℂ)
    (ς F P_t : ℝ) (R_d : Matrix (Fin N) (Fin N) ℂ)
    {ξ σ_c_sq : ℝ} (σ_r_sq : ℝ) (B_iter : Fin K → ℝ)
    {ρ : Fin K → ℝ} (lam_aux : Fin K → ℝ)
    (hρ : ∀ k : Fin K, 0 < ρ k) (hξ : 0 ≤ ξ) (hσ_c : 0 < σ_c_sq) :
    ConcaveOn ℝ
      {p : (Fin K → Matrix (Fin N) (Fin N) ℂ) × (Fin L → Matrix (Fin N) (Fin N) ℂ) |
        IsStep1BeamformingFeasible h h_eav ς F P_t R_d ξ σ_c_sq σ_r_sq B_iter ρ lam_aux p.1 p.2}
      (fun p ↦ step1BeamformingObjective h σ_c_sq B_iter ρ lam_aux p.1 p.2) := by
  refine ⟨convex_setOf_isStep1BeamformingFeasible h h_eav ς F P_t R_d σ_r_sq B_iter lam_aux
    hρ hξ hσ_c, fun ⟨W₁, R₁⟩ h₁ ⟨W₂, R₂⟩ h₂ a b ha hb hab ↦ ?_⟩
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, step1BeamformingObjective_def,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [cuTotalPower_convex_comb h W₁ W₂ R₁ R₂ σ_c_sq k hab,
    cuInterferencePlusNoise_convex_comb h W₁ W₂ R₁ R₂ σ_c_sq k hab]
  have hA₁ := cuTotalPower_pos h (fun k' ↦ (h₁.2.2.2.2.1 k').1) (fun l ↦ (h₁.2.2.2.2.2 l).1) hσ_c k
  have hA₂ := cuTotalPower_pos h (fun k' ↦ (h₂.2.2.2.2.1 k').1) (fun l ↦ (h₂.2.2.2.2.2 l).1) hσ_c k
  have hconc := concave_surrogateSemanticRate_of_comb
    (B₁ := cuInterferencePlusNoise h W₁ R₁ σ_c_sq k)
    (B₂ := cuInterferencePlusNoise h W₂ R₂ σ_c_sq k) (B_iter := B_iter k)
    (hρ k) hA₁ hA₂ ha hb hab
  have hc : (1 / ρ k) * Real.logb 2 (1 + lam_aux k) =
      a * ((1 / ρ k) * Real.logb 2 (1 + lam_aux k)) +
        b * ((1 / ρ k) * Real.logb 2 (1 + lam_aux k)) := by
    rw [← add_mul, hab, one_mul]
  linarith

end Step1Beamforming

/-! ### Step 2: Auxiliary Slack Variable Optimization Subproblem -/

section Step2Slack

/-- Objective function of the Step 2 auxiliary slack variable optimization subproblem for fixed
beamforming matrices `(W_mat, R_mat)`, extraction ratios `ρ`, and
Taylor expansion points `C_iter`. -/
noncomputable def step2SlackObjective {N K L : ℕ} (h : Fin K → Fin N → ℂ)
    (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) (σ_c_sq : ℝ)
    (C_iter ρ lam_aux : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K,
    ((1 / ρ k) *
        (Real.logb 2 (cuTotalPower h W_mat R_mat σ_c_sq k) -
          Real.logb 2 (cuInterferencePlusNoise h W_mat R_mat σ_c_sq k)) +
      surrogateNegEavesdropperLog (ρ k) (1 + lam_aux k) (C_iter k))
lemma step2SlackObjective_def {N K L : ℕ} (h : Fin K → Fin N → ℂ)
    (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) (σ_c_sq : ℝ)
    (C_iter ρ lam_aux : Fin K → ℝ) :
    step2SlackObjective h W_mat R_mat σ_c_sq C_iter ρ lam_aux =
      ∑ k : Fin K,
        ((1 / ρ k) *
            (Real.logb 2 (cuTotalPower h W_mat R_mat σ_c_sq k) -
              Real.logb 2 (cuInterferencePlusNoise h W_mat R_mat σ_c_sq k)) +
          surrogateNegEavesdropperLog (ρ k) (1 + lam_aux k) (C_iter k)) := rfl

/-- Feasibility predicate for the Step 2 auxiliary slack variable optimization subproblem:
$\lambda_k \geq \Gamma_{l|k}$ for all $k$ and $l$. -/
def IsStep2SlackFeasible {N K L : ℕ} (h_eav : Fin L → Fin N → ℂ)
    (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) (σ_r_sq : ℝ)
    (lam_aux : Fin K → ℝ) : Prop :=
  SatisfiesSlackSNRBound h_eav W_mat R_mat σ_r_sq lam_aux
lemma isStep2SlackFeasible_def {N K L : ℕ} (h_eav : Fin L → Fin N → ℂ)
    (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) (σ_r_sq : ℝ)
    (lam_aux : Fin K → ℝ) :
    IsStep2SlackFeasible h_eav W_mat R_mat σ_r_sq lam_aux =
      SatisfiesSlackSNRBound h_eav W_mat R_mat σ_r_sq lam_aux := rfl
@[simp, grind =] lemma isStep2SlackFeasible_iff {N K L : ℕ} (h_eav : Fin L → Fin N → ℂ)
    (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) (σ_r_sq : ℝ)
    (lam_aux : Fin K → ℝ) :
    IsStep2SlackFeasible h_eav W_mat R_mat σ_r_sq lam_aux ↔
      ∀ k : Fin K, ∀ l : Fin L, eavesdropperSNR h_eav W_mat R_mat σ_r_sq l k ≤ lam_aux k := .rfl

/-- **Convexity of the Step 2 Slack Feasible Set**:
The constraint set $\{\lambda : \forall k, l, \Gamma_{l|k} \leq \lambda_k\}$ is convex. -/
theorem convex_setOf_isStep2SlackFeasible {N K L : ℕ} (h_eav : Fin L → Fin N → ℂ)
    (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) (σ_r_sq : ℝ) :
    Convex ℝ {lam_aux : Fin K → ℝ |
      IsStep2SlackFeasible h_eav W_mat R_mat σ_r_sq lam_aux} := by
  intro lam₁ h₁ lam₂ h₂ a b ha hb hab k l
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc eavesdropperSNR h_eav W_mat R_mat σ_r_sq l k
      = a * eavesdropperSNR h_eav W_mat R_mat σ_r_sq l k +
          b * eavesdropperSNR h_eav W_mat R_mat σ_r_sq l k := by rw [← add_mul, hab, one_mul]
    _ ≤ a * lam₁ k + b * lam₂ k :=
        add_le_add (mul_le_mul_of_nonneg_left (h₁ k l) ha)
          (mul_le_mul_of_nonneg_left (h₂ k l) hb)

/-- **Concavity of the Step 2 Maximization Objective**:
The affine objective `step2SlackObjective` is concave on the convex feasible set
`IsStep2SlackFeasible`, establishing that Problem `\label{eq38}` is a convex optimization
problem. -/
theorem concaveOn_step2SlackObjective {N K L : ℕ} (h : Fin K → Fin N → ℂ)
    (h_eav : Fin L → Fin N → ℂ)
    (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) (σ_c_sq σ_r_sq : ℝ)
    (C_iter ρ : Fin K → ℝ) :
    ConcaveOn ℝ {lam_aux : Fin K → ℝ | IsStep2SlackFeasible h_eav W_mat R_mat σ_r_sq lam_aux}
      (step2SlackObjective h W_mat R_mat σ_c_sq C_iter ρ) := by
  refine ⟨convex_setOf_isStep2SlackFeasible h_eav W_mat R_mat σ_r_sq,
    fun lam₁ _ lam₂ _ a b _ _ hab ↦ ?_⟩
  simp only [step2SlackObjective_def, surrogateNegEavesdropperLog_def, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine le_of_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
  set t1 := (1 / ρ k) *
    (Real.logb 2 (cuTotalPower h W_mat R_mat σ_c_sq k) -
      Real.logb 2 (cuInterferencePlusNoise h W_mat R_mat σ_c_sq k))
  set t2 := Real.logb 2 (C_iter k)
  set c := 1 / (C_iter k * Real.log 2)
  calc a * (t1 + -(1 / ρ k) * (t2 + c * (1 + lam₁ k - C_iter k))) +
        b * (t1 + -(1 / ρ k) * (t2 + c * (1 + lam₂ k - C_iter k)))
      = (a + b) * t1 + -(1 / ρ k) * ((a + b) * t2 +
          c * ((a + b) + (a * lam₁ k + b * lam₂ k) - (a + b) * C_iter k)) := by ring
    _ = t1 + -(1 / ρ k) * (t2 + c * (1 + (a * lam₁ k + b * lam₂ k) - C_iter k)) := by
        rw [hab, one_mul, one_mul, one_mul]

/-- Closed-form optimal slack profile $\lambda_k^\star = \max_{l \in \mathcal{L}} \Gamma_{l|k}$ for
the Step 2 subproblem. -/
noncomputable def optimalSlackLambda {N K L : ℕ} [NeZero L] (h_eav : Fin L → Fin N → ℂ)
    (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) (σ_r_sq : ℝ) (k : Fin K) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun l ↦ eavesdropperSNR h_eav W_mat R_mat σ_r_sq l k)
lemma optimalSlackLambda_def {N K L : ℕ} [NeZero L] (h_eav : Fin L → Fin N → ℂ)
    (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) (σ_r_sq : ℝ) (k : Fin K) :
    optimalSlackLambda h_eav W_mat R_mat σ_r_sq k =
      Finset.univ.sup' Finset.univ_nonempty
        (fun l ↦ eavesdropperSNR h_eav W_mat R_mat σ_r_sq l k) := rfl
@[simp, grind =] lemma optimalSlackLambda_apply {N K L : ℕ} [NeZero L]
    (h_eav : Fin L → Fin N → ℂ)
    (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) (σ_r_sq : ℝ) (k : Fin K) :
    optimalSlackLambda h_eav W_mat R_mat σ_r_sq k =
      Finset.univ.sup' Finset.univ_nonempty
        (fun l ↦ eavesdropperSNR h_eav W_mat R_mat σ_r_sq l k) := rfl

/-- The profile `optimalSlackLambda` satisfies the Step 2 constraint `IsStep2SlackFeasible`. -/
theorem isStep2SlackFeasible_optimalSlackLambda {N K L : ℕ} [NeZero L]
    (h_eav : Fin L → Fin N → ℂ)
    (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) (σ_r_sq : ℝ) :
    IsStep2SlackFeasible h_eav W_mat R_mat σ_r_sq
      (optimalSlackLambda h_eav W_mat R_mat σ_r_sq) :=
  fun k l ↦ Finset.le_sup' (fun l' ↦ eavesdropperSNR h_eav W_mat R_mat σ_r_sq l' k)
    (Finset.mem_univ l)

/-- Any Step 2 feasible slack profile `lam_aux` satisfies `optimalSlackLambda ... k ≤ lam_aux k`
for all $k$. -/
theorem optimalSlackLambda_le_of_isStep2SlackFeasible {N K L : ℕ} [NeZero L]
    {h_eav : Fin L → Fin N → ℂ}
    {W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ}
    {R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ} {σ_r_sq : ℝ} {lam_aux : Fin K → ℝ}
    (hFeas : IsStep2SlackFeasible h_eav W_mat R_mat σ_r_sq lam_aux) (k : Fin K) :
    optimalSlackLambda h_eav W_mat R_mat σ_r_sq k ≤ lam_aux k :=
  Finset.sup'_le Finset.univ_nonempty _ fun l _ ↦ hFeas k l

/-- **Global Optimality of `optimalSlackLambda` for the Step 2 Subproblem**:
When $\rho_k > 0$ and $C_k^i > 0$ for all $k$, `optimalSlackLambda` maximizes `step2SlackObjective`
over all `lam_aux` satisfying `IsStep2SlackFeasible`. -/
theorem step2SlackObjective_le_optimalSlackLambda {N K L : ℕ} [NeZero L]
    (h : Fin K → Fin N → ℂ) (h_eav : Fin L → Fin N → ℂ)
    (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) (σ_c_sq σ_r_sq : ℝ)
    {C_iter ρ lam_aux : Fin K → ℝ}
    (hρ : ∀ k : Fin K, 0 < ρ k) (hC_iter : ∀ k : Fin K, 0 < C_iter k)
    (hFeas : IsStep2SlackFeasible h_eav W_mat R_mat σ_r_sq lam_aux) :
    step2SlackObjective h W_mat R_mat σ_c_sq C_iter ρ lam_aux ≤
      step2SlackObjective h W_mat R_mat σ_c_sq C_iter ρ
        (optimalSlackLambda h_eav W_mat R_mat σ_r_sq) := by
  rw [step2SlackObjective_def, step2SlackObjective_def]
  refine Finset.sum_le_sum fun k _ ↦ add_le_add_right ?_ _
  simp only [surrogateNegEavesdropperLog_def, neg_mul, neg_le_neg_iff]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hcoeff : 0 ≤ 1 / (C_iter k * Real.log 2) :=
    one_div_nonneg.mpr (mul_pos (hC_iter k) hlog2).le
  have hle : optimalSlackLambda h_eav W_mat R_mat σ_r_sq k ≤ lam_aux k :=
    optimalSlackLambda_le_of_isStep2SlackFeasible hFeas k
  refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr (hρ k).le)
  exact add_le_add_right (mul_le_mul_of_nonneg_left (by linarith) hcoeff) _

end Step2Slack

/-! ### Step 3: Semantic Extraction Ratio Optimization Subproblem -/

section Step3Extraction

/-- Objective function of the Step 3 semantic extraction ratio optimization subproblem for fixed
beamforming matrices `(W_mat, R_mat)` and slack variables `lam_aux`. -/
noncomputable def step3ExtractionObjective {N K L : ℕ} (h : Fin K → Fin N → ℂ)
    (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) (σ_c_sq : ℝ)
    (lam_aux ρ : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K,
    (1 / ρ k) *
      (Real.logb 2 (cuTotalPower h W_mat R_mat σ_c_sq k) -
        Real.logb 2 (cuInterferencePlusNoise h W_mat R_mat σ_c_sq k) -
        Real.logb 2 (1 + lam_aux k))
lemma step3ExtractionObjective_def {N K L : ℕ} (h : Fin K → Fin N → ℂ)
    (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) (σ_c_sq : ℝ)
    (lam_aux ρ : Fin K → ℝ) :
    step3ExtractionObjective h W_mat R_mat σ_c_sq lam_aux ρ =
      ∑ k : Fin K,
        (1 / ρ k) *
          (Real.logb 2 (cuTotalPower h W_mat R_mat σ_c_sq k) -
            Real.logb 2 (cuInterferencePlusNoise h W_mat R_mat σ_c_sq k) -
            Real.logb 2 (1 + lam_aux k)) := rfl

/-- For positive semidefinite beamforming matrices and $\sigma_c^2 > 0$, `step3ExtractionObjective`
coincides with `slackSecrecyObjective`. -/
theorem step3ExtractionObjective_eq_slackSecrecyObjective {N K L : ℕ} (h : Fin K → Fin N → ℂ)
    {W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ}
    {R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ} {σ_c_sq : ℝ}
    (hW : ∀ k, (W_mat k).PosSemidef) (hR : ∀ l, (R_mat l).PosSemidef)
    (hσ_c : 0 < σ_c_sq) (lam_aux ρ : Fin K → ℝ) :
    step3ExtractionObjective h W_mat R_mat σ_c_sq lam_aux ρ =
      slackSecrecyObjective h W_mat R_mat σ_c_sq ρ lam_aux := by
  rw [step3ExtractionObjective_def, slackSecrecyObjective_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [slackSecrecyTerm_def, userSemanticRate_eq_sub_logb h hW hR hσ_c ρ k]
  ring

/-- Feasibility predicate for the Step 3 semantic extraction ratio optimization subproblem
(`\label{eq39b}`–`\label{eq39d}`) with fixed beamforming matrices `(W_mat, R_mat)`. -/
def IsStep3ExtractionFeasible {N K L G : ℕ} (h : Fin K → Fin N → ℂ) (Q : ℝ)
    (w p : Fin K → Fin G → ℝ) (ς F P_t σ_c_sq : ℝ)
    (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) (ρ : Fin K → ℝ) : Prop :=
  (∀ k : Fin K, extractionRatioLowerBound Q (w k) (p k) ≤ ρ k ∧ ρ k ≤ 1) ∧
  (∀ k : Fin K,
    ς ≤ (1 / ρ k) *
      (Real.logb 2 (cuTotalPower h W_mat R_mat σ_c_sq k) -
        Real.logb 2 (cuInterferencePlusNoise h W_mat R_mat σ_c_sq k))) ∧
  semanticCompPower F ρ ≤ P_t - commSensingPower W_mat R_mat

lemma isStep3ExtractionFeasible_def {N K L G : ℕ} (h : Fin K → Fin N → ℂ) (Q : ℝ)
    (w p : Fin K → Fin G → ℝ) (ς F P_t σ_c_sq : ℝ)
    (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) (ρ : Fin K → ℝ) :
    IsStep3ExtractionFeasible h Q w p ς F P_t σ_c_sq W_mat R_mat ρ =
      ((∀ k : Fin K, extractionRatioLowerBound Q (w k) (p k) ≤ ρ k ∧ ρ k ≤ 1) ∧
      (∀ k : Fin K,
        ς ≤ (1 / ρ k) *
          (Real.logb 2 (cuTotalPower h W_mat R_mat σ_c_sq k) -
            Real.logb 2 (cuInterferencePlusNoise h W_mat R_mat σ_c_sq k))) ∧
      semanticCompPower F ρ ≤ P_t - commSensingPower W_mat R_mat) := rfl

@[simp, grind =] lemma isStep3ExtractionFeasible_iff {N K L G : ℕ} (h : Fin K → Fin N → ℂ)
    (Q : ℝ) (w p : Fin K → Fin G → ℝ) (ς F P_t σ_c_sq : ℝ)
    (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) (ρ : Fin K → ℝ) :
    IsStep3ExtractionFeasible h Q w p ς F P_t σ_c_sq W_mat R_mat ρ ↔
      (∀ k : Fin K, extractionRatioLowerBound Q (w k) (p k) ≤ ρ k ∧ ρ k ≤ 1) ∧
      (∀ k : Fin K,
        ς ≤ (1 / ρ k) *
          (Real.logb 2 (cuTotalPower h W_mat R_mat σ_c_sq k) -
            Real.logb 2 (cuInterferencePlusNoise h W_mat R_mat σ_c_sq k))) ∧
      semanticCompPower F ρ ≤ P_t - commSensingPower W_mat R_mat := .rfl

/-- **Linear Upper-Bound Reformulation of the Step 3 QoS Constraint**:
For $\rho_k > 0$ and $\varsigma > 0$,
$\frac{1}{\rho_k}(\log_2 A_k - \log_2 B_k) \geq \varsigma \iff
\rho_k \leq \frac{\log_2 A_k - \log_2 B_k}{\varsigma}$. -/
theorem step3QoS_iff_le {ρ_k A_k B_k ς : ℝ} (hρ : 0 < ρ_k) (hς : 0 < ς) :
    ς ≤ (1 / ρ_k) * (Real.logb 2 A_k - Real.logb 2 B_k) ↔
      ρ_k ≤ (Real.logb 2 A_k - Real.logb 2 B_k) / ς := by
  rw [one_div_mul_eq_div, le_div_iff₀ hρ, mul_comm, le_div_iff₀ hς]

/-- **Convexity of the Step 3 Extraction-Ratio Subproblem Feasible Set**:
When the extraction-ratio lower bounds are strictly positive and $F \geq 0$, the Step 3 feasible
set of extraction-ratio profiles $\rho : \mathrm{Fin}\,K \to \mathbb{R}$ is convex. -/
theorem convex_setOf_isStep3ExtractionFeasible {N K L G : ℕ}
    (h : Fin K → Fin N → ℂ) (Q : ℝ) (w p : Fin K → Fin G → ℝ)
    (ς : ℝ) {F : ℝ} (P_t σ_c_sq : ℝ)
    (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (hLB : ∀ k : Fin K, 0 < extractionRatioLowerBound Q (w k) (p k))
    (hF : 0 ≤ F) :
    Convex ℝ {ρ : Fin K → ℝ |
      IsStep3ExtractionFeasible h Q w p ς F P_t σ_c_sq W_mat R_mat ρ} := by
  intro ρ₁ h₁ ρ₂ h₂ a b ha hb hab
  rcases h₁ with ⟨hB₁, hQoS₁, hPow₁⟩
  rcases h₂ with ⟨hB₂, hQoS₂, hPow₂⟩
  have hρ₁_pos : ∀ k, 0 < ρ₁ k := fun k ↦ (hLB k).trans_le (hB₁ k).1
  have hρ₂_pos : ∀ k, 0 < ρ₂ k := fun k ↦ (hLB k).trans_le (hB₂ k).1
  have hB_comb : ∀ k, extractionRatioLowerBound Q (w k) (p k) ≤ (a • ρ₁ + b • ρ₂) k ∧
      (a • ρ₁ + b • ρ₂) k ≤ 1 := by
    intro k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine ⟨?_, ?_⟩
    · calc extractionRatioLowerBound Q (w k) (p k)
          = a * extractionRatioLowerBound Q (w k) (p k) +
              b * extractionRatioLowerBound Q (w k) (p k) := by rw [← add_mul, hab, one_mul]
        _ ≤ a * ρ₁ k + b * ρ₂ k :=
            add_le_add (mul_le_mul_of_nonneg_left (hB₁ k).1 ha)
              (mul_le_mul_of_nonneg_left (hB₂ k).1 hb)
    · calc a * ρ₁ k + b * ρ₂ k
          ≤ a * 1 + b * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left (hB₁ k).2 ha)
              (mul_le_mul_of_nonneg_left (hB₂ k).2 hb)
        _ = 1 := by rw [← add_mul, hab, one_mul]
  refine ⟨hB_comb, ?_, ?_⟩
  · intro k
    have hρ_comb_pos : 0 < a * ρ₁ k + b * ρ₂ k := (hLB k).trans_le (hB_comb k).1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [one_div_mul_eq_div, le_div_iff₀ hρ_comb_pos]
    have hq₁ : ς * ρ₁ k ≤
        Real.logb 2 (cuTotalPower h W_mat R_mat σ_c_sq k) -
          Real.logb 2 (cuInterferencePlusNoise h W_mat R_mat σ_c_sq k) := by
      have h1 := hQoS₁ k
      rwa [one_div_mul_eq_div, le_div_iff₀ (hρ₁_pos k)] at h1
    have hq₂ : ς * ρ₂ k ≤
        Real.logb 2 (cuTotalPower h W_mat R_mat σ_c_sq k) -
          Real.logb 2 (cuInterferencePlusNoise h W_mat R_mat σ_c_sq k) := by
      have h2 := hQoS₂ k
      rwa [one_div_mul_eq_div, le_div_iff₀ (hρ₂_pos k)] at h2
    calc ς * (a * ρ₁ k + b * ρ₂ k)
        = a * (ς * ρ₁ k) + b * (ς * ρ₂ k) := by ring
      _ ≤ a * (Real.logb 2 (cuTotalPower h W_mat R_mat σ_c_sq k) -
              Real.logb 2 (cuInterferencePlusNoise h W_mat R_mat σ_c_sq k)) +
            b * (Real.logb 2 (cuTotalPower h W_mat R_mat σ_c_sq k) -
              Real.logb 2 (cuInterferencePlusNoise h W_mat R_mat σ_c_sq k)) :=
          add_le_add (mul_le_mul_of_nonneg_left hq₁ ha) (mul_le_mul_of_nonneg_left hq₂ hb)
      _ = Real.logb 2 (cuTotalPower h W_mat R_mat σ_c_sq k) -
            Real.logb 2 (cuInterferencePlusNoise h W_mat R_mat σ_c_sq k) := by
          rw [← add_mul, hab, one_mul]
  · have hconv := (convexOn_semanticCompPower (K := K) hF).2 hρ₁_pos hρ₂_pos ha hb hab
    simp only [smul_eq_mul] at hconv
    calc semanticCompPower F (a • ρ₁ + b • ρ₂)
        ≤ a * semanticCompPower F ρ₁ + b * semanticCompPower F ρ₂ := hconv
      _ ≤ a * (P_t - commSensingPower W_mat R_mat) +
            b * (P_t - commSensingPower W_mat R_mat) :=
          add_le_add (mul_le_mul_of_nonneg_left hPow₁ ha) (mul_le_mul_of_nonneg_left hPow₂ hb)
      _ = P_t - commSensingPower W_mat R_mat := by rw [← add_mul, hab, one_mul]

private lemma inv_convex_comb_le {x y a b : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    1 / (a * x + b * y) ≤ a * (1 / x) + b * (1 / y) := by
  have hden : 0 < a * x + b * y := by
    rcases ha.eq_or_lt with rfl | ha'
    · rw [zero_mul, zero_add]; rw [zero_add] at hab; rw [hab, one_mul]; exact hy
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hx) (mul_nonneg hb hy.le)
  rw [div_le_iff₀ hden]
  have hsq : 0 ≤ a * b * (x - y) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  have hxy : 0 < x * y := mul_pos hx hy
  have hident :
      (a * (1 / x) + b * (1 / y)) * (a * x + b * y) - 1 =
        (a * b * (x - y) ^ 2) / (x * y) := by
    have hab2 : a ^ 2 + 2 * a * b + b ^ 2 = 1 := by
      calc a ^ 2 + 2 * a * b + b ^ 2 = (a + b) ^ 2 := by ring
        _ = 1 := by rw [hab, one_pow]
    field_simp [hx.ne', hy.ne']
    nlinarith [hab2]
  linarith [div_nonneg hsq hxy.le]

/-- **Convexity of the Step 3 Maximization Objective under Nonnegative Secrecy Margins**: When
$\log_2 A_k - \log_2 B_k - \log_2(1 + \lambda_k) \geq 0$ for all $k$,
`step3ExtractionObjective` is **convex** (not concave) on the positive orthant
$\{\rho : \forall k, \rho_k > 0\}$. -/
theorem convexOn_step3ExtractionObjective {N K L : ℕ} (h : Fin K → Fin N → ℂ)
    (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) (σ_c_sq : ℝ) (lam_aux : Fin K → ℝ)
    (hmargin : ∀ k : Fin K,
      0 ≤ Real.logb 2 (cuTotalPower h W_mat R_mat σ_c_sq k) -
        Real.logb 2 (cuInterferencePlusNoise h W_mat R_mat σ_c_sq k) -
        Real.logb 2 (1 + lam_aux k)) :
    ConvexOn ℝ {ρ : Fin K → ℝ | ∀ k, 0 < ρ k}
      (step3ExtractionObjective h W_mat R_mat σ_c_sq lam_aux) := by
  have hS : Convex ℝ {ρ : Fin K → ℝ | ∀ k, 0 < ρ k} :=
    (convexOn_semanticCompPower (K := K) (F := 0) le_rfl).1
  refine ⟨hS, fun ρ₁ h₁ ρ₂ h₂ a b ha hb hab ↦ ?_⟩
  simp only [step3ExtractionObjective_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hinv := inv_convex_comb_le (h₁ k) (h₂ k) ha hb hab
  have hmul := mul_le_mul_of_nonneg_right hinv (hmargin k)
  linarith

/-- **Repaired Concavity Condition for Step 3**:
When $\log_2 A_k - \log_2 B_k - \log_2(1 + \lambda_k) \leq 0$ for all $k$ (zero or negative
physical-layer secrecy margin), `step3ExtractionObjective` is concave on the Step 3 feasible set
(provided `hLB` and `hF` hold). -/
theorem concaveOn_step3ExtractionObjective_of_nonpos {N K L G : ℕ} (h : Fin K → Fin N → ℂ)
    (Q : ℝ) (w p : Fin K → Fin G → ℝ) (ς : ℝ) {F : ℝ} (P_t σ_c_sq : ℝ)
    (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) (lam_aux : Fin K → ℝ)
    (hLB : ∀ k : Fin K, 0 < extractionRatioLowerBound Q (w k) (p k)) (hF : 0 ≤ F)
    (hmargin : ∀ k : Fin K,
      Real.logb 2 (cuTotalPower h W_mat R_mat σ_c_sq k) -
        Real.logb 2 (cuInterferencePlusNoise h W_mat R_mat σ_c_sq k) -
        Real.logb 2 (1 + lam_aux k) ≤ 0) :
    ConcaveOn ℝ {ρ : Fin K → ℝ |
        IsStep3ExtractionFeasible h Q w p ς F P_t σ_c_sq W_mat R_mat ρ}
      (step3ExtractionObjective h W_mat R_mat σ_c_sq lam_aux) := by
  refine ⟨convex_setOf_isStep3ExtractionFeasible h Q w p ς P_t σ_c_sq W_mat R_mat hLB hF,
    fun ρ₁ h₁ ρ₂ h₂ a b ha hb hab ↦ ?_⟩
  simp only [step3ExtractionObjective_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hinv := inv_convex_comb_le ((hLB k).trans_le (h₁.1 k).1) ((hLB k).trans_le (h₂.1 k).1)
    ha hb hab
  have hmul := mul_le_mul_of_nonpos_right hinv (hmargin k)
  linarith

/-- **Non-Concavity of the Step 3 Objective under Positive Secrecy (`\label{eq39}`,
`README.md#formalization-notes`)**:
If every user has nonnegative secrecy margin, some user $k_0$ has strictly positive secrecy margin
$\log_2 A_{k_0} - \log_2 B_{k_0} - \log_2(1 + \lambda_{k_0}) > 0$, and there exist two feasible
extraction-ratio profiles $\rho_1, \rho_2$ differing at $k_0$ with positive coordinates, then
`step3ExtractionObjective` is **not** concave on the Step 3 feasible set. -/
theorem not_concaveOn_step3ExtractionObjective_of_pos {N K L G : ℕ} (h : Fin K → Fin N → ℂ)
    (Q : ℝ) (w p : Fin K → Fin G → ℝ) (ς F P_t σ_c_sq : ℝ)
    (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) (lam_aux : Fin K → ℝ)
    (hmargin_nonneg : ∀ k : Fin K,
      0 ≤ Real.logb 2 (cuTotalPower h W_mat R_mat σ_c_sq k) -
        Real.logb 2 (cuInterferencePlusNoise h W_mat R_mat σ_c_sq k) -
        Real.logb 2 (1 + lam_aux k))
    {k₀ : Fin K}
    (hmargin_pos : 0 < Real.logb 2 (cuTotalPower h W_mat R_mat σ_c_sq k₀) -
      Real.logb 2 (cuInterferencePlusNoise h W_mat R_mat σ_c_sq k₀) -
      Real.logb 2 (1 + lam_aux k₀))
    {ρ₁ ρ₂ : Fin K → ℝ}
    (h₁ : IsStep3ExtractionFeasible h Q w p ς F P_t σ_c_sq W_mat R_mat ρ₁)
    (h₂ : IsStep3ExtractionFeasible h Q w p ς F P_t σ_c_sq W_mat R_mat ρ₂)
    (hρ₁_pos : ∀ k, 0 < ρ₁ k) (hρ₂_pos : ∀ k, 0 < ρ₂ k) (hne : ρ₁ k₀ ≠ ρ₂ k₀) :
    ¬ ConcaveOn ℝ {ρ : Fin K → ℝ |
        IsStep3ExtractionFeasible h Q w p ς F P_t σ_c_sq W_mat R_mat ρ}
      (step3ExtractionObjective h W_mat R_mat σ_c_sq lam_aux) := by
  intro hconc
  have hmid := hconc.2 h₁ h₂ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simp only [step3ExtractionObjective_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib] at hmid
  have hstrict :
      ∑ k : Fin K,
        1 / (1 / 2 * ρ₁ k + 1 / 2 * ρ₂ k) *
          (Real.logb 2 (cuTotalPower h W_mat R_mat σ_c_sq k) -
            Real.logb 2 (cuInterferencePlusNoise h W_mat R_mat σ_c_sq k) -
            Real.logb 2 (1 + lam_aux k)) <
      ∑ k : Fin K,
        (1 / 2 * (1 / ρ₁ k *
            (Real.logb 2 (cuTotalPower h W_mat R_mat σ_c_sq k) -
              Real.logb 2 (cuInterferencePlusNoise h W_mat R_mat σ_c_sq k) -
              Real.logb 2 (1 + lam_aux k))) +
          1 / 2 * (1 / ρ₂ k *
            (Real.logb 2 (cuTotalPower h W_mat R_mat σ_c_sq k) -
              Real.logb 2 (cuInterferencePlusNoise h W_mat R_mat σ_c_sq k) -
              Real.logb 2 (1 + lam_aux k)))) := by
    refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨k₀, Finset.mem_univ k₀, ?_⟩
    · have hinv := inv_convex_comb_le (hρ₁_pos k) (hρ₂_pos k)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      have hmul := mul_le_mul_of_nonneg_right hinv (hmargin_nonneg k)
      linarith
    · have hden : 0 < 1 / 2 * ρ₁ k₀ + 1 / 2 * ρ₂ k₀ := by linarith [hρ₁_pos k₀, hρ₂_pos k₀]
      have hinv_lt : 1 / (1 / 2 * ρ₁ k₀ + 1 / 2 * ρ₂ k₀) <
          1 / 2 * (1 / ρ₁ k₀) + 1 / 2 * (1 / ρ₂ k₀) := by
        rw [div_lt_iff₀ hden]
        have hsq : 0 < (ρ₁ k₀ - ρ₂ k₀) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
        have hprod : 0 < ρ₁ k₀ * ρ₂ k₀ := mul_pos (hρ₁_pos k₀) (hρ₂_pos k₀)
        have hident :
            (1 / 2 * (1 / ρ₁ k₀) + 1 / 2 * (1 / ρ₂ k₀)) * (1 / 2 * ρ₁ k₀ + 1 / 2 * ρ₂ k₀) - 1 =
              (ρ₁ k₀ - ρ₂ k₀) ^ 2 / (4 * (ρ₁ k₀ * ρ₂ k₀)) := by
          field_simp [(hρ₁_pos k₀).ne', (hρ₂_pos k₀).ne']
          ring
        linarith [div_pos hsq (by linarith : 0 < 4 * (ρ₁ k₀ * ρ₂ k₀))]
      have hmul := mul_lt_mul_of_pos_right hinv_lt hmargin_pos
      linarith
  linarith

end Step3Extraction

/-! ### Algorithm 1: Alternating-Optimization Monotonicity -/

section Algorithm1Monotonicity

/-- **Step 1 SCA Monotonicity (`\label{alg:1}`, lines 423–426)**:
If $(\mathbf{W}^i, \mathbf{R}^i)$ is PSD with positive noise variance and $(\mathbf{W}^{i+1},
\mathbf{R}^{i+1})$ is Step 1 feasible at expansion point $B^i = B(\mathbf{W}^i, \mathbf{R}^i)$
with non-decreasing Step 1 surrogate objective, then the true `slackSecrecyObjective` is
non-decreasing and SDR feasibility (`IsISSCFeasibleSDR`) is preserved. -/
theorem slackSecrecyObjective_le_of_step1_update {N K L G : ℕ}
    {h : Fin K → Fin N → ℂ} {h_eav : Fin L → Fin N → ℂ} {Q : ℝ}
    {w p : Fin K → Fin G → ℝ} {ς F P_t : ℝ} {R_d : Matrix (Fin N) (Fin N) ℂ}
    {ξ σ_c_sq σ_r_sq : ℝ} {ρ lam_aux : Fin K → ℝ}
    {W_prev W_next : Fin K → Matrix (Fin N) (Fin N) ℂ}
    {R_prev R_next : Fin L → Matrix (Fin N) (Fin N) ℂ}
    (hW_prev : ∀ k, (W_prev k).PosSemidef) (hR_prev : ∀ l, (R_prev l).PosSemidef)
    (hσ_c : 0 < σ_c_sq) (hρ_bounds : ∀ k, extractionRatioLowerBound Q (w k) (p k) ≤ ρ k ∧ ρ k ≤ 1)
    (hρ_pos : ∀ k, 0 < ρ k)
    (hStep1 : IsStep1BeamformingFeasible h h_eav ς F P_t R_d ξ σ_c_sq σ_r_sq
      (cuInterferencePlusNoise h W_prev R_prev σ_c_sq) ρ lam_aux W_next R_next)
    (himprove : step1BeamformingObjective h σ_c_sq
        (cuInterferencePlusNoise h W_prev R_prev σ_c_sq) ρ lam_aux W_prev R_prev ≤
      step1BeamformingObjective h σ_c_sq
        (cuInterferencePlusNoise h W_prev R_prev σ_c_sq) ρ lam_aux W_next R_next) :
    slackSecrecyObjective h W_prev R_prev σ_c_sq ρ lam_aux ≤
      slackSecrecyObjective h W_next R_next σ_c_sq ρ lam_aux ∧
    IsISSCFeasibleSDR h Q w p ς F P_t R_d ξ σ_c_sq W_next R_next ρ := by
  have hB_pos : ∀ k, 0 < cuInterferencePlusNoise h W_prev R_prev σ_c_sq k :=
    fun k ↦ cuInterferencePlusNoise_pos h hW_prev hR_prev hσ_c k
  have hW_next : ∀ k, (W_next k).PosSemidef := fun k ↦ (hStep1.2.2.2.2.1 k).1
  have hR_next : ∀ l, (R_next l).PosSemidef := fun l ↦ (hStep1.2.2.2.2.2 l).1
  have hprev_eq :
      step1BeamformingObjective h σ_c_sq (cuInterferencePlusNoise h W_prev R_prev σ_c_sq)
          ρ lam_aux W_prev R_prev =
        slackSecrecyObjective h W_prev R_prev σ_c_sq ρ lam_aux := by
    rw [step1BeamformingObjective_eq_surrogateSDRObjective_self,
      surrogateSDRObjective_eq_slackSecrecyObjective_self h hW_prev hR_prev hσ_c ρ lam_aux]
  have hnext_le :
      step1BeamformingObjective h σ_c_sq (cuInterferencePlusNoise h W_prev R_prev σ_c_sq)
          ρ lam_aux W_next R_next ≤
        slackSecrecyObjective h W_next R_next σ_c_sq ρ lam_aux := by
    rw [step1BeamformingObjective_def, slackSecrecyObjective_def]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [slackSecrecyTerm_def]
    exact sub_le_sub_right
      (surrogateSemanticRate_le_semanticRate h hW_next hR_next hσ_c (hρ_pos k) (hB_pos k)) _
  refine ⟨by linarith, ⟨hρ_bounds, fun k ↦ ?_, hStep1.2.2.1, hStep1.2.2.2.1,
    hStep1.2.2.2.2.1, hStep1.2.2.2.2.2⟩⟩
  exact (hStep1.1 k).trans
    (surrogateSemanticRate_le_semanticRate h hW_next hR_next hσ_c (hρ_pos k) (hB_pos k))

/-- **Step 2 Slack Update Monotonicity (`\label{alg:1}`, lines 427–430)**:
Updating `lam_prev` (any Step 2 feasible slack profile) to `optimalSlackLambda` does not decrease
`slackSecrecyObjective`. -/
theorem slackSecrecyObjective_le_of_step2_update {N K L : ℕ} [NeZero L]
    (h : Fin K → Fin N → ℂ) (h_eav : Fin L → Fin N → ℂ)
    {W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ}
    {R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ} {σ_c_sq σ_r_sq : ℝ}
    {ρ lam_prev : Fin K → ℝ}
    (hW : ∀ k, (W_mat k).PosSemidef) (hR : ∀ l, (R_mat l).PosSemidef)
    (hσ_r : 0 < σ_r_sq) (hρ_pos : ∀ k, 0 < ρ k)
    (hFeas : IsStep2SlackFeasible h_eav W_mat R_mat σ_r_sq lam_prev) :
    slackSecrecyObjective h W_mat R_mat σ_c_sq ρ lam_prev ≤
      slackSecrecyObjective h W_mat R_mat σ_c_sq ρ
        (optimalSlackLambda h_eav W_mat R_mat σ_r_sq) := by
  rw [slackSecrecyObjective_def, slackSecrecyObjective_def]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [slackSecrecyTerm_def, slackSecrecyTerm_def]
  refine sub_le_sub_left ?_ _
  have hopt_nonneg : 0 ≤ optimalSlackLambda h_eav W_mat R_mat σ_r_sq k := by
    rw [optimalSlackLambda_def, Finset.le_sup'_iff]
    exact ⟨0, Finset.mem_univ 0, eavesdropperSNR_nonneg h_eav hW hR hσ_r 0 k⟩
  have hopt_le : optimalSlackLambda h_eav W_mat R_mat σ_r_sq k ≤ lam_prev k :=
    optimalSlackLambda_le_of_isStep2SlackFeasible hFeas k
  exact mul_le_mul_of_nonneg_left
    (Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith))
    (one_div_nonneg.mpr (hρ_pos k).le)

/-- **Step 3 Extraction Update Monotonicity (`\label{alg:1}`, line 431)**:
Any Step 3 feasible update `ρ_next` with non-decreasing `step3ExtractionObjective` does not
decrease `slackSecrecyObjective` and preserves SDR feasibility `IsISSCFeasibleSDR`. -/
theorem slackSecrecyObjective_le_of_step3_update {N K L G : ℕ}
    {h : Fin K → Fin N → ℂ} {Q : ℝ} {w p : Fin K → Fin G → ℝ}
    {ς F P_t : ℝ} {R_d : Matrix (Fin N) (Fin N) ℂ} {ξ σ_c_sq : ℝ}
    {W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ}
    {R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ} {ρ_prev ρ_next lam_aux : Fin K → ℝ}
    (hW : ∀ k, (W_mat k).PosSemidef ∧ (W_mat k).IsHermitian)
    (hR : ∀ l, (R_mat l).PosSemidef ∧ (R_mat l).IsHermitian)
    (hBeam : satisfiesBeampatternMismatch R_d W_mat R_mat ξ) (hσ_c : 0 < σ_c_sq)
    (hStep3 : IsStep3ExtractionFeasible h Q w p ς F P_t σ_c_sq W_mat R_mat ρ_next)
    (himprove : step3ExtractionObjective h W_mat R_mat σ_c_sq lam_aux ρ_prev ≤
      step3ExtractionObjective h W_mat R_mat σ_c_sq lam_aux ρ_next) :
    slackSecrecyObjective h W_mat R_mat σ_c_sq ρ_prev lam_aux ≤
      slackSecrecyObjective h W_mat R_mat σ_c_sq ρ_next lam_aux ∧
    IsISSCFeasibleSDR h Q w p ς F P_t R_d ξ σ_c_sq W_mat R_mat ρ_next := by
  have hW_psd : ∀ k, (W_mat k).PosSemidef := fun k ↦ (hW k).1
  have hR_psd : ∀ l, (R_mat l).PosSemidef := fun l ↦ (hR l).1
  rw [← step3ExtractionObjective_eq_slackSecrecyObjective h hW_psd hR_psd hσ_c lam_aux ρ_prev,
    ← step3ExtractionObjective_eq_slackSecrecyObjective h hW_psd hR_psd hσ_c lam_aux ρ_next]
  refine ⟨himprove, hStep3.1, fun k ↦ ?_, ?_, hBeam, hW, hR⟩
  · rw [userSemanticRate_eq_sub_logb h hW_psd hR_psd hσ_c ρ_next k]
    exact hStep3.2.1 k
  · rw [satisfiesPowerBudget_iff]
    linarith [hStep3.2.2]

/-- **Combined Outer-Iteration Monotonicity of Algorithm 1**:
One complete alternating-optimization sweep (Step 1 beamforming update → Step 2 exact slack update
→ Step 3 extraction-ratio update) preserves SDR feasibility (`IsISSCFeasibleSDR`) and never
decreases the auxiliary slack secrecy objective `slackSecrecyObjective`. -/
theorem slackSecrecyObjective_le_of_alg1_iteration {N K L G : ℕ} [NeZero L]
    {h : Fin K → Fin N → ℂ} {h_eav : Fin L → Fin N → ℂ} {Q : ℝ}
    {w p : Fin K → Fin G → ℝ} {ς F P_t : ℝ} {R_d : Matrix (Fin N) (Fin N) ℂ}
    {ξ σ_c_sq σ_r_sq : ℝ}
    {W_prev W_next : Fin K → Matrix (Fin N) (Fin N) ℂ}
    {R_prev R_next : Fin L → Matrix (Fin N) (Fin N) ℂ}
    {ρ_prev ρ_next lam_prev : Fin K → ℝ}
    (hW_prev : ∀ k, (W_prev k).PosSemidef) (hR_prev : ∀ l, (R_prev l).PosSemidef)
    (hσ_c : 0 < σ_c_sq) (hσ_r : 0 < σ_r_sq)
    (hρ_prev_pos : ∀ k, 0 < ρ_prev k)
    (hStep1 : IsStep1BeamformingFeasible h h_eav ς F P_t R_d ξ σ_c_sq σ_r_sq
      (cuInterferencePlusNoise h W_prev R_prev σ_c_sq) ρ_prev lam_prev W_next R_next)
    (himprove1 : step1BeamformingObjective h σ_c_sq
        (cuInterferencePlusNoise h W_prev R_prev σ_c_sq) ρ_prev lam_prev W_prev R_prev ≤
      step1BeamformingObjective h σ_c_sq
        (cuInterferencePlusNoise h W_prev R_prev σ_c_sq) ρ_prev lam_prev W_next R_next)
    (hStep3 : IsStep3ExtractionFeasible h Q w p ς F P_t σ_c_sq W_next R_next ρ_next)
    (himprove3 :
      step3ExtractionObjective h W_next R_next σ_c_sq
          (optimalSlackLambda h_eav W_next R_next σ_r_sq) ρ_prev ≤
        step3ExtractionObjective h W_next R_next σ_c_sq
          (optimalSlackLambda h_eav W_next R_next σ_r_sq) ρ_next) :
    slackSecrecyObjective h W_prev R_prev σ_c_sq ρ_prev lam_prev ≤
      slackSecrecyObjective h W_next R_next σ_c_sq ρ_next
        (optimalSlackLambda h_eav W_next R_next σ_r_sq) ∧
    IsISSCFeasibleSDR h Q w p ς F P_t R_d ξ σ_c_sq W_next R_next ρ_next := by
  have hB_pos : ∀ k, 0 < cuInterferencePlusNoise h W_prev R_prev σ_c_sq k :=
    fun k ↦ cuInterferencePlusNoise_pos h hW_prev hR_prev hσ_c k
  have hW_next_psd : ∀ k, (W_next k).PosSemidef := fun k ↦ (hStep1.2.2.2.2.1 k).1
  have hR_next_psd : ∀ l, (R_next l).PosSemidef := fun l ↦ (hStep1.2.2.2.2.2 l).1
  have hprev_eq :
      step1BeamformingObjective h σ_c_sq (cuInterferencePlusNoise h W_prev R_prev σ_c_sq)
          ρ_prev lam_prev W_prev R_prev =
        slackSecrecyObjective h W_prev R_prev σ_c_sq ρ_prev lam_prev := by
    rw [step1BeamformingObjective_eq_surrogateSDRObjective_self,
      surrogateSDRObjective_eq_slackSecrecyObjective_self h hW_prev hR_prev hσ_c ρ_prev lam_prev]
  have hnext_le :
      step1BeamformingObjective h σ_c_sq (cuInterferencePlusNoise h W_prev R_prev σ_c_sq)
          ρ_prev lam_prev W_next R_next ≤
        slackSecrecyObjective h W_next R_next σ_c_sq ρ_prev lam_prev := by
    rw [step1BeamformingObjective_def, slackSecrecyObjective_def]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [slackSecrecyTerm_def]
    exact sub_le_sub_right
      (surrogateSemanticRate_le_semanticRate h hW_next_psd hR_next_psd hσ_c
        (hρ_prev_pos k) (hB_pos k)) _
  have h1 : slackSecrecyObjective h W_prev R_prev σ_c_sq ρ_prev lam_prev ≤
      slackSecrecyObjective h W_next R_next σ_c_sq ρ_prev lam_prev := by linarith
  have hStep2_feas : IsStep2SlackFeasible h_eav W_next R_next σ_r_sq lam_prev := fun k l ↦
    (linearizedEavesdropperSNR_iff h_eav W_next hR_next_psd hσ_r lam_prev k l).mp
      (hStep1.2.1 k l)
  have h2 := slackSecrecyObjective_le_of_step2_update (σ_c_sq := σ_c_sq) h h_eav hW_next_psd
    hR_next_psd hσ_r hρ_prev_pos hStep2_feas
  have h3 := slackSecrecyObjective_le_of_step3_update hStep1.2.2.2.2.1 hStep1.2.2.2.2.2
    hStep1.2.2.2.1 hσ_c hStep3 himprove3
  exact ⟨(h1.trans h2).trans h3.1, h3.2⟩

end Algorithm1Monotonicity

end Papers.arxiv_2401_17108
