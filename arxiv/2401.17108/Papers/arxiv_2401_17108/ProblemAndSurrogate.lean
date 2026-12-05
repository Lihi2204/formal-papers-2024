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

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2401_17108.SemanticAndSensing

import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# ISSC Joint Optimization Problem Formulation and First-Order Taylor Surrogate

Formalization of Section III-A and the first half of Section III-B (`\label{eq26}`–`\label{eq36}`)
of `arXiv:2401.17108v1`:

1. **Joint ISSC Optimization Problem (`\label{eq26}`–`\label{eq27}`)**: per-user semantic
   transmission rate and eavesdropper semantic rate, per-user worst-case semantic secrecy rate
   (SSR) and sum SSR objective, semidefinite relaxation (SDR) feasibility (`IsISSCFeasibleSDR`),
   full rank-one constrained ISSC feasibility (`IsISSCFeasible`), rank-one characterizations, and
   BLEU quality guarantee for feasible solutions.
2. **Auxiliary Slack Reformulation (`\label{eq28}`–`\label{eq29}`)**: auxiliary slack secrecy
   objective and SNR upper-bound constraint, global lower-bound property relative to the worst-case
   SSR, tightness when $\lambda_k = \max_l \Gamma_{l|k}$, and exact equality with
   `sumSemanticSecrecyRate` in the nonnegative-secrecy regime.
3. **First-Order Taylor Minorization and Surrogate SDR (`\label{eq30}`–`\label{eq36}`)**:
   difference-of-logarithms expansion of $S_k$, first-order Taylor upper bound for $\log_2$
   (with tangent tightness and strictness away from the expansion point), concave lower-bound
   surrogates for $S_k$ and $-\frac{1}{\rho_k}\log_2(1 + \lambda_k)$, concavity of the semantic
   rate surrogate in $(\mathbf{W}, \mathbf{R})$, and feasibility implication, global lower-bound
   property, and tangent-point tightness for the Taylor surrogate SDR problem.

## Main declarations

- `Papers.arxiv_2401_17108.userSemanticRate`,
  `Papers.arxiv_2401_17108.userEavesdropperRate`,
  `Papers.arxiv_2401_17108.userWorstCaseSSR`,
  `Papers.arxiv_2401_17108.userWorstCaseSSR_eq_max_sub_sup'`,
  `Papers.arxiv_2401_17108.sumSemanticSecrecyRate`,
  `Papers.arxiv_2401_17108.IsISSCFeasibleSDR`,
  `Papers.arxiv_2401_17108.IsISSCFeasible`,
  `Papers.arxiv_2401_17108.rank_beamRankOneMatrix_of_ne_zero`,
  `Papers.arxiv_2401_17108.rank_beamRankOneMatrix_eq_one_iff`,
  `Papers.arxiv_2401_17108.isISSCFeasible_beamRankOneMatrix_of_isISSCFeasibleSDR`,
  `Papers.arxiv_2401_17108.bleuScore_ge_of_isISSCFeasibleSDR`.
- `Papers.arxiv_2401_17108.slackSecrecyTerm`,
  `Papers.arxiv_2401_17108.slackSecrecyObjective`,
  `Papers.arxiv_2401_17108.SatisfiesSlackSNRBound`,
  `Papers.arxiv_2401_17108.slackSecrecyObjective_le_sumSemanticSecrecyRate`,
  `Papers.arxiv_2401_17108.slackSecrecyObjective_eq_sumSemanticSecrecyRate_of_eq_sup'`.
- `Papers.arxiv_2401_17108.userSemanticRate_eq_sub_logb`,
  `Papers.arxiv_2401_17108.taylorLogbUpper`,
  `Papers.arxiv_2401_17108.logb_le_taylorLogbUpper`,
  `Papers.arxiv_2401_17108.surrogateSemanticRate`,
  `Papers.arxiv_2401_17108.surrogateSemanticRate_le_semanticRate`,
  `Papers.arxiv_2401_17108.concaveOn_surrogateSemanticRate`,
  `Papers.arxiv_2401_17108.surrogateNegEavesdropperLog`,
  `Papers.arxiv_2401_17108.surrogateNegEavesdropperLog_le`,
  `Papers.arxiv_2401_17108.surrogateSDRObjective`,
  `Papers.arxiv_2401_17108.IsSurrogateSDRFeasible`,
  `Papers.arxiv_2401_17108.isISSCFeasibleSDR_of_isSurrogateSDRFeasible`,
  `Papers.arxiv_2401_17108.surrogateSDRObjective_le_slackSecrecyObjective`,
  `Papers.arxiv_2401_17108.surrogateSDRObjective_eq_slackSecrecyObjective_self`.

## Source correspondence

- `\label{eq26}`, `\label{eq26a}`–`\label{eq26g}`, `\label{eq26new}`: `userSemanticRate`,
  `userEavesdropperRate`, `userWorstCaseSSR`, `sumSemanticSecrecyRate`, `IsISSCFeasibleSDR`,
  `IsISSCFeasible`, `rank_beamRankOneMatrix_of_ne_zero`, `rank_beamRankOneMatrix_eq_one_iff`,
  `isISSCFeasible_beamRankOneMatrix_of_isISSCFeasibleSDR`, `bleuScore_ge_of_isISSCFeasibleSDR`.
- `\label{eq27}`: `userWorstCaseSSR_eq_max_sub_sup'`.
- `\label{eq28}`–`\label{eq29}`: `slackSecrecyTerm`, `slackSecrecyObjective`,
  `SatisfiesSlackSNRBound`, `slackSecrecyTerm_le_userWorstCaseSSR`,
  `slackSecrecyObjective_le_sumSemanticSecrecyRate`, `slackSecrecyTerm_eq_sub_sup'_of_eq_sup'`,
  `slackSecrecyObjective_eq_sumSemanticSecrecyRate_of_eq_sup'`.
- `\label{eq30}`: `userSemanticRate_eq_sub_logb`, `taylorLogbUpper`, `logb_le_taylorLogbUpper`,
  `surrogateSemanticRate`, `surrogateSemanticRate_le_semanticRate`, `surrogateSemanticRate_self`,
  `concaveOn_surrogateSemanticRate`.
- `\label{eq31}`: `surrogateNegEavesdropperLog`, `surrogateNegEavesdropperLog_le`,
  `surrogateNegEavesdropperLog_self`.
- `\label{eq36}`, `\label{eq36a}`–`\label{eq36h}`, `\label{eq36new}`: `surrogateSDRObjective`,
  `IsSurrogateSDRFeasible`, `isISSCFeasibleSDR_of_isSurrogateSDRFeasible`,
  `surrogateSDRObjective_le_slackSecrecyObjective`,
  `surrogateSDRObjective_eq_slackSecrecyObjective_self`.
-/

@[expose] public section

open scoped ComplexConjugate ComplexOrder Matrix

namespace Papers.arxiv_2401_17108

/-! ### Section III-A: Joint ISSC Problem Formulation (`\label{eq26}`–`\label{eq27}`) -/

section ProblemFormulation

/-- Semantic transmission rate $S_k = \frac{1}{\rho_k}\log_2(1 + \gamma_k)$ of the $k$-th cellular
user under extraction-ratio profile `ρ` and beamforming matrices `(W_mat, R_mat)`. -/
noncomputable def userSemanticRate {N K L : ℕ} (h : Fin K → Fin N → ℂ)
    (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) (σ_c_sq : ℝ)
    (ρ : Fin K → ℝ) (k : Fin K) : ℝ :=
  semanticRate (ρ k) (cuSINR h W_mat R_mat σ_c_sq k)
lemma userSemanticRate_def {N K L : ℕ} (h : Fin K → Fin N → ℂ)
    (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) (σ_c_sq : ℝ)
    (ρ : Fin K → ℝ) (k : Fin K) :
    userSemanticRate h W_mat R_mat σ_c_sq ρ k =
      semanticRate (ρ k) (cuSINR h W_mat R_mat σ_c_sq k) := rfl
@[simp, grind =] lemma userSemanticRate_one_extraction {N K L : ℕ} (h : Fin K → Fin N → ℂ)
    (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) (σ_c_sq : ℝ) (k : Fin K) :
    userSemanticRate h W_mat R_mat σ_c_sq (fun _ ↦ 1) k =
      Real.logb 2 (1 + cuSINR h W_mat R_mat σ_c_sq k) := by
  simp [userSemanticRate_def]

/-- For positive semidefinite beamforming matrices, positive CU noise variance $\sigma_c^2 > 0$,
and positive extraction ratio $\rho_k > 0$, the CU semantic rate $S_k$ is nonnegative. -/
theorem userSemanticRate_nonneg {N K L : ℕ} (h : Fin K → Fin N → ℂ)
    {W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ}
    {R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ} {σ_c_sq : ℝ} {ρ : Fin K → ℝ}
    (hW : ∀ k', (W_mat k').PosSemidef) (hR : ∀ l, (R_mat l).PosSemidef)
    (hσ : 0 < σ_c_sq) {k : Fin K} (hρ : 0 < ρ k) :
    0 ≤ userSemanticRate h W_mat R_mat σ_c_sq ρ k :=
  semanticRate_nonneg hρ (cuSINR_nonneg h hW hR hσ k)

/-- Eavesdropper semantic transmission rate $S_{l|k} = \frac{1}{\rho_k}\log_2(1 + \Gamma_{l|k})$ at
the $l$-th target/eavesdropper regarding the $k$-th cellular user. -/
noncomputable def userEavesdropperRate {N K L : ℕ} (h_eav : Fin L → Fin N → ℂ)
    (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) (σ_r_sq : ℝ)
    (ρ : Fin K → ℝ) (k : Fin K) (l : Fin L) : ℝ :=
  eavesdropperSemanticRate (ρ k) (eavesdropperSNR h_eav W_mat R_mat σ_r_sq l k)
lemma userEavesdropperRate_def {N K L : ℕ} (h_eav : Fin L → Fin N → ℂ)
    (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) (σ_r_sq : ℝ)
    (ρ : Fin K → ℝ) (k : Fin K) (l : Fin L) :
    userEavesdropperRate h_eav W_mat R_mat σ_r_sq ρ k l =
      eavesdropperSemanticRate (ρ k) (eavesdropperSNR h_eav W_mat R_mat σ_r_sq l k) := rfl
@[simp, grind =] lemma userEavesdropperRate_one_extraction {N K L : ℕ}
    (h_eav : Fin L → Fin N → ℂ)
    (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) (σ_r_sq : ℝ) (k : Fin K) (l : Fin L) :
    userEavesdropperRate h_eav W_mat R_mat σ_r_sq (fun _ ↦ 1) k l =
      Real.logb 2 (1 + eavesdropperSNR h_eav W_mat R_mat σ_r_sq l k) := by
  simp [userEavesdropperRate_def, eavesdropperSemanticRate_def]

/-- For positive semidefinite beamforming matrices, positive radar noise variance $\sigma_r^2 > 0$,
and positive extraction ratio $\rho_k > 0$, the eavesdropper semantic rate $S_{l|k}$ is
nonnegative. -/
theorem userEavesdropperRate_nonneg {N K L : ℕ} (h_eav : Fin L → Fin N → ℂ)
    {W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ}
    {R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ} {σ_r_sq : ℝ} {ρ : Fin K → ℝ}
    (hW : ∀ k', (W_mat k').PosSemidef) (hR : ∀ l', (R_mat l').PosSemidef)
    (hσ : 0 < σ_r_sq) {k : Fin K} (hρ : 0 < ρ k) (l : Fin L) :
    0 ≤ userEavesdropperRate h_eav W_mat R_mat σ_r_sq ρ k l :=
  semanticRate_nonneg hρ (eavesdropperSNR_nonneg h_eav hW hR hσ l k)

/-- Worst-case semantic secrecy rate $\mathrm{SSR}_k = \min_{l \in \mathcal{L}} [S_k - S_{l|k}]^+$
of the $k$-th cellular user across all $L$ targets/eavesdroppers (`[NeZero L]`). -/
noncomputable def userWorstCaseSSR {N K L : ℕ} [NeZero L] (h : Fin K → Fin N → ℂ)
    (h_eav : Fin L → Fin N → ℂ)
    (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) (σ_c_sq σ_r_sq : ℝ)
    (ρ : Fin K → ℝ) (k : Fin K) : ℝ :=
  worstCaseSSR (userSemanticRate h W_mat R_mat σ_c_sq ρ k)
    (userEavesdropperRate h_eav W_mat R_mat σ_r_sq ρ k)
lemma userWorstCaseSSR_def {N K L : ℕ} [NeZero L] (h : Fin K → Fin N → ℂ)
    (h_eav : Fin L → Fin N → ℂ)
    (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) (σ_c_sq σ_r_sq : ℝ)
    (ρ : Fin K → ℝ) (k : Fin K) :
    userWorstCaseSSR h h_eav W_mat R_mat σ_c_sq σ_r_sq ρ k =
      worstCaseSSR (userSemanticRate h W_mat R_mat σ_c_sq ρ k)
        (userEavesdropperRate h_eav W_mat R_mat σ_r_sq ρ k) := rfl

/-- The per-user worst-case semantic secrecy rate $\mathrm{SSR}_k$ is always nonnegative. -/
theorem userWorstCaseSSR_nonneg {N K L : ℕ} [NeZero L] (h : Fin K → Fin N → ℂ)
    (h_eav : Fin L → Fin N → ℂ)
    (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) (σ_c_sq σ_r_sq : ℝ)
    (ρ : Fin K → ℝ) (k : Fin K) :
    0 ≤ userWorstCaseSSR h h_eav W_mat R_mat σ_c_sq σ_r_sq ρ k :=
  worstCaseSSR_nonneg _ _

/-- **Per-User Worst-Case SSR Reformulation**:
$\mathrm{SSR}_k = [S_k - \max_{l \in \mathcal{L}} S_{l|k}]^+$. -/
theorem userWorstCaseSSR_eq_max_sub_sup' {N K L : ℕ} [NeZero L] (h : Fin K → Fin N → ℂ)
    (h_eav : Fin L → Fin N → ℂ)
    (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) (σ_c_sq σ_r_sq : ℝ)
    (ρ : Fin K → ℝ) (k : Fin K) :
    userWorstCaseSSR h h_eav W_mat R_mat σ_c_sq σ_r_sq ρ k =
      max 0 (userSemanticRate h W_mat R_mat σ_c_sq ρ k -
        Finset.univ.sup' Finset.univ_nonempty
          (userEavesdropperRate h_eav W_mat R_mat σ_r_sq ρ k)) :=
  worstCaseSSR_eq_max_sub_sup' _ _

/-- Sum semantic secrecy rate objective $\sum_{k=1}^K \mathrm{SSR}_k$. -/
noncomputable def sumSemanticSecrecyRate {N K L : ℕ} [NeZero L] (h : Fin K → Fin N → ℂ)
    (h_eav : Fin L → Fin N → ℂ)
    (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) (σ_c_sq σ_r_sq : ℝ)
    (ρ : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, userWorstCaseSSR h h_eav W_mat R_mat σ_c_sq σ_r_sq ρ k
lemma sumSemanticSecrecyRate_def {N K L : ℕ} [NeZero L] (h : Fin K → Fin N → ℂ)
    (h_eav : Fin L → Fin N → ℂ)
    (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) (σ_c_sq σ_r_sq : ℝ)
    (ρ : Fin K → ℝ) :
    sumSemanticSecrecyRate h h_eav W_mat R_mat σ_c_sq σ_r_sq ρ =
      ∑ k : Fin K, userWorstCaseSSR h h_eav W_mat R_mat σ_c_sq σ_r_sq ρ k := rfl

/-- The sum semantic secrecy rate $\sum_{k=1}^K \mathrm{SSR}_k$ is always nonnegative. -/
theorem sumSemanticSecrecyRate_nonneg {N K L : ℕ} [NeZero L] (h : Fin K → Fin N → ℂ)
    (h_eav : Fin L → Fin N → ℂ)
    (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) (σ_c_sq σ_r_sq : ℝ)
    (ρ : Fin K → ℝ) :
    0 ≤ sumSemanticSecrecyRate h h_eav W_mat R_mat σ_c_sq σ_r_sq ρ :=
  Finset.sum_nonneg fun k _ ↦ userWorstCaseSSR_nonneg h h_eav W_mat R_mat σ_c_sq σ_r_sq ρ k

/-- Semidefinite relaxation (SDR) feasibility predicate for the joint ISSC optimization problem
(`\label{eq26b}`–`\label{eq26f}`, dropping the rank-one constraint `\label{eq26g}`). -/
def IsISSCFeasibleSDR {N K L G : ℕ} (h : Fin K → Fin N → ℂ) (Q : ℝ)
    (w p : Fin K → Fin G → ℝ) (ς F P_t : ℝ) (R_d : Matrix (Fin N) (Fin N) ℂ)
    (ξ σ_c_sq : ℝ) (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) (ρ : Fin K → ℝ) : Prop :=
  (∀ k : Fin K, extractionRatioLowerBound Q (w k) (p k) ≤ ρ k ∧ ρ k ≤ 1) ∧
  (∀ k : Fin K, ς ≤ userSemanticRate h W_mat R_mat σ_c_sq ρ k) ∧
  satisfiesPowerBudget F ρ W_mat R_mat P_t ∧
  satisfiesBeampatternMismatch R_d W_mat R_mat ξ ∧
  (∀ k : Fin K, (W_mat k).PosSemidef ∧ (W_mat k).IsHermitian) ∧
  (∀ l : Fin L, (R_mat l).PosSemidef ∧ (R_mat l).IsHermitian)

lemma isISSCFeasibleSDR_def {N K L G : ℕ} (h : Fin K → Fin N → ℂ) (Q : ℝ)
    (w p : Fin K → Fin G → ℝ) (ς F P_t : ℝ) (R_d : Matrix (Fin N) (Fin N) ℂ)
    (ξ σ_c_sq : ℝ) (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) (ρ : Fin K → ℝ) :
    IsISSCFeasibleSDR h Q w p ς F P_t R_d ξ σ_c_sq W_mat R_mat ρ =
      ((∀ k : Fin K, extractionRatioLowerBound Q (w k) (p k) ≤ ρ k ∧ ρ k ≤ 1) ∧
      (∀ k : Fin K, ς ≤ userSemanticRate h W_mat R_mat σ_c_sq ρ k) ∧
      satisfiesPowerBudget F ρ W_mat R_mat P_t ∧
      satisfiesBeampatternMismatch R_d W_mat R_mat ξ ∧
      (∀ k : Fin K, (W_mat k).PosSemidef ∧ (W_mat k).IsHermitian) ∧
      (∀ l : Fin L, (R_mat l).PosSemidef ∧ (R_mat l).IsHermitian)) := rfl

@[simp, grind =] lemma isISSCFeasibleSDR_iff {N K L G : ℕ} (h : Fin K → Fin N → ℂ) (Q : ℝ)
    (w p : Fin K → Fin G → ℝ) (ς F P_t : ℝ) (R_d : Matrix (Fin N) (Fin N) ℂ)
    (ξ σ_c_sq : ℝ) (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) (ρ : Fin K → ℝ) :
    IsISSCFeasibleSDR h Q w p ς F P_t R_d ξ σ_c_sq W_mat R_mat ρ ↔
      (∀ k : Fin K, extractionRatioLowerBound Q (w k) (p k) ≤ ρ k ∧ ρ k ≤ 1) ∧
      (∀ k : Fin K, ς ≤ userSemanticRate h W_mat R_mat σ_c_sq ρ k) ∧
      satisfiesPowerBudget F ρ W_mat R_mat P_t ∧
      satisfiesBeampatternMismatch R_d W_mat R_mat ξ ∧
      (∀ k : Fin K, (W_mat k).PosSemidef ∧ (W_mat k).IsHermitian) ∧
      (∀ l : Fin L, (R_mat l).PosSemidef ∧ (R_mat l).IsHermitian) := .rfl

/-- Full feasibility predicate for the joint ISSC beamforming and extraction-ratio optimization
problem (`\label{eq26b}`–`\label{eq26g}`), combining `IsISSCFeasibleSDR` with the rank-one
communication beamforming constraint $\mathrm{rank}(\mathbf{W}_k) = 1$ for all $k$. -/
def IsISSCFeasible {N K L G : ℕ} (h : Fin K → Fin N → ℂ) (Q : ℝ)
    (w p : Fin K → Fin G → ℝ) (ς F P_t : ℝ) (R_d : Matrix (Fin N) (Fin N) ℂ)
    (ξ σ_c_sq : ℝ) (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) (ρ : Fin K → ℝ) : Prop :=
  IsISSCFeasibleSDR h Q w p ς F P_t R_d ξ σ_c_sq W_mat R_mat ρ ∧
  ∀ k : Fin K, (W_mat k).rank = 1

lemma isISSCFeasible_def {N K L G : ℕ} (h : Fin K → Fin N → ℂ) (Q : ℝ)
    (w p : Fin K → Fin G → ℝ) (ς F P_t : ℝ) (R_d : Matrix (Fin N) (Fin N) ℂ)
    (ξ σ_c_sq : ℝ) (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) (ρ : Fin K → ℝ) :
    IsISSCFeasible h Q w p ς F P_t R_d ξ σ_c_sq W_mat R_mat ρ =
      (IsISSCFeasibleSDR h Q w p ς F P_t R_d ξ σ_c_sq W_mat R_mat ρ ∧
      ∀ k : Fin K, (W_mat k).rank = 1) := rfl

@[simp, grind =] lemma isISSCFeasible_iff {N K L G : ℕ} (h : Fin K → Fin N → ℂ) (Q : ℝ)
    (w p : Fin K → Fin G → ℝ) (ς F P_t : ℝ) (R_d : Matrix (Fin N) (Fin N) ℂ)
    (ξ σ_c_sq : ℝ) (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) (ρ : Fin K → ℝ) :
    IsISSCFeasible h Q w p ς F P_t R_d ξ σ_c_sq W_mat R_mat ρ ↔
      IsISSCFeasibleSDR h Q w p ς F P_t R_d ξ σ_c_sq W_mat R_mat ρ ∧
      ∀ k : Fin K, (W_mat k).rank = 1 := .rfl

/-- Every rank-one feasible ISSC solution satisfies the SDR relaxation `IsISSCFeasibleSDR`. -/
theorem IsISSCFeasible.isISSCFeasibleSDR {N K L G : ℕ} {h : Fin K → Fin N → ℂ} {Q : ℝ}
    {w p : Fin K → Fin G → ℝ} {ς F P_t : ℝ} {R_d : Matrix (Fin N) (Fin N) ℂ}
    {ξ σ_c_sq : ℝ} {W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ}
    {R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ} {ρ : Fin K → ℝ}
    (hFeas : IsISSCFeasible h Q w p ς F P_t R_d ξ σ_c_sq W_mat R_mat ρ) :
    IsISSCFeasibleSDR h Q w p ς F P_t R_d ξ σ_c_sq W_mat R_mat ρ :=
  hFeas.1

/-- Any rank-one beamforming matrix $\mathbf{W}_k = \mathbf{w}_k \mathbf{w}_k^H$ formed from a
non-zero beamforming vector $\mathbf{w}_k \neq 0$ has matrix rank equal to $1$. -/
theorem rank_beamRankOneMatrix_of_ne_zero {N : ℕ} {w : Fin N → ℂ} (hw : w ≠ 0) :
    (beamRankOneMatrix w).rank = 1 := by
  have hle : (beamRankOneMatrix w).rank ≤ 1 := by
    rw [beamRankOneMatrix_def]
    exact Matrix.rank_vecMulVec_le w (star w)
  obtain ⟨i, hi⟩ : ∃ i : Fin N, w i ≠ 0 := Function.ne_iff.mp hw
  have hsub_le :
      ((beamRankOneMatrix w).submatrix (fun _ : Fin 1 ↦ i) (fun _ : Fin 1 ↦ i)).rank ≤
        (beamRankOneMatrix w).rank :=
    Matrix.rank_submatrix_le (beamRankOneMatrix w) (fun _ : Fin 1 ↦ i) (fun _ : Fin 1 ↦ i)
  have hdet :
      ((beamRankOneMatrix w).submatrix (fun _ : Fin 1 ↦ i) (fun _ : Fin 1 ↦ i)).det ≠ 0 := by
    rw [Matrix.det_fin_one]
    simp [beamRankOneMatrix_apply, hi]
  have hsub_eq :
      ((beamRankOneMatrix w).submatrix (fun _ : Fin 1 ↦ i) (fun _ : Fin 1 ↦ i)).rank = 1 := by
    rw [Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin]
  omega

/-- A rank-one outer product matrix `beamRankOneMatrix w` has rank `1` if and only if the
beamforming vector `w` is non-zero. -/
theorem rank_beamRankOneMatrix_eq_one_iff {N : ℕ} (w : Fin N → ℂ) :
    (beamRankOneMatrix w).rank = 1 ↔ w ≠ 0 := by
  refine ⟨fun h hw ↦ ?_, rank_beamRankOneMatrix_of_ne_zero⟩
  subst hw
  simp [beamRankOneMatrix_zero] at h

/-- When $\mathbf{W}_k = \mathbf{w}_k \mathbf{w}_k^H$ is formed from non-zero beamforming vectors
$\mathbf{w}_k \neq 0$ for all $k$ and satisfies `IsISSCFeasibleSDR`, the tuple satisfies the full
rank-one constrained ISSC feasibility predicate `IsISSCFeasible`. -/
theorem isISSCFeasible_beamRankOneMatrix_of_isISSCFeasibleSDR {N K L G : ℕ}
    {h : Fin K → Fin N → ℂ} {Q : ℝ}
    {w_bleu p_bleu : Fin K → Fin G → ℝ} {ς F P_t : ℝ} {R_d : Matrix (Fin N) (Fin N) ℂ}
    {ξ σ_c_sq : ℝ} {w : Fin K → Fin N → ℂ}
    {R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ} {ρ : Fin K → ℝ}
    (hSDR : IsISSCFeasibleSDR h Q w_bleu p_bleu ς F P_t R_d ξ σ_c_sq
      (fun k ↦ beamRankOneMatrix (w k)) R_mat ρ)
    (hw : ∀ k : Fin K, w k ≠ 0) :
    IsISSCFeasible h Q w_bleu p_bleu ς F P_t R_d ξ σ_c_sq
      (fun k ↦ beamRankOneMatrix (w k)) R_mat ρ :=
  ⟨hSDR, fun k ↦ rank_beamRankOneMatrix_of_ne_zero (hw k)⟩

/-- **BLEU Quality Guarantee for SDR-Feasible Solutions**:
Any tuple `(W_mat, R_mat, ρ)` satisfying `IsISSCFeasibleSDR` guarantees $\mathrm{BLEU}_k \geq Q$
for every cellular user $k$ whenever $Q > 0$ and
$1 - \ln Q + \sum_{g=1}^G w_{g,k} \ln p_{g,k} > 0$. -/
theorem bleuScore_ge_of_isISSCFeasibleSDR {N K L G : ℕ} {h : Fin K → Fin N → ℂ} {Q : ℝ}
    {w p : Fin K → Fin G → ℝ} {ς F P_t : ℝ} {R_d : Matrix (Fin N) (Fin N) ℂ}
    {ξ σ_c_sq : ℝ} {W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ}
    {R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ} {ρ : Fin K → ℝ}
    (hFeas : IsISSCFeasibleSDR h Q w p ς F P_t R_d ξ σ_c_sq W_mat R_mat ρ)
    (hQ : 0 < Q) (k : Fin K)
    (hdenom : 0 < 1 - Real.log Q + ∑ g : Fin G, w k g * Real.log (p k g)) :
    Q ≤ bleuScore (ρ k) (w k) (p k) := by
  have hLB_le : extractionRatioLowerBound Q (w k) (p k) ≤ ρ k := (hFeas.1 k).1
  have hLB_pos : 0 < extractionRatioLowerBound Q (w k) (p k) := by
    rw [extractionRatioLowerBound_def]
    exact one_div_pos.mpr hdenom
  exact (bleuScore_ge_iff_extractionRatioLowerBound_le
    (hLB_pos.trans_le hLB_le) hQ hdenom).mpr hLB_le

end ProblemFormulation

/-! ### Section III-B: Auxiliary Slack Reformulation and Taylor Minorization -/

section SlackAndTaylor

/-- Per-user auxiliary slack secrecy objective term
$S_k - \frac{1}{\rho_k}\log_2(1 + \lambda_k)$. -/
noncomputable def slackSecrecyTerm (S_k ρ_k lam_k : ℝ) : ℝ :=
  S_k - (1 / ρ_k) * Real.logb 2 (1 + lam_k)
lemma slackSecrecyTerm_def (S_k ρ_k lam_k : ℝ) :
    slackSecrecyTerm S_k ρ_k lam_k = S_k - (1 / ρ_k) * Real.logb 2 (1 + lam_k) := rfl
@[simp, grind =] lemma slackSecrecyTerm_zero_lambda (S_k ρ_k : ℝ) :
    slackSecrecyTerm S_k ρ_k 0 = S_k := by simp [slackSecrecyTerm_def]

/-- Sum auxiliary slack secrecy objective
$\sum_{k=1}^K (S_k - \frac{1}{\rho_k}\log_2(1 + \lambda_k))$. -/
noncomputable def slackSecrecyObjective {N K L : ℕ} (h : Fin K → Fin N → ℂ)
    (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) (σ_c_sq : ℝ)
    (ρ lam_aux : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, slackSecrecyTerm (userSemanticRate h W_mat R_mat σ_c_sq ρ k) (ρ k) (lam_aux k)
lemma slackSecrecyObjective_def {N K L : ℕ} (h : Fin K → Fin N → ℂ)
    (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) (σ_c_sq : ℝ)
    (ρ lam_aux : Fin K → ℝ) :
    slackSecrecyObjective h W_mat R_mat σ_c_sq ρ lam_aux =
      ∑ k : Fin K,
        slackSecrecyTerm (userSemanticRate h W_mat R_mat σ_c_sq ρ k) (ρ k) (lam_aux k) := rfl

/-- Auxiliary slack SNR upper-bound constraint $\Gamma_{l|k} \leq \lambda_k$ for all $k$ and $l$. -/
def SatisfiesSlackSNRBound {N K L : ℕ} (h_eav : Fin L → Fin N → ℂ)
    (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) (σ_r_sq : ℝ)
    (lam_aux : Fin K → ℝ) : Prop :=
  ∀ k : Fin K, ∀ l : Fin L, eavesdropperSNR h_eav W_mat R_mat σ_r_sq l k ≤ lam_aux k
lemma satisfiesSlackSNRBound_def {N K L : ℕ} (h_eav : Fin L → Fin N → ℂ)
    (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) (σ_r_sq : ℝ)
    (lam_aux : Fin K → ℝ) :
    SatisfiesSlackSNRBound h_eav W_mat R_mat σ_r_sq lam_aux =
      (∀ k : Fin K, ∀ l : Fin L, eavesdropperSNR h_eav W_mat R_mat σ_r_sq l k ≤ lam_aux k) := rfl
@[simp, grind =] lemma satisfiesSlackSNRBound_iff {N K L : ℕ} (h_eav : Fin L → Fin N → ℂ)
    (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) (σ_r_sq : ℝ)
    (lam_aux : Fin K → ℝ) :
    SatisfiesSlackSNRBound h_eav W_mat R_mat σ_r_sq lam_aux ↔
      ∀ k : Fin K, ∀ l : Fin L, eavesdropperSNR h_eav W_mat R_mat σ_r_sq l k ≤ lam_aux k := .rfl

/-- Under `SatisfiesSlackSNRBound`, $\rho_k > 0$, and nonnegative eavesdropper SNRs, the auxiliary
slack term $S_k - \frac{1}{\rho_k}\log_2(1 + \lambda_k)$ is at most
$S_k - \max_{l \in \mathcal{L}} S_{l|k}$. -/
theorem slackSecrecyTerm_le_sub_sup' {N K L : ℕ} [NeZero L] (h : Fin K → Fin N → ℂ)
    (h_eav : Fin L → Fin N → ℂ)
    (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) (σ_c_sq σ_r_sq : ℝ)
    {ρ lam_aux : Fin K → ℝ}
    (hlam : SatisfiesSlackSNRBound h_eav W_mat R_mat σ_r_sq lam_aux)
    {k : Fin K} (hρ : 0 < ρ k)
    (hΓ : ∀ l : Fin L, 0 ≤ eavesdropperSNR h_eav W_mat R_mat σ_r_sq l k) :
    slackSecrecyTerm (userSemanticRate h W_mat R_mat σ_c_sq ρ k) (ρ k) (lam_aux k) ≤
      userSemanticRate h W_mat R_mat σ_c_sq ρ k -
        Finset.univ.sup' Finset.univ_nonempty
          (userEavesdropperRate h_eav W_mat R_mat σ_r_sq ρ k) := by
  rw [slackSecrecyTerm_def]
  refine sub_le_sub_left ?_ _
  rw [Finset.sup'_le_iff]
  intro l _
  rw [userEavesdropperRate_def, eavesdropperSemanticRate_def, semanticRate_def]
  have h1 : 0 < 1 + eavesdropperSNR h_eav W_mat R_mat σ_r_sq l k := by linarith [hΓ l]
  have h2 : 1 + eavesdropperSNR h_eav W_mat R_mat σ_r_sq l k ≤ 1 + lam_aux k := by
    linarith [hlam k l]
  exact mul_le_mul_of_nonneg_left
    (Real.logb_le_logb_of_le (by norm_num) h1 h2) (one_div_nonneg.mpr hρ.le)

/-- Under `SatisfiesSlackSNRBound`, $\rho_k > 0$, and nonnegative eavesdropper SNRs, the auxiliary
slack term $S_k - \frac{1}{\rho_k}\log_2(1 + \lambda_k)$ is a lower bound on the worst-case
semantic secrecy rate $\mathrm{SSR}_k$ (`\label{eq27}`–`\label{eq29}`). -/
theorem slackSecrecyTerm_le_userWorstCaseSSR {N K L : ℕ} [NeZero L] (h : Fin K → Fin N → ℂ)
    (h_eav : Fin L → Fin N → ℂ)
    (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) (σ_c_sq σ_r_sq : ℝ)
    {ρ lam_aux : Fin K → ℝ}
    (hlam : SatisfiesSlackSNRBound h_eav W_mat R_mat σ_r_sq lam_aux)
    {k : Fin K} (hρ : 0 < ρ k)
    (hΓ : ∀ l : Fin L, 0 ≤ eavesdropperSNR h_eav W_mat R_mat σ_r_sq l k) :
    slackSecrecyTerm (userSemanticRate h W_mat R_mat σ_c_sq ρ k) (ρ k) (lam_aux k) ≤
      userWorstCaseSSR h h_eav W_mat R_mat σ_c_sq σ_r_sq ρ k := by
  rw [userWorstCaseSSR_eq_max_sub_sup']
  exact (slackSecrecyTerm_le_sub_sup' h h_eav W_mat R_mat σ_c_sq σ_r_sq hlam hρ hΓ).trans
    (le_max_right 0 _)

/-- Under `SatisfiesSlackSNRBound`, positive extraction ratios, and nonnegative eavesdropper SNRs,
the auxiliary slack objective is a global lower bound on the sum semantic secrecy
rate. -/
theorem slackSecrecyObjective_le_sumSemanticSecrecyRate {N K L : ℕ} [NeZero L]
    (h : Fin K → Fin N → ℂ) (h_eav : Fin L → Fin N → ℂ)
    (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) (σ_c_sq σ_r_sq : ℝ)
    {ρ lam_aux : Fin K → ℝ}
    (hlam : SatisfiesSlackSNRBound h_eav W_mat R_mat σ_r_sq lam_aux)
    (hρ : ∀ k : Fin K, 0 < ρ k)
    (hΓ : ∀ k : Fin K, ∀ l : Fin L, 0 ≤ eavesdropperSNR h_eav W_mat R_mat σ_r_sq l k) :
    slackSecrecyObjective h W_mat R_mat σ_c_sq ρ lam_aux ≤
      sumSemanticSecrecyRate h h_eav W_mat R_mat σ_c_sq σ_r_sq ρ := by
  rw [slackSecrecyObjective_def, sumSemanticSecrecyRate_def]
  exact Finset.sum_le_sum fun k _ ↦
    slackSecrecyTerm_le_userWorstCaseSSR h h_eav W_mat R_mat σ_c_sq σ_r_sq hlam (hρ k) (hΓ k)

/-- **Tightness of the Auxiliary Slack Reformulation (`\label{eq27}`–`\label{eq29}`)**:
When $\lambda_k = \max_{l \in \mathcal{L}} \Gamma_{l|k}$, the auxiliary slack secrecy term equals
$S_k - \max_{l \in \mathcal{L}} S_{l|k}$. -/
theorem slackSecrecyTerm_eq_sub_sup'_of_eq_sup' {N K L : ℕ} [NeZero L] (h : Fin K → Fin N → ℂ)
    (h_eav : Fin L → Fin N → ℂ)
    (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) (σ_c_sq σ_r_sq : ℝ)
    {ρ lam_aux : Fin K → ℝ} {k : Fin K} (hρ : 0 < ρ k)
    (hΓ : ∀ l : Fin L, 0 ≤ eavesdropperSNR h_eav W_mat R_mat σ_r_sq l k)
    (hlam_eq : lam_aux k =
      Finset.univ.sup' Finset.univ_nonempty
        (fun l ↦ eavesdropperSNR h_eav W_mat R_mat σ_r_sq l k)) :
    slackSecrecyTerm (userSemanticRate h W_mat R_mat σ_c_sq ρ k) (ρ k) (lam_aux k) =
      userSemanticRate h W_mat R_mat σ_c_sq ρ k -
        Finset.univ.sup' Finset.univ_nonempty
          (userEavesdropperRate h_eav W_mat R_mat σ_r_sq ρ k) := by
  rw [slackSecrecyTerm_def]
  congr 1
  apply le_antisymm
  · obtain ⟨l₀, hl₀, hsup⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun l ↦ eavesdropperSNR h_eav W_mat R_mat σ_r_sq l k)
    have h_l₀ :
        (1 / ρ k) * Real.logb 2 (1 + lam_aux k) =
          userEavesdropperRate h_eav W_mat R_mat σ_r_sq ρ k l₀ := by
      rw [hlam_eq, hsup, userEavesdropperRate_def, eavesdropperSemanticRate_def, semanticRate_def]
    rw [h_l₀]
    exact Finset.le_sup' (userEavesdropperRate h_eav W_mat R_mat σ_r_sq ρ k) hl₀
  · rw [Finset.sup'_le_iff]
    intro l hl
    rw [userEavesdropperRate_def, eavesdropperSemanticRate_def, semanticRate_def]
    have hle : eavesdropperSNR h_eav W_mat R_mat σ_r_sq l k ≤ lam_aux k := by
      rw [hlam_eq]
      exact Finset.le_sup' (fun l' ↦ eavesdropperSNR h_eav W_mat R_mat σ_r_sq l' k) hl
    exact mul_le_mul_of_nonneg_left
      (Real.logb_le_logb_of_le (by norm_num) (by linarith [hΓ l]) (by linarith))
      (one_div_nonneg.mpr hρ.le)

/-- **Exact Equivalence of the Slack Reformulation in the Nonnegative-Secrecy Regime**: When
$\lambda_k = \max_{l \in \mathcal{L}} \Gamma_{l|k}$ and
$\Gamma_{l|k} \leq \gamma_k$ for all $k, l$, the slack objective coincides identically with
`sumSemanticSecrecyRate`. -/
theorem slackSecrecyObjective_eq_sumSemanticSecrecyRate_of_eq_sup' {N K L : ℕ} [NeZero L]
    (h : Fin K → Fin N → ℂ) (h_eav : Fin L → Fin N → ℂ)
    (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) (σ_c_sq σ_r_sq : ℝ)
    {ρ lam_aux : Fin K → ℝ} (hρ : ∀ k : Fin K, 0 < ρ k)
    (hΓ : ∀ k : Fin K, ∀ l : Fin L, 0 ≤ eavesdropperSNR h_eav W_mat R_mat σ_r_sq l k)
    (hsec : ∀ k : Fin K, ∀ l : Fin L,
      eavesdropperSNR h_eav W_mat R_mat σ_r_sq l k ≤ cuSINR h W_mat R_mat σ_c_sq k)
    (hlam_eq : ∀ k : Fin K, lam_aux k =
      Finset.univ.sup' Finset.univ_nonempty
        (fun l ↦ eavesdropperSNR h_eav W_mat R_mat σ_r_sq l k)) :
    slackSecrecyObjective h W_mat R_mat σ_c_sq ρ lam_aux =
      sumSemanticSecrecyRate h h_eav W_mat R_mat σ_c_sq σ_r_sq ρ := by
  rw [slackSecrecyObjective_def, sumSemanticSecrecyRate_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [userWorstCaseSSR_eq_max_sub_sup',
    slackSecrecyTerm_eq_sub_sup'_of_eq_sup' h h_eav W_mat R_mat σ_c_sq σ_r_sq (hρ k) (hΓ k)
      (hlam_eq k)]
  have hnonneg :
      0 ≤ userSemanticRate h W_mat R_mat σ_c_sq ρ k -
        Finset.univ.sup' Finset.univ_nonempty
          (userEavesdropperRate h_eav W_mat R_mat σ_r_sq ρ k) := by
    rw [sub_nonneg, Finset.sup'_le_iff]
    intro l _
    rw [userSemanticRate_def, userEavesdropperRate_def, eavesdropperSemanticRate_def,
      semanticRate_def, semanticRate_def]
    exact mul_le_mul_of_nonneg_left
      (Real.logb_le_logb_of_le (by norm_num) (by linarith [hΓ k l]) (by linarith [hsec k l]))
      (one_div_nonneg.mpr (hρ k).le)
  exact (max_eq_right hnonneg).symm

/-- **Difference-of-Logarithms Decomposition of Semantic Rate**:
For positive semidefinite beamforming matrices and $\sigma_c^2 > 0$,
$S_k = \frac{1}{\rho_k}(\log_2(A_k) - \log_2(B_k))$. -/
theorem userSemanticRate_eq_sub_logb {N K L : ℕ} (h : Fin K → Fin N → ℂ)
    {W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ}
    {R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ} {σ_c_sq : ℝ}
    (hW : ∀ k', (W_mat k').PosSemidef) (hR : ∀ l, (R_mat l).PosSemidef)
    (hσ : 0 < σ_c_sq) (ρ : Fin K → ℝ) (k : Fin K) :
    userSemanticRate h W_mat R_mat σ_c_sq ρ k =
      (1 / ρ k) * (Real.logb 2 (cuTotalPower h W_mat R_mat σ_c_sq k) -
        Real.logb 2 (cuInterferencePlusNoise h W_mat R_mat σ_c_sq k)) := by
  have hA : cuTotalPower h W_mat R_mat σ_c_sq k ≠ 0 :=
    (cuTotalPower_pos h hW hR hσ k).ne'
  have hB : cuInterferencePlusNoise h W_mat R_mat σ_c_sq k ≠ 0 :=
    (cuInterferencePlusNoise_pos h hW hR hσ k).ne'
  rw [userSemanticRate_def, semanticRate_def, one_add_cuSINR_eq_div h hW hR hσ k,
    Real.logb_div hA hB]

/-- First-order Taylor tangent affine upper bound
$\log_2(x_0) + \frac{1}{x_0 \ln 2}(x - x_0)$ for $\log_2(x)$ expanded at $x_0$. -/
noncomputable def taylorLogbUpper (x₀ x : ℝ) : ℝ :=
  Real.logb 2 x₀ + (1 / (x₀ * Real.log 2)) * (x - x₀)
lemma taylorLogbUpper_def (x₀ x : ℝ) :
    taylorLogbUpper x₀ x = Real.logb 2 x₀ + (1 / (x₀ * Real.log 2)) * (x - x₀) := rfl

/-- At the expansion point $x = x_0$, `taylorLogbUpper x₀ x₀` equals $\log_2(x_0)$. -/
@[simp, grind =] theorem taylorLogbUpper_self (x₀ : ℝ) :
    taylorLogbUpper x₀ x₀ = Real.logb 2 x₀ := by
  simp [taylorLogbUpper_def]

/-- **First-Order Taylor Global Upper Bound for $\log_2$**:
For all $x_0 > 0$ and $x > 0$,
$\log_2(x) \leq \log_2(x_0) + \frac{1}{x_0 \ln 2}(x - x_0)$. -/
theorem logb_le_taylorLogbUpper {x₀ x : ℝ} (hx₀ : 0 < x₀) (hx : 0 < x) :
    Real.logb 2 x ≤ taylorLogbUpper x₀ x := by
  rw [taylorLogbUpper_def, Real.logb, Real.logb]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hdiv : Real.log (x / x₀) ≤ x / x₀ - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hx hx₀)
  rw [Real.log_div hx.ne' hx₀.ne', div_sub_one hx₀.ne'] at hdiv
  have hle : Real.log x ≤ Real.log x₀ + (x - x₀) / x₀ := by linarith
  calc Real.log x / Real.log 2
      ≤ (Real.log x₀ + (x - x₀) / x₀) / Real.log 2 :=
        div_le_div_of_nonneg_right hle hlog2.le
    _ = Real.log x₀ / Real.log 2 + (1 / (x₀ * Real.log 2)) * (x - x₀) := by ring

/-- First-order Taylor lower-bound surrogate
$\tilde{S}_k = \frac{1}{\rho_k}(\log_2(A_k) - \log_2(B_k^i) - \frac{1}{B_k^i \ln 2}(B_k - B_k^i))$
for the semantic rate $S_k$ around the $i$-th iterate interference-plus-noise power $B_k^i$. -/
noncomputable def surrogateSemanticRate (ρ_k A_k B_k B_k_iter : ℝ) : ℝ :=
  (1 / ρ_k) *
    (Real.logb 2 A_k - Real.logb 2 B_k_iter - (1 / (B_k_iter * Real.log 2)) * (B_k - B_k_iter))
lemma surrogateSemanticRate_def (ρ_k A_k B_k B_k_iter : ℝ) :
    surrogateSemanticRate ρ_k A_k B_k B_k_iter =
      (1 / ρ_k) *
        (Real.logb 2 A_k - Real.logb 2 B_k_iter -
          (1 / (B_k_iter * Real.log 2)) * (B_k - B_k_iter)) := rfl

/-- Expression of `surrogateSemanticRate` in terms of `taylorLogbUpper`. -/
theorem surrogateSemanticRate_eq_sub_taylorLogbUpper (ρ_k A_k B_k B_k_iter : ℝ) :
    surrogateSemanticRate ρ_k A_k B_k B_k_iter =
      (1 / ρ_k) * (Real.logb 2 A_k - taylorLogbUpper B_k_iter B_k) := by
  rw [surrogateSemanticRate_def, taylorLogbUpper_def]
  ring

/-- When $B_k^i = B_k$, `surrogateSemanticRate` equals
$\frac{1}{\rho_k}(\log_2 A_k - \log_2 B_k)$. -/
@[simp, grind =] lemma surrogateSemanticRate_self_right (ρ_k A_k B_k : ℝ) :
    surrogateSemanticRate ρ_k A_k B_k B_k =
      (1 / ρ_k) * (Real.logb 2 A_k - Real.logb 2 B_k) := by
  simp [surrogateSemanticRate_eq_sub_taylorLogbUpper]

/-- For $\rho_k > 0$, $B_k > 0$, and $B_k^i > 0$, `surrogateSemanticRate` is a lower bound on
$\frac{1}{\rho_k}(\log_2 A_k - \log_2 B_k)$. -/
theorem surrogateSemanticRate_le_sub_logb {ρ_k A_k B_k B_k_iter : ℝ}
    (hρ : 0 < ρ_k) (hB : 0 < B_k) (hB_iter : 0 < B_k_iter) :
    surrogateSemanticRate ρ_k A_k B_k B_k_iter ≤
      (1 / ρ_k) * (Real.logb 2 A_k - Real.logb 2 B_k) := by
  rw [surrogateSemanticRate_eq_sub_taylorLogbUpper]
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_left (logb_le_taylorLogbUpper hB_iter hB) _)
    (one_div_nonneg.mpr hρ.le)

/-- **Taylor Minorization of Semantic Rate**:
For positive semidefinite beamforming matrices, $\sigma_c^2 > 0$, $\rho_k > 0$, and $B_k^i > 0$,
the linearized surrogate rate `surrogateSemanticRate` is a global lower bound on the true user
semantic rate `userSemanticRate`. -/
theorem surrogateSemanticRate_le_semanticRate {N K L : ℕ} (h : Fin K → Fin N → ℂ)
    {W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ}
    {R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ} {σ_c_sq B_k_iter : ℝ} {ρ : Fin K → ℝ}
    (hW : ∀ k', (W_mat k').PosSemidef) (hR : ∀ l, (R_mat l).PosSemidef)
    (hσ : 0 < σ_c_sq) {k : Fin K} (hρ : 0 < ρ k) (hB_iter : 0 < B_k_iter) :
    surrogateSemanticRate (ρ k) (cuTotalPower h W_mat R_mat σ_c_sq k)
        (cuInterferencePlusNoise h W_mat R_mat σ_c_sq k) B_k_iter ≤
      userSemanticRate h W_mat R_mat σ_c_sq ρ k := by
  rw [userSemanticRate_eq_sub_logb h hW hR hσ ρ k]
  exact surrogateSemanticRate_le_sub_logb hρ (cuInterferencePlusNoise_pos h hW hR hσ k) hB_iter

/-- **Tangent Tightness of Semantic Rate Surrogate**:
When $B_k^i = B_k$, `surrogateSemanticRate` coincides with `userSemanticRate`. -/
theorem surrogateSemanticRate_self {N K L : ℕ} (h : Fin K → Fin N → ℂ)
    {W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ}
    {R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ} {σ_c_sq : ℝ}
    (hW : ∀ k', (W_mat k').PosSemidef) (hR : ∀ l, (R_mat l).PosSemidef)
    (hσ : 0 < σ_c_sq) (ρ : Fin K → ℝ) (k : Fin K) :
    surrogateSemanticRate (ρ k) (cuTotalPower h W_mat R_mat σ_c_sq k)
        (cuInterferencePlusNoise h W_mat R_mat σ_c_sq k)
        (cuInterferencePlusNoise h W_mat R_mat σ_c_sq k) =
      userSemanticRate h W_mat R_mat σ_c_sq ρ k := by
  rw [surrogateSemanticRate_self_right, userSemanticRate_eq_sub_logb h hW hR hσ ρ k]

/-- Convex-combination identity for `cuTotalPower`. -/
theorem cuTotalPower_convex_comb {N K L : ℕ} (h : Fin K → Fin N → ℂ)
    (W₁ W₂ : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R₁ R₂ : Fin L → Matrix (Fin N) (Fin N) ℂ) (σ_c_sq : ℝ) (k : Fin K)
    {a b : ℝ} (hab : a + b = 1) :
    cuTotalPower h (a • W₁ + b • W₂) (a • R₁ + b • R₂) σ_c_sq k =
      a * cuTotalPower h W₁ R₁ σ_c_sq k + b * cuTotalPower h W₂ R₂ σ_c_sq k := by
  have hσ : σ_c_sq = a * σ_c_sq + b * σ_c_sq := by rw [← add_mul, hab, one_mul]
  simp only [cuTotalPower_def, Pi.add_apply, Pi.smul_apply, channelQuadPower_add,
    channelQuadPower_smul, Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith

/-- Convex-combination identity for `cuInterferencePlusNoise`. -/
theorem cuInterferencePlusNoise_convex_comb {N K L : ℕ} (h : Fin K → Fin N → ℂ)
    (W₁ W₂ : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R₁ R₂ : Fin L → Matrix (Fin N) (Fin N) ℂ) (σ_c_sq : ℝ) (k : Fin K)
    {a b : ℝ} (hab : a + b = 1) :
    cuInterferencePlusNoise h (a • W₁ + b • W₂) (a • R₁ + b • R₂) σ_c_sq k =
      a * cuInterferencePlusNoise h W₁ R₁ σ_c_sq k +
        b * cuInterferencePlusNoise h W₂ R₂ σ_c_sq k := by
  have hσ : σ_c_sq = a * σ_c_sq + b * σ_c_sq := by rw [← add_mul, hab, one_mul]
  simp only [cuInterferencePlusNoise_def, Pi.add_apply, Pi.smul_apply, channelQuadPower_add,
    channelQuadPower_smul, Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith

/-- Pointwise concavity inequality for `surrogateSemanticRate` in `(A, B)`. -/
theorem concave_surrogateSemanticRate_of_comb
    {ρ_k A₁ A₂ B₁ B₂ B_iter a b : ℝ}
    (hρ : 0 < ρ_k) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * surrogateSemanticRate ρ_k A₁ B₁ B_iter +
        b * surrogateSemanticRate ρ_k A₂ B₂ B_iter ≤
      surrogateSemanticRate ρ_k (a * A₁ + b * A₂) (a * B₁ + b * B₂) B_iter := by
  have hconc_log := strictConcaveOn_log_Ioi.concaveOn.2 hA₁ hA₂ ha hb hab
  simp only [smul_eq_mul] at hconc_log
  have hconc_logb :
      a * Real.logb 2 A₁ + b * Real.logb 2 A₂ ≤ Real.logb 2 (a * A₁ + b * A₂) := by
    simp only [Real.logb]
    calc a * (Real.log A₁ / Real.log 2) + b * (Real.log A₂ / Real.log 2)
        = (a * Real.log A₁ + b * Real.log A₂) / Real.log 2 := by ring
      _ ≤ Real.log (a * A₁ + b * A₂) / Real.log 2 :=
          div_le_div_of_nonneg_right hconc_log (Real.log_pos one_lt_two).le
  have htaylor_aff :
      taylorLogbUpper B_iter (a * B₁ + b * B₂) =
        a * taylorLogbUpper B_iter B₁ + b * taylorLogbUpper B_iter B₂ := by
    simp only [taylorLogbUpper_def]
    calc Real.logb 2 B_iter + 1 / (B_iter * Real.log 2) * (a * B₁ + b * B₂ - B_iter)
        = (a + b) * Real.logb 2 B_iter +
            1 / (B_iter * Real.log 2) * (a * B₁ + b * B₂ - (a + b) * B_iter) := by
          rw [hab, one_mul, one_mul]
      _ = a * (Real.logb 2 B_iter + 1 / (B_iter * Real.log 2) * (B₁ - B_iter)) +
            b * (Real.logb 2 B_iter + 1 / (B_iter * Real.log 2) * (B₂ - B_iter)) := by ring
  simp only [surrogateSemanticRate_eq_sub_taylorLogbUpper]
  calc a * (1 / ρ_k * (Real.logb 2 A₁ - taylorLogbUpper B_iter B₁)) +
        b * (1 / ρ_k * (Real.logb 2 A₂ - taylorLogbUpper B_iter B₂))
      = (1 / ρ_k) *
          (a * (Real.logb 2 A₁ - taylorLogbUpper B_iter B₁) +
            b * (Real.logb 2 A₂ - taylorLogbUpper B_iter B₂)) := by ring
    _ ≤ (1 / ρ_k) *
          (Real.logb 2 (a * A₁ + b * A₂) - taylorLogbUpper B_iter (a * B₁ + b * B₂)) :=
        mul_le_mul_of_nonneg_left (by linarith) (one_div_nonneg.mpr hρ.le)

/-- **Concavity of the Taylor Semantic-Rate Surrogate**:
For fixed $\rho_k > 0$, $\sigma_c^2 > 0$, and expansion point $B_k^i$, the surrogate semantic rate
$\tilde{S}_k(\mathbf{W}, \mathbf{R})$ is concave in $(\mathbf{W}, \mathbf{R})$ on the cone of
positive semidefinite beamforming tuples. -/
theorem concaveOn_surrogateSemanticRate {N K L : ℕ} (h : Fin K → Fin N → ℂ)
    {σ_c_sq ρ_k : ℝ} (B_k_iter : ℝ) (k : Fin K) (hσ : 0 < σ_c_sq) (hρ : 0 < ρ_k) :
    ConcaveOn ℝ
      {p : (Fin K → Matrix (Fin N) (Fin N) ℂ) × (Fin L → Matrix (Fin N) (Fin N) ℂ) |
        (∀ k', (p.1 k').PosSemidef) ∧ (∀ l, (p.2 l).PosSemidef)}
      (fun p ↦ surrogateSemanticRate ρ_k (cuTotalPower h p.1 p.2 σ_c_sq k)
        (cuInterferencePlusNoise h p.1 p.2 σ_c_sq k) B_k_iter) := by
  have hS : Convex ℝ
      {p : (Fin K → Matrix (Fin N) (Fin N) ℂ) × (Fin L → Matrix (Fin N) (Fin N) ℂ) |
        (∀ k', (p.1 k').PosSemidef) ∧ (∀ l, (p.2 l).PosSemidef)} := by
    intro ⟨W₁, R₁⟩ h₁ ⟨W₂, R₂⟩ h₂ a b ha hb _
    exact ⟨fun k' ↦ ((h₁.1 k').smul ha).add ((h₂.1 k').smul hb),
      fun l ↦ ((h₁.2 l).smul ha).add ((h₂.2 l).smul hb)⟩
  refine ⟨hS, fun ⟨W₁, R₁⟩ h₁ ⟨W₂, R₂⟩ h₂ a b ha hb hab ↦ ?_⟩
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  rw [cuTotalPower_convex_comb h W₁ W₂ R₁ R₂ σ_c_sq k hab,
    cuInterferencePlusNoise_convex_comb h W₁ W₂ R₁ R₂ σ_c_sq k hab]
  exact concave_surrogateSemanticRate_of_comb hρ
    (cuTotalPower_pos h h₁.1 h₁.2 hσ k) (cuTotalPower_pos h h₂.1 h₂.2 hσ k) ha hb hab

/-- First-order Taylor lower-bound surrogate
$-\frac{1}{\rho_k}(\log_2(C_k^i) + \frac{1}{C_k^i \ln 2}(C_k - C_k^i))$ for the negative
eavesdropper logarithmic term $-\frac{1}{\rho_k}\log_2(C_k)$ with $C_k = 1 + \lambda_k$ and
$C_k^i = 1 + \lambda_k^i$. -/
noncomputable def surrogateNegEavesdropperLog (ρ_k C_k C_k_iter : ℝ) : ℝ :=
  -(1 / ρ_k) * (Real.logb 2 C_k_iter + (1 / (C_k_iter * Real.log 2)) * (C_k - C_k_iter))
lemma surrogateNegEavesdropperLog_def (ρ_k C_k C_k_iter : ℝ) :
    surrogateNegEavesdropperLog ρ_k C_k C_k_iter =
      -(1 / ρ_k) *
        (Real.logb 2 C_k_iter + (1 / (C_k_iter * Real.log 2)) * (C_k - C_k_iter)) := rfl

/-- Expression of `surrogateNegEavesdropperLog` in terms of `taylorLogbUpper`. -/
theorem surrogateNegEavesdropperLog_eq_neg_mul_taylorLogbUpper (ρ_k C_k C_k_iter : ℝ) :
    surrogateNegEavesdropperLog ρ_k C_k C_k_iter =
      -(1 / ρ_k) * taylorLogbUpper C_k_iter C_k := rfl

/-- **Tangent Tightness of Negative Eavesdropper Log Surrogate**:
When $C_k^i = C_k$, `surrogateNegEavesdropperLog` equals $-\frac{1}{\rho_k}\log_2(C_k)$. -/
@[simp, grind =] theorem surrogateNegEavesdropperLog_self (ρ_k C_k : ℝ) :
    surrogateNegEavesdropperLog ρ_k C_k C_k = -(1 / ρ_k) * Real.logb 2 C_k := by
  simp [surrogateNegEavesdropperLog_eq_neg_mul_taylorLogbUpper]

/-- **Taylor Minorization of Negative Eavesdropper Log Term**:
For $\rho_k > 0$, $C_k > 0$, and $C_k^i > 0$,
`surrogateNegEavesdropperLog ρ_k C_k C_k_iter ≤ -(1 / ρ_k) * Real.logb 2 C_k`. -/
theorem surrogateNegEavesdropperLog_le {ρ_k C_k C_k_iter : ℝ}
    (hρ : 0 < ρ_k) (hC : 0 < C_k) (hC_iter : 0 < C_k_iter) :
    surrogateNegEavesdropperLog ρ_k C_k C_k_iter ≤ -(1 / ρ_k) * Real.logb 2 C_k := by
  rw [surrogateNegEavesdropperLog_eq_neg_mul_taylorLogbUpper, neg_mul, neg_mul, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left (logb_le_taylorLogbUpper hC_iter hC) (one_div_nonneg.mpr hρ.le)

/-- Objective function of the Taylor-linearized SDR optimization problem,
summing the first-order Taylor minorants of $S_k$ and $-\frac{1}{\rho_k}\log_2(1 + \lambda_k)$
around the $i$-th iterate values `B_iter` and `C_iter`. -/
noncomputable def surrogateSDRObjective {N K L : ℕ} (h : Fin K → Fin N → ℂ)
    (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) (σ_c_sq : ℝ)
    (B_iter C_iter : Fin K → ℝ) (ρ lam_aux : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K,
    (surrogateSemanticRate (ρ k) (cuTotalPower h W_mat R_mat σ_c_sq k)
        (cuInterferencePlusNoise h W_mat R_mat σ_c_sq k) (B_iter k) +
      surrogateNegEavesdropperLog (ρ k) (1 + lam_aux k) (C_iter k))
lemma surrogateSDRObjective_def {N K L : ℕ} (h : Fin K → Fin N → ℂ)
    (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) (σ_c_sq : ℝ)
    (B_iter C_iter : Fin K → ℝ) (ρ lam_aux : Fin K → ℝ) :
    surrogateSDRObjective h W_mat R_mat σ_c_sq B_iter C_iter ρ lam_aux =
      ∑ k : Fin K,
        (surrogateSemanticRate (ρ k) (cuTotalPower h W_mat R_mat σ_c_sq k)
            (cuInterferencePlusNoise h W_mat R_mat σ_c_sq k) (B_iter k) +
          surrogateNegEavesdropperLog (ρ k) (1 + lam_aux k) (C_iter k)) := rfl

/-- Feasibility predicate for the Taylor-linearized surrogate SDR problem
(`\label{eq36b}`–`\label{eq36h}`). -/
def IsSurrogateSDRFeasible {N K L G : ℕ} (h : Fin K → Fin N → ℂ)
    (h_eav : Fin L → Fin N → ℂ) (Q : ℝ) (w p : Fin K → Fin G → ℝ)
    (ς F P_t : ℝ) (R_d : Matrix (Fin N) (Fin N) ℂ) (ξ σ_c_sq σ_r_sq : ℝ)
    (B_iter : Fin K → ℝ) (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) (ρ lam_aux : Fin K → ℝ) : Prop :=
  (∀ k : Fin K, extractionRatioLowerBound Q (w k) (p k) ≤ ρ k ∧ ρ k ≤ 1) ∧
  (∀ k : Fin K,
    ς ≤ surrogateSemanticRate (ρ k) (cuTotalPower h W_mat R_mat σ_c_sq k)
      (cuInterferencePlusNoise h W_mat R_mat σ_c_sq k) (B_iter k)) ∧
  SatisfiesSlackSNRBound h_eav W_mat R_mat σ_r_sq lam_aux ∧
  satisfiesPowerBudget F ρ W_mat R_mat P_t ∧
  satisfiesBeampatternMismatch R_d W_mat R_mat ξ ∧
  (∀ k : Fin K, (W_mat k).PosSemidef ∧ (W_mat k).IsHermitian) ∧
  (∀ l : Fin L, (R_mat l).PosSemidef ∧ (R_mat l).IsHermitian)

lemma isSurrogateSDRFeasible_def {N K L G : ℕ} (h : Fin K → Fin N → ℂ)
    (h_eav : Fin L → Fin N → ℂ) (Q : ℝ) (w p : Fin K → Fin G → ℝ)
    (ς F P_t : ℝ) (R_d : Matrix (Fin N) (Fin N) ℂ) (ξ σ_c_sq σ_r_sq : ℝ)
    (B_iter : Fin K → ℝ) (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) (ρ lam_aux : Fin K → ℝ) :
    IsSurrogateSDRFeasible h h_eav Q w p ς F P_t R_d ξ σ_c_sq σ_r_sq B_iter W_mat R_mat ρ lam_aux =
      ((∀ k : Fin K, extractionRatioLowerBound Q (w k) (p k) ≤ ρ k ∧ ρ k ≤ 1) ∧
      (∀ k : Fin K,
        ς ≤ surrogateSemanticRate (ρ k) (cuTotalPower h W_mat R_mat σ_c_sq k)
          (cuInterferencePlusNoise h W_mat R_mat σ_c_sq k) (B_iter k)) ∧
      SatisfiesSlackSNRBound h_eav W_mat R_mat σ_r_sq lam_aux ∧
      satisfiesPowerBudget F ρ W_mat R_mat P_t ∧
      satisfiesBeampatternMismatch R_d W_mat R_mat ξ ∧
      (∀ k : Fin K, (W_mat k).PosSemidef ∧ (W_mat k).IsHermitian) ∧
      (∀ l : Fin L, (R_mat l).PosSemidef ∧ (R_mat l).IsHermitian)) := rfl

@[simp, grind =] lemma isSurrogateSDRFeasible_iff {N K L G : ℕ} (h : Fin K → Fin N → ℂ)
    (h_eav : Fin L → Fin N → ℂ) (Q : ℝ) (w p : Fin K → Fin G → ℝ)
    (ς F P_t : ℝ) (R_d : Matrix (Fin N) (Fin N) ℂ) (ξ σ_c_sq σ_r_sq : ℝ)
    (B_iter : Fin K → ℝ) (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) (ρ lam_aux : Fin K → ℝ) :
    IsSurrogateSDRFeasible h h_eav Q w p ς F P_t R_d ξ σ_c_sq σ_r_sq B_iter W_mat R_mat ρ lam_aux ↔
      (∀ k : Fin K, extractionRatioLowerBound Q (w k) (p k) ≤ ρ k ∧ ρ k ≤ 1) ∧
      (∀ k : Fin K,
        ς ≤ surrogateSemanticRate (ρ k) (cuTotalPower h W_mat R_mat σ_c_sq k)
          (cuInterferencePlusNoise h W_mat R_mat σ_c_sq k) (B_iter k)) ∧
      SatisfiesSlackSNRBound h_eav W_mat R_mat σ_r_sq lam_aux ∧
      satisfiesPowerBudget F ρ W_mat R_mat P_t ∧
      satisfiesBeampatternMismatch R_d W_mat R_mat ξ ∧
      (∀ k : Fin K, (W_mat k).PosSemidef ∧ (W_mat k).IsHermitian) ∧
      (∀ l : Fin L, (R_mat l).PosSemidef ∧ (R_mat l).IsHermitian) := .rfl

/-- **Surrogate SDR Feasibility Implies True SDR Feasibility (`\label{eq36}` to `\label{eq26}`)**:
Every solution feasible for the Taylor surrogate SDR problem `\label{eq36}` satisfies the true SDR
constraints `IsISSCFeasibleSDR`. -/
theorem isISSCFeasibleSDR_of_isSurrogateSDRFeasible {N K L G : ℕ}
    {h : Fin K → Fin N → ℂ} {h_eav : Fin L → Fin N → ℂ} {Q : ℝ}
    {w p : Fin K → Fin G → ℝ} {ς F P_t : ℝ} {R_d : Matrix (Fin N) (Fin N) ℂ}
    {ξ σ_c_sq σ_r_sq : ℝ} {B_iter : Fin K → ℝ}
    {W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ}
    {R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ} {ρ lam_aux : Fin K → ℝ}
    (hFeas : IsSurrogateSDRFeasible h h_eav Q w p ς F P_t R_d ξ σ_c_sq σ_r_sq
      B_iter W_mat R_mat ρ lam_aux)
    (hσ_c : 0 < σ_c_sq) (hρ : ∀ k : Fin K, 0 < ρ k) (hB_iter : ∀ k : Fin K, 0 < B_iter k) :
    IsISSCFeasibleSDR h Q w p ς F P_t R_d ξ σ_c_sq W_mat R_mat ρ := by
  rcases hFeas with ⟨hρ_bounds, hQoS_surr, _, hPow, hBeam, hW, hR⟩
  refine ⟨hρ_bounds, fun k ↦ ?_, hPow, hBeam, hW, hR⟩
  exact (hQoS_surr k).trans
    (surrogateSemanticRate_le_semanticRate h (fun k' ↦ (hW k').1) (fun l ↦ (hR l).1)
      hσ_c (hρ k) (hB_iter k))

/-- **Global Lower-Bound Property of the Surrogate SDR Objective
(`\label{eq36a}` $\leq$ `\label{eq28}`)**:
For positive semidefinite beamforming matrices, $\sigma_c^2 > 0$, $\rho_k > 0$, $B_k^i > 0$,
$C_k^i > 0$, and $1 + \lambda_k > 0$, the Taylor surrogate objective `surrogateSDRObjective` is a
lower bound on `slackSecrecyObjective`. -/
theorem surrogateSDRObjective_le_slackSecrecyObjective {N K L : ℕ}
    (h : Fin K → Fin N → ℂ)
    {W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ}
    {R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ} {σ_c_sq : ℝ}
    {B_iter C_iter ρ lam_aux : Fin K → ℝ}
    (hW : ∀ k, (W_mat k).PosSemidef) (hR : ∀ l, (R_mat l).PosSemidef)
    (hσ_c : 0 < σ_c_sq) (hρ : ∀ k, 0 < ρ k)
    (hB_iter : ∀ k, 0 < B_iter k) (hC_iter : ∀ k, 0 < C_iter k)
    (hC : ∀ k, 0 < 1 + lam_aux k) :
    surrogateSDRObjective h W_mat R_mat σ_c_sq B_iter C_iter ρ lam_aux ≤
      slackSecrecyObjective h W_mat R_mat σ_c_sq ρ lam_aux := by
  rw [surrogateSDRObjective_def, slackSecrecyObjective_def]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [slackSecrecyTerm_def, sub_eq_add_neg, ← neg_mul]
  exact add_le_add
    (surrogateSemanticRate_le_semanticRate h hW hR hσ_c (hρ k) (hB_iter k))
    (surrogateNegEavesdropperLog_le (hρ k) (hC k) (hC_iter k))

/-- **Tangent Tightness of the Surrogate SDR Objective**:
At the current iterate $B_k^i = B_k$ and $C_k^i = 1 + \lambda_k$, `surrogateSDRObjective` coincides
with `slackSecrecyObjective`. -/
theorem surrogateSDRObjective_eq_slackSecrecyObjective_self {N K L : ℕ}
    (h : Fin K → Fin N → ℂ)
    {W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ}
    {R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ} {σ_c_sq : ℝ}
    (hW : ∀ k, (W_mat k).PosSemidef) (hR : ∀ l, (R_mat l).PosSemidef)
    (hσ_c : 0 < σ_c_sq) (ρ lam_aux : Fin K → ℝ) :
    surrogateSDRObjective h W_mat R_mat σ_c_sq
        (cuInterferencePlusNoise h W_mat R_mat σ_c_sq) (fun k ↦ 1 + lam_aux k) ρ lam_aux =
      slackSecrecyObjective h W_mat R_mat σ_c_sq ρ lam_aux := by
  rw [surrogateSDRObjective_def, slackSecrecyObjective_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [surrogateSemanticRate_self h hW hR hσ_c ρ k, surrogateNegEavesdropperLog_self,
    slackSecrecyTerm_def, sub_eq_add_neg, ← neg_mul]

end SlackAndTaylor

end Papers.arxiv_2401_17108
