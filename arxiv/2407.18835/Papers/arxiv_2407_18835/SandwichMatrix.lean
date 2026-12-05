module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Welz, Patrick Mair, Andreas Alfons,
   "Robust Estimation of Polychoric Correlation", arXiv:2407.18835 (v1),
   https://arxiv.org/abs/2407.18835, DOI: https://doi.org/10.1017/psy.2025.10066. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_18835.FisherInfo
public import Papers.arxiv_2407_18835.Consistency

import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Robust Loss Gradient, Hessian, and Sandwich Asymptotic Covariance

Formalizes the differential and matrix ingredients of the asymptotic normality theory for the
robust polychoric correlation estimator (`arXiv:2407.18835v1`): the cellwise weight factor
`polychoricCellWeight` (`f / p` on the MLE branch `f / p - 1 ≤ c` and `c + 1` on the linear
downweighted branch), the first-order Euclidean gradient `polychoricLossGrad` of `polychoricLoss`
and its vanishing at interior local minimizers, the closed-form matrices `polychoricQMatrix`
($Q_{xy}(\theta)$), `weightedPolychoricScore` ($w_{xy}(\theta)$), `polychoricWeightMatrix`
($W(\theta)$), `polychoricScoreCovMatrix` ($U(\theta) = W(\theta)\Omega(f)W(\theta)^\top$),
`polychoricLossHessian` ($M(\theta) = \nabla^2_\theta L_c(\theta, f)$), and `polychoricSandwichCov`
($\Sigma(\theta) = M(\theta)^{-1} U(\theta) M(\theta)^{-1}$), positive definiteness of $U(\theta)$
and $\Sigma(\theta)$, zero-contamination Fisher-efficiency collapse
$\Sigma(\theta) = I(\theta)^{-1}$, zero-cutoff ($c = 0$) knot failure at $\varepsilon = 0$, and
local branch constancy, Lipschitz regularity, and joint continuity around $(\theta_0, f)$.

## Main declarations

- `Papers.«arxiv-2407.18835».pearsonResidual_coe_ne_toEReal_iff`,
  `Papers.«arxiv-2407.18835».polychoricCellWeight`,
  `Papers.«arxiv-2407.18835».hasDerivAt_discrepancyFun_pearsonResidual_mul`.
- `Papers.«arxiv-2407.18835».polychoricLossGrad`,
  `Papers.«arxiv-2407.18835».hasFDerivAt_polychoricLoss`,
  `Papers.«arxiv-2407.18835».polychoricLossGrad_eq_zero_of_isMinOn`.
- `Papers.«arxiv-2407.18835».polychoricQMatrix`,
  `Papers.«arxiv-2407.18835».weightedPolychoricScore`,
  `Papers.«arxiv-2407.18835».polychoricWeightMatrix`,
  `Papers.«arxiv-2407.18835».polychoricScoreCovMatrix`,
  `Papers.«arxiv-2407.18835».covMatrix_map_weightedPolychoricScore`,
  `Papers.«arxiv-2407.18835».posDef_polychoricScoreCovMatrix_of_atMostOne_gt`,
  `Papers.«arxiv-2407.18835».polychoricLossHessian`,
  `Papers.«arxiv-2407.18835».hasFDerivAt_polychoricLossGrad`,
  `Papers.«arxiv-2407.18835».polychoricSandwichCov`,
  `Papers.«arxiv-2407.18835».posDef_polychoricSandwichCov`,
  `Papers.«arxiv-2407.18835».polychoricSandwichCov_self`,
  `Papers.«arxiv-2407.18835».pearsonResidual_contaminatedCellProb_zero_eps`.
- `Papers.«arxiv-2407.18835».exists_ball_branch_eq_of_ne_knot`,
  `Papers.«arxiv-2407.18835».exists_lipschitz_polychoricWeightMatrix`,
  `Papers.«arxiv-2407.18835».continuousAt_polychoricSandwichCov`.

## Source correspondence

Formalizes `robpolycor.tex` (`arXiv:2407.18835v1`) under standard
Lean axioms: Section 5.2.2 (`\subsubsection{Asymptotic analysis}`, lines 553–589) and Appendix A.1
(`\label{sec:asymptotics}`, `\subsection{Main theorem}`, lines 1041–1146, including
`\label{thm:main}` lines 1096–1129, zero-misspecification Fisher-efficiency reduction line 1134,
plug-in covariance continuity lines 1139–1143, and $c = 0$ knot failure at $\varepsilon = 0$ line
1145).
-/

public section

namespace Papers.arxiv_2407_18835

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability Topology
open scoped ENNReal Matrix NNReal RealInnerProductSpace

/-! ### 1. Knot-avoidance equivalence and cellwise weight factor -/

private lemma coe_ne_toEReal_iff {z : ℝ} {c : ℝ≥0∞} :
    (z : EReal) ≠ c.toEReal ↔ c = ⊤ ∨ z ≠ c.toReal := by
  by_cases hc : c = ⊤
  · subst hc; simp
  · obtain ⟨r, rfl⟩ : ∃ r : ℝ≥0, (r : ℝ≥0∞) = c := ⟨c.toNNReal, ENNReal.coe_toNNReal hc⟩
    simp only [hc, ENNReal.coe_toReal, false_or]
    exact not_iff_not.mpr EReal.coe_eq_coe_iff

/-- Avoiding the discrepancy knot `pearsonResidual f p = c` in `EReal` (`(pearsonResidual f p :
EReal) ≠ c.toEReal`, handling `c = 0` and negative Pearson residuals faithfully without
`ENNReal.ofReal` truncation) is equivalent to `c = ⊤ ∨ pearsonResidual f p ≠ c.toReal`. -/
@[simp] theorem pearsonResidual_coe_ne_toEReal_iff {f p : ℝ} {c : ℝ≥0∞} :
    (pearsonResidual f p : EReal) ≠ c.toEReal ↔ c = ⊤ ∨ pearsonResidual f p ≠ c.toReal :=
  coe_ne_toEReal_iff

private lemma ofReal_le_iff_le_toReal_sm {c : ℝ≥0∞} (hc : c ≠ ⊤) {z : ℝ} :
    ENNReal.ofReal z ≤ c ↔ z ≤ c.toReal := by
  conv_lhs => rw [← ENNReal.ofReal_toReal hc]
  exact ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg

private lemma lt_ofReal_iff_toReal_lt_sm {c : ℝ≥0∞} {z : ℝ} :
    c < ENNReal.ofReal z ↔ c ≠ ⊤ ∧ c.toReal < z := by
  by_cases hc : c = ⊤ <;> simp [hc, ← not_le, ofReal_le_iff_le_toReal_sm]

/-- Cellwise weight factor $w_c(f, p)$ multiplying $\nabla_\theta p_{xy}(\theta)$ in
$-\nabla_\theta L_c(\theta, f)$ and $\nabla^2_\theta p_{xy}(\theta)$ in $Q_{xy}(\theta)$, equal
to $f / p$ when $f / p - 1 \le c$ and $c + 1$ when $f / p - 1 > c$. -/
noncomputable def polychoricCellWeight (c : ℝ≥0∞) (f p : ℝ) : ℝ :=
  if ENNReal.ofReal (pearsonResidual f p) ≤ c then f / p else c.toReal + 1

theorem polychoricCellWeight_def (c : ℝ≥0∞) (f p : ℝ) :
    polychoricCellWeight c f p =
      if ENNReal.ofReal (pearsonResidual f p) ≤ c then f / p else c.toReal + 1 := by rfl

theorem polychoricCellWeight_of_le {c : ℝ≥0∞} {f p : ℝ}
    (h : ENNReal.ofReal (pearsonResidual f p) ≤ c) :
    polychoricCellWeight c f p = f / p := ite_eq_left_iff.mpr fun hn ↦ absurd h hn

theorem polychoricCellWeight_of_gt {c : ℝ≥0∞} {f p : ℝ}
    (h : c < ENNReal.ofReal (pearsonResidual f p)) :
    polychoricCellWeight c f p = c.toReal + 1 :=
  ite_eq_right_iff.mpr fun hn ↦ absurd h (not_lt_of_ge hn)

@[simp] theorem polychoricCellWeight_top (f p : ℝ) : polychoricCellWeight ⊤ f p = f / p := by
  simp [polychoricCellWeight]

@[simp] theorem polychoricCellWeight_zero_left (c : ℝ≥0∞) {p : ℝ} (hp : 0 < p) :
    polychoricCellWeight c 0 p = 0 := by
  have hpr : pearsonResidual 0 p = -1 := (pearsonResidual_eq_neg_one_iff hp).mpr rfl
  rw [polychoricCellWeight_of_le (by rw [hpr, ENNReal.ofReal_of_nonpos (by norm_num)]; simp),
    zero_div]

@[simp] theorem polychoricCellWeight_self (c : ℝ≥0∞) {p : ℝ} (hp : 0 < p) :
    polychoricCellWeight c p p = 1 := by
  rw [polychoricCellWeight_of_le (by simp [pearsonResidual_self hp]), div_self hp.ne']

/-- Differentiating `p' ↦ discrepancyFun c (pearsonResidual f p') * p'` at any `p > 0` and
`f ≥ 0` (including empty cells `f = 0`) yields `-polychoricCellWeight c f p`. -/
theorem hasDerivAt_discrepancyFun_pearsonResidual_mul (c : ℝ≥0∞) {f p : ℝ}
    (hf : 0 ≤ f) (hp : 0 < p) :
    HasDerivAt (fun p' ↦ discrepancyFun c (pearsonResidual f p') * p')
      (-polychoricCellWeight c f p) p := by
  rcases eq_or_lt_of_le hf with rfl | hf_pos
  · rw [polychoricCellWeight_zero_left c hp, neg_zero]
    refine (hasDerivAt_const p (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hp] with p' hp'
    rw [(pearsonResidual_eq_neg_one_iff hp').mpr rfl, discrepancyFun_neg_one, zero_mul]
  · have hz : -1 < pearsonResidual f p := by
      rw [pearsonResidual_def]; linarith [div_pos hf_pos hp]
    have hpr : HasDerivAt (fun p' ↦ pearsonResidual f p') (-f / p ^ 2) p := by
      have hdiv := ((hasDerivAt_const p f).div (hasDerivAt_id' p) hp.ne').sub_const (1 : ℝ)
      refine (hdiv.congr_of_eventuallyEq
        (Eventually.of_forall fun p' ↦ by simp [pearsonResidual_def])).congr_deriv
        (by simp [neg_div])
    have hcomp := (hasDerivAt_discrepancyFun c hz).comp p hpr
    have hprod := hcomp.mul (hasDerivAt_id' p)
    refine hprod.congr_deriv ?_
    simp only [Function.comp_apply]
    by_cases hle : ENNReal.ofReal (pearsonResidual f p) ≤ c
    · rw [polychoricCellWeight_of_le hle, discrepancyDeriv_def,
        ite_eq_left_iff.mpr fun hn ↦ absurd hle hn, discrepancyFun_of_le hle,
        pearsonResidual_add_one]
      have hp0 : p ≠ 0 := hp.ne'
      field_simp [hp0]; ring
    · have hgt : c < ENNReal.ofReal (pearsonResidual f p) := not_le.mp hle
      rw [polychoricCellWeight_of_gt hgt, discrepancyDeriv_def,
        ite_eq_right_iff.mpr fun hn ↦ absurd hgt (not_lt_of_ge hn), discrepancyFun_of_gt hgt,
        pearsonResidual_add_one]
      have hp0 : p ≠ 0 := hp.ne'
      field_simp [hp0]; ring

/-! ### 2. First-order gradient `polychoricLossGrad` of `polychoricLoss` -/

/-- First-order Euclidean gradient
$\nabla_\theta L_c(\theta, f) =
-\sum_{x,y} w_c(f_{xy}, p_{xy}(\theta))\,\nabla_\theta p_{xy}(\theta)$
of the contingency-table polychoric minimum-discrepancy loss. -/
noncomputable def polychoricLossGrad {K_X K_Y : ℕ} (c : ℝ≥0∞)
    (θ : PolychoricParam K_X K_Y) (f : Fin K_X × Fin K_Y → ℝ) : PolychoricParam K_X K_Y :=
  -∑ cell : Fin K_X × Fin K_Y,
    polychoricCellWeight c (f cell) (polychoricProb θ cell) • polychoricProbGrad θ cell

theorem polychoricLossGrad_def {K_X K_Y : ℕ} (c : ℝ≥0∞)
    (θ : PolychoricParam K_X K_Y) (f : Fin K_X × Fin K_Y → ℝ) :
    polychoricLossGrad c θ f = -∑ cell : Fin K_X × Fin K_Y,
      polychoricCellWeight c (f cell) (polychoricProb θ cell) • polychoricProbGrad θ cell := by
  rfl

@[simp] theorem polychoricLossGrad_apply {K_X K_Y : ℕ} (c : ℝ≥0∞)
    (θ : PolychoricParam K_X K_Y) (f : Fin K_X × Fin K_Y → ℝ)
    (idx : PolychoricParamIdx K_X K_Y) :
    polychoricLossGrad c θ f idx = -∑ cell : Fin K_X × Fin K_Y,
      polychoricCellWeight c (f cell) (polychoricProb θ cell) * polychoricProbGrad θ cell idx := by
  simp [polychoricLossGrad_def]

/-- Fréchet derivative of `θ' ↦ polychoricLoss c θ' f` at any interior parameter
`θ ∈ polychoricParamSet K_X K_Y` and any nonnegative cell table `f ≥ 0` (including empty cells). -/
theorem hasFDerivAt_polychoricLoss {K_X K_Y : ℕ} (c : ℝ≥0∞)
    {θ : PolychoricParam K_X K_Y} (hθ : θ ∈ polychoricParamSet K_X K_Y)
    {f : Fin K_X × Fin K_Y → ℝ} (hf : ∀ cell, 0 ≤ f cell) :
    HasFDerivAt (fun θ' ↦ polychoricLoss c θ' f)
      (innerSL ℝ (polychoricLossGrad c θ f)) θ := by
  have hρ : θ .corr ∈ Ioo (-1 : ℝ) 1 := (mem_polychoricParamSet_iff.mp hθ).1
  have hcell (cell : Fin K_X × Fin K_Y) :
      HasFDerivAt
        (fun θ' ↦ discrepancyFun c (pearsonResidual (f cell) (polychoricProb θ' cell)) *
          polychoricProb θ' cell)
        ((-polychoricCellWeight c (f cell) (polychoricProb θ cell)) •
          innerSL ℝ (polychoricProbGrad θ cell)) θ :=
    ((hasDerivAt_discrepancyFun_pearsonResidual_mul c (hf cell)
      (polychoricProb_pos hθ cell)).comp_hasFDerivAt θ
        (hasFDerivAt_polychoricProb hρ cell)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hsum := HasFDerivAt.sum fun cell (_ : cell ∈ (Finset.univ : Finset (Fin K_X × Fin K_Y))) ↦
    hcell cell
  refine hsum.congr_of_eventuallyEq (Eventually.of_forall fun θ' ↦ ?_) |>.congr_fderiv ?_
  · simp [polychoricLoss_def, tableDiscrepancyLoss_def]
  · rw [polychoricLossGrad_def, map_neg, map_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun cell _ ↦ by rw [map_smul, neg_smul]

/-- First-order optimality condition: at any interior local minimizer
`θ₀ ∈ polychoricParamSet K_X K_Y` of `θ' ↦ polychoricLoss c θ' f` (`f ≥ 0`), the gradient
`polychoricLossGrad c θ₀ f` vanishes. -/
theorem polychoricLossGrad_eq_zero_of_isMinOn {K_X K_Y : ℕ} (c : ℝ≥0∞)
    {θ₀ : PolychoricParam K_X K_Y} (hθ₀ : θ₀ ∈ polychoricParamSet K_X K_Y)
    {f : Fin K_X × Fin K_Y → ℝ} (hf : ∀ cell, 0 ≤ f cell)
    {S : Set (PolychoricParam K_X K_Y)} (hS : S ∈ 𝓝 θ₀)
    (hmin : IsMinOn (fun θ' ↦ polychoricLoss c θ' f) S θ₀) :
    polychoricLossGrad c θ₀ f = 0 := by
  have hloc : IsLocalMin (fun θ' ↦ polychoricLoss c θ' f) θ₀ := hmin.isLocalMin hS
  have h0 : innerSL ℝ (polychoricLossGrad c θ₀ f) = 0 :=
    (hasFDerivAt_polychoricLoss c hθ₀ hf).fderiv ▸ hloc.fderiv_eq_zero
  have hself : ⟪polychoricLossGrad c θ₀ f, polychoricLossGrad c θ₀ f⟫ = 0 := by
    simpa [innerSL_apply_apply] using
      congrArg (fun L : PolychoricParam K_X K_Y →L[ℝ] ℝ ↦ L (polychoricLossGrad c θ₀ f)) h0
  exact inner_self_eq_zero.mp hself

/-- At `f = polychoricProb θ`, the estimating equation
`polychoricLossGrad c θ (polychoricProb θ) = 0` holds identically for all `c : ℝ≥0∞` and
`θ ∈ polychoricParamSet K_X K_Y`. -/
@[simp] theorem polychoricLossGrad_self {K_X K_Y : ℕ} [NeZero K_X] [NeZero K_Y]
    (c : ℝ≥0∞) {θ : PolychoricParam K_X K_Y} (hθ : θ ∈ polychoricParamSet K_X K_Y) :
    polychoricLossGrad c θ (polychoricProb θ) = 0 := by
  rw [polychoricLossGrad_def]
  simp_rw [polychoricCellWeight_self c (polychoricProb_pos hθ _), one_smul, sum_polychoricProbGrad,
    neg_zero]

/-! ### 3. Closed-form matrices `Q_{xy}(θ)`, `w_{xy}(θ)`, `W(θ)`, `U(θ)`, `M(θ)`, and `Σ(θ)` -/

/-- Cellwise Hessian weight matrix
$Q_{xy}(\theta) = w_c(f_{xy}, p_{xy}(\theta))\,\nabla^2_\theta p_{xy}(\theta)$. -/
noncomputable def polychoricQMatrix {K_X K_Y : ℕ} (c : ℝ≥0∞)
    (θ : PolychoricParam K_X K_Y) (f : Fin K_X × Fin K_Y → ℝ)
    (cell : Fin K_X × Fin K_Y) :
    Matrix (PolychoricParamIdx K_X K_Y) (PolychoricParamIdx K_X K_Y) ℝ :=
  polychoricCellWeight c (f cell) (polychoricProb θ cell) • polychoricProbHessian θ cell

theorem polychoricQMatrix_def {K_X K_Y : ℕ} (c : ℝ≥0∞)
    (θ : PolychoricParam K_X K_Y) (f : Fin K_X × Fin K_Y → ℝ)
    (cell : Fin K_X × Fin K_Y) :
    polychoricQMatrix c θ f cell =
      polychoricCellWeight c (f cell) (polychoricProb θ cell) • polychoricProbHessian θ cell := by
  rfl

@[simp] theorem polychoricQMatrix_apply {K_X K_Y : ℕ} (c : ℝ≥0∞)
    (θ : PolychoricParam K_X K_Y) (f : Fin K_X × Fin K_Y → ℝ)
    (cell : Fin K_X × Fin K_Y) (i j : PolychoricParamIdx K_X K_Y) :
    polychoricQMatrix c θ f cell i j =
      polychoricCellWeight c (f cell) (polychoricProb θ cell) *
        polychoricProbHessian θ cell i j := by rfl

/-- Two-branch indicator expansion of `polychoricQMatrix` matching the MLE vs. downweighted
piecewise formula. -/
theorem polychoricQMatrix_eq_ite {K_X K_Y : ℕ} (c : ℝ≥0∞)
    (θ : PolychoricParam K_X K_Y) (f : Fin K_X × Fin K_Y → ℝ)
    (cell : Fin K_X × Fin K_Y) :
    polychoricQMatrix c θ f cell =
      (if ENNReal.ofReal (pearsonResidual (f cell) (polychoricProb θ cell)) ≤ c then
        f cell / polychoricProb θ cell else c.toReal + 1) • polychoricProbHessian θ cell := by rfl

/-- Each cell matrix `polychoricQMatrix c θ f cell` is symmetric. -/
theorem isSymm_polychoricQMatrix {K_X K_Y : ℕ} (c : ℝ≥0∞)
    (θ : PolychoricParam K_X K_Y) (f : Fin K_X × Fin K_Y → ℝ)
    (cell : Fin K_X × Fin K_Y) : (polychoricQMatrix c θ f cell).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, polychoricQMatrix_apply]
  rw [(isSymm_polychoricProbHessian θ cell).apply i j]

@[simp] theorem polychoricQMatrix_top {K_X K_Y : ℕ} (θ : PolychoricParam K_X K_Y)
    (f : Fin K_X × Fin K_Y → ℝ) (cell : Fin K_X × Fin K_Y) :
    polychoricQMatrix ⊤ θ f cell =
      (f cell / polychoricProb θ cell) • polychoricProbHessian θ cell := by
  simp [polychoricQMatrix]

@[simp] theorem polychoricQMatrix_self {K_X K_Y : ℕ} (c : ℝ≥0∞)
    {θ : PolychoricParam K_X K_Y} (hθ : θ ∈ polychoricParamSet K_X K_Y)
    (cell : Fin K_X × Fin K_Y) :
    polychoricQMatrix c θ (polychoricProb θ) cell = polychoricProbHessian θ cell := by
  simp [polychoricQMatrix, polychoricCellWeight_self c (polychoricProb_pos hθ cell)]

/-- Truncated cell likelihood score vector
$w_{xy}(\theta) = s_{xy}(\theta)\,\mathbf{1}\{f_{xy}/p_{xy}(\theta) - 1 \le c\}$. -/
noncomputable def weightedPolychoricScore {K_X K_Y : ℕ} (c : ℝ≥0∞)
    (θ : PolychoricParam K_X K_Y) (f : Fin K_X × Fin K_Y → ℝ)
    (cell : Fin K_X × Fin K_Y) : PolychoricParam K_X K_Y :=
  if ENNReal.ofReal (pearsonResidual (f cell) (polychoricProb θ cell)) ≤ c then
    polychoricScore θ cell
  else 0

theorem weightedPolychoricScore_def {K_X K_Y : ℕ} (c : ℝ≥0∞)
    (θ : PolychoricParam K_X K_Y) (f : Fin K_X × Fin K_Y → ℝ)
    (cell : Fin K_X × Fin K_Y) :
    weightedPolychoricScore c θ f cell =
      if ENNReal.ofReal (pearsonResidual (f cell) (polychoricProb θ cell)) ≤ c then
        polychoricScore θ cell
      else 0 := by rfl

@[simp] theorem weightedPolychoricScore_apply {K_X K_Y : ℕ} (c : ℝ≥0∞)
    (θ : PolychoricParam K_X K_Y) (f : Fin K_X × Fin K_Y → ℝ)
    (cell : Fin K_X × Fin K_Y) (idx : PolychoricParamIdx K_X K_Y) :
    weightedPolychoricScore c θ f cell idx =
      if ENNReal.ofReal (pearsonResidual (f cell) (polychoricProb θ cell)) ≤ c then
        polychoricScore θ cell idx
      else 0 := by
  by_cases h : ENNReal.ofReal (pearsonResidual (f cell) (polychoricProb θ cell)) ≤ c <;>
    simp [weightedPolychoricScore, h]

theorem weightedPolychoricScore_of_le {K_X K_Y : ℕ} {c : ℝ≥0∞}
    {θ : PolychoricParam K_X K_Y} {f : Fin K_X × Fin K_Y → ℝ} {cell : Fin K_X × Fin K_Y}
    (h : ENNReal.ofReal (pearsonResidual (f cell) (polychoricProb θ cell)) ≤ c) :
    weightedPolychoricScore c θ f cell = polychoricScore θ cell :=
  ite_eq_left_iff.mpr fun hn ↦ absurd h hn

theorem weightedPolychoricScore_of_gt {K_X K_Y : ℕ} {c : ℝ≥0∞}
    {θ : PolychoricParam K_X K_Y} {f : Fin K_X × Fin K_Y → ℝ} {cell : Fin K_X × Fin K_Y}
    (h : c < ENNReal.ofReal (pearsonResidual (f cell) (polychoricProb θ cell))) :
    weightedPolychoricScore c θ f cell = 0 :=
  ite_eq_right_iff.mpr fun hn ↦ absurd h (not_lt_of_ge hn)

@[simp] theorem weightedPolychoricScore_top {K_X K_Y : ℕ}
    (θ : PolychoricParam K_X K_Y) (f : Fin K_X × Fin K_Y → ℝ)
    (cell : Fin K_X × Fin K_Y) :
    weightedPolychoricScore ⊤ θ f cell = polychoricScore θ cell := by
  simp [weightedPolychoricScore]

@[simp] theorem weightedPolychoricScore_self {K_X K_Y : ℕ} (c : ℝ≥0∞)
    {θ : PolychoricParam K_X K_Y} (hθ : θ ∈ polychoricParamSet K_X K_Y)
    (cell : Fin K_X × Fin K_Y) :
    weightedPolychoricScore c θ (polychoricProb θ) cell = polychoricScore θ cell := by
  simp [weightedPolychoricScore, pearsonResidual_self (polychoricProb_pos hθ cell)]

/-- Column-stacked weighted score matrix $W(\theta)$ of size
$(K_X + K_Y - 1) \times (K_X K_Y)$ with columns `weightedPolychoricScore c θ f cell`. -/
noncomputable def polychoricWeightMatrix {K_X K_Y : ℕ} (c : ℝ≥0∞)
    (θ : PolychoricParam K_X K_Y) (f : Fin K_X × Fin K_Y → ℝ) :
    Matrix (PolychoricParamIdx K_X K_Y) (Fin K_X × Fin K_Y) ℝ :=
  Matrix.of fun idx cell ↦ weightedPolychoricScore c θ f cell idx

theorem polychoricWeightMatrix_def {K_X K_Y : ℕ} (c : ℝ≥0∞)
    (θ : PolychoricParam K_X K_Y) (f : Fin K_X × Fin K_Y → ℝ) :
    polychoricWeightMatrix c θ f =
      Matrix.of fun idx cell ↦ weightedPolychoricScore c θ f cell idx := by rfl

@[simp] theorem polychoricWeightMatrix_apply {K_X K_Y : ℕ} (c : ℝ≥0∞)
    (θ : PolychoricParam K_X K_Y) (f : Fin K_X × Fin K_Y → ℝ)
    (idx : PolychoricParamIdx K_X K_Y) (cell : Fin K_X × Fin K_Y) :
    polychoricWeightMatrix c θ f idx cell = weightedPolychoricScore c θ f cell idx := by rfl

@[simp] theorem polychoricWeightMatrix_top {K_X K_Y : ℕ}
    (θ : PolychoricParam K_X K_Y) (f : Fin K_X × Fin K_Y → ℝ) :
    polychoricWeightMatrix ⊤ θ f = Matrix.of fun idx cell ↦ polychoricScore θ cell idx := by
  ext idx cell; simp

private lemma polychoricWeightMatrix_toEuclideanLin_cellIndicatorVec {K_X K_Y : ℕ}
    (c : ℝ≥0∞) (θ : PolychoricParam K_X K_Y) (f : Fin K_X × Fin K_Y → ℝ)
    (cell : Fin K_X × Fin K_Y) :
    (polychoricWeightMatrix c θ f).toEuclideanLin (cellIndicatorVec cell) =
      weightedPolychoricScore c θ f cell := by
  ext idx
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    cellIndicatorVec_apply]

private lemma polychoricWeightMatrix_toEuclideanLin_toCellEuclidean {K_X K_Y : ℕ}
    (c : ℝ≥0∞) (θ : PolychoricParam K_X K_Y) (f g : Fin K_X × Fin K_Y → ℝ) :
    (polychoricWeightMatrix c θ f).toEuclideanLin (toCellEuclidean g) =
      ∑ cell : Fin K_X × Fin K_Y, g cell • weightedPolychoricScore c θ f cell := by
  ext idx
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]

/-- Score covariance matrix $U(\theta) = W(\theta)\,\Omega(f)\,W(\theta)^\top$. -/
noncomputable def polychoricScoreCovMatrix {K_X K_Y : ℕ} (c : ℝ≥0∞)
    (θ : PolychoricParam K_X K_Y) (f : Fin K_X × Fin K_Y → ℝ) :
    Matrix (PolychoricParamIdx K_X K_Y) (PolychoricParamIdx K_X K_Y) ℝ :=
  polychoricWeightMatrix c θ f * multinomialCovMatrix f *
    (polychoricWeightMatrix c θ f).transpose

theorem polychoricScoreCovMatrix_def {K_X K_Y : ℕ} (c : ℝ≥0∞)
    (θ : PolychoricParam K_X K_Y) (f : Fin K_X × Fin K_Y → ℝ) :
    polychoricScoreCovMatrix c θ f =
      polychoricWeightMatrix c θ f * multinomialCovMatrix f *
        (polychoricWeightMatrix c θ f).transpose := by rfl

/-- `polychoricScoreCovMatrix c θ f` is symmetric. -/
theorem isSymm_polychoricScoreCovMatrix {K_X K_Y : ℕ} (c : ℝ≥0∞)
    (θ : PolychoricParam K_X K_Y) (f : Fin K_X × Fin K_Y → ℝ) :
    (polychoricScoreCovMatrix c θ f).IsSymm := by
  rw [polychoricScoreCovMatrix_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, (isSymm_multinomialCovMatrix f).eq, Matrix.mul_assoc]

/-- `polychoricScoreCovMatrix c θ f` is real Hermitian. -/
theorem isHermitian_polychoricScoreCovMatrix {K_X K_Y : ℕ} (c : ℝ≥0∞)
    (θ : PolychoricParam K_X K_Y) (f : Fin K_X × Fin K_Y → ℝ) :
    (polychoricScoreCovMatrix c θ f).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_polychoricScoreCovMatrix c θ f)

/-- For any probability vector `f ≥ 0` with `∑ cell, f cell = 1`, `polychoricScoreCovMatrix c θ f`
is positive semidefinite. -/
theorem posSemidef_polychoricScoreCovMatrix {K_X K_Y : ℕ} (c : ℝ≥0∞)
    (θ : PolychoricParam K_X K_Y) {f : Fin K_X × Fin K_Y → ℝ}
    (hf : ∀ cell, 0 ≤ f cell) (hf_sum : ∑ cell, f cell = 1) :
    (polychoricScoreCovMatrix c θ f).PosSemidef :=
  posSemidef_mul_mul_transpose (posSemidef_multinomialCovMatrix hf hf_sum)
    (polychoricWeightMatrix c θ f)

/-- Categorical variance identity: for any categorical random variable `Y` with cell probabilities
`P {Y = cell} = f cell`, the covariance matrix of `weightedPolychoricScore c θ f (Y ω)` equals
`polychoricScoreCovMatrix c θ f = W(θ) Ω(f) W(θ)ᵀ`. -/
theorem covMatrix_map_weightedPolychoricScore {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K_X K_Y : ℕ} (c : ℝ≥0∞)
    (θ : PolychoricParam K_X K_Y) {Y : Ω → Fin K_X × Fin K_Y}
    {f : Fin K_X × Fin K_Y → ℝ} (hY : Measurable Y)
    (hf : ∀ cell, P.real {ω | Y ω = cell} = f cell) :
    TauCeti.covMatrix (P.map (fun ω ↦ weightedPolychoricScore c θ f (Y ω))) =
      polychoricScoreCovMatrix c θ f := by
  let L : EuclideanSpace ℝ (Fin K_X × Fin K_Y) →L[ℝ] PolychoricParam K_X K_Y :=
    LinearMap.toContinuousLinearMap (polychoricWeightMatrix c θ f).toEuclideanLin
  have hfun : (fun ω ↦ weightedPolychoricScore c θ f (Y ω)) =
      fun ω ↦ L (cellIndicatorVec (Y ω)) := by
    ext ω idx
    exact congrArg (fun w : PolychoricParam K_X K_Y ↦ w idx)
      (polychoricWeightMatrix_toEuclideanLin_cellIndicatorVec c θ f (Y ω)).symm
  have hind_meas : Measurable (fun ω ↦ cellIndicatorVec (Y ω)) :=
    (measurable_of_finite cellIndicatorVec).comp hY
  have hind_mem : MemLp (fun ω ↦ cellIndicatorVec (Y ω)) 2 P := by
    refine MemLp.of_bound hind_meas.aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ ?_)
    rw [norm_cellIndicatorVec]
  have hL_mem : MemLp (fun ω ↦ L (cellIndicatorVec (Y ω))) 2 P := L.comp_memLp' hind_mem
  have hcoord_ind (cell : Fin K_X × Fin K_Y) :
      MemLp (fun ω ↦ cellIndicatorVec (Y ω) cell) 2 P :=
    (EuclideanSpace.proj (𝕜 := ℝ) cell).comp_memLp' hind_mem
  have hcov_mat := covMatrix_map_cellIndicatorVec hY hf
  have hcov_entry (c₁ c₂ : Fin K_X × Fin K_Y) :
      cov[fun ω ↦ cellIndicatorVec (Y ω) c₁, fun ω ↦ cellIndicatorVec (Y ω) c₂; P] =
        multinomialCovMatrix f c₁ c₂ := by
    rw [← covMatrix_map_apply hind_mem c₁ c₂, hcov_mat]
  rw [hfun]
  refine Matrix.ext fun i j ↦ ?_
  rw [covMatrix_map_apply hL_mem i j]
  let xi (cell : Fin K_X × Fin K_Y) (ω : Ω) : ℝ :=
    polychoricWeightMatrix c θ f i cell * cellIndicatorVec (Y ω) cell
  let xj (cell : Fin K_X × Fin K_Y) (ω : Ω) : ℝ :=
    polychoricWeightMatrix c θ f j cell * cellIndicatorVec (Y ω) cell
  have hLi : (fun ω ↦ L (cellIndicatorVec (Y ω)) i) =
      fun ω ↦ ∑ cell : Fin K_X × Fin K_Y, xi cell ω := by
    ext ω; simp [L, xi, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hLj : (fun ω ↦ L (cellIndicatorVec (Y ω)) j) =
      fun ω ↦ ∑ cell : Fin K_X × Fin K_Y, xj cell ω := by
    ext ω; simp [L, xj, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hLj_mem : MemLp (fun ω ↦ ∑ cell : Fin K_X × Fin K_Y, xj cell ω) 2 P := by
    classical
    suffices ∀ s : Finset (Fin K_X × Fin K_Y),
        MemLp (fun ω ↦ ∑ cell ∈ s, xj cell ω) 2 P from this Finset.univ
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact ((hcoord_ind a).const_mul _).add ih
  rw [hLi, hLj, covariance_fun_sum_left (fun cell ↦ (hcoord_ind cell).const_mul _) hLj_mem]
  have hrow (c₁ : Fin K_X × Fin K_Y) :
      cov[fun ω ↦ xi c₁ ω, fun ω ↦ ∑ c₂ : Fin K_X × Fin K_Y, xj c₂ ω; P] =
      ∑ c₂ : Fin K_X × Fin K_Y,
        polychoricWeightMatrix c θ f i c₁ *
          (polychoricWeightMatrix c θ f j c₂ * multinomialCovMatrix f c₁ c₂) := by
    rw [covariance_fun_sum_right (fun c₂ ↦ (hcoord_ind c₂).const_mul _)
      ((hcoord_ind c₁).const_mul _)]
    refine Finset.sum_congr rfl fun c₂ _ ↦ ?_
    dsimp only [xi, xj]
    rw [covariance_const_mul_left, covariance_const_mul_right, hcov_entry]
  rw [Finset.sum_congr rfl fun c₁ _ ↦ hrow c₁]
  simp only [polychoricScoreCovMatrix_def, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Positive definiteness of `polychoricScoreCovMatrix c θ f` (`U(θ) ≻ 0`) whenever `2 ≤ K_X`,
`2 ≤ K_Y`, `θ ∈ polychoricParamSet K_X K_Y`, `f > 0` sums to `1`, and at most one cell exceeds the
cutoff `c`. -/
theorem posDef_polychoricScoreCovMatrix_of_atMostOne_gt {K_X K_Y : ℕ} (hX : 2 ≤ K_X)
    (hY : 2 ≤ K_Y) (c : ℝ≥0∞) {θ : PolychoricParam K_X K_Y}
    (hθ : θ ∈ polychoricParamSet K_X K_Y) {f : Fin K_X × Fin K_Y → ℝ}
    (hf : ∀ cell, 0 < f cell) (hf_sum : ∑ cell, f cell = 1)
    (hat : ∃ cell₀ : Fin K_X × Fin K_Y, ∀ cell ≠ cell₀,
      ENNReal.ofReal (pearsonResidual (f cell) (polychoricProb θ cell)) ≤ c) :
    (polychoricScoreCovMatrix c θ f).PosDef := by
  have : NeZero K_X := ⟨by omega⟩
  have : NeZero K_Y := ⟨by omega⟩
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (isHermitian_polychoricScoreCovMatrix c θ f) fun x hx ↦ ?_
  let W := polychoricWeightMatrix c θ f
  let u : Fin K_X × Fin K_Y → ℝ := W.transpose *ᵥ x
  have hmul : polychoricScoreCovMatrix c θ f *ᵥ x =
      W *ᵥ (multinomialCovMatrix f *ᵥ u) := by
    simp only [polychoricScoreCovMatrix_def, W, u, Matrix.mul_assoc, Matrix.mulVec_mulVec]
  have hdp : x ⬝ᵥ (W *ᵥ (multinomialCovMatrix f *ᵥ u)) =
      (x ᵥ* W) ⬝ᵥ (multinomialCovMatrix f *ᵥ u) :=
    Matrix.dotProduct_mulVec x W (multinomialCovMatrix f *ᵥ u)
  have hxw : x ᵥ* W = u := by
    ext cell; simp [u, Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
  have hquad : star x ⬝ᵥ (polychoricScoreCovMatrix c θ f *ᵥ x) =
      u ⬝ᵥ (multinomialCovMatrix f *ᵥ u) := by
    rw [star_trivial, hmul, hdp, hxw]
  rw [hquad]
  have hnonneg : 0 ≤ u ⬝ᵥ (multinomialCovMatrix f *ᵥ u) := by
    simpa only [star_trivial] using
      (posSemidef_multinomialCovMatrix (fun cell ↦ (hf cell).le) hf_sum).dotProduct_mulVec_nonneg u
  refine lt_of_le_of_ne hnonneg fun hzero ↦ hx ?_
  have hconst := eq_of_dotProduct_mulVec_multinomialCovMatrix_eq_zero hf hf_sum hzero.symm
  let v : PolychoricParam K_X K_Y := WithLp.toLp 2 x
  have hu_inner (cell : Fin K_X × Fin K_Y) :
      u cell = ⟪weightedPolychoricScore c θ f cell, v⟫ := by
    simp only [u, W, Matrix.mulVec, Matrix.transpose_apply, dotProduct,
      polychoricWeightMatrix_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, v]
    exact Finset.sum_congr rfl fun idx _ ↦ mul_comm _ _
  obtain ⟨cell₀, hcell₀⟩ := hat
  have hv0 : v = 0 := by
    by_cases hex : ∃ cell₁ : Fin K_X × Fin K_Y,
        c < ENNReal.ofReal (pearsonResidual (f cell₁) (polychoricProb θ cell₁))
    · obtain ⟨cell₁, hgt⟩ := hex
      have hu1 : u cell₁ = 0 := by
        rw [hu_inner, weightedPolychoricScore_of_gt hgt, inner_zero_left]
      refine eq_zero_of_forall_ne_inner_polychoricProbGrad_eq_zero hX hY hθ cell₀ fun cell hne ↦ ?_
      have huc : u cell = 0 := (hconst cell cell₁).trans hu1
      rw [hu_inner, weightedPolychoricScore_of_le (hcell₀ cell hne), polychoricScore_def,
        inner_smul_left, RCLike.conj_to_real] at huc
      exact (mul_eq_zero.mp huc).resolve_left (inv_ne_zero (polychoricProb_pos hθ cell).ne')
    · push Not at hex
      have hsum_zero : ∑ cell : Fin K_X × Fin K_Y, polychoricProb θ cell * u cell = 0 := by
        have hterm (cell : Fin K_X × Fin K_Y) :
            polychoricProb θ cell * u cell =
              ⟪polychoricProb θ cell • polychoricScore θ cell, v⟫ := by
          rw [hu_inner, weightedPolychoricScore_of_le (hex cell), inner_smul_left,
            RCLike.conj_to_real]
        simp_rw [hterm, ← sum_inner, sum_polychoricProb_smul_polychoricScore hθ, inner_zero_left]
      have hsum_const : ∑ cell : Fin K_X × Fin K_Y, polychoricProb θ cell * u cell = u cell₀ := by
        simp_rw [fun cell ↦ hconst cell cell₀, ← Finset.sum_mul, sum_polychoricProb θ, one_mul]
      have hu0 : u cell₀ = 0 := hsum_const.symm.trans hsum_zero
      refine eq_zero_of_forall_inner_polychoricProbGrad_eq_zero hX hY hθ fun cell ↦ ?_
      have huc : u cell = 0 := (hconst cell cell₀).trans hu0
      rw [hu_inner, weightedPolychoricScore_of_le (hex cell), polychoricScore_def,
        inner_smul_left, RCLike.conj_to_real] at huc
      exact (mul_eq_zero.mp huc).resolve_left (inv_ne_zero (polychoricProb_pos hθ cell).ne')
  ext idx; exact congrArg (fun w : PolychoricParam K_X K_Y ↦ w idx) hv0

/-- At `c = ⊤` (the MLE limit), `polychoricScoreCovMatrix ⊤ θ f` is positive definite for all
`2 ≤ K_X`, `2 ≤ K_Y`, `θ ∈ polychoricParamSet K_X K_Y`, and positive probability tables `f`. -/
theorem posDef_polychoricScoreCovMatrix_top {K_X K_Y : ℕ} (hX : 2 ≤ K_X) (hY : 2 ≤ K_Y)
    {θ : PolychoricParam K_X K_Y} (hθ : θ ∈ polychoricParamSet K_X K_Y)
    {f : Fin K_X × Fin K_Y → ℝ} (hf : ∀ cell, 0 < f cell) (hf_sum : ∑ cell, f cell = 1) :
    (polychoricScoreCovMatrix ⊤ θ f).PosDef :=
  posDef_polychoricScoreCovMatrix_of_atMostOne_gt hX hY ⊤ hθ hf hf_sum
    ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), fun _ _ ↦ le_top⟩

/-- At `f = polychoricProb θ`, `polychoricScoreCovMatrix c θ (polychoricProb θ)` reduces to the
Fisher information matrix `polychoricFisherInfo θ` for every `c : ℝ≥0∞`. -/
theorem polychoricScoreCovMatrix_self {K_X K_Y : ℕ} [NeZero K_X] [NeZero K_Y]
    (c : ℝ≥0∞) {θ : PolychoricParam K_X K_Y} (hθ : θ ∈ polychoricParamSet K_X K_Y) :
    polychoricScoreCovMatrix c θ (polychoricProb θ) = polychoricFisherInfo θ := by
  have hmean (idx : PolychoricParamIdx K_X K_Y) :
      ∑ cell : Fin K_X × Fin K_Y, polychoricProb θ cell * polychoricScore θ cell idx = 0 := by
    have h0 := congrArg (fun w : PolychoricParam K_X K_Y ↦ w idx)
      (sum_polychoricProb_smul_polychoricScore hθ)
    simpa using h0
  ext i j
  simp only [polychoricScoreCovMatrix_def, Matrix.mul_apply, Matrix.transpose_apply,
    polychoricWeightMatrix_apply, weightedPolychoricScore_self c hθ, multinomialCovMatrix_apply,
    polychoricFisherInfo_apply, Finset.sum_mul]
  have hsplit :
      (∑ x : Fin K_X × Fin K_Y, ∑ i_1 : Fin K_X × Fin K_Y,
        polychoricScore θ i_1 i *
          ((if i_1 = x then polychoricProb θ i_1 else 0) -
            polychoricProb θ i_1 * polychoricProb θ x) * polychoricScore θ x j) =
      (∑ x : Fin K_X × Fin K_Y, ∑ i_1 : Fin K_X × Fin K_Y,
        polychoricScore θ i_1 i * (if i_1 = x then polychoricProb θ i_1 else 0) *
          polychoricScore θ x j) -
      (∑ x : Fin K_X × Fin K_Y, ∑ i_1 : Fin K_X × Fin K_Y,
        polychoricScore θ i_1 i * (polychoricProb θ i_1 * polychoricProb θ x) *
          polychoricScore θ x j) := by
    simp_rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hdiag :
      (∑ x : Fin K_X × Fin K_Y, ∑ i_1 : Fin K_X × Fin K_Y,
        polychoricScore θ i_1 i * (if i_1 = x then polychoricProb θ i_1 else 0) *
          polychoricScore θ x j) =
      ∑ x : Fin K_X × Fin K_Y,
        polychoricProb θ x * (polychoricScore θ x i * polychoricScore θ x j) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_eq_single x (fun c₂ _ hne ↦ by simp [hne]) (by simp)]
    simp only [↓reduceIte]; ring
  have hoff :
      (∑ x : Fin K_X × Fin K_Y, ∑ i_1 : Fin K_X × Fin K_Y,
        polychoricScore θ i_1 i * (polychoricProb θ i_1 * polychoricProb θ x) *
          polychoricScore θ x j) = 0 := by
    have hfac :
        (∑ x : Fin K_X × Fin K_Y, ∑ i_1 : Fin K_X × Fin K_Y,
          polychoricScore θ i_1 i * (polychoricProb θ i_1 * polychoricProb θ x) *
            polychoricScore θ x j) =
        (∑ i_1 : Fin K_X × Fin K_Y, polychoricProb θ i_1 * polychoricScore θ i_1 i) *
          (∑ x : Fin K_X × Fin K_Y, polychoricProb θ x * polychoricScore θ x j) := by
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i_1 _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hfac, hmean i, zero_mul]
  rw [hsplit, hdiag, hoff, sub_zero]

/-- Second-order Hessian matrix $M(\theta) = \nabla^2_\theta L_c(\theta, f)$ of the
minimum-discrepancy loss. -/
noncomputable def polychoricLossHessian {K_X K_Y : ℕ} (c : ℝ≥0∞)
    (θ : PolychoricParam K_X K_Y) (f : Fin K_X × Fin K_Y → ℝ) :
    Matrix (PolychoricParamIdx K_X K_Y) (PolychoricParamIdx K_X K_Y) ℝ :=
  ∑ cell : Fin K_X × Fin K_Y,
    ((if ENNReal.ofReal (pearsonResidual (f cell) (polychoricProb θ cell)) ≤ c then
      f cell • Matrix.vecMulVec (polychoricScore θ cell) (polychoricScore θ cell)
    else 0) - polychoricQMatrix c θ f cell)

theorem polychoricLossHessian_def {K_X K_Y : ℕ} (c : ℝ≥0∞)
    (θ : PolychoricParam K_X K_Y) (f : Fin K_X × Fin K_Y → ℝ) :
    polychoricLossHessian c θ f = ∑ cell : Fin K_X × Fin K_Y,
      ((if ENNReal.ofReal (pearsonResidual (f cell) (polychoricProb θ cell)) ≤ c then
        f cell • Matrix.vecMulVec (polychoricScore θ cell) (polychoricScore θ cell)
      else 0) - polychoricQMatrix c θ f cell) := by rfl

/-- `polychoricLossHessian c θ f` is symmetric. -/
theorem isSymm_polychoricLossHessian {K_X K_Y : ℕ} (c : ℝ≥0∞)
    (θ : PolychoricParam K_X K_Y) (f : Fin K_X × Fin K_Y → ℝ) :
    (polychoricLossHessian c θ f).IsSymm := by
  ext i j
  simp only [polychoricLossHessian_def, Matrix.transpose_apply, Matrix.sum_apply,
    Matrix.sub_apply]
  refine Finset.sum_congr rfl fun cell _ ↦ ?_
  congr 1
  · by_cases h : ENNReal.ofReal (pearsonResidual (f cell) (polychoricProb θ cell)) ≤ c
    · simp [h, Matrix.vecMulVec_apply, mul_comm]
    · simp [h]
  · exact (isSymm_polychoricQMatrix c θ f cell).apply i j

/-- `polychoricLossHessian c θ f` is real Hermitian. -/
theorem isHermitian_polychoricLossHessian {K_X K_Y : ℕ} (c : ℝ≥0∞)
    (θ : PolychoricParam K_X K_Y) (f : Fin K_X × Fin K_Y → ℝ) :
    (polychoricLossHessian c θ f).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_polychoricLossHessian c θ f)

private lemma hasFDerivAt_cellWeight_smul_probGrad {K_X K_Y : ℕ} (c : ℝ≥0∞)
    {θ : PolychoricParam K_X K_Y} (hθ : θ ∈ polychoricParamSet K_X K_Y)
    {f : Fin K_X × Fin K_Y → ℝ} (cell : Fin K_X × Fin K_Y)
    (hknot : c = ⊤ ∨ pearsonResidual (f cell) (polychoricProb θ cell) ≠ c.toReal) :
    HasFDerivAt
      (fun θ' ↦ polychoricCellWeight c (f cell) (polychoricProb θ' cell) •
        polychoricProbGrad θ' cell)
      (-(Matrix.toEuclideanCLM (𝕜 := ℝ)
        ((if ENNReal.ofReal (pearsonResidual (f cell) (polychoricProb θ cell)) ≤ c then
          f cell • Matrix.vecMulVec (polychoricScore θ cell) (polychoricScore θ cell)
        else 0) - polychoricQMatrix c θ f cell))) θ := by
  have hρ : θ .corr ∈ Ioo (-1 : ℝ) 1 := (mem_polychoricParamSet_iff.mp hθ).1
  have hp_pos : 0 < polychoricProb θ cell := polychoricProb_pos hθ cell
  have hp_nhds : {w : PolychoricParam K_X K_Y | w .corr ∈ Ioo (-1 : ℝ) 1} ∈ 𝓝 θ :=
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ PolychoricParamIdx.corr)).mem_nhds hρ
  have hp_cont : ContinuousAt (fun θ' : PolychoricParam K_X K_Y ↦ polychoricProb θ' cell) θ :=
    (continuousOn_polychoricProb cell).continuousAt hp_nhds
  by_cases hf0 : f cell = 0
  · simp only [hf0, zero_smul, ite_self, polychoricQMatrix_def,
      polychoricCellWeight_zero_left c hp_pos, sub_self, map_zero, neg_zero]
    refine (hasFDerivAt_const (0 : PolychoricParam K_X K_Y) θ).congr_of_eventuallyEq ?_
    filter_upwards [hp_cont.eventually (Ioi_mem_nhds hp_pos)] with θ' hp'
    rw [polychoricCellWeight_zero_left c hp', zero_smul]
  · have hbranch :
        (ENNReal.ofReal (pearsonResidual (f cell) (polychoricProb θ cell)) ≤ c ∧
          ∀ᶠ θ' in 𝓝 θ,
            ENNReal.ofReal (pearsonResidual (f cell) (polychoricProb θ' cell)) ≤ c) ∨
        (c < ENNReal.ofReal (pearsonResidual (f cell) (polychoricProb θ cell)) ∧
          ∀ᶠ θ' in 𝓝 θ,
            c < ENNReal.ofReal (pearsonResidual (f cell) (polychoricProb θ' cell))) := by
      by_cases hc_top : c = ⊤
      · subst hc_top; exact Or.inl ⟨le_top, Eventually.of_forall fun _ ↦ le_top⟩
      · have hne : pearsonResidual (f cell) (polychoricProb θ cell) ≠ c.toReal :=
          hknot.resolve_left hc_top
        have hpr_cont : ContinuousAt
            (fun θ' : PolychoricParam K_X K_Y ↦ pearsonResidual (f cell) (polychoricProb θ' cell))
            θ := by
          have hdiv : Tendsto (fun θ' : PolychoricParam K_X K_Y ↦
              f cell / polychoricProb θ' cell) (𝓝 θ)
              (𝓝 (f cell / polychoricProb θ cell)) :=
            tendsto_const_nhds.div hp_cont.tendsto hp_pos.ne'
          have heq : (fun θ' : PolychoricParam K_X K_Y ↦
              pearsonResidual (f cell) (polychoricProb θ' cell)) =
              fun θ' ↦ f cell / polychoricProb θ' cell - 1 :=
            funext fun θ' ↦ pearsonResidual_def _ _
          rw [ContinuousAt, heq, pearsonResidual_def]
          exact hdiv.sub tendsto_const_nhds
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · refine Or.inl ⟨(ofReal_le_iff_le_toReal_sm hc_top).mpr hlt.le, ?_⟩
          filter_upwards [hpr_cont.eventually (Iio_mem_nhds hlt)] with θ' hlt'
          exact (ofReal_le_iff_le_toReal_sm hc_top).mpr hlt'.le
        · refine Or.inr ⟨lt_ofReal_iff_toReal_lt_sm.mpr ⟨hc_top, hgt⟩, ?_⟩
          filter_upwards [hpr_cont.eventually (Ioi_mem_nhds hgt)] with θ' hgt'
          exact lt_ofReal_iff_toReal_lt_sm.mpr ⟨hc_top, hgt'⟩
    rcases hbranch with ⟨hle, hev⟩ | ⟨hgt, hev⟩
    · have hinv : HasFDerivAt (fun θ' ↦ f cell * (polychoricProb θ' cell)⁻¹)
          ((f cell * -(polychoricProb θ cell ^ 2)⁻¹) • innerSL ℝ (polychoricProbGrad θ cell)) θ :=
        (((hasFDerivAt_inv hp_pos.ne').comp θ
          (hasFDerivAt_polychoricProb hρ cell)).const_mul (f cell)).congr_fderiv
          (ContinuousLinearMap.ext fun u ↦ by simp [mul_comm, mul_assoc])
      have hsmul := hinv.smul (hasFDerivAt_polychoricProbGrad hρ cell)
      refine hsmul.congr_of_eventuallyEq (hev.mono fun θ' hle' ↦ ?_) |>.congr_fderiv ?_
      · simp [polychoricCellWeight_of_le hle', div_eq_mul_inv]
      · ext v idx
        simp only [ite_eq_left_iff.mpr fun hn ↦ absurd hle hn, polychoricQMatrix_def,
          polychoricCellWeight_of_le hle, map_sub, map_smul, neg_apply,
          sub_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
          innerSL_apply_apply, PiLp.neg_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
          Matrix.toEuclideanCLM_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
          Matrix.mulVec, Matrix.vecMulVec_apply, polychoricScore_apply, dotProduct,
          smul_eq_mul, Finset.mul_sum]
        have hp0 : polychoricProb θ cell ≠ 0 := hp_pos.ne'
        have hsum1 :
            f cell * -(polychoricProb θ cell ^ 2)⁻¹ * ⟪polychoricProbGrad θ cell, v⟫ *
              (polychoricProbGrad θ cell).ofLp idx =
            -(f cell * ∑ idx', (polychoricProb θ cell)⁻¹ * (polychoricProbGrad θ cell).ofLp idx *
              ((polychoricProb θ cell)⁻¹ * (polychoricProbGrad θ cell).ofLp idx') *
              v.ofLp idx') := by
          rw [PiLp.inner_apply, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul,
            ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun idx' _ ↦ ?_
          simp only [RCLike.inner_apply, conj_trivial]
          field_simp [hp0]
        rw [hsum1, Finset.mul_sum, div_eq_mul_inv]; abel
    · have hconst : HasFDerivAt (fun _ : PolychoricParam K_X K_Y ↦ c.toReal + 1)
          (0 : PolychoricParam K_X K_Y →L[ℝ] ℝ) θ := hasFDerivAt_const _ θ
      have hsmul := hconst.smul (hasFDerivAt_polychoricProbGrad hρ cell)
      refine hsmul.congr_of_eventuallyEq (hev.mono fun θ' hgt' ↦ ?_) |>.congr_fderiv ?_
      · simp [polychoricCellWeight_of_gt hgt']
      · simp [ite_eq_right_iff.mpr fun hn ↦ absurd hgt (not_lt_of_ge hn), polychoricQMatrix_def,
          polychoricCellWeight_of_gt hgt]

/-- Second-order differentiability of the robust loss: at any `θ ∈ polychoricParamSet K_X K_Y`
avoiding the discrepancy cutoff knots (`c = ⊤ ∨ pearsonResidual (f cell) (polychoricProb θ cell) ≠
c.toReal` for every cell), `polychoricLossGrad c · f` has Fréchet derivative
`Matrix.toEuclideanCLM (polychoricLossHessian c θ f)`. -/
theorem hasFDerivAt_polychoricLossGrad {K_X K_Y : ℕ} (c : ℝ≥0∞)
    {θ : PolychoricParam K_X K_Y} (hθ : θ ∈ polychoricParamSet K_X K_Y)
    {f : Fin K_X × Fin K_Y → ℝ}
    (hknot : ∀ cell : Fin K_X × Fin K_Y,
      c = ⊤ ∨ pearsonResidual (f cell) (polychoricProb θ cell) ≠ c.toReal) :
    HasFDerivAt (fun θ' ↦ polychoricLossGrad c θ' f)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (polychoricLossHessian c θ f)) θ := by
  have hsum := (HasFDerivAt.sum fun cell (_ : cell ∈ (Finset.univ : Finset (Fin K_X × Fin K_Y))) ↦
    hasFDerivAt_cellWeight_smul_probGrad c hθ cell (hknot cell)).neg
  refine hsum.congr_of_eventuallyEq (Eventually.of_forall fun θ' ↦ ?_) |>.congr_fderiv ?_
  · simp [polychoricLossGrad_def]
  · rw [polychoricLossHessian_def, map_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ neg_neg _

/-- At `f = polychoricProb θ`, the loss Hessian `polychoricLossHessian c θ (polychoricProb θ)`
coincides with the Fisher information matrix `polychoricFisherInfo θ` for all `c : ℝ≥0∞`. -/
theorem polychoricLossHessian_self {K_X K_Y : ℕ} [NeZero K_X] [NeZero K_Y]
    (c : ℝ≥0∞) {θ : PolychoricParam K_X K_Y} (hθ : θ ∈ polychoricParamSet K_X K_Y) :
    polychoricLossHessian c θ (polychoricProb θ) = polychoricFisherInfo θ := by
  have hterm (cell : Fin K_X × Fin K_Y) :
      ((if ENNReal.ofReal (pearsonResidual (polychoricProb θ cell) (polychoricProb θ cell)) ≤ c
        then polychoricProb θ cell •
          Matrix.vecMulVec (polychoricScore θ cell) (polychoricScore θ cell)
        else 0) - polychoricQMatrix c θ (polychoricProb θ) cell) =
      polychoricProb θ cell • Matrix.vecMulVec (polychoricScore θ cell) (polychoricScore θ cell) -
        polychoricProbHessian θ cell := by
    simp [pearsonResidual_self (polychoricProb_pos hθ cell), polychoricQMatrix_self c hθ cell]
  rw [polychoricLossHessian_def]
  simp_rw [hterm, Finset.sum_sub_distrib, sum_polychoricProbHessian, sub_zero,
    polychoricFisherInfo_def]

/-- Sandwich asymptotic covariance matrix
$\Sigma(\theta) = M(\theta)^{-1}\,U(\theta)\,M(\theta)^{-1}$ of the robust polychoric estimator. -/
noncomputable def polychoricSandwichCov {K_X K_Y : ℕ} (c : ℝ≥0∞)
    (θ : PolychoricParam K_X K_Y) (f : Fin K_X × Fin K_Y → ℝ) :
    Matrix (PolychoricParamIdx K_X K_Y) (PolychoricParamIdx K_X K_Y) ℝ :=
  (polychoricLossHessian c θ f)⁻¹ * polychoricScoreCovMatrix c θ f *
    (polychoricLossHessian c θ f)⁻¹

theorem polychoricSandwichCov_def {K_X K_Y : ℕ} (c : ℝ≥0∞)
    (θ : PolychoricParam K_X K_Y) (f : Fin K_X × Fin K_Y → ℝ) :
    polychoricSandwichCov c θ f =
      (polychoricLossHessian c θ f)⁻¹ * polychoricScoreCovMatrix c θ f *
        (polychoricLossHessian c θ f)⁻¹ := by rfl

/-- Symmetric transpose form `M(θ)⁻¹ * U(θ) * (M(θ)⁻¹)ᵀ` matching the Huber sandwich covariance. -/
theorem polychoricSandwichCov_eq_inv_mul_inv_transpose {K_X K_Y : ℕ} (c : ℝ≥0∞)
    (θ : PolychoricParam K_X K_Y) (f : Fin K_X × Fin K_Y → ℝ) :
    polychoricSandwichCov c θ f =
      (polychoricLossHessian c θ f)⁻¹ * polychoricScoreCovMatrix c θ f *
        (polychoricLossHessian c θ f)⁻¹.transpose := by
  rw [polychoricSandwichCov_def, Matrix.transpose_nonsing_inv,
    (isSymm_polychoricLossHessian c θ f).eq]

/-- `polychoricSandwichCov c θ f` is symmetric. -/
theorem isSymm_polychoricSandwichCov {K_X K_Y : ℕ} (c : ℝ≥0∞)
    (θ : PolychoricParam K_X K_Y) (f : Fin K_X × Fin K_Y → ℝ) :
    (polychoricSandwichCov c θ f).IsSymm := by
  rw [polychoricSandwichCov_eq_inv_mul_inv_transpose, Matrix.IsSymm, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose,
    (isSymm_polychoricScoreCovMatrix c θ f).eq, Matrix.mul_assoc]

/-- `polychoricSandwichCov c θ f` is real Hermitian. -/
theorem isHermitian_polychoricSandwichCov {K_X K_Y : ℕ} (c : ℝ≥0∞)
    (θ : PolychoricParam K_X K_Y) (f : Fin K_X × Fin K_Y → ℝ) :
    (polychoricSandwichCov c θ f).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_polychoricSandwichCov c θ f)

/-- For any probability vector `f ≥ 0` summing to `1`, `polychoricSandwichCov c θ f` is positive
semidefinite. -/
theorem posSemidef_polychoricSandwichCov {K_X K_Y : ℕ} (c : ℝ≥0∞)
    (θ : PolychoricParam K_X K_Y) {f : Fin K_X × Fin K_Y → ℝ}
    (hf : ∀ cell, 0 ≤ f cell) (hf_sum : ∑ cell, f cell = 1) :
    (polychoricSandwichCov c θ f).PosSemidef := by
  rw [polychoricSandwichCov_eq_inv_mul_inv_transpose]
  exact posSemidef_mul_mul_transpose (posSemidef_polychoricScoreCovMatrix c θ hf hf_sum)
    (polychoricLossHessian c θ f)⁻¹

/-- Whenever `M(θ)` is invertible (`IsUnit (polychoricLossHessian c θ f).det`) and `U(θ)` is
positive definite, the sandwich covariance `polychoricSandwichCov c θ f` is strictly positive
definite. -/
theorem posDef_polychoricSandwichCov {K_X K_Y : ℕ} (c : ℝ≥0∞)
    {θ : PolychoricParam K_X K_Y} {f : Fin K_X × Fin K_Y → ℝ}
    (hM : IsUnit (polychoricLossHessian c θ f).det)
    (hU : (polychoricScoreCovMatrix c θ f).PosDef) :
    (polychoricSandwichCov c θ f).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (isHermitian_polychoricSandwichCov c θ f) fun x hx ↦ ?_
  let M := polychoricLossHessian c θ f
  let y := M⁻¹ *ᵥ x
  have hy : y ≠ 0 := fun hy0 ↦ hx <| by
    have hmul := congrArg (M *ᵥ ·) hy0
    rwa [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hmul
  have hquad : star x ⬝ᵥ (polychoricSandwichCov c θ f *ᵥ x) =
      star y ⬝ᵥ (polychoricScoreCovMatrix c θ f *ᵥ y) := by
    have hMinv_symm : M⁻¹.transpose = M⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, (isSymm_polychoricLossHessian c θ f).eq]
    rw [polychoricSandwichCov_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec]
    have hdp : x ⬝ᵥ (M⁻¹ *ᵥ (polychoricScoreCovMatrix c θ f *ᵥ y)) =
        (x ᵥ* M⁻¹) ⬝ᵥ (polychoricScoreCovMatrix c θ f *ᵥ y) :=
      Matrix.dotProduct_mulVec x M⁻¹ (polychoricScoreCovMatrix c θ f *ᵥ y)
    have hxm : x ᵥ* M⁻¹ = y := by rw [← hMinv_symm, Matrix.vecMul_transpose]
    change star x ⬝ᵥ (M⁻¹ *ᵥ (polychoricScoreCovMatrix c θ f *ᵥ y)) = _
    rw [star_trivial, star_trivial, hdp, hxm]
  rw [hquad]
  exact hU.dotProduct_mulVec_pos hy

/-- When `M(θ)` is invertible and `U(θ)` is positive definite, `(polychoricSandwichCov c θ f).det`
is a unit in `ℝ`. -/
theorem isUnit_det_polychoricSandwichCov {K_X K_Y : ℕ} (c : ℝ≥0∞)
    {θ : PolychoricParam K_X K_Y} {f : Fin K_X × Fin K_Y → ℝ}
    (hM : IsUnit (polychoricLossHessian c θ f).det)
    (hU : (polychoricScoreCovMatrix c θ f).PosDef) :
    IsUnit (polychoricSandwichCov c θ f).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (posDef_polychoricSandwichCov c hM hU).isUnit

/-- Zero-contamination Fisher-efficiency collapse: when `f = polychoricProb θ`, the sandwich
covariance `polychoricSandwichCov c θ (polychoricProb θ)` reduces to the inverse Fisher
information matrix `(polychoricFisherInfo θ)⁻¹` for every tuning constant `c : ℝ≥0∞`. -/
theorem polychoricSandwichCov_self {K_X K_Y : ℕ} [NeZero K_X] [NeZero K_Y]
    (c : ℝ≥0∞) {θ : PolychoricParam K_X K_Y} (hθ : θ ∈ polychoricParamSet K_X K_Y) :
    polychoricSandwichCov c θ (polychoricProb θ) = (polychoricFisherInfo θ)⁻¹ := by
  rw [polychoricSandwichCov_def, polychoricLossHessian_self c hθ,
    polychoricScoreCovMatrix_self c hθ]
  by_cases hunit : IsUnit (polychoricFisherInfo θ).det
  · rw [Matrix.nonsing_inv_mul _ hunit, Matrix.one_mul]
  · simp [Matrix.nonsing_inv_apply_not_isUnit _ hunit]

/-- Under correct specification (`2 ≤ K_X`, `2 ≤ K_Y`, `θ ∈ polychoricParamSet K_X K_Y`),
`polychoricSandwichCov c θ (polychoricProb θ)` is strictly positive definite for every `c`. -/
theorem posDef_polychoricSandwichCov_self {K_X K_Y : ℕ} (hX : 2 ≤ K_X) (hY : 2 ≤ K_Y)
    (c : ℝ≥0∞) {θ : PolychoricParam K_X K_Y} (hθ : θ ∈ polychoricParamSet K_X K_Y) :
    (polychoricSandwichCov c θ (polychoricProb θ)).PosDef := by
  have : NeZero K_X := ⟨by omega⟩
  have : NeZero K_Y := ⟨by omega⟩
  rw [polychoricSandwichCov_self c hθ]
  exact (posDef_polychoricFisherInfo hX hY hθ).inv

/-- Zero-cutoff knot failure under zero contamination (`ε = 0`): for `c = 0`, every cell has
Pearson residual `0 = (0 : ℝ≥0∞).toReal`, violating the knot-avoidance condition at `ε = 0`. -/
theorem pearsonResidual_contaminatedCellProb_zero_eps {K_X K_Y : ℕ}
    {θ_star : PolychoricParam K_X K_Y} (hθ : θ_star ∈ polychoricParamSet K_X K_Y)
    (H : Measure (ℝ × ℝ)) (cell : Fin K_X × Fin K_Y) :
    pearsonResidual (contaminatedCellProb θ_star 0 H cell) (polychoricProb θ_star cell) =
      (0 : ℝ≥0∞).toReal := by
  simp [contaminatedCellProb_zero_eps, pearsonResidual_self (polychoricProb_pos hθ cell)]

/-! ### 4. Local branch constancy, linear difference identity, and joint continuity -/

private lemma exists_ball_cell_branch_eq {K_X K_Y : ℕ} (c : ℝ≥0∞)
    {θ₀ : PolychoricParam K_X K_Y} (hθ₀ : θ₀ ∈ polychoricParamSet K_X K_Y)
    (f : Fin K_X × Fin K_Y → ℝ) (cell : Fin K_X × Fin K_Y)
    (hknot : c = ⊤ ∨ pearsonResidual (f cell) (polychoricProb θ₀ cell) ≠ c.toReal) :
    ∃ r_θ > 0, ∃ r_f > 0,
      ∀ θ' ∈ Metric.ball θ₀ r_θ, ∀ g : Fin K_X × Fin K_Y → ℝ,
        (∀ c', |g c' - f c'| < r_f) →
        ((ENNReal.ofReal (pearsonResidual (g cell) (polychoricProb θ' cell)) ≤ c) ↔
          (ENNReal.ofReal (pearsonResidual (f cell) (polychoricProb θ₀ cell)) ≤ c)) := by
  by_cases hc_top : c = ⊤
  · subst hc_top; exact ⟨1, zero_lt_one, 1, zero_lt_one, fun _ _ _ _ ↦ by simp⟩
  · have hne : pearsonResidual (f cell) (polychoricProb θ₀ cell) ≠ c.toReal :=
      hknot.resolve_left hc_top
    have hρ : θ₀ .corr ∈ Ioo (-1 : ℝ) 1 := (mem_polychoricParamSet_iff.mp hθ₀).1
    have hp_nhds : {w : PolychoricParam K_X K_Y | w .corr ∈ Ioo (-1 : ℝ) 1} ∈ 𝓝 θ₀ :=
      (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ PolychoricParamIdx.corr)).mem_nhds hρ
    have hp_pos : 0 < polychoricProb θ₀ cell := polychoricProb_pos hθ₀ cell
    have hp_cont : ContinuousAt (fun q : PolychoricParam K_X K_Y × (Fin K_X × Fin K_Y → ℝ) ↦
        polychoricProb q.1 cell) (θ₀, f) :=
      ContinuousAt.comp (g := fun θ' ↦ polychoricProb θ' cell) (f := Prod.fst)
        ((continuousOn_polychoricProb cell).continuousAt hp_nhds) continuous_fst.continuousAt
    have hf_cont : ContinuousAt (fun q : PolychoricParam K_X K_Y × (Fin K_X × Fin K_Y → ℝ) ↦
        q.2 cell) (θ₀, f) :=
      ((continuous_apply cell).comp continuous_snd).continuousAt
    have hpr_cont : ContinuousAt (fun q : PolychoricParam K_X K_Y × (Fin K_X × Fin K_Y → ℝ) ↦
        pearsonResidual (q.2 cell) (polychoricProb q.1 cell)) (θ₀, f) := by
      rw [ContinuousAt, pearsonResidual_def]
      have hdiv : Tendsto (fun q : PolychoricParam K_X K_Y × (Fin K_X × Fin K_Y → ℝ) ↦
          q.2 cell / polychoricProb q.1 cell) (𝓝 (θ₀, f))
          (𝓝 (f cell / polychoricProb θ₀ cell)) :=
        hf_cont.tendsto.div hp_cont.tendsto hp_pos.ne'
      exact (hdiv.sub tendsto_const_nhds).congr fun q ↦ (pearsonResidual_def _ _).symm
    have hmem_nhds :
        {q : PolychoricParam K_X K_Y × (Fin K_X × Fin K_Y → ℝ) |
          (ENNReal.ofReal (pearsonResidual (q.2 cell) (polychoricProb q.1 cell)) ≤ c) ↔
            (ENNReal.ofReal (pearsonResidual (f cell) (polychoricProb θ₀ cell)) ≤ c)} ∈
          𝓝 (θ₀, f) := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle0 : ENNReal.ofReal (pearsonResidual (f cell) (polychoricProb θ₀ cell)) ≤ c :=
          (ofReal_le_iff_le_toReal_sm hc_top).mpr hlt.le
        filter_upwards [hpr_cont.eventually (Iio_mem_nhds hlt)] with q hlt'
        exact iff_of_true ((ofReal_le_iff_le_toReal_sm hc_top).mpr hlt'.le) hle0
      · have hgt0 : c < ENNReal.ofReal (pearsonResidual (f cell) (polychoricProb θ₀ cell)) :=
          lt_ofReal_iff_toReal_lt_sm.mpr ⟨hc_top, hgt⟩
        filter_upwards [hpr_cont.eventually (Ioi_mem_nhds hgt)] with q hgt'
        exact iff_of_false
          (not_le.mpr (lt_ofReal_iff_toReal_lt_sm.mpr ⟨hc_top, hgt'⟩))
          (not_le.mpr hgt0)
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem_nhds
    obtain ⟨U, hU, V, hV, hUV⟩ := hmem_nhds
    obtain ⟨r_θ, hr_θ, hball_θ⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨r_f, hr_f, hball_f⟩ := Metric.mem_nhds_iff.mp hV
    refine ⟨r_θ, hr_θ, r_f, hr_f, fun θ' hθ' g hg ↦ hUV (Set.mk_mem_prod (hball_θ hθ') ?_)⟩
    refine hball_f ?_
    rw [Metric.mem_ball, dist_pi_lt_iff hr_f]
    intro c'; simpa [Real.dist_eq] using hg c'

/-- Local branch constancy and exact linear difference identity around any interior parameter
`θ₀ ∈ polychoricParamSet K_X K_Y` and cell table `f` avoiding the discrepancy cutoff knots:
on a neighborhood `Metric.ball θ₀ δ_θ ×ˢ {f' | ∀ cell, |f' cell - f cell| < δ_f}`, every cell
remains strictly on the same branch (`≤ c` vs `> c`) as at `(θ₀, f)`, and
`polychoricLossGrad c θ' f' - polychoricLossGrad c θ' f` is linear in `toCellEuclidean f' -
toCellEuclidean f` with matrix `-polychoricWeightMatrix c θ' f`. -/
theorem exists_ball_branch_eq_of_ne_knot {K_X K_Y : ℕ} (c : ℝ≥0∞)
    {θ₀ : PolychoricParam K_X K_Y} (hθ₀ : θ₀ ∈ polychoricParamSet K_X K_Y)
    {f : Fin K_X × Fin K_Y → ℝ}
    (hknot : ∀ cell : Fin K_X × Fin K_Y,
      c = ⊤ ∨ pearsonResidual (f cell) (polychoricProb θ₀ cell) ≠ c.toReal) :
    ∃ δ_θ > 0, ∃ δ_f > 0,
      Metric.ball θ₀ δ_θ ⊆ polychoricParamSet K_X K_Y ∧
      ∀ θ' ∈ Metric.ball θ₀ δ_θ,
      ∀ f' : Fin K_X × Fin K_Y → ℝ,
      (∀ cell, 0 ≤ f' cell) →
      (∀ cell, |f' cell - f cell| < δ_f) →
      (∀ cell : Fin K_X × Fin K_Y,
        (ENNReal.ofReal (pearsonResidual (f' cell) (polychoricProb θ' cell)) ≤ c) ↔
          (ENNReal.ofReal (pearsonResidual (f cell) (polychoricProb θ₀ cell)) ≤ c)) ∧
      polychoricLossGrad c θ' f' - polychoricLossGrad c θ' f =
        -(LinearMap.toContinuousLinearMap (polychoricWeightMatrix c θ' f).toEuclideanLin)
          (toCellEuclidean f' - toCellEuclidean f) := by
  obtain ⟨r₀, hr₀, hball₀⟩ :=
    Metric.isOpen_iff.mp (isOpen_polychoricParamSet K_X K_Y) θ₀ hθ₀
  choose r_θ hr_θ r_f hr_f hcell_br using fun cell ↦
    exists_ball_cell_branch_eq c hθ₀ f cell (hknot cell)
  let s_θ : Finset ℝ := insert r₀ (Finset.univ.image r_θ)
  let s_f : Finset ℝ := insert 1 (Finset.univ.image r_f)
  let δ_θ := s_θ.min' (Finset.insert_nonempty _ _)
  let δ_f := s_f.min' (Finset.insert_nonempty _ _)
  have hδ_θ_pos : 0 < δ_θ := (Finset.lt_min'_iff _ _).mpr fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hr₀
    · obtain ⟨cell, _, rfl⟩ := Finset.mem_image.mp hx'; exact hr_θ cell
  have hδ_f_pos : 0 < δ_f := (Finset.lt_min'_iff _ _).mpr fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact zero_lt_one
    · obtain ⟨cell, _, rfl⟩ := Finset.mem_image.mp hx'; exact hr_f cell
  have hδ_θ_le_r₀ : δ_θ ≤ r₀ := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  have hδ_θ_le (cell : Fin K_X × Fin K_Y) : δ_θ ≤ r_θ cell :=
    Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  have hδ_f_le (cell : Fin K_X × Fin K_Y) : δ_f ≤ r_f cell :=
    Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  refine ⟨δ_θ, hδ_θ_pos, δ_f, hδ_f_pos, (Metric.ball_subset_ball hδ_θ_le_r₀).trans hball₀,
    fun θ' hθ' f' _ hf'_ball ↦ ?_⟩
  have hθ'_cell (cell : Fin K_X × Fin K_Y) : θ' ∈ Metric.ball θ₀ (r_θ cell) :=
    Metric.ball_subset_ball (hδ_θ_le cell) hθ'
  have hbr' (cell : Fin K_X × Fin K_Y) :
      (ENNReal.ofReal (pearsonResidual (f' cell) (polychoricProb θ' cell)) ≤ c) ↔
        (ENNReal.ofReal (pearsonResidual (f cell) (polychoricProb θ₀ cell)) ≤ c) :=
    hcell_br cell θ' (hθ'_cell cell) f' fun c' ↦ (hf'_ball c').trans_le (hδ_f_le cell)
  have hbr (cell : Fin K_X × Fin K_Y) :
      (ENNReal.ofReal (pearsonResidual (f cell) (polychoricProb θ' cell)) ≤ c) ↔
        (ENNReal.ofReal (pearsonResidual (f cell) (polychoricProb θ₀ cell)) ≤ c) :=
    hcell_br cell θ' (hθ'_cell cell) f fun c' ↦ by simpa using hr_f cell
  refine ⟨hbr', ?_⟩
  have hsub_eucl : toCellEuclidean f' - toCellEuclidean f =
      toCellEuclidean (fun cell ↦ f' cell - f cell) := by ext cell; simp
  rw [polychoricLossGrad_def, polychoricLossGrad_def, neg_sub_neg, ← Finset.sum_sub_distrib,
    LinearMap.coe_toContinuousLinearMap', hsub_eucl,
    polychoricWeightMatrix_toEuclideanLin_toCellEuclidean, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun cell _ ↦ ?_
  by_cases hle0 : ENNReal.ofReal (pearsonResidual (f cell) (polychoricProb θ₀ cell)) ≤ c
  · have hle' : ENNReal.ofReal (pearsonResidual (f' cell) (polychoricProb θ' cell)) ≤ c :=
      (hbr' cell).mpr hle0
    have hle : ENNReal.ofReal (pearsonResidual (f cell) (polychoricProb θ' cell)) ≤ c :=
      (hbr cell).mpr hle0
    rw [← sub_smul, polychoricCellWeight_of_le hle', polychoricCellWeight_of_le hle,
      weightedPolychoricScore_of_le hle, polychoricScore_def, ← sub_div, div_eq_mul_inv,
      smul_smul, ← neg_smul]
    congr 1; ring
  · have hgt' : c < ENNReal.ofReal (pearsonResidual (f' cell) (polychoricProb θ' cell)) :=
      not_le.mp (fun h ↦ hle0 ((hbr' cell).mp h))
    have hgt : c < ENNReal.ofReal (pearsonResidual (f cell) (polychoricProb θ' cell)) :=
      not_le.mp (fun h ↦ hle0 ((hbr cell).mp h))
    rw [← sub_smul, polychoricCellWeight_of_gt hgt', polychoricCellWeight_of_gt hgt,
      weightedPolychoricScore_of_gt hgt, sub_self, zero_smul, smul_zero, neg_zero]

/-- On a neighborhood `Metric.ball θ₀ δ_θ ⊆ polychoricParamSet K_X K_Y` around any knot-avoiding
`(θ₀, f)`, `weightedPolychoricScore c θ' f cell` has the fixed indicator mask determined at
`(θ₀, f)`. -/
theorem exists_ball_weightedPolychoricScore_eq {K_X K_Y : ℕ} (c : ℝ≥0∞)
    {θ₀ : PolychoricParam K_X K_Y} (hθ₀ : θ₀ ∈ polychoricParamSet K_X K_Y)
    {f : Fin K_X × Fin K_Y → ℝ}
    (hknot : ∀ cell : Fin K_X × Fin K_Y,
      c = ⊤ ∨ pearsonResidual (f cell) (polychoricProb θ₀ cell) ≠ c.toReal) :
    ∃ δ_θ > 0, Metric.ball θ₀ δ_θ ⊆ polychoricParamSet K_X K_Y ∧
      ∀ θ' ∈ Metric.ball θ₀ δ_θ, ∀ cell : Fin K_X × Fin K_Y,
        weightedPolychoricScore c θ' f cell =
          if ENNReal.ofReal (pearsonResidual (f cell) (polychoricProb θ₀ cell)) ≤ c then
            polychoricScore θ' cell
          else 0 := by
  obtain ⟨r₀, hr₀, hball₀⟩ :=
    Metric.isOpen_iff.mp (isOpen_polychoricParamSet K_X K_Y) θ₀ hθ₀
  choose r_θ hr_θ r_f hr_f hcell_br using fun cell ↦
    exists_ball_cell_branch_eq c hθ₀ f cell (hknot cell)
  let s_θ : Finset ℝ := insert r₀ (Finset.univ.image r_θ)
  let δ_θ := s_θ.min' (Finset.insert_nonempty _ _)
  have hδ_θ_pos : 0 < δ_θ := (Finset.lt_min'_iff _ _).mpr fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hr₀
    · obtain ⟨cell, _, rfl⟩ := Finset.mem_image.mp hx'; exact hr_θ cell
  refine ⟨δ_θ, hδ_θ_pos,
    (Metric.ball_subset_ball (Finset.min'_le _ _ (Finset.mem_insert_self _ _))).trans hball₀,
    fun θ' hθ' cell ↦ ?_⟩
  have hθ'_cell : θ' ∈ Metric.ball θ₀ (r_θ cell) :=
    Metric.ball_subset_ball
      (Finset.min'_le _ _ (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_univ _)))) hθ'
  have hiff := hcell_br cell θ' hθ'_cell f fun c' ↦ by simpa using hr_f cell
  simp only [weightedPolychoricScore_def, hiff]

private lemma exists_lipschitz_polychoricScore {K_X K_Y : ℕ}
    {θ₀ : PolychoricParam K_X K_Y} (hθ₀ : θ₀ ∈ polychoricParamSet K_X K_Y)
    (cell : Fin K_X × Fin K_Y) :
    ∃ L ≥ 0, ∃ r > 0, ∀ θ' ∈ Metric.ball θ₀ r,
      ‖polychoricScore θ' cell - polychoricScore θ₀ cell‖ ≤ L * ‖θ' - θ₀‖ := by
  obtain ⟨r₀, hr₀, hball₀⟩ :=
    Metric.isOpen_iff.mp (isOpen_polychoricParamSet K_X K_Y) θ₀ hθ₀
  let D : PolychoricParam K_X K_Y → PolychoricParam K_X K_Y →L[ℝ] PolychoricParam K_X K_Y :=
    fun θ' ↦
      (-(polychoricProb θ' cell ^ 2)⁻¹ • innerSL ℝ (polychoricProbGrad θ' cell)).smulRight
        (polychoricProbGrad θ' cell) +
      (polychoricProb θ' cell)⁻¹ •
        Matrix.toEuclideanCLM (𝕜 := ℝ) (polychoricProbHessian θ' cell)
  have hD_deriv {θ' : PolychoricParam K_X K_Y} (hθ' : θ' ∈ polychoricParamSet K_X K_Y) :
      HasFDerivAt (fun w ↦ polychoricScore w cell) (D θ') θ' := by
    have hρ' : θ' .corr ∈ Ioo (-1 : ℝ) 1 := (mem_polychoricParamSet_iff.mp hθ').1
    have hp' : polychoricProb θ' cell ≠ 0 := (polychoricProb_pos hθ' cell).ne'
    have hinv' : HasFDerivAt (fun w ↦ (polychoricProb w cell)⁻¹)
        (-(polychoricProb θ' cell ^ 2)⁻¹ • innerSL ℝ (polychoricProbGrad θ' cell)) θ' :=
      ((hasFDerivAt_inv hp').comp θ' (hasFDerivAt_polychoricProb hρ' cell)).congr_fderiv
        (ContinuousLinearMap.ext fun u ↦ by simp [mul_comm])
    exact ((hinv'.smul (hasFDerivAt_polychoricProbGrad hρ' cell)).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ polychoricScore_def w cell)).congr_fderiv (add_comm _ _)
  let B : PolychoricParam K_X K_Y → ℝ := fun w ↦
    (polychoricProb w cell ^ 2)⁻¹ * ‖polychoricProbGrad w cell‖ ^ 2 +
      (polychoricProb w cell)⁻¹ *
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (polychoricProbHessian w cell)‖
  have hD_le_B {w : PolychoricParam K_X K_Y} (hw : w ∈ polychoricParamSet K_X K_Y) :
      ‖D w‖ ≤ B w := by
    have hp_pos : 0 < polychoricProb w cell := polychoricProb_pos hw cell
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (ContinuousLinearMap.norm_smulRight_apply _ _).le.trans ?_
      rw [norm_smul, norm_neg, Real.norm_eq_abs, abs_inv, abs_pow, sq_abs, innerSL_apply_norm]
      ring_nf; rfl
    · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hp_pos]
  have hB_cont : ContinuousAt B θ₀ := by
    have hρ₀ : θ₀ .corr ∈ Ioo (-1 : ℝ) 1 := (mem_polychoricParamSet_iff.mp hθ₀).1
    have hp_nhds : {w : PolychoricParam K_X K_Y | w .corr ∈ Ioo (-1 : ℝ) 1} ∈ 𝓝 θ₀ :=
      (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ PolychoricParamIdx.corr)).mem_nhds hρ₀
    have hp_cont : ContinuousAt (fun w ↦ polychoricProb w cell) θ₀ :=
      (continuousOn_polychoricProb cell).continuousAt hp_nhds
    have hg_cont : ContinuousAt (fun w ↦ polychoricProbGrad w cell) θ₀ :=
      (continuousOn_polychoricProbGrad cell).continuousAt hp_nhds
    have hh_cont : ContinuousAt (fun w ↦ polychoricProbHessian w cell) θ₀ :=
      (continuousOn_polychoricProbHessian cell).continuousAt hp_nhds
    have hp_ne : polychoricProb θ₀ cell ≠ 0 := (polychoricProb_pos hθ₀ cell).ne'
    exact (((hp_cont.pow 2).inv₀ (pow_ne_zero 2 hp_ne)).mul (hg_cont.norm.pow 2)).add
      ((hp_cont.inv₀ hp_ne).mul
        ((Matrix.continuous_toEuclideanCLM (ι := PolychoricParamIdx K_X K_Y)
          (𝕜 := ℝ)).continuousAt.comp hh_cont).norm)
  obtain ⟨r₁, hr₁, hbound⟩ := Metric.continuousAt_iff.mp hB_cont 1 zero_lt_one
  have hB0_nonneg : 0 ≤ B θ₀ :=
    add_nonneg (mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (sq_nonneg _))
      (mul_nonneg (inv_nonneg.mpr (polychoricProb_pos hθ₀ cell).le) (norm_nonneg _))
  refine ⟨B θ₀ + 1, by linarith, min r₀ r₁, lt_min hr₀ hr₁, fun θ' hθ' ↦ ?_⟩
  have hball_sub : Metric.ball θ₀ (min r₀ r₁) ⊆ polychoricParamSet K_X K_Y :=
    (Metric.ball_subset_ball (min_le_left r₀ r₁)).trans hball₀
  have hball_r₁ : Metric.ball θ₀ (min r₀ r₁) ⊆ Metric.ball θ₀ r₁ :=
    Metric.ball_subset_ball (min_le_right r₀ r₁)
  refine (convex_ball θ₀ (min r₀ r₁)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun w hw ↦ (hD_deriv (hball_sub hw)).hasFDerivWithinAt)
    (fun w hw ↦ ?_) (Metric.mem_ball_self (lt_min hr₀ hr₁)) hθ'
  have hdist : dist (B w) (B θ₀) < 1 := hbound (hball_r₁ hw)
  rw [Real.dist_eq, abs_lt] at hdist
  linarith [hD_le_B (hball_sub hw)]

/-- Local Lipschitz regularity of the weighted score operator `θ' ↦ polychoricWeightMatrix c θ' f`
around any knot-avoiding `(θ₀, f)`. -/
theorem exists_lipschitz_polychoricWeightMatrix {K_X K_Y : ℕ} (c : ℝ≥0∞)
    {θ₀ : PolychoricParam K_X K_Y} (hθ₀ : θ₀ ∈ polychoricParamSet K_X K_Y)
    {f : Fin K_X × Fin K_Y → ℝ}
    (hknot : ∀ cell : Fin K_X × Fin K_Y,
      c = ⊤ ∨ pearsonResidual (f cell) (polychoricProb θ₀ cell) ≠ c.toReal) :
    ∃ L_W ≥ 0, ∃ r_W > 0, ∀ θ' ∈ Metric.ball θ₀ r_W,
      ‖LinearMap.toContinuousLinearMap
        (polychoricWeightMatrix c θ' f - polychoricWeightMatrix c θ₀ f).toEuclideanLin‖ ≤
        L_W * ‖θ' - θ₀‖ := by
  obtain ⟨δ_θ, hδ_θ_pos, _, hmask⟩ := exists_ball_weightedPolychoricScore_eq c hθ₀ hknot
  choose L_cell hL_nonneg r_cell hr_cell hlip_cell using fun cell ↦
    exists_lipschitz_polychoricScore hθ₀ cell
  let s_r : Finset ℝ := insert δ_θ (Finset.univ.image r_cell)
  let r_W := s_r.min' (Finset.insert_nonempty _ _)
  have hr_W_pos : 0 < r_W := (Finset.lt_min'_iff _ _).mpr fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hδ_θ_pos
    · obtain ⟨cell, _, rfl⟩ := Finset.mem_image.mp hx'; exact hr_cell cell
  let L_W : ℝ := (Fintype.card (PolychoricParamIdx K_X K_Y) : ℝ) *
    ∑ cell : Fin K_X × Fin K_Y, L_cell cell
  have hL_W_nonneg : 0 ≤ L_W :=
    mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun cell _ ↦ hL_nonneg cell)
  refine ⟨L_W, hL_W_nonneg, r_W, hr_W_pos, fun θ' hθ' ↦ ?_⟩
  have hθ'_δ : θ' ∈ Metric.ball θ₀ δ_θ :=
    Metric.ball_subset_ball (Finset.min'_le _ _ (Finset.mem_insert_self _ _)) hθ'
  have hθ₀_δ : θ₀ ∈ Metric.ball θ₀ δ_θ := Metric.mem_ball_self hδ_θ_pos
  have hw_lip (cell : Fin K_X × Fin K_Y) :
      ‖weightedPolychoricScore c θ' f cell - weightedPolychoricScore c θ₀ f cell‖ ≤
        L_cell cell * ‖θ' - θ₀‖ := by
    rw [hmask θ' hθ'_δ cell, hmask θ₀ hθ₀_δ cell]
    by_cases hle : ENNReal.ofReal (pearsonResidual (f cell) (polychoricProb θ₀ cell)) ≤ c
    · simp only [hle, ↓reduceIte]
      have hθ'_c : θ' ∈ Metric.ball θ₀ (r_cell cell) :=
        Metric.ball_subset_ball
          (Finset.min'_le _ _ (Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem _ (Finset.mem_univ _)))) hθ'
      exact hlip_cell cell θ' hθ'_c
    · simp only [hle, ↓reduceIte, sub_self, norm_zero]
      exact mul_nonneg (hL_nonneg cell) (norm_nonneg _)
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hL_W_nonneg (norm_nonneg _)) fun u ↦ ?_
  have hentry (idx : PolychoricParamIdx K_X K_Y) (cell : Fin K_X × Fin K_Y) :
      |(polychoricWeightMatrix c θ' f - polychoricWeightMatrix c θ₀ f) idx cell| ≤
        L_cell cell * ‖θ' - θ₀‖ := by
    have hle_norm :
        ‖(weightedPolychoricScore c θ' f cell - weightedPolychoricScore c θ₀ f cell) idx‖ ≤
          ‖weightedPolychoricScore c θ' f cell - weightedPolychoricScore c θ₀ f cell‖ :=
      PiLp.norm_apply_le _ idx
    rw [Real.norm_eq_abs] at hle_norm
    simpa [Matrix.sub_apply] using hle_norm.trans (hw_lip cell)
  let y : PolychoricParam K_X K_Y :=
    (LinearMap.toContinuousLinearMap
      (polychoricWeightMatrix c θ' f - polychoricWeightMatrix c θ₀ f).toEuclideanLin) u
  have hcoord (idx : PolychoricParamIdx K_X K_Y) :
      ‖y idx‖ ≤ (∑ cell : Fin K_X × Fin K_Y, L_cell cell) * ‖θ' - θ₀‖ * ‖u‖ := by
    rw [Real.norm_eq_abs]
    simp only [y, LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]
    calc |∑ cell : Fin K_X × Fin K_Y,
          (polychoricWeightMatrix c θ' f - polychoricWeightMatrix c θ₀ f) idx cell * u cell|
      _ ≤ ∑ cell : Fin K_X × Fin K_Y,
          |(polychoricWeightMatrix c θ' f - polychoricWeightMatrix c θ₀ f) idx cell * u cell| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ cell : Fin K_X × Fin K_Y, (L_cell cell * ‖θ' - θ₀‖) * ‖u‖ := by
        refine Finset.sum_le_sum fun cell _ ↦ ?_
        rw [abs_mul]
        have hu_le : |u cell| ≤ ‖u‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u cell
        exact mul_le_mul (hentry idx cell) hu_le (abs_nonneg _)
          (mul_nonneg (hL_nonneg cell) (norm_nonneg _))
      _ = (∑ cell : Fin K_X × Fin K_Y, L_cell cell) * ‖θ' - θ₀‖ * ‖u‖ := by
        simp_rw [← Finset.sum_mul]
  have hy_decomp : y = ∑ idx : PolychoricParamIdx K_X K_Y, EuclideanSpace.single idx (y idx) := by
    ext idx'; simp
  calc ‖y‖
    _ ≤ ∑ idx : PolychoricParamIdx K_X K_Y, ‖EuclideanSpace.single idx (y idx)‖ := by
        conv_lhs => rw [hy_decomp]
        exact norm_sum_le _ _
    _ = ∑ idx : PolychoricParamIdx K_X K_Y, ‖y idx‖ := by
        simp [PiLp.norm_single]
    _ ≤ ∑ _ : PolychoricParamIdx K_X K_Y,
        (∑ cell : Fin K_X × Fin K_Y, L_cell cell) * ‖θ' - θ₀‖ * ‖u‖ :=
        Finset.sum_le_sum fun idx _ ↦ hcoord idx
    _ = L_W * ‖θ' - θ₀‖ * ‖u‖ := by
        simp [L_W, mul_assoc]

private lemma eventually_branch_prod_of_ne_knot {K_X K_Y : ℕ} (c : ℝ≥0∞)
    {θ₀ : PolychoricParam K_X K_Y} (hθ₀ : θ₀ ∈ polychoricParamSet K_X K_Y)
    {f : Fin K_X × Fin K_Y → ℝ}
    (hknot : ∀ cell : Fin K_X × Fin K_Y,
      c = ⊤ ∨ pearsonResidual (f cell) (polychoricProb θ₀ cell) ≠ c.toReal) :
    ∀ᶠ q : PolychoricParam K_X K_Y × (Fin K_X × Fin K_Y → ℝ) in 𝓝 (θ₀, f),
      ∀ cell : Fin K_X × Fin K_Y,
        (ENNReal.ofReal (pearsonResidual (q.2 cell) (polychoricProb q.1 cell)) ≤ c) ↔
          (ENNReal.ofReal (pearsonResidual (f cell) (polychoricProb θ₀ cell)) ≤ c) := by
  choose r_θ hr_θ r_f hr_f hcell_br using fun cell ↦
    exists_ball_cell_branch_eq c hθ₀ f cell (hknot cell)
  let s_θ : Finset ℝ := insert 1 (Finset.univ.image r_θ)
  let s_f : Finset ℝ := insert 1 (Finset.univ.image r_f)
  let δ_θ := s_θ.min' (Finset.insert_nonempty _ _)
  let δ_f := s_f.min' (Finset.insert_nonempty _ _)
  have hδ_θ_pos : 0 < δ_θ := (Finset.lt_min'_iff _ _).mpr fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact zero_lt_one
    · obtain ⟨cell, _, rfl⟩ := Finset.mem_image.mp hx'; exact hr_θ cell
  have hδ_f_pos : 0 < δ_f := (Finset.lt_min'_iff _ _).mpr fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact zero_lt_one
    · obtain ⟨cell, _, rfl⟩ := Finset.mem_image.mp hx'; exact hr_f cell
  have hmem : Metric.ball θ₀ δ_θ ×ˢ Metric.ball f δ_f ∈ 𝓝 (θ₀, f) :=
    prod_mem_nhds (Metric.ball_mem_nhds θ₀ hδ_θ_pos) (Metric.ball_mem_nhds f hδ_f_pos)
  filter_upwards [hmem] with q hq cell
  have hq1 : q.1 ∈ Metric.ball θ₀ (r_θ cell) :=
    Metric.ball_subset_ball
      (Finset.min'_le _ _ (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_univ _)))) hq.1
  have hq2 : ∀ c', |q.2 c' - f c'| < r_f cell := by
    have hball_f : q.2 ∈ Metric.ball f (r_f cell) :=
      Metric.ball_subset_ball
        (Finset.min'_le _ _ (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem _ (Finset.mem_univ _)))) hq.2
    rw [Metric.mem_ball, dist_pi_lt_iff (hr_f cell)] at hball_f
    intro c'; simpa [Real.dist_eq] using hball_f c'
  exact hcell_br cell q.1 hq1 q.2 hq2

private lemma continuousAt_sum {α β : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] {ι : Type*} (s : Finset ι)
    {g : ι → α → β} {a : α} (hg : ∀ i ∈ s, ContinuousAt (g i) a) :
    ContinuousAt (fun x ↦ ∑ i ∈ s, g i x) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousAt_const]
  | insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (hg i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

/-- Joint continuity of `(θ', f') ↦ polychoricWeightMatrix c θ' f'` at any knot-avoiding `(θ₀, f)`
with `θ₀ ∈ polychoricParamSet K_X K_Y`. -/
theorem continuousAt_polychoricWeightMatrix {K_X K_Y : ℕ} (c : ℝ≥0∞)
    {θ₀ : PolychoricParam K_X K_Y} (hθ₀ : θ₀ ∈ polychoricParamSet K_X K_Y)
    {f : Fin K_X × Fin K_Y → ℝ}
    (hknot : ∀ cell : Fin K_X × Fin K_Y,
      c = ⊤ ∨ pearsonResidual (f cell) (polychoricProb θ₀ cell) ≠ c.toReal) :
    ContinuousAt (fun q : PolychoricParam K_X K_Y × (Fin K_X × Fin K_Y → ℝ) ↦
      polychoricWeightMatrix c q.1 q.2) (θ₀, f) := by
  have hev := eventually_branch_prod_of_ne_knot c hθ₀ hknot
  have hlim : ContinuousAt (fun q : PolychoricParam K_X K_Y × (Fin K_X × Fin K_Y → ℝ) ↦
      (fun (idx : PolychoricParamIdx K_X K_Y) (cell : Fin K_X × Fin K_Y) ↦
        if ENNReal.ofReal (pearsonResidual (f cell) (polychoricProb θ₀ cell)) ≤ c then
          polychoricScore q.1 cell idx
        else 0)) (θ₀, f) := by
    refine continuousAt_pi.mpr fun idx ↦ continuousAt_pi.mpr fun cell ↦ ?_
    by_cases hle : ENNReal.ofReal (pearsonResidual (f cell) (polychoricProb θ₀ cell)) ≤ c
    · simp only [hle, ↓reduceIte]
      have hsc : ContinuousAt (fun θ' : PolychoricParam K_X K_Y ↦ polychoricScore θ' cell) θ₀ :=
        (continuousOn_polychoricScore cell).continuousAt
          ((isOpen_polychoricParamSet K_X K_Y).mem_nhds hθ₀)
      exact ContinuousAt.comp (g := fun θ' : PolychoricParam K_X K_Y ↦ polychoricScore θ' cell idx)
        (f := Prod.fst)
        ((PiLp.continuous_apply 2 (fun _ : PolychoricParamIdx K_X K_Y ↦ ℝ) idx).continuousAt.comp
          hsc) continuous_fst.continuousAt
    · simp only [hle, ↓reduceIte]
      exact continuousAt_const
  refine hlim.congr ?_
  filter_upwards [hev] with q hq
  ext idx cell
  simp only [polychoricWeightMatrix_apply, weightedPolychoricScore_apply, hq cell]

/-- Joint continuity of `(θ', f') ↦ polychoricLossHessian c θ' f'` at any knot-avoiding `(θ₀, f)`
with `θ₀ ∈ polychoricParamSet K_X K_Y`. -/
theorem continuousAt_polychoricLossHessian {K_X K_Y : ℕ} (c : ℝ≥0∞)
    {θ₀ : PolychoricParam K_X K_Y} (hθ₀ : θ₀ ∈ polychoricParamSet K_X K_Y)
    {f : Fin K_X × Fin K_Y → ℝ}
    (hknot : ∀ cell : Fin K_X × Fin K_Y,
      c = ⊤ ∨ pearsonResidual (f cell) (polychoricProb θ₀ cell) ≠ c.toReal) :
    ContinuousAt (fun q : PolychoricParam K_X K_Y × (Fin K_X × Fin K_Y → ℝ) ↦
      polychoricLossHessian c q.1 q.2) (θ₀, f) := by
  have hρ₀ : θ₀ .corr ∈ Ioo (-1 : ℝ) 1 := (mem_polychoricParamSet_iff.mp hθ₀).1
  have hp_nhds : {w : PolychoricParam K_X K_Y | w .corr ∈ Ioo (-1 : ℝ) 1} ∈ 𝓝 θ₀ :=
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ PolychoricParamIdx.corr)).mem_nhds hρ₀
  have hev := eventually_branch_prod_of_ne_knot c hθ₀ hknot
  have hcell_cont (cell : Fin K_X × Fin K_Y) :
      ContinuousAt (fun q : PolychoricParam K_X K_Y × (Fin K_X × Fin K_Y → ℝ) ↦
        (if ENNReal.ofReal (pearsonResidual (f cell) (polychoricProb θ₀ cell)) ≤ c then
          q.2 cell • Matrix.vecMulVec (polychoricScore q.1 cell) (polychoricScore q.1 cell)
        else 0) -
        (if ENNReal.ofReal (pearsonResidual (f cell) (polychoricProb θ₀ cell)) ≤ c then
          q.2 cell / polychoricProb q.1 cell
        else c.toReal + 1) • polychoricProbHessian q.1 cell) (θ₀, f) := by
    have hp_cont : ContinuousAt (fun q : PolychoricParam K_X K_Y × (Fin K_X × Fin K_Y → ℝ) ↦
        polychoricProb q.1 cell) (θ₀, f) :=
      ContinuousAt.comp (g := fun θ' ↦ polychoricProb θ' cell) (f := Prod.fst)
        ((continuousOn_polychoricProb cell).continuousAt hp_nhds) continuous_fst.continuousAt
    have hsc_cont : ContinuousAt (fun q : PolychoricParam K_X K_Y × (Fin K_X × Fin K_Y → ℝ) ↦
        polychoricScore q.1 cell) (θ₀, f) :=
      ContinuousAt.comp (g := fun θ' ↦ polychoricScore θ' cell) (f := Prod.fst)
        ((continuousOn_polychoricScore cell).continuousAt
          ((isOpen_polychoricParamSet K_X K_Y).mem_nhds hθ₀)) continuous_fst.continuousAt
    have hh_cont : ContinuousAt (fun q : PolychoricParam K_X K_Y × (Fin K_X × Fin K_Y → ℝ) ↦
        polychoricProbHessian q.1 cell) (θ₀, f) :=
      ContinuousAt.comp (g := fun θ' ↦ polychoricProbHessian θ' cell) (f := Prod.fst)
        ((continuousOn_polychoricProbHessian cell).continuousAt hp_nhds)
        continuous_fst.continuousAt
    have hf_cont : ContinuousAt (fun q : PolychoricParam K_X K_Y × (Fin K_X × Fin K_Y → ℝ) ↦
        q.2 cell) (θ₀, f) :=
      ((continuous_apply cell).comp continuous_snd).continuousAt
    by_cases hle : ENNReal.ofReal (pearsonResidual (f cell) (polychoricProb θ₀ cell)) ≤ c
    · simp only [hle, ↓reduceIte]
      have houter : ContinuousAt (fun q : PolychoricParam K_X K_Y × (Fin K_X × Fin K_Y → ℝ) ↦
          Matrix.vecMulVec (polychoricScore q.1 cell) (polychoricScore q.1 cell)) (θ₀, f) := by
        refine continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦ ?_
        have hi := (PiLp.continuous_apply 2 (fun _ : PolychoricParamIdx K_X K_Y ↦ ℝ)
          i).continuousAt.comp hsc_cont
        have hj := (PiLp.continuous_apply 2 (fun _ : PolychoricParamIdx K_X K_Y ↦ ℝ)
          j).continuousAt.comp hsc_cont
        exact hi.mul hj
      exact (hf_cont.smul houter).sub
        ((hf_cont.div hp_cont (polychoricProb_pos hθ₀ cell).ne').smul hh_cont)
    · simp only [hle, ↓reduceIte, zero_sub]
      exact ((continuousAt_const (y := c.toReal + 1)).smul hh_cont).neg
  have hsum_cont := continuousAt_sum Finset.univ fun cell _ ↦ hcell_cont cell
  refine hsum_cont.congr ?_
  filter_upwards [hev] with q hq
  rw [polychoricLossHessian_def]
  refine Finset.sum_congr rfl fun cell _ ↦ ?_
  simp only [polychoricQMatrix_eq_ite, hq cell]

/-- Joint continuity of `(θ', f') ↦ polychoricScoreCovMatrix c θ' f'` at any knot-avoiding `(θ₀, f)`
with `θ₀ ∈ polychoricParamSet K_X K_Y`. -/
theorem continuousAt_polychoricScoreCovMatrix {K_X K_Y : ℕ} (c : ℝ≥0∞)
    {θ₀ : PolychoricParam K_X K_Y} (hθ₀ : θ₀ ∈ polychoricParamSet K_X K_Y)
    {f : Fin K_X × Fin K_Y → ℝ}
    (hknot : ∀ cell : Fin K_X × Fin K_Y,
      c = ⊤ ∨ pearsonResidual (f cell) (polychoricProb θ₀ cell) ≠ c.toReal) :
    ContinuousAt (fun q : PolychoricParam K_X K_Y × (Fin K_X × Fin K_Y → ℝ) ↦
      polychoricScoreCovMatrix c q.1 q.2) (θ₀, f) := by
  have hW := continuousAt_polychoricWeightMatrix c hθ₀ hknot
  have hΩ : Continuous (fun g : Fin K_X × Fin K_Y → ℝ ↦ multinomialCovMatrix g) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    simp only [multinomialCovMatrix_apply]
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte]
      exact (continuous_apply j).sub ((continuous_apply j).mul (continuous_apply j))
    · simp only [hij, ↓reduceIte]
      exact continuous_const.sub ((continuous_apply i).mul (continuous_apply j))
  refine continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦ ?_
  simp only [polychoricScoreCovMatrix_def, Matrix.mul_apply, Matrix.transpose_apply]
  refine continuousAt_sum (β := ℝ) Finset.univ fun c₂ _ ↦ ?_
  have hWj : ContinuousAt (fun q : PolychoricParam K_X K_Y × (Fin K_X × Fin K_Y → ℝ) ↦
      polychoricWeightMatrix c q.1 q.2 j c₂) (θ₀, f) :=
    ContinuousAt.comp
      (g := fun A : Matrix (PolychoricParamIdx K_X K_Y) (Fin K_X × Fin K_Y) ℝ ↦ A j c₂)
      ((continuous_apply c₂).comp (continuous_apply j)).continuousAt hW
  refine (continuousAt_sum (β := ℝ) Finset.univ fun c₁ _ ↦ ?_).mul hWj
  have hWi : ContinuousAt (fun q : PolychoricParam K_X K_Y × (Fin K_X × Fin K_Y → ℝ) ↦
      polychoricWeightMatrix c q.1 q.2 i c₁) (θ₀, f) :=
    ContinuousAt.comp
      (g := fun A : Matrix (PolychoricParamIdx K_X K_Y) (Fin K_X × Fin K_Y) ℝ ↦ A i c₁)
      ((continuous_apply c₁).comp (continuous_apply i)).continuousAt hW
  have hΩij : ContinuousAt (fun q : PolychoricParam K_X K_Y × (Fin K_X × Fin K_Y → ℝ) ↦
      multinomialCovMatrix q.2 c₁ c₂) (θ₀, f) :=
    (((continuous_apply c₂).comp (continuous_apply c₁)).comp hΩ).continuousAt.comp
      continuous_snd.continuousAt
  exact hWi.mul hΩij

/-- Joint continuity of `(θ', f') ↦ polychoricSandwichCov c θ' f'` at any knot-avoiding `(θ₀, f)`
with `θ₀ ∈ polychoricParamSet K_X K_Y` and nonsingular Hessian
`IsUnit (polychoricLossHessian c θ₀ f).det`. -/
theorem continuousAt_polychoricSandwichCov {K_X K_Y : ℕ} (c : ℝ≥0∞)
    {θ₀ : PolychoricParam K_X K_Y} (hθ₀ : θ₀ ∈ polychoricParamSet K_X K_Y)
    {f : Fin K_X × Fin K_Y → ℝ}
    (hknot : ∀ cell : Fin K_X × Fin K_Y,
      c = ⊤ ∨ pearsonResidual (f cell) (polychoricProb θ₀ cell) ≠ c.toReal)
    (hM : IsUnit (polychoricLossHessian c θ₀ f).det) :
    ContinuousAt (fun q : PolychoricParam K_X K_Y × (Fin K_X × Fin K_Y → ℝ) ↦
      polychoricSandwichCov c q.1 q.2) (θ₀, f) := by
  have hM_cont := continuousAt_polychoricLossHessian c hθ₀ hknot
  have hU_cont := continuousAt_polychoricScoreCovMatrix c hθ₀ hknot
  have hdet_ne : (polychoricLossHessian c θ₀ f).det ≠ 0 := isUnit_iff_ne_zero.mp hM
  have hMinv_cont : ContinuousAt (fun q : PolychoricParam K_X K_Y × (Fin K_X × Fin K_Y → ℝ) ↦
      (polychoricLossHessian c q.1 q.2)⁻¹) (θ₀, f) := by
    have hformula : (fun q : PolychoricParam K_X K_Y × (Fin K_X × Fin K_Y → ℝ) ↦
        (polychoricLossHessian c q.1 q.2)⁻¹) =
        fun q ↦ (polychoricLossHessian c q.1 q.2).det⁻¹ •
          (polychoricLossHessian c q.1 q.2).adjugate := by
      ext q i j; rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [hformula]
    have hdet_cont : ContinuousAt (fun q : PolychoricParam K_X K_Y × (Fin K_X × Fin K_Y → ℝ) ↦
        (polychoricLossHessian c q.1 q.2).det) (θ₀, f) :=
      (Continuous.matrix_det (n := PolychoricParamIdx K_X K_Y)
        (continuous_id : Continuous (fun A : Matrix (PolychoricParamIdx K_X K_Y)
          (PolychoricParamIdx K_X K_Y) ℝ ↦ A))).continuousAt.comp hM_cont
    have hadj_cont : ContinuousAt (fun q : PolychoricParam K_X K_Y × (Fin K_X × Fin K_Y → ℝ) ↦
        (polychoricLossHessian c q.1 q.2).adjugate) (θ₀, f) :=
      (Continuous.matrix_adjugate (n := PolychoricParamIdx K_X K_Y)
        (continuous_id : Continuous (fun A : Matrix (PolychoricParamIdx K_X K_Y)
          (PolychoricParamIdx K_X K_Y) ℝ ↦ A))).continuousAt.comp hM_cont
    exact (hdet_cont.inv₀ hdet_ne).smul hadj_cont
  exact (hMinv_cont.mul hU_cont).mul hMinv_cont

end Papers.arxiv_2407_18835
