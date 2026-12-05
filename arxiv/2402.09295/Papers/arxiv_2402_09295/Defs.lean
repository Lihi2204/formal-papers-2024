module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matt Dallas, Sara Pollock, Leo G. Rebholz,
   "Analysis of an Adaptive Safeguarded Newton-Anderson Algorithm of Depth One with Applications
   to Fluid Problems", arXiv:2402.09295, https://arxiv.org/abs/2402.09295. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FixedPoint.SimplexMixing
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Definitions for Adaptive Safeguarded Newton-Anderson Algorithms

This module defines the nonlinear solver iterations, safeguarding schemes, optimization gains,
singular-subspace projections, convergence cones, and two-regularity operators studied in
*Analysis of an Adaptive Safeguarded Newton-Anderson Algorithm of Depth One with Applications
to Fluid Problems* (`arXiv:2402.09295`).

## Main declarations

- `newtonStep`, `newtonNext`, `IsNewtonSeq`: standard Newton step $w_{k+1} = -f'(x_k)^{-1} f(x_k)$
  and iteration (`\label{alg:newt}`).
- `na1Gamma`, `na1Step`, `IsNA1Seq`: depth-$1$ Newton-Anderson extrapolation factor $\gamma_{k+1}$
  and iteration (`\label{alg:na1}`).
- `naDepthDiffSum`, `naDepthStepDiffSum`, `IsNADepthMinimizer`, `IsNADepthSeq`: depth-$m$
  Newton-Anderson least-squares iteration (`\label{alg:nam}`).
- `realSign`, `gammaSafeguardFactor`, `gammaSafeguardStep`, `IsGammaNASeq`: fixed-parameter
  $\gamma$-safeguarding and $\gamma\mathrm{NA}(r)$ (`\label{alg:gsg-og}`, `\label{alg:gsgna}`).
- `stepNormRatio`, `adaptiveTol`, `adaptiveBeta`, `adaptiveGammaSafeguardFactor`,
  `adaptiveGammaSafeguardStep`, `IsAdaptiveGammaNASeq`: adaptive $\gamma$-safeguarding and
  $\gamma\mathrm{NAA}(\hat{r})$ (`\label{alg:adapgsg}`, `\label{alg:adapgsgna}`).
- `optGain`, `dampedOptGain`: Anderson optimization gains $\theta_{k+1}$ and
  $\theta_{k+1}^\lambda$ (`\label{eq:opgain}`).
- `nullSubspace`, `rangeSubspace`, `nullProj`, `rangeProj`, `coneRatio`, `singularCone`,
  `iterCone`, `twoRegularOp`, `twoRegularNullOp`, `projectedNullGamma`: orthogonal decomposition
  along $\ker f'(x^*)$ and $\mathrm{range}\, f'(x^*)$, local cones $\hat{W}$ and $W_k$,
  2-regularity operator $\hat{D}$, and null-space weight $\hat{\gamma}$.

## Source correspondence

- Algorithm 1 (`\label{alg:newt}`, `DaPoRe24_ACSE.tex:153-163`): `newtonStep`, `newtonNext`,
  `IsNewtonSeq`.
- Algorithm 2 (`\label{alg:na1}`, `DaPoRe24_ACSE.tex:250-261`): `na1Gamma`, `na1Step`, `IsNA1Seq`.
- Algorithm 3 (`\label{alg:nam}`, `DaPoRe24_ACSE.tex:264-279`): `naDepthDiffSum`,
  `naDepthStepDiffSum`, `IsNADepthMinimizer`, `IsNADepthSeq`.
- Equation (`\label{eq:opgain}`, `DaPoRe24_ACSE.tex:394-396`): `optGain`, `dampedOptGain`.
- Algorithm 4 (`\label{alg:gsg-og}`, `DaPoRe24_ACSE.tex:404-416`): `gammaSafeguardFactor`,
  `gammaSafeguardStep`.
- Algorithm 5 (`\label{alg:gsgna}`, `DaPoRe24_ACSE.tex:418-437`): `IsGammaNASeq`.
- Definitions in Section 2 (`DaPoRe24_ACSE.tex:458-508`): `nullSubspace`, `rangeSubspace`,
  `nullProj`, `rangeProj`, `singularCone`, `twoRegularOp`, `twoRegularNullOp`,
  `projectedNullGamma`.
- Criteria 3.1 (`\label{criteria}`, `DaPoRe24_ACSE.tex:615-625`): `SatisfiesAdaptiveCriteria`.
- Algorithm 6 (`\label{alg:adapgsg}`, `DaPoRe24_ACSE.tex:657-670`): `stepNormRatio`, `adaptiveTol`,
  `adaptiveBeta`, `adaptiveGammaSafeguardFactor`, `adaptiveGammaSafeguardStep`.
- Algorithm 7 (`\label{alg:adapgsgna}`, `DaPoRe24_ACSE.tex:672-694`): `IsAdaptiveGammaNASeq`.
- Definitions in Section 3 (`DaPoRe24_ACSE.tex:715-723`): `coneRatio`, `iterCone`.
-/

@[expose] public section

namespace Papers.arxiv_2402_09295

section NewtonIteration

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Standard Newton update step $w(x) = -f'(x)^{-1} f(x)$ on a real normed space $E$
(returning $0$ via `ContinuousLinearMap.inverse` if $f'(x)$ is not invertible). -/
noncomputable def newtonStep (f : E → E) (x : E) : E :=
  -(fderiv ℝ f x).inverse (f x)

/-- Explicit formula unfolding `newtonStep`. -/
lemma newtonStep_def (f : E → E) (x : E) :
    newtonStep f x = -(fderiv ℝ f x).inverse (f x) :=
  rfl

/-- Evaluation lemma for `newtonStep`. -/
@[simp]
lemma newtonStep_apply (f : E → E) (x : E) :
    newtonStep f x = -(fderiv ℝ f x).inverse (f x) :=
  rfl

/-- Standard Newton next iterate $x + w(x) = x - f'(x)^{-1} f(x)$. -/
noncomputable def newtonNext (f : E → E) (x : E) : E :=
  x + newtonStep f x

/-- Explicit formula unfolding `newtonNext`. -/
lemma newtonNext_def (f : E → E) (x : E) :
    newtonNext f x = x + newtonStep f x :=
  rfl

/-- Evaluation lemma for `newtonNext`. -/
@[simp]
lemma newtonNext_apply (f : E → E) (x : E) :
    newtonNext f x = x + newtonStep f x :=
  rfl

/-- The Newton step coincides with the fixed-point residual of `newtonNext`. -/
lemma newtonStep_eq_andersonResidual (f : E → E) (x : E) :
    newtonStep f x = andersonResidual (newtonNext f) x := by
  simp [andersonResidual_apply, newtonNext_apply]

/-- A sequence $(x_k)_{k \ge 0}$ is a well-defined Newton iteration (Algorithm 1,
`\label{alg:newt}`) if $f'(x_k)$ is invertible and $x_{k+1} = x_k + w_{k+1}$ for all $k \ge 0$. -/
def IsNewtonSeq (f : E → E) (x : ℕ → E) : Prop :=
  ∀ k : ℕ, IsUnit (fderiv ℝ f (x k)) ∧ x (k + 1) = newtonNext f (x k)

/-- Unfolding characterization of `IsNewtonSeq`. -/
@[simp]
lemma isNewtonSeq_iff {f : E → E} {x : ℕ → E} :
    IsNewtonSeq f x ↔ ∀ k : ℕ, IsUnit (fderiv ℝ f (x k)) ∧ x (k + 1) = newtonNext f (x k) :=
  Iff.rfl

end NewtonIteration

section DepthOneAnderson

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Depth-$1$ Newton-Anderson extrapolation factor
$\gamma_{k+1} = \langle w_{k+1} - w_k, w_{k+1} \rangle / \|w_{k+1} - w_k\|^2$ (Algorithm 2). -/
noncomputable def na1Gamma (w₂ w₁ : E) : ℝ :=
  inner ℝ (w₂ - w₁) w₂ / ‖w₂ - w₁‖ ^ 2

/-- Explicit formula unfolding `na1Gamma`. -/
lemma na1Gamma_def (w₂ w₁ : E) :
    na1Gamma w₂ w₁ = inner ℝ (w₂ - w₁) w₂ / ‖w₂ - w₁‖ ^ 2 :=
  rfl

/-- Evaluation lemma for `na1Gamma`. -/
@[simp]
lemma na1Gamma_apply (w₂ w₁ : E) :
    na1Gamma w₂ w₁ = inner ℝ (w₂ - w₁) w₂ / ‖w₂ - w₁‖ ^ 2 :=
  rfl

/-- `na1Gamma` coincides with the canonical depth-$1$ unconstrained Anderson weight
`andersonOneWeight (innerₗ E)`. -/
lemma na1Gamma_eq_andersonOneWeight (w₂ w₁ : E) :
    na1Gamma w₂ w₁ = andersonOneWeight (innerₗ E) w₂ w₁ := by
  rw [na1Gamma_def, andersonOneWeight_def, innerₗ_apply_apply, real_inner_comm,
    formNorm_innerₗ]

/-- Depth-$1$ Newton-Anderson update step
$x_{k+1} = x_k + w_{k+1} - \gamma_{k+1}(x_k - x_{k-1} + w_{k+1} - w_k)$ (Algorithm 2). -/
noncomputable def na1Step (x₁ x₀ w₂ w₁ : E) : E :=
  x₁ + w₂ - na1Gamma w₂ w₁ • (x₁ - x₀ + w₂ - w₁)

/-- Explicit formula unfolding `na1Step`. -/
lemma na1Step_def (x₁ x₀ w₂ w₁ : E) :
    na1Step x₁ x₀ w₂ w₁ = x₁ + w₂ - na1Gamma w₂ w₁ • (x₁ - x₀ + w₂ - w₁) :=
  rfl

/-- Evaluation lemma for `na1Step`. -/
@[simp]
lemma na1Step_apply (x₁ x₀ w₂ w₁ : E) :
    na1Step x₁ x₀ w₂ w₁ = x₁ + w₂ - na1Gamma w₂ w₁ • (x₁ - x₀ + w₂ - w₁) :=
  rfl

/-- `na1Step` coincides with the canonical `andersonStep` for the Newton fixed-point map
`newtonNext f` with weight `na1Gamma`. -/
lemma na1Step_eq_andersonStep (f : E → E) (x₁ x₀ : E) :
    na1Step x₁ x₀ (newtonStep f x₁) (newtonStep f x₀) =
      andersonStep (newtonNext f) ![x₁, x₀]
        ![1 - na1Gamma (newtonStep f x₁) (newtonStep f x₀),
          na1Gamma (newtonStep f x₁) (newtonStep f x₀)] 1 := by
  set γ := na1Gamma (newtonStep f x₁) (newtonStep f x₀) with hγ
  have h1 : (1 - γ) + γ = 1 := sub_add_cancel 1 γ
  have h2 := andersonStep_fin_two_sub (newtonNext f) x₁ x₀ h1 1
  simp only [one_smul, sub_self, zero_smul, add_zero, ← newtonStep_eq_andersonResidual,
    newtonNext_apply] at h2
  rw [na1Step_apply, sub_eq_iff_eq_add.mp h2, hγ]
  abel

/-- A sequence $(x_k)_{k \ge 0}$ is a well-defined depth-$1$ Newton-Anderson iteration
(Algorithm 2, `\label{alg:na1}`) if $x_1 = x_0 + w_1$ and for all $k \ge 1$, $f'(x_k)$ is
invertible and $x_{k+1} = x_k + w_{k+1} - \gamma_{k+1}(x_k - x_{k-1} + w_{k+1} - w_k)$. -/
def IsNA1Seq (f : E → E) (x : ℕ → E) : Prop :=
  IsUnit (fderiv ℝ f (x 0)) ∧ x 1 = newtonNext f (x 0) ∧
    ∀ k : ℕ, 1 ≤ k → IsUnit (fderiv ℝ f (x k)) ∧
      x (k + 1) = na1Step (x k) (x (k - 1)) (newtonStep f (x k)) (newtonStep f (x (k - 1)))

/-- Unfolding characterization of `IsNA1Seq`. -/
@[simp]
lemma isNA1Seq_iff {f : E → E} {x : ℕ → E} :
    IsNA1Seq f x ↔
      IsUnit (fderiv ℝ f (x 0)) ∧ x 1 = newtonNext f (x 0) ∧
        ∀ k : ℕ, 1 ≤ k → IsUnit (fderiv ℝ f (x k)) ∧
          x (k + 1) = na1Step (x k) (x (k - 1)) (newtonStep f (x k)) (newtonStep f (x (k - 1))) :=
  Iff.rfl

end DepthOneAnderson

section DepthMAnderson

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Iterate difference combination
$E_k \gamma = \sum_{j=0}^{m_k - 1} \gamma_j (x_{k-j} - x_{k-j-1})$ with $m_k = \min\{k, m\}$
in depth-$m$ Newton-Anderson (Algorithm 3, `\label{alg:nam}`). -/
def naDepthDiffSum (m : ℕ) (x : ℕ → E) (k : ℕ) (γ : Fin (min k m) → ℝ) : E :=
  ∑ j : Fin (min k m), γ j • (x (k - j.1) - x (k - (j.1 + 1)))

/-- Explicit formula unfolding `naDepthDiffSum`. -/
lemma naDepthDiffSum_def (m : ℕ) (x : ℕ → E) (k : ℕ) (γ : Fin (min k m) → ℝ) :
    naDepthDiffSum m x k γ = ∑ j : Fin (min k m), γ j • (x (k - j.1) - x (k - (j.1 + 1))) :=
  rfl

/-- Evaluation lemma for `naDepthDiffSum`. -/
@[simp]
lemma naDepthDiffSum_apply (m : ℕ) (x : ℕ → E) (k : ℕ) (γ : Fin (min k m) → ℝ) :
    naDepthDiffSum m x k γ = ∑ j : Fin (min k m), γ j • (x (k - j.1) - x (k - (j.1 + 1))) :=
  rfl

/-- Newton-step difference combination
$F_k \gamma = \sum_{j=0}^{m_k - 1} \gamma_j (w_{k+1-j} - w_{k-j})$ in depth-$m$
Newton-Anderson (Algorithm 3, `\label{alg:nam}`). -/
noncomputable def naDepthStepDiffSum (f : E → E) (m : ℕ) (x : ℕ → E) (k : ℕ)
    (γ : Fin (min k m) → ℝ) : E :=
  ∑ j : Fin (min k m), γ j • (newtonStep f (x (k - j.1)) - newtonStep f (x (k - (j.1 + 1))))

/-- Explicit formula unfolding `naDepthStepDiffSum`. -/
lemma naDepthStepDiffSum_def (f : E → E) (m : ℕ) (x : ℕ → E) (k : ℕ)
    (γ : Fin (min k m) → ℝ) :
    naDepthStepDiffSum f m x k γ =
      ∑ j : Fin (min k m), γ j • (newtonStep f (x (k - j.1)) - newtonStep f (x (k - (j.1 + 1)))) :=
  rfl

/-- Evaluation lemma for `naDepthStepDiffSum`. -/
@[simp]
lemma naDepthStepDiffSum_apply (f : E → E) (m : ℕ) (x : ℕ → E) (k : ℕ)
    (γ : Fin (min k m) → ℝ) :
    naDepthStepDiffSum f m x k γ =
      ∑ j : Fin (min k m), γ j • (newtonStep f (x (k - j.1)) - newtonStep f (x (k - (j.1 + 1)))) :=
  rfl

/-- Least-squares optimality condition
$\gamma_{k+1} \in \mathrm{argmin}_{\gamma \in \mathbb{R}^{m_k}} \|w_{k+1} - F_k \gamma\|^2$
in depth-$m$ Newton-Anderson (Algorithm 3, `\label{alg:nam}`). -/
def IsNADepthMinimizer (f : E → E) (m : ℕ) (x : ℕ → E) (k : ℕ)
    (γ : Fin (min k m) → ℝ) : Prop :=
  ∀ γ' : Fin (min k m) → ℝ,
    ‖newtonStep f (x k) - naDepthStepDiffSum f m x k γ‖ ≤
      ‖newtonStep f (x k) - naDepthStepDiffSum f m x k γ'‖

/-- Unfolding characterization of `IsNADepthMinimizer`. -/
@[simp]
lemma isNADepthMinimizer_iff {f : E → E} {m : ℕ} {x : ℕ → E} {k : ℕ}
    {γ : Fin (min k m) → ℝ} :
    IsNADepthMinimizer f m x k γ ↔
      ∀ γ' : Fin (min k m) → ℝ,
        ‖newtonStep f (x k) - naDepthStepDiffSum f m x k γ‖ ≤
          ‖newtonStep f (x k) - naDepthStepDiffSum f m x k γ'‖ :=
  Iff.rfl

/-- Depth-$m$ Newton-Anderson iteration (Algorithm 3, `\label{alg:nam}`). -/
def IsNADepthSeq (f : E → E) (m : ℕ) (x : ℕ → E) : Prop :=
  IsUnit (fderiv ℝ f (x 0)) ∧ x 1 = newtonNext f (x 0) ∧
    ∀ k : ℕ, 1 ≤ k → ∃ γ : Fin (min k m) → ℝ,
      IsUnit (fderiv ℝ f (x k)) ∧
      IsNADepthMinimizer f m x k γ ∧
      x (k + 1) = newtonNext f (x k) - (naDepthDiffSum m x k γ + naDepthStepDiffSum f m x k γ)

/-- Unfolding characterization of `IsNADepthSeq`. -/
@[simp]
lemma isNADepthSeq_iff {f : E → E} {m : ℕ} {x : ℕ → E} :
    IsNADepthSeq f m x ↔
      IsUnit (fderiv ℝ f (x 0)) ∧ x 1 = newtonNext f (x 0) ∧
        ∀ k : ℕ, 1 ≤ k → ∃ γ : Fin (min k m) → ℝ,
          IsUnit (fderiv ℝ f (x k)) ∧
          IsNADepthMinimizer f m x k γ ∧
          x (k + 1) =
            newtonNext f (x k) - (naDepthDiffSum m x k γ + naDepthStepDiffSum f m x k γ) :=
  Iff.rfl

end DepthMAnderson

section Safeguarding

/-- Real sign function $\mathrm{sign}(\gamma) \in \{-1, 0, 1\}$ used in Algorithms 4 and 6. -/
noncomputable def realSign (t : ℝ) : ℝ :=
  if 0 < t then 1 else if t < 0 then -1 else 0

/-- Explicit formula unfolding `realSign`. -/
lemma realSign_def (t : ℝ) :
    realSign t = if 0 < t then 1 else if t < 0 then -1 else 0 :=
  rfl

/-- `realSign 0 = 0`. -/
@[simp]
lemma realSign_zero : realSign 0 = 0 := by
  simp [realSign]

/-- `realSign t = 1` when `0 < t`. -/
lemma realSign_of_pos {t : ℝ} (ht : 0 < t) : realSign t = 1 := by
  simp [realSign, ht]

/-- `realSign t = -1` when `t < 0`. -/
lemma realSign_of_neg {t : ℝ} (ht : t < 0) : realSign t = -1 := by
  simp [realSign, ht, not_lt.mpr ht.le]

section NormedSafeguarding

variable {E : Type*} [NormedAddCommGroup E]

/-- Fixed-parameter $\gamma$-safeguarding scaling factor $\lambda$ computed in Algorithm 4
(`\label{alg:gsg-og}`) with $\beta_{k+1} = r \|w_{k+1}\| / \|w_k\|$. -/
noncomputable def gammaSafeguardFactor (r : ℝ) (w₂ w₁ : E) (γ : ℝ) : ℝ :=
  let β := r * (‖w₂‖ / ‖w₁‖)
  if γ = 0 ∨ 1 ≤ γ then 0
  else if β < |γ| / |1 - γ| then β / (γ * (β + realSign γ))
  else 1

/-- Explicit formula unfolding `gammaSafeguardFactor`. -/
lemma gammaSafeguardFactor_def (r : ℝ) (w₂ w₁ : E) (γ : ℝ) :
    gammaSafeguardFactor r w₂ w₁ γ =
      let β := r * (‖w₂‖ / ‖w₁‖)
      if γ = 0 ∨ 1 ≤ γ then 0
      else if β < |γ| / |1 - γ| then β / (γ * (β + realSign γ))
      else 1 :=
  rfl

/-- Evaluation lemma for `gammaSafeguardFactor`. -/
@[simp]
lemma gammaSafeguardFactor_apply (r : ℝ) (w₂ w₁ : E) (γ : ℝ) :
    gammaSafeguardFactor r w₂ w₁ γ =
      let β := r * (‖w₂‖ / ‖w₁‖)
      if γ = 0 ∨ 1 ≤ γ then 0
      else if β < |γ| / |1 - γ| then β / (γ * (β + realSign γ))
      else 1 :=
  rfl

/-- Fixed-parameter $\gamma$-safeguarded update step (Algorithm 4, `\label{alg:gsg-og}`). -/
noncomputable def gammaSafeguardStep [NormedSpace ℝ E] (r : ℝ) (x₁ x₀ w₂ w₁ : E) (γ : ℝ) : E :=
  x₁ + w₂ - (gammaSafeguardFactor r w₂ w₁ γ * γ) • (x₁ - x₀ + w₂ - w₁)

/-- Explicit formula unfolding `gammaSafeguardStep`. -/
lemma gammaSafeguardStep_def [NormedSpace ℝ E] (r : ℝ) (x₁ x₀ w₂ w₁ : E) (γ : ℝ) :
    gammaSafeguardStep r x₁ x₀ w₂ w₁ γ =
      x₁ + w₂ - (gammaSafeguardFactor r w₂ w₁ γ * γ) • (x₁ - x₀ + w₂ - w₁) :=
  rfl

/-- Evaluation lemma for `gammaSafeguardStep`. -/
@[simp]
lemma gammaSafeguardStep_apply [NormedSpace ℝ E] (r : ℝ) (x₁ x₀ w₂ w₁ : E) (γ : ℝ) :
    gammaSafeguardStep r x₁ x₀ w₂ w₁ γ =
      x₁ + w₂ - (gammaSafeguardFactor r w₂ w₁ γ * γ) • (x₁ - x₀ + w₂ - w₁) :=
  rfl

/-- Step-norm ratio $\eta_{k+1} = \|w_{k+1}\| / \|w_k\|$. -/
noncomputable def stepNormRatio (w₂ w₁ : E) : ℝ :=
  ‖w₂‖ / ‖w₁‖

/-- Explicit formula unfolding `stepNormRatio`. -/
lemma stepNormRatio_def (w₂ w₁ : E) :
    stepNormRatio w₂ w₁ = ‖w₂‖ / ‖w₁‖ :=
  rfl

/-- Evaluation lemma for `stepNormRatio`. -/
@[simp]
lemma stepNormRatio_apply (w₂ w₁ : E) :
    stepNormRatio w₂ w₁ = ‖w₂‖ / ‖w₁‖ :=
  rfl

/-- Adaptive safeguarding tolerance $r_{k+1} = \min\{\eta_{k+1}, \hat{r}\}$ (Algorithm 6). -/
noncomputable def adaptiveTol (rHat : ℝ) (w₂ w₁ : E) : ℝ :=
  min (stepNormRatio w₂ w₁) rHat

/-- Explicit formula unfolding `adaptiveTol`. -/
lemma adaptiveTol_def (rHat : ℝ) (w₂ w₁ : E) :
    adaptiveTol rHat w₂ w₁ = min (stepNormRatio w₂ w₁) rHat :=
  rfl

/-- Evaluation lemma for `adaptiveTol`. -/
@[simp]
lemma adaptiveTol_apply (rHat : ℝ) (w₂ w₁ : E) :
    adaptiveTol rHat w₂ w₁ = min (stepNormRatio w₂ w₁) rHat :=
  rfl

/-- Adaptive safeguarding threshold $\beta_{k+1} = r_{k+1} \eta_{k+1}$ (Algorithm 6). -/
noncomputable def adaptiveBeta (rHat : ℝ) (w₂ w₁ : E) : ℝ :=
  adaptiveTol rHat w₂ w₁ * stepNormRatio w₂ w₁

/-- Explicit formula unfolding `adaptiveBeta`. -/
lemma adaptiveBeta_def (rHat : ℝ) (w₂ w₁ : E) :
    adaptiveBeta rHat w₂ w₁ = adaptiveTol rHat w₂ w₁ * stepNormRatio w₂ w₁ :=
  rfl

/-- Evaluation lemma for `adaptiveBeta`. -/
@[simp]
lemma adaptiveBeta_apply (rHat : ℝ) (w₂ w₁ : E) :
    adaptiveBeta rHat w₂ w₁ = adaptiveTol rHat w₂ w₁ * stepNormRatio w₂ w₁ :=
  rfl

/-- Adaptive $\gamma$-safeguarding scaling factor $\lambda^a$ computed in Algorithm 6
(`\label{alg:adapgsg}`). -/
noncomputable def adaptiveGammaSafeguardFactor (rHat : ℝ) (w₂ w₁ : E) (γ : ℝ) : ℝ :=
  gammaSafeguardFactor (adaptiveTol rHat w₂ w₁) w₂ w₁ γ

/-- Explicit formula unfolding `adaptiveGammaSafeguardFactor`. -/
lemma adaptiveGammaSafeguardFactor_def (rHat : ℝ) (w₂ w₁ : E) (γ : ℝ) :
    adaptiveGammaSafeguardFactor rHat w₂ w₁ γ =
      gammaSafeguardFactor (adaptiveTol rHat w₂ w₁) w₂ w₁ γ :=
  rfl

/-- Evaluation lemma for `adaptiveGammaSafeguardFactor`. -/
@[simp]
lemma adaptiveGammaSafeguardFactor_apply (rHat : ℝ) (w₂ w₁ : E) (γ : ℝ) :
    adaptiveGammaSafeguardFactor rHat w₂ w₁ γ =
      gammaSafeguardFactor (adaptiveTol rHat w₂ w₁) w₂ w₁ γ :=
  rfl

/-- Adaptive $\gamma$-safeguarded update step (Algorithm 6, `\label{alg:adapgsg}`). -/
noncomputable def adaptiveGammaSafeguardStep [NormedSpace ℝ E] (rHat : ℝ) (x₁ x₀ w₂ w₁ : E)
    (γ : ℝ) : E :=
  x₁ + w₂ - (adaptiveGammaSafeguardFactor rHat w₂ w₁ γ * γ) • (x₁ - x₀ + w₂ - w₁)

/-- Explicit formula unfolding `adaptiveGammaSafeguardStep`. -/
lemma adaptiveGammaSafeguardStep_def [NormedSpace ℝ E] (rHat : ℝ) (x₁ x₀ w₂ w₁ : E) (γ : ℝ) :
    adaptiveGammaSafeguardStep rHat x₁ x₀ w₂ w₁ γ =
      x₁ + w₂ - (adaptiveGammaSafeguardFactor rHat w₂ w₁ γ * γ) • (x₁ - x₀ + w₂ - w₁) :=
  rfl

/-- Evaluation lemma for `adaptiveGammaSafeguardStep`. -/
@[simp]
lemma adaptiveGammaSafeguardStep_apply [NormedSpace ℝ E] (rHat : ℝ) (x₁ x₀ w₂ w₁ : E) (γ : ℝ) :
    adaptiveGammaSafeguardStep rHat x₁ x₀ w₂ w₁ γ =
      x₁ + w₂ - (adaptiveGammaSafeguardFactor rHat w₂ w₁ γ * γ) • (x₁ - x₀ + w₂ - w₁) :=
  rfl

/-- Anderson optimization gain
$\theta_{k+1} = \|w_{k+1} - \gamma_{k+1}(w_{k+1} - w_k)\| / \|w_{k+1}\|$ (`\label{eq:opgain}`). -/
noncomputable def optGain [NormedSpace ℝ E] (w₂ w₁ : E) (γ : ℝ) : ℝ :=
  ‖w₂ - γ • (w₂ - w₁)‖ / ‖w₂‖

/-- Explicit formula unfolding `optGain`. -/
lemma optGain_def [NormedSpace ℝ E] (w₂ w₁ : E) (γ : ℝ) :
    optGain w₂ w₁ γ = ‖w₂ - γ • (w₂ - w₁)‖ / ‖w₂‖ :=
  rfl

/-- Evaluation lemma for `optGain`. -/
@[simp]
lemma optGain_apply [NormedSpace ℝ E] (w₂ w₁ : E) (γ : ℝ) :
    optGain w₂ w₁ γ = ‖w₂ - γ • (w₂ - w₁)‖ / ‖w₂‖ :=
  rfl

/-- Safeguarded optimization gain
$\theta_{k+1}^\lambda = \|w_{k+1} - \lambda_{k+1}\gamma_{k+1}(w_{k+1} - w_k)\| / \|w_{k+1}\|$. -/
noncomputable def dampedOptGain [NormedSpace ℝ E] (w₂ w₁ : E) (lam γ : ℝ) : ℝ :=
  ‖w₂ - (lam * γ) • (w₂ - w₁)‖ / ‖w₂‖

/-- Explicit formula unfolding `dampedOptGain`. -/
lemma dampedOptGain_def [NormedSpace ℝ E] (w₂ w₁ : E) (lam γ : ℝ) :
    dampedOptGain w₂ w₁ lam γ = ‖w₂ - (lam * γ) • (w₂ - w₁)‖ / ‖w₂‖ :=
  rfl

/-- Evaluation lemma for `dampedOptGain`. -/
@[simp]
lemma dampedOptGain_apply [NormedSpace ℝ E] (w₂ w₁ : E) (lam γ : ℝ) :
    dampedOptGain w₂ w₁ lam γ = ‖w₂ - (lam * γ) • (w₂ - w₁)‖ / ‖w₂‖ :=
  rfl

/-- Criteria 3.1 (`\label{criteria}`, `\label{crit1}`, `\label{crit2}`, `\label{crit3}`):
quantitative formulation of the three design requirements on an adaptive safeguarding tolerance
`tol : E → E → ℝ`: (1) `tol w₂ w₁` becomes arbitrarily small when `‖w₂‖ / ‖w₁‖` is small;
(2) `tol w₂ w₁ = rHat` whenever `‖w₂‖ / ‖w₁‖ ≥ rHat`; and (3) `tol (w (k + 1)) (w k) → 0`
whenever `‖w (k + 1)‖ / ‖w k‖ → 0` as `k → ∞`. -/
def SatisfiesAdaptiveCriteria (rHat : ℝ) (tol : E → E → ℝ) : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ w₂ w₁ : E,
    0 < ‖w₁‖ → ‖w₂‖ / ‖w₁‖ < δ → tol w₂ w₁ < ε) ∧
  (∀ w₂ w₁ : E, rHat ≤ ‖w₂‖ / ‖w₁‖ → tol w₂ w₁ = rHat) ∧
  (∀ w : ℕ → E,
    Filter.Tendsto (fun k : ℕ ↦ ‖w (k + 1)‖ / ‖w k‖) Filter.atTop (nhds 0) →
      Filter.Tendsto (fun k : ℕ ↦ tol (w (k + 1)) (w k)) Filter.atTop (nhds 0))

/-- Unfolding characterization of `SatisfiesAdaptiveCriteria`. -/
@[simp]
lemma satisfiesAdaptiveCriteria_iff {rHat : ℝ} {tol : E → E → ℝ} :
    SatisfiesAdaptiveCriteria rHat tol ↔
      (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ w₂ w₁ : E,
        0 < ‖w₁‖ → ‖w₂‖ / ‖w₁‖ < δ → tol w₂ w₁ < ε) ∧
      (∀ w₂ w₁ : E, rHat ≤ ‖w₂‖ / ‖w₁‖ → tol w₂ w₁ = rHat) ∧
      (∀ w : ℕ → E,
        Filter.Tendsto (fun k : ℕ ↦ ‖w (k + 1)‖ / ‖w k‖) Filter.atTop (nhds 0) →
          Filter.Tendsto (fun k : ℕ ↦ tol (w (k + 1)) (w k)) Filter.atTop (nhds 0)) :=
  Iff.rfl

end NormedSafeguarding

section HilbertSafeguarding

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Fixed-parameter $\gamma$-Safeguarded Newton-Anderson iteration $\gamma\mathrm{NA}(r)$
(Algorithm 5, `\label{alg:gsgna}`). -/
def IsGammaNASeq (f : E → E) (r : ℝ) (x : ℕ → E) : Prop :=
  IsUnit (fderiv ℝ f (x 0)) ∧ x 1 = newtonNext f (x 0) ∧
    ∀ k : ℕ, 1 ≤ k →
      let w₂ := newtonStep f (x k)
      let w₁ := newtonStep f (x (k - 1))
      IsUnit (fderiv ℝ f (x k)) ∧
        x (k + 1) = gammaSafeguardStep r (x k) (x (k - 1)) w₂ w₁ (na1Gamma w₂ w₁)

/-- Unfolding characterization of `IsGammaNASeq`. -/
@[simp]
lemma isGammaNASeq_iff {f : E → E} {r : ℝ} {x : ℕ → E} :
    IsGammaNASeq f r x ↔
      IsUnit (fderiv ℝ f (x 0)) ∧ x 1 = newtonNext f (x 0) ∧
        ∀ k : ℕ, 1 ≤ k →
          let w₂ := newtonStep f (x k)
          let w₁ := newtonStep f (x (k - 1))
          IsUnit (fderiv ℝ f (x k)) ∧
            x (k + 1) = gammaSafeguardStep r (x k) (x (k - 1)) w₂ w₁ (na1Gamma w₂ w₁) :=
  Iff.rfl

/-- Adaptive $\gamma$-Safeguarded Newton-Anderson iteration $\gamma\mathrm{NAA}(\hat{r})$
(Algorithm 7, `\label{alg:adapgsgna}`). -/
def IsAdaptiveGammaNASeq (f : E → E) (rHat : ℝ) (x : ℕ → E) : Prop :=
  IsUnit (fderiv ℝ f (x 0)) ∧ x 1 = newtonNext f (x 0) ∧
    ∀ k : ℕ, 1 ≤ k →
      let w₂ := newtonStep f (x k)
      let w₁ := newtonStep f (x (k - 1))
      IsUnit (fderiv ℝ f (x k)) ∧
        x (k + 1) = adaptiveGammaSafeguardStep rHat (x k) (x (k - 1)) w₂ w₁ (na1Gamma w₂ w₁)

/-- Unfolding characterization of `IsAdaptiveGammaNASeq`. -/
@[simp]
lemma isAdaptiveGammaNASeq_iff {f : E → E} {rHat : ℝ} {x : ℕ → E} :
    IsAdaptiveGammaNASeq f rHat x ↔
      IsUnit (fderiv ℝ f (x 0)) ∧ x 1 = newtonNext f (x 0) ∧
        ∀ k : ℕ, 1 ≤ k →
          let w₂ := newtonStep f (x k)
          let w₁ := newtonStep f (x (k - 1))
          IsUnit (fderiv ℝ f (x k)) ∧
            x (k + 1) = adaptiveGammaSafeguardStep rHat (x k) (x (k - 1)) w₂ w₁ (na1Gamma w₂ w₁) :=
  Iff.rfl

end HilbertSafeguarding

end Safeguarding

section SingularSubspaces

section LinearSubspaces

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Null space $N = \ker A$ of a continuous linear operator $A : E \toL[\mathbb{R}] E$. -/
def nullSubspace (A : E →L[ℝ] E) : Submodule ℝ E :=
  LinearMap.ker A.toLinearMap

/-- Explicit formula unfolding `nullSubspace`. -/
lemma nullSubspace_def (A : E →L[ℝ] E) :
    nullSubspace A = LinearMap.ker A.toLinearMap :=
  rfl

/-- Range space $R = \mathrm{range}\, A$ of a continuous linear operator
$A : E \toL[\mathbb{R}] E$. -/
def rangeSubspace (A : E →L[ℝ] E) : Submodule ℝ E :=
  LinearMap.range A.toLinearMap

/-- Explicit formula unfolding `rangeSubspace`. -/
lemma rangeSubspace_def (A : E →L[ℝ] E) :
    rangeSubspace A = LinearMap.range A.toLinearMap :=
  rfl

end LinearSubspaces

section FiniteDimProjections

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Orthogonal projection $P_N$ onto $N = \ker A$. -/
noncomputable def nullProj (A : E →L[ℝ] E) : E →L[ℝ] E :=
  (nullSubspace A).starProjection

/-- Explicit formula unfolding `nullProj`. -/
lemma nullProj_def (A : E →L[ℝ] E) :
    nullProj A = (nullSubspace A).starProjection :=
  rfl

/-- Orthogonal projection $P_R$ onto $R = \mathrm{range}\, A$. -/
noncomputable def rangeProj (A : E →L[ℝ] E) : E →L[ℝ] E :=
  (rangeSubspace A).starProjection

/-- Explicit formula unfolding `rangeProj`. -/
lemma rangeProj_def (A : E →L[ℝ] E) :
    rangeProj A = (rangeSubspace A).starProjection :=
  rfl

/-- Cone aspect ratio $\sigma(e) = \|P_R e\| / \|P_N e\|$. -/
noncomputable def coneRatio (A : E →L[ℝ] E) (e : E) : ℝ :=
  ‖rangeProj A e‖ / ‖nullProj A e‖

/-- Explicit formula unfolding `coneRatio`. -/
lemma coneRatio_def (A : E →L[ℝ] E) (e : E) :
    coneRatio A e = ‖rangeProj A e‖ / ‖nullProj A e‖ :=
  rfl

/-- Evaluation lemma for `coneRatio`. -/
@[simp]
lemma coneRatio_apply (A : E →L[ℝ] E) (e : E) :
    coneRatio A e = ‖rangeProj A e‖ / ‖nullProj A e‖ :=
  rfl

/-- Local singular cone
$\hat{W} = B_{\hat{\rho}}(x^*) \cap \{x : \|P_R(x - x^*)\| < \hat{\sigma} \|P_N(x - x^*)\|\}$. -/
def singularCone (A : E →L[ℝ] E) (xStar : E) (rhoHat sigmaHat : ℝ) : Set E :=
  Metric.ball xStar rhoHat ∩
    {x : E | ‖rangeProj A (x - xStar)‖ < sigmaHat * ‖nullProj A (x - xStar)‖}

/-- Explicit formula unfolding `singularCone`. -/
lemma singularCone_def (A : E →L[ℝ] E) (xStar : E) (rhoHat sigmaHat : ℝ) :
    singularCone A xStar rhoHat sigmaHat =
      Metric.ball xStar rhoHat ∩
        {x : E | ‖rangeProj A (x - xStar)‖ < sigmaHat * ‖nullProj A (x - xStar)‖} :=
  rfl

/-- Membership characterization for `singularCone`. -/
@[simp]
lemma mem_singularCone_iff {A : E →L[ℝ] E} {xStar x : E} {rhoHat sigmaHat : ℝ} :
    x ∈ singularCone A xStar rhoHat sigmaHat ↔
      dist x xStar < rhoHat ∧ ‖rangeProj A (x - xStar)‖ < sigmaHat * ‖nullProj A (x - xStar)‖ :=
  Iff.rfl

/-- Iterate cone
$W_k = B_{\|e_k\|}(x^*) \cap \{x : \|P_R(x - x^*)\| < \sigma_k \|P_N(x - x^*)\|\}$
from Theorem 3.1 (`\label{thm:convergence-chap3}`). -/
noncomputable def iterCone (A : E →L[ℝ] E) (xStar ek : E) : Set E :=
  Metric.ball xStar ‖ek‖ ∩
    {x : E | ‖rangeProj A (x - xStar)‖ < coneRatio A ek * ‖nullProj A (x - xStar)‖}

/-- Explicit formula unfolding `iterCone`. -/
lemma iterCone_def (A : E →L[ℝ] E) (xStar ek : E) :
    iterCone A xStar ek =
      Metric.ball xStar ‖ek‖ ∩
        {x : E | ‖rangeProj A (x - xStar)‖ < coneRatio A ek * ‖nullProj A (x - xStar)‖} :=
  rfl

/-- Membership characterization for `iterCone`. -/
@[simp]
lemma mem_iterCone_iff {A : E →L[ℝ] E} {xStar ek x : E} :
    x ∈ iterCone A xStar ek ↔
      dist x xStar < ‖ek‖ ∧
        ‖rangeProj A (x - xStar)‖ < coneRatio A ek * ‖nullProj A (x - xStar)‖ :=
  Iff.rfl

/-- Ambient two-regularity operator $P_N f''(x^*)(v, P_N(\cdot)) : E \toL[\mathbb{R}] E$. -/
noncomputable def twoRegularOp (f : E → E) (xStar v : E) : E →L[ℝ] E :=
  let A := fderiv ℝ f xStar
  (nullProj A).comp ((fderiv ℝ (fderiv ℝ f) xStar v).comp (nullProj A))

/-- Explicit formula unfolding `twoRegularOp`. -/
lemma twoRegularOp_def (f : E → E) (xStar v : E) :
    twoRegularOp f xStar v =
      let A := fderiv ℝ f xStar
      (nullProj A).comp ((fderiv ℝ (fderiv ℝ f) xStar v).comp (nullProj A)) :=
  rfl

/-- Evaluation lemma for `twoRegularOp`. -/
@[simp]
lemma twoRegularOp_apply (f : E → E) (xStar v u : E) :
    twoRegularOp f xStar v u =
      nullProj (fderiv ℝ f xStar)
        (fderiv ℝ (fderiv ℝ f) xStar v (nullProj (fderiv ℝ f xStar) u)) :=
  rfl

/-- Restriction of $P_N f''(x^*)(v, P_N(\cdot))$ to an endomorphism of $N = \ker f'(x^*)$,
representing $\hat{D}$ when $v = \varphi$ and $\hat{D}(x)$ when $v = P_N(x - x^*)$. -/
noncomputable def twoRegularNullOp (f : E → E) (xStar v : E) :
    nullSubspace (fderiv ℝ f xStar) →L[ℝ] nullSubspace (fderiv ℝ f xStar) :=
  ((nullSubspace (fderiv ℝ f xStar)).orthogonalProjectionOnto).comp
    ((fderiv ℝ (fderiv ℝ f) xStar v).comp (nullSubspace (fderiv ℝ f xStar)).subtypeL)

/-- Explicit formula unfolding `twoRegularNullOp`. -/
lemma twoRegularNullOp_def (f : E → E) (xStar v : E) :
    twoRegularNullOp f xStar v =
      ((nullSubspace (fderiv ℝ f xStar)).orthogonalProjectionOnto).comp
        ((fderiv ℝ (fderiv ℝ f) xStar v).comp (nullSubspace (fderiv ℝ f xStar)).subtypeL) :=
  rfl

/-- Evaluation lemma for `twoRegularNullOp`. -/
@[simp]
lemma twoRegularNullOp_apply (f : E → E) (xStar v : E)
    (u : nullSubspace (fderiv ℝ f xStar)) :
    (twoRegularNullOp f xStar v u : E) =
      nullProj (fderiv ℝ f xStar) (fderiv ℝ (fderiv ℝ f) xStar v (u : E)) :=
  rfl

/-- Null-space projected depth-$1$ Anderson weight
$\hat{\gamma} = (P_N w_{k+1})^T (P_N w_{k+1} - P_N w_k) / \|P_N w_{k+1} - P_N w_k\|^2$
from Proposition 2.1 (`\label{prop:localquad}`). -/
noncomputable def projectedNullGamma (A : E →L[ℝ] E) (w₂ w₁ : E) : ℝ :=
  na1Gamma (nullProj A w₂) (nullProj A w₁)

/-- Explicit formula unfolding `projectedNullGamma`. -/
lemma projectedNullGamma_def (A : E →L[ℝ] E) (w₂ w₁ : E) :
    projectedNullGamma A w₂ w₁ = na1Gamma (nullProj A w₂) (nullProj A w₁) :=
  rfl

/-- Evaluation lemma for `projectedNullGamma`. -/
@[simp]
lemma projectedNullGamma_apply (A : E →L[ℝ] E) (w₂ w₁ : E) :
    projectedNullGamma A w₂ w₁ = na1Gamma (nullProj A w₂) (nullProj A w₁) :=
  rfl

end FiniteDimProjections

end SingularSubspaces

end Papers.arxiv_2402_09295
