module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shigeng Sun, Jorge Nocedal, "A Trust-Region
   Algorithm for Noisy Equality Constrained Optimization", arXiv:2411.02665 (v1),
   https://arxiv.org/abs/2411.02665. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.SingularValues

/-!
# Definitions, Algorithm Specification, and Assumptions for the Noisy Byrd–Omojokun Method

Core mathematical structures, merit functions, step-acceptance criteria, parameter definitions,
critical regions, and Assumptions 1–5 for the noise-tolerant Byrd–Omojokun trust-region SQP
algorithm (`arXiv:2411.02665v1`, Sections 1–3).

## Main declarations

- **Problem & algorithm structures**: `ByrdOmojokunConstants`, `NoisyEqualityProblem`,
  `ByrdOmojokunIterate`, `IsByrdOmojokunRun`.
- **Merit functions, models, and ratios**: `meritPhi`, `noisyMeritPhi`, `rescaledMeritPhi`,
  `noisyRescaledMeritPhi`, `quadModel`, `predRed`, `vpred`, `ared`, `hpred`, `relaxedRatio`.
- **Assumptions 1–5 & null-space bases**: `HasSmoothProblem`, `HasBoundedIterates`,
  `HasBoundedGradIterates`, `HasBoundedNoise`, `HasFullRankJacobian`,
  `HasNoisyNullSpaceBasis`, `HasNullSpaceBasisBound`.
- **Convergence constants & critical regions**: `feasModelLip`, `feasErrorLevel`,
  `noiseErrorSum`, `feasStepScale`, `feasDeltaBar`, `feasChi`, `feasGamma`,
  `criticalRegionAcI`, `criticalRegionAcII`, `normalStepBound`, `predHredScale`,
  `nuBar`, `tangTheta`, `tangErrorLevel`, `tangDeltaHat`, `tangGammaBar`,
  `reducedGradNoiseBound`, `criticalRegionGZI`, `criticalRegionGZII`.

## Source correspondence

- `Noisy_BO.tex` (`arXiv:2411.02665v1`): Section 1, Section 2, Assumptions 1–5, and
  region/constant definitions.

## Formalization Notes

- See `README.md#formalization-notes` (Items 1–3): normal subproblem (eq. (10), L306) uses
  closed ball `‖v‖ ≤ ζ * Δ_k` instead of strict `<` for solution
  attainment; penalty update loop uses `pred_k < π₁ * ν_k * vpred_k` so stationary iterates
  terminate; Section 3.3 explicitly uses `‖g̃_k‖ ≤ M_g` (`HasBoundedGradIterates`), omitted from
  Assumption 2.
-/

public section

open Filter InnerProductSpace Module

namespace Papers.arxiv_2411_02665

/-! ### 1. Algorithm Constants, Problem, and Iterates -/

/-- Algorithmic constants and initial parameters for the noise-tolerant Byrd–Omojokun method
(`arXiv:2411.02665v1`, Algorithm 1 & Assumption 3). -/
@[ext]
structure ByrdOmojokunConstants where
  /-- Penalty update threshold `π₁ ∈ (0, 1)`. -/
  pi1 : ℝ
  /-- Step acceptance threshold `π₀ ∈ (0, 1)`. -/
  pi0 : ℝ
  /-- Normal-step trust-region contraction factor `ζ ∈ (0, 1)`. -/
  zeta : ℝ
  /-- Trust-region expansion / penalty-growth factor `τ > 1`. -/
  tau : ℝ
  /-- Initial penalty parameter `ν₋₁ > 0`. -/
  nuInit : ℝ
  /-- Initial trust-region radius `Δ₀ > 0`. -/
  delta0 : ℝ
  /-- Upper bound `ε_f ≥ 0` on objective evaluation noise. -/
  epsF : ℝ
  /-- Upper bound `ε_c ≥ 0` on constraint evaluation noise. -/
  epsC : ℝ
  /-- Upper bound `ε_g ≥ 0` on gradient evaluation noise. -/
  epsG : ℝ
  /-- Upper bound `ε_A ≥ 0` on Jacobian evaluation noise. -/
  epsA : ℝ
  pi1_pos : 0 < pi1
  pi1_lt_one : pi1 < 1
  pi0_pos : 0 < pi0
  pi0_lt_one : pi0 < 1
  zeta_pos : 0 < zeta
  zeta_lt_one : zeta < 1
  tau_gt_one : 1 < tau
  nuInit_pos : 0 < nuInit
  delta0_pos : 0 < delta0
  epsF_nonneg : 0 ≤ epsF
  epsC_nonneg : 0 ≤ epsC
  epsG_nonneg : 0 ≤ epsG
  epsA_nonneg : 0 ≤ epsA

/-- Relaxation parameter `ξ = 2 / (1 - π₀)` in Algorithm 1. -/
noncomputable def ByrdOmojokunConstants.xi (C : ByrdOmojokunConstants) : ℝ :=
  2 / (1 - C.pi0)

theorem ByrdOmojokunConstants.xi_def (C : ByrdOmojokunConstants) :
    C.xi = 2 / (1 - C.pi0) := by
  unfold ByrdOmojokunConstants.xi
  rfl

lemma ByrdOmojokunConstants.xi_pos (C : ByrdOmojokunConstants) : 0 < C.xi := by
  rw [ByrdOmojokunConstants.xi_def]
  have h : 0 < 1 - C.pi0 := sub_pos.mpr C.pi0_lt_one
  positivity

lemma ByrdOmojokunConstants.two_div_xi (C : ByrdOmojokunConstants) :
    2 / C.xi = 1 - C.pi0 := by
  rw [ByrdOmojokunConstants.xi_def]
  have h : 1 - C.pi0 ≠ 0 := (sub_pos.mpr C.pi0_lt_one).ne'
  field_simp [h]

lemma ByrdOmojokunConstants.tau_pos (C : ByrdOmojokunConstants) : 0 < C.tau :=
  zero_lt_one.trans C.tau_gt_one

lemma ByrdOmojokunConstants.tau_sub_one_pos (C : ByrdOmojokunConstants) : 0 < C.tau - 1 :=
  sub_pos.mpr C.tau_gt_one

lemma ByrdOmojokunConstants.one_sub_zeta_pos (C : ByrdOmojokunConstants) : 0 < 1 - C.zeta :=
  sub_pos.mpr C.zeta_lt_one

lemma ByrdOmojokunConstants.one_sub_pi1_pos (C : ByrdOmojokunConstants) : 0 < 1 - C.pi1 :=
  sub_pos.mpr C.pi1_lt_one

/-- Equality-constrained optimization problem `min f(x) s.t. c(x) = 0` together with noisy
evaluation maps `f̃, c̃, g̃, Ã` on real inner product spaces `E`, `F`. -/
structure NoisyEqualityProblem (E F : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] where
  /-- Exact objective function `f : E → ℝ`. -/
  f : E → ℝ
  /-- Exact constraint map `c : E → F`. -/
  c : E → F
  /-- Noisy objective evaluation `f̃ : E → ℝ`. -/
  fTilde : E → ℝ
  /-- Noisy constraint evaluation `c̃ : E → F`. -/
  cTilde : E → F
  /-- Noisy gradient evaluation `g̃ : E → E`. -/
  gTilde : E → E
  /-- Noisy Jacobian evaluation `Ã : E → (E →L[ℝ] F)`. -/
  ATilde : E → (E →L[ℝ] F)

/-- Objective noise `δ_f(x) = f̃(x) - f(x)`. -/
def NoisyEqualityProblem.deltaF {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (P : NoisyEqualityProblem E F) (x : E) : ℝ :=
  P.fTilde x - P.f x

@[simp]
lemma NoisyEqualityProblem.deltaF_apply {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (P : NoisyEqualityProblem E F) (x : E) :
    P.deltaF x = P.fTilde x - P.f x := by
  unfold NoisyEqualityProblem.deltaF
  rfl

/-- Constraint noise `δ_c(x) = c̃(x) - c(x)`. -/
def NoisyEqualityProblem.deltaC {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (P : NoisyEqualityProblem E F) (x : E) : F :=
  P.cTilde x - P.c x

@[simp]
lemma NoisyEqualityProblem.deltaC_apply {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (P : NoisyEqualityProblem E F) (x : E) :
    P.deltaC x = P.cTilde x - P.c x := by
  unfold NoisyEqualityProblem.deltaC
  rfl

/-- Gradient noise `δ_g(x) = g̃(x) - ∇ f(x)`. -/
noncomputable def NoisyEqualityProblem.deltaG {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (P : NoisyEqualityProblem E F) (x : E) : E :=
  P.gTilde x - gradient P.f x

@[simp]
lemma NoisyEqualityProblem.deltaG_apply {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (P : NoisyEqualityProblem E F) (x : E) :
    P.deltaG x = P.gTilde x - gradient P.f x := by
  unfold NoisyEqualityProblem.deltaG
  rfl

/-- Jacobian noise `δ_A(x) = Ã(x) - D c(x)`. -/
noncomputable def NoisyEqualityProblem.deltaA {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (P : NoisyEqualityProblem E F) (x : E) : E →L[ℝ] F :=
  P.ATilde x - fderiv ℝ P.c x

@[simp]
lemma NoisyEqualityProblem.deltaA_apply {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (P : NoisyEqualityProblem E F) (x : E) :
    P.deltaA x = P.ATilde x - fderiv ℝ P.c x := by
  unfold NoisyEqualityProblem.deltaA
  rfl

/-- Sequence of iterates, Hessian approximations, steps, penalty parameters, and trust-region
radii generated along a run of Algorithm 1. -/
structure ByrdOmojokunIterate (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  /-- Primal iterates `x_k`. -/
  x : ℕ → E
  /-- Symmetric Hessian approximations `W̃_k`. -/
  W : ℕ → (E →L[ℝ] E)
  /-- Normal steps `v_k`. -/
  v : ℕ → E
  /-- Full steps `p_k`. -/
  p : ℕ → E
  /-- Penalty parameters `ν_k`. -/
  nu : ℕ → ℝ
  /-- Trust-region radii `Δ_k`. -/
  delta : ℕ → ℝ

/-! ### 2. Merit Functions, Models, and Step Reductions -/

section MeritDefs

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Exact nonsmooth merit function `φ(x, ν) = f(x) + ν * ‖c(x)‖`. -/
noncomputable def meritPhi (P : NoisyEqualityProblem E F) (x : E) (nu : ℝ) : ℝ :=
  P.f x + nu * ‖P.c x‖

@[simp]
lemma meritPhi_apply (P : NoisyEqualityProblem E F) (x : E) (nu : ℝ) :
    meritPhi P x nu = P.f x + nu * ‖P.c x‖ := by
  unfold meritPhi
  rfl

/-- Noisy nonsmooth merit function `φ̃(x, ν) = f̃(x) + ν * ‖c̃(x)‖`. -/
noncomputable def noisyMeritPhi (P : NoisyEqualityProblem E F) (x : E) (nu : ℝ) : ℝ :=
  P.fTilde x + nu * ‖P.cTilde x‖

@[simp]
lemma noisyMeritPhi_apply (P : NoisyEqualityProblem E F) (x : E) (nu : ℝ) :
    noisyMeritPhi P x nu = P.fTilde x + nu * ‖P.cTilde x‖ := by
  unfold noisyMeritPhi
  rfl

/-- Rescaled exact merit function `Φ(x, ν) = (1 / ν) * f(x) + ‖c(x)‖`. -/
noncomputable def rescaledMeritPhi (P : NoisyEqualityProblem E F) (x : E) (nu : ℝ) : ℝ :=
  (1 / nu) * P.f x + ‖P.c x‖

@[simp]
lemma rescaledMeritPhi_apply (P : NoisyEqualityProblem E F) (x : E) (nu : ℝ) :
    rescaledMeritPhi P x nu = (1 / nu) * P.f x + ‖P.c x‖ := by
  unfold rescaledMeritPhi
  rfl

/-- Rescaled noisy merit function `Φ̃(x, ν) = (1 / ν) * f̃(x) + ‖c̃(x)‖`. -/
noncomputable def noisyRescaledMeritPhi (P : NoisyEqualityProblem E F) (x : E) (nu : ℝ) : ℝ :=
  (1 / nu) * P.fTilde x + ‖P.cTilde x‖

@[simp]
lemma noisyRescaledMeritPhi_apply (P : NoisyEqualityProblem E F) (x : E) (nu : ℝ) :
    noisyRescaledMeritPhi P x nu = (1 / nu) * P.fTilde x + ‖P.cTilde x‖ := by
  unfold noisyRescaledMeritPhi
  rfl

/-- Local model `m_k(p) = f̃(x_k) + ⟪p, g̃(x_k)⟫ + (1/2) * ⟪p, W̃_k p⟫ + ν * ‖Ã_k p + c̃_k‖`. -/
noncomputable def quadModel (P : NoisyEqualityProblem E F) (W : E →L[ℝ] E)
    (x p : E) (nu : ℝ) : ℝ :=
  P.fTilde x + inner ℝ p (P.gTilde x) + (1 / 2 : ℝ) * inner ℝ p (W p) +
    nu * ‖P.ATilde x p + P.cTilde x‖

@[simp]
lemma quadModel_apply (P : NoisyEqualityProblem E F) (W : E →L[ℝ] E) (x p : E) (nu : ℝ) :
    quadModel P W x p nu =
      P.fTilde x + inner ℝ p (P.gTilde x) + (1 / 2 : ℝ) * inner ℝ p (W p) +
        nu * ‖P.ATilde x p + P.cTilde x‖ := by
  unfold quadModel
  rfl

/-- Normal feasibility predicted reduction `vpred_k(p) = ‖c̃(x_k)‖ - ‖Ã(x_k) p + c̃(x_k)‖`. -/
noncomputable def vpred (P : NoisyEqualityProblem E F) (x p : E) : ℝ :=
  ‖P.cTilde x‖ - ‖P.ATilde x p + P.cTilde x‖

@[simp]
lemma vpred_apply (P : NoisyEqualityProblem E F) (x p : E) :
    vpred P x p = ‖P.cTilde x‖ - ‖P.ATilde x p + P.cTilde x‖ := by
  unfold vpred
  rfl

/-- Predicted reduction `pred_k(p, ν) = m_k(0) - m_k(p)` of the merit model. -/
noncomputable def predRed (P : NoisyEqualityProblem E F) (W : E →L[ℝ] E)
    (x p : E) (nu : ℝ) : ℝ :=
  quadModel P W x 0 nu - quadModel P W x p nu

@[simp]
lemma predRed_apply (P : NoisyEqualityProblem E F) (W : E →L[ℝ] E) (x p : E) (nu : ℝ) :
    predRed P W x p nu = quadModel P W x 0 nu - quadModel P W x p nu := by
  unfold predRed
  rfl

/-- Actual reduction `ared_k(p, ν) = φ̃(x_k, ν) - φ̃(x_k + p, ν)` of the noisy merit function. -/
noncomputable def ared (P : NoisyEqualityProblem E F) (x p : E) (nu : ℝ) : ℝ :=
  noisyMeritPhi P x nu - noisyMeritPhi P (x + p) nu

@[simp]
lemma ared_apply (P : NoisyEqualityProblem E F) (x p : E) (nu : ℝ) :
    ared P x p nu = noisyMeritPhi P x nu - noisyMeritPhi P (x + p) nu := by
  unfold ared
  rfl

/-- Tangential predicted reduction
`hpred_k(v, h) = -⟪g̃(x_k) + W̃_k v, h⟫ - (1/2) * ⟪h, W̃_k h⟫`. -/
noncomputable def hpred (P : NoisyEqualityProblem E F) (W : E →L[ℝ] E) (x v h : E) : ℝ :=
  -inner ℝ (P.gTilde x + W v) h - (1 / 2 : ℝ) * inner ℝ h (W h)

@[simp]
lemma hpred_apply (P : NoisyEqualityProblem E F) (W : E →L[ℝ] E) (x v h : E) :
    hpred P W x v h = -inner ℝ (P.gTilde x + W v) h - (1 / 2 : ℝ) * inner ℝ h (W h) := by
  unfold hpred
  rfl

/-- Relaxed trust-region step-acceptance ratio
`ρ_k = (ared_k + ξ (ε_f + ν_k ε_c)) / (pred_k + ξ (ε_f + ν_k ε_c))`. -/
noncomputable def relaxedRatio (C : ByrdOmojokunConstants) (P : NoisyEqualityProblem E F)
    (W : E →L[ℝ] E) (x p : E) (nu : ℝ) : ℝ :=
  (ared P x p nu + C.xi * (C.epsF + nu * C.epsC)) /
    (predRed P W x p nu + C.xi * (C.epsF + nu * C.epsC))

@[simp]
lemma relaxedRatio_apply (C : ByrdOmojokunConstants) (P : NoisyEqualityProblem E F)
    (W : E →L[ℝ] E) (x p : E) (nu : ℝ) :
    relaxedRatio C P W x p nu =
      (ared P x p nu + C.xi * (C.epsF + nu * C.epsC)) /
        (predRed P W x p nu + C.xi * (C.epsF + nu * C.epsC)) := by
  unfold relaxedRatio
  rfl

lemma predRed_eq_vpred_sub (P : NoisyEqualityProblem E F) (W : E →L[ℝ] E) (x p : E) (nu : ℝ) :
    predRed P W x p nu =
      -inner ℝ p (P.gTilde x) - (1 / 2 : ℝ) * inner ℝ p (W p) + nu * vpred P x p := by
  rw [predRed_apply, quadModel_apply, quadModel_apply, vpred_apply]
  simp only [inner_zero_left, map_zero, inner_zero_right, mul_zero, add_zero, zero_add]
  ring

lemma predRed_eq_vpred_add_hpred (P : NoisyEqualityProblem E F) {W : E →L[ℝ] E}
    (hW : (W : E →ₗ[ℝ] E).IsSymmetric) (x v h : E) (nu : ℝ) :
    predRed P W x (v + h) nu =
      nu * vpred P x (v + h) + hpred P W x v h -
        inner ℝ v (P.gTilde x) - (1 / 2 : ℝ) * inner ℝ v (W v) := by
  rw [predRed_eq_vpred_sub, hpred_apply, inner_add_left, inner_add_left, map_add, inner_add_right,
    inner_add_right, inner_add_left]
  have hsym : inner ℝ v (W h) = inner ℝ (W v) h := (hW v h).symm
  have hg : inner ℝ h (P.gTilde x) = inner ℝ (P.gTilde x) h := real_inner_comm _ _
  have hhw : inner ℝ (W v) h = inner ℝ h (W v) := real_inner_comm _ _
  rw [hsym, hg, hhw]
  ring

end MeritDefs

/-! ### 3. Algorithm 1 Run Predicate -/

section AlgoRun

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Previous penalty parameter `ν_{k-1}` with `ν_{-1} = C.nuInit`. -/
def prevNu (C : ByrdOmojokunConstants) (nu : ℕ → ℝ) : ℕ → ℝ
  | 0 => C.nuInit
  | k + 1 => nu k

@[simp]
lemma prevNu_zero (C : ByrdOmojokunConstants) (nu : ℕ → ℝ) :
    prevNu C nu 0 = C.nuInit := by
  unfold prevNu
  rfl

@[simp]
lemma prevNu_succ (C : ByrdOmojokunConstants) (nu : ℕ → ℝ) (k : ℕ) :
    prevNu C nu (k + 1) = nu k := by
  unfold prevNu
  rfl

/-- Exact specification of a sequence generated by Algorithm 1 (`arXiv:2411.02665v1`):
symmetric Hessian approximations `W_k`, exact normal steps `v_k ∈ range(Ã_k^*)` minimizing
`‖Ã_k v + c̃_k‖` over `‖v‖ ≤ ζ Δ_k`, exact full steps `p_k` minimizing the quadratic model
subject to `Ã_k p = Ã_k v_k` and `‖p‖ ≤ Δ_k`, geometric penalty parameter updates
`ν_k = τ^m ν_{k-1}` achieving `pred_k ≥ π₁ ν_k vpred_k` minimally, and relaxed ratio
step acceptance / trust-region updates starting at `Δ₀`. -/
structure IsByrdOmojokunRun (C : ByrdOmojokunConstants) (P : NoisyEqualityProblem E F)
    (it : ByrdOmojokunIterate E) : Prop where
  delta_init : it.delta 0 = C.delta0
  W_symm : ∀ k, (it.W k : E →ₗ[ℝ] E).IsSymmetric
  v_norm : ∀ k, ‖it.v k‖ ≤ C.zeta * it.delta k
  v_mem_range_adjoint : ∀ k, it.v k ∈ LinearMap.range ((P.ATilde (it.x k)).adjoint : F →ₗ[ℝ] E)
  v_opt : ∀ k (v : E), ‖v‖ ≤ C.zeta * it.delta k →
    ‖P.ATilde (it.x k) (it.v k) + P.cTilde (it.x k)‖ ≤
      ‖P.ATilde (it.x k) v + P.cTilde (it.x k)‖
  p_eq_lin : ∀ k, P.ATilde (it.x k) (it.p k) = P.ATilde (it.x k) (it.v k)
  p_norm : ∀ k, ‖it.p k‖ ≤ it.delta k
  p_opt : ∀ k (p : E), P.ATilde (it.x k) p = P.ATilde (it.x k) (it.v k) → ‖p‖ ≤ it.delta k →
    inner ℝ (it.p k) (P.gTilde (it.x k)) + (1 / 2 : ℝ) * inner ℝ (it.p k) (it.W k (it.p k)) ≤
      inner ℝ p (P.gTilde (it.x k)) + (1 / 2 : ℝ) * inner ℝ p (it.W k p)
  nu_update : ∀ k, ∃ m : ℕ,
    it.nu k = C.tau ^ m * prevNu C it.nu k ∧
    C.pi1 * it.nu k * vpred P (it.x k) (it.p k) ≤
      predRed P (it.W k) (it.x k) (it.p k) (it.nu k) ∧
    ∀ j : ℕ, j < m →
      predRed P (it.W k) (it.x k) (it.p k) (C.tau ^ j * prevNu C it.nu k) <
        C.pi1 * (C.tau ^ j * prevNu C it.nu k) * vpred P (it.x k) (it.p k)
  step_update : ∀ k,
    let rho := relaxedRatio C P (it.W k) (it.x k) (it.p k) (it.nu k)
    (C.pi0 < rho ∧ it.x (k + 1) = it.x k + it.p k ∧ it.delta (k + 1) = C.tau * it.delta k) ∨
      (rho ≤ C.pi0 ∧ it.x (k + 1) = it.x k ∧ it.delta (k + 1) = it.delta k / C.tau)

lemma IsByrdOmojokunRun.delta_pos {C : ByrdOmojokunConstants} {P : NoisyEqualityProblem E F}
    {it : ByrdOmojokunIterate E} (h : IsByrdOmojokunRun C P it) (k : ℕ) :
    0 < it.delta k := by
  induction k with
  | zero => rw [h.delta_init]; exact C.delta0_pos
  | succ k ih =>
    rcases h.step_update k with ⟨_, _, hδ⟩ | ⟨_, _, hδ⟩
    · rw [hδ]; exact mul_pos C.tau_pos ih
    · rw [hδ]; exact div_pos ih C.tau_pos

lemma IsByrdOmojokunRun.nu_pos {C : ByrdOmojokunConstants} {P : NoisyEqualityProblem E F}
    {it : ByrdOmojokunIterate E} (h : IsByrdOmojokunRun C P it) (k : ℕ) :
    0 < it.nu k := by
  induction k with
  | zero =>
    obtain ⟨m, hm, _, _⟩ := h.nu_update 0
    rw [hm, prevNu_zero]
    exact mul_pos (pow_pos C.tau_pos m) C.nuInit_pos
  | succ k ih =>
    obtain ⟨m, hm, _, _⟩ := h.nu_update (k + 1)
    rw [hm, prevNu_succ]
    exact mul_pos (pow_pos C.tau_pos m) ih

lemma IsByrdOmojokunRun.nu_le_succ {C : ByrdOmojokunConstants} {P : NoisyEqualityProblem E F}
    {it : ByrdOmojokunIterate E} (h : IsByrdOmojokunRun C P it) (k : ℕ) :
    it.nu k ≤ it.nu (k + 1) := by
  obtain ⟨m, hm, _, _⟩ := h.nu_update (k + 1)
  rw [hm, prevNu_succ]
  have h1 : 1 ≤ C.tau ^ m := one_le_pow₀ C.tau_gt_one.le
  exact le_mul_of_one_le_left (h.nu_pos k).le h1

lemma IsByrdOmojokunRun.nu_mono {C : ByrdOmojokunConstants} {P : NoisyEqualityProblem E F}
    {it : ByrdOmojokunIterate E} (h : IsByrdOmojokunRun C P it) :
    Monotone it.nu :=
  monotone_nat_of_le_succ h.nu_le_succ

lemma IsByrdOmojokunRun.nu_zero_le {C : ByrdOmojokunConstants} {P : NoisyEqualityProblem E F}
    {it : ByrdOmojokunIterate E} (h : IsByrdOmojokunRun C P it) (k : ℕ) :
    it.nu 0 ≤ it.nu k :=
  h.nu_mono (Nat.zero_le k)

lemma IsByrdOmojokunRun.vpred_nonneg {C : ByrdOmojokunConstants} {P : NoisyEqualityProblem E F}
    {it : ByrdOmojokunIterate E} (h : IsByrdOmojokunRun C P it) (k : ℕ) :
    0 ≤ vpred P (it.x k) (it.p k) := by
  rw [vpred_apply, h.p_eq_lin k]
  have h0 : ‖(0 : E)‖ ≤ C.zeta * it.delta k := by
    rw [norm_zero]
    exact mul_nonneg C.zeta_pos.le (h.delta_pos k).le
  have hle := h.v_opt k 0 h0
  rw [map_zero, zero_add] at hle
  exact sub_nonneg.mpr hle

lemma IsByrdOmojokunRun.pred_ge_pi1_nu_vpred {C : ByrdOmojokunConstants}
    {P : NoisyEqualityProblem E F} {it : ByrdOmojokunIterate E}
    (h : IsByrdOmojokunRun C P it) (k : ℕ) :
    C.pi1 * it.nu k * vpred P (it.x k) (it.p k) ≤
      predRed P (it.W k) (it.x k) (it.p k) (it.nu k) :=
  (h.nu_update k).choose_spec.2.1

lemma IsByrdOmojokunRun.pred_nonneg {C : ByrdOmojokunConstants} {P : NoisyEqualityProblem E F}
    {it : ByrdOmojokunIterate E} (h : IsByrdOmojokunRun C P it) (k : ℕ) :
    0 ≤ predRed P (it.W k) (it.x k) (it.p k) (it.nu k) := by
  have h1 := h.pred_ge_pi1_nu_vpred k
  have h2 : 0 ≤ C.pi1 * it.nu k * vpred P (it.x k) (it.p k) :=
    mul_nonneg (mul_nonneg C.pi1_pos.le (h.nu_pos k).le) (h.vpred_nonneg k)
  exact h2.trans h1

lemma IsByrdOmojokunRun.norm_step_le_delta {C : ByrdOmojokunConstants}
    {P : NoisyEqualityProblem E F} {it : ByrdOmojokunIterate E}
    (h : IsByrdOmojokunRun C P it) (k : ℕ) :
    ‖it.x (k + 1) - it.x k‖ ≤ it.delta k := by
  rcases h.step_update k with ⟨_, hx, _⟩ | ⟨_, hx, _⟩
  · rw [hx, add_sub_cancel_left]; exact h.p_norm k
  · rw [hx, sub_self, norm_zero]; exact (h.delta_pos k).le

lemma IsByrdOmojokunRun.hpred_nonneg {C : ByrdOmojokunConstants} {P : NoisyEqualityProblem E F}
    {it : ByrdOmojokunIterate E} (h : IsByrdOmojokunRun C P it) (k : ℕ) :
    0 ≤ hpred P (it.W k) (it.x k) (it.v k) (it.p k - it.v k) := by
  have hp_opt := h.p_opt k (it.v k) rfl (by
    calc ‖it.v k‖ ≤ C.zeta * it.delta k := h.v_norm k
      _ ≤ 1 * it.delta k := mul_le_mul_of_nonneg_right C.zeta_lt_one.le (h.delta_pos k).le
      _ = it.delta k := one_mul _)
  rw [hpred_apply]
  have hid :
      inner ℝ (P.gTilde (it.x k) + it.W k (it.v k)) (it.p k - it.v k) +
        (1 / 2 : ℝ) * inner ℝ (it.p k - it.v k) (it.W k (it.p k - it.v k)) =
      (inner ℝ (it.p k) (P.gTilde (it.x k)) + (1 / 2 : ℝ) * inner ℝ (it.p k) (it.W k (it.p k))) -
      (inner ℝ (it.v k) (P.gTilde (it.x k)) +
        (1 / 2 : ℝ) * inner ℝ (it.v k) (it.W k (it.v k))) := by
    have hsym : ⟪it.v k, (it.W k) (it.p k)⟫_ℝ = ⟪(it.W k) (it.v k), it.p k⟫_ℝ :=
      (h.W_symm k (it.v k) (it.p k)).symm
    rw [inner_add_left, inner_sub_right, inner_sub_right, map_sub, inner_sub_left, inner_sub_right,
      inner_sub_right, real_inner_comm (P.gTilde (it.x k)) (it.p k),
      real_inner_comm (P.gTilde (it.x k)) (it.v k),
      real_inner_comm ((it.W k) (it.v k)) (it.p k),
      real_inner_comm ((it.W k) (it.v k)) (it.v k), hsym]
    ring
  linarith

end AlgoRun

/-! ### 4. Assumptions 1–5 -/

section Assumptions

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **Assumption 1**: `f` and `c` are differentiable with `L_f`-Lipschitz gradient and
`L_c`-Lipschitz Fréchet derivative, with `0 ≤ L_f` and `0 ≤ L_c`. -/
structure HasSmoothProblem [CompleteSpace E] (P : NoisyEqualityProblem E F) (Lf Lc : ℝ) : Prop where
  Lf_nonneg : 0 ≤ Lf
  Lc_nonneg : 0 ≤ Lc
  f_diff : Differentiable ℝ P.f
  c_diff : Differentiable ℝ P.c
  grad_lip : ∀ x y : E, ‖gradient P.f x - gradient P.f y‖ ≤ Lf * ‖x - y‖
  jac_lip : ∀ x y : E, ‖fderiv ℝ P.c x - fderiv ℝ P.c y‖ ≤ Lc * ‖x - y‖

/-- **Assumption 2**: Uniform bounds `‖Ã_k‖ ≤ M_A`, `‖W̃_k‖ ≤ M_W`, `‖c̃_k‖ ≤ M_c`, and lower
boundedness of `{f̃(x_k)}` (`Noisy_BO.tex` `\label{constants}`, L420–423). -/
structure HasBoundedIterates (P : NoisyEqualityProblem E F) (it : ByrdOmojokunIterate E)
    (MA MW Mc fMin : ℝ) : Prop where
  MA_nonneg : 0 ≤ MA
  MW_nonneg : 0 ≤ MW
  Mc_nonneg : 0 ≤ Mc
  A_bound : ∀ k, ‖P.ATilde (it.x k)‖ ≤ MA
  W_bound : ∀ k, ‖it.W k‖ ≤ MW
  c_bound : ∀ k, ‖P.cTilde (it.x k)‖ ≤ Mc
  f_bddBelow : ∀ k, fMin ≤ P.fTilde (it.x k)

/-- **Gradient-Bounded Iterates**: Uniform upper bound `‖g̃(x_k)‖ ≤ M_g` used in Lemma 8
(`\label{pred_hred}`, `Noisy_BO.tex` L1483, L1498) and downstream optimality bounds, omitted
from Assumption 2 in the source. -/
structure HasBoundedGradIterates (P : NoisyEqualityProblem E F) (it : ByrdOmojokunIterate E)
    (Mg : ℝ) : Prop where
  Mg_nonneg : 0 ≤ Mg
  g_bound : ∀ k, ‖P.gTilde (it.x k)‖ ≤ Mg

/-- **Assumption 3**: Pointwise uniform noise bounds `|δ_f(x)| ≤ ε_f`, `‖δ_c(x)‖ ≤ ε_c`,
`‖δ_g(x)‖ ≤ ε_g`, `‖δ_A(x)‖ ≤ ε_A` for all `x ∈ E`. -/
structure HasBoundedNoise [CompleteSpace E] (C : ByrdOmojokunConstants)
    (P : NoisyEqualityProblem E F) : Prop where
  deltaF_bound : ∀ x : E, |P.deltaF x| ≤ C.epsF
  deltaC_bound : ∀ x : E, ‖P.deltaC x‖ ≤ C.epsC
  deltaG_bound : ∀ x : E, ‖P.deltaG x‖ ≤ C.epsG
  deltaA_bound : ∀ x : E, ‖P.deltaA x‖ ≤ C.epsA

/-- **Assumption 4**: Full row-rank conditioning of `{Ã_k}`, i.e., all `dim F` singular values of
`Ã_k` are bounded below by `σ_min > 0` and above by `σ_max` (`σ_min ≤ σ_max`). -/
structure HasFullRankJacobian [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (P : NoisyEqualityProblem E F) (it : ByrdOmojokunIterate E) (sigmaMin sigmaMax : ℝ) : Prop where
  sigmaMin_pos : 0 < sigmaMin
  sigmaMin_le_sigmaMax : sigmaMin ≤ sigmaMax
  singularValues_ge : ∀ k (i : ℕ), i < Module.finrank ℝ F →
    sigmaMin ≤ (P.ATilde (it.x k) : E →ₗ[ℝ] F).singularValues i
  norm_le : ∀ k, ‖P.ATilde (it.x k)‖ ≤ sigmaMax

/-- Orthonormal null-space basis `Z̃(x) : K →L[ℝ] E` whose range equals `ker(Ã(x))`
(`Noisy_BO.tex` Section 3.3, L1172), without Assumption 5. -/
structure HasNoisyNullSpaceBasis {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (P : NoisyEqualityProblem E F) (ZTilde : E → (K →L[ℝ] E)) : Prop where
  ZTilde_isometry : ∀ x (d : K), ‖ZTilde x d‖ = ‖d‖
  ZTilde_range : ∀ x, LinearMap.range (ZTilde x : K →ₗ[ℝ] E) =
    LinearMap.ker (P.ATilde x : E →ₗ[ℝ] F)

lemma HasNoisyNullSpaceBasis.ZTilde_norm_le_one {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℝ K] {P : NoisyEqualityProblem E F} {ZTilde : E → (K →L[ℝ] E)}
    (hZT : HasNoisyNullSpaceBasis P ZTilde) (x : E) :
    ‖ZTilde x‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun d ↦ by
    rw [one_mul, hZT.ZTilde_isometry x d]

/-- **Assumption 5**: Isometric null-space basis maps `Z(x), Z̃(x) : K →L[ℝ] E` whose ranges
equal `ker(D c(x))` and `ker(Ã(x))`, satisfying `‖Z̃(x) - Z(x)‖ ≤ ε_Z` (`Noisy_BO.tex` L1773). -/
structure HasNullSpaceBasisBound {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (P : NoisyEqualityProblem E F) (Z ZTilde : E → (K →L[ℝ] E)) (epsZ : ℝ) : Prop where
  epsZ_nonneg : 0 ≤ epsZ
  Z_isometry : ∀ x (d : K), ‖Z x d‖ = ‖d‖
  ZTilde_isometry : ∀ x (d : K), ‖ZTilde x d‖ = ‖d‖
  Z_range : ∀ x, LinearMap.range (Z x : K →ₗ[ℝ] E) = LinearMap.ker (fderiv ℝ P.c x : E →ₗ[ℝ] F)
  ZTilde_range : ∀ x, LinearMap.range (ZTilde x : K →ₗ[ℝ] E) =
    LinearMap.ker (P.ATilde x : E →ₗ[ℝ] F)
  deltaZ_bound : ∀ x, ‖ZTilde x - Z x‖ ≤ epsZ

lemma HasNullSpaceBasisBound.Z_norm_le_one {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℝ K] {P : NoisyEqualityProblem E F} {Z ZTilde : E → (K →L[ℝ] E)}
    {epsZ : ℝ} (hZ : HasNullSpaceBasisBound P Z ZTilde epsZ) (x : E) :
    ‖Z x‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun d ↦ by
    rw [one_mul, hZ.Z_isometry x d]

lemma HasNullSpaceBasisBound.toHasNoisyNullSpaceBasis {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℝ K] {P : NoisyEqualityProblem E F} {Z ZTilde : E → (K →L[ℝ] E)}
    {epsZ : ℝ} (hZ : HasNullSpaceBasisBound P Z ZTilde epsZ) :
    HasNoisyNullSpaceBasis P ZTilde where
  ZTilde_isometry := hZ.ZTilde_isometry
  ZTilde_range := hZ.ZTilde_range

lemma HasNullSpaceBasisBound.ZTilde_norm_le_one {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℝ K] {P : NoisyEqualityProblem E F} {Z ZTilde : E → (K →L[ℝ] E)}
    {epsZ : ℝ} (hZ : HasNullSpaceBasisBound P Z ZTilde epsZ) (x : E) :
    ‖ZTilde x‖ ≤ 1 :=
  hZ.toHasNoisyNullSpaceBasis.ZTilde_norm_le_one x

end Assumptions

/-! ### 5. Convergence Constants and Critical Regions -/

section ConstantsAndRegions

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- `M_L(ν) = max (L_f + M_W) (ν * L_c)` (`Noisy_BO.tex` `\label{def_ML}`, L473). -/
noncomputable def feasModelLip (Lf MW Lc nu : ℝ) : ℝ :=
  max (Lf + MW) (nu * Lc)

theorem feasModelLip_def (Lf MW Lc nu : ℝ) :
    feasModelLip Lf MW Lc nu = max (Lf + MW) (nu * Lc) := by
  unfold feasModelLip
  rfl

/-- Feasibility noise threshold `E_v(ν) = (ξ * M_c / (π₁ * ζ)) * (ε_g / ν + ε_A)`
(`Noisy_BO.tex` `\label{defi1}`, L500). -/
noncomputable def feasErrorLevel (C : ByrdOmojokunConstants) (Mc nu : ℝ) : ℝ :=
  (C.xi * Mc / (C.pi1 * C.zeta)) * (C.epsG / nu + C.epsA)

theorem feasErrorLevel_def (C : ByrdOmojokunConstants) (Mc nu : ℝ) :
    feasErrorLevel C Mc nu = (C.xi * Mc / (C.pi1 * C.zeta)) * (C.epsG / nu + C.epsA) := by
  unfold feasErrorLevel
  rfl

/-- Combined rescaled noise error `e(ν) = ε_f / ν + ε_c` (`Noisy_BO.tex` `\label{defi1}`, L502). -/
noncomputable def noiseErrorSum (C : ByrdOmojokunConstants) (nu : ℝ) : ℝ :=
  C.epsF / nu + C.epsC

theorem noiseErrorSum_def (C : ByrdOmojokunConstants) (nu : ℝ) :
    noiseErrorSum C nu = C.epsF / nu + C.epsC := by
  unfold noiseErrorSum
  rfl

/-- Scale `M = max ((L_f + M_W) / ν₀) (max L_c (M_A^2))` (`Noisy_BO.tex` L519). -/
noncomputable def feasStepScale (Lf MW Lc MA nu0 : ℝ) : ℝ :=
  max ((Lf + MW) / nu0) (max Lc (MA ^ 2))

theorem feasStepScale_def (Lf MW Lc MA nu0 : ℝ) :
    feasStepScale Lf MW Lc MA nu0 = max ((Lf + MW) / nu0) (max Lc (MA ^ 2)) := by
  unfold feasStepScale
  rfl

/-- Feasibility trust-region threshold `Δ̄(γ)` (`Noisy_BO.tex` `\label{def_bar_del}`, L517). -/
noncomputable def feasDeltaBar (C : ByrdOmojokunConstants) (Lf MW Lc MA Mc nu0 gamma : ℝ) : ℝ :=
  (C.pi1 * C.zeta / (C.xi * max 1 Mc * feasStepScale Lf MW Lc MA nu0)) * gamma

theorem feasDeltaBar_def (C : ByrdOmojokunConstants) (Lf MW Lc MA Mc nu0 gamma : ℝ) :
    feasDeltaBar C Lf MW Lc MA Mc nu0 gamma =
      (C.pi1 * C.zeta / (C.xi * max 1 Mc * feasStepScale Lf MW Lc MA nu0)) * gamma := by
  unfold feasDeltaBar
  rfl

/-- Constant `χ` in Lemma 4 (`Noisy_BO.tex` L639). -/
noncomputable def feasChi (C : ByrdOmojokunConstants) (Lf MW Lc MA Mc nu0 : ℝ) : ℝ :=
  C.pi0 * C.pi1 ^ 2 * C.zeta ^ 2 /
    (2 * C.tau * C.xi * Mc * max 1 Mc * feasStepScale Lf MW Lc MA nu0)

theorem feasChi_def (C : ByrdOmojokunConstants) (Lf MW Lc MA Mc nu0 : ℝ) :
    feasChi C Lf MW Lc MA Mc nu0 =
      C.pi0 * C.pi1 ^ 2 * C.zeta ^ 2 /
        (2 * C.tau * C.xi * Mc * max 1 Mc * feasStepScale Lf MW Lc MA nu0) := by
  unfold feasChi
  rfl

/-- Quadratic-root margin `γ_{k'}` (`Noisy_BO.tex` `\label{defi2}`, L646–648). -/
noncomputable def feasGamma (C : ByrdOmojokunConstants) (Lf MW Lc MA Mc nu0 nuAnchor mu : ℝ) :
    ℝ :=
  (1 / 2 : ℝ) * (-feasErrorLevel C Mc nuAnchor +
    Real.sqrt (feasErrorLevel C Mc nuAnchor ^ 2 +
      8 * noiseErrorSum C nuAnchor / feasChi C Lf MW Lc MA Mc nu0)) + mu

theorem feasGamma_def (C : ByrdOmojokunConstants) (Lf MW Lc MA Mc nu0 nuAnchor mu : ℝ) :
    feasGamma C Lf MW Lc MA Mc nu0 nuAnchor mu =
      (1 / 2 : ℝ) * (-feasErrorLevel C Mc nuAnchor +
        Real.sqrt (feasErrorLevel C Mc nuAnchor ^ 2 +
          8 * noiseErrorSum C nuAnchor / feasChi C Lf MW Lc MA Mc nu0)) + mu := by
  unfold feasGamma
  rfl

/-- Threshold `E_{Ac}^I` for Critical Region I of feasibility
(`Noisy_BO.tex` `\label{EAcI}`, L804–805). -/
noncomputable def feasRegionIBound (C : ByrdOmojokunConstants)
    (Lf MW Lc MA Mc nu0 nuAnchor mu : ℝ) : ℝ :=
  feasErrorLevel C Mc nuAnchor + C.epsA * Mc + C.epsC * MA + C.epsA * C.epsC +
    feasGamma C Lf MW Lc MA Mc nu0 nuAnchor mu

theorem feasRegionIBound_def (C : ByrdOmojokunConstants)
    (Lf MW Lc MA Mc nu0 nuAnchor mu : ℝ) :
    feasRegionIBound C Lf MW Lc MA Mc nu0 nuAnchor mu =
      feasErrorLevel C Mc nuAnchor + C.epsA * Mc + C.epsC * MA + C.epsA * C.epsC +
        feasGamma C Lf MW Lc MA Mc nu0 nuAnchor mu := by
  unfold feasRegionIBound
  rfl

/-- Critical Region I of feasibility `C_{Ac}^I(k')` (`Noisy_BO.tex` `\label{EAcI}`, L804–805):
`{x | ‖(D c(x))^* c(x)‖ ≤ E_{Ac}^I}`. -/
def criticalRegionAcI [CompleteSpace E] [CompleteSpace F]
    (C : ByrdOmojokunConstants) (P : NoisyEqualityProblem E F)
    (Lf MW Lc MA Mc nu0 nuAnchor mu : ℝ) : Set E :=
  {x | ‖(fderiv ℝ P.c x).adjoint (P.c x)‖ ≤ feasRegionIBound C Lf MW Lc MA Mc nu0 nuAnchor mu}

@[simp]
lemma mem_criticalRegionAcI_iff [CompleteSpace E] [CompleteSpace F]
    {C : ByrdOmojokunConstants} {P : NoisyEqualityProblem E F}
    {Lf MW Lc MA Mc nu0 nuAnchor mu : ℝ} {x : E} :
    x ∈ criticalRegionAcI C P Lf MW Lc MA Mc nu0 nuAnchor mu ↔
      ‖(fderiv ℝ P.c x).adjoint (P.c x)‖ ≤
        feasRegionIBound C Lf MW Lc MA Mc nu0 nuAnchor mu := by
  unfold criticalRegionAcI
  rfl

/-- Rescaled merit upper bound `Φ̄_{Ac}^I(k')` on `C_{Ac}^I(k')`
(`Noisy_BO.tex` `\label{PhiIAc}`, L914). -/
noncomputable def phiBarAcI [CompleteSpace E] [CompleteSpace F]
    (C : ByrdOmojokunConstants) (P : NoisyEqualityProblem E F)
    (Lf MW Lc MA Mc nu0 nuAnchor mu : ℝ) : ℝ :=
  sSup {r | ∃ x ∈ criticalRegionAcI C P Lf MW Lc MA Mc nu0 nuAnchor mu,
    ∃ nu ≥ nuAnchor, r = rescaledMeritPhi P x nu}

theorem phiBarAcI_def [CompleteSpace E] [CompleteSpace F]
    (C : ByrdOmojokunConstants) (P : NoisyEqualityProblem E F)
    (Lf MW Lc MA Mc nu0 nuAnchor mu : ℝ) :
    phiBarAcI C P Lf MW Lc MA Mc nu0 nuAnchor mu =
      sSup {r | ∃ x ∈ criticalRegionAcI C P Lf MW Lc MA Mc nu0 nuAnchor mu,
        ∃ nu ≥ nuAnchor, r = rescaledMeritPhi P x nu} := by
  unfold phiBarAcI
  rfl

/-- Gradient norm upper bound `Ḡ_{Ac}^I(k')` on `C_{Ac}^I(k')` (`Noisy_BO.tex` L919). -/
noncomputable def gradBarAcI [CompleteSpace E] [CompleteSpace F]
    (C : ByrdOmojokunConstants) (P : NoisyEqualityProblem E F)
    (Lf MW Lc MA Mc nu0 nuAnchor mu : ℝ) : ℝ :=
  sSup ((fun x ↦ ‖gradient P.f x‖) '' criticalRegionAcI C P Lf MW Lc MA Mc nu0 nuAnchor mu)

theorem gradBarAcI_def [CompleteSpace E] [CompleteSpace F]
    (C : ByrdOmojokunConstants) (P : NoisyEqualityProblem E F)
    (Lf MW Lc MA Mc nu0 nuAnchor mu : ℝ) :
    gradBarAcI C P Lf MW Lc MA Mc nu0 nuAnchor mu =
      sSup ((fun x ↦ ‖gradient P.f x‖) ''
        criticalRegionAcI C P Lf MW Lc MA Mc nu0 nuAnchor mu) := by
  unfold gradBarAcI
  rfl

/-- Excursion penalty `P_{Ac}^{II}(k')` in Proposition 2 (`Noisy_BO.tex` `\label{prop2}`, L931),
using the valid Jacobian norm bound `M_A + ε_A` in place of `E_{Ac}^I` for `‖c(x_k)‖ - ‖c(x_{k₁})‖`
(see `README.md#formalization-notes`). -/
noncomputable def excursionAcII (C : ByrdOmojokunConstants)
    (Lf MW Lc MA Mc nu0 nuAnchor mu gBar : ℝ) : ℝ :=
  let step := (C.tau / (C.tau - 1)) *
    feasDeltaBar C Lf MW Lc MA Mc nu0 (feasGamma C Lf MW Lc MA Mc nu0 nuAnchor mu)
  (gBar / nuAnchor + (MA + C.epsA) + (Lf / nuAnchor + Lc) * step) * step

theorem excursionAcII_def (C : ByrdOmojokunConstants)
    (Lf MW Lc MA Mc nu0 nuAnchor mu gBar : ℝ) :
    excursionAcII C Lf MW Lc MA Mc nu0 nuAnchor mu gBar =
      (gBar / nuAnchor + (MA + C.epsA) + (Lf / nuAnchor + Lc) *
        ((C.tau / (C.tau - 1)) *
          feasDeltaBar C Lf MW Lc MA Mc nu0 (feasGamma C Lf MW Lc MA Mc nu0 nuAnchor mu))) *
        ((C.tau / (C.tau - 1)) *
          feasDeltaBar C Lf MW Lc MA Mc nu0 (feasGamma C Lf MW Lc MA Mc nu0 nuAnchor mu)) := by
  unfold excursionAcII
  rfl

/-- Threshold `E_{Ac}^{II}(k')` for Critical Region II of feasibility
(`Noisy_BO.tex` `\label{EAcII}`, L926–929). -/
noncomputable def feasRegionIIBound [CompleteSpace E] [CompleteSpace F]
    (C : ByrdOmojokunConstants) (P : NoisyEqualityProblem E F)
    (Lf MW Lc MA Mc nu0 nuAnchor mu : ℝ) : ℝ :=
  phiBarAcI C P Lf MW Lc MA Mc nu0 nuAnchor mu +
    max (excursionAcII C Lf MW Lc MA Mc nu0 nuAnchor mu
      (gradBarAcI C P Lf MW Lc MA Mc nu0 nuAnchor mu)) (2 * noiseErrorSum C nuAnchor) +
    2 * noiseErrorSum C nuAnchor

theorem feasRegionIIBound_def [CompleteSpace E] [CompleteSpace F]
    (C : ByrdOmojokunConstants) (P : NoisyEqualityProblem E F)
    (Lf MW Lc MA Mc nu0 nuAnchor mu : ℝ) :
    feasRegionIIBound C P Lf MW Lc MA Mc nu0 nuAnchor mu =
      phiBarAcI C P Lf MW Lc MA Mc nu0 nuAnchor mu +
        max (excursionAcII C Lf MW Lc MA Mc nu0 nuAnchor mu
          (gradBarAcI C P Lf MW Lc MA Mc nu0 nuAnchor mu)) (2 * noiseErrorSum C nuAnchor) +
        2 * noiseErrorSum C nuAnchor := by
  unfold feasRegionIIBound
  rfl

/-- Critical Region II of feasibility `C_{Ac}^{II}(k')`
(`Noisy_BO.tex` `\label{EAcII}`, L926–929). -/
def criticalRegionAcII [CompleteSpace E] [CompleteSpace F]
    (C : ByrdOmojokunConstants) (P : NoisyEqualityProblem E F)
    (Lf MW Lc MA Mc nu0 nuAnchor mu : ℝ) : Set E :=
  {x | ∃ nu ≥ nuAnchor, rescaledMeritPhi P x nu ≤
    feasRegionIIBound C P Lf MW Lc MA Mc nu0 nuAnchor mu}

@[simp]
lemma mem_criticalRegionAcII_iff [CompleteSpace E] [CompleteSpace F]
    {C : ByrdOmojokunConstants} {P : NoisyEqualityProblem E F}
    {Lf MW Lc MA Mc nu0 nuAnchor mu : ℝ} {x : E} :
    x ∈ criticalRegionAcII C P Lf MW Lc MA Mc nu0 nuAnchor mu ↔
      ∃ nu ≥ nuAnchor, rescaledMeritPhi P x nu ≤
        feasRegionIIBound C P Lf MW Lc MA Mc nu0 nuAnchor mu := by
  unfold criticalRegionAcII
  rfl

/-- Constant `Γ₁` in Lemma 7 (`Noisy_BO.tex` `\label{ga1def}`, L1404). -/
noncomputable def normalStepBound (sigmaMin sigmaMax : ℝ) : ℝ :=
  let kappa := sigmaMax / sigmaMin
  2 / (sigmaMin * min 1 (kappa ^ (-2 : ℝ) / 2))

theorem normalStepBound_def (sigmaMin sigmaMax : ℝ) :
    normalStepBound sigmaMin sigmaMax =
      2 / (sigmaMin * min 1 ((sigmaMax / sigmaMin) ^ (-2 : ℝ) / 2)) := by
  unfold normalStepBound
  rfl

/-- Upper bound `ν̄` on settled penalty parameter in Lemma 8
(`Noisy_BO.tex` `\label{bar_nu}`, L1483). -/
noncomputable def nuBar (C : ByrdOmojokunConstants) (MW Mc Mg sigmaMin sigmaMax : ℝ) : ℝ :=
  let g1 := normalStepBound sigmaMin sigmaMax
  (C.tau * g1 / (1 - C.pi1)) * (Mg + MW * Mc * g1 / 2)

theorem nuBar_def (C : ByrdOmojokunConstants) (MW Mc Mg sigmaMin sigmaMax : ℝ) :
    nuBar C MW Mc Mg sigmaMin sigmaMax =
      (C.tau * normalStepBound sigmaMin sigmaMax / (1 - C.pi1)) *
        (Mg + MW * Mc * normalStepBound sigmaMin sigmaMax / 2) := by
  unfold nuBar
  rfl

/-- Scale `Γ₂` relating `pred_k` and `hpred_k` in Lemma 8
(`Noisy_BO.tex` `\label{def_gamma2}`, L1488). -/
noncomputable def predHredScale (C : ByrdOmojokunConstants)
    (MW Mc Mg nu0 sigmaMin sigmaMax : ℝ) : ℝ :=
  let g1 := normalStepBound sigmaMin sigmaMax
  (1 + (Mg + MW * Mc * g1 / 2) * (g1 / (C.pi1 * nu0)))⁻¹

theorem predHredScale_def (C : ByrdOmojokunConstants)
    (MW Mc Mg nu0 sigmaMin sigmaMax : ℝ) :
    predHredScale C MW Mc Mg nu0 sigmaMin sigmaMax =
      (1 + (Mg + MW * Mc * normalStepBound sigmaMin sigmaMax / 2) *
        (normalStepBound sigmaMin sigmaMax / (C.pi1 * nu0)))⁻¹ := by
  unfold predHredScale
  rfl

/-- Constant `Θ` in tangential merit reduction (`Noisy_BO.tex` `\label{defi1_h}`, L1573). -/
noncomputable def tangTheta (C : ByrdOmojokunConstants)
    (Lf MW Lc Mc Mg nu0 sigmaMin sigmaMax : ℝ) : ℝ :=
  let g2 := predHredScale C MW Mc Mg nu0 sigmaMin sigmaMax
  let nb := nuBar C MW Mc Mg sigmaMin sigmaMax
  C.pi0 * g2 ^ 2 * (1 - C.zeta) ^ 2 / (2 * C.tau * C.xi * feasModelLip Lf MW Lc nb)

theorem tangTheta_def (C : ByrdOmojokunConstants)
    (Lf MW Lc Mc Mg nu0 sigmaMin sigmaMax : ℝ) :
    tangTheta C Lf MW Lc Mc Mg nu0 sigmaMin sigmaMax =
      C.pi0 * predHredScale C MW Mc Mg nu0 sigmaMin sigmaMax ^ 2 * (1 - C.zeta) ^ 2 /
        (2 * C.tau * C.xi * feasModelLip Lf MW Lc (nuBar C MW Mc Mg sigmaMin sigmaMax)) := by
  unfold tangTheta
  rfl

/-- Tangential noise threshold `E_h` (`Noisy_BO.tex` `\label{defi1_h}`, L1573). -/
noncomputable def tangErrorLevel (C : ByrdOmojokunConstants)
    (MW Mc Mg nu0 sigmaMin sigmaMax : ℝ) : ℝ :=
  let g2 := predHredScale C MW Mc Mg nu0 sigmaMin sigmaMax
  let nb := nuBar C MW Mc Mg sigmaMin sigmaMax
  (C.xi / (g2 * (1 - C.zeta))) * (C.epsG + nb * C.epsA)

theorem tangErrorLevel_def (C : ByrdOmojokunConstants)
    (MW Mc Mg nu0 sigmaMin sigmaMax : ℝ) :
    tangErrorLevel C MW Mc Mg nu0 sigmaMin sigmaMax =
      (C.xi / (predHredScale C MW Mc Mg nu0 sigmaMin sigmaMax * (1 - C.zeta))) *
        (C.epsG + nuBar C MW Mc Mg sigmaMin sigmaMax * C.epsA) := by
  unfold tangErrorLevel
  rfl

/-- Tangential trust-region threshold `Δ̂(γ̂)` in Lemma 9
(`Noisy_BO.tex` `\label{def_hat_del}`, L1587). -/
noncomputable def tangDeltaHat (C : ByrdOmojokunConstants)
    (Lf MW Lc Mc Mg nu0 sigmaMin sigmaMax gammaHat : ℝ) : ℝ :=
  let g2 := predHredScale C MW Mc Mg nu0 sigmaMin sigmaMax
  let nb := nuBar C MW Mc Mg sigmaMin sigmaMax
  (g2 * (1 - C.zeta) / (C.xi * feasModelLip Lf MW Lc nb)) * gammaHat

theorem tangDeltaHat_def (C : ByrdOmojokunConstants)
    (Lf MW Lc Mc Mg nu0 sigmaMin sigmaMax gammaHat : ℝ) :
    tangDeltaHat C Lf MW Lc Mc Mg nu0 sigmaMin sigmaMax gammaHat =
      (predHredScale C MW Mc Mg nu0 sigmaMin sigmaMax * (1 - C.zeta) /
        (C.xi * feasModelLip Lf MW Lc (nuBar C MW Mc Mg sigmaMin sigmaMax))) * gammaHat := by
  unfold tangDeltaHat
  rfl

/-- Quadratic-root margin `γ̄` in Lemma 10 (`Noisy_BO.tex` `\label{defi2_h}`, L1664). -/
noncomputable def tangGammaBar (C : ByrdOmojokunConstants)
    (Lf MW Lc Mc Mg nu0 sigmaMin sigmaMax mu : ℝ) : ℝ :=
  let eh := tangErrorLevel C MW Mc Mg nu0 sigmaMin sigmaMax
  let th := tangTheta C Lf MW Lc Mc Mg nu0 sigmaMin sigmaMax
  let nb := nuBar C MW Mc Mg sigmaMin sigmaMax
  (1 / 2 : ℝ) * (-eh + Real.sqrt (eh ^ 2 + 8 * (C.epsF + nb * C.epsC) / th)) + mu

theorem tangGammaBar_def (C : ByrdOmojokunConstants)
    (Lf MW Lc Mc Mg nu0 sigmaMin sigmaMax mu : ℝ) :
    tangGammaBar C Lf MW Lc Mc Mg nu0 sigmaMin sigmaMax mu =
      (1 / 2 : ℝ) * (-tangErrorLevel C MW Mc Mg nu0 sigmaMin sigmaMax +
        Real.sqrt (tangErrorLevel C MW Mc Mg nu0 sigmaMin sigmaMax ^ 2 +
          8 * (C.epsF + nuBar C MW Mc Mg sigmaMin sigmaMax * C.epsC) /
            tangTheta C Lf MW Lc Mc Mg nu0 sigmaMin sigmaMax)) + mu := by
  unfold tangGammaBar
  rfl

/-- Gradient upper bound `Ḡ_{Ac}^{II}(k')` on `C_{Ac}^{II}(k')` (`Noisy_BO.tex` L1782). -/
noncomputable def gradBarAcII [CompleteSpace E] [CompleteSpace F]
    (C : ByrdOmojokunConstants) (P : NoisyEqualityProblem E F)
    (Lf MW Lc MA Mc nu0 nuAnchor mu : ℝ) : ℝ :=
  sSup ((fun x ↦ ‖gradient P.f x‖) '' criticalRegionAcII C P Lf MW Lc MA Mc nu0 nuAnchor mu)

theorem gradBarAcII_def [CompleteSpace E] [CompleteSpace F]
    (C : ByrdOmojokunConstants) (P : NoisyEqualityProblem E F)
    (Lf MW Lc MA Mc nu0 nuAnchor mu : ℝ) :
    gradBarAcII C P Lf MW Lc MA Mc nu0 nuAnchor mu =
      sSup ((fun x ↦ ‖gradient P.f x‖) ''
        criticalRegionAcII C P Lf MW Lc MA Mc nu0 nuAnchor mu) := by
  unfold gradBarAcII
  rfl

/-- Noisy feasibility stationarity bound `E_{Ac}^{II}` on `C_{Ac}^{II}(k')`
(`Noisy_BO.tex` `\label{cEAcII}`, L1806). -/
noncomputable def noisyAcNormSupII [CompleteSpace E] [CompleteSpace F]
    (C : ByrdOmojokunConstants) (P : NoisyEqualityProblem E F)
    (Lf MW Lc MA Mc nu0 nuAnchor mu : ℝ) : ℝ :=
  sSup ((fun x ↦ ‖(P.ATilde x).adjoint (P.cTilde x)‖) ''
    criticalRegionAcII C P Lf MW Lc MA Mc nu0 nuAnchor mu)

theorem noisyAcNormSupII_def [CompleteSpace E] [CompleteSpace F]
    (C : ByrdOmojokunConstants) (P : NoisyEqualityProblem E F)
    (Lf MW Lc MA Mc nu0 nuAnchor mu : ℝ) :
    noisyAcNormSupII C P Lf MW Lc MA Mc nu0 nuAnchor mu =
      sSup ((fun x ↦ ‖(P.ATilde x).adjoint (P.cTilde x)‖) ''
        criticalRegionAcII C P Lf MW Lc MA Mc nu0 nuAnchor mu) := by
  unfold noisyAcNormSupII
  rfl

/-- Reduced gradient noise discrepancy bound `ε_{gZ}` in Lemma 11
(`Noisy_BO.tex` `\label{gZ_diff_bd}`, L1786). -/
noncomputable def reducedGradNoiseBound (C : ByrdOmojokunConstants)
    (gBarII epsZ : ℝ) : ℝ :=
  C.epsG + epsZ * gBarII + C.epsG * epsZ

theorem reducedGradNoiseBound_def (C : ByrdOmojokunConstants) (gBarII epsZ : ℝ) :
    reducedGradNoiseBound C gBarII epsZ = C.epsG + epsZ * gBarII + C.epsG * epsZ := by
  unfold reducedGradNoiseBound
  rfl

/-- Threshold `E_{gZ}^I` for Critical Region I of optimality
(`Noisy_BO.tex` `\label{EgZI}`, L1804). -/
noncomputable def optRegionIBound (C : ByrdOmojokunConstants)
    (Lf MW Lc Mc Mg nu0 sigmaMin sigmaMax mu eAcII gBarII epsZ : ℝ) : ℝ :=
  tangErrorLevel C MW Mc Mg nu0 sigmaMin sigmaMax +
    normalStepBound sigmaMin sigmaMax * MW * eAcII / sigmaMin +
    reducedGradNoiseBound C gBarII epsZ +
    tangGammaBar C Lf MW Lc Mc Mg nu0 sigmaMin sigmaMax mu

theorem optRegionIBound_def (C : ByrdOmojokunConstants)
    (Lf MW Lc Mc Mg nu0 sigmaMin sigmaMax mu eAcII gBarII epsZ : ℝ) :
    optRegionIBound C Lf MW Lc Mc Mg nu0 sigmaMin sigmaMax mu eAcII gBarII epsZ =
      tangErrorLevel C MW Mc Mg nu0 sigmaMin sigmaMax +
        normalStepBound sigmaMin sigmaMax * MW * eAcII / sigmaMin +
        reducedGradNoiseBound C gBarII epsZ +
        tangGammaBar C Lf MW Lc Mc Mg nu0 sigmaMin sigmaMax mu := by
  unfold optRegionIBound
  rfl

/-- Critical Region I of optimality `C_{gZ}^I` (`Noisy_BO.tex` `\label{prop3}`, L1802):
`{x | ‖(Z x)^* (∇ f(x))‖ ≤ E_{gZ}^I}`. -/
def criticalRegionGZI {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [CompleteSpace E] [CompleteSpace K]
    (P : NoisyEqualityProblem E F) (Z : E → (K →L[ℝ] E)) (bound : ℝ) : Set E :=
  {x | ‖(Z x).adjoint (gradient P.f x)‖ ≤ bound}

@[simp]
lemma mem_criticalRegionGZI_iff {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [CompleteSpace E] [CompleteSpace K]
    {P : NoisyEqualityProblem E F} {Z : E → (K →L[ℝ] E)} {bound : ℝ} {x : E} :
    x ∈ criticalRegionGZI P Z bound ↔ ‖(Z x).adjoint (gradient P.f x)‖ ≤ bound := by
  unfold criticalRegionGZI
  rfl

/-- Excursion penalty `P_{gZ}^{II}` in Proposition 4 (`Noisy_BO.tex` `\label{prop4}`, L1951),
corrected with `τ - 1` denominator, `(L_f + ν_{k''} L_c)` Lipschitz factor, and `M_A + ε_A`
Jacobian bound (see `README.md#formalization-notes`). -/
noncomputable def excursionGZII (C : ByrdOmojokunConstants)
    (Lf MW Lc MA Mc Mg nu0 sigmaMin sigmaMax mu nuSettled gBarGZI : ℝ) : ℝ :=
  let step := (C.tau / (C.tau - 1)) * tangDeltaHat C Lf MW Lc Mc Mg nu0 sigmaMin sigmaMax
    (tangGammaBar C Lf MW Lc Mc Mg nu0 sigmaMin sigmaMax mu)
  (gBarGZI + nuSettled * (MA + C.epsA) + (Lf + nuSettled * Lc) * step) * step

theorem excursionGZII_def (C : ByrdOmojokunConstants)
    (Lf MW Lc MA Mc Mg nu0 sigmaMin sigmaMax mu nuSettled gBarGZI : ℝ) :
    excursionGZII C Lf MW Lc MA Mc Mg nu0 sigmaMin sigmaMax mu nuSettled gBarGZI =
      (gBarGZI + nuSettled * (MA + C.epsA) + (Lf + nuSettled * Lc) *
        ((C.tau / (C.tau - 1)) * tangDeltaHat C Lf MW Lc Mc Mg nu0 sigmaMin sigmaMax
          (tangGammaBar C Lf MW Lc Mc Mg nu0 sigmaMin sigmaMax mu))) *
        ((C.tau / (C.tau - 1)) * tangDeltaHat C Lf MW Lc Mc Mg nu0 sigmaMin sigmaMax
          (tangGammaBar C Lf MW Lc Mc Mg nu0 sigmaMin sigmaMax mu)) := by
  unfold excursionGZII
  rfl

/-- Critical Region II of optimality `C_{gZ}^{II}`
(`Noisy_BO.tex` `\label{EgZII}`, L1946–1949). -/
def criticalRegionGZII (P : NoisyEqualityProblem E F) (nuSettled bound : ℝ) : Set E :=
  {x | meritPhi P x nuSettled ≤ bound}

@[simp]
lemma mem_criticalRegionGZII_iff {P : NoisyEqualityProblem E F} {nuSettled bound : ℝ} {x : E} :
    x ∈ criticalRegionGZII P nuSettled bound ↔ meritPhi P x nuSettled ≤ bound := by
  unfold criticalRegionGZII
  rfl

end ConstantsAndRegions

end Papers.arxiv_2411_02665
