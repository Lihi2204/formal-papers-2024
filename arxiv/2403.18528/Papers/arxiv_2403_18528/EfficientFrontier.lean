module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangyu Cui, Jianjun Gao, Lingjie Kong,
   "Limited Attention Allocation in a Stochastic Linear Quadratic System with Multiplicative
   Noise", arXiv:2403.18528, https://arxiv.org/abs/2403.18528. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18528.ValueBounds

/-!
# Dynamic Mean-Variance Auxiliary Problem and Efficient Frontier

Completes the proof of Theorem 4.1 (`eq:lambda-2`, Section 4 of Cui, Gao, and Kong,
`arXiv:2403.18528`): establishes the shifted trajectory reduction $y_t = x_t - (d - \mu)\rho_t^{-1}$
between the dynamic mean-variance problem $(MV)$ and the auxiliary LQ problem $(\mathcal{A}_\mu)$,
proves quadratic lower bounds and optimal attainment for both Markovian admissible policies and
general $(\mathcal{F}_t, \mathcal{F}_{t+})$-adapted policies, verifies exact target mean attainment
$E_0[x_T^\star] = d$, proves exact efficient-frontier terminal wealth variance
$\mathrm{Var}_0(x_T^\star) = \frac{h_0(\Lambda_0, \bm{f}_0)(d - \rho_0 x_0)^2}
{\rho_0^2 - h_0(\Lambda_0, \bm{f}_0)}$, and proves global variance optimality over all square-
integrable adapted and Markovian policies satisfying $E_0[x_T] = d$.

## Main declarations

- `Papers.arxiv_2403_18528.GaussianShockSpace.withInitialState`,
  `Papers.arxiv_2403_18528.GaussianShockSpace.statePath_mvShiftedPolicy`,
  `Papers.arxiv_2403_18528.GaussianShockSpace.adaptedStatePath_withInitialState`: shifted
  probability space and trajectory shift identity $y_t = x_t - (d - \mu)\rho_t^{-1}$.
- `Papers.arxiv_2403_18528.GaussianShockSpace.mv_auxiliary_quadratic_ge`,
  `Papers.arxiv_2403_18528.GaussianShockSpace.mv_auxiliary_quadratic_ge_adapted`,
  `Papers.arxiv_2403_18528.GaussianShockSpace.mv_auxiliary_quadratic_eq_opt`: auxiliary LQ
  quadratic lower bounds and optimal attainment for $(\mathcal{A}_\mu)$.
- `Papers.arxiv_2403_18528.GaussianShockSpace.integral_terminal_mvOptPolicy`,
  `Papers.arxiv_2403_18528.GaussianShockSpace.variance_terminal_mvOptPolicy`,
  `Papers.arxiv_2403_18528.GaussianShockSpace.variance_terminal_mvOptPolicy_le`,
  `Papers.arxiv_2403_18528.GaussianShockSpace.variance_terminal_mvOptPolicy_le_adapted`:
  Theorem 4.1 target mean attainment, efficient frontier variance identity, and global optimality
  across both general adapted and Markovian policies (with `_of_lt` and `_of_nonzero` variants).

## Source correspondence

- Section 4, auxiliary problem $(\mathcal{A}_\mu)$ and Theorem 4.1 (`eq:lambda-2`,
  `MMV_learning_one_column.tex`, lines 300–342): all declarations in this module.

## Formalization Notes

- Theorem 4.1 line 317 prints $\rho_t(d - \mu^\star)$ instead of $\rho_t^{-1}(d - \mu^\star)$ in
  the optimal portfolio feedback rule. All theorems here formalize the repaired policy
  `P.mvOptPolicy d` using $\rho_t^{-1}$; see `Witnesses.lean` and `README.md#formalization-notes`
  for a concrete
  counterexample to the uninverted formula.
-/

public section

open Matrix MeasureTheory ProbabilityTheory
open scoped MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2403_18528

section ShiftedAuxiliaryReduction

namespace AttentionLQProblem

variable {n k T : ℕ} (P : AttentionLQProblem n k T)

private lemma dpValueCoeff_withInitialState (y0 : ℝ) (t : ℕ) (Λ : ℝ) (f : Fin k → ℝ) :
    (P.withInitialState y0).dpValueCoeff t Λ f = P.dpValueCoeff t Λ f := by
  by_cases ht : t < T
  · have ih : (P.withInitialState y0).dpValueCoeff (t + 1) = P.dpValueCoeff (t + 1) := by
      ext Λ' f'; exact dpValueCoeff_withInitialState y0 (t + 1) Λ' f'
    have hpre : (P.withInitialState y0).dpPreVal ⟨t, ht⟩
        ((P.withInitialState y0).dpValueCoeff (t + 1)) =
        P.dpPreVal ⟨t, ht⟩ (P.dpValueCoeff (t + 1)) := by
      ext Λ' f' lam
      simp only [dpPreVal_def, dpPostVal_def, dpGainMatrix_def, dpCrossVec_def, dpStateCoeff_def,
        dpReturnSecondMoment_def, dpReturnFirstMoment_def, dpWeightExpectation_def,
        postFactorLaw_def, signalLaw_def, priorFactorMean_def, postFactorMean_def,
        postFactorCov_def, signalGain_def, signalInnovCov_def, signalBaseCov_def,
        withInitialState_a, withInitialState_A, withInitialState_p, withInitialState_q,
        withInitialState_c, withInitialState_D, withInitialState_phi, withInitialState_sigmaEps,
        withInitialState_sigmaEta, withInitialState_theta, ih]
    rw [dpValueCoeff_succ _ ht, dpValueCoeff_succ _ ht]
    exact (P.withInitialState y0).dpStageVal_congr ⟨t, ht⟩ hpre Λ f
  · rw [dpValueCoeff_of_ge _ (not_lt.mp ht), dpValueCoeff_of_ge _ (not_lt.mp ht)]
    exact P.withInitialState_qT y0
termination_by T - t

private lemma dpPreVal_withInitialState (y0 : ℝ) (t : Fin T) :
    (P.withInitialState y0).dpPreVal t ((P.withInitialState y0).dpValueCoeff (t.1 + 1)) =
      P.dpPreVal t (P.dpValueCoeff (t.1 + 1)) := by
  have ih : (P.withInitialState y0).dpValueCoeff (t.1 + 1) = P.dpValueCoeff (t.1 + 1) := by
    ext Λ' f'; exact P.dpValueCoeff_withInitialState y0 (t.1 + 1) Λ' f'
  ext Λ' f' lam
  simp only [dpPreVal_def, dpPostVal_def, dpGainMatrix_def, dpCrossVec_def, dpStateCoeff_def,
    dpReturnSecondMoment_def, dpReturnFirstMoment_def, dpWeightExpectation_def,
    postFactorLaw_def, signalLaw_def, priorFactorMean_def, postFactorMean_def,
    postFactorCov_def, signalGain_def, signalInnovCov_def, signalBaseCov_def,
    withInitialState_a, withInitialState_A, withInitialState_p, withInitialState_q,
    withInitialState_c, withInitialState_D, withInitialState_phi, withInitialState_sigmaEps,
    withInitialState_sigmaEta, withInitialState_theta, ih]

private lemma mvShiftedPolicy_mvOptPolicy_eq [HasPosDefPostReturnCov P] (d : ℝ) :
    P.mvShiftedPolicy d (P.mvOptMultiplier d) (P.mvOptPolicy d) =
      (P.withInitialState (P.x0 - (d - P.mvOptMultiplier d) *
        (P.cumRiskFreeReturn 0)⁻¹)).dpOptPolicy := by
  let y0 := P.x0 - (d - P.mvOptMultiplier d) * (P.cumRiskFreeReturn 0)⁻¹
  let P' := P.withInitialState y0
  have ih_val (t : Fin T) : P'.dpValueCoeff (t.1 + 1) = P.dpValueCoeff (t.1 + 1) := by
    ext Λ' f'; exact P.dpValueCoeff_withInitialState y0 (t.1 + 1) Λ' f'
  have hAlloc_eq (t : Fin T) : P'.dpOptAttnAlloc t = P.dpOptAttnAlloc t := by
    ext Λ f
    rw [P'.dpOptAttnAlloc_def, P.dpOptAttnAlloc_def,
      P'.dpStageOptAlloc_congr t (P.dpPreVal_withInitialState y0 t)]
  have hattn : (P.mvShiftedPolicy d (P.mvOptMultiplier d) (P.mvOptPolicy d)).attn =
      P'.dpOptPolicy.attn := by
    have halloc : (P.mvShiftedPolicy d (P.mvOptMultiplier d) (P.mvOptPolicy d)).attn.alloc =
        P'.dpOptPolicy.attn.alloc := by
      ext t Λ f j
      rw [mvShiftedPolicy_attn, mvOptPolicy_attn, dpOptPolicy_def, dpOptAttnPolicy_def,
        dpOptAttnPolicy_def]
      exact congrFun (congrFun (congrFun (hAlloc_eq t).symm Λ) f) j
    cases ha1 : (P.mvShiftedPolicy d (P.mvOptMultiplier d) (P.mvOptPolicy d)).attn
    cases ha2 : P'.dpOptPolicy.attn
    simp only [ha1, ha2] at halloc
    subst halloc
    rfl
  have hctrl : (P.mvShiftedPolicy d (P.mvOptMultiplier d) (P.mvOptPolicy d)).ctrl =
      P'.dpOptPolicy.ctrl := by
    ext t y Λ f sNorm j
    rw [mvShiftedPolicy_ctrl, mvOptPolicy_ctrl, mvOptCtrl_def, dpOptPolicy_def]
    dsimp only
    rw [dpOptCtrl_eq, dpOptCtrl_eq]
    have hAlloc_val := congrFun (congrFun (hAlloc_eq t) Λ) f
    have hVal_val := ih_val t
    simp only [dpGainMatrix_def, dpCrossVec_def, dpReturnSecondMoment_def,
      dpReturnFirstMoment_def, postFactorLaw_def, priorFactorMean_def,
      postFactorMean_def, postFactorCov_def, signalGain_def, signalBaseCov_def,
      P', withInitialState_a, withInitialState_A, withInitialState_p,
      withInitialState_c, withInitialState_D, withInitialState_phi, withInitialState_sigmaEps,
      withInitialState_sigmaEta, withInitialState_theta, hAlloc_val, hVal_val, add_sub_cancel_right]
  cases h1 : P.mvShiftedPolicy d (P.mvOptMultiplier d) (P.mvOptPolicy d)
  cases h2 : P'.dpOptPolicy
  simp only [h1, h2] at hattn hctrl
  subst hattn hctrl
  rfl

end AttentionLQProblem

namespace GaussianShockSpace

open AttentionLQProblem

variable {n k T : ℕ} {P : AttentionLQProblem n k T} (S : GaussianShockSpace P)

/-- Re-index a `GaussianShockSpace P` as a `GaussianShockSpace (P.withInitialState y0)`. -/
@[expose] def withInitialState (y0 : ℝ) : GaussianShockSpace (P.withInitialState y0) where
  Ω := S.Ω
  mΩ := S.mΩ
  prob := S.prob
  isProb := S.isProb
  eta := S.eta
  eps := S.eps
  vNorm := S.vNorm
  measurable_eta := S.measurable_eta
  measurable_eps := S.measurable_eps
  measurable_vNorm := S.measurable_vNorm
  hasLaw_period := S.hasLaw_period
  iIndepFun_period := S.iIndepFun_period

private lemma factor_withInitialState (y0 : ℝ) (ω : S.Ω) (t : ℕ) :
    (S.withInitialState y0).factor ω t = S.factor ω t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    by_cases ht : t < T
    · rw [(S.withInitialState y0).factor_succ ω ht, S.factor_succ ω ht, ih]; rfl
    · rw [(S.withInitialState y0).factor_def ω (t + 1), S.factor_def ω (t + 1)]
      simp only [ht, dite_false, ih]

private lemma remBudget_withInitialState (y0 : ℝ) (π : AttentionPolicy k T) (ω : S.Ω) (t : ℕ) :
    (S.withInitialState y0).remBudget π ω t = S.remBudget π ω t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    by_cases ht : t < T
    · rw [(S.withInitialState y0).remBudget_succ π ω ht, S.remBudget_succ π ω ht, ih,
        S.factor_withInitialState y0 ω t]
    · rw [(S.withInitialState y0).remBudget_succ_ge π ω ht, S.remBudget_succ_ge π ω ht, ih]

private lemma periodSignal_withInitialState (y0 : ℝ) (π : AttentionPolicy k T)
    (t : Fin T) (ω : S.Ω) :
    (S.withInitialState y0).periodSignal π t ω = S.periodSignal π t ω := by
  have h : (S.withInitialState y0).periodSignal π t ω =
      signalObsMat P.theta
          (π.alloc t ((S.withInitialState y0).remBudget π ω t.1)
            ((S.withInitialState y0).factor ω t.1)) *ᵥ
        (S.withInitialState y0).factor ω (t.1 + 1) + S.vNorm t ω := rfl
  rw [h, S.periodSignal_def, S.chosenAttn_def, S.remBudget_withInitialState,
    S.factor_withInitialState, S.factor_withInitialState]

private lemma returnVec_withInitialState (y0 : ℝ) (t : Fin T) (ω : S.Ω) :
    (S.withInitialState y0).returnVec t ω = S.returnVec t ω := by
  have h : (S.withInitialState y0).returnVec t ω =
      P.c + P.D *ᵥ (S.withInitialState y0).factor ω (t.1 + 1) + S.eps t ω := rfl
  rw [h, S.returnVec_def, S.factor_withInitialState]

private lemma adaptedSignal_withInitialState (y0 : ℝ) (attn : Fin T → S.Ω → Fin k → ℝ)
    (t : Fin T) (ω : S.Ω) :
    (S.withInitialState y0).adaptedSignal attn t ω = S.adaptedSignal attn t ω := by
  have h : (S.withInitialState y0).adaptedSignal attn t ω =
      signalObsMat P.theta (attn t ω) *ᵥ (S.withInitialState y0).factor ω (t.1 + 1) +
        S.vNorm t ω := rfl
  rw [h, S.adaptedSignal_def, S.factor_withInitialState]

private lemma historyTuple_withInitialState (y0 : ℝ) (attn : Fin T → S.Ω → Fin k → ℝ)
    (t : ℕ) (ω : S.Ω) :
    (S.withInitialState y0).historyTuple attn t ω = S.historyTuple attn t ω := by
  change ((P.withInitialState y0).f0, fun s : {s : Fin T // s.1 < t} ↦
      ((S.withInitialState y0).eps s.1 ω, (S.withInitialState y0).eta s.1 ω,
        (S.withInitialState y0).adaptedSignal attn s.1 ω)) =
    (P.f0, fun s : {s : Fin T // s.1 < t} ↦
      (S.eps s.1 ω, S.eta s.1 ω, S.adaptedSignal attn s.1 ω))
  refine Prod.ext (P.withInitialState_f0 y0) ?_
  funext s
  refine Prod.ext rfl (Prod.ext rfl (S.adaptedSignal_withInitialState y0 attn s.1 ω))

private lemma preAttnSigma_withInitialState (y0 : ℝ) (attn : Fin T → S.Ω → Fin k → ℝ) (t : ℕ) :
    (S.withInitialState y0).preAttnSigma attn t = S.preAttnSigma attn t := by
  have heq : (S.withInitialState y0).historyTuple attn t = S.historyTuple attn t :=
    funext fun ω ↦ S.historyTuple_withInitialState y0 attn t ω
  change (MeasurableSpace.comap ((S.withInitialState y0).historyTuple attn t) inferInstance :
      MeasurableSpace S.Ω) =
    MeasurableSpace.comap (S.historyTuple attn t) inferInstance
  rw [heq]

private lemma postAttnSigma_withInitialState (y0 : ℝ) (attn : Fin T → S.Ω → Fin k → ℝ)
    (t : Fin T) :
    (S.withInitialState y0).postAttnSigma attn t = S.postAttnSigma attn t := by
  have heq1 : (S.withInitialState y0).historyTuple attn t.1 = S.historyTuple attn t.1 :=
    funext fun ω ↦ S.historyTuple_withInitialState y0 attn t.1 ω
  have heq2 : (S.withInitialState y0).adaptedSignal attn t = S.adaptedSignal attn t :=
    funext fun ω ↦ S.adaptedSignal_withInitialState y0 attn t ω
  change (MeasurableSpace.comap
      (fun ω : S.Ω ↦ ((S.withInitialState y0).historyTuple attn t.1 ω,
        (S.withInitialState y0).adaptedSignal attn t ω)) inferInstance :
      MeasurableSpace S.Ω) =
    MeasurableSpace.comap
      (fun ω : S.Ω ↦ (S.historyTuple attn t.1 ω, S.adaptedSignal attn t ω)) inferInstance
  simp only [heq1, heq2]

private lemma adaptedRemBudget_withInitialState (y0 : ℝ) (attn : Fin T → S.Ω → Fin k → ℝ)
    (ω : S.Ω) (t : ℕ) :
    (S.withInitialState y0).adaptedRemBudget attn ω t = S.adaptedRemBudget attn ω t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    by_cases ht : t < T
    · rw [(S.withInitialState y0).adaptedRemBudget_succ attn ω ht,
        S.adaptedRemBudget_succ attn ω ht, ih]
    · rw [(S.withInitialState y0).adaptedRemBudget_succ_ge attn ω ht,
        S.adaptedRemBudget_succ_ge attn ω ht, ih]

private def adaptedPolicyWithInitialState (y0 : ℝ) (apol : AdaptedPolicy S) :
    AdaptedPolicy (S.withInitialState y0) where
  attn := apol.attn
  ctrl := apol.ctrl
  measurable_attn t := by
    rw [S.preAttnSigma_withInitialState]; exact apol.measurable_attn t
  mem_simplex t ω := by
    have hrem : (S.withInitialState y0).adaptedRemBudget apol.attn ω t.1 =
        S.adaptedRemBudget apol.attn ω t.1 :=
      S.adaptedRemBudget_withInitialState y0 apol.attn ω t.1
    rw [hrem]
    exact apol.mem_simplex t ω
  measurable_ctrl t := by
    rw [S.postAttnSigma_withInitialState]; exact apol.measurable_ctrl t

/-- Trajectory shift identity $y_t = x_t - (d - \mu)\rho_t^{-1}$ connecting `pol` and
`P.mvShiftedPolicy d μ pol`. -/
theorem statePath_mvShiftedPolicy (d μ : ℝ) (pol : AdmissiblePolicy n k T) (ω : S.Ω)
    {t : ℕ} (ht : t ≤ T) :
    (S.withInitialState (P.x0 - (d - μ) * (P.cumRiskFreeReturn 0)⁻¹)).statePath
        (P.mvShiftedPolicy d μ pol) ω t =
      S.statePath pol ω t - (d - μ) * (P.cumRiskFreeReturn t)⁻¹ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hlt : t < T := Nat.lt_of_succ_le ht
    let S' := S.withInitialState (P.x0 - (d - μ) * (P.cumRiskFreeReturn 0)⁻¹)
    rw [S'.statePath_succ (P.mvShiftedPolicy d μ pol) ω hlt, S.statePath_succ pol ω hlt,
      ih (Nat.le_of_lt hlt)]
    have hctrl : S'.policyCtrl (P.mvShiftedPolicy d μ pol) ⟨t, hlt⟩ ω =
        S.policyCtrl pol ⟨t, hlt⟩ ω := by
      have hdef : S'.policyCtrl (P.mvShiftedPolicy d μ pol) ⟨t, hlt⟩ ω =
          (P.mvShiftedPolicy d μ pol).ctrl ⟨t, hlt⟩
            (S'.statePath (P.mvShiftedPolicy d μ pol) ω t)
            (S'.remBudget (P.mvShiftedPolicy d μ pol).attn ω t)
            (S'.factor ω t)
            (S'.periodSignal (P.mvShiftedPolicy d μ pol).attn ⟨t, hlt⟩ ω) := rfl
      rw [hdef, S.policyCtrl_def, mvShiftedPolicy_ctrl, mvShiftedPolicy_attn,
        ih (Nat.le_of_lt hlt), S.remBudget_withInitialState, S.factor_withInitialState,
        S.periodSignal_withInitialState, sub_add_cancel]
    rw [hctrl, S.returnVec_withInitialState]
    have ha_eq : (P.withInitialState (P.x0 - (d - μ) * (P.cumRiskFreeReturn 0)⁻¹)).a ⟨t, hlt⟩ =
        P.a ⟨t, hlt⟩ := rfl
    rw [ha_eq]
    have hrho : P.cumRiskFreeReturn t = P.a ⟨t, hlt⟩ * P.cumRiskFreeReturn (t + 1) :=
      P.cumRiskFreeReturn_eq_mul_succ hlt
    have ha_ne : P.a ⟨t, hlt⟩ ≠ 0 := (P.a_pos ⟨t, hlt⟩).ne'
    have hinv : P.a ⟨t, hlt⟩ * ((d - μ) * (P.cumRiskFreeReturn t)⁻¹) =
        (d - μ) * (P.cumRiskFreeReturn (t + 1))⁻¹ := by
      rw [hrho, mul_inv]
      calc P.a ⟨t, hlt⟩ * ((d - μ) * ((P.a ⟨t, hlt⟩)⁻¹ * (P.cumRiskFreeReturn (t + 1))⁻¹))
          = (P.a ⟨t, hlt⟩ * (P.a ⟨t, hlt⟩)⁻¹) * ((d - μ) * (P.cumRiskFreeReturn (t + 1))⁻¹) := by
            ring
        _ = (d - μ) * (P.cumRiskFreeReturn (t + 1))⁻¹ := by rw [mul_inv_cancel₀ ha_ne, one_mul]
    linarith

/-- Trajectory shift identity $y_t = x_t - (d - \mu)\rho_t^{-1}$ for arbitrary
history-adapted policies `apol : AdaptedPolicy S` on `S.withInitialState`. -/
theorem adaptedStatePath_withInitialState (d μ : ℝ) (apol : AdaptedPolicy S) (ω : S.Ω)
    {t : ℕ} (ht : t ≤ T) :
    (S.withInitialState (P.x0 - (d - μ) * (P.cumRiskFreeReturn 0)⁻¹)).adaptedStatePath
        apol.attn apol.ctrl ω t =
      S.adaptedStatePath apol.attn apol.ctrl ω t - (d - μ) * (P.cumRiskFreeReturn t)⁻¹ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hlt : t < T := Nat.lt_of_succ_le ht
    let S' := S.withInitialState (P.x0 - (d - μ) * (P.cumRiskFreeReturn 0)⁻¹)
    rw [S'.adaptedStatePath_succ apol.attn apol.ctrl ω hlt,
      S.adaptedStatePath_succ apol.attn apol.ctrl ω hlt, ih (Nat.le_of_lt hlt),
      S.returnVec_withInitialState]
    have ha_eq : (P.withInitialState (P.x0 - (d - μ) * (P.cumRiskFreeReturn 0)⁻¹)).a ⟨t, hlt⟩ =
        P.a ⟨t, hlt⟩ := rfl
    rw [ha_eq]
    have hrho : P.cumRiskFreeReturn t = P.a ⟨t, hlt⟩ * P.cumRiskFreeReturn (t + 1) :=
      P.cumRiskFreeReturn_eq_mul_succ hlt
    have ha_ne : P.a ⟨t, hlt⟩ ≠ 0 := (P.a_pos ⟨t, hlt⟩).ne'
    have hinv : P.a ⟨t, hlt⟩ * ((d - μ) * (P.cumRiskFreeReturn t)⁻¹) =
        (d - μ) * (P.cumRiskFreeReturn (t + 1))⁻¹ := by
      rw [hrho, mul_inv]
      calc P.a ⟨t, hlt⟩ * ((d - μ) * ((P.a ⟨t, hlt⟩)⁻¹ * (P.cumRiskFreeReturn (t + 1))⁻¹))
          = (P.a ⟨t, hlt⟩ * (P.a ⟨t, hlt⟩)⁻¹) * ((d - μ) * (P.cumRiskFreeReturn (t + 1))⁻¹) := by
            ring
        _ = (d - μ) * (P.cumRiskFreeReturn (t + 1))⁻¹ := by rw [mul_inv_cancel₀ ha_ne, one_mul]
    linarith

/-- Auxiliary quadratic lower bound $E_0[(x_T - (d - \mu))^2] \ge h_0(\Lambda_0, \bm{f}_0)
(x_0 - \rho_0^{-1}(d - \mu))^2$ valid for every square-integrable admissible policy `pol` and
every $\mu \in \mathbb{R}$. -/
theorem mv_auxiliary_quadratic_ge [HasPosDefPostReturnCov P]
    (hA : P.A = fun _ ↦ 0) (hp : P.p = fun _ ↦ 0) (hq : P.q = fun _ ↦ 0) (hqT : P.qT = 1)
    (d μ : ℝ) (pol : AdmissiblePolicy n k T)
    (hSq : Integrable (fun ω ↦ S.statePath pol ω T ^ 2) S.prob) :
    P.dpValueCoeff 0 P.lambda0 P.f0 *
        (P.x0 - (d - μ) * (P.cumRiskFreeReturn 0)⁻¹) ^ 2 ≤
      ∫ ω : S.Ω, (S.statePath pol ω T - (d - μ)) ^ 2 ∂S.prob := by
  let y0 := P.x0 - (d - μ) * (P.cumRiskFreeReturn 0)⁻¹
  let P' := P.withInitialState y0
  let S' := S.withInitialState y0
  let pol' := P.mvShiftedPolicy d μ pol
  have hcost_eq (ω : S'.Ω) : S'.totalCost pol' ω = (S.statePath pol ω T - (d - μ)) ^ 2 := by
    rw [S'.totalCost_def]
    have hstage0 : ∑ t : Fin T, P'.stageCost t (S'.policyCtrl pol' t ω) (S'.statePath pol' ω t.1) =
        0 := by
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      simp [AttentionLQProblem.stageCost_def, P', hA, hp, hq]
    have hqT' : P'.qT = 1 := hqT
    have hyT : S'.statePath pol' ω T = S.statePath pol ω T - (d - μ) := by
      simpa using S.statePath_mvShiftedPolicy d μ pol ω le_rfl
    rw [hstage0, zero_add, hqT', one_mul, hyT]
  have hInt_cost : Integrable (S'.totalCost pol') S'.prob := by
    have hlin : Integrable (fun ω ↦ S.statePath pol ω T) S.prob := by
      have hmem : MemLp (fun ω ↦ S.statePath pol ω T) 2 S.prob := by
        rw [memLp_two_iff_integrable_sq (S.measurable_statePath pol T).aestronglyMeasurable]
        exact hSq
      exact hmem.integrable one_le_two
    have heq : S'.totalCost pol' = fun ω ↦
        S.statePath pol ω T ^ 2 - 2 * (d - μ) * S.statePath pol ω T + (d - μ) ^ 2 := by
      ext ω; rw [hcost_eq]; ring
    rw [heq]
    exact (hSq.sub (hlin.const_mul _)).add (integrable_const _)
  have hopt := S'.integral_totalCost_dpOptPolicy
  have hle := S'.integral_totalCost_dpOptPolicy_le pol' hInt_cost
  rw [hopt, withInitialState_lambda0, withInitialState_f0, withInitialState_x0,
    P.dpValueCoeff_withInitialState y0 0 P.lambda0 P.f0] at hle
  have hcost_int : ∫ ω : S'.Ω, S'.totalCost pol' ω ∂S'.prob =
      ∫ ω : S.Ω, (S.statePath pol ω T - (d - μ)) ^ 2 ∂S.prob :=
    integral_congr_ae (Filter.Eventually.of_forall hcost_eq)
  rwa [hcost_int] at hle

/-- Auxiliary quadratic lower bound $E_0[(x_T - (d - \mu))^2] \ge h_0(\Lambda_0, \bm{f}_0)
(x_0 - \rho_0^{-1}(d - \mu))^2$ valid for every square-integrable history-adapted policy
`apol : AdaptedPolicy S` and every $\mu \in \mathbb{R}$. -/
theorem mv_auxiliary_quadratic_ge_adapted [HasPosDefPostReturnCov P]
    (hA : P.A = fun _ ↦ 0) (hp : P.p = fun _ ↦ 0) (hq : P.q = fun _ ↦ 0) (hqT : P.qT = 1)
    (d μ : ℝ) (apol : AdaptedPolicy S)
    (hSq : Integrable (fun ω ↦ S.adaptedStatePath apol.attn apol.ctrl ω T ^ 2) S.prob) :
    P.dpValueCoeff 0 P.lambda0 P.f0 *
        (P.x0 - (d - μ) * (P.cumRiskFreeReturn 0)⁻¹) ^ 2 ≤
      ∫ ω : S.Ω, (S.adaptedStatePath apol.attn apol.ctrl ω T - (d - μ)) ^ 2 ∂S.prob := by
  let y0 := P.x0 - (d - μ) * (P.cumRiskFreeReturn 0)⁻¹
  let P' := P.withInitialState y0
  let S' := S.withInitialState y0
  let apol' := S.adaptedPolicyWithInitialState y0 apol
  have hcost_eq (ω : S'.Ω) :
      S'.adaptedTotalCost apol'.attn apol'.ctrl ω =
        (S.adaptedStatePath apol.attn apol.ctrl ω T - (d - μ)) ^ 2 := by
    rw [S'.adaptedTotalCost_def]
    have hstage0 : ∑ t : Fin T,
        P'.stageCost t (apol'.ctrl t ω) (S'.adaptedStatePath apol'.attn apol'.ctrl ω t.1) = 0 := by
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      simp [AttentionLQProblem.stageCost_def, P', hA, hp, hq]
    have hqT' : P'.qT = 1 := hqT
    have hyT : S'.adaptedStatePath apol'.attn apol'.ctrl ω T =
        S.adaptedStatePath apol.attn apol.ctrl ω T - (d - μ) := by
      have h := S.adaptedStatePath_withInitialState d μ apol ω le_rfl
      rw [P.cumRiskFreeReturn_T, inv_one, mul_one] at h
      exact h
    rw [hstage0, zero_add, hqT', one_mul, hyT]
  have hInt_cost : Integrable (S'.adaptedTotalCost apol'.attn apol'.ctrl) S'.prob := by
    have hlin : Integrable (fun ω ↦ S.adaptedStatePath apol.attn apol.ctrl ω T) S.prob := by
      have hmem : MemLp (fun ω ↦ S.adaptedStatePath apol.attn apol.ctrl ω T) 2 S.prob := by
        rw [memLp_two_iff_integrable_sq
          (S.measurable_adaptedStatePath_ambient apol T).aestronglyMeasurable]
        exact hSq
      exact hmem.integrable one_le_two
    have heq : S'.adaptedTotalCost apol'.attn apol'.ctrl = fun ω ↦
        S.adaptedStatePath apol.attn apol.ctrl ω T ^ 2 -
          2 * (d - μ) * S.adaptedStatePath apol.attn apol.ctrl ω T + (d - μ) ^ 2 := by
      ext ω; rw [hcost_eq]; ring
    rw [heq]
    exact (hSq.sub (hlin.const_mul _)).add (integrable_const _)
  have hopt := S'.integral_totalCost_dpOptPolicy
  have hle := S'.integral_totalCost_dpOptPolicy_le_adapted apol' hInt_cost
  rw [hopt, withInitialState_lambda0, withInitialState_f0, withInitialState_x0,
    P.dpValueCoeff_withInitialState y0 0 P.lambda0 P.f0] at hle
  have hcost_int : ∫ ω : S'.Ω, S'.adaptedTotalCost apol'.attn apol'.ctrl ω ∂S'.prob =
      ∫ ω : S.Ω, (S.adaptedStatePath apol.attn apol.ctrl ω T - (d - μ)) ^ 2 ∂S.prob :=
    integral_congr_ae (Filter.Eventually.of_forall hcost_eq)
  rwa [hcost_int] at hle

/-- Auxiliary quadratic attainment $E_0[(x_T^\star - (d - \mu^\star))^2] =
h_0(\Lambda_0, \bm{f}_0)(x_0 - \rho_0^{-1}(d - \mu^\star))^2$ under `P.mvOptPolicy d`. -/
theorem mv_auxiliary_quadratic_eq_opt [HasPosDefPostReturnCov P]
    (hA : P.A = fun _ ↦ 0) (hp : P.p = fun _ ↦ 0) (hq : P.q = fun _ ↦ 0) (hqT : P.qT = 1)
    (d : ℝ) :
    Integrable (fun ω ↦ S.statePath (P.mvOptPolicy d) ω T ^ 2) S.prob ∧
      (∫ ω : S.Ω, (S.statePath (P.mvOptPolicy d) ω T - (d - P.mvOptMultiplier d)) ^ 2 ∂S.prob) =
        P.dpValueCoeff 0 P.lambda0 P.f0 *
          (P.x0 - (d - P.mvOptMultiplier d) * (P.cumRiskFreeReturn 0)⁻¹) ^ 2 := by
  let μs := P.mvOptMultiplier d
  let y0 := P.x0 - (d - μs) * (P.cumRiskFreeReturn 0)⁻¹
  let P' := P.withInitialState y0
  let S' := S.withInitialState y0
  have hpol_eq : P.mvShiftedPolicy d μs (P.mvOptPolicy d) = P'.dpOptPolicy :=
    P.mvShiftedPolicy_mvOptPolicy_eq d
  have hcost_eq (ω : S'.Ω) :
      S'.totalCost P'.dpOptPolicy ω = (S.statePath (P.mvOptPolicy d) ω T - (d - μs)) ^ 2 := by
    rw [← hpol_eq, S'.totalCost_def]
    have hstage0 : ∑ t : Fin T,
        P'.stageCost t (S'.policyCtrl (P.mvShiftedPolicy d μs (P.mvOptPolicy d)) t ω)
          (S'.statePath (P.mvShiftedPolicy d μs (P.mvOptPolicy d)) ω t.1) = 0 := by
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      simp [AttentionLQProblem.stageCost_def, P', hA, hp, hq]
    have hqT' : P'.qT = 1 := hqT
    have hyT : S'.statePath (P.mvShiftedPolicy d μs (P.mvOptPolicy d)) ω T =
        S.statePath (P.mvOptPolicy d) ω T - (d - μs) := by
      simpa using S.statePath_mvShiftedPolicy d μs (P.mvOptPolicy d) ω le_rfl
    rw [hstage0, zero_add, hqT', one_mul, hyT]
  have hInt_cost : Integrable (fun ω ↦ (S.statePath (P.mvOptPolicy d) ω T - (d - μs)) ^ 2) S.prob :=
    S'.integrable_totalCost_dpOptPolicy.congr (Filter.Eventually.of_forall hcost_eq)
  have hMem2_shift : MemLp (fun ω ↦ S.statePath (P.mvOptPolicy d) ω T - (d - μs)) 2 S.prob :=
    (memLp_two_iff_integrable_sq
      ((S.measurable_statePath (P.mvOptPolicy d) T).sub measurable_const).aestronglyMeasurable).mpr
      hInt_cost
  have hMem2 : MemLp (fun ω ↦ S.statePath (P.mvOptPolicy d) ω T) 2 S.prob := by
    have heq : (fun ω ↦ S.statePath (P.mvOptPolicy d) ω T) =
        fun ω ↦ (S.statePath (P.mvOptPolicy d) ω T - (d - μs)) + (d - μs) := by
      ext ω; ring
    rw [heq]; exact hMem2_shift.add (memLp_const _)
  have hSq : Integrable (fun ω ↦ S.statePath (P.mvOptPolicy d) ω T ^ 2) S.prob :=
    (memLp_two_iff_integrable_sq
      (S.measurable_statePath (P.mvOptPolicy d) T).aestronglyMeasurable).mp hMem2
  have hval := S'.integral_totalCost_dpOptPolicy
  rw [withInitialState_lambda0, withInitialState_f0, withInitialState_x0,
    P.dpValueCoeff_withInitialState y0 0 P.lambda0 P.f0] at hval
  have hcost_int : ∫ ω : S'.Ω, S'.totalCost P'.dpOptPolicy ω ∂S'.prob =
      ∫ ω : S.Ω, (S.statePath (P.mvOptPolicy d) ω T - (d - μs)) ^ 2 ∂S.prob :=
    integral_congr_ae (Filter.Eventually.of_forall hcost_eq)
  rw [hcost_int] at hval
  exact ⟨hSq, hval⟩

end GaussianShockSpace

end ShiftedAuxiliaryReduction

section EfficientFrontierAndOptimality

namespace GaussianShockSpace

open AttentionLQProblem

variable {n k T : ℕ} {P : AttentionLQProblem n k T} (S : GaussianShockSpace P)

private lemma integral_shifted_sq_eq {X : S.Ω → ℝ} (hMeas : Measurable X)
    (hSq : Integrable (fun ω ↦ X ω ^ 2) S.prob) (d μ : ℝ)
    (hMean : ∫ ω : S.Ω, X ω ∂S.prob = d) :
    ∫ ω : S.Ω, (X ω - (d - μ)) ^ 2 ∂S.prob =
      (∫ ω : S.Ω, (X ω - d) ^ 2 ∂S.prob) + μ ^ 2 := by
  have hMem2 : MemLp X 2 S.prob :=
    (memLp_two_iff_integrable_sq hMeas.aestronglyMeasurable).mpr hSq
  have hLin : Integrable X S.prob := hMem2.integrable one_le_two
  have hint1 : Integrable (fun ω ↦ (X ω - d) ^ 2) S.prob := by
    have heq : (fun ω ↦ (X ω - d) ^ 2) = fun ω ↦ X ω ^ 2 - 2 * d * X ω + d ^ 2 := by
      ext ω; ring
    rw [heq]; exact (hSq.sub (hLin.const_mul _)).add (integrable_const _)
  have hint2 : Integrable (fun ω ↦ 2 * μ * (X ω - d)) S.prob :=
    (hLin.sub (integrable_const _)).const_mul _
  have hint12 : Integrable (fun ω ↦ (X ω - d) ^ 2 + 2 * μ * (X ω - d)) S.prob :=
    hint1.add hint2
  have hint3 : Integrable (fun _ : S.Ω ↦ μ ^ 2) S.prob := integrable_const _
  let I0 := ∫ ω : S.Ω, (X ω - d) ^ 2 ∂S.prob
  have hμu : S.prob.real Set.univ = 1 := by simp
  have h2int : (∫ ω : S.Ω, 2 * μ * (X ω - d) ∂S.prob) = 0 := by
    rw [integral_const_mul, integral_sub hLin (integrable_const _), integral_const, hMean, hμu,
      smul_eq_mul, one_mul, sub_self, mul_zero]
  calc (∫ ω : S.Ω, (X ω - (d - μ)) ^ 2 ∂S.prob)
      = ∫ ω : S.Ω, ((X ω - d) ^ 2 + 2 * μ * (X ω - d) + μ ^ 2) ∂S.prob :=
          integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by ring)
    _ = (∫ ω : S.Ω, (X ω - d) ^ 2 ∂S.prob) + (∫ ω : S.Ω, 2 * μ * (X ω - d) ∂S.prob) +
          (∫ _ : S.Ω, μ ^ 2 ∂S.prob) := by
          rw [integral_add hint12 hint3, integral_add hint1 hint2]
    _ = I0 + μ ^ 2 := by
          rw [h2int, integral_const, hμu, smul_eq_mul, one_mul]
          change (I0 + 0) + μ ^ 2 = I0 + μ ^ 2
          ring

private lemma mv_frontier_algebra
    (hh0 : P.dpValueCoeff 0 P.lambda0 P.f0 < P.cumRiskFreeReturn 0 ^ 2) (d : ℝ) :
    P.dpValueCoeff 0 P.lambda0 P.f0 *
        (P.x0 - (d - P.mvOptMultiplier d) * (P.cumRiskFreeReturn 0)⁻¹) ^ 2 -
      P.mvOptMultiplier d ^ 2 = P.mvEfficientVariance d := by
  let h0 := P.dpValueCoeff 0 P.lambda0 P.f0
  let rho0 := P.cumRiskFreeReturn 0
  let μs := P.mvOptMultiplier d
  change h0 * (P.x0 - (d - μs) * rho0⁻¹) ^ 2 - μs ^ 2 = P.mvEfficientVariance d
  have hden_ne : rho0 ^ 2 - h0 ≠ 0 := (sub_pos.mpr hh0).ne'
  have hrho0_ne : rho0 ≠ 0 := (P.cumRiskFreeReturn_pos 0).ne'
  have hμs_mul : (rho0 ^ 2 - h0) * μs = h0 * (rho0 * P.x0 - d) := by
    dsimp only [μs, h0, rho0]
    rw [mvOptMultiplier_def]
    exact mul_div_cancel₀ _ hden_ne
  have hneg : (h0 - rho0 ^ 2) * μs = -(h0 * (rho0 * P.x0 - d)) := by linarith
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hrho0_ne) hden_ne)
  have hinv1 : rho0 * rho0⁻¹ = 1 := mul_inv_cancel₀ hrho0_ne
  have hrhs : rho0 ^ 2 * (rho0 ^ 2 - h0) * P.mvEfficientVariance d =
      rho0 ^ 2 * (h0 * (d - rho0 * P.x0) ^ 2) := by
    dsimp only [h0, rho0]
    rw [mvEfficientVariance_def, mul_assoc, mul_div_cancel₀ _ hden_ne]
  rw [hrhs]
  calc rho0 ^ 2 * (rho0 ^ 2 - h0) * (h0 * (P.x0 - (d - μs) * rho0⁻¹) ^ 2 - μs ^ 2)
      = h0 * (rho0 ^ 2 - h0) * (rho0 * P.x0 - (d - μs) * (rho0 * rho0⁻¹)) ^ 2 -
          rho0 ^ 2 * ((rho0 ^ 2 - h0) * μs) * μs := by ring
    _ = h0 * (rho0 ^ 2 - h0) * (rho0 * P.x0 - d) ^ 2 +
          2 * (h0 * (rho0 * P.x0 - d)) * ((rho0 ^ 2 - h0) * μs) +
          h0 * ((rho0 ^ 2 - h0) * μs) * μs -
          rho0 ^ 2 * ((rho0 ^ 2 - h0) * μs) * μs := by simp only [hinv1]; ring
    _ = h0 * (rho0 ^ 2 - h0) * (rho0 * P.x0 - d) ^ 2 +
          2 * (h0 * (rho0 * P.x0 - d)) * (h0 * (rho0 * P.x0 - d)) +
          (h0 * (rho0 * P.x0 - d)) * ((h0 - rho0 ^ 2) * μs) := by rw [hμs_mul]; ring
    _ = rho0 ^ 2 * (h0 * (d - rho0 * P.x0) ^ 2) := by rw [hneg]; ring

/-- Terminal mean attainment $E_0[x_T^\star] = d$ under `P.mvOptPolicy d` whenever
$h_0(\Lambda_0, \bm{f}_0) < \rho_0^2$ (Theorem 4.1). -/
theorem integral_terminal_mvOptPolicy_of_lt [HasPosDefPostReturnCov P]
    (hA : P.A = fun _ ↦ 0) (hp : P.p = fun _ ↦ 0) (hq : P.q = fun _ ↦ 0) (hqT : P.qT = 1)
    (hh0 : P.dpValueCoeff 0 P.lambda0 P.f0 < P.cumRiskFreeReturn 0 ^ 2) (d : ℝ) :
    ∫ ω : S.Ω, S.statePath (P.mvOptPolicy d) ω T ∂S.prob = d := by
  obtain ⟨hSq, heq_opt⟩ := S.mv_auxiliary_quadratic_eq_opt hA hp hq hqT d
  have hMem2 : MemLp (fun ω ↦ S.statePath (P.mvOptPolicy d) ω T) 2 S.prob :=
    (memLp_two_iff_integrable_sq
      (S.measurable_statePath (P.mvOptPolicy d) T).aestronglyMeasurable).mpr hSq
  have hLin : Integrable (fun ω ↦ S.statePath (P.mvOptPolicy d) ω T) S.prob :=
    hMem2.integrable one_le_two
  let h0 := P.dpValueCoeff 0 P.lambda0 P.f0
  let rho0 := P.cumRiskFreeReturn 0
  let μs := P.mvOptMultiplier d
  let m := ∫ ω : S.Ω, S.statePath (P.mvOptPolicy d) ω T ∂S.prob
  have hden_pos : 0 < rho0 ^ 2 - h0 := sub_pos.mpr hh0
  have hrho0_ne : rho0 ≠ 0 := (P.cumRiskFreeReturn_pos 0).ne'
  have hA_pos : 0 < 1 - h0 * (rho0⁻¹) ^ 2 := by
    have heq : 1 - h0 * (rho0⁻¹) ^ 2 = (rho0 ^ 2 - h0) / rho0 ^ 2 := by
      field_simp [hrho0_ne]
    rw [heq]; exact div_pos hden_pos (sq_pos_iff.mpr hrho0_ne)
  let B : ℝ := 2 * (m - d) - 2 * h0 * rho0⁻¹ * (P.x0 - d * rho0⁻¹) +
    2 * (1 - h0 * (rho0⁻¹) ^ 2) * μs
  have hquad_nn (μ : ℝ) :
      0 ≤ (1 - h0 * (rho0⁻¹) ^ 2) * (μ - μs) ^ 2 + B * (μ - μs) := by
    let I0 := ∫ ω : S.Ω, (S.statePath (P.mvOptPolicy d) ω T - (d - μs)) ^ 2 ∂S.prob
    have hge := S.mv_auxiliary_quadratic_ge hA hp hq hqT d μ (P.mvOptPolicy d) hSq
    have hL : (∫ ω : S.Ω, (S.statePath (P.mvOptPolicy d) ω T - (d - μ)) ^ 2 ∂S.prob) =
        I0 + 2 * (m - d) * (μ - μs) + (μ ^ 2 - μs ^ 2) := by
      have hint_s : Integrable (fun ω ↦ (S.statePath (P.mvOptPolicy d) ω T - (d - μs)) ^ 2)
          S.prob := by
        have h1 : (fun ω ↦ (S.statePath (P.mvOptPolicy d) ω T - (d - μs)) ^ 2) =
            fun ω ↦ S.statePath (P.mvOptPolicy d) ω T ^ 2 -
              2 * (d - μs) * S.statePath (P.mvOptPolicy d) ω T + (d - μs) ^ 2 := by
          ext ω; ring
        rw [h1]; exact (hSq.sub (hLin.const_mul _)).add (integrable_const _)
      have hint_2 : Integrable (fun ω ↦
          2 * (μ - μs) * (S.statePath (P.mvOptPolicy d) ω T - d)) S.prob :=
        (hLin.sub (integrable_const _)).const_mul _
      have hint_s2 : Integrable (fun ω ↦
          (S.statePath (P.mvOptPolicy d) ω T - (d - μs)) ^ 2 +
            2 * (μ - μs) * (S.statePath (P.mvOptPolicy d) ω T - d)) S.prob :=
        hint_s.add hint_2
      have hint_3 : Integrable (fun _ : S.Ω ↦ μ ^ 2 - μs ^ 2) S.prob := integrable_const _
      have hμu : S.prob.real Set.univ = 1 := by simp
      have h2int :
          (∫ ω : S.Ω, 2 * (μ - μs) * (S.statePath (P.mvOptPolicy d) ω T - d) ∂S.prob) =
            2 * (μ - μs) * (m - d) := by
        rw [integral_const_mul, integral_sub hLin (integrable_const _), integral_const, hμu,
          smul_eq_mul, one_mul]
      calc (∫ ω : S.Ω, (S.statePath (P.mvOptPolicy d) ω T - (d - μ)) ^ 2 ∂S.prob)
          = ∫ ω : S.Ω, ((S.statePath (P.mvOptPolicy d) ω T - (d - μs)) ^ 2 +
              2 * (μ - μs) * (S.statePath (P.mvOptPolicy d) ω T - d) + (μ ^ 2 - μs ^ 2))
              ∂S.prob := integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by ring)
        _ = (∫ ω : S.Ω, (S.statePath (P.mvOptPolicy d) ω T - (d - μs)) ^ 2 ∂S.prob) +
              (∫ ω : S.Ω, 2 * (μ - μs) * (S.statePath (P.mvOptPolicy d) ω T - d) ∂S.prob) +
              (∫ _ : S.Ω, (μ ^ 2 - μs ^ 2) ∂S.prob) := by
            rw [integral_add hint_s2 hint_3, integral_add hint_s hint_2]
        _ = I0 + 2 * (m - d) * (μ - μs) + (μ ^ 2 - μs ^ 2) := by
            rw [h2int, integral_const, hμu, smul_eq_mul, one_mul]
            change (I0 + 2 * (μ - μs) * (m - d)) + (μ ^ 2 - μs ^ 2) = _
            ring
    have hR : h0 * (P.x0 - (d - μ) * rho0⁻¹) ^ 2 =
        h0 * (P.x0 - (d - μs) * rho0⁻¹) ^ 2 +
          2 * h0 * rho0⁻¹ * (P.x0 - d * rho0⁻¹) * (μ - μs) +
          h0 * (rho0⁻¹) ^ 2 * (μ ^ 2 - μs ^ 2) := by ring
    change h0 * (P.x0 - (d - μ) * rho0⁻¹) ^ 2 ≤ _ at hge
    change I0 = h0 * (P.x0 - (d - μs) * rho0⁻¹) ^ 2 at heq_opt
    rw [hL, hR, heq_opt] at hge
    have halg :
        (h0 * (P.x0 - (d - μs) * rho0⁻¹) ^ 2 + 2 * (m - d) * (μ - μs) + (μ ^ 2 - μs ^ 2)) -
          (h0 * (P.x0 - (d - μs) * rho0⁻¹) ^ 2 +
            2 * h0 * rho0⁻¹ * (P.x0 - d * rho0⁻¹) * (μ - μs) +
            h0 * (rho0⁻¹) ^ 2 * (μ ^ 2 - μs ^ 2)) =
        (1 - h0 * (rho0⁻¹) ^ 2) * (μ - μs) ^ 2 + B * (μ - μs) := by
      dsimp only [B]; ring
    linarith
  have hB0 : B = 0 := by
    by_contra hBne
    let δ : ℝ := -B / (2 * (1 - h0 * (rho0⁻¹) ^ 2))
    have hq := hquad_nn (μs + δ)
    have hsub : μs + δ - μs = δ := by ring
    rw [hsub] at hq
    have hval : (1 - h0 * (rho0⁻¹) ^ 2) * δ ^ 2 + B * δ =
        -(B ^ 2 / (4 * (1 - h0 * (rho0⁻¹) ^ 2))) := by
      dsimp only [δ]; field_simp [hA_pos.ne']; ring
    rw [hval] at hq
    have hpos_num : 0 < B ^ 2 / (4 * (1 - h0 * (rho0⁻¹) ^ 2)) :=
      div_pos (sq_pos_iff.mpr hBne) (by linarith)
    linarith
  have hμs_mul : (rho0 ^ 2 - h0) * μs = h0 * (rho0 * P.x0 - d) := by
    dsimp only [μs, h0, rho0]
    rw [mvOptMultiplier_def]
    exact mul_div_cancel₀ _ hden_pos.ne'
  have hμs_id : 2 * h0 * rho0⁻¹ * (P.x0 - d * rho0⁻¹) =
      2 * (1 - h0 * (rho0⁻¹) ^ 2) * μs := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hrho0_ne)
    have hinv1 : rho0 * rho0⁻¹ = 1 := mul_inv_cancel₀ hrho0_ne
    calc rho0 ^ 2 * (2 * h0 * rho0⁻¹ * (P.x0 - d * rho0⁻¹))
        = 2 * (h0 * ((rho0 * rho0⁻¹) * (rho0 * P.x0) - (rho0 * rho0⁻¹) ^ 2 * d)) := by ring
      _ = 2 * (h0 * (rho0 * P.x0 - d)) := by simp only [hinv1]; ring
      _ = 2 * ((rho0 ^ 2 - h0) * μs) := by rw [hμs_mul]
      _ = 2 * ((rho0 ^ 2 - h0 * (rho0 * rho0⁻¹) ^ 2) * μs) := by simp only [hinv1]; ring
      _ = rho0 ^ 2 * (2 * (1 - h0 * (rho0⁻¹) ^ 2) * μs) := by ring
  dsimp only [B] at hB0
  change m = d
  linarith

/-- Terminal mean attainment $E_0[x_T^\star] = d$ under `P.mvOptPolicy d` (Theorem 4.1) under
the hypothesis that $E_{(T-1)+}[\bm{b}_T]$ is not almost everywhere zero. -/
theorem integral_terminal_mvOptPolicy [HasPosDefPostReturnCov P] (hT : 0 < T)
    (hA : P.A = fun _ ↦ 0) (hp : P.p = fun _ ↦ 0) (hq : P.q = fun _ ↦ 0) (hqT : P.qT = 1)
    (hNe : ¬ (S.terminalPostReturnMean hT =ᵐ[S.prob] 0)) (d : ℝ) :
    ∫ ω : S.Ω, S.statePath (P.mvOptPolicy d) ω T ∂S.prob = d :=
  S.integral_terminal_mvOptPolicy_of_lt hA hp hq hqT
    (S.dpValueCoeff_zero_lt_of_terminalPostReturnMean_not_ae_zero hT hp hq hqT hNe) d

/-- Terminal mean attainment $E_0[x_T^\star] = d$ under pointwise non-degeneracy of conditional
expected excess returns (Theorem 4.1). -/
theorem integral_terminal_mvOptPolicy_of_nonzero [HasPosDefPostReturnCov P] (hT : 0 < T)
    (hA : P.A = fun _ ↦ 0) (hp : P.p = fun _ ↦ 0) (hq : P.q = fun _ ↦ 0) (hqT : P.qT = 1)
    (hNonzero : ∀ Λ f, 0 ≤ Λ →
      ∃ lam ∈ attentionSimplex k Λ, ∃ sNorm, P.postReturnMean f sNorm lam ≠ 0) (d : ℝ) :
    ∫ ω : S.Ω, S.statePath (P.mvOptPolicy d) ω T ∂S.prob = d :=
  S.integral_terminal_mvOptPolicy_of_lt hA hp hq hqT
    (P.dpValueCoeff_lt_cumRiskFreeReturn_sq hp hq hqT hNonzero T 0 hT rfl P.lambda0_nonneg P.f0) d

/-- Exact terminal wealth variance achieving the mean-variance efficient frontier
$\mathrm{Var}_0(x_T^\star) = \frac{h_0(\Lambda_0, \bm{f}_0)(d - \rho_0 x_0)^2}
{\rho_0^2 - h_0(\Lambda_0, \bm{f}_0)}$ whenever $h_0(\Lambda_0, \bm{f}_0) < \rho_0^2$
(Theorem 4.1). -/
theorem variance_terminal_mvOptPolicy_of_lt [HasPosDefPostReturnCov P]
    (hA : P.A = fun _ ↦ 0) (hp : P.p = fun _ ↦ 0) (hq : P.q = fun _ ↦ 0) (hqT : P.qT = 1)
    (hh0 : P.dpValueCoeff 0 P.lambda0 P.f0 < P.cumRiskFreeReturn 0 ^ 2) (d : ℝ) :
    Var[fun ω : S.Ω ↦ S.statePath (P.mvOptPolicy d) ω T; S.prob] =
      P.mvEfficientVariance d := by
  obtain ⟨hSq, heq_opt⟩ := S.mv_auxiliary_quadratic_eq_opt hA hp hq hqT d
  have hMean := S.integral_terminal_mvOptPolicy_of_lt hA hp hq hqT hh0 d
  have hMem2 : MemLp (fun ω ↦ S.statePath (P.mvOptPolicy d) ω T) 2 S.prob :=
    (memLp_two_iff_integrable_sq
      (S.measurable_statePath (P.mvOptPolicy d) T).aestronglyMeasurable).mpr hSq
  rw [variance_eq_integral hMem2.aemeasurable, hMean]
  have hsplit := S.integral_shifted_sq_eq (S.measurable_statePath (P.mvOptPolicy d) T)
    hSq d (P.mvOptMultiplier d) hMean
  have hfront := mv_frontier_algebra hh0 d
  linarith

/-- Exact terminal wealth variance achieving the mean-variance efficient frontier under the
Theorem 4.1 hypothesis that $E_{(T-1)+}[\bm{b}_T]$ is not almost everywhere zero. -/
theorem variance_terminal_mvOptPolicy [HasPosDefPostReturnCov P] (hT : 0 < T)
    (hA : P.A = fun _ ↦ 0) (hp : P.p = fun _ ↦ 0) (hq : P.q = fun _ ↦ 0) (hqT : P.qT = 1)
    (hNe : ¬ (S.terminalPostReturnMean hT =ᵐ[S.prob] 0)) (d : ℝ) :
    Var[fun ω : S.Ω ↦ S.statePath (P.mvOptPolicy d) ω T; S.prob] =
      P.mvEfficientVariance d :=
  S.variance_terminal_mvOptPolicy_of_lt hA hp hq hqT
    (S.dpValueCoeff_zero_lt_of_terminalPostReturnMean_not_ae_zero hT hp hq hqT hNe) d

/-- Exact terminal wealth variance achieving the mean-variance efficient frontier under pointwise
non-degeneracy of conditional expected excess returns (Theorem 4.1). -/
theorem variance_terminal_mvOptPolicy_of_nonzero [HasPosDefPostReturnCov P] (hT : 0 < T)
    (hA : P.A = fun _ ↦ 0) (hp : P.p = fun _ ↦ 0) (hq : P.q = fun _ ↦ 0) (hqT : P.qT = 1)
    (hNonzero : ∀ Λ f, 0 ≤ Λ →
      ∃ lam ∈ attentionSimplex k Λ, ∃ sNorm, P.postReturnMean f sNorm lam ≠ 0) (d : ℝ) :
    Var[fun ω : S.Ω ↦ S.statePath (P.mvOptPolicy d) ω T; S.prob] =
      P.mvEfficientVariance d :=
  S.variance_terminal_mvOptPolicy_of_lt hA hp hq hqT
    (P.dpValueCoeff_lt_cumRiskFreeReturn_sq hp hq hqT hNonzero T 0 hT rfl P.lambda0_nonneg P.f0) d

/-- Global dynamic mean-variance optimality over Markovian admissible policies whenever
$h_0(\Lambda_0, \bm{f}_0) < \rho_0^2$ (Theorem 4.1). -/
theorem variance_terminal_mvOptPolicy_le_of_lt [HasPosDefPostReturnCov P]
    (hA : P.A = fun _ ↦ 0) (hp : P.p = fun _ ↦ 0) (hq : P.q = fun _ ↦ 0) (hqT : P.qT = 1)
    (hh0 : P.dpValueCoeff 0 P.lambda0 P.f0 < P.cumRiskFreeReturn 0 ^ 2)
    (d : ℝ) (pol : AdmissiblePolicy n k T)
    (hSq : Integrable (fun ω ↦ S.statePath pol ω T ^ 2) S.prob)
    (hMean : ∫ ω : S.Ω, S.statePath pol ω T ∂S.prob = d) :
    Var[fun ω : S.Ω ↦ S.statePath (P.mvOptPolicy d) ω T; S.prob] ≤
      Var[fun ω : S.Ω ↦ S.statePath pol ω T; S.prob] := by
  rw [S.variance_terminal_mvOptPolicy_of_lt hA hp hq hqT hh0 d]
  have hMem2 : MemLp (fun ω ↦ S.statePath pol ω T) 2 S.prob :=
    (memLp_two_iff_integrable_sq (S.measurable_statePath pol T).aestronglyMeasurable).mpr hSq
  rw [variance_eq_integral hMem2.aemeasurable, hMean]
  have hge := S.mv_auxiliary_quadratic_ge hA hp hq hqT d (P.mvOptMultiplier d) pol hSq
  have hsplit := S.integral_shifted_sq_eq (S.measurable_statePath pol T)
    hSq d (P.mvOptMultiplier d) hMean
  have hfront := mv_frontier_algebra hh0 d
  linarith

/-- Global dynamic mean-variance optimality over Markovian admissible policies (Theorem 4.1)
under the hypothesis that $E_{(T-1)+}[\bm{b}_T]$ is not almost everywhere zero. -/
theorem variance_terminal_mvOptPolicy_le [HasPosDefPostReturnCov P] (hT : 0 < T)
    (hA : P.A = fun _ ↦ 0) (hp : P.p = fun _ ↦ 0) (hq : P.q = fun _ ↦ 0) (hqT : P.qT = 1)
    (hNe : ¬ (S.terminalPostReturnMean hT =ᵐ[S.prob] 0))
    (d : ℝ) (pol : AdmissiblePolicy n k T)
    (hSq : Integrable (fun ω ↦ S.statePath pol ω T ^ 2) S.prob)
    (hMean : ∫ ω : S.Ω, S.statePath pol ω T ∂S.prob = d) :
    Var[fun ω : S.Ω ↦ S.statePath (P.mvOptPolicy d) ω T; S.prob] ≤
      Var[fun ω : S.Ω ↦ S.statePath pol ω T; S.prob] :=
  S.variance_terminal_mvOptPolicy_le_of_lt hA hp hq hqT
    (S.dpValueCoeff_zero_lt_of_terminalPostReturnMean_not_ae_zero hT hp hq hqT hNe) d pol hSq hMean

/-- Global dynamic mean-variance optimality over Markovian admissible policies under pointwise
non-degeneracy of conditional expected excess returns (Theorem 4.1). -/
theorem variance_terminal_mvOptPolicy_le_of_nonzero [HasPosDefPostReturnCov P] (hT : 0 < T)
    (hA : P.A = fun _ ↦ 0) (hp : P.p = fun _ ↦ 0) (hq : P.q = fun _ ↦ 0) (hqT : P.qT = 1)
    (hNonzero : ∀ Λ f, 0 ≤ Λ →
      ∃ lam ∈ attentionSimplex k Λ, ∃ sNorm, P.postReturnMean f sNorm lam ≠ 0)
    (d : ℝ) (pol : AdmissiblePolicy n k T)
    (hSq : Integrable (fun ω ↦ S.statePath pol ω T ^ 2) S.prob)
    (hMean : ∫ ω : S.Ω, S.statePath pol ω T ∂S.prob = d) :
    Var[fun ω : S.Ω ↦ S.statePath (P.mvOptPolicy d) ω T; S.prob] ≤
      Var[fun ω : S.Ω ↦ S.statePath pol ω T; S.prob] :=
  S.variance_terminal_mvOptPolicy_le_of_lt hA hp hq hqT
    (P.dpValueCoeff_lt_cumRiskFreeReturn_sq hp hq hqT hNonzero T 0 hT rfl P.lambda0_nonneg P.f0)
    d pol hSq hMean

/-- Global dynamic mean-variance optimality over all general $(\mathcal{F}_t, \mathcal{F}_{t+})$-
adapted policies `apol : AdaptedPolicy S` whenever $h_0(\Lambda_0, \bm{f}_0) < \rho_0^2$
(Theorem 4.1). -/
theorem variance_terminal_mvOptPolicy_le_adapted_of_lt [HasPosDefPostReturnCov P]
    (hA : P.A = fun _ ↦ 0) (hp : P.p = fun _ ↦ 0) (hq : P.q = fun _ ↦ 0) (hqT : P.qT = 1)
    (hh0 : P.dpValueCoeff 0 P.lambda0 P.f0 < P.cumRiskFreeReturn 0 ^ 2)
    (d : ℝ) (apol : AdaptedPolicy S)
    (hSq : Integrable (fun ω ↦ S.adaptedStatePath apol.attn apol.ctrl ω T ^ 2) S.prob)
    (hMean : ∫ ω : S.Ω, S.adaptedStatePath apol.attn apol.ctrl ω T ∂S.prob = d) :
    Var[fun ω : S.Ω ↦ S.statePath (P.mvOptPolicy d) ω T; S.prob] ≤
      Var[fun ω : S.Ω ↦ S.adaptedStatePath apol.attn apol.ctrl ω T; S.prob] := by
  rw [S.variance_terminal_mvOptPolicy_of_lt hA hp hq hqT hh0 d]
  have hMem2 : MemLp (fun ω ↦ S.adaptedStatePath apol.attn apol.ctrl ω T) 2 S.prob :=
    (memLp_two_iff_integrable_sq
      (S.measurable_adaptedStatePath_ambient apol T).aestronglyMeasurable).mpr hSq
  rw [variance_eq_integral hMem2.aemeasurable, hMean]
  have hge := S.mv_auxiliary_quadratic_ge_adapted hA hp hq hqT d (P.mvOptMultiplier d) apol hSq
  have hsplit := S.integral_shifted_sq_eq (S.measurable_adaptedStatePath_ambient apol T)
    hSq d (P.mvOptMultiplier d) hMean
  have hfront := mv_frontier_algebra hh0 d
  linarith

/-- Global dynamic mean-variance optimality over all general $(\mathcal{F}_t, \mathcal{F}_{t+})$-
adapted policies `apol : AdaptedPolicy S` (Theorem 4.1) under the hypothesis that
$E_{(T-1)+}[\bm{b}_T]$ is not almost everywhere zero. -/
theorem variance_terminal_mvOptPolicy_le_adapted [HasPosDefPostReturnCov P] (hT : 0 < T)
    (hA : P.A = fun _ ↦ 0) (hp : P.p = fun _ ↦ 0) (hq : P.q = fun _ ↦ 0) (hqT : P.qT = 1)
    (hNe : ¬ (S.terminalPostReturnMean hT =ᵐ[S.prob] 0))
    (d : ℝ) (apol : AdaptedPolicy S)
    (hSq : Integrable (fun ω ↦ S.adaptedStatePath apol.attn apol.ctrl ω T ^ 2) S.prob)
    (hMean : ∫ ω : S.Ω, S.adaptedStatePath apol.attn apol.ctrl ω T ∂S.prob = d) :
    Var[fun ω : S.Ω ↦ S.statePath (P.mvOptPolicy d) ω T; S.prob] ≤
      Var[fun ω : S.Ω ↦ S.adaptedStatePath apol.attn apol.ctrl ω T; S.prob] :=
  S.variance_terminal_mvOptPolicy_le_adapted_of_lt hA hp hq hqT
    (S.dpValueCoeff_zero_lt_of_terminalPostReturnMean_not_ae_zero hT hp hq hqT hNe)
    d apol hSq hMean

/-- Global dynamic mean-variance optimality over all general $(\mathcal{F}_t, \mathcal{F}_{t+})$-
adapted policies `apol : AdaptedPolicy S` under pointwise non-degeneracy of conditional expected
excess returns (Theorem 4.1). -/
theorem variance_terminal_mvOptPolicy_le_adapted_of_nonzero [HasPosDefPostReturnCov P] (hT : 0 < T)
    (hA : P.A = fun _ ↦ 0) (hp : P.p = fun _ ↦ 0) (hq : P.q = fun _ ↦ 0) (hqT : P.qT = 1)
    (hNonzero : ∀ Λ f, 0 ≤ Λ →
      ∃ lam ∈ attentionSimplex k Λ, ∃ sNorm, P.postReturnMean f sNorm lam ≠ 0)
    (d : ℝ) (apol : AdaptedPolicy S)
    (hSq : Integrable (fun ω ↦ S.adaptedStatePath apol.attn apol.ctrl ω T ^ 2) S.prob)
    (hMean : ∫ ω : S.Ω, S.adaptedStatePath apol.attn apol.ctrl ω T ∂S.prob = d) :
    Var[fun ω : S.Ω ↦ S.statePath (P.mvOptPolicy d) ω T; S.prob] ≤
      Var[fun ω : S.Ω ↦ S.adaptedStatePath apol.attn apol.ctrl ω T; S.prob] :=
  S.variance_terminal_mvOptPolicy_le_adapted_of_lt hA hp hq hqT
    (P.dpValueCoeff_lt_cumRiskFreeReturn_sq hp hq hqT hNonzero T 0 hT rfl P.lambda0_nonneg P.f0)
    d apol hSq hMean

end GaussianShockSpace

end EfficientFrontierAndOptimality

end Papers.arxiv_2403_18528
