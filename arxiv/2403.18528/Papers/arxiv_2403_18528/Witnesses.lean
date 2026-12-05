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

public import Papers.arxiv_2403_18528.GridInterpolation
public import Papers.arxiv_2403_18528.EfficientFrontier

import Mathlib.Probability.Independence.Integration

/-!
# Intended-Domain Non-Vacuity Witnesses and Source-Errata Counterexamples

Constructs concrete, non-degenerate multi-asset, multi-period instances of the limited-attention
stochastic LQ and dynamic mean-variance problems (`n = 2, k = 1, T = 2` with nontrivial factor
loading $\bm{D} \neq 0$ and strictly positive attention capacity $\Lambda_0 = 1$), verifies joint
satisfaction of all hypotheses of Theorem 3.1 and Theorem 4.1 (including
$E_{(T-1)+}[\bm{b}_T] \neq \bm{0}$ not almost everywhere zero along `dpOptAttnPolicy`), and provides
explicit compiling counterexamples for the three formula discrepancies in `arXiv:2403.18528`
(Algorithm 3.1 Step 3 missing $^{1/2}$ on $(\bm{\Sigma}_{\bm{\eta}} +
\bm{\Sigma}_{\bm{v}}(\bm{\lambda}))$, Theorem 4.1 line 317 printing $\rho_t$ instead of
$\rho_t^{-1}$, and Theorem 4.1 proof line 335 printing $a_{T-1}^2$ instead of $a_T^2$).

## Main declarations

- `Papers.arxiv_2403_18528.witnessMVProblem`: concrete two-asset, one-factor, two-period
  mean-variance problem (`n = 2, k = 1, T = 2`) with $\Lambda_0 = 1$, $a_1 = a_2 = 2 > 1$,
  $\bm{D} = (1, 1/2)^\top \neq 0$, and $\bm{\Sigma}_{\bm{\epsilon}} = \bm{I}_2 \succ 0$.
- `Papers.arxiv_2403_18528.witnessMVProblem_jointly_valid`: joint proof that `witnessMVProblem`
  satisfies Assumption 3.1 (`HasPosDefPostReturnCov`), $1 < a_{t+1}$, existence of a canonical
  `GaussianShockSpace`, non-degeneracy of $E_{(T-1)+}[\bm{b}_T] \neq \bm{0}$ (both pointwise and
  not almost everywhere zero along `dpOptAttnPolicy`), $0 < h_0(\Lambda_0, \bm{f}_0) < \rho_0^2$,
  and Theorem 4.1 efficient-frontier attainment on `witnessMVProblem`.
- `Papers.arxiv_2403_18528.erratum1_literal_signal_cov_ne`: counterexample showing that the
  literal Step 3 signal generator `mcPaperLiteralSignalSample` yields covariance
  $(\bm{\Sigma}_{\bm{\eta}} + \bm{\Sigma}_{\bm{v}}(\bm{\lambda}))^2 \neq
  \bm{\Sigma}_{\bm{\eta}} + \bm{\Sigma}_{\bm{v}}(\bm{\lambda})$ on `witnessMVProblem`.
- `Papers.arxiv_2403_18528.erratum2_literal_ctrl_fails_mean`: counterexample showing that the
  literal Theorem 4.1 control `mvPaperLiteralCtrl` (using $\rho_t$ rather than $\rho_t^{-1}$)
  yields terminal mean $32 \neq 4 = d$ on a two-period mean-variance problem, whereas
  `mvOptPolicy` achieves $E_0[x_2] = 4 = d$ and efficient variance $\frac{16}{3}$.
- `Papers.arxiv_2403_18528.erratum3_h_T_minus_1_ge_a_T_minus_1_sq`: counterexample showing that
  line 335's $h_{T-1}(\Lambda_{T-1}, \bm{f}_{T-1}) < a_{T-1}^2$ fails when $a_1 = 2 < 10 = a_2$
  ($a_{T-1}^2 = 4 < 50 = h_1 < 100 = a_T^2$).
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open scoped MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2403_18528

section MultiAssetWitness

/-- Concrete two-asset (`n = 2`), one-factor (`k = 1`), two-period (`T = 2`) dynamic
mean-variance problem with positive attention budget $\Lambda_0 = 1$, risk-free gross return
$a_1 = a_2 = 2 > 1$, factor loading $\bm{D} = (1, 1/2)^\top \neq 0$, mean-reversion
$\bm{\Phi} = (1/2)$, and $\bm{\Sigma}_{\bm{\epsilon}} = \bm{I}_2 \succ 0$. -/
noncomputable def witnessMVProblem : AttentionLQProblem 2 1 2 :=
  mvLQProblem
    (a := fun _ ↦ 2)
    (c := fun i ↦ if i = 0 then 1 else 0)
    (D := Matrix.of fun i _ ↦ if i = 0 then 1 else 2⁻¹)
    (phi := Matrix.of fun _ _ ↦ 2⁻¹)
    (sigmaEps := 1)
    (sigmaEta := 1)
    (theta := fun _ ↦ 1)
    (x0 := 0)
    (lambda0 := 1)
    (f0 := fun _ ↦ 0)
    (ha := fun _ ↦ zero_lt_two)
    (hEps := Matrix.PosSemidef.one)
    (hEta := Matrix.PosSemidef.one)
    (hEtaDiag := fun _ ↦ by simp)
    (hTheta := fun _ ↦ zero_lt_one)
    (hLam0 := zero_le_one)

/-- Positive definiteness of `witnessMVProblem.postReturnCov lam` for every $\bm{\lambda}$,
establishing Assumption 3.1 (`HasPosDefPostReturnCov witnessMVProblem`). -/
instance instHasPosDefPostReturnCov_witnessMVProblem :
    HasPosDefPostReturnCov witnessMVProblem where
  posDef_postReturnCov lam _ := by
    have hSymm : (witnessMVProblem.postReturnCov lam).IsSymm :=
      (witnessMVProblem.posSemidef_postReturnCov lam).isHermitian.isSymm
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hSymm fun u hu ↦ ?_
    rw [AttentionLQProblem.postReturnCov_def, Matrix.add_mulVec, dotProduct_add]
    have hD_nn : 0 ≤ u ⬝ᵥ ((witnessMVProblem.D * witnessMVProblem.postFactorCov lam *
        witnessMVProblem.Dᵀ) *ᵥ u) := by
      have h := ((witnessMVProblem.posSemidef_postFactorCov lam).mul_mul_conjTranspose_same
        witnessMVProblem.D).dotProduct_mulVec_nonneg u
      rw [star_trivial, Matrix.conjTranspose_eq_transpose_of_trivial] at h
      exact h
    have hEps_pos : 0 < u ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ u) := by
      have h := (Matrix.PosDef.one (n := Fin 2) (R := ℝ)).dotProduct_mulVec_pos hu
      rw [star_trivial] at h
      exact h
    change 0 < u ⬝ᵥ ((witnessMVProblem.D * witnessMVProblem.postFactorCov lam *
        witnessMVProblem.Dᵀ) *ᵥ u) + u ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ u)
    linarith

private lemma witnessMVProblem_signalBaseCov : witnessMVProblem.signalBaseCov = 1 := by
  ext i j
  fin_cases i; fin_cases j
  simp [witnessMVProblem, AttentionLQProblem.signalBaseCov_def]

/-- Non-degeneracy of expected returns on `witnessMVProblem`: at zero attention $\bm{\lambda} = 0$,
the two-asset return vector $(1 + \frac{1}{2} f_0, \frac{1}{4} f_0)^\top$ is nonzero for every
$f_0 \in \mathbb{R}$, so $E_{1+}[\bm{b}_2] \neq \bm{0}$ on a feasible point of every simplex. -/
lemma witnessMVProblem_postReturnMean_nonzero (Λ : ℝ) (f : Fin 1 → ℝ) (hΛ : 0 ≤ Λ) :
    ∃ lam ∈ attentionSimplex 1 Λ, ∃ sNorm, witnessMVProblem.postReturnMean f sNorm lam ≠ 0 := by
  by_cases hf : 1 + (2⁻¹ : ℝ) * f 0 = 0
  · refine ⟨0, zero_mem_attentionSimplex hΛ, 0, fun hzero ↦ ?_⟩
    have h1 := congrFun hzero 1
    simp only [witnessMVProblem, Fin.isValue, AttentionLQProblem.postReturnMean_def,
      mvLQProblem_c, mvLQProblem_D, AttentionLQProblem.postFactorMean_def,
      AttentionLQProblem.priorFactorMean_def, mvLQProblem_phi, AttentionLQProblem.signalGain_zero,
      mvLQProblem_theta, Matrix.mulVec_mulVec, zero_sub, Matrix.zero_mulVec, add_zero,
      Pi.add_apply, one_ne_zero, ↓reduceIte, Matrix.mulVec, dotProduct, Finset.univ_unique,
      Fin.default_eq_zero, Matrix.mul_apply, Matrix.of_apply, Matrix.sub_apply,
      Finset.sum_singleton, Matrix.one_apply_eq, zero_add, Pi.zero_apply, mul_eq_zero,
      inv_eq_zero, OfNat.ofNat_ne_zero, false_or] at h1
    rcases h1 with h1 | h1 <;> linarith
  · refine ⟨0, zero_mem_attentionSimplex hΛ, 0, fun hzero ↦ ?_⟩
    have h0 := congrFun hzero 0
    simp only [witnessMVProblem, Fin.isValue, AttentionLQProblem.postReturnMean_def,
      mvLQProblem_c, mvLQProblem_D, AttentionLQProblem.postFactorMean_def,
      AttentionLQProblem.priorFactorMean_def, mvLQProblem_phi, AttentionLQProblem.signalGain_zero,
      mvLQProblem_theta, Matrix.mulVec_mulVec, zero_sub, Matrix.zero_mulVec, add_zero,
      Pi.add_apply, ↓reduceIte, Matrix.mulVec, dotProduct, Finset.univ_unique,
      Fin.default_eq_zero, Matrix.mul_apply, Matrix.of_apply, Matrix.sub_apply, one_mul,
      Finset.sum_sub_distrib, Finset.sum_singleton, Finset.sum_const, Finset.card_singleton,
      one_smul, Matrix.one_apply_eq, Pi.zero_apply] at h0
    exact hf (by linarith)

/-- Almost-everywhere non-degeneracy of $E_{1+}[\bm{b}_2] \neq \bm{0}$ along `dpOptAttnPolicy` on
`witnessMVProblem`: the positive-orthant shock event where $\eta_{1,0} > 0$, $\eta_{2,0} > 0$, and
$\tilde{v}_{2,0} > 0$ has strictly positive probability under `S.prob` and forces
$(E_{1+}[\bm{b}_2])_0 > 1 > 0$. -/
theorem witnessMVProblem_terminalPostReturnMean_not_ae_zero
    (S : GaussianShockSpace witnessMVProblem) :
    ¬ (S.terminalPostReturnMean zero_lt_two =ᵐ[S.prob] 0) := by
  let Uη : Set (EuclideanSpace ℝ (Fin 1)) := {x | 0 < x.ofLp 0}
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ x.ofLp 0) := by fun_prop
  have hUη_open : IsOpen Uη := isOpen_lt continuous_const hcont
  have hUη_ne : Uη.Nonempty := ⟨WithLp.toLp 2 (fun _ ↦ 1), by simp [Uη]⟩
  have hUη_pos : 0 < stdGaussian (EuclideanSpace ℝ (Fin 1)) Uη :=
    pos_iff_ne_zero.mpr ((stdGaussian_isOpenPosMeasure 1).open_pos Uη hUη_open hUη_ne)
  let A₀ : Set (PeriodShockSpace 2 1) := Uη ×ˢ (Set.univ ×ˢ Set.univ)
  let A₁ : Set (PeriodShockSpace 2 1) := Uη ×ˢ (Set.univ ×ˢ Uη)
  have hA₀_meas : MeasurableSet A₀ :=
    hUη_open.measurableSet.prod (MeasurableSet.univ.prod MeasurableSet.univ)
  have hA₁_meas : MeasurableSet A₁ :=
    hUη_open.measurableSet.prod (MeasurableSet.univ.prod hUη_open.measurableSet)
  have hlaw_eq : periodShockLaw witnessMVProblem =
      (stdGaussian (EuclideanSpace ℝ (Fin 1))).prod
        ((stdGaussian (EuclideanSpace ℝ (Fin 2))).prod
          (stdGaussian (EuclideanSpace ℝ (Fin 1)))) := by
    rw [periodShockLaw_def, witnessMVProblem_signalBaseCov]
    change (multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)).prod
        ((multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)).prod
          (multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ))) = _
    simp only [multivariateGaussian_zero_one]
  have hμA₀ : 0 < periodShockLaw witnessMVProblem A₀ := by
    rw [hlaw_eq, Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, mul_one, mul_one]
    exact hUη_pos
  have hμA₁ : 0 < periodShockLaw witnessMVProblem A₁ := by
    rw [hlaw_eq, Measure.prod_prod, Measure.prod_prod, measure_univ, one_mul]
    exact ENNReal.mul_pos hUη_pos.ne' hUη_pos.ne'
  have hind : S.periodShock 0 ⟂ᵢ[S.prob] S.periodShock 1 :=
    S.iIndepFun_period.indepFun (by decide : (0 : Fin 2) ≠ 1)
  have hpre (t : Fin 2) {A : Set (PeriodShockSpace 2 1)} (hA : MeasurableSet A) :
      S.prob (S.periodShock t ⁻¹' A) = periodShockLaw witnessMVProblem A := by
    have hmap : S.prob.map (S.periodShock t) = periodShockLaw witnessMVProblem :=
      (S.hasLaw_period t).map_eq
    rw [← Measure.map_apply (S.measurable_periodShock t) hA, hmap]
  let E : Set S.Ω := S.periodShock 0 ⁻¹' A₀ ∩ S.periodShock 1 ⁻¹' A₁
  have hE_pos : 0 < S.prob E := by
    dsimp only [E]
    rw [hind.measure_inter_preimage_eq_mul A₀ A₁ hA₀_meas hA₁_meas,
      hpre 0 hA₀_meas, hpre 1 hA₁_meas]
    exact ENNReal.mul_pos hμA₀.ne' hμA₁.ne'
  have hpt : ∀ ω ∈ E, S.terminalPostReturnMean zero_lt_two ω ≠ 0 := by
    intro ω hω hzero
    have h0η : 0 < S.eta 0 ω 0 := hω.1.1
    have h1η : 0 < S.eta 1 ω 0 := hω.2.1
    have h1v : 0 < S.vNorm 1 ω 0 := hω.2.2.2
    let tLast : Fin 2 := ⟨1, one_lt_two⟩
    let lam := S.chosenAttn witnessMVProblem.dpOptAttnPolicy tLast ω
    let h := Real.sqrt (Real.exp (lam 0 * witnessMVProblem.theta 0) - 1)
    have hH : signalObsMat witnessMVProblem.theta lam = Matrix.diagonal fun _ ↦ h := by
      ext i j; fin_cases i; fin_cases j; rfl
    have hInnov : witnessMVProblem.signalInnovCov lam = Matrix.of fun _ _ ↦ h ^ 2 + 1 := by
      rw [AttentionLQProblem.signalInnovCov_def, kalmanInnovCov_def, hH,
        witnessMVProblem_signalBaseCov]
      ext i j; fin_cases i; fin_cases j
      simp [witnessMVProblem, pow_two]
    have hInnovInv : (witnessMVProblem.signalInnovCov lam)⁻¹ =
        Matrix.of fun _ _ ↦ (h ^ 2 + 1)⁻¹ := by
      rw [hInnov]
      ext i j; fin_cases i; fin_cases j
      simp
    have hGain : witnessMVProblem.signalGain lam =
        Matrix.of fun _ _ ↦ h * (h ^ 2 + 1)⁻¹ := by
      rw [AttentionLQProblem.signalGain_def, kalmanFilterGain_eq_mul_inv_kalmanInnovCov,
        ← AttentionLQProblem.signalInnovCov_def, hInnovInv, hH]
      ext i j; fin_cases i; fin_cases j
      simp [witnessMVProblem]
    have hf1 : S.factor ω 1 = S.eta 0 ω := by
      rw [S.factor_succ ω zero_lt_two, S.factor_zero]
      have hf0 : witnessMVProblem.f0 = 0 := rfl
      rw [hf0, Matrix.mulVec_zero, zero_add]
      rfl
    have hdiff : S.periodSignal witnessMVProblem.dpOptAttnPolicy tLast ω -
        signalObsMat witnessMVProblem.theta lam *ᵥ
          witnessMVProblem.priorFactorMean (S.factor ω 1) =
        signalObsMat witnessMVProblem.theta lam *ᵥ S.eta 1 ω + S.vNorm 1 ω := by
      rw [S.periodSignal_def, S.factor_succ ω one_lt_two]
      change signalObsMat witnessMVProblem.theta lam *ᵥ
            ((1 - witnessMVProblem.phi) *ᵥ S.factor ω 1 + S.eta 1 ω) + S.vNorm 1 ω -
          signalObsMat witnessMVProblem.theta lam *ᵥ
            ((1 - witnessMVProblem.phi) *ᵥ S.factor ω 1) = _
      rw [Matrix.mulVec_add]
      ext i; simp only [Pi.add_apply, Pi.sub_apply]; ring
    have hret0 : (S.terminalPostReturnMean zero_lt_two ω) 0 =
        1 + 2⁻¹ * S.eta 0 ω 0 +
          (h * (h ^ 2 + 1)⁻¹) * (h * S.eta 1 ω 0 + S.vNorm 1 ω 0) := by
      rw [GaussianShockSpace.terminalPostReturnMean_def, AttentionLQProblem.postReturnMean_def,
        AttentionLQProblem.postFactorMean_def]
      change (witnessMVProblem.c + witnessMVProblem.D *ᵥ
          (witnessMVProblem.priorFactorMean (S.factor ω 1) +
            witnessMVProblem.signalGain lam *ᵥ
              (S.periodSignal witnessMVProblem.dpOptAttnPolicy tLast ω -
                signalObsMat witnessMVProblem.theta lam *ᵥ
                  witnessMVProblem.priorFactorMean (S.factor ω 1)))) 0 = _
      rw [hdiff, hGain, hH, hf1]
      simp [witnessMVProblem, AttentionLQProblem.priorFactorMean_def, Matrix.mulVec, dotProduct]
      ring
    have hcoord0 : (S.terminalPostReturnMean zero_lt_two ω) 0 = 0 := congrFun hzero 0
    have hh_nn : 0 ≤ h := Real.sqrt_nonneg _
    have hden_pos : 0 < h ^ 2 + 1 := by positivity
    have hterm1 : 0 < 2⁻¹ * S.eta 0 ω 0 := by positivity
    have hterm2 : 0 ≤ (h * (h ^ 2 + 1)⁻¹) * (h * S.eta 1 ω 0 + S.vNorm 1 ω 0) := by positivity
    linarith
  intro hAe
  have hsub : E ⊆ {ω : S.Ω | ¬ S.terminalPostReturnMean zero_lt_two ω = 0} :=
    fun ω hω ↦ hpt ω hω
  have hzero : S.prob {ω : S.Ω | ¬ S.terminalPostReturnMean zero_lt_two ω = 0} = 0 := by
    simpa [Filter.EventuallyEq, ae_iff] using hAe
  exact hE_pos.ne' (measure_mono_null hsub hzero)

/-- Joint non-vacuity theorem: `witnessMVProblem` simultaneously satisfies Assumption 3.1,
strictly positive net risk-free interest ($a_{t+1} = 2 > 1$), nonemptiness of `GaussianShockSpace`,
non-degeneracy of conditional returns (both pointwise and $E_{(T-1)+}[\bm{b}_T] \neq \bm{0}$ not
almost everywhere zero along `dpOptAttnPolicy`), strict value bound
$0 < h_0(\Lambda_0, \bm{f}_0) < \rho_0^2$, and Theorem 4.1 target-mean and efficient-frontier
attainment for every target wealth $d \in \mathbb{R}$. -/
theorem witnessMVProblem_jointly_valid :
    HasPosDefPostReturnCov witnessMVProblem ∧
      (∀ t : Fin 2, 1 < witnessMVProblem.a t) ∧
      Nonempty (GaussianShockSpace witnessMVProblem) ∧
      (∀ Λ f, 0 ≤ Λ →
        ∃ lam ∈ attentionSimplex 1 Λ, ∃ sNorm, witnessMVProblem.postReturnMean f sNorm lam ≠ 0) ∧
      (∀ S : GaussianShockSpace witnessMVProblem,
        ¬ (S.terminalPostReturnMean zero_lt_two =ᵐ[S.prob] 0)) ∧
      0 < witnessMVProblem.dpValueCoeff 0 witnessMVProblem.lambda0 witnessMVProblem.f0 ∧
      witnessMVProblem.dpValueCoeff 0 witnessMVProblem.lambda0 witnessMVProblem.f0 <
        witnessMVProblem.cumRiskFreeReturn 0 ^ 2 ∧
      (∀ (S : GaussianShockSpace witnessMVProblem) (d : ℝ),
        (∫ ω : S.Ω, S.statePath (witnessMVProblem.mvOptPolicy d) ω 2 ∂S.prob = d) ∧
          Var[fun ω : S.Ω ↦ S.statePath (witnessMVProblem.mvOptPolicy d) ω 2; S.prob] =
            witnessMVProblem.mvEfficientVariance d) := by
  refine ⟨inferInstance, fun _ ↦ one_lt_two, exists_gaussianShockSpace witnessMVProblem,
    witnessMVProblem_postReturnMean_nonzero,
    witnessMVProblem_terminalPostReturnMean_not_ae_zero, ?_, ?_, ?_⟩
  · exact witnessMVProblem.dpValueCoeff_pos 0 witnessMVProblem.lambda0 witnessMVProblem.f0
  · exact witnessMVProblem.dpValueCoeff_lt_cumRiskFreeReturn_sq
      rfl rfl rfl witnessMVProblem_postReturnMean_nonzero 2 0 zero_lt_two rfl
      witnessMVProblem.lambda0_nonneg witnessMVProblem.f0
  · intro S d
    exact ⟨S.integral_terminal_mvOptPolicy zero_lt_two rfl rfl rfl rfl
        (witnessMVProblem_terminalPostReturnMean_not_ae_zero S) d,
      S.variance_terminal_mvOptPolicy zero_lt_two rfl rfl rfl rfl
        (witnessMVProblem_terminalPostReturnMean_not_ae_zero S) d⟩

end MultiAssetWitness

section SourceErrataCounterexamples

/-- **Counterexample for Erratum 1 (Algorithm 3.1 Step 3, line 289)**:
On `witnessMVProblem` with $\bm{\lambda} = (1) \in \Delta_{\mathrm{att}}(1)$, the literal Step 3
signal formula `mcPaperLiteralSignalSample` (which omits $^{1/2}$ on
$\bm{\Sigma}_{\bm{\eta}} + \bm{\Sigma}_{\bm{v}}(\bm{\lambda})$) induces covariance
$(\bm{\Sigma}_{\bm{\eta}} + \bm{\Sigma}_{\bm{v}}(\bm{\lambda}))^2 \neq
\bm{\Sigma}_{\bm{\eta}} + \bm{\Sigma}_{\bm{v}}(\bm{\lambda})$. -/
theorem erratum1_literal_signal_cov_ne :
    let lam : Fin 1 → ℝ := fun _ ↦ 1
    ((witnessMVProblem.sigmaEta + witnessMVProblem.signalNoiseCov lam) ^ 2) 0 0 ≠
      (witnessMVProblem.sigmaEta + witnessMVProblem.signalNoiseCov lam) 0 0 := by
  intro lam
  have hexp : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hden : 0 < Real.exp 1 - 1 := sub_pos.mpr hexp
  have hval : (witnessMVProblem.sigmaEta + witnessMVProblem.signalNoiseCov lam) 0 0 =
      1 + 1 / (Real.exp 1 - 1) := by
    simp [witnessMVProblem, AttentionLQProblem.signalNoiseCov_def, lam]
  have hsq : ((witnessMVProblem.sigmaEta + witnessMVProblem.signalNoiseCov lam) ^ 2) 0 0 =
      ((witnessMVProblem.sigmaEta + witnessMVProblem.signalNoiseCov lam) 0 0) ^ 2 := by
    simp [pow_two, Matrix.mul_apply]
  rw [hsq, hval]
  have hgt : 1 < 1 + 1 / (Real.exp 1 - 1) := lt_add_of_pos_right 1 (one_div_pos.mpr hden)
  nlinarith

/-- Concrete two-asset, two-period mean-variance problem (`n = 2, k = 1, T = 2`) with
$a_1 = a_2 = 2 > 1$ ($\rho_0 = 4, \rho_1 = 2$), $x_0 = 0$, $\Lambda_0 = 0$, $\bm{c} = (1, 0)^\top$,
$\bm{D} = 0$, and $\bm{\Sigma}_{\bm{\epsilon}} = \bm{I}_2$, satisfying $k < n$ and exhibiting the
exact discrepancy in line 317 ($\rho_t$ vs $\rho_t^{-1}$). -/
def erratum2MVProblem : AttentionLQProblem 2 1 2 :=
  mvLQProblem
    (a := fun _ ↦ 2)
    (c := fun i ↦ if i = 0 then 1 else 0)
    (D := 0)
    (phi := 0)
    (sigmaEps := 1)
    (sigmaEta := 1)
    (theta := fun _ ↦ 1)
    (x0 := 0)
    (lambda0 := 0)
    (f0 := fun _ ↦ 0)
    (ha := fun _ ↦ zero_lt_two)
    (hEps := Matrix.PosSemidef.one)
    (hEta := Matrix.PosSemidef.one)
    (hEtaDiag := fun _ ↦ by simp)
    (hTheta := fun _ ↦ zero_lt_one)
    (hLam0 := le_rfl)

instance instHasPosDefPostReturnCov_erratum2MVProblem :
    HasPosDefPostReturnCov erratum2MVProblem where
  posDef_postReturnCov lam _ := by
    have heq : erratum2MVProblem.postReturnCov lam = 1 := by
      simp [erratum2MVProblem, AttentionLQProblem.postReturnCov_def]
    rw [heq]
    exact Matrix.PosDef.one

private lemma erratum2MVProblem_terminalPostReturnMean_not_ae_zero
    (S : GaussianShockSpace erratum2MVProblem) :
    ¬ (S.terminalPostReturnMean zero_lt_two =ᵐ[S.prob] 0) := by
  have hpt : ∀ ω : S.Ω, S.terminalPostReturnMean zero_lt_two ω ≠ 0 := by
    intro ω hzero
    have h1 : S.terminalPostReturnMean zero_lt_two ω = fun i ↦ if i = 0 then 1 else 0 := by
      rw [GaussianShockSpace.terminalPostReturnMean_def, AttentionLQProblem.postReturnMean_def]
      ext i; fin_cases i <;> simp [erratum2MVProblem]
    have h0 := congrFun (h1.symm.trans hzero) 0
    norm_num at h0
  intro hAe
  have hzero : S.prob {ω : S.Ω | ¬ S.terminalPostReturnMean zero_lt_two ω = 0} = 0 := by
    simpa [Filter.EventuallyEq, ae_iff] using hAe
  have hset : {ω : S.Ω | ¬ S.terminalPostReturnMean zero_lt_two ω = 0} = Set.univ :=
    Set.eq_univ_iff_forall.mpr hpt
  rw [hset, measure_univ] at hzero
  exact one_ne_zero hzero

private lemma erratum2MVProblem_rho0 : erratum2MVProblem.cumRiskFreeReturn 0 = 4 := by
  rw [erratum2MVProblem.cumRiskFreeReturn_eq_mul_succ zero_lt_two]
  change erratum2MVProblem.a ⟨0, zero_lt_two⟩ * erratum2MVProblem.cumRiskFreeReturn 1 = 4
  rw [erratum2MVProblem.cumRiskFreeReturn_eq_mul_succ one_lt_two]
  change erratum2MVProblem.a ⟨0, zero_lt_two⟩ *
      (erratum2MVProblem.a ⟨1, one_lt_two⟩ * erratum2MVProblem.cumRiskFreeReturn 2) = 4
  rw [erratum2MVProblem.cumRiskFreeReturn_T]
  have ha0 : erratum2MVProblem.a ⟨0, zero_lt_two⟩ = 2 := rfl
  have ha1 : erratum2MVProblem.a ⟨1, one_lt_two⟩ = 2 := rfl
  rw [ha0, ha1]
  norm_num

private lemma erratum2MVProblem_rho1 : erratum2MVProblem.cumRiskFreeReturn 1 = 2 := by
  rw [erratum2MVProblem.cumRiskFreeReturn_eq_mul_succ one_lt_two]
  change erratum2MVProblem.a ⟨1, one_lt_two⟩ * erratum2MVProblem.cumRiskFreeReturn 2 = 2
  rw [erratum2MVProblem.cumRiskFreeReturn_T]
  have ha1 : erratum2MVProblem.a ⟨1, one_lt_two⟩ = 2 := rfl
  rw [ha1, mul_one]

private lemma erratum2MVProblem_h1 (Λ : ℝ) (f : Fin 1 → ℝ) :
    erratum2MVProblem.dpValueCoeff 1 Λ f = 2 := by
  rw [erratum2MVProblem.dpValueCoeff_succ one_lt_two, AttentionLQProblem.dpStageVal_def,
    AttentionLQProblem.dpPreVal_def]
  have hpost (lam sNorm : Fin 1 → ℝ) :
      erratum2MVProblem.dpPostVal ⟨1, one_lt_two⟩ (erratum2MVProblem.dpValueCoeff 2)
        (max 0 Λ) lam f sNorm = 2 := by
    have h2 : erratum2MVProblem.dpValueCoeff 2 = fun _ _ ↦ (1 : ℝ) := by
      ext Λ' f'; rw [erratum2MVProblem.dpValueCoeff_T]; rfl
    have hm0 : erratum2MVProblem.dpWeightExpectation (erratum2MVProblem.dpValueCoeff 2)
        lam f sNorm (max 0 (max 0 Λ - ∑ j, lam j)) = 1 := by
      rw [h2]; simp [AttentionLQProblem.dpWeightExpectation_def]
    have hm1 : erratum2MVProblem.dpReturnFirstMoment (erratum2MVProblem.dpValueCoeff 2)
        lam f sNorm (max 0 (max 0 Λ - ∑ j, lam j)) = fun i ↦ if i = 0 then 1 else 0 := by
      rw [h2]; ext i; fin_cases i <;>
        simp [erratum2MVProblem, AttentionLQProblem.dpReturnFirstMoment_def]
    have hm2 : erratum2MVProblem.dpReturnSecondMoment (erratum2MVProblem.dpValueCoeff 2)
        lam f sNorm (max 0 (max 0 Λ - ∑ j, lam j)) =
        Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then (2 : ℝ) else 1 := by
      rw [h2]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [erratum2MVProblem, AttentionLQProblem.dpReturnSecondMoment_def]; norm_num
    have hM22 : erratum2MVProblem.dpGainMatrix ⟨1, one_lt_two⟩ (erratum2MVProblem.dpValueCoeff 2)
        lam f sNorm (max 0 (max 0 Λ - ∑ j, lam j)) =
        Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then (2 : ℝ) else 1 := by
      rw [AttentionLQProblem.dpGainMatrix_def, hm2]
      ext i j; fin_cases i <;> fin_cases j <;> simp [erratum2MVProblem]
    have hInv : (erratum2MVProblem.dpGainMatrix ⟨1, one_lt_two⟩ (erratum2MVProblem.dpValueCoeff 2)
        lam f sNorm (max 0 (max 0 Λ - ∑ j, lam j)))⁻¹ =
        Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then (2⁻¹ : ℝ) else 1 := by
      rw [hM22]
      refine Matrix.inv_eq_right_inv ?_
      ext i j; fin_cases i <;> fin_cases j <;> simp
    simp only [AttentionLQProblem.dpPostVal_def, AttentionLQProblem.dpStateCoeff_def,
      AttentionLQProblem.dpCrossVec_def, hm0, hm1, hInv]
    simp [erratum2MVProblem, dotProduct, Matrix.mulVec]
    norm_num
  have hmax : max (0 : ℝ) (max 0 Λ) = max 0 Λ := max_eq_right (le_max_left 0 Λ)
  rw [show (1 + 1 : ℕ) = 2 from rfl, hmax]
  simp_rw [hpost]
  rw [integral_const, smul_eq_mul, AttentionLQProblem.signalLaw_def]
  simp

private lemma erratum2MVProblem_h0 : erratum2MVProblem.dpValueCoeff 0 0 (fun _ ↦ 0) = 4 := by
  rw [erratum2MVProblem.dpValueCoeff_succ zero_lt_two, AttentionLQProblem.dpStageVal_def,
    AttentionLQProblem.dpPreVal_def]
  have h1 : erratum2MVProblem.dpValueCoeff 1 = fun _ _ ↦ (2 : ℝ) := by
    ext Λ' f'; exact erratum2MVProblem_h1 Λ' f'
  have hpost (lam sNorm : Fin 1 → ℝ) :
      erratum2MVProblem.dpPostVal ⟨0, zero_lt_two⟩ (erratum2MVProblem.dpValueCoeff 1)
        (max 0 0) lam (fun _ ↦ 0) sNorm = 4 := by
    have hm0 : erratum2MVProblem.dpWeightExpectation (erratum2MVProblem.dpValueCoeff 1)
        lam (fun _ ↦ 0) sNorm (max 0 (max 0 0 - ∑ j, lam j)) = 2 := by
      rw [h1]; simp [AttentionLQProblem.dpWeightExpectation_def]
    have hm1 : erratum2MVProblem.dpReturnFirstMoment (erratum2MVProblem.dpValueCoeff 1)
        lam (fun _ ↦ 0) sNorm (max 0 (max 0 0 - ∑ j, lam j)) =
        fun i ↦ if i = 0 then 2 else 0 := by
      rw [h1]; ext i; fin_cases i <;>
        simp [erratum2MVProblem, AttentionLQProblem.dpReturnFirstMoment_def]
    have hm2 : erratum2MVProblem.dpReturnSecondMoment (erratum2MVProblem.dpValueCoeff 1)
        lam (fun _ ↦ 0) sNorm (max 0 (max 0 0 - ∑ j, lam j)) =
        Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then (4 : ℝ) else 2 := by
      rw [h1]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [erratum2MVProblem, AttentionLQProblem.dpReturnSecondMoment_def]; norm_num
    have hM22 : erratum2MVProblem.dpGainMatrix ⟨0, zero_lt_two⟩ (erratum2MVProblem.dpValueCoeff 1)
        lam (fun _ ↦ 0) sNorm (max 0 (max 0 0 - ∑ j, lam j)) =
        Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then (4 : ℝ) else 2 := by
      rw [AttentionLQProblem.dpGainMatrix_def, hm2]
      ext i j; fin_cases i <;> fin_cases j <;> simp [erratum2MVProblem]
    have hInv : (erratum2MVProblem.dpGainMatrix ⟨0, zero_lt_two⟩ (erratum2MVProblem.dpValueCoeff 1)
        lam (fun _ ↦ 0) sNorm (max 0 (max 0 0 - ∑ j, lam j)))⁻¹ =
        Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then (4⁻¹ : ℝ) else (2⁻¹ : ℝ) := by
      rw [hM22]
      refine Matrix.inv_eq_right_inv ?_
      ext i j; fin_cases i <;> fin_cases j <;> simp
    simp only [AttentionLQProblem.dpPostVal_def, AttentionLQProblem.dpStateCoeff_def,
      AttentionLQProblem.dpCrossVec_def, hm0, hm1, hInv]
    simp [erratum2MVProblem, dotProduct, Matrix.mulVec]
    norm_num
  have hmax : max (0 : ℝ) (max 0 0) = max 0 0 := by norm_num
  rw [show (0 + 1 : ℕ) = 1 from rfl, hmax]
  simp_rw [hpost]
  rw [integral_const, smul_eq_mul, AttentionLQProblem.signalLaw_def]
  simp

private lemma erratum2MVProblem_dpOptCtrl_eq (t : Fin 2) (x Λ : ℝ) (f sNorm : Fin 1 → ℝ) :
    erratum2MVProblem.dpOptCtrl t x Λ f sNorm = fun i ↦ if i = 0 then -x else 0 := by
  fin_cases t
  · dsimp only
    have h1 : erratum2MVProblem.dpValueCoeff 1 = fun _ _ ↦ (2 : ℝ) := by
      ext Λ' f'; exact erratum2MVProblem_h1 Λ' f'
    have hm1 : erratum2MVProblem.dpReturnFirstMoment (erratum2MVProblem.dpValueCoeff 1)
        (erratum2MVProblem.dpOptAttnAlloc ⟨0, zero_lt_two⟩ Λ f) f sNorm
        (max 0 (Λ - ∑ j, erratum2MVProblem.dpOptAttnAlloc ⟨0, zero_lt_two⟩ Λ f j)) =
        fun i ↦ if i = 0 then 2 else 0 := by
      rw [h1]; ext i; fin_cases i <;>
        simp [erratum2MVProblem, AttentionLQProblem.dpReturnFirstMoment_def]
    have hm2 : erratum2MVProblem.dpReturnSecondMoment (erratum2MVProblem.dpValueCoeff 1)
        (erratum2MVProblem.dpOptAttnAlloc ⟨0, zero_lt_two⟩ Λ f) f sNorm
        (max 0 (Λ - ∑ j, erratum2MVProblem.dpOptAttnAlloc ⟨0, zero_lt_two⟩ Λ f j)) =
        Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then (4 : ℝ) else 2 := by
      rw [h1]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [erratum2MVProblem, AttentionLQProblem.dpReturnSecondMoment_def]; norm_num
    have hM22 : erratum2MVProblem.dpGainMatrix ⟨0, zero_lt_two⟩ (erratum2MVProblem.dpValueCoeff 1)
        (erratum2MVProblem.dpOptAttnAlloc ⟨0, zero_lt_two⟩ Λ f) f sNorm
        (max 0 (Λ - ∑ j, erratum2MVProblem.dpOptAttnAlloc ⟨0, zero_lt_two⟩ Λ f j)) =
        Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then (4 : ℝ) else 2 := by
      rw [AttentionLQProblem.dpGainMatrix_def, hm2]
      ext i j; fin_cases i <;> fin_cases j <;> simp [erratum2MVProblem]
    have hInv : (erratum2MVProblem.dpGainMatrix ⟨0, zero_lt_two⟩ (erratum2MVProblem.dpValueCoeff 1)
        (erratum2MVProblem.dpOptAttnAlloc ⟨0, zero_lt_two⟩ Λ f) f sNorm
        (max 0 (Λ - ∑ j, erratum2MVProblem.dpOptAttnAlloc ⟨0, zero_lt_two⟩ Λ f j)))⁻¹ =
        Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then (4⁻¹ : ℝ) else (2⁻¹ : ℝ) := by
      rw [hM22]
      refine Matrix.inv_eq_right_inv ?_
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [AttentionLQProblem.dpOptCtrl_eq]
    dsimp only
    rw [show ((⟨0, zero_lt_two⟩ : Fin 2).1 + 1 : ℕ) = 1 from rfl,
      AttentionLQProblem.dpCrossVec_def, hm1, hInv]
    ext i; fin_cases i <;> simp [erratum2MVProblem, Matrix.mulVec, dotProduct]
    ring
  · dsimp only
    have h2 : erratum2MVProblem.dpValueCoeff 2 = fun _ _ ↦ (1 : ℝ) := by
      ext Λ' f'; rw [erratum2MVProblem.dpValueCoeff_T]; rfl
    have hm1 : erratum2MVProblem.dpReturnFirstMoment (erratum2MVProblem.dpValueCoeff 2)
        (erratum2MVProblem.dpOptAttnAlloc ⟨1, one_lt_two⟩ Λ f) f sNorm
        (max 0 (Λ - ∑ j, erratum2MVProblem.dpOptAttnAlloc ⟨1, one_lt_two⟩ Λ f j)) =
        fun i ↦ if i = 0 then 1 else 0 := by
      rw [h2]; ext i; fin_cases i <;>
        simp [erratum2MVProblem, AttentionLQProblem.dpReturnFirstMoment_def]
    have hm2 : erratum2MVProblem.dpReturnSecondMoment (erratum2MVProblem.dpValueCoeff 2)
        (erratum2MVProblem.dpOptAttnAlloc ⟨1, one_lt_two⟩ Λ f) f sNorm
        (max 0 (Λ - ∑ j, erratum2MVProblem.dpOptAttnAlloc ⟨1, one_lt_two⟩ Λ f j)) =
        Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then (2 : ℝ) else 1 := by
      rw [h2]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [erratum2MVProblem, AttentionLQProblem.dpReturnSecondMoment_def]; norm_num
    have hM22 : erratum2MVProblem.dpGainMatrix ⟨1, one_lt_two⟩ (erratum2MVProblem.dpValueCoeff 2)
        (erratum2MVProblem.dpOptAttnAlloc ⟨1, one_lt_two⟩ Λ f) f sNorm
        (max 0 (Λ - ∑ j, erratum2MVProblem.dpOptAttnAlloc ⟨1, one_lt_two⟩ Λ f j)) =
        Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then (2 : ℝ) else 1 := by
      rw [AttentionLQProblem.dpGainMatrix_def, hm2]
      ext i j; fin_cases i <;> fin_cases j <;> simp [erratum2MVProblem]
    have hInv : (erratum2MVProblem.dpGainMatrix ⟨1, one_lt_two⟩ (erratum2MVProblem.dpValueCoeff 2)
        (erratum2MVProblem.dpOptAttnAlloc ⟨1, one_lt_two⟩ Λ f) f sNorm
        (max 0 (Λ - ∑ j, erratum2MVProblem.dpOptAttnAlloc ⟨1, one_lt_two⟩ Λ f j)))⁻¹ =
        Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then (2⁻¹ : ℝ) else 1 := by
      rw [hM22]
      refine Matrix.inv_eq_right_inv ?_
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [AttentionLQProblem.dpOptCtrl_eq]
    dsimp only
    rw [show ((⟨1, one_lt_two⟩ : Fin 2).1 + 1 : ℕ) = 2 from rfl,
      AttentionLQProblem.dpCrossVec_def, hm1, hInv]
    ext i; fin_cases i <;> simp [erratum2MVProblem, Matrix.mulVec, dotProduct]

/-- **Counterexample for Erratum 2 (Theorem 4.1, line 317)**:
On `erratum2MVProblem` (`n = 2, k = 1, T = 2`, $a_1 = a_2 = 2 > 1$, $x_0 = 0$) with target mean
$d = 4$, the repaired optimal policy `mvOptPolicy 4` (with $\rho_t^{-1}$) achieves
$E_0[x_2^\star] = 4 = d$ and efficient variance $\mathrm{Var}_0(x_2^\star) = \frac{16}{3}$,
whereas the literal Theorem 4.1 formula `mvPaperLiteralCtrl 4` (with $\rho_t$ instead of
$\rho_t^{-1}$) produces $E_0[x_2^{\mathrm{lit}}] = 32 \neq 4 = d$. -/
theorem erratum2_literal_ctrl_fails_mean (S : GaussianShockSpace erratum2MVProblem) :
    let d : ℝ := 4
    let litPol : AdmissiblePolicy 2 1 2 :=
      { attn := erratum2MVProblem.dpOptAttnPolicy
        ctrl := erratum2MVProblem.mvPaperLiteralCtrl d
        measurable_ctrl := fun t ↦ by
          have heq : (fun z : ((ℝ × ℝ) × (Fin 1 → ℝ)) × (Fin 1 → ℝ) ↦
              erratum2MVProblem.mvPaperLiteralCtrl d t z.1.1.1 z.1.1.2 z.1.2 z.2) =
              fun z i ↦ if i = 0 then
                -(z.1.1.1 - (d - erratum2MVProblem.mvOptMultiplier d) *
                  erratum2MVProblem.cumRiskFreeReturn t.1) else 0 := by
            ext z i
            simp only [AttentionLQProblem.mvPaperLiteralCtrl_def, erratum2MVProblem_dpOptCtrl_eq]
          rw [heq]
          exact measurable_pi_iff.mpr fun i ↦ by
            fin_cases i
            · simp only [Fin.zero_eta, ↓reduceIte, neg_sub]
              exact measurable_const.sub (measurable_fst.comp (measurable_fst.comp measurable_fst))
            · simp }
    (∫ ω : S.Ω, S.statePath (erratum2MVProblem.mvOptPolicy d) ω 2 ∂S.prob = d) ∧
      (Var[fun ω : S.Ω ↦ S.statePath (erratum2MVProblem.mvOptPolicy d) ω 2; S.prob] = 16 / 3) ∧
      (∫ ω : S.Ω, S.statePath litPol ω 2 ∂S.prob = 32) ∧
      (∫ ω : S.Ω, S.statePath litPol ω 2 ∂S.prob ≠ d) := by
  intro d litPol
  have hOptMean : ∫ ω : S.Ω, S.statePath (erratum2MVProblem.mvOptPolicy d) ω 2 ∂S.prob = d :=
    S.integral_terminal_mvOptPolicy zero_lt_two rfl rfl rfl rfl
      (erratum2MVProblem_terminalPostReturnMean_not_ae_zero S) d
  have hlam0 : erratum2MVProblem.lambda0 = 0 := rfl
  have hf0 : erratum2MVProblem.f0 = fun _ ↦ 0 := rfl
  have hx0_eq : erratum2MVProblem.x0 = 0 := rfl
  have hOptVar : Var[fun ω : S.Ω ↦ S.statePath (erratum2MVProblem.mvOptPolicy d) ω 2; S.prob] =
      16 / 3 := by
    rw [S.variance_terminal_mvOptPolicy zero_lt_two rfl rfl rfl rfl
      (erratum2MVProblem_terminalPostReturnMean_not_ae_zero S) d,
      AttentionLQProblem.mvEfficientVariance_def, hlam0, hf0, erratum2MVProblem_h0,
      erratum2MVProblem_rho0, hx0_eq]
    dsimp only [d]; norm_num
  have hμs : erratum2MVProblem.mvOptMultiplier d = -(4 / 3) := by
    rw [AttentionLQProblem.mvOptMultiplier_def, hlam0, hf0, erratum2MVProblem_h0,
      erratum2MVProblem_rho0, hx0_eq]
    dsimp only [d]; norm_num
  have hdm : d - erratum2MVProblem.mvOptMultiplier d = 16 / 3 := by rw [hμs]; dsimp [d]; norm_num
  have hret (t : Fin 2) (ω : S.Ω) :
      S.returnVec t ω = fun i ↦ (if i = 0 then 1 else 0) + S.eps t ω i := by
    rw [GaussianShockSpace.returnVec_def]; ext i; fin_cases i <;> simp [erratum2MVProblem]
  have ha_eq (t : Fin 2) : erratum2MVProblem.a t = 2 := rfl
  have hx1 (ω : S.Ω) : S.statePath litPol ω 1 = (1 + S.eps 0 ω 0) * (64 / 3) := by
    have hfin0 : (⟨0, zero_lt_two⟩ : Fin 2) = 0 := rfl
    rw [S.statePath_succ litPol ω zero_lt_two]
    simp only [litPol, GaussianShockSpace.policyCtrl_def, AttentionLQProblem.mvPaperLiteralCtrl_def,
      erratum2MVProblem_dpOptCtrl_eq, hfin0, Fin.val_zero, S.statePath_zero,
      erratum2MVProblem_rho0, hdm, hret, ha_eq, hx0_eq, dotProduct, Fin.sum_univ_two,
      Fin.isValue, ↓reduceIte, one_ne_zero, mul_zero, add_zero]
    ring
  have hx2 (ω : S.Ω) : S.statePath litPol ω 2 =
      2 * S.statePath litPol ω 1 + (1 + S.eps 1 ω 0) * (-S.statePath litPol ω 1 + 32 / 3) := by
    have hfin1 : (⟨1, one_lt_two⟩ : Fin 2) = 1 := rfl
    rw [S.statePath_succ litPol ω one_lt_two]
    simp only [litPol, GaussianShockSpace.policyCtrl_def, AttentionLQProblem.mvPaperLiteralCtrl_def,
      erratum2MVProblem_dpOptCtrl_eq, hfin1, Fin.val_one, erratum2MVProblem_rho1, hdm, hret, ha_eq,
      dotProduct, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero, mul_zero, add_zero]
    ring
  have hmp_eps (t : Fin 2) : MeasurePreserving (fun ω : S.Ω ↦ WithLp.toLp 2 (S.eps t ω))
      S.prob (multivariateGaussian 0 erratum2MVProblem.sigmaEps) := by
    refine ⟨(WithLp.measurable_toLp 2 _).comp (S.measurable_eps t), ?_⟩
    have hcomp : (fun ω : S.Ω ↦ WithLp.toLp 2 (S.eps t ω)) =
        (Prod.fst ∘ Prod.snd) ∘ S.periodShock t := rfl
    have hproj : Measurable (Prod.fst ∘ Prod.snd : PeriodShockSpace 2 1 → _) :=
      measurable_fst.comp measurable_snd
    have hpseq : S.periodShock t = fun ω ↦
        (WithLp.toLp 2 (S.eta t ω), WithLp.toLp 2 (S.eps t ω), WithLp.toLp 2 (S.vNorm t ω)) :=
      funext (S.periodShock_def t)
    rw [hcomp, ← Measure.map_map hproj (S.measurable_periodShock t), hpseq,
      (S.hasLaw_period t).map_eq, periodShockLaw_def,
      ← Measure.map_map measurable_fst measurable_snd, Measure.map_snd_prod, measure_univ,
      one_smul, Measure.map_fst_prod, measure_univ, one_smul]
  have heps_int (t : Fin 2) : Integrable (fun ω : S.Ω ↦ S.eps t ω 0) S.prob := by
    have hdual := IsGaussian.memLp_dual (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
      erratum2MVProblem.sigmaEps) (EuclideanSpace.proj (0 : Fin 2)) 1 (by simp)
    have hc : MemLp (fun ω : S.Ω ↦ S.eps t ω 0) 1 S.prob :=
      hdual.comp_measurePreserving (hmp_eps t)
    exact hc.integrable le_rfl
  have heps_mean (t : Fin 2) : ∫ ω : S.Ω, S.eps t ω 0 ∂S.prob = 0 := by
    have hm := TauCeti.Probability.integral_eval_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin 2)) erratum2MVProblem.sigmaEps (0 : Fin 2)
    rw [← (hmp_eps t).map_eq, integral_map (hmp_eps t).measurable.aemeasurable
      (by fun_prop)] at hm
    simpa using hm
  have h1_mean : ∫ ω : S.Ω, S.statePath litPol ω 1 ∂S.prob = 64 / 3 := by
    simp_rw [hx1]
    have hlin : (fun ω : S.Ω ↦ (1 + S.eps 0 ω 0) * (64 / 3)) =
        fun ω ↦ 64 / 3 + (64 / 3) * S.eps 0 ω 0 := by ext ω; ring
    rw [hlin, integral_add (integrable_const _) ((heps_int 0).const_mul _), integral_const,
      integral_const_mul, heps_mean 0]
    have hμu : S.prob.real Set.univ = 1 := by simp
    rw [hμu, smul_eq_mul]; norm_num
  have h1_int : Integrable (fun ω : S.Ω ↦ S.statePath litPol ω 1) S.prob := by
    have hlin : (fun ω : S.Ω ↦ S.statePath litPol ω 1) =
        fun ω ↦ 64 / 3 + (64 / 3) * S.eps 0 ω 0 := by ext ω; rw [hx1]; ring
    rw [hlin]; exact (integrable_const _).add ((heps_int 0).const_mul _)
  have hind_eps :
      (fun ω : S.Ω ↦ S.eps 1 ω 0) ⟂ᵢ[S.prob] (fun ω : S.Ω ↦ S.statePath litPol ω 1) := by
    have hsub : Measurable[S.shockSigmaBefore 1] (fun ω : S.Ω ↦ S.statePath litPol ω 1) :=
      S.measurable_statePath_before litPol 1
    have hm_proj : Measurable (fun p : PeriodShockSpace 2 1 ↦ p.2.1.ofLp 0) :=
      (measurable_pi_apply 0).comp ((WithLp.measurable_ofLp 2 _).comp
        (measurable_fst.comp measurable_snd))
    have hcomp_eq : (fun ω : S.Ω ↦ S.eps 1 ω 0) =
        (fun p : PeriodShockSpace 2 1 ↦ p.2.1.ofLp 0) ∘ S.periodShock ⟨1, one_lt_two⟩ := rfl
    rw [hcomp_eq]
    exact ProbabilityTheory.indep_of_indep_of_le
      (S.indep_periodShock_shockSigmaBefore ⟨1, one_lt_two⟩)
      (hm_proj.comp (Measurable.of_comap_le le_rfl)).comap_le hsub.comap_le
  have hprod_int : Integrable (fun ω : S.Ω ↦
      S.eps 1 ω 0 * (-S.statePath litPol ω 1 + 32 / 3)) S.prob := by
    have hind2 : (fun ω : S.Ω ↦ S.eps 1 ω 0) ⟂ᵢ[S.prob]
        (fun ω : S.Ω ↦ -S.statePath litPol ω 1 + 32 / 3) :=
      hind_eps.comp measurable_id (measurable_id.neg.add measurable_const)
    exact hind2.integrable_mul (heps_int 1) (h1_int.neg.add (integrable_const _))
  have hprod_mean : ∫ ω : S.Ω, S.eps 1 ω 0 * (-S.statePath litPol ω 1 + 32 / 3) ∂S.prob = 0 := by
    have hind2 : (fun ω : S.Ω ↦ S.eps 1 ω 0) ⟂ᵢ[S.prob]
        (fun ω : S.Ω ↦ -S.statePath litPol ω 1 + 32 / 3) :=
      hind_eps.comp measurable_id (measurable_id.neg.add measurable_const)
    change (∫ ω : S.Ω, ((fun ω ↦ S.eps 1 ω 0) *
        (fun ω ↦ -S.statePath litPol ω 1 + 32 / 3)) ω ∂S.prob) = 0
    rw [hind2.integral_mul_eq_mul_integral (heps_int 1).aestronglyMeasurable
      (h1_int.neg.add (integrable_const _)).aestronglyMeasurable, heps_mean 1, zero_mul]
  have h2_mean : ∫ ω : S.Ω, S.statePath litPol ω 2 ∂S.prob = 32 := by
    have hsplit : (fun ω : S.Ω ↦ S.statePath litPol ω 2) =
        fun ω ↦ (S.statePath litPol ω 1 + 32 / 3) +
          S.eps 1 ω 0 * (-S.statePath litPol ω 1 + 32 / 3) := by
      ext ω; rw [hx2]; ring
    rw [hsplit, integral_add (f := fun ω ↦ S.statePath litPol ω 1 + 32 / 3)
        (g := fun ω ↦ S.eps 1 ω 0 * (-S.statePath litPol ω 1 + 32 / 3))
        (h1_int.add (integrable_const _)) hprod_int,
      integral_add (f := fun ω ↦ S.statePath litPol ω 1) (g := fun _ ↦ (32 / 3 : ℝ))
        h1_int (integrable_const _), h1_mean, hprod_mean, integral_const]
    have hμu : S.prob.real Set.univ = 1 := by simp
    rw [hμu, smul_eq_mul]; norm_num
  exact ⟨hOptMean, hOptVar, h2_mean, by rw [h2_mean]; dsimp [d]; norm_num⟩

/-- Concrete two-asset, two-period mean-variance problem (`n = 2, k = 1, T = 2`) with
$a_1 = 2 < 10 = a_2$, $\bm{c} = (1, 0)^\top$, $\bm{D} = 0$, $\bm{\Phi} = 0$, and
$\bm{\Sigma}_{\bm{\epsilon}} = \bm{I}_2$, satisfying $k < n$ and refuting the misprinted
inequality $h_{T-1}(\Lambda_{T-1}, \bm{f}_{T-1}) < a_{T-1}^2$ on line 335 of
`MMV_learning_one_column.tex` ($a_1^2 = 4 < 50 = h_1 < 100 = a_2^2 = \rho_1^2$). -/
def erratum3MVProblem : AttentionLQProblem 2 1 2 :=
  mvLQProblem
    (a := fun t ↦ if t = 0 then 2 else 10)
    (c := fun i ↦ if i = 0 then 1 else 0)
    (D := 0)
    (phi := 0)
    (sigmaEps := 1)
    (sigmaEta := 1)
    (theta := fun _ ↦ 1)
    (x0 := 0)
    (lambda0 := 0)
    (f0 := fun _ ↦ 0)
    (ha := fun t ↦ by fin_cases t <;> norm_num)
    (hEps := Matrix.PosSemidef.one)
    (hEta := Matrix.PosSemidef.one)
    (hEtaDiag := fun _ ↦ by simp)
    (hTheta := fun _ ↦ zero_lt_one)
    (hLam0 := le_rfl)

instance instHasPosDefPostReturnCov_erratum3MVProblem :
    HasPosDefPostReturnCov erratum3MVProblem where
  posDef_postReturnCov lam _ := by
    have heq : erratum3MVProblem.postReturnCov lam = 1 := by
      simp [erratum3MVProblem, AttentionLQProblem.postReturnCov_def]
    rw [heq]
    exact Matrix.PosDef.one

private lemma erratum3MVProblem_terminalPostReturnMean_not_ae_zero
    (S : GaussianShockSpace erratum3MVProblem) :
    ¬ (S.terminalPostReturnMean zero_lt_two =ᵐ[S.prob] 0) := by
  have hpt : ∀ ω : S.Ω, S.terminalPostReturnMean zero_lt_two ω ≠ 0 := by
    intro ω hzero
    have h1 : S.terminalPostReturnMean zero_lt_two ω = fun i ↦ if i = 0 then 1 else 0 := by
      rw [GaussianShockSpace.terminalPostReturnMean_def, AttentionLQProblem.postReturnMean_def]
      ext i; fin_cases i <;> simp [erratum3MVProblem]
    have h0 := congrFun (h1.symm.trans hzero) 0
    norm_num at h0
  intro hAe
  have hzero : S.prob {ω : S.Ω | ¬ S.terminalPostReturnMean zero_lt_two ω = 0} = 0 := by
    simpa [Filter.EventuallyEq, ae_iff] using hAe
  have hset : {ω : S.Ω | ¬ S.terminalPostReturnMean zero_lt_two ω = 0} = Set.univ :=
    Set.eq_univ_iff_forall.mpr hpt
  rw [hset, measure_univ] at hzero
  exact one_ne_zero hzero

/-- **Counterexample for Erratum 3 (Theorem 4.1 proof, line 335)**:
On `erratum3MVProblem` (`n = 2, k = 1, T = 2`, $a_1 = a_{T-1} = 2 < 10 = a_2 = a_T$), every
hypothesis of Theorem 4.1 holds, yet $h_1(0, \bm{0}) = 50$ satisfies
$a_{T-1}^2 = 4 < 50 = h_{T-1}(\Lambda_{T-1}, \bm{f}_{T-1}) < 100 = a_T^2 = \rho_{T-1}^2$,
refuting the printed base inequality $h_{T-1}(\Lambda_{T-1}, \bm{f}_{T-1}) < a_{T-1}^2$ on
line 335 of `MMV_learning_one_column.tex`. -/
theorem erratum3_h_T_minus_1_ge_a_T_minus_1_sq :
    HasPosDefPostReturnCov erratum3MVProblem ∧
      (∀ t : Fin 2, 1 < erratum3MVProblem.a t) ∧
      (∀ S : GaussianShockSpace erratum3MVProblem,
        ¬ (S.terminalPostReturnMean zero_lt_two =ᵐ[S.prob] 0)) ∧
      erratum3MVProblem.dpValueCoeff 1 0 (fun _ ↦ 0) = 50 ∧
      erratum3MVProblem.a ⟨0, zero_lt_two⟩ ^ 2 <
        erratum3MVProblem.dpValueCoeff 1 0 (fun _ ↦ 0) ∧
      ¬ (erratum3MVProblem.dpValueCoeff 1 0 (fun _ ↦ 0) <
        erratum3MVProblem.a ⟨0, zero_lt_two⟩ ^ 2) ∧
      erratum3MVProblem.dpValueCoeff 1 0 (fun _ ↦ 0) <
        erratum3MVProblem.a ⟨1, one_lt_two⟩ ^ 2 := by
  have ha0 : erratum3MVProblem.a ⟨0, zero_lt_two⟩ = 2 := rfl
  have ha1 : erratum3MVProblem.a ⟨1, one_lt_two⟩ = 10 := by
    simp [erratum3MVProblem]
  have hh1 : erratum3MVProblem.dpValueCoeff 1 0 (fun _ ↦ 0) = 50 := by
    rw [erratum3MVProblem.dpValueCoeff_succ one_lt_two, AttentionLQProblem.dpStageVal_def,
      AttentionLQProblem.dpPreVal_def]
    have hpost (lam sNorm : Fin 1 → ℝ) :
        erratum3MVProblem.dpPostVal ⟨1, one_lt_two⟩ (erratum3MVProblem.dpValueCoeff 2)
          (max 0 0) lam (fun _ ↦ 0) sNorm = 50 := by
      have h2 : erratum3MVProblem.dpValueCoeff 2 = fun _ _ ↦ (1 : ℝ) := by
        ext Λ' f'; rw [erratum3MVProblem.dpValueCoeff_T]; rfl
      have hm0 : erratum3MVProblem.dpWeightExpectation (erratum3MVProblem.dpValueCoeff 2)
          lam (fun _ ↦ 0) sNorm (max 0 (max 0 0 - ∑ j, lam j)) = 1 := by
        rw [h2]; simp [AttentionLQProblem.dpWeightExpectation_def]
      have hm1 : erratum3MVProblem.dpReturnFirstMoment (erratum3MVProblem.dpValueCoeff 2)
          lam (fun _ ↦ 0) sNorm (max 0 (max 0 0 - ∑ j, lam j)) =
          fun i ↦ if i = 0 then 1 else 0 := by
        rw [h2]; ext i; fin_cases i <;>
          simp [erratum3MVProblem, AttentionLQProblem.dpReturnFirstMoment_def]
      have hm2 : erratum3MVProblem.dpReturnSecondMoment (erratum3MVProblem.dpValueCoeff 2)
          lam (fun _ ↦ 0) sNorm (max 0 (max 0 0 - ∑ j, lam j)) =
          Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then (2 : ℝ) else 1 := by
        rw [h2]; ext i j; fin_cases i <;> fin_cases j <;>
          simp [erratum3MVProblem, AttentionLQProblem.dpReturnSecondMoment_def]; norm_num
      have hM22 : erratum3MVProblem.dpGainMatrix ⟨1, one_lt_two⟩ (erratum3MVProblem.dpValueCoeff 2)
          lam (fun _ ↦ 0) sNorm (max 0 (max 0 0 - ∑ j, lam j)) =
          Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then (2 : ℝ) else 1 := by
        rw [AttentionLQProblem.dpGainMatrix_def, hm2]
        ext i j; fin_cases i <;> fin_cases j <;> simp [erratum3MVProblem]
      have hInv : (erratum3MVProblem.dpGainMatrix ⟨1, one_lt_two⟩ (erratum3MVProblem.dpValueCoeff 2)
          lam (fun _ ↦ 0) sNorm (max 0 (max 0 0 - ∑ j, lam j)))⁻¹ =
          Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then (2⁻¹ : ℝ) else 1 := by
        rw [hM22]
        refine Matrix.inv_eq_right_inv ?_
        ext i j; fin_cases i <;> fin_cases j <;> simp
      simp only [AttentionLQProblem.dpPostVal_def, AttentionLQProblem.dpStateCoeff_def,
        AttentionLQProblem.dpCrossVec_def, hm0, hm1, hInv, ha1]
      simp [erratum3MVProblem, dotProduct, Matrix.mulVec]
      norm_num
    have hmax : max (0 : ℝ) (max 0 0) = max 0 0 := by norm_num
    rw [show (1 + 1 : ℕ) = 2 from rfl, hmax]
    simp_rw [hpost]
    rw [integral_const, smul_eq_mul, AttentionLQProblem.signalLaw_def]
    simp
  have ha_gt : ∀ t : Fin 2, 1 < erratum3MVProblem.a t := by
    intro t
    fin_cases t <;> dsimp only
    · rw [ha0]; norm_num
    · rw [ha1]; norm_num
  refine ⟨inferInstance, ha_gt,
    erratum3MVProblem_terminalPostReturnMean_not_ae_zero, hh1, ?_, ?_, ?_⟩
  · rw [hh1, ha0]; norm_num
  · rw [hh1, ha0]; norm_num
  · rw [hh1, ha1]; norm_num

end SourceErrataCounterexamples

end Papers.arxiv_2403_18528
