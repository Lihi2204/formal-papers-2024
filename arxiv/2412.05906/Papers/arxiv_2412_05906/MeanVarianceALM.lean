module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucky Li, "Reinforcement Learning for a
   Discrete-Time Linear-Quadratic Control Problem with an Application", arXiv:2412.05906 (v2),
   https://arxiv.org/abs/2412.05906v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2412_05906.BellmanStep
public import Papers.arxiv_2412_05906.ClosedFormLQ
public import Papers.arxiv_2412_05906.Defs
public import Papers.arxiv_2412_05906.OptimalLQ

/-!
# Mean--Variance Asset-Liability Management Model and Proposition 1

This module formalizes Section 3 (`Mean--Variance Model of Asset-liability Management`) of
`LQMVL20250202.tex` (`arXiv:2412.05906v2`):

1. **Wealth and liability dynamics**: discrete-time risk-free and risky asset
   wealth update `X_{t+1} = r_f X_t + r_t u_t` and exogenous liability update `l_{t+1} = q_t l_t`.
2. **Lagrange multiplier and coordinate-shift reductions (`\label{eq:mv1}`–`\label{eq:mv3}`)**:
   exact algebraic and expectation identities reducing the constrained terminal variance problem
   `Var(X_T - l_T)` subject to `E[X_T - l_T] = d` via `x_t = X_t - γ r_f^{-(T-t)}` to the
   unconstrained exploratory LQ problem `toLQControlParameters p` with `C = 0` and
   `Q_T = mat2 1 (-1) (-1) 1`.
3. **Closed-form MV-ALM solution**: specialization of Theorem `\ref{thm:Q}` to
   `C = 0`, establishing every closed-form entry of `P_t`, `G_t`, `G_t^{-1} H_t'`, `J*(t, x, l)`,
   and `π_t*(u)` verbatim, together with a non-vacuity witness on `section5MarketMVALM`.

## Main declarations

* `Papers.arxiv_2412_05906.mvWealthStep`, `Papers.arxiv_2412_05906.mvLiabilityStep`,
  `Papers.arxiv_2412_05906.mvShiftedWealth`,
  `Papers.arxiv_2412_05906.mvShiftedWealth_step`,
  `Papers.arxiv_2412_05906.mvShiftedWealth_terminal`,
  `Papers.arxiv_2412_05906.mvWealthStep_eq_nextX`,
  `Papers.arxiv_2412_05906.mvLiabilityStep_eq_nextY`: wealth, liability, and shifted-wealth
  recurrence identities and exact reduction from `eq:mv2` to `eq:mv3`.
* `Papers.arxiv_2412_05906.mvLagrangePointwise_eq`,
  `Papers.arxiv_2412_05906.mvLagrangeExpectation_eq`,
  `Papers.arxiv_2412_05906.mvVariance_eq_shifted_expectation`: Lagrange multiplier equivalence
  and variance identity for terminal net wealth `X_T - l_T`.
* `Papers.arxiv_2412_05906.mvQuadExpectation_eq_condQuadExpectation`,
  `Papers.arxiv_2412_05906.prop_Q`,
  `Papers.arxiv_2412_05906.section5MarketMVALM_prop_Q_witness`: Proposition `\ref{prop:Q}`
  closed-form optimal value function, Riccati matrix entries, and Gaussian feedback policy for 1D
  MV-ALM, plus benchmark market instantiation.

## Source correspondence

* Section 3 (`\label{eq:mv}`, and
  `\label{prop:Q}`) of `LQMVL20250202.tex` (`arXiv:2412.05906v2`).

## Formalization Notes

* None in Section 3: because `C = 0` in the MV-ALM model, the missing `\rho` factor in
  `C \bar C` vanishes, so Proposition `\ref{prop:Q}` holds verbatim as stated.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal RealInnerProductSpace MatrixOrder

namespace Papers.arxiv_2412_05906

/-! ### 1. Wealth--Liability Dynamics, Coordinate Shift, and Lagrange Equivalence -/

/-- One-period wealth update `X_{t+1} = r_f X_t + r_t u_t` with risk-free gross return `r_f`,
risky excess return `r_t`, and risky allocation `u_t`. -/
def mvWealthStep (rf r u X : ℝ) : ℝ := rf * X + r * u

theorem mvWealthStep_def (rf r u X : ℝ) : mvWealthStep rf r u X = rf * X + r * u := rfl

/-- One-period exogenous liability update `l_{t+1} = q_t l_t`. -/
def mvLiabilityStep (q l : ℝ) : ℝ := q * l

theorem mvLiabilityStep_def (q l : ℝ) : mvLiabilityStep q l = q * l := rfl

/-- Shifted state variable `x_t := X_t - γ r_f^{-(T - t)}` transforming the Lagrange-relaxed
MV-ALM problem into a homogeneous LQ problem. -/
def mvShiftedWealth (rf gamma : ℝ) (T t : ℕ) (X : ℝ) : ℝ :=
  X - gamma * rf ^ (-(T - t : ℤ))

theorem mvShiftedWealth_def (rf gamma : ℝ) (T t : ℕ) (X : ℝ) :
    mvShiftedWealth rf gamma T t X = X - gamma * rf ^ (-(T - t : ℤ)) := rfl

/-- Invariance of the wealth transition law under `x_t = X_t - γ r_f^{-(T - t)}` for `r_f ≠ 0`:
`x_{t+1} = r_f x_t + r_t u_t`. -/
theorem mvShiftedWealth_step {rf : ℝ} (hrf : rf ≠ 0) (gamma : ℝ) (T t : ℕ)
    (r u X : ℝ) :
    mvShiftedWealth rf gamma T (t + 1) (mvWealthStep rf r u X) =
      mvWealthStep rf r u (mvShiftedWealth rf gamma T t X) := by
  rw [mvShiftedWealth_def, mvShiftedWealth_def, mvWealthStep_def, mvWealthStep_def]
  have hexp : -((T : ℤ) - (t + 1 : ℕ)) = -((T : ℤ) - (t : ℕ)) + 1 := by omega
  rw [hexp, zpow_add_one₀ hrf]
  ring

/-- At maturity `t = T`, `x_T = X_T - γ`. -/
@[simp] theorem mvShiftedWealth_terminal (rf gamma : ℝ) (T : ℕ) (X : ℝ) :
    mvShiftedWealth rf gamma T T X = X - gamma := by
  simp [mvShiftedWealth_def]

/-- Pointwise algebraic identity for the Lagrange relaxation:
`(X - l)² - d² - 2 γ ((X - l) - d) = (X - γ - l)² - (γ - d)²`. -/
theorem mvLagrangePointwise_eq (X l d gamma : ℝ) :
    (X - l) ^ 2 - d ^ 2 - 2 * gamma * ((X - l) - d) =
      (X - gamma - l) ^ 2 - (gamma - d) ^ 2 := by
  ring

/-- Expectation identity for the Lagrange relaxation on any probability space `(Ω, P)` for
square-integrable terminal wealth `X` and terminal liability `l`. -/
theorem mvLagrangeExpectation_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X l : Ω → ℝ} (hX : MemLp X 2 P) (hl : MemLp l 2 P)
    (d gamma : ℝ) :
    (∫ ω, (X ω - l ω) ^ 2 ∂P) - d ^ 2 - 2 * gamma * ((∫ ω, X ω - l ω ∂P) - d) =
      (∫ ω, (X ω - gamma - l ω) ^ 2 ∂P) - (gamma - d) ^ 2 := by
  have h1 : Integrable (fun ω ↦ (X ω - l ω) ^ 2) P := (hX.sub hl).integrable_sq
  have h2 : Integrable (fun ω ↦ X ω - l ω) P := (hX.sub hl).integrable one_le_two
  have h2g : Integrable (fun ω ↦ 2 * gamma * (X ω - l ω)) P := h2.const_mul (2 * gamma)
  have h12 : Integrable (fun ω ↦ (X ω - l ω) ^ 2 - 2 * gamma * (X ω - l ω)) P := h1.sub h2g
  have hpt : (fun ω ↦ (X ω - gamma - l ω) ^ 2) =
      fun ω ↦ ((X ω - l ω) ^ 2 - 2 * gamma * (X ω - l ω)) + gamma ^ 2 := funext fun ω ↦ by ring
  rw [hpt, integral_add h12 (integrable_const (gamma ^ 2)),
    integral_sub h1 h2g, integral_const_mul, integral_const,
    probReal_univ, one_smul]
  ring

/-- Under the target expected surplus constraint `E[X_T - l_T] = d`, the terminal net-wealth
variance equals `E[(X_T - γ - l_T)²] - (γ - d)²` for every Lagrange multiplier `γ`. -/
theorem mvVariance_eq_shifted_expectation {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X l : Ω → ℝ} (hX : MemLp X 2 P) (hl : MemLp l 2 P)
    {d : ℝ} (hmean : (∫ ω, X ω - l ω ∂P) = d) (gamma : ℝ) :
    ProbabilityTheory.variance (fun ω ↦ X ω - l ω) P =
      (∫ ω, (X ω - gamma - l ω) ^ 2 ∂P) - (gamma - d) ^ 2 := by
  have hsub : MemLp (fun ω ↦ X ω - l ω) 2 P := hX.sub hl
  rw [variance_eq_sub hsub, hmean]
  have h := mvLagrangeExpectation_eq P hX hl d gamma
  rw [hmean, sub_self, mul_zero, sub_zero] at h
  simpa using h

/-! ### 2. Bridge to `LQControlParameters 1` and Closed-Form MV-ALM Solution -/

/-- Substituting `r_f = A` and `r_t = B + D w_t^x` into `mvWealthStep` yields `nextX` on the
embedded LQ parameters `toLQControlParameters p`. -/
theorem mvWealthStep_eq_nextX (p : MVALMParameters) (x u wX : ℝ) :
    mvWealthStep p.A (p.B + p.D * wX) u x =
      nextX (toLQControlParameters p) x (WithLp.toLp 2 fun _ : Fin 1 ↦ u) wX := by
  rw [mvWealthStep_def, nextX_def, toLQControlParameters_A, inner_toLQControlParameters_B,
    toLQControlParameters_C, inner_toLQControlParameters_D]
  ring

/-- Substituting `q_t = \bar A + \bar C w_t^l` into `mvLiabilityStep` yields `nextY` on the
embedded LQ parameters `toLQControlParameters p`. -/
theorem mvLiabilityStep_eq_nextY (p : MVALMParameters) (l wL : ℝ) :
    mvLiabilityStep (p.aBar + p.cBar * wL) l =
      nextY (toLQControlParameters p) l wL := by
  rw [mvLiabilityStep_def, nextY_def, toLQControlParameters_aBar, toLQControlParameters_cBar]
  ring

/-- For any symmetric `2 × 2` matrix `P`, `mvQuadExpectation` coincides with
`condQuadExpectation` on the embedded 1D LQ control problem `toLQControlParameters p`. -/
theorem mvQuadExpectation_eq_condQuadExpectation (p : MVALMParameters) {Ω : Type*}
    [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (noise : CorrelatedWhiteNoise Ω p.rho) {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.IsSymm)
    (x l u : ℝ) :
    mvQuadExpectation p P x l u =
      condQuadExpectation (toLQControlParameters p) noise P x l
        (WithLp.toLp 2 (fun _ : Fin 1 ↦ u)) := by
  let noise' : CorrelatedWhiteNoise Ω (toLQControlParameters p).rho :=
    { wX := noise.wX, wY := noise.wY, memLp_wX := noise.memLp_wX, memLp_wY := noise.memLp_wY,
      mean_wX := noise.mean_wX, mean_wY := noise.mean_wY,
      secondMoment_wX := noise.secondMoment_wX, secondMoment_wY := noise.secondMoment_wY,
      corr_wX_wY := noise.corr_wX_wY }
  change mvQuadExpectation p P x l u =
    condQuadExpectation (toLQControlParameters p) noise' P x l
      (WithLp.toLp 2 (fun _ : Fin 1 ↦ u))
  rw [condQuadExpectation_eq, mvQuadExpectation_def]
  simp only [toLQControlParameters_A, inner_toLQControlParameters_B, toLQControlParameters_C,
    inner_toLQControlParameters_D, toLQControlParameters_aBar, toLQControlParameters_cBar,
    toLQControlParameters_rho]
  rw [(hP.apply 1 0).symm]
  ring

/-- Closed-form optimal value function `J*(t, x_t, l_t)`, Riccati matrix entries `P_t`, control
Hessian `G_t`, gain vector `G_t^{-1} H_t'`, and Gaussian feedback control policy `π_t*(u)` for the
discrete-time MV-ALM problem (`C = 0`). -/
theorem prop_Q (p : MVALMParameters) :
    let q := toLQControlParameters p
    let s := p.B ^ 2 + p.D ^ 2
    let r1 := p.A ^ 2 * p.D ^ 2 / s
    let r2 := (p.A * p.aBar * p.D ^ 2 - p.rho * p.A * p.B * p.cBar * p.D) / s
    let r2' := (p.aBar * p.D ^ 2 - p.rho * p.B * p.cBar * p.D) / s
    let r3 := p.aBar ^ 2 + p.cBar ^ 2
    (∀ t ≤ p.T,
      repairedRiccatiMatrix q t 0 0 = r1 ^ (p.T - t) ∧
      repairedRiccatiMatrix q t 0 1 = -r2 ^ (p.T - t) ∧
      repairedRiccatiMatrix q t 0 1 = -(p.A ^ (p.T - t) * r2' ^ (p.T - t)) ∧
      repairedRiccatiMatrix q t 1 0 = repairedRiccatiMatrix q t 0 1 ∧
      repairedRiccatiMatrix q t 1 1 =
        -(∑ j ∈ Finset.Ico t p.T,
          ((p.aBar * p.D - p.rho * p.B * p.cBar) ^ 2 / s) ^ (p.T - j - 1) *
            ((p.aBar * p.B + p.rho * p.cBar * p.D) ^ 2 / s) * r3 ^ (j - t)) +
          r3 ^ (p.T - t) ∧
      ∀ {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
        (noise : CorrelatedWhiteNoise Ω q.rho) (x l : ℝ),
        optimalValueFunction q noise t x l =
          ⟪stateVec x l, (repairedRiccatiMatrix q t).toEuclideanLin (stateVec x l)⟫ +
            (p.lam / 2) * Real.log (1 / (Real.pi * p.lam)) * (p.T - t) +
            (p.lam / 2) * Real.log s * (p.T - t) +
            (p.lam / 4) * Real.log r1 * (p.T - t - 1) * (p.T - t)) ∧
    (∀ t < p.T, ∀ x l : ℝ,
      let mean := -(p.A * p.B / s * x -
        ((p.aBar * p.D - p.rho * p.B * p.cBar) / (p.A * p.D)) ^ (p.T - t - 1) *
          ((p.aBar * p.B + p.rho * p.cBar * p.D) / s) * l)
      let var := (p.lam / 2) * (s * r1 ^ (p.T - t - 1))⁻¹
      (repairedRiccatiG q (repairedRiccatiMatrix q (t + 1))).PosDef ∧
      repairedRiccatiG q (repairedRiccatiMatrix q (t + 1)) 0 0 = s * r1 ^ (p.T - t - 1) ∧
      (-((repairedRiccatiG q (repairedRiccatiMatrix q (t + 1)))⁻¹.toEuclideanLin
        ((Matrix.transpose (repairedRiccatiH q (repairedRiccatiMatrix q (t + 1)))).toEuclideanLin
          (stateVec x l)))) 0 = mean ∧
      ((p.lam / 2) • (repairedRiccatiG q (repairedRiccatiMatrix q (t + 1)))⁻¹) 0 0 = var ∧
      optimalFeedbackPolicy q t x l =
        (gaussianReal mean var.toNNReal).map (EuclideanSpace.single 0)) := by
  intro q s r1 r2 r2' r3
  have hbd_ne : p.B ^ 2 + p.D ^ 2 ≠ 0 := p.bd_ne_zero
  have hA_ne : p.A ≠ 0 := p.A_ne_zero
  have hD_ne : p.D ≠ 0 := p.D_ne_zero
  have hBD_q : q.B 0 ≠ 0 ∨ q.D 0 ≠ 0 := Or.inr (by simpa [q] using hD_ne)
  have hs_eq : q.B 0 ^ 2 + q.D 0 ^ 2 = s := by simp [q, s]
  have hr1_eq : (q.A ^ 2 + q.C ^ 2) -
      (q.A * q.B 0 + q.C * q.D 0) ^ 2 / (q.B 0 ^ 2 + q.D 0 ^ 2) = r1 := by
    simp only [q, toLQControlParameters_A, toLQControlParameters_B, toLQControlParameters_C,
      toLQControlParameters_D, r1, s]
    field_simp; ring
  have hr1_pos : 0 < (q.A ^ 2 + q.C ^ 2) -
      (q.A * q.B 0 + q.C * q.D 0) ^ 2 / (q.B 0 ^ 2 + q.D 0 ^ 2) := by
    rw [hr1_eq]; exact div_pos p.ad_sq_pos p.bd_pos
  have hr2_eq : (q.A * q.aBar + q.rho * q.C * q.cBar) -
      (q.aBar * q.B 0 + q.rho * q.cBar * q.D 0) * (q.A * q.B 0 + q.C * q.D 0) /
        (q.B 0 ^ 2 + q.D 0 ^ 2) = r2 := by
    simp only [q, toLQControlParameters_A, toLQControlParameters_B, toLQControlParameters_C,
      toLQControlParameters_D, toLQControlParameters_aBar, toLQControlParameters_cBar,
      toLQControlParameters_rho, r2, s]
    field_simp; ring
  have hr3_eq : q.aBar ^ 2 + q.cBar ^ 2 = r3 := by simp [q, r3]
  have hb_eq : (q.aBar * q.B 0 + q.rho * q.cBar * q.D 0) ^ 2 / (q.B 0 ^ 2 + q.D 0 ^ 2) =
      (p.aBar * p.B + p.rho * p.cBar * p.D) ^ 2 / s := by simp [q, s]
  have hratio_sq : r2 ^ 2 / r1 = (p.aBar * p.D - p.rho * p.B * p.cBar) ^ 2 / s := by
    dsimp only [r1, r2, s]; field_simp
  have hratio : r2 / r1 = (p.aBar * p.D - p.rho * p.B * p.cBar) / (p.A * p.D) := by
    dsimp only [r1, r2, s]; field_simp
  have hr2_prod : r2 = p.A * r2' := by dsimp only [r2, r2', s]; ring
  obtain ⟨hmat, hpol⟩ := thm_Q_repaired q (toLQControlParameters_QT p) hBD_q hr1_pos p.hlam
  refine ⟨fun t ht ↦ ?_, fun t ht x l ↦ ?_⟩
  · obtain ⟨h00, h01, h10, h11, hent, hval⟩ := hmat t ht
    rw [hr1_eq] at h00
    rw [hr2_eq] at h01
    rw [hr1_eq, hr2_eq, hb_eq, hr3_eq, hratio_sq] at h11
    rw [hr1_eq, hs_eq] at hent
    refine ⟨h00, h01, ?_, h10, h11, fun noise x l ↦ ?_⟩
    · rw [h01, hr2_prod, mul_pow]; rfl
    · rw [hval noise x l, hent]
      simp only [q, toLQControlParameters_T, toLQControlParameters_lam]
      ring
  · obtain ⟨hG, hG00, hmean, hvar, hopt⟩ := hpol t ht x l
    rw [hr1_eq, hs_eq] at hG00 hvar
    rw [hr1_eq, hr2_eq, hs_eq] at hmean hopt
    refine ⟨hG, hG00, ?_, hvar, ?_⟩
    · rw [hmean, hratio]
      simp only [q, toLQControlParameters_A, toLQControlParameters_B, toLQControlParameters_C,
        toLQControlParameters_D, toLQControlParameters_aBar, toLQControlParameters_cBar,
        toLQControlParameters_rho, toLQControlParameters_T]
      ring
    · rw [hopt]
      congr 2
      rw [hratio]
      simp only [q, toLQControlParameters_A, toLQControlParameters_B, toLQControlParameters_C,
        toLQControlParameters_D, toLQControlParameters_aBar, toLQControlParameters_cBar,
        toLQControlParameters_rho, toLQControlParameters_T]
      ring

/-- Non-vacuity witness for `prop_Q` on `section5MarketMVALM`. -/
theorem section5MarketMVALM_prop_Q_witness :
    ∃ hρ : (toLQControlParameters section5MarketMVALM).rho ^ 2 ≤ 1,
      ∀ t ≤ section5MarketMVALM.T, ∀ x l : ℝ,
        optimalValueFunction (toLQControlParameters section5MarketMVALM)
          (correlatedWhiteNoiseStd (toLQControlParameters section5MarketMVALM).rho hρ) t x l =
          ⟪stateVec x l,
            (repairedRiccatiMatrix (toLQControlParameters section5MarketMVALM) t).toEuclideanLin
              (stateVec x l)⟫ +
            (section5MarketMVALM.lam / 2) *
              Real.log (1 / (Real.pi * section5MarketMVALM.lam)) *
              (section5MarketMVALM.T - t) +
            (section5MarketMVALM.lam / 2) *
              Real.log (section5MarketMVALM.B ^ 2 + section5MarketMVALM.D ^ 2) *
              (section5MarketMVALM.T - t) +
            (section5MarketMVALM.lam / 4) *
              Real.log (section5MarketMVALM.A ^ 2 * section5MarketMVALM.D ^ 2 /
                (section5MarketMVALM.B ^ 2 + section5MarketMVALM.D ^ 2)) *
              (section5MarketMVALM.T - t - 1) * (section5MarketMVALM.T - t) := by
  have hρ : (toLQControlParameters section5MarketMVALM).rho ^ 2 ≤ 1 := by
    rw [toLQControlParameters_rho, section5MarketMVALM_rho]; norm_num
  exact ⟨hρ, fun t ht x l ↦
    (prop_Q section5MarketMVALM).1 t ht |>.2.2.2.2.2
      (correlatedWhiteNoiseStd (toLQControlParameters section5MarketMVALM).rho hρ) x l⟩

end Papers.arxiv_2412_05906
