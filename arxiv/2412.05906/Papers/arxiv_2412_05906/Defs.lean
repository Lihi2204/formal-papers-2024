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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Core Definitions, Noise Model, and Riccati Operators (`arXiv:2412.05906`)

This module defines the shared probability-space model of correlated white noise, the discrete-time
exploratory linear-quadratic (LQ) control parameters, the one-dimensional mean--variance
asset-liability management (MV-ALM) parameters, state transition equations, and both the paper's
and repaired backward Riccati operators from `LQMVL20250202.tex`
(`arXiv:2412.05906v2`).

## Main declarations

* `Papers.arxiv_2412_05906.CorrelatedWhiteNoise`,
  `Papers.arxiv_2412_05906.StdGaussianPair`,
  `Papers.arxiv_2412_05906.correlatedWhiteNoiseStd`,
  `Papers.arxiv_2412_05906.nonempty_correlatedWhiteNoiseStd`,
  `Papers.arxiv_2412_05906.exists_correlatedWhiteNoise`: unit-variance correlated white noise
  pairs `(wX, wY)` with covariance `rho` and explicit bivariate standard Gaussian construction on
  `ℝ × ℝ` for every `rho ∈ [-1, 1]`.
* `Papers.arxiv_2412_05906.mat2`, `Papers.arxiv_2412_05906.stateVec`,
  `Papers.arxiv_2412_05906.inner_matrix_stateVec`: two-by-two real matrix constructor and
  two-dimensional Euclidean state vector `(x, y)' ∈ EuclideanSpace ℝ (Fin 2)`.
* `Papers.arxiv_2412_05906.LQControlParameters`,
  `Papers.arxiv_2412_05906.benchmarkMarketLQ`,
  `Papers.arxiv_2412_05906.MVALMParameters`,
  `Papers.arxiv_2412_05906.section5MarketMVALM`,
  `Papers.arxiv_2412_05906.toLQControlParameters`: model parameter structures, benchmark market
  configurations, and embedding of 1D MV-ALM (`C = 0`) into `LQControlParameters 1`.
* `Papers.arxiv_2412_05906.nextX`, `Papers.arxiv_2412_05906.nextY`: controlled wealth/state
  and exogenous liability/state transition equations.
* `Papers.arxiv_2412_05906.paperRiccatiF`, `Papers.arxiv_2412_05906.paperRiccatiH`,
  `Papers.arxiv_2412_05906.paperRiccatiG`, `Papers.arxiv_2412_05906.paperRiccatiStep`,
  `Papers.arxiv_2412_05906.paperRiccatiMatrix`,
  `Papers.arxiv_2412_05906.repairedRiccatiF`, `Papers.arxiv_2412_05906.repairedRiccatiH`,
  `Papers.arxiv_2412_05906.repairedRiccatiG`, `Papers.arxiv_2412_05906.repairedRiccatiStep`,
  `Papers.arxiv_2412_05906.repairedRiccatiMatrix`: paper and repaired backward Riccati
  operators with full coordinate and symmetry APIs.
* `Papers.arxiv_2412_05906.mvQuadExpectation`, `Papers.arxiv_2412_05906.mvEvalMatrix`,
  `Papers.arxiv_2412_05906.mBar`: 1D MV-ALM quadratic expectation and policy-evaluation matrix
  operators.

## Source correspondence

* Section 2, Section 3,
  Section 4.1, Section 5, and Appendix A of
  `LQMVL20250202.tex` (`arXiv:2412.05906v2`).

## Formalization Notes

* In `\label{lem:P}` and `\label{thm:general}`, the off-diagonal entries of `F_t` omit `\rho`
  (writing `C \bar C` instead of `\rho C \bar C`), and `\label{lem:P}` uses `P` rather than
  `(P + Pᵀ) / 2` for general `2 × 2` matrices `P`. Both `paperRiccati*` and `repairedRiccati*`
  are defined here for downstream comparison and counterexamples.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2412_05906

/-! ### 1. Correlated White Noise and Standard Gaussian Product Witness -/

/-- One-period correlated unit-variance white noise pair `(wX, wY)` on a probability space
`(Ω, volume)` with cross-correlation `E[wX * wY] = rho`. -/
structure CorrelatedWhiteNoise (Ω : Type*) [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] (rho : ℝ) where
  /-- Noise driving the controlled state component. -/
  wX : Ω → ℝ
  /-- Noise driving the exogenous state component. -/
  wY : Ω → ℝ
  /-- Square-integrability of `wX`. -/
  memLp_wX : MemLp wX 2 volume
  /-- Square-integrability of `wY`. -/
  memLp_wY : MemLp wY 2 volume
  /-- Zero mean of `wX`. -/
  mean_wX : ∫ ω, wX ω = 0
  /-- Zero mean of `wY`. -/
  mean_wY : ∫ ω, wY ω = 0
  /-- Unit variance of `wX`. -/
  secondMoment_wX : ∫ ω, (wX ω) ^ 2 = 1
  /-- Unit variance of `wY`. -/
  secondMoment_wY : ∫ ω, (wY ω) ^ 2 = 1
  /-- Cross-correlation `E[wX * wY] = rho`. -/
  corr_wX_wY : ∫ ω, wX ω * wY ω = rho

/-- Sample space `ℝ × ℝ` equipped with the independent standard bivariate Gaussian product
measure `Measure.prod (gaussianReal 0 1) (gaussianReal 0 1)`. -/
def StdGaussianPair : Type := ℝ × ℝ

instance instMeasureSpaceStdGaussianPair : MeasureSpace StdGaussianPair where
  toMeasurableSpace := inferInstanceAs (MeasurableSpace (ℝ × ℝ))
  volume := Measure.prod (gaussianReal 0 1) (gaussianReal 0 1)

instance instIsProbabilityMeasureStdGaussianPair :
    IsProbabilityMeasure (volume : Measure StdGaussianPair) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.prod (gaussianReal 0 1) (gaussianReal 0 1)))

/-- Volume measure on `StdGaussianPair` is the product of two standard normal laws. -/
theorem volume_stdGaussianPair :
    (volume : Measure StdGaussianPair) = Measure.prod (gaussianReal 0 1) (gaussianReal 0 1) :=
  rfl

/-- Explicit Cholesky construction `wX(p) = p.1`, `wY(p) = rho * p.1 + √(1 - rho^2) * p.2` on
`ℝ × ℝ` with `Measure.prod (gaussianReal 0 1) (gaussianReal 0 1)` for any `rho ^ 2 ≤ 1`. -/
def correlatedWhiteNoiseStd (rho : ℝ) (hrho : rho ^ 2 ≤ 1) :
    CorrelatedWhiteNoise StdGaussianPair rho := by
  set μ₁ : Measure ℝ := gaussianReal 0 1
  have h2_id : MemLp (id : ℝ → ℝ) 2 μ₁ := memLp_id_gaussianReal 2
  have h2_fst : MemLp (fun q : StdGaussianPair ↦ Prod.fst q) 2 volume :=
    h2_id.comp_measurePreserving
      (measurePreserving_fst : MeasurePreserving Prod.fst (μ₁.prod μ₁) μ₁)
  have h2_snd : MemLp (fun q : StdGaussianPair ↦ Prod.snd q) 2 volume :=
    h2_id.comp_measurePreserving
      (measurePreserving_snd : MeasurePreserving Prod.snd (μ₁.prod μ₁) μ₁)
  set s : ℝ := Real.sqrt (1 - rho ^ 2)
  have hfst : ∀ f : ℝ → ℝ, (∫ q : ℝ × ℝ, f q.1 ∂(μ₁.prod μ₁)) = ∫ x, f x ∂μ₁ := fun f ↦ by
    have h : (fun q : ℝ × ℝ ↦ f q.1) = fun q ↦ f q.1 * (1 : ℝ) := funext fun q ↦ (mul_one _).symm
    rw [h, integral_prod_mul f (fun _ : ℝ ↦ (1 : ℝ)), integral_const, probReal_univ, one_smul,
      mul_one]
  have hsnd : ∀ g : ℝ → ℝ, (∫ q : ℝ × ℝ, g q.2 ∂(μ₁.prod μ₁)) = ∫ y, g y ∂μ₁ := fun g ↦ by
    have h : (fun q : ℝ × ℝ ↦ g q.2) = fun q ↦ (1 : ℝ) * g q.2 := funext fun q ↦ (one_mul _).symm
    rw [h, integral_prod_mul (fun _ : ℝ ↦ (1 : ℝ)) g, integral_const, probReal_univ, one_smul,
      one_mul]
  have hmean_fst : (∫ q : StdGaussianPair, Prod.fst q) = 0 := by
    change (∫ q : ℝ × ℝ, q.1 ∂(μ₁.prod μ₁)) = 0
    rw [hfst (fun x ↦ x), integral_id_gaussianReal]
  have hmean_snd : (∫ q : StdGaussianPair, Prod.snd q) = 0 := by
    change (∫ q : ℝ × ℝ, q.2 ∂(μ₁.prod μ₁)) = 0
    rw [hsnd (fun y ↦ y), integral_id_gaussianReal]
  have hsq_id : (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1) = 1 := by
    have h := variance_eq_sub (memLp_id_gaussianReal 2 (μ := (0 : ℝ)) (v := (1 : ℝ≥0)))
    rw [variance_id_gaussianReal] at h
    change (1 : ℝ) = (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1) - (∫ x : ℝ, x ∂gaussianReal 0 1) ^ 2 at h
    rw [integral_id_gaussianReal] at h
    linarith
  have hsq_fst : (∫ q : StdGaussianPair, (Prod.fst q) ^ 2) = 1 := by
    change (∫ q : ℝ × ℝ, q.1 ^ 2 ∂(μ₁.prod μ₁)) = 1
    rw [hfst (fun x ↦ x ^ 2), hsq_id]
  have hsq_snd : (∫ q : StdGaussianPair, (Prod.snd q) ^ 2) = 1 := by
    change (∫ q : ℝ × ℝ, q.2 ^ 2 ∂(μ₁.prod μ₁)) = 1
    rw [hsnd (fun y ↦ y ^ 2), hsq_id]
  have hprod : (∫ q : StdGaussianPair, Prod.fst q * Prod.snd q) = 0 := by
    change (∫ q : ℝ × ℝ, q.1 * q.2 ∂(μ₁.prod μ₁)) = 0
    rw [integral_prod_mul (fun x : ℝ ↦ x) (fun y : ℝ ↦ y), integral_id_gaussianReal, mul_zero]
  have hmean_wY : (∫ q : StdGaussianPair, rho * Prod.fst q + s * Prod.snd q) = 0 := by
    rw [integral_add ((h2_fst.integrable one_le_two).const_mul rho)
        ((h2_snd.integrable one_le_two).const_mul s),
      integral_const_mul, integral_const_mul, hmean_fst, hmean_snd, mul_zero, mul_zero, add_zero]
  have hint_sq1 : Integrable (fun q : StdGaussianPair ↦ (Prod.fst q) ^ 2) volume :=
    h2_fst.integrable_sq
  have hint_prod : Integrable (fun q : StdGaussianPair ↦ Prod.fst q * Prod.snd q) volume :=
    h2_fst.integrable_mul h2_snd
  have hsq_wY : (∫ q : StdGaussianPair, (rho * Prod.fst q + s * Prod.snd q) ^ 2) = 1 := by
    have hpt : (fun q : StdGaussianPair ↦ (rho * Prod.fst q + s * Prod.snd q) ^ 2) =
        fun q : StdGaussianPair ↦ (rho ^ 2 * (Prod.fst q) ^ 2 +
          2 * rho * s * (Prod.fst q * Prod.snd q)) + s ^ 2 * (Prod.snd q) ^ 2 :=
      funext fun q : StdGaussianPair ↦ by ring
    have hiAB : Integrable (fun q : StdGaussianPair ↦
        rho ^ 2 * (Prod.fst q) ^ 2 + 2 * rho * s * (Prod.fst q * Prod.snd q)) volume :=
      (hint_sq1.const_mul (rho ^ 2)).add (hint_prod.const_mul (2 * rho * s))
    rw [hpt, integral_add hiAB (h2_snd.integrable_sq.const_mul (s ^ 2)),
      integral_add (hint_sq1.const_mul (rho ^ 2)) (hint_prod.const_mul (2 * rho * s)),
      integral_const_mul, integral_const_mul, integral_const_mul, hsq_fst, hprod, hsq_snd]
    have hs2 : s ^ 2 = 1 - rho ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hrho)
    linarith
  have hcorr : (∫ q : StdGaussianPair, Prod.fst q * (rho * Prod.fst q + s * Prod.snd q)) =
      rho := by
    have hpt : (fun q : StdGaussianPair ↦ Prod.fst q * (rho * Prod.fst q + s * Prod.snd q)) =
        fun q : StdGaussianPair ↦ rho * (Prod.fst q) ^ 2 + s * (Prod.fst q * Prod.snd q) :=
      funext fun q : StdGaussianPair ↦ by ring
    rw [hpt, integral_add (hint_sq1.const_mul rho) (hint_prod.const_mul s),
      integral_const_mul, integral_const_mul, hsq_fst, hprod]
    ring
  exact
    { wX := fun q ↦ Prod.fst q
      wY := fun q ↦ rho * Prod.fst q + s * Prod.snd q
      memLp_wX := h2_fst
      memLp_wY := (h2_fst.const_mul rho).add (h2_snd.const_mul s)
      mean_wX := hmean_fst
      mean_wY := hmean_wY
      secondMoment_wX := hsq_fst
      secondMoment_wY := hsq_wY
      corr_wX_wY := hcorr }

@[simp] theorem correlatedWhiteNoiseStd_wX (rho : ℝ) (hrho : rho ^ 2 ≤ 1)
    (q : StdGaussianPair) :
    (correlatedWhiteNoiseStd rho hrho).wX q = Prod.fst q := rfl

@[simp] theorem correlatedWhiteNoiseStd_wY (rho : ℝ) (hrho : rho ^ 2 ≤ 1)
    (q : StdGaussianPair) :
    (correlatedWhiteNoiseStd rho hrho).wY q =
      rho * Prod.fst q + Real.sqrt (1 - rho ^ 2) * Prod.snd q := rfl

/-- Nonemptiness of correlated white noise on `StdGaussianPair` for every `rho ∈ [-1, 1]`. -/
theorem nonempty_correlatedWhiteNoiseStd {rho : ℝ} (hrho : rho ∈ Set.Icc (-1 : ℝ) 1) :
    Nonempty (CorrelatedWhiteNoise StdGaussianPair rho) :=
  ⟨correlatedWhiteNoiseStd rho (by nlinarith [hrho.1, hrho.2])⟩

/-- Existence of a probability space carrying a correlated white noise pair for every
`rho ∈ [-1, 1]`. -/
theorem exists_correlatedWhiteNoise {rho : ℝ} (hrho : rho ∈ Set.Icc (-1 : ℝ) 1) :
    ∃ (Ω : Type) (_ : MeasureSpace Ω) (_ : IsProbabilityMeasure (volume : Measure Ω)),
      Nonempty (CorrelatedWhiteNoise Ω rho) :=
  ⟨StdGaussianPair, inferInstance, inferInstance, nonempty_correlatedWhiteNoiseStd hrho⟩

/-! ### 2. Two-by-Two Matrices and Two-Dimensional Euclidean State Vectors -/

/-- Construct a `2 × 2` real matrix from its four scalar entries `(a, b; c, d)`. -/
def mat2 (a b c d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d)

@[simp] theorem mat2_00 (a b c d : ℝ) : mat2 a b c d 0 0 = a := rfl
@[simp] theorem mat2_01 (a b c d : ℝ) : mat2 a b c d 0 1 = b := rfl
@[simp] theorem mat2_10 (a b c d : ℝ) : mat2 a b c d 1 0 = c := rfl
@[simp] theorem mat2_11 (a b c d : ℝ) : mat2 a b c d 1 1 = d := rfl

/-- Any matrix `mat2 a b b d` with equal off-diagonal entries is symmetric. -/
theorem mat2_isSymm (a b d : ℝ) : (mat2 a b b d).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Two-dimensional state vector `(x, y)' ∈ EuclideanSpace ℝ (Fin 2)`. -/
def stateVec (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then x else y

theorem stateVec_def (x y : ℝ) :
    stateVec x y = WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then x else y := rfl

@[simp] theorem stateVec_0 (x y : ℝ) : stateVec x y 0 = x := rfl
@[simp] theorem stateVec_1 (x y : ℝ) : stateVec x y 1 = y := rfl

/-- Coordinate expansion of `⟪stateVec x y, M.toEuclideanLin (stateVec x y)⟫` for any
`M : Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem inner_matrix_stateVec (M : Matrix (Fin 2) (Fin 2) ℝ) (x y : ℝ) :
    ⟪stateVec x y, M.toEuclideanLin (stateVec x y)⟫ =
      M 0 0 * x ^ 2 + (M 0 1 + M 1 0) * x * y + M 1 1 * y ^ 2 := by
  simp [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]
  ring

/-! ### 3. LQ Control and 1D MV-ALM Parameters and State Dynamics -/

/-- Parameters of the discrete-time two-dimensional state / `m`-dimensional control exploratory
linear-quadratic control problem over horizon `T`. -/
structure LQControlParameters (m : ℕ) where
  /-- Number of discrete decision periods. -/
  T : ℕ
  /-- Deterministic drift coefficient on the controlled state `x_t`. -/
  A : ℝ
  /-- Control drift row vector `B ∈ ℝ^m`. -/
  B : EuclideanSpace ℝ (Fin m)
  /-- Multiplicative noise coefficient on `x_t`. -/
  C : ℝ
  /-- Control volatility row vector `D ∈ ℝ^m`. -/
  D : EuclideanSpace ℝ (Fin m)
  /-- Deterministic drift coefficient on the exogenous state `y_t`. -/
  aBar : ℝ
  /-- Multiplicative noise coefficient on `y_t`. -/
  cBar : ℝ
  /-- Cross-correlation `E[w_t^x w_t^y]` between state and exogenous noises. -/
  rho : ℝ
  /-- Entropy regularization temperature parameter `λ > 0`. -/
  lam : ℝ
  /-- Terminal quadratic cost matrix `Q_T ∈ ℝ^{2 × 2}`. -/
  QT : Matrix (Fin 2) (Fin 2) ℝ

/-- Benchmark market parameters (`m = 1`, `T = 12`, `A = 1.05`, `B = 0.25`, `C = 0.2`, `D = 0.15`,
`aBar = 1.1`, `cBar = 0.1`, `rho = 0.2`, `lam = 0.05`, `QT = mat2 1 (-1) (-1) 1`). -/
def benchmarkMarketLQ : LQControlParameters 1 :=
  { T := 12, A := 1.05, B := WithLp.toLp 2 (fun _ ↦ 0.25), C := 0.2,
    D := WithLp.toLp 2 (fun _ ↦ 0.15), aBar := 1.1, cBar := 0.1, rho := 0.2, lam := 0.05,
    QT := mat2 1 (-1) (-1) 1 }

@[simp] theorem benchmarkMarketLQ_T : benchmarkMarketLQ.T = 12 := rfl
@[simp] theorem benchmarkMarketLQ_A : benchmarkMarketLQ.A = 1.05 := rfl
@[simp] theorem benchmarkMarketLQ_B (i : Fin 1) : benchmarkMarketLQ.B i = 0.25 := rfl
@[simp] theorem benchmarkMarketLQ_C : benchmarkMarketLQ.C = 0.2 := rfl
@[simp] theorem benchmarkMarketLQ_D (i : Fin 1) : benchmarkMarketLQ.D i = 0.15 := rfl
@[simp] theorem benchmarkMarketLQ_aBar : benchmarkMarketLQ.aBar = 1.1 := rfl
@[simp] theorem benchmarkMarketLQ_cBar : benchmarkMarketLQ.cBar = 0.1 := rfl
@[simp] theorem benchmarkMarketLQ_rho : benchmarkMarketLQ.rho = 0.2 := rfl
@[simp] theorem benchmarkMarketLQ_lam : benchmarkMarketLQ.lam = 0.05 := rfl
@[simp] theorem benchmarkMarketLQ_QT : benchmarkMarketLQ.QT = mat2 1 (-1) (-1) 1 := rfl

/-- The benchmark terminal cost matrix `mat2 1 (-1) (-1) 1` is symmetric. -/
theorem benchmarkMarketLQ_QT_isSymm : benchmarkMarketLQ.QT.IsSymm :=
  mat2_isSymm 1 (-1) 1

/-- Market and regularization parameters for the discrete-time 1D mean--variance asset-liability
management (MV-ALM) exploratory control problem over horizon `T`. -/
structure MVALMParameters where
  /-- Number of rebalancing periods. -/
  T : ℕ
  /-- Risk-free gross return `r_f = A`. -/
  A : ℝ
  /-- Mean excess return `B` of the risky asset. -/
  B : ℝ
  /-- Volatility `D` of the risky asset excess return. -/
  D : ℝ
  /-- Mean gross return `\bar A` of the liability process. -/
  aBar : ℝ
  /-- Volatility `\bar C` of the liability return. -/
  cBar : ℝ
  /-- Correlation `\rho` between risky-asset and liability shocks. -/
  rho : ℝ
  /-- Entropy temperature `\lambda > 0`. -/
  lam : ℝ
  /-- Non-degeneracy of risky-asset volatility (`D^2 > 0`). -/
  hD : 0 < D ^ 2
  /-- Non-zero risk-free gross return (`A^2 > 0`). -/
  hA : 0 < A ^ 2
  /-- Positive exploration temperature (`\lambda > 0`). -/
  hlam : 0 < lam

namespace MVALMParameters

theorem D_ne_zero (p : MVALMParameters) : p.D ≠ 0 := sq_pos_iff.mp p.hD
theorem A_ne_zero (p : MVALMParameters) : p.A ≠ 0 := sq_pos_iff.mp p.hA
theorem bd_pos (p : MVALMParameters) : 0 < p.B ^ 2 + p.D ^ 2 := by
  linarith [sq_nonneg p.B, p.hD]
theorem bd_ne_zero (p : MVALMParameters) : p.B ^ 2 + p.D ^ 2 ≠ 0 := p.bd_pos.ne'
theorem ad_sq_pos (p : MVALMParameters) : 0 < p.A ^ 2 * p.D ^ 2 := mul_pos p.hA p.hD
theorem ad_ne_zero (p : MVALMParameters) : p.A * p.D ≠ 0 :=
  mul_ne_zero p.A_ne_zero p.D_ne_zero

end MVALMParameters

/-- Section 5 simulation market parameters (`T = 12, A = 1.05, B = 0.25, D = 0.2, \bar A = 1.1,
\bar C = 0.1, \rho = 0.2, \lambda = 0.05`). -/
def section5MarketMVALM : MVALMParameters where
  T := 12
  A := 1.05
  B := 0.25
  D := 0.2
  aBar := 1.1
  cBar := 0.1
  rho := 0.2
  lam := 0.05
  hD := by norm_num
  hA := by norm_num
  hlam := by norm_num

@[simp] theorem section5MarketMVALM_T : section5MarketMVALM.T = 12 := rfl
@[simp] theorem section5MarketMVALM_A : section5MarketMVALM.A = 1.05 := rfl
@[simp] theorem section5MarketMVALM_B : section5MarketMVALM.B = 0.25 := rfl
@[simp] theorem section5MarketMVALM_D : section5MarketMVALM.D = 0.2 := rfl
@[simp] theorem section5MarketMVALM_aBar : section5MarketMVALM.aBar = 1.1 := rfl
@[simp] theorem section5MarketMVALM_cBar : section5MarketMVALM.cBar = 0.1 := rfl
@[simp] theorem section5MarketMVALM_rho : section5MarketMVALM.rho = 0.2 := rfl
@[simp] theorem section5MarketMVALM_lam : section5MarketMVALM.lam = 0.05 := rfl

/-- Embed 1D MV-ALM market parameters into `LQControlParameters 1` with `C = 0` and terminal
surplus penalty `QT = mat2 1 (-1) (-1) 1`. -/
def toLQControlParameters (p : MVALMParameters) : LQControlParameters 1 :=
  { T := p.T, A := p.A, B := WithLp.toLp 2 (fun _ ↦ p.B), C := 0,
    D := WithLp.toLp 2 (fun _ ↦ p.D), aBar := p.aBar, cBar := p.cBar,
    rho := p.rho, lam := p.lam, QT := mat2 1 (-1) (-1) 1 }

theorem toLQControlParameters_def (p : MVALMParameters) :
    toLQControlParameters p =
      { T := p.T, A := p.A, B := WithLp.toLp 2 (fun _ ↦ p.B), C := 0,
        D := WithLp.toLp 2 (fun _ ↦ p.D), aBar := p.aBar, cBar := p.cBar,
        rho := p.rho, lam := p.lam, QT := mat2 1 (-1) (-1) 1 } := rfl

@[simp] theorem toLQControlParameters_T (p : MVALMParameters) :
    (toLQControlParameters p).T = p.T := rfl
@[simp] theorem toLQControlParameters_A (p : MVALMParameters) :
    (toLQControlParameters p).A = p.A := rfl
@[simp] theorem toLQControlParameters_B (p : MVALMParameters) (i : Fin 1) :
    (toLQControlParameters p).B i = p.B := rfl
@[simp] theorem toLQControlParameters_C (p : MVALMParameters) :
    (toLQControlParameters p).C = 0 := rfl
@[simp] theorem toLQControlParameters_D (p : MVALMParameters) (i : Fin 1) :
    (toLQControlParameters p).D i = p.D := rfl
@[simp] theorem toLQControlParameters_aBar (p : MVALMParameters) :
    (toLQControlParameters p).aBar = p.aBar := rfl
@[simp] theorem toLQControlParameters_cBar (p : MVALMParameters) :
    (toLQControlParameters p).cBar = p.cBar := rfl
@[simp] theorem toLQControlParameters_rho (p : MVALMParameters) :
    (toLQControlParameters p).rho = p.rho := rfl
@[simp] theorem toLQControlParameters_lam (p : MVALMParameters) :
    (toLQControlParameters p).lam = p.lam := rfl
@[simp] theorem toLQControlParameters_QT (p : MVALMParameters) :
    (toLQControlParameters p).QT = mat2 1 (-1) (-1) 1 := rfl

@[simp] theorem inner_toLQControlParameters_B (p : MVALMParameters) (u : ℝ) :
    ⟪(toLQControlParameters p).B, WithLp.toLp 2 fun _ : Fin 1 ↦ u⟫ = p.B * u := by
  simp [toLQControlParameters_def, PiLp.inner_apply]; ring

@[simp] theorem inner_toLQControlParameters_D (p : MVALMParameters) (u : ℝ) :
    ⟪(toLQControlParameters p).D, WithLp.toLp 2 fun _ : Fin 1 ↦ u⟫ = p.D * u := by
  simp [toLQControlParameters_def, PiLp.inner_apply]; ring

/-- One-period controlled state update for `x`:
`x_{t+1} = A x_t + ⟪B, u_t⟫ + (C x_t + ⟪D, u_t⟫) w_t^x`. -/
def nextX {m : ℕ} (p : LQControlParameters m) (x : ℝ) (u : EuclideanSpace ℝ (Fin m))
    (wX : ℝ) : ℝ :=
  p.A * x + ⟪p.B, u⟫ + (p.C * x + ⟪p.D, u⟫) * wX

theorem nextX_def {m : ℕ} (p : LQControlParameters m) (x : ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (wX : ℝ) :
    nextX p x u wX = p.A * x + ⟪p.B, u⟫ + (p.C * x + ⟪p.D, u⟫) * wX := rfl

/-- One-period exogenous state update for `y`: `y_{t+1} = aBar y_t + cBar y_t w_t^y`. -/
def nextY {m : ℕ} (p : LQControlParameters m) (y : ℝ) (wY : ℝ) : ℝ :=
  p.aBar * y + p.cBar * y * wY

theorem nextY_def {m : ℕ} (p : LQControlParameters m) (y : ℝ) (wY : ℝ) :
    nextY p y wY = p.aBar * y + p.cBar * y * wY := rfl

/-! ### 4. Paper and Repaired Riccati Operators -/

/-- The paper's Riccati `F` operator, omitting the correlation factor `rho` on off-diagonals. -/
def paperRiccatiF {m : ℕ} (p : LQControlParameters m) (P : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  mat2 ((p.A ^ 2 + p.C ^ 2) * P 0 0) ((p.A * p.aBar + p.C * p.cBar) * P 0 1)
    ((p.A * p.aBar + p.C * p.cBar) * P 1 0) ((p.aBar ^ 2 + p.cBar ^ 2) * P 1 1)

/-- The paper's Riccati `H` operator. -/
def paperRiccatiH {m : ℕ} (p : LQControlParameters m) (P : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin m) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then P 0 0 * (p.A * p.B j + p.C * p.D j)
    else P 1 0 * (p.aBar * p.B j + p.rho * p.cBar * p.D j)

/-- The paper's Riccati `G` operator. -/
def paperRiccatiG {m : ℕ} (p : LQControlParameters m) (P : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  P 0 0 • (Matrix.vecMulVec p.B p.B + Matrix.vecMulVec p.D p.D)

/-- One-step Riccati map `F - H * G⁻¹ * Hᵀ` using the paper's operators. -/
def paperRiccatiStep {m : ℕ} (p : LQControlParameters m)
    (P : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  paperRiccatiF p P -
    paperRiccatiH p P * (paperRiccatiG p P)⁻¹ * Matrix.transpose (paperRiccatiH p P)

theorem paperRiccatiStep_def {m : ℕ} (p : LQControlParameters m)
    (P : Matrix (Fin 2) (Fin 2) ℝ) :
    paperRiccatiStep p P =
      paperRiccatiF p P -
        paperRiccatiH p P * (paperRiccatiG p P)⁻¹ * Matrix.transpose (paperRiccatiH p P) := rfl

/-- Backward Riccati sequence `P_t` defined by the paper's operators with `P_T = p.QT`. -/
def paperRiccatiMatrix {m : ℕ} (p : LQControlParameters m) (t : ℕ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  if p.T ≤ t then p.QT else paperRiccatiStep p (paperRiccatiMatrix p (t + 1))
termination_by p.T - t

@[simp] theorem paperRiccatiF_00 {m : ℕ} (p : LQControlParameters m)
    (P : Matrix (Fin 2) (Fin 2) ℝ) : paperRiccatiF p P 0 0 = (p.A ^ 2 + p.C ^ 2) * P 0 0 := rfl

@[simp] theorem paperRiccatiF_01 {m : ℕ} (p : LQControlParameters m)
    (P : Matrix (Fin 2) (Fin 2) ℝ) :
    paperRiccatiF p P 0 1 = (p.A * p.aBar + p.C * p.cBar) * P 0 1 := rfl

@[simp] theorem paperRiccatiF_10 {m : ℕ} (p : LQControlParameters m)
    (P : Matrix (Fin 2) (Fin 2) ℝ) :
    paperRiccatiF p P 1 0 = (p.A * p.aBar + p.C * p.cBar) * P 1 0 := rfl

@[simp] theorem paperRiccatiF_11 {m : ℕ} (p : LQControlParameters m)
    (P : Matrix (Fin 2) (Fin 2) ℝ) :
    paperRiccatiF p P 1 1 = (p.aBar ^ 2 + p.cBar ^ 2) * P 1 1 := rfl

@[simp] theorem paperRiccatiH_0 {m : ℕ} (p : LQControlParameters m)
    (P : Matrix (Fin 2) (Fin 2) ℝ) :
    paperRiccatiH p P 0 = fun j ↦ P 0 0 * (p.A * p.B j + p.C * p.D j) := rfl

@[simp] theorem paperRiccatiH_1 {m : ℕ} (p : LQControlParameters m)
    (P : Matrix (Fin 2) (Fin 2) ℝ) :
    paperRiccatiH p P 1 = fun j ↦ P 1 0 * (p.aBar * p.B j + p.rho * p.cBar * p.D j) := rfl

@[simp] theorem paperRiccatiG_eq {m : ℕ} (p : LQControlParameters m)
    (P : Matrix (Fin 2) (Fin 2) ℝ) :
    paperRiccatiG p P = P 0 0 • (Matrix.vecMulVec p.B p.B + Matrix.vecMulVec p.D p.D) := rfl

@[simp] theorem paperRiccatiMatrix_of_le {m : ℕ} (p : LQControlParameters m) {t : ℕ}
    (ht : p.T ≤ t) : paperRiccatiMatrix p t = p.QT := by
  rw [paperRiccatiMatrix]; split_ifs; rfl

theorem paperRiccatiMatrix_terminal {m : ℕ} (p : LQControlParameters m) :
    paperRiccatiMatrix p p.T = p.QT := paperRiccatiMatrix_of_le p le_rfl

theorem paperRiccatiMatrix_step {m : ℕ} (p : LQControlParameters m) {t : ℕ} (ht : t < p.T) :
    paperRiccatiMatrix p t = paperRiccatiStep p (paperRiccatiMatrix p (t + 1)) := by
  rw [paperRiccatiMatrix]
  split_ifs with h <;> [exact absurd ht (not_lt_of_ge h); rfl]

/-- Repaired Riccati `F` operator on arbitrary `2 × 2` matrices `P`, using symmetrized
`(P + Pᵀ) / 2` and restoring the noise correlation factor `rho` on off-diagonals. -/
def repairedRiccatiF {m : ℕ} (p : LQControlParameters m) (P : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  mat2 ((p.A ^ 2 + p.C ^ 2) * P 0 0)
    ((p.A * p.aBar + p.rho * p.C * p.cBar) * ((P 0 1 + P 1 0) / 2))
    ((p.A * p.aBar + p.rho * p.C * p.cBar) * ((P 0 1 + P 1 0) / 2))
    ((p.aBar ^ 2 + p.cBar ^ 2) * P 1 1)

/-- Repaired Riccati `H` operator on arbitrary `2 × 2` matrices `P`, using symmetrized
`(P + Pᵀ) / 2`. -/
def repairedRiccatiH {m : ℕ} (p : LQControlParameters m) (P : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin m) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then P 0 0 * (p.A * p.B j + p.C * p.D j)
    else ((P 0 1 + P 1 0) / 2) * (p.aBar * p.B j + p.rho * p.cBar * p.D j)

/-- Repaired Riccati `G` operator on arbitrary `2 × 2` matrices `P`. -/
def repairedRiccatiG {m : ℕ} (p : LQControlParameters m) (P : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  P 0 0 • (Matrix.vecMulVec p.B p.B + Matrix.vecMulVec p.D p.D)

/-- One-step repaired Riccati map `F - H * G⁻¹ * Hᵀ`. -/
def repairedRiccatiStep {m : ℕ} (p : LQControlParameters m)
    (P : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  repairedRiccatiF p P -
    repairedRiccatiH p P * (repairedRiccatiG p P)⁻¹ * Matrix.transpose (repairedRiccatiH p P)

theorem repairedRiccatiStep_def {m : ℕ} (p : LQControlParameters m)
    (P : Matrix (Fin 2) (Fin 2) ℝ) :
    repairedRiccatiStep p P =
      repairedRiccatiF p P -
        repairedRiccatiH p P * (repairedRiccatiG p P)⁻¹ *
          Matrix.transpose (repairedRiccatiH p P) := rfl

/-- Backward Riccati sequence `P_t` defined by `repairedRiccatiStep` with `P_T = p.QT`. -/
def repairedRiccatiMatrix {m : ℕ} (p : LQControlParameters m) (t : ℕ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  if p.T ≤ t then p.QT else repairedRiccatiStep p (repairedRiccatiMatrix p (t + 1))
termination_by p.T - t

@[simp] theorem repairedRiccatiF_00 {m : ℕ} (p : LQControlParameters m)
    (P : Matrix (Fin 2) (Fin 2) ℝ) : repairedRiccatiF p P 0 0 = (p.A ^ 2 + p.C ^ 2) * P 0 0 := rfl

@[simp] theorem repairedRiccatiF_01 {m : ℕ} (p : LQControlParameters m)
    (P : Matrix (Fin 2) (Fin 2) ℝ) :
    repairedRiccatiF p P 0 1 =
      (p.A * p.aBar + p.rho * p.C * p.cBar) * ((P 0 1 + P 1 0) / 2) := rfl

@[simp] theorem repairedRiccatiF_10 {m : ℕ} (p : LQControlParameters m)
    (P : Matrix (Fin 2) (Fin 2) ℝ) :
    repairedRiccatiF p P 1 0 =
      (p.A * p.aBar + p.rho * p.C * p.cBar) * ((P 0 1 + P 1 0) / 2) := rfl

@[simp] theorem repairedRiccatiF_11 {m : ℕ} (p : LQControlParameters m)
    (P : Matrix (Fin 2) (Fin 2) ℝ) :
    repairedRiccatiF p P 1 1 = (p.aBar ^ 2 + p.cBar ^ 2) * P 1 1 := rfl

@[simp] theorem repairedRiccatiH_0 {m : ℕ} (p : LQControlParameters m)
    (P : Matrix (Fin 2) (Fin 2) ℝ) :
    repairedRiccatiH p P 0 = fun j ↦ P 0 0 * (p.A * p.B j + p.C * p.D j) := rfl

@[simp] theorem repairedRiccatiH_1 {m : ℕ} (p : LQControlParameters m)
    (P : Matrix (Fin 2) (Fin 2) ℝ) :
    repairedRiccatiH p P 1 =
      fun j ↦ ((P 0 1 + P 1 0) / 2) * (p.aBar * p.B j + p.rho * p.cBar * p.D j) := rfl

@[simp] theorem repairedRiccatiG_eq {m : ℕ} (p : LQControlParameters m)
    (P : Matrix (Fin 2) (Fin 2) ℝ) :
    repairedRiccatiG p P = P 0 0 • (Matrix.vecMulVec p.B p.B + Matrix.vecMulVec p.D p.D) := rfl

/-- `repairedRiccatiF p P` is symmetric for every `2 × 2` matrix `P`. -/
theorem repairedRiccatiF_isSymm {m : ℕ} (p : LQControlParameters m)
    (P : Matrix (Fin 2) (Fin 2) ℝ) : (repairedRiccatiF p P).IsSymm :=
  mat2_isSymm _ _ _

/-- `repairedRiccatiG p P` is symmetric for every `2 × 2` matrix `P`. -/
theorem repairedRiccatiG_isSymm {m : ℕ} (p : LQControlParameters m)
    (P : Matrix (Fin 2) (Fin 2) ℝ) : (repairedRiccatiG p P).IsSymm := by
  ext i j; simp [Matrix.vecMulVec_apply]; ring

/-- `repairedRiccatiStep p P` is symmetric for every `2 × 2` matrix `P`. -/
theorem repairedRiccatiStep_isSymm {m : ℕ} (p : LQControlParameters m)
    (P : Matrix (Fin 2) (Fin 2) ℝ) : (repairedRiccatiStep p P).IsSymm := by
  rw [Matrix.IsSymm, repairedRiccatiStep_def, Matrix.transpose_sub,
    (repairedRiccatiF_isSymm p P).eq, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_nonsing_inv,
    (repairedRiccatiG_isSymm p P).eq, Matrix.mul_assoc]

@[simp] theorem repairedRiccatiMatrix_of_le {m : ℕ} (p : LQControlParameters m) {t : ℕ}
    (ht : p.T ≤ t) : repairedRiccatiMatrix p t = p.QT := by
  rw [repairedRiccatiMatrix]; split_ifs; rfl

theorem repairedRiccatiMatrix_terminal {m : ℕ} (p : LQControlParameters m) :
    repairedRiccatiMatrix p p.T = p.QT :=
  repairedRiccatiMatrix_of_le p le_rfl

theorem repairedRiccatiMatrix_step {m : ℕ} (p : LQControlParameters m) {t : ℕ} (ht : t < p.T) :
    repairedRiccatiMatrix p t = repairedRiccatiStep p (repairedRiccatiMatrix p (t + 1)) := by
  rw [repairedRiccatiMatrix]
  split_ifs with h <;> [exact absurd ht (not_lt_of_ge h); rfl]

/-- `repairedRiccatiMatrix p t` is symmetric for every `t < p.T` unconditionally. -/
theorem repairedRiccatiMatrix_isSymm_of_lt {m : ℕ} (p : LQControlParameters m) {t : ℕ}
    (ht : t < p.T) : (repairedRiccatiMatrix p t).IsSymm := by
  rw [repairedRiccatiMatrix_step p ht]; exact repairedRiccatiStep_isSymm p _

/-- `repairedRiccatiMatrix p t` is symmetric for all `t : ℕ` whenever `p.QT` is symmetric. -/
theorem repairedRiccatiMatrix_isSymm {m : ℕ} (p : LQControlParameters m)
    (hQT : p.QT.IsSymm) (t : ℕ) : (repairedRiccatiMatrix p t).IsSymm := by
  by_cases ht : t < p.T <;>
    [exact repairedRiccatiMatrix_isSymm_of_lt p ht;
      exact (repairedRiccatiMatrix_of_le p (le_of_not_gt ht)) ▸ hQT]

/-! ### 5. One-Dimensional MV-ALM Quadratic Expectation and Policy Evaluation Operators -/

/-- One-period conditional quadratic expectation `E[(x_{t+1}, l_{t+1})' P (x_{t+1}, l_{t+1}) |
x_t = x, l_t = l, u_t = u]` for a symmetric `2 × 2` matrix `P` in the 1D MV-ALM dynamics. -/
def mvQuadExpectation (p : MVALMParameters) (P : Matrix (Fin 2) (Fin 2) ℝ) (x l u : ℝ) : ℝ :=
  P 0 0 * ((p.A * x + p.B * u) ^ 2 + (p.D * u) ^ 2) +
    2 * P 0 1 * ((p.A * x + p.B * u) * (p.aBar * l) + p.rho * (p.D * u) * (p.cBar * l)) +
    P 1 1 * ((p.aBar ^ 2 + p.cBar ^ 2) * l ^ 2)

theorem mvQuadExpectation_def (p : MVALMParameters) (P : Matrix (Fin 2) (Fin 2) ℝ)
    (x l u : ℝ) :
    mvQuadExpectation p P x l u =
      P 0 0 * ((p.A * x + p.B * u) ^ 2 + (p.D * u) ^ 2) +
        2 * P 0 1 * ((p.A * x + p.B * u) * (p.aBar * l) + p.rho * (p.D * u) * (p.cBar * l)) +
        P 1 1 * ((p.aBar ^ 2 + p.cBar ^ 2) * l ^ 2) := rfl

/-- Symmetric `2 × 2` matrix update induced by evaluating an affine feedback policy
`u = k1 x + k2 l` against a symmetric matrix `M`. -/
def mvEvalMatrix (p : MVALMParameters) (k1 k2 : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  let bd := p.B ^ 2 + p.D ^ 2
  let bBar := p.aBar * p.B + p.rho * p.cBar * p.D
  let m01 := p.A * p.aBar * M 0 1 + (p.A * p.B * k2 + bd * k1 * k2) * M 0 0 +
    bBar * k1 * M 0 1
  mat2 ((p.A ^ 2 + 2 * p.A * p.B * k1 + bd * k1 ^ 2) * M 0 0) m01 m01
    ((p.aBar ^ 2 + p.cBar ^ 2) * M 1 1 + 2 * bBar * k2 * M 0 1 + bd * k2 ^ 2 * M 0 0)

@[simp] theorem mvEvalMatrix_00 (p : MVALMParameters) (k1 k2 : ℝ)
    (M : Matrix (Fin 2) (Fin 2) ℝ) :
    mvEvalMatrix p k1 k2 M 0 0 =
      (p.A ^ 2 + 2 * p.A * p.B * k1 + (p.B ^ 2 + p.D ^ 2) * k1 ^ 2) * M 0 0 := rfl

@[simp] theorem mvEvalMatrix_01 (p : MVALMParameters) (k1 k2 : ℝ)
    (M : Matrix (Fin 2) (Fin 2) ℝ) :
    mvEvalMatrix p k1 k2 M 0 1 =
      p.A * p.aBar * M 0 1 + (p.A * p.B * k2 + (p.B ^ 2 + p.D ^ 2) * k1 * k2) * M 0 0 +
        (p.aBar * p.B + p.rho * p.cBar * p.D) * k1 * M 0 1 := rfl

@[simp] theorem mvEvalMatrix_10 (p : MVALMParameters) (k1 k2 : ℝ)
    (M : Matrix (Fin 2) (Fin 2) ℝ) :
    mvEvalMatrix p k1 k2 M 1 0 = mvEvalMatrix p k1 k2 M 0 1 := rfl

@[simp] theorem mvEvalMatrix_11 (p : MVALMParameters) (k1 k2 : ℝ)
    (M : Matrix (Fin 2) (Fin 2) ℝ) :
    mvEvalMatrix p k1 k2 M 1 1 =
      (p.aBar ^ 2 + p.cBar ^ 2) * M 1 1 +
        2 * (p.aBar * p.B + p.rho * p.cBar * p.D) * k2 * M 0 1 +
        (p.B ^ 2 + p.D ^ 2) * k2 ^ 2 * M 0 0 := rfl

/-- `mvEvalMatrix p k1 k2 M` is symmetric for every `M`. -/
theorem mvEvalMatrix_isSymm (p : MVALMParameters) (k1 k2 : ℝ)
    (M : Matrix (Fin 2) (Fin 2) ℝ) : (mvEvalMatrix p k1 k2 M).IsSymm :=
  mat2_isSymm _ _ _

/-- Scalar diagonal amplification factor `\bar m = A^2 + 2 A B K_1 + (B^2 + D^2) K_1^2`. -/
def mBar (p : MVALMParameters) (K1 : ℝ) : ℝ :=
  p.A ^ 2 + 2 * p.A * p.B * K1 + (p.B ^ 2 + p.D ^ 2) * K1 ^ 2

theorem mBar_def (p : MVALMParameters) (K1 : ℝ) :
    mBar p K1 = p.A ^ 2 + 2 * p.A * p.B * K1 + (p.B ^ 2 + p.D ^ 2) * K1 ^ 2 := rfl

/-- Positivity of `\bar m` for all `K_1 ∈ ℝ` under `p.A ≠ 0` and `p.D ≠ 0`. -/
theorem MVALMParameters.mBar_pos (p : MVALMParameters) (K1 : ℝ) : 0 < mBar p K1 := by
  have hid : mBar p K1 = (p.A + p.B * K1) ^ 2 + p.D ^ 2 * K1 ^ 2 := by rw [mBar_def]; ring
  rw [hid]
  by_cases hK1 : K1 = 0
  · subst hK1; simpa using p.hA
  · linarith [sq_nonneg (p.A + p.B * K1), mul_pos p.hD (sq_pos_of_ne_zero hK1)]

theorem MVALMParameters.mBar_ne_zero (p : MVALMParameters) (K1 : ℝ) : mBar p K1 ≠ 0 :=
  (p.mBar_pos K1).ne'

end Papers.arxiv_2412_05906
