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

public import PaperLib.InformationTheory.Entropy.QuadraticGibbs
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2412_05906.Defs

/-!
# One-Step Conditional Quadratic Expectation and Bellman Step Variational Optimality

This module formalizes the one-step conditional quadratic expectation (`\label{lem:P}` in
Appendix A), positive-definiteness of the Riccati control matrix `G`, the one-step
entropy-regularized Bellman variational problem, and the explicit counterexample refuting the
un-correlated off-diagonal formula in Appendix A of
`LQMVL20250202.tex` (`arXiv:2412.05906v2`).

## Main declarations

* `Papers.arxiv_2412_05906.condQuadExpectation`,
  `Papers.arxiv_2412_05906.condQuadExpectation_eq`,
  `Papers.arxiv_2412_05906.condQuadExpectation_eq_repairedRiccati`,
  `Papers.arxiv_2412_05906.integral_condQuadExpectation_eq_repairedRiccati`: Bochner-integral
  one-step conditional quadratic expectation and exact repaired Lemma `\ref{lem:P}` (both
  pointwise in `u` and integrated against `u ~ π_t`) for arbitrary `2 × 2` matrices `P`.
* `Papers.arxiv_2412_05906.repairedRiccatiG_posDef`,
  `Papers.arxiv_2412_05906.repairedRiccatiG_posDef_fin_one`,
  `Papers.arxiv_2412_05906.benchmarkMarketLQ_repairedRiccatiG_posDef`: positive-definiteness of
  `repairedRiccatiG p P` when `0 < P 0 0` and `ker(B) ∩ ker(D) = {0}`.
* `Papers.arxiv_2412_05906.bellmanStepObj`,
  `Papers.arxiv_2412_05906.bellmanStepObj_eq_quadraticGibbs`,
  `Papers.arxiv_2412_05906.bellmanStepObj_eq_klDiv_add`,
  `Papers.arxiv_2412_05906.bellmanStepObj_ge`,
  `Papers.arxiv_2412_05906.bellmanStepObj_eq_iff`,
  `Papers.arxiv_2412_05906.benchmarkMarketLQ_bellmanStep_witness`: reduction of the one-step
  exploratory Bellman problem to `InformationTheory.quadraticGibbs_eq_klDiv_add`, unique Gaussian
  attainment, and non-vacuity on `benchmarkMarketLQ`.
* `Papers.arxiv_2412_05906.paperLemmaPRHS`,
  `Papers.arxiv_2412_05906.condQuadExpectation_sub_paperLemmaPRHS_of_isSymm`,
  `Papers.arxiv_2412_05906.lemma_P_paper_counterexample`: exact discrepancy formula and
  counterexample refuting raw Lemma `\ref{lem:P}`.

## Source correspondence

* Section 2 (Bellman equation) and Appendix A of
  `LQMVL20250202.tex` (`arXiv:2412.05906v2`).

## Formalization Notes

* In Appendix A, the off-diagonal entry of the noise quadratic form omits
  `\rho = E[w_t^x w_t^y]` and omits symmetrization `(P 0 1 + P 1 0) / 2` for general `2 × 2`
  matrices `P`. See `condQuadExpectation_sub_paperLemmaPRHS_of_isSymm` and
  `lemma_P_paper_counterexample`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal RealInnerProductSpace MatrixOrder

namespace Papers.arxiv_2412_05906

/-! ### 1. Positive-Definiteness of the Riccati Control Matrix -/

private theorem inner_euclideanSpace_eq_sum {m : ℕ} (x y : EuclideanSpace ℝ (Fin m)) :
    ⟪x, y⟫ = ∑ i : Fin m, y i * x i :=
  PiLp.inner_apply x y

private theorem sum_mul_sq {m : ℕ} (c : ℝ) (f g : Fin m → ℝ) :
    (∑ i : Fin m, ∑ j : Fin m, c * (f i * g i * (f j * g j))) =
      c * (∑ i : Fin m, f i * g i) ^ 2 := by
  rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]

private theorem dotProduct_mulVec_smul_vecMulVec {m : ℕ} (c : ℝ)
    (b d : EuclideanSpace ℝ (Fin m)) (x : Fin m → ℝ) :
    star x ⬝ᵥ Matrix.mulVec (c • (Matrix.vecMulVec b b + Matrix.vecMulVec d d)) x =
      c * (⟪b, WithLp.toLp 2 x⟫ ^ 2 + ⟪d, WithLp.toLp 2 x⟫ ^ 2) := by
  rw [inner_euclideanSpace_eq_sum, inner_euclideanSpace_eq_sum, dotProduct]
  have hmv : ∀ i : Fin m,
      Matrix.mulVec (c • (Matrix.vecMulVec b b + Matrix.vecMulVec d d)) x i =
        ∑ j : Fin m, c * (b i * b j + d i * d j) * x j := fun i ↦ by
    simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply]
  have hsum : (∑ i : Fin m, star x i *
      Matrix.mulVec (c • (Matrix.vecMulVec b b + Matrix.vecMulVec d d)) x i) =
      ∑ i : Fin m, ∑ j : Fin m,
        (c * (x i * b i * (x j * b j)) + c * (x i * d i * (x j * d j))) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hmv i, star_trivial, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]
  simp_rw [Finset.sum_add_distrib]
  rw [sum_mul_sq c x b, sum_mul_sq c x d, ← mul_add]

/-- `repairedRiccatiG p P` is positive definite whenever `0 < P 0 0` and `ker(B) ∩ ker(D) = {0}`. -/
theorem repairedRiccatiG_posDef {m : ℕ} (p : LQControlParameters m)
    {P : Matrix (Fin 2) (Fin 2) ℝ} (hP00 : 0 < P 0 0)
    (hBD : ∀ u : EuclideanSpace ℝ (Fin m), ⟪p.B, u⟫ = 0 → ⟪p.D, u⟫ = 0 → u = 0) :
    (repairedRiccatiG p P).PosDef := by
  have hHerm : (repairedRiccatiG p P).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact repairedRiccatiG_isSymm p P
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hHerm, fun x hx ↦ ?_⟩
  let u : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 x
  have hu : u ≠ 0 :=
    fun hu0 ↦ hx (funext fun i ↦ congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v i) hu0)
  rw [repairedRiccatiG_eq, dotProduct_mulVec_smul_vecMulVec]
  have hpos_sum : 0 < ⟪p.B, u⟫ ^ 2 + ⟪p.D, u⟫ ^ 2 := by
    by_contra hle
    push Not at hle
    have hB0 : ⟪p.B, u⟫ = 0 := by nlinarith [sq_nonneg ⟪p.B, u⟫, sq_nonneg ⟪p.D, u⟫]
    have hD0 : ⟪p.D, u⟫ = 0 := by nlinarith [sq_nonneg ⟪p.B, u⟫, sq_nonneg ⟪p.D, u⟫]
    exact hu (hBD u hB0 hD0)
  exact mul_pos hP00 hpos_sum

/-- One-dimensional specialization of `repairedRiccatiG_posDef` for `m = 1` when `0 < P 0 0` and
`p.B 0 ≠ 0 ∨ p.D 0 ≠ 0`. -/
theorem repairedRiccatiG_posDef_fin_one (p : LQControlParameters 1)
    {P : Matrix (Fin 2) (Fin 2) ℝ} (hP00 : 0 < P 0 0) (hBD : p.B 0 ≠ 0 ∨ p.D 0 ≠ 0) :
    (repairedRiccatiG p P).PosDef := by
  refine repairedRiccatiG_posDef p hP00 fun u hBu hDu ↦ ?_
  ext i; fin_cases i
  simp only [PiLp.inner_apply, Fin.sum_univ_one] at hBu hDu
  rcases hBD with hB0 | hD0
  · exact (mul_eq_zero.mp hBu).resolve_right hB0
  · exact (mul_eq_zero.mp hDu).resolve_right hD0

/-- Positive definiteness of `repairedRiccatiG` on `benchmarkMarketLQ` at `benchmarkMarketLQ.QT`. -/
theorem benchmarkMarketLQ_repairedRiccatiG_posDef :
    (repairedRiccatiG benchmarkMarketLQ benchmarkMarketLQ.QT).PosDef :=
  repairedRiccatiG_posDef_fin_one benchmarkMarketLQ (by simp) (Or.inl (by norm_num))

/-! ### 2. One-Step Conditional Quadratic Expectation and Repaired Lemma `\ref{lem:P}` -/

/-- One-period conditional quadratic expectation
`E[(x_{t+1}, y_{t+1})' P (x_{t+1}, y_{t+1}) | x_t = x, y_t = y, u_t = u]` via Bochner
integration over the correlated white noise probability space. -/
def condQuadExpectation {m : ℕ} (p : LQControlParameters m) {Ω : Type*}
    [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (noise : CorrelatedWhiteNoise Ω p.rho) (P : Matrix (Fin 2) (Fin 2) ℝ)
    (x y : ℝ) (u : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∫ ω, ⟪stateVec (nextX p x u (noise.wX ω)) (nextY p y (noise.wY ω)),
    P.toEuclideanLin (stateVec (nextX p x u (noise.wX ω)) (nextY p y (noise.wY ω)))⟫

theorem condQuadExpectation_def {m : ℕ} (p : LQControlParameters m) {Ω : Type*}
    [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (noise : CorrelatedWhiteNoise Ω p.rho) (P : Matrix (Fin 2) (Fin 2) ℝ)
    (x y : ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    condQuadExpectation p noise P x y u =
      ∫ ω, ⟪stateVec (nextX p x u (noise.wX ω)) (nextY p y (noise.wY ω)),
        P.toEuclideanLin (stateVec (nextX p x u (noise.wX ω)) (nextY p y (noise.wY ω)))⟫ :=
  rfl

/-- Exact quadratic expansion of `condQuadExpectation` using `noise.mean_wX`, `noise.mean_wY`,
`noise.secondMoment_wX`, `noise.secondMoment_wY`, and `noise.corr_wX_wY`. -/
theorem condQuadExpectation_eq {m : ℕ} (p : LQControlParameters m) {Ω : Type*}
    [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (noise : CorrelatedWhiteNoise Ω p.rho) (P : Matrix (Fin 2) (Fin 2) ℝ)
    (x y : ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    condQuadExpectation p noise P x y u =
      P 0 0 * ((p.A * x + ⟪p.B, u⟫) ^ 2 + (p.C * x + ⟪p.D, u⟫) ^ 2) +
        (P 0 1 + P 1 0) * ((p.A * x + ⟪p.B, u⟫) * (p.aBar * y) +
          p.rho * (p.C * x + ⟪p.D, u⟫) * (p.cBar * y)) +
        P 1 1 * ((p.aBar * y) ^ 2 + (p.cBar * y) ^ 2) := by
  rw [condQuadExpectation_def]
  set axbu : ℝ := p.A * x + ⟪p.B, u⟫
  set cxdu : ℝ := p.C * x + ⟪p.D, u⟫
  set c0 : ℝ := P 0 0 * axbu ^ 2 + (P 0 1 + P 1 0) * axbu * (p.aBar * y) +
    P 1 1 * (p.aBar * y) ^ 2
  set c1 : ℝ := 2 * P 0 0 * axbu * cxdu + (P 0 1 + P 1 0) * cxdu * (p.aBar * y)
  set c2 : ℝ := (P 0 1 + P 1 0) * axbu * (p.cBar * y) + 2 * P 1 1 * (p.aBar * y) * (p.cBar * y)
  set c3 : ℝ := P 0 0 * cxdu ^ 2
  set c4 : ℝ := (P 0 1 + P 1 0) * cxdu * (p.cBar * y)
  set c5 : ℝ := P 1 1 * (p.cBar * y) ^ 2
  have hpt : (fun ω : Ω ↦
      ⟪stateVec (nextX p x u (noise.wX ω)) (nextY p y (noise.wY ω)),
        P.toEuclideanLin
          (stateVec (nextX p x u (noise.wX ω)) (nextY p y (noise.wY ω)))⟫) =
      fun ω : Ω ↦
        ((((c0 + c1 * noise.wX ω) + c2 * noise.wY ω) + c3 * (noise.wX ω) ^ 2) +
          c4 * (noise.wX ω * noise.wY ω)) + c5 * (noise.wY ω) ^ 2 := funext fun ω ↦ by
    rw [inner_matrix_stateVec, nextX_def, nextY_def]
    dsimp only [axbu, cxdu, c0, c1, c2, c3, c4, c5]
    ring
  have hi01 : Integrable (fun ω : Ω ↦ c0 + c1 * noise.wX ω) volume :=
    (integrable_const c0).add ((noise.memLp_wX.integrable one_le_two).const_mul c1)
  have hi012 : Integrable (fun ω : Ω ↦ (c0 + c1 * noise.wX ω) + c2 * noise.wY ω) volume :=
    hi01.add ((noise.memLp_wY.integrable one_le_two).const_mul c2)
  have hi0123 : Integrable (fun ω : Ω ↦
      ((c0 + c1 * noise.wX ω) + c2 * noise.wY ω) + c3 * (noise.wX ω) ^ 2) volume :=
    hi012.add (noise.memLp_wX.integrable_sq.const_mul c3)
  have hi4 : Integrable (fun ω : Ω ↦ c4 * (noise.wX ω * noise.wY ω)) volume :=
    (noise.memLp_wX.integrable_mul noise.memLp_wY).const_mul c4
  have hi01234 : Integrable (fun ω : Ω ↦
      (((c0 + c1 * noise.wX ω) + c2 * noise.wY ω) + c3 * (noise.wX ω) ^ 2) +
        c4 * (noise.wX ω * noise.wY ω)) volume :=
    hi0123.add hi4
  rw [hpt, integral_add hi01234 (noise.memLp_wY.integrable_sq.const_mul c5),
    integral_add hi0123 hi4,
    integral_add hi012 (noise.memLp_wX.integrable_sq.const_mul c3),
    integral_add hi01 ((noise.memLp_wY.integrable one_le_two).const_mul c2),
    integral_add (integrable_const c0) ((noise.memLp_wX.integrable one_le_two).const_mul c1),
    integral_const, probReal_univ, one_smul,
    integral_const_mul, noise.mean_wX, integral_const_mul, noise.mean_wY,
    integral_const_mul, noise.secondMoment_wX, integral_const_mul, noise.corr_wX_wY,
    integral_const_mul, noise.secondMoment_wY]
  dsimp only [axbu, cxdu, c0, c1, c2, c3, c4, c5]
  ring

private theorem inner_transpose_stateVec {m : ℕ} (H : Matrix (Fin 2) (Fin m) ℝ)
    (x y : ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    ⟪(Matrix.transpose H).toEuclideanLin (stateVec x y), u⟫ =
      x * ∑ j : Fin m, H 0 j * u j + y * ∑ j : Fin m, H 1 j * u j := by
  rw [inner_euclideanSpace_eq_sum]
  have hsum : (∑ j : Fin m, u j * ((Matrix.transpose H).toEuclideanLin (stateVec x y)) j) =
      ∑ j : Fin m, (x * (H 0 j * u j) + y * (H 1 j * u j)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcoord : ((Matrix.transpose H).toEuclideanLin (stateVec x y)) j = H 0 j * x + H 1 j * y :=
      by simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, Fin.sum_univ_two, stateVec_0, stateVec_1]
    rw [hcoord]; ring
  rw [hsum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

private theorem inner_smul_vecMulVec_self {m : ℕ} (c : ℝ)
    (b d u : EuclideanSpace ℝ (Fin m)) :
    ⟪u, (c • (Matrix.vecMulVec b b + Matrix.vecMulVec d d)).toEuclideanLin u⟫ =
      c * (⟪b, u⟫ ^ 2 + ⟪d, u⟫ ^ 2) := by
  have hinner_dot : ⟪u, (c • (Matrix.vecMulVec b b + Matrix.vecMulVec d d)).toEuclideanLin u⟫ =
      star u.ofLp ⬝ᵥ
        Matrix.mulVec (c • (Matrix.vecMulVec b b + Matrix.vecMulVec d d)) u.ofLp := by
    rw [inner_euclideanSpace_eq_sum, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [star_trivial, mul_comm]; rfl
  rw [hinner_dot, dotProduct_mulVec_smul_vecMulVec]

private theorem sum_row_mul_eq {m : ℕ} (c a b : ℝ) (B D u : EuclideanSpace ℝ (Fin m)) :
    (∑ j : Fin m, (c * (a * B j + b * D j)) * u j) = c * (a * ⟪B, u⟫ + b * ⟪D, u⟫) := by
  rw [inner_euclideanSpace_eq_sum, inner_euclideanSpace_eq_sum]
  have hsum : (∑ j : Fin m, (c * (a * B j + b * D j)) * u j) =
      ∑ j : Fin m, (c * a * (u j * B j) + c * b * (u j * D j)) :=
    Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring

/-- Repaired conditional quadratic expectation identity: for an arbitrary `2 × 2` matrix `P` (not
necessarily symmetric) and any correlated white noise `noise : CorrelatedWhiteNoise Ω p.rho`, the
conditional quadratic expectation equals the quadratic form in `(x, y)` and `u` governed by
`(repairedRiccatiF p P, repairedRiccatiH p P, repairedRiccatiG p P)`. -/
theorem condQuadExpectation_eq_repairedRiccati {m : ℕ} (p : LQControlParameters m)
    {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (noise : CorrelatedWhiteNoise Ω p.rho) (P : Matrix (Fin 2) (Fin 2) ℝ)
    (x y : ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    condQuadExpectation p noise P x y u =
      ⟪stateVec x y, (repairedRiccatiF p P).toEuclideanLin (stateVec x y)⟫ +
        2 * ⟪(Matrix.transpose (repairedRiccatiH p P)).toEuclideanLin (stateVec x y), u⟫ +
        ⟪u, (repairedRiccatiG p P).toEuclideanLin u⟫ := by
  rw [condQuadExpectation_eq, inner_matrix_stateVec, repairedRiccatiF_00, repairedRiccatiF_01,
    repairedRiccatiF_10, repairedRiccatiF_11, inner_transpose_stateVec, repairedRiccatiG_eq,
    inner_smul_vecMulVec_self]
  have hH0 : (∑ j : Fin m, repairedRiccatiH p P 0 j * u j) =
      P 0 0 * (p.A * ⟪p.B, u⟫ + p.C * ⟪p.D, u⟫) := by
    simp_rw [repairedRiccatiH_0]; exact sum_row_mul_eq (P 0 0) p.A p.C p.B p.D u
  have hH1 : (∑ j : Fin m, repairedRiccatiH p P 1 j * u j) =
      ((P 0 1 + P 1 0) / 2) * (p.aBar * ⟪p.B, u⟫ + p.rho * p.cBar * ⟪p.D, u⟫) := by
    simp_rw [repairedRiccatiH_1]
    exact sum_row_mul_eq ((P 0 1 + P 1 0) / 2) p.aBar (p.rho * p.cBar) p.B p.D u
  rw [hH0, hH1]; ring

/-- Integrated conditional quadratic expectation identity over an exploratory control law
`policy : Measure (EuclideanSpace ℝ (Fin m))` (`MemLp id 2 policy`). -/
theorem integral_condQuadExpectation_eq_repairedRiccati {m : ℕ} (p : LQControlParameters m)
    {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (noise : CorrelatedWhiteNoise Ω p.rho) (P : Matrix (Fin 2) (Fin 2) ℝ)
    (x y : ℝ) {policy : Measure (EuclideanSpace ℝ (Fin m))} [IsProbabilityMeasure policy]
    (h2 : MemLp id 2 policy) :
    (∫ u, condQuadExpectation p noise P x y u ∂policy) =
      ⟪stateVec x y, (repairedRiccatiF p P).toEuclideanLin (stateVec x y)⟫ +
        2 * (∫ u, ⟪(Matrix.transpose (repairedRiccatiH p P)).toEuclideanLin (stateVec x y), u⟫
          ∂policy) +
        ∫ u, ⟪u, (repairedRiccatiG p P).toEuclideanLin u⟫ ∂policy := by
  set h : EuclideanSpace ℝ (Fin m) :=
    (Matrix.transpose (repairedRiccatiH p P)).toEuclideanLin (stateVec x y)
  have hint_h0 : Integrable (fun u : EuclideanSpace ℝ (Fin m) ↦ ⟪h, u⟫) policy :=
    ((h2.integrable one_le_two).inner_const h).congr
      (.of_forall fun u ↦ show ⟪id u, h⟫ = ⟪h, u⟫ by rw [real_inner_comm]; rfl)
  have hint_G : Integrable
      (fun u : EuclideanSpace ℝ (Fin m) ↦ ⟪u, (repairedRiccatiG p P).toEuclideanLin u⟫) policy :=
    (InformationTheory.integrable_inner_toEuclideanLin_sub_of_memLp_two h2
      (repairedRiccatiG p P) 0).congr (.of_forall fun u ↦ by simp)
  set c : ℝ := ⟪stateVec x y, (repairedRiccatiF p P).toEuclideanLin (stateVec x y)⟫
  have hint_2h : Integrable (fun u : EuclideanSpace ℝ (Fin m) ↦ 2 * ⟪h, u⟫) policy :=
    hint_h0.const_mul 2
  have hint_c2h : Integrable (fun u : EuclideanSpace ℝ (Fin m) ↦ c + 2 * ⟪h, u⟫) policy :=
    (integrable_const c).add hint_2h
  have hpt : (fun u : EuclideanSpace ℝ (Fin m) ↦ condQuadExpectation p noise P x y u) =
      fun u ↦ (c + 2 * ⟪h, u⟫) + ⟪u, (repairedRiccatiG p P).toEuclideanLin u⟫ :=
    funext fun u ↦ condQuadExpectation_eq_repairedRiccati p noise P x y u
  rw [hpt, integral_add hint_c2h hint_G, integral_add (integrable_const c) hint_2h,
    integral_const, probReal_univ, one_smul, integral_const_mul]

/-! ### 3. One-Step Exploratory Bellman Variational Problem -/

/-- Entropy-regularized one-step Bellman objective at state `(x, y)` under exploratory policy law
`policy : Measure (EuclideanSpace ℝ (Fin m))`:
`E_{u ~ policy}[condQuadExpectation p noise P x y u] + lam * (-relDiffEntropy volume policy)`. -/
def bellmanStepObj {m : ℕ} (p : LQControlParameters m) {Ω : Type*}
    [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (noise : CorrelatedWhiteNoise Ω p.rho) (P : Matrix (Fin 2) (Fin 2) ℝ)
    (x y : ℝ) (policy : Measure (EuclideanSpace ℝ (Fin m))) : EReal :=
  ((∫ u, condQuadExpectation p noise P x y u ∂policy : ℝ) : EReal) +
    (p.lam : EReal) * (-InformationTheory.relDiffEntropy volume policy)

theorem bellmanStepObj_def {m : ℕ} (p : LQControlParameters m) {Ω : Type*}
    [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (noise : CorrelatedWhiteNoise Ω p.rho) (P : Matrix (Fin 2) (Fin 2) ℝ)
    (x y : ℝ) (policy : Measure (EuclideanSpace ℝ (Fin m))) :
    bellmanStepObj p noise P x y policy =
      ((∫ u, condQuadExpectation p noise P x y u ∂policy : ℝ) : EReal) +
        (p.lam : EReal) * (-InformationTheory.relDiffEntropy volume policy) :=
  rfl

/-- Exact reduction of the one-step exploratory Bellman objective `bellmanStepObj` to the
multivariate quadratic Gibbs functional on `EuclideanSpace ℝ (Fin m)`. -/
theorem bellmanStepObj_eq_quadraticGibbs {m : ℕ} (p : LQControlParameters m)
    {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (noise : CorrelatedWhiteNoise Ω p.rho) (P : Matrix (Fin 2) (Fin 2) ℝ)
    (x y : ℝ) {policy : Measure (EuclideanSpace ℝ (Fin m))} [IsProbabilityMeasure policy]
    (h2 : MemLp id 2 policy) :
    bellmanStepObj p noise P x y policy =
      ((⟪stateVec x y, (repairedRiccatiF p P).toEuclideanLin (stateVec x y)⟫ : ℝ) : EReal) +
        ((∫ u, ⟪u, (repairedRiccatiG p P).toEuclideanLin u⟫ +
          2 * ⟪(Matrix.transpose (repairedRiccatiH p P)).toEuclideanLin (stateVec x y), u⟫
            ∂policy : ℝ) : EReal) +
        (p.lam : EReal) * (-InformationTheory.relDiffEntropy volume policy) := by
  rw [bellmanStepObj_def]
  set z : EuclideanSpace ℝ (Fin 2) := stateVec x y
  set F : Matrix (Fin 2) (Fin 2) ℝ := repairedRiccatiF p P
  set H : Matrix (Fin 2) (Fin m) ℝ := repairedRiccatiH p P
  set G : Matrix (Fin m) (Fin m) ℝ := repairedRiccatiG p P
  set h : EuclideanSpace ℝ (Fin m) := (Matrix.transpose H).toEuclideanLin z
  have hint_G : Integrable (fun u : EuclideanSpace ℝ (Fin m) ↦ ⟪u, G.toEuclideanLin u⟫) policy :=
    (InformationTheory.integrable_inner_toEuclideanLin_sub_of_memLp_two h2 G 0).congr
      (.of_forall fun u ↦ by simp)
  have hint_h : Integrable (fun u : EuclideanSpace ℝ (Fin m) ↦ (2 : ℝ) * ⟪h, u⟫) policy :=
    (((h2.integrable one_le_two).inner_const h).const_mul (2 : ℝ)).congr
      (.of_forall fun u ↦ show (2 : ℝ) * ⟪id u, h⟫ = (2 : ℝ) * ⟪h, u⟫ by
        rw [real_inner_comm]; rfl)
  have hint_GH : Integrable (fun u : EuclideanSpace ℝ (Fin m) ↦
      ⟪u, G.toEuclideanLin u⟫ + 2 * ⟪h, u⟫) policy := hint_G.add hint_h
  have hpt : (fun u : EuclideanSpace ℝ (Fin m) ↦ condQuadExpectation p noise P x y u) =
      fun u ↦ ⟪z, F.toEuclideanLin z⟫ + (⟪u, G.toEuclideanLin u⟫ + 2 * ⟪h, u⟫) :=
    funext fun u ↦ by rw [condQuadExpectation_eq_repairedRiccati]; ring
  rw [hpt, integral_add (integrable_const _) hint_GH, integral_const, probReal_univ,
    one_smul, EReal.coe_add]

private theorem inner_transpose_toEuclideanLin_inv {m : ℕ}
    (H : Matrix (Fin 2) (Fin m) ℝ) (G : Matrix (Fin m) (Fin m) ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    ⟪(Matrix.transpose H).toEuclideanLin z,
        G⁻¹.toEuclideanLin ((Matrix.transpose H).toEuclideanLin z)⟫ =
      ⟪z, (H * G⁻¹ * Matrix.transpose H).toEuclideanLin z⟫ := by
  have hadj : ((Matrix.transpose H).toEuclideanLin).adjoint = H.toEuclideanLin := by
    have h1 := Matrix.toEuclideanLin_conjTranspose_eq_adjoint (Matrix.transpose H)
    have h2 : Matrix.conjTranspose (Matrix.transpose H) = H := by ext i j; simp
    rw [h2] at h1; exact h1.symm
  rw [← LinearMap.adjoint_inner_right (Matrix.transpose H).toEuclideanLin z
      (G⁻¹.toEuclideanLin ((Matrix.transpose H).toEuclideanLin z)), hadj]
  simp [Matrix.toEuclideanLin]

/-- **Exact KL-divergence decomposition of the one-step Bellman objective**: for `0 < p.lam` and
`(repairedRiccatiG p P).PosDef`, `bellmanStepObj` decomposes into `p.lam * klDiv policy π*` plus the
one-step Riccati quadratic value and log-determinant entropy bonus. -/
theorem bellmanStepObj_eq_klDiv_add {m : ℕ} (p : LQControlParameters m)
    {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (noise : CorrelatedWhiteNoise Ω p.rho) (P : Matrix (Fin 2) (Fin 2) ℝ)
    (hG : (repairedRiccatiG p P).PosDef) (hlam : 0 < p.lam)
    (x y : ℝ) {policy : Measure (EuclideanSpace ℝ (Fin m))} [IsProbabilityMeasure policy]
    (h2 : MemLp id 2 policy) :
    bellmanStepObj p noise P x y policy =
      (p.lam : EReal) *
          (InformationTheory.klDiv policy
            (multivariateGaussian
              (-((repairedRiccatiG p P)⁻¹.toEuclideanLin
                ((Matrix.transpose (repairedRiccatiH p P)).toEuclideanLin (stateVec x y))))
              ((p.lam / 2) • (repairedRiccatiG p P)⁻¹)) : EReal) +
        (((⟪stateVec x y, (repairedRiccatiStep p P).toEuclideanLin (stateVec x y)⟫ +
          (p.lam / 2) * ((m : ℝ) * Real.log (1 / (Real.pi * p.lam)) +
            Real.log (repairedRiccatiG p P).det)) : ℝ) : EReal) := by
  set z : EuclideanSpace ℝ (Fin 2) := stateVec x y
  set F : Matrix (Fin 2) (Fin 2) ℝ := repairedRiccatiF p P
  set H : Matrix (Fin 2) (Fin m) ℝ := repairedRiccatiH p P
  set G : Matrix (Fin m) (Fin m) ℝ := repairedRiccatiG p P
  set h : EuclideanSpace ℝ (Fin m) := (Matrix.transpose H).toEuclideanLin z
  rw [bellmanStepObj_eq_quadraticGibbs p noise P x y h2, add_assoc,
    InformationTheory.quadraticGibbs_eq_klDiv_add h2 hG h hlam]
  simp only [Fintype.card_fin]
  have hstep : ⟪z, F.toEuclideanLin z⟫ - ⟪h, G⁻¹.toEuclideanLin h⟫ =
      ⟪z, (repairedRiccatiStep p P).toEuclideanLin z⟫ := by
    rw [inner_transpose_toEuclideanLin_inv H G z, ← inner_sub_right, ← LinearMap.sub_apply,
      ← map_sub Matrix.toEuclideanLin, ← repairedRiccatiStep_def]
  rw [add_left_comm, ← EReal.coe_add]
  congr 2; linarith

/-- **Global one-step Bellman lower bound** across all square-integrable exploratory control
laws `policy`. -/
theorem bellmanStepObj_ge {m : ℕ} (p : LQControlParameters m)
    {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (noise : CorrelatedWhiteNoise Ω p.rho) (P : Matrix (Fin 2) (Fin 2) ℝ)
    (hG : (repairedRiccatiG p P).PosDef) (hlam : 0 < p.lam)
    (x y : ℝ) {policy : Measure (EuclideanSpace ℝ (Fin m))} [IsProbabilityMeasure policy]
    (h2 : MemLp id 2 policy) :
    (((⟪stateVec x y, (repairedRiccatiStep p P).toEuclideanLin (stateVec x y)⟫ +
        (p.lam / 2) * ((m : ℝ) * Real.log (1 / (Real.pi * p.lam)) +
          Real.log (repairedRiccatiG p P).det)) : ℝ) : EReal) ≤
      bellmanStepObj p noise P x y policy := by
  rw [bellmanStepObj_eq_klDiv_add p noise P hG hlam x y h2]
  exact le_add_of_nonneg_left
    (mul_nonneg (EReal.coe_nonneg.mpr hlam.le) (EReal.coe_ennreal_nonneg _))

/-- **Unique Gaussian attainment** in the one-step exploratory Bellman minimization problem. -/
theorem bellmanStepObj_eq_iff {m : ℕ} (p : LQControlParameters m)
    {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (noise : CorrelatedWhiteNoise Ω p.rho) (P : Matrix (Fin 2) (Fin 2) ℝ)
    (hG : (repairedRiccatiG p P).PosDef) (hlam : 0 < p.lam)
    (x y : ℝ) {policy : Measure (EuclideanSpace ℝ (Fin m))} [IsProbabilityMeasure policy]
    (h2 : MemLp id 2 policy) :
    bellmanStepObj p noise P x y policy =
        (((⟪stateVec x y, (repairedRiccatiStep p P).toEuclideanLin (stateVec x y)⟫ +
          (p.lam / 2) * ((m : ℝ) * Real.log (1 / (Real.pi * p.lam)) +
            Real.log (repairedRiccatiG p P).det)) : ℝ) : EReal) ↔
      policy = multivariateGaussian
        (-((repairedRiccatiG p P)⁻¹.toEuclideanLin
          ((Matrix.transpose (repairedRiccatiH p P)).toEuclideanLin (stateVec x y))))
        ((p.lam / 2) • (repairedRiccatiG p P)⁻¹) := by
  rw [bellmanStepObj_eq_klDiv_add p noise P hG hlam x y h2]
  set D : ℝ≥0∞ := InformationTheory.klDiv policy
    (multivariateGaussian
      (-((repairedRiccatiG p P)⁻¹.toEuclideanLin
        ((Matrix.transpose (repairedRiccatiH p P)).toEuclideanLin (stateVec x y))))
      ((p.lam / 2) • (repairedRiccatiG p P)⁻¹))
  set c : ℝ := ⟪stateVec x y, (repairedRiccatiStep p P).toEuclideanLin (stateVec x y)⟫ +
    (p.lam / 2) * ((m : ℝ) * Real.log (1 / (Real.pi * p.lam)) +
      Real.log (repairedRiccatiG p P).det)
  have hiff : (p.lam : EReal) * (D : EReal) + (c : EReal) = (c : EReal) ↔ D = 0 := by
    induction D using ENNReal.recTopCoe with
    | top => simp [EReal.mul_top_of_pos (EReal.coe_pos.mpr hlam)]
    | coe d =>
        rw [show ((d : ℝ≥0) : EReal) = ((d : ℝ) : EReal) from rfl, ← EReal.coe_mul,
          ← EReal.coe_add, EReal.coe_eq_coe_iff]
        simp [hlam.ne']
  exact hiff.trans InformationTheory.klDiv_eq_zero_iff

/-- Benchmark market non-vacuity witness: `benchmarkMarketLQ` admits a genuine correlated white
noise on `StdGaussianPair`, positive-definite control matrix `repairedRiccatiG`, and positive
temperature `lam`. -/
theorem benchmarkMarketLQ_bellmanStep_witness :
    Nonempty (CorrelatedWhiteNoise StdGaussianPair benchmarkMarketLQ.rho) ∧
      (repairedRiccatiG benchmarkMarketLQ benchmarkMarketLQ.QT).PosDef ∧
      0 < benchmarkMarketLQ.lam :=
  ⟨⟨correlatedWhiteNoiseStd benchmarkMarketLQ.rho (by simp; norm_num)⟩,
    benchmarkMarketLQ_repairedRiccatiG_posDef, by simp; norm_num⟩

/-! ### 4. Discrepancy Formula and Counterexample for Appendix Lemma `\ref{lem:P}` -/

/-- Right-hand side of the paper's conditional quadratic expectation formula evaluated using
`(paperRiccatiF, paperRiccatiH, paperRiccatiG)`. -/
def paperLemmaPRHS {m : ℕ} (p : LQControlParameters m) (P : Matrix (Fin 2) (Fin 2) ℝ)
    (x y : ℝ) (u : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ⟪stateVec x y, (paperRiccatiF p P).toEuclideanLin (stateVec x y)⟫ +
    2 * ⟪(Matrix.transpose (paperRiccatiH p P)).toEuclideanLin (stateVec x y), u⟫ +
    ⟪u, (paperRiccatiG p P).toEuclideanLin u⟫

theorem paperLemmaPRHS_def {m : ℕ} (p : LQControlParameters m) (P : Matrix (Fin 2) (Fin 2) ℝ)
    (x y : ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    paperLemmaPRHS p P x y u =
      ⟪stateVec x y, (paperRiccatiF p P).toEuclideanLin (stateVec x y)⟫ +
        2 * ⟪(Matrix.transpose (paperRiccatiH p P)).toEuclideanLin (stateVec x y), u⟫ +
        ⟪u, (paperRiccatiG p P).toEuclideanLin u⟫ := rfl

/-- Exact discrepancy between the true conditional quadratic expectation and the paper's
conditional quadratic expectation formula for symmetric `P`:
`2 * (rho - 1) * C * cBar * P 0 1 * x * y`. -/
theorem condQuadExpectation_sub_paperLemmaPRHS_of_isSymm {m : ℕ} (p : LQControlParameters m)
    {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (noise : CorrelatedWhiteNoise Ω p.rho) {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.IsSymm)
    (x y : ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    condQuadExpectation p noise P x y u - paperLemmaPRHS p P x y u =
      2 * (p.rho - 1) * p.C * p.cBar * P 0 1 * x * y := by
  rw [condQuadExpectation_eq_repairedRiccati, paperLemmaPRHS_def, inner_matrix_stateVec,
    inner_matrix_stateVec, repairedRiccatiF_00, repairedRiccatiF_01, repairedRiccatiF_10,
    repairedRiccatiF_11, paperRiccatiF_00, paperRiccatiF_01, paperRiccatiF_10,
    paperRiccatiF_11]
  have hP10 : P 1 0 = P 0 1 := (hP.apply 1 0).symm
  have hH_eq : repairedRiccatiH p P = paperRiccatiH p P := by
    ext i j; fin_cases i <;> simp [hP10]
  have hG_eq : repairedRiccatiG p P = paperRiccatiG p P := by
    rw [repairedRiccatiG_eq, paperRiccatiG_eq]
  rw [hH_eq, hG_eq, hP10]; ring

/-- **Counterexample refuting the paper's conditional quadratic expectation formula**: on the
genuine probability space witness `correlatedWhiteNoiseStd 0`, even for a non-degenerate control
problem with `QT = mat2 1 (-1) (-1) 1`, symmetric `P = QT`, `(repairedRiccatiG p P).PosDef`, and
`0 < p.lam`, the true conditional quadratic expectation differs from `paperLemmaPRHS` by
`2 * (p.rho - 1) * p.C * p.cBar * P 0 1 * x * y = -2 ≠ 0`. -/
theorem lemma_P_paper_counterexample :
    ∃ (p : LQControlParameters 1) (hρ : p.rho ^ 2 ≤ 1) (P : Matrix (Fin 2) (Fin 2) ℝ)
      (x y : ℝ) (u : EuclideanSpace ℝ (Fin 1)),
      p.rho = 0 ∧ p.C = 1 ∧ p.cBar = 1 ∧ P.IsSymm ∧ (repairedRiccatiG p P).PosDef ∧
      0 < p.lam ∧
      condQuadExpectation p (correlatedWhiteNoiseStd p.rho hρ) P x y u -
        paperLemmaPRHS p P x y u =
        2 * (p.rho - 1) * p.C * p.cBar * P 0 1 * x * y ∧
      2 * (p.rho - 1) * p.C * p.cBar * P 0 1 * x * y = -2 ∧
      condQuadExpectation p (correlatedWhiteNoiseStd p.rho hρ) P x y u ≠
        paperLemmaPRHS p P x y u := by
  let p : LQControlParameters 1 :=
    { T := 1, A := 1, B := WithLp.toLp 2 (fun _ ↦ 1), C := 1,
      D := WithLp.toLp 2 (fun _ ↦ 1), aBar := 1, cBar := 1, rho := 0, lam := 1,
      QT := mat2 1 (-1) (-1) 1 }
  have hρ : p.rho ^ 2 ≤ 1 := by norm_num [p]
  let P : Matrix (Fin 2) (Fin 2) ℝ := mat2 1 (-1) (-1) 1
  have hP : P.IsSymm := mat2_isSymm 1 (-1) 1
  have hG : (repairedRiccatiG p P).PosDef :=
    repairedRiccatiG_posDef_fin_one p (by simp [P]) (Or.inl (by simp [p]))
  refine ⟨p, hρ, P, -1, 1, 0, rfl, rfl, rfl, hP, hG, by norm_num [p],
    condQuadExpectation_sub_paperLemmaPRHS_of_isSymm p _ hP (-1) 1 0, by norm_num [p, P], ?_⟩
  intro heq
  have hdiff := condQuadExpectation_sub_paperLemmaPRHS_of_isSymm p
    (correlatedWhiteNoiseStd p.rho hρ) hP (-1) 1 0
  rw [heq, sub_self] at hdiff; norm_num [p, P] at hdiff

end Papers.arxiv_2412_05906
