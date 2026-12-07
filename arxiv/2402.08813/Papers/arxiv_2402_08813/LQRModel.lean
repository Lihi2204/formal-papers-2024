module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Berk Bozkurt, Aditya Mahajan, Ashutosh
   Nayyar, Yi Ouyang, "Model approximation in MDPs with unbounded per-step cost",
   arXiv:2402.08813v1, https://arxiv.org/abs/2402.08813v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08813.Defs
public import PaperLib.Optimization.Control.Riccati.InfiniteHorizon
public import PaperLib.Probability.LinearQuadraticGaussian.Basic
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation

import PaperLib.Analysis.Matrix.HermitianInverse
import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.Probability.Kernel.Composition.Power

/-!
# Linear Quadratic Regulator (LQR) Model and Riccati Correspondence

This module formalizes the discounted infinite-horizon linear quadratic regulator (LQR)
specialization of `MDP`, its discounted algebraic Riccati correspondence, greedy linear feedback
policies, and infinite-horizon optimal value evaluation.

## Main declarations

* `Papers.arxiv_2402_08813.LQRModel`, `Papers.arxiv_2402_08813.lqrNoiseCov`,
  `Papers.arxiv_2402_08813.lqrMDP`, `Papers.arxiv_2402_08813.lqrWeight`,
  `Papers.arxiv_2402_08813.lqrQuadFun`: discounted LQR model tuple, noise covariance matrix,
  induced `MDP`, quadratic weight `1 + ℓ (s ⬝ᵥ s)`, and quadratic functions in
  `WeightedSupFun (Fin ns → ℝ) (lqrWeight ℓ)`.
* `Papers.arxiv_2402_08813.lqrGainMat`, `Papers.arxiv_2402_08813.lqrGainMat_eq`,
  `Papers.arxiv_2402_08813.lqrRiccatiStep_eq`, `Papers.arxiv_2402_08813.lqrLinearPolicy`,
  `Papers.arxiv_2402_08813.bellmanOpReal_lqrLinearPolicy`,
  `Papers.arxiv_2402_08813.bellmanOptOpEReal_lqrQuadFun`,
  `Papers.arxiv_2402_08813.greedySet_lqrQuadFun`: discounted Riccati operator and greedy
  linear feedback policy correspondence.
* `Papers.arxiv_2402_08813.valueFn_lqrGain_of_isStabilizingDARE`,
  `Papers.arxiv_2402_08813.le_valueFn_of_isStabilizingDARE_of_isPolicyStable`,
  `Papers.arxiv_2402_08813.le_valueFn_of_loewnerLim_riccatiIter`,
  `Papers.arxiv_2402_08813.le_valueFn_of_isStabilizingDARE_of_isDetectable`,
  `Papers.arxiv_2402_08813.isOptimalPolicy_lqrGain_of_isStabilizingDARE_of_isDetectable`,
  `Papers.arxiv_2402_08813.lqrQuadFun_eq_optValueFun_of_isDetectable`: infinite-horizon LQR
  value evaluation and policy optimality.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2402.08813v1`, Section 4.4
background and Bellman/Riccati computations):
* `main.tex:855-881`: `LQRModel`, `lqrNoiseCov`, `lqrMDP`, `lqrWeight`, `lqrQuadFun`,
  `lqrGainMat`, `lqrRiccatiStep_eq`, `lqrLinearPolicy`, `bellmanOptOpEReal_lqrQuadFun`,
  `greedySet_lqrQuadFun`, `valueFn_lqrGain_of_isStabilizingDARE`,
  `isOptimalPolicy_lqrGain_of_isStabilizingDARE_of_isDetectable`.
* `Appendix H` (`main.tex:1742-1844`): `bellmanOpReal_lqrLinearPolicy`,
  `abs_dotProduct_mulVec_add_le_lqrWeight`.

## Formalization notes

None in this module (the strict-inequality discrepancy on Assumption `ass:LQ` is formalized in
`LQRBounds.lean` and documented under `## Formalization Notes` in `README.md`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal InnerProductSpace Matrix NNReal Topology

namespace Papers.arxiv_2402_08813

/-! ### 1. LQR Model Tuple and Noise Covariance -/

/-- A discounted infinite-horizon linear quadratic regulator (LQR) model
`⟨A, B, Q, R, noise, γ⟩` on Euclidean state space `ℝ^{n_s}` and action space `ℝ^{n_a}`, with
`Q ⪰ 0`, `R ≻ 0`, zero-mean finite-second-moment i.i.d. disturbance law `noise`, and discount
factor `γ ∈ (0, 1)`. -/
structure LQRModel (ns na : ℕ) where
  /-- State transition matrix `A`. -/
  A : Matrix (Fin ns) (Fin ns) ℝ
  /-- Control input matrix `B`. -/
  B : Matrix (Fin ns) (Fin na) ℝ
  /-- State quadratic cost matrix `Q`. -/
  Q : Matrix (Fin ns) (Fin ns) ℝ
  /-- Positive semidefiniteness of `Q`. -/
  hQ_psd : Q.PosSemidef
  /-- Action quadratic cost matrix `R`. -/
  R : Matrix (Fin na) (Fin na) ℝ
  /-- Positive definiteness of `R`. -/
  hR_pd : R.PosDef
  /-- Disturbance probability measure on `ℝ^{n_s}`. -/
  noise : Measure (Fin ns → ℝ)
  /-- `noise` is a probability measure. -/
  isProbabilityMeasure_noise : IsProbabilityMeasure noise
  /-- Each disturbance coordinate belongs to `L^2(noise)`. -/
  memLp_noise : ∀ i : Fin ns, MemLp (fun w : Fin ns → ℝ ↦ w i) 2 noise
  /-- The disturbance has zero mean `E[w] = 0`. -/
  vecMean_noise : vecMean noise id = 0
  /-- Discount factor `γ ∈ (0, 1)`. -/
  γ : ℝ
  /-- Positivity of `γ`. -/
  γ_pos : 0 < γ
  /-- Strict upper bound `γ < 1`. -/
  γ_lt_one : γ < 1

attribute [scoped instance] LQRModel.isProbabilityMeasure_noise

section LQRModelHelpers

variable {ns na : ℕ} (L : LQRModel ns na)

/-- Symmetry of `L.Q`. -/
theorem LQRModel.hQ_symm : L.Q.IsSymm := L.hQ_psd.isHermitian.isSymm

/-- Positive semidefiniteness of `L.R`. -/
theorem LQRModel.hR_psd : L.R.PosSemidef := L.hR_pd.posSemidef

/-- Symmetry of `L.R`. -/
theorem LQRModel.hR_symm : L.R.IsSymm := L.hR_pd.isHermitian.isSymm

/-- Nonnegativity of `L.γ`. -/
theorem LQRModel.γ_nonneg : 0 ≤ L.γ := L.γ_pos.le

/-- Positivity of `1 - L.γ`. -/
theorem LQRModel.one_sub_γ_pos : 0 < 1 - L.γ := sub_pos.mpr L.γ_lt_one

/-- `√L.γ * √L.γ = L.γ`. -/
theorem LQRModel.sqrt_γ_mul_sqrt_γ : √L.γ * √L.γ = L.γ := Real.mul_self_sqrt L.γ_nonneg

/-- Disturbance covariance matrix `Σ_W = Cov(noise)`. -/
def lqrNoiseCov : Matrix (Fin ns) (Fin ns) ℝ :=
  vecCov L.noise id

/-- Definitional expansion of `lqrNoiseCov`. -/
theorem lqrNoiseCov_def : lqrNoiseCov L = vecCov L.noise id := (rfl)

/-- Entry `(i, j)` of `lqrNoiseCov L`. -/
@[simp, grind =]
theorem lqrNoiseCov_apply (i j : Fin ns) : lqrNoiseCov L i j = vecCov L.noise id i j := (rfl)

/-- Since `L.noise` has zero mean, `lqrNoiseCov L` equals the raw second-moment matrix
`vecSecondMoment L.noise id`. -/
theorem lqrNoiseCov_eq_vecSecondMoment : lqrNoiseCov L = vecSecondMoment L.noise id := by
  have h := vecSecondMoment_eq_secondMomentMatrix (P := L.noise) (X := id) L.memLp_noise
  rw [L.vecMean_noise] at h
  ext i j
  simp only [lqrNoiseCov_apply, h, secondMomentMatrix_apply, Pi.zero_apply, mul_zero, add_zero]

/-- `lqrNoiseCov L` is positive semidefinite. -/
theorem posSemidef_lqrNoiseCov : (lqrNoiseCov L).PosSemidef := by
  rw [lqrNoiseCov_def]
  exact posSemidef_vecCov L.memLp_noise

/-- `lqrNoiseCov L` is symmetric. -/
theorem isSymm_lqrNoiseCov : (lqrNoiseCov L).IsSymm :=
  (posSemidef_lqrNoiseCov L).isHermitian.isSymm

/-- For any positive semidefinite matrix `P`, `(lqrNoiseCov L * P).trace ≥ 0`. -/
theorem trace_lqrNoiseCov_mul_nonneg {P : Matrix (Fin ns) (Fin ns) ℝ} (hP : P.PosSemidef) :
    0 ≤ (lqrNoiseCov L * P).trace := by
  have hid := integral_dotProduct_mulVec_eq_trace_vecSecondMoment P (X := id) L.memLp_noise
  rw [Matrix.trace_mul_comm, lqrNoiseCov_eq_vecSecondMoment, ← hid]
  have hq : ∀ w, 0 ≤ w ⬝ᵥ (P *ᵥ w) := fun w ↦ by
    simpa only [star_trivial] using hP.dotProduct_mulVec_nonneg w
  exact integral_nonneg hq

/-- The trace of `lqrNoiseCov L` is nonnegative. -/
theorem trace_lqrNoiseCov_nonneg : 0 ≤ (lqrNoiseCov L).trace := by
  simpa only [Matrix.mul_one] using trace_lqrNoiseCov_mul_nonneg L Matrix.PosDef.one.posSemidef

end LQRModelHelpers

/-! ### 2. Induced LQR MDP, Quadratic Weight, and Quadratic Value Cone -/

section LQRAndWeight

private def lqrKernel {ns na : ℕ} (L : LQRModel ns na) :
    Kernel ((Fin ns → ℝ) × (Fin na → ℝ)) (Fin ns → ℝ) :=
  Kernel.deterministic
    (fun p : ((Fin ns → ℝ) × (Fin na → ℝ)) × (Fin ns → ℝ) ↦
      L.A *ᵥ p.1.1 + L.B *ᵥ p.1.2 + p.2)
    (by fun_prop) ∘ₖ (Kernel.id ×ₖ Kernel.const _ L.noise)

/-- The discounted infinite-horizon `MDP` induced by an `LQRModel`. -/
def lqrMDP {ns na : ℕ} (L : LQRModel ns na) : MDP (Fin ns → ℝ) (Fin na → ℝ) where
  kernel := lqrKernel L
  isMarkovKernel_kernel := by dsimp [lqrKernel]; infer_instance
  cost := fun sa ↦ sa.1 ⬝ᵥ (L.Q *ᵥ sa.1) + sa.2 ⬝ᵥ (L.R *ᵥ sa.2)
  measurable_cost := by fun_prop
  cMin := 0
  cMin_le := fun sa ↦
    add_nonneg (by simpa only [star_trivial] using L.hQ_psd.dotProduct_mulVec_nonneg sa.1)
      (by simpa only [star_trivial] using L.hR_pd.posSemidef.dotProduct_mulVec_nonneg sa.2)
  γ := L.γ
  γ_pos := L.γ_pos
  γ_lt_one := L.γ_lt_one

/-- Stage cost of `lqrMDP L`. -/
@[simp]
theorem lqrMDP_cost {ns na : ℕ} (L : LQRModel ns na) (sa : (Fin ns → ℝ) × (Fin na → ℝ)) :
    (lqrMDP L).cost sa = sa.1 ⬝ᵥ (L.Q *ᵥ sa.1) + sa.2 ⬝ᵥ (L.R *ᵥ sa.2) :=
  by rfl

/-- Lower cost bound `cMin = 0` of `lqrMDP L`. -/
@[simp]
theorem lqrMDP_cMin {ns na : ℕ} (L : LQRModel ns na) : (lqrMDP L).cMin = 0 :=
  by rfl

/-- Shifted lower bound `cMinDiv = 0` of `lqrMDP L`. -/
@[simp]
theorem lqrMDP_cMinDiv {ns na : ℕ} (L : LQRModel ns na) : (lqrMDP L).cMinDiv = 0 := by
  rw [MDP.cMinDiv_def, lqrMDP_cMin L, zero_div]

/-- Discount factor of `lqrMDP L`. -/
@[simp]
theorem lqrMDP_γ {ns na : ℕ} (L : LQRModel ns na) : (lqrMDP L).γ = L.γ :=
  by rfl

/-- Transition kernel of `lqrMDP L` evaluated at `(s, a)` is the pushforward of `L.noise` by
`w ↦ L.A *ᵥ s + L.B *ᵥ a + w`. -/
@[simp]
theorem lqrMDP_kernel_apply {ns na : ℕ} (L : LQRModel ns na)
    (sa : (Fin ns → ℝ) × (Fin na → ℝ)) :
    (lqrMDP L).kernel sa = L.noise.map (fun w ↦ L.A *ᵥ sa.1 + L.B *ᵥ sa.2 + w) := by
  ext U hU
  let f : (Fin ns → ℝ) → (Fin ns → ℝ) := fun w ↦ L.A *ᵥ sa.1 + L.B *ᵥ sa.2 + w
  have hf : Measurable f := by dsimp [f]; fun_prop
  change (lqrKernel L sa) U = (L.noise.map f) U
  rw [lqrKernel, Kernel.comp_apply,
    Measure.bind_apply hU (Kernel.measurable _).aemeasurable,
    Kernel.lintegral_id_prod (Kernel.measurable_coe _ hU), Kernel.const_apply,
    Measure.map_apply hf hU, ← one_mul (L.noise (f ⁻¹' U)),
    ← MeasureTheory.lintegral_indicator_const (hf hU) 1]
  refine lintegral_congr fun w ↦ ?_
  rw [Kernel.deterministic_apply, Measure.dirac_apply' _ hU]
  rfl

/-- Quadratic weight function `w(s) = 1 + ℓ * (s ⬝ᵥ s)`. -/
def lqrWeight {ns : ℕ} (ℓ : ℝ) (s : Fin ns → ℝ) : ℝ :=
  1 + ℓ * (s ⬝ᵥ s)

/-- Definitional expansion of `lqrWeight`. -/
theorem lqrWeight_def {ns : ℕ} (ℓ : ℝ) (s : Fin ns → ℝ) :
    lqrWeight ℓ s = 1 + ℓ * (s ⬝ᵥ s) :=
  (rfl)

/-- Pointwise evaluation of `lqrWeight`. -/
@[simp, grind =]
theorem lqrWeight_apply {ns : ℕ} (ℓ : ℝ) (s : Fin ns → ℝ) :
    lqrWeight ℓ s = 1 + ℓ * (s ⬝ᵥ s) :=
  (rfl)

/-- `1 ≤ lqrWeight ℓ s` whenever `0 ≤ ℓ`. -/
theorem one_le_lqrWeight {ns : ℕ} {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (s : Fin ns → ℝ) :
    1 ≤ lqrWeight ℓ s := by
  rw [lqrWeight_apply]
  have hdot : 0 ≤ s ⬝ᵥ s := by simpa only [star_trivial] using dotProduct_self_star_nonneg s
  linarith [mul_nonneg hℓ hdot]

/-- `0 < lqrWeight ℓ s` whenever `0 ≤ ℓ`. -/
theorem pos_lqrWeight {ns : ℕ} {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (s : Fin ns → ℝ) :
    0 < lqrWeight ℓ s :=
  zero_lt_one.trans_le (one_le_lqrWeight hℓ s)

/-- `IsPosWeight (lqrWeight ℓ)` whenever `0 ≤ ℓ`. -/
theorem isPosWeight_lqrWeight {ns : ℕ} {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    IsPosWeight (lqrWeight (ns := ns) ℓ) :=
  isPosWeight_of_one_le (one_le_lqrWeight hℓ)

/-- Measurability of `lqrWeight ℓ`. -/
theorem measurable_lqrWeight {ns : ℕ} (ℓ : ℝ) : Measurable (lqrWeight (ns := ns) ℓ) := by
  unfold lqrWeight
  fun_prop

private lemma real_norm_sq_toLp {n : ℕ} (x : Fin n → ℝ) :
    ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ ^ 2 = x ⬝ᵥ x := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [dotProduct, Real.norm_eq_abs, sq]

/-- Quadratic-form bound `|s ⬝ᵥ (M *ᵥ s)| ≤ Matrix.spectralNorm M * (s ⬝ᵥ s)`. -/
theorem abs_dotProduct_mulVec_le_spectralNorm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (s : Fin n → ℝ) :
    |s ⬝ᵥ (M *ᵥ s)| ≤ Matrix.spectralNorm M * (s ⬝ᵥ s) := by
  have hinner : ⟪WithLp.toLp 2 s, M.toEuclideanLin (WithLp.toLp 2 s)⟫_ℝ = s ⬝ᵥ (M *ᵥ s) := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ((M *ᵥ s) i) * s i = s i * (M *ᵥ s) i
    ring
  rw [← hinner, ← real_norm_sq_toLp s]
  calc |⟪WithLp.toLp 2 s, M.toEuclideanLin (WithLp.toLp 2 s)⟫_ℝ|
      ≤ ‖WithLp.toLp 2 s‖ * ‖M.toEuclideanLin (WithLp.toLp 2 s)‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖WithLp.toLp 2 s‖ * (Matrix.spectralNorm M * ‖WithLp.toLp 2 s‖) :=
        mul_le_mul_of_nonneg_left (Matrix.norm_toEuclideanLin_le_spectralNorm M _) (norm_nonneg _)
    _ = Matrix.spectralNorm M * ‖WithLp.toLp 2 s‖ ^ 2 := by ring

/-- Euclidean operator-norm bound `(M *ᵥ s) ⬝ᵥ (M *ᵥ s) ≤ Matrix.spectralNorm M ^ 2 * (s ⬝ᵥ s)`. -/
theorem mulVec_dotProduct_mulVec_le_spectralNorm_sq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (s : Fin n → ℝ) :
    (M *ᵥ s) ⬝ᵥ (M *ᵥ s) ≤ Matrix.spectralNorm M ^ 2 * (s ⬝ᵥ s) := by
  have hlhs : (M *ᵥ s) ⬝ᵥ (M *ᵥ s) = ‖M.toEuclideanLin (WithLp.toLp 2 s)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (M *ᵥ s) i * (M *ᵥ s) i = ((M *ᵥ s) i) ^ 2
    exact (sq _).symm
  rw [hlhs, ← real_norm_sq_toLp s, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (Matrix.norm_toEuclideanLin_le_spectralNorm M _) 2

/-- Weighted growth bound `|s ⬝ᵥ (M *ᵥ s) + c| ≤ max (spectralNorm M / ℓ) |c| * lqrWeight ℓ s`. -/
theorem abs_dotProduct_mulVec_add_le_lqrWeight {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (c ℓ : ℝ) (hℓ : 0 < ℓ) (s : Fin n → ℝ) :
    |s ⬝ᵥ (M *ᵥ s) + c| ≤ max (Matrix.spectralNorm M / ℓ) |c| * lqrWeight ℓ s := by
  set C : ℝ := max (Matrix.spectralNorm M / ℓ) |c|
  have h1 : Matrix.spectralNorm M / ℓ ≤ C := le_max_left _ _
  have h2 : |c| ≤ C := le_max_right _ _
  have hdot_nn : 0 ≤ s ⬝ᵥ s := by simpa only [star_trivial] using dotProduct_self_star_nonneg s
  have hM : Matrix.spectralNorm M ≤ C * ℓ := by
    calc Matrix.spectralNorm M = (Matrix.spectralNorm M / ℓ) * ℓ := (div_mul_cancel₀ _ hℓ.ne').symm
      _ ≤ C * ℓ := mul_le_mul_of_nonneg_right h1 hℓ.le
  calc |s ⬝ᵥ (M *ᵥ s) + c|
      ≤ |s ⬝ᵥ (M *ᵥ s)| + |c| := abs_add_le _ _
    _ ≤ Matrix.spectralNorm M * (s ⬝ᵥ s) + |c| :=
        add_le_add (abs_dotProduct_mulVec_le_spectralNorm M s) le_rfl
    _ ≤ (C * ℓ) * (s ⬝ᵥ s) + C :=
        add_le_add (mul_le_mul_of_nonneg_right hM hdot_nn) h2
    _ = C * lqrWeight ℓ s := by rw [lqrWeight_apply]; ring

/-- Quadratic value function `s ↦ s ⬝ᵥ (P *ᵥ s) + q` bundled in
`WeightedSupFun (Fin ns → ℝ) (lqrWeight ℓ)`. -/
def lqrQuadFun {ns : ℕ} (P : Matrix (Fin ns) (Fin ns) ℝ) (q ℓ : ℝ) (hℓ : 0 < ℓ)
    (hP : P.IsSymm) : WeightedSupFun (Fin ns → ℝ) (lqrWeight ℓ) :=
  weightedSupFunOf (fun s ↦ s ⬝ᵥ (P *ᵥ s) + q) (le_max_of_le_right (abs_nonneg q)) fun s ↦ by
    simpa only [hP.eq, Matrix.spectralNorm_transpose] using
      abs_dotProduct_mulVec_add_le_lqrWeight Pᵀ q ℓ hℓ s

/-- Pointwise evaluation of `lqrQuadFun`. -/
@[simp, grind =]
theorem lqrQuadFun_apply {ns : ℕ} (P : Matrix (Fin ns) (Fin ns) ℝ) (q ℓ : ℝ) (hℓ : 0 < ℓ)
    (hP : P.IsSymm) (s : Fin ns → ℝ) :
    lqrQuadFun P q ℓ hℓ hP s = s ⬝ᵥ (P *ᵥ s) + q :=
  weightedSupFunOf_apply _ _ _ s

/-- Measurability of `lqrQuadFun`. -/
theorem measurable_lqrQuadFun {ns : ℕ} (P : Matrix (Fin ns) (Fin ns) ℝ) (q ℓ : ℝ) (hℓ : 0 < ℓ)
    (hP : P.IsSymm) :
    Measurable (lqrQuadFun P q ℓ hℓ hP) := by
  have hfun : (lqrQuadFun P q ℓ hℓ hP : (Fin ns → ℝ) → ℝ) = fun s ↦ s ⬝ᵥ (P *ᵥ s) + q :=
    funext (lqrQuadFun_apply P q ℓ hℓ hP)
  rw [hfun]
  fun_prop

/-- A positive semidefinite quadratic function with `0 ≤ q` belongs to `valueSet (lqrMDP L) w`. -/
theorem lqrQuadFun_mem_valueSet {ns na : ℕ} (L : LQRModel ns na)
    {P : Matrix (Fin ns) (Fin ns) ℝ} (hP : P.PosSemidef) {q : ℝ} (hq : 0 ≤ q) {ℓ : ℝ}
    (hℓ : 0 < ℓ) :
    lqrQuadFun P q ℓ hℓ hP.isHermitian.isSymm ∈ valueSet (lqrMDP L) (lqrWeight ℓ) := by
  rw [mem_valueSet_iff]
  refine ⟨measurable_lqrQuadFun P q ℓ hℓ hP.isHermitian.isSymm, fun s ↦ ?_⟩
  rw [lqrMDP_cMinDiv, lqrQuadFun_apply]
  have hq_nn : 0 ≤ s ⬝ᵥ (P *ᵥ s) := by
    simpa only [star_trivial] using hP.dotProduct_mulVec_nonneg s
  linarith

end LQRAndWeight

/-! ### 3. Gain Matrix, Discounted Riccati Algebra, Linear Policies, and Bellman Operators -/

section RiccatiAndBellman

variable {ns na : ℕ}

/-- Optimal LQR feedback gain matrix `K = γ (R + γ Bᵀ P B)⁻¹ Bᵀ P A`. -/
def lqrGainMat (L : LQRModel ns na) (P : Matrix (Fin ns) (Fin ns) ℝ) :
    Matrix (Fin na) (Fin ns) ℝ :=
  Matrix.lqrGain (√L.γ • L.A) (√L.γ • L.B) L.R P

/-- Definitional expansion of `lqrGainMat`. -/
theorem lqrGainMat_def (L : LQRModel ns na) (P : Matrix (Fin ns) (Fin ns) ℝ) :
    lqrGainMat L P = Matrix.lqrGain (√L.γ • L.A) (√L.γ • L.B) L.R P :=
  by rfl

/-- Explicit discounted formula
`lqrGainMat L P = L.γ • (L.R + L.γ • L.Bᵀ * P * L.B)⁻¹ * (L.Bᵀ * P * L.A)`. -/
theorem lqrGainMat_eq (L : LQRModel ns na) (P : Matrix (Fin ns) (Fin ns) ℝ) :
    lqrGainMat L P = L.γ • (L.R + L.γ • L.Bᵀ * P * L.B)⁻¹ * (L.Bᵀ * P * L.A) := by
  rw [lqrGainMat_def, Matrix.lqrGain_def, Matrix.lqrControlHessian_def]
  simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    L.sqrt_γ_mul_sqrt_γ]

/-- Explicit discounted Riccati step formula matching `main.tex:872`. -/
theorem lqrRiccatiStep_eq (L : LQRModel ns na) (P : Matrix (Fin ns) (Fin ns) ℝ) :
    Matrix.riccatiStep (√L.γ • L.A) (√L.γ • L.B) L.Q L.R P =
      L.Q + L.γ • L.Aᵀ * P * L.A -
        L.γ ^ 2 • L.Aᵀ * P * L.B * (L.R + L.γ • L.Bᵀ * P * L.B)⁻¹ * (L.Bᵀ * P * L.A) := by
  rw [Matrix.riccatiStep_def, Matrix.lqrControlHessian_def]
  simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    L.sqrt_γ_mul_sqrt_γ]
  have hsq : L.γ * L.γ = L.γ ^ 2 := (sq L.γ).symm
  rw [hsq]

/-- Deterministic linear state-feedback policy `s ↦ δ_{-(K *ᵥ s)}`. -/
def lqrLinearPolicy (K : Matrix (Fin na) (Fin ns) ℝ) :
    Kernel (Fin ns → ℝ) (Fin na → ℝ) :=
  detPolicy (fun s ↦ -(K *ᵥ s)) (by fun_prop)

/-- Definitional expansion of `lqrLinearPolicy`. -/
theorem lqrLinearPolicy_def (K : Matrix (Fin na) (Fin ns) ℝ) :
    lqrLinearPolicy K = detPolicy (fun s ↦ -(K *ᵥ s)) (by fun_prop) :=
  (rfl)

/-- Evaluation of `lqrLinearPolicy K` at `s`. -/
@[simp]
theorem lqrLinearPolicy_apply (K : Matrix (Fin na) (Fin ns) ℝ) (s : Fin ns → ℝ) :
    lqrLinearPolicy K s = Measure.dirac (-(K *ᵥ s)) := by
  rw [lqrLinearPolicy_def, detPolicy_apply]

/-- `lqrLinearPolicy K` is a Markov kernel. -/
scoped instance instIsMarkovKernelLqrLinearPolicy (K : Matrix (Fin na) (Fin ns) ℝ) :
    IsMarkovKernel (lqrLinearPolicy K) := by
  rw [lqrLinearPolicy_def]
  infer_instance

/-- Stage cost of `lqrLinearPolicy K` in `lqrMDP L`. -/
@[simp]
theorem policyCost_lqrLinearPolicy (L : LQRModel ns na) (K : Matrix (Fin na) (Fin ns) ℝ)
    (s : Fin ns → ℝ) :
    policyCost (lqrMDP L) (lqrLinearPolicy K) s = s ⬝ᵥ ((L.Q + Kᵀ * L.R * K) *ᵥ s) := by
  rw [lqrLinearPolicy_def, policyCost_detPolicy, lqrMDP_cost L]
  simp only [Matrix.add_mulVec, dotProduct_add, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg,
    neg_neg, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  rw [Matrix.dotProduct_mulVec s Kᵀ _, Matrix.vecMul_transpose]

/-- Next-state transition kernel of `lqrLinearPolicy K` in `lqrMDP L`. -/
@[simp]
theorem policyNextKernel_lqrLinearPolicy (L : LQRModel ns na) (K : Matrix (Fin na) (Fin ns) ℝ)
    (s : Fin ns → ℝ) :
    policyNextKernel (lqrMDP L) (lqrLinearPolicy K) s =
      L.noise.map (fun w ↦ (L.A - L.B * K) *ᵥ s + w) := by
  rw [lqrLinearPolicy_def, policyNextKernel_detPolicy, lqrMDP_kernel_apply L]
  congr 1
  funext w
  rw [Matrix.mulVec_neg, Matrix.sub_mulVec, Matrix.mulVec_mulVec, sub_eq_add_neg]

private lemma memLp_add_const_noise (L : LQRModel ns na) (m : Fin ns → ℝ) (i : Fin ns) :
    MemLp (fun w : Fin ns → ℝ ↦ m i + w i) 2 L.noise :=
  (memLp_const (m i)).add (L.memLp_noise i)

/-- Integrability of `w ↦ (m + w) ⬝ᵥ (P *ᵥ (m + w))` under `L.noise`. -/
theorem integrable_quad_add_noise (L : LQRModel ns na) (P : Matrix (Fin ns) (Fin ns) ℝ)
    (m : Fin ns → ℝ) :
    Integrable (fun w ↦ (m + w) ⬝ᵥ (P *ᵥ (m + w))) L.noise := by
  have hpt : (fun w ↦ (m + w) ⬝ᵥ (P *ᵥ (m + w))) =
      fun w ↦ ∑ i : Fin ns, ∑ j : Fin ns, P i j * ((m j + w j) * (m i + w i)) := by
    ext w
    simp only [dotProduct, Matrix.mulVec, Pi.add_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hpt]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦
      ((memLp_add_const_noise L m j).integrable_mul (memLp_add_const_noise L m i)).const_mul _

/-- Exact expectation `∫ w, (m + w) ⬝ᵥ (P *ᵥ (m + w)) ∂L.noise = m ⬝ᵥ (P *ᵥ m) + Tr(Σ_W P)`. -/
theorem integral_quad_add_noise (L : LQRModel ns na) (P : Matrix (Fin ns) (Fin ns) ℝ)
    (m : Fin ns → ℝ) :
    ∫ w, (m + w) ⬝ᵥ (P *ᵥ (m + w)) ∂L.noise =
      m ⬝ᵥ (P *ᵥ m) + (lqrNoiseCov L * P).trace := by
  have hlin (v : Fin ns → ℝ) :
      Integrable (fun w ↦ v ⬝ᵥ w) L.noise ∧ ∫ w, v ⬝ᵥ w ∂L.noise = 0 := by
    have hpt : (fun w : Fin ns → ℝ ↦ v ⬝ᵥ w) = fun w ↦ ∑ i : Fin ns, v i * w i := (rfl)
    refine ⟨by rw [hpt]; exact integrable_finsetSum Finset.univ fun i _ ↦
      ((L.memLp_noise i).integrable (by norm_num)).const_mul _, ?_⟩
    rw [hpt, integral_finsetSum Finset.univ fun i _ ↦
      ((L.memLp_noise i).integrable (by norm_num)).const_mul _]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hm0 : ∫ w, w i ∂L.noise = 0 := by
      simpa only [vecMean_apply, id_eq, Pi.zero_apply] using congrFun L.vecMean_noise i
    rw [integral_const_mul, hm0, mul_zero]
  have h1 : Integrable (fun _ : Fin ns → ℝ ↦ m ⬝ᵥ (P *ᵥ m)) L.noise := integrable_const _
  have h2 : Integrable (fun w ↦ m ⬝ᵥ (P *ᵥ w)) L.noise ∧ ∫ w, m ⬝ᵥ (P *ᵥ w) ∂L.noise = 0 := by
    simpa only [Matrix.dotProduct_mulVec] using hlin (m ᵥ* P)
  have h3 : Integrable (fun w ↦ w ⬝ᵥ (P *ᵥ m)) L.noise ∧ ∫ w, w ⬝ᵥ (P *ᵥ m) ∂L.noise = 0 := by
    simpa only [dotProduct_comm] using hlin (P *ᵥ m)
  have h4 : Integrable (fun w ↦ w ⬝ᵥ (P *ᵥ w)) L.noise := by
    simpa only [zero_add] using integrable_quad_add_noise L P 0
  have hsplit : (fun w ↦ (m + w) ⬝ᵥ (P *ᵥ (m + w))) =
      fun w ↦ (m ⬝ᵥ (P *ᵥ m) + m ⬝ᵥ (P *ᵥ w)) + (w ⬝ᵥ (P *ᵥ m) + w ⬝ᵥ (P *ᵥ w)) := by
    ext w; simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct]; ring
  have hint4 : ∫ w, w ⬝ᵥ (P *ᵥ w) ∂L.noise = (lqrNoiseCov L * P).trace := by
    rw [Matrix.trace_mul_comm, lqrNoiseCov_eq_vecSecondMoment]
    exact integral_dotProduct_mulVec_eq_trace_vecSecondMoment P (X := id) L.memLp_noise
  have hi1 : ∫ w, (m ⬝ᵥ (P *ᵥ m) + m ⬝ᵥ (P *ᵥ w)) ∂L.noise = m ⬝ᵥ (P *ᵥ m) :=
    (integral_add h1 h2.1).trans (by rw [integral_const, probReal_univ, one_smul, h2.2, add_zero])
  have hi2 : ∫ w, (w ⬝ᵥ (P *ᵥ m) + w ⬝ᵥ (P *ᵥ w)) ∂L.noise = (lqrNoiseCov L * P).trace :=
    (integral_add h3.1 h4).trans (by rw [h3.2, zero_add, hint4])
  rw [hsplit]
  exact (integral_add (h1.add h2.1) (h3.1.add h4)).trans (by
    simpa only [Pi.add_apply] using congrArg₂ (· + ·) hi1 hi2)

/-- Integrability of `s' ↦ s' ⬝ᵥ (P *ᵥ s') + q` under `(lqrMDP L).kernel (s, a)`. -/
theorem integrable_quad_lqrKernel (L : LQRModel ns na) (P : Matrix (Fin ns) (Fin ns) ℝ)
    (q : ℝ) (s : Fin ns → ℝ) (a : Fin na → ℝ) :
    Integrable (fun s' ↦ s' ⬝ᵥ (P *ᵥ s') + q) ((lqrMDP L).kernel (s, a)) := by
  rw [lqrMDP_kernel_apply]
  refine (integrable_map_measure (by fun_prop) (by fun_prop)).mpr ?_
  exact (integrable_quad_add_noise L P (L.A *ᵥ s + L.B *ᵥ a)).add (integrable_const q)

/-- Exact expectation of `s' ↦ s' ⬝ᵥ (P *ᵥ s') + q` under `(lqrMDP L).kernel (s, a)`. -/
theorem integral_quad_lqrKernel (L : LQRModel ns na) (P : Matrix (Fin ns) (Fin ns) ℝ)
    (q : ℝ) (s : Fin ns → ℝ) (a : Fin na → ℝ) :
    ∫ s', (s' ⬝ᵥ (P *ᵥ s') + q) ∂((lqrMDP L).kernel (s, a)) =
      (L.A *ᵥ s + L.B *ᵥ a) ⬝ᵥ (P *ᵥ (L.A *ᵥ s + L.B *ᵥ a)) + q + (lqrNoiseCov L * P).trace := by
  rw [lqrMDP_kernel_apply, integral_map (by fun_prop) (by fun_prop)]
  have h1 := integrable_quad_add_noise L P (L.A *ᵥ s + L.B *ᵥ a)
  rw [integral_add h1 (integrable_const q), integral_quad_add_noise, integral_const,
    probReal_univ, one_smul]
  ring

/-- Integrability of `s' ↦ s' ⬝ᵥ (P *ᵥ s') + q` under
`policyNextKernel (lqrMDP L) (lqrLinearPolicy K) s`. -/
theorem integrable_quad_policyNextKernel_lqrLinearPolicy (L : LQRModel ns na)
    (K : Matrix (Fin na) (Fin ns) ℝ) (P : Matrix (Fin ns) (Fin ns) ℝ) (q : ℝ) (s : Fin ns → ℝ) :
    Integrable (fun s' ↦ s' ⬝ᵥ (P *ᵥ s') + q)
      (policyNextKernel (lqrMDP L) (lqrLinearPolicy K) s) := by
  rw [lqrLinearPolicy_def, policyNextKernel_detPolicy]
  exact integrable_quad_lqrKernel L P q s (-(K *ᵥ s))

/-- Exact real-valued Bellman update of `s' ↦ s' ⬝ᵥ (P *ᵥ s') + q` under linear policy
`lqrLinearPolicy K`. -/
theorem bellmanOpReal_lqrLinearPolicy (L : LQRModel ns na) (K : Matrix (Fin na) (Fin ns) ℝ)
    (P : Matrix (Fin ns) (Fin ns) ℝ) (q : ℝ) (s : Fin ns → ℝ) :
    bellmanOpReal (lqrMDP L) (lqrLinearPolicy K) (fun s' ↦ s' ⬝ᵥ (P *ᵥ s') + q) s =
      s ⬝ᵥ ((L.Q + Kᵀ * L.R * K + L.γ • (L.A - L.B * K)ᵀ * P * (L.A - L.B * K)) *ᵥ s) +
        L.γ * (q + (lqrNoiseCov L * P).trace) := by
  rw [bellmanOpReal_def, policyCost_lqrLinearPolicy, lqrMDP_γ, lqrLinearPolicy_def,
    policyNextKernel_detPolicy, integral_quad_lqrKernel]
  have hAK : L.A *ᵥ s + L.B *ᵥ (-(K *ᵥ s)) = (L.A - L.B * K) *ᵥ s := by
    rw [Matrix.mulVec_neg, Matrix.sub_mulVec, Matrix.mulVec_mulVec, sub_eq_add_neg]
  have hconj : ((L.A - L.B * K) *ᵥ s) ⬝ᵥ (P *ᵥ ((L.A - L.B * K) *ᵥ s)) =
      s ⬝ᵥ (((L.A - L.B * K)ᵀ * P * (L.A - L.B * K)) *ᵥ s) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec s (L.A - L.B * K)ᵀ _, Matrix.vecMul_transpose]
  rw [hAK, hconj]
  simp only [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mul, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul]
  ring

/-- Extended-real Bellman update of `s' ↦ s' ⬝ᵥ (P *ᵥ s') + q` under `lqrLinearPolicy K`. -/
theorem bellmanOpEReal_lqrLinearPolicy (L : LQRModel ns na) (K : Matrix (Fin na) (Fin ns) ℝ)
    (P : Matrix (Fin ns) (Fin ns) ℝ) (q : ℝ) (s : Fin ns → ℝ) :
    bellmanOpEReal (lqrMDP L) (lqrLinearPolicy K) (fun s' ↦ s' ⬝ᵥ (P *ᵥ s') + q) s =
      (bellmanOpReal (lqrMDP L) (lqrLinearPolicy K)
        (fun s' ↦ s' ⬝ᵥ (P *ᵥ s') + q) s : EReal) := by
  refine bellmanOpEReal_eq_coe_real (lqrMDP L) (lqrLinearPolicy K) ?_
    (integrable_quad_policyNextKernel_lqrLinearPolicy L K P q s)
  rw [lqrLinearPolicy_apply]
  exact integrable_dirac (by simp)

/-- State-action Bellman update of `s' ↦ s' ⬝ᵥ (P *ᵥ s') + q` in `lqrMDP L`. -/
theorem bellmanActionEReal_lqrQuadFun (L : LQRModel ns na) (P : Matrix (Fin ns) (Fin ns) ℝ)
    (q : ℝ) (s : Fin ns → ℝ) (a : Fin na → ℝ) :
    bellmanActionEReal (lqrMDP L) (fun s' ↦ s' ⬝ᵥ (P *ᵥ s') + q) s a =
      ((s ⬝ᵥ (L.Q *ᵥ s) + a ⬝ᵥ (L.R *ᵥ a) +
        ((√L.γ • L.A) *ᵥ s + (√L.γ • L.B) *ᵥ a) ⬝ᵥ
          (P *ᵥ ((√L.γ • L.A) *ᵥ s + (√L.γ • L.B) *ᵥ a)) +
        L.γ * (q + (lqrNoiseCov L * P).trace) : ℝ) : EReal) := by
  rw [bellmanActionEReal_def, lqrMDP_cost, lqrMDP_γ,
    extIntegral_eq_coe_integral (integrable_quad_lqrKernel L P q s a), integral_quad_lqrKernel]
  rw [← EReal.coe_mul, ← EReal.coe_add]
  congr 1
  have hvec : (√L.γ • L.A) *ᵥ s + (√L.γ • L.B) *ᵥ a = √L.γ • (L.A *ᵥ s + L.B *ᵥ a) := by
    rw [Matrix.smul_mulVec, Matrix.smul_mulVec, smul_add]
  rw [hvec, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, L.sqrt_γ_mul_sqrt_γ]
  ring

/-- Bellman optimality operator applied to `s' ↦ s' ⬝ᵥ (P *ᵥ s') + q` evaluates to the discounted
Riccati update `s ⬝ᵥ (riccatiStep (√γ A) (√γ B) Q R P *ᵥ s) + γ (q + Tr(Σ_W P))`. -/
theorem bellmanOptOpEReal_lqrQuadFun (L : LQRModel ns na) {P : Matrix (Fin ns) (Fin ns) ℝ}
    (hP : P.PosSemidef) (q : ℝ) (s : Fin ns → ℝ) :
    bellmanOptOpEReal (lqrMDP L) (fun s' ↦ s' ⬝ᵥ (P *ᵥ s') + q) s =
      ((s ⬝ᵥ (Matrix.riccatiStep (√L.γ • L.A) (√L.γ • L.B) L.Q L.R P *ᵥ s) +
        L.γ * (q + (lqrNoiseCov L * P).trace) : ℝ) : EReal) := by
  rw [bellmanOptOpEReal_def]
  set rhs : ℝ :=
    s ⬝ᵥ (Matrix.riccatiStep (√L.γ • L.A) (√L.γ • L.B) L.Q L.R P *ᵥ s) +
      L.γ * (q + (lqrNoiseCov L * P).trace)
  refine le_antisymm ?_ ?_
  · refine (iInf_le _ (-(lqrGainMat L P *ᵥ s))).trans_eq ?_
    rw [bellmanActionEReal_lqrQuadFun,
      Matrix.lqr_step_completion_of_squares (√L.γ • L.A) (√L.γ • L.B) L.Q L.hR_pd hP s
        (-(lqrGainMat L P *ᵥ s))]
    rw [lqrGainMat_def, neg_add_cancel, Matrix.mulVec_zero, dotProduct_zero, add_zero]
  · refine le_iInf fun a ↦ ?_
    rw [bellmanActionEReal_lqrQuadFun,
      Matrix.lqr_step_completion_of_squares (√L.γ • L.A) (√L.γ • L.B) L.Q L.hR_pd hP s a,
      EReal.coe_le_coe_iff]
    have hS_psd := (Matrix.posDef_lqrControlHessian (√L.γ • L.B) L.hR_pd hP).posSemidef
    have hnn : 0 ≤ (a + Matrix.lqrGain (√L.γ • L.A) (√L.γ • L.B) L.R P *ᵥ s) ⬝ᵥ
        (Matrix.lqrControlHessian (√L.γ • L.B) L.R P *ᵥ
          (a + Matrix.lqrGain (√L.γ • L.A) (√L.γ • L.B) L.R P *ᵥ s)) := by
      simpa only [star_trivial] using hS_psd.dotProduct_mulVec_nonneg _
    dsimp only [rhs]
    linarith

/-- The linear feedback policy `lqrLinearPolicy (lqrGainMat L P)` is one-step greedy with respect
to `s' ↦ s' ⬝ᵥ (P *ᵥ s') + q` whenever `P.PosSemidef`. -/
theorem greedySet_lqrQuadFun (L : LQRModel ns na) {P : Matrix (Fin ns) (Fin ns) ℝ}
    (hP : P.PosSemidef) (q : ℝ) :
    lqrLinearPolicy (lqrGainMat L P) ∈ greedySet (lqrMDP L) (fun s' ↦ s' ⬝ᵥ (P *ᵥ s') + q) := by
  rw [mem_greedySet_iff]
  refine ⟨instIsMarkovKernelLqrLinearPolicy (lqrGainMat L P), fun s ↦ ?_⟩
  rw [bellmanOpEReal_lqrLinearPolicy, bellmanOpReal_lqrLinearPolicy,
    bellmanOptOpEReal_lqrQuadFun L hP]
  congr 1
  have hcomp : L.Q + (lqrGainMat L P)ᵀ * L.R * lqrGainMat L P +
      L.γ • (L.A - L.B * lqrGainMat L P)ᵀ * P * (L.A - L.B * lqrGainMat L P) =
      Matrix.riccatiStep (√L.γ • L.A) (√L.γ • L.B) L.Q L.R P := by
    rw [Matrix.riccatiStep_eq_joseph (√L.γ • L.A) (√L.γ • L.B) L.hQ_psd L.hR_pd hP, lqrGainMat_def]
    congr 1
    have h1 : √L.γ • L.A - (√L.γ • L.B) * Matrix.lqrGain (√L.γ • L.A) (√L.γ • L.B) L.R P =
        √L.γ • (L.A - L.B * Matrix.lqrGain (√L.γ • L.A) (√L.γ • L.B) L.R P) := by
      rw [Matrix.smul_mul, smul_sub]
    rw [h1]
    simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      L.sqrt_γ_mul_sqrt_γ]
  rw [hcomp]

end RiccatiAndBellman

/-! ### 4. Infinite-Horizon Value Evaluation and LQR Optimality -/

section InfiniteHorizonLQR

variable {ns na : ℕ}

private lemma continuous_quad_form {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (fun x : Fin n → ℝ ↦ x ⬝ᵥ (M *ᵥ x)) := by
  simp only [dotProduct, Matrix.mulVec]
  fun_prop

private lemma pathMeasure_map_eval {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : MDP S A) (π : Kernel S A) [IsMarkovKernel π] (s : S) (t : ℕ) :
    (pathMeasure M π s).map (fun ω ↦ ω t) =
      ((Kernel.id ×ₖ π) ∘ₖ ((policyNextKernel M π) ^ t)) s := by
  let e : Kernel S (S × A) := Kernel.id ×ₖ π
  have hinter : e ∘ₖ (policyNextKernel M π) = (stepKernel M π) ∘ₖ e := by
    rw [policyNextKernel_def, stepKernel_def, Kernel.comp_assoc]
  have hinter_pow := ProbabilityTheory.Kernel.comp_pow_eq_pow_comp_of_comp_eq hinter t
  rw [pathMeasure_def, Measure.markovChainLaw_map_eval, ← Kernel.comp_apply, hinter_pow]

private lemma pathMeasure_map_state {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : MDP S A) (π : Kernel S A) [IsMarkovKernel π] (s : S) (t : ℕ) :
    (pathMeasure M π s).map (fun ω ↦ (ω t).1) = ((policyNextKernel M π) ^ t) s := by
  have : IsMarkovKernel (policyNextKernel M π) := isMarkovKernel_policyNextKernel M π
  have : IsMarkovKernel ((policyNextKernel M π) ^ t) := inferInstance
  have hcomp : (fun ω : ℕ → S × A ↦ (ω t).1) = Prod.fst ∘ (fun ω ↦ ω t) := (rfl)
  rw [hcomp, ← Measure.map_map measurable_fst (measurable_pi_apply t), pathMeasure_map_eval]
  ext U hU
  rw [Measure.map_apply measurable_fst hU, Kernel.comp_apply,
    Measure.bind_apply (measurable_fst hU) (Kernel.measurable _).aemeasurable]
  have hpt : ∀ x : S,
      (Kernel.id ×ₖ π) x (Prod.fst ⁻¹' U) = U.indicator (fun _ ↦ (1 : ℝ≥0∞)) x := fun x ↦ by
    have hind : (Kernel.id ×ₖ π) x (Prod.fst ⁻¹' U) =
        ∫⁻ sa, (Prod.fst ⁻¹' U).indicator (fun _ ↦ (1 : ℝ≥0∞)) sa ∂((Kernel.id ×ₖ π) x) := by
      rw [lintegral_indicator (measurable_fst hU), setLIntegral_one]
    rw [hind, Kernel.lintegral_id_prod (measurable_const.indicator (measurable_fst hU)) π x]
    by_cases hx : x ∈ U <;> simp [hx]
  rw [lintegral_congr hpt, lintegral_indicator hU, setLIntegral_one]

private lemma lintegral_pathMeasure_state {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : MDP S A) (π : Kernel S A) [IsMarkovKernel π] (s : S) (t : ℕ)
    {f : S → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f (ω t).1 ∂(pathMeasure M π s) =
      ∫⁻ x, f x ∂(((policyNextKernel M π) ^ t) s) := by
  have hm : Measurable fun ω : ℕ → S × A ↦ (ω t).1 :=
    measurable_fst.comp (measurable_pi_apply t)
  rw [← pathMeasure_map_state M π s t, lintegral_map hf hm]

private def lqrCostTerm (L : LQRModel ns na) (π : Kernel (Fin ns → ℝ) (Fin na → ℝ))
    [IsMarkovKernel π] (s : Fin ns → ℝ) (t : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (L.γ ^ t) *
    ∫⁻ ω, ENNReal.ofReal ((lqrMDP L).cost (ω t)) ∂(pathMeasure (lqrMDP L) π s)

private def lqrQuadTerm (L : LQRModel ns na) (π : Kernel (Fin ns → ℝ) (Fin na → ℝ))
    [IsMarkovKernel π] (s : Fin ns → ℝ) (P : Matrix (Fin ns) (Fin ns) ℝ) (q : ℝ) (t : ℕ) :
    ℝ≥0∞ :=
  ENNReal.ofReal (L.γ ^ t) *
    ∫⁻ ω, ENNReal.ofReal ((ω t).1 ⬝ᵥ (P *ᵥ (ω t).1) + q) ∂(pathMeasure (lqrMDP L) π s)

private lemma lqrQuadTerm_zero (L : LQRModel ns na) (P : Matrix (Fin ns) (Fin ns) ℝ) (q : ℝ)
    (π : Kernel (Fin ns → ℝ) (Fin na → ℝ)) [IsMarkovKernel π] (s : Fin ns → ℝ) :
    lqrQuadTerm L π s P q 0 = ENNReal.ofReal (s ⬝ᵥ (P *ᵥ s) + q) := by
  have hmV : Measurable fun x : Fin ns → ℝ ↦ ENNReal.ofReal (x ⬝ᵥ (P *ᵥ x) + q) :=
    ENNReal.measurable_ofReal.comp ((continuous_quad_form P).measurable.add measurable_const)
  rw [lqrQuadTerm, pow_zero, ENNReal.ofReal_one, one_mul, lintegral_pathMeasure_state _ π s 0 hmV,
    pow_zero, Kernel.one_def, Kernel.id_apply, lintegral_dirac' _ hmV]

private lemma lqrCostTerm_add_lqrQuadTerm_succ (L : LQRModel ns na)
    (π : Kernel (Fin ns → ℝ) (Fin na → ℝ)) [IsMarkovKernel π] (s : Fin ns → ℝ)
    (P : Matrix (Fin ns) (Fin ns) ℝ) (q : ℝ) (t : ℕ) :
    lqrCostTerm L π s t + lqrQuadTerm L π s P q (t + 1) =
      ENNReal.ofReal (L.γ ^ t) *
        ∫⁻ x, ∫⁻ a, (ENNReal.ofReal ((lqrMDP L).cost (x, a)) + ENNReal.ofReal L.γ *
          ∫⁻ x', ENNReal.ofReal (x' ⬝ᵥ (P *ᵥ x') + q) ∂((lqrMDP L).kernel (x, a)))
          ∂(π x) ∂(((policyNextKernel (lqrMDP L) π) ^ t) s) := by
  have : IsMarkovKernel (policyNextKernel (lqrMDP L) π) :=
    isMarkovKernel_policyNextKernel (lqrMDP L) π
  have : IsMarkovKernel ((policyNextKernel (lqrMDP L) π) ^ t) := inferInstance
  have : IsMarkovKernel ((policyNextKernel (lqrMDP L) π) ^ (t + 1)) := inferInstance
  have hm_cost : Measurable fun sa : (Fin ns → ℝ) × (Fin na → ℝ) ↦
      ENNReal.ofReal ((lqrMDP L).cost sa) :=
    ENNReal.measurable_ofReal.comp (lqrMDP L).measurable_cost
  have hmV : Measurable fun x : Fin ns → ℝ ↦ ENNReal.ofReal (x ⬝ᵥ (P *ᵥ x) + q) :=
    ENNReal.measurable_ofReal.comp ((continuous_quad_form P).measurable.add measurable_const)
  have hcost : ∫⁻ ω, ENNReal.ofReal ((lqrMDP L).cost (ω t)) ∂(pathMeasure (lqrMDP L) π s) =
      ∫⁻ x, ∫⁻ a, ENNReal.ofReal ((lqrMDP L).cost (x, a)) ∂(π x)
        ∂(((policyNextKernel (lqrMDP L) π) ^ t) s) := by
    rw [← lintegral_map hm_cost (measurable_pi_apply t), pathMeasure_map_eval,
      Kernel.lintegral_comp _ _ _ hm_cost]
    exact lintegral_congr fun x ↦ Kernel.lintegral_id_prod hm_cost π x
  have hpow : (policyNextKernel (lqrMDP L) π) ^ (t + 1) =
      (policyNextKernel (lqrMDP L) π) ∘ₖ ((policyNextKernel (lqrMDP L) π) ^ t) := by
    rw [add_comm t 1, pow_add, pow_one]; exact (rfl)
  have hquad : ∫⁻ ω, ENNReal.ofReal ((ω (t + 1)).1 ⬝ᵥ (P *ᵥ (ω (t + 1)).1) + q)
        ∂(pathMeasure (lqrMDP L) π s) =
      ∫⁻ x, ∫⁻ a, ∫⁻ x', ENNReal.ofReal (x' ⬝ᵥ (P *ᵥ x') + q) ∂((lqrMDP L).kernel (x, a))
        ∂(π x) ∂(((policyNextKernel (lqrMDP L) π) ^ t) s) := by
    rw [lintegral_pathMeasure_state _ π s (t + 1) hmV, hpow, Kernel.lintegral_comp _ _ _ hmV]
    exact lintegral_congr fun x ↦ lintegral_policyNextKernel (lqrMDP L) π hmV x
  rw [lqrCostTerm, lqrQuadTerm, hcost, hquad, pow_succ,
    ENNReal.ofReal_mul (pow_nonneg L.γ_nonneg t), mul_assoc, ← mul_add]
  congr 1
  have hm_cx : ∀ x : Fin ns → ℝ, Measurable fun a ↦ ENNReal.ofReal ((lqrMDP L).cost (x, a)) :=
    fun _ ↦ hm_cost.comp measurable_prodMk_left
  have hm_kx : ∀ x : Fin ns → ℝ, Measurable fun a ↦
      ∫⁻ x', ENNReal.ofReal (x' ⬝ᵥ (P *ᵥ x') + q) ∂((lqrMDP L).kernel (x, a)) :=
    fun _ ↦ hmV.lintegral_kernel.comp measurable_prodMk_left
  have hm_inner : Measurable fun x : Fin ns → ℝ ↦
      ∫⁻ a, ∫⁻ x', ENNReal.ofReal (x' ⬝ᵥ (P *ᵥ x') + q) ∂((lqrMDP L).kernel (x, a)) ∂(π x) :=
    (hmV.lintegral_kernel (κ := (lqrMDP L).kernel)).lintegral_kernel_prod_right'
  have hm_cost_inner : Measurable fun x : Fin ns → ℝ ↦
      ∫⁻ a, ENNReal.ofReal ((lqrMDP L).cost (x, a)) ∂(π x) :=
    hm_cost.lintegral_kernel_prod_right'
  rw [← lintegral_const_mul _ hm_inner, ← lintegral_add_left hm_cost_inner]
  refine lintegral_congr fun x ↦ ?_
  rw [← lintegral_const_mul _ (hm_kx x), ← lintegral_add_left (hm_cx x)]

private lemma lqr_oneStep_ennreal_le (L : LQRModel ns na) {P : Matrix (Fin ns) (Fin ns) ℝ}
    (hP : P.PosSemidef) {q : ℝ} (hq : 0 ≤ q) (π : Kernel (Fin ns → ℝ) (Fin na → ℝ))
    [IsMarkovKernel π] (s : Fin ns → ℝ) (t : ℕ) :
    lqrQuadTerm L π s (Matrix.riccatiStep (√L.γ • L.A) (√L.γ • L.B) L.Q L.R P)
        (L.γ * (q + (lqrNoiseCov L * P).trace)) t ≤
      lqrCostTerm L π s t + lqrQuadTerm L π s P q (t + 1) := by
  set P' := Matrix.riccatiStep (√L.γ • L.A) (√L.γ • L.B) L.Q L.R P
  set q' := L.γ * (q + (lqrNoiseCov L * P).trace)
  have : IsMarkovKernel (policyNextKernel (lqrMDP L) π) :=
    isMarkovKernel_policyNextKernel (lqrMDP L) π
  have : IsMarkovKernel ((policyNextKernel (lqrMDP L) π) ^ t) := inferInstance
  have hmV' : Measurable fun x : Fin ns → ℝ ↦ ENNReal.ofReal (x ⬝ᵥ (P' *ᵥ x) + q') :=
    ENNReal.measurable_ofReal.comp ((continuous_quad_form P').measurable.add measurable_const)
  have hLHS : lqrQuadTerm L π s P' q' t =
      ENNReal.ofReal (L.γ ^ t) * ∫⁻ x, ∫⁻ _ : Fin na → ℝ,
        ENNReal.ofReal (x ⬝ᵥ (P' *ᵥ x) + q') ∂(π x) ∂(((policyNextKernel (lqrMDP L) π) ^ t) s) := by
    rw [lqrQuadTerm, lintegral_pathMeasure_state _ π s t hmV']
    exact congrArg _ (lintegral_congr fun x ↦ by simp [lintegral_const, measure_univ])
  have hpt : ∀ x a, ENNReal.ofReal (x ⬝ᵥ (P' *ᵥ x) + q') ≤
      ENNReal.ofReal ((lqrMDP L).cost (x, a)) + ENNReal.ofReal L.γ *
        ∫⁻ x', ENNReal.ofReal (x' ⬝ᵥ (P *ᵥ x') + q) ∂((lqrMDP L).kernel (x, a)) := fun x a ↦ by
    have hV_nn : ∀ x' : Fin ns → ℝ, 0 ≤ x' ⬝ᵥ (P *ᵥ x') + q := fun x' ↦
      add_nonneg (by simpa only [star_trivial] using hP.dotProduct_mulVec_nonneg x') hq
    have hint : ∫⁻ x', ENNReal.ofReal (x' ⬝ᵥ (P *ᵥ x') + q) ∂((lqrMDP L).kernel (x, a)) =
        ENNReal.ofReal (∫ x', (x' ⬝ᵥ (P *ᵥ x') + q) ∂((lqrMDP L).kernel (x, a))) :=
      (ofReal_integral_eq_lintegral_ofReal (integrable_quad_lqrKernel L P q x a)
        (ae_of_all _ hV_nn)).symm
    rw [hint, ← ENNReal.ofReal_mul L.γ_nonneg,
      ← ENNReal.ofReal_add ((lqrMDP L).cMin_le (x, a))
        (mul_nonneg L.γ_nonneg (integral_nonneg hV_nn))]
    refine ENNReal.ofReal_le_ofReal ?_
    have hbell : bellmanOptOpEReal (lqrMDP L) (fun x' ↦ x' ⬝ᵥ (P *ᵥ x') + q) x ≤
        bellmanActionEReal (lqrMDP L) (fun x' ↦ x' ⬝ᵥ (P *ᵥ x') + q) x a := by
      rw [bellmanOptOpEReal_def]; exact iInf_le _ a
    rw [bellmanOptOpEReal_lqrQuadFun L hP q x, bellmanActionEReal_def, lqrMDP_γ,
      extIntegral_eq_coe_integral (integrable_quad_lqrKernel L P q x a), ← EReal.coe_mul,
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hbell
    exact hbell
  rw [hLHS, lqrCostTerm_add_lqrQuadTerm_succ]
  exact mul_le_mul_of_nonneg_left (lintegral_mono fun x ↦ lintegral_mono fun a ↦ hpt x a) zero_le

private lemma lqr_finite_horizon_tele (L : LQRModel ns na)
    (π : Kernel (Fin ns → ℝ) (Fin na → ℝ)) [IsMarkovKernel π] (s : Fin ns → ℝ)
    (P : ℕ → Matrix (Fin ns) (Fin ns) ℝ) (q : ℕ → ℝ)
    (hP : ∀ k, (P k).PosSemidef) (hq : ∀ k, 0 ≤ q k)
    (hP_step : ∀ k, Matrix.riccatiStep (√L.γ • L.A) (√L.γ • L.B) L.Q L.R (P k) = P (k + 1))
    (hq_step : ∀ k, L.γ * (q k + (lqrNoiseCov L * P k).trace) = q (k + 1)) (N : ℕ) :
    lqrQuadTerm L π s (P N) (q N) 0 ≤
      (∑ t ∈ Finset.range N, lqrCostTerm L π s t) + lqrQuadTerm L π s (P 0) (q 0) N := by
  let A : ℕ → ℝ≥0∞ := fun t ↦ lqrQuadTerm L π s (P (N - t)) (q (N - t)) t
  have hstep : ∀ t < N, A t ≤ lqrCostTerm L π s t + A (t + 1) := fun t ht ↦ by
    have hsub : N - t = (N - 1 - t) + 1 := by omega
    have hN1 : N - 1 - t = N - (t + 1) := by omega
    have h1 := lqr_oneStep_ennreal_le L (hP (N - 1 - t)) (hq (N - 1 - t)) π s t
    rw [hP_step (N - 1 - t), hq_step (N - 1 - t), ← hsub, hN1] at h1
    exact h1
  have htele : ∀ m ≤ N, A (N - m) ≤ (∑ j ∈ Finset.Ico (N - m) N, lqrCostTerm L π s j) + A N := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hlt : N - (m + 1) < N := by omega
      have hsucc : N - (m + 1) + 1 = N - m := by omega
      calc A (N - (m + 1)) ≤ lqrCostTerm L π s (N - (m + 1)) + A (N - m) := by
            simpa only [hsucc] using hstep (N - (m + 1)) hlt
        _ ≤ lqrCostTerm L π s (N - (m + 1)) +
              ((∑ j ∈ Finset.Ico (N - m) N, lqrCostTerm L π s j) + A N) :=
            add_le_add le_rfl (ih (Nat.le_of_succ_le hm))
        _ = (∑ j ∈ Finset.Ico (N - (m + 1)) N, lqrCostTerm L π s j) + A N := by
            rw [Finset.sum_eq_sum_Ico_succ_bot hlt, hsucc, add_assoc]
  simpa only [A, Nat.sub_zero, Nat.sub_self, Nat.Ico_zero_eq_range] using htele N le_rfl

private lemma lqr_oneStep_ennreal_eq_of_dare (L : LQRModel ns na) {P : Matrix (Fin ns) (Fin ns) ℝ}
    (hP_psd : P.PosSemidef)
    (hdare : Matrix.riccatiStep (√L.γ • L.A) (√L.γ • L.B) L.Q L.R P = P)
    (s : Fin ns → ℝ) (t : ℕ) :
    let K := lqrGainMat L P
    let q := L.γ * (lqrNoiseCov L * P).trace / (1 - L.γ)
    let π := lqrLinearPolicy K
    lqrQuadTerm L π s P q t = lqrCostTerm L π s t + lqrQuadTerm L π s P q (t + 1) := by
  intro K q π
  have : IsMarkovKernel π := instIsMarkovKernelLqrLinearPolicy K
  have : IsMarkovKernel (policyNextKernel (lqrMDP L) π) :=
    isMarkovKernel_policyNextKernel (lqrMDP L) π
  have : IsMarkovKernel ((policyNextKernel (lqrMDP L) π) ^ t) := inferInstance
  have hq_nn : 0 ≤ q := div_nonneg (mul_nonneg L.γ_nonneg (trace_lqrNoiseCov_mul_nonneg L hP_psd))
    L.one_sub_γ_pos.le
  have hq_eq : L.γ * (q + (lqrNoiseCov L * P).trace) = q := by
    dsimp [q]; field_simp [L.one_sub_γ_pos.ne']; ring
  have hgreedy := (mem_greedySet_iff.mp (greedySet_lqrQuadFun L hP_psd q)).2
  have hmV : Measurable fun x : Fin ns → ℝ ↦ ENNReal.ofReal (x ⬝ᵥ (P *ᵥ x) + q) :=
    ENNReal.measurable_ofReal.comp ((continuous_quad_form P).measurable.add measurable_const)
  have hm_int : ∀ x : Fin ns → ℝ, Measurable fun a ↦
      ENNReal.ofReal ((lqrMDP L).cost (x, a)) + ENNReal.ofReal L.γ *
        ∫⁻ x', ENNReal.ofReal (x' ⬝ᵥ (P *ᵥ x') + q) ∂((lqrMDP L).kernel (x, a)) := fun _ ↦
    (ENNReal.measurable_ofReal.comp
      ((lqrMDP L).measurable_cost.comp measurable_prodMk_left)).add
      ((hmV.lintegral_kernel.comp measurable_prodMk_left).const_mul _)
  have hpt : ∀ x : Fin ns → ℝ, ENNReal.ofReal (x ⬝ᵥ (P *ᵥ x) + q) =
      ENNReal.ofReal ((lqrMDP L).cost (x, -(K *ᵥ x))) + ENNReal.ofReal L.γ *
        ∫⁻ x', ENNReal.ofReal (x' ⬝ᵥ (P *ᵥ x') + q) ∂((lqrMDP L).kernel (x, -(K *ᵥ x))) :=
    fun x ↦ by
      have hV_nn : ∀ x' : Fin ns → ℝ, 0 ≤ x' ⬝ᵥ (P *ᵥ x') + q := fun x' ↦
        add_nonneg (by simpa only [star_trivial] using hP_psd.dotProduct_mulVec_nonneg x') hq_nn
      have hkern : (lqrMDP L).kernel (x, -(K *ᵥ x)) = policyNextKernel (lqrMDP L) π x := by
        dsimp [π]; rw [lqrLinearPolicy_def, policyNextKernel_detPolicy]
      have hv_eq : ∫⁻ x', ENNReal.ofReal (x' ⬝ᵥ (P *ᵥ x') + q)
            ∂((lqrMDP L).kernel (x, -(K *ᵥ x))) =
          ENNReal.ofReal (∫ x', (x' ⬝ᵥ (P *ᵥ x') + q) ∂(policyNextKernel (lqrMDP L) π x)) := by
        rw [hkern]
        exact (ofReal_integral_eq_lintegral_ofReal
          (integrable_quad_policyNextKernel_lqrLinearPolicy L K P q x) (ae_of_all _ hV_nn)).symm
      have hc_eq : (lqrMDP L).cost (x, -(K *ᵥ x)) = policyCost (lqrMDP L) π x := by
        dsimp [π]; rw [lqrLinearPolicy_def, policyCost_detPolicy]
      have hc_nn : 0 ≤ policyCost (lqrMDP L) π x := by
        rw [← hc_eq]; exact (lqrMDP L).cMin_le _
      rw [hv_eq, hc_eq, ← ENNReal.ofReal_mul L.γ_nonneg,
        ← ENNReal.ofReal_add hc_nn (mul_nonneg L.γ_nonneg (integral_nonneg hV_nn))]
      congr 1
      have hbell := hgreedy x
      rw [bellmanOpEReal_lqrLinearPolicy, bellmanOptOpEReal_lqrQuadFun L hP_psd q x, hdare, hq_eq,
        EReal.coe_eq_coe_iff] at hbell
      exact hbell.symm.trans (bellmanOpReal_def _ _ _ _)
  rw [lqrCostTerm_add_lqrQuadTerm_succ, lqrQuadTerm, lintegral_pathMeasure_state _ π s t hmV]
  refine congrArg _ (lintegral_congr fun x ↦ ?_)
  symm
  dsimp [π]
  rw [lqrLinearPolicy_apply, lintegral_dirac' _ (hm_int x)]
  exact (hpt x).symm

private lemma integrable_and_weighted_quad_pow_lqrLinearPolicy (L : LQRModel ns na)
    (K : Matrix (Fin na) (Fin ns) ℝ) (s : Fin ns → ℝ) (t : ℕ) :
    let As := √L.γ • (L.A - L.B * K)
    let μ := ((policyNextKernel (lqrMDP L) (lqrLinearPolicy K)) ^ t) s
    Integrable (fun x ↦ x ⬝ᵥ x) μ ∧
      ∀ M : Matrix (Fin ns) (Fin ns) ℝ,
        Integrable (fun x ↦ x ⬝ᵥ (M *ᵥ x)) μ ∧
          L.γ ^ t * ∫ x, x ⬝ᵥ (M *ᵥ x) ∂μ =
            s ⬝ᵥ (((Asᵀ ^ t) * M * (As ^ t)) *ᵥ s) +
              ∑ j ∈ Finset.range t,
                L.γ ^ (t - j) * (lqrNoiseCov L * ((Asᵀ ^ j) * M * (As ^ j))).trace := by
  intro As
  have : IsMarkovKernel (lqrLinearPolicy K) := instIsMarkovKernelLqrLinearPolicy K
  have : IsMarkovKernel (policyNextKernel (lqrMDP L) (lqrLinearPolicy K)) :=
    isMarkovKernel_policyNextKernel (lqrMDP L) (lqrLinearPolicy K)
  have hint_of_sq : ∀ {ν : Measure (Fin ns → ℝ)}, Integrable (fun x ↦ x ⬝ᵥ x) ν →
      ∀ M : Matrix (Fin ns) (Fin ns) ℝ, Integrable (fun x ↦ x ⬝ᵥ (M *ᵥ x)) ν := fun hsq M ↦
    (hsq.const_mul (Matrix.spectralNorm M)).mono'
      (continuous_quad_form M).measurable.aestronglyMeasurable (ae_of_all _ fun x ↦ by
        simpa only [Real.norm_eq_abs] using abs_dotProduct_mulVec_le_spectralNorm M x)
  have hAK : ∀ y : Fin ns → ℝ, L.A *ᵥ y + L.B *ᵥ (-(K *ᵥ y)) = (L.A - L.B * K) *ᵥ y := fun y ↦ by
    rw [Matrix.mulVec_neg, Matrix.sub_mulVec, Matrix.mulVec_mulVec, sub_eq_add_neg]
  induction t with
  | zero =>
    have hμ0 : ((policyNextKernel (lqrMDP L) (lqrLinearPolicy K)) ^ 0) s = Measure.dirac s := by
      rw [pow_zero, Kernel.one_def, Kernel.id_apply]
    have hsq0 : Integrable (fun x : Fin ns → ℝ ↦ x ⬝ᵥ x) (Measure.dirac s) :=
      integrable_dirac' (by simpa only [Matrix.one_mulVec] using
        (continuous_quad_form (1 : Matrix (Fin ns) (Fin ns) ℝ)).stronglyMeasurable) eNorm_lt_top
    refine ⟨hμ0 ▸ hsq0, fun M ↦ ⟨hint_of_sq (hμ0 ▸ hsq0) M, ?_⟩⟩
    rw [hμ0, integral_dirac' _ s (continuous_quad_form M).stronglyMeasurable]; simp
  | succ t ih =>
    rcases ih with ⟨hsq_t, ihM⟩
    have hpow : (policyNextKernel (lqrMDP L) (lqrLinearPolicy K)) ^ (t + 1) =
        (policyNextKernel (lqrMDP L) (lqrLinearPolicy K)) ∘ₖ
          ((policyNextKernel (lqrMDP L) (lqrLinearPolicy K)) ^ t) := by
      rw [add_comm t 1, pow_add, pow_one]; exact (rfl)
    have : IsMarkovKernel ((policyNextKernel (lqrMDP L) (lqrLinearPolicy K)) ^ t) := inferInstance
    have hm_sq : Measurable fun x : Fin ns → ℝ ↦ x ⬝ᵥ x := by
      simpa only [Matrix.one_mulVec] using
        (continuous_quad_form (1 : Matrix (Fin ns) (Fin ns) ℝ)).measurable
    have hsq_succ : Integrable (fun x ↦ x ⬝ᵥ x)
        (((policyNextKernel (lqrMDP L) (lqrLinearPolicy K)) ^ (t + 1)) s) := by
      rw [hpow]
      refine (ProbabilityTheory.integrable_comp_iff hm_sq.aestronglyMeasurable).mpr ⟨?_, ?_⟩
      · exact Eventually.of_forall fun y ↦ by
          simpa only [Matrix.one_mulVec, add_zero] using
            integrable_quad_policyNextKernel_lqrLinearPolicy L K 1 0 y
      · have hnorm_eq : (fun y : Fin ns → ℝ ↦
            ∫ x, ‖x ⬝ᵥ x‖ ∂(policyNextKernel (lqrMDP L) (lqrLinearPolicy K) y)) =
            fun y ↦ ((L.A - L.B * K) *ᵥ y) ⬝ᵥ ((L.A - L.B * K) *ᵥ y) +
              (lqrNoiseCov L).trace := by
          ext y
          have hnn : (fun x : Fin ns → ℝ ↦ ‖x ⬝ᵥ x‖) =
              fun x ↦ x ⬝ᵥ ((1 : Matrix _ _ ℝ) *ᵥ x) + 0 := by
            ext x
            rw [Real.norm_of_nonneg
                (by simpa only [star_trivial] using dotProduct_self_star_nonneg x),
              Matrix.one_mulVec, add_zero]
          rw [hnn, lqrLinearPolicy_def, policyNextKernel_detPolicy, integral_quad_lqrKernel,
            hAK y, Matrix.one_mulVec, add_zero, Matrix.mul_one]
        have haesm : AEStronglyMeasurable
            (fun y ↦ ((L.A - L.B * K) *ᵥ y) ⬝ᵥ ((L.A - L.B * K) *ᵥ y) +
              (lqrNoiseCov L).trace)
            (((policyNextKernel (lqrMDP L) (lqrLinearPolicy K)) ^ t) s) :=
          ((continuous_quad_form ((L.A - L.B * K)ᵀ * (L.A - L.B * K))).measurable.add
            (measurable_const (a := (lqrNoiseCov L).trace))).aestronglyMeasurable.congr
            (ae_of_all _ fun y ↦ by
              dsimp; congr 1
              rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose])
        rw [hnorm_eq]
        refine ((hsq_t.const_mul (Matrix.spectralNorm (L.A - L.B * K) ^ 2)).add
          (integrable_const (lqrNoiseCov L).trace)).mono' haesm (ae_of_all _ fun y ↦ ?_)
        have hdot_nn : 0 ≤ ((L.A - L.B * K) *ᵥ y) ⬝ᵥ ((L.A - L.B * K) *ᵥ y) :=
          Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
        have htr_nn : 0 ≤ (lqrNoiseCov L).trace := trace_lqrNoiseCov_nonneg L
        dsimp only [Pi.add_apply]
        rw [Real.norm_of_nonneg (add_nonneg hdot_nn htr_nn)]
        exact add_le_add (mulVec_dotProduct_mulVec_le_spectralNorm_sq _ y) le_rfl
    refine ⟨hsq_succ, fun M ↦ ?_⟩
    have hM_succ := hint_of_sq hsq_succ M
    refine ⟨hM_succ, ?_⟩
    rw [hpow] at hM_succ ⊢
    rw [ProbabilityTheory.Kernel.integral_comp hM_succ]
    have hinner : (fun y : Fin ns → ℝ ↦
        ∫ x, x ⬝ᵥ (M *ᵥ x) ∂(policyNextKernel (lqrMDP L) (lqrLinearPolicy K) y)) =
        fun y ↦ y ⬝ᵥ (((L.A - L.B * K)ᵀ * M * (L.A - L.B * K)) *ᵥ y) +
          (lqrNoiseCov L * M).trace := by
      ext y
      have h0 : (fun x : Fin ns → ℝ ↦ x ⬝ᵥ (M *ᵥ x)) = fun x ↦ x ⬝ᵥ (M *ᵥ x) + 0 := by
        ext x; ring
      rw [h0, lqrLinearPolicy_def, policyNextKernel_detPolicy, integral_quad_lqrKernel, hAK y,
        Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec y (L.A - L.B * K)ᵀ _, Matrix.vecMul_transpose]
      ring
    rw [hinner, integral_add (hint_of_sq hsq_t _) (integrable_const _), integral_const,
      probReal_univ, one_smul, mul_add, pow_succ, mul_assoc (L.γ ^ t) L.γ, ← integral_const_mul]
    have hsmul_quad : (fun y : Fin ns → ℝ ↦
        L.γ * (y ⬝ᵥ (((L.A - L.B * K)ᵀ * M * (L.A - L.B * K)) *ᵥ y))) =
        fun y ↦ y ⬝ᵥ ((Asᵀ * M * As) *ᵥ y) := by
      ext y
      have hAs : Asᵀ * M * As = L.γ • ((L.A - L.B * K)ᵀ * M * (L.A - L.B * K)) := by
        dsimp [As]; simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, L.sqrt_γ_mul_sqrt_γ]
      rw [hAs, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [hsmul_quad, (ihM (Asᵀ * M * As)).2]
    have hpow_conj : ∀ j : ℕ,
        (Asᵀ ^ j) * (Asᵀ * M * As) * (As ^ j) = (Asᵀ ^ (j + 1)) * M * (As ^ (j + 1)) := fun j ↦ by
      calc (Asᵀ ^ j) * (Asᵀ * M * As) * (As ^ j)
          = ((Asᵀ ^ j) * Asᵀ) * M * (As * (As ^ j)) := by simp only [Matrix.mul_assoc]
        _ = (Asᵀ ^ (j + 1)) * M * (As ^ (j + 1)) := by rw [← pow_succ, ← pow_succ']
    rw [hpow_conj t]
    have hsum : (∑ j ∈ Finset.range t,
          L.γ ^ (t - j) * (lqrNoiseCov L * ((Asᵀ ^ j) * (Asᵀ * M * As) * (As ^ j))).trace) +
        L.γ ^ t * L.γ * (lqrNoiseCov L * M).trace =
        ∑ j ∈ Finset.range (t + 1),
          L.γ ^ (t + 1 - j) * (lqrNoiseCov L * ((Asᵀ ^ j) * M * (As ^ j))).trace := by
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, pow_zero, Matrix.one_mul, Matrix.mul_one, ← pow_succ]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hpow_conj j, Nat.succ_sub_succ_eq_sub t j]
    linarith [hsum]

private lemma tendsto_geom_conv_zero {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {a : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun t ↦ ∑ j ∈ Finset.range t, γ ^ (t - j) * a j) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp ha) (ε * (1 - γ) / 2) (by positivity)
  let M : ℝ := ∑ j ∈ Finset.range K, |a j|
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun j _ ↦ abs_nonneg _
  have hpow : Tendsto (fun m : ℕ ↦ γ ^ m * M) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ0 hγ1).mul_const M
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hpow) (ε / 2) (half_pos hε)
  refine ⟨K + N₀, fun t ht ↦ ?_⟩
  rw [Real.dist_eq, sub_zero,
    ← Finset.sum_range_add_sum_Ico _ (le_trans (Nat.le_add_right K N₀) ht)]
  have hhead : |∑ j ∈ Finset.range K, γ ^ (t - j) * a j| < ε / 2 := by
    have h1 : |∑ j ∈ Finset.range K, γ ^ (t - j) * a j| ≤ γ ^ (t - K) * M := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rw [abs_mul, abs_of_nonneg (pow_nonneg hγ0 _)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hγ0 hγ1.le
        (by have := (Finset.mem_range.mp hj).le; omega)) (abs_nonneg _)
    have h2 := hN₀ (t - K) (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hγ0 _) hM_nn)] at h2
    exact h1.trans_lt h2
  have hgeom : ∑ j ∈ Finset.Ico K t, γ ^ (t - j) ≤ (1 - γ)⁻¹ := by
    rw [Finset.sum_Ico_eq_sum_range]
    calc ∑ m ∈ Finset.range (t - K), γ ^ (t - (K + m))
        ≤ ∑ m ∈ Finset.range (t - K), γ ^ (t - K - 1 - m) := Finset.sum_le_sum fun m hm ↦
          pow_le_pow_of_le_one hγ0 hγ1.le (by have := Finset.mem_range.mp hm; omega)
      _ = ∑ m ∈ Finset.range (t - K), γ ^ m := Finset.sum_range_reflect (fun m ↦ γ ^ m) (t - K)
      _ ≤ ∑' m : ℕ, γ ^ m := (summable_geometric_of_lt_one hγ0 hγ1).sum_le_tsum _
          fun m _ ↦ pow_nonneg hγ0 m
      _ = (1 - γ)⁻¹ := tsum_geometric_of_lt_one hγ0 hγ1
  have htail : |∑ j ∈ Finset.Ico K t, γ ^ (t - j) * a j| ≤ ε / 2 := by
    calc |∑ j ∈ Finset.Ico K t, γ ^ (t - j) * a j|
        ≤ ∑ j ∈ Finset.Ico K t, γ ^ (t - j) * |a j| := (Finset.abs_sum_le_sum_abs _ _).trans_eq
          (Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, abs_of_nonneg (pow_nonneg hγ0 _)])
      _ ≤ (∑ j ∈ Finset.Ico K t, γ ^ (t - j)) * (ε * (1 - γ) / 2) := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left ?_ (pow_nonneg hγ0 _)
          have h1 := hK j (Finset.mem_Ico.mp hj).1
          rw [Real.dist_eq, sub_zero] at h1; exact h1.le
      _ ≤ (1 - γ)⁻¹ * (ε * (1 - γ) / 2) := mul_le_mul_of_nonneg_right hgeom (by positivity)
      _ = ε / 2 := by field_simp [h1γ.ne']
  exact (abs_add_le _ _).trans_lt ((add_lt_add_of_lt_of_le hhead htail).trans_eq (add_halves ε))

private lemma tendsto_matrix_conj_zero {n : ℕ} {As : Matrix (Fin n) (Fin n) ℝ}
    (hAs : As.IsSchurStable) (P : Matrix (Fin n) (Fin n) ℝ) :
    Tendsto (fun t : ℕ ↦ Asᵀ ^ t * P * As ^ t) atTop (𝓝 0) := by
  have hAs_lim := Matrix.isSchurStable_iff.mp hAs
  have hAsT_lim := Matrix.isSchurStable_iff.mp hAs.transpose
  have hc : Continuous fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦
      p.1 * P * p.2 := (continuous_fst.matrix_mul continuous_const).matrix_mul continuous_snd
  have h0 : ((0 : Matrix (Fin n) (Fin n) ℝ) * P * 0) = 0 := by simp
  have hres := (hc.tendsto (0, 0)).comp (hAsT_lim.prodMk_nhds hAs_lim)
  rw [h0] at hres; exact hres

private lemma lqr_valueFn_eq_of_tsum (L : LQRModel ns na)
    (π : Kernel (Fin ns → ℝ) (Fin na → ℝ)) [IsMarkovKernel π] (s : Fin ns → ℝ) (v : ℝ)
    (hv : 0 ≤ v) (htsum : (∑' t : ℕ, lqrCostTerm L π s t) = ENNReal.ofReal v) :
    valueFn (lqrMDP L) π s = (v : EReal) := by
  rw [valueFn_def, lqrMDP_cMinDiv, EReal.coe_zero, zero_add]
  have hC : (∑' t : ℕ, ENNReal.ofReal ((lqrMDP L).γ ^ t) *
      ∫⁻ ω, ENNReal.ofReal ((lqrMDP L).cost (ω t) - (lqrMDP L).cMin)
        ∂(pathMeasure (lqrMDP L) π s)) = ENNReal.ofReal v := by
    simpa only [lqrCostTerm, lqrMDP_γ, lqrMDP_cMin, sub_zero] using htsum
  rw [hC, EReal.coe_ennreal_ofReal, max_eq_left hv]

private lemma lqr_valueFn_ge_of_tsum (L : LQRModel ns na)
    (π : Kernel (Fin ns → ℝ) (Fin na → ℝ)) [IsMarkovKernel π] (s : Fin ns → ℝ) (v : ℝ)
    (hv : 0 ≤ v) (htsum : ENNReal.ofReal v ≤ ∑' t : ℕ, lqrCostTerm L π s t) :
    (v : EReal) ≤ valueFn (lqrMDP L) π s := by
  rw [valueFn_def, lqrMDP_cMinDiv, EReal.coe_zero, zero_add,
    show (v : EReal) = ((ENNReal.ofReal v : ℝ≥0∞) : EReal) by
      rw [EReal.coe_ennreal_ofReal, max_eq_left hv]]
  have hC : (∑' t : ℕ, ENNReal.ofReal ((lqrMDP L).γ ^ t) *
      ∫⁻ ω, ENNReal.ofReal ((lqrMDP L).cost (ω t) - (lqrMDP L).cMin)
        ∂(pathMeasure (lqrMDP L) π s)) = ∑' t : ℕ, lqrCostTerm L π s t := by
    simp only [lqrCostTerm, lqrMDP_γ, lqrMDP_cMin, sub_zero]
  rw [hC]; exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr htsum

/-- For any stabilizing DARE solution `P` of `(√γ A, √γ B, Q, R)`, the linear feedback policy
`lqrLinearPolicy (lqrGainMat L P)` achieves value `s ⬝ᵥ (P *ᵥ s) + γ Tr(Σ_W P) / (1 - γ)`. -/
theorem valueFn_lqrGain_of_isStabilizingDARE (L : LQRModel ns na)
    {P : Matrix (Fin ns) (Fin ns) ℝ}
    (hP : Matrix.IsStabilizingDARE (√L.γ • L.A) (√L.γ • L.B) L.Q L.R P)
    (s : Fin ns → ℝ) :
    valueFn (lqrMDP L) (lqrLinearPolicy (lqrGainMat L P)) s =
      ((s ⬝ᵥ (P *ᵥ s) + L.γ * (lqrNoiseCov L * P).trace / (1 - L.γ) : ℝ) : EReal) := by
  obtain ⟨hP_psd, hdare, hstab⟩ := Matrix.isStabilizingDARE_iff.mp hP
  set K := lqrGainMat L P
  set π := lqrLinearPolicy K
  set q : ℝ := L.γ * (lqrNoiseCov L * P).trace / (1 - L.γ)
  have : IsMarkovKernel π := instIsMarkovKernelLqrLinearPolicy K
  have : IsMarkovKernel (policyNextKernel (lqrMDP L) π) :=
    isMarkovKernel_policyNextKernel (lqrMDP L) π
  have hq_nn : 0 ≤ q := div_nonneg (mul_nonneg L.γ_nonneg (trace_lqrNoiseCov_mul_nonneg L hP_psd))
    L.one_sub_γ_pos.le
  have htele : ∀ N : ℕ, lqrQuadTerm L π s P q 0 =
      (∑ t ∈ Finset.range N, lqrCostTerm L π s t) + lqrQuadTerm L π s P q N := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, add_assoc, ← lqr_oneStep_ennreal_eq_of_dare L hP_psd hdare s N, ih]
  have hBN_eq : ∀ N : ℕ, lqrQuadTerm L π s P q N =
      ENNReal.ofReal (L.γ ^ N * ∫ x, x ⬝ᵥ (P *ᵥ x) ∂(((policyNextKernel (lqrMDP L) π) ^ N) s) +
        L.γ ^ N * q) := fun N ↦ by
    have hmV : Measurable fun x : Fin ns → ℝ ↦ ENNReal.ofReal (x ⬝ᵥ (P *ᵥ x) + q) :=
      ENNReal.measurable_ofReal.comp ((continuous_quad_form P).measurable.add measurable_const)
    have : IsMarkovKernel ((policyNextKernel (lqrMDP L) π) ^ N) := inferInstance
    have hV_nn : ∀ x : Fin ns → ℝ, 0 ≤ x ⬝ᵥ (P *ᵥ x) + q := fun x ↦
      add_nonneg (by simpa only [star_trivial] using hP_psd.dotProduct_mulVec_nonneg x) hq_nn
    have hint_P := (integrable_and_weighted_quad_pow_lqrLinearPolicy L K s N).2 P |>.1
    have hint_add : Integrable (fun x ↦ x ⬝ᵥ (P *ᵥ x) + q)
        (((policyNextKernel (lqrMDP L) π) ^ N) s) := hint_P.add (integrable_const q)
    have hint_eq : ∫ x, (x ⬝ᵥ (P *ᵥ x) + q) ∂(((policyNextKernel (lqrMDP L) π) ^ N) s) =
        (∫ x, x ⬝ᵥ (P *ᵥ x) ∂(((policyNextKernel (lqrMDP L) π) ^ N) s)) + q := by
      simpa only [Pi.add_apply, integral_const, probReal_univ, one_smul] using
        integral_add hint_P (integrable_const q)
    rw [lqrQuadTerm, lintegral_pathMeasure_state _ π s N hmV,
      ← ofReal_integral_eq_lintegral_ofReal hint_add (ae_of_all _ hV_nn),
      ← ENNReal.ofReal_mul (pow_nonneg L.γ_nonneg N), hint_eq, mul_add]
  have hBN_lim : Tendsto (fun N ↦ lqrQuadTerm L π s P q N) atTop (𝓝 0) := by
    let As := √L.γ • (L.A - L.B * K)
    have hAs_stab : As.IsSchurStable := by
      have h1 : √L.γ • L.A - (√L.γ • L.B) * K = As := by
        dsimp [As, K, lqrGainMat]; rw [Matrix.smul_mul, smul_sub]
      rwa [← h1]
    have hconj_lim := tendsto_matrix_conj_zero hAs_stab P
    have hquad_lim : Tendsto (fun t : ℕ ↦ s ⬝ᵥ (((Asᵀ ^ t) * P * (As ^ t)) *ᵥ s))
        atTop (𝓝 0) := by
      have hc : Continuous fun M : Matrix (Fin ns) (Fin ns) ℝ ↦ s ⬝ᵥ (M *ᵥ s) := by fun_prop
      have hres := (hc.tendsto 0).comp hconj_lim
      rw [show s ⬝ᵥ ((0 : Matrix (Fin ns) (Fin ns) ℝ) *ᵥ s) = 0 by simp] at hres; exact hres
    have ha_lim : Tendsto (fun j : ℕ ↦ (lqrNoiseCov L * ((Asᵀ ^ j) * P * (As ^ j))).trace)
        atTop (𝓝 0) := by
      have hc : Continuous fun M : Matrix (Fin ns) (Fin ns) ℝ ↦ (lqrNoiseCov L * M).trace := by
        fun_prop
      have hres := (hc.tendsto 0).comp hconj_lim
      rw [show (lqrNoiseCov L * (0 : Matrix (Fin ns) (Fin ns) ℝ)).trace = 0 by simp] at hres
      exact hres
    have hreal_lim : Tendsto (fun N : ℕ ↦
        L.γ ^ N * ∫ x, x ⬝ᵥ (P *ᵥ x) ∂(((policyNextKernel (lqrMDP L) π) ^ N) s) +
          L.γ ^ N * q) atTop (𝓝 0) := by
      have heq : (fun N : ℕ ↦
          L.γ ^ N * ∫ x, x ⬝ᵥ (P *ᵥ x) ∂(((policyNextKernel (lqrMDP L) π) ^ N) s) +
            L.γ ^ N * q) =
          fun N ↦ (s ⬝ᵥ (((Asᵀ ^ N) * P * (As ^ N)) *ᵥ s) +
            ∑ j ∈ Finset.range N,
              L.γ ^ (N - j) * (lqrNoiseCov L * ((Asᵀ ^ j) * P * (As ^ j))).trace) + L.γ ^ N * q :=
        funext fun N ↦ by
          rw [(integrable_and_weighted_quad_pow_lqrLinearPolicy L K s N).2 P |>.2]
      rw [heq]
      simpa using (hquad_lim.add (tendsto_geom_conv_zero L.γ_nonneg L.γ_lt_one ha_lim)).add
        (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one L.γ_nonneg L.γ_lt_one).mul_const q)
    rw [show (fun N ↦ lqrQuadTerm L π s P q N) = _ from funext hBN_eq]
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hreal_lim
  have hsum_eq : ∑' t : ℕ, lqrCostTerm L π s t = ENNReal.ofReal (s ⬝ᵥ (P *ᵥ s) + q) := by
    have hlim : Tendsto (fun N ↦ (∑ t ∈ Finset.range N, lqrCostTerm L π s t) +
        lqrQuadTerm L π s P q N) atTop (𝓝 (∑' t : ℕ, lqrCostTerm L π s t)) := by
      simpa only [add_zero] using CompleteLattice.summable.hasSum.tendsto_sum_nat.add hBN_lim
    have hconst : Tendsto (fun N ↦ (∑ t ∈ Finset.range N, lqrCostTerm L π s t) +
        lqrQuadTerm L π s P q N) atTop (𝓝 (lqrQuadTerm L π s P q 0)) :=
      tendsto_const_nhds.congr htele
    exact (tendsto_nhds_unique hlim hconst).trans (lqrQuadTerm_zero L P q π s)
  exact lqr_valueFn_eq_of_tsum L π s _
    (add_nonneg (by simpa only [star_trivial] using hP_psd.dotProduct_mulVec_nonneg s) hq_nn)
    hsum_eq

/-- Any `(κ, w)`-stable Markov policy satisfies `V_{P, q} ≤ valueFn (lqrMDP L) π` whenever `P`
solves the discounted Riccati equation. -/
theorem le_valueFn_of_isStabilizingDARE_of_isPolicyStable (L : LQRModel ns na)
    {P : Matrix (Fin ns) (Fin ns) ℝ}
    (hP : Matrix.IsStabilizingDARE (√L.γ • L.A) (√L.γ • L.B) L.Q L.R P)
    {ℓ κ : ℝ} (hℓ : 0 < ℓ) (π : Kernel (Fin ns → ℝ) (Fin na → ℝ)) [IsMarkovKernel π]
    (hπ : IsPolicyStable (lqrMDP L) κ (lqrWeight ℓ) π) (s : Fin ns → ℝ) :
    ((s ⬝ᵥ (P *ᵥ s) + L.γ * (lqrNoiseCov L * P).trace / (1 - L.γ) : ℝ) : EReal) ≤
      valueFn (lqrMDP L) π s := by
  obtain ⟨hP_psd, hdare, -⟩ := Matrix.isStabilizingDARE_iff.mp hP
  set q : ℝ := L.γ * (lqrNoiseCov L * P).trace / (1 - L.γ)
  have hq_nn : 0 ≤ q := div_nonneg (mul_nonneg L.γ_nonneg (trace_lqrNoiseCov_mul_nonneg L hP_psd))
    L.one_sub_γ_pos.le
  have hq_eq : L.γ * (q + (lqrNoiseCov L * P).trace) = q := by
    dsimp [q]; field_simp [L.one_sub_γ_pos.ne']; ring
  have : IsMarkovKernel (policyNextKernel (lqrMDP L) π) :=
    isMarkovKernel_policyNextKernel (lqrMDP L) π
  have htele : ∀ N : ℕ, lqrQuadTerm L π s P q 0 ≤
      (∑ t ∈ Finset.range N, lqrCostTerm L π s t) + lqrQuadTerm L π s P q N :=
    lqr_finite_horizon_tele L π s (fun _ ↦ P) (fun _ ↦ q) (fun _ ↦ hP_psd) (fun _ ↦ hq_nn)
      (fun _ ↦ hdare) (fun _ ↦ hq_eq)
  have hm_w : Measurable fun x : Fin ns → ℝ ↦ ENNReal.ofReal (lqrWeight ℓ x) :=
    ENNReal.measurable_ofReal.comp (measurable_lqrWeight ℓ)
  have hdrift_pow : ∀ N : ℕ, ∀ x : Fin ns → ℝ,
      ∫⁻ x', ENNReal.ofReal (lqrWeight ℓ x') ∂(((policyNextKernel (lqrMDP L) π) ^ N) x) ≤
        ENNReal.ofReal (κ ^ N * lqrWeight ℓ x) := by
    intro N; induction N with
    | zero =>
      intro x; rw [pow_zero, Kernel.one_def, Kernel.id_apply, lintegral_dirac' _ hm_w,
        pow_zero, one_mul]
    | succ N ih =>
      intro x
      have hpow : (policyNextKernel (lqrMDP L) π) ^ (N + 1) =
          ((policyNextKernel (lqrMDP L) π) ^ N) ∘ₖ (policyNextKernel (lqrMDP L) π) := by
        rw [pow_succ]; exact (rfl)
      rw [hpow, Kernel.lintegral_comp _ _ _ hm_w]
      calc ∫⁻ y, ∫⁻ x', ENNReal.ofReal (lqrWeight ℓ x')
              ∂(((policyNextKernel (lqrMDP L) π) ^ N) y) ∂(policyNextKernel (lqrMDP L) π x)
          ≤ ∫⁻ y, ENNReal.ofReal (κ ^ N * lqrWeight ℓ y) ∂(policyNextKernel (lqrMDP L) π x) :=
            lintegral_mono ih
        _ = ENNReal.ofReal (κ ^ N) *
            ∫⁻ y, ENNReal.ofReal (lqrWeight ℓ y) ∂(policyNextKernel (lqrMDP L) π x) := by
            simp_rw [ENNReal.ofReal_mul (pow_nonneg hπ.κ_pos.le N)]
            exact lintegral_const_mul _ hm_w
        _ ≤ ENNReal.ofReal (κ ^ N) * ENNReal.ofReal (κ * lqrWeight ℓ x) := by
            refine mul_le_mul_of_nonneg_left ?_ zero_le
            rw [← ofReal_integral_eq_lintegral_ofReal (hπ.integrable_weight x)
              (ae_of_all _ fun y ↦ zero_le_one.trans (one_le_lqrWeight hℓ.le y))]
            exact ENNReal.ofReal_le_ofReal (hπ.drift x)
        _ = ENNReal.ofReal (κ ^ (N + 1) * lqrWeight ℓ x) := by
            rw [← ENNReal.ofReal_mul (pow_nonneg hπ.κ_pos.le N), pow_succ']; congr 1; ring
  let KV : ℝ := max (Matrix.spectralNorm P / ℓ) |q|
  have hKV_nn : 0 ≤ KV := le_max_of_le_right (abs_nonneg q)
  have hBN_le : ∀ N : ℕ, lqrQuadTerm L π s P q N ≤
      ENNReal.ofReal ((L.γ * κ) ^ N * (KV * lqrWeight ℓ s)) := fun N ↦ by
    have hmV : Measurable fun x : Fin ns → ℝ ↦ ENNReal.ofReal (x ⬝ᵥ (P *ᵥ x) + q) :=
      ENNReal.measurable_ofReal.comp ((continuous_quad_form P).measurable.add measurable_const)
    have hpt : ∀ x : Fin ns → ℝ,
        ENNReal.ofReal (x ⬝ᵥ (P *ᵥ x) + q) ≤ ENNReal.ofReal KV * ENNReal.ofReal (lqrWeight ℓ x) :=
      fun x ↦ by
        rw [← ENNReal.ofReal_mul hKV_nn]
        exact ENNReal.ofReal_le_ofReal
          ((le_abs_self _).trans (abs_dotProduct_mulVec_add_le_lqrWeight P q ℓ hℓ x))
    rw [lqrQuadTerm, lintegral_pathMeasure_state _ π s N hmV]
    calc ENNReal.ofReal (L.γ ^ N) *
          ∫⁻ x, ENNReal.ofReal (x ⬝ᵥ (P *ᵥ x) + q) ∂(((policyNextKernel (lqrMDP L) π) ^ N) s)
        ≤ ENNReal.ofReal (L.γ ^ N) *
            ∫⁻ x, ENNReal.ofReal KV * ENNReal.ofReal (lqrWeight ℓ x)
              ∂(((policyNextKernel (lqrMDP L) π) ^ N) s) :=
            mul_le_mul_of_nonneg_left (lintegral_mono hpt) zero_le
      _ = ENNReal.ofReal (L.γ ^ N) * (ENNReal.ofReal KV *
            ∫⁻ x, ENNReal.ofReal (lqrWeight ℓ x) ∂(((policyNextKernel (lqrMDP L) π) ^ N) s)) := by
            rw [lintegral_const_mul _ hm_w]
      _ ≤ ENNReal.ofReal (L.γ ^ N) *
            (ENNReal.ofReal KV * ENNReal.ofReal (κ ^ N * lqrWeight ℓ s)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hdrift_pow N s) zero_le) zero_le
      _ = ENNReal.ofReal ((L.γ * κ) ^ N * (KV * lqrWeight ℓ s)) := by
            rw [← ENNReal.ofReal_mul hKV_nn, ← ENNReal.ofReal_mul (pow_nonneg L.γ_nonneg N),
              mul_pow]
            congr 1; ring
  have hBN_lim : Tendsto (fun N ↦ lqrQuadTerm L π s P q N) atTop (𝓝 0) := by
    have hgk_lt : L.γ * κ < 1 := by simpa only [lqrMDP_γ] using hπ.γ_mul_κ_lt_one
    have h0 : Tendsto (fun N : ℕ ↦ (L.γ * κ) ^ N * (KV * lqrWeight ℓ s)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg L.γ_nonneg hπ.κ_pos.le)
        hgk_lt).mul_const _
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h0)
      (fun _ ↦ bot_le) hBN_le
  have hle_tsum : lqrQuadTerm L π s P q 0 ≤ ∑' t : ℕ, lqrCostTerm L π s t :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds
      (by simpa only [add_zero] using CompleteLattice.summable.hasSum.tendsto_sum_nat.add hBN_lim)
      htele
  rw [lqrQuadTerm_zero L P q π s] at hle_tsum
  exact lqr_valueFn_ge_of_tsum L π s _
    (add_nonneg (by simpa only [star_trivial] using hP_psd.dotProduct_mulVec_nonneg s) hq_nn)
    hle_tsum

private noncomputable def lqrRiccatiConst {ns na : ℕ} (L : LQRModel ns na) : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
      L.γ * (lqrRiccatiConst L k +
        (lqrNoiseCov L * Matrix.riccatiIter (√L.γ • L.A) (√L.γ • L.B) L.Q L.R 0 k).trace)

private lemma lqrRiccatiConst_nonneg (L : LQRModel ns na) (k : ℕ) : 0 ≤ lqrRiccatiConst L k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    exact mul_nonneg L.γ_nonneg (add_nonneg ih (trace_lqrNoiseCov_mul_nonneg L
      (Matrix.posSemidef_riccatiIter _ _ L.hQ_psd L.hR_pd Matrix.PosSemidef.zero k)))

private lemma tendsto_lqrRiccatiConst (L : LQRModel ns na)
    (hstab : Matrix.IsStabilizable (√L.γ • L.A) (√L.γ • L.B)) :
    let Pstar := Matrix.loewnerLim (Matrix.riccatiIter (√L.γ • L.A) (√L.γ • L.B) L.Q L.R 0)
    Tendsto (lqrRiccatiConst L) atTop (𝓝 (L.γ * (lqrNoiseCov L * Pstar).trace / (1 - L.γ))) := by
  intro Pstar
  set P := Matrix.riccatiIter (√L.γ • L.A) (√L.γ • L.B) L.Q L.R 0
  set qstar : ℝ := L.γ * (lqrNoiseCov L * Pstar).trace / (1 - L.γ)
  have htr_lim : Tendsto (fun k ↦ (lqrNoiseCov L * P k).trace) atTop
      (𝓝 ((lqrNoiseCov L * Pstar).trace)) := by
    have hc : Continuous fun M : Matrix (Fin ns) (Fin ns) ℝ ↦ (lqrNoiseCov L * M).trace := by
      fun_prop
    exact (hc.tendsto Pstar).comp (Matrix.tendsto_riccatiIter_zero L.hQ_psd L.hR_pd hstab)
  have hd_lim : Tendsto (fun k ↦ (lqrNoiseCov L * P k).trace - (lqrNoiseCov L * Pstar).trace)
      atTop (𝓝 0) := by
    simpa only [sub_self] using htr_lim.sub_const ((lqrNoiseCov L * Pstar).trace)
  have hq_eq : qstar = L.γ * (qstar + (lqrNoiseCov L * Pstar).trace) := by
    dsimp [qstar]; field_simp [L.one_sub_γ_pos.ne']; ring
  let d : ℕ → ℝ := fun j ↦ (lqrNoiseCov L * P j).trace - (lqrNoiseCov L * Pstar).trace
  have herr : ∀ k : ℕ, lqrRiccatiConst L k - qstar =
      L.γ ^ k * (lqrRiccatiConst L 0 - qstar) + ∑ j ∈ Finset.range k, L.γ ^ (k - j) * d j := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep : lqrRiccatiConst L (k + 1) - qstar =
          L.γ * ((lqrRiccatiConst L k - qstar) + d k) := by
        rw [lqrRiccatiConst]; linarith [hq_eq]
      rw [hstep, ih, Finset.sum_range_succ, show k + 1 - k = 1 by omega, pow_one, mul_add, mul_add,
        ← mul_assoc L.γ (L.γ ^ k), ← pow_succ', Finset.mul_sum]
      have hsum : ∑ j ∈ Finset.range k, L.γ * (L.γ ^ (k - j) * d j) =
          ∑ j ∈ Finset.range k, L.γ ^ (k + 1 - j) * d j := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj' : j < k := Finset.mem_range.mp hj
        rw [show k + 1 - j = (k - j) + 1 by omega, pow_succ', mul_assoc]
      linarith [hsum]
  have h0_lim : Tendsto (fun k ↦ lqrRiccatiConst L k - qstar) atTop (𝓝 0) := by
    rw [show (fun k ↦ lqrRiccatiConst L k - qstar) = _ from funext herr]
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one L.γ_nonneg L.γ_lt_one).mul_const _).add
      (tendsto_geom_conv_zero L.γ_nonneg L.γ_lt_one hd_lim)
  simpa using h0_lim.add_const qstar

/-- Under stabilizability of `(√γ A, √γ B)`, the zero-started Riccati limit value function
`s ⬝ᵥ (P_lim *ᵥ s) + γ Tr(Σ_W P_lim) / (1 - γ)` lower-bounds `valueFn (lqrMDP L) π s` for every
Markov policy `π`. -/
theorem le_valueFn_of_loewnerLim_riccatiIter (L : LQRModel ns na)
    (hstab : Matrix.IsStabilizable (√L.γ • L.A) (√L.γ • L.B))
    (π : Kernel (Fin ns → ℝ) (Fin na → ℝ)) [IsMarkovKernel π] (s : Fin ns → ℝ) :
    let P := Matrix.loewnerLim (Matrix.riccatiIter (√L.γ • L.A) (√L.γ • L.B) L.Q L.R 0)
    ((s ⬝ᵥ (P *ᵥ s) + L.γ * (lqrNoiseCov L * P).trace / (1 - L.γ) : ℝ) : EReal) ≤
      valueFn (lqrMDP L) π s := by
  intro Pstar
  set P := Matrix.riccatiIter (√L.γ • L.A) (√L.γ • L.B) L.Q L.R 0
  set qstar : ℝ := L.γ * (lqrNoiseCov L * Pstar).trace / (1 - L.γ)
  have hfinite : ∀ N : ℕ, ENNReal.ofReal (s ⬝ᵥ (P N *ᵥ s) + lqrRiccatiConst L N) ≤
      ∑ t ∈ Finset.range N, lqrCostTerm L π s t := fun N ↦ by
    have htele := lqr_finite_horizon_tele L π s P (lqrRiccatiConst L)
      (fun k ↦ Matrix.posSemidef_riccatiIter _ _ L.hQ_psd L.hR_pd Matrix.PosSemidef.zero k)
      (lqrRiccatiConst_nonneg L) (fun k ↦ (Matrix.riccatiIter_succ _ _ _ _ _ k).symm)
      (fun _ ↦ rfl) N
    have h0 : lqrQuadTerm L π s (P 0) (lqrRiccatiConst L 0) N = 0 := by
      simp [lqrQuadTerm, P, Matrix.riccatiIter_zero, lqrRiccatiConst]
    rwa [lqrQuadTerm_zero, h0, add_zero] at htele
  have hle_tsum_N : ∀ N : ℕ, ENNReal.ofReal (s ⬝ᵥ (P N *ᵥ s) + lqrRiccatiConst L N) ≤
      ∑' t : ℕ, lqrCostTerm L π s t := fun N ↦
    (hfinite N).trans (CompleteLattice.summable.sum_le_tsum (Finset.range N) fun _ _ ↦ zero_le)
  have hquad_lim : Tendsto (fun N ↦ s ⬝ᵥ (P N *ᵥ s)) atTop (𝓝 (s ⬝ᵥ (Pstar *ᵥ s))) := by
    have hcont : Continuous fun M : Matrix (Fin ns) (Fin ns) ℝ ↦ s ⬝ᵥ (M *ᵥ s) := by fun_prop
    exact (hcont.tendsto Pstar).comp (Matrix.tendsto_riccatiIter_zero L.hQ_psd L.hR_pd hstab)
  have hV_lim : Tendsto (fun N ↦ ENNReal.ofReal (s ⬝ᵥ (P N *ᵥ s) + lqrRiccatiConst L N))
      atTop (𝓝 (ENNReal.ofReal (s ⬝ᵥ (Pstar *ᵥ s) + qstar))) :=
    ENNReal.tendsto_ofReal (hquad_lim.add (tendsto_lqrRiccatiConst L hstab))
  have hPstar_psd := (Matrix.riccatiStep_loewnerLim_riccatiIter L.hQ_psd L.hR_pd hstab).1
  exact lqr_valueFn_ge_of_tsum L π s _
    (add_nonneg (by simpa only [star_trivial] using hPstar_psd.dotProduct_mulVec_nonneg s)
      (div_nonneg (mul_nonneg L.γ_nonneg (trace_lqrNoiseCov_mul_nonneg L hPstar_psd))
        L.one_sub_γ_pos.le))
    (le_of_tendsto hV_lim (Eventually.of_forall hle_tsum_N))

/-- Under detectability of `(√γ A, C)` with `Q = Cᵀ * C`, any stabilizing DARE solution `P` yields
a global value lower bound `V_{P, q} ≤ valueFn (lqrMDP L) π` over all Markov policies `π`. -/
theorem le_valueFn_of_isStabilizingDARE_of_isDetectable {np : ℕ} (L : LQRModel ns na)
    (C : Matrix (Fin np) (Fin ns) ℝ) (hQ : L.Q = Cᵀ * C)
    (hdet : Matrix.IsDetectable (√L.γ • L.A) C) {P : Matrix (Fin ns) (Fin ns) ℝ}
    (hP : Matrix.IsStabilizingDARE (√L.γ • L.A) (√L.γ • L.B) L.Q L.R P)
    (π : Kernel (Fin ns → ℝ) (Fin na → ℝ)) [IsMarkovKernel π] (s : Fin ns → ℝ) :
    ((s ⬝ᵥ (P *ᵥ s) + L.γ * (lqrNoiseCov L * P).trace / (1 - L.γ) : ℝ) : EReal) ≤
      valueFn (lqrMDP L) π s := by
  have hstab : Matrix.IsStabilizable (√L.γ • L.A) (√L.γ • L.B) :=
    Matrix.isStabilizable_iff.mpr ⟨_, (Matrix.isStabilizingDARE_iff.mp hP).2.2⟩
  have hlim_dare : Matrix.IsStabilizingDARE (√L.γ • L.A) (√L.γ • L.B) L.Q L.R
      (Matrix.loewnerLim (Matrix.riccatiIter (√L.γ • L.A) (√L.γ • L.B) L.Q L.R 0)) := by
    rw [hQ]
    exact Matrix.isStabilizingDARE_loewnerLim_riccatiIter L.hR_pd hstab hdet
  rw [Matrix.eq_of_isStabilizingDARE L.hQ_psd L.hR_pd hP hlim_dare]
  exact le_valueFn_of_loewnerLim_riccatiIter L hstab π s

/-- Under detectability of `(√γ A, C)` with `Q = Cᵀ * C`, the linear feedback policy
`lqrLinearPolicy (lqrGainMat L P)` associated to a stabilizing DARE solution `P` is globally
optimal in `lqrMDP L`. -/
theorem isOptimalPolicy_lqrGain_of_isStabilizingDARE_of_isDetectable {np : ℕ} (L : LQRModel ns na)
    (C : Matrix (Fin np) (Fin ns) ℝ) (hQ : L.Q = Cᵀ * C)
    (hdet : Matrix.IsDetectable (√L.γ • L.A) C) {P : Matrix (Fin ns) (Fin ns) ℝ}
    (hP : Matrix.IsStabilizingDARE (√L.γ • L.A) (√L.γ • L.B) L.Q L.R P) :
    IsOptimalPolicy (lqrMDP L) (lqrLinearPolicy (lqrGainMat L P)) := by
  rw [isOptimalPolicy_iff]
  intro π' _ s
  rw [valueFn_lqrGain_of_isStabilizingDARE L hP s]
  exact le_valueFn_of_isStabilizingDARE_of_isDetectable L C hQ hdet hP π' s

/-- Under DP-solvability and detectability, `lqrQuadFun P q ℓ ...` equals `optValueFun hDP`. -/
theorem lqrQuadFun_eq_optValueFun_of_isDetectable {np : ℕ} (L : LQRModel ns na)
    (C : Matrix (Fin np) (Fin ns) ℝ) (hQ : L.Q = Cᵀ * C)
    (hdet : Matrix.IsDetectable (√L.γ • L.A) C) {P : Matrix (Fin ns) (Fin ns) ℝ}
    (hP : Matrix.IsStabilizingDARE (√L.γ • L.A) (√L.γ • L.B) L.Q L.R P)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (hDP : IsDPSolvable (lqrMDP L) (lqrWeight ℓ)) :
    lqrQuadFun P (L.γ * (lqrNoiseCov L * P).trace / (1 - L.γ)) ℓ hℓ
        (Matrix.isStabilizingDARE_iff.mp hP).1.isHermitian.isSymm =
      optValueFun hDP := by
  refine eq_optValueFun hDP (fun π _ s ↦ ?_) ⟨lqrLinearPolicy (lqrGainMat L P),
    instIsMarkovKernelLqrLinearPolicy _, fun s ↦ ?_⟩
  · rw [lqrQuadFun_apply]
    exact le_valueFn_of_isStabilizingDARE_of_isDetectable L C hQ hdet hP π s
  · rw [lqrQuadFun_apply]
    exact valueFn_lqrGain_of_isStabilizingDARE L hP s

end InfiniteHorizonLQR

end Papers.arxiv_2402_08813

end
