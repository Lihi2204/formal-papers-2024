module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Guo, Xiushan Jiang, Weihai Zhang,
   "Model-free stochastic linear quadratic design by semidefinite programming",
   arXiv:2412.17230, https://arxiv.org/abs/2412.17230. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.RayleighBound
public import PaperLib.Probability.LinearQuadraticGaussian.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2412_17230.DiscountedDARE

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Topology.Instances.Matrix

/-!
# Stochastic Linear-Quadratic System, Mean-Square Stability, Problem 1, and Optimal Q-Function

Formalization of Section 2 of Guo–Jiang–Zhang (`arXiv:2412.17230`) under standard Lean axioms:

1. **System trajectories**: `slqState`, `unforcedState`, and linear feedback `closedLoopState` with
   measurability and coordinatewise $L^2$ propagation.
2. **Gaussian assumptions (`Assumption1`)**: canonical `Measure.infinitePi` realization,
   Gaussian moment extraction, and state-noise independence.
3. **Mean-square stability (`IsMSS`) and Lemma 1**: `isMSS_iff_isSchurStable`, spectral radius
   criterion, and non-circular discounted Stein bounds.
4. **Discounted SLQ cost and Problem 1**: `slqCostFunctional`, exact reduction
   `slqCostFunctional_eq_slqCostStein`, and unique optimality `problem1_optimal_discountAdmissible`
   and `problem1_optimal_admissible_near_one`.
5. **Value and optimal Q-functions (Lemma 2)**: `slqValueFromState`, `slqOptimalValueFromState`,
   `slqOptimalQFunction`, `lemma2_optimalQFunction_eq`, `lemma2_optimalQFunction_min`, and
   `lemma2_optimalQFunction_closedLoop`.

## Main declarations

`slqState`, `unforcedState`, `closedLoopState`, `closedLoopState_eq_slqState`,
`slqState_feedback_eq_closedLoopState`, `Assumption1`, `canonicalAssumption1`, `memLp_two_x₀`,
`memLp_two_w`, `vecMean_x₀_eq`, `vecMean_w_eq`, `vecSecondMoment_x₀_eq`, `vecSecondMoment_w_eq`,
`indepFun_closedLoopState_w`, `vecMean_closedLoopState`, `vecSecondMoment_closedLoopState`,
`IsMSS`, `isMSS_iff_isSchurStable`, `isMSS_iff_spectralRadius_lt_one`, `isAdmissibleGain_iff_isMSS`,
`isSchurStable_of_discountedStein_bound`, `exists_near_one_discountedStein_bound_of_isSchurStable`,
`slqCostFunctional`, `slqCostFunctional_eq_slqCostStein`, `problem1_optimal_discountAdmissible`,
`problem1_optimal_admissible_near_one`, `slqValueFromState`, `slqOptimalValueFromState`,
`slqOptimalQFunction`, `lemma2_optimalQFunction_eq`, `lemma2_optimalQFunction_min`,
`lemma2_optimalQFunction_closedLoop`.

## Source correspondence

Formalizes Section 2 (System (1), Assumption 1, Definition 1, Lemma 1, Problem 1, Value/Q
functions, and Lemma 2) of `arXiv:2412.17230`; Lemma 1(iii) is stated in product form avoiding
division by $\lambda_{\max}(A^\top S A)$ when $A^\top S A = 0$.

-/

public section

open Filter MeasureTheory ProbabilityTheory WithLp
open scoped Topology Matrix MatrixOrder InnerProductSpace

namespace Papers.arxiv_2412_17230

/-! ### Private matrix, moment, and series helpers -/

section PrivateHelpers

private lemma tendsto_matrix_iff {ι m n R : Type*} [TopologicalSpace R]
    {l : Filter ι} {f : ι → Matrix m n R} {M : Matrix m n R} :
    Tendsto f l (𝓝 M) ↔ ∀ i j, Tendsto (fun k ↦ f k i j) l (𝓝 (M i j)) :=
  tendsto_pi_nhds.trans (forall_congr' fun _ ↦ tendsto_pi_nhds)

private lemma posSemidef_quad_nonneg {m : Type*} [Fintype m] {S : Matrix m m ℝ}
    (hS : S.PosSemidef) (v : m → ℝ) : 0 ≤ v ⬝ᵥ (S *ᵥ v) := by
  simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg v

private lemma posDef_quad_eq_zero_iff {m : Type*} [Fintype m] {S : Matrix m m ℝ}
    (hS : S.PosDef) (v : m → ℝ) : v ⬝ᵥ (S *ᵥ v) = 0 ↔ v = 0 :=
  ⟨fun h ↦ hS.mulVec_injective (by
    simpa using hS.posSemidef.dotProduct_mulVec_zero_iff.mp (by simpa using h)),
   fun h ↦ by simp [h]⟩

private lemma posSemidef_transpose_mul_mul {n m : Type*} [Fintype m] (M : Matrix m n ℝ)
    {S : Matrix m m ℝ} (hS : S.PosSemidef) : (Mᵀ * S * M).PosSemidef := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hS.conjTranspose_mul_mul_same M

private lemma dotProduct_transpose_mul_mul_mulVec {n m : Type*} [Fintype n] [Fintype m]
    (M : Matrix m n ℝ) (S : Matrix m m ℝ) (x : n → ℝ) :
    x ⬝ᵥ ((Mᵀ * S * M) *ᵥ x) = (M *ᵥ x) ⬝ᵥ (S *ᵥ (M *ᵥ x)) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec x Mᵀ (S *ᵥ (M *ᵥ x)), Matrix.vecMul_transpose]

private lemma continuous_mulVec {m n : Type*} [Fintype n] (A : Matrix m n ℝ) :
    Continuous (fun x : n → ℝ ↦ A *ᵥ x) := by
  refine continuous_pi fun i ↦ ?_; simp only [Matrix.mulVec, dotProduct]; fun_prop

private lemma integrable_dotProduct_mulVec {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} (Q : Matrix ι ι ℝ) {X : Ω → ι → ℝ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) : Integrable (fun ω ↦ X ω ⬝ᵥ (Q *ᵥ X ω)) P := by
  have hpt : (fun ω ↦ X ω ⬝ᵥ (Q *ᵥ X ω)) =
      fun ω ↦ ∑ i : ι, ∑ j : ι, Q i j * (X ω j * X ω i) := by
    ext ω; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hpt]
  exact integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
    ((hX j).integrable_mul (hX i)).const_mul (Q i j)

private lemma moments_of_law_multivariateGaussian {Ω n : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype n] [DecidableEq n]
    {X : Ω → n → ℝ} {μ : n → ℝ} {S : Matrix n n ℝ}
    (hX_meas : Measurable X) (hS : S.PosSemidef)
    (hlaw : P.map (fun ω ↦ WithLp.toLp 2 (X ω)) = multivariateGaussian (WithLp.toLp 2 μ) S) :
    (∀ i, MemLp (fun ω ↦ X ω i) 2 P) ∧ vecMean P X = μ ∧ vecCov P X = S ∧
      vecSecondMoment P X = S + Matrix.vecMulVec μ μ := by
  have hLaw : HasLaw (fun ω ↦ WithLp.toLp 2 (X ω)) (multivariateGaussian (WithLp.toLp 2 μ) S) P :=
    ⟨((PiLp.continuous_toLp 2 (fun _ : n ↦ ℝ)).measurable.comp hX_meas).aemeasurable, hlaw⟩
  have hXi : ∀ i : n, HasLaw (fun ω ↦ X ω i) (gaussianReal (μ i) (S i i).toNNReal) P :=
    fun i ↦ (measurePreserving_eval_multivariateGaussian (μ := WithLp.toLp 2 μ) hS
      (i := i)).hasLaw.comp hLaw
  have hmom : ∀ i, MemLp (fun ω ↦ X ω i) 2 P := fun i ↦ (hXi i).hasGaussianLaw.memLp_two
  have hmean : vecMean P X = μ := funext fun i ↦ by
    rw [vecMean_apply, (hXi i).integral_eq, integral_id_gaussianReal]
  have hcov : vecCov P X = S := by
    ext i j; rw [vecCov_apply]
    have hcm := covariance_map (μ := P)
      (X := fun z : EuclideanSpace ℝ n ↦ z i) (Y := fun z : EuclideanSpace ℝ n ↦ z j)
      (Z := fun ω ↦ WithLp.toLp 2 (X ω)) (by fun_prop) (by fun_prop) hLaw.aemeasurable
    simpa [Function.comp_def, hLaw.map_eq, covariance_eval_multivariateGaussian hS] using hcm.symm
  exact ⟨hmom, hmean, hcov, by
    rw [vecSecondMoment_eq_secondMomentMatrix hmom, secondMomentMatrix_def, hmean, hcov]⟩

private lemma integral_mul_eq_zero_of_isVecUncorrelated_of_vecMean_eq_zero
    {Ω ι κ : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ι → ℝ} {Y : Ω → κ → ℝ} (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P)
    (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P) (hXY : IsVecUncorrelated P X Y)
    (hmeanY : vecMean P Y = 0) (i : ι) (j : κ) : ∫ ω, X ω i * Y ω j ∂P = 0 := by
  have hcov := hXY i j; rw [covariance_eq_sub (hX i) (hY j)] at hcov
  have hmy : ∫ ω, Y ω j ∂P = 0 := by simpa [vecMean_apply] using congrFun hmeanY j
  simpa [Pi.mul_apply, hmy] using hcov

private lemma vecSecondMoment_add_of_isVecUncorrelated_of_vecMean_eq_zero
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ι → ℝ} (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P)
    (hY : ∀ i, MemLp (fun ω ↦ Y ω i) 2 P) (hXY : IsVecUncorrelated P X Y)
    (hmeanY : vecMean P Y = 0) :
    vecSecondMoment P (fun ω ↦ X ω + Y ω) = vecSecondMoment P X + vecSecondMoment P Y := by
  ext i j; simp only [vecSecondMoment_apply, Pi.add_apply, Matrix.add_apply]
  have h1 : Integrable (fun ω ↦ X ω i * X ω j) P := (hX i).integrable_mul (hX j)
  have h2 : Integrable (fun ω ↦ X ω i * Y ω j) P := (hX i).integrable_mul (hY j)
  have h3 : Integrable (fun ω ↦ Y ω i * X ω j) P := (hY i).integrable_mul (hX j)
  have h4 : Integrable (fun ω ↦ Y ω i * Y ω j) P := (hY i).integrable_mul (hY j)
  have h12 : Integrable (fun ω ↦ X ω i * X ω j + X ω i * Y ω j) P := h1.add h2
  have h34 : Integrable (fun ω ↦ Y ω i * X ω j + Y ω i * Y ω j) P := h3.add h4
  rw [show (fun ω ↦ (X ω i + Y ω i) * (X ω j + Y ω j)) =
      fun ω ↦ (X ω i * X ω j + X ω i * Y ω j) + (Y ω i * X ω j + Y ω i * Y ω j) from by
        ext ω; ring,
    integral_add h12 h34, integral_add h1 h2, integral_add h3 h4,
    integral_mul_eq_zero_of_isVecUncorrelated_of_vecMean_eq_zero hX hY hXY hmeanY i j,
    show ∫ ω, Y ω i * X ω j ∂P = 0 from by
      rw [show (fun ω ↦ Y ω i * X ω j) = fun ω ↦ X ω j * Y ω i from by ext ω; ring]
      exact integral_mul_eq_zero_of_isVecUncorrelated_of_vecMean_eq_zero hX hY hXY hmeanY j i,
    add_zero, zero_add]

private lemma hasSum_discounted_double_sum {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {c : ℕ → ℝ} (hc_nonneg : ∀ j, 0 ≤ c j) (hsumm : Summable (fun j ↦ r ^ j * c j)) :
    HasSum (fun k ↦ r ^ k * ∑ j ∈ Finset.range k, c j) ((r / (1 - r)) * ∑' j, r ^ j * c j) := by
  have hgeom : Summable (fun m : ℕ ↦ ‖r ^ m‖) := by
    simpa [Real.norm_of_nonneg (pow_nonneg hr0 _)] using summable_geometric_of_lt_one hr0 hr1
  have hgnorm : Summable (fun j : ℕ ↦ ‖r ^ j * c j‖) := by
    simpa [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hr0 _) (hc_nonneg _))] using hsumm
  have hconv := (hasSum_sum_range_mul_of_summable_norm hgeom hgnorm).mul_left r
  rw [tsum_geometric_of_lt_one hr0 hr1, ← mul_assoc, ← div_eq_mul_inv] at hconv
  have hrewrite : (fun k : ℕ ↦ r * ∑ m ∈ Finset.range (k + 1), r ^ m * (r ^ (k - m) * c (k - m))) =
      fun k : ℕ ↦ r ^ (k + 1) * ∑ j ∈ Finset.range (k + 1), c j := by
    ext k
    have hrefl := Finset.sum_range_reflect c (k + 1); simp only [Nat.add_sub_cancel] at hrefl
    rw [Finset.sum_congr rfl fun m hm ↦ by
        rw [← mul_assoc, ← pow_add,
          Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))],
      ← Finset.mul_sum, hrefl, ← mul_assoc, ← pow_succ']
  rw [hrewrite] at hconv
  exact (hasSum_nat_add_iff' 1 (f := fun k ↦ r ^ k * ∑ j ∈ Finset.range k, c j)).mp
    (by simpa using hconv)

end PrivateHelpers

/-! ### 1. Stochastic Linear-Quadratic System Dynamics and Trajectories -/

section SystemTrajectories

variable {Ω n m : Type*} [Fintype n] [Fintype m]

/-- Discrete-time stochastic linear system trajectory:
$x_0(\omega)$ at $k = 0$ and $x_{k+1}(\omega) = A x_k(\omega) + B u_k(\omega) + w_k(\omega)$. -/
@[expose] def slqState (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x₀ : Ω → n → ℝ)
    (u : ℕ → Ω → m → ℝ) (w : ℕ → Ω → n → ℝ) : ℕ → Ω → n → ℝ
  | 0 => x₀
  | k + 1 => fun ω ↦ A *ᵥ slqState A B x₀ u w k ω + B *ᵥ u k ω + w k ω

/-- Definitional recursor form of `slqState`. -/
theorem slqState_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x₀ : Ω → n → ℝ) (u : ℕ → Ω → m → ℝ)
    (w : ℕ → Ω → n → ℝ) :
    slqState A B x₀ u w = Nat.rec x₀ fun k xk ω ↦ A *ᵥ xk ω + B *ᵥ u k ω + w k ω := by
  funext k; induction k with | zero => rfl | succ k ih => funext ω; simp [slqState, ih]

/-- Initial value `slqState A B x₀ u w 0 = x₀`. -/
@[simp, grind =] lemma slqState_zero (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x₀ : Ω → n → ℝ)
    (u : ℕ → Ω → m → ℝ) (w : ℕ → Ω → n → ℝ) : slqState A B x₀ u w 0 = x₀ := rfl

/-- One-step recursion `slqState A B x₀ u w (k + 1) ω`. -/
@[simp, grind =] lemma slqState_succ (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x₀ : Ω → n → ℝ)
    (u : ℕ → Ω → m → ℝ) (w : ℕ → Ω → n → ℝ) (k : ℕ) (ω : Ω) :
    slqState A B x₀ u w (k + 1) ω = A *ᵥ slqState A B x₀ u w k ω + B *ᵥ u k ω + w k ω := rfl

/-- Unforced stochastic trajectory $x_{k+1} = A x_k + w_k$ with $u_k \equiv 0$. -/
@[expose] def unforcedState (A : Matrix n n ℝ) (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ) : ℕ → Ω → n → ℝ
  | 0 => x₀
  | k + 1 => fun ω ↦ A *ᵥ unforcedState A x₀ w k ω + w k ω

/-- Definitional recursor form of `unforcedState`. -/
theorem unforcedState_def (A : Matrix n n ℝ) (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ) :
    unforcedState A x₀ w = Nat.rec x₀ fun k xk ω ↦ A *ᵥ xk ω + w k ω := by
  funext k; induction k with | zero => rfl | succ k ih => funext ω; simp [unforcedState, ih]

/-- Initial value `unforcedState A x₀ w 0 = x₀`. -/
@[simp, grind =] lemma unforcedState_zero (A : Matrix n n ℝ) (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ) :
    unforcedState A x₀ w 0 = x₀ := rfl

/-- One-step recursion `unforcedState A x₀ w (k + 1) ω = A *ᵥ x_k(ω) + w_k(ω)`. -/
@[simp, grind =] lemma unforcedState_succ (A : Matrix n n ℝ) (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ)
    (k : ℕ) (ω : Ω) :
    unforcedState A x₀ w (k + 1) ω = A *ᵥ unforcedState A x₀ w k ω + w k ω := rfl

/-- `unforcedState A x₀ w` coincides with `slqState A B x₀ 0 w` for any `B`. -/
theorem unforcedState_eq_slqState (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x₀ : Ω → n → ℝ)
    (w : ℕ → Ω → n → ℝ) (k : ℕ) : unforcedState A x₀ w k = slqState A B x₀ 0 w k := by
  induction k with | zero => rfl | succ k ih => ext ω i; simp [ih]

/-- Closed-loop state-feedback trajectory $x_{k+1} = (A + B L) x_k + w_k$ generated by
$u_k = L x_k$. -/
@[expose] def closedLoopState (A : Matrix n n ℝ) (B : Matrix n m ℝ) (L : Matrix m n ℝ)
    (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ) : ℕ → Ω → n → ℝ
  | 0 => x₀
  | k + 1 => fun ω ↦ (A + B * L) *ᵥ closedLoopState A B L x₀ w k ω + w k ω

/-- Definitional recursor form of `closedLoopState`. -/
theorem closedLoopState_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (L : Matrix m n ℝ)
    (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ) :
    closedLoopState A B L x₀ w = Nat.rec x₀ fun k xk ω ↦ (A + B * L) *ᵥ xk ω + w k ω := by
  funext k; induction k with | zero => rfl | succ k ih => funext ω; simp [closedLoopState, ih]

/-- Initial value `closedLoopState A B L x₀ w 0 = x₀`. -/
@[simp, grind =] lemma closedLoopState_zero (A : Matrix n n ℝ) (B : Matrix n m ℝ) (L : Matrix m n ℝ)
    (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ) : closedLoopState A B L x₀ w 0 = x₀ := rfl

/-- One-step recursion `closedLoopState A B L x₀ w (k + 1) ω`. -/
@[simp, grind =] lemma closedLoopState_succ (A : Matrix n n ℝ) (B : Matrix n m ℝ) (L : Matrix m n ℝ)
    (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ) (k : ℕ) (ω : Ω) :
    closedLoopState A B L x₀ w (k + 1) ω =
      (A + B * L) *ᵥ closedLoopState A B L x₀ w k ω + w k ω := rfl

/-- Closed-loop trajectory equals `unforcedState (A + B * L) x₀ w`. -/
theorem closedLoopState_eq_unforcedState (A : Matrix n n ℝ) (B : Matrix n m ℝ) (L : Matrix m n ℝ)
    (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ) (k : ℕ) :
    closedLoopState A B L x₀ w k = unforcedState (A + B * L) x₀ w k := by
  induction k with | zero => rfl | succ k ih => ext ω i; simp [ih]

/-- Closed-loop evolution coincides with `slqState` under feedback $u_j = L x_j$. -/
theorem closedLoopState_eq_slqState (A : Matrix n n ℝ) (B : Matrix n m ℝ) (L : Matrix m n ℝ)
    (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ) (k : ℕ) :
    closedLoopState A B L x₀ w k =
      slqState A B x₀ (fun j ω ↦ L *ᵥ closedLoopState A B L x₀ w j ω) w k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    ext ω i
    simp only [closedLoopState_succ, slqState_succ, Matrix.add_mulVec, Matrix.mulVec_mulVec, ih]

/-- Any `slqState` trajectory driven by state feedback `u j ω = L *ᵥ slqState ... j ω` agrees with
`closedLoopState A B L x₀ w`. -/
theorem slqState_feedback_eq_closedLoopState (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (L : Matrix m n ℝ) (x₀ : Ω → n → ℝ) {u : ℕ → Ω → m → ℝ} (w : ℕ → Ω → n → ℝ)
    (hu : ∀ j ω, u j ω = L *ᵥ slqState A B x₀ u w j ω) (k : ℕ) :
    slqState A B x₀ u w k = closedLoopState A B L x₀ w k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    ext ω i
    simp only [slqState_succ, closedLoopState_succ, hu k ω, ih,
      Matrix.add_mulVec, Matrix.mulVec_mulVec]

/-- Zero-gain closed-loop evolution reduces to `unforcedState A x₀ w`. -/
@[simp] theorem closedLoopState_zero_eq_unforcedState (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ) (k : ℕ) :
    closedLoopState A B 0 x₀ w k = unforcedState A x₀ w k := by
  simp [closedLoopState_eq_unforcedState]

/-- Measurability of `closedLoopState A B L x₀ w k` when `x₀` and each `w j` are measurable. -/
theorem measurable_closedLoopState [MeasurableSpace Ω] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (L : Matrix m n ℝ) {x₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ} (hx₀ : Measurable x₀)
    (hw : ∀ j, Measurable (w j)) (k : ℕ) : Measurable (closedLoopState A B L x₀ w k) := by
  induction k with
  | zero => exact hx₀
  | succ k ih => exact ((continuous_mulVec (A + B * L)).measurable.comp ih).add (hw k)

/-- Measurability of `unforcedState A x₀ w k` when `x₀` and each `w j` are measurable. -/
theorem measurable_unforcedState [MeasurableSpace Ω] (A : Matrix n n ℝ) {x₀ : Ω → n → ℝ}
    {w : ℕ → Ω → n → ℝ} (hx₀ : Measurable x₀) (hw : ∀ j, Measurable (w j)) (k : ℕ) :
    Measurable (unforcedState A x₀ w k) := by
  simpa using measurable_closedLoopState A (0 : Matrix n (Fin 0) ℝ) 0 hx₀ hw k

/-- Coordinatewise $L^2(P)$ propagation along `closedLoopState`. -/
theorem memLp_two_closedLoopState [MeasurableSpace Ω] {P : Measure Ω}
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (L : Matrix m n ℝ) {x₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ}
    (hx₀ : ∀ i, MemLp (fun ω ↦ x₀ ω i) 2 P) (hw : ∀ k i, MemLp (fun ω ↦ w k ω i) 2 P)
    (k : ℕ) (i : n) : MemLp (fun ω ↦ closedLoopState A B L x₀ w k ω i) 2 P := by
  induction k generalizing i with
  | zero => exact hx₀ i
  | succ k ih => exact (memLp_mulVec (A + B * L) ih i).add (hw k i)

/-- Coordinatewise $L^2(P)$ propagation along `unforcedState`. -/
theorem memLp_two_unforcedState [MeasurableSpace Ω] {P : Measure Ω}
    (A : Matrix n n ℝ) {x₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ}
    (hx₀ : ∀ i, MemLp (fun ω ↦ x₀ ω i) 2 P) (hw : ∀ k i, MemLp (fun ω ↦ w k ω i) 2 P)
    (k : ℕ) (i : n) : MemLp (fun ω ↦ unforcedState A x₀ w k ω i) 2 P := by
  simpa using memLp_two_closedLoopState A (0 : Matrix n (Fin 0) ℝ) 0 hx₀ hw k i

end SystemTrajectories

/-! ### 2. Gaussian Noise Assumptions, Canonical Product Realization, and Moments -/

section GaussianAssumptions

/-- Gaussian initial-state and i.i.d. process-noise assumptions:
- $x_0 \sim \mathcal{N}_n(\mu_0, S_0)$ with $S_0 \succ 0$;
- $\{w_k\}_{k \in \mathbb{N}}$ are i.i.d. with $w_k \sim \mathcal{N}_n(0, S_w)$ and $S_w \succeq 0$;
- $x_0$ and $\{w_k\}_{k \in \mathbb{N}}$ are mutually independent under $P$. -/
structure Assumption1 {Ω : Type*} [MeasurableSpace Ω] {n : Type*}
    [Fintype n] [DecidableEq n]
    (P : Measure Ω) (μ₀ : n → ℝ) (S₀ Sw : Matrix n n ℝ) (x₀ : Ω → n → ℝ)
    (w : ℕ → Ω → n → ℝ) : Prop where
  measurable_x₀ : Measurable x₀
  measurable_w : ∀ k, Measurable (w k)
  posDef_S₀ : S₀.PosDef
  posSemidef_Sw : Sw.PosSemidef
  law_x₀ : P.map (fun ω ↦ WithLp.toLp 2 (x₀ ω)) = multivariateGaussian (WithLp.toLp 2 μ₀) S₀
  law_w : ∀ k, P.map (fun ω ↦ WithLp.toLp 2 (w k ω)) = multivariateGaussian 0 Sw
  indep : iIndepFun (fun i : Option ℕ ↦ fun ω ↦ Option.elim i (x₀ ω) (fun k ↦ w k ω)) P

/-- Equivalence characterizing `Assumption1`. -/
theorem assumption1_iff {Ω : Type*} [MeasurableSpace Ω] {n : Type*} [Fintype n] [DecidableEq n]
    (P : Measure Ω) (μ₀ : n → ℝ) (S₀ Sw : Matrix n n ℝ) (x₀ : Ω → n → ℝ)
    (w : ℕ → Ω → n → ℝ) :
    Assumption1 P μ₀ S₀ Sw x₀ w ↔
      Measurable x₀ ∧ (∀ k, Measurable (w k)) ∧ S₀.PosDef ∧ Sw.PosSemidef ∧
      P.map (fun ω ↦ WithLp.toLp 2 (x₀ ω)) = multivariateGaussian (WithLp.toLp 2 μ₀) S₀ ∧
      (∀ k, P.map (fun ω ↦ WithLp.toLp 2 (w k ω)) = multivariateGaussian 0 Sw) ∧
      iIndepFun (fun i : Option ℕ ↦ fun ω ↦ Option.elim i (x₀ ω) (fun k ↦ w k ω)) P :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

/-- Canonical `Measure.infinitePi` realization of `Assumption1` on
`Option ℕ → EuclideanSpace ℝ n` for arbitrary `μ₀`, `S₀ ≻ 0`, and `Sw succeq 0`. -/
theorem canonicalAssumption1 {n : Type*} [Fintype n] [DecidableEq n]
    (μ₀ : n → ℝ) {S₀ Sw : Matrix n n ℝ} (hS₀ : S₀.PosDef) (hSw : Sw.PosSemidef) :
    let Ω := Option ℕ → EuclideanSpace ℝ n
    let P : Measure Ω := Measure.infinitePi (fun i : Option ℕ ↦
      Option.elim i (multivariateGaussian (WithLp.toLp 2 μ₀) S₀)
        (fun _ ↦ multivariateGaussian 0 Sw))
    let x₀ : Ω → n → ℝ := fun ω ↦ (ω none).ofLp
    let w : ℕ → Ω → n → ℝ := fun k ω ↦ (ω (some k)).ofLp
    IsProbabilityMeasure P ∧ Assumption1 P μ₀ S₀ Sw x₀ w := by
  intro Ω P x₀ w
  have : ∀ i : Option ℕ, IsProbabilityMeasure (Option.elim i
      (multivariateGaussian (WithLp.toLp 2 μ₀) S₀) (fun _ ↦ multivariateGaussian 0 Sw)) := by
    rintro (_ | k) <;> dsimp <;> infer_instance
  refine ⟨inferInstance,
    (PiLp.continuous_ofLp 2 _).measurable.comp (measurable_pi_apply _),
    fun _ ↦ (PiLp.continuous_ofLp 2 _).measurable.comp (measurable_pi_apply _),
    hS₀, hSw, ?_, ?_, ?_⟩
  · simpa [x₀, P] using Measure.infinitePi_map_eval (fun i : Option ℕ ↦ Option.elim i
      (multivariateGaussian (WithLp.toLp 2 μ₀) S₀) (fun _ ↦ multivariateGaussian 0 Sw)) none
  · intro k; simpa [w, P] using Measure.infinitePi_map_eval (fun i : Option ℕ ↦ Option.elim i
      (multivariateGaussian (WithLp.toLp 2 μ₀) S₀) (fun _ ↦ multivariateGaussian 0 Sw)) (some k)
  · have hraw := iIndepFun_infinitePi (P := fun i : Option ℕ ↦ Option.elim i
        (multivariateGaussian (WithLp.toLp 2 μ₀) S₀) (fun _ ↦ multivariateGaussian 0 Sw))
      (X := fun (_ : Option ℕ) (z : EuclideanSpace ℝ n) ↦ z.ofLp)
      (fun _ ↦ (PiLp.continuous_ofLp 2 _).measurable)
    have hfun : (fun (i : Option ℕ) (ω : Ω) ↦ (ω i).ofLp) =
        fun (i : Option ℕ) (ω : Ω) ↦ Option.elim i (x₀ ω) (fun k ↦ w k ω) := by
      funext i ω; cases i <;> rfl
    rwa [← hfun]

private lemma exists_assumption1_type0_one_zero {n : Type*} [Fintype n] [DecidableEq n]
    (μ₀ : n → ℝ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ),
      Assumption1 P μ₀ (1 : Matrix n n ℝ) (0 : Matrix n n ℝ) x₀ w := by
  let d : ℕ := Fintype.card n
  let φ : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ n :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Fintype.equivFin n).symm
  let Ω : Type := Option ℕ → EuclideanSpace ℝ (Fin d)
  let μFam : Option ℕ → Measure (EuclideanSpace ℝ (Fin d)) := fun i ↦
    Option.elim i (stdGaussian (EuclideanSpace ℝ (Fin d))) (fun _ ↦ Measure.dirac 0)
  have : ∀ i : Option ℕ, IsProbabilityMeasure (μFam i) := by
    rintro (_ | k) <;> dsimp [μFam] <;> infer_instance
  let P : Measure Ω := Measure.infinitePi μFam
  let x₀ : Ω → n → ℝ := fun ω ↦ (WithLp.toLp 2 μ₀ + φ (ω none)).ofLp
  let w : ℕ → Ω → n → ℝ := fun k ω ↦ (φ (ω (some k))).ofLp
  have hx₀_law : P.map (fun ω ↦ WithLp.toLp 2 (x₀ ω)) =
      multivariateGaussian (WithLp.toLp 2 μ₀) (1 : Matrix n n ℝ) := by
    let shift : EuclideanSpace ℝ n → EuclideanSpace ℝ n := fun z ↦ WithLp.toLp 2 μ₀ + z
    have hshift : Measurable shift := (continuous_const.add continuous_id).measurable
    have hcomp : (fun ω : Ω ↦ WithLp.toLp 2 (x₀ ω)) = shift ∘ (φ ∘ fun ω : Ω ↦ ω none) := by
      ext ω i; rfl
    have hstd : P.map (φ ∘ fun ω : Ω ↦ ω none) = stdGaussian (EuclideanSpace ℝ n) := by
      rw [← Measure.map_map φ.continuous.measurable (measurable_pi_apply (none : Option ℕ)),
        Measure.infinitePi_map_eval μFam none]
      exact stdGaussian_map φ
    rw [hcomp, ← Measure.map_map hshift
      (φ.continuous.measurable.comp (measurable_pi_apply (none : Option ℕ))), hstd]
    simp [shift, multivariateGaussian]
  have hw_law : ∀ k, P.map (fun ω ↦ WithLp.toLp 2 (w k ω)) =
      multivariateGaussian 0 (0 : Matrix n n ℝ) := fun k ↦ by
    have hcomp : (fun ω : Ω ↦ WithLp.toLp 2 (w k ω)) = φ ∘ (fun ω : Ω ↦ ω (some k)) := by
      ext ω i; rfl
    rw [hcomp, ← Measure.map_map φ.continuous.measurable (measurable_pi_apply (some k : Option ℕ)),
      Measure.infinitePi_map_eval μFam (some k)]
    simp [μFam, Measure.map_dirac' φ.continuous.measurable, multivariateGaussian]
  have hind : iIndepFun (fun i : Option ℕ ↦ fun ω ↦ Option.elim i (x₀ ω) (fun k ↦ w k ω)) P := by
    let g : Option ℕ → EuclideanSpace ℝ (Fin d) → (n → ℝ)
      | none => fun z ↦ (WithLp.toLp 2 μ₀ + φ z).ofLp
      | some _ => fun z ↦ (φ z).ofLp
    have hg : ∀ i, Measurable (g i) := by
      rintro (_ | k)
      · exact (PiLp.continuous_ofLp 2 _).measurable.comp
          (continuous_const.add φ.continuous).measurable
      · exact (PiLp.continuous_ofLp 2 _).measurable.comp φ.continuous.measurable
    have hraw := iIndepFun_infinitePi (P := μFam) (X := g) hg
    have hfun : (fun i ω ↦ g i (ω i)) = fun i ω ↦ Option.elim i (x₀ ω) (fun k ↦ w k ω) := by
      funext i ω; cases i <;> rfl
    rwa [← hfun]
  exact ⟨Ω, inferInstance, P, inferInstance, x₀, w,
    ⟨(PiLp.continuous_ofLp 2 _).measurable.comp ((continuous_const.add φ.continuous).measurable.comp
        (measurable_pi_apply (none : Option ℕ))),
      fun k ↦ (PiLp.continuous_ofLp 2 _).measurable.comp
        (φ.continuous.measurable.comp (measurable_pi_apply (some k : Option ℕ))),
      Matrix.PosDef.one, Matrix.PosSemidef.zero, hx₀_law, hw_law, hind⟩⟩

section MomentExtraction

variable {Ω n m : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable [Fintype n] [DecidableEq n]
variable {μ₀ : n → ℝ} {S₀ Sw : Matrix n n ℝ} {x₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ}

/-- Under `Assumption1`, every coordinate of `x₀` belongs to $L^2(P)$. -/
theorem memLp_two_x₀ (hA1 : Assumption1 P μ₀ S₀ Sw x₀ w) (i : n) : MemLp (fun ω ↦ x₀ ω i) 2 P :=
  (moments_of_law_multivariateGaussian hA1.measurable_x₀ hA1.posDef_S₀.posSemidef hA1.law_x₀).1 i

/-- Under `Assumption1`, every coordinate of `w k` belongs to $L^2(P)$. -/
theorem memLp_two_w (hA1 : Assumption1 P μ₀ S₀ Sw x₀ w) (k : ℕ) (i : n) :
    MemLp (fun ω ↦ w k ω i) 2 P :=
  (moments_of_law_multivariateGaussian (hA1.measurable_w k) hA1.posSemidef_Sw (hA1.law_w k)).1 i

/-- Under `Assumption1`, `vecMean P x₀ = μ₀`. -/
theorem vecMean_x₀_eq (hA1 : Assumption1 P μ₀ S₀ Sw x₀ w) : vecMean P x₀ = μ₀ :=
  (moments_of_law_multivariateGaussian hA1.measurable_x₀ hA1.posDef_S₀.posSemidef hA1.law_x₀).2.1

/-- Under `Assumption1`, `vecMean P (w k) = 0` for every `k`. -/
theorem vecMean_w_eq (hA1 : Assumption1 P μ₀ S₀ Sw x₀ w) (k : ℕ) : vecMean P (w k) = 0 :=
  (moments_of_law_multivariateGaussian (hA1.measurable_w k) hA1.posSemidef_Sw (hA1.law_w k)).2.1

/-- Under `Assumption1`, `vecCov P x₀ = S₀`. -/
theorem vecCov_x₀_eq (hA1 : Assumption1 P μ₀ S₀ Sw x₀ w) : vecCov P x₀ = S₀ :=
  (moments_of_law_multivariateGaussian hA1.measurable_x₀ hA1.posDef_S₀.posSemidef hA1.law_x₀).2.2.1

/-- Under `Assumption1`, `vecCov P (w k) = Sw` for every `k`. -/
theorem vecCov_w_eq (hA1 : Assumption1 P μ₀ S₀ Sw x₀ w) (k : ℕ) : vecCov P (w k) = Sw :=
  (moments_of_law_multivariateGaussian (hA1.measurable_w k) hA1.posSemidef_Sw (hA1.law_w k)).2.2.1

/-- Under `Assumption1`, `vecSecondMoment P x₀ = S₀ + Matrix.vecMulVec μ₀ μ₀`. -/
theorem vecSecondMoment_x₀_eq (hA1 : Assumption1 P μ₀ S₀ Sw x₀ w) :
    vecSecondMoment P x₀ = S₀ + Matrix.vecMulVec μ₀ μ₀ :=
  (moments_of_law_multivariateGaussian hA1.measurable_x₀ hA1.posDef_S₀.posSemidef hA1.law_x₀).2.2.2

/-- Under `Assumption1`, `vecSecondMoment P x₀` is strictly positive definite. -/
theorem posDef_vecSecondMoment_x₀ (hA1 : Assumption1 P μ₀ S₀ Sw x₀ w) :
    (vecSecondMoment P x₀).PosDef := by
  rw [vecSecondMoment_x₀_eq hA1]
  exact hA1.posDef_S₀.add_posSemidef
    (by simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star μ₀)

/-- Under `Assumption1`, `vecSecondMoment P (w k) = Sw` for every `k`. -/
theorem vecSecondMoment_w_eq (hA1 : Assumption1 P μ₀ S₀ Sw x₀ w) (k : ℕ) :
    vecSecondMoment P (w k) = Sw := by
  simpa using (moments_of_law_multivariateGaussian (hA1.measurable_w k)
    hA1.posSemidef_Sw (hA1.law_w k)).2.2.2

/-- Under `Assumption1`, `vecSecondMoment P (w k)` is positive semidefinite. -/
theorem posSemidef_vecSecondMoment_w (hA1 : Assumption1 P μ₀ S₀ Sw x₀ w) (k : ℕ) :
    (vecSecondMoment P (w k)).PosSemidef := by
  rw [vecSecondMoment_w_eq hA1 k]; exact hA1.posSemidef_Sw

omit [MeasurableSpace Ω] [DecidableEq n] in
private lemma exists_unforcedState_factor {F : Matrix n n ℝ} (k : ℕ) :
    ∃ g : ((insert none ((Finset.range k).image some) : Finset (Option ℕ)) → n → ℝ) → n → ℝ,
      Measurable g ∧ ∀ (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ) (ω : Ω),
        unforcedState F x₀ w k ω = g (fun i ↦ Option.elim i.1 (x₀ ω) (fun j ↦ w j ω)) := by
  induction k with
  | zero =>
    refine ⟨fun v ↦ v ⟨none, Finset.mem_insert_self _ _⟩, measurable_pi_apply _, fun _ _ _ ↦ rfl⟩
  | succ k ih =>
    obtain ⟨gk, hgk_meas, hgk_eq⟩ := ih
    let Sk : Finset (Option ℕ) := insert none ((Finset.range k).image some)
    let Ssucc : Finset (Option ℕ) := insert none ((Finset.range (k + 1)).image some)
    have hsub : ∀ i : Sk, i.1 ∈ Ssucc := fun i ↦ by
      rcases Finset.mem_insert.mp i.2 with h0 | h1
      · rw [h0]; exact Finset.mem_insert_self _ _
      · obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp h1; rw [← hjeq]
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem some
          (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))))
    have hk_mem : some k ∈ Ssucc := Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem some (Finset.mem_range.mpr (Nat.lt_succ_self k)))
    let gsucc : (Ssucc → n → ℝ) → n → ℝ :=
      fun v ↦ F *ᵥ gk (fun i ↦ v ⟨i.1, hsub i⟩) + v ⟨some k, hk_mem⟩
    have hproj : Measurable (fun (v : Ssucc → n → ℝ) (i : Sk) ↦ v ⟨i.1, hsub i⟩) :=
      Measurable.of_eval fun i ↦ measurable_pi_apply (⟨i.1, hsub i⟩ : Ssucc)
    refine ⟨gsucc, ((continuous_mulVec F).measurable.comp (hgk_meas.comp hproj)).add
      (measurable_pi_apply (⟨some k, hk_mem⟩ : Ssucc)), fun x₀ w ω ↦ ?_⟩
    simp only [unforcedState_succ, gsucc]; rw [← hgk_eq x₀ w ω]; rfl

omit [IsProbabilityMeasure P] in
/-- Under `Assumption1`, `closedLoopState A B L x₀ w k` is independent of `w l` whenever `k ≤ l`. -/
theorem indepFun_closedLoopState_w_of_le [Fintype m] (hA1 : Assumption1 P μ₀ S₀ Sw x₀ w)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (L : Matrix m n ℝ) {k l : ℕ} (hkl : k ≤ l) :
    IndepFun (closedLoopState A B L x₀ w k) (w l) P := by
  let S : Finset (Option ℕ) := insert none ((Finset.range k).image some)
  let T : Finset (Option ℕ) := {some l}
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_singleton_right]; intro hmem
    rcases Finset.mem_insert.mp hmem with h0 | h1
    · cases h0
    · obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp h1
      have : j = l := Option.some.inj hjeq; have hjlt : j < k := Finset.mem_range.mp hj; omega
  let ξ : Option ℕ → Ω → n → ℝ := fun i ω ↦ Option.elim i (x₀ ω) (fun j ↦ w j ω)
  have hξ_meas : ∀ i, Measurable (ξ i) := by
    rintro (_ | j) <;> [exact hA1.measurable_x₀; exact hA1.measurable_w j]
  obtain ⟨g, hg_meas, hg_eq⟩ := exists_unforcedState_factor (Ω := Ω) (F := A + B * L) k
  have hcl_eq : closedLoopState A B L x₀ w k = g ∘ (fun ω (i : S) ↦ ξ i.1 ω) := by
    ext ω r; rw [closedLoopState_eq_unforcedState, hg_eq x₀ w ω]; rfl
  rw [hcl_eq, show w l = (fun u : T → n → ℝ ↦ u ⟨some l, Finset.mem_singleton_self _⟩) ∘
      (fun ω (i : T) ↦ ξ i.1 ω) from rfl]
  exact (hA1.indep.indepFun_finset S T hdisj hξ_meas).comp hg_meas (measurable_pi_apply _)

omit [IsProbabilityMeasure P] in
/-- Under `Assumption1`, `closedLoopState A B L x₀ w k` is independent of `w k` at every step
`k`. -/
theorem indepFun_closedLoopState_w [Fintype m] (hA1 : Assumption1 P μ₀ S₀ Sw x₀ w)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (L : Matrix m n ℝ) (k : ℕ) :
    IndepFun (closedLoopState A B L x₀ w k) (w k) P :=
  indepFun_closedLoopState_w_of_le hA1 A B L le_rfl

/-- Mean vector of `closedLoopState A B L x₀ w k` under `Assumption1`:
$\mathbb{E}[x_k] = (A + B L)^k \mu_0$. -/
theorem vecMean_closedLoopState [Fintype m] (hA1 : Assumption1 P μ₀ S₀ Sw x₀ w)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (L : Matrix m n ℝ) (k : ℕ) :
    vecMean P (closedLoopState A B L x₀ w k) = (A + B * L) ^ k *ᵥ μ₀ := by
  induction k with
  | zero => simp [vecMean_x₀_eq hA1]
  | succ k ih =>
    have hxk := memLp_two_closedLoopState A B L (memLp_two_x₀ hA1) (memLp_two_w hA1) k
    rw [show closedLoopState A B L x₀ w (k + 1) =
        fun ω ↦ (A + B * L) *ᵥ closedLoopState A B L x₀ w k ω + w k ω from rfl,
      vecMean_add (fun i ↦ (memLp_mulVec (A + B * L) hxk i).integrable (by simp))
        (fun i ↦ (memLp_two_w hA1 k i).integrable (by simp)),
      vecMean_mulVec (A + B * L) (fun i ↦ (hxk i).integrable (by simp)),
      ih, vecMean_w_eq hA1 k, add_zero, Matrix.mulVec_mulVec, ← pow_succ']

private lemma vecSecondMoment_closedLoopState_of_moments [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (L : Matrix m n ℝ)
    {Sw : Matrix n n ℝ} {x_init : Ω → n → ℝ} {w_tail : ℕ → Ω → n → ℝ}
    (hx_mem : ∀ i, MemLp (fun ω ↦ x_init ω i) 2 P)
    (hw_mem : ∀ j i, MemLp (fun ω ↦ w_tail j ω i) 2 P)
    (hw_mean : ∀ j, vecMean P (w_tail j) = 0) (hw_sec : ∀ j, vecSecondMoment P (w_tail j) = Sw)
    (hxw : ∀ j, IsVecUncorrelated P x_init (w_tail j))
    (hww : ∀ j l, j ≠ l → IsVecUncorrelated P (w_tail j) (w_tail l)) (k : ℕ) :
    vecSecondMoment P (closedLoopState A B L x_init w_tail k) =
      (A + B * L) ^ k * vecSecondMoment P x_init * ((A + B * L) ^ k)ᵀ +
        ∑ j ∈ Finset.range k, (A + B * L) ^ j * Sw * ((A + B * L) ^ j)ᵀ := by
  let F : Matrix n n ℝ := A + B * L
  have hcl_unc : ∀ j l, j ≤ l →
      IsVecUncorrelated P (closedLoopState A B L x_init w_tail j) (w_tail l) := by
    intro j; induction j with
    | zero => exact fun l _ ↦ hxw l
    | succ j ih =>
      intro l hjl; have hxj := memLp_two_closedLoopState A B L hx_mem hw_mem j
      exact isVecUncorrelated_add_left (memLp_mulVec F hxj) (hw_mem j) (hw_mem l)
        (isVecUncorrelated_mulVec_left hxj (hw_mem l) (ih l (Nat.le_of_succ_le hjl)) F)
        (hww j l (Nat.ne_of_lt hjl))
  induction k with
  | zero => simp
  | succ k ih =>
    have hxk := memLp_two_closedLoopState A B L hx_mem hw_mem k
    have hadd := vecSecondMoment_add_of_isVecUncorrelated_of_vecMean_eq_zero
      (memLp_mulVec F hxk) (hw_mem k)
      (isVecUncorrelated_mulVec_left hxk (hw_mem k) (hcl_unc k k le_rfl) F) (hw_mean k)
    change vecSecondMoment P (fun ω ↦ F *ᵥ closedLoopState A B L x_init w_tail k ω +
      w_tail k ω) = _
    rw [hadd, vecSecondMoment_mulVec F hxk, hw_sec k, ih,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul]
    have hlead : F * (F ^ k * vecSecondMoment P x_init * (F ^ k)ᵀ) * Fᵀ =
        F ^ (k + 1) * vecSecondMoment P x_init * (F ^ (k + 1))ᵀ := by
      rw [pow_succ' F k, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    have hsum : (∑ j ∈ Finset.range k, F * (F ^ j * Sw * (F ^ j)ᵀ) * Fᵀ) + Sw =
        ∑ j ∈ Finset.range (k + 1), F ^ j * Sw * (F ^ j)ᵀ := by
      rw [Finset.sum_range_succ', pow_zero, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_succ' F j, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    rw [hlead, add_assoc, hsum]

/-- Raw second-moment matrix of `closedLoopState A B L x₀ w k` under `Assumption1`:
$\mathbb{E}[x_k x_k^\top] = (A + B L)^k \mathbb{E}[x_0 x_0^\top] ((A + B L)^k)^\top +
\sum_{j=0}^{k-1} (A + B L)^j S_w ((A + B L)^j)^\top$. -/
theorem vecSecondMoment_closedLoopState [Fintype m] (hA1 : Assumption1 P μ₀ S₀ Sw x₀ w)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (L : Matrix m n ℝ) (k : ℕ) :
    vecSecondMoment P (closedLoopState A B L x₀ w k) =
      (A + B * L) ^ k * vecSecondMoment P x₀ * ((A + B * L) ^ k)ᵀ +
        ∑ j ∈ Finset.range k, (A + B * L) ^ j * Sw * ((A + B * L) ^ j)ᵀ :=
  vecSecondMoment_closedLoopState_of_moments A B L (memLp_two_x₀ hA1) (memLp_two_w hA1)
    (vecMean_w_eq hA1) (vecSecondMoment_w_eq hA1)
    (fun j ↦ (hA1.indep.indepFun (i := none) (j := some j) (by simp)).isVecUncorrelated
      (memLp_two_x₀ hA1) (memLp_two_w hA1 j))
    (fun j l hjl ↦ (hA1.indep.indepFun (i := some j) (j := some l)
      (fun h ↦ hjl (Option.some.inj h))).isVecUncorrelated
      (memLp_two_w hA1 j) (memLp_two_w hA1 l)) k

/-- Mean vector of `unforcedState A x₀ w k` under `Assumption1`: $\mathbb{E}[x_k] = A^k \mu_0$. -/
theorem vecMean_unforcedState (hA1 : Assumption1 P μ₀ S₀ Sw x₀ w)
    (A : Matrix n n ℝ) (k : ℕ) : vecMean P (unforcedState A x₀ w k) = A ^ k *ᵥ μ₀ := by
  simpa using vecMean_closedLoopState hA1 A (0 : Matrix n (Fin 0) ℝ) 0 k

/-- Raw second-moment matrix of `unforcedState A x₀ w k` under `Assumption1`:
$\mathbb{E}[x_k x_k^\top] = A^k \mathbb{E}[x_0 x_0^\top] (A^k)^\top +
\sum_{j=0}^{k-1} A^j S_w (A^j)^\top$. -/
theorem vecSecondMoment_unforcedState (hA1 : Assumption1 P μ₀ S₀ Sw x₀ w)
    (A : Matrix n n ℝ) (k : ℕ) :
    vecSecondMoment P (unforcedState A x₀ w k) =
      A ^ k * vecSecondMoment P x₀ * (A ^ k)ᵀ +
        ∑ j ∈ Finset.range k, A ^ j * Sw * (A ^ j)ᵀ := by
  simpa using vecSecondMoment_closedLoopState hA1 A (0 : Matrix n (Fin 0) ℝ) 0 k

end MomentExtraction

end GaussianAssumptions

/-! ### 3. Mean-Square Stability (MSS) and Lemma 1 -/

section MeanSquareStability

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Mean-square stability (MSS) of the unforced system $x_{k+1} = A x_k + w_k$: for every
$S_w \succeq 0$, there exist $\mu \in \mathbb{R}^n$ and $X \in \mathbb{R}^{n \times n}$,
independent of the initial state $x_0$ and probability space realizing `Assumption1`, such that
$\mathbb{E}[x_k] \to \mu$ and $\mathbb{E}[x_k x_k^\top] \to X$ as $k \to \infty$. -/
@[expose] def IsMSS (A : Matrix n n ℝ) : Prop :=
  ∀ Sw : Matrix n n ℝ, Sw.PosSemidef →
    ∃ (μ : n → ℝ) (X : Matrix n n ℝ),
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (μ₀ : n → ℝ) (S₀ : Matrix n n ℝ) (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ),
        Assumption1 P μ₀ S₀ Sw x₀ w →
          Tendsto (fun k ↦ vecMean P (unforcedState A x₀ w k)) atTop (𝓝 μ) ∧
          Tendsto (fun k ↦ vecSecondMoment P (unforcedState A x₀ w k)) atTop (𝓝 X)

/-- Definitional unfolding of `IsMSS A`. -/
theorem isMSS_def (A : Matrix n n ℝ) : IsMSS A = ∀ Sw : Matrix n n ℝ, Sw.PosSemidef →
    ∃ (μ : n → ℝ) (X : Matrix n n ℝ), ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (μ₀ : n → ℝ) (S₀ : Matrix n n ℝ) (x₀ : Ω → n → ℝ)
      (w : ℕ → Ω → n → ℝ), Assumption1 P μ₀ S₀ Sw x₀ w →
        Tendsto (fun k ↦ vecMean P (unforcedState A x₀ w k)) atTop (𝓝 μ) ∧
        Tendsto (fun k ↦ vecSecondMoment P (unforcedState A x₀ w k)) atTop (𝓝 X) := rfl

/-- Equivalence characterizing `IsMSS A`. -/
@[simp, grind =] lemma isMSS_iff {A : Matrix n n ℝ} : IsMSS A ↔
    ∀ Sw : Matrix n n ℝ, Sw.PosSemidef → ∃ (μ : n → ℝ) (X : Matrix n n ℝ),
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (μ₀ : n → ℝ) (S₀ : Matrix n n ℝ) (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ),
        Assumption1 P μ₀ S₀ Sw x₀ w →
          Tendsto (fun k ↦ vecMean P (unforcedState A x₀ w k)) atTop (𝓝 μ) ∧
          Tendsto (fun k ↦ vecSecondMoment P (unforcedState A x₀ w k)) atTop (𝓝 X) := Iff.rfl

/-- **Equivalence of MSS and Schur stability**: the unforced stochastic system is mean-square
stable if and only if $A$ is Schur stable ($A^k \to 0$). -/
theorem isMSS_iff_isSchurStable {A : Matrix n n ℝ} : IsMSS A ↔ A.IsSchurStable := by
  refine ⟨fun hmms ↦ ?_, fun hA Sw hSw ↦ ?_⟩
  · obtain ⟨_, X, hlim⟩ := hmms 0 Matrix.PosSemidef.zero
    obtain ⟨Ω₀, _, P₀, _, x₀0, w₀, hA1_0⟩ := exists_assumption1_type0_one_zero (n := n) 0
    have h0' : Tendsto (fun k ↦ A ^ k * (A ^ k)ᵀ) atTop (𝓝 X) :=
      (hlim Ω₀ P₀ 0 1 x₀0 w₀ hA1_0).2.congr fun k ↦ by
        rw [vecSecondMoment_unforcedState hA1_0, vecSecondMoment_x₀_eq hA1_0]; simp
    rw [Matrix.isSchurStable_iff, tendsto_matrix_iff]; intro i j
    obtain ⟨Ωj, _, Pj, _, x₀j, wj, hA1_j⟩ :=
      exists_assumption1_type0_one_zero (n := n) (Pi.single j 1)
    have hj' : Tendsto (fun k ↦ A ^ k * (A ^ k)ᵀ +
        A ^ k * Matrix.vecMulVec (Pi.single j 1) (Pi.single j 1) * (A ^ k)ᵀ) atTop (𝓝 X) :=
      (hlim Ωj Pj (Pi.single j 1) 1 x₀j wj hA1_j).2.congr fun k ↦ by
        rw [vecSecondMoment_unforcedState hA1_j, vecSecondMoment_x₀_eq hA1_j]
        simp [Matrix.mul_add, Matrix.add_mul]
    have hii := (tendsto_matrix_iff.mp (by simpa using hj'.sub h0')) i i
    have hsq : Tendsto (fun k : ℕ ↦ ((A ^ k) i j) ^ 2) atTop (𝓝 0) := hii.congr fun k ↦ by
      simp [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.single_apply, ← Matrix.transpose_pow, sq]
    have habs : Tendsto (fun k : ℕ ↦ |(A ^ k) i j|) atTop (𝓝 0) := by
      have h := (Real.continuous_sqrt.tendsto 0).comp hsq; rw [Real.sqrt_zero] at h
      exact h.congr fun k ↦ Real.sqrt_sq_eq_abs _
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using habs)
  · refine ⟨0, Matrix.steinSeries Aᵀ Sw, fun Ω _ P _ μ₀ S₀ x₀ w hA1 ↦ ?_⟩
    have hA_lim : Tendsto (fun k : ℕ ↦ A ^ k) atTop (𝓝 0) := Matrix.isSchurStable_iff.mp hA
    have hAt_lim : Tendsto (fun k : ℕ ↦ (A ^ k)ᵀ) atTop (𝓝 0) := by
      simpa only [Function.comp_def, id_eq, Matrix.transpose_zero] using
        (continuous_id.matrix_transpose.tendsto 0).comp hA_lim
    refine ⟨?_, ?_⟩
    · have hmul : Tendsto (fun k ↦ (A ^ k) *ᵥ μ₀) atTop (𝓝 0) := by
        simpa only [Function.comp_def, Matrix.zero_mulVec] using
          ((continuous_pi fun i ↦ show Continuous (fun M : Matrix n n ℝ ↦ (M *ᵥ μ₀) i) by
            simp only [Matrix.mulVec, dotProduct]; fun_prop).tendsto 0).comp hA_lim
      exact hmul.congr fun k ↦ (vecMean_unforcedState hA1 A k).symm
    · have hX₀ : Tendsto (fun k ↦ A ^ k * vecSecondMoment P x₀ * (A ^ k)ᵀ) atTop (𝓝 0) := by
        simpa using (hA_lim.mul_const (vecSecondMoment P x₀)).mul hAt_lim
      have hsum : Tendsto (fun k ↦ ∑ j ∈ Finset.range k, A ^ j * Sw * (A ^ j)ᵀ) atTop
          (𝓝 (Matrix.steinSeries Aᵀ Sw)) :=
        (hA.transpose.hasSum_steinSeries Sw).tendsto_sum_nat.congr fun k ↦
          Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.transpose_transpose, Matrix.transpose_pow]
      simpa using (hX₀.add hsum).congr fun k ↦ (vecSecondMoment_unforcedState hA1 A k).symm

/-- **Spectral radius characterization of MSS**: on a nonempty state dimension `n`, `IsMSS A`
holds if and only if $\rho(A) < 1$. -/
theorem isMSS_iff_spectralRadius_lt_one [Nonempty n] {A : Matrix n n ℝ} :
    IsMSS A ↔ spectralRadius ℂ (A.map Complex.ofRealHom) < 1 :=
  isMSS_iff_isSchurStable.trans Matrix.isSchurStable_iff_spectralRadius_lt_one

/-- `L` is an admissible gain for `(A, B)` (`IsAdmissibleGain A B L`) iff the closed-loop system
matrix `A + B * L` is mean-square stable. -/
theorem isAdmissibleGain_iff_isMSS {m : Type*} [Fintype m] {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} {L : Matrix m n ℝ} : IsAdmissibleGain A B L ↔ IsMSS (A + B * L) := by
  rw [isAdmissibleGain_iff, isMSS_iff_isSchurStable]

/-- **Discounted Stein sufficiency**: if `r ∈ (0, 1)`, `Z ≻ 0`, `S ≻ 0` satisfy
`r • (Aᵀ * S * A) + Z = S`, and `(1 - r) * λ_max(Aᵀ S A) < λ_min(Z)` (in product form, avoiding
division by `0` when `Aᵀ S A = 0`), then `A.IsSchurStable` (equivalently `IsMSS A`). -/
theorem isSchurStable_of_discountedStein_bound [Nonempty n]
    {A Z S : Matrix n n ℝ} {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hZ : Z.PosDef) (hS : S.PosDef)
    (heq : r • (Aᵀ * S * A) + Z = S)
    (hASA : (Aᵀ * S * A).PosSemidef :=
      Matrix.conjTranspose_eq_transpose_of_trivial (A := A) ▸
        hS.posSemidef.conjTranspose_mul_mul_same A)
    (hbound : (1 - r) * hASA.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ <
      hZ.isHermitian.eigenvalues₀ ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) :
    A.IsSchurStable := by
  let Q : Matrix n n ℝ := Z - (1 - r) • (Aᵀ * S * A)
  have hQ_herm : Q.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr
    (hZ.isHermitian.isSymm.sub (hASA.isHermitian.isSymm.smul (1 - r)))
  have hQ_pos : Q.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hQ_herm fun x hx ↦ ?_
    let v : EuclideanSpace ℝ n := WithLp.toLp 2 x
    have hv_sq : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr fun hv0 ↦
      hx (funext fun i ↦ congrArg (fun z : EuclideanSpace ℝ n ↦ z i) hv0))
    have hZ_ray := hZ.isHermitian.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin v
    have hASA_ray := hASA.isHermitian.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq v
    have hZ_ip : ⟪v, Z.toEuclideanLin v⟫_ℝ = x ⬝ᵥ (Z *ᵥ x) := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, v]; exact dotProduct_comm _ _
    have hASA_ip : ⟪v, (Aᵀ * S * A).toEuclideanLin v⟫_ℝ = x ⬝ᵥ ((Aᵀ * S * A) *ᵥ x) := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, v]; exact dotProduct_comm _ _
    rw [hZ_ip] at hZ_ray; rw [hASA_ip] at hASA_ray
    have hASA_mul := mul_le_mul_of_nonneg_left hASA_ray (sub_pos.mpr hr.2).le
    rw [show star x ⬝ᵥ (Q *ᵥ x) = x ⬝ᵥ (Z *ᵥ x) - (1 - r) * (x ⬝ᵥ ((Aᵀ * S * A) *ᵥ x)) by
      simp [Q, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul]]
    have hgap := mul_lt_mul_of_pos_right hbound hv_sq; linarith
  have hstein : Matrix.steinLinearMap A S = Q := by
    rw [Matrix.steinLinearMap_apply]; ext i j; have hij := congrFun (congrFun heq i) j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Q, Matrix.sub_apply] at hij ⊢
    linarith
  exact Matrix.isSchurStable_iff_exists_posDef_steinLinearMap.mpr ⟨S, Q, hS, hQ_pos, hstein⟩

/-- **Discounted Stein necessity for `r` close to `1`**: if `A.IsSchurStable` and `n` is
nonempty, then for any `Z ≻ 0`, there exists `r₀ < 1` such that for every `r ∈ (r₀, 1)`, `0 < r`
and there exists a unique `S` solving `r • (Aᵀ * S * A) + Z = S`, with `S ≻ 0` and
`(1 - r) * λ_max(Aᵀ S A) < λ_min(Z)`. -/
theorem exists_near_one_discountedStein_bound_of_isSchurStable [Nonempty n]
    {A Z : Matrix n n ℝ} (hA : A.IsSchurStable) (hZ : Z.PosDef) :
    ∃ r₀ < (1 : ℝ), ∀ r ∈ Set.Ioo r₀ 1,
      0 < r ∧ ∃ (S : Matrix n n ℝ) (hS : S.PosDef),
        r • (Aᵀ * S * A) + Z = S ∧
        (∀ S' : Matrix n n ℝ, r • (Aᵀ * S' * A) + Z = S' → S' = S) ∧
        (1 - r) * (Matrix.conjTranspose_eq_transpose_of_trivial (A := A) ▸
          hS.posSemidef.conjTranspose_mul_mul_same A).isHermitian.eigenvalues₀
            ⟨0, Fintype.card_pos⟩ <
          hZ.isHermitian.eigenvalues₀
            ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  let S₁ : Matrix n n ℝ := Matrix.steinSeries A Z
  let M : ℝ := (Aᵀ * S₁ * A).trace
  have hM_nonneg : 0 ≤ M :=
    (posSemidef_transpose_mul_mul A (hA.posSemidef_steinSeries hZ.posSemidef)).trace_nonneg
  let zMin : ℝ := hZ.isHermitian.eigenvalues₀
    ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hzMin_pos : 0 < zMin := by
    dsimp only [zMin]; rw [← hZ.isHermitian.eigenvalues_apply_equivOfCardEq]
    exact hZ.eigenvalues_pos _
  refine ⟨max 0 (1 - zMin / (M + 1)), max_lt zero_lt_one (by
    linarith [div_pos hzMin_pos (by linarith : 0 < M + 1)]), fun r hr ↦ ?_⟩
  have hr_pos : 0 < r := lt_of_le_of_lt (le_max_left _ _) hr.1
  have hAr_stab : (√r • A).IsSchurStable := isSchurStable_smul_of_isSchurStable hA (by
    rw [abs_of_nonneg (Real.sqrt_nonneg r)]; exact Real.sqrt_le_one.mpr hr.2.le)
  let S : Matrix n n ℝ := Matrix.steinSeries (√r • A) Z
  have hS_pos : S.PosDef := hAr_stab.posDef_steinSeries hZ
  have heq_iff : ∀ S' : Matrix n n ℝ,
      r • (Aᵀ * S' * A) + Z = S' ↔ Matrix.steinLinearMap (√r • A) S' = Z := fun S' ↦ by
    rw [Matrix.steinLinearMap_apply, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, smul_smul, Real.mul_self_sqrt hr_pos.le]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> ext i j <;>
      have hij := congrFun (congrFun h i) j <;>
      simp only [Matrix.add_apply, Matrix.sub_apply] at hij ⊢ <;> linarith
  have hS_le_S₁ : (S₁ - S).PosSemidef := by
    have hsub_lim : Tendsto (fun N : ℕ ↦ (∑ k ∈ Finset.range N, Aᵀ ^ k * Z * A ^ k) -
        ∑ k ∈ Finset.range N, (√r • A)ᵀ ^ k * Z * (√r • A) ^ k) atTop (𝓝 (S₁ - S)) :=
      (hA.hasSum_steinSeries Z).tendsto_sum_nat.sub (hAr_stab.hasSum_steinSeries Z).tendsto_sum_nat
    refine isClosed_setOfPred_posSemidef.mem_of_tendsto hsub_lim (Eventually.of_forall fun N ↦ ?_)
    rw [← Finset.sum_sub_distrib]; refine Matrix.posSemidef_sum (Finset.range N) fun k _ ↦ ?_
    have hrk : (√r • A)ᵀ ^ k * Z * (√r • A) ^ k = (r ^ k) • (Aᵀ ^ k * Z * A ^ k) := by
      rw [Matrix.transpose_smul, smul_pow, smul_pow, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, ← mul_pow, Real.mul_self_sqrt hr_pos.le]
    rw [hrk, show Aᵀ ^ k * Z * A ^ k - (r ^ k) • (Aᵀ ^ k * Z * A ^ k) =
        (1 - r ^ k) • (Aᵀ ^ k * Z * A ^ k) by module, ← Matrix.transpose_pow]
    exact (posSemidef_transpose_mul_mul (A ^ k) hZ.posSemidef).smul
      (sub_nonneg.mpr (pow_le_one₀ hr_pos.le hr.2.le))
  have hASA_le_M : (Aᵀ * S * A).trace ≤ M := by
    have hdiff_tr : 0 ≤ (Aᵀ * (S₁ - S) * A).trace :=
      (posSemidef_transpose_mul_mul A hS_le_S₁).trace_nonneg
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub] at hdiff_tr; linarith
  let hASA : (Aᵀ * S * A).PosSemidef :=
    Matrix.conjTranspose_eq_transpose_of_trivial (A := A) ▸
      hS_pos.posSemidef.conjTranspose_mul_mul_same A
  have h1r_lt : 1 - r < zMin / (M + 1) := by
    have := lt_of_le_of_lt (le_max_right _ _) hr.1; linarith
  have hbound : (1 - r) * hASA.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ < zMin := by
    calc (1 - r) * hASA.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩
        ≤ (1 - r) * M := mul_le_mul_of_nonneg_left
            (hASA.eigenvalues₀_zero_le_trace.trans hASA_le_M) (sub_pos.mpr hr.2).le
      _ ≤ (1 - r) * (M + 1) := mul_le_mul_of_nonneg_left (by linarith) (sub_pos.mpr hr.2).le
      _ < (zMin / (M + 1)) * (M + 1) := mul_lt_mul_of_pos_right h1r_lt (by linarith)
      _ = zMin := div_mul_cancel₀ _ (by linarith)
  exact ⟨hr_pos, S, hS_pos, (heq_iff S).mpr (hAr_stab.steinLinearMap_steinSeries Z),
    fun S' hS' ↦ hAr_stab.eq_steinSeries_of_steinLinearMap_eq ((heq_iff S').mp hS'), hbound⟩

end MeanSquareStability

/-! ### 4. Discounted SLQ Cost Functional and Problem 1 -/

section CostAndProblem1

variable {Ω n m : Type*} [MeasurableSpace Ω] [Fintype n] [Fintype m]

/-- Infinite-horizon discounted SLQ cost functional:
$J(L, x_0) = \sum_{k=0}^{\infty} r^k \mathbb{E}[x_k^\top Q x_k + (L x_k)^\top R (L x_k)]$
along the closed-loop trajectory `closedLoopState A B L x₀ w`. -/
@[expose] noncomputable def slqCostFunctional (P : Measure Ω) (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (r : ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (x₀ : Ω → n → ℝ)
    (w : ℕ → Ω → n → ℝ) (L : Matrix m n ℝ) : ℝ :=
  ∑' k : ℕ, r ^ k * ∫ ω,
    (closedLoopState A B L x₀ w k ω ⬝ᵥ (Q *ᵥ closedLoopState A B L x₀ w k ω) +
      (L *ᵥ closedLoopState A B L x₀ w k ω) ⬝ᵥ
        (R *ᵥ (L *ᵥ closedLoopState A B L x₀ w k ω))) ∂P

/-- Definitional formula for `slqCostFunctional`. -/
theorem slqCostFunctional_def (P : Measure Ω) (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (r : ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (x₀ : Ω → n → ℝ)
    (w : ℕ → Ω → n → ℝ) (L : Matrix m n ℝ) :
    slqCostFunctional P A B r Q R x₀ w L = ∑' k : ℕ, r ^ k * ∫ ω,
      (closedLoopState A B L x₀ w k ω ⬝ᵥ (Q *ᵥ closedLoopState A B L x₀ w k ω) +
        (L *ᵥ closedLoopState A B L x₀ w k ω) ⬝ᵥ
          (R *ᵥ (L *ᵥ closedLoopState A B L x₀ w k ω))) ∂P := rfl

private lemma slqCostFunctional_eq_slqCostStein_of_moments
    {P : Measure Ω} [IsProbabilityMeasure P]
    [DecidableEq n] {A : Matrix n n ℝ} {B : Matrix n m ℝ} {r : ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {Sw : Matrix n n ℝ} {L : Matrix m n ℝ}
    {x_init : Ω → n → ℝ} {w_tail : ℕ → Ω → n → ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hL : IsDiscountAdmissibleGain A B r L)
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hSw : Sw.PosSemidef)
    (hx_mem : ∀ i, MemLp (fun ω ↦ x_init ω i) 2 P)
    (hw_mem : ∀ j i, MemLp (fun ω ↦ w_tail j ω i) 2 P)
    (hw_mean : ∀ j, vecMean P (w_tail j) = 0)
    (hw_sec : ∀ j, vecSecondMoment P (w_tail j) = Sw)
    (hxw : ∀ j, IsVecUncorrelated P x_init (w_tail j))
    (hww : ∀ j l, j ≠ l → IsVecUncorrelated P (w_tail j) (w_tail l)) :
    slqCostFunctional P A B r Q R x_init w_tail L =
      slqCostStein A B r (vecSecondMoment P x_init + (r / (1 - r)) • Sw) Q R L := by
  let F : Matrix n n ℝ := A + B * L
  let X₀ : Matrix n n ℝ := vecSecondMoment P x_init
  let W_L : Matrix n n ℝ := Q + Lᵀ * R * L
  have hW_psd : W_L.PosSemidef := hQ.add (posSemidef_transpose_mul_mul L hR.posSemidef)
  have hcl_sec : ∀ k : ℕ, vecSecondMoment P (closedLoopState A B L x_init w_tail k) =
      F ^ k * X₀ * (F ^ k)ᵀ + ∑ j ∈ Finset.range k, F ^ j * Sw * (F ^ j)ᵀ :=
    vecSecondMoment_closedLoopState_of_moments A B L hx_mem hw_mem hw_mean hw_sec hxw hww
  have hstep_eq : ∀ k : ℕ, r ^ k * ∫ ω,
      (closedLoopState A B L x_init w_tail k ω ⬝ᵥ
          (Q *ᵥ closedLoopState A B L x_init w_tail k ω) +
        (L *ᵥ closedLoopState A B L x_init w_tail k ω) ⬝ᵥ
          (R *ᵥ (L *ᵥ closedLoopState A B L x_init w_tail k ω))) ∂P =
      r ^ k * (W_L * (F ^ k * X₀ * (F ^ k)ᵀ)).trace +
        r ^ k * ∑ j ∈ Finset.range k, (W_L * (F ^ j * Sw * (F ^ j)ᵀ)).trace := by
    intro k
    have hxk := memLp_two_closedLoopState A B L hx_mem hw_mem k
    have hLxk := memLp_mulVec L hxk
    rw [integral_add (integrable_dotProduct_mulVec Q hxk) (integrable_dotProduct_mulVec R hLxk),
      integral_dotProduct_mulVec_eq_trace_vecSecondMoment Q hxk,
      integral_dotProduct_mulVec_eq_trace_vecSecondMoment R hLxk, vecSecondMoment_mulVec L hxk]
    have htr_cyc :
        (R * (L * vecSecondMoment P (closedLoopState A B L x_init w_tail k) * Lᵀ)).trace =
        (Lᵀ * R * L * vecSecondMoment P (closedLoopState A B L x_init w_tail k)).trace := by
      rw [← Matrix.mul_assoc R (L * _) Lᵀ, Matrix.trace_mul_comm _ Lᵀ]; simp only [Matrix.mul_assoc]
    rw [htr_cyc, ← Matrix.trace_add, ← Matrix.add_mul, show Q + Lᵀ * R * L = W_L from rfl,
      hcl_sec k, Matrix.mul_add, Matrix.trace_add, Matrix.mul_sum, Matrix.trace_sum, mul_add]
  let Ar : Matrix n n ℝ := √r • F
  have hAr_stab : Ar.IsSchurStable := isDiscountAdmissibleGain_iff.mp hL
  have hconj_eq : ∀ (M : Matrix n n ℝ) (k : ℕ),
      r ^ k • (F ^ k * M * (F ^ k)ᵀ) = (Arᵀ)ᵀ ^ k * M * (Arᵀ) ^ k := fun M k ↦ by
    dsimp only [Ar]
    rw [Matrix.transpose_transpose, Matrix.transpose_smul, smul_pow, smul_pow,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← mul_pow,
      Real.mul_self_sqrt hr.1.le, ← Matrix.transpose_pow]
  let trMap : Matrix n n ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦ (W_L * M).trace
      map_add' := fun M₁ M₂ ↦ by rw [Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun c M ↦ by rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; rfl }
  have htr_cont : Continuous trMap := trMap.continuous_of_finiteDimensional
  have hhasSum_X₀ : HasSum (fun k ↦ r ^ k * (W_L * (F ^ k * X₀ * (F ^ k)ᵀ)).trace)
      (W_L * Matrix.steinSeries Arᵀ X₀).trace :=
    ((hAr_stab.transpose.hasSum_steinSeries X₀).map trMap htr_cont).congr_fun fun k ↦ by
      change r ^ k * (W_L * (F ^ k * X₀ * (F ^ k)ᵀ)).trace =
        (W_L * ((Arᵀ)ᵀ ^ k * X₀ * (Arᵀ) ^ k)).trace
      rw [← hconj_eq X₀ k, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  have hhasSum_Sw : HasSum (fun j ↦ r ^ j * (W_L * (F ^ j * Sw * (F ^ j)ᵀ)).trace)
      (W_L * Matrix.steinSeries Arᵀ Sw).trace :=
    ((hAr_stab.transpose.hasSum_steinSeries Sw).map trMap htr_cont).congr_fun fun j ↦ by
      change r ^ j * (W_L * (F ^ j * Sw * (F ^ j)ᵀ)).trace =
        (W_L * ((Arᵀ)ᵀ ^ j * Sw * (Arᵀ) ^ j)).trace
      rw [← hconj_eq Sw j, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  have hc_nonneg : ∀ j : ℕ, 0 ≤ (W_L * (F ^ j * Sw * (F ^ j)ᵀ)).trace := fun j ↦
    hW_psd.trace_mul_nonneg (by
      rw [← Matrix.transpose_transpose (F ^ j)]; exact posSemidef_transpose_mul_mul (F ^ j)ᵀ hSw)
  have hhasSum_double := hasSum_discounted_double_sum hr.1.le hr.2 hc_nonneg hhasSum_Sw.summable
  rw [hhasSum_Sw.tsum_eq] at hhasSum_double
  rw [slqCostFunctional_def]; simp_rw [hstep_eq]; rw [(hhasSum_X₀.add hhasSum_double).tsum_eq]
  have hstein_add : Matrix.steinSeries Arᵀ X₀ + (r / (1 - r)) • Matrix.steinSeries Arᵀ Sw =
      Matrix.steinSeries Arᵀ (X₀ + (r / (1 - r)) • Sw) := by
    have hadd := (hAr_stab.transpose.hasSum_steinSeries X₀).add
      ((hAr_stab.transpose.hasSum_steinSeries Sw).const_smul (r / (1 - r)))
    have heq : (fun k : ℕ ↦ (Arᵀ)ᵀ ^ k * (X₀ + (r / (1 - r)) • Sw) * (Arᵀ) ^ k) =
        fun k : ℕ ↦ (Arᵀ)ᵀ ^ k * X₀ * (Arᵀ) ^ k +
          (r / (1 - r)) • ((Arᵀ)ᵀ ^ k * Sw * (Arᵀ) ^ k) := by
      ext k i j; simp [Matrix.mul_add, Matrix.add_mul]
    rw [← heq] at hadd; exact ((hAr_stab.transpose.hasSum_steinSeries _).unique hadd).symm
  rw [slqCostStein_def, ← hstein_add, Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul]

/-- Exact equality between the stochastic infinite-horizon cost `slqCostFunctional` and the
deterministic Stein SLQ cost `slqCostStein` at `M₀ = vecSecondMoment P x₀ + (r / (1 - r)) • Sw`. -/
theorem slqCostFunctional_eq_slqCostStein [DecidableEq n]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {r : ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {μ₀ : n → ℝ} {S₀ Sw : Matrix n n ℝ} {x₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ}
    {L : Matrix m n ℝ} (hA1 : Assumption1 P μ₀ S₀ Sw x₀ w)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hL : IsDiscountAdmissibleGain A B r L)
    (hQ : Q.PosSemidef) (hR : R.PosDef) :
    slqCostFunctional P A B r Q R x₀ w L =
      slqCostStein A B r (vecSecondMoment P x₀ + (r / (1 - r)) • Sw) Q R L :=
  slqCostFunctional_eq_slqCostStein_of_moments hr hL hQ hR hA1.posSemidef_Sw
    (memLp_two_x₀ hA1) (memLp_two_w hA1) (vecMean_w_eq hA1) (vecSecondMoment_w_eq hA1)
    (fun j ↦ (hA1.indep.indepFun (i := none) (j := some j) (by simp)).isVecUncorrelated
      (memLp_two_x₀ hA1) (memLp_two_w hA1 j))
    (fun j l hjl ↦ (hA1.indep.indepFun (i := some j) (j := some l)
      (fun h ↦ hjl (Option.some.inj h))).isVecUncorrelated
      (memLp_two_w hA1 j) (memLp_two_w hA1 l))

/-- **Discount-admissible optimality for every `r ∈ (0, 1)`**: under `Assumption1`,
stabilizability of `(A, B)`, detectability of `(A, CFC.sqrt Q)`, `Q succeq 0`, and `R ≻ 0`,
`L* = discountedLStar A B Q R r` is discount-admissible and uniquely minimizes
`slqCostFunctional` over all discount-admissible feedback gains, with optimal value
`tr(P* E[x₀ x₀ᵀ]) + (r / (1 - r)) tr(P* Sw)`. -/
theorem problem1_optimal_discountAdmissible [DecidableEq n] [DecidableEq m]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {r : ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {μ₀ : n → ℝ} {S₀ Sw : Matrix n n ℝ} {x₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hstab : Matrix.IsStabilizable A B) (hdet : Matrix.IsDetectable A (CFC.sqrt Q))
    (hA1 : Assumption1 P μ₀ S₀ Sw x₀ w) :
    let Pstar := discountedPStar A B Q R r
    let Lstar := discountedLStar A B Q R r
    IsDiscountAdmissibleGain A B r Lstar ∧
      slqCostFunctional P A B r Q R x₀ w Lstar =
        (Pstar * vecSecondMoment P x₀).trace + (r / (1 - r)) * (Pstar * Sw).trace ∧
      ∀ L : Matrix m n ℝ, IsDiscountAdmissibleGain A B r L →
        slqCostFunctional P A B r Q R x₀ w Lstar ≤ slqCostFunctional P A B r Q R x₀ w L ∧
        (slqCostFunctional P A B r Q R x₀ w L = slqCostFunctional P A B r Q R x₀ w Lstar ↔
          L = Lstar) := by
  intro Pstar Lstar
  have hr_ioc : r ∈ Set.Ioc (0 : ℝ) 1 := Set.Ioo_subset_Ioc_self hr
  have hLstar : IsDiscountAdmissibleGain A B r Lstar :=
    (isStabilizingDiscountedDARE_iff.mp
      (isStabilizingDiscountedDARE_discountedPStar hQ hR hstab hdet hr_ioc)).2.2
  let M₀ : Matrix n n ℝ := vecSecondMoment P x₀ + (r / (1 - r)) • Sw
  have hM₀_pos : M₀.PosDef := (posDef_vecSecondMoment_x₀ hA1).add_posSemidef
    (hA1.posSemidef_Sw.smul (div_nonneg hr.1.le (sub_nonneg.mpr hr.2.le)))
  have hM₀_eq : (Pstar * M₀).trace =
      (Pstar * vecSecondMoment P x₀).trace + (r / (1 - r)) * (Pstar * Sw).trace := by
    dsimp only [M₀]
    rw [Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  have hcost_star : slqCostFunctional P A B r Q R x₀ w Lstar =
      (Pstar * vecSecondMoment P x₀).trace + (r / (1 - r)) * (Pstar * Sw).trace := by
    rw [slqCostFunctional_eq_slqCostStein hA1 hr hLstar hQ hR,
      (slqCostStein_eq_iff hr_ioc hQ hR hstab hdet hM₀_pos hLstar).mpr rfl, hM₀_eq]
  refine ⟨hLstar, hcost_star, fun L hL ↦ ?_⟩
  rw [slqCostFunctional_eq_slqCostStein hA1 hr hL hQ hR, hcost_star, ← hM₀_eq]
  exact ⟨discountedPStar_trace_le_slqCostStein hr_ioc hQ hR hstab hdet hM₀_pos.posSemidef hL,
    slqCostStein_eq_iff hr_ioc hQ hR hstab hdet hM₀_pos hL⟩

/-- **Admissible optimality for `r` close to `1`**: there exists `r₀ < 1` such that
for all `r ∈ (r₀, 1)`, `L* = discountedLStar A B Q R r` is mean-square stabilizing
(`IsAdmissibleGain A B L*`) and uniquely minimizes `slqCostFunctional` over all admissible gains
`IsAdmissibleGain A B`. -/
theorem problem1_optimal_admissible_near_one [DecidableEq n] [DecidableEq m]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {μ₀ : n → ℝ} {S₀ Sw : Matrix n n ℝ} {x₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hstab : Matrix.IsStabilizable A B) (hdet : Matrix.IsDetectable A (CFC.sqrt Q))
    (hA1 : Assumption1 P μ₀ S₀ Sw x₀ w) :
    ∃ r₀ < (1 : ℝ), ∀ r ∈ Set.Ioo r₀ 1,
      let Pstar := discountedPStar A B Q R r
      let Lstar := discountedLStar A B Q R r
      0 < r ∧ IsAdmissibleGain A B Lstar ∧
        slqCostFunctional P A B r Q R x₀ w Lstar =
          (Pstar * vecSecondMoment P x₀).trace + (r / (1 - r)) * (Pstar * Sw).trace ∧
        ∀ L : Matrix m n ℝ, IsAdmissibleGain A B L →
          slqCostFunctional P A B r Q R x₀ w Lstar ≤ slqCostFunctional P A B r Q R x₀ w L ∧
          (slqCostFunctional P A B r Q R x₀ w L = slqCostFunctional P A B r Q R x₀ w Lstar ↔
            L = Lstar) := by
  obtain ⟨r₁, hr₁_lt, hr₁⟩ := eventually_isAdmissibleGain_discountedLStar hQ hR hstab hdet
  refine ⟨max r₁ 0, max_lt hr₁_lt zero_lt_one, fun r hr ↦ ?_⟩
  have hr_pos : 0 < r := lt_of_le_of_lt (le_max_right _ _) hr.1
  have hr_ioo : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr_pos, hr.2⟩
  obtain ⟨_, hval, hopt⟩ := problem1_optimal_discountAdmissible hr_ioo hQ hR hstab hdet hA1
  exact ⟨hr_pos, hr₁ r ⟨lt_of_le_of_lt (le_max_left _ _) hr.1, hr.2⟩, hval,
    fun L hL ↦ hopt L (hL.isDiscountAdmissibleGain (Set.Ioo_subset_Icc_self hr_ioo))⟩

end CostAndProblem1

/-! ### 5. Value Function, Optimal Q-Function, and Lemma 2 -/

section OptimalQFunction

variable {Ω n m : Type*} [MeasurableSpace Ω] [Fintype n] [Fintype m]

/-- Cost-to-go value function $V(L, x_k) = \mathbb{E} \sum_{i=0}^\infty r^i U(x_{k+i}, L x_{k+i})$
initialized at `xk` with future noise sequence `w_tail`. -/
@[expose] noncomputable def slqValueFromState (P : Measure Ω) (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (r : ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (L : Matrix m n ℝ)
    (xk : Ω → n → ℝ) (w_tail : ℕ → Ω → n → ℝ) : ℝ :=
  slqCostFunctional P A B r Q R xk w_tail L

/-- Definitional unfolding of `slqValueFromState`. -/
theorem slqValueFromState_def (P : Measure Ω) (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (r : ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (L : Matrix m n ℝ) (xk : Ω → n → ℝ)
    (w_tail : ℕ → Ω → n → ℝ) :
    slqValueFromState P A B r Q R L xk w_tail = slqCostFunctional P A B r Q R xk w_tail L := rfl

/-- Optimal value function $V^*(x_k) = V(L^*, x_k)$ with `L* = discountedLStar A B Q R r`. -/
@[expose] noncomputable def slqOptimalValueFromState [DecidableEq m]
    (P : Measure Ω) (A : Matrix n n ℝ) (B : Matrix n m ℝ) (r : ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (xk : Ω → n → ℝ) (w_tail : ℕ → Ω → n → ℝ) : ℝ :=
  slqValueFromState P A B r Q R (discountedLStar A B Q R r) xk w_tail

/-- Definitional unfolding of `slqOptimalValueFromState`. -/
theorem slqOptimalValueFromState_def [DecidableEq m]
    (P : Measure Ω) (A : Matrix n n ℝ) (B : Matrix n m ℝ) (r : ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (xk : Ω → n → ℝ) (w_tail : ℕ → Ω → n → ℝ) :
    slqOptimalValueFromState P A B r Q R xk w_tail =
      slqValueFromState P A B r Q R (discountedLStar A B Q R r) xk w_tail := rfl

/-- Optimal Q-function $Q^*(x_k, u_k) = \mathbb{E}[x_k^\top Q x_k + u_k^\top R u_k] +
r V^*(A x_k + B u_k + w_k)$. -/
@[expose] noncomputable def slqOptimalQFunction [DecidableEq m]
    (P : Measure Ω) (A : Matrix n n ℝ) (B : Matrix n m ℝ) (r : ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (xk : Ω → n → ℝ) (uk : Ω → m → ℝ) (wk : Ω → n → ℝ)
    (w_tail : ℕ → Ω → n → ℝ) : ℝ :=
  ∫ ω, (xk ω ⬝ᵥ (Q *ᵥ xk ω) + uk ω ⬝ᵥ (R *ᵥ uk ω)) ∂P +
    r * slqOptimalValueFromState P A B r Q R (fun ω ↦ A *ᵥ xk ω + B *ᵥ uk ω + wk ω) w_tail

/-- Definitional unfolding of `slqOptimalQFunction`. -/
theorem slqOptimalQFunction_def [DecidableEq m]
    (P : Measure Ω) (A : Matrix n n ℝ) (B : Matrix n m ℝ) (r : ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (xk : Ω → n → ℝ) (uk : Ω → m → ℝ) (wk : Ω → n → ℝ)
    (w_tail : ℕ → Ω → n → ℝ) :
    slqOptimalQFunction P A B r Q R xk uk wk w_tail =
      ∫ ω, (xk ω ⬝ᵥ (Q *ᵥ xk ω) + uk ω ⬝ᵥ (R *ᵥ uk ω)) ∂P +
        r * slqOptimalValueFromState P A B r Q R
          (fun ω ↦ A *ᵥ xk ω + B *ᵥ uk ω + wk ω) w_tail := rfl

/-- **Optimal Q-function quadratic evaluation**: for any $L^2(P)$ state-control pair
`(xk, uk)` independent of `wk ~ N(0, Sw)` and i.i.d. `w_tail ~ N(0, Sw)` mutually independent of
`(xk, uk, wk)`, `slqOptimalQFunction` evaluates exactly to the `discountedHStar` quadratic
expectation plus `(r / (1 - r)) * tr(P* Sw)`. -/
theorem lemma2_optimalQFunction_eq [DecidableEq n] [DecidableEq m]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {r : ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {Sw : Matrix n n ℝ} {xk : Ω → n → ℝ} {uk : Ω → m → ℝ} {wk : Ω → n → ℝ}
    {w_tail : ℕ → Ω → n → ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hstab : Matrix.IsStabilizable A B) (hdet : Matrix.IsDetectable A (CFC.sqrt Q))
    (hSw : Sw.PosSemidef)
    (hxk : ∀ i, MemLp (fun ω ↦ xk ω i) 2 P) (huk : ∀ j, MemLp (fun ω ↦ uk ω j) 2 P)
    (hwk_meas : Measurable wk)
    (hwk_law : P.map (fun ω ↦ WithLp.toLp 2 (wk ω)) = multivariateGaussian 0 Sw)
    (hw_tail_meas : ∀ j, Measurable (w_tail j))
    (hw_tail_law : ∀ j, P.map (fun ω ↦ WithLp.toLp 2 (w_tail j ω)) = multivariateGaussian 0 Sw)
    (hind_pair : IndepFun (fun ω ↦ (xk ω, uk ω)) wk P)
    (hind_tail : IndepFun (fun ω ↦ (xk ω, uk ω, wk ω)) (fun ω j ↦ w_tail j ω) P)
    (hw_tail_ind : iIndepFun w_tail P) :
    let Pstar := discountedPStar A B Q R r
    let Hstar := discountedHStar A B Q R r
    slqOptimalQFunction P A B r Q R xk uk wk w_tail =
      ∫ ω, (Sum.elim (xk ω) (uk ω)) ⬝ᵥ (Hstar *ᵥ Sum.elim (xk ω) (uk ω)) ∂P +
        (r / (1 - r)) * (Pstar * Sw).trace := by
  intro Pstar Hstar
  have hr_ioc : r ∈ Set.Ioc (0 : ℝ) 1 := Set.Ioo_subset_Ioc_self hr
  have hLstar_adm : IsDiscountAdmissibleGain A B r (discountedLStar A B Q R r) :=
    (isStabilizingDiscountedDARE_iff.mp
      (isStabilizingDiscountedDARE_discountedPStar hQ hR hstab hdet hr_ioc)).2.2
  obtain ⟨hwk_mem, hwk_mean, _, hwk_sec⟩ :=
    moments_of_law_multivariateGaussian (μ := (0 : n → ℝ)) hwk_meas hSw hwk_law
  have hw_tail_moms := fun j ↦
    moments_of_law_multivariateGaussian (μ := (0 : n → ℝ)) (hw_tail_meas j) hSw (hw_tail_law j)
  let x_det : Ω → n → ℝ := fun ω ↦ A *ᵥ xk ω + B *ᵥ uk ω
  let x_next : Ω → n → ℝ := fun ω ↦ x_det ω + wk ω
  have hx_det_mem : ∀ i, MemLp (fun ω ↦ x_det ω i) 2 P := fun i ↦
    (memLp_mulVec A hxk i).add (memLp_mulVec B huk i)
  have hx_next_mem : ∀ i, MemLp (fun ω ↦ x_next ω i) 2 P := fun i ↦ (hx_det_mem i).add (hwk_mem i)
  have hx_next_sec : vecSecondMoment P x_next = vecSecondMoment P x_det + Sw := by
    have hunc := (hind_pair.comp ((continuous_mulVec A).comp continuous_fst |>.add
      ((continuous_mulVec B).comp continuous_snd) |>.measurable)
      measurable_id).isVecUncorrelated hx_det_mem hwk_mem
    rw [vecSecondMoment_add_of_isVecUncorrelated_of_vecMean_eq_zero hx_det_mem hwk_mem
      hunc hwk_mean, hwk_sec]; simp
  have h_xnext_tail : ∀ j, IndepFun x_next (w_tail j) P := fun j ↦
    hind_tail.comp ((((continuous_mulVec A).comp continuous_fst).add
      ((continuous_mulVec B).comp (continuous_fst.comp continuous_snd))).add
      (continuous_snd.comp continuous_snd) |>.measurable) (measurable_pi_apply j)
  have hV_trace : slqOptimalValueFromState P A B r Q R x_next w_tail =
      (Pstar * (vecSecondMoment P x_next + (r / (1 - r)) • Sw)).trace := by
    rw [slqOptimalValueFromState_def, slqValueFromState_def,
      slqCostFunctional_eq_slqCostStein_of_moments hr hLstar_adm hQ hR hSw hx_next_mem
        (fun j ↦ (hw_tail_moms j).1) (fun j ↦ (hw_tail_moms j).2.1)
        (fun j ↦ by simpa using (hw_tail_moms j).2.2.2)
        (fun j ↦ (h_xnext_tail j).isVecUncorrelated hx_next_mem (hw_tail_moms j).1)
        (fun j l hjl ↦ (hw_tail_ind.indepFun hjl).isVecUncorrelated
          (hw_tail_moms j).1 (hw_tail_moms l).1),
      slqCostStein_eq_completion_of_squares hr_ioc hQ hR hstab hdet hLstar_adm]; simp [Pstar]
  have hx_det_quad : (Pstar * vecSecondMoment P x_det).trace =
      ∫ ω, Sum.elim (xk ω) (uk ω) ⬝ᵥ
        (((Matrix.fromCols A B)ᵀ * Pstar * Matrix.fromCols A B) *ᵥ Sum.elim (xk ω) (uk ω)) ∂P := by
    rw [← integral_dotProduct_mulVec_eq_trace_vecSecondMoment Pstar hx_det_mem]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ by
      dsimp only
      rw [show x_det ω = Matrix.fromCols A B *ᵥ Sum.elim (xk ω) (uk ω) from
        (Matrix.fromCols_mulVec_sumElim A B (xk ω) (uk ω)).symm,
        dotProduct_transpose_mul_mul_mulVec])
  have hM_expand : r * (Pstar * (vecSecondMoment P x_next + (r / (1 - r)) • Sw)).trace =
      r * (Pstar * vecSecondMoment P x_det).trace + (r / (1 - r)) * (Pstar * Sw).trace := by
    have hr_frac : r * (1 + r / (1 - r)) = r / (1 - r) := by
      have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr hr.2.ne'; field_simp [h1r]; ring
    rw [hx_next_sec, add_assoc, show Sw + (r / (1 - r)) • Sw = (1 + r / (1 - r)) • Sw by module,
      Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      mul_add, ← mul_assoc, hr_frac]
  have hzu_mem : ∀ s : n ⊕ m, MemLp (fun ω ↦ Sum.elim (xk ω) (uk ω) s) 2 P := by
    rintro (i | j) <;> [exact hxk i; exact huk j]
  have hQR_eq : ∫ ω, (xk ω ⬝ᵥ (Q *ᵥ xk ω) + uk ω ⬝ᵥ (R *ᵥ uk ω)) ∂P =
      ∫ ω, Sum.elim (xk ω) (uk ω) ⬝ᵥ
        (Matrix.fromBlocks Q (0 : Matrix n m ℝ) 0 R *ᵥ Sum.elim (xk ω) (uk ω)) ∂P :=
    integral_congr_ae (ae_of_all _ fun ω ↦ by
      simp [Matrix.fromBlocks_mulVec, Matrix.dotProduct_block])
  have hbell : r • ((Matrix.fromCols A B)ᵀ * Pstar * Matrix.fromCols A B) +
      Matrix.fromBlocks Q 0 0 R = Hstar :=
    sub_eq_zero.mp (by rw [← discountedHStar_bellman_eq_zero A B Q R r]; abel)
  rw [slqOptimalQFunction_def]
  change ∫ ω, (xk ω ⬝ᵥ (Q *ᵥ xk ω) + uk ω ⬝ᵥ (R *ᵥ uk ω)) ∂P +
      r * slqOptimalValueFromState P A B r Q R x_next w_tail = _
  rw [hV_trace, hM_expand, hQR_eq, hx_det_quad, ← integral_const_mul r, ← add_assoc, ← integral_add]
  · congr 1; exact integral_congr_ae (ae_of_all _ fun ω ↦ by
      dsimp only; rw [← hbell, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
        dotProduct_smul, smul_eq_mul, add_comm])
  · exact integrable_dotProduct_mulVec (Matrix.fromBlocks Q (0 : Matrix n m ℝ) 0 R) hzu_mem
  · exact (integrable_dotProduct_mulVec
      ((Matrix.fromCols A B)ᵀ * Pstar * Matrix.fromCols A B) hzu_mem).const_mul r

/-- **Global minimization of the optimal Q-function**: under the hypotheses of
`lemma2_optimalQFunction_eq`, `slqOptimalQFunction` is bounded below by
`∫ ω, xk ω ⬝ᵥ (P* *ᵥ xk ω) ∂P + (r / (1 - r)) * (P* * Sw).trace`, and equality holds if and only
if `∀ᵐ ω ∂P, uk ω = L* *ᵥ xk ω`. -/
theorem lemma2_optimalQFunction_min [DecidableEq n] [DecidableEq m]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {r : ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {Sw : Matrix n n ℝ} {xk : Ω → n → ℝ} {uk : Ω → m → ℝ} {wk : Ω → n → ℝ}
    {w_tail : ℕ → Ω → n → ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hstab : Matrix.IsStabilizable A B) (hdet : Matrix.IsDetectable A (CFC.sqrt Q))
    (hSw : Sw.PosSemidef)
    (hxk : ∀ i, MemLp (fun ω ↦ xk ω i) 2 P) (huk : ∀ j, MemLp (fun ω ↦ uk ω j) 2 P)
    (hwk_meas : Measurable wk)
    (hwk_law : P.map (fun ω ↦ WithLp.toLp 2 (wk ω)) = multivariateGaussian 0 Sw)
    (hw_tail_meas : ∀ j, Measurable (w_tail j))
    (hw_tail_law : ∀ j, P.map (fun ω ↦ WithLp.toLp 2 (w_tail j ω)) = multivariateGaussian 0 Sw)
    (hind_pair : IndepFun (fun ω ↦ (xk ω, uk ω)) wk P)
    (hind_tail : IndepFun (fun ω ↦ (xk ω, uk ω, wk ω)) (fun ω j ↦ w_tail j ω) P)
    (hw_tail_ind : iIndepFun w_tail P) :
    let Pstar := discountedPStar A B Q R r
    let Lstar := discountedLStar A B Q R r
    ∫ ω, xk ω ⬝ᵥ (Pstar *ᵥ xk ω) ∂P + (r / (1 - r)) * (Pstar * Sw).trace ≤
        slqOptimalQFunction P A B r Q R xk uk wk w_tail ∧
      (slqOptimalQFunction P A B r Q R xk uk wk w_tail =
          ∫ ω, xk ω ⬝ᵥ (Pstar *ᵥ xk ω) ∂P + (r / (1 - r)) * (Pstar * Sw).trace ↔
        ∀ᵐ ω ∂P, uk ω = Lstar *ᵥ xk ω) := by
  intro Pstar Lstar
  have hr_icc : r ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hr
  obtain ⟨hP_psd, _⟩ := posSemidef_discountedPStar hQ hR hstab hr_icc
  have hP_symm : Pstar.IsSymm := hP_psd.isHermitian.isSymm
  let Hstar : Matrix (n ⊕ m) (n ⊕ m) ℝ := discountedHStar A B Q R r
  let H22 : Matrix m m ℝ := Hstar.toBlocks₂₂
  have hH22_pos : H22.PosDef := discountedHStar₂₂_posDef A B Q hR hr.1.le hP_psd
  have hH22_inv : H22 * H22⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hH22_pos.det_pos.ne')
  have hH22_L : H22 * Lstar = -Hstar.toBlocks₁₂ᵀ := by
    dsimp only [Lstar]
    rw [discountedLStar_eq_neg_inv_mul_transpose A B Q R r hP_symm, Matrix.neg_mul, Matrix.mul_neg,
      ← Matrix.mul_assoc, hH22_inv, Matrix.one_mul]
  have hLT_H22 : Lstarᵀ * H22 = -Hstar.toBlocks₁₂ := by
    have htr := congrArg Matrix.transpose hH22_L
    rwa [Matrix.transpose_mul, hH22_pos.isHermitian.isSymm.eq, Matrix.transpose_neg,
      Matrix.transpose_transpose] at htr
  have hH11_eq : Hstar.toBlocks₁₁ = Pstar + Lstarᵀ * H22 * Lstar := by
    have hprod : Hstar.toBlocks₁₂ * H22⁻¹ * Hstar.toBlocks₁₂ᵀ = Lstarᵀ * H22 * Lstar := by
      nth_rw 1 [show Hstar.toBlocks₁₂ = -(Lstarᵀ * H22) from (neg_eq_iff_eq_neg.mpr hLT_H22).symm]
      rw [Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_assoc Lstarᵀ H22 H22⁻¹, hH22_inv,
        Matrix.mul_one, show Hstar.toBlocks₁₂ᵀ = -(H22 * Lstar) from
          (neg_eq_iff_eq_neg.mpr hH22_L).symm, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
    dsimp only [Pstar]
    rw [← discountedHStar_schur_eq_discountedPStar hQ hR hstab hr_icc, hprod]; abel
  have h21_eq : Hstar.toBlocks₂₁ = Hstar.toBlocks₁₂ᵀ := by
    rw [discountedHStar₂₁, discountedHStar₁₂, Matrix.transpose_smul, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, hP_symm.eq, Matrix.mul_assoc]
  have hpoint : ∀ ω, Sum.elim (xk ω) (uk ω) ⬝ᵥ (Hstar *ᵥ Sum.elim (xk ω) (uk ω)) =
      xk ω ⬝ᵥ (Pstar *ᵥ xk ω) + (uk ω - Lstar *ᵥ xk ω) ⬝ᵥ (H22 *ᵥ (uk ω - Lstar *ᵥ xk ω)) := by
    intro ω
    rw [← Matrix.fromBlocks_toBlocks Hstar, Matrix.fromBlocks_mulVec, Matrix.dotProduct_block]
    change xk ω ⬝ᵥ (Hstar.toBlocks₁₁ *ᵥ xk ω + Hstar.toBlocks₁₂ *ᵥ uk ω) +
        uk ω ⬝ᵥ (Hstar.toBlocks₂₁ *ᵥ xk ω + H22 *ᵥ uk ω) = _
    rw [dotProduct_add, dotProduct_add, hH11_eq, h21_eq, Matrix.add_mulVec, dotProduct_add,
      dotProduct_transpose_mul_mul_mulVec]
    nth_rw 1 [show Hstar.toBlocks₁₂ = -(Lstarᵀ * H22) from (neg_eq_iff_eq_neg.mpr hLT_H22).symm]
    rw [show Hstar.toBlocks₁₂ᵀ = -(H22 * Lstar) from (neg_eq_iff_eq_neg.mpr hH22_L).symm,
      Matrix.neg_mulVec, Matrix.neg_mulVec, dotProduct_neg, dotProduct_neg,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec (xk ω) Lstarᵀ (H22 *ᵥ uk ω), Matrix.vecMul_transpose,
      Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub]
    ring
  have hint_d : Integrable (fun ω ↦ (uk ω - Lstar *ᵥ xk ω) ⬝ᵥ (H22 *ᵥ (uk ω - Lstar *ᵥ xk ω))) P :=
    integrable_dotProduct_mulVec H22 fun j ↦ (huk j).sub (memLp_mulVec Lstar hxk j)
  have hQ_decomp : slqOptimalQFunction P A B r Q R xk uk wk w_tail =
      (∫ ω, xk ω ⬝ᵥ (Pstar *ᵥ xk ω) ∂P + (r / (1 - r)) * (Pstar * Sw).trace) +
        ∫ ω, (uk ω - Lstar *ᵥ xk ω) ⬝ᵥ (H22 *ᵥ (uk ω - Lstar *ᵥ xk ω)) ∂P := by
    rw [lemma2_optimalQFunction_eq hr hQ hR hstab hdet hSw hxk huk hwk_meas hwk_law
        hw_tail_meas hw_tail_law hind_pair hind_tail hw_tail_ind,
      show ∫ ω, Sum.elim (xk ω) (uk ω) ⬝ᵥ (Hstar *ᵥ Sum.elim (xk ω) (uk ω)) ∂P =
          ∫ ω, xk ω ⬝ᵥ (Pstar *ᵥ xk ω) ∂P +
            ∫ ω, (uk ω - Lstar *ᵥ xk ω) ⬝ᵥ (H22 *ᵥ (uk ω - Lstar *ᵥ xk ω)) ∂P from by
        rw [← integral_add (integrable_dotProduct_mulVec Pstar hxk) hint_d]
        exact integral_congr_ae (ae_of_all _ hpoint)]
    ring
  have hd_nonneg : ∀ ω, 0 ≤ (uk ω - Lstar *ᵥ xk ω) ⬝ᵥ (H22 *ᵥ (uk ω - Lstar *ᵥ xk ω)) :=
    fun ω ↦ posSemidef_quad_nonneg hH22_pos.posSemidef _
  refine ⟨by linarith [hQ_decomp, show 0 ≤ ∫ ω,
      (uk ω - Lstar *ᵥ xk ω) ⬝ᵥ (H22 *ᵥ (uk ω - Lstar *ᵥ xk ω)) ∂P from
    integral_nonneg (show 0 ≤ fun ω ↦
      (uk ω - Lstar *ᵥ xk ω) ⬝ᵥ (H22 *ᵥ (uk ω - Lstar *ᵥ xk ω)) from hd_nonneg)], ?_⟩
  rw [hQ_decomp]; refine ⟨fun heq ↦ ?_, fun hae ↦ ?_⟩
  · filter_upwards [(integral_eq_zero_iff_of_nonneg hd_nonneg hint_d).mp (by linarith)] with ω hω
    exact sub_eq_zero.mp ((posDef_quad_eq_zero_iff hH22_pos _).mp hω)
  · rw [show ∫ ω, (uk ω - Lstar *ᵥ xk ω) ⬝ᵥ (H22 *ᵥ (uk ω - Lstar *ᵥ xk ω)) ∂P = 0 from
        integral_eq_zero_of_ae (by
          filter_upwards [hae] with ω hω
          rw [hω, sub_self, Matrix.mulVec_zero, dotProduct_zero]; rfl),
      add_zero]

/-- **Optimal Q-function specialized along a closed-loop trajectory** of `Assumption1` at step
`k`. -/
theorem lemma2_optimalQFunction_closedLoop [DecidableEq n] [DecidableEq m]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {r : ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {μ₀ : n → ℝ} {S₀ Sw : Matrix n n ℝ} {x₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hstab : Matrix.IsStabilizable A B) (hdet : Matrix.IsDetectable A (CFC.sqrt Q))
    (hA1 : Assumption1 P μ₀ S₀ Sw x₀ w) (L₀ L₁ : Matrix m n ℝ) (k : ℕ) :
    let xk : Ω → n → ℝ := closedLoopState A B L₀ x₀ w k
    let uk : Ω → m → ℝ := fun ω ↦ L₁ *ᵥ xk ω
    let wk : Ω → n → ℝ := w k
    let w_tail : ℕ → Ω → n → ℝ := fun j ↦ w (k + 1 + j)
    let Pstar := discountedPStar A B Q R r
    let Lstar := discountedLStar A B Q R r
    let Hstar := discountedHStar A B Q R r
    slqOptimalQFunction P A B r Q R xk uk wk w_tail =
        ∫ ω, (Sum.elim (xk ω) (uk ω)) ⬝ᵥ (Hstar *ᵥ Sum.elim (xk ω) (uk ω)) ∂P +
          (r / (1 - r)) * (Pstar * Sw).trace ∧
      ∫ ω, xk ω ⬝ᵥ (Pstar *ᵥ xk ω) ∂P + (r / (1 - r)) * (Pstar * Sw).trace ≤
        slqOptimalQFunction P A B r Q R xk uk wk w_tail ∧
      (slqOptimalQFunction P A B r Q R xk uk wk w_tail =
          ∫ ω, xk ω ⬝ᵥ (Pstar *ᵥ xk ω) ∂P + (r / (1 - r)) * (Pstar * Sw).trace ↔
        ∀ᵐ ω ∂P, uk ω = Lstar *ᵥ xk ω) := by
  intro xk uk wk w_tail Pstar Lstar Hstar
  have hxk := memLp_two_closedLoopState A B L₀ (memLp_two_x₀ hA1) (memLp_two_w hA1) k
  have huk := memLp_mulVec L₁ hxk
  have hind_pair : IndepFun (fun ω ↦ (xk ω, uk ω)) wk P :=
    (indepFun_closedLoopState_w hA1 A B L₀ k).comp
      (measurable_id.prodMk (continuous_mulVec L₁).measurable) measurable_id
  have hw_tail_ind : iIndepFun w_tail P :=
    hA1.indep.precomp (g := fun j : ℕ ↦ some (k + 1 + j))
      (fun a b hab ↦ by have := Option.some.inj hab; omega)
  have hind_tail : IndepFun (fun ω ↦ (xk ω, uk ω, wk ω)) (fun ω j ↦ w_tail j ω) P := by
    let ξ : Option ℕ → Ω → n → ℝ := fun i ω ↦ Option.elim i (x₀ ω) (fun j ↦ w j ω)
    have hξ_meas : ∀ i, Measurable (ξ i) := by
      rintro (_ | j) <;> [exact hA1.measurable_x₀; exact hA1.measurable_w j]
    let mξ : Option ℕ → MeasurableSpace Ω := fun a ↦ MeasurableSpace.comap (ξ a) inferInstance
    let S : Set (Option ℕ) := ↑(insert none ((Finset.range (k + 1)).image some) : Finset (Option ℕ))
    let T : Set (Option ℕ) := {a | ∃ j : ℕ, a = some (k + 1 + j)}
    have hdisj : Disjoint S T := by
      rw [Set.disjoint_left]; rintro a haS ⟨j, rfl⟩
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp haS) with ha0 | ha1
      · cases ha0
      · obtain ⟨m, hm, hmeq⟩ := Finset.mem_image.mp ha1
        have : m = k + 1 + j := Option.some.inj hmeq
        have hm_lt : m < k + 1 := Finset.mem_range.mp hm; omega
    obtain ⟨g, hg_meas, hg_eq⟩ := exists_unforcedState_factor (Ω := Ω) (F := A + B * L₀) k
    have hsub_S : ∀ i : (insert none ((Finset.range k).image some) : Finset (Option ℕ)),
        i.1 ∈ S := fun i ↦ by
      rcases Finset.mem_insert.mp i.2 with h0 | h1
      · rw [h0]; exact Finset.mem_coe.mpr (Finset.mem_insert_self _ _)
      · obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp h1; rw [← hjeq]
        exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_image_of_mem some
          (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)))))
    have hxk_meas : Measurable[⨆ a ∈ S, mξ a] xk := by
      rw [show xk = fun ω ↦ g (fun i ↦ ξ i.1 ω) from by
        ext ω s; dsimp only [xk]; rw [closedLoopState_eq_unforcedState, hg_eq x₀ w ω]]
      exact hg_meas.comp (@measurable_pi_iff Ω _ (fun _ ↦ n → ℝ) (⨆ a ∈ S, mξ a)
        (fun _ ↦ inferInstance) (fun ω i ↦ ξ i.1 ω) |>.mpr fun i ↦
        (@measurable_iff_comap_le Ω (n → ℝ) (⨆ a ∈ S, mξ a) inferInstance
          (fun ω ↦ ξ i.1 ω)).mpr (le_iSup₂ (f := fun b _ ↦ mξ b) i.1 (hsub_S i)))
    have hwk_meas : Measurable[⨆ a ∈ S, mξ a] wk :=
      (@measurable_iff_comap_le Ω (n → ℝ) (⨆ a ∈ S, mξ a) inferInstance wk).mpr
        (le_iSup₂ (f := fun b _ ↦ mξ b) (some k) (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem some (Finset.mem_range.mpr (Nat.lt_succ_self k))))))
    have hleft_meas : Measurable[⨆ a ∈ S, mξ a] (fun ω ↦ (xk ω, uk ω, wk ω)) :=
      hxk_meas.prodMk (((continuous_mulVec L₁).measurable.comp hxk_meas).prodMk hwk_meas)
    have hright_meas : Measurable[⨆ a ∈ T, mξ a] (fun ω j ↦ w_tail j ω) :=
      @Measurable.of_eval Ω ℕ (fun _ ↦ n → ℝ) (⨆ a ∈ T, mξ a) (fun _ ↦ inferInstance)
        (fun ω j ↦ w_tail j ω) fun j ↦
        (@measurable_iff_comap_le Ω (n → ℝ) (⨆ a ∈ T, mξ a) inferInstance (w_tail j)).mpr
          (le_iSup₂ (f := fun b _ ↦ mξ b) (some (k + 1 + j)) ⟨j, rfl⟩)
    exact indep_of_indep_of_le (indep_iSup_of_disjoint (fun a ↦ (hξ_meas a).comap_le)
      hA1.indep hdisj) hleft_meas.comap_le hright_meas.comap_le
  exact ⟨lemma2_optimalQFunction_eq hr hQ hR hstab hdet hA1.posSemidef_Sw hxk huk
      (hA1.measurable_w k) (hA1.law_w k) (fun j ↦ hA1.measurable_w (k + 1 + j))
      (fun j ↦ hA1.law_w (k + 1 + j)) hind_pair hind_tail hw_tail_ind,
    lemma2_optimalQFunction_min hr hQ hR hstab hdet hA1.posSemidef_Sw hxk huk
      (hA1.measurable_w k) (hA1.law_w k) (fun j ↦ hA1.measurable_w (k + 1 + j))
      (fun j ↦ hA1.law_w (k + 1 + j)) hind_pair hind_tail hw_tail_ind⟩

end OptimalQFunction

/-! ### 6. Non-Vacuity Witnesses on Coupled `Fin 2` Stochastic Systems -/

section NonVacuityWitnesses

private def witnessCov : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
private def witnessSigma : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]

private lemma posDef_witnessCov : witnessCov.PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [witnessCov], fun x hx ↦ ?_⟩
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra! h; exact hx (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
  have hquad : star x ⬝ᵥ witnessCov *ᵥ x = x 0 ^ 2 + x 1 ^ 2 + (x 0 + x 1) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, Fin.sum_univ_two, witnessCov,
      Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]; ring
  rw [hquad]; rcases hne with h0 | h1
  · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1), sq_nonneg (x 0 + x 1)]
  · nlinarith [sq_nonneg (x 0), sq_pos_of_ne_zero h1, sq_nonneg (x 0 + x 1)]

private lemma posSemidef_witnessSigma : witnessSigma.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [witnessSigma])) fun x ↦ ?_
  rw [show star x ⬝ᵥ witnessSigma *ᵥ x = (x 0) ^ 2 by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, witnessSigma, sq]]
  exact sq_nonneg _

/-- Positive and negative `IsMSS` witnesses on `Fin 2`: the contraction `(1/2 : ℝ) • 1` is MSS,
whereas the upper-triangular unstable matrix `!![1, 1; 0, 2]` fails `IsMSS`. -/
theorem witness_isMSS_and_not_isMSS_fin_two :
    IsMSS ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      ¬ IsMSS (!![1, 1; 0, 2] : Matrix (Fin 2) (Fin 2) ℝ) := by
  refine ⟨isMSS_iff_isSchurStable.mpr (Matrix.isSchurStable_smul_one (by norm_num)), fun hm ↦ ?_⟩
  have h11 : Tendsto (fun k : ℕ ↦ ((!![1, 1; 0, 2] : Matrix (Fin 2) (Fin 2) ℝ) ^ k) 1 1)
      atTop (𝓝 0) :=
    (tendsto_matrix_iff.mp (Matrix.isSchurStable_iff.mp (isMSS_iff_isSchurStable.mp hm))) 1 1
  have hpow : ∀ k : ℕ, ((!![1, 1; 0, 2] : Matrix (Fin 2) (Fin 2) ℝ) ^ k) 1 0 = 0 ∧
      ((!![1, 1; 0, 2] : Matrix (Fin 2) (Fin 2) ℝ) ^ k) 1 1 = 2 ^ k := by
    intro k; induction k with
    | zero => simp
    | succ k ih => simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, ih.1, ih.2]
  have hlt := (tendsto_pow_atTop_nhds_zero_iff_norm_lt_one (x := (2 : ℝ))).mp
    (h11.congr fun k ↦ (hpow k).2)
  norm_num at hlt

/-- Joint intended-domain non-vacuity witness on `Fin 2`: an open-loop unstable coupled system with
nonzero additive Gaussian noise, coupled positive-definite weights, and discount factor `r = 1 / 2`
jointly satisfies `Assumption1`, `problem1_optimal_discountAdmissible`, and
`lemma2_optimalQFunction_closedLoop`. -/
theorem witness_problem1_and_lemma2_fin_two :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (A B Q R S₀ Sw : Matrix (Fin 2) (Fin 2) ℝ) (μ₀ : Fin 2 → ℝ) (r : ℝ)
      (x₀ : Ω → Fin 2 → ℝ) (w : ℕ → Ω → Fin 2 → ℝ),
      ¬ A.IsSchurStable ∧ r ∈ Set.Ioo (0 : ℝ) 1 ∧ Q.PosDef ∧ R.PosDef ∧
      S₀.PosDef ∧ Sw.PosSemidef ∧ Sw ≠ 0 ∧
      Matrix.IsStabilizable A B ∧ Matrix.IsDetectable A (CFC.sqrt Q) ∧
      Assumption1 P μ₀ S₀ Sw x₀ w ∧
      IsDiscountAdmissibleGain A B r (discountedLStar A B Q R r) ∧
      (∀ L, IsDiscountAdmissibleGain A B r L →
        slqCostFunctional P A B r Q R x₀ w (discountedLStar A B Q R r) ≤
          slqCostFunctional P A B r Q R x₀ w L) ∧
      (slqOptimalQFunction P A B r Q R x₀ (fun ω ↦ discountedLStar A B Q R r *ᵥ x₀ ω)
          (w 0) (fun j ↦ w (1 + j)) =
        ∫ ω, x₀ ω ⬝ᵥ (discountedPStar A B Q R r *ᵥ x₀ ω) ∂P +
          (r / (1 - r)) * (discountedPStar A B Q R r * Sw).trace) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 2]
  let μ₀ : Fin 2 → ℝ := ![1, -1]
  have hr : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hstab : Matrix.IsStabilizable A (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
    ⟨A, by simpa using Matrix.isSchurStable_zero (n := Fin 2)⟩
  have hdet : Matrix.IsDetectable A (CFC.sqrt witnessCov) :=
    isDetectable_cfc_sqrt_of_posDef A posDef_witnessCov
  obtain ⟨hProb, hA1⟩ := canonicalAssumption1 μ₀ posDef_witnessCov posSemidef_witnessSigma
  obtain ⟨hLstar, _, hopt⟩ := problem1_optimal_discountAdmissible
    hr posDef_witnessCov.posSemidef posDef_witnessCov hstab hdet hA1
  have hL2 := lemma2_optimalQFunction_closedLoop hr posDef_witnessCov.posSemidef posDef_witnessCov
    hstab hdet hA1 0 (discountedLStar A 1 witnessCov witnessCov (1 / 2)) 0
  refine ⟨_, _, _, hProb, A, 1, witnessCov, witnessCov, witnessCov, witnessSigma, μ₀, 1 / 2,
    _, _, fun hs ↦ witness_isMSS_and_not_isMSS_fin_two.2 (isMSS_iff_isSchurStable.mpr hs),
    hr, posDef_witnessCov, posDef_witnessCov, posDef_witnessCov, posSemidef_witnessSigma,
    fun h ↦ by have := congrFun (congrFun h 0) 0; simp [witnessSigma] at this,
    hstab, hdet, hA1, hLstar, fun L hL ↦ (hopt L hL).1, (hL2.2.2).mpr (ae_of_all _ fun _ ↦ rfl)⟩

end NonVacuityWitnesses

end Papers.arxiv_2412_17230
