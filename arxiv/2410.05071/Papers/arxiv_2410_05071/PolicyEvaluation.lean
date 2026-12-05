module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Lamperski, Siddharth Salapaka,
   "Function Gradient Approximation with Random Shallow ReLU Networks with Control
   Applications", arXiv:2410.05071 (v1), https://arxiv.org/abs/2410.05071. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/
public import Papers.arxiv_2410_05071.IntegralRepresentation
public import Papers.arxiv_2410_05071.FunctionApproximation
public import Papers.arxiv_2410_05071.GradientApproximation
/-! # Application to Policy Evaluation and 1D Numerical Example (Section III)
Formalizes Section III (`policyEvaluation.tex`, lines 1–129) of `arXiv:2410.05071v1`:
1. **Control-Affine Dynamical Systems and Policy Evaluation PDE (Section III-A, lines 4–25)**:
   `closedLoopVectorField`, `policyRunningCost`, `policyValueIntegral`,
   `policyEvaluationPDEResidual`, `SatisfiesPolicyEvaluationPDE`,
   `hasDerivAt_comp_traj_of_satisfiesPolicyEvaluationPDE`, and
   `policyValueIntegral_eq_of_satisfiesPolicyEvaluationPDE`.
2. **Block Feature Parametrization and High-Probability Policy Evaluation Bounds (Section III-A,
   lines 28–85)**: `peFeatureConst`, `peFeatureLinear`, `peFeatureHidden`, `peFeatureVec`,
   `peOutputWeights`, `peBlockNetEval`, `peBlockNetEval_eq_shallowReluNet`,
   `gradient_peBlockNetEval_eq_shallowReluNet`, `policyEvalBoundConst`, **Equation (8)**
   (`\label{eq:PEBound}`, `policy_evaluation_high_prob_bound`), and **Equation (7)**
   (`\label{eq:jointError}`, `policy_evaluation_joint_error_lt_eps`).
3. **Scalar Numerical Example and Source Erratum Analysis (Section III-B, lines 86–129)**:
   `example1DF`, `example1DG`, `example1DPolicy`, `example1DStateCostPaper`,
   `example1DControlWeight`, `example1DValue`, `hasDerivAt_example1DValue`, `deriv_example1DValue`,
   `example1DPDEResidual`, `example1DPDEResidual_paper_eq`, counterexample at $x = 1$
   (`example1DPDEResidual_paper_one_pos`, `example1DPDEResidual_paper_one_ne_zero`), repaired cost
   `example1DStateCostRepaired` (`example1DPDEResidual_repaired_eq_zero`), and multiplier Fourier
   transform `sincPi` and `example1DMultiplierFourier` (`abs_example1DMultiplierFourier_le_three`).
-/
@[expose] public section
noncomputable section
open MeasureTheory Metric Set Real Filter InnerProductSpace
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Gradient Topology
namespace Papers.arxiv_2410_05071
/-! ### 1. Control-Affine Dynamical Systems and Policy Evaluation PDE (Section III-A, Lines 4–25) -/
/-- Closed-loop vector field $f(x) + g(x)\phi(x)$ of $\dot{x}_t = f(x_t) + g(x_t)u_t$ under
state-feedback policy $u_t = \phi(x_t)$ (Section III-A, lines 5–15). -/
def closedLoopVectorField {n p : ℕ} (f_dyn : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g_dyn : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (ϕ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) := f_dyn x + g_dyn x (ϕ x)
lemma closedLoopVectorField_def {n p : ℕ}
    (f_dyn : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g_dyn : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (ϕ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin n)) :
    closedLoopVectorField f_dyn g_dyn ϕ x = f_dyn x + g_dyn x (ϕ x) := rfl
/-- Instantaneous running cost $q(x) + \frac{1}{2}\phi(x)^\top R_{\mathrm{cost}}\phi(x)$ under
policy $u = \phi(x)$ (Section III-A, lines 11 and 17). -/
def policyRunningCost {n p : ℕ} (q : EuclideanSpace ℝ (Fin n) → ℝ)
    (R_cost : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (ϕ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ := q x + (1 / 2) * ⟪ϕ x, R_cost (ϕ x)⟫
lemma policyRunningCost_def {n p : ℕ} (q : EuclideanSpace ℝ (Fin n) → ℝ)
    (R_cost : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (ϕ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin n)) :
    policyRunningCost q R_cost ϕ x = q x + (1 / 2) * ⟪ϕ x, R_cost (ϕ x)⟫ := rfl
/-- Infinite-horizon policy value integral
$V_\phi(x_0) = \int_0^\infty (q(x_t) + \frac{1}{2}\phi(x_t)^\top R_{\mathrm{cost}}\phi(x_t))\,dt$
along a state trajectory $x_{\mathrm{traj}} : \mathbb{R} \to \mathbb{R}^n$ (line 17). -/
def policyValueIntegral {n p : ℕ} (q : EuclideanSpace ℝ (Fin n) → ℝ)
    (R_cost : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (ϕ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (x_traj : ℝ → EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), policyRunningCost q R_cost ϕ (x_traj t)
lemma policyValueIntegral_def {n p : ℕ} (q : EuclideanSpace ℝ (Fin n) → ℝ)
    (R_cost : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (ϕ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (x_traj : ℝ → EuclideanSpace ℝ (Fin n)) :
    policyValueIntegral q R_cost ϕ x_traj =
      ∫ t in Set.Ioi (0 : ℝ), policyRunningCost q R_cost ϕ (x_traj t) := rfl
/-- Policy evaluation PDE residual
$q(x) + \frac{1}{2}\phi(x)^\top R_{\mathrm{cost}}\phi(x) +
\langle \nabla V(x), f(x) + g(x)\phi(x) \rangle$ (Section III-A, line 21). -/
def policyEvaluationPDEResidual {n p : ℕ}
    (f_dyn : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g_dyn : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (q : EuclideanSpace ℝ (Fin n) → ℝ)
    (R_cost : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (ϕ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  policyRunningCost q R_cost ϕ x + ⟪∇ V x, closedLoopVectorField f_dyn g_dyn ϕ x⟫
lemma policyEvaluationPDEResidual_def {n p : ℕ}
    (f_dyn : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g_dyn : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (q : EuclideanSpace ℝ (Fin n) → ℝ)
    (R_cost : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (ϕ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    policyEvaluationPDEResidual f_dyn g_dyn q R_cost ϕ V x =
      policyRunningCost q R_cost ϕ x + ⟪∇ V x, closedLoopVectorField f_dyn g_dyn ϕ x⟫ := rfl
/-- Predicate asserting that $V : \mathbb{R}^n \to \mathbb{R}$ satisfies the policy evaluation PDE
$q(x) + \frac{1}{2}\phi(x)^\top R_{\mathrm{cost}}\phi(x) +
\frac{\partial V(x)}{\partial x}(f(x) + g(x)\phi(x)) = 0$ everywhere on $\mathbb{R}^n$ (line 21). -/
def SatisfiesPolicyEvaluationPDE {n p : ℕ}
    (f_dyn : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g_dyn : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (q : EuclideanSpace ℝ (Fin n) → ℝ)
    (R_cost : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (ϕ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ x : EuclideanSpace ℝ (Fin n), policyEvaluationPDEResidual f_dyn g_dyn q R_cost ϕ V x = 0
@[simp] theorem satisfiesPolicyEvaluationPDE_iff {n p : ℕ}
    {f_dyn : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g_dyn : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {q : EuclideanSpace ℝ (Fin n) → ℝ}
    {R_cost : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)}
    {ϕ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} :
    SatisfiesPolicyEvaluationPDE f_dyn g_dyn q R_cost ϕ V ↔
      ∀ x : EuclideanSpace ℝ (Fin n), policyEvaluationPDEResidual f_dyn g_dyn q R_cost ϕ V x = 0 :=
  Iff.rfl
/-- **Lyapunov / HJB trajectory derivative identity** (Section III-A, lines 17–22): if $V$ is
differentiable and satisfies `SatisfiesPolicyEvaluationPDE`, and $x_{\mathrm{traj}}$ solves
$\dot{x}_t = f(x_t) + g(x_t)\phi(x_t)$, then
$\frac{d}{dt} V(x_t) = -(q(x_t) + \frac{1}{2}\phi(x_t)^\top R_{\mathrm{cost}}\phi(x_t))$. -/
theorem hasDerivAt_comp_traj_of_satisfiesPolicyEvaluationPDE {n p : ℕ}
    {f_dyn : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g_dyn : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {q : EuclideanSpace ℝ (Fin n) → ℝ}
    {R_cost : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)}
    {ϕ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV_diff : Differentiable ℝ V)
    (hPDE : SatisfiesPolicyEvaluationPDE f_dyn g_dyn q R_cost ϕ V)
    {x_traj : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx_traj : ∀ t : ℝ, HasDerivAt x_traj (closedLoopVectorField f_dyn g_dyn ϕ (x_traj t)) t)
    (t : ℝ) : HasDerivAt (V ∘ x_traj) (-policyRunningCost q R_cost ϕ (x_traj t)) t := by
  have hfderiv : HasFDerivAt V
      (toDual ℝ (EuclideanSpace ℝ (Fin n)) (∇ V (x_traj t))) (x_traj t) :=
    hasGradientAt_iff_hasFDerivAt.mp (hV_diff (x_traj t)).hasGradientAt
  have hcomp := hfderiv.comp_hasDerivAt t (hx_traj t)
  rw [toDual_apply_apply] at hcomp
  have hpde_t := hPDE (x_traj t); rw [policyEvaluationPDEResidual_def] at hpde_t
  have heq : ⟪∇ V (x_traj t), closedLoopVectorField f_dyn g_dyn ϕ (x_traj t)⟫ =
      -policyRunningCost q R_cost ϕ (x_traj t) := by linarith
  rwa [heq] at hcomp
/-- **Infinite-horizon value recovery from the policy evaluation PDE** (Section III-A, lines 17–22):
if $V$ is differentiable and satisfies `SatisfiesPolicyEvaluationPDE`, $x_{\mathrm{traj}}$ follows
the closed-loop dynamics with nonnegative running cost and $\lim_{t \to \infty} V(x_t) = 0$, then
$V(x_0) = \int_0^\infty (q(x_t) + \frac{1}{2}\phi(x_t)^\top R_{\mathrm{cost}}\phi(x_t))\,dt$. -/
theorem policyValueIntegral_eq_of_satisfiesPolicyEvaluationPDE {n p : ℕ}
    {f_dyn : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g_dyn : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {q : EuclideanSpace ℝ (Fin n) → ℝ}
    {R_cost : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)}
    {ϕ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV_diff : Differentiable ℝ V)
    (hPDE : SatisfiesPolicyEvaluationPDE f_dyn g_dyn q R_cost ϕ V)
    {x_traj : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx_traj : ∀ t : ℝ, HasDerivAt x_traj (closedLoopVectorField f_dyn g_dyn ϕ (x_traj t)) t)
    (hcost_nonneg : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ policyRunningCost q R_cost ϕ (x_traj t))
    (htendsto : Tendsto (V ∘ x_traj) atTop (nhds 0)) :
    policyValueIntegral q R_cost ϕ x_traj = V (x_traj 0) := by
  rw [policyValueIntegral_def]
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt (-(V ∘ x_traj)) (policyRunningCost q R_cost ϕ (x_traj t)) t := fun t _ ↦ by
    have h := (hasDerivAt_comp_traj_of_satisfiesPolicyEvaluationPDE hV_diff hPDE hx_traj t).neg
    rwa [neg_neg] at h
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hcost_nonneg htendsto.neg]; simp [Function.comp]
/-! ### 2. Block Parametrization and High-Probability Bounds (Section III-A, Lines 28–85) -/
/-- Constant feature entry $\Phi_0(\mathbf{W}x + \mathbf{b}) = 1$ (Section III-A, line 59). -/
def peFeatureConst {n : ℕ} (_x : EuclideanSpace ℝ (Fin n)) : ℝ := 1
/-- Linear state feature block $\Phi_{\mathrm{lin}}(\mathbf{W}x + \mathbf{b}) = x \in \mathbb{R}^n$
(Section III-A, line 60). -/
def peFeatureLinear {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) := x
/-- Hidden ReLU feature block $\Phi_{\mathrm{hid}}(\mathbf{W}x + \mathbf{b})_i =
\sigma(\alpha_i^\top x - t_i)$ for $i \in \{1, \ldots, m\}$ (Section III-A, lines 61–63). -/
def peFeatureHidden {n m : ℕ} (θ : Fin m → SampleParam n) (x : EuclideanSpace ℝ (Fin n)) :
    Fin m → ℝ := fun i ↦ Real.relu (⟪((θ i).1 : EuclideanSpace ℝ (Fin n)), x⟫ - (θ i).2)
/-- Stacked feature vector $\Phi(\mathbf{W}x + \mathbf{b}) =
(1, x, (\sigma(\alpha_i^\top x - t_i))_{i=1}^m)$ (Section III-A, lines 58–64). -/
def peFeatureVec {n m : ℕ} (θ : Fin m → SampleParam n) (x : EuclideanSpace ℝ (Fin n)) :
    ℝ × EuclideanSpace ℝ (Fin n) × (Fin m → ℝ) :=
  (peFeatureConst x, peFeatureLinear x, peFeatureHidden θ x)
/-- Stacked output weight vector $\boldsymbol{\Theta}^\top = (b, a, (c_i)_{i=1}^m)$
(Section III-A, lines 66–72). -/
def peOutputWeights {n m : ℕ} (a : EuclideanSpace ℝ (Fin n)) (b : ℝ) (c : Fin m → ℝ) :
    ℝ × EuclideanSpace ℝ (Fin n) × (Fin m → ℝ) := (b, a, c)
/-- Block inner-product network evaluation $\boldsymbol{\Theta}\Phi(\mathbf{W}x + \mathbf{b}) =
b \cdot 1 + a^\top x + \sum_{i=1}^m c_i \sigma(\alpha_i^\top x - t_i)$ (lines 41–73). -/
def peBlockNetEval {n m : ℕ} (a : EuclideanSpace ℝ (Fin n)) (b : ℝ) (c : Fin m → ℝ)
    (θ : Fin m → SampleParam n) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  b * peFeatureConst x + ⟪a, peFeatureLinear x⟫ + ∑ i : Fin m, c i * peFeatureHidden θ x i
lemma peBlockNetEval_def {n m : ℕ} (a : EuclideanSpace ℝ (Fin n)) (b : ℝ) (c : Fin m → ℝ)
    (θ : Fin m → SampleParam n) (x : EuclideanSpace ℝ (Fin n)) :
    peBlockNetEval a b c θ x = b * peFeatureConst x + ⟪a, peFeatureLinear x⟫ +
      ∑ i : Fin m, c i * peFeatureHidden θ x i := rfl
/-- The block parameterization $\boldsymbol{\Theta}\Phi(\mathbf{W}x + \mathbf{b})$ coincides
pointwise with `shallowReluNet a b c θ x` (Section III-A, lines 41–73). -/
theorem peBlockNetEval_eq_shallowReluNet {n m : ℕ} (a : EuclideanSpace ℝ (Fin n)) (b : ℝ)
    (c : Fin m → ℝ) (θ : Fin m → SampleParam n) (x : EuclideanSpace ℝ (Fin n)) :
    peBlockNetEval a b c θ x = shallowReluNet a b c θ x := by
  rw [peBlockNetEval_def, shallowReluNet_def]
  dsimp only [peFeatureConst, peFeatureLinear, peFeatureHidden]
  ring
/-- Function-level equality `peBlockNetEval a b c θ = shallowReluNet a b c θ`. -/
theorem peBlockNetEval_fun_eq_shallowReluNet {n m : ℕ} (a : EuclideanSpace ℝ (Fin n)) (b : ℝ)
    (c : Fin m → ℝ) (θ : Fin m → SampleParam n) :
    peBlockNetEval a b c θ = shallowReluNet a b c θ :=
  funext (peBlockNetEval_eq_shallowReluNet a b c θ)
/-- The Fréchet gradient of `peBlockNetEval a b c θ` coincides everywhere with that of
`shallowReluNet a b c θ`. -/
theorem gradient_peBlockNetEval_eq_shallowReluNet {n m : ℕ} (a : EuclideanSpace ℝ (Fin n)) (b : ℝ)
    (c : Fin m → ℝ) (θ : Fin m → SampleParam n) (x : EuclideanSpace ℝ (Fin n)) :
    ∇ (peBlockNetEval a b c θ) x = ∇ (shallowReluNet a b c θ) x := by
  rw [peBlockNetEval_fun_eq_shallowReluNet]
/-- Function-approximation component of the policy evaluation constant $c > 0$ in Equation (8). -/
def policyEvalFuncBoundConst (n : ℕ) (R ρ Pmin : ℝ) : ℝ :=
  2 + kappa1Const n R ρ Pmin +
    kappa2Const n R ρ Pmin * Real.sqrt (4 * (1 + 2 * R * lipConst n ρ Pmin) + 1)
/-- Gradient-approximation component of the policy evaluation constant $c > 0$ in Equation (8). -/
def policyEvalGradBoundConst (n : ℕ) (ρ Pmin : ℝ) : ℝ :=
  Real.sqrt (n : ℝ) * (8 * Real.pi ^ 2 * ρ / Pmin) * (8 * Real.sqrt (2 * ((n : ℝ) + 1)) + 2)
/-- Combined policy evaluation bound constant $c > 0$ for Equation (8) (`\label{eq:PEBound}`,
Section III-A, lines 75–82). -/
def policyEvalBoundConst (n : ℕ) (R ρ Pmin : ℝ) : ℝ :=
  policyEvalFuncBoundConst n R ρ Pmin + policyEvalGradBoundConst n ρ Pmin
theorem policyEvalFuncBoundConst_pos {n : ℕ} (hn : 0 < n) {R ρ Pmin : ℝ} (hR : 0 < R)
    (hρ : 0 < ρ) (hPmin : 0 < Pmin) : 0 < policyEvalFuncBoundConst n R ρ Pmin := by
  unfold policyEvalFuncBoundConst; rw [kappa1Const_def, kappa2Const_def]
  have := betaConst_pos hn hR hρ hPmin; have := lipConst_pos hn hρ hPmin; positivity
theorem policyEvalGradBoundConst_pos {n : ℕ} (hn : 0 < n) {ρ Pmin : ℝ} (hρ : 0 < ρ)
    (hPmin : 0 < Pmin) : 0 < policyEvalGradBoundConst n ρ Pmin := by
  unfold policyEvalGradBoundConst; positivity
/-- For $n \ge 1$, $R > 0$, $\rho > 0$, and $P_{\min} > 0$, the policy evaluation bound constant
`policyEvalBoundConst n R ρ Pmin` is strictly positive ($c > 0$, line 75). -/
theorem policyEvalBoundConst_pos {n : ℕ} (hn : 0 < n) {R ρ Pmin : ℝ} (hR : 0 < R)
    (hρ : 0 < ρ) (hPmin : 0 < Pmin) : 0 < policyEvalBoundConst n R ρ Pmin :=
  add_pos (policyEvalFuncBoundConst_pos hn hR hρ hPmin) (policyEvalGradBoundConst_pos hn hρ hPmin)
private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have hprod : Real.exp (-(1 / 2 : ℝ)) * Real.exp (1 / 2 : ℝ) = 1 := by
    rw [← Real.exp_add]; norm_num
  have hexp_le : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    linarith [mul_le_mul_of_nonneg_right h1 (Real.exp_pos (1 / 2 : ℝ)).le]
  have hlog := Real.log_le_log (Real.exp_pos (1 / 2 : ℝ)) hexp_le
  rwa [Real.log_exp] at hlog
private lemma half_le_log_nat_of_two_le {m : ℕ} (hm : 2 ≤ m) : (1 / 2 : ℝ) ≤ Real.log (m : ℝ) :=
  half_le_log_two.trans (Real.log_le_log zero_lt_two (by exact_mod_cast hm))
private lemma one_le_two_mul_sqrt_log_of_two_le {m : ℕ} (hm : 2 ≤ m) :
    1 ≤ 2 * Real.sqrt (Real.log (m : ℝ)) := by
  have hquarter : (1 / 2 : ℝ) ^ 2 ≤ Real.log (m : ℝ) := by linarith [half_le_log_nat_of_two_le hm]
  have hsqrt := Real.sqrt_le_sqrt hquarter
  rw [Real.sqrt_sq (by norm_num)] at hsqrt; linarith
private lemma sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))]
  refine Real.sqrt_le_sqrt ?_
  have hsq : (Real.sqrt a + Real.sqrt b) ^ 2 = a + b + 2 * Real.sqrt a * Real.sqrt b := by
    calc (Real.sqrt a + Real.sqrt b) ^ 2
      _ = Real.sqrt a ^ 2 + Real.sqrt b ^ 2 + 2 * Real.sqrt a * Real.sqrt b := by ring
      _ = a + b + 2 * Real.sqrt a * Real.sqrt b := by rw [Real.sq_sqrt ha, Real.sq_sqrt hb]
  linarith [mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg a)) (Real.sqrt_nonneg b)]
private lemma lemma2ErrorBound_half_le_policyEvalFuncBoundConst {n m : ℕ} (hn : 0 < n)
    (hm : n + 1 ≤ m) {R ρ Pmin δ : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hPmin : 0 < Pmin)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    lemma2ErrorBound n m R ρ Pmin (δ / 2) ≤
      policyEvalFuncBoundConst n R ρ Pmin *
        ((Real.sqrt (Real.log (δ⁻¹)) + Real.sqrt (Real.log (m : ℝ))) / Real.sqrt (m : ℝ)) := by
  have hm2 : 2 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := by positivity
  have hm_ge_two : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
  have hlog_m_half : (1 / 2 : ℝ) ≤ Real.log (m : ℝ) := half_le_log_nat_of_two_le hm2
  have hlog_m_nonneg : 0 ≤ Real.log (m : ℝ) := by linarith
  have hlog_δ_nonneg : 0 ≤ Real.log (δ⁻¹) := Real.log_nonneg (one_le_inv₀ hδ.1 |>.mpr hδ.2.le)
  have h1 : 1 ≤ 2 * Real.sqrt (Real.log (m : ℝ)) := one_le_two_mul_sqrt_log_of_two_le hm2
  have h2_log : Real.log ((δ / 2)⁻¹) ≤ Real.log (δ⁻¹) + Real.log (m : ℝ) := by
    rw [show (δ / 2)⁻¹ = 2 * δ⁻¹ by ring, Real.log_mul two_ne_zero (inv_ne_zero hδ.1.ne')]
    linarith [Real.log_le_log zero_lt_two hm_ge_two]
  have h2 : Real.sqrt (Real.log ((δ / 2)⁻¹)) ≤
      Real.sqrt (Real.log (δ⁻¹)) + Real.sqrt (Real.log (m : ℝ)) :=
    (Real.sqrt_le_sqrt h2_log).trans (sqrt_add_le_sqrt_add_sqrt hlog_δ_nonneg hlog_m_nonneg)
  have hL_pos : 0 < lipConst n ρ Pmin := lipConst_pos hn hρ hPmin
  have hRL_pos : 0 < 2 * R * lipConst n ρ Pmin := by positivity
  have hsqrt_m_le_m : Real.sqrt (m : ℝ) ≤ (m : ℝ) := by
    have : 1 ≤ Real.sqrt (m : ℝ) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
    conv_rhs => rw [← Real.sq_sqrt hm_pos.le]
    nlinarith
  have harg_le : 2 * (1 + 2 * R * lipConst n ρ Pmin * Real.sqrt (m : ℝ)) ≤
      2 * (1 + 2 * R * lipConst n ρ Pmin) * (m : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left hsqrt_m_le_m hRL_pos.le]
  have hlog_const : Real.log (2 * (1 + 2 * R * lipConst n ρ Pmin)) ≤
      4 * (1 + 2 * R * lipConst n ρ Pmin) * Real.log (m : ℝ) := by
    have hle_self : Real.log (2 * (1 + 2 * R * lipConst n ρ Pmin)) ≤
        2 * (1 + 2 * R * lipConst n ρ Pmin) :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have hmul := mul_le_mul_of_nonneg_left hlog_m_half (by positivity :
      0 ≤ 4 * (1 + 2 * R * lipConst n ρ Pmin))
    linarith
  have h3_log : Real.log (2 * (1 + 2 * R * lipConst n ρ Pmin * Real.sqrt (m : ℝ))) ≤
      (4 * (1 + 2 * R * lipConst n ρ Pmin) + 1) * Real.log (m : ℝ) := by
    have hstep1 := Real.log_le_log (by positivity) harg_le
    rw [Real.log_mul (by positivity) hm_pos.ne'] at hstep1; linarith
  have h3 : Real.sqrt (Real.log (2 * (1 + 2 * R * lipConst n ρ Pmin * Real.sqrt (m : ℝ)))) ≤
      Real.sqrt (4 * (1 + 2 * R * lipConst n ρ Pmin) + 1) * Real.sqrt (Real.log (m : ℝ)) :=
    (Real.sqrt_le_sqrt h3_log).trans_eq (Real.sqrt_mul (by positivity) (Real.log (m : ℝ)))
  have hκ1_pos : 0 < kappa1Const n R ρ Pmin := by
    rw [kappa1Const_def]; exact mul_pos (by norm_num) (betaConst_pos hn hR hρ hPmin)
  have hκ2_pos : 0 < kappa2Const n R ρ Pmin := by
    rw [kappa2Const_def]; exact mul_pos (betaConst_pos hn hR hρ hPmin) (by positivity)
  have hterm2 := mul_le_mul_of_nonneg_left h2 hκ1_pos.le
  have hterm3 : kappa2Const n R ρ Pmin *
        Real.sqrt (Real.log (2 * (1 + 2 * R * lipConst n ρ Pmin * Real.sqrt (m : ℝ)))) ≤
      kappa2Const n R ρ Pmin * Real.sqrt (4 * (1 + 2 * R * lipConst n ρ Pmin) + 1) *
        Real.sqrt (Real.log (m : ℝ)) :=
    (mul_le_mul_of_nonneg_left h3 hκ2_pos.le).trans_eq (by ring)
  have hnonneg_extra : 0 ≤ (2 + kappa2Const n R ρ Pmin *
      Real.sqrt (4 * (1 + 2 * R * lipConst n ρ Pmin) + 1)) * Real.sqrt (Real.log (δ⁻¹)) := by
    positivity
  rw [lemma2ErrorBound_def, one_div_mul_eq_div, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  rw [policyEvalFuncBoundConst]; linarith
private lemma gradL2Bound_half_le_policyEvalGradBoundConst {n m : ℕ} (hn : 0 < n)
    (hm : n + 1 ≤ m) {ρ Pmin δ : ℝ} (hρ : 0 < ρ) (hPmin : 0 < Pmin)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    gradL2Bound n m ρ Pmin (δ / 2) ≤
      policyEvalGradBoundConst n ρ Pmin *
        ((Real.sqrt (Real.log (δ⁻¹)) + Real.sqrt (Real.log (m : ℝ))) / Real.sqrt (m : ℝ)) := by
  have hm2 : 2 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := by positivity
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog_m_nonneg : 0 ≤ Real.log (m : ℝ) := (half_le_log_nat_of_two_le hm2).trans' (by norm_num)
  have hlog_δ_nonneg : 0 ≤ Real.log (δ⁻¹) := Real.log_nonneg (one_le_inv₀ hδ.1 |>.mpr hδ.2.le)
  have hm_add_one_le : (m : ℝ) + 1 ≤ (m : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    nlinarith
  have hlog_m_add_one : Real.log ((m : ℝ) + 1) ≤ 2 * Real.log (m : ℝ) :=
    (Real.log_le_log (by positivity) hm_add_one_le).trans_eq (by simp)
  have hterm1 : Real.sqrt (((n : ℝ) + 1) * Real.log ((m : ℝ) + 1)) ≤
      Real.sqrt (2 * ((n : ℝ) + 1)) * Real.sqrt (Real.log (m : ℝ)) := by
    have hmul : ((n : ℝ) + 1) * Real.log ((m : ℝ) + 1) ≤
        (2 * ((n : ℝ) + 1)) * Real.log (m : ℝ) := by nlinarith
    exact (Real.sqrt_le_sqrt hmul).trans_eq (Real.sqrt_mul (by positivity) _)
  have h2n_le_m_sq : 2 * (n : ℝ) ≤ (m : ℝ) ^ 2 := by
    have h1 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    have h2 : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : n ≤ m)
    nlinarith
  have hlog_2n_δ : 2 * Real.log ((n : ℝ) / (δ / 2)) ≤ 4 * (Real.log (δ⁻¹) + Real.log (m : ℝ)) := by
    rw [show (n : ℝ) / (δ / 2) = (2 * (n : ℝ)) * δ⁻¹ by ring,
      Real.log_mul (by positivity) (inv_ne_zero hδ.1.ne')]
    have hlog_2n : Real.log (2 * (n : ℝ)) ≤ 2 * Real.log (m : ℝ) :=
      (Real.log_le_log (by positivity) h2n_le_m_sq).trans_eq (by simp)
    linarith
  have hterm2 : Real.sqrt (2 * Real.log ((n : ℝ) / (δ / 2))) ≤
      2 * (Real.sqrt (Real.log (δ⁻¹)) + Real.sqrt (Real.log (m : ℝ))) := by
    have hstep1 := Real.sqrt_le_sqrt hlog_2n_δ
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      at hstep1
    exact hstep1.trans (mul_le_mul_of_nonneg_left
      (sqrt_add_le_sqrt_add_sqrt hlog_δ_nonneg hlog_m_nonneg) zero_le_two)
  have hfac_eq : (Real.sqrt (n : ℝ) / Real.sqrt (m : ℝ)) * (8 * Real.pi ^ 2 * ρ / Pmin) *
        (8 * Real.sqrt (((n : ℝ) + 1) * Real.log ((m : ℝ) + 1)) +
          Real.sqrt (2 * Real.log ((n : ℝ) / (δ / 2)))) =
      ((Real.sqrt (n : ℝ) * (8 * Real.pi ^ 2 * ρ / Pmin)) *
        (8 * Real.sqrt (((n : ℝ) + 1) * Real.log ((m : ℝ) + 1)) +
          Real.sqrt (2 * Real.log ((n : ℝ) / (δ / 2))))) / Real.sqrt (m : ℝ) := by ring
  rw [gradL2Bound_def, hfac_eq, mul_div_assoc' (policyEvalGradBoundConst n ρ Pmin)]
  refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  rw [policyEvalGradBoundConst, mul_assoc (Real.sqrt (n : ℝ) * (8 * Real.pi ^ 2 * ρ / Pmin))]
  have hC_nn : 0 ≤ Real.sqrt (n : ℝ) * (8 * Real.pi ^ 2 * ρ / Pmin) := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hC_nn
  have hnonneg_extra : 0 ≤ 8 * Real.sqrt (2 * ((n : ℝ) + 1)) * Real.sqrt (Real.log (δ⁻¹)) := by
    positivity
  linarith
/-- **Equation (8)** (`\label{eq:PEBound}`, Section III-A, lines 75–82): under
`SatisfiesSmoothnessAssumption V_ϕ k ρ` (Assumption 1) and
`SatisfiesPositiveDensityAssumption R P Pmin` (Assumption 2) with $n \ge 1$ and $m \ge n + 1$, for
every $\delta \in (0, 1)$, with probability at least $1 - \delta$ over i.i.d. input parameters
$\theta \sim (\mathrm{sampleMeasure}\,R\,P)^{\otimes m}$, there exist output weights
$\boldsymbol{\Theta}^\top = (b, a, c)$ such that both the uniform value error
$\sup_{x \in \mathcal{B}} |V_\phi(x) - \boldsymbol{\Theta}\Phi(\mathbf{W}x + \mathbf{b})|$ (and
$\|V_\phi - \boldsymbol{\Theta}\Phi(\mathbf{W}\cdot + \mathbf{b})\|_{L_\infty(\mathcal{B})}$) and
the gradient error in $(2, L_\infty(\mathcal{B}))$-norm are simultaneously bounded by
$c \frac{\sqrt{\log(\delta^{-1})} + \sqrt{\log(m)}}{\sqrt{m}}$ where
$c = \mathrm{policyEvalBoundConst}\,n\,R\,\rho\,P_{\min} > 0$. -/
theorem policy_evaluation_high_prob_bound {n m k : ℕ} (hn : 0 < n) (hm : n + 1 ≤ m)
    {V_ϕ : EuclideanSpace ℝ (Fin n) → ℝ} {R ρ Pmin : ℝ} {P : SampleParam n → ℝ}
    (hV : SatisfiesSmoothnessAssumption V_ϕ k ρ)
    (hP : SatisfiesPositiveDensityAssumption R P Pmin) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ sampleMeasure R P).real
      {θ : Fin m → SampleParam n |
        ∃ (a : EuclideanSpace ℝ (Fin n)) (b : ℝ) (c : Fin m → ℝ),
          lInfNormOnBall R (fun x ↦ peBlockNetEval a b c θ x - V_ϕ x) ≤
            policyEvalBoundConst n R ρ Pmin *
              ((Real.sqrt (Real.log (δ⁻¹)) + Real.sqrt (Real.log (m : ℝ))) / Real.sqrt (m : ℝ)) ∧
          sSup ((fun x ↦ |V_ϕ x - peBlockNetEval a b c θ x|) '' closedBallR n R) ≤
            policyEvalBoundConst n R ρ Pmin *
              ((Real.sqrt (Real.log (δ⁻¹)) + Real.sqrt (Real.log (m : ℝ))) / Real.sqrt (m : ℝ)) ∧
          vecL2LInfNormOnBall R (fun x ↦ ∇ V_ϕ x - ∇ (peBlockNetEval a b c θ) x) ≤
            policyEvalBoundConst n R ρ Pmin *
              ((Real.sqrt (Real.log (δ⁻¹)) + Real.sqrt (Real.log (m : ℝ))) / Real.sqrt (m : ℝ)) ∧
          vecL2LInfNormOnBall R (fun x ↦ ∇ V_ϕ x - shallowReluGrad a c θ x) ≤
            policyEvalBoundConst n R ρ Pmin *
              ((Real.sqrt (Real.log (δ⁻¹)) + Real.sqrt (Real.log (m : ℝ))) /
                Real.sqrt (m : ℝ))} := by
  have hm_pos : 0 < m := by omega
  have hR : 0 < R := hP.1; have hρ : 0 < ρ := hV.2.1; have hPmin : 0 < Pmin := hP.2.1
  have : IsProbabilityMeasure (sampleMeasure R P) := hP.2.2.2.2
  let μ_m := Measure.pi fun _ : Fin m ↦ sampleMeasure R P
  have hrep := isIntegralRepresentation_of_smoothness hn hR hV
  set g := integralKernelG V_ϕ; set a := integralVecA V_ϕ R; set b := integralScalarB V_ϕ R
  have hδ2 : δ / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
  set B₁ : ℝ := lemma2ErrorBound n m R ρ Pmin (δ / 2)
  set B₂ : ℝ := gradL2Bound n m ρ Pmin (δ / 2)
  set Bound : ℝ := policyEvalBoundConst n R ρ Pmin *
    ((Real.sqrt (Real.log (δ⁻¹)) + Real.sqrt (Real.log (m : ℝ))) / Real.sqrt (m : ℝ))
  have hfac_nn : 0 ≤ (Real.sqrt (Real.log (δ⁻¹)) + Real.sqrt (Real.log (m : ℝ))) /
      Real.sqrt (m : ℝ) := by positivity
  have hB₁_le : B₁ ≤ Bound := by
    refine (lemma2ErrorBound_half_le_policyEvalFuncBoundConst hn hm hR hρ hPmin hδ).trans ?_
    dsimp only [Bound, policyEvalBoundConst]
    have hpos := policyEvalGradBoundConst_pos hn hρ hPmin; nlinarith
  have hB₂_le : B₂ ≤ Bound := by
    refine (gradL2Bound_half_le_policyEvalGradBoundConst hn hm hρ hPmin hδ).trans ?_
    dsimp only [Bound, policyEvalBoundConst]
    have hpos := policyEvalFuncBoundConst_pos hn hR hρ hPmin; nlinarith
  set G₁ : Set (Fin m → SampleParam n) :=
    {θ | zClamped V_ϕ R g P a b θ ≤ B₁} ∩ {θ | ∀ i : Fin m, (θ i).2 ∈ Set.Icc (-R) R}
  have hG₁c_le : μ_m.real G₁ᶜ ≤ δ / 2 := by
    have hEz := integral_zClamped_le (m := m) hn hm_pos hρ hrep hP
    have hsum_le : (∫ θ', zClamped V_ϕ R g P a b θ' ∂μ_m) +
        4 * betaConst n R ρ Pmin * Real.sqrt (Real.log ((δ / 2)⁻¹)) / Real.sqrt (m : ℝ) ≤ B₁ := by
      dsimp only [B₁]; rw [lemma2ErrorBound_def, kappa1Const_def]
      have hrew : 4 * betaConst n R ρ Pmin * Real.sqrt (Real.log ((δ / 2)⁻¹)) / Real.sqrt (m : ℝ) =
          (1 / Real.sqrt (m : ℝ)) *
            (4 * betaConst n R ρ Pmin * Real.sqrt (Real.log ((δ / 2)⁻¹))) := by ring
      linarith
    have hsub_tail : {θ : Fin m → SampleParam n | B₁ < zClamped V_ϕ R g P a b θ} ⊆
        {θ : Fin m → SampleParam n | (∫ θ', zClamped V_ϕ R g P a b θ' ∂μ_m) +
          4 * betaConst n R ρ Pmin * Real.sqrt (Real.log ((δ / 2)⁻¹)) / Real.sqrt (m : ℝ) ≤
            zClamped V_ϕ R g P a b θ} := fun _ hθ ↦ hsum_le.trans (le_of_lt hθ)
    have htail : μ_m.real {θ | B₁ < zClamped V_ϕ R g P a b θ} ≤ δ / 2 :=
      (measureReal_mono hsub_tail).trans
        (measureReal_zClamped_ge_integral_add_le hn hm_pos hρ hrep hP hδ2)
    have hsupp_zero : μ_m.real {θ : Fin m → SampleParam n |
        ∀ i : Fin m, (θ i).2 ∈ Set.Icc (-R) R}ᶜ = 0 := by
      have h0 : μ_m {θ : Fin m → SampleParam n | ∀ i : Fin m, (θ i).2 ∈ Set.Icc (-R) R}ᶜ = 0 :=
        ae_iff.mp (ae_forall_snd_mem_Icc_pi_sampleMeasure hP)
      rw [Measure.real, h0, ENNReal.toReal_zero]
    have hcompl_eq : G₁ᶜ = {θ | B₁ < zClamped V_ϕ R g P a b θ} ∪
        {θ : Fin m → SampleParam n | ∀ i : Fin m, (θ i).2 ∈ Set.Icc (-R) R}ᶜ := by
      ext θ; simp [G₁, not_le]
    rw [hcompl_eq]; exact (measureReal_union_le _ _).trans (by linarith)
  set E₂ : Set (Fin m → SampleParam n) :=
    {θ | vecLInfLInfNormOnBall R (fun x ↦ importanceSamplingGrad a g P θ x - ∇ V_ϕ x) ≤
        gradLInfBound n m ρ Pmin (δ / 2) ∧
      vecL2LInfNormOnBall R (fun x ↦ importanceSamplingGrad a g P θ x - ∇ V_ϕ x) ≤ B₂}
  have hE₂_ge : 1 - δ / 2 ≤ μ_m.real E₂ :=
    lemma3_importanceSamplingGrad_approx hn hm hρ.le hrep hP hδ2
  set Target : Set (Fin m → SampleParam n) :=
    {θ : Fin m → SampleParam n |
      ∃ (a' : EuclideanSpace ℝ (Fin n)) (b' : ℝ) (c : Fin m → ℝ),
        lInfNormOnBall R (fun x ↦ peBlockNetEval a' b' c θ x - V_ϕ x) ≤ Bound ∧
        sSup ((fun x ↦ |V_ϕ x - peBlockNetEval a' b' c θ x|) '' closedBallR n R) ≤ Bound ∧
        vecL2LInfNormOnBall R (fun x ↦ ∇ V_ϕ x - ∇ (peBlockNetEval a' b' c θ) x) ≤ Bound ∧
        vecL2LInfNormOnBall R (fun x ↦ ∇ V_ϕ x - shallowReluGrad a' c θ x) ≤ Bound}
  have hsub : E₂ ⊆ Target ∪ G₁ᶜ := fun θ hθ₂ ↦ by
    by_cases hθ₁ : θ ∈ G₁
    · refine Or.inl ⟨a, b, importanceCoeffs g P θ, ?_, ?_, ?_, ?_⟩
      · have heq : (fun x ↦ peBlockNetEval a b (importanceCoeffs g P θ) θ x - V_ϕ x) =
            (fun x ↦ importanceSamplingNet a b g P θ x - V_ϕ x) := by
          ext x; rw [peBlockNetEval_eq_shallowReluNet, shallowReluNet_importanceCoeffs]
        rw [heq, ← zClamped_eq_lInfNormOnBall_of_forall_mem hm_pos hR P hrep hθ₁.2]
        exact hθ₁.1.trans hB₁_le
      · have heq : ((fun x ↦ |V_ϕ x - peBlockNetEval a b (importanceCoeffs g P θ) θ x|) ''
            closedBallR n R) =
            ((fun x ↦ |importanceSamplingNet a b g P θ x - V_ϕ x|) '' closedBallR n R) := by
          ext y; simp only [mem_image]; constructor <;> rintro ⟨x, hx, rfl⟩ <;> refine ⟨x, hx, ?_⟩
          · rw [peBlockNetEval_eq_shallowReluNet, shallowReluNet_importanceCoeffs, abs_sub_comm]
          · rw [peBlockNetEval_eq_shallowReluNet, shallowReluNet_importanceCoeffs, abs_sub_comm]
        rw [heq, ← zClamped_eq_csSup_importanceSamplingNet_sub_of_forall_mem
          hm_pos V_ϕ R g P a b hθ₁.2]
        exact hθ₁.1.trans hB₁_le
      · have hfun : peBlockNetEval a b (importanceCoeffs g P θ) θ =
            importanceSamplingNet a b g P θ := by
          ext x; rw [peBlockNetEval_eq_shallowReluNet, shallowReluNet_importanceCoeffs]
        have hsymm : vecL2LInfNormOnBall R
              (fun x ↦ ∇ V_ϕ x - ∇ (importanceSamplingNet a b g P θ) x) =
            vecL2LInfNormOnBall R
              (fun x ↦ ∇ (importanceSamplingNet a b g P θ) x - ∇ V_ϕ x) := by
          simp only [vecL2LInfNormOnBall_def, norm_sub_rev]
        rw [hfun, hsymm, vecL2LInfNormOnBall_gradient_importanceSamplingNet_sub]
        exact hθ₂.2.trans hB₂_le
      · have hsymm : vecL2LInfNormOnBall R
            (fun x ↦ ∇ V_ϕ x - shallowReluGrad a (importanceCoeffs g P θ) θ x) =
            vecL2LInfNormOnBall R (fun x ↦ importanceSamplingGrad a g P θ x - ∇ V_ϕ x) := by
          simp only [vecL2LInfNormOnBall_def, shallowReluGrad_importanceCoeffs, norm_sub_rev]
        rw [hsymm]; exact hθ₂.2.trans hB₂_le
    · exact Or.inr hθ₁
  have hunion : μ_m.real E₂ ≤ μ_m.real Target + μ_m.real G₁ᶜ :=
    (measureReal_mono hsub).trans (measureReal_union_le Target G₁ᶜ)
  linarith
private lemma peRate_le_of_fourth_pow_le {m : ℕ} (hm : 1 ≤ m) (δ : ℝ) :
    (Real.sqrt (Real.log (δ⁻¹)) + Real.sqrt (Real.log (m : ℝ))) / Real.sqrt (m : ℝ) ≤
      (Real.sqrt (Real.log (δ⁻¹)) + 2) / Real.sqrt (Real.sqrt (m : ℝ)) := by
  set u : ℝ := Real.sqrt (Real.sqrt (m : ℝ))
  have hm_ge_one : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hsqrt_m_ge_one : 1 ≤ Real.sqrt (m : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hm_ge_one
  have hu_ge_one : 1 ≤ u := by
    dsimp only [u]; rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hsqrt_m_ge_one
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu_ge_one
  have hu_sq : u ^ 2 = Real.sqrt (m : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hu_fourth : u ^ 4 = (m : ℝ) := by
    calc u ^ 4 = (u ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (m : ℝ)) ^ 2 := by rw [hu_sq]
      _ = (m : ℝ) := Real.sq_sqrt (by positivity)
  have hlog_u_le : Real.log u ≤ u :=
    (Real.log_le_sub_one_of_pos hu_pos).trans (by linarith)
  have hlog_m_le : Real.log (m : ℝ) ≤ (2 * u) ^ 2 := by
    rw [← hu_fourth, Real.log_pow, Nat.cast_ofNat]; nlinarith
  have hsqrt_log_m_le : Real.sqrt (Real.log (m : ℝ)) ≤ 2 * u :=
    (Real.sqrt_le_sqrt hlog_m_le).trans_eq (Real.sqrt_sq (by positivity))
  have hlog_δ_nn : 0 ≤ Real.sqrt (Real.log (δ⁻¹)) := Real.sqrt_nonneg _
  rw [← hu_sq]
  calc (Real.sqrt (Real.log (δ⁻¹)) + Real.sqrt (Real.log (m : ℝ))) / u ^ 2
    _ ≤ (Real.sqrt (Real.log (δ⁻¹)) * u + 2 * u) / u ^ 2 :=
      div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg u)
    _ = ((Real.sqrt (Real.log (δ⁻¹)) + 2) * u) / (u * u) := by ring
    _ = (Real.sqrt (Real.log (δ⁻¹)) + 2) / u := mul_div_mul_right _ u hu_pos.ne'
/-- **Equation (7)** (`\label{eq:jointError}`, Section III-A, lines 29–34 and 84): under
Assumption 1 (`SatisfiesSmoothnessAssumption V_ϕ k ρ`) and Assumption 2
(`SatisfiesPositiveDensityAssumption R P Pmin`) with $n \ge 1$, for every prescribed error
tolerance $\epsilon > 0$ and confidence parameter $\delta \in (0, 1)$, there exists a neuron count
threshold $M_0 \ge n + 1$ such that for all $m \ge M_0$, with probability at least $1 - \delta$
over $\theta \sim (\mathrm{sampleMeasure}\,R\,P)^{\otimes m}$, there exist output weights
$\boldsymbol{\Theta}^\top = (b, a, c)$ achieving joint function and gradient approximation error at
most $\epsilon$ on $\mathcal{B} = \mathrm{closedBallR}\,n\,R$. -/
theorem policy_evaluation_joint_error_lt_eps {n k : ℕ} (hn : 0 < n)
    {V_ϕ : EuclideanSpace ℝ (Fin n) → ℝ} {R ρ Pmin : ℝ} {P : SampleParam n → ℝ}
    (hV : SatisfiesSmoothnessAssumption V_ϕ k ρ)
    (hP : SatisfiesPositiveDensityAssumption R P Pmin)
    {ε : ℝ} (hε : 0 < ε) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ M₀ : ℕ, n + 1 ≤ M₀ ∧ ∀ m : ℕ, M₀ ≤ m →
      1 - δ ≤ (Measure.pi fun _ : Fin m ↦ sampleMeasure R P).real
        {θ : Fin m → SampleParam n |
          ∃ (a : EuclideanSpace ℝ (Fin n)) (b : ℝ) (c : Fin m → ℝ),
            lInfNormOnBall R (fun x ↦ peBlockNetEval a b c θ x - V_ϕ x) ≤ ε ∧
            sSup ((fun x ↦ |V_ϕ x - peBlockNetEval a b c θ x|) '' closedBallR n R) ≤ ε ∧
            vecL2LInfNormOnBall R (fun x ↦ ∇ V_ϕ x - ∇ (peBlockNetEval a b c θ) x) ≤ ε ∧
            vecL2LInfNormOnBall R (fun x ↦ ∇ V_ϕ x - shallowReluGrad a c θ x) ≤ ε} := by
  have : IsProbabilityMeasure (sampleMeasure R P) := hP.2.2.2.2
  set C := policyEvalBoundConst n R ρ Pmin
  have hC_pos : 0 < C := policyEvalBoundConst_pos hn hP.1 hV.2.1 hP.2.1
  set K := C * (Real.sqrt (Real.log (δ⁻¹)) + 2) / ε
  have hK_pos : 0 < K := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (K ^ 4)
  refine ⟨max (n + 1) N, le_max_left _ _, fun m hm ↦ ?_⟩
  have hm_n1 : n + 1 ≤ m := (le_max_left (n + 1) N).trans hm
  have hm_N : N ≤ m := (le_max_right (n + 1) N).trans hm
  have hm_one : 1 ≤ m := by omega
  have hK4_le_m : K ^ 4 ≤ (m : ℝ) := hN.le.trans (by exact_mod_cast hm_N)
  have hK_le_fourth : K ≤ Real.sqrt (Real.sqrt (m : ℝ)) := by
    have h1 := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hK4_le_m)
    rwa [show K ^ 4 = (K ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg K), Real.sqrt_sq hK_pos.le] at h1
  have hbound_le_ε : C * ((Real.sqrt (Real.log (δ⁻¹)) + Real.sqrt (Real.log (m : ℝ))) /
      Real.sqrt (m : ℝ)) ≤ ε := by
    have hrate := peRate_le_of_fourth_pow_le hm_one δ
    calc C * ((Real.sqrt (Real.log (δ⁻¹)) + Real.sqrt (Real.log (m : ℝ))) / Real.sqrt (m : ℝ))
      _ ≤ C * ((Real.sqrt (Real.log (δ⁻¹)) + 2) / Real.sqrt (Real.sqrt (m : ℝ))) :=
        mul_le_mul_of_nonneg_left hrate hC_pos.le
      _ = (C * (Real.sqrt (Real.log (δ⁻¹)) + 2)) / Real.sqrt (Real.sqrt (m : ℝ)) :=
        mul_div_assoc' _ _ _
      _ ≤ (C * (Real.sqrt (Real.log (δ⁻¹)) + 2)) / K :=
        div_le_div_of_nonneg_left (by positivity) hK_pos hK_le_fourth
      _ = ε := by dsimp only [K]; field_simp [hC_pos.ne', hε.ne']
  refine (policy_evaluation_high_prob_bound hn hm_n1 hV hP hδ).trans ?_
  refine measureReal_mono fun θ ⟨a, b, c, h1, h2, h3, h4⟩ ↦
    ⟨a, b, c, h1.trans hbound_le_ε, h2.trans hbound_le_ε,
      h3.trans hbound_le_ε, h4.trans hbound_le_ε⟩
/-! ### 3. Scalar Numerical Example and Source Erratum Analysis (Section III-B, Lines 86–129) -/
/-- Drift term $f(x) = 0$ in the 1D numerical example (Section III-B, line 90). -/
def example1DF (_x : ℝ) : ℝ := 0
/-- Input gain $g(x) = 1$ in the 1D numerical example (Section III-B, line 91). -/
def example1DG (_x : ℝ) : ℝ := 1
/-- Control policy $\phi(x) = -\tanh(5x)$ in the 1D numerical example (Section III-B, line 92). -/
def example1DPolicy (x : ℝ) : ℝ := -Real.tanh (5 * x)
/-- State running cost $q(x) = \frac{1}{2}x^2$ as printed in Section III-B, line 93. -/
def example1DStateCostPaper (x : ℝ) : ℝ := (1 / 2) * x ^ 2
/-- Control cost weight $R = 1$ in the 1D numerical example (Section III-B, line 94). -/
def example1DControlWeight : ℝ := 1
/-- Closed-form value function $V_\phi(x) = \frac{1}{5}\log(\cosh(5x))$ in the 1D numerical example
(Section III-B, line 98). -/
def example1DValue (x : ℝ) : ℝ := (1 / 5) * Real.log (Real.cosh (5 * x))
lemma example1DValue_def (x : ℝ) : example1DValue x = (1 / 5) * Real.log (Real.cosh (5 * x)) := rfl
/-- At the origin $x = 0$, $V_\phi(0) = \frac{1}{5}\log(\cosh 0) = 0$. -/
@[simp] theorem example1DValue_zero : example1DValue 0 = 0 := by simp [example1DValue_def]
/-- For every nonzero state $x \ne 0$, $\cosh(5x) > 1$ and therefore $V_\phi(x) > 0$. -/
theorem example1DValue_pos_of_ne_zero {x : ℝ} (hx : x ≠ 0) : 0 < example1DValue x := by
  rw [example1DValue_def]
  have hy : 5 * x ≠ 0 := mul_ne_zero (by norm_num) hx
  have hexp_ne : Real.exp (5 * x) ≠ 1 := by
    rcases lt_or_gt_of_ne hy with hlt | hgt
    · exact (Real.exp_lt_one_iff.mpr hlt).ne
    · exact (Real.one_lt_exp_iff.mpr hgt).ne'
  have hsq_pos : 0 < (Real.exp (5 * x) - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hexp_ne)
  have hprod : Real.exp (-(5 * x)) * Real.exp (5 * x) = 1 := by rw [← Real.exp_add]; simp
  have hId : (Real.exp (5 * x) + Real.exp (-(5 * x))) / 2 - 1 =
      Real.exp (-(5 * x)) * (Real.exp (5 * x) - 1) ^ 2 / 2 := by
    have h1 : Real.exp (-(5 * x)) * (Real.exp (5 * x) - 1) ^ 2 =
        (Real.exp (-(5 * x)) * Real.exp (5 * x)) * Real.exp (5 * x) -
          2 * (Real.exp (-(5 * x)) * Real.exp (5 * x)) + Real.exp (-(5 * x)) := by ring
    rw [hprod] at h1; linarith
  have hcosh_gt_one : 1 < Real.cosh (5 * x) := by
    rw [Real.cosh_eq]
    have hpos : 0 < Real.exp (-(5 * x)) * (Real.exp (5 * x) - 1) ^ 2 / 2 := by positivity
    linarith
  exact mul_pos (by norm_num) (Real.log_pos hcosh_gt_one)
private lemma hasDerivAt_real_cosh (y : ℝ) : HasDerivAt Real.cosh (Real.sinh y) y := by
  have hfn : Real.cosh = fun t : ℝ ↦ (Real.exp t + Real.exp (-t)) / 2 := funext Real.cosh_eq
  rw [hfn, Real.sinh_eq]
  have h1 : HasDerivAt Real.exp (Real.exp y) y := Real.hasDerivAt_exp y
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (Real.exp (-y) * (-1)) y :=
    ((hasDerivAt_id y).neg).exp
  exact ((h1.add h2).div_const 2).congr_deriv (by ring)
/-- For all $x \in \mathbb{R}$, $V_\phi(x) = \frac{1}{5}\log(\cosh(5x))$ has derivative
$V_\phi'(x) = \tanh(5x)$. -/
theorem hasDerivAt_example1DValue (x : ℝ) : HasDerivAt example1DValue (Real.tanh (5 * x)) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ 5 * y) 5 x := by
    simpa using (hasDerivAt_id x).const_mul (5 : ℝ)
  have hcosh : HasDerivAt (fun y : ℝ ↦ Real.cosh (5 * y)) (Real.sinh (5 * x) * 5) x :=
    (hasDerivAt_real_cosh (5 * x)).comp x hlin
  have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (Real.cosh (5 * y)))
      (Real.sinh (5 * x) * 5 / Real.cosh (5 * x)) x :=
    hcosh.log (Real.cosh_pos (5 * x)).ne'
  have hval : HasDerivAt example1DValue
      ((1 / 5 : ℝ) * (Real.sinh (5 * x) * 5 / Real.cosh (5 * x))) x := hlog.const_mul (1 / 5 : ℝ)
  exact hval.congr_deriv (by rw [Real.tanh_eq_sinh_div_cosh]; ring)
/-- Pointwise derivative identity $\frac{d}{dx} V_\phi(x) = \tanh(5x)$. -/
@[simp] theorem deriv_example1DValue (x : ℝ) : deriv example1DValue x = Real.tanh (5 * x) :=
  (hasDerivAt_example1DValue x).deriv
/-- 1D specialization of the policy evaluation PDE residual (line 21):
$q(x) + \frac{1}{2} R \phi(x)^2 + V_\phi'(x)(f(x) + g(x)\phi(x))$. -/
def example1DPDEResidual (q : ℝ → ℝ) (x : ℝ) : ℝ :=
  q x + (1 / 2) * example1DControlWeight * (example1DPolicy x) ^ 2 +
    deriv example1DValue x * (example1DF x + example1DG x * example1DPolicy x)
lemma example1DPDEResidual_def (q : ℝ → ℝ) (x : ℝ) :
    example1DPDEResidual q x =
      q x + (1 / 2) * example1DControlWeight * (example1DPolicy x) ^ 2 +
        deriv example1DValue x * (example1DF x + example1DG x * example1DPolicy x) := rfl
/-- With the printed state cost $q(x) = \frac{1}{2}x^2$ (line 93), the 1D policy evaluation PDE
residual equals $\frac{1}{2}(x^2 - \tanh^2(5x))$. -/
theorem example1DPDEResidual_paper_eq (x : ℝ) :
    example1DPDEResidual example1DStateCostPaper x =
      (1 / 2) * (x ^ 2 - (Real.tanh (5 * x)) ^ 2) := by
  rw [example1DPDEResidual_def, example1DStateCostPaper, example1DControlWeight,
    example1DPolicy, example1DF, example1DG, deriv_example1DValue]
  ring
/-- For every $y \in \mathbb{R}$, $|\tanh y| < 1$ and $\tanh^2 y < 1$. -/
theorem sq_tanh_lt_one (y : ℝ) : (Real.tanh y) ^ 2 < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_pow, div_lt_one (sq_pos_of_pos (Real.cosh_pos y))]
  linarith [Real.cosh_sq_sub_sinh_sq y]
/-- **Source Erratum Counterexample** (`policyEvaluation.tex`, lines 89–99): at $x = 1$, the printed
parameters $f(x) = 0$, $g(x) = 1$, $\phi(x) = -\tanh(5x)$, $q(x) = \frac{1}{2}x^2$, $R = 1$, and
$V_\phi(x) = \frac{1}{5}\log(\cosh(5x))$ yield a strictly positive PDE residual
$\frac{1}{2}(1 - \tanh^2 5) > 0$. -/
theorem example1DPDEResidual_paper_one_pos :
    0 < example1DPDEResidual example1DStateCostPaper 1 := by
  rw [example1DPDEResidual_paper_eq, one_pow, mul_one]; linarith [sq_tanh_lt_one 5]
/-- At $x = 1$, the printed 1D PDE residual is nonzero, so $V_\phi(x) = \frac{1}{5}\log(\cosh(5x))$
does not satisfy the policy evaluation PDE (line 21) for $q(x) = \frac{1}{2}x^2$. -/
theorem example1DPDEResidual_paper_one_ne_zero :
    example1DPDEResidual example1DStateCostPaper 1 ≠ 0 :=
  example1DPDEResidual_paper_one_pos.ne'
/-- Repaired state cost $q_{\mathrm{rep}}(x) = \frac{1}{2}\tanh^2(5x)$ under which
$V_\phi(x) = \frac{1}{5}\log(\cosh(5x))$ is the exact analytic solution of the policy evaluation
PDE (line 21). -/
def example1DStateCostRepaired (x : ℝ) : ℝ := (1 / 2) * (Real.tanh (5 * x)) ^ 2
lemma example1DStateCostRepaired_def (x : ℝ) :
    example1DStateCostRepaired x = (1 / 2) * (Real.tanh (5 * x)) ^ 2 := rfl
/-- **Repaired 1D Policy Evaluation PDE Identity**: under
$q_{\mathrm{rep}}(x) = \frac{1}{2}\tanh^2(5x)$, $V_\phi(x) = \frac{1}{5}\log(\cosh(5x))$ satisfies
the policy evaluation PDE residual identity
$\mathrm{example1DPDEResidual}\,\mathrm{example1DStateCostRepaired}\,x = 0$ for all
$x \in \mathbb{R}$. -/
@[simp] theorem example1DPDEResidual_repaired_eq_zero (x : ℝ) :
    example1DPDEResidual example1DStateCostRepaired x = 0 := by
  rw [example1DPDEResidual_def, example1DStateCostRepaired, example1DControlWeight,
    example1DPolicy, example1DF, example1DG, deriv_example1DValue]
  ring
/-- Normalized sinc function $\mathrm{sinc}_\pi(u) = \frac{\sin(\pi u)}{\pi u}$ for $u \ne 0$ and
$1$ at $u = 0$ (Section III-B, line 105). -/
def sincPi (u : ℝ) : ℝ := if u = 0 then 1 else Real.sin (Real.pi * u) / (Real.pi * u)
lemma sincPi_def (u : ℝ) :
    sincPi u = if u = 0 then 1 else Real.sin (Real.pi * u) / (Real.pi * u) := rfl
@[simp] theorem sincPi_zero : sincPi 0 = 1 := by simp [sincPi_def]
/-- For all $u \in \mathbb{R}$, $|\mathrm{sinc}_\pi(u)| \le 1$. -/
theorem abs_sincPi_le_one (u : ℝ) : |sincPi u| ≤ 1 := by
  rw [sincPi_def]; split_ifs with hu
  · simp
  · rw [abs_div, div_le_one (abs_pos.mpr (mul_ne_zero Real.pi_ne_zero hu))]
    exact Real.abs_sin_le_abs
/-- Fourier transform
$\hat{r}(\omega) = 3\left(\frac{\sin(\pi\omega / 5)}{\pi\omega / 5}\right)^5
\frac{\sin(3\pi\omega)}{3\pi\omega}$ of the 1D cutoff multiplier $r(x)$
(Section III-B, line 105). -/
def example1DMultiplierFourier (ω : ℝ) : ℝ := 3 * (sincPi (ω / 5)) ^ 5 * sincPi (3 * ω)
lemma example1DMultiplierFourier_def (ω : ℝ) :
    example1DMultiplierFourier ω = 3 * (sincPi (ω / 5)) ^ 5 * sincPi (3 * ω) := rfl
@[simp] theorem example1DMultiplierFourier_zero : example1DMultiplierFourier 0 = 3 := by
  simp [example1DMultiplierFourier_def]
/-- For every frequency $\omega \in \mathbb{R}$, $|\hat{r}(\omega)| \le 3$. -/
theorem abs_example1DMultiplierFourier_le_three (ω : ℝ) :
    |example1DMultiplierFourier ω| ≤ 3 := by
  rw [example1DMultiplierFourier_def, abs_mul, abs_mul, abs_pow,
    abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  have h1 : |sincPi (ω / 5)| ^ 5 ≤ 1 := pow_le_one₀ (abs_nonneg _) (abs_sincPi_le_one (ω / 5))
  have h2 : |sincPi (3 * ω)| ≤ 1 := abs_sincPi_le_one (3 * ω)
  calc 3 * |sincPi (ω / 5)| ^ 5 * |sincPi (3 * ω)|
    _ ≤ 3 * 1 * 1 := by gcongr
    _ = 3 := by ring
end Papers.arxiv_2410_05071
