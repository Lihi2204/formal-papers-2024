module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Zuyev, Peter Benner, "Iterative
   approximations of periodic trajectories for nonlinear systems with discontinuous inputs",
   arXiv:2401.00310 (v1), https://arxiv.org/abs/2401.00310v1, DOI:
   https://doi.org/10.1109/LCSYS.2025.3579409. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_00310.Defs

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Controlled Non-Isothermal Chemical Reaction Model, Algorithms 1–2, and Bang-Bang Controls

This module formalizes Section 4 of Zuyev and Benner (`arXiv:2401.00310v1`):

- The controlled non-isothermal chemical reaction system (4.1) (`ChemReactionParams`,
  `chemStateDomain`, `chemControlBox`, `chemLinearMatrix`, `chemArrheniusRate`, `chemNonlinearity`,
  `chemJacobianAtZero`) and the hydrolysis reaction parameter set (4.2) (`hydrolysisParams`),
  together with convexity and closedness of the state and control domains, explicit diagonal matrix
  exponential formula, nonresonance verification $(A1)$, and steady-state equilibrium properties.
- The autonomous variational fundamental matrix $\Phi_{x^{(0)}}(t) = e^{t(A + g'(0))}$ at the zero
  initial trajectory $x^{(0)} \equiv 0$ (`autonomousFundamentalMatrix`), its matrix differential
  equation (`hasDerivAt_autonomousFundamentalMatrix`), and its time-reversal inverse
  (`inv_autonomousFundamentalMatrix`).
- Uniform time discretization (`gridStep`, `gridTime`), Algorithm 1 (simple iteration with
  rectangle quadrature, `alg1PartialSum`, `alg1BoundaryConst`, `alg1Step`, `alg1Iter`) and its
  exact discrete periodicity (`alg1Step_periodic`, `alg1Iter_periodic`), Algorithm 2 (modified
  Newton's method with rectangle quadrature, `alg2MatrixMx`, `alg2MatrixM`, `alg2Defect`,
  `alg2VarSum`, `alg2ConstCs`, `alg2ConstCx`, `alg2Step`, `alg2Iter`) and its fixed-point
  stationarity under zero defect (`alg2Step_of_alg2Defect_eq_zero`), and the discrete integral
  residual $d^{(k)}$ in (4.6) (`discreteNodeResidual`, `discreteIntegralResidual`,
  `discreteNodeResidual_alg1Step`).
- General piecewise-constant bang-bang control parameterization (4.3) (`bangBangControl`), its
  $L^\infty[0, \tau]$ admissibility (`isAdmissibleControl_bangBangControl`), and the 5-interval
  chemical reactor bang-bang control law (4.4)–(4.5) (`chemSwitchingVecs`, `chemSwitchingTimes`,
  `chemBangBangControl`).
-/

public section

open Filter MeasureTheory Set
open scoped Matrix Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2401_00310

/-! ### Part 1: Controlled Non-Isothermal Chemical Reaction Model (Equations (4.1)–(4.2)) -/

/-- Physical and control parameters of the non-isothermal chemical reaction model (4.1)–(4.2). -/
structure ChemReactionParams where
  /-- Dimensionless kinetic pre-exponential factor for concentration. -/
  k₁ : ℝ
  /-- Dimensionless thermal reaction factor for temperature. -/
  k₂ : ℝ
  /-- Reaction order exponent $\gamma$. -/
  γ : ℝ
  /-- Dimensionless activation energy parameter $\varkappa$. -/
  varkappa : ℝ
  /-- Linear decay rate $\varphi_1$ of dimensionless concentration. -/
  φ₁ : ℝ
  /-- Linear decay rate $\varphi_2$ of dimensionless temperature. -/
  φ₂ : ℝ
  /-- Lower bound $u_1^{\min}$ on the inlet-concentration control input. -/
  u₁_min : ℝ
  /-- Upper bound $u_1^{\max}$ on the inlet-concentration control input. -/
  u₁_max : ℝ
  /-- Lower bound $u_2^{\min}$ on the cooling-jacket temperature control input. -/
  u₂_min : ℝ
  /-- Upper bound $u_2^{\max}$ on the cooling-jacket temperature control input. -/
  u₂_max : ℝ

/-- Physical state domain $D = \{(x_1, x_2)^\top \in \mathbb{R}^2 \mid x_1 > -1 \wedge x_2 > -1\}$
from (4.1), ensuring positive physical concentration and absolute temperature. -/
def chemStateDomain : Set (StateVec 2) :=
  {x | -1 < x.ofLp 0 ∧ -1 < x.ofLp 1}

theorem chemStateDomain_def :
    chemStateDomain = {x : StateVec 2 | -1 < x.ofLp 0 ∧ -1 < x.ofLp 1} := by rfl

@[simp]
theorem mem_chemStateDomain_iff {x : StateVec 2} :
    x ∈ chemStateDomain ↔ -1 < x.ofLp 0 ∧ -1 < x.ofLp 1 := by rfl

/-- The reference steady-state origin $x = 0$ belongs to the physical domain $D$. -/
theorem zero_mem_chemStateDomain : (0 : StateVec 2) ∈ chemStateDomain := by
  simp [chemStateDomain]

/-- The physical state domain $D$ is convex. -/
theorem convex_chemStateDomain : Convex ℝ chemStateDomain := by
  intro x hx y hy a b ha hb hab
  exact ⟨convex_Ioi (-1 : ℝ) hx.1 hy.1 ha hb hab, convex_Ioi (-1 : ℝ) hx.2 hy.2 ha hb hab⟩

/-- Control constraint box
$U = \{(u_1, u_2)^\top \in \mathbb{R}^2 \mid u_1 \in [u_1^{\min}, u_1^{\max}] \wedge
u_2 \in [u_2^{\min}, u_2^{\max}]\}$ from (4.1). -/
def chemControlBox (p : ChemReactionParams) : Set (StateVec 2) :=
  {u | u.ofLp 0 ∈ Set.Icc p.u₁_min p.u₁_max ∧ u.ofLp 1 ∈ Set.Icc p.u₂_min p.u₂_max}

theorem chemControlBox_def (p : ChemReactionParams) :
    chemControlBox p =
      {u : StateVec 2 |
        u.ofLp 0 ∈ Set.Icc p.u₁_min p.u₁_max ∧ u.ofLp 1 ∈ Set.Icc p.u₂_min p.u₂_max} := by rfl

@[simp]
theorem mem_chemControlBox_iff {p : ChemReactionParams} {u : StateVec 2} :
    u ∈ chemControlBox p ↔
      u.ofLp 0 ∈ Set.Icc p.u₁_min p.u₁_max ∧ u.ofLp 1 ∈ Set.Icc p.u₂_min p.u₂_max := by rfl

/-- The control constraint box $U$ is convex. -/
theorem convex_chemControlBox (p : ChemReactionParams) : Convex ℝ (chemControlBox p) := by
  intro x hx y hy a b ha hb hab
  exact ⟨convex_Icc p.u₁_min p.u₁_max hx.1 hy.1 ha hb hab,
    convex_Icc p.u₂_min p.u₂_max hx.2 hy.2 ha hb hab⟩

/-- The control constraint box $U$ is closed in $\mathbb{R}^2$. -/
theorem isClosed_chemControlBox (p : ChemReactionParams) : IsClosed (chemControlBox p) := by
  have h0 : Continuous (fun u : StateVec 2 ↦ u.ofLp 0) :=
    (continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)
  have h1 : Continuous (fun u : StateVec 2 ↦ u.ofLp 1) :=
    (continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)
  exact (isClosed_Icc.preimage h0).inter (isClosed_Icc.preimage h1)

/-- Diagonal linear matrix $A = \mathrm{diag}(-\phi_1, -\phi_2)$ of the chemical reactor model
(4.1). -/
def chemLinearMatrix (p : ChemReactionParams) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![(-p.φ₁), (-p.φ₂)]

theorem chemLinearMatrix_def (p : ChemReactionParams) :
    chemLinearMatrix p = Matrix.diagonal ![(-p.φ₁), (-p.φ₂)] := by rfl

private lemma matExp_diagonal {n : ℕ} (d : Fin n → ℝ) (t : ℝ) :
    matExp (Matrix.diagonal d) t = Matrix.diagonal (fun i ↦ Real.exp (t * d i)) := by
  rw [matExp_def, ← Matrix.diagonal_smul, Matrix.exp_diagonal, Pi.exp_def]
  congr 1
  ext i
  rw [Pi.smul_apply, smul_eq_mul, Real.exp_eq_exp_ℝ]

/-- Explicit diagonal matrix exponential formula for the chemical reactor linear matrix:
$e^{tA} = \mathrm{diag}(e^{-t\phi_1}, e^{-t\phi_2})$. -/
theorem matExp_chemLinearMatrix (p : ChemReactionParams) (t : ℝ) :
    matExp (chemLinearMatrix p) t =
      Matrix.diagonal ![Real.exp (-t * p.φ₁), Real.exp (-t * p.φ₂)] := by
  rw [chemLinearMatrix_def, matExp_diagonal]
  congr 1
  ext i
  fin_cases i <;> simp [mul_neg]

/-- If $\phi_1 \neq 0$, $\phi_2 \neq 0$, and $\tau \neq 0$, then the chemical reactor matrix
$A = \mathrm{diag}(-\phi_1, -\phi_2)$ satisfies the nonresonance condition $(A1)$:
$\det(e^{-\tau A} - I) \neq 0$. -/
theorem hasNonresonantPeriod_chemLinearMatrix {p : ChemReactionParams} {τ : ℝ}
    (hφ₁ : p.φ₁ ≠ 0) (hφ₂ : p.φ₂ ≠ 0) (hτ : τ ≠ 0) :
    HasNonresonantPeriod (chemLinearMatrix p) τ := by
  rw [hasNonresonantPeriod_iff, matExp_chemLinearMatrix]
  have hdiag :
      Matrix.diagonal ![Real.exp (- -τ * p.φ₁), Real.exp (- -τ * p.φ₂)] - 1 =
        Matrix.diagonal ![Real.exp (τ * p.φ₁) - 1, Real.exp (τ * p.φ₂) - 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hdiag, Matrix.det_diagonal, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  refine mul_ne_zero ?_ ?_
  · exact sub_ne_zero.mpr fun h ↦
      mul_ne_zero hτ hφ₁ (Real.exp_injective (h.trans Real.exp_zero.symm))
  · exact sub_ne_zero.mpr fun h ↦
      mul_ne_zero hτ hφ₂ (Real.exp_injective (h.trans Real.exp_zero.symm))

/-- Arrhenius reaction rate $(x_1 + 1)^\gamma e^{-\varkappa / (x_2 + 1)}$ appearing in (4.1). -/
noncomputable def chemArrheniusRate (p : ChemReactionParams) (x : StateVec 2) : ℝ :=
  (x.ofLp 0 + 1) ^ p.γ * Real.exp (-p.varkappa / (x.ofLp 1 + 1))

theorem chemArrheniusRate_def (p : ChemReactionParams) (x : StateVec 2) :
    chemArrheniusRate p x =
      (x.ofLp 0 + 1) ^ p.γ * Real.exp (-p.varkappa / (x.ofLp 1 + 1)) := by rfl

/-- At the origin $x = 0$, the Arrhenius reaction rate equals $e^{-\varkappa}$. -/
@[simp]
theorem chemArrheniusRate_zero (p : ChemReactionParams) :
    chemArrheniusRate p 0 = Real.exp (-p.varkappa) := by
  simp [chemArrheniusRate]

/-- Nonlinear reaction vector field $g(x)$ from equation (4.1). -/
noncomputable def chemNonlinearity (p : ChemReactionParams) (x : StateVec 2) : StateVec 2 :=
  WithLp.toLp 2
    ![p.k₁ * Real.exp (-p.varkappa) - chemArrheniusRate p x,
      p.k₂ * Real.exp (-p.varkappa) - chemArrheniusRate p x]

theorem chemNonlinearity_def (p : ChemReactionParams) (x : StateVec 2) :
    chemNonlinearity p x =
      WithLp.toLp 2
        ![p.k₁ * Real.exp (-p.varkappa) - chemArrheniusRate p x,
          p.k₂ * Real.exp (-p.varkappa) - chemArrheniusRate p x] := by rfl

/-- For unit dimensionless pre-exponential factors $k_1 = k_2 = 1$, $g(0) = 0$, so $x = 0$ is the
trivial steady-state equilibrium for $u \equiv 0$. -/
theorem chemNonlinearity_zero_of_unit_rates {p : ChemReactionParams}
    (hk₁ : p.k₁ = 1) (hk₂ : p.k₂ = 1) :
    chemNonlinearity p 0 = 0 := by
  ext i
  fin_cases i <;> simp [chemNonlinearity, hk₁, hk₂]

/-- For the literal vector field $g(x)$ printed in equation (4.1), the origin $x = 0$ is an
equilibrium ($g(0) = 0$) if and only if $k_1 = 1$ and $k_2 = 1$. -/
theorem chemNonlinearity_zero_eq_zero_iff (p : ChemReactionParams) :
    chemNonlinearity p 0 = 0 ↔ p.k₁ = 1 ∧ p.k₂ = 1 := by
  constructor
  · intro h
    have h0 := congrArg (fun v : StateVec 2 ↦ v.ofLp 0) h
    have h1 := congrArg (fun v : StateVec 2 ↦ v.ofLp 1) h
    simp only [chemNonlinearity_def, chemArrheniusRate_zero, WithLp.ofLp_toLp,
      Matrix.cons_val_zero, Matrix.cons_val_one, WithLp.ofLp_zero, Pi.zero_apply] at h0 h1
    have hexp : Real.exp (-p.varkappa) ≠ 0 := Real.exp_ne_zero _
    have hk₁ : (p.k₁ - 1) * Real.exp (-p.varkappa) = 0 := by linarith
    have hk₂ : (p.k₂ - 1) * Real.exp (-p.varkappa) = 0 := by linarith
    exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hk₁).resolve_right hexp),
      sub_eq_zero.mp ((mul_eq_zero.mp hk₂).resolve_right hexp)⟩
  · rintro ⟨hk₁, hk₂⟩
    exact chemNonlinearity_zero_of_unit_rates hk₁ hk₂

/-- Factored chemical reaction nonlinearity with $k_1, k_2$ multiplying the rate deviation
$e^{-\varkappa} - (x_1 + 1)^\gamma e^{-\varkappa / (x_2 + 1)}$, for which $x = 0$ is always an
equilibrium regardless of $k_1, k_2$. -/
noncomputable def chemNonlinearityFactored (p : ChemReactionParams) (x : StateVec 2) :
    StateVec 2 :=
  WithLp.toLp 2
    ![p.k₁ * (Real.exp (-p.varkappa) - chemArrheniusRate p x),
      p.k₂ * (Real.exp (-p.varkappa) - chemArrheniusRate p x)]

theorem chemNonlinearityFactored_def (p : ChemReactionParams) (x : StateVec 2) :
    chemNonlinearityFactored p x =
      WithLp.toLp 2
        ![p.k₁ * (Real.exp (-p.varkappa) - chemArrheniusRate p x),
          p.k₂ * (Real.exp (-p.varkappa) - chemArrheniusRate p x)] := by rfl

/-- For the factored chemical reaction nonlinearity, $x = 0$ is always an equilibrium. -/
@[simp]
theorem chemNonlinearityFactored_zero (p : ChemReactionParams) :
    chemNonlinearityFactored p 0 = 0 := by
  ext i
  fin_cases i <;> simp [chemNonlinearityFactored]

/-- Jacobian matrix $G_0 = g'(0)$ of the chemical nonlinearity $g$ at $x = 0$:
$$g'(0) = \begin{pmatrix} -\gamma e^{-\varkappa} & -\varkappa e^{-\varkappa} \\
-\gamma e^{-\varkappa} & -\varkappa e^{-\varkappa} \end{pmatrix}.$$ -/
noncomputable def chemJacobianAtZero (p : ChemReactionParams) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-p.γ * Real.exp (-p.varkappa), -p.varkappa * Real.exp (-p.varkappa);
     -p.γ * Real.exp (-p.varkappa), -p.varkappa * Real.exp (-p.varkappa)]

theorem chemJacobianAtZero_def (p : ChemReactionParams) :
    chemJacobianAtZero p =
      !![-p.γ * Real.exp (-p.varkappa), -p.varkappa * Real.exp (-p.varkappa);
         -p.γ * Real.exp (-p.varkappa), -p.varkappa * Real.exp (-p.varkappa)] := by rfl

private lemma hasFDerivAt_chemArrheniusRate_zero (p : ChemReactionParams) :
    HasFDerivAt (chemArrheniusRate p)
      ((p.γ * Real.exp (-p.varkappa)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (p.varkappa * Real.exp (-p.varkappa)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) 0 := by
  have hd_add : HasDerivAt (fun r : ℝ ↦ r + 1) 1 (0 : ℝ) :=
    (hasDerivAt_id (0 : ℝ)).add_const 1
  have hrpow : HasDerivAt (fun r : ℝ ↦ (r + 1) ^ p.γ) p.γ (0 : ℝ) := by
    have h := hd_add.rpow_const (p := p.γ) (Or.inl (by norm_num))
    simpa [one_mul, zero_add] using h
  have hf1 :
      HasFDerivAt (fun x : StateVec 2 ↦ (x.ofLp 0 + 1) ^ p.γ)
        (p.γ • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) 0 := by
    have h := hrpow.comp_hasFDerivAt (0 : StateVec 2)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
    simpa [Function.comp_def, EuclideanSpace.coe_proj] using h
  have hexp :
      HasDerivAt (fun r : ℝ ↦ Real.exp (-p.varkappa / (r + 1)))
        (p.varkappa * Real.exp (-p.varkappa)) (0 : ℝ) := by
    have hdiv : HasDerivAt (fun r : ℝ ↦ -p.varkappa / (r + 1)) p.varkappa (0 : ℝ) := by
      simpa [Pi.div_def] using (hasDerivAt_const (0 : ℝ) (-p.varkappa)).div hd_add (by norm_num)
    simpa [mul_comm] using hdiv.exp
  have hf2 :
      HasFDerivAt (fun x : StateVec 2 ↦ Real.exp (-p.varkappa / (x.ofLp 1 + 1)))
        ((p.varkappa * Real.exp (-p.varkappa)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) 0 := by
    have h := hexp.comp_hasFDerivAt (0 : StateVec 2)
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
    simpa [Function.comp_def, EuclideanSpace.coe_proj] using h
  have hmul := hf1.mul hf2
  have hfun :
      (fun x : StateVec 2 ↦ (x.ofLp 0 + 1) ^ p.γ) *
        (fun x : StateVec 2 ↦ Real.exp (-p.varkappa / (x.ofLp 1 + 1))) =
      chemArrheniusRate p := by
    ext x
    rfl
  rw [hfun] at hmul
  convert hmul using 1
  ext v
  simp [smul_smul]
  ring

private lemma hasFDerivAt_toLp_two {φ₀ φ₁ : StateVec 2 → ℝ} {L₀ L₁ : StateVec 2 →L[ℝ] ℝ}
    (h₀ : HasFDerivAt φ₀ L₀ 0) (h₁ : HasFDerivAt φ₁ L₁ 0)
    (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hM0 : ∀ v : StateVec 2, L₀ v = (M *ᵥ v.ofLp) 0)
    (hM1 : ∀ v : StateVec 2, L₁ v = (M *ᵥ v.ofLp) 1) :
    HasFDerivAt (fun x : StateVec 2 ↦ WithLp.toLp 2 ![φ₀ x, φ₁ x]) (matCLM M) 0 := by
  have hpi :
      HasFDerivAt (fun x : StateVec 2 ↦ fun i : Fin 2 ↦ ![φ₀, φ₁] i x)
        (ContinuousLinearMap.pi ![L₀, L₁]) 0 :=
    hasFDerivAt_pi.mpr fun i ↦ by
      fin_cases i
      · exact h₀
      · exact h₁
  have hcomp := ((EuclideanSpace.equiv (Fin 2) ℝ).symm).hasFDerivAt.comp (0 : StateVec 2) hpi
  have hfun :
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm ∘ fun x i ↦ ![φ₀, φ₁] i x) =
        fun x : StateVec 2 ↦ WithLp.toLp 2 ![φ₀ x, φ₁ x] := by
    ext x i
    fin_cases i <;> rfl
  rw [hfun] at hcomp
  convert hcomp using 1
  ext v i
  fin_cases i
  · simpa [ofLp_matCLM_apply] using (hM0 v).symm
  · simpa [ofLp_matCLM_apply] using (hM1 v).symm

/-- The matrix `chemJacobianAtZero p` is the Fréchet derivative (Jacobian) of the literal
chemical nonlinearity `chemNonlinearity p` at the origin $x = 0$. -/
theorem hasFDerivAt_chemNonlinearity_zero (p : ChemReactionParams) :
    HasFDerivAt (chemNonlinearity p) (matCLM (chemJacobianAtZero p)) 0 := by
  have hrate := hasFDerivAt_chemArrheniusRate_zero p
  have h0 := hrate.const_sub (p.k₁ * Real.exp (-p.varkappa))
  have h1 := hrate.const_sub (p.k₂ * Real.exp (-p.varkappa))
  refine hasFDerivAt_toLp_two h0 h1 (chemJacobianAtZero p) ?_ ?_ <;> intro v
  · simp [chemJacobianAtZero, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  · simp [chemJacobianAtZero, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring

/-- Jacobian matrix $G_0 = g'(0)$ of the factored chemical nonlinearity
`chemNonlinearityFactored p` at $x = 0$:
$$g'(0) = \begin{pmatrix} -k_1 \gamma e^{-\varkappa} & -k_1 \varkappa e^{-\varkappa} \\
-k_2 \gamma e^{-\varkappa} & -k_2 \varkappa e^{-\varkappa} \end{pmatrix}.$$ -/
noncomputable def chemJacobianFactoredAtZero (p : ChemReactionParams) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  !![-p.k₁ * p.γ * Real.exp (-p.varkappa), -p.k₁ * p.varkappa * Real.exp (-p.varkappa);
     -p.k₂ * p.γ * Real.exp (-p.varkappa), -p.k₂ * p.varkappa * Real.exp (-p.varkappa)]

theorem chemJacobianFactoredAtZero_def (p : ChemReactionParams) :
    chemJacobianFactoredAtZero p =
      !![-p.k₁ * p.γ * Real.exp (-p.varkappa), -p.k₁ * p.varkappa * Real.exp (-p.varkappa);
         -p.k₂ * p.γ * Real.exp (-p.varkappa), -p.k₂ * p.varkappa * Real.exp (-p.varkappa)] :=
  by rfl

/-- The matrix `chemJacobianFactoredAtZero p` is the Fréchet derivative (Jacobian) of the
factored chemical nonlinearity `chemNonlinearityFactored p` at the origin $x = 0$. -/
theorem hasFDerivAt_chemNonlinearityFactored_zero (p : ChemReactionParams) :
    HasFDerivAt (chemNonlinearityFactored p) (matCLM (chemJacobianFactoredAtZero p)) 0 := by
  have hdev := (hasFDerivAt_chemArrheniusRate_zero p).const_sub (Real.exp (-p.varkappa))
  have h0 := hdev.const_mul p.k₁
  have h1 := hdev.const_mul p.k₂
  refine hasFDerivAt_toLp_two h0 h1 (chemJacobianFactoredAtZero p) ?_ ?_ <;> intro v
  · simp [chemJacobianFactoredAtZero, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  · simp [chemJacobianFactoredAtZero, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring

/-- Numerical parameter set (4.2) for the acetic anhydride hydrolysis reaction
$\mathrm{(CH_3CO)_2 O + H_2 O \to 2\, CH_3 COOH}$. -/
noncomputable def hydrolysisParams : ChemReactionParams where
  k₁ := 5.819e7
  k₂ := -8.99e5
  γ := 1
  varkappa := 17.77
  φ₁ := 1
  φ₂ := 1
  u₁_min := -1.798
  u₁_max := 1.798
  u₂_min := -0.06663
  u₂_max := 0.06663

/-- For the hydrolysis parameters (4.2), the literal nonlinearity $g$ printed in (4.1) does not
vanish at the origin $x = 0$ (since $k_1 = 5.819 \times 10^7 \neq 1$). -/
theorem chemNonlinearity_hydrolysisParams_zero_ne_zero :
    chemNonlinearity hydrolysisParams 0 ≠ 0 := by
  intro h
  have hk₁ : hydrolysisParams.k₁ = 1 :=
    ((chemNonlinearity_zero_eq_zero_iff hydrolysisParams).mp h).1
  norm_num [hydrolysisParams] at hk₁

/-- The hydrolysis reaction parameter set (4.2) satisfies the nonresonance assumption $(A1)$ for
every period $\tau > 0$. -/
theorem hasNonresonantPeriod_hydrolysisParams {τ : ℝ} (hτ : 0 < τ) :
    HasNonresonantPeriod (chemLinearMatrix hydrolysisParams) τ :=
  hasNonresonantPeriod_chemLinearMatrix
    (by simp [hydrolysisParams]) (by simp [hydrolysisParams]) hτ.ne'

/-! ### Part 2: Autonomous Fundamental Matrix at $x^{(0)} \equiv 0$ -/

/-- Autonomous fundamental matrix $\Phi_{x^{(0)}}(t) = e^{t(A + G_0)}$ of the variational system
(3.3) around the zero initial trajectory $x^{(0)}(t) \equiv 0$, where $G_0 = g'(0)$. -/
noncomputable def autonomousFundamentalMatrix {n : ℕ}
    (A G₀ : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  matExp (A + G₀) t

theorem autonomousFundamentalMatrix_def {n : ℕ}
    (A G₀ : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    autonomousFundamentalMatrix A G₀ t = matExp (A + G₀) t := by rfl

@[simp]
theorem autonomousFundamentalMatrix_zero {n : ℕ} (A G₀ : Matrix (Fin n) (Fin n) ℝ) :
    autonomousFundamentalMatrix A G₀ 0 = 1 :=
  matExp_zero (A + G₀)

/-- Matrix differential equation $\dot{\Phi}_{x^{(0)}}(t) = (A + G_0) \Phi_{x^{(0)}}(t)$ for the
autonomous fundamental matrix at $x^{(0)} \equiv 0$. -/
theorem hasDerivAt_autonomousFundamentalMatrix {n : ℕ}
    (A G₀ : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    HasDerivAt (autonomousFundamentalMatrix A G₀)
      ((A + G₀) * autonomousFundamentalMatrix A G₀ t) t := by
  have hfun : autonomousFundamentalMatrix A G₀ = fun s ↦ NormedSpace.exp (s • (A + G₀)) :=
    funext fun s ↦ by rw [autonomousFundamentalMatrix_def, matExp_def]
  rw [hfun]
  exact hasDerivAt_exp_smul_const' (A + G₀) t

/-- Inverse formula $(\Phi_{x^{(0)}}(t))^{-1} = \Phi_{x^{(0)}}(-t) = e^{-t(A + G_0)}$ used in
Algorithm 2. -/
theorem inv_autonomousFundamentalMatrix {n : ℕ}
    (A G₀ : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    (autonomousFundamentalMatrix A G₀ t)⁻¹ = autonomousFundamentalMatrix A G₀ (-t) :=
  Matrix.inv_eq_left_inv (matExp_neg_mul_self (A + G₀) t)

/-! ### Part 3: Uniform Grid, Algorithm 1, Algorithm 2, and Discrete Residual (4.6) -/

/-- Time step size $\Delta t = \tau / n_G$ for a uniform grid of size $n_G$ on $[0, \tau]$. -/
noncomputable def gridStep (τ : ℝ) (nG : ℕ) : ℝ :=
  τ / (nG : ℝ)

theorem gridStep_def (τ : ℝ) (nG : ℕ) :
    gridStep τ nG = τ / (nG : ℝ) := by rfl

/-- Uniform grid node $t_j = j \Delta t$ for $j \in \mathbb{N}$. -/
noncomputable def gridTime (τ : ℝ) (nG j : ℕ) : ℝ :=
  (j : ℝ) * gridStep τ nG

theorem gridTime_def (τ : ℝ) (nG j : ℕ) :
    gridTime τ nG j = (j : ℝ) * gridStep τ nG := by rfl

@[simp]
theorem gridTime_zero (τ : ℝ) (nG : ℕ) :
    gridTime τ nG 0 = 0 := by
  simp [gridTime]

/-- At the right endpoint index $j = n_G$ with $n_G \neq 0$, the grid node equals the period:
$t_{n_G} = \tau$. -/
@[simp]
theorem gridTime_self {τ : ℝ} {nG : ℕ} (hnG : nG ≠ 0) :
    gridTime τ nG nG = τ := by
  have hnG' : (nG : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnG
  simp [gridTime, gridStep, mul_div_cancel₀ _ hnG']

/-- Cumulative rectangle-quadrature partial sum $S_j$ in Algorithm 1:
$S_0 = 0$ and $S_{j+1} = S_j + \Delta t \, e^{-t_j A} (u(t_j) + g(x_j))$. -/
noncomputable def alg1PartialSum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (g : StateVec n → StateVec n) (u : ℝ → StateVec n) (τ : ℝ) (nG : ℕ)
    (x : ℕ → StateVec n) : ℕ → StateVec n
  | 0 => 0
  | j + 1 =>
      alg1PartialSum A g u τ nG x j +
        gridStep τ nG • matExpCLM A (-gridTime τ nG j) (u (gridTime τ nG j) + g (x j))

@[simp]
theorem alg1PartialSum_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (g : StateVec n → StateVec n) (u : ℝ → StateVec n) (τ : ℝ) (nG : ℕ)
    (x : ℕ → StateVec n) :
    alg1PartialSum A g u τ nG x 0 = 0 := by rfl

@[simp]
theorem alg1PartialSum_succ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (g : StateVec n → StateVec n) (u : ℝ → StateVec n) (τ : ℝ) (nG : ℕ)
    (x : ℕ → StateVec n) (j : ℕ) :
    alg1PartialSum A g u τ nG x (j + 1) =
      alg1PartialSum A g u τ nG x j +
        gridStep τ nG • matExpCLM A (-gridTime τ nG j) (u (gridTime τ nG j) + g (x j)) := by rfl

theorem alg1PartialSum_eq_sum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (g : StateVec n → StateVec n) (u : ℝ → StateVec n) (τ : ℝ) (nG : ℕ)
    (x : ℕ → StateVec n) (j : ℕ) :
    alg1PartialSum A g u τ nG x j =
      ∑ i ∈ Finset.range j,
        gridStep τ nG • matExpCLM A (-gridTime τ nG i) (u (gridTime τ nG i) + g (x i)) := by
  induction j with
  | zero => simp
  | succ j ih => rw [alg1PartialSum_succ, ih, Finset.sum_range_succ]

/-- Discrete boundary constant vector $c = M_0 S_{n_G} = (e^{-\tau A} - I)^{-1} S_{n_G}$ in
Algorithm 1. -/
noncomputable def alg1BoundaryConst {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (g : StateVec n → StateVec n) (u : ℝ → StateVec n) (τ : ℝ) (nG : ℕ)
    (x : ℕ → StateVec n) : StateVec n :=
  matCLM (matExp A (-τ) - 1)⁻¹ (alg1PartialSum A g u τ nG x nG)

theorem alg1BoundaryConst_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (g : StateVec n → StateVec n) (u : ℝ → StateVec n) (τ : ℝ) (nG : ℕ)
    (x : ℕ → StateVec n) :
    alg1BoundaryConst A g u τ nG x =
      matCLM (matExp A (-τ) - 1)⁻¹ (alg1PartialSum A g u τ nG x nG) := by rfl

/-- Single-step discrete update operator of Algorithm 1:
$x^{(k)}_j = e^{t_j A} (c + S_j)$. -/
noncomputable def alg1Step {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (g : StateVec n → StateVec n) (u : ℝ → StateVec n) (τ : ℝ) (nG : ℕ)
    (x : ℕ → StateVec n) (j : ℕ) : StateVec n :=
  matExpCLM A (gridTime τ nG j)
    (alg1BoundaryConst A g u τ nG x + alg1PartialSum A g u τ nG x j)

theorem alg1Step_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (g : StateVec n → StateVec n) (u : ℝ → StateVec n) (τ : ℝ) (nG : ℕ)
    (x : ℕ → StateVec n) (j : ℕ) :
    alg1Step A g u τ nG x j =
      matExpCLM A (gridTime τ nG j)
        (alg1BoundaryConst A g u τ nG x + alg1PartialSum A g u τ nG x j) := by rfl

@[simp]
theorem alg1Step_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (g : StateVec n → StateVec n) (u : ℝ → StateVec n) (τ : ℝ) (nG : ℕ)
    (x : ℕ → StateVec n) :
    alg1Step A g u τ nG x 0 = alg1BoundaryConst A g u τ nG x := by
  simp [alg1Step]

/-- Iteration sequence $\{x^{(k)}_j\}$ of Algorithm 1 starting from $x^{(0)}_j = 0$. -/
noncomputable def alg1Iter {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (g : StateVec n → StateVec n) (u : ℝ → StateVec n) (τ : ℝ) (nG : ℕ) :
    ℕ → ℕ → StateVec n
  | 0 => fun _ ↦ 0
  | k + 1 => alg1Step A g u τ nG (alg1Iter A g u τ nG k)

@[simp]
theorem alg1Iter_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (g : StateVec n → StateVec n) (u : ℝ → StateVec n) (τ : ℝ) (nG j : ℕ) :
    alg1Iter A g u τ nG 0 j = 0 := by rfl

@[simp]
theorem alg1Iter_succ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (g : StateVec n → StateVec n) (u : ℝ → StateVec n) (τ : ℝ) (nG k j : ℕ) :
    alg1Iter A g u τ nG (k + 1) j =
      alg1Step A g u τ nG (alg1Iter A g u τ nG k) j := by rfl

/-- **Exact discrete periodicity of Algorithm 1**: under the nonresonance condition $(A1)$ and
$n_G \neq 0$, every single-step update `alg1Step` satisfies the periodic boundary condition
$x'_{n_G} = x'_0$ exactly. -/
theorem alg1Step_periodic {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (g : StateVec n → StateVec n) (u : ℝ → StateVec n) {τ : ℝ} {nG : ℕ}
    (hA1 : HasNonresonantPeriod A τ) (hnG : nG ≠ 0) (x : ℕ → StateVec n) :
    alg1Step A g u τ nG x nG = alg1Step A g u τ nG x 0 := by
  rw [alg1Step_zero, alg1Step_def, gridTime_self hnG]
  have hmul :
      matCLM (matExp A (-τ) - 1) (alg1BoundaryConst A g u τ nG x) =
        alg1PartialSum A g u τ nG x nG := by
    rw [alg1BoundaryConst_def, ← matCLM_mul_apply,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hasNonresonantPeriod_iff.mp hA1)),
      matCLM_one, ContinuousLinearMap.id_apply]
  have hcS :
      alg1BoundaryConst A g u τ nG x + alg1PartialSum A g u τ nG x nG =
        matExpCLM A (-τ) (alg1BoundaryConst A g u τ nG x) := by
    rw [← hmul, matCLM_sub, sub_apply, matCLM_one,
      ContinuousLinearMap.id_apply, ← matExpCLM_def, add_sub_cancel]
  rw [hcS, matExpCLM_apply_neg_self]

/-- **Exact discrete periodicity of all Algorithm 1 iterates**: under $(A1)$ and $n_G \neq 0$,
$x^{(k)}_{n_G} = x^{(k)}_0$ for every iteration $k \in \mathbb{N}$. -/
theorem alg1Iter_periodic {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (g : StateVec n → StateVec n) (u : ℝ → StateVec n) {τ : ℝ} {nG : ℕ}
    (hA1 : HasNonresonantPeriod A τ) (hnG : nG ≠ 0) (k : ℕ) :
    alg1Iter A g u τ nG k nG = alg1Iter A g u τ nG k 0 := by
  cases k with
  | zero => rfl
  | succ k => exact alg1Step_periodic g u hA1 hnG (alg1Iter A g u τ nG k)

/-- Discrete auxiliary matrix
$M_x = \Delta t \, (e^{-\tau A} - I)^{-1} \sum_{j=0}^{n_G - 1} e^{-t_j A} G_0 \Psi_j - I$
approximating (3.6) in Algorithm 2. -/
noncomputable def alg2MatrixMx {n : ℕ} (A G₀ : Matrix (Fin n) (Fin n) ℝ)
    (τ : ℝ) (nG : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  gridStep τ nG •
    ((matExp A (-τ) - 1)⁻¹ *
      ∑ j ∈ Finset.range nG,
        matExp A (-gridTime τ nG j) * G₀ *
          autonomousFundamentalMatrix A G₀ (gridTime τ nG j)) - 1

theorem alg2MatrixMx_def {n : ℕ} (A G₀ : Matrix (Fin n) (Fin n) ℝ)
    (τ : ℝ) (nG : ℕ) :
    alg2MatrixMx A G₀ τ nG =
      gridStep τ nG •
        ((matExp A (-τ) - 1)⁻¹ *
          ∑ j ∈ Finset.range nG,
            matExp A (-gridTime τ nG j) * G₀ *
              autonomousFundamentalMatrix A G₀ (gridTime τ nG j)) - 1 := by rfl

/-- Precomputed boundary multiplier matrix $M = M_x^{-1} (e^{-\tau A} - I)^{-1}$ in Algorithm 2. -/
noncomputable def alg2MatrixM {n : ℕ} (A G₀ : Matrix (Fin n) (Fin n) ℝ)
    (τ : ℝ) (nG : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  (alg2MatrixMx A G₀ τ nG)⁻¹ * (matExp A (-τ) - 1)⁻¹

theorem alg2MatrixM_def {n : ℕ} (A G₀ : Matrix (Fin n) (Fin n) ℝ)
    (τ : ℝ) (nG : ℕ) :
    alg2MatrixM A G₀ τ nG =
      (alg2MatrixMx A G₀ τ nG)⁻¹ * (matExp A (-τ) - 1)⁻¹ := by rfl

/-- Discrete defect vector $dy_j = e^{t_j A}(c + S_j) - x_j \approx P(x)(t_j)$ in Algorithm 2. -/
noncomputable def alg2Defect {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (g : StateVec n → StateVec n) (u : ℝ → StateVec n) (τ : ℝ) (nG : ℕ)
    (x : ℕ → StateVec n) (j : ℕ) : StateVec n :=
  alg1Step A g u τ nG x j - x j

theorem alg2Defect_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (g : StateVec n → StateVec n) (u : ℝ → StateVec n) (τ : ℝ) (nG : ℕ)
    (x : ℕ → StateVec n) (j : ℕ) :
    alg2Defect A g u τ nG x j = alg1Step A g u τ nG x j - x j := by rfl

/-- Variational partial sum $S_j \approx \int_0^{t_j} \Phi_{x^{(0)}}^{-1}(s) G_0 \, dy(s) \, ds$
in Algorithm 2 (line 567). -/
noncomputable def alg2VarSum {n : ℕ} (A G₀ : Matrix (Fin n) (Fin n) ℝ)
    (g : StateVec n → StateVec n) (u : ℝ → StateVec n) (τ : ℝ) (nG : ℕ)
    (x : ℕ → StateVec n) : ℕ → StateVec n
  | 0 => 0
  | j + 1 =>
      alg2VarSum A G₀ g u τ nG x j +
        gridStep τ nG •
          matCLM (autonomousFundamentalMatrix A G₀ (-gridTime τ nG j) * G₀)
            (alg2Defect A g u τ nG x j)

@[simp]
theorem alg2VarSum_zero {n : ℕ} (A G₀ : Matrix (Fin n) (Fin n) ℝ)
    (g : StateVec n → StateVec n) (u : ℝ → StateVec n) (τ : ℝ) (nG : ℕ)
    (x : ℕ → StateVec n) :
    alg2VarSum A G₀ g u τ nG x 0 = 0 := by rfl

@[simp]
theorem alg2VarSum_succ {n : ℕ} (A G₀ : Matrix (Fin n) (Fin n) ℝ)
    (g : StateVec n → StateVec n) (u : ℝ → StateVec n) (τ : ℝ) (nG : ℕ)
    (x : ℕ → StateVec n) (j : ℕ) :
    alg2VarSum A G₀ g u τ nG x (j + 1) =
      alg2VarSum A G₀ g u τ nG x j +
        gridStep τ nG •
          matCLM (autonomousFundamentalMatrix A G₀ (-gridTime τ nG j) * G₀)
            (alg2Defect A g u τ nG x j) := by rfl

/-- Cumulative vector $Cs$ approximating the integral in (3.5) in Algorithm 2 (line 569). -/
noncomputable def alg2ConstCs {n : ℕ} (A G₀ : Matrix (Fin n) (Fin n) ℝ)
    (g : StateVec n → StateVec n) (u : ℝ → StateVec n) (τ : ℝ) (nG : ℕ)
    (x : ℕ → StateVec n) : StateVec n :=
  ∑ j ∈ Finset.range nG,
    gridStep τ nG •
      matCLM (matExp A (-gridTime τ nG j) * G₀)
        (alg2Defect A g u τ nG x j +
          matCLM (autonomousFundamentalMatrix A G₀ (gridTime τ nG j))
            (alg2VarSum A G₀ g u τ nG x j))

theorem alg2ConstCs_def {n : ℕ} (A G₀ : Matrix (Fin n) (Fin n) ℝ)
    (g : StateVec n → StateVec n) (u : ℝ → StateVec n) (τ : ℝ) (nG : ℕ)
    (x : ℕ → StateVec n) :
    alg2ConstCs A G₀ g u τ nG x =
      ∑ j ∈ Finset.range nG,
        gridStep τ nG •
          matCLM (matExp A (-gridTime τ nG j) * G₀)
            (alg2Defect A g u τ nG x j +
              matCLM (autonomousFundamentalMatrix A G₀ (gridTime τ nG j))
                (alg2VarSum A G₀ g u τ nG x j)) := by rfl

/-- Vector $C_x = M \cdot Cs$ approximating (3.5) in Algorithm 2 (line 572). -/
noncomputable def alg2ConstCx {n : ℕ} (A G₀ : Matrix (Fin n) (Fin n) ℝ)
    (g : StateVec n → StateVec n) (u : ℝ → StateVec n) (τ : ℝ) (nG : ℕ)
    (x : ℕ → StateVec n) : StateVec n :=
  matCLM (alg2MatrixM A G₀ τ nG) (alg2ConstCs A G₀ g u τ nG x)

theorem alg2ConstCx_def {n : ℕ} (A G₀ : Matrix (Fin n) (Fin n) ℝ)
    (g : StateVec n → StateVec n) (u : ℝ → StateVec n) (τ : ℝ) (nG : ℕ)
    (x : ℕ → StateVec n) :
    alg2ConstCx A G₀ g u τ nG x =
      matCLM (alg2MatrixM A G₀ τ nG) (alg2ConstCs A G₀ g u τ nG x) := by rfl

/-- Single-step discrete modified-Newton update of Algorithm 2 (line 574):
$x^{(k)}_j = x^{(k-1)}_j + dy_j - \Psi_j (C_x - S_j)$. -/
noncomputable def alg2Step {n : ℕ} (A G₀ : Matrix (Fin n) (Fin n) ℝ)
    (g : StateVec n → StateVec n) (u : ℝ → StateVec n) (τ : ℝ) (nG : ℕ)
    (x : ℕ → StateVec n) (j : ℕ) : StateVec n :=
  x j + alg2Defect A g u τ nG x j -
    matCLM (autonomousFundamentalMatrix A G₀ (gridTime τ nG j))
      (alg2ConstCx A G₀ g u τ nG x - alg2VarSum A G₀ g u τ nG x j)

theorem alg2Step_def {n : ℕ} (A G₀ : Matrix (Fin n) (Fin n) ℝ)
    (g : StateVec n → StateVec n) (u : ℝ → StateVec n) (τ : ℝ) (nG : ℕ)
    (x : ℕ → StateVec n) (j : ℕ) :
    alg2Step A G₀ g u τ nG x j =
      x j + alg2Defect A g u τ nG x j -
        matCLM (autonomousFundamentalMatrix A G₀ (gridTime τ nG j))
          (alg2ConstCx A G₀ g u τ nG x - alg2VarSum A G₀ g u τ nG x j) := by rfl

/-- Iteration sequence $\{x^{(k)}_j\}$ of Algorithm 2 (modified Newton's method) starting from
$x^{(0)}_j = 0$. -/
noncomputable def alg2Iter {n : ℕ} (A G₀ : Matrix (Fin n) (Fin n) ℝ)
    (g : StateVec n → StateVec n) (u : ℝ → StateVec n) (τ : ℝ) (nG : ℕ) :
    ℕ → ℕ → StateVec n
  | 0 => fun _ ↦ 0
  | k + 1 => alg2Step A G₀ g u τ nG (alg2Iter A G₀ g u τ nG k)

@[simp]
theorem alg2Iter_zero {n : ℕ} (A G₀ : Matrix (Fin n) (Fin n) ℝ)
    (g : StateVec n → StateVec n) (u : ℝ → StateVec n) (τ : ℝ) (nG j : ℕ) :
    alg2Iter A G₀ g u τ nG 0 j = 0 := by rfl

@[simp]
theorem alg2Iter_succ {n : ℕ} (A G₀ : Matrix (Fin n) (Fin n) ℝ)
    (g : StateVec n → StateVec n) (u : ℝ → StateVec n) (τ : ℝ) (nG k j : ℕ) :
    alg2Iter A G₀ g u τ nG (k + 1) j =
      alg2Step A G₀ g u τ nG (alg2Iter A G₀ g u τ nG k) j := by rfl

private lemma alg2VarSum_eq_zero_of_alg2Defect_eq_zero {n : ℕ}
    (A G₀ : Matrix (Fin n) (Fin n) ℝ) (g : StateVec n → StateVec n) (u : ℝ → StateVec n)
    (τ : ℝ) (nG : ℕ) {x : ℕ → StateVec n}
    (hdef : ∀ j, alg2Defect A g u τ nG x j = 0) (j : ℕ) :
    alg2VarSum A G₀ g u τ nG x j = 0 := by
  induction j with
  | zero => rfl
  | succ j ih => simp [alg2VarSum_succ, ih, hdef j]

/-- **Fixed-point consistency of Algorithm 2**: if a grid trajectory $x$ has zero discrete defect
$dy_j = 0$ at all grid nodes, then the modified Newton step `alg2Step` leaves $x$ invariant. -/
theorem alg2Step_of_alg2Defect_eq_zero {n : ℕ}
    (A G₀ : Matrix (Fin n) (Fin n) ℝ) (g : StateVec n → StateVec n) (u : ℝ → StateVec n)
    (τ : ℝ) (nG : ℕ) {x : ℕ → StateVec n}
    (hdef : ∀ j, alg2Defect A g u τ nG x j = 0) (j : ℕ) :
    alg2Step A G₀ g u τ nG x j = x j := by
  have hvar : ∀ i, alg2VarSum A G₀ g u τ nG x i = 0 :=
    alg2VarSum_eq_zero_of_alg2Defect_eq_zero A G₀ g u τ nG hdef
  have hCs : alg2ConstCs A G₀ g u τ nG x = 0 := by
    simp [alg2ConstCs, hdef, hvar]
  simp [alg2Step, hdef, hvar, alg2ConstCx, hCs]

/-- Pointwise discrete variation-of-constants residual at node $t_j$ from equation (4.6):
$$r_j(x) = x_j - e^{t_j A} x_0 - \Delta t \sum_{i=0}^{j-1} e^{(t_j - t_i) A} (g(x_i) + u(t_i)).$$
-/
noncomputable def discreteNodeResidual {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (g : StateVec n → StateVec n) (u : ℝ → StateVec n) (τ : ℝ) (nG : ℕ)
    (x : ℕ → StateVec n) (j : ℕ) : StateVec n :=
  x j - matExpCLM A (gridTime τ nG j) (x 0) -
    gridStep τ nG •
      ∑ i ∈ Finset.range j,
        matExpCLM A (gridTime τ nG j - gridTime τ nG i) (g (x i) + u (gridTime τ nG i))

theorem discreteNodeResidual_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (g : StateVec n → StateVec n) (u : ℝ → StateVec n) (τ : ℝ) (nG : ℕ)
    (x : ℕ → StateVec n) (j : ℕ) :
    discreteNodeResidual A g u τ nG x j =
      x j - matExpCLM A (gridTime τ nG j) (x 0) -
        gridStep τ nG •
          ∑ i ∈ Finset.range j,
            matExpCLM A (gridTime τ nG j - gridTime τ nG i)
              (g (x i) + u (gridTime τ nG i)) := by rfl

/-- Maximum discrete integral residual $d^{(k)}$ over $0 < j \le n_G$ from equation (4.6). -/
noncomputable def discreteIntegralResidual {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (g : StateVec n → StateVec n) (u : ℝ → StateVec n) (τ : ℝ) (nG : ℕ)
    (x : ℕ → StateVec n) : ℝ :=
  Finset.sup' (Finset.Icc 1 (max 1 nG)) (by simp)
    (fun j ↦ ‖discreteNodeResidual A g u τ nG x j‖)

theorem discreteIntegralResidual_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (g : StateVec n → StateVec n) (u : ℝ → StateVec n) (τ : ℝ) (nG : ℕ)
    (x : ℕ → StateVec n) :
    discreteIntegralResidual A g u τ nG x =
      Finset.sup' (Finset.Icc 1 (max 1 nG)) (by simp)
        (fun j ↦ ‖discreteNodeResidual A g u τ nG x j‖) := by rfl

/-- Discrete variation-of-constants expansion of an Algorithm 1 step `x' = alg1Step A g u τ nG x`:
$x'_j = e^{t_j A} x'_0 + \Delta t \sum_{i=0}^{j-1} e^{(t_j - t_i) A} (g(x_i) + u(t_i))$. -/
theorem alg1Step_eq_exp_zero_add_sum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (g : StateVec n → StateVec n) (u : ℝ → StateVec n) (τ : ℝ) (nG : ℕ)
    (x : ℕ → StateVec n) (j : ℕ) :
    alg1Step A g u τ nG x j =
      matExpCLM A (gridTime τ nG j) (alg1Step A g u τ nG x 0) +
        gridStep τ nG •
          ∑ i ∈ Finset.range j,
            matExpCLM A (gridTime τ nG j - gridTime τ nG i)
              (g (x i) + u (gridTime τ nG i)) := by
  rw [alg1Step_zero, alg1Step_def, map_add]
  congr 1
  rw [alg1PartialSum_eq_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, ← matExpCLM_add_apply, ← sub_eq_add_neg, add_comm (u (gridTime τ nG i)) (g (x i))]

/-- **Exact residual formula for Algorithm 1 iterates**: the discrete variation-of-constants
residual (4.6) of `x' = alg1Step A g u τ nG x` equals
$$\Delta t \sum_{i=0}^{j-1} e^{(t_j - t_i) A} \bigl(g(x_i) - g(x'_i)\bigr),$$
depending solely on the nonlinearity increment $g(x_i) - g(x'_i)$ and vanishing identically whenever
$g$ is constant. -/
theorem discreteNodeResidual_alg1Step {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (g : StateVec n → StateVec n) (u : ℝ → StateVec n) (τ : ℝ) (nG : ℕ)
    (x : ℕ → StateVec n) (j : ℕ) :
    discreteNodeResidual A g u τ nG (alg1Step A g u τ nG x) j =
      gridStep τ nG •
        ∑ i ∈ Finset.range j,
          matExpCLM A (gridTime τ nG j - gridTime τ nG i)
            (g (x i) - g (alg1Step A g u τ nG x i)) := by
  rw [discreteNodeResidual_def, alg1Step_eq_exp_zero_add_sum, add_sub_cancel_left, ← smul_sub,
    ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← map_sub, add_sub_add_right_eq_sub]

/-! ### Part 4: Bang-Bang Control Parameterization (Equations (4.3)–(4.5)) -/

/-- Piecewise-constant bang-bang control parameterization (4.3) on a partition
$0 = \tau_0 < \tau_1 < \dots < \tau_N = \tau$:
$u(t) = \sum_{i=1}^N u^{(i)} \chi_{[\tau_{i-1}, \tau_i)}(t)$ for $t < \tau$ and
$u(\tau) = u^{(N)}$. -/
noncomputable def bangBangControl {n N : ℕ} (τ_nodes : Fin (N + 1) → ℝ)
    (u_vals : Fin N → StateVec n) (u_end : StateVec n) (t : ℝ) : StateVec n :=
  (∑ i : Fin N, (Set.Ico (τ_nodes i.castSucc) (τ_nodes i.succ)).indicator (fun _ ↦ u_vals i) t) +
    ({τ_nodes (Fin.last N)} : Set ℝ).indicator (fun _ ↦ u_end) t

theorem bangBangControl_def {n N : ℕ} (τ_nodes : Fin (N + 1) → ℝ)
    (u_vals : Fin N → StateVec n) (u_end : StateVec n) (t : ℝ) :
    bangBangControl τ_nodes u_vals u_end t =
      (∑ i : Fin N,
        (Set.Ico (τ_nodes i.castSucc) (τ_nodes i.succ)).indicator (fun _ ↦ u_vals i) t) +
      ({τ_nodes (Fin.last N)} : Set ℝ).indicator (fun _ ↦ u_end) t := by rfl

private lemma memLp_top_indicator_const {n : ℕ} {S : Set ℝ} (hS : MeasurableSet S)
    (v : StateVec n) (μ : Measure ℝ) :
    MemLp (S.indicator (fun _ ↦ v)) ⊤ μ :=
  memLp_top_of_bound (stronglyMeasurable_const.indicator hS).aestronglyMeasurable ‖v‖
    (Filter.Eventually.of_forall fun t ↦ norm_indicator_le_norm_self (fun _ ↦ v) t)

/-- Every piecewise-constant bang-bang control (4.3) belongs to $L^\infty([0, \tau]; \mathbb{R}^n)$
(`IsAdmissibleControl`). -/
theorem isAdmissibleControl_bangBangControl {n N : ℕ} (τ : ℝ)
    (τ_nodes : Fin (N + 1) → ℝ) (u_vals : Fin N → StateVec n) (u_end : StateVec n) :
    IsAdmissibleControl τ (bangBangControl τ_nodes u_vals u_end) := by
  rw [isAdmissibleControl_iff]
  have hsum :
      ∀ s : Finset (Fin N),
        MemLp
          (fun t ↦ ∑ i ∈ s,
            (Set.Ico (τ_nodes i.castSucc) (τ_nodes i.succ)).indicator (fun _ ↦ u_vals i) t)
          ⊤ (volume.restrict (Set.Icc 0 τ)) := by
    intro s
    classical
    refine Finset.induction_on s ?_ ?_
    · simp
    · intro a s ha ih
      have heq :
          (fun t ↦ ∑ i ∈ insert a s,
            (Set.Ico (τ_nodes i.castSucc) (τ_nodes i.succ)).indicator (fun _ ↦ u_vals i) t) =
          (fun t ↦
            (Set.Ico (τ_nodes a.castSucc) (τ_nodes a.succ)).indicator (fun _ ↦ u_vals a) t +
            ∑ i ∈ s,
              (Set.Ico (τ_nodes i.castSucc) (τ_nodes i.succ)).indicator (fun _ ↦ u_vals i) t) :=
        funext fun t ↦ Finset.sum_insert ha
      rw [heq]
      exact (memLp_top_indicator_const measurableSet_Ico (u_vals a) _).add ih
  have hend :
      MemLp (({τ_nodes (Fin.last N)} : Set ℝ).indicator (fun _ ↦ u_end))
        ⊤ (volume.restrict (Set.Icc 0 τ)) :=
    memLp_top_indicator_const (measurableSet_singleton _) u_end _
  exact (hsum Finset.univ).add hend

/-- The 5-interval bang-bang switching vectors $u^{(1)}, \dots, u^{(5)} \in \partial U$ from
equation (4.4). -/
noncomputable def chemSwitchingVecs (p : ChemReactionParams) : Fin 5 → StateVec 2 :=
  ![WithLp.toLp 2 ![p.u₁_max, p.u₂_min],
    WithLp.toLp 2 ![p.u₁_max, p.u₂_max],
    WithLp.toLp 2 ![p.u₁_max, p.u₂_min],
    -WithLp.toLp 2 ![p.u₁_max, p.u₂_min],
    -WithLp.toLp 2 ![p.u₁_max, p.u₂_max]]

theorem chemSwitchingVecs_def (p : ChemReactionParams) :
    chemSwitchingVecs p =
      ![WithLp.toLp 2 ![p.u₁_max, p.u₂_min],
        WithLp.toLp 2 ![p.u₁_max, p.u₂_max],
        WithLp.toLp 2 ![p.u₁_max, p.u₂_min],
        -WithLp.toLp 2 ![p.u₁_max, p.u₂_min],
        -WithLp.toLp 2 ![p.u₁_max, p.u₂_max]] := by rfl

/-- The 5-interval switching time partition
$(\tau_0, \tau_1, \tau_2, \tau_3, \tau_4, \tau_5) = (0, 0.1\tau, 0.3\tau, 0.5\tau, 0.8\tau, \tau)$
from equation (4.5). -/
noncomputable def chemSwitchingTimes (τ : ℝ) : Fin 6 → ℝ :=
  ![0, 0.1 * τ, 0.3 * τ, 0.5 * τ, 0.8 * τ, τ]

theorem chemSwitchingTimes_def (τ : ℝ) :
    chemSwitchingTimes τ = ![0, 0.1 * τ, 0.3 * τ, 0.5 * τ, 0.8 * τ, τ] := by rfl

/-- The 5-interval bang-bang control law $u(t)$ defined by (4.3)–(4.5) for the chemical reaction
system (4.1). -/
noncomputable def chemBangBangControl (p : ChemReactionParams) (τ : ℝ) : ℝ → StateVec 2 :=
  bangBangControl (chemSwitchingTimes τ) (chemSwitchingVecs p) (chemSwitchingVecs p 4)

theorem chemBangBangControl_def (p : ChemReactionParams) (τ : ℝ) :
    chemBangBangControl p τ =
      bangBangControl (chemSwitchingTimes τ) (chemSwitchingVecs p) (chemSwitchingVecs p 4) := by
  rfl

/-- Under symmetric box bounds $u_1^{\min} = -u_1^{\max} \le 0$ and
$u_2^{\min} = -u_2^{\max} \le 0$ (as in (4.2)), all five switching vectors $u^{(1)}, \dots, u^{(5)}$
in (4.4) belong to the control constraint box $U$. -/
theorem chemSwitchingVecs_mem_chemControlBox {p : ChemReactionParams}
    (hu₁ : p.u₁_min = -p.u₁_max) (hu₂ : p.u₂_min = -p.u₂_max)
    (h₁ : 0 ≤ p.u₁_max) (h₂ : 0 ≤ p.u₂_max) (i : Fin 5) :
    chemSwitchingVecs p i ∈ chemControlBox p := by
  fin_cases i <;>
    simp [chemSwitchingVecs, mem_chemControlBox_iff, hu₁, hu₂, h₁, h₂]

/-- For $\tau > 0$ and symmetric box bounds, the chemical bang-bang control (4.3)–(4.5) takes values
in the control box $U$ at every time $t \in [0, \tau]$. -/
theorem chemBangBangControl_mem_chemControlBox {p : ChemReactionParams} {τ t : ℝ}
    (hu₁ : p.u₁_min = -p.u₁_max) (hu₂ : p.u₂_min = -p.u₂_max)
    (h₁ : 0 ≤ p.u₁_max) (h₂ : 0 ≤ p.u₂_max) (hτ : 0 < τ) (ht : t ∈ Set.Icc 0 τ) :
    chemBangBangControl p τ t ∈ chemControlBox p := by
  have hmem := chemSwitchingVecs_mem_chemControlBox hu₁ hu₂ h₁ h₂
  rw [chemBangBangControl_def, bangBangControl_def, Fin.sum_univ_five]
  change (Set.Ico (0 : ℝ) (0.1 * τ)).indicator (fun _ ↦ chemSwitchingVecs p 0) t +
    (Set.Ico (0.1 * τ) (0.3 * τ)).indicator (fun _ ↦ chemSwitchingVecs p 1) t +
    (Set.Ico (0.3 * τ) (0.5 * τ)).indicator (fun _ ↦ chemSwitchingVecs p 2) t +
    (Set.Ico (0.5 * τ) (0.8 * τ)).indicator (fun _ ↦ chemSwitchingVecs p 3) t +
    (Set.Ico (0.8 * τ) τ).indicator (fun _ ↦ chemSwitchingVecs p 4) t +
    ({τ} : Set ℝ).indicator (fun _ ↦ chemSwitchingVecs p 4) t ∈ chemControlBox p
  rcases ht with ⟨ht0, htτ⟩
  by_cases h01 : t < 0.1 * τ
  · have hm0 : t ∈ Set.Ico 0 (0.1 * τ) := ⟨ht0, h01⟩
    have hm1 : t ∉ Set.Ico (0.1 * τ) (0.3 * τ) := fun h ↦ by linarith [h.1]
    have hm2 : t ∉ Set.Ico (0.3 * τ) (0.5 * τ) := fun h ↦ by linarith [h.1]
    have hm3 : t ∉ Set.Ico (0.5 * τ) (0.8 * τ) := fun h ↦ by linarith [h.1]
    have hm4 : t ∉ Set.Ico (0.8 * τ) τ := fun h ↦ by linarith [h.1]
    have hm5 : t ∉ ({τ} : Set ℝ) := fun h ↦ by
      rw [Set.mem_singleton_iff] at h; linarith
    simp only [Set.indicator_of_mem hm0, Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm2,
      Set.indicator_of_notMem hm3, Set.indicator_of_notMem hm4, Set.indicator_of_notMem hm5,
      add_zero]
    exact hmem 0
  · push Not at h01
    by_cases h13 : t < 0.3 * τ
    · have hm0 : t ∉ Set.Ico 0 (0.1 * τ) := fun h ↦ by linarith [h.2]
      have hm1 : t ∈ Set.Ico (0.1 * τ) (0.3 * τ) := ⟨h01, h13⟩
      have hm2 : t ∉ Set.Ico (0.3 * τ) (0.5 * τ) := fun h ↦ by linarith [h.1]
      have hm3 : t ∉ Set.Ico (0.5 * τ) (0.8 * τ) := fun h ↦ by linarith [h.1]
      have hm4 : t ∉ Set.Ico (0.8 * τ) τ := fun h ↦ by linarith [h.1]
      have hm5 : t ∉ ({τ} : Set ℝ) := fun h ↦ by
        rw [Set.mem_singleton_iff] at h; linarith
      simp only [Set.indicator_of_notMem hm0, Set.indicator_of_mem hm1, Set.indicator_of_notMem hm2,
        Set.indicator_of_notMem hm3, Set.indicator_of_notMem hm4, Set.indicator_of_notMem hm5,
        zero_add, add_zero]
      exact hmem 1
    · push Not at h13
      by_cases h35 : t < 0.5 * τ
      · have hm0 : t ∉ Set.Ico 0 (0.1 * τ) := fun h ↦ by linarith [h.2]
        have hm1 : t ∉ Set.Ico (0.1 * τ) (0.3 * τ) := fun h ↦ by linarith [h.2]
        have hm2 : t ∈ Set.Ico (0.3 * τ) (0.5 * τ) := ⟨h13, h35⟩
        have hm3 : t ∉ Set.Ico (0.5 * τ) (0.8 * τ) := fun h ↦ by linarith [h.1]
        have hm4 : t ∉ Set.Ico (0.8 * τ) τ := fun h ↦ by linarith [h.1]
        have hm5 : t ∉ ({τ} : Set ℝ) := fun h ↦ by
          rw [Set.mem_singleton_iff] at h; linarith
        simp only [Set.indicator_of_notMem hm0, Set.indicator_of_notMem hm1,
          Set.indicator_of_mem hm2, Set.indicator_of_notMem hm3, Set.indicator_of_notMem hm4,
          Set.indicator_of_notMem hm5, zero_add, add_zero]
        exact hmem 2
      · push Not at h35
        by_cases h58 : t < 0.8 * τ
        · have hm0 : t ∉ Set.Ico 0 (0.1 * τ) := fun h ↦ by linarith [h.2]
          have hm1 : t ∉ Set.Ico (0.1 * τ) (0.3 * τ) := fun h ↦ by linarith [h.2]
          have hm2 : t ∉ Set.Ico (0.3 * τ) (0.5 * τ) := fun h ↦ by linarith [h.2]
          have hm3 : t ∈ Set.Ico (0.5 * τ) (0.8 * τ) := ⟨h35, h58⟩
          have hm4 : t ∉ Set.Ico (0.8 * τ) τ := fun h ↦ by linarith [h.1]
          have hm5 : t ∉ ({τ} : Set ℝ) := fun h ↦ by
            rw [Set.mem_singleton_iff] at h; linarith
          simp only [Set.indicator_of_notMem hm0, Set.indicator_of_notMem hm1,
            Set.indicator_of_notMem hm2, Set.indicator_of_mem hm3, Set.indicator_of_notMem hm4,
            Set.indicator_of_notMem hm5, zero_add, add_zero]
          exact hmem 3
        · push Not at h58
          by_cases h81 : t < τ
          · have hm0 : t ∉ Set.Ico 0 (0.1 * τ) := fun h ↦ by linarith [h.2]
            have hm1 : t ∉ Set.Ico (0.1 * τ) (0.3 * τ) := fun h ↦ by linarith [h.2]
            have hm2 : t ∉ Set.Ico (0.3 * τ) (0.5 * τ) := fun h ↦ by linarith [h.2]
            have hm3 : t ∉ Set.Ico (0.5 * τ) (0.8 * τ) := fun h ↦ by linarith [h.2]
            have hm4 : t ∈ Set.Ico (0.8 * τ) τ := ⟨h58, h81⟩
            have hm5 : t ∉ ({τ} : Set ℝ) := fun h ↦ by
              rw [Set.mem_singleton_iff] at h; linarith
            simp only [Set.indicator_of_notMem hm0, Set.indicator_of_notMem hm1,
              Set.indicator_of_notMem hm2, Set.indicator_of_notMem hm3, Set.indicator_of_mem hm4,
              Set.indicator_of_notMem hm5, zero_add, add_zero]
            exact hmem 4
          · push Not at h81
            have ht_eq : t = τ := le_antisymm htτ h81
            subst ht_eq
            have hm0 : t ∉ Set.Ico 0 (0.1 * t) := fun h ↦ by linarith [h.2]
            have hm1 : t ∉ Set.Ico (0.1 * t) (0.3 * t) := fun h ↦ by linarith [h.2]
            have hm2 : t ∉ Set.Ico (0.3 * t) (0.5 * t) := fun h ↦ by linarith [h.2]
            have hm3 : t ∉ Set.Ico (0.5 * t) (0.8 * t) := fun h ↦ by linarith [h.2]
            have hm4 : t ∉ Set.Ico (0.8 * t) t := fun h ↦ by linarith [h.2]
            have hm5 : t ∈ ({t} : Set ℝ) := Set.mem_singleton t
            simp only [Set.indicator_of_notMem hm0, Set.indicator_of_notMem hm1,
              Set.indicator_of_notMem hm2, Set.indicator_of_notMem hm3, Set.indicator_of_notMem hm4,
              Set.indicator_of_mem hm5, zero_add]
            exact hmem 4

/-- The 5-interval chemical bang-bang control (4.3)–(4.5) is an admissible $L^\infty[0, \tau]$
control for every $\tau \in \mathbb{R}$. -/
theorem isAdmissibleControl_chemBangBangControl (p : ChemReactionParams) (τ : ℝ) :
    IsAdmissibleControl τ (chemBangBangControl p τ) :=
  isAdmissibleControl_bangBangControl τ (chemSwitchingTimes τ) (chemSwitchingVecs p)
    (chemSwitchingVecs p 4)

end Papers.arxiv_2401_00310
