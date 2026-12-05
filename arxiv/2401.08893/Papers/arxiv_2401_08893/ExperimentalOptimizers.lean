module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaan Ozkara, Can Karakus, Parameswaran
   Raman, Mingyi Hong, Shoham Sabach, Branislav Kveton, Volkan Cevher, "MADA: Meta-Adaptive
   Optimizers through hyper-gradient Descent", arXiv:2401.08893 (v3),
   https://arxiv.org/abs/2401.08893. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08893.ParameterizedOptimizers

import Mathlib.Tactic

/-!
# Experimental Five-Optimizer Parameterization and Synthetic Convex Benchmark

This module formalizes the eight-coefficient five-optimizer experimental parameterization combining
Adam, AVGrad, Yogi, Adan, and Lion with decoupled weight decay (Section 5.1 and Appendix C.1),
exact corner recovery theorems for all five base optimizers, the Reddi et al. (2018) 101-periodic
synthetic online convex optimization problem (Appendix C.3), and a non-degenerate $2$-dimensional
instantiation witness for `MadaState`, `madaRollout`, the $\rho$ hyper-gradient chain rule, and
`expParamStep` from *MADA: Meta-Adaptive Optimizers through hyper-gradient Descent*
(`arXiv:2401.08893v3`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2401_08893.ExpParamCoeffs`, `Papers.arxiv_2401_08893.lionMomentum`,
  `Papers.arxiv_2401_08893.lionUpdateDir`, `Papers.arxiv_2401_08893.avgradRunningSecondMoment`,
  `Papers.arxiv_2401_08893.expParamUpdate`, `Papers.arxiv_2401_08893.ExpParamState`,
  `Papers.arxiv_2401_08893.expParamStep`: Eight-coefficient five-optimizer experimental
  parameterization combining Adam, AVGrad, Yogi, Adan, and Lion with decoupled weight decay.
- `Papers.arxiv_2401_08893.expParamStep_avgrad`, `Papers.arxiv_2401_08893.expParamStep_adam`,
  `Papers.arxiv_2401_08893.expParamStep_adan`, `Papers.arxiv_2401_08893.expParamStep_yogi`,
  `Papers.arxiv_2401_08893.expParamStep_lion`: Exact corner recovery theorems for all five base
  optimizers in the experimental parameterization.
- `Papers.arxiv_2401_08893.reddiSyntheticLoss`, `Papers.arxiv_2401_08893.reddiInstRegret`,
  `Papers.arxiv_2401_08893.reddiPeriodLoss`,
  `Papers.arxiv_2401_08893.reddiSyntheticLoss_period_sum`,
  `Papers.arxiv_2401_08893.reddiSyntheticLoss_period_strictMin`: The Reddi et al. (2018)
  101-periodic synthetic online linear loss and proof that $x^* = -1$ is the unique strict global
  minimizer of the full-period cumulative loss on $[-1, 1]$.
- `Papers.arxiv_2401_08893.exists_mada_and_expParam_rollout_witness`: Concrete $2$-dimensional
  non-degenerate witness for `ParamOptState 2`, `MadaState 2`, `madaRollout`,
  `hasDerivAt_loss_comp_paramOpt_rho`, and `expParamStep`.

## Source correspondence

- Section 5.1 and Appendix C.1: `ExpParamCoeffs`, `lionMomentum`, `lionUpdateDir`,
  `avgradRunningSecondMoment`, `expParamUpdate`, `ExpParamState`, `expParamStep`, and exact
  recovery theorems `expParamStep_{avgrad,adam,adan,yogi,lion}`.
- Appendix C.3: `reddiSyntheticLoss`, `reddiInstRegret`, `reddiPeriodLoss`,
  `reddiSyntheticLoss_period_sum`, `reddiSyntheticLoss_period_strictMin`.
-/

public section

namespace Papers.arxiv_2401_08893

open scoped BigOperators InnerProductSpace

/-! ### Five-Optimizer Experimental Parameterization (Adam, AVGrad, Yogi, Adan, Lion) -/

/-- Eight-coefficient experimental parameterization tuple
$(\beta_1, \beta_2, \beta_3, \beta_1^{\mathrm{lion}}, \beta_2^{\mathrm{lion}}, \rho, c, \gamma)$
combining Adam, AVGrad, Yogi, Adan, and Lion. -/
@[ext]
structure ExpParamCoeffs where
  /-- Heavy-ball first-order momentum coefficient $\beta_1$. -/
  beta1 : ℝ
  /-- Second-order exponential moving average coefficient $\beta_2$. -/
  beta2 : ℝ
  /-- Adan Nesterov gradient-difference coefficient $\beta_3$. -/
  beta3 : ℝ
  /-- Lion update direction momentum coefficient $\beta_1^{\mathrm{lion}}$. -/
  beta1Lion : ℝ
  /-- Lion state momentum coefficient $\beta_2^{\mathrm{lion}}$. -/
  beta2Lion : ℝ
  /-- Interpolation weight $\rho$ between $\bar{v}_t$ and the AVGrad time average $\tilde{v}_t$. -/
  rho : ℝ
  /-- Interpolation weight $c$ between quadratic and Yogi sign-modulated second moments. -/
  c : ℝ
  /-- Interpolation weight $\gamma$ between the adaptive moment step and the Lion sign step. -/
  gamma : ℝ

/-- Lion internal momentum update
$m_t^{\mathrm{lion}} = \beta_2^{\mathrm{lion}} m_{t-1}^{\mathrm{lion}} +
  (1 - \beta_2^{\mathrm{lion}}) g_t$. -/
noncomputable def lionMomentum {d : ℕ} (β₂Lion : ℝ)
    (mLionPrev g : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ β₂Lion * mLionPrev i + (1 - β₂Lion) * g i)

/-- Unfolding definition of `lionMomentum`. -/
theorem lionMomentum_def {d : ℕ} (β₂Lion : ℝ) (mLionPrev g : EuclideanSpace ℝ (Fin d)) :
    lionMomentum β₂Lion mLionPrev g =
      WithLp.toLp 2 (fun i ↦ β₂Lion * mLionPrev i + (1 - β₂Lion) * g i) := by rfl

/-- Coordinate evaluation of `lionMomentum`. -/
@[simp]
theorem lionMomentum_apply {d : ℕ} (β₂Lion : ℝ)
    (mLionPrev g : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    lionMomentum β₂Lion mLionPrev g i = β₂Lion * mLionPrev i + (1 - β₂Lion) * g i := by rfl

/-- Lion update direction
$u_t = \beta_1^{\mathrm{lion}} m_{t-1}^{\mathrm{lion}} + (1 - \beta_1^{\mathrm{lion}}) g_t$. -/
noncomputable def lionUpdateDir {d : ℕ} (β₁Lion : ℝ)
    (mLionPrev g : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ β₁Lion * mLionPrev i + (1 - β₁Lion) * g i)

/-- Unfolding definition of `lionUpdateDir`. -/
theorem lionUpdateDir_def {d : ℕ} (β₁Lion : ℝ) (mLionPrev g : EuclideanSpace ℝ (Fin d)) :
    lionUpdateDir β₁Lion mLionPrev g =
      WithLp.toLp 2 (fun i ↦ β₁Lion * mLionPrev i + (1 - β₁Lion) * g i) := by rfl

/-- Coordinate evaluation of `lionUpdateDir`. -/
@[simp]
theorem lionUpdateDir_apply {d : ℕ} (β₁Lion : ℝ)
    (mLionPrev g : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    lionUpdateDir β₁Lion mLionPrev g i = β₁Lion * mLionPrev i + (1 - β₁Lion) * g i := by rfl

/-- AVGrad time-averaged second-order moment update
$\tilde{v}_t = (\bar{v}_t + (t - 1) \tilde{v}_{t-1}) / t$. -/
noncomputable def avgradRunningSecondMoment {d : ℕ} (t : ℕ)
    (vBar vTildePrev : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ (vBar i + ((t : ℝ) - 1) * vTildePrev i) / (t : ℝ))

/-- Unfolding definition of `avgradRunningSecondMoment`. -/
theorem avgradRunningSecondMoment_def {d : ℕ} (t : ℕ)
    (vBar vTildePrev : EuclideanSpace ℝ (Fin d)) :
    avgradRunningSecondMoment t vBar vTildePrev =
      WithLp.toLp 2 (fun i ↦ (vBar i + ((t : ℝ) - 1) * vTildePrev i) / (t : ℝ)) := by rfl

/-- Coordinate evaluation of `avgradRunningSecondMoment`. -/
@[simp]
theorem avgradRunningSecondMoment_apply {d : ℕ} (t : ℕ)
    (vBar vTildePrev : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    avgradRunningSecondMoment t vBar vTildePrev i =
      (vBar i + ((t : ℝ) - 1) * vTildePrev i) / (t : ℝ) := by rfl

/-- Decoupled weight decay and Lion-interpolated parameter update rule:
$$x_{t,i} = (1 - \lambda \alpha_t) x_{t-1,i} -
  \alpha_t \left(\gamma \frac{m_{t,i} + \beta_3 n_{t,i}}{\sqrt{v_{t,i}} + \epsilon} +
    (1 - \gamma) \mathrm{realSign}(u_{t,i})\right).$$ -/
noncomputable def expParamUpdate {d : ℕ} (α ε wd γ β₃ : ℝ)
    (x m n v u : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦
    (1 - wd * α) * x i -
      α * (γ * ((m i + β₃ * n i) / (Real.sqrt (v i) + ε)) +
        (1 - γ) * realSign (u i)))

/-- Unfolding definition of `expParamUpdate`. -/
theorem expParamUpdate_def {d : ℕ} (α ε wd γ β₃ : ℝ)
    (x m n v u : EuclideanSpace ℝ (Fin d)) :
    expParamUpdate α ε wd γ β₃ x m n v u =
      WithLp.toLp 2 (fun i ↦
        (1 - wd * α) * x i -
          α * (γ * ((m i + β₃ * n i) / (Real.sqrt (v i) + ε)) +
            (1 - γ) * realSign (u i))) := by rfl

/-- Coordinate evaluation of `expParamUpdate`. -/
@[simp]
theorem expParamUpdate_apply {d : ℕ} (α ε wd γ β₃ : ℝ)
    (x m n v u : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    expParamUpdate α ε wd γ β₃ x m n v u i =
      (1 - wd * α) * x i -
        α * (γ * ((m i + β₃ * n i) / (Real.sqrt (v i) + ε)) +
          (1 - γ) * realSign (u i)) := by rfl

/-- At $\gamma = 0$, `expParamUpdate` reduces to the decoupled weight-decay Lion sign step
$x_{t,i} = (1 - \lambda \alpha_t) x_{t-1,i} - \alpha_t \mathrm{realSign}(u_{t,i})$. -/
theorem expParamUpdate_gamma_zero {d : ℕ} (α ε wd β₃ : ℝ)
    (x m n v u : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    expParamUpdate α ε wd 0 β₃ x m n v u i =
      (1 - wd * α) * x i - α * realSign (u i) := by simp

/-- At $\gamma = 0$ and $\lambda = 0$, `expParamUpdate` recovers the pure Lion update
$x_{t,i} = x_{t-1,i} - \alpha_t \mathrm{realSign}(u_{t,i})$. -/
theorem expParamUpdate_lion {d : ℕ} (α ε β₃ : ℝ)
    (x m n v u : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    expParamUpdate α ε 0 0 β₃ x m n v u i = x i - α * realSign (u i) := by simp

/-- At $\gamma = 1$ and $\lambda = 0$, `expParamUpdate` reduces to `genericAdaptiveUpdate` with
combined first moment $m_t + \beta_3 n_t$. -/
theorem expParamUpdate_adaptive {d : ℕ} (α ε β₃ : ℝ)
    (x m n v u : EuclideanSpace ℝ (Fin d)) :
    expParamUpdate α ε 0 1 β₃ x m n v u =
      genericAdaptiveUpdate α ε x (adanFirstMoment β₃ m n) v := by ext i; simp

/-- Complete state of the five-optimizer experimental parameterization (Adam, AVGrad, Yogi,
Adan, Lion). -/
@[ext]
structure ExpParamState (d : ℕ) where
  /-- Model parameter iterate $x_t \in \mathbb{R}^d$. -/
  x : EuclideanSpace ℝ (Fin d)
  /-- Heavy-ball first-order moment $m_t \in \mathbb{R}^d$. -/
  m : EuclideanSpace ℝ (Fin d)
  /-- Gradient-difference moment $n_t \in \mathbb{R}^d$. -/
  n : EuclideanSpace ℝ (Fin d)
  /-- Lion internal momentum state $m_t^{\mathrm{lion}} \in \mathbb{R}^d$. -/
  mLion : EuclideanSpace ℝ (Fin d)
  /-- Lion update direction vector $u_t \in \mathbb{R}^d$. -/
  u : EuclideanSpace ℝ (Fin d)
  /-- Exponential moving average second moment $\bar{v}_t \in \mathbb{R}^d$. -/
  vBar : EuclideanSpace ℝ (Fin d)
  /-- AVGrad time-averaged second moment $\tilde{v}_t \in \mathbb{R}^d$. -/
  vTilde : EuclideanSpace ℝ (Fin d)
  /-- Effective interpolated second moment $v_t \in \mathbb{R}^d$. -/
  v : EuclideanSpace ℝ (Fin d)
  /-- Previous gradient $g_{t-1} \in \mathbb{R}^d$. -/
  gPrev : EuclideanSpace ℝ (Fin d)

/-- Single-step transition operator of the five-optimizer experimental parameterization at
time step $t$. -/
noncomputable def expParamStep {d : ℕ} (q : ExpParamCoeffs) (t : ℕ) (α ε wd : ℝ)
    (st : ExpParamState d) (g : EuclideanSpace ℝ (Fin d)) : ExpParamState d :=
  let mNext := adamFirstMoment q.beta1 st.m g
  let nNext := adanDiffMoment q.beta3 st.n g st.gPrev
  let mLionNext := lionMomentum q.beta2Lion st.mLion g
  let uNext := lionUpdateDir q.beta1Lion st.mLion g
  let gHat := adanHatGrad q.beta3 g st.gPrev
  let gTildeSq := paramTildeGradSq q.c st.vBar gHat
  let vBarNext := paramTildeSecondMoment q.beta2 st.vBar gTildeSq
  let vTildeNext := avgradRunningSecondMoment t vBarNext st.vTilde
  let vNext := paramSecondMoment q.rho vBarNext vTildeNext
  { x := expParamUpdate α ε wd q.gamma q.beta3 st.x mNext nNext vNext uNext
    m := mNext, n := nNext, mLion := mLionNext, u := uNext
    vBar := vBarNext, vTilde := vTildeNext, v := vNext, gPrev := g }

/-- Unfolding definition of `expParamStep`. -/
theorem expParamStep_def {d : ℕ} (q : ExpParamCoeffs) (t : ℕ) (α ε wd : ℝ)
    (st : ExpParamState d) (g : EuclideanSpace ℝ (Fin d)) :
    expParamStep q t α ε wd st g =
      let mNext := adamFirstMoment q.beta1 st.m g
      let nNext := adanDiffMoment q.beta3 st.n g st.gPrev
      let mLionNext := lionMomentum q.beta2Lion st.mLion g
      let uNext := lionUpdateDir q.beta1Lion st.mLion g
      let gHat := adanHatGrad q.beta3 g st.gPrev
      let gTildeSq := paramTildeGradSq q.c st.vBar gHat
      let vBarNext := paramTildeSecondMoment q.beta2 st.vBar gTildeSq
      let vTildeNext := avgradRunningSecondMoment t vBarNext st.vTilde
      let vNext := paramSecondMoment q.rho vBarNext vTildeNext
      { x := expParamUpdate α ε wd q.gamma q.beta3 st.x mNext nNext vNext uNext
        m := mNext, n := nNext, mLion := mLionNext, u := uNext
        vBar := vBarNext, vTilde := vTildeNext, v := vNext, gPrev := g } := by rfl

/-- Exact recovery of AVGrad from the five-optimizer experimental parameterization when
$\beta_3 = 0$, $\rho = 0$, $c = 1$, $\gamma = 1$, and $\lambda = 0$. -/
theorem expParamStep_avgrad {d : ℕ} (β₁ β₂ β₁Lion β₂Lion : ℝ) (t : ℕ) (α ε : ℝ)
    (st : ExpParamState d) (g : EuclideanSpace ℝ (Fin d)) :
    let q : ExpParamCoeffs := ⟨β₁, β₂, 0, β₁Lion, β₂Lion, 0, 1, 1⟩
    let stNext := expParamStep q t α ε 0 st g
    stNext.m = adamFirstMoment β₁ st.m g ∧
      stNext.vBar = adamSecondMoment β₂ st.vBar g ∧
      stNext.v = avgradRunningSecondMoment t (adamSecondMoment β₂ st.vBar g) st.vTilde ∧
      stNext.x = genericAdaptiveUpdate α ε st.x (adamFirstMoment β₁ st.m g)
        (avgradRunningSecondMoment t (adamSecondMoment β₂ st.vBar g) st.vTilde) := by
  dsimp [expParamStep]
  have hvBar :
      paramTildeSecondMoment β₂ st.vBar
        (paramTildeGradSq 1 st.vBar (adanHatGrad 0 g st.gPrev)) =
        adamSecondMoment β₂ st.vBar g := by ext i; simp
  refine ⟨rfl, hvBar, ?_, ?_⟩
  · rw [paramSecondMoment_zero, hvBar]
  · rw [expParamUpdate_adaptive, paramSecondMoment_zero, hvBar]
    congr 1; ext i; simp

/-- Exact recovery of Adam from the five-optimizer experimental parameterization when
$\beta_3 = 0$, $\rho = 1$, $c = 1$, $\gamma = 1$, and $\lambda = 0$. -/
theorem expParamStep_adam {d : ℕ} (β₁ β₂ β₁Lion β₂Lion : ℝ) (t : ℕ) (α ε : ℝ)
    (st : ExpParamState d) (g : EuclideanSpace ℝ (Fin d)) :
    let q : ExpParamCoeffs := ⟨β₁, β₂, 0, β₁Lion, β₂Lion, 1, 1, 1⟩
    let stNext := expParamStep q t α ε 0 st g
    let adamNext := adamTableStep β₁ β₂ α ε ⟨st.x, st.m, st.vBar⟩ g
    stNext.m = adamNext.m ∧ stNext.vBar = adamNext.v ∧
      stNext.v = adamNext.v ∧ stNext.x = adamNext.x := by
  dsimp [expParamStep]
  rw [adamTableStep_def]
  have hvBar :
      paramTildeSecondMoment β₂ st.vBar
        (paramTildeGradSq 1 st.vBar (adanHatGrad 0 g st.gPrev)) =
        adamSecondMoment β₂ st.vBar g := by ext i; simp
  refine ⟨rfl, hvBar, ?_, ?_⟩
  · rw [paramSecondMoment_one, hvBar]
  · rw [expParamUpdate_adaptive, paramSecondMoment_one, hvBar]
    congr 1; ext i; simp

/-- Exact recovery of Adan from the five-optimizer experimental parameterization when
$\rho = 1$, $c = 1$, $\gamma = 1$, and $\lambda = 0$. -/
theorem expParamStep_adan {d : ℕ} (β₁ β₂ β₃ β₁Lion β₂Lion : ℝ) (t : ℕ) (α ε : ℝ)
    (st : ExpParamState d) (g : EuclideanSpace ℝ (Fin d)) :
    let q : ExpParamCoeffs := ⟨β₁, β₂, β₃, β₁Lion, β₂Lion, 1, 1, 1⟩
    let stNext := expParamStep q t α ε 0 st g
    let adanNext := adanTableStep β₁ β₂ β₃ α ε
      ⟨st.x, st.m, st.n, adanFirstMoment β₃ st.m st.n, st.vBar, st.gPrev⟩ g
    stNext.m = adanNext.mBar ∧ stNext.n = adanNext.n ∧
      adanFirstMoment β₃ stNext.m stNext.n = adanNext.m ∧
      stNext.vBar = adanNext.v ∧ stNext.v = adanNext.v ∧ stNext.x = adanNext.x := by
  dsimp [expParamStep]
  rw [adanTableStep_def]
  have hm : adamFirstMoment β₁ st.m g = adanBarFirstMoment β₁ st.m g := by ext i; simp
  have hvBar :
      paramTildeSecondMoment β₂ st.vBar
        (paramTildeGradSq 1 st.vBar (adanHatGrad β₃ g st.gPrev)) =
        adanSecondMoment β₂ st.vBar (adanHatGrad β₃ g st.gPrev) := by ext i; simp
  refine ⟨hm, rfl, by dsimp; rw [hm], hvBar, ?_, ?_⟩
  · rw [paramSecondMoment_one, hvBar]
  · rw [expParamUpdate_adaptive, paramSecondMoment_one, hm, hvBar]

/-- Exact recovery of Yogi from the five-optimizer experimental parameterization when
$\beta_3 = 0$, $\rho = 1$, $c = 0$, $\gamma = 1$, and $\lambda = 0$. -/
theorem expParamStep_yogi {d : ℕ} (β₁ β₂ β₁Lion β₂Lion : ℝ) (t : ℕ) (α ε : ℝ)
    (st : ExpParamState d) (g : EuclideanSpace ℝ (Fin d)) :
    let q : ExpParamCoeffs := ⟨β₁, β₂, 0, β₁Lion, β₂Lion, 1, 0, 1⟩
    let stNext := expParamStep q t α ε 0 st g
    let yogiNext := yogiTableStep β₁ β₂ α ε ⟨st.x, st.m, st.vBar⟩ g
    stNext.m = yogiNext.m ∧ stNext.vBar = yogiNext.v ∧
      stNext.v = yogiNext.v ∧ stNext.x = yogiNext.x := by
  dsimp [expParamStep]
  rw [yogiTableStep_def]
  have hvBar :
      paramTildeSecondMoment β₂ st.vBar
        (paramTildeGradSq 0 st.vBar (adanHatGrad 0 g st.gPrev)) =
        yogiSecondMoment β₂ st.vBar (yogiHatSecond st.vBar g) := by
    ext i; simp
  refine ⟨rfl, hvBar, ?_, ?_⟩
  · rw [paramSecondMoment_one, hvBar]
  · rw [expParamUpdate_adaptive, paramSecondMoment_one, hvBar]
    congr 1; ext i; simp

/-- Exact recovery of Lion (with decoupled weight decay $\lambda$) from the five-optimizer
experimental parameterization when $\gamma = 0$. -/
theorem expParamStep_lion {d : ℕ} (β₁ β₂ β₃ β₁Lion β₂Lion ρ c : ℝ) (t : ℕ) (α ε wd : ℝ)
    (st : ExpParamState d) (g : EuclideanSpace ℝ (Fin d)) :
    let q : ExpParamCoeffs := ⟨β₁, β₂, β₃, β₁Lion, β₂Lion, ρ, c, 0⟩
    let stNext := expParamStep q t α ε wd st g
    stNext.mLion = lionMomentum β₂Lion st.mLion g ∧
      stNext.u = lionUpdateDir β₁Lion st.mLion g ∧
      ∀ i : Fin d, stNext.x i =
        (1 - wd * α) * st.x i - α * realSign (lionUpdateDir β₁Lion st.mLion g i) := by
  dsimp [expParamStep]
  exact ⟨rfl, rfl, fun i ↦ expParamUpdate_gamma_zero α ε wd β₃ _ _ _ _ _ i⟩

/-! ### Reddi et al. (2018) 101-Periodic Synthetic Online Convex Problem -/

/-- The Reddi et al. (2018) 101-periodic synthetic online convex loss function:
$g_t(x) = 1010 x$ if $t \bmod 101 = 1$, and $-10 x$ otherwise. -/
def reddiSyntheticLoss (t : ℕ) (x : ℝ) : ℝ :=
  if t % 101 = 1 then 1010 * x else -10 * x

/-- Unfolding definition of `reddiSyntheticLoss`. -/
theorem reddiSyntheticLoss_def (t : ℕ) (x : ℝ) :
    reddiSyntheticLoss t x = if t % 101 = 1 then 1010 * x else -10 * x := by rfl

/-- Instantaneous average regret $(g_t(x) - g_t(-1)) / t$ against the comparator $x^* = -1$
on the Reddi et al. synthetic convex problem. -/
noncomputable def reddiInstRegret (t : ℕ) (x : ℝ) : ℝ :=
  (reddiSyntheticLoss t x - reddiSyntheticLoss t (-1)) / (t : ℝ)

/-- Unfolding definition of `reddiInstRegret`. -/
theorem reddiInstRegret_def (t : ℕ) (x : ℝ) :
    reddiInstRegret t x =
      (reddiSyntheticLoss t x - reddiSyntheticLoss t (-1)) / (t : ℝ) := by rfl

/-- At the optimal comparator $x^* = -1$, the instantaneous regret `reddiInstRegret t (-1)`
is identically zero. -/
@[simp]
theorem reddiInstRegret_neg_one (t : ℕ) : reddiInstRegret t (-1) = 0 := by
  simp [reddiInstRegret]

/-- Over every full period of $101$ consecutive steps $\{101 m + 1, \dots, 101 m + 101\}$,
the cumulative Reddi et al. synthetic loss equals $1010 x + 100 \cdot (-10 x) = 10 x$. -/
theorem reddiSyntheticLoss_period_sum (m : ℕ) (x : ℝ) :
    (∑ k ∈ Finset.range 101, reddiSyntheticLoss (101 * m + k + 1) x) = 10 * x := by
  rw [Finset.sum_range_succ']
  have h0 : reddiSyntheticLoss (101 * m + 0 + 1) x = 1010 * x := by
    have hmod : (101 * m + 1) % 101 = 1 := by omega
    simp [reddiSyntheticLoss, hmod]
  have hrest :
      (∑ k ∈ Finset.range 100, reddiSyntheticLoss (101 * m + (k + 1) + 1) x) =
        ∑ _k ∈ Finset.range 100, (-10 * x) := by
    refine Finset.sum_congr rfl (fun k hk ↦ ?_)
    rw [Finset.mem_range] at hk
    have hmod : (101 * m + (k + 1) + 1) % 101 ≠ 1 := by omega
    simp [reddiSyntheticLoss, hmod]
  rw [h0, hrest, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- Full-period cumulative Reddi et al. synthetic loss
$\sum_{k=0}^{100} g_{101 m + k + 1}(x)$ over period $m$. -/
@[irreducible] noncomputable def reddiPeriodLoss (m : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range 101, reddiSyntheticLoss (101 * m + k + 1) x

/-- Defining sum formula for `reddiPeriodLoss`. -/
theorem reddiPeriodLoss_def (m : ℕ) (x : ℝ) :
    reddiPeriodLoss m x = ∑ k ∈ Finset.range 101, reddiSyntheticLoss (101 * m + k + 1) x := by
  unfold reddiPeriodLoss; rfl

/-- Closed-form evaluation `reddiPeriodLoss m x = 10 * x`. -/
@[simp]
theorem reddiPeriodLoss_eq (m : ℕ) (x : ℝ) : reddiPeriodLoss m x = 10 * x := by
  rw [reddiPeriodLoss_def, reddiSyntheticLoss_period_sum]

/-- The point $x^* = -1$ minimizes the full-period cumulative Reddi et al. synthetic loss over
the constraint interval $[-1, 1]$. -/
theorem reddiSyntheticLoss_period_min (m : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    reddiPeriodLoss m (-1) ≤ reddiPeriodLoss m x := by
  rw [reddiPeriodLoss_eq, reddiPeriodLoss_eq]
  linarith [hx.1]

/-- The point $x^* = -1$ is the unique strict global minimizer of the full-period cumulative
Reddi et al. synthetic loss over $[-1, 1]$. -/
theorem reddiSyntheticLoss_period_strictMin (m : ℕ) (x : ℝ)
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hne : x ≠ -1) :
    reddiPeriodLoss m (-1) < reddiPeriodLoss m x := by
  rw [reddiPeriodLoss_eq, reddiPeriodLoss_eq]
  have hlt : -1 < x := lt_of_le_of_ne hx.1 (Ne.symm hne)
  linarith

/-! ### Non-Vacuity Witness for MADA Rollout and Experimental Parameterization -/

/-- Concrete $2$-dimensional non-degenerate instantiation of `ParamOptState 2`, `MadaState 2`,
`madaRollout`, `hasDerivAt_loss_comp_paramOpt_rho` with nonzero hyper-gradient, and
`ExpParamState 2` / `expParamStep` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_mada_and_expParam_rollout_witness :
    ∃ (st₀ : MadaState 2) (expSt₀ : ExpParamState 2) (expQ : ExpParamCoeffs)
      (g₀ : EuclideanSpace ℝ (Fin 2)) (fNext : EuclideanSpace ℝ (Fin 2) → ℝ)
      (dRho : ℝ),
      st₀.coeffs.InUnitCube ∧ dRho ≠ 0 ∧
      HasDerivAt
        (fun ρ' : ℝ ↦ fNext (genericAdaptiveUpdate 1 1 st₀.optState.x
          (WithLp.toLp 2 fun _ ↦ 1) (paramSecondMoment ρ'
            (WithLp.toLp 2 fun _ ↦ 1) (WithLp.toLp 2 fun _ ↦ 4))))
        dRho st₀.coeffs.rho ∧
      (madaRollout 2 (fun _ ↦ 1) 1 (1 / 2) st₀ (fun _ ↦ g₀)
        (fun _ ↦ ⟨1, -1, 0, dRho, 0⟩)).coeffs.InUnitCube ∧
      (expParamStep expQ 1 1 1 (1 / 10) expSt₀ g₀).x ≠ expSt₀.x := by
  let oneVec : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let fourVec : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ (4 : ℝ))
  let opt₀ : ParamOptState 2 := ⟨oneVec, 0, 0, 0, oneVec, fourVec, oneVec, 0⟩
  let q₀ : ParamOptCoeffs := ⟨1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2⟩
  let st₀ : MadaState 2 := ⟨opt₀, q₀⟩
  let expSt₀ : ExpParamState 2 := ⟨oneVec, 0, 0, 0, 0, 0, 0, 0, 0⟩
  let expQ : ExpParamCoeffs := ⟨1 / 2, 1 / 2, 0, 1 / 2, 1 / 2, 1 / 2, 1, 0⟩
  have hcube : st₀.coeffs.InUnitCube := by
    rw [ParamOptCoeffs.inUnitCube_iff]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> norm_num [st₀, q₀]
  have hv : ∀ i : Fin 2, 0 < paramSecondMoment st₀.coeffs.rho oneVec fourVec i := fun i ↦ by
    simp [st₀, q₀, oneVec, fourVec, paramSecondMoment_apply]; norm_num
  have hderiv := hasDerivAt_loss_comp_paramOpt_rho 1 1 st₀.optState.x oneVec oneVec fourVec
    st₀.coeffs.rho (fun x ↦ innerSL ℝ oneVec x) oneVec (innerSL ℝ oneVec).hasFDerivAt hv
    zero_lt_one
  refine ⟨st₀, expSt₀, expQ, oneVec, (fun x ↦ innerSL ℝ oneVec x), _, hcube, ?_, hderiv,
    madaRollout_coeffs_inUnitCube _ _ _ _ _ _ _ hcube, ?_⟩
  · simp only [Fin.sum_univ_two, st₀, q₀, oneVec, fourVec, paramSecondMoment_apply]
    intro hzero
    norm_num at hzero
    linarith [show 0 < Real.sqrt 5 / Real.sqrt 2 + 1 by positivity]
  · intro heq
    have h0 := congrFun (congrArg WithLp.ofLp heq) 0
    have h0' : (1 - (1 / 10 : ℝ) * 1) * 1 - 1 * realSign ((1 - 1 / 2) * 1) = 1 := by
      simpa [expParamStep, expSt₀, expQ, oneVec] using h0
    rw [show (1 - (1 / 2 : ℝ)) * 1 = 1 / 2 by norm_num,
      realSign_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h0'
    norm_num at h0'

end Papers.arxiv_2401_08893
