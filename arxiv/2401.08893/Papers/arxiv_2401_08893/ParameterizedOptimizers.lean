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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Parameterized Optimizers and Meta-Adaptive Hyper-Gradient Calculus

This module formalizes the five-coefficient four-optimizer parameterized space (Adam, AMSGrad,
Adan, and Yogi), the meta-adaptive optimizer (MADA) projected hyper-gradient update rule, and the
exact hyper-gradient chain rule from Sections 2 and 3 of *MADA: Meta-Adaptive Optimizers through
hyper-gradient Descent* (`arXiv:2401.08893v3`) under standard Lean axioms. The eight-coefficient
five-optimizer experimental parameterization (Section 5.1 & Appendix C.1) and the Reddi et al.
(2018) synthetic online convex problem (Appendix C.3) live in `ExperimentalOptimizers.lean`.

## Main declarations

- `Papers.arxiv_2401_08893.realSign`: Scalar sign function mapping positive numbers to `1`,
  negative numbers to `-1`, and `0` to `0`.
- `Papers.arxiv_2401_08893.genericAdaptiveUpdate`: Generic coordinatewise adaptive update rule
  $x_{t,i} = x_{t-1,i} - \alpha_t m_{t,i} / (\sqrt{v_{t,i}} + \epsilon)$ on
  `EuclideanSpace ℝ (Fin d)`.
- `Papers.arxiv_2401_08893.adamTableStep`, `Papers.arxiv_2401_08893.amsgradTableStep`,
  `Papers.arxiv_2401_08893.adanTableStep`, `Papers.arxiv_2401_08893.yogiTableStep`: Single-step
  moment and parameter transition operators for the four base adaptive moment optimizers
  (without bias correction).
- `Papers.arxiv_2401_08893.ParamOptCoeffs`, `Papers.arxiv_2401_08893.ParamOptState`,
  `Papers.arxiv_2401_08893.paramOptStep`: Five-coefficient interpolation vector
  $q = (\beta_1, \beta_2, \beta_3, \rho, c) \in [0, 1]^5$, full optimizer state, and unified
  parameterized update operator $\mathcal{O}_q$.
- `Papers.arxiv_2401_08893.paramOptStep_adam`, `Papers.arxiv_2401_08893.paramOptStep_amsgrad`,
  `Papers.arxiv_2401_08893.paramOptStep_adan`, `Papers.arxiv_2401_08893.paramOptStep_yogi`:
  Exact corner recovery theorems showing that $\mathcal{O}_q$ reduces to Adam, AMSGrad, Adan, and
  Yogi at the corresponding corners of $[0, 1]^5$.
- `Papers.arxiv_2401_08893.projIcc`, `Papers.arxiv_2401_08893.projIcc_eq_setProjIcc`,
  `Papers.arxiv_2401_08893.projBoxCoeffs`, `Papers.arxiv_2401_08893.projUnitCube`: Orthogonal
  projection $\Pi_{\mathcal{D}}$ onto interval boxes and the unit hypercube $[0, 1]^5$, bridged
  to Mathlib's `Set.projIcc`, together with variational inequality and distance optimality
  theorems.
- `Papers.arxiv_2401_08893.MadaState`, `Papers.arxiv_2401_08893.madaStep`,
  `Papers.arxiv_2401_08893.madaRollout`: Meta-adaptive optimizer state, single-step projected
  hyper-gradient update, and $T$-step rollout.
- `Papers.arxiv_2401_08893.hasDerivAt_genericAdaptiveUpdate_coord_rho`,
  `Papers.arxiv_2401_08893.hasDerivAt_loss_comp_paramOpt_rho`: Coordinatewise and full inner
  product chain rule theorems for the hyper-gradient $\partial f_{t+1}(x_t) / \partial \rho$.

## Source correspondence

- Section 2, Equation (1), Table 1, Equations (2)–(3):
  `genericAdaptiveUpdate`, `adamTableStep`, `amsgradTableStep`, `adanTableStep`, `yogiTableStep`,
  `paramOptStep`, and the exact corner recovery theorems.
- Section 3, Algorithm 1, Equation (4): `projUnitCube`, `madaStep`, `madaRollout`,
  `hasDerivAt_genericAdaptiveUpdate_coord_rho`, and `hasDerivAt_loss_comp_paramOpt_rho`.
-/

public section

namespace Papers.arxiv_2401_08893

open scoped BigOperators InnerProductSpace

/-! ### Part 1: Scalar Sign Function and Generic Adaptive Update -/

/-- Scalar sign function on $\mathbb{R}$ mapping positive values to $1$, negative values to $-1$,
and $0$ to $0$. -/
noncomputable def realSign (x : ℝ) : ℝ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

/-- Unfolding definition of `realSign`. -/
theorem realSign_def (x : ℝ) :
    realSign x = if 0 < x then 1 else if x < 0 then -1 else 0 := by rfl

/-- The sign of zero is zero. -/
@[simp]
theorem realSign_zero : realSign 0 = 0 := by simp [realSign]

/-- The sign of a strictly positive real number is $1$. -/
theorem realSign_of_pos {x : ℝ} (hx : 0 < x) : realSign x = 1 := by simp [realSign, hx]

/-- The sign of a strictly negative real number is $-1$. -/
theorem realSign_of_neg {x : ℝ} (hx : x < 0) : realSign x = -1 := by
  have hnot : ¬ 0 < x := not_lt.mpr (le_of_lt hx)
  simp [realSign, hnot, hx]

/-- The scalar sign function is odd: $\mathrm{realSign}(-x) = -\mathrm{realSign}(x)$. -/
@[simp]
theorem realSign_neg (x : ℝ) : realSign (-x) = -realSign x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [realSign_of_neg hx, realSign_of_pos (neg_pos.mpr hx)]; ring
  · simp
  · rw [realSign_of_pos hx, realSign_of_neg (neg_lt_zero.mpr hx)]

/-- The absolute value of `realSign x` is at most $1$. -/
theorem abs_realSign_le_one (x : ℝ) : |realSign x| ≤ 1 := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [realSign_of_neg hx]; norm_num
  · simp
  · rw [realSign_of_pos hx]; norm_num

/-- Multiplying `realSign x` by `x` recovers `|x|`. -/
@[simp]
theorem realSign_mul_self_eq_abs (x : ℝ) : realSign x * x = |x| := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [realSign_of_neg hx, abs_of_neg hx]; ring
  · simp
  · rw [realSign_of_pos hx, abs_of_pos hx]; ring

/-- Multiplying `x` by `realSign x` recovers `|x|`. -/
@[simp]
theorem self_mul_realSign_eq_abs (x : ℝ) : x * realSign x = |x| := by
  rw [mul_comm, realSign_mul_self_eq_abs]

/-- Generic coordinatewise adaptive parameter update rule
$x_{t,i} = x_{t-1,i} - \alpha_t \frac{m_{t,i}}{\sqrt{v_{t,i}} + \epsilon}$
for $x_{t-1}, m_t, v_t \in \mathbb{R}^d$. -/
noncomputable def genericAdaptiveUpdate {d : ℕ} (α ε : ℝ)
    (x m v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ x i - α * (m i / (Real.sqrt (v i) + ε)))

/-- Unfolding definition of `genericAdaptiveUpdate`. -/
theorem genericAdaptiveUpdate_def {d : ℕ} (α ε : ℝ) (x m v : EuclideanSpace ℝ (Fin d)) :
    genericAdaptiveUpdate α ε x m v =
      WithLp.toLp 2 (fun i ↦ x i - α * (m i / (Real.sqrt (v i) + ε))) := by rfl

/-- Coordinate evaluation of `genericAdaptiveUpdate`. -/
@[simp]
theorem genericAdaptiveUpdate_apply {d : ℕ} (α ε : ℝ)
    (x m v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    genericAdaptiveUpdate α ε x m v i = x i - α * (m i / (Real.sqrt (v i) + ε)) := by rfl

/-- When the learning rate $\alpha = 0$, `genericAdaptiveUpdate` leaves $x$ unchanged. -/
@[simp]
theorem genericAdaptiveUpdate_zero_lr {d : ℕ} (ε : ℝ) (x m v : EuclideanSpace ℝ (Fin d)) :
    genericAdaptiveUpdate 0 ε x m v = x := by ext i; simp

/-- When the first-order moment vector $m = 0$, `genericAdaptiveUpdate` leaves $x$ unchanged. -/
@[simp]
theorem genericAdaptiveUpdate_zero_moment {d : ℕ} (α ε : ℝ) (x v : EuclideanSpace ℝ (Fin d)) :
    genericAdaptiveUpdate α ε x 0 v = x := by ext i; simp

/-! ### Part 2: Four Base Adaptive Moment Optimizers (Adam, AMSGrad, Adan, Yogi) -/

/-- Adam first-order moment update $m_t = \beta_1 m_{t-1} + (1 - \beta_1) g_t$. -/
noncomputable def adamFirstMoment {d : ℕ} (β₁ : ℝ)
    (m g : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ β₁ * m i + (1 - β₁) * g i)

/-- Unfolding definition of `adamFirstMoment`. -/
theorem adamFirstMoment_def {d : ℕ} (β₁ : ℝ) (m g : EuclideanSpace ℝ (Fin d)) :
    adamFirstMoment β₁ m g = WithLp.toLp 2 (fun i ↦ β₁ * m i + (1 - β₁) * g i) := by rfl

/-- Coordinate evaluation of `adamFirstMoment`. -/
@[simp]
theorem adamFirstMoment_apply {d : ℕ} (β₁ : ℝ) (m g : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    adamFirstMoment β₁ m g i = β₁ * m i + (1 - β₁) * g i := by rfl

/-- Adam second-order moment update $v_{t,i} = \beta_2 v_{t-1,i} + (1 - \beta_2) g_{t,i}^2$. -/
noncomputable def adamSecondMoment {d : ℕ} (β₂ : ℝ)
    (v g : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ β₂ * v i + (1 - β₂) * (g i) ^ 2)

/-- Unfolding definition of `adamSecondMoment`. -/
theorem adamSecondMoment_def {d : ℕ} (β₂ : ℝ) (v g : EuclideanSpace ℝ (Fin d)) :
    adamSecondMoment β₂ v g = WithLp.toLp 2 (fun i ↦ β₂ * v i + (1 - β₂) * (g i) ^ 2) := by rfl

/-- Coordinate evaluation of `adamSecondMoment`. -/
@[simp]
theorem adamSecondMoment_apply {d : ℕ} (β₂ : ℝ) (v g : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    adamSecondMoment β₂ v g i = β₂ * v i + (1 - β₂) * (g i) ^ 2 := by rfl

/-- Coordinatewise nonnegativity of `adamSecondMoment` when $\beta_2 \in [0, 1]$ and
$v_{t-1,i} \ge 0$. -/
theorem adamSecondMoment_nonneg {d : ℕ} {β₂ : ℝ} {v g : EuclideanSpace ℝ (Fin d)} {i : Fin d}
    (hβ₀ : 0 ≤ β₂) (hβ₁ : β₂ ≤ 1) (hv : 0 ≤ v i) :
    0 ≤ adamSecondMoment β₂ v g i := by
  simp only [adamSecondMoment_apply]; positivity

/-- State of the un-bias-corrected Adam optimizer: parameter vector $x$, first moment $m$,
and second moment $v$. -/
@[ext]
structure AdamTableState (d : ℕ) where
  /-- Model parameter iterate $x_t \in \mathbb{R}^d$. -/
  x : EuclideanSpace ℝ (Fin d)
  /-- First-order moment iterate $m_t \in \mathbb{R}^d$. -/
  m : EuclideanSpace ℝ (Fin d)
  /-- Second-order moment iterate $v_t \in \mathbb{R}^d$. -/
  v : EuclideanSpace ℝ (Fin d)

/-- Single-step transition of the Adam optimizer without bias correction. -/
noncomputable def adamTableStep {d : ℕ} (β₁ β₂ α ε : ℝ)
    (st : AdamTableState d) (g : EuclideanSpace ℝ (Fin d)) : AdamTableState d :=
  let mNext := adamFirstMoment β₁ st.m g
  let vNext := adamSecondMoment β₂ st.v g
  { x := genericAdaptiveUpdate α ε st.x mNext vNext, m := mNext, v := vNext }

/-- Unfolding definition of `adamTableStep`. -/
theorem adamTableStep_def {d : ℕ} (β₁ β₂ α ε : ℝ)
    (st : AdamTableState d) (g : EuclideanSpace ℝ (Fin d)) :
    adamTableStep β₁ β₂ α ε st g =
      { x := genericAdaptiveUpdate α ε st.x (adamFirstMoment β₁ st.m g)
          (adamSecondMoment β₂ st.v g)
        m := adamFirstMoment β₁ st.m g
        v := adamSecondMoment β₂ st.v g } := by rfl

/-- AMSGrad raw exponential moving average second moment
$\bar{v}_{t,i} = \beta_2 \bar{v}_{t-1,i} + (1 - \beta_2) g_{t,i}^2$. -/
noncomputable def amsgradBarSecondMoment {d : ℕ} (β₂ : ℝ)
    (vBar g : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ β₂ * vBar i + (1 - β₂) * (g i) ^ 2)

/-- Unfolding definition of `amsgradBarSecondMoment`. -/
theorem amsgradBarSecondMoment_def {d : ℕ} (β₂ : ℝ) (vBar g : EuclideanSpace ℝ (Fin d)) :
    amsgradBarSecondMoment β₂ vBar g =
      WithLp.toLp 2 (fun i ↦ β₂ * vBar i + (1 - β₂) * (g i) ^ 2) := by rfl

/-- Coordinate evaluation of `amsgradBarSecondMoment`. -/
@[simp]
theorem amsgradBarSecondMoment_apply {d : ℕ} (β₂ : ℝ)
    (vBar g : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    amsgradBarSecondMoment β₂ vBar g i = β₂ * vBar i + (1 - β₂) * (g i) ^ 2 := by rfl

/-- `amsgradBarSecondMoment` coincides with `adamSecondMoment`. -/
theorem amsgradBarSecondMoment_eq_adamSecondMoment {d : ℕ} (β₂ : ℝ)
    (vBar g : EuclideanSpace ℝ (Fin d)) :
    amsgradBarSecondMoment β₂ vBar g = adamSecondMoment β₂ vBar g := by rfl

/-- AMSGrad monotonic second-order moment update
$v_{t,i} = \max(v_{t-1,i}, \bar{v}_{t,i})$. -/
noncomputable def amsgradSecondMoment {d : ℕ}
    (vPrev vBar : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ max (vPrev i) (vBar i))

/-- Unfolding definition of `amsgradSecondMoment`. -/
theorem amsgradSecondMoment_def {d : ℕ} (vPrev vBar : EuclideanSpace ℝ (Fin d)) :
    amsgradSecondMoment vPrev vBar = WithLp.toLp 2 (fun i ↦ max (vPrev i) (vBar i)) := by rfl

/-- Coordinate evaluation of `amsgradSecondMoment`. -/
@[simp]
theorem amsgradSecondMoment_apply {d : ℕ}
    (vPrev vBar : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    amsgradSecondMoment vPrev vBar i = max (vPrev i) (vBar i) := by rfl

/-- Coordinatewise monotonicity of the AMSGrad second moment with respect to the previous iterate
$v_{t-1,i} \le v_{t,i}$. -/
theorem le_amsgradSecondMoment_left {d : ℕ}
    (vPrev vBar : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    vPrev i ≤ amsgradSecondMoment vPrev vBar i :=
  le_max_left (vPrev i) (vBar i)

/-- Coordinatewise domination of the raw exponential moving average by the AMSGrad second moment
$\bar{v}_{t,i} \le v_{t,i}$. -/
theorem le_amsgradSecondMoment_right {d : ℕ}
    (vPrev vBar : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    vBar i ≤ amsgradSecondMoment vPrev vBar i :=
  le_max_right (vPrev i) (vBar i)

/-- State of the AMSGrad optimizer: parameter vector $x$, first moment $m$, raw exponential
moving average $\bar{v}$, and running maximum second moment $v$. -/
@[ext]
structure AMSGradTableState (d : ℕ) where
  /-- Model parameter iterate $x_t \in \mathbb{R}^d$. -/
  x : EuclideanSpace ℝ (Fin d)
  /-- First-order moment iterate $m_t \in \mathbb{R}^d$. -/
  m : EuclideanSpace ℝ (Fin d)
  /-- Raw exponential moving average second moment $\bar{v}_t \in \mathbb{R}^d$. -/
  vBar : EuclideanSpace ℝ (Fin d)
  /-- Running coordinatewise maximum second moment $v_t \in \mathbb{R}^d$. -/
  v : EuclideanSpace ℝ (Fin d)

/-- Single-step transition of the AMSGrad optimizer. -/
noncomputable def amsgradTableStep {d : ℕ} (β₁ β₂ α ε : ℝ)
    (st : AMSGradTableState d) (g : EuclideanSpace ℝ (Fin d)) : AMSGradTableState d :=
  let mNext := adamFirstMoment β₁ st.m g
  let vBarNext := amsgradBarSecondMoment β₂ st.vBar g
  let vNext := amsgradSecondMoment st.v vBarNext
  { x := genericAdaptiveUpdate α ε st.x mNext vNext, m := mNext, vBar := vBarNext, v := vNext }

/-- Unfolding definition of `amsgradTableStep`. -/
theorem amsgradTableStep_def {d : ℕ} (β₁ β₂ α ε : ℝ)
    (st : AMSGradTableState d) (g : EuclideanSpace ℝ (Fin d)) :
    amsgradTableStep β₁ β₂ α ε st g =
      let mNext := adamFirstMoment β₁ st.m g
      let vBarNext := amsgradBarSecondMoment β₂ st.vBar g
      let vNext := amsgradSecondMoment st.v vBarNext
      { x := genericAdaptiveUpdate α ε st.x mNext vNext
        m := mNext, vBar := vBarNext, v := vNext } := by rfl

/-- AMSGrad second-moment non-decreasing invariant across a step: $v_{t-1,i} \le v_{t,i}$. -/
theorem le_amsgradTableStep_v {d : ℕ} (β₁ β₂ α ε : ℝ)
    (st : AMSGradTableState d) (g : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    st.v i ≤ (amsgradTableStep β₁ β₂ α ε st g).v i :=
  le_amsgradSecondMoment_left st.v (amsgradBarSecondMoment β₂ st.vBar g) i

/-- Adan base first-order moment sequence
$\bar{m}_t = \beta_1 \bar{m}_{t-1} + (1 - \beta_1) g_t$. -/
noncomputable def adanBarFirstMoment {d : ℕ} (β₁ : ℝ)
    (mBar g : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ β₁ * mBar i + (1 - β₁) * g i)

/-- Unfolding definition of `adanBarFirstMoment`. -/
theorem adanBarFirstMoment_def {d : ℕ} (β₁ : ℝ) (mBar g : EuclideanSpace ℝ (Fin d)) :
    adanBarFirstMoment β₁ mBar g = WithLp.toLp 2 (fun i ↦ β₁ * mBar i + (1 - β₁) * g i) := by rfl

/-- Coordinate evaluation of `adanBarFirstMoment`. -/
@[simp]
theorem adanBarFirstMoment_apply {d : ℕ} (β₁ : ℝ)
    (mBar g : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    adanBarFirstMoment β₁ mBar g i = β₁ * mBar i + (1 - β₁) * g i := by rfl

/-- `adanBarFirstMoment` coincides with `adamFirstMoment`. -/
theorem adanBarFirstMoment_eq_adamFirstMoment {d : ℕ} (β₁ : ℝ)
    (mBar g : EuclideanSpace ℝ (Fin d)) :
    adanBarFirstMoment β₁ mBar g = adamFirstMoment β₁ mBar g := by rfl

/-- Adan gradient-difference moment update
$n_t = \beta_3 n_{t-1} + (1 - \beta_3) (g_t - g_{t-1})$. -/
noncomputable def adanDiffMoment {d : ℕ} (β₃ : ℝ)
    (nPrev g gPrev : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ β₃ * nPrev i + (1 - β₃) * (g i - gPrev i))

/-- Unfolding definition of `adanDiffMoment`. -/
theorem adanDiffMoment_def {d : ℕ} (β₃ : ℝ) (nPrev g gPrev : EuclideanSpace ℝ (Fin d)) :
    adanDiffMoment β₃ nPrev g gPrev =
      WithLp.toLp 2 (fun i ↦ β₃ * nPrev i + (1 - β₃) * (g i - gPrev i)) := by rfl

/-- Coordinate evaluation of `adanDiffMoment`. -/
@[simp]
theorem adanDiffMoment_apply {d : ℕ} (β₃ : ℝ)
    (nPrev g gPrev : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    adanDiffMoment β₃ nPrev g gPrev i = β₃ * nPrev i + (1 - β₃) * (g i - gPrev i) := by rfl

/-- Adan combined first-order moment $m_t = \bar{m}_t + \beta_3 n_t$. -/
noncomputable def adanFirstMoment {d : ℕ} (β₃ : ℝ)
    (mBar n : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ mBar i + β₃ * n i)

/-- Unfolding definition of `adanFirstMoment`. -/
theorem adanFirstMoment_def {d : ℕ} (β₃ : ℝ) (mBar n : EuclideanSpace ℝ (Fin d)) :
    adanFirstMoment β₃ mBar n = WithLp.toLp 2 (fun i ↦ mBar i + β₃ * n i) := by rfl

/-- Coordinate evaluation of `adanFirstMoment`. -/
@[simp]
theorem adanFirstMoment_apply {d : ℕ} (β₃ : ℝ) (mBar n : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    adanFirstMoment β₃ mBar n i = mBar i + β₃ * n i := by rfl

/-- Adan extrapolated gradient $\hat{g}_t = g_t + \beta_3 (g_t - g_{t-1})$. -/
noncomputable def adanHatGrad {d : ℕ} (β₃ : ℝ)
    (g gPrev : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ g i + β₃ * (g i - gPrev i))

/-- Unfolding definition of `adanHatGrad`. -/
theorem adanHatGrad_def {d : ℕ} (β₃ : ℝ) (g gPrev : EuclideanSpace ℝ (Fin d)) :
    adanHatGrad β₃ g gPrev = WithLp.toLp 2 (fun i ↦ g i + β₃ * (g i - gPrev i)) := by rfl

/-- Coordinate evaluation of `adanHatGrad`. -/
@[simp]
theorem adanHatGrad_apply {d : ℕ} (β₃ : ℝ) (g gPrev : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    adanHatGrad β₃ g gPrev i = g i + β₃ * (g i - gPrev i) := by rfl

/-- Adan second-order moment update
$v_{t,i} = \beta_2 v_{t-1,i} + (1 - \beta_2) \hat{g}_{t,i}^2$. -/
noncomputable def adanSecondMoment {d : ℕ} (β₂ : ℝ)
    (vPrev gHat : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ β₂ * vPrev i + (1 - β₂) * (gHat i) ^ 2)

/-- Unfolding definition of `adanSecondMoment`. -/
theorem adanSecondMoment_def {d : ℕ} (β₂ : ℝ) (vPrev gHat : EuclideanSpace ℝ (Fin d)) :
    adanSecondMoment β₂ vPrev gHat =
      WithLp.toLp 2 (fun i ↦ β₂ * vPrev i + (1 - β₂) * (gHat i) ^ 2) := by rfl

/-- Coordinate evaluation of `adanSecondMoment`. -/
@[simp]
theorem adanSecondMoment_apply {d : ℕ} (β₂ : ℝ)
    (vPrev gHat : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    adanSecondMoment β₂ vPrev gHat i = β₂ * vPrev i + (1 - β₂) * (gHat i) ^ 2 := by rfl

/-- State of the Adan optimizer: parameter vector $x$, base first moment $\bar{m}$,
gradient-difference moment $n$, combined first moment $m$, second moment $v$, and previous
gradient $g_{t-1}$. -/
@[ext]
structure AdanTableState (d : ℕ) where
  /-- Model parameter iterate $x_t \in \mathbb{R}^d$. -/
  x : EuclideanSpace ℝ (Fin d)
  /-- Base first-order moment iterate $\bar{m}_t \in \mathbb{R}^d$. -/
  mBar : EuclideanSpace ℝ (Fin d)
  /-- Gradient-difference moment iterate $n_t \in \mathbb{R}^d$. -/
  n : EuclideanSpace ℝ (Fin d)
  /-- Combined first-order moment iterate $m_t \in \mathbb{R}^d$. -/
  m : EuclideanSpace ℝ (Fin d)
  /-- Second-order moment iterate $v_t \in \mathbb{R}^d$. -/
  v : EuclideanSpace ℝ (Fin d)
  /-- Previous gradient $g_{t-1} \in \mathbb{R}^d$. -/
  gPrev : EuclideanSpace ℝ (Fin d)

/-- Single-step transition of the Adan optimizer. -/
noncomputable def adanTableStep {d : ℕ} (β₁ β₂ β₃ α ε : ℝ)
    (st : AdanTableState d) (g : EuclideanSpace ℝ (Fin d)) : AdanTableState d :=
  let mBarNext := adanBarFirstMoment β₁ st.mBar g
  let nNext := adanDiffMoment β₃ st.n g st.gPrev
  let mNext := adanFirstMoment β₃ mBarNext nNext
  let gHat := adanHatGrad β₃ g st.gPrev
  let vNext := adanSecondMoment β₂ st.v gHat
  { x := genericAdaptiveUpdate α ε st.x mNext vNext
    mBar := mBarNext, n := nNext, m := mNext, v := vNext, gPrev := g }

/-- Unfolding definition of `adanTableStep`. -/
theorem adanTableStep_def {d : ℕ} (β₁ β₂ β₃ α ε : ℝ)
    (st : AdanTableState d) (g : EuclideanSpace ℝ (Fin d)) :
    adanTableStep β₁ β₂ β₃ α ε st g =
      let mBarNext := adanBarFirstMoment β₁ st.mBar g
      let nNext := adanDiffMoment β₃ st.n g st.gPrev
      let mNext := adanFirstMoment β₃ mBarNext nNext
      let gHat := adanHatGrad β₃ g st.gPrev
      let vNext := adanSecondMoment β₂ st.v gHat
      { x := genericAdaptiveUpdate α ε st.x mNext vNext
        mBar := mBarNext, n := nNext, m := mNext, v := vNext, gPrev := g } := by rfl

/-- Yogi auxiliary second-moment increment target
$\hat{g}_{t,i} = v_{t-1,i} + g_{t,i}^2 \cdot \mathrm{realSign}(g_{t,i}^2 - v_{t-1,i})$. -/
noncomputable def yogiHatSecond {d : ℕ}
    (vPrev g : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ vPrev i + (g i) ^ 2 * realSign ((g i) ^ 2 - vPrev i))

/-- Unfolding definition of `yogiHatSecond`. -/
theorem yogiHatSecond_def {d : ℕ} (vPrev g : EuclideanSpace ℝ (Fin d)) :
    yogiHatSecond vPrev g =
      WithLp.toLp 2 (fun i ↦ vPrev i + (g i) ^ 2 * realSign ((g i) ^ 2 - vPrev i)) := by rfl

/-- Coordinate evaluation of `yogiHatSecond`. -/
@[simp]
theorem yogiHatSecond_apply {d : ℕ} (vPrev g : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    yogiHatSecond vPrev g i = vPrev i + (g i) ^ 2 * realSign ((g i) ^ 2 - vPrev i) := by rfl

/-- Yogi second-order moment update $v_t = \beta_2 v_{t-1} + (1 - \beta_2) \hat{g}_t$. -/
noncomputable def yogiSecondMoment {d : ℕ} (β₂ : ℝ)
    (vPrev gHatYogi : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ β₂ * vPrev i + (1 - β₂) * gHatYogi i)

/-- Unfolding definition of `yogiSecondMoment`. -/
theorem yogiSecondMoment_def {d : ℕ} (β₂ : ℝ) (vPrev gHatYogi : EuclideanSpace ℝ (Fin d)) :
    yogiSecondMoment β₂ vPrev gHatYogi =
      WithLp.toLp 2 (fun i ↦ β₂ * vPrev i + (1 - β₂) * gHatYogi i) := by rfl

/-- Coordinate evaluation of `yogiSecondMoment`. -/
@[simp]
theorem yogiSecondMoment_apply {d : ℕ} (β₂ : ℝ)
    (vPrev gHatYogi : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    yogiSecondMoment β₂ vPrev gHatYogi i = β₂ * vPrev i + (1 - β₂) * gHatYogi i := by rfl

/-- Additive increment identity for the Yogi second moment:
$v_{t,i} - v_{t-1,i} = (1 - \beta_2) g_{t,i}^2 \mathrm{realSign}(g_{t,i}^2 - v_{t-1,i})$. -/
theorem yogiSecondMoment_sub_prev {d : ℕ} (β₂ : ℝ)
    (vPrev g : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    yogiSecondMoment β₂ vPrev (yogiHatSecond vPrev g) i - vPrev i =
      (1 - β₂) * (g i) ^ 2 * realSign ((g i) ^ 2 - vPrev i) := by
  simp only [yogiSecondMoment_apply, yogiHatSecond_apply]; ring

/-- State of the Yogi optimizer: parameter vector $x$, first moment $m$, and second moment $v$. -/
@[ext]
structure YogiTableState (d : ℕ) where
  /-- Model parameter iterate $x_t \in \mathbb{R}^d$. -/
  x : EuclideanSpace ℝ (Fin d)
  /-- First-order moment iterate $m_t \in \mathbb{R}^d$. -/
  m : EuclideanSpace ℝ (Fin d)
  /-- Second-order moment iterate $v_t \in \mathbb{R}^d$. -/
  v : EuclideanSpace ℝ (Fin d)

/-- Single-step transition of the Yogi optimizer. -/
noncomputable def yogiTableStep {d : ℕ} (β₁ β₂ α ε : ℝ)
    (st : YogiTableState d) (g : EuclideanSpace ℝ (Fin d)) : YogiTableState d :=
  let mNext := adamFirstMoment β₁ st.m g
  let gHat := yogiHatSecond st.v g
  let vNext := yogiSecondMoment β₂ st.v gHat
  { x := genericAdaptiveUpdate α ε st.x mNext vNext, m := mNext, v := vNext }

/-- Unfolding definition of `yogiTableStep`. -/
theorem yogiTableStep_def {d : ℕ} (β₁ β₂ α ε : ℝ)
    (st : YogiTableState d) (g : EuclideanSpace ℝ (Fin d)) :
    yogiTableStep β₁ β₂ α ε st g =
      let mNext := adamFirstMoment β₁ st.m g
      let gHat := yogiHatSecond st.v g
      let vNext := yogiSecondMoment β₂ st.v gHat
      { x := genericAdaptiveUpdate α ε st.x mNext vNext, m := mNext, v := vNext } := by rfl

/-! ### Part 3: Unified 4-Optimizer Parameterization and Exact Recovery Theorems -/

/-- Five-dimensional interpolation coefficient tuple $q = (\beta_1, \beta_2, \beta_3, \rho, c)$
parameterizing the convex hull of Adam, AMSGrad, Adan, and Yogi. -/
@[ext]
structure ParamOptCoeffs where
  /-- First-moment exponential moving average coefficient $\beta_1$. -/
  beta1 : ℝ
  /-- Second-moment exponential moving average coefficient $\beta_2$. -/
  beta2 : ℝ
  /-- Nesterov / gradient-difference extrapolation coefficient $\beta_3$. -/
  beta3 : ℝ
  /-- Interpolation weight $\rho$ between raw EMA $\tilde{v}_t$ and running maximum
  $v_t^{(\max)}$. -/
  rho : ℝ
  /-- Interpolation weight $c$ between quadratic and Yogi sign-modulated second-moment updates. -/
  c : ℝ

/-- Predicate stating that a coefficient vector $q = (\beta_1, \beta_2, \beta_3, \rho, c)$ lies
in the unit hypercube $\mathcal{D} = [0, 1]^5$. -/
def ParamOptCoeffs.InUnitCube (q : ParamOptCoeffs) : Prop :=
  q.beta1 ∈ Set.Icc (0 : ℝ) 1 ∧ q.beta2 ∈ Set.Icc (0 : ℝ) 1 ∧
    q.beta3 ∈ Set.Icc (0 : ℝ) 1 ∧ q.rho ∈ Set.Icc (0 : ℝ) 1 ∧ q.c ∈ Set.Icc (0 : ℝ) 1

/-- Unfolding characterization of `ParamOptCoeffs.InUnitCube`. -/
theorem ParamOptCoeffs.inUnitCube_iff (q : ParamOptCoeffs) :
    q.InUnitCube ↔
      (0 ≤ q.beta1 ∧ q.beta1 ≤ 1) ∧ (0 ≤ q.beta2 ∧ q.beta2 ≤ 1) ∧
      (0 ≤ q.beta3 ∧ q.beta3 ≤ 1) ∧ (0 ≤ q.rho ∧ q.rho ≤ 1) ∧ (0 ≤ q.c ∧ q.c ≤ 1) :=
  Iff.rfl

/-- Corner coefficient assignment recovering Adam ($\beta_3 = 0, \rho = 1, c = 1$). -/
def adamCoeffs (β₁ β₂ : ℝ) : ParamOptCoeffs :=
  { beta1 := β₁, beta2 := β₂, beta3 := 0, rho := 1, c := 1 }

/-- Corner coefficient assignment recovering AMSGrad ($\beta_3 = 0, \rho = 0, c = 1$). -/
def amsgradCoeffs (β₁ β₂ : ℝ) : ParamOptCoeffs :=
  { beta1 := β₁, beta2 := β₂, beta3 := 0, rho := 0, c := 1 }

/-- Corner coefficient assignment recovering Adan ($\rho = 1, c = 1$). -/
def adanCoeffs (β₁ β₂ β₃ : ℝ) : ParamOptCoeffs :=
  { beta1 := β₁, beta2 := β₂, beta3 := β₃, rho := 1, c := 1 }

/-- Corner coefficient assignment recovering Yogi ($\beta_3 = 0, \rho = 1, c = 0$). -/
def yogiCoeffs (β₁ β₂ : ℝ) : ParamOptCoeffs :=
  { beta1 := β₁, beta2 := β₂, beta3 := 0, rho := 1, c := 0 }

/-- `adamCoeffs β₁ β₂` belongs to the unit hypercube $[0, 1]^5$ whenever
$\beta_1, \beta_2 \in [0, 1]$. -/
theorem adamCoeffs_inUnitCube {β₁ β₂ : ℝ}
    (h₁ : β₁ ∈ Set.Icc (0 : ℝ) 1) (h₂ : β₂ ∈ Set.Icc (0 : ℝ) 1) :
    (adamCoeffs β₁ β₂).InUnitCube := by
  refine ⟨h₁, h₂, ?_, ?_, ?_⟩ <;> constructor <;> norm_num [adamCoeffs]

/-- `amsgradCoeffs β₁ β₂` belongs to the unit hypercube $[0, 1]^5$ whenever
$\beta_1, \beta_2 \in [0, 1]$. -/
theorem amsgradCoeffs_inUnitCube {β₁ β₂ : ℝ}
    (h₁ : β₁ ∈ Set.Icc (0 : ℝ) 1) (h₂ : β₂ ∈ Set.Icc (0 : ℝ) 1) :
    (amsgradCoeffs β₁ β₂).InUnitCube := by
  refine ⟨h₁, h₂, ?_, ?_, ?_⟩ <;> constructor <;> norm_num [amsgradCoeffs]

/-- `adanCoeffs β₁ β₂ β₃` belongs to the unit hypercube $[0, 1]^5$ whenever
$\beta_1, \beta_2, \beta_3 \in [0, 1]$. -/
theorem adanCoeffs_inUnitCube {β₁ β₂ β₃ : ℝ}
    (h₁ : β₁ ∈ Set.Icc (0 : ℝ) 1) (h₂ : β₂ ∈ Set.Icc (0 : ℝ) 1)
    (h₃ : β₃ ∈ Set.Icc (0 : ℝ) 1) :
    (adanCoeffs β₁ β₂ β₃).InUnitCube := by
  refine ⟨h₁, h₂, h₃, ?_, ?_⟩ <;> constructor <;> norm_num [adanCoeffs]

/-- `yogiCoeffs β₁ β₂` belongs to the unit hypercube $[0, 1]^5$ whenever
$\beta_1, \beta_2 \in [0, 1]$. -/
theorem yogiCoeffs_inUnitCube {β₁ β₂ : ℝ}
    (h₁ : β₁ ∈ Set.Icc (0 : ℝ) 1) (h₂ : β₂ ∈ Set.Icc (0 : ℝ) 1) :
    (yogiCoeffs β₁ β₂).InUnitCube := by
  refine ⟨h₁, h₂, ?_, ?_, ?_⟩ <;> constructor <;> norm_num [yogiCoeffs]

/-- Interpolated effective squared gradient
$\tilde{g}_{t,i}^2 = c \hat{g}_{t,i}^2 +
  (1 - c) (v_{t-1,i} + \hat{g}_{t,i}^2 \mathrm{realSign}(\hat{g}_{t,i}^2 - v_{t-1,i}))$. -/
noncomputable def paramTildeGradSq {d : ℕ} (c : ℝ)
    (vPrev gHat : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦
    c * (gHat i) ^ 2 +
      (1 - c) * (vPrev i + (gHat i) ^ 2 * realSign ((gHat i) ^ 2 - vPrev i)))

/-- Unfolding definition of `paramTildeGradSq`. -/
theorem paramTildeGradSq_def {d : ℕ} (c : ℝ) (vPrev gHat : EuclideanSpace ℝ (Fin d)) :
    paramTildeGradSq c vPrev gHat =
      WithLp.toLp 2 (fun i ↦
        c * (gHat i) ^ 2 +
          (1 - c) * (vPrev i + (gHat i) ^ 2 * realSign ((gHat i) ^ 2 - vPrev i))) := by rfl

/-- Coordinate evaluation of `paramTildeGradSq`. -/
@[simp]
theorem paramTildeGradSq_apply {d : ℕ} (c : ℝ)
    (vPrev gHat : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    paramTildeGradSq c vPrev gHat i =
      c * (gHat i) ^ 2 +
        (1 - c) * (vPrev i + (gHat i) ^ 2 * realSign ((gHat i) ^ 2 - vPrev i)) := by rfl

/-- At $c = 1$, `paramTildeGradSq` reduces to $\hat{g}_{t,i}^2$. -/
theorem paramTildeGradSq_one {d : ℕ} (vPrev gHat : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    paramTildeGradSq 1 vPrev gHat i = (gHat i) ^ 2 := by simp

/-- At $c = 0$, `paramTildeGradSq` reduces to the Yogi target `yogiHatSecond vPrev gHat`. -/
@[simp]
theorem paramTildeGradSq_zero {d : ℕ} (vPrev gHat : EuclideanSpace ℝ (Fin d)) :
    paramTildeGradSq 0 vPrev gHat = yogiHatSecond vPrev gHat := by ext i; simp

/-- Parameterized intermediate exponential moving average second moment
$\tilde{v}_t = \beta_2 \tilde{v}_{t-1} + (1 - \beta_2) \tilde{g}_t^2$. -/
noncomputable def paramTildeSecondMoment {d : ℕ} (β₂ : ℝ)
    (vTildePrev gTildeSq : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ β₂ * vTildePrev i + (1 - β₂) * gTildeSq i)

/-- Unfolding definition of `paramTildeSecondMoment`. -/
theorem paramTildeSecondMoment_def {d : ℕ} (β₂ : ℝ)
    (vTildePrev gTildeSq : EuclideanSpace ℝ (Fin d)) :
    paramTildeSecondMoment β₂ vTildePrev gTildeSq =
      WithLp.toLp 2 (fun i ↦ β₂ * vTildePrev i + (1 - β₂) * gTildeSq i) := by rfl

/-- Coordinate evaluation of `paramTildeSecondMoment`. -/
@[simp]
theorem paramTildeSecondMoment_apply {d : ℕ} (β₂ : ℝ)
    (vTildePrev gTildeSq : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    paramTildeSecondMoment β₂ vTildePrev gTildeSq i =
      β₂ * vTildePrev i + (1 - β₂) * gTildeSq i := by rfl

/-- Parameterized running maximum second moment
$v_{t,i}^{(\max)} = \max(v_{t-1,i}^{(\max)}, \tilde{v}_{t,i})$. -/
noncomputable def paramMaxSecondMoment {d : ℕ}
    (vMaxPrev vTilde : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ max (vMaxPrev i) (vTilde i))

/-- Unfolding definition of `paramMaxSecondMoment`. -/
theorem paramMaxSecondMoment_def {d : ℕ} (vMaxPrev vTilde : EuclideanSpace ℝ (Fin d)) :
    paramMaxSecondMoment vMaxPrev vTilde =
      WithLp.toLp 2 (fun i ↦ max (vMaxPrev i) (vTilde i)) := by rfl

/-- Coordinate evaluation of `paramMaxSecondMoment`. -/
@[simp]
theorem paramMaxSecondMoment_apply {d : ℕ}
    (vMaxPrev vTilde : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    paramMaxSecondMoment vMaxPrev vTilde i = max (vMaxPrev i) (vTilde i) := by rfl

/-- Parameterized convex-combination second moment
$v_t = \rho \tilde{v}_t + (1 - \rho) v_t^{(\max)}$. -/
noncomputable def paramSecondMoment {d : ℕ} (ρ : ℝ)
    (vTilde vMax : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ ρ * vTilde i + (1 - ρ) * vMax i)

/-- Unfolding definition of `paramSecondMoment`. -/
theorem paramSecondMoment_def {d : ℕ} (ρ : ℝ) (vTilde vMax : EuclideanSpace ℝ (Fin d)) :
    paramSecondMoment ρ vTilde vMax =
      WithLp.toLp 2 (fun i ↦ ρ * vTilde i + (1 - ρ) * vMax i) := by rfl

/-- Coordinate evaluation of `paramSecondMoment`. -/
@[simp]
theorem paramSecondMoment_apply {d : ℕ} (ρ : ℝ)
    (vTilde vMax : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    paramSecondMoment ρ vTilde vMax i = ρ * vTilde i + (1 - ρ) * vMax i := by rfl

/-- At $\rho = 1$, `paramSecondMoment` equals $\tilde{v}_t$. -/
@[simp]
theorem paramSecondMoment_one {d : ℕ} (vTilde vMax : EuclideanSpace ℝ (Fin d)) :
    paramSecondMoment 1 vTilde vMax = vTilde := by ext i; simp

/-- At $\rho = 0$, `paramSecondMoment` equals $v_t^{(\max)}$. -/
@[simp]
theorem paramSecondMoment_zero {d : ℕ} (vTilde vMax : EuclideanSpace ℝ (Fin d)) :
    paramSecondMoment 0 vTilde vMax = vMax := by ext i; simp

/-- Complete non-learnable state of the four-optimizer parameterized optimizer $\mathcal{O}_q$. -/
@[ext]
structure ParamOptState (d : ℕ) where
  /-- Model parameter iterate $x_t \in \mathbb{R}^d$. -/
  x : EuclideanSpace ℝ (Fin d)
  /-- Base first-order moment sequence $\bar{m}_t \in \mathbb{R}^d$. -/
  mBar : EuclideanSpace ℝ (Fin d)
  /-- Gradient-difference moment sequence $n_t \in \mathbb{R}^d$. -/
  n : EuclideanSpace ℝ (Fin d)
  /-- Combined first-order moment sequence $m_t \in \mathbb{R}^d$. -/
  m : EuclideanSpace ℝ (Fin d)
  /-- Exponential moving average second-moment sequence $\tilde{v}_t \in \mathbb{R}^d$. -/
  vTilde : EuclideanSpace ℝ (Fin d)
  /-- Running maximum second-moment sequence $v_t^{(\max)} \in \mathbb{R}^d$. -/
  vMax : EuclideanSpace ℝ (Fin d)
  /-- Effective interpolated second-moment sequence $v_t \in \mathbb{R}^d$. -/
  v : EuclideanSpace ℝ (Fin d)
  /-- Previous gradient $g_{t-1} \in \mathbb{R}^d$. -/
  gPrev : EuclideanSpace ℝ (Fin d)

/-- Single-step operator $\mathcal{O}_q$ of the four-optimizer parameterized optimizer. -/
noncomputable def paramOptStep {d : ℕ} (q : ParamOptCoeffs) (α ε : ℝ)
    (st : ParamOptState d) (g : EuclideanSpace ℝ (Fin d)) : ParamOptState d :=
  let mBarNext := adanBarFirstMoment q.beta1 st.mBar g
  let nNext := adanDiffMoment q.beta3 st.n g st.gPrev
  let mNext := adanFirstMoment q.beta3 mBarNext nNext
  let gHat := adanHatGrad q.beta3 g st.gPrev
  let gTildeSq := paramTildeGradSq q.c st.v gHat
  let vTildeNext := paramTildeSecondMoment q.beta2 st.vTilde gTildeSq
  let vMaxNext := paramMaxSecondMoment st.vMax vTildeNext
  let vNext := paramSecondMoment q.rho vTildeNext vMaxNext
  { x := genericAdaptiveUpdate α ε st.x mNext vNext
    mBar := mBarNext, n := nNext, m := mNext
    vTilde := vTildeNext, vMax := vMaxNext, v := vNext, gPrev := g }

/-- Unfolding definition of `paramOptStep`. -/
theorem paramOptStep_def {d : ℕ} (q : ParamOptCoeffs) (α ε : ℝ)
    (st : ParamOptState d) (g : EuclideanSpace ℝ (Fin d)) :
    paramOptStep q α ε st g =
      let mBarNext := adanBarFirstMoment q.beta1 st.mBar g
      let nNext := adanDiffMoment q.beta3 st.n g st.gPrev
      let mNext := adanFirstMoment q.beta3 mBarNext nNext
      let gHat := adanHatGrad q.beta3 g st.gPrev
      let gTildeSq := paramTildeGradSq q.c st.v gHat
      let vTildeNext := paramTildeSecondMoment q.beta2 st.vTilde gTildeSq
      let vMaxNext := paramMaxSecondMoment st.vMax vTildeNext
      let vNext := paramSecondMoment q.rho vTildeNext vMaxNext
      { x := genericAdaptiveUpdate α ε st.x mNext vNext
        mBar := mBarNext, n := nNext, m := mNext
        vTilde := vTildeNext, vMax := vMaxNext, v := vNext, gPrev := g } := by rfl

/-- Taking $\beta_3 = 0$ in the Adan first-order moment update recovers the Adam/AMSGrad/Yogi
first-order moment update `adamFirstMoment β₁ mBarPrev g`. -/
@[simp]
theorem adanFirstMoment_beta3_zero {d : ℕ} (β₁ : ℝ)
    (mBarPrev nPrev g gPrev : EuclideanSpace ℝ (Fin d)) :
    adanFirstMoment 0 (adanBarFirstMoment β₁ mBarPrev g) (adanDiffMoment 0 nPrev g gPrev) =
      adamFirstMoment β₁ mBarPrev g := by ext i; simp

/-- Taking $\beta_3 = 0$ in the Adan extrapolated gradient $\hat{g}_t$ recovers the raw gradient
$g_t$. -/
@[simp]
theorem adanHatGrad_beta3_zero {d : ℕ} (g gPrev : EuclideanSpace ℝ (Fin d)) :
    adanHatGrad 0 g gPrev = g := by ext i; simp

/-- Exact recovery of Adam: at $q = \mathrm{adamCoeffs}(\beta_1, \beta_2)$ ($\beta_3 = 0$,
$\rho = 1$, $c = 1$), `paramOptStep` produces the exact first moment, second moment, and parameter
iterate of `adamTableStep`. -/
theorem paramOptStep_adam {d : ℕ} (β₁ β₂ α ε : ℝ)
    (st : ParamOptState d) (g : EuclideanSpace ℝ (Fin d)) :
    let stNext := paramOptStep (adamCoeffs β₁ β₂) α ε st g
    let adamNext := adamTableStep β₁ β₂ α ε ⟨st.x, st.mBar, st.vTilde⟩ g
    stNext.m = adamNext.m ∧ stNext.vTilde = adamNext.v ∧
      stNext.v = adamNext.v ∧ stNext.x = adamNext.x := by
  dsimp [paramOptStep, adamCoeffs, adamTableStep]
  have hm := adanFirstMoment_beta3_zero β₁ st.mBar st.n g st.gPrev
  have hvTilde :
      paramTildeSecondMoment β₂ st.vTilde
        (paramTildeGradSq 1 st.v (adanHatGrad 0 g st.gPrev)) =
        adamSecondMoment β₂ st.vTilde g := by ext i; simp
  refine ⟨hm, hvTilde, ?_, ?_⟩
  · rw [paramSecondMoment_one, hvTilde]
  · rw [hm, paramSecondMoment_one, hvTilde]

/-- Exact recovery of AMSGrad: at $q = \mathrm{amsgradCoeffs}(\beta_1, \beta_2)$ ($\beta_3 = 0$,
$\rho = 0$, $c = 1$), `paramOptStep` produces the exact first moment, raw second moment, running
maximum second moment, and parameter iterate of `amsgradTableStep`. -/
theorem paramOptStep_amsgrad {d : ℕ} (β₁ β₂ α ε : ℝ)
    (st : ParamOptState d) (g : EuclideanSpace ℝ (Fin d)) :
    let stNext := paramOptStep (amsgradCoeffs β₁ β₂) α ε st g
    let amsNext := amsgradTableStep β₁ β₂ α ε ⟨st.x, st.mBar, st.vTilde, st.vMax⟩ g
    stNext.m = amsNext.m ∧ stNext.vTilde = amsNext.vBar ∧
      stNext.vMax = amsNext.v ∧ stNext.v = amsNext.v ∧ stNext.x = amsNext.x := by
  dsimp [paramOptStep, amsgradCoeffs, amsgradTableStep]
  have hm := adanFirstMoment_beta3_zero β₁ st.mBar st.n g st.gPrev
  have hvTilde :
      paramTildeSecondMoment β₂ st.vTilde
        (paramTildeGradSq 1 st.v (adanHatGrad 0 g st.gPrev)) =
        amsgradBarSecondMoment β₂ st.vTilde g := by ext i; simp
  have hvMax :
      paramMaxSecondMoment st.vMax
        (paramTildeSecondMoment β₂ st.vTilde
          (paramTildeGradSq 1 st.v (adanHatGrad 0 g st.gPrev))) =
        amsgradSecondMoment st.vMax (amsgradBarSecondMoment β₂ st.vTilde g) := by
    rw [hvTilde]; rfl
  refine ⟨hm, hvTilde, hvMax, ?_, ?_⟩
  · rw [paramSecondMoment_zero, hvMax]
  · rw [hm, paramSecondMoment_zero, hvMax]

/-- Exact recovery of Adan: at $q = \mathrm{adanCoeffs}(\beta_1, \beta_2, \beta_3)$ ($\rho = 1$,
$c = 1$), `paramOptStep` produces the exact moment sequences and parameter iterate of
`adanTableStep`. -/
theorem paramOptStep_adan {d : ℕ} (β₁ β₂ β₃ α ε : ℝ)
    (st : ParamOptState d) (g : EuclideanSpace ℝ (Fin d)) :
    let stNext := paramOptStep (adanCoeffs β₁ β₂ β₃) α ε st g
    let adanNext := adanTableStep β₁ β₂ β₃ α ε
      ⟨st.x, st.mBar, st.n, st.m, st.vTilde, st.gPrev⟩ g
    stNext.mBar = adanNext.mBar ∧ stNext.n = adanNext.n ∧ stNext.m = adanNext.m ∧
      stNext.vTilde = adanNext.v ∧ stNext.v = adanNext.v ∧ stNext.x = adanNext.x := by
  dsimp [paramOptStep, adanCoeffs, adanTableStep]
  have hvTilde :
      paramTildeSecondMoment β₂ st.vTilde
        (paramTildeGradSq 1 st.v (adanHatGrad β₃ g st.gPrev)) =
        adanSecondMoment β₂ st.vTilde (adanHatGrad β₃ g st.gPrev) := by ext i; simp
  refine ⟨rfl, rfl, rfl, hvTilde, ?_, ?_⟩
  · rw [paramSecondMoment_one, hvTilde]
  · rw [paramSecondMoment_one, hvTilde]

/-- Exact recovery of Yogi: at $q = \mathrm{yogiCoeffs}(\beta_1, \beta_2)$ ($\beta_3 = 0$,
$\rho = 1$, $c = 0$) and synchronized second-moment state `st.vTilde = st.v`, `paramOptStep`
produces the exact first moment, second moment, and parameter iterate of `yogiTableStep`. -/
theorem paramOptStep_yogi {d : ℕ} (β₁ β₂ α ε : ℝ)
    (st : ParamOptState d) (g : EuclideanSpace ℝ (Fin d)) (hsync : st.vTilde = st.v) :
    let stNext := paramOptStep (yogiCoeffs β₁ β₂) α ε st g
    let yogiNext := yogiTableStep β₁ β₂ α ε ⟨st.x, st.mBar, st.v⟩ g
    stNext.m = yogiNext.m ∧ stNext.vTilde = yogiNext.v ∧
      stNext.v = yogiNext.v ∧ stNext.x = yogiNext.x := by
  dsimp [paramOptStep, yogiCoeffs, yogiTableStep]
  have hm := adanFirstMoment_beta3_zero β₁ st.mBar st.n g st.gPrev
  have hvTilde :
      paramTildeSecondMoment β₂ st.vTilde
        (paramTildeGradSq 0 st.v (adanHatGrad 0 g st.gPrev)) =
        yogiSecondMoment β₂ st.v (yogiHatSecond st.v g) := by
    rw [hsync, adanHatGrad_beta3_zero, paramTildeGradSq_zero]; rfl
  refine ⟨hm, hvTilde, ?_, ?_⟩
  · rw [paramSecondMoment_one, hvTilde]
  · rw [hm, paramSecondMoment_one, hvTilde]

/-! ### Part 4: Meta-Adaptive Optimizers, Orthogonal Projection $\Pi_{\mathcal{D}}$, and
Hyper-Gradient Calculus -/

/-- Orthogonal projection (clamping) of a real scalar $x$ onto the closed interval $[a, b]$. -/
def projIcc (a b x : ℝ) : ℝ := max a (min b x)

/-- Unfolding definition of `projIcc`. -/
theorem projIcc_def (a b x : ℝ) : projIcc a b x = max a (min b x) := by rfl

/-- Exact equality between `projIcc` and Mathlib's canonical closed-interval projection
`Set.projIcc` whenever $a \le b$. -/
theorem projIcc_eq_setProjIcc {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    projIcc a b x = (Set.projIcc a b hab x : ℝ) := by rw [projIcc_def]; rfl

/-- Lower bound of interval projection: $a \le \mathrm{projIcc}(a, b, x)$. -/
theorem le_projIcc (a b x : ℝ) : a ≤ projIcc a b x := le_max_left a (min b x)

/-- Upper bound of interval projection when $a \le b$: $\mathrm{projIcc}(a, b, x) \le b$. -/
theorem projIcc_le {a b : ℝ} (hab : a ≤ b) (x : ℝ) : projIcc a b x ≤ b :=
  max_le hab (min_le_left b x)

/-- `projIcc a b x` lies in $[a, b]$ whenever $a \le b$. -/
theorem projIcc_mem_Icc {a b : ℝ} (hab : a ≤ b) (x : ℝ) : projIcc a b x ∈ Set.Icc a b :=
  ⟨le_projIcc a b x, projIcc_le hab x⟩

/-- `projIcc a b` fixes every point $x \in [a, b]$. -/
theorem projIcc_eq_self {a b x : ℝ} (hx : x ∈ Set.Icc a b) : projIcc a b x = x := by
  rcases hx with ⟨hax, hxb⟩
  simp [projIcc, min_eq_right hxb, max_eq_right hax]

/-- Interval projection is idempotent when $a \le b$. -/
@[simp]
theorem projIcc_idem {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    projIcc a b (projIcc a b x) = projIcc a b x :=
  projIcc_eq_self (projIcc_mem_Icc hab x)

/-- Variational characterization of orthogonal projection onto $[a, b]$:
for every $y \in [a, b]$, $(x - \Pi_{[a,b]}(x))(y - \Pi_{[a,b]}(x)) \le 0$. -/
theorem projIcc_variational {a b x y : ℝ} (hab : a ≤ b) (hy : y ∈ Set.Icc a b) :
    (x - projIcc a b x) * (y - projIcc a b x) ≤ 0 := by
  rcases hy with ⟨hay, hyb⟩
  by_cases hbx : b < x
  · have hproj : projIcc a b x = b := by
      simp [projIcc, min_eq_left (le_of_lt hbx), max_eq_right hab]
    rw [hproj]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (le_of_lt hbx)) (sub_nonpos.mpr hyb)
  · push Not at hbx
    by_cases hxa : x < a
    · have hproj : projIcc a b x = a := by
        simp [projIcc, min_eq_right hbx, max_eq_left (le_of_lt hxa)]
      rw [hproj]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_lt hxa)) (sub_nonneg.mpr hay)
    · push Not at hxa
      rw [projIcc_eq_self ⟨hxa, hbx⟩, sub_self, zero_mul]

/-- Distance optimality and contraction of `projIcc a b` with respect to every $y \in [a, b]$:
$|\Pi_{[a,b]}(x) - y| \le |x - y|$. -/
theorem abs_projIcc_sub_le {a b x y : ℝ} (hab : a ≤ b) (hy : y ∈ Set.Icc a b) :
    |projIcc a b x - y| ≤ |x - y| := by
  have hvar := projIcc_variational (x := x) hab hy
  rw [← sq_le_sq]
  have hid :
      (x - y) ^ 2 - (projIcc a b x - y) ^ 2 =
        (x - projIcc a b x) ^ 2 - 2 * ((x - projIcc a b x) * (y - projIcc a b x)) := by ring
  have h1 : 0 ≤ (x - projIcc a b x) ^ 2 := sq_nonneg _
  linarith

/-- Coordinatewise orthogonal projection $\Pi_{[lo, hi]}$ of optimizer coefficients onto a general
hyper-rectangle $[lo, hi] \subseteq \mathbb{R}^5$ (covering both $[0, 1]^5$ and restricted
boxes such as $\beta_2 \in [0.5, 0.99]$ and $\beta_1, \beta_3 \in [0, 0.99]$). -/
def projBoxCoeffs (lo hi q : ParamOptCoeffs) : ParamOptCoeffs :=
  { beta1 := projIcc lo.beta1 hi.beta1 q.beta1
    beta2 := projIcc lo.beta2 hi.beta2 q.beta2
    beta3 := projIcc lo.beta3 hi.beta3 q.beta3
    rho := projIcc lo.rho hi.rho q.rho
    c := projIcc lo.c hi.c q.c }

/-- Orthogonal projection $\Pi_{\mathcal{D}}$ onto the unit hypercube $\mathcal{D} = [0, 1]^5$. -/
def projUnitCube (q : ParamOptCoeffs) : ParamOptCoeffs :=
  { beta1 := projIcc 0 1 q.beta1
    beta2 := projIcc 0 1 q.beta2
    beta3 := projIcc 0 1 q.beta3
    rho := projIcc 0 1 q.rho
    c := projIcc 0 1 q.c }

/-- Unfolding definition of `projUnitCube`. -/
theorem projUnitCube_def (q : ParamOptCoeffs) :
    projUnitCube q =
      { beta1 := projIcc 0 1 q.beta1, beta2 := projIcc 0 1 q.beta2
        beta3 := projIcc 0 1 q.beta3, rho := projIcc 0 1 q.rho, c := projIcc 0 1 q.c } := by rfl

/-- The unit-hypercube projection $\Pi_{\mathcal{D}}(q)$ always belongs to $[0, 1]^5$. -/
theorem projUnitCube_inUnitCube (q : ParamOptCoeffs) : (projUnitCube q).InUnitCube := by
  have h01 : (0 : ℝ) ≤ 1 := by norm_num
  exact ⟨projIcc_mem_Icc h01 q.beta1, projIcc_mem_Icc h01 q.beta2,
    projIcc_mem_Icc h01 q.beta3, projIcc_mem_Icc h01 q.rho, projIcc_mem_Icc h01 q.c⟩

/-- `projUnitCube` fixes any coefficient vector already in $[0, 1]^5$. -/
theorem projUnitCube_eq_self_of_inUnitCube {q : ParamOptCoeffs}
    (hq : q.InUnitCube) : projUnitCube q = q := by
  rcases hq with ⟨h1, h2, h3, h4, h5⟩
  ext <;> simp [projUnitCube, projIcc_eq_self, h1, h2, h3, h4, h5]

/-- `projUnitCube` is idempotent:
$\Pi_{\mathcal{D}}(\Pi_{\mathcal{D}}(q)) = \Pi_{\mathcal{D}}(q)$. -/
@[simp]
theorem projUnitCube_idem (q : ParamOptCoeffs) :
    projUnitCube (projUnitCube q) = projUnitCube q :=
  projUnitCube_eq_self_of_inUnitCube (projUnitCube_inUnitCube q)

/-- Coordinatewise variational inequality for the unit-hypercube orthogonal projection
$\Pi_{\mathcal{D}}$ against any $q' \in [0, 1]^5$. -/
theorem projUnitCube_variational (q : ParamOptCoeffs) {q' : ParamOptCoeffs}
    (hq' : q'.InUnitCube) :
    (q.beta1 - (projUnitCube q).beta1) * (q'.beta1 - (projUnitCube q).beta1) ≤ 0 ∧
      (q.beta2 - (projUnitCube q).beta2) * (q'.beta2 - (projUnitCube q).beta2) ≤ 0 ∧
      (q.beta3 - (projUnitCube q).beta3) * (q'.beta3 - (projUnitCube q).beta3) ≤ 0 ∧
      (q.rho - (projUnitCube q).rho) * (q'.rho - (projUnitCube q).rho) ≤ 0 ∧
      (q.c - (projUnitCube q).c) * (q'.c - (projUnitCube q).c) ≤ 0 := by
  rcases hq' with ⟨h1, h2, h3, h4, h5⟩
  have h01 : (0 : ℝ) ≤ 1 := by norm_num
  exact ⟨projIcc_variational h01 h1, projIcc_variational h01 h2,
    projIcc_variational h01 h3, projIcc_variational h01 h4, projIcc_variational h01 h5⟩

/-- Coordinatewise distance optimality of $\Pi_{\mathcal{D}}(q)$ with respect to any
$q' \in [0, 1]^5$. -/
theorem projUnitCube_dist_le (q : ParamOptCoeffs) {q' : ParamOptCoeffs}
    (hq' : q'.InUnitCube) :
    |(projUnitCube q).beta1 - q'.beta1| ≤ |q.beta1 - q'.beta1| ∧
      |(projUnitCube q).beta2 - q'.beta2| ≤ |q.beta2 - q'.beta2| ∧
      |(projUnitCube q).beta3 - q'.beta3| ≤ |q.beta3 - q'.beta3| ∧
      |(projUnitCube q).rho - q'.rho| ≤ |q.rho - q'.rho| ∧
      |(projUnitCube q).c - q'.c| ≤ |q.c - q'.c| := by
  rcases hq' with ⟨h1, h2, h3, h4, h5⟩
  have h01 : (0 : ℝ) ≤ 1 := by norm_num
  exact ⟨abs_projIcc_sub_le h01 h1, abs_projIcc_sub_le h01 h2,
    abs_projIcc_sub_le h01 h3, abs_projIcc_sub_le h01 h4, abs_projIcc_sub_le h01 h5⟩

/-- Unprojected hyper-gradient descent step $q_{t-1} - \alpha_{\mathrm{hyper}} \nabla_q f_t$
on the five interpolation coefficients. -/
def subHyperGrad (q : ParamOptCoeffs) (αHyper : ℝ) (gHyper : ParamOptCoeffs) : ParamOptCoeffs :=
  { beta1 := q.beta1 - αHyper * gHyper.beta1
    beta2 := q.beta2 - αHyper * gHyper.beta2
    beta3 := q.beta3 - αHyper * gHyper.beta3
    rho := q.rho - αHyper * gHyper.rho
    c := q.c - αHyper * gHyper.c }

/-- Joint state of the meta-adaptive optimizer MADA: underlying parameterized optimizer state
`optState` and learnable coefficient vector `coeffs`. -/
@[ext]
structure MadaState (d : ℕ) where
  /-- State of the parameterized optimizer $\mathcal{O}_q$. -/
  optState : ParamOptState d
  /-- Current interpolation coefficient vector $q_t \in \mathcal{D}$. -/
  coeffs : ParamOptCoeffs

/-- Single iteration of MADA: updates model parameters via $x_t = \mathcal{O}_{q_{t-1}}(x_{t-1})$
and updates optimizer coefficients via projected hyper-gradient descent
$q_t = \Pi_{\mathcal{D}}[q_{t-1} - \alpha_{\mathrm{hyper}} \nabla_q f_t(x_{t-1})]$. -/
noncomputable def madaStep {d : ℕ} (αLr ε αHyper : ℝ)
    (st : MadaState d) (g : EuclideanSpace ℝ (Fin d)) (gHyper : ParamOptCoeffs) : MadaState d :=
  { optState := paramOptStep st.coeffs αLr ε st.optState g
    coeffs := projUnitCube (subHyperGrad st.coeffs αHyper gHyper) }

/-- Unfolding definition of `madaStep`. -/
theorem madaStep_def {d : ℕ} (αLr ε αHyper : ℝ)
    (st : MadaState d) (g : EuclideanSpace ℝ (Fin d)) (gHyper : ParamOptCoeffs) :
    madaStep αLr ε αHyper st g gHyper =
      { optState := paramOptStep st.coeffs αLr ε st.optState g
        coeffs := projUnitCube (subHyperGrad st.coeffs αHyper gHyper) } := by rfl

/-- Every `madaStep` produces coefficients inside the unit hypercube $[0, 1]^5$. -/
theorem madaStep_coeffs_inUnitCube {d : ℕ} (αLr ε αHyper : ℝ)
    (st : MadaState d) (g : EuclideanSpace ℝ (Fin d)) (gHyper : ParamOptCoeffs) :
    (madaStep αLr ε αHyper st g gHyper).coeffs.InUnitCube :=
  projUnitCube_inUnitCube (subHyperGrad st.coeffs αHyper gHyper)

/-- Multi-step rollout of MADA over $T$ iterations. -/
noncomputable def madaRollout {d : ℕ} :
    (T : ℕ) → (αLr : ℕ → ℝ) → (ε αHyper : ℝ) → (st₀ : MadaState d) →
      (gSeq : ℕ → EuclideanSpace ℝ (Fin d)) → (gHyperSeq : ℕ → ParamOptCoeffs) → MadaState d
  | 0, _, _, _, st₀, _, _ => st₀
  | t + 1, αLr, ε, αHyper, st₀, gSeq, gHyperSeq =>
      let prev := madaRollout t αLr ε αHyper st₀ gSeq gHyperSeq
      madaStep (αLr t) ε αHyper prev (gSeq t) (gHyperSeq t)

/-- If the initial coefficients lie in $[0, 1]^5$, then the coefficients after any number of MADA
iterations $T$ remain in $[0, 1]^5$. -/
theorem madaRollout_coeffs_inUnitCube {d : ℕ} (T : ℕ) (αLr : ℕ → ℝ) (ε αHyper : ℝ)
    (st₀ : MadaState d) (gSeq : ℕ → EuclideanSpace ℝ (Fin d))
    (gHyperSeq : ℕ → ParamOptCoeffs) (h₀ : st₀.coeffs.InUnitCube) :
    (madaRollout T αLr ε αHyper st₀ gSeq gHyperSeq).coeffs.InUnitCube := by
  induction T with
  | zero => exact h₀
  | succ t _ => exact madaStep_coeffs_inUnitCube _ _ _ _ _ _

/-- Coordinatewise derivative of the interpolated second moment
$v_{t,i}(\rho) = \rho \tilde{v}_{t,i} + (1 - \rho) v_{t,i}^{(\max)}$ with respect to $\rho$:
$\frac{\partial v_{t,i}}{\partial \rho} = \tilde{v}_{t,i} - v_{t,i}^{(\max)}$. -/
theorem hasDerivAt_paramSecondMoment_coord_rho {d : ℕ}
    (vTilde vMax : EuclideanSpace ℝ (Fin d)) (i : Fin d) (ρ : ℝ) :
    HasDerivAt (fun ρ' : ℝ ↦ paramSecondMoment ρ' vTilde vMax i)
      (vTilde i - vMax i) ρ := by
  have h1 : HasDerivAt (fun ρ' : ℝ ↦ ρ' * vTilde i) (1 * vTilde i) ρ :=
    (hasDerivAt_id ρ).mul_const (vTilde i)
  have h2 : HasDerivAt (fun ρ' : ℝ ↦ (1 - ρ') * vMax i) ((0 - 1) * vMax i) ρ :=
    ((hasDerivAt_const ρ (1 : ℝ)).sub (hasDerivAt_id ρ)).mul_const (vMax i)
  have h12 : HasDerivAt (fun ρ' : ℝ ↦ ρ' * vTilde i + (1 - ρ') * vMax i)
      (1 * vTilde i + (0 - 1) * vMax i) ρ := h1.add h2
  exact h12.congr_deriv (by ring)

/-- Coordinatewise derivative of the updated parameter iterate
$x_{t,i}(\rho) = x_{t-1,i} - \alpha_t \frac{m_{t,i}}{\sqrt{v_{t,i}(\rho)} + \epsilon}$
with respect to the second-moment interpolation coefficient $\rho$:
$$\frac{\partial x_{t,i}}{\partial \rho} =
  \frac{\alpha_t m_{t,i}}{2 \sqrt{v_{t,i}(\rho)} (\sqrt{v_{t,i}(\rho)} + \epsilon)^2}
  \left(\tilde{v}_{t,i} - v_{t,i}^{(\max)}\right).$$ -/
theorem hasDerivAt_genericAdaptiveUpdate_coord_rho {d : ℕ} (α ε : ℝ)
    (xPrev m vTilde vMax : EuclideanSpace ℝ (Fin d)) (i : Fin d) (ρ : ℝ)
    (hv : 0 < paramSecondMoment ρ vTilde vMax i) (hε : 0 < ε) :
    HasDerivAt
      (fun ρ' : ℝ ↦ genericAdaptiveUpdate α ε xPrev m (paramSecondMoment ρ' vTilde vMax) i)
      ((α * m i / (2 * Real.sqrt (paramSecondMoment ρ vTilde vMax i) *
          (Real.sqrt (paramSecondMoment ρ vTilde vMax i) + ε) ^ 2)) *
        (vTilde i - vMax i))
      ρ := by
  set vρ := paramSecondMoment ρ vTilde vMax i
  have hv_ne : vρ ≠ 0 := ne_of_gt hv
  have hdenom_ne : Real.sqrt vρ + ε ≠ 0 := ne_of_gt (add_pos (Real.sqrt_pos.mpr hv) hε)
  have h_v := hasDerivAt_paramSecondMoment_coord_rho vTilde vMax i ρ
  have h_denom : HasDerivAt (fun ρ' : ℝ ↦ Real.sqrt (paramSecondMoment ρ' vTilde vMax i) + ε)
      ((vTilde i - vMax i) / (2 * Real.sqrt vρ)) ρ :=
    (h_v.sqrt hv_ne).add_const ε
  have h_inv : HasDerivAt (fun ρ' : ℝ ↦ (Real.sqrt (paramSecondMoment ρ' vTilde vMax i) + ε)⁻¹)
      (-((vTilde i - vMax i) / (2 * Real.sqrt vρ)) / (Real.sqrt vρ + ε) ^ 2) ρ :=
    h_denom.inv hdenom_ne
  have h_quo : HasDerivAt
      (fun ρ' : ℝ ↦ m i * (Real.sqrt (paramSecondMoment ρ' vTilde vMax i) + ε)⁻¹)
      (m i * (-((vTilde i - vMax i) / (2 * Real.sqrt vρ)) / (Real.sqrt vρ + ε) ^ 2)) ρ :=
    h_inv.const_mul (m i)
  have h_div : HasDerivAt
      (fun ρ' : ℝ ↦ m i / (Real.sqrt (paramSecondMoment ρ' vTilde vMax i) + ε))
      (m i * (-((vTilde i - vMax i) / (2 * Real.sqrt vρ)) / (Real.sqrt vρ + ε) ^ 2)) ρ := by
    simpa only [div_eq_mul_inv] using h_quo
  have h_sub : HasDerivAt
      (fun ρ' : ℝ ↦ xPrev i - α * (m i / (Real.sqrt (paramSecondMoment ρ' vTilde vMax i) + ε)))
      (0 - α * (m i * (-((vTilde i - vMax i) / (2 * Real.sqrt vρ)) /
        (Real.sqrt vρ + ε) ^ 2))) ρ :=
    (hasDerivAt_const ρ (xPrev i)).sub (h_div.const_mul α)
  exact h_sub.congr_deriv (by rw [neg_div, div_div]; ring)

/-- Basis decomposition of any vector in `EuclideanSpace ℝ (Fin d)` along standard unit basis
vectors `EuclideanSpace.single i 1`. -/
private theorem euclideanSpace_eq_sum_single {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    (∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℝ)) = v := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

/-- Full vector hyper-gradient chain rule for $\partial f_{t+1}(x_t(\rho)) / \partial \rho$:
for any differentiable loss $f_{t+1} : \mathbb{R}^d \to \mathbb{R}$ with gradient vector
$g_{t+1} = \nabla f_{t+1}(x_t(\rho)) \in \mathbb{R}^d$, the scalar composition
$\rho' \mapsto f_{t+1}(x_t(\rho'))$ is differentiable at $\rho$ with derivative
$$\frac{\partial f_{t+1}(x_t)}{\partial \rho} =
  \sum_{i=1}^d g_{t+1,i} \cdot
    \frac{\alpha_t m_{t,i}}{2 \sqrt{v_{t,i}} (\sqrt{v_{t,i}} + \epsilon)^2}
    \left(\tilde{v}_{t,i} - v_{t,i}^{(\max)}\right).$$ -/
theorem hasDerivAt_loss_comp_paramOpt_rho {d : ℕ} (α ε : ℝ)
    (xPrev m vTilde vMax : EuclideanSpace ℝ (Fin d)) (ρ : ℝ)
    (fNext : EuclideanSpace ℝ (Fin d) → ℝ) (gNext : EuclideanSpace ℝ (Fin d))
    (hf : HasFDerivAt fNext (innerSL ℝ gNext)
      (genericAdaptiveUpdate α ε xPrev m (paramSecondMoment ρ vTilde vMax)))
    (hv : ∀ i : Fin d, 0 < paramSecondMoment ρ vTilde vMax i) (hε : 0 < ε) :
    HasDerivAt
      (fun ρ' : ℝ ↦ fNext (genericAdaptiveUpdate α ε xPrev m (paramSecondMoment ρ' vTilde vMax)))
      (∑ i : Fin d,
        gNext i *
          ((α * m i / (2 * Real.sqrt (paramSecondMoment ρ vTilde vMax i) *
              (Real.sqrt (paramSecondMoment ρ vTilde vMax i) + ε) ^ 2)) *
            (vTilde i - vMax i)))
      ρ := by
  let dx : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 (fun i ↦
      (α * m i / (2 * Real.sqrt (paramSecondMoment ρ vTilde vMax i) *
          (Real.sqrt (paramSecondMoment ρ vTilde vMax i) + ε) ^ 2)) *
        (vTilde i - vMax i))
  have hsum : ∀ s : Finset (Fin d),
      HasDerivAt
        (fun ρ' : ℝ ↦ ∑ i ∈ s,
          genericAdaptiveUpdate α ε xPrev m (paramSecondMoment ρ' vTilde vMax) i •
            EuclideanSpace.single i (1 : ℝ))
        (∑ i ∈ s, dx i • EuclideanSpace.single i (1 : ℝ)) ρ := by
    intro s
    induction s using Finset.cons_induction with
    | empty =>
      simpa using (hasDerivAt_const ρ (0 : EuclideanSpace ℝ (Fin d)))
    | cons i s hi ih =>
      simp only [Finset.sum_cons]
      exact ((hasDerivAt_genericAdaptiveUpdate_coord_rho α ε xPrev m vTilde vMax i ρ
        (hv i) hε).smul_const (EuclideanSpace.single i (1 : ℝ))).add ih
  have hx : HasDerivAt
      (fun ρ' : ℝ ↦ genericAdaptiveUpdate α ε xPrev m (paramSecondMoment ρ' vTilde vMax))
      dx ρ := by
    simpa only [euclideanSpace_eq_sum_single] using hsum Finset.univ
  have hcomp : HasDerivAt
      (fun ρ' : ℝ ↦ fNext (genericAdaptiveUpdate α ε xPrev m (paramSecondMoment ρ' vTilde vMax)))
      (innerSL ℝ gNext dx) ρ :=
    hf.comp_hasDerivAt ρ hx
  refine hcomp.congr_deriv ?_
  simp [innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, dx, mul_comm]

end Papers.arxiv_2401_08893
