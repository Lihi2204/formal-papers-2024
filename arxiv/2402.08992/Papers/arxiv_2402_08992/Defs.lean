module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaming Liang, "Variance Reduction and Low
   Sample Complexity in Stochastic Optimization via Proximal Point Method", arXiv:2402.08992v3,
   https://arxiv.org/abs/2402.08992. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Semicontinuity.Basic
public import TauCeti.Analysis.Convex.Subdifferential

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Problem Setup, Standing Assumptions, and Core Convex-Smooth Inequalities

This module formalizes the mathematical setup, standing assumptions `(A1)`–`(A5)`, proximal
subproblem definitions, and foundational deterministic inequalities from Sections 1.1, 2, 5, and
Appendix A of Jiaming Liang, *Variance Reduction and Low Sample Complexity in Stochastic
Optimization via Proximal Point Method* (`arXiv:2402.08992v3`).

## Main declarations

- `Papers.arxiv_2402_08992.domExtend`, `Papers.arxiv_2402_08992.subdifferential`: Extended
  real-valued domain restriction and Euclidean subdifferential `\partial \psi(x)` via
  `TauCeti.subdifferential`.
- `Papers.arxiv_2402_08992.CompositeObjective`: Stochastic convex composite optimization
  problem `\min_{x \in \mathrm{dom}\, h} \{f(x) + h(x)\}` satisfying `(A1)`–`(A5)`.
- `Papers.arxiv_2402_08992.CompositeObjective.compositeObj`,
  `Papers.arxiv_2402_08992.CompositeObjective.proxObj`,
  `Papers.arxiv_2402_08992.CompositeObjective.smoothProxObj`,
  `Papers.arxiv_2402_08992.CompositeObjective.bregmanDiv`: Composite objective `\phi`, proximal
  subproblem objectives `\phi^\lambda`, `f^\lambda`, and Bregman divergence `D_h`.
- `Papers.arxiv_2402_08992.CompositeObjective.globalMin`,
  `Papers.arxiv_2402_08992.CompositeObjective.globalMinVal`,
  `Papers.arxiv_2402_08992.CompositeObjective.proxPoint`: Unique global minimizer `x_*` and
  exact proximal point `\hat{z}`.
- `Papers.arxiv_2402_08992.CompositeObjective.strongConvex_isMinOn_quadratic_le`,
  `Papers.arxiv_2402_08992.CompositeObjective.twoSided_smooth_strongConvex`,
  `Papers.arxiv_2402_08992.CompositeObjective.bregmanDiv_nonneg`,
  `Papers.arxiv_2402_08992.CompositeObjective.proxObj_sub_proxPoint_twoSided`,
  `Papers.arxiv_2402_08992.CompositeObjective.bregmanDiv_surrogate_bound`: Quadratic growth,
  two-sided smooth/strongly convex inequalities, and Bregman divergence surrogate bounds.

## Source correspondence

- `paper_ver3.tex`:
  - `\label{def:subdif}`: `Papers.arxiv_2402_08992.subdifferential`,
    `Papers.arxiv_2402_08992.domExtend`.
  - `\label{eq:ProbIntro}`, `(A1)`–`(A5)`: `Papers.arxiv_2402_08992.CompositeObjective`,
    `Papers.arxiv_2402_08992.CompositeObjective.globalMin`.
  - `\label{ineq:twoside}`:
    `Papers.arxiv_2402_08992.CompositeObjective.twoSided_smooth_strongConvex`.
  - `\label{eq:prox}`, `\label{def:flam}`:
    `Papers.arxiv_2402_08992.CompositeObjective.proxObj`,
    `Papers.arxiv_2402_08992.CompositeObjective.smoothProxObj`,
    `Papers.arxiv_2402_08992.CompositeObjective.proxPoint`.
  - `\label{def:Bregman}`: `Papers.arxiv_2402_08992.CompositeObjective.bregmanDiv`,
    `Papers.arxiv_2402_08992.CompositeObjective.bregmanDiv_nonneg`.
  - `\label{lem:dD}`, `\label{ineq:D-d}`:
    `Papers.arxiv_2402_08992.CompositeObjective.bregmanDiv_surrogate_bound`.
  - `\label{ineq:twoside1}`:
    `Papers.arxiv_2402_08992.CompositeObjective.proxObj_sub_proxPoint_twoSided`.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2402_08992

/-- Extended-real-valued extension of a function `ψ : \mathbb{R}^d \to \mathbb{R}` restricted to
a domain `S`, taking value `⊤` outside `S`. -/
noncomputable def domExtend {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : EReal :=
  by classical exact if x ∈ S then (ψ x : EReal) else ⊤

theorem domExtend_def {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    domExtend S ψ x = by classical exact if x ∈ S then (ψ x : EReal) else ⊤ := by
  unfold domExtend; rfl

@[simp]
theorem domExtend_of_mem {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ S) :
    domExtend S ψ x = (ψ x : EReal) := by
  classical simp [domExtend_def, hx]

@[simp]
theorem domExtend_of_notMem {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ S) :
    domExtend S ψ x = ⊤ := by
  classical simp [domExtend_def, hx]

/-- Euclidean subdifferential `\partial \psi(x) = \{s \in \mathbb{R}^d \mid \forall y,\,
\psi(y) \ge \psi(x) + \langle s, y - x \rangle\}`, backed by
`TauCeti.subdifferential`. -/
noncomputable def subdifferential {d : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → EReal)
    (x : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) ψ x

theorem subdifferential_def {d : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → EReal)
    (x : EuclideanSpace ℝ (Fin d)) :
    subdifferential ψ x = TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) ψ x := by
  unfold subdifferential; rfl

theorem mem_subdifferential_coe_iff {d : ℕ} {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x s : EuclideanSpace ℝ (Fin d)} :
    s ∈ subdifferential (fun z ↦ (ψ z : EReal)) x ↔ ∀ y, ψ x + ⟪s, y - x⟫_ℝ ≤ ψ y := by
  rw [subdifferential_def, TauCeti.mem_subdifferential_coe_iff]
  simp only [innerₗ_apply_apply, real_inner_comm]

theorem mem_subdifferential_domExtend_iff {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} {x s : EuclideanSpace ℝ (Fin d)} :
    s ∈ subdifferential (domExtend S ψ) x ↔
      x ∈ S ∧ ∀ y ∈ S, ψ x + ⟪s, y - x⟫_ℝ ≤ ψ y := by
  classical
  have hfn : domExtend S ψ = fun z ↦ if z ∈ S then (ψ z : EReal) else ⊤ := by
    ext z; simp [domExtend_def]
  rw [subdifferential_def, hfn]
  by_cases hx : x ∈ S
  · rw [TauCeti.mem_subdifferential_ite_iff (innerₗ (EuclideanSpace ℝ (Fin d))) hx]
    simp only [hx, true_and, innerₗ_apply_apply, real_inner_comm]
  · have htop : (if x ∈ S then (ψ x : EReal) else ⊤) = ⊤ := ite_eq_right_iff.mpr fun h ↦ absurd h hx
    rw [TauCeti.subdifferential_eq_empty_of_eq_top (innerₗ (EuclideanSpace ℝ (Fin d))) htop]
    simp [hx]

/-- Stochastic convex composite optimization problem
`\min_{x \in \mathrm{dom}\, h} \{f(x) + h(x)\}` on `\mathbb{R}^d` under standing
assumptions `(A1)`–`(A5)`. -/
structure CompositeObjective (d : ℕ) (Ω : Type*) [MeasurableSpace Ω] where
  /-- Smooth strongly convex objective component `f`. -/
  f : EuclideanSpace ℝ (Fin d) → ℝ
  /-- Proper closed convex regularizer `h`. -/
  h : EuclideanSpace ℝ (Fin d) → ℝ
  /-- Effective domain `\mathrm{dom}\, h`. -/
  domH : Set (EuclideanSpace ℝ (Fin d))
  /-- Exact gradient `\nabla f` on `\mathrm{dom}\, h`. -/
  gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
  /-- Stochastic function oracle `F(x, \xi)`. -/
  F : EuclideanSpace ℝ (Fin d) → Ω → ℝ
  /-- Stochastic gradient oracle `s(x, \xi)`. -/
  s : EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)
  /-- Probability distribution of the random variable `\xi`. -/
  P : Measure Ω
  /-- Strong convexity modulus `\mu > 0` of `f`. -/
  μ : ℝ
  /-- Gradient Lipschitz constant `L > 0` of `f`. -/
  L : ℝ
  /-- Uniform stochastic gradient variance bound `\sigma \ge 0`. -/
  σ : ℝ
  /-- Diameter bound `D > 0` on `\mathrm{dom}\, h`. -/
  D : ℝ
  /-- `P` is a probability measure. -/
  isProbabilityMeasure_P : IsProbabilityMeasure P
  /-- Positivity of strong convexity modulus `\mu`. -/
  mu_pos : 0 < μ
  /-- Positivity of gradient Lipschitz constant `L`. -/
  L_pos : 0 < L
  /-- Nonnegativity of standard deviation bound `\sigma`. -/
  sigma_nonneg : 0 ≤ σ
  /-- Positivity of domain diameter bound `D`. -/
  D_pos : 0 < D
  /-- Nonemptiness of `\mathrm{dom}\, h`. -/
  domH_nonempty : domH.Nonempty
  /-- Closedness of `\mathrm{dom}\, h`. -/
  domH_closed : IsClosed domH
  /-- Convexity of `\mathrm{dom}\, h`. -/
  domH_convex : Convex ℝ domH
  /-- Lower semicontinuity of `h` on `\mathrm{dom}\, h`. -/
  h_lsc : LowerSemicontinuousOn h domH
  /-- Convexity of `h` on `\mathrm{dom}\, h`. -/
  h_convex : ConvexOn ℝ domH h
  /-- `\mu`-strong convexity of `f` on `\mathrm{dom}\, h` (`(A4)`). -/
  f_strongConvex : StrongConvexOn domH μ f
  /-- Fréchet gradient `\nabla f(x)` of `f` at every `x \in \mathrm{dom}\, h` (`(A1)`). -/
  f_hasGradientAt : ∀ x ∈ domH, HasGradientAt f (gradF x) x
  /-- `L`-Lipschitz continuity of `\nabla f` on `\mathrm{dom}\, h` (`(A3)`). -/
  gradF_lipschitz : ∀ x ∈ domH, ∀ y ∈ domH, ‖gradF x - gradF y‖ ≤ L * ‖x - y‖
  /-- Diameter bound `\|x - y\| \le D` on `\mathrm{dom}\, h` (`(A5)`). -/
  domH_diam : ∀ x ∈ domH, ∀ y ∈ domH, ‖x - y‖ ≤ D
  /-- Unbiasedness `\mathbb{E}[F(x, \xi)] = f(x)` on `\mathrm{dom}\, h` (`(A1)`). -/
  oracleF_unbiased : ∀ x ∈ domH, ∫ ω, F x ω ∂P = f x
  /-- Unbiasedness `\mathbb{E}[s(x, \xi)] = \nabla f(x)` on `\mathrm{dom}\, h` (`(A1)`). -/
  oracleS_unbiased : ∀ x ∈ domH, ∫ ω, s x ω ∂P = gradF x
  /-- Bounded variance `\mathbb{E}[\|s(x, \xi) - \nabla f(x)\|^2] \le \sigma^2` (`(A2)`). -/
  oracleS_variance : ∀ x ∈ domH, ∫ ω, ‖s x ω - gradF x‖ ^ 2 ∂P ≤ σ ^ 2
  /-- Joint measurability of `F`. -/
  oracleF_meas : Measurable (Function.uncurry F)
  /-- Joint measurability of `s`. -/
  oracleS_meas : Measurable (Function.uncurry s)
  /-- Borel measurability of `\nabla f`. -/
  gradF_meas : Measurable gradF
  /-- Integrability of `F(x, \cdot)` for `x \in \mathrm{dom}\, h`. -/
  oracleF_integrable : ∀ x ∈ domH, Integrable (F x) P
  /-- Integrability of `s(x, \cdot)` for `x \in \mathrm{dom}\, h`. -/
  oracleS_integrable : ∀ x ∈ domH, Integrable (s x) P
  /-- Square-integrability of `\|s(x, \cdot) - \nabla f(x)\|^2` for `x \in \mathrm{dom}\, h`. -/
  oracleS_sq_integrable : ∀ x ∈ domH, Integrable (fun ω ↦ ‖s x ω - gradF x‖ ^ 2) P

attribute [local instance] CompositeObjective.isProbabilityMeasure_P

namespace CompositeObjective

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (prob : CompositeObjective d Ω)

/-- Condition number `\kappa = L / \mu`. -/
noncomputable def condNum : ℝ := prob.L / prob.μ

theorem condNum_def : prob.condNum = prob.L / prob.μ := by unfold condNum; rfl

/-- The condition number `\kappa = L / \mu` exceeds `1` whenever `\mu < L`. -/
theorem one_lt_condNum (hμL : prob.μ < prob.L) : 1 < prob.condNum := by
  rw [condNum_def, one_lt_div prob.mu_pos]
  exact hμL

/-- Composite objective `\phi(x) = f(x) + h(x)`. -/
noncomputable def compositeObj (x : EuclideanSpace ℝ (Fin d)) : ℝ := prob.f x + prob.h x

theorem compositeObj_apply (x : EuclideanSpace ℝ (Fin d)) :
    prob.compositeObj x = prob.f x + prob.h x := by unfold compositeObj; rfl

/-- Proximal subproblem objective
`\phi^\lambda(x) = \phi(x) + \frac{1}{2\lambda}\|x - \bar{z}\|^2`. -/
noncomputable def proxObj (lam : ℝ) (zBar x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  prob.compositeObj x + (1 / (2 * lam)) * ‖x - zBar‖ ^ 2

theorem proxObj_apply (lam : ℝ) (zBar x : EuclideanSpace ℝ (Fin d)) :
    prob.proxObj lam zBar x = prob.compositeObj x + (1 / (2 * lam)) * ‖x - zBar‖ ^ 2 := by
  unfold proxObj; rfl

/-- Smooth proximal part `f^\lambda(x) = f(x) + \frac{1}{2\lambda}\|x - \bar{z}\|^2`. -/
noncomputable def smoothProxObj (lam : ℝ) (zBar x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  prob.f x + (1 / (2 * lam)) * ‖x - zBar‖ ^ 2

theorem smoothProxObj_apply (lam : ℝ) (zBar x : EuclideanSpace ℝ (Fin d)) :
    prob.smoothProxObj lam zBar x = prob.f x + (1 / (2 * lam)) * ‖x - zBar‖ ^ 2 := by
  unfold smoothProxObj; rfl

/-- Bregman divergence `D_h(x, \hat{z}) = h(x) - h(\hat{z}) + \langle \nabla f(\hat{z}) +
(\hat{z} - \bar{z})/\lambda, x - \hat{z} \rangle`. -/
noncomputable def bregmanDiv (lam : ℝ) (zBar zHat x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  prob.h x - prob.h zHat + ⟪prob.gradF zHat + (1 / lam) • (zHat - zBar), x - zHat⟫_ℝ

theorem bregmanDiv_def (lam : ℝ) (zBar zHat x : EuclideanSpace ℝ (Fin d)) :
    prob.bregmanDiv lam zBar zHat x =
      prob.h x - prob.h zHat + ⟪prob.gradF zHat + (1 / lam) • (zHat - zBar), x - zHat⟫_ℝ := by
  unfold bregmanDiv; rfl

/-- Compactness of `\mathrm{dom}\, h` in `\mathbb{R}^d` from closedness and finite diameter. -/
theorem domH_compact : IsCompact prob.domH := by
  refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨prob.domH_closed, ?_⟩
  obtain ⟨x₀, hx₀⟩ := prob.domH_nonempty
  refine isBounded_iff_forall_norm_le.mpr ⟨prob.D + ‖x₀‖, fun x hx ↦ ?_⟩
  calc
    ‖x‖ = ‖(x - x₀) + x₀‖ := by abel_nf
    _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
    _ ≤ prob.D + ‖x₀‖ := add_le_add_left (prob.domH_diam x hx x₀ hx₀) _

/-- `f` is convex on `\mathrm{dom}\, h`. -/
theorem f_convex : ConvexOn ℝ prob.domH prob.f :=
  strongConvexOn_zero.mp (prob.f_strongConvex.mono prob.mu_pos.le)

/-- `f` is continuous on `\mathrm{dom}\, h`. -/
theorem f_continuousOn : ContinuousOn prob.f prob.domH :=
  fun x hx ↦ (prob.f_hasGradientAt x hx).differentiableAt.continuousAt.continuousWithinAt

/-- `\phi = f + h` is lower semicontinuous on `\mathrm{dom}\, h`. -/
theorem compositeObj_lsc : LowerSemicontinuousOn prob.compositeObj prob.domH :=
  prob.f_continuousOn.lowerSemicontinuousOn.add prob.h_lsc

/-- Strong convexity of `x \mapsto \frac{1}{2\lambda}\|x - z_0\|^2` with modulus `1/\lambda`. -/
theorem half_norm_sq_strongConvex (lam : ℝ) (z₀ : EuclideanSpace ℝ (Fin d)) :
    StrongConvexOn Set.univ (1 / lam) (fun x ↦ (1 / (2 * lam)) * ‖x - z₀‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hid : a * ‖x - z₀‖ ^ 2 + b * ‖y - z₀‖ ^ 2 - ‖(a • x + b • y) - z₀‖ ^ 2 =
      a * b * ‖x - y‖ ^ 2 := by
    have hvec : (a • x + b • y) - z₀ = a • (x - z₀) + b • (y - z₀) := by
      calc
        (a • x + b • y) - z₀ = (a • x + b • y) - (a + b) • z₀ := by rw [hab, one_smul]
        _ = a • (x - z₀) + b • (y - z₀) := by simp [add_smul, smul_sub]; abel
    have hxy : ‖(x - z₀) - (y - z₀)‖ ^ 2 = ‖x - y‖ ^ 2 := by
      rw [sub_sub_sub_cancel_right]
    have hxy_exp : ‖(x - z₀) - (y - z₀)‖ ^ 2 =
        ‖x - z₀‖ ^ 2 - 2 * ⟪x - z₀, y - z₀⟫_ℝ + ‖y - z₀‖ ^ 2 := norm_sub_sq_real _ _
    rw [hvec, norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha,
      Real.norm_of_nonneg hb, inner_smul_left, inner_smul_right, conj_trivial]
    have hab1 : a = 1 - b := by linarith
    have hba1 : b = 1 - a := by linarith
    calc
      a * ‖x - z₀‖ ^ 2 + b * ‖y - z₀‖ ^ 2 -
          ((a * ‖x - z₀‖) ^ 2 + 2 * (a * (b * ⟪x - z₀, y - z₀⟫_ℝ)) + (b * ‖y - z₀‖) ^ 2)
      _ = a * (1 - a) * ‖x - z₀‖ ^ 2 + b * (1 - b) * ‖y - z₀‖ ^ 2 -
            2 * a * b * ⟪x - z₀, y - z₀⟫_ℝ := by ring
      _ = a * b * (‖x - z₀‖ ^ 2 - 2 * ⟪x - z₀, y - z₀⟫_ℝ + ‖y - z₀‖ ^ 2) := by
          rw [← hab1, ← hba1]; ring
      _ = a * b * ‖x - y‖ ^ 2 := by rw [← hxy_exp, hxy]
  simp only [smul_eq_mul]
  have hmul : (1 / (2 * lam)) * (a * ‖x - z₀‖ ^ 2 + b * ‖y - z₀‖ ^ 2 - ‖(a • x + b • y) - z₀‖ ^ 2) =
      (1 / (2 * lam)) * (a * b * ‖x - y‖ ^ 2) := by rw [hid]
  have hcoeff : (1 / (2 * lam)) * (a * b * ‖x - y‖ ^ 2) =
      a * b * (1 / lam / 2 * ‖x - y‖ ^ 2) := by ring
  linarith

/-- Quadratic growth of the minimizer of `\psi + g` when `\psi` is `m`-strongly convex
and `g` is convex on a convex set `S`. -/
theorem strongConvex_isMinOn_quadratic_le {S : Set (EuclideanSpace ℝ (Fin d))}
    {ψ g : EuclideanSpace ℝ (Fin d) → ℝ} {m : ℝ} {xStar x : EuclideanSpace ℝ (Fin d)}
    (hψ : StrongConvexOn S m ψ) (hg : ConvexOn ℝ S g)
    (hxStar : xStar ∈ S) (hx : x ∈ S) (hmin : IsMinOn (fun z ↦ ψ z + g z) S xStar) :
    ψ xStar + g xStar + m / 2 * ‖x - xStar‖ ^ 2 ≤ ψ x + g x := by
  have hslope : ∀ᶠ t : ℝ in 𝓝[>] 0,
      m / 2 * ‖x - xStar‖ ^ 2 ≤
        (ψ x + g x) - (ψ xStar + g xStar) + t * (m / 2 * ‖x - xStar‖ ^ 2) := by
    refine mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ ?_
    have ht0 : 0 < t := ht.1
    have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
    have hsum : (1 - t) + t = 1 := sub_add_cancel 1 t
    have hmem : (1 - t) • xStar + t • x ∈ S := hψ.1 hxStar hx ht1.le ht0.le hsum
    have hle : ψ xStar + g xStar ≤ ψ ((1 - t) • xStar + t • x) + g ((1 - t) • xStar + t • x) :=
      isMinOn_iff.mp hmin _ hmem
    have hψ_sc := hψ.2 hxStar hx ht1.le ht0.le hsum
    have hg_cv := hg.2 hxStar hx ht1.le ht0.le hsum
    simp only [smul_eq_mul] at hψ_sc hg_cv
    have hnorm : ‖xStar - x‖ ^ 2 = ‖x - xStar‖ ^ 2 := by rw [norm_sub_rev]
    rw [hnorm] at hψ_sc
    have hcomb : t * (1 - t) * (m / 2 * ‖x - xStar‖ ^ 2) ≤
        t * ((ψ x + g x) - (ψ xStar + g xStar)) := by
      nlinarith
    exact (mul_le_mul_iff_of_pos_left ht0).mp (by linarith)
  have htend : Tendsto
      (fun t : ℝ ↦ (ψ x + g x) - (ψ xStar + g xStar) + t * (m / 2 * ‖x - xStar‖ ^ 2))
      (𝓝[>] 0) (𝓝 ((ψ x + g x) - (ψ xStar + g xStar))) := by
    have h0 : Tendsto
        (fun t : ℝ ↦ (ψ x + g x) - (ψ xStar + g xStar) + t * (m / 2 * ‖x - xStar‖ ^ 2))
        (𝓝 (0 : ℝ))
        (𝓝 ((ψ x + g x) - (ψ xStar + g xStar) + (0 : ℝ) * (m / 2 * ‖x - xStar‖ ^ 2))) :=
      tendsto_const_nhds.add (tendsto_id.mul_const (m / 2 * ‖x - xStar‖ ^ 2))
    rw [zero_mul, add_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hlim := ge_of_tendsto htend hslope
  linarith

/-- Uniqueness of minimizers of `\psi + g` on `S` when `\psi` is `m`-strongly convex with `m > 0`
and `g` is convex. -/
theorem strongConvex_isMinOn_unique {S : Set (EuclideanSpace ℝ (Fin d))}
    {ψ g : EuclideanSpace ℝ (Fin d) → ℝ} {m : ℝ} {x₁ x₂ : EuclideanSpace ℝ (Fin d)}
    (hψ : StrongConvexOn S m ψ) (hm : 0 < m) (hg : ConvexOn ℝ S g)
    (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S)
    (hmin₁ : IsMinOn (fun z ↦ ψ z + g z) S x₁) (hmin₂ : IsMinOn (fun z ↦ ψ z + g z) S x₂) :
    x₁ = x₂ := by
  have hq := strongConvex_isMinOn_quadratic_le hψ hg hx₁ hx₂ hmin₁
  have hle : ψ x₂ + g x₂ ≤ ψ x₁ + g x₁ := isMinOn_iff.mp hmin₂ x₁ hx₁
  have hnorm_sq : m / 2 * ‖x₂ - x₁‖ ^ 2 ≤ 0 := by linarith
  have hnonneg : 0 ≤ m / 2 * ‖x₂ - x₁‖ ^ 2 := by positivity
  have hprod_zero : m / 2 * ‖x₂ - x₁‖ ^ 2 = 0 := le_antisymm hnorm_sq hnonneg
  have hnorm_zero : ‖x₂ - x₁‖ ^ 2 = 0 :=
    (mul_eq_zero.mp hprod_zero).resolve_left (by positivity)
  have hsub : x₂ - x₁ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_zero)
  exact (sub_eq_zero.mp hsub).symm

/-- Existence and uniqueness of the global minimizer `x_*` of `\phi = f + h` on `\mathrm{dom}\,
h`. -/
theorem existsUnique_isMinOn_compositeObj :
    ∃! xStar ∈ prob.domH, IsMinOn prob.compositeObj prob.domH xStar := by
  obtain ⟨xStar, hxStar, hmin⟩ :=
    prob.compositeObj_lsc.exists_isMinOn prob.domH_nonempty prob.domH_compact
  refine ⟨xStar, ⟨hxStar, hmin⟩, fun y ⟨hy, hminy⟩ ↦ ?_⟩
  exact strongConvex_isMinOn_unique prob.f_strongConvex prob.mu_pos
    prob.h_convex hy hxStar hminy hmin

/-- Unique global minimizer `x_*` of `\phi` over `\mathrm{dom}\, h`. -/
noncomputable def globalMin : EuclideanSpace ℝ (Fin d) :=
  prob.existsUnique_isMinOn_compositeObj.choose

theorem globalMin_mem : prob.globalMin ∈ prob.domH :=
  prob.existsUnique_isMinOn_compositeObj.choose_spec.1.1

theorem globalMin_isMinOn : IsMinOn prob.compositeObj prob.domH prob.globalMin :=
  prob.existsUnique_isMinOn_compositeObj.choose_spec.1.2

theorem globalMin_eq_of_isMinOn {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ prob.domH)
    (hmin : IsMinOn prob.compositeObj prob.domH x) :
    x = prob.globalMin :=
  prob.existsUnique_isMinOn_compositeObj.choose_spec.2 x ⟨hx, hmin⟩

/-- Optimal objective value `\phi_* = \phi(x_*)`. -/
noncomputable def globalMinVal : ℝ := prob.compositeObj prob.globalMin

theorem globalMinVal_def : prob.globalMinVal = prob.compositeObj prob.globalMin := by
  unfold globalMinVal; rfl

/-- Existence and uniqueness of the proximal subproblem minimizer `\hat{z}` of `\phi^\lambda`
over `\mathrm{dom}\, h`. -/
theorem existsUnique_isMinOn_proxObj {lam : ℝ} (hlam : 0 < lam)
    (zBar : EuclideanSpace ℝ (Fin d)) :
    ∃! zHat ∈ prob.domH, IsMinOn (prob.proxObj lam zBar) prob.domH zHat := by
  have hlsc : LowerSemicontinuousOn (prob.proxObj lam zBar) prob.domH := by
    refine prob.compositeObj_lsc.add ?_
    exact (continuous_const.mul
      ((continuous_id.sub continuous_const).norm.pow 2)).continuousOn.lowerSemicontinuousOn
  obtain ⟨zHat, hzHat, hmin⟩ :=
    hlsc.exists_isMinOn prob.domH_nonempty prob.domH_compact
  have hsc : StrongConvexOn prob.domH (prob.μ + 1 / lam) (prob.smoothProxObj lam zBar) := by
    have hq : StrongConvexOn prob.domH (1 / lam)
        (fun x ↦ (1 / (2 * lam)) * ‖x - zBar‖ ^ 2) :=
      ⟨prob.domH_convex, fun x _ y _ a b ha hb hab ↦
        (half_norm_sq_strongConvex lam zBar).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab⟩
    refine ⟨prob.domH_convex, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have h1 := prob.f_strongConvex.2 hx hy ha hb hab
    have h2 := hq.2 hx hy ha hb hab
    simp only [smoothProxObj_apply, smul_eq_mul] at h1 h2 ⊢
    linarith
  have hmin' : IsMinOn (fun z ↦ prob.smoothProxObj lam zBar z + prob.h z) prob.domH zHat := by
    rw [isMinOn_iff] at hmin ⊢
    intro z hz
    have hle := hmin z hz
    simp only [proxObj_apply, smoothProxObj_apply, compositeObj_apply] at hle ⊢
    linarith
  refine ⟨zHat, ⟨hzHat, hmin⟩, fun y ⟨hy, hminy⟩ ↦ ?_⟩
  have hminy' : IsMinOn (fun z ↦ prob.smoothProxObj lam zBar z + prob.h z) prob.domH y := by
    rw [isMinOn_iff] at hminy ⊢
    intro z hz
    have hle := hminy z hz
    simp only [proxObj_apply, smoothProxObj_apply, compositeObj_apply] at hle ⊢
    linarith
  have hpos : 0 < prob.μ + 1 / lam := by
    have := prob.mu_pos; positivity
  exact strongConvex_isMinOn_unique hsc hpos prob.h_convex hy hzHat hminy' hmin'

/-- Exact proximal point `\hat{z} = \arg\min_{x \in \mathrm{dom}\, h} \phi^\lambda(x)`. -/
noncomputable def proxPoint (lam : ℝ) (zBar : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  if hlam : 0 < lam then (prob.existsUnique_isMinOn_proxObj hlam zBar).choose else zBar

theorem proxPoint_mem {lam : ℝ} (hlam : 0 < lam) (zBar : EuclideanSpace ℝ (Fin d)) :
    prob.proxPoint lam zBar ∈ prob.domH := by
  simp only [proxPoint, hlam, ↓reduceDIte]
  exact (prob.existsUnique_isMinOn_proxObj hlam zBar).choose_spec.1.1

theorem proxPoint_isMinOn {lam : ℝ} (hlam : 0 < lam) (zBar : EuclideanSpace ℝ (Fin d)) :
    IsMinOn (prob.proxObj lam zBar) prob.domH (prob.proxPoint lam zBar) := by
  simp only [proxPoint, hlam, ↓reduceDIte]
  exact (prob.existsUnique_isMinOn_proxObj hlam zBar).choose_spec.1.2

theorem proxPoint_eq_of_isMinOn {lam : ℝ} (hlam : 0 < lam) (zBar x : EuclideanSpace ℝ (Fin d))
    (hx : x ∈ prob.domH) (hmin : IsMinOn (prob.proxObj lam zBar) prob.domH x) :
    x = prob.proxPoint lam zBar := by
  simp only [proxPoint, hlam, ↓reduceDIte]
  exact (prob.existsUnique_isMinOn_proxObj hlam zBar).choose_spec.2 x ⟨hx, hmin⟩

/-- Two-sided quadratic bounds from `L`-smoothness and `\mu`-strong convexity of `f`:
`\frac{\mu}{2}\|y - x\|^2 \le f(y) - f(x) -
\langle \nabla f(x), y - x \rangle \le \frac{L}{2}\|y - x\|^2`. -/
theorem twoSided_smooth_strongConvex {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ prob.domH) (hy : y ∈ prob.domH) :
    prob.μ / 2 * ‖y - x‖ ^ 2 ≤ prob.f y - prob.f x - ⟪prob.gradF x, y - x⟫_ℝ ∧
      prob.f y - prob.f x - ⟪prob.gradF x, y - x⟫_ℝ ≤ prob.L / 2 * ‖y - x‖ ^ 2 := by
  set γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ x + t • (y - x)
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ prob.domH := by
    intro t ht
    have hconv : γ t = (1 - t) • x + t • y := by
      simp only [γ, sub_smul, one_smul, smul_sub]
      abel
    rw [hconv]
    exact prob.domH_convex hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (y - x) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ s • (y - x)) ((1 : ℝ) • (y - x)) t :=
      HasDerivAt.smul_const (hasDerivAt_id t) (y - x)
    rw [one_smul] at h1
    simpa [γ] using h1.const_add x
  constructor
  · set φ_line : ℝ → ℝ := fun t ↦ prob.f (γ t)
    have hderiv0 : HasDerivAt φ_line ⟪prob.gradF x, y - x⟫_ℝ 0 := by
      have hf0 : HasFDerivAt prob.f
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (prob.gradF x)) (γ 0) := by
        have h0 : γ 0 = x := by simp [γ]
        rw [h0]
        exact (prob.f_hasGradientAt x hx).hasFDerivAt
      have hg := hf0.comp_hasDerivAt 0 (hγ_deriv 0)
      have hfn : (prob.f ∘ γ) = φ_line := rfl
      rw [hfn] at hg
      simpa using hg
    have hslope_tendsto : Tendsto (slope φ_line 0) (𝓝[>] 0) (𝓝 ⟪prob.gradF x, y - x⟫_ℝ) :=
      (hasDerivAt_iff_tendsto_slope.mp hderiv0).mono_left
        (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)
    have hbound : ∀ᶠ t : ℝ in 𝓝[>] 0,
        slope φ_line 0 t ≤ prob.f y - prob.f x - (1 - t) * (prob.μ / 2 * ‖y - x‖ ^ 2) := by
      refine mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ ?_
      dsimp only [Set.mem_ofPred_eq]
      have ht0 : 0 < t := ht.1
      have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
      have hsum : (1 - t) + t = 1 := sub_add_cancel 1 t
      have hconv : γ t = (1 - t) • x + t • y := by
        simp only [γ, sub_smul, one_smul, smul_sub]
        abel
      have hsc := prob.f_strongConvex.2 hx hy ht1.le ht0.le hsum
      rw [← hconv] at hsc
      simp only [smul_eq_mul] at hsc
      have hnorm : ‖x - y‖ ^ 2 = ‖y - x‖ ^ 2 := by rw [norm_sub_rev]
      rw [hnorm] at hsc
      rw [slope_def_field]
      simp only [φ_line, sub_zero]
      have hγ0 : γ 0 = x := by simp [γ]
      rw [hγ0, div_le_iff₀ ht0]
      nlinarith
    have htend_rhs : Tendsto
        (fun t : ℝ ↦ prob.f y - prob.f x - (1 - t) * (prob.μ / 2 * ‖y - x‖ ^ 2))
        (𝓝[>] 0) (𝓝 (prob.f y - prob.f x - prob.μ / 2 * ‖y - x‖ ^ 2)) := by
      have h0 : Tendsto
          (fun t : ℝ ↦ prob.f y - prob.f x - (1 - t) * (prob.μ / 2 * ‖y - x‖ ^ 2))
          (𝓝 (0 : ℝ))
          (𝓝 (prob.f y - prob.f x - (1 - (0 : ℝ)) * (prob.μ / 2 * ‖y - x‖ ^ 2))) :=
        tendsto_const_nhds.sub ((tendsto_const_nhds.sub tendsto_id).mul_const _)
      rw [sub_zero, one_mul] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    have hlim := le_of_tendsto_of_tendsto hslope_tendsto htend_rhs hbound
    linarith
  · have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s ↦ prob.f (γ s)) ⟪prob.gradF (γ t), y - x⟫_ℝ t := by
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hg := (prob.f_hasGradientAt (γ t) (hγ_mem t ht)).hasFDerivAt.comp_hasDerivAt t
        (hγ_deriv t)
      have hfn : (prob.f ∘ γ) = fun s ↦ prob.f (γ s) := rfl
      rw [hfn] at hg
      simpa using hg
    have hcont : ContinuousOn (fun t ↦ ⟪prob.gradF (γ t), y - x⟫_ℝ) (Set.uIcc (0 : ℝ) 1) := by
      rw [Set.uIcc_of_le zero_le_one]
      have hg_cont : ContinuousOn (fun t ↦ prob.gradF (γ t)) (Set.Icc 0 1) := by
        refine Metric.continuousOn_iff.mpr fun t ht ε hε ↦ ?_
        have hL : 0 < prob.L := prob.L_pos
        have hD : 0 < prob.D := prob.D_pos
        have hden : 0 < prob.L * (prob.D + 1) := by positivity
        refine ⟨ε / (prob.L * (prob.D + 1)), div_pos hε hden, fun s hs hdist ↦ ?_⟩
        rw [Real.dist_eq] at hdist
        rw [dist_eq_norm]
        have hsub : γ s - γ t = (s - t) • (y - x) := by
          simp only [γ, sub_smul]
          abel
        have hnorm_sub : ‖γ s - γ t‖ = |s - t| * ‖y - x‖ := by
          rw [hsub, norm_smul, Real.norm_eq_abs]
        have hstep1 : ‖prob.gradF (γ s) - prob.gradF (γ t)‖ ≤ prob.L * (|s - t| * ‖y - x‖) := by
          rw [← hnorm_sub]
          exact prob.gradF_lipschitz (γ s) (hγ_mem s hs) (γ t) (hγ_mem t ht)
        have hstep2 : prob.L * (|s - t| * ‖y - x‖) ≤ prob.L * (|s - t| * (prob.D + 1)) := by
          have hyx : ‖y - x‖ ≤ prob.D + 1 := (prob.domH_diam y hy x hx).trans (by linarith)
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hyx (abs_nonneg _)) hL.le
        have hstep3 : prob.L * (|s - t| * (prob.D + 1)) < ε := by
          have hmul := mul_lt_mul_of_pos_left hdist hden
          rw [mul_div_cancel₀ ε hden.ne'] at hmul
          linarith
        exact hstep1.trans_lt (hstep2.trans_lt hstep3)
      exact hg_cont.inner continuousOn_const
    have hftc :
        ∫ t in (0 : ℝ)..1, ⟪prob.gradF (γ t), y - x⟫_ℝ = prob.f (γ 1) - prob.f (γ 0) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
    have hγ0 : γ 0 = x := by simp [γ]
    have hγ1 : γ 1 = y := by simp [γ]
    rw [hγ0, hγ1] at hftc
    have hconst : ∫ _t in (0 : ℝ)..1, ⟪prob.gradF x, y - x⟫_ℝ = ⟪prob.gradF x, y - x⟫_ℝ := by
      simp
    have hdiff_int :
        prob.f y - prob.f x - ⟪prob.gradF x, y - x⟫_ℝ =
          ∫ t in (0 : ℝ)..1, ⟪prob.gradF (γ t) - prob.gradF x, y - x⟫_ℝ := by
      rw [← hftc, ← hconst, ← intervalIntegral.integral_sub hcont.intervalIntegrable
        intervalIntegrable_const]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [inner_sub_left]
    have hlin_int :
        ∫ t in (0 : ℝ)..1, (prob.L * ‖y - x‖ ^ 2) * t = prob.L / 2 * ‖y - x‖ ^ 2 := by
      rw [intervalIntegral.integral_const_mul, integral_id]
      norm_num
      ring
    have hsub_cont : ContinuousOn (fun t ↦ ⟪prob.gradF (γ t) - prob.gradF x, y - x⟫_ℝ)
        (Set.uIcc (0 : ℝ) 1) := by
      have heq : (fun t ↦ ⟪prob.gradF (γ t) - prob.gradF x, y - x⟫_ℝ) =
          fun t ↦ ⟪prob.gradF (γ t), y - x⟫_ℝ - ⟪prob.gradF x, y - x⟫_ℝ := by
        ext t; exact inner_sub_left _ _ _
      rw [heq]
      exact hcont.sub continuousOn_const
    rw [hdiff_int, ← hlin_int]
    refine intervalIntegral.integral_mono_on zero_le_one
      hsub_cont.intervalIntegrable
      (continuous_const.mul continuous_id).continuousOn.intervalIntegrable fun t ht ↦ ?_
    have hL : 0 < prob.L := prob.L_pos
    have hsub_t : γ t - x = t • (y - x) := by simp [γ]
    have hnorm_t : ‖γ t - x‖ = t * ‖y - x‖ := by
      rw [hsub_t, norm_smul, Real.norm_of_nonneg ht.1]
    have hlip_t : ‖prob.gradF (γ t) - prob.gradF x‖ ≤ prob.L * (t * ‖y - x‖) := by
      rw [← hnorm_t]
      exact prob.gradF_lipschitz (γ t) (hγ_mem t ht) x hx
    calc
      ⟪prob.gradF (γ t) - prob.gradF x, y - x⟫_ℝ
        ≤ ‖prob.gradF (γ t) - prob.gradF x‖ * ‖y - x‖ := real_inner_le_norm _ _
      _ ≤ (prob.L * (t * ‖y - x‖)) * ‖y - x‖ :=
          mul_le_mul_of_nonneg_right hlip_t (norm_nonneg _)
      _ = (prob.L * ‖y - x‖ ^ 2) * t := by ring

/-- Nonnegativity of the Bregman divergence `D_h(x, \hat{z}) \ge 0` at the proximal minimizer
`\hat{z}` for all `x \in \mathrm{dom}\, h`. -/
theorem bregmanDiv_nonneg {lam : ℝ} (hlam : 0 < lam)
    (zBar : EuclideanSpace ℝ (Fin d)) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ prob.domH) :
    0 ≤ prob.bregmanDiv lam zBar (prob.proxPoint lam zBar) x := by
  set zHat := prob.proxPoint lam zBar
  have hzHat : zHat ∈ prob.domH := prob.proxPoint_mem hlam zBar
  have hmin : IsMinOn (prob.proxObj lam zBar) prob.domH zHat := prob.proxPoint_isMinOn hlam zBar
  set g := prob.gradF zHat + (1 / lam) • (zHat - zBar)
  set φ_line : ℝ → ℝ := fun t ↦ prob.smoothProxObj lam zBar (zHat + t • (x - zHat))
  have hf_line : HasDerivAt (fun t : ℝ ↦ prob.f (zHat + t • (x - zHat)))
      ⟪prob.gradF zHat, x - zHat⟫_ℝ 0 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ s • (x - zHat)) ((1 : ℝ) • (x - zHat)) 0 :=
      HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ)) (x - zHat)
    rw [one_smul] at h1
    have hline : HasDerivAt (fun t : ℝ ↦ zHat + t • (x - zHat)) (x - zHat) 0 := h1.const_add zHat
    have hf0 : HasFDerivAt prob.f
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (prob.gradF zHat))
        (zHat + (0 : ℝ) • (x - zHat)) := by
      simp only [zero_smul, add_zero]
      exact (prob.f_hasGradientAt zHat hzHat).hasFDerivAt
    have hg := hf0.comp_hasDerivAt 0 hline
    have hfn : (prob.f ∘ fun t : ℝ ↦ zHat + t • (x - zHat)) =
        fun t : ℝ ↦ prob.f (zHat + t • (x - zHat)) := rfl
    rw [hfn] at hg
    simpa using hg
  have hq_line : HasDerivAt (fun t : ℝ ↦ (1 / (2 * lam)) * ‖(zHat + t • (x - zHat)) - zBar‖ ^ 2)
      ⟪(1 / lam) • (zHat - zBar), x - zHat⟫_ℝ 0 := by
    have hexp : ∀ t : ℝ, (1 / (2 * lam)) * ‖(zHat + t • (x - zHat)) - zBar‖ ^ 2 =
        (1 / (2 * lam)) * ‖zHat - zBar‖ ^ 2 +
          t * ⟪(1 / lam) • (zHat - zBar), x - zHat⟫_ℝ +
          t ^ 2 * ((1 / (2 * lam)) * ‖x - zHat‖ ^ 2) := by
      intro t
      have hvec : (zHat + t • (x - zHat)) - zBar = (zHat - zBar) + t • (x - zHat) := by abel
      rw [hvec, norm_add_sq_real, inner_smul_right, inner_smul_left, norm_smul, Real.norm_eq_abs,
        conj_trivial, mul_pow, sq_abs]
      field_simp
    simp_rw [hexp]
    have hlin : HasDerivAt (fun t : ℝ ↦ t * ⟪(1 / lam) • (zHat - zBar), x - zHat⟫_ℝ)
        (1 * ⟪(1 / lam) • (zHat - zBar), x - zHat⟫_ℝ) 0 :=
      HasDerivAt.mul_const (hasDerivAt_id (0 : ℝ)) _
    have hquad : HasDerivAt (fun t : ℝ ↦ t ^ 2 * ((1 / (2 * lam)) * ‖x - zHat‖ ^ 2))
        (((2 : ℕ) : ℝ) * (0 : ℝ) ^ (2 - 1) * 1 * ((1 / (2 * lam)) * ‖x - zHat‖ ^ 2)) 0 :=
      HasDerivAt.mul_const (HasDerivAt.pow (hasDerivAt_id (0 : ℝ)) 2) _
    have htot := (hlin.const_add ((1 / (2 * lam)) * ‖zHat - zBar‖ ^ 2)).add hquad
    convert htot using 1
    ring
  have hφ_deriv : HasDerivAt φ_line ⟪g, x - zHat⟫_ℝ 0 := by
    have hsum := hf_line.add hq_line
    have hfn : ((fun t : ℝ ↦ prob.f (zHat + t • (x - zHat))) +
        fun t : ℝ ↦ (1 / (2 * lam)) * ‖(zHat + t • (x - zHat)) - zBar‖ ^ 2) = φ_line := rfl
    rw [hfn] at hsum
    convert hsum using 1
    simp [g, inner_add_left]
  have hslope_tendsto : Tendsto (slope φ_line 0) (𝓝[>] 0) (𝓝 ⟪g, x - zHat⟫_ℝ) :=
    (hasDerivAt_iff_tendsto_slope.mp hφ_deriv).mono_left
      (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)
  have hbound : ∀ᶠ t : ℝ in 𝓝[>] 0,
      0 ≤ prob.h x - prob.h zHat + slope φ_line 0 t := by
    refine mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ ?_
    dsimp only [Set.mem_ofPred_eq]
    have ht0 : 0 < t := ht.1
    have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
    have hsum : (1 - t) + t = 1 := sub_add_cancel 1 t
    have hconv_eq : zHat + t • (x - zHat) = (1 - t) • zHat + t • x := by
      simp only [sub_smul, one_smul, smul_sub]
      abel
    have hmem : zHat + t • (x - zHat) ∈ prob.domH := by
      rw [hconv_eq]
      exact prob.domH_convex hzHat hx ht1.le ht0.le hsum
    have hle : prob.proxObj lam zBar zHat ≤ prob.proxObj lam zBar (zHat + t • (x - zHat)) :=
      isMinOn_iff.mp hmin _ hmem
    have hh_cv := prob.h_convex.2 hzHat hx ht1.le ht0.le hsum
    rw [← hconv_eq] at hh_cv
    simp only [smul_eq_mul] at hh_cv
    have hpos_mul : 0 ≤ t * (prob.h x - prob.h zHat + slope φ_line 0 t) := by
      rw [slope_def_field]
      simp only [φ_line, sub_zero, zero_smul, add_zero]
      have hcancel : t * ((prob.smoothProxObj lam zBar (zHat + t • (x - zHat)) -
          prob.smoothProxObj lam zBar zHat) / t) =
          prob.smoothProxObj lam zBar (zHat + t • (x - zHat)) -
            prob.smoothProxObj lam zBar zHat :=
        mul_div_cancel₀ _ ht0.ne'
      rw [mul_add, hcancel]
      simp only [proxObj_apply, smoothProxObj_apply, compositeObj_apply] at hle ⊢
      linarith
    exact nonneg_of_mul_nonneg_right hpos_mul ht0
  have hlim := ge_of_tendsto (tendsto_const_nhds.add hslope_tendsto) hbound
  rw [bregmanDiv_def]
  exact hlim

/-- Two-sided quadratic and Bregman bounds for `\phi^\lambda(x) - \phi^\lambda(\hat{z})`. -/
theorem proxObj_sub_proxPoint_twoSided {lam : ℝ} (hlam : 0 < lam)
    (zBar : EuclideanSpace ℝ (Fin d)) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ prob.domH) :
    let zHat := prob.proxPoint lam zBar
    (1 + lam * prob.μ) / (2 * lam) * ‖x - zHat‖ ^ 2 + prob.bregmanDiv lam zBar zHat x ≤
        prob.proxObj lam zBar x - prob.proxObj lam zBar zHat ∧
      prob.proxObj lam zBar x - prob.proxObj lam zBar zHat ≤
        (1 + lam * prob.L) / (2 * lam) * ‖x - zHat‖ ^ 2 + prob.bregmanDiv lam zBar zHat x := by
  intro zHat
  have hzHat : zHat ∈ prob.domH := prob.proxPoint_mem hlam zBar
  obtain ⟨hf_lo, hf_hi⟩ := prob.twoSided_smooth_strongConvex hzHat hx
  have hquad_id :
      (1 / (2 * lam)) * ‖x - zBar‖ ^ 2 - (1 / (2 * lam)) * ‖zHat - zBar‖ ^ 2 -
          ⟪(1 / lam) • (zHat - zBar), x - zHat⟫_ℝ =
        (1 / (2 * lam)) * ‖x - zHat‖ ^ 2 := by
    have hsplit : x - zBar = (x - zHat) + (zHat - zBar) := by abel
    rw [hsplit, norm_add_sq_real, inner_smul_left, conj_trivial, real_inner_comm (zHat - zBar)]
    field_simp
    ring
  have hdiff_id :
      prob.proxObj lam zBar x - prob.proxObj lam zBar zHat =
        (prob.f x - prob.f zHat - ⟪prob.gradF zHat, x - zHat⟫_ℝ) +
          (1 / (2 * lam)) * ‖x - zHat‖ ^ 2 + prob.bregmanDiv lam zBar zHat x := by
    simp only [proxObj_apply, compositeObj_apply, bregmanDiv_def, inner_add_left]
    linarith [hquad_id]
  have hc_lo : prob.μ / 2 * ‖x - zHat‖ ^ 2 + (1 / (2 * lam)) * ‖x - zHat‖ ^ 2 =
      (1 + lam * prob.μ) / (2 * lam) * ‖x - zHat‖ ^ 2 := by
    field_simp
    ring
  have hc_hi : prob.L / 2 * ‖x - zHat‖ ^ 2 + (1 / (2 * lam)) * ‖x - zHat‖ ^ 2 =
      (1 + lam * prob.L) / (2 * lam) * ‖x - zHat‖ ^ 2 := by
    field_simp
    ring
  constructor <;> linarith

/-- Perturbation bounds between the exact Bregman divergence `D_h(x, \hat{z})` and the
surrogate metric `d_h(x, \hat{z})` for `x \in \mathrm{dom}\, h` and `\hat{z} =
\mathrm{proxPoint}`. -/
theorem bregmanDiv_surrogate_bound {lam : ℝ} (hlam : 0 < lam)
    (zBar wTilde sBar : EuclideanSpace ℝ (Fin d))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ prob.domH) :
    let zHat := prob.proxPoint lam zBar
    let dh := |prob.h x - prob.h zHat + ⟪sBar + (1 / lam) • (wTilde - zBar), x - zHat⟫_ℝ|
    dh ≤ prob.bregmanDiv lam zBar zHat x +
        (‖sBar - prob.gradF zHat‖ + (1 / lam) * ‖wTilde - zHat‖) * ‖x - zHat‖ ∧
      prob.bregmanDiv lam zBar zHat x ≤ dh +
        (‖sBar - prob.gradF zHat‖ + (1 / lam) * ‖wTilde - zHat‖) * ‖x - zHat‖ := by
  intro zHat dh
  have hdiff_vec :
      (sBar + (1 / lam) • (wTilde - zBar)) - (prob.gradF zHat + (1 / lam) • (zHat - zBar)) =
        (sBar - prob.gradF zHat) + (1 / lam) • (wTilde - zHat) := by
    simp only [smul_sub]
    abel
  have herr_bound :
      |⟪(sBar + (1 / lam) • (wTilde - zBar)) -
          (prob.gradF zHat + (1 / lam) • (zHat - zBar)), x - zHat⟫_ℝ| ≤
        (‖sBar - prob.gradF zHat‖ + (1 / lam) * ‖wTilde - zHat‖) * ‖x - zHat‖ := by
    rw [hdiff_vec, inner_add_left, inner_smul_left, conj_trivial]
    calc
      |⟪sBar - prob.gradF zHat, x - zHat⟫_ℝ + (1 / lam) * ⟪wTilde - zHat, x - zHat⟫_ℝ|
        ≤ |⟪sBar - prob.gradF zHat, x - zHat⟫_ℝ| + |(1 / lam) * ⟪wTilde - zHat, x - zHat⟫_ℝ| :=
          abs_add_le _ _
      _ = |⟪sBar - prob.gradF zHat, x - zHat⟫_ℝ| + (1 / lam) * |⟪wTilde - zHat, x - zHat⟫_ℝ| := by
          rw [abs_mul, abs_of_pos (one_div_pos.mpr hlam)]
      _ ≤ ‖sBar - prob.gradF zHat‖ * ‖x - zHat‖ +
            (1 / lam) * (‖wTilde - zHat‖ * ‖x - zHat‖) := by
          gcongr
          · exact abs_real_inner_le_norm _ _
          · exact abs_real_inner_le_norm _ _
      _ = (‖sBar - prob.gradF zHat‖ + (1 / lam) * ‖wTilde - zHat‖) * ‖x - zHat‖ := by ring
  set A := prob.h x - prob.h zHat + ⟪prob.gradF zHat + (1 / lam) • (zHat - zBar), x - zHat⟫_ℝ
  set B := ⟪(sBar + (1 / lam) • (wTilde - zBar)) -
      (prob.gradF zHat + (1 / lam) • (zHat - zBar)), x - zHat⟫_ℝ
  have hdh_eq : dh = |A + B| := by
    simp only [dh, A, B]
    congr 1
    rw [add_assoc, ← inner_add_left, add_sub_cancel]
  have hD_eq : prob.bregmanDiv lam zBar zHat x = A := rfl
  have hA_nonneg : 0 ≤ A := prob.bregmanDiv_nonneg hlam zBar hx
  constructor
  · rw [hdh_eq, hD_eq]
    calc
      |A + B| ≤ |A| + |B| := abs_add_le A B
      _ = A + |B| := by rw [abs_of_nonneg hA_nonneg]
      _ ≤ A + (‖sBar - prob.gradF zHat‖ + (1 / lam) * ‖wTilde - zHat‖) * ‖x - zHat‖ :=
          add_le_add_right herr_bound A
  · rw [hdh_eq, hD_eq]
    have htri : A ≤ |A + B| + |B| := by
      have h1 : A = (A + B) - B := by ring
      calc
        A = |(A + B) - B| := by rw [← h1, abs_of_nonneg hA_nonneg]
        _ ≤ |A + B| + |B| := abs_sub (A + B) B
    linarith

/-- Lower bound / attainment of a global minimum of `h` on `\mathrm{dom}\, h`. -/
theorem h_exists_isMinOn :
    ∃ xMin ∈ prob.domH, ∀ x ∈ prob.domH, prob.h xMin ≤ prob.h x := by
  obtain ⟨xMin, hxMin, hmin⟩ :=
    prob.h_lsc.exists_isMinOn prob.domH_nonempty prob.domH_compact
  exact ⟨xMin, hxMin, fun x hx ↦ hmin hx⟩

/-- Borel measurability of `ω ↦ h(X ω)` whenever `X` is measurable and takes values in
`\mathrm{dom}\, h`. -/
theorem measurable_h_comp {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {X : Ω₀ → EuclideanSpace ℝ (Fin d)} (hX_meas : Measurable X)
    (hX_mem : ∀ ω, X ω ∈ prob.domH) :
    Measurable (fun ω ↦ prob.h (X ω)) := by
  refine measurable_of_Iic fun b ↦ ?_
  obtain ⟨v, hv_closed, hv_eq⟩ :=
    (lowerSemicontinuousOn_iff_preimage_Iic.mp prob.h_lsc) b
  have hpre : (fun ω ↦ prob.h (X ω)) ⁻¹' Set.Iic b = X ⁻¹' (prob.domH ∩ v) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_inter_iff]
    have hmem : X ω ∈ prob.domH ∩ prob.h ⁻¹' Set.Iic b ↔ X ω ∈ prob.domH ∩ v :=
      Set.ext_iff.mp hv_eq (X ω)
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, hX_mem ω, true_and] at hmem
    exact ⟨fun hb ↦ ⟨hX_mem ω, hmem.mp hb⟩, fun hv ↦ hmem.mpr hv.2⟩
  rw [hpre]
  exact (prob.domH_closed.inter hv_closed).measurableSet.preimage hX_meas

/-- Borel measurability of `ω ↦ f(X ω)` whenever `X` is measurable and takes values in
`\mathrm{dom}\, h`. -/
theorem measurable_f_comp {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {X : Ω₀ → EuclideanSpace ℝ (Fin d)} (hX_meas : Measurable X)
    (hX_mem : ∀ ω, X ω ∈ prob.domH) :
    Measurable (fun ω ↦ prob.f (X ω)) := by
  have hmeas_sub : Measurable (prob.domH.domRestrict prob.f) :=
    (continuousOn_iff_continuous_domRestrict.mp prob.f_continuousOn).measurable
  change Measurable ((prob.domH.domRestrict prob.f) ∘ fun ω ↦ (⟨X ω, hX_mem ω⟩ : prob.domH))
  exact hmeas_sub.comp hX_meas.subtype_mk

/-- Borel measurability of `ω ↦ \phi(X ω)` whenever `X` is measurable and takes values in
`\mathrm{dom}\, h`. -/
theorem measurable_compositeObj_comp {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {X : Ω₀ → EuclideanSpace ℝ (Fin d)} (hX_meas : Measurable X)
    (hX_mem : ∀ ω, X ω ∈ prob.domH) :
    Measurable (fun ω ↦ prob.compositeObj (X ω)) := by
  have heq : (fun ω ↦ prob.compositeObj (X ω)) = fun ω ↦ prob.f (X ω) + prob.h (X ω) := by
    ext ω; exact prob.compositeObj_apply (X ω)
  rw [heq]
  exact (prob.measurable_f_comp hX_meas hX_mem).add (prob.measurable_h_comp hX_meas hX_mem)

/-- Gradient `\nabla f(x)` lies in `\partial f(x)` on `\mathrm{dom}\, h` (`(A1)`). -/
theorem gradF_mem_subdifferential {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ prob.domH) :
    prob.gradF x ∈ subdifferential (domExtend prob.domH prob.f) x := by
  rw [mem_subdifferential_domExtend_iff]
  refine ⟨hx, fun y hy ↦ ?_⟩
  obtain ⟨hlo, _⟩ := prob.twoSided_smooth_strongConvex hx hy
  have hnonneg : 0 ≤ prob.μ / 2 * ‖y - x‖ ^ 2 := by
    have := prob.mu_pos; positivity
  linarith

/-- First-order proximal optimality condition `-\nabla f^\lambda(\hat{z}) \in \partial
h(\hat{z})`. -/
theorem neg_grad_smoothProxObj_mem_subdifferential_h {lam : ℝ} (hlam : 0 < lam)
    (zBar : EuclideanSpace ℝ (Fin d)) :
    -(prob.gradF (prob.proxPoint lam zBar) + (1 / lam) • (prob.proxPoint lam zBar - zBar)) ∈
      subdifferential (domExtend prob.domH prob.h) (prob.proxPoint lam zBar) := by
  rw [mem_subdifferential_domExtend_iff]
  refine ⟨prob.proxPoint_mem hlam zBar, fun x hx ↦ ?_⟩
  have hnn := prob.bregmanDiv_nonneg hlam zBar hx
  rw [bregmanDiv_def] at hnn
  rw [inner_neg_left]
  linarith

/-- Quadratic lower bound on the proximal objective gap
`\frac{1 + \lambda \mu}{2\lambda}\|x - \hat{z}\|^2 \le \phi^\lambda(x) - \phi^\lambda(\hat{z})`. -/
theorem proxObj_sub_proxPoint_ge {lam : ℝ} (hlam : 0 < lam)
    (zBar : EuclideanSpace ℝ (Fin d)) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ prob.domH) :
    (1 + lam * prob.μ) / (2 * lam) * ‖x - prob.proxPoint lam zBar‖ ^ 2 ≤
      prob.proxObj lam zBar x - prob.proxObj lam zBar (prob.proxPoint lam zBar) := by
  obtain ⟨hlo, _⟩ := prob.proxObj_sub_proxPoint_twoSided hlam zBar hx
  have hnn := prob.bregmanDiv_nonneg hlam zBar hx
  linarith

end CompositeObjective

end Papers.arxiv_2402_08992
