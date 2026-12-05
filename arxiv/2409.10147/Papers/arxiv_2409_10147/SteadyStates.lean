module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan R. Potts, "Aggregation-diffusion
   in heterogeneous environments", arXiv:2409.10147 (v1), https://arxiv.org/abs/2409.10147v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_10147.Model

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Connected.LocallyConnected

/-!
# Steady-State Profiles and ODE Classification for 1D Aggregation-Diffusion Models

Formalizes the homogeneous and particular steady-state solution profiles and second-order ODE
classification tools for the non-dimensionalised Laplace and fourth-order aggregation-diffusion
equations from Section 3 and Appendix C of
Jonathan R. Potts, "Aggregation-diffusion in heterogeneous environments" (`arXiv:2409.10147v1`).

## Main declarations

- `ode_oscillatory_sol`, `ode_exponential_sol`, `ode_linear_sol`: classification of $C^2$ solutions
  to constant-coefficient second-order homogeneous linear ODEs on connected open subsets of
  $\mathbb{R}$.
- `laplaceParticularSol`, `laplaceHomogeneousSol`, `laplace_steadyState_classification`, and
  `laplace_steadyState_ode_satisfied`: Proposition 1 (`thm:ss1`) steady-state profiles and
  classification for the non-dimensionalised Laplace aggregation-diffusion model (`eq:aggdiffnd`).
- `fourthOrderParticularSol`, `fourthOrderHomogeneousSol`, `fourthOrder_steadyState_classification`,
  and `fourthOrder_steadyState_ode_satisfied`: Proposition 2 (`thm:ss2`) steady-state profiles and
  classification for the non-dimensionalised fourth-order model (`eq:adfond`).
- `singularAntiderivB`, `iteratedDeriv_two_singularAntiderivB`,
  `laplace_steadyState_singular_classification`, and
  `fourthOrder_steadyState_singular_classification`: Appendix C (`sec:AppC`) singular $\gamma = 1$
  steady-state classification.
- `IsLinearDiffAggDiffSol` and `linearDiff_steadyState_log_const`: Section 5 linear-diffusion
  model (`eq:aggdiff_lin`) and steady-state logarithmic balance (`eq:aggdiff_ss_lin2`).

## Source correspondence

- `adh_potts.tex`, Section 3 (`sec:ssem`, lines 204–286):
  Proposition 1 (`thm:ss1`), Equations (`eq:ustarx`)–(`eq:aggdiff_ss`), Proposition 2 (`thm:ss2`),
  Equations (`eq:ustarx4`)–(`eq:adfo_ssz2`).
- Section 5 (`sec:num`, lines 437–452): Equations (`eq:aggdiff_lin`)–(`eq:aggdiff_ss_lin2`).
- Appendix C (`sec:AppC`, lines 669–698): Equations (`eq:aggdiff_ss_app`)–(`eq:adfo2_ssz2_app`).

## Formalization Notes

- In Proposition 2 (`eq:up4`, line 265), the Fourier series is printed with coefficients
  $\alpha_n, \beta_n$ instead of $a_n, b_n$; `fourthOrderParticularSol` uses `a (n + 1)` and
  `b (n + 1)`.
- In Proposition 2 (line 285), $\alpha_0$ is printed as $(c - a_0)/(\gamma - 1)$ instead of
  $(c + a_0)/(1 - \gamma)$; `fourthOrder_steadyState_classification` and
  `fourthOrder_steadyState_ode_satisfied` use $(c + a_0)/(1 - \gamma)$.
- In Appendix C (`eq:aggdiff_ss_app2` and `eq:adfo2_ssz2_app`, lines 679 and 696), integrating $c$
  twice yields $\frac{1}{2} c x^2$ rather than $c x^2$; the singular classification theorems state
  and prove the corrected formulas.
-/

namespace Papers.arxiv_2409_10147

open MeasureTheory Set

public section

/-! ### Constant-Coefficient Second-Order ODE Classification on Connected Open Sets -/

private lemma hasDerivAt_scale (a x : ℝ) :
    HasDerivAt (fun w : ℝ ↦ a * w) a x := by
  have h : HasDerivAt (fun y : ℝ ↦ a * id y) (a * 1) x := (hasDerivAt_id x).const_mul a
  simpa only [id_eq, mul_one] using h

private lemma hasDerivAt_exp_scale (a x : ℝ) :
    HasDerivAt (fun w : ℝ ↦ Real.exp (a * w)) (a * Real.exp (a * x)) x := by
  have h := (Real.hasDerivAt_exp (a * x)).comp x (hasDerivAt_scale a x)
  simpa only [Function.comp_def, mul_comm (Real.exp (a * x)) a] using h

private lemma hasDerivAt_first_of_contDiffOn_two {U : Set ℝ} (hU : IsOpen U) {y : ℝ → ℝ}
    (hy : ContDiffOn ℝ 2 y U) {x : ℝ} (hx : x ∈ U) : HasDerivAt y (deriv y x) x :=
  ((hy.contDiffAt (hU.mem_nhds hx)).differentiableAt (by decide)).hasDerivAt

private lemma hasDerivAt_deriv_of_contDiffOn_two {U : Set ℝ} (hU : IsOpen U) {y : ℝ → ℝ}
    (hy : ContDiffOn ℝ 2 y U) {x : ℝ} (hx : x ∈ U) :
    HasDerivAt (deriv y) (iteratedDeriv 2 y x) x := by
  have hd_on : ContDiffOn ℝ 1 (deriv y) U := hy.deriv_of_isOpen hU (by decide)
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact ((hd_on.contDiffAt (hU.mem_nhds hx)).differentiableAt (by decide)).hasDerivAt

private lemma eq_on_of_isConnected_hasDerivAt_zero {U : Set ℝ} (hU_open : IsOpen U)
    (hU_conn : IsConnected U) {g : ℝ → ℝ} (hg : ∀ x ∈ U, HasDerivAt g 0 x)
    {x₀ x : ℝ} (hx₀ : x₀ ∈ U) (hx : x ∈ U) : g x = g x₀ := by
  refine hU_conn.isPreconnected.ordConnected.convex.is_const_of_fderivWithin_eq_zero
    (fun z hz ↦ (hg z hz).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ ?_) hx hx₀
  rw [(hg z hz).differentiableAt.fderivWithin (hU_open.uniqueDiffWithinAt hz)]
  ext; simp [(hg z hz).deriv]

/-- Classification of oscillatory $C^2$ solutions to $y'' + \omega^2 y = 0$ ($\omega > 0$) on a
connected open subset $U \subseteq \mathbb{R}$. -/
theorem ode_oscillatory_sol {U : Set ℝ} (hU_open : IsOpen U) (hU_conn : IsConnected U)
    {y : ℝ → ℝ} (hy : ContDiffOn ℝ 2 y U) {ω : ℝ} (hω : 0 < ω)
    (hode : ∀ x ∈ U, iteratedDeriv 2 y x + ω ^ 2 * y x = 0) :
    ∃ P Q : ℝ, ∀ x ∈ U, y x = P * Real.sin (ω * x) + Q * Real.cos (ω * x) := by
  let A : ℝ → ℝ := fun z ↦ y z * Real.cos (ω * z) - (deriv y z / ω) * Real.sin (ω * z)
  let B : ℝ → ℝ := fun z ↦ y z * Real.sin (ω * z) + (deriv y z / ω) * Real.cos (ω * z)
  have hcos : ∀ z, HasDerivAt (fun w ↦ Real.cos (ω * w)) (-Real.sin (ω * z) * ω) z :=
    fun z ↦ (Real.hasDerivAt_cos (ω * z)).comp z (hasDerivAt_scale ω z)
  have hsin : ∀ z, HasDerivAt (fun w ↦ Real.sin (ω * w)) (Real.cos (ω * z) * ω) z :=
    fun z ↦ (Real.hasDerivAt_sin (ω * z)).comp z (hasDerivAt_scale ω z)
  have hω_ne : ω ≠ 0 := hω.ne'
  have hA_deriv : ∀ z ∈ U, HasDerivAt A 0 z := by
    intro z hz
    have hsub := ((hasDerivAt_first_of_contDiffOn_two hU_open hy hz).mul (hcos z)).sub
      (((hasDerivAt_deriv_of_contDiffOn_two hU_open hy hz).div_const ω).mul (hsin z))
    have hzero : (deriv y z * Real.cos (ω * z) + y z * (-Real.sin (ω * z) * ω)) -
        ((iteratedDeriv 2 y z / ω) * Real.sin (ω * z) +
          (deriv y z / ω) * (Real.cos (ω * z) * ω)) = 0 := by
      have hodez := hode z hz
      field_simp [hω_ne]
      calc ω * (deriv y z * Real.cos (ω * z) + -(ω * y z * Real.sin (ω * z))) -
            (Real.sin (ω * z) * iteratedDeriv 2 y z + deriv y z * ω * Real.cos (ω * z))
          = -Real.sin (ω * z) * (iteratedDeriv 2 y z + ω ^ 2 * y z) := by ring
        _ = ω * 0 := by rw [hodez]; ring
    rwa [hzero] at hsub
  have hB_deriv : ∀ z ∈ U, HasDerivAt B 0 z := by
    intro z hz
    have hadd := ((hasDerivAt_first_of_contDiffOn_two hU_open hy hz).mul (hsin z)).add
      (((hasDerivAt_deriv_of_contDiffOn_two hU_open hy hz).div_const ω).mul (hcos z))
    have hzero : (deriv y z * Real.sin (ω * z) + y z * (Real.cos (ω * z) * ω)) +
        ((iteratedDeriv 2 y z / ω) * Real.cos (ω * z) +
          (deriv y z / ω) * (-Real.sin (ω * z) * ω)) = 0 := by
      have hodez := hode z hz
      field_simp [hω_ne]
      calc ω * (deriv y z * Real.sin (ω * z) + ω * y z * Real.cos (ω * z)) +
            (Real.cos (ω * z) * iteratedDeriv 2 y z + -(deriv y z * ω * Real.sin (ω * z)))
          = Real.cos (ω * z) * (iteratedDeriv 2 y z + ω ^ 2 * y z) := by ring
        _ = ω * 0 := by rw [hodez]; ring
    rwa [hzero] at hadd
  rcases hU_conn.nonempty with ⟨x₀, hx₀⟩
  refine ⟨B x₀, A x₀, fun x hx ↦ ?_⟩
  rw [← eq_on_of_isConnected_hasDerivAt_zero hU_open hU_conn hB_deriv hx₀ hx,
    ← eq_on_of_isConnected_hasDerivAt_zero hU_open hU_conn hA_deriv hx₀ hx]
  dsimp [A, B]
  have htrig : Real.sin (ω * x) ^ 2 + Real.cos (ω * x) ^ 2 = 1 := Real.sin_sq_add_cos_sq (ω * x)
  calc y x = y x * (Real.sin (ω * x) ^ 2 + Real.cos (ω * x) ^ 2) := by rw [htrig, mul_one]
    _ = (y x * Real.sin (ω * x) + (deriv y x / ω) * Real.cos (ω * x)) * Real.sin (ω * x) +
        (y x * Real.cos (ω * x) - (deriv y x / ω) * Real.sin (ω * x)) * Real.cos (ω * x) := by
        ring

/-- Classification of exponential $C^2$ solutions to $y'' - \lambda^2 y = 0$ ($\lambda > 0$) on a
connected open subset $U \subseteq \mathbb{R}$. -/
theorem ode_exponential_sol {U : Set ℝ} (hU_open : IsOpen U) (hU_conn : IsConnected U)
    {y : ℝ → ℝ} (hy : ContDiffOn ℝ 2 y U) {lam : ℝ} (hlam : 0 < lam)
    (hode : ∀ x ∈ U, iteratedDeriv 2 y x - lam ^ 2 * y x = 0) :
    ∃ P Q : ℝ, ∀ x ∈ U, y x = P * Real.exp (lam * x) + Q * Real.exp (-lam * x) := by
  let A : ℝ → ℝ := fun z ↦ Real.exp (-lam * z) * (deriv y z + lam * y z)
  let B : ℝ → ℝ := fun z ↦ Real.exp (lam * z) * (deriv y z - lam * y z)
  have hA_deriv : ∀ z ∈ U, HasDerivAt A 0 z := by
    intro z hz
    have hmul := (hasDerivAt_exp_scale (-lam) z).mul
      ((hasDerivAt_deriv_of_contDiffOn_two hU_open hy hz).add
        ((hasDerivAt_first_of_contDiffOn_two hU_open hy hz).const_mul lam))
    convert hmul using 1; dsimp [A]
    calc (0 : ℝ) = Real.exp (-lam * z) * (iteratedDeriv 2 y z - lam ^ 2 * y z) := by
          rw [hode z hz, mul_zero]
      _ = -lam * Real.exp (-lam * z) * (deriv y z + lam * y z) +
            Real.exp (-lam * z) * (iteratedDeriv 2 y z + lam * deriv y z) := by ring
  have hB_deriv : ∀ z ∈ U, HasDerivAt B 0 z := by
    intro z hz
    have hmul := (hasDerivAt_exp_scale lam z).mul
      ((hasDerivAt_deriv_of_contDiffOn_two hU_open hy hz).sub
        ((hasDerivAt_first_of_contDiffOn_two hU_open hy hz).const_mul lam))
    convert hmul using 1; dsimp [B]
    calc (0 : ℝ) = Real.exp (lam * z) * (iteratedDeriv 2 y z - lam ^ 2 * y z) := by
          rw [hode z hz, mul_zero]
      _ = lam * Real.exp (lam * z) * (deriv y z - lam * y z) +
            Real.exp (lam * z) * (iteratedDeriv 2 y z - lam * deriv y z) := by ring
  rcases hU_conn.nonempty with ⟨x₀, hx₀⟩
  refine ⟨A x₀ / (2 * lam), -B x₀ / (2 * lam), fun x hx ↦ ?_⟩
  rw [← eq_on_of_isConnected_hasDerivAt_zero hU_open hU_conn hA_deriv hx₀ hx,
    ← eq_on_of_isConnected_hasDerivAt_zero hU_open hU_conn hB_deriv hx₀ hx]
  dsimp [A, B]
  have h2lam : 2 * lam ≠ 0 := by linarith
  have hexp1 : Real.exp (-lam * x) * Real.exp (lam * x) = 1 := by rw [← Real.exp_add]; simp
  have hexp2 : Real.exp (lam * x) * Real.exp (-lam * x) = 1 := by rw [← Real.exp_add]; simp
  calc y x = (2 * lam * y x) / (2 * lam) := by field_simp [h2lam]
    _ = ((Real.exp (-lam * x) * Real.exp (lam * x)) * (deriv y x + lam * y x) -
          (Real.exp (lam * x) * Real.exp (-lam * x)) * (deriv y x - lam * y x)) / (2 * lam) := by
        rw [hexp1, hexp2]; ring
    _ = Real.exp (-lam * x) * (deriv y x + lam * y x) / (2 * lam) * Real.exp (lam * x) +
        -(Real.exp (lam * x) * (deriv y x - lam * y x)) / (2 * lam) * Real.exp (-lam * x) := by
        ring

/-- Classification of affine $C^2$ solutions to $y'' = 0$ on a connected open subset
$U \subseteq \mathbb{R}$. -/
theorem ode_linear_sol {U : Set ℝ} (hU_open : IsOpen U) (hU_conn : IsConnected U)
    {y : ℝ → ℝ} (hy : ContDiffOn ℝ 2 y U)
    (hode : ∀ x ∈ U, iteratedDeriv 2 y x = 0) :
    ∃ P Q : ℝ, ∀ x ∈ U, y x = P + Q * x := by
  rcases hU_conn.nonempty with ⟨x₀, hx₀⟩
  have hderiv_const : ∀ x ∈ U, deriv y x = deriv y x₀ := fun x hx ↦
    eq_on_of_isConnected_hasDerivAt_zero hU_open hU_conn (fun z hz ↦ by
      have hd := hasDerivAt_deriv_of_contDiffOn_two hU_open hy hz
      rwa [hode z hz] at hd) hx₀ hx
  let g : ℝ → ℝ := fun z ↦ y z - deriv y x₀ * z
  have hg_deriv : ∀ z ∈ U, HasDerivAt g 0 z := fun z hz ↦ by
    have hsub := (hasDerivAt_first_of_contDiffOn_two hU_open hy hz).sub
      (hasDerivAt_scale (deriv y x₀) z)
    rwa [sub_eq_zero.mpr (hderiv_const z hz)] at hsub
  refine ⟨g x₀, deriv y x₀, fun x hx ↦ ?_⟩
  have hgx := eq_on_of_isConnected_hasDerivAt_zero hU_open hU_conn hg_deriv hx₀ hx
  dsimp [g] at hgx; linarith

/-! ### Regularity Helpers for Fourier Series and Laplace Convolutions -/

private lemma contDiff_two_of_hasDerivAt {f f' f'' : ℝ → ℝ}
    (hf1 : ∀ x, HasDerivAt f (f' x) x) (hf2 : ∀ x, HasDerivAt f' (f'' x) x)
    (hf'' : Continuous f'') : ContDiff ℝ 2 f := by
  have hd1 : deriv f = f' := funext fun x ↦ (hf1 x).deriv
  have hd2 : deriv f' = f'' := funext fun x ↦ (hf2 x).deriv
  have hc1 : ContDiff ℝ 1 f' :=
    contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hf2 x).differentiableAt, by rw [hd2]; exact hf''⟩
  have hsucc : ContDiff ℝ (1 + 1 : WithTop ℕ∞) f :=
    contDiff_succ_iff_deriv.mpr
      ⟨fun x ↦ (hf1 x).differentiableAt, (fun h ↦ by cases h), by rw [hd1]; exact hc1⟩
  exact hsucc

private noncomputable def fourierSeries (c₀ : ℝ) (α β : ℕ → ℝ) (x : ℝ) : ℝ :=
  c₀ + ∑' n : ℕ,
    (α n * Real.cos ((n + 1 : ℝ) * Real.pi * x) +
     β n * Real.sin ((n + 1 : ℝ) * Real.pi * x))

private lemma one_le_freq (n : ℕ) : (1 : ℝ) ≤ ((n : ℝ) + 1) * Real.pi := by
  have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hpi : (1 : ℝ) ≤ Real.pi := le_trans (by norm_num) Real.two_le_pi
  nlinarith

private lemma hasDerivAt_mode (c s ω y : ℝ) :
    HasDerivAt (fun z ↦ c * Real.cos (ω * z) + s * Real.sin (ω * z))
      (ω * (-c * Real.sin (ω * y) + s * Real.cos (ω * y))) y := by
  have hc := ((Real.hasDerivAt_cos (ω * y)).comp y (hasDerivAt_scale ω y)).const_mul c
  have hs := ((Real.hasDerivAt_sin (ω * y)).comp y (hasDerivAt_scale ω y)).const_mul s
  have hsum : HasDerivAt (fun z ↦ c * Real.cos (ω * z) + s * Real.sin (ω * z))
      (c * (-Real.sin (ω * y) * ω) + s * (Real.cos (ω * y) * ω)) y := hc.add hs
  convert hsum using 1; ring

private lemma hasDerivAt_mode_deriv (c s ω y : ℝ) :
    HasDerivAt (fun z ↦ ω * (-c * Real.sin (ω * z) + s * Real.cos (ω * z)))
      (-ω ^ 2 * (c * Real.cos (ω * y) + s * Real.sin (ω * y))) y := by
  have hs := ((Real.hasDerivAt_sin (ω * y)).comp y (hasDerivAt_scale ω y)).const_mul (-c)
  have hc := ((Real.hasDerivAt_cos (ω * y)).comp y (hasDerivAt_scale ω y)).const_mul s
  have hprod : HasDerivAt (fun z ↦ ω * (-c * Real.sin (ω * z) + s * Real.cos (ω * z)))
      (ω * (-c * (Real.cos (ω * y) * ω) + s * (-Real.sin (ω * y) * ω))) y :=
    (hs.add hc).const_mul ω
  convert hprod using 1; ring

private lemma abs_trig_comb_le (a b θ : ℝ) :
    |a * Real.cos θ + b * Real.sin θ| ≤ |a| + |b| := by
  calc |a * Real.cos θ + b * Real.sin θ|
      ≤ |a * Real.cos θ| + |b * Real.sin θ| := abs_add_le _ _
    _ = |a| * |Real.cos θ| + |b| * |Real.sin θ| := by rw [abs_mul, abs_mul]
    _ ≤ |a| * 1 + |b| * 1 := by gcongr; exacts [Real.abs_cos_le_one _, Real.abs_sin_le_one _]
    _ = |a| + |b| := by ring

private lemma norm_mode_deriv_le (c s ω y : ℝ) (hω : 0 ≤ ω) :
    ‖ω * (-c * Real.sin (ω * y) + s * Real.cos (ω * y))‖ ≤ ω * (|c| + |s|) := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hω]
  refine mul_le_mul_of_nonneg_left ?_ hω
  simpa [add_comm, abs_neg] using abs_trig_comb_le s (-c) (ω * y)

private lemma norm_mode_second_le (c s ω y : ℝ) :
    ‖-ω ^ 2 * (c * Real.cos (ω * y) + s * Real.sin (ω * y))‖ ≤ ω ^ 2 * (|c| + |s|) := by
  rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_sq]
  exact mul_le_mul_of_nonneg_left (abs_trig_comb_le c s (ω * y)) (sq_nonneg _)

private lemma hasDerivAt_fourierSeries {c₀ : ℝ} {α β : ℕ → ℝ}
    (hsum : Summable (fun n : ℕ ↦ ((n + 1 : ℝ) * Real.pi) ^ 2 * (|α n| + |β n|))) :
    (∀ y, HasDerivAt (fourierSeries c₀ α β)
      (∑' n : ℕ, ((n + 1 : ℝ) * Real.pi) *
        (-α n * Real.sin ((n + 1 : ℝ) * Real.pi * y) +
         β n * Real.cos ((n + 1 : ℝ) * Real.pi * y))) y) ∧
    (∀ y, HasDerivAt
      (fun z ↦ ∑' n : ℕ, ((n + 1 : ℝ) * Real.pi) *
        (-α n * Real.sin ((n + 1 : ℝ) * Real.pi * z) +
         β n * Real.cos ((n + 1 : ℝ) * Real.pi * z)))
      (∑' n : ℕ, -((n + 1 : ℝ) * Real.pi) ^ 2 *
        (α n * Real.cos ((n + 1 : ℝ) * Real.pi * y) +
         β n * Real.sin ((n + 1 : ℝ) * Real.pi * y))) y) := by
  have hu₁ : Summable (fun n : ℕ ↦ ((n + 1 : ℝ) * Real.pi) * (|α n| + |β n|)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hsum
    have h1 := one_le_freq n
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have hg0 : Summable (fun n : ℕ ↦
      α n * Real.cos ((n + 1 : ℝ) * Real.pi * 0) +
      β n * Real.sin ((n + 1 : ℝ) * Real.pi * 0)) := by
    refine Summable.of_norm_bounded hu₁ fun n ↦ ?_
    have h1 := one_le_freq n
    rw [Real.norm_eq_abs]
    exact le_trans (abs_trig_comb_le _ _ _) (le_mul_of_one_le_left (by positivity) h1)
  have hg'0 : Summable (fun n : ℕ ↦ ((n + 1 : ℝ) * Real.pi) *
      (-α n * Real.sin ((n + 1 : ℝ) * Real.pi * 0) +
       β n * Real.cos ((n + 1 : ℝ) * Real.pi * 0))) := by
    refine Summable.of_norm_bounded hu₁ fun n ↦ ?_
    have h1 := one_le_freq n
    exact norm_mode_deriv_le (α n) (β n) ((n + 1 : ℝ) * Real.pi) 0 (by linarith)
  refine ⟨fun y ↦ (hasDerivAt_tsum hu₁
    (fun n z ↦ hasDerivAt_mode (α n) (β n) ((n + 1 : ℝ) * Real.pi) z)
    (fun n z ↦ norm_mode_deriv_le (α n) (β n) ((n + 1 : ℝ) * Real.pi) z
      (by linarith [one_le_freq n])) hg0 y).const_add c₀,
    fun y ↦ hasDerivAt_tsum hsum
      (fun n z ↦ hasDerivAt_mode_deriv (α n) (β n) ((n + 1 : ℝ) * Real.pi) z)
      (fun n z ↦ norm_mode_second_le (α n) (β n) ((n + 1 : ℝ) * Real.pi) z) hg'0 y⟩

private lemma contDiff_two_fourierSeries (c₀ : ℝ) {α β : ℕ → ℝ}
    (hsum : Summable (fun n : ℕ ↦ ((n + 1 : ℝ) * Real.pi) ^ 2 * (|α n| + |β n|))) :
    ContDiff ℝ 2 (fourierSeries c₀ α β) := by
  obtain ⟨hd1, hd2⟩ := hasDerivAt_fourierSeries (c₀ := c₀) hsum
  exact contDiff_two_of_hasDerivAt hd1 hd2 (continuous_tsum (fun _ ↦ by fun_prop) hsum
    (fun n y ↦ norm_mode_second_le (α n) (β n) ((n + 1 : ℝ) * Real.pi) y))

private lemma iteratedDeriv_two_fourierSeries (c₀ : ℝ) {α β : ℕ → ℝ}
    (hsum : Summable (fun n : ℕ ↦ ((n + 1 : ℝ) * Real.pi) ^ 2 * (|α n| + |β n|))) (x : ℝ) :
    iteratedDeriv 2 (fourierSeries c₀ α β) x =
      ∑' n : ℕ, -((n + 1 : ℝ) * Real.pi) ^ 2 *
        (α n * Real.cos ((n + 1 : ℝ) * Real.pi * x) +
         β n * Real.sin ((n + 1 : ℝ) * Real.pi * x)) := by
  obtain ⟨hd1, hd2⟩ := hasDerivAt_fourierSeries (c₀ := c₀) hsum
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (fourierSeries c₀ α β) = _ from funext fun y ↦ (hd1 y).deriv]
  exact (hd2 x).deriv

private lemma summable_fourier_modes {α β : ℕ → ℝ}
    (hsum : Summable (fun n : ℕ ↦ ((n + 1 : ℝ) * Real.pi) ^ 2 * (|α n| + |β n|))) (x : ℝ) :
    Summable (fun n : ℕ ↦
      α n * Real.cos ((n + 1 : ℝ) * Real.pi * x) +
      β n * Real.sin ((n + 1 : ℝ) * Real.pi * x)) := by
  refine Summable.of_norm_bounded hsum fun n ↦ ?_
  have h1 := one_le_freq n
  rw [Real.norm_eq_abs]
  exact le_trans (abs_trig_comb_le _ _ _)
    (le_mul_of_one_le_left (by positivity) (by nlinarith))

private lemma linear_comb_iteratedDeriv_two_fourierSeries (p q c₀ : ℝ) {α β : ℕ → ℝ}
    (hsum : Summable (fun n : ℕ ↦ ((n + 1 : ℝ) * Real.pi) ^ 2 * (|α n| + |β n|))) (x : ℝ) :
    p * iteratedDeriv 2 (fourierSeries c₀ α β) x + q * fourierSeries c₀ α β x =
      q * c₀ + ∑' n : ℕ, (-p * ((n + 1 : ℝ) * Real.pi) ^ 2 + q) *
        (α n * Real.cos ((n + 1 : ℝ) * Real.pi * x) +
         β n * Real.sin ((n + 1 : ℝ) * Real.pi * x)) := by
  rw [iteratedDeriv_two_fourierSeries c₀ hsum x, fourierSeries]
  have hs1 := Summable.mul_left p (Summable.of_norm_bounded hsum fun n ↦
    norm_mode_second_le (α n) (β n) ((n + 1 : ℝ) * Real.pi) x)
  have hs2 := Summable.mul_left q (summable_fourier_modes hsum x)
  rw [mul_add, ← tsum_mul_left, ← tsum_mul_left, ← add_assoc, add_comm _ (q * c₀), add_assoc,
    ← Summable.tsum_add hs1 hs2]
  congr 1; exact tsum_congr fun _ ↦ by ring

private lemma bounded_of_eventually_bounded {w : ℕ → ℝ}
    (hev : ∃ N : ℕ, ∃ B : ℝ, ∀ n ≥ N, |w n| ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, |w n| ≤ C := by
  rcases hev with ⟨N, B, hB⟩
  refine ⟨max 0 (max B (∑ k ∈ Finset.range N, |w k|)), le_max_left _ _, fun n ↦ ?_⟩
  by_cases hn : N ≤ n
  · exact le_trans (hB n hn) (le_trans (le_max_left _ _) (le_max_right _ _))
  · push Not at hn
    exact le_trans (Finset.single_le_sum (f := fun k ↦ |w k|) (fun k _ ↦ abs_nonneg _)
      (Finset.mem_range.mpr hn)) (le_trans (le_max_right _ _) (le_max_right _ _))

private lemma summable_weighted_fourier {w a b : ℕ → ℝ}
    (hw : ∃ N : ℕ, ∃ B : ℝ, ∀ n ≥ N, |w n| ≤ B)
    (hsum : Summable (fun n : ℕ ↦ ((n + 1 : ℝ) * Real.pi) ^ 2 * (|a (n + 1)| + |b (n + 1)|))) :
    Summable (fun n : ℕ ↦
      ((n + 1 : ℝ) * Real.pi) ^ 2 * (|w n * a (n + 1)| + |w n * b (n + 1)|)) := by
  rcases bounded_of_eventually_bounded hw with ⟨C, _, hC⟩
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    (Summable.mul_left C hsum)
  have h1 : |w n * a (n + 1)| + |w n * b (n + 1)| ≤ C * (|a (n + 1)| + |b (n + 1)|) := by
    rw [abs_mul, abs_mul, ← mul_add]; exact mul_le_mul_of_nonneg_right (hC n) (by positivity)
  calc ((n + 1 : ℝ) * Real.pi) ^ 2 * (|w n * a (n + 1)| + |w n * b (n + 1)|)
      ≤ ((n + 1 : ℝ) * Real.pi) ^ 2 * (C * (|a (n + 1)| + |b (n + 1)|)) :=
        mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    _ = C * (((n + 1 : ℝ) * Real.pi) ^ 2 * (|a (n + 1)| + |b (n + 1)|)) := by ring

private noncomputable def laplaceLeftInt (m : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in Iic x, Real.exp (m * y) * u y

private noncomputable def laplaceRightInt (m : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in Ioi x, Real.exp (-m * y) * u y

private lemma integrableOn_laplaceLeft {m : ℝ} (hm : 0 < m) {u : ℝ → ℝ} (hu : Integrable u)
    (b : ℝ) : IntegrableOn (fun y ↦ Real.exp (m * y) * u y) (Iic b) := by
  refine ((hu.norm.const_mul (Real.exp (m * b))).integrableOn).mono'
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
      hu.aestronglyMeasurable.restrict) ?_
  filter_upwards [ae_restrict_mem measurableSet_Iic] with y hy
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy hm.le)) (abs_nonneg _)

private lemma integrableOn_laplaceRight {m : ℝ} (hm : 0 < m) {u : ℝ → ℝ} (hu : Integrable u)
    (a : ℝ) : IntegrableOn (fun y ↦ Real.exp (-m * y) * u y) (Ioi a) := by
  refine ((hu.norm.const_mul (Real.exp (-m * a))).integrableOn).mono'
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
      hu.aestronglyMeasurable.restrict) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (by nlinarith [le_of_lt hy])) (abs_nonneg _)

private lemma hasDerivAt_laplaceLeftInt {m : ℝ} (hm : 0 < m) {u : ℝ → ℝ}
    (hu_cont : Continuous u) (hu_int : Integrable u) (x : ℝ) :
    HasDerivAt (laplaceLeftInt m u) (Real.exp (m * x) * u x) x := by
  have hg : Continuous (fun y ↦ Real.exp (m * y) * u y) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hu_cont
  have hd := (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 x)
    (hg.stronglyMeasurableAtFilter volume (nhds x))
    hg.continuousAt).const_add (laplaceLeftInt m u 0)
  have heq : (fun z ↦ laplaceLeftInt m u 0 + ∫ y in (0 : ℝ)..z, Real.exp (m * y) * u y) =
      laplaceLeftInt m u := by
    ext z; by_cases hz : 0 ≤ z
    · rw [laplaceLeftInt, laplaceLeftInt, (Iic_union_Ioc_eq_Iic hz).symm,
        setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
          (integrableOn_laplaceLeft hm hu_int 0)
          ((integrableOn_laplaceLeft hm hu_int z).mono_set Ioc_subset_Iic_self),
        intervalIntegral.integral_of_le hz]
    · push Not at hz
      have h0 : laplaceLeftInt m u 0 =
          laplaceLeftInt m u z + ∫ y in z..(0 : ℝ), Real.exp (m * y) * u y := by
        rw [laplaceLeftInt, laplaceLeftInt, (Iic_union_Ioc_eq_Iic hz.le).symm,
          setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
            (integrableOn_laplaceLeft hm hu_int z)
            ((integrableOn_laplaceLeft hm hu_int 0).mono_set Ioc_subset_Iic_self),
          intervalIntegral.integral_of_le hz.le]
      rw [h0, intervalIntegral.integral_symm 0 z]; ring
  rwa [heq] at hd

private lemma hasDerivAt_laplaceRightInt {m : ℝ} (hm : 0 < m) {u : ℝ → ℝ}
    (hu_cont : Continuous u) (hu_int : Integrable u) (x : ℝ) :
    HasDerivAt (laplaceRightInt m u) (-Real.exp (-m * x) * u x) x := by
  have hg : Continuous (fun y ↦ Real.exp (-m * y) * u y) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hu_cont
  have hd := (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 x)
    (hg.stronglyMeasurableAtFilter volume (nhds x))
    hg.continuousAt).const_sub (laplaceRightInt m u 0)
  have heq : (fun z ↦ laplaceRightInt m u 0 - ∫ y in (0 : ℝ)..z, Real.exp (-m * y) * u y) =
      laplaceRightInt m u := by
    ext z; by_cases hz : 0 ≤ z
    · have h0 : laplaceRightInt m u 0 =
          (∫ y in (0 : ℝ)..z, Real.exp (-m * y) * u y) + laplaceRightInt m u z := by
        rw [laplaceRightInt, laplaceRightInt, (Ioc_union_Ioi_eq_Ioi hz).symm,
          setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
            ((integrableOn_laplaceRight hm hu_int 0).mono_set Ioc_subset_Ioi_self)
            (integrableOn_laplaceRight hm hu_int z), intervalIntegral.integral_of_le hz]
      linarith
    · push Not at hz
      rw [laplaceRightInt, laplaceRightInt, (Ioc_union_Ioi_eq_Ioi hz.le).symm,
        setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
          ((integrableOn_laplaceRight hm hu_int z).mono_set Ioc_subset_Ioi_self)
          (integrableOn_laplaceRight hm hu_int 0),
        ← intervalIntegral.integral_of_le hz.le, intervalIntegral.integral_symm 0 z]; ring
  rw [heq] at hd; convert hd using 1; ring

private lemma nonlocalConv_laplace_eq_split {m : ℝ} (hm : 0 < m) {u : ℝ → ℝ}
    (hu_int : Integrable u) (x : ℝ) :
    nonlocalConv (laplaceKernel m) u x =
      (m / 2) * Real.exp (-m * x) * laplaceLeftInt m u x +
      (m / 2) * Real.exp (m * x) * laplaceRightInt m u x := by
  rw [nonlocalConv_eq_integral]
  have hint : Integrable (fun y ↦ laplaceKernel m (x - y) * u y) := by
    refine (hu_int.norm.const_mul (m / 2)).mono' ?_ ?_
    · have hfn : (fun y ↦ laplaceKernel m (x - y) * u y) =
          fun y ↦ TauCeti.Probability.laplacePDFReal 0 m⁻¹ (x - y) * u y :=
        funext fun y ↦ by rw [laplaceKernel_def]
      rw [hfn]
      exact ((TauCeti.Probability.measurable_laplacePDFReal 0 m⁻¹).comp
        (measurable_const.sub measurable_id)).aestronglyMeasurable.mul hu_int.aestronglyMeasurable
    · filter_upwards with y
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (laplaceKernel_nonneg m _),
        laplaceKernel_eq_of_pos hm, Real.norm_eq_abs, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _)
        (Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg (x - y)]))) (by linarith)
  rw [← integral_add_compl measurableSet_Iic hint, show (Iic x)ᶜ = Ioi x from compl_Iic]
  congr 1
  · rw [laplaceLeftInt, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Iic fun y hy ↦ ?_
    rw [laplaceKernel_eq_of_pos hm, abs_of_nonneg (sub_nonneg.mpr hy),
      show Real.exp (-m * (x - y)) = Real.exp (-m * x) * Real.exp (m * y) by
        rw [← Real.exp_add]; ring_nf]; ring
  · rw [laplaceRightInt, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    rw [laplaceKernel_eq_of_pos hm, abs_of_neg (sub_neg.mpr hy), neg_sub,
      show Real.exp (-m * (y - x)) = Real.exp (m * x) * Real.exp (-m * y) by
        rw [← Real.exp_add]; ring_nf]; ring

private lemma contDiff_two_laplaceConv {m : ℝ} (hm : 0 < m) {u : ℝ → ℝ}
    (hu_cont : Continuous u) (hu_int : Integrable u) :
    ContDiff ℝ 2 (nonlocalConv (laplaceKernel m) u) := by
  let F : ℝ → ℝ := fun z ↦ (m / 2) * Real.exp (-m * z) * laplaceLeftInt m u z +
    (m / 2) * Real.exp (m * z) * laplaceRightInt m u z
  let F' : ℝ → ℝ := fun z ↦ -(m ^ 2 / 2) * Real.exp (-m * z) * laplaceLeftInt m u z +
    (m ^ 2 / 2) * Real.exp (m * z) * laplaceRightInt m u z
  have hd1 : ∀ z, HasDerivAt F (F' z) z := fun z ↦ by
    have hc1 : Real.exp (-m * z) * Real.exp (m * z) = 1 := by rw [← Real.exp_add]; simp
    have hc2 : Real.exp (m * z) * Real.exp (-m * z) = 1 := by rw [← Real.exp_add]; simp
    convert (((hasDerivAt_exp_scale (-m) z).const_mul (m / 2)).mul
        (hasDerivAt_laplaceLeftInt hm hu_cont hu_int z)).add
      (((hasDerivAt_exp_scale m z).const_mul (m / 2)).mul
        (hasDerivAt_laplaceRightInt hm hu_cont hu_int z)) using 1
    dsimp [F']; linear_combination (m / 2) * u z * hc1 - (m / 2) * u z * hc2
  have hd2 : ∀ x, HasDerivAt F' (m ^ 2 * F x - m ^ 2 * u x) x := fun x ↦ by
    have hc1 : Real.exp (-m * x) * Real.exp (m * x) = 1 := by rw [← Real.exp_add]; simp
    have hc2 : Real.exp (m * x) * Real.exp (-m * x) = 1 := by rw [← Real.exp_add]; simp
    convert (((hasDerivAt_exp_scale (-m) x).const_mul (-(m ^ 2 / 2))).mul
        (hasDerivAt_laplaceLeftInt hm hu_cont hu_int x)).add
      (((hasDerivAt_exp_scale m x).const_mul (m ^ 2 / 2)).mul
        (hasDerivAt_laplaceRightInt hm hu_cont hu_int x)) using 1
    dsimp [F]; linear_combination (m ^ 2 / 2) * u x * hc1 + (m ^ 2 / 2) * u x * hc2
  rw [show nonlocalConv (laplaceKernel m) u = F from
    funext fun z ↦ nonlocalConv_laplace_eq_split hm hu_int z]
  exact contDiff_two_of_hasDerivAt hd1 hd2 ((continuous_const.mul
    (Differentiable.continuous fun x ↦ (hd1 x).differentiableAt)).sub
    (continuous_const.mul hu_cont))

/-! ### Bounded-Support Flux Vanishing and Potential Constancy on Support Components -/

private lemma flux_const_eq_zero_of_isBounded_support {u g : ℝ → ℝ}
    (hss : ∃ C : ℝ, ∀ x : ℝ, u x * deriv g x = C)
    (hbdd : Bornology.IsBounded (Function.support u)) :
    ∀ x : ℝ, u x * deriv g x = 0 := by
  rcases hss with ⟨C, hC⟩; rcases hbdd.subset_closedBall (0 : ℝ) with ⟨R, hR⟩
  have hu0 : u (|R| + 1) = 0 := Function.notMem_support.mp fun hmem ↦ by
    have hdist : dist (|R| + 1) 0 ≤ R := Metric.mem_closedBall.mp (hR hmem)
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hdist; linarith [le_abs_self R]
  have hC0 : C = 0 := by have h := hC (|R| + 1); rw [hu0, zero_mul] at h; exact h.symm
  intro x; rw [hC x, hC0]

private lemma const_on_connectedComponentIn_support {u g : ℝ → ℝ}
    (hu_cont : Continuous u) {x₀ : ℝ} (hx₀ : u x₀ ≠ 0)
    (hg_diff : DifferentiableOn ℝ g (connectedComponentIn {x | u x ≠ 0} x₀))
    (hflux : ∀ x : ℝ, u x * deriv g x = 0) :
    ∀ x ∈ connectedComponentIn {x | u x ≠ 0} x₀, g x = g x₀ := by
  have hU_open : IsOpen (connectedComponentIn {x | u x ≠ 0} x₀) :=
    (isOpen_ne.preimage hu_cont).connectedComponentIn
  intro x hx
  refine eq_on_of_isConnected_hasDerivAt_zero hU_open
    (isConnected_connectedComponentIn_iff.mpr hx₀) (fun z hz ↦ ?_)
    (mem_connectedComponentIn hx₀) hx
  rw [← (mul_eq_zero.mp (hflux z)).resolve_left (connectedComponentIn_subset {x | u x ≠ 0} x₀ hz)]
  exact (hg_diff.differentiableAt (hU_open.mem_nhds hz)).hasDerivAt

private lemma eq_const_on_connectedComponentIn_imp_iteratedDeriv_two_eq_zero {u g : ℝ → ℝ}
    (hu_cont : Continuous u) {x₀ c : ℝ}
    (hgU : ∀ x ∈ connectedComponentIn {x | u x ≠ 0} x₀, g x = c) {x : ℝ}
    (hx : x ∈ connectedComponentIn {x | u x ≠ 0} x₀) : iteratedDeriv 2 g x = 0 := by
  rw [(Filter.eventuallyEq_of_mem ((isOpen_ne.preimage hu_cont).connectedComponentIn.mem_nhds hx)
    hgU).iteratedDeriv_eq 2]; simp [iteratedDeriv_succ]

/-! ### Proposition 1: Steady-State Classification for the Laplace Model (`thm:ss1`) -/

/-- Particular steady-state profile $u_P(x)$ from Equation (`eq:up`) for the non-dimensionalised
Laplace aggregation-diffusion model. -/
noncomputable def laplaceParticularSol (m γ α₀ : ℝ) (a b : ℕ → ℝ) (x : ℝ) : ℝ :=
  α₀ + ∑' n : ℕ,
    (((n + 1 : ℝ) ^ 2 * Real.pi ^ 2 + m ^ 2) /
      ((n + 1 : ℝ) ^ 2 * Real.pi ^ 2 + m ^ 2 * (1 - γ))) *
    (a (n + 1) * Real.cos ((n + 1 : ℝ) * Real.pi * x) +
     b (n + 1) * Real.sin ((n + 1 : ℝ) * Real.pi * x))

theorem laplaceParticularSol_def (m γ α₀ : ℝ) (a b : ℕ → ℝ) (x : ℝ) :
    laplaceParticularSol m γ α₀ a b x =
      α₀ + ∑' n : ℕ,
        (((n + 1 : ℝ) ^ 2 * Real.pi ^ 2 + m ^ 2) /
          ((n + 1 : ℝ) ^ 2 * Real.pi ^ 2 + m ^ 2 * (1 - γ))) *
        (a (n + 1) * Real.cos ((n + 1 : ℝ) * Real.pi * x) +
         b (n + 1) * Real.sin ((n + 1 : ℝ) * Real.pi * x)) := by
  unfold laplaceParticularSol; rfl

/-- Homogeneous aggregation profile $u_I(x)$ from Equations (`eq:ui`) for the non-dimensionalised
Laplace aggregation-diffusion model. -/
noncomputable def laplaceHomogeneousSol (m γ P Q x : ℝ) : ℝ :=
  if 1 < γ then
    P * Real.sin (x * Real.sqrt (m ^ 2 * (γ - 1))) +
      Q * Real.cos (x * Real.sqrt (m ^ 2 * (γ - 1)))
  else
    P * Real.exp (x * Real.sqrt (m ^ 2 * (1 - γ))) +
      Q * Real.exp (-x * Real.sqrt (m ^ 2 * (1 - γ)))

theorem laplaceHomogeneousSol_def (m γ P Q x : ℝ) :
    laplaceHomogeneousSol m γ P Q x =
      if 1 < γ then
        P * Real.sin (x * Real.sqrt (m ^ 2 * (γ - 1))) +
          Q * Real.cos (x * Real.sqrt (m ^ 2 * (γ - 1)))
      else
        P * Real.exp (x * Real.sqrt (m ^ 2 * (1 - γ))) +
          Q * Real.exp (-x * Real.sqrt (m ^ 2 * (1 - γ))) := by
  unfold laplaceHomogeneousSol; rfl

@[simp]
theorem laplaceHomogeneousSol_of_one_lt {m γ : ℝ} (hγ : 1 < γ) (P Q x : ℝ) :
    laplaceHomogeneousSol m γ P Q x =
      P * Real.sin (x * Real.sqrt (m ^ 2 * (γ - 1))) +
        Q * Real.cos (x * Real.sqrt (m ^ 2 * (γ - 1))) := by
  rw [laplaceHomogeneousSol_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h hγ)]

@[simp]
theorem laplaceHomogeneousSol_of_lt_one {m γ : ℝ} (hγ : γ < 1) (P Q x : ℝ) :
    laplaceHomogeneousSol m γ P Q x =
      P * Real.exp (x * Real.sqrt (m ^ 2 * (1 - γ))) +
        Q * Real.exp (-x * Real.sqrt (m ^ 2 * (1 - γ))) := by
  rw [laplaceHomogeneousSol_def, ite_eq_right_iff.mpr fun h ↦ False.elim (not_lt.mpr hγ.le h)]

private lemma laplaceParticularWeight_eventually_bounded (m γ : ℝ) :
    ∃ N : ℕ, ∃ B : ℝ, ∀ n ≥ N,
      |((n + 1 : ℝ) ^ 2 * Real.pi ^ 2 + m ^ 2) /
        ((n + 1 : ℝ) ^ 2 * Real.pi ^ 2 + m ^ 2 * (1 - γ))| ≤ B := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 + |m ^ 2 * (1 - γ)|)
  refine ⟨N, 1 + |m ^ 2 * γ|, fun n hn ↦ ?_⟩
  have hn_cast : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hpi : (1 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
  have hk_ge : ((n : ℝ) + 1) ≤ (n + 1 : ℝ) ^ 2 * Real.pi ^ 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hden_ge : (1 : ℝ) ≤ (n + 1 : ℝ) ^ 2 * Real.pi ^ 2 + m ^ 2 * (1 - γ) := by
    linarith [neg_le_abs (m ^ 2 * (1 - γ))]
  have hden_pos : 0 < (n + 1 : ℝ) ^ 2 * Real.pi ^ 2 + m ^ 2 * (1 - γ) := by linarith
  have hsplit : ((n + 1 : ℝ) ^ 2 * Real.pi ^ 2 + m ^ 2) /
      ((n + 1 : ℝ) ^ 2 * Real.pi ^ 2 + m ^ 2 * (1 - γ)) =
      1 + (m ^ 2 * γ) / ((n + 1 : ℝ) ^ 2 * Real.pi ^ 2 + m ^ 2 * (1 - γ)) := by
    field_simp [hden_pos.ne']; ring
  rw [hsplit]
  calc |1 + (m ^ 2 * γ) / ((n + 1 : ℝ) ^ 2 * Real.pi ^ 2 + m ^ 2 * (1 - γ))|
      ≤ |1| + |(m ^ 2 * γ) / ((n + 1 : ℝ) ^ 2 * Real.pi ^ 2 + m ^ 2 * (1 - γ))| := abs_add_le _ _
    _ = 1 + |m ^ 2 * γ| / ((n + 1 : ℝ) ^ 2 * Real.pi ^ 2 + m ^ 2 * (1 - γ)) := by
        rw [abs_one, abs_div, abs_of_pos hden_pos]
    _ ≤ 1 + |m ^ 2 * γ| := by gcongr; exact div_le_self (abs_nonneg _) hden_ge

private lemma laplaceParticularSol_eq_fourierSeries (m γ α₀ : ℝ) (a b : ℕ → ℝ) :
    laplaceParticularSol m γ α₀ a b =
      fourierSeries α₀
        (fun n ↦ (((n + 1 : ℝ) ^ 2 * Real.pi ^ 2 + m ^ 2) /
          ((n + 1 : ℝ) ^ 2 * Real.pi ^ 2 + m ^ 2 * (1 - γ))) * a (n + 1))
        (fun n ↦ (((n + 1 : ℝ) ^ 2 * Real.pi ^ 2 + m ^ 2) /
          ((n + 1 : ℝ) ^ 2 * Real.pi ^ 2 + m ^ 2 * (1 - γ))) * b (n + 1)) := by
  ext x; rw [laplaceParticularSol_def, fourierSeries]; congr 1
  exact tsum_congr fun _ ↦ by ring

private lemma laplaceParticularSol_ode_identity {m γ α₀ a₀ : ℝ} {a b : ℕ → ℝ}
    (hsum : Summable (fun n : ℕ ↦ ((n + 1 : ℝ) * Real.pi) ^ 2 * (|a (n + 1)| + |b (n + 1)|)))
    (hnonres : ∀ n : ℕ, (n + 1 : ℝ) ^ 2 * Real.pi ^ 2 + m ^ 2 * (1 - γ) ≠ 0) (x : ℝ) :
    iteratedDeriv 2 (laplaceParticularSol m γ α₀ a b) x -
        m ^ 2 * (1 - γ) * laplaceParticularSol m γ α₀ a b x =
      iteratedDeriv 2 (fourierLandscape a₀ a b) x -
        m ^ 2 * (1 - γ) * α₀ - m ^ 2 * (fourierLandscape a₀ a b x - a₀) := by
  have hw_sum := summable_weighted_fourier (laplaceParticularWeight_eventually_bounded m γ) hsum
  have hA_eq : fourierLandscape a₀ a b =
      fourierSeries a₀ (fun n ↦ a (n + 1)) (fun n ↦ b (n + 1)) := by
    ext z; rw [fourierLandscape_def, fourierSeries]
  have hL := linear_comb_iteratedDeriv_two_fourierSeries 1 (-m ^ 2 * (1 - γ)) α₀ hw_sum x
  have hR := linear_comb_iteratedDeriv_two_fourierSeries 1 (-m ^ 2) a₀ hsum x
  rw [laplaceParticularSol_eq_fourierSeries, hA_eq]
  have htsum_eq :
      (∑' n : ℕ, (-1 * ((n + 1 : ℝ) * Real.pi) ^ 2 + -m ^ 2 * (1 - γ)) *
        ((((n + 1 : ℝ) ^ 2 * Real.pi ^ 2 + m ^ 2) /
            ((n + 1 : ℝ) ^ 2 * Real.pi ^ 2 + m ^ 2 * (1 - γ))) * a (n + 1) *
          Real.cos ((n + 1 : ℝ) * Real.pi * x) +
         (((n + 1 : ℝ) ^ 2 * Real.pi ^ 2 + m ^ 2) /
            ((n + 1 : ℝ) ^ 2 * Real.pi ^ 2 + m ^ 2 * (1 - γ))) * b (n + 1) *
          Real.sin ((n + 1 : ℝ) * Real.pi * x))) =
      ∑' n : ℕ, (-1 * ((n + 1 : ℝ) * Real.pi) ^ 2 + -m ^ 2) *
        (a (n + 1) * Real.cos ((n + 1 : ℝ) * Real.pi * x) +
         b (n + 1) * Real.sin ((n + 1 : ℝ) * Real.pi * x)) := by
    refine tsum_congr fun n ↦ ?_
    have hn_ne := hnonres n; field_simp [hn_ne]; ring
  linarith

/-! ### Proposition 2: Steady-State Classification for the Fourth-Order Model (`thm:ss2`) -/

/-- Particular steady-state profile $u_P(x)$ from Equation (`eq:up4`, with Fourier coefficients
$a_n, b_n$) for the non-dimensionalised fourth-order aggregation-diffusion model. -/
noncomputable def fourthOrderParticularSol (γ sigma α₀ : ℝ) (a b : ℕ → ℝ) (x : ℝ) : ℝ :=
  α₀ + ∑' n : ℕ,
    (2 / (2 * (1 - γ) + γ * sigma ^ 2 * (n + 1 : ℝ) ^ 2 * Real.pi ^ 2)) *
    (a (n + 1) * Real.cos ((n + 1 : ℝ) * Real.pi * x) +
     b (n + 1) * Real.sin ((n + 1 : ℝ) * Real.pi * x))

theorem fourthOrderParticularSol_def (γ sigma α₀ : ℝ) (a b : ℕ → ℝ) (x : ℝ) :
    fourthOrderParticularSol γ sigma α₀ a b x =
      α₀ + ∑' n : ℕ,
        (2 / (2 * (1 - γ) + γ * sigma ^ 2 * (n + 1 : ℝ) ^ 2 * Real.pi ^ 2)) *
        (a (n + 1) * Real.cos ((n + 1 : ℝ) * Real.pi * x) +
         b (n + 1) * Real.sin ((n + 1 : ℝ) * Real.pi * x)) := by
  unfold fourthOrderParticularSol; rfl

/-- Homogeneous aggregation profile $u_I(x)$ from Equations (`eq:ui4`) for the non-dimensionalised
fourth-order aggregation-diffusion model. -/
noncomputable def fourthOrderHomogeneousSol (γ sigma P Q x : ℝ) : ℝ :=
  if 1 < γ then
    P * Real.sin (x * Real.sqrt (2 * (γ - 1) / (γ * sigma ^ 2))) +
      Q * Real.cos (x * Real.sqrt (2 * (γ - 1) / (γ * sigma ^ 2)))
  else
    P * Real.exp (x * Real.sqrt (2 * (1 - γ) / (γ * sigma ^ 2))) +
      Q * Real.exp (-x * Real.sqrt (2 * (1 - γ) / (γ * sigma ^ 2)))

theorem fourthOrderHomogeneousSol_def (γ sigma P Q x : ℝ) :
    fourthOrderHomogeneousSol γ sigma P Q x =
      if 1 < γ then
        P * Real.sin (x * Real.sqrt (2 * (γ - 1) / (γ * sigma ^ 2))) +
          Q * Real.cos (x * Real.sqrt (2 * (γ - 1) / (γ * sigma ^ 2)))
      else
        P * Real.exp (x * Real.sqrt (2 * (1 - γ) / (γ * sigma ^ 2))) +
          Q * Real.exp (-x * Real.sqrt (2 * (1 - γ) / (γ * sigma ^ 2))) := by
  unfold fourthOrderHomogeneousSol; rfl

@[simp]
theorem fourthOrderHomogeneousSol_of_one_lt {γ sigma : ℝ} (hγ : 1 < γ) (P Q x : ℝ) :
    fourthOrderHomogeneousSol γ sigma P Q x =
      P * Real.sin (x * Real.sqrt (2 * (γ - 1) / (γ * sigma ^ 2))) +
        Q * Real.cos (x * Real.sqrt (2 * (γ - 1) / (γ * sigma ^ 2))) := by
  rw [fourthOrderHomogeneousSol_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h hγ)]

@[simp]
theorem fourthOrderHomogeneousSol_of_lt_one {γ sigma : ℝ} (hγ : γ < 1) (P Q x : ℝ) :
    fourthOrderHomogeneousSol γ sigma P Q x =
      P * Real.exp (x * Real.sqrt (2 * (1 - γ) / (γ * sigma ^ 2))) +
        Q * Real.exp (-x * Real.sqrt (2 * (1 - γ) / (γ * sigma ^ 2))) := by
  rw [fourthOrderHomogeneousSol_def, ite_eq_right_iff.mpr fun h ↦ False.elim (not_lt.mpr hγ.le h)]

private lemma fourthOrderParticularWeight_eventually_bounded {γ sigma : ℝ}
    (hγ : 0 < γ) (hsigma : 0 < sigma) :
    ∃ N : ℕ, ∃ B : ℝ, ∀ n ≥ N,
      |2 / (2 * (1 - γ) + γ * sigma ^ 2 * (n + 1 : ℝ) ^ 2 * Real.pi ^ 2)| ≤ B := by
  have hgs : 0 < γ * sigma ^ 2 := mul_pos hγ (sq_pos_of_pos hsigma)
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 + |2 * (1 - γ)|) / (γ * sigma ^ 2))
  refine ⟨N, 1, fun n hn ↦ ?_⟩
  have hn_cast : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hpi : (1 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
  have hk_ge : ((n : ℝ) + 1) ≤ (n + 1 : ℝ) ^ 2 * Real.pi ^ 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hprod : 2 + |2 * (1 - γ)| ≤ γ * sigma ^ 2 * (n + 1 : ℝ) ^ 2 * Real.pi ^ 2 := by
    have hlt : (2 + |2 * (1 - γ)|) / (γ * sigma ^ 2) < (n : ℝ) + 1 := by linarith
    have h1 : 2 + |2 * (1 - γ)| ≤ γ * sigma ^ 2 * ((n : ℝ) + 1) := by
      have hmul := (div_lt_iff₀ hgs).mp hlt; linarith
    calc 2 + |2 * (1 - γ)| ≤ γ * sigma ^ 2 * ((n : ℝ) + 1) := h1
      _ ≤ γ * sigma ^ 2 * ((n + 1 : ℝ) ^ 2 * Real.pi ^ 2) :=
          mul_le_mul_of_nonneg_left hk_ge hgs.le
      _ = γ * sigma ^ 2 * (n + 1 : ℝ) ^ 2 * Real.pi ^ 2 := by ring
  have hden_ge : (2 : ℝ) ≤ 2 * (1 - γ) + γ * sigma ^ 2 * (n + 1 : ℝ) ^ 2 * Real.pi ^ 2 := by
    linarith [neg_le_abs (2 * (1 - γ))]
  have hden_pos : 0 < 2 * (1 - γ) + γ * sigma ^ 2 * (n + 1 : ℝ) ^ 2 * Real.pi ^ 2 := by linarith
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hden_pos]
  exact (div_le_one hden_pos).mpr hden_ge

private lemma fourthOrderParticularSol_eq_fourierSeries (γ sigma α₀ : ℝ) (a b : ℕ → ℝ) :
    fourthOrderParticularSol γ sigma α₀ a b =
      fourierSeries α₀
        (fun n ↦ (2 / (2 * (1 - γ) + γ * sigma ^ 2 * (n + 1 : ℝ) ^ 2 * Real.pi ^ 2)) *
          a (n + 1))
        (fun n ↦ (2 / (2 * (1 - γ) + γ * sigma ^ 2 * (n + 1 : ℝ) ^ 2 * Real.pi ^ 2)) *
          b (n + 1)) := by
  ext x; rw [fourthOrderParticularSol_def, fourierSeries]; congr 1
  exact tsum_congr fun _ ↦ by ring

private lemma fourthOrderParticularSol_ode_identity {γ sigma α₀ a₀ : ℝ} {a b : ℕ → ℝ}
    (hγ : 0 < γ) (hsigma : 0 < sigma)
    (hsum : Summable (fun n : ℕ ↦ ((n + 1 : ℝ) * Real.pi) ^ 2 * (|a (n + 1)| + |b (n + 1)|)))
    (hnonres : ∀ n : ℕ, 2 * (1 - γ) + γ * sigma ^ 2 * (n + 1 : ℝ) ^ 2 * Real.pi ^ 2 ≠ 0)
    (x : ℝ) :
    (1 - γ) * fourthOrderParticularSol γ sigma α₀ a b x -
        (γ * sigma ^ 2 / 2) * iteratedDeriv 2 (fourthOrderParticularSol γ sigma α₀ a b) x =
      (1 - γ) * α₀ - a₀ + fourierLandscape a₀ a b x := by
  have hw_sum := summable_weighted_fourier
    (fourthOrderParticularWeight_eventually_bounded hγ hsigma) hsum
  have hL := linear_comb_iteratedDeriv_two_fourierSeries (-(γ * sigma ^ 2 / 2)) (1 - γ) α₀
    hw_sum x
  rw [fourthOrderParticularSol_eq_fourierSeries, fourierLandscape_def]
  have htsum_eq :
      (∑' n : ℕ, (-(-(γ * sigma ^ 2 / 2)) * ((n + 1 : ℝ) * Real.pi) ^ 2 + (1 - γ)) *
        ((2 / (2 * (1 - γ) + γ * sigma ^ 2 * (n + 1 : ℝ) ^ 2 * Real.pi ^ 2)) * a (n + 1) *
          Real.cos ((n + 1 : ℝ) * Real.pi * x) +
         (2 / (2 * (1 - γ) + γ * sigma ^ 2 * (n + 1 : ℝ) ^ 2 * Real.pi ^ 2)) * b (n + 1) *
          Real.sin ((n + 1 : ℝ) * Real.pi * x))) =
      ∑' n : ℕ, (a (n + 1) * Real.cos ((n + 1 : ℝ) * Real.pi * x) +
        b (n + 1) * Real.sin ((n + 1 : ℝ) * Real.pi * x)) := by
    refine tsum_congr fun n ↦ ?_
    have hn_ne := hnonres n; field_simp [hn_ne]; ring
  linarith

/-! ### Appendix C: Singular Steady-State Classification at $\gamma = 1$ (`sec:AppC`) -/

/-- Second antiderivative $B(x)$ of the Fourier resource landscape $A(x)$ from Equation
(`eq:axnd_app`). -/
noncomputable def singularAntiderivB (P Q a₀ : ℝ) (a b : ℕ → ℝ) (x : ℝ) : ℝ :=
  P + Q * x + (a₀ / 2) * x ^ 2 -
    ∑' n : ℕ, (1 / ((n + 1 : ℝ) ^ 2 * Real.pi ^ 2)) *
      (a (n + 1) * Real.cos ((n + 1 : ℝ) * Real.pi * x) +
       b (n + 1) * Real.sin ((n + 1 : ℝ) * Real.pi * x))

theorem singularAntiderivB_def (P Q a₀ : ℝ) (a b : ℕ → ℝ) (x : ℝ) :
    singularAntiderivB P Q a₀ a b x =
      P + Q * x + (a₀ / 2) * x ^ 2 -
        ∑' n : ℕ, (1 / ((n + 1 : ℝ) ^ 2 * Real.pi ^ 2)) *
          (a (n + 1) * Real.cos ((n + 1 : ℝ) * Real.pi * x) +
           b (n + 1) * Real.sin ((n + 1 : ℝ) * Real.pi * x)) := by
  unfold singularAntiderivB; rfl

private lemma singularWeight_eventually_bounded :
    ∃ N : ℕ, ∃ B : ℝ, ∀ n ≥ N, |1 / ((n + 1 : ℝ) ^ 2 * Real.pi ^ 2)| ≤ B := by
  refine ⟨0, 1, fun n _ ↦ ?_⟩
  have h1 := one_le_freq n
  have hsq : (1 : ℝ) ≤ (n + 1 : ℝ) ^ 2 * Real.pi ^ 2 := by nlinarith
  rw [abs_div, abs_one, abs_of_pos (by linarith)]
  exact (div_le_one (by linarith)).mpr hsq

private noncomputable def singularTrigSeries (a b : ℕ → ℝ) (x : ℝ) : ℝ :=
  fourierSeries 0
    (fun n ↦ (1 / ((n + 1 : ℝ) ^ 2 * Real.pi ^ 2)) * a (n + 1))
    (fun n ↦ (1 / ((n + 1 : ℝ) ^ 2 * Real.pi ^ 2)) * b (n + 1)) x

private lemma singularAntiderivB_eq (P Q a₀ : ℝ) (a b : ℕ → ℝ) :
    singularAntiderivB P Q a₀ a b =
      (fun x ↦ P + Q * x + (a₀ / 2) * x ^ 2) - singularTrigSeries a b := by
  ext x; simp only [Pi.sub_apply]
  rw [singularAntiderivB_def, singularTrigSeries, fourierSeries, zero_add]
  congr 1; exact tsum_congr fun _ ↦ by ring

private lemma hasDerivAt_quad (P Q c₂ x : ℝ) :
    HasDerivAt (fun z : ℝ ↦ P + Q * z + c₂ * z ^ 2) (Q + 2 * c₂ * x) x := by
  have h1 : HasDerivAt (fun z : ℝ ↦ P + Q * z) Q x :=
    by simpa using (hasDerivAt_scale Q x).const_add P
  have h2 : HasDerivAt (fun z : ℝ ↦ c₂ * z ^ 2) (c₂ * (2 * x)) x :=
    by simpa using (hasDerivAt_pow 2 x).const_mul c₂
  convert h1.add h2 using 1; ring

private lemma hasDerivAt_quad_deriv (Q c₂ x : ℝ) :
    HasDerivAt (fun z : ℝ ↦ Q + 2 * c₂ * z) (2 * c₂) x := by
  simpa using (hasDerivAt_scale (2 * c₂) x).const_add Q

private lemma contDiff_two_quad (P Q c₂ : ℝ) :
    ContDiff ℝ 2 (fun x : ℝ ↦ P + Q * x + c₂ * x ^ 2) :=
  contDiff_two_of_hasDerivAt (hasDerivAt_quad P Q c₂) (hasDerivAt_quad_deriv Q c₂) continuous_const

private lemma iteratedDeriv_two_quad (P Q c₂ x : ℝ) :
    iteratedDeriv 2 (fun z : ℝ ↦ P + Q * z + c₂ * z ^ 2) x = 2 * c₂ := by
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (fun z : ℝ ↦ P + Q * z + c₂ * z ^ 2) = _ from
      funext fun z ↦ (hasDerivAt_quad P Q c₂ z).deriv,
    (hasDerivAt_quad_deriv Q c₂ x).deriv]

private lemma contDiff_two_singularAntiderivB (P Q a₀ : ℝ) {a b : ℕ → ℝ}
    (hsum : Summable (fun n : ℕ ↦ ((n + 1 : ℝ) * Real.pi) ^ 2 * (|a (n + 1)| + |b (n + 1)|))) :
    ContDiff ℝ 2 (singularAntiderivB P Q a₀ a b) := by
  rw [singularAntiderivB_eq]
  exact (contDiff_two_quad P Q (a₀ / 2)).sub
    (contDiff_two_fourierSeries 0
      (summable_weighted_fourier singularWeight_eventually_bounded hsum))

/-- Second derivative identity $B''(x) = A(x)$ for `singularAntiderivB`. -/
theorem iteratedDeriv_two_singularAntiderivB (P Q a₀ : ℝ) {a b : ℕ → ℝ}
    (hsum : Summable (fun n : ℕ ↦ ((n + 1 : ℝ) * Real.pi) ^ 2 * (|a (n + 1)| + |b (n + 1)|)))
    (x : ℝ) :
    iteratedDeriv 2 (singularAntiderivB P Q a₀ a b) x = fourierLandscape a₀ a b x := by
  have hw := summable_weighted_fourier singularWeight_eventually_bounded hsum
  have htrig_c2 : ContDiff ℝ 2 (singularTrigSeries a b) := contDiff_two_fourierSeries 0 hw
  have htrig_d2 : iteratedDeriv 2 (singularTrigSeries a b) x =
      ∑' n : ℕ, -((n + 1 : ℝ) * Real.pi) ^ 2 *
        (((1 / ((n + 1 : ℝ) ^ 2 * Real.pi ^ 2)) * a (n + 1)) *
            Real.cos ((n + 1 : ℝ) * Real.pi * x) +
         ((1 / ((n + 1 : ℝ) ^ 2 * Real.pi ^ 2)) * b (n + 1)) *
            Real.sin ((n + 1 : ℝ) * Real.pi * x)) :=
    iteratedDeriv_two_fourierSeries 0 hw x
  rw [singularAntiderivB_eq,
    iteratedDeriv_sub (contDiff_two_quad P Q (a₀ / 2)).contDiffAt htrig_c2.contDiffAt,
    iteratedDeriv_two_quad, htrig_d2, fourierLandscape_def]
  have hsum_eq :
      (∑' n : ℕ, -((n + 1 : ℝ) * Real.pi) ^ 2 *
        (((1 / ((n + 1 : ℝ) ^ 2 * Real.pi ^ 2)) * a (n + 1)) *
            Real.cos ((n + 1 : ℝ) * Real.pi * x) +
         ((1 / ((n + 1 : ℝ) ^ 2 * Real.pi ^ 2)) * b (n + 1)) *
            Real.sin ((n + 1 : ℝ) * Real.pi * x))) =
      -(∑' n : ℕ, (a (n + 1) * Real.cos ((n + 1 : ℝ) * Real.pi * x) +
        b (n + 1) * Real.sin ((n + 1 : ℝ) * Real.pi * x))) := by
    rw [← tsum_neg]; refine tsum_congr fun n ↦ ?_
    have h1 := one_le_freq n
    have hsq_ne : (n + 1 : ℝ) ^ 2 * Real.pi ^ 2 ≠ 0 := by nlinarith
    field_simp [hsq_ne]
  rw [hsum_eq]; ring

/-! ### Shared Regularity, Homogeneous ODE, and Component ODE Helpers -/

private lemma iteratedDeriv_two_add {f g : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    iteratedDeriv 2 (fun z ↦ f z + g z) x = iteratedDeriv 2 f x + iteratedDeriv 2 g x :=
  iteratedDeriv_add hf hg

private lemma iteratedDeriv_two_sub {f g : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    iteratedDeriv 2 (fun z ↦ f z - g z) x = iteratedDeriv 2 f x - iteratedDeriv 2 g x :=
  iteratedDeriv_sub hf hg

private lemma iteratedDeriv_two_const_mul (c : ℝ) {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) :
    iteratedDeriv 2 (fun z ↦ c * f z) x = c * iteratedDeriv 2 f x :=
  iteratedDeriv_const_smul hf c

private lemma contDiffAt_two_const_mul (c : ℝ) {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) : ContDiffAt ℝ 2 (fun z ↦ c * f z) x :=
  hf.const_smul c

private lemma contDiff_two_const_mul (c : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 2 (fun z ↦ c * f z) :=
  hf.const_smul c

private lemma contDiff_two_fourierLandscape {a₀ : ℝ} {a b : ℕ → ℝ}
    (hsum : Summable (fun n : ℕ ↦ ((n + 1 : ℝ) * Real.pi) ^ 2 * (|a (n + 1)| + |b (n + 1)|))) :
    ContDiff ℝ 2 (fourierLandscape a₀ a b) := by
  rw [show fourierLandscape a₀ a b =
      fourierSeries a₀ (fun n ↦ a (n + 1)) (fun n ↦ b (n + 1)) from
    funext fun _ ↦ by rw [fourierLandscape_def, fourierSeries]]
  exact contDiff_two_fourierSeries a₀ hsum

private lemma contDiff_two_laplaceParticularSol (m γ α₀ : ℝ) {a b : ℕ → ℝ}
    (hsum : Summable (fun n : ℕ ↦ ((n + 1 : ℝ) * Real.pi) ^ 2 * (|a (n + 1)| + |b (n + 1)|))) :
    ContDiff ℝ 2 (laplaceParticularSol m γ α₀ a b) := by
  rw [laplaceParticularSol_eq_fourierSeries]
  exact contDiff_two_fourierSeries α₀
    (summable_weighted_fourier (laplaceParticularWeight_eventually_bounded m γ) hsum)

private lemma contDiff_two_fourthOrderParticularSol {γ sigma : ℝ}
    (hγ : 0 < γ) (hsigma : 0 < sigma) (α₀ : ℝ) {a b : ℕ → ℝ}
    (hsum : Summable (fun n : ℕ ↦ ((n + 1 : ℝ) * Real.pi) ^ 2 * (|a (n + 1)| + |b (n + 1)|))) :
    ContDiff ℝ 2 (fourthOrderParticularSol γ sigma α₀ a b) := by
  rw [fourthOrderParticularSol_eq_fourierSeries]
  exact contDiff_two_fourierSeries α₀
    (summable_weighted_fourier (fourthOrderParticularWeight_eventually_bounded hγ hsigma) hsum)

private lemma contDiff_two_oscillatory (P Q ω : ℝ) :
    ContDiff ℝ 2 (fun x : ℝ ↦ P * Real.sin (ω * x) + Q * Real.cos (ω * x)) := by
  rw [show (fun x : ℝ ↦ P * Real.sin (ω * x) + Q * Real.cos (ω * x)) =
      fun x ↦ Q * Real.cos (ω * x) + P * Real.sin (ω * x) from funext fun _ ↦ add_comm _ _]
  exact contDiff_two_of_hasDerivAt (hasDerivAt_mode Q P ω) (hasDerivAt_mode_deriv Q P ω)
    (by fun_prop)

private lemma iteratedDeriv_two_oscillatory (P Q ω x : ℝ) :
    iteratedDeriv 2 (fun z : ℝ ↦ P * Real.sin (ω * z) + Q * Real.cos (ω * z)) x =
      -ω ^ 2 * (P * Real.sin (ω * x) + Q * Real.cos (ω * x)) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    show (fun z : ℝ ↦ P * Real.sin (ω * z) + Q * Real.cos (ω * z)) =
      fun z ↦ Q * Real.cos (ω * z) + P * Real.sin (ω * z) from funext fun _ ↦ add_comm _ _,
    show deriv (fun z ↦ Q * Real.cos (ω * z) + P * Real.sin (ω * z)) = _ from
      funext fun z ↦ (hasDerivAt_mode Q P ω z).deriv,
    (hasDerivAt_mode_deriv Q P ω x).deriv]; ring

private lemma hasDerivAt_exp_comb (P Q lam y : ℝ) :
    HasDerivAt (fun z : ℝ ↦ P * Real.exp (lam * z) + Q * Real.exp (-lam * z))
      (lam * (P * Real.exp (lam * y) - Q * Real.exp (-lam * y))) y := by
  convert ((hasDerivAt_exp_scale lam y).const_mul P).add
    ((hasDerivAt_exp_scale (-lam) y).const_mul Q) using 1; ring

private lemma hasDerivAt_exp_comb_deriv (P Q lam y : ℝ) :
    HasDerivAt (fun z : ℝ ↦ lam * (P * Real.exp (lam * z) - Q * Real.exp (-lam * z)))
      (lam ^ 2 * (P * Real.exp (lam * y) + Q * Real.exp (-lam * y))) y := by
  have h := (hasDerivAt_exp_comb P (-Q) lam y).const_mul lam
  rw [show (fun z ↦ lam * (P * Real.exp (lam * z) + -Q * Real.exp (-lam * z))) =
    fun z ↦ lam * (P * Real.exp (lam * z) - Q * Real.exp (-lam * z)) from
      funext fun _ ↦ by ring] at h
  convert h using 1; ring

private lemma contDiff_two_exponential (P Q lam : ℝ) :
    ContDiff ℝ 2 (fun x : ℝ ↦ P * Real.exp (lam * x) + Q * Real.exp (-lam * x)) :=
  contDiff_two_of_hasDerivAt (hasDerivAt_exp_comb P Q lam)
    (hasDerivAt_exp_comb_deriv P Q lam) (by fun_prop)

private lemma iteratedDeriv_two_exponential (P Q lam x : ℝ) :
    iteratedDeriv 2 (fun z : ℝ ↦ P * Real.exp (lam * z) + Q * Real.exp (-lam * z)) x =
      lam ^ 2 * (P * Real.exp (lam * x) + Q * Real.exp (-lam * x)) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (fun z ↦ P * Real.exp (lam * z) + Q * Real.exp (-lam * z)) = _ from
      funext fun z ↦ (hasDerivAt_exp_comb P Q lam z).deriv,
    (hasDerivAt_exp_comb_deriv P Q lam x).deriv]

private lemma ode_second_order_const_coeff {U : Set ℝ} (hU_open : IsOpen U)
    (hU_conn : IsConnected U) {y : ℝ → ℝ} (hy : ContDiffOn ℝ 2 y U) {κ : ℝ}
    (hode : ∀ x ∈ U, iteratedDeriv 2 y x - κ * y x = 0) :
    (κ < 0 → ∃ P Q : ℝ, ∀ x ∈ U,
      y x = P * Real.sin (x * Real.sqrt (-κ)) + Q * Real.cos (x * Real.sqrt (-κ))) ∧
    (0 < κ → ∃ P Q : ℝ, ∀ x ∈ U,
      y x = P * Real.exp (x * Real.sqrt κ) + Q * Real.exp (-x * Real.sqrt κ)) := by
  refine ⟨fun hκ ↦ ?_, fun hκ ↦ ?_⟩
  · have hpos : 0 < -κ := neg_pos.mpr hκ
    have hsq : Real.sqrt (-κ) ^ 2 = -κ := Real.sq_sqrt hpos.le
    obtain ⟨P, Q, hPQ⟩ := ode_oscillatory_sol hU_open hU_conn hy (Real.sqrt_pos.mpr hpos)
      fun x hx ↦ by have h1 := hode x hx; rw [hsq]; linarith
    exact ⟨P, Q, fun x hx ↦ by rw [hPQ x hx, mul_comm x]⟩
  · have hsq : Real.sqrt κ ^ 2 = κ := Real.sq_sqrt hκ.le
    obtain ⟨P, Q, hPQ⟩ := ode_exponential_sol hU_open hU_conn hy (Real.sqrt_pos.mpr hκ)
      fun x hx ↦ by rw [hsq]; exact hode x hx
    exact ⟨P, Q, fun x hx ↦ by
      have hneg : -Real.sqrt κ * x = -x * Real.sqrt κ := by ring
      rw [hPQ x hx, mul_comm x, hneg]⟩

private lemma homogeneous_ode_satisfied {κ : ℝ} (P Q x : ℝ) (h : ℝ → ℝ)
    (hh_osc : κ < 0 → h = fun z ↦
      P * Real.sin (z * Real.sqrt (-κ)) + Q * Real.cos (z * Real.sqrt (-κ)))
    (hh_exp : 0 < κ → h = fun z ↦
      P * Real.exp (z * Real.sqrt κ) + Q * Real.exp (-z * Real.sqrt κ))
    (hκ : κ ≠ 0) :
    κ * h x - iteratedDeriv 2 h x = 0 ∧ ContDiffAt ℝ 2 h x := by
  rcases lt_trichotomy κ 0 with hlt | rfl | hgt
  · have hfn : h = fun z ↦
        P * Real.sin (Real.sqrt (-κ) * z) + Q * Real.cos (Real.sqrt (-κ) * z) := by
      rw [hh_osc hlt]; ext z; rw [mul_comm z]
    have hsq : Real.sqrt (-κ) ^ 2 = -κ := Real.sq_sqrt (neg_pos.mpr hlt).le
    rw [hfn, iteratedDeriv_two_oscillatory, hsq]
    exact ⟨by ring, (contDiff_two_oscillatory P Q _).contDiffAt⟩
  · exact absurd rfl hκ
  · have hfn : h = fun z ↦
        P * Real.exp (Real.sqrt κ * z) + Q * Real.exp (-Real.sqrt κ * z) := by
      rw [hh_exp hgt]; ext z
      have hneg : -z * Real.sqrt κ = -Real.sqrt κ * z := by ring
      rw [mul_comm z, hneg]
    have hsq : Real.sqrt κ ^ 2 = κ := Real.sq_sqrt hgt.le
    rw [hfn, iteratedDeriv_two_exponential, hsq]
    exact ⟨by ring, (contDiff_two_exponential P Q _).contDiffAt⟩

private lemma laplace_steadyState_component_ode {m γ a₀ : ℝ} {a b : ℕ → ℝ}
    (hm : 0 < m)
    (hsum : Summable (fun n : ℕ ↦ ((n + 1 : ℝ) * Real.pi) ^ 2 * (|a (n + 1)| + |b (n + 1)|)))
    {u : ℝ → ℝ} (hu_cont : Continuous u) (hu_int : Integrable u)
    (hu_c2 : ∀ x₀, u x₀ ≠ 0 → ContDiffOn ℝ 2 u (connectedComponentIn {x | u x ≠ 0} x₀))
    (hbdd : Bornology.IsBounded (Function.support u))
    (hss : ∃ C : ℝ, ∀ x : ℝ,
      u x * deriv (fun z ↦ u z - γ * nonlocalConv (laplaceKernel m) u z -
        fourierLandscape a₀ a b z) x = C)
    {x₀ : ℝ} (hx₀ : u x₀ ≠ 0) :
    ∃ c : ℝ, ∀ x ∈ connectedComponentIn {x | u x ≠ 0} x₀,
      iteratedDeriv 2 u x - m ^ 2 * (1 - γ) * u x =
        iteratedDeriv 2 (fourierLandscape a₀ a b) x - m ^ 2 * c -
          m ^ 2 * fourierLandscape a₀ a b x := by
  let g : ℝ → ℝ := fun z ↦
    u z - γ * nonlocalConv (laplaceKernel m) u z - fourierLandscape a₀ a b z
  let U : Set ℝ := connectedComponentIn {x | u x ≠ 0} x₀
  have hU_open : IsOpen U := (isOpen_ne.preimage hu_cont).connectedComponentIn
  have hg_diff : DifferentiableOn ℝ g U := fun z hz ↦
    ((((hu_c2 x₀ hx₀).contDiffAt (hU_open.mem_nhds hz)).differentiableAt (by decide)).sub
      (((contDiff_two_laplaceConv hm hu_cont hu_int).differentiable
        (by decide) z).const_mul γ)).sub
      ((contDiff_two_fourierLandscape hsum).differentiable (by decide) z)
    |>.differentiableWithinAt
  have hc := const_on_connectedComponentIn_support hu_cont hx₀ hg_diff
    (flux_const_eq_zero_of_isBounded_support hss hbdd)
  refine ⟨g x₀, fun x hx ↦ ?_⟩
  have hg0 : iteratedDeriv 2 g x = 0 :=
    eq_const_on_connectedComponentIn_imp_iteratedDeriv_two_eq_zero hu_cont hc hx
  have hu_at : ContDiffAt ℝ 2 u x := (hu_c2 x₀ hx₀).contDiffAt (hU_open.mem_nhds hx)
  have hc_at : ContDiffAt ℝ 2 (nonlocalConv (laplaceKernel m) u) x :=
    (contDiff_two_laplaceConv hm hu_cont hu_int).contDiffAt
  have hA_at : ContDiffAt ℝ 2 (fourierLandscape a₀ a b) x :=
    (contDiff_two_fourierLandscape hsum).contDiffAt
  have hg_exp : iteratedDeriv 2 g x =
      iteratedDeriv 2 u x - γ * iteratedDeriv 2 (nonlocalConv (laplaceKernel m) u) x -
        iteratedDeriv 2 (fourierLandscape a₀ a b) x := by
    dsimp only [g]
    rw [iteratedDeriv_two_sub (hu_at.sub (contDiffAt_two_const_mul γ hc_at)) hA_at,
      iteratedDeriv_two_sub hu_at (contDiffAt_two_const_mul γ hc_at),
      iteratedDeriv_two_const_mul γ hc_at]
  have hgreen := laplaceConv_green_identity hm hu_cont hu_int x
  have hgreen_mul : γ * (m ^ 2 * nonlocalConv (laplaceKernel m) u x) -
      γ * iteratedDeriv 2 (nonlocalConv (laplaceKernel m) u) x = γ * (m ^ 2 * u x) := by
    linear_combination γ * hgreen
  have hmul_comm : γ * (m ^ 2 * nonlocalConv (laplaceKernel m) u x) =
      m ^ 2 * (γ * nonlocalConv (laplaceKernel m) u x) := by ring
  have hcx : g x = g x₀ := hc x hx
  change u x - γ * nonlocalConv (laplaceKernel m) u x -
    fourierLandscape a₀ a b x = g x₀ at hcx
  linear_combination hg0 - hg_exp - hgreen_mul + hmul_comm - m ^ 2 * hcx

private lemma fourthOrder_steadyState_component_ode {γ sigma a₀ : ℝ} {a b : ℕ → ℝ}
    (hsum : Summable (fun n : ℕ ↦ ((n + 1 : ℝ) * Real.pi) ^ 2 * (|a (n + 1)| + |b (n + 1)|)))
    {u : ℝ → ℝ} (hu_cont : Continuous u)
    (hu_c3 : ∀ x₀, u x₀ ≠ 0 → ContDiffOn ℝ 3 u (connectedComponentIn {x | u x ≠ 0} x₀))
    (hbdd : Bornology.IsBounded (Function.support u))
    (hss : ∃ C : ℝ, ∀ x : ℝ,
      u x * deriv (fun z ↦ (1 - γ) * u z - (γ * sigma ^ 2 / 2) * iteratedDeriv 2 u z -
        fourierLandscape a₀ a b z) x = C)
    {x₀ : ℝ} (hx₀ : u x₀ ≠ 0) :
    ∃ c : ℝ, ∀ x ∈ connectedComponentIn {x | u x ≠ 0} x₀,
      (1 - γ) * u x - (γ * sigma ^ 2 / 2) * iteratedDeriv 2 u x =
        c + fourierLandscape a₀ a b x := by
  let g : ℝ → ℝ := fun z ↦
    (1 - γ) * u z - (γ * sigma ^ 2 / 2) * iteratedDeriv 2 u z - fourierLandscape a₀ a b z
  let U : Set ℝ := connectedComponentIn {x | u x ≠ 0} x₀
  have hU_open : IsOpen U := (isOpen_ne.preimage hu_cont).connectedComponentIn
  have hg_diff : DifferentiableOn ℝ g U := fun z hz ↦ by
    have h3 := hu_c3 x₀ hx₀
    have h2_on : ContDiffOn ℝ 2 (deriv u) U := h3.deriv_of_isOpen hU_open (by decide)
    have h1_on : ContDiffOn ℝ 1 (deriv (deriv u)) U := h2_on.deriv_of_isOpen hU_open (by decide)
    have hd2_at : DifferentiableAt ℝ (iteratedDeriv 2 u) z := by
      have h := (h1_on.contDiffAt (hU_open.mem_nhds hz)).differentiableAt (by decide)
      rw [← iteratedDeriv_one] at h; rwa [← iteratedDeriv_succ'] at h
    exact ((((h3.contDiffAt (hU_open.mem_nhds hz)).differentiableAt (by decide)).const_mul
      (1 - γ)).sub (hd2_at.const_mul (γ * sigma ^ 2 / 2))).sub
      ((contDiff_two_fourierLandscape hsum).differentiable (by decide) z)
      |>.differentiableWithinAt
  have hc := const_on_connectedComponentIn_support hu_cont hx₀ hg_diff
    (flux_const_eq_zero_of_isBounded_support hss hbdd)
  refine ⟨g x₀, fun x hx ↦ ?_⟩
  have hcx : g x = g x₀ := hc x hx
  change (1 - γ) * u x - (γ * sigma ^ 2 / 2) * iteratedDeriv 2 u x -
    fourierLandscape a₀ a b x = g x₀ at hcx
  linarith

private lemma affine_shift_of_iteratedDeriv_two_eq {U : Set ℝ} (hU_open : IsOpen U)
    (hU_conn : IsConnected U) {u u₀ : ℝ → ℝ} (hu : ContDiffOn ℝ 2 u U) (hu₀ : ContDiff ℝ 2 u₀)
    (hode : ∀ x ∈ U, iteratedDeriv 2 u x = iteratedDeriv 2 u₀ x) :
    ∃ P₀ Q₀ : ℝ, ∀ x ∈ U, u x - u₀ x = P₀ + Q₀ * x :=
  ode_linear_sol hU_open hU_conn (hu.sub hu₀.contDiffOn) fun x hx ↦ by
    rw [iteratedDeriv_two_sub (hu.contDiffAt (hU_open.mem_nhds hx)) hu₀.contDiffAt, hode x hx,
      sub_self]

private lemma singularAntiderivB_shift (P Q a₀ : ℝ) (a b : ℕ → ℝ) (x : ℝ) :
    singularAntiderivB P Q a₀ a b x = P + Q * x + singularAntiderivB 0 0 a₀ a b x := by
  rw [singularAntiderivB_def, singularAntiderivB_def]; ring

/-! ### Main Classification Theorems for Section 3 (`thm:ss1` and `thm:ss2`) -/

/-- Proposition 1 (`thm:ss1`): classification of bounded-support steady states of the
non-dimensionalised Laplace aggregation-diffusion equation (`eq:aggdiffnd`) for $\gamma \neq 1$
on any connected component of $\{x \mid u(x) \neq 0\}$. -/
theorem laplace_steadyState_classification {m γ a₀ : ℝ} {a b : ℕ → ℝ}
    (hm : 0 < m) (hγ : γ ≠ 1)
    (hsum : Summable (fun n : ℕ ↦ ((n + 1 : ℝ) * Real.pi) ^ 2 * (|a (n + 1)| + |b (n + 1)|)))
    (hnonres : ∀ n : ℕ, (n + 1 : ℝ) ^ 2 * Real.pi ^ 2 + m ^ 2 * (1 - γ) ≠ 0)
    {u : ℝ → ℝ} (hu_cont : Continuous u) (hu_int : Integrable u)
    (hu_c2 : ∀ x₀, u x₀ ≠ 0 → ContDiffOn ℝ 2 u (connectedComponentIn {x | u x ≠ 0} x₀))
    (hbdd : Bornology.IsBounded (Function.support u))
    (hss : ∃ C : ℝ, ∀ x : ℝ,
      u x * deriv (fun z ↦ u z - γ * nonlocalConv (laplaceKernel m) u z -
        fourierLandscape a₀ a b z) x = C)
    {x₀ : ℝ} (hx₀ : u x₀ ≠ 0) :
    ∃ P Q α₀ : ℝ, ∀ x ∈ connectedComponentIn {x | u x ≠ 0} x₀,
      u x = laplaceParticularSol m γ α₀ a b x + laplaceHomogeneousSol m γ P Q x := by
  obtain ⟨c, hode_u⟩ :=
    laplace_steadyState_component_ode hm hsum hu_cont hu_int hu_c2 hbdd hss hx₀
  let U : Set ℝ := connectedComponentIn {x | u x ≠ 0} x₀
  have hU_open : IsOpen U := (isOpen_ne.preimage hu_cont).connectedComponentIn
  let α₀ : ℝ := (c + a₀) / (1 - γ)
  have h1γ : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ.symm
  let y : ℝ → ℝ := fun z ↦ u z - laplaceParticularSol m γ α₀ a b z
  have hy_c2 : ContDiffOn ℝ 2 y U :=
    (hu_c2 x₀ hx₀).sub (contDiff_two_laplaceParticularSol m γ α₀ hsum).contDiffOn
  have hode : ∀ x ∈ U, iteratedDeriv 2 y x - m ^ 2 * (1 - γ) * y x = 0 := fun x hx ↦ by
    have hux := hode_u x hx
    have hp_ode := laplaceParticularSol_ode_identity (α₀ := α₀) (a₀ := a₀) hsum hnonres x
    have hα₀ : (1 - γ) * α₀ = c + a₀ := by dsimp [α₀]; field_simp [h1γ]
    have hmα₀ : m ^ 2 * (1 - γ) * α₀ = m ^ 2 * c + m ^ 2 * a₀ := by linear_combination m ^ 2 * hα₀
    dsimp [y]; rw [iteratedDeriv_two_sub ((hu_c2 x₀ hx₀).contDiffAt (hU_open.mem_nhds hx))
      (contDiff_two_laplaceParticularSol m γ α₀ hsum).contDiffAt, mul_sub]; linarith
  have hsol := ode_second_order_const_coeff hU_open
    (isConnected_connectedComponentIn_iff.mpr hx₀) hy_c2 hode
  by_cases hγ1 : 1 < γ
  · obtain ⟨P, Q, hPQ⟩ := hsol.1 (mul_neg_of_pos_of_neg (sq_pos_of_pos hm) (sub_neg.mpr hγ1))
    refine ⟨P, Q, α₀, fun x hx ↦ ?_⟩
    rw [show -(m ^ 2 * (1 - γ)) = m ^ 2 * (γ - 1) by ring] at hPQ
    rw [laplaceHomogeneousSol_of_one_lt hγ1]; have hyx := hPQ x hx; dsimp [y] at hyx; linarith
  · have hγ_lt : γ < 1 := lt_of_le_of_ne (not_lt.mp hγ1) hγ
    obtain ⟨P, Q, hPQ⟩ := hsol.2 (mul_pos (sq_pos_of_pos hm) (sub_pos.mpr hγ_lt))
    refine ⟨P, Q, α₀, fun x hx ↦ ?_⟩
    rw [laplaceHomogeneousSol_of_lt_one hγ_lt]; have hyx := hPQ x hx; dsimp [y] at hyx; linarith

/-- Converse verification for Proposition 1 (`thm:ss1`): for $m > 0$, $\gamma \neq 1$, and
$\alpha_0 = (c + a_0)/(1 - \gamma)$, the profile $u_\ast = u_P + u_I$ satisfies the
second-order steady-state ODE (`eq:aggdiff_ss`) on $\mathbb{R}$. -/
theorem laplace_steadyState_ode_satisfied {m γ c a₀ P Q : ℝ} {a b : ℕ → ℝ}
    (hm : 0 < m) (hγ : γ ≠ 1)
    (hsum : Summable (fun n : ℕ ↦ ((n + 1 : ℝ) * Real.pi) ^ 2 * (|a (n + 1)| + |b (n + 1)|)))
    (hnonres : ∀ n : ℕ, (n + 1 : ℝ) ^ 2 * Real.pi ^ 2 + m ^ 2 * (1 - γ) ≠ 0)
    (x : ℝ) :
    let u := fun z ↦
      laplaceParticularSol m γ ((c + a₀) / (1 - γ)) a b z + laplaceHomogeneousSol m γ P Q z
    m ^ 2 * c + m ^ 2 * fourierLandscape a₀ a b x - iteratedDeriv 2 (fourierLandscape a₀ a b) x =
      m ^ 2 * (1 - γ) * u x - iteratedDeriv 2 u x := by
  intro u
  let α₀ : ℝ := (c + a₀) / (1 - γ)
  have h1γ : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ.symm
  have hα₀ : (1 - γ) * α₀ = c + a₀ := by dsimp [α₀]; field_simp [h1γ]
  have hmα₀ : m ^ 2 * (1 - γ) * α₀ = m ^ 2 * c + m ^ 2 * a₀ := by linear_combination m ^ 2 * hα₀
  have hp_ode := laplaceParticularSol_ode_identity (α₀ := α₀) (a₀ := a₀) hsum hnonres x
  have hh_ode := homogeneous_ode_satisfied (κ := m ^ 2 * (1 - γ)) P Q x
    (laplaceHomogeneousSol m γ P Q)
    (fun hlt ↦ by
      have hγ1 : 1 < γ := by nlinarith [sq_pos_of_pos hm]
      ext z; rw [laplaceHomogeneousSol_of_one_lt hγ1,
        show -(m ^ 2 * (1 - γ)) = m ^ 2 * (γ - 1) by ring])
    (fun hgt ↦ by
      have hγ_lt : γ < 1 := by nlinarith [sq_pos_of_pos hm]
      ext z; rw [laplaceHomogeneousSol_of_lt_one hγ_lt])
    (mul_ne_zero (sq_pos_of_pos hm).ne' h1γ)
  dsimp [u]
  rw [iteratedDeriv_two_add (contDiff_two_laplaceParticularSol m γ α₀ hsum).contDiffAt hh_ode.2,
    mul_add]; linarith [hh_ode.1]

/-- Proposition 2 (`thm:ss2`): classification of bounded-support steady states of the
non-dimensionalised fourth-order aggregation-diffusion equation (`eq:adfond`) for $\gamma > 0$,
$\sigma > 0$, $\gamma \neq 1$ on any connected component of $\{x \mid u(x) \neq 0\}$. -/
theorem fourthOrder_steadyState_classification {γ sigma a₀ : ℝ} {a b : ℕ → ℝ}
    (hγ_pos : 0 < γ) (hsigma : 0 < sigma) (hγ : γ ≠ 1)
    (hsum : Summable (fun n : ℕ ↦ ((n + 1 : ℝ) * Real.pi) ^ 2 * (|a (n + 1)| + |b (n + 1)|)))
    (hnonres : ∀ n : ℕ, 2 * (1 - γ) + γ * sigma ^ 2 * (n + 1 : ℝ) ^ 2 * Real.pi ^ 2 ≠ 0)
    {u : ℝ → ℝ} (hu_cont : Continuous u)
    (hu_c3 : ∀ x₀, u x₀ ≠ 0 → ContDiffOn ℝ 3 u (connectedComponentIn {x | u x ≠ 0} x₀))
    (hbdd : Bornology.IsBounded (Function.support u))
    (hss : ∃ C : ℝ, ∀ x : ℝ,
      u x * deriv (fun z ↦ (1 - γ) * u z - (γ * sigma ^ 2 / 2) * iteratedDeriv 2 u z -
        fourierLandscape a₀ a b z) x = C)
    {x₀ : ℝ} (hx₀ : u x₀ ≠ 0) :
    ∃ P Q α₀ : ℝ, ∀ x ∈ connectedComponentIn {x | u x ≠ 0} x₀,
      u x = fourthOrderParticularSol γ sigma α₀ a b x +
        fourthOrderHomogeneousSol γ sigma P Q x := by
  obtain ⟨c, hode_u⟩ := fourthOrder_steadyState_component_ode hsum hu_cont hu_c3 hbdd hss hx₀
  let U : Set ℝ := connectedComponentIn {x | u x ≠ 0} x₀
  have hU_open : IsOpen U := (isOpen_ne.preimage hu_cont).connectedComponentIn
  have hu_c2 : ContDiffOn ℝ 2 u U := (hu_c3 x₀ hx₀).of_le (by decide)
  let α₀ : ℝ := (c + a₀) / (1 - γ)
  have h1γ : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ.symm
  have hgs : 0 < γ * sigma ^ 2 := mul_pos hγ_pos (sq_pos_of_pos hsigma)
  let y : ℝ → ℝ := fun z ↦ u z - fourthOrderParticularSol γ sigma α₀ a b z
  have hy_c2 : ContDiffOn ℝ 2 y U :=
    hu_c2.sub (contDiff_two_fourthOrderParticularSol hγ_pos hsigma α₀ hsum).contDiffOn
  have hode : ∀ x ∈ U, iteratedDeriv 2 y x - (2 * (1 - γ) / (γ * sigma ^ 2)) * y x = 0 := by
    intro x hx
    have hux := hode_u x hx
    have hp_ode :=
      fourthOrderParticularSol_ode_identity (α₀ := α₀) (a₀ := a₀) hγ_pos hsigma hsum hnonres x
    have hα₀ : (1 - γ) * α₀ = c + a₀ := by dsimp [α₀]; field_simp [h1γ]
    have hlin : (1 - γ) * y x - (γ * sigma ^ 2 / 2) * iteratedDeriv 2 y x = 0 := by
      dsimp [y]; rw [iteratedDeriv_two_sub (hu_c2.contDiffAt (hU_open.mem_nhds hx))
        (contDiff_two_fourthOrderParticularSol hγ_pos hsigma α₀ hsum).contDiffAt]; linarith
    have hgs_ne : γ * sigma ^ 2 ≠ 0 := hgs.ne'
    calc iteratedDeriv 2 y x - (2 * (1 - γ) / (γ * sigma ^ 2)) * y x
        = -(2 / (γ * sigma ^ 2)) * ((1 - γ) * y x - (γ * sigma ^ 2 / 2) * iteratedDeriv 2 y x) := by
            field_simp [hgs_ne]; ring
      _ = 0 := by rw [hlin, mul_zero]
  have hsol := ode_second_order_const_coeff hU_open
    (isConnected_connectedComponentIn_iff.mpr hx₀) hy_c2 hode
  by_cases hγ1 : 1 < γ
  · obtain ⟨P, Q, hPQ⟩ := hsol.1 (div_neg_of_neg_of_pos (by linarith) hgs)
    refine ⟨P, Q, α₀, fun x hx ↦ ?_⟩
    rw [show -(2 * (1 - γ) / (γ * sigma ^ 2)) = 2 * (γ - 1) / (γ * sigma ^ 2) by ring] at hPQ
    rw [fourthOrderHomogeneousSol_of_one_lt hγ1]; have hyx := hPQ x hx; dsimp [y] at hyx; linarith
  · have hγ_lt : γ < 1 := lt_of_le_of_ne (not_lt.mp hγ1) hγ
    obtain ⟨P, Q, hPQ⟩ := hsol.2 (div_pos (by linarith) hgs)
    refine ⟨P, Q, α₀, fun x hx ↦ ?_⟩
    rw [fourthOrderHomogeneousSol_of_lt_one hγ_lt]; have hyx := hPQ x hx; dsimp [y] at hyx; linarith

/-- Converse verification for Proposition 2 (`thm:ss2`): for $\gamma > 0$, $\sigma > 0$,
$\gamma \neq 1$, and $\alpha_0 = (c + a_0)/(1 - \gamma)$, the profile $u_\ast = u_P + u_I$
satisfies the steady-state ODE (`eq:adfo_ssz2`) on $\mathbb{R}$. -/
theorem fourthOrder_steadyState_ode_satisfied {γ sigma c a₀ P Q : ℝ} {a b : ℕ → ℝ}
    (hγ_pos : 0 < γ) (hsigma : 0 < sigma) (hγ : γ ≠ 1)
    (hsum : Summable (fun n : ℕ ↦ ((n + 1 : ℝ) * Real.pi) ^ 2 * (|a (n + 1)| + |b (n + 1)|)))
    (hnonres : ∀ n : ℕ, 2 * (1 - γ) + γ * sigma ^ 2 * (n + 1 : ℝ) ^ 2 * Real.pi ^ 2 ≠ 0)
    (x : ℝ) :
    let u := fun z ↦
      fourthOrderParticularSol γ sigma ((c + a₀) / (1 - γ)) a b z +
        fourthOrderHomogeneousSol γ sigma P Q z
    c + fourierLandscape a₀ a b x =
      (1 - γ) * u x - (γ * sigma ^ 2 / 2) * iteratedDeriv 2 u x := by
  intro u
  let α₀ : ℝ := (c + a₀) / (1 - γ)
  have h1γ : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ.symm
  have hα₀ : (1 - γ) * α₀ = c + a₀ := by dsimp [α₀]; field_simp [h1γ]
  have hgs : 0 < γ * sigma ^ 2 := mul_pos hγ_pos (sq_pos_of_pos hsigma)
  have hgs_ne : γ * sigma ^ 2 ≠ 0 := hgs.ne'
  have hp_ode :=
    fourthOrderParticularSol_ode_identity (α₀ := α₀) (a₀ := a₀) hγ_pos hsigma hsum hnonres x
  have hh_ode := homogeneous_ode_satisfied (κ := 2 * (1 - γ) / (γ * sigma ^ 2)) P Q x
    (fourthOrderHomogeneousSol γ sigma P Q)
    (fun hlt ↦ by
      have hγ1 : 1 < γ := by
        have := (div_neg_iff.mp hlt).elim (fun h ↦ absurd hgs (not_lt.mpr h.2.le)) And.left
        linarith
      ext z; rw [fourthOrderHomogeneousSol_of_one_lt hγ1,
        show -(2 * (1 - γ) / (γ * sigma ^ 2)) = 2 * (γ - 1) / (γ * sigma ^ 2) by ring])
    (fun hgt ↦ by
      have hγ_lt : γ < 1 := by
        have := (div_pos_iff.mp hgt).elim And.left fun h ↦ absurd hgs (not_lt.mpr h.2.le)
        linarith
      ext z; rw [fourthOrderHomogeneousSol_of_lt_one hγ_lt])
    (div_ne_zero (mul_ne_zero two_ne_zero h1γ) hgs_ne)
  have hh_scaled : (1 - γ) * fourthOrderHomogeneousSol γ sigma P Q x -
      (γ * sigma ^ 2 / 2) * iteratedDeriv 2 (fourthOrderHomogeneousSol γ sigma P Q) x = 0 := by
    have h1 := hh_ode.1
    calc (1 - γ) * fourthOrderHomogeneousSol γ sigma P Q x -
          (γ * sigma ^ 2 / 2) * iteratedDeriv 2 (fourthOrderHomogeneousSol γ sigma P Q) x
        = (γ * sigma ^ 2 / 2) * ((2 * (1 - γ) / (γ * sigma ^ 2)) *
            fourthOrderHomogeneousSol γ sigma P Q x -
            iteratedDeriv 2 (fourthOrderHomogeneousSol γ sigma P Q) x) := by field_simp [hgs_ne]
      _ = 0 := by rw [h1, mul_zero]
  dsimp [u]
  rw [iteratedDeriv_two_add (contDiff_two_fourthOrderParticularSol hγ_pos hsigma α₀ hsum).contDiffAt
    hh_ode.2, mul_add, mul_add]; linarith

/-! ### Singular Steady-State Classification at $\gamma = 1$ (Appendix C, `sec:AppC`) -/

/-- Appendix C (`sec:AppC`, repaired `eq:aggdiff_ss_app2`): classification of bounded-support
steady states of the non-dimensionalised Laplace model (`eq:aggdiffnd`) in the singular case
$\gamma = 1$ on any connected component of $\{x \mid u(x) \neq 0\}$. -/
theorem laplace_steadyState_singular_classification {m a₀ : ℝ} {a b : ℕ → ℝ}
    (hm : 0 < m)
    (hsum : Summable (fun n : ℕ ↦ ((n + 1 : ℝ) * Real.pi) ^ 2 * (|a (n + 1)| + |b (n + 1)|)))
    {u : ℝ → ℝ} (hu_cont : Continuous u) (hu_int : Integrable u)
    (hu_c2 : ∀ x₀, u x₀ ≠ 0 → ContDiffOn ℝ 2 u (connectedComponentIn {x | u x ≠ 0} x₀))
    (hbdd : Bornology.IsBounded (Function.support u))
    (hss : ∃ C : ℝ, ∀ x : ℝ,
      u x * deriv (fun z ↦ u z - 1 * nonlocalConv (laplaceKernel m) u z -
        fourierLandscape a₀ a b z) x = C)
    {x₀ : ℝ} (hx₀ : u x₀ ≠ 0) :
    ∃ c P Q : ℝ, ∀ x ∈ connectedComponentIn {x | u x ≠ 0} x₀,
      u x = fourierLandscape a₀ a b x - (1 / 2) * m ^ 2 * c * x ^ 2 -
        m ^ 2 * singularAntiderivB P Q a₀ a b x := by
  obtain ⟨c, hode_u⟩ :=
    laplace_steadyState_component_ode hm hsum hu_cont hu_int hu_c2 hbdd hss hx₀
  let q : ℝ → ℝ := fun z ↦ 0 + 0 * z + (1 / 2) * m ^ 2 * c * z ^ 2
  let u₀ : ℝ → ℝ := fun z ↦
    fourierLandscape a₀ a b z - q z - m ^ 2 * singularAntiderivB 0 0 a₀ a b z
  have hB_c2 : ContDiff ℝ 2 (singularAntiderivB 0 0 a₀ a b) :=
    contDiff_two_singularAntiderivB 0 0 a₀ hsum
  have hq_c2 : ContDiff ℝ 2 (fun z ↦ 0 + 0 * z + (1 / 2) * m ^ 2 * c * z ^ 2) :=
    contDiff_two_quad 0 0 ((1 / 2) * m ^ 2 * c)
  have hu₀_c2 : ContDiff ℝ 2 u₀ := ((contDiff_two_fourierLandscape hsum).sub hq_c2).sub
    (contDiff_two_const_mul (m ^ 2) hB_c2)
  obtain ⟨P₀, Q₀, hPQ⟩ := affine_shift_of_iteratedDeriv_two_eq
    ((isOpen_ne.preimage hu_cont).connectedComponentIn)
    (isConnected_connectedComponentIn_iff.mpr hx₀) (hu_c2 x₀ hx₀) hu₀_c2 fun x hx ↦ by
      have hux := hode_u x hx; dsimp only [u₀]
      rw [iteratedDeriv_two_sub ((contDiff_two_fourierLandscape hsum).contDiffAt.sub
            hq_c2.contDiffAt) (contDiffAt_two_const_mul (m ^ 2) hB_c2.contDiffAt),
        iteratedDeriv_two_sub (contDiff_two_fourierLandscape hsum).contDiffAt hq_c2.contDiffAt,
        iteratedDeriv_two_quad, iteratedDeriv_two_const_mul (m ^ 2) hB_c2.contDiffAt,
        iteratedDeriv_two_singularAntiderivB 0 0 a₀ hsum x]; linarith
  have hm_ne : m ^ 2 ≠ 0 := (sq_pos_of_pos hm).ne'
  refine ⟨c, -P₀ / m ^ 2, -Q₀ / m ^ 2, fun x hx ↦ ?_⟩
  have hyx := hPQ x hx; dsimp [u₀, q] at hyx; rw [singularAntiderivB_shift] at hyx ⊢
  have hcancel : m ^ 2 * (-P₀ / m ^ 2 + -Q₀ / m ^ 2 * x) = -(P₀ + Q₀ * x) := by
    field_simp [hm_ne]; ring
  linarith

/-- Appendix C (`sec:AppC`, repaired `eq:adfo2_ssz2_app`): classification of bounded-support
steady states of the non-dimensionalised fourth-order model (`eq:adfond`) in the singular case
$\gamma = 1$ on any connected component of $\{x \mid u(x) \neq 0\}$. -/
theorem fourthOrder_steadyState_singular_classification {sigma a₀ : ℝ} {a b : ℕ → ℝ}
    (hsigma : 0 < sigma)
    (hsum : Summable (fun n : ℕ ↦ ((n + 1 : ℝ) * Real.pi) ^ 2 * (|a (n + 1)| + |b (n + 1)|)))
    {u : ℝ → ℝ} (hu_cont : Continuous u)
    (hu_c3 : ∀ x₀, u x₀ ≠ 0 → ContDiffOn ℝ 3 u (connectedComponentIn {x | u x ≠ 0} x₀))
    (hbdd : Bornology.IsBounded (Function.support u))
    (hss : ∃ C : ℝ, ∀ x : ℝ,
      u x * deriv (fun z ↦ (1 - 1) * u z - (1 * sigma ^ 2 / 2) * iteratedDeriv 2 u z -
        fourierLandscape a₀ a b z) x = C)
    {x₀ : ℝ} (hx₀ : u x₀ ≠ 0) :
    ∃ c P Q : ℝ, ∀ x ∈ connectedComponentIn {x | u x ≠ 0} x₀,
      u x = -(2 / sigma ^ 2) * ((c / 2) * x ^ 2 + singularAntiderivB P Q a₀ a b x) := by
  obtain ⟨c, hode_u⟩ := fourthOrder_steadyState_component_ode hsum hu_cont hu_c3 hbdd hss hx₀
  have hs_ne : sigma ^ 2 ≠ 0 := (sq_pos_of_pos hsigma).ne'
  let q : ℝ → ℝ := fun z ↦ 0 + 0 * z + (c / 2) * z ^ 2
  let u₀ : ℝ → ℝ := fun z ↦ -(2 / sigma ^ 2) * (q z + singularAntiderivB 0 0 a₀ a b z)
  have hB_c2 : ContDiff ℝ 2 (singularAntiderivB 0 0 a₀ a b) :=
    contDiff_two_singularAntiderivB 0 0 a₀ hsum
  have hq_c2 : ContDiff ℝ 2 (fun z ↦ 0 + 0 * z + (c / 2) * z ^ 2) := contDiff_two_quad 0 0 (c / 2)
  have hu₀_c2 : ContDiff ℝ 2 u₀ := contDiff_two_const_mul (-(2 / sigma ^ 2)) (hq_c2.add hB_c2)
  obtain ⟨P₀, Q₀, hPQ⟩ := affine_shift_of_iteratedDeriv_two_eq
    ((isOpen_ne.preimage hu_cont).connectedComponentIn)
    (isConnected_connectedComponentIn_iff.mpr hx₀) ((hu_c3 x₀ hx₀).of_le (by decide)) hu₀_c2
    fun x hx ↦ by
      have hux := hode_u x hx
      have hu_d2 : iteratedDeriv 2 u x = -(2 / sigma ^ 2) * (c + fourierLandscape a₀ a b x) := by
        have h1 : -(sigma ^ 2 / 2) * iteratedDeriv 2 u x = c + fourierLandscape a₀ a b x := by
          linarith
        calc iteratedDeriv 2 u x = -(2 / sigma ^ 2) * (-(sigma ^ 2 / 2) * iteratedDeriv 2 u x) := by
              field_simp [hs_ne]
          _ = -(2 / sigma ^ 2) * (c + fourierLandscape a₀ a b x) := by rw [h1]
      dsimp only [u₀]
      rw [iteratedDeriv_two_const_mul (-(2 / sigma ^ 2)) (hq_c2.contDiffAt.add hB_c2.contDiffAt),
        iteratedDeriv_two_add hq_c2.contDiffAt hB_c2.contDiffAt,
        iteratedDeriv_two_quad, iteratedDeriv_two_singularAntiderivB 0 0 a₀ hsum x]; linarith
  refine ⟨c, -(sigma ^ 2 / 2) * P₀, -(sigma ^ 2 / 2) * Q₀, fun x hx ↦ ?_⟩
  have hyx := hPQ x hx; dsimp [u₀, q] at hyx; rw [singularAntiderivB_shift] at hyx ⊢
  have hcancel : -(2 / sigma ^ 2) * (-(sigma ^ 2 / 2) * P₀ + -(sigma ^ 2 / 2) * Q₀ * x) =
      P₀ + Q₀ * x := by field_simp [hs_ne]; ring
  linarith

/-! ### Linear-Diffusion Aggregation-Diffusion Model and Steady-State Balance (Section 5) -/

/-- Linear-diffusion ($k = 1$) aggregation-diffusion PDE (`eq:aggdiff_lin`):
$\partial_t u = D \partial_x^2 u -
\partial_x[u(\gamma \partial_x(K \ast u) + \partial_x A)]$. -/
def IsLinearDiffAggDiffSol (D γ : ℝ) (K A : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t : ℝ,
    deriv (fun s ↦ u x s) t =
      D * iteratedDeriv 2 (fun y ↦ u y t) x -
      deriv (fun y ↦ u y t *
        (γ * deriv (nonlocalConv K (fun z ↦ u z t)) y + deriv A y)) x

/-- Section 5 steady-state logarithmic balance (`eq:aggdiff_ss_lin2`): for a continuous,
bounded-support steady state $u_\ast$ of the linear-diffusion model (`eq:aggdiff_lin`), on any
connected component $U$ of $\{x \mid u_\ast(x) > 0\}$ where
$\ln(u_\ast) - \gamma(K \ast u_\ast) - A$ is differentiable, there exists $c \in \mathbb{R}$
such that $c + A(x) = \ln(u_\ast(x)) - \gamma(K \ast u_\ast)(x)$ for all $x \in U$. -/
theorem linearDiff_steadyState_log_const {γ : ℝ} {K A u : ℝ → ℝ}
    (hu_cont : Continuous u) (hbdd : Bornology.IsBounded (Function.support u))
    (hss : ∃ C : ℝ, ∀ x : ℝ,
      u x * deriv (fun z ↦ Real.log (u z) - γ * nonlocalConv K u z - A z) x = C)
    {x₀ : ℝ} (hx₀ : 0 < u x₀)
    (hg_diff : DifferentiableOn ℝ (fun z ↦ Real.log (u z) - γ * nonlocalConv K u z - A z)
      (connectedComponentIn {x | 0 < u x} x₀)) :
    ∃ c : ℝ, ∀ x ∈ connectedComponentIn {x | 0 < u x} x₀,
      c + A x = Real.log (u x) - γ * nonlocalConv K u x := by
  let g : ℝ → ℝ := fun z ↦ Real.log (u z) - γ * nonlocalConv K u z - A z
  let S : Set ℝ := {x | 0 < u x}
  let U : Set ℝ := connectedComponentIn S x₀
  have hS_open : IsOpen S := isOpen_lt continuous_const hu_cont
  have hU_open : IsOpen U := hS_open.connectedComponentIn
  have hflux : ∀ x : ℝ, u x * deriv g x = 0 := flux_const_eq_zero_of_isBounded_support hss hbdd
  refine ⟨g x₀, fun x hx ↦ ?_⟩
  have hgx : g x = g x₀ := eq_on_of_isConnected_hasDerivAt_zero hU_open
    (isConnected_connectedComponentIn_iff.mpr hx₀)
    (fun z hz ↦ by
      have hdz : deriv g z = 0 :=
        (mul_eq_zero.mp (hflux z)).resolve_left (connectedComponentIn_subset S x₀ hz).ne'
      rw [← hdz]
      exact (hg_diff.differentiableAt (hU_open.mem_nhds hz)).hasDerivAt)
    (mem_connectedComponentIn hx₀) hx
  dsimp [g] at hgx; linarith

end

end Papers.arxiv_2409_10147
