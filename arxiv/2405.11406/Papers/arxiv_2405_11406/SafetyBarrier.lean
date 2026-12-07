module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingdong Zhang, Luan Yang, Qunxi Zhu, Wei
   Lin, "FESSNC: Fast Exponentially Stable and Safe Neural Controller", arXiv:2405.11406,
   https://arxiv.org/abs/2405.11406. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticCalculus.MultidimIto
public import Papers.arxiv_2405_11406.Defs
public import Papers.arxiv_2405_11406.ExponentialStability

import PaperLib.Probability.StochasticCalculus.ItoFormula.MultiItoProcess.LocalizedFormula
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Probability.Process.HittingTime

/-!
# Stochastic Zeroing Barrier Functions: Counterexample and Itô-Corrected Safety (`arXiv:2405.11406`)

Genuine-carrier counterexample to the unadjusted stochastic zeroing-barrier safety theorem on
`EuclideanSpace ℝ (Fin 1)`, sharp Itô-corrected stochastic zeroing-barrier safety theorem on
`EuclideanSpace ℝ (Fin d)` via logarithmic barrier Lyapunov functions and hitting-time
localization, and quadratic-decay / tangent-diffusion corollaries (`arXiv:2405.11406`, Section 4.1
and Appendix A.1.4).

## Main declarations
- **Counterexamples to unadjusted ZBF safety & class-`K` linear bound**:
  `counterexample_thm3_unadjusted_zbf`, `exists_odeIsClassK_not_linear_bound`.
- **Repaired Itô-corrected ZBF safety**: `stochastic_zbf_safety_ito_corrected`,
  `stochastic_zbf_trajectory_pos_of_ito_corrected`, `stochastic_zbf_safety_of_isClassKOn`.
- **Quadratic-decay and tangent-diffusion corollaries & joint trajectory theorem**:
  `stochastic_zbf_safety_of_quadratic_diffusion_bound`,
  `stochastic_zbf_safety_of_tangent_diffusion`,
  `controlled_sde_safe_and_expStable_of_ito_corrected`,
  `itoApproxSafetyProj_isSafeControlLaw`.

## Source correspondence
Anchored to `main.tex` (`arXiv:2405.11406`): Section 2.3
(Definition 2.2), Section 4.1 (Theorem 4.1), and Appendix A.1.4
(Proof of Theorem 4.1).

## Formalization notes
In `arXiv:2405.11406v1`, Theorem 4.1 states only `ℒ_u h(x) ≥ -α(h(x))` without accounting for
the `-‖(g(x))ᵀ ∇ h(x)‖² / (2 h(x))` Itô correction in `d(log h(X_t))`, and Appendix A.1.4 assumes
unconditionally (`main.tex:844-845`) that every class-`K` function satisfies `α(s) ≤ K_M s` near `0`
(certified false for `s ↦ √(max 0 s)` in `exists_odeIsClassK_not_linear_bound`) and applies Itô's
lemma to `h(X_t)` on the random event `B`. On `EuclideanSpace ℝ (Fin 1)` with `h(x) = 1 - ‖x‖²`
and `g(x) = [x]`, `counterexample_thm3_unadjusted_zbf` certifies that a smooth controller satisfying
`ℒ_u h(x) ≥ -h(x)` exits `safeRegion h` with positive probability.
`stochastic_zbf_safety_ito_corrected` (together with `stochastic_zbf_safety_of_isClassKOn` for
bounded-range local `IsClassKOn` barriers) proves the sharp repaired safety theorem with the
missing Itô quadratic-variation term, and `stochastic_zbf_safety_of_tangent_diffusion` recovers
the unadjusted condition when `(g x)ᵀ ∇ h(x) = 0` or `‖(g x)ᵀ ∇ h(x)‖² ≤ 2 γ (h x)²` on
`{h > 0}`.
-/

public section

namespace Papers.arxiv_2405_11406

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability Topology
open scoped ENNReal Gradient Matrix NNReal RealInnerProductSpace

/-! ### 1. Genuine-carrier counterexample to the unadjusted ZBF safety claim (`Section 4.1`) -/

section UnadjustedCounterexample

/-- **Counterexample to the unadjusted stochastic zeroing-barrier safety theorem**: on
`EuclideanSpace ℝ (Fin 1)` and `MultiWienerSpace (Fin 1)` with unstable linear drift
`f(x) = (5/2) x`, equilibrium diffusion `g(x) = [x]`, compact safe region
`safeRegion h = closedBall 0 1` (`h(x) = 1 - ‖x‖²`), linear class-`K` function `α(s) = s`, and
globally Lipschitz feedback `u(x) = -3 x`, `u` satisfies `IsSafeController f g h α (safeRegion h) u`
(with `ℒ_u h = 0` everywhere), yet the trajectory from `x₀ = (1/2) e₀ ∈ interior (safeRegion h)`
exits `safeRegion h` at `t = 1` with strictly positive probability. -/
theorem counterexample_thm3_unadjusted_zbf :
    let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦ (5 / 2 : ℝ) • x
    let g : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ :=
      fun x ↦ Matrix.of fun _ _ ↦ x 0
    let h : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 1 - ‖x‖ ^ 2
    let α : ℝ → ℝ := id
    let u : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦ (-3 : ℝ) • x
    let x₀ : EuclideanSpace ℝ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ (1 / 2 : ℝ)
    let X : ℝ≥0 → MultiWienerSpace (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      geomBrownianProcess (-1 / 2) 1 (1 / 2)
    IsEquilibrium f g 0 ∧
      safeRegion h = Metric.closedBall 0 1 ∧
      x₀ ∈ interior (safeRegion h) ∧
      ContDiff ℝ 2 h ∧
      ODE.IsClassK α ∧
      u 0 = 0 ∧
      IsSafeController f g h α (safeRegion h) u ∧
      IsControlledSDESolution f u g (fun _ ↦ x₀) X ∧
      0 < multiWienerMeasure (Fin 1) {ω | X 1 ω ∉ safeRegion h} ∧
      ¬ IsSafeTrajectory h X ∧
      ¬ IsSafeControlLaw f g h u := by
  intro f g h α u x₀ X
  have hEq : IsEquilibrium f g 0 := by
    rw [isEquilibrium_iff]; refine ⟨by simp [f], ?_⟩; ext i j; simp [g]
  have hsafe_eq : safeRegion h = Metric.closedBall 0 1 := by
    ext x; rw [mem_safeRegion_iff, Metric.mem_closedBall, dist_zero_right]; dsimp only [h]
    exact ⟨fun hx ↦ by nlinarith [norm_nonneg x], fun hx ↦ by nlinarith [norm_nonneg x]⟩
  have hh_cd : ContDiff ℝ 2 h := contDiff_const.sub (contDiff_norm_sq ℝ)
  have hx₀_int : x₀ ∈ interior (safeRegion h) := by
    refine safeStrictRegion_subset_interior_safeRegion hh_cd.continuous ?_
    rw [mem_safeStrictRegion_iff]
    have hx₀_sq : ‖x₀‖ ^ 2 = (1 / 4 : ℝ) := by
      rw [EuclideanSpace.norm_sq_eq]; simp [x₀]; norm_num
    dsimp only [h]; linarith
  have hα : ODE.IsClassK α := ODE.isClassK_id
  have hL_zero : ∀ x : EuclideanSpace ℝ (Fin 1), derivativeOperator f g u h x = 0 := by
    intro x
    have hgrad : ∇ h x = (-2 : ℝ) • x := by
      have h1 : h = fun y : EuclideanSpace ℝ (Fin 1) ↦ (-2 : ℝ) / 2 * ‖y‖ ^ 2 + 1 := by
        ext y; dsimp only [h]; ring
      rw [h1]; exact TauCeti.gradient_mul_norm_sq_add (-2 : ℝ) (1 : ℝ) x
    have hhess : hessianMatrix h x = (-2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      have hfn : fderiv ℝ h = ⇑((-2 : ℝ) • innerSL ℝ (E := EuclideanSpace ℝ (Fin 1))) := by
        ext y z
        have hdiff : DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin 1) ↦ ‖w‖ ^ 2) y :=
          (contDiff_norm_sq ℝ (n := (2 : ℕ)) (E := EuclideanSpace ℝ (Fin 1))).differentiable
            (by norm_num) y
        have hdf := (hasFDerivAt_const (1 : ℝ) y).sub hdiff.hasFDerivAt
        change HasFDerivAt h (0 - fderiv ℝ (fun w ↦ ‖w‖ ^ 2) y) y at hdf
        rw [hdf.fderiv, fderiv_norm_sq_apply, zero_sub, neg_apply, smul_apply,
          innerSL_apply_apply, smul_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]; ring
      ext i j; fin_cases i; fin_cases j
      rw [hessianMatrix_apply, hfn, ContinuousLinearMap.fderiv, smul_apply, smul_apply,
        innerSL_apply_apply, real_inner_self_eq_norm_sq, PiLp.norm_single]; simp
    have hnorm : ‖x‖ ^ 2 = x 0 * x 0 := by rw [EuclideanSpace.norm_sq_eq]; simp [sq]
    rw [derivativeOperator_apply, controlledDrift_apply, hgrad, hhess]
    simp only [f, u, g, PiLp.inner_apply, Pi.add_apply, Pi.smul_apply, WithLp.ofLp_add,
      WithLp.ofLp_smul, smul_eq_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.trace,
      Matrix.diag_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial]
    linarith [hnorm]
  have hctrl : IsSafeController f g h α (safeRegion h) u := by
    rw [isSafeController_iff]; refine ⟨⟨3, fun x _ y _ ↦ ?_⟩, fun x hx ↦ ?_⟩
    · rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm,
        show u x - u y = (-3 : ℝ) • (x - y) by simp [u, smul_sub],
        norm_smul, Real.norm_eq_abs, show |(-3 : ℝ)| = (3 : ℝ) by norm_num]
      exact le_of_eq (by simp [ENNReal.ofReal_mul])
    · rw [hL_zero x, neg_zero, zero_sub, neg_nonpos]; exact (mem_safeRegion_iff h x).mp hx
  have hsol : IsControlledSDESolution f u g (fun _ ↦ x₀) X := by
    have hraw := isControlledSDESolution_geomBrownianProcess (-1 / 2 : ℝ) (1 : ℝ) (1 / 2 : ℝ)
    rw [isControlledSDESolution_iff] at hraw ⊢
    have hcd : controlledDrift f u = fun y : EuclideanSpace ℝ (Fin 1) ↦ (-1 / 2 : ℝ) • y := by
      ext y j; rw [controlledDrift_apply]; dsimp only [f, u]; simp; ring
    have hg1 : g = fun y : EuclideanSpace ℝ (Fin 1) ↦ Matrix.of fun _ _ ↦ (1 : ℝ) * y 0 := by
      ext y j k; simp [g]
    exact ⟨hraw.1, fun i ↦ by simpa only [hcd, hg1, controlledDrift_zero] using hraw.2 i⟩
  have hpos_exit : 0 < multiWienerMeasure (Fin 1) {ω | X 1 ω ∉ safeRegion h} := by
    refine (geomBrownian_prob_gt_pos (a := -1 / 2) (b := 1) (x₀ := 1 / 2)
      (by norm_num) one_ne_zero (t := 1) zero_lt_one (M := 1) zero_lt_one).trans_le
      (measure_mono fun ω hω ↦ ?_)
    rw [mem_ofPred_eq, mem_safeRegion_iff]; dsimp only [h]
    have hge : (1 : ℝ) < ‖X 1 ω‖ :=
      (lt_of_lt_of_le hω (le_abs_self _)).trans_le
        (by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le (X 1 ω) 0)
    nlinarith [norm_nonneg (X 1 ω)]
  have hnot_traj : ¬ IsSafeTrajectory h X := fun hsafe ↦ by
    rw [isSafeTrajectory_iff] at hsafe
    have hae : ∀ᵐ ω ∂(multiWienerMeasure (Fin 1)), ω ∉ {ω | X 1 ω ∉ safeRegion h} :=
      hsafe.mono fun ω hω ↦ by simp only [mem_ofPred_eq, not_not]; exact hω 1
    rw [ae_iff] at hae
    exact hpos_exit.ne' (by convert hae using 2; ext ω; exact (not_not).symm)
  exact ⟨hEq, hsafe_eq, hx₀_int, hh_cd, hα, by simp [u], hctrl, hsol, hpos_exit, hnot_traj,
    fun hlaw ↦ hnot_traj ((isSafeControlLaw_iff f g h u).mp hlaw x₀ hx₀_int X hsol)⟩

/-- **Class-`K` linear-bound discrepancy (`main.tex:844-845`)**: `α(s) = √(max 0 s)` belongs to both
canonical `ODE.IsClassK` and `IsClassKOn α a` for all `a > 0`, yet fails every linear upper bound
`α(s) ≤ K * s` on `[0, 1]`. -/
theorem exists_odeIsClassK_not_linear_bound :
    let α : ℝ → ℝ := fun s ↦ Real.sqrt (max 0 s)
    ODE.IsClassK α ∧ (∀ a > (0 : ℝ), IsClassKOn α a) ∧
      ¬ (∀ R > (0 : ℝ), ∃ K > (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) R, α s ≤ K * s) := by
  intro α
  have hK : ODE.IsClassK α := by
    refine ⟨((continuous_const.max continuous_id).sqrt).continuousOn, by simp [α],
      fun a ha b _ hab ↦ ?_⟩
    dsimp only [α]
    rw [max_eq_right ha, max_eq_right (le_trans ha hab.le)]
    exact Real.sqrt_lt_sqrt ha hab
  refine ⟨hK, fun _ ha ↦ isClassKOn_of_odeIsClassK hK ha, fun hlin ↦ ?_⟩
  obtain ⟨K, hKpos, hbd⟩ := hlin 1 zero_lt_one
  set s : ℝ := (1 / (K + 1)) ^ 2
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 := by
    dsimp only [s]; rw [sq_le_one_iff_abs_le_one, abs_of_pos (by positivity)]
    exact (div_le_one (by linarith)).mpr (by linarith)
  have hle := hbd s ⟨hs0.le, hs1⟩
  have hsqrt : α s = 1 / (K + 1) := by
    dsimp only [α, s]; rw [max_eq_right hs0.le, Real.sqrt_sq (by positivity)]
  rw [hsqrt] at hle
  have hmul : 1 / (K + 1) ≤ K * (1 / (K + 1)) ^ 2 := hle
  have hlt : K * (1 / (K + 1)) ^ 2 < 1 / (K + 1) := by
    have hp : 0 < K + 1 := by linarith
    have h1 : K / (K + 1) ^ 2 < (K + 1) / (K + 1) ^ 2 :=
      div_lt_div_of_pos_right (by linarith) (sq_pos_of_pos hp)
    have h2 : (K + 1) / (K + 1) ^ 2 = 1 / (K + 1) := by field_simp [hp.ne']
    have h3 : K * (1 / (K + 1)) ^ 2 = K / (K + 1) ^ 2 := by field_simp [hp.ne']
    linarith
  linarith

end UnadjustedCounterexample

/-! ### 2. Repaired Itô-corrected stochastic zeroing-barrier safety theorem (`Section 4.1`) -/

section RepairedStochasticZBF

private lemma fderiv_log_barrier_apply {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hh : DifferentiableAt ℝ h x) (hx : 0 < h x) (H : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y ↦ Real.log H - Real.log (h y)) x v = -(h x)⁻¹ * fderiv ℝ h x v := by
  have hf : HasFDerivAt (fun y ↦ Real.log H - Real.log (h y)) (-((h x)⁻¹ • fderiv ℝ h x)) x :=
    (hh.hasFDerivAt.log hx.ne').const_sub (Real.log H)
  rw [hf.fderiv]; simp [smul_eq_mul]

private lemma fderiv2_log_barrier_apply {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hh : ContDiffAt ℝ 2 h x) (hx : 0 < h x) (H : ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fderiv ℝ (fun y ↦ Real.log H - Real.log (h y))) x u v =
      (h x)⁻¹ ^ 2 * (fderiv ℝ h x u * fderiv ℝ h x v) -
        (h x)⁻¹ * fderiv ℝ (fderiv ℝ h) x u v := by
  have hev_eq : fderiv ℝ (fun y ↦ Real.log H - Real.log (h y)) =ᶠ[𝓝 x]
      fun y ↦ -(h y)⁻¹ • fderiv ℝ h y := by
    filter_upwards [hh.continuousAt.eventually (Ioi_mem_nhds hx), hh.eventually (by norm_num)]
      with y hy hcy
    ext w; rw [fderiv_log_barrier_apply (hcy.differentiableAt (by norm_num)) hy H w]
    simp [smul_eq_mul]
  have hd_h : HasFDerivAt h (fderiv ℝ h x) x := (hh.differentiableAt (by norm_num)).hasFDerivAt
  have hd_inv : HasFDerivAt (fun y ↦ -(h y)⁻¹) ((h x)⁻¹ ^ 2 • fderiv ℝ h x) x := by
    rw [show (h x)⁻¹ ^ 2 • fderiv ℝ h x =
        -((ContinuousLinearMap.toSpanSingleton ℝ (-(h x ^ 2)⁻¹)).comp (fderiv ℝ h x)) by
      ext w; simp [inv_pow, mul_comm]]
    exact ((hasFDerivAt_inv (𝕜 := ℝ) hx.ne').comp x hd_h).neg
  have hd_smul : HasFDerivAt (fun y ↦ -(h y)⁻¹ • fderiv ℝ h y)
      (-(h x)⁻¹ • fderiv ℝ (fderiv ℝ h) x +
        ((h x)⁻¹ ^ 2 • fderiv ℝ h x).smulRight (fderiv ℝ h x)) x :=
    hd_inv.smul ((hh.fderiv_right (m := 1) le_rfl).differentiableAt (by norm_num)).hasFDerivAt
  rw [hev_eq.fderiv_eq, hd_smul.fderiv]
  simp [ContinuousLinearMap.smulRight_apply, smul_eq_mul]; ring

private lemma derivativeOperator_log_barrier {d r : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {h : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hh : ContDiffAt ℝ 2 h x) (hx : 0 < h x) (H : ℝ) :
    derivativeOperator f g u (fun y ↦ Real.log H - Real.log (h y)) x =
      (h x)⁻¹ * (-derivativeOperator f g u h x +
        (1 / (2 * h x)) * ∑ k : Fin r, (∑ i : Fin d, ∇ h x i * g x i k) ^ 2) := by
  have hgrad_coord (i : Fin d) : ∇ h x i = fderiv ℝ h x (EuclideanSpace.single i 1) := by
    have h1 := inner_gradient_left (𝕜 := ℝ) (f := h) (x := x) (y := EuclideanSpace.single i 1)
    rw [PiLp.inner_apply] at h1; simpa [PiLp.single_apply] using h1
  rw [derivativeOperator_eq_coord_sum, derivativeOperator_eq_coord_sum]
  simp_rw [fderiv_log_barrier_apply (hh.differentiableAt (by norm_num)) hx H,
    fderiv2_log_barrier_apply hh hx H]
  have hquad :
      (∑ i : Fin d, ∑ j : Fin d,
        (fderiv ℝ h x (EuclideanSpace.single i 1) * fderiv ℝ h x (EuclideanSpace.single j 1)) *
          ∑ k : Fin r, g x i k * g x j k) =
      ∑ k : Fin r, (∑ i : Fin d, ∇ h x i * g x i k) ^ 2 := by
    calc (∑ i : Fin d, ∑ j : Fin d,
          (fderiv ℝ h x (EuclideanSpace.single i 1) * fderiv ℝ h x (EuclideanSpace.single j 1)) *
            ∑ k : Fin r, g x i k * g x j k)
        = ∑ i : Fin d, ∑ k : Fin r, ∑ j : Fin d,
            (fderiv ℝ h x (EuclideanSpace.single i 1) * g x i k) *
              (fderiv ℝ h x (EuclideanSpace.single j 1) * g x j k) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ k : Fin r, ∑ i : Fin d, ∑ j : Fin d,
            (fderiv ℝ h x (EuclideanSpace.single i 1) * g x i k) *
              (fderiv ℝ h x (EuclideanSpace.single j 1) * g x j k) := Finset.sum_comm
      _ = ∑ k : Fin r, (∑ i : Fin d, ∇ h x i * g x i k) ^ 2 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp_rw [hgrad_coord, sq, Finset.sum_mul, Finset.mul_sum]
  have hsum1 : (∑ i : Fin d, (-(h x)⁻¹ * fderiv ℝ h x (EuclideanSpace.single i 1)) *
      controlledDrift f u x i) = -(h x)⁻¹ * ∑ i : Fin d,
        fderiv ℝ h x (EuclideanSpace.single i 1) * controlledDrift f u x i := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hsum2 : (∑ i : Fin d, ∑ j : Fin d,
      ((h x)⁻¹ ^ 2 * (fderiv ℝ h x (EuclideanSpace.single i 1) *
        fderiv ℝ h x (EuclideanSpace.single j 1)) -
        (h x)⁻¹ * fderiv ℝ (fderiv ℝ h) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) *
      ∑ k : Fin r, g x i k * g x j k) =
      (h x)⁻¹ ^ 2 * ∑ k : Fin r, (∑ i : Fin d, ∇ h x i * g x i k) ^ 2 -
        (h x)⁻¹ * ∑ i : Fin d, ∑ j : Fin d,
          fderiv ℝ (fderiv ℝ h) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) *
            ∑ k : Fin r, g x i k * g x j k := by
    simp_rw [sub_mul, Finset.sum_sub_distrib]; congr 1
    · rw [← hquad, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum1, hsum2]; have hx0 : h x ≠ 0 := hx.ne'; field_simp; ring

private lemma exists_joint_localizing_bi_zbf {κ : Type*} [Fintype κ]
    {b : κ → ℝ≥0 → MultiWienerSpace κ → ℝ} (hb : ∀ k : κ,
      LocallyBrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (b k)) :
    ∃ σ : ℕ → MultiWienerSpace κ → WithTop ℝ≥0,
      IsLocalizingSequence (multiWienerFiltration κ) σ (multiWienerMeasure κ) ∧
      ∀ n : ℕ, ∀ k : κ, BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ)
        (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ σ n ω then b k t ω else 0) := by
  classical
  have ite_le_inf (H : ℝ≥0 → MultiWienerSpace κ → ℝ) (σ τ : MultiWienerSpace κ → WithTop ℝ≥0) :
      (fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ (σ ⊓ τ) ω then H t ω else 0) =
        fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then
          (if (t : WithTop ℝ≥0) ≤ σ ω then H t ω else 0) else 0 := by
    ext t ω; change (if (t : WithTop ℝ≥0) ≤ min (σ ω) (τ ω) then H t ω else 0) = _
    simp only [le_min_iff]; split_ifs <;> first | rfl | exact absurd ‹_› (by tauto)
  let ℱ := multiWienerFiltration κ; let P := multiWienerMeasure κ
  suffices h : ∀ s : Finset κ, ∃ σ : ℕ → MultiWienerSpace κ → WithTop ℝ≥0,
      IsLocalizingSequence ℱ σ P ∧ ∀ n : ℕ, ∀ k ∈ s, BrownianIntegrable ℱ P
        (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ σ n ω then b k t ω else 0) from
    (h Finset.univ).imp fun σ ⟨h1, h2⟩ ↦ ⟨h1, fun n k ↦ h2 n k (Finset.mem_univ k)⟩
  intro s; induction s using Finset.induction_on with
  | empty => exact ⟨fun _ _ ↦ ⊤, isLocalizingSequence_const_top ℱ P, fun _ _ hk ↦ by simp at hk⟩
  | insert j s' _ ih =>
    obtain ⟨σ', hσ'_loc, hσ'_bi⟩ := ih
    obtain ⟨τ, hτ_loc, -, -, hτ_bi⟩ := (hb j).exists_isLocalizingSequence_brownianIntegrable
    refine ⟨min τ σ', hτ_loc.min hσ'_loc, fun n k hk ↦ ?_⟩
    rcases Finset.mem_insert.mp hk with rfl | hks
    · change BrownianIntegrable ℱ P
        (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ (τ n ⊓ σ' n) ω then b k t ω else 0)
      rw [ite_le_inf (b k) (τ n) (σ' n)]; exact (hτ_bi n).ite_le (hσ'_loc.isStoppingTime n)
    · change BrownianIntegrable ℱ P
        (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ (τ n ⊓ σ' n) ω then b k t ω else 0)
      rw [inf_comm, ite_le_inf (b k) (σ' n) (τ n)]
      exact (hσ'_bi n k hks).ite_le (hτ_loc.isStoppingTime n)

private lemma ge_of_le_hittingAfter_Iic {Ω : Type*} {Y : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hY_cont : Continuous fun t ↦ Y t ω) (c : ℝ) (h0 : c ≤ Y 0 ω)
    {u : ℝ≥0} (hu : (u : WithTop ℝ≥0) ≤ hittingAfter Y (Iic c) 0 ω) : c ≤ Y u ω := by
  rcases eq_or_ne u 0 with rfl | hu0
  · exact h0
  · by_contra hlt; push Not at hlt
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff.mp
      ((hY_cont.tendsto u).eventually (Iio_mem_nhds hlt))
    let m := min (δ / 2) ((u : ℝ) / 2); let v : ℝ≥0 := ((u : ℝ) - m).toNNReal
    have hm_pos : 0 < m :=
      lt_min (half_pos hδ_pos) (half_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hu0)))
    have hv_coe : (v : ℝ) = (u : ℝ) - m :=
      Real.coe_toNNReal _ (by linarith [min_le_right (δ / 2) ((u : ℝ) / 2), u.coe_nonneg])
    have hv_dist : dist v u < δ := by
      rw [NNReal.dist_eq, hv_coe, show (u : ℝ) - m - u = -m by ring, abs_neg, abs_of_pos hm_pos]
      linarith [min_le_left (δ / 2) ((u : ℝ) / 2)]
    exact (WithTop.coe_lt_coe.mpr (by rw [← NNReal.coe_lt_coe, hv_coe]; linarith)).not_ge
      (hu.trans (hittingAfter_le_of_mem bot_le (hball hv_dist).le))

private lemma le_of_le_hittingAfter_Ici_zbf {Ω : Type*} {Y : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hY_cont : Continuous fun t ↦ Y t ω) (c : ℝ) (h0 : Y 0 ω ≤ c)
    {u : ℝ≥0} (hu : (u : WithTop ℝ≥0) ≤ hittingAfter Y (Ici c) 0 ω) : Y u ω ≤ c := by
  rcases eq_or_ne u 0 with rfl | hu0
  · exact h0
  · by_contra hgt; push Not at hgt
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff.mp
      ((hY_cont.tendsto u).eventually (Ioi_mem_nhds hgt))
    let m := min (δ / 2) ((u : ℝ) / 2); let v : ℝ≥0 := ((u : ℝ) - m).toNNReal
    have hm_pos : 0 < m :=
      lt_min (half_pos hδ_pos) (half_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hu0)))
    have hv_coe : (v : ℝ) = (u : ℝ) - m :=
      Real.coe_toNNReal _ (by linarith [min_le_right (δ / 2) ((u : ℝ) / 2), u.coe_nonneg])
    have hv_dist : dist v u < δ := by
      rw [NNReal.dist_eq, hv_coe, show (u : ℝ) - m - u = -m by ring, abs_neg, abs_of_pos hm_pos]
      linarith [min_le_left (δ / 2) ((u : ℝ) / 2)]
    exact (WithTop.coe_lt_coe.mpr (by rw [← NNReal.coe_lt_coe, hv_coe]; linarith)).not_ge
      (hu.trans (hittingAfter_le_of_mem bot_le (hball hv_dist).le))

/-- **Strict barrier positivity for Itô-corrected ZBFs**: if `h ∈ C²(ℝᵈ; ℝ)`, `α` has local
linear growth `α(s) ≤ K s` near `0`, and `x₀ ∈ safeStrictRegion h` (`h(x₀) > 0`), then under the
Itô-corrected zeroing-barrier inequality
`ℒ_u h(x) - (1 / (2 h(x))) ∑_k (∑_i ∂_i h(x) g_{ik}(x))² ≥ -α(h(x))` on `safeStrictRegion h`,
every controlled SDE solution started deterministically at `x₀` satisfies `h(X_t) > 0` for all
`t ≥ 0` almost surely. -/
theorem stochastic_zbf_trajectory_pos_of_ito_corrected {d r : ℕ}
    {f u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} {α : ℝ → ℝ}
    (hh : ContDiff ℝ 2 h)
    (hα_lin : ∀ R > (0 : ℝ), ∃ K > (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) R, α s ≤ K * s)
    (hZBF : ∀ x ∈ safeStrictRegion h,
      derivativeOperator f g u h x -
        (1 / (2 * h x)) * ∑ k : Fin r, (∑ i : Fin d, ∇ h x i * g x i k) ^ 2 ≥ -α (h x))
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ safeStrictRegion h)
    {X : ℝ≥0 → MultiWienerSpace (Fin r) → EuclideanSpace ℝ (Fin d)}
    (hX : IsControlledSDESolution f u g (fun _ ↦ x₀) X) :
    ∀ᵐ ω ∂(multiWienerMeasure (Fin r)), ∀ t : ℝ≥0, 0 < h (X t ω) := by
  classical
  let P := multiWienerMeasure (Fin r); let ℱ := multiWienerFiltration (Fin r)
  have hx₀_pos : 0 < h x₀ := (mem_safeStrictRegion_iff h x₀).mp hx₀
  let U : Set (EuclideanSpace ℝ (Fin d)) := {x | 0 < h x}
  have hU : IsOpen U := isOpen_lt continuous_const hh.continuous
  have hprob_ball_null (M : ℕ) (T : ℕ) (hM_norm : ‖x₀‖ < (M : ℝ)) :
      P {ω | (∃ t ≤ (T : ℝ≥0), h (X t ω) ≤ 0) ∧ ∀ s ≤ (T : ℝ≥0), ‖X s ω‖ < (M : ℝ)} = 0 := by
    let B_cpt : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 (M : ℝ)
    have hB_cpt : IsCompact B_cpt := isCompact_closedBall 0 (M : ℝ)
    let HM : ℝ := max 1 (sSup (h '' B_cpt)) + 1
    have hHM_ge_one : 1 < HM := by dsimp [HM]; linarith [le_max_left (1 : ℝ) (sSup (h '' B_cpt))]
    have hHM_pos : 0 < HM := zero_lt_one.trans hHM_ge_one
    have hh_le_HM : ∀ x ∈ B_cpt, h x ≤ HM - 1 := fun x hx ↦ by
      have hbdd : BddAbove (h '' B_cpt) := (hB_cpt.image hh.continuous).bddAbove
      exact (le_csSup hbdd (mem_image_of_mem h hx)).trans
        ((le_max_right (1 : ℝ) (sSup (h '' B_cpt))).trans (by dsimp [HM]; linarith))
    let R_M : ℝ := max 1 (HM - 1)
    have hRM_pos : 0 < R_M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    obtain ⟨KM, hKM_pos, hKM⟩ := hα_lin R_M hRM_pos
    let W : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Real.log HM - Real.log (h x)
    have hW_cd : ContDiffOn ℝ 2 W U :=
      contDiffOn_const.sub (hh.contDiffOn.log fun x hx ↦ ne_of_gt hx)
    have hW_meas : Measurable W :=
      measurable_const.sub (Real.measurable_log.comp hh.continuous.measurable)
    let τM : MultiWienerSpace (Fin r) → WithTop ℝ≥0 :=
      hittingAfter (fun t ω ↦ ‖X t ω‖) (Ici (M : ℝ)) 0
    have hτM_st : IsStoppingTime ℱ τM :=
      Adapted.isStoppingTime_hittingAfter_of_isClosed (fun t ↦ by
        let : MeasurableSpace (MultiWienerSpace (Fin r)) := ℱ t
        exact (hX.adapted t).norm) (fun ω ↦ (hX.continuous ω).norm) isClosed_Ici 0
    have h_exit_bound (ε : ℝ) (hε_pos : 0 < ε) (hε_lt : ε < h x₀) :
        Real.log (HM / ε) *
          P.real {ω | hittingAfter (fun t ω' ↦ h (X t ω')) (Iic ε) 0 ω ≤ ((T : ℝ≥0) : WithTop ℝ≥0) ∧
            ((T : ℝ≥0) : WithTop ℝ≥0) < τM ω} ≤
          Real.log (HM / h x₀) + KM * (T : ℝ) := by
      let τε : MultiWienerSpace (Fin r) → WithTop ℝ≥0 :=
        hittingAfter (fun t ω ↦ h (X t ω)) (Iic ε) 0
      have hτε_st : IsStoppingTime ℱ τε :=
        Adapted.isStoppingTime_hittingAfter_of_isClosed (fun t ↦ by
          let : MeasurableSpace (MultiWienerSpace (Fin r)) := ℱ t
          exact hh.continuous.measurable.comp (hX.adapted t))
          (fun ω ↦ hh.continuous.comp (hX.continuous ω)) isClosed_Iic 0
      let σ : MultiWienerSpace (Fin r) → WithTop ℝ≥0 := τε ⊓ τM
      have hσ_st : IsStoppingTime ℱ σ := hτε_st.min hτM_st
      have hX_good (ω : MultiWienerSpace (Fin r)) (h0 : X 0 ω = x₀)
          {t : ℝ≥0} (ht : (t : WithTop ℝ≥0) ≤ σ ω) :
          ε ≤ h (X t ω) ∧ ‖X t ω‖ ≤ (M : ℝ) :=
        ⟨ge_of_le_hittingAfter_Iic (Y := fun s ω' ↦ h (X s ω'))
            (hh.continuous.comp (hX.continuous ω)) ε (by simp only [h0]; exact hε_lt.le)
            (ht.trans inf_le_left),
          le_of_le_hittingAfter_Ici_zbf (Y := fun s ω' ↦ ‖X s ω'‖) (hX.continuous ω).norm
            (M : ℝ) (by simp only [h0]; exact hM_norm.le) (ht.trans inf_le_right)⟩
      have hXU : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ σ ω → X t ω ∈ U := by
        filter_upwards [hX.zero_ae_eq] with ω h0 t ht
        exact hε_pos.trans_le (hX_good ω h0 ht).1
      have hW_ito := hX.stoppedProcess_comp_contDiffOn hσ_st hU hW_cd hW_meas hXU
      obtain ⟨ρ, hρ_loc, hρ_bi⟩ :=
        exists_joint_localizing_bi_zbf hW_ito.locallyBrownianIntegrable_diff
      let Yn (n : ℕ) := MeasureTheory.stoppedProcess
        (MeasureTheory.stoppedProcess (fun t ω ↦ W (X t ω)) σ) (ρ n)
      have hYn_eq (n : ℕ) :
          Yn n = MeasureTheory.stoppedProcess (fun s ω ↦ W (X s ω)) (σ ⊓ ρ n) := by
        dsimp only [Yn]; rw [stoppedProcess_stoppedProcess, inf_comm]
      have hW_nn_ae : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ σ ω → 0 ≤ W (X t ω) := by
        filter_upwards [hX.zero_ae_eq] with ω h0 t ht
        obtain ⟨hpos, hnorm⟩ := hX_good ω h0 ht
        have hmemB : X t ω ∈ B_cpt := by rw [Metric.mem_closedBall, dist_zero_right]; exact hnorm
        have hleHM : h (X t ω) ≤ HM := (hh_le_HM _ hmemB).trans (by linarith)
        exact sub_nonneg.mpr (Real.log_le_log (hε_pos.trans_le hpos) hleHM)
      have hYn_nn_ae (n : ℕ) : ∀ᵐ ω ∂P, 0 ≤ Yn n (T : ℝ≥0) ω :=
        hW_nn_ae.mono fun ω hnn ↦ (hYn_eq n ▸ by
          by_cases hle : ((T : ℝ≥0) : WithTop ℝ≥0) ≤ (σ ⊓ ρ n) ω
          · rw [stoppedProcess_eq_of_le hle]; exact hnn T (hle.trans inf_le_left)
          · cases hst : (σ ⊓ ρ n) ω with
            | top => exact absurd (hst ▸ le_top) hle
            | coe u =>
              rw [stoppedProcess_eq_of_ge (lt_of_not_ge hle).le,
                show ((σ ⊓ ρ n) ω).untopA = u by rw [hst]; rfl]
              exact hnn u (hst ▸ inf_le_left))
      have hdrift_le (ω : MultiWienerSpace (Fin r)) (h0 : X 0 ω = x₀)
          {t : ℝ≥0} (ht : (t : WithTop ℝ≥0) ≤ σ ω) :
          derivativeOperator f g u W (X t ω) ≤ KM := by
        obtain ⟨hpos, hnorm⟩ := hX_good ω h0 ht
        have hx_pos : 0 < h (X t ω) := hε_pos.trans_le hpos
        have hmemB : X t ω ∈ B_cpt := by rw [Metric.mem_closedBall, dist_zero_right]; exact hnorm
        have hh_le_RM : h (X t ω) ≤ R_M := (hh_le_HM _ hmemB).trans (le_max_right _ _)
        rw [derivativeOperator_log_barrier f g u hh.contDiffAt hx_pos HM]
        have h1 : -derivativeOperator f g u h (X t ω) + (1 / (2 * h (X t ω))) *
            ∑ k : Fin r, (∑ i : Fin d, ∇ h (X t ω) i * g (X t ω) i k) ^ 2 ≤ α (h (X t ω)) := by
          linarith [hZBF (X t ω) ((mem_safeStrictRegion_iff h _).mpr hx_pos)]
        have h2 : α (h (X t ω)) ≤ KM * h (X t ω) := hKM _ ⟨hx_pos.le, hh_le_RM⟩
        calc (h (X t ω))⁻¹ * (-derivativeOperator f g u h (X t ω) + (1 / (2 * h (X t ω))) *
              ∑ k : Fin r, (∑ i : Fin d, ∇ h (X t ω) i * g (X t ω) i k) ^ 2)
            ≤ (h (X t ω))⁻¹ * (KM * h (X t ω)) :=
              mul_le_mul_of_nonneg_left (h1.trans h2) (inv_nonneg.mpr hx_pos.le)
          _ = KM := by field_simp [hx_pos.ne']
      have hYn_bdd_ae (n : ℕ) : ∀ᵐ ω ∂P,
          |Yn n (T : ℝ≥0) ω| ≤ max (Real.log (HM / ε)) (Real.log (HM / h x₀)) := by
        filter_upwards [hX.zero_ae_eq, hW_nn_ae] with ω h0 hnn
        rw [hYn_eq n]
        have heval_le (u : ℝ≥0) (hu : (u : WithTop ℝ≥0) ≤ σ ω) :
            |W (X u ω)| ≤ max (Real.log (HM / ε)) (Real.log (HM / h x₀)) := by
          rw [abs_of_nonneg (hnn u hu)]
          calc W (X u ω) = Real.log HM - Real.log (h (X u ω)) := rfl
            _ ≤ Real.log HM - Real.log ε :=
                sub_le_sub_left (Real.log_le_log hε_pos (hX_good ω h0 hu).1) _
            _ = Real.log (HM / ε) := (Real.log_div hHM_pos.ne' hε_pos.ne').symm
            _ ≤ max (Real.log (HM / ε)) (Real.log (HM / h x₀)) := le_max_left _ _
        by_cases hle : ((T : ℝ≥0) : WithTop ℝ≥0) ≤ (σ ⊓ ρ n) ω
        · rw [stoppedProcess_eq_of_le hle]; exact heval_le T (hle.trans inf_le_left)
        · cases hst : (σ ⊓ ρ n) ω with
          | top => exact absurd (hst ▸ le_top) hle
          | coe u =>
            rw [stoppedProcess_eq_of_ge (lt_of_not_ge hle).le,
              show ((σ ⊓ ρ n) ω).untopA = u by rw [hst]; rfl]
            exact heval_le u (hst ▸ inf_le_left)
      have hYn_int (n : ℕ) : Integrable (Yn n (T : ℝ≥0)) P :=
        (integrable_const (max (Real.log (HM / ε)) (Real.log (HM / h x₀)))).mono'
          (((hW_ito.stoppedProcess (hρ_loc.isStoppingTime n)).isStronglyPredictable_X
            |>.stronglyAdapted T).mono (ℱ.le T)).aestronglyMeasurable
          ((hYn_bdd_ae n).mono fun ω hbd ↦ by rwa [Real.norm_eq_abs])
      have hYn_int_le (n : ℕ) :
          ∫ ω, Yn n (T : ℝ≥0) ω ∂P ≤ Real.log (HM / h x₀) + KM * (T : ℝ) := by
        have hYn_proc := hW_ito.stoppedProcess (hρ_loc.isStoppingTime n)
        let an (s : ℝ≥0) (ω : MultiWienerSpace (Fin r)) : ℝ :=
          if (s : WithTop ℝ≥0) ≤ ρ n ω then
            (if (s : WithTop ℝ≥0) ≤ σ ω then derivativeOperator f g u W (X s ω) else 0) else 0
        let bn (k : Fin r) (s : ℝ≥0) (ω : MultiWienerSpace (Fin r)) : ℝ :=
          if (s : WithTop ℝ≥0) ≤ ρ n ω then
            (if (s : WithTop ℝ≥0) ≤ σ ω then
              ∑ i : Fin d, fderiv ℝ W (X s ω) (EuclideanSpace.single i 1) * g (X s ω) i k
            else 0) else 0
        have hW0_eq : W x₀ = Real.log (HM / h x₀) :=
          (Real.log_div hHM_pos.ne' hx₀_pos.ne').symm
        have hW0_int : Integrable (fun _ : MultiWienerSpace (Fin r) ↦ W x₀) P := integrable_const _
        have hWk (k : Fin r) := isFilteredPreBrownianReal_multiWienerCoord (κ := Fin r) k
        have hcW (k : Fin r) : ∀ᵐ ω ∂P, Continuous fun u ↦ multiWienerCoord k u ω :=
          .of_forall (continuous_multiWienerCoord k)
        have hmi_int : Integrable (multiItoIntegral bn (T : ℝ≥0)) P :=
          integrable_finsetSum Finset.univ fun k _ ↦
            ((hWk k).memLp_itoIntegral (hcW k) (hρ_bi n k) T).integrable one_le_two
        have hmi_zero : ∫ ω, multiItoIntegral bn (T : ℝ≥0) ω ∂P = 0 := by
          simp only [multiItoIntegral_apply]
          rw [integral_finsetSum Finset.univ fun k _ ↦
            ((hWk k).memLp_itoIntegral (hcW k) (hρ_bi n k) T).integrable one_le_two]
          exact Finset.sum_eq_zero fun k _ ↦
            (hWk k).integral_itoIntegral_eq_zero (hcW k) (hρ_bi n k) T
        have hae_rep : ∀ᵐ ω ∂P, Yn n (T : ℝ≥0) ω =
            W x₀ + (∫ s in Ioc 0 (T : ℝ≥0), an s ω ∂nnvolume) +
              multiItoIntegral bn (T : ℝ≥0) ω := by
          filter_upwards [hYn_proc.eq_indist.ae_eq_eval T,
            (multiWienerLocalItoIntegral_eq_multiItoIntegral (hρ_bi n)).ae_eq_eval T]
            with ω h1 hmi
          change Yn n (T : ℝ≥0) ω = W x₀ + (∫ s in Ioc 0 (T : ℝ≥0), an s ω ∂nnvolume) +
            multiWienerLocalItoIntegral bn (T : ℝ≥0) ω at h1
          rw [h1, hmi]
        have hdrift_int :
            Integrable (fun ω ↦ ∫ s in Ioc 0 (T : ℝ≥0), an s ω ∂nnvolume) P :=
          (((hYn_int n).sub hW0_int).sub hmi_int).congr (hae_rep.mono fun ω h ↦ by
            simp only [Pi.sub_apply]; linarith)
        have hdrift_le_all : ∀ᵐ ω ∂P,
            (∫ s in Ioc 0 (T : ℝ≥0), an s ω ∂nnvolume) ≤ KM * (T : ℝ) := by
          filter_upwards [hYn_proc.ae_integrableOn_drift, hX.zero_ae_eq] with ω hi h0
          have hconst_int : IntegrableOn (fun _ : ℝ≥0 ↦ KM) (Ioc 0 (T : ℝ≥0)) nnvolume :=
            integrableOn_const (hs := by rw [TauCeti.nnvolume_Ioc]; exact ENNReal.coe_ne_top)
          refine (setIntegral_mono_on (hi T) hconst_int measurableSet_Ioc fun s _ ↦ ?_).trans ?_
          · change (if (s : WithTop ℝ≥0) ≤ ρ n ω then
              (if (s : WithTop ℝ≥0) ≤ σ ω then derivativeOperator f g u W (X s ω) else 0)
              else 0) ≤ KM
            split_ifs with h1 h2; exacts [hdrift_le ω h0 h2, hKM_pos.le, hKM_pos.le]
          · rw [setIntegral_const, smul_eq_mul, Measure.real, TauCeti.nnvolume_Ioc, tsub_zero,
              ENNReal.coe_toReal, NNReal.coe_natCast, mul_comm]
        have hdrift_int_le :
            ∫ ω, (∫ s in Ioc 0 (T : ℝ≥0), an s ω ∂nnvolume) ∂P ≤ KM * (T : ℝ) :=
          (integral_mono_ae hdrift_int (integrable_const _) hdrift_le_all).trans_eq (by simp)
        have h1 : (∫ ω, (W x₀ + ∫ s in Ioc 0 (T : ℝ≥0), an s ω ∂nnvolume) +
              multiItoIntegral bn (T : ℝ≥0) ω ∂P) =
            (∫ ω, W x₀ + ∫ s in Ioc 0 (T : ℝ≥0), an s ω ∂nnvolume ∂P) +
              ∫ ω, multiItoIntegral bn (T : ℝ≥0) ω ∂P :=
          integral_add (hW0_int.add hdrift_int) hmi_int
        have h2 : (∫ ω, W x₀ + ∫ s in Ioc 0 (T : ℝ≥0), an s ω ∂nnvolume ∂P) =
            (∫ ω, W x₀ ∂P) + ∫ ω, (∫ s in Ioc 0 (T : ℝ≥0), an s ω ∂nnvolume) ∂P :=
          integral_add hW0_int hdrift_int
        rw [integral_congr_ae hae_rep, h1, h2, hmi_zero, add_zero, integral_const]
        simp only [smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul, hW0_eq]
        linarith
      let E : Set (MultiWienerSpace (Fin r)) :=
        {ω | τε ω ≤ ((T : ℝ≥0) : WithTop ℝ≥0) ∧ ((T : ℝ≥0) : WithTop ℝ≥0) < τM ω}
      have hE_m : MeasurableSet E := by
        rw [show E = {ω | τε ω ≤ ((T : ℝ≥0) : WithTop ℝ≥0)} ∩
            {ω | τM ω ≤ ((T : ℝ≥0) : WithTop ℝ≥0)}ᶜ by
          ext ω; simp only [E, mem_inter_iff, mem_compl_iff, mem_ofPred_eq, not_le]]
        exact (ℱ.le T _ (hτε_st.measurableSet_le T)).inter
          (ℱ.le T _ (hτM_st.measurableSet_le T)).compl
      have hlim_ge : ∀ᵐ ω ∂P,
          E.indicator (fun _ ↦ ENNReal.ofReal (Real.log (HM / ε))) ω ≤
            liminf (fun n ↦ ENNReal.ofReal (Yn n (T : ℝ≥0) ω)) atTop := by
        filter_upwards [hρ_loc.tendsto_top, hX.zero_ae_eq] with ω hρ_top h0
        obtain ⟨N, hN⟩ := eventually_atTop.mp
          (hρ_top.eventually (Ioi_mem_nhds (WithTop.coe_lt_top (T : ℝ≥0))))
        refine le_liminf_of_le (by isBoundedDefault) (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
        by_cases hωE : ω ∈ E
        · rw [Set.indicator_of_mem hωE]
          obtain ⟨u, hu_eq, _, hu_le⟩ := isClosed_Iic.exists_hittingAfter_eq
            (X := fun s ω' ↦ h (X s ω')) (hh.continuous.comp (hX.continuous ω))
            (ne_top_of_le_ne_top WithTop.coe_ne_top hωE.1)
          have hu_le_T : (u : WithTop ℝ≥0) ≤ ((T : ℝ≥0) : WithTop ℝ≥0) := hu_eq ▸ hωE.1
          have hσ_eq : σ ω = (u : WithTop ℝ≥0) := by
            change min (τε ω) (τM ω) = (u : WithTop ℝ≥0)
            rw [show τε ω = (u : WithTop ℝ≥0) from hu_eq,
              min_eq_left (hu_le_T.trans hωE.2.le)]
          have hmin_eq : (σ ⊓ ρ n) ω = (u : WithTop ℝ≥0) := by
            change min (σ ω) (ρ n ω) = (u : WithTop ℝ≥0)
            rw [hσ_eq, min_eq_left (hu_le_T.trans (hN n hn).le)]
          have hYn_val : Yn n (T : ℝ≥0) ω = W (X u ω) := by
            rw [hYn_eq n, stoppedProcess_eq_of_ge (hmin_eq ▸ hu_le_T),
              show ((σ ⊓ ρ n) ω).untopA = u by rw [hmin_eq]; rfl]
          rw [hYn_val]; refine ENNReal.ofReal_le_ofReal ?_
          rw [Real.log_div hHM_pos.ne' hε_pos.ne']
          exact sub_le_sub_left (Real.log_le_log (hε_pos.trans_le
            (hX_good ω h0 (hσ_eq ▸ le_rfl)).1) hu_le) _
        · rw [Set.indicator_of_notMem hωE]; exact bot_le
      have hmeas_Yn (n : ℕ) : Measurable (fun ω ↦ ENNReal.ofReal (Yn n (T : ℝ≥0) ω)) :=
        ENNReal.continuous_ofReal.measurable.comp
          (((hW_ito.stoppedProcess (hρ_loc.isStoppingTime n)).isStronglyPredictable_X
            |>.stronglyAdapted T |>.mono (ℱ.le T)).measurable)
      have hfatou :
          ENNReal.ofReal (Real.log (HM / ε)) * P E ≤
            ENNReal.ofReal (Real.log (HM / h x₀) + KM * (T : ℝ)) :=
        calc ENNReal.ofReal (Real.log (HM / ε)) * P E
            = ∫⁻ ω, E.indicator (fun _ ↦ ENNReal.ofReal (Real.log (HM / ε))) ω ∂P := by
              rw [lintegral_indicator hE_m, setLIntegral_const]
          _ ≤ ∫⁻ ω, liminf (fun n ↦ ENNReal.ofReal (Yn n (T : ℝ≥0) ω)) atTop ∂P :=
              lintegral_mono_ae hlim_ge
          _ ≤ liminf (fun n ↦ ∫⁻ ω, ENNReal.ofReal (Yn n (T : ℝ≥0) ω) ∂P) atTop :=
              lintegral_liminf_le hmeas_Yn
          _ ≤ ENNReal.ofReal (Real.log (HM / h x₀) + KM * (T : ℝ)) := by
              refine liminf_le_of_le (by isBoundedDefault) (fun b hb ↦ ?_)
              obtain ⟨n, hn⟩ := hb.exists; refine hn.trans ?_
              rw [← ofReal_integral_eq_lintegral_ofReal (hYn_int n) (hYn_nn_ae n)]
              exact ENNReal.ofReal_le_ofReal (hYn_int_le n)
      have hx0B : x₀ ∈ B_cpt := by rw [Metric.mem_closedBall, dist_zero_right]; exact hM_norm.le
      have hHM_gt_eps : 1 < HM / ε :=
        (one_lt_div hε_pos).mpr (hε_lt.trans_le (by linarith [hh_le_HM x₀ hx0B]))
      have hHM_gt_hx0 : 1 < HM / h x₀ :=
        (one_lt_div hx₀_pos).mpr (by linarith [hh_le_HM x₀ hx0B])
      have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hfatou
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_pos hHM_gt_eps).le,
        ENNReal.toReal_ofReal (add_nonneg (Real.log_pos hHM_gt_hx0).le
          (mul_nonneg hKM_pos.le (Nat.cast_nonneg T)))] at htoReal
    let S : Set (MultiWienerSpace (Fin r)) :=
      {ω | (∃ t ≤ (T : ℝ≥0), h (X t ω) ≤ 0) ∧ ∀ s ≤ (T : ℝ≥0), ‖X s ω‖ < (M : ℝ)}
    have hS_sub (n : ℕ) : S ⊆
        {ω | hittingAfter (fun t ω' ↦ h (X t ω')) (Iic (h x₀ / ((n : ℝ) + 2))) 0 ω ≤
          ((T : ℝ≥0) : WithTop ℝ≥0) ∧ ((T : ℝ≥0) : WithTop ℝ≥0) < τM ω} := by
      intro ω ⟨⟨t, htT, ht0⟩, hbd⟩; refine ⟨?_, ?_⟩
      · rw [isClosed_Iic.hittingAfter_le_iff (X := fun s ω' ↦ h (X s ω'))
          (hh.continuous.comp (hX.continuous ω))]
        exact ⟨t, ⟨bot_le, htT⟩, ht0.trans (div_pos hx₀_pos (by positivity)).le⟩
      · by_contra hle; push Not at hle
        obtain ⟨u, hu, -, hunorm⟩ := isClosed_Ici.exists_hittingAfter_eq
          (X := fun s ω' ↦ ‖X s ω'‖) (hX.continuous ω).norm
          (ne_top_of_le_ne_top WithTop.coe_ne_top hle)
        exact absurd (hbd u (WithTop.coe_le_coe.mp (hu ▸ hle))) (not_lt_of_ge hunorm)
    have hS_real (n : ℕ) :
        Real.log (HM / (h x₀ / ((n : ℝ) + 2))) * P.real S ≤ Real.log (HM / h x₀) + KM * (T : ℝ) :=
      (mul_le_mul_of_nonneg_left (measureReal_mono (hS_sub n))
        (Real.log_pos ((one_lt_div (div_pos hx₀_pos (by positivity))).mpr (by
          have hx0B : x₀ ∈ B_cpt := by rw [Metric.mem_closedBall, dist_zero_right]; exact hM_norm.le
          have hdiv : h x₀ / ((n : ℝ) + 2) < h x₀ := div_lt_self hx₀_pos (by linarith)
          linarith [hh_le_HM x₀ hx0B]))).le).trans
        (h_exit_bound (h x₀ / ((n : ℝ) + 2)) (div_pos hx₀_pos (by positivity))
          (div_lt_self hx₀_pos (by linarith)))
    have hS_zero : P.real S = 0 := by
      by_contra hne
      have hpos : 0 < P.real S := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne)
      have hlin : Tendsto (fun n : ℕ ↦ HM / h x₀ * ((n : ℝ) + 2)) atTop atTop :=
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
          (div_pos hHM_pos hx₀_pos)
      have hlog : Tendsto (fun n : ℕ ↦ Real.log (HM / (h x₀ / ((n : ℝ) + 2)))) atTop atTop :=
        (Real.tendsto_log_atTop.comp hlin).congr fun n ↦ by
          change Real.log (HM / h x₀ * ((n : ℝ) + 2)) = _
          rw [div_mul_eq_mul_div, div_div_eq_mul_div]
      obtain ⟨n, hn⟩ := ((hlog.atTop_mul_const hpos).eventually_gt_atTop
        (Real.log (HM / h x₀) + KM * (T : ℝ))).exists
      linarith [hS_real n]
    exact (measureReal_eq_zero_iff (measure_ne_top P S)).mp hS_zero
  have hall_null :
      P (⋃ T : ℕ, ⋃ M : ℕ, ⋃ (_ : ‖x₀‖ < (M : ℝ)),
        {ω | (∃ t ≤ (T : ℝ≥0), h (X t ω) ≤ 0) ∧ ∀ s ≤ (T : ℝ≥0), ‖X s ω‖ < (M : ℝ)}) = 0 :=
    measure_iUnion_null fun T ↦ measure_iUnion_null fun M ↦ measure_iUnion_null fun hM ↦
      hprob_ball_null M T hM
  rw [ae_iff]; refine measure_mono_null (fun ω hnot ↦ ?_) hall_null
  rw [mem_ofPred_eq, not_forall] at hnot; obtain ⟨t, ht⟩ := hnot
  obtain ⟨T, hT⟩ := exists_nat_ge (t : ℝ); have htT : t ≤ (T : ℝ≥0) := by exact_mod_cast hT
  obtain ⟨R, hR⟩ := (isCompact_Icc.image (hX.continuous ω).norm).bddAbove
  obtain ⟨M, hM⟩ := exists_nat_gt (max R ‖x₀‖)
  exact mem_iUnion.mpr ⟨T, mem_iUnion.mpr ⟨M, mem_iUnion.mpr
    ⟨(le_max_right R ‖x₀‖).trans_lt hM, ⟨t, htT, not_lt.mp ht⟩,
      fun s hs ↦ ((hR ⟨s, ⟨bot_le, hs⟩, rfl⟩).trans (le_max_left R ‖x₀‖)).trans_lt hM⟩⟩⟩

/-- **Repaired Itô-corrected stochastic zeroing-barrier safety theorem**: when `h ∈ C²(ℝᵈ; ℝ)`
satisfies `interior (safeRegion h) ⊆ safeStrictRegion h`, `α` is class-`K` with local linear
growth `α(s) ≤ K s` near `0`, and `u` satisfies the Itô-corrected barrier inequality
`ℒ_u h(x) - (1 / (2 h(x))) ∑_k (∑_i ∂_i h(x) g_{ik}(x))² ≥ -α(h(x))` on `safeStrictRegion h`,
`u` is a safe control law (`IsSafeControlLaw f g h u`). -/
theorem stochastic_zbf_safety_ito_corrected {d r : ℕ}
    {f u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} {α : ℝ → ℝ}
    (hh : ContDiff ℝ 2 h) (hreg : interior (safeRegion h) ⊆ safeStrictRegion h)
    (hα_lin : ∀ R > (0 : ℝ), ∃ K > (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) R, α s ≤ K * s)
    (hZBF : ∀ x ∈ safeStrictRegion h,
      derivativeOperator f g u h x -
        (1 / (2 * h x)) * ∑ k : Fin r, (∑ i : Fin d, ∇ h x i * g x i k) ^ 2 ≥ -α (h x)) :
    IsSafeControlLaw f g h u := by
  rw [isSafeControlLaw_iff]
  intro x₀ hx₀ X hX
  rw [isSafeTrajectory_iff]
  exact (stochastic_zbf_trajectory_pos_of_ito_corrected hh hα_lin hZBF (hreg hx₀) hX).mono
    fun ω hω t ↦ safeStrictRegion_subset_safeRegion h ((mem_safeStrictRegion_iff h _).mpr (hω t))

/-- **Local class-`K` (`IsClassKOn`) Itô-corrected safety corollary**: when `α` is a local
class-`K` function on `[0, a)` (`IsClassKOn α a`) with local linear slope on `[0, R]` for
`R ∈ (0, a)` and `h ≤ b < a` on `safeStrictRegion h` (`0 < b`), extending `α` above `b` yields
`IsSafeControlLaw f g h u` directly from `stochastic_zbf_safety_ito_corrected`. -/
theorem stochastic_zbf_safety_of_isClassKOn {d r : ℕ}
    {f u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} {α : ℝ → ℝ} {a b : ℝ}
    (hh : ContDiff ℝ 2 h) (hreg : interior (safeRegion h) ⊆ safeStrictRegion h)
    (hα : IsClassKOn α a) (hb0 : 0 < b) (hba : b < a)
    (hh_ub : ∀ x ∈ safeStrictRegion h, h x ≤ b)
    (hα_lin : ∀ R ∈ Ioo (0 : ℝ) a, ∃ K > (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) R, α s ≤ K * s)
    (hZBF : ∀ x ∈ safeStrictRegion h,
      derivativeOperator f g u h x -
        (1 / (2 * h x)) * ∑ k : Fin r, (∑ i : Fin d, ∇ h x i * g x i k) ^ 2 ≥ -α (h x)) :
    IsSafeControlLaw f g h u := by
  let αExt : ℝ → ℝ := fun s ↦ if s ≤ b then α s else α b + (s - b)
  refine stochastic_zbf_safety_ito_corrected (α := αExt) hh hreg ?_ ?_
  · intro R hR
    obtain ⟨K₀, hK₀_pos, hK₀⟩ := hα_lin b ⟨hb0, hba⟩
    refine ⟨max K₀ (α b / b + 1), lt_max_of_lt_left hK₀_pos, fun s hs ↦ ?_⟩
    dsimp only [αExt]; split_ifs with hsb
    · exact (hK₀ s ⟨hs.1, hsb⟩).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hs.1)
    · have hbs : b < s := lt_of_not_ge hsb
      have hαb_nn : 0 ≤ α b := hα.nonneg ⟨hb0.le, hba⟩
      have h1 : α b ≤ (α b / b) * s := by
        calc α b = (α b / b) * b := by field_simp [hb0.ne']
          _ ≤ (α b / b) * s := mul_le_mul_of_nonneg_left hbs.le (div_nonneg hαb_nn hb0.le)
      have h2 : α b + (s - b) ≤ (α b / b + 1) * s := by linarith
      exact h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hs.1)
  · intro x hx
    have heq : αExt (h x) = α (h x) := ite_eq_left_iff.mpr fun hnot ↦ absurd (hh_ub x hx) hnot
    rw [heq]; exact hZBF x hx

/-- **Quadratic-decay diffusion corollary**: if `∑_k (∑_i ∂_i h(x) g_{ik}(x))² ≤ 2 γ h(x)²` on
`safeStrictRegion h` (`0 ≤ γ`), then the unadjusted ZBF inequality `ℒ_u h(x) ≥ -α(h(x))` on
`safeStrictRegion h` implies `IsSafeControlLaw f g h u`. -/
theorem stochastic_zbf_safety_of_quadratic_diffusion_bound {d r : ℕ}
    {f u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} {α : ℝ → ℝ} {γ : ℝ}
    (hh : ContDiff ℝ 2 h) (hreg : interior (safeRegion h) ⊆ safeStrictRegion h)
    (hγ : 0 ≤ γ)
    (hα_lin : ∀ R > (0 : ℝ), ∃ K > (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) R, α s ≤ K * s)
    (hdiff : ∀ x ∈ safeStrictRegion h,
      ∑ k : Fin r, (∑ i : Fin d, ∇ h x i * g x i k) ^ 2 ≤ 2 * γ * h x ^ 2)
    (hZBF : ∀ x ∈ safeStrictRegion h, derivativeOperator f g u h x ≥ -α (h x)) :
    IsSafeControlLaw f g h u := by
  refine stochastic_zbf_safety_ito_corrected hh hreg (α := fun s ↦ α s + γ * s) ?_ ?_
  · intro R hR
    obtain ⟨K, hK_pos, hK⟩ := hα_lin R hR
    exact ⟨K + γ, by positivity, fun s hs ↦ by nlinarith [hK s hs]⟩
  · intro x hx
    have hx_pos : 0 < h x := (mem_safeStrictRegion_iff h x).mp hx
    have hq : (1 / (2 * h x)) * ∑ k : Fin r, (∑ i : Fin d, ∇ h x i * g x i k) ^ 2 ≤ γ * h x := by
      calc (1 / (2 * h x)) * ∑ k : Fin r, (∑ i : Fin d, ∇ h x i * g x i k) ^ 2
          ≤ (1 / (2 * h x)) * (2 * γ * h x ^ 2) :=
            mul_le_mul_of_nonneg_left (hdiff x hx) (by positivity)
        _ = γ * h x := by field_simp [hx_pos.ne']
    linarith [hZBF x hx]

/-- **Tangent-diffusion corollary**: when the diffusion columns are orthogonal to `∇ h(x)` on
`safeStrictRegion h` (i.e. `∑_i ∂_i h(x) g_{ik}(x) = 0` for all `k`), the unadjusted ZBF inequality
`ℒ_u h(x) ≥ -α(h(x))` on `safeStrictRegion h` implies `IsSafeControlLaw f g h u`. -/
theorem stochastic_zbf_safety_of_tangent_diffusion {d r : ℕ}
    {f u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} {α : ℝ → ℝ}
    (hh : ContDiff ℝ 2 h) (hreg : interior (safeRegion h) ⊆ safeStrictRegion h)
    (hα_lin : ∀ R > (0 : ℝ), ∃ K > (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) R, α s ≤ K * s)
    (htan : ∀ x ∈ safeStrictRegion h, ∀ k : Fin r, ∑ i : Fin d, ∇ h x i * g x i k = 0)
    (hZBF : ∀ x ∈ safeStrictRegion h, derivativeOperator f g u h x ≥ -α (h x)) :
    IsSafeControlLaw f g h u :=
  stochastic_zbf_safety_of_quadratic_diffusion_bound hh hreg le_rfl hα_lin
    (fun x hx ↦ by simp [htan x hx]) hZBF

/-- **End-to-end joint safety and exponential stability for projected/synthesized controllers**:
when `u ∈ expStableControllers f g V c (safeRegion h)` with `V ∈ C²`, `ε ‖x‖^p ≤ V x` on
`safeRegion h`, `h ∈ C²` has `interior (safeRegion h) ⊆ safeStrictRegion h`, `α` has local linear
growth near `0`, and `u` satisfies the Itô-corrected ZBF condition on `safeStrictRegion h`, any
controlled SDE trajectory started at `x₀ ∈ interior (safeRegion h)` stays in `safeRegion h` a.s.
and enjoys both the `erealLog` exponential envelope `limsup ≤ c / p` and a.s. convergence to `0`
when `c < 0`. -/
theorem controlled_sde_safe_and_expStable_of_ito_corrected {d r : ℕ}
    {f u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {V h : EuclideanSpace ℝ (Fin d) → ℝ} {α : ℝ → ℝ} {p ε c : ℝ}
    (hV : ContDiff ℝ 2 V) (hp : 0 < p) (hε : 0 < ε)
    (hV_lower : ∀ x ∈ safeRegion h, ε * ‖x‖ ^ p ≤ V x)
    (hes : u ∈ expStableControllers f g V c (safeRegion h))
    (hh : ContDiff ℝ 2 h) (hreg : interior (safeRegion h) ⊆ safeStrictRegion h)
    (hα_lin : ∀ R > (0 : ℝ), ∃ K > (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) R, α s ≤ K * s)
    (hZBF : ∀ x ∈ safeStrictRegion h,
      derivativeOperator f g u h x -
        (1 / (2 * h x)) * ∑ k : Fin r, (∑ i : Fin d, ∇ h x i * g x i k) ^ 2 ≥ -α (h x))
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ interior (safeRegion h))
    {X : ℝ≥0 → MultiWienerSpace (Fin r) → EuclideanSpace ℝ (Fin d)}
    (hX : IsControlledSDESolution f u g (fun _ ↦ x₀) X) :
    IsSafeTrajectory h X ∧
      (∀ᵐ ω ∂(multiWienerMeasure (Fin r)), ∃ M > (0 : ℝ),
        ∀ t : ℝ≥0, ‖X t ω‖ ≤ M * Real.exp ((c / p) * (t : ℝ))) ∧
      (∀ᵐ ω ∂(multiWienerMeasure (Fin r)), Filter.limsup
        (fun t : ℝ≥0 ↦ (((t : ℝ)⁻¹ : ℝ) : EReal) * erealLog ‖X t ω‖) atTop ≤
        ((c / p : ℝ) : EReal)) ∧
      (c < 0 → ∀ᵐ ω ∂(multiWienerMeasure (Fin r)),
        Tendsto (fun t : ℝ≥0 ↦ X t ω) atTop (𝓝 0)) := by
  have hsafe : IsSafeTrajectory h X :=
    (isSafeControlLaw_iff f g h u).mp
      (stochastic_zbf_safety_ito_corrected hh hreg hα_lin hZBF) x₀ hx₀ X hX
  have hmem : ∀ᵐ ω ∂(multiWienerMeasure (Fin r)), ∀ t : ℝ≥0, X t ω ∈ safeRegion h :=
    (isSafeTrajectory_iff h X).mp hsafe
  have hLV := ((isExpStableController_iff f g V c (safeRegion h) u).mp
    ((mem_expStableControllers_iff f g V c (safeRegion h) u).mp hes)).2
  have hstab := mao_stochastic_lyapunov_stability hX hV hp hε hV_lower hLV hmem
  exact ⟨hsafe, hstab.1, hstab.2.1, hstab.2.2⟩

/-- **Almost-sure trajectory safety of `itoApproxSafetyProj` for general (non-tangent) diffusion**:
whenever `h ∈ C²` has `interior (safeRegion h) ⊆ safeStrictRegion h`, `α` has local linear growth
near `0`, and `∇ h x ≠ 0 ∨ itoSafetyResidual f g h α u x ≤ 0` everywhere on `safeStrictRegion h`,
the Itô-corrected safety projection `itoApproxSafetyProj f g h α u` is an almost-sure safe control
law (`IsSafeControlLaw f g h`). -/
theorem itoApproxSafetyProj_isSafeControlLaw {d r : ℕ}
    {f u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} {α : ℝ → ℝ}
    (hh : ContDiff ℝ 2 h) (hreg : interior (safeRegion h) ⊆ safeStrictRegion h)
    (hα_lin : ∀ R > (0 : ℝ), ∃ K > (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) R, α s ≤ K * s)
    (hact : ∀ x ∈ safeStrictRegion h, ∇ h x ≠ 0 ∨ itoSafetyResidual f g h α u x ≤ 0) :
    IsSafeControlLaw f g h (itoApproxSafetyProj f g h α u) := by
  refine stochastic_zbf_safety_ito_corrected hh hreg hα_lin fun x hx ↦ ?_
  rw [itoApproxSafetyProj_def, derivativeOperator_add_right]
  simp only [inner_smul_right, real_inner_self_eq_norm_sq]
  rcases hact x hx with hnz | hle
  · have hsq : ‖∇ h x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hnz)
    rw [div_mul_cancel₀ _ hsq]
    have hle_max : itoSafetyResidual f g h α u x ≤ max 0 (itoSafetyResidual f g h α u x) :=
      le_max_right _ _
    simp only [itoSafetyResidual_apply] at hle_max ⊢
    linarith
  · rw [max_eq_left hle, zero_div, zero_mul]
    simp only [itoSafetyResidual_apply] at hle ⊢
    linarith

end RepairedStochasticZBF

end
end Papers.arxiv_2405_11406
end
