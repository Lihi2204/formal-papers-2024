module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El Mahdi Chayti, Nikita Doikov, Martin
   Jaggi, "Improving Stochastic Cubic Newton with Momentum", arXiv:2410.19644,
   https://arxiv.org/abs/2410.19644. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_19644.CubicStep
public import Papers.arxiv_2410_19644.MomentumBounds

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Momentum-Based Variance Reduction (MVR) Gradient Bounds and Convergence Rates

Non-asymptotic moment bounds and nonconvex second-order convergence rates for Momentum-based
Variance Reduction (MVR) gradient estimation paired with Heavy-Ball (`β = 1`) Hessian estimation
in Stochastic Cubic Newton, from Chayti, Doikov, and Jaggi, *Improving Stochastic Cubic Newton
with Momentum* (`arXiv:2410.19644`). All proofs use standard Lean axioms only.

## Main declarations

* MVR error decomposition & second-moment recursion: `mvrZOracle`, `mvrStepNoise`,
  `mvr_grad_error_rec`, `norm_mvrZOracle_le`, `mvr_grad_sq_rec`, `mvr_grad_sq_unroll`.
* MVR `(3 / 2)`-moment bounds: `mvr_grad_momentum_step_bound`, `mvr_grad_momentum_bound`.
* Schedules & nonconvex convergence (`β = 1`): `mvrAlpha`, `mvrEffHessCube`, `mvrInitNoise`,
  `mvrOptM`, `mvr_nonconvex_rate_fixed_M`, `mvr_nonconvex_rate_opt_M`,
  `mvr_nonconvex_rate_opt_M_zero_init`.

## Source correspondence

From `arXiv:2410.19644`:
* Appendix F (`\label{sec:MVR}`, `\eqref{MVR}`, Assumption `\ref{Gensmoothness}`):
  `mvr_grad_error_rec`, `mvr_grad_sq_rec`, `mvr_grad_sq_unroll`, `mvr_grad_momentum_step_bound`,
  `mvr_grad_momentum_bound`, `mvr_nonconvex_rate_fixed_M`, `mvr_nonconvex_rate_opt_M`.
* Appendix A (MVR summary rate for `σ_{g,0} = 0`): `mvr_nonconvex_rate_opt_M_zero_init`.

## Formalization Notes

See `README.md#formalization-notes`. In particular, the MVR gradient bound retains the factor
`2` on `α * σ_g ^ 2` (yielding `2 * α ^ (3 / 4) * σ_g ^ (3 / 2)` rather than `α ^ (3 / 2)`),
the convergence theorem uses the true MVR `α` schedule with `72 * 32 = 2304`, retains the active
`α = 1` initial-noise branch in `mvrInitNoise`, and uses `(mvrEffHessCube L_g σ_h) ^ (1 / 2)` in
the third branch of `mvrOptM` with `2304 ^ (11 / 4)` in `mvrEffHessCube`.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_19644

open Filter MeasureTheory ProbabilityTheory
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator MatrixOrder

/-! ### 1. Private Algebraic, Jensen, and Telescoping Helpers -/

section PrivateHelpers

private lemma add_rpow_le_rpow_add {p a b : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : (a + b) ^ p ≤ a ^ p + b ^ p := by
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · simp
  · rcases eq_or_lt_of_le (add_nonneg ha hb) with hab0 | hab_pos
    · have ha0 : a = 0 := by linarith
      have hb0 : b = 0 := by linarith
      simp [ha0, hb0, hp_pos.ne']
    · have ha_le : a / (a + b) ≤ (a / (a + b)) ^ p := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge'
          (div_nonneg ha hab_pos.le) ((div_le_one hab_pos).mpr (le_add_of_nonneg_right hb))
          hp_pos.le hp1
      have hb_le : b / (a + b) ≤ (b / (a + b)) ^ p := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge'
          (div_nonneg hb hab_pos.le) ((div_le_one hab_pos).mpr (le_add_of_nonneg_left ha))
          hp_pos.le hp1
      have hsum : (1 : ℝ) ≤ (a / (a + b)) ^ p + (b / (a + b)) ^ p := by
        have : a / (a + b) + b / (a + b) = 1 := by field_simp [hab_pos.ne']
        linarith
      rw [Real.div_rpow ha hab_pos.le, Real.div_rpow hb hab_pos.le, ← add_div,
        le_div_iff₀ (Real.rpow_pos_of_pos hab_pos p), one_mul] at hsum
      exact hsum

private lemma add_three_rpow_le {p a b c : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (a + b + c) ^ p ≤ a ^ p + b ^ p + c ^ p := by
  have h1 := add_rpow_le_rpow_add hp0 hp1 (add_nonneg ha hb) hc
  have h2 := add_rpow_le_rpow_add hp0 hp1 ha hb
  linarith

private lemma sum_rpow_le_rpow_sum {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {u : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k) (t : ℕ) :
    (∑ k ∈ Finset.range t, u k) ^ p ≤ ∑ k ∈ Finset.range t, (u k) ^ p := by
  induction t with
  | zero => simp [Real.zero_rpow hp0.ne']
  | succ t ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hsum := add_rpow_le_rpow_add hp0.le hp1
      (Finset.sum_nonneg (s := Finset.range t) fun k _ ↦ hu k) (hu t)
    linarith

private lemma unroll_scalar_rec {c : ℝ} (hc : 0 ≤ c) {a b : ℕ → ℝ}
    (hrec : ∀ t, a (t + 1) ≤ c * a t + b t) (t : ℕ) :
    a t ≤ c ^ t * a 0 + ∑ k ∈ Finset.range t, c ^ (t - 1 - k) * b k := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h1 := (hrec t).trans (add_le_add (mul_le_mul_of_nonneg_left ih hc) le_rfl)
    have hsum : c * ∑ k ∈ Finset.range t, c ^ (t - 1 - k) * b k + b t =
        ∑ k ∈ Finset.range (t + 1), c ^ (t - k) * b k := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hsub : t - k = (t - 1 - k) + 1 := by have := Finset.mem_range.mp hk; omega
      rw [hsub, pow_succ', mul_assoc]
    rw [mul_add, ← mul_assoc, ← pow_succ', add_assoc, hsum] at h1
    simpa only [Nat.add_sub_cancel] using h1

private lemma sq_le_one_add_cube {r : ℝ} (hr : 0 ≤ r) : r ^ (2 : ℕ) ≤ 1 + r ^ (3 : ℕ) := by
  by_cases hr1 : r ≤ 1
  · linarith [pow_le_one₀ hr hr1 (n := 2), pow_nonneg hr 3]
  · push Not at hr1
    have hle : r ^ (2 : ℕ) ≤ r ^ (3 : ℕ) := by nlinarith [sq_nonneg r]
    linarith

private lemma integrable_norm_sq_of_cube {Ω E : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] [NormedAddCommGroup E] {X : Ω → E}
    (hX_meas : AEStronglyMeasurable X μ)
    (hX_cube : Integrable (fun ω ↦ ‖X ω‖ ^ (3 : ℕ)) μ) :
    Integrable (fun ω ↦ ‖X ω‖ ^ (2 : ℕ)) μ := by
  refine ((integrable_const (1 : ℝ)).add hX_cube).mono' (hX_meas.norm.pow 2)
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact sq_le_one_add_cube (norm_nonneg _)

private lemma integral_sq_rpow_three_quarters_le {Ω E : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] [NormedAddCommGroup E] {X : Ω → E}
    (hX_sq : Integrable (fun ω ↦ ‖X ω‖ ^ (2 : ℕ)) μ)
    (hX_cube : Integrable (fun ω ↦ ‖X ω‖ ^ (3 : ℕ)) μ) :
    (∫ ω, ‖X ω‖ ^ (2 : ℕ) ∂μ) ^ ((3 : ℝ) / 4) ≤
      (∫ ω, ‖X ω‖ ^ (3 : ℕ) ∂μ) ^ ((1 : ℝ) / 2) := by
  have hcomp : ((fun u : ℝ ↦ u ^ ((3 : ℝ) / 2)) ∘ fun ω ↦ ‖X ω‖ ^ (2 : ℕ)) =
      fun ω ↦ ‖X ω‖ ^ (3 : ℕ) := by
    ext ω
    simp only [Function.comp_apply, ← Real.rpow_natCast (‖X ω‖),
      ← Real.rpow_mul (norm_nonneg (X ω))]
    norm_num
  have hjensen := (convexOn_rpow (by norm_num : (1 : ℝ) ≤ 3 / 2)).map_integral_le
    (Real.continuous_rpow_const (by norm_num)).continuousOn isClosed_Ici
    (Eventually.of_forall fun ω ↦ Set.mem_Ici.mpr (pow_nonneg (norm_nonneg (X ω)) 2))
    hX_sq (hcomp ▸ hX_cube)
  simp_rw [show ∀ ω, (‖X ω‖ ^ (2 : ℕ)) ^ ((3 : ℝ) / 2) = ‖X ω‖ ^ (3 : ℕ) from
    fun ω ↦ congrFun hcomp ω] at hjensen
  have hq_nn : 0 ≤ ∫ ω, ‖X ω‖ ^ (2 : ℕ) ∂μ :=
    integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 2
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hq_nn _) hjensen
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← Real.rpow_mul hq_nn] at hrpow
  norm_num at hrpow
  exact hrpow

private lemma rpow_half_le_young {γ u : ℝ} (hγ : 0 < γ) (hu : 0 ≤ u) :
    u ^ ((1 : ℝ) / 2) ≤ 1 / γ ^ ((3 : ℝ) / 2) + γ ^ ((3 : ℝ) / 2) * u := by
  set a : ℝ := 1 / γ ^ ((3 : ℝ) / 4)
  set b : ℝ := γ ^ ((3 : ℝ) / 4) * Real.sqrt u
  have hab : a * b = u ^ ((1 : ℝ) / 2) := by
    have hγ34 : γ ^ ((3 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hγ _).ne'
    dsimp only [a, b]; rw [Real.sqrt_eq_rpow]; field_simp [hγ34]
  have ha2 : a ^ (2 : ℕ) = 1 / γ ^ ((3 : ℝ) / 2) := by
    dsimp only [a]; rw [div_pow, one_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hγ.le]
    norm_num
  have hb2 : b ^ (2 : ℕ) = γ ^ ((3 : ℝ) / 2) * u := by
    dsimp only [b]; rw [mul_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hγ.le, Real.sq_sqrt hu]
    norm_num
  nlinarith [sq_nonneg (a - b), sq_nonneg a, sq_nonneg b, ha2, hb2, hab]

private lemma mvr_sum_range_rev (f : ℕ → ℕ → ℝ) (t : ℕ) :
    ∑ k ∈ Finset.range t, f (t - 1 - k) k = ∑ i ∈ Finset.range t, f i (t - 1 - i) := by
  rw [← Finset.sum_range_reflect (fun k ↦ f (t - 1 - k) k) t]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have h : t - 1 - (t - 1 - i) = i := by have := Finset.mem_range.mp hi; omega
  rw [h]

private lemma mvr_one_sub_rpow_three_halves_le_pow {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (i : ℕ) :
    (1 - α) ^ ((3 : ℝ) * (i : ℝ) / 2) ≤ (1 - α) ^ i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · norm_num
  · rcases eq_or_lt_of_le hα1 with rfl | hα_lt
    · rw [sub_self, Real.zero_rpow (by positivity), zero_pow hi.ne']
    · rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge (sub_pos.mpr hα_lt) (by linarith) (by linarith)

end PrivateHelpers

/-! ### 2. MVR Gradient Error Decomposition and Variance Recursion -/

section MVRRecursion

section MVRDefs
variable {d : ℕ} {Ω : Type*} (α : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
  (x : ℕ → Ω → EuclideanSpace ℝ (Fin d))
  (gradOracle : ℕ → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))

/-- MVR oracle-difference vector
`z_t(ω) = (∇f(x_t) - ∇f(x_{t+1})) + (∇f_{ξ_{t+1}}(x_{t+1}) - ∇f_{ξ_{t+1}}(x_t))`. -/
def mvrZOracle (t : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  (gradient f (x t ω) - gradient f (x (t + 1) ω)) +
    (gradOracle (t + 1) (x (t + 1) ω) ω - gradOracle (t + 1) (x t ω) ω)

theorem mvrZOracle_def (t : ℕ) (ω : Ω) :
    mvrZOracle f x gradOracle t ω =
      (gradient f (x t ω) - gradient f (x (t + 1) ω)) +
        (gradOracle (t + 1) (x (t + 1) ω) ω - gradOracle (t + 1) (x t ω) ω) := by rfl

/-- Centered one-step stochastic error increment `(1 - α) • z_t(ω) + α • n_t(ω)` for MVR
gradient momentum, where `n_t(ω) = ∇f_{ξ_{t+1}}(x_{t+1}) - ∇f(x_{t+1})`. -/
def mvrStepNoise (t : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  (1 - α) • mvrZOracle f x gradOracle t ω +
    α • (gradOracle (t + 1) (x (t + 1) ω) ω - gradient f (x (t + 1) ω))

theorem mvrStepNoise_def (t : ℕ) (ω : Ω) :
    mvrStepNoise α f x gradOracle t ω =
      (1 - α) • mvrZOracle f x gradOracle t ω +
        α • (gradOracle (t + 1) (x (t + 1) ω) ω - gradient f (x (t + 1) ω)) := by rfl
end MVRDefs

variable {d : ℕ} {Ω : Type*} {α : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
  {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
  {gradOracle : ℕ → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)}

/-- One-step error recursion for Momentum-based Variance Reduction (MVR) gradient estimation:
`g_{t+1} - ∇f(x_{t+1}) = (1 - α) • (g_t - ∇f(x_t)) + mvrStepNoise α f x gradOracle t`. -/
theorem mvr_grad_error_rec (hg : IsMVRGradMomentum α x g gradOracle) (t : ℕ) (ω : Ω) :
    g (t + 1) ω - gradient f (x (t + 1) ω) =
      (1 - α) • (g t ω - gradient f (x t ω)) + mvrStepNoise α f x gradOracle t ω := by
  rw [((isMVRGradMomentum_iff α x g gradOracle).mp hg).2 t ω, mvrStepNoise_def, mvrZOracle_def]
  have h1 : (1 - α) • gradient f (x (t + 1) ω) + α • gradient f (x (t + 1) ω) =
      gradient f (x (t + 1) ω) := by rw [← add_smul, sub_add_cancel, one_smul]
  simp only [smul_add, smul_sub]
  nth_rw 1 [← h1]
  abel

/-- Pointwise Lipschitz bound `‖mvrZOracle f x gradOracle t ω‖ ≤ 2 * L_g * ‖x (t + 1) ω - x t ω‖`
under sample-gradient `L_g`-smoothness. -/
theorem norm_mvrZOracle_le {L_g : ℝ}
    (hf_g : TauCeti.HasLipschitzGrad L_g f (gradient f))
    (hLip : ∀ t ω y z, ‖gradOracle t y ω - gradOracle t z ω‖ ≤ L_g * ‖y - z‖)
    (t : ℕ) (ω : Ω) :
    ‖mvrZOracle f x gradOracle t ω‖ ≤ 2 * L_g * ‖x (t + 1) ω - x t ω‖ := by
  rw [mvrZOracle_def]
  have h1 : ‖gradient f (x t ω) - gradient f (x (t + 1) ω)‖ ≤ L_g * ‖x (t + 1) ω - x t ω‖ := by
    simpa only [norm_sub_rev] using hf_g.lipschitz (x t ω) (x (t + 1) ω)
  have h2 : ‖gradOracle (t + 1) (x (t + 1) ω) ω - gradOracle (t + 1) (x t ω) ω‖ ≤
      L_g * ‖x (t + 1) ω - x t ω‖ := hLip (t + 1) ω (x (t + 1) ω) (x t ω)
  linarith [norm_add_le (gradient f (x t ω) - gradient f (x (t + 1) ω))
    (gradOracle (t + 1) (x (t + 1) ω) ω - gradOracle (t + 1) (x t ω) ω)]

/-- One-step squared-norm recursion for MVR gradient estimation via martingale-difference
orthogonality. -/
theorem mvr_grad_sq_rec {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0} (hg : IsMVRGradMomentum α x g gradOracle) {t : ℕ}
    (hε_meas : StronglyMeasurable[ℱ t] (fun ω ↦ g t ω - gradient f (x t ω)))
    (hε_L2 : MemLp (fun ω ↦ g t ω - gradient f (x t ω)) 2 μ)
    (hξ_md : IsMartingaleDifference (mvrStepNoise α f x gradOracle) ℱ μ)
    (hξ_L2 : MemLp (mvrStepNoise α f x gradOracle t) 2 μ) :
    ∫ ω, ‖g (t + 1) ω - gradient f (x (t + 1) ω)‖ ^ (2 : ℕ) ∂μ =
      (1 - α) ^ (2 : ℕ) * ∫ ω, ‖g t ω - gradient f (x t ω)‖ ^ (2 : ℕ) ∂μ +
        ∫ ω, ‖mvrStepNoise α f x gradOracle t ω‖ ^ (2 : ℕ) ∂μ := by
  let ε : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ g t ω - gradient f (x t ω)
  let ξ : Ω → EuclideanSpace ℝ (Fin d) := mvrStepNoise α f x gradOracle t
  have hε_sq : Integrable (fun ω ↦ ‖ε ω‖ ^ (2 : ℕ)) μ :=
    hε_L2.integrable_norm_pow (by norm_num)
  have hξ_sq : Integrable (fun ω ↦ ‖ξ ω‖ ^ (2 : ℕ)) μ :=
    hξ_L2.integrable_norm_pow (by norm_num)
  have hinner_int : Integrable (fun ω ↦ 2 * (1 - α) * ⟪ε ω, ξ ω⟫_ℝ) μ :=
    (hξ_md.integrable_inner_left hε_L2 hξ_L2).const_mul (2 * (1 - α))
  have hcross : ∫ ω, ⟪ε ω, ξ ω⟫_ℝ ∂μ = 0 :=
    hξ_md.integral_inner_left_eq_zero hε_meas hε_L2 hξ_L2
  have hpt : (fun ω ↦ ‖g (t + 1) ω - gradient f (x (t + 1) ω)‖ ^ (2 : ℕ)) =
      fun ω ↦ ((1 - α) ^ (2 : ℕ) * ‖ε ω‖ ^ (2 : ℕ) + 2 * (1 - α) * ⟪ε ω, ξ ω⟫_ℝ) +
        ‖ξ ω‖ ^ (2 : ℕ) := by
    ext ω
    rw [mvr_grad_error_rec hg t ω, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs, real_inner_smul_left]
    change (1 - α) ^ (2 : ℕ) * ‖ε ω‖ ^ (2 : ℕ) + 2 * ((1 - α) * ⟪ε ω, ξ ω⟫_ℝ) +
        ‖ξ ω‖ ^ (2 : ℕ) =
      ((1 - α) ^ (2 : ℕ) * ‖ε ω‖ ^ (2 : ℕ) + 2 * (1 - α) * ⟪ε ω, ξ ω⟫_ℝ) + ‖ξ ω‖ ^ (2 : ℕ)
    ring
  have h1_int : Integrable (fun ω ↦ (1 - α) ^ (2 : ℕ) * ‖ε ω‖ ^ (2 : ℕ)) μ := hε_sq.const_mul _
  rw [hpt,
    integral_add (f := fun ω ↦ (1 - α) ^ (2 : ℕ) * ‖ε ω‖ ^ (2 : ℕ) +
      2 * (1 - α) * ⟪ε ω, ξ ω⟫_ℝ) (h1_int.add hinner_int) hξ_sq,
    integral_add (f := fun ω ↦ (1 - α) ^ (2 : ℕ) * ‖ε ω‖ ^ (2 : ℕ)) h1_int hinner_int,
    integral_const_mul, integral_const_mul, hcross, mul_zero, add_zero]

private lemma mvr_grad_err_meas_and_memLp {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    {ℱ : Filtration ℕ m0} (hg : IsMVRGradMomentum α x g gradOracle)
    (hε0_meas : StronglyMeasurable[ℱ 0] (fun ω ↦ g 0 ω - gradient f (x 0 ω)))
    (hε0_L2 : MemLp (fun ω ↦ g 0 ω - gradient f (x 0 ω)) 2 μ)
    (hξ_md : IsMartingaleDifference (mvrStepNoise α f x gradOracle) ℱ μ)
    (hξ_L2 : ∀ k, MemLp (mvrStepNoise α f x gradOracle k) 2 μ) (t : ℕ) :
    StronglyMeasurable[ℱ t] (fun ω ↦ g t ω - gradient f (x t ω)) ∧
      MemLp (fun ω ↦ g t ω - gradient f (x t ω)) 2 μ := by
  induction t with
  | zero => exact ⟨hε0_meas, hε0_L2⟩
  | succ k ih =>
    have hfun : (fun ω ↦ g (k + 1) ω - gradient f (x (k + 1) ω)) =
        fun ω ↦ (1 - α) • (g k ω - gradient f (x k ω)) +
          mvrStepNoise α f x gradOracle k ω := by
      ext1 ω; exact mvr_grad_error_rec hg k ω
    rw [hfun]
    exact ⟨((ih.1.mono (ℱ.mono (Nat.le_succ k))).const_smul (1 - α)).add
        (hξ_md.stronglyMeasurable_succ k),
      (ih.2.const_smul (1 - α)).add (hξ_L2 k)⟩

private lemma norm_mvrStepNoise_sq_le {L_g : ℝ}
    (hf_g : TauCeti.HasLipschitzGrad L_g f (gradient f))
    (hLip : ∀ t ω y z, ‖gradOracle t y ω - gradOracle t z ω‖ ≤ L_g * ‖y - z‖)
    (k : ℕ) (ω : Ω) :
    ‖mvrStepNoise α f x gradOracle k ω‖ ^ (2 : ℕ) ≤
      8 * (1 - α) ^ (2 : ℕ) * L_g ^ (2 : ℕ) * ‖x (k + 1) ω - x k ω‖ ^ (2 : ℕ) +
        2 * α ^ (2 : ℕ) *
          ‖gradOracle (k + 1) (x (k + 1) ω) ω - gradient f (x (k + 1) ω)‖ ^ (2 : ℕ) := by
  rw [mvrStepNoise_def]
  have htri := norm_add_le ((1 - α) • mvrZOracle f x gradOracle k ω)
    (α • (gradOracle (k + 1) (x (k + 1) ω) ω - gradient f (x (k + 1) ω)))
  have hsq1 : ‖(1 - α) • mvrZOracle f x gradOracle k ω +
      α • (gradOracle (k + 1) (x (k + 1) ω) ω - gradient f (x (k + 1) ω))‖ ^ (2 : ℕ) ≤
      2 * ‖(1 - α) • mvrZOracle f x gradOracle k ω‖ ^ (2 : ℕ) +
        2 * ‖α • (gradOracle (k + 1) (x (k + 1) ω) ω - gradient f (x (k + 1) ω))‖ ^ (2 : ℕ) := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖(1 - α) • mvrZOracle f x gradOracle k ω‖ -
      ‖α • (gradOracle (k + 1) (x (k + 1) ω) ω - gradient f (x (k + 1) ω))‖)]
  have hz : ‖mvrZOracle f x gradOracle k ω‖ ^ (2 : ℕ) ≤
      (2 * L_g * ‖x (k + 1) ω - x k ω‖) ^ (2 : ℕ) :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_mvrZOracle_le hf_g hLip k ω) 2
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
    sq_abs, sq_abs] at hsq1
  have hz_mul := mul_le_mul_of_nonneg_left hz (mul_nonneg zero_le_two (sq_nonneg (1 - α)))
  linarith [hsq1, hz_mul,
    show 2 * ((1 - α) ^ (2 : ℕ) * (2 * L_g * ‖x (k + 1) ω - x k ω‖) ^ (2 : ℕ)) =
      8 * (1 - α) ^ (2 : ℕ) * L_g ^ (2 : ℕ) * ‖x (k + 1) ω - x k ω‖ ^ (2 : ℕ) by ring,
    show 2 * (α ^ (2 : ℕ) *
      ‖gradOracle (k + 1) (x (k + 1) ω) ω - gradient f (x (k + 1) ω)‖ ^ (2 : ℕ)) =
      2 * α ^ (2 : ℕ) *
        ‖gradOracle (k + 1) (x (k + 1) ω) ω - gradient f (x (k + 1) ω)‖ ^ (2 : ℕ) by ring]

private lemma memLp_mvrStepNoise {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0} {L_g : ℝ}
    (hf_g : TauCeti.HasLipschitzGrad L_g f (gradient f))
    (hLip : ∀ t ω y z, ‖gradOracle t y ω - gradOracle t z ω‖ ≤ L_g * ‖y - z‖)
    (hx_meas : ∀ s, AEStronglyMeasurable (x s) μ)
    (hr_int : ∀ k, Integrable (fun ω ↦ ‖x (k + 1) ω - x k ω‖ ^ (3 : ℕ)) μ)
    (hξ_md : IsMartingaleDifference (mvrStepNoise α f x gradOracle) ℱ μ)
    (hn_L2 : ∀ k, MemLp
      (fun ω ↦ gradOracle (k + 1) (x (k + 1) ω) ω - gradient f (x (k + 1) ω)) 2 μ)
    (k : ℕ) : MemLp (mvrStepNoise α f x gradOracle k) 2 μ := by
  have hmeas : AEStronglyMeasurable (mvrStepNoise α f x gradOracle k) μ :=
    ((hξ_md.stronglyMeasurable_succ k).mono (ℱ.le (k + 1))).aestronglyMeasurable
  have hr_sq : Integrable (fun ω ↦ ‖x (k + 1) ω - x k ω‖ ^ (2 : ℕ)) μ :=
    integrable_norm_sq_of_cube ((hx_meas (k + 1)).sub (hx_meas k)) (hr_int k)
  have hn_sq : Integrable
      (fun ω ↦ ‖gradOracle (k + 1) (x (k + 1) ω) ω - gradient f (x (k + 1) ω)‖ ^ (2 : ℕ)) μ :=
    (hn_L2 k).integrable_norm_pow (by norm_num)
  have hint_sq : Integrable (fun ω ↦ ‖mvrStepNoise α f x gradOracle k ω‖ ^ (2 : ℕ)) μ := by
    refine ((hr_sq.const_mul (8 * (1 - α) ^ (2 : ℕ) * L_g ^ (2 : ℕ))).add
        (hn_sq.const_mul (2 * α ^ (2 : ℕ)))).mono' (hmeas.norm.pow 2)
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact norm_mvrStepNoise_sq_le hf_g hLip k ω
  exact (memLp_two_iff_integrable_sq_norm hmeas).mpr hint_sq

/-- Unrolled squared-norm variance bound for MVR gradient estimation (`α ∈ (0, 1]`), retaining the
exact factor `2` on the stochastic gradient variance term `2 * α * σ_g ^ 2`. -/
theorem mvr_grad_sq_unroll {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0} {L_g σ_g0 σ_g : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hf_g : TauCeti.HasLipschitzGrad L_g f (gradient f))
    (hLip : ∀ t ω y z, ‖gradOracle t y ω - gradOracle t z ω‖ ≤ L_g * ‖y - z‖)
    (hg : IsMVRGradMomentum α x g gradOracle)
    (hx_meas : ∀ s, AEStronglyMeasurable (x s) μ)
    (hr_int : ∀ k, Integrable (fun ω ↦ ‖x (k + 1) ω - x k ω‖ ^ (3 : ℕ)) μ)
    (hε0_meas : StronglyMeasurable[ℱ 0] (fun ω ↦ g 0 ω - gradient f (x 0 ω)))
    (hε0_L2 : MemLp (fun ω ↦ g 0 ω - gradient f (x 0 ω)) 2 μ)
    (hε0_sq : ∫ ω, ‖g 0 ω - gradient f (x 0 ω)‖ ^ (2 : ℕ) ∂μ ≤ σ_g0 ^ (2 : ℕ))
    (hξ_md : IsMartingaleDifference (mvrStepNoise α f x gradOracle) ℱ μ)
    (hn_L2 : ∀ k, MemLp
      (fun ω ↦ gradOracle (k + 1) (x (k + 1) ω) ω - gradient f (x (k + 1) ω)) 2 μ)
    (hn_var : ∀ k, ∫ ω, ‖gradOracle (k + 1) (x (k + 1) ω) ω -
        gradient f (x (k + 1) ω)‖ ^ (2 : ℕ) ∂μ ≤ σ_g ^ (2 : ℕ))
    (t : ℕ) :
    ∫ ω, ‖g t ω - gradient f (x t ω)‖ ^ (2 : ℕ) ∂μ ≤
      (1 - α) ^ (2 * t) * σ_g0 ^ (2 : ℕ) +
        8 * (1 - α) ^ (2 : ℕ) * L_g ^ (2 : ℕ) *
          ∑ k ∈ Finset.range t, (1 - α) ^ (2 * (t - 1 - k)) *
            ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ (2 : ℕ) ∂μ +
        2 * α * σ_g ^ (2 : ℕ) := by
  have hξ_L2 : ∀ k, MemLp (mvrStepNoise α f x gradOracle k) 2 μ :=
    memLp_mvrStepNoise hf_g hLip hx_meas hr_int hξ_md hn_L2
  have hstep : ∀ k, ∫ ω, ‖g (k + 1) ω - gradient f (x (k + 1) ω)‖ ^ (2 : ℕ) ∂μ ≤
      (1 - α) ^ (2 : ℕ) * ∫ ω, ‖g k ω - gradient f (x k ω)‖ ^ (2 : ℕ) ∂μ +
        (8 * (1 - α) ^ (2 : ℕ) * L_g ^ (2 : ℕ) *
            ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ (2 : ℕ) ∂μ +
          2 * α ^ (2 : ℕ) * σ_g ^ (2 : ℕ)) := fun k ↦ by
    have hεk := mvr_grad_err_meas_and_memLp hg hε0_meas hε0_L2 hξ_md hξ_L2 k
    rw [mvr_grad_sq_rec hg hεk.1 hεk.2 hξ_md (hξ_L2 k)]
    have hr_sq : Integrable (fun ω ↦ ‖x (k + 1) ω - x k ω‖ ^ (2 : ℕ)) μ :=
      integrable_norm_sq_of_cube ((hx_meas (k + 1)).sub (hx_meas k)) (hr_int k)
    have hn_sq : Integrable (fun ω ↦
        ‖gradOracle (k + 1) (x (k + 1) ω) ω - gradient f (x (k + 1) ω)‖ ^ (2 : ℕ)) μ :=
      (hn_L2 k).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
    have hξ_int : Integrable (fun ω ↦ ‖mvrStepNoise α f x gradOracle k ω‖ ^ (2 : ℕ)) μ :=
      (hξ_L2 k).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
    have h1_int : Integrable (fun ω ↦ 8 * (1 - α) ^ (2 : ℕ) * L_g ^ (2 : ℕ) *
        ‖x (k + 1) ω - x k ω‖ ^ (2 : ℕ)) μ := hr_sq.const_mul _
    have h2_int : Integrable (fun ω ↦ 2 * α ^ (2 : ℕ) *
        ‖gradOracle (k + 1) (x (k + 1) ω) ω - gradient f (x (k + 1) ω)‖ ^ (2 : ℕ)) μ :=
      hn_sq.const_mul _
    have hmono := integral_mono hξ_int (h1_int.add h2_int) (norm_mvrStepNoise_sq_le hf_g hLip k)
    simp only [Pi.add_apply] at hmono
    rw [integral_add h1_int h2_int, integral_const_mul, integral_const_mul] at hmono
    have hnv := mul_le_mul_of_nonneg_left (hn_var k) (mul_nonneg zero_le_two (sq_nonneg α))
    linarith
  have hunroll := unroll_scalar_rec (sq_nonneg (1 - α))
    (a := fun k ↦ ∫ ω, ‖g k ω - gradient f (x k ω)‖ ^ (2 : ℕ) ∂μ) hstep t
  have hpow : ∀ n : ℕ, ((1 - α) ^ (2 : ℕ)) ^ n = (1 - α) ^ (2 * n) := fun n ↦ by rw [← pow_mul]
  simp_rw [hpow, mul_add, Finset.sum_add_distrib] at hunroll
  have hinit : (1 - α) ^ (2 * t) * ∫ ω, ‖g 0 ω - gradient f (x 0 ω)‖ ^ (2 : ℕ) ∂μ ≤
      (1 - α) ^ (2 * t) * σ_g0 ^ (2 : ℕ) :=
    mul_le_mul_of_nonneg_left hε0_sq (pow_nonneg (sub_nonneg.mpr hα1) _)
  have hbias_eq : ∑ k ∈ Finset.range t, (1 - α) ^ (2 * (t - 1 - k)) *
        (8 * (1 - α) ^ (2 : ℕ) * L_g ^ (2 : ℕ) * ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ (2 : ℕ) ∂μ) =
      8 * (1 - α) ^ (2 : ℕ) * L_g ^ (2 : ℕ) *
        ∑ k ∈ Finset.range t, (1 - α) ^ (2 * (t - 1 - k)) *
          ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ (2 : ℕ) ∂μ := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hnoise : ∑ k ∈ Finset.range t, (1 - α) ^ (2 * (t - 1 - k)) *
        (2 * α ^ (2 : ℕ) * σ_g ^ (2 : ℕ)) ≤ 2 * α * σ_g ^ (2 : ℕ) := by
    rw [← Finset.sum_mul, mvr_sum_range_rev (fun m _ ↦ (1 - α) ^ (2 * m)) t]
    exact (mul_le_mul_of_nonneg_right (geom_sum_one_sub_sq_le_inv hα0 hα1 t)
      (by positivity)).trans_eq (by field_simp [hα0.ne'])
  linarith [hunroll, hinit, hbias_eq, hnoise]

/-- Single-step `(3 / 2)`-moment bound for MVR gradient estimation (`α ∈ (0, 1]`, `γ > 0`). -/
theorem mvr_grad_momentum_step_bound {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} {L_g γ σ_g0 σ_g : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hγ : 0 < γ) (hσg0 : 0 ≤ σ_g0) (hσg : 0 ≤ σ_g)
    (hf_g : TauCeti.HasLipschitzGrad L_g f (gradient f))
    (hLip : ∀ t ω y z, ‖gradOracle t y ω - gradOracle t z ω‖ ≤ L_g * ‖y - z‖)
    (hg : IsMVRGradMomentum α x g gradOracle)
    (hx_meas : ∀ s, AEStronglyMeasurable (x s) μ)
    (hr_int : ∀ k, Integrable (fun ω ↦ ‖x (k + 1) ω - x k ω‖ ^ (3 : ℕ)) μ)
    (hε0_meas : StronglyMeasurable[ℱ 0] (fun ω ↦ g 0 ω - gradient f (x 0 ω)))
    (hε0_L2 : MemLp (fun ω ↦ g 0 ω - gradient f (x 0 ω)) 2 μ)
    (hε0_sq : ∫ ω, ‖g 0 ω - gradient f (x 0 ω)‖ ^ (2 : ℕ) ∂μ ≤ σ_g0 ^ (2 : ℕ))
    (hξ_md : IsMartingaleDifference (mvrStepNoise α f x gradOracle) ℱ μ)
    (hn_L2 : ∀ k, MemLp
      (fun ω ↦ gradOracle (k + 1) (x (k + 1) ω) ω - gradient f (x (k + 1) ω)) 2 μ)
    (hn_var : ∀ k, ∫ ω, ‖gradOracle (k + 1) (x (k + 1) ω) ω -
        gradient f (x (k + 1) ω)‖ ^ (2 : ℕ) ∂μ ≤ σ_g ^ (2 : ℕ))
    (t : ℕ) :
    ∫ ω, ‖g t ω - gradient f (x t ω)‖ ^ ((3 : ℝ) / 2) ∂μ ≤
      (1 - α) ^ ((3 : ℝ) * (t : ℝ) / 2) * σ_g0 ^ ((3 : ℝ) / 2) +
        2 * α ^ ((3 : ℝ) / 4) * σ_g ^ ((3 : ℝ) / 2) +
        8 * (1 - α) ^ ((3 : ℝ) / 2) * L_g ^ ((3 : ℝ) / 2) / (α * γ ^ ((3 : ℝ) / 2)) +
        8 * (1 - α) ^ ((3 : ℝ) / 2) * L_g ^ ((3 : ℝ) / 2) * γ ^ ((3 : ℝ) / 2) *
          ∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) *
            ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ (3 : ℕ) ∂μ := by
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  have hLg : 0 ≤ L_g := hf_g.nonneg
  have hξ_L2 := memLp_mvrStepNoise hf_g hLip hx_meas hr_int hξ_md hn_L2
  have hεt_L2 := (mvr_grad_err_meas_and_memLp hg hε0_meas hε0_L2 hξ_md hξ_L2 t).2
  have hlyap := integral_norm_rpow_three_halves_le_of_memLp hεt_L2
  have hsq := mvr_grad_sq_unroll hα0 hα1 hf_g hLip hg hx_meas hr_int hε0_meas hε0_L2 hε0_sq
    hξ_md hn_L2 hn_var t
  have hr_sum_nn : 0 ≤ ∑ k ∈ Finset.range t, (1 - α) ^ (2 * (t - 1 - k)) *
      ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ (2 : ℕ) ∂μ :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg h1α _) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hstep1 := hlyap.trans ((Real.rpow_le_rpow (integral_nonneg fun _ ↦ sq_nonneg _) hsq
    (by norm_num : (0 : ℝ) ≤ 3 / 4)).trans (add_three_rpow_le (by norm_num) (by norm_num)
      (mul_nonneg (pow_nonneg h1α _) (sq_nonneg _))
      (mul_nonneg (by positivity) hr_sum_nn) (by positivity)))
  have ht1 : ((1 - α) ^ (2 * t) * σ_g0 ^ (2 : ℕ)) ^ ((3 : ℝ) / 4) =
      (1 - α) ^ ((3 : ℝ) * (t : ℝ) / 2) * σ_g0 ^ ((3 : ℝ) / 2) := by
    rw [Real.mul_rpow (pow_nonneg h1α _) (sq_nonneg _), ← Real.rpow_natCast (1 - α) (2 * t),
      ← Real.rpow_mul h1α, ← Real.rpow_natCast σ_g0 2, ← Real.rpow_mul hσg0]
    congr 1
    · congr 1; push_cast; ring
    · norm_num
  have ht3 : (2 * α * σ_g ^ (2 : ℕ)) ^ ((3 : ℝ) / 4) ≤
      2 * α ^ ((3 : ℝ) / 4) * σ_g ^ ((3 : ℝ) / 2) := by
    rw [Real.mul_rpow (by positivity) (sq_nonneg _), Real.mul_rpow zero_le_two hα0.le,
      ← Real.rpow_natCast σ_g 2, ← Real.rpow_mul hσg]
    norm_num
    have h2 : (2 : ℝ) ^ ((3 : ℝ) / 4) ≤ 2 := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (3 : ℝ) / 4 ≤ 1)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (by positivity)) (by positivity)
  have h8 : (8 : ℝ) ^ ((3 : ℝ) / 4) ≤ 8 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 8) (by norm_num : (3 : ℝ) / 4 ≤ 1)
  have hcoef : (8 * (1 - α) ^ (2 : ℕ) * L_g ^ (2 : ℕ)) ^ ((3 : ℝ) / 4) ≤
      8 * (1 - α) ^ ((3 : ℝ) / 2) * L_g ^ ((3 : ℝ) / 2) := by
    rw [Real.mul_rpow (by positivity) (sq_nonneg _), Real.mul_rpow (by norm_num) (sq_nonneg _),
      ← Real.rpow_natCast (1 - α) 2, ← Real.rpow_mul h1α,
      ← Real.rpow_natCast L_g 2, ← Real.rpow_mul hLg]
    norm_num; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h8 (by positivity))
      (by positivity)
  have hsum_le : (∑ k ∈ Finset.range t, (1 - α) ^ (2 * (t - 1 - k)) *
        ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ (2 : ℕ) ∂μ) ^ ((3 : ℝ) / 4) ≤
      1 / (α * γ ^ ((3 : ℝ) / 2)) + γ ^ ((3 : ℝ) / 2) *
        ∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) *
          ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ (3 : ℕ) ∂μ := by
    have hsub := sum_rpow_le_rpow_sum (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num)
      (u := fun k ↦ (1 - α) ^ (2 * (t - 1 - k)) * ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ (2 : ℕ) ∂μ)
      (fun k ↦ mul_nonneg (pow_nonneg h1α _) (integral_nonneg fun _ ↦ sq_nonneg _)) t
    have hterm : ∀ k ∈ Finset.range t,
        ((1 - α) ^ (2 * (t - 1 - k)) * ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ (2 : ℕ) ∂μ) ^ ((3 : ℝ) / 4) ≤
          (1 - α) ^ ((3 : ℝ) * ((t - 1 - k : ℕ) : ℝ) / 2) * (1 / γ ^ ((3 : ℝ) / 2)) +
          (1 - α) ^ (t - 1 - k) * (γ ^ ((3 : ℝ) / 2) *
            ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ (3 : ℕ) ∂μ) := fun k _ ↦ by
      have hr2_nn : 0 ≤ ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ (2 : ℕ) ∂μ :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have hr3_nn : 0 ≤ ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ (3 : ℕ) ∂μ :=
        integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 3
      rw [Real.mul_rpow (pow_nonneg h1α _) hr2_nn,
        ← Real.rpow_natCast (1 - α) (2 * (t - 1 - k)), ← Real.rpow_mul h1α,
        show ((2 * (t - 1 - k) : ℕ) : ℝ) * ((3 : ℝ) / 4) =
          (3 : ℝ) * ((t - 1 - k : ℕ) : ℝ) / 2 by push_cast; ring]
      have hly := integral_sq_rpow_three_quarters_le (X := fun ω ↦ x (k + 1) ω - x k ω)
        (integrable_norm_sq_of_cube ((hx_meas (k + 1)).sub (hx_meas k)) (hr_int k)) (hr_int k)
      have hy := hly.trans (rpow_half_le_young hγ hr3_nn)
      have hm := mul_le_mul_of_nonneg_left hy
        (Real.rpow_nonneg h1α ((3 : ℝ) * ((t - 1 - k : ℕ) : ℝ) / 2))
      rw [mul_add] at hm
      have hpow_le := mul_le_mul_of_nonneg_right
        (mvr_one_sub_rpow_three_halves_le_pow hα0 hα1 (t - 1 - k)) (by positivity :
          0 ≤ γ ^ ((3 : ℝ) / 2) * ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ (3 : ℕ) ∂μ)
      linarith
    have hsplit := hsub.trans ((Finset.sum_le_sum hterm).trans_eq (Finset.sum_add_distrib))
    have hgeom : ∑ k ∈ Finset.range t, (1 - α) ^ ((3 : ℝ) * ((t - 1 - k : ℕ) : ℝ) / 2) *
          (1 / γ ^ ((3 : ℝ) / 2)) ≤ 1 / (α * γ ^ ((3 : ℝ) / 2)) := by
      rw [← Finset.sum_mul, mvr_sum_range_rev (fun m _ ↦ (1 - α) ^ ((3 : ℝ) * (m : ℝ) / 2)) t]
      exact (mul_le_mul_of_nonneg_right (geom_sum_one_sub_rpow_three_halves_le_inv hα0 hα1 t)
        (by positivity)).trans_eq (by ring)
    have hcube_eq : ∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) *
          (γ ^ ((3 : ℝ) / 2) * ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ (3 : ℕ) ∂μ) =
        γ ^ ((3 : ℝ) / 2) * ∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) *
          ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ (3 : ℕ) ∂μ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
    linarith
  have ht2 : (8 * (1 - α) ^ (2 : ℕ) * L_g ^ (2 : ℕ) * ∑ k ∈ Finset.range t,
        (1 - α) ^ (2 * (t - 1 - k)) * ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ (2 : ℕ) ∂μ) ^ ((3 : ℝ) / 4) ≤
      8 * (1 - α) ^ ((3 : ℝ) / 2) * L_g ^ ((3 : ℝ) / 2) / (α * γ ^ ((3 : ℝ) / 2)) +
        8 * (1 - α) ^ ((3 : ℝ) / 2) * L_g ^ ((3 : ℝ) / 2) * γ ^ ((3 : ℝ) / 2) *
          ∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) *
            ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ (3 : ℕ) ∂μ := by
    rw [Real.mul_rpow (by positivity) hr_sum_nn]
    exact (mul_le_mul hcoef hsum_le (Real.rpow_nonneg hr_sum_nn _) (by positivity)).trans_eq
      (by ring)
  linarith [hstep1, ht1, ht2, ht3]

/-- Time-averaged `(3 / 2)`-moment bound for MVR gradient momentum (`α ∈ (0, 1]`, `γ > 0`,
`T ≥ 1`), repairing the `α ^ (3 / 2)` variance exponent to `α ^ (3 / 4)` and retaining factor
`2`. -/
theorem mvr_grad_momentum_bound {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0} {L_g γ σ_g0 σ_g : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hγ : 0 < γ) (hσg0 : 0 ≤ σ_g0) (hσg : 0 ≤ σ_g)
    (hf_g : TauCeti.HasLipschitzGrad L_g f (gradient f))
    (hLip : ∀ t ω y z, ‖gradOracle t y ω - gradOracle t z ω‖ ≤ L_g * ‖y - z‖)
    (hg : IsMVRGradMomentum α x g gradOracle)
    (hx_meas : ∀ s, AEStronglyMeasurable (x s) μ)
    (hr_int : ∀ k, Integrable (fun ω ↦ ‖x (k + 1) ω - x k ω‖ ^ (3 : ℕ)) μ)
    (hε0_meas : StronglyMeasurable[ℱ 0] (fun ω ↦ g 0 ω - gradient f (x 0 ω)))
    (hε0_L2 : MemLp (fun ω ↦ g 0 ω - gradient f (x 0 ω)) 2 μ)
    (hε0_sq : ∫ ω, ‖g 0 ω - gradient f (x 0 ω)‖ ^ (2 : ℕ) ∂μ ≤ σ_g0 ^ (2 : ℕ))
    (hξ_md : IsMartingaleDifference (mvrStepNoise α f x gradOracle) ℱ μ)
    (hn_L2 : ∀ k, MemLp
      (fun ω ↦ gradOracle (k + 1) (x (k + 1) ω) ω - gradient f (x (k + 1) ω)) 2 μ)
    (hn_var : ∀ k, ∫ ω, ‖gradOracle (k + 1) (x (k + 1) ω) ω -
        gradient f (x (k + 1) ω)‖ ^ (2 : ℕ) ∂μ ≤ σ_g ^ (2 : ℕ))
    {T : ℕ} (hT : 1 ≤ T) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖g t ω - gradient f (x t ω)‖ ^ ((3 : ℝ) / 2) ∂μ ≤
      σ_g0 ^ ((3 : ℝ) / 2) / (α * (T : ℝ)) +
        2 * α ^ ((3 : ℝ) / 4) * σ_g ^ ((3 : ℝ) / 2) +
        8 * (1 - α) ^ ((3 : ℝ) / 2) * L_g ^ ((3 : ℝ) / 2) / (α * γ ^ ((3 : ℝ) / 2)) +
        8 * (1 - α) ^ ((3 : ℝ) / 2) * L_g ^ ((3 : ℝ) / 2) * γ ^ ((3 : ℝ) / 2) / α *
          ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖x (t + 1) ω - x t ω‖ ^ (3 : ℕ) ∂μ) := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  have hLg : 0 ≤ L_g := hf_g.nonneg
  have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) ↦
    mvr_grad_momentum_step_bound hα0 hα1 hγ hσg0 hσg hf_g hLip hg hx_meas hr_int hε0_meas hε0_L2
      hε0_sq hξ_md hn_L2 hn_var t
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, Finset.sum_const, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, nsmul_eq_mul, ← Finset.mul_sum] at hsum
  have h1 : (∑ t ∈ Finset.range T, (1 - α) ^ ((3 : ℝ) * (t : ℝ) / 2)) * σ_g0 ^ ((3 : ℝ) / 2) ≤
      (1 / α) * σ_g0 ^ ((3 : ℝ) / 2) :=
    mul_le_mul_of_nonneg_right (geom_sum_one_sub_rpow_three_halves_le_inv hα0 hα1 T)
      (Real.rpow_nonneg hσg0 _)
  have h4 := mul_le_mul_of_nonneg_left
    (sum_geom_rev_le hα0 hα1 (b := fun k ↦ ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ (3 : ℕ) ∂μ)
      (fun _ ↦ integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 3) T)
    (show 0 ≤ 8 * (1 - α) ^ ((3 : ℝ) / 2) * L_g ^ ((3 : ℝ) / 2) * γ ^ ((3 : ℝ) / 2) by positivity)
  have htot := mul_le_mul_of_nonneg_left (show ∑ t ∈ Finset.range T,
        ∫ ω, ‖g t ω - gradient f (x t ω)‖ ^ ((3 : ℝ) / 2) ∂μ ≤
      (1 / α) * σ_g0 ^ ((3 : ℝ) / 2) +
        (T : ℝ) * (2 * α ^ ((3 : ℝ) / 4) * σ_g ^ ((3 : ℝ) / 2)) +
        (T : ℝ) * (8 * (1 - α) ^ ((3 : ℝ) / 2) * L_g ^ ((3 : ℝ) / 2) /
          (α * γ ^ ((3 : ℝ) / 2))) +
        8 * (1 - α) ^ ((3 : ℝ) / 2) * L_g ^ ((3 : ℝ) / 2) * γ ^ ((3 : ℝ) / 2) *
          ((1 / α) * ∑ t ∈ Finset.range T, ∫ ω, ‖x (t + 1) ω - x t ω‖ ^ (3 : ℕ) ∂μ) by
      linarith [hsum, h1, h4]) (show (0 : ℝ) ≤ 1 / (T : ℝ) by positivity)
  exact htot.trans_eq (by field_simp [hT_pos.ne', hα0.ne', (Real.rpow_pos_of_pos hγ _).ne'])

end MVRRecursion

/-! ### 3. MVR Hyperparameters and Nonconvex Convergence (`β = 1`) -/

section MVRConvergence

private lemma rpow_prod3 {a b c p q r s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (a ^ p * b ^ q / c ^ r) ^ s = a ^ (p * s) * b ^ (q * s) / c ^ (r * s) := by
  rw [Real.div_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul ha, ← Real.rpow_mul hb, ← Real.rpow_mul hc]

private lemma rpow_prod4 {a b c d p q r t s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) :
    (a ^ p * b ^ q * c ^ r / d ^ t) ^ s =
      a ^ (p * s) * b ^ (q * s) * c ^ (r * s) / d ^ (t * s) := by
  rw [Real.div_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul ha, ← Real.rpow_mul hb, ← Real.rpow_mul hc, ← Real.rpow_mul hd]

section MVRParams

/-- MVR gradient momentum parameter `α = min 1 (2304 * (L_g ^ 2 / (M * σ_g)) ^ (6 / 11))` with
exact constant `72 * 32 = 2304`. -/
def mvrAlpha (L_g M σ_g : ℝ) : ℝ :=
  min 1 (2304 * (L_g ^ (2 : ℕ) / (M * σ_g)) ^ ((6 : ℝ) / 11))

theorem mvrAlpha_def (L_g M σ_g : ℝ) :
    mvrAlpha L_g M σ_g = min 1 (2304 * (L_g ^ (2 : ℕ) / (M * σ_g)) ^ ((6 : ℝ) / 11)) := by rfl

theorem mvrAlpha_le_one (L_g M σ_g : ℝ) : mvrAlpha L_g M σ_g ≤ 1 := min_le_left _ _

theorem mvrAlpha_pos {L_g M σ_g : ℝ} (hLg : 0 < L_g) (hM : 0 < M) (hσg : 0 < σ_g) :
    0 < mvrAlpha L_g M σ_g := by
  rw [mvrAlpha_def]; exact lt_min zero_lt_one (by positivity)

/-- Effective cubic Hessian variance coefficient `8 * 2304 ^ (11 / 4) * L_g ^ 3 + 73 * σ_h ^ 3`
for MVR gradient momentum with fresh Hessian oracles (`β = 1`). -/
def mvrEffHessCube (L_g σ_h : ℝ) : ℝ :=
  8 * (2304 : ℝ) ^ ((11 : ℝ) / 4) * L_g ^ (3 : ℕ) + 73 * σ_h ^ (3 : ℕ)

theorem mvrEffHessCube_def (L_g σ_h : ℝ) :
    mvrEffHessCube L_g σ_h =
      8 * (2304 : ℝ) ^ ((11 : ℝ) / 4) * L_g ^ (3 : ℕ) + 73 * σ_h ^ (3 : ℕ) := by rfl

theorem mvrEffHessCube_nonneg {L_g σ_h : ℝ} (hLg : 0 ≤ L_g) (hσh : 0 ≤ σ_h) :
    0 ≤ mvrEffHessCube L_g σ_h := by rw [mvrEffHessCube_def]; positivity

theorem mvrEffHessCube_pos {L_g σ_h : ℝ} (hLg : 0 < L_g) (hσh : 0 ≤ σ_h) :
    0 < mvrEffHessCube L_g σ_h := by rw [mvrEffHessCube_def]; positivity

/-- Combined initial gradient-noise contribution covering both the `α = 1` and `α < 1` regimes of
`mvrAlpha`. -/
def mvrInitNoise (M L_g σ_g σ_g0 : ℝ) (T : ℕ) : ℝ :=
  4 * σ_g0 ^ ((3 : ℝ) / 2) / (T : ℝ) +
    M ^ ((6 : ℝ) / 11) * σ_g ^ ((6 : ℝ) / 11) * σ_g0 ^ ((3 : ℝ) / 2) /
      (576 * L_g ^ ((12 : ℝ) / 11) * (T : ℝ))

theorem mvrInitNoise_def (M L_g σ_g σ_g0 : ℝ) (T : ℕ) :
    mvrInitNoise M L_g σ_g σ_g0 T =
      4 * σ_g0 ^ ((3 : ℝ) / 2) / (T : ℝ) +
        M ^ ((6 : ℝ) / 11) * σ_g ^ ((6 : ℝ) / 11) * σ_g0 ^ ((3 : ℝ) / 2) /
          (576 * L_g ^ ((12 : ℝ) / 11) * (T : ℝ)) := by rfl

@[simp] theorem mvrInitNoise_zero_init (M L_g σ_g : ℝ) (T : ℕ) :
    mvrInitNoise M L_g σ_g 0 T = 0 := by
  rw [mvrInitNoise_def, Real.zero_rpow (by norm_num : ((3 : ℝ) / 2) ≠ 0)]; simp

theorem mvrInitNoise_nonneg {M L_g σ_g σ_g0 : ℝ} (hM : 0 ≤ M) (hLg : 0 ≤ L_g) (hσg : 0 ≤ σ_g)
    (hσg0 : 0 ≤ σ_g0) (T : ℕ) : 0 ≤ mvrInitNoise M L_g σ_g σ_g0 T := by
  rw [mvrInitNoise_def]; positivity

/-- Optimized cubic regularization parameter `M` for MVR gradient momentum with `β = 1`, using
`(mvrEffHessCube L_g σ_h) ^ (1 / 2)` in the third branch. -/
def mvrOptM (L L_g σ_g σ_h F0 : ℝ) (T : ℕ) : ℝ :=
  max L (max
    (L_g ^ ((9 : ℝ) / 10) * σ_g ^ ((6 : ℝ) / 5) * (T : ℝ) ^ ((11 : ℝ) / 10) /
      F0 ^ ((11 : ℝ) / 10))
    ((mvrEffHessCube L_g σ_h) ^ ((1 : ℝ) / 2) * (T : ℝ) ^ ((1 : ℝ) / 2) /
      F0 ^ ((1 : ℝ) / 2)))

theorem mvrOptM_def (L L_g σ_g σ_h F0 : ℝ) (T : ℕ) :
    mvrOptM L L_g σ_g σ_h F0 T =
      max L (max
        (L_g ^ ((9 : ℝ) / 10) * σ_g ^ ((6 : ℝ) / 5) * (T : ℝ) ^ ((11 : ℝ) / 10) /
          F0 ^ ((11 : ℝ) / 10))
        ((mvrEffHessCube L_g σ_h) ^ ((1 : ℝ) / 2) * (T : ℝ) ^ ((1 : ℝ) / 2) /
          F0 ^ ((1 : ℝ) / 2))) := by rfl

theorem le_mvrOptM_left (L L_g σ_g σ_h F0 : ℝ) (T : ℕ) :
    L ≤ mvrOptM L L_g σ_g σ_h F0 T := le_max_left _ _

end MVRParams

section MVRConvergenceProofs

variable {d : ℕ} {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ m0} {f : EuclideanSpace ℝ (Fin d) → ℝ}
  {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {H : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
  {gradOracle : ℕ → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)}
  {hessOracle : ℕ → EuclideanSpace ℝ (Fin d) → Ω → Matrix (Fin d) (Fin d) ℝ}

private lemma mvr_avg_one_step_progress {L M fStar F0 : ℝ} (hM : 0 < M) (hLM : L ≤ M)
    (hf : TauCeti.HasLipschitzHessian L f)
    (hf_lb : ∀ y, fStar ≤ f y) (hF0 : ∫ ω, f (x 0 ω) ∂μ - fStar ≤ F0)
    (hH_symm : ∀ t ω, (H t ω).IsSymm)
    (hstep : ∀ t ω, IsCubicStep M (g t ω) (H t ω) (x t ω) (x (t + 1) ω))
    (hf_int : ∀ t, Integrable (fun ω ↦ f (x t ω)) μ)
    (hμ_int : ∀ t, Integrable (fun ω ↦ accuracyMeasure f M (x (t + 1) ω)) μ)
    (hr_int : ∀ t, Integrable (fun ω ↦ ‖x (t + 1) ω - x t ω‖ ^ (3 : ℕ)) μ)
    (hε_int : ∀ t, Integrable (fun ω ↦ ‖g t ω - gradient f (x t ω)‖ ^ ((3 : ℝ) / 2)) μ)
    (hHess_int : ∀ t, Integrable (fun ω ↦ ‖H t ω - hessianMatrix f (x t ω)‖ ^ (3 : ℕ)) μ)
    {T : ℕ} (hT : 1 ≤ T) :
    (1 / 1008 : ℝ) * ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        ∫ ω, accuracyMeasure f M (x (t + 1) ω) ∂μ) +
      M ^ ((3 : ℝ) / 2) / 72 * ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        ∫ ω, ‖x (t + 1) ω - x t ω‖ ^ (3 : ℕ) ∂μ) ≤
      Real.sqrt M * F0 / (T : ℝ) +
        4 * ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
          ∫ ω, ‖g t ω - gradient f (x t ω)‖ ^ ((3 : ℝ) / 2) ∂μ) +
        73 / M ^ ((3 : ℝ) / 2) * ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
          ∫ ω, ‖H t ω - hessianMatrix f (x t ω)‖ ^ (3 : ℕ) ∂μ) := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hsqrtM : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM
  have hM32 : 0 < M ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hM _
  have hM_mul_sqrt : M * Real.sqrt M = M ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow]; nth_rw 1 [← Real.rpow_one M]; rw [← Real.rpow_add hM]; norm_num
  have hM2_eq : Real.sqrt M * M ^ ((3 : ℝ) / 2) = M ^ (2 : ℕ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hM, ← Real.rpow_natCast M 2]; norm_num
  have hstep_int : ∀ t,
      (1 / 1008 : ℝ) * ∫ ω, accuracyMeasure f M (x (t + 1) ω) ∂μ +
        M ^ ((3 : ℝ) / 2) / 72 * ∫ ω, ‖x (t + 1) ω - x t ω‖ ^ (3 : ℕ) ∂μ ≤
      Real.sqrt M * (∫ ω, f (x t ω) ∂μ - ∫ ω, f (x (t + 1) ω) ∂μ) +
        4 * ∫ ω, ‖g t ω - gradient f (x t ω)‖ ^ ((3 : ℝ) / 2) ∂μ +
        73 / M ^ ((3 : ℝ) / 2) * ∫ ω, ‖H t ω - hessianMatrix f (x t ω)‖ ^ (3 : ℕ) ∂μ := by
    intro t
    have hpt : ∀ ω,
        (1 / 1008 : ℝ) * accuracyMeasure f M (x (t + 1) ω) +
          M ^ ((3 : ℝ) / 2) / 72 * ‖x (t + 1) ω - x t ω‖ ^ (3 : ℕ) ≤
        Real.sqrt M * (f (x t ω) - f (x (t + 1) ω)) +
          4 * ‖g t ω - gradient f (x t ω)‖ ^ ((3 : ℝ) / 2) +
          73 / M ^ ((3 : ℝ) / 2) * ‖H t ω - hessianMatrix f (x t ω)‖ ^ (3 : ℕ) := fun ω ↦ by
      have h1 := one_step_cubic_newton_progress hM hLM hf (hH_symm t ω) (hstep t ω)
      rw [norm_sub_rev (x t ω) (x (t + 1) ω), norm_sub_rev (gradient f (x t ω)) (g t ω),
        norm_sub_rev (hessianMatrix f (x t ω)) (H t ω)] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hsqrtM.le
      have hc1 : Real.sqrt M * (1 / (1008 * Real.sqrt M) *
          accuracyMeasure f M (x (t + 1) ω)) =
          (1 / 1008 : ℝ) * accuracyMeasure f M (x (t + 1) ω) := by field_simp [hsqrtM.ne']
      have hc2 : Real.sqrt M * (M * ‖x (t + 1) ω - x t ω‖ ^ (3 : ℕ) / 72) =
          M ^ ((3 : ℝ) / 2) / 72 * ‖x (t + 1) ω - x t ω‖ ^ (3 : ℕ) := by
        rw [← hM_mul_sqrt]; ring
      have hc3 : Real.sqrt M * (4 * ‖g t ω - gradient f (x t ω)‖ ^ ((3 : ℝ) / 2) /
          Real.sqrt M) = 4 * ‖g t ω - gradient f (x t ω)‖ ^ ((3 : ℝ) / 2) := by
        field_simp [hsqrtM.ne']
      have hc4 : Real.sqrt M * (73 * ‖H t ω - hessianMatrix f (x t ω)‖ ^ (3 : ℕ) /
          M ^ (2 : ℕ)) =
          73 / M ^ ((3 : ℝ) / 2) * ‖H t ω - hessianMatrix f (x t ω)‖ ^ (3 : ℕ) := by
        rw [← hM2_eq]; field_simp [hsqrtM.ne', hM32.ne']
      linarith [h2, hc1, hc2, hc3, hc4]
    have hl1 : Integrable (fun ω ↦ (1 / 1008 : ℝ) * accuracyMeasure f M (x (t + 1) ω)) μ :=
      (hμ_int t).const_mul _
    have hl2 : Integrable (fun ω ↦ M ^ ((3 : ℝ) / 2) / 72 *
        ‖x (t + 1) ω - x t ω‖ ^ (3 : ℕ)) μ := (hr_int t).const_mul _
    have hr1 : Integrable (fun ω ↦ Real.sqrt M * (f (x t ω) - f (x (t + 1) ω))) μ :=
      ((hf_int t).sub (hf_int (t + 1))).const_mul _
    have hr2 : Integrable (fun ω ↦ 4 * ‖g t ω - gradient f (x t ω)‖ ^ ((3 : ℝ) / 2)) μ :=
      (hε_int t).const_mul _
    have hr3 : Integrable (fun ω ↦ 73 / M ^ ((3 : ℝ) / 2) *
        ‖H t ω - hessianMatrix f (x t ω)‖ ^ (3 : ℕ)) μ := (hHess_int t).const_mul _
    have hr12 : Integrable (fun ω ↦ Real.sqrt M * (f (x t ω) - f (x (t + 1) ω)) +
        4 * ‖g t ω - gradient f (x t ω)‖ ^ ((3 : ℝ) / 2)) μ := hr1.add hr2
    have hmono := integral_mono (hl1.add hl2) (hr12.add hr3) hpt
    simp only [Pi.add_apply] at hmono
    rw [integral_add hl1 hl2, integral_add hr12 hr3, integral_add hr1 hr2,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_sub (hf_int t) (hf_int (t + 1))] at hmono
    exact hmono
  have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) ↦ hstep_int t
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_range_sub' (fun t ↦ ∫ ω, f (x t ω) ∂μ) T] at hsum
  have hfT : fStar ≤ ∫ ω, f (x T ω) ∂μ := by
    have h := integral_mono (integrable_const fStar) (hf_int T) (fun ω ↦ hf_lb (x T ω))
    simpa only [integral_const, smul_eq_mul, measureReal_def, measure_univ,
      ENNReal.toReal_one, one_mul] using h
  have hgap : Real.sqrt M * (∫ ω, f (x 0 ω) ∂μ - ∫ ω, f (x T ω) ∂μ) ≤ Real.sqrt M * F0 :=
    mul_le_mul_of_nonneg_left (by linarith) hsqrtM.le
  have havg := mul_le_mul_of_nonneg_left (show
      (1 / 1008 : ℝ) * ∑ t ∈ Finset.range T, ∫ ω, accuracyMeasure f M (x (t + 1) ω) ∂μ +
        M ^ ((3 : ℝ) / 2) / 72 * ∑ t ∈ Finset.range T,
          ∫ ω, ‖x (t + 1) ω - x t ω‖ ^ (3 : ℕ) ∂μ ≤
      Real.sqrt M * F0 +
        4 * ∑ t ∈ Finset.range T, ∫ ω, ‖g t ω - gradient f (x t ω)‖ ^ ((3 : ℝ) / 2) ∂μ +
        73 / M ^ ((3 : ℝ) / 2) * ∑ t ∈ Finset.range T,
          ∫ ω, ‖H t ω - hessianMatrix f (x t ω)‖ ^ (3 : ℕ) ∂μ by linarith)
    (show (0 : ℝ) ≤ 1 / (T : ℝ) by positivity)
  linarith [havg,
    show (1 / (T : ℝ)) * ((1 / 1008 : ℝ) * ∑ t ∈ Finset.range T,
        ∫ ω, accuracyMeasure f M (x (t + 1) ω) ∂μ +
      M ^ ((3 : ℝ) / 2) / 72 * ∑ t ∈ Finset.range T,
        ∫ ω, ‖x (t + 1) ω - x t ω‖ ^ (3 : ℕ) ∂μ) =
      (1 / 1008 : ℝ) * ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
          ∫ ω, accuracyMeasure f M (x (t + 1) ω) ∂μ) +
        M ^ ((3 : ℝ) / 2) / 72 * ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
          ∫ ω, ‖x (t + 1) ω - x t ω‖ ^ (3 : ℕ) ∂μ) by ring,
    show (1 / (T : ℝ)) * (Real.sqrt M * F0 +
        4 * ∑ t ∈ Finset.range T, ∫ ω, ‖g t ω - gradient f (x t ω)‖ ^ ((3 : ℝ) / 2) ∂μ +
        73 / M ^ ((3 : ℝ) / 2) * ∑ t ∈ Finset.range T,
          ∫ ω, ‖H t ω - hessianMatrix f (x t ω)‖ ^ (3 : ℕ) ∂μ) =
      Real.sqrt M * F0 / (T : ℝ) +
        4 * ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
          ∫ ω, ‖g t ω - gradient f (x t ω)‖ ^ ((3 : ℝ) / 2) ∂μ) +
        73 / M ^ ((3 : ℝ) / 2) * ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
          ∫ ω, ‖H t ω - hessianMatrix f (x t ω)‖ ^ (3 : ℕ) ∂μ) by ring]

/-- Nonconvex second-order convergence rate of Stochastic Cubic Newton with MVR gradient momentum
(`α = mvrAlpha L_g M σ_g`) and fresh Hessian oracles (`β = 1`) for any fixed `M ≥ L`. -/
theorem mvr_nonconvex_rate_fixed_M {L M L_g fStar F0 σ_g0 σ_g σ_h : ℝ}
    (hL : 0 < L) (hLM : L ≤ M) (hLg : 0 < L_g) (hσg0 : 0 ≤ σ_g0) (hσg : 0 < σ_g)
    (hf : TauCeti.HasLipschitzHessian L f)
    (hf_g : TauCeti.HasLipschitzGrad L_g f (gradient f))
    (hLip : ∀ t ω y z, ‖gradOracle t y ω - gradOracle t z ω‖ ≤ L_g * ‖y - z‖)
    (hf_lb : ∀ y, fStar ≤ f y) (hF0 : ∫ ω, f (x 0 ω) ∂μ - fStar ≤ F0)
    (hH_symm : ∀ t ω, (H t ω).IsSymm)
    (hstep : ∀ t ω, IsCubicStep M (g t ω) (H t ω) (x t ω) (x (t + 1) ω))
    (hg : IsMVRGradMomentum (mvrAlpha L_g M σ_g) x g gradOracle)
    (hH : IsHBHessMomentum 1 x H hessOracle)
    (hx_meas : ∀ s, AEStronglyMeasurable (x s) μ)
    (hf_int : ∀ t, Integrable (fun ω ↦ f (x t ω)) μ)
    (hμ_int : ∀ t, Integrable (fun ω ↦ accuracyMeasure f M (x (t + 1) ω)) μ)
    (hr_int : ∀ t, Integrable (fun ω ↦ ‖x (t + 1) ω - x t ω‖ ^ (3 : ℕ)) μ)
    (hHess_int : ∀ t, Integrable (fun ω ↦ ‖H t ω - hessianMatrix f (x t ω)‖ ^ (3 : ℕ)) μ)
    (hε0_meas : StronglyMeasurable[ℱ 0] (fun ω ↦ g 0 ω - gradient f (x 0 ω)))
    (hε0_L2 : MemLp (fun ω ↦ g 0 ω - gradient f (x 0 ω)) 2 μ)
    (hε0_sq : ∫ ω, ‖g 0 ω - gradient f (x 0 ω)‖ ^ (2 : ℕ) ∂μ ≤ σ_g0 ^ (2 : ℕ))
    (hξ_md : IsMartingaleDifference (mvrStepNoise (mvrAlpha L_g M σ_g) f x gradOracle) ℱ μ)
    (hn_L2 : ∀ k, MemLp
      (fun ω ↦ gradOracle (k + 1) (x (k + 1) ω) ω - gradient f (x (k + 1) ω)) 2 μ)
    (hn_var : ∀ k, ∫ ω, ‖gradOracle (k + 1) (x (k + 1) ω) ω -
        gradient f (x (k + 1) ω)‖ ^ (2 : ℕ) ∂μ ≤ σ_g ^ (2 : ℕ))
    (hN_cube : ∀ t, ∫ ω, ‖hessOracle t (x t ω) ω - hessianMatrix f (x t ω)‖ ^ (3 : ℕ) ∂μ ≤
      σ_h ^ (3 : ℕ))
    {T : ℕ} (hT : 1 ≤ T) :
    (1 / 1008 : ℝ) * ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        ∫ ω, accuracyMeasure f M (x (t + 1) ω) ∂μ) ≤
      Real.sqrt M * F0 / (T : ℝ) +
        mvrInitNoise M L_g σ_g σ_g0 T +
        (8 * (2304 : ℝ) ^ ((3 : ℝ) / 4) + 1 / 72) *
          (L_g ^ ((9 : ℝ) / 11) * σ_g ^ ((12 : ℝ) / 11) / M ^ ((9 : ℝ) / 22)) +
        mvrEffHessCube L_g σ_h / M ^ ((3 : ℝ) / 2) := by
  have hM : 0 < M := lt_of_lt_of_le hL hLM
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  set α : ℝ := mvrAlpha L_g M σ_g
  set b : ℝ := 2304 * (L_g ^ (2 : ℕ) / (M * σ_g)) ^ ((6 : ℝ) / 11)
  have hα0 : 0 < α := mvrAlpha_pos hLg hM hσg
  have hα1 : α ≤ 1 := mvrAlpha_le_one L_g M σ_g
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  have hb_eq : b = 2304 * L_g ^ ((12 : ℝ) / 11) / (M ^ ((6 : ℝ) / 11) * σ_g ^ ((6 : ℝ) / 11)) := by
    simp only [b]
    rw [Real.div_rpow (sq_nonneg L_g) (by positivity), Real.mul_rpow hM.le hσg.le,
      ← Real.rpow_natCast L_g 2, ← Real.rpow_mul hLg.le]
    norm_num; ring
  have hξ_L2 := memLp_mvrStepNoise hf_g hLip hx_meas hr_int hξ_md hn_L2
  have hε_int : ∀ t, Integrable (fun ω ↦ ‖g t ω - gradient f (x t ω)‖ ^ ((3 : ℝ) / 2)) μ :=
    fun t ↦ integrable_norm_rpow_three_halves_of_memLp
      (mvr_grad_err_meas_and_memLp hg hε0_meas hε0_L2 hξ_md hξ_L2 t).2
  have hprog := mvr_avg_one_step_progress hM hLM hf hf_lb hF0 hH_symm hstep hf_int hμ_int hr_int
    hε_int hHess_int hT
  have hhess := mul_le_mul_of_nonneg_left (hb_hess_momentum_bound_beta_one hH hN_cube hT)
    (show 0 ≤ 73 / M ^ ((3 : ℝ) / 2) by positivity)
  have havg_r_nn : 0 ≤ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
      ∫ ω, ‖x (t + 1) ω - x t ω‖ ^ (3 : ℕ) ∂μ :=
    mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 3)
  rcases le_total b 1 with hb1 | hb1
  · have hαb : α = b := min_eq_right hb1
    set γ : ℝ := M ^ ((7 : ℝ) / 11) / (L_g ^ ((3 : ℝ) / 11) * σ_g ^ ((4 : ℝ) / 11))
    have hγ : 0 < γ := by positivity
    have h4grad := mul_le_mul_of_nonneg_left
      (mvr_grad_momentum_bound hα0 hα1 hγ hσg0 hσg.le hf_g hLip hg hx_meas hr_int hε0_meas hε0_L2
        hε0_sq hξ_md hn_L2 hn_var hT) (by norm_num : (0 : ℝ) ≤ 4)
    have h1α_le : (1 - α) ^ ((3 : ℝ) / 2) ≤ 1 := Real.rpow_le_one h1α (by linarith) (by norm_num)
    have hγ32 : γ ^ ((3 : ℝ) / 2) =
        M ^ ((21 : ℝ) / 22) / (L_g ^ ((9 : ℝ) / 22) * σ_g ^ ((6 : ℝ) / 11)) := by
      simp only [γ]
      rw [Real.div_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hM.le, ← Real.rpow_mul hLg.le, ← Real.rpow_mul hσg.le]; norm_num
    have hγ3 : γ ^ (3 : ℕ) =
        M ^ ((21 : ℝ) / 11) / (L_g ^ ((9 : ℝ) / 11) * σ_g ^ ((12 : ℝ) / 11)) := by
      simp only [γ]
      rw [div_pow, mul_pow, ← Real.rpow_natCast _ 3, ← Real.rpow_natCast _ 3,
        ← Real.rpow_natCast _ 3, ← Real.rpow_mul hM.le, ← Real.rpow_mul hLg.le,
        ← Real.rpow_mul hσg.le]; norm_num
    have hrat_bias : L_g ^ ((3 : ℝ) / 2) * γ ^ ((3 : ℝ) / 2) / α = M ^ ((3 : ℝ) / 2) / 2304 := by
      rw [hαb, hb_eq, hγ32]
      have hLsp : L_g ^ ((3 : ℝ) / 2) / L_g ^ ((9 : ℝ) / 22) = L_g ^ ((12 : ℝ) / 11) := by
        rw [← Real.rpow_sub hLg]; norm_num
      have hMsp : M ^ ((21 : ℝ) / 22) * M ^ ((6 : ℝ) / 11) = M ^ ((3 : ℝ) / 2) := by
        rw [← Real.rpow_add hM]; norm_num
      have hL12 : L_g ^ ((12 : ℝ) / 11) ≠ 0 := by positivity
      have hL9 : L_g ^ ((9 : ℝ) / 22) ≠ 0 := by positivity
      have hM6 : M ^ ((6 : ℝ) / 11) ≠ 0 := by positivity
      have hσ6 : σ_g ^ ((6 : ℝ) / 11) ≠ 0 := by positivity
      calc L_g ^ ((3 : ℝ) / 2) *
            (M ^ ((21 : ℝ) / 22) / (L_g ^ ((9 : ℝ) / 22) * σ_g ^ ((6 : ℝ) / 11))) /
            (2304 * L_g ^ ((12 : ℝ) / 11) / (M ^ ((6 : ℝ) / 11) * σ_g ^ ((6 : ℝ) / 11)))
          = (L_g ^ ((3 : ℝ) / 2) / L_g ^ ((9 : ℝ) / 22)) *
              (M ^ ((21 : ℝ) / 22) * M ^ ((6 : ℝ) / 11)) * σ_g ^ ((6 : ℝ) / 11) /
              (2304 * L_g ^ ((12 : ℝ) / 11) * σ_g ^ ((6 : ℝ) / 11)) := by
            field_simp [hL12, hL9, hM6, hσ6]
        _ = M ^ ((3 : ℝ) / 2) / 2304 := by rw [hLsp, hMsp]; field_simp [hL12, hσ6]
    have hbias_coef : 32 * (1 - α) ^ ((3 : ℝ) / 2) * L_g ^ ((3 : ℝ) / 2) * γ ^ ((3 : ℝ) / 2) / α ≤
        M ^ ((3 : ℝ) / 2) / 72 := by
      have h1 := mul_le_mul_of_nonneg_right h1α_le
        (show 0 ≤ 32 * (M ^ ((3 : ℝ) / 2) / 2304) by positivity)
      rw [← hrat_bias] at h1; linarith [h1,
        show (1 - α) ^ ((3 : ℝ) / 2) * (32 * (L_g ^ ((3 : ℝ) / 2) * γ ^ ((3 : ℝ) / 2) / α)) =
          32 * (1 - α) ^ ((3 : ℝ) / 2) * L_g ^ ((3 : ℝ) / 2) * γ ^ ((3 : ℝ) / 2) / α by ring,
        show (1 : ℝ) * (32 * (M ^ ((3 : ℝ) / 2) / 2304)) = M ^ ((3 : ℝ) / 2) / 72 by ring]
    have hbias_mul := mul_le_mul_of_nonneg_right hbias_coef havg_r_nn
    have hbias_const : 32 * (1 - α) ^ ((3 : ℝ) / 2) * L_g ^ ((3 : ℝ) / 2) /
          (α * γ ^ ((3 : ℝ) / 2)) ≤
        (1 / 72 : ℝ) * (L_g ^ ((9 : ℝ) / 11) * σ_g ^ ((12 : ℝ) / 11) / M ^ ((9 : ℝ) / 22)) := by
      have hγ_sq : γ ^ ((3 : ℝ) / 2) * γ ^ ((3 : ℝ) / 2) = γ ^ (3 : ℕ) := by
        rw [← Real.rpow_add hγ]; norm_num
      have hrat2 : L_g ^ ((3 : ℝ) / 2) / (α * γ ^ ((3 : ℝ) / 2)) =
          M ^ ((3 : ℝ) / 2) / (2304 * γ ^ (3 : ℕ)) := by
        have hγ32_ne : γ ^ ((3 : ℝ) / 2) ≠ 0 := by positivity
        calc L_g ^ ((3 : ℝ) / 2) / (α * γ ^ ((3 : ℝ) / 2))
            = (L_g ^ ((3 : ℝ) / 2) * γ ^ ((3 : ℝ) / 2) / α) /
                (γ ^ ((3 : ℝ) / 2) * γ ^ ((3 : ℝ) / 2)) := by field_simp [hα0.ne', hγ32_ne]
          _ = M ^ ((3 : ℝ) / 2) / (2304 * γ ^ (3 : ℕ)) := by rw [hrat_bias, hγ_sq]; ring
      have hMγ3 : M ^ ((3 : ℝ) / 2) / γ ^ (3 : ℕ) =
          L_g ^ ((9 : ℝ) / 11) * σ_g ^ ((12 : ℝ) / 11) / M ^ ((9 : ℝ) / 22) := by
        have hMsp : M ^ ((3 : ℝ) / 2) / M ^ ((21 : ℝ) / 11) = (M ^ ((9 : ℝ) / 22))⁻¹ := by
          rw [← Real.rpow_sub hM, ← Real.rpow_neg hM.le]; norm_num
        rw [hγ3, div_div_eq_mul_div, mul_div_right_comm, hMsp]; ring
      have h1 := mul_le_mul_of_nonneg_right h1α_le
        (show 0 ≤ 32 * (M ^ ((3 : ℝ) / 2) / (2304 * γ ^ (3 : ℕ))) by positivity)
      rw [← hrat2] at h1
      linarith [h1,
        show (1 - α) ^ ((3 : ℝ) / 2) * (32 * (L_g ^ ((3 : ℝ) / 2) / (α * γ ^ ((3 : ℝ) / 2)))) =
          32 * (1 - α) ^ ((3 : ℝ) / 2) * L_g ^ ((3 : ℝ) / 2) / (α * γ ^ ((3 : ℝ) / 2)) by ring,
        show (1 : ℝ) * (32 * (M ^ ((3 : ℝ) / 2) / (2304 * γ ^ (3 : ℕ)))) =
          (1 / 72 : ℝ) * (M ^ ((3 : ℝ) / 2) / γ ^ (3 : ℕ)) by ring, hMγ3]
    have hvar_eq : 8 * α ^ ((3 : ℝ) / 4) * σ_g ^ ((3 : ℝ) / 2) =
        8 * (2304 : ℝ) ^ ((3 : ℝ) / 4) *
          (L_g ^ ((9 : ℝ) / 11) * σ_g ^ ((12 : ℝ) / 11) / M ^ ((9 : ℝ) / 22)) := by
      rw [hαb, hb_eq, Real.div_rpow (by positivity) (by positivity),
        Real.mul_rpow (by norm_num) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hLg.le, ← Real.rpow_mul hM.le, ← Real.rpow_mul hσg.le]
      have hσ_sp : σ_g ^ ((3 : ℝ) / 2) / σ_g ^ ((9 : ℝ) / 22) = σ_g ^ ((12 : ℝ) / 11) := by
        rw [← Real.rpow_sub hσg]; norm_num
      norm_num; rw [← hσ_sp]; ring
    have hinit_le : 4 * (σ_g0 ^ ((3 : ℝ) / 2) / (α * (T : ℝ))) ≤
        mvrInitNoise M L_g σ_g σ_g0 T := by
      rw [hαb, hb_eq, mvrInitNoise_def]
      have h1 : 4 * (σ_g0 ^ ((3 : ℝ) / 2) /
          (2304 * L_g ^ ((12 : ℝ) / 11) / (M ^ ((6 : ℝ) / 11) * σ_g ^ ((6 : ℝ) / 11)) *
            (T : ℝ))) =
          M ^ ((6 : ℝ) / 11) * σ_g ^ ((6 : ℝ) / 11) * σ_g0 ^ ((3 : ℝ) / 2) /
            (576 * L_g ^ ((12 : ℝ) / 11) * (T : ℝ)) := by
        have hL12 : L_g ^ ((12 : ℝ) / 11) ≠ 0 := by positivity
        have hM6 : M ^ ((6 : ℝ) / 11) ≠ 0 := by positivity
        have hσ6 : σ_g ^ ((6 : ℝ) / 11) ≠ 0 := by positivity
        field_simp [hL12, hM6, hσ6, hT_pos.ne']; ring
      have hnn : 0 ≤ 4 * σ_g0 ^ ((3 : ℝ) / 2) / (T : ℝ) := by positivity
      linarith
    have hhess_le : 73 / M ^ ((3 : ℝ) / 2) * σ_h ^ (3 : ℕ) ≤
        mvrEffHessCube L_g σ_h / M ^ ((3 : ℝ) / 2) := by
      rw [mvrEffHessCube_def, add_div]
      have hnn : 0 ≤ 8 * (2304 : ℝ) ^ ((11 : ℝ) / 4) * L_g ^ (3 : ℕ) / M ^ ((3 : ℝ) / 2) := by
        positivity
      linarith [show 73 / M ^ ((3 : ℝ) / 2) * σ_h ^ (3 : ℕ) =
        73 * σ_h ^ (3 : ℕ) / M ^ ((3 : ℝ) / 2) by ring]
    ring_nf at hprog h4grad hhess hbias_mul hbias_const hvar_eq hinit_le hhess_le ⊢
    linarith
  · have hα_one : α = 1 := min_eq_left hb1
    have h4grad := mul_le_mul_of_nonneg_left
      (mvr_grad_momentum_bound hα0 hα1 zero_lt_one hσg0 hσg.le hf_g hLip hg hx_meas hr_int
        hε0_meas hε0_L2 hε0_sq hξ_md hn_L2 hn_var hT) (by norm_num : (0 : ℝ) ≤ 4)
    rw [hα_one, sub_self, one_mul, Real.one_rpow, mul_one,
      Real.zero_rpow (by norm_num : ((3 : ℝ) / 2) ≠ 0)] at h4grad
    have hσ_le : σ_g ^ ((6 : ℝ) / 11) ≤ 2304 * L_g ^ ((12 : ℝ) / 11) / M ^ ((6 : ℝ) / 11) := by
      rw [hb_eq, le_div_iff₀ (by positivity)] at hb1
      exact (le_div_iff₀ (by positivity)).mpr (by linarith)
    have hσ32 : σ_g ^ ((3 : ℝ) / 2) ≤
        (2304 : ℝ) ^ ((11 : ℝ) / 4) * L_g ^ (3 : ℕ) / M ^ ((3 : ℝ) / 2) := by
      have hrp := Real.rpow_le_rpow (by positivity) hσ_le (show (0 : ℝ) ≤ 11 / 4 by norm_num)
      rw [← Real.rpow_mul hσg.le, Real.div_rpow (by positivity) (by positivity),
        Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hLg.le,
        ← Real.rpow_mul hM.le] at hrp
      norm_num at hrp; simpa only [Real.rpow_ofNat] using hrp
    have h8σ := mul_le_mul_of_nonneg_left hσ32 (by norm_num : (0 : ℝ) ≤ 8)
    have hinit_le : 4 * (σ_g0 ^ ((3 : ℝ) / 2) / (T : ℝ)) ≤ mvrInitNoise M L_g σ_g σ_g0 T := by
      rw [mvrInitNoise_def]
      have hnn : 0 ≤ M ^ ((6 : ℝ) / 11) * σ_g ^ ((6 : ℝ) / 11) * σ_g0 ^ ((3 : ℝ) / 2) /
          (576 * L_g ^ ((12 : ℝ) / 11) * (T : ℝ)) := by positivity
      linarith [show 4 * (σ_g0 ^ ((3 : ℝ) / 2) / (T : ℝ)) =
        4 * σ_g0 ^ ((3 : ℝ) / 2) / (T : ℝ) by ring]
    have hmid_nn : 0 ≤ (8 * (2304 : ℝ) ^ ((3 : ℝ) / 4) + 1 / 72) *
        (L_g ^ ((9 : ℝ) / 11) * σ_g ^ ((12 : ℝ) / 11) / M ^ ((9 : ℝ) / 22)) := by positivity
    have hr_term_nn : 0 ≤ M ^ ((3 : ℝ) / 2) / 72 * ((1 / (T : ℝ)) *
        ∑ t ∈ Finset.range T, ∫ ω, ‖x (t + 1) ω - x t ω‖ ^ (3 : ℕ) ∂μ) :=
      mul_nonneg (by positivity) havg_r_nn
    rw [mvrEffHessCube_def]
    ring_nf at hprog h4grad hhess h8σ hinit_le hmid_nn hr_term_nn ⊢
    linarith

/-- Nonconvex second-order convergence rate of Stochastic Cubic Newton with MVR gradient momentum
and fresh Hessian oracles (`β = 1`) at the optimized regularization
`M = mvrOptM L L_g σ_g σ_h F0 T`. -/
theorem mvr_nonconvex_rate_opt_M {L L_g fStar F0 σ_g0 σ_g σ_h : ℝ} {T : ℕ}
    (hL : 0 < L) (hLg : 0 < L_g) (hF0_pos : 0 < F0) (hσg0 : 0 ≤ σ_g0) (hσg : 0 < σ_g)
    (hσh : 0 ≤ σ_h)
    (hf : TauCeti.HasLipschitzHessian L f)
    (hf_g : TauCeti.HasLipschitzGrad L_g f (gradient f))
    (hLip : ∀ t ω y z, ‖gradOracle t y ω - gradOracle t z ω‖ ≤ L_g * ‖y - z‖)
    (hf_lb : ∀ y, fStar ≤ f y) (hF0 : ∫ ω, f (x 0 ω) ∂μ - fStar ≤ F0)
    (hH_symm : ∀ t ω, (H t ω).IsSymm)
    (hstep : ∀ t ω,
      IsCubicStep (mvrOptM L L_g σ_g σ_h F0 T) (g t ω) (H t ω) (x t ω) (x (t + 1) ω))
    (hg : IsMVRGradMomentum (mvrAlpha L_g (mvrOptM L L_g σ_g σ_h F0 T) σ_g) x g gradOracle)
    (hH : IsHBHessMomentum 1 x H hessOracle)
    (hx_meas : ∀ s, AEStronglyMeasurable (x s) μ)
    (hf_int : ∀ t, Integrable (fun ω ↦ f (x t ω)) μ)
    (hμ_int : ∀ t, Integrable (fun ω ↦
      accuracyMeasure f (mvrOptM L L_g σ_g σ_h F0 T) (x (t + 1) ω)) μ)
    (hr_int : ∀ t, Integrable (fun ω ↦ ‖x (t + 1) ω - x t ω‖ ^ (3 : ℕ)) μ)
    (hHess_int : ∀ t, Integrable (fun ω ↦ ‖H t ω - hessianMatrix f (x t ω)‖ ^ (3 : ℕ)) μ)
    (hε0_meas : StronglyMeasurable[ℱ 0] (fun ω ↦ g 0 ω - gradient f (x 0 ω)))
    (hε0_L2 : MemLp (fun ω ↦ g 0 ω - gradient f (x 0 ω)) 2 μ)
    (hε0_sq : ∫ ω, ‖g 0 ω - gradient f (x 0 ω)‖ ^ (2 : ℕ) ∂μ ≤ σ_g0 ^ (2 : ℕ))
    (hξ_md : IsMartingaleDifference
      (mvrStepNoise (mvrAlpha L_g (mvrOptM L L_g σ_g σ_h F0 T) σ_g) f x gradOracle) ℱ μ)
    (hn_L2 : ∀ k, MemLp
      (fun ω ↦ gradOracle (k + 1) (x (k + 1) ω) ω - gradient f (x (k + 1) ω)) 2 μ)
    (hn_var : ∀ k, ∫ ω, ‖gradOracle (k + 1) (x (k + 1) ω) ω -
        gradient f (x (k + 1) ω)‖ ^ (2 : ℕ) ∂μ ≤ σ_g ^ (2 : ℕ))
    (hN_cube : ∀ t, ∫ ω, ‖hessOracle t (x t ω) ω - hessianMatrix f (x t ω)‖ ^ (3 : ℕ) ∂μ ≤
      σ_h ^ (3 : ℕ))
    (hT : 1 ≤ T) :
    (1 / 1008 : ℝ) * ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        ∫ ω, accuracyMeasure f (mvrOptM L L_g σ_g σ_h F0 T) (x (t + 1) ω) ∂μ) ≤
      Real.sqrt L * F0 / (T : ℝ) +
        (1 + 8 * (2304 : ℝ) ^ ((3 : ℝ) / 4) + 1 / 72) *
          ((L_g * F0 / (T : ℝ)) ^ ((9 : ℝ) / 20) * σ_g ^ ((6 : ℝ) / 10)) +
        2 * (F0 ^ ((3 : ℝ) / 4) * (mvrEffHessCube L_g σ_h) ^ ((1 : ℝ) / 4) /
          (T : ℝ) ^ ((3 : ℝ) / 4)) +
        mvrInitNoise (mvrOptM L L_g σ_g σ_h F0 T) L_g σ_g σ_g0 T := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  set Hcube : ℝ := mvrEffHessCube L_g σ_h
  set M : ℝ := mvrOptM L L_g σ_g σ_h F0 T
  set M₂ : ℝ := L_g ^ ((9 : ℝ) / 10) * σ_g ^ ((6 : ℝ) / 5) * (T : ℝ) ^ ((11 : ℝ) / 10) /
    F0 ^ ((11 : ℝ) / 10)
  set M₃ : ℝ := Hcube ^ ((1 : ℝ) / 2) * (T : ℝ) ^ ((1 : ℝ) / 2) / F0 ^ ((1 : ℝ) / 2)
  have hH_pos : 0 < Hcube := mvrEffHessCube_pos hLg hσh
  have hM₁ : L ≤ M := le_max_left _ _
  have hM₂ : M₂ ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hM₃ : M₃ ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have hfixed := mvr_nonconvex_rate_fixed_M hL hM₁ hLg hσg0 hσg hf hf_g hLip hf_lb hF0 hH_symm
    hstep hg hH hx_meas hf_int hμ_int hr_int hHess_int hε0_meas hε0_L2 hε0_sq hξ_md hn_L2 hn_var
    hN_cube hT
  have hgrad_eq : (L_g * F0 / (T : ℝ)) ^ ((9 : ℝ) / 20) * σ_g ^ ((6 : ℝ) / 10) =
      L_g ^ ((9 : ℝ) / 20) * F0 ^ ((9 : ℝ) / 20) * σ_g ^ ((6 : ℝ) / 10) /
        (T : ℝ) ^ ((9 : ℝ) / 20) := by
    rw [Real.div_rpow (by positivity) hT_pos.le, Real.mul_rpow hLg.le hF0_pos.le]; ring
  have hsqrt_M₂ : Real.sqrt M₂ * F0 / (T : ℝ) =
      (L_g * F0 / (T : ℝ)) ^ ((9 : ℝ) / 20) * σ_g ^ ((6 : ℝ) / 10) := by
    rw [hgrad_eq, Real.sqrt_eq_rpow, show M₂ ^ ((1 : ℝ) / 2) = _ from
      rpow_prod4 hLg.le hσg.le hT_pos.le hF0_pos.le]
    have hF : F0 / F0 ^ ((11 : ℝ) / 20) = F0 ^ ((9 : ℝ) / 20) := by
      nth_rw 1 [← Real.rpow_one F0]; rw [← Real.rpow_sub hF0_pos]; norm_num
    have hTt : (T : ℝ) ^ ((11 : ℝ) / 20) / (T : ℝ) = ((T : ℝ) ^ ((9 : ℝ) / 20))⁻¹ := by
      nth_rw 2 [← Real.rpow_one (T : ℝ)]; rw [← Real.rpow_sub hT_pos, ← Real.rpow_neg hT_pos.le]
      norm_num
    norm_num; rw [← hF]
    calc L_g ^ ((9 : ℝ) / 20) * σ_g ^ ((3 : ℝ) / 5) * (T : ℝ) ^ ((11 : ℝ) / 20) /
            F0 ^ ((11 : ℝ) / 20) * F0 / (T : ℝ)
        = L_g ^ ((9 : ℝ) / 20) * (F0 / F0 ^ ((11 : ℝ) / 20)) * σ_g ^ ((3 : ℝ) / 5) *
            ((T : ℝ) ^ ((11 : ℝ) / 20) / (T : ℝ)) := by ring
      _ = _ := by rw [hTt]; ring
  have hsqrt_M₃ : Real.sqrt M₃ * F0 / (T : ℝ) =
      F0 ^ ((3 : ℝ) / 4) * Hcube ^ ((1 : ℝ) / 4) / (T : ℝ) ^ ((3 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, show M₃ ^ ((1 : ℝ) / 2) = _ from
      rpow_prod3 hH_pos.le hT_pos.le hF0_pos.le]
    have hF : F0 / F0 ^ ((1 : ℝ) / 4) = F0 ^ ((3 : ℝ) / 4) := by
      nth_rw 1 [← Real.rpow_one F0]; rw [← Real.rpow_sub hF0_pos]; norm_num
    have hTt : (T : ℝ) ^ ((1 : ℝ) / 4) / (T : ℝ) = ((T : ℝ) ^ ((3 : ℝ) / 4))⁻¹ := by
      nth_rw 2 [← Real.rpow_one (T : ℝ)]; rw [← Real.rpow_sub hT_pos, ← Real.rpow_neg hT_pos.le]
      norm_num
    norm_num; rw [← hF]
    calc Hcube ^ ((1 : ℝ) / 4) * (T : ℝ) ^ ((1 : ℝ) / 4) / F0 ^ ((1 : ℝ) / 4) * F0 / (T : ℝ)
        = (F0 / F0 ^ ((1 : ℝ) / 4)) * Hcube ^ ((1 : ℝ) / 4) *
            ((T : ℝ) ^ ((1 : ℝ) / 4) / (T : ℝ)) := by ring
      _ = _ := by rw [hTt]; ring
  have hsqrt_M : Real.sqrt M * F0 / (T : ℝ) ≤
      Real.sqrt L * F0 / (T : ℝ) +
        (L_g * F0 / (T : ℝ)) ^ ((9 : ℝ) / 20) * σ_g ^ ((6 : ℝ) / 10) +
        F0 ^ ((3 : ℝ) / 4) * Hcube ^ ((1 : ℝ) / 4) / (T : ℝ) ^ ((3 : ℝ) / 4) := by
    have hmax : Real.sqrt M ≤ Real.sqrt L + Real.sqrt M₂ + Real.sqrt M₃ := by
      have hcases : M = L ∨ M = M₂ ∨ M = M₃ := by
        simp only [M, mvrOptM_def, M₂, M₃, Hcube]
        rcases max_cases L _ with ⟨h, _⟩ | ⟨h, _⟩
        · exact Or.inl h
        · rw [h]; rcases max_cases M₂ M₃ with ⟨h2, _⟩ | ⟨h2, _⟩
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr h2)
      rcases hcases with h | h | h <;> rw [h] <;>
        linarith [Real.sqrt_nonneg L, Real.sqrt_nonneg M₂, Real.sqrt_nonneg M₃]
    have hmul := mul_le_mul_of_nonneg_right hmax (show 0 ≤ F0 / (T : ℝ) by positivity)
    ring_nf at hmul hsqrt_M₂ hsqrt_M₃ ⊢; linarith
  have hterm_M₂ : L_g ^ ((9 : ℝ) / 11) * σ_g ^ ((12 : ℝ) / 11) / M ^ ((9 : ℝ) / 22) ≤
      (L_g * F0 / (T : ℝ)) ^ ((9 : ℝ) / 20) * σ_g ^ ((6 : ℝ) / 10) := by
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (Real.rpow_le_rpow (by positivity) hM₂ (by norm_num))).trans_eq ?_
    rw [hgrad_eq, show M₂ ^ ((9 : ℝ) / 22) = _ from rpow_prod4 hLg.le hσg.le hT_pos.le hF0_pos.le]
    have hLsp : L_g ^ ((9 : ℝ) / 11) / L_g ^ ((81 : ℝ) / 220) = L_g ^ ((9 : ℝ) / 20) := by
      rw [← Real.rpow_sub hLg]; norm_num
    have hσsp : σ_g ^ ((12 : ℝ) / 11) / σ_g ^ ((27 : ℝ) / 55) = σ_g ^ ((3 : ℝ) / 5) := by
      rw [← Real.rpow_sub hσg]; norm_num
    norm_num; rw [div_div_eq_mul_div, ← hLsp, ← hσsp]; ring
  have hterm_M₃ : Hcube / M ^ ((3 : ℝ) / 2) ≤
      F0 ^ ((3 : ℝ) / 4) * Hcube ^ ((1 : ℝ) / 4) / (T : ℝ) ^ ((3 : ℝ) / 4) := by
    refine (div_le_div_of_nonneg_left hH_pos.le (by positivity)
      (Real.rpow_le_rpow (by positivity) hM₃ (by norm_num))).trans_eq ?_
    rw [show M₃ ^ ((3 : ℝ) / 2) = _ from rpow_prod3 hH_pos.le hT_pos.le hF0_pos.le]
    have hHsp : Hcube / Hcube ^ ((3 : ℝ) / 4) = Hcube ^ ((1 : ℝ) / 4) := by
      nth_rw 1 [← Real.rpow_one Hcube]; rw [← Real.rpow_sub hH_pos]; norm_num
    norm_num; rw [div_div_eq_mul_div, ← hHsp]; ring
  have hterm_M₂_mul := mul_le_mul_of_nonneg_left hterm_M₂
    (show 0 ≤ 8 * (2304 : ℝ) ^ ((3 : ℝ) / 4) + 1 / 72 by positivity)
  linarith [hfixed, hsqrt_M, hterm_M₂_mul, hterm_M₃]

/-- Zero-initial-error specialization (`g 0 = ∇ f (x 0)`) of the optimized nonconvex MVR (`β = 1`)
second-order convergence rate, yielding the rate
`O(√L F0 / T + (L_g F0 / T)^(9/20) σ_g^(6/10) + (F0 σ̃_h / T)^(3/4))`. -/
theorem mvr_nonconvex_rate_opt_M_zero_init {L L_g fStar F0 σ_g σ_h : ℝ} {T : ℕ}
    (hL : 0 < L) (hLg : 0 < L_g) (hF0_pos : 0 < F0) (hσg : 0 < σ_g) (hσh : 0 ≤ σ_h)
    (hf : TauCeti.HasLipschitzHessian L f)
    (hf_g : TauCeti.HasLipschitzGrad L_g f (gradient f))
    (hLip : ∀ t ω y z, ‖gradOracle t y ω - gradOracle t z ω‖ ≤ L_g * ‖y - z‖)
    (hf_lb : ∀ y, fStar ≤ f y) (hF0 : ∫ ω, f (x 0 ω) ∂μ - fStar ≤ F0)
    (hH_symm : ∀ t ω, (H t ω).IsSymm)
    (hstep : ∀ t ω,
      IsCubicStep (mvrOptM L L_g σ_g σ_h F0 T) (g t ω) (H t ω) (x t ω) (x (t + 1) ω))
    (hg : IsMVRGradMomentum (mvrAlpha L_g (mvrOptM L L_g σ_g σ_h F0 T) σ_g) x g gradOracle)
    (hH : IsHBHessMomentum 1 x H hessOracle)
    (hx_meas : ∀ s, AEStronglyMeasurable (x s) μ)
    (hf_int : ∀ t, Integrable (fun ω ↦ f (x t ω)) μ)
    (hμ_int : ∀ t, Integrable (fun ω ↦
      accuracyMeasure f (mvrOptM L L_g σ_g σ_h F0 T) (x (t + 1) ω)) μ)
    (hr_int : ∀ t, Integrable (fun ω ↦ ‖x (t + 1) ω - x t ω‖ ^ (3 : ℕ)) μ)
    (hHess_int : ∀ t, Integrable (fun ω ↦ ‖H t ω - hessianMatrix f (x t ω)‖ ^ (3 : ℕ)) μ)
    (hg0 : ∀ ω, g 0 ω = gradient f (x 0 ω))
    (hξ_md : IsMartingaleDifference
      (mvrStepNoise (mvrAlpha L_g (mvrOptM L L_g σ_g σ_h F0 T) σ_g) f x gradOracle) ℱ μ)
    (hn_L2 : ∀ k, MemLp
      (fun ω ↦ gradOracle (k + 1) (x (k + 1) ω) ω - gradient f (x (k + 1) ω)) 2 μ)
    (hn_var : ∀ k, ∫ ω, ‖gradOracle (k + 1) (x (k + 1) ω) ω -
        gradient f (x (k + 1) ω)‖ ^ (2 : ℕ) ∂μ ≤ σ_g ^ (2 : ℕ))
    (hN_cube : ∀ t, ∫ ω, ‖hessOracle t (x t ω) ω - hessianMatrix f (x t ω)‖ ^ (3 : ℕ) ∂μ ≤
      σ_h ^ (3 : ℕ))
    (hT : 1 ≤ T) :
    (1 / 1008 : ℝ) * ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        ∫ ω, accuracyMeasure f (mvrOptM L L_g σ_g σ_h F0 T) (x (t + 1) ω) ∂μ) ≤
      Real.sqrt L * F0 / (T : ℝ) +
        (1 + 8 * (2304 : ℝ) ^ ((3 : ℝ) / 4) + 1 / 72) *
          ((L_g * F0 / (T : ℝ)) ^ ((9 : ℝ) / 20) * σ_g ^ ((6 : ℝ) / 10)) +
        2 * (F0 ^ ((3 : ℝ) / 4) * (mvrEffHessCube L_g σ_h) ^ ((1 : ℝ) / 4) /
          (T : ℝ) ^ ((3 : ℝ) / 4)) := by
  have hε0_eq : (fun ω ↦ g 0 ω - gradient f (x 0 ω)) = fun _ ↦ 0 :=
    funext fun ω ↦ by rw [hg0 ω, sub_self]
  have hε0_meas : StronglyMeasurable[ℱ 0] (fun ω ↦ g 0 ω - gradient f (x 0 ω)) :=
    hε0_eq ▸ stronglyMeasurable_const
  have hε0_L2 : MemLp (fun ω ↦ g 0 ω - gradient f (x 0 ω)) 2 μ :=
    hε0_eq ▸ memLp_const (0 : EuclideanSpace ℝ (Fin d))
  have hε0_sq : ∫ ω, ‖g 0 ω - gradient f (x 0 ω)‖ ^ (2 : ℕ) ∂μ ≤ (0 : ℝ) ^ (2 : ℕ) := by
    simp [hg0]
  have hopt := mvr_nonconvex_rate_opt_M hL hLg hF0_pos le_rfl hσg hσh hf hf_g hLip hf_lb hF0
    hH_symm hstep hg hH hx_meas hf_int hμ_int hr_int hHess_int hε0_meas hε0_L2 hε0_sq hξ_md hn_L2
    hn_var hN_cube hT
  simpa only [mvrInitNoise_zero_init, add_zero] using hopt

end MVRConvergenceProofs

end MVRConvergence

end Papers.arxiv_2410_19644

end
