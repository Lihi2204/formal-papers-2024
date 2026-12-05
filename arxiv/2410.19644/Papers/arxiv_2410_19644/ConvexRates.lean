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

public import Papers.arxiv_2410_19644.ConvexRecurrence

import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Convex and Composite Convex Convergence Rates for Stochastic Cubic Newton with Momentum

Convex and composite convex convergence guarantees for Stochastic Cubic Newton with Momentum
(SCNM) from Chayti, Doikov, and Jaggi, *Improving Stochastic Cubic Newton with Momentum*
(`arXiv:2410.19644`, Section 3.3 and Appendix C.4). All proofs use standard Lean axioms only.

## Main declarations

* Re-exported from `ConvexRecurrence`: `composite_convex_step_recurrence`,
  `convex_recurrence_min_le_of_nonneg`, `convex_recurrence_min_le_unconditional`,
  `composite_convex_avg_noise_le`.
* Fixed-`M` convergence rates: `convex_convergence_rate_of_nonneg`,
  `convex_convergence_rate_unconditional`, `smooth_convex_convergence_rate_unconditional`.
* Optimized-`M` schedules, rates, and iteration complexity:
  `convexEffHessCubeVar`, `optConvexM`, `convex_convergence_rate_opt_M_of_nonneg`,
  `convexEffHessCubeVarUncond`, `optConvexMUncond`,
  `convex_convergence_rate_opt_M_unconditional`, `convex_iteration_complexity`.
* Joint intended-domain non-vacuity witness: `exists_nontrivial_convex_scnm_run`.

## Source correspondence

From `arXiv:2410.19644`:
* Appendix C.4 (`\eqref{convex}`, `\eqref{a_t bound}`, recurrence inversion): re-exported via
  `ConvexRecurrence`.
* Section 3.3 & Appendix C.4: `convex_convergence_rate_of_nonneg`,
  `convex_convergence_rate_unconditional`, `smooth_convex_convergence_rate_unconditional`,
  `convex_convergence_rate_opt_M_of_nonneg`, `convex_convergence_rate_opt_M_unconditional`,
  `convex_iteration_complexity`.

## Formalization Notes

See `README.md#formalization-notes`. In Appendix C.4, the step bounding
`-a_t / (2 F_t √F_{t+1})` by `-a_t / (2 ε^{3/2})` requires `0 ≤ a_t` (formalized in
`convex_convergence_rate_of_nonneg` / `convex_convergence_rate_opt_M_of_nonneg`), while direct
summation yields an unconditional rate without any sign restriction on `a_t`
(`convex_convergence_rate_unconditional` / `convex_convergence_rate_opt_M_unconditional`). Both
take `ε = min_{0 ≤ t ≤ T} F_t` (including `t = T`), retain the factor `3` from the three-way case
split, include the `T^{2/3}` factor in the third branch of `optConvexM`, and yield the sharp
`(L D^3 / ε)^{1/2}` leading iteration complexity term in `convex_iteration_complexity`.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_19644

open Filter MeasureTheory ProbabilityTheory
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator MatrixOrder

/-! ### 1. Private Algebraic Helpers -/

section AlgebraicHelpers

private lemma add_rpow_two_thirds_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u + v) ^ ((2 : ℝ) / 3) ≤ u ^ ((2 : ℝ) / 3) + v ^ ((2 : ℝ) / 3) := by
  rcases eq_or_lt_of_le (add_nonneg hu hv) with h0 | hpos
  · simp [show u = 0 by linarith, show v = 0 by linarith]
  · have hle : ∀ {w : ℝ}, 0 ≤ w → w ≤ u + v → w / (u + v) ≤ (w / (u + v)) ^ ((2 : ℝ) / 3) := by
      intro w hw hwu; rcases eq_or_lt_of_le hw with rfl | hwpos
      · simp
      · exact (Real.rpow_one _).symm.trans_le <| Real.rpow_le_rpow_of_exponent_ge
          (div_pos hwpos hpos) ((div_le_one hpos).mpr hwu) (by norm_num)
    have hdu := hle hu (by linarith); have hdv := hle hv (by linarith)
    rw [Real.div_rpow hu hpos.le] at hdu; rw [Real.div_rpow hv hpos.le] at hdv
    have h1 : (1 : ℝ) = u / (u + v) + v / (u + v) := by rw [← add_div, div_self hpos.ne']
    exact (one_le_div (Real.rpow_pos_of_pos hpos _)).mp <| by
      linarith [add_div (u ^ ((2 : ℝ) / 3)) (v ^ ((2 : ℝ) / 3)) ((u + v) ^ ((2 : ℝ) / 3))]

private lemma add_four_rpow_two_thirds_le {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    (a + b + c + d) ^ ((2 : ℝ) / 3) ≤
      a ^ ((2 : ℝ) / 3) + b ^ ((2 : ℝ) / 3) + c ^ ((2 : ℝ) / 3) + d ^ ((2 : ℝ) / 3) := by
  linarith [add_rpow_two_thirds_le (add_nonneg (add_nonneg ha hb) hc) hd,
    add_rpow_two_thirds_le (add_nonneg ha hb) hc, add_rpow_two_thirds_le ha hb]

private lemma max_rpow_le_add {u v p : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (max u v) ^ p ≤ u ^ p + v ^ p := by
  rcases le_total u v with h | h
  · rw [max_eq_right h]; linarith [Real.rpow_nonneg hu p]
  · rw [max_eq_left h]; linarith [Real.rpow_nonneg hv p]

private lemma max_four_rpow_le_sum {a b c d p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    (max (max a b) (max c d)) ^ p ≤ a ^ p + b ^ p + c ^ p + d ^ p := by
  linarith [max_rpow_le_add (p := p) (le_max_of_le_left (c := b) ha)
      (le_max_of_le_left (c := d) hc),
    max_rpow_le_add (p := p) ha hb, max_rpow_le_add (p := p) hc hd]

private lemma sigma_cube_le_hessEffCubeVar {d : ℕ} {σ_h δ_h β : ℝ}
    (hσh : 0 ≤ σ_h) (hδh : 0 ≤ δ_h) (hβ : 0 ≤ β) :
    σ_h ^ (3 : ℕ) ≤ hessEffCubeVar d σ_h δ_h β := by
  rw [hessEffCubeVar_def]
  have hr : (1 : ℝ) ≤ (hessDimFactor d) ^ ((3 : ℝ) / 2) :=
    Real.one_le_rpow (le_trans (by norm_num) (three_le_hessDimFactor d)) (by norm_num)
  have hr_nn : 0 ≤ hessDimFactor d := (hessDimFactor_pos d).le
  nlinarith [pow_nonneg hσh 3,
    show 0 ≤ 512 * (hessDimFactor d) ^ (3 : ℕ) * β ^ ((3 : ℝ) / 2) * δ_h ^ (3 : ℕ) by positivity]

end AlgebraicHelpers

/-! ### 2. Fixed-`M` Convex and Composite Convex Convergence Rates -/

section FixedMRates

variable {d : ℕ} {Ω : Type*}

private lemma rpow_two_thirds_le_const {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a ^ (2 : ℕ) ≤ b ^ (3 : ℕ)) : a ^ ((2 : ℝ) / 3) ≤ b := by
  have h1 : (a ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) = a ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num
  by_contra hlt; push Not at hlt
  linarith [pow_lt_pow_left₀ hlt hb (by norm_num : 3 ≠ 0)]

private lemma scale_3024_rpow_le {c k X : ℝ} (hc : 0 ≤ c) (hk : 0 ≤ k) (hX : 0 ≤ X)
    (h : (3024 * c) ^ (2 : ℕ) ≤ k ^ (3 : ℕ)) :
    (3024 : ℝ) ^ ((2 : ℝ) / 3) * c ^ ((2 : ℝ) / 3) * X ≤ k * X := by
  rw [← Real.mul_rpow (by norm_num) hc]
  exact mul_le_mul_of_nonneg_right (rpow_two_thirds_le_const (by positivity) hk h) hX

private lemma scaled_noise_rpow_two_thirds_le {L M D a_g a_h σ_g σ_h δ_h : ℝ} {T : ℕ}
    (hL : 0 < L) (hM : 0 < M) (hD : 0 < D) (hT : 1 ≤ T)
    (ha_g0 : 0 ≤ a_g) (ha_h0 : 0 ≤ a_h) (hσg : 0 ≤ σ_g) (hσh : 0 ≤ σ_h) (hδh : 0 ≤ δ_h) :
    let C : ℝ := 1 / (1008 * Real.sqrt M * D ^ ((3 : ℝ) / 2))
    let A : ℝ :=
      40 * (L / M) ^ ((3 : ℝ) / 8) * σ_g ^ ((3 : ℝ) / 2) +
        73 * (46 : ℝ) ^ ((3 : ℝ) / 2) * L ^ ((3 : ℝ) / 2) / M ^ (3 : ℕ) *
          hessEffCubeVar d σ_h δ_h (46 * (L / M)) +
        20 * a_g ^ ((9 : ℝ) / 14) * σ_g ^ ((3 : ℝ) / 2) / (T : ℝ) ^ ((3 : ℝ) / 7) +
        803 * a_h ^ ((9 : ℝ) / 5) *
          hessEffCubeVar d σ_h δ_h (a_h ^ ((6 : ℝ) / 5) / (T : ℝ) ^ ((2 : ℝ) / 5)) /
          (M ^ ((3 : ℝ) / 2) * (T : ℝ) ^ ((3 : ℝ) / 5))
    (3 * A / (C * Real.sqrt M)) ^ ((2 : ℝ) / 3) ≤
      2450 * (L / M) ^ ((1 : ℝ) / 4) * D * σ_g +
        168360 * L * D * (hessEffCubeVar d σ_h δ_h (46 * (L / M))) ^ ((2 : ℝ) / 3) / M ^ (2 : ℕ) +
        1550 * a_g ^ ((3 : ℝ) / 7) * D * σ_g / (T : ℝ) ^ ((2 : ℝ) / 7) +
        18100 * a_h ^ ((6 : ℝ) / 5) * D *
          (hessEffCubeVar d σ_h δ_h (a_h ^ ((6 : ℝ) / 5) / (T : ℝ) ^ ((2 : ℝ) / 5))) ^
            ((2 : ℝ) / 3) / (M * (T : ℝ) ^ ((2 : ℝ) / 5)) := by
  intro C A
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hsqrtM : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM
  have hD32 : 0 < D ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hD _
  set H1 : ℝ := hessEffCubeVar d σ_h δ_h (46 * (L / M))
  set H0 : ℝ := hessEffCubeVar d σ_h δ_h (a_h ^ ((6 : ℝ) / 5) / (T : ℝ) ^ ((2 : ℝ) / 5))
  have hH1_nn : 0 ≤ H1 := hessEffCubeVar_nonneg hσh hδh (by positivity)
  have hH0_nn : 0 ≤ H0 := hessEffCubeVar_nonneg hσh hδh (by positivity)
  rw [show 3 * A / (C * Real.sqrt M) = (3024 * D ^ ((3 : ℝ) / 2)) * A by
        dsimp only [C]; field_simp [hsqrtM.ne', hD32.ne']; ring,
    Real.mul_rpow (by positivity) (by dsimp only [A]; positivity),
    Real.mul_rpow (by norm_num) hD32.le, ← Real.rpow_mul hD.le,
    show ((3 : ℝ) / 2) * ((2 : ℝ) / 3) = 1 by norm_num, Real.rpow_one]
  dsimp only [A]
  refine (mul_le_mul_of_nonneg_left
    (add_four_rpow_two_thirds_le (by positivity) (by positivity) (by positivity) (by positivity))
    (by positivity)).trans ?_
  rw [mul_add, mul_add, mul_add]
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
  · rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hσg _),
      Real.mul_rpow (by norm_num) (Real.rpow_nonneg (div_nonneg hL.le hM.le) _),
      ← Real.rpow_mul (div_nonneg hL.le hM.le), ← Real.rpow_mul hσg]; norm_num
    exact (le_of_eq (by ring)).trans ((scale_3024_rpow_le (c := 40) (k := 2450)
      (X := (L / M) ^ ((1 : ℝ) / 4) * D * σ_g) (by norm_num) (by norm_num) (by positivity)
      (by norm_num)).trans_eq (by ring))
  · rw [Real.mul_rpow (by positivity) hH1_nn, Real.div_rpow (by positivity) (pow_nonneg hM.le 3),
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hL.le _),
      Real.mul_rpow (by norm_num) (Real.rpow_nonneg (by norm_num) _),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 46), ← Real.rpow_mul hL.le,
      ← Real.rpow_natCast M 3, ← Real.rpow_mul hM.le]; norm_num
    exact (le_of_eq (by ring)).trans ((scale_3024_rpow_le (c := 73) (k := 3660)
      (X := 46 * L * D * H1 ^ ((2 : ℝ) / 3) / M ^ (2 : ℕ)) (by norm_num) (by norm_num)
      (by positivity) (by norm_num)).trans_eq (by ring))
  · rw [Real.div_rpow (by positivity) (Real.rpow_nonneg hT_pos.le _),
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hσg _),
      Real.mul_rpow (by norm_num) (Real.rpow_nonneg ha_g0 _),
      ← Real.rpow_mul ha_g0, ← Real.rpow_mul hσg, ← Real.rpow_mul hT_pos.le]; norm_num
    exact (le_of_eq (by ring)).trans ((scale_3024_rpow_le (c := 20) (k := 1550)
      (X := a_g ^ ((3 : ℝ) / 7) * D * σ_g / (T : ℝ) ^ ((2 : ℝ) / 7)) (by norm_num) (by norm_num)
      (by positivity) (by norm_num)).trans_eq (by ring))
  · rw [Real.div_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) hH0_nn,
      Real.mul_rpow (by norm_num) (Real.rpow_nonneg ha_h0 _),
      Real.mul_rpow (Real.rpow_nonneg hM.le _) (Real.rpow_nonneg hT_pos.le _),
      ← Real.rpow_mul ha_h0, ← Real.rpow_mul hM.le, ← Real.rpow_mul hT_pos.le]; norm_num
    exact (le_of_eq (by ring)).trans ((scale_3024_rpow_le (c := 803) (k := 18100)
      (X := a_h ^ ((6 : ℝ) / 5) * D * H0 ^ ((2 : ℝ) / 3) / (M * (T : ℝ) ^ ((2 : ℝ) / 5)))
      (by norm_num) (by norm_num) (by positivity) (by norm_num)).trans_eq (by ring))

section SharedFixedM
variable {m0 : MeasurableSpace Ω} [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ m0} {L M D a_g a_h σ_g σ_h δ_h : ℝ} {T : ℕ}
  (hL : 0 < L) (hML : 100 * L ≤ M) (hD : 0 < D) (hT : 1 ≤ T)
  (ha_g0 : 0 ≤ a_g) (ha_g1 : a_g ≤ 1) (ha_h0 : 0 ≤ a_h) (ha_h1 : a_h ≤ 1)
  (hσg : 0 ≤ σ_g) (hσh : 0 ≤ σ_h) (hδh : 0 ≤ δ_h)
  {fTilde ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hfTilde : TauCeti.HasLipschitzHessian L fTilde)
  (hfTilde_conv : ConvexOn ℝ Set.univ fTilde) (hψ : ConvexOn ℝ Set.univ ψ)
  {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : ∀ z, fTilde xStar + ψ xStar ≤ fTilde z + ψ z)
  {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {H : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
  {gradOracle : ℕ → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)}
  {hessOracle : ℕ → EuclideanSpace ℝ (Fin d) → Ω → Matrix (Fin d) (Fin d) ℝ}
  (hH_symm : ∀ t < T, ∀ ω, (H t ω).IsSymm)
  (hstep : ∀ t < T, ∀ ω, IsCompositeCubicStep M (g t ω) (H t ω) ψ (x t ω) (x (t + 1) ω))
  (hbdd : ∀ t < T, ∀ ω, ‖x (t + 1) ω - xStar‖ ≤ D)
  (hg : IsITGradMomentum (scnmAlpha a_g L M T) x g gradOracle)
  (hH : IsHBHessMomentum (scnmBeta a_h L M T) x H hessOracle)
  (hx_meas : ∀ s, AEStronglyMeasurable (x s) μ) (hg0_meas : AEStronglyMeasurable (g 0) μ)
  (hH0_meas : AEStronglyMeasurable (H 0) μ)
  (hf_int : ∀ s ≤ T, Integrable (fun ω ↦ fTilde (x s ω) + ψ (x s ω)) μ)
  (hf_rpow_int : ∀ t < T, Integrable (fun ω ↦
    ((fTilde (x (t + 1) ω) + ψ (x (t + 1) ω)) - (fTilde xStar + ψ xStar)) ^ ((3 : ℝ) / 2)) μ)
  (hn0_int : Integrable (fun ω ↦ ‖g 0 ω - gradient fTilde (x 0 ω)‖ ^ ((3 : ℝ) / 2)) μ)
  (hn0_bound : ∫ ω, ‖g 0 ω - gradient fTilde (x 0 ω)‖ ^ ((3 : ℝ) / 2) ∂μ ≤
    (a_g * σ_g) ^ ((3 : ℝ) / 2))
  (hN0_int : Integrable (fun ω ↦ ‖H 0 ω - hessianMatrix fTilde (x 0 ω)‖ ^ (3 : ℕ)) μ)
  (hN0_cube : ∫ ω, ‖H 0 ω - hessianMatrix fTilde (x 0 ω)‖ ^ (3 : ℕ) ∂μ ≤ (a_h * σ_h) ^ (3 : ℕ))
  (hr_int : ∀ k, Integrable (fun ω ↦ ‖x (k + 1) ω - x k ω‖ ^ (3 : ℕ)) μ)
  (hn : IsMartingaleDifference (fun k ω ↦ gradOracle (k + 1)
    (transportPoint (scnmAlpha a_g L M T) (x k ω) (x (k + 1) ω)) ω -
    gradient fTilde (transportPoint (scnmAlpha a_g L M T) (x k ω) (x (k + 1) ω))) ℱ μ)
  (hn_L2 : ∀ k, MemLp (fun ω ↦ gradOracle (k + 1)
    (transportPoint (scnmAlpha a_g L M T) (x k ω) (x (k + 1) ω)) ω -
    gradient fTilde (transportPoint (scnmAlpha a_g L M T) (x k ω) (x (k + 1) ω))) 2 μ)
  (hn_var : ∀ k, ∫ ω, ‖gradOracle (k + 1)
    (transportPoint (scnmAlpha a_g L M T) (x k ω) (x (k + 1) ω)) ω -
    gradient fTilde (transportPoint (scnmAlpha a_g L M T) (x k ω) (x (k + 1) ω))‖ ^ (2 : ℕ) ∂μ ≤
    σ_g ^ (2 : ℕ))
  (hN_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)]
    (fun ω ↦ hessOracle (k + 1) (x (k + 1) ω) ω - hessianMatrix fTilde (x (k + 1) ω)))
  (hN_symm : ∀ k, ∀ᵐ ω ∂μ,
    (hessOracle (k + 1) (x (k + 1) ω) ω - hessianMatrix fTilde (x (k + 1) ω)).IsSymm)
  (hN_mean : ∀ k, μ[fun ω ↦ hessOracle (k + 1) (x (k + 1) ω) ω -
    hessianMatrix fTilde (x (k + 1) ω) | ℱ k] =ᵐ[μ] 0)
  (hN_var : ∀ k, ∀ᵐ ω ∂μ, μ[fun ω' ↦ (hessOracle (k + 1) (x (k + 1) ω') ω' -
    hessianMatrix fTilde (x (k + 1) ω')) ^ (2 : ℕ) | ℱ k] ω ≤
    σ_h ^ (2 : ℕ) • (1 : Matrix (Fin d) (Fin d) ℝ))
  (hN_bdd : ∀ k, ∀ᵐ ω ∂μ,
    ‖hessOracle (k + 1) (x (k + 1) ω) ω - hessianMatrix fTilde (x (k + 1) ω)‖ ≤ δ_h)

include hL hML hD hT ha_g0 ha_g1 ha_h0 ha_h1 hσg hσh hδh hfTilde hfTilde_conv hψ hxStar
  hH_symm hstep hbdd hg hH hx_meas hg0_meas hH0_meas hf_int hf_rpow_int hn0_int hn0_bound
  hN0_int hN0_cube hr_int hn hn_L2 hn_var hN_meas hN_symm hN_mean hN_var hN_bdd

private lemma shared_fixedM_recurrence_data :
    let F := fun s ↦ (∫ ω, (fTilde (x s ω) + ψ (x s ω)) ∂μ) - (fTilde xStar + ψ xStar)
    let a := fun t ↦ ∫ ω, (4 * ‖g t ω - gradient fTilde (x t ω)‖ ^ ((3 : ℝ) / 2) / Real.sqrt M +
      73 * ‖H t ω - hessianMatrix fTilde (x t ω)‖ ^ (3 : ℕ) / M ^ (2 : ℕ) -
      M * ‖x (t + 1) ω - x t ω‖ ^ (3 : ℕ) / 72) ∂μ
    let C : ℝ := 1 / (1008 * Real.sqrt M * D ^ ((3 : ℝ) / 2))
    let A : ℝ :=
      40 * (L / M) ^ ((3 : ℝ) / 8) * σ_g ^ ((3 : ℝ) / 2) +
        73 * (46 : ℝ) ^ ((3 : ℝ) / 2) * L ^ ((3 : ℝ) / 2) / M ^ (3 : ℕ) *
          hessEffCubeVar d σ_h δ_h (46 * (L / M)) +
        20 * a_g ^ ((9 : ℝ) / 14) * σ_g ^ ((3 : ℝ) / 2) / (T : ℝ) ^ ((3 : ℝ) / 7) +
        803 * a_h ^ ((9 : ℝ) / 5) *
          hessEffCubeVar d σ_h δ_h (a_h ^ ((6 : ℝ) / 5) / (T : ℝ) ^ ((2 : ℝ) / 5)) /
          (M ^ ((3 : ℝ) / 2) * (T : ℝ) ^ ((3 : ℝ) / 5))
    (∀ s ≤ T, 0 ≤ F s) ∧ (∀ t < T, C * (F (t + 1)) ^ ((3 : ℝ) / 2) - a t ≤ F t - F (t + 1)) ∧
      0 ≤ A ∧ (Real.sqrt M / (T : ℝ)) * ∑ t ∈ Finset.range T, a t ≤ A := by
  have hM : 0 < M := by linarith
  refine ⟨fun s hs ↦ ?_, fun t ht ↦ ?_, ?_, ?_⟩
  · have h := integral_mono (integrable_const (fTilde xStar + ψ xStar)) (hf_int s hs)
      fun ω ↦ hxStar (x s ω)
    rw [integral_const, probReal_univ, one_smul] at h; exact sub_nonneg.mpr h
  · exact composite_convex_step_recurrence hM (by linarith) hD hfTilde hfTilde_conv hψ hxStar
      (hH_symm t ht) (hstep t ht) (hbdd t ht) (hf_int t ht.le) (hf_int (t + 1) ht)
      (hf_rpow_int t ht) (hr_int t)
      (integrable_norm_it_grad_error_rpow (scnmAlpha_pos hL hM)
        (scnmAlpha_le_one hM hML ha_g0 ha_g1 hT) hfTilde hg hx_meas hg0_meas hn0_int hr_int
        hn hn_L2 t)
      (integrable_norm_hb_hess_error_cube (scnmBeta_pos hL hM)
        (scnmBeta_le_one hM hML ha_h0 ha_h1 hT) hfTilde hH hx_meas hH0_meas hN0_int hr_int
        hN_meas hN_bdd t)
  · have h1 := hessEffCubeVar_nonneg (d := d) hσh hδh (show 0 ≤ 46 * (L / M) by positivity)
    have h2 := hessEffCubeVar_nonneg (d := d) hσh hδh
      (show 0 ≤ a_h ^ ((6 : ℝ) / 5) / (T : ℝ) ^ ((2 : ℝ) / 5) by positivity)
    positivity
  · exact composite_convex_avg_noise_le hL hML hT ha_g0 ha_g1 ha_h0 ha_h1 hσg hσh hδh hfTilde
      hg hH hx_meas hg0_meas hH0_meas hn0_int hn0_bound hN0_int hN0_cube hr_int hn hn_L2 hn_var
      hN_meas hN_symm hN_mean hN_var hN_bdd

/-- **Composite convex convergence rate for fixed `M ≥ 100 L` (Repair A, nonnegative `a_t`)**:
when each step's expected net noise term `a_t` is nonnegative, SCNM with parameters `scnmAlpha`
and `scnmBeta` achieves the `O(M D^3 / T^2 + F_0 exp(-T/3) + ...)` rate. -/
theorem convex_convergence_rate_of_nonneg
    (ha_nn : ∀ t < T, 0 ≤ ∫ ω,
      (4 * ‖g t ω - gradient fTilde (x t ω)‖ ^ ((3 : ℝ) / 2) / Real.sqrt M +
        73 * ‖H t ω - hessianMatrix fTilde (x t ω)‖ ^ (3 : ℕ) / M ^ (2 : ℕ) -
        M * ‖x (t + 1) ω - x t ω‖ ^ (3 : ℕ) / 72) ∂μ) :
    (Finset.range (T + 1)).inf' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero T))
        (fun s ↦ (∫ ω, (fTilde (x s ω) + ψ (x s ω)) ∂μ) - (fTilde xStar + ψ xStar)) ≤
      36578304 * M * D ^ (3 : ℕ) / (T : ℝ) ^ (2 : ℕ) +
        ((∫ ω, (fTilde (x 0 ω) + ψ (x 0 ω)) ∂μ) - (fTilde xStar + ψ xStar)) *
          Real.exp (-(T : ℝ) / 3) +
        2450 * (L / M) ^ ((1 : ℝ) / 4) * D * σ_g +
        168360 * L * D * (hessEffCubeVar d σ_h δ_h (46 * (L / M))) ^ ((2 : ℝ) / 3) / M ^ (2 : ℕ) +
        1550 * a_g ^ ((3 : ℝ) / 7) * D * σ_g / (T : ℝ) ^ ((2 : ℝ) / 7) +
        18100 * a_h ^ ((6 : ℝ) / 5) * D *
          (hessEffCubeVar d σ_h δ_h (a_h ^ ((6 : ℝ) / 5) / (T : ℝ) ^ ((2 : ℝ) / 5))) ^
            ((2 : ℝ) / 3) / (M * (T : ℝ) ^ ((2 : ℝ) / 5)) := by
  have hM : 0 < M := by linarith
  obtain ⟨hF_nn, hrec, hA_nn, havg⟩ := shared_fixedM_recurrence_data hL hML hD hT ha_g0 ha_g1
    ha_h0 ha_h1 hσg hσh hδh hfTilde hfTilde_conv hψ hxStar hH_symm hstep hbdd hg hH hx_meas
    hg0_meas hH0_meas hf_int hf_rpow_int hn0_int hn0_bound hN0_int hN0_cube hr_int hn hn_L2
    hn_var hN_meas hN_symm hN_mean hN_var hN_bdd
  have hrec_bd := convex_recurrence_min_le_of_nonneg
    (by positivity : 0 < 1 / (1008 * Real.sqrt M * D ^ ((3 : ℝ) / 2))) hM hT hF_nn hrec ha_nn
    hA_nn havg
  have hlead : 36 / ((1 / (1008 * Real.sqrt M * D ^ ((3 : ℝ) / 2))) ^ (2 : ℕ) * (T : ℝ) ^ (2 : ℕ)) =
      36578304 * M * D ^ (3 : ℕ) / (T : ℝ) ^ (2 : ℕ) := by
    have hD3 : (D ^ ((3 : ℝ) / 2)) ^ (2 : ℕ) = D ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hD.le]; norm_num
    have hT_ne : (T : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))).ne'
    rw [one_div_pow, mul_pow, mul_pow, Real.sq_sqrt hM.le, hD3]; field_simp [hT_ne]; ring
  linarith [scaled_noise_rpow_two_thirds_le (d := d) hL hM hD hT ha_g0 ha_h0 hσg hσh hδh]

/-- **Unconditional composite convex convergence rate for fixed `M ≥ 100 L` (Repair B)**: without
any sign assumption on the per-step net noise `a_t`, SCNM achieves the `O(M^(1/3) D F_0^(2/3) /
T^(2/3) + ...)` rate with the same stochastic noise terms. -/
theorem convex_convergence_rate_unconditional :
    (Finset.range (T + 1)).inf' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero T))
        (fun s ↦ (∫ ω, (fTilde (x s ω) + ψ (x s ω)) ∂μ) - (fTilde xStar + ψ xStar)) ≤
      101 * M ^ ((1 : ℝ) / 3) * D *
          ((∫ ω, (fTilde (x 0 ω) + ψ (x 0 ω)) ∂μ) - (fTilde xStar + ψ xStar)) ^ ((2 : ℝ) / 3) /
          (T : ℝ) ^ ((2 : ℝ) / 3) +
        2450 * (L / M) ^ ((1 : ℝ) / 4) * D * σ_g +
        168360 * L * D * (hessEffCubeVar d σ_h δ_h (46 * (L / M))) ^ ((2 : ℝ) / 3) / M ^ (2 : ℕ) +
        1550 * a_g ^ ((3 : ℝ) / 7) * D * σ_g / (T : ℝ) ^ ((2 : ℝ) / 7) +
        18100 * a_h ^ ((6 : ℝ) / 5) * D *
          (hessEffCubeVar d σ_h δ_h (a_h ^ ((6 : ℝ) / 5) / (T : ℝ) ^ ((2 : ℝ) / 5))) ^
            ((2 : ℝ) / 3) / (M * (T : ℝ) ^ ((2 : ℝ) / 5)) := by
  have hM : 0 < M := by linarith
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  obtain ⟨hF_nn, hrec, hA_nn, havg⟩ := shared_fixedM_recurrence_data hL hML hD hT ha_g0 ha_g1
    ha_h0 ha_h1 hσg hσh hδh hfTilde hfTilde_conv hψ hxStar hH_symm hstep hbdd hg hH hx_meas
    hg0_meas hH0_meas hf_int hf_rpow_int hn0_int hn0_bound hN0_int hN0_cube hr_int hn hn_L2
    hn_var hN_meas hN_symm hN_mean hN_var hN_bdd
  set C : ℝ := 1 / (1008 * Real.sqrt M * D ^ ((3 : ℝ) / 2))
  have hrec_bd := convex_recurrence_min_le_unconditional (by positivity : 0 < C) hM hT hF_nn hrec
    hA_nn havg
  set F0 : ℝ := (∫ ω, (fTilde (x 0 ω) + ψ (x 0 ω)) ∂μ) - (fTilde xStar + ψ xStar)
  have hF0_nn : 0 ≤ F0 := hF_nn 0 (Nat.zero_le T)
  have hlead : (F0 / (C * (T : ℝ))) ^ ((2 : ℝ) / 3) ≤
      101 * M ^ ((1 : ℝ) / 3) * D * F0 ^ ((2 : ℝ) / 3) / (T : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [show F0 / (C * (T : ℝ)) = 1008 * Real.sqrt M * D ^ ((3 : ℝ) / 2) * F0 / (T : ℝ) by
          dsimp only [C]; field_simp [hT_pos.ne'],
      Real.div_rpow (by positivity) hT_pos.le, Real.mul_rpow (by positivity) hF0_nn,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hD.le _),
      Real.mul_rpow (by norm_num) (Real.sqrt_nonneg M), Real.sqrt_eq_rpow,
      ← Real.rpow_mul hM.le, ← Real.rpow_mul hD.le]; norm_num
    have hc := rpow_two_thirds_le_const (a := 1008) (b := 101) (by norm_num) (by norm_num)
      (by norm_num)
    gcongr
  have hA_mono := Real.rpow_le_rpow (div_nonneg hA_nn (by positivity : 0 ≤ C * Real.sqrt M))
    (div_le_div_of_nonneg_right (le_mul_of_one_le_left hA_nn (by norm_num : (1 : ℝ) ≤ 3))
      (by positivity)) (by norm_num : (0 : ℝ) ≤ 2 / 3)
  linarith [scaled_noise_rpow_two_thirds_le (d := d) hL hM hD hT ha_g0 ha_h0 hσg hσh hδh]

end SharedFixedM

/-- **Smooth convex specialization of `convex_convergence_rate_unconditional`** (`ψ = 0`, using
`IsCubicStep`). -/
theorem smooth_convex_convergence_rate_unconditional {m0 : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0}
    {L M D a_g a_h σ_g σ_h δ_h : ℝ} {T : ℕ}
    (hL : 0 < L) (hML : 100 * L ≤ M) (hD : 0 < D) (hT : 1 ≤ T)
    (ha_g0 : 0 ≤ a_g) (ha_g1 : a_g ≤ 1) (ha_h0 : 0 ≤ a_h) (ha_h1 : a_h ≤ 1)
    (hσg : 0 ≤ σ_g) (hσh : 0 ≤ σ_h) (hδh : 0 ≤ δ_h)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : TauCeti.HasLipschitzHessian L f)
    (hf_conv : ConvexOn ℝ Set.univ f)
    {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : ∀ z, f xStar ≤ f z)
    {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {H : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
    {gradOracle : ℕ → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)}
    {hessOracle : ℕ → EuclideanSpace ℝ (Fin d) → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hH_symm : ∀ t < T, ∀ ω, (H t ω).IsSymm)
    (hstep : ∀ t < T, ∀ ω, IsCubicStep M (g t ω) (H t ω) (x t ω) (x (t + 1) ω))
    (hbdd : ∀ t < T, ∀ ω, ‖x (t + 1) ω - xStar‖ ≤ D)
    (hg : IsITGradMomentum (scnmAlpha a_g L M T) x g gradOracle)
    (hH : IsHBHessMomentum (scnmBeta a_h L M T) x H hessOracle)
    (hx_meas : ∀ s, AEStronglyMeasurable (x s) μ) (hg0_meas : AEStronglyMeasurable (g 0) μ)
    (hH0_meas : AEStronglyMeasurable (H 0) μ)
    (hf_int : ∀ s ≤ T, Integrable (fun ω ↦ f (x s ω)) μ)
    (hf_rpow_int : ∀ t < T, Integrable (fun ω ↦ (f (x (t + 1) ω) - f xStar) ^ ((3 : ℝ) / 2)) μ)
    (hn0_int : Integrable (fun ω ↦ ‖g 0 ω - gradient f (x 0 ω)‖ ^ ((3 : ℝ) / 2)) μ)
    (hn0_bound : ∫ ω, ‖g 0 ω - gradient f (x 0 ω)‖ ^ ((3 : ℝ) / 2) ∂μ ≤
      (a_g * σ_g) ^ ((3 : ℝ) / 2))
    (hN0_int : Integrable (fun ω ↦ ‖H 0 ω - hessianMatrix f (x 0 ω)‖ ^ (3 : ℕ)) μ)
    (hN0_cube : ∫ ω, ‖H 0 ω - hessianMatrix f (x 0 ω)‖ ^ (3 : ℕ) ∂μ ≤ (a_h * σ_h) ^ (3 : ℕ))
    (hr_int : ∀ k, Integrable (fun ω ↦ ‖x (k + 1) ω - x k ω‖ ^ (3 : ℕ)) μ)
    (hn : IsMartingaleDifference (fun k ω ↦ gradOracle (k + 1)
      (transportPoint (scnmAlpha a_g L M T) (x k ω) (x (k + 1) ω)) ω -
      gradient f (transportPoint (scnmAlpha a_g L M T) (x k ω) (x (k + 1) ω))) ℱ μ)
    (hn_L2 : ∀ k, MemLp (fun ω ↦ gradOracle (k + 1)
      (transportPoint (scnmAlpha a_g L M T) (x k ω) (x (k + 1) ω)) ω -
      gradient f (transportPoint (scnmAlpha a_g L M T) (x k ω) (x (k + 1) ω))) 2 μ)
    (hn_var : ∀ k, ∫ ω, ‖gradOracle (k + 1)
      (transportPoint (scnmAlpha a_g L M T) (x k ω) (x (k + 1) ω)) ω -
      gradient f (transportPoint (scnmAlpha a_g L M T) (x k ω) (x (k + 1) ω))‖ ^ (2 : ℕ) ∂μ ≤
      σ_g ^ (2 : ℕ))
    (hN_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)]
      (fun ω ↦ hessOracle (k + 1) (x (k + 1) ω) ω - hessianMatrix f (x (k + 1) ω)))
    (hN_symm : ∀ k, ∀ᵐ ω ∂μ,
      (hessOracle (k + 1) (x (k + 1) ω) ω - hessianMatrix f (x (k + 1) ω)).IsSymm)
    (hN_mean : ∀ k, μ[fun ω ↦ hessOracle (k + 1) (x (k + 1) ω) ω -
      hessianMatrix f (x (k + 1) ω) | ℱ k] =ᵐ[μ] 0)
    (hN_var : ∀ k, ∀ᵐ ω ∂μ, μ[fun ω' ↦ (hessOracle (k + 1) (x (k + 1) ω') ω' -
      hessianMatrix f (x (k + 1) ω')) ^ (2 : ℕ) | ℱ k] ω ≤
      σ_h ^ (2 : ℕ) • (1 : Matrix (Fin d) (Fin d) ℝ))
    (hN_bdd : ∀ k, ∀ᵐ ω ∂μ,
      ‖hessOracle (k + 1) (x (k + 1) ω) ω - hessianMatrix f (x (k + 1) ω)‖ ≤ δ_h) :
    (Finset.range (T + 1)).inf' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero T))
        (fun s ↦ (∫ ω, f (x s ω) ∂μ) - f xStar) ≤
      101 * M ^ ((1 : ℝ) / 3) * D * ((∫ ω, f (x 0 ω) ∂μ) - f xStar) ^ ((2 : ℝ) / 3) /
          (T : ℝ) ^ ((2 : ℝ) / 3) +
        2450 * (L / M) ^ ((1 : ℝ) / 4) * D * σ_g +
        168360 * L * D * (hessEffCubeVar d σ_h δ_h (46 * (L / M))) ^ ((2 : ℝ) / 3) / M ^ (2 : ℕ) +
        1550 * a_g ^ ((3 : ℝ) / 7) * D * σ_g / (T : ℝ) ^ ((2 : ℝ) / 7) +
        18100 * a_h ^ ((6 : ℝ) / 5) * D *
          (hessEffCubeVar d σ_h δ_h (a_h ^ ((6 : ℝ) / 5) / (T : ℝ) ^ ((2 : ℝ) / 5))) ^
            ((2 : ℝ) / 3) / (M * (T : ℝ) ^ ((2 : ℝ) / 5)) := by
  have hcomp : ∀ t < T, ∀ ω,
      IsCompositeCubicStep M (g t ω) (H t ω) (fun _ ↦ (0 : ℝ)) (x t ω) (x (t + 1) ω) :=
    fun t ht ω ↦ by
      rw [isCompositeCubicStep_iff]
      simpa only [add_zero] using (isCubicStep_iff M (g t ω) (H t ω) (x t ω) (x (t + 1) ω)).mp
        (hstep t ht ω)
  simpa only [add_zero] using convex_convergence_rate_unconditional hL hML hD hT
    ha_g0 ha_g1 ha_h0 ha_h1 hσg hσh hδh hf hf_conv (convexOn_const 0 convex_univ)
    (fun z ↦ by simpa only [add_zero] using hxStar z) hH_symm hcomp hbdd hg hH hx_meas
    hg0_meas hH0_meas (fun s hs ↦ by simpa only [add_zero] using hf_int s hs)
    (fun t ht ↦ by simpa only [add_zero] using hf_rpow_int t ht)
    hn0_int hn0_bound hN0_int hN0_cube hr_int hn hn_L2 hn_var hN_meas hN_symm hN_mean hN_var hN_bdd

end FixedMRates

/-! ### 3. Optimized-`M` Schedules, Convergence Rates, and Iteration Complexity -/

section OptimizedM

variable {d : ℕ} {Ω : Type*}

/-- Horizon effective cubic Hessian variance for Repair A: `hessEffCubeVar` evaluated at the
worst-case momentum parameter `46 * L / max (100 * L) (L^(1/3) σ_h^(2/3) T^(2/3) / D^(2/3))`. -/
def convexEffHessCubeVar (d : ℕ) (L D σ_h δ_h : ℝ) (T : ℕ) : ℝ :=
  hessEffCubeVar d σ_h δ_h
    (46 * L / max (100 * L)
      (L ^ ((1 : ℝ) / 3) * σ_h ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3) / D ^ ((2 : ℝ) / 3)))

theorem convexEffHessCubeVar_def (d : ℕ) (L D σ_h δ_h : ℝ) (T : ℕ) :
    convexEffHessCubeVar d L D σ_h δ_h T =
      hessEffCubeVar d σ_h δ_h
        (46 * L / max (100 * L)
          (L ^ ((1 : ℝ) / 3) * σ_h ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3) /
            D ^ ((2 : ℝ) / 3))) := by rfl

/-- Repaired optimized regularization schedule `M` for Theorem 2 (including the `T^(2/3)` factor
in the Hessian-variance branch omitted in Appendix C.4). -/
def optConvexM (d : ℕ) (L D a_h σ_g σ_h δ_h : ℝ) (T : ℕ) : ℝ :=
  max (max (100 * L)
      (L ^ ((1 : ℝ) / 5) * σ_g ^ ((4 : ℝ) / 5) * (T : ℝ) ^ ((8 : ℝ) / 5) / D ^ ((8 : ℝ) / 5)))
    (max (L ^ ((1 : ℝ) / 3) * (convexEffHessCubeVar d L D σ_h δ_h T) ^ ((2 : ℝ) / 9) *
        (T : ℝ) ^ ((2 : ℝ) / 3) / D ^ ((2 : ℝ) / 3))
      (a_h ^ ((3 : ℝ) / 5) *
        (hessEffCubeVar d σ_h δ_h (a_h ^ ((6 : ℝ) / 5) / (T : ℝ) ^ ((2 : ℝ) / 5))) ^
          ((1 : ℝ) / 3) * (T : ℝ) ^ ((4 : ℝ) / 5) / D))

theorem optConvexM_def (d : ℕ) (L D a_h σ_g σ_h δ_h : ℝ) (T : ℕ) :
    optConvexM d L D a_h σ_g σ_h δ_h T =
      max (max (100 * L)
          (L ^ ((1 : ℝ) / 5) * σ_g ^ ((4 : ℝ) / 5) * (T : ℝ) ^ ((8 : ℝ) / 5) / D ^ ((8 : ℝ) / 5)))
        (max (L ^ ((1 : ℝ) / 3) * (convexEffHessCubeVar d L D σ_h δ_h T) ^ ((2 : ℝ) / 9) *
            (T : ℝ) ^ ((2 : ℝ) / 3) / D ^ ((2 : ℝ) / 3))
          (a_h ^ ((3 : ℝ) / 5) *
            (hessEffCubeVar d σ_h δ_h (a_h ^ ((6 : ℝ) / 5) / (T : ℝ) ^ ((2 : ℝ) / 5))) ^
              ((1 : ℝ) / 3) * (T : ℝ) ^ ((4 : ℝ) / 5) / D)) := by rfl

theorem hundred_mul_le_optConvexM (d : ℕ) (L D a_h σ_g σ_h δ_h : ℝ) (T : ℕ) :
    100 * L ≤ optConvexM d L D a_h σ_g σ_h δ_h T :=
  (le_max_left _ _).trans (le_max_left _ _)

/-- Horizon effective cubic Hessian variance for Repair B (unconditional). -/
def convexEffHessCubeVarUncond (d : ℕ) (L Δ σ_h δ_h : ℝ) (T : ℕ) : ℝ :=
  hessEffCubeVar d σ_h δ_h
    (46 * L / max (100 * L)
      (L ^ ((3 : ℝ) / 7) * σ_h ^ ((6 : ℝ) / 7) * (T : ℝ) ^ ((2 : ℝ) / 7) / Δ ^ ((2 : ℝ) / 7)))

theorem convexEffHessCubeVarUncond_def (d : ℕ) (L Δ σ_h δ_h : ℝ) (T : ℕ) :
    convexEffHessCubeVarUncond d L Δ σ_h δ_h T =
      hessEffCubeVar d σ_h δ_h
        (46 * L / max (100 * L)
          (L ^ ((3 : ℝ) / 7) * σ_h ^ ((6 : ℝ) / 7) * (T : ℝ) ^ ((2 : ℝ) / 7) /
            Δ ^ ((2 : ℝ) / 7))) := by rfl

/-- Unconditional optimized regularization schedule `M` balancing the `M^(1/3) D Δ^(2/3) / T^(2/3)`
term of Repair B against the stochastic noise terms. -/
def optConvexMUncond (d : ℕ) (L Δ a_h σ_g σ_h δ_h : ℝ) (T : ℕ) : ℝ :=
  max (max (100 * L)
      (L ^ ((3 : ℝ) / 7) * σ_g ^ ((12 : ℝ) / 7) * (T : ℝ) ^ ((8 : ℝ) / 7) / Δ ^ ((8 : ℝ) / 7)))
    (max (L ^ ((3 : ℝ) / 7) * (convexEffHessCubeVarUncond d L Δ σ_h δ_h T) ^ ((2 : ℝ) / 7) *
        (T : ℝ) ^ ((2 : ℝ) / 7) / Δ ^ ((2 : ℝ) / 7))
      (a_h ^ ((9 : ℝ) / 10) *
        (hessEffCubeVar d σ_h δ_h (a_h ^ ((6 : ℝ) / 5) / (T : ℝ) ^ ((2 : ℝ) / 5))) ^
          ((1 : ℝ) / 2) * (T : ℝ) ^ ((1 : ℝ) / 5) / Δ ^ ((1 : ℝ) / 2)))

theorem optConvexMUncond_def (d : ℕ) (L Δ a_h σ_g σ_h δ_h : ℝ) (T : ℕ) :
    optConvexMUncond d L Δ a_h σ_g σ_h δ_h T =
      max (max (100 * L)
          (L ^ ((3 : ℝ) / 7) * σ_g ^ ((12 : ℝ) / 7) * (T : ℝ) ^ ((8 : ℝ) / 7) /
            Δ ^ ((8 : ℝ) / 7)))
        (max (L ^ ((3 : ℝ) / 7) * (convexEffHessCubeVarUncond d L Δ σ_h δ_h T) ^ ((2 : ℝ) / 7) *
            (T : ℝ) ^ ((2 : ℝ) / 7) / Δ ^ ((2 : ℝ) / 7))
          (a_h ^ ((9 : ℝ) / 10) *
            (hessEffCubeVar d σ_h δ_h (a_h ^ ((6 : ℝ) / 5) / (T : ℝ) ^ ((2 : ℝ) / 5))) ^
              ((1 : ℝ) / 2) * (T : ℝ) ^ ((1 : ℝ) / 5) / Δ ^ ((1 : ℝ) / 2))) := by rfl

theorem hundred_mul_le_optConvexMUncond (d : ℕ) (L Δ a_h σ_g σ_h δ_h : ℝ) (T : ℕ) :
    100 * L ≤ optConvexMUncond d L Δ a_h σ_g σ_h δ_h T :=
  (le_max_left _ _).trans (le_max_left _ _)

private lemma rpow_tri_div {a b c d p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    (a * b * c / d) ^ p = a ^ p * b ^ p * c ^ p / d ^ p := by
  rw [Real.div_rpow (by positivity) hd, Real.mul_rpow (by positivity) hc, Real.mul_rpow ha hb]

private lemma hessEff_le_of_branch {d : ℕ} {L M σ_h δ_h H B p q r : ℝ}
    (hL : 0 < L) (hML : 100 * L ≤ M) (hσh : 0 ≤ σ_h) (hδh : 0 ≤ δ_h) (hB : 0 ≤ B)
    (hH : H = hessEffCubeVar d σ_h δ_h (46 * L / max (100 * L) (L ^ p * σ_h ^ q * B)))
    (hp3 : 3 * r = q) (hr0 : 0 ≤ r) (hM3 : L ^ p * H ^ r * B ≤ M) :
    hessEffCubeVar d σ_h δ_h (46 * (L / M)) ≤ H := by
  have hM : 0 < M := by linarith
  have hH_ge : σ_h ^ (3 : ℕ) ≤ H := by
    rw [hH]; exact sigma_cube_le_hessEffCubeVar hσh hδh (by positivity)
  have hσ_le : σ_h ^ q ≤ H ^ r := by
    have hpow := Real.rpow_le_rpow (pow_nonneg hσh 3) hH_ge hr0
    rwa [← Real.rpow_natCast σ_h 3, ← Real.rpow_mul hσh, Nat.cast_ofNat, hp3] at hpow
  rw [hH]; refine hessEffCubeVar_mono_beta hδh (by positivity) ?_
  rw [show 46 * (L / M) = 46 * L / M by ring]
  refine div_le_div_of_nonneg_left (by positivity) (by positivity) (max_le hML ?_)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hσ_le (by positivity)) hB).trans hM3

private lemma lead_branch_A {A B D T r s : ℝ} (hD : 0 < D) (hT : 0 < T) :
    (A * B * T ^ r / D ^ s) * D ^ (3 : ℕ) / T ^ (2 : ℕ) = A * D ^ (3 - s) * B / T ^ (2 - r) := by
  calc _ = A * (D ^ ((3 : ℕ) : ℝ) / D ^ s) * B * (T ^ r / T ^ ((2 : ℕ) : ℝ)) := by
        simp only [Real.rpow_natCast]; ring
    _ = _ := by
        rw [← Real.rpow_sub hD, ← Real.rpow_sub hT, Nat.cast_ofNat, Nat.cast_ofNat,
          show r - 2 = -(2 - r) by ring, Real.rpow_neg hT.le, ← div_eq_mul_inv]

private lemma lead_branch_B {a b D Δ T α β r s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hΔ : 0 < Δ) (hT : 0 < T) :
    (a ^ α * b ^ β * T ^ r / Δ ^ s) ^ ((1 : ℝ) / 3) * D * Δ ^ ((2 : ℝ) / 3) /
        T ^ ((2 : ℝ) / 3) =
      a ^ (α / 3) * D * Δ ^ ((2 : ℝ) / 3 - s / 3) * b ^ (β / 3) / T ^ ((2 : ℝ) / 3 - r / 3) := by
  rw [rpow_tri_div (by positivity) (by positivity) (by positivity) (by positivity),
    ← Real.rpow_mul ha, ← Real.rpow_mul hb, ← Real.rpow_mul hT.le, ← Real.rpow_mul hΔ.le]
  calc _ = a ^ (α * (1 / 3)) * D * (Δ ^ ((2 : ℝ) / 3) / Δ ^ (s * (1 / 3))) *
          b ^ (β * (1 / 3)) * (T ^ (r * (1 / 3)) / T ^ ((2 : ℝ) / 3)) := by ring
    _ = _ := by
        rw [← Real.rpow_sub hΔ, ← Real.rpow_sub hT,
          show r * (1 / 3) - 2 / 3 = -(2 / 3 - r / 3) by ring, Real.rpow_neg hT.le,
          ← div_eq_mul_inv, show α * (1 / 3) = α / 3 by ring,
          show β * (1 / 3) = β / 3 by ring, show s * (1 / 3) = s / 3 by ring]

private lemma branch_grad_le {L M D S T σ_g p q r s : ℝ} (hL : 0 < L) (hM : 0 < M)
    (hD : 0 < D) (hS : 0 < S) (hT : 0 < T) (hσg : 0 ≤ σ_g)
    (hM2 : L ^ p * σ_g ^ q * T ^ r / S ^ s ≤ M) :
    (L / M) ^ ((1 : ℝ) / 4) * D * σ_g ≤
      L ^ ((1 : ℝ) / 4 - p / 4) * D * S ^ (s / 4) * σ_g ^ (1 - q / 4) / T ^ (r / 4) := by
  rcases eq_or_lt_of_le hσg with rfl | hσg_pos
  · rw [mul_zero]; positivity
  · have hM2_pos : 0 < L ^ p * σ_g ^ q * T ^ r / S ^ s := by positivity
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (div_nonneg hL.le hM.le)
        (div_le_div_of_nonneg_left hL.le hM2_pos hM2) (by norm_num)) hD.le) hσg).trans_eq ?_
    rw [Real.div_rpow hL.le hM2_pos.le,
      rpow_tri_div (by positivity) (by positivity) (by positivity) (by positivity),
      ← Real.rpow_mul hL.le, ← Real.rpow_mul hσg, ← Real.rpow_mul hT.le, ← Real.rpow_mul hS.le]
    calc _ = (L ^ ((1 : ℝ) / 4) / L ^ (p * (1 / 4))) * D * S ^ (s * (1 / 4)) *
            (σ_g ^ (1 : ℝ) / σ_g ^ (q * (1 / 4))) / T ^ (r * (1 / 4)) := by
          rw [Real.rpow_one]
          field_simp [(Real.rpow_pos_of_pos hL _).ne', (Real.rpow_pos_of_pos hσg_pos _).ne',
            (Real.rpow_pos_of_pos hT _).ne', (Real.rpow_pos_of_pos hS _).ne']
      _ = _ := by
          rw [← Real.rpow_sub hL, ← Real.rpow_sub hσg_pos, show p * (1 / 4) = p / 4 by ring,
            show q * (1 / 4) = q / 4 by ring, show r * (1 / 4) = r / 4 by ring,
            show s * (1 / 4) = s / 4 by ring]

private lemma branch_hess_le {L M D S T H' H p q r s : ℝ} (hL : 0 < L)
    (hD : 0 < D) (hS : 0 < S) (hT : 0 < T) (hH' : 0 ≤ H') (hH_mono : H' ≤ H)
    (hM3 : L ^ p * H ^ q * T ^ r / S ^ s ≤ M) :
    L * D * H' ^ ((2 : ℝ) / 3) / M ^ (2 : ℕ) ≤
      L ^ (1 - 2 * p) * D * S ^ (2 * s) * H ^ ((2 : ℝ) / 3 - 2 * q) / T ^ (2 * r) := by
  have hH_nn : 0 ≤ H := hH'.trans hH_mono
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hH' hH_mono (by norm_num)) (by positivity)) (sq_nonneg M)).trans ?_
  rcases eq_or_lt_of_le hH_nn with rfl | hH_pos
  · rw [Real.zero_rpow (by norm_num), mul_zero, zero_div]; positivity
  · have hM3_pos : 0 < L ^ p * H ^ q * T ^ r / S ^ s := by positivity
    refine (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hM3_pos)
      (pow_le_pow_left₀ hM3_pos.le hM3 2)).trans_eq ?_
    rw [div_pow, mul_pow, mul_pow, ← Real.rpow_natCast (L ^ p) 2, ← Real.rpow_mul hL.le,
      ← Real.rpow_natCast (H ^ q) 2, ← Real.rpow_mul hH_pos.le,
      ← Real.rpow_natCast (T ^ r) 2, ← Real.rpow_mul hT.le,
      ← Real.rpow_natCast (S ^ s) 2, ← Real.rpow_mul hS.le]
    calc _ = (L ^ (1 : ℝ) / L ^ (p * ((2 : ℕ) : ℝ))) * D * S ^ (s * ((2 : ℕ) : ℝ)) *
            (H ^ ((2 : ℝ) / 3) / H ^ (q * ((2 : ℕ) : ℝ))) / T ^ (r * ((2 : ℕ) : ℝ)) := by
          rw [Real.rpow_one]
          field_simp [(Real.rpow_pos_of_pos hL _).ne', (Real.rpow_pos_of_pos hH_pos _).ne',
            (Real.rpow_pos_of_pos hT _).ne', (Real.rpow_pos_of_pos hS _).ne']
      _ = _ := by
          rw [← Real.rpow_sub hL, ← Real.rpow_sub hH_pos, Nat.cast_ofNat,
            mul_comm p 2, mul_comm q 2, mul_comm r 2, mul_comm s 2]

private lemma branch_init_h_le {M D S T a_h H0 p q r s : ℝ} (hD : 0 < D) (hS : 0 < S)
    (hT : 0 < T) (ha_h : 0 ≤ a_h) (hH0 : 0 ≤ H0)
    (hM4 : a_h ^ p * H0 ^ q * T ^ r / S ^ s ≤ M) :
    a_h ^ ((6 : ℝ) / 5) * D * H0 ^ ((2 : ℝ) / 3) / (M * T ^ ((2 : ℝ) / 5)) ≤
      a_h ^ ((6 : ℝ) / 5 - p) * D * S ^ s * H0 ^ ((2 : ℝ) / 3 - q) / T ^ (r + (2 : ℝ) / 5) := by
  rcases eq_or_lt_of_le ha_h with rfl | ha_h_pos
  · rw [Real.zero_rpow (by norm_num), zero_mul, zero_mul, zero_div]; positivity
  · rcases eq_or_lt_of_le hH0 with rfl | hH0_pos
    · rw [Real.zero_rpow (by norm_num), mul_zero, zero_div]; positivity
    · have hM4_pos : 0 < a_h ^ p * H0 ^ q * T ^ r / S ^ s := by positivity
      refine (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_right hM4 (by positivity))).trans_eq ?_
      calc _ = (a_h ^ ((6 : ℝ) / 5) / a_h ^ p) * D * S ^ s *
              (H0 ^ ((2 : ℝ) / 3) / H0 ^ q) / (T ^ r * T ^ ((2 : ℝ) / 5)) := by
            field_simp [(Real.rpow_pos_of_pos ha_h_pos _).ne',
              (Real.rpow_pos_of_pos hH0_pos _).ne', (Real.rpow_pos_of_pos hT _).ne',
              (Real.rpow_pos_of_pos hS _).ne']
        _ = _ := by rw [← Real.rpow_sub ha_h_pos, ← Real.rpow_sub hH0_pos, ← Real.rpow_add hT]

private lemma optConvexM_rate_algebra {d : ℕ} {L D a_g a_h σ_g σ_h δ_h F0 : ℝ} {T : ℕ}
    (hL : 0 < L) (hD : 0 < D) (hT : 1 ≤ T) (ha_h0 : 0 ≤ a_h)
    (hσg : 0 ≤ σ_g) (hσh : 0 ≤ σ_h) (hδh : 0 ≤ δ_h) :
    let M : ℝ := optConvexM d L D a_h σ_g σ_h δ_h T
    let HT : ℝ := convexEffHessCubeVar d L D σ_h δ_h T
    let H0 : ℝ := hessEffCubeVar d σ_h δ_h (a_h ^ ((6 : ℝ) / 5) / (T : ℝ) ^ ((2 : ℝ) / 5))
    36578304 * M * D ^ (3 : ℕ) / (T : ℝ) ^ (2 : ℕ) + F0 * Real.exp (-(T : ℝ) / 3) +
        2450 * (L / M) ^ ((1 : ℝ) / 4) * D * σ_g +
        168360 * L * D * (hessEffCubeVar d σ_h δ_h (46 * (L / M))) ^ ((2 : ℝ) / 3) / M ^ (2 : ℕ) +
        1550 * a_g ^ ((3 : ℝ) / 7) * D * σ_g / (T : ℝ) ^ ((2 : ℝ) / 7) +
        18100 * a_h ^ ((6 : ℝ) / 5) * D * H0 ^ ((2 : ℝ) / 3) / (M * (T : ℝ) ^ ((2 : ℝ) / 5)) ≤
      3657830400 * L * D ^ (3 : ℕ) / (T : ℝ) ^ (2 : ℕ) +
        36746664 * L ^ ((1 : ℝ) / 3) * D ^ ((7 : ℝ) / 3) * HT ^ ((2 : ℝ) / 9) /
          (T : ℝ) ^ ((4 : ℝ) / 3) +
        36580754 * L ^ ((1 : ℝ) / 5) * D ^ ((7 : ℝ) / 5) * σ_g ^ ((4 : ℝ) / 5) /
          (T : ℝ) ^ ((2 : ℝ) / 5) +
        F0 * Real.exp (-(T : ℝ) / 3) +
        36596404 * a_h ^ ((3 : ℝ) / 5) * D ^ (2 : ℕ) * H0 ^ ((1 : ℝ) / 3) /
          (T : ℝ) ^ ((6 : ℝ) / 5) +
        1550 * a_g ^ ((3 : ℝ) / 7) * D * σ_g / (T : ℝ) ^ ((2 : ℝ) / 7) := by
  intro M HT H0
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hML : 100 * L ≤ M := hundred_mul_le_optConvexM d L D a_h σ_g σ_h δ_h T
  have hM : 0 < M := by linarith
  have hHT_nn : 0 ≤ HT := hessEffCubeVar_nonneg hσh hδh (by positivity)
  have hH0_nn : 0 ≤ H0 := hessEffCubeVar_nonneg hσh hδh (by positivity)
  set M1 : ℝ := 100 * L
  set M2 : ℝ :=
    L ^ ((1 : ℝ) / 5) * σ_g ^ ((4 : ℝ) / 5) * (T : ℝ) ^ ((8 : ℝ) / 5) / D ^ ((8 : ℝ) / 5)
  set M3 : ℝ :=
    L ^ ((1 : ℝ) / 3) * HT ^ ((2 : ℝ) / 9) * (T : ℝ) ^ ((2 : ℝ) / 3) / D ^ ((2 : ℝ) / 3)
  set M4 : ℝ := a_h ^ ((3 : ℝ) / 5) * H0 ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((4 : ℝ) / 5) / D
  have hM_eq : M = max (max M1 M2) (max M3 M4) := optConvexM_def d L D a_h σ_g σ_h δ_h T
  have hM2_le : M2 ≤ M := by rw [hM_eq]; exact (le_max_right _ _).trans (le_max_left _ _)
  have hM3_le : M3 ≤ M := by rw [hM_eq]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hM4_le : M4 ≤ M := by rw [hM_eq]; exact (le_max_right _ _).trans (le_max_right _ _)
  have hM_sum : M ≤ M1 + M2 + M3 + M4 := by
    have h1 := max_four_rpow_le_sum (p := 1) (show 0 ≤ M1 by positivity) (show 0 ≤ M2 by positivity)
      (show 0 ≤ M3 by positivity) (show 0 ≤ M4 by positivity)
    simp only [Real.rpow_one] at h1; rwa [← hM_eq] at h1
  have hL2 : M2 * D ^ (3 : ℕ) / (T : ℝ) ^ (2 : ℕ) =
      L ^ ((1 : ℝ) / 5) * D ^ ((7 : ℝ) / 5) * σ_g ^ ((4 : ℝ) / 5) / (T : ℝ) ^ ((2 : ℝ) / 5) := by
    dsimp only [M2]; rw [lead_branch_A hD hT_pos]; norm_num
  have hL3 : M3 * D ^ (3 : ℕ) / (T : ℝ) ^ (2 : ℕ) =
      L ^ ((1 : ℝ) / 3) * D ^ ((7 : ℝ) / 3) * HT ^ ((2 : ℝ) / 9) / (T : ℝ) ^ ((4 : ℝ) / 3) := by
    dsimp only [M3]; rw [lead_branch_A hD hT_pos]; norm_num
  have hL4 : M4 * D ^ (3 : ℕ) / (T : ℝ) ^ (2 : ℕ) =
      a_h ^ ((3 : ℝ) / 5) * D ^ (2 : ℕ) * H0 ^ ((1 : ℝ) / 3) / (T : ℝ) ^ ((6 : ℝ) / 5) := by
    dsimp only [M4]; nth_rw 1 [(Real.rpow_one D).symm]; rw [lead_branch_A hD hT_pos]; norm_num
  have hlead_le : 36578304 * M * D ^ (3 : ℕ) / (T : ℝ) ^ (2 : ℕ) ≤
      3657830400 * L * D ^ (3 : ℕ) / (T : ℝ) ^ (2 : ℕ) +
        36578304 * L ^ ((1 : ℝ) / 5) * D ^ ((7 : ℝ) / 5) * σ_g ^ ((4 : ℝ) / 5) /
          (T : ℝ) ^ ((2 : ℝ) / 5) +
        36578304 * L ^ ((1 : ℝ) / 3) * D ^ ((7 : ℝ) / 3) * HT ^ ((2 : ℝ) / 9) /
          (T : ℝ) ^ ((4 : ℝ) / 3) +
        36578304 * a_h ^ ((3 : ℝ) / 5) * D ^ (2 : ℕ) * H0 ^ ((1 : ℝ) / 3) /
          (T : ℝ) ^ ((6 : ℝ) / 5) := by
    have hmul : 36578304 * M * D ^ (3 : ℕ) / (T : ℝ) ^ (2 : ℕ) ≤
        36578304 * (M1 + M2 + M3 + M4) * D ^ (3 : ℕ) / (T : ℝ) ^ (2 : ℕ) := by gcongr
    rw [show 36578304 * (M1 + M2 + M3 + M4) * D ^ (3 : ℕ) / (T : ℝ) ^ (2 : ℕ) =
        3657830400 * L * D ^ (3 : ℕ) / (T : ℝ) ^ (2 : ℕ) +
          36578304 * (M2 * D ^ (3 : ℕ) / (T : ℝ) ^ (2 : ℕ)) +
          36578304 * (M3 * D ^ (3 : ℕ) / (T : ℝ) ^ (2 : ℕ)) +
          36578304 * (M4 * D ^ (3 : ℕ) / (T : ℝ) ^ (2 : ℕ)) by dsimp only [M1]; ring,
      hL2, hL3, hL4] at hmul
    exact hmul.trans_eq (by ring)
  have hgrad_le : 2450 * (L / M) ^ ((1 : ℝ) / 4) * D * σ_g ≤
      2450 * L ^ ((1 : ℝ) / 5) * D ^ ((7 : ℝ) / 5) * σ_g ^ ((4 : ℝ) / 5) /
        (T : ℝ) ^ ((2 : ℝ) / 5) := by
    have h := branch_grad_le hL hM hD hD hT_pos hσg hM2_le; norm_num at h
    refine (le_of_eq (by ring)).trans
      ((mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2450)).trans_eq ?_)
    have hDp : D * D ^ ((2 : ℝ) / 5) = D ^ ((7 : ℝ) / 5) := by
      rw [mul_comm, ← Real.rpow_add_one hD.ne']; norm_num
    linear_combination
      2450 * L ^ ((1 : ℝ) / 5) * σ_g ^ ((4 : ℝ) / 5) / (T : ℝ) ^ ((2 : ℝ) / 5) * hDp
  have hHT_mono : hessEffCubeVar d σ_h δ_h (46 * (L / M)) ≤ HT :=
    hessEff_le_of_branch (B := (T : ℝ) ^ ((2 : ℝ) / 3) / D ^ ((2 : ℝ) / 3))
      (p := 1 / 3) (q := 2 / 3) (r := 2 / 9) hL hML hσh hδh (by positivity)
      (by dsimp only [HT]; rw [convexEffHessCubeVar_def]; congr 3; ring)
      (by norm_num) (by norm_num) (by dsimp only [M3] at hM3_le; rwa [← mul_div_assoc])
  have hhess_le :
      168360 * L * D * (hessEffCubeVar d σ_h δ_h (46 * (L / M))) ^ ((2 : ℝ) / 3) / M ^ (2 : ℕ) ≤
      168360 * L ^ ((1 : ℝ) / 3) * D ^ ((7 : ℝ) / 3) * HT ^ ((2 : ℝ) / 9) /
        (T : ℝ) ^ ((4 : ℝ) / 3) := by
    have h := branch_hess_le hL hD hD hT_pos
      (hessEffCubeVar_nonneg hσh hδh (by positivity)) hHT_mono hM3_le; norm_num at h
    refine (le_of_eq (by ring)).trans
      ((mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 168360)).trans_eq ?_)
    have hDp : D * D ^ ((4 : ℝ) / 3) = D ^ ((7 : ℝ) / 3) := by
      rw [mul_comm, ← Real.rpow_add_one hD.ne']; norm_num
    linear_combination
      168360 * L ^ ((1 : ℝ) / 3) * HT ^ ((2 : ℝ) / 9) / (T : ℝ) ^ ((4 : ℝ) / 3) * hDp
  have hinit_h_le :
      18100 * a_h ^ ((6 : ℝ) / 5) * D * H0 ^ ((2 : ℝ) / 3) / (M * (T : ℝ) ^ ((2 : ℝ) / 5)) ≤
      18100 * a_h ^ ((3 : ℝ) / 5) * D ^ (2 : ℕ) * H0 ^ ((1 : ℝ) / 3) /
        (T : ℝ) ^ ((6 : ℝ) / 5) := by
    have hM4' : a_h ^ ((3 : ℝ) / 5) * H0 ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((4 : ℝ) / 5) /
        D ^ (1 : ℝ) ≤ M := by rwa [Real.rpow_one]
    have h := branch_init_h_le hD hD hT_pos ha_h0 hH0_nn hM4'; norm_num at h
    exact (le_of_eq (by ring)).trans
      ((mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 18100)).trans_eq (by ring))
  simp only [mul_assoc, mul_div_assoc] at hlead_le hgrad_le hhess_le hinit_h_le ⊢
  linarith

private lemma optConvexMUncond_rate_algebra {d : ℕ} {L D Δ a_g a_h σ_g σ_h δ_h F0 : ℝ} {T : ℕ}
    (hL : 0 < L) (hD : 0 < D) (hΔ : 0 < Δ) (hT : 1 ≤ T) (ha_h0 : 0 ≤ a_h)
    (hσg : 0 ≤ σ_g) (hσh : 0 ≤ σ_h) (hδh : 0 ≤ δ_h) (hF0_nn : 0 ≤ F0) (hF0_le : F0 ≤ Δ) :
    let M : ℝ := optConvexMUncond d L Δ a_h σ_g σ_h δ_h T
    let HU : ℝ := convexEffHessCubeVarUncond d L Δ σ_h δ_h T
    let H0 : ℝ := hessEffCubeVar d σ_h δ_h (a_h ^ ((6 : ℝ) / 5) / (T : ℝ) ^ ((2 : ℝ) / 5))
    101 * M ^ ((1 : ℝ) / 3) * D * F0 ^ ((2 : ℝ) / 3) / (T : ℝ) ^ ((2 : ℝ) / 3) +
        2450 * (L / M) ^ ((1 : ℝ) / 4) * D * σ_g +
        168360 * L * D * (hessEffCubeVar d σ_h δ_h (46 * (L / M))) ^ ((2 : ℝ) / 3) / M ^ (2 : ℕ) +
        1550 * a_g ^ ((3 : ℝ) / 7) * D * σ_g / (T : ℝ) ^ ((2 : ℝ) / 7) +
        18100 * a_h ^ ((6 : ℝ) / 5) * D * H0 ^ ((2 : ℝ) / 3) / (M * (T : ℝ) ^ ((2 : ℝ) / 5)) ≤
      470 * L ^ ((1 : ℝ) / 3) * D * Δ ^ ((2 : ℝ) / 3) / (T : ℝ) ^ ((2 : ℝ) / 3) +
        168461 * L ^ ((1 : ℝ) / 7) * D * Δ ^ ((4 : ℝ) / 7) * HU ^ ((2 : ℝ) / 21) /
          (T : ℝ) ^ ((4 : ℝ) / 7) +
        2551 * L ^ ((1 : ℝ) / 7) * D * Δ ^ ((2 : ℝ) / 7) * σ_g ^ ((4 : ℝ) / 7) /
          (T : ℝ) ^ ((2 : ℝ) / 7) +
        18201 * a_h ^ ((3 : ℝ) / 10) * D * Δ ^ ((1 : ℝ) / 2) * H0 ^ ((1 : ℝ) / 6) /
          (T : ℝ) ^ ((3 : ℝ) / 5) +
        1550 * a_g ^ ((3 : ℝ) / 7) * D * σ_g / (T : ℝ) ^ ((2 : ℝ) / 7) := by
  intro M HU H0
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hML : 100 * L ≤ M := hundred_mul_le_optConvexMUncond d L Δ a_h σ_g σ_h δ_h T
  have hM : 0 < M := by linarith
  have hHU_nn : 0 ≤ HU := hessEffCubeVar_nonneg hσh hδh (by positivity)
  have hH0_nn : 0 ≤ H0 := hessEffCubeVar_nonneg hσh hδh (by positivity)
  set M1 : ℝ := 100 * L
  set M2 : ℝ :=
    L ^ ((3 : ℝ) / 7) * σ_g ^ ((12 : ℝ) / 7) * (T : ℝ) ^ ((8 : ℝ) / 7) / Δ ^ ((8 : ℝ) / 7)
  set M3 : ℝ :=
    L ^ ((3 : ℝ) / 7) * HU ^ ((2 : ℝ) / 7) * (T : ℝ) ^ ((2 : ℝ) / 7) / Δ ^ ((2 : ℝ) / 7)
  set M4 : ℝ :=
    a_h ^ ((9 : ℝ) / 10) * H0 ^ ((1 : ℝ) / 2) * (T : ℝ) ^ ((1 : ℝ) / 5) / Δ ^ ((1 : ℝ) / 2)
  have hM_eq : M = max (max M1 M2) (max M3 M4) := optConvexMUncond_def d L Δ a_h σ_g σ_h δ_h T
  have hM2_le : M2 ≤ M := by rw [hM_eq]; exact (le_max_right _ _).trans (le_max_left _ _)
  have hM3_le : M3 ≤ M := by rw [hM_eq]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hM4_le : M4 ≤ M := by rw [hM_eq]; exact (le_max_right _ _).trans (le_max_right _ _)
  have hM13_sum : M ^ ((1 : ℝ) / 3) ≤
      M1 ^ ((1 : ℝ) / 3) + M2 ^ ((1 : ℝ) / 3) + M3 ^ ((1 : ℝ) / 3) + M4 ^ ((1 : ℝ) / 3) := by
    rw [hM_eq]; exact max_four_rpow_le_sum (by positivity) (by positivity) (by positivity)
      (by positivity)
  have h101 : 101 * (100 : ℝ) ^ ((1 : ℝ) / 3) ≤ 470 := by
    have h3 : (101 * (100 : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) ≤ (470 : ℝ) ^ (3 : ℕ) := by
      rw [mul_pow, show ((100 : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = 100 by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 100)]; norm_num]
      norm_num
    by_contra hlt; push Not at hlt
    linarith [pow_lt_pow_left₀ hlt (by norm_num : (0 : ℝ) ≤ 470) (by norm_num : 3 ≠ 0)]
  have hL1 : 101 * M1 ^ ((1 : ℝ) / 3) * D * Δ ^ ((2 : ℝ) / 3) / (T : ℝ) ^ ((2 : ℝ) / 3) ≤
      470 * L ^ ((1 : ℝ) / 3) * D * Δ ^ ((2 : ℝ) / 3) / (T : ℝ) ^ ((2 : ℝ) / 3) := by
    dsimp only [M1]; rw [Real.mul_rpow (by norm_num) hL.le]
    exact (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_right h101
      (by positivity : 0 ≤ L ^ ((1 : ℝ) / 3) * D * Δ ^ ((2 : ℝ) / 3) /
        (T : ℝ) ^ ((2 : ℝ) / 3))).trans_eq (by ring))
  have hL2 : M2 ^ ((1 : ℝ) / 3) * D * Δ ^ ((2 : ℝ) / 3) / (T : ℝ) ^ ((2 : ℝ) / 3) =
      L ^ ((1 : ℝ) / 7) * D * Δ ^ ((2 : ℝ) / 7) * σ_g ^ ((4 : ℝ) / 7) /
        (T : ℝ) ^ ((2 : ℝ) / 7) := by
    dsimp only [M2]; rw [lead_branch_B hL.le hσg hΔ hT_pos]; norm_num
  have hL3 : M3 ^ ((1 : ℝ) / 3) * D * Δ ^ ((2 : ℝ) / 3) / (T : ℝ) ^ ((2 : ℝ) / 3) =
      L ^ ((1 : ℝ) / 7) * D * Δ ^ ((4 : ℝ) / 7) * HU ^ ((2 : ℝ) / 21) /
        (T : ℝ) ^ ((4 : ℝ) / 7) := by
    dsimp only [M3]; rw [lead_branch_B hL.le hHU_nn hΔ hT_pos]; norm_num
  have hL4 : M4 ^ ((1 : ℝ) / 3) * D * Δ ^ ((2 : ℝ) / 3) / (T : ℝ) ^ ((2 : ℝ) / 3) =
      a_h ^ ((3 : ℝ) / 10) * D * Δ ^ ((1 : ℝ) / 2) * H0 ^ ((1 : ℝ) / 6) /
        (T : ℝ) ^ ((3 : ℝ) / 5) := by
    dsimp only [M4]; rw [lead_branch_B ha_h0 hH0_nn hΔ hT_pos]; norm_num
  have hlead_le : 101 * M ^ ((1 : ℝ) / 3) * D * F0 ^ ((2 : ℝ) / 3) / (T : ℝ) ^ ((2 : ℝ) / 3) ≤
      470 * L ^ ((1 : ℝ) / 3) * D * Δ ^ ((2 : ℝ) / 3) / (T : ℝ) ^ ((2 : ℝ) / 3) +
        101 * L ^ ((1 : ℝ) / 7) * D * Δ ^ ((2 : ℝ) / 7) * σ_g ^ ((4 : ℝ) / 7) /
          (T : ℝ) ^ ((2 : ℝ) / 7) +
        101 * L ^ ((1 : ℝ) / 7) * D * Δ ^ ((4 : ℝ) / 7) * HU ^ ((2 : ℝ) / 21) /
          (T : ℝ) ^ ((4 : ℝ) / 7) +
        101 * a_h ^ ((3 : ℝ) / 10) * D * Δ ^ ((1 : ℝ) / 2) * H0 ^ ((1 : ℝ) / 6) /
          (T : ℝ) ^ ((3 : ℝ) / 5) := by
    have hF0_rpow := Real.rpow_le_rpow hF0_nn hF0_le (by norm_num : (0 : ℝ) ≤ 2 / 3)
    have h1 : 101 * M ^ ((1 : ℝ) / 3) * D * F0 ^ ((2 : ℝ) / 3) / (T : ℝ) ^ ((2 : ℝ) / 3) ≤
        101 * (M1 ^ ((1 : ℝ) / 3) + M2 ^ ((1 : ℝ) / 3) + M3 ^ ((1 : ℝ) / 3) + M4 ^ ((1 : ℝ) / 3)) *
          D * Δ ^ ((2 : ℝ) / 3) / (T : ℝ) ^ ((2 : ℝ) / 3) := by gcongr
    rw [show 101 * (M1 ^ ((1 : ℝ) / 3) + M2 ^ ((1 : ℝ) / 3) + M3 ^ ((1 : ℝ) / 3) +
            M4 ^ ((1 : ℝ) / 3)) * D * Δ ^ ((2 : ℝ) / 3) / (T : ℝ) ^ ((2 : ℝ) / 3) =
          101 * M1 ^ ((1 : ℝ) / 3) * D * Δ ^ ((2 : ℝ) / 3) / (T : ℝ) ^ ((2 : ℝ) / 3) +
            101 * (M2 ^ ((1 : ℝ) / 3) * D * Δ ^ ((2 : ℝ) / 3) / (T : ℝ) ^ ((2 : ℝ) / 3)) +
            101 * (M3 ^ ((1 : ℝ) / 3) * D * Δ ^ ((2 : ℝ) / 3) / (T : ℝ) ^ ((2 : ℝ) / 3)) +
            101 * (M4 ^ ((1 : ℝ) / 3) * D * Δ ^ ((2 : ℝ) / 3) / (T : ℝ) ^ ((2 : ℝ) / 3)) by ring,
      hL2, hL3, hL4] at h1
    simp only [mul_assoc, mul_div_assoc] at h1 hL1 ⊢; linarith
  have hgrad_le : 2450 * (L / M) ^ ((1 : ℝ) / 4) * D * σ_g ≤
      2450 * L ^ ((1 : ℝ) / 7) * D * Δ ^ ((2 : ℝ) / 7) * σ_g ^ ((4 : ℝ) / 7) /
        (T : ℝ) ^ ((2 : ℝ) / 7) := by
    have h := branch_grad_le hL hM hD hΔ hT_pos hσg hM2_le; norm_num at h
    exact (le_of_eq (by ring)).trans
      ((mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2450)).trans_eq (by ring))
  have hHU_mono : hessEffCubeVar d σ_h δ_h (46 * (L / M)) ≤ HU :=
    hessEff_le_of_branch (B := (T : ℝ) ^ ((2 : ℝ) / 7) / Δ ^ ((2 : ℝ) / 7))
      (p := 3 / 7) (q := 6 / 7) (r := 2 / 7) hL hML hσh hδh (by positivity)
      (by dsimp only [HU]; rw [convexEffHessCubeVarUncond_def]; congr 3; ring)
      (by norm_num) (by norm_num) (by dsimp only [M3] at hM3_le; rwa [← mul_div_assoc])
  have hhess_le :
      168360 * L * D * (hessEffCubeVar d σ_h δ_h (46 * (L / M))) ^ ((2 : ℝ) / 3) / M ^ (2 : ℕ) ≤
      168360 * L ^ ((1 : ℝ) / 7) * D * Δ ^ ((4 : ℝ) / 7) * HU ^ ((2 : ℝ) / 21) /
        (T : ℝ) ^ ((4 : ℝ) / 7) := by
    have h := branch_hess_le hL hD hΔ hT_pos
      (hessEffCubeVar_nonneg hσh hδh (by positivity)) hHU_mono hM3_le; norm_num at h
    exact (le_of_eq (by ring)).trans
      ((mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 168360)).trans_eq (by ring))
  have hinit_h_le :
      18100 * a_h ^ ((6 : ℝ) / 5) * D * H0 ^ ((2 : ℝ) / 3) / (M * (T : ℝ) ^ ((2 : ℝ) / 5)) ≤
      18100 * a_h ^ ((3 : ℝ) / 10) * D * Δ ^ ((1 : ℝ) / 2) * H0 ^ ((1 : ℝ) / 6) /
        (T : ℝ) ^ ((3 : ℝ) / 5) := by
    have h := branch_init_h_le hD hΔ hT_pos ha_h0 hH0_nn hM4_le; norm_num at h
    exact (le_of_eq (by ring)).trans
      ((mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 18100)).trans_eq (by ring))
  simp only [mul_assoc, mul_div_assoc] at hlead_le hgrad_le hhess_le hinit_h_le ⊢
  linarith

section SharedOptM
variable {m0 : MeasurableSpace Ω} [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ m0} {L D a_g a_h σ_g σ_h δ_h : ℝ} {T : ℕ}
  (hL : 0 < L) (hD : 0 < D) (hT : 1 ≤ T)
  (ha_g0 : 0 ≤ a_g) (ha_g1 : a_g ≤ 1) (ha_h0 : 0 ≤ a_h) (ha_h1 : a_h ≤ 1)
  (hσg : 0 ≤ σ_g) (hσh : 0 ≤ σ_h) (hδh : 0 ≤ δ_h)
  {fTilde ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hfTilde : TauCeti.HasLipschitzHessian L fTilde)
  (hfTilde_conv : ConvexOn ℝ Set.univ fTilde) (hψ : ConvexOn ℝ Set.univ ψ)
  {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : ∀ z, fTilde xStar + ψ xStar ≤ fTilde z + ψ z)
  {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {H : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
  {gradOracle : ℕ → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)}
  {hessOracle : ℕ → EuclideanSpace ℝ (Fin d) → Ω → Matrix (Fin d) (Fin d) ℝ}
  (hH_symm : ∀ t < T, ∀ ω, (H t ω).IsSymm) (hbdd : ∀ t < T, ∀ ω, ‖x (t + 1) ω - xStar‖ ≤ D)
  (hx_meas : ∀ s, AEStronglyMeasurable (x s) μ) (hg0_meas : AEStronglyMeasurable (g 0) μ)
  (hH0_meas : AEStronglyMeasurable (H 0) μ)
  (hf_int : ∀ s ≤ T, Integrable (fun ω ↦ fTilde (x s ω) + ψ (x s ω)) μ)
  (hf_rpow_int : ∀ t < T, Integrable (fun ω ↦
    ((fTilde (x (t + 1) ω) + ψ (x (t + 1) ω)) - (fTilde xStar + ψ xStar)) ^ ((3 : ℝ) / 2)) μ)
  (hn0_int : Integrable (fun ω ↦ ‖g 0 ω - gradient fTilde (x 0 ω)‖ ^ ((3 : ℝ) / 2)) μ)
  (hn0_bound : ∫ ω, ‖g 0 ω - gradient fTilde (x 0 ω)‖ ^ ((3 : ℝ) / 2) ∂μ ≤
    (a_g * σ_g) ^ ((3 : ℝ) / 2))
  (hN0_int : Integrable (fun ω ↦ ‖H 0 ω - hessianMatrix fTilde (x 0 ω)‖ ^ (3 : ℕ)) μ)
  (hN0_cube : ∫ ω, ‖H 0 ω - hessianMatrix fTilde (x 0 ω)‖ ^ (3 : ℕ) ∂μ ≤ (a_h * σ_h) ^ (3 : ℕ))
  (hr_int : ∀ k, Integrable (fun ω ↦ ‖x (k + 1) ω - x k ω‖ ^ (3 : ℕ)) μ)
  (hN_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)]
    (fun ω ↦ hessOracle (k + 1) (x (k + 1) ω) ω - hessianMatrix fTilde (x (k + 1) ω)))
  (hN_symm : ∀ k, ∀ᵐ ω ∂μ,
    (hessOracle (k + 1) (x (k + 1) ω) ω - hessianMatrix fTilde (x (k + 1) ω)).IsSymm)
  (hN_mean : ∀ k, μ[fun ω ↦ hessOracle (k + 1) (x (k + 1) ω) ω -
    hessianMatrix fTilde (x (k + 1) ω) | ℱ k] =ᵐ[μ] 0)
  (hN_var : ∀ k, ∀ᵐ ω ∂μ, μ[fun ω' ↦ (hessOracle (k + 1) (x (k + 1) ω') ω' -
    hessianMatrix fTilde (x (k + 1) ω')) ^ (2 : ℕ) | ℱ k] ω ≤
    σ_h ^ (2 : ℕ) • (1 : Matrix (Fin d) (Fin d) ℝ))
  (hN_bdd : ∀ k, ∀ᵐ ω ∂μ,
    ‖hessOracle (k + 1) (x (k + 1) ω) ω - hessianMatrix fTilde (x (k + 1) ω)‖ ≤ δ_h)

include hL hD hT ha_g0 ha_g1 ha_h0 ha_h1 hσg hσh hδh hfTilde hfTilde_conv hψ hxStar hH_symm
  hbdd hx_meas hg0_meas hH0_meas hf_int hf_rpow_int hn0_int hn0_bound hN0_int hN0_cube hr_int
  hN_meas hN_symm hN_mean hN_var hN_bdd

/-- **Optimized-`M` composite convex convergence rate (Repair A, nonnegative `a_t`)**: choosing
`M = optConvexM d L D a_h σ_g σ_h δ_h T` achieves
`O(L D^3 / T^2 + L^(1/3) D^(7/3) σ̃_h(T)^(2/3) / T^(4/3) + L^(1/5) D^(7/5) σ_g^(4/5) / T^(2/5) +
F_0 exp(-T/3) + a_h^(3/5) D^2 σ̃_{h0} / T^(6/5) + a_g^(3/7) D σ_g / T^(2/7))`. -/
theorem convex_convergence_rate_opt_M_of_nonneg
    (hstep : ∀ t < T, ∀ ω, IsCompositeCubicStep (optConvexM d L D a_h σ_g σ_h δ_h T)
      (g t ω) (H t ω) ψ (x t ω) (x (t + 1) ω))
    (hg : IsITGradMomentum (scnmAlpha a_g L (optConvexM d L D a_h σ_g σ_h δ_h T) T) x g gradOracle)
    (hH : IsHBHessMomentum (scnmBeta a_h L (optConvexM d L D a_h σ_g σ_h δ_h T) T) x H hessOracle)
    (hn : IsMartingaleDifference (fun k ω ↦ gradOracle (k + 1)
      (transportPoint (scnmAlpha a_g L (optConvexM d L D a_h σ_g σ_h δ_h T) T)
        (x k ω) (x (k + 1) ω)) ω -
      gradient fTilde (transportPoint (scnmAlpha a_g L (optConvexM d L D a_h σ_g σ_h δ_h T) T)
        (x k ω) (x (k + 1) ω))) ℱ μ)
    (hn_L2 : ∀ k, MemLp (fun ω ↦ gradOracle (k + 1)
      (transportPoint (scnmAlpha a_g L (optConvexM d L D a_h σ_g σ_h δ_h T) T)
        (x k ω) (x (k + 1) ω)) ω -
      gradient fTilde (transportPoint (scnmAlpha a_g L (optConvexM d L D a_h σ_g σ_h δ_h T) T)
        (x k ω) (x (k + 1) ω))) 2 μ)
    (hn_var : ∀ k, ∫ ω, ‖gradOracle (k + 1)
      (transportPoint (scnmAlpha a_g L (optConvexM d L D a_h σ_g σ_h δ_h T) T)
        (x k ω) (x (k + 1) ω)) ω -
      gradient fTilde (transportPoint (scnmAlpha a_g L (optConvexM d L D a_h σ_g σ_h δ_h T) T)
        (x k ω) (x (k + 1) ω))‖ ^ (2 : ℕ) ∂μ ≤ σ_g ^ (2 : ℕ))
    (ha_nn : ∀ t < T, 0 ≤ ∫ ω, (4 * ‖g t ω - gradient fTilde (x t ω)‖ ^ ((3 : ℝ) / 2) /
      Real.sqrt (optConvexM d L D a_h σ_g σ_h δ_h T) +
      73 * ‖H t ω - hessianMatrix fTilde (x t ω)‖ ^ (3 : ℕ) /
        (optConvexM d L D a_h σ_g σ_h δ_h T) ^ (2 : ℕ) -
      optConvexM d L D a_h σ_g σ_h δ_h T * ‖x (t + 1) ω - x t ω‖ ^ (3 : ℕ) / 72) ∂μ) :
    (Finset.range (T + 1)).inf' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero T))
        (fun s ↦ (∫ ω, (fTilde (x s ω) + ψ (x s ω)) ∂μ) - (fTilde xStar + ψ xStar)) ≤
      3657830400 * L * D ^ (3 : ℕ) / (T : ℝ) ^ (2 : ℕ) +
        36746664 * L ^ ((1 : ℝ) / 3) * D ^ ((7 : ℝ) / 3) *
          (convexEffHessCubeVar d L D σ_h δ_h T) ^ ((2 : ℝ) / 9) / (T : ℝ) ^ ((4 : ℝ) / 3) +
        36580754 * L ^ ((1 : ℝ) / 5) * D ^ ((7 : ℝ) / 5) * σ_g ^ ((4 : ℝ) / 5) /
          (T : ℝ) ^ ((2 : ℝ) / 5) +
        ((∫ ω, (fTilde (x 0 ω) + ψ (x 0 ω)) ∂μ) - (fTilde xStar + ψ xStar)) *
          Real.exp (-(T : ℝ) / 3) +
        36596404 * a_h ^ ((3 : ℝ) / 5) * D ^ (2 : ℕ) *
          (hessEffCubeVar d σ_h δ_h (a_h ^ ((6 : ℝ) / 5) / (T : ℝ) ^ ((2 : ℝ) / 5))) ^
            ((1 : ℝ) / 3) / (T : ℝ) ^ ((6 : ℝ) / 5) +
        1550 * a_g ^ ((3 : ℝ) / 7) * D * σ_g / (T : ℝ) ^ ((2 : ℝ) / 7) :=
  (convex_convergence_rate_of_nonneg hL (hundred_mul_le_optConvexM d L D a_h σ_g σ_h δ_h T) hD hT
    ha_g0 ha_g1 ha_h0 ha_h1 hσg hσh hδh hfTilde hfTilde_conv hψ hxStar hH_symm hstep hbdd hg hH
    hx_meas hg0_meas hH0_meas hf_int hf_rpow_int hn0_int hn0_bound hN0_int hN0_cube hr_int hn
    hn_L2 hn_var hN_meas hN_symm hN_mean hN_var hN_bdd ha_nn).trans
    (optConvexM_rate_algebra hL hD hT ha_h0 hσg hσh hδh)

/-- **Optimized-`M` unconditional composite convex convergence rate (Repair B)**: with zero sign
assumption on `a_t` and `F_0 ≤ Δ`, choosing `M = optConvexMUncond d L Δ a_h σ_g σ_h δ_h T` yields
vanishing rates in `T` across every optimization and stochastic noise term. -/
theorem convex_convergence_rate_opt_M_unconditional {Δ : ℝ} (hΔ : 0 < Δ)
    (hF0_le : (∫ ω, (fTilde (x 0 ω) + ψ (x 0 ω)) ∂μ) - (fTilde xStar + ψ xStar) ≤ Δ)
    (hstep : ∀ t < T, ∀ ω, IsCompositeCubicStep (optConvexMUncond d L Δ a_h σ_g σ_h δ_h T)
      (g t ω) (H t ω) ψ (x t ω) (x (t + 1) ω))
    (hg : IsITGradMomentum (scnmAlpha a_g L (optConvexMUncond d L Δ a_h σ_g σ_h δ_h T) T)
      x g gradOracle)
    (hH : IsHBHessMomentum (scnmBeta a_h L (optConvexMUncond d L Δ a_h σ_g σ_h δ_h T) T)
      x H hessOracle)
    (hn : IsMartingaleDifference (fun k ω ↦ gradOracle (k + 1)
      (transportPoint (scnmAlpha a_g L (optConvexMUncond d L Δ a_h σ_g σ_h δ_h T) T)
        (x k ω) (x (k + 1) ω)) ω -
      gradient fTilde (transportPoint (scnmAlpha a_g L (optConvexMUncond d L Δ a_h σ_g σ_h δ_h T) T)
        (x k ω) (x (k + 1) ω))) ℱ μ)
    (hn_L2 : ∀ k, MemLp (fun ω ↦ gradOracle (k + 1)
      (transportPoint (scnmAlpha a_g L (optConvexMUncond d L Δ a_h σ_g σ_h δ_h T) T)
        (x k ω) (x (k + 1) ω)) ω -
      gradient fTilde (transportPoint (scnmAlpha a_g L (optConvexMUncond d L Δ a_h σ_g σ_h δ_h T) T)
        (x k ω) (x (k + 1) ω))) 2 μ)
    (hn_var : ∀ k, ∫ ω, ‖gradOracle (k + 1)
      (transportPoint (scnmAlpha a_g L (optConvexMUncond d L Δ a_h σ_g σ_h δ_h T) T)
        (x k ω) (x (k + 1) ω)) ω -
      gradient fTilde (transportPoint (scnmAlpha a_g L (optConvexMUncond d L Δ a_h σ_g σ_h δ_h T) T)
        (x k ω) (x (k + 1) ω))‖ ^ (2 : ℕ) ∂μ ≤ σ_g ^ (2 : ℕ)) :
    (Finset.range (T + 1)).inf' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero T))
        (fun s ↦ (∫ ω, (fTilde (x s ω) + ψ (x s ω)) ∂μ) - (fTilde xStar + ψ xStar)) ≤
      470 * L ^ ((1 : ℝ) / 3) * D * Δ ^ ((2 : ℝ) / 3) / (T : ℝ) ^ ((2 : ℝ) / 3) +
        168461 * L ^ ((1 : ℝ) / 7) * D * Δ ^ ((4 : ℝ) / 7) *
          (convexEffHessCubeVarUncond d L Δ σ_h δ_h T) ^ ((2 : ℝ) / 21) /
          (T : ℝ) ^ ((4 : ℝ) / 7) +
        2551 * L ^ ((1 : ℝ) / 7) * D * Δ ^ ((2 : ℝ) / 7) * σ_g ^ ((4 : ℝ) / 7) /
          (T : ℝ) ^ ((2 : ℝ) / 7) +
        18201 * a_h ^ ((3 : ℝ) / 10) * D * Δ ^ ((1 : ℝ) / 2) *
          (hessEffCubeVar d σ_h δ_h (a_h ^ ((6 : ℝ) / 5) / (T : ℝ) ^ ((2 : ℝ) / 5))) ^
            ((1 : ℝ) / 6) / (T : ℝ) ^ ((3 : ℝ) / 5) +
        1550 * a_g ^ ((3 : ℝ) / 7) * D * σ_g / (T : ℝ) ^ ((2 : ℝ) / 7) := by
  have hF0_nn : 0 ≤ (∫ ω, (fTilde (x 0 ω) + ψ (x 0 ω)) ∂μ) - (fTilde xStar + ψ xStar) := by
    have h := integral_mono (integrable_const (fTilde xStar + ψ xStar)) (hf_int 0 (Nat.zero_le T))
      fun ω ↦ hxStar (x 0 ω)
    rw [integral_const, probReal_univ, one_smul] at h; exact sub_nonneg.mpr h
  exact (convex_convergence_rate_unconditional hL
    (hundred_mul_le_optConvexMUncond d L Δ a_h σ_g σ_h δ_h T) hD hT ha_g0 ha_g1 ha_h0 ha_h1
    hσg hσh hδh hfTilde hfTilde_conv hψ hxStar hH_symm hstep hbdd hg hH hx_meas hg0_meas
    hH0_meas hf_int hf_rpow_int hn0_int hn0_bound hN0_int hN0_cube hr_int hn hn_L2 hn_var
    hN_meas hN_symm hN_mean hN_var hN_bdd).trans
    (optConvexMUncond_rate_algebra hL hD hΔ hT ha_h0 hσg hσh hδh hF0_nn hF0_le)

end SharedOptM

private lemma div_rpow_le_of_rpow_le {B ε T p : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) (hT : 0 < T)
    (hp : 0 < p) (h : (6 * B / ε) ^ p⁻¹ ≤ T) : B / T ^ p ≤ ε / 6 := by
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) h hp.le
  rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hp.ne', Real.rpow_one] at hpow
  rw [div_le_iff₀ (Real.rpow_pos_of_pos hT _)]
  linarith [mul_le_mul_of_nonneg_left ((div_le_iff₀ hε).mp hpow) (by norm_num : (0 : ℝ) ≤ 1 / 6)]

private lemma complexity_term4_le {c x y z ε T p α β γ : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hz : 0 ≤ z) (hε : 0 < ε) (hT : 0 < T) (hp : 0 < p)
    (h : (6 * c) ^ p⁻¹ * x ^ (α * p⁻¹) * y ^ (β * p⁻¹) * z ^ (γ * p⁻¹) / ε ^ p⁻¹ ≤ T) :
    c * x ^ α * y ^ β * z ^ γ / T ^ p ≤ ε / 6 := by
  refine div_rpow_le_of_rpow_le (by positivity) hε hT hp ?_
  rw [show 6 * (c * x ^ α * y ^ β * z ^ γ) = (6 * c) * x ^ α * y ^ β * z ^ γ by ring,
    Real.div_rpow (by positivity) hε.le, Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hx, ← Real.rpow_mul hy, ← Real.rpow_mul hz]
  exact h

/-- **Convex iteration complexity corollary**: if `minF` satisfies the optimized-`M` bound of
`convex_convergence_rate_opt_M_of_nonneg`, then `minF ≤ ε` whenever `T` exceeds the explicit
`O((L D^3 / ε)^(1/2) + L^(1/4) D^(7/4) σ̃_h^(1/2) / ε^(3/4) +
L^(1/2) D^(7/2) σ_g^2 / ε^(5/2) + log(F_0 / ε) + ...)` threshold (with the sharp `(L D^3 / ε)^(1/2)`
leading exponent). -/
theorem convex_iteration_complexity {L D F0 σ_g HT H0 a_g a_h ε minF : ℝ} {T : ℕ}
    (hL : 0 < L) (hD : 0 < D) (hF0 : 0 ≤ F0) (hσg : 0 ≤ σ_g) (hHT : 0 ≤ HT) (hH0 : 0 ≤ H0)
    (ha_g : 0 ≤ a_g) (ha_h : 0 ≤ a_h) (hε : 0 < ε) (hT : 1 ≤ T)
    (hrate : minF ≤
      3657830400 * L * D ^ (3 : ℕ) / (T : ℝ) ^ (2 : ℕ) +
        36746664 * L ^ ((1 : ℝ) / 3) * D ^ ((7 : ℝ) / 3) * HT ^ ((2 : ℝ) / 9) /
          (T : ℝ) ^ ((4 : ℝ) / 3) +
        36580754 * L ^ ((1 : ℝ) / 5) * D ^ ((7 : ℝ) / 5) * σ_g ^ ((4 : ℝ) / 5) /
          (T : ℝ) ^ ((2 : ℝ) / 5) +
        F0 * Real.exp (-(T : ℝ) / 3) +
        36596404 * a_h ^ ((3 : ℝ) / 5) * D ^ (2 : ℕ) * H0 ^ ((1 : ℝ) / 3) /
          (T : ℝ) ^ ((6 : ℝ) / 5) +
        1550 * a_g ^ ((3 : ℝ) / 7) * D * σ_g / (T : ℝ) ^ ((2 : ℝ) / 7))
    (hT_ge :
      (6 * 3657830400 * L * D ^ (3 : ℕ) / ε) ^ ((1 : ℝ) / 2) +
        (6 * 36746664 : ℝ) ^ ((3 : ℝ) / 4) * L ^ ((1 : ℝ) / 4) * D ^ ((7 : ℝ) / 4) *
          HT ^ ((1 : ℝ) / 6) / ε ^ ((3 : ℝ) / 4) +
        (6 * 36580754 : ℝ) ^ ((5 : ℝ) / 2) * L ^ ((1 : ℝ) / 2) * D ^ ((7 : ℝ) / 2) *
          σ_g ^ (2 : ℕ) / ε ^ ((5 : ℝ) / 2) +
        3 * max 0 (Real.log (6 * F0 / ε)) +
        (6 * 36596404 : ℝ) ^ ((5 : ℝ) / 6) * a_h ^ ((1 : ℝ) / 2) * D ^ ((5 : ℝ) / 3) *
          H0 ^ ((5 : ℝ) / 18) / ε ^ ((5 : ℝ) / 6) +
        (6 * 1550 : ℝ) ^ ((7 : ℝ) / 2) * a_g ^ ((3 : ℝ) / 2) * D ^ ((7 : ℝ) / 2) *
          σ_g ^ ((7 : ℝ) / 2) / ε ^ ((7 : ℝ) / 2) ≤ (T : ℝ)) :
    minF ≤ ε := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hnn1 : 0 ≤ (6 * 3657830400 * L * D ^ (3 : ℕ) / ε) ^ ((1 : ℝ) / 2) := by positivity
  have hnn2 : 0 ≤ (6 * 36746664 : ℝ) ^ ((3 : ℝ) / 4) * L ^ ((1 : ℝ) / 4) *
      D ^ ((7 : ℝ) / 4) * HT ^ ((1 : ℝ) / 6) / ε ^ ((3 : ℝ) / 4) := by positivity
  have hnn3 : 0 ≤ (6 * 36580754 : ℝ) ^ ((5 : ℝ) / 2) * L ^ ((1 : ℝ) / 2) *
      D ^ ((7 : ℝ) / 2) * σ_g ^ (2 : ℕ) / ε ^ ((5 : ℝ) / 2) := by positivity
  have hnn4 : 0 ≤ 3 * max 0 (Real.log (6 * F0 / ε)) := by positivity
  have hnn5 : 0 ≤ (6 * 36596404 : ℝ) ^ ((5 : ℝ) / 6) * a_h ^ ((1 : ℝ) / 2) *
      D ^ ((5 : ℝ) / 3) * H0 ^ ((5 : ℝ) / 18) / ε ^ ((5 : ℝ) / 6) := by positivity
  have hnn6 : 0 ≤ (6 * 1550 : ℝ) ^ ((7 : ℝ) / 2) * a_g ^ ((3 : ℝ) / 2) *
      D ^ ((7 : ℝ) / 2) * σ_g ^ ((7 : ℝ) / 2) / ε ^ ((7 : ℝ) / 2) := by positivity
  have ht1 : 3657830400 * L * D ^ (3 : ℕ) / (T : ℝ) ^ (2 : ℕ) ≤ ε / 6 := by
    rw [← Real.rpow_natCast (T : ℝ) 2]
    refine div_rpow_le_of_rpow_le (by positivity) hε hT_pos (by norm_num) ?_
    rw [show 6 * (3657830400 * L * D ^ (3 : ℕ)) = 6 * 3657830400 * L * D ^ (3 : ℕ) by ring,
      show (((2 : ℕ) : ℝ))⁻¹ = (1 : ℝ) / 2 by norm_num]; linarith
  have ht2 := complexity_term4_le (c := 36746664) (α := 1 / 3) (β := 7 / 3) (γ := 2 / 9)
    (p := 4 / 3) (by norm_num) hL.le hD.le hHT hε hT_pos (by norm_num) (by norm_num; linarith)
  have ht3 := complexity_term4_le (c := 36580754) (α := 1 / 5) (β := 7 / 5) (γ := 4 / 5)
    (p := 2 / 5) (by norm_num) hL.le hD.le hσg hε hT_pos (by norm_num) (by norm_num; linarith)
  have ht4 : F0 * Real.exp (-(T : ℝ) / 3) ≤ ε / 6 := by
    rcases eq_or_lt_of_le hF0 with rfl | hF0_pos
    · rw [zero_mul]; positivity
    · have hexp := Real.exp_le_exp.mpr (show Real.log (6 * F0 / ε) ≤ (T : ℝ) / 3 by
        linarith [le_max_right (0 : ℝ) (Real.log (6 * F0 / ε))])
      rw [Real.exp_log (by positivity)] at hexp
      have hmul := mul_le_mul_of_nonneg_right hexp (Real.exp_pos (-(T : ℝ) / 3)).le
      rw [← Real.exp_add, show (T : ℝ) / 3 + -(T : ℝ) / 3 = 0 by ring, Real.exp_zero] at hmul
      linarith [mul_le_mul_of_nonneg_left hmul (show 0 ≤ ε / 6 by positivity),
        show ε / 6 * (6 * F0 / ε * Real.exp (-(T : ℝ) / 3)) =
          F0 * Real.exp (-(T : ℝ) / 3) by field_simp [hε.ne']]
  have ht5 := complexity_term4_le (c := 36596404) (α := 3 / 5) (β := 2) (γ := 1 / 3)
    (p := 6 / 5) (by norm_num) ha_h hD.le hH0 hε hT_pos (by norm_num) (by norm_num; linarith)
  have ht6 := complexity_term4_le (c := 1550) (α := 3 / 7) (β := 1) (γ := 1)
    (p := 2 / 7) (by norm_num) ha_g hD.le hσg hε hT_pos (by norm_num) (by norm_num; linarith)
  norm_num at ht5 ht6; linarith

end OptimizedM

/-! ### 4. Concrete Joint Intended-Domain Non-Vacuity Witness -/

section NonVacuityWitness

private def cwUnit : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))

private lemma cwUnit_norm : ‖cwUnit‖ = 1 := by
  have hsq : ‖cwUnit‖ ^ (2 : ℕ) = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [cwUnit]
  nlinarith [norm_nonneg cwUnit]

private lemma eq_smul_cwUnit (u : EuclideanSpace ℝ (Fin 1)) : u = (u 0) • cwUnit := by
  ext i; fin_cases i; simp [cwUnit]

private lemma norm_smul_cwUnit (r : ℝ) : ‖r • cwUnit‖ = |r| := by
  rw [norm_smul, Real.norm_eq_abs, cwUnit_norm, mul_one]

private lemma inner_smul_cwUnit (a b : ℝ) : ⟪a • cwUnit, b • cwUnit⟫_ℝ = a * b := by
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, cwUnit_norm]; ring

private lemma toEuclideanLin_smul_one_cwUnit (h r : ℝ) :
    (h • (1 : Matrix (Fin 1) (Fin 1) ℝ)).toEuclideanLin (r • cwUnit) = (h * r) • cwUnit := by
  ext i; fin_cases i; simp [cwUnit]; ring

private lemma norm_smul_one_fin1_cw (c : ℝ) : ‖c • (1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = |c| := by
  rw [norm_smul, Real.norm_eq_abs, Matrix.cstar_norm_def,
    show Matrix.toEuclideanCLM (𝕜 := ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) by ext v i; simp,
    ContinuousLinearMap.norm_id, mul_one]

private def cwCubicStep1D (M c h : ℝ) : ℝ :=
  if 0 ≤ c then (h - Real.sqrt (h ^ (2 : ℕ) + 2 * M * c)) / M
  else (Real.sqrt (h ^ (2 : ℕ) - 2 * M * c) - h) / M

private lemma cwCubicStep1D_opt {M c h : ℝ} (hM : 0 < M) (hh : 0 ≤ h) :
    c + h * cwCubicStep1D M c h + (M / 2) * |cwCubicStep1D M c h| * cwCubicStep1D M c h = 0 := by
  unfold cwCubicStep1D; split_ifs with hc
  · set s := Real.sqrt (h ^ (2 : ℕ) + 2 * M * c)
    have hs_ge : h ≤ s := by
      simpa [Real.sqrt_sq hh] using
        Real.sqrt_le_sqrt (show h ^ (2 : ℕ) ≤ h ^ (2 : ℕ) + 2 * M * c by nlinarith)
    rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hM.le)]
    have hs2 := Real.sq_sqrt (show 0 ≤ h ^ (2 : ℕ) + 2 * M * c by nlinarith)
    field_simp [hM.ne']; nlinarith
  · push Not at hc; set s := Real.sqrt (h ^ (2 : ℕ) - 2 * M * c)
    have hs_ge : h ≤ s := by
      simpa [Real.sqrt_sq hh] using
        Real.sqrt_le_sqrt (show h ^ (2 : ℕ) ≤ h ^ (2 : ℕ) - 2 * M * c by nlinarith)
    rw [abs_of_nonneg (div_nonneg (by linarith) hM.le)]
    have hs2 := Real.sq_sqrt (show 0 ≤ h ^ (2 : ℕ) - 2 * M * c by nlinarith)
    field_simp [hM.ne']; nlinarith

private lemma abs_cwCubicStep1D_le_half {c h : ℝ} (hh : 0 ≤ h) (hc : |c| ≤ 10) :
    |cwCubicStep1D 100 c h| ≤ 1 / 2 := by
  set r := cwCubicStep1D 100 c h
  have h1 : 50 * |r| * r ^ (2 : ℕ) + h * r ^ (2 : ℕ) = -(c * r) := by
    linear_combination r * cwCubicStep1D_opt (M := 100) (by norm_num) hh (c := c)
  have h2 : -(c * r) ≤ 10 * |r| := by
    have hneg := neg_le_abs (c * r); rw [abs_mul] at hneg; nlinarith [abs_nonneg r]
  have h3 : r ^ (2 : ℕ) = |r| ^ (2 : ℕ) := (sq_abs r).symm
  by_contra hlt; push Not at hlt
  have hcube : (1 / 4 : ℝ) * |r| < |r| * |r| ^ (2 : ℕ) := by nlinarith
  nlinarith [mul_nonneg hh (sq_nonneg r)]

private lemma isCubicStep_fin1_cw {M c h : ℝ} (hM : 0 < M) (hh : 0 ≤ h)
    (x : EuclideanSpace ℝ (Fin 1)) :
    IsCubicStep M (c • cwUnit) (h • (1 : Matrix (Fin 1) (Fin 1) ℝ)) x
      (x + cwCubicStep1D M c h • cwUnit) := by
  rw [isCubicStep_iff]; intro y _
  set r := cwCubicStep1D M c h; set u := (y - x) 0
  have hopt : c + h * r + (M / 2) * |r| * r = 0 := cwCubicStep1D_opt hM hh (c := c)
  change cubicModel M (c • cwUnit) (h • (1 : Matrix (Fin 1) (Fin 1) ℝ)) x (x + r • cwUnit) ≤
    cubicModel M (c • cwUnit) (h • (1 : Matrix (Fin 1) (Fin 1) ℝ)) x y
  rw [show cubicModel M (c • cwUnit) (h • (1 : Matrix (Fin 1) (Fin 1) ℝ)) x (x + r • cwUnit) =
      c * r + (1 / 2 : ℝ) * h * r ^ (2 : ℕ) + (M / 6) * |r| ^ (3 : ℕ) by
      rw [cubicModel_def, add_sub_cancel_left, toEuclideanLin_smul_one_cwUnit,
        inner_smul_cwUnit, inner_smul_cwUnit, norm_smul_cwUnit]; ring,
    show cubicModel M (c • cwUnit) (h • (1 : Matrix (Fin 1) (Fin 1) ℝ)) x y =
      c * u + (1 / 2 : ℝ) * h * u ^ (2 : ℕ) + (M / 6) * |u| ^ (3 : ℕ) by
      rw [cubicModel_def, eq_smul_cwUnit (y - x), toEuclideanLin_smul_one_cwUnit,
        inner_smul_cwUnit, inner_smul_cwUnit, norm_smul_cwUnit]; ring]
  have hcub : 0 ≤ |u| ^ (3 : ℕ) + 2 * |r| ^ (3 : ℕ) - 3 * |r| * r * u := by
    have h1 := mul_le_mul_of_nonneg_left
      (show r * u ≤ |r| * |u| by rw [← abs_mul]; exact le_abs_self _)
      (show (0 : ℝ) ≤ 3 * |r| by positivity)
    linarith [show 0 ≤ (|u| - |r|) ^ (2 : ℕ) * (|u| + 2 * |r|) by positivity,
      show 3 * |r| * (|r| * |u|) = 3 * |r| ^ (2 : ℕ) * |u| by ring,
      show 3 * |r| * (r * u) = 3 * |r| * r * u by ring,
      show (|u| - |r|) ^ (2 : ℕ) * (|u| + 2 * |r|) =
        |u| ^ (3 : ℕ) + 2 * |r| ^ (3 : ℕ) - 3 * |r| ^ (2 : ℕ) * |u| by ring]
  have hr2 : |r| * r ^ (2 : ℕ) = |r| ^ (3 : ℕ) := by rw [← sq_abs r]; ring
  have hdiff : (c * u + (1 / 2 : ℝ) * h * u ^ (2 : ℕ) + (M / 6) * |u| ^ (3 : ℕ)) -
        (c * r + (1 / 2 : ℝ) * h * r ^ (2 : ℕ) + (M / 6) * |r| ^ (3 : ℕ)) =
      (1 / 2 : ℝ) * h * (u - r) ^ (2 : ℕ) +
        (M / 6) * (|u| ^ (3 : ℕ) + 2 * |r| ^ (3 : ℕ) - 3 * |r| * r * u) := by
    rw [show c = -(h * r + (M / 2) * |r| * r) by linarith]; linear_combination (M / 2) * hr2
  linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) * h * (u - r) ^ (2 : ℕ) by positivity,
    mul_nonneg (show (0 : ℝ) ≤ M / 6 by positivity) hcub]

private def cwMu : Measure Bool :=
  (2 : ENNReal)⁻¹ • Measure.dirac false + (2 : ENNReal)⁻¹ • Measure.dirac true

private lemma isProbabilityMeasure_cwMu : IsProbabilityMeasure cwMu := by
  refine ⟨?_⟩
  simp only [cwMu, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply' _ .univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]

private lemma integral_cwMu {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (φ : Bool → E) : ∫ b, φ b ∂cwMu = (1 / 2 : ℝ) • φ false + (1 / 2 : ℝ) • φ true := by
  have : IsProbabilityMeasure cwMu := isProbabilityMeasure_cwMu
  rw [cwMu, integral_add_measure (Integrable.smul_measure Integrable.of_finite (by simp))
      (Integrable.smul_measure Integrable.of_finite (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  norm_num [ENNReal.toReal_inv]

private def cwFilt : Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq n := if n = 0 then ⊥ else ⊤
  mono' m n hmn := by
    by_cases hm : m = 0
    · simp only [hm, ↓reduceIte]; exact bot_le
    · simp only [hm, show n ≠ 0 by omega, ↓reduceIte]; exact le_rfl
  le' n := by split_ifs <;> [exact bot_le; exact le_rfl]

private def cwSign (b : Bool) : ℝ := if b then 1 else -1

private def cwGradNoise : ℕ → Bool → ℝ
  | 0, b => cwSign b | 1, b => cwSign b | _ + 2, _ => 0

private def cwHessNoise : ℕ → Bool → ℝ
  | 0, b => (1 / 2 : ℝ) * cwSign b | 1, b => (1 / 2 : ℝ) * cwSign b | _ + 2, _ => 0

private def cwQuad (z : EuclideanSpace ℝ (Fin 1)) : ℝ := ‖z‖ ^ (2 : ℕ) / 2

private lemma convexOn_cwQuad : ConvexOn ℝ Set.univ cwQuad := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [cwQuad, EuclideanSpace.norm_sq_eq, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, Real.norm_eq_abs, sq_abs, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have h1 : a * ((u 0) ^ (2 : ℕ) / 2) + b * ((v 0) ^ (2 : ℕ) / 2) -
      (a * u 0 + b * v 0) ^ (2 : ℕ) / 2 = a * b * (u 0 - v 0) ^ (2 : ℕ) / 2 := by
    linear_combination ((a * (u 0) ^ (2 : ℕ) + b * (v 0) ^ (2 : ℕ)) / 2) * hab.symm
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u 0 - v 0))]

private lemma hessianMatrix_cwQuad (z : EuclideanSpace ℝ (Fin 1)) :
    hessianMatrix cwQuad z = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  apply (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin 1) (n := Fin 1)).injective
  ext v i; rw [toEuclideanLin_hessianMatrix]
  change (TauCeti.hessianOperator cwQuad z v) i = _
  rw [show cwQuad = fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖y‖ ^ (2 : ℕ) / 2 from rfl,
    PaperLib.Optimization.hessianOperator_half_norm_sq z]; simp

private def cwGradOracle (t : ℕ) (y : EuclideanSpace ℝ (Fin 1)) (b : Bool) :
    EuclideanSpace ℝ (Fin 1) := gradient cwQuad y + cwGradNoise t b • cwUnit

private def cwHessOracle (t : ℕ) (y : EuclideanSpace ℝ (Fin 1)) (b : Bool) :
    Matrix (Fin 1) (Fin 1) ℝ :=
  hessianMatrix cwQuad y + cwHessNoise t b • (1 : Matrix (Fin 1) (Fin 1) ℝ)

private def cwState (α β M : ℝ) : ℕ → Bool → EuclideanSpace ℝ (Fin 1) × ℝ × ℝ
  | 0, b => (cwUnit, 1 + cwSign b, 1 + (1 / 2 : ℝ) * cwSign b)
  | t + 1, b =>
      let st := cwState α β M t b
      let xNext := st.1 + cwCubicStep1D M st.2.1 st.2.2 • cwUnit
      (xNext, (1 - α) * st.2.1 + α * ((transportPoint α st.1 xNext) 0 + cwGradNoise (t + 1) b),
        (1 - β) * st.2.2 + β * (1 + cwHessNoise (t + 1) b))

private lemma cwState_h_nonneg {α β M : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (t : ℕ) (b : Bool) :
    0 ≤ (cwState α β M t b).2.2 := by
  induction t with
  | zero => cases b <;> simp [cwState, cwSign] <;> norm_num
  | succ k ih =>
    have h1β : 0 ≤ 1 - β := sub_nonneg.mpr hβ1
    have hord : 0 ≤ 1 + cwHessNoise (k + 1) b := by
      cases k <;> cases b <;> simp [cwHessNoise, cwSign] <;> norm_num
    change 0 ≤ (1 - β) * (cwState α β M k b).2.2 + β * (1 + cwHessNoise (k + 1) b); nlinarith

/-- Joint intended-domain non-vacuity witness: on `ℝ^1` with convex quadratic objective
`f(z) = ‖z‖^2 / 2`, minimizer `xStar = 0`, `L = 1`, `M = 100`, `D = 2`, `T = 2`, and a fair-coin
Rademacher stochastic oracle (`σ_g = 1`, `σ_h = δ_h = 1 / 2`), all hypotheses of
`smooth_convex_convergence_rate_unconditional` hold simultaneously and yield its explicit rate. -/
theorem exists_nontrivial_convex_scnm_run :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (L M D a_g a_h σ_g σ_h δ_h : ℝ) (T : ℕ) (f : EuclideanSpace ℝ (Fin 1) → ℝ)
      (xStar : EuclideanSpace ℝ (Fin 1)) (x g : ℕ → Bool → EuclideanSpace ℝ (Fin 1))
      (H : ℕ → Bool → Matrix (Fin 1) (Fin 1) ℝ)
      (gradOracle : ℕ → EuclideanSpace ℝ (Fin 1) → Bool → EuclideanSpace ℝ (Fin 1))
      (hessOracle : ℕ → EuclideanSpace ℝ (Fin 1) → Bool → Matrix (Fin 1) (Fin 1) ℝ),
      IsProbabilityMeasure μ ∧ 0 < L ∧ 100 * L ≤ M ∧ 0 < D ∧ 1 ≤ T ∧
      0 < σ_g ∧ 0 < σ_h ∧ 0 < δ_h ∧ TauCeti.HasLipschitzHessian L f ∧
      ConvexOn ℝ Set.univ f ∧ (∀ z, f xStar ≤ f z) ∧
      (∀ t < T, ∀ ω, (H t ω).IsSymm) ∧
      (∀ t < T, ∀ ω, IsCubicStep M (g t ω) (H t ω) (x t ω) (x (t + 1) ω)) ∧
      (∀ t < T, ∀ ω, ‖x (t + 1) ω - xStar‖ ≤ D) ∧
      IsITGradMomentum (scnmAlpha a_g L M T) x g gradOracle ∧
      IsHBHessMomentum (scnmBeta a_h L M T) x H hessOracle ∧
      IsMartingaleDifference (fun k ω ↦ gradOracle (k + 1)
          (transportPoint (scnmAlpha a_g L M T) (x k ω) (x (k + 1) ω)) ω -
        gradient f (transportPoint (scnmAlpha a_g L M T) (x k ω) (x (k + 1) ω))) ℱ μ ∧
      (Finset.range (T + 1)).inf' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero T))
          (fun s ↦ (∫ ω, f (x s ω) ∂μ) - f xStar) ≤
        101 * M ^ ((1 : ℝ) / 3) * D * ((∫ ω, f (x 0 ω) ∂μ) - f xStar) ^ ((2 : ℝ) / 3) /
            (T : ℝ) ^ ((2 : ℝ) / 3) +
          2450 * (L / M) ^ ((1 : ℝ) / 4) * D * σ_g +
          168360 * L * D * (hessEffCubeVar 1 σ_h δ_h (46 * (L / M))) ^ ((2 : ℝ) / 3) / M ^ (2 : ℕ) +
          1550 * a_g ^ ((3 : ℝ) / 7) * D * σ_g / (T : ℝ) ^ ((2 : ℝ) / 7) +
          18100 * a_h ^ ((6 : ℝ) / 5) * D *
            (hessEffCubeVar 1 σ_h δ_h (a_h ^ ((6 : ℝ) / 5) / (T : ℝ) ^ ((2 : ℝ) / 5))) ^
              ((2 : ℝ) / 3) / (M * (T : ℝ) ^ ((2 : ℝ) / 5)) := by
  let : IsProbabilityMeasure cwMu := isProbabilityMeasure_cwMu
  set L : ℝ := 1; set M : ℝ := 100; set D : ℝ := 2; set T : ℕ := 2
  set α : ℝ := scnmAlpha 1 L M T; set β : ℝ := scnmBeta 1 L M T
  have hL : 0 < L := by norm_num [L]
  have hM : 0 < M := by norm_num [M]
  have hML : 100 * L ≤ M := by norm_num [L, M]
  have hD : 0 < D := by norm_num [D]
  have hT : 1 ≤ T := by omega
  have hβ0 : 0 < β := scnmBeta_pos hL hM
  have hβ1 : β ≤ 1 := scnmBeta_le_one hM hML zero_le_one le_rfl hT
  have hα_eq : α = 1 := by
    rw [show α = scnmAlpha 1 1 100 2 from rfl, scnmAlpha_def,
      show (10 : ℝ) * Real.sqrt (1 / 100) = 1 by
        rw [show (1 / 100 : ℝ) = (1 / 10) ^ (2 : ℕ) by norm_num, Real.sqrt_sq (by norm_num)]
        norm_num]
    exact max_eq_right <| by
      rw [Real.one_rpow, div_le_one (Real.rpow_pos_of_pos (by norm_num) _)]
      exact Real.one_le_rpow (by norm_num) (by norm_num)
  let x : ℕ → Bool → EuclideanSpace ℝ (Fin 1) := fun t b ↦ (cwState α β M t b).1
  let g : ℕ → Bool → EuclideanSpace ℝ (Fin 1) := fun t b ↦ (cwState α β M t b).2.1 • cwUnit
  let H : ℕ → Bool → Matrix (Fin 1) (Fin 1) ℝ :=
    fun t b ↦ (cwState α β M t b).2.2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have hf : TauCeti.HasLipschitzHessian L cwQuad :=
    PaperLib.Optimization.hasLipschitzHessian_half_norm_sq.mono (by norm_num [L])
  have hxStar : ∀ z, cwQuad 0 ≤ cwQuad z := fun z ↦ by
    simp only [cwQuad, norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div]; positivity
  have hg : IsITGradMomentum α x g cwGradOracle := by
    rw [isITGradMomentum_iff]; refine ⟨fun b ↦ ?_, fun t b ↦ ?_⟩
    · simp only [g, x, cwGradOracle, cwState, cwGradNoise,
        show gradient cwQuad cwUnit = cwUnit from
          PaperLib.Optimization.gradient_half_norm_sq cwUnit,
        add_smul, one_smul]
    · set y := transportPoint α (x t b) (x (t + 1) b)
      have hgrad_y : gradient cwQuad y = (y 0) • cwUnit :=
        (PaperLib.Optimization.gradient_half_norm_sq y).trans (eq_smul_cwUnit y)
      change ((1 - α) * (cwState α β M t b).2.1 + α * (y 0 + cwGradNoise (t + 1) b)) • cwUnit =
        (1 - α) • ((cwState α β M t b).2.1 • cwUnit) +
          α • (gradient cwQuad y + cwGradNoise (t + 1) b • cwUnit)
      rw [hgrad_y, ← add_smul, smul_smul, smul_smul, ← add_smul]
  have hH : IsHBHessMomentum β x H cwHessOracle := by
    rw [isHBHessMomentum_iff]; refine ⟨fun b ↦ ?_, fun t b ↦ ?_⟩
    · simp only [H, x, cwHessOracle, cwState, cwHessNoise, hessianMatrix_cwQuad, add_smul, one_smul]
    · change ((1 - β) * (cwState α β M t b).2.2 + β * (1 + cwHessNoise (t + 1) b)) •
          (1 : Matrix (Fin 1) (Fin 1) ℝ) =
        (1 - β) • ((cwState α β M t b).2.2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) +
          β • (hessianMatrix cwQuad (x (t + 1) b) +
            cwHessNoise (t + 1) b • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      rw [hessianMatrix_cwQuad, show (1 : Matrix (Fin 1) (Fin 1) ℝ) +
          cwHessNoise (t + 1) b • (1 : Matrix (Fin 1) (Fin 1) ℝ) =
          (1 + cwHessNoise (t + 1) b) • (1 : Matrix (Fin 1) (Fin 1) ℝ) by
        rw [add_smul, one_smul], smul_smul, smul_smul, ← add_smul]
  have hH_symm : ∀ t < T, ∀ ω, (H t ω).IsSymm := fun _ _ _ ↦ Matrix.isSymm_one.smul _
  have hstep : ∀ t < T, ∀ ω, IsCubicStep M (g t ω) (H t ω) (x t ω) (x (t + 1) ω) :=
    fun t _ b ↦ isCubicStep_fin1_cw hM (cwState_h_nonneg hβ0 hβ1 t b) (x t b)
  have hx1_le : ∀ b, ‖x 1 b‖ ≤ 3 / 2 := fun b ↦ by
    have hc0 : |(cwState α β M 0 b).2.1| ≤ 10 := by cases b <;> simp [cwState, cwSign]; norm_num
    have hr0 := abs_cwCubicStep1D_le_half (cwState_h_nonneg (α := α) (M := M) hβ0 hβ1 0 b) hc0
    have htri := norm_add_le cwUnit
      (cwCubicStep1D 100 (cwState α β M 0 b).2.1 (cwState α β M 0 b).2.2 • cwUnit)
    rw [norm_smul_cwUnit, cwUnit_norm] at htri; exact htri.trans (by linarith)
  have hbdd : ∀ t < T, ∀ ω, ‖x (t + 1) ω - 0‖ ≤ D := fun t ht b ↦ by
    rw [sub_zero]; match t with
    | 0 => linarith [hx1_le b]
    | 1 =>
      have hc1 : |(cwState α β M 1 b).2.1| ≤ 10 := by
        have hx1_0 : |(x 1 b) 0| ≤ 3 / 2 := by
          have := hx1_le b; rwa [eq_smul_cwUnit (x 1 b), norm_smul_cwUnit] at this
        have hval : (cwState α β M 1 b).2.1 = (x 1 b) 0 + cwGradNoise 1 b := by
          change (1 - α) * (cwState α β M 0 b).2.1 +
            α * ((transportPoint α (x 0 b) (x 1 b)) 0 + cwGradNoise 1 b) = _
          rw [hα_eq, transportPoint_one]; ring
        have hns : |cwGradNoise 1 b| ≤ 1 := by cases b <;> simp [cwGradNoise, cwSign]
        rw [hval]; linarith [abs_add_le ((x 1 b) 0) (cwGradNoise 1 b)]
      have hr1 := abs_cwCubicStep1D_le_half (cwState_h_nonneg (α := α) (M := M) hβ0 hβ1 1 b) hc1
      have htri := norm_add_le (x 1 b)
        (cwCubicStep1D 100 (cwState α β M 1 b).2.1 (cwState α β M 1 b).2.2 • cwUnit)
      rw [norm_smul_cwUnit] at htri; exact htri.trans (by linarith [hx1_le b])
    | _ + 2 => omega
  have hgn_eq : ∀ k b, cwGradOracle (k + 1) (transportPoint α (x k b) (x (k + 1) b)) b -
      gradient cwQuad (transportPoint α (x k b) (x (k + 1) b)) = cwGradNoise (k + 1) b • cwUnit :=
    fun _ _ ↦ by simp only [cwGradOracle, add_sub_cancel_left]
  have hHn_eq : ∀ k b, cwHessOracle (k + 1) (x (k + 1) b) b -
      hessianMatrix cwQuad (x (k + 1) b) = cwHessNoise (k + 1) b • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
    fun _ _ ↦ by simp only [cwHessOracle, add_sub_cancel_left]
  have hn0_bound : ∫ ω, ‖g 0 ω - gradient cwQuad (x 0 ω)‖ ^ ((3 : ℝ) / 2) ∂cwMu ≤
      ((1 : ℝ) * 1) ^ ((3 : ℝ) / 2) := by
    simp_rw [show ∀ b, ‖g 0 b - gradient cwQuad (x 0 b)‖ ^ ((3 : ℝ) / 2) = 1 from fun b ↦ by
      rw [show g 0 b - gradient cwQuad (x 0 b) = cwSign b • cwUnit by
          simp only [g, x, cwState,
            show gradient cwQuad cwUnit = cwUnit from
              PaperLib.Optimization.gradient_half_norm_sq cwUnit,
            add_smul, one_smul, add_sub_cancel_left], norm_smul_cwUnit]
      cases b <;> simp [cwSign]]
    rw [integral_cwMu]; norm_num
  have hn : IsMartingaleDifference
      (fun k ω ↦ cwGradOracle (k + 1) (transportPoint α (x k ω) (x (k + 1) ω)) ω -
        gradient cwQuad (transportPoint α (x k ω) (x (k + 1) ω))) cwFilt cwMu := by
    simp_rw [hgn_eq]; rw [isMartingaleDifference_iff]
    refine ⟨fun _ ↦ (@Measurable.of_discrete Bool _ ⊤ _ _ _).stronglyMeasurable,
      fun _ ↦ Integrable.of_finite, fun k ↦ ?_⟩
    cases k with
    | zero =>
      change cwMu[fun b ↦ cwGradNoise 1 b • cwUnit | ⊥] =ᵐ[cwMu] 0
      rw [condExp_bot]; exact ae_of_all _ fun _ ↦ by
        rw [integral_cwMu]; simp only [cwGradNoise, cwSign, Bool.false_eq_true, ↓reduceIte,
          Pi.zero_apply, smul_smul]; norm_num
    | succ m =>
      rw [show (fun b ↦ cwGradNoise (m + 2) b • cwUnit) = 0 by ext b; simp [cwGradNoise],
        condExp_zero]
  have hn_var : ∀ k, ∫ ω, ‖cwGradOracle (k + 1) (transportPoint α (x k ω) (x (k + 1) ω)) ω -
      gradient cwQuad (transportPoint α (x k ω) (x (k + 1) ω))‖ ^ (2 : ℕ) ∂cwMu ≤
      (1 : ℝ) ^ (2 : ℕ) := fun k ↦ by
    simp_rw [hgn_eq, norm_smul_cwUnit]; cases k with
    | zero =>
      simp_rw [show ∀ b, |cwGradNoise 1 b| ^ (2 : ℕ) = 1 from by
        rintro (_ | _) <;> simp [cwGradNoise, cwSign]]; rw [integral_cwMu]; norm_num
    | succ m => simp [cwGradNoise]
  have hN0_cube : ∫ ω, ‖H 0 ω - hessianMatrix cwQuad (x 0 ω)‖ ^ (3 : ℕ) ∂cwMu ≤
      ((1 : ℝ) * (1 / 2)) ^ (3 : ℕ) := by
    simp_rw [show ∀ b, ‖H 0 b - hessianMatrix cwQuad (x 0 b)‖ ^ (3 : ℕ) = (1 / 2 : ℝ) ^ (3 : ℕ)
      from fun b ↦ by
        rw [show H 0 b - hessianMatrix cwQuad (x 0 b) =
            ((1 / 2 : ℝ) * cwSign b) • (1 : Matrix (Fin 1) (Fin 1) ℝ) by
            simp only [H, x, cwState, hessianMatrix_cwQuad, add_smul, one_smul,
              add_sub_cancel_left], norm_smul_one_fin1_cw]
        cases b <;> simp [cwSign]]
    rw [integral_cwMu]; norm_num
  have hN_mean : ∀ k, cwMu[fun ω ↦ cwHessOracle (k + 1) (x (k + 1) ω) ω -
        hessianMatrix cwQuad (x (k + 1) ω) | cwFilt k] =ᵐ[cwMu] 0 := fun k ↦ by
    simp_rw [hHn_eq]; cases k with
    | zero =>
      change cwMu[fun b ↦ cwHessNoise 1 b • (1 : Matrix (Fin 1) (Fin 1) ℝ) | ⊥] =ᵐ[cwMu] 0
      rw [condExp_bot]; exact ae_of_all _ fun _ ↦ by
        rw [integral_cwMu]; simp only [cwHessNoise, cwSign, Bool.false_eq_true, ↓reduceIte,
          Pi.zero_apply, smul_smul]; norm_num
    | succ m =>
      rw [show (fun b ↦ cwHessNoise (m + 2) b • (1 : Matrix (Fin 1) (Fin 1) ℝ)) = 0 by
        ext b; simp [cwHessNoise], condExp_zero]
  have hN_var : ∀ k, ∀ᵐ ω ∂cwMu, cwMu[fun ω' ↦ (cwHessOracle (k + 1) (x (k + 1) ω') ω' -
        hessianMatrix cwQuad (x (k + 1) ω')) ^ (2 : ℕ) | cwFilt k] ω ≤
        (1 / 2 : ℝ) ^ (2 : ℕ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := fun k ↦ by
    simp_rw [hHn_eq]; cases k with
    | zero =>
      rw [show (fun b ↦ (cwHessNoise 1 b • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ^ (2 : ℕ)) =
          fun _ ↦ (1 / 2 : ℝ) ^ (2 : ℕ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) by
          ext b i j; cases b <;> simp [cwHessNoise, cwSign, smul_pow],
        condExp_const (cwFilt.le 0)]; exact ae_of_all _ fun _ ↦ le_rfl
    | succ m =>
      rw [show (fun b ↦ (cwHessNoise (m + 2) b • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ^ (2 : ℕ)) = 0 by
          ext b i j; simp [cwHessNoise], condExp_zero]
      exact ae_of_all _ fun _ ↦ by
        rw [Pi.zero_apply, Matrix.le_iff, sub_zero]
        exact Matrix.PosSemidef.smul Matrix.PosSemidef.one (by norm_num)
  have hN_bdd : ∀ k, ∀ᵐ ω ∂cwMu,
      ‖cwHessOracle (k + 1) (x (k + 1) ω) ω - hessianMatrix cwQuad (x (k + 1) ω)‖ ≤ 1 / 2 :=
    fun k ↦ by
      simp_rw [hHn_eq, norm_smul_one_fin1_cw]
      exact ae_of_all _ fun b ↦ by cases k <;> cases b <;> simp [cwHessNoise, cwSign]
  have hrate := smooth_convex_convergence_rate_unconditional (a_g := 1) (a_h := 1)
    (σ_g := 1) (σ_h := 1 / 2) (δ_h := 1 / 2) hL hML hD hT zero_le_one le_rfl zero_le_one le_rfl
    zero_le_one (by norm_num) (by norm_num) hf convexOn_cwQuad hxStar hH_symm hstep hbdd hg hH
    (fun _ ↦ (@Measurable.of_discrete Bool _ ⊤ _ _ _).aestronglyMeasurable)
    (@Measurable.of_discrete Bool _ ⊤ _ _ _).aestronglyMeasurable
    (@Measurable.of_discrete Bool _ ⊤ _ _ _).aestronglyMeasurable
    (fun _ _ ↦ Integrable.of_finite) (fun _ _ ↦ Integrable.of_finite)
    Integrable.of_finite hn0_bound Integrable.of_finite hN0_cube (fun _ ↦ Integrable.of_finite)
    hn (fun _ ↦ MemLp.of_discrete) hn_var
    (fun _ ↦ (@Measurable.of_discrete Bool _ ⊤ _ _ _).stronglyMeasurable)
    (fun k ↦ ae_of_all _ fun b ↦ by rw [hHn_eq]; exact Matrix.isSymm_one.smul _)
    hN_mean hN_var hN_bdd
  exact ⟨cwMu, cwFilt, L, M, D, 1, 1, 1, 1 / 2, 1 / 2, T, cwQuad, 0, x, g, H,
    cwGradOracle, cwHessOracle, isProbabilityMeasure_cwMu, hL, hML, hD, hT,
    zero_lt_one, by norm_num, by norm_num, hf, convexOn_cwQuad, hxStar,
    hH_symm, hstep, hbdd, hg, hH, hn, hrate⟩

end NonVacuityWitness

end Papers.arxiv_2410_19644

end
