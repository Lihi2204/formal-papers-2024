module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rustem Islamov, Yuan Gao, Sebastian U.
   Stich, "Towards Faster Decentralized Stochastic Optimization with Communication Compression",
   arXiv:2405.20114 (v2), https://arxiv.org/abs/2405.20114. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2405_20114.MotefLyapunov

/-!
# Non-Convex Convergence Rates, Consensus Rate, and Local Model Guarantees for `MoTEF`

Formalization in Lean with standard Lean axioms of the non-convex convergence rate of `MoTEF`
(Theorem 1 and Remark 2), initial mini-batch Lyapunov bounds, consensus error convergence rate
(Appendix B.1.1), and local model gradient convergence rate (Appendix B.1.2) from
`arXiv:2405.20114v2`.

## Main declarations

* `Papers.arxiv_2405_20114.motefRateB`, `Papers.arxiv_2405_20114.motefRateC`,
  `Papers.arxiv_2405_20114.motefRateD`, `Papers.arxiv_2405_20114.motefNonconvexConst`:
  rate constants `B, C, D` and explicit iteration-complexity constant `600000`.
* `Papers.arxiv_2405_20114.motef_cesaro_grad_and_consensus_le`,
  `Papers.arxiv_2405_20114.motef_cesaro_grad_le`,
  `Papers.arxiv_2405_20114.motef_uniform_out_eq_cesaro`: telescoped Cesàro gradient and
  consensus bounds and uniform-iterate output identity.
* `Papers.arxiv_2405_20114.motefInitDelta0`,
  `Papers.arxiv_2405_20114.motefStdLyapunov_batchInitState_le`,
  `Papers.arxiv_2405_20114.motefStdLyapunov_batchInitState_one_le`: initial heterogeneity-adjusted
  gap and sharp `B_init` initial Lyapunov bounds.
* `Papers.arxiv_2405_20114.motefOptTau`,
  `Papers.arxiv_2405_20114.motef_nonconvex_convergence_general`,
  `Papers.arxiv_2405_20114.motef_nonconvex_convergence_batchInit`: optimal stepsize scaling `τ`,
  general initial-state non-convex rate (Remark 2), and repaired `B_init` non-convex rate
  (Theorem 1).
* `Papers.arxiv_2405_20114.motef_consensus_convergence`,
  `Papers.arxiv_2405_20114.motef_local_models_grad_le`,
  `Papers.arxiv_2405_20114.motef_local_models_convergence`: consensus error convergence rate
  (Appendix B.1.1) and local model gradient convergence rate (Appendix B.1.2).

## Source correspondence

* Section 3.2 (`\label{thm:beerm-nonconvex}`, lines 350–365) and Appendix B.1 (lines 1142–1199):
  * Rate constants `B, C, D` (lines 1144–1148): `motefRateB`, `motefRateC`, `motefRateD`.
  * Telescoped Cesàro rate (lines 360, 1153): `motef_cesaro_grad_le`,
    `motef_uniform_out_eq_cesaro`.
  * Remark 2 (lines 363–365, 1181–1186): `motefOptTau`, `motef_nonconvex_convergence_general`.
  * Theorem 1 (`\label{thm:beerm-nonconvex}`, lines 350–361, 1188–1198): `motefInitDelta0`,
    `motefStdLyapunov_batchInitState_le`, `motefStdLyapunov_batchInitState_one_le`,
    `motef_nonconvex_convergence_batchInit`.
* Appendix B.1.1 (lines 1218–1236): `motef_cesaro_grad_and_consensus_le`,
  `motef_consensus_convergence`.
* Appendix B.1.2 (lines 1240–1252): `motef_local_models_grad_le`,
  `motef_local_models_convergence`.

## Formalization Notes

* Theorem 1 (`\label{thm:beerm-nonconvex}`, line 352) prints the inverted ratio
  `B_init ≥ ⌈L F^0 / σ^2⌉`, while Appendix B.1 (lines 1190–1198) writes `Ω_4^0 = 0` and
  `B_init ≥ ⌈σ^2 / (L F^0)⌉` omitting the `c_6 / (ρ n L)` factor on `Ω_4^0` and its initial
  gradient-heterogeneity term `‖∇F(x₀ 1ᵀ) - ∇f(x₀) 1ᵀ‖_F^2`. Repaired here via
  `motefInitDelta0` and `σ ^ 2 ≤ B_init * ρ * L * motefInitDelta0 ...` (see
  `README.md#formalization-notes`).
-/

public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius RealInnerProductSpace

namespace Papers.arxiv_2405_20114

/-! ### 1. Rate constants `B, C, D` and complexity constant -/

section RateConstants

/-- Rate denominator constant `B = c_η α ρ^3 / (2 L)` for non-convex `MoTEF`. -/
def motefRateB (α ρ L : ℝ) : ℝ :=
  motefConstCEta * α * ρ ^ 3 / (2 * L)

/-- Defining formula for `motefRateB`. -/
theorem motefRateB_def (α ρ L : ℝ) :
    motefRateB α ρ L = motefConstCEta * α * ρ ^ 3 / (2 * L) := by rfl

/-- Strict positivity of `motefRateB` when `0 < α, ρ, L`. -/
theorem motefRateB_pos {α ρ L : ℝ} (hα : 0 < α) (hρ : 0 < ρ) (hL : 0 < L) :
    0 < motefRateB α ρ L := by
  rw [motefRateB_def, motefConstCEta_def]; positivity

/-- Linear-speedup variance constant `C = c_λ^2 c_1 α^2 ρ^6 / (n L)` for non-convex `MoTEF`. -/
def motefRateC (α ρ : ℝ) (n : ℕ) (L : ℝ) : ℝ :=
  motefConstCLmb ^ 2 * motefConstC1 * α ^ 2 * ρ ^ 6 / ((n : ℝ) * L)

/-- Defining formula for `motefRateC`. -/
theorem motefRateC_def (α ρ : ℝ) (n : ℕ) (L : ℝ) :
    motefRateC α ρ n L = motefConstCLmb ^ 2 * motefConstC1 * α ^ 2 * ρ ^ 6 / ((n : ℝ) * L) := by
  rfl

/-- Strict positivity of `motefRateC` when `n ≠ 0` and `0 < α, ρ, L`. -/
theorem motefRateC_pos {n : ℕ} [NeZero n] {α ρ L : ℝ}
    (hα : 0 < α) (hρ : 0 < ρ) (hL : 0 < L) :
    0 < motefRateC α ρ n L := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.2 (NeZero.pos n)
  rw [motefRateC_def, motefConstCLmb_def, motefConstC1_def]; positivity

/-- Higher-order variance constant
`D = (3 c_4 ρ + c_2 α ρ^2 + 3 c_6 / c_γ) * (2 c_λ^2 α ρ^4 / L)` for non-convex `MoTEF`. -/
def motefRateD (α ρ L : ℝ) : ℝ :=
  (3 * motefConstC4 * ρ + motefConstC2 * α * ρ ^ 2 + 3 * motefConstC6 / motefConstCGam) *
    (2 * motefConstCLmb ^ 2 * α * ρ ^ 4 / L)

/-- Defining formula for `motefRateD`. -/
theorem motefRateD_def (α ρ L : ℝ) :
    motefRateD α ρ L =
      (3 * motefConstC4 * ρ + motefConstC2 * α * ρ ^ 2 + 3 * motefConstC6 / motefConstCGam) *
        (2 * motefConstCLmb ^ 2 * α * ρ ^ 4 / L) := by rfl

/-- Strict positivity of `motefRateD` when `0 < α, ρ, L`. -/
theorem motefRateD_pos {α ρ L : ℝ} (hα : 0 < α) (hρ : 0 < ρ) (hL : 0 < L) :
    0 < motefRateD α ρ L := by
  rw [motefRateD_def, motefConstC4_def, motefConstC2_def, motefConstC6_def, motefConstCGam_def,
    motefConstCLmb_def]
  positivity

/-- Explicit absolute iteration-complexity constant `600000` for non-convex `MoTEF`. -/
def motefNonconvexConst : ℝ := 600000

/-- Defining formula for `motefNonconvexConst`. -/
theorem motefNonconvexConst_def : motefNonconvexConst = 600000 := by rfl

end RateConstants

/-! ### 2. Telescoped Cesàro gradient and consensus bounds -/

section CesaroBounds

variable {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω]

private lemma telescope_two_terms {Φ g o : ℕ → ℝ} {a b v : ℝ} (T : ℕ)
    (hstep : ∀ t < T, Φ (t + 1) ≤ Φ t - a * g t - b * o t + v) :
    Φ T + a * (∑ t ∈ Finset.range T, g t) + b * (∑ t ∈ Finset.range T, o t) ≤
      Φ 0 + (T : ℝ) * v := by
  induction T with
  | zero => simp
  | succ k ih =>
    have hk := hstep k (Nat.lt_succ_self k)
    have hprev := ih fun t ht ↦ hstep t (Nat.lt_succ_of_lt ht)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_add_one]
    linarith

/-- Telescoped Cesàro bound on the average squared global gradient norm and consensus error
`Ω_3^t` over `T > 0` steps of `MoTEF`. -/
theorem motef_cesaro_grad_and_consensus_le [NeZero n] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L α ρ σ τ fStar : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ ≤ 1)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hfStar : ∀ x : EuclideanSpace ℝ (Fin d), fStar ≤ globalObj f x)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix W ρ)
    (hL : IsLocalSmooth L f gradF)
    {Ch Cg g : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {s₀ : Ω → MotefState d n}
    (hCh : IsAdaptedContractiveCompressor Ch μ (DependsOnHistory s₀ Ch Cg g) α)
    (hCg : IsAdaptedContractiveCompressor Cg μ (DependsOnPostGradHistory s₀ Ch Cg g) α)
    (hG : IsAdaptedStochasticGradOracle gradF s₀ Ch Cg g μ σ)
    (hs₀ : StateMemLp s₀ μ) (hinit : ∀ ω, avgCol (s₀ ω).V = avgCol (s₀ ω).M)
    {T : ℕ} (hT : 0 < T) :
    let γ := motefConstCGam * α * ρ
    let lmb := motefConstCLmb * α * ρ ^ 3 * τ
    let η := motefConstCEta * α * ρ ^ 3 * τ / L
    let S := motefIter γ η lmb W Ch Cg g s₀
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, expectedGradSq gradF μ S t +
      (2 * motefConstC7 * L ^ 2 / (motefConstCEta * ρ ^ 4 * τ ^ 2)) *
        ((T : ℝ)⁻¹ * (n : ℝ)⁻¹ * ∑ t ∈ Finset.range T, Omega3_err μ S t) ≤
      motefStdLyapunov f gradF L fStar ρ τ μ S 0 / (τ * motefRateB α ρ L * (T : ℝ)) +
        (motefRateC α ρ n L / motefRateB α ρ L) * τ * σ ^ 2 +
        (motefRateD α ρ L / motefRateB α ρ L) * τ ^ 2 * σ ^ 2 := by
  dsimp only
  have hα₀ := hCh.alpha_pos
  have hρ₀ := hW.rho_pos
  have hL₀ := hL.pos
  have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.2 (NeZero.pos n)
  have hT₀ : 0 < (T : ℝ) := Nat.cast_pos.2 hT
  have hB₀ : 0 < motefRateB α ρ L := motefRateB_pos hα₀ hρ₀ hL₀
  have hcEta : motefConstCEta ≠ 0 := by rw [motefConstCEta_def]; norm_num
  let γ := motefConstCGam * α * ρ
  let lmb := motefConstCLmb * α * ρ ^ 3 * τ
  let η := motefConstCEta * α * ρ ^ 3 * τ / L
  let S := motefIter γ η lmb W Ch Cg g s₀
  have hstep : ∀ t < T,
      motefStdLyapunov f gradF L fStar ρ τ μ S (t + 1) ≤
        motefStdLyapunov f gradF L fStar ρ τ μ S t -
          (τ * motefRateB α ρ L) * expectedGradSq gradF μ S t -
          (motefConstC7 * L * α / (ρ * τ * (n : ℝ))) * Omega3_err μ S t +
          (motefRateC α ρ n L * τ ^ 2 * σ ^ 2 + motefRateD α ρ L * τ ^ 3 * σ ^ 2) := by
    intro t _
    have hc := descent_motefStdLyapunov_consensus hτ₀ hτ₁ hW fStar hL hCh hCg hG hs₀ hinit t
    dsimp only at hc
    dsimp only [γ, lmb, η, S]
    rw [motefRateB_def, motefRateC_def, motefRateD_def]
    exact hc.trans_eq (by ring)
  have htel := telescope_two_terms T hstep
  have hΦT : 0 ≤ motefStdLyapunov f gradF L fStar ρ τ μ S T :=
    motefStdLyapunov_nonneg gradF hfStar hL₀.le hρ₀.le hτ₀.le μ S T
  have hsum :
      (τ * motefRateB α ρ L) * (∑ t ∈ Finset.range T, expectedGradSq gradF μ S t) +
        (motefConstC7 * L * α / (ρ * τ * (n : ℝ))) *
          (∑ t ∈ Finset.range T, Omega3_err μ S t) ≤
        motefStdLyapunov f gradF L fStar ρ τ μ S 0 +
          (T : ℝ) * (motefRateC α ρ n L * τ ^ 2 * σ ^ 2 +
            motefRateD α ρ L * τ ^ 3 * σ ^ 2) := by
    linarith only [htel, hΦT]
  have hdiv := mul_le_mul_of_nonneg_left hsum
    (inv_nonneg.2 (by positivity : 0 ≤ τ * motefRateB α ρ L * (T : ℝ)))
  have hlhs :
      (τ * motefRateB α ρ L * (T : ℝ))⁻¹ *
        ((τ * motefRateB α ρ L) * (∑ t ∈ Finset.range T, expectedGradSq gradF μ S t) +
          (motefConstC7 * L * α / (ρ * τ * (n : ℝ))) *
            (∑ t ∈ Finset.range T, Omega3_err μ S t)) =
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, expectedGradSq gradF μ S t +
        (2 * motefConstC7 * L ^ 2 / (motefConstCEta * ρ ^ 4 * τ ^ 2)) *
          ((T : ℝ)⁻¹ * (n : ℝ)⁻¹ * ∑ t ∈ Finset.range T, Omega3_err μ S t) := by
    rw [motefRateB_def]
    field_simp [hτ₀.ne', hα₀.ne', hρ₀.ne', hL₀.ne', hn₀.ne', hT₀.ne', hcEta]
  have hrhs :
      (τ * motefRateB α ρ L * (T : ℝ))⁻¹ *
        (motefStdLyapunov f gradF L fStar ρ τ μ S 0 +
          (T : ℝ) * (motefRateC α ρ n L * τ ^ 2 * σ ^ 2 +
            motefRateD α ρ L * τ ^ 3 * σ ^ 2)) =
      motefStdLyapunov f gradF L fStar ρ τ μ S 0 / (τ * motefRateB α ρ L * (T : ℝ)) +
        (motefRateC α ρ n L / motefRateB α ρ L) * τ * σ ^ 2 +
        (motefRateD α ρ L / motefRateB α ρ L) * τ ^ 2 * σ ^ 2 := by
    field_simp [hτ₀.ne', hB₀.ne', hT₀.ne']
    ring
  dsimp only [γ, lmb, η, S] at hlhs hrhs hdiv ⊢
  linarith only [hdiv, hlhs, hrhs]

/-- Telescoped Cesàro bound on the average squared global gradient norm over `T > 0` steps of
`MoTEF`. -/
theorem motef_cesaro_grad_le [NeZero n] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L α ρ σ τ fStar : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ ≤ 1)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hfStar : ∀ x : EuclideanSpace ℝ (Fin d), fStar ≤ globalObj f x)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix W ρ)
    (hL : IsLocalSmooth L f gradF)
    {Ch Cg g : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {s₀ : Ω → MotefState d n}
    (hCh : IsAdaptedContractiveCompressor Ch μ (DependsOnHistory s₀ Ch Cg g) α)
    (hCg : IsAdaptedContractiveCompressor Cg μ (DependsOnPostGradHistory s₀ Ch Cg g) α)
    (hG : IsAdaptedStochasticGradOracle gradF s₀ Ch Cg g μ σ)
    (hs₀ : StateMemLp s₀ μ) (hinit : ∀ ω, avgCol (s₀ ω).V = avgCol (s₀ ω).M)
    {T : ℕ} (hT : 0 < T) :
    let γ := motefConstCGam * α * ρ
    let lmb := motefConstCLmb * α * ρ ^ 3 * τ
    let η := motefConstCEta * α * ρ ^ 3 * τ / L
    let S := motefIter γ η lmb W Ch Cg g s₀
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, expectedGradSq gradF μ S t ≤
      motefStdLyapunov f gradF L fStar ρ τ μ S 0 / (τ * motefRateB α ρ L * (T : ℝ)) +
        (motefRateC α ρ n L / motefRateB α ρ L) * τ * σ ^ 2 +
        (motefRateD α ρ L / motefRateB α ρ L) * τ ^ 2 * σ ^ 2 := by
  dsimp only
  have hjoint :=
    motef_cesaro_grad_and_consensus_le hτ₀ hτ₁ hfStar hW hL hCh hCg hG hs₀ hinit hT
  dsimp only at hjoint
  have hρ₀ := hW.rho_pos
  have hL₀ := hL.pos
  have hsum_nn : 0 ≤ ∑ t ∈ Finset.range T,
      Omega3_err μ (motefIter (motefConstCGam * α * ρ)
        (motefConstCEta * α * ρ ^ 3 * τ / L) (motefConstCLmb * α * ρ ^ 3 * τ) W Ch Cg g s₀) t :=
    Finset.sum_nonneg fun t _ ↦ Omega3_err_nonneg μ _ t
  have hcons_nn :
      0 ≤ (2 * motefConstC7 * L ^ 2 / (motefConstCEta * ρ ^ 4 * τ ^ 2)) *
        ((T : ℝ)⁻¹ * (n : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
          Omega3_err μ (motefIter (motefConstCGam * α * ρ)
            (motefConstCEta * α * ρ ^ 3 * τ / L)
            (motefConstCLmb * α * ρ ^ 3 * τ) W Ch Cg g s₀) t) :=
    mul_nonneg (by rw [motefConstC7_def, motefConstCEta_def]; positivity)
      (mul_nonneg (by positivity) hsum_nn)
  linarith only [hjoint, hcons_nn]

/-- Expected squared global gradient norm at a uniformly sampled iterate `t : Fin T` equals the
Cesàro average over `Finset.range T`. -/
theorem motef_uniform_out_eq_cesaro
    (gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μ : Measure Ω) (S : ℕ → Ω → MotefState d n) (T : ℕ) :
    (T : ℝ)⁻¹ * ∑ t : Fin T, (∫ ω, ‖globalGrad gradF (avgCol (S t ω).X)‖ ^ 2 ∂μ) =
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, expectedGradSq gradF μ S t := by
  simp_rw [← expectedGradSq_def, Fin.sum_univ_eq_sum_range]

end CesaroBounds

/-! ### 3. Initial Lyapunov monotonicity and `batchInitState` bounds -/

section InitialLyapunovBounds

variable {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω]

private lemma motefStdLyapunov_congr_at
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (L fStar ρ τ : ℝ) (μ : Measure Ω)
    {S₁ S₂ : ℕ → Ω → MotefState d n} {t : ℕ} (h : ∀ ω, S₁ t ω = S₂ t ω) :
    motefStdLyapunov f gradF L fStar ρ τ μ S₁ t =
      motefStdLyapunov f gradF L fStar ρ τ μ S₂ t := by
  simp_rw [motefStdLyapunov_def, motefLyapunov_def, F_err_def, hatG_err_def, tildeG_err_def,
    Omega1_err_def, Omega2_err_def, Omega3_err_def, Omega4_err_def, h]

/-- At `t = 0`, `motefStdLyapunov` along `motefIter` depends only on the initial state `s₀`. -/
theorem motefStdLyapunov_zero_eq
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (L fStar ρ τ γ η lmb : ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (Ch Cg g : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (s₀ : Ω → MotefState d n) (μ : Measure Ω) :
    motefStdLyapunov f gradF L fStar ρ τ μ (motefIter γ η lmb W Ch Cg g s₀) 0 =
      motefStdLyapunov f gradF L fStar ρ τ μ (fun _ ↦ s₀) 0 :=
  motefStdLyapunov_congr_at f gradF L fStar ρ τ μ (motefIter_zero γ η lmb W Ch Cg g s₀)

/-- When `H^0 = X^0` and `X^0` is at consensus (`X^0 = x̄^0 1ᵀ`), `motefStdLyapunov` at `t = 0`
is monotone in `τ ≤ 1` and hence bounded above by its value at `τ = 1`. -/
theorem motefStdLyapunov_zero_le_at_one
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {L fStar ρ τ : ℝ} (hL : 0 ≤ L) (hρ : 0 ≤ ρ) (hτ : τ ≤ 1)
    (μ : Measure Ω) {s₀ : Ω → MotefState d n}
    (hH0 : ∀ ω, (s₀ ω).H = (s₀ ω).X)
    (hX0 : ∀ ω, (s₀ ω).X = replicateCol (avgCol (s₀ ω).X)) :
    motefStdLyapunov f gradF L fStar ρ τ μ (fun _ ↦ s₀) 0 ≤
      motefStdLyapunov f gradF L fStar ρ 1 μ (fun _ ↦ s₀) 0 := by
  have hO1 : Omega1_err μ (fun _ ↦ s₀) 0 = 0 := by
    have hsub (ω : Ω) : (s₀ ω).H - (s₀ ω).X = 0 := sub_eq_zero.2 (hH0 ω)
    simp [Omega1_err_def, hsub]
  have hO3 : Omega3_err μ (fun _ ↦ s₀) 0 = 0 := by
    have hsub (ω : Ω) : (s₀ ω).X - replicateCol (avgCol (s₀ ω).X) = 0 :=
      sub_eq_zero.2 (hX0 ω)
    simp [Omega3_err_def, hsub]
  have htG :
      (motefConstC2 * τ / ((n : ℝ) * L)) * tildeG_err gradF μ (fun _ ↦ s₀) 0 ≤
        (motefConstC2 * 1 / ((n : ℝ) * L)) * tildeG_err gradF μ (fun _ ↦ s₀) 0 := by
    refine mul_le_mul_of_nonneg_right ?_ (tildeG_err_nonneg gradF μ _ 0)
    refine div_le_div_of_nonneg_right ?_ (mul_nonneg (Nat.cast_nonneg n) hL)
    exact mul_le_mul_of_nonneg_left hτ (by rw [motefConstC2_def]; positivity)
  have hO2 :
      (motefConstC4 * τ / (ρ * (n : ℝ) * L)) * Omega2_err μ (fun _ ↦ s₀) 0 ≤
        (motefConstC4 * 1 / (ρ * (n : ℝ) * L)) * Omega2_err μ (fun _ ↦ s₀) 0 := by
    refine mul_le_mul_of_nonneg_right ?_ (Omega2_err_nonneg μ _ 0)
    refine div_le_div_of_nonneg_right ?_ (mul_nonneg (mul_nonneg hρ (Nat.cast_nonneg n)) hL)
    exact mul_le_mul_of_nonneg_left hτ (by rw [motefConstC4_def]; positivity)
  have hO4 :
      (motefConstC6 * τ / (ρ * (n : ℝ) * L)) * Omega4_err μ (fun _ ↦ s₀) 0 ≤
        (motefConstC6 * 1 / (ρ * (n : ℝ) * L)) * Omega4_err μ (fun _ ↦ s₀) 0 := by
    refine mul_le_mul_of_nonneg_right ?_ (Omega4_err_nonneg μ _ 0)
    refine div_le_div_of_nonneg_right ?_ (mul_nonneg (mul_nonneg hρ (Nat.cast_nonneg n)) hL)
    exact mul_le_mul_of_nonneg_left hτ (by rw [motefConstC6_def]; positivity)
  rw [motefStdLyapunov_def, motefLyapunov_def, motefStdLyapunov_def, motefLyapunov_def,
    hO1, hO3, mul_zero, mul_zero, mul_zero, mul_zero]
  linarith only [htG, hO2, hO4]

omit [MeasurableSpace Ω] in
/-- Initial heterogeneity-adjusted suboptimality gap
`Δ_0 = (f(x₀) - f^⋆) + (c_6 / (ρ n L)) ‖∇F(x₀ 1ᵀ) - ∇f(x₀) 1ᵀ‖_F^2`. -/
def motefInitDelta0 (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (L fStar ρ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (globalObj f x₀ - fStar) +
    (motefConstC6 / (ρ * (n : ℝ) * L)) *
      ‖gradMatrix gradF (replicateCol x₀) - replicateCol (globalGrad gradF x₀)‖ ^ 2

omit [MeasurableSpace Ω] in
/-- Defining formula for `motefInitDelta0`. -/
theorem motefInitDelta0_def (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (L fStar ρ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    motefInitDelta0 f gradF L fStar ρ x₀ =
      (globalObj f x₀ - fStar) +
        (motefConstC6 / (ρ * (n : ℝ) * L)) *
          ‖gradMatrix gradF (replicateCol x₀) - replicateCol (globalGrad gradF x₀)‖ ^ 2 := by
  rfl

omit [MeasurableSpace Ω] in
/-- In the homogeneous-gradient case `∀ i, gradF i x₀ = globalGrad gradF x₀`,
`motefInitDelta0` reduces to `globalObj f x₀ - fStar`. -/
theorem motefInitDelta0_eq_sub_of_grad_eq (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (L fStar ρ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (hgrad : ∀ i : Fin n, gradF i x₀ = globalGrad gradF x₀) :
    motefInitDelta0 f gradF L fStar ρ x₀ = globalObj f x₀ - fStar := by
  have hmat : gradMatrix gradF (replicateCol x₀) = replicateCol (globalGrad gradF x₀) := by
    ext j i
    simp [gradMatrix_def, replicateCol_def, hgrad i]
  simp [motefInitDelta0_def, hmat]

/-- Sharp initial Lyapunov bound for `batchInitState B_init g_init x₀` with `0 ≤ τ ≤ 1`. -/
theorem motefStdLyapunov_batchInitState_le {B_init : ℕ} [NeZero B_init] [NeZero n]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g_init : Fin B_init → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L fStar ρ τ σ : ℝ} (hL : 0 ≤ L) (hρ : 0 ≤ ρ) (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (hInit : IsInitBatchGradOracle B_init gradF g_init μ σ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    let s₀ := batchInitState B_init g_init x₀
    motefStdLyapunov f gradF L fStar ρ τ μ (fun _ ↦ s₀) 0 ≤
      motefInitDelta0 f gradF L fStar ρ x₀ +
        (motefConstC1 / (n : ℝ) + motefConstC2 * τ + motefConstC6 * τ / ρ) *
          (σ ^ 2 / (L * (B_init : ℝ))) := by
  dsimp only
  let s₀ := batchInitState B_init g_init x₀
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have h0 : ∀ ω, (fun _ : ℕ ↦ s₀) 0 ω = batchInitState B_init g_init x₀ ω := fun _ ↦ rfl
  have hF : F_err f fStar μ (fun _ ↦ s₀) 0 = globalObj f x₀ - fStar := by
    rw [F_err_def]
    simp only [s₀, batchInitState_X, avgCol_replicateCol, integral_const, probReal_univ, one_smul]
  have hO1 := Omega1_err_batchInitState_zero B_init g_init x₀ μ (S := fun _ ↦ s₀) h0
  have hO2 := Omega2_err_batchInitState_zero B_init g_init x₀ μ (S := fun _ ↦ s₀) h0
  have hO3 := Omega3_err_batchInitState_zero B_init g_init x₀ μ (S := fun _ ↦ s₀) h0
  have hw1 : 0 ≤ motefConstC1 / ((n : ℝ) ^ 2 * L) :=
    div_nonneg (by rw [motefConstC1_def]; positivity) (mul_nonneg (sq_nonneg (n : ℝ)) hL)
  have hw2 : 0 ≤ motefConstC2 * τ / ((n : ℝ) * L) :=
    div_nonneg (mul_nonneg (by rw [motefConstC2_def]; positivity) hτ₀)
      (mul_nonneg (Nat.cast_nonneg n) hL)
  have hw6 : 0 ≤ motefConstC6 * τ / (ρ * (n : ℝ) * L) :=
    div_nonneg (mul_nonneg (by rw [motefConstC6_def]; positivity) hτ₀)
      (mul_nonneg (mul_nonneg hρ (Nat.cast_nonneg n)) hL)
  have hhG := mul_le_mul_of_nonneg_left
    (hatG_err_batchInitState_le hInit x₀ (S := fun _ ↦ s₀) h0) hw1
  have htG := mul_le_mul_of_nonneg_left
    (tildeG_err_batchInitState_le hInit x₀ (S := fun _ ↦ s₀) h0) hw2
  have hO4 := mul_le_mul_of_nonneg_left
    (Omega4_err_batchInitState_le hInit x₀ (S := fun _ ↦ s₀) h0) hw6
  have hhet_le :
      (motefConstC6 * τ / (ρ * (n : ℝ) * L)) *
          ‖gradMatrix gradF (replicateCol x₀) - replicateCol (globalGrad gradF x₀)‖ ^ 2 ≤
        (motefConstC6 / (ρ * (n : ℝ) * L)) *
          ‖gradMatrix gradF (replicateCol x₀) - replicateCol (globalGrad gradF x₀)‖ ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    refine div_le_div_of_nonneg_right ?_ (mul_nonneg (mul_nonneg hρ (Nat.cast_nonneg n)) hL)
    linarith [mul_le_mul_of_nonneg_left hτ₁ (by rw [motefConstC6_def]; positivity :
      0 ≤ motefConstC6)]
  have halg1 :
      (motefConstC1 / ((n : ℝ) ^ 2 * L)) * ((n : ℝ) * σ ^ 2 / (B_init : ℝ)) =
        (motefConstC1 / (n : ℝ)) * (σ ^ 2 / (L * (B_init : ℝ))) := by
    rw [sq (n : ℝ)]
    simp only [div_eq_mul_inv, mul_inv]
    calc motefConstC1 * ((n : ℝ)⁻¹ * (n : ℝ)⁻¹ * L⁻¹) * ((n : ℝ) * σ ^ 2 * (B_init : ℝ)⁻¹)
        = motefConstC1 * (n : ℝ)⁻¹ * ((n : ℝ)⁻¹ * (n : ℝ)) *
            (σ ^ 2 * (L⁻¹ * (B_init : ℝ)⁻¹)) := by ring
      _ = (motefConstC1 * (n : ℝ)⁻¹) * (σ ^ 2 * (L⁻¹ * (B_init : ℝ)⁻¹)) := by
          rw [inv_mul_cancel₀ hn, mul_one]
  have halg2 :
      (motefConstC2 * τ / ((n : ℝ) * L)) * ((n : ℝ) * σ ^ 2 / (B_init : ℝ)) =
        (motefConstC2 * τ) * (σ ^ 2 / (L * (B_init : ℝ))) := by
    simp only [div_eq_mul_inv, mul_inv]
    calc motefConstC2 * τ * ((n : ℝ)⁻¹ * L⁻¹) * ((n : ℝ) * σ ^ 2 * (B_init : ℝ)⁻¹)
        = (motefConstC2 * τ) * ((n : ℝ)⁻¹ * (n : ℝ)) *
            (σ ^ 2 * (L⁻¹ * (B_init : ℝ)⁻¹)) := by ring
      _ = (motefConstC2 * τ) * (σ ^ 2 * (L⁻¹ * (B_init : ℝ)⁻¹)) := by
          rw [inv_mul_cancel₀ hn, mul_one]
  have halg6 :
      (motefConstC6 * τ / (ρ * (n : ℝ) * L)) * ((n : ℝ) * σ ^ 2 / (B_init : ℝ)) =
        (motefConstC6 * τ / ρ) * (σ ^ 2 / (L * (B_init : ℝ))) := by
    simp only [div_eq_mul_inv, mul_inv]
    calc motefConstC6 * τ * (ρ⁻¹ * (n : ℝ)⁻¹ * L⁻¹) * ((n : ℝ) * σ ^ 2 * (B_init : ℝ)⁻¹)
        = (motefConstC6 * τ * ρ⁻¹) * ((n : ℝ)⁻¹ * (n : ℝ)) *
            (σ ^ 2 * (L⁻¹ * (B_init : ℝ)⁻¹)) := by ring
      _ = (motefConstC6 * τ * ρ⁻¹) * (σ ^ 2 * (L⁻¹ * (B_init : ℝ)⁻¹)) := by
          rw [inv_mul_cancel₀ hn, mul_one]
  rw [motefStdLyapunov_def, motefLyapunov_def, motefInitDelta0_def, hF, hO1, hO2, hO3,
    mul_zero, mul_zero, mul_zero]
  dsimp only [s₀] at hhG htG hO4 ⊢
  linarith [hhG, htG, hO4, hhet_le, halg1, halg2, halg6]

/-- Under the repaired initial batch size condition
`σ ^ 2 ≤ B_init * ρ * L * motefInitDelta0 f gradF L fStar ρ x₀`, the initial Lyapunov functional
at `τ = 1` satisfies `Φ^0 ≤ 3 * motefInitDelta0 f gradF L fStar ρ x₀`. -/
theorem motefStdLyapunov_batchInitState_one_le {B_init : ℕ} [NeZero B_init] [NeZero n]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g_init : Fin B_init → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L fStar ρ σ : ℝ} (hL : 0 < L) (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hInit : IsInitBatchGradOracle B_init gradF g_init μ σ)
    (x₀ : EuclideanSpace ℝ (Fin d))
    (hB_init : σ ^ 2 ≤ (B_init : ℝ) * ρ * L * motefInitDelta0 f gradF L fStar ρ x₀) :
    motefStdLyapunov f gradF L fStar ρ 1 μ (fun _ ↦ batchInitState B_init g_init x₀) 0 ≤
      3 * motefInitDelta0 f gradF L fStar ρ x₀ := by
  have hB_pos : 0 < (B_init : ℝ) := Nat.cast_pos.2 (NeZero.pos B_init)
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.2 (NeZero.pos n)
  set Δ₀ := motefInitDelta0 f gradF L fStar ρ x₀
  have hΔ₀_nn : 0 ≤ Δ₀ :=
    nonneg_of_mul_nonneg_right ((sq_nonneg σ).trans hB_init) (by positivity)
  have hbase := motefStdLyapunov_batchInitState_le (fStar := fStar) f hL.le hρ₀.le zero_le_one
    le_rfl hInit x₀
  dsimp only at hbase
  have hdiv : σ ^ 2 / (L * (B_init : ℝ)) ≤ ρ * Δ₀ :=
    (div_le_iff₀ (mul_pos hL hB_pos)).2 (by linarith only [hB_init])
  have hc1_le : motefConstC1 / (n : ℝ) ≤ motefConstC1 :=
    div_le_self (by rw [motefConstC1_def]; positivity) hn_one
  have hcoeff_nn : 0 ≤ motefConstC1 / (n : ℝ) + motefConstC2 * 1 + motefConstC6 * 1 / ρ := by
    rw [motefConstC1_def, motefConstC2_def, motefConstC6_def]; positivity
  have hmul1 := mul_le_mul_of_nonneg_left hdiv hcoeff_nn
  have hmul2 :
      (motefConstC1 / (n : ℝ) + motefConstC2 * 1 + motefConstC6 * 1 / ρ) * (ρ * Δ₀) ≤
        2 * Δ₀ := by
    have hcoeff2 :
        (motefConstC1 / (n : ℝ) + motefConstC2 * 1 + motefConstC6 * 1 / ρ) * ρ ≤ 2 := by
      have heq :
          (motefConstC1 / (n : ℝ) + motefConstC2 * 1 + motefConstC6 * 1 / ρ) * ρ =
            (motefConstC1 / (n : ℝ) + motefConstC2) * ρ + motefConstC6 := by
        field_simp [hρ₀.ne']
      rw [heq]
      have h12 : (motefConstC1 / (n : ℝ) + motefConstC2) * ρ ≤
          (motefConstC1 + motefConstC2) * 1 := by
        refine mul_le_mul (by linarith only [hc1_le]) hρ₁ hρ₀.le ?_
        rw [motefConstC1_def, motefConstC2_def]; positivity
      rw [motefConstC1_def, motefConstC2_def] at h12
      rw [motefConstC1_def, motefConstC2_def, motefConstC6_def]
      linarith only [h12]
    linarith [mul_le_mul_of_nonneg_right hcoeff2 hΔ₀_nn,
      show (motefConstC1 / (n : ℝ) + motefConstC2 * 1 + motefConstC6 * 1 / ρ) * ρ * Δ₀ =
        (motefConstC1 / (n : ℝ) + motefConstC2 * 1 + motefConstC6 * 1 / ρ) * (ρ * Δ₀) by ring]
  linarith only [hbase, hmul1, hmul2]

end InitialLyapunovBounds

/-! ### 4. Optimal `τ`, general non-convex rate (Remark 2), and `B_init` rate (Theorem 1) -/

section NonconvexRates

variable {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Optimal stepsize scaling factor `τ ∈ (0, 1]` balancing the deterministic and stochastic error
terms of `MoTEF` at target accuracy `ε`. -/
def motefOptTau (α ρ : ℝ) (n : ℕ) (L σ ε : ℝ) : ℝ :=
  if σ = 0 then 1
  else
    min 1
      (min (motefRateB α ρ L * ε ^ 2 / (3 * motefRateC α ρ n L * σ ^ 2))
        (Real.sqrt (motefRateB α ρ L * ε ^ 2 / (3 * motefRateD α ρ L * σ ^ 2))))

/-- Defining formula for `motefOptTau`. -/
theorem motefOptTau_def (α ρ : ℝ) (n : ℕ) (L σ ε : ℝ) :
    motefOptTau α ρ n L σ ε =
      if σ = 0 then 1
      else
        min 1
          (min (motefRateB α ρ L * ε ^ 2 / (3 * motefRateC α ρ n L * σ ^ 2))
            (Real.sqrt (motefRateB α ρ L * ε ^ 2 / (3 * motefRateD α ρ L * σ ^ 2)))) := by
  rfl

/-- Strict positivity of `motefOptTau` when `n ≠ 0` and `0 < α, ρ, L, ε`. -/
theorem motefOptTau_pos [NeZero n] {α ρ L ε : ℝ}
    (hα : 0 < α) (hρ : 0 < ρ) (hL : 0 < L) (σ : ℝ) (hε : 0 < ε) :
    0 < motefOptTau α ρ n L σ ε := by
  rw [motefOptTau_def]
  split_ifs with hσ
  · exact zero_lt_one
  · have hσ2 : 0 < σ ^ 2 := sq_pos_iff.2 hσ
    have hB : 0 < motefRateB α ρ L := motefRateB_pos hα hρ hL
    have hC : 0 < motefRateC α ρ n L := motefRateC_pos hα hρ hL
    have hD : 0 < motefRateD α ρ L := motefRateD_pos hα hρ hL
    refine lt_min zero_lt_one (lt_min ?_ (Real.sqrt_pos_of_pos ?_)) <;> positivity

/-- `motefOptTau` never exceeds `1`. -/
theorem motefOptTau_le_one (α ρ : ℝ) (n : ℕ) (L σ ε : ℝ) :
    motefOptTau α ρ n L σ ε ≤ 1 := by
  rw [motefOptTau_def]
  split_ifs
  · exact le_rfl
  · exact min_le_left 1 _

private lemma motefOptTau_noise_bounds [NeZero n] {α ρ L σ ε : ℝ}
    (hα₀ : 0 < α) (hρ₀ : 0 < ρ) (hL₀ : 0 < L) (hε : 0 < ε) :
    let τ := motefOptTau α ρ n L σ ε
    (motefRateC α ρ n L / motefRateB α ρ L) * τ * σ ^ 2 ≤ ε ^ 2 / 3 ∧
      (motefRateD α ρ L / motefRateB α ρ L) * τ ^ 2 * σ ^ 2 ≤ ε ^ 2 / 3 := by
  dsimp only
  have hB : 0 < motefRateB α ρ L := motefRateB_pos hα₀ hρ₀ hL₀
  have hC : 0 < motefRateC α ρ n L := motefRateC_pos hα₀ hρ₀ hL₀
  have hD : 0 < motefRateD α ρ L := motefRateD_pos hα₀ hρ₀ hL₀
  rw [motefOptTau_def]
  split_ifs with hσ
  · subst hσ; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    exact ⟨by positivity, by positivity⟩
  · have hσ2 : 0 < σ ^ 2 := sq_pos_iff.2 hσ
    set τ := min (1 : ℝ)
      (min (motefRateB α ρ L * ε ^ 2 / (3 * motefRateC α ρ n L * σ ^ 2))
        (Real.sqrt (motefRateB α ρ L * ε ^ 2 / (3 * motefRateD α ρ L * σ ^ 2))))
    have hτ₀ : 0 < τ := by
      dsimp [τ]; refine lt_min zero_lt_one (lt_min ?_ (Real.sqrt_pos_of_pos ?_)) <;> positivity
    have hτ₁ : τ ≤ motefRateB α ρ L * ε ^ 2 / (3 * motefRateC α ρ n L * σ ^ 2) :=
      (min_le_right 1 _).trans (min_le_left _ _)
    have hτ₂ : τ ≤ Real.sqrt (motefRateB α ρ L * ε ^ 2 / (3 * motefRateD α ρ L * σ ^ 2)) :=
      (min_le_right 1 _).trans (min_le_right _ _)
    refine ⟨?_, ?_⟩
    · have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hτ₁ (div_nonneg hC.le hB.le)) hσ2.le
      exact hm.trans_eq (by field_simp [hB.ne', hC.ne', hσ2.ne'])
    · have hsq : τ ^ 2 ≤ motefRateB α ρ L * ε ^ 2 / (3 * motefRateD α ρ L * σ ^ 2) :=
        (pow_le_pow_left₀ hτ₀.le hτ₂ 2).trans_eq (Real.sq_sqrt (by positivity))
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsq (div_nonneg hD.le hB.le)) hσ2.le
      exact hm.trans_eq (by field_simp [hB.ne', hD.ne', hσ2.ne'])

private lemma motefOptTau_inv_term_le [NeZero n] {α ρ L σ ε Φ₀ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hL₀ : 0 < L) (hσ₀ : 0 ≤ σ) (hε : 0 < ε) (hΦ₀ : 0 ≤ Φ₀) :
    3 * Φ₀ / (motefOptTau α ρ n L σ ε * motefRateB α ρ L * ε ^ 2) ≤
      motefNonconvexConst * L * Φ₀ *
        (σ ^ 2 / ((n : ℝ) * ε ^ 4) +
          σ / (α * ρ ^ ((5 : ℝ) / 2) * ε ^ 3) +
          1 / (α * ρ ^ 3 * ε ^ 2)) := by
  have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.2 (NeZero.pos n)
  have hB : 0 < motefRateB α ρ L := motefRateB_pos hα₀ hρ₀ hL₀
  have hC : 0 < motefRateC α ρ n L := motefRateC_pos hα₀ hρ₀ hL₀
  have hD : 0 < motefRateD α ρ L := motefRateD_pos hα₀ hρ₀ hL₀
  have hrpow : 0 < ρ ^ ((5 : ℝ) / 2) := Real.rpow_pos_of_pos hρ₀ _
  set R₁ := motefNonconvexConst * L * Φ₀ * (σ ^ 2 / ((n : ℝ) * ε ^ 4))
  set R₂ := motefNonconvexConst * L * Φ₀ * (σ / (α * ρ ^ ((5 : ℝ) / 2) * ε ^ 3))
  set R₃ := motefNonconvexConst * L * Φ₀ * (1 / (α * ρ ^ 3 * ε ^ 2))
  have hR₁_nn : 0 ≤ R₁ := by dsimp [R₁]; rw [motefNonconvexConst_def]; positivity
  have hR₂_nn : 0 ≤ R₂ := by dsimp [R₂]; rw [motefNonconvexConst_def]; positivity
  have hR₃_nn : 0 ≤ R₃ := by dsimp [R₃]; rw [motefNonconvexConst_def]; positivity
  have hrhs_eq : motefNonconvexConst * L * Φ₀ *
      (σ ^ 2 / ((n : ℝ) * ε ^ 4) + σ / (α * ρ ^ ((5 : ℝ) / 2) * ε ^ 3) +
        1 / (α * ρ ^ 3 * ε ^ 2)) = R₁ + R₂ + R₃ := by
    dsimp [R₁, R₂, R₃]; ring
  rw [hrhs_eq]
  have hone : 3 * Φ₀ / (1 * motefRateB α ρ L * ε ^ 2) ≤ R₁ + R₂ + R₃ := by
    have heq : 3 * Φ₀ / (1 * motefRateB α ρ L * ε ^ 2) = R₃ := by
      dsimp [R₃]
      rw [motefRateB_def, motefConstCEta_def, motefNonconvexConst_def]
      field_simp [hα₀.ne', hρ₀.ne', hL₀.ne', hε.ne']
      ring
    linarith only [heq, hR₁_nn, hR₂_nn]
  rw [motefOptTau_def]
  split_ifs with hσ
  · exact hone
  · have hσ_pos : 0 < σ := lt_of_le_of_ne hσ₀ (Ne.symm hσ)
    set τ₁ := motefRateB α ρ L * ε ^ 2 / (3 * motefRateC α ρ n L * σ ^ 2)
    set τ₂ := Real.sqrt (motefRateB α ρ L * ε ^ 2 / (3 * motefRateD α ρ L * σ ^ 2))
    rcases min_choice (1 : ℝ) (min τ₁ τ₂) with hmin1 | hmin1
    · rw [hmin1]; exact hone
    · rw [hmin1]
      rcases min_choice τ₁ τ₂ with hmin2 | hmin2
      · rw [hmin2]
        have hle1 : 3 * Φ₀ / (τ₁ * motefRateB α ρ L * ε ^ 2) ≤ R₁ := by
          have heq : 3 * Φ₀ / (τ₁ * motefRateB α ρ L * ε ^ 2) =
              18000 * L * Φ₀ * (σ ^ 2 / ((n : ℝ) * ε ^ 4)) := by
            dsimp [τ₁]
            rw [motefRateB_def, motefRateC_def, motefConstCEta_def, motefConstCLmb_def,
              motefConstC1_def]
            field_simp [hα₀.ne', hρ₀.ne', hL₀.ne', hn₀.ne', hε.ne', hσ_pos.ne']
            ring
          rw [heq]; dsimp [R₁]; rw [motefNonconvexConst_def]
          have hfac : 0 ≤ L * Φ₀ * (σ ^ 2 / ((n : ℝ) * ε ^ 4)) := by positivity
          nlinarith only [hfac]
        linarith only [hle1, hR₂_nn, hR₃_nn]
      · rw [hmin2]
        have hle2 : 3 * Φ₀ / (τ₂ * motefRateB α ρ L * ε ^ 2) ≤ R₂ := by
          have hτ₂_pos : 0 < τ₂ := Real.sqrt_pos_of_pos (by positivity)
          refine (pow_le_pow_iff_left₀ (by positivity) hR₂_nn (by decide : 2 ≠ 0)).1 ?_
          have hτ₂_sq : τ₂ ^ 2 = motefRateB α ρ L * ε ^ 2 / (3 * motefRateD α ρ L * σ ^ 2) :=
            Real.sq_sqrt (by positivity)
          have hrpow_sq : (ρ ^ ((5 : ℝ) / 2)) ^ 2 = ρ ^ 5 := by
            rw [← Real.rpow_mul_natCast hρ₀.le]
            norm_num
          have hD_le : motefRateD α ρ L ≤ (1229 / 8000000000) * α * ρ ^ 4 / L := by
            rw [motefRateD_def, motefConstC4_def, motefConstC2_def, motefConstC6_def,
              motefConstCGam_def, motefConstCLmb_def]
            have har : α * ρ ^ 2 ≤ 1 := by
              have hρ2 : ρ ^ 2 ≤ 1 := pow_le_one₀ hρ₀.le hρ₁
              nlinarith only [hα₀, hα₁, hρ2]
            have hbr :
                3 * (1 / 400000) * ρ + 13 / 200000 * α * ρ ^ 2 + 3 * (1 / 200000) / (1 / 200) ≤
                  1229 / 400000 := by
              linarith only [hρ₁, har]
            exact (mul_le_mul_of_nonneg_right hbr (by positivity)).trans_eq (by ring)
          have hlhs_sq :
              (3 * Φ₀ / (τ₂ * motefRateB α ρ L * ε ^ 2)) ^ 2 =
                27 * motefRateD α ρ L * Φ₀ ^ 2 * σ ^ 2 /
                  ((motefRateB α ρ L) ^ 3 * ε ^ 6) := by
            rw [div_pow, mul_pow, mul_pow, mul_pow, hτ₂_sq]
            field_simp [hB.ne', hD.ne', hε.ne', hσ_pos.ne']
            ring
          have hrhs_sq :
              R₂ ^ 2 = 360000000000 * L ^ 2 * Φ₀ ^ 2 * σ ^ 2 / (α ^ 2 * ρ ^ 5 * ε ^ 6) := by
            dsimp [R₂]
            rw [motefNonconvexConst_def, mul_pow, mul_pow, mul_pow, div_pow, mul_pow, mul_pow,
              hrpow_sq]
            ring
          rw [hlhs_sq, hrhs_sq]
          have hstep1 :
              27 * motefRateD α ρ L * Φ₀ ^ 2 * σ ^ 2 / ((motefRateB α ρ L) ^ 3 * ε ^ 6) ≤
                27 * ((1229 / 8000000000) * α * ρ ^ 4 / L) * Φ₀ ^ 2 * σ ^ 2 /
                  ((motefRateB α ρ L) ^ 3 * ε ^ 6) := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hD_le (by norm_num)) (sq_nonneg Φ₀)) (sq_nonneg σ)
          have hstep2 :
              27 * ((1229 / 8000000000) * α * ρ ^ 4 / L) * Φ₀ ^ 2 * σ ^ 2 /
                  ((motefRateB α ρ L) ^ 3 * ε ^ 6) =
                33183000000 * L ^ 2 * Φ₀ ^ 2 * σ ^ 2 / (α ^ 2 * ρ ^ 5 * ε ^ 6) := by
            rw [motefRateB_def, motefConstCEta_def]
            field_simp [hα₀.ne', hρ₀.ne', hL₀.ne', hε.ne']
            ring
          have hfac : 0 ≤ L ^ 2 * Φ₀ ^ 2 * σ ^ 2 / (α ^ 2 * ρ ^ 5 * ε ^ 6) := by positivity
          have hstep3 :
              33183000000 * L ^ 2 * Φ₀ ^ 2 * σ ^ 2 / (α ^ 2 * ρ ^ 5 * ε ^ 6) ≤
                360000000000 * L ^ 2 * Φ₀ ^ 2 * σ ^ 2 / (α ^ 2 * ρ ^ 5 * ε ^ 6) := by
            rw [show 33183000000 * L ^ 2 * Φ₀ ^ 2 * σ ^ 2 / (α ^ 2 * ρ ^ 5 * ε ^ 6) =
                33183000000 * (L ^ 2 * Φ₀ ^ 2 * σ ^ 2 / (α ^ 2 * ρ ^ 5 * ε ^ 6)) by ring,
              show 360000000000 * L ^ 2 * Φ₀ ^ 2 * σ ^ 2 / (α ^ 2 * ρ ^ 5 * ε ^ 6) =
                360000000000 * (L ^ 2 * Φ₀ ^ 2 * σ ^ 2 / (α ^ 2 * ρ ^ 5 * ε ^ 6)) by ring]
            nlinarith only [hfac]
          exact (hstep1.trans_eq hstep2).trans hstep3
        linarith only [hle2, hR₁_nn, hR₃_nn]

/-- General initial-state non-convex convergence guarantee for `MoTEF` in terms of
`Φ^0 = motefStdLyapunov f gradF L fStar ρ 1 μ (fun _ ↦ s₀) 0`, establishing both the Cesàro
stationarity bound `≤ ε^2` and the joint gradient-plus-consensus bound `≤ ε^2`. -/
theorem motef_nonconvex_convergence_general [NeZero n] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L α ρ σ ε fStar : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hfStar : ∀ x : EuclideanSpace ℝ (Fin d), fStar ≤ globalObj f x)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix W ρ)
    (hL : IsLocalSmooth L f gradF)
    {Ch Cg g : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {s₀ : Ω → MotefState d n}
    (hCh : IsAdaptedContractiveCompressor Ch μ (DependsOnHistory s₀ Ch Cg g) α)
    (hCg : IsAdaptedContractiveCompressor Cg μ (DependsOnPostGradHistory s₀ Ch Cg g) α)
    (hG : IsAdaptedStochasticGradOracle gradF s₀ Ch Cg g μ σ)
    (hs₀ : StateMemLp s₀ μ)
    (hinit : ∀ ω, avgCol (s₀ ω).V = avgCol (s₀ ω).M)
    (hH0 : ∀ ω, (s₀ ω).H = (s₀ ω).X)
    (hX0 : ∀ ω, (s₀ ω).X = replicateCol (avgCol (s₀ ω).X))
    (hε : 0 < ε) {T : ℕ} (hT : 0 < T)
    (hT_bound :
      motefNonconvexConst * L * motefStdLyapunov f gradF L fStar ρ 1 μ (fun _ ↦ s₀) 0 *
        (σ ^ 2 / ((n : ℝ) * ε ^ 4) +
          σ / (α * ρ ^ ((5 : ℝ) / 2) * ε ^ 3) +
          1 / (α * ρ ^ 3 * ε ^ 2)) ≤ (T : ℝ)) :
    let τ := motefOptTau α ρ n L σ ε
    let γ := motefConstCGam * α * ρ
    let lmb := motefConstCLmb * α * ρ ^ 3 * τ
    let η := motefConstCEta * α * ρ ^ 3 * τ / L
    let S := motefIter γ η lmb W Ch Cg g s₀
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, expectedGradSq gradF μ S t ≤ ε ^ 2 ∧
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, expectedGradSq gradF μ S t +
        (2 * motefConstC7 * L ^ 2 / (motefConstCEta * ρ ^ 4 * τ ^ 2)) *
          ((T : ℝ)⁻¹ * (n : ℝ)⁻¹ * ∑ t ∈ Finset.range T, Omega3_err μ S t) ≤ ε ^ 2 := by
  dsimp only
  have hα₀ := hCh.alpha_pos; have hα₁ := hCh.alpha_le_one
  have hρ₀ := hW.rho_pos; have hρ₁ := hW.rho_le_one
  have hL₀ := hL.pos
  have hσ₀ := hG.sigma_nonneg
  have hT₀ : 0 < (T : ℝ) := Nat.cast_pos.2 hT
  have hB : 0 < motefRateB α ρ L := motefRateB_pos hα₀ hρ₀ hL₀
  let τ := motefOptTau α ρ n L σ ε
  have hτ₀ : 0 < τ := motefOptTau_pos hα₀ hρ₀ hL₀ σ hε
  have hτ₁ : τ ≤ 1 := motefOptTau_le_one α ρ n L σ ε
  let γ := motefConstCGam * α * ρ
  let lmb := motefConstCLmb * α * ρ ^ 3 * τ
  let η := motefConstCEta * α * ρ ^ 3 * τ / L
  let S := motefIter γ η lmb W Ch Cg g s₀
  set Φ₀ := motefStdLyapunov f gradF L fStar ρ 1 μ (fun _ ↦ s₀) 0
  have hΦ₀_nn : 0 ≤ Φ₀ :=
    motefStdLyapunov_nonneg gradF hfStar hL₀.le hρ₀.le zero_le_one μ (fun _ ↦ s₀) 0
  have hces :=
    motef_cesaro_grad_and_consensus_le hτ₀ hτ₁ hfStar hW hL hCh hCg hG hs₀ hinit hT
  dsimp only at hces
  have hΦ_init : motefStdLyapunov f gradF L fStar ρ τ μ S 0 ≤ Φ₀ := by
    rw [motefStdLyapunov_zero_eq]
    exact motefStdLyapunov_zero_le_at_one f gradF hL₀.le hρ₀.le hτ₁ μ hH0 hX0
  have hinv_T : 3 * Φ₀ / (τ * motefRateB α ρ L * ε ^ 2) ≤ (T : ℝ) :=
    (motefOptTau_inv_term_le hα₀ hα₁ hρ₀ hρ₁ hL₀ hσ₀ hε hΦ₀_nn).trans hT_bound
  have hterm1 : motefStdLyapunov f gradF L fStar ρ τ μ S 0 / (τ * motefRateB α ρ L * (T : ℝ)) ≤
      ε ^ 2 / 3 := by
    have hleΦ : motefStdLyapunov f gradF L fStar ρ τ μ S 0 / (τ * motefRateB α ρ L * (T : ℝ)) ≤
        Φ₀ / (τ * motefRateB α ρ L * (T : ℝ)) :=
      div_le_div_of_nonneg_right hΦ_init (by positivity)
    refine hleΦ.trans ((div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 3)).2 ?_)
    have hm := (div_le_iff₀ (by positivity : 0 < τ * motefRateB α ρ L * ε ^ 2)).1 hinv_T
    linarith [show (T : ℝ) * (τ * motefRateB α ρ L * ε ^ 2) =
      ε ^ 2 * (τ * motefRateB α ρ L * (T : ℝ)) by ring]
  obtain ⟨hterm2, hterm3⟩ := motefOptTau_noise_bounds (n := n) (σ := σ) hα₀ hρ₀ hL₀ hε
  have hjoint :
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, expectedGradSq gradF μ S t +
        (2 * motefConstC7 * L ^ 2 / (motefConstCEta * ρ ^ 4 * τ ^ 2)) *
          ((T : ℝ)⁻¹ * (n : ℝ)⁻¹ * ∑ t ∈ Finset.range T, Omega3_err μ S t) ≤ ε ^ 2 := by
    dsimp only [τ, γ, lmb, η, S] at hces hterm1 hterm2 hterm3 ⊢
    linarith only [hces, hterm1, hterm2, hterm3]
  have hcons_nn :
      0 ≤ (2 * motefConstC7 * L ^ 2 / (motefConstCEta * ρ ^ 4 * τ ^ 2)) *
        ((T : ℝ)⁻¹ * (n : ℝ)⁻¹ * ∑ t ∈ Finset.range T, Omega3_err μ S t) := by
    have hsum_nn : 0 ≤ ∑ t ∈ Finset.range T, Omega3_err μ S t :=
      Finset.sum_nonneg fun t _ ↦ Omega3_err_nonneg μ S t
    rw [motefConstC7_def, motefConstCEta_def]
    positivity
  exact ⟨by linarith only [hjoint, hcons_nn], hjoint⟩

/-- Non-convex convergence guarantee for `MoTEF` initialized with `batchInitState B_init g_init x₀`
under the repaired initial mini-batch condition
`σ ^ 2 ≤ B_init * ρ * L * motefInitDelta0 f gradF L fStar ρ x₀`. -/
theorem motef_nonconvex_convergence_batchInit {B_init : ℕ} [NeZero B_init] [NeZero n]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L α ρ σ ε fStar : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hfStar : ∀ x : EuclideanSpace ℝ (Fin d), fStar ≤ globalObj f x)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix W ρ)
    (hL : IsLocalSmooth L f gradF)
    {g_init : Fin B_init → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (x₀ : EuclideanSpace ℝ (Fin d))
    (hInit : IsInitBatchGradOracle B_init gradF g_init μ σ)
    {Ch Cg g : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hCh : IsAdaptedContractiveCompressor Ch μ
      (DependsOnHistory (batchInitState B_init g_init x₀) Ch Cg g) α)
    (hCg : IsAdaptedContractiveCompressor Cg μ
      (DependsOnPostGradHistory (batchInitState B_init g_init x₀) Ch Cg g) α)
    (hG : IsAdaptedStochasticGradOracle gradF (batchInitState B_init g_init x₀) Ch Cg g μ σ)
    (hB_init : σ ^ 2 ≤ (B_init : ℝ) * ρ * L * motefInitDelta0 f gradF L fStar ρ x₀)
    (hε : 0 < ε) {T : ℕ} (hT : 0 < T)
    (hT_bound :
      3 * motefNonconvexConst * L * motefInitDelta0 f gradF L fStar ρ x₀ *
        (σ ^ 2 / ((n : ℝ) * ε ^ 4) +
          σ / (α * ρ ^ ((5 : ℝ) / 2) * ε ^ 3) +
          1 / (α * ρ ^ 3 * ε ^ 2)) ≤ (T : ℝ)) :
    let τ := motefOptTau α ρ n L σ ε
    let γ := motefConstCGam * α * ρ
    let lmb := motefConstCLmb * α * ρ ^ 3 * τ
    let η := motefConstCEta * α * ρ ^ 3 * τ / L
    let S := motefIter γ η lmb W Ch Cg g (batchInitState B_init g_init x₀)
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, expectedGradSq gradF μ S t ≤ ε ^ 2 := by
  dsimp only
  have hα₀ := hCh.alpha_pos
  have hρ₀ := hW.rho_pos
  have hL₀ := hL.pos
  have hσ₀ := hG.sigma_nonneg
  have hrpow : 0 < ρ ^ ((5 : ℝ) / 2) := Real.rpow_pos_of_pos hρ₀ _
  have hΦ₀_le :=
    motefStdLyapunov_batchInitState_one_le f hL₀ hρ₀ hW.rho_le_one hInit x₀ hB_init
  have hrate_nn :
      0 ≤ σ ^ 2 / ((n : ℝ) * ε ^ 4) + σ / (α * ρ ^ ((5 : ℝ) / 2) * ε ^ 3) +
        1 / (α * ρ ^ 3 * ε ^ 2) := by
    positivity
  have hT_gen :
      motefNonconvexConst * L *
          motefStdLyapunov f gradF L fStar ρ 1 μ
            (fun _ ↦ batchInitState B_init g_init x₀) 0 *
        (σ ^ 2 / ((n : ℝ) * ε ^ 4) +
          σ / (α * ρ ^ ((5 : ℝ) / 2) * ε ^ 3) +
          1 / (α * ρ ^ 3 * ε ^ 2)) ≤ (T : ℝ) := by
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hΦ₀_le
        (by rw [motefNonconvexConst_def]; positivity : 0 ≤ motefNonconvexConst * L))
      hrate_nn
    linarith [hm, hT_bound,
      show motefNonconvexConst * L * (3 * motefInitDelta0 f gradF L fStar ρ x₀) *
          (σ ^ 2 / ((n : ℝ) * ε ^ 4) + σ / (α * ρ ^ ((5 : ℝ) / 2) * ε ^ 3) +
            1 / (α * ρ ^ 3 * ε ^ 2)) =
        3 * motefNonconvexConst * L * motefInitDelta0 f gradF L fStar ρ x₀ *
          (σ ^ 2 / ((n : ℝ) * ε ^ 4) + σ / (α * ρ ^ ((5 : ℝ) / 2) * ε ^ 3) +
            1 / (α * ρ ^ 3 * ε ^ 2)) by ring]
  exact (motef_nonconvex_convergence_general hfStar hW hL hCh hCg hG
    (stateMemLp_batchInitState hInit x₀) (avgCol_batchInitState_V_eq_M B_init g_init x₀)
    (fun _ ↦ by simp) (fun _ ↦ by simp [batchInitState_X, avgCol_replicateCol])
    hε hT hT_gen).1

end NonconvexRates

/-! ### 5. Consensus error convergence (Appendix B.1.1) and local models (Appendix B.1.2) -/

section ConsensusAndLocalModels

variable {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω]

private lemma memLp_two_integrable_norm_sq {E : Type*} [NormedAddCommGroup E]
    {μ : Measure Ω} {f : Ω → E} (hf : MemLp f 2 μ) :
    Integrable (fun ω ↦ ‖f ω‖ ^ 2) μ :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf

/-- Consensus error convergence guarantee for `MoTEF`: choosing `τ` at scaled accuracy
`√10 (L / ρ^2) ε` yields `(T * n)⁻¹ ∑_{t=0}^{T-1} Ω_3^t ≤ ε^2`. -/
theorem motef_consensus_convergence [NeZero n] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L α ρ σ ε fStar : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hfStar : ∀ x : EuclideanSpace ℝ (Fin d), fStar ≤ globalObj f x)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix W ρ)
    (hL : IsLocalSmooth L f gradF)
    {Ch Cg g : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {s₀ : Ω → MotefState d n}
    (hCh : IsAdaptedContractiveCompressor Ch μ (DependsOnHistory s₀ Ch Cg g) α)
    (hCg : IsAdaptedContractiveCompressor Cg μ (DependsOnPostGradHistory s₀ Ch Cg g) α)
    (hG : IsAdaptedStochasticGradOracle gradF s₀ Ch Cg g μ σ)
    (hs₀ : StateMemLp s₀ μ)
    (hinit : ∀ ω, avgCol (s₀ ω).V = avgCol (s₀ ω).M)
    (hH0 : ∀ ω, (s₀ ω).H = (s₀ ω).X)
    (hX0 : ∀ ω, (s₀ ω).X = replicateCol (avgCol (s₀ ω).X))
    (hε : 0 < ε) {T : ℕ} (hT : 0 < T)
    (hT_bound :
      let Φ₀ := motefStdLyapunov f gradF L fStar ρ 1 μ (fun _ ↦ s₀) 0
      motefNonconvexConst *
        (ρ * Φ₀ / (α * L * ε ^ 2) +
          ρ ^ 8 * Φ₀ * σ ^ 2 / ((n : ℝ) * L ^ 3 * ε ^ 4) +
          ρ ^ ((7 : ℝ) / 2) * Φ₀ * σ / (α * L ^ 2 * ε ^ 3)) ≤ (T : ℝ)) :
    let τ := motefOptTau α ρ n L σ (Real.sqrt 10 * (L / ρ ^ 2) * ε)
    let γ := motefConstCGam * α * ρ
    let lmb := motefConstCLmb * α * ρ ^ 3 * τ
    let η := motefConstCEta * α * ρ ^ 3 * τ / L
    let S := motefIter γ η lmb W Ch Cg g s₀
    (T : ℝ)⁻¹ * (n : ℝ)⁻¹ * ∑ t ∈ Finset.range T, Omega3_err μ S t ≤ ε ^ 2 := by
  dsimp only at hT_bound ⊢
  have hα₀ := hCh.alpha_pos
  have hρ₀ := hW.rho_pos
  have hL₀ := hL.pos
  have hσ₀ := hG.sigma_nonneg
  have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.2 (NeZero.pos n)
  have hsq10_pos : 0 < Real.sqrt 10 := Real.sqrt_pos_of_pos (by norm_num)
  have hsq10_sq : (Real.sqrt 10) ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hsq10_ge_one : 1 ≤ Real.sqrt 10 := by
    nlinarith only [hsq10_sq, hsq10_pos]
  set ε_g := Real.sqrt 10 * (L / ρ ^ 2) * ε
  have hε_g : 0 < ε_g := by dsimp [ε_g]; positivity
  set Φ₀ := motefStdLyapunov f gradF L fStar ρ 1 μ (fun _ ↦ s₀) 0
  have hΦ₀_nn : 0 ≤ Φ₀ :=
    motefStdLyapunov_nonneg gradF hfStar hL₀.le hρ₀.le zero_le_one μ (fun _ ↦ s₀) 0
  have hε_g2 : ε_g ^ 2 = 10 * L ^ 2 * ε ^ 2 / ρ ^ 4 := by
    have h : ε_g ^ 2 = (Real.sqrt 10) ^ 2 * (L / ρ ^ 2) ^ 2 * ε ^ 2 := by dsimp [ε_g]; ring
    rw [h, hsq10_sq]; field_simp [hρ₀.ne']
  have hε_g4 : ε_g ^ 4 = 100 * L ^ 4 * ε ^ 4 / ρ ^ 8 := by
    have h : ε_g ^ 4 = (ε_g ^ 2) ^ 2 := by ring
    rw [h, hε_g2]; field_simp [hρ₀.ne']; ring
  have hrpow6 : ρ ^ 6 = ρ ^ ((5 : ℝ) / 2) * ρ ^ ((7 : ℝ) / 2) := by
    rw [← Real.rpow_add hρ₀, show (5 : ℝ) / 2 + (7 : ℝ) / 2 = ((6 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  have hrpow5 : 0 < ρ ^ ((5 : ℝ) / 2) := Real.rpow_pos_of_pos hρ₀ _
  have hrpow7 : 0 < ρ ^ ((7 : ℝ) / 2) := Real.rpow_pos_of_pos hρ₀ _
  have ht1 :
      L * Φ₀ * (1 / (α * ρ ^ 3 * ε_g ^ 2)) ≤ ρ * Φ₀ / (α * L * ε ^ 2) := by
    rw [hε_g2]
    have heq : L * Φ₀ * (1 / (α * ρ ^ 3 * (10 * L ^ 2 * ε ^ 2 / ρ ^ 4))) =
        (1 / 10) * (ρ * Φ₀ / (α * L * ε ^ 2)) := by
      field_simp [hα₀.ne', hρ₀.ne', hL₀.ne', hε.ne']
    rw [heq]
    have hnn : 0 ≤ ρ * Φ₀ / (α * L * ε ^ 2) := by positivity
    linarith only [hnn]
  have ht2 :
      L * Φ₀ * (σ ^ 2 / ((n : ℝ) * ε_g ^ 4)) ≤
        ρ ^ 8 * Φ₀ * σ ^ 2 / ((n : ℝ) * L ^ 3 * ε ^ 4) := by
    rw [hε_g4]
    have heq : L * Φ₀ * (σ ^ 2 / ((n : ℝ) * (100 * L ^ 4 * ε ^ 4 / ρ ^ 8))) =
        (1 / 100) * (ρ ^ 8 * Φ₀ * σ ^ 2 / ((n : ℝ) * L ^ 3 * ε ^ 4)) := by
      field_simp [hn₀.ne', hρ₀.ne', hL₀.ne', hε.ne']
    rw [heq]
    have hnn : 0 ≤ ρ ^ 8 * Φ₀ * σ ^ 2 / ((n : ℝ) * L ^ 3 * ε ^ 4) := by positivity
    linarith only [hnn]
  have ht3 :
      L * Φ₀ * (σ / (α * ρ ^ ((5 : ℝ) / 2) * ε_g ^ 3)) ≤
        ρ ^ ((7 : ℝ) / 2) * Φ₀ * σ / (α * L ^ 2 * ε ^ 3) := by
    have hcube_ge : 1 ≤ (Real.sqrt 10) ^ 3 := one_le_pow₀ hsq10_ge_one
    have hinv_le : ((Real.sqrt 10) ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hcube_ge
    have heq : L * Φ₀ * (σ / (α * ρ ^ ((5 : ℝ) / 2) * ε_g ^ 3)) =
        ((Real.sqrt 10) ^ 3)⁻¹ * (ρ ^ ((7 : ℝ) / 2) * Φ₀ * σ / (α * L ^ 2 * ε ^ 3)) := by
      have hε_g3 : ε_g ^ 3 = (Real.sqrt 10) ^ 3 * L ^ 3 * ε ^ 3 /
          (ρ ^ ((5 : ℝ) / 2) * ρ ^ ((7 : ℝ) / 2)) := by
        rw [← hrpow6]; dsimp [ε_g]; field_simp [hρ₀.ne']
      rw [hε_g3]
      field_simp [hα₀.ne', hrpow5.ne', hrpow7.ne', hsq10_pos.ne', hL₀.ne', hε.ne']
    rw [heq]
    exact (mul_le_mul_of_nonneg_right hinv_le (by positivity)).trans_eq (one_mul _)
  have hT_gen :
      motefNonconvexConst * L * Φ₀ *
        (σ ^ 2 / ((n : ℝ) * ε_g ^ 4) +
          σ / (α * ρ ^ ((5 : ℝ) / 2) * ε_g ^ 3) +
          1 / (α * ρ ^ 3 * ε_g ^ 2)) ≤ (T : ℝ) := by
    have hsum :
        L * Φ₀ * (σ ^ 2 / ((n : ℝ) * ε_g ^ 4) + σ / (α * ρ ^ ((5 : ℝ) / 2) * ε_g ^ 3) +
            1 / (α * ρ ^ 3 * ε_g ^ 2)) ≤
          ρ * Φ₀ / (α * L * ε ^ 2) +
            ρ ^ 8 * Φ₀ * σ ^ 2 / ((n : ℝ) * L ^ 3 * ε ^ 4) +
            ρ ^ ((7 : ℝ) / 2) * Φ₀ * σ / (α * L ^ 2 * ε ^ 3) := by
      linarith only [ht1, ht2, ht3]
    have hc_nn : 0 ≤ motefNonconvexConst := by rw [motefNonconvexConst_def]; positivity
    exact ((mul_le_mul_of_nonneg_left hsum hc_nn).trans_eq' (by ring)).trans hT_bound
  have hgen := (motef_nonconvex_convergence_general hfStar hW hL hCh hCg hG hs₀ hinit hH0 hX0
    hε_g hT hT_gen).2
  let τ := motefOptTau α ρ n L σ ε_g
  have hτ₀ : 0 < τ := motefOptTau_pos hα₀ hρ₀ hL₀ σ hε_g
  have hτ₁ : τ ≤ 1 := motefOptTau_le_one α ρ n L σ ε_g
  let S := motefIter (motefConstCGam * α * ρ)
    (motefConstCEta * α * ρ ^ 3 * τ / L) (motefConstCLmb * α * ρ ^ 3 * τ) W Ch Cg g s₀
  have hgrad_nn : 0 ≤ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, expectedGradSq gradF μ S t :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ ↦ expectedGradSq_nonneg gradF μ S t)
  have hO3_nn : 0 ≤ (T : ℝ)⁻¹ * (n : ℝ)⁻¹ * ∑ t ∈ Finset.range T, Omega3_err μ S t :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ ↦ Omega3_err_nonneg μ S t)
  have hcoeff_ge :
      10 * L ^ 2 / ρ ^ 4 ≤ 2 * motefConstC7 * L ^ 2 / (motefConstCEta * ρ ^ 4 * τ ^ 2) := by
    have hτ2 : τ ^ 2 ≤ 1 := pow_le_one₀ hτ₀.le hτ₁
    have h1 : 10 * L ^ 2 / (ρ ^ 4 * 1) ≤ 10 * L ^ 2 / (ρ ^ 4 * τ ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hτ2 (by positivity))
    have h2 : 10 * L ^ 2 / (ρ ^ 4 * τ ^ 2) =
        2 * motefConstC7 * L ^ 2 / (motefConstCEta * ρ ^ 4 * τ ^ 2) := by
      rw [motefConstC7_def, motefConstCEta_def]
      field_simp [hρ₀.ne', hτ₀.ne']
      ring
    simpa [mul_one, h2] using h1
  have hm := mul_le_mul_of_nonneg_right hcoeff_ge hO3_nn
  have hscaled :
      (10 * L ^ 2 / ρ ^ 4) *
        ((T : ℝ)⁻¹ * (n : ℝ)⁻¹ * ∑ t ∈ Finset.range T, Omega3_err μ S t) ≤
        (10 * L ^ 2 / ρ ^ 4) * ε ^ 2 := by
    have hε_eq : ε_g ^ 2 = (10 * L ^ 2 / ρ ^ 4) * ε ^ 2 := by rw [hε_g2]; ring
    dsimp only [τ, S] at hm hgrad_nn ⊢
    linarith only [hgen, hm, hgrad_nn, hε_eq]
  exact le_of_mul_le_mul_left hscaled (by positivity)

/-- Average squared global gradient norm evaluated at all local client models `colVec X^t i` is
bounded by `2 L^2` times the normalized consensus error plus `2` times the Cesàro gradient norm at
the average model `x̄^t`. -/
theorem motef_local_models_grad_le [NeZero n] {μ : Measure Ω} [IsFiniteMeasure μ]
    {L : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hL : IsLocalSmooth L f gradF) {S : ℕ → Ω → MotefState d n}
    (hS : ∀ t : ℕ, StateMemLp (S t) μ) (T : ℕ) :
    (T : ℝ)⁻¹ * (n : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∑ i : Fin n,
        (∫ ω, ‖globalGrad gradF (colVec (S t ω).X i)‖ ^ 2 ∂μ) ≤
      (2 * L ^ 2 / ((T : ℝ) * (n : ℝ))) * ∑ t ∈ Finset.range T, Omega3_err μ S t +
        (2 / (T : ℝ)) * ∑ t ∈ Finset.range T, expectedGradSq gradF μ S t := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have hsmooth := hL.hasLipschitzGrad_globalObj
  have hstep (t : ℕ) :
      ∑ i : Fin n, (∫ ω, ‖globalGrad gradF (colVec (S t ω).X i)‖ ^ 2 ∂μ) ≤
        2 * L ^ 2 * Omega3_err μ S t + 2 * (n : ℝ) * expectedGradSq gradF μ S t := by
    have hS_t := hS t
    have hdiff_mem : MatrixMemLp
        (fun ω ↦ (S t ω).X - replicateCol (avgCol (S t ω).X)) μ :=
      hS_t.X.sub (MatrixMemLp.replicateCol hS_t.X.avgCol)
    have hgbar_int : Integrable (fun ω ↦ ‖globalGrad gradF (avgCol (S t ω).X)‖ ^ 2) μ :=
      memLp_two_integrable_norm_sq (hL.memLp_globalGrad hS_t.X.avgCol)
    have hcol_le (i : Fin n) :
        (∫ ω, ‖globalGrad gradF (colVec (S t ω).X i)‖ ^ 2 ∂μ) ≤
          2 * L ^ 2 *
              (∫ ω, ‖colVec ((S t ω).X - replicateCol (avgCol (S t ω).X)) i‖ ^ 2 ∂μ) +
            2 * expectedGradSq gradF μ S t := by
      have hi_lhs : Integrable (fun ω ↦ ‖globalGrad gradF (colVec (S t ω).X i)‖ ^ 2) μ :=
        memLp_two_integrable_norm_sq (hL.memLp_globalGrad ((matrixMemLp_iff.1 hS_t.X) i))
      have hi_c : Integrable
          (fun ω ↦ ‖colVec ((S t ω).X - replicateCol (avgCol (S t ω).X)) i‖ ^ 2) μ :=
        memLp_two_integrable_norm_sq ((matrixMemLp_iff.1 hdiff_mem) i)
      have hpt (ω : Ω) :
          ‖globalGrad gradF (colVec (S t ω).X i)‖ ^ 2 ≤
            2 * L ^ 2 * ‖colVec ((S t ω).X - replicateCol (avgCol (S t ω).X)) i‖ ^ 2 +
              2 * ‖globalGrad gradF (avgCol (S t ω).X)‖ ^ 2 := by
        set gi := globalGrad gradF (colVec (S t ω).X i)
        set gb := globalGrad gradF (avgCol (S t ω).X)
        have htri : ‖gi‖ ≤ ‖gi - gb‖ + ‖gb‖ := by
          simpa only [sub_add_cancel] using norm_add_le (gi - gb) gb
        have h1 : ‖gi‖ ^ 2 ≤ (‖gi - gb‖ + ‖gb‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
        have h2 : 0 ≤ (‖gi - gb‖ - ‖gb‖) ^ 2 := sq_nonneg _
        have hlip := hsmooth.lipschitz (colVec (S t ω).X i) (avgCol (S t ω).X)
        have hcol_sub :
            colVec (S t ω).X i - avgCol (S t ω).X =
              colVec ((S t ω).X - replicateCol (avgCol (S t ω).X)) i := by
          rw [colVec_sub, colVec_replicateCol]
        rw [hcol_sub] at hlip
        have hlip_sq := pow_le_pow_left₀ (norm_nonneg _) hlip 2
        nlinarith [h1, h2, hlip_sq]
      have hi1 : Integrable
          (fun ω ↦ 2 * L ^ 2 * ‖colVec ((S t ω).X - replicateCol (avgCol (S t ω).X)) i‖ ^ 2) μ :=
        hi_c.const_mul (2 * L ^ 2)
      have hi2 : Integrable (fun ω ↦ 2 * ‖globalGrad gradF (avgCol (S t ω).X)‖ ^ 2) μ :=
        hgbar_int.const_mul 2
      have hi12 : Integrable (fun ω ↦
          2 * L ^ 2 * ‖colVec ((S t ω).X - replicateCol (avgCol (S t ω).X)) i‖ ^ 2 +
            2 * ‖globalGrad gradF (avgCol (S t ω).X)‖ ^ 2) μ := hi1.add hi2
      have hint := integral_mono hi_lhs hi12 hpt
      rwa [integral_add hi1 hi2, integral_const_mul, integral_const_mul,
        ← expectedGradSq_def] at hint
    have hsum_i := Finset.sum_le_sum (s := Finset.univ) fun (i : Fin n) _ ↦ hcol_le i
    have hO3_eq :
        ∑ i : Fin n,
            (∫ ω, ‖colVec ((S t ω).X - replicateCol (avgCol (S t ω).X)) i‖ ^ 2 ∂μ) =
          Omega3_err μ S t := by
      rw [Omega3_err_def]
      simp_rw [frobenius_norm_sq_eq_sum_colVec]
      exact (integral_finsetSum Finset.univ fun i _ ↦
        memLp_two_integrable_norm_sq ((matrixMemLp_iff.1 hdiff_mem) i)).symm
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hO3_eq, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hsum_i
    linarith only [hsum_i]
  have hsum_t :
      ∑ t ∈ Finset.range T, ∑ i : Fin n,
          (∫ ω, ‖globalGrad gradF (colVec (S t ω).X i)‖ ^ 2 ∂μ) ≤
        2 * L ^ 2 * (∑ t ∈ Finset.range T, Omega3_err μ S t) +
          2 * (n : ℝ) * (∑ t ∈ Finset.range T, expectedGradSq gradF μ S t) := by
    refine (Finset.sum_le_sum fun t _ ↦ hstep t).trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hmul := mul_le_mul_of_nonneg_left hsum_t
    (by positivity : 0 ≤ (T : ℝ)⁻¹ * (n : ℝ)⁻¹)
  refine hmul.trans_eq ?_
  simp only [div_eq_mul_inv, mul_inv]
  calc ((T : ℝ)⁻¹ * (n : ℝ)⁻¹) *
        (2 * L ^ 2 * ∑ t ∈ Finset.range T, Omega3_err μ S t +
          2 * (n : ℝ) * ∑ t ∈ Finset.range T, expectedGradSq gradF μ S t)
      = 2 * L ^ 2 * ((T : ℝ)⁻¹ * (n : ℝ)⁻¹) * (∑ t ∈ Finset.range T, Omega3_err μ S t) +
          2 * (T : ℝ)⁻¹ * ((n : ℝ)⁻¹ * (n : ℝ)) *
            (∑ t ∈ Finset.range T, expectedGradSq gradF μ S t) := by ring
    _ = 2 * L ^ 2 * ((T : ℝ)⁻¹ * (n : ℝ)⁻¹) * (∑ t ∈ Finset.range T, Omega3_err μ S t) +
          2 * (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, expectedGradSq gradF μ S t := by
        rw [inv_mul_cancel₀ hn, mul_one]

/-- Local model stationarity convergence guarantee for `MoTEF`: choosing `τ` at accuracy `ε / √2`
yields `(T * n)⁻¹ ∑_{t=0}^{T-1} ∑_{i=1}^n 𝔼[‖∇f(x_i^t)‖^2] ≤ ε^2`. -/
theorem motef_local_models_convergence [NeZero n] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L α ρ σ ε fStar : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hfStar : ∀ x : EuclideanSpace ℝ (Fin d), fStar ≤ globalObj f x)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix W ρ)
    (hL : IsLocalSmooth L f gradF)
    {Ch Cg g : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {s₀ : Ω → MotefState d n}
    (hCh : IsAdaptedContractiveCompressor Ch μ (DependsOnHistory s₀ Ch Cg g) α)
    (hCg : IsAdaptedContractiveCompressor Cg μ (DependsOnPostGradHistory s₀ Ch Cg g) α)
    (hG : IsAdaptedStochasticGradOracle gradF s₀ Ch Cg g μ σ)
    (hs₀ : StateMemLp s₀ μ)
    (hinit : ∀ ω, avgCol (s₀ ω).V = avgCol (s₀ ω).M)
    (hH0 : ∀ ω, (s₀ ω).H = (s₀ ω).X)
    (hX0 : ∀ ω, (s₀ ω).X = replicateCol (avgCol (s₀ ω).X))
    (hε : 0 < ε) {T : ℕ} (hT : 0 < T)
    (hT_bound :
      4 * motefNonconvexConst * L * motefStdLyapunov f gradF L fStar ρ 1 μ (fun _ ↦ s₀) 0 *
        (σ ^ 2 / ((n : ℝ) * ε ^ 4) +
          σ / (α * ρ ^ ((5 : ℝ) / 2) * ε ^ 3) +
          1 / (α * ρ ^ 3 * ε ^ 2)) ≤ (T : ℝ)) :
    let τ := motefOptTau α ρ n L σ (ε / Real.sqrt 2)
    let γ := motefConstCGam * α * ρ
    let lmb := motefConstCLmb * α * ρ ^ 3 * τ
    let η := motefConstCEta * α * ρ ^ 3 * τ / L
    let S := motefIter γ η lmb W Ch Cg g s₀
    (T : ℝ)⁻¹ * (n : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∑ i : Fin n,
      (∫ ω, ‖globalGrad gradF (colVec (S t ω).X i)‖ ^ 2 ∂μ) ≤ ε ^ 2 := by
  dsimp only
  have hα₀ := hCh.alpha_pos
  have hρ₀ := hW.rho_pos; have hρ₁ := hW.rho_le_one
  have hL₀ := hL.pos
  have hσ₀ := hG.sigma_nonneg
  have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.2 (NeZero.pos n)
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos_of_pos zero_lt_two
  have hsq2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hsq2_le_two : Real.sqrt 2 ≤ 2 := by nlinarith only [hsq2_sq, hsq2_pos]
  set ε' := ε / Real.sqrt 2
  have hε' : 0 < ε' := div_pos hε hsq2_pos
  have hε'2 : ε' ^ 2 = ε ^ 2 / 2 := by
    rw [div_pow, hsq2_sq]
  have hε'4 : ε' ^ 4 = ε ^ 4 / 4 := by
    have h : ε' ^ 4 = (ε' ^ 2) ^ 2 := by ring
    rw [h, hε'2]; ring
  set Φ₀ := motefStdLyapunov f gradF L fStar ρ 1 μ (fun _ ↦ s₀) 0
  have hΦ₀_nn : 0 ≤ Φ₀ :=
    motefStdLyapunov_nonneg gradF hfStar hL₀.le hρ₀.le zero_le_one μ (fun _ ↦ s₀) 0
  have hrpow : 0 < ρ ^ ((5 : ℝ) / 2) := Real.rpow_pos_of_pos hρ₀ _
  have ht1 : σ ^ 2 / ((n : ℝ) * ε' ^ 4) ≤ 4 * (σ ^ 2 / ((n : ℝ) * ε ^ 4)) := by
    rw [hε'4]; field_simp [hn₀.ne', hε.ne']; linarith [sq_nonneg σ]
  have ht2 :
      σ / (α * ρ ^ ((5 : ℝ) / 2) * ε' ^ 3) ≤
        4 * (σ / (α * ρ ^ ((5 : ℝ) / 2) * ε ^ 3)) := by
    have hcube : (Real.sqrt 2) ^ 3 ≤ 4 := by
      have h : (Real.sqrt 2) ^ 3 = (Real.sqrt 2) ^ 2 * Real.sqrt 2 := by ring
      rw [h, hsq2_sq]; linarith only [hsq2_le_two]
    have heq : σ / (α * ρ ^ ((5 : ℝ) / 2) * ε' ^ 3) =
        (Real.sqrt 2) ^ 3 * (σ / (α * ρ ^ ((5 : ℝ) / 2) * ε ^ 3)) := by
      dsimp [ε']; field_simp [hα₀.ne', hrpow.ne', hsq2_pos.ne', hε.ne']
    rw [heq]
    exact mul_le_mul_of_nonneg_right hcube (by positivity)
  have ht3 : 1 / (α * ρ ^ 3 * ε' ^ 2) ≤ 4 * (1 / (α * ρ ^ 3 * ε ^ 2)) := by
    rw [hε'2]
    have heq : 1 / (α * ρ ^ 3 * (ε ^ 2 / 2)) = 2 * (1 / (α * ρ ^ 3 * ε ^ 2)) := by
      field_simp [hα₀.ne', hρ₀.ne', hε.ne']
    rw [heq]
    have hnn : 0 ≤ 1 / (α * ρ ^ 3 * ε ^ 2) := by positivity
    linarith only [hnn]
  have hT_gen :
      motefNonconvexConst * L * Φ₀ *
        (σ ^ 2 / ((n : ℝ) * ε' ^ 4) +
          σ / (α * ρ ^ ((5 : ℝ) / 2) * ε' ^ 3) +
          1 / (α * ρ ^ 3 * ε' ^ 2)) ≤ (T : ℝ) := by
    have hsum :
        σ ^ 2 / ((n : ℝ) * ε' ^ 4) + σ / (α * ρ ^ ((5 : ℝ) / 2) * ε' ^ 3) +
            1 / (α * ρ ^ 3 * ε' ^ 2) ≤
          4 * (σ ^ 2 / ((n : ℝ) * ε ^ 4) + σ / (α * ρ ^ ((5 : ℝ) / 2) * ε ^ 3) +
            1 / (α * ρ ^ 3 * ε ^ 2)) := by
      linarith only [ht1, ht2, ht3]
    have hc_nn : 0 ≤ motefNonconvexConst * L * Φ₀ := by
      rw [motefNonconvexConst_def]; positivity
    exact ((mul_le_mul_of_nonneg_left hsum hc_nn).trans_eq (by ring)).trans hT_bound
  have hgen := (motef_nonconvex_convergence_general hfStar hW hL hCh hCg hG hs₀ hinit hH0 hX0
    hε' hT hT_gen).2
  let τ := motefOptTau α ρ n L σ ε'
  have hτ₀ : 0 < τ := motefOptTau_pos hα₀ hρ₀ hL₀ σ hε'
  have hτ₁ : τ ≤ 1 := motefOptTau_le_one α ρ n L σ ε'
  let γ := motefConstCGam * α * ρ
  let lmb := motefConstCLmb * α * ρ ^ 3 * τ
  let η := motefConstCEta * α * ρ ^ 3 * τ / L
  let S := motefIter γ η lmb W Ch Cg g s₀
  have hloc := motef_local_models_grad_le hL
    (fun t ↦ stateMemLp_motefIter hCh hCg hG hs₀ γ η lmb W t) T
  have hO3_nn : 0 ≤ (T : ℝ)⁻¹ * (n : ℝ)⁻¹ * ∑ t ∈ Finset.range T, Omega3_err μ S t :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ ↦ Omega3_err_nonneg μ S t)
  have hcoeff_le :
      2 * L ^ 2 ≤ 2 * (2 * motefConstC7 * L ^ 2 / (motefConstCEta * ρ ^ 4 * τ ^ 2)) := by
    have hρ4τ2 : ρ ^ 4 * τ ^ 2 ≤ 1 := by
      have h1 : ρ ^ 4 ≤ 1 := pow_le_one₀ hρ₀.le hρ₁
      have h2 : τ ^ 2 ≤ 1 := pow_le_one₀ hτ₀.le hτ₁
      nlinarith only [h1, h2, pow_pos hρ₀ 4]
    have h10 : 2 * L ^ 2 ≤ 20 * L ^ 2 / 1 := by nlinarith [sq_nonneg L]
    have hdiv : 20 * L ^ 2 / 1 ≤ 20 * L ^ 2 / (ρ ^ 4 * τ ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hρ4τ2
    have heq : 20 * L ^ 2 / (ρ ^ 4 * τ ^ 2) =
        2 * (2 * motefConstC7 * L ^ 2 / (motefConstCEta * ρ ^ 4 * τ ^ 2)) := by
      rw [motefConstC7_def, motefConstCEta_def]
      field_simp [hρ₀.ne', hτ₀.ne']
      ring
    exact (h10.trans hdiv).trans_eq heq
  have hm := mul_le_mul_of_nonneg_right hcoeff_le hO3_nn
  have hrw1 :
      (2 * L ^ 2 / ((T : ℝ) * (n : ℝ))) * ∑ t ∈ Finset.range T, Omega3_err μ S t =
        (2 * L ^ 2) * ((T : ℝ)⁻¹ * (n : ℝ)⁻¹ * ∑ t ∈ Finset.range T, Omega3_err μ S t) := by
    simp only [div_eq_mul_inv, mul_inv]; ring
  have hrw2 :
      (2 / (T : ℝ)) * ∑ t ∈ Finset.range T, expectedGradSq gradF μ S t =
        2 * ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, expectedGradSq gradF μ S t) := by
    simp only [div_eq_mul_inv]; ring
  dsimp only [τ, γ, lmb, η, S] at hgen hloc hm hrw1 hrw2 ⊢
  linarith only [hloc, hrw1, hrw2, hm, hgen, hε'2]

end ConsensusAndLocalModels

end Papers.arxiv_2405_20114
