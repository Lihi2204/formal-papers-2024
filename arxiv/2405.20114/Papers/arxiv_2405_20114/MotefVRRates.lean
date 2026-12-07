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
public import Papers.arxiv_2405_20114.MotefVRLyapunov

/-!
# `MoTEF-VR` Non-Convex Convergence Rates and Initial Mini-Batch Complexity

Formalization in Lean with standard Lean axioms of the `MoTEF-VR` rate constants (`B`, `C`, `D`),
telescoped Cesàro gradient bound, explicit stepsize scaling `τ`, general `Ψ^0` non-convex
convergence rate (Remark 4), initial mini-batch Lyapunov bounds, and repaired Theorem 3 from
`arXiv:2405.20114v2`.

## Main declarations

* `Papers.arxiv_2405_20114.motefVRRateB`, `Papers.arxiv_2405_20114.motefVRRateC`,
  `Papers.arxiv_2405_20114.motefVRRateD`, `Papers.arxiv_2405_20114.motefVRRateConst`:
  Lyapunov telescoping constants `B`, `C`, `D` and explicit iteration-complexity constant.
* `Papers.arxiv_2405_20114.motefVR_cesaro_grad_le`,
  `Papers.arxiv_2405_20114.motefVR_uniform_out_eq_cesaro`: telescoped `T`-step Cesàro bound on
  `expectedGradSq` and equivalence with uniform random selection over `{x̄^0, …, x̄^{T-1}}`.
* `Papers.arxiv_2405_20114.motefVROptTau`,
  `Papers.arxiv_2405_20114.motefVR_nonconvex_convergence_of_lyapunov_le`,
  `Papers.arxiv_2405_20114.motefVR_nonconvex_convergence_general`: `T`-independent optimal
  stepsize factor `τ ∈ (0, 1]` and general `Ψ^0`-complexity bound (Remark 4).
* `Papers.arxiv_2405_20114.motefVRInitDelta0`,
  `Papers.arxiv_2405_20114.motefVRStdLyapunov_batchInitState_le`,
  `Papers.arxiv_2405_20114.motefVRStdLyapunov_batchInitState_le_three_mul`,
  `Papers.arxiv_2405_20114.motefVR_nonconvex_convergence_batchInit`: initial function-plus-
  heterogeneity quantity `Δ_0`, sharp mini-batch Lyapunov bound, and repaired Theorem 3.

## Source correspondence

* Section 3.3, Theorem 3 (`\label{thm:beermvr-nonconvex}`, lines 432–441) and Remark 4
  (lines 443–445): `motefVR_nonconvex_convergence_batchInit`,
  `motefVR_nonconvex_convergence_general`, `motefVR_uniform_out_eq_cesaro`.
* Appendix C (`\label{sec:missing_proofs_motef_vr}`, lines 2011–2065): `motefVRRateB`,
  `motefVRRateC`, `motefVRRateD`, `motefVR_cesaro_grad_le`, `motefVROptTau`,
  `motefVR_nonconvex_convergence_of_lyapunov_le`, `motefVRStdLyapunov_batchInitState_le`.

## Formalization Notes

* Lines 2055–2062 omit the initial gradient-heterogeneity contribution of `Ω_4^0` at consensus
  `X^0 = x₀ 1ᵀ` and drop the `τ` factor from `(d_1 / (α ρ^3 n τ ℓ)) Ĝ^0` when choosing `B_init`
  (lines 434 and 2060–2062). Here `motefVRInitDelta0` includes the exact heterogeneity term
  `(d_6 / (ρ n ℓ)) ‖∇F(x₀ 1ᵀ) - ∇f(x₀) 1ᵀ‖_F^2`, `motefVROptTau` depends only on `(α, ρ, n, ℓ,
  σ, ε)` (avoiding circular dependence between `τ` and `B_init`), and the batch-size condition
  retains the `τ` factor (see `README.md#formalization-notes`).
-/

public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius RealInnerProductSpace

namespace Papers.arxiv_2405_20114

/-! ### 1. Rate constants `B`, `C`, `D` and complexity constant -/

section RateConstants

/-- Primal descent rate coefficient `B = c_η α ρ^3 / (2 ℓ)` for `MoTEF-VR`. -/
def motefVRRateB (α ρ ℓ : ℝ) : ℝ :=
  motefVRConstCEta * α * ρ ^ 3 / (2 * ℓ)

/-- Defining formula for `motefVRRateB`. -/
theorem motefVRRateB_def (α ρ ℓ : ℝ) :
    motefVRRateB α ρ ℓ = motefVRConstCEta * α * ρ ^ 3 / (2 * ℓ) := by rfl

/-- Leading cubic-`τ` variance rate coefficient
`C = (2 d_1 c_λ^2 / (n^2 ℓ)) α^3 ρ^9` for `MoTEF-VR`. -/
def motefVRRateC (α ρ : ℝ) (n : ℕ) (ℓ : ℝ) : ℝ :=
  (2 * motefVRConstD1 * motefVRConstCLmb ^ 2 / ((n : ℝ) ^ 2 * ℓ)) * α ^ 3 * ρ ^ 9

/-- Defining formula for `motefVRRateC`. -/
theorem motefVRRateC_def (α ρ : ℝ) (n : ℕ) (ℓ : ℝ) :
    motefVRRateC α ρ n ℓ =
      (2 * motefVRConstD1 * motefVRConstCLmb ^ 2 / ((n : ℝ) ^ 2 * ℓ)) * α ^ 3 * ρ ^ 9 := by rfl

/-- Quartic-`τ` variance rate coefficient `D` for `MoTEF-VR` with `n^2 ℓ` denominators. -/
def motefVRRateD (α ρ : ℝ) (n : ℕ) (ℓ : ℝ) : ℝ :=
  2 * motefVRConstD2 * motefVRConstCLmb ^ 2 * α ^ 4 * ρ ^ 12 / ((n : ℝ) ^ 2 * ℓ) +
    12 * motefVRConstD4 * motefVRConstCLmb ^ 2 * α ^ 3 * ρ ^ 11 / ((n : ℝ) ^ 2 * ℓ) +
    6 * motefVRConstD6 * motefVRConstCLmb ^ 2 * α ^ 3 * ρ ^ 10 / ((n : ℝ) ^ 2 * ℓ)

/-- Defining formula for `motefVRRateD`. -/
theorem motefVRRateD_def (α ρ : ℝ) (n : ℕ) (ℓ : ℝ) :
    motefVRRateD α ρ n ℓ =
      2 * motefVRConstD2 * motefVRConstCLmb ^ 2 * α ^ 4 * ρ ^ 12 / ((n : ℝ) ^ 2 * ℓ) +
        12 * motefVRConstD4 * motefVRConstCLmb ^ 2 * α ^ 3 * ρ ^ 11 / ((n : ℝ) ^ 2 * ℓ) +
        6 * motefVRConstD6 * motefVRConstCLmb ^ 2 * α ^ 3 * ρ ^ 10 / ((n : ℝ) ^ 2 * ℓ) := by rfl

/-- Explicit numerical complexity prefactor `600000` for `MoTEF-VR` non-convex convergence. -/
def motefVRRateConst : ℝ := 600000

/-- Defining formula for `motefVRRateConst`. -/
theorem motefVRRateConst_def : motefVRRateConst = 600000 := by rfl

/-- Strict positivity of `motefVRRateB` when `α`, `ρ`, and `ℓ` are positive. -/
theorem motefVRRateB_pos {α ρ ℓ : ℝ} (hα : 0 < α) (hρ : 0 < ρ) (hℓ : 0 < ℓ) :
    0 < motefVRRateB α ρ ℓ := by
  rw [motefVRRateB_def, motefVRConstCEta_def]; positivity

/-- Strict positivity of `motefVRRateC` when `α`, `ρ`, `ℓ` are positive and `n ≠ 0`. -/
theorem motefVRRateC_pos {n : ℕ} [NeZero n] {α ρ ℓ : ℝ}
    (hα : 0 < α) (hρ : 0 < ρ) (hℓ : 0 < ℓ) :
    0 < motefVRRateC α ρ n ℓ := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  rw [motefVRRateC_def, motefVRConstD1_def, motefVRConstCLmb_def]; positivity

/-- Strict positivity of `motefVRRateD` when `α`, `ρ`, `ℓ` are positive and `n ≠ 0`. -/
theorem motefVRRateD_pos {n : ℕ} [NeZero n] {α ρ ℓ : ℝ}
    (hα : 0 < α) (hρ : 0 < ρ) (hℓ : 0 < ℓ) :
    0 < motefVRRateD α ρ n ℓ := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  rw [motefVRRateD_def, motefVRConstD2_def, motefVRConstD4_def, motefVRConstD6_def,
    motefVRConstCLmb_def]
  positivity

end RateConstants

/-! ### 2. Telescoped Cesàro gradient bound and uniform-output equivalence -/

section TelescopingAndCesaro

variable {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω]

private lemma sum_range_sub_succ (F : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.range T, (F t - F (t + 1)) = F 0 - F T := by
  induction T with
  | zero => simp
  | succ T ih => rw [Finset.sum_range_succ, ih]; ring

private lemma motefVRStdLyapunov_congr_at
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {fStar ℓ α ρ τ : ℝ} {μ : Measure Ω} {S₁ S₂ : ℕ → Ω → MotefState d n} {t : ℕ}
    (h : S₁ t = S₂ t) :
    motefVRStdLyapunov f gradF fStar ℓ α ρ τ μ S₁ t =
      motefVRStdLyapunov f gradF fStar ℓ α ρ τ μ S₂ t := by
  simp only [motefVRStdLyapunov_def, motefVRLyapunov_def, F_err_def, hatG_err_def,
    tildeG_err_def, Omega1_err_def, Omega2_err_def, Omega3_err_def, Omega4_err_def, h]

/-- At `t = 0`, `motefVRStdLyapunov` along `motefVRIter` depends only on `s₀` and `(ℓ, α, ρ, τ)`,
not on the step parameters `(γ, η, lmb, W, Ch, Cg, g)`. -/
theorem motefVRStdLyapunov_zero_eq (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (fStar ℓ α ρ τ γ η lmb : ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (Ch Cg g : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (s₀ : Ω → MotefState d n) (μ : Measure Ω) :
    motefVRStdLyapunov f gradF fStar ℓ α ρ τ μ (motefVRIter γ η lmb W Ch Cg g s₀) 0 =
      motefVRStdLyapunov f gradF fStar ℓ α ρ τ μ (fun _ ↦ s₀) 0 :=
  motefVRStdLyapunov_congr_at (funext (motefVRIter_zero _ _ _ _ _ _ _ _))

/-- Telescoped `T`-step Cesàro gradient norm bound for `MoTEF-VR` obtained by averaging the
one-step Lyapunov descent inequality over `t ∈ {0, …, T - 1}`. -/
theorem motefVR_cesaro_grad_le [NeZero n] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Matrix (Fin n) (Fin n) ℝ} {ρ α τ σ ℓ fStar : ℝ}
    (hW : IsMixingMatrix W ρ) (hτ₀ : 0 < τ) (hτ₁ : τ ≤ 1)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hfStar : ∀ x : EuclideanSpace ℝ (Fin d), fStar ≤ globalObj f x)
    (hderiv : ∀ (i : Fin n) (x : EuclideanSpace ℝ (Fin d)),
      HasFDerivAt (f i) (innerSL ℝ (gradF i x)) x)
    {s₀ : Ω → MotefState d n}
    {Ch Cg g : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hG : IsAdaptedStochasticGradOracle gradF s₀ Ch Cg g μ σ)
    (hMS : IsAdaptedMeanSquaredSmooth s₀ Ch Cg g μ ℓ)
    (hCh : IsAdaptedContractiveCompressor Ch μ (DependsOnHistory s₀ Ch Cg g) α)
    (hCg : IsAdaptedContractiveCompressor Cg μ (DependsOnPostGradHistory s₀ Ch Cg g) α)
    (hs₀ : StateMemLp s₀ μ) (hinit : ∀ ω, avgCol (s₀ ω).V = avgCol (s₀ ω).M)
    {T : ℕ} (hT : 0 < T) :
    let γ := motefVRConstCGam * α * ρ
    let lmb := motefVRConstCLmb * α ^ 2 * ρ ^ 6 * τ ^ 2 / (n : ℝ)
    let η := motefVRConstCEta * α * ρ ^ 3 * τ / ℓ
    let S := motefVRIter γ η lmb W Ch Cg g s₀
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, expectedGradSq gradF μ S t ≤
      motefVRStdLyapunov f gradF fStar ℓ α ρ τ μ S 0 / (τ * motefVRRateB α ρ ℓ * (T : ℝ)) +
        (motefVRRateC α ρ n ℓ / motefVRRateB α ρ ℓ) * τ ^ 2 * σ ^ 2 +
        (motefVRRateD α ρ n ℓ / motefVRRateB α ρ ℓ) * τ ^ 3 * σ ^ 2 := by
  intro γ lmb η S
  have hα₀ := hCh.alpha_pos; have hρ₀ := hW.rho_pos; have hℓ₀ := hMS.ell_pos
  have hT₀ : (0 : ℝ) < T := Nat.cast_pos.2 hT
  let B := motefVRRateB α ρ ℓ
  let C := motefVRRateC α ρ n ℓ
  let D := motefVRRateD α ρ n ℓ
  have hB₀ : 0 < B := motefVRRateB_pos hα₀ hρ₀ hℓ₀
  have hstep (t : ℕ) :
      (τ * B) * expectedGradSq gradF μ S t ≤
        (motefVRStdLyapunov f gradF fStar ℓ α ρ τ μ S t -
          motefVRStdLyapunov f gradF fStar ℓ α ρ τ μ S (t + 1)) +
        (C * τ ^ 3 * σ ^ 2 + D * τ ^ 4 * σ ^ 2) := by
    have hd := descent_motefVRStdLyapunov_nSq (f := f) (fStar := fStar) hW hτ₀ hτ₁ hderiv hG hMS
      hCh hCg hs₀ hinit t
    dsimp only at hd
    dsimp only [B, C, D]
    rw [motefVRRateB_def, motefVRRateC_def, motefVRRateD_def]
    linarith
  have hsum : (τ * B) * ∑ t ∈ Finset.range T, expectedGradSq gradF μ S t ≤
      (motefVRStdLyapunov f gradF fStar ℓ α ρ τ μ S 0 -
        motefVRStdLyapunov f gradF fStar ℓ α ρ τ μ S T) +
      (T : ℝ) * (C * τ ^ 3 * σ ^ 2 + D * τ ^ 4 * σ ^ 2) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun t _ ↦ hstep t).trans_eq ?_
    rw [Finset.sum_add_distrib, sum_range_sub_succ, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
  have hΨT : 0 ≤ motefVRStdLyapunov f gradF fStar ℓ α ρ τ μ S T :=
    motefVRStdLyapunov_nonneg gradF hfStar hℓ₀.le hα₀.le hρ₀.le hτ₀.le μ S T
  have hsum' : (τ * B) * ∑ t ∈ Finset.range T, expectedGradSq gradF μ S t ≤
      motefVRStdLyapunov f gradF fStar ℓ α ρ τ μ S 0 +
        (T : ℝ) * (C * τ ^ 3 * σ ^ 2 + D * τ ^ 4 * σ ^ 2) := by linarith
  have hdiv := div_le_div_of_nonneg_right hsum' (by positivity : 0 ≤ τ * B * (T : ℝ))
  have hL : ((τ * B) * ∑ t ∈ Finset.range T, expectedGradSq gradF μ S t) /
      (τ * B * (T : ℝ)) =
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, expectedGradSq gradF μ S t := by
    field_simp [hτ₀.ne', hB₀.ne', hT₀.ne']
  have hR : (motefVRStdLyapunov f gradF fStar ℓ α ρ τ μ S 0 +
      (T : ℝ) * (C * τ ^ 3 * σ ^ 2 + D * τ ^ 4 * σ ^ 2)) / (τ * B * (T : ℝ)) =
      motefVRStdLyapunov f gradF fStar ℓ α ρ τ μ S 0 / (τ * B * (T : ℝ)) +
        (C / B) * τ ^ 2 * σ ^ 2 + (D / B) * τ ^ 3 * σ ^ 2 := by
    field_simp [hτ₀.ne', hB₀.ne', hT₀.ne']; ring
  rwa [hL, hR] at hdiv

/-- Equivalence between the expected squared gradient norm at an iterate chosen uniformly at
random from `{0, …, T - 1}` and the `T`-step Cesàro average of `expectedGradSq`. -/
theorem motefVR_uniform_out_eq_cesaro
    (gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μ : Measure Ω) (S : ℕ → Ω → MotefState d n) (T : ℕ) :
    (T : ℝ)⁻¹ * ∑ t : Fin T, (∫ ω, ‖globalGrad gradF (avgCol (S t ω).X)‖ ^ 2 ∂μ) =
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, expectedGradSq gradF μ S t := by
  rw [Fin.sum_univ_eq_sum_range
    (fun t ↦ ∫ ω, ‖globalGrad gradF (avgCol (S t ω).X)‖ ^ 2 ∂μ) T]
  simp_rw [expectedGradSq_def]

end TelescopingAndCesaro

/-! ### 3. Optimal `τ` choice and general `Ψ^0` non-convex convergence rate -/

section OptimalTauAndGeneralRate

/-- Explicit `T`-independent and `B_init`-independent stepsize scaling factor `τ ∈ (0, 1]` for
`MoTEF-VR` balancing the quadratic and cubic variance terms against target accuracy `ε^2`. -/
def motefVROptTau (α ρ : ℝ) (n : ℕ) (ℓ σ ε : ℝ) : ℝ :=
  if σ = 0 then 1
  else min 1
    (min (Real.sqrt (motefVRRateB α ρ ℓ * ε ^ 2 / (3 * motefVRRateC α ρ n ℓ * σ ^ 2)))
      ((motefVRRateB α ρ ℓ * ε ^ 2 / (3 * motefVRRateD α ρ n ℓ * σ ^ 2)) ^ ((1 : ℝ) / 3)))

/-- Defining formula for `motefVROptTau`. -/
theorem motefVROptTau_def (α ρ : ℝ) (n : ℕ) (ℓ σ ε : ℝ) :
    motefVROptTau α ρ n ℓ σ ε =
      if σ = 0 then 1
      else min 1
        (min (Real.sqrt (motefVRRateB α ρ ℓ * ε ^ 2 / (3 * motefVRRateC α ρ n ℓ * σ ^ 2)))
          ((motefVRRateB α ρ ℓ * ε ^ 2 / (3 * motefVRRateD α ρ n ℓ * σ ^ 2)) ^
            ((1 : ℝ) / 3))) := by rfl

/-- Strict positivity `0 < motefVROptTau α ρ n ℓ σ ε` when `α`, `ρ`, `ℓ`, `ε` are positive and
`n ≠ 0`. -/
theorem motefVROptTau_pos {n : ℕ} [NeZero n] {α ρ ℓ σ ε : ℝ}
    (hα : 0 < α) (hρ : 0 < ρ) (hℓ : 0 < ℓ) (hε : 0 < ε) :
    0 < motefVROptTau α ρ n ℓ σ ε := by
  rw [motefVROptTau_def]
  split_ifs with hσ
  · exact zero_lt_one
  · have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
    have hB : 0 < motefVRRateB α ρ ℓ := motefVRRateB_pos hα hρ hℓ
    have hC : 0 < motefVRRateC α ρ n ℓ := motefVRRateC_pos hα hρ hℓ
    have hD : 0 < motefVRRateD α ρ n ℓ := motefVRRateD_pos hα hρ hℓ
    refine lt_min zero_lt_one (lt_min ?_ ?_)
    · exact Real.sqrt_pos.2 (by positivity)
    · exact Real.rpow_pos_of_pos (by positivity) _

/-- Upper bound `motefVROptTau α ρ n ℓ σ ε ≤ 1`. -/
theorem motefVROptTau_le_one (α ρ : ℝ) (n : ℕ) (ℓ σ ε : ℝ) :
    motefVROptTau α ρ n ℓ σ ε ≤ 1 := by
  rw [motefVROptTau_def]
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

private lemma mul_le_one_of_nonneg {a b : ℝ} (ha : a ≤ 1) (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1) :
    a * b ≤ 1 :=
  (mul_le_mul_of_nonneg_right ha hb₀).trans (by linarith)

private lemma rpow_div_three_cub_eq_pow {x : ℝ} (hx : 0 ≤ x) (a : ℝ) (k : ℕ) (hk : a * 3 = k) :
    (x ^ a) ^ 3 = x ^ k := by
  have hk' : a * (3 : ℕ) = (k : ℝ) := by push_cast; exact hk
  rw [← Real.rpow_natCast (x ^ a) 3, ← Real.rpow_mul hx, hk', Real.rpow_natCast]

private lemma motefVRRateD_le {n : ℕ} {α ρ ℓ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hℓ₀ : 0 < ℓ) :
    motefVRRateD α ρ n ℓ ≤
      ((2 * motefVRConstD2 + 12 * motefVRConstD4 + 6 * motefVRConstD6) *
        motefVRConstCLmb ^ 2) * α ^ 3 * ρ ^ 10 / ((n : ℝ) ^ 2 * ℓ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [motefVRRateD_def]
  · have : NeZero n := ⟨hn⟩
    have hn₀ : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
    have har2 : α * ρ ^ 2 ≤ 1 :=
      mul_le_one_of_nonneg hα₁ (by positivity) (pow_le_one₀ hρ₀.le hρ₁)
    have hnum : 2 * motefVRConstD2 * (α * ρ ^ 2) + 12 * motefVRConstD4 * ρ + 6 * motefVRConstD6 ≤
        2 * motefVRConstD2 + 12 * motefVRConstD4 + 6 * motefVRConstD6 := by
      rw [motefVRConstD2_def, motefVRConstD4_def, motefVRConstD6_def]; linarith
    have hsc : 0 ≤ motefVRConstCLmb ^ 2 * α ^ 3 * ρ ^ 10 / ((n : ℝ) ^ 2 * ℓ) := by
      rw [motefVRConstCLmb_def]; positivity
    have hm := mul_le_mul_of_nonneg_right hnum hsc
    refine (le_of_eq ?_).trans (hm.trans_eq ?_)
    · rw [motefVRRateD_def]; field_simp [hn₀.ne', hℓ₀.ne']
    · field_simp [hn₀.ne', hℓ₀.ne']

private lemma motefVROptTau_quad_term_le {n : ℕ} [NeZero n] {α ρ ℓ σ ε : ℝ}
    (hα : 0 < α) (hρ : 0 < ρ) (hℓ : 0 < ℓ) (hε : 0 < ε) :
    (motefVRRateC α ρ n ℓ / motefVRRateB α ρ ℓ) *
      (motefVROptTau α ρ n ℓ σ ε) ^ 2 * σ ^ 2 ≤ ε ^ 2 / 3 := by
  by_cases hσ : σ = 0
  · subst hσ; simp [le_of_lt (by positivity : 0 < ε ^ 2 / 3)]
  · have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
    have hB : 0 < motefVRRateB α ρ ℓ := motefVRRateB_pos hα hρ hℓ
    have hC : 0 < motefVRRateC α ρ n ℓ := motefVRRateC_pos hα hρ hℓ
    have hτ₀ : 0 < motefVROptTau α ρ n ℓ σ ε := motefVROptTau_pos hα hρ hℓ hε
    have hτ_le : motefVROptTau α ρ n ℓ σ ε ≤
        Real.sqrt (motefVRRateB α ρ ℓ * ε ^ 2 / (3 * motefVRRateC α ρ n ℓ * σ ^ 2)) := by
      simp only [motefVROptTau_def, hσ, ↓reduceIte]
      exact (min_le_right _ _).trans (min_le_left _ _)
    have hsq : (motefVROptTau α ρ n ℓ σ ε) ^ 2 ≤
        motefVRRateB α ρ ℓ * ε ^ 2 / (3 * motefVRRateC α ρ n ℓ * σ ^ 2) :=
      (pow_le_pow_left₀ hτ₀.le hτ_le 2).trans_eq (Real.sq_sqrt (by positivity))
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsq
        (by positivity : 0 ≤ motefVRRateC α ρ n ℓ / motefVRRateB α ρ ℓ))
      hσ2.le
    exact hm.trans_eq (by field_simp [hB.ne', hC.ne', hσ2.ne'])

private lemma motefVROptTau_cubic_term_le {n : ℕ} [NeZero n] {α ρ ℓ σ ε : ℝ}
    (hα : 0 < α) (hρ : 0 < ρ) (hℓ : 0 < ℓ) (hε : 0 < ε) :
    (motefVRRateD α ρ n ℓ / motefVRRateB α ρ ℓ) *
      (motefVROptTau α ρ n ℓ σ ε) ^ 3 * σ ^ 2 ≤ ε ^ 2 / 3 := by
  by_cases hσ : σ = 0
  · subst hσ; simp [le_of_lt (by positivity : 0 < ε ^ 2 / 3)]
  · have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
    have hB : 0 < motefVRRateB α ρ ℓ := motefVRRateB_pos hα hρ hℓ
    have hD : 0 < motefVRRateD α ρ n ℓ := motefVRRateD_pos hα hρ hℓ
    have hτ₀ : 0 < motefVROptTau α ρ n ℓ σ ε := motefVROptTau_pos hα hρ hℓ hε
    have hτ_le : motefVROptTau α ρ n ℓ σ ε ≤
        (motefVRRateB α ρ ℓ * ε ^ 2 / (3 * motefVRRateD α ρ n ℓ * σ ^ 2)) ^ ((1 : ℝ) / 3) := by
      simp only [motefVROptTau_def, hσ, ↓reduceIte]
      exact (min_le_right _ _).trans (min_le_right _ _)
    have hcub : (motefVROptTau α ρ n ℓ σ ε) ^ 3 ≤
        motefVRRateB α ρ ℓ * ε ^ 2 / (3 * motefVRRateD α ρ n ℓ * σ ^ 2) := by
      refine (pow_le_pow_left₀ hτ₀.le hτ_le 3).trans_eq ?_
      simpa using rpow_div_three_cub_eq_pow
        (by positivity : 0 ≤ motefVRRateB α ρ ℓ * ε ^ 2 / (3 * motefVRRateD α ρ n ℓ * σ ^ 2))
        ((1 : ℝ) / 3) 1 (by norm_num)
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcub
        (by positivity : 0 ≤ motefVRRateD α ρ n ℓ / motefVRRateB α ρ ℓ))
      hσ2.le
    exact hm.trans_eq (by field_simp [hB.ne', hD.ne', hσ2.ne'])

private lemma motefVROptTau_branch_one_eq {α ρ ℓ ε Ψ₀ : ℝ}
    (hα : 0 < α) (hρ : 0 < ρ) (hℓ : 0 < ℓ) (hε : 0 < ε) :
    3 * Ψ₀ / (1 * motefVRRateB α ρ ℓ * ε ^ 2) =
      motefVRRateConst * ℓ * Ψ₀ * (1 / (α * ρ ^ 3 * ε ^ 2)) := by
  rw [motefVRRateB_def, motefVRConstCEta_def, motefVRRateConst_def]
  field_simp [hα.ne', hρ.ne', hℓ.ne', hε.ne']
  ring

private lemma motefVROptTau_branch_sqrt_le {n : ℕ} [NeZero n] {α ρ ℓ σ ε Ψ₀ : ℝ}
    (hα : 0 < α) (hρ : 0 < ρ) (hℓ : 0 < ℓ) (hσ : 0 < σ) (hε : 0 < ε) (hΨ₀ : 0 ≤ Ψ₀) :
    let τ₁ := Real.sqrt (motefVRRateB α ρ ℓ * ε ^ 2 / (3 * motefVRRateC α ρ n ℓ * σ ^ 2))
    3 * Ψ₀ / (τ₁ * motefVRRateB α ρ ℓ * ε ^ 2) ≤
      motefVRRateConst * ℓ * Ψ₀ * (σ / ((n : ℝ) * ε ^ 3)) := by
  intro τ₁
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have hB : 0 < motefVRRateB α ρ ℓ := motefVRRateB_pos hα hρ hℓ
  have hC : 0 < motefVRRateC α ρ n ℓ := motefVRRateC_pos hα hρ hℓ
  have hτ₁ : 0 < τ₁ := Real.sqrt_pos.2 (by positivity)
  refine (pow_le_pow_iff_left₀ (by positivity)
    (by rw [motefVRRateConst_def]; positivity) (by decide : 2 ≠ 0)).1 ?_
  have hτ1_sq : τ₁ ^ 2 = motefVRRateB α ρ ℓ * ε ^ 2 / (3 * motefVRRateC α ρ n ℓ * σ ^ 2) :=
    Real.sq_sqrt (by positivity)
  have hL : (3 * Ψ₀ / (τ₁ * motefVRRateB α ρ ℓ * ε ^ 2)) ^ 2 =
      21600000000 * (ℓ ^ 2 * Ψ₀ ^ 2 * σ ^ 2 / ((n : ℝ) ^ 2 * ε ^ 6)) := by
    rw [div_pow, mul_pow, mul_pow, mul_pow, hτ1_sq]
    rw [motefVRRateB_def, motefVRRateC_def, motefVRConstCEta_def, motefVRConstD1_def,
      motefVRConstCLmb_def]
    field_simp [hα.ne', hρ.ne', hℓ.ne', hn.ne', hε.ne', hσ.ne']
    ring
  have hR : (motefVRRateConst * ℓ * Ψ₀ * (σ / ((n : ℝ) * ε ^ 3))) ^ 2 =
      360000000000 * (ℓ ^ 2 * Ψ₀ ^ 2 * σ ^ 2 / ((n : ℝ) ^ 2 * ε ^ 6)) := by
    rw [motefVRRateConst_def]
    field_simp [hn.ne', hε.ne']
    ring
  rw [hL, hR]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

private lemma motefVROptTau_branch_cbrt_le {n : ℕ} [NeZero n] {α ρ ℓ σ ε Ψ₀ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hℓ : 0 < ℓ) (hσ : 0 < σ) (hε : 0 < ε) (hΨ₀ : 0 ≤ Ψ₀) :
    let τ₂ :=
      (motefVRRateB α ρ ℓ * ε ^ 2 / (3 * motefVRRateD α ρ n ℓ * σ ^ 2)) ^ ((1 : ℝ) / 3)
    3 * Ψ₀ / (τ₂ * motefVRRateB α ρ ℓ * ε ^ 2) ≤
      motefVRRateConst * ℓ * Ψ₀ *
        (σ ^ ((2 : ℝ) / 3) /
          ((n : ℝ) ^ ((2 : ℝ) / 3) * α ^ ((1 : ℝ) / 3) *
            ρ ^ ((2 : ℝ) / 3) * ε ^ ((8 : ℝ) / 3))) := by
  intro τ₂
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have hB : 0 < motefVRRateB α ρ ℓ := motefVRRateB_pos hα₀ hρ₀ hℓ
  have hD : 0 < motefVRRateD α ρ n ℓ := motefVRRateD_pos hα₀ hρ₀ hℓ
  have hτ₂ : 0 < τ₂ := Real.rpow_pos_of_pos (by positivity) _
  have hden_pos : 0 < (n : ℝ) ^ ((2 : ℝ) / 3) * α ^ ((1 : ℝ) / 3) *
      ρ ^ ((2 : ℝ) / 3) * ε ^ ((8 : ℝ) / 3) := by positivity
  refine (pow_le_pow_iff_left₀ (by positivity)
    (by rw [motefVRRateConst_def]; positivity) (by decide : 3 ≠ 0)).1 ?_
  have hτ2_cub : τ₂ ^ 3 = motefVRRateB α ρ ℓ * ε ^ 2 / (3 * motefVRRateD α ρ n ℓ * σ ^ 2) := by
    simpa [τ₂] using rpow_div_three_cub_eq_pow
      (by positivity : 0 ≤ motefVRRateB α ρ ℓ * ε ^ 2 / (3 * motefVRRateD α ρ n ℓ * σ ^ 2))
      ((1 : ℝ) / 3) 1 (by norm_num)
  have hL_eq : (3 * Ψ₀ / (τ₂ * motefVRRateB α ρ ℓ * ε ^ 2)) ^ 3 =
      motefVRRateD α ρ n ℓ * (81 * σ ^ 2 * Ψ₀ ^ 3 / (motefVRRateB α ρ ℓ ^ 4 * ε ^ 8)) := by
    rw [div_pow, mul_pow, mul_pow, mul_pow, hτ2_cub]
    field_simp [hB.ne', hD.ne', hε.ne', hσ.ne']
    ring
  have hD_le := motefVRRateD_le (n := n) hα₀ hα₁ hρ₀ hρ₁ hℓ
  have hL_le : (3 * Ψ₀ / (τ₂ * motefVRRateB α ρ ℓ * ε ^ 2)) ^ 3 ≤
      615600000000000 * (ℓ ^ 3 * Ψ₀ ^ 3 * σ ^ 2 / ((n : ℝ) ^ 2 * α * ρ ^ 2 * ε ^ 8)) := by
    rw [hL_eq]
    refine (mul_le_mul_of_nonneg_right hD_le (by positivity)).trans_eq ?_
    rw [motefVRRateB_def, motefVRConstCEta_def, motefVRConstD2_def, motefVRConstD4_def,
      motefVRConstD6_def, motefVRConstCLmb_def]
    field_simp [hα₀.ne', hρ₀.ne', hℓ.ne', hn.ne', hε.ne']
    ring
  have hR_eq :
      (motefVRRateConst * ℓ * Ψ₀ *
        (σ ^ ((2 : ℝ) / 3) /
          ((n : ℝ) ^ ((2 : ℝ) / 3) * α ^ ((1 : ℝ) / 3) *
            ρ ^ ((2 : ℝ) / 3) * ε ^ ((8 : ℝ) / 3)))) ^ 3 =
      216000000000000000 * (ℓ ^ 3 * Ψ₀ ^ 3 * σ ^ 2 / ((n : ℝ) ^ 2 * α * ρ ^ 2 * ε ^ 8)) := by
    rw [mul_pow, mul_pow, mul_pow, div_pow, mul_pow, mul_pow, mul_pow,
      rpow_div_three_cub_eq_pow hσ.le ((2 : ℝ) / 3) 2 (by norm_num),
      rpow_div_three_cub_eq_pow hn.le ((2 : ℝ) / 3) 2 (by norm_num),
      rpow_div_three_cub_eq_pow hα₀.le ((1 : ℝ) / 3) 1 (by norm_num), pow_one,
      rpow_div_three_cub_eq_pow hρ₀.le ((2 : ℝ) / 3) 2 (by norm_num),
      rpow_div_three_cub_eq_pow hε.le ((8 : ℝ) / 3) 8 (by norm_num), motefVRRateConst_def]
    field_simp [hn.ne', hα₀.ne', hρ₀.ne', hε.ne']
    ring
  refine hL_le.trans ?_
  rw [hR_eq]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

private lemma motefVROptTau_first_term_le {n : ℕ} [NeZero n]
    {α ρ ℓ σ ε Ψ₀ : ℝ} {T : ℕ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hℓ : 0 < ℓ) (hσ : 0 ≤ σ) (hε : 0 < ε) (hΨ₀ : 0 ≤ Ψ₀) (hT : 0 < T)
    (hT_bound :
      motefVRRateConst * ℓ * Ψ₀ *
        (σ / ((n : ℝ) * ε ^ 3) +
          σ ^ ((2 : ℝ) / 3) /
            ((n : ℝ) ^ ((2 : ℝ) / 3) * α ^ ((1 : ℝ) / 3) *
              ρ ^ ((2 : ℝ) / 3) * ε ^ ((8 : ℝ) / 3)) +
          1 / (α * ρ ^ 3 * ε ^ 2)) ≤ (T : ℝ)) :
    Ψ₀ / (motefVROptTau α ρ n ℓ σ ε * motefVRRateB α ρ ℓ * (T : ℝ)) ≤ ε ^ 2 / 3 := by
  let τ := motefVROptTau α ρ n ℓ σ ε
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have hT₀ : (0 : ℝ) < T := Nat.cast_pos.2 hT
  have hB : 0 < motefVRRateB α ρ ℓ := motefVRRateB_pos hα₀ hρ₀ hℓ
  have hτ₀ : 0 < τ := motefVROptTau_pos hα₀ hρ₀ hℓ hε
  suffices hgoal : 3 * Ψ₀ / (τ * motefVRRateB α ρ ℓ * ε ^ 2) ≤ (T : ℝ) by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul := (div_le_iff₀ (by positivity : 0 < τ * motefVRRateB α ρ ℓ * ε ^ 2)).1 hgoal
    linarith [show Ψ₀ * 3 = 3 * Ψ₀ by ring,
      show ε ^ 2 * (τ * motefVRRateB α ρ ℓ * (T : ℝ)) =
        (T : ℝ) * (τ * motefVRRateB α ρ ℓ * ε ^ 2) by ring]
  let R₁ := motefVRRateConst * ℓ * Ψ₀ * (σ / ((n : ℝ) * ε ^ 3))
  let R₂ := motefVRRateConst * ℓ * Ψ₀ *
    (σ ^ ((2 : ℝ) / 3) /
      ((n : ℝ) ^ ((2 : ℝ) / 3) * α ^ ((1 : ℝ) / 3) *
        ρ ^ ((2 : ℝ) / 3) * ε ^ ((8 : ℝ) / 3)))
  let R₃ := motefVRRateConst * ℓ * Ψ₀ * (1 / (α * ρ ^ 3 * ε ^ 2))
  have hR₁_nn : 0 ≤ R₁ := by dsimp only [R₁]; rw [motefVRRateConst_def]; positivity
  have hR₂_nn : 0 ≤ R₂ := by dsimp only [R₂]; rw [motefVRRateConst_def]; positivity
  have hR₃_nn : 0 ≤ R₃ := by dsimp only [R₃]; rw [motefVRRateConst_def]; positivity
  have hsum_le : R₁ + R₂ + R₃ ≤ (T : ℝ) := by dsimp only [R₁, R₂, R₃]; linarith [hT_bound]
  by_cases hσ0 : σ = 0
  · have hτ1 : τ = 1 := by simp [τ, motefVROptTau_def, hσ0]
    rw [hτ1, motefVROptTau_branch_one_eq hα₀ hρ₀ hℓ hε]
    linarith
  · have hσ_pos : 0 < σ := lt_of_le_of_ne hσ (Ne.symm hσ0)
    let τ₁ := Real.sqrt (motefVRRateB α ρ ℓ * ε ^ 2 / (3 * motefVRRateC α ρ n ℓ * σ ^ 2))
    let τ₂ :=
      (motefVRRateB α ρ ℓ * ε ^ 2 / (3 * motefVRRateD α ρ n ℓ * σ ^ 2)) ^ ((1 : ℝ) / 3)
    have hτ_eq : τ = min 1 (min τ₁ τ₂) := by simp [τ, τ₁, τ₂, motefVROptTau_def, hσ0]
    rcases min_choice 1 (min τ₁ τ₂) with h1 | h12
    · rw [hτ_eq, h1, motefVROptTau_branch_one_eq hα₀ hρ₀ hℓ hε]
      linarith
    · rcases min_choice τ₁ τ₂ with h2 | h3
      · rw [hτ_eq, h12, h2]
        have hb := motefVROptTau_branch_sqrt_le (n := n) hα₀ hρ₀ hℓ hσ_pos hε hΨ₀
        dsimp only [τ₁, R₁] at hb ⊢
        linarith
      · rw [hτ_eq, h12, h3]
        have hb := motefVROptTau_branch_cbrt_le (n := n) hα₀ hα₁ hρ₀ hρ₁ hℓ hσ_pos hε hΨ₀
        dsimp only [τ₂, R₂] at hb ⊢
        linarith

section GeneralConvergence

variable {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- General non-convex convergence rate of `MoTEF-VR` in terms of any upper bound `Ψ₀` on the
initial Lyapunov potential `Ψ^0` under the `T`-independent parameter choice `motefVROptTau`. -/
theorem motefVR_nonconvex_convergence_of_lyapunov_le [NeZero n]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Matrix (Fin n) (Fin n) ℝ} {ρ α σ ℓ fStar ε Ψ₀ : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hfStar : ∀ x : EuclideanSpace ℝ (Fin d), fStar ≤ globalObj f x)
    (hW : IsMixingMatrix W ρ)
    (hderiv : ∀ (i : Fin n) (x : EuclideanSpace ℝ (Fin d)),
      HasFDerivAt (f i) (innerSL ℝ (gradF i x)) x)
    {s₀ : Ω → MotefState d n}
    {Ch Cg g : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hG : IsAdaptedStochasticGradOracle gradF s₀ Ch Cg g μ σ)
    (hMS : IsAdaptedMeanSquaredSmooth s₀ Ch Cg g μ ℓ)
    (hCh : IsAdaptedContractiveCompressor Ch μ (DependsOnHistory s₀ Ch Cg g) α)
    (hCg : IsAdaptedContractiveCompressor Cg μ (DependsOnPostGradHistory s₀ Ch Cg g) α)
    (hs₀ : StateMemLp s₀ μ) (hinit : ∀ ω, avgCol (s₀ ω).V = avgCol (s₀ ω).M)
    (hε : 0 < ε)
    (hΨ₀ :
      let τ := motefVROptTau α ρ n ℓ σ ε
      let γ := motefVRConstCGam * α * ρ
      let lmb := motefVRConstCLmb * α ^ 2 * ρ ^ 6 * τ ^ 2 / (n : ℝ)
      let η := motefVRConstCEta * α * ρ ^ 3 * τ / ℓ
      let S := motefVRIter γ η lmb W Ch Cg g s₀
      motefVRStdLyapunov f gradF fStar ℓ α ρ τ μ S 0 ≤ Ψ₀)
    {T : ℕ} (hT : 0 < T)
    (hT_bound :
      motefVRRateConst * ℓ * Ψ₀ *
        (σ / ((n : ℝ) * ε ^ 3) +
          σ ^ ((2 : ℝ) / 3) /
            ((n : ℝ) ^ ((2 : ℝ) / 3) * α ^ ((1 : ℝ) / 3) *
              ρ ^ ((2 : ℝ) / 3) * ε ^ ((8 : ℝ) / 3)) +
          1 / (α * ρ ^ 3 * ε ^ 2)) ≤ (T : ℝ)) :
    let τ := motefVROptTau α ρ n ℓ σ ε
    let γ := motefVRConstCGam * α * ρ
    let lmb := motefVRConstCLmb * α ^ 2 * ρ ^ 6 * τ ^ 2 / (n : ℝ)
    let η := motefVRConstCEta * α * ρ ^ 3 * τ / ℓ
    let S := motefVRIter γ η lmb W Ch Cg g s₀
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, expectedGradSq gradF μ S t ≤ ε ^ 2 := by
  intro τ γ lmb η S
  have hα₀ := hCh.alpha_pos; have hα₁ := hCh.alpha_le_one
  have hρ₀ := hW.rho_pos; have hρ₁ := hW.rho_le_one
  have hℓ₀ := hMS.ell_pos; have hσ₀ := hG.sigma_nonneg
  have hτ₀ : 0 < τ := motefVROptTau_pos hα₀ hρ₀ hℓ₀ hε
  have hτ₁ : τ ≤ 1 := motefVROptTau_le_one α ρ n ℓ σ ε
  have hcesaro := motefVR_cesaro_grad_le hW hτ₀ hτ₁ hfStar hderiv hG hMS hCh hCg hs₀ hinit hT
  dsimp only at hcesaro hΨ₀
  have hΨ_nn : 0 ≤ motefVRStdLyapunov f gradF fStar ℓ α ρ τ μ S 0 :=
    motefVRStdLyapunov_nonneg gradF hfStar hℓ₀.le hα₀.le hρ₀.le hτ₀.le μ S 0
  have hΨ₀_nn : 0 ≤ Ψ₀ := hΨ_nn.trans hΨ₀
  have hB₀ : 0 < motefVRRateB α ρ ℓ := motefVRRateB_pos hα₀ hρ₀ hℓ₀
  have hT₀ : (0 : ℝ) < T := Nat.cast_pos.2 hT
  have hterm1_mono :
      motefVRStdLyapunov f gradF fStar ℓ α ρ τ μ S 0 / (τ * motefVRRateB α ρ ℓ * (T : ℝ)) ≤
        Ψ₀ / (τ * motefVRRateB α ρ ℓ * (T : ℝ)) :=
    div_le_div_of_nonneg_right hΨ₀ (by positivity)
  have hterm1 := motefVROptTau_first_term_le hα₀ hα₁ hρ₀ hρ₁ hℓ₀ hσ₀ hε hΨ₀_nn hT hT_bound
  have hterm2 := motefVROptTau_quad_term_le (n := n) (σ := σ) hα₀ hρ₀ hℓ₀ hε
  have hterm3 := motefVROptTau_cubic_term_le (n := n) (σ := σ) hα₀ hρ₀ hℓ₀ hε
  dsimp only [τ] at hcesaro hterm1_mono
  linarith

/-- Non-convex convergence rate of `MoTEF-VR` from an arbitrary initial `L^2(μ)` state `s₀`
satisfying `avgCol V^0 = avgCol M^0` (valid in particular for single-sample initialization
`B_init = 1`), with complexity proportional to the initial Lyapunov potential `Ψ^0`. -/
theorem motefVR_nonconvex_convergence_general [NeZero n]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Matrix (Fin n) (Fin n) ℝ} {ρ α σ ℓ fStar ε : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hfStar : ∀ x : EuclideanSpace ℝ (Fin d), fStar ≤ globalObj f x)
    (hW : IsMixingMatrix W ρ)
    (hderiv : ∀ (i : Fin n) (x : EuclideanSpace ℝ (Fin d)),
      HasFDerivAt (f i) (innerSL ℝ (gradF i x)) x)
    {s₀ : Ω → MotefState d n}
    {Ch Cg g : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hG : IsAdaptedStochasticGradOracle gradF s₀ Ch Cg g μ σ)
    (hMS : IsAdaptedMeanSquaredSmooth s₀ Ch Cg g μ ℓ)
    (hCh : IsAdaptedContractiveCompressor Ch μ (DependsOnHistory s₀ Ch Cg g) α)
    (hCg : IsAdaptedContractiveCompressor Cg μ (DependsOnPostGradHistory s₀ Ch Cg g) α)
    (hs₀ : StateMemLp s₀ μ) (hinit : ∀ ω, avgCol (s₀ ω).V = avgCol (s₀ ω).M)
    (hε : 0 < ε) {T : ℕ} (hT : 0 < T)
    (hT_bound :
      let τ := motefVROptTau α ρ n ℓ σ ε
      let Ψ₀ := motefVRStdLyapunov f gradF fStar ℓ α ρ τ μ (fun _ ↦ s₀) 0
      motefVRRateConst * ℓ * Ψ₀ *
        (σ / ((n : ℝ) * ε ^ 3) +
          σ ^ ((2 : ℝ) / 3) /
            ((n : ℝ) ^ ((2 : ℝ) / 3) * α ^ ((1 : ℝ) / 3) *
              ρ ^ ((2 : ℝ) / 3) * ε ^ ((8 : ℝ) / 3)) +
          1 / (α * ρ ^ 3 * ε ^ 2)) ≤ (T : ℝ)) :
    let τ := motefVROptTau α ρ n ℓ σ ε
    let γ := motefVRConstCGam * α * ρ
    let lmb := motefVRConstCLmb * α ^ 2 * ρ ^ 6 * τ ^ 2 / (n : ℝ)
    let η := motefVRConstCEta * α * ρ ^ 3 * τ / ℓ
    let S := motefVRIter γ η lmb W Ch Cg g s₀
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, expectedGradSq gradF μ S t ≤ ε ^ 2 :=
  motefVR_nonconvex_convergence_of_lyapunov_le hfStar hW hderiv hG hMS hCh hCg hs₀ hinit hε
    (motefVRStdLyapunov_zero_eq f gradF fStar ℓ α ρ _ _ _ _ W Ch Cg g s₀ μ).le hT hT_bound

end GeneralConvergence

end OptimalTauAndGeneralRate

/-! ### 4. Initial `batchInitState` Lyapunov bounds and repaired `MoTEF-VR` convergence -/

section BatchInitConvergence

variable {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Initial deterministic suboptimality-plus-heterogeneity quantity `Δ_0` at consensus `x₀ 1ᵀ`:
`(f(x₀) - f^⋆) + (d_6 / (ρ n ℓ)) ‖∇F(x₀ 1ᵀ) - ∇f(x₀) 1ᵀ‖_F^2`. -/
def motefVRInitDelta0 (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (fStar ℓ ρ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (globalObj f x₀ - fStar) +
    (motefVRConstD6 / (ρ * (n : ℝ) * ℓ)) *
      ‖gradMatrix gradF (replicateCol x₀) - replicateCol (globalGrad gradF x₀)‖ ^ 2

/-- Defining formula for `motefVRInitDelta0`. -/
theorem motefVRInitDelta0_def (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (fStar ℓ ρ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    motefVRInitDelta0 f gradF fStar ℓ ρ x₀ =
      (globalObj f x₀ - fStar) +
        (motefVRConstD6 / (ρ * (n : ℝ) * ℓ)) *
          ‖gradMatrix gradF (replicateCol x₀) - replicateCol (globalGrad gradF x₀)‖ ^ 2 := by rfl

/-- When all client gradients agree with the global gradient at `x₀`, `motefVRInitDelta0`
reduces to `globalObj f x₀ - fStar`. -/
theorem motefVRInitDelta0_eq_sub_of_grad_eq (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (fStar ℓ ρ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (hgrad : ∀ i : Fin n, gradF i x₀ = globalGrad gradF x₀) :
    motefVRInitDelta0 f gradF fStar ℓ ρ x₀ = globalObj f x₀ - fStar := by
  have hmat : gradMatrix gradF (replicateCol x₀) = replicateCol (globalGrad gradF x₀) := by
    rw [← ofCols_colVec (gradMatrix gradF (replicateCol x₀)),
      ← ofCols_colVec (replicateCol (globalGrad gradF x₀))]
    congr 1; ext i j
    simp [hgrad i]
  rw [motefVRInitDelta0_def, hmat, sub_self, norm_zero]
  ring

/-- Nonnegativity of `motefVRInitDelta0` when `fStar ≤ globalObj f x₀` and `ℓ, ρ ≥ 0`. -/
theorem motefVRInitDelta0_nonneg {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {fStar ℓ ρ : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hfStar : fStar ≤ globalObj f x₀) (hℓ : 0 ≤ ℓ) (hρ : 0 ≤ ρ) :
    0 ≤ motefVRInitDelta0 f gradF fStar ℓ ρ x₀ := by
  rw [motefVRInitDelta0_def, motefVRConstD6_def]
  have hsub : 0 ≤ globalObj f x₀ - fStar := sub_nonneg.2 hfStar
  positivity

/-- Sharp upper bound on the initial `MoTEF-VR` Lyapunov potential `Ψ^0` for `batchInitState`
with initial mini-batch size `B_init`. -/
theorem motefVRStdLyapunov_batchInitState_le [NeZero n] {B_init : ℕ} [NeZero B_init]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g_init : Fin B_init → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {fStar ℓ α ρ τ σ : ℝ} (hℓ : 0 < ℓ) (hα : 0 < α) (hρ : 0 < ρ) (hτ : 0 < τ)
    (hInit : IsInitBatchGradOracle B_init gradF g_init μ σ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    let s₀ := batchInitState B_init g_init x₀
    motefVRStdLyapunov f gradF fStar ℓ α ρ τ μ (fun _ ↦ s₀) 0 ≤
      motefVRInitDelta0 f gradF fStar ℓ ρ x₀ +
        (motefVRConstD1 / (α * ρ ^ 3 * τ * ℓ) + motefVRConstD2 / ℓ +
          motefVRConstD6 / (ρ * ℓ)) * (σ ^ 2 / (B_init : ℝ)) := by
  intro s₀
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have hB : (0 : ℝ) < B_init := Nat.cast_pos.2 (NeZero.pos B_init)
  have h0 : ∀ ω, (fun _ : ℕ ↦ s₀) 0 ω = batchInitState B_init g_init x₀ ω := fun _ ↦ rfl
  have hF : F_err f fStar μ (fun _ ↦ s₀) 0 = globalObj f x₀ - fStar := by
    simp [F_err_def, s₀, integral_const]
  have hO1 := Omega1_err_batchInitState_zero B_init g_init x₀ μ (S := fun _ ↦ s₀) h0
  have hO2 := Omega2_err_batchInitState_zero B_init g_init x₀ μ (S := fun _ ↦ s₀) h0
  have hO3 := Omega3_err_batchInitState_zero B_init g_init x₀ μ (S := fun _ ↦ s₀) h0
  have hhatG := hatG_err_batchInitState_le hInit x₀ (S := fun _ ↦ s₀) h0
  have htildeG := tildeG_err_batchInitState_le hInit x₀ (S := fun _ ↦ s₀) h0
  have hO4 := Omega4_err_batchInitState_le hInit x₀ (S := fun _ ↦ s₀) h0
  have hm_hatG := mul_le_mul_of_nonneg_left hhatG
    (by rw [motefVRConstD1_def]; positivity : 0 ≤ motefVRConstD1 / (α * ρ ^ 3 * (n : ℝ) * τ * ℓ))
  have hm_tildeG := mul_le_mul_of_nonneg_left htildeG
    (by rw [motefVRConstD2_def]; positivity : 0 ≤ motefVRConstD2 / ((n : ℝ) * ℓ))
  have hm_O4 := mul_le_mul_of_nonneg_left hO4
    (by rw [motefVRConstD6_def]; positivity : 0 ≤ motefVRConstD6 / (ρ * (n : ℝ) * ℓ))
  rw [motefVRStdLyapunov_def, motefVRLyapunov_def, hF, hO1, hO2, hO3, motefVRInitDelta0_def]
  linarith [show (motefVRConstD1 / (α * ρ ^ 3 * (n : ℝ) * τ * ℓ)) *
      ((n : ℝ) * σ ^ 2 / (B_init : ℝ)) =
      (motefVRConstD1 / (α * ρ ^ 3 * τ * ℓ)) * (σ ^ 2 / (B_init : ℝ)) by
        field_simp [hn.ne', hα.ne', hρ.ne', hτ.ne', hℓ.ne', hB.ne'],
    show (motefVRConstD2 / ((n : ℝ) * ℓ)) * ((n : ℝ) * σ ^ 2 / (B_init : ℝ)) =
      (motefVRConstD2 / ℓ) * (σ ^ 2 / (B_init : ℝ)) by field_simp [hn.ne', hℓ.ne', hB.ne'],
    show (motefVRConstD6 / (ρ * (n : ℝ) * ℓ)) *
      (‖gradMatrix gradF (replicateCol x₀) - replicateCol (globalGrad gradF x₀)‖ ^ 2 +
        (n : ℝ) * σ ^ 2 / (B_init : ℝ)) =
      (motefVRConstD6 / (ρ * (n : ℝ) * ℓ)) *
        ‖gradMatrix gradF (replicateCol x₀) - replicateCol (globalGrad gradF x₀)‖ ^ 2 +
      (motefVRConstD6 / (ρ * ℓ)) * (σ ^ 2 / (B_init : ℝ)) by
        field_simp [hn.ne', hρ.ne', hℓ.ne', hB.ne']]

/-- Under the initial mini-batch size condition
`σ^2 ≤ B_init * α * ρ^3 * τ * ℓ * motefVRInitDelta0 f gradF fStar ℓ ρ x₀`, the initial
`MoTEF-VR` Lyapunov potential satisfies `Ψ^0 ≤ 3 * Δ_0`. -/
theorem motefVRStdLyapunov_batchInitState_le_three_mul [NeZero n] {B_init : ℕ} [NeZero B_init]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g_init : Fin B_init → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {fStar ℓ α ρ τ σ : ℝ}
    (hℓ : 0 < ℓ) (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hτ₀ : 0 < τ) (hτ₁ : τ ≤ 1)
    (hInit : IsInitBatchGradOracle B_init gradF g_init μ σ)
    (x₀ : EuclideanSpace ℝ (Fin d))
    (hB_init : σ ^ 2 ≤
      (B_init : ℝ) * α * ρ ^ 3 * τ * ℓ * motefVRInitDelta0 f gradF fStar ℓ ρ x₀) :
    motefVRStdLyapunov f gradF fStar ℓ α ρ τ μ
      (fun _ ↦ batchInitState B_init g_init x₀) 0 ≤
      3 * motefVRInitDelta0 f gradF fStar ℓ ρ x₀ := by
  have hB : (0 : ℝ) < B_init := Nat.cast_pos.2 (NeZero.pos B_init)
  let Δ₀ := motefVRInitDelta0 f gradF fStar ℓ ρ x₀
  have hΔ₀_nn : 0 ≤ Δ₀ := by
    have hpos : 0 < (B_init : ℝ) * α * ρ ^ 3 * τ * ℓ := by positivity
    exact nonneg_of_mul_nonneg_right ((sq_nonneg σ).trans hB_init) hpos
  have hdiv : σ ^ 2 / (B_init : ℝ) ≤ α * ρ ^ 3 * τ * ℓ * Δ₀ :=
    (div_le_iff₀' hB).2 (by dsimp only [Δ₀]; linarith)
  have hsharp := motefVRStdLyapunov_batchInitState_le (f := f) (fStar := fStar)
    hℓ hα₀ hρ₀ hτ₀ hInit x₀
  have hcoeff_nn : 0 ≤ motefVRConstD1 / (α * ρ ^ 3 * τ * ℓ) + motefVRConstD2 / ℓ +
      motefVRConstD6 / (ρ * ℓ) := by
    rw [motefVRConstD1_def, motefVRConstD2_def, motefVRConstD6_def]; positivity
  have hmul := (mul_le_mul_of_nonneg_left hdiv hcoeff_nn).trans_eq
    (show (motefVRConstD1 / (α * ρ ^ 3 * τ * ℓ) + motefVRConstD2 / ℓ +
        motefVRConstD6 / (ρ * ℓ)) * (α * ρ ^ 3 * τ * ℓ * Δ₀) =
        (motefVRConstD1 + motefVRConstD2 * (α * ρ ^ 3 * τ) +
          motefVRConstD6 * (α * ρ ^ 2 * τ)) * Δ₀ by
      field_simp [hα₀.ne', hρ₀.ne', hτ₀.ne', hℓ.ne'])
  have har3t : α * ρ ^ 3 * τ ≤ 1 :=
    mul_le_one_of_nonneg (mul_le_one_of_nonneg hα₁ (by positivity) (pow_le_one₀ hρ₀.le hρ₁))
      hτ₀.le hτ₁
  have har2t : α * ρ ^ 2 * τ ≤ 1 :=
    mul_le_one_of_nonneg (mul_le_one_of_nonneg hα₁ (by positivity) (pow_le_one₀ hρ₀.le hρ₁))
      hτ₀.le hτ₁
  have hsmall : motefVRConstD1 + motefVRConstD2 * (α * ρ ^ 3 * τ) +
      motefVRConstD6 * (α * ρ ^ 2 * τ) ≤ 2 := by
    rw [motefVRConstD1_def, motefVRConstD2_def, motefVRConstD6_def]
    linarith
  have hmul2 := mul_le_mul_of_nonneg_right hsmall hΔ₀_nn
  dsimp only at hsharp
  dsimp only [Δ₀] at hmul hmul2
  linarith

/-- Non-convex convergence rate of `MoTEF-VR` initialized with `batchInitState B_init g_init x₀`
under the initial batch-size condition `σ^2 ≤ B_init * α * ρ^3 * τ * ℓ * Δ_0`. -/
theorem motefVR_nonconvex_convergence_batchInit [NeZero n] {B_init : ℕ} [NeZero B_init]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Matrix (Fin n) (Fin n) ℝ} {ρ α σ ℓ fStar ε : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hfStar : ∀ x : EuclideanSpace ℝ (Fin d), fStar ≤ globalObj f x)
    (hW : IsMixingMatrix W ρ)
    (hderiv : ∀ (i : Fin n) (x : EuclideanSpace ℝ (Fin d)),
      HasFDerivAt (f i) (innerSL ℝ (gradF i x)) x)
    (x₀ : EuclideanSpace ℝ (Fin d))
    {g_init : Fin B_init → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hInit : IsInitBatchGradOracle B_init gradF g_init μ σ)
    {Ch Cg g : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hG : IsAdaptedStochasticGradOracle gradF (batchInitState B_init g_init x₀) Ch Cg g μ σ)
    (hMS : IsAdaptedMeanSquaredSmooth (batchInitState B_init g_init x₀) Ch Cg g μ ℓ)
    (hCh : IsAdaptedContractiveCompressor Ch μ
      (DependsOnHistory (batchInitState B_init g_init x₀) Ch Cg g) α)
    (hCg : IsAdaptedContractiveCompressor Cg μ
      (DependsOnPostGradHistory (batchInitState B_init g_init x₀) Ch Cg g) α)
    (hε : 0 < ε)
    (hB_init : σ ^ 2 ≤
      (B_init : ℝ) * α * ρ ^ 3 * motefVROptTau α ρ n ℓ σ ε * ℓ *
        motefVRInitDelta0 f gradF fStar ℓ ρ x₀)
    {T : ℕ} (hT : 0 < T)
    (hT_bound :
      3 * motefVRRateConst * ℓ * motefVRInitDelta0 f gradF fStar ℓ ρ x₀ *
        (σ / ((n : ℝ) * ε ^ 3) +
          σ ^ ((2 : ℝ) / 3) /
            ((n : ℝ) ^ ((2 : ℝ) / 3) * α ^ ((1 : ℝ) / 3) *
              ρ ^ ((2 : ℝ) / 3) * ε ^ ((8 : ℝ) / 3)) +
          1 / (α * ρ ^ 3 * ε ^ 2)) ≤ (T : ℝ)) :
    let s₀ := batchInitState B_init g_init x₀
    let τ := motefVROptTau α ρ n ℓ σ ε
    let γ := motefVRConstCGam * α * ρ
    let lmb := motefVRConstCLmb * α ^ 2 * ρ ^ 6 * τ ^ 2 / (n : ℝ)
    let η := motefVRConstCEta * α * ρ ^ 3 * τ / ℓ
    let S := motefVRIter γ η lmb W Ch Cg g s₀
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, expectedGradSq gradF μ S t ≤ ε ^ 2 := by
  have hα₀ := hCh.alpha_pos; have hα₁ := hCh.alpha_le_one
  have hρ₀ := hW.rho_pos; have hρ₁ := hW.rho_le_one; have hℓ₀ := hMS.ell_pos
  have hτ₀ : 0 < motefVROptTau α ρ n ℓ σ ε := motefVROptTau_pos hα₀ hρ₀ hℓ₀ hε
  have hτ₁ : motefVROptTau α ρ n ℓ σ ε ≤ 1 := motefVROptTau_le_one α ρ n ℓ σ ε
  have hΨ₀ :
      let τ := motefVROptTau α ρ n ℓ σ ε
      let γ := motefVRConstCGam * α * ρ
      let lmb := motefVRConstCLmb * α ^ 2 * ρ ^ 6 * τ ^ 2 / (n : ℝ)
      let η := motefVRConstCEta * α * ρ ^ 3 * τ / ℓ
      let S := motefVRIter γ η lmb W Ch Cg g (batchInitState B_init g_init x₀)
      motefVRStdLyapunov f gradF fStar ℓ α ρ τ μ S 0 ≤
        3 * motefVRInitDelta0 f gradF fStar ℓ ρ x₀ := by
    dsimp only
    rw [motefVRStdLyapunov_zero_eq]
    exact motefVRStdLyapunov_batchInitState_le_three_mul hℓ₀ hα₀ hα₁ hρ₀ hρ₁ hτ₀ hτ₁
      hInit x₀ hB_init
  have hT_bound' :
      motefVRRateConst * ℓ * (3 * motefVRInitDelta0 f gradF fStar ℓ ρ x₀) *
        (σ / ((n : ℝ) * ε ^ 3) +
          σ ^ ((2 : ℝ) / 3) /
            ((n : ℝ) ^ ((2 : ℝ) / 3) * α ^ ((1 : ℝ) / 3) *
              ρ ^ ((2 : ℝ) / 3) * ε ^ ((8 : ℝ) / 3)) +
          1 / (α * ρ ^ 3 * ε ^ 2)) ≤ (T : ℝ) := by linarith
  exact motefVR_nonconvex_convergence_of_lyapunov_le hfStar hW hderiv hG hMS hCh hCg
    (stateMemLp_batchInitState hInit x₀) (avgCol_batchInitState_V_eq_M B_init g_init x₀)
    hε hΨ₀ hT hT_bound'

end BatchInitConvergence

end Papers.arxiv_2405_20114
