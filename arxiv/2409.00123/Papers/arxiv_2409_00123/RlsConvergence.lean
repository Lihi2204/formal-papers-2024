module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amin Rezaeizadeh and Silvia Mastellone, "Fast and Efficient Estimation of Resonant Modes: A Case
Study of Mechanical Drivelines", arXiv:2409.00123 (v1), https://arxiv.org/abs/2409.00123v1. Original
paper copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2409_00123/README.md. -/

public import Papers.arxiv_2409_00123.RecursiveLeastSquares
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Finite-Step Recovery and Information-Filter Convergence of Recursive Least Squares

This module proves finite-step exact parameter recovery and $O(1/N)$ positive-definite convergence
for the matrix Recursive Least Squares (RLS) recursion defined in
`Papers.arxiv_2409_00123.RecursiveLeastSquares`, proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

When $R = 0$, $P_0 \succ 0$, and the stacked regressor map $x \mapsto (H_k x)_{k < r}$ is
bijective, a single sweep over the $r$ noiseless frequency samples recovers the true parameter
vector $x_{\mathrm{true}}$ exactly from any initial estimate $\hat{x}_0$. When $P_0 \succ 0$ and
$R \succ 0$, each `rlsStep` preserves positive definiteness and executes the exact information
update $P_{n+1}^{-1} = P_n^{-1} + H^T R^{-1} H$ with invariant information vector
$P_n^{-1}(\hat{x}_n - x_{\mathrm{true}})$, yielding
$\|\hat{x}_N - x_{\mathrm{true}}\|_2^2 \le C / N$
across repeated sweeps whenever the stacked regressor map is injective.

## Main results

- `Papers.arxiv_2409_00123.rlsRun_zero_noise_estimate_eq_true`: exact finite-step noiseless
  parameter recovery from an arbitrary initial estimate when $R = 0$, $P_0 \succ 0$, and the
  stacked regressor map is bijective.
- `Papers.arxiv_2409_00123.rlsStep_covariance_posDef_and_inv`: preservation of positive
  definiteness and the exact information-matrix update $P_{n+1}^{-1} = P_n^{-1} + H^T R^{-1} H$.
- `Papers.arxiv_2409_00123.rlsStep_infoVec_eq_of_true`: invariance of the information vector
  $P_n^{-1}(\hat{x}_n - x_{\mathrm{true}})$ along noiseless RLS steps.
- `Papers.arxiv_2409_00123.rlsRun_posDef_error_norm_sq_le`: $O(1/N)$ squared estimation error
  bound under repeated noiseless sweeps when $P_0 \succ 0$, $R \succ 0$, and the stacked
  regressor map is injective.
- `Papers.arxiv_2409_00123.rlsRun_posDef_error_converges`: $\varepsilon$-$N_0$ convergence of
  the positive-definite RLS parameter estimate to $x_{\mathrm{true}}$.

## References

- Amin Rezaeizadeh and Silvia Mastellone, "Fast and Efficient Estimation of Resonant Modes: A Case
  Study of Mechanical Drivelines", `arXiv:2409.00123v1` (2024).
-/

public section

namespace Papers.arxiv_2409_00123

open Matrix

/-! ### Finite-Step Noiseless Recovery and Information-Filter Convergence -/

section Convergence

/-- Exact finite-step noiseless RLS recovery from an arbitrary prior estimate `x₀`: when `R = 0`,
`P₀` is positive definite, and the stacked linear map `fun x k ↦ H k *ᵥ x` is bijective, sweeping
through `List.ofFn (fun k : Fin r ↦ (H k *ᵥ xTrue, H k))` recovers `xTrue` exactly. -/
theorem rlsRun_zero_noise_estimate_eq_true
    {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (x₀ xTrue : n → ℝ) {P₀ : Matrix n n ℝ} (hP₀ : P₀.PosDef)
    {r : ℕ} (H : Fin r → Matrix m n ℝ)
    (hBij : Function.Bijective (fun (x : n → ℝ) (k : Fin r) ↦ H k *ᵥ x)) :
    (rlsRun ⟨x₀, P₀⟩ (0 : Matrix m m ℝ)
      (List.ofFn (fun k : Fin r ↦ (H k *ᵥ xTrue, H k)))).estimate = xTrue := by
  let samples : List ((m → ℝ) × Matrix m n ℝ) :=
    List.ofFn (fun k : Fin r ↦ (H k *ᵥ xTrue, H k))
  let s : ℕ → RlsState n := fun k ↦ rlsRun ⟨x₀, P₀⟩ (0 : Matrix m m ℝ) (samples.take k)
  have hP₀_inv : IsUnit P₀.det := (Matrix.isUnit_iff_isUnit_det _).mp hP₀.isUnit
  have hInv : ∀ k : ℕ, k ≤ r →
      (s k).covariance.PosSemidef ∧
      (∀ j : Fin r, j.1 < k → H j * (s k).covariance = 0) ∧
      (∀ j : Fin r, j.1 < k → H j *ᵥ ((s k).estimate - xTrue) = 0) ∧
      (∀ z : n → ℝ, (∀ j : Fin r, j.1 < k → H j *ᵥ z = 0) →
        (s k).covariance *ᵥ (P₀⁻¹ *ᵥ z) = z) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨hP₀.posSemidef, fun j hj ↦ (Nat.not_lt_zero _ hj).elim,
        fun j hj ↦ (Nat.not_lt_zero _ hj).elim, fun z _ ↦ ?_⟩
      change P₀ *ᵥ (P₀⁻¹ *ᵥ z) = z
      rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hP₀_inv, one_mulVec]
    | succ k ih =>
      intro hk_le
      have hk_lt : k < r := hk_le
      rcases ih (Nat.le_of_lt hk_lt) with ⟨hPk_psd, hHP_prev, hHx_prev, hPz_prev⟩
      let k' : Fin r := ⟨k, hk_lt⟩
      let Hk : Matrix m n ℝ := H k'
      have hLen : k < samples.length := by simpa [samples] using hk_lt
      have hs_succ : s (k + 1) = rlsStep (s k) (Hk *ᵥ xTrue) Hk 0 := by
        dsimp only [s]
        rw [List.take_add_one, List.getElem?_eq_getElem hLen]
        simp only [Option.toList_some, rlsRun_append, rlsRun_cons, rlsRun_nil]
        have hGet : samples[k] = (Hk *ᵥ xTrue, Hk) := by
          simp [samples, Hk, k']
        rw [hGet]
      let S : Matrix m m ℝ := rlsInnovationCov (s k).covariance Hk 0
      have hS_psd : S.PosSemidef := rlsInnovationCov_posSemidef hPk_psd PosSemidef.zero Hk
      have hS_pd : S.PosDef := by
        refine Matrix.PosDef.of_dotProduct_mulVec_pos hS_psd.isHermitian fun w hw ↦ ?_
        have hNonneg : 0 ≤ w ⬝ᵥ (S *ᵥ w) := by
          simpa [star_trivial] using hS_psd.dotProduct_mulVec_nonneg w
        rw [star_trivial]
        refine lt_of_le_of_ne' hNonneg fun hZero ↦ hw ?_
        have hQuadZero : (Hkᵀ *ᵥ w) ⬝ᵥ ((s k).covariance *ᵥ (Hkᵀ *ᵥ w)) = 0 := by
          have hDecomp : w ⬝ᵥ (S *ᵥ w) =
              (Hkᵀ *ᵥ w) ⬝ᵥ ((s k).covariance *ᵥ (Hkᵀ *ᵥ w)) := by
            dsimp only [S]
            rw [dotProduct_mulVec_rlsInnovationCov]
            simp
          rw [← hDecomp, hZero]
        have hPw : (s k).covariance *ᵥ (Hkᵀ *ᵥ w) = 0 := by
          have h := hPk_psd.dotProduct_mulVec_zero_iff (x := Hkᵀ *ᵥ w)
          rw [star_trivial] at h
          exact h.mp hQuadZero
        obtain ⟨z, hz⟩ := hBij.surjective (fun j : Fin r ↦ if j = k' then w else 0)
        have hz_prev : ∀ j : Fin r, j.1 < k → H j *ᵥ z = 0 := by
          intro j hj
          have hne : j ≠ k' := fun heq ↦ by
            have : j.1 = k := congrArg Fin.val heq
            omega
          have hjk := congrFun hz j
          simpa [hne] using hjk
        have hzk : Hk *ᵥ z = w := by
          have hjk := congrFun hz k'
          simpa [Hk] using hjk
        have hPz : (s k).covariance *ᵥ (P₀⁻¹ *ᵥ z) = z := hPz_prev z hz_prev
        have hww : w ⬝ᵥ w = 0 := by
          calc
            w ⬝ᵥ w = w ⬝ᵥ (Hk *ᵥ z) := by rw [hzk]
            _ = (w ᵥ* Hk) ⬝ᵥ z := dotProduct_mulVec w Hk z
            _ = (Hkᵀ *ᵥ w) ⬝ᵥ z := by rw [mulVec_transpose]
            _ = (Hkᵀ *ᵥ w) ⬝ᵥ ((s k).covariance *ᵥ (P₀⁻¹ *ᵥ z)) := by rw [hPz]
            _ = (P₀⁻¹ *ᵥ z) ⬝ᵥ ((s k).covariance *ᵥ (Hkᵀ *ᵥ w)) :=
              hPk_psd.isHermitian.isSymm.dotProduct_mulVec_comm
            _ = 0 := by rw [hPw, dotProduct_zero]
        exact dotProduct_self_eq_zero.mp hww
      have hS_inv : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det _).mp hS_pd.isUnit
      let K : Matrix n m ℝ := rlsGainMatrix (s k).covariance Hk 0
      have hK_opt : IsOptimalRlsGain (s k).covariance Hk 0 K :=
        isOptimalRlsGain_rlsGainMatrix (s k).covariance Hk 0 hS_inv
      have hP_succ : (s (k + 1)).covariance = (1 - K * Hk) * (s k).covariance := by
        rw [hs_succ, rlsStep_covariance]
        exact rlsCovarianceUpdate_eq_sub_of_isOptimalRlsGain hK_opt
      have hx_succ : (s (k + 1)).estimate - xTrue =
          (1 - K * Hk) *ᵥ ((s k).estimate - xTrue) := by
        rw [hs_succ, rlsStep_estimate]
        exact rlsEstimateUpdate_sub_true (s k).estimate xTrue K (Hk *ᵥ xTrue) Hk rfl
      have hHkK : Hk * K = 1 :=
        mul_rlsGainMatrix_zero_right (s k).covariance Hk hS_inv
      have hHk_proj : Hk * (1 - K * Hk) = 0 := by
        rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hHkK, Matrix.one_mul, sub_self]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hs_succ]
        exact rlsStep_covariance_posSemidef hPk_psd PosSemidef.zero _ _
      · intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj_lt | hj_eq
        · have hHjP : H j * (s k).covariance = 0 := hHP_prev j hj_lt
          have hHjK : H j * K = 0 := mul_rlsGainMatrix_eq_zero_of_mul_eq_zero hHjP
          rw [hP_succ, ← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
            hHjK, Matrix.zero_mul, sub_zero, hHjP]
        · have hjk : j = k' := Fin.ext hj_eq
          rw [hjk, hP_succ, ← Matrix.mul_assoc]
          change (Hk * (1 - K * Hk)) * (s k).covariance = 0
          rw [hHk_proj, Matrix.zero_mul]
      · intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj_lt | hj_eq
        · have hHjP : H j * (s k).covariance = 0 := hHP_prev j hj_lt
          have hHjK : H j * K = 0 := mul_rlsGainMatrix_eq_zero_of_mul_eq_zero hHjP
          have hHj_proj : H j * (1 - K * Hk) = H j := by
            rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hHjK, Matrix.zero_mul, sub_zero]
          rw [hx_succ, mulVec_mulVec, hHj_proj, hHx_prev j hj_lt]
        · have hjk : j = k' := Fin.ext hj_eq
          rw [hjk, hx_succ, mulVec_mulVec]
          change (Hk * (1 - K * Hk)) *ᵥ ((s k).estimate - xTrue) = 0
          rw [hHk_proj, zero_mulVec]
      · intro z hz
        have hz_prev : ∀ j : Fin r, j.1 < k → H j *ᵥ z = 0 :=
          fun j hj ↦ hz j (Nat.lt_succ_of_lt hj)
        have hzk : Hk *ᵥ z = 0 := hz k' (Nat.lt_succ_self k)
        rw [hP_succ, ← mulVec_mulVec, hPz_prev z hz_prev, sub_mulVec, one_mulVec, ← mulVec_mulVec,
          hzk, mulVec_zero, sub_zero]
  have hFinal := (hInv r le_rfl).2.2.1
  have hTake : samples.take r = samples := by
    have hLen : samples.length = r := List.length_ofFn
    simp [hLen]
  have hDiffZero : ∀ j : Fin r, H j *ᵥ ((s r).estimate - xTrue) = 0 :=
    fun j ↦ hFinal j j.2
  have hFunEq : (fun j : Fin r ↦ H j *ᵥ (s r).estimate) = (fun j : Fin r ↦ H j *ᵥ xTrue) := by
    funext j
    have hj := hDiffZero j
    rw [mulVec_sub, sub_eq_zero] at hj
    exact hj
  have hEst : (s r).estimate = xTrue := hBij.injective hFunEq
  simpa [s, hTake] using hEst

/-- Information-filter covariance identity for a single RLS step: when both `s.covariance` and `R`
are positive definite, `(rlsStep s z H R).covariance` remains positive definite and its inverse
satisfies the exact information update $P_{n+1}^{-1} = P_n^{-1} + H^T R^{-1} H$. -/
theorem rlsStep_covariance_posDef_and_inv
    {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {s : RlsState n} {R : Matrix m m ℝ}
    (hP : s.covariance.PosDef) (hR : R.PosDef) (z : m → ℝ) (H : Matrix m n ℝ) :
    (rlsStep s z H R).covariance.PosDef ∧
      (rlsStep s z H R).covariance⁻¹ = s.covariance⁻¹ + Hᵀ * R⁻¹ * H := by
  let P := s.covariance
  let S := rlsInnovationCov P H R
  have hS_pd : S.PosDef := rlsInnovationCov_posDef_of_posDef hP.posSemidef hR H
  have hS_inv : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det _).mp hS_pd.isUnit
  have hP_inv : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det _).mp hP.isUnit
  have hR_inv : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det _).mp hR.isUnit
  let P₁ := (rlsStep s z H R).covariance
  have hP₁_eq : P₁ = P - P * Hᵀ * S⁻¹ * H * P := by
    dsimp only [P₁]
    rw [rlsStep_covariance, rlsCovarianceUpdate_rlsGainMatrix_eq_sub_inv P H R hS_inv]
  have hHPHT : H * P * Hᵀ = S - R := rlsInnovationCov_sub_right P H R
  have hLeftInv : (P⁻¹ + Hᵀ * R⁻¹ * H) * P₁ = 1 := by
    rw [hP₁_eq, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub]
    have h1 : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hP_inv
    have h2 : P⁻¹ * (P * Hᵀ * S⁻¹ * H * P) = Hᵀ * S⁻¹ * H * P := by
      simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul P hP_inv, Matrix.one_mul]
    have h3 : (Hᵀ * R⁻¹ * H) * (P * Hᵀ * S⁻¹ * H * P) =
        Hᵀ * R⁻¹ * (H * P) - Hᵀ * S⁻¹ * H * P := by
      calc
        (Hᵀ * R⁻¹ * H) * (P * Hᵀ * S⁻¹ * H * P)
            = Hᵀ * R⁻¹ * (H * P * Hᵀ) * S⁻¹ * H * P := by simp only [Matrix.mul_assoc]
        _ = Hᵀ * R⁻¹ * (S - R) * S⁻¹ * H * P := by rw [hHPHT]
        _ = Hᵀ * (R⁻¹ * (S - R) * S⁻¹) * H * P := by simp only [Matrix.mul_assoc]
        _ = Hᵀ * (R⁻¹ * (S * S⁻¹) - R⁻¹ * (R * S⁻¹)) * H * P := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
        _ = Hᵀ * (R⁻¹ - S⁻¹) * H * P := by
          rw [Matrix.mul_nonsing_inv S hS_inv, Matrix.mul_one,
            ← Matrix.mul_assoc R⁻¹ R S⁻¹, Matrix.nonsing_inv_mul R hR_inv, Matrix.one_mul]
        _ = Hᵀ * R⁻¹ * (H * P) - Hᵀ * S⁻¹ * H * P := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    have h4 : (Hᵀ * R⁻¹ * H) * P = Hᵀ * R⁻¹ * (H * P) := by
      simp only [Matrix.mul_assoc]
    rw [h1, h2, h3, h4]
    abel
  have hInv : P₁⁻¹ = P⁻¹ + Hᵀ * R⁻¹ * H := Matrix.inv_eq_left_inv hLeftInv
  have hInfo_pd : (P⁻¹ + Hᵀ * R⁻¹ * H).PosDef := by
    refine hP.inv.add_posSemidef ?_
    rw [← conjTranspose_eq_transpose_of_trivial H]
    exact hR.inv.posSemidef.conjTranspose_mul_mul_same H
  have hP₁_pd : P₁.PosDef := Matrix.posDef_inv_iff.mp (hInv ▸ hInfo_pd)
  exact ⟨hP₁_pd, hInv⟩

/-- Exact information-vector invariance for a single noiseless RLS step: when `s.covariance` and
`R` are positive definite and `z = H *ᵥ xTrue`,
$$P_{n+1}^{-1} (\hat{x}_{n+1} - x_{\mathrm{true}}) = P_n^{-1} (\hat{x}_n - x_{\mathrm{true}}).$$ -/
theorem rlsStep_infoVec_eq_of_true
    {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {s : RlsState n} {R : Matrix m m ℝ}
    (hP : s.covariance.PosDef) (hR : R.PosDef)
    {xTrue : n → ℝ} {z : m → ℝ} (H : Matrix m n ℝ) (hz : z = H *ᵥ xTrue) :
    (rlsStep s z H R).covariance⁻¹ *ᵥ ((rlsStep s z H R).estimate - xTrue) =
      s.covariance⁻¹ *ᵥ (s.estimate - xTrue) := by
  have hP₁_pd : (rlsStep s z H R).covariance.PosDef :=
    (rlsStep_covariance_posDef_and_inv hP hR z H).1
  have hP₁_inv : IsUnit (rlsStep s z H R).covariance.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hP₁_pd.isUnit
  have hP_inv : IsUnit s.covariance.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hP.isUnit
  have hS_inv : IsUnit (rlsInnovationCov s.covariance H R).det :=
    isUnit_det_rlsInnovationCov_of_posDef hP.posSemidef hR H
  have hP₁_sub : (rlsStep s z H R).covariance =
      (1 - rlsGainMatrix s.covariance H R * H) * s.covariance := by
    rw [rlsStep_covariance]
    exact rlsCovarianceUpdate_rlsGainMatrix_eq_sub s.covariance H R hS_inv
  have hx₁_sub : (rlsStep s z H R).estimate - xTrue =
      (1 - rlsGainMatrix s.covariance H R * H) *ᵥ (s.estimate - xTrue) := by
    rw [rlsStep_estimate]
    exact rlsEstimateUpdate_sub_true s.estimate xTrue _ z H hz
  calc
    (rlsStep s z H R).covariance⁻¹ *ᵥ ((rlsStep s z H R).estimate - xTrue)
        = (rlsStep s z H R).covariance⁻¹ *ᵥ
            ((1 - rlsGainMatrix s.covariance H R * H) *ᵥ
              ((s.covariance * s.covariance⁻¹) *ᵥ (s.estimate - xTrue))) := by
          rw [hx₁_sub, Matrix.mul_nonsing_inv _ hP_inv, one_mulVec]
    _ = ((rlsStep s z H R).covariance⁻¹ * (rlsStep s z H R).covariance) *ᵥ
          (s.covariance⁻¹ *ᵥ (s.estimate - xTrue)) := by
        rw [hP₁_sub]
        simp only [← mulVec_mulVec]
    _ = s.covariance⁻¹ *ᵥ (s.estimate - xTrue) := by
        rw [Matrix.nonsing_inv_mul _ hP₁_inv, one_mulVec]

private theorem rlsRun_posDef_info_of_true
    {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {R : Matrix m m ℝ} (hR : R.PosDef) (xTrue : n → ℝ)
    (samples : List ((m → ℝ) × Matrix m n ℝ))
    (hSamples : ∀ sample ∈ samples, sample.1 = sample.2 *ᵥ xTrue) :
    ∀ {s₀ : RlsState n}, s₀.covariance.PosDef →
      (rlsRun s₀ R samples).covariance.PosDef ∧
      (rlsRun s₀ R samples).covariance⁻¹ =
        s₀.covariance⁻¹ + (samples.map (fun p ↦ p.2ᵀ * R⁻¹ * p.2)).sum ∧
      (rlsRun s₀ R samples).covariance⁻¹ *ᵥ ((rlsRun s₀ R samples).estimate - xTrue) =
        s₀.covariance⁻¹ *ᵥ (s₀.estimate - xTrue) := by
  induction samples with
  | nil =>
    intro s₀ hP
    simp [hP]
  | cons sample rest ih =>
    intro s₀ hP
    rw [rlsRun_cons]
    have hHead : sample.1 = sample.2 *ᵥ xTrue :=
      hSamples sample List.mem_cons_self
    have hTail : ∀ s ∈ rest, s.1 = s.2 *ᵥ xTrue :=
      fun s hs ↦ hSamples s (List.mem_cons_of_mem sample hs)
    have hStep := rlsStep_covariance_posDef_and_inv hP hR sample.1 sample.2
    have hVec := rlsStep_infoVec_eq_of_true hP hR sample.2 hHead
    rcases ih hTail hStep.1 with ⟨hRest_pd, hRest_inv, hRest_vec⟩
    refine ⟨hRest_pd, ?_, ?_⟩
    · rw [hRest_inv, hStep.2, List.map_cons, List.sum_cons, add_assoc]
    · rw [hRest_vec, hVec]

private theorem exists_pos_coercivity_of_injective
    {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    {R : Matrix m m ℝ} (hR : R.PosDef)
    {r : ℕ} (H : Fin r → Matrix m n ℝ)
    (hInj : Function.Injective (fun (x : n → ℝ) (k : Fin r) ↦ H k *ᵥ x)) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : n → ℝ,
      c * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((∑ k : Fin r, (H k)ᵀ * R⁻¹ * H k) *ᵥ v) := by
  classical
  by_cases hn : IsEmpty n
  · refine ⟨1, zero_lt_one, fun v ↦ ?_⟩
    have hv : v = 0 := Subsingleton.elim v 0
    simp [hv]
  · rw [not_isEmpty_iff] at hn
    let A : Matrix n n ℝ := ∑ k : Fin r, (H k)ᵀ * R⁻¹ * H k
    have hQuad_eq : ∀ v : n → ℝ,
        v ⬝ᵥ (A *ᵥ v) = ∑ k : Fin r, (H k *ᵥ v) ⬝ᵥ (R⁻¹ *ᵥ (H k *ᵥ v)) := by
      intro v
      dsimp only [A]
      rw [Matrix.sum_mulVec, dotProduct_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← mulVec_mulVec]
    have hA_psd : A.PosSemidef := by
      refine posSemidef_sum Finset.univ fun k _ ↦ ?_
      rw [← conjTranspose_eq_transpose_of_trivial (H k)]
      exact hR.inv.posSemidef.conjTranspose_mul_mul_same (H k)
    have hA_pd : A.PosDef := by
      refine Matrix.PosDef.of_dotProduct_mulVec_pos hA_psd.isHermitian fun v hv ↦ ?_
      rw [star_trivial, hQuad_eq v]
      have hNonneg : ∀ k ∈ (Finset.univ : Finset (Fin r)),
          0 ≤ (H k *ᵥ v) ⬝ᵥ (R⁻¹ *ᵥ (H k *ᵥ v)) := by
        intro k _
        simpa [star_trivial] using hR.inv.posSemidef.dotProduct_mulVec_nonneg (H k *ᵥ v)
      have hEx : ∃ k₀ ∈ (Finset.univ : Finset (Fin r)),
          0 < (H k₀ *ᵥ v) ⬝ᵥ (R⁻¹ *ᵥ (H k₀ *ᵥ v)) := by
        by_contra hAll
        push Not at hAll
        have hFunZero : (fun k : Fin r ↦ H k *ᵥ v) = (fun k : Fin r ↦ H k *ᵥ 0) := by
          funext k
          have hle : (H k *ᵥ v) ⬝ᵥ (R⁻¹ *ᵥ (H k *ᵥ v)) ≤ 0 := hAll k (Finset.mem_univ k)
          have hge : 0 ≤ (H k *ᵥ v) ⬝ᵥ (R⁻¹ *ᵥ (H k *ᵥ v)) := hNonneg k (Finset.mem_univ k)
          have heq : (H k *ᵥ v) ⬝ᵥ (R⁻¹ *ᵥ (H k *ᵥ v)) = 0 := le_antisymm hle hge
          have hk0 : H k *ᵥ v = 0 := by
            by_contra hne
            have hpos := hR.inv.dotProduct_mulVec_pos hne
            rw [star_trivial] at hpos
            linarith
          rw [hk0, mulVec_zero]
        exact hv (hInj hFunZero)
      exact Finset.sum_pos' hNonneg hEx
    let sphere : Set (n → ℝ) := {v | v ⬝ᵥ v = 1}
    have hSphere_ne : sphere.Nonempty := by
      obtain ⟨i₀⟩ := hn
      refine ⟨Pi.single i₀ (1 : ℝ), ?_⟩
      simp [sphere]
    have hSphere_sub : sphere ⊆ Set.pi Set.univ (fun _ : n ↦ Set.Icc (-1 : ℝ) 1) := by
      intro v hv i _
      have hle : v i * v i ≤ v ⬝ᵥ v :=
        Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (v j)) (Finset.mem_univ i)
      have hv_eq : v ⬝ᵥ v = 1 := hv
      have hsq : v i * v i ≤ 1 := hle.trans_eq hv_eq
      constructor <;> nlinarith [sq_nonneg (v i + 1), sq_nonneg (v i - 1)]
    have hDotCont : Continuous (fun v : n → ℝ ↦ v ⬝ᵥ v) := by
      unfold dotProduct
      exact continuous_finsetSum Finset.univ fun i _ ↦
        (continuous_apply i).mul (continuous_apply i)
    have hSphere_closed : IsClosed sphere := isClosed_singleton.preimage hDotCont
    have hSphere_compact : IsCompact sphere :=
      IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ ↦ isCompact_Icc)
        hSphere_closed hSphere_sub
    let q : (n → ℝ) → ℝ := fun v ↦ v ⬝ᵥ (A *ᵥ v)
    have hq_cont : Continuous q := by
      dsimp only [q]
      unfold dotProduct mulVec
      exact continuous_finsetSum Finset.univ fun i _ ↦
        (continuous_apply i).mul
          (continuous_finsetSum Finset.univ fun j _ ↦ continuous_const.mul (continuous_apply j))
    obtain ⟨v₀, hv₀_mem, hv₀_min⟩ :=
      hSphere_compact.exists_isMinOn hSphere_ne hq_cont.continuousOn
    have hv₀_ne : v₀ ≠ 0 := by
      intro hzero
      have : v₀ ⬝ᵥ v₀ = 1 := hv₀_mem
      simp [hzero] at this
    have hc_pos : 0 < q v₀ := by
      have hpos := hA_pd.dotProduct_mulVec_pos hv₀_ne
      rwa [star_trivial] at hpos
    refine ⟨q v₀, hc_pos, fun v ↦ ?_⟩
    by_cases hv : v = 0
    · simp [hv, q]
    · have hvv_pos : 0 < v ⬝ᵥ v := by
        have hpos : 0 < star v ⬝ᵥ v := dotProduct_star_self_pos_iff.mpr hv
        rwa [star_trivial] at hpos
      let t : ℝ := Real.sqrt (v ⬝ᵥ v)
      have ht_pos : 0 < t := Real.sqrt_pos.mpr hvv_pos
      have ht_sq : t ^ 2 = v ⬝ᵥ v := Real.sq_sqrt hvv_pos.le
      let u : n → ℝ := t⁻¹ • v
      have hu_mem : u ∈ sphere := by
        change u ⬝ᵥ u = 1
        dsimp only [u]
        rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
          ← mul_assoc, ← mul_inv, ← sq, ht_sq, inv_mul_cancel₀ hvv_pos.ne']
      have hmin : q v₀ ≤ q u := hv₀_min hu_mem
      have hqu : q u = (v ⬝ᵥ v)⁻¹ * q v := by
        dsimp only [q, u]
        rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
          ← mul_assoc, ← mul_inv, ← sq, ht_sq]
      rw [hqu] at hmin
      have hmul := mul_le_mul_of_nonneg_right hmin hvv_pos.le
      rw [mul_right_comm, inv_mul_cancel₀ hvv_pos.ne', one_mul] at hmul
      exact hmul

/-- $O(1/N)$ convergence bound for positive-definite RLS under repeated noiseless sweeps:
if `P₀.PosDef`, `R.PosDef`, and the stacked batch regressor `fun x k ↦ H k *ᵥ x` is injective,
then there exists `C ≥ 0` such that repeating the batch `N ≥ 1` times yields
$\|\hat{x}_N - x_{\mathrm{true}}\|_2^2 \le C / N$. -/
theorem rlsRun_posDef_error_norm_sq_le
    {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (x₀ xTrue : n → ℝ) {P₀ : Matrix n n ℝ} (hP₀ : P₀.PosDef)
    {R : Matrix m m ℝ} (hR : R.PosDef)
    {r : ℕ} (H : Fin r → Matrix m n ℝ)
    (hInj : Function.Injective (fun (x : n → ℝ) (k : Fin r) ↦ H k *ᵥ x)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
      let sN := rlsRun ⟨x₀, P₀⟩ R
        (List.replicate N (List.ofFn (fun k : Fin r ↦ (H k *ᵥ xTrue, H k)))).flatten
      (sN.estimate - xTrue) ⬝ᵥ (sN.estimate - xTrue) ≤ C / (N : ℝ) := by
  obtain ⟨c, hc_pos, hc_bound⟩ := exists_pos_coercivity_of_injective hR H hInj
  let b : n → ℝ := P₀⁻¹ *ᵥ (x₀ - xTrue)
  have hbb : 0 ≤ b ⬝ᵥ b := by
    simpa [star_trivial] using dotProduct_star_self_nonneg b
  refine ⟨(b ⬝ᵥ b) / c ^ 2, div_nonneg hbb (sq_nonneg c), fun N hN ↦ ?_⟩
  let batch : List ((m → ℝ) × Matrix m n ℝ) :=
    List.ofFn (fun k : Fin r ↦ (H k *ᵥ xTrue, H k))
  let samples : List ((m → ℝ) × Matrix m n ℝ) := (List.replicate N batch).flatten
  have hSamples : ∀ sample ∈ samples, sample.1 = sample.2 *ᵥ xTrue := by
    intro sample hs
    rw [List.mem_flatten] at hs
    rcases hs with ⟨l, hl_rep, hl_mem⟩
    rw [List.mem_replicate] at hl_rep
    rw [hl_rep.2] at hl_mem
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hl_mem
    rfl
  obtain ⟨_, hPN_inv, hVec⟩ :=
    rlsRun_posDef_info_of_true hR xTrue samples hSamples (s₀ := ⟨x₀, P₀⟩) hP₀
  let sN := rlsRun ⟨x₀, P₀⟩ R samples
  let e : n → ℝ := sN.estimate - xTrue
  let A : Matrix n n ℝ := ∑ k : Fin r, (H k)ᵀ * R⁻¹ * H k
  have hBatchSum : (batch.map (fun p ↦ p.2ᵀ * R⁻¹ * p.2)).sum = A := by
    dsimp only [batch, A]
    rw [List.map_ofFn, List.sum_ofFn]
    rfl
  have hSamplesSum : (samples.map (fun p ↦ p.2ᵀ * R⁻¹ * p.2)).sum = (N : ℝ) • A := by
    dsimp only [samples]
    rw [List.map_flatten, List.map_replicate, List.sum_flatten, List.map_replicate,
      List.sum_replicate, hBatchSum, ← Nat.cast_smul_eq_nsmul ℝ]
  have hPN_eq : sN.covariance⁻¹ = P₀⁻¹ + (N : ℝ) • A := by
    change (rlsRun ⟨x₀, P₀⟩ R samples).covariance⁻¹ = P₀⁻¹ + (N : ℝ) • A
    rw [hPN_inv, hSamplesSum]
  have hQuad_lb : (N : ℝ) * c * (e ⬝ᵥ e) ≤ e ⬝ᵥ b := by
    have hEq : e ⬝ᵥ b = e ⬝ᵥ (P₀⁻¹ *ᵥ e) + (N : ℝ) * (e ⬝ᵥ (A *ᵥ e)) := by
      have hb_eq : b = sN.covariance⁻¹ *ᵥ e := hVec.symm
      rw [hb_eq, hPN_eq, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hP₀_nn : 0 ≤ e ⬝ᵥ (P₀⁻¹ *ᵥ e) := by
      simpa [star_trivial] using hP₀.inv.posSemidef.dotProduct_mulVec_nonneg e
    have hN_nn : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
    have hA_lb := hc_bound e
    nlinarith
  have hee_nn : 0 ≤ e ⬝ᵥ e := by
    simpa [star_trivial] using dotProduct_star_self_nonneg e
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  change e ⬝ᵥ e ≤ ((b ⬝ᵥ b) / c ^ 2) / (N : ℝ)
  by_cases hee0 : e ⬝ᵥ e = 0
  · rw [hee0]
    exact div_nonneg (div_nonneg (by simpa [star_trivial] using dotProduct_star_self_nonneg b)
      (sq_nonneg c)) hN_pos.le
  · have hee_pos : 0 < e ⬝ᵥ e := lt_of_le_of_ne hee_nn (Ne.symm hee0)
    have hCS : (e ⬝ᵥ b) ^ 2 ≤ (e ⬝ᵥ e) * (b ⬝ᵥ b) := by
      simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ e b
    have hSq : ((N : ℝ) * c * (e ⬝ᵥ e)) ^ 2 ≤ (e ⬝ᵥ e) * (b ⬝ᵥ b) := by
      have hLHS_nn : 0 ≤ (N : ℝ) * c * (e ⬝ᵥ e) := by positivity
      exact (pow_le_pow_left₀ hLHS_nn hQuad_lb 2).trans hCS
    have hFactor : ((N : ℝ) * c) ^ 2 * (e ⬝ᵥ e) ≤ b ⬝ᵥ b := by
      have hMul : ((N : ℝ) * c) ^ 2 * (e ⬝ᵥ e) * (e ⬝ᵥ e) ≤ (b ⬝ᵥ b) * (e ⬝ᵥ e) := by
        nlinarith [hSq]
      exact le_of_mul_le_mul_right hMul hee_pos
    have hDen_pos : 0 < ((N : ℝ) * c) ^ 2 := sq_pos_of_pos (mul_pos hN_pos hc_pos)
    have hBound2 : e ⬝ᵥ e ≤ (b ⬝ᵥ b) / ((N : ℝ) * c) ^ 2 :=
      (le_div_iff₀' hDen_pos).mpr hFactor
    have hN_ge_one : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hDiv_le : (b ⬝ᵥ b) / ((N : ℝ) * c) ^ 2 ≤ ((b ⬝ᵥ b) / c ^ 2) / (N : ℝ) := by
      have hbb_nn : 0 ≤ b ⬝ᵥ b := by
        simpa [star_trivial] using dotProduct_star_self_nonneg b
      have hEq1 : (b ⬝ᵥ b) / ((N : ℝ) * c) ^ 2 = ((b ⬝ᵥ b) / c ^ 2) / (N : ℝ) ^ 2 := by
        field_simp [hc_pos.ne', hN_pos.ne']
      rw [hEq1]
      exact div_le_div_of_nonneg_left (div_nonneg hbb_nn (sq_nonneg c)) hN_pos
        (by nlinarith [hN_ge_one])
    exact hBound2.trans hDiv_le

/-- Convergence of the positive-definite RLS parameter estimate to `xTrue` under repeated
noiseless sweeps: for every `ε > 0`, there exists `N₀` such that for all `N ≥ N₀`, the squared
estimation error after `N` sweeps is strictly less than `ε`. -/
theorem rlsRun_posDef_error_converges
    {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (x₀ xTrue : n → ℝ) {P₀ : Matrix n n ℝ} (hP₀ : P₀.PosDef)
    {R : Matrix m m ℝ} (hR : R.PosDef)
    {r : ℕ} (H : Fin r → Matrix m n ℝ)
    (hInj : Function.Injective (fun (x : n → ℝ) (k : Fin r) ↦ H k *ᵥ x)) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      let sN := rlsRun ⟨x₀, P₀⟩ R
        (List.replicate N (List.ofFn (fun k : Fin r ↦ (H k *ᵥ xTrue, H k)))).flatten
      (sN.estimate - xTrue) ⬝ᵥ (sN.estimate - xTrue) < ε := by
  obtain ⟨C, hC_nn, hC_bound⟩ := rlsRun_posDef_error_norm_sq_le x₀ xTrue hP₀ hR H hInj
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (C / ε)
  refine ⟨max 1 M, fun N hN ↦ ?_⟩
  have hN_ge_one : 1 ≤ N := (le_max_left 1 M).trans hN
  have hN_ge_M : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_max_right 1 M).trans hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hLe := hC_bound N hN_ge_one
  have hDiv_lt : C / (N : ℝ) < ε := by
    rw [div_lt_iff₀ hN_pos]
    have hCM : C < (M : ℝ) * ε := (div_lt_iff₀ hε).mp hM
    nlinarith [hN_ge_M]
  exact hLe.trans_lt hDiv_lt

end Convergence

end Papers.arxiv_2409_00123
