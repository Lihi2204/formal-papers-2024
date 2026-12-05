module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nadhir Ben Rached, Håkon Hoel, and Johannes Vincent Meo, "A Fast and Accurate Numerical Method for
the Left Tail of Sums of Independent Random Variables", arXiv:2405.01465 (v1),
https://arxiv.org/abs/2405.01465. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2405_01465.FFTConvergenceAndCost

/-!
# Non-Vacuity Witnesses and Source-Discrepancy Counterexamples

This module provides unconditional joint-hypothesis non-vacuity witnesses for Lemma 3
(`singelFFTConvBound`), Lemma 4 (`roundingErrorFftBasedConv`), Theorem 3
(`roundingErrorFFT_explicit`), and Equation (16) (`costVsError`), together with machine-checked
counterexamples for items 4--5 in `Papers/arxiv_2405_01465/README.md` (`## Formalization Notes`).

## Main declarations

- `Papers.arxiv_2405_01465.exists_singelFFTConvBound_witness`,
  `Papers.arxiv_2405_01465.exists_roundingErrorFftBasedConv_witness`,
  `Papers.arxiv_2405_01465.exists_roundingErrorFFT_witness`,
  `Papers.arxiv_2405_01465.exists_costVsError_witness`: Unconditional joint non-vacuity
  witnesses for the FFT-based convolution error and cost-vs.-error theorems.
- `Papers.arxiv_2405_01465.erratum_fft_power_of_two_wraparound`,
  `Papers.arxiv_2405_01465.erratum_discreteConv_l1_step_factor`,
  `Papers.arxiv_2405_01465.erratum_thm3_missing_gamma_factor`,
  `Papers.arxiv_2405_01465.erratum_eq16_missing_factor_four`: Machine-checked counterexamples
  for the FFT zero-padding, $\ell^1$ step-factor, Theorem 3 $\gamma$-factor, and Equation (16)
  factor-$4$ adjustments.
-/

public section

namespace Papers.arxiv_2405_01465

open scoped BigOperators

private lemma sq_mem_c0Space_one : (fun x : ℝ ↦ x ^ 2) ∈ c0Space 1 1 := by
  refine mem_c0Space_of_contDiff one_pos (by fun_prop) fun k hk ↦ ?_
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · simp
  · rw [iteratedDeriv_one]; simp

private lemma iteratedCausalConv_sq_two (x : ℝ) :
    iteratedCausalConv (fun t : ℝ ↦ t ^ 2) 2 x = x ^ 5 / 30 := by
  rw [iteratedCausalConv_two, causalConv_apply]
  let F : ℝ → ℝ := fun y ↦
    (1 / 3 : ℝ) * x ^ 2 * y ^ 3 - (1 / 2 : ℝ) * x * y ^ 4 + (1 / 5 : ℝ) * y ^ 5
  have hderiv : ∀ y ∈ Set.uIcc 0 x, HasDerivAt F (y ^ 2 * (x - y) ^ 2) y := fun y _ ↦ by
    have h1 := ((hasDerivAt_pow 3 y).const_mul ((1 / 3 : ℝ) * x ^ 2)).congr_deriv
      (by ring : (1 / 3 : ℝ) * x ^ 2 * (3 * y ^ 2) = x ^ 2 * y ^ 2)
    have h2 := ((hasDerivAt_pow 4 y).const_mul ((1 / 2 : ℝ) * x)).congr_deriv
      (by ring : (1 / 2 : ℝ) * x * (4 * y ^ 3) = 2 * x * y ^ 3)
    have h3 := ((hasDerivAt_pow 5 y).const_mul (1 / 5 : ℝ)).congr_deriv
      (by ring : (1 / 5 : ℝ) * (5 * y ^ 4) = y ^ 4)
    exact ((h1.sub h2).add h3).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun y : ℝ ↦ y ^ 2 * (x - y) ^ 2).intervalIntegrable 0 x)]
  dsimp [F]; ring

private lemma failureProb_sq_four_one_pos :
    0 < failureProb (fun x : ℝ ↦ x ^ 2) 4 1 := by
  have h2_pos : ∀ x : ℝ, 0 < x → 0 < iteratedCausalConv (fun t : ℝ ↦ t ^ 2) 2 x := fun x hx ↦ by
    rw [iteratedCausalConv_sq_two]; positivity
  have h2_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ iteratedCausalConv (fun t : ℝ ↦ t ^ 2) 2 x := fun x hx ↦ by
    rw [iteratedCausalConv_sq_two]; positivity
  have h4_pos : ∀ x : ℝ, 0 < x → 0 < iteratedCausalConv (fun t : ℝ ↦ t ^ 2) 4 x := fun x hx ↦ by
    have h4 := iteratedCausalConv_add (by fun_prop : Continuous fun t : ℝ ↦ t ^ 2)
      (by decide : 1 ≤ 2) (by decide : 1 ≤ 2) x
    rw [show (4 : ℕ) = 2 + 2 by decide, h4, causalConv_apply]
    refine intervalIntegral.integral_pos hx
      ((continuous_iteratedCausalConv (by fun_prop : Continuous fun t : ℝ ↦ t ^ 2) 2).mul
        ((continuous_iteratedCausalConv (by fun_prop : Continuous fun t : ℝ ↦ t ^ 2) 2).comp
          (continuous_const.sub continuous_id))).continuousOn
      (fun y hy ↦ mul_nonneg (h2_nonneg y hy.1.le) (h2_nonneg (x - y) (sub_nonneg.mpr hy.2)))
      ⟨x / 2, ⟨by linarith, by linarith⟩,
        mul_pos (h2_pos (x / 2) (by linarith)) (h2_pos (x - x / 2) (by linarith))⟩
  rw [failureProb_apply]
  exact intervalIntegral.integral_pos zero_lt_one
    (continuous_iteratedCausalConv (by fun_prop : Continuous fun t : ℝ ↦ t ^ 2) 4).continuousOn
    (fun x hx ↦ (h4_pos x hx.1).le) ⟨1 / 2, ⟨by norm_num, by norm_num⟩,
      h4_pos (1 / 2) (by norm_num)⟩

/-- Non-vacuity witness for Lemma 3 (`singelFFTConvBound` in `FFTRounding.lean`). -/
theorem exists_singelFFTConvBound_witness :
    ∃ (c_delta h : ℝ) (q : ℕ → ℝ) (N k : ℕ) (h2Nk : 2 * N < 2 ^ k),
      N = 2 ∧ k = 3 ∧ h = 1 / 2 ∧ c_delta = 1 ∧ q ≠ 0 ∧
      0 ≤ c_delta ∧ 0 < h ∧ (∀ i ≤ N, 0 ≤ q i) ∧
      ∃ c > 0, ∃ (ε : ℝ) (q_hat q2_hat : ℕ → ℝ),
        0 < ε ∧ 13 * (k : ℝ) * ε ≤ 1 ∧
        (∀ i ≤ N, |q_hat i - q i| ≤ c_delta * ε * q i) ∧
        IsFloatFFTConvStep ε h q_hat N k h2Nk q2_hat ∧
        0 < discreteConv h q q 0 ∧
        ∀ j ≤ N,
          |q2_hat j - discreteConv h q q j| ≤
            2 * h * (c_delta + 9 * (k : ℝ)) * ε * (∑ i ∈ Finset.range (N + 1), q i) ^ 2 +
              c * h * ε ^ 2 := by
  let c_delta : ℝ := 1; let h : ℝ := 1 / 2; let q : ℕ → ℝ := fun _ ↦ 1
  let N : ℕ := 2; let k : ℕ := 3
  have h2Nk : 2 * N < 2 ^ k := by decide
  obtain ⟨c, hc_pos, hspec⟩ :=
    singelFFTConvBound (c_delta := c_delta) (h := h) (q := q) h2Nk zero_le_one
      (by dsimp [h]; norm_num) (fun _ _ ↦ zero_le_one)
  let ε : ℝ := (2 : ℝ)⁻¹ ^ 53
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hkε : 13 * (k : ℝ) * ε ≤ 1 := by dsimp [k, ε]; norm_num
  have hconv0 : 0 < discreteConv h q q 0 := by
    simp only [discreteConv_apply, q, mul_one, h]; norm_num
  have hq_err : ∀ i ≤ N, |q i - q i| ≤ c_delta * ε * q i := fun i _ ↦ by
    simp only [sub_self, abs_zero]; positivity
  have hstep := isFloatFFTConvStep_exact hε_pos.le h q h2Nk
  exact ⟨c_delta, h, q, N, k, h2Nk, rfl, rfl, rfl, rfl,
    (fun h0 ↦ by simpa [q] using congr_fun h0 0),
    zero_le_one, (by dsimp [h]; norm_num), (fun _ _ ↦ zero_le_one),
    c, hc_pos, ε, q, discreteConv h q q, hε_pos, hkε, hq_err, hstep, hconv0,
    fun j hj ↦ hspec hε_pos.le hkε hq_err hstep j hj⟩

/-- Non-vacuity witness for Lemma 4 (`roundingErrorFftBasedConv`). -/
theorem exists_roundingErrorFftBasedConv_witness :
    ∃ (m r : ℕ) (γ : ℝ) (fBar : ℕ → ℝ),
      m = 2 ∧ r = 4 ∧ γ = 1 ∧ fBar ≠ 0 ∧
      2 ≤ m ∧ 2 * m ≤ r ∧ 0 < γ ∧ meshStep γ (2 ^ r) ≤ 1 ∧
      (∀ j ≤ 2 ^ r, 0 ≤ fBar j) ∧
      ∃ c_ho > 0, ∃ (ε : ℝ) (u_hat : ℕ → ℝ),
        0 < ε ∧ 13 * ((Nat.clog 2 (2 ^ r + 1) + 1 : ℕ) : ℝ) * ε ≤ 1 ∧
        IsFloatFFTBinaryDoublingConv ε (meshStep γ (2 ^ r)) fBar (2 ^ r)
          (Nat.clog 2 (2 ^ r + 1) + 1) (two_mul_two_pow_lt_two_pow_clog_succ r) m u_hat ∧
        0 < binaryDoublingConv (meshStep γ (2 ^ r)) fBar m 0 ∧
        ∀ j ≤ 2 ^ r,
          |u_hat j - binaryDoublingConv (meshStep γ (2 ^ r)) fBar m j| ≤
            18 * meshStep γ (2 ^ r) * max 1 γ * Real.logb 2 ((2 ^ m * 2 ^ r : ℕ) : ℝ) *
              Real.logb 2 ((2 ^ m : ℕ) : ℝ) * ε *
              (∑ i ∈ Finset.range (2 ^ r + 1), fBar i) ^ (2 ^ m) +
            c_ho * ε ^ 2 := by
  let m : ℕ := 2; let r : ℕ := 4; let γ : ℝ := 1; let fBar : ℕ → ℝ := fun _ ↦ 1
  have hh1 : meshStep γ (2 ^ r) ≤ 1 := by simp [meshStep_def, γ, r]; norm_num
  obtain ⟨c_ho, hc_ho_pos, hlem4⟩ :=
    roundingErrorFftBasedConv (m := m) (r := r) (by decide) (by decide) one_pos hh1
      (fun _ _ ↦ zero_le_one)
  let ε : ℝ := (2 : ℝ)⁻¹ ^ 53
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hkε : 13 * ((Nat.clog 2 (2 ^ r + 1) + 1 : ℕ) : ℝ) * ε ≤ 1 := by
    rw [show Nat.clog 2 (2 ^ r + 1) + 1 = 6 by decide]; dsimp [ε]; norm_num
  have hbd := isFloatFFTBinaryDoublingConv_exact hε_pos.le (meshStep γ (2 ^ r)) fBar
    (two_mul_two_pow_lt_two_pow_clog_succ r) m
  have hpos0 : 0 < binaryDoublingConv (meshStep γ (2 ^ r)) fBar m 0 := by
    simp [m, r, γ, fBar, binaryDoublingConv_succ, binaryDoublingConv_zero, discreteConv_apply,
      meshStep_def]
  exact ⟨m, r, γ, fBar, rfl, rfl, rfl, (fun h0 ↦ by simpa [fBar] using congr_fun h0 0),
    (by decide), (by decide), one_pos, hh1, (fun _ _ ↦ zero_le_one),
    c_ho, hc_ho_pos, ε, binaryDoublingConv (meshStep γ (2 ^ r)) fBar m, hε_pos, hkε,
    hbd, hpos0, fun j hj ↦ hlem4 hε_pos.le hkε hbd j hj⟩

/-- Non-vacuity witness for Theorem 3 (`roundingErrorFFT_explicit`). -/
theorem exists_roundingErrorFFT_witness :
    ∃ (p d : ℕ) (γ : ℝ) (f : ℝ → ℝ) (m r : ℕ),
      p = 1 ∧ d = 1 ∧ γ = 1 ∧ f = (fun x : ℝ ↦ x ^ 2) ∧ m = 2 ∧ r = 4 ∧
      1 ≤ p ∧ 1 ≤ d ∧ closedNewtonCotesOrder d ≤ 2 * p ∧ 0 < γ ∧
      (∀ l : Fin (d + 1), 0 ≤ (Quadrature.closedNewtonCotesRule d).weights l) ∧
      f ∈ c0Space p γ ∧ (∀ x ∈ Set.Icc 0 γ, 0 ≤ f x) ∧
      2 ≤ m ∧ 2 * m ≤ r ∧ d ∣ 2 ^ r ∧ meshStep γ (2 ^ r) ≤ 1 ∧
      0 < failureProb f (2 ^ m) γ ∧
      ∃ c_ho > 0, ∃ (ε : ℝ) (u_hat : ℕ → ℝ),
        0 < ε ∧ 13 * ((Nat.clog 2 (2 ^ r + 1) + 1 : ℕ) : ℝ) * ε ≤ 1 ∧
        IsFloatFFTBinaryDoublingConv ε (meshStep γ (2 ^ r)) (sampleOnMesh f γ (2 ^ r)) (2 ^ r)
          (Nat.clog 2 (2 ^ r + 1) + 1) (two_mul_two_pow_lt_two_pow_clog_succ r) m u_hat ∧
        |(∑ j ∈ Finset.range (2 ^ r + 1),
            compositeClosedNewtonCotesWeight d γ (2 ^ r) j * u_hat j) -
            failureProb f (2 ^ m) γ| ≤
          γ * trapezoidalConvC1 p γ * convErrorC2Bar f p γ (2 ^ r) (2 ^ m) *
            ((2 ^ r : ℕ) : ℝ) ^ (-(2 * p : ℤ)) +
          closedNewtonCotesErrorConst d γ *
            maxIteratedCausalConvDeriv f (closedNewtonCotesOrder d) (2 ^ m) γ *
            ((2 ^ r : ℕ) : ℝ) ^ (-(closedNewtonCotesOrder d : ℤ)) +
          γ * (18 * meshStep γ (2 ^ r) * max 1 γ * Real.logb 2 ((2 ^ m * 2 ^ r : ℕ) : ℝ) *
            Real.logb 2 ((2 ^ m : ℕ) : ℝ) * ε *
            (∑ i ∈ Finset.range (2 ^ r + 1), sampleOnMesh f γ (2 ^ r) i) ^ (2 ^ m) +
            c_ho * ε ^ 2) := by
  let p : ℕ := 1; let d : ℕ := 1; let γ : ℝ := 1
  let f : ℝ → ℝ := fun x ↦ x ^ 2; let m : ℕ := 2; let r : ℕ := 4
  have hr : closedNewtonCotesOrder d ≤ 2 * p := by simp [d, p]
  have hh1 : meshStep γ (2 ^ r) ≤ 1 := by simp [meshStep_def, γ, r]; norm_num
  obtain ⟨c_ho, hc_ho_pos, hthm3⟩ :=
    roundingErrorFFT_explicit le_rfl le_rfl hr one_pos closedNewtonCotesRule_weights_nonneg_one
      sq_mem_c0Space_one (fun x _ ↦ sq_nonneg x) (by decide : 2 ≤ m) (by decide : 2 * m ≤ r)
      (one_dvd _) hh1
  let ε : ℝ := (2 : ℝ)⁻¹ ^ 53
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hkε : 13 * ((Nat.clog 2 (2 ^ r + 1) + 1 : ℕ) : ℝ) * ε ≤ 1 := by
    rw [show Nat.clog 2 (2 ^ r + 1) + 1 = 6 by decide]; dsimp [ε]; norm_num
  have hbd := isFloatFFTBinaryDoublingConv_exact hε_pos.le (meshStep γ (2 ^ r))
    (sampleOnMesh f γ (2 ^ r)) (two_mul_two_pow_lt_two_pow_clog_succ r) m
  exact ⟨p, d, γ, f, m, r, rfl, rfl, rfl, rfl, rfl, rfl,
    le_rfl, le_rfl, hr, one_pos, closedNewtonCotesRule_weights_nonneg_one,
    sq_mem_c0Space_one, (fun x _ ↦ sq_nonneg x), (by decide), (by decide), one_dvd _, hh1,
    failureProb_sq_four_one_pos, c_ho, hc_ho_pos, ε,
    binaryDoublingConv (meshStep γ (2 ^ r)) (sampleOnMesh f γ (2 ^ r)) m, hε_pos, hkε, hbd,
    hthm3 hε_pos.le hkε hbd⟩

/-- Non-vacuity witness for Equation (16) (`costVsError`) with
$0 < \mathrm{failureProb}\;f\;n\;\gamma$. -/
theorem exists_costVsError_witness :
    ∃ (p d : ℕ) (γ : ℝ) (f : ℝ → ℝ) (m r : ℕ),
      p = 1 ∧ d = 1 ∧ γ = 1 ∧ f = (fun x : ℝ ↦ x ^ 2) ∧ m = 2 ∧ r = 10 ∧
      1 ≤ p ∧ 1 ≤ d ∧ closedNewtonCotesOrder d ≤ 2 * p ∧ 0 < γ ∧
      (∀ l : Fin (d + 1), 0 ≤ (Quadrature.closedNewtonCotesRule d).weights l) ∧
      f ∈ c0Space p γ ∧ (∀ x ∈ Set.Icc 0 γ, 0 ≤ f x) ∧
      2 ≤ m ∧ 2 * m ≤ r ∧ 1024 ≤ 2 ^ r ∧ d ∣ 2 ^ r ∧ meshStep γ (2 ^ r) ≤ 1 ∧
      0 < failureProb f (2 ^ m) γ ∧
      ∃ c_ho > 0, ∃ (c ε h_hat alpha_dir : ℝ) (w_hat fBar_hat u_dir u_fft : ℕ → ℝ),
        0 < ε ∧ 0 ≤ c ∧ c ≤ 1 ∧
        FloatingPoint.IsFloatRound ε (meshStep γ (2 ^ r)) h_hat ∧
        (∀ j ≤ 2 ^ r,
          FloatingPoint.IsFloatRound (c * ε) (sampleOnMesh f γ (2 ^ r) j) (fBar_hat j)) ∧
        (∀ j ≤ 2 ^ r,
          FloatingPoint.IsFloatRound ε
            (compositeClosedNewtonCotesWeight d γ (2 ^ r) j) (w_hat j)) ∧
        (4 * ((2 ^ m : ℕ) : ℝ)) ^ 2 * ((2 ^ r : ℕ) : ℝ) * ε < 1 / 10 ∧
        IsFloatFastDiscreteConvPow ε h_hat fBar_hat (2 ^ r) (2 ^ m) u_dir ∧
        IsFloatApproxFailureProb ε w_hat u_dir (2 ^ r) alpha_dir ∧
        IsFloatFFTBinaryDoublingConv ε (meshStep γ (2 ^ r)) (sampleOnMesh f γ (2 ^ r)) (2 ^ r)
          (Nat.clog 2 (2 ^ r + 1) + 1) (two_mul_two_pow_lt_two_pow_clog_succ r) m u_fft ∧
        |alpha_dir - failureProb f (2 ^ m) γ| / failureProb f (2 ^ m) γ ≤
            relQuadErrorRatio f p d γ ε (2 ^ m) (2 ^ r) *
              ((2 ^ r : ℕ) : ℝ) ^ (-(closedNewtonCotesOrder d : ℤ)) +
            4 * ((2 ^ m : ℕ) : ℝ) * ((2 ^ r : ℕ) : ℝ) * ε ∧
          |(∑ j ∈ Finset.range (2 ^ r + 1),
              compositeClosedNewtonCotesWeight d γ (2 ^ r) j * u_fft j) -
              failureProb f (2 ^ m) γ| / failureProb f (2 ^ m) γ ≤
            relQuadErrorRatio f p d γ ε (2 ^ m) (2 ^ r) *
              ((2 ^ r : ℕ) : ℝ) ^ (-(closedNewtonCotesOrder d : ℤ)) +
            γ * (18 * meshStep γ (2 ^ r) * max 1 γ *
              Real.logb 2 ((2 ^ m * 2 ^ r : ℕ) : ℝ) *
              Real.logb 2 ((2 ^ m : ℕ) : ℝ) * ε *
              (∑ i ∈ Finset.range (2 ^ r + 1), sampleOnMesh f γ (2 ^ r) i) ^ (2 ^ m) +
              c_ho * ε ^ 2) / failureProb f (2 ^ m) γ := by
  let p : ℕ := 1; let d : ℕ := 1; let γ : ℝ := 1
  let f : ℝ → ℝ := fun x ↦ x ^ 2; let m : ℕ := 2; let r : ℕ := 10
  have hr : closedNewtonCotesOrder d ≤ 2 * p := by simp [d, p]
  have hh1 : meshStep γ (2 ^ r) ≤ 1 := by simp [meshStep_def, γ, r]; norm_num
  obtain ⟨c_ho, hc_ho_pos, heq16⟩ :=
    costVsError le_rfl le_rfl hr one_pos closedNewtonCotesRule_weights_nonneg_one
      sq_mem_c0Space_one (fun x _ ↦ sq_nonneg x) (by decide : 2 ≤ m) (by decide : 2 * m ≤ r)
      (by decide : 1024 ≤ 2 ^ r) (one_dvd _) hh1 failureProb_sq_four_one_pos
  let c : ℝ := 1; let ε : ℝ := (2 : ℝ)⁻¹ ^ 53
  let h_hat : ℝ := meshStep γ (2 ^ r)
  let fBar_hat : ℕ → ℝ := sampleOnMesh f γ (2 ^ r)
  let w_hat : ℕ → ℝ := compositeClosedNewtonCotesWeight d γ (2 ^ r)
  let u_dir : ℕ → ℝ := iteratedDiscreteConv h_hat fBar_hat (2 ^ m)
  let alpha_dir : ℝ := approxFailureProb w_hat h_hat fBar_hat (2 ^ m) (2 ^ r)
  let u_fft : ℕ → ℝ := binaryDoublingConv h_hat fBar_hat m
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hh_err := FloatingPoint.isFloatRound_self hε_pos.le h_hat
  have hf_err : ∀ j ≤ 2 ^ r,
      FloatingPoint.IsFloatRound (c * ε) (sampleOnMesh f γ (2 ^ r) j) (fBar_hat j) :=
    fun j _ ↦ FloatingPoint.isFloatRound_self (mul_nonneg zero_le_one hε_pos.le) (fBar_hat j)
  have hw_err : ∀ j ≤ 2 ^ r,
      FloatingPoint.IsFloatRound ε (compositeClosedNewtonCotesWeight d γ (2 ^ r) j) (w_hat j) :=
    fun j _ ↦ FloatingPoint.isFloatRound_self hε_pos.le (w_hat j)
  have hsmall : (4 * ((2 ^ m : ℕ) : ℝ)) ^ 2 * ((2 ^ r : ℕ) : ℝ) * ε < 1 / 10 := by
    dsimp [m, r, ε]; norm_num
  have hfast : IsFloatFastDiscreteConvPow ε h_hat fBar_hat (2 ^ r) (2 ^ m) u_dir := by
    dsimp [u_dir]; rw [← fastDiscreteConvPow_eq_iteratedDiscreteConv]
    exact isFloatFastDiscreteConvPow_exact hε_pos.le h_hat fBar_hat (2 ^ r) (2 ^ m)
  have hquad := isFloatApproxFailureProb_exact hε_pos.le w_hat h_hat fBar_hat (2 ^ m) (2 ^ r)
  have hfft := isFloatFFTBinaryDoublingConv_exact hε_pos.le h_hat fBar_hat
    (two_mul_two_pow_lt_two_pow_clog_succ r) m
  obtain ⟨hrel1, hrel2⟩ :=
    heq16 hε_pos zero_le_one le_rfl hh_err hf_err hw_err hsmall hfast hquad hfft
  exact ⟨p, d, γ, f, m, r, rfl, rfl, rfl, rfl, rfl, rfl,
    le_rfl, le_rfl, hr, one_pos, closedNewtonCotesRule_weights_nonneg_one,
    sq_mem_c0Space_one, (fun x _ ↦ sq_nonneg x), (by decide), (by decide), (by decide),
    one_dvd _, hh1, failureProb_sq_four_one_pos,
    c_ho, hc_ho_pos, c, ε, h_hat, alpha_dir, w_hat, fBar_hat, u_dir, u_fft,
    hε_pos, zero_le_one, le_rfl, hh_err, hf_err, hw_err, hsmall, hfast, hquad, hfft,
    hrel1, hrel2⟩

/-- Erratum 4 counterexample (lines 572, 631): when $N = 2^0 = 1$ and
$k = \lceil \log_2 N \rceil + 1 = 1$, $2^k = 2 = 2N$ (not $> 2N$), causing wrap-around. -/
theorem erratum_fft_power_of_two_wraparound :
    let q : ℕ → ℝ := fun _ ↦ 1
    let N := 1
    let k := Nat.clog 2 N + 1
    k = 1 ∧ 2 ^ k = 2 * N ∧
      1 * (idftApply (2 ^ k) (fun m ↦ (dftApply (2 ^ k) (zeroPadComplex q N (2 ^ k)) m) ^ 2)
        ⟨0, by decide⟩).re ≠ discreteConv 1 q q 0 := by
  dsimp only
  refine ⟨by decide, by decide, ?_⟩
  have hpi' : Complex.exp (2 * Real.pi * Complex.I / 2) = -1 := by
    rw [show 2 * Real.pi * Complex.I / 2 = Real.pi * Complex.I by ring, Complex.exp_pi_mul_I]
  have hd0 : dftApply 2 (zeroPadComplex (fun _ : ℕ ↦ (1 : ℝ)) 1 2) 0 = 2 := by
    simp only [dftApply_def, zeroPadComplex_def, Fin.sum_univ_two]; norm_num
  have hd1 : dftApply 2 (zeroPadComplex (fun _ : ℕ ↦ (1 : ℝ)) 1 2) 1 = 0 := by
    simp only [dftApply_def, zeroPadComplex_def, Fin.sum_univ_two]; simp [hpi']
  have hidft2 : idftApply 2
      (fun m ↦ (dftApply 2 (zeroPadComplex (fun _ : ℕ ↦ (1 : ℝ)) 1 2) m) ^ 2)
      ⟨0, by decide⟩ = 2 := by
    simp only [idftApply_def, Fin.sum_univ_two, Fin.val_zero, Nat.cast_zero, mul_zero, zero_mul,
      zero_div, Complex.exp_zero, one_mul, Fin.zero_eta, hd0, hd1]; norm_num
  have hre : ∀ {M : ℕ} (hM : M = 2) (hpos : 0 < M),
      (idftApply M (fun m ↦ (dftApply M (zeroPadComplex (fun _ : ℕ ↦ (1 : ℝ)) 1 M) m) ^ 2)
        ⟨0, hpos⟩).re = 2 := by
    rintro M rfl hpos
    have hfin : (⟨0, hpos⟩ : Fin 2) = ⟨0, by decide⟩ := rfl
    rw [hfin, hidft2]; norm_num
  have hconv : discreteConv 1 (fun _ : ℕ ↦ (1 : ℝ)) (fun _ : ℕ ↦ (1 : ℝ)) 0 = 1 := by
    simp [discreteConv_apply]
  rw [hre (by decide : 2 ^ (Nat.clog 2 1 + 1) = 2), hconv]; norm_num

/-- Erratum 5a counterexample (line 670): discrete $\ell^1$ convolution norm carries $h$. -/
theorem erratum_discreteConv_l1_step_factor :
    let q : ℕ → ℝ := fun _ ↦ 1
    let h : ℝ := 2
    let N := 0
    (∑ j ∈ Finset.range (N + 1), discreteConv h q q j) = 2 ∧
      (∑ j ∈ Finset.range (N + 1), q j) ^ 2 = 1 := by
  simp [discreteConv_apply]

private lemma iteratedDerivWithin_zero_const (k : ℕ) (s : Set ℝ) (x : ℝ) :
    iteratedDerivWithin k (fun _ : ℝ ↦ (0 : ℝ)) s x = 0 := by
  induction k generalizing x with
  | zero => rw [iteratedDerivWithin_zero]
  | succ k ih =>
    rw [iteratedDerivWithin_succ,
      show iteratedDerivWithin k (fun _ : ℝ ↦ (0 : ℝ)) s = fun _ ↦ 0 from funext ih]
    simp

private lemma fold_max_zero_eq_zero {α : Type*} (s : Finset α) (g : α → ℝ)
    (hg : ∀ x ∈ s, g x = 0) : s.fold max 0 g = 0 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.fold_cons, hg a (Finset.mem_cons_self _ _),
      ih (fun x hx ↦ hg x (Finset.mem_cons_of_mem hx))]
    simp

/-- Erratum 5b counterexample (`main.tex`, Theorem 3, line 713): missing $\gamma$ factor. -/
theorem erratum_thm3_missing_gamma_factor :
    let p : ℕ := 1
    let d : ℕ := 1
    let γ : ℝ := 2
    let f : ℝ → ℝ := fun _ ↦ 0
    let n : ℕ := 2
    let N : ℕ := 1
    let E_fft : ℝ := 1
    let u_hat : ℕ → ℝ := fun _ ↦ 1
    f ∈ c0Space p γ ∧
    (∀ j ≤ N, |u_hat j - iteratedDiscreteConv (meshStep γ N) (sampleOnMesh f γ N) n j| ≤ E_fft) ∧
    γ * trapezoidalConvC1 p γ * convErrorC2Bar f p γ N n * (N : ℝ) ^ (-(2 * p : ℤ)) +
      closedNewtonCotesErrorConst d γ *
        maxIteratedCausalConvDeriv f (closedNewtonCotesOrder d) n γ *
        (N : ℝ) ^ (-(closedNewtonCotesOrder d : ℤ)) + E_fft <
    |(∑ j ∈ Finset.range (N + 1), compositeClosedNewtonCotesWeight d γ N j * u_hat j) -
      failureProb f n γ| := by
  dsimp only
  have hf_c0 : (fun _ : ℝ ↦ (0 : ℝ)) ∈ c0Space 1 2 :=
    mem_c0Space_of_contDiff (by norm_num) contDiff_const (fun k _ ↦ by simp)
  have hu_err : ∀ j ≤ 1,
      |(1 : ℝ) - iteratedDiscreteConv (meshStep 2 1) (sampleOnMesh (fun _ ↦ 0) 2 1) 2 j| ≤ 1 := by
    intro j _; simp [iteratedDiscreteConv_two, discreteConv_apply, sampleOnMesh_apply]
  have hsSup0 : ∀ b : ℝ, 0 ≤ b → sSup ((fun _ : ℝ ↦ (0 : ℝ)) '' Set.Icc 0 b) = 0 := by
    intro b hb
    apply le_antisymm
    · exact csSup_le (Set.Nonempty.image _ ⟨0, Set.left_mem_Icc.mpr hb⟩)
        (by rintro _ ⟨_, _, rfl⟩; exact le_rfl)
    · exact le_csSup ⟨0, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩
        ⟨0, Set.left_mem_Icc.mpr hb, rfl⟩
  have hC2_zero : convErrorC2Bar (fun _ ↦ 0) 1 2 1 2 = 0 := by
    rw [convErrorC2Bar_def]
    refine fold_max_zero_eq_zero _ _ fun k _ ↦ ?_
    rw [convErrorC2_def, mul_eq_zero]; right
    refine fold_max_zero_eq_zero _ _ fun m _ ↦ fold_max_zero_eq_zero _ _ fun j _ ↦ ?_
    simp only [convMultiIndexTerm_def]
    split_ifs with hr
    · rw [convDerivMax_def]
      have hfn : (fun t : ℝ ↦ iteratedCausalConv (fun _ ↦ (0 : ℝ)) (2 + 1 - m) t * 0) =
          fun _ ↦ 0 := by ext t; simp
      simp_rw [hfn, iteratedDerivWithin_zero_const, abs_zero]
      rw [hsSup0 _ (meshNode_nonneg (by norm_num) 1 _), zero_mul]
    · rfl
  have hMr_zero : maxIteratedCausalConvDeriv (fun _ ↦ 0) (closedNewtonCotesOrder 1) 2 2 = 0 := by
    rw [maxIteratedCausalConvDeriv_def]
    have hfn : iteratedCausalConv (fun _ : ℝ ↦ (0 : ℝ)) 2 = fun _ ↦ 0 := by
      ext x; simp [iteratedCausalConv_two, causalConv_apply]
    simp_rw [hfn, iteratedDerivWithin_zero_const, abs_zero]
    exact hsSup0 2 (by norm_num)
  have halpha_zero : failureProb (fun _ ↦ 0) 2 2 = 0 := by
    simp [failureProb_apply, iteratedCausalConv_two, causalConv_apply]
  have hw_sum : ∑ j ∈ Finset.range (1 + 1), compositeClosedNewtonCotesWeight 1 2 1 j * (1 : ℝ) =
    2 := by
    simp_rw [mul_one]; exact sum_compositeClosedNewtonCotesWeight le_rfl (one_dvd 1) 2
  refine ⟨hf_c0, hu_err, ?_⟩
  rw [hC2_zero, hMr_zero, halpha_zero, hw_sum]; norm_num

/-- Erratum 5c counterexample (`main.tex`, Equation (16), line 768): missing factor $4$ in
$4 n N \varepsilon$. -/
theorem erratum_eq16_missing_factor_four :
    let p : ℕ := 1
    let d : ℕ := 1
    let γ : ℝ := 1
    let f : ℝ → ℝ := fun x ↦ x ^ 2
    let n : ℕ := 2
    let N : ℕ := 1024
    let ε : ℝ := 1 / 1000000
    let C : ℝ := relQuadErrorRatio f p d γ ε n N
    let r : ℕ := closedNewtonCotesOrder d
    0 < failureProb f n γ ∧
    C * (N : ℝ) ^ (-(r : ℤ)) + (n : ℝ) * (N : ℝ) * ε <
      C * (N : ℝ) ^ (-(r : ℤ)) + 4 * (n : ℝ) * (N : ℝ) * ε := by
  dsimp only
  have halpha_pos : 0 < failureProb (fun x : ℝ ↦ x ^ 2) 2 1 := by
    rw [failureProb_apply]
    simp_rw [iteratedCausalConv_sq_two]
    let G : ℝ → ℝ := fun x ↦ x ^ 6 / 180
    have hderiv : ∀ x ∈ Set.uIcc 0 (1 : ℝ), HasDerivAt G (x ^ 5 / 30) x := fun x _ ↦
      ((hasDerivAt_pow 6 x).div_const 180).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun x : ℝ ↦ x ^ 5 / 30).intervalIntegrable 0 1)]
    dsimp [G]; norm_num
  refine ⟨halpha_pos, ?_⟩
  norm_num

end Papers.arxiv_2405_01465
