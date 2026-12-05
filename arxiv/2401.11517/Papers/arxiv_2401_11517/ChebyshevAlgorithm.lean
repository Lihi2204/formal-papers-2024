module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey A. Shoom, "Computation of the
   Schläfli Function", arXiv:2401.11517, https://arxiv.org/abs/2401.11517, DOI:
   https://doi.org/10.1109/tit.2024.3511134. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.BernsteinEllipse
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2401_11517.RegularizedRecurrence

import Mathlib.Analysis.SpecificLimits.Normed
import Papers.arxiv_2401_11517.ClenshawSolver

/-!
# Appendix Chebyshev--Clenshaw Algorithm, Spectral Convergence, and Monotonicity

This module formalizes the imperative parity-stepping Chebyshev--Clenshaw algorithm in the
Appendix, the Bernstein-ellipse holomorphy and exponential Chebyshev coefficient decay estimates,
end-to-end uniform geometric convergence on $[-1, 1]$ and $[n - 1, n + 1]$, and the strict
monotonicity and unit-interval ordering properties of $q_n(x)$ from A. A. Shoom, *Computation of
the Schläfli Function* (`arXiv:2401.11517`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2401_11517.shoomAlgorithmIter`,
  `Papers.arxiv_2401_11517.shoomAlgorithm`,
  `Papers.arxiv_2401_11517.shoomAlgorithm_eq_shoomChebyshevCoeffs`: explicit Step 1--9
  parity-stepping loop from the Appendix and its exact equivalence with `shoomChebyshevCoeffs` for
  all $n \ge 4$.
* `Papers.arxiv_2401_11517.shoomChebyshevCoeffs_of_gt`,
  `Papers.arxiv_2401_11517.shoomShiftedApprox_clenshaw_recurrence`,
  `Papers.arxiv_2401_11517.shoomRegApprox_affineShift`,
  `Papers.arxiv_2401_11517.shoomSchlafliApprox_of_even`,
  `Papers.arxiv_2401_11517.shoomSchlafliApprox_of_odd`: vanishing of computed coefficients above
  order $N$, Last-step Clenshaw backward evaluation equations, inverse coordinate shift, and
  even/odd branch-point reconstructions.
* `Papers.arxiv_2401_11517.bernsteinEllipse_subset_halfPlane`,
  `Papers.arxiv_2401_11517.exists_shiftedRegFn_chebyshevCoeff_decay`,
  `Papers.arxiv_2401_11517.exists_shiftedWeightFn_chebyshevCoeff_decay`,
  `Papers.arxiv_2401_11517.exists_shoomShiftedApprox_poly_two_error_le`: Bernstein-ellipse
  containment inside $\{w \in \mathbb{C} : -3/2 < \mathrm{Re}(w)\}$ for $1 < \rho \le 11/5$,
  $O(2^{-k})$ exponential decay of exact Chebyshev coefficients and $O(2^{-N})$ tail bounds, and
  $O(N^{\lfloor (n - 4)/2 \rfloor} 2^{-N})$ error propagation across parity-2 recursion steps.
* `Papers.arxiv_2401_11517.exists_shoomShiftedApprox_error_le`,
  `Papers.arxiv_2401_11517.exists_shoomRegApprox_error_le`,
  `Papers.arxiv_2401_11517.exists_shoomSchlafliApprox_error_le`,
  `Papers.arxiv_2401_11517.tendstoUniformlyOn_shoomRegApprox`,
  `Papers.arxiv_2401_11517.tendstoUniformlyOn_shoomSchlafliApprox`: end-to-end $O((3/2)^{-N})$
  uniform geometric error bounds and uniform convergence on $[n - 1, n + 1]$ for all $n \ge 4$.
* `Papers.arxiv_2401_11517.strictAntiOn_shiftedWeightFn`,
  `Papers.arxiv_2401_11517.strictAntiOn_shiftedRegFn`,
  `Papers.arxiv_2401_11517.strictAntiOn_schlafliRegFn`,
  `Papers.arxiv_2401_11517.schlafliRegFn_table_ordering`: strict decrease of $G_n$ ($n \ge 3$),
  $Q_n$ ($n \ge 2$), and $q_n$ ($n \ge 2$), together with the enclosure
  $0 < q_n(n + 1) < q_n(n) < 1$.

## Source correspondence

* `main.tex` (`arXiv:2401.11517`):
  - `\label{2.3a}`, `\label{2.19}` (`main.tex:179-183, 253-255`):
    `shoomChebyshevCoeffs_of_gt`, `shoomChebyshevCoeffs_boundary_vanishing`,
    `shoomSchlafliApprox_of_even`, `shoomSchlafliApprox_of_odd`.
  - Table `\label{T1}` (`main.tex:265-282`): `strictAntiOn_shiftedWeightFn`,
    `strictAntiOn_shiftedRegFn`, `strictAntiOn_schlafliRegFn`, `schlafliRegFn_table_ordering`.
  - Section 4 `\label{3.1}`--`\label{3.2}` (`main.tex:284-298`):
    `bernsteinEllipse_subset_halfPlane`, `exists_shiftedRegFn_chebyshevCoeff_decay`,
    `exists_shiftedWeightFn_chebyshevCoeff_decay`, `exists_shoomShiftedApprox_poly_two_error_le`,
    `exists_shoomShiftedApprox_error_le`, `exists_shoomRegApprox_error_le`,
    `exists_shoomSchlafliApprox_error_le`, `tendstoUniformlyOn_shoomRegApprox`,
    `tendstoUniformlyOn_shoomSchlafliApprox`.
  - Appendix (`main.tex:305-330`): `shoomAlgorithmIter`, `shoomAlgorithm`,
    `shoomAlgorithm_eq_shoomChebyshevCoeffs`, `shoomShiftedApprox_clenshaw_recurrence`,
    `shoomRegApprox_affineShift`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for statement discrepancies documented
in upstream modules.
-/

public section

namespace Papers.arxiv_2401_11517

open MeasureTheory Set Filter Topology Polynomial.Chebyshev
open scoped Polynomial

/-! ### Appendix parity-stepping algorithm, Clenshaw recurrence, and reconstructions -/

/-- Iterative loop executing $m$ parity-2 recursion steps starting from base dimension $p_0$ and
initial Chebyshev coefficient sequence $a_0$: at iteration $k$ ($p = p_0 + 2k$), it computes the
order-$N$ discrete Chebyshev coefficients of $G_{p+2}$, forms the truncated Chebyshev product with
the previous coefficient vector, and applies `clenshawOdeSolve` at dimension $p + 2$. -/
noncomputable def shoomAlgorithmIter (N p₀ : ℕ) (a₀ : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => a₀
  | k + 1 =>
      let p := p₀ + 2 * k
      let c := chebyshevZeroCoeff N (shiftedWeightFn (p + 2))
      clenshawOdeSolve N (p + 2) (chebyshevTruncatedMulCoeff N c (shoomAlgorithmIter N p₀ a₀ k))

/-- Zero-step base case of `shoomAlgorithmIter`. -/
@[simp, grind =]
theorem shoomAlgorithmIter_zero (N p₀ : ℕ) (a₀ : ℕ → ℝ) :
    shoomAlgorithmIter N p₀ a₀ 0 = a₀ := by rfl

/-- Single-step unfolding of `shoomAlgorithmIter` at $k + 1$. -/
theorem shoomAlgorithmIter_succ (N p₀ : ℕ) (a₀ : ℕ → ℝ) (k : ℕ) :
    shoomAlgorithmIter N p₀ a₀ (k + 1) =
      clenshawOdeSolve N (p₀ + 2 * k + 2)
        (chebyshevTruncatedMulCoeff N
          (chebyshevZeroCoeff N (shiftedWeightFn (p₀ + 2 * k + 2)))
          (shoomAlgorithmIter N p₀ a₀ k)) := by rfl

/-- Starting from `shoomChebyshevCoeffs N p₀` for any $p_0 \ge 4$, $m$ iterations of
`shoomAlgorithmIter` produce `shoomChebyshevCoeffs N (p₀ + 2 * m)`. -/
theorem shoomAlgorithmIter_eq_shoomChebyshevCoeffs (N : ℕ) {p₀ : ℕ} (hp₀ : 4 ≤ p₀) (m : ℕ) :
    shoomAlgorithmIter N p₀ (shoomChebyshevCoeffs N p₀) m =
      shoomChebyshevCoeffs N (p₀ + 2 * m) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [shoomAlgorithmIter_succ, ih,
      ← shoomChebyshevCoeffs_add_two_of_four_le N (show 4 ≤ p₀ + 2 * k by omega),
      show p₀ + 2 * k + 2 = p₀ + 2 * (k + 1) by omega]

/-- Explicit parity-branched Chebyshev coefficient algorithm: for even $n \ge 4$ it seeds at
$p_0 = 4$ using $G_4 Q_2$ and runs $(n - 4) / 2$ parity-2 steps, while for odd $n \ge 5$ it seeds at
$p_0 = 5$ using $G_5 Q_3$ and runs $(n - 5) / 2$ parity-2 steps (returning $0$ for $n < 4$). -/
noncomputable def shoomAlgorithm (N n : ℕ) : ℕ → ℝ :=
  if n < 4 then fun _ ↦ 0
  else if n % 2 = 0 then
    let d₀ := chebyshevZeroCoeff N (fun y ↦ shiftedWeightFn 4 y * shiftedRegFn 2 y)
    shoomAlgorithmIter N 4 (clenshawOdeSolve N 4 d₀) ((n - 4) / 2)
  else
    let d₀ := chebyshevZeroCoeff N (fun y ↦ shiftedWeightFn 5 y * shiftedRegFn 3 y)
    shoomAlgorithmIter N 5 (clenshawOdeSolve N 5 d₀) ((n - 5) / 2)

/-- Unapplied definitional unfolding of `shoomAlgorithm`. -/
theorem shoomAlgorithm_def (N n : ℕ) :
    shoomAlgorithm N n =
      if n < 4 then fun _ ↦ 0
      else if n % 2 = 0 then
        shoomAlgorithmIter N 4
          (clenshawOdeSolve N 4
            (chebyshevZeroCoeff N (fun y ↦ shiftedWeightFn 4 y * shiftedRegFn 2 y)))
          ((n - 4) / 2)
      else
        shoomAlgorithmIter N 5
          (clenshawOdeSolve N 5
            (chebyshevZeroCoeff N (fun y ↦ shiftedWeightFn 5 y * shiftedRegFn 3 y)))
          ((n - 5) / 2) := by rfl

/-- Even-branch unfolding of `shoomAlgorithm` for even $n \ge 4$. -/
theorem shoomAlgorithm_of_even (N : ℕ) {n : ℕ} (hn : 4 ≤ n) (hev : Even n) :
    shoomAlgorithm N n =
      shoomAlgorithmIter N 4
        (clenshawOdeSolve N 4
          (chebyshevZeroCoeff N (fun y ↦ shiftedWeightFn 4 y * shiftedRegFn 2 y)))
        ((n - 4) / 2) := by
  rw [shoomAlgorithm_def, ite_eq_right_iff.mpr (by omega),
    ite_eq_left_iff.mpr fun h ↦ absurd (Nat.even_iff.mp hev) h]

/-- Odd-branch unfolding of `shoomAlgorithm` for odd $n \ge 4$ (hence $n \ge 5$). -/
theorem shoomAlgorithm_of_odd (N : ℕ) {n : ℕ} (hn : 4 ≤ n) (hod : Odd n) :
    shoomAlgorithm N n =
      shoomAlgorithmIter N 5
        (clenshawOdeSolve N 5
          (chebyshevZeroCoeff N (fun y ↦ shiftedWeightFn 5 y * shiftedRegFn 3 y)))
        ((n - 5) / 2) := by
  have hmod : n % 2 = 1 := Nat.odd_iff.mp hod
  rw [shoomAlgorithm_def, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]

/-- For every dimension $n \ge 4$ and truncation order $N \in \mathbb{N}$, the iterative parity
algorithm `shoomAlgorithm N n` computes `shoomChebyshevCoeffs N n`. -/
theorem shoomAlgorithm_eq_shoomChebyshevCoeffs {N n : ℕ} (hn : 4 ≤ n) :
    shoomAlgorithm N n = shoomChebyshevCoeffs N n := by
  rcases Nat.even_or_odd n with hev | hod
  · rw [shoomAlgorithm_of_even N hn hev, ← shoomChebyshevCoeffs_four N,
      shoomAlgorithmIter_eq_shoomChebyshevCoeffs N le_rfl]
    have := Nat.even_iff.mp hev
    rw [show 4 + 2 * ((n - 4) / 2) = n by omega]
  · rw [shoomAlgorithm_of_odd N hn hod, ← shoomChebyshevCoeffs_five N,
      shoomAlgorithmIter_eq_shoomChebyshevCoeffs N (by omega)]
    have := Nat.odd_iff.mp hod
    rw [show 5 + 2 * ((n - 5) / 2) = n by omega]

/-- Vanishing of `shoomChebyshevCoeffs N n k` above truncation order $N$ ($k > N$) for every
dimension $n \ge 4$. -/
theorem shoomChebyshevCoeffs_of_gt {N n k : ℕ} (hn : 4 ≤ n) (hk : N < k) :
    shoomChebyshevCoeffs N n k = 0 := by
  rcases eq_or_lt_of_le hn with rfl | hn5
  · rw [shoomChebyshevCoeffs_four]; exact clenshawOdeSolve_of_gt hk 4 _
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn5) with rfl | hn6
    · rw [shoomChebyshevCoeffs_five]; exact clenshawOdeSolve_of_gt hk 5 _
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.succ_le_of_lt hn6)
      rw [show m + 6 = (m + 4) + 2 by omega, shoomChebyshevCoeffs_add_two_of_four_le N (by omega)]
      exact clenshawOdeSolve_of_gt hk (m + 4 + 2) _

/-- Explicit boundary vanishing at modes $N + 1$ and $N + 2$ for `shoomChebyshevCoeffs` ($n \ge 4$)
and for the truncated Chebyshev product right-hand side ($N \ge 1$). -/
theorem shoomChebyshevCoeffs_boundary_vanishing {N n : ℕ} (hN : 1 ≤ N) (hn : 4 ≤ n) (c a : ℕ → ℝ) :
    chebyshevTruncatedMulCoeff N c a (N + 2) = 0 ∧
      chebyshevTruncatedMulCoeff N c a (N + 1) = 0 ∧
      shoomChebyshevCoeffs N n (N + 2) = 0 ∧
      shoomChebyshevCoeffs N n (N + 1) = 0 :=
  ⟨chebyshevTruncatedMulCoeff_of_gt hN (by omega) c a,
    chebyshevTruncatedMulCoeff_of_gt hN (by omega) c a,
    shoomChebyshevCoeffs_of_gt hn (by omega), shoomChebyshevCoeffs_of_gt hn (by omega)⟩

/-- Clenshaw backward evaluation recurrence for `shoomShiftedApprox`: with
`r := clenshawHalvedAux N a y` and `a := shoomChebyshevCoeffs N n`, one has $r_{N+2} = r_{N+1} = 0$,
$r_i = 2 y r_{i+1} - r_{i+2} + a_i$ for $2 \le i \le N$, and
`shoomShiftedApprox N n y = y * r 2 - r 3 + (1 / 2) * a 1` for $N \ge 1$ (hence in particular for
$N \ge 2$). -/
theorem shoomShiftedApprox_clenshaw_recurrence (N n : ℕ) (y : ℝ) :
    let a := shoomChebyshevCoeffs N n
    let r := clenshawHalvedAux N a y
    r (N + 2) = 0 ∧ r (N + 1) = 0 ∧
      (∀ i, 2 ≤ i → i ≤ N → r i = 2 * y * r (i + 1) - r (i + 2) + a i) ∧
      (1 ≤ N → shoomShiftedApprox N n y = y * r 2 - r 3 + (1 / 2) * a 1) := by
  intro a r
  refine ⟨clenshawHalvedAux_of_gt (by omega) a y, clenshawHalvedAux_of_gt (by omega) a y,
    fun i _ hiN ↦ clenshawHalvedAux_of_le hiN a y, fun hN ↦ ?_⟩
  rw [shoomShiftedApprox_apply, clenshawHalved_def, ite_eq_right_iff.mpr (by omega)]
  dsimp only [r, a]; ring

/-- Inverse coordinate-shift compatibility: evaluating `shoomRegApprox N n` at `affineShift n y`
recovers `shoomShiftedApprox N n y`. -/
@[grind =]
theorem shoomRegApprox_affineShift (N n : ℕ) (y : ℝ) :
    shoomRegApprox N n (affineShift n y) = shoomShiftedApprox N n y := by
  rw [shoomRegApprox_apply, affineShift_apply, add_sub_cancel_right]

/-- Even-dimension reconstruction formula expressing `shoomSchlafliApprox N n x` in terms of
`shoomRegApprox N n x` when $n$ is even. -/
theorem shoomSchlafliApprox_of_even {N n : ℕ} (hev : Even n) (x : ℝ) :
    shoomSchlafliApprox N n x =
      ((2 : ℝ) ^ n * Real.sqrt n * ((n / 2).factorial : ℝ) /
          (Real.pi ^ ((n : ℝ) / 2) * ((n.factorial : ℝ) ^ 2))) *
        (x - (n : ℝ) + 1) ^ (((n : ℝ) - 1) / 2) * shoomRegApprox N n x := by
  rw [shoomSchlafliApprox_apply, schlafliRegFactor_of_even hev]

/-- Odd-dimension reconstruction formula expressing `shoomSchlafliApprox N n x` in terms of
`shoomRegApprox N n x` when $n$ is odd. -/
theorem shoomSchlafliApprox_of_odd {N n : ℕ} (hod : Odd n) (x : ℝ) :
    shoomSchlafliApprox N n x =
      (Real.sqrt n / (Real.pi ^ (((n : ℝ) - 1) / 2) * (n.factorial : ℝ) *
          (((n - 1) / 2).factorial : ℝ))) *
        (x - (n : ℝ) + 1) ^ (((n : ℝ) - 1) / 2) * shoomRegApprox N n x := by
  rw [shoomSchlafliApprox_apply, schlafliRegFactor_of_odd hod]

/-! ### Bernstein-ellipse holomorphy, exponential coefficient decay, and uniform convergence -/

private lemma bernsteinSemiMajor_le_seventy_three_div_fifty_five {ρ : ℝ} (hρ1 : 1 < ρ)
    (hρ2 : ρ ≤ 11 / 5) : Complex.bernsteinSemiMajor ρ ≤ 73 / 55 := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ1
  rw [Complex.bernsteinSemiMajor_def]
  have hquad : 0 ≤ (11 / 5 - ρ) * (ρ - 5 / 11) := mul_nonneg (by linarith) (by linarith)
  have hsub : 73 / 55 - (ρ + ρ⁻¹) / 2 = (11 / 5 - ρ) * (ρ - 5 / 11) / (2 * ρ) := by
    field_simp; ring
  linarith [div_nonneg hquad (by positivity : (0 : ℝ) ≤ 2 * ρ)]

private lemma bernsteinSemiMinor_le_eleven_div_ten {ρ : ℝ} (hρ1 : 1 < ρ) (hρ2 : ρ ≤ 11 / 5) :
    Complex.bernsteinSemiMinor ρ ≤ 11 / 10 := by
  rw [Complex.bernsteinSemiMinor_def]; linarith [inv_pos.mpr (zero_lt_one.trans hρ1)]

private lemma bernsteinEllipse_subset_compact_box {ρ : ℝ} (hρ1 : 1 < ρ) (hρ2 : ρ ≤ 11 / 5) :
    Complex.bernsteinEllipse ρ ⊆ {w : ℂ | |w.re| ≤ 73 / 55 ∧ |w.im| ≤ 11 / 10} := by
  intro w hw; rw [Complex.mem_bernsteinEllipse_iff hρ1] at hw
  have ha_pos := Complex.bernsteinSemiMajor_pos (zero_lt_one.trans hρ1)
  have hb_pos := Complex.bernsteinSemiMinor_pos hρ1
  have hre_sq : w.re ^ 2 < Complex.bernsteinSemiMajor ρ ^ 2 := by
    have h1 : (w.re / Complex.bernsteinSemiMajor ρ) ^ 2 < 1 := by
      nlinarith [sq_nonneg (w.im / Complex.bernsteinSemiMinor ρ)]
    rwa [div_pow, div_lt_one (sq_pos_of_pos ha_pos)] at h1
  have him_sq : w.im ^ 2 < Complex.bernsteinSemiMinor ρ ^ 2 := by
    have h1 : (w.im / Complex.bernsteinSemiMinor ρ) ^ 2 < 1 := by
      nlinarith [sq_nonneg (w.re / Complex.bernsteinSemiMajor ρ)]
    rwa [div_pow, div_lt_one (sq_pos_of_pos hb_pos)] at h1
  have hre_abs : |w.re| < Complex.bernsteinSemiMajor ρ := by rwa [← abs_of_pos ha_pos, ← sq_lt_sq]
  have him_abs : |w.im| < Complex.bernsteinSemiMinor ρ := by rwa [← abs_of_pos hb_pos, ← sq_lt_sq]
  exact ⟨hre_abs.le.trans (bernsteinSemiMajor_le_seventy_three_div_fifty_five hρ1 hρ2),
    him_abs.le.trans (bernsteinSemiMinor_le_eleven_div_ten hρ1 hρ2)⟩

/-- For every Bernstein parameter $1 < \rho \le 11/5$, the open Bernstein ellipse
`Complex.bernsteinEllipse ρ` has semi-major axis at most $73/55 < 3/2$ and therefore lies strictly
inside the open right half-plane $\{w \in \mathbb{C} : -3/2 < \mathrm{Re}(w)\}$. -/
theorem bernsteinEllipse_subset_halfPlane {ρ : ℝ} (hρ1 : 1 < ρ) (hρ2 : ρ ≤ 11 / 5) :
    Complex.bernsteinEllipse ρ ⊆ {w : ℂ | -3 / 2 < w.re} := fun _ hw ↦ by
  simp only [Set.mem_ofPred_eq]
  linarith [(abs_le.mp (bernsteinEllipse_subset_compact_box hρ1 hρ2 hw).1).1]

private lemma exists_bound_on_bernsteinEllipse_of_differentiableOn_halfPlane {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F {w : ℂ | -3 / 2 < w.re}) :
    ∃ M > 0, ∀ {ρ : ℝ}, 1 < ρ → ρ ≤ 11 / 5 → ∀ w ∈ Complex.bernsteinEllipse ρ, ‖F w‖ ≤ M := by
  let K : Set ℂ := {w : ℂ | |w.re| ≤ 73 / 55 ∧ |w.im| ≤ 11 / 10}
  have hK_closed : IsClosed K :=
    (isClosed_le (continuous_abs.comp Complex.continuous_re) continuous_const).inter
      (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const)
  have hK_ball : K ⊆ Metric.closedBall (0 : ℂ) 3 := fun w hw ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith [Complex.norm_le_abs_re_add_abs_im w, hw.1, hw.2]
  have hK_compact : IsCompact K :=
    (ProperSpace.isCompact_closedBall (0 : ℂ) 3).of_isClosed_subset hK_closed hK_ball
  have hK_half : K ⊆ {w : ℂ | -3 / 2 < w.re} := fun w hw ↦ by
    simp only [Set.mem_ofPred_eq]; linarith [(abs_le.mp hw.1).1]
  obtain ⟨M₀, hM₀⟩ := hK_compact.exists_bound_of_continuousOn
    ((hF.mono hK_half).continuousOn.norm)
  refine ⟨max M₀ 1, by positivity, fun hρ1 hρ2 w hw ↦ ?_⟩
  have h1 := hM₀ w (bernsteinEllipse_subset_compact_box hρ1 hρ2 hw)
  rw [Real.norm_eq_abs, abs_norm] at h1; exact h1.trans (le_max_left M₀ 1)

private lemma continuousOn_of_complex_ext {f : ℝ → ℝ} {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F {w : ℂ | -3 / 2 < w.re})
    (hF_real : ∀ y ∈ Set.Icc (-1 : ℝ) 1, F (y : ℂ) = (f y : ℂ)) :
    ContinuousOn f (Set.Icc (-1 : ℝ) 1) := by
  have hcomp : ContinuousOn (fun y : ℝ ↦ (F (y : ℂ)).re) (Set.Icc (-1 : ℝ) 1) :=
    Complex.continuous_re.continuousOn.comp
      (hF_diff.continuousOn.comp Complex.continuous_ofReal.continuousOn fun y hy ↦ by
        simp only [Set.mem_ofPred_eq, Complex.ofReal_re]; linarith [hy.1])
      (Set.mapsTo_univ _ _)
  exact hcomp.congr fun y hy ↦ by dsimp only; rw [hF_real y hy, Complex.ofReal_re]

private lemma halvedChebyshevPoly_shifted_eq_bernsteinChebyshevPartialSum (F : ℂ → ℂ) (n : ℕ) :
    let a : ℕ → ℝ := fun i ↦ if i = 0 then 0 else if i = 1 then 2 * bernsteinChebyshevCoeff F 0
      else bernsteinChebyshevCoeff F (i - 1)
    halvedChebyshevPoly (n + 1) a = bernsteinChebyshevPartialSum F n := by
  intro a
  rw [halvedChebyshevPoly_def, bernsteinChebyshevPartialSum_def, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos n)]
  have ha1 : Polynomial.C (a 1 / 2) = bernsteinChebyshevCoeff F 0 • T ℝ 0 := by
    dsimp [a]; rw [T_zero, Algebra.smul_def, Polynomial.algebraMap_eq, mul_one]; congr 1; ring
  rw [ha1]; congr 1
  refine Finset.sum_bij (fun i _ ↦ i - 1) ?_ ?_ ?_ ?_
  · intro i hi; rw [Finset.mem_Icc] at hi; rw [Finset.mem_Ico]; omega
  · intro i₁ hi₁ i₂ hi₂ _; rw [Finset.mem_Icc] at hi₁ hi₂; omega
  · intro k hk; rw [Finset.mem_Ico] at hk
    exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro i hi; rw [Finset.mem_Icc] at hi; dsimp [a]
    rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
      show ((i : ℤ) - 1) = ((i - 1 : ℕ) : ℤ) by omega, Algebra.smul_def, Polynomial.algebraMap_eq]

private lemma measureTChebyshevCoeff_sub_eq {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1)) (hg : ContinuousOn g (Set.Icc (-1 : ℝ) 1)) (i : ℕ) :
    measureTChebyshevCoeff (fun y ↦ f y - g y) i =
      measureTChebyshevCoeff f i - measureTChebyshevCoeff g i := by
  rw [measureTChebyshevCoeff_def, measureTChebyshevCoeff_def, measureTChebyshevCoeff_def]
  simp_rw [sub_mul]
  rw [MeasureTheory.integral_sub
    (integrable_measureT (f := fun y ↦ f y * (T ℝ (i - 1)).eval y) (hf.mul (by fun_prop)))
    (integrable_measureT (f := fun y ↦ g y * (T ℝ (i - 1)).eval y) (hg.mul (by fun_prop))), mul_sub]

private lemma measureTChebyshevPoly_sub_eval {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1)) (hg : ContinuousOn g (Set.Icc (-1 : ℝ) 1))
    (N : ℕ) (y : ℝ) :
    (measureTChebyshevPoly N f).eval y - (measureTChebyshevPoly N g).eval y =
      (measureTChebyshevPoly N (fun t ↦ f t - g t)).eval y := by
  rw [measureTChebyshevPoly_def, measureTChebyshevPoly_def, measureTChebyshevPoly_def,
    eval_halvedChebyshevPoly, eval_halvedChebyshevPoly, eval_halvedChebyshevPoly]
  simp_rw [measureTChebyshevCoeff_sub_eq hf hg, sub_div, sub_mul, Finset.sum_sub_distrib]; ring

private lemma measureTChebyshevCoeff_eq_bernsteinChebyshevCoeff {f : ℝ → ℝ} {F : ℂ → ℂ} {M : ℝ}
    (hF_diff : DifferentiableOn ℂ F (Complex.bernsteinEllipse 2))
    (hf_cont : ContinuousOn f (Set.Icc (-1 : ℝ) 1))
    (hF_real : ∀ y ∈ Set.Icc (-1 : ℝ) 1, F (y : ℂ) = (f y : ℂ))
    (hF_bound : ∀ w ∈ Complex.bernsteinEllipse 2, ‖F w‖ ≤ M) :
    measureTChebyshevCoeff f 1 = 2 * bernsteinChebyshevCoeff F 0 ∧
      ∀ k : ℕ, 1 ≤ k → measureTChebyshevCoeff f (k + 1) = bernsteinChebyshevCoeff F k := by
  let fc : C(Set.Icc (-1 : ℝ) 1, ℝ) := ⟨(Set.Icc (-1) 1).domRestrict f, hf_cont.domRestrict⟩
  have hF_ext : ∀ x : Set.Icc (-1 : ℝ) 1, F (x.1 : ℂ) = (fc x : ℂ) := fun x ↦ hF_real x.1 x.2
  have hρ : (1 : ℝ) < 2 := by norm_num
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hF_bound 0 (Complex.zero_mem_bernsteinEllipse hρ))
  let a : ℕ → ℝ := fun i ↦ if i = 0 then 0 else if i = 1 then 2 * bernsteinChebyshevCoeff F 0
    else bernsteinChebyshevCoeff F (i - 1)
  have hall : ∀ i : ℕ, 1 ≤ i → measureTChebyshevCoeff f i = a i := fun i hi ↦ by
    apply eq_of_sub_eq_zero; apply abs_nonpos_iff.mp
    have hlim : Tendsto (fun m : ℕ ↦ 4 * M * (1 / 2 : ℝ) ^ (m + i)) atTop (𝓝 0) := by
      have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).comp (tendsto_add_atTop_nat i)
      simpa using h0.const_mul (4 * M)
    refine ge_of_tendsto hlim (Filter.Eventually.of_forall fun m ↦ ?_)
    let n := m + i
    have hai : measureTChebyshevCoeff (fun y ↦ (bernsteinChebyshevPartialSum F n).eval y) i =
        a i := by
      rw [← halvedChebyshevPoly_shifted_eq_bernsteinChebyshevPartialSum F n,
        measureTChebyshevCoeff_def]
      exact integral_halvedChebyshevPoly_mul_T_measureT hi (by omega) a
    have hp_err := norm_sub_bernsteinChebyshevPartialSum_le hρ fc hF_diff hF_ext hF_bound n
    rw [show (2 : ℝ) - 1 = 1 by norm_num, div_one] at hp_err
    have hpt : ∀ y ∈ Set.Icc (-1 : ℝ) 1,
        |f y - (bernsteinChebyshevPartialSum F n).eval y| ≤ 2 * M * (2 : ℝ) ^ (-(n : ℤ)) := by
      intro y hy
      have hcoe := ContinuousMap.norm_coe_le_norm
        (fc - (bernsteinChebyshevPartialSum F n).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) ⟨y, hy⟩
      have hcoe' : |f y - (bernsteinChebyshevPartialSum F n).eval y| ≤
          ‖fc - (bernsteinChebyshevPartialSum F n).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖ := by
        simpa only [fc, Real.norm_eq_abs, ContinuousMap.sub_apply, ContinuousMap.coe_mk,
          Set.domRestrict_apply, Polynomial.toContinuousMapOn_apply,
          Polynomial.toContinuousMap_apply] using hcoe
      exact hcoe'.trans hp_err
    have hsub := measureTChebyshevCoeff_sub_eq hf_cont
      (bernsteinChebyshevPartialSum F n).continuous.continuousOn i
    rw [hai] at hsub; rw [← hsub]
    have hbnd := abs_measureTChebyshevCoeff_le
      (hf_cont.sub (bernsteinChebyshevPartialSum F n).continuous.continuousOn)
      (by positivity : 0 ≤ 2 * M * (2 : ℝ) ^ (-(n : ℤ))) hpt hi
    exact hbnd.trans_eq (by rw [zpow_neg, zpow_natCast, one_div, inv_pow]; dsimp [n]; ring)
  refine ⟨hall 1 le_rfl, fun k hk ↦ ?_⟩
  rw [hall (k + 1) (by omega)]; dsimp [a]; rw [ite_eq_right_iff.mpr (by omega)]

private lemma two_zpow_neg_succ (m : ℕ) :
    (2 : ℝ) ^ (-(m : ℤ)) = 2 * (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) := by
  rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, pow_succ]; field_simp

private lemma two_halfPlane_spectral_bounds {f : ℝ → ℝ} {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F {w : ℂ | -3 / 2 < w.re})
    (hF_real : ∀ y ∈ Set.Icc (-1 : ℝ) 1, F (y : ℂ) = (f y : ℂ)) :
    ∃ M > 0, (∀ y ∈ Set.Icc (-1 : ℝ) 1, |f y| ≤ M) ∧
      (∀ k : ℕ, 1 ≤ k → |bernsteinChebyshevCoeff F k| ≤ 2 * M * (2 : ℝ) ^ (-(k : ℤ))) ∧
      (∀ k : ℕ, 1 ≤ k → |measureTChebyshevCoeff f k| ≤ 4 * M * (2 : ℝ) ^ (-(k : ℤ))) ∧
      (∀ N : ℕ, 1 ≤ N →
        chebyshevTailError N (measureTChebyshevCoeff f) ≤ 4 * M * (2 : ℝ) ^ (-(N : ℤ))) ∧
      (∀ n : ℕ, Polynomial.bestUniformError (-1) 1 n
        ⟨(Set.Icc (-1) 1).domRestrict f,
          (continuousOn_of_complex_ext hF_diff hF_real).domRestrict⟩ ≤
        2 * M * (2 : ℝ) ^ (-(n : ℤ))) ∧
      (∀ N : ℕ, 1 ≤ N → ∀ y ∈ Set.Icc (-1 : ℝ) 1,
        |(halvedChebyshevPoly N (chebyshevZeroCoeff N f)).eval y - f y| ≤
          8 * M * (2 : ℝ) ^ (-(N : ℤ))) := by
  obtain ⟨M, hM_pos, hM_all⟩ :=
    exists_bound_on_bernsteinEllipse_of_differentiableOn_halfPlane hF_diff
  have hρ1 : (1 : ℝ) < 2 := by norm_num
  have hρ2 : (2 : ℝ) ≤ 11 / 5 := by norm_num
  have hF_ell := hF_diff.mono (bernsteinEllipse_subset_halfPlane hρ1 hρ2)
  have hF_bnd : ∀ w ∈ Complex.bernsteinEllipse 2, ‖F w‖ ≤ M := hM_all hρ1 hρ2
  have hf_cont := continuousOn_of_complex_ext hF_diff hF_real
  let fc : C(Set.Icc (-1 : ℝ) 1, ℝ) := ⟨(Set.Icc (-1) 1).domRestrict f, hf_cont.domRestrict⟩
  have hF_ext : ∀ x : Set.Icc (-1 : ℝ) 1, F (x.1 : ℂ) = (fc x : ℂ) := fun x ↦ hF_real x.1 x.2
  obtain ⟨hm1, hmk⟩ := measureTChebyshevCoeff_eq_bernsteinChebyshevCoeff hF_ell hf_cont hF_real
    hF_bnd
  have hb0 := abs_bernsteinChebyshevCoeff_zero_le hρ1 fc hF_ell hF_ext hF_bnd
  have hbk : ∀ k : ℕ, 1 ≤ k → |bernsteinChebyshevCoeff F k| ≤ 2 * M * (2 : ℝ) ^ (-(k : ℤ)) :=
    fun k hk ↦ abs_bernsteinChebyshevCoeff_le hρ1 fc hF_ell hF_ext hF_bnd hk
  have hmeas_le : ∀ k : ℕ, 1 ≤ k → |measureTChebyshevCoeff f k| ≤ 4 * M * (2 : ℝ) ^ (-(k : ℤ)) := by
    intro k hk; rcases eq_or_lt_of_le hk with rfl | hk2
    · rw [hm1, abs_mul, show |(2 : ℝ)| = 2 by norm_num,
        show (2 : ℝ) ^ (-((1 : ℕ) : ℤ)) = 1 / 2 by norm_num]; linarith
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk2
      rw [add_comm 2 j, show j + 2 = (j + 1) + 1 by omega, hmk (j + 1) (by omega)]
      exact (hbk (j + 1) (by omega)).trans_eq (by rw [two_zpow_neg_succ]; ring)
  refine ⟨M, hM_pos, ?_, hbk, hmeas_le, ?_, ?_, ?_⟩
  · intro y hy
    have hn := hF_bnd (y : ℂ) (Complex.ofReal_Icc_subset_bernsteinEllipse hρ1 ⟨y, hy, rfl⟩)
    rwa [hF_real y hy, Complex.norm_real, Real.norm_eq_abs] at hn
  · intro N hN; rw [chebyshevTailError_apply]
    have hgeom : HasSum (fun j : ℕ ↦ 2 * M * (2 : ℝ) ^ (-(N : ℤ)) * (1 / 2 : ℝ) ^ j)
        (4 * M * (2 : ℝ) ^ (-(N : ℤ))) := by
      have hg := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (2 * M * (2 : ℝ) ^ (-(N : ℤ)))
      have hval : 2 * M * (2 : ℝ) ^ (-(N : ℤ)) * (1 - 1 / 2)⁻¹ =
          4 * M * (2 : ℝ) ^ (-(N : ℤ)) := by ring
      rwa [hval] at hg
    have hterm_le : ∀ j : ℕ, |measureTChebyshevCoeff f (N + 1 + j)| ≤
        2 * M * (2 : ℝ) ^ (-(N : ℤ)) * (1 / 2 : ℝ) ^ j := fun j ↦ by
      rw [show N + 1 + j = (N + j) + 1 by omega, hmk (N + j) (by omega)]
      exact (hbk (N + j) (by omega)).trans_eq
        (by rw [zpow_neg, zpow_natCast, pow_add, zpow_neg, zpow_natCast, one_div, inv_pow]; ring)
    have hsumm := Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hterm_le hgeom.summable
    exact (Summable.tsum_le_tsum hterm_le hsumm hgeom.summable).trans_eq hgeom.tsum_eq
  · intro n
    have hb := bestUniformError_le_of_differentiableOn_bernsteinEllipse hρ1 fc hF_ell hF_ext
      hF_bnd n
    rwa [show (2 : ℝ) - 1 = 1 by norm_num, div_one] at hb
  · intro N hN y hy; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hN
    rw [add_comm 1 m,
      eval_halvedChebyshevPoly_chebyshevZeroCoeff_eq_chebyshevZeroProjector m f hf_cont hy]
    have hnodal := norm_sub_chebyshevZeroProjector_le hρ1 fc hF_ell hF_ext hF_bnd m
    rw [show (2 : ℝ) - 1 = 1 by norm_num, div_one] at hnodal
    have hcoe := ContinuousMap.norm_coe_le_norm (fc - chebyshevZeroProjector m fc) ⟨y, hy⟩
    have hcoe' : |f y - chebyshevZeroProjector m fc ⟨y, hy⟩| ≤
        ‖fc - chebyshevZeroProjector m fc‖ := by simpa [fc, Real.norm_eq_abs] using hcoe
    calc |chebyshevZeroProjector m fc ⟨y, hy⟩ - f y|
        = |f y - chebyshevZeroProjector m fc ⟨y, hy⟩| := abs_sub_comm _ _
      _ ≤ 4 * M * (2 : ℝ) ^ (-(m : ℤ)) := hcoe'.trans hnodal
      _ = 8 * M * (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) := by rw [two_zpow_neg_succ]; ring

/-- Exponential $O(2^{-k})$ decay of the exact Chebyshev coefficients of $Q_n$ ($n \ge 2$) and
$O(2^{-N})$ decay of its Chebyshev tail truncation error `chebyshevTailError N`. -/
theorem exists_shiftedRegFn_chebyshevCoeff_decay {n : ℕ} (hn : 2 ≤ n) :
    ∃ C > 0, (∀ k : ℕ, 1 ≤ k →
        |bernsteinChebyshevCoeff (complexShiftedRegFn n) k| ≤ C * (2 : ℝ) ^ (-(k : ℤ))) ∧
      (∀ k : ℕ, 1 ≤ k → |measureTChebyshevCoeff (shiftedRegFn n) k| ≤ C * (2 : ℝ) ^ (-(k : ℤ))) ∧
      (∀ N : ℕ, 1 ≤ N → chebyshevTailError N (measureTChebyshevCoeff (shiftedRegFn n)) ≤
        C * (2 : ℝ) ^ (-(N : ℤ))) := by
  obtain ⟨M, hM_pos, -, hbk, hmk, htail, -, -⟩ := two_halfPlane_spectral_bounds
    (differentiableOn_complexShiftedRegFn_halfPlane hn)
    (fun y hy ↦ complexShiftedRegFn_ofReal hn hy.1)
  refine ⟨4 * M, by positivity,
    fun k hk ↦ (hbk k hk).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)),
    hmk, htail⟩

/-- Exponential $O(2^{-k})$ decay of the exact Chebyshev coefficients of $G_n$ ($n \ge 4$) and
$O(2^{-N})$ decay of its Chebyshev tail truncation error `chebyshevTailError N`. -/
theorem exists_shiftedWeightFn_chebyshevCoeff_decay {n : ℕ} (hn : 4 ≤ n) :
    ∃ C > 0, (∀ k : ℕ, 1 ≤ k →
        |bernsteinChebyshevCoeff (complexShiftedWeightFn n) k| ≤ C * (2 : ℝ) ^ (-(k : ℤ))) ∧
      (∀ k : ℕ, 1 ≤ k →
        |measureTChebyshevCoeff (shiftedWeightFn n) k| ≤ C * (2 : ℝ) ^ (-(k : ℤ))) ∧
      (∀ N : ℕ, 1 ≤ N → chebyshevTailError N (measureTChebyshevCoeff (shiftedWeightFn n)) ≤
        C * (2 : ℝ) ^ (-(N : ℤ))) := by
  obtain ⟨M, hM_pos, -, hbk, hmk, htail, -, -⟩ := two_halfPlane_spectral_bounds
    (differentiableOn_complexShiftedWeightFn_halfPlane hn)
    (fun y hy ↦ complexShiftedWeightFn_ofReal (by omega) hy.1)
  refine ⟨4 * M, by positivity,
    fun k hk ↦ (hbk k hk).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)),
    hmk, htail⟩

private lemma exists_nat_pow_div_const_pow_bound (k : ℕ) {r : ℝ} (hr : 1 < r) :
    ∃ B > 0, ∀ N : ℕ, (N : ℝ) ^ k / r ^ N ≤ B := by
  let u : ℕ → ℝ := fun N ↦ (N : ℝ) ^ k / r ^ N
  have hlim : Tendsto u atTop (𝓝 0) := tendsto_pow_const_div_const_pow_of_one_lt k hr
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    (hlim.eventually (Metric.ball_mem_nhds 0 zero_lt_one))
  let B : ℝ := 1 + ∑ i ∈ Finset.range N₀, |u i|
  have hsum_nn : 0 ≤ ∑ i ∈ Finset.range N₀, |u i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨B, by dsimp [B]; linarith, fun N ↦ ?_⟩
  by_cases hlt : N < N₀
  · have hle := Finset.single_le_sum (f := fun i ↦ |u i|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_range.mpr hlt)
    dsimp [B]; linarith [le_abs_self (u N)]
  · have h1 := hN₀ N (Nat.le_of_not_lt hlt)
    rw [dist_zero_right, Real.norm_eq_abs] at h1; dsimp [B]; linarith [(abs_lt.mp h1).2]

private lemma seed_shoomShiftedApprox_error_le {n : ℕ} (hn45 : n = 4 ∨ n = 5) :
    ∃ C > 0, ∀ N : ℕ, 1 ≤ N → ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      |shoomShiftedApprox N n y - shiftedRegFn n y| ≤ C * (2 : ℝ) ^ (-(N : ℤ)) := by
  have hn4 : 4 ≤ n := by omega
  let R : ℝ → ℝ := fun y ↦ shiftedWeightFn n y * shiftedRegFn (n - 2) y
  let FR : ℂ → ℂ := fun w ↦ complexShiftedWeightFn n w * complexShiftedRegFn (n - 2) w
  have hFR_diff : DifferentiableOn ℂ FR {w : ℂ | -3 / 2 < w.re} :=
    (differentiableOn_complexShiftedWeightFn_halfPlane hn4).mul
      (differentiableOn_complexShiftedRegFn_halfPlane (by omega))
  have hFR_real : ∀ y ∈ Set.Icc (-1 : ℝ) 1, FR (y : ℂ) = (R y : ℂ) := fun y hy ↦ by
    dsimp [FR, R]
    rw [complexShiftedWeightFn_ofReal (by omega) hy.1,
      complexShiftedRegFn_ofReal (by omega) hy.1, Complex.ofReal_mul]
  have hR_cont := continuousOn_of_complex_ext hFR_diff hFR_real
  obtain ⟨M, hM_pos, -, -, -, -, -, hnodal⟩ := two_halfPlane_spectral_bounds hFR_diff hFR_real
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    linarith
  refine ⟨8 * M / ((n : ℝ) - 1), by positivity, fun N hN y hy ↦ ?_⟩
  have hcoeff : shoomChebyshevCoeffs N n = clenshawOdeSolve N n (chebyshevZeroCoeff N R) := by
    rcases hn45 with rfl | rfl
    · exact shoomChebyshevCoeffs_four N
    · exact shoomChebyshevCoeffs_five N
  rw [shoomShiftedApprox_eq_eval_halvedChebyshevPoly hN, hcoeff, shiftedRegFn_eq_integral hn4 hy.1]
  have hode := abs_eval_clenshawOdeSolve_sub_integral_le hN hn4 (chebyshevZeroCoeff N R)
    hR_cont (fun t ht ↦ hnodal N hN t ht) hy
  exact hode.trans_eq (by ring)

private lemma truncated_mul_rhs_error_le {N k : ℕ} (hN : 1 ≤ N) {G Q : ℝ → ℝ}
    (hG_cont : ContinuousOn G (Set.Icc (-1 : ℝ) 1))
    (hQ_cont : ContinuousOn Q (Set.Icc (-1 : ℝ) 1))
    {MG MQ MR Cp Bk : ℝ} (hMG : 0 < MG) (hMQ : 0 < MQ) (hMR : 0 < MR) (hCp : 0 < Cp)
    (hBk : 0 < Bk)
    (hG_sup : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |G t| ≤ MG)
    (hQ_sup : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |Q t| ≤ MQ)
    (hG_err : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      |(halvedChebyshevPoly N (chebyshevZeroCoeff N G)).eval t - G t| ≤
        8 * MG * (2 : ℝ) ^ (-(N : ℤ)))
    (hR_best : Polynomial.bestUniformError (-1) 1 (N - 1)
        ⟨(Set.Icc (-1) 1).domRestrict (fun y ↦ G y * Q y), (hG_cont.mul hQ_cont).domRestrict⟩ ≤
        4 * MR * (2 : ℝ) ^ (-(N : ℤ)))
    {a : ℕ → ℝ}
    (ha_err : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      |(halvedChebyshevPoly N a).eval t - Q t| ≤ Cp * (N : ℝ) ^ k * (2 : ℝ) ^ (-(N : ℤ)))
    (hNk_Bk : (N : ℝ) ^ k * (2 : ℝ) ^ (-(N : ℤ)) ≤ Bk)
    {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    let d := chebyshevTruncatedMulCoeff N (chebyshevZeroCoeff N G) a
    let Kprod := 8 * MG * (MQ + Cp * Bk) + MG * Cp
    |(halvedChebyshevPoly N d).eval t - G t * Q t| ≤
      (2 * Kprod + 8 * MR) * (N : ℝ) ^ (k + 1) * (2 : ℝ) ^ (-(N : ℤ)) := by
  intro d Kprod
  let c := chebyshevZeroCoeff N G
  let R : ℝ → ℝ := fun y ↦ G y * Q y
  let Pprod : ℝ[X] := halvedChebyshevPoly N c * halvedChebyshevPoly N a
  have hR_cont : ContinuousOn R (Set.Icc (-1 : ℝ) 1) := hG_cont.mul hQ_cont
  have hN_one : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNk_one : (1 : ℝ) ≤ (N : ℝ) ^ k := one_le_pow₀ hN_one
  have h2z_nn : 0 ≤ (2 : ℝ) ^ (-(N : ℤ)) := by positivity
  have hprod_err : ∀ u ∈ Set.Icc (-1 : ℝ) 1,
      |Pprod.eval u - R u| ≤ Kprod * (N : ℝ) ^ k * (2 : ℝ) ^ (-(N : ℤ)) := fun u hu ↦ by
    have hQa_sup : |(halvedChebyshevPoly N a).eval u| ≤ MQ + Cp * Bk := by
      calc |(halvedChebyshevPoly N a).eval u|
          = |Q u + ((halvedChebyshevPoly N a).eval u - Q u)| := by ring_nf
        _ ≤ |Q u| + |(halvedChebyshevPoly N a).eval u - Q u| := abs_add_le _ _
        _ ≤ MQ + Cp * ((N : ℝ) ^ k * (2 : ℝ) ^ (-(N : ℤ))) :=
            add_le_add (hQ_sup u hu) (by linarith [ha_err u hu])
        _ ≤ MQ + Cp * Bk := add_le_add le_rfl (mul_le_mul_of_nonneg_left hNk_Bk hCp.le)
    have hsplit : Pprod.eval u - R u =
        ((halvedChebyshevPoly N c).eval u - G u) * (halvedChebyshevPoly N a).eval u +
          G u * ((halvedChebyshevPoly N a).eval u - Q u) := by
      dsimp [Pprod, R]; rw [Polynomial.eval_mul]; ring
    rw [hsplit]
    calc |((halvedChebyshevPoly N c).eval u - G u) * (halvedChebyshevPoly N a).eval u +
            G u * ((halvedChebyshevPoly N a).eval u - Q u)|
        ≤ |((halvedChebyshevPoly N c).eval u - G u) * (halvedChebyshevPoly N a).eval u| +
            |G u * ((halvedChebyshevPoly N a).eval u - Q u)| := abs_add_le _ _
      _ = |(halvedChebyshevPoly N c).eval u - G u| * |(halvedChebyshevPoly N a).eval u| +
            |G u| * |(halvedChebyshevPoly N a).eval u - Q u| := by rw [abs_mul, abs_mul]
      _ ≤ (8 * MG * (2 : ℝ) ^ (-(N : ℤ))) * (MQ + Cp * Bk) +
            MG * (Cp * (N : ℝ) ^ k * (2 : ℝ) ^ (-(N : ℤ))) :=
          add_le_add (mul_le_mul (hG_err u hu) hQa_sup (abs_nonneg _) (by positivity))
            (mul_le_mul (hG_sup u hu) (ha_err u hu) (abs_nonneg _) hMG.le)
      _ ≤ (8 * MG * (MQ + Cp * Bk)) * ((N : ℝ) ^ k * (2 : ℝ) ^ (-(N : ℤ))) +
            (MG * Cp) * ((N : ℝ) ^ k * (2 : ℝ) ^ (-(N : ℤ))) := by
          refine add_le_add ?_ (by ring_nf; exact le_rfl)
          have h1 := mul_le_mul_of_nonneg_right hNk_one h2z_nn
          have hfac : 0 ≤ 8 * MG * (MQ + Cp * Bk) := by positivity
          nlinarith
      _ = Kprod * (N : ℝ) ^ k * (2 : ℝ) ^ (-(N : ℤ)) := by dsimp [Kprod]; ring
  rw [(measureTChebyshevPoly_mul_halvedChebyshevPoly N c a).symm]
  have htri : |(measureTChebyshevPoly N (fun u ↦ Pprod.eval u)).eval t - R t| ≤
      |(measureTChebyshevPoly N (fun u ↦ Pprod.eval u - R u)).eval t| +
        |(measureTChebyshevPoly N R).eval t - R t| := by
    rw [← measureTChebyshevPoly_sub_eval Pprod.continuous.continuousOn hR_cont N t]
    exact (abs_add_le _ _).trans_eq' (by congr 1; ring)
  have hterm1 : |(measureTChebyshevPoly N (fun u ↦ Pprod.eval u - R u)).eval t| ≤
      2 * Kprod * (N : ℝ) ^ (k + 1) * (2 : ℝ) ^ (-(N : ℤ)) := by
    have hb := abs_eval_measureTChebyshevPoly_le hN
      (Pprod.continuous.continuousOn.sub hR_cont) (by positivity) hprod_err ht
    calc |(measureTChebyshevPoly N (fun u ↦ Pprod.eval u - R u)).eval t|
        ≤ (2 * (N : ℝ) - 1) * (Kprod * (N : ℝ) ^ k * (2 : ℝ) ^ (-(N : ℤ))) := hb
      _ ≤ (2 * (N : ℝ)) * (Kprod * (N : ℝ) ^ k * (2 : ℝ) ^ (-(N : ℤ))) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 2 * Kprod * (N : ℝ) ^ (k + 1) * (2 : ℝ) ^ (-(N : ℤ)) := by rw [pow_succ]; ring
  let Rc : C(Set.Icc (-1 : ℝ) 1, ℝ) := ⟨(Set.Icc (-1) 1).domRestrict R, hR_cont.domRestrict⟩
  obtain ⟨PR, hPR_deg, hPR_eq⟩ := Polynomial.exists_bestUniformApproximant (-1) 1 (N - 1) Rc
  have hPR_pt : ∀ u ∈ Set.Icc (-1 : ℝ) 1, |R u - PR.eval u| ≤ 4 * MR * (2 : ℝ) ^ (-(N : ℤ)) :=
    fun u hu ↦ by
      have hcoe := ContinuousMap.norm_coe_le_norm
        (Rc - PR.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) ⟨u, hu⟩
      have hcoe' : |R u - PR.eval u| ≤ ‖Rc - PR.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖ := by
        simpa [Rc, Real.norm_eq_abs] using hcoe
      exact (hcoe'.trans_eq hPR_eq).trans hR_best
  have hterm2 : |(measureTChebyshevPoly N R).eval t - R t| ≤
      8 * MR * (N : ℝ) ^ (k + 1) * (2 : ℝ) ^ (-(N : ℤ)) := by
    have hb := abs_eval_measureTChebyshevPoly_sub_le hN hR_cont hPR_deg (by positivity) hPR_pt ht
    calc |(measureTChebyshevPoly N R).eval t - R t|
        ≤ 2 * (N : ℝ) * (4 * MR * (2 : ℝ) ^ (-(N : ℤ))) := hb
      _ = 8 * MR * (1 * (N : ℝ) * (2 : ℝ) ^ (-(N : ℤ))) := by ring
      _ ≤ 8 * MR * ((N : ℝ) ^ k * (N : ℝ) * (2 : ℝ) ^ (-(N : ℤ))) := by gcongr
      _ = 8 * MR * (N : ℝ) ^ (k + 1) * (2 : ℝ) ^ (-(N : ℤ)) := by rw [pow_succ]; ring
  calc |(measureTChebyshevPoly N (fun u ↦ Pprod.eval u)).eval t - R t|
      ≤ 2 * Kprod * (N : ℝ) ^ (k + 1) * (2 : ℝ) ^ (-(N : ℤ)) +
          8 * MR * (N : ℝ) ^ (k + 1) * (2 : ℝ) ^ (-(N : ℤ)) := htri.trans (add_le_add hterm1 hterm2)
    _ = (2 * Kprod + 8 * MR) * (N : ℝ) ^ (k + 1) * (2 : ℝ) ^ (-(N : ℤ)) := by ring

private lemma step_shoomShiftedApprox_error_le {p k : ℕ} (hp : 4 ≤ p) {Cp : ℝ} (hCp : 0 < Cp)
    (hprev : ∀ N : ℕ, 1 ≤ N → ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      |shoomShiftedApprox N p y - shiftedRegFn p y| ≤
        Cp * (N : ℝ) ^ k * (2 : ℝ) ^ (-(N : ℤ))) :
    ∃ C > 0, ∀ N : ℕ, 1 ≤ N → ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      |shoomShiftedApprox N (p + 2) y - shiftedRegFn (p + 2) y| ≤
        C * (N : ℝ) ^ (k + 1) * (2 : ℝ) ^ (-(N : ℤ)) := by
  let G : ℝ → ℝ := shiftedWeightFn (p + 2)
  let Q : ℝ → ℝ := shiftedRegFn p
  let FG : ℂ → ℂ := complexShiftedWeightFn (p + 2)
  let FQ : ℂ → ℂ := complexShiftedRegFn p
  have hFG_diff : DifferentiableOn ℂ FG {w : ℂ | -3 / 2 < w.re} :=
    differentiableOn_complexShiftedWeightFn_halfPlane (by omega)
  have hFQ_diff : DifferentiableOn ℂ FQ {w : ℂ | -3 / 2 < w.re} :=
    differentiableOn_complexShiftedRegFn_halfPlane (by omega)
  have hFG_real : ∀ y ∈ Set.Icc (-1 : ℝ) 1, FG (y : ℂ) = (G y : ℂ) :=
    fun y hy ↦ complexShiftedWeightFn_ofReal (by omega) hy.1
  have hFQ_real : ∀ y ∈ Set.Icc (-1 : ℝ) 1, FQ (y : ℂ) = (Q y : ℂ) :=
    fun y hy ↦ complexShiftedRegFn_ofReal (by omega) hy.1
  have hFR_real : ∀ y ∈ Set.Icc (-1 : ℝ) 1, (FG y * FQ y) = ((G y * Q y : ℝ) : ℂ) :=
    fun y hy ↦ by rw [hFG_real y hy, hFQ_real y hy, Complex.ofReal_mul]
  have hG_cont := continuousOn_of_complex_ext hFG_diff hFG_real
  have hQ_cont := continuousOn_of_complex_ext hFQ_diff hFQ_real
  obtain ⟨MG, hMG_pos, hG_sup, -, -, -, -, hG_nodal⟩ :=
    two_halfPlane_spectral_bounds hFG_diff hFG_real
  obtain ⟨MQ, hMQ_pos, hQ_sup, -, -, -, -, -⟩ :=
    two_halfPlane_spectral_bounds hFQ_diff hFQ_real
  obtain ⟨MR, hMR_pos, -, -, -, -, hR_best, -⟩ :=
    two_halfPlane_spectral_bounds (hFG_diff.mul hFQ_diff) hFR_real
  obtain ⟨Bk, hBk_pos, hBk⟩ := exists_nat_pow_div_const_pow_bound k (by norm_num : (1 : ℝ) < 2)
  let D : ℝ := 2 * (8 * MG * (MQ + Cp * Bk) + MG * Cp) + 8 * MR
  have hp_den : (0 : ℝ) < ((p + 2 : ℕ) : ℝ) - 1 := by
    have : (4 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    push_cast; linarith
  refine ⟨D / (((p + 2 : ℕ) : ℝ) - 1), by positivity, fun N hN y hy ↦ ?_⟩
  let d := chebyshevTruncatedMulCoeff N (chebyshevZeroCoeff N G) (shoomChebyshevCoeffs N p)
  have hbest_N : Polynomial.bestUniformError (-1) 1 (N - 1)
      ⟨(Set.Icc (-1) 1).domRestrict (fun u ↦ G u * Q u), (hG_cont.mul hQ_cont).domRestrict⟩ ≤
      4 * MR * (2 : ℝ) ^ (-(N : ℤ)) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hN
    rw [add_comm 1 m, Nat.add_sub_cancel]
    calc Polynomial.bestUniformError (-1) 1 m _
        ≤ 2 * MR * (2 : ℝ) ^ (-(m : ℤ)) := hR_best m
      _ = 4 * MR * (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) := by rw [two_zpow_neg_succ]; ring
  have hNk_Bk : (N : ℝ) ^ k * (2 : ℝ) ^ (-(N : ℤ)) ≤ Bk := by
    rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv]; exact hBk N
  have hd_err : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      |(halvedChebyshevPoly N d).eval t - G t * Q t| ≤
        D * (N : ℝ) ^ (k + 1) * (2 : ℝ) ^ (-(N : ℤ)) := fun t ht ↦
    truncated_mul_rhs_error_le hN hG_cont hQ_cont hMG_pos hMQ_pos hMR_pos hCp hBk_pos
      hG_sup hQ_sup (hG_nodal N hN) hbest_N
      (fun u hu ↦ by
        rw [← shoomShiftedApprox_eq_eval_halvedChebyshevPoly hN p u]; exact hprev N hN u hu)
      hNk_Bk ht
  rw [shoomShiftedApprox_eq_eval_halvedChebyshevPoly hN,
    shoomChebyshevCoeffs_add_two_of_four_le N hp, shiftedRegFn_eq_integral (by omega) hy.1,
    show p + 2 - 2 = p by omega]
  have hode := abs_eval_clenshawOdeSolve_sub_integral_le hN (by omega : 4 ≤ p + 2) d
    (hG_cont.mul hQ_cont) hd_err hy
  exact hode.trans_eq (by ring)

/-- Quantitative error bound for `shoomShiftedApprox N n` across all dimensions $n \ge 4$: after
$\lfloor (n - 4) / 2 \rfloor$ recursive Clenshaw--Chebyshev steps, the uniform error on $[-1, 1]$ is
$O(N^{\lfloor (n - 4) / 2 \rfloor} 2^{-N})$. -/
theorem exists_shoomShiftedApprox_poly_two_error_le {n : ℕ} (hn : 4 ≤ n) :
    ∃ C > 0, ∀ N : ℕ, 1 ≤ N → ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      |shoomShiftedApprox N n y - shiftedRegFn n y| ≤
        C * (N : ℝ) ^ ((n - 4) / 2) * (2 : ℝ) ^ (-(N : ℤ)) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases eq_or_lt_of_le hn with rfl | hn5
    · obtain ⟨C, hC_pos, hC⟩ := seed_shoomShiftedApprox_error_le (Or.inl rfl)
      exact ⟨C, hC_pos, fun N hN y hy ↦ by simpa using hC N hN y hy⟩
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn5) with rfl | hn6
      · obtain ⟨C, hC_pos, hC⟩ := seed_shoomShiftedApprox_error_le (Or.inr rfl)
        exact ⟨C, hC_pos, fun N hN y hy ↦ by simpa using hC N hN y hy⟩
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.succ_le_of_lt hn6)
        obtain ⟨Cp, hCp_pos, hCp⟩ := ih (m + 4) (by omega) (by omega)
        obtain ⟨C, hC_pos, hC⟩ := step_shoomShiftedApprox_error_le (p := m + 4) (by omega)
          hCp_pos hCp
        refine ⟨C, hC_pos, fun N hN y hy ↦ ?_⟩
        rw [show (m + 6 - 4) / 2 = (m + 4 - 4) / 2 + 1 by omega, show m + 6 = (m + 4) + 2 by omega]
        exact hC N hN y hy

/-- Uniform geometric convergence rate $O((3/2)^{-N})$ on $[-1, 1]$ for `shoomShiftedApprox N n`
approximating $Q_n$ for every dimension $n \ge 4$. -/
theorem exists_shoomShiftedApprox_error_le {n : ℕ} (hn : 4 ≤ n) :
    ∃ C > 0, ∀ N : ℕ, 1 ≤ N → ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      |shoomShiftedApprox N n y - shiftedRegFn n y| ≤ C * (3 / 2 : ℝ) ^ (-(N : ℤ)) := by
  obtain ⟨Cp, hCp_pos, hCp⟩ := exists_shoomShiftedApprox_poly_two_error_le hn
  let k := (n - 4) / 2
  obtain ⟨B, hB_pos, hB⟩ := exists_nat_pow_div_const_pow_bound k (by norm_num : (1 : ℝ) < 4 / 3)
  refine ⟨Cp * B, mul_pos hCp_pos hB_pos, fun N hN y hy ↦ ?_⟩
  have h2_eq : (2 : ℝ) ^ (-(N : ℤ)) = ((4 / 3 : ℝ) ^ N)⁻¹ * (3 / 2 : ℝ) ^ (-(N : ℤ)) := by
    rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, ← inv_pow, ← inv_pow, ← inv_pow, ← mul_pow]
    congr 1; norm_num
  calc |shoomShiftedApprox N n y - shiftedRegFn n y|
      ≤ Cp * (N : ℝ) ^ k * (2 : ℝ) ^ (-(N : ℤ)) := hCp N hN y hy
    _ = Cp * ((N : ℝ) ^ k / (4 / 3 : ℝ) ^ N) * (3 / 2 : ℝ) ^ (-(N : ℤ)) := by
        rw [h2_eq, div_eq_mul_inv]; ring
    _ ≤ Cp * B * (3 / 2 : ℝ) ^ (-(N : ℤ)) := by gcongr; exact hB N

/-- Uniform geometric convergence rate $O((3/2)^{-N})$ on $[n - 1, n + 1]$ for `shoomRegApprox N n`
approximating the regularized Schläfli function $q_n$ for every dimension $n \ge 4$. -/
theorem exists_shoomRegApprox_error_le {n : ℕ} (hn : 4 ≤ n) :
    ∃ C > 0, ∀ N : ℕ, 1 ≤ N → ∀ x ∈ Set.Icc ((n : ℝ) - 1) ((n : ℝ) + 1),
      |shoomRegApprox N n x - schlafliRegFn n x| ≤ C * (3 / 2 : ℝ) ^ (-(N : ℤ)) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_shoomShiftedApprox_error_le hn
  refine ⟨C, hC_pos, fun N hN x hx ↦ ?_⟩
  have h := hC N hN (x - (n : ℝ)) ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rwa [← shoomRegApprox_apply, shiftedRegFn_apply, sub_add_cancel] at h

/-- End-to-end uniform geometric convergence rate $O((3/2)^{-N})$ on $[n - 1, n + 1]$ for
`shoomSchlafliApprox N n` approximating the Schläfli function $f_n$ for every dimension
$n \ge 4$. -/
theorem exists_shoomSchlafliApprox_error_le {n : ℕ} (hn : 4 ≤ n) :
    ∃ C > 0, ∀ N : ℕ, 1 ≤ N → ∀ x ∈ Set.Icc ((n : ℝ) - 1) ((n : ℝ) + 1),
      |shoomSchlafliApprox N n x - schlafliFn n x| ≤ C * (3 / 2 : ℝ) ^ (-(N : ℤ)) := by
  obtain ⟨Cq, hCq_pos, hCq⟩ := exists_shoomRegApprox_error_le hn
  have hfac_pos : 0 < schlafliRegFactor n := schlafliRegFactor_pos (by omega)
  have hexp_nn : 0 ≤ ((n : ℝ) - 1) / 2 := by
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  let K : ℝ := schlafliRegFactor n * (2 : ℝ) ^ (((n : ℝ) - 1) / 2)
  have hK_pos : 0 < K := mul_pos hfac_pos (Real.rpow_pos_of_pos two_pos _)
  refine ⟨K * Cq, mul_pos hK_pos hCq_pos, fun N hN x hx ↦ ?_⟩
  rw [shoomSchlafliApprox_apply, schlafliFn_eq_reg_mul (by omega) hx.1, ← mul_sub, abs_mul]
  have hu_nn : 0 ≤ x - (n : ℝ) + 1 := by linarith [hx.1]
  have hrpow_le : (x - (n : ℝ) + 1) ^ (((n : ℝ) - 1) / 2) ≤ (2 : ℝ) ^ (((n : ℝ) - 1) / 2) :=
    Real.rpow_le_rpow hu_nn (by linarith [hx.2]) hexp_nn
  have hprod_le : |schlafliRegFactor n * (x - (n : ℝ) + 1) ^ (((n : ℝ) - 1) / 2)| ≤ K := by
    rw [abs_of_nonneg (mul_nonneg hfac_pos.le (Real.rpow_nonneg hu_nn _))]
    exact mul_le_mul_of_nonneg_left hrpow_le hfac_pos.le
  exact (mul_le_mul hprod_le (hCq N hN x hx) (abs_nonneg _) hK_pos.le).trans_eq (by ring)

private lemma tendstoUniformlyOn_of_geometric_error_le {S : Set ℝ} {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    {C : ℝ} (herr : ∀ N : ℕ, 1 ≤ N → ∀ x ∈ S, |F N x - f x| ≤ C * (3 / 2 : ℝ) ^ (-(N : ℤ))) :
    TendstoUniformlyOn F f Filter.atTop S := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hlim : Tendsto (fun N : ℕ ↦ C * (2 / 3 : ℝ) ^ N) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3)
      (by norm_num : (2 / 3 : ℝ) < 1)).const_mul C
  filter_upwards [Filter.eventually_ge_atTop 1, hlim.eventually (gt_mem_nhds hε)] with N hN1 hlt
    x hx
  rw [Real.dist_eq, abs_sub_comm]
  have hpow : C * (3 / 2 : ℝ) ^ (-(N : ℤ)) = C * (2 / 3 : ℝ) ^ N := by
    rw [zpow_neg, zpow_natCast, ← inv_pow]; congr 2; norm_num
  exact (herr N hN1 x hx).trans_lt (hpow ▸ hlt)

/-- Uniform convergence of `shoomRegApprox N n` to $q_n$ on $[n - 1, n + 1]$ as $N \to \infty$ for
every dimension $n \ge 4$. -/
theorem tendstoUniformlyOn_shoomRegApprox {n : ℕ} (hn : 4 ≤ n) :
    TendstoUniformlyOn (fun N ↦ shoomRegApprox N n) (schlafliRegFn n) Filter.atTop
      (Set.Icc ((n : ℝ) - 1) ((n : ℝ) + 1)) := by
  obtain ⟨_, -, hC⟩ := exists_shoomRegApprox_error_le hn
  exact tendstoUniformlyOn_of_geometric_error_le hC

/-- Uniform convergence of `shoomSchlafliApprox N n` to the Schläfli function $f_n$ on
$[n - 1, n + 1]$ as $N \to \infty$ for every dimension $n \ge 4$. -/
theorem tendstoUniformlyOn_shoomSchlafliApprox {n : ℕ} (hn : 4 ≤ n) :
    TendstoUniformlyOn (fun N ↦ shoomSchlafliApprox N n) (schlafliFn n) Filter.atTop
      (Set.Icc ((n : ℝ) - 1) ((n : ℝ) + 1)) := by
  obtain ⟨_, -, hC⟩ := exists_shoomSchlafliApprox_error_le hn
  exact tendstoUniformlyOn_of_geometric_error_le hC

/-! ### Strict monotonicity and unit-interval ordering bounds -/

/-- At $n = 2$, the factor $\sqrt{n(n - 2)}$ vanishes and `shiftedWeightFn 2` is identically
zero. -/
@[grind =]
theorem shiftedWeightFn_two (y : ℝ) : shiftedWeightFn 2 y = 0 := by
  rw [shiftedWeightFn_apply]; norm_num

/-- Strict decrease of the shifted ODE weight $G_n(y)$ on $[-1, +\infty)$ for every $n \ge 3$. -/
theorem strictAntiOn_shiftedWeightFn {n : ℕ} (hn : 3 ≤ n) :
    StrictAntiOn (shiftedWeightFn n) (Set.Ici (-1 : ℝ)) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  rw [Set.mem_Ici] at hy₁ hy₂
  have hn_re : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let A : ℝ := ((n : ℝ) - 1) ^ 2 * Real.sqrt ((n : ℝ) * ((n : ℝ) - 2))
  have hA_pos : 0 < A := mul_pos (sq_pos_of_pos (by linarith)) (Real.sqrt_pos.mpr (by nlinarith))
  let u₁ : ℝ := y₁ + (n : ℝ)
  let u₂ : ℝ := y₂ + (n : ℝ)
  have hu₁_ge : 2 ≤ u₁ := by dsimp [u₁]; linarith
  have hu_lt : u₁ < u₂ := by dsimp [u₁, u₂]; linarith
  have hsq₁_pos : 0 < u₁ ^ 2 - 1 := by nlinarith
  have hsqrt_lt : Real.sqrt (u₁ ^ 2 - 1) < Real.sqrt (u₂ ^ 2 - 1) :=
    Real.sqrt_lt_sqrt hsq₁_pos.le (by nlinarith)
  have hden₁_pos : 0 < u₁ * Real.sqrt (u₁ ^ 2 - 1) :=
    mul_pos (by linarith) (Real.sqrt_pos.mpr hsq₁_pos)
  rw [shiftedWeightFn_apply, shiftedWeightFn_apply]
  exact div_lt_div_of_pos_left hA_pos hden₁_pos
    (mul_lt_mul'' hu_lt hsqrt_lt (by linarith) (Real.sqrt_nonneg _))

private lemma shiftedRegFn_two_eq_integral {y : ℝ} (hy : -1 ≤ y) :
    shiftedRegFn 2 y =
      ∫ t in (0 : ℝ)..1,
        Real.sqrt 2 / ((1 + (1 + y) * t ^ 2) * Real.sqrt (2 + (1 + y) * t ^ 2)) := by
  have hrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  rcases eq_or_lt_of_le hy with rfl | hy_gt
  · rw [shiftedRegFn_neg_one]
    have hcongr : (∫ t in (0 : ℝ)..1,
        Real.sqrt 2 / ((1 + (1 + (-1 : ℝ)) * t ^ 2) * Real.sqrt (2 + (1 + (-1 : ℝ)) * t ^ 2))) =
        ∫ _t in (0 : ℝ)..1, (1 : ℝ) :=
      intervalIntegral.integral_congr fun t _ ↦ by
        rw [add_neg_cancel, zero_mul, add_zero, add_zero, one_mul, div_self hrt2_ne]
    rw [hcongr]; simp
  · rw [shiftedRegFn_two_of_gt_neg_one hy_gt]
    have hy1_pos : 0 < 1 + y := by linarith
    let F : ℝ → ℝ := fun t ↦ Real.arcsec (1 + (1 + y) * t ^ 2) / Real.sqrt (2 + 2 * y)
    let g : ℝ → ℝ := fun t ↦
      Real.sqrt 2 / ((1 + (1 + y) * t ^ 2) * Real.sqrt (2 + (1 + y) * t ^ 2))
    have hF_cont : ContinuousOn F (Set.Icc (0 : ℝ) 1) :=
      (Real.continuousOn_arcsec_Ici.comp (by fun_prop) fun t _ ↦ by
        change 1 ≤ 1 + (1 + y) * t ^ 2; nlinarith [sq_nonneg t]).div_const _
    have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1) :=
      continuousOn_const.div
        ((by fun_prop : ContinuousOn (fun t : ℝ ↦ 1 + (1 + y) * t ^ 2) _).mul
          ((by fun_prop : ContinuousOn (fun t : ℝ ↦ 2 + (1 + y) * t ^ 2) _).sqrt))
        fun t _ ↦ mul_ne_zero (by nlinarith [sq_nonneg t])
          (Real.sqrt_pos.mpr (by nlinarith [sq_nonneg t])).ne'
    have hF_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (g t) t := fun t ht ↦ by
      have hz_gt : 1 < 1 + (1 + y) * t ^ 2 := by nlinarith [sq_pos_of_pos ht.1]
      have hd_in : HasDerivAt (fun s : ℝ ↦ 1 + (1 + y) * s ^ 2) (2 * (1 + y) * t) t := by
        simpa [mul_assoc, mul_comm, mul_left_comm] using
          (((hasDerivAt_id t).pow 2).const_mul (1 + y)).const_add (1 : ℝ)
      refine (((Real.hasDerivAt_arcsec_of_one_lt hz_gt).comp t hd_in).div_const
        (Real.sqrt (2 + 2 * y))).congr_deriv ?_
      have hsq_eq : (1 + (1 + y) * t ^ 2) ^ 2 - 1 = (1 + y) * t ^ 2 * (2 + (1 + y) * t ^ 2) := by
        ring
      have hsqrt_split : Real.sqrt ((1 + (1 + y) * t ^ 2) ^ 2 - 1) =
          Real.sqrt (1 + y) * t * Real.sqrt (2 + (1 + y) * t ^ 2) := by
        rw [hsq_eq, Real.sqrt_mul (mul_nonneg hy1_pos.le (sq_nonneg t)),
          Real.sqrt_mul hy1_pos.le, Real.sqrt_sq ht.1.le]
      have hsqrt_2y : Real.sqrt (2 + 2 * y) = Real.sqrt 2 * Real.sqrt (1 + y) := by
        rw [show 2 + 2 * y = 2 * (1 + y) by ring, Real.sqrt_mul two_pos.le]
      have hrt_y_ne : Real.sqrt (1 + y) ≠ 0 := (Real.sqrt_pos.mpr hy1_pos).ne'
      have ht_ne : t ≠ 0 := ht.1.ne'
      have hz_ne : 1 + (1 + y) * t ^ 2 ≠ 0 := by linarith
      have hrt_z_ne : Real.sqrt (2 + (1 + y) * t ^ 2) ≠ 0 :=
        (Real.sqrt_pos.mpr (by nlinarith [sq_nonneg t])).ne'
      dsimp [g]; rw [hsqrt_split, hsqrt_2y]
      field_simp [hrt2_ne, hrt_y_ne, ht_ne, hz_ne, hrt_z_ne]
      rw [Real.sq_sqrt two_pos.le, Real.sq_sqrt hy1_pos.le]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hF_cont hF_deriv
      (hg_cont.intervalIntegrable_of_Icc zero_le_one)]
    dsimp [F]
    rw [zero_pow two_ne_zero, mul_zero, add_zero, Real.arcsec_one, zero_div, sub_zero, one_pow,
      mul_one, show 1 + (1 + y) = y + 2 by ring]

private lemma shiftedRegFn_three_eq_integral {y : ℝ} (hy : -1 ≤ y) :
    shiftedRegFn 3 y =
      ∫ t in (0 : ℝ)..1,
        2 * Real.sqrt 3 / ((2 + (1 + y) * t) * Real.sqrt ((2 + (1 + y) * t) ^ 2 - 1)) := by
  have hrt3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rcases eq_or_lt_of_le hy with rfl | hy_gt
  · rw [shiftedRegFn_neg_one]
    have hcongr : (∫ t in (0 : ℝ)..1, 2 * Real.sqrt 3 /
        ((2 + (1 + (-1 : ℝ)) * t) * Real.sqrt ((2 + (1 + (-1 : ℝ)) * t) ^ 2 - 1))) =
        ∫ _t in (0 : ℝ)..1, (1 : ℝ) :=
      intervalIntegral.integral_congr fun t _ ↦ by
        rw [add_neg_cancel, zero_mul, add_zero, show (2 : ℝ) ^ 2 - 1 = 3 by norm_num,
          div_self (mul_ne_zero two_ne_zero hrt3_ne)]
    rw [hcongr]; simp
  · rw [shiftedRegFn_three_of_gt_neg_one hy_gt]
    have hy1_ne : y + 1 ≠ 0 := by linarith
    let F : ℝ → ℝ := fun t ↦
      (2 * Real.sqrt 3 / (y + 1)) * (Real.arcsec (2 + (1 + y) * t) - Real.pi / 3)
    let g : ℝ → ℝ := fun t ↦
      2 * Real.sqrt 3 / ((2 + (1 + y) * t) * Real.sqrt ((2 + (1 + y) * t) ^ 2 - 1))
    have hF_cont : ContinuousOn F (Set.Icc (0 : ℝ) 1) :=
      continuousOn_const.mul
        ((Real.continuousOn_arcsec_Ici.comp (by fun_prop) fun t ht ↦ by
          change 1 ≤ 2 + (1 + y) * t; nlinarith [ht.1]).sub continuousOn_const)
    have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1) :=
      continuousOn_const.div
        ((by fun_prop : ContinuousOn (fun t : ℝ ↦ 2 + (1 + y) * t) _).mul
          (((by fun_prop : ContinuousOn (fun t : ℝ ↦ 2 + (1 + y) * t) _).pow 2 |>.sub
            continuousOn_const).sqrt))
        fun t ht ↦ by
          have hz2 : 2 ≤ 2 + (1 + y) * t := by nlinarith [ht.1]
          exact mul_ne_zero (by linarith) (Real.sqrt_pos.mpr (by nlinarith)).ne'
    have hF_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (g t) t := fun t ht ↦ by
      have hz2 : 2 < 2 + (1 + y) * t := by nlinarith [ht.1]
      have hd_in : HasDerivAt (fun s : ℝ ↦ 2 + (1 + y) * s) (1 + y) t := by
        simpa using ((hasDerivAt_id t).const_mul (1 + y)).const_add (2 : ℝ)
      have hd_arc := ((Real.hasDerivAt_arcsec_of_one_lt (by linarith)).comp t hd_in).sub_const
        (Real.pi / 3)
      refine (hd_arc.const_mul (2 * Real.sqrt 3 / (y + 1))).congr_deriv ?_
      have hz_ne : 2 + (1 + y) * t ≠ 0 := by linarith
      have hrt_ne : Real.sqrt ((2 + (1 + y) * t) ^ 2 - 1) ≠ 0 :=
        (Real.sqrt_pos.mpr (by nlinarith)).ne'
      dsimp [g]; field_simp [hy1_ne, hz_ne, hrt_ne]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hF_cont hF_deriv
      (hg_cont.intervalIntegrable_of_Icc zero_le_one)]
    dsimp [F]
    rw [mul_zero, add_zero, Real.arcsec_two, sub_self, mul_zero, sub_zero, mul_one,
      show 2 + (1 + y) = y + 3 by ring]

private lemma integral_lt_integral_of_lt_on_Ioc {g₁ g₂ : ℝ → ℝ}
    (hg₁ : ContinuousOn g₁ (Set.Icc (0 : ℝ) 1)) (hg₂ : ContinuousOn g₂ (Set.Icc (0 : ℝ) 1))
    (hlt : ∀ t : ℝ, 0 < t → g₂ t < g₁ t) :
    ∫ t in (0 : ℝ)..1, g₂ t < ∫ t in (0 : ℝ)..1, g₁ t := by
  have hpos := intervalIntegral.integral_pos (f := fun t ↦ g₁ t - g₂ t) zero_lt_one (hg₁.sub hg₂)
    (fun t ht ↦ (sub_pos.mpr (hlt t ht.1)).le)
    ⟨1, Set.right_mem_Icc.mpr zero_le_one, sub_pos.mpr (hlt 1 zero_lt_one)⟩
  rw [intervalIntegral.integral_sub (hg₁.intervalIntegrable_of_Icc zero_le_one)
    (hg₂.intervalIntegrable_of_Icc zero_le_one)] at hpos
  exact sub_pos.mp hpos

/-- Strict decrease of the shifted regularized Schläfli function $Q_n(y)$ on $[-1, +\infty)$ for
every dimension $n \ge 2$. -/
theorem strictAntiOn_shiftedRegFn {n : ℕ} (hn : 2 ≤ n) :
    StrictAntiOn (shiftedRegFn n) (Set.Ici (-1 : ℝ)) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro y₁ hy₁ y₂ hy₂ hlt
    rw [Set.mem_Ici] at hy₁ hy₂
    rcases eq_or_lt_of_le hn with rfl | hn3
    · rw [shiftedRegFn_two_eq_integral hy₁, shiftedRegFn_two_eq_integral hy₂]
      let g : ℝ → ℝ → ℝ := fun y t ↦
        Real.sqrt 2 / ((1 + (1 + y) * t ^ 2) * Real.sqrt (2 + (1 + y) * t ^ 2))
      have hg_cont : ∀ y : ℝ, -1 ≤ y → ContinuousOn (g y) (Set.Icc (0 : ℝ) 1) := fun y hy ↦
        continuousOn_const.div
          ((by fun_prop : ContinuousOn (fun t : ℝ ↦ 1 + (1 + y) * t ^ 2) _).mul
            ((by fun_prop : ContinuousOn (fun t : ℝ ↦ 2 + (1 + y) * t ^ 2) _).sqrt))
          fun t _ ↦ mul_ne_zero (by nlinarith [sq_nonneg t])
            (Real.sqrt_pos.mpr (by nlinarith [sq_nonneg t])).ne'
      refine integral_lt_integral_of_lt_on_Ioc (hg_cont y₁ hy₁) (hg_cont y₂ hy₂) fun t ht ↦ ?_
      have ht_sq : 0 < t ^ 2 := sq_pos_of_pos ht
      have hden_pos : 0 < (1 + (1 + y₁) * t ^ 2) * Real.sqrt (2 + (1 + y₁) * t ^ 2) :=
        mul_pos (by nlinarith) (Real.sqrt_pos.mpr (by nlinarith))
      have hv_lt : Real.sqrt (2 + (1 + y₁) * t ^ 2) < Real.sqrt (2 + (1 + y₂) * t ^ 2) :=
        Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)
      exact div_lt_div_of_pos_left (Real.sqrt_pos.mpr two_pos) hden_pos
        (mul_lt_mul'' (by nlinarith) hv_lt (by nlinarith) (Real.sqrt_nonneg _))
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn3) with rfl | hn4
      · rw [shiftedRegFn_three_eq_integral hy₁, shiftedRegFn_three_eq_integral hy₂]
        let g : ℝ → ℝ → ℝ := fun y t ↦
          2 * Real.sqrt 3 / ((2 + (1 + y) * t) * Real.sqrt ((2 + (1 + y) * t) ^ 2 - 1))
        have hg_cont : ∀ y : ℝ, -1 ≤ y → ContinuousOn (g y) (Set.Icc (0 : ℝ) 1) := fun y hy ↦
          continuousOn_const.div
            ((by fun_prop : ContinuousOn (fun t : ℝ ↦ 2 + (1 + y) * t) _).mul
              (((by fun_prop : ContinuousOn (fun t : ℝ ↦ 2 + (1 + y) * t) _).pow 2 |>.sub
                continuousOn_const).sqrt))
            fun t ht ↦ by
              have hz : 2 ≤ 2 + (1 + y) * t := by nlinarith [ht.1]
              exact mul_ne_zero (by linarith) (Real.sqrt_pos.mpr (by nlinarith)).ne'
        refine integral_lt_integral_of_lt_on_Ioc (hg_cont y₁ hy₁) (hg_cont y₂ hy₂) fun t ht ↦ ?_
        have hz₁ : 2 ≤ 2 + (1 + y₁) * t := by nlinarith
        have hz_lt : 2 + (1 + y₁) * t < 2 + (1 + y₂) * t := by nlinarith
        have hden_pos : 0 < (2 + (1 + y₁) * t) * Real.sqrt ((2 + (1 + y₁) * t) ^ 2 - 1) :=
          mul_pos (by linarith) (Real.sqrt_pos.mpr (by nlinarith))
        have hv_lt : Real.sqrt ((2 + (1 + y₁) * t) ^ 2 - 1) <
            Real.sqrt ((2 + (1 + y₂) * t) ^ 2 - 1) :=
          Real.sqrt_lt_sqrt (by nlinarith)
            (sub_lt_sub_right (pow_lt_pow_left₀ hz_lt (by linarith) two_ne_zero) 1)
        exact div_lt_div_of_pos_left (by positivity) hden_pos
          (mul_lt_mul'' hz_lt hv_lt (by linarith) (Real.sqrt_nonneg _))
      · rw [shiftedRegFn_eq_integral hn4 hy₁, shiftedRegFn_eq_integral hn4 hy₂]
        have hn_re : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
        have hanti_prev := ih (n - 2) (by omega) (by omega)
        have hanti_G := strictAntiOn_shiftedWeightFn (n := n) (by omega)
        have hG_cont : ContinuousOn (shiftedWeightFn n) (Set.Ici (-1 : ℝ)) := by
          rw [shiftedWeightFn_def]
          refine continuousOn_const.div
            ((continuousOn_id.add continuousOn_const).mul
              (((continuousOn_id.add continuousOn_const).pow 2 |>.sub continuousOn_const).sqrt))
            fun u hu ↦ ?_
          have hun : 3 ≤ u + (n : ℝ) := by linarith [Set.mem_Ici.mp hu]
          exact mul_ne_zero (by linarith) (Real.sqrt_pos.mpr (by nlinarith)).ne'
        let f : ℝ → ℝ → ℝ := fun y s ↦ s ^ (((n : ℝ) - 3) / 2) *
          (shiftedWeightFn n (-1 + (1 + y) * s) * shiftedRegFn (n - 2) (-1 + (1 + y) * s))
        have hf_cont : ∀ y : ℝ, -1 ≤ y → ContinuousOn (f y) (Set.Icc (0 : ℝ) 1) := fun y hy ↦ by
          have hmaps : Set.MapsTo (fun s : ℝ ↦ -1 + (1 + y) * s) (Set.Icc 0 1) (Set.Ici (-1)) :=
            fun s hs ↦ show -1 ≤ -1 + (1 + y) * s by nlinarith [hs.1]
          have haff : ContinuousOn (fun s : ℝ ↦ -1 + (1 + y) * s) (Set.Icc 0 1) := by fun_prop
          exact (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith)).mul
            ((hG_cont.comp haff hmaps).mul ((continuousOn_shiftedRegFn (by omega)).comp haff hmaps))
        have hint_lt := integral_lt_integral_of_lt_on_Ioc (hf_cont y₁ hy₁) (hf_cont y₂ hy₂)
          fun s hs ↦ by
            let u₁ := -1 + (1 + y₁) * s
            let u₂ := -1 + (1 + y₂) * s
            have hu₁ : -1 ≤ u₁ := by dsimp [u₁]; nlinarith
            have hu₂ : -1 ≤ u₂ := by dsimp [u₂]; nlinarith
            have hu_lt : u₁ < u₂ := by dsimp [u₁, u₂]; nlinarith
            have hG₂_pos : 0 < shiftedWeightFn n u₂ := by
              rw [shiftedWeightFn_apply]
              have hn1_pos : 0 < (n : ℝ) - 1 := by linarith
              have hun : 3 ≤ u₂ + (n : ℝ) := by linarith
              have hsq : 0 < (u₂ + (n : ℝ)) ^ 2 - 1 := by nlinarith
              have hprod : 0 < (n : ℝ) * ((n : ℝ) - 2) := by nlinarith
              positivity
            have hmul_lt := mul_lt_mul'' (hanti_G hu₁ hu₂ hu_lt) (hanti_prev hu₁ hu₂ hu_lt)
              hG₂_pos.le (shiftedRegFn_pos (by omega) hu₂).le
            exact mul_lt_mul_of_pos_left hmul_lt (Real.rpow_pos_of_pos hs _)
        linarith

/-- Strict decrease of the regularized Schläfli function $q_n(x)$ on $[n - 1, +\infty)$ for every
dimension $n \ge 2$. -/
theorem strictAntiOn_schlafliRegFn {n : ℕ} (hn : 2 ≤ n) :
    StrictAntiOn (schlafliRegFn n) (Set.Ici ((n : ℝ) - 1)) := by
  intro x₁ hx₁ x₂ hx₂ hlt
  rw [Set.mem_Ici] at hx₁ hx₂
  have h := strictAntiOn_shiftedRegFn hn (show -1 ≤ x₁ - (n : ℝ) by linarith)
    (show -1 ≤ x₂ - (n : ℝ) by linarith) (by linarith)
  rwa [shiftedRegFn_apply, shiftedRegFn_apply, sub_add_cancel, sub_add_cancel] at h

/-- Strict ordering and unit-interval enclosure $0 < q_n(n + 1) < q_n(n) < 1$ for every dimension
$n \ge 2$. -/
theorem schlafliRegFn_table_ordering {n : ℕ} (hn : 2 ≤ n) :
    0 < schlafliRegFn n ((n : ℝ) + 1) ∧ schlafliRegFn n ((n : ℝ) + 1) < schlafliRegFn n n ∧
      schlafliRegFn n n < 1 := by
  have hanti := strictAntiOn_schlafliRegFn hn
  refine ⟨schlafliRegFn_pos hn (by linarith),
    hanti (show (n : ℝ) - 1 ≤ (n : ℝ) by linarith)
      (show (n : ℝ) - 1 ≤ (n : ℝ) + 1 by linarith) (by linarith), ?_⟩
  rw [← schlafliRegFn_self_sub_one n]
  exact hanti le_rfl (show (n : ℝ) - 1 ≤ (n : ℝ) by linarith) (by linarith)

end Papers.arxiv_2401_11517
