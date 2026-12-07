module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deeksha Tomer, Bankim Chandra Mandal,
   "Dirichlet-Neumann and Neumann-Neumann Waveform Relaxation Methods for PDEs with Time Delay",
   arXiv:2408.11171 (v2), https://arxiv.org/abs/2408.11171v2. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_11171.LaplaceBoundedKernel

import PaperLib.Analysis.Complex.SlitPlaneHyperbolic
import PaperLib.Analysis.LaplaceTransform.BromwichDelay
import PaperLib.Analysis.LaplaceTransform.BromwichHalfPlane
import PaperLib.Analysis.LaplaceTransform.BromwichParam
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bromwich Existence Witnesses for Bounded-Interval Hyperbolic and Neutral WR (`arXiv:2408.11171v2`)

Constructs genuine, `sorry`-free Bromwich Laplace-inversion witnesses under standard Lean axioms for
all positive subdomain lengths `a > 0`, `b > 0` (including general unequal subdomains `a ≠ b`),
wave/neutral speeds `c > 0` (`μ > 0`), delays `τ ≥ 0`, and arbitrary real parameters `lam, r, d, θ`,
establishing joint non-vacuity of the admissibility predicates and of all hypotheses of
`hyperbolic_dnwr_laplace_proof`, `hyperbolic_nnwr_laplace_proof`, `neutral_dnwr_laplace_proof`,
and `neutral_nnwr_laplace_proof`.
-/

public section

namespace Papers.arxiv_2408_11171

open Complex Filter LaplaceTransform MeasureTheory Set Topology

/-! ### 5. Hyperbolic and Neutral Dispersion Specifications (`τ ≥ 0`) -/

private lemma hyperbolic_q_slit_and_bounds {lam τ : ℝ} (hτ : 0 ≤ τ) {z : ℂ}
    (hz : |lam| + 2 ≤ z.re) :
    z ≠ 0 ∧
    1 - (lam : ℂ) * Complex.exp (-(τ : ℂ) * z) / z ^ 2 ∈ Complex.slitPlane ∧
    3 / 2 ≤ ‖(1 - (lam : ℂ) * Complex.exp (-(τ : ℂ) * z) / z ^ 2) ^ (1 / 2 : ℂ) + 1‖ := by
  have hz_re2 : 2 ≤ z.re := le_trans (by linarith [abs_nonneg lam]) hz
  have hz_ne : z ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0; simp only [Complex.zero_re] at hre; linarith
  have hnorm_z : z.re ≤ ‖z‖ := (le_abs_self z.re).trans (Complex.abs_re_le_norm z)
  have hz2_lb : 2 * (|lam| + 2) ≤ ‖z‖ ^ 2 := by nlinarith
  have hexp_le : ‖Complex.exp (-(τ : ℂ) * z)‖ ≤ 1 := by
    rw [Complex.norm_exp, _root_.neg_mul, Complex.neg_re, Complex.re_ofReal_mul]
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  have hterm_le : ‖(lam : ℂ) * Complex.exp (-(τ : ℂ) * z) / z ^ 2‖ < 1 / 2 := by
    rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    calc |lam| * ‖Complex.exp (-(τ : ℂ) * z)‖ / ‖z‖ ^ 2
        ≤ |lam| / (2 * (|lam| + 2)) := div_le_div₀ (abs_nonneg lam)
          (mul_le_of_le_one_right (abs_nonneg lam) hexp_le) (by positivity) hz2_lb
      _ < 1 / 2 := by rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith [abs_nonneg lam]
  set q : ℂ := 1 - (lam : ℂ) * Complex.exp (-(τ : ℂ) * z) / z ^ 2
  have hq_re : 1 / 2 ≤ q.re := by
    have hre : (1 - q).re ≤ ‖1 - q‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
    have hsub : 1 - q = (lam : ℂ) * Complex.exp (-(τ : ℂ) * z) / z ^ 2 := by dsimp [q]; ring
    have hre_sub : (1 - q).re = 1 - q.re := by simp only [Complex.sub_re, Complex.one_re]
    linarith [hterm_le, hre_sub, congrArg norm hsub]
  have hq_slit : q ∈ Complex.slitPlane := Or.inl (by linarith)
  have hr_re : Real.sqrt (1 / 2) ≤ (q ^ (1 / 2 : ℂ)).re := by
    rw [Complex.re_cpow_half_eq_sqrt hq_slit]
    exact Real.sqrt_le_sqrt (by linarith [Complex.abs_re_le_norm q, le_abs_self q.re, hq_re])
  have hr_norm : 3 / 2 ≤ ‖q ^ (1 / 2 : ℂ) + 1‖ := by
    have hre_ge : 3 / 2 ≤ (q ^ (1 / 2 : ℂ) + 1).re := by
      have hsqrt : (1 : ℝ) / 2 ≤ Real.sqrt (1 / 2) := Real.le_sqrt_of_sq_le (by norm_num)
      rw [Complex.add_re, Complex.one_re]; linarith
    exact hre_ge.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  exact ⟨hz_ne, hq_slit, hr_norm⟩

private lemma hyperbolicDispSpec {c lam τ : ℝ} (hc : 0 < c) (hτ : 0 ≤ τ) :
    DispSpec (|lam| + 2) (1 / c) (1 / c) (hyperbolicDispersion c lam τ) := by
  refine ⟨by positivity, by positivity, by linarith [abs_nonneg lam], ?_, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨hz_ne, hq_slit, _⟩ := hyperbolic_q_slit_and_bounds hτ (mem_ofPred_eq.mp hz).le
    exact (differentiableAt_hyperbolicDispersion c lam τ hz_ne hq_slit).differentiableWithinAt
  · intro z hz
    exact hyperbolicDispersion_star c lam τ (hyperbolic_q_slit_and_bounds hτ hz.le).2.1
  all_goals
    intro z hz
    obtain ⟨hz_ne, _, hr_norm⟩ := hyperbolic_q_slit_and_bounds hτ hz
    set q : ℂ := 1 - (lam : ℂ) * Complex.exp (-(τ : ℂ) * z) / z ^ 2
    set r : ℂ := q ^ (1 / 2 : ℂ)
    have hr1_ne : r + 1 ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hr_norm; norm_num at hr_norm
    have hr_sub : r - 1 = -((lam : ℂ) * Complex.exp (-(τ : ℂ) * z)) / (z ^ 2 * (r + 1)) := by
      have hdiff : (r - 1) * (r + 1) = r ^ 2 - 1 := by ring
      rw [Complex.cpow_half_sq] at hdiff
      have hq1 : q - 1 = -((lam : ℂ) * Complex.exp (-(τ : ℂ) * z)) / z ^ 2 := by dsimp [q]; ring
      rw [hq1] at hdiff
      exact eq_div_of_mul_eq (mul_ne_zero (pow_ne_zero 2 hz_ne) hr1_ne) <| by
        calc (r - 1) * (z ^ 2 * (r + 1)) = ((r - 1) * (r + 1)) * z ^ 2 := by ring
          _ = (-((lam : ℂ) * Complex.exp (-(τ : ℂ) * z)) / z ^ 2) * z ^ 2 := by rw [hdiff]
          _ = -((lam : ℂ) * Complex.exp (-(τ : ℂ) * z)) := by field_simp [pow_ne_zero 2 hz_ne]
    have hω_sub : hyperbolicDispersion c lam τ z - z / (c : ℂ) =
        -((lam : ℂ) * Complex.exp (-(τ : ℂ) * z)) / ((c : ℂ) * z * (r + 1)) := by
      rw [hyperbolicDispersion_apply]
      change (z / (c : ℂ)) * r - z / (c : ℂ) = _
      rw [show (z / (c : ℂ)) * r - z / (c : ℂ) = (z / (c : ℂ)) * (r - 1) by ring, hr_sub]
      field_simp [Complex.ofReal_ne_zero.mpr hc.ne', hz_ne, hr1_ne]
    have hz_re2 : 2 ≤ z.re := le_trans (by linarith [abs_nonneg lam]) hz
    have hnorm_z : |lam| + 2 ≤ ‖z‖ := hz.trans ((le_abs_self z.re).trans (Complex.abs_re_le_norm z))
    have hexp_le : ‖Complex.exp (-(τ : ℂ) * z)‖ ≤ 1 := by
      rw [Complex.norm_exp, _root_.neg_mul, Complex.neg_re, Complex.re_ofReal_mul]
      exact Real.exp_le_one_iff.mpr (by nlinarith)
    have hdiff_le : ‖hyperbolicDispersion c lam τ z - z / (c : ℂ)‖ ≤ 1 / c := by
      rw [hω_sub, norm_div, norm_neg, norm_mul, norm_mul, norm_mul,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hc]
      have hden : c * (|lam| + 2) * (3 / 2) ≤ c * ‖z‖ * ‖r + 1‖ :=
        mul_le_mul (mul_le_mul_of_nonneg_left hnorm_z hc.le) hr_norm (by norm_num) (by positivity)
      calc |lam| * ‖Complex.exp (-(τ : ℂ) * z)‖ / (c * ‖z‖ * ‖r + 1‖)
          ≤ |lam| / (c * (|lam| + 2) * (3 / 2)) := div_le_div₀ (abs_nonneg lam)
            (mul_le_of_le_one_right (abs_nonneg lam) hexp_le) (by positivity) hden
        _ ≤ 1 / c := by rw [div_le_div_iff₀ (by positivity) hc]; nlinarith [abs_nonneg lam]
  · have hre_sub : |(hyperbolicDispersion c lam τ z).re - z.re / c| ≤ 1 / c :=
      calc |(hyperbolicDispersion c lam τ z).re - z.re / c|
          = |(hyperbolicDispersion c lam τ z - z / (c : ℂ)).re| := by
            simp [Complex.sub_re, Complex.div_ofReal_re]
        _ ≤ ‖hyperbolicDispersion c lam τ z - z / (c : ℂ)‖ := Complex.abs_re_le_norm _
        _ ≤ 1 / c := hdiff_le
    linarith [(abs_le.mp hre_sub).1, div_le_div_of_nonneg_right (by linarith : (1 : ℝ) ≤ z.re - 1)
      hc.le, show (z.re - 1) / c = z.re / c - 1 / c by ring]
  · calc ‖hyperbolicDispersion c lam τ z‖
        = ‖(hyperbolicDispersion c lam τ z - z / (c : ℂ)) + z / (c : ℂ)‖ := by ring_nf
      _ ≤ ‖hyperbolicDispersion c lam τ z - z / (c : ℂ)‖ + ‖z / (c : ℂ)‖ := norm_add_le _ _
      _ ≤ 1 / c + ‖z‖ / c := by
          rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]; linarith
      _ = (1 / c) * (1 + ‖z‖) := by ring

private noncomputable def neutralSigma0 (c r d τ : ℝ) : ℝ :=
  if τ = 0 then |r| + |d| + 2 else max (|r| + |d| + 2) (4 * c ^ 2 / τ + 1)

private lemma neutralSigma0_ge (c r d τ : ℝ) : |r| + |d| + 2 ≤ neutralSigma0 c r d τ := by
  dsimp [neutralSigma0]; split_ifs <;> [exact le_rfl; exact le_max_left _ _]

private lemma neutral_estimates {μ c r d τ : ℝ} (hμ : 0 < μ) (hτ : 0 ≤ τ) {z : ℂ}
    (hz : neutralSigma0 c r d τ ≤ z.re) :
    1 + (c : ℂ) ^ 2 * Complex.exp (-(τ : ℂ) * z) ≠ 0 ∧
    (z - (r : ℂ) - (d : ℂ) * Complex.exp (-(τ : ℂ) * z)) /
      (1 + (c : ℂ) ^ 2 * Complex.exp (-(τ : ℂ) * z)) ∈ Complex.slitPlane ∧
    1 / (2 * μ * (1 + c ^ 2)) ≤ (neutralDispersion μ c r d τ z).re ∧
    ‖neutralDispersion μ c r d τ z‖ ≤
      ((1 + (4 / 3) * (1 + |r| + |d|)) / μ) * (1 + ‖z‖) := by
  have hz_rd : |r| + |d| + 2 ≤ z.re := (neutralSigma0_ge c r d τ).trans hz
  have hz_re_pos : 0 ≤ z.re := by linarith [abs_nonneg r, abs_nonneg d]
  have hexp_le_one : Real.exp (-(τ * z.re)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  set u : ℂ := (c : ℂ) ^ 2 * Complex.exp (-(τ : ℂ) * z)
  set B : ℂ := 1 + u; set A : ℂ := z - (r : ℂ) - (d : ℂ) * Complex.exp (-(τ : ℂ) * z)
  set W : ℂ := A / B
  have hd_norm : ‖(d : ℂ) * Complex.exp (-(τ : ℂ) * z)‖ ≤ |d| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp, _root_.neg_mul,
      Complex.neg_re, Complex.re_ofReal_mul]
    exact mul_le_of_le_one_right (abs_nonneg d) hexp_le_one
  have hA_re : 2 ≤ A.re := by
    have hd_le := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans hd_norm)
    change 2 ≤ (z - (r : ℂ) - (d : ℂ) * Complex.exp (-(τ : ℂ) * z)).re
    rw [Complex.sub_re, Complex.sub_re, Complex.ofReal_re]; linarith [le_abs_self r]
  have hA_lb : 2 ≤ ‖A‖ := hA_re.trans ((le_abs_self A.re).trans (Complex.abs_re_le_norm A))
  have hA_ub : ‖A‖ ≤ (1 + |r| + |d|) * (1 + ‖z‖) := by
    have hzr : ‖z - (r : ℂ)‖ ≤ ‖z‖ + |r| := by simpa [Complex.norm_real] using norm_sub_le z (r : ℂ)
    have h1 := norm_sub_le (z - (r : ℂ)) ((d : ℂ) * Complex.exp (-(τ : ℂ) * z))
    have h2 : ‖z‖ + |r| + |d| ≤ (1 + |r| + |d|) * (1 + ‖z‖) := by
      have := mul_nonneg (by linarith [abs_nonneg r, abs_nonneg d] : 0 ≤ |r| + |d|) (norm_nonneg z)
      linarith
    linarith
  have hB_common : B ≠ 0 ∧ 3 / 4 ≤ ‖B‖ ∧ W ∈ Complex.slitPlane ∧
      1 / (2 * μ * (1 + c ^ 2)) ≤ (neutralDispersion μ c r d τ z).re := by
    rcases eq_or_lt_of_le hτ with rfl | hτ_pos
    · have hB_eq : B = ((1 + c ^ 2 : ℝ) : ℂ) := by simp [B, u]
      have hB_pos : 1 ≤ 1 + c ^ 2 := by linarith [sq_nonneg c]
      have hB_ne : B ≠ 0 := by rw [hB_eq]; exact Complex.ofReal_ne_zero.mpr (by linarith)
      have hB_lb : 3 / 4 ≤ ‖B‖ := by
        rw [hB_eq, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
      have hW_re : 2 / (1 + c ^ 2) ≤ W.re := by
        rw [show W = A / ((1 + c ^ 2 : ℝ) : ℂ) from by dsimp [W]; rw [hB_eq],
          Complex.div_ofReal_re]
        exact div_le_div_of_nonneg_right hA_re (by linarith)
      have hW_slit : W ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inl (lt_of_lt_of_le (by positivity) hW_re))
      have hsq_lb : (1 / (1 + c ^ 2)) ^ 2 ≤ (W ^ (1 / 2 : ℂ)).re ^ 2 := by
        rw [Complex.sq_re_cpow_half hW_slit]
        have h1c : 1 / (1 + c ^ 2) ^ 2 ≤ 2 / (1 + c ^ 2) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_nonneg c]
        calc (1 / (1 + c ^ 2)) ^ 2 = 1 / (1 + c ^ 2) ^ 2 := by rw [div_pow, one_pow]
          _ ≤ 2 / (1 + c ^ 2) := h1c
          _ ≤ W.re := hW_re
          _ ≤ (‖W‖ + W.re) / 2 := by
              linarith [(le_abs_self W.re).trans (Complex.abs_re_le_norm W)]
      have hre_cpow : 1 / (2 * (1 + c ^ 2)) ≤ (W ^ (1 / 2 : ℂ)).re := by
        have hle := Real.le_sqrt_of_sq_le hsq_lb
        rw [Real.sqrt_sq (Complex.re_cpow_half_pos hW_slit).le] at hle
        linarith [div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith : 1 + c ^ 2 ≤
          2 * (1 + c ^ 2))]
      refine ⟨hB_ne, hB_lb, hW_slit, ?_⟩
      rw [neutralDispersion_apply, Complex.div_ofReal_re]
      change 1 / (2 * μ * (1 + c ^ 2)) ≤ (W ^ (1 / 2 : ℂ)).re / μ
      rw [show 1 / (2 * μ * (1 + c ^ 2)) = (1 / (2 * (1 + c ^ 2))) / μ by
        rw [div_div]; congr 1; ring]
      exact div_le_div_of_nonneg_right hre_cpow hμ.le
    · have hz_c : 4 * c ^ 2 / τ + 1 ≤ z.re := by
        dsimp [neutralSigma0] at hz
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hτ_pos.ne')] at hz
        exact (le_max_right _ _).trans hz
      have hc_exp : c ^ 2 * Real.exp (-(τ * z.re)) ≤ 1 / 4 := by
        have hm := mul_le_mul_of_nonneg_right hz_c hτ
        have hdiv : (4 * c ^ 2 / τ + 1) * τ = 4 * c ^ 2 + τ := by field_simp [hτ_pos.ne']
        have h2 : 4 * c ^ 2 ≤ Real.exp (τ * z.re) := by linarith [Real.add_one_le_exp (τ * z.re)]
        have h3 : 4 * c ^ 2 * Real.exp (-(τ * z.re)) ≤ 1 := by
          have hexp : Real.exp (τ * z.re) * Real.exp (-(τ * z.re)) = 1 := by
            rw [← Real.exp_add]; simp
          nlinarith [(Real.exp_pos (-(τ * z.re))).le]
        linarith
      have hu_norm : ‖u‖ ≤ 1 / 4 := by
        have hnorm_eq : ‖u‖ = c ^ 2 * Real.exp (-(τ * z.re)) := by
          dsimp [u]; rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
            Complex.norm_exp, _root_.neg_mul, Complex.neg_re, Complex.re_ofReal_mul]
        linarith
      have hB_re : 3 / 4 ≤ B.re := by
        change 3 / 4 ≤ (1 + u).re; rw [Complex.add_re, Complex.one_re]
        linarith [(abs_le.mp (Complex.abs_re_le_norm u)).1]
      have hB_ne : B ≠ 0 := fun h0 ↦ by
        have h := congrArg Complex.re h0; simp only [Complex.zero_re] at h; linarith
      have hB_lb : 3 / 4 ≤ ‖B‖ := hB_re.trans ((le_abs_self B.re).trans (Complex.abs_re_le_norm B))
      have hB_ub : ‖B‖ ≤ 5 / 4 := by
        have := norm_add_le (1 : ℂ) u; rw [norm_one] at this; linarith
      have hW_slit : W ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff]; by_contra hnot; push Not at hnot
        have hW_eq : W = (W.re : ℂ) := by apply Complex.ext <;> simp [hnot.2]
        have hAre_eq : A.re = W.re * B.re := by
          rw [show A = (W.re : ℂ) * B from by rw [← hW_eq]; exact (div_mul_cancel₀ A hB_ne).symm,
            Complex.re_ofReal_mul]
        have : W.re * B.re ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hnot.1 (by linarith)
        linarith
      set Bc : ℂ := (starRingEnd ℂ) B
      have hBc_ne : Bc ≠ 0 := (map_ne_zero_iff (starRingEnd ℂ) (RingHom.injective _)).mpr hB_ne
      have hBB : B * Bc = ((‖B‖ ^ 2 : ℝ) : ℂ) := by
        apply Complex.ext
        · dsimp [Bc]; simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg,
            sub_neg_eq_add]; simpa [sq, Complex.normSq_apply] using Complex.normSq_eq_norm_sq B
        · dsimp [Bc]; simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
      have hW_conj : W = (A * Bc) / ((‖B‖ ^ 2 : ℝ) : ℂ) := by
        dsimp [W]; rw [← hBB, mul_div_mul_right A B hBc_ne]
      have hAB_norm : (3 / 4) * ‖A‖ ≤ ‖A * Bc‖ := by
        rw [norm_mul, show ‖Bc‖ = ‖B‖ from Complex.norm_conj B, mul_comm (3 / 4)]
        exact mul_le_mul_of_nonneg_left hB_lb (norm_nonneg A)
      have hAu_re : -(1 / 4) * ‖A‖ ≤ (A * (starRingEnd ℂ) u).re := by
        have h1 : |(A * (starRingEnd ℂ) u).re| ≤ (1 / 4) * ‖A‖ :=
          (Complex.abs_re_le_norm _).trans (by
            rw [norm_mul, Complex.norm_conj]
            exact (mul_le_mul_of_nonneg_left hu_norm (norm_nonneg A)).trans_eq (by ring))
        rw [neg_mul]; exact (abs_le.mp h1).1
      have hre_add : (A * Bc).re = A.re + (A * (starRingEnd ℂ) u).re := by
        dsimp [Bc, B]; rw [map_add, map_one, mul_add, mul_one, Complex.add_re]
      have hB2_ub : ‖B‖ ^ 2 ≤ 25 / 16 := by nlinarith [norm_nonneg B]
      have hW_sum : 1 / 2 ≤ ‖W‖ + W.re := by
        rw [hW_conj, norm_div, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
          Complex.div_ofReal_re, ← add_div, le_div_iff₀ (by positivity : 0 < ‖B‖ ^ 2)]
        linarith
      have h12 : 1 / (2 * μ * (1 + c ^ 2)) ≤ 1 / (2 * μ) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith [sq_nonneg c])
      refine ⟨hB_ne, hB_lb, hW_slit, h12.trans ?_⟩
      rw [neutralDispersion_apply, Complex.div_ofReal_re, show (1 : ℝ) / (2 * μ) =
        (1 / 2) / μ by ring]
      refine div_le_div_of_nonneg_right ?_ hμ.le
      have hsq1 : (1 / 2 : ℝ) ^ 2 ≤ (W ^ (1 / 2 : ℂ)).re ^ 2 := by
        rw [Complex.sq_re_cpow_half hW_slit]; linarith
      have hle := Real.le_sqrt_of_sq_le hsq1
      rwa [Real.sqrt_sq (Complex.re_cpow_half_pos hW_slit).le] at hle
  obtain ⟨hB_ne, hB_lb, hW_slit, hre_lb⟩ := hB_common
  have hnorm_ub : ‖neutralDispersion μ c r d τ z‖ ≤
      ((1 + (4 / 3) * (1 + |r| + |d|)) / μ) * (1 + ‖z‖) := by
    have hW_norm : ‖W‖ ≤ (4 / 3) * (1 + |r| + |d|) * (1 + ‖z‖) := by
      dsimp [W]; rw [norm_div, div_le_iff₀ (by linarith : 0 < ‖B‖)]
      have hm := mul_le_mul_of_nonneg_right hB_lb
        (by positivity : 0 ≤ (4 / 3) * (1 + |r| + |d|) * (1 + ‖z‖))
      linarith
    have hsqrt_le : Real.sqrt ‖W‖ ≤ 1 + ‖W‖ := by
      rcases le_total ‖W‖ 1 with h1 | h1
      · linarith [Real.sqrt_le_one.mpr h1, norm_nonneg W]
      · have hsq : Real.sqrt ‖W‖ ≤ ‖W‖ := by
          have hs := Real.sqrt_le_sqrt (by nlinarith : ‖W‖ ≤ ‖W‖ ^ 2)
          rwa [Real.sqrt_sq (norm_nonneg W)] at hs
        linarith
    have hcpow_le : ‖W ^ (1 / 2 : ℂ)‖ ≤ (1 + (4 / 3) * (1 + |r| + |d|)) * (1 + ‖z‖) := by
      rw [Complex.norm_cpow_half]
      have hz1 : ‖W‖ ≤ (4 / 3) * (1 + |r| + |d|) * (1 + ‖z‖) := hW_norm
      nlinarith [norm_nonneg z]
    rw [neutralDispersion_apply, norm_div, Complex.norm_real, Real.norm_of_nonneg hμ.le,
      div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hcpow_le hμ.le
  exact ⟨hB_ne, hW_slit, hre_lb, hnorm_ub⟩

private lemma neutralDispSpec {μ c r d τ : ℝ} (hμ : 0 < μ) (hτ : 0 ≤ τ) :
    DispSpec (neutralSigma0 c r d τ) (1 / (2 * μ * (1 + c ^ 2)))
      ((1 + (4 / 3) * (1 + |r| + |d|)) / μ) (neutralDispersion μ c r d τ) := by
  refine ⟨by positivity, by positivity,
    le_trans (by linarith [abs_nonneg r, abs_nonneg d]) (neutralSigma0_ge c r d τ),
    fun z hz ↦ ?_, fun z hz ↦ ?_,
    fun z hz ↦ (neutral_estimates hμ hτ hz).2.2.1,
    fun z hz ↦ (neutral_estimates hμ hτ hz).2.2.2⟩
  · obtain ⟨hden, hslit, _⟩ := neutral_estimates hμ hτ (mem_ofPred_eq.mp hz).le
    exact (differentiableAt_neutralDispersion μ c r d τ hden hslit).differentiableWithinAt
  · exact neutralDispersion_star μ c r d τ (neutral_estimates hμ hτ hz.le).2.1

/-! ### 6. Shared Left Admissibility, WR Sequence Builders, and 6 Existence Theorems -/

private lemma isLaplaceAdmissibleHyperbolicLeft_leftBVP {L c lam τ C_c : ℝ}
    {coeff : ℂ → ℂ} (isNeu : Bool) (hL : 0 < L) (hc : 0 < c) (hτ : 0 ≤ τ)
    (hcoeff : CoeffSpec (|lam| + 2) C_c coeff) :
    let σ : ℝ := (|lam| + 2) + 1
    let M : ℂ → ℂ := fun z ↦ coeff z * bromwichOrder7Hat 0 z
    IsLaplaceAdmissibleHyperbolicLeft L c lam τ (σ + 1)
      (fun x t ↦
        bromwichHalfPlaneReal σ
          (fun z ↦ leftBVP L isNeu (hyperbolicDispersion c lam τ) M z x) t) := by
  intro σ M
  have hd := hyperbolicDispSpec (lam := lam) hc hτ
  have hσ : |lam| + 2 < σ := by dsimp [σ]; linarith
  have hσ_pos : 0 < σ := by dsimp [σ]; linarith [abs_nonneg lam]
  have hparam := leftBVP_hasParamVerticalDecay isNeu hd hcoeff hL
  rw [isLaplaceAdmissibleHyperbolicLeft_iff]
  refine ⟨fun x hx t ht ↦ bromwichHalfPlaneReal_eq_zero_of_nonpos
      ((leftBVP_decays isNeu hd hcoeff hL hx).1.mono_order (Nat.zero_le 5)) hσ ht,
    fun x hx ↦ ?_, fun x hx t _ ↦ ?_, fun t _ ↦ ?_, fun s hs ↦ ⟨?_, ?_⟩⟩
  · rw [timeDeriv_apply]
    have hit := iteratedDeriv_bromwichHalfPlaneReal
      ((leftBVP_decays isNeu hd hcoeff hL (Ioo_subset_Icc_self hx)).1.mono_order (by omega : 1 ≤ 5))
      hσ le_rfl 0
    simp only [iteratedDeriv_one, pow_one] at hit
    change deriv (bromwichHalfPlaneReal σ (fun z ↦
      leftBVP L isNeu (hyperbolicDispersion c lam τ) M z x)) 0 = 0
    rw [hit]
    exact bromwichHalfPlaneReal_eq_zero_of_nonpos
      ((leftBVP_decays isNeu hd hcoeff hL (Ioo_subset_Icc_self hx)).1.mono_order
        (by omega : 1 ≤ 5)).mul_id hσ le_rfl
  · exact hyperbolicDelayOp_bromwich_eq_zero hc.ne' hτ hσ hσ_pos isOpen_Ioo hparam
      (fun z _ x _ ↦ leftBVP_iteratedDeriv2 L isNeu _ M z x) hx
      (leftBVP_decays isNeu hd hcoeff hL (Ioo_subset_Icc_self hx)).1
      (leftBVP_decays isNeu hd hcoeff hL (Ioo_subset_Icc_self hx)).2.2 t
  · have h0 : (fun z : ℂ ↦ leftBVP L isNeu (hyperbolicDispersion c lam τ) M z (-L)) = fun _ ↦ 0 :=
      funext (leftBVP_outer L isNeu _ M)
    rw [h0, bromwichHalfPlaneReal_zero]
  · exact hasHyperbolicSliceReg_bromwich hσ hs isOpen_Ioo Subset.rfl hparam
      (fun x hx ↦ (leftBVP_decays isNeu hd hcoeff hL (Ioo_subset_Icc_self hx)).1)
      (fun x hx ↦ (leftBVP_decays isNeu hd hcoeff hL (Ioo_subset_Icc_self hx)).2.2)
      (fun z _ x _ ↦ leftBVP_iteratedDeriv2 L isNeu _ M z x)
  · exact leftBVP_hasIntervalLaplaceReg isNeu hd hcoeff hL (by dsimp [σ] at hs; linarith)

private lemma isLaplaceAdmissibleNeutralLeft_leftBVP {L μ c r d τ C_c : ℝ}
    {coeff : ℂ → ℂ} (isNeu : Bool) (hL : 0 < L) (hμ : 0 < μ) (hτ : 0 ≤ τ)
    (hcoeff : CoeffSpec (neutralSigma0 c r d τ) C_c coeff) :
    let σ : ℝ := neutralSigma0 c r d τ + 1
    let M : ℂ → ℂ := fun z ↦ coeff z * bromwichOrder7Hat 0 z
    IsLaplaceAdmissibleNeutralLeft L μ c r d τ (σ + 1)
      (fun x t ↦ bromwichHalfPlaneReal σ
        (fun z ↦ leftBVP L isNeu (neutralDispersion μ c r d τ) M z x) t) := by
  intro σ M
  have hd := neutralDispSpec (c := c) (r := r) (d := d) hμ hτ
  have hσ : neutralSigma0 c r d τ < σ := by dsimp [σ]; linarith
  have hparam := leftBVP_hasParamVerticalDecay isNeu hd hcoeff hL
  have hden (y : ℝ) : 1 + (c : ℂ) ^ 2 * Complex.exp
      (-(τ : ℂ) * ((σ : ℂ) + (y : ℂ) * Complex.I)) ≠ 0 :=
    (neutral_estimates (c := c) (r := r) (d := d) hμ hτ (by simp [σ])).1
  rw [isLaplaceAdmissibleNeutralLeft_iff]
  refine ⟨fun x hx t ht ↦ bromwichHalfPlaneReal_eq_zero_of_nonpos
      ((leftBVP_decays isNeu hd hcoeff hL hx).1.mono_order (Nat.zero_le 5)) hσ ht,
    fun x hx t _ ↦ ?_, fun t _ ↦ ?_, fun s hs ↦ ⟨?_, ?_⟩⟩
  · exact neutralDelayOp_bromwich_eq_zero hμ.ne' hτ hσ hden isOpen_Ioo hparam
      (fun z _ x _ ↦ leftBVP_iteratedDeriv2 L isNeu _ M z x) hx
      (leftBVP_decays isNeu hd hcoeff hL (Ioo_subset_Icc_self hx)).1
      (leftBVP_decays isNeu hd hcoeff hL (Ioo_subset_Icc_self hx)).2.2 t
  · have h0 : (fun z : ℂ ↦ leftBVP L isNeu (neutralDispersion μ c r d τ) M z (-L)) = fun _ ↦ 0 :=
      funext (leftBVP_outer L isNeu _ M)
    rw [h0, bromwichHalfPlaneReal_zero]
  · exact hasNeutralSliceReg_bromwich hσ hs isOpen_Ioo Subset.rfl hparam
      (fun x hx ↦ (leftBVP_decays isNeu hd hcoeff hL (Ioo_subset_Icc_self hx)).1)
      (fun x hx ↦ (leftBVP_decays isNeu hd hcoeff hL (Ioo_subset_Icc_self hx)).2.2)
      (fun z _ x _ ↦ leftBVP_iteratedDeriv2 L isNeu _ M z x)
  · exact leftBVP_hasIntervalLaplaceReg isNeu hd hcoeff hL (by dsimp [σ] at hs; linarith)

private lemma dispSpec_sinh_cosh_ne_zero_at {σ₀ δ C L σ : ℝ} {disp : ℂ → ℂ}
    (hd : DispSpec σ₀ δ C disp) (hL : 0 < L) (hσ : σ₀ ≤ σ) (y : ℝ) :
    Complex.sinh (disp ((σ : ℂ) + (y : ℂ) * Complex.I) * (L : ℂ)) ≠ 0 ∧
    Complex.cosh (disp ((σ : ℂ) + (y : ℂ) * Complex.I) * (L : ℂ)) ≠ 0 := by
  refine dispSpec_sinh_cosh_ne_zero hd hL ?_
  simpa only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero] using hσ

private lemma dnwr_seq_identities {σ₀ δ C a b : ℝ} (θ : ℝ) {disp : ℂ → ℂ}
    (hd : DispSpec σ₀ δ C disp) (ha : 0 < a) (hb : 0 < b) :
    let σ : ℝ := σ₀ + 1
    let H_hat : ℕ → ℂ → ℂ := fun k z ↦
      intervalDNWRFactor (θ : ℂ) a b (disp z) ^ k * bromwichOrder7Hat 0 z
    let h : ℕ → ℝ → ℝ := fun k t ↦ bromwichHalfPlaneReal σ (H_hat k) t
    let e₁ : ℕ → ℝ → ℝ → ℝ := fun k ↦ Nat.casesOn k 0 fun m x t ↦
      bromwichHalfPlaneReal σ (fun z ↦ leftBVP a false disp (H_hat m) z x) t
    let e₂_left : ℕ → ℝ → ℝ → ℝ := fun m x t ↦ bromwichHalfPlaneReal σ
      (fun z ↦ leftBVP b true disp (fun w ↦
        -(intervalDNWRFactor (θ : ℂ) a b (disp w) ^ m * Complex.coth (disp w * a)) *
          bromwichOrder7Hat 0 w) z x) t
    let e₂ : ℕ → ℝ → ℝ → ℝ := fun k ↦ Nat.casesOn k 0 fun m ↦ reflectOrigin (e₂_left m)
    (∀ k : ℕ, ∀ t > 0, e₁ (k + 1) 0 t = h k t) ∧
    (∀ k : ℕ, ∀ t > 0, boundarySpatialDeriv (e₂ (k + 1)) (Icc 0 b) 0 t =
      boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t) ∧
    (∀ k : ℕ, ∀ t > 0, h (k + 1) t = dnwrUpdate θ (h k) (e₂ (k + 1) 0) t) ∧
    0 < h 0 1 := by
  intro σ H_hat h e₁ e₂_left e₂
  have hσ₀σ : σ₀ < σ := by dsimp [σ]; linarith
  obtain ⟨R_f, hR_f⟩ := coeffSpec_dnwrFactor θ hd ha hb
  have hH_dec (k : ℕ) : HasHalfPlaneDecay σ₀ 0 (H_hat k) :=
    (hasHalfPlaneDecay_coeff_mul_hat hd.sigma_ge (coeffSpec_pow hR_f k)).mono_order (Nat.zero_le 5)
  refine ⟨fun k t _ ↦ ?_, fun k t _ ↦ ?_, fun k t _ ↦ ?_, ?_⟩
  · simp only [e₁, h, bromwichHalfPlaneReal_def]
    refine congrArg Complex.re (bromwichHalfPlane_congr t fun y ↦ ?_)
    have hsa := (dispSpec_sinh_cosh_ne_zero_at hd ha hσ₀σ.le y).1
    simp only [leftBVP_def, denomBVP_def, Bool.false_eq_true, ↓reduceIte, Complex.ofReal_zero,
      zero_add]
    rw [mul_div_assoc, div_self hsa, mul_one]
  · change boundarySpatialDeriv (reflectOrigin (e₂_left k)) (Icc 0 b) 0 t = _
    rw [boundarySpatialDeriv_Icc_right_reflectOrigin,
      leftBVP_boundarySpatialDeriv_eq true hd
        (coeffSpec_neg (coeffSpec_mul (coeffSpec_pow hR_f k) (coeffSpec_coth hd ha))) hb t,
      leftBVP_boundarySpatialDeriv_eq false hd (coeffSpec_pow hR_f k) ha t,
      ← bromwichHalfPlaneReal_neg, bromwichHalfPlaneReal_def, bromwichHalfPlaneReal_def]
    refine congrArg Complex.re (bromwichHalfPlane_congr t fun y ↦ ?_)
    have hcb := (dispSpec_sinh_cosh_ne_zero_at hd hb hσ₀σ.le y).2
    simp only [leftBVPDeriv_def, denomBVP_def, ↓reduceIte, Bool.false_eq_true, Complex.ofReal_zero,
      zero_add, Complex.coth_def]
    rw [mul_div_assoc, div_self hcb, mul_one]
    ring
  · have htr : e₂ (k + 1) 0 t = bromwichHalfPlaneReal σ (fun z ↦
        -H_hat k z * Complex.coth (disp z * (a : ℂ)) * Complex.tanh (disp z * (b : ℂ))) t := by
      dsimp only [e₂]; rw [reflectOrigin_apply, neg_zero]
      dsimp only [e₂_left]; rw [bromwichHalfPlaneReal_def, bromwichHalfPlaneReal_def]
      refine congrArg Complex.re (bromwichHalfPlane_congr t fun y ↦ ?_)
      simp only [leftBVP_def, denomBVP_def, ↓reduceIte, Complex.ofReal_zero, zero_add,
        Complex.tanh_eq_sinh_div_cosh]
      dsimp only [H_hat]; ring
    have hdec_tr : HasHalfPlaneDecay σ₀ 0 (fun z ↦
        -H_hat k z * Complex.coth (disp z * (a : ℂ)) * Complex.tanh (disp z * (b : ℂ))) := by
      have hc2 := coeffSpec_mul (coeffSpec_neg (coeffSpec_mul (coeffSpec_pow hR_f k)
        (coeffSpec_coth hd ha))) (coeffSpec_tanh hd hb)
      have heq : (fun z ↦
          -H_hat k z * Complex.coth (disp z * (a : ℂ)) * Complex.tanh (disp z * (b : ℂ))) =
          fun z ↦ -(intervalDNWRFactor (θ : ℂ) a b (disp z) ^ k *
            Complex.coth (disp z * (a : ℂ))) * Complex.tanh (disp z * (b : ℂ)) *
            bromwichOrder7Hat 0 z :=
        funext fun z ↦ by dsimp only [H_hat]; ring
      rw [heq]
      exact (hasHalfPlaneDecay_coeff_mul_hat hd.sigma_ge hc2).mono_order (Nat.zero_le 5)
    rw [dnwrUpdate_apply, htr, ← bromwichHalfPlaneReal_ofReal_mul σ (1 - θ),
      ← bromwichHalfPlaneReal_ofReal_mul σ θ,
      ← bromwichHalfPlaneReal_add t ((hH_dec k).const_mul ((1 - θ : ℝ) : ℂ))
        (hdec_tr.const_mul (θ : ℂ)) hσ₀σ]
    dsimp only [h]; rw [bromwichHalfPlaneReal_def, bromwichHalfPlaneReal_def]
    refine congrArg Complex.re (bromwichHalfPlane_congr t fun y ↦ ?_)
    dsimp only [H_hat]; rw [pow_succ', intervalDNWRFactor_apply]; push_cast; ring
  · have hh0 : h 0 1 = bromwichOrder7Waveform 0 σ 1 := by
      change bromwichHalfPlaneReal σ (H_hat 0) 1 = bromwichHalfPlaneReal σ (bromwichOrder7Hat 0) 1
      rw [bromwichHalfPlaneReal_def, bromwichHalfPlaneReal_def]
      exact congrArg Complex.re (bromwichHalfPlane_congr 1 fun y ↦ by simp [H_hat])
    rw [hh0]
    exact bromwichOrder7Waveform_pos (by linarith [hd.sigma_ge]) zero_lt_one

private lemma nnwr_seq_identities {σ₀ δ C a b : ℝ} (θ : ℝ) {disp : ℂ → ℂ}
    (hd : DispSpec σ₀ δ C disp) (ha : 0 < a) (hb : 0 < b) :
    let σ : ℝ := σ₀ + 1
    let G_hat : ℕ → ℂ → ℂ := fun k z ↦
      intervalNNWRFactor (θ : ℂ) a b (disp z) ^ k * bromwichOrder7Hat 0 z
    let g : ℕ → ℝ → ℝ := fun k t ↦ bromwichHalfPlaneReal σ (G_hat k) t
    let e₁ : ℕ → ℝ → ℝ → ℝ := fun k ↦ Nat.casesOn k 0 fun m x t ↦
      bromwichHalfPlaneReal σ (fun z ↦ leftBVP a false disp (G_hat m) z x) t
    let e₂_left : ℕ → ℝ → ℝ → ℝ := fun m x t ↦
      bromwichHalfPlaneReal σ (fun z ↦ leftBVP b false disp (G_hat m) z x) t
    let e₂ : ℕ → ℝ → ℝ → ℝ := fun k ↦ Nat.casesOn k 0 fun m ↦ reflectOrigin (e₂_left m)
    let φ_hat : ℕ → ℂ → ℂ := fun m z ↦
      (intervalNNWRFactor (θ : ℂ) a b (disp z) ^ m * intervalNNWRPsi a b (disp z)) *
        bromwichOrder7Hat 0 z
    let φ₁ : ℕ → ℝ → ℝ → ℝ := fun k ↦ Nat.casesOn k 0 fun m x t ↦
      bromwichHalfPlaneReal σ (fun z ↦ leftBVP a true disp (φ_hat m) z x) t
    let φ₂_left : ℕ → ℝ → ℝ → ℝ := fun m x t ↦
      bromwichHalfPlaneReal σ (fun z ↦ leftBVP b true disp (φ_hat m) z x) t
    let φ₂ : ℕ → ℝ → ℝ → ℝ := fun k ↦ Nat.casesOn k 0 fun m ↦ reflectOrigin (φ₂_left m)
    (∀ k : ℕ, ∀ t > 0, e₁ (k + 1) 0 t = g k t) ∧
    (∀ k : ℕ, ∀ t > 0, e₂ (k + 1) 0 t = g k t) ∧
    (∀ k : ℕ, ∀ t > 0, boundarySpatialDeriv (φ₁ (k + 1)) (Icc (-a) 0) 0 t =
      boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t -
        boundarySpatialDeriv (e₂ (k + 1)) (Icc 0 b) 0 t) ∧
    (∀ k : ℕ, ∀ t > 0, boundarySpatialDeriv (φ₂ (k + 1)) (Icc 0 b) 0 t =
      -(boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t -
        boundarySpatialDeriv (e₂ (k + 1)) (Icc 0 b) 0 t)) ∧
    (∀ k : ℕ, ∀ t > 0, g (k + 1) t = nnwrUpdate θ (g k) (φ₁ (k + 1) 0) (φ₂ (k + 1) 0) t) ∧
    0 < g 0 1 := by
  intro σ G_hat g e₁ e₂_left e₂ φ_hat φ₁ φ₂_left φ₂
  have hσ₀σ : σ₀ < σ := by dsimp [σ]; linarith
  obtain ⟨R_f, hR_f⟩ := coeffSpec_nnwrFactor θ hd ha hb
  obtain ⟨R_p, hR_p⟩ := coeffSpec_nnwrPsi hd ha hb
  have hG_dec (k : ℕ) : HasHalfPlaneDecay σ₀ 0 (G_hat k) :=
    (hasHalfPlaneDecay_coeff_mul_hat hd.sigma_ge (coeffSpec_pow hR_f k)).mono_order (Nat.zero_le 5)
  have hjump_eq (k : ℕ) (t : ℝ) :
      boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t -
        boundarySpatialDeriv (e₂ (k + 1)) (Icc 0 b) 0 t =
      bromwichHalfPlaneReal σ (fun z ↦ φ_hat k z * disp z) t := by
    change _ - boundarySpatialDeriv (reflectOrigin (e₂_left k)) (Icc 0 b) 0 t = _
    rw [boundarySpatialDeriv_Icc_right_reflectOrigin, sub_neg_eq_add,
      leftBVP_boundarySpatialDeriv_eq false hd (coeffSpec_pow hR_f k) ha t,
      leftBVP_boundarySpatialDeriv_eq false hd (coeffSpec_pow hR_f k) hb t]
    have hda := (leftBVP_decays false hd (coeffSpec_pow hR_f k) ha
      (right_mem_Icc.mpr (neg_nonpos.mpr ha.le))).2.1.mono_order (Nat.zero_le 4)
    have hdb := (leftBVP_decays false hd (coeffSpec_pow hR_f k) hb
      (right_mem_Icc.mpr (neg_nonpos.mpr hb.le))).2.1.mono_order (Nat.zero_le 4)
    rw [← bromwichHalfPlaneReal_add t hda hdb hσ₀σ, bromwichHalfPlaneReal_def,
      bromwichHalfPlaneReal_def]
    refine congrArg Complex.re (bromwichHalfPlane_congr t fun y ↦ ?_)
    simp only [leftBVPDeriv_def, denomBVP_def, Bool.false_eq_true, ↓reduceIte, Complex.ofReal_zero,
      zero_add, Complex.coth_def, intervalNNWRPsi_apply, φ_hat]
    rw [mul_div_assoc, mul_div_assoc]; ring
  refine ⟨fun k t _ ↦ ?_, fun k t _ ↦ ?_, fun k t _ ↦ ?_, fun k t _ ↦ ?_, fun k t _ ↦ ?_, ?_⟩
  · simp only [e₁, g, bromwichHalfPlaneReal_def]
    refine congrArg Complex.re (bromwichHalfPlane_congr t fun y ↦ ?_)
    have hsa := (dispSpec_sinh_cosh_ne_zero_at hd ha hσ₀σ.le y).1
    simp only [leftBVP_def, denomBVP_def, Bool.false_eq_true, ↓reduceIte, Complex.ofReal_zero,
      zero_add]
    rw [mul_div_assoc, div_self hsa, mul_one]
  · dsimp only [e₂]; rw [reflectOrigin_apply, neg_zero]
    simp only [e₂_left, g, bromwichHalfPlaneReal_def]
    refine congrArg Complex.re (bromwichHalfPlane_congr t fun y ↦ ?_)
    have hsb := (dispSpec_sinh_cosh_ne_zero_at hd hb hσ₀σ.le y).1
    simp only [leftBVP_def, denomBVP_def, Bool.false_eq_true, ↓reduceIte, Complex.ofReal_zero,
      zero_add]
    rw [mul_div_assoc, div_self hsb, mul_one]
  · rw [leftBVP_boundarySpatialDeriv_eq true hd
        (coeffSpec_mul (coeffSpec_pow hR_f k) hR_p) ha t,
      hjump_eq k t, bromwichHalfPlaneReal_def, bromwichHalfPlaneReal_def]
    refine congrArg Complex.re (bromwichHalfPlane_congr t fun y ↦ ?_)
    have hca := (dispSpec_sinh_cosh_ne_zero_at hd ha hσ₀σ.le y).2
    simp only [leftBVPDeriv_def, denomBVP_def, ↓reduceIte, Complex.ofReal_zero, zero_add]
    rw [mul_div_assoc, div_self hca, mul_one]
  · change boundarySpatialDeriv (reflectOrigin (φ₂_left k)) (Icc 0 b) 0 t = _
    rw [boundarySpatialDeriv_Icc_right_reflectOrigin,
      leftBVP_boundarySpatialDeriv_eq true hd (coeffSpec_mul (coeffSpec_pow hR_f k) hR_p) hb t,
      hjump_eq k t]
    congr 1
    rw [bromwichHalfPlaneReal_def, bromwichHalfPlaneReal_def]
    refine congrArg Complex.re (bromwichHalfPlane_congr t fun y ↦ ?_)
    have hcb := (dispSpec_sinh_cosh_ne_zero_at hd hb hσ₀σ.le y).2
    simp only [leftBVPDeriv_def, denomBVP_def, ↓reduceIte, Complex.ofReal_zero, zero_add]
    rw [mul_div_assoc, div_self hcb, mul_one]
  · have htr₁ : φ₁ (k + 1) 0 t = bromwichHalfPlaneReal σ
        (fun z ↦ φ_hat k z * Complex.tanh (disp z * (a : ℂ))) t := by
      simp only [φ₁, bromwichHalfPlaneReal_def]
      refine congrArg Complex.re (bromwichHalfPlane_congr t fun y ↦ ?_)
      simp [leftBVP_def, denomBVP_def, Complex.tanh_eq_sinh_div_cosh, mul_div_assoc]
    have htr₂ : φ₂ (k + 1) 0 t = bromwichHalfPlaneReal σ
        (fun z ↦ φ_hat k z * Complex.tanh (disp z * (b : ℂ))) t := by
      dsimp only [φ₂]; rw [reflectOrigin_apply, neg_zero]
      simp only [φ₂_left, bromwichHalfPlaneReal_def]
      refine congrArg Complex.re (bromwichHalfPlane_congr t fun y ↦ ?_)
      simp [leftBVP_def, denomBVP_def, Complex.tanh_eq_sinh_div_cosh, mul_div_assoc]
    have hdec₁ : HasHalfPlaneDecay σ₀ 0 (fun z ↦ φ_hat k z * Complex.tanh (disp z * (a : ℂ))) := by
      simpa only [φ_hat, mul_assoc, mul_comm (bromwichOrder7Hat 0 _)] using
        (hasHalfPlaneDecay_coeff_mul_hat hd.sigma_ge
          (coeffSpec_mul (coeffSpec_mul (coeffSpec_pow hR_f k) hR_p)
            (coeffSpec_tanh hd ha))).mono_order (Nat.zero_le 5)
    have hdec₂ : HasHalfPlaneDecay σ₀ 0 (fun z ↦ φ_hat k z * Complex.tanh (disp z * (b : ℂ))) := by
      simpa only [φ_hat, mul_assoc, mul_comm (bromwichOrder7Hat 0 _)] using
        (hasHalfPlaneDecay_coeff_mul_hat hd.sigma_ge
          (coeffSpec_mul (coeffSpec_mul (coeffSpec_pow hR_f k) hR_p)
            (coeffSpec_tanh hd hb))).mono_order (Nat.zero_le 5)
    rw [nnwrUpdate_apply, htr₁, htr₂, ← bromwichHalfPlaneReal_add t hdec₁ hdec₂ hσ₀σ,
      ← bromwichHalfPlaneReal_ofReal_mul σ θ,
      ← bromwichHalfPlaneReal_sub t (hG_dec k) ((hdec₁.add hdec₂).const_mul (θ : ℂ)) hσ₀σ]
    dsimp only [g]; rw [bromwichHalfPlaneReal_def, bromwichHalfPlaneReal_def]
    refine congrArg Complex.re (bromwichHalfPlane_congr t fun y ↦ ?_)
    set z : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
    have hsa : Complex.sinh (disp z * (a : ℂ)) ≠ 0 :=
      (dispSpec_sinh_cosh_ne_zero_at hd ha hσ₀σ.le y).1
    have hca : Complex.cosh (disp z * (a : ℂ)) ≠ 0 :=
      (dispSpec_sinh_cosh_ne_zero_at hd ha hσ₀σ.le y).2
    have hsb : Complex.sinh (disp z * (b : ℂ)) ≠ 0 :=
      (dispSpec_sinh_cosh_ne_zero_at hd hb hσ₀σ.le y).1
    have hcb : Complex.cosh (disp z * (b : ℂ)) ≠ 0 :=
      (dispSpec_sinh_cosh_ne_zero_at hd hb hσ₀σ.le y).2
    dsimp only [G_hat, φ_hat]
    rw [pow_succ', intervalNNWRFactor_apply, intervalNNWRPsi_apply, Complex.coth_def,
      Complex.coth_def, Complex.tanh_eq_sinh_div_cosh, Complex.tanh_eq_sinh_div_cosh]
    field_simp [hsa, hca, hsb, hcb]; ring
  · have hg0 : g 0 1 = bromwichOrder7Waveform 0 σ 1 := by
      change bromwichHalfPlaneReal σ (G_hat 0) 1 = bromwichHalfPlaneReal σ (bromwichOrder7Hat 0) 1
      rw [bromwichHalfPlaneReal_def, bromwichHalfPlaneReal_def]
      exact congrArg Complex.re (bromwichHalfPlane_congr 1 fun y ↦ by simp [G_hat])
    rw [hg0]
    exact bromwichOrder7Waveform_pos (by linarith [hd.sigma_ge]) zero_lt_one

private lemma leftBVP_dirichlet_trace_pos {σ₀ δ C L : ℝ} {disp : ℂ → ℂ}
    (hd : DispSpec σ₀ δ C disp) (hL : 0 < L) :
    0 < bromwichHalfPlaneReal (σ₀ + 1)
      (fun z ↦ leftBVP L false disp (fun w ↦ (1 : ℂ) * bromwichOrder7Hat 0 w) z 0) 1 := by
  have heq : bromwichHalfPlaneReal (σ₀ + 1)
      (fun z ↦ leftBVP L false disp (fun w ↦ (1 : ℂ) * bromwichOrder7Hat 0 w) z 0) 1 =
      bromwichOrder7Waveform 0 (σ₀ + 1) 1 := by
    change bromwichHalfPlaneReal (σ₀ + 1) _ 1 =
      bromwichHalfPlaneReal (σ₀ + 1) (bromwichOrder7Hat 0) 1
    rw [bromwichHalfPlaneReal_def, bromwichHalfPlaneReal_def]
    refine congrArg Complex.re (bromwichHalfPlane_congr 1 fun y ↦ ?_)
    have hsL := (dispSpec_sinh_cosh_ne_zero_at hd hL (by linarith : σ₀ ≤ σ₀ + 1) y).1
    simp only [leftBVP_def, denomBVP_def, Bool.false_eq_true, ↓reduceIte, Complex.ofReal_zero,
      zero_add, one_mul]
    rw [mul_div_assoc, div_self hsL, mul_one]
  rw [heq]; exact bromwichOrder7Waveform_pos (by linarith [hd.sigma_ge]) zero_lt_one

/-- **Non-vacuity (Hyperbolic Laplace admissibility)**: for all `0 < a, b, c` (including unequal
`a ≠ b`), `0 ≤ τ`, and arbitrary `lam`, there exist `s₀`, `uLeft`, and `uRight` satisfying
`IsLaplaceAdmissibleHyperbolicLeft` and `IsLaplaceAdmissibleHyperbolicRight` with `0 < uLeft 0 1`
and `0 < uRight 0 1`. -/
theorem exists_laplaceAdmissibleHyperbolicLeft_and_right {a b c lam τ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hτ : 0 ≤ τ) :
    ∃ (s₀ : ℝ) (uLeft uRight : ℝ → ℝ → ℝ),
      IsLaplaceAdmissibleHyperbolicLeft a c lam τ s₀ uLeft ∧
      IsLaplaceAdmissibleHyperbolicRight b c lam τ s₀ uRight ∧
      0 < uLeft 0 1 ∧ 0 < uRight 0 1 := by
  have hd := hyperbolicDispSpec (lam := lam) hc hτ
  have hc1 := coeffSpec_const_ofReal (|lam| + 2) 1
  refine ⟨(|lam| + 2) + 1 + 1, _, reflectOrigin _,
    isLaplaceAdmissibleHyperbolicLeft_leftBVP false ha hc hτ hc1,
    isLaplaceAdmissibleHyperbolicRight_reflectOrigin hb
      (isLaplaceAdmissibleHyperbolicLeft_leftBVP false hb hc hτ hc1),
    leftBVP_dirichlet_trace_pos hd ha, ?_⟩
  simpa [reflectOrigin_apply] using leftBVP_dirichlet_trace_pos hd hb

/-- **Non-vacuity (Theorem 3 — Hyperbolic DNWR)**: for all `0 < a, b, c` (including unequal
`a ≠ b`), `0 ≤ τ`, and arbitrary `lam, θ`, there exists a nontrivial sequence witnessing all
hypotheses of `hyperbolic_dnwr_laplace_proof` with `0 < h 0 1`. -/
theorem exists_nontrivial_hyperbolic_dnwr_laplace_seq {a b c lam τ : ℝ} (θ : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hτ : 0 ≤ τ) :
    ∃ (s₀ : ℝ) (h : ℕ → ℝ → ℝ) (e₁ e₂ : ℕ → ℝ → ℝ → ℝ),
      (∀ k : ℕ, IsLaplaceAdmissibleHyperbolicLeft a c lam τ s₀ (e₁ (k + 1))) ∧
      (∀ k : ℕ, ∀ t > 0, e₁ (k + 1) 0 t = h k t) ∧
      (∀ k : ℕ, IsLaplaceAdmissibleHyperbolicRight b c lam τ s₀ (e₂ (k + 1))) ∧
      (∀ k : ℕ, ∀ t > 0, boundarySpatialDeriv (e₂ (k + 1)) (Icc 0 b) 0 t =
        boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t) ∧
      (∀ k : ℕ, ∀ t > 0, h (k + 1) t = dnwrUpdate θ (h k) (e₂ (k + 1) 0) t) ∧
      0 < h 0 1 := by
  have hd := hyperbolicDispSpec (lam := lam) hc hτ
  obtain ⟨R_f, hR_f⟩ := coeffSpec_dnwrFactor θ hd ha hb
  obtain ⟨htr, hfl, hup, hpos⟩ := dnwr_seq_identities θ hd ha hb
  refine ⟨(|lam| + 2) + 1 + 1, _, _, _,
    fun k ↦ isLaplaceAdmissibleHyperbolicLeft_leftBVP false ha hc hτ (coeffSpec_pow hR_f k),
    htr,
    fun k ↦ isLaplaceAdmissibleHyperbolicRight_reflectOrigin hb
      (isLaplaceAdmissibleHyperbolicLeft_leftBVP true hb hc hτ
        (coeffSpec_neg (coeffSpec_mul (coeffSpec_pow hR_f k) (coeffSpec_coth hd ha)))),
    hfl, hup, hpos⟩

/-- **Non-vacuity (Theorem 4 — Hyperbolic NNWR)**: for all `0 < a, b, c` (including unequal
`a ≠ b`), `0 ≤ τ`, and arbitrary `lam, θ`, there exists a nontrivial sequence witnessing all
hypotheses of `hyperbolic_nnwr_laplace_proof` with `0 < g 0 1`. -/
theorem exists_nontrivial_hyperbolic_nnwr_laplace_seq {a b c lam τ : ℝ} (θ : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hτ : 0 ≤ τ) :
    ∃ (s₀ : ℝ) (g : ℕ → ℝ → ℝ) (e₁ e₂ φ₁ φ₂ : ℕ → ℝ → ℝ → ℝ),
      (∀ k : ℕ, IsLaplaceAdmissibleHyperbolicLeft a c lam τ s₀ (e₁ (k + 1))) ∧
      (∀ k : ℕ, ∀ t > 0, e₁ (k + 1) 0 t = g k t) ∧
      (∀ k : ℕ, IsLaplaceAdmissibleHyperbolicRight b c lam τ s₀ (e₂ (k + 1))) ∧
      (∀ k : ℕ, ∀ t > 0, e₂ (k + 1) 0 t = g k t) ∧
      (∀ k : ℕ, IsLaplaceAdmissibleHyperbolicLeft a c lam τ s₀ (φ₁ (k + 1))) ∧
      (∀ k : ℕ, ∀ t > 0, boundarySpatialDeriv (φ₁ (k + 1)) (Icc (-a) 0) 0 t =
        boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t -
          boundarySpatialDeriv (e₂ (k + 1)) (Icc 0 b) 0 t) ∧
      (∀ k : ℕ, IsLaplaceAdmissibleHyperbolicRight b c lam τ s₀ (φ₂ (k + 1))) ∧
      (∀ k : ℕ, ∀ t > 0, boundarySpatialDeriv (φ₂ (k + 1)) (Icc 0 b) 0 t =
        -(boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t -
          boundarySpatialDeriv (e₂ (k + 1)) (Icc 0 b) 0 t)) ∧
      (∀ k : ℕ, ∀ t > 0,
        g (k + 1) t = nnwrUpdate θ (g k) (φ₁ (k + 1) 0) (φ₂ (k + 1) 0) t) ∧
      0 < g 0 1 := by
  have hd := hyperbolicDispSpec (lam := lam) hc hτ
  obtain ⟨R_f, hR_f⟩ := coeffSpec_nnwrFactor θ hd ha hb
  obtain ⟨R_p, hR_p⟩ := coeffSpec_nnwrPsi hd ha hb
  obtain ⟨htr₁, htr₂, hfl₁, hfl₂, hup, hpos⟩ := nnwr_seq_identities θ hd ha hb
  refine ⟨(|lam| + 2) + 1 + 1, _, _, _, _, _,
    fun k ↦ isLaplaceAdmissibleHyperbolicLeft_leftBVP false ha hc hτ (coeffSpec_pow hR_f k),
    htr₁,
    fun k ↦ isLaplaceAdmissibleHyperbolicRight_reflectOrigin hb
      (isLaplaceAdmissibleHyperbolicLeft_leftBVP false hb hc hτ (coeffSpec_pow hR_f k)),
    htr₂,
    fun k ↦ isLaplaceAdmissibleHyperbolicLeft_leftBVP true ha hc hτ
      (coeffSpec_mul (coeffSpec_pow hR_f k) hR_p),
    hfl₁,
    fun k ↦ isLaplaceAdmissibleHyperbolicRight_reflectOrigin hb
      (isLaplaceAdmissibleHyperbolicLeft_leftBVP true hb hc hτ
        (coeffSpec_mul (coeffSpec_pow hR_f k) hR_p)),
    hfl₂, hup, hpos⟩

/-- **Non-vacuity (Neutral Laplace admissibility)**: for all `0 < a, b, μ` (including unequal
`a ≠ b`), `0 ≤ τ`, and arbitrary `c, r, d`, there exist `s₀`, `uLeft`, and `uRight` satisfying
`IsLaplaceAdmissibleNeutralLeft` and `IsLaplaceAdmissibleNeutralRight` with `0 < uLeft 0 1` and
`0 < uRight 0 1`. -/
theorem exists_laplaceAdmissibleNeutralLeft_and_right {a b μ c r d τ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hμ : 0 < μ) (hτ : 0 ≤ τ) :
    ∃ (s₀ : ℝ) (uLeft uRight : ℝ → ℝ → ℝ),
      IsLaplaceAdmissibleNeutralLeft a μ c r d τ s₀ uLeft ∧
      IsLaplaceAdmissibleNeutralRight b μ c r d τ s₀ uRight ∧
      0 < uLeft 0 1 ∧ 0 < uRight 0 1 := by
  have hd := neutralDispSpec (c := c) (r := r) (d := d) hμ hτ
  have hc1 := coeffSpec_const_ofReal (neutralSigma0 c r d τ) 1
  refine ⟨neutralSigma0 c r d τ + 1 + 1, _, reflectOrigin _,
    isLaplaceAdmissibleNeutralLeft_leftBVP false ha hμ hτ hc1,
    isLaplaceAdmissibleNeutralRight_reflectOrigin hb
      (isLaplaceAdmissibleNeutralLeft_leftBVP false hb hμ hτ hc1),
    leftBVP_dirichlet_trace_pos hd ha, ?_⟩
  simpa [reflectOrigin_apply] using leftBVP_dirichlet_trace_pos hd hb

/-- **Non-vacuity (Theorem 5 — Neutral DNWR)**: for all `0 < a, b, μ` (including unequal
`a ≠ b`), `0 ≤ τ`, and arbitrary `c, r, d, θ`, there exists a nontrivial sequence witnessing all
hypotheses of `neutral_dnwr_laplace_proof` with `0 < h 0 1`. -/
theorem exists_nontrivial_neutral_dnwr_laplace_seq {a b μ c r d τ : ℝ} (θ : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hμ : 0 < μ) (hτ : 0 ≤ τ) :
    ∃ (s₀ : ℝ) (h : ℕ → ℝ → ℝ) (e₁ e₂ : ℕ → ℝ → ℝ → ℝ),
      (∀ k : ℕ, IsLaplaceAdmissibleNeutralLeft a μ c r d τ s₀ (e₁ (k + 1))) ∧
      (∀ k : ℕ, ∀ t > 0, e₁ (k + 1) 0 t = h k t) ∧
      (∀ k : ℕ, IsLaplaceAdmissibleNeutralRight b μ c r d τ s₀ (e₂ (k + 1))) ∧
      (∀ k : ℕ, ∀ t > 0, boundarySpatialDeriv (e₂ (k + 1)) (Icc 0 b) 0 t =
        boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t) ∧
      (∀ k : ℕ, ∀ t > 0, h (k + 1) t = dnwrUpdate θ (h k) (e₂ (k + 1) 0) t) ∧
      0 < h 0 1 := by
  have hd := neutralDispSpec (c := c) (r := r) (d := d) hμ hτ
  obtain ⟨R_f, hR_f⟩ := coeffSpec_dnwrFactor θ hd ha hb
  obtain ⟨htr, hfl, hup, hpos⟩ := dnwr_seq_identities θ hd ha hb
  refine ⟨neutralSigma0 c r d τ + 1 + 1, _, _, _,
    fun k ↦ isLaplaceAdmissibleNeutralLeft_leftBVP false ha hμ hτ (coeffSpec_pow hR_f k),
    htr,
    fun k ↦ isLaplaceAdmissibleNeutralRight_reflectOrigin hb
      (isLaplaceAdmissibleNeutralLeft_leftBVP true hb hμ hτ
        (coeffSpec_neg (coeffSpec_mul (coeffSpec_pow hR_f k) (coeffSpec_coth hd ha)))),
    hfl, hup, hpos⟩

/-- **Non-vacuity (Theorem 6 — Neutral NNWR)**: for all `0 < a, b, μ` (including unequal
`a ≠ b`), `0 ≤ τ`, and arbitrary `c, r, d, θ`, there exists a nontrivial sequence witnessing all
hypotheses of `neutral_nnwr_laplace_proof` with `0 < g 0 1`. -/
theorem exists_nontrivial_neutral_nnwr_laplace_seq {a b μ c r d τ : ℝ} (θ : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hμ : 0 < μ) (hτ : 0 ≤ τ) :
    ∃ (s₀ : ℝ) (g : ℕ → ℝ → ℝ) (e₁ e₂ φ₁ φ₂ : ℕ → ℝ → ℝ → ℝ),
      (∀ k : ℕ, IsLaplaceAdmissibleNeutralLeft a μ c r d τ s₀ (e₁ (k + 1))) ∧
      (∀ k : ℕ, ∀ t > 0, e₁ (k + 1) 0 t = g k t) ∧
      (∀ k : ℕ, IsLaplaceAdmissibleNeutralRight b μ c r d τ s₀ (e₂ (k + 1))) ∧
      (∀ k : ℕ, ∀ t > 0, e₂ (k + 1) 0 t = g k t) ∧
      (∀ k : ℕ, IsLaplaceAdmissibleNeutralLeft a μ c r d τ s₀ (φ₁ (k + 1))) ∧
      (∀ k : ℕ, ∀ t > 0, boundarySpatialDeriv (φ₁ (k + 1)) (Icc (-a) 0) 0 t =
        boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t -
          boundarySpatialDeriv (e₂ (k + 1)) (Icc 0 b) 0 t) ∧
      (∀ k : ℕ, IsLaplaceAdmissibleNeutralRight b μ c r d τ s₀ (φ₂ (k + 1))) ∧
      (∀ k : ℕ, ∀ t > 0, boundarySpatialDeriv (φ₂ (k + 1)) (Icc 0 b) 0 t =
        -(boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t -
          boundarySpatialDeriv (e₂ (k + 1)) (Icc 0 b) 0 t)) ∧
      (∀ k : ℕ, ∀ t > 0,
        g (k + 1) t = nnwrUpdate θ (g k) (φ₁ (k + 1) 0) (φ₂ (k + 1) 0) t) ∧
      0 < g 0 1 := by
  have hd := neutralDispSpec (c := c) (r := r) (d := d) hμ hτ
  obtain ⟨R_f, hR_f⟩ := coeffSpec_nnwrFactor θ hd ha hb
  obtain ⟨R_p, hR_p⟩ := coeffSpec_nnwrPsi hd ha hb
  obtain ⟨htr₁, htr₂, hfl₁, hfl₂, hup, hpos⟩ := nnwr_seq_identities θ hd ha hb
  refine ⟨neutralSigma0 c r d τ + 1 + 1, _, _, _, _, _,
    fun k ↦ isLaplaceAdmissibleNeutralLeft_leftBVP false ha hμ hτ (coeffSpec_pow hR_f k),
    htr₁,
    fun k ↦ isLaplaceAdmissibleNeutralRight_reflectOrigin hb
      (isLaplaceAdmissibleNeutralLeft_leftBVP false hb hμ hτ (coeffSpec_pow hR_f k)),
    htr₂,
    fun k ↦ isLaplaceAdmissibleNeutralLeft_leftBVP true ha hμ hτ
      (coeffSpec_mul (coeffSpec_pow hR_f k) hR_p),
    hfl₁,
    fun k ↦ isLaplaceAdmissibleNeutralRight_reflectOrigin hb
      (isLaplaceAdmissibleNeutralLeft_leftBVP true hb hμ hτ
        (coeffSpec_mul (coeffSpec_pow hR_f k) hR_p)),
    hfl₂, hup, hpos⟩

end Papers.arxiv_2408_11171
