module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suliang Si, "Increasing stability in the
   n-dimensional inverse source problem with multi-frequencies", arXiv:2402.15976 (v1),
   https://arxiv.org/abs/2402.15976v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_15976.AnalyticContinuation
public import Papers.arxiv_2402_15976.ExteriorDtN
public import Papers.arxiv_2402_15976.HighFreqBounds
public import Papers.arxiv_2402_15976.LowFreqBounds

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Analytic Continuation of Low-Frequency Energy and Main Increasing Stability Theorem

This module combines the entire Paley–Wiener low-frequency bound, the boundary-to-Fourier
discrepancy bound on $[0, K]$, the sector two-constants estimate, and the high-frequency Sobolev
tail estimate to prove the low-frequency analytic continuation bound on $(K, +\infty)$ and the main
increasing-stability estimate for the $n$-dimensional inverse source problem with multi-frequencies.

## Main declarations

* `Papers.arxiv_2402_15976.lowFreqContinuationConst`: explicit geometric constant depending only
  on $n$ and $R$ in the sector continuation bound for $I_1(s)$.
* `Papers.arxiv_2402_15976.lowFreqIntegral_sector_continuation`: sharp scaling-consistent bound
  $I_1(s) \le C\,e^{(2 R + 1) s}\,M^{2(1 - \mu(K, s))}\,\epsilon^{2\mu(K, s)}$ (and equivalently
  $C\,M^2\,e^{(2 R + 1) s}\,(\epsilon / M)^{2\mu(K, s)}$ for $M > 0$) for all $s > K$.
* `Papers.arxiv_2402_15976.lowFreqIntegral_sector_continuation_of_one_le`: specialization to
  $M \ge 1$, recovering $I_1(s) \le C\,M^2\,e^{(2 R + 1) s}\,\epsilon^{2\mu(K, s)}$.
* `Papers.arxiv_2402_15976.increasingStabilityConst`: explicit constant depending only on $n$,
  $d$, and $R$ in the main $L^2$ increasing-stability theorem.
* `Papers.arxiv_2402_15976.main_theorem_increasing_stability`: sharp scaling-homogeneous $L^2$
  increasing-stability bound for all $f \in \mathcal{C}_{M, d}$ ($n < 4 d$, $R > 0$, $M > 0$,
  $K > 1$).
* `Papers.arxiv_2402_15976.main_theorem_increasing_stability_unit`: normalized $M = 1$
  specialization matching the literal right-hand side
  $\epsilon^2 + 1 / (K^{2/3}|\ln \epsilon|^{1/4})^{4d-n}$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2402.15976v1`):
* Lemma 3.4 (`main.tex:377-415`) — `lowFreqIntegral_sector_continuation`,
  `lowFreqIntegral_sector_continuation_of_one_le`.
* Theorem 2.1 (`main.tex:182-189`, `416-459`) — `main_theorem_increasing_stability`,
  `main_theorem_increasing_stability_unit`.

## Formalization Notes

In `main.tex:379` (Lemma 3.4) and `main.tex:185` (Theorem 2.1), the right-hand sides write
$M^2 \epsilon^{2\mu(s)}$ and $|\ln \epsilon|$ without normalizing $\epsilon$ by $M$. Under exact
rescaling $(f, u, M, \epsilon) \mapsto (\lambda f, \lambda u, \lambda M, \lambda \epsilon)$
($\lambda > 0$), $I_1(s)$ and $\|f\|_{L^2}^2$ scale by $\lambda^2$, whereas $M^2 \epsilon^{2\mu(s)}$
scales by $\lambda^{2 + 2\mu(s)}$ and $|\ln \epsilon|$ is not scale-invariant. Replacing $\epsilon$
by the dimensionless noise-to-signal ratio $\epsilon / M$ restores exact homogeneity for all $M > 0$
and reduces identically to the printed formulas at $M = 1$. Genuine-carrier 3D counterexamples to
the unnormalized statements are proved in `Papers/arxiv_2402_15976/ScalingCounterexamples.lean` and
documented in `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_15976

open Complex Filter MeasureTheory Metric Set
open scoped Real Topology

/-! ### Elementary Exponential-Polynomial Dominance Helpers -/

private lemma pow_mul_exp_neg_le {t : ℝ} (ht : 0 ≤ t) (m : ℕ) (hm : 0 < m) :
    t ^ m * Real.exp (-t) ≤ (m : ℝ) ^ m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h1 : t / (m : ℝ) ≤ Real.exp (t / (m : ℝ)) := by
    linarith [Real.add_one_le_exp (t / (m : ℝ))]
  have hpow : (t / (m : ℝ)) ^ m ≤ (Real.exp (t / (m : ℝ))) ^ m :=
    pow_le_pow_left₀ (div_nonneg ht hm_pos.le) h1 m
  have hexp_pow : (Real.exp (t / (m : ℝ))) ^ m = Real.exp t := by
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp [hm_pos.ne']
  rw [div_pow, hexp_pow] at hpow
  have h2 : t ^ m ≤ Real.exp t * (m : ℝ) ^ m :=
    (div_le_iff₀ (pow_pos hm_pos m)).mp hpow
  calc
    t ^ m * Real.exp (-t) ≤ (Real.exp t * (m : ℝ) ^ m) * Real.exp (-t) :=
      mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = (m : ℝ) ^ m * (Real.exp t * Real.exp (-t)) := by ring
    _ = (m : ℝ) ^ m := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

private lemma exp_neg_le_pow_div_pow {t : ℝ} (ht : 0 < t) {p : ℕ} (hp : 0 < p) :
    Real.exp (-t) ≤ ((p : ℝ) ^ p) / t ^ p := by
  rw [le_div_iff₀ (pow_pos ht p)]
  have h := pow_mul_exp_neg_le ht.le p hp
  linarith [show Real.exp (-t) * t ^ p = t ^ p * Real.exp (-t) by ring]

/-! ### Analytic Continuation of Low-Frequency Energy onto $(K, +\infty)$ -/

/-- Explicit geometric constant depending only on dimension $n$ and support radius $R$ in the
sector analytic-continuation bound for $I_1(s)$. -/
def lowFreqContinuationConst (n : ℕ) (R : ℝ) : ℝ :=
  max (fourierGeomConst n R * (2 * (n : ℝ)) ^ n) (lowFreqDiscrepancyConst n R)

theorem lowFreqContinuationConst_def (n : ℕ) (R : ℝ) :
    lowFreqContinuationConst n R =
      max (fourierGeomConst n R * (2 * (n : ℝ)) ^ n) (lowFreqDiscrepancyConst n R) := by
  rfl

/-- Positivity of `lowFreqContinuationConst n R` for $n \ge 1$ and $R > 0$. -/
theorem lowFreqContinuationConst_pos {n : ℕ} [NeZero n] {R : ℝ} (hR : 0 < R) :
    0 < lowFreqContinuationConst n R :=
  lt_of_lt_of_le (lowFreqDiscrepancyConst_pos hR) (le_max_right _ _)

/-- Sharp scaling-consistent sector continuation bound for the low-frequency Fourier energy
$I_1(s)$:
for any source $f \in \mathcal{C}_{M, d}$ ($n \ge 1$, $R > 0$, $M > 0$) and any multi-frequency
radiated wave family $u$ on $(0, K)$ ($K > 0$), for every $s > K$,
$$I_1(s) \le C\,M^2\,e^{(2 R + 1) s}\,(\epsilon / M)^{2 \mu(K, s)},$$
where $\epsilon = \mathrm{multiFreqDiscrepancy}\;R\;K\;u$, $\mu(K, s) =
\mathrm{stabilityExponent}\;K\;s \in (0, 1)$, and $C = \mathrm{lowFreqContinuationConst}\;n\;R > 0$
depends only on $n$ and $R$. -/
theorem lowFreqIntegral_sector_continuation {n : ℕ} [NeZero n]
    {R M K : ℝ} {d : ℕ} (hR : 0 < R) (hM : 0 < M) (hK : 0 < K)
    {f : EuclideanSpace ℝ (Fin n) → ℂ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : MemSourceClass R M d f)
    (hu : IsMultiFreqRadiatedWave R K f u)
    {s : ℝ} (hs : K < s) :
    lowFreqIntegral f s ≤
      lowFreqContinuationConst n R * M ^ 2 * Real.exp ((2 * R + 1) * s) *
        (multiFreqDiscrepancy R K u / M) ^ (2 * stabilityExponent K s) := by
  obtain ⟨hf_int, hf_lp, hL2⟩ := memLp_and_integral_norm_sq_le_of_memSourceClass hf
  have hsupp : tsupport f ⊆ Metric.ball 0 R := (memSourceClass_iff.mp hf).1
  let C₀ : ℝ := lowFreqContinuationConst n R
  have hC₀_pos : 0 < C₀ := lowFreqContinuationConst_pos hR
  let ε : ℝ := multiFreqDiscrepancy R K u
  have hε_nn : 0 ≤ ε := by dsimp [ε]; rw [multiFreqDiscrepancy_def]; exact Real.sqrt_nonneg _
  let J : ℂ → ℂ := fun z ↦
    Complex.exp (-(((2 * R + 1 : ℝ) : ℂ) * z)) * analyticLowFreqIntegral f z
  have hJ_entire : Differentiable ℂ J := by
    have hd1 : Differentiable ℂ (fun z : ℂ ↦
        Complex.exp (-(((2 * R + 1 : ℝ) : ℂ) * z))) :=
      ((differentiable_id.const_mul (((2 * R + 1 : ℝ) : ℂ))).neg).cexp
    exact hd1.mul (differentiable_analyticLowFreqIntegral hR hsupp hf_lp)
  -- Upper bound `C₀ * M ^ 2` on `closure sectorS`.
  have hJ_sect : ∀ z ∈ closure sectorS, ‖J z‖ ≤ C₀ * M ^ 2 := by
    intro z hz
    have hz_mem := hz
    rw [closure_sectorS_eq] at hz_mem
    obtain ⟨hz_re, hz_im⟩ := hz_mem
    dsimp only [J]
    rw [norm_mul, Complex.norm_exp]
    have hre_exp : (-(((2 * R + 1 : ℝ) : ℂ) * z)).re = -(2 * R + 1) * z.re := by
      simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      ring
    rw [hre_exp]
    have hnorm_z_le : ‖z‖ ≤ 2 * z.re := by
      have hsq : ‖z‖ ^ 2 ≤ (2 * z.re) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        have him_sq : z.im ^ 2 ≤ z.re ^ 2 := by
          have := sq_le_sq.mpr (hz_im.trans (le_abs_self z.re))
          exact this
        nlinarith
      exact le_of_sq_le_sq hsq (by positivity)
    have hpow_z : ‖z‖ ^ n * Real.exp (-z.re) ≤ (2 * (n : ℝ)) ^ n := by
      calc
        ‖z‖ ^ n * Real.exp (-z.re) ≤ (2 * z.re) ^ n * Real.exp (-z.re) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg z) hnorm_z_le n)
            (Real.exp_pos _).le
        _ = (2 : ℝ) ^ n * (z.re ^ n * Real.exp (-z.re)) := by rw [mul_pow, mul_assoc]
        _ ≤ (2 : ℝ) ^ n * (n : ℝ) ^ n :=
          mul_le_mul_of_nonneg_left (pow_mul_exp_neg_le hz_re n (NeZero.pos n)) (by positivity)
        _ = (2 * (n : ℝ)) ^ n := (mul_pow 2 (n : ℝ) n).symm
    have hexp_im : Real.exp (-(2 * R) * z.re + 2 * R * |z.im|) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hR, hz_im])
    have hI1 := lowFreqIntegral_analytic_bound hR hsupp hf_lp hL2 z
    have hexp_split : Real.exp (-(2 * R + 1) * z.re) * Real.exp (2 * R * |z.im|) =
        Real.exp (-z.re) * Real.exp (-(2 * R) * z.re + 2 * R * |z.im|) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hC₀_ge1 : fourierGeomConst n R * (2 * (n : ℝ)) ^ n ≤ C₀ := le_max_left _ _
    have hfg_nn : 0 ≤ fourierGeomConst n R := (fourierGeomConst_pos hR).le
    calc
      Real.exp (-(2 * R + 1) * z.re) * ‖analyticLowFreqIntegral f z‖ ≤
          Real.exp (-(2 * R + 1) * z.re) *
            (fourierGeomConst n R * ‖z‖ ^ n * Real.exp (2 * R * |z.im|) * M ^ 2) :=
        mul_le_mul_of_nonneg_left hI1 (Real.exp_pos _).le
      _ = fourierGeomConst n R * (‖z‖ ^ n * Real.exp (-z.re)) *
            Real.exp (-(2 * R) * z.re + 2 * R * |z.im|) * M ^ 2 := by
        calc
          Real.exp (-(2 * R + 1) * z.re) *
              (fourierGeomConst n R * ‖z‖ ^ n * Real.exp (2 * R * |z.im|) * M ^ 2) =
              fourierGeomConst n R * ‖z‖ ^ n *
                (Real.exp (-(2 * R + 1) * z.re) * Real.exp (2 * R * |z.im|)) * M ^ 2 := by ring
          _ = fourierGeomConst n R * (‖z‖ ^ n * Real.exp (-z.re)) *
                Real.exp (-(2 * R) * z.re + 2 * R * |z.im|) * M ^ 2 := by
            rw [hexp_split]; ring
      _ ≤ fourierGeomConst n R * (2 * (n : ℝ)) ^ n * 1 * M ^ 2 := by
        have h1 : fourierGeomConst n R * (‖z‖ ^ n * Real.exp (-z.re)) ≤
            fourierGeomConst n R * (2 * (n : ℝ)) ^ n :=
          mul_le_mul_of_nonneg_left hpow_z hfg_nn
        have h2 : fourierGeomConst n R * (‖z‖ ^ n * Real.exp (-z.re)) *
              Real.exp (-(2 * R) * z.re + 2 * R * |z.im|) ≤
            fourierGeomConst n R * (2 * (n : ℝ)) ^ n * 1 :=
          mul_le_mul h1 hexp_im (Real.exp_pos _).le (by positivity)
        exact mul_le_mul_of_nonneg_right h2 (sq_nonneg M)
      _ ≤ C₀ * M ^ 2 := by
        rw [mul_one]
        exact mul_le_mul_of_nonneg_right hC₀_ge1 (sq_nonneg M)
  -- Upper bound `C₀ * ε ^ 2` on the real segment `[0, K]`.
  have hJ_seg : ∀ x ∈ Set.Icc 0 K, ‖J (x : ℂ)‖ ≤ C₀ * ε ^ 2 := by
    intro x hx
    dsimp only [J]
    rw [norm_mul, Complex.norm_exp]
    have hre_x : (-(((2 * R + 1 : ℝ) : ℂ) * (x : ℂ))).re = -(2 * R + 1) * x := by
      simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      ring
    rw [hre_x]
    have hexp_le1 : Real.exp (-(2 * R + 1) * x) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hR, hx.1])
    have hdisc := (lowFreqIntegral_le_discrepancy_sq hR hf_int hf_lp hsupp hu hx).2
    have hC₀_ge2 : lowFreqDiscrepancyConst n R ≤ C₀ := le_max_right _ _
    calc
      Real.exp (-(2 * R + 1) * x) * ‖analyticLowFreqIntegral f (x : ℂ)‖ ≤
          1 * (lowFreqDiscrepancyConst n R * ε ^ 2) :=
        mul_le_mul hexp_le1 hdisc (norm_nonneg _) zero_le_one
      _ ≤ C₀ * ε ^ 2 := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_right hC₀_ge2 (sq_nonneg ε)
  -- Apply the sharp two-constants bound on `sectorS` at `s > K`.
  have hs_pos : 0 < s := hK.trans hs
  let μs : ℝ := stabilityExponent K s
  have htwo := sector_two_constants_bound hK (mul_nonneg hC₀_pos.le (sq_nonneg M))
    (mul_nonneg hC₀_pos.le (sq_nonneg ε)) hJ_entire.differentiableOn
    hJ_entire.continuous.continuousOn hJ_sect hJ_seg hs
  have hJs_eq : ‖J (s : ℂ)‖ = Real.exp (-(2 * R + 1) * s) * lowFreqIntegral f s := by
    dsimp only [J]
    rw [norm_mul, Complex.norm_exp, analyticLowFreqIntegral_ofReal hf_int hf_lp hs_pos.le,
      Complex.norm_real, Real.norm_of_nonneg (by
        rw [lowFreqIntegral_def]
        exact setIntegral_nonneg measurableSet_closedBall fun _ _ ↦ sq_nonneg _)]
    congr 2
    simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    ring
  rw [hJs_eq] at htwo
  have hrhs_eq : (C₀ * M ^ 2) ^ (1 - μs) * (C₀ * ε ^ 2) ^ μs =
      C₀ * M ^ 2 * (ε / M) ^ (2 * μs) := by
    rw [Real.mul_rpow hC₀_pos.le (sq_nonneg M), Real.mul_rpow hC₀_pos.le (sq_nonneg ε)]
    have hC_comb : C₀ ^ (1 - μs) * C₀ ^ μs = C₀ := by
      rw [← Real.rpow_add hC₀_pos, sub_add_cancel, Real.rpow_one]
    have hM_pow : (M ^ 2) ^ (1 - μs) = M ^ (2 - 2 * μs) := by
      rw [← Real.rpow_natCast M 2, ← Real.rpow_mul hM.le]
      congr 1; push_cast; ring
    have hε_pow : (ε ^ 2) ^ μs = ε ^ (2 * μs) := by
      rw [← Real.rpow_natCast ε 2, ← Real.rpow_mul hε_nn]
      congr 1
    have hdiv_pow : (ε / M) ^ (2 * μs) = ε ^ (2 * μs) * M ^ (-(2 * μs)) := by
      rw [div_eq_mul_inv, Real.mul_rpow hε_nn (inv_nonneg.mpr hM.le),
        Real.inv_rpow hM.le, Real.rpow_neg hM.le]
    have hM_prod : M ^ 2 * M ^ (-(2 * μs)) = M ^ (2 - 2 * μs) := by
      rw [← Real.rpow_natCast M 2, ← Real.rpow_add hM]
      congr 1
    rw [hM_pow, hε_pow, hdiv_pow]
    calc
      (C₀ ^ (1 - μs) * M ^ (2 - 2 * μs)) * (C₀ ^ μs * ε ^ (2 * μs)) =
          (C₀ ^ (1 - μs) * C₀ ^ μs) * M ^ (2 - 2 * μs) * ε ^ (2 * μs) := by ring
      _ = C₀ * (M ^ 2 * M ^ (-(2 * μs))) * ε ^ (2 * μs) := by rw [hC_comb, hM_prod]
      _ = C₀ * M ^ 2 * (ε ^ (2 * μs) * M ^ (-(2 * μs))) := by ring
  rw [hrhs_eq] at htwo
  have hm := mul_le_mul_of_nonneg_left htwo (Real.exp_pos ((2 * R + 1) * s)).le
  have hexp_cancel : Real.exp ((2 * R + 1) * s) *
      (Real.exp (-(2 * R + 1) * s) * lowFreqIntegral f s) = lowFreqIntegral f s := by
    rw [← mul_assoc, ← Real.exp_add]
    have h0 : (2 * R + 1) * s + -(2 * R + 1) * s = 0 := by ring
    rw [h0, Real.exp_zero, one_mul]
  rw [hexp_cancel] at hm
  linarith [show Real.exp ((2 * R + 1) * s) * (C₀ * M ^ 2 * (ε / M) ^ (2 * μs)) =
    C₀ * M ^ 2 * Real.exp ((2 * R + 1) * s) * (ε / M) ^ (2 * μs) by ring]

/-- Specialization of `lowFreqIntegral_sector_continuation` when $M \ge 1$: since
$2 \mu(K, s) > 0$, $M^{-2 \mu(K, s)} \le 1$, recovering the unnormalized bound
$I_1(s) \le C\,M^2\,e^{(2 R + 1) s}\,\epsilon^{2 \mu(K, s)}$. -/
theorem lowFreqIntegral_sector_continuation_of_one_le {n : ℕ} [NeZero n]
    {R M K : ℝ} {d : ℕ} (hR : 0 < R) (hM : 1 ≤ M) (hK : 0 < K)
    {f : EuclideanSpace ℝ (Fin n) → ℂ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : MemSourceClass R M d f)
    (hu : IsMultiFreqRadiatedWave R K f u)
    {s : ℝ} (hs : K < s) :
    lowFreqIntegral f s ≤
      lowFreqContinuationConst n R * M ^ 2 * Real.exp ((2 * R + 1) * s) *
        (multiFreqDiscrepancy R K u) ^ (2 * stabilityExponent K s) := by
  have hM_pos : 0 < M := zero_lt_one.trans_le hM
  have hbase := lowFreqIntegral_sector_continuation hR hM_pos hK hf hu hs
  let ε : ℝ := multiFreqDiscrepancy R K u
  have hε_nn : 0 ≤ ε := by dsimp [ε]; rw [multiFreqDiscrepancy_def]; exact Real.sqrt_nonneg _
  obtain ⟨hμ_pos, _⟩ := stabilityExponent_mem_Ioo hK hs
  have hdiv_le : ε / M ≤ ε := div_le_self hε_nn hM
  have hrpow_le : (ε / M) ^ (2 * stabilityExponent K s) ≤ ε ^ (2 * stabilityExponent K s) :=
    Real.rpow_le_rpow (div_nonneg hε_nn hM_pos.le) hdiv_le (by positivity)
  have hpref_nn : 0 ≤ lowFreqContinuationConst n R * M ^ 2 * Real.exp ((2 * R + 1) * s) :=
    mul_nonneg (mul_nonneg (lowFreqContinuationConst_pos hR).le (sq_nonneg M)) (Real.exp_pos _).le
  exact hbase.trans (mul_le_mul_of_nonneg_left hrpow_le hpref_nn)

/-! ### Main Multi-Frequency Increasing Stability Theorem -/

/-- Explicit geometric-analytic constant depending only on dimension $n$, smoothness half-order
$d$, and support radius $R$ in the main multi-frequency increasing-stability estimate. -/
def increasingStabilityConst (n d : ℕ) (R : ℝ) : ℝ :=
  max (Real.exp 2)
    ((lowFreqDiscrepancyConst n R +
      lowFreqContinuationConst n R * ((4 * d - n : ℕ) : ℝ) ^ (4 * d - n) +
      fourierGeomConst n R *
        ((2 : ℝ) ^ ((1 : ℝ) / 4) * ((2 * R + 3) * Real.pi) ^ ((1 : ℝ) / 3)) ^ (4 * d - n)) /
      (2 * Real.pi) ^ n)

theorem increasingStabilityConst_def (n d : ℕ) (R : ℝ) :
    increasingStabilityConst n d R =
      max (Real.exp 2)
        ((lowFreqDiscrepancyConst n R +
          lowFreqContinuationConst n R * ((4 * d - n : ℕ) : ℝ) ^ (4 * d - n) +
          fourierGeomConst n R *
            ((2 : ℝ) ^ ((1 : ℝ) / 4) * ((2 * R + 3) * Real.pi) ^ ((1 : ℝ) / 3)) ^ (4 * d - n)) /
          (2 * Real.pi) ^ n) := by
  rfl

/-- Positivity of `increasingStabilityConst n d R`. -/
theorem increasingStabilityConst_pos (n d : ℕ) (R : ℝ) :
    0 < increasingStabilityConst n d R :=
  lt_of_lt_of_le (Real.exp_pos 2) (le_max_left _ _)

private lemma optimal_cutoff_high_branch {R K L A X sStar μ : ℝ}
    (hR : 0 < R) (hK : 0 < K) (hL : 1 < L)
    (hA_def : A = ((2 * R + 3) * Real.pi) ^ ((1 : ℝ) / 3))
    (hX_def : X = K ^ ((2 : ℝ) / 3) * L ^ ((1 : ℝ) / 4))
    (hs_def : sStar = A⁻¹ * X)
    (hs_high : (2 : ℝ) ^ ((1 : ℝ) / 4) * K < sStar)
    (hμ : (Real.pi)⁻¹ * (((sStar / K) ^ 4 - 1) ^ (-(1 : ℝ) / 2)) ≤ μ) :
    (2 * R + 1) * sStar + 2 * (-L * μ) ≤ -X := by
  have hL_pos : 0 < L := zero_lt_one.trans hL
  obtain ⟨a, ha_def⟩ : ∃ a : ℝ, a = 2 * R + 3 := ⟨_, rfl⟩
  have ha_gt3 : 3 < a := by rw [ha_def]; linarith only [hR]
  have ha_pos : 0 < a := by linarith only [ha_gt3]
  have hA_eq : A = (a * Real.pi) ^ ((1 : ℝ) / 3) := by rw [hA_def, ha_def]
  have hA_pos : 0 < A := by
    rw [hA_eq]; exact Real.rpow_pos_of_pos (mul_pos ha_pos Real.pi_pos) _
  have hA_cube : A ^ 3 = a * Real.pi := by
    rw [hA_eq, ← Real.rpow_natCast, ← Real.rpow_mul (mul_pos ha_pos Real.pi_pos).le]; norm_num
  obtain ⟨B, hB_def⟩ : ∃ B : ℝ, B = (a ^ 2 / Real.pi) ^ ((1 : ℝ) / 3) := ⟨_, rfl⟩
  have hB_gt1 : 1 < B := by
    have ha2_gt9 : (9 : ℝ) < a ^ 2 := by nlinarith only [ha_gt3]
    have ha2_gt_pi : Real.pi < a ^ 2 := Real.pi_lt_four.trans (by linarith only [ha2_gt9])
    rw [hB_def]
    exact Real.one_lt_rpow ((one_lt_div Real.pi_pos).mpr ha2_gt_pi) (by positivity)
  have hB_pos : 0 < B := zero_lt_one.trans hB_gt1
  have hB_cube : B ^ 3 = a ^ 2 / Real.pi := by
    rw [hB_def, ← Real.rpow_natCast,
      ← Real.rpow_mul (div_pos (sq_pos_of_pos ha_pos) Real.pi_pos).le]
    norm_num
  have ha_div_A : a / A = B := by
    refine (pow_left_inj₀ (div_pos ha_pos hA_pos).le hB_pos.le (by norm_num : 3 ≠ 0)).mp ?_
    rw [div_pow, hA_cube, hB_cube]
    field_simp [ha_pos.ne', Real.pi_pos.ne']
  have hA2_div_pi : A ^ 2 / Real.pi = B := by
    refine (pow_left_inj₀ (div_pos (sq_pos_of_pos hA_pos) Real.pi_pos).le hB_pos.le
      (by norm_num : 3 ≠ 0)).mp ?_
    rw [div_pow, ← pow_mul, show 2 * 3 = 3 * 2 by norm_num, pow_mul, hA_cube, hB_cube]
    field_simp [Real.pi_pos.ne']
  have hX_pos : 0 < X := by
    rw [hX_def]; exact mul_pos (Real.rpow_pos_of_pos hK _) (Real.rpow_pos_of_pos hL_pos _)
  have hs_pos : 0 < sStar := by rw [hs_def]; exact mul_pos (inv_pos.mpr hA_pos) hX_pos
  -- Lower bound `((sStar / K)^4 - 1)^(-1/2) ≥ (K / sStar)^2`.
  have hsK_gt : (2 : ℝ) ^ ((1 : ℝ) / 4) < sStar / K := (lt_div_iff₀ hK).mpr hs_high
  have hsK_pow4_gt2 : 2 < (sStar / K) ^ 4 := by
    have h1 : ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 < (sStar / K) ^ 4 :=
      pow_lt_pow_left₀ hsK_gt (by positivity) (by norm_num)
    have h2 : ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; norm_num
    linarith only [h1, h2]
  have hsub_pos : 0 < (sStar / K) ^ 4 - 1 := by linarith only [hsK_pow4_gt2]
  have hrpow_ge_sq : (K / sStar) ^ 2 ≤ ((sStar / K) ^ 4 - 1) ^ (-(1 : ℝ) / 2) := by
    have hneg : -(1 : ℝ) / 2 = -((1 : ℝ) / 2) := by ring
    rw [hneg, Real.rpow_neg hsub_pos.le, ← Real.sqrt_eq_rpow]
    have hsqrt_le : Real.sqrt ((sStar / K) ^ 4 - 1) ≤ (sStar / K) ^ 2 :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith only [hsub_pos]⟩
    have hinv := inv_anti₀ (Real.sqrt_pos.mpr hsub_pos) hsqrt_le
    have hKs_inv : ((sStar / K) ^ 2)⁻¹ = (K / sStar) ^ 2 := by
      field_simp [hs_pos.ne', hK.ne']
    rwa [hKs_inv] at hinv
  have hμ_ge_sq : Real.pi⁻¹ * (K / sStar) ^ 2 ≤ μ :=
    (mul_le_mul_of_nonneg_left hrpow_ge_sq (inv_nonneg.mpr Real.pi_pos.le)).trans hμ
  -- Introduce atomic variables for fractional powers of `K` and `L`.
  obtain ⟨K23, hK23⟩ : ∃ v : ℝ, v = K ^ ((2 : ℝ) / 3) := ⟨_, rfl⟩
  obtain ⟨K43, hK43⟩ : ∃ v : ℝ, v = K ^ ((4 : ℝ) / 3) := ⟨_, rfl⟩
  obtain ⟨L12, hL12⟩ : ∃ v : ℝ, v = L ^ ((1 : ℝ) / 2) := ⟨_, rfl⟩
  have hK43_pos : 0 < K43 := by rw [hK43]; exact Real.rpow_pos_of_pos hK _
  have hL12_pos : 0 < L12 := by rw [hL12]; exact Real.rpow_pos_of_pos hL_pos _
  have hs_sq : sStar ^ 2 = (A ^ 2)⁻¹ * K43 * L12 := by
    rw [hs_def, hX_def, mul_pow, mul_pow, inv_pow]
    have hk_sq : (K ^ ((2 : ℝ) / 3)) ^ 2 = K43 := by
      rw [hK43, ← Real.rpow_natCast, ← Real.rpow_mul hK.le]; norm_num
    have hl_sq : (L ^ ((1 : ℝ) / 4)) ^ 2 = L12 := by
      rw [hL12, ← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]; norm_num
    rw [hk_sq, hl_sq]; ring
  have hK_sq_split : K ^ 2 = K43 * K23 := by
    rw [← Real.rpow_natCast K 2, hK43, hK23, ← Real.rpow_add hK]
    congr 1; norm_num
  have hL_split : L = L12 * L12 := by
    conv_lhs => rw [← Real.rpow_one L]
    rw [hL12, ← Real.rpow_add hL_pos]
    congr 1; norm_num
  have hprod_eq : (2 * L / Real.pi) * (K / sStar) ^ 2 = 2 * B * (K23 * L12) := by
    have hA2_ne : A ^ 2 ≠ 0 := (sq_pos_of_pos hA_pos).ne'
    rw [div_pow, hs_sq, hK_sq_split, hL_split, ← hA2_div_pi]
    field_simp [Real.pi_pos.ne', hA2_ne, hK43_pos.ne', hL12_pos.ne']
  have has_eq : a * sStar = B * X := by
    rw [hs_def, ← mul_assoc, ← div_eq_mul_inv, ha_div_A]
  have h1 : (2 * R + 1) * sStar ≤ B * X := by
    have hle : (2 * R + 1) * sStar ≤ a * sStar := by
      rw [ha_def]; nlinarith only [hs_pos]
    rwa [has_eq] at hle
  have hX_le : X ≤ K23 * L12 := by
    rw [hX_def, ← hK23, hL12]
    have hK23_nn : 0 ≤ K23 := by rw [hK23]; exact Real.rpow_nonneg hK.le _
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hL.le (by norm_num)) hK23_nn
  have h2 : 2 * B * X ≤ 2 * L * μ := by
    have hm1 : 2 * L * (Real.pi⁻¹ * (K / sStar) ^ 2) ≤ 2 * L * μ :=
      mul_le_mul_of_nonneg_left hμ_ge_sq (by linarith only [hL_pos])
    have hm2 : 2 * L * (Real.pi⁻¹ * (K / sStar) ^ 2) = (2 * L / Real.pi) * (K / sStar) ^ 2 := by
      ring
    rw [hm2, hprod_eq] at hm1
    exact (mul_le_mul_of_nonneg_left hX_le (by linarith only [hB_pos])).trans hm1
  have hBX : X ≤ B * X := by nlinarith only [hB_gt1, hX_pos]
  linarith only [h1, h2, hBX]

/-- Main increasing-stability estimate for the $n$-dimensional Helmholtz inverse source problem with
multi-frequency boundary Cauchy/DtN observations on $(0, K)$: for any $n \ge 1$, $d > 0$ with
$n < 4 d$, $R > 0$, $M > 0$, $K > 1$, source $f \in \mathcal{C}_{M, d}$, and multi-frequency
radiated wave family $u$ on $(0, K)$ with boundary discrepancy $\epsilon =
\mathrm{multiFreqDiscrepancy}\;R\;K\;u$,
$$\int_{\mathbb{R}^n} \|f(x)\|^2\,dx \le C\left(\epsilon^2 +
  \frac{M^2}{\bigl(K^{2/3}\,|\ln(\epsilon / M)|^{1/4}\bigr)^{4 d - n}}\right),$$
where $C = \mathrm{increasingStabilityConst}\;n\;d\;R > 0$ depends only on $n$, $d$, and $R$. -/
theorem main_theorem_increasing_stability {n : ℕ} [NeZero n]
    {d : ℕ} (hd : 0 < d) (hnd : n < 4 * d)
    {R M K : ℝ} (hR : 0 < R) (hM : 0 < M) (hK : 1 < K)
    {f : EuclideanSpace ℝ (Fin n) → ℂ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : MemSourceClass R M d f)
    (hu : IsMultiFreqRadiatedWave R K f u) :
    ∫ x, ‖f x‖ ^ 2 ≤
      increasingStabilityConst n d R *
        ((multiFreqDiscrepancy R K u) ^ 2 +
          M ^ 2 / (K ^ ((2 : ℝ) / 3) *
            |Real.log (multiFreqDiscrepancy R K u / M)| ^ ((1 : ℝ) / 4)) ^ (4 * d - n)) := by
  obtain ⟨hf_int, hf_lp, hL2_M⟩ := memLp_and_integral_norm_sq_le_of_memSourceClass hf
  have hK_pos : 0 < K := zero_lt_one.trans hK
  obtain ⟨ε, hε_def⟩ : ∃ v : ℝ, v = multiFreqDiscrepancy R K u := ⟨_, rfl⟩
  rw [← hε_def]
  have hε_nn : 0 ≤ ε := by rw [hε_def, multiFreqDiscrepancy_def]; exact Real.sqrt_nonneg _
  let p : ℕ := 4 * d - n
  have hp_pos : 0 < p := Nat.sub_pos_of_lt hnd
  obtain ⟨C_tot, hC_tot_def⟩ : ∃ v : ℝ, v = increasingStabilityConst n d R := ⟨_, rfl⟩
  rw [← hC_tot_def]
  have hC_tot_pos : 0 < C_tot := by rw [hC_tot_def]; exact increasingStabilityConst_pos n d R
  obtain ⟨tailTerm, htail_def⟩ :
      ∃ v : ℝ, v = M ^ 2 / (K ^ ((2 : ℝ) / 3) * |Real.log (ε / M)| ^ ((1 : ℝ) / 4)) ^ p :=
    ⟨_, rfl⟩
  change ∫ x, ‖f x‖ ^ 2 ≤ C_tot * (ε ^ 2 + M ^ 2 /
    (K ^ ((2 : ℝ) / 3) * |Real.log (ε / M)| ^ ((1 : ℝ) / 4)) ^ p)
  rw [← htail_def]
  have htail_nn : 0 ≤ tailTerm := by
    rw [htail_def]
    exact div_nonneg (sq_nonneg M)
      (pow_nonneg (mul_nonneg (Real.rpow_nonneg hK_pos.le _)
        (Real.rpow_nonneg (abs_nonneg _) _)) _)
  -- Case 1: `ε = 0` (exact uniqueness via `s → +∞`).
  rcases hε_nn.eq_or_lt with hε0 | hε_pos
  · have h2pi_pos : 0 < (2 * Real.pi) ^ n := pow_pos (mul_pos two_pos Real.pi_pos) n
    have hseq_le : ∀ m : ℕ,
        (2 * Real.pi) ^ n * (∫ x, ‖f x‖ ^ 2) ≤
          fourierGeomConst n R * M ^ 2 / (K + (m : ℝ) + 1) := by
      intro m
      let sm : ℝ := K + (m : ℝ) + 1
      have hsm_gt_K : K < sm := by
        dsimp [sm]
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        linarith only [hm0]
      have hsm_gt1 : 1 < sm := hK.trans hsm_gt_K
      have hsm_pos : 0 < sm := zero_lt_one.trans hsm_gt1
      obtain ⟨-, hpl_tot, hplan⟩ := plancherel_angularFourier_split hf_int hf_lp sm
      have hlow := lowFreqIntegral_sector_continuation hR hM hK_pos hf hu hsm_gt_K
      rw [← hε_def] at hlow
      obtain ⟨hμ_pos, -⟩ := stabilityExponent_mem_Ioo hK_pos hsm_gt_K
      have hzero_pow : (ε / M) ^ (2 * stabilityExponent K sm) = 0 := by
        rw [← hε0, zero_div, Real.zero_rpow (by positivity)]
      rw [hzero_pow, mul_zero] at hlow
      have hhigh := highFreqIntegral_tail_bound hR hd hnd hf hsm_pos
      have hsm_pow_ge : sm ≤ sm ^ p := le_self_pow₀ hsm_gt1.le hp_pos.ne'
      have hhigh' : highFreqIntegral f sm ≤ fourierGeomConst n R * M ^ 2 / sm :=
        hhigh.trans (div_le_div_of_nonneg_left
          (mul_nonneg (fourierGeomConst_pos hR).le (sq_nonneg M)) hsm_pos hsm_pow_ge)
      linarith only [hpl_tot, hplan, hlow, hhigh']
    have ht_rhs : Tendsto (fun m : ℕ ↦ fourierGeomConst n R * M ^ 2 / (K + (m : ℝ) + 1))
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right atTop 1
          (Filter.tendsto_atTop_add_const_left atTop K tendsto_natCast_atTop_atTop))
    have hprod_le0 : (2 * Real.pi) ^ n * (∫ x, ‖f x‖ ^ 2) ≤ 0 :=
      ge_of_tendsto ht_rhs (Eventually.of_forall hseq_le)
    have hint_le0 : ∫ x, ‖f x‖ ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right hprod_le0 h2pi_pos
    exact hint_le0.trans (mul_nonneg hC_tot_pos.le (add_nonneg (sq_nonneg _) htail_nn))
  -- Case 2: `ε ≥ exp (-1) * M` (trivial `L^2 ≤ M^2 ≤ e^2 ε^2` regime).
  by_cases hε_ge : Real.exp (-1) * M ≤ ε
  · have hM_sq_le : M ^ 2 ≤ Real.exp 2 * ε ^ 2 := by
      have h1 : (Real.exp (-1) * M) ^ 2 ≤ ε ^ 2 :=
        pow_le_pow_left₀ (by positivity) hε_ge 2
      have hexp_sq : Real.exp 2 * (Real.exp (-1)) ^ 2 = 1 := by
        rw [sq, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
        norm_num
      have hm := mul_le_mul_of_nonneg_left h1 (Real.exp_pos 2).le
      nlinarith only [hm, hexp_sq]
    have hC_ge_exp : Real.exp 2 ≤ C_tot := by rw [hC_tot_def]; exact le_max_left _ _
    calc
      ∫ x, ‖f x‖ ^ 2 ≤ M ^ 2 := hL2_M
      _ ≤ Real.exp 2 * ε ^ 2 := hM_sq_le
      _ ≤ C_tot * ε ^ 2 := mul_le_mul_of_nonneg_right hC_ge_exp (sq_nonneg ε)
      _ ≤ C_tot * (ε ^ 2 + tailTerm) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right htail_nn) hC_tot_pos.le
  -- Case 3: `0 < ε < exp (-1) * M` (genuine asymptotic increasing-stability regime).
  rw [not_le] at hε_ge
  obtain ⟨L, hL_def⟩ : ∃ v : ℝ, v = |Real.log (ε / M)| := ⟨_, rfl⟩
  have hquot_pos : 0 < ε / M := div_pos hε_pos hM
  have hquot_lt : ε / M < Real.exp (-1) := (div_lt_iff₀ hM).mpr hε_ge
  have hlog_lt : Real.log (ε / M) < -1 := by
    have h := Real.log_lt_log hquot_pos hquot_lt
    rwa [Real.log_exp] at h
  have hL_eq : L = -Real.log (ε / M) := by
    rw [hL_def]; exact abs_of_neg (by linarith only [hlog_lt])
  have hL_gt1 : 1 < L := by rw [hL_eq]; linarith only [hlog_lt]
  have hL_pos : 0 < L := zero_lt_one.trans hL_gt1
  have hquot_exp : ε / M = Real.exp (-L) := by
    rw [hL_eq, neg_neg, Real.exp_log hquot_pos]
  obtain ⟨A, hA_def⟩ : ∃ v : ℝ, v = ((2 * R + 3) * Real.pi) ^ ((1 : ℝ) / 3) := ⟨_, rfl⟩
  have hA_pos : 0 < A := by
    rw [hA_def]; exact Real.rpow_pos_of_pos (mul_pos (by linarith only [hR]) Real.pi_pos) _
  obtain ⟨X, hX_def⟩ : ∃ v : ℝ, v = K ^ ((2 : ℝ) / 3) * L ^ ((1 : ℝ) / 4) := ⟨_, rfl⟩
  have hX_pos : 0 < X := by
    rw [hX_def]; exact mul_pos (Real.rpow_pos_of_pos hK_pos _) (Real.rpow_pos_of_pos hL_pos _)
  have htail_X : tailTerm = M ^ 2 / X ^ p := by rw [htail_def, hX_def, hL_def]
  obtain ⟨sStar, hs_def⟩ : ∃ v : ℝ, v = A⁻¹ * X := ⟨_, rfl⟩
  have hsStar_pos : 0 < sStar := by rw [hs_def]; exact mul_pos (inv_pos.mpr hA_pos) hX_pos
  have h2_rpow_gt1 : 1 < (2 : ℝ) ^ ((1 : ℝ) / 4) :=
    Real.one_lt_rpow one_lt_two (by positivity)
  have h2pi_pos : 0 < (2 * Real.pi) ^ n := pow_pos (mul_pos two_pos Real.pi_pos) n
  have hC_ge_frac :
      (lowFreqDiscrepancyConst n R +
        lowFreqContinuationConst n R * (p : ℝ) ^ p +
        fourierGeomConst n R * ((2 : ℝ) ^ ((1 : ℝ) / 4) * A) ^ p) /
        (2 * Real.pi) ^ n ≤ C_tot := by
    rw [hC_tot_def, hA_def]
    exact le_max_right _ _
  -- Split on whether the optimal frequency cutoff `sStar` exceeds `2^(1/4) * K`.
  by_cases hs_high : (2 : ℝ) ^ ((1 : ℝ) / 4) * K < sStar
  · -- Subcase 3a: `sStar > 2^(1/4) * K > K`.
    have hs_gt_K : K < sStar :=
      (by nlinarith only [h2_rpow_gt1, hK_pos] : K < (2 : ℝ) ^ ((1 : ℝ) / 4) * K).trans hs_high
    obtain ⟨-, hpl_tot, hplan⟩ := plancherel_angularFourier_split hf_int hf_lp sStar
    have hlow_base := lowFreqIntegral_sector_continuation hR hM hK_pos hf hu hs_gt_K
    rw [← hε_def] at hlow_base
    have hμ_ge := (isStabilityExponentBound_iff.mp
      (stabilityExponent_isStabilityExponentBound hK_pos)).2 sStar hs_high
    have hexp_alg :=
      optimal_cutoff_high_branch hR hK_pos hL_gt1 hA_def hX_def hs_def hs_high hμ_ge
    have hexp_le_negX :
        Real.exp ((2 * R + 1) * sStar) *
          (ε / M) ^ (2 * stabilityExponent K sStar) ≤ Real.exp (-X) := by
      rw [hquot_exp, ← Real.exp_mul, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      linarith only [hexp_alg, show -L * (2 * stabilityExponent K sStar) =
        2 * (-L * stabilityExponent K sStar) by ring]
    have hlow_bound : lowFreqIntegral f sStar ≤
        lowFreqContinuationConst n R * (p : ℝ) ^ p * tailTerm := by
      have hexp_pow := exp_neg_le_pow_div_pow hX_pos hp_pos
      have hpref_nn : 0 ≤ lowFreqContinuationConst n R * M ^ 2 :=
        mul_nonneg (lowFreqContinuationConst_pos hR).le (sq_nonneg M)
      calc
        lowFreqIntegral f sStar ≤
            lowFreqContinuationConst n R * M ^ 2 *
              (Real.exp ((2 * R + 1) * sStar) *
                (ε / M) ^ (2 * stabilityExponent K sStar)) := by
          simpa [mul_assoc] using hlow_base
        _ ≤ lowFreqContinuationConst n R * M ^ 2 * Real.exp (-X) :=
          mul_le_mul_of_nonneg_left hexp_le_negX hpref_nn
        _ ≤ lowFreqContinuationConst n R * M ^ 2 * ((p : ℝ) ^ p / X ^ p) :=
          mul_le_mul_of_nonneg_left hexp_pow hpref_nn
        _ = lowFreqContinuationConst n R * (p : ℝ) ^ p * tailTerm := by
          rw [htail_X]; ring
    have hhigh_bound : highFreqIntegral f sStar ≤
        fourierGeomConst n R * ((2 : ℝ) ^ ((1 : ℝ) / 4) * A) ^ p * tailTerm := by
      have hh := highFreqIntegral_tail_bound hR hd hnd hf hsStar_pos
      have hsStar_pow : M ^ 2 / sStar ^ p = A ^ p * tailTerm := by
        rw [hs_def, htail_X, mul_pow, inv_pow]
        field_simp [hA_pos.ne', hX_pos.ne']
      have hA_le_2A : A ^ p ≤ ((2 : ℝ) ^ ((1 : ℝ) / 4) * A) ^ p :=
        pow_le_pow_left₀ hA_pos.le (by nlinarith only [h2_rpow_gt1, hA_pos]) p
      calc
        highFreqIntegral f sStar ≤ fourierGeomConst n R * (M ^ 2 / sStar ^ p) := by
          simpa [mul_div_assoc] using hh
        _ = fourierGeomConst n R * A ^ p * tailTerm := by rw [hsStar_pow]; ring
        _ ≤ fourierGeomConst n R * ((2 : ℝ) ^ ((1 : ℝ) / 4) * A) ^ p * tailTerm :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hA_le_2A (fourierGeomConst_pos hR).le) htail_nn
    have hsum_le : (2 * Real.pi) ^ n * (∫ x, ‖f x‖ ^ 2) ≤
        (lowFreqDiscrepancyConst n R +
          lowFreqContinuationConst n R * (p : ℝ) ^ p +
          fourierGeomConst n R * ((2 : ℝ) ^ ((1 : ℝ) / 4) * A) ^ p) *
          (ε ^ 2 + tailTerm) := by
      have hld_nn : 0 ≤ lowFreqDiscrepancyConst n R := (lowFreqDiscrepancyConst_pos hR).le
      have hlc_nn : 0 ≤ lowFreqContinuationConst n R * (p : ℝ) ^ p :=
        mul_nonneg (lowFreqContinuationConst_pos hR).le (by positivity)
      have hfg_nn : 0 ≤ fourierGeomConst n R * ((2 : ℝ) ^ ((1 : ℝ) / 4) * A) ^ p :=
        mul_nonneg (fourierGeomConst_pos hR).le (by positivity)
      have heps_nn : 0 ≤ ε ^ 2 := sq_nonneg ε
      nlinarith only [hpl_tot, hplan, hlow_bound, hhigh_bound, heps_nn, htail_nn,
        hld_nn, hlc_nn, hfg_nn]
    have hdiv : ∫ x, ‖f x‖ ^ 2 ≤
        ((lowFreqDiscrepancyConst n R +
          lowFreqContinuationConst n R * (p : ℝ) ^ p +
          fourierGeomConst n R * ((2 : ℝ) ^ ((1 : ℝ) / 4) * A) ^ p) /
          (2 * Real.pi) ^ n) * (ε ^ 2 + tailTerm) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ h2pi_pos]
      linarith only [show (2 * Real.pi) ^ n * (∫ x, ‖f x‖ ^ 2) =
        (∫ x, ‖f x‖ ^ 2) * (2 * Real.pi) ^ n by ring, hsum_le]
    exact hdiv.trans (mul_le_mul_of_nonneg_right hC_ge_frac
      (add_nonneg (sq_nonneg ε) htail_nn))
  · -- Subcase 3b: `sStar ≤ 2^(1/4) * K` (direct split at cutoff `s = K`).
    rw [not_lt] at hs_high
    obtain ⟨-, hpl_tot, hplan⟩ := plancherel_angularFourier_split hf_int hf_lp K
    have hsupp : tsupport f ⊆ Metric.ball 0 R := (memSourceClass_iff.mp hf).1
    have hlow_bound : lowFreqIntegral f K ≤ lowFreqDiscrepancyConst n R * ε ^ 2 := by
      rw [hε_def]
      exact (lowFreqIntegral_le_discrepancy_sq hR hf_int hf_lp hsupp hu ⟨hK_pos.le, le_rfl⟩).1
    have hX_le_K : X ≤ ((2 : ℝ) ^ ((1 : ℝ) / 4) * A) * K := by
      have h1 := mul_le_mul_of_nonneg_left hs_high hA_pos.le
      have hAx : A * sStar = X := by
        rw [hs_def, ← mul_assoc, mul_inv_cancel₀ hA_pos.ne', one_mul]
      rw [hAx] at h1
      linarith only [h1, show A * ((2 : ℝ) ^ ((1 : ℝ) / 4) * K) =
        ((2 : ℝ) ^ ((1 : ℝ) / 4) * A) * K by ring]
    have hhigh_bound : highFreqIntegral f K ≤
        fourierGeomConst n R * ((2 : ℝ) ^ ((1 : ℝ) / 4) * A) ^ p * tailTerm := by
      have hh := highFreqIntegral_tail_bound hR hd hnd hf hK_pos
      have hpow_le : X ^ p ≤ (((2 : ℝ) ^ ((1 : ℝ) / 4) * A) * K) ^ p :=
        pow_le_pow_left₀ hX_pos.le hX_le_K p
      rw [mul_pow] at hpow_le
      have hfrac_le : M ^ 2 / K ^ p ≤ ((2 : ℝ) ^ ((1 : ℝ) / 4) * A) ^ p * tailTerm := by
        rw [htail_X, div_le_iff₀ (pow_pos hK_pos p)]
        have h2 : M ^ 2 ≤ M ^ 2 / X ^ p * (((2 : ℝ) ^ ((1 : ℝ) / 4) * A) ^ p * K ^ p) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hX_pos p)]
          exact mul_le_mul_of_nonneg_left hpow_le (sq_nonneg M)
        linarith only [h2, show M ^ 2 / X ^ p * (((2 : ℝ) ^ ((1 : ℝ) / 4) * A) ^ p * K ^ p) =
          ((2 : ℝ) ^ ((1 : ℝ) / 4) * A) ^ p * (M ^ 2 / X ^ p) * K ^ p by ring]
      calc
        highFreqIntegral f K ≤ fourierGeomConst n R * (M ^ 2 / K ^ p) := by
          simpa [mul_div_assoc] using hh
        _ ≤ fourierGeomConst n R * (((2 : ℝ) ^ ((1 : ℝ) / 4) * A) ^ p * tailTerm) :=
          mul_le_mul_of_nonneg_left hfrac_le (fourierGeomConst_pos hR).le
        _ = fourierGeomConst n R * ((2 : ℝ) ^ ((1 : ℝ) / 4) * A) ^ p * tailTerm := by ring
    have hsum_le : (2 * Real.pi) ^ n * (∫ x, ‖f x‖ ^ 2) ≤
        (lowFreqDiscrepancyConst n R +
          lowFreqContinuationConst n R * (p : ℝ) ^ p +
          fourierGeomConst n R * ((2 : ℝ) ^ ((1 : ℝ) / 4) * A) ^ p) *
          (ε ^ 2 + tailTerm) := by
      have hld_nn : 0 ≤ lowFreqDiscrepancyConst n R := (lowFreqDiscrepancyConst_pos hR).le
      have hlc_nn : 0 ≤ lowFreqContinuationConst n R * (p : ℝ) ^ p :=
        mul_nonneg (lowFreqContinuationConst_pos hR).le (by positivity)
      have hfg_nn : 0 ≤ fourierGeomConst n R * ((2 : ℝ) ^ ((1 : ℝ) / 4) * A) ^ p :=
        mul_nonneg (fourierGeomConst_pos hR).le (by positivity)
      have heps_nn : 0 ≤ ε ^ 2 := sq_nonneg ε
      nlinarith only [hpl_tot, hplan, hlow_bound, hhigh_bound, heps_nn, htail_nn,
        hld_nn, hlc_nn, hfg_nn]
    have hdiv : ∫ x, ‖f x‖ ^ 2 ≤
        ((lowFreqDiscrepancyConst n R +
          lowFreqContinuationConst n R * (p : ℝ) ^ p +
          fourierGeomConst n R * ((2 : ℝ) ^ ((1 : ℝ) / 4) * A) ^ p) /
          (2 * Real.pi) ^ n) * (ε ^ 2 + tailTerm) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ h2pi_pos]
      linarith only [show (2 * Real.pi) ^ n * (∫ x, ‖f x‖ ^ 2) =
        (∫ x, ‖f x‖ ^ 2) * (2 * Real.pi) ^ n by ring, hsum_le]
    exact hdiv.trans (mul_le_mul_of_nonneg_right hC_ge_frac
      (add_nonneg (sq_nonneg ε) htail_nn))

/-- Unit-norm ($M = 1$) specialization of `main_theorem_increasing_stability`: for every
$f \in \mathcal{C}_{1, d}$ ($n < 4 d$, $R > 0$, $K > 1$),
$$\int_{\mathbb{R}^n} \|f(x)\|^2\,dx \le C\left(\epsilon^2 +
  \frac{1}{\bigl(K^{2/3}\,|\ln \epsilon|^{1/4}\bigr)^{4 d - n}}\right).$$ -/
theorem main_theorem_increasing_stability_unit {n : ℕ} [NeZero n]
    {d : ℕ} (hd : 0 < d) (hnd : n < 4 * d)
    {R K : ℝ} (hR : 0 < R) (hK : 1 < K)
    {f : EuclideanSpace ℝ (Fin n) → ℂ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : MemSourceClass R 1 d f)
    (hu : IsMultiFreqRadiatedWave R K f u) :
    ∫ x, ‖f x‖ ^ 2 ≤
      increasingStabilityConst n d R *
        ((multiFreqDiscrepancy R K u) ^ 2 +
          1 / (K ^ ((2 : ℝ) / 3) *
            |Real.log (multiFreqDiscrepancy R K u)| ^ ((1 : ℝ) / 4)) ^ (4 * d - n)) := by
  simpa using main_theorem_increasing_stability hd hnd hR zero_lt_one hK hf hu

end Papers.arxiv_2402_15976
