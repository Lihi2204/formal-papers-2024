module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yulin Gong, Wenbo Li, Shiping Liu,
   "Discrete trace formulas and holomorphic functional calculus for the adjacency matrix of
   regular graphs", arXiv:2406.17505 (v3), https://arxiv.org/abs/2406.17505. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.NonBacktracking.ChebyshevPoly
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2406_17505.DiscreteTraceFormulas
public import Papers.arxiv_2406_17505.Joukowsky
public import Papers.arxiv_2406_17505.KestenMcKaySpectral
public import Papers.arxiv_2406_17505.NonBacktrackingOp
public import Papers.arxiv_2406_17505.PrimeCircuits

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Papers.arxiv_2406_17505.Circuits
import Papers.arxiv_2406_17505.StieltjesTransforms
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Cosine.Transfer
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Orthogonality

/-!
# Converse Discrete Trace Formula on $\overline{\Omega(q^{1/2})}$

This module formalizes the converse trace theorem (`\eqref{convergent}`, `main.tex:728-732`) of
Gong, Li, and Liu (*Discrete trace formulas and holomorphic functional calculus for the adjacency
matrix of regular graphs*, `arXiv:2406.17505v3`) under standard Lean axioms:

- `closure_joukowskyEllipse_eq`: $\overline{\Omega(R)} = \mathcal{J}(\{1 \le |z| \le R\})$ for
  $R > 1$.
- `tendstoUniformlyOn_vietaLucas_of_summable` and
  `tendstoUniformlyOn_vietaLucas_closure_of_summable`: uniform convergence of
  $\sum_{n=0}^{\infty} a_n Y_n(z)$ on $\overline{\Omega(q^{1/2})}$ whenever
  $\sum_{n=0}^{\infty} |a_n| q^{n/2} < \infty$.
- `coeff_eq_cos_integral_of_summable_vietaLucas`: coefficient recovery
  $\hat{h}(m) = a_m$ ($m \ge 1$).
- `sum_eigenvalues_eq_card_mul_integral_add_tsum_primeCircuitClass_of_summable_vietaLucas` and
  `sum_eigenvalues_eq_card_mul_intervalIntegral_add_tsum_primeCircuitClass_of_summable_vietaLucas`:
  Theorem 5.3 discrete trace formula for every function satisfying `\eqref{convergent}`.
-/

public section

namespace Papers.arxiv_2406_17505

open Complex Filter MeasureTheory Polynomial Set TauCeti TauCeti.SerreGraph Topology
open PaperLib PaperLib.Polynomial
open scoped BigOperators ENNReal

/-- Exact closure characterization $\overline{\Omega(R)} = \mathcal{J}(\{1 \le |z| \le R\})$ for
$R > 1$. -/
theorem closure_joukowskyEllipse_eq {R : ℝ} (hR : 1 < R) :
    closure (joukowskyEllipse R) = joukowsky '' {z : ℂ | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ R} := by
  have hR_pos : 0 < R := zero_lt_one.trans hR
  let A : Set ℂ := {z : ℂ | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ R}
  have hA_cpt : IsCompact A :=
    (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
      fun z hz ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hz.2
  have hj_cont : ContinuousOn joukowsky A := fun z hz ↦
    (differentiableAt_joukowsky (norm_ne_zero_iff.mp (by linarith [hz.1]))).continuousAt
      |>.continuousWithinAt
  have himg_closed : IsClosed (joukowsky '' A) := (hA_cpt.image_of_continuousOn hj_cont).isClosed
  apply Subset.antisymm
  · refine closure_minimal (fun w hw ↦ ?_) himg_closed
    obtain ⟨z, hz1, hzR, rfl⟩ := exists_norm_ge_one_joukowsky_eq hR hw
    exact ⟨z, ⟨hz1, hzR.le⟩, rfl⟩
  · rintro _ ⟨z, ⟨hz1, hzR⟩, rfl⟩
    rcases hzR.eq_or_lt with hz_eq | hz_lt
    · let u : ℕ → ℂ := fun n ↦ (1 - 1 / ((n : ℝ) + 2)) • z
      have hu_tend : Tendsto (fun n ↦ joukowsky (u n)) atTop (𝓝 (joukowsky z)) := by
        refine (differentiableAt_joukowsky (norm_ne_zero_iff.mp (by linarith))).continuousAt
          |>.tendsto.comp ?_
        have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (Filter.tendsto_add_atTop_nat 1)
        have h2 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
          refine h1.congr fun n ↦ ?_; dsimp; push_cast; ring
        have hcoef : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 : ℝ)) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h2
        simpa [u] using hcoef.smul (tendsto_const_nhds (x := z))
      refine mem_closure_of_tendsto hu_tend (eventually_atTop.mpr ?_)
      have hR2_inv : (R ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ hR (by norm_num))
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.mpr hR2_inv)
      refine ⟨N + 1, fun n hn ↦ ?_⟩
      have hfac_pos : 0 < 1 - 1 / ((n : ℝ) + 2) := by
        have hlt : 1 / ((n : ℝ) + 2) < 1 := by
          rw [div_lt_one (by positivity)]; linarith
        linarith
      have hfac_lt1 : 1 - 1 / ((n : ℝ) + 2) < 1 := by
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
        linarith
      have hnorm_u : ‖u n‖ = (1 - 1 / ((n : ℝ) + 2)) * R := by
        dsimp [u]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hfac_pos.le, hz_eq]
      have hinv_lt : R⁻¹ < ‖u n‖ := by
        have hn_ge : (N : ℝ) + 1 ≤ (n : ℝ) + 2 := by
          have : (N : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        have hn_lt : 1 / ((n : ℝ) + 2) < 1 - (R ^ 2)⁻¹ :=
          lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) hn_ge) hN
        have hinv2_lt : (R ^ 2)⁻¹ < 1 - 1 / ((n : ℝ) + 2) := by linarith
        have hmul : (R ^ 2)⁻¹ * R < (1 - 1 / ((n : ℝ) + 2)) * R :=
          mul_lt_mul_of_pos_right hinv2_lt hR_pos
        have hRinv_eq : (R ^ 2)⁻¹ * R = R⁻¹ := by field_simp [hR_pos.ne']
        rw [hnorm_u, ← hRinv_eq]; exact hmul
      have hlt_R : ‖u n‖ < R := by
        rw [hnorm_u]; exact mul_lt_of_lt_one_left hR_pos hfac_lt1
      rw [← surjOn_joukowsky_annulus hR]
      exact ⟨u n, ⟨hinv_lt, hlt_R⟩, rfl⟩
    · refine subset_closure ?_
      rw [← surjOn_joukowsky_annulus hR]
      exact ⟨z, ⟨(inv_lt_one_of_one_lt₀ hR).trans_le hz1, hz_lt⟩, rfl⟩

private lemma norm_eval_vietaLucas_le_of_mem_joukowskyClosed {R : ℝ} (hR : 1 ≤ R) {w : ℂ}
    (hw : w ∈ joukowsky '' {z : ℂ | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ R}) (n : ℕ) :
    ‖(Polynomial.vietaLucas ℂ n).eval w‖ ≤ 2 * R ^ n := by
  rcases hw with ⟨z, ⟨hz1, hzR⟩, rfl⟩
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [joukowsky_def, Polynomial.eval_vietaLucas_add_inv hn hz0]
    refine (norm_add_le _ _).trans ?_
    rw [norm_pow, norm_pow, norm_inv]
    have h1 : ‖z‖ ^ n ≤ R ^ n := pow_le_pow_left₀ (norm_nonneg z) hzR n
    have h2 : (‖z‖⁻¹) ^ n ≤ R ^ n :=
      (pow_le_one₀ (inv_nonneg.mpr (norm_nonneg z)) (inv_le_one_of_one_le₀ hz1)).trans
        (one_le_pow₀ (hR.trans' le_rfl))
    linarith

private lemma rpow_div_two_eq_half_pow {q : ℕ} (hq : 1 ≤ q) (n : ℕ) :
    ((q : ℝ) ^ (1 / 2 : ℝ)) ^ n = (q : ℝ) ^ ((n : ℝ) / 2) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [← Real.rpow_natCast ((q : ℝ) ^ (1 / 2 : ℝ)) n, ← Real.rpow_mul hq_pos.le]
  congr 1; ring

/-- Uniform convergence of $\sum_{n=0}^{\infty} a_n Y_n(z)$ on
$\mathcal{J}(\{1 \le |z| \le q^{1/2}\})$ (which equals $\overline{\Omega(q^{1/2})}$ for $q \ge 2$
and $[-2, 2]$ for $q = 1$) under $\sum_{n=0}^{\infty} |a_n| q^{n/2} < \infty$
(`\eqref{convergent}`). -/
theorem tendstoUniformlyOn_vietaLucas_of_summable {q : ℕ} (hq : 1 ≤ q) {a : ℕ → ℂ}
    (ha : Summable (fun n : ℕ ↦ ‖a n‖ * (q : ℝ) ^ ((n : ℝ) / 2))) :
    TendstoUniformlyOn
      (fun N z ↦ ∑ n ∈ Finset.range N, a n * (Polynomial.vietaLucas ℂ n).eval z)
      (fun z ↦ ∑' n : ℕ, a n * (Polynomial.vietaLucas ℂ n).eval z)
      atTop (joukowsky '' {z : ℂ | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ (q : ℝ) ^ (1 / 2 : ℝ)}) := by
  have hq_half_ge1 : (1 : ℝ) ≤ (q : ℝ) ^ (1 / 2 : ℝ) :=
    Real.one_le_rpow (Nat.one_le_cast.mpr hq) (by norm_num)
  refine tendstoUniformlyOn_tsum_nat (f := fun n z ↦ a n * (Polynomial.vietaLucas ℂ n).eval z)
    (ha.mul_left 2) fun n z hz ↦ ?_
  rw [norm_mul]
  calc ‖a n‖ * ‖(Polynomial.vietaLucas ℂ n).eval z‖
      ≤ ‖a n‖ * (2 * ((q : ℝ) ^ (1 / 2 : ℝ)) ^ n) :=
        mul_le_mul_of_nonneg_left (norm_eval_vietaLucas_le_of_mem_joukowskyClosed hq_half_ge1 hz n)
          (norm_nonneg _)
    _ = 2 * (‖a n‖ * (q : ℝ) ^ ((n : ℝ) / 2)) := by
        rw [rpow_div_two_eq_half_pow hq n]; ring

/-- Uniform convergence of $\sum_{n=0}^{\infty} a_n Y_n(z)$ on $\overline{\Omega(q^{1/2})}$ for
$q \ge 2$ (`\eqref{convergent}`). -/
theorem tendstoUniformlyOn_vietaLucas_closure_of_summable {q : ℕ} (hq : 2 ≤ q) {a : ℕ → ℂ}
    (ha : Summable (fun n : ℕ ↦ ‖a n‖ * (q : ℝ) ^ ((n : ℝ) / 2))) :
    TendstoUniformlyOn
      (fun N z ↦ ∑ n ∈ Finset.range N, a n * (Polynomial.vietaLucas ℂ n).eval z)
      (fun z ↦ ∑' n : ℕ, a n * (Polynomial.vietaLucas ℂ n).eval z)
      atTop (closure (joukowskyEllipse ((q : ℝ) ^ (1 / 2 : ℝ)))) := by
  have hq_gt1 : (1 : ℝ) < (q : ℝ) ^ (1 / 2 : ℝ) := by
    have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    exact Real.one_lt_rpow hq1 (by norm_num)
  rw [closure_joukowskyEllipse_eq hq_gt1]
  exact tendstoUniformlyOn_vietaLucas_of_summable (by omega) ha

/-- Coefficient recovery $\hat{h}(m) = a_m$ ($m \ge 1$) from a uniformly convergent
Vieta–Lucas expansion on $[-2, 2]$. -/
theorem coeff_eq_cos_integral_of_summable_vietaLucas {q : ℕ} (hq : 1 ≤ q) {a : ℕ → ℂ}
    (ha : Summable (fun n : ℕ ↦ ‖a n‖ * (q : ℝ) ^ ((n : ℝ) / 2))) {h : ℂ → ℂ}
    (hh : ∀ z ∈ joukowsky '' {w : ℂ | 1 ≤ ‖w‖ ∧ ‖w‖ ≤ (q : ℝ) ^ (1 / 2 : ℝ)},
      h z = ∑' n : ℕ, a n * (Polynomial.vietaLucas ℂ n).eval z)
    {m : ℕ} (hm : 1 ≤ m) :
    (Real.pi : ℂ)⁻¹ *
        ∫ θ in (0 : ℝ)..Real.pi, h (2 * Complex.cos (θ : ℂ)) * Complex.cos ((m : ℂ) * θ) =
      a m := by
  have hq_half_ge1 : (1 : ℝ) ≤ (q : ℝ) ^ (1 / 2 : ℝ) :=
    Real.one_le_rpow (Nat.one_le_cast.mpr hq) (by norm_num)
  have hq_ge1_pow : ∀ n : ℕ, (1 : ℝ) ≤ (q : ℝ) ^ ((n : ℝ) / 2) := fun n ↦ by
    rw [← rpow_div_two_eq_half_pow hq n]; exact one_le_pow₀ hq_half_ge1
  have ha_norm : Summable (fun n : ℕ ↦ ‖a n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ le_mul_of_one_le_right (norm_nonneg _) (hq_ge1_pow n)) ha
  have hmem_cos : ∀ θ : ℝ, 2 * Complex.cos (θ : ℂ) ∈
      joukowsky '' {w : ℂ | 1 ≤ ‖w‖ ∧ ‖w‖ ≤ (q : ℝ) ^ (1 / 2 : ℝ)} := fun θ ↦ by
    refine ⟨Complex.exp ((θ : ℂ) * Complex.I),
      ⟨(Complex.norm_exp_ofReal_mul_I θ).ge,
        (Complex.norm_exp_ofReal_mul_I θ).le.trans hq_half_ge1⟩,
      ?_⟩
    rw [joukowsky_def, ← Complex.exp_neg,
      show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg,
      ← Complex.ofReal_cos]
    push_cast; ring
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 Real.pi)
  have : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  let F : ℕ → ℝ → ℂ := fun n θ ↦
    a n * (Polynomial.vietaLucas ℂ n).eval (2 * Complex.cos (θ : ℂ)) * Complex.cos ((m : ℂ) * θ)
  have hY_le : ∀ (n : ℕ) (θ : ℝ),
      ‖(Polynomial.vietaLucas ℂ n).eval (2 * Complex.cos (θ : ℂ))‖ ≤ 2 := fun n θ ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [← Complex.ofReal_cos, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
        ← Polynomial.ofReal_eval_vietaLucas, Polynomial.eval_vietaLucas_two_mul_cos hn,
        Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
      linarith [Real.abs_cos_le_one ((n : ℝ) * θ)]
  have hdom := MeasureTheory.hasSum_integral_of_dominated_convergence (ι := ℕ) (μ := μ) (F := F)
    (fun n _ ↦ 2 * ‖a n‖)
    (fun n ↦ by fun_prop)
    (fun n ↦ Filter.Eventually.of_forall fun θ ↦ by
      dsimp only [F]
      have hY := hY_le n θ
      have hcos_le : ‖Complex.cos ((m : ℂ) * (θ : ℂ))‖ ≤ 1 := by
        have hc : Complex.cos ((m : ℂ) * (θ : ℂ)) = ((Real.cos (m * θ) : ℝ) : ℂ) := by
          rw [Complex.ofReal_cos]; push_cast; rfl
        rw [hc, Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_cos_le_one _
      rw [norm_mul, norm_mul]
      calc ‖a n‖ * ‖(Polynomial.vietaLucas ℂ n).eval (2 * Complex.cos (θ : ℂ))‖ *
            ‖Complex.cos ((m : ℂ) * θ)‖
          ≤ ‖a n‖ * 2 * 1 := by gcongr
        _ = 2 * ‖a n‖ := by ring)
    (Filter.Eventually.of_forall fun _ ↦ ha_norm.mul_left 2)
    (integrable_const _)
    (Filter.Eventually.of_forall fun θ ↦ by
      have hs := (ha_norm.mul_left 2).of_norm_bounded (f := fun n ↦
          a n * (Polynomial.vietaLucas ℂ n).eval (2 * Complex.cos (θ : ℂ)))
        (fun n ↦ by
          rw [norm_mul]
          exact (mul_le_mul_of_nonneg_left (hY_le n θ) (norm_nonneg _)).trans_eq (mul_comm _ _))
      have heq := hs.hasSum.mul_right (Complex.cos ((m : ℂ) * θ))
      rw [← hh (2 * Complex.cos (θ : ℂ)) (hmem_cos θ)] at heq
      exact heq)
  dsimp only [μ] at hdom
  simp_rw [← intervalIntegral.integral_of_le Real.pi_pos.le] at hdom
  have hterm : ∀ n : ℕ, (∫ θ in (0 : ℝ)..Real.pi, F n θ) =
      if n = m then a m * (Real.pi : ℂ) else 0 := fun n ↦ by
    dsimp only [F]
    simp_rw [mul_assoc (a n)]
    rw [intervalIntegral.integral_const_mul]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Polynomial.vietaLucas_zero, Polynomial.eval_one, one_mul, Nat.ne_of_lt hm,
        ↓reduceIte]
      have hint0 : (∫ θ in (0 : ℝ)..Real.pi, Complex.cos ((m : ℂ) * θ)) =
          (((∫ θ in (0 : ℝ)..Real.pi, TauCeti.chebyshevCosine m θ : ℝ) : ℂ)) := by
        have hfun : (fun θ : ℝ ↦ Complex.cos ((m : ℂ) * θ)) =
            fun θ : ℝ ↦ ((TauCeti.chebyshevCosine m θ : ℝ) : ℂ) := by
          ext θ; rw [TauCeti.chebyshevCosine_def, Complex.ofReal_cos]; push_cast; rfl
        rw [hfun, intervalIntegral.integral_ofReal]
      rw [hint0, TauCeti.integral_chebyshevCosine_of_ne_zero (by omega), Complex.ofReal_zero,
        mul_zero]
    · have hfun : (fun θ : ℝ ↦
          (Polynomial.vietaLucas ℂ n).eval (2 * Complex.cos (θ : ℂ)) *
            Complex.cos ((m : ℂ) * θ)) =
          fun θ : ℝ ↦
            ((2 * (TauCeti.chebyshevCosine n θ * TauCeti.chebyshevCosine m θ) : ℝ) : ℂ) := by
        ext θ
        rw [← Complex.ofReal_cos, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
          ← Polynomial.ofReal_eval_vietaLucas, Polynomial.eval_vietaLucas_two_mul_cos hn,
          TauCeti.chebyshevCosine_def, TauCeti.chebyshevCosine_def]
        push_cast; ring
      rw [hfun, intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
        TauCeti.integral_chebyshevCosine_mul_chebyshevCosine_eq_ite]
      by_cases hnm : n = m
      · subst hnm
        simp only [↓reduceIte, TauCeti.chebyshevTNormSq_of_ne_zero (by omega : n ≠ 0)]
        push_cast; field_simp
      · simp [hnm]
  have htsum_eq : (∑' n : ℕ, ∫ θ in (0 : ℝ)..Real.pi, F n θ) = a m * (Real.pi : ℂ) := by
    simp_rw [hterm]
    rw [tsum_eq_single m (fun n hnm ↦ by simp [hnm])]; simp
  rw [← hdom.tsum_eq, htsum_eq, mul_comm (a m) (Real.pi : ℂ), ← mul_assoc,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero), one_mul]

/-- Auxiliary uniform-bound integration step for $\mu_G$ and $\mu_q$ in the converse theorem. -/
private lemma hasSum_integral_vietaLucas_of_summable {q : ℕ} (hq : 1 ≤ q) {a : ℕ → ℂ}
    (ha : Summable (fun n : ℕ ↦ ‖a n‖ * (q : ℝ) ^ ((n : ℝ) / 2))) {h : ℂ → ℂ}
    (hh : ∀ z ∈ joukowsky '' {w : ℂ | 1 ≤ ‖w‖ ∧ ‖w‖ ≤ (q : ℝ) ^ (1 / 2 : ℝ)},
      h z = ∑' n : ℕ, a n * (Polynomial.vietaLucas ℂ n).eval z)
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsupp : μ (Set.Icc (-((q : ℝ) ^ (1 / 2 : ℝ) + (q : ℝ) ^ (-(1 / 2 : ℝ))))
      ((q : ℝ) ^ (1 / 2 : ℝ) + (q : ℝ) ^ (-(1 / 2 : ℝ))))ᶜ = 0) :
    HasSum (fun n : ℕ ↦ a n * ∫ x : ℝ, (Polynomial.vietaLucas ℂ n).eval (x : ℂ) ∂μ)
      (∫ x : ℝ, h x ∂μ) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_half_ge1 : (1 : ℝ) ≤ (q : ℝ) ^ (1 / 2 : ℝ) :=
    Real.one_le_rpow (Nat.one_le_cast.mpr hq) (by norm_num)
  have hq_inv_rpow : ((q : ℝ) ^ (1 / 2 : ℝ))⁻¹ = (q : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_neg hq_pos.le]
  have hsupp_ae : ∀ᵐ x ∂μ, |x| ≤ (q : ℝ) ^ (1 / 2 : ℝ) + (q : ℝ) ^ (-(1 / 2 : ℝ)) :=
    (ae_iff.mpr hsupp).mono fun _ hx ↦ abs_le.mpr hx
  have hmem_ofReal : ∀ {x : ℝ}, |x| ≤ (q : ℝ) ^ (1 / 2 : ℝ) + (q : ℝ) ^ (-(1 / 2 : ℝ)) →
      (x : ℂ) ∈ joukowsky '' {w : ℂ | 1 ≤ ‖w‖ ∧ ‖w‖ ≤ (q : ℝ) ^ (1 / 2 : ℝ)} := fun {x} hx ↦ by
    have hx' : |x| ≤ (q : ℝ) ^ (1 / 2 : ℝ) + ((q : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by rwa [hq_inv_rpow]
    obtain ⟨z, hz1, hzR, hzx⟩ := exists_joukowsky_ofReal_between hq_half_ge1 hx'
    exact ⟨z, ⟨hz1, hzR⟩, hzx⟩
  let F : ℕ → ℝ → ℂ := fun n x ↦ a n * (Polynomial.vietaLucas ℂ n).eval (x : ℂ)
  have hdom := MeasureTheory.hasSum_integral_of_dominated_convergence (ι := ℕ) (μ := μ) (F := F)
    (fun n _ ↦ 2 * (‖a n‖ * (q : ℝ) ^ ((n : ℝ) / 2)))
    (fun n ↦ aestronglyMeasurable_const.mul
      ((Polynomial.vietaLucas ℂ n).continuous.aestronglyMeasurable.comp_aemeasurable
        Complex.continuous_ofReal.aemeasurable))
    (fun n ↦ hsupp_ae.mono fun x hx ↦ by
      dsimp only [F]; rw [norm_mul]
      calc ‖a n‖ * ‖(Polynomial.vietaLucas ℂ n).eval (x : ℂ)‖
          ≤ ‖a n‖ * (2 * ((q : ℝ) ^ (1 / 2 : ℝ)) ^ n) :=
            mul_le_mul_of_nonneg_left
              (norm_eval_vietaLucas_le_of_mem_joukowskyClosed hq_half_ge1 (hmem_ofReal hx) n)
              (norm_nonneg _)
        _ = 2 * (‖a n‖ * (q : ℝ) ^ ((n : ℝ) / 2)) := by
            rw [rpow_div_two_eq_half_pow hq n]; ring)
    (Filter.Eventually.of_forall fun _ ↦ ha.mul_left 2)
    (integrable_const _)
    (hsupp_ae.mono fun x hx ↦ by
      have hs : Summable (fun n : ℕ ↦ ‖a n * (Polynomial.vietaLucas ℂ n).eval (x : ℂ)‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ by
          rw [norm_mul]
          calc ‖a n‖ * ‖(Polynomial.vietaLucas ℂ n).eval (x : ℂ)‖
              ≤ ‖a n‖ * (2 * ((q : ℝ) ^ (1 / 2 : ℝ)) ^ n) :=
                mul_le_mul_of_nonneg_left
                  (norm_eval_vietaLucas_le_of_mem_joukowskyClosed hq_half_ge1 (hmem_ofReal hx) n)
                  (norm_nonneg _)
            _ = 2 * (‖a n‖ * (q : ℝ) ^ ((n : ℝ) / 2)) := by
                rw [rpow_div_two_eq_half_pow hq n]; ring) (ha.mul_left 2)
      have hsum := hs.of_norm.hasSum
      rwa [← hh (x : ℂ) (hmem_ofReal hx)] at hsum)
  exact hdom.congr_fun fun n ↦ (MeasureTheory.integral_const_mul _ _).symm

private lemma graphSpectralMeasure_supp_stieltjes {Γ : SerreGraph} [Fintype Γ.V]
    [DecidableEq Γ.V] [Nonempty Γ.V] {q : ℕ} (hReg : IsRegular Γ (q + 1)) (hq : 1 ≤ q) :
    (graphSpectralMeasure Γ (q : ℝ) : Measure ℝ)
      (Set.Icc (-((q : ℝ) ^ (1 / 2 : ℝ) + (q : ℝ) ^ (-(1 / 2 : ℝ))))
        ((q : ℝ) ^ (1 / 2 : ℝ) + (q : ℝ) ^ (-(1 / 2 : ℝ))))ᶜ = 0 := by
  rw [graphSpectralMeasure_def, Matrix.spectralMeasure_apply _ _ measurableSet_Icc.compl]
  have h0 : ∑ i : Γ.V, (Set.Icc (-((q : ℝ) ^ (1 / 2 : ℝ) + (q : ℝ) ^ (-(1 / 2 : ℝ))))
      ((q : ℝ) ^ (1 / 2 : ℝ) + (q : ℝ) ^ (-(1 / 2 : ℝ))))ᶜ.indicator (1 : ℝ → ℝ≥0∞)
      ((isHermitian_scaledAdjMatrix Γ (q : ℝ)).eigenvalues i) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem
      (fun hm ↦ absurd (abs_le.mp (abs_eigenvalue_scaledAdjMatrix_le_stieltjes hReg hq i)) hm) _
  rw [h0, mul_zero]

private lemma kestenMcKayMeasure_supp_stieltjes {q : ℕ} (hq : 1 ≤ q) :
    kestenMcKayMeasure (q : ℝ)
      (Set.Icc (-((q : ℝ) ^ (1 / 2 : ℝ) + (q : ℝ) ^ (-(1 / 2 : ℝ))))
        ((q : ℝ) ^ (1 / 2 : ℝ) + (q : ℝ) ^ (-(1 / 2 : ℝ))))ᶜ = 0 := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2le : (2 : ℝ) ≤ (q : ℝ) ^ (1 / 2 : ℝ) + (q : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have hsq : 0 ≤ ((q : ℝ) ^ (1 / 2 : ℝ) - (q : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 := sq_nonneg _
    have hprod : (q : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (-(1 / 2 : ℝ)) = 1 := by
      rw [← Real.rpow_add hq_pos]; norm_num
    nlinarith [Real.rpow_nonneg hq_pos.le (1 / 2 : ℝ),
      Real.rpow_nonneg hq_pos.le (-(1 / 2 : ℝ))]
  exact measure_mono_null (Set.compl_subset_compl.mpr (Set.Icc_subset_Icc (neg_le_neg h2le) h2le))
    (ae_iff.mp (ae_mem_Icc_kestenMcKay_stieltjes hq))

private lemma hasSum_sum_eigenvalues_sub_card_mul_integral_of_summable_vietaLucas
    {Γ : SerreGraph} [Fintype Γ.V] [DecidableEq Γ.V] [Nonempty Γ.V] {q : ℕ}
    (hReg : IsRegular Γ (q + 1)) (hq : 1 ≤ q) {a : ℕ → ℂ}
    (ha : Summable (fun n : ℕ ↦ ‖a n‖ * (q : ℝ) ^ ((n : ℝ) / 2))) {h : ℂ → ℂ}
    (hh : ∀ z ∈ joukowsky '' {w : ℂ | 1 ≤ ‖w‖ ∧ ‖w‖ ≤ (q : ℝ) ^ (1 / 2 : ℝ)},
      h z = ∑' n : ℕ, a n * (Polynomial.vietaLucas ℂ n).eval z) :
    HasSum
      (fun r : ℕ ↦ (q : ℂ) ^ (-((r + 1 : ℕ) : ℂ) / 2) * a (r + 1) *
        (circuitCount Γ (r + 1) : ℂ))
      ((∑ k : Γ.V,
          h ((q : ℂ) ^ (-(1 / 2 : ℂ)) * ((isHermitian_adjMatrix Γ).eigenvalues k : ℂ))) -
        (Fintype.card Γ.V : ℂ) * (∫ x : ℝ, h x ∂kestenMcKayMeasure (q : ℝ))) := by
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq
  have : IsProbabilityMeasure (kestenMcKayMeasure (q : ℝ)) :=
    isProbabilityMeasure_kestenMcKayMeasure hq_ge1
  have hsumG := hasSum_integral_vietaLucas_of_summable hq ha hh
    (graphSpectralMeasure Γ (q : ℝ) : Measure ℝ) (graphSpectralMeasure_supp_stieltjes hReg hq)
  have hsumQ := hasSum_integral_vietaLucas_of_summable hq ha hh
    (kestenMcKayMeasure (q : ℝ)) (kestenMcKayMeasure_supp_stieltjes hq)
  have hsub := (hsumG.sub hsumQ).const_smul (Fintype.card Γ.V : ℂ)
  simp_rw [smul_eq_mul] at hsub
  rw [mul_sub] at hsub
  have heig_lhs : (Fintype.card Γ.V : ℂ) *
      (∫ x : ℝ, h x ∂(graphSpectralMeasure Γ (q : ℝ) : Measure ℝ)) =
      ∑ k : Γ.V, h ((q : ℂ) ^ (-(1 / 2 : ℂ)) * ((isHermitian_adjMatrix Γ).eigenvalues k : ℂ)) := by
    have hint := integral_graphSpectralMeasure (Γ := Γ) (q : ℝ) (fun x : ℝ ↦ h (x : ℂ))
    rw [hint, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast,
      ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'), one_mul,
      sum_h_adjMatrix_eigenvalues_eq hq h]
  rw [heig_lhs] at hsub
  have hshift := (hasSum_nat_add_iff' 1).mpr hsub
  have h0 : (Fintype.card Γ.V : ℂ) * (a 0 *
      ∫ x : ℝ, (Polynomial.vietaLucas ℂ 0).eval (x : ℂ)
        ∂(graphSpectralMeasure Γ (q : ℝ) : Measure ℝ) -
      a 0 * ∫ x : ℝ, (Polynomial.vietaLucas ℂ 0).eval (x : ℂ) ∂kestenMcKayMeasure (q : ℝ)) = 0 := by
    simp
  rw [Finset.sum_range_one, h0, sub_zero] at hshift
  refine hshift.congr_fun fun r ↦ ?_
  have hG_r : (∫ x : ℝ, (Polynomial.vietaLucas ℂ (r + 1)).eval (x : ℂ)
        ∂(graphSpectralMeasure Γ (q : ℝ) : Measure ℝ)) -
      (∫ x : ℝ, (Polynomial.vietaLucas ℂ (r + 1)).eval (x : ℂ) ∂kestenMcKayMeasure (q : ℝ)) =
      (q : ℂ) ^ (-((r + 1 : ℕ) : ℂ) / 2) *
        ((circuitCount Γ (r + 1) : ℂ) / (Fintype.card Γ.V : ℂ)) := by
    have hreal := congrArg (fun y : ℝ ↦ (y : ℂ))
      (integral_vietaLucas_graphSpectralMeasure hReg hq (r + 1))
    simp_rw [← Polynomial.ofReal_eval_vietaLucas]
    have hI1 : (∫ x : ℝ, (((Polynomial.vietaLucas ℝ (r + 1)).eval x : ℝ) : ℂ)
          ∂(graphSpectralMeasure Γ (q : ℝ) : Measure ℝ)) =
        (((∫ x : ℝ, (Polynomial.vietaLucas ℝ (r + 1)).eval x
          ∂(graphSpectralMeasure Γ (q : ℝ) : Measure ℝ) : ℝ) : ℂ)) := integral_ofReal
    have hI2 : (∫ x : ℝ, (((Polynomial.vietaLucas ℝ (r + 1)).eval x : ℝ) : ℂ)
          ∂kestenMcKayMeasure (q : ℝ)) =
        (((∫ x : ℝ, (Polynomial.vietaLucas ℝ (r + 1)).eval x
          ∂kestenMcKayMeasure (q : ℝ) : ℝ) : ℂ)) := integral_ofReal
    rw [hI1, hI2, hreal, Complex.ofReal_add, Complex.ofReal_mul,
      ← cpow_neg_div_two_eq_ofReal hq (r + 1)]
    push_cast; ring
  have hc0 : (Fintype.card Γ.V : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  simp only [← mul_sub]
  rw [hG_r]; field_simp [hc0]

private lemma summable_norm_circuit_trace_term_of_summable_vietaLucas
    {Γ : SerreGraph} [Finite Γ.V] {q : ℕ} (hReg : IsRegular Γ (q + 1)) (hq : 1 ≤ q)
    {a : ℕ → ℂ} (ha : Summable (fun n : ℕ ↦ ‖a n‖ * (q : ℝ) ^ ((n : ℝ) / 2))) :
    Summable (fun r : ℕ ↦
      ‖(q : ℂ) ^ (-((r + 1 : ℕ) : ℂ) / 2) * a (r + 1) * (circuitCount Γ (r + 1) : ℂ)‖) := by
  classical
  have := Fintype.ofFinite Γ.V
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun r ↦ ?_)
    ((ha.comp_injective Nat.succ_injective).mul_left ((Fintype.card Γ.V : ℝ) * (q + 1 : ℝ)))
  have hc_le : (circuitCount Γ (r + 1) : ℝ) ≤
      (Fintype.card Γ.V : ℝ) * ((q + 1 : ℝ) * (q : ℝ) ^ r) := by
    have h1 := circuitCount_le_closedNbwCount hReg.isLocallyFinite (r + 1)
    have h2 := closedNbwCount_le hReg (r + 1)
    have h12 : circuitCount Γ (r + 1) ≤ Fintype.card Γ.V * ((q + 1) * q ^ r) := by
      simpa using h1.trans h2
    exact_mod_cast h12
  have hq_pow : (q : ℝ) ^ (-(((r + 1 : ℕ) : ℝ) / 2)) * (q : ℝ) ^ r ≤
      (q : ℝ) ^ (((r + 1 : ℕ) : ℝ) / 2) := by
    have hle : (q : ℝ) ^ r ≤ (q : ℝ) ^ (r + 1) := pow_le_pow_right₀ hq_ge1 (Nat.le_succ r)
    have hprod : (q : ℝ) ^ (-(((r + 1 : ℕ) : ℝ) / 2)) * (q : ℝ) ^ (r + 1) =
        (q : ℝ) ^ (((r + 1 : ℕ) : ℝ) / 2) := by
      rw [← Real.rpow_natCast (q : ℝ) (r + 1), ← Real.rpow_add hq_pos]
      congr 1; push_cast; ring
    exact (mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hq_pos.le _)).trans_eq hprod
  rw [norm_mul, norm_mul, norm_cpow_neg_div_two hq (r + 1), Complex.norm_natCast]
  calc (q : ℝ) ^ (-(((r + 1 : ℕ) : ℝ) / 2)) * ‖a (r + 1)‖ * (circuitCount Γ (r + 1) : ℝ)
      ≤ (q : ℝ) ^ (-(((r + 1 : ℕ) : ℝ) / 2)) * ‖a (r + 1)‖ *
          ((Fintype.card Γ.V : ℝ) * ((q + 1 : ℝ) * (q : ℝ) ^ r)) := by gcongr
    _ = (Fintype.card Γ.V : ℝ) * (q + 1 : ℝ) *
          (‖a (r + 1)‖ * ((q : ℝ) ^ (-(((r + 1 : ℕ) : ℝ) / 2)) * (q : ℝ) ^ r)) := by ring
    _ ≤ (Fintype.card Γ.V : ℝ) * (q + 1 : ℝ) *
          (‖a (r + 1)‖ * (q : ℝ) ^ (((r + 1 : ℕ) : ℝ) / 2)) := by gcongr

/-- **Converse Theorem (`\eqref{convergent}`, `main.tex:728-732`)**: if
$\sum_{n=0}^{\infty} |a_n| q^{n/2} < \infty$ and $h(z) = \sum_{n=0}^{\infty} a_n Y_n(z)$ on
$\mathcal{J}(\{1 \le |w| \le q^{1/2}\})$ (equal to $\overline{\Omega(q^{1/2})}$ for $q \ge 2$),
then the prime-circuit discrete trace formula holds for $h$. -/
theorem sum_eigenvalues_eq_card_mul_integral_add_tsum_primeCircuitClass_of_summable_vietaLucas
    {Γ : SerreGraph} [Fintype Γ.V] [DecidableEq Γ.V] {q : ℕ} (hReg : IsRegular Γ (q + 1))
    (hq : 1 ≤ q) {a : ℕ → ℂ}
    (ha : Summable (fun n : ℕ ↦ ‖a n‖ * (q : ℝ) ^ ((n : ℝ) / 2))) {h : ℂ → ℂ}
    (hh : ∀ z ∈ joukowsky '' {w : ℂ | 1 ≤ ‖w‖ ∧ ‖w‖ ≤ (q : ℝ) ^ (1 / 2 : ℝ)},
      h z = ∑' n : ℕ, a n * (Polynomial.vietaLucas ℂ n).eval z) :
    ∑ k : Γ.V,
        h ((q : ℂ) ^ (-(1 / 2 : ℂ)) * ((isHermitian_adjMatrix Γ).eigenvalues k : ℂ)) =
      (Fintype.card Γ.V : ℂ) * (∫ x : ℝ, h x ∂kestenMcKayMeasure (q : ℝ)) +
        ∑' γ : PrimeCircuitClass Γ, ∑' n : ℕ,
          (classLength γ : ℂ) * a ((n + 1) * classLength γ) *
            (q : ℂ) ^ (-(((n + 1) * classLength γ : ℕ) : ℂ) / 2) := by
  by_cases hne : IsEmpty Γ.V
  · have hcirc0 : ∀ γ : PrimeCircuitClass Γ, False := fun γ ↦
      Quotient.inductionOn γ fun p ↦ hne.false p.circuit.base
    have : IsEmpty (PrimeCircuitClass Γ) := ⟨hcirc0⟩
    simp [Fintype.card_eq_zero]
  have : Nonempty Γ.V := not_isEmpty_iff.mp hne
  have hS := hasSum_sum_eigenvalues_sub_card_mul_integral_of_summable_vietaLucas hReg hq ha hh
  have hw_summ := summable_norm_circuit_trace_term_of_summable_vietaLucas hReg hq ha
  have hre := (hasSum_primeCircuitClass_of_circuit_summable hReg.isLocallyFinite
    (w := fun m ↦ (q : ℂ) ^ (-(m : ℂ) / 2) * a m) hw_summ hS).2.2
  have hre' : (∑' γ : PrimeCircuitClass Γ, ∑' n : ℕ,
      (classLength γ : ℂ) * a ((n + 1) * classLength γ) *
        (q : ℂ) ^ (-(((n + 1) * classLength γ : ℕ) : ℂ) / 2)) =
      (∑ k : Γ.V,
          h ((q : ℂ) ^ (-(1 / 2 : ℂ)) * ((isHermitian_adjMatrix Γ).eigenvalues k : ℂ))) -
        (Fintype.card Γ.V : ℂ) * (∫ x : ℝ, h x ∂kestenMcKayMeasure (q : ℝ)) := by
    rw [← hre]
    refine tsum_congr fun γ ↦ tsum_congr fun n ↦ ?_
    ring
  exact eq_add_of_sub_eq' hre'.symm

/-- **Converse Theorem, Theorem 5.3 form (`\eqref{convergent}`, `main.tex:728-732`)**: under
$\sum_{n=0}^{\infty} |a_n| q^{n/2} < \infty$, the explicit interval-integral and cosine-integral
prime trace formula of Theorem 5.3 holds for $h$. -/
theorem
    sum_eigenvalues_eq_card_mul_intervalIntegral_add_tsum_primeCircuitClass_of_summable_vietaLucas
    {Γ : SerreGraph} [Fintype Γ.V] [DecidableEq Γ.V] {q : ℕ} (hReg : IsRegular Γ (q + 1))
    (hq : 1 ≤ q) {a : ℕ → ℂ}
    (ha : Summable (fun n : ℕ ↦ ‖a n‖ * (q : ℝ) ^ ((n : ℝ) / 2))) {h : ℂ → ℂ}
    (hh : ∀ z ∈ joukowsky '' {w : ℂ | 1 ≤ ‖w‖ ∧ ‖w‖ ≤ (q : ℝ) ^ (1 / 2 : ℝ)},
      h z = ∑' n : ℕ, a n * (Polynomial.vietaLucas ℂ n).eval z) :
    ∑ k : Γ.V,
        h ((q : ℂ) ^ (-(1 / 2 : ℂ)) * ((isHermitian_adjMatrix Γ).eigenvalues k : ℂ)) =
      (Fintype.card Γ.V : ℂ) / (2 * (Real.pi : ℂ)) *
          (∫ x in (-2 : ℝ)..2,
            h (x : ℂ) * (((((q : ℝ) + 1) * Real.sqrt (4 - x ^ 2) /
              (((q : ℝ) ^ (-(1 / 2 : ℝ)) + (q : ℝ) ^ (1 / 2 : ℝ)) ^ 2 - x ^ 2)) : ℝ) : ℂ)) +
        ∑' γ : PrimeCircuitClass Γ, ∑' n : ℕ,
          (classLength γ : ℂ) *
            ((Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi,
              h (2 * Complex.cos (θ : ℂ)) *
                Complex.cos ((((n + 1) * classLength γ : ℕ) : ℂ) * θ)) *
            (q : ℂ) ^ (-(((n + 1) * classLength γ : ℕ) : ℂ) / 2) := by
  rw [sum_eigenvalues_eq_card_mul_integral_add_tsum_primeCircuitClass_of_summable_vietaLucas
      hReg hq ha hh,
    integral_kestenMcKayMeasure_eq_intervalIntegral hq h]
  have hcos : ∀ γ : PrimeCircuitClass Γ, ∀ n : ℕ,
      (Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi,
        h (2 * Complex.cos (θ : ℂ)) *
          Complex.cos ((((n + 1) * classLength γ : ℕ) : ℂ) * θ) =
        a ((n + 1) * classLength γ) := fun γ n ↦ by
    have hm : 1 ≤ (n + 1) * classLength γ :=
      Nat.mul_pos (Nat.succ_pos n) (Quotient.inductionOn γ fun p ↦ p.circuit.length_pos)
    exact coeff_eq_cos_integral_of_summable_vietaLucas hq ha hh hm
  simp_rw [hcos]; congr 1; push_cast; ring

end Papers.arxiv_2406_17505
