module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan José Rodríguez-Aldavero, Paula
   García-Molina, Luca Tagliacozzo, Juan José García-Ripoll, "Approximation and composition of
   functions in quantized tensor trains via orthogonal polynomial expansions", arXiv:2407.09609
   (v3), https://arxiv.org/abs/2407.09609v3, DOI: https://doi.org/10.1016/j.laa.2026.08.022.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_09609.ChebyshevBasis
public import Papers.arxiv_2407_09609.BenchmarksAndSampling
public import PaperLib.NumericalAnalysis.Approximation.ChebyshevRates.BoundedVariationRates
public import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Basic
public import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

import PaperLib.Analysis.Approximation.Jackson.Basic
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Chebyshev Convergence Theory and Benchmark Convergence Instantiations

Formalizes the Chebyshev convergence background cited in Section III.A
(`\label{sec:3_orthogonal-theory}`, line 186 citing Trefethen [2019] and Mason & Handscomb [2003])
and the univariate benchmark instantiations of Section IV of `arXiv:2407.09609v3`: discretized
$L^p \to L^\infty$ grid
errors, Chebyshev--Gauss aliasing bound, a.e.-derivative recurrence, algebraic bounded-variation
convergence ($\nu \ge 1$, $d > \nu$) with a $\nu = 0$ sharpness check, Bernstein-ellipse
exponential convergence, and rates on `absBench`, `gaussianBench`, and `oscillatoryBench`.

## Main declarations

* `Papers.arxiv_2407_09609.exists_abs_sub_eq_norm_Icc`,
  `Papers.arxiv_2407_09609.discretizedLpError`,
  `Papers.arxiv_2407_09609.discretizedLinftyError`,
  `Papers.arxiv_2407_09609.tendsto_discretizedLpError_atTop`.
* `Papers.arxiv_2407_09609.norm_sub_chebyshevZeroProjector_le_tsum_chebyshevCosCoeff`,
  `Papers.arxiv_2407_09609.chebyshevCosCoeff_eq_sub_of_absolutelyContinuousOnInterval`,
  `Papers.arxiv_2407_09609.tsum_abs_chebyshevCosCoeff_le_of_absolutelyContinuous`,
  `Papers.arxiv_2407_09609.norm_sub_chebyshevZeroProjector_le_of_absolutelyContinuous`,
  `Papers.arxiv_2407_09609.norm_sub_clenshawCurtisProjector_le_of_absolutelyContinuous`,
  `Papers.arxiv_2407_09609.thm1_nu_zero_stepBench_counterexample`.
* `Papers.arxiv_2407_09609.norm_sub_chebyshevZeroProjector_le_bernsteinEllipse`,
  `Papers.arxiv_2407_09609.norm_sub_clenshawCurtisProjector_le_bernsteinEllipse`,
  `Papers.arxiv_2407_09609.norm_sub_chebyshevZeroProjector_absBench_le`,
  `Papers.arxiv_2407_09609.exists_norm_sub_chebyshevZeroProjector_gaussianBench_le`,
  `Papers.arxiv_2407_09609.exists_norm_sub_chebyshevZeroProjector_oscillatoryBench_le`,
  `Papers.arxiv_2407_09609.exists_rho_oscillatoryBench_exponential_convergence`.

## Source correspondence

`main.tex` (`arXiv:2407.09609v3`): Section III.A
(`\label{sec:3_orthogonal-theory}`, line 186 citing Trefethen [2019] and Mason & Handscomb [2003])
and Section IV, covering
`\label{eq:3_func_gaussian}`, and
`\label{eq:3_func_step}`.

`thm1_nu_zero_stepBench_counterexample` is retained as a mathematical sharpness check showing why
$\nu \ge 1$ is strictly needed in the classical Chebyshev bounded-variation convergence theorem
(`norm_sub_chebyshevZeroProjector_le_of_absolutelyContinuous`) and why `stepBench` does not
converge uniformly (consistent with `arXiv:2407.09609v3` `main.tex`, line 290).
-/

public section

namespace Papers.arxiv_2407_09609

open Filter MeasureTheory Set Topology Polynomial Polynomial.Chebyshev
open scoped Polynomial Real ENNReal

/-! ### 1. Chebyshev norm and discretized $L^p$ / $L^\infty$ grid errors -/

/-- On $C([-1, 1], \mathbb{R})$, $\|f - g\|_\infty$ is attained on $[-1, 1]$. -/
theorem exists_abs_sub_eq_norm_Icc (f g : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    ∃ x : Set.Icc (-1 : ℝ) 1, ‖f - g‖ = |f x - g x| ∧
      ∀ y : Set.Icc (-1 : ℝ) 1, |f y - g y| ≤ |f x - g x| := by
  obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMaxOn ⟨⟨0, by norm_num⟩, Set.mem_univ _⟩
    (by fun_prop : Continuous fun y : Set.Icc (-1 : ℝ) 1 ↦ |f y - g y|).continuousOn
  have hle : ∀ y : Set.Icc (-1 : ℝ) 1, |f y - g y| ≤ |f x - g x| := fun y ↦ hx (Set.mem_univ y)
  refine ⟨x, le_antisymm ((ContinuousMap.norm_le _ (abs_nonneg _)).mpr fun y ↦ ?_) ?_, hle⟩
  · simpa only [Real.norm_eq_abs, ContinuousMap.sub_apply] using hle y
  · simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (f - g) x

/-- Discretized $N$-point grid $L^p$ error $((1/N) \sum_i |f(x_i) - g(x_i)|^p)^{1/p}$. -/
noncomputable def discretizedLpError (N : ℕ) (x : Fin N → ℝ) (p : ℝ) (f g : ℝ → ℝ) : ℝ :=
  ((1 / (N : ℝ)) * ∑ i : Fin N, |f (x i) - g (x i)| ^ p) ^ (1 / p)
theorem discretizedLpError_def (N : ℕ) (x : Fin N → ℝ) (p : ℝ) (f g : ℝ → ℝ) :
    discretizedLpError N x p f g =
      ((1 / (N : ℝ)) * ∑ i : Fin N, |f (x i) - g (x i)| ^ p) ^ (1 / p) := by rfl
@[simp, grind =] theorem discretizedLpError_self {N : ℕ} (x : Fin N → ℝ) {p : ℝ} (hp : 0 < p)
    (f : ℝ → ℝ) : discretizedLpError N x p f f = 0 := by
  rw [discretizedLpError_def]; simp [Real.zero_rpow hp.ne', Real.zero_rpow (inv_ne_zero hp.ne')]
theorem discretizedLpError_comm (N : ℕ) (x : Fin N → ℝ) (p : ℝ) (f g : ℝ → ℝ) :
    discretizedLpError N x p f g = discretizedLpError N x p g f := by
  simp_rw [discretizedLpError_def, abs_sub_comm]
theorem discretizedLpError_nonneg (N : ℕ) (x : Fin N → ℝ) (p : ℝ) (f g : ℝ → ℝ) :
    0 ≤ discretizedLpError N x p f g :=
  Real.rpow_nonneg
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)) _

/-- Discretized $N$-point grid $L^\infty$ error $\max_i |f(x_i) - g(x_i)|$ ($N \ge 1$). -/
noncomputable def discretizedLinftyError (N : ℕ) [NeZero N] (x : Fin N → ℝ) (f g : ℝ → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |f (x i) - g (x i)|)
theorem discretizedLinftyError_def (N : ℕ) [NeZero N] (x : Fin N → ℝ) (f g : ℝ → ℝ) :
    discretizedLinftyError N x f g =
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |f (x i) - g (x i)|) := by rfl
theorem le_discretizedLinftyError (N : ℕ) [NeZero N] (x : Fin N → ℝ) (f g : ℝ → ℝ) (i : Fin N) :
    |f (x i) - g (x i)| ≤ discretizedLinftyError N x f g :=
  Finset.le_sup' (fun j ↦ |f (x j) - g (x j)|) (Finset.mem_univ i)
theorem discretizedLinftyError_nonneg (N : ℕ) [NeZero N] (x : Fin N → ℝ) (f g : ℝ → ℝ) :
    0 ≤ discretizedLinftyError N x f g :=
  (abs_nonneg _).trans (le_discretizedLinftyError N x f g 0)
@[simp, grind =] theorem discretizedLinftyError_self (N : ℕ) [NeZero N] (x : Fin N → ℝ)
    (f : ℝ → ℝ) : discretizedLinftyError N x f f = 0 := by simp [discretizedLinftyError_def]
theorem discretizedLinftyError_comm (N : ℕ) [NeZero N] (x : Fin N → ℝ) (f g : ℝ → ℝ) :
    discretizedLinftyError N x f g = discretizedLinftyError N x g f := by
  simp_rw [discretizedLinftyError_def, abs_sub_comm]

/-- As $p \to \infty$, `discretizedLpError N x p f g` tends to `discretizedLinftyError N x f g`. -/
theorem tendsto_discretizedLpError_atTop (N : ℕ) [NeZero N] (x : Fin N → ℝ) (f g : ℝ → ℝ) :
    Tendsto (fun p : ℝ ↦ discretizedLpError N x p f g) atTop
      (𝓝 (discretizedLinftyError N x f g)) := by
  set M : ℝ := discretizedLinftyError N x f g
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  rcases eq_or_lt_of_le (discretizedLinftyError_nonneg N x f g) with hM0 | hM_pos
  · have hterm0 : ∀ i : Fin N, |f (x i) - g (x i)| = 0 := fun i ↦
      le_antisymm ((le_discretizedLinftyError N x f g i).trans hM0.symm.le) (abs_nonneg _)
    refine tendsto_const_nhds.congr' ?_; filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
    rw [show M = 0 from hM0.symm, discretizedLpError_def]
    simp [hterm0, Real.zero_rpow hp.ne', Real.zero_rpow (inv_ne_zero hp.ne')]
  · obtain ⟨i₀, _, hi₀⟩ :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty fun i : Fin N ↦ |f (x i) - g (x i)|
    have ht_lo : Tendsto (fun p : ℝ ↦ (1 / (N : ℝ)) ^ (1 / p) * M) atTop (𝓝 M) := by
      have h := ((Real.continuousAt_const_rpow (by positivity : (1 / (N : ℝ)) ≠ 0)).tendsto.comp
        (tendsto_inv_atTop_zero.congr fun p ↦ (one_div p).symm)).mul_const M
      rwa [Real.rpow_zero, one_mul] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht_lo tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp; rw [discretizedLpError_def]
      have hsingle : M ^ p ≤ ∑ i : Fin N, |f (x i) - g (x i)| ^ p := by
        rw [show M = |f (x i₀) - g (x i₀)| from hi₀]; exact Finset.single_le_sum
          (f := fun i : Fin N ↦ |f (x i) - g (x i)| ^ p)
          (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ i₀)
      exact (show (1 / (N : ℝ)) ^ (1 / p) * M = ((1 / (N : ℝ)) * M ^ p) ^ (1 / p) by
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hM_pos.le _),
          ← Real.rpow_mul hM_pos.le, mul_one_div_cancel hp.ne', Real.rpow_one]).trans_le
        (Real.rpow_le_rpow (by positivity)
          (mul_le_mul_of_nonneg_left hsingle (by positivity)) (by positivity))
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp; rw [discretizedLpError_def]
      have hsum_le : (1 / (N : ℝ)) * ∑ i : Fin N, |f (x i) - g (x i)| ^ p ≤ M ^ p :=
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow
          (abs_nonneg _) (le_discretizedLinftyError N x f g i) hp.le) (by positivity)).trans_eq
          (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              field_simp [hN_pos.ne']; rfl)
      exact (Real.rpow_le_rpow (mul_nonneg (by positivity)
          (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)) hsum_le
          (by positivity)).trans_eq
        (by rw [← Real.rpow_mul hM_pos.le, mul_one_div_cancel hp.ne', Real.rpow_one])

/-! ### 2. First-kind Chebyshev--Gauss aliasing series bound -/

private lemma norm_T_toContinuousMapOn_Icc_le_one' (k : ℤ) :
    ‖(T ℝ k).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖ ≤ 1 :=
  (ContinuousMap.norm_le _ zero_le_one).mpr fun x ↦ by
    rw [Real.norm_eq_abs, Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply,
      ← Real.cos_arccos x.2.1 x.2.2, T_real_cos]; exact Real.abs_cos_le_one _

private lemma fourier_pair_eq_two_cos (m : ℤ) (θ : ℝ) :
    fourier m (θ : AddCircle (2 * Real.pi)) + fourier (-m) (θ : AddCircle (2 * Real.pi)) =
      2 * (Real.cos ((m.natAbs : ℝ) * θ) : ℂ) := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
  rw [fourier_coe_apply, fourier_coe_apply]; set ψ : ℂ := (((m : ℝ) * θ : ℝ) : ℂ)
  have he1 : 2 * ↑Real.pi * Complex.I * ↑m * ↑θ / ↑(2 * Real.pi) = ψ * Complex.I := by
    dsimp only [ψ]; push_cast; field_simp [hpi]
  have he2 : 2 * ↑Real.pi * Complex.I * ↑(-m) * ↑θ / ↑(2 * Real.pi) = -ψ * Complex.I := by
    dsimp only [ψ]; push_cast; field_simp [hpi]
  have hcos_abs : Real.cos ((m : ℝ) * θ) = Real.cos ((m.natAbs : ℝ) * θ) := by
    rcases le_or_gt 0 m with hm0 | hm0
    · rw [← Int.cast_natCast, Int.natAbs_of_nonneg hm0]
    · rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos hm0.le, Int.cast_neg, neg_mul]
      exact (Real.cos_neg _).symm
  rw [he1, he2, show Complex.exp (ψ * Complex.I) + Complex.exp (-ψ * Complex.I) =
      2 * Complex.cos ψ by rw [Complex.cos]; ring,
    show ψ = (((m : ℝ) * θ : ℝ) : ℂ) from rfl, ← Complex.ofReal_cos, hcos_abs]

/-- Restriction of a continuous function $f$ on $[-1, 1]$ to $C([-1, 1], \mathbb{R})$. -/
abbrev restrictIcc (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc (-1) 1)) : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
  ⟨fun x ↦ f x.1, hf.comp_continuous continuous_subtype_val fun x ↦ x.2⟩

/-- **First-kind Chebyshev--Gauss aliasing series bound**: for $f$ continuous on $[-1, 1]$ with
absolutely summable `chebyshevCosCoeff f`, $\|f - L_d^{\mathrm{Cheb}} f\|_\infty \le
2 \sum_{k=0}^\infty |c_{k + d + 1}(f)|$. -/
theorem norm_sub_chebyshevZeroProjector_le_tsum_chebyshevCosCoeff {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (-1) 1)) (hsum : Summable (fun k : ℕ ↦ |chebyshevCosCoeff f k|))
    (d : ℕ) : ‖restrictIcc f hf - chebyshevZeroProjector d (restrictIcc f hf)‖ ≤
      2 * ∑' k : ℕ, |chebyshevCosCoeff f (k + (d + 1))| := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩; let G : ℝ → ℂ := fun θ ↦ (f (Real.cos θ) : ℂ)
  have hG_per : Function.Periodic G (2 * Real.pi) := fun θ ↦ by simp [G, Real.cos_periodic θ]
  have hG_cont : Continuous G := Complex.continuous_ofReal.comp
    (hf.comp_continuous Real.continuous_cos fun θ ↦ ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩)
  set g := AddCircle.liftPeriodic (T := 2 * Real.pi) G hG_per hG_cont
  have hfc : ∀ m : ℤ, fourierCoeff g m = ((chebyshevCosCoeff f m.natAbs / 2 : ℝ) : ℂ) := fun m ↦ by
    rw [fourierCoeff_eq_intervalIntegral g m (-Real.pi),
      show -Real.pi + 2 * Real.pi = Real.pi by ring]
    set h_int : ℝ → ℂ := fun x ↦ fourier (-m) (x : AddCircle (2 * Real.pi)) • G x
    have hint_cont : Continuous h_int :=
      ((fourier (-m)).continuous.comp (AddCircle.continuous_mk' _)).smul hG_cont
    have h1 : (∫ x in (-Real.pi)..Real.pi,
        fourier (-m) (x : AddCircle (2 * Real.pi)) • g (x : AddCircle (2 * Real.pi))) =
        ∫ x in (-Real.pi)..Real.pi, h_int x :=
      intervalIntegral.integral_congr fun x _ ↦ by dsimp [h_int, g]; rw [AddCircle.liftPeriodic_coe]
    have hint_neg : Continuous fun θ : ℝ ↦ h_int (-θ) := hint_cont.comp continuous_neg
    have hneg : ∫ x in (-Real.pi)..(0 : ℝ), h_int x = ∫ θ in (0 : ℝ)..Real.pi, h_int (-θ) := by
      simpa only [neg_zero] using
        (intervalIntegral.integral_comp_neg (a := 0) (b := Real.pi) h_int).symm
    have hpair : ∀ θ : ℝ, h_int (-θ) + h_int θ =
        ((2 * (f (Real.cos θ) * Real.cos ((m.natAbs : ℝ) * θ)) : ℝ) : ℂ) := fun θ ↦ by
      have hf_neg : fourier (-m) ((-θ : ℝ) : AddCircle (2 * Real.pi)) =
          fourier m (θ : AddCircle (2 * Real.pi)) := by
        rw [fourier_coe_apply, fourier_coe_apply]; congr 2; push_cast; ring
      simp only [h_int, G, Real.cos_neg, smul_eq_mul, ← add_mul, hf_neg, fourier_pair_eq_two_cos]
      push_cast; ring
    rw [h1, ← intervalIntegral.integral_add_adjacent_intervals
        (hint_cont.intervalIntegrable (-Real.pi) 0) (hint_cont.intervalIntegrable 0 Real.pi), hneg,
      ← intervalIntegral.integral_add (hint_neg.intervalIntegrable 0 Real.pi)
        (hint_cont.intervalIntegrable 0 Real.pi)]
    simp_rw [hpair, intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
      chebyshevCosCoeff_def, Complex.real_smul]
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  have hsum_fc : Summable (fourierCoeff g) := by
    refine Summable.of_norm (Summable.of_nat_of_neg_add_one ?_ ?_)
    · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (hsum.div_const 2)
      rw [hfc (k : ℤ), Int.natAbs_natCast, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_two]
    · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        (((summable_nat_add_iff 1).mpr hsum).div_const 2)
      rw [hfc (-((k : ℤ) + 1)), show (-((k : ℤ) + 1)).natAbs = k + 1 by omega,
        Complex.norm_real, Real.norm_eq_abs, abs_div, abs_two]
  let f_cont := restrictIcc f hf
  let a : ℕ → ℝ := fun k ↦ if k = 0 then chebyshevCosCoeff f 0 / 2 else chebyshevCosCoeff f k
  have ha_sum : Summable (fun k : ℕ ↦ a k • (T ℝ k).toContinuousMapOn (Set.Icc (-1) 1)) := by
    refine Summable.of_norm_bounded hsum fun k ↦ ?_; rw [norm_smul, Real.norm_eq_abs]
    refine (mul_le_of_le_one_right (abs_nonneg _) (norm_T_toContinuousMapOn_Icc_le_one' k)).trans ?_
    dsimp only [a]; split_ifs with hk
    · subst hk; rw [abs_div, abs_two]; linarith [abs_nonneg (chebyshevCosCoeff f 0)]
    · exact le_rfl
  have hf_series :
      HasSum (fun k : ℕ ↦ a k • (T ℝ k).toContinuousMapOn (Set.Icc (-1) 1)) f_cont := by
    have htsum_eq : (∑' k : ℕ, a k • (T ℝ k).toContinuousMapOn (Set.Icc (-1) 1)) = f_cont := by
      ext x; have heval := (ha_sum.hasSum.map (ContinuousMap.evalCLM ℝ x)
        (ContinuousMap.evalCLM ℝ x).continuous).tsum_eq
      rw [ContinuousMap.evalCLM_apply] at heval; rw [← heval]; set θ : ℝ := Real.arccos x.1
      have hcosθ : Real.cos θ = x.1 := Real.cos_arccos x.2.1 x.2.2
      have hpt := (has_pointwise_sum_fourier_series_of_summable hsum_fc
        (θ : AddCircle (2 * Real.pi))).nat_add_neg.sub
        (hasSum_ite_eq (0 : ℕ) (fourierCoeff g 0 • fourier 0 (θ : AddCircle (2 * Real.pi))))
      rw [add_sub_cancel_right, show g (θ : AddCircle (2 * Real.pi)) = G θ from
        AddCircle.liftPeriodic_coe G hG_per hG_cont θ] at hpt
      have hre := hpt.map Complex.reCLM Complex.reCLM.continuous
      simp only [G, hcosθ, Complex.reCLM_apply, Complex.ofReal_re] at hre
      refine Eq.trans ?_ hre.tsum_eq; congr 1 with k
      simp only [Function.comp_def, ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply,
        smul_eq_mul, Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply,
        Complex.reCLM_apply, ← hcosθ, T_real_cos, Int.cast_natCast]
      rcases eq_or_ne k 0 with rfl | hk0
      · simp [a, hfc 0]; ring
      · simp only [a, hk0, ↓reduceIte, sub_zero, hfc (k : ℤ), hfc (-(k : ℤ)),
          Int.natAbs_natCast, Int.natAbs_neg, ← mul_add, fourier_pair_eq_two_cos (k : ℤ) θ]
        rw [show ((chebyshevCosCoeff f k / 2 : ℝ) : ℂ) * (2 * ↑(Real.cos (↑k * θ))) =
          ((chebyshevCosCoeff f k * Real.cos (↑k * θ) : ℝ) : ℂ) by push_cast; ring,
          Complex.ofReal_re]
    exact htsum_eq ▸ ha_sum.hasSum
  let Op := ContinuousLinearMap.id ℝ C(Set.Icc (-1 : ℝ) 1, ℝ) - chebyshevZeroProjector d
  have hvanish : ∑ k ∈ Finset.range (d + 1),
      Op (a k • (T ℝ k).toContinuousMapOn (Set.Icc (-1) 1)) = 0 := by
    rw [← map_sum]; set P_part : ℝ[X] := ∑ k ∈ Finset.range (d + 1), a k • T ℝ k
    have hP_deg : P_part ∈ Polynomial.degreeLE ℝ d :=
      Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _ (by
        rw [Polynomial.mem_degreeLE, degree_T, Int.natAbs_natCast]
        exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    rw [show (∑ k ∈ Finset.range (d + 1), a k • (T ℝ k).toContinuousMapOn (Set.Icc (-1) 1)) =
      P_part.toContinuousMapOn (Set.Icc (-1) 1) by
        ext x; simp [P_part, Polynomial.toContinuousMapOn, Polynomial.eval_finsetSum]]
    simp [Op, chebyshevZeroProjector_toContinuousMapOn d hP_deg]
  have htail : HasSum (fun k : ℕ ↦
      Op (a (k + (d + 1)) • (T ℝ (k + (d + 1) : ℕ)).toContinuousMapOn (Set.Icc (-1) 1)))
      (f_cont - chebyshevZeroProjector d f_cont) := by
    have ht := (hasSum_nat_add_iff' (d + 1)).mpr (hf_series.map Op Op.continuous)
    simp only [Function.comp_def] at ht; rw [hvanish, sub_zero] at ht
    simpa only [Op, sub_apply, ContinuousLinearMap.id_apply] using ht
  refine htail.norm_le_of_bounded
    ((((summable_nat_add_iff (d + 1)).mpr hsum).hasSum).mul_left 2) fun k ↦ ?_
  have hak : a (k + (d + 1)) = chebyshevCosCoeff f (k + (d + 1)) :=
    ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
  simp only [Op, map_smul, sub_apply, ContinuousLinearMap.id_apply, hak, norm_smul,
    Real.norm_eq_abs]
  have hdiff : ‖(T ℝ (k + (d + 1) : ℕ)).toContinuousMapOn (Set.Icc (-1) 1) -
      chebyshevZeroProjector d ((T ℝ (k + (d + 1) : ℕ)).toContinuousMapOn (Set.Icc (-1) 1))‖ ≤ 2 :=
    (norm_sub_le _ _).trans ((add_le_add (norm_T_toContinuousMapOn_Icc_le_one' _)
      (norm_chebyshevZeroProjector_T_le_one d _)).trans_eq (by norm_num))
  nlinarith [abs_nonneg (chebyshevCosCoeff f (k + (d + 1)))]

/-! ### 3. Algebraic convergence under absolute continuity and bounded variation -/

/-- **Chebyshev cosine derivative recurrence for absolutely continuous functions**: if $u$ is
absolutely continuous on $[-1, 1]$ with a.e. derivative $u'$ on $(-1, 1]$ and $u' \circ \cos$ is
interval-integrable on $[0, \pi]$, then $c_k(u) = (c_{k-1}(u') - c_{k+1}(u')) / (2k)$ for
$k \ge 1$. -/
theorem chebyshevCosCoeff_eq_sub_of_absolutelyContinuousOnInterval {u u' : ℝ → ℝ}
    (hu : AbsolutelyContinuousOnInterval u (-1) 1)
    (hderiv : ∀ᵐ x ∂volume, x ∈ Set.uIoc (-1) 1 → HasDerivAt u (u' x) x)
    (hint : IntervalIntegrable (fun θ ↦ u' (Real.cos θ)) volume 0 Real.pi) {k : ℕ} (hk : 1 ≤ k) :
    chebyshevCosCoeff u k =
      (chebyshevCosCoeff u' (k - 1) - chebyshevCosCoeff u' (k + 1)) / (2 * (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hφ := hint.mul_continuousOn Real.continuous_sin.neg.continuousOn
  set F : ℝ → ℝ := fun θ ↦ u 1 + ∫ φ in (0 : ℝ)..θ, u' (Real.cos φ) * (-Real.sin φ)
  have hF_eq : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, u (Real.cos θ) = F θ := fun θ hθ ↦ by
    have hsub_cc : Set.uIcc 1 (Real.cos θ) ⊆ Set.uIcc (-1) 1 := by
      rw [Set.uIcc_of_ge (Real.cos_le_one θ), Set.uIcc_of_le (by norm_num)]
      exact Set.Icc_subset_Icc (Real.neg_one_le_cos θ) le_rfl
    have hsub_oc : Set.uIoc 1 (Real.cos θ) ⊆ Set.uIoc (-1) 1 := by
      rw [Set.uIoc_of_ge (Real.cos_le_one θ), Set.uIoc_of_le (by norm_num)]
      exact Set.Ioc_subset_Ioc (Real.neg_one_le_cos θ) le_rfl
    have hftc : ∫ x in (1 : ℝ)..Real.cos θ, u' x = u (Real.cos θ) - u 1 :=
      (hu.mono hsub_cc).integral_eq_sub_of_ae_hasDerivAt
        (by filter_upwards [hderiv] with x hx hxmem using hx (hsub_oc hxmem))
    have hchg := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos (a := 0) (b := θ)
      (g := u') Real.continuous_cos.continuousOn (fun x _ ↦ Real.hasDerivAt_cos x) fun x hx ↦ by
        rw [min_eq_left hθ.1, max_eq_right hθ.1] at hx
        exact neg_nonpos.mpr (Real.sin_pos_of_pos_of_lt_pi hx.1 (hx.2.trans_le hθ.2)).le
    rw [Real.cos_zero, hftc] at hchg; dsimp only [F, Function.comp_def] at hchg ⊢; linarith
  have hF_ac : AbsolutelyContinuousOnInterval F 0 Real.pi :=
    (LipschitzWith.const (u 1)).lipschitzOnWith.absolutelyContinuousOnInterval.add
      (hφ.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  have hF_deriv : ∀ᵐ θ ∂volume, θ ∈ Set.uIoc 0 Real.pi →
      HasDerivAt F (u' (Real.cos θ) * (-Real.sin θ)) θ := by
    filter_upwards [hφ.ae_hasDerivAt_integral] with θ hθ hmem
    exact (hθ (uIoc_subset_uIcc hmem) 0 left_mem_uIcc).const_add (u 1)
  set G : ℝ → ℝ := fun θ ↦ Real.sin ((k : ℝ) * θ) / (k : ℝ)
  have hG_ac : AbsolutelyContinuousOnInterval G 0 Real.pi :=
    (by fun_prop : ContDiff ℝ 1 G).contDiffOn.absolutelyContinuousOnInterval
  have hG_deriv : ∀ᵐ θ ∂volume, θ ∈ Set.uIoc 0 Real.pi → HasDerivAt G (Real.cos ((k : ℝ) * θ)) θ :=
    Eventually.of_forall fun θ _ ↦ (((Real.hasDerivAt_sin ((k : ℝ) * θ)).comp θ
      (by simpa using (hasDerivAt_id θ).const_mul (k : ℝ))).div_const (k : ℝ)).congr_deriv
        (by field_simp [hk_pos.ne'])
  have hibp := hF_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hG_ac hF_deriv hG_deriv
  rw [show F Real.pi * G Real.pi - F 0 * G 0 = 0 by simp [G, Real.sin_nat_mul_pi], zero_sub] at hibp
  have hcongr : (∫ θ in (0 : ℝ)..Real.pi, u (Real.cos θ) * Real.cos ((k : ℝ) * θ)) =
      ∫ θ in (0 : ℝ)..Real.pi, F θ * Real.cos ((k : ℝ) * θ) :=
    intervalIntegral.integral_congr fun θ hθ ↦ by
      rw [Set.uIcc_of_le Real.pi_pos.le] at hθ; rw [hF_eq θ hθ]
  have htrig : ∀ θ : ℝ, -(u' (Real.cos θ) * (-Real.sin θ) * G θ) =
      (1 / (2 * (k : ℝ))) * (u' (Real.cos θ) * Real.cos (((k - 1 : ℕ) : ℝ) * θ) -
        u' (Real.cos θ) * Real.cos (((k + 1 : ℕ) : ℝ) * θ)) := fun θ ↦ by
    dsimp only [G]; rw [Nat.cast_sub hk, Nat.cast_add, Nat.cast_one]
    have hdiff_cos : Real.cos (((k : ℝ) - 1) * θ) - Real.cos (((k : ℝ) + 1) * θ) =
        2 * Real.sin ((k : ℝ) * θ) * Real.sin θ := by
      rw [show ((k : ℝ) - 1) * θ = (k : ℝ) * θ - θ by ring,
        show ((k : ℝ) + 1) * θ = (k : ℝ) * θ + θ by ring, Real.cos_sub, Real.cos_add]; ring
    rw [show -(u' (Real.cos θ) * (-Real.sin θ) * (Real.sin ((k : ℝ) * θ) / (k : ℝ))) =
        (1 / (2 * (k : ℝ))) * (u' (Real.cos θ) * (2 * Real.sin ((k : ℝ) * θ) * Real.sin θ)) by
        field_simp [hk_pos.ne'], ← hdiff_cos]; ring
  have hc_int (m : ℕ) : IntervalIntegrable
      (fun θ ↦ u' (Real.cos θ) * Real.cos ((m : ℝ) * θ)) volume 0 Real.pi :=
    hint.mul_continuousOn
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn
  rw [chebyshevCosCoeff_def, hcongr, hibp, ← intervalIntegral.integral_neg]; simp_rw [htrig]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (hc_int _) (hc_int _),
    chebyshevCosCoeff_def, chebyshevCosCoeff_def]; field_simp [Real.pi_ne_zero, hk_pos.ne']

/-- Initial function $f = g_0$ of a nonempty absolutely continuous chain is continuous on
$[-1, 1]$. -/
theorem continuousOn_of_absolutelyContinuous_chain {ν : ℕ} (hν : 1 ≤ ν) {f : ℝ → ℝ}
    {g : Fin (ν + 1) → ℝ → ℝ} (hg0 : g 0 = f)
    (hac : ∀ j : Fin ν, AbsolutelyContinuousOnInterval (g j.castSucc) (-1) 1) :
    ContinuousOn f (Set.Icc (-1) 1) := by
  have hc := (hac ⟨0, hν⟩).continuousOn
  rwa [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    show (⟨0, hν⟩ : Fin ν).castSucc = 0 from rfl, hg0] at hc

private noncomputable def fallingProd' (k r : ℕ) : ℝ := ∏ i ∈ Finset.range r, ((k - i : ℕ) : ℝ)
private lemma fallingProd'_pos {k r : ℕ} (h : r ≤ k) : 0 < fallingProd' k r :=
  Finset.prod_pos fun i hi ↦ Nat.cast_pos.mpr (by have := Finset.mem_range.mp hi; omega)
private lemma fallingProd'_succ_left (k r : ℕ) :
    fallingProd' k (r + 1) = (k : ℝ) * fallingProd' (k - 1) r := by
  dsimp only [fallingProd']; rw [Finset.prod_range_succ', Nat.sub_zero, mul_comm]
  exact congr_arg _ (Finset.prod_congr rfl fun i _ ↦ by congr 1; omega)
private lemma fallingProd'_mono_left {a b : ℕ} (hab : a ≤ b) (r : ℕ) :
    fallingProd' a r ≤ fallingProd' b r := by
  induction r with
  | zero => simp [fallingProd']
  | succ r ihr =>
    simp only [fallingProd', Finset.prod_range_succ]
    exact mul_le_mul ihr (Nat.cast_le.mpr (by omega)) (Nat.cast_nonneg _)
      (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
private lemma pow_sub_le_fallingProd' {d ν : ℕ} : ((d - ν : ℕ) : ℝ) ^ ν ≤ fallingProd' d ν := by
  suffices ∀ r ≤ ν, ((d - ν : ℕ) : ℝ) ^ r ≤ fallingProd' d r from this ν le_rfl
  intro r hr; induction r with
  | zero => simp [fallingProd']
  | succ r ihr =>
    rw [pow_succ, show fallingProd' d (r + 1) = fallingProd' d r * ((d - r : ℕ) : ℝ) by
      simp [fallingProd', Finset.prod_range_succ]]
    exact mul_le_mul (ihr (Nat.le_of_succ_le hr)) (Nat.cast_le.mpr (by omega))
      (Nat.cast_nonneg _) (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)

/-- **Exact telescoping Chebyshev cosine tail bound** ($\nu \ge 1$, $d > \nu$, $V \ge 0$):
$\sum_{j=0}^\infty |c_{j + d + 1}(f)| \le \frac{2 V}{\pi \nu (d - \nu)^\nu}$. -/
theorem tsum_abs_chebyshevCosCoeff_le_of_absolutelyContinuous {ν d : ℕ} (hν : 1 ≤ ν) (hd : ν < d)
    {f : ℝ → ℝ} {V : ℝ} (hV : 0 ≤ V) {g : Fin (ν + 1) → ℝ → ℝ} (hg0 : g 0 = f)
    (hac : ∀ j : Fin ν, AbsolutelyContinuousOnInterval (g j.castSucc) (-1) 1)
    (hderiv : ∀ j : Fin ν,
      ∀ᵐ x ∂volume, x ∈ Set.uIoc (-1) 1 → HasDerivAt (g j.castSucc) (g j.succ x) x)
    (hvar : eVariationOn (g (Fin.last ν)) (Set.Icc (-1) 1) ≤ ENNReal.ofReal V) :
    Summable (fun k : ℕ ↦ |chebyshevCosCoeff f k|) ∧
      ∑' j : ℕ, |chebyshevCosCoeff f (j + (d + 1))| ≤
        2 * V / (Real.pi * (ν : ℝ) * ((d - ν : ℕ) : ℝ) ^ ν) := by
  have hν_pos : (0 : ℝ) < ν := Nat.cast_pos.mpr hν
  set gm : ℝ → ℝ := fun θ ↦ g (Fin.last ν) (Real.cos θ)
  have hgm_var : eVariationOn gm (Set.Icc 0 Real.pi) ≤ ENNReal.ofReal V :=
    (eVariationOn.comp_le_of_antitoneOn (g (Fin.last ν)) (s := Set.Icc (-1) 1)
      (t := Set.Icc 0 Real.pi) Real.cos Real.strictAntiOn_cos.antitoneOn
      (fun θ _ ↦ ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩)).trans hvar
  have hgm_bv : BoundedVariationOn gm (Set.Icc 0 Real.pi) :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hgm_var
  have hgm_toReal : (eVariationOn gm (Set.Icc 0 Real.pi)).toReal ≤ V :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hgm_var).trans_eq (ENNReal.toReal_ofReal hV)
  have hcoeff_bd : ∀ (r : ℕ) (hr : r ≤ ν) (k : ℕ), r < k →
      |chebyshevCosCoeff (g ⟨ν - r, by omega⟩) k| ≤
        2 * V / (Real.pi * fallingProd' k (r + 1)) := by
    intro r; induction r with
    | zero =>
      intro _ k hk; rw [show (⟨ν - 0, by omega⟩ : Fin (ν + 1)) = Fin.last ν by ext; simp,
        chebyshevCosCoeff_def, abs_mul, abs_of_pos (by positivity : 0 < 2 / Real.pi),
        show fallingProd' k 1 = (k : ℝ) by simp [fallingProd']]
      have hosc := abs_integral_mul_cos_le_of_boundedVariationOn (a := 0) (b := Real.pi)
        (ω := (k : ℝ)) Real.pi_pos.le (Nat.cast_pos.mpr hk) hgm_bv
      rw [mul_zero, Real.sin_zero, Real.sin_nat_mul_pi, mul_zero, mul_zero, sub_self, abs_zero,
        zero_add, mul_zero, zero_add, one_mul] at hosc
      exact (mul_le_mul_of_nonneg_left hosc (by positivity)).trans
        ((by gcongr : _ ≤ (2 / Real.pi) * (V / (k : ℝ))).trans_eq (by ring))
    | succ r ihr =>
      intro hrν k hk; have hk1 : 1 ≤ k := by omega
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1; let j : Fin ν := ⟨ν - (r + 1), by omega⟩
      have hj_succ : j.succ = ⟨ν - r, by omega⟩ := by ext; simp [j]; omega
      have hstep_int : IntervalIntegrable (fun θ ↦ g j.succ (Real.cos θ)) volume 0 Real.pi := by
        rcases Nat.eq_zero_or_pos r with rfl | hr_pos
        · rw [show j.succ = Fin.last ν by rw [hj_succ]; ext; simp]
          exact hgm_bv.intervalIntegrable (by rw [Set.uIcc_of_le Real.pi_pos.le])
        · let j' : Fin ν := ⟨ν - r, by omega⟩; have hc := (hac j').continuousOn
          rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1),
            show j'.castSucc = j.succ by rw [hj_succ]; rfl] at hc
          exact (hc.comp_continuous Real.continuous_cos
            fun θ ↦ ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩).intervalIntegrable _ _
      rw [show (⟨ν - (r + 1), by omega⟩ : Fin (ν + 1)) = j.castSucc from rfl,
        chebyshevCosCoeff_eq_sub_of_absolutelyContinuousOnInterval (hac j) (hderiv j) hstep_int hk1,
        hj_succ, abs_div, abs_of_pos (by positivity : 0 < 2 * (k : ℝ))]
      have hfp_lo : 0 < fallingProd' (k - 1) (r + 1) := fallingProd'_pos (by omega)
      have hfp_mono := fallingProd'_mono_left (a := k - 1) (b := k + 1) (by omega) (r + 1)
      have hb2' := (ihr (Nat.le_of_succ_le hrν) (k + 1) (by omega)).trans
        (by gcongr : _ ≤ 2 * V / (Real.pi * fallingProd' (k - 1) (r + 1)))
      exact (div_le_div_of_nonneg_right ((abs_sub _ _).trans
        (add_le_add (ihr (Nat.le_of_succ_le hrν) (k - 1) (by omega)) hb2'))
        (by positivity)).trans_eq (by
          rw [fallingProd'_succ_left k (r + 1)]
          field_simp [Real.pi_ne_zero, hk_pos.ne', hfp_lo.ne']; ring)
  have hf_bd : ∀ k : ℕ, ν < k →
      |chebyshevCosCoeff f k| ≤ 2 * V / (Real.pi * fallingProd' k (ν + 1)) := fun k hk ↦ by
    simpa only [show (⟨ν - ν, by omega⟩ : Fin (ν + 1)) = 0 by ext; simp, hg0] using
      hcoeff_bd ν le_rfl k hk
  have htele_term : ∀ k : ℕ, ν < k → 2 * V / (Real.pi * fallingProd' k (ν + 1)) =
      (2 * V / (Real.pi * (ν : ℝ))) * (1 / fallingProd' (k - 1) ν - 1 / fallingProd' k ν) :=
    fun k hk ↦ by
      have heq1 : 1 / fallingProd' (k - 1) ν = (k : ℝ) / fallingProd' k (ν + 1) := by
        rw [fallingProd'_succ_left k ν]
        field_simp [(Nat.cast_ne_zero.mpr (by omega) : (k : ℝ) ≠ 0),
          (fallingProd'_pos (by omega) : 0 < fallingProd' (k - 1) ν).ne']
      have heq2 : 1 / fallingProd' k ν = ((k - ν : ℕ) : ℝ) / fallingProd' k (ν + 1) := by
        rw [show fallingProd' k (ν + 1) = fallingProd' k ν * ((k - ν : ℕ) : ℝ) by
          simp only [fallingProd', Finset.prod_range_succ]]
        field_simp [(Nat.cast_ne_zero.mpr (by omega) : ((k - ν : ℕ) : ℝ) ≠ 0),
          (fallingProd'_pos (by omega) : 0 < fallingProd' k ν).ne']
      rw [heq1, heq2, ← sub_div, Nat.cast_sub hk.le, sub_sub_cancel]
      field_simp [Real.pi_ne_zero, hν_pos.ne',
        (fallingProd'_pos (by omega) : 0 < fallingProd' k (ν + 1)).ne']
  have hpart_le : ∀ N : ℕ, ∑ j ∈ Finset.range N, |chebyshevCosCoeff f (j + (d + 1))| ≤
      2 * V / (Real.pi * (ν : ℝ) * fallingProd' d ν) := fun N ↦ by
    have hfp_Nd : 0 < fallingProd' (N + d) ν := fallingProd'_pos (by omega)
    refine (Finset.sum_le_sum (g := fun j ↦ (2 * V / (Real.pi * (ν : ℝ))) *
      (1 / fallingProd' (j + d) ν - 1 / fallingProd' (j + 1 + d) ν)) fun j _ ↦ ?_).trans ?_
    · refine (hf_bd (j + (d + 1)) (by omega)).trans_eq ?_
      rw [htele_term (j + (d + 1)) (by omega), show j + (d + 1) - 1 = j + d by omega,
        show j + (d + 1) = j + 1 + d by omega]
    · rw [← Finset.mul_sum, Finset.sum_range_sub' (fun j ↦ 1 / fallingProd' (j + d) ν), zero_add]
      exact (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)).trans_eq
        (by ring)
  have hpow_pos : 0 < ((d - ν : ℕ) : ℝ) ^ ν := pow_pos (Nat.cast_pos.mpr (by omega)) ν
  have hfp_ge : ((d - ν : ℕ) : ℝ) ^ ν ≤ fallingProd' d ν := pow_sub_le_fallingProd'
  exact ⟨(summable_nat_add_iff (d + 1)).mp (summable_of_sum_range_le (fun _ ↦ abs_nonneg _)
    hpart_le), (Real.tsum_le_of_sum_range_le (fun _ ↦ abs_nonneg _) hpart_le).trans (by gcongr)⟩

/-- **Algebraic convergence rate for first-kind Chebyshev--Gauss interpolation** ($\nu \ge 1$,
$d > \nu$): $\|f - L_d^{\mathrm{Cheb}} f\|_\infty \le 4 V / (\pi \nu (d - \nu)^\nu)$. -/
theorem norm_sub_chebyshevZeroProjector_le_of_absolutelyContinuous {ν d : ℕ} (hν : 1 ≤ ν)
    (hd : ν < d) {f : ℝ → ℝ} {V : ℝ} (hV : 0 ≤ V) {g : Fin (ν + 1) → ℝ → ℝ} (hg0 : g 0 = f)
    (hac : ∀ j : Fin ν, AbsolutelyContinuousOnInterval (g j.castSucc) (-1) 1)
    (hderiv : ∀ j : Fin ν,
      ∀ᵐ x ∂volume, x ∈ Set.uIoc (-1) 1 → HasDerivAt (g j.castSucc) (g j.succ x) x)
    (hvar : eVariationOn (g (Fin.last ν)) (Set.Icc (-1) 1) ≤ ENNReal.ofReal V) :
    ‖restrictIcc f (continuousOn_of_absolutelyContinuous_chain hν hg0 hac) -
      chebyshevZeroProjector d
        (restrictIcc f (continuousOn_of_absolutelyContinuous_chain hν hg0 hac))‖ ≤
      4 * V / (Real.pi * (ν : ℝ) * ((d - ν : ℕ) : ℝ) ^ ν) := by
  obtain ⟨hsum, htail⟩ :=
    tsum_abs_chebyshevCosCoeff_le_of_absolutelyContinuous hν hd hV hg0 hac hderiv hvar
  exact ((norm_sub_chebyshevZeroProjector_le_tsum_chebyshevCosCoeff
    (continuousOn_of_absolutelyContinuous_chain hν hg0 hac) hsum d).trans
    (mul_le_mul_of_nonneg_left htail two_pos.le)).trans_eq (by ring)

/-- Pointwise uniform convergence rate on $[-1, 1]$ for `chebyshevGaussDCTInterpolant`. -/
theorem abs_sub_chebyshevGaussDCTInterpolant_le_of_absolutelyContinuous {ν d : ℕ} (hν : 1 ≤ ν)
    (hd : ν < d) {f : ℝ → ℝ} {V : ℝ} (hV : 0 ≤ V) {g : Fin (ν + 1) → ℝ → ℝ} (hg0 : g 0 = f)
    (hac : ∀ j : Fin ν, AbsolutelyContinuousOnInterval (g j.castSucc) (-1) 1)
    (hderiv : ∀ j : Fin ν,
      ∀ᵐ x ∂volume, x ∈ Set.uIoc (-1) 1 → HasDerivAt (g j.castSucc) (g j.succ x) x)
    (hvar : eVariationOn (g (Fin.last ν)) (Set.Icc (-1) 1) ≤ ENNReal.ofReal V) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) : |f x - chebyshevGaussDCTInterpolant d f x| ≤
      4 * V / (Real.pi * (ν : ℝ) * ((d - ν : ℕ) : ℝ) ^ ν) := by
  have hf_cont := continuousOn_of_absolutelyContinuous_chain hν hg0 hac
  rw [chebyshevGaussDCTInterpolant_eq_chebyshevZeroProjector d f hf_cont ⟨x, hx⟩]
  exact (ContinuousMap.norm_coe_le_norm
    (restrictIcc f hf_cont - chebyshevZeroProjector d (restrictIcc f hf_cont)) ⟨x, hx⟩).trans
    (norm_sub_chebyshevZeroProjector_le_of_absolutelyContinuous hν hd hV hg0 hac hderiv hvar)

/-- **Algebraic convergence rate for Chebyshev--Lobatto interpolation** ($\nu \ge 1$, $d > \nu$):
$\|f - L_d^{\mathrm{CC}} f\|_\infty \le 4 V / (\pi \nu (d - \nu)^\nu)$. -/
theorem norm_sub_clenshawCurtisProjector_le_of_absolutelyContinuous {ν d : ℕ} (hν : 1 ≤ ν)
    (hd : ν < d) {f : ℝ → ℝ} {V : ℝ} (hV : 0 ≤ V) {g : Fin (ν + 1) → ℝ → ℝ} (hg0 : g 0 = f)
    (hac : ∀ j : Fin ν, AbsolutelyContinuousOnInterval (g j.castSucc) (-1) 1)
    (hderiv : ∀ j : Fin ν,
      ∀ᵐ x ∂volume, x ∈ Set.uIoc (-1) 1 → HasDerivAt (g j.castSucc) (g j.succ x) x)
    (hvar : eVariationOn (g (Fin.last ν)) (Set.Icc (-1) 1) ≤ ENNReal.ofReal V) :
    ‖restrictIcc f (continuousOn_of_absolutelyContinuous_chain hν hg0 hac) -
      clenshawCurtisProjector d
        (restrictIcc f (continuousOn_of_absolutelyContinuous_chain hν hg0 hac))‖ ≤
      4 * V / (Real.pi * (ν : ℝ) * ((d - ν : ℕ) : ℝ) ^ ν) := by
  obtain ⟨hsum, htail⟩ :=
    tsum_abs_chebyshevCosCoeff_le_of_absolutelyContinuous hν hd hV hg0 hac hderiv hvar
  exact ((norm_sub_clenshawCurtisProjector_le_tsum_chebyshevCosCoeff
    (continuousOn_of_absolutelyContinuous_chain hν hg0 hac) hsum (by omega)).trans
    (mul_le_mul_of_nonneg_left htail two_pos.le)).trans_eq (by ring)

/-- Mathematical sharpness check showing that $\nu \ge 1$ is strictly required in the classical
bounded-variation convergence bound (`norm_sub_chebyshevZeroProjector_le_of_absolutelyContinuous`):
`stepBench 0` has variation $V = 1$ on $[-1, 1]$ and $\pi \cdot 0 \cdot (d - 0)^0 = 0$, yet every
polynomial $P \in \mathbb{R}[X]$ satisfies $\sup_{x \in [-1, 1]} |f_S(x; 0) - P(x)| \ge 1 / 2$
(matching `main.tex` line 290). -/
theorem thm1_nu_zero_stepBench_counterexample (d : ℕ) :
    eVariationOn (stepBench 0) (Set.Icc (-1) 1) = ENNReal.ofReal 1 ∧
      Real.pi * ((0 : ℕ) : ℝ) * ((d - 0 : ℕ) : ℝ) ^ 0 = 0 ∧
      ∀ P : ℝ[X], ∃ x ∈ Set.Icc (-1 : ℝ) 1, (1 / 2 : ℝ) ≤ |stepBench 0 x - P.eval x| := by
  refine ⟨?_, by simp, fun P ↦ ?_⟩
  · have hmono : MonotoneOn (stepBench 0) (Set.Icc (-1 : ℝ) 1) := fun a _ b _ hab ↦ by
      simp only [stepBench_def, sub_zero, heavisideStep_def]; split_ifs <;> linarith
    have hvar := hmono.eVariationOn_eq
      (by norm_num : (-1 : ℝ) ∈ Set.Icc (-1) 1) (by norm_num : (1 : ℝ) ∈ Set.Icc (-1) 1)
    rw [Set.inter_self] at hvar; exact hvar.trans (by simp [stepBench_def])
  · rcases le_or_gt (P.eval 0) (1 / 2) with hP0 | hP0
    · refine ⟨0, by norm_num, ?_⟩; rw [show stepBench 0 0 = 1 by simp [stepBench_def]]
      exact (by linarith : (1 / 2 : ℝ) ≤ 1 - P.eval 0).trans (le_abs_self _)
    · obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp
        (P.continuous.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hP0))
      set δ : ℝ := min (ε / 2) 1; have hδ_pos : 0 < δ := lt_min (half_pos hε) zero_lt_one
      have hPδ : (1 / 2 : ℝ) < P.eval (-δ) := hball (by
        rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hδ_pos]
        exact (min_le_left _ _).trans_lt (half_lt_self hε))
      refine ⟨-δ, ⟨by linarith [min_le_right (ε / 2) 1], by linarith⟩, ?_⟩
      rw [stepBench_def, sub_zero, heavisideStep_of_neg (neg_lt_zero.mpr hδ_pos), zero_sub, abs_neg]
      exact hPδ.le.trans (le_abs_self _)

/-! ### 4. Exponential convergence on open Bernstein ellipses -/

/-- **Exponential convergence on open Bernstein ellipses for Chebyshev--Gauss interpolation**
($d \ge 0$): $\|f - L_d^{\mathrm{Cheb}} f\|_\infty \le 4 M \rho^{-d} / (\rho - 1)$. -/
theorem norm_sub_chebyshevZeroProjector_le_bernsteinEllipse {ρ M : ℝ} (hρ : 1 < ρ)
    (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F (Complex.bernsteinEllipse ρ))
    (hF_ext : ∀ x : Set.Icc (-1 : ℝ) 1, F (x.1 : ℂ) = (f x : ℂ))
    (hF_bound : ∀ w ∈ Complex.bernsteinEllipse ρ, ‖F w‖ ≤ M) (d : ℕ) :
    ‖f - chebyshevZeroProjector d f‖ ≤ 4 * M * ρ ^ (-(d : ℤ)) / (ρ - 1) :=
  norm_sub_chebyshevZeroProjector_le hρ f hF_diff hF_ext hF_bound d

/-- Pointwise Bernstein-ellipse rate on $[-1, 1]$ for `chebyshevGaussDCTInterpolant` ($d \ge 0$). -/
theorem abs_sub_chebyshevGaussDCTInterpolant_le_bernsteinEllipse {ρ M : ℝ} (hρ : 1 < ρ)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-1) 1)) {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F (Complex.bernsteinEllipse ρ))
    (hF_ext : ∀ x : Set.Icc (-1 : ℝ) 1, F (x.1 : ℂ) = (f x.1 : ℂ))
    (hF_bound : ∀ w ∈ Complex.bernsteinEllipse ρ, ‖F w‖ ≤ M) (d : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |f x - chebyshevGaussDCTInterpolant d f x| ≤ 4 * M * ρ ^ (-(d : ℤ)) / (ρ - 1) := by
  rw [chebyshevGaussDCTInterpolant_eq_chebyshevZeroProjector d f hf ⟨x, hx⟩]
  exact (ContinuousMap.norm_coe_le_norm
    (restrictIcc f hf - chebyshevZeroProjector d (restrictIcc f hf)) ⟨x, hx⟩).trans
    (norm_sub_chebyshevZeroProjector_le_bernsteinEllipse hρ (restrictIcc f hf) hF_diff hF_ext
      hF_bound d)

/-- **Exponential convergence on open Bernstein ellipses for Chebyshev--Lobatto interpolation**
($d \ge 1$): $\|f - L_d^{\mathrm{CC}} f\|_\infty \le 4 M \rho^{-d} / (\rho - 1)$. -/
theorem norm_sub_clenshawCurtisProjector_le_bernsteinEllipse {ρ M : ℝ} (hρ : 1 < ρ)
    (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F (Complex.bernsteinEllipse ρ))
    (hF_ext : ∀ x : Set.Icc (-1 : ℝ) 1, F (x.1 : ℂ) = (f x : ℂ))
    (hF_bound : ∀ w ∈ Complex.bernsteinEllipse ρ, ‖F w‖ ≤ M) {d : ℕ} (hd : 1 ≤ d) :
    ‖f - clenshawCurtisProjector d f‖ ≤ 4 * M * ρ ^ (-(d : ℤ)) / (ρ - 1) :=
  norm_sub_clenshawCurtisProjector_le hρ f hF_diff hF_ext hF_bound hd

/-! ### 5. Section IV benchmark convergence instantiations -/

/-- Restriction of `absBench x_c` to $C([-1, 1], \mathbb{R})$. -/
def absBenchCont (x_c : ℝ) : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
  ⟨fun x ↦ absBench x_c x.1, by simp_rw [absBench_apply]; fun_prop⟩
@[simp, grind =] theorem absBenchCont_apply (x_c : ℝ) (x : Set.Icc (-1 : ℝ) 1) :
    absBenchCont x_c x = absBench x_c x.1 := by rfl

/-- Restriction of `gaussianBench σ` to $C([-1, 1], \mathbb{R})$. -/
noncomputable def gaussianBenchCont (σ : ℝ) : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
  ⟨fun x ↦ gaussianBench σ x.1, by simp_rw [gaussianBench_def]; fun_prop⟩
@[simp, grind =] theorem gaussianBenchCont_apply (σ : ℝ) (x : Set.Icc (-1 : ℝ) 1) :
    gaussianBenchCont σ x = gaussianBench σ x.1 := by rfl

/-- Restriction of `oscillatoryBench ε` ($\varepsilon > 0$) to $C([-1, 1], \mathbb{R})$. -/
noncomputable def oscillatoryBenchCont (ε : ℝ) (hε : 0 < ε) : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
  ⟨fun x ↦ oscillatoryBench ε x.1, by
    simp_rw [oscillatoryBench_def]
    exact Real.continuous_cos.comp (continuous_const.div (by fun_prop) fun x ↦ by positivity)⟩
@[simp, grind =] theorem oscillatoryBenchCont_apply (ε : ℝ) (hε : 0 < ε) (x : Set.Icc (-1 : ℝ) 1) :
    oscillatoryBenchCont ε hε x = oscillatoryBench ε x.1 := by rfl

private noncomputable def absBenchChain (x_c : ℝ) (k : Fin 2) : ℝ → ℝ :=
  if k.1 = 0 then absBench x_c else fun x ↦ if x < x_c then -1 else 1
private lemma absBenchChain_props {x_c : ℝ} (hx_c : x_c ∈ Set.Ioo (-1 : ℝ) 1) :
    absBenchChain x_c 0 = absBench x_c ∧
      (∀ j : Fin 1, AbsolutelyContinuousOnInterval (absBenchChain x_c j.castSucc) (-1) 1) ∧
      (∀ j : Fin 1, ∀ᵐ x ∂volume, x ∈ Set.uIoc (-1) 1 →
        HasDerivAt (absBenchChain x_c j.castSucc) (absBenchChain x_c j.succ x) x) ∧
      eVariationOn (absBenchChain x_c (Fin.last 1)) (Set.Icc (-1) 1) ≤ ENNReal.ofReal 2 := by
  refine ⟨rfl, fun j ↦ ?_, fun j ↦ ?_, ?_⟩
  · rw [Fin.eq_zero j]
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ ?_
      ).lipschitzOnWith.absolutelyContinuousOnInterval
    simp only [absBenchChain, Fin.castSucc_zero, Fin.val_zero, ↓reduceIte,
      NNReal.coe_one, one_mul, Real.dist_eq, absBench_apply]
    exact (abs_abs_sub_abs_le_abs_sub _ _).trans_eq (congr_arg abs (by ring))
  · rw [Fin.eq_zero j]; filter_upwards [compl_mem_ae_iff.mpr (measure_singleton x_c)] with x hx _
    have hne : x ≠ x_c := hx; change HasDerivAt (absBench x_c) (if x < x_c then -1 else 1) x
    split_ifs with hlt
    · refine (((hasDerivAt_const x x_c).sub (hasDerivAt_id x)).congr_deriv
        (by ring : (0 : ℝ) - 1 = -1)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Iio.mem_nhds hlt] with y hy
      rw [absBench_apply, abs_of_neg (sub_neg.mpr hy)]; dsimp; ring
    · have hgt : x_c < x := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
      refine ((hasDerivAt_id x).sub_const x_c).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioi.mem_nhds hgt] with y hy
      rw [absBench_apply, abs_of_pos (sub_pos.mpr hy)]; rfl
  · have hmono : MonotoneOn (absBenchChain x_c (Fin.last 1)) (Set.Icc (-1 : ℝ) 1) :=
      fun a _ b _ hab ↦ by
        change (if a < x_c then (-1 : ℝ) else 1) ≤ if b < x_c then -1 else 1; split_ifs <;> linarith
    have hvar := hmono.eVariationOn_eq
      (by norm_num : (-1 : ℝ) ∈ Set.Icc (-1) 1) (by norm_num : (1 : ℝ) ∈ Set.Icc (-1) 1)
    rw [Set.inter_self] at hvar; refine hvar.le.trans_eq ?_
    change ENNReal.ofReal ((if (1 : ℝ) < x_c then -1 else 1) -
      (if (-1 : ℝ) < x_c then -1 else 1)) = ENNReal.ofReal 2
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx_c.2.le),
      ite_eq_left_iff.mpr fun h ↦ absurd hx_c.1 h]; norm_num

private lemma norm_sub_proj_congr (L : C(Set.Icc (-1 : ℝ) 1, ℝ) →L[ℝ] C(Set.Icc (-1 : ℝ) 1, ℝ))
    (u v : C(Set.Icc (-1 : ℝ) 1, ℝ)) (huv : ∀ x, u x = v x) : ‖u - L u‖ = ‖v - L v‖ :=
  congr_arg (fun w ↦ ‖w - L w‖) (ContinuousMap.ext huv)

/-- Explicit $\mathcal{O}((d - 1)^{-1})$ algebraic convergence rate on $[-1, 1]$ for first-kind
Chebyshev--Gauss interpolation of `absBench x_c` ($x_c \in (-1, 1)$, $d > 1$). -/
theorem norm_sub_chebyshevZeroProjector_absBench_le {x_c : ℝ} (hx_c : x_c ∈ Set.Ioo (-1 : ℝ) 1)
    {d : ℕ} (hd : 1 < d) : ‖absBenchCont x_c - chebyshevZeroProjector d (absBenchCont x_c)‖ ≤
      8 / (Real.pi * ((d - 1 : ℕ) : ℝ)) := by
  obtain ⟨hg0, hac, hderiv, hvar⟩ := absBenchChain_props hx_c
  have h := norm_sub_chebyshevZeroProjector_le_of_absolutelyContinuous le_rfl hd
    (by norm_num : (0 : ℝ) ≤ 2) hg0 hac hderiv hvar
  exact (norm_sub_proj_congr (chebyshevZeroProjector d) (absBenchCont x_c) _ fun _ ↦ rfl).trans_le
    (h.trans_eq (by push_cast; ring))

/-- Explicit $\mathcal{O}((d - 1)^{-1})$ algebraic convergence rate on $[-1, 1]$ for
Chebyshev--Lobatto interpolation of `absBench x_c` ($x_c \in (-1, 1)$, $d > 1$). -/
theorem norm_sub_clenshawCurtisProjector_absBench_le {x_c : ℝ} (hx_c : x_c ∈ Set.Ioo (-1 : ℝ) 1)
    {d : ℕ} (hd : 1 < d) : ‖absBenchCont x_c - clenshawCurtisProjector d (absBenchCont x_c)‖ ≤
      8 / (Real.pi * ((d - 1 : ℕ) : ℝ)) := by
  obtain ⟨hg0, hac, hderiv, hvar⟩ := absBenchChain_props hx_c
  have h := norm_sub_clenshawCurtisProjector_le_of_absolutelyContinuous le_rfl hd
    (by norm_num : (0 : ℝ) ≤ 2) hg0 hac hderiv hvar
  exact (norm_sub_proj_congr (clenshawCurtisProjector d) (absBenchCont x_c) _ fun _ ↦ rfl).trans_le
    (h.trans_eq (by push_cast; ring))

private lemma exists_bound_bernsteinEllipse_of_differentiableOn {ρ : ℝ} (hρ : 1 < ρ)
    {U : Set ℂ} {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F U)
    (hbox : {z : ℂ | |z.re| ≤ Complex.bernsteinSemiMajor ρ ∧
      |z.im| ≤ Complex.bernsteinSemiMinor ρ} ⊆ U) :
    DifferentiableOn ℂ F (Complex.bernsteinEllipse ρ) ∧
      ∃ M ≥ 0, ∀ w ∈ Complex.bernsteinEllipse ρ, ‖F w‖ ≤ M := by
  set a : ℝ := Complex.bernsteinSemiMajor ρ; set b : ℝ := Complex.bernsteinSemiMinor ρ
  have ha : 0 < a := Complex.bernsteinSemiMajor_pos (zero_lt_one.trans hρ)
  have hb : 0 < b := Complex.bernsteinSemiMinor_pos hρ
  set B : Set ℂ := {z : ℂ | |z.re| ≤ a ∧ |z.im| ≤ b}
  have hEll_B : Complex.bernsteinEllipse ρ ⊆ B := fun w hw ↦ by
    have hmem : (w.re / a) ^ 2 + (w.im / b) ^ 2 < 1 := (Complex.mem_bernsteinEllipse_iff hρ).mp hw
    have hcoord {t c : ℝ} (hc : 0 < c) (ht : (t / c) ^ 2 ≤ 1) : |t| ≤ c := by
      have h1 : |t / c| ≤ 1 := abs_le.mpr (abs_le_of_sq_le_sq' (by simpa using ht) zero_le_one)
      rwa [abs_div, abs_of_pos hc, div_le_one hc] at h1
    exact ⟨hcoord ha (by linarith [sq_nonneg (w.im / b)]),
      hcoord hb (by linarith [sq_nonneg (w.re / a)])⟩
  have hB_closed : IsClosed B :=
    (isClosed_le (continuous_abs.comp Complex.continuous_re) continuous_const).inter
      (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const)
  have hB_comp : IsCompact B := (isCompact_closedBall (0 : ℂ) (a + b)).of_isClosed_subset hB_closed
    fun z hz ↦ (Metric.mem_closedBall.mpr ((dist_zero_right z).trans_le
      ((Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add hz.1 hz.2))))
  obtain ⟨z₀, _, hz₀⟩ := hB_comp.exists_isMaxOn ⟨0, by simp [B, ha.le, hb.le]⟩
    (hF.mono hbox).continuousOn.norm
  exact ⟨hF.mono (hEll_B.trans hbox), ‖F z₀‖, norm_nonneg _, fun w hw ↦ hz₀ (hEll_B hw)⟩

/-- Exponential Chebyshev--Gauss convergence on *every* open Bernstein ellipse $E_\rho$ ($\rho > 1$)
for `gaussianBench σ` ($\sigma \ne 0$). -/
theorem exists_norm_sub_chebyshevZeroProjector_gaussianBench_le {σ ρ : ℝ} (hσ : σ ≠ 0)
    (hρ : 1 < ρ) : ∃ M ≥ 0, ∀ d : ℕ,
      ‖gaussianBenchCont σ - chebyshevZeroProjector d (gaussianBenchCont σ)‖ ≤
        4 * M * ρ ^ (-(d : ℤ)) / (ρ - 1) := by
  let F : ℂ → ℂ := fun z ↦
    (1 / ((σ : ℂ) * (Real.sqrt (2 * Real.pi) : ℂ))) * Complex.exp (-((z / (2 * (σ : ℂ))) ^ 2))
  have h2σ : (2 * (σ : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hσ)
  have hF_diff : DifferentiableOn ℂ F Set.univ := fun z _ ↦
    (((((differentiableAt_id.fun_div (differentiableAt_const _) h2σ).fun_pow 2).fun_neg).cexp
      ).const_mul _).differentiableWithinAt
  obtain ⟨hdiff, M, hM0, hbd⟩ :=
    exists_bound_bernsteinEllipse_of_differentiableOn hρ hF_diff (Set.subset_univ _)
  have hext : ∀ x : Set.Icc (-1 : ℝ) 1, F (x.1 : ℂ) = (gaussianBenchCont σ x : ℂ) := fun x ↦ by
    simp only [F, gaussianBenchCont_apply, gaussianBench_def, Complex.ofReal_mul,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_exp, Complex.ofReal_neg,
      Complex.ofReal_pow, Complex.ofReal_ofNat]
  exact ⟨M, hM0, fun d ↦ norm_sub_chebyshevZeroProjector_le_bernsteinEllipse hρ
    (gaussianBenchCont σ) hdiff hext hbd d⟩

/-- Exponential Chebyshev--Gauss convergence on any open Bernstein ellipse $E_\rho$ ($\rho > 1$)
with $b_\rho^2 < \varepsilon$ for `oscillatoryBench ε` ($\varepsilon > 0$). -/
theorem exists_norm_sub_chebyshevZeroProjector_oscillatoryBench_le {ε ρ : ℝ} (hε : 0 < ε)
    (hρ : 1 < ρ) (hρ_minor : Complex.bernsteinSemiMinor ρ ^ 2 < ε) : ∃ M ≥ 0, ∀ d : ℕ,
      ‖oscillatoryBenchCont ε hε - chebyshevZeroProjector d (oscillatoryBenchCont ε hε)‖ ≤
        4 * M * ρ ^ (-(d : ℤ)) / (ρ - 1) := by
  let F : ℂ → ℂ := fun z ↦ Complex.cos ((z ^ 2 + (ε : ℂ))⁻¹)
  let U : Set ℂ := {z : ℂ | z.im ^ 2 < ε}
  have hden_ne : ∀ z ∈ U, z ^ 2 + (ε : ℂ) ≠ 0 := fun z hz h0 ↦ by
    have hre : (z ^ 2 + (ε : ℂ)).re = z.re ^ 2 - z.im ^ 2 + ε := by
      simp [sq, Complex.add_re, Complex.mul_re]
    rw [h0, Complex.zero_re] at hre; nlinarith [sq_nonneg z.re, show z.im ^ 2 < ε from hz]
  have hF_diff : DifferentiableOn ℂ F U := fun z hz ↦
    ((((differentiableAt_id.fun_pow 2).add_const (ε : ℂ)).inv
      (hden_ne z hz)).ccos).differentiableWithinAt
  have hbox : {z : ℂ | |z.re| ≤ Complex.bernsteinSemiMajor ρ ∧
      |z.im| ≤ Complex.bernsteinSemiMinor ρ} ⊆ U := fun z hz ↦ by
    change z.im ^ 2 < ε; rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) hz.2 2).trans_lt hρ_minor
  obtain ⟨hdiff, M, hM0, hbd⟩ := exists_bound_bernsteinEllipse_of_differentiableOn hρ hF_diff hbox
  have hext : ∀ x : Set.Icc (-1 : ℝ) 1, F (x.1 : ℂ) = (oscillatoryBenchCont ε hε x : ℂ) :=
    fun x ↦ by simp only [F, oscillatoryBenchCont_apply, oscillatoryBench_def, one_div,
      Complex.ofReal_cos, Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_pow]
  exact ⟨M, hM0, fun d ↦ norm_sub_chebyshevZeroProjector_le_bernsteinEllipse hρ
    (oscillatoryBenchCont ε hε) hdiff hext hbd d⟩

/-- For every $\varepsilon > 0$, choosing $\rho = 1 + \sqrt{\varepsilon} > 1$ satisfies
$b_\rho^2 < \varepsilon$ and guarantees exponential Chebyshev--Gauss convergence of
`oscillatoryBench ε`. -/
theorem exists_rho_oscillatoryBench_exponential_convergence {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 1, Complex.bernsteinSemiMinor ρ ^ 2 < ε ∧ ∃ M ≥ 0, ∀ d : ℕ,
      ‖oscillatoryBenchCont ε hε - chebyshevZeroProjector d (oscillatoryBenchCont ε hε)‖ ≤
        4 * M * ρ ^ (-(d : ℤ)) / (ρ - 1) := by
  set ρ : ℝ := 1 + Real.sqrt ε; have hρ : 1 < ρ := by linarith [Real.sqrt_pos.mpr hε]
  have hb_lt : Complex.bernsteinSemiMinor ρ < Real.sqrt ε := by
    rw [Complex.bernsteinSemiMinor_def]
    have hdiff : Real.sqrt ε - (ρ - ρ⁻¹) / 2 = (ρ - 1) ^ 2 / (2 * ρ) := by
      rw [show Real.sqrt ε = ρ - 1 by dsimp [ρ]; ring]
      field_simp [(zero_lt_one.trans hρ).ne']; ring
    linarith [div_pos (sq_pos_of_pos (sub_pos.mpr hρ)) (by linarith : (0 : ℝ) < 2 * ρ)]
  have hminor : Complex.bernsteinSemiMinor ρ ^ 2 < ε :=
    (pow_lt_pow_left₀ hb_lt (Complex.bernsteinSemiMinor_pos hρ).le two_ne_zero).trans_eq
      (Real.sq_sqrt hε.le)
  exact ⟨ρ, hρ, hminor, exists_norm_sub_chebyshevZeroProjector_oscillatoryBench_le hε hρ hminor⟩

end Papers.arxiv_2407_09609

end
