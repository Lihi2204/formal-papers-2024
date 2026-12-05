module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim (arXiv
   metadata: Taekyunj Kim, Dae San Kim), "Probabilistic degenerate r-Stirling numbers of the
   second and probabilistic degenerate r-Bell polynomials", arXiv:2405.13323v1,
   https://arxiv.org/abs/2405.13323. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.DegenerateStirling
public import PaperLib.Combinatorics.Enumerative.StirlingGenerating
public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Analysis.Analytic.TaylorSeries

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Analysis.Analytic.ExtractZeros

/-!
# Analytic and Probabilistic Setup for Degenerate Moment-Generating Functions

This module establishes the real-analytic and measure-theoretic foundations for probabilistic
degenerate $r$-Stirling numbers and $r$-Bell polynomials:

- The degenerate exponential exponent $\mathrm{degExpExponent}(\lambda, t)$, which equals
  $\frac{1}{\lambda} \log(1 + \lambda t)$ for $\lambda \neq 0$ and $t$ for $\lambda = 0$,
  so that $e_\lambda^x(t) = \exp(x \cdot \mathrm{degExpExponent}(\lambda, t))$ on
  $\{1 + \lambda t > 0\}$, with Taylor series at $t = 0$ given by `PowerSeries.degLog lam`.
- Taylor series composition at $0$ for real-analytic functions via `TauCeti.taylorSeries` and
  `PowerSeries.subst`.
- The degenerate moment-generating function
  $\mathrm{degMGF}(P, Y, \lambda, t) = \mathrm{mgf}(Y, P, \mathrm{degExpExponent}(\lambda, t))$,
  its analyticity at $0$ when $0 \in \mathrm{interior}(\mathrm{integrableExpSet}\ Y\ P)$,
  the convergent moment expansion of $\mathrm{mgf}(Y, P, t)$, and the derivative identity
  $\left.\frac{\mathrm{d}^n}{\mathrm{d}t^n}\right|_{t=0} \mathrm{degMGF}(P, Y, \lambda, t)
  = \mathbb{E}[(Y)_{n, \lambda}]$.
- Partial sums $S_k = \sum_{j=0}^{k-1} Y_j$ of independent copies of $Y$, their exponential
  integrability near $0$, their degenerate MGF factorization $\mathbb{E}[e_\lambda^{S_k}(t)]
  = (\mathbb{E}[e_\lambda^Y(t)])^k$, and the canonical product-measure construction via
  `MeasureTheory.Measure.infinitePi`.

## Main declarations

- `Papers.arxiv_2405_13323.degExpExponent`,
  `Papers.arxiv_2405_13323.degenerateExp_eq_exp_degExpExponent`,
  `Papers.arxiv_2405_13323.analyticAt_degExpExponent_zero`,
  `Papers.arxiv_2405_13323.taylorSeries_degExpExponent_zero`,
  `Papers.arxiv_2405_13323.coeff_pow_degLog`.
- `Papers.arxiv_2405_13323.taylorSeries_comp_of_eq_zero`,
  `Papers.arxiv_2405_13323.iteratedDeriv_zero_eq_factorial_mul_coeff_taylorSeries`,
  `Papers.arxiv_2405_13323.exists_pos_forall_hasSum_of_analyticAt_zero`,
  `Papers.arxiv_2405_13323.taylorSeries_exp_comp_of_eq_zero`.
- `Papers.arxiv_2405_13323.degMGF`,
  `Papers.arxiv_2405_13323.degMGF_eq_integral_degenerateExp`,
  `Papers.arxiv_2405_13323.analyticAt_degMGF_zero`,
  `Papers.arxiv_2405_13323.exists_pos_forall_hasSum_mgf`,
  `Papers.arxiv_2405_13323.iteratedDeriv_degMGF_zero`,
  `Papers.arxiv_2405_13323.taylorSeries_degMGF_zero`.
- `Papers.arxiv_2405_13323.partialSum`,
  `Papers.arxiv_2405_13323.mem_interior_integrableExpSet_partialSum`,
  `Papers.arxiv_2405_13323.degMGF_partialSum`,
  `Papers.arxiv_2405_13323.integral_degenerateDescFactorial_partialSum`,
  `Papers.arxiv_2405_13323.exists_iid_copies_of_mem_interior`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology PowerSeries

namespace Papers.arxiv_2405_13323

/-! ### Degenerate exponential exponent and formal logarithm powers -/

/-- The exponent $\mathrm{degExpExponent}(\lambda, t)$ such that
$e_\lambda^x(t) = \exp(x \cdot \mathrm{degExpExponent}(\lambda, t))$ whenever $1 + \lambda t > 0$:
equal to $\frac{1}{\lambda} \log(1 + \lambda t)$ for $\lambda \neq 0$ and $t$ for $\lambda = 0$.
-/
noncomputable def degExpExponent (lam t : ℝ) : ℝ :=
  if lam = 0 then t else Real.log (1 + lam * t) / lam

/-- Definitional unfolding of `degExpExponent`. -/
theorem degExpExponent_def (lam t : ℝ) :
    degExpExponent lam t = if lam = 0 then t else Real.log (1 + lam * t) / lam :=
  rfl

@[simp, grind =] theorem degExpExponent_zero_left (t : ℝ) :
    degExpExponent 0 t = t := by
  simp [degExpExponent_def]

@[simp, grind =] theorem degExpExponent_zero_right (lam : ℝ) :
    degExpExponent lam 0 = 0 := by
  by_cases h : lam = 0 <;> simp [degExpExponent_def, h]

/-- Evaluation formula for `degExpExponent` when $\lambda \neq 0$. -/
theorem degExpExponent_of_ne_zero {lam : ℝ} (hlam : lam ≠ 0) (t : ℝ) :
    degExpExponent lam t = Real.log (1 + lam * t) / lam := by
  simp [degExpExponent_def, hlam]

/-- Representation $e_\lambda^x(t) = \exp(\mathrm{degExpExponent}(\lambda, t) \cdot x)$ whenever
$1 + \lambda t > 0$. -/
theorem degenerateExp_eq_exp_degExpExponent {lam t : ℝ} (hpos : 0 < 1 + lam * t) (x : ℝ) :
    Real.degenerateExp lam x t = Real.exp (degExpExponent lam t * x) := by
  by_cases hlam : lam = 0
  · subst hlam
    simp [Real.degenerateExp_zero_left, degExpExponent_zero_left, mul_comm]
  · rw [Real.degenerateExp_of_ne_zero hlam, degExpExponent_of_ne_zero hlam,
      Real.rpow_def_of_pos hpos]
    congr 1
    ring

/-- The function $t \mapsto \mathrm{degExpExponent}(\lambda, t)$ is real-analytic at $0$ for
every $\lambda \in \mathbb{R}$. -/
theorem analyticAt_degExpExponent_zero (lam : ℝ) : AnalyticAt ℝ (degExpExponent lam) 0 := by
  by_cases hlam : lam = 0
  · subst hlam
    have hid : degExpExponent 0 = id := by ext t; simp
    rw [hid]
    exact analyticAt_id
  · have hfun : degExpExponent lam = fun t ↦ Real.log (1 + lam * t) / lam := by
      ext t
      exact degExpExponent_of_ne_zero hlam t
    rw [hfun]
    have hlog : AnalyticAt ℝ (fun t ↦ Real.log (1 + lam * t)) 0 :=
      (analyticAt_log (by norm_num : (0 : ℝ) < 1 + lam * 0)).comp_of_eq
        (by fun_prop : AnalyticAt ℝ (fun t : ℝ ↦ 1 + lam * t) 0) (by simp)
    have hdiv : (fun t ↦ Real.log (1 + lam * t) / lam) =
        fun t ↦ Real.log (1 + lam * t) * lam⁻¹ := by
      ext t
      ring
    rw [hdiv]
    exact hlog.mul analyticAt_const

/-- The Taylor series of $t \mapsto \mathrm{degExpExponent}(\lambda, t)$ at $0$ is
`PowerSeries.degLog lam`. -/
theorem taylorSeries_degExpExponent_zero (lam : ℝ) :
    TauCeti.taylorSeries (degExpExponent lam) 0 = PowerSeries.degLog lam := by
  by_cases hlam : lam = 0
  · subst hlam
    have hsub : degExpExponent 0 = fun t : ℝ ↦ t - 0 := by ext t; simp
    rw [hsub, TauCeti.taylorSeries_sub_const, PowerSeries.degLog_zero]
  · have hfp : HasFPowerSeriesAt (degExpExponent lam)
        (FormalMultilinearSeries.ofScalars ℝ
          (fun n ↦ PowerSeries.coeff n (PowerSeries.degLog lam))) 0 := by
      rw [hasFPowerSeriesAt_iff, Metric.eventually_nhds_iff]
      refine ⟨|lam|⁻¹, inv_pos.mpr (abs_pos.mpr hlam), fun t ht ↦ ?_⟩
      rw [dist_zero_right, Real.norm_eq_abs] at ht
      have hlt : |lam * t| < 1 := by
        rw [abs_mul]
        exact (mul_lt_mul_of_pos_left ht (abs_pos.mpr hlam)).trans_eq
          (mul_inv_cancel₀ (abs_ne_zero.mpr hlam))
      have hlog := (Real.hasSum_signedStirlingFirst_div_factorial 1 hlt).div_const lam
      refine hlog.congr_fun (fun n ↦ ?_) |>.trans_eq ?_
      · cases n with
        | zero => simp
        | succ n =>
          rw [smul_eq_mul, FormalMultilinearSeries.coeff_ofScalars,
            PowerSeries.coeff_degLog_succ, eq_ratCast]
          have hs1 : Nat.signedStirlingFirst (n + 1) 1 = (-1 : ℤ) ^ n * (n.factorial : ℤ) :=
            Nat.signedStirlingFirst_one_right n
          rw [hs1]
          push_cast
          have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
          have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
          have hfac : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
            rw [Nat.factorial_succ]
            push_cast
            ring
          rw [hfac, mul_pow]
          field_simp [hn0, hn1, hlam]
          ring
      · rw [zero_add, degExpExponent_of_ne_zero hlam]
        simp
    ext n
    rw [hfp.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars]

/-- Coefficient of $X^n$ in $(\mathrm{PowerSeries.degLog}\ \lambda)^m$ over $\mathbb{R}$:
$\mathrm{coeff}_n(L_\lambda(X)^m) = \frac{m!}{n!} S_{1, \lambda}(n, m)$. -/
theorem coeff_pow_degLog (lam : ℝ) (m n : ℕ) :
    PowerSeries.coeff n ((PowerSeries.degLog lam) ^ m) =
      ((m.factorial : ℝ) / (n.factorial : ℝ)) * degenerateStirlingFirst lam n m := by
  by_cases hlam : lam = 0
  · subst hlam
    rw [PowerSeries.degLog_zero, PowerSeries.coeff_X_pow, degenerateStirlingFirst_zero_left]
    by_cases h : n = m
    · subst h
      have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      simp [hn0]
    · simp [h]
  · have hmul : PowerSeries.C (lam ^ m) * (PowerSeries.degLog lam) ^ m =
        PowerSeries.rescale lam ((PowerSeries.log ℝ) ^ m) := by
      have h1 : PowerSeries.C (lam ^ m) * (PowerSeries.degLog lam) ^ m =
          (PowerSeries.C lam * PowerSeries.degLog lam) ^ m := by
        rw [mul_pow, ← map_pow]
      rw [h1, PowerSeries.C_mul_degLog, map_pow]
    have hcoeff := congrArg (PowerSeries.coeff n) hmul
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale,
      PowerSeries.log_pow_eq_factorial_smul_stirlingFirstPow,
      PowerSeries.coeff_smul, PowerSeries.coeff_stirlingFirstPow, eq_ratCast, smul_eq_mul]
      at hcoeff
    push_cast at hcoeff
    have hpow0 : lam ^ m ≠ 0 := pow_ne_zero m hlam
    rcases lt_or_ge n m with hlt | hle
    · have hs0 : Nat.signedStirlingFirst n m = 0 := Nat.signedStirlingFirst_eq_zero_of_lt hlt
      rw [hs0, Int.cast_zero, zero_div, mul_zero, mul_zero] at hcoeff
      have hc0 : PowerSeries.coeff n ((PowerSeries.degLog lam) ^ m) = 0 :=
        (mul_eq_zero.mp hcoeff).resolve_left hpow0
      rw [hc0, degenerateStirlingFirst_eq_zero_of_lt lam hlt, mul_zero]
    · rw [degenerateStirlingFirst_def]
      have hpow_eq : lam ^ n = lam ^ m * lam ^ (n - m) := by
        rw [← pow_add, Nat.add_sub_cancel' hle]
      rw [hpow_eq] at hcoeff
      have hcoeff' : lam ^ m * PowerSeries.coeff n ((PowerSeries.degLog lam) ^ m) =
          lam ^ m * (((m.factorial : ℝ) / (n.factorial : ℝ)) *
            ((Nat.signedStirlingFirst n m : ℝ) * lam ^ (n - m))) := by
        linear_combination hcoeff
      exact mul_left_cancel₀ hpow0 hcoeff'

/-! ### Taylor series composition and coefficient extraction at zero -/

private lemma taylorSeries_finset_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ)
    (hg : ∀ i ∈ s, AnalyticAt ℝ (g i) 0) :
    TauCeti.taylorSeries (fun t ↦ ∑ i ∈ s, g i t) 0 =
      ∑ i ∈ s, TauCeti.taylorSeries (g i) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [TauCeti.taylorSeries_const, map_zero]
  | insert a s ha ih =>
    have hsplit : (fun t ↦ ∑ i ∈ insert a s, g i t) = g a + fun t ↦ ∑ i ∈ s, g i t := by
      ext t
      simp [Finset.sum_insert ha]
    rw [hsplit, Finset.sum_insert ha,
      TauCeti.taylorSeries_add (hg a (Finset.mem_insert_self a s))
        (Finset.analyticAt_fun_sum s fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

private lemma coeff_pow_eq_zero_of_constantCoeff_zero {q : PowerSeries ℝ}
    (hq : PowerSeries.constantCoeff q = 0) :
    ∀ d e : ℕ, e < d → PowerSeries.coeff e (q ^ d) = 0 := by
  intro d
  induction d with
  | zero =>
    intro e he
    exact absurd he (Nat.not_lt_zero e)
  | succ d ih =>
    intro e he
    rw [pow_succ, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rcases eq_or_ne (e - i) 0 with h0 | hne
    · rw [h0, PowerSeries.coeff_zero_eq_constantCoeff_apply, hq, mul_zero]
    · have hid : i < d := by omega
      rw [ih i hid, zero_mul]

/-- Chain rule for `TauCeti.taylorSeries` at $0$: if $F$ and $u$ are real-analytic at $0$ with
$u(0) = 0$, then `TauCeti.taylorSeries (F ∘ u) 0 = (TauCeti.taylorSeries F 0).subst
(TauCeti.taylorSeries u 0)`. -/
theorem taylorSeries_comp_of_eq_zero {F u : ℝ → ℝ} (hF : AnalyticAt ℝ F 0)
    (hu : AnalyticAt ℝ u 0) (hu0 : u 0 = 0) :
    TauCeti.taylorSeries (F ∘ u) 0 =
      (TauCeti.taylorSeries F 0).subst (TauCeti.taylorSeries u 0) := by
  ext n
  let p := TauCeti.taylorSeries F 0
  let q := TauCeti.taylorSeries u 0
  let R := (Function.swap dslope 0)^[n + 1] F
  have hR : AnalyticAt ℝ R 0 := hF.iterate_dslope (n + 1)
  let h := dslope u 0
  have hh : AnalyticAt ℝ h 0 := hu.dslope 0
  have hu_eq : ∀ t : ℝ, u t = t * h t := fun t ↦ by
    have h1 := TauCeti.sum_add_pow_sub_smul_iterate_dslope u 0 t 1
    simpa [hu0, h] using h1.symm
  have hdecomp : F ∘ u =
      (fun t : ℝ ↦ ∑ k ∈ Finset.range (n + 1), p.coeff k * u t ^ k) +
        (fun t : ℝ ↦ t ^ (n + 1) * (h t ^ (n + 1) * R (u t))) := by
    ext t
    have hF_eq := TauCeti.sum_add_pow_sub_smul_iterate_dslope F 0 (u t) (n + 1)
    simp only [sub_zero, smul_eq_mul, ← TauCeti.coeff_taylorSeries F 0] at hF_eq
    simp only [Function.comp_apply, Pi.add_apply]
    rw [← hF_eq]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_comm]
    · rw [hu_eq t, mul_pow, mul_assoc]
  have hpoly_an : ∀ k ∈ Finset.range (n + 1),
      AnalyticAt ℝ (fun t : ℝ ↦ p.coeff k * u t ^ k) 0 := fun k _ ↦
    analyticAt_const.mul (hu.pow k)
  have htail_an : AnalyticAt ℝ (fun t : ℝ ↦ h t ^ (n + 1) * R (u t)) 0 :=
    (hh.pow (n + 1)).mul (hR.comp_of_eq hu hu0)
  have hrem_an : AnalyticAt ℝ (fun t : ℝ ↦ t ^ (n + 1) * (h t ^ (n + 1) * R (u t))) 0 :=
    (analyticAt_id.pow (n + 1)).mul htail_an
  have hts_decomp :
      TauCeti.taylorSeries (F ∘ u) 0 =
        (∑ k ∈ Finset.range (n + 1), PowerSeries.C (p.coeff k) * q ^ k) +
          PowerSeries.X ^ (n + 1) *
            TauCeti.taylorSeries (fun t : ℝ ↦ h t ^ (n + 1) * R (u t)) 0 := by
    rw [hdecomp, TauCeti.taylorSeries_add (Finset.analyticAt_fun_sum _ hpoly_an) hrem_an,
      taylorSeries_finset_sum _ _ hpoly_an]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      have h1 := TauCeti.taylorSeries_mul (analyticAt_const (v := p.coeff k)) (hu.pow k)
      change TauCeti.taylorSeries ((fun _ : ℝ ↦ p.coeff k) * (fun t : ℝ ↦ u t ^ k)) 0 = _ at h1
      have h0 : (fun t : ℝ ↦ p.coeff k * u t ^ k) =
          (fun _ : ℝ ↦ p.coeff k) * (fun t : ℝ ↦ u t ^ k) := rfl
      rw [h0, h1, TauCeti.taylorSeries_const, TauCeti.taylorSeries_pow hu k]
    · have h1 := TauCeti.taylorSeries_mul
        ((analyticAt_id.sub (analyticAt_const (v := (0 : ℝ)))).pow (n + 1)) htail_an
      change TauCeti.taylorSeries
        ((fun t : ℝ ↦ (t - 0) ^ (n + 1)) * (fun t : ℝ ↦ h t ^ (n + 1) * R (u t))) 0 = _ at h1
      have hidpow : (fun t : ℝ ↦ t ^ (n + 1) * (h t ^ (n + 1) * R (u t))) =
          (fun t : ℝ ↦ (t - 0) ^ (n + 1)) * (fun t : ℝ ↦ h t ^ (n + 1) * R (u t)) := by
        ext t
        simp
      have hsub : TauCeti.taylorSeries (id - fun _ : ℝ ↦ (0 : ℝ)) 0 = PowerSeries.X :=
        TauCeti.taylorSeries_sub_const
      rw [hidpow, h1,
        TauCeti.taylorSeries_pow (analyticAt_id.sub (analyticAt_const (v := (0 : ℝ)))) (n + 1),
        hsub]
  have hrem_coeff :
      PowerSeries.coeff n (PowerSeries.X ^ (n + 1) *
        TauCeti.taylorSeries (fun t : ℝ ↦ h t ^ (n + 1) * R (u t)) 0) = 0 := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hin : i < n + 1 := Finset.mem_range.mp hi
    rw [PowerSeries.coeff_X_pow, ite_eq_right (by omega), zero_mul]
  have hq0 : PowerSeries.constantCoeff q = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, TauCeti.coeff_taylorSeries]
    simpa [q] using hu0
  have hsubst : PowerSeries.coeff n (p.subst q) =
      ∑ k ∈ Finset.range (n + 1), p.coeff k * PowerSeries.coeff n (q ^ k) := by
    rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hq0),
      finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1))]
    · simp [smul_eq_mul]
    · intro k hk
      rw [Function.mem_support, ne_eq] at hk
      by_contra hmem
      simp only [Finset.mem_coe, Finset.mem_range, not_lt] at hmem
      have hqk := coeff_pow_eq_zero_of_constantCoeff_zero hq0 k n (Nat.lt_of_succ_le hmem)
      exact hk (by simp [hqk])
  rw [hts_decomp, map_add, hrem_coeff, add_zero, map_sum, hsubst]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [PowerSeries.coeff_C_mul]

/-- The $n$-th iterated derivative at $0$ of a real-analytic function equals $n!$ times the
$n$-th coefficient of `TauCeti.taylorSeries f 0`. -/
theorem iteratedDeriv_zero_eq_factorial_mul_coeff_taylorSeries {f : ℝ → ℝ}
    (hf : AnalyticAt ℝ f 0) (n : ℕ) :
    iteratedDeriv n f 0 = (n.factorial : ℝ) * PowerSeries.coeff n (TauCeti.taylorSeries f 0) := by
  rw [hf.hasFPowerSeriesAt.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars]
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  exact (mul_div_cancel₀ _ hn0).symm

/-- Every function $f : \mathbb{R} \to \mathbb{R}$ analytic at $0$ agrees with its convergent
exponential Taylor series $\sum_{n=0}^{\infty} f^{(n)}(0) \frac{t^n}{n!}$ on some open
neighborhood $(-\delta, \delta)$ of $0$. -/
theorem exists_pos_forall_hasSum_of_analyticAt_zero {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) :
    ∃ δ > 0, ∀ t : ℝ, |t| < δ →
      HasSum (fun n : ℕ ↦ iteratedDeriv n f 0 * (t ^ n / (n.factorial : ℝ))) (f t) := by
  have hfp := hf.hasFPowerSeriesAt
  rw [hasFPowerSeriesAt_iff, Metric.eventually_nhds_iff] at hfp
  obtain ⟨δ, hδ, hsum⟩ := hfp
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  have hdist : dist t 0 < δ := by simpa [Real.dist_eq] using ht
  refine (hsum hdist).congr_fun (fun n ↦ ?_) |>.trans_eq (by simp)
  rw [smul_eq_mul, FormalMultilinearSeries.coeff_ofScalars]
  ring

/-- Taylor series of $t \mapsto \exp(u(t))$ at $0$ for any real-analytic function $u$ with
$u(0) = 0$. -/
theorem taylorSeries_exp_comp_of_eq_zero {u : ℝ → ℝ} (hu : AnalyticAt ℝ u 0) (hu0 : u 0 = 0) :
    TauCeti.taylorSeries (fun t ↦ Real.exp (u t)) 0 =
      (PowerSeries.exp ℝ).subst (TauCeti.taylorSeries u 0) := by
  have hfp : HasFPowerSeriesAt Real.exp (NormedSpace.expSeries ℝ ℝ) 0 := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.exp_hasFPowerSeriesAt_zero
  have hexp : TauCeti.taylorSeries Real.exp 0 = PowerSeries.exp ℝ := by
    ext n
    rw [hfp.coeff_taylorSeries, PowerSeries.coeff_exp, eq_ratCast]
    change (NormedSpace.expSeries ℝ ℝ n) (fun _ ↦ 1) = _
    rw [NormedSpace.expSeries_apply_eq]
    simp
  change TauCeti.taylorSeries (Real.exp ∘ u) 0 = _
  rw [taylorSeries_comp_of_eq_zero hfp.analyticAt hu hu0, hexp]

/-! ### Degenerate moment-generating function -/

section DegMGF

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → ℝ)

/-- The degenerate moment-generating function
$\mathrm{degMGF}(P, Y, \lambda, t) = \mathbb{E}[\exp(\mathrm{degExpExponent}(\lambda, t) \cdot Y)]$,
which agrees with $\mathbb{E}[e_\lambda^Y(t)]$ whenever $1 + \lambda t > 0$ and is real-analytic
at $t = 0$ whenever $0 \in \mathrm{interior}(\mathrm{integrableExpSet}\ Y\ P)$. -/
noncomputable def degMGF (lam t : ℝ) : ℝ :=
  ProbabilityTheory.mgf Y P (degExpExponent lam t)

/-- Definitional unfolding of `degMGF`. -/
theorem degMGF_def (lam t : ℝ) :
    degMGF P Y lam t = ProbabilityTheory.mgf Y P (degExpExponent lam t) :=
  rfl

@[simp, grind =] theorem degMGF_zero_right [IsProbabilityMeasure P] (lam : ℝ) :
    degMGF P Y lam 0 = 1 := by
  rw [degMGF_def, degExpExponent_zero_right, ProbabilityTheory.mgf_zero]

/-- On the half-line $1 + \lambda t > 0$, `degMGF P Y lam t` equals
$\int_\Omega e_\lambda^{Y(\omega)}(t)\, \mathrm{d}P(\omega)$. -/
theorem degMGF_eq_integral_degenerateExp {lam t : ℝ} (hpos : 0 < 1 + lam * t) :
    degMGF P Y lam t = ∫ ω, Real.degenerateExp lam (Y ω) t ∂P := by
  rw [degMGF_def, ProbabilityTheory.mgf]
  congr 1
  ext ω
  exact (degenerateExp_eq_exp_degExpExponent hpos (Y ω)).symm

/-- Near $t = 0$, `degMGF P Y lam` agrees on a neighborhood of $0$ with
$t \mapsto \int_\Omega e_\lambda^{Y(\omega)}(t)\, \mathrm{d}P(\omega)$. -/
theorem degMGF_eventuallyEq_integral_degenerateExp (lam : ℝ) :
    degMGF P Y lam =ᶠ[𝓝 0] fun t ↦ ∫ ω, Real.degenerateExp lam (Y ω) t ∂P := by
  have hcont : Continuous (fun t : ℝ ↦ (1 : ℝ) + lam * t) := by fun_prop
  have ht1 : Filter.Tendsto (fun t : ℝ ↦ (1 : ℝ) + lam * t) (𝓝 0) (𝓝 1) := by
    simpa using hcont.tendsto 0
  filter_upwards [ht1.eventually (Ioi_mem_nhds zero_lt_one)] with t ht
  exact degMGF_eq_integral_degenerateExp P Y ht

/-- When the moment-generating function of $Y$ exists in a neighborhood of $0$,
$t \mapsto \mathrm{degMGF}(P, Y, \lambda, t)$ is real-analytic at $0$. -/
theorem analyticAt_degMGF_zero {P : Measure Ω} {Y : Ω → ℝ}
    (hY : 0 ∈ interior (ProbabilityTheory.integrableExpSet Y P)) (lam : ℝ) :
    AnalyticAt ℝ (degMGF P Y lam) 0 := by
  have hcomp : degMGF P Y lam = ProbabilityTheory.mgf Y P ∘ degExpExponent lam := rfl
  rw [hcomp]
  exact (ProbabilityTheory.analyticAt_mgf hY).comp_of_eq (analyticAt_degExpExponent_zero lam)
    (degExpExponent_zero_right lam)

/-- When $0 \in \mathrm{interior}(\mathrm{integrableExpSet}\ Y\ P)$, $e_\lambda^Y(t)$ is
$P$-integrable for all sufficiently small $|t|$. -/
theorem exists_pos_forall_integrable_degenerateExp {P : Measure Ω} {Y : Ω → ℝ}
    (hY : 0 ∈ interior (ProbabilityTheory.integrableExpSet Y P)) (lam : ℝ) :
    ∃ δ > 0, ∀ t : ℝ, |t| < δ → Integrable (fun ω ↦ Real.degenerateExp lam (Y ω) t) P := by
  have ht_int : ∀ᶠ t : ℝ in 𝓝 0, degExpExponent lam t ∈ ProbabilityTheory.integrableExpSet Y P :=
    ((analyticAt_degExpExponent_zero lam).continuousAt.tendsto.eventually
      (by simpa [degExpExponent_zero_right] using isOpen_interior.mem_nhds hY)).mono
      fun _ ht ↦ interior_subset ht
  have ht_pos : ∀ᶠ t : ℝ in 𝓝 0, 0 < 1 + lam * t := by
    have hcont : Continuous (fun t : ℝ ↦ (1 : ℝ) + lam * t) := by fun_prop
    have ht1 : Filter.Tendsto (fun t : ℝ ↦ (1 : ℝ) + lam * t) (𝓝 0) (𝓝 1) := by
      simpa using hcont.tendsto 0
    exact ht1.eventually (Ioi_mem_nhds zero_lt_one)
  obtain ⟨δ, hδ, hboth⟩ := Metric.eventually_nhds_iff.mp (ht_pos.and ht_int)
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  have hdist : dist t 0 < δ := by simpa [Real.dist_eq] using ht
  obtain ⟨hpos, hint⟩ := hboth hdist
  have hfun : (fun ω ↦ Real.degenerateExp lam (Y ω) t) =
      fun ω ↦ Real.exp (degExpExponent lam t * Y ω) := by
    ext ω
    exact degenerateExp_eq_exp_degExpExponent hpos (Y ω)
  rw [hfun]
  exact hint

/-- Convergent moment expansion
$\mathbb{E}[e^{t Y}] = \sum_{n=0}^{\infty} \mathbb{E}[Y^n] \frac{t^n}{n!}$ on a neighborhood of
$t = 0$ when $0 \in \mathrm{interior}(\mathrm{integrableExpSet}\ Y\ P)$. -/
theorem exists_pos_forall_hasSum_mgf {P : Measure Ω} {Y : Ω → ℝ}
    (hY : 0 ∈ interior (ProbabilityTheory.integrableExpSet Y P)) :
    ∃ δ > 0, ∀ t : ℝ, |t| < δ →
      HasSum (fun n : ℕ ↦ (∫ ω, Y ω ^ n ∂P) * (t ^ n / (n.factorial : ℝ)))
        (ProbabilityTheory.mgf Y P t) := by
  obtain ⟨δ, hδ, hsum⟩ := exists_pos_forall_hasSum_of_analyticAt_zero
    (ProbabilityTheory.analyticAt_mgf hY)
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  refine (hsum t ht).congr_fun fun n ↦ ?_
  rw [ProbabilityTheory.iteratedDeriv_mgf_zero hY n]
  simp

/-- When $0 \in \mathrm{interior}(\mathrm{integrableExpSet}\ Y\ P)$, every degenerate falling
factorial $(Y)_{n, \lambda}$ is $P$-integrable. -/
theorem integrable_degenerateDescFactorial_of_mem_interior {P : Measure Ω} {Y : Ω → ℝ}
    (hY : 0 ∈ interior (ProbabilityTheory.integrableExpSet Y P)) (lam : ℝ) (n : ℕ) :
    Integrable (fun ω ↦ degenerateDescFactorial lam (Y ω) n) P := by
  have hfun : (fun ω ↦ degenerateDescFactorial lam (Y ω) n) =
      fun ω ↦ ∑ m ∈ Finset.range (n + 1), degenerateStirlingFirst lam n m * Y ω ^ m := by
    ext ω
    exact degenerateDescFactorial_eq_sum_degenerateStirlingFirst lam (Y ω) n
  rw [hfun]
  exact integrable_finsetSum _ fun m _ ↦
    (ProbabilityTheory.integrable_pow_of_mem_interior_integrableExpSet hY m).const_mul _

/-- Taylor series of $t \mapsto \mathrm{degMGF}(P, Y, \lambda, t)$ at $0$:
its $n$-th coefficient is $\frac{\mathbb{E}[(Y)_{n, \lambda}]}{n!}$. -/
theorem taylorSeries_degMGF_zero {P : Measure Ω} {Y : Ω → ℝ}
    (hY : 0 ∈ interior (ProbabilityTheory.integrableExpSet Y P)) (lam : ℝ) :
    TauCeti.taylorSeries (degMGF P Y lam) 0 =
      PowerSeries.mk fun n : ℕ ↦
        (∫ ω, degenerateDescFactorial lam (Y ω) n ∂P) / (n.factorial : ℝ) := by
  have hcomp : degMGF P Y lam = ProbabilityTheory.mgf Y P ∘ degExpExponent lam := rfl
  rw [hcomp, taylorSeries_comp_of_eq_zero (ProbabilityTheory.analyticAt_mgf hY)
    (analyticAt_degExpExponent_zero lam) (degExpExponent_zero_right lam),
    taylorSeries_degExpExponent_zero]
  ext n
  have hconst : PowerSeries.constantCoeff (PowerSeries.degLog lam) = 0 :=
    PowerSeries.constantCoeff_degLog lam
  rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hconst),
    finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1)), PowerSeries.coeff_mk]
  · have hterm : ∀ m ∈ Finset.range (n + 1),
        (TauCeti.taylorSeries (ProbabilityTheory.mgf Y P) 0).coeff m •
            PowerSeries.coeff n ((PowerSeries.degLog lam) ^ m) =
          (n.factorial : ℝ)⁻¹ * (degenerateStirlingFirst lam n m * ∫ ω, Y ω ^ m ∂P) := by
      intro m _
      have hmgf_coeff :
          (TauCeti.taylorSeries (ProbabilityTheory.mgf Y P) 0).coeff m =
            (∫ ω, Y ω ^ m ∂P) / (m.factorial : ℝ) := by
        rw [(ProbabilityTheory.hasFPowerSeriesAt_mgf hY).coeff_taylorSeries,
          FormalMultilinearSeries.coeff_ofScalars]
        simp
      rw [smul_eq_mul, hmgf_coeff, coeff_pow_degLog]
      have hm0 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      field_simp [hm0]
    have hmul_int : ∀ m ∈ Finset.range (n + 1),
        degenerateStirlingFirst lam n m * ∫ ω, Y ω ^ m ∂P =
          ∫ ω, degenerateStirlingFirst lam n m * Y ω ^ m ∂P := fun m _ ↦
      (integral_const_mul _ _).symm
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_congr rfl hmul_int,
      ← integral_finsetSum]
    · have hsum_fn :
          (fun a ↦ ∑ m ∈ Finset.range (n + 1), degenerateStirlingFirst lam n m * Y a ^ m) =
            fun ω ↦ degenerateDescFactorial lam (Y ω) n := by
        ext ω
        exact (degenerateDescFactorial_eq_sum_degenerateStirlingFirst lam (Y ω) n).symm
      rw [hsum_fn, div_eq_inv_mul]
    · intro m _
      exact (ProbabilityTheory.integrable_pow_of_mem_interior_integrableExpSet hY m).const_mul _
  · intro m hm
    rw [Function.mem_support, ne_eq] at hm
    by_contra hmem
    simp only [Finset.mem_coe, Finset.mem_range, not_lt] at hmem
    have hpow0 := coeff_pow_eq_zero_of_constantCoeff_zero hconst m n (Nat.lt_of_succ_le hmem)
    exact hm (by simp [hpow0])

/-- Derivative identity
$\left.\frac{\mathrm{d}^n}{\mathrm{d}t^n}\right|_{t=0} \mathrm{degMGF}(P, Y, \lambda, t)
= \mathbb{E}[(Y)_{n, \lambda}]$. -/
theorem iteratedDeriv_degMGF_zero {P : Measure Ω} {Y : Ω → ℝ}
    (hY : 0 ∈ interior (ProbabilityTheory.integrableExpSet Y P)) (lam : ℝ) (n : ℕ) :
    iteratedDeriv n (degMGF P Y lam) 0 = ∫ ω, degenerateDescFactorial lam (Y ω) n ∂P := by
  rw [iteratedDeriv_zero_eq_factorial_mul_coeff_taylorSeries (analyticAt_degMGF_zero hY lam) n,
    taylorSeries_degMGF_zero hY lam, PowerSeries.coeff_mk]
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  exact mul_div_cancel₀ _ hn0

end DegMGF

/-! ### Partial sums of independent copies and canonical product space -/

section PartialSums

/-- Partial sum $S_k = \sum_{j=0}^{k-1} Y_j$ of a sequence of random variables, with $S_0 = 0$.
-/
def partialSum {Ω' : Type*} (Yseq : ℕ → Ω' → ℝ) (k : ℕ) (ω' : Ω') : ℝ :=
  ∑ j ∈ Finset.range k, Yseq j ω'

/-- Definitional unfolding of `partialSum`. -/
theorem partialSum_def {Ω' : Type*} (Yseq : ℕ → Ω' → ℝ) (k : ℕ) (ω' : Ω') :
    partialSum Yseq k ω' = ∑ j ∈ Finset.range k, Yseq j ω' :=
  rfl

@[simp, grind =] theorem partialSum_zero {Ω' : Type*} (Yseq : ℕ → Ω' → ℝ) (ω' : Ω') :
    partialSum Yseq 0 ω' = 0 := by
  simp [partialSum_def]

/-- Successor recurrence $S_{k + 1}(\omega') = S_k(\omega') + Y_k(\omega')$. -/
theorem partialSum_succ {Ω' : Type*} (Yseq : ℕ → Ω' → ℝ) (k : ℕ) (ω' : Ω') :
    partialSum Yseq (k + 1) ω' = partialSum Yseq k ω' + Yseq k ω' := by
  simp [partialSum_def, Finset.sum_range_succ]

private lemma integrable_exp_mul_partialSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Yseq : ℕ → Ω' → ℝ} (hindep : ProbabilityTheory.iIndepFun Yseq P')
    (hident : ∀ j : ℕ, ProbabilityTheory.IdentDistrib (Yseq j) Y P' P)
    {u : ℝ} (hu : Integrable (fun ω ↦ Real.exp (u * Y ω)) P) :
    ∀ k : ℕ, Integrable (fun ω' ↦ Real.exp (u * partialSum Yseq k ω')) P' := by
  intro k
  induction k with
  | zero =>
    simp [partialSum_zero]
  | succ k ih =>
    have hfun : (fun ω' ↦ Real.exp (u * partialSum Yseq (k + 1) ω')) =
        fun ω' ↦ Real.exp (u * (partialSum Yseq k + Yseq k) ω') := by
      ext ω'
      rw [partialSum_succ, Pi.add_apply]
    rw [hfun]
    have hind : ProbabilityTheory.IndepFun (partialSum Yseq k) (Yseq k) P' := by
      have hps : partialSum Yseq k = ∑ j ∈ Finset.range k, Yseq j := by
        ext ω'
        simp [partialSum_def]
      rw [hps]
      exact hindep.indepFun_finsetSum_of_notMem₀
        (fun j ↦ (hident j).aemeasurable_fst) (Finset.notMem_range_self (n := k))
    have hyk : Integrable (fun ω' ↦ Real.exp (u * Yseq k ω')) P' :=
      ((hident k).comp (measurable_const_mul u).exp).integrable_iff.mpr hu
    exact hind.integrable_exp_mul_add ih hyk

/-- If $0 \in \mathrm{interior}(\mathrm{integrableExpSet}\ Y\ P)$ and $(Y_j)$ are independent
copies of $Y$, then every partial sum $S_k$ also satisfies
$0 \in \mathrm{interior}(\mathrm{integrableExpSet}\ S_k\ P')$. -/
theorem mem_interior_integrableExpSet_partialSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} (hY : 0 ∈ interior (ProbabilityTheory.integrableExpSet Y P))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Yseq : ℕ → Ω' → ℝ} (hindep : ProbabilityTheory.iIndepFun Yseq P')
    (hident : ∀ j : ℕ, ProbabilityTheory.IdentDistrib (Yseq j) Y P' P) (k : ℕ) :
    0 ∈ interior (ProbabilityTheory.integrableExpSet (partialSum Yseq k) P') := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (isOpen_interior.eventually_mem hY)
  have hsub : Metric.ball (0 : ℝ) δ ⊆
      ProbabilityTheory.integrableExpSet (partialSum Yseq k) P' := fun u hu ↦
    integrable_exp_mul_partialSum hindep hident (interior_subset (hball hu)) k
  exact interior_maximal hsub Metric.isOpen_ball (Metric.mem_ball_self hδ)

/-- Factorization $\mathrm{degMGF}(P', S_k, \lambda, t) = (\mathrm{degMGF}(P, Y, \lambda, t))^k$
for partial sums $S_k$ of independent copies of $Y$. -/
theorem degMGF_partialSum {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → ℝ)
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') {Yseq : ℕ → Ω' → ℝ}
    (hindep : ProbabilityTheory.iIndepFun Yseq P')
    (hident : ∀ j : ℕ, ProbabilityTheory.IdentDistrib (Yseq j) Y P' P) (k : ℕ) (lam t : ℝ) :
    degMGF P' (partialSum Yseq k) lam t = (degMGF P Y lam t) ^ k := by
  rw [degMGF_def, degMGF_def]
  have hps : partialSum Yseq k = ∑ j ∈ Finset.range k, Yseq j := by
    ext ω'
    simp [partialSum_def]
  rw [hps, hindep.mgf_sum₀ (fun j ↦ (hident j).aemeasurable_fst) (Finset.range k)]
  have hterm : ∀ j ∈ Finset.range k,
      ProbabilityTheory.mgf (Yseq j) P' (degExpExponent lam t) =
        ProbabilityTheory.mgf Y P (degExpExponent lam t) := fun j _ ↦ by
    rw [ProbabilityTheory.mgf_congr_identDistrib (hident j)]
  rw [Finset.prod_eq_pow_card hterm, Finset.card_range]

/-- Expected degenerate falling factorial of partial sums:
$\mathbb{E}[(S_k)_{n, \lambda}] =
\left.\frac{\mathrm{d}^n}{\mathrm{d}t^n}\right|_{t=0}
\bigl(\mathrm{degMGF}(P, Y, \lambda, t)\bigr)^k$. -/
theorem integral_degenerateDescFactorial_partialSum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℝ}
    (hY : 0 ∈ interior (ProbabilityTheory.integrableExpSet Y P))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Yseq : ℕ → Ω' → ℝ} (hindep : ProbabilityTheory.iIndepFun Yseq P')
    (hident : ∀ j : ℕ, ProbabilityTheory.IdentDistrib (Yseq j) Y P' P)
    (k n : ℕ) (lam : ℝ) :
    ∫ ω', degenerateDescFactorial lam (partialSum Yseq k ω') n ∂P' =
      iteratedDeriv n (fun t ↦ (degMGF P Y lam t) ^ k) 0 := by
  have hk_int := mem_interior_integrableExpSet_partialSum hY hindep hident k
  rw [← iteratedDeriv_degMGF_zero hk_int lam n]
  congr 1
  ext t
  exact degMGF_partialSum P Y P' hindep hident k lam t

/-- Canonical product probability measure on `ℕ → ℝ` for an i.i.d. sequence with the same
distribution as `Y`. -/
noncomputable def iidProductMeasure {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {Y : Ω → ℝ} (hY : AEMeasurable Y P) : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ P.map (hY.aestronglyMeasurable.mk Y))

/-- Definitional unfolding of `iidProductMeasure`. -/
theorem iidProductMeasure_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {Y : Ω → ℝ} (hY : AEMeasurable Y P) :
    iidProductMeasure P hY =
      Measure.infinitePi (fun _ : ℕ ↦ P.map (hY.aestronglyMeasurable.mk Y)) :=
  rfl

/-- Canonical `j`-th coordinate projection on `ℕ → ℝ`. -/
def iidCoord (j : ℕ) (ω : ℕ → ℝ) : ℝ := ω j

/-- Definitional unfolding of `iidCoord`. -/
theorem iidCoord_def (j : ℕ) (ω : ℕ → ℝ) : iidCoord j ω = ω j :=
  rfl

/-- The canonical product measure `iidProductMeasure P hY` is a probability measure whenever `P`
is a probability measure. -/
theorem isProbabilityMeasure_iidProductMeasure {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : AEMeasurable Y P) :
    IsProbabilityMeasure (iidProductMeasure P hY) := by
  rw [iidProductMeasure_def]
  exact inferInstance

/-- The canonical coordinate projections `iidCoord` are mutually independent under
`iidProductMeasure P hY`. -/
theorem iIndepFun_iidCoord {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : AEMeasurable Y P) :
    ProbabilityTheory.iIndepFun iidCoord (iidProductMeasure P hY) := by
  exact ProbabilityTheory.iIndepFun_infinitePi (X := fun (_ : ℕ) (x : ℝ) ↦ x)
    (fun _ ↦ measurable_id)

/-- Each canonical coordinate projection `iidCoord j` has the same distribution under
`iidProductMeasure P hY` as `Y` has under `P`. -/
theorem identDistrib_iidCoord {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : AEMeasurable Y P) (j : ℕ) :
    ProbabilityTheory.IdentDistrib (iidCoord j) Y (iidProductMeasure P hY) P where
  aemeasurable_fst := (measurable_pi_apply j).aemeasurable
  aemeasurable_snd := hY
  map_eq := by
    rw [iidProductMeasure_def]
    change (Measure.infinitePi (fun _ : ℕ ↦ P.map (hY.aestronglyMeasurable.mk Y))).map
        (Function.eval j) = P.map Y
    rw [Measure.infinitePi_map_eval]
    exact (Measure.map_congr hY.aestronglyMeasurable.ae_eq_mk).symm

/-- Existence of a sequence of mutually independent copies of any random variable $Y$ whose
moment-generating function exists in a neighborhood of $0$. -/
theorem exists_iid_copies_of_mem_interior {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {Y : Ω → ℝ}
    (hY : 0 ∈ interior (ProbabilityTheory.integrableExpSet Y P)) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P')
      (Yseq : ℕ → Ω' → ℝ),
      ProbabilityTheory.iIndepFun Yseq P' ∧
        ∀ j : ℕ, ProbabilityTheory.IdentDistrib (Yseq j) Y P' P := by
  have hmeas := ProbabilityTheory.aemeasurable_of_mem_interior_integrableExpSet hY
  exact ⟨ℕ → ℝ, inferInstance, iidProductMeasure P hmeas,
    isProbabilityMeasure_iidProductMeasure P hmeas, iidCoord,
    iIndepFun_iidCoord P hmeas, identDistrib_iidCoord P hmeas⟩

end PartialSums

end Papers.arxiv_2405_13323
