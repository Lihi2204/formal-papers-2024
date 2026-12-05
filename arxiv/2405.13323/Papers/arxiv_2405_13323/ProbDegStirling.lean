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

public import PaperLib.Combinatorics.Enumerative.DegenerateRStirling
public import Papers.arxiv_2405_13323.AnalyticSetup

import TauCeti.Analysis.Analytic.ExtractZeros

/-!
# Probabilistic Degenerate $r$-Stirling Numbers and $r$-Bell Polynomials

Definitions, basic evaluations, $Y \equiv 1$ specializations, alternating-sum formulas, and
formal and real-analytic exponential generating functions for:

- Probabilistic degenerate Stirling numbers of the second kind $S_{2, \lambda}^Y(n, k)$ and
  probabilistic degenerate Bell polynomials $\mathrm{Bel}_{n, \lambda}^Y(x)$ associated with a
  random variable $Y$.
- Probabilistic degenerate $r$-Stirling numbers of the second kind
  $S_{2, \lambda}^{(r, Y)}(n + r, k + r)$ and $S_{2, \lambda}^{(r, Y)}(n, k)$, and probabilistic
  degenerate $r$-Bell polynomials $\mathrm{Bel}_{n, \lambda}^{(r, Y)}(x)$.

## Main declarations

- `Papers.arxiv_2405_13323.probDegStirlingSecond`,
  `Papers.arxiv_2405_13323.powerSeries_probDegStirlingSecond`,
  `Papers.arxiv_2405_13323.hasSum_probDegStirlingSecond`,
  `Papers.arxiv_2405_13323.hasSum_probDegStirlingSecond_integral`,
  `Papers.arxiv_2405_13323.probDegStirlingSecond_one`,
  `Papers.arxiv_2405_13323.probDegStirlingSecond_eq_sum_expectation`.
- `Papers.arxiv_2405_13323.probDegBellPoly`,
  `Papers.arxiv_2405_13323.probDegBellNumber`,
  `Papers.arxiv_2405_13323.probDegBellPoly_eq_sum`,
  `Papers.arxiv_2405_13323.powerSeries_probDegBellPoly`,
  `Papers.arxiv_2405_13323.hasSum_probDegBellPoly`,
  `Papers.arxiv_2405_13323.hasSum_probDegBellPoly_integral`,
  `Papers.arxiv_2405_13323.probDegBellPoly_one`.
- `Papers.arxiv_2405_13323.probDegRStirlingSecondAux`,
  `Papers.arxiv_2405_13323.probDegRStirlingSecond`,
  `Papers.arxiv_2405_13323.powerSeries_probDegRStirlingSecond`,
  `Papers.arxiv_2405_13323.hasSum_probDegRStirlingSecond`,
  `Papers.arxiv_2405_13323.hasSum_probDegRStirlingSecond_partialSum`,
  `Papers.arxiv_2405_13323.probDegRStirlingSecond_one`.
- `Papers.arxiv_2405_13323.probDegRBellPoly`,
  `Papers.arxiv_2405_13323.probDegRBellNumber`,
  `Papers.arxiv_2405_13323.powerSeries_probDegRBellPoly`,
  `Papers.arxiv_2405_13323.hasSum_probDegRBellPoly`,
  `Papers.arxiv_2405_13323.hasSum_probDegRBellPoly_partialSum`,
  `Papers.arxiv_2405_13323.probDegRBellPoly_one`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology PowerSeries
open PaperLib (degenerateRStirlingSecondAux degenerateRStirlingSecond
  degenerateRStirlingSecond_def degenerateRBellPoly)

namespace Papers.arxiv_2405_13323

/-! ### Helper lemmas for formal Taylor series of `degMGF` -/

private lemma constantCoeff_taylorSeries_degMGF {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → ℝ) (lam : ℝ) :
    PowerSeries.constantCoeff (TauCeti.taylorSeries (degMGF P Y lam) 0) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, TauCeti.coeff_taylorSeries]
  simp

private lemma constantCoeff_taylorSeries_degMGF_sub_one {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → ℝ) (lam : ℝ) :
    PowerSeries.constantCoeff (TauCeti.taylorSeries (degMGF P Y lam) 0 - 1) = 0 := by
  rw [map_sub, map_one, constantCoeff_taylorSeries_degMGF, sub_self]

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

private lemma coeff_pow_mul_eq_zero_of_constantCoeff_zero {q r : PowerSeries ℝ}
    (hq : PowerSeries.constantCoeff q = 0) {d e : ℕ} (hed : e < d) :
    PowerSeries.coeff e (q ^ d * r) = 0 := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hie : i < e + 1 := Finset.mem_range.mp hi
  rw [coeff_pow_eq_zero_of_constantCoeff_zero hq d i (by omega), zero_mul]

private lemma smul_eq_C_mul_powerSeries (c : ℝ) (f : ℝ⟦X⟧) :
    c • f = PowerSeries.C c * f := by
  ext n
  rw [PowerSeries.coeff_smul, PowerSeries.coeff_C_mul, smul_eq_mul]

private lemma taylorSeries_degMGF_sub_one_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℝ} (hY : 0 ∈ interior (ProbabilityTheory.integrableExpSet Y P))
    (lam : ℝ) :
    TauCeti.taylorSeries (fun t : ℝ ↦ degMGF P Y lam t - 1) 0 =
      TauCeti.taylorSeries (degMGF P Y lam) 0 - 1 := by
  have h2 : (fun t : ℝ ↦ degMGF P Y lam t - 1) =
      degMGF P Y lam + fun _ : ℝ ↦ (-1 : ℝ) := by
    ext t
    simp [sub_eq_add_neg]
  rw [h2, TauCeti.taylorSeries_add (analyticAt_degMGF_zero hY lam) analyticAt_const,
    TauCeti.taylorSeries_const, map_neg, map_one, ← sub_eq_add_neg]

private lemma taylorSeries_const_mul_degMGF_sub_one_pow {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℝ} (hY : 0 ∈ interior (ProbabilityTheory.integrableExpSet Y P))
    (c lam : ℝ) (k : ℕ) :
    TauCeti.taylorSeries (fun t : ℝ ↦ c * (degMGF P Y lam t - 1) ^ k) 0 =
      c • (TauCeti.taylorSeries (degMGF P Y lam) 0 - 1) ^ k := by
  have hsub : AnalyticAt ℝ (fun t : ℝ ↦ degMGF P Y lam t - 1) 0 :=
    (analyticAt_degMGF_zero hY lam).sub (analyticAt_const (v := (1 : ℝ)))
  have h1 := TauCeti.taylorSeries_mul (analyticAt_const (v := c)) (hsub.pow k)
  change TauCeti.taylorSeries
    ((fun _ : ℝ ↦ c) * (fun t : ℝ ↦ (degMGF P Y lam t - 1) ^ k)) 0 = _ at h1
  have h0 : (fun t : ℝ ↦ c * (degMGF P Y lam t - 1) ^ k) =
      (fun _ : ℝ ↦ c) * (fun t : ℝ ↦ (degMGF P Y lam t - 1) ^ k) := rfl
  rw [h0, h1, TauCeti.taylorSeries_const, TauCeti.taylorSeries_pow hsub k,
    taylorSeries_degMGF_sub_one_eq hY lam, ← smul_eq_C_mul_powerSeries]

private lemma analyticAt_real_exp_comp {u : ℝ → ℝ} (hu : AnalyticAt ℝ u 0) :
    AnalyticAt ℝ (fun t : ℝ ↦ Real.exp (u t)) 0 := by
  have h0 : AnalyticAt ℝ (NormedSpace.exp : ℝ → ℝ) 0 :=
    (NormedSpace.exp_hasFPowerSeriesAt_zero (𝕂 := ℝ)).analyticAt
  have hcomp : AnalyticAt ℝ (fun t : ℝ ↦ NormedSpace.exp (u t - u 0)) 0 :=
    h0.comp_of_eq (hu.sub (analyticAt_const (v := u 0))) (sub_self (u 0))
  have heq : (fun t : ℝ ↦ Real.exp (u t)) =
      fun t : ℝ ↦ Real.exp (u 0) * NormedSpace.exp (u t - u 0) := by
    ext t
    rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, add_sub_cancel]
  rw [heq]
  exact (analyticAt_const (v := Real.exp (u 0))).mul hcomp

private lemma taylorSeries_degMGF_one {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (lam : ℝ) :
    TauCeti.taylorSeries (degMGF P (fun _ ↦ 1) lam) 0 = PowerSeries.degExp lam 1 := by
  have hdeg_ev : degMGF P (fun _ ↦ 1) lam =ᶠ[𝓝 0] Real.degenerateExp lam 1 := by
    refine (degMGF_eventuallyEq_integral_degenerateExp P (fun _ ↦ 1) lam).trans ?_
    filter_upwards with t
    simp
  have hfp : HasFPowerSeriesAt (Real.degenerateExp lam 1)
      (FormalMultilinearSeries.ofScalars ℝ
        (fun n ↦ PowerSeries.coeff n (PowerSeries.degExp lam 1))) 0 := by
    rw [hasFPowerSeriesAt_iff]
    have hcont : Continuous (fun t : ℝ ↦ |lam * t|) := by fun_prop
    have hlt0 : Filter.Tendsto (fun t : ℝ ↦ |lam * t|) (𝓝 0) (𝓝 0) := by
      simpa using hcont.tendsto 0
    filter_upwards [hlt0.eventually (Iio_mem_nhds zero_lt_one)] with t ht
    refine (Real.hasSum_degenerateExp (lam := lam) (x := 1) ht).congr_fun
      (fun n ↦ ?_) |>.trans_eq (by simp)
    rw [smul_eq_mul, FormalMultilinearSeries.coeff_ofScalars, PowerSeries.coeff_degExp,
      Algebra.smul_def, eq_ratCast]
    push_cast
    ring
  rw [TauCeti.taylorSeries_congr hdeg_ev]
  ext n
  rw [hfp.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars]

private lemma powerSeries_degExp_pow_nat (lam : ℝ) (r : ℕ) :
    PowerSeries.degExp lam 1 ^ r = PowerSeries.degExp lam (r : ℝ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, ih, ← PowerSeries.degExp_add, Nat.cast_succ]

private lemma eventually_one_add_mul_pos (lam : ℝ) :
    ∃ δ > 0, ∀ t : ℝ, |t| < δ → 0 < 1 + lam * t := by
  have hcont : Continuous (fun t : ℝ ↦ (1 : ℝ) + lam * t) := by fun_prop
  have ht1 : Filter.Tendsto (fun t : ℝ ↦ (1 : ℝ) + lam * t) (𝓝 0) (𝓝 1) := by
    simpa using hcont.tendsto 0
  obtain ⟨δ, hδ, hpos⟩ :=
    Metric.eventually_nhds_iff.mp (ht1.eventually (Ioi_mem_nhds zero_lt_one))
  exact ⟨δ, hδ, fun t ht ↦ hpos (by simpa [Real.dist_eq] using ht)⟩

/-! ### Probabilistic degenerate Stirling numbers of the second kind -/

section ProbDegStirlingSecond

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → ℝ)

/-- The probabilistic degenerate Stirling number of the second kind $S_{2, \lambda}^Y(n, k)$
associated with a random variable $Y$ under $P$, defined via the formal exponential generating
series $\frac{1}{k!}(\mathbb{E}[e_\lambda^Y(t)] - 1)^k =
\sum_{n=k}^{\infty} S_{2, \lambda}^Y(n, k) \frac{t^n}{n!}$. -/
noncomputable def probDegStirlingSecond (lam : ℝ) (n k : ℕ) : ℝ :=
  (n.factorial : ℝ) * PowerSeries.coeff n
    (((k.factorial : ℝ)⁻¹ : ℝ) •
      (TauCeti.taylorSeries (degMGF P Y lam) 0 - 1) ^ k)

/-- Definitional unfolding of `probDegStirlingSecond`. -/
theorem probDegStirlingSecond_def (lam : ℝ) (n k : ℕ) :
    probDegStirlingSecond P Y lam n k =
      (n.factorial : ℝ) * PowerSeries.coeff n
        (((k.factorial : ℝ)⁻¹ : ℝ) •
          (TauCeti.taylorSeries (degMGF P Y lam) 0 - 1) ^ k) :=
  rfl

/-- Formal exponential generating series of `probDegStirlingSecond`:
$\frac{1}{k!}(\mathrm{taylorSeries}(\mathrm{degMGF}(P, Y, \lambda), 0) - 1)^k =
\sum_{n=0}^{\infty} S_{2, \lambda}^Y(n, k) \frac{X^n}{n!}$. -/
theorem powerSeries_probDegStirlingSecond (lam : ℝ) (k : ℕ) :
    (((k.factorial : ℝ)⁻¹ : ℝ) •
        (TauCeti.taylorSeries (degMGF P Y lam) 0 - 1) ^ k) =
      PowerSeries.mk fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ * probDegStirlingSecond P Y lam n k := by
  ext n
  rw [PowerSeries.coeff_mk, probDegStirlingSecond_def]
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  exact (inv_mul_cancel_left₀ hn0 _).symm

/-- Vanishing of $S_{2, \lambda}^Y(n, k)$ when $n < k$ under any probability measure. -/
theorem probDegStirlingSecond_eq_zero_of_lt [IsProbabilityMeasure P] (lam : ℝ)
    {n k : ℕ} (hnk : n < k) :
    probDegStirlingSecond P Y lam n k = 0 := by
  rw [probDegStirlingSecond_def, PowerSeries.coeff_smul,
    coeff_pow_eq_zero_of_constantCoeff_zero
      (constantCoeff_taylorSeries_degMGF_sub_one P Y lam) k n hnk,
    smul_zero, mul_zero]

@[simp, grind =] theorem probDegStirlingSecond_zero_zero (lam : ℝ) :
    probDegStirlingSecond P Y lam 0 0 = 1 := by
  simp [probDegStirlingSecond_def]

@[simp, grind =] theorem probDegStirlingSecond_zero_succ [IsProbabilityMeasure P]
    (lam : ℝ) (k : ℕ) :
    probDegStirlingSecond P Y lam 0 (k + 1) = 0 :=
  probDegStirlingSecond_eq_zero_of_lt P Y lam (Nat.zero_lt_succ k)

@[simp, grind =] theorem probDegStirlingSecond_succ_zero (lam : ℝ) (n : ℕ) :
    probDegStirlingSecond P Y lam (n + 1) 0 = 0 := by
  simp [probDegStirlingSecond_def]

@[simp, grind =] theorem probDegStirlingSecond_one [IsProbabilityMeasure P]
    (lam : ℝ) (n k : ℕ) :
    probDegStirlingSecond P (fun _ ↦ 1) lam n k = degenerateStirlingSecond lam n k := by
  rw [probDegStirlingSecond_def, taylorSeries_degMGF_one,
    PowerSeries.degExp_one_sub_one_pow (R := ℝ) lam k, smul_smul]
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [inv_mul_cancel₀ hk0, one_smul, PowerSeries.coeff_degStirlingSecondPow, eq_ratCast]
  push_cast
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hn0]

/-- Convergent real exponential generating series for $S_{2, \lambda}^Y(n, k)$:
$\sum_{n=0}^{\infty} S_{2, \lambda}^Y(n, k) \frac{t^n}{n!} =
\frac{1}{k!} \bigl(\mathrm{degMGF}(P, Y, \lambda, t) - 1\bigr)^k$
in a neighborhood of $t = 0$. -/
theorem hasSum_probDegStirlingSecond {P : Measure Ω} {Y : Ω → ℝ}
    (hY : 0 ∈ interior (ProbabilityTheory.integrableExpSet Y P)) (lam : ℝ) (k : ℕ) :
    ∃ δ > 0, ∀ t : ℝ, |t| < δ →
      HasSum
        (fun n : ℕ ↦ probDegStirlingSecond P Y lam n k * (t ^ n / (n.factorial : ℝ)))
        ((k.factorial : ℝ)⁻¹ * (degMGF P Y lam t - 1) ^ k) := by
  let f : ℝ → ℝ := fun t ↦ (k.factorial : ℝ)⁻¹ * (degMGF P Y lam t - 1) ^ k
  have hf_an : AnalyticAt ℝ f 0 :=
    (analyticAt_const (v := (k.factorial : ℝ)⁻¹)).mul
      (((analyticAt_degMGF_zero hY lam).sub (analyticAt_const (v := (1 : ℝ)))).pow k)
  have hf_ts : TauCeti.taylorSeries f 0 =
      (((k.factorial : ℝ)⁻¹ : ℝ) •
        (TauCeti.taylorSeries (degMGF P Y lam) 0 - 1) ^ k) :=
    taylorSeries_const_mul_degMGF_sub_one_pow hY (k.factorial : ℝ)⁻¹ lam k
  obtain ⟨δ, hδ, hsum⟩ := exists_pos_forall_hasSum_of_analyticAt_zero hf_an
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  refine (hsum t ht).congr_fun fun n ↦ ?_
  rw [iteratedDeriv_zero_eq_factorial_mul_coeff_taylorSeries hf_an n, hf_ts,
    ← probDegStirlingSecond_def]

/-- Expectation form of the convergent generating series for $S_{2, \lambda}^Y(n, k)$:
$\sum_{n=0}^{\infty} S_{2, \lambda}^Y(n, k) \frac{t^n}{n!} =
\frac{1}{k!} \bigl(\mathbb{E}[e_\lambda^Y(t)] - 1\bigr)^k$
for all sufficiently small $|t|$. -/
theorem hasSum_probDegStirlingSecond_integral {P : Measure Ω} {Y : Ω → ℝ}
    (hY : 0 ∈ interior (ProbabilityTheory.integrableExpSet Y P)) (lam : ℝ) (k : ℕ) :
    ∃ δ > 0, ∀ t : ℝ, |t| < δ →
      HasSum
        (fun n : ℕ ↦ probDegStirlingSecond P Y lam n k * (t ^ n / (n.factorial : ℝ)))
        ((k.factorial : ℝ)⁻¹ * ((∫ ω, Real.degenerateExp lam (Y ω) t ∂P) - 1) ^ k) := by
  obtain ⟨δ₁, hδ₁, hsum⟩ := hasSum_probDegStirlingSecond hY lam k
  obtain ⟨δ₂, hδ₂, hpos⟩ := eventually_one_add_mul_pos lam
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht ↦ ?_⟩
  rw [← degMGF_eq_integral_degenerateExp P Y (hpos t (lt_of_lt_of_le ht (min_le_right _ _)))]
  exact hsum t (lt_of_lt_of_le ht (min_le_left _ _))

/-- Alternating-difference expectation formula for $S_{2, \lambda}^Y(n, k)$:
$S_{2, \lambda}^Y(n, k) =
\frac{1}{k!} \sum_{j=0}^{k} \binom{k}{j} (-1)^{k - j}\, \mathbb{E}[(S_j)_{n, \lambda}]$
for any sequence $(Y_j)$ of mutually independent copies of $Y$. -/
theorem probDegStirlingSecond_eq_sum_expectation {P : Measure Ω}
    {Y : Ω → ℝ} (hY : 0 ∈ interior (ProbabilityTheory.integrableExpSet Y P))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Yseq : ℕ → Ω' → ℝ} (hindep : ProbabilityTheory.iIndepFun Yseq P')
    (hident : ∀ j : ℕ, ProbabilityTheory.IdentDistrib (Yseq j) Y P' P)
    (lam : ℝ) (n k : ℕ) :
    probDegStirlingSecond P Y lam n k =
      (k.factorial : ℝ)⁻¹ * ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) *
          ∫ ω', degenerateDescFactorial lam (partialSum Yseq j ω') n ∂P' := by
  let M : ℝ⟦X⟧ := TauCeti.taylorSeries (degMGF P Y lam) 0
  have hbin : (M - 1) ^ k = ∑ j ∈ Finset.range (k + 1),
      ((k.choose j : ℝ) * (-1 : ℝ) ^ (k - j)) • M ^ j := by
    rw [sub_eq_add_neg, (Commute.all M (-1)).add_pow k]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← neg_one_smul ℝ (1 : ℝ⟦X⟧), smul_pow, smul_eq_C_mul_powerSeries,
      smul_eq_C_mul_powerSeries, ← map_natCast (PowerSeries.C (R := ℝ)), map_mul, map_pow]
    ring
  have hMj : ∀ j : ℕ, (n.factorial : ℝ) * PowerSeries.coeff n (M ^ j) =
      ∫ ω', degenerateDescFactorial lam (partialSum Yseq j ω') n ∂P' := fun j ↦ by
    have hpow : M ^ j = TauCeti.taylorSeries (degMGF P' (partialSum Yseq j) lam) 0 := by
      have hfn : (fun t : ℝ ↦ degMGF P Y lam t ^ j) = degMGF P' (partialSum Yseq j) lam := by
        ext t
        exact (degMGF_partialSum P Y P' hindep hident j lam t).symm
      rw [← TauCeti.taylorSeries_pow (analyticAt_degMGF_zero hY lam) j]
      exact congrArg (fun f ↦ TauCeti.taylorSeries f 0) hfn
    rw [hpow,
      taylorSeries_degMGF_zero (mem_interior_integrableExpSet_partialSum hY hindep hident j),
      PowerSeries.coeff_mk]
    have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    exact mul_div_cancel₀ _ hn0
  rw [probDegStirlingSecond_def, PowerSeries.coeff_smul, smul_eq_mul, hbin, map_sum]
  simp_rw [Finset.mul_sum, PowerSeries.coeff_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hstep :
      (n.factorial : ℝ) * ((k.factorial : ℝ)⁻¹ *
          ((k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) * PowerSeries.coeff n (M ^ j))) =
        (k.factorial : ℝ)⁻¹ * ((k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) *
          ((n.factorial : ℝ) * PowerSeries.coeff n (M ^ j))) := by
    ring
  rw [hstep, hMj j]

/-- Canonical product-measure alternating-difference expectation formula for
$S_{2, \lambda}^Y(n, k)$ over `Measure.infinitePi`. -/
theorem probDegStirlingSecond_eq_sum_expectation_pi {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY : 0 ∈ interior (ProbabilityTheory.integrableExpSet Y P))
    (lam : ℝ) (n k : ℕ) :
    probDegStirlingSecond P Y lam n k =
      (k.factorial : ℝ)⁻¹ * ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) *
          ∫ ω', degenerateDescFactorial lam (partialSum iidCoord j ω') n
            ∂iidProductMeasure P
              (ProbabilityTheory.aemeasurable_of_mem_interior_integrableExpSet hY) := by
  have hmeas := ProbabilityTheory.aemeasurable_of_mem_interior_integrableExpSet hY
  have : IsProbabilityMeasure (iidProductMeasure P hmeas) :=
    isProbabilityMeasure_iidProductMeasure P hmeas
  exact probDegStirlingSecond_eq_sum_expectation hY
    (iIndepFun_iidCoord P hmeas) (identDistrib_iidCoord P hmeas) lam n k

end ProbDegStirlingSecond

/-! ### Probabilistic degenerate Bell polynomials -/

section ProbDegBell

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → ℝ)

/-- The probabilistic degenerate Bell polynomial $\mathrm{Bel}_{n, \lambda}^Y(x)$ associated
with a random variable $Y$ under $P$, defined via the formal exponential generating series
$\exp\bigl(x (\mathbb{E}[e_\lambda^Y(t)] - 1)\bigr) =
\sum_{n=0}^{\infty} \mathrm{Bel}_{n, \lambda}^Y(x) \frac{t^n}{n!}$. -/
noncomputable def probDegBellPoly (lam x : ℝ) (n : ℕ) : ℝ :=
  (n.factorial : ℝ) * PowerSeries.coeff n
    ((PowerSeries.exp ℝ).subst
      (PowerSeries.C x * (TauCeti.taylorSeries (degMGF P Y lam) 0 - 1)))

/-- Definitional unfolding of `probDegBellPoly`. -/
theorem probDegBellPoly_def (lam x : ℝ) (n : ℕ) :
    probDegBellPoly P Y lam x n =
      (n.factorial : ℝ) * PowerSeries.coeff n
        ((PowerSeries.exp ℝ).subst
          (PowerSeries.C x * (TauCeti.taylorSeries (degMGF P Y lam) 0 - 1))) :=
  rfl

/-- The $n$-th probabilistic degenerate Bell number
$\mathrm{Bel}_{n, \lambda}^Y = \mathrm{Bel}_{n, \lambda}^Y(1)$ associated with $Y$ under $P$. -/
noncomputable def probDegBellNumber (lam : ℝ) (n : ℕ) : ℝ :=
  probDegBellPoly P Y lam 1 n

/-- Definitional unfolding of `probDegBellNumber`. -/
theorem probDegBellNumber_def (lam : ℝ) (n : ℕ) :
    probDegBellNumber P Y lam n = probDegBellPoly P Y lam 1 n :=
  rfl

/-- Expansion of $\mathrm{Bel}_{n, \lambda}^Y(x)$ in terms of $S_{2, \lambda}^Y(n, k)$:
$\mathrm{Bel}_{n, \lambda}^Y(x) = \sum_{k=0}^{n} S_{2, \lambda}^Y(n, k)\, x^k$. -/
theorem probDegBellPoly_eq_sum [IsProbabilityMeasure P] (lam x : ℝ) (n : ℕ) :
    probDegBellPoly P Y lam x n =
      ∑ k ∈ Finset.range (n + 1), probDegStirlingSecond P Y lam n k * x ^ k := by
  let U : ℝ⟦X⟧ := TauCeti.taylorSeries (degMGF P Y lam) 0 - 1
  let q : ℝ⟦X⟧ := PowerSeries.C x * U
  have hU0 : PowerSeries.constantCoeff U = 0 := constantCoeff_taylorSeries_degMGF_sub_one P Y lam
  have hq0 : PowerSeries.constantCoeff q = 0 := by
    simp [q, hU0]
  rw [probDegBellPoly_def,
    PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hq0),
    finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1)), Finset.mul_sum]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hqk : q ^ k = PowerSeries.C (x ^ k) * U ^ k := by
      simp only [q, mul_pow, ← map_pow]
    rw [smul_eq_mul, PowerSeries.coeff_exp, eq_ratCast, hqk, PowerSeries.coeff_C_mul,
      probDegStirlingSecond_def, PowerSeries.coeff_smul, smul_eq_mul]
    push_cast
    ring
  · intro k hk
    rw [Function.mem_support, ne_eq] at hk
    by_contra hmem
    simp only [Finset.mem_coe, Finset.mem_range, not_lt] at hmem
    have hqk := coeff_pow_eq_zero_of_constantCoeff_zero hq0 k n (Nat.lt_of_succ_le hmem)
    exact hk (by simp [hqk])

/-- Formal exponential generating series of `probDegBellPoly`:
$\exp\bigl(x(\mathrm{taylorSeries}(\mathrm{degMGF}(P, Y, \lambda), 0) - 1)\bigr) =
\sum_{n=0}^{\infty} \mathrm{Bel}_{n, \lambda}^Y(x) \frac{X^n}{n!}$. -/
theorem powerSeries_probDegBellPoly (lam x : ℝ) :
    (PowerSeries.exp ℝ).subst
        (PowerSeries.C x * (TauCeti.taylorSeries (degMGF P Y lam) 0 - 1)) =
      PowerSeries.mk fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ * probDegBellPoly P Y lam x n := by
  ext n
  rw [PowerSeries.coeff_mk, probDegBellPoly_def]
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  exact (inv_mul_cancel_left₀ hn0 _).symm

@[simp, grind =] theorem probDegBellPoly_zero [IsProbabilityMeasure P] (lam x : ℝ) :
    probDegBellPoly P Y lam x 0 = 1 := by
  simp [probDegBellPoly_eq_sum]

@[simp, grind =] theorem probDegBellPoly_zero_right [IsProbabilityMeasure P] (lam : ℝ) (n : ℕ) :
    probDegBellPoly P Y lam 0 n = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [ite_eq_right (Nat.succ_ne_zero n), probDegBellPoly_eq_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    cases k <;> simp

@[simp, grind =] theorem probDegBellPoly_one [IsProbabilityMeasure P]
    (lam x : ℝ) (n : ℕ) :
    probDegBellPoly P (fun _ ↦ 1) lam x n = degenerateBellPoly lam x n := by
  rw [probDegBellPoly_def, taylorSeries_degMGF_one,
    PowerSeries.exp_C_mul_degExp_sub_one (R := ℝ) lam x, PowerSeries.coeff_mk, eq_ratCast]
  push_cast
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hn0]

/-- Convergent real exponential generating series for $\mathrm{Bel}_{n, \lambda}^Y(x)$:
$\sum_{n=0}^{\infty} \mathrm{Bel}_{n, \lambda}^Y(x) \frac{t^n}{n!} =
\exp\bigl(x(\mathrm{degMGF}(P, Y, \lambda, t) - 1)\bigr)$
in a neighborhood of $t = 0$. -/
theorem hasSum_probDegBellPoly {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ}
    (hY : 0 ∈ interior (ProbabilityTheory.integrableExpSet Y P)) (lam x : ℝ) :
    ∃ δ > 0, ∀ t : ℝ, |t| < δ →
      HasSum (fun n : ℕ ↦ probDegBellPoly P Y lam x n * (t ^ n / (n.factorial : ℝ)))
        (Real.exp (x * (degMGF P Y lam t - 1))) := by
  let u : ℝ → ℝ := fun t ↦ x * (degMGF P Y lam t - 1)
  have hu_an : AnalyticAt ℝ u 0 :=
    (analyticAt_const (v := x)).mul
      ((analyticAt_degMGF_zero hY lam).sub (analyticAt_const (v := (1 : ℝ))))
  have hu0 : u 0 = 0 := by simp [u]
  have hu_ts : TauCeti.taylorSeries u 0 =
      PowerSeries.C x * (TauCeti.taylorSeries (degMGF P Y lam) 0 - 1) := by
    have hu_eq : u = fun t : ℝ ↦ x * (degMGF P Y lam t - 1) ^ 1 := by
      ext t
      ring
    rw [hu_eq, taylorSeries_const_mul_degMGF_sub_one_pow hY x lam 1, pow_one,
      smul_eq_C_mul_powerSeries]
  have hf_an : AnalyticAt ℝ (fun t ↦ Real.exp (u t)) 0 := analyticAt_real_exp_comp hu_an
  obtain ⟨δ, hδ, hsum⟩ := exists_pos_forall_hasSum_of_analyticAt_zero hf_an
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  refine (hsum t ht).congr_fun fun n ↦ ?_
  rw [iteratedDeriv_zero_eq_factorial_mul_coeff_taylorSeries hf_an n,
    taylorSeries_exp_comp_of_eq_zero hu_an hu0, hu_ts, ← probDegBellPoly_def]

/-- Expectation form of the convergent generating series for $\mathrm{Bel}_{n, \lambda}^Y(x)$:
$\sum_{n=0}^{\infty} \mathrm{Bel}_{n, \lambda}^Y(x) \frac{t^n}{n!} =
\exp\bigl(x(\mathbb{E}[e_\lambda^Y(t)] - 1)\bigr)$
for all sufficiently small $|t|$. -/
theorem hasSum_probDegBellPoly_integral {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ}
    (hY : 0 ∈ interior (ProbabilityTheory.integrableExpSet Y P)) (lam x : ℝ) :
    ∃ δ > 0, ∀ t : ℝ, |t| < δ →
      HasSum (fun n : ℕ ↦ probDegBellPoly P Y lam x n * (t ^ n / (n.factorial : ℝ)))
        (Real.exp (x * ((∫ ω, Real.degenerateExp lam (Y ω) t ∂P) - 1))) := by
  obtain ⟨δ₁, hδ₁, hsum⟩ := hasSum_probDegBellPoly hY lam x
  obtain ⟨δ₂, hδ₂, hpos⟩ := eventually_one_add_mul_pos lam
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht ↦ ?_⟩
  rw [← degMGF_eq_integral_degenerateExp P Y (hpos t (lt_of_lt_of_le ht (min_le_right _ _)))]
  exact hsum t (lt_of_lt_of_le ht (min_le_left _ _))

end ProbDegBell

/-! ### Probabilistic degenerate $r$-Stirling numbers of the second kind -/

section ProbDegRStirlingSecond

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → ℝ)

/-- Shifted probabilistic degenerate $r$-Stirling number of the second kind
$S_{2, \lambda}^{(r, Y)}(n + r, k + r)$ associated with a random variable $Y$ under $P$,
defined via the formal exponential generating series
$\frac{1}{k!}(\mathbb{E}[e_\lambda^Y(t)] - 1)^k (\mathbb{E}[e_\lambda^Y(t)])^r =
\sum_{n=k}^{\infty} S_{2, \lambda}^{(r, Y)}(n + r, k + r) \frac{t^n}{n!}$. -/
noncomputable def probDegRStirlingSecondAux (lam : ℝ) (r n k : ℕ) : ℝ :=
  (n.factorial : ℝ) * PowerSeries.coeff n
    (((k.factorial : ℝ)⁻¹ : ℝ) •
      (TauCeti.taylorSeries (degMGF P Y lam) 0 - 1) ^ k *
        TauCeti.taylorSeries (degMGF P Y lam) 0 ^ r)

/-- Definitional unfolding of `probDegRStirlingSecondAux`. -/
theorem probDegRStirlingSecondAux_def (lam : ℝ) (r n k : ℕ) :
    probDegRStirlingSecondAux P Y lam r n k =
      (n.factorial : ℝ) * PowerSeries.coeff n
        (((k.factorial : ℝ)⁻¹ : ℝ) •
          (TauCeti.taylorSeries (degMGF P Y lam) 0 - 1) ^ k *
            TauCeti.taylorSeries (degMGF P Y lam) 0 ^ r) :=
  rfl

/-- Unshifted probabilistic degenerate $r$-Stirling number of the second kind
$S_{2, \lambda}^{(r, Y)}(n, k)$ associated with a random variable $Y$ under $P$, vanishing when
$n < r$ or $k < r$. -/
noncomputable def probDegRStirlingSecond (lam : ℝ) (r n k : ℕ) : ℝ :=
  if r ≤ n ∧ r ≤ k then probDegRStirlingSecondAux P Y lam r (n - r) (k - r) else 0

/-- Definitional unfolding of `probDegRStirlingSecond`. -/
theorem probDegRStirlingSecond_def (lam : ℝ) (r n k : ℕ) :
    probDegRStirlingSecond P Y lam r n k =
      if r ≤ n ∧ r ≤ k then probDegRStirlingSecondAux P Y lam r (n - r) (k - r) else 0 :=
  rfl

@[simp, grind =] theorem probDegRStirlingSecond_add_add (lam : ℝ) (r n k : ℕ) :
    probDegRStirlingSecond P Y lam r (n + r) (k + r) =
      probDegRStirlingSecondAux P Y lam r n k := by
  rw [probDegRStirlingSecond_def]
  split_ifs with h
  · rw [Nat.add_sub_cancel, Nat.add_sub_cancel]
  · exact absurd ⟨Nat.le_add_left r n, Nat.le_add_left r k⟩ h

/-- Vanishing of $S_{2, \lambda}^{(r, Y)}(n + r, k + r)$ when $n < k$ under any probability
measure. -/
theorem probDegRStirlingSecondAux_eq_zero_of_lt [IsProbabilityMeasure P] (lam : ℝ) (r : ℕ)
    {n k : ℕ} (hnk : n < k) :
    probDegRStirlingSecondAux P Y lam r n k = 0 := by
  rw [probDegRStirlingSecondAux_def, smul_mul_assoc, PowerSeries.coeff_smul,
    coeff_pow_mul_eq_zero_of_constantCoeff_zero
      (constantCoeff_taylorSeries_degMGF_sub_one P Y lam) hnk,
    smul_zero, mul_zero]

/-- Vanishing of $S_{2, \lambda}^{(r, Y)}(n, k)$ when $n < r$. -/
theorem probDegRStirlingSecond_eq_zero_of_lt_left (lam : ℝ) {r n k : ℕ} (hnr : n < r) :
    probDegRStirlingSecond P Y lam r n k = 0 := by
  rw [probDegRStirlingSecond_def]
  split_ifs with h
  · exact absurd h.1 (Nat.not_le_of_gt hnr)
  · rfl

/-- Vanishing of $S_{2, \lambda}^{(r, Y)}(n, k)$ when $k < r$. -/
theorem probDegRStirlingSecond_eq_zero_of_lt_right (lam : ℝ) {r n k : ℕ} (hkr : k < r) :
    probDegRStirlingSecond P Y lam r n k = 0 := by
  rw [probDegRStirlingSecond_def]
  split_ifs with h
  · exact absurd h.2 (Nat.not_le_of_gt hkr)
  · rfl

/-- Vanishing of $S_{2, \lambda}^{(r, Y)}(n, k)$ above the diagonal ($n < k$). -/
theorem probDegRStirlingSecond_eq_zero_of_lt [IsProbabilityMeasure P] (lam : ℝ) (r : ℕ)
    {n k : ℕ} (hnk : n < k) :
    probDegRStirlingSecond P Y lam r n k = 0 := by
  rw [probDegRStirlingSecond_def]
  split_ifs with h
  · exact probDegRStirlingSecondAux_eq_zero_of_lt P Y lam r (by omega)
  · rfl

@[simp, grind =] theorem probDegRStirlingSecondAux_zero_left (lam : ℝ) (n k : ℕ) :
    probDegRStirlingSecondAux P Y lam 0 n k = probDegStirlingSecond P Y lam n k := by
  simp [probDegRStirlingSecondAux_def, probDegStirlingSecond_def]

@[simp, grind =] theorem probDegRStirlingSecond_zero_left (lam : ℝ) (n k : ℕ) :
    probDegRStirlingSecond P Y lam 0 n k = probDegStirlingSecond P Y lam n k := by
  simpa using probDegRStirlingSecond_add_add P Y lam 0 n k

@[simp, grind =] theorem probDegRStirlingSecondAux_zero_zero [IsProbabilityMeasure P]
    (lam : ℝ) (r : ℕ) :
    probDegRStirlingSecondAux P Y lam r 0 0 = 1 := by
  simp only [probDegRStirlingSecondAux_def, Nat.factorial_zero, Nat.cast_one, pow_zero, inv_one,
    one_smul, one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow,
    constantCoeff_taylorSeries_degMGF, one_pow]

@[simp, grind =] theorem probDegRStirlingSecondAux_zero_succ [IsProbabilityMeasure P]
    (lam : ℝ) (r k : ℕ) :
    probDegRStirlingSecondAux P Y lam r 0 (k + 1) = 0 :=
  probDegRStirlingSecondAux_eq_zero_of_lt P Y lam r (Nat.zero_lt_succ k)

@[simp, grind =] theorem probDegRStirlingSecondAux_one [IsProbabilityMeasure P]
    (lam : ℝ) (r n k : ℕ) :
    probDegRStirlingSecondAux P (fun _ ↦ 1) lam r n k =
      degenerateRStirlingSecondAux lam r n k := by
  rw [probDegRStirlingSecondAux_def, taylorSeries_degMGF_one, powerSeries_degExp_pow_nat,
    smul_mul_assoc,
    PaperLib.PowerSeries.degExp_one_sub_one_pow_mul_degExp (R := ℝ) lam r k, smul_smul]
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [inv_mul_cancel₀ hk0, one_smul, PaperLib.PowerSeries.degRStirlingSecondPow_def,
    PowerSeries.coeff_mk, eq_ratCast]
  push_cast
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hn0]

@[simp, grind =] theorem probDegRStirlingSecond_one [IsProbabilityMeasure P]
    (lam : ℝ) (r n k : ℕ) :
    probDegRStirlingSecond P (fun _ ↦ 1) lam r n k =
      degenerateRStirlingSecond lam r n k := by
  rw [probDegRStirlingSecond_def, degenerateRStirlingSecond_def]
  split_ifs
  · exact probDegRStirlingSecondAux_one P lam r (n - r) (k - r)
  · rfl

/-- Formal exponential generating series of $S_{2, \lambda}^{(r, Y)}(n + r, k + r)$:
$\frac{1}{k!}(M - 1)^k M^r =
\sum_{n=0}^{\infty} S_{2, \lambda}^{(r, Y)}(n + r, k + r) \frac{X^n}{n!}$. -/
theorem powerSeries_probDegRStirlingSecond (lam : ℝ) (r k : ℕ) :
    (((k.factorial : ℝ)⁻¹ : ℝ) •
        (TauCeti.taylorSeries (degMGF P Y lam) 0 - 1) ^ k *
          TauCeti.taylorSeries (degMGF P Y lam) 0 ^ r) =
      PowerSeries.mk fun n : ℕ ↦
        (n.factorial : ℝ)⁻¹ * probDegRStirlingSecond P Y lam r (n + r) (k + r) := by
  ext n
  rw [PowerSeries.coeff_mk, probDegRStirlingSecond_add_add, probDegRStirlingSecondAux_def]
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  exact (inv_mul_cancel_left₀ hn0 _).symm

/-- Convergent real exponential generating series for $S_{2, \lambda}^{(r, Y)}(n + r, k + r)$:
$\sum_{n=0}^{\infty} S_{2, \lambda}^{(r, Y)}(n + r, k + r) \frac{t^n}{n!} =
\frac{1}{k!} \bigl(\mathrm{degMGF}(P, Y, \lambda, t) - 1\bigr)^k
\bigl(\mathrm{degMGF}(P, Y, \lambda, t)\bigr)^r$
in a neighborhood of $t = 0$. -/
theorem hasSum_probDegRStirlingSecond {P : Measure Ω} {Y : Ω → ℝ}
    (hY : 0 ∈ interior (ProbabilityTheory.integrableExpSet Y P)) (lam : ℝ) (r k : ℕ) :
    ∃ δ > 0, ∀ t : ℝ, |t| < δ →
      HasSum
        (fun n : ℕ ↦
          probDegRStirlingSecond P Y lam r (n + r) (k + r) * (t ^ n / (n.factorial : ℝ)))
        ((k.factorial : ℝ)⁻¹ * (degMGF P Y lam t - 1) ^ k * degMGF P Y lam t ^ r) := by
  let g : ℝ → ℝ := fun t ↦ (k.factorial : ℝ)⁻¹ * (degMGF P Y lam t - 1) ^ k
  let h : ℝ → ℝ := fun t ↦ degMGF P Y lam t ^ r
  have hg_an : AnalyticAt ℝ g 0 :=
    (analyticAt_const (v := (k.factorial : ℝ)⁻¹)).mul
      (((analyticAt_degMGF_zero hY lam).sub (analyticAt_const (v := (1 : ℝ)))).pow k)
  have hh_an : AnalyticAt ℝ h 0 := (analyticAt_degMGF_zero hY lam).pow r
  have hf_an : AnalyticAt ℝ (g * h) 0 := hg_an.mul hh_an
  have hg_ts : TauCeti.taylorSeries g 0 =
      (((k.factorial : ℝ)⁻¹ : ℝ) •
        (TauCeti.taylorSeries (degMGF P Y lam) 0 - 1) ^ k) :=
    taylorSeries_const_mul_degMGF_sub_one_pow hY (k.factorial : ℝ)⁻¹ lam k
  have hh_ts : TauCeti.taylorSeries h 0 = TauCeti.taylorSeries (degMGF P Y lam) 0 ^ r :=
    TauCeti.taylorSeries_pow (analyticAt_degMGF_zero hY lam) r
  obtain ⟨δ, hδ, hsum⟩ := exists_pos_forall_hasSum_of_analyticAt_zero hf_an
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  refine (hsum t ht).congr_fun (fun n ↦ ?_) |>.trans_eq (by simp [g, h])
  rw [iteratedDeriv_zero_eq_factorial_mul_coeff_taylorSeries hf_an n,
    TauCeti.taylorSeries_mul hg_an hh_an, hg_ts, hh_ts, ← probDegRStirlingSecondAux_def,
    ← probDegRStirlingSecond_add_add]

/-- Partial-sum expectation form of the convergent generating series for
$S_{2, \lambda}^{(r, Y)}(n + r, k + r)$:
$\sum_{n=0}^{\infty} S_{2, \lambda}^{(r, Y)}(n + r, k + r) \frac{t^n}{n!} =
\frac{1}{k!} \bigl(\mathbb{E}[e_\lambda^Y(t)] - 1\bigr)^k \mathbb{E}[e_\lambda^{S_r}(t)]$
for all sufficiently small $|t|$ and any sequence $(Y_j)$ of mutually independent copies of $Y$.
-/
theorem hasSum_probDegRStirlingSecond_partialSum {P : Measure Ω} {Y : Ω → ℝ}
    (hY : 0 ∈ interior (ProbabilityTheory.integrableExpSet Y P))
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') {Yseq : ℕ → Ω' → ℝ}
    (hindep : ProbabilityTheory.iIndepFun Yseq P')
    (hident : ∀ j : ℕ, ProbabilityTheory.IdentDistrib (Yseq j) Y P' P)
    (lam : ℝ) (r k : ℕ) :
    ∃ δ > 0, ∀ t : ℝ, |t| < δ →
      HasSum
        (fun n : ℕ ↦
          probDegRStirlingSecond P Y lam r (n + r) (k + r) * (t ^ n / (n.factorial : ℝ)))
        ((k.factorial : ℝ)⁻¹ * ((∫ ω, Real.degenerateExp lam (Y ω) t ∂P) - 1) ^ k *
          ∫ ω', Real.degenerateExp lam (partialSum Yseq r ω') t ∂P') := by
  obtain ⟨δ₁, hδ₁, hsum⟩ := hasSum_probDegRStirlingSecond hY lam r k
  obtain ⟨δ₂, hδ₂, hpos⟩ := eventually_one_add_mul_pos lam
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht ↦ ?_⟩
  have hpos_t := hpos t (lt_of_lt_of_le ht (min_le_right _ _))
  rw [← degMGF_eq_integral_degenerateExp P Y hpos_t,
    ← degMGF_eq_integral_degenerateExp P' (partialSum Yseq r) hpos_t,
    degMGF_partialSum P Y P' hindep hident r lam t]
  exact hsum t (lt_of_lt_of_le ht (min_le_left _ _))

end ProbDegRStirlingSecond

/-! ### Probabilistic degenerate $r$-Bell polynomials -/

section ProbDegRBell

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → ℝ)

/-- The probabilistic degenerate $r$-Bell polynomial $\mathrm{Bel}_{n, \lambda}^{(r, Y)}(x)$
associated with a random variable $Y$ under $P$, defined via the formal exponential generating
series $\mathbb{E}[e_\lambda^{S_r}(t)] \exp\bigl(x (\mathbb{E}[e_\lambda^Y(t)] - 1)\bigr) =
\sum_{n=0}^{\infty} \mathrm{Bel}_{n, \lambda}^{(r, Y)}(x) \frac{t^n}{n!}$. -/
noncomputable def probDegRBellPoly (lam : ℝ) (r : ℕ) (x : ℝ) (n : ℕ) : ℝ :=
  (n.factorial : ℝ) * PowerSeries.coeff n
    (TauCeti.taylorSeries (degMGF P Y lam) 0 ^ r *
      (PowerSeries.exp ℝ).subst
        (PowerSeries.C x * (TauCeti.taylorSeries (degMGF P Y lam) 0 - 1)))

/-- Definitional unfolding of `probDegRBellPoly`. -/
theorem probDegRBellPoly_def (lam : ℝ) (r : ℕ) (x : ℝ) (n : ℕ) :
    probDegRBellPoly P Y lam r x n =
      (n.factorial : ℝ) * PowerSeries.coeff n
        (TauCeti.taylorSeries (degMGF P Y lam) 0 ^ r *
          (PowerSeries.exp ℝ).subst
            (PowerSeries.C x * (TauCeti.taylorSeries (degMGF P Y lam) 0 - 1))) :=
  rfl

/-- The $n$-th probabilistic degenerate $r$-Bell number
$\mathrm{Bel}_{n, \lambda}^{(r, Y)} = \mathrm{Bel}_{n, \lambda}^{(r, Y)}(1)$
associated with $Y$ under $P$. -/
noncomputable def probDegRBellNumber (lam : ℝ) (r n : ℕ) : ℝ :=
  probDegRBellPoly P Y lam r 1 n

/-- Definitional unfolding of `probDegRBellNumber`. -/
theorem probDegRBellNumber_def (lam : ℝ) (r n : ℕ) :
    probDegRBellNumber P Y lam r n = probDegRBellPoly P Y lam r 1 n :=
  rfl

/-- Formal exponential generating series of `probDegRBellPoly`:
$M^r \exp\bigl(x(M - 1)\bigr) =
\sum_{n=0}^{\infty} \mathrm{Bel}_{n, \lambda}^{(r, Y)}(x) \frac{X^n}{n!}$. -/
theorem powerSeries_probDegRBellPoly (lam : ℝ) (r : ℕ) (x : ℝ) :
    TauCeti.taylorSeries (degMGF P Y lam) 0 ^ r *
        (PowerSeries.exp ℝ).subst
          (PowerSeries.C x * (TauCeti.taylorSeries (degMGF P Y lam) 0 - 1)) =
      PowerSeries.mk fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ * probDegRBellPoly P Y lam r x n := by
  ext n
  rw [PowerSeries.coeff_mk, probDegRBellPoly_def]
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  exact (inv_mul_cancel_left₀ hn0 _).symm

@[simp, grind =] theorem probDegRBellPoly_zero_left (lam x : ℝ) (n : ℕ) :
    probDegRBellPoly P Y lam 0 x n = probDegBellPoly P Y lam x n := by
  simp [probDegRBellPoly_def, probDegBellPoly_def]

@[simp, grind =] theorem probDegRBellPoly_zero [IsProbabilityMeasure P] (lam : ℝ) (r : ℕ)
    (x : ℝ) :
    probDegRBellPoly P Y lam r x 0 = 1 := by
  let q : ℝ⟦X⟧ := PowerSeries.C x * (TauCeti.taylorSeries (degMGF P Y lam) 0 - 1)
  have hq0 : PowerSeries.constantCoeff q = 0 := by
    simp [q, constantCoeff_taylorSeries_degMGF_sub_one P Y lam]
  have hsub0 : PowerSeries.coeff 0 ((PowerSeries.exp ℝ).subst q) = 1 := by
    rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hq0),
      finsum_eq_sum_of_support_subset _ (s := Finset.range 1)]
    · simp
    · intro k hk
      rw [Function.mem_support, ne_eq] at hk
      by_contra hmem
      simp only [Finset.mem_coe, Finset.mem_range, Nat.lt_one_iff] at hmem
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, hq0, zero_pow hmem,
        smul_zero] at hk
      exact hk rfl
  rw [probDegRBellPoly_def, Nat.factorial_zero, Nat.cast_one, one_mul,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_one, Nat.sub_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    map_pow, constantCoeff_taylorSeries_degMGF P Y lam, one_pow, one_mul]
  exact hsub0

@[simp, grind =] theorem probDegRBellPoly_one [IsProbabilityMeasure P] (lam : ℝ) (r : ℕ)
    (x : ℝ) (n : ℕ) :
    probDegRBellPoly P (fun _ ↦ 1) lam r x n = degenerateRBellPoly lam r x n := by
  rw [probDegRBellPoly_def, taylorSeries_degMGF_one, powerSeries_degExp_pow_nat,
    PaperLib.PowerSeries.degExp_mul_exp_C_mul_degExp_sub_one (R := ℝ) lam r x,
    PowerSeries.coeff_mk, eq_ratCast]
  push_cast
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hn0]

/-- Convergent real exponential generating series for $\mathrm{Bel}_{n, \lambda}^{(r, Y)}(x)$:
$\sum_{n=0}^{\infty} \mathrm{Bel}_{n, \lambda}^{(r, Y)}(x) \frac{t^n}{n!} =
\bigl(\mathrm{degMGF}(P, Y, \lambda, t)\bigr)^r
\exp\bigl(x(\mathrm{degMGF}(P, Y, \lambda, t) - 1)\bigr)$
in a neighborhood of $t = 0$. -/
theorem hasSum_probDegRBellPoly {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ}
    (hY : 0 ∈ interior (ProbabilityTheory.integrableExpSet Y P)) (lam : ℝ) (r : ℕ) (x : ℝ) :
    ∃ δ > 0, ∀ t : ℝ, |t| < δ →
      HasSum (fun n : ℕ ↦ probDegRBellPoly P Y lam r x n * (t ^ n / (n.factorial : ℝ)))
        (degMGF P Y lam t ^ r * Real.exp (x * (degMGF P Y lam t - 1))) := by
  let g : ℝ → ℝ := fun t ↦ degMGF P Y lam t ^ r
  let u : ℝ → ℝ := fun t ↦ x * (degMGF P Y lam t - 1)
  have hg_an : AnalyticAt ℝ g 0 := (analyticAt_degMGF_zero hY lam).pow r
  have hu_an : AnalyticAt ℝ u 0 :=
    (analyticAt_const (v := x)).mul
      ((analyticAt_degMGF_zero hY lam).sub (analyticAt_const (v := (1 : ℝ))))
  have hu0 : u 0 = 0 := by simp [u]
  have hu_ts : TauCeti.taylorSeries u 0 =
      PowerSeries.C x * (TauCeti.taylorSeries (degMGF P Y lam) 0 - 1) := by
    have hu_eq : u = fun t : ℝ ↦ x * (degMGF P Y lam t - 1) ^ 1 := by
      ext t
      ring
    rw [hu_eq, taylorSeries_const_mul_degMGF_sub_one_pow hY x lam 1, pow_one,
      smul_eq_C_mul_powerSeries]
  have hexp_an : AnalyticAt ℝ (fun t ↦ Real.exp (u t)) 0 := analyticAt_real_exp_comp hu_an
  have hf_an : AnalyticAt ℝ (g * fun t ↦ Real.exp (u t)) 0 := hg_an.mul hexp_an
  obtain ⟨δ, hδ, hsum⟩ := exists_pos_forall_hasSum_of_analyticAt_zero hf_an
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  refine (hsum t ht).congr_fun (fun n ↦ ?_) |>.trans_eq (by simp [g, u])
  have hg_ts : TauCeti.taylorSeries g 0 = TauCeti.taylorSeries (degMGF P Y lam) 0 ^ r :=
    TauCeti.taylorSeries_pow (analyticAt_degMGF_zero hY lam) r
  rw [iteratedDeriv_zero_eq_factorial_mul_coeff_taylorSeries hf_an n,
    TauCeti.taylorSeries_mul hg_an hexp_an, hg_ts,
    taylorSeries_exp_comp_of_eq_zero hu_an hu0, hu_ts, ← probDegRBellPoly_def]

/-- Partial-sum expectation form of the convergent generating series for
$\mathrm{Bel}_{n, \lambda}^{(r, Y)}(x)$:
$\sum_{n=0}^{\infty} \mathrm{Bel}_{n, \lambda}^{(r, Y)}(x) \frac{t^n}{n!} =
\mathbb{E}[e_\lambda^{S_r}(t)] \exp\bigl(x(\mathbb{E}[e_\lambda^Y(t)] - 1)\bigr)$
for all sufficiently small $|t|$ and any sequence $(Y_j)$ of mutually independent copies of $Y$.
-/
theorem hasSum_probDegRBellPoly_partialSum {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY : 0 ∈ interior (ProbabilityTheory.integrableExpSet Y P))
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') {Yseq : ℕ → Ω' → ℝ}
    (hindep : ProbabilityTheory.iIndepFun Yseq P')
    (hident : ∀ j : ℕ, ProbabilityTheory.IdentDistrib (Yseq j) Y P' P)
    (lam : ℝ) (r : ℕ) (x : ℝ) :
    ∃ δ > 0, ∀ t : ℝ, |t| < δ →
      HasSum (fun n : ℕ ↦ probDegRBellPoly P Y lam r x n * (t ^ n / (n.factorial : ℝ)))
        ((∫ ω', Real.degenerateExp lam (partialSum Yseq r ω') t ∂P') *
          Real.exp (x * ((∫ ω, Real.degenerateExp lam (Y ω) t ∂P) - 1))) := by
  obtain ⟨δ₁, hδ₁, hsum⟩ := hasSum_probDegRBellPoly hY lam r x
  obtain ⟨δ₂, hδ₂, hpos⟩ := eventually_one_add_mul_pos lam
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht ↦ ?_⟩
  have hpos_t := hpos t (lt_of_lt_of_le ht (min_le_right _ _))
  rw [← degMGF_eq_integral_degenerateExp P Y hpos_t,
    ← degMGF_eq_integral_degenerateExp P' (partialSum Yseq r) hpos_t,
    degMGF_partialSum P Y P' hindep hident r lam t]
  exact hsum t (lt_of_lt_of_le ht (min_le_left _ _))

end ProbDegRBell

end Papers.arxiv_2405_13323
