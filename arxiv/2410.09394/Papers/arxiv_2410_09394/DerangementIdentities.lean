module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, "Probabilistic
   degenerate derangement polynomials", arXiv:2410.09394, https://arxiv.org/abs/2410.09394.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_09394.ProbabilisticDefs

/-!
# Identities and Recurrences for Probabilistic Degenerate Derangement Polynomials

Formal proofs of the recurrence relation, explicit finite-sum representations, and degenerate
Stirling / Fubini inversion identities for the probabilistic degenerate derangement polynomials
$d_{n, \lambda}^Y(x)$ and numbers $d_{n, \lambda}^Y$ from Section 2 of Kim and Kim
(`arXiv:2410.09394`).

## Main declarations

- `Papers.arxiv_2410_09394.theorem_2_1`,
  `Papers.arxiv_2410_09394.theorem_2_1_zero`: recurrence relation for $d_{n, \lambda}^Y(x)$
  (repaired from $d_{n-1}^Y(x)$ to $d_{n-1, \lambda}^Y(x)$) and its $x = 0$ specialization.
- `Papers.arxiv_2410_09394.theorem_2_2_left`,
  `Papers.arxiv_2410_09394.theorem_2_2_right`,
  `Papers.arxiv_2410_09394.theorem_2_2`: binomial convolution and shifted-moment explicit
  formulas for $d_{n, \lambda}^Y(x)$.
- `Papers.arxiv_2410_09394.theorem_2_3`: identity relating ${j \brace l}_\lambda$,
  $d_{l, \lambda}^Y(x)$, and $E[(x - Y)_{k, \lambda}]$.
- `Papers.arxiv_2410_09394.theorem_2_4`: identity relating $d_{l, \lambda}(x)$,
  ${n \brace l}_{Y, \lambda}$, and $F_{n - j, \lambda}^Y(1)$.
- `Papers.arxiv_2410_09394.theorem_2_5`: identity relating ${n \brace k}_{Y, \lambda}$,
  $E[(Y)_{n - m, \lambda}]$, and $d_{k, \lambda}(x)$.

## Source correspondence

- `main.tex`:
  - Theorem 2.1: `theorem_2_1`, `theorem_2_1_zero`
  - Theorem 2.2: `theorem_2_2_left`, `theorem_2_2_right`,
    `theorem_2_2`
  - Theorem 2.3: `theorem_2_3`
  - Theorem 2.4: `theorem_2_4`
  - Theorem 2.5: `theorem_2_5`

## Formalization Notes

- Case-1 typographical discrepancy in Theorem 2.1 (`main.tex`): the
  displayed statement writes $d_{n-1}^Y(x)$ (missing subscript $\lambda$) in place of
  $d_{n-1,\lambda}^Y(x)$, whereas the proof (`\eqref{16}`) and the $x = 0$ specialization both
  use $d_{n-1,\lambda}^Y$. Formalized in `theorem_2_1` with the repaired term
  `probDegDerangementPoly Y μ lam x (n - 1)`.
-/

public section

namespace Papers.arxiv_2410_09394

open Filter Finset Function MeasureTheory ProbabilityTheory Topology
open scoped PowerSeries

section AnalyticHelpers

private lemma hasFPowerSeriesAt_degenerateExp (lam x : ℝ) :
    HasFPowerSeriesAt (Real.degenerateExp lam x)
      (FormalMultilinearSeries.ofScalars ℝ
        fun n : ℕ ↦ degenerateDescFactorial lam x n / (n.factorial : ℝ)) 0 := by
  let r : ℝ := if lam = 0 then 1 else |lam|⁻¹
  have hr : 0 < r := by dsimp [r]; split_ifs <;> positivity
  refine hasFPowerSeriesAt_of_hasSum_ev hr fun t ht ↦ ?_
  have hlamt : |lam * t| < 1 := by
    dsimp [r] at ht; split_ifs at ht with hlam
    · simp [hlam]
    · rw [abs_mul]
      exact (mul_lt_mul_of_pos_left ht (abs_pos.mpr hlam)).trans_eq
        (mul_inv_cancel₀ (abs_ne_zero.mpr hlam))
  exact Real.hasSum_degenerateExp hlamt

private lemma analyticAt_degenerateExp (lam x : ℝ) :
    AnalyticAt ℝ (Real.degenerateExp lam x) 0 :=
  (hasFPowerSeriesAt_degenerateExp lam x).analyticAt

private lemma taylorSeries_degenerateExp (lam x : ℝ) :
    TauCeti.taylorSeries (Real.degenerateExp lam x) 0 =
      PowerSeries.mk fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ * degenerateDescFactorial lam x n := by
  have hp := hasFPowerSeriesAt_degenerateExp lam x
  ext n
  rw [hp.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars, PowerSeries.coeff_mk]
  ring

private lemma taylorSeries_degenerateExp_eq_degExp (lam x : ℝ) :
    TauCeti.taylorSeries (Real.degenerateExp lam x) 0 = PowerSeries.degExp lam x := by
  rw [taylorSeries_degenerateExp]
  ext n
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_degExp, Algebra.smul_def, eq_ratCast]
  simp

private lemma choose_eq_factorial_mul_inv {n k : ℕ} (hk : k ≤ n) :
    (n.factorial : ℝ) * ((k.factorial : ℝ)⁻¹ * ((n - k).factorial : ℝ)⁻¹) =
      (n.choose k : ℝ) := by
  have hfac : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) =
      (n.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnk0 : ((n - k).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  field_simp [hk0, hnk0]
  linarith

private lemma coeff_mul_egf_left (a b : ℕ → ℝ) (n : ℕ) :
    (n.factorial : ℝ) * PowerSeries.coeff n
        ((PowerSeries.mk fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ * a k) *
          (PowerSeries.mk fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ * b k)) =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * a k * b (n - k) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, ← choose_eq_factorial_mul_inv hkn]
  ring

private lemma coeff_mul_egf_right (a b : ℕ → ℝ) (n : ℕ) :
    (n.factorial : ℝ) * PowerSeries.coeff n
        ((PowerSeries.mk fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ * a k) *
          (PowerSeries.mk fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ * b k)) =
      ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * a (n - j) * b j := by
  rw [mul_comm (PowerSeries.mk fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ * a k), coeff_mul_egf_left]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma coeff_subst_one_sub_degenerateExp (lam : ℝ) (a : ℕ → ℝ) (n : ℕ) :
    PowerSeries.coeff n
        ((PowerSeries.mk fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ * a k).subst
          (TauCeti.taylorSeries (fun t : ℝ ↦ 1 - Real.degenerateExp lam 1 t) 0)) =
      (n.factorial : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1),
        degenerateStirlingSecond lam n k * (-1 : ℝ) ^ k * a k := by
  let u : ℝ → ℝ := fun t ↦ 1 - Real.degenerateExp lam 1 t
  have hu_ts : TauCeti.taylorSeries u 0 = -(PowerSeries.degExp lam 1 - 1) := by
    have hsub : u = (fun _ : ℝ ↦ (1 : ℝ)) - Real.degenerateExp lam 1 := rfl
    rw [hsub, TauCeti.taylorSeries_sub analyticAt_const (analyticAt_degenerateExp lam 1),
      TauCeti.taylorSeries_const, map_one, taylorSeries_degenerateExp_eq_degExp, neg_sub]
  have hu0 : PowerSeries.constantCoeff (TauCeti.taylorSeries u 0) = 0 := by
    rw [hu_ts, map_neg, map_sub, PowerSeries.constantCoeff_degExp, map_one, sub_self, neg_zero]
  have hsub : PowerSeries.HasSubst (TauCeti.taylorSeries u 0) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hu0
  have hfin : (fun k : ℕ ↦ PowerSeries.coeff k (PowerSeries.mk fun m ↦ (m.factorial : ℝ)⁻¹ * a m) •
      PowerSeries.coeff n (TauCeti.taylorSeries u 0 ^ k)).support ⊆
      (Finset.range (n + 1) : Set ℕ) := by
    intro k hk
    rw [Function.mem_support] at hk
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hnot
    apply hk
    rw [PowerSeries.coeff_of_lt_order n
      (lt_of_lt_of_le (by exact_mod_cast Nat.le_of_not_lt hnot)
        (PowerSeries.le_order_pow_of_constantCoeff_eq_zero k hu0)),
      smul_zero]
  rw [PowerSeries.coeff_subst' hsub, finsum_eq_sum_of_support_subset _ hfin, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hpow : TauCeti.taylorSeries u 0 ^ k =
      ((-1 : ℝ) ^ k * (k.factorial : ℝ)) • PowerSeries.degStirlingSecondPow ℝ lam k := by
    rw [hu_ts, neg_pow,
      show ((-1 : ℝ⟦X⟧) ^ k) = ((-1 : ℝ) ^ k) • (1 : ℝ⟦X⟧) by
        rw [Algebra.smul_def]; simp,
      PowerSeries.degExp_one_sub_one_pow, smul_mul_assoc, one_mul, smul_smul]
  rw [PowerSeries.coeff_mk, smul_eq_mul, hpow, PowerSeries.coeff_smul, smul_eq_mul,
    PowerSeries.coeff_degStirlingSecondPow]
  simp only [one_div, map_inv₀, map_natCast]
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hk0]

end AnalyticHelpers

/-! ### Recurrence, explicit formulas, and Stirling identities (Theorems 2.1–2.3) -/

section DerangementIdentitiesUnnormalized

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Y : Ω → ℝ}

/-- Recurrence relation for the probabilistic degenerate derangement polynomials:
for every $n \in \mathbb{N}$,
$$E[(x - Y)_{n, \lambda}] = d_{n, \lambda}^Y(x) - n\, d_{n-1, \lambda}^Y(x),$$
where the $n = 0$ trailing term vanishes via the factor $(n : \mathbb{R}) = 0$. -/
theorem theorem_2_1 (hY : (0 : ℝ) ∈ interior (integrableExpSet Y μ)) (lam x : ℝ) (n : ℕ) :
    ∫ ω, degenerateDescFactorial lam (x - Y ω) n ∂μ =
      probDegDerangementPoly Y μ lam x n -
        (n : ℝ) * probDegDerangementPoly Y μ lam x (n - 1) := by
  let f : ℝ → ℝ := fun t ↦ (1 - t)⁻¹ * ∫ ω, Real.degenerateExp lam (x - Y ω) t ∂μ
  let g : ℝ → ℝ := fun t ↦ ∫ ω, Real.degenerateExp lam (x - Y ω) t ∂μ
  have hf : AnalyticAt ℝ f 0 := analyticAt_probDegDerangementEGF hY lam x
  have h1sub : AnalyticAt ℝ (fun t : ℝ ↦ 1 - t) 0 := analyticAt_const.sub analyticAt_id
  have hne : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), 1 - t ≠ 0 := by
    have hc : Continuous (fun t : ℝ ↦ (1 : ℝ) - t) := by fun_prop
    exact (hc.tendsto 0).eventually_ne (by norm_num)
  have hev : (fun t : ℝ ↦ (1 - t) * f t) =ᶠ[𝓝 0] g := by
    filter_upwards [hne] with t ht
    dsimp [f, g]
    rw [← mul_assoc, mul_inv_cancel₀ ht, one_mul]
  have hts : TauCeti.taylorSeries g 0 =
      (1 - PowerSeries.X) * TauCeti.taylorSeries f 0 := by
    rw [← TauCeti.taylorSeries_congr hev,
      show (fun t : ℝ ↦ (1 - t) * f t) = (fun t : ℝ ↦ 1 - t) * f from rfl,
      TauCeti.taylorSeries_mul h1sub hf,
      show (fun t : ℝ ↦ (1 : ℝ) - t) = (fun _ : ℝ ↦ (1 : ℝ)) - (fun t : ℝ ↦ t - (0 : ℝ)) from
        funext fun t ↦ by simp,
      TauCeti.taylorSeries_sub analyticAt_const (analyticAt_id.sub analyticAt_const),
      TauCeti.taylorSeries_const, map_one, TauCeti.taylorSeries_sub_const]
  have hc := congrArg (PowerSeries.coeff n) hts
  rw [taylorSeries_integral_degenerateExp_const_sub hY lam x,
    taylorSeries_probDegDerangementEGF Y μ lam x, sub_mul, one_mul, map_sub,
    PowerSeries.coeff_mk] at hc
  cases n with
  | zero =>
    simpa [PowerSeries.coeff_zero_X_mul] using hc
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk] at hc
    have hm1 : ((m + 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
    have hm0 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hmul := congrArg (((m + 1).factorial : ℝ) * ·) hc
    rw [← mul_assoc, mul_inv_cancel₀ hm1, one_mul, mul_sub, ← mul_assoc, mul_inv_cancel₀ hm1,
      one_mul] at hmul
    rw [hmul, Nat.add_sub_cancel, Nat.factorial_succ]
    push_cast
    field_simp [hm0]

/-- Specialization of the recurrence relation at $x = 0$: for every $n \in \mathbb{N}$,
$$(-1)^n E[\langle Y \rangle_{n, \lambda}] = d_{n, \lambda}^Y - n\, d_{n-1, \lambda}^Y.$$ -/
theorem theorem_2_1_zero (hY : (0 : ℝ) ∈ interior (integrableExpSet Y μ)) (lam : ℝ) (n : ℕ) :
    (-1 : ℝ) ^ n * ∫ ω, Combinatorics.degenerateAscFactorial lam (Y ω) n ∂μ =
      probDegDerangementNum Y μ lam n - (n : ℝ) * probDegDerangementNum Y μ lam (n - 1) := by
  have h := theorem_2_1 hY lam 0 n
  simp_rw [zero_sub, degenerateDescFactorial_neg_eq, integral_const_mul,
    ← probDegDerangementNum_def] at h
  exact h

/-- Binomial convolution identity for the probabilistic degenerate derangement polynomials:
$$d_{n, \lambda}^Y(x) = \sum_{l=0}^n \binom{n}{l} d_{l, \lambda}^Y (x)_{n - l, \lambda}.$$ -/
theorem theorem_2_2_left (hY : (0 : ℝ) ∈ interior (integrableExpSet Y μ)) (lam x : ℝ) (n : ℕ) :
    probDegDerangementPoly Y μ lam x n =
      ∑ l ∈ Finset.range (n + 1),
        (n.choose l : ℝ) * probDegDerangementNum Y μ lam l *
          degenerateDescFactorial lam x (n - l) := by
  let f : ℝ → ℝ := fun t ↦ (1 - t)⁻¹ * ∫ ω, Real.degenerateExp lam (x - Y ω) t ∂μ
  let f0 : ℝ → ℝ := fun t ↦ (1 - t)⁻¹ * ∫ ω, Real.degenerateExp lam (-Y ω) t ∂μ
  have hev : f =ᶠ[𝓝 0] f0 * Real.degenerateExp lam x := by
    filter_upwards [eventually_abs_mul_lt_one lam] with t ht
    have hpos : 0 < 1 + lam * t := by linarith [(abs_lt.mp ht).1]
    dsimp [f, f0, Pi.mul_apply]
    have hint : ∫ ω, Real.degenerateExp lam (x - Y ω) t ∂μ =
        Real.degenerateExp lam x t * ∫ ω, Real.degenerateExp lam (-Y ω) t ∂μ := by
      simp_rw [sub_eq_add_neg, Real.degenerateExp_add _ _ t hpos, integral_const_mul]
    rw [hint]
    ring
  have hf0 : AnalyticAt ℝ f0 0 := by
    simpa [f0, zero_sub] using analyticAt_probDegDerangementEGF hY lam 0
  have hts : TauCeti.taylorSeries f 0 =
      TauCeti.taylorSeries f0 0 * TauCeti.taylorSeries (Real.degenerateExp lam x) 0 := by
    rw [TauCeti.taylorSeries_congr hev,
      TauCeti.taylorSeries_mul hf0 (analyticAt_degenerateExp lam x)]
  rw [taylorSeries_probDegDerangementEGF Y μ lam x, taylorSeries_probDegDerangementNumEGF Y μ lam,
    taylorSeries_degenerateExp lam x] at hts
  have hc := congrArg (fun s ↦ (n.factorial : ℝ) * PowerSeries.coeff n s) hts
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [PowerSeries.coeff_mk, ← mul_assoc, mul_inv_cancel₀ hn0, one_mul, coeff_mul_egf_left] at hc
  exact hc

/-- Shifted-moment expansion for the probabilistic degenerate derangement polynomials:
$$d_{n, \lambda}^Y(x) = n! \sum_{k=0}^n \frac{E[(x - Y)_{k, \lambda}]}{k!}.$$ -/
theorem theorem_2_2_right (hY : (0 : ℝ) ∈ interior (integrableExpSet Y μ)) (lam x : ℝ) (n : ℕ) :
    probDegDerangementPoly Y μ lam x n =
      (n.factorial : ℝ) * ∑ k ∈ Finset.range (n + 1),
        (k.factorial : ℝ)⁻¹ * ∫ ω, degenerateDescFactorial lam (x - Y ω) k ∂μ := by
  let f : ℝ → ℝ := fun t ↦ (1 - t)⁻¹ * ∫ ω, Real.degenerateExp lam (x - Y ω) t ∂μ
  let g : ℝ → ℝ := fun t ↦ ∫ ω, Real.degenerateExp lam (x - Y ω) t ∂μ
  have hinv_an : AnalyticAt ℝ (fun t : ℝ ↦ (1 - t)⁻¹) 0 := by
    simpa using analyticAt_inv_one_sub_const_mul 1
  have hg_an : AnalyticAt ℝ g 0 := analyticAt_integral_degenerateExp_const_sub hY lam x
  have hts : TauCeti.taylorSeries f 0 =
      TauCeti.taylorSeries (fun t : ℝ ↦ (1 - t)⁻¹) 0 * TauCeti.taylorSeries g 0 :=
    TauCeti.taylorSeries_mul hinv_an hg_an
  have hinv_ts : TauCeti.taylorSeries (fun t : ℝ ↦ (1 - t)⁻¹) 0 = PowerSeries.mk fun _ : ℕ ↦ 1 := by
    simpa using taylorSeries_inv_one_sub_const_mul 1
  rw [taylorSeries_probDegDerangementEGF Y μ lam x, hinv_ts,
    taylorSeries_integral_degenerateExp_const_sub hY lam x] at hts
  have hc := congrArg (fun s ↦ (n.factorial : ℝ) * PowerSeries.coeff n s) hts
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [PowerSeries.coeff_mk, ← mul_assoc, mul_inv_cancel₀ hn0, one_mul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc
  rw [hc]
  congr 1
  rw [← Finset.sum_range_reflect
    (fun k ↦ (k.factorial : ℝ)⁻¹ * ∫ ω, degenerateDescFactorial lam (x - Y ω) k ∂μ) (n + 1)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsub : n + 1 - 1 - k = n - k := by omega
  rw [hsub, PowerSeries.coeff_mk, PowerSeries.coeff_mk, one_mul]

/-- Combined explicit expressions for the probabilistic degenerate derangement polynomials. -/
theorem theorem_2_2 (hY : (0 : ℝ) ∈ interior (integrableExpSet Y μ)) (lam x : ℝ) (n : ℕ) :
    probDegDerangementPoly Y μ lam x n =
        ∑ l ∈ Finset.range (n + 1),
          (n.choose l : ℝ) * probDegDerangementNum Y μ lam l *
            degenerateDescFactorial lam x (n - l) ∧
      probDegDerangementPoly Y μ lam x n =
        (n.factorial : ℝ) * ∑ k ∈ Finset.range (n + 1),
          (k.factorial : ℝ)⁻¹ * ∫ ω, degenerateDescFactorial lam (x - Y ω) k ∂μ :=
  ⟨theorem_2_2_left hY lam x n, theorem_2_2_right hY lam x n⟩

/-- Identity connecting degenerate Stirling numbers of the second kind and probabilistic
degenerate derangement polynomials:
$$\sum_{j=0}^n \sum_{l=0}^j \binom{n}{j} {j \brace l}_\lambda (1)_{n-j, \lambda} (-1)^l
  d_{l, \lambda}^Y(x)
= \sum_{k=0}^n E[(x - Y)_{k, \lambda}] (-1)^k {n \brace k}_\lambda.$$ -/
theorem theorem_2_3 (hY : (0 : ℝ) ∈ interior (integrableExpSet Y μ)) (lam x : ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (j + 1),
        (n.choose j : ℝ) * degenerateStirlingSecond lam j l *
          degenerateDescFactorial lam 1 (n - j) * (-1 : ℝ) ^ l *
          probDegDerangementPoly Y μ lam x l =
      ∑ k ∈ Finset.range (n + 1),
        (∫ ω, degenerateDescFactorial lam (x - Y ω) k ∂μ) * (-1 : ℝ) ^ k *
          degenerateStirlingSecond lam n k := by
  let f : ℝ → ℝ := fun s ↦ (1 - s)⁻¹ * ∫ ω, Real.degenerateExp lam (x - Y ω) s ∂μ
  let g : ℝ → ℝ := fun s ↦ ∫ ω, Real.degenerateExp lam (x - Y ω) s ∂μ
  let u : ℝ → ℝ := fun t ↦ 1 - Real.degenerateExp lam 1 t
  have hf_an : AnalyticAt ℝ f 0 := analyticAt_probDegDerangementEGF hY lam x
  have hg_an : AnalyticAt ℝ g 0 := analyticAt_integral_degenerateExp_const_sub hY lam x
  have hu_an : AnalyticAt ℝ u 0 := analyticAt_const.sub (analyticAt_degenerateExp lam 1)
  have hu0 : u 0 = 0 := by simp [u]
  have hne : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), Real.degenerateExp lam 1 t ≠ 0 :=
    (analyticAt_degenerateExp lam 1).continuousAt.tendsto.eventually_ne (by simp)
  have hev : Real.degenerateExp lam 1 * (f ∘ u) =ᶠ[𝓝 0] (g ∘ u) := by
    filter_upwards [hne] with t ht
    dsimp [Pi.mul_apply, Function.comp_def, f, g, u]
    rw [show 1 - (1 - Real.degenerateExp lam 1 t) = Real.degenerateExp lam 1 t by ring,
      ← mul_assoc, mul_inv_cancel₀ ht, one_mul]
  have hts : TauCeti.taylorSeries (Real.degenerateExp lam 1) 0 *
        (TauCeti.taylorSeries f 0).subst (TauCeti.taylorSeries u 0) =
      (TauCeti.taylorSeries g 0).subst (TauCeti.taylorSeries u 0) := by
    rw [← taylorSeries_comp_zero hf_an hu_an hu0, ← taylorSeries_comp_zero hg_an hu_an hu0,
      ← TauCeti.taylorSeries_mul (analyticAt_degenerateExp lam 1) (hf_an.comp_of_eq hu_an hu0),
      TauCeti.taylorSeries_congr hev]
  have hlhs_sub :
      (TauCeti.taylorSeries f 0).subst (TauCeti.taylorSeries u 0) =
        PowerSeries.mk fun j : ℕ ↦ (j.factorial : ℝ)⁻¹ * ∑ l ∈ Finset.range (j + 1),
          degenerateStirlingSecond lam j l * (-1 : ℝ) ^ l *
            probDegDerangementPoly Y μ lam x l := by
    ext j
    rw [taylorSeries_probDegDerangementEGF Y μ lam x, coeff_subst_one_sub_degenerateExp,
      PowerSeries.coeff_mk]
  have hrhs_sub :
      (TauCeti.taylorSeries g 0).subst (TauCeti.taylorSeries u 0) =
        PowerSeries.mk fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ * ∑ m ∈ Finset.range (k + 1),
          degenerateStirlingSecond lam k m * (-1 : ℝ) ^ m *
            ∫ ω, degenerateDescFactorial lam (x - Y ω) m ∂μ := by
    ext k
    rw [taylorSeries_integral_degenerateExp_const_sub hY lam x,
      coeff_subst_one_sub_degenerateExp, PowerSeries.coeff_mk]
  rw [taylorSeries_degenerateExp lam 1, hlhs_sub, hrhs_sub] at hts
  have hc := congrArg (fun s ↦ (n.factorial : ℝ) * PowerSeries.coeff n s) hts
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [coeff_mul_egf_right, PowerSeries.coeff_mk, ← mul_assoc, mul_inv_cancel₀ hn0, one_mul] at hc
  calc ∑ j ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (j + 1),
        (n.choose j : ℝ) * degenerateStirlingSecond lam j l *
          degenerateDescFactorial lam 1 (n - j) * (-1 : ℝ) ^ l *
          probDegDerangementPoly Y μ lam x l
      = ∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℝ) * degenerateDescFactorial lam 1 (n - j) *
            ∑ l ∈ Finset.range (j + 1), degenerateStirlingSecond lam j l * (-1 : ℝ) ^ l *
              probDegDerangementPoly Y μ lam x l := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        ring
    _ = ∑ k ∈ Finset.range (n + 1),
          degenerateStirlingSecond lam n k * (-1 : ℝ) ^ k *
            ∫ ω, degenerateDescFactorial lam (x - Y ω) k ∂μ := hc
    _ = ∑ k ∈ Finset.range (n + 1),
          (∫ ω, degenerateDescFactorial lam (x - Y ω) k ∂μ) * (-1 : ℝ) ^ k *
            degenerateStirlingSecond lam n k := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring

end DerangementIdentitiesUnnormalized

/-! ### Identities involving probabilistic degenerate Stirling numbers (Theorems 2.4–2.5) -/

section DerangementIdentitiesProbStirling

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ}

private lemma coeff_subst_smul_exp_sub_one (hY : (0 : ℝ) ∈ interior (integrableExpSet Y μ))
    (lam c : ℝ) (a : ℕ → ℝ) (n : ℕ) :
    PowerSeries.coeff n
        ((PowerSeries.mk fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ * a k).subst
          (TauCeti.taylorSeries
            (fun t : ℝ ↦ c * (∫ ω, Real.degenerateExp lam (Y ω) t ∂μ - 1)) 0)) =
      (n.factorial : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1),
        c ^ k * probDegStirlingSecond Y μ lam n k * a k := by
  let g : ℝ → ℝ := fun t ↦ ∫ ω, Real.degenerateExp lam (Y ω) t ∂μ - 1
  have hg_an : AnalyticAt ℝ g 0 := (analyticAt_integral_degenerateExp hY lam).sub analyticAt_const
  have hg0 : PowerSeries.constantCoeff (TauCeti.taylorSeries g 0) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, TauCeti.coeff_taylorSeries]
    simp [g]
  have hts_cg : TauCeti.taylorSeries (fun t : ℝ ↦ c * g t) 0 = c • TauCeti.taylorSeries g 0 := by
    rw [show (fun t : ℝ ↦ c * g t) = c • g from rfl, TauCeti.taylorSeries_smul]
  have hcg0 : PowerSeries.constantCoeff (c • TauCeti.taylorSeries g 0) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_smul, smul_eq_mul,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hg0, mul_zero]
  have hsub : PowerSeries.HasSubst (c • TauCeti.taylorSeries g 0) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hcg0
  have hfin : (fun k : ℕ ↦ PowerSeries.coeff k (PowerSeries.mk fun m ↦ (m.factorial : ℝ)⁻¹ * a m) •
      PowerSeries.coeff n ((c • TauCeti.taylorSeries g 0) ^ k)).support ⊆
      (Finset.range (n + 1) : Set ℕ) := by
    intro k hk
    rw [Function.mem_support] at hk
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hnot
    apply hk
    rw [PowerSeries.coeff_of_lt_order n
      (lt_of_lt_of_le (by exact_mod_cast Nat.le_of_not_lt hnot)
        (PowerSeries.le_order_pow_of_constantCoeff_eq_zero k hcg0)),
      smul_zero]
  rw [hts_cg, PowerSeries.coeff_subst' hsub, finsum_eq_sum_of_support_subset _ hfin, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hpow_coeff : PowerSeries.coeff n (TauCeti.taylorSeries g 0 ^ k) =
      (k.factorial : ℝ) * ((n.factorial : ℝ)⁻¹ * probDegStirlingSecond Y μ lam n k) := by
    have hc := congrArg (PowerSeries.coeff n)
      (taylorSeries_integral_degenerateExp_sub_one_pow_div_factorial hY lam k)
    rw [show (fun t : ℝ ↦ g t ^ k / (k.factorial : ℝ)) = (k.factorial : ℝ)⁻¹ • (g ^ k) from
        funext fun t ↦ by simp [div_eq_inv_mul],
      TauCeti.taylorSeries_smul, TauCeti.taylorSeries_pow hg_an k, PowerSeries.coeff_smul,
      smul_eq_mul, PowerSeries.coeff_mk] at hc
    calc PowerSeries.coeff n (TauCeti.taylorSeries g 0 ^ k)
        = (k.factorial : ℝ) * ((k.factorial : ℝ)⁻¹ *
            PowerSeries.coeff n (TauCeti.taylorSeries g 0 ^ k)) := by field_simp [hk0]
      _ = (k.factorial : ℝ) * ((n.factorial : ℝ)⁻¹ * probDegStirlingSecond Y μ lam n k) := by
          rw [hc]
  rw [PowerSeries.coeff_mk, smul_eq_mul, smul_pow, PowerSeries.coeff_smul, smul_eq_mul, hpow_coeff]
  field_simp [hk0]

/-- Identity connecting degenerate derangement polynomials, probabilistic degenerate Stirling
numbers of the second kind, and probabilistic degenerate Fubini polynomials:
$$\sum_{l=0}^n d_{l, \lambda}(x) {n \brace l}_{Y, \lambda} =
\sum_{j=0}^n \sum_{m=0}^j \binom{n}{j} {j \brace m}_{Y, \lambda} F_{n-j, \lambda}^Y(1)
  (x - 1)_{m, \lambda}.$$ -/
theorem theorem_2_4 (hY : (0 : ℝ) ∈ interior (integrableExpSet Y μ)) (lam x : ℝ) (n : ℕ) :
    ∑ l ∈ Finset.range (n + 1),
        degDerangementPoly lam x l * probDegStirlingSecond Y μ lam n l =
      ∑ j ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (j + 1),
        (n.choose j : ℝ) * probDegStirlingSecond Y μ lam j m *
          probDegFubiniPoly Y μ lam 1 (n - j) * degenerateDescFactorial lam (x - 1) m := by
  let h : ℝ → ℝ := fun t ↦ 1 * (∫ ω, Real.degenerateExp lam (Y ω) t ∂μ - 1)
  let fd : ℝ → ℝ := fun u ↦ (1 - u)⁻¹ * Real.degenerateExp lam (x - 1) u
  let ffub : ℝ → ℝ := fun t ↦ (1 - 1 * (∫ ω, Real.degenerateExp lam (Y ω) t ∂μ - 1))⁻¹
  have hh_an : AnalyticAt ℝ h 0 :=
    analyticAt_const.mul ((analyticAt_integral_degenerateExp hY lam).sub analyticAt_const)
  have hh0 : h 0 = 0 := by simp [h]
  have hfd_an : AnalyticAt ℝ fd 0 := analyticAt_degDerangementEGF lam x
  have hffub_an : AnalyticAt ℝ ffub 0 := analyticAt_probDegFubiniEGF hY lam 1
  have heq : (fd ∘ h) = ffub * (Real.degenerateExp lam (x - 1) ∘ h) := by
    ext t
    simp [fd, ffub, h]
  have hts :
      (TauCeti.taylorSeries fd 0).subst (TauCeti.taylorSeries h 0) =
        TauCeti.taylorSeries ffub 0 *
          ((TauCeti.taylorSeries (Real.degenerateExp lam (x - 1)) 0).subst
            (TauCeti.taylorSeries h 0)) := by
    rw [← taylorSeries_comp_zero hfd_an hh_an hh0,
      ← taylorSeries_comp_zero (analyticAt_degenerateExp lam (x - 1)) hh_an hh0,
      ← TauCeti.taylorSeries_mul hffub_an
        ((analyticAt_degenerateExp lam (x - 1)).comp_of_eq hh_an hh0),
      heq]
  have hfd_ts : TauCeti.taylorSeries fd 0 =
      PowerSeries.mk fun l : ℕ ↦ (l.factorial : ℝ)⁻¹ * degDerangementPoly lam x l := by
    simpa [fd] using taylorSeries_degDerangementEGF lam x
  have hrhs_sub :
      (TauCeti.taylorSeries (Real.degenerateExp lam (x - 1)) 0).subst (TauCeti.taylorSeries h 0) =
        PowerSeries.mk fun j : ℕ ↦ (j.factorial : ℝ)⁻¹ * ∑ m ∈ Finset.range (j + 1),
          probDegStirlingSecond Y μ lam j m * degenerateDescFactorial lam (x - 1) m := by
    ext j
    rw [taylorSeries_degenerateExp lam (x - 1), coeff_subst_smul_exp_sub_one hY lam 1,
      PowerSeries.coeff_mk]
    simp
  rw [hfd_ts, taylorSeries_probDegFubiniEGF Y μ lam 1, hrhs_sub] at hts
  have hc := congrArg (fun s ↦ (n.factorial : ℝ) * PowerSeries.coeff n s) hts
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [coeff_subst_smul_exp_sub_one hY lam 1, ← mul_assoc, mul_inv_cancel₀ hn0, one_mul,
    coeff_mul_egf_right] at hc
  rw [show ∑ l ∈ Finset.range (n + 1),
        degDerangementPoly lam x l * probDegStirlingSecond Y μ lam n l =
      ∑ l ∈ Finset.range (n + 1),
        (1 : ℝ) ^ l * probDegStirlingSecond Y μ lam n l * degDerangementPoly lam x l from
    Finset.sum_congr rfl fun l _ ↦ by simp [mul_comm]]
  rw [hc]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  ring

/-- Identity connecting probabilistic degenerate Stirling numbers of the second kind, moments of
$(Y)_{k, \lambda}$, and degenerate derangement polynomials:
$$\sum_{k=0}^n (-1)^k {n \brace k}_{Y, \lambda} (x - 1)_{k, \lambda} =
\sum_{m=0}^n \sum_{k=0}^m (-1)^k \binom{n}{m} {m \brace k}_{Y, \lambda}
  E[(Y)_{n - m, \lambda}] d_{k, \lambda}(x).$$ -/
theorem theorem_2_5 (hY : (0 : ℝ) ∈ interior (integrableExpSet Y μ)) (lam x : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ k * probDegStirlingSecond Y μ lam n k *
          degenerateDescFactorial lam (x - 1) k =
      ∑ m ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ k * (n.choose m : ℝ) * probDegStirlingSecond Y μ lam m k *
          (∫ ω, degenerateDescFactorial lam (Y ω) (n - m) ∂μ) *
          degDerangementPoly lam x k := by
  let h : ℝ → ℝ := fun t ↦ (-1 : ℝ) * (∫ ω, Real.degenerateExp lam (Y ω) t ∂μ - 1)
  let fd : ℝ → ℝ := fun u ↦ (1 - u)⁻¹ * Real.degenerateExp lam (x - 1) u
  let ex : ℝ → ℝ := fun t ↦ ∫ ω, Real.degenerateExp lam (Y ω) t ∂μ
  have hh_an : AnalyticAt ℝ h 0 :=
    analyticAt_const.mul ((analyticAt_integral_degenerateExp hY lam).sub analyticAt_const)
  have hh0 : h 0 = 0 := by simp [h]
  have hfd_an : AnalyticAt ℝ fd 0 := analyticAt_degDerangementEGF lam x
  have hex_an : AnalyticAt ℝ ex 0 := analyticAt_integral_degenerateExp hY lam
  have hne : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ex t ≠ 0 :=
    hex_an.continuousAt.tendsto.eventually_ne (by simp [ex])
  have hev : (Real.degenerateExp lam (x - 1) ∘ h) =ᶠ[𝓝 0] (fd ∘ h) * ex := by
    filter_upwards [hne] with t ht
    dsimp [Function.comp_def, Pi.mul_apply, fd, h, ex]
    rw [show 1 - -1 * (∫ ω, Real.degenerateExp lam (Y ω) t ∂μ - 1) =
        ∫ ω, Real.degenerateExp lam (Y ω) t ∂μ by ring,
      mul_assoc, mul_comm (Real.degenerateExp lam (x - 1) _), ← mul_assoc, inv_mul_cancel₀ ht,
      one_mul]
  have hts :
      (TauCeti.taylorSeries (Real.degenerateExp lam (x - 1)) 0).subst (TauCeti.taylorSeries h 0) =
        ((TauCeti.taylorSeries fd 0).subst (TauCeti.taylorSeries h 0)) *
          TauCeti.taylorSeries ex 0 := by
    rw [← taylorSeries_comp_zero (analyticAt_degenerateExp lam (x - 1)) hh_an hh0,
      ← taylorSeries_comp_zero hfd_an hh_an hh0,
      ← TauCeti.taylorSeries_mul (hfd_an.comp_of_eq hh_an hh0) hex_an,
      TauCeti.taylorSeries_congr hev]
  have hfd_ts : TauCeti.taylorSeries fd 0 =
      PowerSeries.mk fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ * degDerangementPoly lam x k := by
    simpa [fd] using taylorSeries_degDerangementEGF lam x
  have hlhs_sub :
      (TauCeti.taylorSeries fd 0).subst (TauCeti.taylorSeries h 0) =
        PowerSeries.mk fun m : ℕ ↦ (m.factorial : ℝ)⁻¹ * ∑ k ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ k * probDegStirlingSecond Y μ lam m k * degDerangementPoly lam x k := by
    ext m
    rw [hfd_ts, coeff_subst_smul_exp_sub_one hY lam (-1), PowerSeries.coeff_mk]
  rw [taylorSeries_degenerateExp lam (x - 1), hlhs_sub,
    taylorSeries_integral_degenerateExp hY lam] at hts
  have hc := congrArg (fun s ↦ (n.factorial : ℝ) * PowerSeries.coeff n s) hts
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [coeff_subst_smul_exp_sub_one hY lam (-1), ← mul_assoc, mul_inv_cancel₀ hn0, one_mul,
    coeff_mul_egf_left] at hc
  rw [hc]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

end DerangementIdentitiesProbStirling

end Papers.arxiv_2410_09394
