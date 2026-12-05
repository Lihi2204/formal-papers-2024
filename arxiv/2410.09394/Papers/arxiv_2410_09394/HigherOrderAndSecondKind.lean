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
# Higher-Order Probabilistic Degenerate Derangement Numbers and Second-Kind Polynomials

Formalization of explicit expressions, recurrences, and finite-sum identities for the
probabilistic degenerate $r$-derangement numbers $d_{n, \lambda}^{(r, Y)}$ and probabilistic
degenerate derangement polynomials of the second kind $D_{n, \lambda}^Y(x)$ associated with a
random variable $Y$ satisfying `(0 : ℝ) ∈ interior (integrableExpSet Y μ)`.

## Main declarations

- `Papers.arxiv_2410_09394.theorem_2_7_of_le`, `Papers.arxiv_2410_09394.theorem_2_7_of_lt`:
  explicit binomial-expectation sum for $d_{n, \lambda}^{(r, Y)}$ when $r \le n$ and vanishing
  when $n < r$.
- `Papers.arxiv_2410_09394.theorem_2_8`, `Papers.arxiv_2410_09394.theorem_2_8_zero_order`:
  order-reduction relation expressing $d_{n, \lambda}^{(r, Y)}$ in terms of $d_{m, \lambda}^Y$
  for $1 \le r \le n$, together with the $r = 0$ specialization.
- `Papers.arxiv_2410_09394.theorem_2_9`: inversion formula expressing
  $E[\langle Y \rangle_{n, \lambda}]$ in terms of $d_{k+r, \lambda}^{(r, Y)}$.
- `Papers.arxiv_2410_09394.theorem_2_10_explicit`,
  `Papers.arxiv_2410_09394.theorem_2_10_recurrence`: explicit polynomial formula and
  first-order recurrence for $D_{n, \lambda}^Y(x)$ (paired with `probDegDerangementSecondPoly_zero`
  for $n = 0$).
- `Papers.arxiv_2410_09394.theorem_2_11`: degenerate Stirling--Fubini bridge identity
  connecting $D_{m, \lambda}^Y(x)$ with ${n \brace m}_\lambda$ and $F_{n-j, \lambda}(x)$
  (carrying the repaired sign `(-1) ^ l`).
- `Papers.arxiv_2410_09394.theorem_2_12`: compositional-logarithm expansion of
  $D_{n, \lambda}^Y(x)$ in terms of unsigned degenerate Stirling numbers of the first kind
  ${j \brack l}_\lambda$.

## Source correspondence

- `main.tex` (`arXiv:2410.09394`):
  - Theorem 2.7 (`\eqref{30}`, `\eqref{31}`): `theorem_2_7_of_le`, `theorem_2_7_of_lt`
  - Theorem 2.8 (`\eqref{32}`): `theorem_2_8`, `theorem_2_8_zero_order`
  - Theorem 2.9 (`\eqref{33}`, `\eqref{34}`): `theorem_2_9`
  - Theorem 2.10 (`\eqref{36}`, `\eqref{37}`): `theorem_2_10_explicit`, `theorem_2_10_recurrence`
    (with $n = 0$ base case `probDegDerangementSecondPoly_zero`)
  - Theorem 2.11 (`\eqref{39}`, `\eqref{40}`): `theorem_2_11`
  - Theorem 2.12 (`\eqref{41}`): `theorem_2_12`

## Formalization Notes

- In `main.tex` (Eq. `\eqref{40}`, lines 374 and 381), the
  right-hand side of Theorem 2.11 carries a sign typo `(-1)^j` (alongside
  `E[\langle Y\rangle_{k,\lambda}]` on line 374) instead of `(-1)^l`. `theorem_2_11` formalizes
  the repaired identity with `(-1) ^ l`.
-/

public section

namespace Papers.arxiv_2410_09394

open Filter Finset Function MeasureTheory ProbabilityTheory Topology
open scoped PowerSeries

/-! ### Helper Taylor series and power-series identities -/

section Helpers

private lemma analyticAt_pow_div_one_sub_pow (r : ℕ) :
    AnalyticAt ℝ (fun t : ℝ ↦ t ^ r / (1 - t) ^ (r + 1)) 0 :=
  (analyticAt_id.pow r).div ((analyticAt_const.sub analyticAt_id).pow (r + 1)) (by norm_num)

private lemma taylorSeries_pow_div_one_sub_pow (r : ℕ) :
    TauCeti.taylorSeries (fun t : ℝ ↦ t ^ r / (1 - t) ^ (r + 1)) 0 =
      PowerSeries.mk fun k : ℕ ↦ (k.choose r : ℝ) := by
  have hp : HasFPowerSeriesAt (fun t : ℝ ↦ t ^ r / (1 - t) ^ (r + 1))
      (FormalMultilinearSeries.ofScalars ℝ
        fun k : ℕ ↦ ((k.factorial : ℝ) * (k.choose r : ℝ)) / (k.factorial : ℝ)) 0 := by
    refine hasFPowerSeriesAt_of_hasSum_ev zero_lt_one
        (c := fun k : ℕ ↦ (k.factorial : ℝ) * (k.choose r : ℝ)) fun t ht ↦ ?_
    have hsum0 := (Real.hasSum_choose_add_mul_pow r ht).mul_left (t ^ r)
    have hshift : HasSum (fun m : ℕ ↦ ((m + r).choose r : ℝ) * t ^ (m + r))
        (t ^ r / (1 - t) ^ (r + 1)) := by
      refine hsum0.congr_fun (fun m ↦ ?_) |>.trans_eq ?_
      · rw [Nat.choose_symm_add, pow_add]; ring
      · rw [inv_pow, div_eq_mul_inv]
    have h0 : ∑ s ∈ Finset.range r, (s.choose r : ℝ) * t ^ s = 0 :=
      Finset.sum_eq_zero fun s hs ↦ by
        simp [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hs)]
    rw [← sub_zero (t ^ r / (1 - t) ^ (r + 1)), ← h0] at hshift
    have hfull := (hasSum_nat_add_iff' r).mp hshift
    refine hfull.congr_fun fun k ↦ ?_
    have hk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp [hk]
  ext k
  rw [hp.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars, PowerSeries.coeff_mk]
  have hk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hk]

private lemma coeff_one_sub_X_pow (m l : ℕ) :
    PowerSeries.coeff l ((1 - PowerSeries.X : ℝ⟦X⟧) ^ m) =
      (-1 : ℝ) ^ l * (m.choose l : ℝ) := by
  rw [sub_eq_add_neg, add_comm (1 : ℝ⟦X⟧) (-PowerSeries.X), add_pow]
  simp only [one_pow, mul_one, map_sum]
  have hterm : ∀ j : ℕ, PowerSeries.coeff l
      ((-PowerSeries.X : ℝ⟦X⟧) ^ j * (m.choose j : ℝ⟦X⟧)) =
      if l = j then (-1 : ℝ) ^ j * (m.choose j : ℝ) else 0 := fun j ↦ by
    have hpow : (-PowerSeries.X : ℝ⟦X⟧) ^ j * (m.choose j : ℝ⟦X⟧) =
        PowerSeries.C ((-1 : ℝ) ^ j * (m.choose j : ℝ)) * PowerSeries.X ^ j := by
      rw [neg_eq_neg_one_mul, mul_pow, ← (PowerSeries.C (R := ℝ)).map_one,
        ← map_neg (PowerSeries.C (R := ℝ)), ← map_pow,
        ← map_natCast (PowerSeries.C (R := ℝ)) (m.choose j), mul_right_comm, ← map_mul]
    rw [hpow, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, mul_ite, mul_one, mul_zero]
  simp_rw [hterm, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hlm
  · rfl
  · simp [Nat.choose_eq_zero_of_lt (by omega : m < l)]

private lemma hasFPowerSeriesAt_degenerateExp_one (lam : ℝ) :
    HasFPowerSeriesAt (fun t : ℝ ↦ Real.degenerateExp lam 1 t)
      (FormalMultilinearSeries.ofScalars ℝ
        fun n : ℕ ↦ degenerateDescFactorial lam 1 n / (n.factorial : ℝ)) 0 := by
  let r : ℝ := if lam = 0 then 1 else |lam|⁻¹
  have hr : 0 < r := by by_cases h : lam = 0 <;> simp [r, h]
  refine hasFPowerSeriesAt_of_hasSum_ev hr (c := fun n ↦ degenerateDescFactorial lam 1 n)
    fun t ht ↦ ?_
  have hlamt : |lam * t| < 1 := by
    by_cases h : lam = 0
    · simp [h]
    · have ht' : |t| < |lam|⁻¹ := by simpa [r, h] using ht
      rw [abs_mul]
      exact (mul_lt_mul_of_pos_left ht' (abs_pos.mpr h)).trans_eq
        (mul_inv_cancel₀ (abs_ne_zero.mpr h))
  exact Real.hasSum_degenerateExp hlamt

private lemma taylorSeries_degenerateExp_one (lam : ℝ) :
    TauCeti.taylorSeries (fun t : ℝ ↦ Real.degenerateExp lam 1 t) 0 =
      PowerSeries.degExp lam 1 := by
  have hp := hasFPowerSeriesAt_degenerateExp_one lam
  ext n
  rw [hp.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars, PowerSeries.coeff_degExp,
    Algebra.smul_def, map_inv₀, map_natCast, div_eq_mul_inv, mul_comm]

private lemma coeff_subst_degExp_sub_one (lam : ℝ) (a : ℕ → ℝ) (n : ℕ) :
    PowerSeries.coeff n
        ((PowerSeries.mk fun m ↦ (m.factorial : ℝ)⁻¹ * a m).subst
          (PowerSeries.degExp lam 1 - 1)) =
      (n.factorial : ℝ)⁻¹ *
        ∑ m ∈ Finset.range (n + 1), a m * degenerateStirlingSecond lam n m := by
  let u : ℝ⟦X⟧ := PowerSeries.degExp lam 1 - 1
  have hu0 : PowerSeries.constantCoeff u = 0 := by simp [u, PowerSeries.constantCoeff_degExp]
  have hsub : PowerSeries.HasSubst u := PowerSeries.HasSubst.of_constantCoeff_zero' hu0
  have hpow : ∀ m : ℕ, PowerSeries.coeff n (u ^ m) =
      (m.factorial : ℝ) * ((n.factorial : ℝ)⁻¹ * degenerateStirlingSecond lam n m) := fun m ↦ by
    rw [show u ^ m = (m.factorial : ℝ) • PowerSeries.degStirlingSecondPow ℝ lam m from
      PowerSeries.degExp_one_sub_one_pow lam m, PowerSeries.coeff_smul, smul_eq_mul,
      PowerSeries.coeff_degStirlingSecondPow, one_div, map_inv₀, map_natCast]
  have hfin : (fun m : ℕ ↦ PowerSeries.coeff m (PowerSeries.mk fun k ↦ (k.factorial : ℝ)⁻¹ * a k) •
      PowerSeries.coeff n (u ^ m)).support ⊆ (Finset.range (n + 1) : Set ℕ) := by
    intro m hm
    rw [Function.mem_support] at hm
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hnot
    apply hm
    rw [hpow m, degenerateStirlingSecond_eq_zero_of_lt lam (by omega : n < m), mul_zero,
      mul_zero, smul_zero]
  rw [PowerSeries.coeff_subst' hsub, finsum_eq_sum_of_support_subset _ hfin, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [PowerSeries.coeff_mk, smul_eq_mul, hpow m]
  have hm0 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  field_simp [hm0]

private lemma coeff_rescale_invOneSubPow_one_eq_sum_degUnsignedStirlingFirst
    (lam x : ℝ) (j : ℕ) :
    PowerSeries.coeff j (PowerSeries.rescale x (PowerSeries.invOneSubPow ℝ 1).val) =
      (j.factorial : ℝ)⁻¹ *
        (∑ l ∈ Finset.range (j + 1),
          Combinatorics.degUnsignedStirlingFirst lam j l *
            Combinatorics.degenerateAscFactorial lam 1 l) * x ^ j := by
  let s : ℝ⟦X⟧ := (degCompositionalLog lam).subst (-(PowerSeries.C x * PowerSeries.X))
  have hs0 : PowerSeries.constantCoeff s = 0 := by
    have h0 : MvPowerSeries.constantCoeff (-(PowerSeries.C x * PowerSeries.X : ℝ⟦X⟧)) = 0 := by
      rw [← PowerSeries.constantCoeff_eq, map_neg, map_mul, PowerSeries.constantCoeff_X, mul_zero,
        neg_zero]
    rw [PowerSeries.constantCoeff_eq, PowerSeries.constantCoeff_subst_of_constantCoeff_zero h0,
      Algebra.algebraMap_self, RingHom.id_apply, constantCoeff_degCompositionalLog]
  have hsub : PowerSeries.HasSubst s := PowerSeries.HasSubst.of_constantCoeff_zero' hs0
  rw [← degExp_neg_one_subst_degCompositionalLog_neg_mul_X (R := ℝ) lam x,
    PowerSeries.coeff_subst' hsub]
  have hfin : (fun l : ℕ ↦ PowerSeries.coeff l (PowerSeries.degExp lam (-1)) •
      PowerSeries.coeff j (s ^ l)).support ⊆ (Finset.range (j + 1) : Set ℕ) := by
    intro l hl
    rw [Function.mem_support] at hl
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hnot
    apply hl
    rw [PowerSeries.coeff_of_lt_order j (lt_of_lt_of_le (by exact_mod_cast Nat.le_of_not_lt hnot)
      (PowerSeries.le_order_pow_of_constantCoeff_eq_zero l hs0)), smul_zero]
  rw [finsum_eq_sum_of_support_subset _ hfin, mul_assoc, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hc := congrArg (PowerSeries.coeff j) (degCompositionalLog_neg_mul_X_pow lam x l)
  rw [PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_mk, map_div₀, map_pow, map_neg,
    map_one, map_natCast] at hc
  rw [smul_eq_mul, PowerSeries.coeff_degExp, Algebra.smul_def, map_inv₀, map_natCast,
    degenerateDescFactorial_neg_eq]
  have h1 : (l.factorial : ℝ)⁻¹ *
      ((-1 : ℝ) ^ l * Combinatorics.degenerateAscFactorial lam 1 l) *
      PowerSeries.coeff j (s ^ l) =
      Combinatorics.degenerateAscFactorial lam 1 l *
        (((-1 : ℝ) ^ l / (l.factorial : ℝ)) * PowerSeries.coeff j (s ^ l)) := by ring
  rw [h1, hc]
  simp only [one_div, map_inv₀, map_natCast]
  ring

end Helpers

/-! ### Probabilistic degenerate $r$-derangement numbers (Theorems 2.7--2.9) -/

section HigherOrderDerangement

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma taylorSeries_probDegRDerangementEGF_eq_mul {μ : Measure Ω} {Y : Ω → ℝ}
    (hY : (0 : ℝ) ∈ interior (integrableExpSet Y μ)) (lam : ℝ) (r : ℕ) :
    TauCeti.taylorSeries
        (fun t : ℝ ↦ t ^ r / (1 - t) ^ (r + 1) * ∫ ω, Real.degenerateExp lam (-Y ω) t ∂μ) 0 =
      (PowerSeries.mk fun k : ℕ ↦ (k.choose r : ℝ)) *
        PowerSeries.mk fun m : ℕ ↦
          (m.factorial : ℝ)⁻¹ *
            ((-1 : ℝ) ^ m * ∫ ω, Combinatorics.degenerateAscFactorial lam (Y ω) m ∂μ) := by
  rw [show (fun t : ℝ ↦ t ^ r / (1 - t) ^ (r + 1) *
        ∫ ω, Real.degenerateExp lam (-Y ω) t ∂μ) =
        (fun t : ℝ ↦ t ^ r / (1 - t) ^ (r + 1)) *
          (fun t : ℝ ↦ ∫ ω, Real.degenerateExp lam (-Y ω) t ∂μ) from rfl,
    TauCeti.taylorSeries_mul (analyticAt_pow_div_one_sub_pow r)
      (analyticAt_integral_degenerateExp_neg hY lam),
    taylorSeries_pow_div_one_sub_pow r, taylorSeries_integral_degenerateExp_neg hY lam]

/-- Explicit finite-sum formula for the probabilistic degenerate $r$-derangement numbers
$d_{n, \lambda}^{(r, Y)}$ when $r \le n$ (Eq. `\eqref{30}`):
$d_{n, \lambda}^{(r, Y)} = n! \sum_{k=r}^{n} \binom{k}{r} (-1)^{n-k}
\frac{E[\langle Y \rangle_{n-k, \lambda}]}{(n-k)!}$. -/
theorem theorem_2_7_of_le {μ : Measure Ω} {Y : Ω → ℝ}
    (hY : (0 : ℝ) ∈ interior (integrableExpSet Y μ)) (lam : ℝ) {r n : ℕ} (hrn : r ≤ n) :
    probDegRDerangementNum Y μ lam r n =
      (n.factorial : ℝ) * ∑ k ∈ Finset.Icc r n,
        (k.choose r : ℝ) * (-1 : ℝ) ^ (n - k) *
          (∫ ω, Combinatorics.degenerateAscFactorial lam (Y ω) (n - k) ∂μ) /
          ((n - k).factorial : ℝ) := by
  rw [probDegRDerangementNum_def, taylorSeries_probDegRDerangementEGF_eq_mul hY lam r,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [PowerSeries.coeff_mk, Nat.succ_eq_add_one]
  have hsplit : n + 1 = r + (n + 1 - r) := (Nat.add_sub_cancel' (Nat.le_succ_of_le hrn)).symm
  rw [hsplit, Finset.sum_range_add]
  have hzero : ∑ k ∈ Finset.range r, (k.choose r : ℝ) * (((n - k).factorial : ℝ)⁻¹ *
      ((-1 : ℝ) ^ (n - k) *
        ∫ ω, Combinatorics.degenerateAscFactorial lam (Y ω) (n - k) ∂μ)) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      simp [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hk)]
  have hIcc : Finset.Icc r n = (Finset.range (n + 1 - r)).map (addLeftEmbedding r) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, addLeftEmbedding_apply]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨x - r, by omega, by omega⟩, fun ⟨m, hm, hmx⟩ ↦ ⟨by omega, by omega⟩⟩
  rw [hzero, zero_add, hIcc, Finset.sum_map]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [addLeftEmbedding_apply]
  ring

/-- Vanishing of the probabilistic degenerate $r$-derangement numbers $d_{n, \lambda}^{(r, Y)}$
below the order $r$ ($n < r$). -/
theorem theorem_2_7_of_lt {μ : Measure Ω} {Y : Ω → ℝ}
    (hY : (0 : ℝ) ∈ interior (integrableExpSet Y μ)) (lam : ℝ) {r n : ℕ} (hnr : n < r) :
    probDegRDerangementNum Y μ lam r n = 0 := by
  rw [probDegRDerangementNum_def, taylorSeries_probDegRDerangementEGF_eq_mul hY lam r,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hsum0 : ∑ k ∈ Finset.range (n + 1),
      PowerSeries.coeff k (PowerSeries.mk fun k : ℕ ↦ (k.choose r : ℝ)) *
        PowerSeries.coeff (n - k) (PowerSeries.mk fun m : ℕ ↦
          (m.factorial : ℝ)⁻¹ *
            ((-1 : ℝ) ^ m * ∫ ω, Combinatorics.degenerateAscFactorial lam (Y ω) m ∂μ)) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      have hkr : k < r := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hnr
      simp [Nat.choose_eq_zero_of_lt hkr]
  rw [hsum0, mul_zero]

/-- Order-reduction relation expressing $d_{n, \lambda}^{(r, Y)}$ in terms of $d_{n-l, \lambda}^Y$
for $1 \le r \le n$:
$d_{n, \lambda}^{(r, Y)} = n! \sum_{l=r}^{n} \binom{l-1}{r-1} \frac{d_{n-l, \lambda}^Y}{(n-l)!}$. -/
theorem theorem_2_8 {μ : Measure Ω} {Y : Ω → ℝ}
    (hY : (0 : ℝ) ∈ interior (integrableExpSet Y μ)) (lam : ℝ) {r n : ℕ}
    (hr : 1 ≤ r) (hrn : r ≤ n) :
    probDegRDerangementNum Y μ lam r n =
      (n.factorial : ℝ) * ∑ l ∈ Finset.Icc r n,
        ((l - 1).choose (r - 1) : ℝ) * probDegDerangementNum Y μ lam (n - l) /
          ((n - l).factorial : ℝ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  rw [Nat.succ_eq_add_one] at hrn ⊢
  have hf_an : AnalyticAt ℝ (fun t : ℝ ↦ t ^ (d + 1) / (1 - t) ^ (d + 1)) 0 :=
    (analyticAt_id.pow (d + 1)).div ((analyticAt_const.sub analyticAt_id).pow (d + 1))
      (by norm_num)
  have hf_ts : TauCeti.taylorSeries (fun t : ℝ ↦ t ^ (d + 1) / (1 - t) ^ (d + 1)) 0 =
      PowerSeries.X * PowerSeries.mk fun k : ℕ ↦ (k.choose d : ℝ) := by
    have hsplit : (fun t : ℝ ↦ t ^ (d + 1) / (1 - t) ^ (d + 1)) =
        (fun t : ℝ ↦ t - (0 : ℝ)) * (fun t : ℝ ↦ t ^ d / (1 - t) ^ (d + 1)) := by
      ext t; simp [pow_succ', mul_div_assoc']
    have hlin : AnalyticAt ℝ (fun t : ℝ ↦ t - (0 : ℝ)) 0 := analyticAt_id.sub analyticAt_const
    rw [hsplit, TauCeti.taylorSeries_mul hlin (analyticAt_pow_div_one_sub_pow d),
      TauCeti.taylorSeries_sub_const, taylorSeries_pow_div_one_sub_pow d]
  have hg_eq : (fun t : ℝ ↦ (1 - t)⁻¹ * ∫ ω, Real.degenerateExp lam (-Y ω) t ∂μ) =
      fun t : ℝ ↦ (1 - t)⁻¹ * ∫ ω, Real.degenerateExp lam (0 - Y ω) t ∂μ := by
    simp only [zero_sub]
  have hg_an : AnalyticAt ℝ
      (fun t : ℝ ↦ (1 - t)⁻¹ * ∫ ω, Real.degenerateExp lam (-Y ω) t ∂μ) 0 := by
    rw [hg_eq]; exact analyticAt_probDegDerangementEGF hY lam 0
  have hprod_eq : (fun t : ℝ ↦ t ^ (d + 1) / (1 - t) ^ (d + 1 + 1) *
        ∫ ω, Real.degenerateExp lam (-Y ω) t ∂μ) =
      (fun t : ℝ ↦ t ^ (d + 1) / (1 - t) ^ (d + 1)) *
        (fun t : ℝ ↦ (1 - t)⁻¹ * ∫ ω, Real.degenerateExp lam (-Y ω) t ∂μ) := by
    ext t; simp only [Pi.mul_apply, pow_succ (1 - t) (d + 1), div_eq_mul_inv, mul_inv]; ring
  rw [probDegRDerangementNum_def, hprod_eq, TauCeti.taylorSeries_mul hf_an hg_an, hf_ts,
    taylorSeries_probDegDerangementNumEGF Y μ lam, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.succ_eq_add_one]
  have hsplit_idx : n + 1 = (d + 1) + (n + 1 - (d + 1)) :=
    (Nat.add_sub_cancel' (Nat.le_succ_of_le hrn)).symm
  rw [hsplit_idx, Finset.sum_range_add]
  have hzero : ∑ l ∈ Finset.range (d + 1),
      PowerSeries.coeff l (PowerSeries.X * PowerSeries.mk fun k : ℕ ↦ (k.choose d : ℝ)) *
        PowerSeries.coeff (n - l)
          (PowerSeries.mk fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ * probDegDerangementNum Y μ lam k) = 0 :=
    Finset.sum_eq_zero fun l hl ↦ by
      have hld : l < d + 1 := Finset.mem_range.mp hl
      rcases eq_or_ne l 0 with rfl | hl0
      · simp
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl0
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk,
          Nat.choose_eq_zero_of_lt (by omega : m < d), Nat.cast_zero, zero_mul]
  have hIcc : Finset.Icc (d + 1) n =
      (Finset.range (n + 1 - (d + 1))).map (addLeftEmbedding (d + 1)) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, addLeftEmbedding_apply]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨x - (d + 1), by omega, by omega⟩,
      fun ⟨m, hm, hmx⟩ ↦ ⟨by omega, by omega⟩⟩
  rw [hzero, zero_add, hIcc, Finset.sum_map]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [addLeftEmbedding_apply]
  rw [show d + 1 + m = (d + m) + 1 by omega, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk,
    PowerSeries.coeff_mk, Nat.add_sub_cancel, Nat.add_sub_cancel]
  ring

/-- Zero-order specialization ($r = 0$) of the $r$-derangement order reduction:
$d_{n, \lambda}^{(0, Y)} = d_{n, \lambda}^Y$. -/
theorem theorem_2_8_zero_order (Y : Ω → ℝ) (μ : Measure Ω) (lam : ℝ) (n : ℕ) :
    probDegRDerangementNum Y μ lam 0 n = probDegDerangementNum Y μ lam n :=
  probDegRDerangementNum_zero_order Y μ lam n

/-- Moment inversion formula expressing $E[\langle Y \rangle_{n, \lambda}]$ in terms of the
probabilistic degenerate $r$-derangement numbers:
$E[\langle Y \rangle_{n, \lambda}] = n! \sum_{k=0}^{n}
\frac{d_{k+r, \lambda}^{(r, Y)}}{(k+r)!} (-1)^k \binom{r+1}{n-k}$. -/
theorem theorem_2_9 {μ : Measure Ω} {Y : Ω → ℝ}
    (hY : (0 : ℝ) ∈ interior (integrableExpSet Y μ)) (lam : ℝ) (r n : ℕ) :
    ∫ ω, Combinatorics.degenerateAscFactorial lam (Y ω) n ∂μ =
      (n.factorial : ℝ) * ∑ k ∈ Finset.range (n + 1),
        probDegRDerangementNum Y μ lam r (k + r) / ((k + r).factorial : ℝ) *
          (-1 : ℝ) ^ k * ((r + 1).choose (n - k) : ℝ) := by
  let h : ℝ → ℝ := fun t ↦ (1 - t)⁻¹ ^ (r + 1) * ∫ ω, Real.degenerateExp lam (-Y ω) t ∂μ
  have hh_an : AnalyticAt ℝ h 0 :=
    (((analyticAt_const.sub analyticAt_id).inv (by norm_num)).pow (r + 1)).mul
      (analyticAt_integral_degenerateExp_neg hY lam)
  have hcoeff_h : ∀ k : ℕ, PowerSeries.coeff k (TauCeti.taylorSeries h 0) =
      probDegRDerangementNum Y μ lam r (k + r) / ((k + r).factorial : ℝ) := fun k ↦ by
    have heq_prod :
        (fun t : ℝ ↦ t ^ r / (1 - t) ^ (r + 1) * ∫ ω, Real.degenerateExp lam (-Y ω) t ∂μ) =
          (fun t : ℝ ↦ t - (0 : ℝ)) ^ r * h := by
      ext t; dsimp [h]; simp [div_eq_mul_inv, inv_pow, mul_assoc]
    have hlin : AnalyticAt ℝ (fun t : ℝ ↦ t - (0 : ℝ)) 0 := analyticAt_id.sub analyticAt_const
    have hts_eq : PowerSeries.mk
        (fun m : ℕ ↦ (m.factorial : ℝ)⁻¹ * probDegRDerangementNum Y μ lam r m) =
        PowerSeries.X ^ r * TauCeti.taylorSeries h 0 := by
      rw [← taylorSeries_probDegRDerangementEGF, heq_prod,
        TauCeti.taylorSeries_mul (hlin.pow r) hh_an, TauCeti.taylorSeries_pow hlin r,
        TauCeti.taylorSeries_sub_const]
    have hts := congrArg (PowerSeries.coeff (k + r)) hts_eq
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul'] at hts
    simpa [Nat.le_add_left, div_eq_inv_mul] using hts.symm
  have hpoly_an : AnalyticAt ℝ (fun t : ℝ ↦ (1 - t) ^ (r + 1)) 0 :=
    (analyticAt_const.sub analyticAt_id).pow (r + 1)
  have h1t_an : AnalyticAt ℝ (fun t : ℝ ↦ (1 : ℝ) - t) 0 :=
    analyticAt_const.sub analyticAt_id
  have hlin_an : AnalyticAt ℝ (fun t : ℝ ↦ t - (0 : ℝ)) 0 :=
    analyticAt_id.sub analyticAt_const
  have hpoly_ts : TauCeti.taylorSeries (fun t : ℝ ↦ (1 - t) ^ (r + 1)) 0 =
      (1 - PowerSeries.X) ^ (r + 1) := by
    change TauCeti.taylorSeries ((fun t : ℝ ↦ (1 : ℝ) - t) ^ (r + 1)) 0 = _
    rw [TauCeti.taylorSeries_pow h1t_an (r + 1),
      show (fun t : ℝ ↦ (1 : ℝ) - t) = (fun _ : ℝ ↦ (1 : ℝ)) - fun t : ℝ ↦ t - (0 : ℝ) from
        funext fun t ↦ by simp,
      TauCeti.taylorSeries_sub analyticAt_const hlin_an,
      TauCeti.taylorSeries_const, map_one, TauCeti.taylorSeries_sub_const]
  have hev : (h * fun t : ℝ ↦ (1 - t) ^ (r + 1)) =ᶠ[𝓝 0]
      fun t : ℝ ↦ ∫ ω, Real.degenerateExp lam (-Y ω) t ∂μ := by
    have hne : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), 1 - t ≠ 0 :=
      (by fun_prop : Continuous fun t : ℝ ↦ (1 : ℝ) - t).continuousAt.eventually_ne
        (by norm_num)
    filter_upwards [hne] with t ht
    dsimp [h]
    rw [inv_pow, mul_comm ((1 - t) ^ (r + 1))⁻¹ _, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ ht),
      mul_one]
  have hprod_ts : TauCeti.taylorSeries h 0 *
        TauCeti.taylorSeries (fun t : ℝ ↦ (1 - t) ^ (r + 1)) 0 =
      PowerSeries.mk fun m : ℕ ↦
        (m.factorial : ℝ)⁻¹ *
          ((-1 : ℝ) ^ m * ∫ ω, Combinatorics.degenerateAscFactorial lam (Y ω) m ∂μ) := by
    rw [← TauCeti.taylorSeries_mul hh_an hpoly_an, TauCeti.taylorSeries_congr hev,
      taylorSeries_integral_degenerateExp_neg hY lam]
  have hid := congrArg (PowerSeries.coeff n) hprod_ts
  rw [hpoly_ts, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    PowerSeries.coeff_mk] at hid
  have hid' := congrArg (((-1 : ℝ) ^ n * (n.factorial : ℝ)) * ·) hid
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hsq_n : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by rw [← mul_pow]; simp
  have hrhs : (-1 : ℝ) ^ n * (n.factorial : ℝ) *
      ((n.factorial : ℝ)⁻¹ *
        ((-1 : ℝ) ^ n * ∫ ω, Combinatorics.degenerateAscFactorial lam (Y ω) n ∂μ)) =
      ∫ ω, Combinatorics.degenerateAscFactorial lam (Y ω) n ∂μ := by
    calc (-1 : ℝ) ^ n * (n.factorial : ℝ) *
          ((n.factorial : ℝ)⁻¹ *
            ((-1 : ℝ) ^ n * ∫ ω, Combinatorics.degenerateAscFactorial lam (Y ω) n ∂μ))
        = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * ((n.factorial : ℝ) * (n.factorial : ℝ)⁻¹) *
            ∫ ω, Combinatorics.degenerateAscFactorial lam (Y ω) n ∂μ := by ring
      _ = ∫ ω, Combinatorics.degenerateAscFactorial lam (Y ω) n ∂μ := by
          rw [hsq_n, mul_inv_cancel₀ hn0, mul_one, one_mul]
  rw [hrhs] at hid'
  refine hid'.symm.trans ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ (n - k) = (-1 : ℝ) ^ k := by
    have hsq : (-1 : ℝ) ^ (n - k) * (-1 : ℝ) ^ (n - k) = 1 := by rw [← mul_pow]; simp
    calc (-1 : ℝ) ^ n * (-1 : ℝ) ^ (n - k)
        = (-1 : ℝ) ^ (k + (n - k)) * (-1 : ℝ) ^ (n - k) := by rw [Nat.add_sub_of_le hkn]
      _ = (-1 : ℝ) ^ k * ((-1 : ℝ) ^ (n - k) * (-1 : ℝ) ^ (n - k)) := by rw [pow_add]; ring
      _ = (-1 : ℝ) ^ k := by rw [hsq, mul_one]
  rw [hcoeff_h k, coeff_one_sub_X_pow]
  calc (-1 : ℝ) ^ n * (n.factorial : ℝ) *
        (probDegRDerangementNum Y μ lam r (k + r) / ((k + r).factorial : ℝ) *
          ((-1 : ℝ) ^ (n - k) * ((r + 1).choose (n - k) : ℝ)))
      = (n.factorial : ℝ) * (probDegRDerangementNum Y μ lam r (k + r) / ((k + r).factorial : ℝ) *
          ((-1 : ℝ) ^ n * (-1 : ℝ) ^ (n - k)) * ((r + 1).choose (n - k) : ℝ)) := by ring
    _ = (n.factorial : ℝ) * (probDegRDerangementNum Y μ lam r (k + r) / ((k + r).factorial : ℝ) *
          (-1 : ℝ) ^ k * ((r + 1).choose (n - k) : ℝ)) := by rw [hsign]

end HigherOrderDerangement

/-! ### Second-kind probabilistic degenerate derangement polynomials (Theorems 2.10--2.12) -/

section SecondKindDerangement

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Explicit expression for the probabilistic degenerate derangement polynomials of the second
kind associated with $Y$ (Eq. `\eqref{36}`):
$D_{n, \lambda}^Y(x) = n! \sum_{k=0}^{n} \frac{(-1)^k}{k!}
E[\langle Y \rangle_{k, \lambda}] x^{n - k}$. -/
theorem theorem_2_10_explicit {μ : Measure Ω} {Y : Ω → ℝ}
    (hY : (0 : ℝ) ∈ interior (integrableExpSet Y μ)) (lam x : ℝ) (n : ℕ) :
    probDegDerangementSecondPoly Y μ lam x n =
      (n.factorial : ℝ) * ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ k / (k.factorial : ℝ) *
          (∫ ω, Combinatorics.degenerateAscFactorial lam (Y ω) k ∂μ) * x ^ (n - k) := by
  have hmul :
      TauCeti.taylorSeries
          (fun t : ℝ ↦ (1 - x * t)⁻¹ * ∫ ω, Real.degenerateExp lam (-Y ω) t ∂μ) 0 =
        (PowerSeries.mk fun k : ℕ ↦
            (k.factorial : ℝ)⁻¹ *
              ((-1 : ℝ) ^ k * ∫ ω, Combinatorics.degenerateAscFactorial lam (Y ω) k ∂μ)) *
          PowerSeries.mk fun m : ℕ ↦ x ^ m := by
    rw [show (fun t : ℝ ↦ (1 - x * t)⁻¹ * ∫ ω, Real.degenerateExp lam (-Y ω) t ∂μ) =
          (fun t : ℝ ↦ ∫ ω, Real.degenerateExp lam (-Y ω) t ∂μ) * (fun t : ℝ ↦ (1 - x * t)⁻¹)
          from funext fun t ↦ mul_comm _ _,
      TauCeti.taylorSeries_mul (analyticAt_integral_degenerateExp_neg hY lam)
        (analyticAt_inv_one_sub_const_mul x),
      taylorSeries_integral_degenerateExp_neg hY lam, taylorSeries_inv_one_sub_const_mul x]
  rw [probDegDerangementSecondPoly_def, hmul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  ring

/-- Recurrence relation for the probabilistic degenerate derangement polynomials of the second
kind associated with $Y$ (Eq. `\eqref{37}`): for $n \ge 1$,
$D_{n, \lambda}^Y(x) = n x D_{n-1, \lambda}^Y(x) + (-1)^n E[\langle Y \rangle_{n, \lambda}]$. -/
theorem theorem_2_10_recurrence {μ : Measure Ω} {Y : Ω → ℝ}
    (hY : (0 : ℝ) ∈ interior (integrableExpSet Y μ)) (lam x : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    probDegDerangementSecondPoly Y μ lam x n =
      (n : ℝ) * x * probDegDerangementSecondPoly Y μ lam x (n - 1) +
        (-1 : ℝ) ^ n * ∫ ω, Combinatorics.degenerateAscFactorial lam (Y ω) n ∂μ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Nat.succ_eq_add_one]
  have hlin_an : AnalyticAt ℝ (fun t : ℝ ↦ 1 - x * t) 0 :=
    analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
  have hsub_an : AnalyticAt ℝ (fun t : ℝ ↦ t - (0 : ℝ)) 0 := analyticAt_id.sub analyticAt_const
  have hlin_ts : TauCeti.taylorSeries (fun t : ℝ ↦ 1 - x * t) 0 =
      1 - PowerSeries.C x * PowerSeries.X := by
    rw [show (fun t : ℝ ↦ 1 - x * t) = (fun _ : ℝ ↦ (1 : ℝ)) - x • fun t : ℝ ↦ t - (0 : ℝ) from
        funext fun t ↦ by simp [smul_eq_mul],
      TauCeti.taylorSeries_sub analyticAt_const (hsub_an.const_smul (c := x)),
      TauCeti.taylorSeries_const, map_one, TauCeti.taylorSeries_smul,
      TauCeti.taylorSeries_sub_const, PowerSeries.smul_eq_C_mul]
  have hev : ((fun t : ℝ ↦ 1 - x * t) *
        fun t : ℝ ↦ (1 - x * t)⁻¹ * ∫ ω, Real.degenerateExp lam (-Y ω) t ∂μ) =ᶠ[𝓝 0]
      fun t : ℝ ↦ ∫ ω, Real.degenerateExp lam (-Y ω) t ∂μ := by
    have hne : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), 1 - x * t ≠ 0 :=
      (by fun_prop : Continuous fun t : ℝ ↦ 1 - x * t).continuousAt.eventually_ne (by norm_num)
    filter_upwards [hne] with t ht
    simp only [Pi.mul_apply]
    rw [← mul_assoc, mul_inv_cancel₀ ht, one_mul]
  have hts :
      (1 - PowerSeries.C x * PowerSeries.X) *
          (PowerSeries.mk fun k : ℕ ↦
            (k.factorial : ℝ)⁻¹ * probDegDerangementSecondPoly Y μ lam x k) =
        PowerSeries.mk fun k : ℕ ↦
          (k.factorial : ℝ)⁻¹ *
            ((-1 : ℝ) ^ k * ∫ ω, Combinatorics.degenerateAscFactorial lam (Y ω) k ∂μ) := by
    rw [← hlin_ts, ← taylorSeries_probDegDerangementSecondEGF Y μ lam x,
      ← TauCeti.taylorSeries_mul hlin_an (analyticAt_probDegDerangementSecondEGF hY lam x),
      TauCeti.taylorSeries_congr hev, taylorSeries_integral_degenerateExp_neg hY lam]
  have hc := congrArg (PowerSeries.coeff (m + 1)) hts
  rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk] at hc
  have hm1_ne : ((m + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
  have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hc' := congrArg (((m + 1).factorial : ℝ) * ·) hc
  have hfac : ((m + 1).factorial : ℝ) * (m.factorial : ℝ)⁻¹ = (m : ℝ) + 1 := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_assoc,
      mul_inv_cancel₀ hm_ne, mul_one]
  rw [mul_sub, mul_inv_cancel_left₀ hm1_ne, ← mul_assoc ((m + 1).factorial : ℝ) x _,
    mul_comm ((m + 1).factorial : ℝ) x, mul_assoc x ((m + 1).factorial : ℝ) _,
    ← mul_assoc ((m + 1).factorial : ℝ) (m.factorial : ℝ)⁻¹ _, hfac,
    mul_inv_cancel_left₀ hm1_ne] at hc'
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  linarith

/-- Degenerate Stirling--Fubini identity connecting $D_{m, \lambda}^Y(x)$, ${n \brace m}_\lambda$,
and $F_{n-j, \lambda}(x)$ (repaired from Eq. `\eqref{40}` with sign `(-1)^l`):
$\sum_{m=0}^{n} D_{m, \lambda}^Y(x) {n \brace m}_\lambda =
\sum_{j=0}^{n} \sum_{l=0}^{j} \binom{n}{j} (-1)^l
E[\langle Y \rangle_{l, \lambda}] {j \brace l}_\lambda F_{n - j, \lambda}(x)$. -/
theorem theorem_2_11 {μ : Measure Ω} {Y : Ω → ℝ}
    (hY : (0 : ℝ) ∈ interior (integrableExpSet Y μ)) (lam x : ℝ) (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1),
        probDegDerangementSecondPoly Y μ lam x m * degenerateStirlingSecond lam n m =
      ∑ j ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (j + 1),
        (n.choose j : ℝ) * (-1 : ℝ) ^ l *
          (∫ ω, Combinatorics.degenerateAscFactorial lam (Y ω) l ∂μ) *
          degenerateStirlingSecond lam j l * degenerateFubiniPoly lam x (n - j) := by
  let u : ℝ → ℝ := fun t ↦ Real.degenerateExp lam 1 t - 1
  have hu_an : AnalyticAt ℝ u 0 :=
    (hasFPowerSeriesAt_degenerateExp_one lam).analyticAt.sub analyticAt_const
  have hu0 : u 0 = 0 := by simp [u]
  have hu_ts : TauCeti.taylorSeries u 0 = PowerSeries.degExp lam 1 - 1 := by
    rw [show u = (fun t : ℝ ↦ Real.degenerateExp lam 1 t) - fun _ ↦ (1 : ℝ) from rfl,
      TauCeti.taylorSeries_sub (hasFPowerSeriesAt_degenerateExp_one lam).analyticAt
        analyticAt_const,
      taylorSeries_degenerateExp_one lam, TauCeti.taylorSeries_const, map_one]
  let f₁ : ℝ → ℝ := fun z ↦ (1 - x * z)⁻¹ * ∫ ω, Real.degenerateExp lam (-Y ω) z ∂μ
  let g₁ : ℝ → ℝ := fun t ↦ (1 - x * u t)⁻¹
  let g₂ : ℝ → ℝ := fun t ↦ ∫ ω, Real.degenerateExp lam (-Y ω) (u t) ∂μ
  have hf₁_an : AnalyticAt ℝ f₁ 0 := analyticAt_probDegDerangementSecondEGF hY lam x
  have hg₁_an : AnalyticAt ℝ g₁ 0 :=
    (analyticAt_inv_one_sub_const_mul x).comp_of_eq hu_an hu0
  have hg₂_an : AnalyticAt ℝ g₂ 0 :=
    (analyticAt_integral_degenerateExp_neg hY lam).comp_of_eq hu_an hu0
  have hcomp_eq : f₁ ∘ u = g₂ * g₁ := by ext t; simp [f₁, g₁, g₂, mul_comm]
  have hts_lhs : TauCeti.taylorSeries (f₁ ∘ u) 0 =
      (PowerSeries.mk fun m ↦
          (m.factorial : ℝ)⁻¹ * probDegDerangementSecondPoly Y μ lam x m).subst
        (PowerSeries.degExp lam 1 - 1) := by
    rw [taylorSeries_comp_zero hf₁_an hu_an hu0, taylorSeries_probDegDerangementSecondEGF, hu_ts]
  have hts_g₁ : TauCeti.taylorSeries g₁ 0 =
      PowerSeries.mk fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ * degenerateFubiniPoly lam x k := by
    have hg₁_comp : g₁ = (fun z : ℝ ↦ (1 - 1 * z)⁻¹) ∘ (fun t : ℝ ↦ x * u t) := by
      ext t; simp [g₁]
    have hinv1 : TauCeti.taylorSeries (fun z : ℝ ↦ (1 - 1 * z)⁻¹) 0 =
        (PowerSeries.invOneSubPow ℝ 1).val := by
      rw [taylorSeries_inv_one_sub_const_mul 1]
      ext k
      rw [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose (S := ℝ) (d := 0),
        PowerSeries.coeff_mk, PowerSeries.coeff_mk, one_pow, Nat.zero_add, Nat.choose_zero_right,
        Nat.cast_one]
    have hxu_an : AnalyticAt ℝ (fun t : ℝ ↦ x * u t) 0 := analyticAt_const.mul hu_an
    have hxu_ts : TauCeti.taylorSeries (fun t : ℝ ↦ x * u t) 0 =
        PowerSeries.C x * (PowerSeries.degExp lam 1 - 1) := by
      rw [show (fun t : ℝ ↦ x * u t) = x • u from rfl, TauCeti.taylorSeries_smul, hu_ts,
        PowerSeries.smul_eq_C_mul]
    rw [hg₁_comp, taylorSeries_comp_zero (analyticAt_inv_one_sub_const_mul 1) hxu_an
        (by simp [hu0]),
      hinv1, hxu_ts, PowerSeries.invOneSubPow_one_subst_degExp]
    ext k; simp [one_div]
  have hts_g₂ : TauCeti.taylorSeries g₂ 0 =
      (PowerSeries.mk fun l : ℕ ↦
          (l.factorial : ℝ)⁻¹ *
            ((-1 : ℝ) ^ l * ∫ ω, Combinatorics.degenerateAscFactorial lam (Y ω) l ∂μ)).subst
        (PowerSeries.degExp lam 1 - 1) := by
    change TauCeti.taylorSeries ((fun z ↦ ∫ ω, Real.degenerateExp lam (-Y ω) z ∂μ) ∘ u) 0 = _
    rw [taylorSeries_comp_zero (analyticAt_integral_degenerateExp_neg hY lam) hu_an hu0,
      taylorSeries_integral_degenerateExp_neg hY lam, hu_ts]
  have hid := congrArg (PowerSeries.coeff n) (by
    rw [hcomp_eq, TauCeti.taylorSeries_mul hg₂_an hg₁_an] at hts_lhs
    exact hts_lhs :
      TauCeti.taylorSeries g₂ 0 * TauCeti.taylorSeries g₁ 0 =
        (PowerSeries.mk fun m ↦
            (m.factorial : ℝ)⁻¹ * probDegDerangementSecondPoly Y μ lam x m).subst
          (PowerSeries.degExp lam 1 - 1))
  rw [coeff_subst_degExp_sub_one, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hid
  have hid' := congrArg ((n.factorial : ℝ) * ·) hid
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [mul_inv_cancel_left₀ hn0] at hid'
  refine hid'.symm.trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hch : (n.choose j : ℝ) * j.factorial * (n - j).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn
  have hj0 : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hnj0 : ((n - j).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - j))
  rw [hts_g₂, hts_g₁, coeff_subst_degExp_sub_one, PowerSeries.coeff_mk]
  dsimp only
  rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  calc (n.factorial : ℝ) * (((j.factorial : ℝ)⁻¹ *
          ((-1 : ℝ) ^ l * (∫ ω, Combinatorics.degenerateAscFactorial lam (Y ω) l ∂μ) *
            degenerateStirlingSecond lam j l)) *
          (((n - j).factorial : ℝ)⁻¹ * degenerateFubiniPoly lam x (n - j)))
      = ((n.factorial : ℝ) * (j.factorial : ℝ)⁻¹ * ((n - j).factorial : ℝ)⁻¹) *
          ((-1 : ℝ) ^ l * (∫ ω, Combinatorics.degenerateAscFactorial lam (Y ω) l ∂μ) *
            degenerateStirlingSecond lam j l * degenerateFubiniPoly lam x (n - j)) := by ring
    _ = (n.choose j : ℝ) * (-1 : ℝ) ^ l *
          (∫ ω, Combinatorics.degenerateAscFactorial lam (Y ω) l ∂μ) *
          degenerateStirlingSecond lam j l * degenerateFubiniPoly lam x (n - j) := by
        rw [← hch]; field_simp [hj0, hnj0]

/-- Compositional-logarithm expansion of the probabilistic degenerate derangement polynomials of
the second kind in terms of unsigned degenerate Stirling numbers of the first kind
(Eq. `\eqref{41}`):
$D_{n, \lambda}^Y(x) = \sum_{j=0}^{n} \sum_{l=0}^{j} \binom{n}{j} {j \brack l}_\lambda (-1)^{n-j}
\langle 1 \rangle_{l, \lambda} E[\langle Y \rangle_{n-j, \lambda}] x^j$. -/
theorem theorem_2_12 {μ : Measure Ω} {Y : Ω → ℝ}
    (hY : (0 : ℝ) ∈ interior (integrableExpSet Y μ)) (lam x : ℝ) (n : ℕ) :
    probDegDerangementSecondPoly Y μ lam x n =
      ∑ j ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (j + 1),
        (n.choose j : ℝ) * Combinatorics.degUnsignedStirlingFirst lam j l *
          (-1 : ℝ) ^ (n - j) * Combinatorics.degenerateAscFactorial lam 1 l *
          (∫ ω, Combinatorics.degenerateAscFactorial lam (Y ω) (n - j) ∂μ) *
          x ^ j := by
  have hmul :
      TauCeti.taylorSeries
          (fun t : ℝ ↦ (1 - x * t)⁻¹ * ∫ ω, Real.degenerateExp lam (-Y ω) t ∂μ) 0 =
        PowerSeries.rescale x (PowerSeries.invOneSubPow ℝ 1).val *
          PowerSeries.mk fun k : ℕ ↦
            (k.factorial : ℝ)⁻¹ *
              ((-1 : ℝ) ^ k * ∫ ω, Combinatorics.degenerateAscFactorial lam (Y ω) k ∂μ) := by
    have hres : PowerSeries.mk (fun k : ℕ ↦ x ^ k) =
        PowerSeries.rescale x (PowerSeries.invOneSubPow ℝ 1).val := by
      ext k
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_rescale,
        PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose (S := ℝ) (d := 0), PowerSeries.coeff_mk,
        Nat.zero_add, Nat.choose_zero_right, Nat.cast_one, mul_one]
    rw [show (fun t : ℝ ↦ (1 - x * t)⁻¹ * ∫ ω, Real.degenerateExp lam (-Y ω) t ∂μ) =
          (fun t : ℝ ↦ (1 - x * t)⁻¹) * (fun t : ℝ ↦ ∫ ω, Real.degenerateExp lam (-Y ω) t ∂μ)
          from rfl,
      TauCeti.taylorSeries_mul (analyticAt_inv_one_sub_const_mul x)
        (analyticAt_integral_degenerateExp_neg hY lam),
      taylorSeries_inv_one_sub_const_mul x, hres, taylorSeries_integral_degenerateExp_neg hY lam]
  rw [probDegDerangementSecondPoly_def, hmul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hch : (n.choose j : ℝ) * j.factorial * (n - j).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn
  have hj0 : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hnj0 : ((n - j).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - j))
  dsimp only
  rw [coeff_rescale_invOneSubPow_one_eq_sum_degUnsignedStirlingFirst lam x j, PowerSeries.coeff_mk,
    Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  calc (n.factorial : ℝ) * (((j.factorial : ℝ)⁻¹ *
          (Combinatorics.degUnsignedStirlingFirst lam j l *
            Combinatorics.degenerateAscFactorial lam 1 l)) * x ^ j *
          (((n - j).factorial : ℝ)⁻¹ *
            ((-1 : ℝ) ^ (n - j) *
              ∫ ω, Combinatorics.degenerateAscFactorial lam (Y ω) (n - j) ∂μ)))
      = ((n.factorial : ℝ) * (j.factorial : ℝ)⁻¹ * ((n - j).factorial : ℝ)⁻¹) *
          Combinatorics.degUnsignedStirlingFirst lam j l * (-1 : ℝ) ^ (n - j) *
          Combinatorics.degenerateAscFactorial lam 1 l *
          (∫ ω, Combinatorics.degenerateAscFactorial lam (Y ω) (n - j) ∂μ) * x ^ j := by ring
    _ = (n.choose j : ℝ) * Combinatorics.degUnsignedStirlingFirst lam j l *
          (-1 : ℝ) ^ (n - j) * Combinatorics.degenerateAscFactorial lam 1 l *
          (∫ ω, Combinatorics.degenerateAscFactorial lam (Y ω) (n - j) ∂μ) * x ^ j := by
        rw [← hch]; field_simp [hj0, hnj0]

end SecondKindDerangement

end Papers.arxiv_2410_09394
