module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Catherine H. Cossaboom, "Hook length biases
   for self-conjugate partitions and partitions with distinct odd parts", arXiv:2406.18480,
   https://arxiv.org/abs/2406.18480, DOI: https://doi.org/10.1016/j.jnt.2025.02.002. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_18480.HookDefs

import PaperLib.NumberTheory.Transcendental.ElementaryValues

/-!
# Explicit Evaluation and Arithmetic Structure of `β*_t`

This module evaluates the Beta-type improper integrals `hookBetaIntegral (2 * m) c` and
parameterized sums `betaStarSum r s t` explicitly, proves the combinatorial weighted binomial
identities, establishes the closed-form formulas for `betaStar t` for even and odd `t`, and
deduces that `betaStar t ∈ ℚ(log 2)` for all `1 ≤ t` with `betaStar t ∈ ℚ ↔ 3 ∣ t`.

## Main declarations

- **Beta-integral & `S_{r,s}(t)` evaluation**: `hookBetaIntegral_even_eq`,
  `betaStarSum_eq_of_not_dvd`, `betaStarSum_eq_of_dvd`.
- **Elementary binomial-integral identities**: `sum_choose_alternating_div_eq`,
  `sum_choose_alternating_div_two_pow_eq`, `log_two_add_sum_eq_integral`.
- **Weighted binomial identities**: `binomidentity_even`, `binomidentity_odd`.
- **Weights, logarithmic integral & `Q_{r,s}(t)`**: `betaWeight1`, `betaWeight2`,
  `betaLogIntegral`, `mod3Sum`, `betaStarQ`, `betaStarSum_eq_Q_of_not_dvd`,
  `betaStarSum_eq_Q_add_integral_of_dvd`.
- **Explicit formula & rationality dichotomy**: `betaStar_eq_even`, `betaStar_eq_odd`,
  `betaStar_eq_rat_add_log_two`, `betaStar_mem_adjoin_log_two`, `betaStar_mem_rat_iff`.

## Source correspondence

Source file: `main.tex`:
- `\label{betastart}` (L818–832): `betaStar_eq_even`, `betaStar_eq_odd`.
- `\label{cor}` (L834–838): `betaStar_eq_rat_add_log_two`, `betaStar_mem_adjoin_log_two`,
  `betaStar_mem_rat_iff`.
- `\label{Srst}` (L855–859): `hookBetaIntegral_even_eq`, `betaStarSum_eq_of_not_dvd`,
  `betaStarSum_eq_of_dvd`.
- `\label{binomidentity}`, `\label{oddeq}` (L889–894):
  `binomidentity_even`, `binomidentity_odd`.
- `\label{almostthetheorem}` (L926–935, restricted to `r = 1 ∨ r = 2`):
  `betaWeight1`, `betaWeight2`, `betaLogIntegral`, `mod3Sum`, `betaStarQ`,
  `betaStarSum_eq_Q_of_not_dvd`, `betaStarSum_eq_Q_add_integral_of_dvd`.
- Helper identities from Craig--Dawsey--Han cited at L940, L943–945, L969:
  `sum_choose_alternating_div_eq`, `sum_choose_alternating_div_two_pow_eq`,
  `log_two_add_sum_eq_integral`.

## Formalization Notes

1. In `\label{oddeq}` (L893), the source prints `(-1)^{n-1/2}` without parentheses; the intended
   and proved exponent is `(n - 1) / 2` (companion disproof in `ErrataBeta.lean`).
2. In `\label{Srst}` (L857–858) and `\label{almostthetheorem}` (L926–935), the `6 ∣ (t - 2r + s)`
   branch requires `0 ≤ t - 2r + s`, and `\label{almostthetheorem}` holds for `r ∈ {1, 2}` (the
   only values used in `betaStar t`) and fails for `r ≥ 3` (e.g. `r = 3, t = 5, s = 1`; companion
   disproof in `ErrataBeta.lean`).
-/

@[expose] public section

open scoped BigOperators Finset

namespace Papers.arxiv_2406_18480

/-! ### Auxiliary Arithmetic Helpers -/

private lemma pow_eq_mul_pred {R : Type*} [CommSemiring R] (a : R) {k : ℕ} (hk : 1 ≤ k) :
    a ^ k = a * a ^ (k - 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel, pow_succ, mul_comm]

private lemma Icc_one_eq_map_range (m : ℕ) :
    Finset.Icc 1 m = (Finset.range m).map ⟨Nat.succ, Nat.succ_injective⟩ := by
  ext k
  simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨k - 1, by omega, by omega⟩, fun ⟨j, _, h⟩ ↦ by omega⟩

private lemma two_dvd_sub_of_modEq {t : ℕ} {s : ℤ} (h : (t : ℤ) ≡ s [ZMOD 2]) :
    (2 : ℤ) ∣ (t : ℤ) - s :=
  Int.modEq_zero_iff_dvd.mp (by simpa using h.sub_right s)

/-! ### Exact Evaluation of `hookBetaIntegral` and `betaStarSum` -/

private lemma integral_sub_one_pow_div_pow {m c : ℕ} (hm : 1 ≤ m) {y : ℝ} (hy : 0 < y) :
    ∫ u in y..2, (u - 1) ^ (m - 1) / u ^ c =
      ∑ i ∈ Finset.range m, ((m - 1).choose i : ℝ) * (-1 : ℝ) ^ i *
        if c = m - i then Real.log (2 / y)
        else (y ^ (-((c : ℤ) - m + i)) - (1 / 2 : ℝ) ^ ((c : ℤ) - m + i)) /
          (((c : ℤ) - m + i : ℤ) : ℝ) := by
  have hzero : (0 : ℝ) ∉ Set.uIcc y 2 := Set.notMem_uIcc_of_lt hy two_pos
  have hexp : ∀ u ∈ Set.uIcc y 2,
      (u - 1) ^ (m - 1) / u ^ c =
        ∑ i ∈ Finset.range m,
          (((m - 1).choose i : ℝ) * (-1 : ℝ) ^ i) * u ^ ((m - 1 - i : ℕ) - (c : ℤ)) := by
    intro u hu
    have hu0 : u ≠ 0 := fun h ↦ hzero (h ▸ hu)
    have hpow : (u - 1) ^ (m - 1) =
        ∑ i ∈ Finset.range m, ((m - 1).choose i : ℝ) * (-1 : ℝ) ^ i * u ^ (m - 1 - i) := by
      rw [show u - 1 = -1 + u by ring, add_pow, show m - 1 + 1 = m by omega]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hpow, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [mul_div_assoc, zpow_sub₀ hu0, zpow_natCast, zpow_natCast]
  rw [intervalIntegral.integral_congr hexp, intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have him : i < m := Finset.mem_range.mp hi
    rw [intervalIntegral.integral_const_mul]
    congr 1
    set d : ℤ := (c : ℤ) - m + i
    rw [show ((m - 1 - i : ℕ) : ℤ) - (c : ℤ) = -d - 1 by omega]
    by_cases hcm : c = m - i
    · rw [ite_eq_left hcm, show d = 0 by omega, neg_zero, zero_sub,
        show (fun u : ℝ ↦ u ^ (-1 : ℤ)) = fun u : ℝ ↦ u⁻¹ from funext zpow_neg_one,
        integral_inv_of_pos hy two_pos]
    · rw [ite_eq_right hcm]
      have hd0 : d ≠ 0 := by omega
      rw [integral_zpow (Or.inr ⟨by omega, hzero⟩), show -d - 1 + 1 = -d by ring,
        show (2 : ℝ) ^ (-d) = (1 / 2 : ℝ) ^ d by rw [one_div, inv_zpow', zpow_neg],
        show ((-d - 1 : ℤ) : ℝ) + 1 = -(d : ℝ) by push_cast; ring]
      have hdR : (d : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hd0
      field_simp [hdR]; ring
  · intro i _
    exact (continuousOn_const.mul ((continuousOn_zpow₀ _).mono
      fun u hu h ↦ hzero (h ▸ hu))).intervalIntegrable

private lemma intervalIntegral_hookBeta_eq {m c : ℕ} (hm : 1 ≤ m) (b : ℝ) :
    ∫ x in (0 : ℝ)..b, Real.exp (-((2 * m : ℕ) : ℝ) * x) / (1 + Real.exp (-2 * x)) ^ c =
      (1 / 2 : ℝ) * ∫ u in (1 + Real.exp (-2 * b))..2, (u - 1) ^ (m - 1) / u ^ c := by
  let f : ℝ → ℝ := fun x ↦ 1 + Real.exp (-2 * x)
  let f' : ℝ → ℝ := fun x ↦ -2 * Real.exp (-2 * x)
  let g : ℝ → ℝ := fun u ↦ -(1 / 2 : ℝ) * ((u - 1) ^ (m - 1) / u ^ c)
  have hf : ∀ x ∈ Set.uIcc (0 : ℝ) b, HasDerivAt f (f' x) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ -2 * t) (-2) x := by
      simpa using (hasDerivAt_id x).const_mul (-2 : ℝ)
    simpa [f, f', mul_comm] using (h1.exp).const_add (1 : ℝ)
  have hf' : ContinuousOn f' (Set.uIcc (0 : ℝ) b) :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).continuousOn
  have hg : ContinuousOn g (f '' Set.uIcc (0 : ℝ) b) :=
    continuousOn_const.mul <|
      (((continuous_id.sub continuous_const).pow _).continuousOn).div
        (continuous_pow c).continuousOn fun u ⟨_, _, hx⟩ ↦ hx ▸ pow_ne_zero c (by positivity)
  have hcomp := intervalIntegral.integral_comp_mul_deriv' hf hf' hg
  have hfun : (fun x : ℝ ↦ (g ∘ f) x * f' x) =
      fun x : ℝ ↦ Real.exp (-((2 * m : ℕ) : ℝ) * x) / (1 + Real.exp (-2 * x)) ^ c := by
    ext x; simp only [Function.comp_apply, g, f, f', add_sub_cancel_left]
    have hexp : Real.exp (-2 * x) ^ (m - 1) * Real.exp (-2 * x) =
        Real.exp (-((2 * m : ℕ) : ℝ) * x) := by
      rw [← pow_succ, show m - 1 + 1 = m by omega, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    calc -(1 / 2 : ℝ) * (Real.exp (-2 * x) ^ (m - 1) / (1 + Real.exp (-2 * x)) ^ c) *
          (-2 * Real.exp (-2 * x))
        = (Real.exp (-2 * x) ^ (m - 1) * Real.exp (-2 * x)) / (1 + Real.exp (-2 * x)) ^ c := by
          ring
      _ = _ := by rw [hexp]
  rw [hfun] at hcomp
  rw [hcomp, show f 0 = 2 by simp [f]; norm_num, intervalIntegral.integral_symm,
    intervalIntegral.integral_const_mul]; ring

/-- Exact closed-form evaluation of `hookBetaIntegral (2 * m) c` for `1 ≤ m` via the substitution
`u = 1 + exp (-2 * x)`. -/
theorem hookBetaIntegral_even_eq {m c : ℕ} (hm : 1 ≤ m) :
    hookBetaIntegral (2 * m) c =
      (1 / 2 : ℝ) * ∑ i ∈ Finset.range m, ((m - 1).choose i : ℝ) * (-1 : ℝ) ^ i *
        if c = m - i then Real.log 2
        else (1 - (1 / 2 : ℝ) ^ ((c : ℤ) - m + i)) / (((c : ℤ) - m + i : ℤ) : ℝ) := by
  have htend_lhs : Filter.Tendsto
      (fun b : ℝ ↦ ∫ x in (0 : ℝ)..b,
        Real.exp (-((2 * m : ℕ) : ℝ) * x) / (1 + Real.exp (-2 * x)) ^ c)
      Filter.atTop (nhds (hookBetaIntegral (2 * m) c)) :=
    hookBetaIntegral_def (2 * m) c ▸
      MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0
        (integrableOn_hookBetaIntegral (by omega) c) Filter.tendsto_id
  have hy_tend :
      Filter.Tendsto (fun b : ℝ ↦ 1 + Real.exp (-2 * b)) Filter.atTop (nhds (1 : ℝ)) := by
    have h1 : Filter.Tendsto (fun b : ℝ ↦ -2 * b) Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0) Filter.tendsto_id
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (Real.tendsto_exp_atBot.comp h1)
  have htend_rhs : Filter.Tendsto
      (fun b : ℝ ↦ (1 / 2 : ℝ) * ∑ i ∈ Finset.range m, ((m - 1).choose i : ℝ) * (-1 : ℝ) ^ i *
        if c = m - i then Real.log (2 / (1 + Real.exp (-2 * b)))
        else ((1 + Real.exp (-2 * b)) ^ (-((c : ℤ) - m + i)) -
            (1 / 2 : ℝ) ^ ((c : ℤ) - m + i)) / (((c : ℤ) - m + i : ℤ) : ℝ))
      Filter.atTop
      (nhds ((1 / 2 : ℝ) * ∑ i ∈ Finset.range m, ((m - 1).choose i : ℝ) * (-1 : ℝ) ^ i *
        if c = m - i then Real.log 2
        else (1 - (1 / 2 : ℝ) ^ ((c : ℤ) - m + i)) / (((c : ℤ) - m + i : ℤ) : ℝ))) := by
    refine Filter.Tendsto.const_mul (1 / 2 : ℝ) (tendsto_finsetSum _ fun i _ ↦
      Filter.Tendsto.const_mul _ ?_)
    by_cases hcm : c = m - i
    · simp only [ite_eq_left hcm]
      have hdiv : Filter.Tendsto (fun b : ℝ ↦ 2 / (1 + Real.exp (-2 * b))) Filter.atTop
          (nhds (2 : ℝ)) := by
        simpa only [div_eq_mul_inv, inv_one, mul_one] using
          (hy_tend.inv₀ one_ne_zero).const_mul (2 : ℝ)
      exact (Real.continuousAt_log (by norm_num : (2 : ℝ) ≠ 0)).tendsto.comp hdiv
    · simp only [ite_eq_right hcm]
      have hzpow := (continuousAt_zpow₀ (1 : ℝ) (-((c : ℤ) - m + i))
        (Or.inl one_ne_zero)).tendsto.comp hy_tend
      simpa only [Function.comp_def, one_zpow] using (hzpow.sub tendsto_const_nhds).div_const _
  refine tendsto_nhds_unique (htend_lhs.congr fun b ↦ ?_) htend_rhs
  rw [intervalIntegral_hookBeta_eq hm b,
    integral_sub_one_pow_div_pow hm (by positivity : 0 < 1 + Real.exp (-2 * b))]

private lemma betaStarSum_term_eq_of_lt {r t k : ℕ} {s : ℤ} (hr : 1 ≤ r)
    (hpar : (t : ℤ) ≡ s [ZMOD 2]) (hk : 6 * (k : ℤ) < (t : ℤ) - 2 * (r : ℤ) + s) :
    hookBetaIntegral (2 * (2 * k + r)) (((t : ℤ) - 2 * (k : ℤ) + s) / 2).toNat =
      (1 / 2 : ℝ) * ∑ i ∈ Finset.range (2 * k + r), ((2 * k + r - 1).choose i : ℝ) * (-1 : ℝ) ^ i /
        ((((t : ℤ) + s) / 2 - 3 * (k : ℤ) - (r : ℤ) + (i : ℤ) : ℤ) : ℝ) *
        (1 - (1 / 2 : ℝ) ^ (((t : ℤ) + s) / 2 - 3 * (k : ℤ) - (r : ℤ) + (i : ℤ))) := by
  rw [hookBetaIntegral_even_eq (by omega)]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have him : i < 2 * k + r := Finset.mem_range.mp hi
  have h2dvd := two_dvd_sub_of_modEq hpar
  rw [ite_eq_right (by omega : (((t : ℤ) - 2 * (k : ℤ) + s) / 2).toNat ≠ 2 * k + r - i),
    show ((((t : ℤ) - 2 * (k : ℤ) + s) / 2).toNat : ℤ) - ((2 * k + r : ℕ) : ℤ) + (i : ℤ) =
      ((t : ℤ) + s) / 2 - 3 * (k : ℤ) - (r : ℤ) + (i : ℤ) by omega]
  ring

/-- Evaluation of `betaStarSum r s t` when `6 ∤ (t - 2r + s)` (`t ≡ s (mod 2)`, `1 ≤ r`). -/
theorem betaStarSum_eq_of_not_dvd {r t : ℕ} {s : ℤ} (hr : 1 ≤ r)
    (hpar : (t : ℤ) ≡ s [ZMOD 2]) (hndvd : ¬ (6 : ℤ) ∣ (t : ℤ) - 2 * (r : ℤ) + s) :
    betaStarSum r s t =
      (1 / 2 : ℝ) * ∑ k ∈ Finset.range (((t : ℤ) - 2 * (r : ℤ) + s) / 6 + 1).toNat,
        (((((t : ℤ) - 2 * (k : ℤ) - 2 + s) / 2).toNat.choose (2 * k + r - 1) : ℕ) : ℝ) *
          ∑ i ∈ Finset.range (2 * k + r), ((2 * k + r - 1).choose i : ℝ) * (-1 : ℝ) ^ i /
            ((((t : ℤ) + s) / 2 - 3 * (k : ℤ) - (r : ℤ) + (i : ℤ) : ℤ) : ℝ) *
            (1 - (1 / 2 : ℝ) ^ (((t : ℤ) + s) / 2 - 3 * (k : ℤ) - (r : ℤ) + (i : ℤ))) := by
  rw [betaStarSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have := Finset.mem_range.mp hk
  have hlt : 6 * (k : ℤ) < (t : ℤ) - 2 * (r : ℤ) + s :=
    lt_of_le_of_ne (by omega) fun heq ↦ hndvd ⟨k, by omega⟩
  rw [betaStarSum_term_eq_of_lt hr hpar hlt]; ring

/-- Evaluation of `betaStarSum r s t` when `0 ≤ t - 2r + s` and `6 ∣ (t - 2r + s)`
(`t ≡ s (mod 2)`, `1 ≤ r`). -/
theorem betaStarSum_eq_of_dvd {r t : ℕ} {s : ℤ} (hr : 1 ≤ r)
    (hpar : (t : ℤ) ≡ s [ZMOD 2]) (hnonneg : 0 ≤ (t : ℤ) - 2 * (r : ℤ) + s)
    (hdvd : (6 : ℤ) ∣ (t : ℤ) - 2 * (r : ℤ) + s) :
    betaStarSum r s t =
      (1 / 2 : ℝ) * (Real.log 2 +
        (∑ k ∈ Finset.range (((t : ℤ) - 2 * (r : ℤ) + s) / 6).toNat,
          (((((t : ℤ) - 2 * (k : ℤ) - 2 + s) / 2).toNat.choose (2 * k + r - 1) : ℕ) : ℝ) *
            ∑ i ∈ Finset.range (2 * k + r), ((2 * k + r - 1).choose i : ℝ) * (-1 : ℝ) ^ i /
              ((((t : ℤ) + s) / 2 - 3 * (k : ℤ) - (r : ℤ) + (i : ℤ) : ℤ) : ℝ) *
              (1 - (1 / 2 : ℝ) ^ (((t : ℤ) + s) / 2 - 3 * (k : ℤ) - (r : ℤ) + (i : ℤ)))) +
        ∑ i ∈ Finset.Icc 1 ((((t : ℤ) + (r : ℤ) + s) / 3 - 1).toNat),
          ((((((t : ℤ) + (r : ℤ) + s) / 3 - 1).toNat).choose i : ℕ) : ℝ) * (-1 : ℝ) ^ i /
            (i : ℝ) * (1 - (1 / 2 : ℝ) ^ i)) := by
  set K : ℕ := (((t : ℤ) - 2 * (r : ℤ) + s) / 6).toNat
  have hK : 6 * (K : ℤ) = (t : ℤ) - 2 * (r : ℤ) + s := by
    rcases hdvd with ⟨q, hq⟩; have : K = q.toNat := by dsimp [K]; rw [hq]; omega
    omega
  rw [betaStarSum_def, show (((t : ℤ) - 2 * (r : ℤ) + s) / 6 + 1).toNat = K + 1 by omega,
    Finset.sum_range_succ]
  have hhead : ∑ k ∈ Finset.range K,
      (((((t : ℤ) - 2 * (k : ℤ) - 2 + s) / 2).toNat.choose (2 * k + r - 1) : ℕ) : ℝ) *
        hookBetaIntegral (2 * (2 * k + r)) (((t : ℤ) - 2 * (k : ℤ) + s) / 2).toNat =
      (1 / 2 : ℝ) * ∑ k ∈ Finset.range K,
        (((((t : ℤ) - 2 * (k : ℤ) - 2 + s) / 2).toNat.choose (2 * k + r - 1) : ℕ) : ℝ) *
          ∑ i ∈ Finset.range (2 * k + r), ((2 * k + r - 1).choose i : ℝ) * (-1 : ℝ) ^ i /
            ((((t : ℤ) + s) / 2 - 3 * (k : ℤ) - (r : ℤ) + (i : ℤ) : ℤ) : ℝ) *
            (1 - (1 / 2 : ℝ) ^ (((t : ℤ) + s) / 2 - 3 * (k : ℤ) - (r : ℤ) + (i : ℤ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have := Finset.mem_range.mp hk
    rw [betaStarSum_term_eq_of_lt hr hpar (by omega)]; ring
  set M : ℕ := (((t : ℤ) + (r : ℤ) + s) / 3 - 1).toNat
  have hM : M = 2 * K + r - 1 := by omega
  have hlast :
      (((((t : ℤ) - 2 * (K : ℤ) - 2 + s) / 2).toNat.choose (2 * K + r - 1) : ℕ) : ℝ) *
        hookBetaIntegral (2 * (2 * K + r)) (((t : ℤ) - 2 * (K : ℤ) + s) / 2).toNat =
      (1 / 2 : ℝ) * (Real.log 2 +
        ∑ i ∈ Finset.Icc 1 M, ((M.choose i : ℕ) : ℝ) * (-1 : ℝ) ^ i / (i : ℝ) *
          (1 - (1 / 2 : ℝ) ^ i)) := by
    rw [show (((t : ℤ) - 2 * (K : ℤ) - 2 + s) / 2).toNat = 2 * K + r - 1 by omega,
      Nat.choose_self, Nat.cast_one, one_mul,
      show (((t : ℤ) - 2 * (K : ℤ) + s) / 2).toNat = 2 * K + r by omega,
      hookBetaIntegral_even_eq (by omega : 1 ≤ 2 * K + r)]
    congr 1
    rw [show 2 * K + r = M + 1 by omega, Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, Nat.sub_zero, ite_true,
      one_mul, add_comm (Real.log 2)]
    congr 1
    rw [Icc_one_eq_map_range, Finset.sum_map]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjM : j < M := Finset.mem_range.mp hj
    simp only [Function.Embedding.coeFn_mk, Nat.succ_eq_add_one]
    rw [show M + 1 - 1 = M by omega, ite_eq_right (by omega : M + 1 ≠ M + 1 - (j + 1)),
      show ((M + 1 : ℕ) : ℤ) - ((M + 1 : ℕ) : ℤ) + ((j + 1 : ℕ) : ℤ) = ((j + 1 : ℕ) : ℤ) by omega,
      zpow_natCast, Int.cast_natCast]; ring
  rw [hhead, hlast]; ring

/-! ### Elementary Binomial-Integral Identities -/

private lemma integral_pow_mul_one_sub_pow_eq_sum {a : ℕ} (ha : 1 ≤ a) (m : ℕ) (x : ℝ) :
    ∫ u in (0 : ℝ)..x, u ^ (a - 1) * (1 - u) ^ m =
      ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * (-1 : ℝ) ^ i * x ^ (a + i) / (a + i : ℝ) := by
  have hfun : (fun u : ℝ ↦ u ^ (a - 1) * (1 - u) ^ m) =
      fun u : ℝ ↦ ∑ i ∈ Finset.range (m + 1),
        ((m.choose i : ℝ) * (-1 : ℝ) ^ i) * u ^ (a + i - 1) := by
    ext u; rw [show (1 - u) ^ m = (-u + 1) ^ m by ring, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow,
      show a + i - 1 = (a - 1) + i by omega, pow_add]; ring
  rw [hfun, intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, integral_pow, show a + i - 1 + 1 = a + i by omega,
      zero_pow (by omega), sub_zero,
      show ((a + i - 1 : ℕ) : ℝ) + 1 = (a : ℝ) + (i : ℝ) by
        exact_mod_cast (by omega : a + i - 1 + 1 = a + i)]; ring
  · intro _ _; exact (continuous_const.mul (continuous_pow _)).intervalIntegrable _ _

private lemma integral_pow_mul_one_sub_pow_succ {a : ℕ} (ha : 1 ≤ a) (m : ℕ) (x : ℝ) :
    ∫ u in (0 : ℝ)..x, u ^ (a - 1) * (1 - u) ^ (m + 1) =
      x ^ a * (1 - x) ^ (m + 1) / (a : ℝ) +
        ((m + 1 : ℕ) : ℝ) / (a : ℝ) * ∫ u in (0 : ℝ)..x, u ^ a * (1 - u) ^ m := by
  let u : ℝ → ℝ := fun t ↦ (1 - t) ^ (m + 1)
  let u' : ℝ → ℝ := fun t ↦ -((m + 1 : ℕ) : ℝ) * (1 - t) ^ m
  let v : ℝ → ℝ := fun t ↦ t ^ a / (a : ℝ)
  let v' : ℝ → ℝ := fun t ↦ t ^ (a - 1)
  have ha0 : a ≠ 0 := by omega
  have huu' : ∀ t ∈ Set.Ioo (min 0 x) (max 0 x), HasDerivAt u (u' t) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    convert h1.pow (m + 1) using 1; dsimp [u']; push_cast; ring
  have hvv' : ∀ t ∈ Set.Ioo (min 0 x) (max 0 x), HasDerivAt v (v' t) t := fun t _ ↦ by
    have haR : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha0
    simpa [v, v', mul_div_cancel_left₀ _ haR] using (hasDerivAt_pow a t).div_const (a : ℝ)
  have hu : ContinuousOn u (Set.uIcc 0 x) :=
    ((continuous_const.sub continuous_id).pow _).continuousOn
  have hv : ContinuousOn v (Set.uIcc 0 x) := ((continuous_pow a).div_const _).continuousOn
  have hu' : IntervalIntegrable u' MeasureTheory.volume 0 x :=
    (continuous_const.mul ((continuous_const.sub continuous_id).pow m)).intervalIntegrable 0 x
  have hv' : IntervalIntegrable v' MeasureTheory.volume 0 x :=
    (continuous_pow (a - 1)).intervalIntegrable 0 x
  have hibp :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hu hv huu' hvv' hu' hv'
  have hL : ∫ t in (0 : ℝ)..x, u t * v' t = ∫ t in (0 : ℝ)..x, t ^ (a - 1) * (1 - t) ^ (m + 1) :=
    intervalIntegral.integral_congr fun t _ ↦ by simp [u, v', mul_comm]
  have hR : ∫ t in (0 : ℝ)..x, u' t * v t =
      -(((m + 1 : ℕ) : ℝ) / (a : ℝ)) * ∫ t in (0 : ℝ)..x, t ^ a * (1 - t) ^ m := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ ↦ by simp [u', v]; ring
  rw [hL, hR] at hibp
  rw [hibp, show v 0 = 0 by simp [v, zero_pow ha0], mul_zero, sub_zero]
  simp only [u, v]; ring

private lemma choose_succ_mul_eq (a m : ℕ) :
    ((a + m + 1).choose m : ℝ) * ((a + 1 : ℕ) : ℝ) =
      ((a + m + 1).choose (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) := by
  exact_mod_cast (by
    have h := Nat.choose_succ_right_eq (a + m + 1) m
    rw [show a + m + 1 - m = a + 1 by omega] at h
    exact h.symm : (a + m + 1).choose m * (a + 1) = (a + m + 1).choose (m + 1) * (m + 1))

private lemma integral_zero_one_pow_mul_one_sub_pow (m : ℕ) :
    ∀ a : ℕ, 1 ≤ a →
      ∫ u in (0 : ℝ)..1, u ^ (a - 1) * (1 - u) ^ m =
        1 / ((a : ℝ) * ((a + m).choose m : ℝ)) := by
  induction m with
  | zero =>
    intro a ha
    rw [show (fun u : ℝ ↦ u ^ (a - 1) * (1 - u) ^ 0) = fun u ↦ u ^ (a - 1) by ext; simp,
      integral_pow, show a - 1 + 1 = a by omega, one_pow, zero_pow (by omega : a ≠ 0), sub_zero,
      add_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      show ((a - 1 : ℕ) : ℝ) + 1 = (a : ℝ) by exact_mod_cast (by omega : a - 1 + 1 = a)]
  | succ m ih =>
    intro a ha
    rw [integral_pow_mul_one_sub_pow_succ ha m 1, sub_self, zero_pow (Nat.succ_ne_zero m),
      mul_zero, zero_div, zero_add]
    have hih := ih (a + 1) (by omega)
    rw [show a + 1 - 1 = a by omega] at hih
    rw [hih, show a + 1 + m = a + m + 1 by omega, show a + (m + 1) = a + m + 1 by omega]
    have hch := choose_succ_mul_eq a m
    have haR : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have ha1R : ((a + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hc1 : ((a + m + 1).choose m : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hc2 : ((a + m + 1).choose (m + 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    field_simp [haR, ha1R, hc1, hc2]; linear_combination -hch

/-- Alternating binomial-reciprocal identity: for `1 ≤ a` and `m : ℕ`,
`∑ i = 0..m, C(m, i) * (-1)^i / (a + i) = 1 / (a * C(a + m, m))`. -/
theorem sum_choose_alternating_div_eq {a : ℕ} (ha : 1 ≤ a) (m : ℕ) :
    ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * (-1 : ℝ) ^ i / (a + i : ℝ) =
      1 / ((a : ℝ) * ((a + m).choose m : ℝ)) := by
  have h := integral_pow_mul_one_sub_pow_eq_sum ha m 1
  simp only [one_pow, mul_one] at h
  rw [← h, integral_zero_one_pow_mul_one_sub_pow m a ha]

private lemma half_pow_choose_telescope {a : ℕ} (ha : 1 ≤ a) (m : ℕ) :
    ((a + m + 1).choose (m + 1) : ℝ) / (2 : ℝ) ^ (a + m + 1) +
      ∑ j ∈ Finset.range (m + 1), ((a + j).choose j : ℝ) / (2 : ℝ) ^ (a + 1 + j) =
    ∑ j ∈ Finset.range (m + 2), ((a - 1 + j).choose j : ℝ) / (2 : ℝ) ^ (a + j) := by
  induction m with
  | zero =>
    rw [Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [add_zero, Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one]
    rw [show a - 1 + 1 = a by omega, Nat.choose_one_right, pow_succ]; push_cast; ring
  | succ m ih =>
    rw [Finset.sum_range_succ (f := fun j ↦ ((a + j).choose j : ℝ) / (2 : ℝ) ^ (a + 1 + j)),
      Finset.sum_range_succ (f := fun j ↦ ((a - 1 + j).choose j : ℝ) / (2 : ℝ) ^ (a + j)), ← ih]
    have hpas : ((a + m + 1 + 1).choose (m + 1 + 1) : ℝ) =
        ((a + m + 1).choose (m + 1) : ℝ) + ((a - 1 + (m + 2)).choose (m + 2) : ℝ) := by
      rw [show a - 1 + (m + 2) = a + m + 1 by omega]
      exact_mod_cast Nat.choose_succ_succ (a + m + 1) (m + 1)
    rw [show a + (m + 1) + 1 = a + m + 1 + 1 by omega,
      show a + 1 + (m + 1) = a + m + 1 + 1 by omega,
      show a + (m + 2) = a + m + 1 + 1 by omega,
      show a + (m + 1) = a + m + 1 by omega, hpas, pow_succ]; ring

private lemma integral_zero_half_pow_mul_one_sub_pow (m : ℕ) :
    ∀ a : ℕ, 1 ≤ a →
      ((a + m).choose m : ℝ) * ∫ u in (0 : ℝ)..(1 / 2 : ℝ), u ^ (a - 1) * (1 - u) ^ m =
        (1 / (a : ℝ)) *
          ∑ j ∈ Finset.range (m + 1), ((a - 1 + j).choose j : ℝ) / (2 : ℝ) ^ (a + j) := by
  induction m with
  | zero =>
    intro a ha
    rw [add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Finset.sum_range_one, add_zero,
      Nat.choose_zero_right, Nat.cast_one,
      show (fun u : ℝ ↦ u ^ (a - 1) * (1 - u) ^ 0) = fun u ↦ u ^ (a - 1) by ext; simp,
      integral_pow, show a - 1 + 1 = a by omega, zero_pow (by omega : a ≠ 0), sub_zero,
      one_div_pow,
      show ((a - 1 : ℕ) : ℝ) + 1 = (a : ℝ) by exact_mod_cast (by omega : a - 1 + 1 = a)]
    ring
  | succ m ih =>
    intro a ha
    rw [integral_pow_mul_one_sub_pow_succ ha m (1 / 2 : ℝ),
      show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, ← pow_add, mul_add]
    have hch := choose_succ_mul_eq a m
    have hih := ih (a + 1) (by omega); rw [show a + 1 - 1 = a by omega] at hih
    have ha1R : ((a + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hstep : ((a + (m + 1)).choose (m + 1) : ℝ) *
        (((m + 1 : ℕ) : ℝ) / (a : ℝ) * ∫ u in (0 : ℝ)..(1 / 2 : ℝ), u ^ a * (1 - u) ^ m) =
        (1 / (a : ℝ)) *
          ∑ j ∈ Finset.range (m + 1), ((a + j).choose j : ℝ) / (2 : ℝ) ^ (a + 1 + j) := by
      calc ((a + (m + 1)).choose (m + 1) : ℝ) *
            (((m + 1 : ℕ) : ℝ) / (a : ℝ) * ∫ u in (0 : ℝ)..(1 / 2 : ℝ), u ^ a * (1 - u) ^ m)
          = (1 / (a : ℝ)) * ((((a + m + 1).choose (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ)) *
              ∫ u in (0 : ℝ)..(1 / 2 : ℝ), u ^ a * (1 - u) ^ m) := by
                rw [show a + (m + 1) = a + m + 1 by omega]; ring
        _ = (1 / (a : ℝ)) * (((a + 1 : ℕ) : ℝ) * (((a + 1 + m).choose m : ℝ) *
              ∫ u in (0 : ℝ)..(1 / 2 : ℝ), u ^ a * (1 - u) ^ m)) := by
              rw [← hch, show a + 1 + m = a + m + 1 by omega]; ring
        _ = (1 / (a : ℝ)) * (((a + 1 : ℕ) : ℝ) * ((1 / ((a + 1 : ℕ) : ℝ)) *
              ∑ j ∈ Finset.range (m + 1), ((a + j).choose j : ℝ) / (2 : ℝ) ^ (a + 1 + j))) := by
              rw [hih]
        _ = _ := by rw [← mul_assoc ((a + 1 : ℕ) : ℝ), mul_one_div_cancel ha1R, one_mul]
    rw [hstep, show a + (m + 1) = a + m + 1 by omega, one_div_pow, ← half_pow_choose_telescope ha m]
    ring

/-- Alternating binomial-reciprocal identity weighted by `2 ^ (-(a + i))`: for `1 ≤ a` and `m : ℕ`,
`C(a + m, m) * ∑ i = 0..m, C(m, i) * (-1)^i / ((a + i) * 2^(a + i))` equals
`(1 / a) * ∑ j = 0..m, C(a - 1 + j, j) / 2^(a + j)`. -/
theorem sum_choose_alternating_div_two_pow_eq {a : ℕ} (ha : 1 ≤ a) (m : ℕ) :
    ((a + m).choose m : ℝ) *
      ∑ i ∈ Finset.range (m + 1),
        (m.choose i : ℝ) * (-1 : ℝ) ^ i / ((a + i : ℝ) * (2 : ℝ) ^ (a + i)) =
      (1 / (a : ℝ)) *
        ∑ j ∈ Finset.range (m + 1), ((a - 1 + j).choose j : ℝ) / (2 : ℝ) ^ (a + j) := by
  have h := integral_pow_mul_one_sub_pow_eq_sum ha m (1 / 2 : ℝ)
  have hsum :
      ∑ i ∈ Finset.range (m + 1),
        (m.choose i : ℝ) * (-1 : ℝ) ^ i / ((a + i : ℝ) * (2 : ℝ) ^ (a + i)) =
      ∑ i ∈ Finset.range (m + 1),
        (m.choose i : ℝ) * (-1 : ℝ) ^ i * (1 / 2 : ℝ) ^ (a + i) / (a + i : ℝ) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [one_div_pow, mul_one_div, div_div, mul_comm ((2 : ℝ) ^ (a + i))]
  rw [hsum, ← h, integral_zero_half_pow_mul_one_sub_pow m a ha]

/-- Integral representation of the logarithmic tail sum: for every `m : ℕ`,
`log 2 + ∑ i = 1..m, C(m, i) * (-1)^i / i * (1 - (1 / 2)^i) = ∫ x in (1/2)..1, (1 - x)^m / x`. -/
theorem log_two_add_sum_eq_integral (m : ℕ) :
    Real.log 2 +
      ∑ i ∈ Finset.Icc 1 m, (m.choose i : ℝ) * (-1 : ℝ) ^ i / (i : ℝ) *
        (1 - (1 / 2 : ℝ) ^ i) =
      ∫ x in (1 / 2 : ℝ)..1, (1 - x) ^ m / x := by
  have hmem0 : (0 : ℝ) ∉ Set.uIcc (1 / 2 : ℝ) 1 :=
    Set.notMem_uIcc_of_lt (by norm_num) one_pos
  have hfun : ∀ x ∈ Set.uIcc (1 / 2 : ℝ) 1,
      (1 - x) ^ m / x =
        x⁻¹ + ∑ i ∈ Finset.Icc 1 m, ((m.choose i : ℝ) * (-1 : ℝ) ^ i) * x ^ (i - 1) := by
    intro x hx
    have hx0 : x ≠ 0 := fun h ↦ hmem0 (h ▸ hx)
    have hpow :
        (1 - x) ^ m = 1 + ∑ i ∈ Finset.Icc 1 m, (m.choose i : ℝ) * (-1 : ℝ) ^ i * x ^ i := by
      rw [show (1 - x) ^ m = (-x + 1) ^ m by ring, add_pow, Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_pow, mul_one, add_comm (1 : ℝ)]
      congr 1; rw [Icc_one_eq_map_range, Finset.sum_map]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Function.Embedding.coeFn_mk, Nat.succ_eq_add_one]
      rw [show (-x) ^ (j + 1) = (-1 : ℝ) ^ (j + 1) * x ^ (j + 1) by
        rw [← mul_pow]; congr 1; ring]; ring
    rw [hpow, add_div, one_div, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    rw [show x ^ i = x ^ (i - 1) * x by rw [← pow_succ, show i - 1 + 1 = i by omega],
      mul_div_assoc, mul_div_cancel_right₀ _ hx0]
  rw [intervalIntegral.integral_congr hfun, intervalIntegral.integral_add]
  · rw [integral_inv_of_pos (by norm_num) one_pos, show (1 : ℝ) / (1 / 2) = 2 by norm_num,
      intervalIntegral.integral_finsetSum]
    · congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      rw [intervalIntegral.integral_const_mul, integral_pow, show i - 1 + 1 = i by omega, one_pow,
        show ((i - 1 : ℕ) : ℝ) + 1 = (i : ℝ) by exact_mod_cast (by omega : i - 1 + 1 = i)]; ring
    · intro _ _; exact (continuous_const.mul (continuous_pow _)).intervalIntegrable _ _
  · exact ((continuousOn_inv₀ (G₀ := ℝ)).mono fun x hx h ↦ hmem0 (h ▸ hx)).intervalIntegrable
  · exact (continuous_finsetSum _ fun _ _ ↦
      continuous_const.mul (continuous_pow _)).intervalIntegrable _ _

/-! ### Combinatorial Weighted Binomial Identities -/

private def evenBinSum (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n + 1), (n - i - 1).choose (2 * i) * 2 ^ i

private def oddBinSum (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n + 1), (n - i).choose (2 * i + 1) * 2 ^ i

private lemma oddBinSum_succ (n : ℕ) :
    oddBinSum (n + 1) = oddBinSum n + evenBinSum (n + 1) := by
  dsimp [oddBinSum, evenBinSum]
  rw [Finset.sum_range_succ (f := fun i ↦ (n + 1 - i).choose (2 * i + 1) * 2 ^ i),
    show n + 1 - (n + 1) = 0 by omega, Nat.choose_zero_succ, zero_mul, add_zero,
    Finset.sum_range_succ (f := fun i ↦ (n + 1 - i - 1).choose (2 * i) * 2 ^ i),
    show n + 1 - (n + 1) - 1 = 0 by omega,
    Nat.choose_eq_zero_of_lt (by omega : 0 < 2 * (n + 1)), zero_mul, add_zero,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [show n + 1 - i - 1 = n - i by omega, show n + 1 - i = (n - i) + 1 by omega,
    Nat.choose_succ_succ]; ring

private lemma evenBinSum_succ {n : ℕ} (hn : 2 ≤ n) :
    evenBinSum (n + 1) = evenBinSum n + 2 * oddBinSum (n - 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [evenBinSum, oddBinSum, Nat.add_sub_cancel]
  rw [Finset.sum_range_succ' (f := fun i ↦ (m + 2 + 1 - i - 1).choose (2 * i) * 2 ^ i),
    Finset.sum_range_succ' (f := fun i ↦ (m + 2 - i - 1).choose (2 * i) * 2 ^ i)]
  simp only [Nat.sub_zero, Nat.mul_zero, Nat.choose_zero_right, pow_zero, mul_one]
  suffices htail :
      ∑ k ∈ Finset.range (m + 3), (m + 3 - (k + 1) - 1).choose (2 * (k + 1)) * 2 ^ (k + 1) =
        ∑ k ∈ Finset.range (m + 2), (m + 2 - (k + 1) - 1).choose (2 * (k + 1)) * 2 ^ (k + 1) +
          2 * ∑ i ∈ Finset.range (m + 1), (m - i).choose (2 * i + 1) * 2 ^ i by
    rw [show m + 2 + 1 = m + 3 by omega, htail]; ring
  rw [Finset.sum_range_succ (n := m + 2), Finset.sum_range_succ (n := m + 1),
    Finset.sum_range_succ (f := fun k ↦ (m + 2 - (k + 1) - 1).choose (2 * (k + 1)) * 2 ^ (k + 1)),
    show m + 3 - (m + 2 + 1) - 1 = 0 by omega, show m + 3 - (m + 1 + 1) - 1 = 0 by omega,
    show m + 2 - (m + 1 + 1) - 1 = 0 by omega,
    Nat.choose_eq_zero_of_lt (by omega : 0 < 2 * (m + 2 + 1)),
    Nat.choose_eq_zero_of_lt (by omega : 0 < 2 * (m + 1 + 1)),
    zero_mul, zero_mul, add_zero, add_zero, add_zero, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [show m + 3 - (i + 1) - 1 = (m - i) + 1 by omega, show m + 2 - (i + 1) - 1 = m - i by omega,
    show 2 * (i + 1) = (2 * i + 1) + 1 by omega, Nat.choose_succ_succ, pow_succ]; ring

private lemma evenBinSum_and_oddBinSum_closed (n : ℕ) :
    (1 ≤ n → 5 * (evenBinSum n : ℤ) =
        if 2 ∣ n then (2 : ℤ) ^ n - (-1 : ℤ) ^ (n / 2)
        else (2 : ℤ) ^ n + 3 * (-1 : ℤ) ^ ((n - 1) / 2)) ∧
      5 * (oddBinSum n : ℤ) =
        if 2 ∣ n then (2 : ℤ) ^ (n + 1) - 2 * (-1 : ℤ) ^ (n / 2)
        else (2 : ℤ) ^ (n + 1) + (-1 : ℤ) ^ ((n - 1) / 2) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => exact ⟨fun h ↦ by omega, by simp [oddBinSum]⟩
    | 1 => exact ⟨fun _ ↦ by decide, by decide⟩
    | 2 => exact ⟨fun _ ↦ by decide, by decide⟩
    | k + 3 =>
      have hev_prev := (ih (k + 2) (by omega)).1 (by omega)
      have hodd_prev2 := (ih k (by omega)).2
      have hodd_prev := (ih (k + 2) (by omega)).2
      have hev : 5 * (evenBinSum (k + 3) : ℤ) =
          if 2 ∣ (k + 3) then (2 : ℤ) ^ (k + 3) - (-1 : ℤ) ^ ((k + 3) / 2)
          else (2 : ℤ) ^ (k + 3) + 3 * (-1 : ℤ) ^ ((k + 3 - 1) / 2) := by
        have hrecZ : 5 * (evenBinSum (k + 3) : ℤ) =
            5 * (evenBinSum (k + 2) : ℤ) + 2 * (5 * (oddBinSum k : ℤ)) := by
          have : (evenBinSum (k + 3) : ℤ) = (evenBinSum (k + 2) : ℤ) + 2 * (oddBinSum k : ℤ) := by
            exact_mod_cast evenBinSum_succ (n := k + 2) (by omega)
          linarith
        rw [hrecZ, hev_prev, hodd_prev2]
        rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · have hd1 : ¬ 2 ∣ (m + m + 3) := by omega
          have hd2 : 2 ∣ (m + m + 2) := ⟨m + 1, by omega⟩
          have hd3 : 2 ∣ (m + m) := ⟨m, by omega⟩
          rw [ite_eq_right hd1, ite_eq_left hd2, ite_eq_left hd3,
            show (m + m + 2) / 2 = m + 1 by omega, show (m + m) / 2 = m by omega,
            show (m + m + 3 - 1) / 2 = m + 1 by omega,
            show m + m + 3 = (m + m + 1) + 2 by omega,
            show m + m + 2 = (m + m + 1) + 1 by omega, pow_succ, pow_succ, pow_succ]; ring
        · have hd1 : 2 ∣ (2 * m + 1 + 3) := ⟨m + 2, by omega⟩
          have hd2 : ¬ 2 ∣ (2 * m + 1 + 2) := by omega
          have hd3 : ¬ 2 ∣ (2 * m + 1) := by omega
          rw [ite_eq_left hd1, ite_eq_right hd2, ite_eq_right hd3,
            show (2 * m + 1 + 3) / 2 = m + 2 by omega,
            show (2 * m + 1 + 2 - 1) / 2 = m + 1 by omega,
            show (2 * m + 1 - 1) / 2 = m by omega,
            show 2 * m + 1 + 3 = (2 * m + 2) + 2 by omega,
            show 2 * m + 1 + 2 = (2 * m + 2) + 1 by omega,
            show 2 * m + 1 + 1 = 2 * m + 2 by omega,
            show m + 2 = (m + 1) + 1 by omega, pow_succ, pow_succ, pow_succ, pow_succ]; ring
      refine ⟨fun _ ↦ hev, ?_⟩
      have hrecZ : 5 * (oddBinSum (k + 3) : ℤ) =
          5 * (oddBinSum (k + 2) : ℤ) + 5 * (evenBinSum (k + 3) : ℤ) := by
        have : (oddBinSum (k + 3) : ℤ) = (oddBinSum (k + 2) : ℤ) + (evenBinSum (k + 3) : ℤ) := by
          exact_mod_cast oddBinSum_succ (k + 2)
        linarith
      rw [hrecZ, hodd_prev, hev]
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hd1 : ¬ 2 ∣ (m + m + 3) := by omega
        have hd2 : 2 ∣ (m + m + 2) := ⟨m + 1, by omega⟩
        rw [ite_eq_right hd1, ite_eq_left hd2, ite_eq_right hd1,
          show (m + m + 2) / 2 = m + 1 by omega, show (m + m + 3 - 1) / 2 = m + 1 by omega,
          show m + m + 2 + 1 = m + m + 3 by omega, pow_succ]; ring
      · have hd1 : 2 ∣ (2 * m + 1 + 3) := ⟨m + 2, by omega⟩
        have hd2 : ¬ 2 ∣ (2 * m + 1 + 2) := by omega
        rw [ite_eq_left hd1, ite_eq_right hd2, ite_eq_left hd1,
          show (2 * m + 1 + 3) / 2 = m + 2 by omega,
          show (2 * m + 1 + 2 - 1) / 2 = m + 1 by omega,
          show 2 * m + 1 + 2 + 1 = 2 * m + 1 + 3 by omega,
          show m + 2 = (m + 1) + 1 by omega, pow_succ, pow_succ]; ring

private lemma evenBinSum_eq_sum_range_div3 {n : ℕ} (hn : 0 < n) :
    ∑ i ∈ Finset.range ((n - 1) / 3 + 1), (n - i - 1).choose (2 * i) * 2 ^ i = evenBinSum n := by
  dsimp [evenBinSum]
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi ↦ ?_
  rw [Finset.mem_range] at hi
  rw [Nat.choose_eq_zero_of_lt (by omega : n - i - 1 < 2 * i), zero_mul]

private lemma oddBinSum_eq_sum_range_div3 {n : ℕ} (hn : 0 < n) :
    ∑ i ∈ Finset.range ((n - 1) / 3 + 1), (n - i).choose (2 * i + 1) * 2 ^ i = oddBinSum n := by
  dsimp [oddBinSum]
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi ↦ ?_
  rw [Finset.mem_range] at hi
  rw [Nat.choose_eq_zero_of_lt (by omega : n - i < 2 * i + 1), zero_mul]

/-- First weighted binomial identity (`eveneq`): for every `0 < n`,
`∑ i = 0..⌊(n-1)/3⌋, C(n - i - 1, 2i) * 2^i / (n - 3i)` equals
`(1 / n) * (2^(n-1) + 𝟙_{2 ∣ n} (-1)^(n/2) - 3 * 𝟙_{3 ∣ n} 2^(n/3 - 1))`. -/
theorem binomidentity_even {n : ℕ} (hn : 0 < n) :
    ∑ i ∈ Finset.range ((n - 1) / 3 + 1),
      (1 / ((n - 3 * i : ℕ) : ℝ)) * ((n - i - 1).choose (2 * i) : ℝ) * (2 : ℝ) ^ i =
      (1 / (n : ℝ)) * ((2 : ℝ) ^ (n - 1) +
        (if 2 ∣ n then (-1 : ℝ) ^ (n / 2) else 0) +
        (if 3 ∣ n then (-3 : ℝ) * (2 : ℝ) ^ (n / 3 - 1) else 0)) := by
  match n with
  | 1 => norm_num
  | 2 => norm_num
  | k + 3 =>
    set m := k + 3; have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsplit :
        (m : ℝ) * ∑ i ∈ Finset.range ((m - 1) / 3 + 1),
          (1 / ((m - 3 * i : ℕ) : ℝ)) * ((m - i - 1).choose (2 * i) : ℝ) * (2 : ℝ) ^ i =
        (evenBinSum m : ℝ) +
          3 * ∑ j ∈ Finset.range ((m - 1) / 3),
            ((m - 2 - j).choose (2 * j + 1) : ℝ) * (2 : ℝ) ^ j := by
      rw [Finset.mul_sum]
      have hterm : ∀ i ∈ Finset.range ((m - 1) / 3 + 1),
          (m : ℝ) * ((1 / ((m - 3 * i : ℕ) : ℝ)) * ((m - i - 1).choose (2 * i) : ℝ) * (2 : ℝ) ^ i) =
            ((m - i - 1).choose (2 * i) : ℝ) * (2 : ℝ) ^ i +
              (if i = 0 then 0
               else 3 * ((m - 2 - (i - 1)).choose (2 * (i - 1) + 1) : ℝ) * (2 : ℝ) ^ (i - 1)) := by
        intro i hi
        have hi_le : 3 * i ≤ m - 1 := by have := Finset.mem_range.mp hi; omega
        have hden : ((m - 3 * i : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        by_cases hi0 : i = 0
        · subst hi0; simp [hmR]
        · rw [ite_eq_right hi0]
          have hch : (m - i - 1).choose (2 * i) * (2 * i) =
              (m - i - 1).choose (2 * i - 1) * (m - 3 * i) := by
            have h1 := Nat.choose_succ_right_eq (m - i - 1) (2 * i - 1)
            rwa [show 2 * i - 1 + 1 = 2 * i by omega,
              show m - i - 1 - (2 * i - 1) = m - 3 * i by omega] at h1
          have hchR : ((m - i - 1).choose (2 * i) : ℝ) * (2 * (i : ℝ)) =
              ((m - 2 - (i - 1)).choose (2 * (i - 1) + 1) : ℝ) * ((m - 3 * i : ℕ) : ℝ) := by
            rw [show m - 2 - (i - 1) = m - i - 1 by omega,
              show 2 * (i - 1) + 1 = 2 * i - 1 by omega]
            exact_mod_cast hch
          rw [show (m : ℝ) = ((m - 3 * i : ℕ) : ℝ) + 3 * (i : ℝ) by
                exact_mod_cast (by omega : m = m - 3 * i + 3 * i),
            pow_eq_mul_pred (2 : ℝ) (by omega : 1 ≤ i)]
          field_simp [hden]; linear_combination 3 * hchR
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      congr 1
      · exact_mod_cast evenBinSum_eq_sum_range_div3 (n := m) (by omega)
      · rw [Finset.sum_range_succ', ite_eq_left rfl, add_zero, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [ite_eq_right (Nat.succ_ne_zero j), Nat.add_sub_cancel]; ring
    have hadj :
        (∑ j ∈ Finset.range ((m - 1) / 3), ((m - 2 - j).choose (2 * j + 1) : ℝ) * (2 : ℝ) ^ j) =
        (oddBinSum (m - 2) : ℝ) - if 3 ∣ m then (2 : ℝ) ^ (m / 3 - 1) else 0 := by
      have hsub : (oddBinSum (m - 2) : ℝ) =
          ∑ j ∈ Finset.range ((m - 3) / 3 + 1),
            ((m - 2 - j).choose (2 * j + 1) : ℝ) * (2 : ℝ) ^ j := by
        have := oddBinSum_eq_sum_range_div3 (n := m - 2) (by omega)
        rw [show m - 2 - 1 = m - 3 by omega] at this; exact_mod_cast this.symm
      rw [hsub]
      by_cases h3 : 3 ∣ m
      · rw [ite_eq_left h3, show (m - 3) / 3 + 1 = (m - 1) / 3 + 1 by omega, Finset.sum_range_succ,
          show (m - 1) / 3 = m / 3 - 1 by omega,
          show m - 2 - (m / 3 - 1) = 2 * (m / 3 - 1) + 1 by omega,
          Nat.choose_self, Nat.cast_one, one_mul, add_sub_cancel_right]
      · rw [ite_eq_right h3, sub_zero, show (m - 3) / 3 + 1 = (m - 1) / 3 by omega]
    have hcomb : (evenBinSum m : ℝ) + 3 * (oddBinSum (m - 2) : ℝ) =
        (2 : ℝ) ^ (m - 1) + if 2 ∣ m then (-1 : ℝ) ^ (m / 2) else 0 := by
      have hZ : 5 * ((evenBinSum m : ℤ) + 3 * (oddBinSum (m - 2) : ℤ)) =
          5 * ((2 : ℤ) ^ (m - 1) + if 2 ∣ m then (-1 : ℤ) ^ (m / 2) else 0) := by
        rw [mul_add, ← mul_assoc, mul_comm (5 : ℤ) 3, mul_assoc,
          (evenBinSum_and_oddBinSum_closed m).1 (by omega),
          (evenBinSum_and_oddBinSum_closed (m - 2)).2,
          pow_eq_mul_pred (2 : ℤ) (by omega : 1 ≤ m)]
        rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
        · have hd1 : 2 ∣ m := ⟨r, by omega⟩
          have hd2 : 2 ∣ (m - 2) := ⟨r - 1, by omega⟩
          rw [ite_eq_left hd1, ite_eq_left hd1, ite_eq_left hd2,
            show m / 2 = r by omega, show (m - 2) / 2 = r - 1 by omega,
            show m - 2 + 1 = m - 1 by omega, pow_eq_mul_pred (-1 : ℤ) (by omega : 1 ≤ r)]; ring
        · have hd1 : ¬ 2 ∣ m := by omega
          have hd2 : ¬ 2 ∣ (m - 2) := by omega
          rw [ite_eq_right hd1, ite_eq_right hd1, ite_eq_right hd2,
            show (m - 1) / 2 = r by omega, show (m - 2 - 1) / 2 = r - 1 by omega,
            show m - 2 + 1 = m - 1 by omega, pow_eq_mul_pred (-1 : ℤ) (by omega : 1 ≤ r)]; ring
      have hZ' : (evenBinSum m : ℤ) + 3 * (oddBinSum (m - 2) : ℤ) =
          (2 : ℤ) ^ (m - 1) + if 2 ∣ m then (-1 : ℤ) ^ (m / 2) else 0 := by omega
      have hR := congrArg (Int.cast (R := ℝ)) hZ'; push_cast at hR
      simpa only [apply_ite (Int.cast (R := ℝ)), Int.cast_pow, Int.cast_neg, Int.cast_one,
        Int.cast_zero] using hR
    rw [eq_comm, one_div_mul_eq_div, div_eq_iff hmR, mul_comm _ (m : ℝ), hsplit, hadj, mul_sub,
      ← add_sub_assoc, hcomb]
    split_ifs <;> ring

/-- Second weighted binomial identity (`oddeq`, with corrected exponent `(n - 1) / 2`): for every
`0 < n`, `∑ i = 0..⌊(n-1)/3⌋, C(n - i, 2i + 1) * 2^i / (n - 3i)` equals
`(1 / (n + 3/2)) * (2^n + (1/2) 𝟙_{2 ∣ n} (-1)^(n/2) + (1/2) 𝟙_{2 ∣ (n-1)} (-1)^((n-1)/2) -
3 𝟙_{3 ∣ n} 2^(n/3 - 1))`. -/
theorem binomidentity_odd {n : ℕ} (hn : 0 < n) :
    ∑ i ∈ Finset.range ((n - 1) / 3 + 1),
      (1 / ((n - 3 * i : ℕ) : ℝ)) * ((n - i).choose (2 * i + 1) : ℝ) * (2 : ℝ) ^ i =
      (1 / ((n : ℝ) + 3 / 2)) * ((2 : ℝ) ^ n +
        (if 2 ∣ n then (1 / 2 : ℝ) * (-1 : ℝ) ^ (n / 2) else 0) +
        (if 2 ∣ (n - 1) then (1 / 2 : ℝ) * (-1 : ℝ) ^ ((n - 1) / 2) else 0) +
        (if 3 ∣ n then (-3 : ℝ) * (2 : ℝ) ^ (n / 3 - 1) else 0)) := by
  have hden0 : ((n : ℝ) + 3 / 2) ≠ 0 := by positivity
  have hsplit :
      ((n : ℝ) + 3 / 2) * ∑ i ∈ Finset.range ((n - 1) / 3 + 1),
        (1 / ((n - 3 * i : ℕ) : ℝ)) * ((n - i).choose (2 * i + 1) : ℝ) * (2 : ℝ) ^ i =
      (oddBinSum n : ℝ) +
        (3 / 2 : ℝ) * ∑ i ∈ Finset.range ((n - 1) / 3 + 1),
          ((n - i).choose (2 * i) : ℝ) * (2 : ℝ) ^ i := by
    rw [Finset.mul_sum]
    have hterm : ∀ i ∈ Finset.range ((n - 1) / 3 + 1),
        ((n : ℝ) + 3 / 2) * ((1 / ((n - 3 * i : ℕ) : ℝ)) *
          ((n - i).choose (2 * i + 1) : ℝ) * (2 : ℝ) ^ i) =
          ((n - i).choose (2 * i + 1) : ℝ) * (2 : ℝ) ^ i +
            (3 / 2 : ℝ) * (((n - i).choose (2 * i) : ℝ) * (2 : ℝ) ^ i) := by
      intro i hi
      have hi_le : 3 * i ≤ n - 1 := by have := Finset.mem_range.mp hi; omega
      have hden : ((n - 3 * i : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hch : (n - i).choose (2 * i + 1) * (2 * i + 1) =
          (n - i).choose (2 * i) * (n - 3 * i) := by
        have h1 := Nat.choose_succ_right_eq (n - i) (2 * i)
        rwa [show n - i - 2 * i = n - 3 * i by omega] at h1
      have hchR : ((n - i).choose (2 * i + 1) : ℝ) * (2 * (i : ℝ) + 1) =
          ((n - i).choose (2 * i) : ℝ) * ((n - 3 * i : ℕ) : ℝ) := by exact_mod_cast hch
      rw [show (n : ℝ) = ((n - 3 * i : ℕ) : ℝ) + 3 * (i : ℝ) by
            exact_mod_cast (by omega : n = n - 3 * i + 3 * i)]
      field_simp [hden]; linear_combination 3 * hchR
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1; exact_mod_cast oddBinSum_eq_sum_range_div3 hn
  have hadj :
      (3 / 2 : ℝ) * ∑ i ∈ Finset.range ((n - 1) / 3 + 1),
        ((n - i).choose (2 * i) : ℝ) * (2 : ℝ) ^ i =
      (3 / 2 : ℝ) * (evenBinSum (n + 1) : ℝ) -
        if 3 ∣ n then (3 : ℝ) * (2 : ℝ) ^ (n / 3 - 1) else 0 := by
    have hev : (evenBinSum (n + 1) : ℝ) =
        ∑ i ∈ Finset.range (n / 3 + 1), ((n - i).choose (2 * i) : ℝ) * (2 : ℝ) ^ i := by
      have := evenBinSum_eq_sum_range_div3 (n := n + 1) (by omega)
      simp only [Nat.add_sub_cancel] at this
      have hsub : ∀ i, n + 1 - i - 1 = n - i := fun i ↦ by omega
      simp_rw [hsub] at this; exact_mod_cast this.symm
    rw [hev]
    by_cases h3 : 3 ∣ n
    · rw [ite_eq_left h3, show n / 3 + 1 = ((n - 1) / 3 + 1) + 1 by omega,
        Finset.sum_range_succ (n := (n - 1) / 3 + 1), show (n - 1) / 3 + 1 = n / 3 by omega,
        show n - n / 3 = 2 * (n / 3) by omega, Nat.choose_self, Nat.cast_one, one_mul,
        pow_eq_mul_pred (2 : ℝ) (by omega : 1 ≤ n / 3)]; ring
    · rw [ite_eq_right h3, sub_zero, show n / 3 = (n - 1) / 3 by omega]
  have hcomb : (oddBinSum n : ℝ) + (3 / 2 : ℝ) * (evenBinSum (n + 1) : ℝ) =
      (2 : ℝ) ^ n +
        (if 2 ∣ n then (1 / 2 : ℝ) * (-1 : ℝ) ^ (n / 2) else 0) +
        (if 2 ∣ (n - 1) then (1 / 2 : ℝ) * (-1 : ℝ) ^ ((n - 1) / 2) else 0) := by
    have hZ : 10 * (oddBinSum n : ℤ) + 15 * (evenBinSum (n + 1) : ℤ) =
        10 * (2 : ℤ) ^ n +
          (if 2 ∣ n then 5 * (-1 : ℤ) ^ (n / 2) else 0) +
          (if 2 ∣ (n - 1) then 5 * (-1 : ℤ) ^ ((n - 1) / 2) else 0) := by
      rw [show 10 * (oddBinSum n : ℤ) + 15 * (evenBinSum (n + 1) : ℤ) =
            2 * (5 * (oddBinSum n : ℤ)) + 3 * (5 * (evenBinSum (n + 1) : ℤ)) by ring,
        (evenBinSum_and_oddBinSum_closed n).2,
        (evenBinSum_and_oddBinSum_closed (n + 1)).1 (by omega)]
      rcases Nat.even_or_odd n with ⟨r, hr⟩ | ⟨r, hr⟩
      · have hd1 : 2 ∣ n := ⟨r, by omega⟩
        have hd2 : ¬ 2 ∣ (n + 1) := by omega
        have hd3 : ¬ 2 ∣ (n - 1) := by omega
        rw [ite_eq_left hd1, ite_eq_left hd1, ite_eq_right hd2, ite_eq_right hd3,
          show n / 2 = r by omega, show (n + 1 - 1) / 2 = r by omega, pow_succ]; ring
      · have hd1 : ¬ 2 ∣ n := by omega
        have hd2 : 2 ∣ (n + 1) := ⟨r + 1, by omega⟩
        have hd3 : 2 ∣ (n - 1) := ⟨r, by omega⟩
        rw [ite_eq_right hd1, ite_eq_right hd1, ite_eq_left hd2, ite_eq_left hd3,
          show (n - 1) / 2 = r by omega, show (n + 1) / 2 = r + 1 by omega, pow_succ, pow_succ]
        ring
    have hR := congrArg (Int.cast (R := ℝ)) hZ; push_cast at hR
    split_ifs at hR ⊢ <;> linarith
  rw [eq_comm, one_div_mul_eq_div, div_eq_iff hden0, mul_comm _ ((n : ℝ) + 3 / 2), hsplit, hadj,
    ← add_sub_assoc, hcomb]
  split_ifs <;> ring

/-! ### Weights, Logarithmic Integral, and `Q_{r,s}(t)` -/

/-- First periodic weight function appearing in the explicit formula for `betaStar`. -/
noncomputable def betaWeight1 (n : ℕ) : ℝ :=
  1 / 2 + (if 2 ∣ n then (-1 : ℝ) ^ (n / 2) / (2 : ℝ) ^ n else 0) -
    (if 3 ∣ n then (3 / 2 : ℝ) / (2 : ℝ) ^ (2 * n / 3) else 0)

theorem betaWeight1_def (n : ℕ) :
    betaWeight1 n =
      1 / 2 + (if 2 ∣ n then (-1 : ℝ) ^ (n / 2) / (2 : ℝ) ^ n else 0) -
        (if 3 ∣ n then (3 / 2 : ℝ) / (2 : ℝ) ^ (2 * n / 3) else 0) := rfl

@[simp, grind =] theorem betaWeight1_zero : betaWeight1 0 = 0 := by
  rw [betaWeight1_def]; norm_num

/-- Second periodic weight function appearing in the explicit formula for `betaStar`. -/
noncomputable def betaWeight2 (n : ℕ) : ℝ :=
  1 / 2 + (if 2 ∣ n then (1 / 4 : ℝ) * (-1 : ℝ) ^ (n / 2) / (2 : ℝ) ^ n else 0) +
    (if 2 ∣ (n - 1) then (1 / 4 : ℝ) * (-1 : ℝ) ^ ((n - 1) / 2) / (2 : ℝ) ^ n else 0) -
    (if 3 ∣ n then (3 / 4 : ℝ) / (2 : ℝ) ^ (2 * n / 3) else 0)

theorem betaWeight2_def (n : ℕ) :
    betaWeight2 n =
      1 / 2 + (if 2 ∣ n then (1 / 4 : ℝ) * (-1 : ℝ) ^ (n / 2) / (2 : ℝ) ^ n else 0) +
        (if 2 ∣ (n - 1) then (1 / 4 : ℝ) * (-1 : ℝ) ^ ((n - 1) / 2) / (2 : ℝ) ^ n else 0) -
        (if 3 ∣ n then (3 / 4 : ℝ) / (2 : ℝ) ^ (2 * n / 3) else 0) := rfl

/-- Logarithmic remainder integral `∫_{1/2}^1 (1 - x)^m / x dx`. -/
noncomputable def betaLogIntegral (m : ℕ) : ℝ :=
  ∫ x in (1 / 2 : ℝ)..1, (1 - x) ^ m / x

theorem betaLogIntegral_def (m : ℕ) :
    betaLogIntegral m = ∫ x in (1 / 2 : ℝ)..1, (1 - x) ^ m / x := rfl

@[simp, grind =] theorem betaLogIntegral_zero : betaLogIntegral 0 = Real.log 2 := by
  rw [betaLogIntegral_def]
  simp only [pow_zero, one_div]
  rw [integral_inv_of_pos (by norm_num) one_pos]; norm_num

/-- Filtered sum `∑_{1 ≤ n ≤ hi, n ≡ x (mod 3)} f n`. -/
noncomputable def mod3Sum (x : ℤ) (hi : ℤ) (f : ℕ → ℝ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 hi.toNat).filter (fun n : ℕ ↦ (n : ℤ) ≡ x [ZMOD 3]), f n

theorem mod3Sum_def (x : ℤ) (hi : ℤ) (f : ℕ → ℝ) :
    mod3Sum x hi f =
      ∑ n ∈ (Finset.Icc 1 hi.toNat).filter (fun n : ℕ ↦ (n : ℤ) ≡ x [ZMOD 3]), f n := rfl

theorem mod3Sum_of_le_zero (x : ℤ) {hi : ℤ} (hhi : hi ≤ 0) (f : ℕ → ℝ) :
    mod3Sum x hi f = 0 := by
  rw [mod3Sum_def, Int.toNat_of_nonpos hhi]; simp

@[simp, grind =] theorem mod3Sum_zero_right (x : ℤ) (f : ℕ → ℝ) : mod3Sum x 0 f = 0 :=
  mod3Sum_of_le_zero x le_rfl f

/-- The rational-part function `Q_{r,s}(t)` assembling the finite mod-3 sums for `S_{r,s}(t)`. -/
noncomputable def betaStarQ (r : ℕ) (s : ℤ) (t : ℕ) : ℝ :=
  let x : ℤ := ((t : ℤ) + s) / 2 - (r : ℤ)
  (1 / 2 : ℝ) *
    (mod3Sum x x (fun n ↦ 1 / (n : ℝ)) -
      mod3Sum x (x + 3 * (((r : ℤ) - 1) / 2)) (fun n ↦ betaWeight1 n / (n : ℝ)) -
      mod3Sum x (x + 3 * (((r : ℤ) - 2) / 2)) (fun n ↦ betaWeight2 n / ((n : ℝ) + 3 / 2)))

theorem betaStarQ_def (r : ℕ) (s : ℤ) (t : ℕ) :
    betaStarQ r s t =
      let x : ℤ := ((t : ℤ) + s) / 2 - (r : ℤ)
      (1 / 2 : ℝ) *
        (mod3Sum x x (fun n ↦ 1 / (n : ℝ)) -
          mod3Sum x (x + 3 * (((r : ℤ) - 1) / 2)) (fun n ↦ betaWeight1 n / (n : ℝ)) -
          mod3Sum x (x + 3 * (((r : ℤ) - 2) / 2))
            (fun n ↦ betaWeight2 n / ((n : ℝ) + 3 / 2))) := rfl

private lemma sum_mul_pow_div_pow {M : ℕ} {s : Finset ℕ} (hs : ∀ i ∈ s, i ≤ M) (f : ℕ → ℝ) :
    (∑ i ∈ s, f i * (2 : ℝ) ^ i) / (2 : ℝ) ^ M = ∑ i ∈ s, f i / (2 : ℝ) ^ (M - i) := by
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [show (2 : ℝ) ^ M = (2 : ℝ) ^ (M - i) * (2 : ℝ) ^ i by
    rw [← pow_add, Nat.sub_add_cancel (hs i hi)]]
  have h2 : (2 : ℝ) ^ i ≠ 0 := by positivity
  field_simp [h2]

private lemma binomidentity_even_div_pow {n : ℕ} (hn : 0 < n) :
    ∑ i ∈ Finset.range ((n - 1) / 3 + 1),
      (1 / ((n - 3 * i : ℕ) : ℝ)) * ((n - i - 1).choose (2 * i) : ℝ) / (2 : ℝ) ^ (n - i) =
      betaWeight1 n / (n : ℝ) := by
  have h1 := congrArg (· / (2 : ℝ) ^ n) (binomidentity_even hn)
  rw [sum_mul_pow_div_pow (fun i hi ↦ by have := Finset.mem_range.mp hi; omega)] at h1
  rw [h1, betaWeight1_def, one_div_mul_eq_div, div_right_comm]; congr 1
  have h2n : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := pow_eq_mul_pred (2 : ℝ) hn
  have hpow1 : (2 : ℝ) ^ (n - 1) / (2 : ℝ) ^ n = 1 / 2 := by
    have hne : (2 : ℝ) ^ (n - 1) ≠ 0 := by positivity
    rw [h2n]; field_simp [hne]
  have h3 : (if 3 ∣ n then (-3 : ℝ) * (2 : ℝ) ^ (n / 3 - 1) else 0) / (2 : ℝ) ^ n =
      -(if 3 ∣ n then (3 / 2 : ℝ) / (2 : ℝ) ^ (2 * n / 3) else 0) := by
    split_ifs with hd3
    · have hpow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n / 3 - 1) * (2 : ℝ) ^ (2 * n / 3) := by
        calc (2 : ℝ) ^ n = (2 : ℝ) ^ (1 + (n / 3 - 1) + 2 * n / 3) := by congr 1; omega
          _ = _ := by rw [pow_add, pow_add, pow_one]
      have hne1 : (2 : ℝ) ^ (n / 3 - 1) ≠ 0 := by positivity
      have hne2 : (2 : ℝ) ^ (2 * n / 3) ≠ 0 := by positivity
      rw [hpow]; field_simp [hne1, hne2]
    · simp
  have h2d : (if 2 ∣ n then (-1 : ℝ) ^ (n / 2) else 0) / (2 : ℝ) ^ n =
      if 2 ∣ n then (-1 : ℝ) ^ (n / 2) / (2 : ℝ) ^ n else 0 := by split_ifs <;> simp
  rw [add_div, add_div, hpow1, h2d, h3]; ring

private lemma binomidentity_odd_div_pow {n : ℕ} (hn : 0 < n) :
    ∑ i ∈ Finset.range ((n - 1) / 3 + 1),
      (1 / ((n - 3 * i : ℕ) : ℝ)) * ((n - i).choose (2 * i + 1) : ℝ) / (2 : ℝ) ^ (n + 1 - i) =
      betaWeight2 n / ((n : ℝ) + 3 / 2) := by
  have h1 := congrArg (· / (2 : ℝ) ^ (n + 1)) (binomidentity_odd hn)
  rw [sum_mul_pow_div_pow (fun i hi ↦ by have := Finset.mem_range.mp hi; omega)] at h1
  rw [h1, betaWeight2_def, one_div_mul_eq_div, div_right_comm]; congr 1
  have h2n1 : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by rw [pow_succ, mul_comm]
  have hpow1 : (2 : ℝ) ^ n / (2 : ℝ) ^ (n + 1) = 1 / 2 := by
    have hne : (2 : ℝ) ^ n ≠ 0 := by positivity
    rw [h2n1]; field_simp [hne]
  have h2a : (if 2 ∣ n then (1 / 2 : ℝ) * (-1 : ℝ) ^ (n / 2) else 0) / (2 : ℝ) ^ (n + 1) =
      if 2 ∣ n then (1 / 4 : ℝ) * (-1 : ℝ) ^ (n / 2) / (2 : ℝ) ^ n else 0 := by
    split_ifs <;> [rw [h2n1]; simp]; ring
  have h2b :
      (if 2 ∣ (n - 1) then (1 / 2 : ℝ) * (-1 : ℝ) ^ ((n - 1) / 2) else 0) / (2 : ℝ) ^ (n + 1) =
      if 2 ∣ (n - 1) then (1 / 4 : ℝ) * (-1 : ℝ) ^ ((n - 1) / 2) / (2 : ℝ) ^ n else 0 := by
    split_ifs <;> [rw [h2n1]; simp]; ring
  have h3 : (if 3 ∣ n then (-3 : ℝ) * (2 : ℝ) ^ (n / 3 - 1) else 0) / (2 : ℝ) ^ (n + 1) =
      -(if 3 ∣ n then (3 / 4 : ℝ) / (2 : ℝ) ^ (2 * n / 3) else 0) := by
    split_ifs with hd3
    · have hpow : (2 : ℝ) ^ (n + 1) = 4 * (2 : ℝ) ^ (n / 3 - 1) * (2 : ℝ) ^ (2 * n / 3) := by
        calc (2 : ℝ) ^ (n + 1) = (2 : ℝ) ^ (2 + (n / 3 - 1) + 2 * n / 3) := by congr 1; omega
          _ = _ := by rw [pow_add, pow_add]; norm_num
      have hne1 : (2 : ℝ) ^ (n / 3 - 1) ≠ 0 := by positivity
      have hne2 : (2 : ℝ) ^ (2 * n / 3) ≠ 0 := by positivity
      rw [hpow]; field_simp [hne1, hne2]
    · simp
  rw [add_div, add_div, add_div, hpow1, h2a, h2b, h3]; ring

private lemma mod3Sum_eq_sum_Ico {q : ℕ} (hq : q < 3) (m : ℕ) (f : ℕ → ℝ) :
    mod3Sum (q : ℤ) ((3 * m + q : ℕ) : ℤ) f =
      ∑ p ∈ Finset.Ico (if q = 0 then 1 else 0) (m + 1), f (3 * p + q) := by
  rw [mod3Sum_def, Int.toNat_natCast]
  have hinj : Function.Injective (fun p : ℕ ↦ 3 * p + q) := fun p₁ p₂ h ↦ by dsimp at h; omega
  have hset :
      (Finset.Icc 1 (3 * m + q)).filter (fun n : ℕ ↦ (n : ℤ) ≡ (q : ℤ) [ZMOD 3]) =
        (Finset.Ico (if q = 0 then 1 else 0) (m + 1)).map ⟨fun p ↦ 3 * p + q, hinj⟩ := by
    ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_map, Finset.mem_Ico]
    constructor
    · intro ⟨⟨h1, h2⟩, hmod⟩
      have hrem : n % 3 = q := by have := Int.ModEq.eq hmod; omega
      exact ⟨n / 3, ⟨by split_ifs <;> omega, by omega⟩, by dsimp; omega⟩
    · rintro ⟨p, ⟨hp1, hp2⟩, rfl⟩
      refine ⟨⟨by dsimp; split_ifs at hp1 <;> omega, by dsimp; omega⟩, ?_⟩
      change ((3 * p + q : ℕ) : ℤ) % 3 = (q : ℤ) % 3; omega
  rw [hset, Finset.sum_map]; rfl

private lemma sum_range_two_mul_add_split {r : ℕ} (hr : r = 1 ∨ r = 2) (k : ℕ) (g : ℕ → ℝ) :
    ∑ j ∈ Finset.range (2 * k + r), g j =
      (∑ i ∈ Finset.range (k + 1), g (2 * i)) +
        ∑ i ∈ Finset.range (k + r - 1), g (2 * i + 1) := by
  induction k with
  | zero => rcases hr with rfl | rfl <;> simp [Finset.sum_range_succ]
  | succ k ih =>
    rcases hr with rfl | rfl
    · rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ (n := k + 1),
        show k + 1 + 1 - 1 = k + 1 by omega, show k + 1 - 1 = k by omega,
        Finset.sum_range_succ (f := fun i ↦ g (2 * i + 1)) (n := k),
        show 2 * k + 1 + 1 = 2 * (k + 1) by omega]; ring
    · rw [show 2 * (k + 1) + 2 = (2 * k + 2) + 1 + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ (n := k + 1),
        show k + 1 + 2 - 1 = (k + 1) + 1 by omega, show k + 2 - 1 = k + 1 by omega,
        Finset.sum_range_succ (f := fun i ↦ g (2 * i + 1)) (n := k + 1),
        show 2 * k + 2 = 2 * (k + 1) by omega, show 2 * (k + 1) + 1 = 2 * k + 2 + 1 by omega]
      ring

private lemma sum_Ico_sum_range_reindex (b₀ M : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ b ∈ Finset.Ico b₀ M, ∑ i ∈ Finset.range (M - b), f b i =
      ∑ p ∈ Finset.Ico b₀ M, ∑ i ∈ Finset.range (p - b₀ + 1), f (p - i) i := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun x ↦ ⟨x.1 + x.2, x.2⟩) (fun y ↦ ⟨y.1 - y.2, y.2⟩)
    (fun ⟨b, i⟩ hx ↦ by
      simp only [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_range] at hx ⊢; omega)
    (fun ⟨p, i⟩ hx ↦ by
      simp only [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_range] at hx ⊢; omega)
    (fun ⟨b, i⟩ _ ↦ Sigma.ext (Nat.add_sub_cancel b i) HEq.rfl)
    (fun ⟨p, i⟩ hx ↦ by
      simp only [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_range] at hx
      exact Sigma.ext (by dsimp only; omega) HEq.rfl)
    (fun ⟨b, i⟩ _ ↦ by dsimp only; rw [Nat.add_sub_cancel])

private lemma double_sum_beta_core {r : ℕ} (hr : r = 1 ∨ r = 2) {q : ℕ} (hq : q < 3) (a : ℕ) :
    let b₀ : ℕ := if q = 0 then 1 else 0
    ∑ b ∈ Finset.Ico b₀ (a + 1),
      ((3 * b + q + (2 * (a - b) + r - 1)).choose (2 * (a - b) + r - 1) : ℝ) *
        ∑ i ∈ Finset.range (2 * (a - b) + r),
          ((2 * (a - b) + r - 1).choose i : ℝ) * (-1 : ℝ) ^ i /
            ((3 * b + q + i : ℕ) : ℝ) * (1 - (1 / 2 : ℝ) ^ (3 * b + q + i)) =
      (∑ p ∈ Finset.Ico b₀ (a + 1), 1 / ((3 * p + q : ℕ) : ℝ)) -
        (∑ p ∈ Finset.Ico b₀ (a + 1), betaWeight1 (3 * p + q) / ((3 * p + q : ℕ) : ℝ)) -
        (∑ p ∈ Finset.Ico b₀ (a + r - 1),
          betaWeight2 (3 * p + q) / (((3 * p + q : ℕ) : ℝ) + 3 / 2)) := by
  intro b₀
  have hsplit :
      ∑ b ∈ Finset.Ico b₀ (a + 1),
        ((3 * b + q + (2 * (a - b) + r - 1)).choose (2 * (a - b) + r - 1) : ℝ) *
          ∑ i ∈ Finset.range (2 * (a - b) + r),
            ((2 * (a - b) + r - 1).choose i : ℝ) * (-1 : ℝ) ^ i /
              ((3 * b + q + i : ℕ) : ℝ) * (1 - (1 / 2 : ℝ) ^ (3 * b + q + i)) =
      (∑ b ∈ Finset.Ico b₀ (a + 1), 1 / ((3 * b + q : ℕ) : ℝ)) -
        ∑ b ∈ Finset.Ico b₀ (a + 1),
          ∑ j ∈ Finset.range (2 * (a - b) + r),
            (1 / ((3 * b + q : ℕ) : ℝ)) * ((3 * b + q - 1 + j).choose j : ℝ) /
              (2 : ℝ) ^ (3 * b + q + j) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hbn : 1 ≤ 3 * b + q := by
      have := (Finset.mem_Ico.mp hb).1; dsimp [b₀] at this; split_ifs at this <;> omega
    set n := 3 * b + q; set m := 2 * (a - b) + r - 1
    rw [show 2 * (a - b) + r = m + 1 by omega]
    have hinner :
        ∑ i ∈ Finset.range (m + 1),
          (m.choose i : ℝ) * (-1 : ℝ) ^ i / ((n + i : ℕ) : ℝ) * (1 - (1 / 2 : ℝ) ^ (n + i)) =
        (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * (-1 : ℝ) ^ i / (n + i : ℝ)) -
          ∑ i ∈ Finset.range (m + 1),
            (m.choose i : ℝ) * (-1 : ℝ) ^ i / ((n + i : ℝ) * (2 : ℝ) ^ (n + i)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [one_div_pow, Nat.cast_add, mul_sub, mul_one, mul_one_div, div_div]
    rw [hinner, mul_sub, sum_choose_alternating_div_eq hbn m,
      sum_choose_alternating_div_two_pow_eq hbn m]
    have hch0 : ((n + m).choose m : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    rw [show ((n + m).choose m : ℝ) * (1 / ((n : ℝ) * ((n + m).choose m : ℝ))) = 1 / (n : ℝ) by
      field_simp [hch0], Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsplit]
  have hS2 :
      ∑ b ∈ Finset.Ico b₀ (a + 1),
        ∑ j ∈ Finset.range (2 * (a - b) + r),
          (1 / ((3 * b + q : ℕ) : ℝ)) * ((3 * b + q - 1 + j).choose j : ℝ) /
            (2 : ℝ) ^ (3 * b + q + j) =
      (∑ p ∈ Finset.Ico b₀ (a + 1), betaWeight1 (3 * p + q) / ((3 * p + q : ℕ) : ℝ)) +
        ∑ p ∈ Finset.Ico b₀ (a + r - 1),
          betaWeight2 (3 * p + q) / (((3 * p + q : ℕ) : ℝ) + 3 / 2) := by
    have hpar : ∀ b ∈ Finset.Ico b₀ (a + 1),
        ∑ j ∈ Finset.range (2 * (a - b) + r),
          (1 / ((3 * b + q : ℕ) : ℝ)) * ((3 * b + q - 1 + j).choose j : ℝ) /
            (2 : ℝ) ^ (3 * b + q + j) =
        (∑ i ∈ Finset.range (a + 1 - b),
          (1 / ((3 * b + q : ℕ) : ℝ)) * ((3 * b + q - 1 + 2 * i).choose (2 * i) : ℝ) /
            (2 : ℝ) ^ (3 * b + q + 2 * i)) +
          ∑ i ∈ Finset.range (a + r - 1 - b),
            (1 / ((3 * b + q : ℕ) : ℝ)) *
              ((3 * b + q - 1 + (2 * i + 1)).choose (2 * i + 1) : ℝ) /
              (2 : ℝ) ^ (3 * b + q + (2 * i + 1)) := fun b hb ↦ by
      have hba : b ≤ a := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hb).2
      rw [sum_range_two_mul_add_split hr (a - b),
        show a - b + 1 = a + 1 - b by omega, show a - b + r - 1 = a + r - 1 - b by omega]
    rw [Finset.sum_congr rfl hpar, Finset.sum_add_distrib]
    congr 1
    · rw [sum_Ico_sum_range_reindex b₀ (a + 1)]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp1 : b₀ ≤ p := (Finset.mem_Ico.mp hp).1
      have hpn : 0 < 3 * p + q := by dsimp [b₀] at hp1; split_ifs at hp1 <;> omega
      rw [show p - b₀ + 1 = (3 * p + q - 1) / 3 + 1 by
            dsimp [b₀] at hp1 ⊢; split_ifs at hp1 ⊢ <;> omega,
        ← binomidentity_even_div_pow hpn]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' : i < (3 * p + q - 1) / 3 + 1 := Finset.mem_range.mp hi
      have h3p : 1 ≤ 3 * (p - i) + q := by dsimp [b₀] at hp1; split_ifs at hp1 <;> omega
      rw [show 3 * (p - i) + q = 3 * p + q - 3 * i by omega,
        show 3 * p + q - 3 * i - 1 + 2 * i = 3 * p + q - i - 1 by omega,
        show 3 * p + q - 3 * i + 2 * i = 3 * p + q - i by omega]
    · have hcut :
          ∑ b ∈ Finset.Ico b₀ (a + 1),
            ∑ i ∈ Finset.range (a + r - 1 - b),
              (1 / ((3 * b + q : ℕ) : ℝ)) *
                ((3 * b + q - 1 + (2 * i + 1)).choose (2 * i + 1) : ℝ) /
                (2 : ℝ) ^ (3 * b + q + (2 * i + 1)) =
          ∑ b ∈ Finset.Ico b₀ (a + r - 1),
            ∑ i ∈ Finset.range (a + r - 1 - b),
              (1 / ((3 * b + q : ℕ) : ℝ)) *
                ((3 * b + q - 1 + (2 * i + 1)).choose (2 * i + 1) : ℝ) /
                (2 : ℝ) ^ (3 * b + q + (2 * i + 1)) := by
        symm
        refine Finset.sum_subset (Finset.Ico_subset_Ico_right (by omega)) fun b hb hnot ↦ ?_
        simp only [Finset.mem_Ico] at hb hnot; simp [show a + r - 1 - b = 0 by omega]
      rw [hcut, sum_Ico_sum_range_reindex b₀ (a + r - 1)]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp1 : b₀ ≤ p := (Finset.mem_Ico.mp hp).1
      have hpn : 0 < 3 * p + q := by dsimp [b₀] at hp1; split_ifs at hp1 <;> omega
      rw [show p - b₀ + 1 = (3 * p + q - 1) / 3 + 1 by
            dsimp [b₀] at hp1 ⊢; split_ifs at hp1 ⊢ <;> omega,
        ← binomidentity_odd_div_pow hpn]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' : i < (3 * p + q - 1) / 3 + 1 := Finset.mem_range.mp hi
      have h3p : 1 ≤ 3 * (p - i) + q := by dsimp [b₀] at hp1; split_ifs at hp1 <;> omega
      rw [show 3 * (p - i) + q = 3 * p + q - 3 * i by omega,
        show 3 * p + q - 3 * i - 1 + (2 * i + 1) = 3 * p + q - i by omega,
        show 3 * p + q - 3 * i + (2 * i + 1) = 3 * p + q + 1 - i by omega]
  rw [hS2]; ring

private lemma betaStarQ_eq_sum_Ico {r t : ℕ} {s : ℤ} (hr : r = 1 ∨ r = 2)
    (hx0 : 0 ≤ ((t : ℤ) + s) / 2 - (r : ℤ)) :
    let x : ℤ := ((t : ℤ) + s) / 2 - (r : ℤ)
    let a : ℕ := x.toNat / 3; let q : ℕ := x.toNat % 3
    let b₀ : ℕ := if q = 0 then 1 else 0
    betaStarQ r s t =
      (1 / 2 : ℝ) *
        ((∑ p ∈ Finset.Ico b₀ (a + 1), 1 / ((3 * p + q : ℕ) : ℝ)) -
          (∑ p ∈ Finset.Ico b₀ (a + 1), betaWeight1 (3 * p + q) / ((3 * p + q : ℕ) : ℝ)) -
          (∑ p ∈ Finset.Ico b₀ (a + r - 1),
            betaWeight2 (3 * p + q) / (((3 * p + q : ℕ) : ℝ) + 3 / 2))) := by
  intro x a q b₀
  have hx_eq : x = ((3 * a + q : ℕ) : ℤ) := by
    have h1 : (x.toNat : ℤ) = x := Int.toNat_of_nonneg hx0
    have h2 : 3 * a + q = x.toNat := Nat.div_add_mod x.toNat 3
    omega
  have hq : q < 3 := Nat.mod_lt _ (by omega)
  have hmod : ∀ hi : ℤ, ∀ f : ℕ → ℝ, mod3Sum x hi f = mod3Sum (q : ℤ) hi f := fun hi f ↦ by
    rw [mod3Sum_def, mod3Sum_def]; congr 1; ext n
    simp only [Finset.mem_filter, and_congr_right_iff]; intro _
    change ((n : ℤ) % 3 = x % 3) ↔ ((n : ℤ) % 3 = (q : ℤ) % 3); rw [hx_eq]; omega
  have hr1 : ((r : ℤ) - 1) / 2 = 0 := by rcases hr with rfl | rfl <;> norm_num
  rw [betaStarQ_def]
  change (1 / 2 : ℝ) *
    (mod3Sum x x (fun n ↦ 1 / (n : ℝ)) -
      mod3Sum x (x + 3 * (((r : ℤ) - 1) / 2)) (fun n ↦ betaWeight1 n / (n : ℝ)) -
      mod3Sum x (x + 3 * (((r : ℤ) - 2) / 2)) (fun n ↦ betaWeight2 n / ((n : ℝ) + 3 / 2))) = _
  rw [hr1, mul_zero, add_zero, hmod, hmod, hmod, hx_eq,
    mod3Sum_eq_sum_Ico hq a, mod3Sum_eq_sum_Ico hq a]
  congr 2
  rcases hr with rfl | rfl
  · rw [show (((1 : ℕ) : ℤ) - 2) / 2 = -1 by norm_num]
    rcases a with _ | a'
    · rw [mod3Sum_of_le_zero _ (by omega), show 0 + 1 - 1 = 0 by omega,
        Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    · rw [show ((3 * (a' + 1) + q : ℕ) : ℤ) + 3 * (-1) = ((3 * a' + q : ℕ) : ℤ) by omega,
        mod3Sum_eq_sum_Ico hq a', show a' + 1 + 1 - 1 = a' + 1 by omega]
  · rw [show (((2 : ℕ) : ℤ) - 2) / 2 = 0 by norm_num, mul_zero, add_zero,
      mod3Sum_eq_sum_Ico hq a, show a + 2 - 1 = a + 1 by omega]

private lemma betaStarSum_double_reindex {r t a q : ℕ} {s : ℤ} (hr : 1 ≤ r)
    (hpar : (t : ℤ) ≡ s [ZMOD 2]) (hx : ((t : ℤ) + s) / 2 - (r : ℤ) = ((3 * a + q : ℕ) : ℤ))
    (b₀ : ℕ) (hb₀ : b₀ ≤ a + 1) :
    ∑ k ∈ Finset.range (a + 1 - b₀),
      (((((t : ℤ) - 2 * (k : ℤ) - 2 + s) / 2).toNat.choose (2 * k + r - 1) : ℕ) : ℝ) *
        ∑ i ∈ Finset.range (2 * k + r), ((2 * k + r - 1).choose i : ℝ) * (-1 : ℝ) ^ i /
          ((((t : ℤ) + s) / 2 - 3 * (k : ℤ) - (r : ℤ) + (i : ℤ) : ℤ) : ℝ) *
          (1 - (1 / 2 : ℝ) ^ (((t : ℤ) + s) / 2 - 3 * (k : ℤ) - (r : ℤ) + (i : ℤ))) =
    ∑ b ∈ Finset.Ico b₀ (a + 1),
      ((3 * b + q + (2 * (a - b) + r - 1)).choose (2 * (a - b) + r - 1) : ℝ) *
        ∑ i ∈ Finset.range (2 * (a - b) + r),
          ((2 * (a - b) + r - 1).choose i : ℝ) * (-1 : ℝ) ^ i /
            ((3 * b + q + i : ℕ) : ℝ) * (1 - (1 / 2 : ℝ) ^ (3 * b + q + i)) := by
  have h2dvd := two_dvd_sub_of_modEq hpar
  refine Finset.sum_nbij' (fun k ↦ a - k) (fun b ↦ a - b) ?_ ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Ico]; omega
  · intro b hb; rw [Finset.mem_Ico] at hb; rw [Finset.mem_range]; omega
  · intro k hk; have := Finset.mem_range.mp hk; omega
  · intro b hb; have := Finset.mem_Ico.mp hb; omega
  · intro k hk
    have hka : k ≤ a := by have := Finset.mem_range.mp hk; omega
    rw [show (((t : ℤ) - 2 * (k : ℤ) - 2 + s) / 2).toNat =
        3 * (a - k) + q + (2 * (a - (a - k)) + r - 1) by omega,
      show 2 * k + r = 2 * (a - (a - k)) + r by omega]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show ((t : ℤ) + s) / 2 - 3 * (k : ℤ) - (r : ℤ) + (i : ℤ) =
        ((3 * (a - k) + q + i : ℕ) : ℤ) by omega, Int.cast_natCast, zpow_natCast]

/-- Evaluation of `betaStarSum r s t` as `betaStarQ r s t` when `r ∈ {1, 2}`, `t ≡ s (mod 2)`,
and `6 ∤ (t - 2r + s)`. -/
theorem betaStarSum_eq_Q_of_not_dvd {r t : ℕ} {s : ℤ} (hr : r = 1 ∨ r = 2)
    (hpar : (t : ℤ) ≡ s [ZMOD 2]) (hndvd : ¬ (6 : ℤ) ∣ (t : ℤ) - 2 * (r : ℤ) + s) :
    betaStarSum r s t = betaStarQ r s t := by
  have hr1 : 1 ≤ r := by omega
  set x : ℤ := ((t : ℤ) + s) / 2 - (r : ℤ)
  have h2x : 2 * x = (t : ℤ) - 2 * (r : ℤ) + s := by
    have := two_dvd_sub_of_modEq hpar; omega
  by_cases hx0 : x < 0
  · rw [betaStarSum_def, show (((t : ℤ) - 2 * (r : ℤ) + s) / 6 + 1).toNat = 0 by omega,
      Finset.range_zero, Finset.sum_empty, betaStarQ_def]
    change 0 = (1 / 2 : ℝ) *
      (mod3Sum x x _ - mod3Sum x (x + 3 * (((r : ℤ) - 1) / 2)) _ -
        mod3Sum x (x + 3 * (((r : ℤ) - 2) / 2)) _)
    have hr1' : ((r : ℤ) - 1) / 2 ≤ 0 := by rcases hr with rfl | rfl <;> norm_num
    have hr2' : ((r : ℤ) - 2) / 2 ≤ 0 := by rcases hr with rfl | rfl <;> norm_num
    rw [mod3Sum_of_le_zero _ (by omega), mod3Sum_of_le_zero _ (by omega),
      mod3Sum_of_le_zero _ (by omega)]; ring
  · push Not at hx0
    set a : ℕ := x.toNat / 3; set q : ℕ := x.toNat % 3
    have hq : q < 3 := Nat.mod_lt _ (by omega)
    have hq0 : q ≠ 0 := fun h ↦ hndvd ⟨a, by omega⟩
    have hx_eq : x = ((3 * a + q : ℕ) : ℤ) := by
      have h1 : (x.toNat : ℤ) = x := Int.toNat_of_nonneg hx0
      have h2 : 3 * a + q = x.toNat := Nat.div_add_mod x.toNat 3; omega
    rw [betaStarSum_eq_of_not_dvd hr1 hpar hndvd, betaStarQ_eq_sum_Ico hr hx0]; congr 1
    have hcore := double_sum_beta_core hr hq a
    dsimp only at hcore ⊢
    change _ = (∑ p ∈ Finset.Ico (if q = 0 then 1 else 0) (a + 1), 1 / ((3 * p + q : ℕ) : ℝ)) -
      (∑ p ∈ Finset.Ico (if q = 0 then 1 else 0) (a + 1),
        betaWeight1 (3 * p + q) / ((3 * p + q : ℕ) : ℝ)) -
      (∑ p ∈ Finset.Ico (if q = 0 then 1 else 0) (a + r - 1),
        betaWeight2 (3 * p + q) / (((3 * p + q : ℕ) : ℝ) + 3 / 2))
    rw [← hcore, ite_eq_right hq0,
      show (((t : ℤ) - 2 * (r : ℤ) + s) / 6 + 1).toNat = a + 1 - 0 by omega]
    exact betaStarSum_double_reindex hr1 hpar hx_eq 0 (by omega)

/-- Evaluation of `betaStarSum r s t` as `betaStarQ r s t + (1/2) * betaLogIntegral m` when
`r ∈ {1, 2}`, `t ≡ s (mod 2)`, `0 ≤ t - 2r + s`, and `6 ∣ (t - 2r + s)`. -/
theorem betaStarSum_eq_Q_add_integral_of_dvd {r t : ℕ} {s : ℤ} (hr : r = 1 ∨ r = 2)
    (hpar : (t : ℤ) ≡ s [ZMOD 2]) (hnonneg : 0 ≤ (t : ℤ) - 2 * (r : ℤ) + s)
    (hdvd : (6 : ℤ) ∣ (t : ℤ) - 2 * (r : ℤ) + s) :
    betaStarSum r s t =
      betaStarQ r s t +
        (1 / 2 : ℝ) * betaLogIntegral ((((t : ℤ) + (r : ℤ) + s) / 3 - 1).toNat) := by
  have hr1 : 1 ≤ r := by omega
  set x : ℤ := ((t : ℤ) + s) / 2 - (r : ℤ)
  have h2x : 2 * x = (t : ℤ) - 2 * (r : ℤ) + s := by
    have := two_dvd_sub_of_modEq hpar; omega
  have hx0 : 0 ≤ x := by omega
  set a : ℕ := x.toNat / 3
  have hq0 : x.toNat % 3 = 0 := by rcases hdvd with ⟨k, hk⟩; omega
  have hx_eq : x = ((3 * a + 0 : ℕ) : ℤ) := by
    have h1 : (x.toNat : ℤ) = x := Int.toNat_of_nonneg hx0
    have h2 : 3 * a + x.toNat % 3 = x.toNat := Nat.div_add_mod x.toNat 3; omega
  rw [betaStarSum_eq_of_dvd hr1 hpar hnonneg hdvd, betaStarQ_eq_sum_Ico hr hx0]
  have hlog :
      Real.log 2 +
        ∑ i ∈ Finset.Icc 1 ((((t : ℤ) + (r : ℤ) + s) / 3 - 1).toNat),
          ((((((t : ℤ) + (r : ℤ) + s) / 3 - 1).toNat).choose i : ℕ) : ℝ) * (-1 : ℝ) ^ i /
            (i : ℝ) * (1 - (1 / 2 : ℝ) ^ i) =
      betaLogIntegral ((((t : ℤ) + (r : ℤ) + s) / 3 - 1).toNat) := by
    rw [betaLogIntegral_def, log_two_add_sum_eq_integral]
  have hcore := double_sum_beta_core hr (q := 0) (by omega) a
  simp only [ite_true] at hcore
  have hreind := betaStarSum_double_reindex hr1 hpar hx_eq 1 (by omega)
  rw [show (((t : ℤ) - 2 * (r : ℤ) + s) / 6).toNat = a + 1 - 1 by omega, hreind, hcore]
  change _ = (1 / 2 : ℝ) *
      ((∑ p ∈ Finset.Ico (if x.toNat % 3 = 0 then 1 else 0) (a + 1),
          1 / ((3 * p + x.toNat % 3 : ℕ) : ℝ)) -
        (∑ p ∈ Finset.Ico (if x.toNat % 3 = 0 then 1 else 0) (a + 1),
          betaWeight1 (3 * p + x.toNat % 3) / ((3 * p + x.toNat % 3 : ℕ) : ℝ)) -
        (∑ p ∈ Finset.Ico (if x.toNat % 3 = 0 then 1 else 0) (a + r - 1),
          betaWeight2 (3 * p + x.toNat % 3) / (((3 * p + x.toNat % 3 : ℕ) : ℝ) + 3 / 2))) + _
  rw [hq0]; simp only [ite_true]; linear_combination (1 / 2 : ℝ) * hlog

/-! ### Explicit Formula for `betaStar` and Rationality Dichotomy -/

private lemma betaStarSum_eq_Q_add_ite {r t : ℕ} {s : ℤ} (hr : r = 1 ∨ r = 2)
    (hpar : (t : ℤ) ≡ s [ZMOD 2]) (hgt : -6 < (t : ℤ) - 2 * (r : ℤ) + s) :
    betaStarSum r s t =
      betaStarQ r s t +
        (1 / 2 : ℝ) *
          if (6 : ℤ) ∣ (t : ℤ) - 2 * (r : ℤ) + s then
            betaLogIntegral ((((t : ℤ) + (r : ℤ) + s) / 3 - 1).toNat)
          else 0 := by
  by_cases hd : (6 : ℤ) ∣ (t : ℤ) - 2 * (r : ℤ) + s
  · rw [ite_eq_left hd]
    exact betaStarSum_eq_Q_add_integral_of_dvd hr hpar (by rcases hd with ⟨q, hq⟩; omega) hd
  · rw [ite_eq_right hd, mul_zero, add_zero]
    exact betaStarSum_eq_Q_of_not_dvd hr hpar hd

/-- Explicit closed-form evaluation of `betaStar t` for even `t ≥ 2`. -/
theorem betaStar_eq_even {t : ℕ} (ht : 2 ≤ t) (heven : Even t) :
    betaStar t =
      (1 / 2 : ℝ) *
        (mod3Sum ((t : ℤ) / 2 - 2) ((t : ℤ) / 2 - 2) (fun n ↦ 1 / (n : ℝ)) -
          mod3Sum ((t : ℤ) / 2 - 2) ((t : ℤ) / 2 - 2) (fun n ↦ betaWeight1 n / (n : ℝ)) +
          (if (6 : ℤ) ∣ (t : ℤ) - 4 then betaLogIntegral ((t + 2) / 3 - 1) else 0) -
          mod3Sum ((t : ℤ) / 2 - 2) ((t : ℤ) / 2 - 2)
            (fun n ↦ betaWeight2 n / ((n : ℝ) + 3 / 2)) +
          mod3Sum ((t : ℤ) / 2 - 1) ((t : ℤ) / 2 - 1) (fun n ↦ 1 / (n : ℝ)) -
          mod3Sum ((t : ℤ) / 2 - 1) ((t : ℤ) / 2 - 1) (fun n ↦ betaWeight1 n / (n : ℝ)) +
          (if (6 : ℤ) ∣ (t : ℤ) - 2 then betaLogIntegral ((t + 1) / 3 - 1) else 0) -
          mod3Sum ((t : ℤ) / 2 - 1) ((t : ℤ) / 2 - 4)
            (fun n ↦ betaWeight2 n / ((n : ℝ) + 3 / 2))) := by
  have hpar : (t : ℤ) ≡ (0 : ℤ) [ZMOD 2] := by
    rcases heven with ⟨k, rfl⟩; exact Int.modEq_zero_iff_dvd.mpr ⟨k, by omega⟩
  rw [betaStar_even heven,
    betaStarSum_eq_Q_add_ite (Or.inr rfl) hpar (by omega),
    betaStarSum_eq_Q_add_ite (Or.inl rfl) hpar (by omega),
    betaStarQ_def, betaStarQ_def]
  have hr21 : ((2 : ℤ) - 1) / 2 = 0 := by norm_num
  have hr22 : ((2 : ℤ) - 2) / 2 = 0 := by norm_num
  have hr11 : ((1 : ℤ) - 1) / 2 = 0 := by norm_num
  have hr12 : ((1 : ℤ) - 2) / 2 = -1 := by norm_num
  simp only [Nat.cast_ofNat, Nat.cast_one, add_zero, hr21, hr22, hr11, hr12, mul_zero,
    show (t : ℤ) - 2 * 2 = (t : ℤ) - 4 by ring, show (t : ℤ) - 2 * 1 = (t : ℤ) - 2 by ring,
    show ((t : ℤ) / 2 - 1) + 3 * (-1) = (t : ℤ) / 2 - 4 by ring,
    show (((t : ℤ) + (2 : ℤ)) / 3 - 1).toNat = (t + 2) / 3 - 1 by omega,
    show (((t : ℤ) + (1 : ℤ)) / 3 - 1).toNat = (t + 1) / 3 - 1 by omega]; ring

/-- Explicit closed-form evaluation of `betaStar t` for odd `t`. -/
theorem betaStar_eq_odd {t : ℕ} (hodd : Odd t) :
    betaStar t =
      (1 / 2 : ℝ) *
        (mod3Sum (((t : ℤ) - 1) / 2) (((t : ℤ) - 1) / 2) (fun n ↦ 1 / (n : ℝ)) -
          mod3Sum (((t : ℤ) - 1) / 2) (((t : ℤ) - 1) / 2) (fun n ↦ betaWeight1 n / (n : ℝ)) +
          (if (6 : ℤ) ∣ (t : ℤ) - 1 then betaLogIntegral ((t + 2) / 3 - 1) else 0) -
          mod3Sum (((t : ℤ) - 1) / 2) (((t : ℤ) - 1) / 2 - 3)
            (fun n ↦ betaWeight2 n / ((n : ℝ) + 3 / 2)) +
          mod3Sum (((t : ℤ) - 5) / 2) (((t : ℤ) - 5) / 2) (fun n ↦ 1 / (n : ℝ)) -
          mod3Sum (((t : ℤ) - 5) / 2) (((t : ℤ) - 5) / 2) (fun n ↦ betaWeight1 n / (n : ℝ)) +
          (if (6 : ℤ) ∣ (t : ℤ) - 5 then betaLogIntegral ((t + 1) / 3 - 1) else 0) -
          mod3Sum (((t : ℤ) - 5) / 2) (((t : ℤ) - 5) / 2)
            (fun n ↦ betaWeight2 n / ((n : ℝ) + 3 / 2))) := by
  have ht1 : 1 ≤ t := hodd.pos
  have hpar1 : (t : ℤ) ≡ (1 : ℤ) [ZMOD 2] := by
    rcases hodd with ⟨k, rfl⟩; change ((2 * k + 1 : ℕ) : ℤ) % 2 = 1 % 2; omega
  have hpar2 : (t : ℤ) ≡ (-1 : ℤ) [ZMOD 2] := by
    rcases hodd with ⟨k, rfl⟩; change ((2 * k + 1 : ℕ) : ℤ) % 2 = (-1 : ℤ) % 2; omega
  rw [betaStar_odd hodd,
    betaStarSum_eq_Q_add_ite (Or.inl rfl) hpar1 (by omega),
    betaStarSum_eq_Q_add_ite (Or.inr rfl) hpar2 (by omega),
    betaStarQ_def, betaStarQ_def]
  have hr11 : ((1 : ℤ) - 1) / 2 = 0 := by norm_num
  have hr12 : ((1 : ℤ) - 2) / 2 = -1 := by norm_num
  have hr21 : ((2 : ℤ) - 1) / 2 = 0 := by norm_num
  have hr22 : ((2 : ℤ) - 2) / 2 = 0 := by norm_num
  simp only [Nat.cast_one, Nat.cast_ofNat, hr11, hr12, hr21, hr22, mul_zero, add_zero,
    show ((t : ℤ) + 1) / 2 - 1 = ((t : ℤ) - 1) / 2 by omega,
    show ((t : ℤ) + (-1)) / 2 - 2 = ((t : ℤ) - 5) / 2 by omega,
    show (((t : ℤ) + (1 : ℤ) + 1) / 3 - 1).toNat = (t + 2) / 3 - 1 by omega,
    show (((t : ℤ) + (2 : ℤ) + -1) / 3 - 1).toNat = (t + 1) / 3 - 1 by omega,
    show (t : ℤ) - 2 * 1 + 1 = (t : ℤ) - 1 by ring,
    show (t : ℤ) - 2 * 2 + -1 = (t : ℤ) - 5 by ring,
    show ((t : ℤ) - 1) / 2 + 3 * (-1) = ((t : ℤ) - 1) / 2 - 3 by ring]; ring

private lemma exists_ratCast_betaWeight1 (n : ℕ) : ∃ q : ℚ, (q : ℝ) = betaWeight1 n :=
  ⟨1 / 2 + (if 2 ∣ n then (-1 : ℚ) ^ (n / 2) / (2 : ℚ) ^ n else 0) -
      (if 3 ∣ n then (3 / 2 : ℚ) / (2 : ℚ) ^ (2 * n / 3) else 0), by
    rw [betaWeight1_def]; push_cast; split_ifs <;> push_cast <;> rfl⟩

private lemma exists_ratCast_betaWeight2 (n : ℕ) : ∃ q : ℚ, (q : ℝ) = betaWeight2 n :=
  ⟨1 / 2 + (if 2 ∣ n then (1 / 4 : ℚ) * (-1 : ℚ) ^ (n / 2) / (2 : ℚ) ^ n else 0) +
      (if 2 ∣ (n - 1) then (1 / 4 : ℚ) * (-1 : ℚ) ^ ((n - 1) / 2) / (2 : ℚ) ^ n else 0) -
      (if 3 ∣ n then (3 / 4 : ℚ) / (2 : ℚ) ^ (2 * n / 3) else 0), by
    rw [betaWeight2_def]; push_cast; split_ifs <;> push_cast <;> rfl⟩

private lemma exists_ratCast_mod3Sum (x hi : ℤ) {f : ℕ → ℝ}
    (hf : ∀ n : ℕ, ∃ q : ℚ, (q : ℝ) = f n) : ∃ q : ℚ, (q : ℝ) = mod3Sum x hi f := by
  choose g hg using hf
  exact ⟨∑ n ∈ (Finset.Icc 1 hi.toNat).filter (fun n : ℕ ↦ (n : ℤ) ≡ x [ZMOD 3]), g n, by
    rw [mod3Sum_def, Rat.cast_sum]; exact Finset.sum_congr rfl fun n _ ↦ hg n⟩

private lemma exists_ratCast_betaStarQ (r : ℕ) (s : ℤ) (t : ℕ) :
    ∃ q : ℚ, (q : ℝ) = betaStarQ r s t := by
  obtain ⟨q₁, hq₁⟩ := exists_ratCast_mod3Sum (((t : ℤ) + s) / 2 - r) (((t : ℤ) + s) / 2 - r)
    (f := fun n ↦ 1 / (n : ℝ)) fun n ↦ ⟨1 / (n : ℚ), by push_cast; rfl⟩
  obtain ⟨q₂, hq₂⟩ := exists_ratCast_mod3Sum (((t : ℤ) + s) / 2 - r)
    ((((t : ℤ) + s) / 2 - r) + 3 * (((r : ℤ) - 1) / 2))
    (f := fun n ↦ betaWeight1 n / (n : ℝ)) fun n ↦ by
      obtain ⟨w, hw⟩ := exists_ratCast_betaWeight1 n; exact ⟨w / (n : ℚ), by push_cast; rw [hw]⟩
  obtain ⟨q₃, hq₃⟩ := exists_ratCast_mod3Sum (((t : ℤ) + s) / 2 - r)
    ((((t : ℤ) + s) / 2 - r) + 3 * (((r : ℤ) - 2) / 2))
    (f := fun n ↦ betaWeight2 n / ((n : ℝ) + 3 / 2)) fun n ↦ by
      obtain ⟨w, hw⟩ := exists_ratCast_betaWeight2 n
      exact ⟨w / ((n : ℚ) + 3 / 2), by push_cast; rw [hw]⟩
  exact ⟨(1 / 2 : ℚ) * (q₁ - q₂ - q₃), by rw [betaStarQ_def]; push_cast; rw [hq₁, hq₂, hq₃]⟩

private lemma betaStarSum_eq_rat_add_log_two {r t : ℕ} {s : ℤ} (hr : r = 1 ∨ r = 2)
    (hpar : (t : ℤ) ≡ s [ZMOD 2]) (hgt : -6 < (t : ℤ) - 2 * (r : ℤ) + s) :
    ∃ q : ℚ, betaStarSum r s t =
      (q : ℝ) + if (6 : ℤ) ∣ (t : ℤ) - 2 * (r : ℤ) + s then (1 / 2 : ℝ) * Real.log 2 else 0 := by
  obtain ⟨q₀, hq₀⟩ := exists_ratCast_betaStarQ r s t
  rw [betaStarSum_eq_Q_add_ite hr hpar hgt, ← hq₀]
  set m := (((t : ℤ) + (r : ℤ) + s) / 3 - 1).toNat
  have hlog : betaLogIntegral m =
      ((∑ i ∈ Finset.Icc 1 m, (m.choose i : ℚ) * (-1 : ℚ) ^ i / (i : ℚ) *
        (1 - (1 / 2 : ℚ) ^ i) : ℚ) : ℝ) + Real.log 2 := by
    rw [betaLogIntegral_def, ← log_two_add_sum_eq_integral, add_comm]; congr 1; push_cast; rfl
  by_cases hd : (6 : ℤ) ∣ (t : ℤ) - 2 * (r : ℤ) + s
  · rw [ite_eq_left hd, ite_eq_left hd, hlog]
    exact ⟨q₀ + (1 / 2 : ℚ) * ∑ i ∈ Finset.Icc 1 m, (m.choose i : ℚ) * (-1 : ℚ) ^ i / (i : ℚ) *
      (1 - (1 / 2 : ℚ) ^ i), by push_cast; ring⟩
  · rw [ite_eq_right hd, ite_eq_right hd]; exact ⟨q₀, by ring⟩

/-- Decomposition of `betaStar t` into a rational number plus `0` (when `3 ∣ t`) or `(1/2) * log 2`
(when `3 ∤ t`), for every `1 ≤ t`. -/
theorem betaStar_eq_rat_add_log_two {t : ℕ} (ht : 1 ≤ t) :
    ∃ q : ℚ, betaStar t = (q : ℝ) + if 3 ∣ t then 0 else (1 / 2 : ℝ) * Real.log 2 := by
  rcases Nat.even_or_odd t with heven | hodd
  · have ht2 : 2 ≤ t := by rcases heven with ⟨k, rfl⟩; omega
    have hpar : (t : ℤ) ≡ (0 : ℤ) [ZMOD 2] := by
      rcases heven with ⟨k, rfl⟩; exact Int.modEq_zero_iff_dvd.mpr ⟨k, by omega⟩
    obtain ⟨q₁, hq₁⟩ :=
      betaStarSum_eq_rat_add_log_two (r := 2) (s := 0) (Or.inr rfl) hpar (by omega)
    obtain ⟨q₂, hq₂⟩ :=
      betaStarSum_eq_rat_add_log_two (r := 1) (s := 0) (Or.inl rfl) hpar (by omega)
    refine ⟨q₁ + q₂, ?_⟩
    rw [betaStar_even heven, hq₁, hq₂]
    by_cases h3 : 3 ∣ t
    · have h1 : ¬ (6 : ℤ) ∣ (t : ℤ) - 2 * (2 : ℕ) + 0 := by omega
      have h2 : ¬ (6 : ℤ) ∣ (t : ℤ) - 2 * (1 : ℕ) + 0 := by omega
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]; push_cast; ring
    · rcases (by rcases heven with ⟨k, rfl⟩; omega : t % 6 = 2 ∨ t % 6 = 4) with h2 | h4
      · have hd1 : ¬ (6 : ℤ) ∣ (t : ℤ) - 2 * (2 : ℕ) + 0 := by omega
        have hd2 : (6 : ℤ) ∣ (t : ℤ) - 2 * (1 : ℕ) + 0 := ⟨(t - 2) / 6, by omega⟩
        rw [ite_eq_right hd1, ite_eq_left hd2, ite_eq_right h3]; push_cast; ring
      · have hd1 : (6 : ℤ) ∣ (t : ℤ) - 2 * (2 : ℕ) + 0 := ⟨(t - 4) / 6, by omega⟩
        have hd2 : ¬ (6 : ℤ) ∣ (t : ℤ) - 2 * (1 : ℕ) + 0 := by omega
        rw [ite_eq_left hd1, ite_eq_right hd2, ite_eq_right h3]; push_cast; ring
  · have hpar1 : (t : ℤ) ≡ (1 : ℤ) [ZMOD 2] := by
      rcases hodd with ⟨k, rfl⟩; change ((2 * k + 1 : ℕ) : ℤ) % 2 = 1 % 2; omega
    have hpar2 : (t : ℤ) ≡ (-1 : ℤ) [ZMOD 2] := by
      rcases hodd with ⟨k, rfl⟩; change ((2 * k + 1 : ℕ) : ℤ) % 2 = (-1 : ℤ) % 2; omega
    obtain ⟨q₁, hq₁⟩ :=
      betaStarSum_eq_rat_add_log_two (r := 1) (s := 1) (Or.inl rfl) hpar1 (by omega)
    obtain ⟨q₂, hq₂⟩ :=
      betaStarSum_eq_rat_add_log_two (r := 2) (s := -1) (Or.inr rfl) hpar2 (by omega)
    refine ⟨q₁ + q₂, ?_⟩
    rw [betaStar_odd hodd, hq₁, hq₂]
    by_cases h3 : 3 ∣ t
    · have h1 : ¬ (6 : ℤ) ∣ (t : ℤ) - 2 * (1 : ℕ) + 1 := by omega
      have h2 : ¬ (6 : ℤ) ∣ (t : ℤ) - 2 * (2 : ℕ) + -1 := by omega
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]; push_cast; ring
    · rcases (by rcases hodd with ⟨k, rfl⟩; omega : t % 6 = 1 ∨ t % 6 = 5) with h1 | h5
      · have hd1 : (6 : ℤ) ∣ (t : ℤ) - 2 * (1 : ℕ) + 1 := ⟨(t - 1) / 6, by omega⟩
        have hd2 : ¬ (6 : ℤ) ∣ (t : ℤ) - 2 * (2 : ℕ) + -1 := by omega
        rw [ite_eq_left hd1, ite_eq_right hd2, ite_eq_right h3]; push_cast; ring
      · have hd1 : ¬ (6 : ℤ) ∣ (t : ℤ) - 2 * (1 : ℕ) + 1 := by omega
        have hd2 : (6 : ℤ) ∣ (t : ℤ) - 2 * (2 : ℕ) + -1 := ⟨(t - 5) / 6, by omega⟩
        rw [ite_eq_right hd1, ite_eq_left hd2, ite_eq_right h3]; push_cast; ring

/-- For every `1 ≤ t`, `betaStar t` lies in the field extension `ℚ(log 2)` inside `ℝ`. -/
theorem betaStar_mem_adjoin_log_two {t : ℕ} (ht : 1 ≤ t) :
    betaStar t ∈ IntermediateField.adjoin ℚ ({Real.log 2} : Set ℝ) := by
  obtain ⟨q, hq⟩ := betaStar_eq_rat_add_log_two ht
  rw [hq]
  have hq_mem : (q : ℝ) ∈ IntermediateField.adjoin ℚ ({Real.log 2} : Set ℝ) := by
    exact_mod_cast (IntermediateField.adjoin ℚ ({Real.log 2} : Set ℝ)).algebraMap_mem q
  split_ifs
  · simpa only [add_zero] using hq_mem
  · have hhalf : (1 / 2 : ℝ) ∈ IntermediateField.adjoin ℚ ({Real.log 2} : Set ℝ) := by
      have h : ((1 / 2 : ℚ) : ℝ) ∈ IntermediateField.adjoin ℚ ({Real.log 2} : Set ℝ) := by
        exact_mod_cast
          (IntermediateField.adjoin ℚ ({Real.log 2} : Set ℝ)).algebraMap_mem (1 / 2 : ℚ)
      simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using h
    exact add_mem hq_mem
      (mul_mem hhalf (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)))

/-- Rationality dichotomy for `betaStar`: for every `1 ≤ t`, `betaStar t` is rational if and only
if `3 ∣ t`. -/
theorem betaStar_mem_rat_iff {t : ℕ} (ht : 1 ≤ t) :
    (∃ q : ℚ, (q : ℝ) = betaStar t) ↔ 3 ∣ t := by
  obtain ⟨q₀, hq₀⟩ := betaStar_eq_rat_add_log_two ht
  constructor
  · rintro ⟨q, hq⟩; by_contra h3; rw [ite_eq_right h3] at hq₀
    have hlog : ((2 * (q - q₀) : ℚ) : ℝ) = Real.log 2 := by push_cast; linarith
    exact Real.transcendental_rat_log_two.irrational ⟨2 * (q - q₀), hlog⟩
  · intro h3; rw [ite_eq_left h3, add_zero] at hq₀; exact ⟨q₀, hq₀.symm⟩

end Papers.arxiv_2406_18480

end
