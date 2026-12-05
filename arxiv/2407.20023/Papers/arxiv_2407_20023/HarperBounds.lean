module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tingyu Tao, "Optimization of the Implicit Constant for Upper Bounds for Moments of the Riemann
Zeta Function", arXiv:2407.20023 (v1), https://arxiv.org/abs/2407.20023v1. Original paper
copyright (c) 2024 the author, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2407_20023/README.md. -/

public import Papers.arxiv_2407_20023.Parameters

import Papers.arxiv_2407_20023.HarperSetup
import PaperLib.NumberTheory.ZetaMoments.HarperMoments
import PaperLib.NumberTheory.ZetaMoments.CosineDiagonal
import PaperLib.NumberTheory.Analytic.DirichletMoment
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Harper Exponential and Exceptional-Set Moment Bounds

Proofs of the main integral bounds on the well-behaved set $\mathcal{T}_{k, T}$ and the
exceptional sets $\mathcal{S}_{k, T}(0)$ and $\mathcal{S}_{k, T}(j)$ ($1 \le j \le \mathcal{I} - 1$)
for the rational parameter triple $(c_1, c_2, c_3) = (5 / 2, 93 / 5, 3 / 4)$ from Tingyu Tao,
*Optimization of the Implicit Constant for Upper Bounds for Moments of the Riemann Zeta Function*
(`arXiv:2407.20023v1`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2407_20023`:
- `harper_lemma1_param`, `harper_lemma1`: exponential moment bound over $\mathcal{T}_{k, T}$ for
  any `IsHarperLemma1Params c₁ c₂ c₃` (specialized at $(5 / 2, 93 / 5, 3 / 4)$).
- `harper_lemma2_zero_param`, `harper_lemma2_zero`: measure bound on $\mathcal{S}_{k, T}(0)$ for
  any $c_1 > 1$, $c_2 \ge 0$, and $c_3 > 3 / 4$ or $(c_3 = 3 / 4 \land c_1 > 2)$ (specialized at
  $(5 / 2, 93 / 5, 3 / 4)$).
- `harper_lemma2_param`, `harper_lemma2`: exponential moment bound over $\mathcal{S}_{k, T}(j)$
  ($1 \le j \le \mathcal{I} - 1$) for any `IsHarperLemma2Params c₁ c₂ c₃` (specialized at
  $(5 / 2, 93 / 5, 3 / 4)$).

## Source correspondence

Anchors to `main.tex` (`arXiv:2407.20023v1`):
- Lines 103–110 (`\label{lemma1}`, with the repaired negative sign `-c₂ k (1 - c₃)` as on lines
  297 and 353) and lines 272–319: `harper_lemma1_param`, `harper_lemma1`.
- Lines 112–123 and lines 321–337: `harper_lemma2_zero_param`,
  `harper_lemma2_zero`, `harper_lemma2_param`, `harper_lemma2`.

## Formalization Notes

See `README.md#formalization-notes` (§§1.1, 2.1, 2.2) and `Papers/arxiv_2407_20023/Errata.lean`.
Lemma 1's statement on line 106 prints a positive exponent sign `+c₂ k (1 - c₃)` (repaired to
`-c₂ k (1 - c₃)` in `IsHarperLemma1Params`), Lemma 2's $\mathcal{S}(0)$ bound fails when
$c_3 < 3 / 4$ (repaired via the sharp condition $c_3 > 3 / 4 \lor (c_3 = 3 / 4 \land c_1 > 2)$),
and Lemma 2's Section 3 derivation on line 326 omits a factor of $2$ in the $c_4$ threshold
(repaired in `IsHarperLemma2Params` and instantiated at $(5 / 2, 93 / 5, 3 / 4)$).
-/

@[expose] public section

open MeasureTheory AnalyticNumberTheory Finset

namespace Papers.arxiv_2407_20023

private lemma sum_range_eq_sum_Icc_bounds {α : Type*} [AddCommMonoid α] (f : ℕ → α) (n : ℕ) :
    ∑ i ∈ range n, f (i + 1) = ∑ i ∈ Icc 1 n, f i := by
  refine sum_bij (fun i _ ↦ i + 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro i hi; rw [mem_range] at hi; exact mem_Icc.mpr ⟨by omega, by omega⟩
  · intro _ _ _ _ h; omega
  · intro i hi; rw [mem_Icc] at hi; exact ⟨i - 1, mem_range.mpr (by omega), by omega⟩

/-! ### Lemma 1: Exponential Moment Bound on $\mathcal{T}_{k, T}$ -/

/-- Parametric exponential moment bound on $\mathcal{T}_{k, T}$ under `IsHarperLemma1Params`:
there exists a constant $C_1 > 0$ depending only on $(c_1, c_2, c_3)$ such that for all $k \ge 1$
and $T \ge \exp(\exp((10000 k)^2))$, the integral over $\mathcal{T}_{k, T}$ of
$\exp(2 k \mathrm{Re} \sum_{p \le T^{\beta_{\mathcal{I}}}} \dots)$ is at most
$C_1 T (\log T)^{k^2}$. -/
theorem harper_lemma1_param {c₁ c₂ c₃ : ℝ} (hp : IsHarperLemma1Params c₁ c₂ c₃) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ k : ℝ, 1 ≤ k →
      ∀ T : ℝ, Real.exp (Real.exp ((10000 * k) ^ 2)) ≤ T → ∫ t in harperSetT c₁ c₂ c₃ k T,
          Real.exp (2 * k * (∑ p ∈ Nat.primesBelow
            (⌊T ^ harperBeta c₁ T (harperIndex c₁ c₂ k T)⌋₊ + 1),
            (1 : ℂ) / (p : ℂ) ^ (((1 / 2 + 1 / (harperBeta c₁ T
              (harperIndex c₁ c₂ k T) * Real.log T) : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
              ((Real.log (T ^ harperBeta c₁ T (harperIndex c₁ c₂ k T) / (p : ℝ)) /
                Real.log (T ^ harperBeta c₁ T (harperIndex c₁ c₂ k T)) : ℝ) : ℂ)).re) ≤
          C₁ * T * (Real.log T) ^ (k ^ 2) := by
  have hp' := hp
  obtain ⟨hc₁_gt1, hc₂_pos, hc₃_pos, _, _⟩ := hp'
  obtain ⟨C_trunc, hC_trunc_pos, htrunc⟩ := harper_prod_truncExp_bound_param hc₁_gt1 hc₃_pos
  refine ⟨C_trunc * (1 + 8 * Real.pi), by positivity, fun k hk T hT_ge ↦ ?_⟩
  obtain ⟨hT_gt_e, _, _, hlogT_exp8, _, hT_pow_ge2⟩ := harper_scale_setup_param hc₁_gt1 hk hT_ge
  have hT_gt1 : 1 < T :=
    (by linarith [Real.add_one_lt_exp one_ne_zero] : (1 : ℝ) < Real.exp 1).trans hT_gt_e
  have hT_pos : 0 < T := zero_lt_one.trans hT_gt1
  set I : ℕ := harperIndex c₁ c₂ k T
  have hI1 : 1 ≤ I := one_le_harperIndex c₁ c₂ k T
  have hβI_le : harperBeta c₁ T I ≤ Real.exp (-1) := harperBeta_harperIndex_le_exp_neg_one hc₁_gt1
    hc₂_pos (mul_exp_neg_le_exp_neg_one_of_lemma1 hp) hk hT_ge
  have hβI_le1 : harperBeta c₁ T I ≤ 1 := hβI_le.trans (Real.exp_le_one_iff.mpr (by norm_num))
  set n' : ℕ := harperTruncCutoff c₁ c₃ k T I
  have hn'_le : n' ≤ I := harperTruncCutoff_le c₁ c₃ k T I
  let r : ℕ → ℕ := fun i ↦ Nat.ceil (4 * k * (harperBeta c₁ T i) ^ (-c₃))
  let a : ℕ → ℝ := fun p ↦ if 1 ≤ p ∧ (p : ℝ) ≤ T ^ harperBeta c₁ T I then
      k * harperWeight (T ^ harperBeta c₁ T I) p / Real.sqrt (p : ℝ) else 0
  have ha_nn : ∀ p : ℕ, 0 ≤ a p := fun p ↦ by
    dsimp [a]; split_ifs with hp'
    · have hw := harperWeight_nonneg (by linarith [hT_pow_ge2 I hI1]) hp'.1 hp'.2; positivity
    · exact le_rfl
  let rhs : ℝ → ℝ := fun t ↦ C_trunc * ∏ i ∈ range n', ‖truncExp (r (i + 1))
        (cosPrimeSum (harperBlockPrimes c₁ T (i + 1)) a t : ℂ)‖ ^ 2
  have h_pt_le : ∀ t ∈ harperSetT c₁ c₂ c₃ k T,
      Real.exp (2 * k * (∑ p ∈ Nat.primesBelow (⌊T ^ harperBeta c₁ T I⌋₊ + 1),
        (1 : ℂ) / (p : ℂ) ^ (((1 / 2 + 1 / (harperBeta c₁ T I * Real.log T) : ℝ) : ℂ) +
          (t : ℂ) * Complex.I) * ((Real.log (T ^ harperBeta c₁ T I / (p : ℝ)) /
            Real.log (T ^ harperBeta c₁ T I) : ℝ) : ℂ)).re) ≤ rhs t := fun t ht ↦ by
    rw [← sum_harperG_eq_primeSum hc₁_gt1 hT_gt_e I I t, Complex.re_sum]
    exact htrunc hk (by linarith) le_rfl hT_gt_e hβI_le1
      fun i hi ↦ (mem_harperSetT_iff.mp ht).2 i hi
  have hrhs_cont : Continuous rhs := continuous_const.mul (continuous_finsetProd _ fun i _ ↦
      continuous_truncExp_cosPrimeSum (harperBlockPrimes c₁ T (i + 1)) (r (i + 1)) a)
  have hint_rhs_Icc : IntegrableOn rhs (Set.Icc T (2 * T)) :=
    hrhs_cont.continuousOn.integrableOn_Icc
  have hmono1 := setIntegral_mono_on
    ((harper_integrand_integrableOn_param c₁ I).mono_set (harperSetT_subset_Icc c₁ c₂ c₃ k T))
    (hint_rhs_Icc.mono_set (harperSetT_subset_Icc c₁ c₂ c₃ k T))
    (measurableSet_harperSetT c₁ c₂ c₃ k T) h_pt_le
  have hmono2 := setIntegral_mono_set hint_rhs_Icc
    (Filter.Eventually.of_forall fun t ↦ by dsimp [rhs]; positivity)
    (Filter.Eventually.of_forall (harperSetT_subset_Icc c₁ c₂ c₃ k T))
  have hint_eq : ∫ t in Set.Icc T (2 * T), rhs t =
      C_trunc * ∫ t in T..(2 * T), ∏ i ∈ range n', ‖truncExp (r (i + 1))
          (cosPrimeSum (harperBlockPrimes c₁ T (i + 1)) a t : ℂ)‖ ^ 2 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : T ≤ 2 * T)]
    simp [rhs, intervalIntegral.integral_const_mul]
  have hmom_le : ∫ t in T..(2 * T), ∏ i ∈ range n', ‖truncExp (r (i + 1))
            (cosPrimeSum (harperBlockPrimes c₁ T (i + 1)) a t : ℂ)‖ ^ 2 ≤
        (1 + 8 * Real.pi) * T * (Real.log T) ^ (k ^ 2) := by
    by_cases hn'0 : n' = 0
    · rw [hn'0]; simp only [range_zero, prod_empty, intervalIntegral.integral_const, smul_eq_mul,
        mul_one, show 2 * T - T = T by ring]
      have hlogT_ge1 : 1 ≤ Real.log T := (Real.one_le_exp (by positivity)).trans hlogT_exp8
      have hpow_ge1 : 1 ≤ (Real.log T) ^ (k ^ 2) := Real.one_le_rpow hlogT_ge1 (sq_nonneg k)
      have hpi : 1 ≤ 1 + 8 * Real.pi := by linarith [Real.pi_pos]
      nlinarith [mul_le_mul hpi hpow_ge1 zero_le_one (by positivity)]
    · have hn'1 : 1 ≤ n' := by omega
      have hJ_eq : n' - 1 + 1 = n' := Nat.sub_add_cancel hn'1
      have hsum_deg_le : ∑ i ∈ Icc 1 (n' - 1 + 1), harperBeta c₁ T i *
          (Nat.ceil (4 * k * (harperBeta c₁ T i) ^ (-c₃)) : ℝ) ≤ 23 / 50 := by
        rw [hJ_eq]
        exact (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hn'_le) fun i _ _ ↦
          mul_nonneg (harperBeta_nonneg (by linarith) T i) (Nat.cast_nonneg _)).trans
            (harper_lemma1_deg_sum_le_param hp hk hT_ge)
      set M : ℕ := Nat.ceil (T ^ (23 / 50 : ℝ))
      have hM_pos : 0 < M := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hT_pos _)
      have hM_sq_le : (M : ℝ) ^ 2 ≤ 4 * T := by
        have hM_le := harper_ceil_rpow_le hT_gt1 (by norm_num : (0 : ℝ) ≤ 23 / 50)
        have hsq := pow_le_pow_left₀ (Nat.cast_nonneg M) hM_le 2
        have hpow : (T ^ (23 / 50 : ℝ)) ^ 2 = T ^ (23 / 25 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le]; norm_num
        have hleT : T ^ (23 / 25 : ℝ) ≤ T := by
          conv_rhs => rw [← Real.rpow_one T]
          exact Real.rpow_le_rpow_of_exponent_le hT_gt1.le (by norm_num)
        nlinarith
      have hmom := integral_prod_truncExp_cosPrimeSum_le
        (J := n' - 1) (B := fun i ↦ harperBlockPrimes c₁ T (i + 1))
        (fun _ _ _ hp' ↦ prime_of_mem_harperBlockPrimes hp')
        (fun _ _ _ _ hij ↦ harperBlockPrimes_disjoint hc₁_gt1 hT_gt_e (by omega))
        (fun i ↦ r (i + 1)) ha_nn hM_pos
        (hJ_eq ▸ harper_prod_max_pow_le_param hc₁_gt1 hk hT_ge hsum_deg_le (Nat.le_ceil _))
        (T := T) hT_pos.le
      rw [hJ_eq, sum_range_eq_sum_Icc_bounds
        (fun i ↦ ∑ p ∈ harperBlockPrimes c₁ T i, a p ^ 2)] at hmom
      have hdiag : Real.exp (∑ i ∈ Icc 1 n', ∑ p ∈ harperBlockPrimes c₁ T i, a p ^ 2) ≤
          (Real.log T) ^ (k ^ 2) :=
        (Real.exp_le_exp.mpr (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hn'_le)
          fun _ _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _)).trans
          (harper_diag_mertens_le_param hc₁_gt1 hk hT_ge hI1 hβI_le)
      exact hmom.trans (mul_le_mul (by nlinarith [Real.pi_pos]) hdiag (Real.exp_pos _).le
        (by positivity))
  calc ∫ t in harperSetT c₁ c₂ c₃ k T, _
      ≤ ∫ t in harperSetT c₁ c₂ c₃ k T, rhs t := hmono1
    _ ≤ ∫ t in Set.Icc T (2 * T), rhs t := hmono2
    _ = C_trunc * ∫ t in T..(2 * T), _ := hint_eq
    _ ≤ C_trunc * ((1 + 8 * Real.pi) * T * (Real.log T) ^ (k ^ 2)) :=
        mul_le_mul_of_nonneg_left hmom_le hC_trunc_pos.le
    _ = C_trunc * (1 + 8 * Real.pi) * T * (Real.log T) ^ (k ^ 2) := by ring

/-- Exponential moment bound on $\mathcal{T}_{k, T}$ for
$(c_1, c_2, c_3) = (5 / 2, 93 / 5, 3 / 4)$. -/
theorem harper_lemma1 : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ k : ℝ, 1 ≤ k →
      ∀ T : ℝ, Real.exp (Real.exp ((10000 * k) ^ 2)) ≤ T → ∫ t in harperSetT taoC1 taoC2 taoC3 k T,
          Real.exp (2 * k * (∑ p ∈ Nat.primesBelow
            (⌊T ^ harperBeta taoC1 T (harperIndex taoC1 taoC2 k T)⌋₊ + 1),
            (1 : ℂ) / (p : ℂ) ^ (((1 / 2 + 1 / (harperBeta taoC1 T
              (harperIndex taoC1 taoC2 k T) * Real.log T) : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
              ((Real.log (T ^ harperBeta taoC1 T (harperIndex taoC1 taoC2 k T) / (p : ℝ)) /
                Real.log (T ^ harperBeta taoC1 T (harperIndex taoC1 taoC2 k T)) : ℝ) : ℂ)).re) ≤
          C₁ * T * (Real.log T) ^ (k ^ 2) :=
  harper_lemma1_param isHarperLemma1Params_tao

/-! ### Lemma 2: Exceptional-Set Measure and Moment Bounds on $\mathcal{S}_{k, T}(j)$ -/

private lemma harper_lemma2_zero_kernel_le {c₁ c₃ : ℝ} (hc₁ : 1 < c₁)
    (hc₃ : 3 / 4 < c₃ ∨ (c₃ = 3 / 4 ∧ 2 < c₁)) :
    ∃ K : ℝ, 0 < K ∧ ∀ u : ℝ, (10 ^ 8 : ℝ) ≤ u →
      let q : ℕ := Nat.floor (u ^ 2)
      u ^ 3 * Real.exp (-(q : ℝ) - (4 * c₃ - 3) * (q : ℝ) * Real.log u) ≤
        K * Real.exp (-2 * u ^ 2 / c₁) := by
  have hc₁_pos : 0 < c₁ := zero_lt_one.trans hc₁
  rcases hc₃ with hc₃_gt | ⟨rfl, hc₁_gt2⟩
  · set α : ℝ := (4 * c₃ - 3) / 2
    have hα_pos : 0 < α := by dsimp [α]; linarith
    set U₀ : ℝ := max 1 (Real.exp ((2 / c₁ + 1) / α))
    refine ⟨max 2 (U₀ ^ 3 * Real.exp (U₀ ^ 2 * (2 / c₁))),
      lt_of_lt_of_le (by norm_num) (le_max_left _ _), fun u hu ↦ ?_⟩
    intro q
    have hu_ge1 : 1 ≤ u := by linarith
    have hu_pos : 0 < u := by linarith
    have hq_ge : u ^ 2 / 2 ≤ (q : ℝ) := by
      have hlt : u ^ 2 - 1 < (q : ℝ) := by linarith [Nat.lt_floor_add_one (u ^ 2)]
      nlinarith
    have hlogu_nn : 0 ≤ Real.log u := Real.log_nonneg hu_ge1
    have hexp_le : Real.exp (-(q : ℝ) - (4 * c₃ - 3) * (q : ℝ) * Real.log u) ≤
        Real.exp (u ^ 2 * (2 / c₁ - α * Real.log u)) * Real.exp (-2 * u ^ 2 / c₁) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have h1 : α * u ^ 2 ≤ (4 * c₃ - 3) * (q : ℝ) := by dsimp [α]; nlinarith
      have h2 := mul_le_mul_of_nonneg_right h1 hlogu_nn
      have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
      nlinarith [show u ^ 2 * (2 / c₁ - α * Real.log u) + -2 * u ^ 2 / c₁ =
        -(α * u ^ 2 * Real.log u) by ring]
    have hu3_bd : u ^ 3 * Real.exp (u ^ 2 * (2 / c₁ - α * Real.log u)) ≤
        max 2 (U₀ ^ 3 * Real.exp (U₀ ^ 2 * (2 / c₁))) := by
      by_cases hu_le : u ≤ U₀
      · refine le_trans ?_ (le_max_right _ _)
        have h1 : u ^ 2 * (2 / c₁ - α * Real.log u) ≤ U₀ ^ 2 * (2 / c₁) := by
          have h2 : u ^ 2 ≤ U₀ ^ 2 := by nlinarith
          nlinarith [mul_nonneg hα_pos.le hlogu_nn, sq_nonneg u,
            div_pos (by norm_num : (0 : ℝ) < 2) hc₁_pos]
        exact mul_le_mul (pow_le_pow_left₀ hu_pos.le hu_le 3) (Real.exp_le_exp.mpr h1)
          (Real.exp_pos _).le (by positivity)
      · push Not at hu_le; refine le_trans ?_ (le_max_left _ _)
        have hlog_gt : (2 / c₁ + 1) / α < Real.log u := by
          have h := Real.log_lt_log (Real.exp_pos _) ((le_max_right _ _).trans_lt hu_le)
          rwa [Real.log_exp] at h
        have h2 : 2 / c₁ - α * Real.log u ≤ -1 := by linarith [(div_lt_iff₀ hα_pos).mp hlog_gt]
        have hsum := Real.sum_le_exp_of_nonneg (sq_nonneg u) 3
        have hterm : (u ^ 2) ^ 2 / ((2 : ℕ).factorial : ℝ) ≤
            ∑ i ∈ range 3, (u ^ 2) ^ i / (i.factorial : ℝ) :=
          single_le_sum (fun i _ ↦ div_nonneg (pow_nonneg (sq_nonneg u) i) (Nat.cast_nonneg _))
            (mem_range.mpr (by decide))
        norm_num [Nat.factorial] at hterm
        have hu4 : u ^ 3 ≤ u ^ 4 := by nlinarith [pow_nonneg hu_pos.le 3]
        have h3 : u ^ 3 * Real.exp (-u ^ 2) ≤ 2 := by
          rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
          linarith [hterm.trans hsum]
        exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith))
          (by positivity)).trans h3
    calc u ^ 3 * Real.exp (-(q : ℝ) - (4 * c₃ - 3) * (q : ℝ) * Real.log u)
        ≤ u ^ 3 * (Real.exp (u ^ 2 * (2 / c₁ - α * Real.log u)) * Real.exp (-2 * u ^ 2 / c₁)) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = (u ^ 3 * Real.exp (u ^ 2 * (2 / c₁ - α * Real.log u))) *
            Real.exp (-2 * u ^ 2 / c₁) := by ring
      _ ≤ max 2 (U₀ ^ 3 * Real.exp (U₀ ^ 2 * (2 / c₁))) * Real.exp (-2 * u ^ 2 / c₁) :=
          mul_le_mul_of_nonneg_right hu3_bd (Real.exp_pos _).le
  · set δ : ℝ := 1 - 2 / c₁
    have hδ_pos : 0 < δ := by
      dsimp [δ]; rw [sub_pos, div_lt_one hc₁_pos]; exact hc₁_gt2
    refine ⟨Real.exp 1 * (2 / δ ^ 2), by positivity, fun u hu ↦ ?_⟩
    intro q
    have hu_ge1 : 1 ≤ u := by linarith
    have hq_gt : u ^ 2 - 1 < (q : ℝ) := by linarith [Nat.lt_floor_add_one (u ^ 2)]
    have hsimp : -(q : ℝ) - (4 * (3 / 4 : ℝ) - 3) * (q : ℝ) * Real.log u = -(q : ℝ) := by ring
    rw [hsimp]
    have hexp_split : Real.exp (-(q : ℝ)) ≤
        Real.exp 1 * Real.exp (-δ * u ^ 2) * Real.exp (-2 * u ^ 2 / c₁) := by
      rw [← Real.exp_add, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have : 1 + -δ * u ^ 2 + -2 * u ^ 2 / c₁ = 1 - u ^ 2 := by dsimp [δ]; ring
      linarith
    have hsum := Real.sum_le_exp_of_nonneg (mul_nonneg hδ_pos.le (sq_nonneg u)) 3
    have hterm : (δ * u ^ 2) ^ 2 / ((2 : ℕ).factorial : ℝ) ≤
        ∑ i ∈ range 3, (δ * u ^ 2) ^ i / (i.factorial : ℝ) :=
      single_le_sum (f := fun i : ℕ ↦ (δ * u ^ 2) ^ i / (i.factorial : ℝ))
        (fun i _ ↦ div_nonneg (pow_nonneg (mul_nonneg hδ_pos.le (sq_nonneg u)) i)
          (Nat.cast_nonneg _)) (mem_range.mpr (by decide))
    norm_num [Nat.factorial] at hterm
    have hu3_exp : u ^ 3 * Real.exp (-δ * u ^ 2) ≤ 2 / δ ^ 2 := by
      rw [show -δ * u ^ 2 = -(δ * u ^ 2) by ring, Real.exp_neg, ← div_eq_mul_inv,
        div_le_iff₀ (Real.exp_pos _)]
      have h1 : δ ^ 2 * u ^ 3 ≤ δ ^ 2 * u ^ 4 := by
        have : u ^ 3 ≤ u ^ 4 := by nlinarith [pow_nonneg (by linarith : 0 ≤ u) 3]
        nlinarith [sq_nonneg δ]
      have h2 : δ ^ 2 * u ^ 4 / 2 ≤ Real.exp (δ * u ^ 2) := by
        have := hterm.trans hsum; linarith [show (δ * u ^ 2) ^ 2 / 2 = δ ^ 2 * u ^ 4 / 2 by ring]
      have h3 := mul_le_mul_of_nonneg_left h2
        (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg δ))
      have h4 : 2 / δ ^ 2 * (δ ^ 2 * u ^ 4 / 2) = u ^ 4 := by field_simp [hδ_pos.ne']
      have h5 : u ^ 3 ≤ u ^ 4 := by nlinarith [pow_nonneg (by linarith : 0 ≤ u) 3]
      linarith
    calc u ^ 3 * Real.exp (-(q : ℝ))
        ≤ u ^ 3 * (Real.exp 1 * Real.exp (-δ * u ^ 2) * Real.exp (-2 * u ^ 2 / c₁)) :=
          mul_le_mul_of_nonneg_left hexp_split (by positivity)
      _ = Real.exp 1 * (u ^ 3 * Real.exp (-δ * u ^ 2)) * Real.exp (-2 * u ^ 2 / c₁) := by ring
      _ ≤ Real.exp 1 * (2 / δ ^ 2) * Real.exp (-2 * u ^ 2 / c₁) := by gcongr

/-- Parametric measure bound on $\mathcal{S}_{k, T}(0)$ under the sharp hypotheses $c_1 > 1$,
$c_2 \ge 0$, and $c_3 > 3 / 4$ or $(c_3 = 3 / 4 \land c_1 > 2)$: there exists $M > 0$ depending
only on $(c_1, c_3)$ such that for all $k \ge 1$ and $T \ge \exp(\exp((10000 k)^2))$,
$\mathrm{meas}(\mathcal{S}_{k, T}(0)) \le M T \exp(-2 (\log\log T)^2 / c_1)$. -/
theorem harper_lemma2_zero_param {c₁ c₂ c₃ : ℝ} (hc₁ : 1 < c₁) (hc₂ : 0 ≤ c₂)
    (hc₃ : 3 / 4 < c₃ ∨ (c₃ = 3 / 4 ∧ 2 < c₁)) :
    ∃ M : ℝ, 0 < M ∧ ∀ k : ℝ, 1 ≤ k →
      ∀ T : ℝ, Real.exp (Real.exp ((10000 * k) ^ 2)) ≤ T →
        (MeasureTheory.volume (harperSetS c₁ c₂ c₃ k T 0)).toReal ≤
          M * T * Real.exp (-2 * (Real.log (Real.log T)) ^ 2 / c₁) := by
  have hc₁_pos : 0 < c₁ := zero_lt_one.trans hc₁
  have hlogc1_pos : 0 < Real.log c₁ := Real.log_pos hc₁
  set A : ℝ := 2 + 2 / Real.log c₁
  have hA_pos : 0 < A := by positivity
  obtain ⟨K, hK_pos, hK_bd⟩ := harper_lemma2_zero_kernel_le hc₁ hc₃
  refine ⟨(1 + 2 * Real.pi) * Real.exp 1 * A * K, by positivity, fun k hk T hT_ge ↦ ?_⟩
  obtain ⟨hT_gt_e, _, hu_10_8, _, hbeta1_logT, hT_pow_ge2⟩ :=
    harper_scale_setup_param hc₁ hk hT_ge
  have hT_gt1 : 1 < T :=
    (by linarith [Real.add_one_lt_exp one_ne_zero] : (1 : ℝ) < Real.exp 1).trans hT_gt_e
  have hT_pos : 0 < T := zero_lt_one.trans hT_gt1
  have hlogT_pos : 0 < Real.log T := Real.log_pos hT_gt1
  set I : ℕ := harperIndex c₁ c₂ k T; have hI1 : 1 ≤ I := one_le_harperIndex c₁ c₂ k T
  set u : ℝ := Real.log (Real.log T); have hu_pos : 0 < u := by linarith
  set β₁ : ℝ := harperBeta c₁ T 1
  have hβ₁_eq : β₁ = 1 / u ^ 2 := by dsimp [β₁, u]; rw [harperBeta_succ, pow_zero]
  have hβ₁_pos : 0 < β₁ := harperBeta_pos hc₁_pos hT_gt_e le_rfl
  set V : ℝ := β₁ ^ (-c₃)
  have hV_eq : V = u ^ (2 * c₃) := by
    dsimp [V]; rw [hβ₁_eq, one_div, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
      neg_neg, ← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le]; norm_cast
  have hV_pos : 0 < V := hV_eq ▸ Real.rpow_pos_of_pos hu_pos _
  set q : ℕ := Nat.floor (u ^ 2)
  have hq1 : 1 ≤ q := Nat.le_floor (by rw [Nat.cast_one]; nlinarith [hu_10_8])
  have hq_le : (q : ℝ) ≤ u ^ 2 := Nat.floor_le (by positivity)
  have hB1_eq : harperBlockPrimes c₁ T 1 = Nat.primesBelow (⌊T ^ β₁⌋₊ + 1) := by
    have heq := biUnion_harperBlockPrimes_eq_primesBelow hc₁ hT_gt_e 1
    dsimp [β₁]; simpa [show Icc 1 1 = {1} by decide] using heq
  let E : ℕ → Set ℝ := fun l ↦ {t ∈ Set.Icc T (2 * T) | V ≤ ‖∑ p ∈ Nat.primesBelow (⌊T ^ β₁⌋₊ + 1),
        ((harperWeight (T ^ harperBeta c₁ T l) p : ℝ) : ℂ) /
          (p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖}
  have hsub : harperSetS c₁ c₂ c₃ k T 0 ⊆ ⋃ l ∈ Icc 1 I, E l := fun t ht ↦ by
    obtain ⟨ht_icc, _, l, hl, hl_gt⟩ := mem_harperSetS_iff.mp ht
    have hG_eq : harperG c₁ T 1 l t = ∑ p ∈ Nat.primesBelow (⌊T ^ β₁⌋₊ + 1),
          ((harperWeight (T ^ harperBeta c₁ T l) p : ℝ) : ℂ) /
            (p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) := by
      rw [harperG_eq_sum_harperWeight_param c₁ hT_gt1 t, hB1_eq]
      refine sum_congr rfl fun p hp' ↦ ?_
      have hp_prime := (Nat.mem_primesBelow.mp hp').2
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
      have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
      have hcpow_half : (p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) =
          (Real.sqrt (p : ℝ) : ℂ) * (p : ℂ) ^ ((t : ℂ) * Complex.I) := by
        rw [Complex.cpow_add _ _ hp_ne, ← Complex.ofReal_natCast,
          show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_cpow hp_pos.le, Real.sqrt_eq_rpow]
      rw [hcpow_half]; push_cast
      field_simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp_pos).ne',
        Complex.cpow_ne_zero_iff.mpr (Or.inl hp_ne)]
    refine Set.mem_iUnion₂.mpr ⟨l, hl, ht_icc, ?_⟩
    rw [← hG_eq]; exact hl_gt.le.trans (Complex.abs_re_le_norm _)
  have hE_bound : ∀ l ∈ Icc 1 I, (volume (E l)).toReal ≤
        T * (1 + 2 * Real.pi) * Real.exp 1 * (q : ℝ) *
          Real.exp (-(q : ℝ) - (4 * c₃ - 3) * (q : ℝ) * Real.log u) := fun l hl ↦ by
    have hl1 : 1 ≤ l := (mem_Icc.mp hl).1; have hTβ₁_ge2 : 2 ≤ T ^ β₁ := hT_pow_ge2 1 le_rfl
    have hTβ₁_q_le : (T ^ β₁) ^ q ≤ T := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le]; conv_rhs => rw [← Real.rpow_one T]
      refine Real.rpow_le_rpow_of_exponent_le hT_gt1.le ?_; rw [hβ₁_eq, one_div]
      exact (mul_le_mul_of_nonneg_left hq_le (by positivity)).trans_eq
        (inv_mul_cancel₀ (by positivity))
    have hmarkov := volume_norm_sum_prime_div_sqrt_ge_le hT_pos hTβ₁_ge2 hTβ₁_q_le hV_pos
      (fun p ↦ (harperWeight (T ^ harperBeta c₁ T l) p : ℂ))
    have hTl_gt1 : 1 < T ^ harperBeta c₁ T l := by linarith [hT_pow_ge2 l hl1]
    have hw_sq_le : ∑ p ∈ Nat.primesBelow (⌊T ^ β₁⌋₊ + 1),
          ‖(harperWeight (T ^ harperBeta c₁ T l) p : ℂ)‖ ^ 2 / (p : ℝ) ≤ u := by
      have hterm : ∀ p ∈ Nat.primesBelow (⌊T ^ β₁⌋₊ + 1),
          ‖(harperWeight (T ^ harperBeta c₁ T l) p : ℂ)‖ ^ 2 / (p : ℝ) ≤
            (1 : ℝ) / (p : ℝ) := fun p hp' ↦ by
        have hp_mem := Nat.mem_primesBelow.mp hp'
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_mem.2.pos
        have hp_le_l : (p : ℝ) ≤ T ^ harperBeta c₁ T l :=
          ((Nat.le_floor_iff (Real.rpow_nonneg hT_pos.le _)).mp (Nat.lt_succ_iff.mp hp_mem.1)).trans
            (Real.rpow_le_rpow_of_exponent_le hT_gt1.le
              ((harperBeta_strictMono hc₁ hT_gt_e).monotone hl1))
        have hw_nn := harperWeight_nonneg hTl_gt1 hp_mem.2.one_lt.le hp_le_l
        have hw_le1 := harperWeight_le_one hTl_gt1 hp_mem.2.one_lt.le hp_le_l
        rw [Complex.norm_real, Real.norm_of_nonneg hw_nn]
        exact div_le_div_of_nonneg_right (by nlinarith) hp_pos.le
      have hlogTβ₁ : Real.log (T ^ β₁) = β₁ * Real.log T := Real.log_rpow hT_pos _
      have h15_le : 15 / Real.log (T ^ β₁) ≤ 1 / 3 := by
        rw [hlogTβ₁, div_le_div_iff₀ (mul_pos hβ₁_pos hlogT_pos) (by norm_num)]; linarith
      have hlog_u : 1 ≤ Real.log u := by
        have he_le : Real.exp 1 ≤ u := (Real.exp_one_lt_d9.le.trans (by norm_num)).trans hu_10_8
        linarith [Real.log_le_log (Real.exp_pos 1) he_le, Real.log_exp 1]
      have hloglog : Real.log (Real.log (T ^ β₁)) = u - 2 * Real.log u := by
        rw [hlogTβ₁, hβ₁_eq, one_div, Real.log_mul (by positivity) hlogT_pos.ne',
          Real.log_inv, Real.log_pow]
        change -((2 : ℝ) * Real.log u) + u = u - 2 * Real.log u; ring
      calc ∑ p ∈ Nat.primesBelow (⌊T ^ β₁⌋₊ + 1), _
          ≤ ∑ p ∈ Nat.primesBelow (⌊T ^ β₁⌋₊ + 1), (1 : ℝ) / (p : ℝ) := sum_le_sum hterm
        _ ≤ Real.log (Real.log (T ^ β₁)) + EulerProduct.meisselMertensConstant +
              15 / Real.log (T ^ β₁) := sum_inv_primes_le hTβ₁_ge2
        _ ≤ u := by linarith [meisselMertensConstant_lt_two_thirds, h15_le, hlog_u, hloglog]
    have hfac_stirling := factorial_le_exp_mul_self_mul_div_exp_pow q hq1
    have hpow_ratio : ((q : ℝ) / Real.exp 1) ^ q * u ^ q / V ^ (2 * q) ≤
        Real.exp (-(q : ℝ) - (4 * c₃ - 3) * (q : ℝ) * Real.log u) := by
      have hq_u : ((q : ℝ) / Real.exp 1) ^ q * u ^ q ≤ (u ^ 3) ^ q * Real.exp (-(q : ℝ)) := by
        have he_pow : Real.exp (-(q : ℝ)) = (Real.exp 1)⁻¹ ^ q := by
          rw [inv_pow, ← Real.exp_nat_mul, mul_one, Real.exp_neg]
        rw [he_pow, div_pow, div_eq_mul_inv]
        have h1 : (q : ℝ) ^ q * u ^ q ≤ (u ^ 3) ^ q := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by nlinarith) q
        calc (q : ℝ) ^ q * ((Real.exp 1) ^ q)⁻¹ * u ^ q
            = ((q : ℝ) ^ q * u ^ q) * ((Real.exp 1) ^ q)⁻¹ := by ring
          _ ≤ (u ^ 3) ^ q * ((Real.exp 1) ^ q)⁻¹ := by gcongr
          _ = (u ^ 3) ^ q * (Real.exp 1)⁻¹ ^ q := by rw [inv_pow]
      have hV2q : V ^ (2 * q) = Real.exp ((4 * c₃) * (q : ℝ) * Real.log u) := by
        rw [hV_eq, ← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le, Real.rpow_def_of_pos hu_pos]
        congr 1; push_cast; ring
      have hu3q : (u ^ 3) ^ q = Real.exp (3 * (q : ℝ) * Real.log u) := by
        rw [← pow_mul, ← Real.rpow_natCast, Real.rpow_def_of_pos hu_pos]; congr 1; push_cast; ring
      refine (div_le_div_of_nonneg_right hq_u (by positivity)).trans_eq ?_
      rw [hV2q, hu3q, ← Real.exp_add, ← Real.exp_sub]; congr 1; ring
    have hsum_nn : 0 ≤ ∑ p ∈ Nat.primesBelow (⌊T ^ β₁⌋₊ + 1),
        ‖(harperWeight (T ^ harperBeta c₁ T l) p : ℂ)‖ ^ 2 / (p : ℝ) :=
      sum_nonneg fun _ _ ↦ by positivity
    calc (volume (E l)).toReal ≤ T * (1 + 2 * Real.pi) * (q.factorial : ℝ) *
            (∑ p ∈ Nat.primesBelow (⌊T ^ β₁⌋₊ + 1), _) ^ q / V ^ (2 * q) := hmarkov
      _ ≤ T * (1 + 2 * Real.pi) * (q.factorial : ℝ) * u ^ q / V ^ (2 * q) := by gcongr
      _ ≤ T * (1 + 2 * Real.pi) *
            (Real.exp 1 * (q : ℝ) * ((q : ℝ) / Real.exp 1) ^ q) * u ^ q / V ^ (2 * q) := by gcongr
      _ = T * (1 + 2 * Real.pi) * Real.exp 1 * (q : ℝ) *
            (((q : ℝ) / Real.exp 1) ^ q * u ^ q / V ^ (2 * q)) := by ring
      _ ≤ T * (1 + 2 * Real.pi) * Real.exp 1 * (q : ℝ) *
            Real.exp (-(q : ℝ) - (4 * c₃ - 3) * (q : ℝ) * Real.log u) := by gcongr
  have hI_le : (I : ℝ) ≤ A * u := by
    by_cases hI_eq : I = 1
    · rw [hI_eq, Nat.cast_one]; dsimp [A]
      nlinarith [div_pos (by norm_num : (0 : ℝ) < 2) hlogc1_pos]
    · have hI2 : 2 ≤ I := by omega
      have hβI1_le1 : harperBeta c₁ T (I - 1) ≤ 1 :=
        (harperBeta_harperIndex_sub_one_le c₁ c₂ k T hc₁ hT_gt_e).trans
          (Real.exp_le_one_iff.mpr (by nlinarith))
      have hpow_le : c₁ ^ (I - 2) ≤ u ^ 2 := by
        have hmul := harperBeta_eq_pow_mul c₁ T (by omega : 1 ≤ 1) (by omega : 1 ≤ I - 1)
        rw [show I - 1 - 1 = I - 2 by omega] at hmul
        have hle : c₁ ^ (I - 2) * β₁ ≤ 1 := hmul.symm.trans_le hβI1_le1
        rw [hβ₁_eq, one_div] at hle
        exact ((mul_le_mul_of_nonneg_right hle (sq_nonneg u)).trans_eq (one_mul _)).trans_eq'
          (by rw [mul_assoc, inv_mul_cancel₀ (by positivity), mul_one])
      have hlog := Real.log_le_log (pow_pos hc₁_pos _) hpow_le
      rw [Real.log_pow, Real.log_pow] at hlog
      have hlog_le_u : Real.log u ≤ u := (Real.log_le_sub_one_of_pos hu_pos).trans (by linarith)
      have hsub_le : ((I - 2 : ℕ) : ℝ) ≤ (2 / Real.log c₁) * u := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hlogc1_pos]; push_cast at hlog; nlinarith
      have hcast : (I : ℝ) = ((I - 2 : ℕ) : ℝ) + 2 := by
        have : I - 2 + 2 = I := by omega
        exact_mod_cast this.symm
      dsimp [A]; nlinarith
  have hfin_union : (volume (harperSetS c₁ c₂ c₃ k T 0)).toReal ≤
      (I : ℝ) * (T * (1 + 2 * Real.pi) * Real.exp 1 * (q : ℝ) *
        Real.exp (-(q : ℝ) - (4 * c₃ - 3) * (q : ℝ) * Real.log u)) := by
    have hmeas_le : volume (harperSetS c₁ c₂ c₃ k T 0) ≤ ∑ l ∈ Icc 1 I, volume (E l) :=
      (measure_mono hsub).trans (measure_biUnion_finset_le (Icc 1 I) E)
    have hne_top : ∀ l ∈ Icc 1 I, volume (E l) ≠ ⊤ := fun l _ ↦
      ((measure_mono (fun _ ht ↦ ht.1 : E l ⊆ Set.Icc T (2 * T))).trans_lt
        isCompact_Icc.measure_lt_top).ne
    have htoReal := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hne_top) hmeas_le
    rw [ENNReal.toReal_sum hne_top] at htoReal
    calc (volume (harperSetS c₁ c₂ c₃ k T 0)).toReal
        ≤ ∑ l ∈ Icc 1 I, (volume (E l)).toReal := htoReal
      _ ≤ ∑ _l ∈ Icc 1 I, (T * (1 + 2 * Real.pi) * Real.exp 1 * (q : ℝ) *
            Real.exp (-(q : ℝ) - (4 * c₃ - 3) * (q : ℝ) * Real.log u)) := sum_le_sum hE_bound
      _ = _ := by rw [sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
  have hK_u := hK_bd u hu_10_8
  calc (volume (harperSetS c₁ c₂ c₃ k T 0)).toReal
      ≤ T * (1 + 2 * Real.pi) * Real.exp 1 * ((I : ℝ) * (q : ℝ) *
          Real.exp (-(q : ℝ) - (4 * c₃ - 3) * (q : ℝ) * Real.log u)) := by
        linarith only [hfin_union]
    _ ≤ T * (1 + 2 * Real.pi) * Real.exp 1 * ((A * u) * u ^ 2 *
          Real.exp (-(q : ℝ) - (4 * c₃ - 3) * (q : ℝ) * Real.log u)) := by gcongr
    _ = (1 + 2 * Real.pi) * Real.exp 1 * A * T *
          (u ^ 3 * Real.exp (-(q : ℝ) - (4 * c₃ - 3) * (q : ℝ) * Real.log u)) := by ring
    _ ≤ (1 + 2 * Real.pi) * Real.exp 1 * A * T * (K * Real.exp (-2 * u ^ 2 / c₁)) := by gcongr
    _ = ((1 + 2 * Real.pi) * Real.exp 1 * A * K) * T * Real.exp (-2 * u ^ 2 / c₁) := by ring

/-- Measure bound on $\mathcal{S}_{k, T}(0)$ for $(c_1, c_2, c_3) = (5 / 2, 93 / 5, 3 / 4)$. -/
theorem harper_lemma2_zero : ∃ M : ℝ, 0 < M ∧ ∀ k : ℝ, 1 ≤ k →
      ∀ T : ℝ, Real.exp (Real.exp ((10000 * k) ^ 2)) ≤ T →
        (MeasureTheory.volume (harperSetS taoC1 taoC2 taoC3 k T 0)).toReal ≤
          M * T * Real.exp (-2 * (Real.log (Real.log T)) ^ 2 / taoC1) :=
  harper_lemma2_zero_param one_lt_taoC1 (by rw [taoC2_def]; norm_num)
    (Or.inr ⟨taoC3_def, by rw [taoC1_def]; norm_num⟩)

private lemma harper_lemma2_setIntegral_le {c₁ c₂ c₃ C_trunc : ℝ}
    (hc₁ : 1 < c₁) (hC_trunc_pos : 0 < C_trunc) {k T : ℝ}
    (hT_gt_e : Real.exp 1 < T) {j : ℕ} (hj1 : 1 ≤ j) (hjI : j < harperIndex c₁ c₂ k T)
    (htrunc : ∀ t : ℝ, (∀ i ∈ Icc 1 j, |(harperG c₁ T i j t).re| ≤ (harperBeta c₁ T i) ^ (-c₃)) →
      Real.exp (2 * k * ∑ i ∈ Icc 1 j, (harperG c₁ T i j t).re) ≤
        C_trunc * ∏ i ∈ range (harperTruncCutoff c₁ c₃ k T j), ‖truncExp
          (Nat.ceil (4 * k * (harperBeta c₁ T (i + 1)) ^ (-c₃)))
          (cosPrimeSum (harperBlockPrimes c₁ T (i + 1))
            (fun p ↦ if 1 ≤ p ∧ (p : ℝ) ≤ T ^ harperBeta c₁ T j then
              k * harperWeight (T ^ harperBeta c₁ T j) p / Real.sqrt (p : ℝ) else 0) t : ℂ)‖ ^ 2)
    (q : ℕ) :
    ∫ t in harperSetS c₁ c₂ c₃ k T j,
      Real.exp (2 * k * (∑ p ∈ Nat.primesBelow (⌊T ^ harperBeta c₁ T j⌋₊ + 1),
        (1 : ℂ) / (p : ℂ) ^ (((1 / 2 + 1 / (harperBeta c₁ T j *
          Real.log T) : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
          ((Real.log (T ^ harperBeta c₁ T j / (p : ℝ)) /
            Real.log (T ^ harperBeta c₁ T j) : ℝ) : ℂ)).re) ≤
    C_trunc * ∑ l ∈ Icc (j + 1) (harperIndex c₁ c₂ k T),
      (1 / ((harperBeta c₁ T (j + 1)) ^ (-c₃)) ^ (2 * q)) *
      ∫ t in T..(2 * T), (∏ i ∈ range (harperTruncCutoff c₁ c₃ k T j),
        ‖truncExp (Nat.ceil (4 * k * (harperBeta c₁ T (i + 1)) ^ (-c₃)))
          (cosPrimeSum (harperBlockPrimes c₁ T (i + 1))
            (fun p ↦ if 1 ≤ p ∧ (p : ℝ) ≤ T ^ harperBeta c₁ T j then
              k * harperWeight (T ^ harperBeta c₁ T j) p / Real.sqrt (p : ℝ) else 0) t : ℂ)‖ ^ 2) *
        ‖∑ p ∈ harperBlockPrimes c₁ T (j + 1),
          ((harperWeight (T ^ harperBeta c₁ T l) p / Real.sqrt (p : ℝ) : ℝ) : ℂ) /
            (p : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ (2 * q) := by
  have hc₁_pos : 0 < c₁ := zero_lt_one.trans hc₁
  have hT_gt1 : 1 < T :=
    (by linarith [Real.add_one_lt_exp one_ne_zero] : (1 : ℝ) < Real.exp 1).trans hT_gt_e
  have hβnext_pos : 0 < harperBeta c₁ T (j + 1) := harperBeta_pos hc₁_pos hT_gt_e (by omega)
  have hV_pos : 0 < (harperBeta c₁ T (j + 1)) ^ (-c₃) := Real.rpow_pos_of_pos hβnext_pos _
  have hBnext_prime : ∀ p ∈ harperBlockPrimes c₁ T (j + 1), p.Prime :=
    fun _ hp'' ↦ prime_of_mem_harperBlockPrimes hp''
  set n' : ℕ := harperTruncCutoff c₁ c₃ k T j
  let a : ℕ → ℝ := fun p ↦ if 1 ≤ p ∧ (p : ℝ) ≤ T ^ harperBeta c₁ T j then
      k * harperWeight (T ^ harperBeta c₁ T j) p / Real.sqrt (p : ℝ) else 0
  let rhs : ℝ → ℝ := fun t ↦ C_trunc * ∑ l ∈ Icc (j + 1) (harperIndex c₁ c₂ k T),
      (1 / ((harperBeta c₁ T (j + 1)) ^ (-c₃)) ^ (2 * q)) *
      ((∏ i ∈ range n', ‖truncExp (Nat.ceil (4 * k * (harperBeta c₁ T (i + 1)) ^ (-c₃)))
        (cosPrimeSum (harperBlockPrimes c₁ T (i + 1)) a t : ℂ)‖ ^ 2) *
        ‖∑ p ∈ harperBlockPrimes c₁ T (j + 1),
          ((harperWeight (T ^ harperBeta c₁ T l) p / Real.sqrt (p : ℝ) : ℝ) : ℂ) /
            (p : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ (2 * q))
  have h_pt_le : ∀ t ∈ harperSetS c₁ c₂ c₃ k T j,
      Real.exp (2 * k * (∑ p ∈ Nat.primesBelow (⌊T ^ harperBeta c₁ T j⌋₊ + 1),
        (1 : ℂ) / (p : ℂ) ^ (((1 / 2 + 1 / (harperBeta c₁ T j * Real.log T) : ℝ) : ℂ) +
          (t : ℂ) * Complex.I) * ((Real.log (T ^ harperBeta c₁ T j / (p : ℝ)) /
            Real.log (T ^ harperBeta c₁ T j) : ℝ) : ℂ)).re) ≤ rhs t := fun t ht ↦ by
    obtain ⟨_, ht_good, l₀, hl₀_mem, hl₀_gt⟩ := mem_harperSetS_iff.mp ht
    have hprod_le := htrunc t fun i hi ↦ ht_good i hi j (mem_Icc.mpr ⟨(mem_Icc.mp hi).2, hjI.le⟩)
    rw [← sum_harperG_eq_primeSum hc₁ hT_gt_e j j t, Complex.re_sum]
    have hG_eq : harperG c₁ T (j + 1) l₀ t = ∑ p ∈ harperBlockPrimes c₁ T (j + 1),
          ((harperWeight (T ^ harperBeta c₁ T l₀) p / Real.sqrt (p : ℝ) : ℝ) : ℂ) /
            (p : ℂ) ^ ((t : ℂ) * Complex.I) := harperG_eq_sum_harperWeight_param c₁ hT_gt1 t
    have h1_le_term : 1 ≤ (1 / ((harperBeta c₁ T (j + 1)) ^ (-c₃)) ^ (2 * q)) *
        ‖∑ p ∈ harperBlockPrimes c₁ T (j + 1),
          ((harperWeight (T ^ harperBeta c₁ T l₀) p / Real.sqrt (p : ℝ) : ℝ) : ℂ) /
            (p : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ (2 * q) := by
      rw [← hG_eq]; have hdiv := one_le_pow₀ (n := 2 * q)
        ((one_le_div hV_pos).mpr (hl₀_gt.le.trans (Complex.abs_re_le_norm _)))
      rw [div_pow, div_eq_inv_mul] at hdiv; simpa only [one_div] using hdiv
    have h1_le_sum := h1_le_term.trans (single_le_sum (f := fun l ↦
      (1 / ((harperBeta c₁ T (j + 1)) ^ (-c₃)) ^ (2 * q)) *
        ‖∑ p ∈ harperBlockPrimes c₁ T (j + 1),
          ((harperWeight (T ^ harperBeta c₁ T l) p / Real.sqrt (p : ℝ) : ℝ) : ℂ) /
            (p : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ (2 * q))
      (fun l _ ↦ mul_nonneg (div_nonneg zero_le_one (pow_nonneg hV_pos.le (2 * q)))
        (pow_nonneg (norm_nonneg _) (2 * q))) hl₀_mem)
    have hprod_nn : 0 ≤ ∏ i ∈ range n',
        ‖truncExp (Nat.ceil (4 * k * (harperBeta c₁ T (i + 1)) ^ (-c₃)))
          (cosPrimeSum (harperBlockPrimes c₁ T (i + 1)) a t : ℂ)‖ ^ 2 :=
      prod_nonneg fun _ _ ↦ sq_nonneg _
    have hmul := mul_le_mul_of_nonneg_left h1_le_sum (mul_nonneg hC_trunc_pos.le hprod_nn)
    rw [mul_one] at hmul; refine hprod_le.trans (hmul.trans_eq ?_)
    dsimp [rhs]; rw [mul_sum, mul_sum]; refine sum_congr rfl fun l _ ↦ by ring
  have hcont_l : ∀ l : ℕ, Continuous (fun t : ℝ ↦
      (1 / ((harperBeta c₁ T (j + 1)) ^ (-c₃)) ^ (2 * q)) *
      ((∏ i ∈ range n', ‖truncExp (Nat.ceil (4 * k * (harperBeta c₁ T (i + 1)) ^ (-c₃)))
        (cosPrimeSum (harperBlockPrimes c₁ T (i + 1)) a t : ℂ)‖ ^ 2) *
        ‖∑ p ∈ harperBlockPrimes c₁ T (j + 1),
          ((harperWeight (T ^ harperBeta c₁ T l) p / Real.sqrt (p : ℝ) : ℝ) : ℂ) /
            (p : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ (2 * q))) := fun l ↦
    continuous_const.mul ((continuous_finsetProd _ fun i _ ↦
      continuous_truncExp_cosPrimeSum (harperBlockPrimes c₁ T (i + 1))
        (Nat.ceil (4 * k * (harperBeta c₁ T (i + 1)) ^ (-c₃))) a).mul
      (((continuous_primePowSum (harperBlockPrimes c₁ T (j + 1)) hBnext_prime _).norm).pow (2 * q)))
  have hint_rhs_Icc : IntegrableOn rhs (Set.Icc T (2 * T)) := (continuous_const.mul
      (continuous_finsetSum _ fun l _ ↦ hcont_l l)).continuousOn.integrableOn_Icc
  have hmono1 := setIntegral_mono_on
    ((harper_integrand_integrableOn_param c₁ j).mono_set (harperSetS_subset_Icc c₁ c₂ c₃ k T j))
    (hint_rhs_Icc.mono_set (harperSetS_subset_Icc c₁ c₂ c₃ k T j))
    (measurableSet_harperSetS c₁ c₂ c₃ k T j) h_pt_le
  have hmono2 := setIntegral_mono_set hint_rhs_Icc (Filter.Eventually.of_forall fun t ↦ by
      dsimp [rhs]; exact mul_nonneg hC_trunc_pos.le (sum_nonneg fun _ _ ↦ by positivity))
    (Filter.Eventually.of_forall (harperSetS_subset_Icc c₁ c₂ c₃ k T j))
  have hint_eq : ∫ t in Set.Icc T (2 * T), rhs t =
      C_trunc * ∑ l ∈ Icc (j + 1) (harperIndex c₁ c₂ k T),
        (1 / ((harperBeta c₁ T (j + 1)) ^ (-c₃)) ^ (2 * q)) *
        ∫ t in T..(2 * T), (∏ i ∈ range n',
          ‖truncExp (Nat.ceil (4 * k * (harperBeta c₁ T (i + 1)) ^ (-c₃)))
            (cosPrimeSum (harperBlockPrimes c₁ T (i + 1)) a t : ℂ)‖ ^ 2) *
          ‖∑ p ∈ harperBlockPrimes c₁ T (j + 1),
            ((harperWeight (T ^ harperBeta c₁ T l) p / Real.sqrt (p : ℝ) : ℝ) : ℂ) /
              (p : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ (2 * q) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : T ≤ 2 * T)]
    change ∫ t in T..(2 * T), C_trunc * ∑ l ∈ Icc (j + 1) (harperIndex c₁ c₂ k T), _ = _
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum fun l _ ↦ (hcont_l l).intervalIntegrable T (2 * T)]
    exact congrArg _ (sum_congr rfl fun l _ ↦ intervalIntegral.integral_const_mul _ _)
  exact (hmono1.trans hmono2).trans_eq hint_eq

/-- Parametric exponential moment bound on $\mathcal{S}_{k, T}(j)$ ($1 \le j \le \mathcal{I} - 1$)
under `IsHarperLemma2Params`: there exists $C_2 > 0$ depending only on $(c_1, c_2, c_3)$ such that
for all $k \ge 1$, $T \ge \exp(\exp((10000 k)^2))$, and $1 \le j < \mathcal{I}$, the integral over
$\mathcal{S}_{k, T}(j)$ of $\exp(2 k \mathrm{Re} \sum_{p \le T^{\beta_j}} \dots)$ is at most
$C_2 \exp(-\beta_{j+1}^{-1} \log(1 / \beta_{j+1}) / c_4) T (\log T)^{k^2}$. -/
theorem harper_lemma2_param {c₁ c₂ c₃ : ℝ} (hp : IsHarperLemma2Params c₁ c₂ c₃) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ k : ℝ, 1 ≤ k →
      ∀ T : ℝ, Real.exp (Real.exp ((10000 * k) ^ 2)) ≤ T →
        ∀ j ∈ Ico 1 (harperIndex c₁ c₂ k T), ∫ t in harperSetS c₁ c₂ c₃ k T j,
            Real.exp (2 * k * (∑ p ∈ Nat.primesBelow (⌊T ^ harperBeta c₁ T j⌋₊ + 1),
              (1 : ℂ) / (p : ℂ) ^ (((1 / 2 + 1 / (harperBeta c₁ T j *
                Real.log T) : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
                ((Real.log (T ^ harperBeta c₁ T j / (p : ℝ)) /
                  Real.log (T ^ harperBeta c₁ T j) : ℝ) : ℂ)).re) ≤
            C₂ * Real.exp (-(harperBeta c₁ T (j + 1))⁻¹ *
              Real.log (1 / harperBeta c₁ T (j + 1)) / harperC4 c₁ c₃) *
              T * (Real.log T) ^ (k ^ 2) := by
  have hp' := hp
  obtain ⟨hc₁_gt1, hc₂_pos, hc₃_lo, hc₃_hi, _, θ, hθ_pos, hθ_lt, hgap, hdeg_all⟩ := hp'
  have hc₁_pos : 0 < c₁ := zero_lt_one.trans hc₁_gt1
  have hlogc1_pos : 0 < Real.log c₁ := Real.log_pos hc₁_gt1
  obtain ⟨C_trunc, hC_trunc_pos, htrunc⟩ :=
    harper_prod_truncExp_bound_param hc₁_gt1 (by linarith : 0 < c₃)
  obtain ⟨C_tail, hC_tail_pos, htail_bd⟩ :=
    harper_tail_bound_param hc₁_gt1 hc₃_lo hc₃_hi hθ_pos hθ_lt hgap
  set δ : ℝ := (1 - θ) / 2 - 1 / 100
  have hδ_pos : 0 < δ := by
    have h1 := hdeg_all 1 le_rfl
    have ha_gt1 : 1 < harperParamA c₁ c₃ := by
      rw [harperParamA_def]; exact Real.one_lt_rpow hc₁_gt1 (by linarith)
    have ht1 : 0 < 1 * harperParamA c₁ c₃ / (harperParamA c₁ c₃ - 1) *
        Real.exp (-c₂ * 1 * (1 - c₃)) :=
      mul_pos (div_pos (by linarith) (by linarith)) (Real.exp_pos _)
    have ht2 : 0 < (c₁ / (c₁ - 1)) * Real.exp (-c₂ * 1) :=
      mul_pos (div_pos hc₁_pos (by linarith)) (Real.exp_pos _)
    linarith
  refine ⟨C_trunc * (1 + 16 * Real.pi) * (c₁ / Real.log c₁) * C_tail, by positivity,
    fun k hk T hT_ge j hj ↦ ?_⟩
  obtain ⟨hT_gt_e, _, _, hlogT_exp8, hbeta1_logT, hT_pow_ge2⟩ :=
    harper_scale_setup_param hc₁_gt1 hk hT_ge
  have hT_gt1 : 1 < T :=
    (by linarith [Real.add_one_lt_exp one_ne_zero] : (1 : ℝ) < Real.exp 1).trans hT_gt_e
  have hT_pos : 0 < T := zero_lt_one.trans hT_gt1
  have hlogT_pos : 0 < Real.log T := Real.log_pos hT_gt1
  set I : ℕ := harperIndex c₁ c₂ k T
  obtain ⟨hj1, hjI⟩ := mem_Ico.mp hj
  have hβ_mono := (harperBeta_strictMono hc₁_gt1 hT_gt_e).monotone
  have hβI_le : harperBeta c₁ T I ≤ Real.exp (-1) := harperBeta_harperIndex_le_exp_neg_one hc₁_gt1
    hc₂_pos (mul_exp_neg_le_exp_neg_one_of_lemma2 hp) hk hT_ge
  set βj : ℝ := harperBeta c₁ T j; set βnext : ℝ := harperBeta c₁ T (j + 1)
  have hβj_pos : 0 < βj := harperBeta_pos hc₁_pos hT_gt_e hj1
  have hβnext_pos : 0 < βnext := harperBeta_pos hc₁_pos hT_gt_e (by omega)
  have hβnext_le : βnext ≤ Real.exp (-1) := (hβ_mono (by omega : j + 1 ≤ I)).trans hβI_le
  have hβj_le : βj ≤ Real.exp (-1) := (hβ_mono hjI.le).trans hβI_le
  have hβj_le1 : βj ≤ 1 := hβj_le.trans (Real.exp_le_one_iff.mpr (by norm_num))
  set V : ℝ := βnext ^ (-c₃); have hV_pos : 0 < V := Real.rpow_pos_of_pos hβnext_pos _
  set q : ℕ := Nat.floor (θ / βnext)
  have hq_le : (q : ℝ) ≤ θ / βnext := Nat.floor_le (by positivity)
  set n' : ℕ := harperTruncCutoff c₁ c₃ k T j
  have hn'_le : n' ≤ j := harperTruncCutoff_le c₁ c₃ k T j
  let r : ℕ → ℕ := fun i ↦ Nat.ceil (4 * k * (harperBeta c₁ T i) ^ (-c₃))
  let a : ℕ → ℝ := fun p ↦ if 1 ≤ p ∧ (p : ℝ) ≤ T ^ βj then
      k * harperWeight (T ^ βj) p / Real.sqrt (p : ℝ) else 0
  have ha_nn : ∀ p : ℕ, 0 ≤ a p := fun p ↦ by
    dsimp [a]; split_ifs with hp'
    · have hw := harperWeight_nonneg (by linarith [hT_pow_ge2 j hj1]) hp'.1 hp'.2; positivity
    · exact le_rfl
  let Bnext : Finset ℕ := harperBlockPrimes c₁ T (j + 1)
  have hBnext_prime : ∀ p ∈ Bnext, p.Prime := fun _ hp' ↦ prime_of_mem_harperBlockPrimes hp'
  let c : ℕ → ℕ → ℂ := fun l p ↦
    ((harperWeight (T ^ harperBeta c₁ T l) p / Real.sqrt (p : ℝ) : ℝ) : ℂ)
  have hset_le := harper_lemma2_setIntegral_le (c₂ := c₂) (c₃ := c₃) hc₁_gt1 hC_trunc_pos hT_gt_e
    hj1 hjI (fun t ht ↦ htrunc hk (by linarith) le_rfl hT_gt_e hβj_le1 ht) q
  set M : ℕ := Nat.ceil (T ^ δ); set Mnext : ℕ := Nat.ceil (T ^ θ)
  have hM_pos : 0 < M := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hT_pos _)
  have hMnext_pos : 0 < Mnext := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hT_pos _)
  have hMnext_le : Bnext.sup id ^ q ≤ Mnext := by
    refine Nat.cast_le (α := ℝ).mp ?_
    have hsup_le : ((Bnext.sup id : ℕ) : ℝ) ≤ T ^ βnext := by
      by_cases hne : Bnext.Nonempty
      · obtain ⟨p, hp_mem, hp_sup⟩ := exists_mem_eq_sup _ hne id
        exact hp_sup ▸ ((mem_harperBlockPrimes_iff hT_pos.le).mp hp_mem).2.2
      · rw [not_nonempty_iff_eq_empty.mp hne]
        simp only [sup_empty, bot_eq_zero', Nat.cast_zero]; exact Real.rpow_nonneg hT_pos.le _
    rw [Nat.cast_pow]
    calc ((Bnext.sup id : ℕ) : ℝ) ^ q ≤ (T ^ βnext) ^ q :=
          pow_le_pow_left₀ (by positivity) hsup_le q
      _ = T ^ (βnext * (q : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le]
      _ ≤ T ^ θ := Real.rpow_le_rpow_of_exponent_le hT_gt1.le
          ((mul_le_mul_of_nonneg_left hq_le hβnext_pos.le).trans_eq
            (mul_div_cancel₀ _ hβnext_pos.ne'))
      _ ≤ (Mnext : ℝ) := Nat.le_ceil _
  have hM_fac_le : T + 2 * Real.pi * ((M : ℝ) ^ 2 * (Mnext : ℝ)) ≤ (1 + 16 * Real.pi) * T := by
    have hM_le := harper_ceil_rpow_le hT_gt1 hδ_pos.le
    have hMn_le := harper_ceil_rpow_le hT_gt1 hθ_pos.le
    have hsq : (M : ℝ) ^ 2 ≤ 4 * T ^ (2 * δ) := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg M) hM_le 2
      rw [mul_pow, ← Real.rpow_natCast (T ^ δ) 2, ← Real.rpow_mul hT_pos.le,
        show δ * ((2 : ℕ) : ℝ) = 2 * δ by push_cast; ring,
        show (2 : ℝ) ^ 2 = 4 by norm_num] at h1
      exact h1
    have hT_le : T ^ (2 * δ) * T ^ θ ≤ T := by
      rw [← Real.rpow_add hT_pos]; conv_rhs => rw [← Real.rpow_one T]
      exact Real.rpow_le_rpow_of_exponent_le hT_gt1.le (by dsimp [δ]; linarith)
    have hprod_le : (M : ℝ) ^ 2 * (Mnext : ℝ) ≤ 8 * T :=
      calc (M : ℝ) ^ 2 * (Mnext : ℝ)
          ≤ (4 * T ^ (2 * δ)) * (2 * T ^ θ) :=
            mul_le_mul hsq hMn_le (Nat.cast_nonneg Mnext) (by positivity)
        _ = 8 * (T ^ (2 * δ) * T ^ θ) := by ring
        _ ≤ 8 * T := by gcongr
    nlinarith [Real.pi_pos]
  have hBnext_sum_le : ∑ p ∈ Bnext, (1 : ℝ) / (p : ℝ) ≤ Real.log c₁ + 1 / 100 := by
    have hIoc := sum_inv_primes_Ioc_le (hT_pow_ge2 j hj1)
      (Real.rpow_le_rpow_of_exponent_le hT_gt1.le (hβ_mono (by omega : j ≤ j + 1)))
    have hBnext_eq : Bnext =
        (Nat.primesBelow (⌊T ^ βnext⌋₊ + 1)).filter (fun p : ℕ ↦ T ^ βj < (p : ℝ)) := by
      dsimp [Bnext]; rw [harperBlockPrimes_def, Nat.add_sub_cancel]
    have hlog_ratio : Real.log (Real.log (T ^ βnext) / Real.log (T ^ βj)) = Real.log c₁ := by
      have hratio : βnext = c₁ * βj := harperBeta_ratio c₁ T hj1
      rw [Real.log_rpow hT_pos, Real.log_rpow hT_pos, hratio]
      congr 1; field_simp [hβj_pos.ne', hlogT_pos.ne']
    have h30_le : 30 / Real.log (T ^ βj) ≤ 1 / 100 := by
      rw [Real.log_rpow hT_pos]; have h1 : (10 ^ 7 : ℝ) ≤ βj * Real.log T :=
        hbeta1_logT.trans (mul_le_mul_of_nonneg_right (hβ_mono hj1) hlogT_pos.le)
      rw [div_le_div_iff₀ (mul_pos hβj_pos hlogT_pos) (by norm_num)]; linarith
    rw [← hBnext_eq] at hIoc; linarith [hIoc, hlog_ratio, h30_le]
  have hmom_l : ∀ l ∈ Icc (j + 1) I, ∫ t in T..(2 * T),
        (∏ i ∈ range n', ‖truncExp (r (i + 1))
          (cosPrimeSum (harperBlockPrimes c₁ T (i + 1)) a t : ℂ)‖ ^ 2) *
          ‖∑ p ∈ Bnext, c l p / (p : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ (2 * q) ≤
        ((1 + 16 * Real.pi) * T * (Real.log T) ^ (k ^ 2)) *
          (q.factorial : ℝ) * (Real.log c₁ + 1 / 100) ^ q := fun l hl ↦ by
    have hl_ge : j + 1 ≤ l := (mem_Icc.mp hl).1
    have hTl_gt1 : 1 < T ^ harperBeta c₁ T l := by linarith [hT_pow_ge2 l (by omega)]
    have hcl_sum : ∑ p ∈ Bnext, ‖c l p‖ ^ 2 ≤ Real.log c₁ + 1 / 100 := by
      refine (sum_le_sum fun p hp' ↦ ?_).trans hBnext_sum_le
      have hp_mem := (mem_harperBlockPrimes_iff hT_pos.le).mp hp'
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_mem.1.pos
      have hp_le_l := hp_mem.2.2.trans (Real.rpow_le_rpow_of_exponent_le hT_gt1.le (hβ_mono hl_ge))
      have hw_nn := harperWeight_nonneg hTl_gt1 hp_mem.1.one_lt.le hp_le_l
      have hw_le1 := harperWeight_le_one hTl_gt1 hp_mem.1.one_lt.le hp_le_l
      dsimp [c]; rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg hw_nn (Real.sqrt_nonneg _)),
        div_pow, Real.sq_sqrt hp_pos.le]
      exact div_le_div_of_nonneg_right (by nlinarith) hp_pos.le
    by_cases hn'0 : n' = 0
    · have hmom := integral_prod_truncExp_cosPrimeSum_mul_markov_le
        (J := 0) (B := fun _ ↦ ∅) (fun _ _ _ h ↦ False.elim (notMem_empty _ h))
        (fun _ _ _ _ _ ↦ disjoint_empty_left _) (fun _ ↦ 0) ha_nn hM_pos
        (by simpa using Nat.succ_le_of_lt hM_pos)
        hBnext_prime (by simp) (c l) q hMnext_pos hMnext_le hT_pos.le
      simp only [Nat.zero_add, range_one, prod_singleton, cosPrimeSum_def, sum_empty,
        Complex.ofReal_zero, truncExp_def, sum_singleton, pow_zero, Nat.factorial_zero,
        Nat.cast_one, div_one, norm_one, one_pow, one_mul, Real.exp_zero, mul_one] at hmom
      rw [hn'0]; simp only [range_zero, prod_empty, one_mul]
      have hlogT_ge1 : 1 ≤ (Real.log T) ^ (k ^ 2) :=
        Real.one_le_rpow ((Real.one_le_exp (by positivity)).trans hlogT_exp8) (sq_nonneg k)
      have hfac_mom : T + 2 * Real.pi * ((M : ℝ) ^ 2 * (Mnext : ℝ)) ≤
          (1 + 16 * Real.pi) * T * (Real.log T) ^ (k ^ 2) :=
        hM_fac_le.trans (le_mul_of_one_le_right (by positivity) hlogT_ge1)
      calc ∫ t in T..(2 * T), _ ≤ (T + 2 * Real.pi * ((M : ℝ) ^ 2 * (Mnext : ℝ))) *
              (q.factorial : ℝ) * (∑ p ∈ Bnext, ‖c l p‖ ^ 2) ^ q := hmom
        _ ≤ ((1 + 16 * Real.pi) * T * (Real.log T) ^ (k ^ 2)) *
              (q.factorial : ℝ) * (Real.log c₁ + 1 / 100) ^ q := by
            have hnn : 0 ≤ ∑ p ∈ Bnext, ‖c l p‖ ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
            gcongr
    · have hn'1 : 1 ≤ n' := by omega
      have hJ_eq : n' - 1 + 1 = n' := Nat.sub_add_cancel hn'1
      have hdeg_sum_le : ∑ i ∈ Icc 1 (n' - 1 + 1), harperBeta c₁ T i *
          (Nat.ceil (4 * k * (harperBeta c₁ T i) ^ (-c₃)) : ℝ) ≤ δ := by
        rw [hJ_eq]
        exact (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hn'_le) fun i _ _ ↦
          mul_nonneg (harperBeta_nonneg hc₁_pos.le T i) (Nat.cast_nonneg _)).trans
            (harper_lemma2_deg_sum_le_param hc₁_gt1 hc₃_hi (by linarith) hT_gt_e hj1 hjI
              (hdeg_all k hk))
      have hBnext_disj :
          Disjoint Bnext ((range n').biUnion (fun i ↦ harperBlockPrimes c₁ T (i + 1))) :=
        (disjoint_biUnion_right Bnext (range n')
          (fun i ↦ harperBlockPrimes c₁ T (i + 1))).mpr fun i hi ↦
            harperBlockPrimes_disjoint hc₁_gt1 hT_gt_e (by rw [mem_range] at hi; omega)
      have hmom := integral_prod_truncExp_cosPrimeSum_mul_markov_le
        (J := n' - 1) (B := fun i ↦ harperBlockPrimes c₁ T (i + 1))
        (fun _ _ _ hp' ↦ prime_of_mem_harperBlockPrimes hp')
        (fun _ _ _ _ him ↦ harperBlockPrimes_disjoint hc₁_gt1 hT_gt_e (by omega))
        (fun i ↦ r (i + 1)) ha_nn hM_pos
        (harper_prod_max_pow_le_param hc₁_gt1 hk hT_ge hdeg_sum_le (Nat.le_ceil _))
        hBnext_prime (hJ_eq ▸ hBnext_disj) (c l) q hMnext_pos hMnext_le hT_pos.le
      rw [hJ_eq] at hmom
      have hmert_diag : Real.exp (∑ i ∈ range n', ∑ p ∈ harperBlockPrimes c₁ T (i + 1), a p ^ 2) ≤
          (Real.log T) ^ (k ^ 2) := by
        rw [sum_range_eq_sum_Icc_bounds (fun i ↦ ∑ p ∈ harperBlockPrimes c₁ T i, a p ^ 2)]
        exact (Real.exp_le_exp.mpr (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hn'_le)
          fun _ _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _)).trans
          (harper_diag_mertens_le_param hc₁_gt1 hk hT_ge hj1 hβj_le)
      have hfac_mom : (T + 2 * Real.pi * ((M : ℝ) ^ 2 * (Mnext : ℝ))) *
            Real.exp (∑ i ∈ range n', ∑ p ∈ harperBlockPrimes c₁ T (i + 1), a p ^ 2) ≤
          (1 + 16 * Real.pi) * T * (Real.log T) ^ (k ^ 2) :=
        mul_le_mul hM_fac_le hmert_diag (Real.exp_pos _).le (by positivity)
      calc ∫ t in T..(2 * T), _ ≤ (T + 2 * Real.pi * ((M : ℝ) ^ 2 * (Mnext : ℝ))) *
              Real.exp (∑ i ∈ range n', ∑ p ∈ harperBlockPrimes c₁ T (i + 1), a p ^ 2) *
              (q.factorial : ℝ) * (∑ p ∈ Bnext, ‖c l p‖ ^ 2) ^ q := hmom
        _ ≤ ((1 + 16 * Real.pi) * T * (Real.log T) ^ (k ^ 2)) *
              (q.factorial : ℝ) * (Real.log c₁ + 1 / 100) ^ q := by
            have hnn : 0 ≤ ∑ p ∈ Bnext, ‖c l p‖ ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
            gcongr
  have hsub_inv : ((I - j : ℕ) : ℝ) ≤ (c₁ / Real.log c₁) * (1 / βnext) := by
    have h1 := harperIndex_sub_le_inv_div (c₂ := c₂) (k := k) (j := j)
      hc₁_gt1 hT_gt_e (hβI_le.trans (Real.exp_le_one_iff.mpr (by norm_num))) hj1 (by omega)
    have hratio : βnext = c₁ * βj := harperBeta_ratio c₁ T hj1
    refine h1.trans_eq ?_; rw [hratio]; dsimp only [βj]
    have hβj_ne : harperBeta c₁ T j ≠ 0 := hβj_pos.ne'
    field_simp [hβj_ne, hc₁_pos.ne', hlogc1_pos.ne']
  have htail := htail_bd βnext hβnext_pos hβnext_le
  have hsum_Icc : ∑ l ∈ Icc (j + 1) I, (1 / V ^ (2 * q)) * ∫ t in T..(2 * T),
          (∏ i ∈ range n', ‖truncExp (r (i + 1))
            (cosPrimeSum (harperBlockPrimes c₁ T (i + 1)) a t : ℂ)‖ ^ 2) *
            ‖∑ p ∈ Bnext, c l p / (p : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ (2 * q) ≤
        ((1 + 16 * Real.pi) * (c₁ / Real.log c₁) * C_tail) *
          Real.exp (-βnext⁻¹ * Real.log (1 / βnext) / harperC4 c₁ c₃) *
          T * (Real.log T) ^ (k ^ 2) := by
    have hl_le : ∀ l ∈ Icc (j + 1) I, (1 / V ^ (2 * q)) * ∫ t in T..(2 * T),
            (∏ i ∈ range n', ‖truncExp (r (i + 1))
              (cosPrimeSum (harperBlockPrimes c₁ T (i + 1)) a t : ℂ)‖ ^ 2) *
              ‖∑ p ∈ Bnext, c l p / (p : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ (2 * q) ≤
          ((1 + 16 * Real.pi) * T * (Real.log T) ^ (k ^ 2)) *
            ((q.factorial : ℝ) * (Real.log c₁ + 1 / 100) ^ q / V ^ (2 * q)) := fun l hl ↦
      (mul_le_mul_of_nonneg_left (hmom_l l hl) (by positivity)).trans_eq (by ring)
    have hbase_nn : 0 ≤ (1 + 16 * Real.pi) * T * (Real.log T) ^ (k ^ 2) :=
      mul_nonneg (mul_nonneg (by positivity) hT_pos.le) (Real.rpow_nonneg hlogT_pos.le _)
    calc ∑ l ∈ Icc (j + 1) I, _
        ≤ ∑ _l ∈ Icc (j + 1) I, (((1 + 16 * Real.pi) * T * (Real.log T) ^ (k ^ 2)) *
            ((q.factorial : ℝ) * (Real.log c₁ + 1 / 100) ^ q / V ^ (2 * q))) := sum_le_sum hl_le
      _ = ((1 + 16 * Real.pi) * T * (Real.log T) ^ (k ^ 2)) *
            (((I - j : ℕ) : ℝ) *
              ((q.factorial : ℝ) * (Real.log c₁ + 1 / 100) ^ q / V ^ (2 * q))) := by
          rw [sum_const, Nat.card_Icc, nsmul_eq_mul, show I + 1 - (j + 1) = I - j by omega]; ring
      _ ≤ ((1 + 16 * Real.pi) * T * (Real.log T) ^ (k ^ 2)) *
            (((c₁ / Real.log c₁) * (1 / βnext)) *
              ((q.factorial : ℝ) * (Real.log c₁ + 1 / 100) ^ q / V ^ (2 * q))) := by
          have hnn : 0 ≤ (q.factorial : ℝ) * (Real.log c₁ + 1 / 100) ^ q / V ^ (2 * q) := by
            positivity
          gcongr
      _ = ((1 + 16 * Real.pi) * T * (Real.log T) ^ (k ^ 2)) * (c₁ / Real.log c₁) *
            ((1 / βnext) * ((q.factorial : ℝ) * (Real.log c₁ + 1 / 100) ^ q / V ^ (2 * q))) := by
          ring
      _ ≤ ((1 + 16 * Real.pi) * T * (Real.log T) ^ (k ^ 2)) * (c₁ / Real.log c₁) *
            (C_tail * Real.exp (-βnext⁻¹ * Real.log (1 / βnext) / harperC4 c₁ c₃)) := by
          exact mul_le_mul_of_nonneg_left htail (mul_nonneg hbase_nn (by positivity))
      _ = _ := by ring
  calc ∫ t in harperSetS c₁ c₂ c₃ k T j, _
      ≤ C_trunc * ∑ l ∈ Icc (j + 1) I, (1 / V ^ (2 * q)) * ∫ t in T..(2 * T), _ := hset_le
    _ ≤ C_trunc * (((1 + 16 * Real.pi) * (c₁ / Real.log c₁) * C_tail) *
          Real.exp (-βnext⁻¹ * Real.log (1 / βnext) / harperC4 c₁ c₃) *
          T * (Real.log T) ^ (k ^ 2)) := mul_le_mul_of_nonneg_left hsum_Icc hC_trunc_pos.le
    _ = _ := by ring

/-- Exponential moment bound on $\mathcal{S}_{k, T}(j)$ ($1 \le j \le \mathcal{I} - 1$) for
$(c_1, c_2, c_3) = (5 / 2, 93 / 5, 3 / 4)$. -/
theorem harper_lemma2 : ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ k : ℝ, 1 ≤ k →
      ∀ T : ℝ, Real.exp (Real.exp ((10000 * k) ^ 2)) ≤ T →
        ∀ j ∈ Ico 1 (harperIndex taoC1 taoC2 k T), ∫ t in harperSetS taoC1 taoC2 taoC3 k T j,
            Real.exp (2 * k * (∑ p ∈ Nat.primesBelow (⌊T ^ harperBeta taoC1 T j⌋₊ + 1),
              (1 : ℂ) / (p : ℂ) ^ (((1 / 2 + 1 / (harperBeta taoC1 T j *
                Real.log T) : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
                ((Real.log (T ^ harperBeta taoC1 T j / (p : ℝ)) /
                  Real.log (T ^ harperBeta taoC1 T j) : ℝ) : ℂ)).re) ≤
            C₂ * Real.exp (-(harperBeta taoC1 T (j + 1))⁻¹ *
              Real.log (1 / harperBeta taoC1 T (j + 1)) / harperC4 taoC1 taoC3) *
              T * (Real.log T) ^ (k ^ 2) :=
  harper_lemma2_param isHarperLemma2Params_tao

end Papers.arxiv_2407_20023
