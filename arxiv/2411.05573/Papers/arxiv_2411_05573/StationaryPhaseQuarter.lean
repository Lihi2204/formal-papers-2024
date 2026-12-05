module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Hughes, Solomon Lugmayer,
   Andrew Pearce‐Crump, "The second moment of the Riemann zeta function at its local extrema",
   arXiv:2411.05573, https://arxiv.org/abs/2411.05573, DOI: https://doi.org/10.1112/jlms.70250.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.NumberTheory.LSeries.Basic
public import Papers.arxiv_2411_05573.JkRankinTail
public import Papers.arxiv_2411_05573.StationaryPhase
public import Papers.arxiv_2411_05573.VerticalIntegrals

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.DivisorMeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import TauCeti.Analysis.SpecialFunctions.Gamma.LogDeriv
import TauCeti.Analysis.SpecialFunctions.Gamma.SectorialDigamma

/-!
# Uniform-in-`k` Stationary Phase and Quarter-Cutoff Evaluation of `J_k`

Establishes the divisor bound `d(n) ≪_δ n^δ`, proves a uniform-in-`r` stationary phase bound via
integration by parts from `stationaryPhase_negPow_quant 0` with an `r`-independent constant,
replaces `f(s)^{-k}` by `2^k / (log (t / (2π)))^k`, and deduces Lemma `\label{lem:JkStationary}`
and the uniform summed quarter-cutoff asymptotic over `1 ≤ k ≤ ⌈A * log T / log (log T)⌉₊`.

## Main declarations

- `Papers.arxiv_2411_05573.exists_divisorCount_le_rpow`: `d(n) ≤ C * n ^ δ` for `δ > 0`.
- `Papers.arxiv_2411_05573.exists_stationaryPhase_negPow_uniform_r`: uniform-in-`r`
  stationary phase bound for `(log (t / (2π))) ^ (-r)` on `[T₀, T]`.
- `Papers.arxiv_2411_05573.discreteJk_eq_double_sum`: double-sum form of `discreteJk k X`.
- `Papers.arxiv_2411_05573.intJk_sub_discreteJk_isBigO`: Lemma `\label{lem:JkStationary}`.
- `Papers.arxiv_2411_05573.sum_intJkFrom_sub_discreteJkFrom_isBigO`: uniform summed
  quarter-cutoff comparison over `1 ≤ k ≤ ⌈A * log T / log (log T)⌉₊`.

## Source correspondence

- `main.tex` (lines 526–553):
  `discreteJk_eq_double_sum`, `intJk_sub_discreteJk_isBigO`, and
  `sum_intJkFrom_sub_discreteJkFrom_isBigO`.

## Formalization Notes

None.
-/

@[expose] public section

open Asymptotics Complex Filter MeasureTheory Metric Real Set Topology
open PaperLib
open scoped ArithmeticFunction BigOperators

namespace Papers.arxiv_2411_05573

/-! ### Section 1: Elementary Divisor Bound -/

private lemma finset_prod_rpow_of_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ) {r : ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) : (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma nat_add_one_le_two_pow (a : ℕ) : a + 1 ≤ 2 ^ a := by
  induction a with
  | zero => norm_num
  | succ a ih => rw [pow_succ]; omega

/-- **Elementary divisor bound**: for every `δ > 0`, there exists `C > 0` such that
`divisorCount n ≤ C * n ^ δ` for all `n ≥ 1`. -/
theorem exists_divisorCount_le_rpow {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → divisorCount n ≤ C * (n : ℝ) ^ δ := by
  set p₀ : ℕ := ⌈(2 : ℝ) ^ (1 / δ)⌉₊
  set M : ℝ := 1 + 1 / (δ * Real.log 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hM1 : 1 ≤ M := by dsimp [M]; linarith [div_nonneg zero_le_one (mul_pos hδ hlog2).le]
  refine ⟨M ^ p₀, by positivity, fun n hn ↦ ?_⟩
  have hn0 : n ≠ 0 := by omega
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdiv_prod :
      divisorCount n = ∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ) := by
    rw [divisorCount_eq_sigma_zero,
      ArithmeticFunction.IsMultiplicative.multiplicative_factorization _
        ArithmeticFunction.isMultiplicative_sigma hn0,
      Finsupp.prod, Nat.support_factorization, Nat.cast_prod]
    exact Finset.prod_congr rfl fun p hp ↦ by
      rw [ArithmeticFunction.sigma_zero_apply_prime_pow (Nat.prime_of_mem_primeFactors hp)]
  have hn_prod :
      (n : ℝ) ^ δ = ∏ p ∈ n.primeFactors, (((p ^ n.factorization p : ℕ) : ℝ) ^ δ) := by
    have hfac : (n : ℝ) = ∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℝ) := by
      have h := Nat.prod_factorization_pow_eq_self hn0
      rw [Finsupp.prod, Nat.support_factorization] at h; exact_mod_cast h.symm
    rw [hfac]; exact finset_prod_rpow_of_nonneg _ _ fun _ _ ↦ Nat.cast_nonneg _
  rw [← div_le_iff₀ (Real.rpow_pos_of_pos hnpos δ), hdiv_prod, hn_prod, ← Finset.prod_div_distrib]
  have hterm : ∀ p ∈ n.primeFactors,
      ((n.factorization p + 1 : ℕ) : ℝ) / (((p ^ n.factorization p : ℕ) : ℝ) ^ δ) ≤
        if p < p₀ then M else 1 := fun p hp ↦ by
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hprime.two_le
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    set a : ℕ := n.factorization p
    have hden_pos : 0 < ((p ^ a : ℕ) : ℝ) ^ δ :=
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr (pow_pos hprime.pos a)) δ
    by_cases hlt : p < p₀
    · simp only [hlt, ↓reduceIte]
      have hden_ge : 1 + (a : ℝ) * (δ * Real.log 2) ≤ ((p ^ a : ℕ) : ℝ) ^ δ := by
        calc 1 + (a : ℝ) * (δ * Real.log 2)
            ≤ Real.exp (Real.log 2 * ((a : ℝ) * δ)) := by
              rw [show Real.log 2 * ((a : ℝ) * δ) = (a : ℝ) * (δ * Real.log 2) by ring]
              linarith [Real.add_one_le_exp ((a : ℝ) * (δ * Real.log 2))]
          _ = (2 : ℝ) ^ ((a : ℝ) * δ) := (Real.rpow_def_of_pos zero_lt_two _).symm
          _ ≤ ((p ^ a : ℕ) : ℝ) ^ δ := by
              rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) a, ← Real.rpow_mul hp_pos.le]
              exact Real.rpow_le_rpow zero_le_two hp2 (by positivity)
      rw [div_le_iff₀ hden_pos, Nat.cast_add, Nat.cast_one]
      have haux : (a : ℝ) + 1 ≤ M * (1 + (a : ℝ) * (δ * Real.log 2)) := by
        dsimp [M]; have hx : 0 < δ * Real.log 2 := mul_pos hδ hlog2
        field_simp [hx.ne']
        nlinarith [mul_nonneg (Nat.cast_nonneg a) (sq_nonneg (δ * Real.log 2))]
      exact haux.trans (mul_le_mul_of_nonneg_left hden_ge (by linarith))
    · simp only [hlt, ↓reduceIte]
      have h2_le_pδ : (2 : ℝ) ≤ (p : ℝ) ^ δ := by
        calc (2 : ℝ) = ((2 : ℝ) ^ (1 / δ)) ^ δ := by
              rw [← Real.rpow_mul zero_le_two, one_div_mul_cancel hδ.ne', Real.rpow_one]
          _ ≤ (p : ℝ) ^ δ := Real.rpow_le_rpow (by positivity)
              ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_of_not_lt hlt)) hδ.le
      have hpow_eq : (((p ^ a : ℕ) : ℝ) ^ δ) = ((p : ℝ) ^ δ) ^ a := by
        rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) a, ← Real.rpow_mul hp_pos.le,
          mul_comm (a : ℝ) δ, Real.rpow_mul hp_pos.le, Real.rpow_natCast]
      refine (div_le_one hden_pos).mpr (hpow_eq ▸ ?_)
      exact (show ((a + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ a by exact_mod_cast nat_add_one_le_two_pow a).trans
        (pow_le_pow_left₀ zero_le_two h2_le_pδ a)
  refine (Finset.prod_le_prod₀ (fun _ _ ↦ div_nonneg (Nat.cast_nonneg _)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hterm).trans ?_
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  exact pow_le_pow_right₀ hM1 <| (Finset.card_le_card fun p hp ↦
    Finset.mem_range.mpr (Finset.mem_filter.mp hp).2).trans_eq (Finset.card_range p₀)

/-! ### Section 2: Uniform-in-`r` Integration-by-Parts Stationary Phase Theorem -/

private lemma ae_ne_volume (a : ℝ) : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ a := by
  rw [ae_iff]; simp

private lemma intervalIntegrable_mul_ite_le {g' : ℝ → ℂ} {T₀ T a : ℝ} (v : ℂ)
    (hT₀a : T₀ ≤ a) (haT : a ≤ T) (hg' : ContinuousOn g' (Set.Icc T₀ T)) :
    IntervalIntegrable (fun t : ℝ ↦ g' t * (if a ≤ t then v else 0)) volume T₀ T := by
  have h1 : IntervalIntegrable (fun t : ℝ ↦ g' t * (if a ≤ t then v else 0)) volume T₀ a := by
    refine (intervalIntegrable_const (c := (0 : ℂ))).congr_ae ?_
    refine (ae_restrict_iff' measurableSet_uIoc).mpr ?_
    filter_upwards [ae_ne_volume a] with t ht hmem
    rw [Set.uIoc_of_le hT₀a] at hmem
    simp [not_le.mpr (lt_of_le_of_ne hmem.2 ht)]
  have h2 : IntervalIntegrable (fun t : ℝ ↦ g' t * (if a ≤ t then v else 0)) volume a T := by
    have hcont : ContinuousOn (fun t : ℝ ↦ g' t * v) (Set.Icc a T) :=
      (hg'.mono (Set.Icc_subset_Icc_left hT₀a)).mul continuousOn_const
    refine (hcont.intervalIntegrable_of_Icc haT).congr_ae ?_
    refine ae_restrict_of_forall_mem measurableSet_uIoc fun t hmem ↦ ?_
    rw [Set.uIoc_of_le haT] at hmem; simp [hmem.1.le]
  exact h1.trans h2

private lemma integral_mul_ite_le_eq {g g' : ℝ → ℂ} {T₀ T a : ℝ} {v : ℂ}
    (hT₀a : T₀ ≤ a) (haT : a ≤ T)
    (hg : ∀ t ∈ Set.Icc T₀ T, HasDerivAt g (g' t) t)
    (hg' : ContinuousOn g' (Set.Icc T₀ T)) :
    (∫ t in T₀..T, g' t * (if a ≤ t then v else 0)) = (g T - g a) * v := by
  have hi_left := intervalIntegrable_mul_ite_le v hT₀a le_rfl
    (hg'.mono (Set.Icc_subset_Icc_right haT))
  have hi_right := intervalIntegrable_mul_ite_le v le_rfl haT
    (hg'.mono (Set.Icc_subset_Icc_left hT₀a))
  have hleft_zero : (∫ t in T₀..a, g' t * (if a ≤ t then v else 0)) = 0 := by
    rw [← intervalIntegral.integral_zero (a := T₀) (b := a) (μ := volume)]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_ne_volume a] with t ht hmem
    rw [Set.uIoc_of_le hT₀a] at hmem
    simp [not_le.mpr (lt_of_le_of_ne hmem.2 ht)]
  have hright_eq : (∫ t in a..T, g' t * (if a ≤ t then v else 0)) = (g T - g a) * v := by
    calc (∫ t in a..T, g' t * (if a ≤ t then v else 0))
        = ∫ t in a..T, g' t * v := intervalIntegral.integral_congr_ae <| by
          filter_upwards with t hmem; rw [Set.uIoc_of_le haT] at hmem; simp [hmem.1.le]
      _ = (∫ t in a..T, g' t) * v := intervalIntegral.integral_mul_const v g'
      _ = (g T - g a) * v := by
          congr 1
          exact intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun t ht ↦ hg t (by rw [Set.uIcc_of_le haT] at ht; exact ⟨hT₀a.trans ht.1, ht.2⟩))
            ((hg'.mono (Set.Icc_subset_Icc_left hT₀a)).intervalIntegrable_of_Icc haT)
  rw [← intervalIntegral.integral_add_adjacent_intervals hi_left hi_right,
    hleft_zero, zero_add, hright_eq]

/-- **Uniform-in-`r` quantitative stationary phase theorem for negative powers**: there exists an
absolute constant `C > 0` (independent of `r`, `T₀`, `T`, `c`, `b`) bounding the difference between
`(1 / (2 * π)) * ∫_{T₀}^T χ(1 - c - i t) (log (t / (2 * π))) ^ (-r) L(b, c + i t) dt` and
`∑_{⌊T₀ / (2 * π)⌋₊ < m ≤ ⌊T / (2 * π)⌋₊} b m * (log m) ^ (-r)` uniformly for `r : ℕ`. -/
theorem exists_stationaryPhase_negPow_uniform_r :
    ∃ C > 0, ∀ (r : ℕ) (T₀ T : ℝ), 8 * Real.pi ≤ T₀ → T₀ ≤ T →
      ∀ c ∈ Set.Ioc (1 : ℝ) 2, ∀ b : ℕ → ℂ, LSeriesSummable b (c : ℂ) →
      ∀ B_max : ℝ, 0 ≤ B_max → (∀ m ∈ Finset.Icc 1 ⌊T / Real.pi⌋₊, ‖b m‖ ≤ B_max) →
      ‖(1 / (2 * Real.pi : ℂ)) *
          (∫ t in T₀..T, RiemannZeta.chiFactor (1 - (c : ℂ) - (t : ℂ) * I) *
            (((Real.log (t / (2 * Real.pi))) ^ (-(r : ℤ)) : ℝ) : ℂ) *
            (∑' m : ℕ, LSeries.term b ((c : ℂ) + (t : ℂ) * I) m)) -
        ∑ m ∈ Finset.Ioc ⌊T₀ / (2 * Real.pi)⌋₊ ⌊T / (2 * Real.pi)⌋₊,
          b m * (((Real.log (m : ℝ)) ^ (-(r : ℤ)) : ℝ) : ℂ)‖ ≤
      C * (Real.log (T₀ / (2 * Real.pi))) ^ (-(r : ℤ)) *
        ((∑' m : ℕ, ‖LSeries.term b (c : ℂ) m‖) * (T / (2 * Real.pi)) ^ (c - 1 / 2) +
          B_max * (T₀ + Real.sqrt T * (1 + Real.log T))) := by
  obtain ⟨C₀, hC₀_pos, hsp0⟩ := stationaryPhase_negPow_quant 0
  refine ⟨2 * C₀, by positivity,
    fun r T₀ T hT₀ hT₀T c hc b hsum B_max hB_max hbm ↦ ?_⟩
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hT₀_pos : 0 < T₀ := by linarith [Real.pi_pos]
  have hT_pos : 0 < T := hT₀_pos.trans_le hT₀T
  set u₀ : ℝ := T₀ / 2
  have hu₀ : 4 * Real.pi ≤ u₀ := by dsimp [u₀]; linarith
  set fS : ℝ → ℂ := fun t ↦
    (1 / (2 * Real.pi : ℂ)) *
      (RiemannZeta.chiFactor (1 - (c : ℂ) - (t : ℂ) * I) *
        (∑' m : ℕ, LSeries.term b ((c : ℂ) + (t : ℂ) * I) m))
  have hfS_cont : Continuous fS :=
    continuous_const.mul ((continuous_chiFactor_vertical (by linarith [hc.1])).mul
      (continuous_LSeries_vertical hsum))
  set S₀ : ℝ → ℂ := fun u ↦ ∫ t in u₀..u, fS t
  set m₀ : ℕ := ⌈u₀ / (2 * Real.pi)⌉₊
  set n₀ : ℕ := ⌊T₀ / (2 * Real.pi)⌋₊
  set n₁ : ℕ := ⌊T / (2 * Real.pi)⌋₊
  set M₀ : ℝ → ℂ := fun u ↦ ∑ m ∈ Finset.Icc m₀ ⌊u / (2 * Real.pi)⌋₊, b m
  set E₀ : ℝ → ℂ := fun u ↦ S₀ u - M₀ u
  set E_max : ℝ :=
    C₀ * ((∑' m : ℕ, ‖LSeries.term b (c : ℂ) m‖) * (T / (2 * Real.pi)) ^ (c - 1 / 2) +
      B_max * (T₀ + Real.sqrt T * (1 + Real.log T)))
  have hE₀_le : ∀ u ∈ Set.Icc T₀ T, ‖E₀ u‖ ≤ E_max := fun u hu ↦ by
    have hbm_u : ∀ m ∈ Finset.Icc 1 ⌊u / Real.pi⌋₊, ‖b m‖ ≤ B_max := fun m hm ↦
      hbm m (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm).1, (Finset.mem_Icc.mp hm).2.trans
        (Nat.floor_mono (div_le_div_of_nonneg_right hu.2 Real.pi_pos.le))⟩)
    have hq := hsp0 u₀ u hu₀ (by dsimp [u₀]; linarith [hu.1]) c hc b hsum B_max hB_max hbm_u
    simp only [Nat.cast_zero, neg_zero, zpow_zero, Complex.ofReal_one, mul_one] at hq
    have hS₀_eq : S₀ u = (1 / (2 * Real.pi : ℂ)) *
        ∫ t in u₀..u, RiemannZeta.chiFactor (1 - (c : ℂ) - (t : ℂ) * I) *
          (∑' m : ℕ, LSeries.term b ((c : ℂ) + (t : ℂ) * I) m) :=
      intervalIntegral.integral_const_mul _ _
    change ‖S₀ u - M₀ u‖ ≤ E_max
    rw [hS₀_eq]
    refine hq.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hC₀_pos.le)
    · refine mul_le_mul_of_nonneg_left ?_ (tsum_nonneg fun _ ↦ norm_nonneg _)
      exact Real.rpow_le_rpow (div_nonneg (hT₀_pos.trans_le hu.1).le h2pi_pos.le)
        (div_le_div_of_nonneg_right hu.2 h2pi_pos.le) (by linarith [hc.1])
    · refine mul_le_mul_of_nonneg_left (add_le_add (by dsimp [u₀]; linarith) ?_) hB_max
      have hlog_u_nn : 0 ≤ Real.log u := Real.log_nonneg (by linarith [Real.two_le_pi, hu.1])
      exact mul_le_mul (Real.sqrt_le_sqrt hu.2)
        (add_le_add_right (Real.log_le_log (hT₀_pos.trans_le hu.1) hu.2) 1)
        (by linarith) (Real.sqrt_nonneg T)
  set g : ℝ → ℝ := fun t ↦ (Real.log (t / (2 * Real.pi))) ^ (-(r : ℤ))
  set g' : ℝ → ℝ := fun t ↦ -(r : ℝ) * (Real.log (t / (2 * Real.pi))) ^ (-(r : ℤ) - 1) / t
  set gC : ℝ → ℂ := fun t ↦ (g t : ℂ)
  set g'C : ℝ → ℂ := fun t ↦ (g' t : ℂ)
  have hlog_pos : ∀ t ∈ Set.Icc T₀ T, 0 < Real.log (t / (2 * Real.pi)) := fun t ht ↦
    Real.log_pos (by rw [one_lt_div h2pi_pos]; linarith [ht.1, Real.pi_pos])
  have hg_pos : ∀ t ∈ Set.Icc T₀ T, 0 < g t := fun t ht ↦ zpow_pos (hlog_pos t ht) _
  have hg'_nonpos : ∀ t ∈ Set.Icc T₀ T, g' t ≤ 0 := fun t ht ↦ by
    dsimp only [g']; rw [neg_mul, neg_div]
    exact neg_nonpos.mpr (div_nonneg (mul_nonneg (Nat.cast_nonneg r)
      (zpow_nonneg (hlog_pos t ht).le _)) (hT₀_pos.trans_le ht.1).le)
  have hg_deriv : ∀ t ∈ Set.Icc T₀ T, HasDerivAt g (g' t) t := fun t ht ↦ by
    have ht_pos : 0 < t := hT₀_pos.trans_le ht.1
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.log (x / (2 * Real.pi)))
        ((1 / (2 * Real.pi)) / (t / (2 * Real.pi))) t :=
      ((hasDerivAt_id t).div_const (2 * Real.pi)).log (div_pos ht_pos h2pi_pos).ne'
    have h3 := (hasDerivAt_zpow (-(r : ℤ)) _ (Or.inl (hlog_pos t ht).ne')).comp t h2
    refine h3.congr_deriv ?_
    dsimp only [g']; push_cast; field_simp [ht_pos.ne', h2pi_pos.ne']
  have hg'_cont : ContinuousOn g' (Set.Icc T₀ T) := by
    have hlg : ContinuousOn (fun t : ℝ ↦ Real.log (t / (2 * Real.pi))) (Set.Icc T₀ T) :=
      (continuousOn_id.div_const _).log fun t ht ↦ (div_pos (hT₀_pos.trans_le ht.1) h2pi_pos).ne'
    exact (continuousOn_const.mul (hlg.zpow₀ _ fun t ht ↦ Or.inl (hlog_pos t ht).ne')).div
      continuousOn_id fun t ht ↦ (hT₀_pos.trans_le ht.1).ne'
  have hgC_deriv : ∀ t ∈ Set.Icc T₀ T, HasDerivAt gC (g'C t) t := fun t ht ↦
    (hg_deriv t ht).ofReal_comp
  have hg'C_cont : ContinuousOn g'C (Set.Icc T₀ T) :=
    Complex.continuous_ofReal.comp_continuousOn hg'_cont
  have hS₀_deriv : ∀ t ∈ Set.Icc T₀ T, HasDerivAt S₀ (fS t) t := fun t _ ↦
    intervalIntegral.integral_hasDerivAt_right (hfS_cont.intervalIntegrable u₀ t)
      (hfS_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hfS_cont.continuousAt
  have hibp_S : (∫ t in T₀..T, gC t * fS t) =
      gC T * S₀ T - gC T₀ * S₀ T₀ - ∫ t in T₀..T, g'C t * S₀ t :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun t ht ↦ hgC_deriv t (by rwa [Set.uIcc_of_le hT₀T] at ht))
      (fun t ht ↦ hS₀_deriv t (by rwa [Set.uIcc_of_le hT₀T] at ht))
      (hg'C_cont.intervalIntegrable_of_Icc hT₀T) (hfS_cont.intervalIntegrable T₀ T)
  have hm₀_le_n₀ : m₀ ≤ n₀ := Nat.ceil_le.mpr <| by
    have hfl := Nat.sub_one_lt_floor (T₀ / (2 * Real.pi))
    have h4 : (4 : ℝ) ≤ T₀ / (2 * Real.pi) := by rw [le_div_iff₀ h2pi_pos]; linarith
    have hu_eq : u₀ / (2 * Real.pi) = (T₀ / (2 * Real.pi)) / 2 := by dsimp [u₀]; ring
    linarith
  have hM₀_eq : ∀ t ∈ Set.Icc T₀ T, M₀ t = M₀ T₀ +
      ∑ m ∈ Finset.Ioc n₀ n₁, if 2 * Real.pi * (m : ℝ) ≤ t then b m else 0 := fun t ht ↦ by
    have hn₀_le : n₀ ≤ ⌊t / (2 * Real.pi)⌋₊ :=
      Nat.floor_mono (div_le_div_of_nonneg_right ht.1 h2pi_pos.le)
    have hle_n₁ : ⌊t / (2 * Real.pi)⌋₊ ≤ n₁ :=
      Nat.floor_mono (div_le_div_of_nonneg_right ht.2 h2pi_pos.le)
    have hunion : Finset.Icc m₀ ⌊t / (2 * Real.pi)⌋₊ =
        Finset.Icc m₀ n₀ ∪ Finset.Ioc n₀ ⌊t / (2 * Real.pi)⌋₊ := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc m₀ n₀) (Finset.Ioc n₀ ⌊t / (2 * Real.pi)⌋₊) :=
      Finset.disjoint_left.mpr fun m h1 h2 ↦ by
        simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
    dsimp only [M₀]; rw [hunion, Finset.sum_union hdisj]; congr 1
    rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext m; simp only [Finset.mem_Ioc, Finset.mem_filter]
    have hiff : 2 * Real.pi * (m : ℝ) ≤ t ↔ m ≤ ⌊t / (2 * Real.pi)⌋₊ := by
      rw [mul_comm, ← le_div_iff₀ h2pi_pos,
        Nat.le_floor_iff (div_nonneg (hT₀_pos.trans_le ht.1).le h2pi_pos.le)]
    rw [hiff]; exact ⟨fun h ↦ ⟨⟨h.1, h.2.trans hle_n₁⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩
  have htm_bounds : ∀ m ∈ Finset.Ioc n₀ n₁,
      T₀ ≤ 2 * Real.pi * (m : ℝ) ∧ 2 * Real.pi * (m : ℝ) ≤ T := fun m hm ↦ by
    rcases Finset.mem_Ioc.mp hm with ⟨h1, h2⟩
    refine ⟨((div_lt_iff₀ h2pi_pos).mp (Nat.lt_of_floor_lt h1)).le.trans_eq (by ring), ?_⟩
    have := (Nat.le_floor_iff (div_nonneg hT_pos.le h2pi_pos.le)).mp h2
    rwa [mul_comm, ← le_div_iff₀ h2pi_pos]
  have hM₀_T : M₀ T = M₀ T₀ + ∑ m ∈ Finset.Ioc n₀ n₁, b m := by
    rw [hM₀_eq T ⟨hT₀T, le_rfl⟩]; congr 1
    exact Finset.sum_congr rfl fun m hm ↦ by simp [(htm_bounds m hm).2]
  have hi_ite : ∀ m ∈ Finset.Ioc n₀ n₁, IntervalIntegrable
      (fun t : ℝ ↦ g'C t * (if 2 * Real.pi * (m : ℝ) ≤ t then b m else 0)) volume T₀ T :=
    fun m hm ↦ intervalIntegrable_mul_ite_le (b m) (htm_bounds m hm).1 (htm_bounds m hm).2 hg'C_cont
  have hconst_ii : IntervalIntegrable (fun t : ℝ ↦ g'C t * M₀ T₀) volume T₀ T :=
    (hg'C_cont.mul continuousOn_const).intervalIntegrable_of_Icc hT₀T
  have hsum_ii : IntervalIntegrable (fun t : ℝ ↦ ∑ m ∈ Finset.Ioc n₀ n₁,
      g'C t * (if 2 * Real.pi * (m : ℝ) ≤ t then b m else 0)) volume T₀ T := by
    have hfn : (∑ m ∈ Finset.Ioc n₀ n₁, fun t : ℝ ↦
        g'C t * (if 2 * Real.pi * (m : ℝ) ≤ t then b m else 0)) =
        fun t ↦ ∑ m ∈ Finset.Ioc n₀ n₁,
          g'C t * (if 2 * Real.pi * (m : ℝ) ≤ t then b m else 0) :=
      funext fun t ↦ Finset.sum_apply t _ _
    exact hfn ▸ IntervalIntegrable.sum (Finset.Ioc n₀ n₁) hi_ite
  have hM_mul : ∀ t ∈ Set.Icc T₀ T, g'C t * M₀ t = g'C t * M₀ T₀ +
      ∑ m ∈ Finset.Ioc n₀ n₁, g'C t * (if 2 * Real.pi * (m : ℝ) ≤ t then b m else 0) :=
    fun t ht ↦ by rw [hM₀_eq t ht, mul_add]; congr 1; exact Finset.mul_sum _ _ _
  have hi_g'M : IntervalIntegrable (fun t : ℝ ↦ g'C t * M₀ t) volume T₀ T :=
    (hconst_ii.add hsum_ii).congr_ae <| ae_restrict_of_forall_mem measurableSet_uIoc fun t hmem ↦ by
      rw [Set.uIoc_of_le hT₀T] at hmem; exact (hM_mul t ⟨hmem.1.le, hmem.2⟩).symm
  have hibp_M : (∑ m ∈ Finset.Ioc n₀ n₁, b m * (((Real.log (m : ℝ)) ^ (-(r : ℤ)) : ℝ) : ℂ)) =
      gC T * M₀ T - gC T₀ * M₀ T₀ - ∫ t in T₀..T, g'C t * M₀ t := by
    have hint_M : (∫ t in T₀..T, g'C t * M₀ t) = (gC T - gC T₀) * M₀ T₀ +
        ∑ m ∈ Finset.Ioc n₀ n₁, (gC T - gC (2 * Real.pi * (m : ℝ))) * b m := by
      have hcongr : (∫ t in T₀..T, g'C t * M₀ t) = ∫ t in T₀..T, (g'C t * M₀ T₀ +
          ∑ m ∈ Finset.Ioc n₀ n₁, g'C t * (if 2 * Real.pi * (m : ℝ) ≤ t then b m else 0)) :=
        intervalIntegral.integral_congr fun t ht ↦ hM_mul t (by rwa [Set.uIcc_of_le hT₀T] at ht)
      rw [hcongr, intervalIntegral.integral_add hconst_ii hsum_ii,
        intervalIntegral.integral_mul_const,
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t ht ↦ hgC_deriv t (by rwa [Set.uIcc_of_le hT₀T] at ht))
          (hg'C_cont.intervalIntegrable_of_Icc hT₀T),
        intervalIntegral.integral_finsetSum hi_ite]
      exact congrArg _ (Finset.sum_congr rfl fun m hm ↦
        integral_mul_ite_le_eq (htm_bounds m hm).1 (htm_bounds m hm).2 hgC_deriv hg'C_cont)
    have hsum_expand : ∑ m ∈ Finset.Ioc n₀ n₁, (gC T - gC (2 * Real.pi * (m : ℝ))) * b m =
        gC T * (∑ m ∈ Finset.Ioc n₀ n₁, b m) -
          ∑ m ∈ Finset.Ioc n₀ n₁, b m * (((Real.log (m : ℝ)) ^ (-(r : ℤ)) : ℝ) : ℂ) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp only [gC, g]; rw [mul_div_cancel_left₀ (m : ℝ) h2pi_pos.ne']; ring
    rw [hint_M, hsum_expand, hM₀_T]; ring
  have hlhs_int_eq : (1 / (2 * Real.pi : ℂ)) *
      (∫ t in T₀..T, RiemannZeta.chiFactor (1 - (c : ℂ) - (t : ℂ) * I) *
        (((Real.log (t / (2 * Real.pi))) ^ (-(r : ℤ)) : ℝ) : ℂ) *
        (∑' m : ℕ, LSeries.term b ((c : ℂ) + (t : ℂ) * I) m)) = ∫ t in T₀..T, gC t * fS t := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ ↦ by dsimp only [gC, g, fS]; ring
  have hi_g'S : IntervalIntegrable (fun t : ℝ ↦ g'C t * S₀ t) volume T₀ T :=
    (hg'C_cont.mul fun t ht ↦
      (hS₀_deriv t ht).continuousAt.continuousWithinAt).intervalIntegrable_of_Icc hT₀T
  have hsub_fn : (fun t : ℝ ↦ g'C t * E₀ t) = fun t ↦ g'C t * S₀ t - g'C t * M₀ t := by
    ext t; dsimp only [E₀]; ring
  rw [hlhs_int_eq, hibp_S, hibp_M,
    show (gC T * S₀ T - gC T₀ * S₀ T₀ - ∫ t in T₀..T, g'C t * S₀ t) -
        (gC T * M₀ T - gC T₀ * M₀ T₀ - ∫ t in T₀..T, g'C t * M₀ t) =
      gC T * E₀ T - gC T₀ * E₀ T₀ - ∫ t in T₀..T, g'C t * E₀ t by
      rw [hsub_fn, intervalIntegral.integral_sub hi_g'S hi_g'M]; dsimp only [E₀]; ring]
  have hterm_pt : ∀ u ∈ Set.Icc T₀ T, ‖gC u * E₀ u‖ ≤ g u * E_max := fun u hu ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hg_pos u hu).le]
    exact mul_le_mul_of_nonneg_left (hE₀_le u hu) (hg_pos u hu).le
  have hterm3 : ‖∫ t in T₀..T, g'C t * E₀ t‖ ≤ (g T₀ - g T) * E_max := by
    have hi_rhs : IntervalIntegrable (fun t : ℝ ↦ -g' t * E_max) volume T₀ T :=
      (hg'_cont.neg.mul continuousOn_const).intervalIntegrable_of_Icc hT₀T
    refine (intervalIntegral.norm_integral_le_integral_norm hT₀T).trans ?_
    refine (intervalIntegral.integral_mono_on hT₀T (hsub_fn ▸ hi_g'S.sub hi_g'M).norm hi_rhs
      fun t ht ↦ ?_).trans_eq (by
        rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_neg,
          intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun t ht ↦ hg_deriv t (by rwa [Set.uIcc_of_le hT₀T] at ht))
            (hg'_cont.intervalIntegrable_of_Icc hT₀T)]; ring)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (hg'_nonpos t ht)]
    exact mul_le_mul_of_nonneg_left (hE₀_le t ht) (neg_nonneg.mpr (hg'_nonpos t ht))
  have htri := (norm_sub_le (gC T * E₀ T - gC T₀ * E₀ T₀) (∫ t in T₀..T, g'C t * E₀ t)).trans
    (add_le_add (norm_sub_le _ _) le_rfl)
  calc ‖gC T * E₀ T - gC T₀ * E₀ T₀ - ∫ t in T₀..T, g'C t * E₀ t‖
      ≤ g T * E_max + g T₀ * E_max + (g T₀ - g T) * E_max := by
        linarith [hterm_pt T ⟨hT₀T, le_rfl⟩, hterm_pt T₀ ⟨le_rfl, hT₀T⟩]
    _ = 2 * C₀ * (Real.log (T₀ / (2 * Real.pi))) ^ (-(r : ℤ)) *
          ((∑' m : ℕ, ‖LSeries.term b (c : ℂ) m‖) * (T / (2 * Real.pi)) ^ (c - 1 / 2) +
            B_max * (T₀ + Real.sqrt T * (1 + Real.log T))) := by dsimp only [g, E_max]; ring

/-! ### Section 3: Quantitative `L(a_k * d, c)` Bound and Replacing `fAux` -/

private lemma exp_two_le_nine : Real.exp 2 ≤ 9 := by
  rw [show (2 : ℝ) = (2 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
  nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]

private lemma two_le_log_div_two_pi {t : ℝ} (ht : 100 ≤ t) :
    (2 : ℝ) ≤ Real.log (t / (2 * Real.pi)) :=
  (Real.log_exp 2).symm.trans_le <| Real.log_le_log (Real.exp_pos 2) <| by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [exp_two_le_nine, Real.pi_lt_four, Real.pi_pos, Real.exp_pos 2]

private lemma riemannZeta₁_ne_zero_of_one_le_re' {s : ℂ} (hs : 1 ≤ s.re) (him : s.im = 0) :
    riemannZeta₁ s ≠ 0 := by
  rcases eq_or_ne s 1 with rfl | hs1
  · simp [riemannZeta₁_one]
  · intro h0; have heq := riemannZeta_eq_inv_sub_mul hs1; rw [h0, mul_zero] at heq
    exact riemannZeta_ne_zero_of_one_lt_re
      (lt_of_le_of_ne hs fun h ↦ hs1 (Complex.ext h.symm him)) heq

private lemma exists_LSeries_aCoeff_mul_divisorCount_le :
    ∃ C_L M_L : ℝ, 1 ≤ C_L ∧ 1 ≤ M_L ∧
      ∀ k : ℕ, 1 ≤ k → ∀ η : ℝ, 0 < η → η ≤ 4 →
        ∑' m : ℕ, ‖LSeries.term (fun n ↦ ((aCoeff k * divisorCount) n : ℂ))
            ((1 + η : ℝ) : ℂ) m‖ ≤
          C_L * M_L ^ (k - 1) / η ^ (k + 3) := by
  let K : Set ℂ := (fun η : ℝ ↦ (1 : ℂ) + (η : ℂ)) '' Icc (0 : ℝ) 4
  have hK_comp : IsCompact K :=
    isCompact_Icc.image (continuous_const.add Complex.continuous_ofReal)
  have hK_open_avoid : IsOpen {s : ℂ | s ≠ 0 ∧ riemannZeta₁ s ≠ 0} :=
    (isOpen_ne (x := (0 : ℂ))).inter
      (isOpen_ne_fun differentiable_riemannZeta₁.continuous continuous_const)
  have hK_sub : K ⊆ {s : ℂ | s ≠ 0 ∧ riemannZeta₁ s ≠ 0} := by
    rintro s ⟨η, hη, rfl⟩
    refine ⟨fun h0 ↦ ?_, riemannZeta₁_ne_zero_of_one_le_re' (by simp; linarith [hη.1]) (by simp)⟩
    have hre := congrArg Complex.re h0; simp at hre; linarith [hη.1]
  obtain ⟨ε, hε, hU_sub⟩ := hK_comp.exists_thickening_subset_open hK_open_avoid hK_sub
  set U : Set ℂ := Metric.thickening ε K
  have hKU : K ⊆ U := Metric.self_subset_thickening hε K
  have h0U : ∀ s ∈ U, s ≠ 0 := fun s hs ↦ (hU_sub hs).1
  have hζU : ∀ s ∈ U, riemannZeta₁ s ≠ 0 := fun s hs ↦ (hU_sub hs).2
  have hreg1_cont : ContinuousOn (fun s : ℂ ↦ s * regIntegrand 1 s) K :=
    (continuousOn_id.mul (differentiableOn_regIntegrand Metric.isOpen_thickening
      h0U hζU 1).continuousOn).mono hKU
  have hstep_cont : ContinuousOn (fun s : ℂ ↦ 1 - (s - 1) * logDeriv riemannZeta₁ s) K := by
    have hld : ContinuousOn (logDeriv riemannZeta₁) K := fun s hs ↦ by
      simpa [logDeriv] using (differentiable_riemannZeta₁.deriv.continuous.continuousAt.div
        differentiable_riemannZeta₁.continuous.continuousAt (hζU s (hKU hs))).continuousWithinAt
    exact continuousOn_const.sub ((continuousOn_id.sub continuousOn_const).mul hld)
  obtain ⟨C₁, hC₁⟩ := hK_comp.exists_bound_of_continuousOn hreg1_cont
  obtain ⟨M₁, hM₁⟩ := hK_comp.exists_bound_of_continuousOn hstep_cont
  refine ⟨max C₁ 1, max M₁ 1, le_max_right _ _, le_max_right _ _, fun k hk η hη0 hη4 ↦ ?_⟩
  set s : ℂ := ((1 + η : ℝ) : ℂ)
  have htsum_eq :
      ∑' m : ℕ, ‖LSeries.term (fun n ↦ ((aCoeff k * divisorCount) n : ℂ)) s m‖ =
        (LSeries (fun n ↦ ((aCoeff k * divisorCount) n : ℂ)) s).re := by
    have hterm_eq : ∀ m : ℕ,
        LSeries.term (fun n ↦ ((aCoeff k * divisorCount) n : ℂ)) s m =
          (‖LSeries.term (fun n ↦ ((aCoeff k * divisorCount) n : ℂ)) s m‖ : ℂ) := fun m ↦ by
      rcases eq_or_ne m 0 with rfl | hm
      · simp
      · rw [LSeries.term_of_ne_zero hm]
        have hreal : (((aCoeff k * divisorCount) m : ℂ) / (m : ℂ) ^ s) =
            (((aCoeff k * divisorCount) m / (m : ℝ) ^ (1 + η) : ℝ) : ℂ) := by
          simp [s, Complex.ofReal_cpow (Nat.cast_nonneg m)]
        rw [hreal, Complex.norm_real,
          Real.norm_of_nonneg (div_nonneg (aCoeff_mul_divisorCount_nonneg k m) (by positivity))]
    have hL_eq : LSeries (fun n ↦ ((aCoeff k * divisorCount) n : ℂ)) s =
        ↑(∑' m : ℕ, ‖LSeries.term (fun n ↦ ((aCoeff k * divisorCount) n : ℂ)) s m‖) := by
      rw [Complex.ofReal_tsum]; exact tsum_congr hterm_eq
    rw [hL_eq, Complex.ofReal_re]
  rw [htsum_eq, LSeries_aCoeff_mul_divisorCount hk (by simp [s]; linarith)]
  refine (Complex.re_le_norm _).trans ?_
  have hs_mem : s ∈ K := ⟨η, ⟨hη0.le, hη4⟩, by simp [s]⟩
  have hs1 : s ≠ 1 := fun h ↦ by have := congrArg Complex.re h; simp [s] at this; linarith
  have hs0 : s ≠ 0 := h0U s (hKU hs_mem)
  have hreg_split : s * regIntegrand k s =
      (s * regIntegrand 1 s) * (1 - (s - 1) * logDeriv riemannZeta₁ s) ^ (k - 1) := by
    rw [regIntegrand_def, regIntegrand_def]; simp only [Nat.sub_self, pow_zero, mul_one]
    field_simp [hs0]
  have hprod_eq : s * regIntegrand k s = (η : ℂ) ^ (k + 3) *
      (deriv (logDeriv riemannZeta) s * (-logDeriv riemannZeta s) ^ (k - 1) *
        riemannZeta s ^ 2) := by
    rw [regIntegrand_eq_mul_laurentIntegrand_of_ne hk hs1 (hζU s (hKU hs_mem)),
      laurentIntegrand_def, show s - 1 = (η : ℂ) by simp [s]]
    field_simp [hs0]
  have hnorm_prod : η ^ (k + 3) *
      ‖deriv (logDeriv riemannZeta) s * (-logDeriv riemannZeta s) ^ (k - 1) *
        riemannZeta s ^ 2‖ ≤ max C₁ 1 * (max M₁ 1) ^ (k - 1) := by
    have hη_norm : ‖(η : ℂ) ^ (k + 3)‖ = η ^ (k + 3) := by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hη0.le]
    rw [← hη_norm, ← norm_mul, ← hprod_eq, hreg_split, norm_mul, norm_pow]
    exact mul_le_mul ((hC₁ s hs_mem).trans (le_max_left _ _))
      (pow_le_pow_left₀ (norm_nonneg _) ((hM₁ s hs_mem).trans (le_max_left _ _)) _)
      (pow_nonneg (norm_nonneg _) _) (le_trans zero_le_one (le_max_right _ _))
  rwa [le_div_iff₀ (pow_pos hη0 (k + 3)), mul_comm]

private lemma LSeries_contourC_bounds {C_L M_L : ℝ} (hML1 : 1 ≤ M_L)
    (hL_bd : ∀ k : ℕ, 1 ≤ k → ∀ η : ℝ, 0 < η → η ≤ 4 →
      ∑' m : ℕ, ‖LSeries.term (fun n ↦ ((aCoeff k * divisorCount) n : ℂ))
          ((1 + η : ℝ) : ℂ) m‖ ≤ C_L * M_L ^ (k - 1) / η ^ (k + 3))
    {k : ℕ} (hk : 1 ≤ k) {T : ℝ} (hTexp2 : Real.exp 2 ≤ T) :
    (∑' m : ℕ, ‖LSeries.term (fun n ↦ ((aCoeff k * divisorCount) n : ℂ))
        ((contourC T : ℝ) : ℂ) m‖ ≤ C_L * M_L ^ k * (Real.log T) ^ (k + 3)) ∧
    (∀ t : ℝ, ‖∑' m : ℕ, LSeries.term (fun n ↦ ((aCoeff k * divisorCount) n : ℂ))
        ((contourC T : ℂ) + (t : ℂ) * I) m‖ ≤ C_L * M_L ^ k * (Real.log T) ^ (k + 3)) := by
  have hlogT_ge2 : 2 ≤ Real.log T :=
    (Real.log_exp 2).symm.trans_le (Real.log_le_log (Real.exp_pos 2) hTexp2)
  have hlogT_pos : 0 < Real.log T := by linarith
  have hT1 : 1 < T := by linarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)]
  have hc1 : 1 < contourC T := one_lt_contourC hT1
  have htsum : ∑' m : ℕ, ‖LSeries.term (fun n ↦ ((aCoeff k * divisorCount) n : ℂ))
      ((contourC T : ℝ) : ℂ) m‖ ≤ C_L * M_L ^ k * (Real.log T) ^ (k + 3) := by
    have hη_pos : 0 < (Real.log T)⁻¹ := inv_pos.mpr hlogT_pos
    have hη4 : (Real.log T)⁻¹ ≤ 4 := (inv_le_one_of_one_le₀ (by linarith)).trans (by norm_num)
    have h1 := hL_bd k hk (Real.log T)⁻¹ hη_pos hη4
    rw [show ((contourC T : ℝ) : ℂ) = ((1 + (Real.log T)⁻¹ : ℝ) : ℂ) by rw [contourC_def]]
    have hinv : (((Real.log T)⁻¹) ^ (k + 3))⁻¹ = (Real.log T) ^ (k + 3) := by
      rw [inv_pow, inv_inv]
    have hCL_nn : 0 ≤ C_L := by
      have h0 := (tsum_nonneg fun _ ↦ norm_nonneg _).trans h1
      have hpos : 0 < M_L ^ (k - 1) / (Real.log T)⁻¹ ^ (k + 3) := by positivity
      rw [mul_div_assoc] at h0; exact nonneg_of_mul_nonneg_left h0 hpos
    calc _ ≤ C_L * M_L ^ (k - 1) / (Real.log T)⁻¹ ^ (k + 3) := h1
      _ = C_L * M_L ^ (k - 1) * (Real.log T) ^ (k + 3) := by rw [div_eq_mul_inv, hinv]
      _ ≤ C_L * M_L ^ k * (Real.log T) ^ (k + 3) := by gcongr; exact Nat.sub_le k 1
  refine ⟨htsum, fun t ↦ ?_⟩
  have hnorm_eq : ∀ m : ℕ,
      ‖LSeries.term (fun n ↦ ((aCoeff k * divisorCount) n : ℂ))
          ((contourC T : ℂ) + (t : ℂ) * I) m‖ =
        ‖LSeries.term (fun n ↦ ((aCoeff k * divisorCount) n : ℂ))
          ((contourC T : ℝ) : ℂ) m‖ := fun m ↦ by
    rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
    have : ((contourC T : ℂ) + (t : ℂ) * I).re = ((contourC T : ℝ) : ℂ).re := by simp
    rw [this]
  have hsum : Summable fun m : ℕ ↦
      ‖LSeries.term (fun n ↦ ((aCoeff k * divisorCount) n : ℂ))
          ((contourC T : ℂ) + (t : ℂ) * I) m‖ :=
    (LSeriesSummable_aCoeff_mul_divisorCount k (by simpa using hc1)).norm.congr
      fun m ↦ (hnorm_eq m).symm
  exact (norm_tsum_le_tsum_norm hsum).trans ((tsum_congr hnorm_eq).le.trans htsum)

private lemma half_le_re_fAux_of_im_ge_hundred {s : ℂ} (hre : 0 < s.re) (him : 100 ≤ s.im) :
    (1 / 2 : ℝ) ≤ (fAux s).re := by
  have ht0 : 0 < s.im := by linarith
  have hGamma : ∀ z : ℂ, z.im ≠ 0 → Gammaℝ z ≠ 0 := fun z hz ↦ by
    rw [ne_eq, Complex.Gammaℝ_eq_zero_iff]; rintro ⟨n, hn⟩; exact hz (by rw [hn]; simp)
  set w : ℂ := (Real.pi : ℂ) * ((1 + s) / 2)
  have hf_eq : fAux s = (1 / 4 : ℂ) * Complex.digamma ((1 + s) / 2) +
      (1 / 4 : ℂ) * Complex.digamma (s / 2) + ((Real.pi : ℂ) / 4) * Complex.cot w -
      (1 / 2 : ℂ) * (Real.log Real.pi : ℂ) := by
    have hrefl : Complex.digamma ((1 - s) / 2) =
        Complex.digamma ((1 + s) / 2) + (Real.pi : ℂ) * Complex.cot w := by
      rw [show (1 - s) / 2 = 1 - (1 + s) / 2 by ring]
      exact Complex.digamma_one_sub fun n hn ↦ by
        have := congrArg Complex.im hn; simp at this; linarith
    rw [fAux_def, logDeriv_chi_eq_digamma (hGamma s ht0.ne') (hGamma (1 - s) (by simp; linarith)),
      hrefl]; ring
  have hdig_ge : ∀ z : ℂ, 0 < z.re → s.im / 2 ≤ z.im →
      Real.log (s.im / 2) - 1 / 10 ≤ (Complex.digamma z).re := fun z hzr hzi ↦ by
    have hbd := Complex.norm_digamma_sub_log_le_of_abs_arg_le (δ := Real.pi / 2) (by positivity)
      (by linarith [Real.pi_pos])
      (by rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring]
          exact Complex.abs_arg_le_pi_div_two_iff.mpr hzr.le)
    rw [Real.cos_pi_div_two, sub_zero, one_pow, div_one] at hbd
    have hnorm : s.im / 2 ≤ ‖z‖ := by
      have h1 := Complex.abs_im_le_norm z; rw [abs_of_pos (by linarith)] at h1; linarith
    have hre_diff : |(Complex.digamma z).re - (Complex.log z).re| ≤ 1 / 10 := by
      have h1 := (Complex.abs_re_le_norm (Complex.digamma z - Complex.log z)).trans <|
        hbd.trans (div_le_div_of_nonneg_left (by norm_num) (by linarith) hnorm)
      simp only [sub_re] at h1
      exact h1.trans (by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
    linarith [(abs_le.mp hre_diff).1,
      (by rw [Complex.log_re]; exact Real.log_le_log (by linarith) hnorm :
        Real.log (s.im / 2) ≤ (Complex.log z).re)]
  have hd1 := hdig_ge ((1 + s) / 2) (by simp; linarith) (by simp)
  have hd2 := hdig_ge (s / 2) (by simp; linarith) (by simp)
  have hw_im : 150 ≤ w.im := by
    rw [show w.im = Real.pi * s.im / 2 by simp [w, Complex.mul_im]; ring]
    nlinarith [Real.pi_gt_three]
  have hcot_re : -(1 / 25 : ℝ) ≤ (Complex.cot w).re := by
    have hsin_lb : Real.exp w.im / 4 ≤ ‖Complex.sin w‖ := by
      rw [Complex.sin, norm_div, norm_mul, norm_I, mul_one, show ‖(2 : ℂ)‖ = 2 by norm_num]
      have hdiff : Real.exp w.im - Real.exp (-w.im) ≤
          ‖Complex.exp (-w * I) - Complex.exp (w * I)‖ := by
        simpa [Complex.norm_exp] using norm_sub_norm_le (Complex.exp (-w * I)) (Complex.exp (w * I))
      have hhalf : Real.exp (-w.im) ≤ Real.exp w.im / 2 := by
        rw [Real.exp_neg, le_div_iff₀ zero_lt_two, inv_mul_eq_div, div_le_iff₀ (Real.exp_pos _),
          ← Real.exp_add, show w.im + w.im = 2 * w.im by ring]
        linarith [Real.add_one_le_exp (2 * w.im)]
      linarith
    have hsin_ne : Complex.sin w ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hsin_lb)
    have hnum : Complex.cos w + I * Complex.sin w = Complex.exp (w * I) := by
      rw [Complex.cos, Complex.sin]
      linear_combination (Complex.exp (-w * I) - Complex.exp (w * I)) / 2 * I_mul_I
    have hnorm_add : ‖Complex.cot w + I‖ ≤ 1 / 25 := by
      rw [Complex.cot, div_add' _ _ _ hsin_ne, hnum, norm_div, Complex.norm_exp,
        show (w * I).re = -w.im by simp]
      calc Real.exp (-w.im) / ‖Complex.sin w‖
          ≤ Real.exp (-w.im) / (Real.exp w.im / 4) :=
            div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hsin_lb
        _ = 4 / Real.exp (2 * w.im) := by
            rw [Real.exp_neg, show 2 * w.im = w.im + w.im by ring, Real.exp_add]
            field_simp [(Real.exp_pos w.im).ne']
        _ ≤ 4 / 100 := div_le_div_of_nonneg_left (by norm_num) (by norm_num)
            (by linarith [Real.add_one_le_exp (2 * w.im)])
        _ = 1 / 25 := by norm_num
    have habs := (Complex.abs_re_le_norm (Complex.cot w + I)).trans hnorm_add
    have : (Complex.cot w).re = (Complex.cot w + I).re := by simp
    linarith [(abs_le.mp habs).1]
  have hf_re : (fAux s).re =
      (1 / 4 : ℝ) * (Complex.digamma ((1 + s) / 2)).re +
        (1 / 4 : ℝ) * (Complex.digamma (s / 2)).re +
        (Real.pi / 4) * (Complex.cot w).re - (1 / 2 : ℝ) * Real.log Real.pi := by
    have h := congrArg Complex.re hf_eq
    simpa only [sub_re, add_re, show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; rfl,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      show ((Real.pi : ℂ) / 4) = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul, ofReal_re] using h
  have hlog_ge2 := two_le_log_div_two_pi him
  have hlog_eq : Real.log (s.im / 2) - Real.log Real.pi = Real.log (s.im / (2 * Real.pi)) := by
    rw [Real.log_div ht0.ne' two_ne_zero, Real.log_div ht0.ne' (by positivity),
      Real.log_mul two_ne_zero Real.pi_pos.ne']; ring
  have hcot_bd : -(1 / 25 : ℝ) ≤ (Real.pi / 4) * (Complex.cot w).re := by
    nlinarith [Real.pi_lt_four, Real.pi_pos, hcot_re]
  rw [hf_re]; linarith

private lemma exists_norm_inv_fAux_pow_sub_le :
    ∃ T_f C_f : ℝ, 100 ≤ T_f ∧ 0 < C_f ∧
      ∀ c ∈ Set.Icc (1 : ℝ) 2, ∀ t : ℝ, T_f ≤ t → ∀ k : ℕ, 1 ≤ k →
        fAux ((c : ℂ) + (t : ℂ) * I) ≠ 0 ∧
        ‖(fAux ((c : ℂ) + (t : ℂ) * I) ^ k)⁻¹ -
          (((2 : ℝ) ^ k * (Real.log (t / (2 * Real.pi))) ^ (-(k : ℤ)) : ℝ) : ℂ)‖ ≤
          C_f * (k : ℝ) * (4 / Real.log (t / (2 * Real.pi))) ^ k /
            (t * Real.log (t / (2 * Real.pi))) := by
  obtain ⟨C₀, hC₀_pos, hf_asymp⟩ := exists_norm_fAux_sub_half_log_le
  set T_f : ℝ := max 100 (4 * C₀)
  refine ⟨T_f, 2 * C₀, le_max_left _ _, by positivity, fun c hc t ht k hk ↦ ?_⟩
  have ht100 : 100 ≤ t := (le_max_left _ _).trans ht
  have ht4C : 4 * C₀ ≤ t := (le_max_right _ _).trans ht
  have ht_pos : 0 < t := by linarith
  set s : ℂ := (c : ℂ) + (t : ℂ) * I
  set L : ℝ := Real.log (t / (2 * Real.pi))
  have hL2 : 2 ≤ L := two_le_log_div_two_pi ht100
  have hL_pos : 0 < L := by linarith
  set a : ℂ := (((1 / 2 : ℝ) * L : ℝ) : ℂ)
  have ha_norm : ‖a‖ = L / 2 := by
    dsimp [a]; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; ring
  have ha_ne : a ≠ 0 := norm_pos_iff.mp (by rw [ha_norm]; positivity)
  have hdiff : ‖fAux s - a‖ ≤ C₀ / t := by
    have h1 := hf_asymp s (by rw [show s.re = c by simp [s], abs_of_nonneg (by linarith [hc.1])]
                              exact hc.2)
      (by rw [show s.im = t by simp [s], abs_of_pos ht_pos]; linarith)
    rw [show |s.im| = t by simp [s, abs_of_pos ht_pos]] at h1
    exact h1.trans (div_le_div_of_nonneg_left hC₀_pos.le ht_pos (by linarith))
  have hf_norm_ge : L / 4 ≤ ‖fAux s‖ := by
    have hdq : ‖fAux s - a‖ ≤ L / 4 :=
      hdiff.trans (by rw [div_le_div_iff₀ ht_pos (by norm_num)]; nlinarith)
    have := norm_sub_norm_le a (fAux s); rw [norm_sub_rev] at this; linarith [ha_norm]
  have hf_ne : fAux s ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hf_norm_ge)
  refine ⟨hf_ne, ?_⟩
  set u : ℂ := (fAux s)⁻¹
  set v : ℂ := a⁻¹
  have hv_pow : v ^ k = (((2 : ℝ) ^ k * L ^ (-(k : ℤ)) : ℝ) : ℂ) := by
    dsimp only [v, a]; rw [← Complex.ofReal_inv, ← Complex.ofReal_pow]; congr 1
    rw [mul_inv, one_div, inv_inv, mul_pow, inv_pow, zpow_neg, zpow_natCast]
  have hu_norm : ‖u‖ ≤ 4 / L := by
    dsimp only [u]; rw [norm_inv]
    exact (inv_anti₀ (by positivity) hf_norm_ge).trans_eq (by field_simp [hL_pos.ne'])
  have hv_norm : ‖v‖ ≤ 4 / L := by
    dsimp only [v]; rw [norm_inv, ha_norm, inv_div]
    exact div_le_div_of_nonneg_right (by norm_num) hL_pos.le
  have huv_diff : ‖u - v‖ ≤ 8 * C₀ / (t * L ^ 2) := by
    rw [show u - v = (a - fAux s) / (fAux s * a) by dsimp [u, v]; field_simp [hf_ne, ha_ne],
      norm_div, norm_sub_rev, norm_mul]
    calc ‖fAux s - a‖ / (‖fAux s‖ * ‖a‖)
        ≤ (C₀ / t) / ((L / 4) * (L / 2)) :=
          div_le_div₀ (by positivity) hdiff (by positivity)
            (mul_le_mul hf_norm_ge (by rw [ha_norm]) (by positivity) (norm_nonneg _))
      _ = 8 * C₀ / (t * L ^ 2) := by field_simp [ht_pos.ne', hL_pos.ne']; ring
  have hgeom : (fAux s ^ k)⁻¹ - (((2 : ℝ) ^ k * L ^ (-(k : ℤ)) : ℝ) : ℂ) =
      (∑ j ∈ Finset.range k, u ^ j * v ^ (k - 1 - j)) * (u - v) := by
    rw [← hv_pow, ← inv_pow, geom_sum₂_mul u v k]
  rw [hgeom, norm_mul]
  have hsum_le : ‖∑ j ∈ Finset.range k, u ^ j * v ^ (k - 1 - j)‖ ≤
      (k : ℝ) * (4 / L) ^ (k - 1) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j ∈ Finset.range k, ‖u ^ j * v ^ (k - 1 - j)‖
        ≤ ∑ _j ∈ Finset.range k, (4 / L) ^ (k - 1) := Finset.sum_le_sum fun j hj ↦ by
          have hjk : j ≤ k - 1 := by have := Finset.mem_range.mp hj; omega
          rw [norm_mul, norm_pow, norm_pow]
          calc ‖u‖ ^ j * ‖v‖ ^ (k - 1 - j)
              ≤ (4 / L) ^ j * (4 / L) ^ (k - 1 - j) :=
                mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hu_norm _)
                  (pow_le_pow_left₀ (norm_nonneg _) hv_norm _) (by positivity) (by positivity)
            _ = (4 / L) ^ (k - 1) := by rw [← pow_add]; congr 1; omega
      _ = (k : ℝ) * (4 / L) ^ (k - 1) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc ‖∑ j ∈ Finset.range k, u ^ j * v ^ (k - 1 - j)‖ * ‖u - v‖
      ≤ ((k : ℝ) * (4 / L) ^ (k - 1)) * (8 * C₀ / (t * L ^ 2)) :=
        mul_le_mul hsum_le huv_diff (norm_nonneg _) (by positivity)
    _ = 2 * C₀ * (k : ℝ) * ((4 / L) * (4 / L) ^ (k - 1)) / (t * L) := by
        field_simp [ht_pos.ne', hL_pos.ne']; ring
    _ = 2 * C₀ * (k : ℝ) * (4 / L) ^ k / (t * L) := by rw [← pow_succ', Nat.sub_add_cancel hk]

private lemma norm_chiFactor_contourC_le {Cχ T t : ℝ} (hCχ : 0 < Cχ)
    (hχ : ∀ z : ℂ, -(1 / 2 : ℝ) ≤ z.re → z.re ≤ 3 / 4 →
      ‖RiemannZeta.chiFactor z‖ ≤ Cχ * (1 + |z.im|) ^ (1 / 2 - z.re))
    (hTexp2 : Real.exp 2 ≤ T) (ht4 : 4 ≤ t) (htT : t ≤ T) :
    ‖RiemannZeta.chiFactor (1 - (contourC T : ℂ) - (t : ℂ) * I)‖ ≤
      (Cχ * Real.sqrt 2 * Real.exp 2) * t ^ (1 / 2 : ℝ) := by
  have hT1 : 1 < T := by linarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)]
  have hc1 : 1 < contourC T := one_lt_contourC hT1
  have hc32 : contourC T ≤ 3 / 2 := contourC_le_three_halves hTexp2
  have ht_pos : 0 < t := by linarith
  have hlog2 : 2 ≤ Real.log T :=
    (Real.log_exp 2).symm.trans_le (Real.log_le_log (Real.exp_pos 2) hTexp2)
  set z : ℂ := 1 - (contourC T : ℂ) - (t : ℂ) * I
  have hraw := hχ z (by simp [z]; linarith) (by simp [z]; linarith)
  rw [show |z.im| = t by simp [z, abs_of_pos ht_pos],
    show 1 / 2 - z.re = 1 / 2 + (contourC T - 1) by simp [z]; ring] at hraw
  have hrpow_e : (2 * t) ^ (contourC T - 1) ≤ Real.exp 2 := by
    have hlog_le : Real.log (2 * t) ≤ 2 * Real.log T := by
      have h2t_T2 : 2 * t ≤ T ^ 2 := by nlinarith
      calc Real.log (2 * t) ≤ Real.log (T ^ 2) := Real.log_le_log (by positivity) h2t_T2
        _ = 2 * Real.log T := by rw [Real.log_pow]; norm_num
    rw [contourC_def, add_sub_cancel_left, Real.rpow_def_of_pos (by positivity)]
    exact Real.exp_le_exp.mpr <| (mul_le_mul_of_nonneg_right hlog_le (by positivity)).trans_eq
      (by field_simp [(by linarith : Real.log T ≠ 0)])
  calc ‖RiemannZeta.chiFactor z‖
      ≤ Cχ * (1 + t) ^ (1 / 2 + (contourC T - 1)) := hraw
    _ ≤ Cχ * ((2 * t) ^ (1 / 2 : ℝ) * (2 * t) ^ (contourC T - 1)) :=
        mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow (by positivity) (by linarith)
          (by linarith)).trans_eq (Real.rpow_add (by positivity) _ _)) hCχ.le
    _ ≤ Cχ * (Real.sqrt 2 * t ^ (1 / 2 : ℝ) * Real.exp 2) := by
        rw [Real.mul_rpow zero_le_two ht_pos.le, ← Real.sqrt_eq_rpow]; gcongr
    _ = (Cχ * Real.sqrt 2 * Real.exp 2) * t ^ (1 / 2 : ℝ) := by ring

private lemma exists_intJkFrom_sub_logPow_le :
    ∃ T_f C_rep M_L : ℝ, 100 ≤ T_f ∧ 0 < C_rep ∧ 1 ≤ M_L ∧
      ∀ k : ℕ, 1 ≤ k → ∀ T₀ T : ℝ, T_f ≤ T₀ → T₀ ≤ T →
        ‖intJkFrom k T₀ T -
          ((2 : ℝ) ^ k : ℂ) * ((1 / (2 * Real.pi : ℂ)) *
            ∫ t in T₀..T,
              RiemannZeta.chiFactor (1 - (contourC T : ℂ) - (t : ℂ) * I) *
                (((Real.log (t / (2 * Real.pi))) ^ (-(k : ℤ)) : ℝ) : ℂ) *
                (∑' m : ℕ, LSeries.term (fun n ↦ ((aCoeff k * divisorCount) n : ℂ))
                  ((contourC T : ℂ) + (t : ℂ) * I) m))‖ ≤
        C_rep * (k : ℝ) * (4 * M_L / Real.log (T₀ / (2 * Real.pi))) ^ k *
          (Real.log T) ^ (k + 3) * T ^ (1 / 2 : ℝ) := by
  obtain ⟨T_f, C_f, hTf100, hCf_pos, hf_bd⟩ := exists_norm_inv_fAux_pow_sub_le
  obtain ⟨C_L, M_L, hCL1, hML1, hL_bd⟩ := exists_LSeries_aCoeff_mul_divisorCount_le
  obtain ⟨Cχ, hCχ_pos, hχ_bd⟩ := RiemannZeta.exists_norm_chiFactor_le
  set C_rep : ℝ := (2 * Real.pi)⁻¹ * 2 * C_f * (Cχ * Real.sqrt 2 * Real.exp 2) * C_L
  refine ⟨T_f, C_rep, M_L, hTf100, by dsimp [C_rep]; positivity, hML1,
    fun k hk T₀ T hT₀ hT₀T ↦ ?_⟩
  have hT₀_100 : 100 ≤ T₀ := hTf100.trans hT₀
  have hTexp2 : Real.exp 2 ≤ T := exp_two_le_nine.trans (by linarith)
  have hT₀_pos : 0 < T₀ := by linarith
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  set c : ℝ := contourC T
  have hc1 : 1 < c := one_lt_contourC (by linarith)
  have hc_Icc : c ∈ Set.Icc (1 : ℝ) 2 :=
    ⟨hc1.le, contourC_le_two ((Real.exp_le_exp.mpr one_le_two).trans hTexp2)⟩
  have hL_vert := (LSeries_contourC_bounds hML1 hL_bd hk hTexp2).2
  have hL_sum : LSeriesSummable (fun n ↦ ((aCoeff k * divisorCount) n : ℂ)) (c : ℂ) :=
    LSeriesSummable_aCoeff_mul_divisorCount k (by simpa using hc1)
  set F₁ : ℝ → ℂ := fun t ↦
    (fAux ((c : ℂ) + (t : ℂ) * I) ^ k)⁻¹ *
      RiemannZeta.chiFactor (1 - (c : ℂ) - (t : ℂ) * I) *
      (∑' m : ℕ, LSeries.term (fun n ↦ ((aCoeff k * divisorCount) n : ℂ))
        ((c : ℂ) + (t : ℂ) * I) m)
  set F₂ : ℝ → ℂ := fun t ↦
    (((2 : ℝ) ^ k * (Real.log (t / (2 * Real.pi))) ^ (-(k : ℤ)) : ℝ) : ℂ) *
      RiemannZeta.chiFactor (1 - (c : ℂ) - (t : ℂ) * I) *
      (∑' m : ℕ, LSeries.term (fun n ↦ ((aCoeff k * divisorCount) n : ℂ))
        ((c : ℂ) + (t : ℂ) * I) m)
  have hint_eq₁ : intJkFrom k T₀ T = (1 / (2 * Real.pi : ℂ)) * ∫ t in T₀..T, F₁ t := by
    rw [intJkFrom_def]; congr 1
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    set s : ℂ := (c : ℂ) + (t : ℂ) * I
    have hs_re : 1 < s.re := by simp [s, hc1]
    have hχ_eq : chi (1 - s) = RiemannZeta.chiFactor (1 - (c : ℂ) - (t : ℂ) * I) := by
      rw [chi_eq_RiemannZeta_chiFactor (by simp [s]; linarith)]; congr 1; dsimp [s]; ring
    have hL_eq : LSeries (fun n ↦ (aCoeff k n : ℂ)) s * riemannZeta s ^ 2 =
        ∑' m : ℕ, LSeries.term (fun n ↦ ((aCoeff k * divisorCount) n : ℂ)) s m := by
      change _ = LSeries (fun n ↦ ((aCoeff k * divisorCount) n : ℂ)) s
      rw [LSeries_aCoeff hk hs_re, LSeries_aCoeff_mul_divisorCount hk hs_re]
    dsimp only [F₁, c]; rw [hχ_eq, ← hL_eq]; ring
  have hint_eq₂ :
      ((2 : ℝ) ^ k : ℂ) * ((1 / (2 * Real.pi : ℂ)) *
        ∫ t in T₀..T, RiemannZeta.chiFactor (1 - (c : ℂ) - (t : ℂ) * I) *
            (((Real.log (t / (2 * Real.pi))) ^ (-(k : ℤ)) : ℝ) : ℂ) *
            (∑' m : ℕ, LSeries.term (fun n ↦ ((aCoeff k * divisorCount) n : ℂ))
              ((c : ℂ) + (t : ℂ) * I) m)) =
        (1 / (2 * Real.pi : ℂ)) * ∫ t in T₀..T, F₂ t := by
    rw [mul_left_comm, ← intervalIntegral.integral_const_mul]; congr 1
    exact intervalIntegral.integral_congr fun t _ ↦ by dsimp only [F₂]; push_cast; ring
  have hlogT₀_ge2 : 2 ≤ Real.log (T₀ / (2 * Real.pi)) := two_le_log_div_two_pi hT₀_100
  have hlogT₀_pos : 0 < Real.log (T₀ / (2 * Real.pi)) := by linarith
  have hF₁_cont : ContinuousOn F₁ (Set.Icc T₀ T) :=
    ((((continuousOn_fAux_vertical hT₀_pos).pow k).inv₀ fun t ht ↦
      pow_ne_zero k (hf_bd c hc_Icc t (hT₀.trans ht.1) k hk).1).mul
      (continuous_chiFactor_vertical (by linarith)).continuousOn).mul
      (continuous_LSeries_vertical hL_sum).continuousOn
  have hF₂_cont : ContinuousOn F₂ (Set.Icc T₀ T) := by
    have hlg : ContinuousOn (fun t : ℝ ↦ Real.log (t / (2 * Real.pi))) (Set.Icc T₀ T) :=
      (continuousOn_id.div_const _).log fun t ht ↦ (div_pos (hT₀_pos.trans_le ht.1) h2pi_pos).ne'
    have hzp : ContinuousOn
        (fun t : ℝ ↦ (((2 : ℝ) ^ k * (Real.log (t / (2 * Real.pi))) ^ (-(k : ℤ)) : ℝ) : ℂ))
        (Set.Icc T₀ T) :=
      Complex.continuous_ofReal.comp_continuousOn <| continuousOn_const.mul <|
        hlg.zpow₀ _ fun t ht ↦ Or.inl <| by
          have := Real.log_le_log (div_pos hT₀_pos h2pi_pos)
            (div_le_div_of_nonneg_right ht.1 h2pi_pos.le)
          linarith
    exact (hzp.mul (continuous_chiFactor_vertical (by linarith)).continuousOn).mul
      (continuous_LSeries_vertical hL_sum).continuousOn
  rw [hint_eq₁, hint_eq₂, ← mul_sub,
    ← intervalIntegral.integral_sub (hF₁_cont.intervalIntegrable_of_Icc hT₀T)
      (hF₂_cont.intervalIntegrable_of_Icc hT₀T),
    norm_mul, show ‖(1 : ℂ) / (2 * Real.pi : ℂ)‖ = (2 * Real.pi)⁻¹ by
      rw [one_div, norm_inv, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]]
  have hlogT_pos : 0 < Real.log T := by
    linarith [(Real.log_exp 2).symm.trans_le (Real.log_le_log (Real.exp_pos 2) hTexp2)]
  set K_int : ℝ := C_f * (k : ℝ) * (4 / Real.log (T₀ / (2 * Real.pi))) ^ k *
      (Cχ * Real.sqrt 2 * Real.exp 2) * (C_L * M_L ^ k * (Real.log T) ^ (k + 3))
  have hpt : ∀ t ∈ Set.Icc T₀ T, ‖F₁ t - F₂ t‖ ≤ K_int * t ^ (-(1 / 2 : ℝ)) := fun t ht ↦ by
    have ht_pos : 0 < t := hT₀_pos.trans_le ht.1
    have hlog_ge : Real.log (T₀ / (2 * Real.pi)) ≤ Real.log (t / (2 * Real.pi)) :=
      Real.log_le_log (div_pos hT₀_pos h2pi_pos) (div_le_div_of_nonneg_right ht.1 h2pi_pos.le)
    have hlog_t_pos : 0 < Real.log (t / (2 * Real.pi)) := hlogT₀_pos.trans_le hlog_ge
    have h1' : ‖(fAux ((c : ℂ) + (t : ℂ) * I) ^ k)⁻¹ -
        (((2 : ℝ) ^ k * (Real.log (t / (2 * Real.pi))) ^ (-(k : ℤ)) : ℝ) : ℂ)‖ ≤
        C_f * (k : ℝ) * (4 / Real.log (T₀ / (2 * Real.pi))) ^ k / t := by
      refine (hf_bd c hc_Icc t (hT₀.trans ht.1) k hk).2.trans ?_
      have hpow_le : (4 / Real.log (t / (2 * Real.pi))) ^ k ≤
          (4 / Real.log (T₀ / (2 * Real.pi))) ^ k :=
        pow_le_pow_left₀ (by positivity)
          (div_le_div_of_nonneg_left (by norm_num) hlogT₀_pos hlog_ge) k
      calc _ ≤ C_f * (k : ℝ) * (4 / Real.log (T₀ / (2 * Real.pi))) ^ k /
              (t * Real.log (t / (2 * Real.pi))) := by gcongr
        _ ≤ C_f * (k : ℝ) * (4 / Real.log (T₀ / (2 * Real.pi))) ^ k / t :=
            div_le_div_of_nonneg_left (by positivity) ht_pos
              (le_mul_of_one_le_right ht_pos.le (by linarith))
    have h2 := norm_chiFactor_contourC_le hCχ_pos hχ_bd hTexp2 (by linarith [ht.1]) ht.2
    rw [show F₁ t - F₂ t = ((fAux ((c : ℂ) + (t : ℂ) * I) ^ k)⁻¹ -
          (((2 : ℝ) ^ k * (Real.log (t / (2 * Real.pi))) ^ (-(k : ℤ)) : ℝ) : ℂ)) *
        RiemannZeta.chiFactor (1 - (c : ℂ) - (t : ℂ) * I) *
        (∑' m : ℕ, LSeries.term (fun n ↦ ((aCoeff k * divisorCount) n : ℂ))
          ((c : ℂ) + (t : ℂ) * I) m) by dsimp only [F₁, F₂]; ring,
      norm_mul, norm_mul]
    have htrpow : t ^ (1 / 2 : ℝ) / t = t ^ (-(1 / 2 : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add ht_pos]; norm_num
    exact (mul_le_mul (mul_le_mul h1' h2 (norm_nonneg _) (by positivity)) (hL_vert t)
      (norm_nonneg _) (by positivity)).trans_eq (by rw [← htrpow]; dsimp [K_int]; ring)
  have hrpow_int : IntervalIntegrable (fun t : ℝ ↦ K_int * t ^ (-(1 / 2 : ℝ))) volume T₀ T := by
    have hcont : ContinuousOn (fun t : ℝ ↦ K_int * t ^ (-(1 / 2 : ℝ))) (Set.Icc T₀ T) :=
      continuousOn_const.mul (continuousOn_id.rpow_const fun t ht ↦
        Or.inl (hT₀_pos.trans_le ht.1).ne')
    exact hcont.intervalIntegrable_of_Icc hT₀T
  have hint_le : ‖∫ t in T₀..T, F₁ t - F₂ t‖ ≤ 2 * K_int * T ^ (1 / 2 : ℝ) := by
    refine (intervalIntegral.norm_integral_le_integral_norm hT₀T).trans ?_
    refine (intervalIntegral.integral_mono_on hT₀T
      ((hF₁_cont.sub hF₂_cont).intervalIntegrable_of_Icc hT₀T).norm hrpow_int hpt).trans ?_
    rw [intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)))]
    norm_num; have hK_nn : 0 ≤ K_int := by dsimp [K_int]; positivity
    nlinarith [Real.rpow_nonneg hT₀_pos.le (1 / 2 : ℝ)]
  refine (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq ?_
  dsimp only [C_rep, K_int]
  rw [show 4 * M_L / Real.log (T₀ / (2 * Real.pi)) =
      (4 / Real.log (T₀ / (2 * Real.pi))) * M_L by ring, mul_pow]; ring

private lemma exists_intJkFrom_sub_discreteJkFrom_le {δ : ℝ} (hδ : 0 < δ) :
    ∃ T_f C_u M_u : ℝ, 100 ≤ T_f ∧ 0 < C_u ∧ 1 ≤ M_u ∧
      ∀ k : ℕ, 1 ≤ k → ∀ T₀ T : ℝ, T_f ≤ T₀ → T₀ ≤ T →
        ‖intJkFrom k T₀ T -
          (discreteJkFrom k (T₀ / (2 * Real.pi)) (T / (2 * Real.pi)) : ℂ)‖ ≤
        C_u * (M_u * Real.log T / Real.log (T₀ / (2 * Real.pi))) ^ k *
          ((Real.log T) ^ 3 * T ^ (1 / 2 : ℝ) +
            Real.log T * T ^ δ * (T₀ + Real.sqrt T * (1 + Real.log T))) := by
  obtain ⟨T_f, C_rep, M_L, hTf100, hCrep_pos, hML1, hrep⟩ := exists_intJkFrom_sub_logPow_le
  obtain ⟨C_sp, hCsp_pos, hsp⟩ := exists_stationaryPhase_negPow_uniform_r
  obtain ⟨C_L, M_L', hCL1, hML1', hL_bd⟩ := exists_LSeries_aCoeff_mul_divisorCount_le
  obtain ⟨C_d, hCd_pos, hd_bd⟩ := exists_divisorCount_le_rpow hδ
  set M_u : ℝ := 8 * max M_L M_L'
  set C_u : ℝ := C_rep + C_sp * (C_L * Real.exp 1 + C_d)
  refine ⟨T_f, C_u, M_u, hTf100, by dsimp [C_u]; positivity,
    by dsimp [M_u]; linarith [le_max_left M_L M_L'], fun k hk T₀ T hT₀ hT₀T ↦ ?_⟩
  have hT₀_100 : 100 ≤ T₀ := hTf100.trans hT₀
  have hTexp2 : Real.exp 2 ≤ T := exp_two_le_nine.trans (by linarith)
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hT_pos : 0 < T := by linarith
  have hlogT_ge2 : 2 ≤ Real.log T :=
    (Real.log_exp 2).symm.trans_le (Real.log_le_log (Real.exp_pos 2) hTexp2)
  have hlogT₀_pos : 0 < Real.log (T₀ / (2 * Real.pi)) := by linarith [two_le_log_div_two_pi hT₀_100]
  set c : ℝ := contourC T
  have hc1 : 1 < c := one_lt_contourC (by linarith)
  have hc_Ioc : c ∈ Set.Ioc (1 : ℝ) 2 :=
    ⟨hc1, contourC_le_two ((Real.exp_le_exp.mpr one_le_two).trans hTexp2)⟩
  set b : ℕ → ℂ := fun n ↦ ((aCoeff k * divisorCount) n : ℂ)
  have hsum : LSeriesSummable b (c : ℂ) :=
    LSeriesSummable_aCoeff_mul_divisorCount k (by simpa using hc1)
  set B_max : ℝ := C_d * (Real.log T) ^ (k + 1) * T ^ δ
  have hbm : ∀ m ∈ Finset.Icc 1 ⌊T / Real.pi⌋₊, ‖b m‖ ≤ B_max := fun m hm ↦ by
    rcases Finset.mem_Icc.mp hm with ⟨hm1, hmN⟩
    have hm_le_T : (m : ℝ) ≤ T :=
      ((Nat.le_floor_iff (div_nonneg hT_pos.le Real.pi_pos.le)).mp hmN).trans
        (div_le_self hT_pos.le (by linarith [Real.pi_gt_three]))
    dsimp only [b, B_max]
    rw [Complex.norm_real, Real.norm_of_nonneg (aCoeff_mul_divisorCount_nonneg k m)]
    calc (aCoeff k * divisorCount) m
        ≤ (Real.log m) ^ (k + 1) * divisorCount m := aCoeff_mul_divisorCount_le k m
      _ ≤ (Real.log T) ^ (k + 1) * (C_d * (m : ℝ) ^ δ) :=
          mul_le_mul (pow_le_pow_left₀ (Real.log_natCast_nonneg m)
            (Real.log_le_log (Nat.cast_pos.mpr hm1) hm_le_T) _)
            (hd_bd m hm1) (divisorCount_nonneg m) (by positivity)
      _ ≤ (Real.log T) ^ (k + 1) * (C_d * T ^ δ) := by gcongr
      _ = C_d * (Real.log T) ^ (k + 1) * T ^ δ := by ring
  have hsp_k := hsp k T₀ T (by nlinarith [Real.pi_lt_four]) hT₀T c hc_Ioc b hsum B_max
    (by dsimp [B_max]; positivity) hbm
  have hdisc_eq : (discreteJkFrom k (T₀ / (2 * Real.pi)) (T / (2 * Real.pi)) : ℂ) =
      ((2 : ℝ) ^ k : ℂ) * ∑ m ∈ Finset.Ioc ⌊T₀ / (2 * Real.pi)⌋₊ ⌊T / (2 * Real.pi)⌋₊,
        b m * (((Real.log (m : ℝ)) ^ (-(k : ℤ)) : ℝ) : ℂ) := by
    rw [discreteJkFrom_def, max_eq_right (Nat.le_floor (by
      rw [Nat.cast_one, one_le_div h2pi_pos]; nlinarith [Real.pi_lt_four]))]
    simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sum]
    congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp only [b]; rw [← Complex.ofReal_mul, zpow_neg, zpow_natCast, div_eq_mul_inv]
  set I_log : ℂ := ((2 : ℝ) ^ k : ℂ) * ((1 / (2 * Real.pi : ℂ)) *
    ∫ t in T₀..T, RiemannZeta.chiFactor (1 - (c : ℂ) - (t : ℂ) * I) *
      (((Real.log (t / (2 * Real.pi))) ^ (-(k : ℤ)) : ℝ) : ℂ) *
      (∑' m : ℕ, LSeries.term b ((c : ℂ) + (t : ℂ) * I) m))
  have hstep1 : ‖intJkFrom k T₀ T - I_log‖ ≤
      C_rep * (M_u * Real.log T / Real.log (T₀ / (2 * Real.pi))) ^ k *
        ((Real.log T) ^ 3 * T ^ (1 / 2 : ℝ)) := by
    have hk_le : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
    have hbase : 8 * M_L ≤ M_u := by dsimp [M_u]; linarith [le_max_left M_L M_L']
    calc ‖intJkFrom k T₀ T - I_log‖
        ≤ C_rep * (k : ℝ) * (4 * M_L / Real.log (T₀ / (2 * Real.pi))) ^ k *
            (Real.log T) ^ (k + 3) * T ^ (1 / 2 : ℝ) := hrep k hk T₀ T hT₀ hT₀T
      _ ≤ C_rep * (2 : ℝ) ^ k * (4 * M_L / Real.log (T₀ / (2 * Real.pi))) ^ k *
            (Real.log T) ^ (k + 3) * T ^ (1 / 2 : ℝ) := by gcongr
      _ = C_rep * (8 * M_L * Real.log T / Real.log (T₀ / (2 * Real.pi))) ^ k *
            ((Real.log T) ^ 3 * T ^ (1 / 2 : ℝ)) := by
          rw [pow_add, show 8 * M_L * Real.log T / Real.log (T₀ / (2 * Real.pi)) =
              2 * (4 * M_L / Real.log (T₀ / (2 * Real.pi))) * Real.log T by ring,
            mul_pow, mul_pow]; ring
      _ ≤ _ := by gcongr
  have hL_bd' := (LSeries_contourC_bounds hML1' hL_bd hk hTexp2).1
  have hrpow_T : (T / (2 * Real.pi)) ^ (c - 1 / 2) ≤ T ^ (1 / 2 : ℝ) * Real.exp 1 := by
    have hX1 : 1 ≤ T / (2 * Real.pi) := by rw [one_le_div h2pi_pos]; nlinarith [Real.pi_lt_four]
    have hXT : T / (2 * Real.pi) ≤ T := div_le_self hT_pos.le (by linarith [Real.pi_gt_three])
    rw [show (T / (2 * Real.pi)) ^ (c - 1 / 2) =
        (T / (2 * Real.pi)) ^ (1 / 2 : ℝ) * (T / (2 * Real.pi)) ^ (c - 1) by
      rw [← Real.rpow_add (by positivity)]; congr 1; ring]
    exact mul_le_mul (Real.rpow_le_rpow (by positivity) hXT (by norm_num))
      (rpow_contourC_sub_one_le ((Real.exp_le_exp.mpr one_le_two).trans hTexp2) hX1 hXT)
      (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hT_pos.le _)
  have hstep2 : ‖I_log - (discreteJkFrom k (T₀ / (2 * Real.pi)) (T / (2 * Real.pi)) : ℂ)‖ ≤
      C_sp * (C_L * Real.exp 1 + C_d) * (M_u * Real.log T / Real.log (T₀ / (2 * Real.pi))) ^ k *
        ((Real.log T) ^ 3 * T ^ (1 / 2 : ℝ) +
          Real.log T * T ^ δ * (T₀ + Real.sqrt T * (1 + Real.log T))) := by
    rw [hdisc_eq]; dsimp only [I_log]
    rw [← mul_sub, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg zero_le_two]
    have hpow_comb : (2 : ℝ) ^ k * (Real.log (T₀ / (2 * Real.pi))) ^ (-(k : ℤ)) =
        (2 / Real.log (T₀ / (2 * Real.pi))) ^ k := by
      rw [zpow_neg, zpow_natCast, div_pow, ← div_eq_mul_inv]
    have h2M : 2 * M_L' ≤ M_u := by dsimp [M_u]; linarith [le_max_right M_L M_L']
    have h2_le_Mu : 2 ≤ M_u := by dsimp [M_u]; linarith [le_max_left M_L M_L']
    have hrem1 : (2 / Real.log (T₀ / (2 * Real.pi))) ^ k *
        ((∑' m : ℕ, ‖LSeries.term b (c : ℂ) m‖) * (T / (2 * Real.pi)) ^ (c - 1 / 2)) ≤
        C_L * Real.exp 1 * (M_u * Real.log T / Real.log (T₀ / (2 * Real.pi))) ^ k *
          ((Real.log T) ^ 3 * T ^ (1 / 2 : ℝ)) := by
      calc _ ≤ (2 / Real.log (T₀ / (2 * Real.pi))) ^ k *
              ((C_L * M_L' ^ k * (Real.log T) ^ (k + 3)) * (T ^ (1 / 2 : ℝ) * Real.exp 1)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hL_bd' hrpow_T
              (Real.rpow_nonneg (by positivity) _) (by positivity)) (by positivity)
        _ = C_L * Real.exp 1 * (2 * M_L' * Real.log T / Real.log (T₀ / (2 * Real.pi))) ^ k *
              ((Real.log T) ^ 3 * T ^ (1 / 2 : ℝ)) := by
            rw [pow_add, show 2 * M_L' * Real.log T / Real.log (T₀ / (2 * Real.pi)) =
                (2 / Real.log (T₀ / (2 * Real.pi))) * M_L' * Real.log T by ring,
              mul_pow, mul_pow]; ring
        _ ≤ _ := by gcongr
    have hrem2 : (2 / Real.log (T₀ / (2 * Real.pi))) ^ k *
        (B_max * (T₀ + Real.sqrt T * (1 + Real.log T))) ≤
        C_d * (M_u * Real.log T / Real.log (T₀ / (2 * Real.pi))) ^ k *
          (Real.log T * T ^ δ * (T₀ + Real.sqrt T * (1 + Real.log T))) := by
      calc _ = C_d * (2 * Real.log T / Real.log (T₀ / (2 * Real.pi))) ^ k *
              (Real.log T * T ^ δ * (T₀ + Real.sqrt T * (1 + Real.log T))) := by
            dsimp only [B_max]; rw [pow_succ, show 2 * Real.log T / Real.log (T₀ / (2 * Real.pi)) =
                (2 / Real.log (T₀ / (2 * Real.pi))) * Real.log T by ring, mul_pow]; ring
        _ ≤ _ := by gcongr
    have hA_nn : 0 ≤ (Real.log T) ^ 3 * T ^ (1 / 2 : ℝ) := by positivity
    have hB_nn : 0 ≤ Real.log T * T ^ δ * (T₀ + Real.sqrt T * (1 + Real.log T)) := by positivity
    have hP_nn : 0 ≤ (M_u * Real.log T / Real.log (T₀ / (2 * Real.pi))) ^ k := by positivity
    have hsp_mul := mul_le_mul_of_nonneg_left hsp_k (pow_nonneg zero_le_two k)
    rw [← mul_assoc, mul_left_comm ((2 : ℝ) ^ k) C_sp, hpow_comb, mul_assoc C_sp,
      mul_add ((2 / Real.log (T₀ / (2 * Real.pi))) ^ k)] at hsp_mul
    have hcomb := mul_le_mul_of_nonneg_left (add_le_add hrem1 hrem2) hCsp_pos.le
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hCsp_pos.le
        (by positivity : 0 ≤ C_L * Real.exp 1)) hP_nn) hB_nn,
      mul_nonneg (mul_nonneg (mul_nonneg hCsp_pos.le hCd_pos.le) hP_nn) hA_nn]
  have htri : ‖intJkFrom k T₀ T - (discreteJkFrom k (T₀ / (2 * Real.pi)) (T / (2 * Real.pi)) : ℂ)‖ ≤
      ‖intJkFrom k T₀ T - I_log‖ +
        ‖I_log - (discreteJkFrom k (T₀ / (2 * Real.pi)) (T / (2 * Real.pi)) : ℂ)‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (intJkFrom k T₀ T - I_log)
      (I_log - (discreteJkFrom k (T₀ / (2 * Real.pi)) (T / (2 * Real.pi)) : ℂ))
  have hB_nn : 0 ≤ Real.log T * T ^ δ * (T₀ + Real.sqrt T * (1 + Real.log T)) := by positivity
  have hP_nn : 0 ≤ (M_u * Real.log T / Real.log (T₀ / (2 * Real.pi))) ^ k := by positivity
  dsimp only [C_u]; nlinarith [mul_nonneg (mul_nonneg hCrep_pos.le hP_nn) hB_nn]

/-! ### Section 4: Lemma `\label{lem:JkStationary}` and Uniform Summed Quarter-Cutoff Theorem -/

/-- Double-sum representation of `discreteJk k X` matching Lemma `\ref{lem:JkStationary}`:
`discreteJk k X = 2 ^ k * ∑_{n * m ≤ ⌊X⌋₊} a_k(n) * d(m) / (log (n * m)) ^ k`, where the
`n * m = 1` term vanishes since `aCoeff k 1 = 0`. -/
theorem discreteJk_eq_double_sum (k : ℕ) (X : ℝ) :
    discreteJk k X =
      2 ^ k *
        ∑ p ∈ ((Finset.Icc 1 ⌊X⌋₊) ×ˢ (Finset.Icc 1 ⌊X⌋₊)).filter (fun p ↦ p.1 * p.2 ≤ ⌊X⌋₊),
          aCoeff k p.1 * divisorCount p.2 / (Real.log ((p.1 : ℝ) * (p.2 : ℝ))) ^ k := by
  rw [discreteJk_def]; congr 1
  set N : ℕ := ⌊X⌋₊
  set S : Finset (ℕ × ℕ) :=
    ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter fun p ↦ p.1 * p.2 ≤ N
  have h1 : ∑ n ∈ Finset.Icc 2 N, (aCoeff k * divisorCount) n / (Real.log n) ^ k =
      ∑ n ∈ Finset.Icc 1 N, (aCoeff k * divisorCount) n / (Real.log n) ^ k := by
    rcases eq_or_ne N 0 with hN | hN
    · simp [hN]
    · refine Finset.sum_subset (Finset.Icc_subset_Icc_left (by norm_num)) fun n hn1 hn2 ↦ ?_
      rw [Finset.mem_Icc] at hn1 hn2
      have : n = 1 := by omega
      subst this; rw [aCoeff_mul_divisorCount_apply_one, zero_div]
  rw [h1]
  have hmaps : ∀ p ∈ S, p.1 * p.2 ∈ Finset.Icc 1 N := fun p hp ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hp.1.1.1 hp.1.2.1, hp.2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
  have hfiber : S.filter (fun p ↦ p.1 * p.2 = n) = n.divisorsAntidiagonal := by
    ext p
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      Nat.mem_divisorsAntidiagonal]
    refine ⟨fun ⟨_, hmul⟩ ↦ ⟨hmul, by omega⟩, fun ⟨hmul, _⟩ ↦ ?_⟩
    have hp1 : 0 < p.1 := Nat.pos_of_mul_pos_right (hmul.symm ▸ hn1)
    have hp2 : 0 < p.2 := Nat.pos_of_mul_pos_left (hmul.symm ▸ hn1)
    exact ⟨⟨⟨⟨hp1, (Nat.le_mul_of_pos_right p.1 hp2).trans (by omega)⟩,
      ⟨hp2, (Nat.le_mul_of_pos_left p.2 hp1).trans (by omega)⟩⟩, by omega⟩, hmul⟩
  rw [hfiber, ArithmeticFunction.mul_apply, Finset.sum_div]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [show (p.1 : ℝ) * (p.2 : ℝ) = (n : ℝ) by exact_mod_cast (Nat.mem_divisorsAntidiagonal.mp hp).1]

private lemma eventually_log_pow_le_rpow (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ T : ℝ in atTop, (Real.log T) ^ m ≤ T ^ δ := by
  have ho : (fun T : ℝ ↦ (Real.log T) ^ m) =o[atTop] fun T : ℝ ↦ T ^ δ := by
    simpa only [Real.rpow_natCast] using isLittleO_log_rpow_rpow_atTop (m : ℝ) hδ
  filter_upwards [ho.bound zero_lt_one, eventually_gt_atTop (1 : ℝ)] with T hT hT1
  rw [one_mul, Real.norm_of_nonneg (pow_nonneg (Real.log_nonneg hT1.le) _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hT
  exact hT

private lemma stationary_bracket_le {T T₀ A δ : ℝ} (hT1 : 1 ≤ T) (hlog2 : 2 ≤ Real.log T)
    (hδ : 0 < δ) (hA : 0 ≤ A) (hT₀ : T₀ ≤ A * T ^ (1 / 2 : ℝ)) :
    (Real.log T) ^ 3 * T ^ (1 / 2 : ℝ) +
      Real.log T * T ^ δ * (T₀ + Real.sqrt T * (1 + Real.log T)) ≤
      (A + 3) * (Real.log T) ^ 3 * T ^ ((1 / 2 : ℝ) + δ) := by
  have hT_pos : 0 < T := by linarith
  have hlog_pos : 0 < Real.log T := by linarith
  have hlog13 : Real.log T ≤ (Real.log T) ^ 3 :=
    (pow_one _).symm.trans_le (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hlog23 : (Real.log T) ^ 2 ≤ (Real.log T) ^ 3 :=
    pow_le_pow_right₀ (by linarith) (by norm_num)
  rw [Real.rpow_add hT_pos, Real.sqrt_eq_rpow, mul_add (Real.log T * T ^ δ)]
  have h1 : (Real.log T) ^ 3 * T ^ (1 / 2 : ℝ) ≤
      (Real.log T) ^ 3 * (T ^ (1 / 2 : ℝ) * T ^ δ) := by
    rw [← mul_assoc]; exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hT1 hδ.le)
  have h2 : Real.log T * T ^ δ * T₀ ≤
      A * (Real.log T) ^ 3 * (T ^ (1 / 2 : ℝ) * T ^ δ) := by
    calc Real.log T * T ^ δ * T₀
        ≤ Real.log T * T ^ δ * (A * T ^ (1 / 2 : ℝ)) := by gcongr
      _ = A * Real.log T * (T ^ (1 / 2 : ℝ) * T ^ δ) := by ring
      _ ≤ A * (Real.log T) ^ 3 * (T ^ (1 / 2 : ℝ) * T ^ δ) := by gcongr
  have h3 : Real.log T * T ^ δ * (T ^ (1 / 2 : ℝ) * (1 + Real.log T)) ≤
      2 * (Real.log T) ^ 3 * (T ^ (1 / 2 : ℝ) * T ^ δ) := by
    calc Real.log T * T ^ δ * (T ^ (1 / 2 : ℝ) * (1 + Real.log T))
        ≤ Real.log T * T ^ δ * (T ^ (1 / 2 : ℝ) * (2 * Real.log T)) := by gcongr; linarith
      _ = 2 * (Real.log T) ^ 2 * (T ^ (1 / 2 : ℝ) * T ^ δ) := by ring
      _ ≤ 2 * (Real.log T) ^ 3 * (T ^ (1 / 2 : ℝ) * T ^ δ) := by gcongr
  linarith [show (A + 3) * (Real.log T) ^ 3 * (T ^ (1 / 2 : ℝ) * T ^ δ) =
      (Real.log T) ^ 3 * (T ^ (1 / 2 : ℝ) * T ^ δ) +
      A * (Real.log T) ^ 3 * (T ^ (1 / 2 : ℝ) * T ^ δ) +
      2 * (Real.log T) ^ 3 * (T ^ (1 / 2 : ℝ) * T ^ δ) by ring]

/-- **Lemma `\label{lem:JkStationary}`**: for every `k ≥ 1` and `ε > 0`,
`intJk k T - discreteJk k (T / (2 * π)) = O(T ^ (1 / 2 + ε))` as `T → ∞`. -/
theorem intJk_sub_discreteJk_isBigO {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    (fun T : ℝ ↦ intJk k T - (discreteJk k (T / (2 * Real.pi)) : ℂ))
      =O[atTop] fun T : ℝ ↦ T ^ ((1 / 2 : ℝ) + ε) := by
  set δ : ℝ := ε / 4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨T_f, C_u, M_u, hTf100, hCu_pos, hMu1, hmain⟩ :=
    exists_intJkFrom_sub_discreteJkFrom_le hδ
  obtain ⟨C_L, M_L, hCL1, hML1, hL_bd⟩ := exists_LSeries_aCoeff_mul_divisorCount_le
  obtain ⟨Cχ, hCχ_pos, hχ_bd⟩ := RiemannZeta.exists_norm_chiFactor_le
  have hlogTf_pos : 0 < Real.log (T_f / (2 * Real.pi)) := by linarith [two_le_log_div_two_pi hTf100]
  set K_low : ℝ := (2 * Real.pi)⁻¹ * (2 : ℝ) ^ k * (Cχ * Real.sqrt 2 * Real.exp 2) *
    T_f ^ (1 / 2 : ℝ) * (C_L * M_L ^ k) * (T_f - 100)
  set K_main : ℝ := C_u * (M_u / Real.log (T_f / (2 * Real.pi))) ^ k * (T_f + 3)
  set K_const : ℝ := discreteJk k (T_f / (2 * Real.pi))
  refine IsBigO.of_bound (K_low + K_main + K_const) ?_
  filter_upwards [eventually_log_pow_le_rpow (k + 3) hδ,
    eventually_ge_atTop (max T_f (Real.exp 2))] with T hlog_bd hT_ge
  have hTfT : T_f ≤ T := (le_max_left _ _).trans hT_ge
  have hTexp2 : Real.exp 2 ≤ T := (le_max_right _ _).trans hT_ge
  have hT_pos : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hlogT_ge2 : 2 ≤ Real.log T :=
    (Real.log_exp 2).symm.trans_le (Real.log_le_log (Real.exp_pos 2) hTexp2)
  set c : ℝ := contourC T
  have hc1 : 1 < c := one_lt_contourC (by linarith)
  have hfnz : ∀ t : ℝ, 100 ≤ t → fAux ((c : ℂ) + (t : ℂ) * I) ≠ 0 := fun t ht h0 ↦ by
    have hre := half_le_re_fAux_of_im_ge_hundred (s := (c : ℂ) + (t : ℂ) * I)
      (by simp; linarith) (by simp; linarith)
    rw [h0, zero_re] at hre; linarith
  have hlow_eq : intJk k T - intJkFrom k T_f T = (1 / (2 * Real.pi : ℂ)) *
      ∫ t in (100 : ℝ)..T_f,
        (fAux ((c : ℂ) + (t : ℂ) * I) ^ k)⁻¹ *
          LSeries (fun n ↦ (aCoeff k n : ℂ)) ((c : ℂ) + (t : ℂ) * I) *
          chi (1 - ((c : ℂ) + (t : ℂ) * I)) *
          riemannZeta ((c : ℂ) + (t : ℂ) * I) ^ 2 := by
    have hi1 := intervalIntegrable_jk_vertical (k := k) hc1 (by norm_num : (1 : ℝ) ≤ 100) hTf100
      fun t ht ↦ hfnz t ht.1
    have hi2 := intervalIntegrable_jk_vertical (k := k) hc1 (by linarith) hTfT
      fun t ht ↦ hfnz t (hTf100.trans ht.1)
    rw [intJk_def, intJkFrom_def, intJkFrom_def]
    change (1 / (2 * Real.pi : ℂ)) * (∫ t in (100 : ℝ)..T, _) -
        (1 / (2 * Real.pi : ℂ)) * (∫ t in T_f..T, _) = _
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]; ring
  have hL_vert := (LSeries_contourC_bounds hML1 hL_bd hk hTexp2).2
  have hlow_bd : ‖intJk k T - intJkFrom k T_f T‖ ≤ K_low * T ^ ((1 / 2 : ℝ) + ε) := by
    rw [hlow_eq, norm_mul, show ‖(1 : ℂ) / (2 * Real.pi : ℂ)‖ = (2 * Real.pi)⁻¹ by
      rw [one_div, norm_inv, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]]
    set M_pt : ℝ := (2 : ℝ) ^ k * (Cχ * Real.sqrt 2 * Real.exp 2) * T_f ^ (1 / 2 : ℝ) *
      (C_L * M_L ^ k * (Real.log T) ^ (k + 3))
    have hpt : ∀ t ∈ Set.uIoc (100 : ℝ) T_f,
        ‖(fAux ((c : ℂ) + (t : ℂ) * I) ^ k)⁻¹ *
          LSeries (fun n ↦ (aCoeff k n : ℂ)) ((c : ℂ) + (t : ℂ) * I) *
          chi (1 - ((c : ℂ) + (t : ℂ) * I)) *
          riemannZeta ((c : ℂ) + (t : ℂ) * I) ^ 2‖ ≤ M_pt := fun t ht ↦ by
      rw [Set.uIoc_of_le hTf100] at ht
      set s : ℂ := (c : ℂ) + (t : ℂ) * I
      have hs_re : 1 < s.re := by simp [s, hc1]
      have hf_ge : (1 / 2 : ℝ) ≤ ‖fAux s‖ :=
        (half_le_re_fAux_of_im_ge_hundred (by simp [s]; linarith)
          (by simp [s]; linarith [ht.1])).trans (Complex.re_le_norm _)
      have hfinv : ‖(fAux s ^ k)⁻¹‖ ≤ (2 : ℝ) ^ k := by
        rw [norm_inv, norm_pow, ← inv_pow]
        exact (pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) hf_ge) k).trans_eq
          (by norm_num)
      have hχ_le : ‖chi (1 - s)‖ ≤ (Cχ * Real.sqrt 2 * Real.exp 2) * T_f ^ (1 / 2 : ℝ) := by
        rw [chi_eq_RiemannZeta_chiFactor (by simp [s]; linarith),
          show 1 - s = 1 - (c : ℂ) - (t : ℂ) * I by dsimp [s]; ring]
        exact (norm_chiFactor_contourC_le hCχ_pos hχ_bd hTexp2 (by linarith [ht.1])
          (ht.2.trans hTfT)).trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by linarith [ht.1]) ht.2 (by norm_num)) (by positivity))
      have hL_le : ‖LSeries (fun n ↦ (aCoeff k n : ℂ)) s * riemannZeta s ^ 2‖ ≤
          C_L * M_L ^ k * (Real.log T) ^ (k + 3) := by
        have hL_eq : LSeries (fun n ↦ (aCoeff k n : ℂ)) s * riemannZeta s ^ 2 =
            ∑' m : ℕ, LSeries.term (fun n ↦ ((aCoeff k * divisorCount) n : ℂ)) s m := by
          change _ = LSeries (fun n ↦ ((aCoeff k * divisorCount) n : ℂ)) s
          rw [LSeries_aCoeff hk hs_re, LSeries_aCoeff_mul_divisorCount hk hs_re]
        rw [hL_eq]; exact hL_vert t
      rw [show (fAux s ^ k)⁻¹ * LSeries (fun n ↦ (aCoeff k n : ℂ)) s *
            chi (1 - s) * riemannZeta s ^ 2 =
          (fAux s ^ k)⁻¹ * chi (1 - s) *
            (LSeries (fun n ↦ (aCoeff k n : ℂ)) s * riemannZeta s ^ 2) by ring,
        norm_mul, norm_mul]
      exact (mul_le_mul (mul_le_mul hfinv hχ_le (norm_nonneg _) (by positivity)) hL_le
        (norm_nonneg _) (by positivity)).trans_eq (by dsimp [M_pt]; ring)
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [abs_of_nonneg (sub_nonneg.mpr hTf100)] at hint_le
    have hlog_le_T : (Real.log T) ^ (k + 3) ≤ T ^ ((1 / 2 : ℝ) + ε) :=
      hlog_bd.trans (Real.rpow_le_rpow_of_exponent_le hT1 (by dsimp [δ]; linarith))
    have hK_nn : 0 ≤ K_low := mul_nonneg (by positivity) (sub_nonneg.mpr hTf100)
    calc (2 * Real.pi)⁻¹ * ‖∫ t in (100 : ℝ)..T_f, _‖
        ≤ (2 * Real.pi)⁻¹ * (M_pt * (T_f - 100)) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = K_low * (Real.log T) ^ (k + 3) := by dsimp [K_low, M_pt]; ring
      _ ≤ K_low * T ^ ((1 / 2 : ℝ) + ε) := mul_le_mul_of_nonneg_left hlog_le_T hK_nn
  have hmain_bd :
      ‖intJkFrom k T_f T - (discreteJkFrom k (T_f / (2 * Real.pi)) (T / (2 * Real.pi)) : ℂ)‖ ≤
        K_main * T ^ ((1 / 2 : ℝ) + ε) := by
    have hbrack := stationary_bracket_le hT1 hlogT_ge2 hδ (by linarith : 0 ≤ T_f)
      (le_mul_of_one_le_right (by linarith) (Real.one_le_rpow hT1 (by norm_num)))
    have hT_exp : T ^ δ * T ^ ((1 / 2 : ℝ) + δ) ≤ T ^ ((1 / 2 : ℝ) + ε) := by
      rw [← Real.rpow_add hT_pos]
      exact Real.rpow_le_rpow_of_exponent_le hT1 (by dsimp [δ]; linarith)
    have hKm : 0 ≤ K_main := by dsimp [K_main]; positivity
    calc ‖intJkFrom k T_f T -
            (discreteJkFrom k (T_f / (2 * Real.pi)) (T / (2 * Real.pi)) : ℂ)‖
        ≤ C_u * (M_u * Real.log T / Real.log (T_f / (2 * Real.pi))) ^ k *
            ((T_f + 3) * (Real.log T) ^ 3 * T ^ ((1 / 2 : ℝ) + δ)) :=
          (hmain k hk T_f T le_rfl hTfT).trans (mul_le_mul_of_nonneg_left hbrack (by positivity))
      _ = K_main * ((Real.log T) ^ (k + 3) * T ^ ((1 / 2 : ℝ) + δ)) := by
          dsimp only [K_main]
          rw [show M_u * Real.log T / Real.log (T_f / (2 * Real.pi)) =
              (M_u / Real.log (T_f / (2 * Real.pi))) * Real.log T by ring, mul_pow, pow_add]; ring
      _ ≤ K_main * (T ^ δ * T ^ ((1 / 2 : ℝ) + δ)) := by gcongr
      _ ≤ K_main * T ^ ((1 / 2 : ℝ) + ε) := mul_le_mul_of_nonneg_left hT_exp hKm
  have hdisc_split : (discreteJk k (T / (2 * Real.pi)) : ℂ) =
      (discreteJk k (T_f / (2 * Real.pi)) : ℂ) +
        (discreteJkFrom k (T_f / (2 * Real.pi)) (T / (2 * Real.pi)) : ℂ) := by
    exact_mod_cast discreteJk_eq_add_discreteJkFrom k
      (div_le_div_of_nonneg_right hTfT (by positivity))
  have hconst_bd : ‖(discreteJk k (T_f / (2 * Real.pi)) : ℂ)‖ ≤
      K_const * T ^ ((1 / 2 : ℝ) + ε) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (discreteJk_nonneg k _)]
    exact le_mul_of_one_le_right (discreteJk_nonneg k _) (Real.one_le_rpow hT1 (by positivity))
  rw [show intJk k T - (discreteJk k (T / (2 * Real.pi)) : ℂ) =
        (intJk k T - intJkFrom k T_f T) +
        (intJkFrom k T_f T - (discreteJkFrom k (T_f / (2 * Real.pi)) (T / (2 * Real.pi)) : ℂ)) -
        (discreteJk k (T_f / (2 * Real.pi)) : ℂ) by rw [hdisc_split]; ring,
    Real.norm_of_nonneg (Real.rpow_nonneg hT_pos.le _)]
  have htri := (norm_sub_le ((intJk k T - intJkFrom k T_f T) +
      (intJkFrom k T_f T - (discreteJkFrom k (T_f / (2 * Real.pi)) (T / (2 * Real.pi)) : ℂ)))
      (discreteJk k (T_f / (2 * Real.pi)) : ℂ)).trans (add_le_add (norm_add_le _ _) le_rfl)
  linarith

private lemma eventually_pow_ceil_log_div_log_log_le {D A δ : ℝ}
    (hD : 1 ≤ D) (hA : 0 < A) (hδ : 0 < δ) :
    ∀ᶠ T : ℝ in atTop, D ^ ⌈A * Real.log T / Real.log (Real.log T)⌉₊ ≤ D * T ^ δ := by
  have hD_pos : 0 < D := zero_lt_one.trans_le hD
  have htend : Tendsto (fun T : ℝ ↦ Real.log (Real.log T)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [htend.eventually_ge_atTop (A * Real.log D / δ),
    eventually_ge_atTop (16 : ℝ)] with T hll hT16
  have hT_pos : 0 < T := by linarith
  have hL_pos : 0 < Real.log T := zero_lt_one.trans (one_lt_log_of_four_le (by linarith))
  have hll_pos : 0 < Real.log (Real.log T) := zero_lt_one.trans (one_lt_log_log_of_sixteen_le hT16)
  set K : ℕ := ⌈A * Real.log T / Real.log (Real.log T)⌉₊
  have hratio : A * Real.log D / Real.log (Real.log T) ≤ δ := by
    rw [div_le_iff₀ hll_pos]; linarith [(div_le_iff₀ hδ).mp hll]
  have hprod : (K : ℝ) * Real.log D ≤ δ * Real.log T + Real.log D := by
    calc (K : ℝ) * Real.log D
        ≤ (A * Real.log T / Real.log (Real.log T) + 1) * Real.log D :=
          mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (by positivity)).le (Real.log_nonneg hD)
      _ = (A * Real.log D / Real.log (Real.log T)) * Real.log T + Real.log D := by ring
      _ ≤ δ * Real.log T + Real.log D := by gcongr
  calc D ^ K = Real.exp ((K : ℝ) * Real.log D) := by
        rw [← Real.rpow_natCast D K, Real.rpow_def_of_pos hD_pos, mul_comm]
    _ ≤ Real.exp (δ * Real.log T + Real.log D) := Real.exp_le_exp.mpr hprod
    _ = D * T ^ δ := by
        rw [Real.exp_add, Real.exp_log hD_pos, Real.rpow_def_of_pos hT_pos, mul_comm (Real.log T),
          mul_comm]

/-- **Uniform summed quarter-cutoff stationary phase theorem**: for every `A > 0` and `ε > 0`,
with `K₂ T = ⌈A * log T / log (log T)⌉₊`,
`∑_{1 ≤ k ≤ K₂ T} intJkFrom k (T ^ (1/4)) T -
  ∑_{1 ≤ k ≤ K₂ T} discreteJkFrom k ((T / (2π)) ^ (1/4)) (T / (2π)) = O(T ^ (1 / 2 + ε))`
as `T → ∞`. -/
theorem sum_intJkFrom_sub_discreteJkFrom_isBigO {A : ℝ} (hA : 0 < A)
    {ε : ℝ} (hε : 0 < ε) :
    let K₂ : ℝ → ℕ := fun T ↦ ⌈A * Real.log T / Real.log (Real.log T)⌉₊
    (fun T : ℝ ↦
      (∑ k ∈ Finset.Icc 1 (K₂ T), intJkFrom k (T ^ (1 / 4 : ℝ)) T) -
        ((∑ k ∈ Finset.Icc 1 (K₂ T),
          discreteJkFrom k ((T / (2 * Real.pi)) ^ (1 / 4 : ℝ))
            (T / (2 * Real.pi)) : ℝ) : ℂ))
      =O[atTop] fun T : ℝ ↦ T ^ ((1 / 2 : ℝ) + ε) := by
  intro K₂
  set δ : ℝ := ε / 4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨T_f, C_u, M_u, hTf100, hCu_pos, hMu1, hmain⟩ :=
    exists_intJkFrom_sub_discreteJkFrom_le hδ
  obtain ⟨C_d, hCd_pos, hd_bd⟩ := exists_divisorCount_le_rpow hδ
  set D : ℝ := 16 * M_u
  have hD1 : 1 ≤ D := by dsimp [D]; linarith
  have hlog_quarter_ev : ∀ᶠ T : ℝ in atTop,
      (1 / 8 : ℝ) * Real.log T ≤ Real.log (T ^ (1 / 4 : ℝ) / (2 * Real.pi)) := by
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (8 * Real.log (2 * Real.pi)),
      eventually_gt_atTop (1 : ℝ)] with T hT hT1
    rw [Real.log_div (Real.rpow_pos_of_pos (by linarith) _).ne' (by positivity),
      Real.log_rpow (by linarith)]; linarith
  set K_out : ℝ := (4 * C_u + C_d) * D
  refine IsBigO.of_bound K_out ?_
  filter_upwards [eventually_pow_ceil_log_div_log_log_le hD1 hA hδ,
    eventually_log_pow_le_rpow 3 hδ, hlog_quarter_ev,
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).eventually_ge_atTop T_f,
    eventually_ge_atTop (max 16 (Real.exp 2))] with T hpow hlog3 hlogq hTfT hT16
  have hT_ge16 : 16 ≤ T := (le_max_left _ _).trans hT16
  have hTexp2 : Real.exp 2 ≤ T := (le_max_right _ _).trans hT16
  have hT_pos : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hlogT_ge2 : 2 ≤ Real.log T :=
    (Real.log_exp 2).symm.trans_le (Real.log_le_log (Real.exp_pos 2) hTexp2)
  have hlogT_pos : 0 < Real.log T := by linarith
  set T₀ : ℝ := T ^ (1 / 4 : ℝ)
  set X : ℝ := T / (2 * Real.pi)
  set M₁ : ℝ := T₀ / (2 * Real.pi)
  set M₂ : ℝ := X ^ (1 / 4 : ℝ)
  have hT₀_le_T : T₀ ≤ T := Real.rpow_le_self_of_one_le hT1 (by norm_num)
  have hM₁_ge1 : 1 ≤ M₁ := by
    dsimp [M₁]; rw [one_le_div h2pi_pos]; nlinarith [Real.pi_lt_four, hTf100.trans hTfT]
  have hM₁_le_M₂ : M₁ ≤ M₂ := by
    dsimp [M₁, M₂, X, T₀]; rw [Real.div_rpow hT_pos.le h2pi_pos.le]
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg hT_pos.le _) (by positivity)
      (Real.rpow_le_self_of_one_le (by linarith [Real.pi_gt_three]) (by norm_num))
  have hM₂_le_T₀ : M₂ ≤ T₀ :=
    Real.rpow_le_rpow (by positivity) (div_le_self hT_pos.le (by linarith [Real.pi_gt_three]))
      (by norm_num)
  have hM₂_le_X : M₂ ≤ X :=
    Real.rpow_le_self_of_one_le
      (by dsimp [X]; rw [one_le_div h2pi_pos]; nlinarith [Real.pi_lt_four]) (by norm_num)
  have hratio_le : M_u * Real.log T / Real.log M₁ ≤ 8 * M_u := by
    rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hlogq)]; nlinarith
  have hsum_eq :
      (∑ k ∈ Finset.Icc 1 (K₂ T), intJkFrom k T₀ T) -
          ((∑ k ∈ Finset.Icc 1 (K₂ T), discreteJkFrom k M₂ X : ℝ) : ℂ) =
        ∑ k ∈ Finset.Icc 1 (K₂ T),
          ((intJkFrom k T₀ T - (discreteJkFrom k M₁ X : ℂ)) +
            ((discreteJkFrom k M₁ X - discreteJkFrom k M₂ X : ℝ) : ℂ)) := by
    rw [Complex.ofReal_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring
  have hlog13 : Real.log T ≤ (Real.log T) ^ 3 :=
    (pow_one _).symm.trans_le (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hterm_le : ∀ k ∈ Finset.Icc 1 (K₂ T),
      ‖(intJkFrom k T₀ T - (discreteJkFrom k M₁ X : ℂ)) +
          ((discreteJkFrom k M₁ X - discreteJkFrom k M₂ X : ℝ) : ℂ)‖ ≤
        (4 * C_u + C_d) * (8 * M_u) ^ (K₂ T) * (Real.log T) ^ 3 * T ^ ((1 / 2 : ℝ) + δ) := by
    intro k hk; rcases Finset.mem_Icc.mp hk with ⟨hk1, hkK⟩
    have hpow_k : (M_u * Real.log T / Real.log M₁) ^ k ≤ (8 * M_u) ^ (K₂ T) :=
      (pow_le_pow_left₀ (div_nonneg (by positivity) (lt_of_lt_of_le (by positivity) hlogq).le)
        hratio_le k).trans (pow_le_pow_right₀ (by linarith) hkK)
    have h1_brack : (Real.log T) ^ 3 * T ^ (1 / 2 : ℝ) +
        Real.log T * T ^ δ * (T₀ + Real.sqrt T * (1 + Real.log T)) ≤
        4 * (Real.log T) ^ 3 * T ^ ((1 / 2 : ℝ) + δ) := by
      simpa only [show (1 : ℝ) + 3 = 4 by norm_num] using
        stationary_bracket_le (T₀ := T₀) hT1 hlogT_ge2 hδ zero_le_one
          (by rw [one_mul]; exact Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num))
    have hbd1 : ‖intJkFrom k T₀ T - (discreteJkFrom k M₁ X : ℂ)‖ ≤
        4 * C_u * (8 * M_u) ^ (K₂ T) * (Real.log T) ^ 3 * T ^ ((1 / 2 : ℝ) + δ) := by
      calc _ ≤ C_u * (8 * M_u) ^ (K₂ T) * (4 * (Real.log T) ^ 3 * T ^ ((1 / 2 : ℝ) + δ)) :=
            (hmain k hk1 T₀ T hTfT hT₀_le_T).trans (by gcongr)
        _ = _ := by ring
    have hbd2 : ‖((discreteJkFrom k M₁ X - discreteJkFrom k M₂ X : ℝ) : ℂ)‖ ≤
        C_d * (8 * M_u) ^ (K₂ T) * (Real.log T) ^ 3 * T ^ ((1 / 2 : ℝ) + δ) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr
        (discreteJkFrom_antitone_left k hM₁_le_M₂ X))]
      have h1_le_fl1 : 1 ≤ ⌊M₁⌋₊ := Nat.le_floor (by exact_mod_cast hM₁_ge1)
      have hfl12 : ⌊M₁⌋₊ ≤ ⌊M₂⌋₊ := Nat.floor_mono hM₁_le_M₂
      have hfl2X : ⌊M₂⌋₊ ≤ ⌊X⌋₊ := Nat.floor_mono hM₂_le_X
      have hunion : Finset.Ioc ⌊M₁⌋₊ ⌊X⌋₊ = Finset.Ioc ⌊M₁⌋₊ ⌊M₂⌋₊ ∪ Finset.Ioc ⌊M₂⌋₊ ⌊X⌋₊ := by
        ext n; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Ioc ⌊M₁⌋₊ ⌊M₂⌋₊) (Finset.Ioc ⌊M₂⌋₊ ⌊X⌋₊) :=
        Finset.disjoint_left.mpr fun n h1 h2 ↦ by simp only [Finset.mem_Ioc] at h1 h2; omega
      rw [discreteJkFrom_def, discreteJkFrom_def, max_eq_right h1_le_fl1,
        max_eq_right (h1_le_fl1.trans hfl12), hunion, Finset.sum_union hdisj,
        mul_add, add_sub_cancel_right]
      have hsum_le : ∑ n ∈ Finset.Ioc ⌊M₁⌋₊ ⌊M₂⌋₊, (aCoeff k * divisorCount) n / (Real.log n) ^ k ≤
          T ^ (1 / 4 : ℝ) * (C_d * Real.log T * T ^ δ) := by
        have hterm_n : ∀ n ∈ Finset.Ioc ⌊M₁⌋₊ ⌊M₂⌋₊,
            (aCoeff k * divisorCount) n / (Real.log n) ^ k ≤ C_d * Real.log T * T ^ δ := by
          intro n hn; rcases Finset.mem_Ioc.mp hn with ⟨hn_lo, hn_hi⟩
          have hlogn_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
          have hn_le_T : (n : ℝ) ≤ T := ((Nat.cast_le.mpr hn_hi).trans
            (Nat.floor_le (by positivity))).trans (hM₂_le_T₀.trans hT₀_le_T)
          calc (aCoeff k * divisorCount) n / (Real.log n) ^ k
              ≤ ((Real.log n) ^ (k + 1) * divisorCount n) / (Real.log n) ^ k :=
                div_le_div_of_nonneg_right (aCoeff_mul_divisorCount_le k n) (by positivity)
            _ = Real.log n * divisorCount n := by
                rw [pow_succ]; field_simp [(pow_pos hlogn_pos k).ne']
            _ ≤ Real.log T * (C_d * (n : ℝ) ^ δ) :=
                mul_le_mul (Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) hn_le_T)
                  (hd_bd n (by omega)) (divisorCount_nonneg n) hlogT_pos.le
            _ ≤ C_d * Real.log T * T ^ δ := by
                have : (n : ℝ) ^ δ ≤ T ^ δ := Real.rpow_le_rpow (by positivity) hn_le_T hδ.le
                nlinarith [mul_nonneg hlogT_pos.le hCd_pos.le]
        have hcard : ((Finset.Ioc ⌊M₁⌋₊ ⌊M₂⌋₊).card : ℝ) ≤ T ^ (1 / 4 : ℝ) := by
          rw [Nat.card_Ioc]
          exact (show ((⌊M₂⌋₊ - ⌊M₁⌋₊ : ℕ) : ℝ) ≤ ⌊M₂⌋₊ by exact_mod_cast Nat.sub_le _ _).trans
            ((Nat.floor_le (by positivity)).trans hM₂_le_T₀)
        exact ((Finset.sum_le_sum hterm_n).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])).trans
          (mul_le_mul_of_nonneg_right hcard (by positivity))
      have h2k_le : (2 : ℝ) ^ k ≤ (8 * M_u) ^ (K₂ T) :=
        (pow_le_pow_left₀ zero_le_two (by linarith) k).trans (pow_le_pow_right₀ (by linarith) hkK)
      have hT_quarter_le : T ^ (1 / 4 : ℝ) * T ^ δ ≤ T ^ ((1 / 2 : ℝ) + δ) :=
        (Real.rpow_add hT_pos _ _).symm.trans_le
          (Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num))
      calc (2 : ℝ) ^ k * ∑ n ∈ Finset.Ioc ⌊M₁⌋₊ ⌊M₂⌋₊,
              (aCoeff k * divisorCount) n / (Real.log n) ^ k
          ≤ (8 * M_u) ^ (K₂ T) * (T ^ (1 / 4 : ℝ) * (C_d * Real.log T * T ^ δ)) :=
            mul_le_mul h2k_le hsum_le (Finset.sum_nonneg fun n _ ↦
              div_nonneg (aCoeff_mul_divisorCount_nonneg k n)
                (pow_nonneg (Real.log_natCast_nonneg n) k)) (by positivity)
        _ = C_d * (8 * M_u) ^ (K₂ T) * Real.log T * (T ^ (1 / 4 : ℝ) * T ^ δ) := by ring
        _ ≤ C_d * (8 * M_u) ^ (K₂ T) * (Real.log T) ^ 3 * T ^ ((1 / 2 : ℝ) + δ) := by gcongr
    exact (norm_add_le _ _).trans (by linarith)
  rw [hsum_eq, Real.norm_of_nonneg (Real.rpow_nonneg hT_pos.le _)]
  have hT_exp : T ^ δ * T ^ δ * T ^ ((1 / 2 : ℝ) + δ) ≤ T ^ ((1 / 2 : ℝ) + ε) := by
    rw [← Real.rpow_add hT_pos, ← Real.rpow_add hT_pos]
    exact Real.rpow_le_rpow_of_exponent_le hT1 (by dsimp [δ]; linarith)
  have hD_pow : (2 : ℝ) ^ (K₂ T) * (8 * M_u) ^ (K₂ T) = D ^ (K₂ T) := by
    rw [← mul_pow]; congr 1; dsimp [D]; ring
  calc ‖∑ k ∈ Finset.Icc 1 (K₂ T), _‖
      ≤ ((Finset.Icc 1 (K₂ T)).card : ℝ) *
          ((4 * C_u + C_d) * (8 * M_u) ^ (K₂ T) * (Real.log T) ^ 3 * T ^ ((1 / 2 : ℝ) + δ)) :=
        ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm_le)).trans_eq
          (by rw [Finset.sum_const, nsmul_eq_mul])
    _ ≤ (2 : ℝ) ^ (K₂ T) *
          ((4 * C_u + C_d) * (8 * M_u) ^ (K₂ T) * (Real.log T) ^ 3 * T ^ ((1 / 2 : ℝ) + δ)) :=
        mul_le_mul_of_nonneg_right (card_Icc_one_le_two_pow (K₂ T)) (by positivity)
    _ = (4 * C_u + C_d) * (D ^ (K₂ T) * (Real.log T) ^ 3 * T ^ ((1 / 2 : ℝ) + δ)) := by
        rw [← hD_pow]; ring
    _ ≤ (4 * C_u + C_d) * ((D * T ^ δ) * T ^ δ * T ^ ((1 / 2 : ℝ) + δ)) := by gcongr
    _ = K_out * (T ^ δ * T ^ δ * T ^ ((1 / 2 : ℝ) + δ)) := by dsimp [K_out]; ring
    _ ≤ K_out * T ^ ((1 / 2 : ℝ) + ε) :=
        mul_le_mul_of_nonneg_left hT_exp (by dsimp [K_out]; positivity)

end Papers.arxiv_2411_05573
