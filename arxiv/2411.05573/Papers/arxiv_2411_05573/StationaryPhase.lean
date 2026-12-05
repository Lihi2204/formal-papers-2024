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
public import Papers.arxiv_2411_05573.StationaryPhaseMajorant

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.LSeries.Convergence

/-!
# Stationary Phase Method for Vertical `χ`-Weighted Dirichlet Series Integrals

This module proves the multi-term quantitative and asymptotic stationary phase theorems for
vertical integrals of the form
`(1 / (2 * π)) * ∫ t in T₀..T, χ(1 - c - i t) * (log (t / (2 * π))) ^ k * L(b, c + i t)`
in `namespace Papers.arxiv_2411_05573`, building on
`Papers.arxiv_2411_05573.OscillatoryIntegrals`,
`Papers.arxiv_2411_05573.StationaryPhaseWindow`,
`Papers.arxiv_2411_05573.StationaryPhaseSingle`, and
`Papers.arxiv_2411_05573.StationaryPhaseMajorant`.

## Main declarations

- `Papers.arxiv_2411_05573.stationaryPhase_quant`: quantitative uniform multi-term stationary
  phase
  bound for `B ≥ 2`, `k : ℤ`, `c ∈ (1, B]`, `T₀ ≥ 4 * π`, `T ≥ 2 * T₀`.
- `Papers.arxiv_2411_05573.stationaryPhase_negPow_quant`: quantitative uniform-in-`c ∈ (1, 2]`
  theorem
  for arbitrary lower cutoff `T₀ ≥ 4 * π`, `T ≥ 2 * T₀`, and negative integer powers
  `k = -(r : ℤ)` tailored to evaluating `J_0` and `J_r` (including `T₀ = 100` or
  `T₀ = T ^ (1 / 4 : ℝ)` with `c = 1 + 1 / log T`).
- `Papers.arxiv_2411_05573.stationaryPhase_int_cutoff`,
  `Papers.arxiv_2411_05573.stationaryPhase_int_cutoff_from_two`: repaired `=O[atTop]` stationary
  phase lemmas for fixed `c > 1`, `k : ℤ`, and lower cutoff `T₀ ≥ 4 * π`.
- `Papers.arxiv_2411_05573.stationaryPhase_nat`: original `1..T` stationary phase lemma for fixed
  `c > 1` and `k : ℕ`.
- `Papers.arxiv_2411_05573.not_intervalIntegrable_statPhase_integrand_neg_zpow`: full-integrand
  non-integrability counterexample on `1..T` for `k < 0` and `T > 2 * π`.

## Source correspondence

- `main.tex`, Lemma:
  `Papers.arxiv_2411_05573.not_intervalIntegrable_statPhase_integrand_neg_zpow` (erratum
  counterexample for `k < 0` on `[1, T]`), `Papers.arxiv_2411_05573.stationaryPhase_nat`
  (for `k : ℕ` on `[1, T]`), and `Papers.arxiv_2411_05573.stationaryPhase_int_cutoff`
  (repaired for `k : ℤ` on `[T₀, T]`, `T₀ ≥ 4 * π`).
- `main.tex`, Lemma and the
  evaluation of `J_0` and `J_k`: supported quantitatively by
  `Papers.arxiv_2411_05573.stationaryPhase_negPow_quant`.

## Formalization Notes

See `Papers.arxiv_2411_05573.OscillatoryIntegrals` and
`Papers.arxiv_2411_05573.not_intervalIntegrable_statPhase_integrand_neg_zpow` for the
counterexamples showing that the integral from `1` to `T` in Lemma `\ref{lem:StatPhase}` fails to
be integrable for `k < 0` and `T > 2 * π`. Here
`Papers.arxiv_2411_05573.stationaryPhase_int_cutoff` and
`Papers.arxiv_2411_05573.stationaryPhase_negPow_quant` repair the lower limit to `T₀ ≥ 4 * π`,
while `Papers.arxiv_2411_05573.stationaryPhase_nat` preserves the original `[1, T]` statement for
`k : ℕ`.
-/

@[expose] public section

open Complex Real MeasureTheory Filter Topology Set Asymptotics
open PaperLib

namespace Papers.arxiv_2411_05573

/-! ### Section 1: Series-integral interchange helper -/

private lemma interchange_vertical_dirichlet_integral
    {b : ℕ → ℂ} {c : ℝ} {g : ℝ → ℂ} {a T : ℝ} (hab : a ≤ T)
    (hg_cont : ContinuousOn g (Set.Icc a T)) (hsum : LSeriesSummable b (c : ℂ)) :
    (∫ t in a..T, g t * ∑' m : ℕ, LSeries.term b ((c : ℂ) + (t : ℂ) * I) m) =
      ∑' m : ℕ, ∫ t in a..T, g t * LSeries.term b ((c : ℂ) + (t : ℂ) * I) m := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
  set K' : ℝ := max K 0
  have hterm_norm : ∀ m : ℕ, ∀ t : ℝ,
      ‖LSeries.term b ((c : ℂ) + (t : ℂ) * I) m‖ = ‖LSeries.term b (c : ℂ) m‖ := fun m t ↦ by
    rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
    have hre : ((c : ℂ) + (t : ℂ) * I).re = (c : ℂ).re := by simp
    rw [hre]
  have hF_cont : ∀ m : ℕ, ContinuousOn
      (fun t : ℝ ↦ g t * LSeries.term b ((c : ℂ) + (t : ℂ) * I) m) (Set.Icc a T) := fun m ↦ by
    by_cases hm : m = 0
    · subst hm; simp only [LSeries.term_zero, mul_zero]; exact continuousOn_const
    · refine hg_cont.mul ?_
      have heq : (fun t : ℝ ↦ LSeries.term b ((c : ℂ) + (t : ℂ) * I) m) =
          fun t : ℝ ↦ b m / Complex.exp (Complex.log (m : ℂ) * ((c : ℂ) + (t : ℂ) * I)) := by
        ext t
        rw [LSeries.term_of_ne_zero hm, Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hm)]
      rw [heq]
      exact (Continuous.div continuous_const (by fun_prop)
        fun _ ↦ Complex.exp_ne_zero _).continuousOn
  have hF_int : ∀ m : ℕ, Integrable
      (fun t : ℝ ↦ g t * LSeries.term b ((c : ℂ) + (t : ℂ) * I) m)
      (volume.restrict (Set.Ioc a T)) := fun m ↦
    ((hF_cont m).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hsum_norm : Summable (fun m : ℕ ↦ ‖LSeries.term b (c : ℂ) m‖) := hsum.norm
  have hsum_int : Summable (fun m : ℕ ↦
      ∫ t in Set.Ioc a T, ‖g t * LSeries.term b ((c : ℂ) + (t : ℂ) * I) m‖) := by
    refine (hsum_norm.mul_left ((T - a) * K')).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun m ↦ ?_
    rw [← intervalIntegral.integral_of_le hab]
    have hbd : ∫ t in a..T, ‖g t * LSeries.term b ((c : ℂ) + (t : ℂ) * I) m‖ ≤
        ∫ _t in a..T, K' * ‖LSeries.term b (c : ℂ) m‖ := by
      refine intervalIntegral.integral_mono_on hab
        ((hF_cont m).norm.intervalIntegrable_of_Icc hab) intervalIntegrable_const fun t ht ↦ ?_
      rw [norm_mul, hterm_norm]
      exact mul_le_mul_of_nonneg_right ((hK t ht).trans (le_max_left K 0)) (norm_nonneg _)
    refine hbd.trans_eq ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  have htsum_eq : ∀ t : ℝ,
      g t * ∑' m : ℕ, LSeries.term b ((c : ℂ) + (t : ℂ) * I) m =
        ∑' m : ℕ, g t * LSeries.term b ((c : ℂ) + (t : ℂ) * I) m := fun t ↦ by
    have hsum_t : Summable (fun m : ℕ ↦ LSeries.term b ((c : ℂ) + (t : ℂ) * I) m) :=
      Summable.of_norm_bounded hsum_norm fun m ↦ (hterm_norm m t).le
    exact (hsum_t.tsum_mul_left (g t)).symm
  simp_rw [htsum_eq, intervalIntegral.integral_of_le hab]
  exact (MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hsum_int).symm

/-! ### Section 2: Quantitative uniform multi-term stationary phase theorems -/

/-- **Quantitative uniform stationary phase theorem**: for every `B ≥ 2` and `k : ℤ`, there exists
`C > 0` such that for all `T₀ ≥ 4 * π`, `T ≥ 2 * T₀`, `c ∈ (1, B]`, `b : ℕ → ℂ` with
`LSeriesSummable b c`, and `B_max ≥ 0` bounding `‖b m‖` for `1 ≤ m ≤ ⌊T / π⌋₊`, the difference
between `(1 / (2 * π)) * ∫_{T₀}^T χ(1 - c - i t) (log (t / (2 * π))) ^ k L(b, c + i t) dt` and
`∑_{⌈T₀ / (2 * π)⌉₊ ≤ m ≤ ⌊T / (2 * π)⌋₊} b m * (log m) ^ k` is bounded by
`C * ((∑' m, ‖LSeries.term b c m‖) * (T / (2 * π)) ^ (c - 1 / 2) * (log (T / (2 * π))) ^ k +
  B_max * (T₀ + √T * (1 + log T)) * (log T) ^ k.toNat)`. -/
theorem stationaryPhase_quant {B : ℝ} (hB : 2 ≤ B) (k : ℤ) :
    ∃ C > 0, ∀ T₀ T : ℝ, 4 * Real.pi ≤ T₀ → 2 * T₀ ≤ T →
      ∀ c ∈ Set.Ioc (1 : ℝ) B, ∀ b : ℕ → ℂ, LSeriesSummable b (c : ℂ) →
      ∀ B_max : ℝ, 0 ≤ B_max → (∀ m ∈ Finset.Icc 1 ⌊T / Real.pi⌋₊, ‖b m‖ ≤ B_max) →
      ‖(1 / (2 * Real.pi : ℂ)) *
          (∫ t in T₀..T, RiemannZeta.chiFactor (1 - (c : ℂ) - (t : ℂ) * I) *
            (((Real.log (t / (2 * Real.pi))) ^ k : ℝ) : ℂ) *
            (∑' m : ℕ, LSeries.term b ((c : ℂ) + (t : ℂ) * I) m)) -
        ∑ m ∈ Finset.Icc ⌈T₀ / (2 * Real.pi)⌉₊ ⌊T / (2 * Real.pi)⌋₊,
          b m * (((Real.log (m : ℝ)) ^ k : ℝ) : ℂ)‖ ≤
      C * ((∑' m : ℕ, ‖LSeries.term b (c : ℂ) m‖) *
            (T / (2 * Real.pi)) ^ (c - 1 / 2) * (Real.log (T / (2 * Real.pi))) ^ k +
          B_max * (T₀ + Real.sqrt T * (1 + Real.log T)) * (Real.log T) ^ k.toNat) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_norm_single_term_stationaryPhase_le (by linarith : 1 ≤ B) k
  set K_p : ℝ := (4 : ℝ) ^ B * (2 : ℝ) ^ k.natAbs * Real.sqrt (2 * Real.pi)
  refine ⟨C₁ * (1 + 8 * K_p), by positivity,
    fun T₀ T hT₀ hT c hc b hsum B_max hB_max hbm ↦ ?_⟩
  have hc_Icc : c ∈ Set.Icc (1 : ℝ) B := ⟨hc.1.le, hc.2⟩
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hT₀_pos : 0 < T₀ := by linarith
  have hT_pos : 0 < T := by linarith
  have hT₀T : T₀ ≤ T := by linarith
  let g : ℝ → ℂ := fun t ↦
    RiemannZeta.chiFactor (1 - (c : ℂ) - (t : ℂ) * I) *
      (((Real.log (t / (2 * Real.pi))) ^ k : ℝ) : ℂ)
  have hg_cont : ContinuousOn g (Set.Icc T₀ T) := by
    have hdiv : ContinuousOn (fun t : ℝ ↦ t / (2 * Real.pi)) (Set.Icc T₀ T) :=
      continuousOn_id.div_const (2 * Real.pi)
    have hlg : ContinuousOn (fun t : ℝ ↦ Real.log (t / (2 * Real.pi))) (Set.Icc T₀ T) :=
      hdiv.log fun t ht ↦ (div_pos (hT₀_pos.trans_le ht.1) h2pi_pos).ne'
    have hz : ContinuousOn (fun t : ℝ ↦ (Real.log (t / (2 * Real.pi))) ^ k) (Set.Icc T₀ T) :=
      hlg.zpow₀ k fun t ht ↦ Or.inl (lt_of_lt_of_le (by linarith [log_two_gt_half])
        (log_div_two_pi_ge_log_two (hT₀.trans ht.1))).ne'
    exact ((continuous_chiFactor_vertical (by linarith [hc.1])).continuousOn).mul
      (Complex.continuous_ofReal.comp_continuousOn hz)
  have hinter := interchange_vertical_dirichlet_integral hT₀T hg_cont hsum
  have hterm_int : ∀ m : ℕ,
      (1 / (2 * Real.pi : ℂ)) * ∫ t in T₀..T, g t * LSeries.term b ((c : ℂ) + (t : ℂ) * I) m =
        if m = 0 then 0
        else (b m * (((m : ℝ) ^ (-c) : ℝ) : ℂ)) * stationaryPhaseTerm c k T₀ T m := fun m ↦ by
    by_cases hm0 : m = 0
    · subst hm0; simp
    · simp only [hm0, ↓reduceIte, stationaryPhaseTerm_def]
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
      have hcongr : ∀ t : ℝ, g t * LSeries.term b ((c : ℂ) + (t : ℂ) * I) m =
          (b m * (((m : ℝ) ^ (-c) : ℝ) : ℂ)) * (g t * (m : ℂ) ^ (-((t : ℂ) * I))) := fun t ↦ by
        rw [LSeries.term_of_ne_zero hm0, div_eq_mul_inv, ← Complex.cpow_neg,
          show -((c : ℂ) + (t : ℂ) * I) = -(c : ℂ) + -((t : ℂ) * I) by ring,
          Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hm0), ← Complex.ofReal_natCast,
          ← Complex.ofReal_neg, Complex.ofReal_cpow hm_pos.le]
        ring
      simp_rw [hcongr, intervalIntegral.integral_const_mul]
      dsimp only [g]; ring
  set m_lo : ℕ := ⌈T₀ / (2 * Real.pi)⌉₊
  set m_hi : ℕ := ⌊T / (2 * Real.pi)⌋₊
  have hmem_iff : ∀ m : ℕ, m ≠ 0 →
      (T₀ ≤ 2 * Real.pi * (m : ℝ) ∧ 2 * Real.pi * (m : ℝ) ≤ T ↔ m ∈ Finset.Icc m_lo m_hi) := by
    intro m _
    rw [Finset.mem_Icc]
    have h1 : T₀ ≤ 2 * Real.pi * (m : ℝ) ↔ m_lo ≤ m := by
      rw [mul_comm, ← div_le_iff₀ h2pi_pos]; exact Nat.ceil_le.symm
    have h2 : 2 * Real.pi * (m : ℝ) ≤ T ↔ m ≤ m_hi := by
      rw [mul_comm, ← le_div_iff₀ h2pi_pos]
      exact (Nat.le_floor_iff (div_nonneg hT_pos.le h2pi_pos.le)).symm
    rw [h1, h2]
  let mainSeq : ℕ → ℂ := fun m ↦
    if m = 0 then 0
    else (b m * (((m : ℝ) ^ (-c) : ℝ) : ℂ)) * stationaryPhaseMainTerm c k T₀ T m
  have hmainSeq_eq : ∀ m : ℕ, mainSeq m =
      if m ∈ Finset.Icc m_lo m_hi then b m * (((Real.log (m : ℝ)) ^ k : ℝ) : ℂ) else 0 := by
    intro m
    by_cases hm0 : m = 0
    · subst hm0
      have hn : 0 ∉ Finset.Icc m_lo m_hi := fun h ↦ by
        have hle : m_lo ≤ 0 := (Finset.mem_Icc.mp h).1
        have hpos : 0 < m_lo := Nat.ceil_pos.mpr (div_pos hT₀_pos h2pi_pos)
        omega
      simp [mainSeq, hn]
    · dsimp only [mainSeq]
      simp only [hm0, ↓reduceIte, stationaryPhaseMainTerm_def]
      by_cases hmem : m ∈ Finset.Icc m_lo m_hi
      · have hcond : T₀ ≤ 2 * Real.pi * (m : ℝ) ∧ 2 * Real.pi * (m : ℝ) ≤ T :=
          (hmem_iff m hm0).mpr hmem
        simp only [hmem, hcond, and_self, ↓reduceIte]
        have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
        have hmul : (m : ℝ) ^ (-c) * ((m : ℝ) ^ c * (Real.log (m : ℝ)) ^ k) =
            (Real.log (m : ℝ)) ^ k := by
          rw [← mul_assoc, ← Real.rpow_add hm_pos, neg_add_cancel, Real.rpow_zero, one_mul]
        calc (b m * (((m : ℝ) ^ (-c) : ℝ) : ℂ)) *
              (((m : ℝ) ^ c * (Real.log (m : ℝ)) ^ k : ℝ) : ℂ)
            = b m * ((((m : ℝ) ^ (-c) * ((m : ℝ) ^ c * (Real.log (m : ℝ)) ^ k) : ℝ) : ℂ)) := by
              push_cast; ring
          _ = b m * (((Real.log (m : ℝ)) ^ k : ℝ) : ℂ) := by rw [hmul]
      · have hncond : ¬(T₀ ≤ 2 * Real.pi * (m : ℝ) ∧ 2 * Real.pi * (m : ℝ) ≤ T) :=
          fun hc' ↦ hmem ((hmem_iff m hm0).mp hc')
        simp only [hmem, hncond, ↓reduceIte, mul_zero]
  have hmain_tsum : ∑' m : ℕ, mainSeq m =
      ∑ m ∈ Finset.Icc m_lo m_hi, b m * (((Real.log (m : ℝ)) ^ k : ℝ) : ℂ) := by
    simp_rw [hmainSeq_eq]
    rw [tsum_eq_sum (s := Finset.Icc m_lo m_hi) fun m hm ↦ by simp [hm]]
    exact Finset.sum_congr rfl fun m hm ↦ by simp [hm]
  have hsum_mainSeq : Summable mainSeq := by
    refine summable_of_ne_finset_zero (s := Finset.Icc m_lo m_hi) fun m hm ↦ ?_
    rw [hmainSeq_eq]; simp [hm]
  let termSeq : ℕ → ℂ := fun m ↦
    (1 / (2 * Real.pi : ℂ)) * ∫ t in T₀..T, g t * LSeries.term b ((c : ℂ) + (t : ℂ) * I) m
  let errSeq : ℕ → ℝ := fun m ↦
    if m = 0 then 0 else ‖LSeries.term b (c : ℂ) m‖ * (C₁ * stationaryPhaseSingleErr c k T₀ T m)
  have hdiff_le : ∀ m : ℕ, ‖termSeq m - mainSeq m‖ ≤ errSeq m := fun m ↦ by
    by_cases hm0 : m = 0
    · subst hm0; simp [termSeq, mainSeq, errSeq]
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
      dsimp only [termSeq, errSeq, mainSeq]
      rw [hterm_int m]
      simp only [hm0, ↓reduceIte]
      rw [← mul_sub, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hm_pos.le _), Real.rpow_neg hm_pos.le,
        ← div_eq_mul_inv, LSeries.norm_term_eq]
      simp only [hm0, ↓reduceIte, Complex.ofReal_re]
      exact mul_le_mul_of_nonneg_left (hC₁ c hc_Icc T₀ T hT₀ hT m hm1) (by positivity)
  set N₁ : ℕ := ⌊T / Real.pi⌋₊
  have herr_sum : Summable errSeq := by
    have htail_eq : ∀ m : ℕ, m ∉ Finset.Icc 1 N₁ →
        errSeq m = (C₁ * spWeight c k T) * ‖LSeries.term b (c : ℂ) m‖ := by
      intro m hm_not
      by_cases hm0 : m = 0
      · subst hm0; simp [errSeq]
      · have hgt : N₁ < m := by
          by_contra hle; push Not at hle
          exact hm_not (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hm0, hle⟩)
        have h2T : 2 * T ≤ 2 * Real.pi * (m : ℝ) := by
          have := (div_lt_iff₀ hpi_pos).mp (Nat.lt_of_floor_lt hgt); linarith
        have hor : 2 * Real.pi * (m : ℝ) ≤ T₀ / 2 ∨ 2 * T ≤ 2 * Real.pi * (m : ℝ) := Or.inr h2T
        dsimp only [errSeq]
        simp only [hm0, ↓reduceIte, stationaryPhaseSingleErr_def, hor]
        ring
    exact (hsum.norm.mul_left (C₁ * spWeight c k T)).congr_cofinite (by
      filter_upwards [(Finset.Icc 1 N₁).finite_toSet.compl_mem_cofinite] with m hm
      exact (htail_eq m hm).symm)
  have hdiff_sum : Summable (fun m : ℕ ↦ termSeq m - mainSeq m) :=
    Summable.of_norm_bounded herr_sum hdiff_le
  have hterm_sum : Summable termSeq := by
    simpa only [sub_add_cancel] using hdiff_sum.add hsum_mainSeq
  have hlhs_eq :
      (1 / (2 * Real.pi : ℂ)) *
          (∫ t in T₀..T, g t * ∑' m : ℕ, LSeries.term b ((c : ℂ) + (t : ℂ) * I) m) -
        ∑ m ∈ Finset.Icc m_lo m_hi, b m * (((Real.log (m : ℝ)) ^ k : ℝ) : ℂ) =
      ∑' m : ℕ, (termSeq m - mainSeq m) := by
    rw [hinter, ← tsum_mul_left, ← hmain_tsum, ← hterm_sum.tsum_sub hsum_mainSeq]
  rw [show (1 / (2 * Real.pi : ℂ)) *
        (∫ t in T₀..T, RiemannZeta.chiFactor (1 - (c : ℂ) - (t : ℂ) * I) *
          (((Real.log (t / (2 * Real.pi))) ^ k : ℝ) : ℂ) *
          (∑' m : ℕ, LSeries.term b ((c : ℂ) + (t : ℂ) * I) m)) =
      (1 / (2 * Real.pi : ℂ)) *
        (∫ t in T₀..T, g t * ∑' m : ℕ, LSeries.term b ((c : ℂ) + (t : ℂ) * I) m) from rfl]
  rw [hlhs_eq]
  have hnorm_tsum_le : ‖∑' m : ℕ, (termSeq m - mainSeq m)‖ ≤ ∑' m : ℕ, errSeq m :=
    (norm_tsum_le_tsum_norm hdiff_sum.norm).trans (hdiff_sum.norm.tsum_le_tsum hdiff_le herr_sum)
  let finPiece : ℕ → ℝ := fun m ↦
    errSeq m - ‖LSeries.term b (c : ℂ) m‖ * (C₁ * spWeight c k T)
  have hfinPiece_zero : ∀ m : ℕ, m ∉ Finset.Icc 1 N₁ → finPiece m = 0 := by
    intro m hm_not
    by_cases hm0 : m = 0
    · subst hm0; simp [finPiece, errSeq]
    · have hgt : N₁ < m := by
        by_contra hle; push Not at hle
        exact hm_not (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hm0, hle⟩)
      have h2T : 2 * T ≤ 2 * Real.pi * (m : ℝ) := by
        have := (div_lt_iff₀ hpi_pos).mp (Nat.lt_of_floor_lt hgt); linarith
      have hor : 2 * Real.pi * (m : ℝ) ≤ T₀ / 2 ∨ 2 * T ≤ 2 * Real.pi * (m : ℝ) := Or.inr h2T
      dsimp only [finPiece, errSeq]
      simp only [hm0, ↓reduceIte, stationaryPhaseSingleErr_def, hor, sub_self]
  have herr_tsum_eq : ∑' m : ℕ, errSeq m =
      C₁ * spWeight c k T * (∑' m : ℕ, ‖LSeries.term b (c : ℂ) m‖) +
        ∑ m ∈ Finset.Icc 1 N₁, finPiece m := by
    have hsum_wT : Summable (fun m : ℕ ↦ ‖LSeries.term b (c : ℂ) m‖ * (C₁ * spWeight c k T)) :=
      hsum.norm.mul_right _
    have hsum_fp : Summable finPiece := herr_sum.sub hsum_wT
    have hfp_tsum : ∑' m : ℕ, finPiece m = ∑ m ∈ Finset.Icc 1 N₁, finPiece m :=
      tsum_eq_sum hfinPiece_zero
    have heq_add : ∀ m : ℕ, errSeq m =
        ‖LSeries.term b (c : ℂ) m‖ * (C₁ * spWeight c k T) + finPiece m := fun m ↦ by
      dsimp only [finPiece]; ring
    simp_rw [heq_add]
    rw [hsum_wT.tsum_add hsum_fp, tsum_mul_right, hfp_tsum]; ring
  have hfp_le : ∑ m ∈ Finset.Icc 1 N₁, finPiece m ≤
      8 * C₁ * K_p * B_max * (T₀ + Real.sqrt T * (1 + Real.log T)) * (Real.log T) ^ k.toNat := by
    have h1 : ∀ m ∈ Finset.Icc 1 N₁, finPiece m ≤ spMajTerm B C₁ T₀ T B_max k m := fun m hm ↦ by
      dsimp only [finPiece, errSeq]
      have hm0 : m ≠ 0 := by have := (Finset.mem_Icc.mp hm).1; omega
      simp only [hm0, ↓reduceIte, LSeries.norm_term_eq, Complex.ofReal_re]
      rw [← mul_sub]
      exact spFinPiece_le_spMajTerm hB hC₁_pos hT₀ hT hc hB_max hm (hbm m hm)
    exact (Finset.sum_le_sum h1).trans (sum_spMajTerm_le hC₁_pos hT₀ hT hB_max)
  refine hnorm_tsum_le.trans ?_
  rw [herr_tsum_eq]
  have hsp_eq : spWeight c k T =
      (T / (2 * Real.pi)) ^ (c - 1 / 2) * (Real.log (T / (2 * Real.pi))) ^ k := spWeight_def _ _ _
  rw [hsp_eq]
  have htsum_nn : 0 ≤ ∑' m : ℕ, ‖LSeries.term b (c : ℂ) m‖ := tsum_nonneg fun _ ↦ norm_nonneg _
  have hwT_nn : 0 ≤ (T / (2 * Real.pi)) ^ (c - 1 / 2) * (Real.log (T / (2 * Real.pi))) ^ k :=
    hsp_eq ▸ (spWeight_pos (by linarith)).le
  have hrem_nn : 0 ≤ B_max * (T₀ + Real.sqrt T * (1 + Real.log T)) * (Real.log T) ^ k.toNat := by
    have hlogT : 0 ≤ Real.log T := Real.log_nonneg (by linarith [Real.two_le_pi])
    positivity
  have hK_nn : 0 ≤ 8 * K_p := by positivity
  calc C₁ * ((T / (2 * Real.pi)) ^ (c - 1 / 2) * (Real.log (T / (2 * Real.pi))) ^ k) *
          (∑' m : ℕ, ‖LSeries.term b (c : ℂ) m‖) + ∑ m ∈ Finset.Icc 1 N₁, finPiece m
      ≤ C₁ * ((T / (2 * Real.pi)) ^ (c - 1 / 2) * (Real.log (T / (2 * Real.pi))) ^ k) *
          (∑' m : ℕ, ‖LSeries.term b (c : ℂ) m‖) +
          8 * C₁ * K_p * B_max * (T₀ + Real.sqrt T * (1 + Real.log T)) * (Real.log T) ^ k.toNat :=
        add_le_add_right hfp_le _
    _ ≤ C₁ * (1 + 8 * K_p) * ((∑' m : ℕ, ‖LSeries.term b (c : ℂ) m‖) *
            (T / (2 * Real.pi)) ^ (c - 1 / 2) * (Real.log (T / (2 * Real.pi))) ^ k +
          B_max * (T₀ + Real.sqrt T * (1 + Real.log T)) * (Real.log T) ^ k.toNat) := by
        have hA : 0 ≤ (∑' m : ℕ, ‖LSeries.term b (c : ℂ) m‖) *
            (T / (2 * Real.pi)) ^ (c - 1 / 2) * (Real.log (T / (2 * Real.pi))) ^ k := by
          rw [mul_assoc]; exact mul_nonneg htsum_nn hwT_nn
        nlinarith [mul_nonneg (mul_nonneg hC₁_pos.le hK_nn) hA,
          mul_nonneg hC₁_pos.le hrem_nn]

/-- **Quantitative uniform stationary phase theorem for negative powers**: for every `r : ℕ`,
there exists `C > 0` (independent of `T₀`, `T`, `c ∈ (1, 2]`, `b`) such that for all `T₀ ≥ 4 * π`,
`T ≥ 2 * T₀`, `c ∈ (1, 2]`, `b : ℕ → ℂ` with `LSeriesSummable b c`, and `B_max ≥ 0` bounding
`‖b m‖` for `1 ≤ m ≤ ⌊T / π⌋₊`,
`‖(1 / (2 * π)) * ∫_{T₀}^T χ(1 - c - i t) (log (t / (2 * π))) ^ (-r) L(b, c + i t) dt -
    ∑_{⌈T₀ / (2 * π)⌉₊ ≤ m ≤ ⌊T / (2 * π)⌋₊} b m * (log m) ^ (-r)‖ ≤
  C * ((∑' m, ‖LSeries.term b c m‖) * (T / (2 * π)) ^ (c - 1 / 2) * (log (T / (2 * π))) ^ (-r) +
    B_max * (T₀ + √T * (1 + log T)))`.
Designed for direct application to `J_0` (`r = 0`) and `J_r` (`r ≥ 1`) with `c = 1 + 1 / log T`
and `T₀ = 100` or `T₀ = T ^ (1 / 4 : ℝ)`. -/
theorem stationaryPhase_negPow_quant (r : ℕ) :
    ∃ C > 0, ∀ T₀ T : ℝ, 4 * Real.pi ≤ T₀ → 2 * T₀ ≤ T →
      ∀ c ∈ Set.Ioc (1 : ℝ) 2, ∀ b : ℕ → ℂ, LSeriesSummable b (c : ℂ) →
      ∀ B_max : ℝ, 0 ≤ B_max → (∀ m ∈ Finset.Icc 1 ⌊T / Real.pi⌋₊, ‖b m‖ ≤ B_max) →
      ‖(1 / (2 * Real.pi : ℂ)) *
          (∫ t in T₀..T, RiemannZeta.chiFactor (1 - (c : ℂ) - (t : ℂ) * I) *
            (((Real.log (t / (2 * Real.pi))) ^ (-(r : ℤ)) : ℝ) : ℂ) *
            (∑' m : ℕ, LSeries.term b ((c : ℂ) + (t : ℂ) * I) m)) -
        ∑ m ∈ Finset.Icc ⌈T₀ / (2 * Real.pi)⌉₊ ⌊T / (2 * Real.pi)⌋₊,
          b m * (((Real.log (m : ℝ)) ^ (-(r : ℤ)) : ℝ) : ℂ)‖ ≤
      C * ((∑' m : ℕ, ‖LSeries.term b (c : ℂ) m‖) *
            (T / (2 * Real.pi)) ^ (c - 1 / 2) * (Real.log (T / (2 * Real.pi))) ^ (-(r : ℤ)) +
          B_max * (T₀ + Real.sqrt T * (1 + Real.log T))) := by
  obtain ⟨C, hC_pos, hC⟩ := stationaryPhase_quant (B := 2) (le_refl 2) (-(r : ℤ))
  refine ⟨C, hC_pos, fun T₀ T hT₀ hT c hc b hsum B_max hB_max hbm ↦ ?_⟩
  have htoNat : (-(r : ℤ)).toNat = 0 := by omega
  have hbd := hC T₀ T hT₀ hT c hc b hsum B_max hB_max hbm
  rwa [htoNat, pow_zero, mul_one] at hbd

/-! ### Section 3: Asymptotic `=O[atTop]` stationary phase lemmas -/

private lemma lseriesSummable_of_forall_eps {c : ℝ} (hc : 1 < c) {b : ℕ → ℂ}
    (hb : ∀ ε : ℝ, 0 < ε → b =O[atTop] fun m : ℕ ↦ (m : ℝ) ^ ε) :
    LSeriesSummable b (c : ℂ) := by
  refine LSeriesSummable_of_isBigO_rpow (x := (c + 1) / 2) ?_ ?_
  · simp only [Complex.ofReal_re]; linarith
  · refine (hb ((c - 1) / 2) (by linarith)).congr' (Eventually.of_forall fun _ ↦ rfl) ?_
    filter_upwards with m
    congr 1; ring

private lemma tendsto_rpow_neg_mul_log_pow_zero {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    Tendsto (fun T : ℝ ↦ T ^ (-δ) * (Real.log T) ^ n) atTop (𝓝 0) := by
  have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n
  have hcomp : Tendsto (fun T : ℝ ↦
      (δ * Real.log T) ^ n * Real.exp (-(δ * Real.log T))) atTop (𝓝 0) :=
    h.comp ((tendsto_id.const_mul_atTop hδ).comp Real.tendsto_log_atTop)
  have hmul : Tendsto (fun T : ℝ ↦
      (δ⁻¹ ^ n) * ((δ * Real.log T) ^ n * Real.exp (-(δ * Real.log T)))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hcomp.const_mul (δ⁻¹ ^ n)
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT1
  have hexp : Real.exp (-(δ * Real.log T)) = T ^ (-δ) := by
    rw [Real.rpow_def_of_pos (by linarith)]; ring_nf
  have hcancel : δ⁻¹ ^ n * (δ * Real.log T) ^ n = (Real.log T) ^ n := by
    rw [← mul_pow, ← mul_assoc, inv_mul_cancel₀ hδ.ne', one_mul]
  rw [hexp, ← mul_assoc, hcancel, mul_comm]

private lemma stationaryPhase_cutoff_isBigO_aux {c T₀ : ℝ} (hc : 1 < c) (hT₀ : 4 * Real.pi ≤ T₀)
    (k : ℤ) {b : ℕ → ℂ} (hb : ∀ ε : ℝ, 0 < ε → b =O[atTop] fun m : ℕ ↦ (m : ℝ) ^ ε) :
    (fun T : ℝ ↦
      (1 / (2 * Real.pi : ℂ)) *
        (∫ t in T₀..T, RiemannZeta.chiFactor (1 - (c : ℂ) - (t : ℂ) * I) *
          (((Real.log (t / (2 * Real.pi))) ^ k : ℝ) : ℂ) *
          (∑' m : ℕ, LSeries.term b ((c : ℂ) + (t : ℂ) * I) m)) -
      ∑ m ∈ Finset.Icc ⌈T₀ / (2 * Real.pi)⌉₊ ⌊T / (2 * Real.pi)⌋₊,
        b m * (((Real.log (m : ℝ)) ^ k : ℝ) : ℂ))
      =O[atTop] (fun T : ℝ ↦ T ^ (c - 1 / 2) * (Real.log T) ^ k) := by
  have hT₀_pos : 0 < T₀ := by linarith [Real.pi_pos]
  set ε : ℝ := (c - 1) / 4
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  obtain ⟨C_ε, hC_ε_pos, hC_ε⟩ := (hb ε hε_pos).exists_pos
  obtain ⟨N₀, hN₀_raw⟩ := eventually_atTop.mp hC_ε.bound
  have hN₀ : ∀ m : ℕ, N₀ ≤ m → ‖b m‖ ≤ C_ε * (m : ℝ) ^ ε := fun m hm ↦ by
    have h1 := hN₀_raw m hm
    rwa [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) ε)] at h1
  set M_lo : ℝ := ∑ m ∈ Finset.range (N₀ + 1), ‖b m‖
  have hM_nn : 0 ≤ M_lo := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hb_all : ∀ m : ℕ, 1 ≤ m → ‖b m‖ ≤ M_lo + C_ε * (m : ℝ) ^ ε := fun m _ ↦ by
    by_cases hmN : N₀ ≤ m
    · exact (hN₀ m hmN).trans (le_add_of_nonneg_left hM_nn)
    · push Not at hmN
      have hmem : m ∈ Finset.range (N₀ + 1) := Finset.mem_range.mpr (by omega)
      have hle := Finset.single_le_sum (f := fun i : ℕ ↦ ‖b i‖) (fun _ _ ↦ norm_nonneg _) hmem
      exact hle.trans (le_add_of_nonneg_right (mul_nonneg hC_ε_pos.le
        (Real.rpow_nonneg (Nat.cast_nonneg m) ε)))
  have hsum : LSeriesSummable b (c : ℂ) := lseriesSummable_of_forall_eps hc hb
  set B : ℝ := max c 2
  have hB : 2 ≤ B := le_max_right _ _
  have hcB : c ∈ Set.Ioc (1 : ℝ) B := ⟨hc, le_max_left _ _⟩
  obtain ⟨C_q, hC_q_pos, hC_q⟩ := stationaryPhase_quant hB k
  set S_b : ℝ := ∑' m : ℕ, ‖LSeries.term b (c : ℂ) m‖
  have hS_b_nn : 0 ≤ S_b := tsum_nonneg fun _ ↦ norm_nonneg _
  set T_cut : ℝ := max (2 * T₀) (max (4 * Real.pi ^ 2) (Real.exp 2))
  have hlog_ratio : ∀ T : ℝ, T_cut ≤ T →
      (Real.log (T / (2 * Real.pi))) ^ k ≤ (2 : ℝ) ^ k.natAbs * (Real.log T) ^ k := by
    intro T hT
    have hT_ge_4pi2 : 4 * Real.pi ^ 2 ≤ T :=
      hT.trans' (le_trans (le_max_left _ _) (le_max_right _ _))
    have hT_ge_exp2 : Real.exp 2 ≤ T :=
      hT.trans' (le_trans (le_max_right _ _) (le_max_right _ _))
    have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos 2) hT_ge_exp2
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    have hlogT_ge_half : Real.log T / 2 ≤ Real.log (T / (2 * Real.pi)) := by
      have h1 : (2 * Real.pi) ^ 2 ≤ T := by nlinarith
      have h2 : 2 * Real.log (2 * Real.pi) ≤ Real.log T := by
        calc 2 * Real.log (2 * Real.pi) = Real.log ((2 * Real.pi) ^ 2) := by
              rw [Real.log_pow]; norm_num
          _ ≤ Real.log T := Real.log_le_log (by positivity) h1
      rw [Real.log_div hT_pos.ne' h2pi_pos.ne']; linarith
    have hlogT_pos : 0 < Real.log T := by
      have := Real.log_le_log (Real.exp_pos 2) hT_ge_exp2
      rw [Real.log_exp] at this; linarith
    have hlog_le : Real.log (T / (2 * Real.pi)) ≤ Real.log T :=
      Real.log_le_log (by positivity) (div_le_self hT_pos.le (by linarith [Real.two_le_pi]))
    have hlog_div_pos : 0 < Real.log (T / (2 * Real.pi)) := by linarith
    cases k with
    | ofNat n =>
      have h1 := pow_le_pow_left₀ hlog_div_pos.le hlog_le n
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast, Int.natAbs_natCast]
      nlinarith [pow_nonneg hlogT_pos.le n]
    | negSucc n =>
      rw [zpow_negSucc, zpow_negSucc, Int.natAbs_negSucc, Nat.succ_eq_add_one]
      have hpow := pow_le_pow_left₀ (by positivity) hlogT_ge_half (n + 1)
      rw [div_pow] at hpow
      have hinv := inv_anti₀ (div_pos (pow_pos hlogT_pos (n + 1)) (by positivity)) hpow
      rw [inv_div] at hinv
      exact hinv.trans_eq (by ring)
  have hdecay : Tendsto (fun T : ℝ ↦
      (M_lo + C_ε * T ^ ε) * (T₀ + Real.sqrt T * (1 + Real.log T)) * (Real.log T) ^ k.toNat /
        (T ^ (c - 1 / 2) * (Real.log T) ^ k)) atTop (𝓝 0) := by
    have hl1 := tendsto_rpow_neg_mul_log_pow_zero (δ := (c - 1) / 2) (by linarith)
      (k.toNat + k.natAbs + 1)
    have hl2 : Tendsto (fun T : ℝ ↦
        ((M_lo + C_ε) * (T₀ + 2)) *
          (T ^ (-((c - 1) / 2)) * (Real.log T) ^ (k.toNat + k.natAbs + 1))) atTop (𝓝 0) := by
      simpa only [mul_zero] using hl1.const_mul ((M_lo + C_ε) * (T₀ + 2))
    refine squeeze_zero' ?_ ?_ hl2
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT1
      have hlog_pos : 0 < Real.log T := Real.log_pos hT1
      positivity
    · filter_upwards [eventually_ge_atTop (Real.exp 2)] with T hTe
      have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos 2) hTe
      have hlog1 : 1 ≤ Real.log T := by
        have := Real.log_le_log (Real.exp_pos 2) hTe
        rw [Real.log_exp] at this; linarith
      have hT1 : 1 ≤ T := by
        have : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
        linarith
      have hTε : 1 ≤ T ^ ε := Real.one_le_rpow hT1 hε_pos.le
      have hT_half : T ^ (-(1 / 2 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hT1 (by norm_num)
      have h1 : M_lo + C_ε * T ^ ε ≤ (M_lo + C_ε) * T ^ ε := by nlinarith
      have h2 : T₀ * T ^ (-(1 / 2 : ℝ)) + 1 + Real.log T ≤ (T₀ + 2) * Real.log T := by
        have : T₀ * T ^ (-(1 / 2 : ℝ)) ≤ T₀ := mul_le_of_le_one_right hT₀_pos.le hT_half
        nlinarith
      have hpow_add : T ^ ε * T ^ (-(c - 1)) ≤ T ^ (-((c - 1) / 2)) := by
        rw [← Real.rpow_add hT_pos]
        exact Real.rpow_le_rpow_of_exponent_le hT1 (by dsimp only [ε]; linarith)
      have hT_split : T ^ (c - 1 / 2) = T ^ (1 / 2 : ℝ) * T ^ (c - 1) := by
        rw [← Real.rpow_add hT_pos]; ring_nf
      have hlog_inv : ((Real.log T) ^ k)⁻¹ ≤ (Real.log T) ^ k.natAbs := by
        cases k with
        | ofNat n =>
          rw [Int.ofNat_eq_natCast, zpow_natCast, Int.natAbs_natCast]
          have hpow1 : 1 ≤ (Real.log T) ^ n := one_le_pow₀ hlog1
          exact (inv_le_one_of_one_le₀ hpow1).trans hpow1
        | negSucc n =>
          rw [zpow_negSucc, Int.natAbs_negSucc, inv_inv, Nat.succ_eq_add_one]
      have hsqrt_eq : (T₀ + Real.sqrt T * (1 + Real.log T)) * T ^ (-(1 / 2 : ℝ)) =
          T₀ * T ^ (-(1 / 2 : ℝ)) + 1 + Real.log T := by
        rw [Real.rpow_neg hT_pos.le, ← Real.sqrt_eq_rpow]
        field_simp [(Real.sqrt_pos.mpr hT_pos).ne']
        ring
      rw [div_eq_mul_inv, hT_split, mul_inv, mul_inv,
        ← Real.rpow_neg hT_pos.le, ← Real.rpow_neg hT_pos.le]
      calc (M_lo + C_ε * T ^ ε) * (T₀ + Real.sqrt T * (1 + Real.log T)) * (Real.log T) ^ k.toNat *
            (T ^ (-(1 / 2 : ℝ)) * T ^ (-(c - 1)) * ((Real.log T) ^ k)⁻¹)
          ≤ (M_lo + C_ε * T ^ ε) * (T₀ + Real.sqrt T * (1 + Real.log T)) * (Real.log T) ^ k.toNat *
              (T ^ (-(1 / 2 : ℝ)) * T ^ (-(c - 1)) * (Real.log T) ^ k.natAbs) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul_of_nonneg_left hlog_inv (by positivity)
        _ = (M_lo + C_ε * T ^ ε) * ((T₀ + Real.sqrt T * (1 + Real.log T)) * T ^ (-(1 / 2 : ℝ))) *
              ((Real.log T) ^ k.toNat * (Real.log T) ^ k.natAbs) * T ^ (-(c - 1)) := by ring
        _ = (M_lo + C_ε * T ^ ε) * (T₀ * T ^ (-(1 / 2 : ℝ)) + 1 + Real.log T) *
              (Real.log T) ^ (k.toNat + k.natAbs) * T ^ (-(c - 1)) := by
            rw [hsqrt_eq, ← pow_add]
        _ ≤ ((M_lo + C_ε) * T ^ ε) * ((T₀ + 2) * Real.log T) *
              (Real.log T) ^ (k.toNat + k.natAbs) * T ^ (-(c - 1)) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
              (by positivity)
            exact mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = ((M_lo + C_ε) * (T₀ + 2)) *
              ((T ^ ε * T ^ (-(c - 1))) * (Real.log T) ^ (k.toNat + k.natAbs + 1)) := by
            rw [pow_succ]; ring
        _ ≤ ((M_lo + C_ε) * (T₀ + 2)) *
              (T ^ (-((c - 1) / 2)) * (Real.log T) ^ (k.toNat + k.natAbs + 1)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul_of_nonneg_right hpow_add (by positivity)
  have hdec_ev : ∀ᶠ T in atTop,
      (M_lo + C_ε * T ^ ε) * (T₀ + Real.sqrt T * (1 + Real.log T)) * (Real.log T) ^ k.toNat ≤
        T ^ (c - 1 / 2) * (Real.log T) ^ k := by
    filter_upwards [hdecay.eventually_le_const zero_lt_one, eventually_ge_atTop T_cut] with
      T hle hTc
    have hT_ge_exp2 : Real.exp 2 ≤ T :=
      hTc.trans' (le_trans (le_max_right _ _) (le_max_right _ _))
    have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos 2) hT_ge_exp2
    have hlog_pos : 0 < Real.log T := by
      have := Real.log_le_log (Real.exp_pos 2) hT_ge_exp2
      rw [Real.log_exp] at this; linarith
    have hden_pos : 0 < T ^ (c - 1 / 2) * (Real.log T) ^ k :=
      mul_pos (Real.rpow_pos_of_pos hT_pos _) (zpow_pos hlog_pos k)
    exact (div_le_one hden_pos).mp hle
  set K_out : ℝ := C_q * (S_b * (2 * Real.pi) ^ (-(c - 1 / 2)) * (2 : ℝ) ^ k.natAbs + 1)
  refine IsBigO.of_bound K_out ?_
  filter_upwards [hdec_ev, eventually_ge_atTop T_cut] with T hdec hTc
  have hT_ge2T₀ : 2 * T₀ ≤ T := hTc.trans' (le_max_left _ _)
  have hT_ge_exp2 : Real.exp 2 ≤ T :=
    hTc.trans' (le_trans (le_max_right _ _) (le_max_right _ _))
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos 2) hT_ge_exp2
  have hlog_pos : 0 < Real.log T := by
    have := Real.log_le_log (Real.exp_pos 2) hT_ge_exp2
    rw [Real.log_exp] at this; linarith
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hB_max_nn : 0 ≤ M_lo + C_ε * T ^ ε := by positivity
  have hbm : ∀ m ∈ Finset.Icc 1 ⌊T / Real.pi⌋₊, ‖b m‖ ≤ M_lo + C_ε * T ^ ε := fun m hm ↦ by
    rcases Finset.mem_Icc.mp hm with ⟨hm1, hmN⟩
    have hm_le_div : (m : ℝ) ≤ T / Real.pi :=
      (Nat.le_floor_iff (div_nonneg hT_pos.le Real.pi_pos.le)).mp hmN
    have hm_le : (m : ℝ) ≤ T := hm_le_div.trans
      (div_le_self hT_pos.le (by linarith [Real.two_le_pi]))
    exact (hb_all m hm1).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg m) hm_le hε_pos.le) hC_ε_pos.le))
  have hq := hC_q T₀ T hT₀ hT_ge2T₀ c hcB b hsum (M_lo + C_ε * T ^ ε) hB_max_nn hbm
  have hrpow_eq : (T / (2 * Real.pi)) ^ (c - 1 / 2) =
      (2 * Real.pi) ^ (-(c - 1 / 2)) * T ^ (c - 1 / 2) := by
    rw [Real.div_rpow hT_pos.le h2pi_pos.le, Real.rpow_neg h2pi_pos.le, div_eq_mul_inv, mul_comm]
  have hlog_bd := hlog_ratio T hTc
  have hnorm_eq : ‖T ^ (c - 1 / 2) * (Real.log T) ^ k‖ = T ^ (c - 1 / 2) * (Real.log T) ^ k :=
    Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hT_pos.le _) (zpow_nonneg hlog_pos.le k))
  rw [hnorm_eq]
  calc ‖_‖ ≤ C_q * (S_b * (T / (2 * Real.pi)) ^ (c - 1 / 2) * (Real.log (T / (2 * Real.pi))) ^ k +
            (M_lo + C_ε * T ^ ε) * (T₀ + Real.sqrt T * (1 + Real.log T)) *
              (Real.log T) ^ k.toNat) := hq
    _ ≤ C_q * (S_b * ((2 * Real.pi) ^ (-(c - 1 / 2)) * T ^ (c - 1 / 2)) *
            ((2 : ℝ) ^ k.natAbs * (Real.log T) ^ k) +
          T ^ (c - 1 / 2) * (Real.log T) ^ k) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ hdec) hC_q_pos.le
        rw [hrpow_eq]
        exact mul_le_mul_of_nonneg_left hlog_bd (mul_nonneg hS_b_nn (by positivity))
    _ = K_out * (T ^ (c - 1 / 2) * (Real.log T) ^ k) := by dsimp only [K_out]; ring

/-- **Repaired Lemma `\ref{lem:StatPhase}` (`k : ℤ`, cutoff `T₀ ≥ 4 * π`)**: for fixed `c > 1`,
`T₀ ≥ 4 * π`, `k : ℤ`, and any sequence `b : ℕ → ℂ` with `b m = O(m^ε)` for all `ε > 0`,
`(1 / (2 * π)) * ∫ t in T₀..T, χ(1 - c - i t) * (log (t / (2 * π))) ^ k * L(b, c + i t) =
  ∑ m ∈ Finset.Icc ⌈T₀ / (2 * π)⌉₊ ⌊T / (2 * π)⌋₊, b m * (log m) ^ k +
    O(T ^ (c - 1 / 2) * (log T) ^ k)` as `T → ∞`. -/
theorem stationaryPhase_int_cutoff {c T₀ : ℝ} (hc : 1 < c) (hT₀ : 4 * Real.pi ≤ T₀) (k : ℤ)
    {b : ℕ → ℂ} (hb : ∀ ε : ℝ, 0 < ε → b =O[atTop] fun m : ℕ ↦ (m : ℝ) ^ ε) :
    (fun T : ℝ ↦
      (1 / (2 * Real.pi : ℂ)) *
        (∫ t in T₀..T, RiemannZeta.chiFactor (1 - (c : ℂ) - (t : ℂ) * I) *
          (((Real.log (t / (2 * Real.pi))) ^ k : ℝ) : ℂ) *
          (∑' m : ℕ, LSeries.term b ((c : ℂ) + (t : ℂ) * I) m)) -
      ∑ m ∈ Finset.Icc ⌈T₀ / (2 * Real.pi)⌉₊ ⌊T / (2 * Real.pi)⌋₊,
        b m * (((Real.log (m : ℝ)) ^ k : ℝ) : ℂ))
      =O[atTop] (fun T : ℝ ↦ T ^ (c - 1 / 2) * (Real.log T) ^ k) :=
  stationaryPhase_cutoff_isBigO_aux hc hT₀ k hb

private lemma isBigO_const_rpow_mul_log_zpow {c : ℝ} (hc : 1 < c) (k : ℤ) (C : ℂ) :
    (fun _T : ℝ ↦ C) =O[atTop] (fun T : ℝ ↦ T ^ (c - 1 / 2) * (Real.log T) ^ k) := by
  refine IsBigO.of_bound ‖C‖ ?_
  have hlim : Tendsto (fun T : ℝ ↦ T ^ (c - 1 / 2) * (Real.log T) ^ k) atTop atTop := by
    have hr_pos : 0 < (c - 1 / 2) / 2 := by linarith
    have h1 : Tendsto (fun T : ℝ ↦ T ^ ((c - 1 / 2) / 2)) atTop atTop :=
      tendsto_rpow_atTop hr_pos
    have hpow := tendsto_rpow_neg_mul_log_pow_zero hr_pos k.natAbs
    have h2 : ∀ᶠ T in atTop, (1 : ℝ) ≤ T ^ ((c - 1 / 2) / 2) * (Real.log T) ^ k := by
      filter_upwards [hpow.eventually_le_const zero_lt_one,
        eventually_ge_atTop (Real.exp 2)] with T hle hTe
      have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos 2) hTe
      have hlog1 : 1 ≤ Real.log T := by
        have := Real.log_le_log (Real.exp_pos 2) hTe
        rw [Real.log_exp] at this; linarith
      have hlogk : ((Real.log T) ^ k)⁻¹ ≤ (Real.log T) ^ k.natAbs := by
        cases k with
        | ofNat n =>
          rw [Int.ofNat_eq_natCast, zpow_natCast, Int.natAbs_natCast]
          have hpow1 : 1 ≤ (Real.log T) ^ n := one_le_pow₀ hlog1
          exact (inv_le_one_of_one_le₀ hpow1).trans hpow1
        | negSucc n =>
          rw [zpow_negSucc, Int.natAbs_negSucc, inv_inv, Nat.succ_eq_add_one]
      have hmul : T ^ (-((c - 1 / 2) / 2)) * ((Real.log T) ^ k)⁻¹ ≤ 1 := by
        calc T ^ (-((c - 1 / 2) / 2)) * ((Real.log T) ^ k)⁻¹
            ≤ T ^ (-((c - 1 / 2) / 2)) * (Real.log T) ^ k.natAbs :=
              mul_le_mul_of_nonneg_left hlogk (Real.rpow_nonneg hT_pos.le _)
          _ ≤ 1 := hle
      have hpos_den : 0 < T ^ ((c - 1 / 2) / 2) * (Real.log T) ^ k :=
        mul_pos (Real.rpow_pos_of_pos hT_pos _) (zpow_pos (by linarith) k)
      rw [Real.rpow_neg hT_pos.le, ← mul_inv, ← one_div, div_le_one hpos_den] at hmul
      exact hmul
    refine tendsto_atTop_mono' atTop ?_ h1
    filter_upwards [h2, eventually_gt_atTop (1 : ℝ)] with T hT2 hT1
    have hT_pos : 0 < T := by linarith
    have hsplit : T ^ (c - 1 / 2) = T ^ ((c - 1 / 2) / 2) * T ^ ((c - 1 / 2) / 2) := by
      rw [← Real.rpow_add hT_pos]; ring_nf
    calc T ^ ((c - 1 / 2) / 2)
        = T ^ ((c - 1 / 2) / 2) * 1 := (mul_one _).symm
      _ ≤ T ^ ((c - 1 / 2) / 2) * (T ^ ((c - 1 / 2) / 2) * (Real.log T) ^ k) :=
          mul_le_mul_of_nonneg_left hT2 (Real.rpow_nonneg hT_pos.le _)
      _ = T ^ (c - 1 / 2) * (Real.log T) ^ k := by rw [hsplit, mul_assoc]
  filter_upwards [hlim.eventually_ge_atTop 1] with T hT1
  rw [Real.norm_of_nonneg (by linarith)]
  nlinarith [norm_nonneg C]

/-- **Repaired Lemma `\ref{lem:StatPhase}` (`k : ℤ`, sum starting at `m = 2`)**: the same
asymptotic with the main sum running over `Finset.Icc 2 ⌊T / (2 * π)⌋₊`, matching the paper's
`2 ≤ n ≤ T / (2 * π)` convention for `J_k`. -/
theorem stationaryPhase_int_cutoff_from_two {c T₀ : ℝ} (hc : 1 < c) (hT₀ : 4 * Real.pi ≤ T₀)
    (k : ℤ) {b : ℕ → ℂ} (hb : ∀ ε : ℝ, 0 < ε → b =O[atTop] fun m : ℕ ↦ (m : ℝ) ^ ε) :
    (fun T : ℝ ↦
      (1 / (2 * Real.pi : ℂ)) *
        (∫ t in T₀..T, RiemannZeta.chiFactor (1 - (c : ℂ) - (t : ℂ) * I) *
          (((Real.log (t / (2 * Real.pi))) ^ k : ℝ) : ℂ) *
          (∑' m : ℕ, LSeries.term b ((c : ℂ) + (t : ℂ) * I) m)) -
      ∑ m ∈ Finset.Icc 2 ⌊T / (2 * Real.pi)⌋₊,
        b m * (((Real.log (m : ℝ)) ^ k : ℝ) : ℂ))
      =O[atTop] (fun T : ℝ ↦ T ^ (c - 1 / 2) * (Real.log T) ^ k) := by
  set m_lo : ℕ := ⌈T₀ / (2 * Real.pi)⌉₊
  have hm_lo_ge2 : 2 ≤ m_lo := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, Nat.succ_le_iff, Nat.lt_ceil, Nat.cast_one]
    rw [lt_div_iff₀ (by positivity)]; linarith [Real.pi_pos]
  have hconst := isBigO_const_rpow_mul_log_zpow hc k
    (∑ m ∈ Finset.Ico 2 m_lo, b m * (((Real.log (m : ℝ)) ^ k : ℝ) : ℂ))
  have heq : (fun T : ℝ ↦
      (1 / (2 * Real.pi : ℂ)) *
        (∫ t in T₀..T, RiemannZeta.chiFactor (1 - (c : ℂ) - (t : ℂ) * I) *
          (((Real.log (t / (2 * Real.pi))) ^ k : ℝ) : ℂ) *
          (∑' m : ℕ, LSeries.term b ((c : ℂ) + (t : ℂ) * I) m)) -
      ∑ m ∈ Finset.Icc 2 ⌊T / (2 * Real.pi)⌋₊,
        b m * (((Real.log (m : ℝ)) ^ k : ℝ) : ℂ)) =ᶠ[atTop]
      (fun T : ℝ ↦
        ((1 / (2 * Real.pi : ℂ)) *
          (∫ t in T₀..T, RiemannZeta.chiFactor (1 - (c : ℂ) - (t : ℂ) * I) *
            (((Real.log (t / (2 * Real.pi))) ^ k : ℝ) : ℂ) *
            (∑' m : ℕ, LSeries.term b ((c : ℂ) + (t : ℂ) * I) m)) -
        ∑ m ∈ Finset.Icc m_lo ⌊T / (2 * Real.pi)⌋₊,
          b m * (((Real.log (m : ℝ)) ^ k : ℝ) : ℂ)) -
        ∑ m ∈ Finset.Ico 2 m_lo, b m * (((Real.log (m : ℝ)) ^ k : ℝ) : ℂ)) := by
    filter_upwards [eventually_ge_atTop (2 * Real.pi * (m_lo : ℝ))] with T hT
    have hT_nn : 0 ≤ T := by
      have : 0 ≤ 2 * Real.pi * (m_lo : ℝ) := by positivity
      linarith
    have hm_le : m_lo ≤ ⌊T / (2 * Real.pi)⌋₊ :=
      (Nat.le_floor_iff (div_nonneg hT_nn (by positivity))).mpr
        ((le_div_iff₀ (by positivity)).mpr (by linarith))
    have hsplit : ∑ m ∈ Finset.Icc 2 ⌊T / (2 * Real.pi)⌋₊,
          b m * (((Real.log (m : ℝ)) ^ k : ℝ) : ℂ) =
        ∑ m ∈ Finset.Ico 2 m_lo, b m * (((Real.log (m : ℝ)) ^ k : ℝ) : ℂ) +
        ∑ m ∈ Finset.Icc m_lo ⌊T / (2 * Real.pi)⌋₊,
          b m * (((Real.log (m : ℝ)) ^ k : ℝ) : ℂ) := by
      have hunion : Finset.Ico 2 m_lo ∪ Finset.Icc m_lo ⌊T / (2 * Real.pi)⌋₊ =
          Finset.Icc 2 ⌊T / (2 * Real.pi)⌋₊ := by
        ext m; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_Icc]; omega
      have hdisj : Disjoint (Finset.Ico 2 m_lo) (Finset.Icc m_lo ⌊T / (2 * Real.pi)⌋₊) := by
        rw [Finset.disjoint_left]; intro m h1 h2
        simp only [Finset.mem_Ico, Finset.mem_Icc] at h1 h2; omega
      rw [← hunion, Finset.sum_union hdisj]
    rw [hsplit]; ring
  exact ((stationaryPhase_int_cutoff hc hT₀ k hb).sub hconst).congr' heq.symm
    (Eventually.of_forall fun _ ↦ rfl)

/-- **Original Lemma `\ref{lem:StatPhase}` (`k : ℕ`, integral from `1` to `T`)**: for fixed
`c > 1`, `k : ℕ`, and any sequence `b : ℕ → ℂ` with `b m = O(m^ε)` for all `ε > 0`,
`(1 / (2 * π)) * ∫ t in 1..T, χ(1 - c - i t) * (log (t / (2 * π))) ^ k * L(b, c + i t) =
  ∑ m ∈ Finset.Icc 1 ⌊T / (2 * π)⌋₊, b m * (log m) ^ k +
    O(T ^ (c - 1 / 2) * (log T) ^ k)` as `T → ∞`. -/
theorem stationaryPhase_nat {c : ℝ} (hc : 1 < c) (k : ℕ)
    {b : ℕ → ℂ} (hb : ∀ ε : ℝ, 0 < ε → b =O[atTop] fun m : ℕ ↦ (m : ℝ) ^ ε) :
    (fun T : ℝ ↦
      (1 / (2 * Real.pi : ℂ)) *
        (∫ t in (1 : ℝ)..T, RiemannZeta.chiFactor (1 - (c : ℂ) - (t : ℂ) * I) *
          (((Real.log (t / (2 * Real.pi))) ^ k : ℝ) : ℂ) *
          (∑' m : ℕ, LSeries.term b ((c : ℂ) + (t : ℂ) * I) m)) -
      ∑ m ∈ Finset.Icc 1 ⌊T / (2 * Real.pi)⌋₊,
        b m * (((Real.log (m : ℝ)) ^ k : ℝ) : ℂ))
      =O[atTop] (fun T : ℝ ↦ T ^ (c - 1 / 2) * (Real.log T) ^ k) := by
  set T₀ : ℝ := 4 * Real.pi
  have hT₀ : 4 * Real.pi ≤ T₀ := le_rfl
  have hsum : LSeriesSummable b (c : ℂ) := lseriesSummable_of_forall_eps hc hb
  let F : ℝ → ℂ := fun t ↦
    RiemannZeta.chiFactor (1 - (c : ℂ) - (t : ℂ) * I) *
      (((Real.log (t / (2 * Real.pi))) ^ k : ℝ) : ℂ) *
      (∑' m : ℕ, LSeries.term b ((c : ℂ) + (t : ℂ) * I) m)
  have hF_cont : ∀ T : ℝ, 1 ≤ T → ContinuousOn F (Set.Icc 1 T) := fun T _ ↦ by
    have hL_cont : Continuous (fun t : ℝ ↦ ∑' m : ℕ, LSeries.term b ((c : ℂ) + (t : ℂ) * I) m) := by
      refine continuous_tsum ?_ hsum.norm fun m t ↦ ?_
      · intro m
        by_cases hm : m = 0
        · subst hm; simp only [LSeries.term_zero]; exact continuous_const
        · have heq : (fun t : ℝ ↦ LSeries.term b ((c : ℂ) + (t : ℂ) * I) m) =
              fun t : ℝ ↦ b m / Complex.exp (Complex.log (m : ℂ) * ((c : ℂ) + (t : ℂ) * I)) := by
            ext t; rw [LSeries.term_of_ne_zero hm,
              Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hm)]
          rw [heq]
          exact Continuous.div continuous_const (by fun_prop) fun _ ↦ Complex.exp_ne_zero _
      · rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
        have hre : ((c : ℂ) + (t : ℂ) * I).re = (c : ℂ).re := by simp
        rw [hre]
    have hdiv : ContinuousOn (fun t : ℝ ↦ t / (2 * Real.pi)) (Set.Icc 1 T) :=
      continuousOn_id.div_const (2 * Real.pi)
    have hlog_c : ContinuousOn (fun t : ℝ ↦ (Real.log (t / (2 * Real.pi))) ^ k) (Set.Icc 1 T) :=
      (hdiv.log fun t ht ↦ (div_pos (by linarith [ht.1]) (by positivity)).ne').pow k
    exact (((continuous_chiFactor_vertical (by linarith)).continuousOn).mul
      (Complex.continuous_ofReal.comp_continuousOn hlog_c)).mul hL_cont.continuousOn
  set C_low : ℂ := (1 / (2 * Real.pi : ℂ)) * (∫ t in (1 : ℝ)..T₀, F t) -
    b 1 * (((Real.log (1 : ℝ)) ^ k : ℝ) : ℂ)
  have hconst := isBigO_const_rpow_mul_log_zpow hc (k : ℤ) C_low
  have hcut := stationaryPhase_int_cutoff_from_two hc hT₀ (k : ℤ) hb
  have heq : (fun T : ℝ ↦
      (1 / (2 * Real.pi : ℂ)) * (∫ t in (1 : ℝ)..T, F t) -
      ∑ m ∈ Finset.Icc 1 ⌊T / (2 * Real.pi)⌋₊, b m * (((Real.log (m : ℝ)) ^ k : ℝ) : ℂ)) =ᶠ[atTop]
      (fun T : ℝ ↦
        ((1 / (2 * Real.pi : ℂ)) * (∫ t in T₀..T, F t) -
          ∑ m ∈ Finset.Icc 2 ⌊T / (2 * Real.pi)⌋₊,
            b m * (((Real.log (m : ℝ)) ^ (k : ℤ) : ℝ) : ℂ)) + C_low) := by
    filter_upwards [eventually_ge_atTop T₀] with T hT
    have h1T₀ : (1 : ℝ) ≤ T₀ := by dsimp only [T₀]; linarith [Real.two_le_pi]
    have hi1 : IntervalIntegrable F volume 1 T₀ :=
      ((hF_cont T (h1T₀.trans hT)).mono
        (Set.Icc_subset_Icc_right hT)).intervalIntegrable_of_Icc h1T₀
    have hi2 : IntervalIntegrable F volume T₀ T :=
      ((hF_cont T (h1T₀.trans hT)).mono
        (Set.Icc_subset_Icc_left h1T₀)).intervalIntegrable_of_Icc hT
    have hsplit_int : ∫ t in (1 : ℝ)..T, F t =
        (∫ t in (1 : ℝ)..T₀, F t) + (∫ t in T₀..T, F t) :=
      (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
    have hm_ge2 : 2 ≤ ⌊T / (2 * Real.pi)⌋₊ := by
      have h2le : ((2 : ℕ) : ℝ) ≤ T / (2 * Real.pi) := by
        rw [Nat.cast_ofNat, le_div_iff₀ (by positivity)]
        dsimp only [T₀] at hT; linarith
      exact (Nat.le_floor_iff (div_nonneg (by linarith [Real.pi_pos]) (by positivity))).mpr h2le
    have hsplit_sum : ∑ m ∈ Finset.Icc 1 ⌊T / (2 * Real.pi)⌋₊,
          b m * (((Real.log (m : ℝ)) ^ k : ℝ) : ℂ) =
        b 1 * (((Real.log (1 : ℝ)) ^ k : ℝ) : ℂ) +
        ∑ m ∈ Finset.Icc 2 ⌊T / (2 * Real.pi)⌋₊,
          b m * (((Real.log (m : ℝ)) ^ (k : ℤ) : ℝ) : ℂ) := by
      have hunion : ({1} : Finset ℕ) ∪ Finset.Icc 2 ⌊T / (2 * Real.pi)⌋₊ =
          Finset.Icc 1 ⌊T / (2 * Real.pi)⌋₊ := by
        ext m; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]; omega
      have hdisj : Disjoint ({1} : Finset ℕ) (Finset.Icc 2 ⌊T / (2 * Real.pi)⌋₊) := by
        rw [Finset.disjoint_left]; intro m h1 h2
        simp only [Finset.mem_singleton, Finset.mem_Icc] at h1 h2; omega
      rw [← hunion, Finset.sum_union hdisj, Finset.sum_singleton]
      simp only [Nat.cast_one, zpow_natCast]
    rw [hsplit_int, hsplit_sum]; dsimp only [C_low]; ring
  exact (hcut.add hconst).congr' heq.symm (by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T _
    simp only [zpow_natCast])

private lemma chiFactor_vertical_ne_zero {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    RiemannZeta.chiFactor (1 - (c : ℂ) - (t : ℂ) * I) ≠ 0 := by
  set z : ℂ := 1 - (c : ℂ) - (t : ℂ) * I
  have h1z : 1 - z = (c : ℂ) + (t : ℂ) * I := by dsimp [z]; ring
  change (2 : ℂ) * (2 * (Real.pi : ℂ)) ^ (-(1 - z)) * Complex.Gamma (1 - z) *
      Complex.cos ((Real.pi : ℂ) * (1 - z) / 2) ≠ 0
  rw [h1z]
  have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hcpow : (2 * (Real.pi : ℂ)) ^ (-((c : ℂ) + (t : ℂ) * I)) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero h2pi_ne]; exact Complex.exp_ne_zero _
  have hGamma : Complex.Gamma ((c : ℂ) + (t : ℂ) * I) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp [hc])
  have hcos : Complex.cos ((Real.pi : ℂ) * ((c : ℂ) + (t : ℂ) * I) / 2) ≠ 0 := by
    set w : ℂ := (Real.pi : ℂ) * ((c : ℂ) + (t : ℂ) * I) / 2
    have hw_im : 0 < w.im := by
      have him : w.im = Real.pi * t / 2 := by simp [w]
      rw [him]; positivity
    intro h0
    rw [Complex.cos, div_eq_zero_iff] at h0
    have heq_norm : ‖Complex.exp (w * I)‖ = ‖Complex.exp (-w * I)‖ := by
      have hsum := h0.resolve_right two_ne_zero
      rw [add_eq_zero_iff_eq_neg.mp hsum, norm_neg]
    rw [Complex.norm_exp, Complex.norm_exp] at heq_norm
    have hexp := Real.exp_injective heq_norm
    have him1 : (w * I).im = w.re := by simp
    have him2 : (-w * I).im = -w.re := by simp
    have hre1 : (w * I).re = -w.im := by simp
    have hre2 : (-w * I).re = w.im := by simp
    linarith
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hcpow) hGamma) hcos

/-- **Erratum counterexample for the full integrand of Lemma `\ref{lem:StatPhase}` (`k < 0`)**:
the sequence `b := fun m ↦ if m = 1 then 1 else 0` satisfies `b m = O(m^ε)` for every `ε > 0`,
yet for every `c > 1`, `T > 2 * π`, and negative integer `k < 0`, the full integrand
`t ↦ χ(1 - c - i t) * (log (t / (2 * π))) ^ k * ∑' m, b m * m ^ (-c - i t)` is not
interval-integrable on `1..T`. -/
theorem not_intervalIntegrable_statPhase_integrand_neg_zpow {c T : ℝ} (hc : 1 < c)
    (hT : 2 * Real.pi < T) {k : ℤ} (hk : k < 0) :
    let b : ℕ → ℂ := fun m ↦ if m = 1 then 1 else 0
    (∀ ε : ℝ, 0 < ε → b =O[atTop] fun m : ℕ ↦ (m : ℝ) ^ ε) ∧
      ¬ IntervalIntegrable
        (fun t : ℝ ↦ RiemannZeta.chiFactor (1 - (c : ℂ) - (t : ℂ) * I) *
          (((Real.log (t / (2 * Real.pi))) ^ k : ℝ) : ℂ) *
          (∑' m : ℕ, LSeries.term b ((c : ℂ) + (t : ℂ) * I) m))
        volume (1 : ℝ) T := by
  intro b
  refine ⟨fun ε _ ↦ IsBigO.of_bound 0 (by
    filter_upwards [eventually_ge_atTop 2] with m hm
    have hm1 : m ≠ 1 := by omega
    simp [b, hm1]), fun hint ↦ ?_⟩
  have h1T : (1 : ℝ) ≤ T := by linarith [Real.two_le_pi]
  have hL_one : ∀ t : ℝ, ∑' m : ℕ, LSeries.term b ((c : ℂ) + (t : ℂ) * I) m = 1 := fun t ↦ by
    rw [tsum_eq_single 1]
    · simp [LSeries.term, b]
    · intro m hm
      rcases eq_or_ne m 0 with rfl | hm0
      · simp
      · simp [LSeries.term_of_ne_zero hm0, b, hm]
  have hinv_cont : ContinuousOn
      (fun t : ℝ ↦ (RiemannZeta.chiFactor (1 - (c : ℂ) - (t : ℂ) * I))⁻¹)
      (Set.uIcc (1 : ℝ) T) := by
    rw [Set.uIcc_of_le h1T]
    exact (continuous_chiFactor_vertical (by linarith)).continuousOn.inv₀ fun t ht ↦
      chiFactor_vertical_ne_zero (by linarith) (by linarith [ht.1])
  have hprod := (hint.continuousOn_mul hinv_cont).norm
  have hnorm_eq : Set.EqOn
      (fun t : ℝ ↦ ‖(RiemannZeta.chiFactor (1 - (c : ℂ) - (t : ℂ) * I))⁻¹ *
        (RiemannZeta.chiFactor (1 - (c : ℂ) - (t : ℂ) * I) *
          (((Real.log (t / (2 * Real.pi))) ^ k : ℝ) : ℂ) *
          (∑' m : ℕ, LSeries.term b ((c : ℂ) + (t : ℂ) * I) m))‖)
      (fun t : ℝ ↦ |(Real.log (t / (2 * Real.pi))) ^ k|) (Set.Ioc (1 : ℝ) T) := fun t ht ↦ by
    dsimp only
    have hne := chiFactor_vertical_ne_zero (c := c) (t := t) (by linarith) (by linarith [ht.1])
    rw [hL_one, mul_one, ← mul_assoc, inv_mul_cancel₀ hne, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
  have habs_int : IntegrableOn (fun t : ℝ ↦ |(Real.log (t / (2 * Real.pi))) ^ k|)
      (Set.Ioc (1 : ℝ) T) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le h1T).mp hprod).congr_fun hnorm_eq
      measurableSet_Ioc
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ (Real.log (t / (2 * Real.pi))) ^ k)
      (volume.restrict (Set.Ioc (1 : ℝ) T)) :=
    ((Real.measurable_log.comp (measurable_id.div_const (2 * Real.pi))).pow_const k)
      |>.aestronglyMeasurable
  have hreal_int : IntervalIntegrable (fun t : ℝ ↦ (Real.log (t / (2 * Real.pi))) ^ k)
      volume (1 : ℝ) T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le h1T).mpr
      (habs_int.mono' hmeas (Eventually.of_forall fun t ↦ by simp))
  exact not_intervalIntegrable_log_div_two_pi_zpow hT hk hreal_int

end Papers.arxiv_2411_05573
