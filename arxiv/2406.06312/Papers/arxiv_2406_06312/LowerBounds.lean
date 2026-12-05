module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomer Berg, Or Ordentlich, Ofer Shayevitz,
   "Memory Complexity of Estimating Entropy and Mutual Information", arXiv:2406.06312,
   https://arxiv.org/abs/2406.06312, DOI: https://doi.org/10.1109/tit.2025.3547871. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2406_06312/README.md.
-/

public import Papers.arxiv_2406_06312.UniformityTesting

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Fin.Tuple.Sort
import Papers.arxiv_2406_06312.EmpiricalFeasibility
import Papers.arxiv_2406_06312.MarkovCesaro
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Minimax Memory Complexity Lower Bounds for Discrete Entropy Estimation

Formalization of Theorem 2 (`thm:lower_bound`) and Section 5 of Tomer Berg, Or Ordentlich, and
Ofer Shayevitz, *Memory Complexity of Estimating Entropy and Mutual Information*
(`EntropyPaper.tex`, `arXiv:2406.06312`), establishing both the
quantization lower bound `log₂ n / (2 ε) ≤ S*(n, ε, δ)` and the uniformity-testing Pinsker
reduction lower bound `n * (1 - 2 * √(ε ln 2)) ≤ S*(n, ε, δ)`.

## Main declarations

- **Reduction from entropy estimation to uniformity testing** (Section 5.1):
  `entropyEstimator_to_uniformityTester`, `entropyEstimator_to_uniformityTester_isCorrect`.
- **Per-estimator memory lower bounds** (Section 5):
  `entropyEstimator_states_ge_quantization`, `entropyEstimator_states_ge_uniformity`.
- **Minimax complexity lower bounds (`thm:lower_bound`)**:
  `thm_lower_bound_quantization`, `thm_lower_bound_uniformity`.
- **Sharpness of the `δ` hypotheses**:
  `minimaxEntropyStates_eq_zero_of_delta_eq_zero`,
  `not_lower_bound_quantization_of_delta_eq_zero`,
  `not_lower_bound_uniformity_of_delta_eq_zero`,
  `not_lower_bound_quantization_of_one_le_delta` (alongside `uniformityTester_two_states_at_half`
  re-exported from `UniformityTesting`).

## Source correspondence

Source file: `EntropyPaper.tex`:
- Section 1 (Theorem 2, `thm:lower_bound`, L104–114): `thm_lower_bound_quantization`,
  `thm_lower_bound_uniformity`, `entropyEstimator_states_ge_quantization`,
  `entropyEstimator_states_ge_uniformity`.
- Section 5 (`Lower Bounds`, L667–669): `entropyEstimator_states_ge_quantization`.
- Subsection 5.1 (L670–676): `entropyEstimator_to_uniformityTester`,
  `entropyEstimator_to_uniformityTester_isCorrect`, `entropyEstimator_states_ge_uniformity`.

## Formalization Notes

Theorem 2 (`thm:lower_bound`) omits explicit range hypotheses on the failure probability `δ`:
when `δ = 0` (`2 ≤ n` and `2 ε < log₂ n`), no finite-state estimator achieves zero asymptotic
worst-case error (`minimaxEntropyStates_eq_zero_of_delta_eq_zero`), so `minimaxEntropyStates`
defaults to `0` (`not_lower_bound_quantization_of_delta_eq_zero`,
`not_lower_bound_uniformity_of_delta_eq_zero`); when `δ ≥ 1`, `minimaxEntropyStates n ε δ = 1`
(`not_lower_bound_quantization_of_one_le_delta`), violating `log₂ n / (2 ε) ≤ S*(n, ε, δ)` whenever
`2 ε < log₂ n`. Likewise, at `δ = 1 / 2`, the uniformity-testing step breaks down because a
$2$-state uniformity tester achieves error `1 / 2` for every `n ≥ 1`
(`uniformityTester_two_states_at_half`). With feasibility discharged unconditionally for `1 ≤ n`,
`0 < ε`, and `0 < δ` by `exists_entropyEstimator_worstCaseErrProb_le`, the quantization bound holds
for all `0 < δ < 1` and the uniformity-testing reduction bound holds for all `0 < δ < 1 / 2` (and
for all `ε > 0`, subsuming the paper's `ε < 1 / (4 ln 2)` regime since the RHS is nonpositive
otherwise).
-/

public section

noncomputable section

namespace Papers.arxiv_2406_06312

open scoped BigOperators ENNReal Matrix NNReal Topology
open Filter Finset InformationTheory ProbabilityTheory

/-! ### 1. Quantization Lower Bound -/

/-- Interval-covering lemma: if `S` points `a : Fin S → ℝ` in `[0, L]` satisfy
`(S : ℝ) < L / (2 * ε)` for `0 < ε` and `0 ≤ L`, then there exists `h ∈ [0, L]` strictly more than
`ε` away from every `a s`. -/
private lemma exists_gap_in_Icc {S : ℕ} {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 < ε)
    (hS : (S : ℝ) < L / (2 * ε)) (a : Fin S → ℝ) (ha : ∀ s : Fin S, a s ∈ Set.Icc 0 L) :
    ∃ h ∈ Set.Icc 0 L, ∀ s : Fin S, ε < |a s - h| := by
  rcases eq_or_ne S 0 with rfl | hS_ne
  · exact ⟨0, ⟨le_rfl, hL⟩, fun s ↦ Fin.elim0 s⟩
  have hS_pos : 0 < S := Nat.pos_of_ne_zero hS_ne
  have h2εS_lt_L : (S : ℝ) * (2 * ε) < L := (lt_div_iff₀ (by positivity)).mp hS
  let σ : Equiv.Perm (Fin S) := Tuple.sort a
  let b : Fin S → ℝ := a ∘ σ
  have hb_mono : Monotone b := Tuple.monotone_sort a
  have hlast_lt : S - 1 < S := Nat.sub_lt hS_pos Nat.one_pos
  by_cases hleft : ε < b ⟨0, hS_pos⟩
  · refine ⟨0, ⟨le_rfl, hL⟩, fun s ↦ ?_⟩
    have hs_ge : b ⟨0, hS_pos⟩ ≤ a s := by
      have hle : b ⟨0, hS_pos⟩ ≤ b (σ.symm s) :=
        hb_mono (Fin.le_iff_val_le_val.mpr (Nat.zero_le _))
      simpa [b] using hle
    have hpos : ε < a s - 0 := by linarith
    exact hpos.trans_le (le_abs_self _)
  · replace hleft : b ⟨0, hS_pos⟩ ≤ ε := not_lt.mp hleft
    by_cases hright : b ⟨S - 1, hlast_lt⟩ < L - ε
    · refine ⟨L, ⟨hL, le_rfl⟩, fun s ↦ ?_⟩
      have hs_le : a s ≤ b ⟨S - 1, hlast_lt⟩ := by
        have hidx : σ.symm s ≤ ⟨S - 1, hlast_lt⟩ := by
          rw [Fin.le_iff_val_le_val]
          change (σ.symm s).val ≤ S - 1
          have := (σ.symm s).isLt
          omega
        simpa [b] using hb_mono hidx
      have hpos : ε < L - a s := by linarith
      rw [abs_sub_comm]
      exact hpos.trans_le (le_abs_self _)
    · replace hright : L - ε ≤ b ⟨S - 1, hlast_lt⟩ := not_lt.mp hright
      have hex_gap : ∃ i : ℕ, ∃ hi : i + 1 < S,
          2 * ε < b ⟨i + 1, hi⟩ - b ⟨i, Nat.lt_of_succ_lt hi⟩ := by
        by_contra! hno
        have htel : ∀ k : ℕ, ∀ hk : k < S, b ⟨k, hk⟩ ≤ b ⟨0, hS_pos⟩ + (k : ℝ) * (2 * ε) := by
          intro k
          induction k with
          | zero => intro hk; simp
          | succ k ih =>
            intro hk
            have hk' : k < S := Nat.lt_of_succ_lt hk
            have hstep := hno k hk
            have hind := ih hk'
            push_cast
            linarith
        have hbound := htel (S - 1) hlast_lt
        have hcast : ((S - 1 : ℕ) : ℝ) = (S : ℝ) - 1 := by
          rw [Nat.cast_sub hS_pos]; simp
        rw [hcast] at hbound
        linarith
      obtain ⟨i, hi, hgap⟩ := hex_gap
      let i₀ : Fin S := ⟨i, Nat.lt_of_succ_lt hi⟩
      let i₁ : Fin S := ⟨i + 1, hi⟩
      set h := (b i₀ + b i₁) / 2 with hh_def
      have hb0_ge : 0 ≤ b i₀ := (ha (σ i₀)).1
      have hb1_le : b i₁ ≤ L := (ha (σ i₁)).2
      have hi01 : b i₀ ≤ b i₁ := hb_mono (Fin.mk_le_mk.mpr (Nat.le_succ i))
      refine ⟨h, ⟨by linarith [hh_def], by linarith [hh_def]⟩, fun s ↦ ?_⟩
      set j : Fin S := σ.symm s
      have has_eq : a s = b j := by simp [b, j]
      rw [has_eq]
      by_cases hj : j.val ≤ i
      · have hle : b j ≤ b i₀ := hb_mono (Fin.le_iff_val_le_val.mpr hj)
        rw [abs_sub_comm]
        exact (by linarith [hh_def, hgap] : ε < h - b j).trans_le (le_abs_self _)
      · have hge : b i₁ ≤ b j :=
          hb_mono (Fin.le_iff_val_le_val.mpr (by change i + 1 ≤ j.val; omega))
        exact (by linarith [hh_def, hgap] : ε < b j - h).trans_le (le_abs_self _)

/-- **Quantization memory lower bound for any `S`-state entropy estimator** (Section 5):
for any `1 ≤ n`, `0 < ε`, and `δ < 1`, every `S`-state entropy estimator on `Fin n` with
`worstCaseErrProb ε ≤ δ` satisfies `Real.logb 2 n / (2 * ε) ≤ S`. -/
theorem entropyEstimator_states_ge_quantization {S n : ℕ} (hn : 1 ≤ n)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : δ < 1)
    (est : EntropyEstimator S n) (hest : est.worstCaseErrProb ε ≤ δ) :
    Real.logb 2 n / (2 * ε) ≤ (S : ℝ) := by
  by_contra! hlt
  have hlog_nn : 0 ≤ Real.logb 2 n := Real.logb_nonneg one_lt_two (by exact_mod_cast hn)
  obtain ⟨h, hh_mem, hh_far⟩ := exists_gap_in_Icc hlog_nn hε hlt est.estimate est.estimate_mem
  obtain ⟨p, hp⟩ := exists_pmf_shannonEntropyBits_eq hn hh_mem
  have herr1 : ∀ t : ℕ, est.errProb p ε t = 1 := fun t ↦ by
    classical
    rw [EntropyEstimator.errProb_eq_sum_ite]
    have hsum : ∑ s : Fin S,
        (if |est.estimate s - shannonEntropyBits p| > ε then
          ((est.machine.stateDist p t) s).toReal
        else 0) = ∑ s : Fin S, ((est.machine.stateDist p t) s).toReal :=
      Finset.sum_congr rfl fun s _ ↦ by
        have hgt : |est.estimate s - shannonEntropyBits p| > ε := by
          rw [hp]; exact hh_far s
        simp [hgt]
    rw [hsum, PMF.sum_toReal_eq_one]
  have hlim1 : Filter.limsup (fun t : ℕ ↦ est.errProb p ε t) Filter.atTop = 1 := by
    simp_rw [herr1]
    exact Filter.limsup_const (1 : ℝ)
  have h1_le_δ : (1 : ℝ) ≤ δ :=
    hlim1 ▸ (est.limsup_errProb_le_worstCaseErrProb p ε).trans hest
  linarith

/-! ### 2. Reduction from Entropy Estimation to Uniformity Testing (Section 5.1) -/

/-- Threshold uniformity tester obtained from an `S`-state entropy estimator `est` by declaring
`uniform` whenever `est.estimate s ≥ log₂ n - ε` and `far from uniform` otherwise. -/
def entropyEstimator_to_uniformityTester {S n : ℕ}
    (est : EntropyEstimator S n) (ε : ℝ) : UniformityTester S n where
  machine := est.machine
  accept := fun s ↦ by classical exact decide (Real.logb 2 n - ε ≤ est.estimate s)

/-- Definitional unfolding of `entropyEstimator_to_uniformityTester`. -/
lemma entropyEstimator_to_uniformityTester_def {S n : ℕ}
    (est : EntropyEstimator S n) (ε : ℝ) :
    entropyEstimator_to_uniformityTester est ε =
      { machine := est.machine
        accept := fun s ↦ by classical exact decide (Real.logb 2 n - ε ≤ est.estimate s) } := by
  rfl

/-- **Pinsker reduction (Section 5.1)**: if `est` is an `S`-state entropy estimator on `Fin n`
(`[NeZero n]`) with `worstCaseErrProb ε ≤ δ` and `0 < ε`, then the thresholded machine
`entropyEstimator_to_uniformityTester est ε` is a `(√(ε ln 2), δ)`-correct uniformity tester. -/
theorem entropyEstimator_to_uniformityTester_isCorrect {S n : ℕ} [NeZero n]
    {ε δ : ℝ} (hε : 0 < ε) (est : EntropyEstimator S n) (hest : est.worstCaseErrProb ε ≤ δ) :
    (entropyEstimator_to_uniformityTester est ε).IsCorrect (Real.sqrt (ε * Real.log 2)) δ := by
  classical
  let ut := entropyEstimator_to_uniformityTester est ε
  let u : PMF (Fin n) := PMF.uniformFintype (Fin n)
  have hu_ent : shannonEntropyBits u = Real.logb 2 n := by
    simpa [u, Fintype.card_fin] using shannonEntropyBits_uniformFintype (Fin n)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hacc_eq : ∀ (p : PMF (Fin n)) (t : ℕ), ut.acceptProb p t =
      ∑ s : Fin S, if Real.logb 2 n - ε ≤ est.estimate s then
        ((est.machine.stateDist p t) s).toReal else 0 := fun p t ↦ by
    rw [UniformityTester.acceptProb_def]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    change (if decide (Real.logb 2 n - ε ≤ est.estimate s) = true then
      ((est.machine.stateDist p t) s).toReal else 0) = _
    simp only [decide_eq_true_eq]
  rw [UniformityTester.isCorrect_iff]
  constructor
  · -- Uniform case `p = u`: `1 - acceptProb u t ≤ est.errProb u ε t`
    have hle_t : ∀ t : ℕ, 1 - ut.acceptProb u t ≤ est.errProb u ε t := fun t ↦ by
      rw [hacc_eq u t, EntropyEstimator.errProb_eq_sum_ite]
      have h1 : 1 - ∑ s : Fin S,
          (if Real.logb 2 n - ε ≤ est.estimate s then
            ((est.machine.stateDist u t) s).toReal else 0) =
          ∑ s : Fin S,
            if Real.logb 2 n - ε ≤ est.estimate s then 0
            else ((est.machine.stateDist u t) s).toReal := by
        have htot := PMF.sum_toReal_eq_one (est.machine.stateDist u t)
        rw [← htot, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        split_ifs <;> ring
      rw [h1]
      refine Finset.sum_le_sum fun s _ ↦ ?_
      split_ifs with hge herr herr
      · exact ENNReal.toReal_nonneg
      · exact le_rfl
      · exact le_rfl
      · exfalso
        apply herr
        rw [hu_ent]
        have hlt : est.estimate s < Real.logb 2 n - ε := not_le.mp hge
        have hpos : ε < Real.logb 2 n - est.estimate s := by linarith
        rw [abs_sub_comm]
        exact hpos.trans_le (le_abs_self _)
    have hlim_le : Filter.limsup (fun t : ℕ ↦ 1 - ut.acceptProb u t) Filter.atTop ≤
        Filter.limsup (fun t : ℕ ↦ est.errProb u ε t) Filter.atTop :=
      Filter.limsup_le_limsup (Eventually.of_forall hle_t)
        (Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop (x := 0)
          (Eventually.of_forall fun t ↦ by linarith [ut.acceptProb_le_one u t]))
        ⟨1, Filter.eventually_map.mpr (Eventually.of_forall (est.errProb_le_one u ε))⟩
    exact hlim_le.trans ((est.limsup_errProb_le_worstCaseErrProb u ε).trans hest)
  · -- Far-from-uniform case: `tvDistVec p u > √(ε ln 2)` implies `H(p) < log₂ n - 2 ε`
    intro p htv
    have hsq_gt : ε * Real.log 2 < (tvDistVec p.toProbDist u.toProbDist) ^ 2 := by
      have hsqrt_nn : 0 ≤ Real.sqrt (ε * Real.log 2) := Real.sqrt_nonneg _
      have hsq : (Real.sqrt (ε * Real.log 2)) ^ 2 <
          (tvDistVec p.toProbDist u.toProbDist) ^ 2 := by
        nlinarith
      rwa [Real.sq_sqrt (by positivity)] at hsq
    have hpinsker := two_div_log_two_mul_sq_tvDistVec_le_logb_sub_shannonEntropyBits p
    have h2ε_lt : 2 * ε < Real.logb 2 n - shannonEntropyBits p := by
      have hmul : 2 * ε < (2 / Real.log 2) * (tvDistVec p.toProbDist u.toProbDist) ^ 2 := by
        have h1 : (2 / Real.log 2) * (ε * Real.log 2) = 2 * ε := by
          field_simp
        rw [← h1]
        exact mul_lt_mul_of_pos_left hsq_gt (by positivity)
      exact lt_of_lt_of_le hmul hpinsker
    have hle_t : ∀ t : ℕ, ut.acceptProb p t ≤ est.errProb p ε t := fun t ↦ by
      rw [hacc_eq p t, EntropyEstimator.errProb_eq_sum_ite]
      refine Finset.sum_le_sum fun s _ ↦ ?_
      split_ifs with hge herr herr
      · exact le_rfl
      · exfalso
        apply herr
        have hpos : ε < est.estimate s - shannonEntropyBits p := by linarith
        exact hpos.trans_le (le_abs_self _)
      · exact ENNReal.toReal_nonneg
      · exact le_rfl
    have hlim_le : Filter.limsup (fun t : ℕ ↦ ut.acceptProb p t) Filter.atTop ≤
        Filter.limsup (fun t : ℕ ↦ est.errProb p ε t) Filter.atTop :=
      Filter.limsup_le_limsup (Eventually.of_forall hle_t)
        (Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop (x := 0)
          (Eventually.of_forall (ut.acceptProb_nonneg p)))
        ⟨1, Filter.eventually_map.mpr (Eventually.of_forall (est.errProb_le_one p ε))⟩
    exact hlim_le.trans ((est.limsup_errProb_le_worstCaseErrProb p ε).trans hest)

/-- **Uniformity-reduction memory lower bound for any `S`-state entropy estimator** (Section 5.1):
for any `1 ≤ n`, `0 < ε`, and `δ < 1 / 2`, every `S`-state entropy estimator on `Fin n` with
`worstCaseErrProb ε ≤ δ` satisfies `(n : ℝ) * (1 - 2 * Real.sqrt (ε * Real.log 2)) ≤ S`.
(Holds unconditionally for all `ε > 0`, subsuming `ε < 1 / (4 * Real.log 2)` where the RHS is
positive.) -/
theorem entropyEstimator_states_ge_uniformity {S n : ℕ} (hn : 1 ≤ n)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : δ < 1 / 2)
    (est : EntropyEstimator S n) (hest : est.worstCaseErrProb ε ≤ δ) :
    (n : ℝ) * (1 - 2 * Real.sqrt (ε * Real.log 2)) ≤ (S : ℝ) := by
  have _ : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have hcorr := entropyEstimator_to_uniformityTester_isCorrect hε est hest
  have hge := UniformityTester.states_ge_of_isCorrect (Real.sqrt_nonneg _) hδ _ hcorr
  linarith

/-! ### 3. Minimax Memory Complexity Lower Bounds (`thm:lower_bound`) and Sharpness -/

/-- **Theorem 2 (`thm:lower_bound`, Part 1, quantization lower bound)**:
for `1 ≤ n`, `0 < ε`, and `0 < δ < 1`,
`Real.logb 2 n / (2 * ε) ≤ minimaxEntropyStates n ε δ`. -/
theorem thm_lower_bound_quantization {n : ℕ} (hn : 1 ≤ n)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Real.logb 2 n / (2 * ε) ≤ (minimaxEntropyStates n ε δ : ℝ) := by
  have hfeas := exists_entropyEstimator_worstCaseErrProb_le hn hε hδ0
  obtain ⟨-, est, hest⟩ := minimaxEntropyStates_spec hfeas
  exact entropyEstimator_states_ge_quantization hn hε hδ1 est hest

/-- **Theorem 2 (`thm:lower_bound`, Part 2, uniformity-testing lower bound)**:
for `1 ≤ n`, `0 < ε`, and `0 < δ < 1 / 2`,
`(n : ℝ) * (1 - 2 * Real.sqrt (ε * Real.log 2)) ≤ minimaxEntropyStates n ε δ`.
(In particular, this holds on the paper's stated regime `0 < ε < 1 / (4 * Real.log 2)`.) -/
theorem thm_lower_bound_uniformity {n : ℕ} (hn : 1 ≤ n)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    (n : ℝ) * (1 - 2 * Real.sqrt (ε * Real.log 2)) ≤ (minimaxEntropyStates n ε δ : ℝ) := by
  have hfeas := exists_entropyEstimator_worstCaseErrProb_le hn hε hδ0
  obtain ⟨-, est, hest⟩ := minimaxEntropyStates_spec hfeas
  exact entropyEstimator_states_ge_uniformity hn hε hδ1 est hest

/-- **Zero-error impossibility (`δ = 0`)**: for `2 ≤ n` and `2 * ε < Real.logb 2 n`,
no finite-state entropy estimator achieves `worstCaseErrProb ε ≤ 0`, so the feasible set is empty
and `minimaxEntropyStates n ε 0 = 0`. -/
theorem minimaxEntropyStates_eq_zero_of_delta_eq_zero {n : ℕ} (hn : 2 ≤ n)
    {ε : ℝ} (hsmall : 2 * ε < Real.logb 2 n) :
    minimaxEntropyStates n ε 0 = 0 := by
  classical
  have hne_fin : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let p₁ : PMF (Fin n) := PMF.uniformFintype (Fin n)
  have hp₁_pos : ∀ x : Fin n, 0 < (p₁ x).toReal := fun x ↦ by
    simp only [p₁, PMF.uniformFintype_apply, Fintype.card_fin, ENNReal.toReal_inv]
    exact inv_pos.mpr hn_pos
  have hp₁_ent : shannonEntropyBits p₁ = Real.logb 2 n := by
    simpa [p₁, Fintype.card_fin] using shannonEntropyBits_uniformFintype (Fin n)
  let x₀ : Fin n := ⟨0, by omega⟩
  let u : ℝ → ℝ := fun t ↦ max 0 (min t 1)
  have hu0 : ∀ t : ℝ, 0 ≤ u t := fun t ↦ le_max_left _ _
  have hu1 : ∀ t : ℝ, u t ≤ 1 := fun t ↦ max_le zero_le_one (min_le_right _ _)
  let a : ℝ → ℝ≥0 := fun t ↦ ⟨1 - u t, sub_nonneg.mpr (hu1 t)⟩
  let b : ℝ → ℝ≥0 := fun t ↦ ⟨u t, hu0 t⟩
  have hab : ∀ t : ℝ, a t + b t = 1 := fun t ↦ Subtype.ext (sub_add_cancel 1 (u t))
  let q : ℝ → PMF (Fin n) := fun t ↦ (PMF.pure x₀).mix (hab t) p₁
  let φ : ℝ → ℝ := fun t ↦ shannonEntropyBits (q t)
  have hφ0 : φ 0 = 0 := by
    have hq0 : q 0 = PMF.pure x₀ := by
      ext x
      have ha0 : a 0 = 1 := Subtype.ext (by simp [a, u])
      have hb0 : b 0 = 0 := Subtype.ext (by simp [b, u])
      rw [PMF.mix_apply, ha0, hb0]; simp
    simp only [φ, hq0, shannonEntropyBits_pure]
  have hcont : Continuous φ := by
    have hcoord : ∀ x : Fin n, Continuous (fun t : ℝ ↦ (q t x).toReal) := fun x ↦ by
      have heq : (fun t : ℝ ↦ (q t x).toReal) =
          fun t ↦ (1 - u t) * (PMF.pure x₀ x).toReal + u t * (p₁ x).toReal := by
        funext t
        rw [PMF.mix_apply, ENNReal.toReal_add
          (ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top _ _))
          (ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top _ _)),
          ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal]
        rfl
      rw [heq]
      have hu_cont : Continuous u := continuous_const.max (continuous_id.min continuous_const)
      exact ((continuous_const.sub hu_cont).mul continuous_const).add
        (hu_cont.mul continuous_const)
    have hsum : Continuous (fun t : ℝ ↦ pmfShannonEntropyReal (q t)) := by
      simp_rw [pmfShannonEntropyReal_def]
      have hterm : ∀ x ∈ (Finset.univ : Finset (Fin n)),
          Continuous (fun t : ℝ ↦ Real.negMulLog (q t x).toReal) :=
        fun x _ ↦ Real.continuous_negMulLog.comp (hcoord x)
      fun_prop
    exact (hsum.div_const (Real.log 2)).congr fun t ↦ (shannonEntropyBits_def (q t)).symm
  have hnhds : ∀ᶠ t : ℝ in 𝓝 0, φ t < Real.logb 2 n - 2 * ε :=
    (hcont.tendsto 0).eventually (Iio_mem_nhds (show φ 0 < Real.logb 2 n - 2 * ε by
      rw [hφ0]; linarith))
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.eventually_nhds_iff.mp hnhds
  let t₀ : ℝ := min (1 / 2) (δ₀ / 2)
  have ht₀_pos : 0 < t₀ := lt_min (by norm_num) (by positivity)
  have ht₀_le : t₀ ≤ 1 / 2 := min_le_left _ _
  have ht₀_lt : t₀ < δ₀ := (min_le_right _ _).trans_lt (by linarith)
  let p₂ : PMF (Fin n) := q t₀
  have hp₂_ent : shannonEntropyBits p₂ < Real.logb 2 n - 2 * ε :=
    hδ₀ (by simpa [Real.dist_eq, abs_of_pos ht₀_pos] using ht₀_lt)
  have hp₂_pos : ∀ x : Fin n, 0 < (p₂ x).toReal := fun x ↦ by
    have hu_eq : u t₀ = t₀ := by
      simp [u, min_eq_left (ht₀_le.trans (by norm_num : (1 / 2 : ℝ) ≤ 1)),
        max_eq_right ht₀_pos.le]
    have h1 : (p₂ x).toReal = (1 - t₀) * (PMF.pure x₀ x).toReal + t₀ * (p₁ x).toReal := by
      rw [show p₂ = q t₀ from rfl, PMF.mix_apply, ENNReal.toReal_add
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top _ _))
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top _ _)),
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal]
      change (1 - u t₀) * (PMF.pure x₀ x).toReal + u t₀ * (p₁ x).toReal = _
      rw [hu_eq]
    rw [h1]
    have hterm1 : 0 ≤ (1 - t₀) * (PMF.pure x₀ x).toReal :=
      mul_nonneg (by linarith) ENNReal.toReal_nonneg
    have hterm2 : 0 < t₀ * (p₁ x).toReal := mul_pos ht₀_pos (hp₁_pos x)
    linarith
  have hempty : {S : ℕ | 0 < S ∧ ∃ est : EntropyEstimator S n,
      est.worstCaseErrProb ε ≤ 0} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro S ⟨hS_pos, est, hest⟩
    let P₁ : Matrix (Fin S) (Fin S) ℝ := est.machine.transMatrix p₁
    let P₂ : Matrix (Fin S) (Fin S) ℝ := est.machine.transMatrix p₂
    have hP₁ : IsStochasticMatrix P₁ := est.machine.transMatrix_isStochasticMatrix p₁
    have hP₂ : IsStochasticMatrix P₂ := est.machine.transMatrix_isStochasticMatrix p₂
    have hsame_pos : ∀ a b : Fin S, 0 < P₁ a b ↔ 0 < P₂ a b := fun a b ↦ by
      have hiff : ∀ {p : PMF (Fin n)}, (∀ x, 0 < (p x).toReal) →
          (0 < (est.machine.transMatrix p) a b ↔
            ∃ x : Fin n, 0 < (est.machine.transition a x b).toReal) := fun {p} hp ↦ by
        rw [FiniteStateMachine.transMatrix_apply,
          Finset.sum_pos_iff_of_nonneg fun x _ ↦
            mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
        refine exists_congr fun x ↦ ?_
        simp only [Finset.mem_univ, true_and]
        exact ⟨fun h ↦ lt_of_le_of_ne ENNReal.toReal_nonneg
            (fun hz ↦ by simp [← hz] at h),
          fun h ↦ mul_pos (hp x) h⟩
      exact (hiff hp₁_pos).trans (hiff hp₂_pos).symm
    let μ₀ : Fin S → ℝ := Pi.single est.machine.init 1
    have hμ₀ : IsProbDist μ₀ := isProbDist_pi_single est.machine.init
    have hstate_eq : ∀ (p : PMF (Fin n)) (t : ℕ) (s : Fin S),
        ((est.machine.stateDist p t) s).toReal = (μ₀ ᵥ* ((est.machine.transMatrix p) ^ t)) s := by
      intro p t s
      have hv := congrFun (est.machine.stateDist_toProbDist_eq_vecMul p t) s
      rw [PMF.toProbDist_apply] at hv
      have hpure : (PMF.pure est.machine.init).toProbDist = μ₀ := by
        ext c
        rw [PMF.toProbDist_apply, PMF.pure_apply]
        by_cases hc : c = est.machine.init <;> simp [μ₀, hc]
      rwa [hpure] at hv
    have hμ₀_pow : ∀ (P : Matrix (Fin S) (Fin S) ℝ) (t : ℕ) (s : Fin S),
        (μ₀ ᵥ* (P ^ t)) s = (P ^ t) est.machine.init s := fun P t s ↦ by
      dsimp only [μ₀]
      rw [Matrix.single_vecMul, one_smul, Matrix.row_apply]
    obtain ⟨π₁, ms₁, hms₁_mono, hπ₁_prob, hπ₁_stat, hπ₁_lim⟩ :=
      exists_cesaro_cluster_stationary_subseq hP₁ hμ₀ tendsto_id
    obtain ⟨s₀, hs₀⟩ := hπ₁_prob.exists_pos
    have hinit_s₀ : ReachableUnder P₁ est.machine.init s₀ := by
      by_contra hnot
      have hzero : ∀ t : ℕ, (μ₀ ᵥ* (P₁ ^ t)) s₀ = 0 := fun t ↦ by
        rw [hμ₀_pow]
        exact le_antisymm
          (not_lt.mp fun hlt ↦
            hnot ((reachableUnder_iff P₁ est.machine.init s₀).mpr ⟨t, hlt⟩))
          (matrix_pow_nonneg hP₁.nonneg t est.machine.init s₀)
      have hces0 : (fun k : ℕ ↦ ((ms₁ k + 1 : ℕ) : ℝ)⁻¹ *
          ∑ t ∈ Finset.range (ms₁ k + 1), (μ₀ ᵥ* (P₁ ^ t)) s₀) = fun _ ↦ 0 := by
        ext k; simp [hzero]
      have hcoord := (continuous_apply s₀).continuousAt.tendsto.comp hπ₁_lim
      dsimp only [Function.comp_def, id_eq] at hcoord
      rw [hces0] at hcoord
      linarith [tendsto_nhds_unique hcoord tendsto_const_nhds]
    obtain ⟨z, hs₀_z, hz_closed⟩ := exists_reachable_closedRec hP₁.nonneg s₀
    let C : Finset (Fin S) := Finset.univ.filter (fun u ↦ ReachableUnder P₁ z u)
    have hπ₁_C : ∀ u ∈ C, 0 < π₁ u := fun u hu ↦ by
      have hzu : ReachableUnder P₁ z u := (Finset.mem_filter.mp hu).2
      obtain ⟨k, hk⟩ := (reachableUnder_iff P₁ s₀ u).mp (reachableUnder_trans hP₁.nonneg hs₀_z hzu)
      have hpow : ∀ m : ℕ, π₁ ᵥ* (P₁ ^ m) = π₁ := fun m ↦ by
        induction m with
        | zero => simp
        | succ m ih => rw [pow_succ, ← Matrix.vecMul_vecMul, ih, hπ₁_stat]
      rw [← congrFun (hpow k) u, Matrix.vecMul, dotProduct]
      exact Finset.sum_pos'
        (fun w _ ↦ mul_nonneg (hπ₁_prob.nonneg w) (matrix_pow_nonneg hP₁.nonneg k w u))
        ⟨s₀, Finset.mem_univ s₀, mul_pos hs₀ hk⟩
    have hinit_z₁ : ReachableUnder P₁ est.machine.init z :=
      reachableUnder_trans hP₁.nonneg hinit_s₀ hs₀_z
    have hinit_z₂ : ReachableUnder P₂ est.machine.init z :=
      (reachableUnder_iff_of_same_pos hP₁.nonneg hP₂.nonneg hsame_pos _ _).mp hinit_z₁
    obtain ⟨k₂, hk₂_pos⟩ := (reachableUnder_iff P₂ est.machine.init z).mp hinit_z₂
    have hC_closed₂ : ∀ u ∈ C, ∀ v : Fin S, v ∉ C → P₂ u v = 0 := fun u hu v hv ↦ by
      have hzu : ReachableUnder P₁ z u := (Finset.mem_filter.mp hu).2
      have hzv : ¬ ReachableUnder P₁ z v :=
        fun h ↦ hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hP₁0 : P₁ u v = 0 := closedRec_no_exit_class hP₁.nonneg hzu hzv
      exact le_antisymm (not_lt.mp fun hlt ↦ by linarith [(hsame_pos u v).mpr hlt]) (hP₂.nonneg u v)
    have hC_sum_pow₂ : ∀ (m : ℕ) (u : Fin S), u ∈ C → ∑ v ∈ C, (P₂ ^ m) u v = 1 := by
      intro m
      induction m with
      | zero =>
        intro u hu
        simp [Matrix.one_apply, hu]
      | succ m ih =>
        intro u hu
        simp_rw [pow_succ', Matrix.mul_apply]
        rw [Finset.sum_comm]
        calc ∑ w : Fin S, ∑ v ∈ C, P₂ u w * (P₂ ^ m) w v
            = ∑ w : Fin S, P₂ u w * ∑ v ∈ C, (P₂ ^ m) w v :=
              Finset.sum_congr rfl fun w _ ↦ (Finset.mul_sum _ _ _).symm
          _ = ∑ w ∈ C, P₂ u w * ∑ v ∈ C, (P₂ ^ m) w v := by
              refine (Finset.sum_subset (Finset.subset_univ C) fun w _ hw ↦ ?_).symm
              rw [hC_closed₂ u hu w hw, zero_mul]
          _ = ∑ w ∈ C, P₂ u w * 1 := Finset.sum_congr rfl fun w hw ↦ by rw [ih w hw]
          _ = ∑ w : Fin S, P₂ u w := by
              simp only [mul_one]
              exact Finset.sum_subset (Finset.subset_univ C) fun w _ hw ↦ hC_closed₂ u hu w hw
          _ = 1 := hP₂.row_sum u
    have hz_in_C : z ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ z, reachableUnder_refl P₁ z⟩
    have hmass_ge : ∀ m : ℕ,
        (P₂ ^ k₂) est.machine.init z ≤ ∑ v ∈ C, (μ₀ ᵥ* (P₂ ^ (k₂ + m))) v := fun m ↦ by
      have hterm : ∑ v ∈ C, (μ₀ ᵥ* (P₂ ^ (k₂ + m))) v =
          ∑ w : Fin S, (P₂ ^ k₂) est.machine.init w * ∑ v ∈ C, (P₂ ^ m) w v := by
        simp_rw [hμ₀_pow, pow_add, Matrix.mul_apply, Finset.mul_sum]
        exact Finset.sum_comm
      rw [hterm]
      calc (P₂ ^ k₂) est.machine.init z
          = (P₂ ^ k₂) est.machine.init z * ∑ v ∈ C, (P₂ ^ m) z v := by
            rw [hC_sum_pow₂ m z hz_in_C, mul_one]
        _ ≤ ∑ w : Fin S, (P₂ ^ k₂) est.machine.init w * ∑ v ∈ C, (P₂ ^ m) w v :=
            Finset.single_le_sum (fun w _ ↦ mul_nonneg
              (matrix_pow_nonneg hP₂.nonneg k₂ est.machine.init w)
              (Finset.sum_nonneg fun v _ ↦ matrix_pow_nonneg hP₂.nonneg m w v))
              (Finset.mem_univ z)
    obtain ⟨π₂, ms₂, hms₂_mono, -, -, hπ₂_lim⟩ :=
      exists_cesaro_cluster_stationary_subseq hP₂ hμ₀ tendsto_id
    have hms₂_strict : StrictMono ms₂ := fun _ _ hab ↦ hms₂_mono hab
    have hsum_lim₂ : Tendsto (fun k : ℕ ↦ ∑ v ∈ C,
        ((ms₂ k + 1 : ℕ) : ℝ)⁻¹ * ∑ t ∈ Finset.range (ms₂ k + 1), (μ₀ ᵥ* (P₂ ^ t)) v)
        atTop (𝓝 (∑ v ∈ C, π₂ v)) :=
      tendsto_sum_finset fun v _ ↦ (continuous_apply v).continuousAt.tendsto.comp hπ₂_lim
    have hces_ge : ∀ᶠ k : ℕ in atTop,
        (P₂ ^ k₂) est.machine.init z *
          (((ms₂ k + 1 - k₂ : ℕ) : ℝ) / ((ms₂ k + 1 : ℕ) : ℝ)) ≤
        ∑ v ∈ C, ((ms₂ k + 1 : ℕ) : ℝ)⁻¹ *
          ∑ t ∈ Finset.range (ms₂ k + 1), (μ₀ ᵥ* (P₂ ^ t)) v := by
      have hms₂_ev : ∀ᶠ k : ℕ in atTop, k₂ ≤ ms₂ k + 1 :=
        (hms₂_strict.tendsto_atTop.eventually_ge_atTop k₂).mono fun k hk ↦ by omega
      filter_upwards [hms₂_ev] with k hk
      have hN_pos : (0 : ℝ) < ((ms₂ k + 1 : ℕ) : ℝ) := by positivity
      have hrew : ∑ v ∈ C, ((ms₂ k + 1 : ℕ) : ℝ)⁻¹ *
            ∑ t ∈ Finset.range (ms₂ k + 1), (μ₀ ᵥ* (P₂ ^ t)) v =
          ((ms₂ k + 1 : ℕ) : ℝ)⁻¹ *
            ∑ t ∈ Finset.range (ms₂ k + 1), ∑ v ∈ C, (μ₀ ᵥ* (P₂ ^ t)) v := by
        rw [← Finset.mul_sum, Finset.sum_comm]
      rw [hrew, ← Finset.sum_range_add_sum_Ico _ hk]
      have hnonneg : 0 ≤ ∑ t ∈ Finset.range k₂, ∑ v ∈ C, (μ₀ ᵥ* (P₂ ^ t)) v :=
        Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun v _ ↦
          ((hP₂.pow t).vecMul_isProbDist hμ₀).nonneg v
      have htail : ((ms₂ k + 1 - k₂ : ℕ) : ℝ) * (P₂ ^ k₂) est.machine.init z ≤
          ∑ t ∈ Finset.Ico k₂ (ms₂ k + 1), ∑ v ∈ C, (μ₀ ᵥ* (P₂ ^ t)) v := by
        calc ((ms₂ k + 1 - k₂ : ℕ) : ℝ) * (P₂ ^ k₂) est.machine.init z
            = ∑ _t ∈ Finset.Ico k₂ (ms₂ k + 1), (P₂ ^ k₂) est.machine.init z := by
              simp [Nat.card_Ico]
          _ ≤ ∑ t ∈ Finset.Ico k₂ (ms₂ k + 1), ∑ v ∈ C, (μ₀ ᵥ* (P₂ ^ t)) v := by
              refine Finset.sum_le_sum fun t ht ↦ ?_
              obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Finset.mem_Ico.mp ht).1
              rw [hm]
              exact hmass_ge m
      have hle_mul : (P₂ ^ k₂) est.machine.init z * ((ms₂ k + 1 - k₂ : ℕ) : ℝ) ≤
          ∑ t ∈ Finset.range k₂, ∑ v ∈ C, (μ₀ ᵥ* (P₂ ^ t)) v +
            ∑ t ∈ Finset.Ico k₂ (ms₂ k + 1), ∑ v ∈ C, (μ₀ ᵥ* (P₂ ^ t)) v := by
        linarith
      calc (P₂ ^ k₂) est.machine.init z *
            (((ms₂ k + 1 - k₂ : ℕ) : ℝ) / ((ms₂ k + 1 : ℕ) : ℝ))
          = ((ms₂ k + 1 : ℕ) : ℝ)⁻¹ *
              ((P₂ ^ k₂) est.machine.init z * ((ms₂ k + 1 - k₂ : ℕ) : ℝ)) := by ring
        _ ≤ ((ms₂ k + 1 : ℕ) : ℝ)⁻¹ *
              (∑ t ∈ Finset.range k₂, ∑ v ∈ C, (μ₀ ᵥ* (P₂ ^ t)) v +
                ∑ t ∈ Finset.Ico k₂ (ms₂ k + 1), ∑ v ∈ C, (μ₀ ᵥ* (P₂ ^ t)) v) :=
            mul_le_mul_of_nonneg_left hle_mul (inv_nonneg.mpr hN_pos.le)
    have hfrac_lim : Tendsto (fun k : ℕ ↦
        (P₂ ^ k₂) est.machine.init z *
          (((ms₂ k + 1 - k₂ : ℕ) : ℝ) / ((ms₂ k + 1 : ℕ) : ℝ)))
        atTop (𝓝 ((P₂ ^ k₂) est.machine.init z)) := by
      have hsub : Tendsto (fun k : ℕ ↦
          (1 : ℝ) - (k₂ : ℝ) * ((ms₂ k + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 1) := by
        have hms₁_up : Tendsto (fun k : ℕ ↦ ((ms₂ k + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp
            (StrictMono.tendsto_atTop fun _ _ hab ↦ Nat.add_lt_add_right (hms₂_strict hab) 1))
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_const_nhds (x := (k₂ : ℝ))).mul hms₁_up)
      have hmul := (tendsto_const_nhds (x := (P₂ ^ k₂) est.machine.init z)).mul hsub
      rw [mul_one] at hmul
      refine hmul.congr' ?_
      filter_upwards [hms₂_strict.tendsto_atTop.eventually_ge_atTop k₂] with k hk
      have hle : k₂ ≤ ms₂ k + 1 := by omega
      have hN_pos : (0 : ℝ) < ((ms₂ k + 1 : ℕ) : ℝ) := by positivity
      rw [Nat.cast_sub hle]
      field_simp [hN_pos.ne']
    have hπ₂_sum_pos : 0 < ∑ v ∈ C, π₂ v :=
      lt_of_lt_of_le hk₂_pos (le_of_tendsto_of_tendsto hfrac_lim hsum_lim₂ hces_ge)
    have ⟨u, huC, hu_pos₂⟩ : ∃ u ∈ C, 0 < π₂ u := by
      by_contra! hnonpos
      have hle0 : ∑ v ∈ C, π₂ v ≤ 0 := Finset.sum_nonpos hnonpos
      linarith
    have hu_pos₁ : 0 < π₁ u := hπ₁_C u huC
    have herr_close : ∀ (p : PMF (Fin n)) (π : Fin S → ℝ) (ms : ℕ → ℕ),
        StrictMono ms →
        Tendsto (fun k : ℕ ↦ fun s : Fin S ↦
          ((ms k + 1 : ℕ) : ℝ)⁻¹ *
            ∑ t ∈ Finset.range (ms k + 1), (μ₀ ᵥ* ((est.machine.transMatrix p) ^ t)) s)
          atTop (𝓝 π) →
        0 < π u → |est.estimate u - shannonEntropyBits p| ≤ ε := by
      intro p π ms hms_mono hπ_lim hu_pos
      by_contra! hgt
      have hterm_le : ∀ t : ℕ, ((est.machine.stateDist p t) u).toReal ≤ est.errProb p ε t := by
        intro t
        rw [EntropyEstimator.errProb_eq_sum_ite]
        simpa [hgt] using Finset.single_le_sum
          (f := fun s : Fin S ↦ if |est.estimate s - shannonEntropyBits p| > ε then
            ((est.machine.stateDist p t) s).toReal else 0)
          (fun s _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
          (Finset.mem_univ u)
      have hlim_le0 : Filter.limsup (fun t : ℕ ↦ est.errProb p ε t) atTop ≤ 0 :=
        (est.limsup_errProb_le_worstCaseErrProb p ε).trans hest
      have hbdd : atTop.IsBoundedUnder (· ≤ ·) (fun t : ℕ ↦ est.errProb p ε t) :=
        ⟨1, Filter.eventually_map.mpr (Eventually.of_forall (est.errProb_le_one p ε))⟩
      obtain ⟨t₀, ht₀⟩ := Filter.eventually_atTop.mp
        (Filter.eventually_lt_of_limsup_lt (lt_of_le_of_lt hlim_le0 (half_pos hu_pos)) hbdd)
      have hpt : ∀ t : ℕ, (μ₀ ᵥ* ((est.machine.transMatrix p) ^ t)) u ≤
          (if t < t₀ then (1 : ℝ) else 0) + π u / 2 := fun t ↦ by
        rw [← hstate_eq p t u]
        by_cases ht : t < t₀
        · simp only [ht, ↓reduceIte]
          have hle1 : ((est.machine.stateDist p t) u).toReal ≤ 1 := by
            simpa using ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ u)
          linarith
        · simp only [ht, ↓reduceIte, zero_add]
          exact (hterm_le t).trans (ht₀ t (not_lt.mp ht)).le
      have hces_le : ∀ k : ℕ, ((ms k + 1 : ℕ) : ℝ)⁻¹ *
          ∑ t ∈ Finset.range (ms k + 1), (μ₀ ᵥ* ((est.machine.transMatrix p) ^ t)) u ≤
          (t₀ : ℝ) * ((ms k + 1 : ℕ) : ℝ)⁻¹ + π u / 2 := fun k ↦ by
        have hN_pos : (0 : ℝ) < ((ms k + 1 : ℕ) : ℝ) := by positivity
        have hsum1 : ∑ t ∈ Finset.range (ms k + 1),
            (if t < t₀ then (1 : ℝ) else 0) ≤ (t₀ : ℝ) := by
          have hsub : (Finset.range (ms k + 1)).filter (· < t₀) ⊆ Finset.range t₀ :=
            fun t ht ↦ Finset.mem_range.mpr (Finset.mem_filter.mp ht).2
          calc ∑ t ∈ Finset.range (ms k + 1), (if t < t₀ then (1 : ℝ) else 0)
              = ∑ _t ∈ (Finset.range (ms k + 1)).filter (· < t₀), (1 : ℝ) := by
                rw [Finset.sum_filter]
            _ = (((Finset.range (ms k + 1)).filter (· < t₀)).card : ℝ) := by simp
            _ ≤ ((Finset.range t₀).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
            _ = (t₀ : ℝ) := by simp
        have hsum_all := Finset.sum_le_sum fun t (_ : t ∈ Finset.range (ms k + 1)) ↦ hpt t
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_all
        calc ((ms k + 1 : ℕ) : ℝ)⁻¹ *
              ∑ t ∈ Finset.range (ms k + 1), (μ₀ ᵥ* ((est.machine.transMatrix p) ^ t)) u
            ≤ ((ms k + 1 : ℕ) : ℝ)⁻¹ *
                ((t₀ : ℝ) + ((ms k + 1 : ℕ) : ℝ) * (π u / 2)) :=
              mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hN_pos.le)
          _ = (t₀ : ℝ) * ((ms k + 1 : ℕ) : ℝ)⁻¹ + π u / 2 := by
              rw [mul_add, inv_mul_cancel_left₀ hN_pos.ne', mul_comm (t₀ : ℝ)]
      have hcoord := (continuous_apply u).continuousAt.tendsto.comp hπ_lim
      have hrhs_lim : Tendsto (fun k : ℕ ↦ (t₀ : ℝ) * ((ms k + 1 : ℕ) : ℝ)⁻¹ + π u / 2)
          atTop (𝓝 (π u / 2)) := by
        have hinv : Tendsto (fun k : ℕ ↦ ((ms k + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp
            (StrictMono.tendsto_atTop fun _ _ hab ↦ Nat.add_lt_add_right (hms_mono hab) 1))
        simpa using ((tendsto_const_nhds (x := (t₀ : ℝ))).mul hinv).add
          (tendsto_const_nhds (x := π u / 2))
      have hcontr := le_of_tendsto_of_tendsto hcoord hrhs_lim (Eventually.of_forall hces_le)
      linarith
    have hms₁_strict : StrictMono ms₁ := fun _ _ hab ↦ hms₁_mono hab
    have hms₂_strict : StrictMono ms₂ := fun _ _ hab ↦ hms₂_mono hab
    have hc₁ := herr_close p₁ π₁ ms₁ hms₁_strict hπ₁_lim hu_pos₁
    have hc₂ := herr_close p₂ π₂ ms₂ hms₂_strict hπ₂_lim hu_pos₂
    have htri : |shannonEntropyBits p₁ - shannonEntropyBits p₂| ≤ 2 * ε := by
      have h1 := abs_sub_le (shannonEntropyBits p₁) (est.estimate u) (shannonEntropyBits p₂)
      rw [abs_sub_comm (shannonEntropyBits p₁) (est.estimate u)] at h1
      linarith
    have hdiff := (le_abs_self _).trans htri
    linarith [hp₁_ent, hp₂_ent]
  rw [minimaxEntropyStates_def, hempty, Nat.sInf_empty]

/-- **Sharpness of `0 < δ` in Theorem 2 (`thm:lower_bound`, Part 1, quantization)**:
whenever `2 ≤ n`, `0 < ε`, and `2 * ε < Real.logb 2 n`, the quantization lower bound fails strictly
at `δ = 0` because `minimaxEntropyStates n ε 0 = 0 < Real.logb 2 n / (2 * ε)`. -/
theorem not_lower_bound_quantization_of_delta_eq_zero {n : ℕ} (hn : 2 ≤ n)
    {ε : ℝ} (hε : 0 < ε) (hsmall : 2 * ε < Real.logb 2 n) :
    ¬ (Real.logb 2 n / (2 * ε) ≤ (minimaxEntropyStates n ε 0 : ℝ)) := by
  rw [minimaxEntropyStates_eq_zero_of_delta_eq_zero hn hsmall, Nat.cast_zero, not_le]
  exact div_pos (by linarith) (by positivity)

/-- **Sharpness of `0 < δ` in Theorem 2 (`thm:lower_bound`, Part 2, uniformity)**:
whenever `2 ≤ n` and `0 < ε < 1 / (4 * Real.log 2)`, the uniformity-testing lower bound fails
strictly at `δ = 0` because `minimaxEntropyStates n ε 0 = 0 < n * (1 - 2 * √(ε ln 2))`. -/
theorem not_lower_bound_uniformity_of_delta_eq_zero {n : ℕ} (hn : 2 ≤ n)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / (4 * Real.log 2)) :
    ¬ ((n : ℝ) * (1 - 2 * Real.sqrt (ε * Real.log 2)) ≤ (minimaxEntropyStates n ε 0 : ℝ)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlogn_ge1 : 1 ≤ Real.logb 2 (n : ℝ) := by
    rw [← Real.logb_self_eq_one one_lt_two]
    exact Real.logb_le_logb_of_le one_lt_two zero_lt_two (by exact_mod_cast hn)
  have hmul : ε * Real.log 2 < 1 / 4 := by
    have h1 := (lt_div_iff₀ (by positivity : 0 < 4 * Real.log 2)).mp hε1
    linarith
  have hsmall : 2 * ε < Real.logb 2 n := by
    have h1 : 2 * ε * (2 * Real.log 2) < 1 := by linarith
    have h2 : 2 * ε < 1 := by nlinarith
    linarith
  rw [minimaxEntropyStates_eq_zero_of_delta_eq_zero hn hsmall, Nat.cast_zero, not_le]
  have hsqrt_lt : Real.sqrt (ε * Real.log 2) < 1 / 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  exact mul_pos hn_pos (by linarith)

/-- **Sharpness of `δ < 1` in Theorem 2 (`thm:lower_bound`)**: whenever `1 ≤ δ`, `0 < ε`,
and `2 * ε < Real.logb 2 n`, the quantization lower bound fails strictly because
`minimaxEntropyStates n ε δ = 1 < Real.logb 2 n / (2 * ε)`. -/
theorem not_lower_bound_quantization_of_one_le_delta {n : ℕ} {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 1 ≤ δ) (hsmall : 2 * ε < Real.logb 2 n) :
    ¬ (Real.logb 2 n / (2 * ε) ≤ (minimaxEntropyStates n ε δ : ℝ)) := by
  rw [minimaxEntropyStates_eq_one_of_one_le_delta n hδ, Nat.cast_one, not_le,
    one_lt_div (by positivity)]
  exact hsmall

end Papers.arxiv_2406_06312

end
