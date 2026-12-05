module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zakaria Derbazi, "On a connection between
   total positivity and Bernoulli stopping problems", arXiv:2411.07103,
   https://arxiv.org/abs/2411.07103. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07103.Unimodality
public import Papers.arxiv_2411_07103.BernoulliStopping

import PaperLib.Combinatorics.TrianglePacking.Multipartite
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Odds Ratios, Elementary Symmetric Sums, and Last-Success Probabilities

This module formalizes the finite- and infinite-horizon success-count probabilities, odds ratios,
elementary symmetric polynomials, and embedded Markov chain recurrences from Section 4 of
Zakaria Derbazi, *"On a connection between total positivity and Bernoulli
stopping problems"* (`arXiv:2411.07103`).

## Main declarations

- `Papers.arxiv_2411_07103.oddsRatio`, `Papers.arxiv_2411_07103.tailZeroProb`: odds ratios
  $r_k = p_k / (1 - p_k)$ and infinite-tail zero-success probabilities $s_0(k) = \prod_{j \ge k}
  (1 - p_j)$.
- `Papers.arxiv_2411_07103.finTailZeroProb`, `Papers.arxiv_2411_07103.finOddsEsymm`,
  `Papers.arxiv_2411_07103.finSuccessProb`, `Papers.arxiv_2411_07103.finRangeSuccessProb`:
  finite-horizon quantities $s_0(k, n)$, $e_m(k, n)$, $s_m(k, n)$, and $u_m(k, n; \ell)$.
- `Papers.arxiv_2411_07103.infOddsEsymm`, `Papers.arxiv_2411_07103.infSuccessProb`,
  `Papers.arxiv_2411_07103.infRangeSuccessProb`: infinite-horizon elementary symmetric sums
  $e_m(k)$, exact-count success probabilities $s_m(k)$, and range success probabilities
  $u_m(k; \ell)$.
- `Papers.arxiv_2411_07103.infOddsEsymm_succ_split`,
  `Papers.arxiv_2411_07103.infSuccessProb_step`,
  `Papers.arxiv_2411_07103.infRangeSuccessProb_step`,
  `Papers.arxiv_2411_07103.embeddedTransition_infSuccessProb`,
  `Papers.arxiv_2411_07103.continuationPayoff_infRangeSuccessProb`: Pascal/step recurrences and
  embedded Markov chain identities.
- `Papers.arxiv_2411_07103.infOddsEsymm_newton`,
  `Papers.arxiv_2411_07103.infOddsEsymm_le_imp_succ`,
  `Papers.arxiv_2411_07103.exists_infOddsEsymm_le`: Newton's inequality for infinite elementary
  symmetric sums and forward persistence of $e_m(k) \le e_{\ell - 1}(k)$.

## Source correspondence

- `myopic_20251225.tex:534-552`: `oddsRatio`, `tailZeroProb`,
  `finTailZeroProb`, `finOddsEsymm`, `finSuccessProb`, `finRangeSuccessProb`, `infOddsEsymm`,
  `infSuccessProb`, `infRangeSuccessProb`.
- `myopic_20251225.tex:561-564`, `:599`, `:628`:
  `infOddsEsymm_succ_split`, `infSuccessProb_step`, `infRangeSuccessProb_step`,
  `infRangeSuccessProb_pred_sub_eq`, `embeddedTransition_infSuccessProb`,
  `continuationPayoff_infRangeSuccessProb`, `infOddsEsymm_le_imp_succ`, `exists_infOddsEsymm_le`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2411_07103

public section

open Filter Finset MeasureTheory ProbabilityTheory Topology
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory

/-! ### Section 1: Odds ratios, tail zero probabilities, and symmetric polynomials -/

section OddsAndSymmetric

/-- Odds ratio $r_k = p_k / (1 - p_k)$ of trial $k$. -/
noncomputable def oddsRatio (p : ℕ → ℝ) (k : ℕ) : ℝ :=
  p k / (1 - p k)

/-- Definitional unfolding of `oddsRatio`. -/
theorem oddsRatio_def (p : ℕ → ℝ) (k : ℕ) :
    oddsRatio p k = p k / (1 - p k) := by
  unfold oddsRatio
  rfl

/-- Nonnegativity of `oddsRatio p k` when `0 ≤ p k` and `p k < 1`. -/
theorem oddsRatio_nonneg {p : ℕ → ℝ} {k : ℕ} (hp0 : 0 ≤ p k) (hp1 : p k < 1) :
    0 ≤ oddsRatio p k := by
  rw [oddsRatio_def]
  exact div_nonneg hp0 (sub_nonneg.mpr hp1.le)

/-- Strict positivity of `oddsRatio p k` when `0 < p k` and `p k < 1`. -/
theorem oddsRatio_pos {p : ℕ → ℝ} {k : ℕ} (hp0 : 0 < p k) (hp1 : p k < 1) :
    0 < oddsRatio p k := by
  rw [oddsRatio_def]
  exact div_pos hp0 (sub_pos.mpr hp1)

/-- Identity `oddsRatio p k * (1 - p k) = p k` when `p k < 1`. -/
theorem oddsRatio_mul_one_sub {p : ℕ → ℝ} {k : ℕ} (hp1 : p k < 1) :
    oddsRatio p k * (1 - p k) = p k := by
  rw [oddsRatio_def]
  exact div_mul_cancel₀ (p k) (sub_ne_zero.mpr hp1.ne')

/-- Summability of `k ↦ oddsRatio p (k + 1)` when `0 ≤ p k < 1` and `∑ p_{k+1} < ∞`. -/
theorem summable_oddsRatio {p : ℕ → ℝ} (hp : ∀ k ≥ 1, 0 ≤ p k ∧ p k < 1)
    (hsum : Summable (fun k : ℕ ↦ p (k + 1))) :
    Summable (fun k : ℕ ↦ oddsRatio p (k + 1)) := by
  have htend : Tendsto (fun k : ℕ ↦ p (k + 1)) atTop (𝓝 0) := hsum.tendsto_atTop_zero
  have hev : ∀ᶠ k : ℕ in atTop, p (k + 1) < (1 / 2 : ℝ) :=
    (tendsto_order.mp htend).2 (1 / 2 : ℝ) (by norm_num)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨K, hK⟩ := hev
  rw [← summable_nat_add_iff K]
  refine Summable.of_nonneg_of_le
    (fun n ↦ oddsRatio_nonneg (hp (n + K + 1) (by omega)).1 (hp (n + K + 1) (by omega)).2)
    (fun n ↦ ?_) ((summable_nat_add_iff K).mpr (hsum.mul_left 2))
  have hlt : p (n + K + 1) < 1 / 2 := hK (n + K) (by omega)
  have hnn : 0 ≤ p (n + K + 1) := (hp (n + K + 1) (by omega)).1
  rw [oddsRatio_def, div_le_iff₀ (by linarith)]
  nlinarith

/-- Infinite-tail zero-success probability $s_0(k) = \prod_{j=0}^{\infty} (1 - p_{k+j})$. -/
noncomputable def tailZeroProb (p : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∏' j : ℕ, (1 - p (k + j))

/-- Definitional unfolding of `tailZeroProb`. -/
theorem tailZeroProb_def (p : ℕ → ℝ) (k : ℕ) :
    tailZeroProb p k = ∏' j : ℕ, (1 - p (k + j)) := by
  unfold tailZeroProb
  rfl

private lemma summable_shift_from {p : ℕ → ℝ} (hsum : Summable (fun j : ℕ ↦ p (j + 1)))
    {k : ℕ} (hk : 1 ≤ k) :
    Summable (fun j : ℕ ↦ p (k + j)) := by
  have hs := (summable_nat_add_iff (k - 1)).mpr hsum
  refine hs.congr fun j ↦ ?_
  congr 1
  omega

/-- Convergence and strict positivity of `tailZeroProb p k` for `k ≥ 1` when `0 ≤ p j < 1`
and `∑ p_{j+1} < ∞`. -/
theorem multipliable_and_pos_tailZeroProb {p : ℕ → ℝ} (hp : ∀ j ≥ 1, 0 ≤ p j ∧ p j < 1)
    (hsum : Summable (fun j : ℕ ↦ p (j + 1))) {k : ℕ} (hk : 1 ≤ k) :
    Multipliable (fun j : ℕ ↦ 1 - p (k + j)) ∧ 0 < tailZeroProb p k := by
  have hpos : ∀ j : ℕ, 0 < 1 - p (k + j) := fun j ↦ sub_pos.mpr (hp (k + j) (by omega)).2
  have hle : ∀ j : ℕ, 1 - p (k + j) ≤ 1 := fun j ↦ sub_le_self _ (hp (k + j) (by omega)).1
  have hodds : Summable (fun j : ℕ ↦ oddsRatio p (k + j)) := by
    have h0 := (summable_nat_add_iff (k - 1)).mpr (summable_oddsRatio hp hsum)
    exact h0.congr fun j ↦ by congr 1; omega
  have hlog_summ : Summable (fun j : ℕ ↦ -Real.log (1 - p (k + j))) := by
    refine Summable.of_nonneg_of_le (fun j ↦ neg_nonneg.mpr (Real.log_nonpos (hpos j).le (hle j)))
      (fun j ↦ ?_) hodds
    have hinv_pos : 0 < (1 - p (k + j))⁻¹ := inv_pos.mpr (hpos j)
    have hlog_inv : -Real.log (1 - p (k + j)) = Real.log (1 - p (k + j))⁻¹ :=
      (Real.log_inv (1 - p (k + j))).symm
    rw [hlog_inv]
    calc Real.log (1 - p (k + j))⁻¹ ≤ (1 - p (k + j))⁻¹ - 1 :=
          Real.log_le_sub_one_of_pos hinv_pos
      _ = oddsRatio p (k + j) := by
          rw [oddsRatio_def]; field_simp [(hpos j).ne']; ring
  have hlog_summ' : Summable (fun j : ℕ ↦ Real.log (1 - p (k + j))) := by
    simpa using hlog_summ.neg
  have hexp : HasProd (fun j : ℕ ↦ 1 - p (k + j))
      (Real.exp (∑' j : ℕ, Real.log (1 - p (k + j)))) := by
    have hfun : (Real.exp ∘ fun j : ℕ ↦ Real.log (1 - p (k + j))) = fun j ↦ 1 - p (k + j) :=
      funext fun j ↦ Real.exp_log (hpos j)
    rw [← hfun]
    exact hlog_summ'.hasSum.rexp
  rw [tailZeroProb_def, hexp.tprod_eq]
  exact ⟨hexp.multipliable, Real.exp_pos _⟩

/-- Strict positivity `0 < tailZeroProb p k` for `k ≥ 1`. -/
theorem tailZeroProb_pos {p : ℕ → ℝ} (hp : ∀ j ≥ 1, 0 ≤ p j ∧ p j < 1)
    (hsum : Summable (fun j : ℕ ↦ p (j + 1))) {k : ℕ} (hk : 1 ≤ k) :
    0 < tailZeroProb p k :=
  (multipliable_and_pos_tailZeroProb hp hsum hk).2

/-- Upper bound `tailZeroProb p k ≤ 1` for `k ≥ 1`. -/
theorem tailZeroProb_le_one {p : ℕ → ℝ} (hp : ∀ j ≥ 1, 0 ≤ p j ∧ p j < 1)
    (hsum : Summable (fun j : ℕ ↦ p (j + 1))) {k : ℕ} (hk : 1 ≤ k) :
    tailZeroProb p k ≤ 1 := by
  have hmult := (multipliable_and_pos_tailZeroProb hp hsum hk).1
  rw [tailZeroProb_def]
  refine le_of_tendsto hmult.hasProd.tendsto_prod_nat (Eventually.of_forall fun N ↦ ?_)
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.prod_range_succ]
    have h0 : 0 ≤ ∏ j ∈ Finset.range N, (1 - p (k + j)) :=
      Finset.prod_nonneg fun j _ ↦ (sub_pos.mpr (hp (k + j) (by omega)).2).le
    have h1 : 1 - p (k + N) ≤ 1 := sub_le_self _ (hp (k + N) (by omega)).1
    nlinarith

/-- One-step product recurrence $s_0(k) = (1 - p_k) s_0(k + 1)$ for $k \ge 1$. -/
theorem tailZeroProb_eq_one_sub_mul {p : ℕ → ℝ} (hp : ∀ j ≥ 1, 0 ≤ p j ∧ p j < 1)
    (hsum : Summable (fun j : ℕ ↦ p (j + 1))) {k : ℕ} (hk : 1 ≤ k) :
    tailZeroProb p k = (1 - p k) * tailZeroProb p (k + 1) := by
  have hmult0 := (multipliable_and_pos_tailZeroProb hp hsum hk).1
  have hmult1 := (multipliable_and_pos_tailZeroProb hp hsum (by omega : 1 ≤ k + 1)).1
  have ht1 : Tendsto (fun N : ℕ ↦ ∏ j ∈ Finset.range (N + 1), (1 - p (k + j))) atTop
      (𝓝 (tailZeroProb p k)) :=
    (hmult0.hasProd.tendsto_prod_nat).comp (tendsto_add_atTop_nat 1)
  have ht2 : Tendsto (fun N : ℕ ↦ (1 - p k) * ∏ j ∈ Finset.range N, (1 - p (k + 1 + j))) atTop
      (𝓝 ((1 - p k) * tailZeroProb p (k + 1))) :=
    tendsto_const_nhds.mul hmult1.hasProd.tendsto_prod_nat
  have heq : (fun N : ℕ ↦ ∏ j ∈ Finset.range (N + 1), (1 - p (k + j))) =
      fun N : ℕ ↦ (1 - p k) * ∏ j ∈ Finset.range N, (1 - p (k + 1 + j)) := by
    ext N
    rw [Finset.prod_range_succ' (fun j ↦ 1 - p (k + j)) N, add_zero, mul_comm]
    congr 2
    ext j
    congr 1
    congr 1
    omega
  rw [heq] at ht1
  exact tendsto_nhds_unique ht1 ht2

/-- Monotonicity $s_0(a) \le s_0(b)$ for $1 \le a \le b$. -/
theorem tailZeroProb_mono {p : ℕ → ℝ} (hp : ∀ j ≥ 1, 0 ≤ p j ∧ p j < 1)
    (hsum : Summable (fun j : ℕ ↦ p (j + 1))) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    tailZeroProb p a ≤ tailZeroProb p b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ m ham ih =>
    have hm1 : 1 ≤ m := ha.trans ham
    calc
      tailZeroProb p a ≤ tailZeroProb p m := ih
      _ = (1 - p m) * tailZeroProb p (m + 1) := tailZeroProb_eq_one_sub_mul hp hsum hm1
      _ ≤ 1 * tailZeroProb p (m + 1) :=
        mul_le_mul_of_nonneg_right (sub_le_self _ (hp m hm1).1)
          (tailZeroProb_pos hp hsum (by omega)).le
      _ = tailZeroProb p (m + 1) := one_mul _

private lemma one_sub_sum_le_prod {a : ℕ → ℝ} (ha0 : ∀ j, 0 ≤ a j) (ha1 : ∀ j, a j ≤ 1) (N : ℕ) :
    1 - ∑ j ∈ Finset.range N, a j ≤ ∏ j ∈ Finset.range N, (1 - a j) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have haN0 : 0 ≤ a N := ha0 N
    have haN1 : 0 ≤ 1 - a N := sub_nonneg.mpr (ha1 N)
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range N, a j := Finset.sum_nonneg fun j _ ↦ ha0 j
    nlinarith

private lemma tendsto_tsum_tail_zero {f : ℕ → ℝ} (hf : Summable f) :
    Tendsto (fun n : ℕ ↦ ∑' j : ℕ, f (j + n)) atTop (𝓝 0) := by
  have hrew : (fun n : ℕ ↦ ∑' j : ℕ, f (j + n)) =
      fun n : ℕ ↦ (∑' j : ℕ, f j) - ∑ j ∈ Finset.range n, f j := by
    ext n
    linarith [hf.sum_add_tsum_nat_add n]
  rw [hrew]
  have h1 : Tendsto (fun n : ℕ ↦ (∑' j : ℕ, f j) - ∑ j ∈ Finset.range n, f j) atTop
      (𝓝 ((∑' j : ℕ, f j) - ∑' j : ℕ, f j)) :=
    tendsto_const_nhds.sub hf.hasSum.tendsto_sum_nat
  rwa [sub_self] at h1

/-- Asymptotic limit $\lim_{k \to \infty} s_0(k) = 1$ when $\sum_{k \ge 1} p_k < \infty$. -/
theorem tendsto_tailZeroProb {p : ℕ → ℝ} (hp : ∀ j ≥ 1, 0 ≤ p j ∧ p j < 1)
    (hsum : Summable (fun j : ℕ ↦ p (j + 1))) :
    Tendsto (tailZeroProb p) atTop (𝓝 1) := by
  have hlower : ∀ k ≥ 1, 1 - ∑' j : ℕ, p (k + j) ≤ tailZeroProb p k := by
    intro k hk
    have hmult := (multipliable_and_pos_tailZeroProb hp hsum hk).1
    have hsumk := summable_shift_from hsum hk
    have ht1 : Tendsto (fun N : ℕ ↦ 1 - ∑ j ∈ Finset.range N, p (k + j)) atTop
        (𝓝 (1 - ∑' j : ℕ, p (k + j))) :=
      tendsto_const_nhds.sub hsumk.hasSum.tendsto_sum_nat
    have ht2 : Tendsto (fun N : ℕ ↦ ∏ j ∈ Finset.range N, (1 - p (k + j))) atTop
        (𝓝 (tailZeroProb p k)) :=
      hmult.hasProd.tendsto_prod_nat
    exact le_of_tendsto_of_tendsto' ht1 ht2 fun N ↦
      one_sub_sum_le_prod (fun j ↦ (hp (k + j) (by omega)).1)
        (fun j ↦ (hp (k + j) (by omega)).2.le) N
  have htail_zero : Tendsto (fun k : ℕ ↦ ∑' j : ℕ, p (k + j)) atTop (𝓝 0) := by
    have h1 := tendsto_tsum_tail_zero hsum
    have h2 := h1.comp (tendsto_sub_atTop_nat 1)
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    dsimp
    congr 1
    ext j
    congr 1
    omega
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using tendsto_const_nhds.sub htail_zero) tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with k hk
    exact hlower k hk
  · filter_upwards [eventually_ge_atTop 1] with k hk
    exact tailZeroProb_le_one hp hsum hk

/-- Finite-horizon zero-success probability $s_0(k, n) = \prod_{j=k}^n (1 - p_j)$. -/
def finTailZeroProb (p : ℕ → ℝ) (k n : ℕ) : ℝ :=
  ∏ j ∈ Finset.Icc k n, (1 - p j)

/-- Definitional unfolding of `finTailZeroProb`. -/
theorem finTailZeroProb_def (p : ℕ → ℝ) (k n : ℕ) :
    finTailZeroProb p k n = ∏ j ∈ Finset.Icc k n, (1 - p j) := by
  unfold finTailZeroProb
  rfl

/-- Finite-horizon elementary symmetric polynomial $e_m(k, n) = \sum_{|S|=m, S \subseteq [k, n]}
\prod_{j \in S} r_j$. -/
noncomputable def finOddsEsymm (p : ℕ → ℝ) (m k n : ℕ) : ℝ :=
  ∑ S ∈ (Finset.Icc k n).powersetCard m, ∏ j ∈ S, oddsRatio p j

/-- Definitional unfolding of `finOddsEsymm`. -/
theorem finOddsEsymm_def (p : ℕ → ℝ) (m k n : ℕ) :
    finOddsEsymm p m k n = ∑ S ∈ (Finset.Icc k n).powersetCard m, ∏ j ∈ S, oddsRatio p j := by
  unfold finOddsEsymm
  rfl

/-- Zero-order elementary symmetric sum `finOddsEsymm p 0 k n = 1`. -/
@[simp]
theorem finOddsEsymm_zero (p : ℕ → ℝ) (k n : ℕ) :
    finOddsEsymm p 0 k n = 1 := by
  rw [finOddsEsymm_def, Finset.powersetCard_zero]
  simp

/-- Finite-horizon probability $s_m(k, n) = s_0(k, n) e_m(k, n)$ of observing $m$ successes in
trials $k, \dots, n$. -/
noncomputable def finSuccessProb (p : ℕ → ℝ) (m k n : ℕ) : ℝ :=
  finTailZeroProb p k n * finOddsEsymm p m k n

/-- Definitional unfolding of `finSuccessProb`. -/
theorem finSuccessProb_def (p : ℕ → ℝ) (m k n : ℕ) :
    finSuccessProb p m k n = finTailZeroProb p k n * finOddsEsymm p m k n := by
  unfold finSuccessProb
  rfl

/-- Finite-horizon probability $u_m(k, n; \ell) = \sum_{j=\ell}^m s_j(k, n)$ of observing between
$\ell$ and $m$ successes in trials $k, \dots, n$. -/
noncomputable def finRangeSuccessProb (p : ℕ → ℝ) (m k n l : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc l m, finSuccessProb p j k n

/-- Definitional unfolding of `finRangeSuccessProb`. -/
theorem finRangeSuccessProb_def (p : ℕ → ℝ) (m k n l : ℕ) :
    finRangeSuccessProb p m k n l = ∑ j ∈ Finset.Icc l m, finSuccessProb p j k n := by
  unfold finRangeSuccessProb
  rfl

/-- Nonnegativity of `finOddsEsymm p m k n` for `k ≥ 1`. -/
theorem finOddsEsymm_nonneg {p : ℕ → ℝ} (hp : ∀ j ≥ 1, 0 ≤ p j ∧ p j < 1) (m : ℕ)
    {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    0 ≤ finOddsEsymm p m k n := by
  rw [finOddsEsymm_def]
  refine Finset.sum_nonneg fun S hS ↦ Finset.prod_nonneg fun j hj ↦ ?_
  have hj_icc := (Finset.mem_powersetCard.mp hS).1 hj
  have hjk := (Finset.mem_Icc.mp hj_icc).1
  exact oddsRatio_nonneg (hp j (by omega)).1 (hp j (by omega)).2

/-- Monotonicity of `finOddsEsymm p m k n` in the upper endpoint `n`. -/
theorem finOddsEsymm_mono_right {p : ℕ → ℝ} (hp : ∀ j ≥ 1, 0 ≤ p j ∧ p j < 1) (m : ℕ)
    {k n₁ n₂ : ℕ} (hk : 1 ≤ k) (hn : n₁ ≤ n₂) :
    finOddsEsymm p m k n₁ ≤ finOddsEsymm p m k n₂ := by
  rw [finOddsEsymm_def, finOddsEsymm_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.powersetCard_mono (Finset.Icc_subset_Icc_right hn)) fun S hS _ ↦ ?_
  refine Finset.prod_nonneg fun j hj ↦ ?_
  have hjk := (Finset.mem_Icc.mp ((Finset.mem_powersetCard.mp hS).1 hj)).1
  exact oddsRatio_nonneg (hp j (by omega)).1 (hp j (by omega)).2

/-- Left-endpoint Pascal splitting for `finOddsEsymm` when `1 ≤ m` and `k ≤ n`. -/
theorem finOddsEsymm_succ_left (p : ℕ → ℝ) {m k n : ℕ} (hm : 1 ≤ m) (hkn : k ≤ n) :
    finOddsEsymm p m k n =
      finOddsEsymm p m (k + 1) n + oddsRatio p k * finOddsEsymm p (m - 1) (k + 1) n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [finOddsEsymm_def, finOddsEsymm_def, finOddsEsymm_def, Nat.succ_sub_one]
  have hins : Finset.Icc k n = insert k (Finset.Icc (k + 1) n) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : k ∉ Finset.Icc (k + 1) n := by simp
  rw [hins]
  exact Finset.sum_powersetCard_succ_insert_multipartite hnotmem d (oddsRatio p)

private lemma sum_image_le_of_nonneg {α β : Type*} [DecidableEq β]
    (s : Finset α) (f : α → β) (g : β → ℝ) (hg : ∀ x ∈ s, 0 ≤ g (f x)) :
    ∑ y ∈ s.image f, g y ≤ ∑ x ∈ s, g (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hgt : ∀ x ∈ t, 0 ≤ g (f x) := fun x hx ↦ hg x (Finset.mem_insert_of_mem hx)
    rw [Finset.image_insert, Finset.sum_insert ha]
    by_cases hfa : f a ∈ t.image f
    · rw [Finset.insert_eq_of_mem hfa]
      exact (ih hgt).trans (le_add_of_nonneg_left (hg a (Finset.mem_insert_self a t)))
    · rw [Finset.sum_insert hfa]
      exact add_le_add_right (ih hgt) (g (f a))

private lemma sum_powersetCard_succ_le_mul {r : ℕ → ℝ} {s : Finset ℕ}
    (hr : ∀ j ∈ s, 0 ≤ r j) (m : ℕ) :
    ∑ S ∈ s.powersetCard (m + 1), ∏ j ∈ S, r j ≤
      (∑ T ∈ s.powersetCard m, ∏ j ∈ T, r j) * (∑ a ∈ s, r a) := by
  let P := (s.powersetCard m ×ˢ s).filter (fun q ↦ q.2 ∉ q.1)
  have hsub : s.powersetCard (m + 1) ⊆ P.image (fun q ↦ insert q.2 q.1) := by
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    obtain ⟨a, haS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    rw [Finset.mem_image]
    refine ⟨(S.erase a, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨(Finset.erase_subset _ _).trans hS.1, by
        rw [Finset.card_erase_of_mem haS, hS.2]; omega⟩, hS.1 haS⟩,
      Finset.notMem_erase a S⟩, Finset.insert_erase haS⟩
  calc
    ∑ S ∈ s.powersetCard (m + 1), ∏ j ∈ S, r j
        ≤ ∑ S ∈ P.image (fun q ↦ insert q.2 q.1), ∏ j ∈ S, r j :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun S hS _ ↦ by
        rcases Finset.mem_image.mp hS with ⟨q, hq, rfl⟩
        have hq' := Finset.mem_filter.mp hq
        rw [Finset.mem_product, Finset.mem_powersetCard] at hq'
        exact Finset.prod_nonneg fun j hj ↦ by
          rcases Finset.mem_insert.mp hj with rfl | hjT
          · exact hr q.2 hq'.1.2
          · exact hr j (hq'.1.1.1 hjT)
    _ ≤ ∑ q ∈ P, ∏ j ∈ insert q.2 q.1, r j :=
      sum_image_le_of_nonneg P (fun q ↦ insert q.2 q.1) (fun S ↦ ∏ j ∈ S, r j) fun q hq ↦ by
        have hq' := Finset.mem_filter.mp hq
        rw [Finset.mem_product, Finset.mem_powersetCard] at hq'
        exact Finset.prod_nonneg fun j hj ↦ by
          rcases Finset.mem_insert.mp hj with rfl | hjT
          · exact hr q.2 hq'.1.2
          · exact hr j (hq'.1.1.1 hjT)
    _ = ∑ q ∈ P, (∏ j ∈ q.1, r j) * r q.2 := by
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      rw [Finset.prod_insert (Finset.mem_filter.mp hq).2, mul_comm]
    _ ≤ ∑ q ∈ s.powersetCard m ×ˢ s, (∏ j ∈ q.1, r j) * r q.2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun q hq _ ↦ by
        rw [Finset.mem_product, Finset.mem_powersetCard] at hq
        exact mul_nonneg (Finset.prod_nonneg fun j hj ↦ hr j (hq.1.1 hj)) (hr q.2 hq.2)
    _ = (∑ T ∈ s.powersetCard m, ∏ j ∈ T, r j) * (∑ a ∈ s, r a) := by
      rw [Finset.sum_product, Finset.sum_mul]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      rw [Finset.mul_sum]

private lemma sum_powersetCard_prod_le_pow {r : ℕ → ℝ} {s : Finset ℕ}
    (hr : ∀ j ∈ s, 0 ≤ r j) (m : ℕ) :
    ∑ S ∈ s.powersetCard m, ∏ j ∈ S, r j ≤ (∑ j ∈ s, r j) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]
    exact (sum_powersetCard_succ_le_mul hr m).trans
      (mul_le_mul_of_nonneg_right ih (Finset.sum_nonneg hr))

/-- Upper bound `finOddsEsymm p m k n ≤ (∑' j, oddsRatio p (k + j)) ^ m`. -/
theorem finOddsEsymm_le_tsum_pow {p : ℕ → ℝ} (hp : ∀ j ≥ 1, 0 ≤ p j ∧ p j < 1)
    (hsum : Summable (fun j : ℕ ↦ p (j + 1))) (m : ℕ) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    finOddsEsymm p m k n ≤ (∑' j : ℕ, oddsRatio p (k + j)) ^ m := by
  have hr_sum : Summable (fun j : ℕ ↦ oddsRatio p (k + j)) := by
    have hs := (summable_nat_add_iff (k - 1)).mpr (summable_oddsRatio hp hsum)
    refine hs.congr fun j ↦ ?_
    congr 1
    omega
  have hr_nn : ∀ j : ℕ, 0 ≤ oddsRatio p (k + j) :=
    fun j ↦ oddsRatio_nonneg (hp (k + j) (by omega)).1 (hp (k + j) (by omega)).2
  have hle_fin : finOddsEsymm p m k n ≤ (∑ j ∈ Finset.Icc k n, oddsRatio p j) ^ m := by
    rw [finOddsEsymm_def]
    exact sum_powersetCard_prod_le_pow
      (fun j hj ↦ oddsRatio_nonneg (hp j (by have := (Finset.mem_Icc.mp hj).1; omega)).1
        (hp j (by have := (Finset.mem_Icc.mp hj).1; omega)).2) m
  have hsum_le : ∑ j ∈ Finset.Icc k n, oddsRatio p j ≤ ∑' j : ℕ, oddsRatio p (k + j) := by
    by_cases hkn : k ≤ n
    · have himg : Finset.Icc k n = (Finset.range (n + 1 - k)).image (fun j ↦ k + j) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨x - k, by omega, by omega⟩
        · rintro ⟨j, hj, rfl⟩
          omega
      rw [himg, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
      exact hr_sum.sum_le_tsum (Finset.range (n + 1 - k)) (fun j _ ↦ hr_nn j)
    · have hemp : Finset.Icc k n = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hemp, Finset.sum_empty]
      exact tsum_nonneg hr_nn
  exact hle_fin.trans (pow_le_pow_left₀
    (Finset.sum_nonneg fun j hj ↦
      oddsRatio_nonneg (hp j (by have := (Finset.mem_Icc.mp hj).1; omega)).1
        (hp j (by have := (Finset.mem_Icc.mp hj).1; omega)).2) hsum_le m)

/-- Infinite-horizon elementary symmetric sum $e_m(k) = \sup_{n \in \mathbb{N}} e_m(k, n)$
for $k \ge 1$. -/
noncomputable def infOddsEsymm (p : ℕ → ℝ) (m k : ℕ) : ℝ :=
  ⨆ n : ℕ, finOddsEsymm p m k n

/-- Definitional unfolding of `infOddsEsymm`. -/
theorem infOddsEsymm_def (p : ℕ → ℝ) (m k : ℕ) :
    infOddsEsymm p m k = ⨆ n : ℕ, finOddsEsymm p m k n := by
  unfold infOddsEsymm
  rfl

/-- Convergence $\lim_{n \to \infty} e_m(k, n) = e_m(k)$ for $k \ge 1$. -/
theorem tendsto_finOddsEsymm {p : ℕ → ℝ} (hp : ∀ j ≥ 1, 0 ≤ p j ∧ p j < 1)
    (hsum : Summable (fun j : ℕ ↦ p (j + 1))) (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ ↦ finOddsEsymm p m k n) atTop (𝓝 (infOddsEsymm p m k)) := by
  rw [infOddsEsymm_def]
  exact tendsto_atTop_ciSup (fun _ _ h ↦ finOddsEsymm_mono_right hp m hk h)
    ⟨(∑' j : ℕ, oddsRatio p (k + j)) ^ m, by
      rintro _ ⟨n, rfl⟩
      exact finOddsEsymm_le_tsum_pow hp hsum m hk n⟩

/-- Nonnegativity `0 ≤ infOddsEsymm p m k` for `k ≥ 1`. -/
theorem infOddsEsymm_nonneg {p : ℕ → ℝ} (hp : ∀ j ≥ 1, 0 ≤ p j ∧ p j < 1)
    (hsum : Summable (fun j : ℕ ↦ p (j + 1))) (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ infOddsEsymm p m k :=
  ge_of_tendsto' (tendsto_finOddsEsymm hp hsum m hk) fun n ↦ finOddsEsymm_nonneg hp m hk n

/-- Zero-order infinite-horizon elementary symmetric sum `infOddsEsymm p 0 k = 1`. -/
@[simp]
theorem infOddsEsymm_zero (p : ℕ → ℝ) (k : ℕ) :
    infOddsEsymm p 0 k = 1 := by
  rw [infOddsEsymm_def]
  simp

/-- Infinite-horizon probability $s_m(k) = s_0(k) e_m(k)$ of observing $m$ successes from trial
$k$ onward. -/
noncomputable def infSuccessProb (p : ℕ → ℝ) (m k : ℕ) : ℝ :=
  tailZeroProb p k * infOddsEsymm p m k

/-- Definitional unfolding of `infSuccessProb`. -/
theorem infSuccessProb_def (p : ℕ → ℝ) (m k : ℕ) :
    infSuccessProb p m k = tailZeroProb p k * infOddsEsymm p m k := by
  unfold infSuccessProb
  rfl

/-- Zero-success case `infSuccessProb p 0 k = tailZeroProb p k`. -/
@[simp]
theorem infSuccessProb_zero (p : ℕ → ℝ) (k : ℕ) :
    infSuccessProb p 0 k = tailZeroProb p k := by
  rw [infSuccessProb_def, infOddsEsymm_zero, mul_one]

/-- Infinite-horizon probability $u_m(k; \ell) = \sum_{j=\ell}^m s_j(k)$ of observing between
$\ell$ and $m$ successes from trial $k$ onward. -/
noncomputable def infRangeSuccessProb (p : ℕ → ℝ) (m k l : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc l m, infSuccessProb p j k

/-- Definitional unfolding of `infRangeSuccessProb`. -/
theorem infRangeSuccessProb_def (p : ℕ → ℝ) (m k l : ℕ) :
    infRangeSuccessProb p m k l = ∑ j ∈ Finset.Icc l m, infSuccessProb p j k := by
  unfold infRangeSuccessProb
  rfl

/-- Nonnegativity `0 ≤ infSuccessProb p m k` for `k ≥ 1`. -/
theorem infSuccessProb_nonneg {p : ℕ → ℝ} (hp : ∀ j ≥ 1, 0 ≤ p j ∧ p j < 1)
    (hsum : Summable (fun j : ℕ ↦ p (j + 1))) (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ infSuccessProb p m k := by
  rw [infSuccessProb_def]
  exact mul_nonneg (tailZeroProb_pos hp hsum hk).le (infOddsEsymm_nonneg hp hsum m hk)

/-- Nonnegativity `0 ≤ infRangeSuccessProb p m k l` for `k ≥ 1`. -/
theorem infRangeSuccessProb_nonneg {p : ℕ → ℝ} (hp : ∀ j ≥ 1, 0 ≤ p j ∧ p j < 1)
    (hsum : Summable (fun j : ℕ ↦ p (j + 1))) (m : ℕ) {k : ℕ} (hk : 1 ≤ k) (l : ℕ) :
    0 ≤ infRangeSuccessProb p m k l := by
  rw [infRangeSuccessProb_def]
  exact Finset.sum_nonneg fun j _ ↦ infSuccessProb_nonneg hp hsum j hk

end OddsAndSymmetric

/-! ### Section 2: Recurrences, Newton ratio persistence, and embedded Markov chain -/

section RecurrencesAndChain

/-- Pascal splitting identity $e_m(k) = e_m(k + 1) + r_k e_{m-1}(k + 1)$ for $m \ge 1, k \ge 1$. -/
theorem infOddsEsymm_succ_split {p : ℕ → ℝ} (hp : ∀ j ≥ 1, 0 ≤ p j ∧ p j < 1)
    (hsum : Summable (fun j : ℕ ↦ p (j + 1))) {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    infOddsEsymm p m k =
      infOddsEsymm p m (k + 1) + oddsRatio p k * infOddsEsymm p (m - 1) (k + 1) := by
  have ht_lhs : Tendsto (fun n : ℕ ↦ finOddsEsymm p m k (n + k)) atTop
      (𝓝 (infOddsEsymm p m k)) :=
    (tendsto_finOddsEsymm hp hsum m hk).comp (tendsto_add_atTop_nat k)
  have ht_rhs : Tendsto (fun n : ℕ ↦
      finOddsEsymm p m (k + 1) (n + k) + oddsRatio p k * finOddsEsymm p (m - 1) (k + 1) (n + k))
      atTop
      (𝓝 (infOddsEsymm p m (k + 1) + oddsRatio p k * infOddsEsymm p (m - 1) (k + 1))) :=
    ((tendsto_finOddsEsymm hp hsum m (by omega)).comp (tendsto_add_atTop_nat k)).add
      (tendsto_const_nhds.mul
        ((tendsto_finOddsEsymm hp hsum (m - 1) (by omega)).comp (tendsto_add_atTop_nat k)))
  have heq : (fun n : ℕ ↦ finOddsEsymm p m k (n + k)) =
      fun n : ℕ ↦ finOddsEsymm p m (k + 1) (n + k) +
        oddsRatio p k * finOddsEsymm p (m - 1) (k + 1) (n + k) := by
    ext n
    exact finOddsEsymm_succ_left p hm (by omega)
  rw [heq] at ht_lhs
  exact tendsto_nhds_unique ht_lhs ht_rhs

/-- Monotonicity $e_m(k + 1) \le e_m(k)$ for $k \ge 1$. -/
theorem infOddsEsymm_anti_step {p : ℕ → ℝ} (hp : ∀ j ≥ 1, 0 ≤ p j ∧ p j < 1)
    (hsum : Summable (fun j : ℕ ↦ p (j + 1))) (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    infOddsEsymm p m (k + 1) ≤ infOddsEsymm p m k := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [infOddsEsymm_succ_split hp hsum hm hk]
    have hnn := mul_nonneg (oddsRatio_nonneg (hp k hk).1 (hp k hk).2)
      (infOddsEsymm_nonneg hp hsum (m - 1) (by omega : 1 ≤ k + 1))
    linarith

/-- Product step bound $e_{d+1}(k) \le e_d(k) e_1(k)$ for $k \ge 1$. -/
theorem infOddsEsymm_succ_le_mul_one {p : ℕ → ℝ} (hp : ∀ j ≥ 1, 0 ≤ p j ∧ p j < 1)
    (hsum : Summable (fun j : ℕ ↦ p (j + 1))) (d : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    infOddsEsymm p (d + 1) k ≤ infOddsEsymm p d k * infOddsEsymm p 1 k := by
  have ht1 : Tendsto (fun n : ℕ ↦ finOddsEsymm p (d + 1) k n) atTop
      (𝓝 (infOddsEsymm p (d + 1) k)) := tendsto_finOddsEsymm hp hsum (d + 1) hk
  have ht2 : Tendsto (fun n : ℕ ↦ finOddsEsymm p d k n * finOddsEsymm p 1 k n) atTop
      (𝓝 (infOddsEsymm p d k * infOddsEsymm p 1 k)) :=
    Tendsto.mul (tendsto_finOddsEsymm hp hsum d hk) (tendsto_finOddsEsymm hp hsum 1 hk)
  refine le_of_tendsto_of_tendsto' ht1 ht2 fun n ↦ ?_
  have hr_nn : ∀ i ∈ Finset.Icc k n, 0 ≤ oddsRatio p i := fun i hi ↦
    oddsRatio_nonneg (hp i (by have := (Finset.mem_Icc.mp hi).1; omega)).1
      (hp i (by have := (Finset.mem_Icc.mp hi).1; omega)).2
  rw [finOddsEsymm_def p (d + 1) k n, finOddsEsymm_def p d k n, finOddsEsymm_def p 1 k n]
  have h1 : ∑ S ∈ (Finset.Icc k n).powersetCard 1, ∏ i ∈ S, oddsRatio p i =
      ∑ a ∈ Finset.Icc k n, oddsRatio p a := by
    rw [Finset.powersetCard_one, Finset.sum_map]
    simp
  rw [h1]
  exact sum_powersetCard_succ_le_mul hr_nn d

/-- Asymptotic vanishing $\lim_{k \to \infty} e_m(k) = 0$ for every $m \ge 1$. -/
theorem tendsto_infOddsEsymm_succ {p : ℕ → ℝ} (hp : ∀ j ≥ 1, 0 ≤ p j ∧ p j < 1)
    (hsum : Summable (fun j : ℕ ↦ p (j + 1))) {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (infOddsEsymm p m) atTop (𝓝 0) := by
  have hr_sum := summable_oddsRatio hp hsum
  have ht_r : Tendsto (fun k : ℕ ↦ ∑' j : ℕ, oddsRatio p (k + j)) atTop (𝓝 0) := by
    have h1 := tendsto_tsum_tail_zero hr_sum
    have h2 := h1.comp (tendsto_sub_atTop_nat 1)
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    dsimp
    congr 1
    ext j
    congr 1
    omega
  have hm0 : m ≠ 0 := by omega
  have ht_pow : Tendsto (fun k : ℕ ↦ (∑' j : ℕ, oddsRatio p (k + j)) ^ m) atTop (𝓝 0) := by
    have hpow := ht_r.pow m
    rwa [zero_pow hm0] at hpow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht_pow ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with k hk
    exact infOddsEsymm_nonneg hp hsum m hk
  · filter_upwards [eventually_ge_atTop 1] with k hk
    rw [infOddsEsymm_def]
    exact ciSup_le fun n ↦ finOddsEsymm_le_tsum_pow hp hsum m hk n

/-- Asymptotic vanishing $\lim_{k \to \infty} s_m(k) = 0$ for every $m \ge 1$. -/
theorem tendsto_infSuccessProb_succ {p : ℕ → ℝ} (hp : ∀ j ≥ 1, 0 ≤ p j ∧ p j < 1)
    (hsum : Summable (fun j : ℕ ↦ p (j + 1))) {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (infSuccessProb p m) atTop (𝓝 0) := by
  have h1 := (tendsto_tailZeroProb hp hsum).mul (tendsto_infOddsEsymm_succ hp hsum hm)
  rw [mul_zero] at h1
  exact h1

/-- Asymptotic vanishing $\lim_{k \to \infty} u_m(k; \ell) = 0$ for $1 \le \ell \le m$. -/
theorem tendsto_infRangeSuccessProb_succ {p : ℕ → ℝ} (hp : ∀ j ≥ 1, 0 ≤ p j ∧ p j < 1)
    (hsum : Summable (fun j : ℕ ↦ p (j + 1))) {l m : ℕ} (hl : 1 ≤ l) :
    Tendsto (fun k ↦ infRangeSuccessProb p m k l) atTop (𝓝 0) := by
  simp_rw [infRangeSuccessProb_def]
  by_cases hlm : l ≤ m
  · induction m, hlm using Nat.le_induction with
    | base =>
      simpa using tendsto_infSuccessProb_succ hp hsum hl
    | succ r hr ih =>
      have hins : Finset.Icc l (r + 1) = insert (r + 1) (Finset.Icc l r) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hsum_eq : (fun k : ℕ ↦ ∑ j ∈ Finset.Icc l (r + 1), infSuccessProb p j k) =
          fun k : ℕ ↦ infSuccessProb p (r + 1) k + ∑ j ∈ Finset.Icc l r, infSuccessProb p j k := by
        ext k
        rw [hins, Finset.sum_insert (by simp)]
      rw [hsum_eq]
      simpa using (tendsto_infSuccessProb_succ hp hsum (by omega : 1 ≤ r + 1)).add ih
  · have hemp : Finset.Icc l m = ∅ := Finset.Icc_eq_empty hlm
    simp [hemp]

/-- Forward difference identity $s_m(k + 1) - s_m(k) = p_k (s_m(k + 1) - s_{m-1}(k + 1))$
for $m \ge 1, k \ge 1$. -/
theorem infSuccessProb_step {p : ℕ → ℝ} (hp : ∀ j ≥ 1, 0 ≤ p j ∧ p j < 1)
    (hsum : Summable (fun j : ℕ ↦ p (j + 1))) {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    infSuccessProb p m (k + 1) - infSuccessProb p m k =
      p k * (infSuccessProb p m (k + 1) - infSuccessProb p (m - 1) (k + 1)) := by
  rw [infSuccessProb_def, infSuccessProb_def, infSuccessProb_def,
    tailZeroProb_eq_one_sub_mul hp hsum hk, infOddsEsymm_succ_split hp hsum hm hk]
  have hmul := oddsRatio_mul_one_sub (hp k hk).2
  calc
    tailZeroProb p (k + 1) * infOddsEsymm p m (k + 1) -
        (1 - p k) * tailZeroProb p (k + 1) *
          (infOddsEsymm p m (k + 1) + oddsRatio p k * infOddsEsymm p (m - 1) (k + 1))
      = p k * (tailZeroProb p (k + 1) * infOddsEsymm p m (k + 1)) -
          (oddsRatio p k * (1 - p k)) *
            (tailZeroProb p (k + 1) * infOddsEsymm p (m - 1) (k + 1)) := by ring
    _ = p k * (tailZeroProb p (k + 1) * infOddsEsymm p m (k + 1) -
          tailZeroProb p (k + 1) * infOddsEsymm p (m - 1) (k + 1)) := by
      rw [hmul]; ring

private lemma sum_Icc_sub_pred (g : ℕ → ℝ) {l m : ℕ} (hlm : l ≤ m) :
    ∑ j ∈ Finset.Icc l m, (g j - g (j - 1)) = g m - g (l - 1) := by
  induction m, hlm using Nat.le_induction with
  | base => simp
  | succ r hr ih =>
    have hins : Finset.Icc l (r + 1) = insert (r + 1) (Finset.Icc l r) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hins, Finset.sum_insert (by simp), ih, Nat.add_sub_cancel]
    ring

/-- Telescoping difference identity $u_m(k + 1; \ell) - u_m(k; \ell) =
p_k s_0(k + 1) (e_m(k + 1) - e_{\ell - 1}(k + 1))$ for $1 \le \ell \le m$ and $k \ge 1$. -/
theorem infRangeSuccessProb_step {p : ℕ → ℝ} (hp : ∀ j ≥ 1, 0 ≤ p j ∧ p j < 1)
    (hsum : Summable (fun j : ℕ ↦ p (j + 1))) {l m k : ℕ} (hl : 1 ≤ l) (hlm : l ≤ m)
    (hk : 1 ≤ k) :
    infRangeSuccessProb p m (k + 1) l - infRangeSuccessProb p m k l =
      p k * tailZeroProb p (k + 1) *
        (infOddsEsymm p m (k + 1) - infOddsEsymm p (l - 1) (k + 1)) := by
  rw [infRangeSuccessProb_def, infRangeSuccessProb_def, ← Finset.sum_sub_distrib]
  have hterm : ∀ j ∈ Finset.Icc l m,
      infSuccessProb p j (k + 1) - infSuccessProb p j k =
        p k * (infSuccessProb p j (k + 1) - infSuccessProb p (j - 1) (k + 1)) := by
    intro j hj
    have hjl := (Finset.mem_Icc.mp hj).1
    exact infSuccessProb_step hp hsum (by omega) hk
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    sum_Icc_sub_pred (fun i ↦ infSuccessProb p i (k + 1)) hlm,
    infSuccessProb_def, infSuccessProb_def]
  ring

/-- Range-difference cancellation $u_{m-1}(j; \ell - 1) - u_m(j; \ell) =
s_0(j) (e_{\ell - 1}(j) - e_m(j))$ for $1 \le \ell \le m$. -/
theorem infRangeSuccessProb_pred_sub_eq {p : ℕ → ℝ} {l m : ℕ} (hl : 1 ≤ l) (hlm : l ≤ m)
    (j : ℕ) :
    infRangeSuccessProb p (m - 1) j (l - 1) - infRangeSuccessProb p m j l =
      tailZeroProb p j * (infOddsEsymm p (l - 1) j - infOddsEsymm p m j) := by
  rw [infRangeSuccessProb_def, infRangeSuccessProb_def]
  have h1 : Finset.Icc (l - 1) (m - 1) = insert (l - 1) (Finset.Icc l (m - 1)) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have h2 : Finset.Icc l m = insert m (Finset.Icc l (m - 1)) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [h1, Finset.sum_insert (by simp; omega), h2, Finset.sum_insert (by simp; omega),
    infSuccessProb_def, infSuccessProb_def]
  ring

/-- Embedded Markov chain action on $s_{m-1}(\cdot + 1)$:
$\sum_{j=0}^{\infty} P(k, k + 1 + j) s_{m-1}(k + 2 + j) = s_m(k + 1)$ for $m \ge 1, k \ge 0$. -/
theorem embeddedTransition_infSuccessProb {p : ℕ → ℝ} (hp : ∀ j ≥ 1, 0 ≤ p j ∧ p j < 1)
    (hsum : Summable (fun j : ℕ ↦ p (j + 1))) {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    ∑' j : ℕ,
      embeddedTransition p (k : WithTop ℕ) ((k + 1 + j : ℕ) : WithTop ℕ) *
        infSuccessProb p (m - 1) (k + 2 + j) =
      infSuccessProb p m (k + 1) := by
  have hp_icc : ∀ j ≥ 1, 0 ≤ p j ∧ p j ≤ 1 := fun j hj ↦ ⟨(hp j hj).1, (hp j hj).2.le⟩
  have hterm : ∀ j : ℕ,
      embeddedTransition p (k : WithTop ℕ) ((k + 1 + j : ℕ) : WithTop ℕ) *
        infSuccessProb p (m - 1) (k + 2 + j) =
      tailZeroProb p (k + 1) *
        (infOddsEsymm p m (k + 1 + j) - infOddsEsymm p m (k + 2 + j)) := by
    intro j
    have hprod_split :
        (∏ i ∈ Finset.Ioo k (k + 1 + j), (1 - p i)) *
          ((1 - p (k + 1 + j)) * tailZeroProb p (k + 2 + j)) = tailZeroProb p (k + 1) := by
      have hind : ∀ r : ℕ,
          (∏ i ∈ Finset.Ioo k (k + 1 + r), (1 - p i)) * tailZeroProb p (k + 1 + r) =
            tailZeroProb p (k + 1) := by
        intro r
        induction r with
        | zero =>
          have hemp : Finset.Ioo k (k + 1 + 0) = ∅ := by
            ext x; simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]; omega
          simp [hemp]
        | succ r ih =>
          have hins : Finset.Ioo k (k + 1 + (r + 1)) =
              insert (k + 1 + r) (Finset.Ioo k (k + 1 + r)) := by
            ext x; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
          have hstep_tz : tailZeroProb p (k + 1 + r) =
              (1 - p (k + 1 + r)) * tailZeroProb p (k + 1 + (r + 1)) := by
            rw [tailZeroProb_eq_one_sub_mul hp hsum (by omega : 1 ≤ k + 1 + r)]
            congr 2
          rw [hins, Finset.prod_insert (by simp), mul_right_comm, ← hstep_tz, mul_comm]
          exact ih
      have h1 := hind j
      have hstep_j : tailZeroProb p (k + 1 + j) =
          (1 - p (k + 1 + j)) * tailZeroProb p (k + 2 + j) := by
        rw [tailZeroProb_eq_one_sub_mul hp hsum (by omega : 1 ≤ k + 1 + j)]
        congr 2
        omega
      rwa [hstep_j] at h1
    rw [embeddedTransition_coe_coe, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h),
      infSuccessProb_def, infOddsEsymm_succ_split hp hsum hm (by omega : 1 ≤ k + 1 + j)]
    have hsub_eq :
        infOddsEsymm p m (k + 1 + j + 1) +
          oddsRatio p (k + 1 + j) * infOddsEsymm p (m - 1) (k + 1 + j + 1) -
          infOddsEsymm p m (k + 2 + j) =
        oddsRatio p (k + 1 + j) * infOddsEsymm p (m - 1) (k + 2 + j) := by
      have hidx : k + 1 + j + 1 = k + 2 + j := by omega
      rw [hidx]; ring
    rw [hsub_eq, ← hprod_split]
    calc
      p (k + 1 + j) * (∏ i ∈ Finset.Ioo k (k + 1 + j), (1 - p i)) *
          (tailZeroProb p (k + 2 + j) * infOddsEsymm p (m - 1) (k + 2 + j))
        = (oddsRatio p (k + 1 + j) * (1 - p (k + 1 + j))) *
            (∏ i ∈ Finset.Ioo k (k + 1 + j), (1 - p i)) *
            (tailZeroProb p (k + 2 + j) * infOddsEsymm p (m - 1) (k + 2 + j)) := by
          rw [oddsRatio_mul_one_sub (hp (k + 1 + j) (by omega)).2]
      _ = (∏ i ∈ Finset.Ioo k (k + 1 + j), (1 - p i)) *
            ((1 - p (k + 1 + j)) * tailZeroProb p (k + 2 + j)) *
            (oddsRatio p (k + 1 + j) * infOddsEsymm p (m - 1) (k + 2 + j)) := by ring
  have hnonneg : ∀ j : ℕ, 0 ≤
      embeddedTransition p (k : WithTop ℕ) ((k + 1 + j : ℕ) : WithTop ℕ) *
        infSuccessProb p (m - 1) (k + 2 + j) :=
    fun j ↦ mul_nonneg (embeddedTransition_nonneg hp_icc _ _)
      (infSuccessProb_nonneg hp hsum (m - 1) (by omega))
  have htend : Tendsto
      (fun N : ℕ ↦ ∑ j ∈ Finset.range N,
        embeddedTransition p (k : WithTop ℕ) ((k + 1 + j : ℕ) : WithTop ℕ) *
          infSuccessProb p (m - 1) (k + 2 + j))
      atTop (𝓝 (infSuccessProb p m (k + 1))) := by
    simp_rw [hterm, ← Finset.mul_sum]
    have htele : ∀ N : ℕ,
        ∑ j ∈ Finset.range N, (infOddsEsymm p m (k + 1 + j) - infOddsEsymm p m (k + 2 + j)) =
          infOddsEsymm p m (k + 1) - infOddsEsymm p m (k + 1 + N) := by
      intro N
      have h := Finset.sum_range_sub' (fun j ↦ infOddsEsymm p m (k + 1 + j)) N
      have h0 : infOddsEsymm p m (k + 1 + 0) = infOddsEsymm p m (k + 1) := by congr 1
      rw [h0] at h
      have hrew : (fun j : ℕ ↦ infOddsEsymm p m (k + 1 + j) - infOddsEsymm p m (k + 2 + j)) =
          fun j : ℕ ↦ infOddsEsymm p m (k + 1 + j) - infOddsEsymm p m (k + 1 + (j + 1)) := by
        ext j; congr 2; omega
      rw [hrew, h]
    simp_rw [htele]
    rw [infSuccessProb_def]
    have ht_shift : Tendsto (fun N : ℕ ↦ infOddsEsymm p m (k + 1 + N)) atTop (𝓝 0) := by
      have h1 := (tendsto_infOddsEsymm_succ hp hsum hm).comp (tendsto_add_atTop_nat (k + 1))
      refine h1.congr fun N ↦ ?_
      dsimp
      congr 1
      omega
    simpa using tendsto_const_nhds.mul (tendsto_const_nhds.sub ht_shift)
  exact ((hasSum_iff_tendsto_nat_of_nonneg hnonneg _).mpr htend).tsum_eq

/-- Upper bound `infSuccessProb p m k ≤ 1` for all `m ≥ 0` and `k ≥ 1`. -/
theorem infSuccessProb_le_one {p : ℕ → ℝ} (hp : ∀ j ≥ 1, 0 ≤ p j ∧ p j < 1)
    (hsum : Summable (fun j : ℕ ↦ p (j + 1))) (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    infSuccessProb p m k ≤ 1 := by
  have hp_icc : ∀ j ≥ 1, 0 ≤ p j ∧ p j ≤ 1 := fun j hj ↦ ⟨(hp j hj).1, (hp j hj).2.le⟩
  induction m generalizing k with
  | zero =>
    rw [infSuccessProb_zero]
    exact tailZeroProb_le_one hp hsum hk
  | succ m ih =>
    obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [← embeddedTransition_infSuccessProb hp hsum (by omega : 1 ≤ m + 1) a, Nat.add_sub_cancel]
    have hinj : Function.Injective (fun j : ℕ ↦ a + 1 + j) := by
      intro x y h
      dsimp at h
      omega
    have hs2 : Summable (fun j : ℕ ↦
        embeddedTransition p (a : WithTop ℕ) ((a + 1 + j : ℕ) : WithTop ℕ)) :=
      (hasSum_embeddedTransition_nat hp_icc a).summable.comp_injective hinj
    have hle_j : ∀ j : ℕ,
        embeddedTransition p (a : WithTop ℕ) ((a + 1 + j : ℕ) : WithTop ℕ) *
          infSuccessProb p m (a + 2 + j) ≤
        embeddedTransition p (a : WithTop ℕ) ((a + 1 + j : ℕ) : WithTop ℕ) :=
      fun j ↦ mul_le_of_le_one_right
        (embeddedTransition_nonneg hp_icc (a : WithTop ℕ) ((a + 1 + j : ℕ) : WithTop ℕ))
        (ih (by omega))
    have hs1 : Summable (fun j : ℕ ↦
        embeddedTransition p (a : WithTop ℕ) ((a + 1 + j : ℕ) : WithTop ℕ) *
          infSuccessProb p m (a + 2 + j)) :=
      Summable.of_nonneg_of_le
        (fun j ↦ mul_nonneg
          (embeddedTransition_nonneg hp_icc (a : WithTop ℕ) ((a + 1 + j : ℕ) : WithTop ℕ))
          (infSuccessProb_nonneg hp hsum m (by omega)))
        hle_j hs2
    calc
      ∑' j : ℕ, embeddedTransition p (a : WithTop ℕ) ((a + 1 + j : ℕ) : WithTop ℕ) *
          infSuccessProb p m (a + 2 + j)
        ≤ ∑' j : ℕ, embeddedTransition p (a : WithTop ℕ) ((a + 1 + j : ℕ) : WithTop ℕ) :=
          hs1.tsum_le_tsum hle_j hs2
      _ ≤ ∑' b : ℕ, embeddedTransition p (a : WithTop ℕ) (b : WithTop ℕ) :=
          hs2.tsum_le_tsum_of_inj (fun j ↦ a + 1 + j) hinj
            (fun b _ ↦ embeddedTransition_nonneg hp_icc (a : WithTop ℕ) (b : WithTop ℕ))
            (fun _ ↦ le_rfl)
            (hasSum_embeddedTransition_nat hp_icc a).summable
      _ = 1 - embeddedTransition p (a : WithTop ℕ) ⊤ :=
          embeddedTransition_tsum_nat hp_icc a
      _ ≤ 1 := by linarith [embeddedTransition_nonneg hp_icc (a : WithTop ℕ) ⊤]

/-- Continuation payoff identity for $u_{m-1}(\cdot + 1; \ell - 1)$:
`continuationPayoff p (fun j ↦ infRangeSuccessProb p (m - 1) (j + 1) (l - 1)) k =
infRangeSuccessProb p m (k + 1) l` for $1 \le \ell \le m$ and $k \ge 0$. -/
theorem continuationPayoff_infRangeSuccessProb {p : ℕ → ℝ} (hp : ∀ j ≥ 1, 0 ≤ p j ∧ p j < 1)
    (hsum : Summable (fun j : ℕ ↦ p (j + 1))) {l m : ℕ} (hl : 1 ≤ l) (hlm : l ≤ m) (k : ℕ) :
    continuationPayoff p (fun j ↦ infRangeSuccessProb p (m - 1) (j + 1) (l - 1)) k =
      infRangeSuccessProb p m (k + 1) l := by
  have hp_icc : ∀ j ≥ 1, 0 ≤ p j ∧ p j ≤ 1 := fun j hj ↦ ⟨(hp j hj).1, (hp j hj).2.le⟩
  rw [continuationPayoff_def, infRangeSuccessProb_def]
  have hsum_d : ∀ d ∈ Finset.Icc l m,
      Summable (fun j : ℕ ↦
        embeddedTransition p (k : WithTop ℕ) ((k + 1 + j : ℕ) : WithTop ℕ) *
          infSuccessProb p (d - 1) (k + 2 + j)) := by
    intro d _
    have hbdd : ∀ r ≥ 1, |infSuccessProb p (d - 1) (r + 1)| ≤ 1 := fun r hr ↦ by
      rw [abs_of_nonneg (infSuccessProb_nonneg hp hsum (d - 1) (by omega))]
      exact infSuccessProb_le_one hp hsum (d - 1) (by omega)
    have hs := summable_continuationPayoff (f := fun r ↦ infSuccessProb p (d - 1) (r + 1))
      hp_icc hbdd k
    refine hs.congr fun j ↦ ?_
    congr 2
    omega
  have hrew : (fun j : ℕ ↦
      embeddedTransition p (k : WithTop ℕ) ((k + 1 + j : ℕ) : WithTop ℕ) *
        infRangeSuccessProb p (m - 1) (k + 1 + j + 1) (l - 1)) =
      fun j : ℕ ↦ ∑ d ∈ Finset.Icc l m,
        embeddedTransition p (k : WithTop ℕ) ((k + 1 + j : ℕ) : WithTop ℕ) *
          infSuccessProb p (d - 1) (k + 2 + j) := by
    ext j
    rw [infRangeSuccessProb_def, Finset.mul_sum]
    have himg : Finset.Icc (l - 1) (m - 1) = (Finset.Icc l m).image (fun d ↦ d - 1) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_image]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨x + 1, ⟨by omega, by omega⟩, by omega⟩
      · rintro ⟨d, ⟨h1, h2⟩, rfl⟩
        omega
    rw [himg, Finset.sum_image (fun d₁ hd₁ d₂ hd₂ h ↦ by
      have := (Finset.mem_Icc.mp hd₁).1; have := (Finset.mem_Icc.mp hd₂).1; omega)]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hidx : k + 1 + j + 1 = k + 2 + j := by omega
    rw [hidx]
  rw [hrew, Summable.tsum_finsetSum hsum_d]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdl := (Finset.mem_Icc.mp hd).1
  exact embeddedTransition_infSuccessProb hp hsum (by omega : 1 ≤ d) k

/-! #### Newton's inequality and threshold persistence -/

private noncomputable def finSetEsymm (r : ℕ → ℝ) (s : Finset ℕ) (d : ℕ) : ℝ :=
  ∑ S ∈ s.powersetCard d, ∏ i ∈ S, r i

private lemma finSetEsymm_zero (r : ℕ → ℝ) (s : Finset ℕ) : finSetEsymm r s 0 = 1 := by
  simp [finSetEsymm]

private lemma finSetEsymm_nonneg {r : ℕ → ℝ} {s : Finset ℕ} (hr : ∀ i ∈ s, 0 ≤ r i) (d : ℕ) :
    0 ≤ finSetEsymm r s d :=
  Finset.sum_nonneg fun _ hS ↦
    Finset.prod_nonneg fun i hi ↦ hr i ((Finset.mem_powersetCard.mp hS).1 hi)

private lemma finSetEsymm_insert {r : ℕ → ℝ} {x : ℕ} {s : Finset ℕ} (hx : x ∉ s) (d : ℕ) :
    finSetEsymm r (insert x s) (d + 1) =
      finSetEsymm r s (d + 1) + r x * finSetEsymm r s d :=
  Finset.sum_powersetCard_succ_insert_multipartite hx d r

private lemma finSetEsymm_newton {r : ℕ → ℝ} {s : Finset ℕ} (hr : ∀ i ∈ s, 0 ≤ r i) :
    ∀ {d : ℕ}, 2 ≤ d →
      finSetEsymm r s d * finSetEsymm r s (d - 2) ≤ finSetEsymm r s (d - 1) ^ 2 := by
  induction s using Finset.induction_on with
  | empty =>
    intro d hd
    have hemp : finSetEsymm r ∅ d = 0 := by
      dsimp [finSetEsymm]
      rw [Finset.powersetCard_eq_empty.mpr (by simp; omega), Finset.sum_empty]
    rw [hemp, zero_mul]
    exact sq_nonneg _
  | @insert x s hx ih =>
    intro d hd
    have hrs : ∀ i ∈ s, 0 ≤ r i := fun i hi ↦ hr i (Finset.mem_insert_of_mem hi)
    have hrx : 0 ≤ r x := hr x (Finset.mem_insert_self x s)
    obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
    simp only [Nat.add_sub_cancel]
    have hm1 : m + 2 - 1 = m + 1 := by omega
    rw [hm1, finSetEsymm_insert hx (m + 1), finSetEsymm_insert hx m]
    have hih1 : finSetEsymm r s (m + 2) * finSetEsymm r s m ≤ finSetEsymm r s (m + 1) ^ 2 :=
      ih hrs (by omega)
    rcases m with _ | m
    · simp only [finSetEsymm_zero, Nat.zero_add, Nat.reduceAdd] at hih1 ⊢
      have h1 : 0 ≤ finSetEsymm r s 1 := finSetEsymm_nonneg hrs 1
      have h2 : 0 ≤ finSetEsymm r s 2 := finSetEsymm_nonneg hrs 2
      nlinarith [mul_nonneg hrx h1, sq_nonneg (r x)]
    · rw [finSetEsymm_insert hx m]
      have hih2 : finSetEsymm r s (m + 2) * finSetEsymm r s m ≤ finSetEsymm r s (m + 1) ^ 2 :=
        ih hrs (by omega)
      have hA : 0 ≤ finSetEsymm r s (m + 3) := finSetEsymm_nonneg hrs (m + 3)
      have hB : 0 ≤ finSetEsymm r s (m + 2) := finSetEsymm_nonneg hrs (m + 2)
      have hC : 0 ≤ finSetEsymm r s (m + 1) := finSetEsymm_nonneg hrs (m + 1)
      have hD : 0 ≤ finSetEsymm r s m := finSetEsymm_nonneg hrs m
      have hmid : finSetEsymm r s (m + 3) * finSetEsymm r s m ≤
          finSetEsymm r s (m + 2) * finSetEsymm r s (m + 1) := by
        rcases eq_or_lt_of_le hB with hB0 | hBpos
        · have hA0 : finSetEsymm r s (m + 3) = 0 := by
            dsimp [finSetEsymm]
            refine Finset.sum_eq_zero fun S hS ↦ ?_
            rw [Finset.mem_powersetCard] at hS
            obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
            have hT : S.erase y ∈ s.powersetCard (m + 2) :=
              Finset.mem_powersetCard.mpr ⟨(Finset.erase_subset _ _).trans hS.1, by
                rw [Finset.card_erase_of_mem hy, hS.2]; omega⟩
            have hle_sum : ∏ i ∈ S.erase y, r i ≤ finSetEsymm r s (m + 2) :=
              Finset.single_le_sum
                (fun T hT' ↦
                  Finset.prod_nonneg fun i hi ↦ hrs i ((Finset.mem_powersetCard.mp hT').1 hi))
                hT
            have herase_nn : 0 ≤ ∏ i ∈ S.erase y, r i :=
              Finset.prod_nonneg fun i hi ↦ hrs i ((Finset.mem_powersetCard.mp hT).1 hi)
            have herase_zero : ∏ i ∈ S.erase y, r i = 0 := by linarith
            rw [← Finset.mul_prod_erase S r hy, herase_zero, mul_zero]
          rw [hA0, zero_mul]
          exact mul_nonneg hB hC
        · rcases eq_or_lt_of_le hC with hC0 | hCpos
          · have hD0 : finSetEsymm r s m = 0 := by
              by_contra hDne
              have hDpos : 0 < finSetEsymm r s m := lt_of_le_of_ne hD (Ne.symm hDne)
              have : finSetEsymm r s (m + 2) * finSetEsymm r s m > 0 := mul_pos hBpos hDpos
              nlinarith
            rw [hD0, mul_zero]
            exact mul_nonneg hB hC
          · have hBC : 0 < finSetEsymm r s (m + 2) * finSetEsymm r s (m + 1) := mul_pos hBpos hCpos
            have hsq : (finSetEsymm r s (m + 3) * finSetEsymm r s m) *
                (finSetEsymm r s (m + 2) * finSetEsymm r s (m + 1)) ≤
                (finSetEsymm r s (m + 2) * finSetEsymm r s (m + 1)) ^ 2 := by
              calc
                (finSetEsymm r s (m + 3) * finSetEsymm r s m) *
                    (finSetEsymm r s (m + 2) * finSetEsymm r s (m + 1))
                  = (finSetEsymm r s (m + 3) * finSetEsymm r s (m + 1)) *
                      (finSetEsymm r s (m + 2) * finSetEsymm r s m) := by ring
                _ ≤ finSetEsymm r s (m + 2) ^ 2 * finSetEsymm r s (m + 1) ^ 2 :=
                    mul_le_mul hih1 hih2 (mul_nonneg hB hD) (sq_nonneg _)
                _ = (finSetEsymm r s (m + 2) * finSetEsymm r s (m + 1)) ^ 2 := by ring
            nlinarith
      nlinarith [sq_nonneg (r x)]

/-- Newton's inequality $e_d(k) e_{d-2}(k) \le e_{d-1}(k)^2$ for $d \ge 2$ and $k \ge 1$. -/
theorem infOddsEsymm_newton {p : ℕ → ℝ} (hp : ∀ j ≥ 1, 0 ≤ p j ∧ p j < 1)
    (hsum : Summable (fun j : ℕ ↦ p (j + 1))) {d k : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ k) :
    infOddsEsymm p d k * infOddsEsymm p (d - 2) k ≤ infOddsEsymm p (d - 1) k ^ 2 := by
  have ht_lhs : Tendsto (fun n : ℕ ↦ finOddsEsymm p d k n * finOddsEsymm p (d - 2) k n) atTop
      (𝓝 (infOddsEsymm p d k * infOddsEsymm p (d - 2) k)) :=
    (tendsto_finOddsEsymm hp hsum d hk).mul (tendsto_finOddsEsymm hp hsum (d - 2) hk)
  have ht_rhs : Tendsto (fun n : ℕ ↦ finOddsEsymm p (d - 1) k n ^ 2) atTop
      (𝓝 (infOddsEsymm p (d - 1) k ^ 2)) :=
    (tendsto_finOddsEsymm hp hsum (d - 1) hk).pow 2
  refine le_of_tendsto_of_tendsto' ht_lhs ht_rhs fun n ↦ ?_
  exact finSetEsymm_newton
    (fun j hj ↦ oddsRatio_nonneg (hp j (by have := (Finset.mem_Icc.mp hj).1; omega)).1
      (hp j (by have := (Finset.mem_Icc.mp hj).1; omega)).2) hd

/-- Persistence of $e_m(k) \le e_{\ell - 1}(k)$ from $k$ to $k + 1$ for $1 \le \ell \le m$
and $k \ge 1$. -/
theorem infOddsEsymm_le_imp_succ {p : ℕ → ℝ} (hp : ∀ j ≥ 1, 0 ≤ p j ∧ p j < 1)
    (hsum : Summable (fun j : ℕ ↦ p (j + 1))) {l m k : ℕ} (hl : 1 ≤ l) (hlm : l ≤ m)
    (hk : 1 ≤ k) (hle : infOddsEsymm p m k ≤ infOddsEsymm p (l - 1) k) :
    infOddsEsymm p m (k + 1) ≤ infOddsEsymm p (l - 1) (k + 1) := by
  rcases Nat.eq_zero_or_pos (l - 1) with hl0 | hlpos
  · have hl1 : l = 1 := by omega
    subst hl1
    simp only [Nat.sub_self, infOddsEsymm_zero] at hle ⊢
    exact (infOddsEsymm_anti_step hp hsum m hk).trans hle
  · rcases eq_or_lt_of_le (infOddsEsymm_nonneg hp hsum (l - 1) (by omega : 1 ≤ k + 1))
      with hzero | hpos_base
    · have hzero' : infOddsEsymm p (l - 1) (k + 1) = 0 := hzero.symm
      rw [hzero']
      have hstep_zero : ∀ d : ℕ, l - 1 ≤ d → infOddsEsymm p d (k + 1) = 0 := by
        intro d hd
        induction d, hd using Nat.le_induction with
        | base => exact hzero'
        | succ r hr ih =>
          have hle_prod := infOddsEsymm_succ_le_mul_one hp hsum r (by omega : 1 ≤ k + 1)
          rw [ih, zero_mul] at hle_prod
          exact le_antisymm hle_prod (infOddsEsymm_nonneg hp hsum (r + 1) (by omega : 1 ≤ k + 1))
      exact (hstep_zero m (by omega)).le
    · have hratio_mono : ∀ d : ℕ, 1 ≤ d →
          infOddsEsymm p d (k + 1) * infOddsEsymm p (d - 1) k ≤
            infOddsEsymm p d k * infOddsEsymm p (d - 1) (k + 1) := by
        intro d hd1
        rw [infOddsEsymm_succ_split hp hsum hd1 hk]
        rcases eq_or_lt_of_le hd1 with rfl | hd2
        · simp only [Nat.sub_self, infOddsEsymm_zero, mul_one]
          have hnn := mul_nonneg (oddsRatio_nonneg (hp k hk).1 (hp k hk).2)
            (infOddsEsymm_nonneg hp hsum 0 (by omega : 1 ≤ k + 1))
          simp only [infOddsEsymm_zero, mul_one] at hnn
          linarith
        · rw [infOddsEsymm_succ_split hp hsum (by omega : 1 ≤ d - 1) hk]
          have hnew := infOddsEsymm_newton hp hsum (by omega : 2 ≤ d) (by omega : 1 ≤ k + 1)
          have hrk := oddsRatio_nonneg (hp k hk).1 (hp k hk).2
          have hidx : d - 1 - 1 = d - 2 := by omega
          rw [hidx]
          nlinarith
      have h_ind : ∀ d : ℕ, l - 1 ≤ d →
          infOddsEsymm p d (k + 1) * infOddsEsymm p (l - 1) k ≤
            infOddsEsymm p d k * infOddsEsymm p (l - 1) (k + 1) := by
        intro d hd
        induction d, hd using Nat.le_induction with
        | base => rw [mul_comm]
        | succ r hr ih =>
          have hr1 : 1 ≤ r + 1 := by omega
          have hstep := hratio_mono (r + 1) hr1
          rw [Nat.add_sub_cancel] at hstep
          have hA := infOddsEsymm_nonneg hp hsum (r + 1) (by omega : 1 ≤ k + 1)
          have hB := infOddsEsymm_nonneg hp hsum r (by omega : 1 ≤ k + 1)
          have hC := infOddsEsymm_nonneg hp hsum (l - 1) hk
          have hE := infOddsEsymm_nonneg hp hsum (r + 1) hk
          rcases eq_or_lt_of_le hB with hB0 | hBpos
          · have hle_prod := infOddsEsymm_succ_le_mul_one hp hsum r (by omega : 1 ≤ k + 1)
            rw [← hB0, zero_mul] at hle_prod
            have hA0 : infOddsEsymm p (r + 1) (k + 1) = 0 := le_antisymm hle_prod hA
            rw [hA0, zero_mul]
            exact mul_nonneg hE hpos_base.le
          · have hDk_pos : 0 < infOddsEsymm p r k :=
              lt_of_lt_of_le hBpos (infOddsEsymm_anti_step hp hsum r hk)
            have hmul : (infOddsEsymm p (r + 1) (k + 1) * infOddsEsymm p (l - 1) k) *
                infOddsEsymm p r k ≤
                (infOddsEsymm p (r + 1) k * infOddsEsymm p (l - 1) (k + 1)) *
                  infOddsEsymm p r k := by
              calc
                (infOddsEsymm p (r + 1) (k + 1) * infOddsEsymm p (l - 1) k) *
                    infOddsEsymm p r k
                  = (infOddsEsymm p (r + 1) (k + 1) * infOddsEsymm p r k) *
                      infOddsEsymm p (l - 1) k := by ring
                _ ≤ (infOddsEsymm p (r + 1) k * infOddsEsymm p r (k + 1)) *
                      infOddsEsymm p (l - 1) k :=
                    mul_le_mul_of_nonneg_right hstep hC
                _ = infOddsEsymm p (r + 1) k *
                      (infOddsEsymm p r (k + 1) * infOddsEsymm p (l - 1) k) := by ring
                _ ≤ infOddsEsymm p (r + 1) k *
                      (infOddsEsymm p r k * infOddsEsymm p (l - 1) (k + 1)) :=
                    mul_le_mul_of_nonneg_left ih hE
                _ = (infOddsEsymm p (r + 1) k * infOddsEsymm p (l - 1) (k + 1)) *
                      infOddsEsymm p r k := by ring
            exact le_of_mul_le_mul_right hmul hDk_pos
      have hm_ineq := h_ind m (by omega)
      have hbase_ge : 0 < infOddsEsymm p (l - 1) k :=
        lt_of_lt_of_le hpos_base (infOddsEsymm_anti_step hp hsum (l - 1) hk)
      nlinarith [infOddsEsymm_nonneg hp hsum m (by omega : 1 ≤ k + 1)]

/-- Nonemptiness of the threshold set $\{j \ge 1 : e_m(j) \le e_{\ell - 1}(j)\}$ for
$1 \le \ell \le m$. -/
theorem exists_infOddsEsymm_le {p : ℕ → ℝ} (hp : ∀ j ≥ 1, 0 ≤ p j ∧ p j < 1)
    (hsum : Summable (fun j : ℕ ↦ p (j + 1))) {l m : ℕ} (hl : 1 ≤ l) (hlm : l ≤ m) :
    ∃ j ≥ 1, infOddsEsymm p m j ≤ infOddsEsymm p (l - 1) j := by
  have hev : ∀ᶠ j : ℕ in atTop, infOddsEsymm p 1 j < 1 :=
    (tendsto_order.mp (tendsto_infOddsEsymm_succ hp hsum le_rfl)).2 1 zero_lt_one
  rw [Filter.eventually_atTop] at hev
  obtain ⟨J, hJ⟩ := hev
  let j := max 1 J
  have hj1 : 1 ≤ j := le_max_left 1 J
  have he1 : infOddsEsymm p 1 j ≤ 1 := (hJ j (le_max_right 1 J)).le
  refine ⟨j, hj1, ?_⟩
  have hchain : ∀ d : ℕ, l - 1 ≤ d → infOddsEsymm p d j ≤ infOddsEsymm p (l - 1) j := by
    intro d hd
    induction d, hd using Nat.le_induction with
    | base => exact le_rfl
    | succ r hr ih =>
      exact (infOddsEsymm_succ_le_mul_one hp hsum r hj1).trans
        ((mul_le_of_le_one_right (infOddsEsymm_nonneg hp hsum r hj1) he1).trans ih)
  exact hchain m (by omega)

end RecurrencesAndChain

end

end Papers.arxiv_2411_07103
