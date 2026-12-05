module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifeng Huang, "Cokernels of random matrix
   products and flag Cohen--Lenstra heuristic", arXiv:2403.09909,
   https://arxiv.org/abs/2403.09909v1, DOI: https://doi.org/10.1515/forum-2024-0129. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.NilpotentCount
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Sum
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Papers.arxiv_2403_09909.Defs
public import Papers.arxiv_2403_09909.MainTheorems
public import Papers.arxiv_2403_09909.QuotientCount

import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Flag Cohen--Lenstra Probability Measures and Generating Series

Formalization of Definition 1.3, Corollary 1.4
(`\label{cor:normalize}`, Section 5 `\label{sec:measure}`), and Equation (1.8) of Yifeng Huang,
*Cokernels of random matrix products and flag
Cohen--Lenstra heuristic* (`arXiv:2403.09909`):

- **Deformed flag Cohen--Lenstra weights and measures**: for parameters $t_1, \dots, t_k \in [0,
  p)$, we define the finite-$n$
  and limiting weights `flagWeightFinite` ($P_{n, (t_1, \dots, t_k)}$) and `flagWeightInf`
  ($P_{\infty, (t_1, \dots, t_k)}$), their discrete measures `flagMeasureFinite` and
  `flagMeasureInf` on $\mathbf{Fl}_k(\mathbb{Z}_p)$, nonnegativity, singleton formulas, $n \to
  \infty$ convergence, and specialization to Theorems 1.1 and 1.2 at $t_j = 1$ and
  $t_j = p^{-u_j}$.
- **Coefficientwise generating identity and finite-$n$ normalization**:
  using `hasSum_prob_cokerFlag_nonsquare_one` across all $u \in \mathbb{N}^k$ together with
  elementary multivariate power-series uniqueness on $\{p^{-u} : u \in \mathbb{N}\}$, we prove
  `flagWeightFinite_sum_stepExp_eq` and deduce `hasSum_flagWeightFinite_one` and
  `isProbabilityMeasure_flagMeasureFinite`.
- **Limiting normalization and $p$-adic flag Cohen--Lenstra identity**:
  passing $n \to \infty$ at each fixed step-exponent tuple $e : \mathrm{Fin}\,k \to \mathbb{N}$
  yields `flagWeightInf_sum_stepExp_eq`, Corollary 1.4 for $P_{\infty, t}$
  (`hasSum_flagWeightInf_one`, `isProbabilityMeasure_flagMeasureInf`), and the formal multivariate
  series and product identities `flagCohenLenstraSeriesPadic_eq_tsum` and
  `flagCohenLenstraSeriesPadic_eq_tprod` in $\mathbb{C}[\![t_1, \dots, t_k]\!]$.

## Main declarations

- `flagWeightFinite`, `flagWeightInf`, `flagMeasureFinite`, `flagMeasureInf`.
- `flagWeightFinite_of_isFinite_le`, `flagWeightFinite_eq_zero_of_not`,
  `flagWeightInf_of_isFinite`, `flagWeightInf_eq_zero_of_not`,
  `flagWeightFinite_nonneg`, `flagWeightInf_nonneg`, `tendsto_flagWeightFinite`.
- `flagMeasureFinite_singleton`, `flagMeasureFinite_real_singleton`,
  `flagMeasureInf_singleton`, `flagMeasureInf_real_singleton`.
- `flagWeightFinite_one_eq_prob_sq`, `flagWeightFinite_inv_pow_eq_prob_nonsquare`,
  `flagWeightInf_inv_pow_eq_limit_nonsquare`, `tendsto_prob_cokerFlag_nonsquare_flagWeightInf`.
- `finite_flagClass_rank_le_stepExp_eq`, `flagWeightFinite_sum_stepExp_eq`,
  `hasSum_flagWeightFinite_one`, `isProbabilityMeasure_flagMeasureFinite`.
- `flagWeightInf_sum_stepExp_eq`, `flagWeightInf_sum_stepExp_eq_tprod`,
  `hasSum_flagWeightInf_one`, `isProbabilityMeasure_flagMeasureInf`.
- `flagCohenLenstraSeriesPadic`, `flagCohenLenstraSeriesPadic_coeff_eq_sum`,
  `flagCohenLenstraSeriesPadic_eq_tsum`, `flagCohenLenstraSeriesPadic_eq_tprod`.

## Source correspondence

- `flag-cohen-lenstra-arxiv.tex` (`arXiv:2403.09909`):
  - Section 1.4 Definition 1.3:
    `flagWeightFinite`, `flagWeightInf`, `flagMeasureFinite`, `flagMeasureInf`,
    `flagWeightFinite_one_eq_prob_sq`, `flagWeightFinite_inv_pow_eq_prob_nonsquare`,
    `flagWeightInf_inv_pow_eq_limit_nonsquare`.
  - Section 1.4 & Section 5 Corollary 1.4:
    `flagWeightFinite_sum_stepExp_eq`, `hasSum_flagWeightFinite_one`,
    `isProbabilityMeasure_flagMeasureFinite`, `flagWeightInf_sum_stepExp_eq`,
    `hasSum_flagWeightInf_one`, `isProbabilityMeasure_flagMeasureInf`.
  - Section 1.4 Equation (1.8):
    `flagCohenLenstraSeriesPadic`, `flagCohenLenstraSeriesPadic_eq_tsum`,
    `flagCohenLenstraSeriesPadic_eq_tprod`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_09909

open MeasureTheory
open scoped ENNReal Matrix MvPowerSeries.WithPiTopology PadicInt PowerSeries.WithPiTopology Topology

/-! ### 1. Definition 1.3 -/

section ProductHelpers

private lemma prime_inv_lt_one {p : ℕ} [hp : Fact p.Prime] : (p : ℝ)⁻¹ < 1 :=
  inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)

private lemma one_sub_prime_inv_pow_mul_pos {p : ℕ} [hp : Fact p.Prime] {t : ℝ}
    (ht0 : 0 ≤ t) (htp : t < p) {i : ℕ} (hi : 1 ≤ i) :
    0 < 1 - (p : ℝ)⁻¹ ^ i * t := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hpow : (p : ℝ)⁻¹ ^ i ≤ (p : ℝ)⁻¹ := by
    calc (p : ℝ)⁻¹ ^ i ≤ (p : ℝ)⁻¹ ^ 1 :=
          pow_le_pow_of_le_one (by positivity) prime_inv_lt_one.le hi
      _ = (p : ℝ)⁻¹ := pow_one _
  have hlt : (p : ℝ)⁻¹ ^ i * t < 1 := by
    calc (p : ℝ)⁻¹ ^ i * t ≤ (p : ℝ)⁻¹ * t := mul_le_mul_of_nonneg_right hpow ht0
      _ < (p : ℝ)⁻¹ * p := mul_lt_mul_of_pos_left htp (inv_pos.mpr hp_pos)
      _ = 1 := inv_mul_cancel₀ hp_pos.ne'
  linarith

private lemma one_sub_prime_inv_pow_mul_le_one {p : ℕ} {t : ℝ}
    (ht0 : 0 ≤ t) (i : ℕ) :
    1 - (p : ℝ)⁻¹ ^ i * t ≤ 1 := by
  have hnn : 0 ≤ (p : ℝ)⁻¹ ^ i * t := mul_nonneg (by positivity) ht0
  linarith

private lemma summable_norm_prime_inv_pow_mul {p : ℕ} [Fact p.Prime] (t : ℝ) :
    Summable fun i : ℕ ↦ ‖(p : ℝ)⁻¹ ^ (i + 1) * t‖ := by
  refine ((summable_geometric_of_lt_one (by positivity) (prime_inv_lt_one (p := p))).mul_left
    ((p : ℝ)⁻¹ * |t|)).congr fun i ↦ ?_
  rw [norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, pow_succ']
  ring

private lemma multipliable_one_sub_prime_inv_pow_mul {p : ℕ} [Fact p.Prime] (t : ℝ) :
    Multipliable fun i : ℕ ↦ 1 - (p : ℝ)⁻¹ ^ (i + 1) * t :=
  multipliable_one_sub_of_summable (summable_norm_prime_inv_pow_mul (p := p) t)

private lemma tprod_one_sub_prime_inv_pow_mul_pos {p : ℕ} [Fact p.Prime] {t : ℝ}
    (ht0 : 0 ≤ t) (htp : t < p) :
    0 < ∏' i : ℕ, (1 - (p : ℝ)⁻¹ ^ (i + 1) * t) := by
  have hnn : 0 ≤ ∏' i : ℕ, (1 - (p : ℝ)⁻¹ ^ (i + 1) * t) :=
    tprod_nonneg fun i ↦
      (one_sub_prime_inv_pow_mul_pos ht0 htp (Nat.succ_le_succ (Nat.zero_le i))).le
  have hne : ∏' i : ℕ, (1 - (p : ℝ)⁻¹ ^ (i + 1) * t) ≠ 0 := by
    have hsum : Summable fun i : ℕ ↦ ‖-((p : ℝ)⁻¹ ^ (i + 1) * t)‖ := by
      simpa only [norm_neg] using summable_norm_prime_inv_pow_mul (p := p) t
    have hne' := tprod_one_add_ne_zero_of_summable
      (fun i ↦ by
        rw [← sub_eq_add_neg]
        exact (one_sub_prime_inv_pow_mul_pos ht0 htp (Nat.succ_le_succ (Nat.zero_le i))).ne')
      hsum
    simpa only [← sub_eq_add_neg] using hne'
  exact lt_of_le_of_ne hnn hne.symm

private lemma prod_Icc_one_eq_prod_range_succ {α : Type*} [CommMonoid α] (n : ℕ) (f : ℕ → α) :
    ∏ i ∈ Finset.Icc 1 n, f i = ∏ i ∈ Finset.range n, f (i + 1) :=
  (Finset.prod_bij (fun i _ ↦ i + 1)
    (fun i hi ↦ by simp only [Finset.mem_range, Finset.mem_Icc] at hi ⊢; omega)
    (fun _ _ _ _ h ↦ by omega)
    (fun j hj ↦ by
      simp only [Finset.mem_Icc] at hj
      exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩)
    (fun _ _ ↦ rfl)).symm

private lemma tendsto_prod_Icc_one_sub_prime_inv_pow_mul {p : ℕ} [Fact p.Prime] (t : ℝ) :
    Filter.Tendsto
      (fun n : ℕ ↦ ∏ i ∈ Finset.Icc 1 n, (1 - (p : ℝ)⁻¹ ^ i * t))
      Filter.atTop (nhds (∏' i : ℕ, (1 - (p : ℝ)⁻¹ ^ (i + 1) * t))) := by
  refine (multipliable_one_sub_prime_inv_pow_mul (p := p) t).hasProd.tendsto_prod_nat.congr
    fun n ↦ (prod_Icc_one_eq_prod_range_succ n _).symm

private lemma tendsto_prod_tail_one_flag {p : ℕ} [Fact p.Prime] (r : ℕ) :
    Filter.Tendsto
      (fun n : ℕ ↦ ∏ i ∈ Finset.Icc (n - r + 1) n, (1 - (p : ℝ)⁻¹ ^ i))
      Filter.atTop (nhds 1) := by
  have hterm : ∀ m : Fin r, Filter.Tendsto (fun n : ℕ ↦ 1 - (p : ℝ)⁻¹ ^ (n - (m : ℕ)))
      Filter.atTop (nhds 1) := fun m ↦ by
    have hpow : Filter.Tendsto (fun n : ℕ ↦ (p : ℝ)⁻¹ ^ (n - (m : ℕ))) Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (prime_inv_lt_one (p := p))).comp
        (Filter.tendsto_sub_atTop_nat (m : ℕ))
    simpa using tendsto_const_nhds.sub hpow
  have hprod : Filter.Tendsto
      (fun n : ℕ ↦ ∏ m : Fin r, (1 - (p : ℝ)⁻¹ ^ (n - (m : ℕ)))) Filter.atTop (nhds 1) := by
    simpa using tendsto_finsetProd Finset.univ fun m _ ↦ hterm m
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop r] with n hn
  refine Finset.prod_bij (fun (m : Fin r) _ ↦ n - (m : ℕ))
    (fun m _ ↦ Finset.mem_Icc.mpr (by have := m.isLt; omega))
    (fun m₁ _ m₂ _ h ↦ Fin.ext (by have := m₁.isLt; have := m₂.isLt; omega))
    (fun i hi ↦ by
      simp only [Finset.mem_Icc] at hi
      exact ⟨⟨n - i, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩)
    (fun _ _ ↦ rfl)

end ProductHelpers

/-- **Definition 1.3**: point mass
$P_{n, (t_1, \dots, t_k)}(\mathbf{G})$ on $\mathbf{Fl}_k(\mathbb{Z}_p)$. -/
noncomputable def flagWeightFinite (p : ℕ) [Fact p.Prime] (n k : ℕ) (t : Fin k → ℝ)
    (x : FlagClass ℤ_[p] k) : ℝ :=
  @ite _ (x.IsFinite ∧ x.rank p ≤ n) (Classical.propDecidable _)
    (((∏ j : Fin k, t j ^ x.stepExp p j) / (x.autCard : ℝ)) *
      (∏ i ∈ Finset.Icc (n - x.rank p + 1) n, (1 - (p : ℝ)⁻¹ ^ i)) *
      (∏ j : Fin k, ∏ i ∈ Finset.Icc 1 n, (1 - (p : ℝ)⁻¹ ^ i * t j)))
    0

/-- **Definition 1.3**: limiting point mass
$P_{\infty, (t_1, \dots, t_k)}(\mathbf{G})$ on $\mathbf{Fl}_k(\mathbb{Z}_p)$. -/
noncomputable def flagWeightInf (p : ℕ) [Fact p.Prime] (k : ℕ) (t : Fin k → ℝ)
    (x : FlagClass ℤ_[p] k) : ℝ :=
  @ite _ x.IsFinite (Classical.propDecidable _)
    (((∏ j : Fin k, t j ^ x.stepExp p j) / (x.autCard : ℝ)) *
      (∏ j : Fin k, ∏' i : ℕ, (1 - (p : ℝ)⁻¹ ^ (i + 1) * t j)))
    0

/-- **Definition 1.3**: the discrete measure
$P_{n, (t_1, \dots, t_k)}$ on $\mathbf{Fl}_k(\mathbb{Z}_p)$. -/
noncomputable def flagMeasureFinite (p : ℕ) [Fact p.Prime] (n k : ℕ) (t : Fin k → ℝ) :
    Measure (FlagClass ℤ_[p] k) :=
  Measure.sum fun x ↦ ENNReal.ofReal (flagWeightFinite p n k t x) • Measure.dirac x

/-- **Definition 1.3**: the limiting discrete measure
$P_{\infty, (t_1, \dots, t_k)}$ on $\mathbf{Fl}_k(\mathbb{Z}_p)$. -/
noncomputable def flagMeasureInf (p : ℕ) [Fact p.Prime] (k : ℕ) (t : Fin k → ℝ) :
    Measure (FlagClass ℤ_[p] k) :=
  Measure.sum fun x ↦ ENNReal.ofReal (flagWeightInf p k t x) • Measure.dirac x

theorem flagWeightFinite_of_isFinite_le {p : ℕ} [Fact p.Prime] {n k : ℕ} {t : Fin k → ℝ}
    {x : FlagClass ℤ_[p] k} (hfin : x.IsFinite) (hrk : x.rank p ≤ n) :
    flagWeightFinite p n k t x =
      ((∏ j : Fin k, t j ^ x.stepExp p j) / (x.autCard : ℝ)) *
        (∏ i ∈ Finset.Icc (n - x.rank p + 1) n, (1 - (p : ℝ)⁻¹ ^ i)) *
        (∏ j : Fin k, ∏ i ∈ Finset.Icc 1 n, (1 - (p : ℝ)⁻¹ ^ i * t j)) := by
  simp [flagWeightFinite, hfin, hrk]

theorem flagWeightFinite_eq_zero_of_not {p : ℕ} [Fact p.Prime] {n k : ℕ} {t : Fin k → ℝ}
    {x : FlagClass ℤ_[p] k} (h : ¬ (x.IsFinite ∧ x.rank p ≤ n)) :
    flagWeightFinite p n k t x = 0 := by
  simp [flagWeightFinite, h]

theorem flagWeightInf_of_isFinite {p : ℕ} [Fact p.Prime] {k : ℕ} {t : Fin k → ℝ}
    {x : FlagClass ℤ_[p] k} (hfin : x.IsFinite) :
    flagWeightInf p k t x =
      ((∏ j : Fin k, t j ^ x.stepExp p j) / (x.autCard : ℝ)) *
        (∏ j : Fin k, ∏' i : ℕ, (1 - (p : ℝ)⁻¹ ^ (i + 1) * t j)) := by
  simp [flagWeightInf, hfin]

theorem flagWeightInf_eq_zero_of_not {p : ℕ} [Fact p.Prime] {k : ℕ} {t : Fin k → ℝ}
    {x : FlagClass ℤ_[p] k} (h : ¬ x.IsFinite) :
    flagWeightInf p k t x = 0 := by
  simp [flagWeightInf, h]

/-- Nonnegativity of $P_{n, (t_1, \dots, t_k)}(\mathbf{G})$ for $t_1, \dots, t_k \in [0, p)$. -/
theorem flagWeightFinite_nonneg {p : ℕ} [hp : Fact p.Prime] (n k : ℕ) {t : Fin k → ℝ}
    (ht0 : ∀ j, 0 ≤ t j) (htp : ∀ j, t j < p) (x : FlagClass ℤ_[p] k) :
    0 ≤ flagWeightFinite p n k t x := by
  unfold flagWeightFinite
  split_ifs with h
  · refine mul_nonneg (mul_nonneg (div_nonneg (Finset.prod_nonneg fun j _ ↦ pow_nonneg (ht0 j) _)
      (Nat.cast_nonneg _)) (Finset.prod_nonneg fun i hi ↦ ?_))
      (Finset.prod_nonneg fun j _ ↦ Finset.prod_nonneg fun i hi ↦ ?_)
    · have hi1 : 1 ≤ i := by
        simp only [Finset.mem_Icc] at hi; omega
      have h1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
      simpa only [mul_one] using (one_sub_prime_inv_pow_mul_pos (p := p) zero_le_one h1 hi1).le
    · exact (one_sub_prime_inv_pow_mul_pos (ht0 j) (htp j) (Finset.mem_Icc.mp hi).1).le
  · exact le_rfl

/-- Nonnegativity of $P_{\infty, (t_1, \dots, t_k)}(\mathbf{G})$ for
$t_1, \dots, t_k \in [0, p)$. -/
theorem flagWeightInf_nonneg {p : ℕ} [Fact p.Prime] (k : ℕ) {t : Fin k → ℝ}
    (ht0 : ∀ j, 0 ≤ t j) (htp : ∀ j, t j < p) (x : FlagClass ℤ_[p] k) :
    0 ≤ flagWeightInf p k t x := by
  unfold flagWeightInf
  split_ifs
  · exact mul_nonneg (div_nonneg (Finset.prod_nonneg fun j _ ↦ pow_nonneg (ht0 j) _)
      (Nat.cast_nonneg _))
      (Finset.prod_nonneg fun j _ ↦ (tprod_one_sub_prime_inv_pow_mul_pos (ht0 j) (htp j)).le)
  · exact le_rfl

/-- Pointwise convergence $P_{n, t}(\mathbf{G}) \to P_{\infty, t}(\mathbf{G})$ as $n \to \infty$.
-/
theorem tendsto_flagWeightFinite {p : ℕ} [Fact p.Prime] (k : ℕ) (t : Fin k → ℝ)
    (x : FlagClass ℤ_[p] k) :
    Filter.Tendsto (fun n : ℕ ↦ flagWeightFinite p n k t x)
      Filter.atTop (nhds (flagWeightInf p k t x)) := by
  by_cases hfin : x.IsFinite
  · rw [flagWeightInf_of_isFinite hfin]
    have hprod : Filter.Tendsto
        (fun n : ℕ ↦ ∏ j : Fin k, ∏ i ∈ Finset.Icc 1 n, (1 - (p : ℝ)⁻¹ ^ i * t j))
        Filter.atTop (nhds (∏ j : Fin k, ∏' i : ℕ, (1 - (p : ℝ)⁻¹ ^ (i + 1) * t j))) :=
      tendsto_finsetProd Finset.univ fun j _ ↦ tendsto_prod_Icc_one_sub_prime_inv_pow_mul (t j)
    have htend : Filter.Tendsto
        (fun n : ℕ ↦ ((∏ j : Fin k, t j ^ x.stepExp p j) / (x.autCard : ℝ)) *
          (∏ i ∈ Finset.Icc (n - x.rank p + 1) n, (1 - (p : ℝ)⁻¹ ^ i)) *
          (∏ j : Fin k, ∏ i ∈ Finset.Icc 1 n, (1 - (p : ℝ)⁻¹ ^ i * t j)))
        Filter.atTop
        (nhds (((∏ j : Fin k, t j ^ x.stepExp p j) / (x.autCard : ℝ)) *
          (∏ j : Fin k, ∏' i : ℕ, (1 - (p : ℝ)⁻¹ ^ (i + 1) * t j)))) := by
      simpa only [mul_one] using
        (tendsto_const_nhds.mul (tendsto_prod_tail_one_flag (p := p) (x.rank p))).mul hprod
    refine htend.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (x.rank p)] with n hn
    exact (flagWeightFinite_of_isFinite_le hfin hn).symm
  · rw [flagWeightInf_eq_zero_of_not hfin]
    have hzero : ∀ n : ℕ, flagWeightFinite p n k t x = 0 :=
      fun n ↦ flagWeightFinite_eq_zero_of_not fun h ↦ hfin h.1
    simp_rw [hzero]
    exact tendsto_const_nhds

private lemma measure_sum_dirac_ofReal_singleton {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (w : α → ℝ) (x : α) :
    Measure.sum (fun y ↦ ENNReal.ofReal (w y) • Measure.dirac y) {x} = ENNReal.ofReal (w x) := by
  rw [Measure.sum_apply _ (measurableSet_singleton x)]
  rw [tsum_eq_single x]
  · simp [Measure.dirac_apply' x (measurableSet_singleton x)]
  · intro y hy
    have hnot : y ∉ ({x} : Set α) := by simpa using hy
    simp [Measure.dirac_apply' y (measurableSet_singleton x), Set.indicator_of_notMem hnot]

/-- Evaluation of `flagMeasureFinite` on a singleton `{x}`. -/
@[simp] theorem flagMeasureFinite_singleton {p : ℕ} [Fact p.Prime] (n k : ℕ) (t : Fin k → ℝ)
    (x : FlagClass ℤ_[p] k) :
    flagMeasureFinite p n k t {x} = ENNReal.ofReal (flagWeightFinite p n k t x) :=
  measure_sum_dirac_ofReal_singleton (flagWeightFinite p n k t) x

/-- Real-valued evaluation of `flagMeasureFinite` on a singleton `{x}`. -/
theorem flagMeasureFinite_real_singleton {p : ℕ} [Fact p.Prime] (n k : ℕ) {t : Fin k → ℝ}
    (ht0 : ∀ j, 0 ≤ t j) (htp : ∀ j, t j < p) (x : FlagClass ℤ_[p] k) :
    (flagMeasureFinite p n k t).real {x} = flagWeightFinite p n k t x := by
  rw [measureReal_def, flagMeasureFinite_singleton,
    ENNReal.toReal_ofReal (flagWeightFinite_nonneg n k ht0 htp x)]

/-- Evaluation of `flagMeasureInf` on a singleton `{x}`. -/
@[simp] theorem flagMeasureInf_singleton {p : ℕ} [Fact p.Prime] (k : ℕ) (t : Fin k → ℝ)
    (x : FlagClass ℤ_[p] k) :
    flagMeasureInf p k t {x} = ENNReal.ofReal (flagWeightInf p k t x) :=
  measure_sum_dirac_ofReal_singleton (flagWeightInf p k t) x

/-- Real-valued evaluation of `flagMeasureInf` on a singleton `{x}`. -/
theorem flagMeasureInf_real_singleton {p : ℕ} [Fact p.Prime] (k : ℕ) {t : Fin k → ℝ}
    (ht0 : ∀ j, 0 ≤ t j) (htp : ∀ j, t j < p) (x : FlagClass ℤ_[p] k) :
    (flagMeasureInf p k t).real {x} = flagWeightInf p k t x := by
  rw [measureReal_def, flagMeasureInf_singleton,
    ENNReal.toReal_ofReal (flagWeightInf_nonneg k ht0 htp x)]

/-- **Specialization to Theorem 1.1** (Section 1.4): setting $t_1 = \dots = t_k = 1$ in
$P_{n, t}$ recovers the square random matrix product distribution `\label{eq:prob-haar}`. -/
theorem flagWeightFinite_one_eq_prob_sq (p : ℕ) [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] (n k : ℕ) (x : FlagClass ℤ_[p] k) :
    flagWeightFinite p n k (fun _ ↦ 1) x =
      (Measure.addHaarProb (Fin k → Matrix (Fin n) (Fin n) ℤ_[p])).real
        {M | toFlagClass (cokerFlag (d := fun _ ↦ n) M) = x} := by
  by_cases h : x.IsFinite ∧ x.rank p ≤ n
  · rw [flagWeightFinite_of_isFinite_le h.1 h.2, prob_cokerFlag_sq_eq p n k h.1 h.2]
    simp only [one_pow, Finset.prod_const_one, one_div, mul_one, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  · rw [flagWeightFinite_eq_zero_of_not h]
    have hor : ¬ x.IsFinite ∨ n < x.rank p := by
      rcases not_and_or.mp h with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (lt_of_not_ge h2)
    exact (prob_cokerFlag_sq_eq_zero_of_infinite_or_lt_rank p n k hor).symm

private lemma prod_prime_inv_pow_stepExp_eq {p : ℕ} [Fact p.Prime] {k : ℕ}
    {x : FlagClass ℤ_[p] k} (hfin : x.IsFinite) (u : Fin k → ℕ) :
    (∏ j : Fin k, ((p : ℝ)⁻¹ ^ u j) ^ x.stepExp p j) =
      ∏ j : Fin k, ((x.objCard j.succ : ℝ) / (x.objCard j.castSucc : ℝ))⁻¹ ^ u j := by
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [FlagClass.objCard_step_ratio hfin j, ← inv_pow, pow_right_comm]

/-- **Specialization to Theorem 1.2** (Section 1.4): setting $t_j = p^{-u_j}$ in $P_{n, t}$
recovers the non-square random matrix product distribution `\label{eq:prob-nonsquare}`. -/
theorem flagWeightFinite_inv_pow_eq_prob_nonsquare (p : ℕ) [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] (n k : ℕ) (u : Fin k → ℕ)
    (x : FlagClass ℤ_[p] k) :
    flagWeightFinite p n k (fun j ↦ (p : ℝ)⁻¹ ^ u j) x =
      (Measure.addHaarProb (MatrixChain ℤ_[p] (fun i ↦ n + uExt u i))).real
        {M | toFlagClass (cokerFlag M) = x} := by
  rw [prob_cokerFlag_nonsquare_eq p n k u x]
  by_cases h : x.IsFinite ∧ x.rank p ≤ n
  · rw [flagWeightFinite_of_isFinite_le h.1 h.2, ite_eq_left h,
      prod_prime_inv_pow_stepExp_eq h.1 u]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← pow_add]
  · rw [flagWeightFinite_eq_zero_of_not h, ite_eq_right h]

/-- **Specialization to Theorem 1.2 (limiting form)**: setting $t_j = p^{-u_j}$ in
$P_{\infty, t}$ recovers the $n \to \infty$ limit `\label{eq:prob-nonsquare-limit}`. -/
theorem flagWeightInf_inv_pow_eq_limit_nonsquare (p : ℕ) [Fact p.Prime] (k : ℕ)
    (u : Fin k → ℕ) (x : FlagClass ℤ_[p] k) :
    flagWeightInf p k (fun j ↦ (p : ℝ)⁻¹ ^ u j) x =
      @ite _ x.IsFinite (Classical.propDecidable _)
        (((∏ j : Fin k, ((x.objCard j.succ : ℝ) / (x.objCard j.castSucc : ℝ))⁻¹ ^ u j) /
            (x.autCard : ℝ)) *
          (∏ j : Fin k, ∏' i : ℕ, (1 - (p : ℝ)⁻¹ ^ (i + 1 + u j))))
        0 := by
  by_cases hfin : x.IsFinite
  · rw [flagWeightInf_of_isFinite hfin, ite_eq_left hfin, prod_prime_inv_pow_stepExp_eq hfin u]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ tprod_congr fun i ↦ ?_
    rw [← pow_add]
  · rw [flagWeightInf_eq_zero_of_not hfin, ite_eq_right hfin]

/-- Limiting distribution in Theorem 1.2 identified directly with `flagWeightInf`. -/
theorem tendsto_prob_cokerFlag_nonsquare_flagWeightInf (p : ℕ) [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] (k : ℕ) (u : Fin k → ℕ)
    (x : FlagClass ℤ_[p] k) :
    Filter.Tendsto
      (fun n : ℕ ↦ (Measure.addHaarProb (MatrixChain ℤ_[p] (fun i ↦ n + uExt u i))).real
        {M | toFlagClass (cokerFlag M) = x})
      Filter.atTop (nhds (flagWeightInf p k (fun j ↦ (p : ℝ)⁻¹ ^ u j) x)) := by
  rw [flagWeightInf_inv_pow_eq_limit_nonsquare]
  exact tendsto_prob_cokerFlag_nonsquare p k u x

/-! ### 2. Multivariate Power-Series Uniqueness and Corollary 1.4 for $P_{n, t}$ -/

section PowerSeriesUniqueness

private lemma eq_of_tsum_pow_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {a b : ℕ → ℝ}
    (ha : ∀ u : ℕ, Summable fun m : ℕ ↦ a m * (q ^ u) ^ m)
    (hb : ∀ u : ℕ, Summable fun m : ℕ ↦ b m * (q ^ u) ^ m)
    (heq : ∀ u : ℕ, (∑' m : ℕ, a m * (q ^ u) ^ m) = ∑' m : ℕ, b m * (q ^ u) ^ m) :
    a = b := by
  let c : ℕ → ℝ := fun m ↦ a m - b m
  have hc : ∀ u : ℕ, Summable fun m : ℕ ↦ c m * (q ^ u) ^ m := fun u ↦ by
    simpa only [c, sub_mul] using (ha u).sub (hb u)
  have hcsum : ∀ u : ℕ, ∑' m : ℕ, c m * (q ^ u) ^ m = 0 := fun u ↦ by
    have hsub := (ha u).tsum_sub (hb u)
    simpa only [c, sub_mul, heq u, sub_self] using hsub
  have hc0 : Summable c := by simpa only [pow_zero, one_pow, mul_one] using hc 0
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hc0.tendsto_atTop_zero 1 zero_lt_one
  let M : ℝ := 1 + ∑ m ∈ Finset.range N, |c m|
  have hM0 : 0 ≤ M := add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hM : ∀ m : ℕ, |c m| ≤ M := fun m ↦ by
    by_cases hm : m < N
    · have hle : |c m| ≤ ∑ i ∈ Finset.range N, |c i| :=
        Finset.single_le_sum (f := fun i ↦ |c i|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr hm)
      linarith
    · have hlt : |c m| < 1 := by
        simpa only [Real.dist_eq, sub_zero] using hN m (not_lt.mp hm)
      have hsum_nn : 0 ≤ ∑ i ∈ Finset.range N, |c i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      linarith
  have hzero : ∀ n : ℕ, c n = 0 := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      have hle : ∀ u : ℕ, 1 ≤ u → |c n| ≤ (M * q ^ u) * (1 - q ^ u)⁻¹ := fun u hu ↦ by
        have hqu0 : 0 < q ^ u := pow_pos hq0 u
        have hqu1 : q ^ u < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
        have hsplit := (hc u).sum_add_tsum_nat_add n
        rw [hcsum u, Finset.sum_eq_zero (fun m hm ↦ by
          rw [ih m (Finset.mem_range.mp hm), zero_mul]), zero_add] at hsplit
        have hfac : ∀ m : ℕ, c (m + n) * (q ^ u) ^ (m + n) =
            (q ^ u) ^ n * (c (m + n) * (q ^ u) ^ m) := fun m ↦ by rw [pow_add]; ring
        simp_rw [hfac] at hsplit
        rw [tsum_mul_left] at hsplit
        have hshift_zero : ∑' m : ℕ, c (m + n) * (q ^ u) ^ m = 0 :=
          (mul_eq_zero.mp hsplit).resolve_left (pow_pos hqu0 n).ne'
        have hshift_sum : Summable fun m : ℕ ↦ c (m + n) * (q ^ u) ^ m := by
          have h1 : Summable fun m : ℕ ↦ (q ^ u) ^ n * (c (m + n) * (q ^ u) ^ m) := by
            have hcomp : Summable fun m : ℕ ↦ c (m + n) * (q ^ u) ^ (m + n) :=
              (hc u).comp_injective (add_left_injective n)
            exact hcomp.congr fun m ↦ hfac m
          simpa only [inv_mul_cancel_left₀ (pow_pos hqu0 n).ne'] using h1.mul_left ((q ^ u) ^ n)⁻¹
        have h0 := hshift_sum.tsum_eq_zero_add
        rw [hshift_zero, zero_add, pow_zero, mul_one] at h0
        have hcn : c n = -(∑' m : ℕ, c (m + 1 + n) * (q ^ u) ^ (m + 1)) := by linarith
        have hgeo : Summable fun m : ℕ ↦ (M * q ^ u) * (q ^ u) ^ m :=
          (summable_geometric_of_lt_one hqu0.le hqu1).mul_left (M * q ^ u)
        have hdom : ∀ m : ℕ, ‖c (m + 1 + n) * (q ^ u) ^ (m + 1)‖ ≤ (M * q ^ u) * (q ^ u) ^ m :=
          fun m ↦ by
            rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg hqu0.le _), pow_succ']
            have := mul_le_mul_of_nonneg_right (hM (m + 1 + n)) (pow_nonneg hqu0.le (m + 1))
            simpa only [pow_succ', mul_assoc] using this
        have hnorm_sum : Summable fun m : ℕ ↦ ‖c (m + 1 + n) * (q ^ u) ^ (m + 1)‖ :=
          hgeo.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hdom
        calc |c n| = ‖∑' m : ℕ, c (m + 1 + n) * (q ^ u) ^ (m + 1)‖ := by
              rw [hcn, abs_neg, Real.norm_eq_abs]
          _ ≤ ∑' m : ℕ, ‖c (m + 1 + n) * (q ^ u) ^ (m + 1)‖ := norm_tsum_le_tsum_norm hnorm_sum
          _ ≤ ∑' m : ℕ, (M * q ^ u) * (q ^ u) ^ m := hnorm_sum.tsum_le_tsum hdom hgeo
          _ = (M * q ^ u) * (1 - q ^ u)⁻¹ := by
              rw [tsum_mul_left, tsum_geometric_of_lt_one hqu0.le hqu1]
      have htend : Filter.Tendsto (fun u : ℕ ↦ (M * q ^ u) * (1 - q ^ u)⁻¹)
          Filter.atTop (nhds 0) := by
        have hq_tend : Filter.Tendsto (fun u : ℕ ↦ q ^ u) Filter.atTop (nhds 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1
        have h1 : Filter.Tendsto (fun u : ℕ ↦ M * q ^ u) Filter.atTop (nhds 0) := by
          simpa only [mul_zero] using tendsto_const_nhds.mul hq_tend
        have h2 : Filter.Tendsto (fun u : ℕ ↦ (1 - q ^ u)⁻¹) Filter.atTop (nhds 1) := by
          have hsub : Filter.Tendsto (fun u : ℕ ↦ 1 - q ^ u) Filter.atTop (nhds 1) := by
            simpa only [sub_zero] using tendsto_const_nhds.sub hq_tend
          simpa only [inv_one] using hsub.inv₀ one_ne_zero
        simpa only [zero_mul] using h1.mul h2
      have habs : |c n| ≤ 0 :=
        ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨1, hle⟩)
      exact abs_nonpos_iff.mp habs
  exact funext fun n ↦ sub_eq_zero.mp (hzero n)

private lemma eq_of_tsum_prod_pow_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∀ {k : ℕ} {a b : (Fin k → ℕ) → ℝ},
      (∀ e, 0 ≤ a e) → (∀ e, 0 ≤ b e) →
      (∀ u : Fin k → ℕ, Summable fun e : Fin k → ℕ ↦ a e * ∏ j : Fin k, (q ^ u j) ^ e j) →
      (∀ u : Fin k → ℕ, Summable fun e : Fin k → ℕ ↦ b e * ∏ j : Fin k, (q ^ u j) ^ e j) →
      (∀ u : Fin k → ℕ,
        (∑' e : Fin k → ℕ, a e * ∏ j : Fin k, (q ^ u j) ^ e j) =
          ∑' e : Fin k → ℕ, b e * ∏ j : Fin k, (q ^ u j) ^ e j) →
      a = b
  | 0, a, b, _, _, _, _, heq => by
    funext e
    have h0 := heq Fin.elim0
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, tsum_fintype,
      Fintype.sum_unique] at h0
    have he : e = @default (Fin 0 → ℕ) Unique.instInhabited := Subsingleton.elim _ _
    rwa [he]
  | k + 1, a, b, ha_nn, hb_nn, ha, hb, heq => by
    let eSplit : ℕ × (Fin k → ℕ) ≃ (Fin (k + 1) → ℕ) :=
      Fin.consEquiv (fun _ : Fin (k + 1) ↦ ℕ)
    have hsplit_term : ∀ (f : (Fin (k + 1) → ℕ) → ℝ) (u0 : ℕ) (u' : Fin k → ℕ)
        (m : ℕ) (e' : Fin k → ℕ),
        f (Fin.cons m e') * ∏ j : Fin (k + 1), (q ^ Fin.cons u0 u' j) ^ Fin.cons m e' j =
          (f (Fin.cons m e') * ∏ j : Fin k, (q ^ u' j) ^ e' j) * (q ^ u0) ^ m := by
      intro f u0 u' m e'
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      ring
    have hprod_sum_a : ∀ (u0 : ℕ) (u' : Fin k → ℕ),
        Summable fun p : ℕ × (Fin k → ℕ) ↦
          (a (Fin.cons p.1 p.2) * ∏ j : Fin k, (q ^ u' j) ^ p.2 j) * (q ^ u0) ^ p.1 := by
      intro u0 u'
      have h0 := (ha (Fin.cons u0 u')).comp_injective eSplit.injective
      exact h0.congr fun p ↦ hsplit_term a u0 u' p.1 p.2
    have hprod_sum_b : ∀ (u0 : ℕ) (u' : Fin k → ℕ),
        Summable fun p : ℕ × (Fin k → ℕ) ↦
          (b (Fin.cons p.1 p.2) * ∏ j : Fin k, (q ^ u' j) ^ p.2 j) * (q ^ u0) ^ p.1 := by
      intro u0 u'
      have h0 := (hb (Fin.cons u0 u')).comp_injective eSplit.injective
      exact h0.congr fun p ↦ hsplit_term b u0 u' p.1 p.2
    have hslice_a : ∀ (m : ℕ) (u' : Fin k → ℕ),
        Summable fun e' : Fin k → ℕ ↦ a (Fin.cons m e') * ∏ j : Fin k, (q ^ u' j) ^ e' j := by
      intro m u'
      have h1 := ((summable_prod_of_nonneg fun p : ℕ × (Fin k → ℕ) ↦
        mul_nonneg (mul_nonneg (ha_nn _) (Finset.prod_nonneg fun _ _ ↦ by positivity))
          (by positivity)).mp (hprod_sum_a 0 u')).1 m
      simpa only [pow_zero, one_pow, mul_one] using h1
    have hslice_b : ∀ (m : ℕ) (u' : Fin k → ℕ),
        Summable fun e' : Fin k → ℕ ↦ b (Fin.cons m e') * ∏ j : Fin k, (q ^ u' j) ^ e' j := by
      intro m u'
      have h1 := ((summable_prod_of_nonneg fun p : ℕ × (Fin k → ℕ) ↦
        mul_nonneg (mul_nonneg (hb_nn _) (Finset.prod_nonneg fun _ _ ↦ by positivity))
          (by positivity)).mp (hprod_sum_b 0 u')).1 m
      simpa only [pow_zero, one_pow, mul_one] using h1
    have hslice_eq : ∀ (u' : Fin k → ℕ) (m : ℕ),
        (∑' e' : Fin k → ℕ, a (Fin.cons m e') * ∏ j : Fin k, (q ^ u' j) ^ e' j) =
          ∑' e' : Fin k → ℕ, b (Fin.cons m e') * ∏ j : Fin k, (q ^ u' j) ^ e' j := fun u' ↦ by
      let A : ℕ → ℝ := fun m ↦ ∑' e' : Fin k → ℕ, a (Fin.cons m e') * ∏ j, (q ^ u' j) ^ e' j
      let B : ℕ → ℝ := fun m ↦ ∑' e' : Fin k → ℕ, b (Fin.cons m e') * ∏ j, (q ^ u' j) ^ e' j
      have hA_sum : ∀ u0 : ℕ, Summable fun m : ℕ ↦ A m * (q ^ u0) ^ m := fun u0 ↦ by
        have h1 := ((summable_prod_of_nonneg fun p : ℕ × (Fin k → ℕ) ↦
          mul_nonneg (mul_nonneg (ha_nn _) (Finset.prod_nonneg fun _ _ ↦ by positivity))
            (by positivity)).mp (hprod_sum_a u0 u')).2
        refine h1.congr fun m ↦ ?_
        simp only [tsum_mul_right, A]
      have hB_sum : ∀ u0 : ℕ, Summable fun m : ℕ ↦ B m * (q ^ u0) ^ m := fun u0 ↦ by
        have h1 := ((summable_prod_of_nonneg fun p : ℕ × (Fin k → ℕ) ↦
          mul_nonneg (mul_nonneg (hb_nn _) (Finset.prod_nonneg fun _ _ ↦ by positivity))
            (by positivity)).mp (hprod_sum_b u0 u')).2
        refine h1.congr fun m ↦ ?_
        simp only [tsum_mul_right, B]
      have hAB_eq : ∀ u0 : ℕ, (∑' m : ℕ, A m * (q ^ u0) ^ m) = ∑' m : ℕ, B m * (q ^ u0) ^ m :=
        fun u0 ↦ by
          have hLHS : ∑' m : ℕ, A m * (q ^ u0) ^ m =
              ∑' e : Fin (k + 1) → ℕ, a e * ∏ j, (q ^ Fin.cons u0 u' j) ^ e j := by
            rw [← eSplit.tsum_eq]
            simp only [eSplit, Fin.consEquiv_apply]
            rw [tsum_congr (fun p : ℕ × (Fin k → ℕ) ↦ hsplit_term a u0 u' p.1 p.2),
              (hprod_sum_a u0 u').tsum_prod' (fun m ↦ (hslice_a m u').mul_right ((q ^ u0) ^ m))]
            exact tsum_congr fun m ↦ (tsum_mul_right).symm
          have hRHS : ∑' m : ℕ, B m * (q ^ u0) ^ m =
              ∑' e : Fin (k + 1) → ℕ, b e * ∏ j, (q ^ Fin.cons u0 u' j) ^ e j := by
            rw [← eSplit.tsum_eq]
            simp only [eSplit, Fin.consEquiv_apply]
            rw [tsum_congr (fun p : ℕ × (Fin k → ℕ) ↦ hsplit_term b u0 u' p.1 p.2),
              (hprod_sum_b u0 u').tsum_prod' (fun m ↦ (hslice_b m u').mul_right ((q ^ u0) ^ m))]
            exact tsum_congr fun m ↦ (tsum_mul_right).symm
          rw [hLHS, hRHS, heq (Fin.cons u0 u')]
      exact congrFun (eq_of_tsum_pow_eq hq0 hq1 hA_sum hB_sum hAB_eq)
    have hcons : ∀ m : ℕ, (fun e' ↦ a (Fin.cons m e')) = fun e' ↦ b (Fin.cons m e') := fun m ↦
      eq_of_tsum_prod_pow_eq hq0 hq1 (fun e' ↦ ha_nn _) (fun e' ↦ hb_nn _)
        (fun u' ↦ hslice_a m u') (fun u' ↦ hslice_b m u') (fun u' ↦ hslice_eq u' m)
    funext e
    have he : e = Fin.cons (e 0) (fun j : Fin k ↦ e j.succ) := (Fin.cons_self_tail e).symm
    rw [he]
    exact congrFun (hcons (e 0)) (fun j : Fin k ↦ e j.succ)

private lemma hasSum_pi_fin_prod_of_nonneg :
    ∀ {k : ℕ} {f : Fin k → ℕ → ℝ} {s : Fin k → ℝ},
      (∀ j m, 0 ≤ f j m) → (∀ j, HasSum (f j) (s j)) →
      HasSum (fun e : Fin k → ℕ ↦ ∏ j : Fin k, f j (e j)) (∏ j : Fin k, s j)
  | 0, _, _, _, _ => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_unique, one_smul] using
      hasSum_fintype (fun _ : Fin 0 → ℕ ↦ (1 : ℝ))
  | k + 1, f, s, hnn, hsum => by
    have hIH := hasSum_pi_fin_prod_of_nonneg (k := k) (f := fun j ↦ f j.succ)
      (s := fun j ↦ s j.succ) (fun j m ↦ hnn j.succ m) (fun j ↦ hsum j.succ)
    have h0_norm : Summable fun m : ℕ ↦ ‖f 0 m‖ :=
      (hsum 0).summable.congr fun m ↦ (Real.norm_of_nonneg (hnn 0 m)).symm
    have hIH_norm : Summable fun e' : Fin k → ℕ ↦ ‖∏ j : Fin k, f j.succ (e' j)‖ :=
      hIH.summable.congr fun e' ↦
        (Real.norm_of_nonneg (Finset.prod_nonneg fun j _ ↦ hnn j.succ (e' j))).symm
    have hprod_sum : Summable fun p : ℕ × (Fin k → ℕ) ↦
        f 0 p.1 * ∏ j : Fin k, f j.succ (p.2 j) :=
      summable_mul_of_summable_norm h0_norm hIH_norm
    have hprod_val : (∑' p : ℕ × (Fin k → ℕ), f 0 p.1 * ∏ j : Fin k, f j.succ (p.2 j)) =
        s 0 * ∏ j : Fin k, s j.succ := by
      rw [← tsum_mul_tsum_of_summable_norm h0_norm hIH_norm, (hsum 0).tsum_eq, hIH.tsum_eq]
    have hprod_has : HasSum (fun p : ℕ × (Fin k → ℕ) ↦ f 0 p.1 * ∏ j : Fin k, f j.succ (p.2 j))
        (s 0 * ∏ j : Fin k, s j.succ) := by
      rw [← hprod_val]; exact hprod_sum.hasSum
    let eSplit : ℕ × (Fin k → ℕ) ≃ (Fin (k + 1) → ℕ) :=
      Fin.consEquiv (fun _ : Fin (k + 1) ↦ ℕ)
    rw [Fin.prod_univ_succ, ← eSplit.hasSum_iff]
    refine hprod_has.congr_fun fun p ↦ ?_
    simp only [Function.comp_apply, eSplit, Fin.consEquiv_apply, Fin.prod_univ_succ,
      Fin.cons_zero, Fin.cons_succ]

private lemma coeff_inv_one_sub_C_mul_X_real (c : ℝ) (m : ℕ) :
    PowerSeries.coeff m ((1 - PowerSeries.C c * PowerSeries.X : PowerSeries ℝ)⁻¹) = c ^ m := by
  have hmul : PowerSeries.mk (fun j ↦ c ^ j) *
      (1 - PowerSeries.C c * PowerSeries.X : PowerSeries ℝ) = 1 := by
    ext j
    rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_one]
    cases j with
    | zero => simp
    | succ j =>
      rw [← mul_assoc, mul_comm (PowerSeries.mk (fun k ↦ c ^ k)) (PowerSeries.C c), mul_assoc,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mk]
      simp [pow_succ']
  rw [(PowerSeries.inv_eq_iff_mul_eq_one (by simp)).mpr hmul, PowerSeries.coeff_mk]

private lemma coeff_prod_Icc_inv_nonneg {p : ℕ} (n m : ℕ) :
    0 ≤ PowerSeries.coeff m
      (∏ i ∈ Finset.Icc 1 n, (1 - PowerSeries.C ((p : ℝ)⁻¹ ^ i) * PowerSeries.X)⁻¹) := by
  induction n generalizing m with
  | zero =>
    simp only [Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.prod_empty, PowerSeries.coeff_one]
    split_ifs <;> norm_num
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp), PowerSeries.coeff_mul]
    refine Finset.sum_nonneg fun ab _ ↦ mul_nonneg ?_ (ih ab.2)
    rw [coeff_inv_one_sub_C_mul_X_real]
    positivity

private lemma hasSum_coeff_prod_Icc_mul_pow {p : ℕ} [Fact p.Prime] (n : ℕ) {t : ℝ}
    (ht0 : 0 ≤ t) (htp : t < p) :
    HasSum
      (fun m : ℕ ↦ PowerSeries.coeff m
          (∏ i ∈ Finset.Icc 1 n, (1 - PowerSeries.C ((p : ℝ)⁻¹ ^ i) * PowerSeries.X)⁻¹) * t ^ m)
      (∏ i ∈ Finset.Icc 1 n, (1 - (p : ℝ)⁻¹ ^ i * t)⁻¹) := by
  induction n with
  | zero =>
    simp only [Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.prod_empty, PowerSeries.coeff_one]
    have hfun : (fun m : ℕ ↦ (if m = 0 then (1 : ℝ) else 0) * t ^ m) =
        fun m : ℕ ↦ if m = 0 then 1 else 0 := funext fun m ↦ by split_ifs with hm <;> simp [hm]
    rw [hfun]
    exact hasSum_ite_eq 0 1
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp), Finset.prod_insert (by simp)]
    let f : ℕ → ℝ := fun m ↦ ((p : ℝ)⁻¹ ^ (n + 1) * t) ^ m
    let g : ℕ → ℝ := fun m ↦ PowerSeries.coeff m
      (∏ i ∈ Finset.Icc 1 n, (1 - PowerSeries.C ((p : ℝ)⁻¹ ^ i) * PowerSeries.X)⁻¹) * t ^ m
    have hct0 : 0 ≤ (p : ℝ)⁻¹ ^ (n + 1) * t := mul_nonneg (by positivity) ht0
    have hct1 : (p : ℝ)⁻¹ ^ (n + 1) * t < 1 := by
      have hpos := one_sub_prime_inv_pow_mul_pos (p := p) ht0 htp (Nat.succ_le_succ (Nat.zero_le n))
      simpa [Nat.succ_eq_add_one] using sub_pos.mp hpos
    have hf : HasSum f (1 - (p : ℝ)⁻¹ ^ (n + 1) * t)⁻¹ := hasSum_geometric_of_lt_one hct0 hct1
    have hf_norm : Summable fun m : ℕ ↦ ‖f m‖ :=
      hf.summable.congr fun m ↦ (Real.norm_of_nonneg (pow_nonneg hct0 m)).symm
    have hg_norm : Summable fun m : ℕ ↦ ‖g m‖ :=
      ih.summable.congr fun m ↦
        (Real.norm_of_nonneg (mul_nonneg (coeff_prod_Icc_inv_nonneg n m) (pow_nonneg ht0 m))).symm
    have hcauchy_sum : Summable fun m : ℕ ↦ ∑ ab ∈ Finset.antidiagonal m, f ab.1 * g ab.2 :=
      summable_sum_mul_antidiagonal_of_summable_norm' hf_norm hf.summable hg_norm ih.summable
    have hcauchy_val : (∑' m : ℕ, ∑ ab ∈ Finset.antidiagonal m, f ab.1 * g ab.2) =
        (1 - (p : ℝ)⁻¹ ^ (n + 1) * t)⁻¹ * ∏ i ∈ Finset.Icc 1 n, (1 - (p : ℝ)⁻¹ ^ i * t)⁻¹ := by
      rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf_norm hg_norm,
        hf.tsum_eq, ih.tsum_eq]
    have hcauchy : HasSum (fun m : ℕ ↦ ∑ ab ∈ Finset.antidiagonal m, f ab.1 * g ab.2)
        ((1 - (p : ℝ)⁻¹ ^ (n + 1) * t)⁻¹ * ∏ i ∈ Finset.Icc 1 n, (1 - (p : ℝ)⁻¹ ^ i * t)⁻¹) := by
      rw [← hcauchy_val]; exact hcauchy_sum.hasSum
    refine hcauchy.congr_fun fun m ↦ ?_
    rw [PowerSeries.coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ab hab ↦ ?_
    have hadd : ab.1 + ab.2 = m := Finset.mem_antidiagonal.mp hab
    rw [coeff_inv_one_sub_C_mul_X_real]
    dsimp only [f, g]
    rw [mul_pow, ← hadd, pow_add]
    ring

private lemma hasSum_flagClass_iff_stepExp {p : ℕ} [Fact p.Prime] {k : ℕ}
    {P : FlagClass ℤ_[p] k → Prop} (hP_fin : ∀ x, P x → x.IsFinite)
    {w : FlagClass ℤ_[p] k → ℝ} (hw_zero : ∀ x, ¬ P x → w x = 0) (hw_nn : ∀ x, 0 ≤ w x)
    (S : ℝ) :
    HasSum w S ↔
      HasSum (fun e : Fin k → ℕ ↦
        ∑' x : {x : FlagClass ℤ_[p] k // P x ∧ ∀ j, x.stepExp p j = e j}, w x.1) S := by
  have hfib_fin : ∀ e : Fin k → ℕ,
      Finite {x : FlagClass ℤ_[p] k // P x ∧ ∀ j, x.stepExp p j = e j} := fun e ↦ by
    have : Finite {x : FlagClass ℤ_[p] k // x.IsFinite ∧ ∀ j, x.stepExp p j = e j} :=
      finite_flagClass_stepExp_eq k e
    let ι : {x : FlagClass ℤ_[p] k // P x ∧ ∀ j, x.stepExp p j = e j} →
        {x : FlagClass ℤ_[p] k // x.IsFinite ∧ ∀ j, x.stepExp p j = e j} :=
      fun x ↦ ⟨x.1, hP_fin x.1 x.2.1, x.2.2⟩
    exact Finite.of_injective ι fun a b h ↦ Subtype.ext (congrArg (fun z ↦ z.1) h)
  let φ : (Σ e : Fin k → ℕ, {x : FlagClass ℤ_[p] k // P x ∧ ∀ j, x.stepExp p j = e j}) ≃
      {x : FlagClass ℤ_[p] k // P x} :=
    { toFun := fun z ↦ ⟨z.2.1, z.2.2.1⟩
      invFun := fun x ↦ ⟨fun j ↦ x.1.stepExp p j, ⟨x.1, x.2, fun _ ↦ rfl⟩⟩
      left_inv := fun ⟨e, ⟨x, hx, he⟩⟩ ↦ by
        have he' : (fun j ↦ x.stepExp p j) = e := funext he
        cases he'
        rfl
      right_inv := fun _ ↦ rfl }
  have hsub_iff : HasSum w S ↔ HasSum (fun x : {x : FlagClass ℤ_[p] k // P x} ↦ w x.1) S :=
    (hasSum_subtype_iff_of_support_subset (s := {x | P x})
      fun x hx ↦ by by_contra hnot; exact hx (hw_zero x hnot)).symm
  rw [hsub_iff, ← φ.hasSum_iff]
  constructor
  · intro h
    exact h.sigma fun e ↦ have := hfib_fin e; (Summable.of_finite).hasSum
  · intro h
    have hsum_sig : Summable fun z : Σ e : Fin k → ℕ,
        {x : FlagClass ℤ_[p] k // P x ∧ ∀ j, x.stepExp p j = e j} ↦ w (φ z).1 :=
      (summable_sigma_of_nonneg fun z ↦ hw_nn (φ z).1).mpr
        ⟨fun e ↦ have := hfib_fin e; Summable.of_finite, h.summable⟩
    have hhas_fib := hsum_sig.hasSum.sigma fun e ↦ have := hfib_fin e; (Summable.of_finite).hasSum
    rw [← hhas_fib.unique h]
    exact hsum_sig.hasSum

end PowerSeriesUniqueness

/-- There are only finitely many finite $k$-surjective flag classes over $\mathbb{Z}_p$ with
bounded rank $r(G_k) \le n$ and prescribed step exponents $e : \mathrm{Fin}\,k \to \mathbb{N}$. -/
theorem finite_flagClass_rank_le_stepExp_eq {p : ℕ} [Fact p.Prime] (n k : ℕ) (e : Fin k → ℕ) :
    Finite {x : FlagClass ℤ_[p] k // x.IsFinite ∧ x.rank p ≤ n ∧ ∀ j, x.stepExp p j = e j} := by
  have : Finite {x : FlagClass ℤ_[p] k // x.IsFinite ∧ ∀ j, x.stepExp p j = e j} :=
    finite_flagClass_stepExp_eq k e
  let ι : {x : FlagClass ℤ_[p] k // x.IsFinite ∧ x.rank p ≤ n ∧ ∀ j, x.stepExp p j = e j} →
      {x : FlagClass ℤ_[p] k // x.IsFinite ∧ ∀ j, x.stepExp p j = e j} :=
    fun x ↦ ⟨x.1, x.2.1, x.2.2.2⟩
  exact Finite.of_injective ι fun a b h ↦ Subtype.ext (congrArg (fun z ↦ z.1) h)

/-- **Coefficientwise finite-$n$ generating identity**: for every step-exponent tuple
$e : \mathrm{Fin}\,k \to \mathbb{N}$, the rank-weighted sum over finite $k$-surjective flags with
$r(G_k) \le n$ and step exponents $e$ equals the $t_1^{e(0)} \cdots t_k^{e(k-1)}$ coefficient of
$\prod_{j=1}^k \prod_{i=1}^n (1 - p^{-i} t_j)^{-1}$. -/
theorem flagWeightFinite_sum_stepExp_eq {p : ℕ} [hp : Fact p.Prime] (n k : ℕ) (e : Fin k → ℕ)
    [inst : Fintype
      {x : FlagClass ℤ_[p] k // x.IsFinite ∧ x.rank p ≤ n ∧ ∀ j, x.stepExp p j = e j}] :
    (∑ x : {x : FlagClass ℤ_[p] k // x.IsFinite ∧ x.rank p ≤ n ∧ ∀ j, x.stepExp p j = e j},
      (x.1.autCard : ℝ)⁻¹ *
        (∏ i ∈ Finset.Icc (n - x.1.rank p + 1) n, (1 - (p : ℝ)⁻¹ ^ i))) =
      ∏ j : Fin k, PowerSeries.coeff (e j)
        (∏ i ∈ Finset.Icc 1 n, (1 - PowerSeries.C ((p : ℝ)⁻¹ ^ i) * PowerSeries.X)⁻¹) := by
  let _ : MeasurableSpace ℤ_[p] := borel ℤ_[p]
  have : BorelSpace ℤ_[p] := ⟨rfl⟩
  let A : (Fin k → ℕ) → ℝ := fun e' ↦
    ∑' x : {x : FlagClass ℤ_[p] k // x.IsFinite ∧ x.rank p ≤ n ∧ ∀ j, x.stepExp p j = e' j},
      (x.1.autCard : ℝ)⁻¹ * (∏ i ∈ Finset.Icc (n - x.1.rank p + 1) n, (1 - (p : ℝ)⁻¹ ^ i))
  let B : (Fin k → ℕ) → ℝ := fun e' ↦
    ∏ j : Fin k, PowerSeries.coeff (e' j)
      (∏ i ∈ Finset.Icc 1 n, (1 - PowerSeries.C ((p : ℝ)⁻¹ ^ i) * PowerSeries.X)⁻¹)
  have h1p : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hA_nn : ∀ e', 0 ≤ A e' := fun e' ↦ tsum_nonneg fun x ↦
    mul_nonneg (by positivity) (Finset.prod_nonneg fun i hi ↦ by
      have hi1 : 1 ≤ i := by simp only [Finset.mem_Icc] at hi; omega
      simpa only [mul_one] using (one_sub_prime_inv_pow_mul_pos (p := p) zero_le_one h1p hi1).le)
  have hB_nn : ∀ e', 0 ≤ B e' := fun e' ↦ Finset.prod_nonneg fun j _ ↦
    coeff_prod_Icc_inv_nonneg n (e' j)
  have hA_has : ∀ u : Fin k → ℕ,
      HasSum (fun e' : Fin k → ℕ ↦ A e' * ∏ j : Fin k, ((p : ℝ)⁻¹ ^ u j) ^ e' j)
        (∏ j : Fin k, ∏ i ∈ Finset.Icc 1 n, (1 - (p : ℝ)⁻¹ ^ i * ((p : ℝ)⁻¹ ^ u j))⁻¹) :=
    fun u ↦ by
      let t : Fin k → ℝ := fun j ↦ (p : ℝ)⁻¹ ^ u j
      have ht0 : ∀ j, 0 ≤ t j := fun j ↦ by positivity
      have htp : ∀ j, t j < p := fun j ↦
        lt_of_le_of_lt (pow_le_one₀ (by positivity) (prime_inv_lt_one (p := p)).le) h1p
      let C : ℝ := ∏ j : Fin k, ∏ i ∈ Finset.Icc 1 n, (1 - (p : ℝ)⁻¹ ^ i * t j)
      have hC_pos : 0 < C := Finset.prod_pos fun j _ ↦ Finset.prod_pos fun i hi ↦
        one_sub_prime_inv_pow_mul_pos (ht0 j) (htp j) (Finset.mem_Icc.mp hi).1
      have hsum1 : HasSum (flagWeightFinite p n k t) 1 :=
        (hasSum_prob_cokerFlag_nonsquare_one p n k u).congr_fun fun x ↦
          flagWeightFinite_inv_pow_eq_prob_nonsquare p n k u x
      have hdiv : HasSum (fun x ↦ flagWeightFinite p n k t x * C⁻¹) C⁻¹ := by
        simpa only [one_mul] using hsum1.mul_right C⁻¹
      have hfib := (hasSum_flagClass_iff_stepExp (P := fun x ↦ x.IsFinite ∧ x.rank p ≤ n)
        (fun _ h ↦ h.1)
        (fun x hx ↦ by rw [flagWeightFinite_eq_zero_of_not hx, zero_mul])
        (fun x ↦ mul_nonneg (flagWeightFinite_nonneg n k ht0 htp x) (inv_nonneg.mpr hC_pos.le))
        C⁻¹).mp hdiv
      have hC_inv : C⁻¹ = ∏ j : Fin k, ∏ i ∈ Finset.Icc 1 n, (1 - (p : ℝ)⁻¹ ^ i * t j)⁻¹ := by
        simp only [C, Finset.prod_inv_distrib]
      rw [hC_inv] at hfib
      refine hfib.congr_fun fun e' ↦ ?_
      let eSub : {x : FlagClass ℤ_[p] k //
            (x.IsFinite ∧ x.rank p ≤ n) ∧ ∀ j, x.stepExp p j = e' j} ≃
          {x : FlagClass ℤ_[p] k // x.IsFinite ∧ x.rank p ≤ n ∧ ∀ j, x.stepExp p j = e' j} :=
        { toFun := fun x ↦ ⟨x.1, x.2.1.1, x.2.1.2, x.2.2⟩
          invFun := fun x ↦ ⟨x.1, ⟨x.2.1, x.2.2.1⟩, x.2.2.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [← hC_inv]
      have heq_term : ∀ x : {x : FlagClass ℤ_[p] k //
          x.IsFinite ∧ x.rank p ≤ n ∧ ∀ j, x.stepExp p j = e' j},
          flagWeightFinite p n k t x.1 * C⁻¹ =
            ((x.1.autCard : ℝ)⁻¹ * (∏ i ∈ Finset.Icc (n - x.1.rank p + 1) n,
              (1 - (p : ℝ)⁻¹ ^ i))) * ∏ j : Fin k, t j ^ e' j := fun x ↦ by
        rw [flagWeightFinite_of_isFinite_le x.2.1 x.2.2.1, mul_assoc, mul_inv_cancel₀ hC_pos.ne',
          mul_one, div_eq_mul_inv]
        have hprod_e : ∏ j : Fin k, t j ^ x.1.stepExp p j = ∏ j : Fin k, t j ^ e' j :=
          Finset.prod_congr rfl fun j _ ↦ by rw [x.2.2.2 j]
        rw [hprod_e]
        ring
      have htsum_eq : (∑' x : {x : FlagClass ℤ_[p] k //
            (x.IsFinite ∧ x.rank p ≤ n) ∧ ∀ j, x.stepExp p j = e' j},
            flagWeightFinite p n k t x.1 * C⁻¹) =
          A e' * ∏ j : Fin k, t j ^ e' j := by
        have hshift := eSub.tsum_eq (fun x ↦ flagWeightFinite p n k t x.1 * C⁻¹)
        have hshift' : (∑' c : {x : FlagClass ℤ_[p] k //
              (x.IsFinite ∧ x.rank p ≤ n) ∧ ∀ j, x.stepExp p j = e' j},
              flagWeightFinite p n k t c.1 * C⁻¹) =
            ∑' b : {x : FlagClass ℤ_[p] k //
              x.IsFinite ∧ x.rank p ≤ n ∧ ∀ j, x.stepExp p j = e' j},
              flagWeightFinite p n k t b.1 * C⁻¹ := hshift
        rw [hshift', tsum_congr heq_term, tsum_mul_right]
      exact htsum_eq.symm
  have hB_has : ∀ u : Fin k → ℕ,
      HasSum (fun e' : Fin k → ℕ ↦ B e' * ∏ j : Fin k, ((p : ℝ)⁻¹ ^ u j) ^ e' j)
        (∏ j : Fin k, ∏ i ∈ Finset.Icc 1 n, (1 - (p : ℝ)⁻¹ ^ i * ((p : ℝ)⁻¹ ^ u j))⁻¹) :=
    fun u ↦ by
      have ht0 : ∀ j, 0 ≤ (p : ℝ)⁻¹ ^ u j := fun j ↦ by positivity
      have htp : ∀ j, (p : ℝ)⁻¹ ^ u j < p := fun j ↦
        lt_of_le_of_lt (pow_le_one₀ (by positivity) (prime_inv_lt_one (p := p)).le) h1p
      have hprod := hasSum_pi_fin_prod_of_nonneg
        (f := fun j m ↦ PowerSeries.coeff m
          (∏ i ∈ Finset.Icc 1 n, (1 - PowerSeries.C ((p : ℝ)⁻¹ ^ i) * PowerSeries.X)⁻¹) *
            ((p : ℝ)⁻¹ ^ u j) ^ m)
        (s := fun j ↦ ∏ i ∈ Finset.Icc 1 n, (1 - (p : ℝ)⁻¹ ^ i * ((p : ℝ)⁻¹ ^ u j))⁻¹)
        (fun j m ↦ mul_nonneg (coeff_prod_Icc_inv_nonneg n m) (pow_nonneg (ht0 j) m))
        (fun j ↦ hasSum_coeff_prod_Icc_mul_pow n (ht0 j) (htp j))
      refine hprod.congr_fun fun e' ↦ ?_
      simp only [B, Finset.prod_mul_distrib]
  have hAB : A = B := eq_of_tsum_prod_pow_eq (q := (p : ℝ)⁻¹)
    (inv_pos.mpr (by exact_mod_cast hp.out.pos)) (prime_inv_lt_one (p := p))
    hA_nn hB_nn (fun u ↦ (hA_has u).summable) (fun u ↦ (hB_has u).summable)
    fun u ↦ by rw [(hA_has u).tsum_eq, (hB_has u).tsum_eq]
  have hAe := congrFun hAB e
  change (∑' x : {x : FlagClass ℤ_[p] k // x.IsFinite ∧ x.rank p ≤ n ∧ ∀ j, x.stepExp p j = e j},
      (x.1.autCard : ℝ)⁻¹ * (∏ i ∈ Finset.Icc (n - x.1.rank p + 1) n, (1 - (p : ℝ)⁻¹ ^ i))) =
    B e at hAe
  rwa [tsum_fintype] at hAe

/-- **Corollary 1.4 for $P_{n, t}$ (total mass)**: for all
$t_1, \dots, t_k \in [0, p)$, $\sum_{\mathbf{G} \in \mathbf{Fl}_k(\mathbb{Z}_p)}
P_{n, (t_1, \dots, t_k)}(\mathbf{G}) = 1$. -/
theorem hasSum_flagWeightFinite_one {p : ℕ} [Fact p.Prime] (n k : ℕ) {t : Fin k → ℝ}
    (ht0 : ∀ j, 0 ≤ t j) (htp : ∀ j, t j < p) :
    HasSum (flagWeightFinite p n k t) 1 := by
  let C : ℝ := ∏ j : Fin k, ∏ i ∈ Finset.Icc 1 n, (1 - (p : ℝ)⁻¹ ^ i * t j)
  have hC_pos : 0 < C := Finset.prod_pos fun j _ ↦ Finset.prod_pos fun i hi ↦
    one_sub_prime_inv_pow_mul_pos (ht0 j) (htp j) (Finset.mem_Icc.mp hi).1
  have hprod := hasSum_pi_fin_prod_of_nonneg
    (f := fun j m ↦ PowerSeries.coeff m
      (∏ i ∈ Finset.Icc 1 n, (1 - PowerSeries.C ((p : ℝ)⁻¹ ^ i) * PowerSeries.X)⁻¹) * t j ^ m)
    (s := fun j ↦ ∏ i ∈ Finset.Icc 1 n, (1 - (p : ℝ)⁻¹ ^ i * t j)⁻¹)
    (fun j m ↦ mul_nonneg (coeff_prod_Icc_inv_nonneg n m) (pow_nonneg (ht0 j) m))
    (fun j ↦ hasSum_coeff_prod_Icc_mul_pow n (ht0 j) (htp j))
  have hmul : HasSum
      (fun e : Fin k → ℕ ↦ (∏ j : Fin k, PowerSeries.coeff (e j)
        (∏ i ∈ Finset.Icc 1 n, (1 - PowerSeries.C ((p : ℝ)⁻¹ ^ i) * PowerSeries.X)⁻¹) *
          t j ^ e j) * C) 1 := by
    have hCinv : (∏ j : Fin k, ∏ i ∈ Finset.Icc 1 n, (1 - (p : ℝ)⁻¹ ^ i * t j)⁻¹) * C = 1 := by
      have hC' : (∏ j : Fin k, ∏ i ∈ Finset.Icc 1 n, (1 - (p : ℝ)⁻¹ ^ i * t j)⁻¹) = C⁻¹ := by
        simp only [C, Finset.prod_inv_distrib]
      rw [hC', inv_mul_cancel₀ hC_pos.ne']
    simpa only [hCinv] using hprod.mul_right C
  refine (hasSum_flagClass_iff_stepExp (P := fun x ↦ x.IsFinite ∧ x.rank p ≤ n)
    (fun _ h ↦ h.1) (fun _ hx ↦ flagWeightFinite_eq_zero_of_not hx)
    (flagWeightFinite_nonneg n k ht0 htp) 1).mpr ?_
  refine hmul.congr_fun fun e ↦ ?_
  let eSub : {x : FlagClass ℤ_[p] k //
        (x.IsFinite ∧ x.rank p ≤ n) ∧ ∀ j, x.stepExp p j = e j} ≃
      {x : FlagClass ℤ_[p] k // x.IsFinite ∧ x.rank p ≤ n ∧ ∀ j, x.stepExp p j = e j} :=
    { toFun := fun x ↦ ⟨x.1, x.2.1.1, x.2.1.2, x.2.2⟩
      invFun := fun x ↦ ⟨x.1, ⟨x.2.1, x.2.2.1⟩, x.2.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let _ : Fintype {x : FlagClass ℤ_[p] k //
      x.IsFinite ∧ x.rank p ≤ n ∧ ∀ j, x.stepExp p j = e j} :=
    @Fintype.ofFinite _ (finite_flagClass_rank_le_stepExp_eq n k e)
  have hshift : (∑' c : {x : FlagClass ℤ_[p] k //
        (x.IsFinite ∧ x.rank p ≤ n) ∧ ∀ j, x.stepExp p j = e j},
        flagWeightFinite p n k t c.1) =
      ∑' b : {x : FlagClass ℤ_[p] k //
        x.IsFinite ∧ x.rank p ≤ n ∧ ∀ j, x.stepExp p j = e j},
        flagWeightFinite p n k t b.1 :=
    eSub.tsum_eq (fun x ↦ flagWeightFinite p n k t x.1)
  rw [Finset.prod_mul_distrib, ← flagWeightFinite_sum_stepExp_eq n k e, hshift, tsum_fintype,
    Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [flagWeightFinite_of_isFinite_le x.2.1 x.2.2.1, div_eq_mul_inv]
  have hprod_e : ∏ j : Fin k, t j ^ x.1.stepExp p j = ∏ j : Fin k, t j ^ e j :=
    Finset.prod_congr rfl fun j _ ↦ by rw [x.2.2.2 j]
  rw [hprod_e]
  dsimp only [C]
  ring

private lemma isProbabilityMeasure_sum_dirac_ofReal {α : Type*} [MeasurableSpace α]
    {w : α → ℝ} (hnn : ∀ x, 0 ≤ w x) (hsum : HasSum w 1) :
    IsProbabilityMeasure (Measure.sum fun x ↦ ENNReal.ofReal (w x) • Measure.dirac x) := by
  rw [isProbabilityMeasure_iff, Measure.sum_apply _ MeasurableSet.univ]
  have h1 : ∀ x : α, (ENNReal.ofReal (w x) • Measure.dirac x) Set.univ = ENNReal.ofReal (w x) :=
    fun x ↦ by simp [Measure.dirac_apply' x MeasurableSet.univ]
  simp_rw [h1]
  have hhas : HasSum (fun x ↦ ENNReal.ofReal (w x)) 1 := by
    have htend := (ENNReal.continuous_ofReal.tendsto 1).comp hsum
    rw [ENNReal.ofReal_one] at htend
    refine htend.congr fun s ↦ ?_
    simp only [Function.comp_apply]
    exact ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hnn x
  exact hhas.tsum_eq

/-- **Corollary 1.4 for $P_{n, t}$**: `flagMeasureFinite p n k t` is a
probability measure on $\mathbf{Fl}_k(\mathbb{Z}_p)$ for all $t_1, \dots, t_k \in [0, p)$. -/
theorem isProbabilityMeasure_flagMeasureFinite {p : ℕ} [Fact p.Prime] (n k : ℕ) {t : Fin k → ℝ}
    (ht0 : ∀ j, 0 ≤ t j) (htp : ∀ j, t j < p) :
    IsProbabilityMeasure (flagMeasureFinite p n k t) :=
  isProbabilityMeasure_sum_dirac_ofReal (flagWeightFinite_nonneg n k ht0 htp)
    (hasSum_flagWeightFinite_one n k ht0 htp)

/-! ### 3. Infinite-$n$ Limit, Corollary 1.4 for $P_{\infty, t}$, and Eq. (1.8) -/

section InfiniteLimit

private lemma map_qPochhammer {K L : Type*} [Field K] [Field L] (f : K →+* L)
    (a q : K) (m : ℕ) :
    f (TauCeti.qPochhammer a q m) = TauCeti.qPochhammer (f a) (f q) m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ, map_mul, map_sub, map_one, map_mul,
      map_pow, ih]

private lemma map_ratCast_rescale_qBinomialSeries_zero {p : ℕ} :
    PowerSeries.map (Rat.castHom ℝ)
        (PowerSeries.rescale ((p : ℚ)⁻¹) (TauCeti.qBinomialSeries (p : ℚ)⁻¹ 0)) =
      PowerSeries.rescale ((p : ℝ)⁻¹) (TauCeti.qBinomialSeries (p : ℝ)⁻¹ 0) := by
  ext m
  rw [PowerSeries.coeff_map, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale,
    TauCeti.coeff_qBinomialSeries, TauCeti.coeff_qBinomialSeries, map_mul, map_pow, map_div₀,
    map_qPochhammer, map_qPochhammer]
  simp

private lemma hasProd_rescale_qBinomialSeries_zero_real {p : ℕ} [hp : Fact p.Prime] :
    HasProd (fun i : ℕ ↦ (1 - PowerSeries.C ((p : ℝ)⁻¹ ^ (i + 1)) * PowerSeries.X :
        PowerSeries ℝ)⁻¹)
      (PowerSeries.rescale ((p : ℝ)⁻¹) (TauCeti.qBinomialSeries (p : ℝ)⁻¹ 0)) := by
  have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.out.one_lt
  have hQ := Matrix.hasProd_rescale_qBinomialSeries_zero (u := (p : ℚ)⁻¹)
    (by positivity) (inv_lt_one_of_one_lt₀ hp1)
  have hcont : Continuous (PowerSeries.map (Rat.castHom ℝ)) :=
    continuous_pi fun d ↦ Rat.continuous_coe_real.comp (continuous_apply d)
  have hmap := hQ.map (PowerSeries.map (Rat.castHom ℝ)) hcont
  rw [map_ratCast_rescale_qBinomialSeries_zero] at hmap
  refine hmap.congr_fun fun i ↦ ?_
  change (1 - PowerSeries.C ((p : ℝ)⁻¹ ^ (i + 1)) * PowerSeries.X : PowerSeries ℝ)⁻¹ =
      PowerSeries.map (Rat.castHom ℝ)
        ((1 - PowerSeries.C ((p : ℚ)⁻¹ ^ (i + 1)) * PowerSeries.X : PowerSeries ℚ)⁻¹)
  refine (PowerSeries.inv_eq_iff_mul_eq_one (by simp)).mpr ?_
  have h1 := congrArg (PowerSeries.map (Rat.castHom ℝ))
    (PowerSeries.inv_mul_cancel
      (1 - PowerSeries.C ((p : ℚ)⁻¹ ^ (i + 1)) * PowerSeries.X : PowerSeries ℚ) (by simp))
  simpa only [map_mul, map_sub, map_one, PowerSeries.map_C, PowerSeries.map_X, map_pow,
    Rat.coe_castHom, Rat.cast_inv, Rat.cast_natCast] using h1

private lemma tendsto_coeff_prod_Icc_inv_real {p : ℕ} [Fact p.Prime] (d : ℕ) :
    Filter.Tendsto
      (fun n : ℕ ↦ PowerSeries.coeff d
        (∏ i ∈ Finset.Icc 1 n, (1 - PowerSeries.C ((p : ℝ)⁻¹ ^ i) * PowerSeries.X)⁻¹))
      Filter.atTop
      (nhds (PowerSeries.coeff d
        (PowerSeries.rescale ((p : ℝ)⁻¹) (TauCeti.qBinomialSeries (p : ℝ)⁻¹ 0)))) := by
  have htend := ((PowerSeries.WithPiTopology.continuous_coeff ℝ d).tendsto _).comp
    (hasProd_rescale_qBinomialSeries_zero_real (p := p)).tendsto_prod_nat
  refine htend.congr fun n ↦ ?_
  simp only [Function.comp_apply]
  rw [prod_Icc_one_eq_prod_range_succ]

private lemma mono_coeff_prod_Icc_inv_real {p : ℕ} (d : ℕ) :
    Monotone fun n : ℕ ↦ PowerSeries.coeff d
      (∏ i ∈ Finset.Icc 1 n, (1 - PowerSeries.C ((p : ℝ)⁻¹ ^ i) * PowerSeries.X)⁻¹) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.prod_insert (by simp), PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ']
  simp only [Nat.sub_zero, coeff_inv_one_sub_C_mul_X_real, pow_zero, one_mul]
  have hrem : 0 ≤ ∑ j ∈ Finset.range d,
      ((p : ℝ)⁻¹ ^ (n + 1)) ^ (j + 1) *
        PowerSeries.coeff (d - (j + 1))
          (∏ i ∈ Finset.Icc 1 n, (1 - PowerSeries.C ((p : ℝ)⁻¹ ^ i) * PowerSeries.X)⁻¹) :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (by positivity) (coeff_prod_Icc_inv_nonneg n _)
  linarith

private lemma hasSum_coeff_rescale_qBinomialSeries_zero_mul_pow {p : ℕ} [Fact p.Prime] {t : ℝ}
    (ht0 : 0 ≤ t) (htp : t < p) :
    HasSum
      (fun m : ℕ ↦ PowerSeries.coeff m
          (PowerSeries.rescale ((p : ℝ)⁻¹) (TauCeti.qBinomialSeries (p : ℝ)⁻¹ 0)) * t ^ m)
      (∏' i : ℕ, (1 - (p : ℝ)⁻¹ ^ (i + 1) * t))⁻¹ := by
  let c : ℕ → ℕ → ℝ := fun n m ↦ PowerSeries.coeff m
    (∏ i ∈ Finset.Icc 1 n, (1 - PowerSeries.C ((p : ℝ)⁻¹ ^ i) * PowerSeries.X)⁻¹) * t ^ m
  let cInf : ℕ → ℝ := fun m ↦ PowerSeries.coeff m
    (PowerSeries.rescale ((p : ℝ)⁻¹) (TauCeti.qBinomialSeries (p : ℝ)⁻¹ 0)) * t ^ m
  let L : ℕ → ℝ := fun n ↦ ∏ i ∈ Finset.Icc 1 n, (1 - (p : ℝ)⁻¹ ^ i * t)
  let LInf : ℝ := ∏' i : ℕ, (1 - (p : ℝ)⁻¹ ^ (i + 1) * t)
  have hL_pos : ∀ n, 0 < L n := fun n ↦ Finset.prod_pos fun i hi ↦
    one_sub_prime_inv_pow_mul_pos ht0 htp (Finset.mem_Icc.mp hi).1
  have hLInf_pos : 0 < LInf := tprod_one_sub_prime_inv_pow_mul_pos ht0 htp
  have hL_anti : Antitone L := antitone_nat_of_succ_le fun n ↦ by
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    change ∏ i ∈ Finset.Icc 1 (n + 1), (1 - (p : ℝ)⁻¹ ^ i * t) ≤ L n
    rw [hIcc, Finset.prod_insert (by simp)]
    exact mul_le_of_le_one_left (hL_pos n).le (one_sub_prime_inv_pow_mul_le_one ht0 (n + 1))
  have hL_tend : Filter.Tendsto L Filter.atTop (nhds LInf) :=
    tendsto_prod_Icc_one_sub_prime_inv_pow_mul t
  have hLInf_le : ∀ n, LInf ≤ L n := fun n ↦
    le_of_tendsto hL_tend (Filter.eventually_atTop.mpr ⟨n, fun m hm ↦ hL_anti hm⟩)
  have hinv_le : ∀ n, (L n)⁻¹ ≤ LInf⁻¹ := fun n ↦
    (inv_le_inv₀ (hL_pos n) hLInf_pos).mpr (hLInf_le n)
  have hc_has : ∀ n, HasSum (c n) (L n)⁻¹ := fun n ↦ by
    simpa only [L, Finset.prod_inv_distrib] using hasSum_coeff_prod_Icc_mul_pow (p := p) n ht0 htp
  have hc_tend : ∀ m, Filter.Tendsto (fun n ↦ c n m) Filter.atTop (nhds (cInf m)) := fun m ↦
    (tendsto_coeff_prod_Icc_inv_real (p := p) m).mul tendsto_const_nhds
  have hc_le : ∀ n m, c n m ≤ cInf m := fun n m ↦
    ge_of_tendsto (hc_tend m) (Filter.eventually_atTop.mpr ⟨n, fun k hk ↦
      mul_le_mul_of_nonneg_right (mono_coeff_prod_Icc_inv_real m hk) (pow_nonneg ht0 m)⟩)
  have hcInf_nn : ∀ m, 0 ≤ cInf m := fun m ↦
    le_trans (mul_nonneg (coeff_prod_Icc_inv_nonneg 0 m) (pow_nonneg ht0 m)) (hc_le 0 m)
  have hfin_le : ∀ F : Finset ℕ, ∑ m ∈ F, cInf m ≤ LInf⁻¹ := fun F ↦ by
    have htF : Filter.Tendsto (fun n ↦ ∑ m ∈ F, c n m) Filter.atTop (nhds (∑ m ∈ F, cInf m)) :=
      tendsto_finsetSum F fun m _ ↦ hc_tend m
    refine le_of_tendsto htF (Filter.Eventually.of_forall fun n ↦ ?_)
    calc ∑ m ∈ F, c n m ≤ ∑' m, c n m := (hc_has n).summable.sum_le_tsum F
          (fun m _ ↦ mul_nonneg (coeff_prod_Icc_inv_nonneg n m) (pow_nonneg ht0 m))
      _ = (L n)⁻¹ := (hc_has n).tsum_eq
      _ ≤ LInf⁻¹ := hinv_le n
  have hsum_inf : Summable cInf := summable_of_sum_le hcInf_nn hfin_le
  have hle_tsum : ∑' m, cInf m ≤ LInf⁻¹ := Real.tsum_le_of_sum_le hcInf_nn hfin_le
  have hge_tsum : LInf⁻¹ ≤ ∑' m, cInf m := by
    refine le_of_tendsto (hL_tend.inv₀ hLInf_pos.ne') (Filter.Eventually.of_forall fun n ↦ ?_)
    rw [← (hc_has n).tsum_eq]
    exact (hc_has n).summable.tsum_le_tsum (hc_le n) hsum_inf
  rw [← le_antisymm hle_tsum hge_tsum]
  exact hsum_inf.hasSum

end InfiniteLimit

/-- **Coefficientwise limiting generating identity**: for every step-exponent tuple
$e : \mathrm{Fin}\,k \to \mathbb{N}$,
$\sum_{|\mathbf{G}| < \infty,\, n(\mathbf{G}) = e} |\mathrm{Aut}(\mathbf{G})|^{-1}$ equals the
product of the $e(j)$-th coefficients of `PowerSeries.rescale p⁻¹ (TauCeti.qBinomialSeries p⁻¹ 0)`.
-/
theorem flagWeightInf_sum_stepExp_eq {p : ℕ} [Fact p.Prime] (k : ℕ) (e : Fin k → ℕ)
    [inst : Fintype {x : FlagClass ℤ_[p] k // x.IsFinite ∧ ∀ j, x.stepExp p j = e j}] :
    (∑ x : {x : FlagClass ℤ_[p] k // x.IsFinite ∧ ∀ j, x.stepExp p j = e j},
      (x.1.autCard : ℝ)⁻¹) =
      ∏ j : Fin k, PowerSeries.coeff (e j)
        (PowerSeries.rescale ((p : ℝ)⁻¹) (TauCeti.qBinomialSeries (p : ℝ)⁻¹ 0)) := by
  let N : ℕ := ∑ j : Fin k, e j
  have hrank_le : ∀ x : {x : FlagClass ℤ_[p] k // x.IsFinite ∧ ∀ j, x.stepExp p j = e j},
      x.1.rank p ≤ N := fun x ↦ by
    have hfin_rep : Finite (x.1.rep.obj (Fin.last k)) := by
      have hx : (toFlagClass x.1.rep).IsFinite := by rw [toFlagClass_rep]; exact x.2.1
      exact (FlagClass.isFinite_toFlagClass_iff x.1.rep).mp hx
    have hrank_eq : x.1.rank p = padicRank p (x.1.rep.obj (Fin.last k)) := by
      simpa only [toFlagClass_rep] using FlagClass.rank_toFlagClass p x.1.rep
    have hcard_eq : x.1.objCard (Fin.last k) = Nat.card (x.1.rep.obj (Fin.last k)) := by
      simpa only [toFlagClass_rep] using FlagClass.objCard_toFlagClass x.1.rep (Fin.last k)
    calc x.1.rank p = padicRank p (x.1.rep.obj (Fin.last k)) := hrank_eq
      _ ≤ (Nat.card (x.1.rep.obj (Fin.last k))).factorization p :=
            padicRank_le_factorization (x.1.rep.obj (Fin.last k))
      _ = (x.1.objCard (Fin.last k)).factorization p := by rw [hcard_eq]
      _ = ∑ j : Fin k, x.1.stepExp p j := (FlagClass.sum_stepExp_eq_factorization x.2.1).symm
      _ = N := Finset.sum_congr rfl fun j _ ↦ x.2.2 j
  have hLHS : Filter.Tendsto
      (fun n : ℕ ↦ ∑ x : {x : FlagClass ℤ_[p] k // x.IsFinite ∧ ∀ j, x.stepExp p j = e j},
        (x.1.autCard : ℝ)⁻¹ * (∏ i ∈ Finset.Icc (n - x.1.rank p + 1) n, (1 - (p : ℝ)⁻¹ ^ i)))
      Filter.atTop
      (nhds (∑ x : {x : FlagClass ℤ_[p] k // x.IsFinite ∧ ∀ j, x.stepExp p j = e j},
        (x.1.autCard : ℝ)⁻¹)) := by
    refine tendsto_finsetSum Finset.univ fun x _ ↦ ?_
    simpa only [mul_one] using
      tendsto_const_nhds.mul (tendsto_prod_tail_one_flag (p := p) (x.1.rank p))
  have hRHS : Filter.Tendsto
      (fun n : ℕ ↦ ∏ j : Fin k, PowerSeries.coeff (e j)
        (∏ i ∈ Finset.Icc 1 n, (1 - PowerSeries.C ((p : ℝ)⁻¹ ^ i) * PowerSeries.X)⁻¹))
      Filter.atTop
      (nhds (∏ j : Fin k, PowerSeries.coeff (e j)
        (PowerSeries.rescale ((p : ℝ)⁻¹) (TauCeti.qBinomialSeries (p : ℝ)⁻¹ 0)))) :=
    tendsto_finsetProd Finset.univ fun j _ ↦ tendsto_coeff_prod_Icc_inv_real (e j)
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      (∑ x : {x : FlagClass ℤ_[p] k // x.IsFinite ∧ ∀ j, x.stepExp p j = e j},
        (x.1.autCard : ℝ)⁻¹ * (∏ i ∈ Finset.Icc (n - x.1.rank p + 1) n, (1 - (p : ℝ)⁻¹ ^ i))) =
      ∏ j : Fin k, PowerSeries.coeff (e j)
        (∏ i ∈ Finset.Icc 1 n, (1 - PowerSeries.C ((p : ℝ)⁻¹ ^ i) * PowerSeries.X)⁻¹) := by
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    let _ : Fintype {x : FlagClass ℤ_[p] k //
        x.IsFinite ∧ x.rank p ≤ n ∧ ∀ j, x.stepExp p j = e j} :=
      @Fintype.ofFinite _ (finite_flagClass_rank_le_stepExp_eq n k e)
    let eqv : {x : FlagClass ℤ_[p] k // x.IsFinite ∧ ∀ j, x.stepExp p j = e j} ≃
        {x : FlagClass ℤ_[p] k // x.IsFinite ∧ x.rank p ≤ n ∧ ∀ j, x.stepExp p j = e j} :=
      { toFun := fun x ↦ ⟨x.1, x.2.1, (hrank_le x).trans hn, x.2.2⟩
        invFun := fun x ↦ ⟨x.1, x.2.1, x.2.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← flagWeightFinite_sum_stepExp_eq n k e]
    exact (Equiv.sum_comp eqv fun x ↦ (x.1.autCard : ℝ)⁻¹ *
      (∏ i ∈ Finset.Icc (n - x.1.rank p + 1) n, (1 - (p : ℝ)⁻¹ ^ i)))
  exact tendsto_nhds_unique (hLHS.congr' hev) hRHS

/-- Infinite-product form of `flagWeightInf_sum_stepExp_eq` in `PowerSeries.WithPiTopology`. -/
theorem flagWeightInf_sum_stepExp_eq_tprod {p : ℕ} [Fact p.Prime] (k : ℕ) (e : Fin k → ℕ)
    [Fintype {x : FlagClass ℤ_[p] k // x.IsFinite ∧ ∀ j, x.stepExp p j = e j}] :
    (∑ x : {x : FlagClass ℤ_[p] k // x.IsFinite ∧ ∀ j, x.stepExp p j = e j},
      (x.1.autCard : ℝ)⁻¹) =
      ∏ j : Fin k, PowerSeries.coeff (e j)
        (∏' i : ℕ, (1 - PowerSeries.C ((p : ℝ)⁻¹ ^ (i + 1)) * PowerSeries.X :
          PowerSeries ℝ)⁻¹) := by
  rw [flagWeightInf_sum_stepExp_eq k e,
    (hasProd_rescale_qBinomialSeries_zero_real (p := p)).tprod_eq]

/-- **Corollary 1.4 for $P_{\infty, t}$ (total mass)**: for all
$t_1, \dots, t_k \in [0, p)$, $\sum_{\mathbf{G} \in \mathbf{Fl}_k(\mathbb{Z}_p)}
P_{\infty, (t_1, \dots, t_k)}(\mathbf{G}) = 1$. -/
theorem hasSum_flagWeightInf_one {p : ℕ} [Fact p.Prime] (k : ℕ) {t : Fin k → ℝ}
    (ht0 : ∀ j, 0 ≤ t j) (htp : ∀ j, t j < p) :
    HasSum (flagWeightInf p k t) 1 := by
  let C : ℝ := ∏ j : Fin k, ∏' i : ℕ, (1 - (p : ℝ)⁻¹ ^ (i + 1) * t j)
  have hC_pos : 0 < C := Finset.prod_pos fun j _ ↦
    tprod_one_sub_prime_inv_pow_mul_pos (ht0 j) (htp j)
  have hcoeff_nn : ∀ m : ℕ, 0 ≤ PowerSeries.coeff m
      (PowerSeries.rescale ((p : ℝ)⁻¹) (TauCeti.qBinomialSeries (p : ℝ)⁻¹ 0)) := fun m ↦
    ge_of_tendsto (tendsto_coeff_prod_Icc_inv_real (p := p) m)
      (Filter.Eventually.of_forall fun n ↦ coeff_prod_Icc_inv_nonneg n m)
  have hprod := hasSum_pi_fin_prod_of_nonneg
    (f := fun j m ↦ PowerSeries.coeff m
      (PowerSeries.rescale ((p : ℝ)⁻¹) (TauCeti.qBinomialSeries (p : ℝ)⁻¹ 0)) * t j ^ m)
    (s := fun j ↦ (∏' i : ℕ, (1 - (p : ℝ)⁻¹ ^ (i + 1) * t j))⁻¹)
    (fun j m ↦ mul_nonneg (hcoeff_nn m) (pow_nonneg (ht0 j) m))
    (fun j ↦ hasSum_coeff_rescale_qBinomialSeries_zero_mul_pow (ht0 j) (htp j))
  have hmul : HasSum
      (fun e : Fin k → ℕ ↦ (∏ j : Fin k, PowerSeries.coeff (e j)
        (PowerSeries.rescale ((p : ℝ)⁻¹) (TauCeti.qBinomialSeries (p : ℝ)⁻¹ 0)) * t j ^ e j) * C)
      1 := by
    have hCinv : (∏ j : Fin k, (∏' i : ℕ, (1 - (p : ℝ)⁻¹ ^ (i + 1) * t j))⁻¹) * C = 1 := by
      have hC' : (∏ j : Fin k, (∏' i : ℕ, (1 - (p : ℝ)⁻¹ ^ (i + 1) * t j))⁻¹) = C⁻¹ := by
        simp only [C, Finset.prod_inv_distrib]
      rw [hC', inv_mul_cancel₀ hC_pos.ne']
    simpa only [hCinv] using hprod.mul_right C
  refine (hasSum_flagClass_iff_stepExp (P := fun x ↦ x.IsFinite)
    (fun _ h ↦ h) (fun _ hx ↦ flagWeightInf_eq_zero_of_not hx)
    (flagWeightInf_nonneg k ht0 htp) 1).mpr ?_
  refine hmul.congr_fun fun e ↦ ?_
  let _ : Fintype {x : FlagClass ℤ_[p] k // x.IsFinite ∧ ∀ j, x.stepExp p j = e j} :=
    @Fintype.ofFinite _ (finite_flagClass_stepExp_eq k e)
  rw [Finset.prod_mul_distrib, ← flagWeightInf_sum_stepExp_eq k e, tsum_fintype,
    Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [flagWeightInf_of_isFinite x.2.1, div_eq_mul_inv]
  have hprod_e : ∏ j : Fin k, t j ^ x.1.stepExp p j = ∏ j : Fin k, t j ^ e j :=
    Finset.prod_congr rfl fun j _ ↦ by rw [x.2.2 j]
  rw [hprod_e]
  dsimp only [C]
  ring

/-- **Corollary 1.4 for $P_{\infty, t}$**: `flagMeasureInf p k t` is a
probability measure on $\mathbf{Fl}_k(\mathbb{Z}_p)$ for all $t_1, \dots, t_k \in [0, p)$. -/
theorem isProbabilityMeasure_flagMeasureInf {p : ℕ} [Fact p.Prime] (k : ℕ) {t : Fin k → ℝ}
    (ht0 : ∀ j, 0 ≤ t j) (htp : ∀ j, t j < p) :
    IsProbabilityMeasure (flagMeasureInf p k t) :=
  isProbabilityMeasure_sum_dirac_ofReal (flagWeightInf_nonneg k ht0 htp)
    (hasSum_flagWeightInf_one k ht0 htp)

/-- The **$p$-adic flag Cohen--Lenstra generating series** in
$\mathbb{C}[\![t_1, \dots, t_k]\!]$, whose $t_1^{e(0)} \cdots t_k^{e(k-1)}$ coefficient is
$\sum_{\mathbf{G} \in \mathbf{Fl}_k(\mathbb{Z}_p),\, |G_k| < \infty,\, n(\mathbf{G}) = e}
|\mathrm{Aut}(\mathbf{G})|^{-1}$. -/
noncomputable def flagCohenLenstraSeriesPadic (p : ℕ) [Fact p.Prime] (k : ℕ) :
    MvPowerSeries (Fin k) ℂ :=
  fun e ↦
    let _ : Fintype {x : FlagClass ℤ_[p] k // x.IsFinite ∧ ∀ j, x.stepExp p j = e j} :=
      @Fintype.ofFinite _ (finite_flagClass_stepExp_eq (p := p) k (fun j ↦ e j))
    ∑ x : {x : FlagClass ℤ_[p] k // x.IsFinite ∧ ∀ j, x.stepExp p j = e j},
      ((x.1.autCard : ℂ)⁻¹)

/-- Explicit coefficient formula for `flagCohenLenstraSeriesPadic`. -/
theorem flagCohenLenstraSeriesPadic_coeff_eq_sum (p : ℕ) [Fact p.Prime] (k : ℕ) (e : Fin k →₀ ℕ)
    [inst : Fintype {x : FlagClass ℤ_[p] k // x.IsFinite ∧ ∀ j, x.stepExp p j = e j}] :
    MvPowerSeries.coeff e (flagCohenLenstraSeriesPadic p k) =
      ∑ x : {x : FlagClass ℤ_[p] k // x.IsFinite ∧ ∀ j, x.stepExp p j = e j},
        ((x.1.autCard : ℂ)⁻¹) := by
  change (let _ := @Fintype.ofFinite _ (finite_flagClass_stepExp_eq (p := p) k (fun j ↦ e j));
      ∑ x : {x : FlagClass ℤ_[p] k // x.IsFinite ∧ ∀ j, x.stepExp p j = e j},
        ((x.1.autCard : ℂ)⁻¹)) = _
  dsimp only
  rw [Subsingleton.elim
    (@Fintype.ofFinite _ (finite_flagClass_stepExp_eq (p := p) k (fun j ↦ e j))) inst]

/-- **Equation (1.8) (infinite-sum form)**: formal multivariate
generating-series identity over $\mathbb{C}[\![t_1, \dots, t_k]\!]$ under
`MvPowerSeries.WithPiTopology`:
$$\mathrm{flagCohenLenstraSeriesPadic}_{p, k} =
\sum_{\substack{\mathbf{G} \in \mathbf{Fl}_k(\mathbb{Z}_p) \\ |G_k| < \infty}}
|\mathrm{Aut}(\mathbf{G})|^{-1} \prod_{j=1}^k t_j^{n_j(\mathbf{G})}.$$ -/
theorem flagCohenLenstraSeriesPadic_eq_tsum (p : ℕ) [Fact p.Prime] (k : ℕ) :
    flagCohenLenstraSeriesPadic p k =
      ∑' x : {x : FlagClass ℤ_[p] k // x.IsFinite},
        ((x.1.autCard : ℂ)⁻¹) •
          ∏ j : Fin k, (MvPowerSeries.X j : MvPowerSeries (Fin k) ℂ) ^ x.1.stepExp p j := by
  classical
  refine (HasSum.tsum_eq ?_).symm
  rw [MvPowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro e
  have hcoeff : ∀ x : {x : FlagClass ℤ_[p] k // x.IsFinite},
      MvPowerSeries.coeff e
        (((x.1.autCard : ℂ)⁻¹) •
          ∏ j : Fin k, (MvPowerSeries.X j : MvPowerSeries (Fin k) ℂ) ^ x.1.stepExp p j) =
        if ∀ j : Fin k, x.1.stepExp p j = e j then (x.1.autCard : ℂ)⁻¹ else 0 := by
    intro x
    have hexp : (e = ∑ j : Fin k, Finsupp.single j (x.1.stepExp p j)) ↔
        (∀ j : Fin k, x.1.stepExp p j = e j) := by
      rw [Finsupp.ext_iff]
      refine forall_congr' fun j ↦ ?_
      rw [Finset.sum_apply', Finset.sum_eq_single j
        (fun j' _ hj' ↦ Finsupp.single_eq_of_ne hj'.symm)
        (fun hj ↦ (hj (Finset.mem_univ j)).elim), Finsupp.single_eq_same, eq_comm]
    simp only [MvPowerSeries.coeff_smul, MvPowerSeries.X_pow_eq, MvPowerSeries.prod_monomial,
      Finset.prod_const_one, MvPowerSeries.coeff_monomial, hexp, mul_ite, mul_one, mul_zero]
  let ι : {x : FlagClass ℤ_[p] k // x.IsFinite ∧ ∀ j, x.stepExp p j = e j} →
      {x : FlagClass ℤ_[p] k // x.IsFinite} := fun x ↦ ⟨x.1, x.2.1⟩
  have hι : Function.Injective ι := fun a b h ↦ Subtype.ext (congrArg (fun z ↦ z.1) h)
  have houtside : ∀ x : {x : FlagClass ℤ_[p] k // x.IsFinite}, x ∉ Set.range ι →
      MvPowerSeries.coeff e
        (((x.1.autCard : ℂ)⁻¹) •
          ∏ j : Fin k, (MvPowerSeries.X j : MvPowerSeries (Fin k) ℂ) ^ x.1.stepExp p j) = 0 := by
    intro x hx
    rw [hcoeff x, ite_eq_right]
    intro hstep
    exact hx ⟨⟨x.1, x.2, hstep⟩, rfl⟩
  let _ : Fintype {x : FlagClass ℤ_[p] k // x.IsFinite ∧ ∀ j, x.stepExp p j = e j} :=
    @Fintype.ofFinite _ (finite_flagClass_stepExp_eq (p := p) k (fun j ↦ e j))
  have hfin : HasSum
      (fun y : {x : FlagClass ℤ_[p] k // x.IsFinite ∧ ∀ j, x.stepExp p j = e j} ↦
        MvPowerSeries.coeff e
          (((y.1.autCard : ℂ)⁻¹) •
            ∏ j : Fin k, (MvPowerSeries.X j : MvPowerSeries (Fin k) ℂ) ^ y.1.stepExp p j))
      (MvPowerSeries.coeff e (flagCohenLenstraSeriesPadic p k)) := by
    rw [flagCohenLenstraSeriesPadic_coeff_eq_sum p k e]
    refine (hasSum_fintype _).congr_fun fun y ↦ ?_
    rw [hcoeff ⟨y.1, y.2.1⟩, ite_eq_left y.2.2]
  exact (hι.hasSum_iff houtside).mp hfin

/-- **Equation (1.8)**: formal multivariate generating-series identity over
$\mathbb{C}[\![t_1, \dots, t_k]\!]$ under `MvPowerSeries.WithPiTopology`:
$$\sum_{\substack{\mathbf{G} \in \mathbf{Fl}_k(\mathbb{Z}_p) \\ |G_k| < \infty}}
\frac{\prod_{j=1}^k t_j^{n_j(\mathbf{G})}}{|\mathrm{Aut}(\mathbf{G})|} =
\prod_{j=1}^k \prod_{i=1}^\infty \frac{1}{1 - p^{-i} t_j}.$$ -/
theorem flagCohenLenstraSeriesPadic_eq_tprod (p : ℕ) [Fact p.Prime] (k : ℕ) :
    flagCohenLenstraSeriesPadic p k =
      ∏ j : Fin k, ∏' i : ℕ,
        (1 - MvPowerSeries.C ((p : ℂ)⁻¹ ^ (i + 1)) * MvPowerSeries.X j :
          MvPowerSeries (Fin k) ℂ)⁻¹ := by
  let S_Q : MvPowerSeries (Fin k) ℚ := fun e : Fin k →₀ ℕ ↦
    (Nat.card {M : Matrix (Fin (∑ j, e j)) (Fin (∑ j, e j)) (ZMod p) //
        M.BlockTriangular (OrderDual.toDual ∘ Matrix.blockOf e) ∧ IsNilpotent M} : ℚ) /
      Nat.card {M : Matrix (Fin (∑ j, e j)) (Fin (∑ j, e j)) (ZMod p) //
        M.BlockTriangular (OrderDual.toDual ∘ Matrix.blockOf e) ∧ IsUnit M}
  have hcont : Continuous (MvPowerSeries.map (σ := Fin k) (Rat.castHom ℂ)) :=
    continuous_pi fun e ↦
      (Complex.continuous_ofReal.comp Rat.continuous_coe_real).comp (continuous_apply e)
  have hfactor : ∀ j : Fin k,
      MvPowerSeries.map (Rat.castHom ℂ)
          (PowerSeries.subst (MvPowerSeries.X j)
            (PowerSeries.mk fun m ↦
              (Nat.card {M : Matrix (Fin m) (Fin m) (ZMod p) // IsNilpotent M} : ℚ) /
                Nat.card (GL (Fin m) (ZMod p)))) =
        ∏' i : ℕ, (1 - MvPowerSeries.C ((p : ℂ)⁻¹ ^ (i + 1)) * MvPowerSeries.X j :
          MvPowerSeries (Fin k) ℂ)⁻¹ := fun j ↦ by
    have hpQ := Matrix.hasProd_mvPowerSeries_inv_one_sub_C_mul_X (k := k) j (ZMod p)
    have hpC := hpQ.map (MvPowerSeries.map (Rat.castHom ℂ)) hcont
    have hterm : ∀ i : ℕ,
        (1 - MvPowerSeries.C ((p : ℂ)⁻¹ ^ (i + 1)) * MvPowerSeries.X j :
          MvPowerSeries (Fin k) ℂ)⁻¹ =
        (MvPowerSeries.map (Rat.castHom ℂ) ∘ fun i ↦
          (1 - MvPowerSeries.C ((Fintype.card (ZMod p) : ℚ)⁻¹ ^ (i + 1)) * MvPowerSeries.X j :
            MvPowerSeries (Fin k) ℚ)⁻¹) i := fun i ↦ by
      symm
      change MvPowerSeries.map (Rat.castHom ℂ)
          ((1 - MvPowerSeries.C ((Fintype.card (ZMod p) : ℚ)⁻¹ ^ (i + 1)) * MvPowerSeries.X j :
            MvPowerSeries (Fin k) ℚ)⁻¹) = _
      refine (MvPowerSeries.eq_inv_iff_mul_eq_one (by simp)).mpr ?_
      have h1 := congrArg (MvPowerSeries.map (Rat.castHom ℂ))
        (MvPowerSeries.inv_mul_cancel
          (1 - MvPowerSeries.C ((Fintype.card (ZMod p) : ℚ)⁻¹ ^ (i + 1)) * MvPowerSeries.X j :
            MvPowerSeries (Fin k) ℚ) (by simp))
      simpa only [map_mul, map_sub, map_one, MvPowerSeries.map_C, MvPowerSeries.map_X, map_pow,
        ZMod.card, Rat.coe_castHom, Rat.cast_inv, Rat.cast_natCast] using h1
    exact (hpC.congr_fun hterm).tprod_eq.symm
  have hmap_eq : MvPowerSeries.map (Rat.castHom ℂ) S_Q =
      ∏ j : Fin k, ∏' i : ℕ,
        (1 - MvPowerSeries.C ((p : ℂ)⁻¹ ^ (i + 1)) * MvPowerSeries.X j :
          MvPowerSeries (Fin k) ℂ)⁻¹ := by
    rw [show S_Q = _ from Matrix.mvPowerSeries_blockLower_isNilpotent_div_isUnit_eq_prod_subst
      k (ZMod p), map_prod]
    exact Finset.prod_congr rfl fun j _ ↦ hfactor j
  rw [← hmap_eq]
  ext e
  let _ : Fintype {x : FlagClass ℤ_[p] k // x.IsFinite ∧ ∀ j, x.stepExp p j = e j} :=
    @Fintype.ofFinite _ (finite_flagClass_stepExp_eq k (fun j ↦ e j))
  rw [flagCohenLenstraSeriesPadic_coeff_eq_sum p k e, MvPowerSeries.coeff_map]
  change (∑ x : {x : FlagClass ℤ_[p] k // x.IsFinite ∧ ∀ j, x.stepExp p j = e j},
      ((x.1.autCard : ℂ)⁻¹)) = ((S_Q e : ℚ) : ℂ)
  have hSQ_e : S_Q e = ∏ j : Fin k, PowerSeries.coeff (e j)
      (PowerSeries.rescale ((p : ℚ)⁻¹) (TauCeti.qBinomialSeries (p : ℚ)⁻¹ 0)) := by
    dsimp only [S_Q]
    rw [Matrix.natCard_blockLowerTriangular_isNilpotent_div_isUnit (F := ZMod p) e]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hps := congrArg (PowerSeries.coeff (e j))
      (Matrix.powerSeries_card_isNilpotent_div_card_GL (ZMod p))
    simpa only [PowerSeries.coeff_mk, ZMod.card] using hps
  have hreal : (∑ x : {x : FlagClass ℤ_[p] k // x.IsFinite ∧ ∀ j, x.stepExp p j = e j},
      ((x.1.autCard : ℝ)⁻¹)) = ((S_Q e : ℚ) : ℝ) := by
    rw [flagWeightInf_sum_stepExp_eq k (fun j ↦ e j), hSQ_e, Rat.cast_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← map_ratCast_rescale_qBinomialSeries_zero, PowerSeries.coeff_map]
    rfl
  calc (∑ x : {x : FlagClass ℤ_[p] k // x.IsFinite ∧ ∀ j, x.stepExp p j = e j},
          ((x.1.autCard : ℂ)⁻¹))
      = Complex.ofReal (∑ x : {x : FlagClass ℤ_[p] k // x.IsFinite ∧ ∀ j, x.stepExp p j = e j},
          ((x.1.autCard : ℝ)⁻¹)) := by push_cast; rfl
    _ = Complex.ofReal ((S_Q e : ℚ) : ℝ) := congrArg Complex.ofReal hreal
    _ = ((S_Q e : ℚ) : ℂ) := by simp

end Papers.arxiv_2403_09909
