module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyeon Kim, Joonhun Lee, Namhoon Cho,
   Sungjun Han, Wooseop Hwang, "Generalized Gaussian Temporal Difference Error for
   Uncertainty-aware Reinforcement Learning", arXiv:2408.02295 (v4),
   https://arxiv.org/abs/2408.02295. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.EmpiricalBernstein
public import PaperLib.Probability.MonteCarlo.Multilevel.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2408_02295.GeneralizedGaussian

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Probability.Independence.Integration

/-!
# Sample Variance Fourth-Moment Identity, MSE-Best Shrinkage, and Relative Efficiency

Formalizes Remark 1 (`\label{rem:tail-variance}`), Proposition 1 (`\label{pro:mbbe}`), and
Appendix C.3 (`\label{apdx:proof:mbbe}`) of `arXiv:2408.02295v4` on canonical upstream carriers
`ProbabilityTheory.sampleMean`, `ProbabilityTheory.unbiasedSampleVariance`,
`ProbabilityTheory.integral_unbiasedSampleVariance_eq_variance`, and
`ProbabilityTheory.meanSquaredError`.

## Main declarations

* `popExcessKurtosis`, `mbbeMultiplier`, `mbbeRelEff`: population excess kurtosis $\kappa$,
  MSE-optimal multiplier $c^*$, and relative efficiency $\mathrm{RE}_n$.
* `variance_unbiasedSampleVar_unnormalized`, `variance_unbiasedSampleVar`: fourth-moment variance
  identities for $S^2$ over any finite sample index type `ι` with `2 ≤ Fintype.card ι`.
* `variance_unbiasedSampleVar_eq_gaussian_benchmark`,
  `two_mul_sq_div_sub_one_lt_variance_unbiasedSampleVar`,
  `variance_unbiasedSampleVar_lt_of_kurtosis_lt`: Remark 1 (`rem:tail-variance`).
* `neg_two_le_popExcessKurtosis`, `mbbeDenom_pos`, `mbbeRelEff_gt_one`, `mbbeMultiplier_mem_Ioo`,
  `estimatorMSE_const_mul`, `mbbe_optimal_c`, `mbbe_relative_efficiency`: Proposition 1.
* `ggd_sampleVariance_mbbe`, `mbbeMultiplier_gaussian`, `mbbeRelEff_gaussian`,
  `variance_unbiasedSampleVar_gaussian`, `mbbeMultiplier_laplace`, `mbbeRelEff_laplace`,
  `variance_unbiasedSampleVar_laplace`: GGD joint non-vacuity and Gaussian/Laplace formulas.

## Source correspondence

`main.tex` (`arXiv:2408.02295v4`), Remark 1, Proposition 1, and
Appendix C.3.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2408_02295

/-! ### Definitions and Basic Properties -/

/-- Population excess kurtosis $\kappa(Y) = \mu_4(Y) / \sigma^4(Y) - 3$. -/
@[expose] def popExcessKurtosis {Ω : Type*} [MeasurableSpace Ω] (Y : Ω → ℝ) (P : Measure Ω) :
    ℝ :=
  ProbabilityTheory.centralMoment Y 4 P / ProbabilityTheory.variance Y P ^ 2 - 3

lemma popExcessKurtosis_def {Ω : Type*} [MeasurableSpace Ω] (Y : Ω → ℝ) (P : Measure Ω) :
    popExcessKurtosis Y P =
      ProbabilityTheory.centralMoment Y 4 P / ProbabilityTheory.variance Y P ^ 2 - 3 := rfl

/-- MSE-optimal shrinkage multiplier $c^*(n, \kappa) = (\kappa/n + (n+1)/(n-1))^{-1}$. -/
@[expose] def mbbeMultiplier (n : ℕ) (κ : ℝ) : ℝ :=
  (κ / n + ((n : ℝ) + 1) / ((n : ℝ) - 1))⁻¹

lemma mbbeMultiplier_def (n : ℕ) (κ : ℝ) :
    mbbeMultiplier n κ = (κ / n + ((n : ℝ) + 1) / ((n : ℝ) - 1))⁻¹ := rfl

/-- Relative efficiency $\mathrm{RE}_n = 1 + \kappa / n + 2 / (n - 1)$. -/
@[expose] def mbbeRelEff (n : ℕ) (κ : ℝ) : ℝ := 1 + κ / n + 2 / ((n : ℝ) - 1)

lemma mbbeRelEff_def (n : ℕ) (κ : ℝ) : mbbeRelEff n κ = 1 + κ / n + 2 / ((n : ℝ) - 1) := rfl

/-! ### Private Algebraic, Measure-Theoretic, and Independence Helpers -/

private lemma nat_ne_zero_of_two_le {n : ℕ} (hn : 2 ≤ n) : (n : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (by omega)

private lemma sub_one_pos_of_two_le {n : ℕ} (hn : 2 ≤ n) : (0 : ℝ) < (n : ℝ) - 1 := by
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

private lemma memLp_mul_two_of_memLp_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 4 P) (hg : MemLp g 4 P) : MemLp (fun ω ↦ f ω * g ω) 2 P :=
  MemLp.fun_mul hf hg (hpqr := ⟨by
    rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp),
      ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]⟩)

private lemma memLp_sum_fn {Ω κ : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℝ≥0∞}
    (s : Finset κ) {f : κ → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) p P) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) p P := by
  have h := memLp_finsetSum' s hf; simpa only [Finset.sum_fn] using h

/-- `fun ω ↦ ProbabilityTheory.unbiasedSampleVariance (fun i ↦ X i ω)` lies in $L^2(P)$ whenever
each coordinate lies in $L^4(P)$. -/
theorem memLp_unbiasedSampleVar {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    {X : ι → Ω → ℝ} (hX : ∀ i, MemLp (X i) 4 P) :
    MemLp (fun ω ↦ ProbabilityTheory.unbiasedSampleVariance (fun i ↦ X i ω)) 2 P := by
  have hEq : (fun ω ↦ ProbabilityTheory.sampleMean (fun i ↦ X i ω)) =
      fun ω ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, X i ω := by
    ext ω; simp [ProbabilityTheory.sampleMean_apply, div_eq_mul_inv, mul_comm]
  have hmean : MemLp (fun ω ↦ ProbabilityTheory.sampleMean (fun i ↦ X i ω)) 4 P := by
    simpa only [hEq] using
      (memLp_sum_fn Finset.univ fun i _ ↦ hX i).const_mul (Fintype.card ι : ℝ)⁻¹
  have hsum :
      MemLp (fun ω ↦ ∑ i : ι, (X i ω - ProbabilityTheory.sampleMean (fun j ↦ X j ω)) ^ 2) 2 P :=
    memLp_sum_fn Finset.univ fun i _ ↦ by
      have hsub : MemLp (fun ω ↦ X i ω - ProbabilityTheory.sampleMean (fun j ↦ X j ω)) 4 P :=
        (hX i).sub hmean
      simpa only [sq] using memLp_mul_two_of_memLp_four hsub hsub
  simpa only [ProbabilityTheory.unbiasedSampleVariance_def, div_eq_mul_inv] using
    hsum.mul_const ((Fintype.card ι : ℝ) - 1)⁻¹

/-- Constant-shift invariance of `popExcessKurtosis`. -/
@[simp] theorem popExcessKurtosis_sub_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : Integrable Y P) (c : ℝ) :
    popExcessKurtosis (fun ω ↦ Y ω - c) P = popExcessKurtosis Y P := by
  have hcm : ProbabilityTheory.centralMoment (fun ω ↦ Y ω - c) 4 P =
      ProbabilityTheory.centralMoment Y 4 P := by
    dsimp only [ProbabilityTheory.centralMoment]
    rw [integral_sub hY (integrable_const c), integral_const, probReal_univ, one_smul]
    exact integral_congr_ae (.of_forall fun ω ↦ by
      simp only [Pi.pow_apply, Pi.sub_apply]; ring_nf)
  rw [popExcessKurtosis_def, hcm,
    ProbabilityTheory.variance_sub_const hY.aestronglyMeasurable c, popExcessKurtosis_def]

/-- Equality of `popExcessKurtosis` for identically distributed random variables. -/
theorem popExcessKurtosis_identDistrib {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'} {Y : Ω → ℝ} {Z : Ω' → ℝ}
    (h : ProbabilityTheory.IdentDistrib Y Z P Q) :
    popExcessKurtosis Y P = popExcessKurtosis Z Q := by
  have hcm : ProbabilityTheory.centralMoment Y 4 P = ProbabilityTheory.centralMoment Z 4 Q := by
    dsimp only [ProbabilityTheory.centralMoment]
    rw [h.integral_eq]; exact ((h.sub_const (∫ ω, Z ω ∂Q)).pow (n := 4)).integral_eq
  rw [popExcessKurtosis_def, hcm, h.variance_eq, popExcessKurtosis_def]

private def strictUpperPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦ p.1 < p.2

private lemma sum_prod_fin_eq {n : ℕ} (f : Fin n → Fin n → ℝ) (hsym : ∀ i j, f j i = f i j) :
    (∑ p : Fin n × Fin n, f p.1 p.2) =
      ∑ i : Fin n, f i i + 2 * ∑ p ∈ strictUpperPairs n, f p.1 p.2 := by
  classical
  let d : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 = p.2
  let u := strictUpperPairs n
  let l : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.2 < p.1
  have hpart : (Finset.univ : Finset (Fin n × Fin n)) = d ∪ (u ∪ l) := by
    ext p; simp only [d, u, l, strictUpperPairs, Finset.mem_univ, Finset.mem_union,
      Finset.mem_filter, true_and, true_iff]
    rcases lt_trichotomy p.1 p.2 with h | h | h <;> tauto
  have hd1 : Disjoint d (u ∪ l) := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
    simp only [d, u, l, strictUpperPairs, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union] at h1 h2; rcases h2 with h | h <;> exact absurd h1 (by omega)
  have hd2 : Disjoint u l := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
    simp only [u, l, strictUpperPairs, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  have hdiag : ∑ p ∈ d, f p.1 p.2 = ∑ i : Fin n, f i i := by
    have heq : d = Finset.univ.map ⟨fun i ↦ (i, i), fun _ _ h ↦ (Prod.mk.inj h).1⟩ := by
      ext p; simp only [d, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun h ↦ ⟨p.1, Prod.ext rfl h⟩, fun ⟨i, hi⟩ ↦ by cases hi; rfl⟩
    rw [heq, Finset.sum_map]; rfl
  have hlow : ∑ p ∈ l, f p.1 p.2 = ∑ p ∈ u, f p.1 p.2 := by
    have heq : l = u.map ⟨Prod.swap, Prod.swap_injective⟩ := by
      ext p; simp only [l, u, strictUpperPairs, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_map, Function.Embedding.coeFn_mk]
      exact ⟨fun h ↦ ⟨p.swap, h, Prod.swap_swap p⟩, fun ⟨q, hq, hqp⟩ ↦ by cases hqp; exact hq⟩
    rw [heq, Finset.sum_map]; exact Finset.sum_congr rfl fun p _ ↦ hsym p.1 p.2
  change (∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)), f p.1 p.2) = _
  rw [hpart, Finset.sum_union hd1, Finset.sum_union hd2, hdiag, hlow]; ring

private lemma two_mul_card_strictUpperPairs (n : ℕ) :
    2 * ((strictUpperPairs n).card : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
  have h := sum_prod_fin_eq (n := n) (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Nat.cast_mul] at h
  linarith

private lemma scaled_sampleVar_decomp {n : ℕ} (hn : n ≠ 0) (y : Fin n → ℝ) :
    (∑ i : Fin n, (y i - (∑ j : Fin n, y j) / n) ^ 2) =
      (((n : ℝ) - 1) / n) * (∑ i : Fin n, y i ^ 2) -
        (2 / (n : ℝ)) * ∑ p ∈ strictUpperPairs n, y p.1 * y p.2 := by
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hexp : ∀ i : Fin n, (y i - (∑ j : Fin n, y j) / n) ^ 2 =
      y i ^ 2 - 2 * ((∑ j : Fin n, y j) / n) * y i + ((∑ j : Fin n, y j) / n) ^ 2 :=
    fun _ ↦ by ring
  have hmean : ∑ i : Fin n, (y i - (∑ j : Fin n, y j) / n) ^ 2 =
      ∑ i : Fin n, y i ^ 2 - (∑ j : Fin n, y j) ^ 2 / n := by
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hne]; ring
  have hsq : (∑ i : Fin n, y i) ^ 2 =
      ∑ i : Fin n, y i ^ 2 + 2 * ∑ p ∈ strictUpperPairs n, y p.1 * y p.2 := by
    have h := sum_prod_fin_eq (fun i j ↦ y i * y j) (fun _ _ ↦ mul_comm _ _)
    rw [sq, Fintype.sum_mul_sum, ← Fintype.sum_prod_type', h]; simp_rw [sq]
  rw [hmean, hsq]; field_simp [hne]; ring

private lemma integral_pair_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {Y : Fin n → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun Y P) (hYm : ∀ i, AEMeasurable (Y i) P)
    (hYint0 : ∀ i, ∫ ω, Y i ω ∂P = 0) {p : Fin n × Fin n} (hp : p ∈ strictUpperPairs n) :
    ∫ ω, Y p.1 ω * Y p.2 ω ∂P = 0 := by
  rw [(hindep.indepFun (Finset.mem_filter.mp hp).2.ne).integral_fun_mul_eq_mul_integral
    (hYm p.1).aestronglyMeasurable (hYm p.2).aestronglyMeasurable, hYint0 p.1, zero_mul]

private lemma integral_isolated_mul_three_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {Y : Fin n → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun Y P) (hYm : ∀ i, AEMeasurable (Y i) P)
    (hYint0 : ∀ i, ∫ ω, Y i ω ∂P = 0)
    {a b c d : Fin n} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) :
    ∫ ω, Y a ω * (Y b ω * Y c ω * Y d ω) ∂P = 0 := by
  let S : Finset (Fin n) := {a}; let T : Finset (Fin n) := {b, c, d}
  have hdisj : Disjoint S T := Finset.disjoint_left.mpr fun x hxS hxT ↦ by
    simp only [S, Finset.mem_singleton] at hxS; subst hxS
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hxT
    rcases hxT with rfl | rfl | rfl <;> contradiction
  have hg : Measurable fun w : T → ℝ ↦
      w ⟨b, by simp [T]⟩ * w ⟨c, by simp [T]⟩ * w ⟨d, by simp [T]⟩ :=
    ((measurable_pi_apply (⟨b, by simp [T]⟩ : T)).mul
      (measurable_pi_apply (⟨c, by simp [T]⟩ : T))).mul
      (measurable_pi_apply (⟨d, by simp [T]⟩ : T))
  have hind' : ProbabilityTheory.IndepFun (Y a) (fun ω ↦ Y b ω * Y c ω * Y d ω) P := by
    simpa only [Function.comp_def] using (hindep.indepFun_finset₀ S T hdisj hYm).comp
      (measurable_pi_apply (⟨a, Finset.mem_singleton_self a⟩ : S)) hg
  rw [hind'.integral_fun_mul_eq_mul_integral (hYm a).aestronglyMeasurable
    (((hYm b).mul (hYm c)).mul (hYm d)).aestronglyMeasurable, hYint0 a, zero_mul]

private lemma integral_distinct_pairs_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {Y : Fin n → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun Y P) (hYm : ∀ i, AEMeasurable (Y i) P)
    (hYint0 : ∀ i, ∫ ω, Y i ω ∂P = 0)
    {p q : Fin n × Fin n} (hp : p ∈ strictUpperPairs n) (hq : q ∈ strictUpperPairs n)
    (hpq : p ≠ q) : ∫ ω, (Y p.1 ω * Y p.2 ω) * (Y q.1 ω * Y q.2 ω) ∂P = 0 := by
  have hp12 : p.1 < p.2 := (Finset.mem_filter.mp hp).2
  have hq12 : q.1 < q.2 := (Finset.mem_filter.mp hq).2
  have hmul : ∀ {x y z w : Fin n}, x ≠ y → x ≠ z → x ≠ w →
      (∀ ω, (Y p.1 ω * Y p.2 ω) * (Y q.1 ω * Y q.2 ω) = Y x ω * (Y y ω * Y z ω * Y w ω)) →
      ∫ ω, (Y p.1 ω * Y p.2 ω) * (Y q.1 ω * Y q.2 ω) ∂P = 0 := fun hxy hxz hxw heq ↦ by
    simp_rw [heq]; exact integral_isolated_mul_three_eq_zero hindep hYm hYint0 hxy hxz hxw
  by_cases h1 : p.1 ≠ q.1 ∧ p.1 ≠ q.2
  · exact hmul hp12.ne h1.1 h1.2 fun _ ↦ by ring
  · by_cases h11 : p.1 = q.1
    · exact hmul hp12.ne' (h11 ▸ hp12.ne') (fun h22 ↦ hpq (Prod.ext h11 h22)) fun _ ↦ by ring
    · have h12 : p.1 = q.2 := by push Not at h1; exact h1 h11
      exact hmul (h12 ▸ hq12).ne (hq12.trans (h12 ▸ hp12)).ne hq12.ne fun _ ↦ by ring

private lemma integral_sq_mul_pair_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {Y : Fin n → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun Y P) (hYm : ∀ i, AEMeasurable (Y i) P)
    (hYint0 : ∀ i, ∫ ω, Y i ω ∂P = 0)
    (i : Fin n) {p : Fin n × Fin n} (hp : p ∈ strictUpperPairs n) :
    ∫ ω, Y i ω ^ 2 * (Y p.1 ω * Y p.2 ω) ∂P = 0 := by
  have hp12 : p.1 < p.2 := (Finset.mem_filter.mp hp).2
  have hcube : ∀ {a b : Fin n}, a ≠ b → ∫ ω, Y a ω ^ 3 * Y b ω ∂P = 0 := fun {a b} hab ↦ by
    have h := ((hindep.indepFun hab).comp (measurable_id.pow_const 3)
      measurable_id).integral_fun_mul_eq_mul_integral
      ((hYm a).pow_const 3).aestronglyMeasurable (hYm b).aestronglyMeasurable
    dsimp only [Function.comp_def, id_eq] at h; rw [h, hYint0 b, mul_zero]
  by_cases hi1 : i = p.1
  · rw [hi1, show (fun ω ↦ Y p.1 ω ^ 2 * (Y p.1 ω * Y p.2 ω)) =
      fun ω ↦ Y p.1 ω ^ 3 * Y p.2 ω from funext fun _ ↦ by ring]; exact hcube hp12.ne
  · by_cases hi2 : i = p.2
    · rw [hi2, show (fun ω ↦ Y p.2 ω ^ 2 * (Y p.1 ω * Y p.2 ω)) =
        fun ω ↦ Y p.2 ω ^ 3 * Y p.1 ω from funext fun _ ↦ by ring]; exact hcube hp12.ne'
    · have h := ((hindep.indepFun_mul_right₀ hYm i p.1 p.2 hi1 hi2).comp
        (measurable_id.pow_const 2) measurable_id).integral_fun_mul_eq_mul_integral
        ((hYm i).pow_const 2).aestronglyMeasurable ((hYm p.1).mul (hYm p.2)).aestronglyMeasurable
      dsimp only [Function.comp_def, id_eq, Pi.mul_apply] at h
      rw [h, integral_pair_eq_zero hindep hYm hYint0 hp, mul_zero]

private lemma var_sum_sq_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {Y : Fin n → Ω → ℝ} {σSq μ₄ : ℝ}
    (hindepY : ProbabilityTheory.iIndepFun Y P) (hYi4 : ∀ i, MemLp (Y i) 4 P)
    (hYi_sq : ∀ i, ∫ ω, Y i ω ^ 2 ∂P = σSq) (hYi_four : ∀ i, ∫ ω, Y i ω ^ 4 ∂P = μ₄) :
    ProbabilityTheory.variance (fun ω ↦ ∑ i : Fin n, Y i ω ^ 2) P = (n : ℝ) * (μ₄ - σSq ^ 2) :=
  by
  have hsq2 : ∀ i, MemLp (fun ω ↦ Y i ω ^ 2) 2 P := fun i ↦ by
    simpa only [sq] using memLp_mul_two_of_memLp_four (hYi4 i) (hYi4 i)
  have hsum : ProbabilityTheory.variance (fun ω ↦ ∑ i : Fin n, Y i ω ^ 2) P =
      ∑ i : Fin n, ProbabilityTheory.variance (fun ω ↦ Y i ω ^ 2) P := by
    rw [show (fun ω ↦ ∑ i : Fin n, Y i ω ^ 2) = ∑ i : Fin n, fun ω ↦ Y i ω ^ 2 from
      funext fun _ ↦ by simp]
    exact ProbabilityTheory.IndepFun.variance_sum (fun i _ ↦ hsq2 i) fun i _ j _ hij ↦
      (hindepY.indepFun hij).comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  rw [hsum, Finset.sum_congr rfl fun i _ ↦ by
    rw [ProbabilityTheory.variance_eq_sub (hsq2 i),
      show ((fun ω ↦ Y i ω ^ 2) ^ 2) = fun ω ↦ Y i ω ^ 4 from funext fun _ ↦ by simp; ring,
      hYi_four i, hYi_sq i],
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma var_sum_upper_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {Y : Fin n → Ω → ℝ} {σSq : ℝ}
    (hindepY : ProbabilityTheory.iIndepFun Y P) (hYi4 : ∀ i, MemLp (Y i) 4 P)
    (hYint0 : ∀ i, ∫ ω, Y i ω ∂P = 0) (hYi_sq : ∀ i, ∫ ω, Y i ω ^ 2 ∂P = σSq) :
    ProbabilityTheory.variance (fun ω ↦ ∑ p ∈ strictUpperPairs n, Y p.1 ω * Y p.2 ω) P =
      (strictUpperPairs n).card * σSq ^ 2 := by
  have hYm : ∀ i, AEMeasurable (Y i) P := fun i ↦ (hYi4 i).aemeasurable
  have hW2 : ∀ p : Fin n × Fin n, MemLp (fun ω ↦ Y p.1 ω * Y p.2 ω) 2 P :=
    fun p ↦ memLp_mul_two_of_memLp_four (hYi4 p.1) (hYi4 p.2)
  have hcov0 : ∀ p ∈ strictUpperPairs n, ∀ q ∈ strictUpperPairs n, p ≠ q →
      cov[fun ω ↦ Y p.1 ω * Y p.2 ω, fun ω ↦ Y q.1 ω * Y q.2 ω; P] = 0 :=
    fun p hp q hq hpq ↦ by
      rw [ProbabilityTheory.covariance_eq_sub (hW2 p) (hW2 q),
        integral_pair_eq_zero hindepY hYm hYint0 hp, zero_mul, sub_zero]
      exact integral_distinct_pairs_eq_zero hindepY hYm hYint0 hp hq hpq
  have hterm : ∀ p ∈ strictUpperPairs n,
      ProbabilityTheory.variance (fun ω ↦ Y p.1 ω * Y p.2 ω) P = σSq ^ 2 := fun p hp ↦ by
    rw [ProbabilityTheory.variance_eq_sub (hW2 p),
      integral_pair_eq_zero hindepY hYm hYint0 hp, zero_pow two_ne_zero, sub_zero]
    have h := ((hindepY.indepFun (Finset.mem_filter.mp hp).2.ne).comp
      (measurable_id.pow_const 2) (measurable_id.pow_const 2)).integral_fun_mul_eq_mul_integral
      ((hYm p.1).pow_const 2).aestronglyMeasurable ((hYm p.2).pow_const 2).aestronglyMeasurable
    dsimp only [Function.comp_def, id_eq] at h
    rw [show ((fun ω ↦ Y p.1 ω * Y p.2 ω) ^ 2) = fun ω ↦ Y p.1 ω ^ 2 * Y p.2 ω ^ 2 from
      funext fun _ ↦ by simp; ring, h, hYi_sq p.1, hYi_sq p.2, sq]
  rw [ProbabilityTheory.variance_fun_sum' (fun p _ ↦ hW2 p),
    Finset.sum_congr rfl fun p hp ↦ Finset.sum_eq_single_of_mem p hp
      fun q hq hqp ↦ hcov0 p hp q hq hqp.symm,
    Finset.sum_congr rfl fun p _ ↦ ProbabilityTheory.covariance_self (hW2 p).aemeasurable,
    Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]

private lemma variance_unbiasedSampleVariance_fin_unnormalized {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 2 ≤ n) {X : Fin n → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun X P)
    (hident : ∀ i, ProbabilityTheory.IdentDistrib (X i) (X ⟨0, by omega⟩) P P)
    (hX0 : MemLp (X ⟨0, by omega⟩) 4 P) :
    ProbabilityTheory.variance
        (fun ω ↦ ProbabilityTheory.unbiasedSampleVariance (fun i ↦ X i ω)) P =
      (ProbabilityTheory.centralMoment (X ⟨0, by omega⟩) 4 P -
          ProbabilityTheory.variance (X ⟨0, by omega⟩) P ^ 2) / n +
        2 * ProbabilityTheory.variance (X ⟨0, by omega⟩) P ^ 2 / ((n : ℝ) * ((n : ℝ) - 1)) := by
  have hne := nat_ne_zero_of_two_le hn; have hn1 := (sub_one_pos_of_two_le hn).ne'
  let k₀ : Fin n := ⟨0, by omega⟩
  let μ := ∫ ω, X k₀ ω ∂P; let σSq := ProbabilityTheory.variance (X k₀) P
  let μ₄ := ProbabilityTheory.centralMoment (X k₀) 4 P
  let Y : Fin n → Ω → ℝ := fun i ω ↦ X i ω - μ
  have hXi4 : ∀ i, MemLp (X i) 4 P := fun i ↦ (hident i).memLp_iff.mpr hX0
  have hYi4 : ∀ i, MemLp (Y i) 4 P := fun i ↦ (hXi4 i).sub (memLp_const μ)
  have hYint0 : ∀ i, ∫ ω, Y i ω ∂P = 0 := fun i ↦ by
    rw [integral_sub ((hXi4 i).integrable (by norm_num)) (integrable_const μ), integral_const,
      probReal_univ, one_smul, (hident i).integral_eq, sub_self]
  have hYi_sq : ∀ i, ∫ ω, Y i ω ^ 2 ∂P = σSq := fun i ↦ by
    have hYi2 : MemLp (Y i) 2 P := (hYi4 i).mono_exponent (by norm_num)
    rw [← ProbabilityTheory.variance_of_integral_eq_zero hYi2.aemeasurable (hYint0 i),
      ProbabilityTheory.variance_sub_const (hXi4 i).aestronglyMeasurable μ,
      (hident i).variance_eq]
  have hindepY : ProbabilityTheory.iIndepFun Y P :=
    hindep.comp (fun _ x ↦ x - μ) (fun _ ↦ measurable_id.sub measurable_const)
  have hYi_four : ∀ i, ∫ ω, Y i ω ^ 4 ∂P = μ₄ := fun i ↦
    (((hident i).sub_const μ).pow (n := 4)).integral_eq
  let A : Ω → ℝ := fun ω ↦ (((n : ℝ) - 1) / n) * ∑ i : Fin n, Y i ω ^ 2
  let B : Ω → ℝ := fun ω ↦ (2 / (n : ℝ)) * ∑ p ∈ strictUpperPairs n, Y p.1 ω * Y p.2 ω
  have hA_mem : MemLp A 2 P := (memLp_sum_fn Finset.univ fun i _ ↦ by
    simpa only [sq] using memLp_mul_two_of_memLp_four (hYi4 i) (hYi4 i)).const_mul _
  have hB_mem : MemLp B 2 P := (memLp_sum_fn (strictUpperPairs n)
    fun p _ ↦ memLp_mul_two_of_memLp_four (hYi4 p.1) (hYi4 p.2)).const_mul _
  have hS_eq :
      (fun ω ↦ ((n : ℝ) - 1) * ProbabilityTheory.unbiasedSampleVariance (fun i ↦ X i ω)) =
        fun ω ↦ A ω - B ω := by
    ext ω
    have hshift : ProbabilityTheory.unbiasedSampleVariance (fun i ↦ X i ω) =
        ProbabilityTheory.unbiasedSampleVariance (fun i ↦ Y i ω) := by
      simp [Y, sub_eq_add_neg]
    rw [hshift, ProbabilityTheory.unbiasedSampleVariance_def, Fintype.card_fin,
      mul_div_cancel₀ _ hn1, ProbabilityTheory.sampleMean_apply, Fintype.card_fin,
      scaled_sampleVar_decomp (by omega) (fun i ↦ Y i ω)]
  have hcovAB : cov[A, B; P] = 0 := by
    have hYm : ∀ i, AEMeasurable (Y i) P := fun i ↦ (hYi4 i).aemeasurable
    have hsq2 : ∀ i, MemLp (fun ω ↦ Y i ω ^ 2) 2 P := fun i ↦ by
      simpa only [sq] using memLp_mul_two_of_memLp_four (hYi4 i) (hYi4 i)
    have hW2 : ∀ p : Fin n × Fin n, MemLp (fun ω ↦ Y p.1 ω * Y p.2 ω) 2 P :=
      fun p ↦ memLp_mul_two_of_memLp_four (hYi4 p.1) (hYi4 p.2)
    rw [show A = fun ω ↦ (((n : ℝ) - 1) / n) * ∑ i : Fin n, Y i ω ^ 2 from rfl,
      show B = fun ω ↦ (2 / (n : ℝ)) * ∑ p ∈ strictUpperPairs n, Y p.1 ω * Y p.2 ω from rfl,
      ProbabilityTheory.covariance_const_mul_left, ProbabilityTheory.covariance_const_mul_right,
      ProbabilityTheory.covariance_fun_sum_fun_sum' (fun i _ ↦ hsq2 i) (fun p _ ↦ hW2 p),
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun p hp ↦ ?_, mul_zero, mul_zero]
    rw [ProbabilityTheory.covariance_eq_sub (hsq2 i) (hW2 p),
      integral_pair_eq_zero hindepY hYm hYint0 hp, mul_zero, sub_zero]
    exact integral_sq_mul_pair_eq_zero hindepY hYm hYint0 i hp
  have hvarS :
      ((n : ℝ) - 1) ^ 2 *
          ProbabilityTheory.variance
            (fun ω ↦ ProbabilityTheory.unbiasedSampleVariance (fun i ↦ X i ω)) P =
        ProbabilityTheory.variance A P + ProbabilityTheory.variance B P := by
    rw [← ProbabilityTheory.variance_const_mul ((n : ℝ) - 1)
      (fun ω ↦ ProbabilityTheory.unbiasedSampleVariance (fun i ↦ X i ω)) P,
      hS_eq, ProbabilityTheory.variance_fun_sub hA_mem hB_mem, hcovAB, mul_zero, sub_zero]
  have hB_simp : (2 / (n : ℝ)) ^ 2 * ((strictUpperPairs n).card * σSq ^ 2) =
      (2 * ((n : ℝ) - 1) / n) * σSq ^ 2 := by
    rw [show (2 / (n : ℝ)) ^ 2 * ((strictUpperPairs n).card * σSq ^ 2) =
      (2 / (n : ℝ) ^ 2) * ((2 * (strictUpperPairs n).card) * σSq ^ 2) from by ring,
      two_mul_card_strictUpperPairs n]; field_simp [hne]
  rw [show ProbabilityTheory.variance
        (fun ω ↦ ProbabilityTheory.unbiasedSampleVariance (fun i ↦ X i ω)) P =
      (ProbabilityTheory.variance A P + ProbabilityTheory.variance B P) / ((n : ℝ) - 1) ^ 2 by
      rw [← hvarS]; field_simp [hn1],
    show ProbabilityTheory.variance A P = (((n : ℝ) - 1) / n) ^ 2 * ((n : ℝ) * (μ₄ - σSq ^ 2)) by
      rw [show A = fun ω ↦ (((n : ℝ) - 1) / n) * ∑ i : Fin n, Y i ω ^ 2 from rfl,
        ProbabilityTheory.variance_const_mul, var_sum_sq_eq hindepY hYi4 hYi_sq hYi_four],
    show ProbabilityTheory.variance B P =
      (2 / (n : ℝ)) ^ 2 * ((strictUpperPairs n).card * σSq ^ 2) by
      rw [show B = fun ω ↦ (2 / (n : ℝ)) * ∑ p ∈ strictUpperPairs n, Y p.1 ω * Y p.2 ω from rfl,
        ProbabilityTheory.variance_const_mul, var_sum_upper_eq hindepY hYi4 hYint0 hYi_sq],
    hB_simp]
  field_simp [hn1, hne]; ring

/-! ### Universal Kurtosis Lower Bound and MBBE Positivity -/

/-- Variance-kurtosis Cauchy--Schwarz bound $\sigma^4 \le \mu_4$ for every $L^4$ variable. -/
theorem variance_sq_le_centralMoment_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : MemLp Y 4 P) :
    ProbabilityTheory.variance Y P ^ 2 ≤ ProbabilityTheory.centralMoment Y 4 P := by
  let μ := ∫ ω, Y ω ∂P; let σSq := ProbabilityTheory.variance Y P
  let Z : Ω → ℝ := fun ω ↦ Y ω - μ
  have hZ4 : MemLp Z 4 P := hY.sub (memLp_const μ)
  have hZ_sq_int : Integrable (fun ω ↦ Z ω ^ 2) P :=
    (hZ4.mono_exponent (by norm_num)).integrable_sq
  have hZ_four_int : Integrable (fun ω ↦ Z ω ^ 4) P := by
    rw [show (fun ω ↦ Z ω ^ 4) = fun ω ↦ (Z ω * Z ω) ^ 2 from funext fun _ ↦ by ring]
    exact (memLp_mul_two_of_memLp_four hZ4 hZ4).integrable_sq
  have hnonneg : 0 ≤ ∫ ω, (Z ω ^ 2 - σSq) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hsub : Integrable (fun ω ↦ Z ω ^ 4 - 2 * σSq * Z ω ^ 2) P :=
    hZ_four_int.sub (hZ_sq_int.const_mul _)
  have hint : ∫ ω, (Z ω ^ 2 - σSq) ^ 2 ∂P = ProbabilityTheory.centralMoment Y 4 P - σSq ^ 2 := by
    simp_rw [show ∀ ω, (Z ω ^ 2 - σSq) ^ 2 = (Z ω ^ 4 - 2 * σSq * Z ω ^ 2) + σSq ^ 2 from
      fun _ ↦ by ring]
    rw [integral_add hsub (integrable_const _), integral_sub hZ_four_int (hZ_sq_int.const_mul _),
      integral_const_mul, ← ProbabilityTheory.variance_eq_integral hY.aemeasurable,
      integral_const, probReal_univ, one_smul]
    change ProbabilityTheory.centralMoment Y 4 P - 2 * σSq * σSq + σSq ^ 2 = _
    ring
  linarith

/-- Universal lower bound $\kappa(Y) \ge -2$ for every $L^4$ variable with $\sigma^2 > 0$. -/
theorem neg_two_le_popExcessKurtosis {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : MemLp Y 4 P)
    (hσ : 0 < ProbabilityTheory.variance Y P) : -2 ≤ popExcessKurtosis Y P := by
  have hdiv : 1 ≤ ProbabilityTheory.centralMoment Y 4 P / ProbabilityTheory.variance Y P ^ 2 :=
    (one_le_div (sq_pos_of_pos hσ)).mpr (variance_sq_le_centralMoment_four hY)
  rw [popExcessKurtosis_def]; linarith

private lemma mbbeDenom_eq_mbbeRelEff {n : ℕ} (hn : 2 ≤ n) (κ : ℝ) :
    κ / n + ((n : ℝ) + 1) / ((n : ℝ) - 1) = mbbeRelEff n κ := by
  rw [mbbeRelEff_def]; field_simp [(sub_one_pos_of_two_le hn).ne']; ring

/-- Strict efficiency dominance $\mathrm{RE}_n = 1 + \kappa / n + 2 / (n - 1) > 1$ for all
$n \ge 2$ and $\kappa \ge -2$. -/
theorem mbbeRelEff_gt_one {n : ℕ} (hn : 2 ≤ n) {κ : ℝ} (hκ : -2 ≤ κ) : 1 < mbbeRelEff n κ := by
  have hlow : 1 + (-2 : ℝ) / n + 2 / ((n : ℝ) - 1) ≤ mbbeRelEff n κ := by
    rw [mbbeRelEff_def]; gcongr
  have hid : 1 + (-2 : ℝ) / n + 2 / ((n : ℝ) - 1) = 1 + 2 / ((n : ℝ) * ((n : ℝ) - 1)) := by
    field_simp [nat_ne_zero_of_two_le hn, (sub_one_pos_of_two_le hn).ne']; ring
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hpos : (0 : ℝ) < 2 / ((n : ℝ) * ((n : ℝ) - 1)) :=
    div_pos (by norm_num) (mul_pos hn_pos (sub_one_pos_of_two_le hn))
  linarith

/-- Strict positivity of $\kappa / n + (n + 1) / (n - 1)$ for $n \ge 2$ and $\kappa \ge -2$. -/
theorem mbbeDenom_pos {n : ℕ} (hn : 2 ≤ n) {κ : ℝ} (hκ : -2 ≤ κ) :
    0 < κ / n + ((n : ℝ) + 1) / ((n : ℝ) - 1) := by
  rw [mbbeDenom_eq_mbbeRelEff hn κ]; linarith [mbbeRelEff_gt_one hn hκ]

/-- The MBBE shrinkage multiplier lies in $(0, 1)$ for $n \ge 2$ and $\kappa \ge -2$. -/
theorem mbbeMultiplier_mem_Ioo {n : ℕ} (hn : 2 ≤ n) {κ : ℝ} (hκ : -2 ≤ κ) :
    mbbeMultiplier n κ ∈ Set.Ioo (0 : ℝ) 1 := by
  have hre := mbbeRelEff_gt_one hn hκ
  rw [mbbeMultiplier_def, mbbeDenom_eq_mbbeRelEff hn κ]
  exact ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ hre⟩

/-! ### Fourth-Moment Identity, Remark 1 (`rem:tail-variance`), and Proposition 1 (`pro:mbbe`) -/

section IIDFourthMoment

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Fintype ι] (i₀ : ι) (hcard : 2 ≤ Fintype.card ι) {X : ι → Ω → ℝ}
  (hindep : ProbabilityTheory.iIndepFun X P)
  (hident : ∀ i, ProbabilityTheory.IdentDistrib (X i) (X i₀) P P) (hX0 : MemLp (X i₀) 4 P)

include i₀ hcard hindep hident hX0

/-- **Unnormalized fourth-moment variance identity for $S^2$**:
$\mathbb{V}[S^2] = (\mu_4 - \sigma^4) / n + 2 \sigma^4 / (n (n - 1))$. -/
theorem variance_unbiasedSampleVar_unnormalized :
    ProbabilityTheory.variance
        (fun ω ↦ ProbabilityTheory.unbiasedSampleVariance (fun i ↦ X i ω)) P =
      (ProbabilityTheory.centralMoment (X i₀) 4 P - ProbabilityTheory.variance (X i₀) P ^ 2) /
          (Fintype.card ι : ℝ) +
        2 * ProbabilityTheory.variance (X i₀) P ^ 2 /
          ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1)) := by
  let n := Fintype.card ι
  let e : Fin n ≃ ι := (Fintype.equivFin ι).symm
  let Y : Fin n → Ω → ℝ := fun k ω ↦ X (e k) ω
  let k₀ : Fin n := ⟨0, by omega⟩
  have hcomp :
      (fun ω ↦ ProbabilityTheory.unbiasedSampleVariance (fun i ↦ X i ω)) =
        fun ω ↦ ProbabilityTheory.unbiasedSampleVariance (fun k ↦ Y k ω) := by
    ext ω
    exact (ProbabilityTheory.unbiasedSampleVariance_comp_equiv e (fun i ↦ X i ω)).symm
  have hindY : ProbabilityTheory.iIndepFun Y P := hindep.precomp e.injective
  have hidentY : ∀ k, ProbabilityTheory.IdentDistrib (Y k) (Y k₀) P P := fun k ↦
    (hident (e k)).trans (hident (e k₀)).symm
  have hYk0 : MemLp (Y k₀) 4 P := (hident (e k₀)).memLp_iff.mpr hX0
  have hcm_eq : ProbabilityTheory.centralMoment (Y k₀) 4 P =
      ProbabilityTheory.centralMoment (X i₀) 4 P := by
    dsimp only [ProbabilityTheory.centralMoment]
    rw [(hident (e k₀)).integral_eq]
    exact (((hident (e k₀)).sub_const (∫ ω, X i₀ ω ∂P)).pow (n := 4)).integral_eq
  rw [hcomp, variance_unbiasedSampleVariance_fin_unnormalized (n := n) hcard hindY hidentY hYk0,
    hcm_eq, (hident (e k₀)).variance_eq]

/-- Exact bias-variance MSE decomposition (`apdx:proof:mbbe`):
$\mathrm{MSE}(c S^2) = c^2 \mathbb{V}[S^2] + (c - 1)^2 \sigma^4$. -/
theorem estimatorMSE_const_mul (c : ℝ) :
    ProbabilityTheory.meanSquaredError
        (fun ω ↦ c * ProbabilityTheory.unbiasedSampleVariance (fun i ↦ X i ω))
        (ProbabilityTheory.variance (X i₀) P) P =
      c ^ 2 *
          ProbabilityTheory.variance
            (fun ω ↦ ProbabilityTheory.unbiasedSampleVariance (fun i ↦ X i ω)) P +
        (c - 1) ^ 2 * ProbabilityTheory.variance (X i₀) P ^ 2 := by
  let σSq := ProbabilityTheory.variance (X i₀) P
  let S2 : Ω → ℝ := fun ω ↦ ProbabilityTheory.unbiasedSampleVariance (fun i ↦ X i ω)
  have hS_mem : MemLp S2 2 P := memLp_unbiasedSampleVar fun i ↦ (hident i).memLp_iff.mpr hX0
  have hS_int := hS_mem.integrable one_le_two
  have hS_mean : ∫ ω, S2 ω ∂P = σSq :=
    ProbabilityTheory.integral_unbiasedSampleVariance_eq_variance hcard i₀ hindep hident
      (hX0.mono_exponent (by norm_num))
  have hS_dev_sq := (hS_mem.sub (memLp_const σSq)).integrable_sq
  have hS_dev := hS_int.sub (integrable_const σSq)
  have hS_dev_mean : ∫ ω, (S2 ω - σSq) ∂P = 0 := by
    rw [integral_sub hS_int (integrable_const σSq), integral_const, probReal_univ, one_smul,
      hS_mean, sub_self]
  have h1 : Integrable (fun ω ↦ c ^ 2 * (S2 ω - σSq) ^ 2) P := hS_dev_sq.const_mul _
  have h2 : Integrable (fun ω ↦ 2 * c * (c - 1) * σSq * (S2 ω - σSq)) P := hS_dev.const_mul _
  have h12 : Integrable (fun ω ↦
      c ^ 2 * (S2 ω - σSq) ^ 2 + 2 * c * (c - 1) * σSq * (S2 ω - σSq)) P := h1.add h2
  have hvarS : ∫ ω, (S2 ω - σSq) ^ 2 ∂P = ProbabilityTheory.variance S2 P := by
    rw [ProbabilityTheory.variance_eq_integral hS_mem.aemeasurable, hS_mean]
  rw [ProbabilityTheory.meanSquaredError_apply]
  change ∫ ω, (c * S2 ω - σSq) ^ 2 ∂P = _
  simp_rw [show ∀ ω, (c * S2 ω - σSq) ^ 2 = (c ^ 2 * (S2 ω - σSq) ^ 2 +
    2 * c * (c - 1) * σSq * (S2 ω - σSq)) + (c - 1) ^ 2 * σSq ^ 2 from fun _ ↦ by ring]
  rw [integral_add h12 (integrable_const _), integral_add h1 h2, integral_const_mul,
    integral_const_mul, hS_dev_mean, mul_zero, add_zero, integral_const, probReal_univ,
    one_smul, hvarS]

/-- At $c = 1$, the MSE of $S^2$ equals $\mathbb{V}[S^2]$. -/
theorem estimatorMSE_unbiasedSampleVar :
    ProbabilityTheory.meanSquaredError
        (fun ω ↦ ProbabilityTheory.unbiasedSampleVariance (fun i ↦ X i ω))
        (ProbabilityTheory.variance (X i₀) P) P =
      ProbabilityTheory.variance
        (fun ω ↦ ProbabilityTheory.unbiasedSampleVariance (fun i ↦ X i ω)) P := by
  simpa only [one_pow, one_mul, sub_self, zero_pow two_ne_zero, zero_mul, add_zero] using
    estimatorMSE_const_mul i₀ hcard hindep hident hX0 1

section PosVar

variable (hσ : 0 < ProbabilityTheory.variance (X i₀) P)
include hσ

/-- **Fourth-moment identity for $\mathbb{V}[S^2]$** (`apdx:proof:mbbe`):
$\mathbb{V}[S^2] = (\sigma^4 / n) (\kappa + 2n / (n - 1))$. -/
theorem variance_unbiasedSampleVar :
    ProbabilityTheory.variance
        (fun ω ↦ ProbabilityTheory.unbiasedSampleVariance (fun i ↦ X i ω)) P =
      (ProbabilityTheory.variance (X i₀) P ^ 2 / (Fintype.card ι : ℝ)) *
        (popExcessKurtosis (X i₀) P + 2 * (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1)) := by
  rw [variance_unbiasedSampleVar_unnormalized i₀ hcard hindep hident hX0, popExcessKurtosis_def]
  field_simp [(sub_one_pos_of_two_le hcard).ne', nat_ne_zero_of_two_le hcard,
    pow_ne_zero 2 hσ.ne']
  ring

/-- Gaussian-kurtosis benchmark ($\kappa = 0$): $\mathbb{V}[S^2] = 2 \sigma^4 / (n - 1)$. -/
theorem variance_unbiasedSampleVar_eq_gaussian_benchmark (hκ : popExcessKurtosis (X i₀) P = 0) :
    ProbabilityTheory.variance
        (fun ω ↦ ProbabilityTheory.unbiasedSampleVariance (fun i ↦ X i ω)) P =
      2 * ProbabilityTheory.variance (X i₀) P ^ 2 / ((Fintype.card ι : ℝ) - 1) := by
  rw [variance_unbiasedSampleVar i₀ hcard hindep hident hX0 hσ, hκ, zero_add]
  field_simp [nat_ne_zero_of_two_le hcard, (sub_one_pos_of_two_le hcard).ne']

/-- **Remark 1 (`rem:tail-variance`, leptokurtic inflation)**: when $\kappa > 0$,
$\mathbb{V}[S^2] > 2\sigma^4/(n-1)$. -/
theorem two_mul_sq_div_sub_one_lt_variance_unbiasedSampleVar
    (hκ : 0 < popExcessKurtosis (X i₀) P) :
    2 * ProbabilityTheory.variance (X i₀) P ^ 2 / ((Fintype.card ι : ℝ) - 1) <
      ProbabilityTheory.variance
        (fun ω ↦ ProbabilityTheory.unbiasedSampleVariance (fun i ↦ X i ω)) P := by
  have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card ι)
  have hbench : 2 * ProbabilityTheory.variance (X i₀) P ^ 2 / ((Fintype.card ι : ℝ) - 1) =
      (ProbabilityTheory.variance (X i₀) P ^ 2 / (Fintype.card ι : ℝ)) *
        (0 + 2 * (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1)) := by
    field_simp [hn_pos.ne', (sub_one_pos_of_two_le hcard).ne']; ring
  rw [variance_unbiasedSampleVar i₀ hcard hindep hident hX0 hσ, hbench]
  exact mul_lt_mul_of_pos_left (by linarith) (div_pos (sq_pos_of_pos hσ) hn_pos)

/-- Strict positivity of $\mathbb{V}[S^2]$ for $|\iota| \ge 2$, `MemLp (X i₀) 4 P`, and
$\sigma^2 > 0$. -/
theorem variance_unbiasedSampleVar_pos :
    0 < ProbabilityTheory.variance
      (fun ω ↦ ProbabilityTheory.unbiasedSampleVariance (fun i ↦ X i ω)) P := by
  have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card ι)
  have hκ := neg_two_le_popExcessKurtosis hX0 hσ
  have hid : (-2 : ℝ) + 2 * (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1) =
      2 / ((Fintype.card ι : ℝ) - 1) := by
    field_simp [(sub_one_pos_of_two_le hcard).ne']; ring
  have hpos : (0 : ℝ) < 2 / ((Fintype.card ι : ℝ) - 1) :=
    div_pos (by norm_num) (sub_one_pos_of_two_le hcard)
  rw [variance_unbiasedSampleVar i₀ hcard hindep hident hX0 hσ]
  exact mul_pos (div_pos (sq_pos_of_pos hσ) hn_pos) (by linarith)

/-- Variance ratio $c^* = \sigma^4 / (\mathbb{V}[S^2] + \sigma^4)$ (`apdx:proof:mbbe`). -/
theorem mbbeMultiplier_eq_div_variance :
    mbbeMultiplier (Fintype.card ι) (popExcessKurtosis (X i₀) P) =
      ProbabilityTheory.variance (X i₀) P ^ 2 /
        (ProbabilityTheory.variance
            (fun ω ↦ ProbabilityTheory.unbiasedSampleVariance (fun i ↦ X i ω)) P +
          ProbabilityTheory.variance (X i₀) P ^ 2) := by
  rw [variance_unbiasedSampleVar i₀ hcard hindep hident hX0 hσ, mbbeMultiplier_def]
  have hden : (ProbabilityTheory.variance (X i₀) P ^ 2 / (Fintype.card ι : ℝ)) *
      (popExcessKurtosis (X i₀) P + 2 * (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1)) +
      ProbabilityTheory.variance (X i₀) P ^ 2 =
      ProbabilityTheory.variance (X i₀) P ^ 2 *
        (popExcessKurtosis (X i₀) P / (Fintype.card ι : ℝ) +
          ((Fintype.card ι : ℝ) + 1) / ((Fintype.card ι : ℝ) - 1)) := by
    field_simp [nat_ne_zero_of_two_le hcard, (sub_one_pos_of_two_le hcard).ne']; ring
  rw [hden, div_mul_eq_div_div, div_self (pow_ne_zero 2 hσ.ne'), one_div]

/-- Exact minimum MSE $\mathrm{MSE}(c^* S^2) = \mathbb{V}[S^2]\,\sigma^4 /
(\mathbb{V}[S^2] + \sigma^4)$. -/
theorem estimatorMSE_mbbeMultiplier :
    ProbabilityTheory.meanSquaredError
        (fun ω ↦ mbbeMultiplier (Fintype.card ι) (popExcessKurtosis (X i₀) P) *
          ProbabilityTheory.unbiasedSampleVariance (fun i ↦ X i ω))
        (ProbabilityTheory.variance (X i₀) P) P =
      ProbabilityTheory.variance
          (fun ω ↦ ProbabilityTheory.unbiasedSampleVariance (fun i ↦ X i ω)) P *
        ProbabilityTheory.variance (X i₀) P ^ 2 /
        (ProbabilityTheory.variance
            (fun ω ↦ ProbabilityTheory.unbiasedSampleVariance (fun i ↦ X i ω)) P +
          ProbabilityTheory.variance (X i₀) P ^ 2) := by
  have hden := add_pos_of_nonneg_of_pos
    (ProbabilityTheory.variance_nonneg
      (fun ω ↦ ProbabilityTheory.unbiasedSampleVariance (fun i ↦ X i ω)) P) (sq_pos_of_pos hσ)
  rw [estimatorMSE_const_mul i₀ hcard hindep hident hX0,
    mbbeMultiplier_eq_div_variance i₀ hcard hindep hident hX0 hσ]
  field_simp [hden.ne']; ring

/-- **Proposition 1 (Unique global optimality of MBBE, `pro:mbbe`)**: $c^* \in (0, 1)$ is the
unique global minimizer of $c \mapsto \mathrm{MSE}(c S^2)$ over all $c \in \mathbb{R}$. -/
theorem mbbe_optimal_c :
    mbbeMultiplier (Fintype.card ι) (popExcessKurtosis (X i₀) P) ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ c : ℝ,
        ProbabilityTheory.meanSquaredError
          (fun ω ↦ mbbeMultiplier (Fintype.card ι) (popExcessKurtosis (X i₀) P) *
            ProbabilityTheory.unbiasedSampleVariance (fun i ↦ X i ω))
          (ProbabilityTheory.variance (X i₀) P) P ≤
        ProbabilityTheory.meanSquaredError
          (fun ω ↦ c * ProbabilityTheory.unbiasedSampleVariance (fun i ↦ X i ω))
          (ProbabilityTheory.variance (X i₀) P) P) ∧
      (∀ c : ℝ, c ≠ mbbeMultiplier (Fintype.card ι) (popExcessKurtosis (X i₀) P) →
        ProbabilityTheory.meanSquaredError
          (fun ω ↦ mbbeMultiplier (Fintype.card ι) (popExcessKurtosis (X i₀) P) *
            ProbabilityTheory.unbiasedSampleVariance (fun i ↦ X i ω))
          (ProbabilityTheory.variance (X i₀) P) P <
        ProbabilityTheory.meanSquaredError
          (fun ω ↦ c * ProbabilityTheory.unbiasedSampleVariance (fun i ↦ X i ω))
          (ProbabilityTheory.variance (X i₀) P) P) := by
  let cStar := mbbeMultiplier (Fintype.card ι) (popExcessKurtosis (X i₀) P)
  let V := ProbabilityTheory.variance
    (fun ω ↦ ProbabilityTheory.unbiasedSampleVariance (fun i ↦ X i ω)) P
  let σSq := ProbabilityTheory.variance (X i₀) P
  have hden := add_pos_of_nonneg_of_pos
    (ProbabilityTheory.variance_nonneg
      (fun ω ↦ ProbabilityTheory.unbiasedSampleVariance (fun i ↦ X i ω)) P) (sq_pos_of_pos hσ)
  have hquad : ∀ c : ℝ,
      ProbabilityTheory.meanSquaredError
          (fun ω ↦ c * ProbabilityTheory.unbiasedSampleVariance (fun i ↦ X i ω)) σSq P -
        ProbabilityTheory.meanSquaredError
          (fun ω ↦ cStar * ProbabilityTheory.unbiasedSampleVariance (fun i ↦ X i ω)) σSq P =
        (V + σSq ^ 2) * (c - cStar) ^ 2 := fun c ↦ by
    dsimp only [cStar, V, σSq] at hden ⊢
    rw [estimatorMSE_const_mul i₀ hcard hindep hident hX0 c,
      estimatorMSE_mbbeMultiplier i₀ hcard hindep hident hX0 hσ,
      mbbeMultiplier_eq_div_variance i₀ hcard hindep hident hX0 hσ]
    field_simp [hden.ne']; ring
  refine ⟨mbbeMultiplier_mem_Ioo hcard (neg_two_le_popExcessKurtosis hX0 hσ),
    fun c ↦ ?_, fun c hc ↦ ?_⟩
  · have := hquad c; nlinarith [sq_nonneg (c - cStar)]
  · have := hquad c; have := mul_pos hden (sq_pos_of_ne_zero (sub_ne_zero.mpr hc)); linarith

/-- **Proposition 1 (Relative efficiency, `pro:mbbe`)**: the relative efficiency of $c^* S^2$
with respect to $S^2$ equals $\mathrm{RE}_n = 1 + \kappa / n + 2 / (n - 1) > 1$. -/
theorem mbbe_relative_efficiency :
    ProbabilityTheory.variance
          (fun ω ↦ ProbabilityTheory.unbiasedSampleVariance (fun i ↦ X i ω)) P /
        ProbabilityTheory.meanSquaredError
          (fun ω ↦ mbbeMultiplier (Fintype.card ι) (popExcessKurtosis (X i₀) P) *
            ProbabilityTheory.unbiasedSampleVariance (fun i ↦ X i ω))
          (ProbabilityTheory.variance (X i₀) P) P =
      mbbeRelEff (Fintype.card ι) (popExcessKurtosis (X i₀) P) ∧
      1 < mbbeRelEff (Fintype.card ι) (popExcessKurtosis (X i₀) P) := by
  have hV_pos := variance_unbiasedSampleVar_pos i₀ hcard hindep hident hX0 hσ
  have hσ2 : ProbabilityTheory.variance (X i₀) P ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
  have hden := add_pos hV_pos (sq_pos_of_pos hσ)
  refine ⟨?_, mbbeRelEff_gt_one hcard (neg_two_le_popExcessKurtosis hX0 hσ)⟩
  rw [estimatorMSE_mbbeMultiplier i₀ hcard hindep hident hX0 hσ]
  have hratio :
      ProbabilityTheory.variance
          (fun ω ↦ ProbabilityTheory.unbiasedSampleVariance (fun i ↦ X i ω)) P /
        (ProbabilityTheory.variance
            (fun ω ↦ ProbabilityTheory.unbiasedSampleVariance (fun i ↦ X i ω)) P *
          ProbabilityTheory.variance (X i₀) P ^ 2 /
          (ProbabilityTheory.variance
              (fun ω ↦ ProbabilityTheory.unbiasedSampleVariance (fun i ↦ X i ω)) P +
            ProbabilityTheory.variance (X i₀) P ^ 2)) =
      ProbabilityTheory.variance
          (fun ω ↦ ProbabilityTheory.unbiasedSampleVariance (fun i ↦ X i ω)) P /
        ProbabilityTheory.variance (X i₀) P ^ 2 + 1 := by
    field_simp [hV_pos.ne', hσ2, hden.ne']
  rw [hratio, variance_unbiasedSampleVar i₀ hcard hindep hident hX0 hσ, mbbeRelEff_def]
  field_simp [hσ2, nat_ne_zero_of_two_le hcard, (sub_one_pos_of_two_le hcard).ne']; ring

end PosVar

end IIDFourthMoment

/-- **Remark 1 (`rem:tail-variance`, monotone kurtosis comparison)**: between two i.i.d.
samples sharing $\sigma^2 > 0$, larger excess kurtosis produces larger $\mathbb{V}[S^2]$. -/
theorem variance_unbiasedSampleVar_lt_of_kurtosis_lt {Ω Ω' ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [Fintype ι] {P : Measure Ω} {Q : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (i₀ : ι) (hcard : 2 ≤ Fintype.card ι)
    {X : ι → Ω → ℝ} {Y : ι → Ω' → ℝ}
    (hindX : ProbabilityTheory.iIndepFun X P)
    (hidentX : ∀ i, ProbabilityTheory.IdentDistrib (X i) (X i₀) P P) (hX0 : MemLp (X i₀) 4 P)
    (hindY : ProbabilityTheory.iIndepFun Y Q)
    (hidentY : ∀ i, ProbabilityTheory.IdentDistrib (Y i) (Y i₀) Q Q) (hY0 : MemLp (Y i₀) 4 Q)
    (hσeq : ProbabilityTheory.variance (X i₀) P = ProbabilityTheory.variance (Y i₀) Q)
    (hσ : 0 < ProbabilityTheory.variance (X i₀) P)
    (hκ : popExcessKurtosis (X i₀) P < popExcessKurtosis (Y i₀) Q) :
    ProbabilityTheory.variance
        (fun ω ↦ ProbabilityTheory.unbiasedSampleVariance (fun i ↦ X i ω)) P <
      ProbabilityTheory.variance
        (fun ω ↦ ProbabilityTheory.unbiasedSampleVariance (fun i ↦ Y i ω)) Q := by
  have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card ι)
  rw [variance_unbiasedSampleVar i₀ hcard hindX hidentX hX0 hσ,
    variance_unbiasedSampleVar i₀ hcard hindY hidentY hY0 (hσeq ▸ hσ), ← hσeq]
  exact mul_lt_mul_of_pos_left (by linarith) (div_pos (sq_pos_of_pos hσ) hn_pos)

/-! ### Canonical i.i.d. GGD, Gaussian, and Laplace Instantiations -/

/-- **Joint non-vacuity and complete GGD instantiation**: for all $\alpha > 0$, $\beta > 0$,
and $n \ge 2$, the coordinate sample on
`Measure.pi (fun _ : Fin n ↦ TauCeti.Probability.generalizedNormalMeasure 0 α β)` jointly
satisfies all hypotheses of Proposition 1 (`pro:mbbe`). -/
theorem ggd_sampleVariance_mbbe {n : ℕ} (hn : 2 ≤ n) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    let P := Measure.pi (fun _ : Fin n ↦ TauCeti.Probability.generalizedNormalMeasure 0 α β)
    let i₀ : Fin n := ⟨0, by omega⟩
    let X : Fin n → (Fin n → ℝ) → ℝ := fun i ω ↦ ω i
    IsProbabilityMeasure P ∧ ProbabilityTheory.iIndepFun X P ∧
      (∀ i, ProbabilityTheory.IdentDistrib (X i) (X i₀) P P) ∧ MemLp (X i₀) 4 P ∧
      0 < ProbabilityTheory.variance (X i₀) P ∧
      ∫ ω, ProbabilityTheory.unbiasedSampleVariance (fun i ↦ X i ω) ∂P = ggdVariance α β ∧
      ProbabilityTheory.variance
          (fun ω ↦ ProbabilityTheory.unbiasedSampleVariance (fun i ↦ X i ω)) P =
        (ggdVariance α β ^ 2 / n) * (ggdExcessKurtosis β + 2 * n / ((n : ℝ) - 1)) ∧
      mbbeMultiplier n (ggdExcessKurtosis β) ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ c : ℝ, c ≠ mbbeMultiplier n (ggdExcessKurtosis β) →
        ProbabilityTheory.meanSquaredError
          (fun ω ↦ mbbeMultiplier n (ggdExcessKurtosis β) *
            ProbabilityTheory.unbiasedSampleVariance (fun i ↦ X i ω))
          (ggdVariance α β) P <
        ProbabilityTheory.meanSquaredError
          (fun ω ↦ c * ProbabilityTheory.unbiasedSampleVariance (fun i ↦ X i ω))
          (ggdVariance α β) P) ∧
      ProbabilityTheory.variance
            (fun ω ↦ ProbabilityTheory.unbiasedSampleVariance (fun i ↦ X i ω)) P /
          ProbabilityTheory.meanSquaredError
            (fun ω ↦ mbbeMultiplier n (ggdExcessKurtosis β) *
              ProbabilityTheory.unbiasedSampleVariance (fun i ↦ X i ω))
            (ggdVariance α β) P =
        mbbeRelEff n (ggdExcessKurtosis β) ∧
      1 < mbbeRelEff n (ggdExcessKurtosis β) := by
  dsimp only
  have := TauCeti.Probability.isProbabilityMeasure_generalizedNormalMeasure hα hβ 0
  let i₀ : Fin n := ⟨0, by omega⟩
  let P := Measure.pi (fun _ : Fin n ↦ TauCeti.Probability.generalizedNormalMeasure 0 α β)
  let X : Fin n → (Fin n → ℝ) → ℝ := fun i ω ↦ ω i
  have hcard : 2 ≤ Fintype.card (Fin n) := by simpa using hn
  have hind : ProbabilityTheory.iIndepFun X P :=
    ProbabilityTheory.iIndepFun_pi fun _ ↦ aemeasurable_id
  have hident : ∀ i, ProbabilityTheory.IdentDistrib (X i) (X i₀) P P := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply i₀).aemeasurable,
      (measurePreserving_eval
        (fun _ : Fin n ↦ TauCeti.Probability.generalizedNormalMeasure 0 α β) i).map_eq.trans
        (measurePreserving_eval
          (fun _ : Fin n ↦ TauCeti.Probability.generalizedNormalMeasure 0 α β) i₀).map_eq.symm⟩
  have hX0 : MemLp (X i₀) 4 P :=
    (memLp_id_generalizedNormalMeasure (by norm_num) hα hβ).comp_measurePreserving
      (measurePreserving_eval
        (fun _ : Fin n ↦ TauCeti.Probability.generalizedNormalMeasure 0 α β) i₀)
  have hvar0 : ProbabilityTheory.variance (X i₀) P = ggdVariance α β := by
    change ProbabilityTheory.variance (fun ω : Fin n → ℝ ↦ id (Function.eval i₀ ω)) P = _
    rw [(measurePreserving_eval
          (fun _ : Fin n ↦ TauCeti.Probability.generalizedNormalMeasure 0 α β) i₀).variance_fun_comp
        aemeasurable_id,
      variance_id_generalizedNormalMeasure_eq_ggdVariance 0 hα hβ]
  have hσ_pos : 0 < ProbabilityTheory.variance (X i₀) P := hvar0 ▸ ggdVariance_pos hα hβ
  have hid0 : ProbabilityTheory.IdentDistrib (X i₀) id P
      (TauCeti.Probability.generalizedNormalMeasure 0 α β) := by
    refine ⟨(measurable_pi_apply i₀).aemeasurable, aemeasurable_id, ?_⟩
    rw [Measure.map_id]; exact (measurePreserving_eval _ i₀).map_eq
  have hκ : popExcessKurtosis (X i₀) P = ggdExcessKurtosis β := by
    rw [popExcessKurtosis_identDistrib hid0, popExcessKurtosis_def,
      excessKurtosis_generalizedNormalMeasure 0 hα hβ]
  have hint :
      ∫ ω, ProbabilityTheory.unbiasedSampleVariance (fun i ↦ X i ω) ∂P = ggdVariance α β := by
    rw [ProbabilityTheory.integral_unbiasedSampleVariance_eq_variance hcard i₀ hind hident
        (hX0.mono_exponent (p := 2) (by norm_num)),
      hvar0]
  have hvarS :
      ProbabilityTheory.variance
          (fun ω ↦ ProbabilityTheory.unbiasedSampleVariance (fun i ↦ X i ω)) P =
        (ggdVariance α β ^ 2 / n) * (ggdExcessKurtosis β + 2 * n / ((n : ℝ) - 1)) := by
    have h := variance_unbiasedSampleVar i₀ hcard hind hident hX0 hσ_pos
    simpa only [Fintype.card_fin, hvar0, hκ] using h
  obtain ⟨hIoo, _, hopt⟩ := mbbe_optimal_c i₀ hcard hind hident hX0 hσ_pos
  obtain ⟨hre, hre_gt⟩ := mbbe_relative_efficiency i₀ hcard hind hident hX0 hσ_pos
  simp only [Fintype.card_fin, hκ, hvar0] at hIoo hopt hre hre_gt
  exact ⟨inferInstance, hind, hident, hX0, hσ_pos, hint, hvarS, hIoo, hopt, hre, hre_gt⟩

/-- Gaussian ($\beta = 2$) specialization of `mbbeMultiplier` for $n \ge 2$:
$c^* = (n - 1)/(n + 1)$. -/
theorem mbbeMultiplier_gaussian {n : ℕ} (hn : 2 ≤ n) :
    mbbeMultiplier n (ggdExcessKurtosis 2) = ((n : ℝ) - 1) / ((n : ℝ) + 1) := by
  have hn1 : (n : ℝ) - 1 ≠ 0 := (sub_one_pos_of_two_le hn).ne'
  rw [ggdExcessKurtosis_two, mbbeMultiplier_def, zero_div, zero_add]
  field_simp [hn1]

/-- Gaussian ($\beta = 2$) specialization of `mbbeRelEff` for $n \ge 2$:
$\mathrm{RE}_n = (n + 1)/(n - 1)$. -/
theorem mbbeRelEff_gaussian {n : ℕ} (hn : 2 ≤ n) :
    mbbeRelEff n (ggdExcessKurtosis 2) = ((n : ℝ) + 1) / ((n : ℝ) - 1) := by
  rw [ggdExcessKurtosis_two, mbbeRelEff_def, zero_div, add_zero]
  field_simp [(sub_one_pos_of_two_le hn).ne']; ring

/-- Gaussian ($\beta = 2$) sample-variance variance: $\mathbb{V}[S^2] = \alpha^4/(2(n - 1))$. -/
theorem variance_unbiasedSampleVar_gaussian {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : 0 < α) :
    ProbabilityTheory.variance
        (fun ω : Fin n → ℝ ↦ ProbabilityTheory.unbiasedSampleVariance (fun i ↦ ω i))
        (Measure.pi (fun _ : Fin n ↦ TauCeti.Probability.generalizedNormalMeasure 0 α 2)) =
      α ^ 4 / (2 * ((n : ℝ) - 1)) := by
  rw [(ggd_sampleVariance_mbbe hn hα (by norm_num : (0 : ℝ) < 2)).2.2.2.2.2.2.1,
    ggdVariance_two, ggdExcessKurtosis_two, zero_add]
  field_simp [nat_ne_zero_of_two_le hn, (sub_one_pos_of_two_le hn).ne']

/-- Laplace ($\beta = 1$) specialization of `mbbeMultiplier` for $n \ge 2$:
$c^* = (3 / n + (n + 1) / (n - 1))^{-1} = n(n - 1) / (n^2 + 4n - 3)$. -/
theorem mbbeMultiplier_laplace {n : ℕ} (hn : 2 ≤ n) :
    mbbeMultiplier n (ggdExcessKurtosis 1) = (3 / n + ((n : ℝ) + 1) / ((n : ℝ) - 1))⁻¹ ∧
      mbbeMultiplier n (ggdExcessKurtosis 1) =
        (n : ℝ) * ((n : ℝ) - 1) / ((n : ℝ) ^ 2 + 4 * n - 3) := by
  have hden : (n : ℝ) ^ 2 + 4 * n - 3 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  rw [ggdExcessKurtosis_one, mbbeMultiplier_def]
  refine ⟨rfl, ?_⟩
  field_simp [nat_ne_zero_of_two_le hn, (sub_one_pos_of_two_le hn).ne', hden]; ring

/-- Laplace ($\beta = 1$) specialization of `mbbeRelEff` for $n \ge 2$:
$\mathrm{RE}_n = 1 + 3 / n + 2 / (n - 1) = (n^2 + 4n - 3) / (n(n - 1))$. -/
theorem mbbeRelEff_laplace {n : ℕ} (hn : 2 ≤ n) :
    mbbeRelEff n (ggdExcessKurtosis 1) = 1 + 3 / n + 2 / ((n : ℝ) - 1) ∧
      mbbeRelEff n (ggdExcessKurtosis 1) =
        ((n : ℝ) ^ 2 + 4 * n - 3) / ((n : ℝ) * ((n : ℝ) - 1)) := by
  rw [ggdExcessKurtosis_one, mbbeRelEff_def]
  refine ⟨rfl, ?_⟩
  field_simp [nat_ne_zero_of_two_le hn, (sub_one_pos_of_two_le hn).ne']; ring

/-- Laplace ($\beta = 1$) sample-variance variance and strict inflation over its Gaussian
benchmark (`rem:tail-variance`). -/
theorem variance_unbiasedSampleVar_laplace {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : 0 < α) :
    let P := Measure.pi (fun _ : Fin n ↦ TauCeti.Probability.generalizedNormalMeasure 0 α 1)
    let X : Fin n → (Fin n → ℝ) → ℝ := fun i ω ↦ ω i
    ProbabilityTheory.variance
          (fun ω ↦ ProbabilityTheory.unbiasedSampleVariance (fun i ↦ X i ω)) P =
        (4 * α ^ 4 / n) * (3 + 2 * n / ((n : ℝ) - 1)) ∧
      2 * (2 * α ^ 2) ^ 2 / ((n : ℝ) - 1) <
        ProbabilityTheory.variance
          (fun ω ↦ ProbabilityTheory.unbiasedSampleVariance (fun i ↦ X i ω)) P := by
  dsimp only
  have hvarS :
      ProbabilityTheory.variance
          (fun ω : Fin n → ℝ ↦ ProbabilityTheory.unbiasedSampleVariance (fun i ↦ ω i))
          (Measure.pi (fun _ : Fin n ↦ TauCeti.Probability.generalizedNormalMeasure 0 α 1)) =
        (4 * α ^ 4 / n) * (3 + 2 * n / ((n : ℝ) - 1)) := by
    rw [(ggd_sampleVariance_mbbe hn hα zero_lt_one).2.2.2.2.2.2.1,
      ggdVariance_one, ggdExcessKurtosis_one]; ring_nf
  have hbench : 2 * (2 * α ^ 2) ^ 2 / ((n : ℝ) - 1) =
      (4 * α ^ 4 / n) * (0 + 2 * n / ((n : ℝ) - 1)) := by
    field_simp [nat_ne_zero_of_two_le hn, (sub_one_pos_of_two_le hn).ne']; ring
  refine ⟨hvarS, ?_⟩; rw [hvarS, hbench]
  exact mul_lt_mul_of_pos_left (by linarith) (by positivity)

end Papers.arxiv_2408_02295
