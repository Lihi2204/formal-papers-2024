module

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Papers.arxiv_2409_19129.Asymptotics
public import Papers.arxiv_2409_19129.BSFModel
public import Papers.arxiv_2409_19129.PairwiseTails
public import Papers.arxiv_2409_19129.SingleRatio

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Posterior Concentration on Nice Sets and General BSF Clustering Consistency (`arXiv:2409.19129`)

Formalizes Lemma 3.3 (`lem:subset`), Theorem 3.4 (`thm:main`), and Theorem 3.5 (`thm:main2`) from
Yu Zheng, Leo L. Duan, and Arkaprava Roy, *"Consistency of Graphical Model-based Clustering: Robust
Clustering using Bayesian Spanning Forest"* (`arXiv:2409.19129`, `CC0 1.0`). All results are
proved under standard Lean axioms.

## Main declarations

* `pow_div_factorial_le_exp`, `tendsto_pow_mul_exp_neg_sqrt`, `tendsto_pow_mul_geom`,
  `div_pow_sub_one_le_two_div`, `add_div_pow_le_mul_three_fourths_pow`,
  `sum_filter_card_parts_factorial_ratio_mul_le`.
* `bsfMisclusterProb_le_of_inNiceSetFin_tendsto_zero`,
  `tendsto_bsfMisclusterProb_of_inNiceSetInf`, `niceSetInf_subset_misclusterProb_tendsto_zero`.
* `clustering_consistency_general`, `isClusteringConsistent_general`,
  `clustering_consistency_gaussianBSF`, `isClusteringConsistent_gaussianBSF`.

## Source correspondence

`main_bj.tex` (`arXiv:2409.19129`, `CC0 1.0`):
* Section 3.2 (`L462–525`, `\label{lem:subset}`, `\label{thm:main}`):
  `tendsto_bsfMisclusterProb_of_inNiceSetInf`, `niceSetInf_subset_misclusterProb_tendsto_zero`,
  `clustering_consistency_general`, `isClusteringConsistent_general`.
* Section 3.2 (`L573–588`, `\label{thm:main2}`):
  `clustering_consistency_gaussianBSF`, `isClusteringConsistent_gaussianBSF`.
* Supplementary Section S2 (`L1538–1697`): `bsfMisclusterProb_le_of_inNiceSetFin_tendsto_zero`.
-/

public section

open Filter MeasureTheory Real Set
open scoped BigOperators Finset Topology

namespace Papers.arxiv_2409_19129

/-! ### 1. Elementary Decay, Factorial, and Grouping Helper Lemmas -/

section ElementaryHelpers

/-- Wrapper around `Real.pow_div_factorial_le_exp`: `x ^ k / k! ≤ exp x` for `0 ≤ x`. -/
theorem pow_div_factorial_le_exp {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    x ^ k / (k.factorial : ℝ) ≤ Real.exp x := Real.pow_div_factorial_le_exp x hx k

/-- Polynomial times stretched-exponential decay: `n ^ k * exp (-c * √n) → 0` for any `k : ℕ`
and `c > 0`. -/
theorem tendsto_pow_mul_exp_neg_sqrt (k : ℕ) {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ k * Real.exp (-c * Real.sqrt n))
      Filter.atTop (nhds 0) := by
  have hbound : ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) ^ k * exp (-c * sqrt n) ≤
        ((2 * k + 1).factorial : ℝ) / c ^ (2 * k + 1) * (1 / sqrt n) := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsqrt_pos : 0 < sqrt n := sqrt_pos.mpr hn_pos
    have hexp_neg : exp (-c * sqrt n) ≤
        ((2 * k + 1).factorial : ℝ) / (c * sqrt n) ^ (2 * k + 1) := by
      rw [neg_mul, exp_neg, ← one_div]
      exact (one_div_le_one_div_of_le (by positivity)
        (pow_div_factorial_le_exp (mul_pos hc hsqrt_pos).le _)).trans_eq (one_div_div _ _)
    have hsqrt_pow : (sqrt n) ^ (2 * k + 1) = (n : ℝ) ^ k * sqrt n := by
      rw [pow_add, pow_one, pow_mul, sq_sqrt hn_pos.le]
    exact (mul_le_mul_of_nonneg_left hexp_neg (pow_nonneg hn_pos.le _)).trans_eq
      (by rw [mul_pow, hsqrt_pow]; field_simp [hc.ne', hsqrt_pos.ne', hn_pos.ne'])
  have hinv_sqrt : Tendsto (fun n : ℕ ↦ 1 / sqrt n) atTop (nhds 0) := by
    simpa only [Function.comp_def, sqrt_zero] using
      ((continuous_sqrt.continuousAt (x := 0)).tendsto.comp
        (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))).congr fun n ↦ by
          dsimp only [Function.comp_def]; rw [sqrt_div zero_le_one, sqrt_one]
  refine squeeze_zero'
    (Eventually.of_forall fun _ ↦ mul_nonneg (by positivity) (exp_nonneg _))
    (eventually_ge_atTop 1 |>.mono hbound)
    (by simpa only [mul_zero] using hinv_sqrt.const_mul (((2 * k + 1).factorial : ℝ) / c ^ _))

/-- Polynomial times geometric decay: `n ^ k * q ^ n → 0` for any `k : ℕ` and `0 ≤ q < 1`. -/
theorem tendsto_pow_mul_geom (k : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ k * q ^ n) Filter.atTop (nhds 0) := by
  rcases eq_or_lt_of_le hq0 with rfl | hq_pos
  · exact tendsto_const_nhds.congr' <| eventually_ge_atTop 1 |>.mono fun n hn ↦ by
      simp [zero_pow (by omega : n ≠ 0)]
  · exact (tendsto_pow_const_div_const_pow_of_one_lt k ((one_lt_div hq_pos).mpr hq1)).congr
      fun n ↦ by rw [one_div, inv_pow, div_inv_eq_mul]

/-- Inductive ratio bound for single-cluster (`K₀ = 1`) terms: for `2 ≤ K` and `0 < ι₂`,
`(K : ℝ) / (2 + ι₂) ^ (K - 1) ≤ 2 / (2 + ι₂)`. -/
theorem div_pow_sub_one_le_two_div {K : ℕ} (hK : 2 ≤ K) {ι₂ : ℝ} (hι₂ : 0 < ι₂) :
    (K : ℝ) / (2 + ι₂) ^ (K - 1) ≤ 2 / (2 + ι₂) := by
  obtain ⟨m, rfl⟩ : ∃ m, K = m + 2 := ⟨K - 2, by omega⟩
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hbase : 0 < 2 + ι₂ := by linarith
    rw [show m + 1 + 2 - 1 = (m + 2 - 1) + 1 by omega, pow_succ]
    have hrat : ((m + 1 + 2 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) * (2 + ι₂) := by
      have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; push_cast; nlinarith
    exact ((div_le_div_of_nonneg_right hrat (by positivity)).trans_eq
      (mul_div_mul_right _ _ hbase.ne')).trans (ih (by omega))

/-- Inductive ratio bound for over-partitioned (`K = K₀ + d`, `d ≥ 1`) terms: for `1 ≤ K₀`,
`1 ≤ d`, and `0 < ι₂`,
`((K₀ + d : ℕ) : ℝ) / ((K₀ : ℝ) + 1 + ι₂) ^ d ≤
  ((K₀ : ℝ) + 1) / ((K₀ : ℝ) + 1 + ι₂) * (3 / 4) ^ (d - 1)`. -/
theorem add_div_pow_le_mul_three_fourths_pow {K₀ d : ℕ} (hK₀ : 1 ≤ K₀) (hd : 1 ≤ d)
    {ι₂ : ℝ} (hι₂ : 0 < ι₂) :
    ((K₀ + d : ℕ) : ℝ) / ((K₀ : ℝ) + 1 + ι₂) ^ d ≤
      ((K₀ : ℝ) + 1) / ((K₀ : ℝ) + 1 + ι₂) * (3 / 4 : ℝ) ^ (d - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have hK₀_real : (1 : ℝ) ≤ (K₀ : ℝ) := Nat.one_le_cast.mpr hK₀
  have hB : 0 < (K₀ : ℝ) + 1 + ι₂ := by linarith
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show m + 1 + 1 - 1 = m + 1 by omega]; rw [show m + 1 - 1 = m by omega] at ih
    have hstep : ((K₀ + (m + 1 + 1) : ℕ) : ℝ) / ((K₀ : ℝ) + 1 + ι₂) ≤
        ((K₀ + (m + 1) : ℕ) : ℝ) * (3 / 4 : ℝ) := by
      rw [div_le_iff₀ hB]; have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; push_cast; nlinarith
    rw [pow_succ', ← div_div]
    exact ((div_le_div_of_nonneg_right hstep (pow_pos hB _).le).trans_eq
      (mul_div_right_comm _ _ _)).trans ((mul_le_mul_of_nonneg_right (ih (by omega))
        (by norm_num)).trans_eq (by rw [mul_assoc, ← pow_succ]))

/-- Grouping `Finpartition`s of `Fin n` with `P.parts.card = K` and cancelling `K!` via
`LabeledPartition.factorial_mul_card_finpartition_le_pow`. -/
theorem sum_filter_card_parts_factorial_ratio_mul_le {n : ℕ}
    (P₀ : Finpartition (Finset.univ : Finset (Fin n))) (K : ℕ)
    {g : Finpartition (Finset.univ : Finset (Fin n)) → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hg : ∀ P ∈ (Finset.univ.erase P₀).filter (fun P ↦ P.parts.card = K), g P ≤ M) :
    ∑ P ∈ (Finset.univ.erase P₀).filter (fun P ↦ P.parts.card = K),
        ((P.parts.card.factorial : ℝ) / (P₀.parts.card.factorial : ℝ)) * g P ≤
      ((K : ℝ) ^ n / (P₀.parts.card.factorial : ℝ)) * M := by
  let S := (Finset.univ.erase P₀).filter (fun P ↦ P.parts.card = K)
  let T := (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin n)))).filter
    (fun P ↦ P.parts.card = K)
  have hfac_bound : (K.factorial : ℝ) * (T.card : ℝ) ≤ (K : ℝ) ^ n := by
    have hnat := LabeledPartition.factorial_mul_card_finpartition_le_pow (Fin n) K
    rw [Fintype.card_fin] at hnat; exact_mod_cast hnat
  have hS_le : ∑ P ∈ S, ((P.parts.card.factorial : ℝ) / (P₀.parts.card.factorial : ℝ)) * g P ≤
      ((K.factorial : ℝ) * (S.card : ℝ)) / (P₀.parts.card.factorial : ℝ) * M :=
    (Finset.sum_le_card_nsmul S _ (((K.factorial : ℝ) / (P₀.parts.card.factorial : ℝ)) * M)
      fun P hP ↦ by
        rw [(Finset.mem_filter.mp hP).2]
        exact mul_le_mul_of_nonneg_left (hg P hP) (by positivity)).trans_eq
      (by rw [nsmul_eq_mul]; ring)
  exact hS_le.trans <| mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card
      (Finset.filter_subset_filter _ (Finset.erase_subset _ _)))) (by positivity)).trans
      hfac_bound) (by positivity)) hM

/-- Factorial-weighted sum bound over `K`-part partitions using `x ^ K₀ / K₀! ≤ exp x`. -/
theorem sum_filter_factorial_exp_le {n K₀ K : ℕ}
    {P₀ : Finpartition (Finset.univ : Finset (Fin n))} (hP₀_card : P₀.parts.card = K₀)
    {g : Finpartition (Finset.univ : Finset (Fin n)) → ℝ} {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 ≤ c)
    (hg : ∀ P ∈ (Finset.univ.erase P₀).filter (fun P ↦ P.parts.card = K),
      g P ≤ 2 * (a / b) ^ K₀ * c) :
    ∑ P ∈ (Finset.univ.erase P₀).filter (fun P ↦ P.parts.card = K),
        ((P.parts.card.factorial : ℝ) / (P₀.parts.card.factorial : ℝ)) * g P ≤
      2 * exp (a / b) * ((K : ℝ) ^ n * c) := by
  refine (sum_filter_card_parts_factorial_ratio_mul_le P₀ K (by positivity) hg).trans ?_
  rw [hP₀_card]
  exact (by ring : (K : ℝ) ^ n / (K₀.factorial : ℝ) * (2 * (a / b) ^ K₀ * c) =
    2 * ((a / b) ^ K₀ / (K₀.factorial : ℝ)) * ((K : ℝ) ^ n * c)).le.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_div_factorial_le_exp (div_nonneg ha hb.le) K₀) zero_le_two) (by positivity))

/-- Eventual constant-scaled polynomial-times-geometric upper bound `c * n ^ k * q ^ n < M`. -/
theorem eventually_mul_pow_geom_lt (k : ℕ) {c q M : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hM : 0 < M) : ∀ᶠ n : ℕ in atTop, c * ((n : ℝ) ^ k * q ^ n) < M :=
  (by simpa only [mul_zero] using (tendsto_pow_mul_geom k hq0 hq1).const_mul c :
    Tendsto (fun n : ℕ ↦ c * ((n : ℝ) ^ k * q ^ n)) atTop (nhds 0)).eventually (gt_mem_nhds hM)

/-- Uniform upper bound for a sum over a filtered subset of `Icc 1 n`. -/
theorem sum_filter_Icc_le_mul (n : ℕ) (p : ℕ → Prop) [DecidablePred p] {f : ℕ → ℝ} (M : ℝ)
    (hM : 0 ≤ M) (hf : ∀ K ∈ (Finset.Icc 1 n).filter p, f K ≤ M) :
    ∑ K ∈ (Finset.Icc 1 n).filter p, f K ≤ (n : ℝ) * M :=
  ((Finset.sum_le_card_nsmul _ _ M hf).trans_eq (nsmul_eq_mul _ _)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      ((Finset.card_filter_le _ _).trans_eq (by rw [Nat.card_Icc, Nat.add_sub_cancel_right]))) hM)

/-- For `0 ≤ x ≤ 1` and `1 ≤ d`, `x ^ d ≤ x`. -/
theorem pow_le_self_of_le_one {x : ℝ} {d : ℕ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hd : 1 ≤ d) :
    x ^ d ≤ x := by
  conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ']
  exact (mul_le_mul_of_nonneg_left (pow_le_one₀ hx0 hx1) hx0).trans_eq (mul_one _)

/-- Derive `n * ε / γ ≤ 1` and `exp ((K₀ - 1) * n * ε / γ) ≤ 2` from an `n² * B ≤ min 1 (log 2)`
bound on `ε / γ ≤ B`. -/
theorem small_and_exp_le_two {n K₀ : ℕ} (hn : 1 ≤ n) (hK₀_le : K₀ ≤ n) {ε γ B : ℝ}
    (hε : 0 < ε) (hγ : 0 < γ) (hbound : ε / γ ≤ B) (hsq : (n : ℝ) ^ 2 * B ≤ min 1 (log 2)) :
    (n : ℝ) * ε / γ ≤ 1 ∧ exp (((K₀ - 1 : ℕ) : ℝ) * ((n : ℝ) * ε / γ)) ≤ 2 := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hB_nn : 0 ≤ B := (div_pos hε hγ).le.trans hbound
  refine ⟨by rw [mul_div_assoc]; exact (mul_le_mul (by nlinarith) hbound (by positivity)
      (by positivity)).trans (hsq.trans (min_le_left _ _)), ?_⟩
  rw [← exp_log zero_lt_two]; refine exp_le_exp.mpr ?_; rw [mul_div_assoc]
  exact (mul_le_mul (Nat.cast_le.mpr (by omega : K₀ - 1 ≤ n))
    (mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg n)) (by positivity)
    (by positivity)).trans <| (by ring : (n : ℝ) * ((n : ℝ) * B) = (n : ℝ) ^ 2 * B).le.trans
    (hsq.trans (min_le_right _ _))

/-- Factor-two single-partition ratio bound combining `bsfUnnormWeight_div_le_single_ratio` with
`exp ((K₀ - 1) * (n * ε / γ)) ≤ 2`. -/
theorem single_ratio_two_bound {n K₀ : ℕ} [Nonempty (Fin n)] {C₁ C₂ δ lam ε γ : ℝ}
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hδ : 0 < δ) (hlam : 0 < lam) (hε : 0 < ε) (hγ : 0 < γ)
    (hexp : exp (((K₀ - 1 : ℕ) : ℝ) * ((n : ℝ) * ε / γ)) ≤ 2)
    {P₀ : Finpartition (Finset.univ : Finset (Fin n))} (hP₀_card : P₀.parts.card = K₀)
    {r : Fin n → ℝ} {f : Fin n → Fin n → ℝ} (hr : ∀ i, C₁ * δ ≤ r i ∧ r i ≤ C₂ * δ)
    (hf_symm : ∀ s t, f s t = f t s) (hf_nonneg : ∀ s t, s ≠ t → 0 ≤ f s t)
    (h_between : ∀ s t, ¬ sameClusterPartition P₀ s t → f s t ≤ ε)
    (h_within : ∀ s t, sameClusterPartition P₀ s t → s ≠ t → γ ≤ f s t)
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    bsfUnnormWeight r f lam P / bsfUnnormWeight r f lam P₀ ≤
      2 * ((δ * lam) ^ ((P.parts.card : ℤ) - (K₀ : ℤ)) * (C₂ ^ P.parts.card / C₁ ^ K₀) *
        (((n : ℝ) * ε) ^ ((P ⊓ P₀).parts.card - P.parts.card) /
          γ ^ ((P ⊓ P₀).parts.card - K₀))) := by
  have hb := bsfUnnormWeight_div_le_single_ratio hC₁ hδ hlam hε hγ hr hf_symm hf_nonneg
    h_between h_within (P := P)
  rw [Fintype.card_fin, hP₀_card] at hb
  exact hb.trans ((mul_le_mul_of_nonneg_left hexp (by positivity)).trans_eq (mul_comm _ _))

/-- Measurability of the composite sample-to-misclustering map `y ↦ bsfMisclusterProb ...`. -/
theorem bsf_comp_measurable {n : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴] {r : 𝒴 → ℝ}
    {k : 𝒴 → 𝒴 → ℝ} (hr : Measurable r) (hk : Measurable (Function.uncurry k)) (lam : ℝ)
    (P₀ : Finpartition (Finset.univ : Finset (Fin n))) :
    Measurable (fun y : Fin n → 𝒴 ↦
      bsfMisclusterProb (fun i ↦ r (y i)) (fun s t ↦ k (y s) (y t)) lam P₀) :=
  measurable_bsfMisclusterProb (fun i ↦ hr.comp (measurable_pi_apply i))
    (fun s t ↦ hk.comp ((measurable_pi_apply s).prodMk (measurable_pi_apply t))) lam P₀

/-- `[0, 1]` range bounds for the composite sample-to-misclustering map `y ↦ bsfMisclusterProb ...`.
-/
theorem bsf_comp_mem_Icc {n : ℕ} [Nonempty (Fin n)] {𝒴 : Type*} {r : 𝒴 → ℝ}
    {k : 𝒴 → 𝒴 → ℝ} {C₁ δ lam : ℝ} (hC₁ : 0 < C₁) (hδ : 0 < δ) (hlam : 0 < lam)
    (hr : ∀ x, C₁ * δ ≤ r x) (hsymm : ∀ x₁ x₂, k x₁ x₂ = k x₂ x₁) (hnn : ∀ x₁ x₂, 0 ≤ k x₁ x₂)
    (P₀ : Finpartition (Finset.univ : Finset (Fin n))) (y : Fin n → 𝒴) :
    0 ≤ bsfMisclusterProb (fun i ↦ r (y i)) (fun s t ↦ k (y s) (y t)) lam P₀ ∧
      bsfMisclusterProb (fun i ↦ r (y i)) (fun s t ↦ k (y s) (y t)) lam P₀ ≤ 1 :=
  ⟨bsfMisclusterProb_nonneg hlam.le (fun i ↦ (mul_pos hC₁ hδ).le.trans (hr (y i)))
      (fun s t ↦ hsymm (y s) (y t)) (fun s t _ ↦ hnn (y s) (y t)) P₀,
   bsfMisclusterProb_le_one hlam.le (fun i ↦ (mul_pos hC₁ hδ).le.trans (hr (y i)))
      (fun s t ↦ hsymm (y s) (y t)) (fun s t _ ↦ hnn (y s) (y t)) P₀⟩

end ElementaryHelpers

/-! ### 2. Uniform Deterministic Nice-Set Posterior Bound -/

section NiceSetDeterministicBound

/-- Decompose a sum over `Finset.univ.erase P₀` by the cluster count `K ∈ Finset.Icc 1 n`. -/
theorem sum_erase_eq_sum_Icc_filter {n : ℕ} (hn : 1 ≤ n)
    (P₀ : Finpartition (Finset.univ : Finset (Fin n)))
    (g : Finpartition (Finset.univ : Finset (Fin n)) → ℝ) :
    ∑ P ∈ Finset.univ.erase P₀, g P = ∑ K ∈ Finset.Icc 1 n,
      ∑ P ∈ (Finset.univ.erase P₀).filter (fun P ↦ P.parts.card = K), g P :=
  (Finset.sum_fiberwise_of_maps_to (fun P _ ↦ Finset.mem_Icc.mpr
    ⟨Finset.card_pos.mpr ⟨P.part ⟨0, by omega⟩, P.part_mem.mpr (Finset.mem_univ _)⟩,
     by simpa [Finset.card_univ] using P.card_parts_le_card⟩) g).symm

/-- Group a filtered sum over `Finset.univ.erase P₀` by predicate `p` on `P.parts.card`. -/
theorem sum_filter_Icc_group {n : ℕ} (hn : 1 ≤ n)
    (P₀ : Finpartition (Finset.univ : Finset (Fin n)))
    (g : Finpartition (Finset.univ : Finset (Fin n)) → ℝ) (p : ℕ → Prop) [DecidablePred p] :
    ∑ P ∈ (Finset.univ.erase P₀).filter (fun P ↦ p P.parts.card), g P =
      ∑ K ∈ (Finset.Icc 1 n).filter p,
        ∑ P ∈ (Finset.univ.erase P₀).filter (fun P ↦ P.parts.card = K), g P := by
  have h1 := sum_erase_eq_sum_Icc_filter hn P₀ (fun P ↦ if p P.parts.card then g P else 0)
  simp only [Finset.sum_filter] at h1 ⊢
  refine h1.trans (Finset.sum_congr rfl fun K _ ↦ ?_)
  by_cases hp : p K
  · simp only [hp, ↓reduceIte]
    exact Finset.sum_congr rfl fun P _ ↦ by by_cases hPK : P.parts.card = K <;> simp [hPK, hp]
  · simp only [hp, ↓reduceIte]
    exact Finset.sum_eq_zero fun P _ ↦ by by_cases hPK : P.parts.card = K <;> simp [hPK, hp]

private lemma eq_top_of_card_parts_eq_one {n : ℕ} [Nonempty (Fin n)]
    {P : Finpartition (Finset.univ : Finset (Fin n))} (hK : P.parts.card = 1) : P = ⊤ := by
  have htop : (⊤ : Finpartition (Finset.univ : Finset (Fin n))).parts = {Finset.univ} :=
    Finset.eq_singleton_iff_nonempty_unique_mem.mpr ⟨Finset.nonempty_iff_ne_empty.mpr
      fun h0 ↦ Finset.univ_nonempty.ne_empty (by
        have hsup := (⊤ : Finpartition (Finset.univ : Finset (Fin n))).sup_parts
        rw [h0, Finset.sup_empty] at hsup; exact hsup.symm),
      fun _ hA ↦ Finset.mem_singleton.mp (Finpartition.parts_top_subset _ hA)⟩
  obtain ⟨B, hB⟩ := Finset.card_eq_one.mp hK
  have hsup := P.sup_parts; rw [hB, Finset.sup_singleton, id_eq] at hsup
  exact Finpartition.ext (by rw [hB, hsup, htop])

private lemma ratio_pow_le_exp_neg_sqrt {x ι : ℝ} {n : ℕ} (hx : 0 ≤ x) (hι : 0 < ι)
    (hle : x + ι ≤ sqrt n) : (x / (x + ι)) ^ n ≤ exp (-ι * sqrt n) := by
  have hden : 0 < x + ι := by linarith
  have hle_exp : x / (x + ι) ≤ exp (-ι / (x + ι)) :=
    (by field_simp [hden.ne']; ring : x / (x + ι) = -ι / (x + ι) + 1).le.trans (add_one_le_exp _)
  have h1 : (x / (x + ι)) ^ n ≤ exp (-ι * (n : ℝ) / (x + ι)) :=
    (pow_le_pow_left₀ (by positivity) hle_exp n).trans_eq (by rw [← exp_nat_mul]; congr 1; ring)
  refine h1.trans (exp_le_exp.mpr ?_)
  have h2 : ι * sqrt n ≤ ι * (n : ℝ) / (x + ι) := by
    rw [le_div_iff₀ hden]
    exact (mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ ι * sqrt n)).trans_eq
      (by rw [mul_assoc, mul_self_sqrt (Nat.cast_nonneg n)])
  rw [neg_mul, neg_div]; linarith

section RatioFilterBounds

variable {n K₀ : ℕ} {C₁ C₂ δ lam ε γ : ℝ}
  {P₀ : Finpartition (Finset.univ : Finset (Fin n))}
  {w : Finpartition (Finset.univ : Finset (Fin n)) → ℝ}
  (hP₀_card : P₀.parts.card = K₀)
  (hw : ∀ P, w P ≤ 2 * ((δ * lam) ^ ((P.parts.card : ℤ) - (K₀ : ℤ)) *
    (C₂ ^ P.parts.card / C₁ ^ K₀) *
    (((n : ℝ) * ε) ^ ((P ⊓ P₀).parts.card - P.parts.card) / γ ^ ((P ⊓ P₀).parts.card - K₀))))
include hP₀_card hw

/-- Factorial-weighted sum bound for partitions with `K < K₀` parts. -/
theorem sum_filter_under_K₀_le {K : ℕ} (hKK₀ : K < K₀) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hδ : 0 < δ) (hlam : 0 < lam) (hε : 0 < ε) (hγ : 0 < γ) {R : ℝ} (hR : 0 ≤ R)
    (hR_ge : (n : ℝ) * (ε / (δ * lam)) ≤ R) (hR_le1 : R ≤ 1) (hsmall : (n : ℝ) * ε / γ ≤ 1) :
    ∑ P ∈ (Finset.univ.erase P₀).filter (fun P ↦ P.parts.card = K),
        ((P.parts.card.factorial : ℝ) / (P₀.parts.card.factorial : ℝ)) * w P ≤
      2 * exp (max C₂ 1 / C₁) * ((K : ℝ) ^ n * R) := by
  let C₂m : ℝ := max C₂ 1; let d : ℕ := K₀ - K
  refine (sum_filter_factorial_exp_le (c := R ^ d) hP₀_card (by positivity) hC₁ (by positivity)
    fun P hP ↦ by
      have hb := hw P; rw [(Finset.mem_filter.mp hP).2] at hb
      have hKstar_ge : K₀ ≤ (P ⊓ P₀).parts.card := hP₀_card ▸ card_le_card_inf_right P P₀
      have hC₂_pow : C₂ ^ K ≤ C₂m ^ K₀ := (pow_le_pow_left₀ hC₂.le (le_max_left _ _) K).trans
        (pow_le_pow_right₀ (le_max_right _ _) hKK₀.le)
      rw [show 2 * ((δ * lam) ^ ((K : ℤ) - (K₀ : ℤ)) * (C₂ ^ K / C₁ ^ K₀) *
            (((n : ℝ) * ε) ^ ((P ⊓ P₀).parts.card - K) / γ ^ ((P ⊓ P₀).parts.card - K₀))) =
          2 * (C₂ ^ K / C₁ ^ K₀) * (((n : ℝ) * (ε / (δ * lam))) ^ d *
            ((n : ℝ) * ε / γ) ^ ((P ⊓ P₀).parts.card - K₀)) by
        simp only [show (K : ℤ) - (K₀ : ℤ) = -(d : ℤ) by dsimp only [d]; omega, zpow_neg,
          zpow_natCast, show (P ⊓ P₀).parts.card - K = ((P ⊓ P₀).parts.card - K₀) + d by omega,
          pow_add, mul_pow, div_pow]
        field_simp [hδ.ne', hlam.ne', hγ.ne']] at hb
      exact hb.trans <| (mul_le_mul (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hC₂_pow (pow_pos hC₁ _).le) zero_le_two)
        (mul_le_mul (pow_le_pow_left₀ (by positivity) hR_ge d)
          (pow_le_one₀ (by positivity) hsmall) (by positivity) (by positivity))
        (by positivity) (by positivity)).trans_eq (by rw [div_pow]; ring)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_self_of_le_one hR hR_le1 (by omega)) (by positivity)) (by positivity))

/-- Factorial-weighted sum bound for partitions with `K = K₀` parts (`P ≠ P₀`). -/
theorem sum_filter_eq_K₀_le (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hε : 0 < ε) (hγ : 0 < γ)
    (hsmall : (n : ℝ) * ε / γ ≤ 1) :
    ∑ P ∈ (Finset.univ.erase P₀).filter (fun P ↦ P.parts.card = K₀),
        ((P.parts.card.factorial : ℝ) / (P₀.parts.card.factorial : ℝ)) * w P ≤
      2 * exp (C₂ / C₁) * ((K₀ : ℝ) ^ n * ((n : ℝ) * ε / γ)) :=
  sum_filter_factorial_exp_le hP₀_card hC₂.le hC₁ (by positivity) fun P hP ↦ by
    obtain ⟨hmem_e, hPK⟩ := Finset.mem_filter.mp hP
    have hKstar_ge : K₀ + 1 ≤ (P ⊓ P₀).parts.card := hP₀_card ▸
      card_parts_add_one_le_card_inf_of_ne (hPK.trans hP₀_card.symm)
        (Finset.mem_erase.mp hmem_e).1
    have hb := hw P; rw [hPK, sub_self, zpow_zero, one_mul, ← div_pow, ← div_pow] at hb
    exact hb.trans <| (by ring : 2 * ((C₂ / C₁) ^ K₀ *
      ((n : ℝ) * ε / γ) ^ ((P ⊓ P₀).parts.card - K₀)) =
      2 * (C₂ / C₁) ^ K₀ * ((n : ℝ) * ε / γ) ^ ((P ⊓ P₀).parts.card - K₀)).le.trans
      (mul_le_mul_of_nonneg_left (pow_le_self_of_le_one (by positivity) hsmall (by omega))
        (by positivity))

/-- Factorial-weighted sum bound for partitions with `K > K₀` parts. -/
theorem sum_filter_over_K₀_le {K : ℕ} (hKK₀ : K₀ < K) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hδ : 0 < δ) (hlam : 0 < lam) (hε : 0 < ε) (hγ : 0 < γ) {R : ℝ} (hR : 0 ≤ R)
    (hR_ge : C₂ * ((δ * lam) / γ) ≤ R) (hsmall : (n : ℝ) * ε / γ ≤ 1) :
    ∑ P ∈ (Finset.univ.erase P₀).filter (fun P ↦ P.parts.card = K),
        ((P.parts.card.factorial : ℝ) / (P₀.parts.card.factorial : ℝ)) * w P ≤
      2 * exp (C₂ / C₁) * ((K : ℝ) ^ n * R ^ (K - K₀)) := by
  let d : ℕ := K - K₀
  refine sum_filter_factorial_exp_le hP₀_card hC₂.le hC₁ (by positivity) fun P hP ↦ ?_
  have hPK : P.parts.card = K := (Finset.mem_filter.mp hP).2
  have hb := hw P; rw [hPK] at hb
  have hKstar_ge : K ≤ (P ⊓ P₀).parts.card := hPK ▸ card_le_card_inf_left P P₀
  rw [show 2 * ((δ * lam) ^ ((K : ℤ) - (K₀ : ℤ)) * (C₂ ^ K / C₁ ^ K₀) *
        (((n : ℝ) * ε) ^ ((P ⊓ P₀).parts.card - K) / γ ^ ((P ⊓ P₀).parts.card - K₀))) =
      2 * (C₂ / C₁) ^ K₀ * ((C₂ * ((δ * lam) / γ)) ^ d *
        ((n : ℝ) * ε / γ) ^ ((P ⊓ P₀).parts.card - K)) by
    rw [show (K : ℤ) - (K₀ : ℤ) = (d : ℤ) by dsimp only [d]; omega, zpow_natCast,
      show (P ⊓ P₀).parts.card - K₀ = ((P ⊓ P₀).parts.card - K) + d by omega,
      show K = K₀ + d by omega, pow_add, pow_add]
    simp only [div_pow, mul_pow]; field_simp [hC₁.ne', hγ.ne']] at hb
  exact hb.trans <| (mul_le_mul_of_nonneg_left
    (mul_le_mul (pow_le_pow_left₀ (by positivity) hR_ge d) (pow_le_one₀ (by positivity) hsmall)
      (by positivity) (by positivity)) (by positivity)).trans_eq (by ring)

end RatioFilterBounds

private lemma single_cluster_miscluster_bound {n : ℕ} (hn : 1 ≤ n)
    {C₁ C₂ c₁ c₂ ι₁ ι₂ δ lam : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hc₂ : 0 < c₂) (hι₂ : 0 < ι₂)
    (hδ : 0 < δ) (hlam : 0 < lam) (hn_large : C₂ * c₂ ≤ (n : ℝ))
    {P₀ : Finpartition (Finset.univ : Finset (Fin n))} (hK₀ : P₀.parts.card = 1)
    {r : Fin n → ℝ} {f : Fin n → Fin n → ℝ} (hr : ∀ i, C₁ * δ ≤ r i ∧ r i ≤ C₂ * δ)
    (hf_symm : ∀ s t, f s t = f t s) (hf_nonneg : ∀ s t, s ≠ t → 0 ≤ f s t)
    (hnice : InNiceSetFin P₀ f δ lam c₁ c₂ ι₁ ι₂) :
    bsfMisclusterProb r f lam P₀ ≤ (C₂ / C₁) * (n : ℝ) * (2 / (2 + ι₂)) ^ n := by
  have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hnice1 := (inNiceSetFin_of_card_eq_one hK₀ f δ lam c₁ c₂ ι₁ ι₂).mp hnice
  let γ : ℝ := (δ * lam) / (c₂ * (2 + ι₂) ^ (-(n : ℤ)))
  have hbase₂ : 0 < 2 + ι₂ := by linarith
  have hγ_pos : 0 < γ := div_pos (mul_pos hδ hlam) (mul_pos hc₂ (zpow_pos hbase₂ _))
  have h_within : ∀ s t : Fin n, s ≠ t → γ ≤ f s t := fun s t hne ↦ by
    obtain ⟨hf_pos, hle⟩ := hnice1 s t hne; dsimp only [γ]
    rw [div_le_iff₀ (mul_pos hc₂ (zpow_pos hbase₂ _))]; rw [div_le_iff₀ hf_pos] at hle; linarith
  have hw₀ := bsfUnnormWeight_pos_of_within_pos (P₀ := P₀) hC₁ hδ hlam hγ_pos
    (fun i ↦ (hr i).1) hf_symm (fun s t _ hne ↦ h_within s t hne)
  have hsum_le := bsfMisclusterProb_le_sum_ratio hlam.le
    (fun i ↦ (mul_pos hC₁ hδ).le.trans (hr i).1) hf_symm hf_nonneg hw₀
  rw [sum_erase_eq_sum_Icc_filter hn P₀] at hsum_le
  refine hsum_le.trans <| (Finset.sum_le_card_nsmul _ _ ((C₂ / C₁) * (2 / (2 + ι₂)) ^ n)
    fun K hK_mem ↦ ?_).trans_eq
    (by rw [Nat.card_Icc, Nat.add_sub_cancel_right, nsmul_eq_mul]; ring)
  obtain ⟨hK_ge1, _⟩ := Finset.mem_Icc.mp hK_mem
  by_cases hK1 : K = 1
  · rw [Finset.filter_eq_empty_iff.mpr fun P hP hPK ↦ (Finset.mem_erase.mp hP).1
      ((eq_top_of_card_parts_eq_one (hPK.trans hK1)).trans
        (eq_top_of_card_parts_eq_one hK₀).symm), Finset.sum_empty]; positivity
  · have hK2 : 2 ≤ K := by omega
    let M : ℝ := (δ * lam / ((n : ℝ) * γ)) ^ (K - 1) * (C₂ ^ K / C₁)
    refine (sum_filter_card_parts_factorial_ratio_mul_le P₀ K (by positivity : 0 ≤ M) fun P hP ↦
      by simpa only [Fintype.card_fin, (Finset.mem_filter.mp hP).2] using
        bsfUnnormWeight_div_le_single_cluster hK₀ hC₁ hδ hlam hγ_pos hr hf_symm
          h_within (P := P)).trans ?_
    rw [hK₀, Nat.factorial_one, Nat.cast_one, div_one]; dsimp only [M]
    rw [show δ * lam / ((n : ℝ) * γ) = (c₂ / (n : ℝ)) * (1 / (2 + ι₂) ^ n) by
      dsimp only [γ]; rw [zpow_neg, zpow_natCast, one_div]
      field_simp [(mul_pos hδ hlam).ne', (Nat.cast_pos.mpr hn).ne', hc₂.ne',
        (pow_pos hbase₂ n).ne']]
    have hC₂c₂_le : C₂ * (c₂ / (n : ℝ)) ≤ 1 := by
      rw [mul_div_assoc', div_le_one (Nat.cast_pos.mpr hn)]; exact hn_large
    rw [show (K : ℝ) ^ n * (((c₂ / (n : ℝ)) * (1 / (2 + ι₂) ^ n)) ^ (K - 1) * (C₂ ^ K / C₁)) =
      (C₂ / C₁) * (C₂ * (c₂ / (n : ℝ))) ^ (K - 1) * ((K : ℝ) / (2 + ι₂) ^ (K - 1)) ^ n by
      rw [show C₂ ^ K = C₂ * C₂ ^ (K - 1) by
        conv_lhs => rw [← Nat.sub_add_cancel hK_ge1, pow_succ'], mul_pow, mul_pow, one_div,
        inv_pow, ← pow_mul, mul_comm n (K - 1), pow_mul, div_pow]; ring]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_one₀ (by positivity) hC₂c₂_le)
      (by positivity)) (pow_le_pow_left₀ (by positivity) (div_pow_sub_one_le_two_div hK2 hι₂) n)
      (by positivity) (by positivity)).trans_eq (by ring)

private lemma ratio_under_K₀_le_exp {n K₀ K : ℕ} (hK₀2 : 2 ≤ K₀) (hKK₀ : K < K₀) {ι₁ : ℝ}
    (hι₁ : 0 < ι₁) (hK₀_sqrt : (K₀ : ℝ) + ι₁ ≤ sqrt n) :
    (K : ℝ) ^ n / ((K₀ : ℝ) - 1 + ι₁) ^ n ≤ exp (-ι₁ * sqrt n) := by
  have hK₀_real : (2 : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast hK₀2
  have hK_le : (K : ℝ) ≤ (K₀ : ℝ) - 1 := by
    have hcast : (K : ℝ) ≤ ((K₀ - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    rwa [Nat.cast_sub (by omega : 1 ≤ K₀), Nat.cast_one] at hcast
  rw [← div_pow]
  exact (pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) (by linarith))
    (div_le_div_of_nonneg_right hK_le (by linarith)) n).trans
    (ratio_pow_le_exp_neg_sqrt (by linarith) hι₁ (by linarith))

private lemma ratio_over_K₀_le_exp {n K₀ K : ℕ} (hK₀2 : 2 ≤ K₀) (hKK₀ : K₀ < K) {b ι₂ : ℝ}
    (hb : 0 ≤ b) (hι₂ : 0 < ι₂) (hb_le : b * (3 / 4 : ℝ) ^ n ≤ 1)
    (hK₀_sqrt : (K₀ : ℝ) + 1 + ι₂ ≤ sqrt n) :
    (K : ℝ) ^ n * (b / ((K₀ : ℝ) + 1 + ι₂) ^ n) ^ (K - K₀) ≤ b * exp (-ι₂ * sqrt n) := by
  let B₂ : ℝ := (K₀ : ℝ) + 1 + ι₂; let d : ℕ := K - K₀
  have hd_ge1 : 1 ≤ d := by omega
  have h1 := add_div_pow_le_mul_three_fourths_pow (by omega : 1 ≤ K₀) hd_ge1 hι₂
  rw [← show K = K₀ + d by omega] at h1
  have hb_split : b ^ d = b * b ^ (d - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hd_ge1, pow_succ']
  calc (K : ℝ) ^ n * (b / B₂ ^ n) ^ d = b ^ d * ((K : ℝ) / B₂ ^ d) ^ n := by
        rw [div_pow, div_pow, ← pow_mul, mul_comm n d, pow_mul]; ring
    _ ≤ b * (b * (3 / 4 : ℝ) ^ n) ^ (d - 1) * (((K₀ : ℝ) + 1) / B₂) ^ n :=
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 n)
          (by positivity)).trans_eq (by
          rw [hb_split, mul_pow, ← pow_mul, mul_comm (d - 1) n, pow_mul, mul_pow]; ring)
    _ ≤ b * exp (-ι₂ * sqrt n) := (mul_le_mul
        (mul_le_mul_of_nonneg_left (pow_le_one₀ (by positivity) hb_le) hb)
        (ratio_pow_le_exp_neg_sqrt (by positivity) hι₂ hK₀_sqrt)
        (by positivity) (by positivity)).trans_eq (by ring)

/-- Uniform deterministic nice-set posterior upper bound: under `K₀ n = o(√n)` and fixed positive
constants `(C₁, C₂, c₁, c₂, ι₁, ι₂)`, there exists a deterministic sequence `U n ≥ 0` with
`U n → 0` bounding `bsfMisclusterProb r f lam P₀ ≤ U n` uniformly on `InNiceSetFin`. -/
theorem bsfMisclusterProb_le_of_inNiceSetFin_tendsto_zero
    {K₀ : ℕ → ℕ} (hK₀ : SatisfiesAssump2 K₀) {C₁ C₂ c₁ c₂ ι₁ ι₂ : ℝ}
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hι₁ : 0 < ι₁) (hι₂ : 0 < ι₂) :
    ∃ U : ℕ → ℝ, (∀ n, 0 ≤ U n) ∧ Filter.Tendsto U Filter.atTop (nhds 0) ∧
      ∀ᶠ n in Filter.atTop, ∀ (P₀ : Finpartition (Finset.univ : Finset (Fin n)))
        (r : Fin n → ℝ) (f : Fin n → Fin n → ℝ) (δ lam : ℝ),
        P₀.parts.card = K₀ n → 0 < δ → 0 < lam →
        (∀ i, C₁ * δ ≤ r i ∧ r i ≤ C₂ * δ) →
        (∀ s t, f s t = f t s) → (∀ s t, s ≠ t → 0 ≤ f s t) →
        InNiceSetFin P₀ f δ lam c₁ c₂ ι₁ ι₂ → bsfMisclusterProb r f lam P₀ ≤ U n := by
  let C₂m : ℝ := max C₂ 1; let b : ℝ := max (c₂ * C₂m) 1
  let q₀ : ℝ := 2 / (2 + ι₂); let q₁ : ℝ := 1 / (1 + ι₁)
  let U₀ : ℕ → ℝ := fun n ↦ (C₂ / C₁) * (n : ℝ) * q₀ ^ n
  let U₁ : ℕ → ℝ := fun n ↦
    2 * exp (C₂m / C₁) * (c₁ + 1) * ((n : ℝ) ^ 2 * exp (-ι₁ * sqrt n))
  let U₂ : ℕ → ℝ := fun n ↦ 2 * exp (C₂ / C₁) * c₁ * c₂ * ((n : ℝ) * q₁ ^ n)
  let U₃ : ℕ → ℝ := fun n ↦ 2 * exp (C₂ / C₁) * b * ((n : ℝ) * exp (-ι₂ * sqrt n))
  let U : ℕ → ℝ := fun n ↦ U₀ n + (U₁ n + U₂ n + U₃ n)
  have hq₀_nn : 0 ≤ q₀ := by dsimp only [q₀]; positivity
  have hq₀_lt1 : q₀ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hq₁_nn : 0 ≤ q₁ := by dsimp only [q₁]; positivity
  have hq₁_lt1 : q₁ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hU_lim : Tendsto U atTop (nhds 0) := by
    simpa only [U, U₀, U₁, U₂, U₃, pow_one, mul_zero, mul_assoc, add_zero] using
      ((tendsto_pow_mul_geom 1 hq₀_nn hq₀_lt1).const_mul (C₂ / C₁)).add
        ((((tendsto_pow_mul_exp_neg_sqrt 2 hι₁).const_mul (2 * exp (C₂m / C₁) * (c₁ + 1))).add
          ((tendsto_pow_mul_geom 1 hq₁_nn hq₁_lt1).const_mul (2 * exp (C₂ / C₁) * c₁ * c₂))).add
          ((tendsto_pow_mul_exp_neg_sqrt 1 hι₂).const_mul (2 * exp (C₂ / C₁) * b)))
  have hK₀_half : ∀ᶠ (n : ℕ) in atTop, (K₀ n : ℝ) ≤ (1 / 2 : ℝ) * sqrt (n : ℝ) :=
    (satisfiesAssump2_iff K₀).mp hK₀ |>.eventually_le
      (eventually_ge_atTop 1 |>.mono fun _ hn ↦ sqrt_pos.mpr (Nat.cast_pos.mpr hn)) (by norm_num)
  have hconst_sqrt : ∀ c : ℝ, ∀ᶠ (n : ℕ) in atTop, c ≤ (1 / 2 : ℝ) * sqrt (n : ℝ) := fun c ↦ by
    obtain ⟨N, hN⟩ := exists_nat_ge (max 1 ((2 * max c 0) ^ 2))
    filter_upwards [eventually_ge_atTop N] with n hn
    have hle : 2 * max c 0 ≤ sqrt (n : ℝ) :=
      (sqrt_sq (by positivity : 0 ≤ 2 * max c 0)).symm.trans_le
        (sqrt_le_sqrt ((le_max_right _ _).trans (hN.trans (Nat.cast_le.mpr hn))))
    linarith [le_max_left c 0]
  have hmax_nc1 : ∀ n : ℕ, 1 ≤ n → max ((n : ℝ) * c₁) 1 ≤ (c₁ + 1) * (n : ℝ) := fun n hn ↦ by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    exact max_le (by linarith) (by linarith [mul_pos hc₁ (zero_lt_one.trans_le hn1)])
  have hev_n2_q1 : ∀ᶠ (n : ℕ) in atTop, (n : ℝ) ^ 2 * (c₁ * c₂ * q₁ ^ n) ≤ min 1 (log 2) :=
    (eventually_mul_pow_geom_lt 2 (c := c₁ * c₂) hq₁_nn hq₁_lt1
      (lt_min zero_lt_one (log_pos one_lt_two))).mono fun _ hlt ↦ by linarith
  have hev_a : ∀ᶠ (n : ℕ) in atTop, max ((n : ℝ) * c₁) 1 * q₁ ^ n ≤ 1 := by
    filter_upwards [eventually_ge_atTop 1,
      eventually_mul_pow_geom_lt 1 (c := c₁ + 1) hq₁_nn hq₁_lt1 zero_lt_one] with n hn hlt
    rw [pow_one] at hlt
    exact (mul_le_mul_of_nonneg_right (hmax_nc1 n hn) (pow_nonneg hq₁_nn n)).trans (by linarith)
  obtain ⟨N_c, hN_c⟩ := exists_nat_ge (max 1 (C₂ * c₂))
  refine ⟨U, fun _ ↦ by dsimp only [U, U₀, U₁, U₂, U₃, C₂m, b, q₀, q₁]; positivity, hU_lim, ?_⟩
  filter_upwards [eventually_ge_atTop N_c, hK₀_half, hconst_sqrt ι₁, hconst_sqrt (1 + ι₂),
    hev_n2_q1, hev_a, (eventually_mul_pow_geom_lt 0 (c := b) (q := 3 / 4) (by norm_num)
      (by norm_num) zero_lt_one).mono fun _ h ↦ by simpa only [pow_zero, one_mul] using h.le] with
    n hn_Nc hK₀_h hι₁_s hι₂_s hn2_q1 ha_q1 hb_34
    P₀ r f δ lam hP₀_card hδ hlam hr hf_symm hf_nonneg hnice
  have hn1 : 1 ≤ n := by
    exact_mod_cast (le_max_left 1 (C₂ * c₂)).trans (hN_c.trans (Nat.cast_le.mpr hn_Nc))
  have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hP₀_pos : 1 ≤ P₀.parts.card :=
    Finset.card_pos.mpr ⟨P₀.part ⟨0, by omega⟩, P₀.part_mem.mpr (Finset.mem_univ _)⟩
  rcases eq_or_lt_of_le (show 1 ≤ K₀ n by omega) with hK₀_eq1 | hK₀_gt1
  · have hsingle := single_cluster_miscluster_bound hn1 hC₁ hC₂ hc₂ hι₂ hδ hlam
      ((le_max_right 1 (C₂ * c₂)).trans (hN_c.trans (Nat.cast_le.mpr hn_Nc)))
      (hP₀_card.trans hK₀_eq1.symm) hr hf_symm hf_nonneg hnice
    have : 0 ≤ U₁ n + U₂ n + U₃ n := by dsimp only [U₁, U₂, U₃, C₂m, b, q₁]; positivity
    dsimp only [U, U₀, q₀]; linarith
  · have hK₀2 : 2 ≤ K₀ n := by omega
    let B₁ : ℝ := (K₀ n : ℝ) - 1 + ι₁; let B₂ : ℝ := (K₀ n : ℝ) + 1 + ι₂
    let ε : ℝ := c₁ * (δ * lam) * B₁ ^ (-(n : ℤ))
    let γ : ℝ := (δ * lam) / (c₂ * B₂ ^ (-(n : ℤ)))
    have hK₀_real : (2 : ℝ) ≤ (K₀ n : ℝ) := by exact_mod_cast hK₀2
    have hbase₁ : 0 < B₁ := by dsimp only [B₁]; linarith
    have hbase₂ : 0 < B₂ := by dsimp only [B₂]; linarith
    have hdl := mul_pos hδ hlam
    have hε_pos := mul_pos (mul_pos hc₁ hdl) (zpow_pos hbase₁ (-(n : ℤ)))
    have hγ_pos := div_pos hdl (mul_pos hc₂ (zpow_pos hbase₂ (-(n : ℤ))))
    obtain ⟨hnice_b, hnice_w⟩ := (inNiceSetFin_iff P₀ f δ lam c₁ c₂ ι₁ ι₂).mp hnice
    have h_between : ∀ s t : Fin n, ¬ sameClusterPartition P₀ s t → f s t ≤ ε := fun s t hnot ↦ by
      have hb := hnice_b s t hnot; rw [hP₀_card, div_le_iff₀ hdl] at hb; dsimp only [ε, B₁]
      linarith
    have h_within : ∀ s t : Fin n, sameClusterPartition P₀ s t → s ≠ t → γ ≤ f s t :=
      fun s t hsc hne ↦ by
        obtain ⟨hf_pos, hw⟩ := hnice_w s t hsc hne; rw [hP₀_card, div_le_iff₀ hf_pos] at hw
        dsimp only [γ, B₂]; rw [div_le_iff₀ (mul_pos hc₂ (zpow_pos hbase₂ _))]; linarith
    have hεγ_eq : ε / γ = c₁ * c₂ * (B₁ * B₂) ^ (-(n : ℤ)) := by
      dsimp only [ε, γ]; rw [mul_zpow]
      field_simp [hdl.ne', hc₂.ne', (zpow_pos hbase₂ (-(n : ℤ))).ne']
    have hεγ_q1 : ε / γ ≤ c₁ * c₂ * q₁ ^ n := by
      rw [hεγ_eq, zpow_neg, zpow_natCast]; dsimp only [q₁]; rw [one_div, inv_pow]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos (by linarith) n)
        (pow_le_pow_left₀ (by linarith) (by dsimp only [B₁, B₂]; nlinarith) n)) (by positivity)
    have hK₀_le_n : K₀ n ≤ n :=
      hP₀_card ▸ by simpa [Finset.card_univ] using P₀.card_parts_le_card
    obtain ⟨hsmall, hexp_le⟩ := small_and_exp_le_two hn1 hK₀_le_n hε_pos hγ_pos hεγ_q1 hn2_q1
    have hw_bnd := single_ratio_two_bound hC₁ hC₂ hδ hlam hε_pos hγ_pos hexp_le hP₀_card hr
      hf_symm hf_nonneg h_between h_within
    have hw₀ := bsfUnnormWeight_pos_of_within_pos hC₁ hδ hlam hγ_pos
      (fun i ↦ (hr i).1) hf_symm h_within
    have hsum_le := bsfMisclusterProb_le_sum_ratio hlam.le
      (fun i ↦ (mul_pos hC₁ hδ).le.trans (hr i).1) hf_symm hf_nonneg hw₀
    rw [sum_erase_eq_sum_Icc_filter hn1 P₀] at hsum_le
    let fK : ℕ → ℝ := fun K ↦ ∑ P ∈ (Finset.univ.erase P₀).filter (fun P ↦ P.parts.card = K),
      ((P.parts.card.factorial : ℝ) / (P₀.parts.card.factorial : ℝ)) *
        (bsfUnnormWeight r f lam P / bsfUnnormWeight r f lam P₀)
    have hsplit : ∑ K ∈ Finset.Icc 1 n, fK K =
        (∑ K ∈ (Finset.Icc 1 n).filter (· < K₀ n), fK K) +
        (∑ K ∈ (Finset.Icc 1 n).filter (· = K₀ n), fK K) +
        (∑ K ∈ (Finset.Icc 1 n).filter (K₀ n < ·), fK K) := by
      simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun K _ ↦ ?_
      rcases lt_trichotomy K (K₀ n) with h | rfl | h
      · simp [h, h.ne, lt_asymm h]
      · simp
      · simp [h, h.ne', lt_asymm h]
    have hS1 : ∑ K ∈ (Finset.Icc 1 n).filter (· < K₀ n), fK K ≤ U₁ n := by
      let a : ℝ := max ((n : ℝ) * c₁) 1
      have hR_ge : (n : ℝ) * (ε / (δ * lam)) ≤ a / B₁ ^ n := by
        dsimp only [ε]; rw [zpow_neg, zpow_natCast,
          show (n : ℝ) * (c₁ * (δ * lam) * (B₁ ^ n)⁻¹ / (δ * lam)) = ((n : ℝ) * c₁) / B₁ ^ n by
            field_simp [hdl.ne']]
        exact div_le_div_of_nonneg_right (le_max_left _ _) (pow_pos hbase₁ n).le
      have hR_le1 : a / B₁ ^ n ≤ 1 := by
        have h1 : a * (1 / (1 + ι₁)) ^ n ≤ 1 := ha_q1
        rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_one (pow_pos (by linarith) n)] at h1
        exact (div_le_one (pow_pos hbase₁ n)).mpr
          (h1.trans (pow_le_pow_left₀ (by linarith) (by dsimp only [B₁]; linarith) n))
      let term1 : ℝ := 2 * exp (C₂m / C₁) * a * exp (-ι₁ * sqrt n)
      refine (sum_filter_Icc_le_mul n (· < K₀ n) term1 (by dsimp only [term1]; positivity)
        fun K hK ↦ (sum_filter_under_K₀_le hP₀_card hw_bnd (Finset.mem_filter.mp hK).2 hC₁ hC₂
          hδ hlam hε_pos hγ_pos (by positivity) hR_ge hR_le1 hsmall).trans <|
          (by ring : 2 * exp (C₂m / C₁) * ((K : ℝ) ^ n * (a / B₁ ^ n)) =
            2 * exp (C₂m / C₁) * a * ((K : ℝ) ^ n / B₁ ^ n)).le.trans
          (mul_le_mul_of_nonneg_left
            (ratio_under_K₀_le_exp hK₀2 (Finset.mem_filter.mp hK).2 hι₁ (by linarith))
            (by positivity))).trans ?_
      dsimp only [term1, U₁]
      exact (by ring : (n : ℝ) * (2 * exp (C₂m / C₁) * a * exp (-ι₁ * sqrt n)) =
        2 * exp (C₂m / C₁) * exp (-ι₁ * sqrt n) * ((n : ℝ) * a)).le.trans
        ((mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hmax_nc1 n hn1) (Nat.cast_nonneg n))
          (by positivity)).trans_eq (by ring))
    have hS2 : ∑ K ∈ (Finset.Icc 1 n).filter (· = K₀ n), fK K ≤ U₂ n := by
      have hratio_pow : (K₀ n : ℝ) ^ n * (B₁ * B₂) ^ (-(n : ℤ)) ≤ q₁ ^ n := by
        rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, ← div_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ n
        dsimp only [B₁, B₂, q₁]; rw [div_le_div_iff₀ (mul_pos hbase₁ hbase₂) (by linarith)]
        nlinarith
      have hflt : (Finset.Icc 1 n).filter (· = K₀ n) = {K₀ n} := by
        ext K; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨by omega, by omega⟩, h⟩⟩
      rw [hflt, Finset.sum_singleton]
      exact (sum_filter_eq_K₀_le hP₀_card hw_bnd hC₁ hC₂ hε_pos hγ_pos hsmall).trans <|
        (by rw [mul_div_assoc, hεγ_eq]; ring :
          2 * exp (C₂ / C₁) * ((K₀ n : ℝ) ^ n * ((n : ℝ) * ε / γ)) =
          2 * exp (C₂ / C₁) * c₁ * c₂ *
            ((n : ℝ) * ((K₀ n : ℝ) ^ n * (B₁ * B₂) ^ (-(n : ℤ))))).le.trans
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hratio_pow (Nat.cast_nonneg n)) (by positivity))
    have hS3 : ∑ K ∈ (Finset.Icc 1 n).filter (K₀ n < ·), fK K ≤ U₃ n := by
      have hC₂_dl : C₂ * ((δ * lam) / γ) ≤ b / B₂ ^ n := by
        rw [show (δ * lam) / γ = c₂ * B₂ ^ (-(n : ℤ)) from div_div_cancel₀ hdl.ne',
          zpow_neg, zpow_natCast]
        exact (by ring : C₂ * (c₂ * (B₂ ^ n)⁻¹) = (C₂ * c₂) / B₂ ^ n).le.trans
          (div_le_div_of_nonneg_right ((mul_comm _ _).le.trans
            ((mul_le_mul_of_nonneg_left (le_max_left _ _) hc₂.le).trans (le_max_left _ _)))
            (pow_pos hbase₂ n).le)
      let term3 : ℝ := 2 * exp (C₂ / C₁) * b * exp (-ι₂ * sqrt n)
      exact (sum_filter_Icc_le_mul n (K₀ n < ·) term3 (by dsimp only [term3]; positivity)
        fun K hK ↦ (sum_filter_over_K₀_le hP₀_card hw_bnd (Finset.mem_filter.mp hK).2 hC₁ hC₂
          hδ hlam hε_pos hγ_pos (by positivity) hC₂_dl hsmall).trans
          ((mul_le_mul_of_nonneg_left (ratio_over_K₀_le_exp hK₀2 (Finset.mem_filter.mp hK).2
            (by positivity) hι₂ hb_34 (by linarith)) (by positivity)).trans_eq
            (by dsimp only [term3]; ring))).trans_eq (by dsimp only [term3, U₃]; ring)
    have : 0 ≤ U₀ n := by dsimp only [U₀]; positivity
    dsimp only [U]; linarith [hsum_le.trans_eq hsplit]

end NiceSetDeterministicBound

/-! ### 3. Lemma 3.3 (`lem:subset`) — Posterior Concentration on Nice Sets -/

section Lemma33

/-- Lemma 3.3 (`lem:subset`, sequence form): for any triangular sample array `y ∈ niceSetInf`,
the BSF posterior misclustering probability converges to `0` as `n → ∞`. -/
theorem tendsto_bsfMisclusterProb_of_inNiceSetInf {𝒴 : ℕ → Type*}
    {P₀ : ∀ n, Finpartition (Finset.univ : Finset (Fin n))}
    {r : ∀ n, 𝒴 n → ℝ} {k : ∀ n, 𝒴 n → 𝒴 n → ℝ} {δ lam : ℕ → ℝ}
    {y : ∀ n, Fin n → 𝒴 n} (hy : y ∈ niceSetInf P₀ k δ lam)
    (hAssump1 : SatisfiesAssump1On r δ y)
    (hAssump2 : SatisfiesAssump2 (fun n ↦ (P₀ n).parts.card))
    (hpos : ∀ᶠ n in Filter.atTop, 0 < δ n ∧ 0 < lam n)
    (hsymm : ∀ᶠ n in Filter.atTop, ∀ s t : Fin n, k n (y n s) (y n t) = k n (y n t) (y n s))
    (hnonneg : ∀ᶠ n in Filter.atTop, ∀ s t : Fin n, s ≠ t → 0 ≤ k n (y n s) (y n t)) :
    Filter.Tendsto
      (fun n ↦ bsfMisclusterProb (fun i ↦ r n (y n i)) (fun s t ↦ k n (y n s) (y n t))
        (lam n) (P₀ n)) Filter.atTop (nhds 0) := by
  obtain ⟨C₁, hC₁, C₂, hC₂, hr_ev⟩ := (satisfiesAssump1On_iff r δ y).mp hAssump1
  obtain ⟨c₁, hc₁, c₂, hc₂, ι₁, hι₁, ι₂, hι₂, hnice_ev⟩ :=
    (inNiceSetInf_iff P₀ (fun n s t ↦ k n (y n s) (y n t)) δ lam).mp
      ((mem_niceSetInf_iff P₀ k δ lam y).mp hy)
  obtain ⟨U, _, hU_lim, hU_ev⟩ :=
    bsfMisclusterProb_le_of_inNiceSetFin_tendsto_zero hAssump2 hC₁ hC₂ hc₁ hc₂ hι₁ hι₂
  refine squeeze_zero' ?_ ?_ hU_lim
  · filter_upwards [eventually_ge_atTop 1, hpos, hr_ev, hsymm, hnonneg] with
      n hn ⟨hδ, hlam⟩ hr hsy hnn
    have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    exact bsfMisclusterProb_nonneg hlam.le (fun i ↦ (mul_pos hC₁ hδ).le.trans (hr i).1) hsy hnn _
  · filter_upwards [hU_ev, hpos, hr_ev, hsymm, hnonneg, hnice_ev] with
      n hU ⟨hδ, hlam⟩ hr hsy hnn hnice
    exact hU (P₀ n) _ _ (δ n) (lam n) rfl hδ hlam hr hsy hnn hnice

/-- Lemma 3.3 (`lem:subset`, set-inclusion form): `niceSetInf` is contained in the set of sample
arrays along which the posterior misclustering probability converges to `0`. -/
theorem niceSetInf_subset_misclusterProb_tendsto_zero {𝒴 : ℕ → Type*}
    (P₀ : ∀ n, Finpartition (Finset.univ : Finset (Fin n)))
    (r : ∀ n, 𝒴 n → ℝ) (k : ∀ n, 𝒴 n → 𝒴 n → ℝ) (δ lam : ℕ → ℝ)
    (hAssump1 : SatisfiesAssump1 r δ) (hAssump2 : SatisfiesAssump2 (fun n ↦ (P₀ n).parts.card))
    (hpos : ∀ᶠ n in Filter.atTop, 0 < δ n ∧ 0 < lam n)
    (hsymm : ∀ n x y, k n x y = k n y x) (hnonneg : ∀ n x y, 0 ≤ k n x y) :
    niceSetInf P₀ k δ lam ⊆ {y | Filter.Tendsto
        (fun n ↦ bsfMisclusterProb (fun i ↦ r n (y n i)) (fun s t ↦ k n (y n s) (y n t))
          (lam n) (P₀ n)) Filter.atTop (nhds 0)} := fun y hy ↦
  tendsto_bsfMisclusterProb_of_inNiceSetInf hy (hAssump1.toOn y) hAssump2 hpos
    (Eventually.of_forall fun n s t ↦ hsymm n (y n s) (y n t))
    (Eventually.of_forall fun n s t _ ↦ hnonneg n (y n s) (y n t))

end Lemma33

/-! ### 4. Theorem 3.4 (`thm:main`) — General BSF Clustering Consistency -/

section Theorem34

/-- Clustering consistency in probability from eventual `[0, 1]` bounds and expectation tending
to `0`. -/
theorem isClusteringConsistent_of_expectation_tendsto_zero {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (Z : ∀ n, Ω n → ℝ) (hZ_meas : ∀ n, Measurable (Z n))
    (hbound_ev : ∀ᶠ n in atTop, ∀ ω, 0 ≤ Z n ω ∧ Z n ω ≤ 1)
    (hexp : Tendsto (fun n ↦ ∫ ω, Z n ω ∂(μ n)) atTop (nhds 0)) : IsClusteringConsistent μ Z := by
  let Z' : ∀ n, Ω n → ℝ := fun n ω ↦ max 0 (min 1 (Z n ω))
  have hcons' := (isClusteringConsistent_iff_expectation_tendsto_zero μ Z'
    (fun n ↦ measurable_const.max (measurable_const.min (hZ_meas n)))
    (fun n ω ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩)).mpr
    (hexp.congr' <| hbound_ev.mono fun n hb ↦ integral_congr_ae (Eventually.of_forall fun ω ↦ by
      dsimp only [Z']; rw [min_eq_right (hb ω).2, max_eq_right (hb ω).1]))
  rw [isClusteringConsistent_iff] at hcons' ⊢; intro ε hε
  refine (hcons' ε hε).congr' (hbound_ev.mono fun n hb ↦ ?_)
  congr 1; ext ω; simp only [Set.mem_ofPred_eq, Z']
  rw [min_eq_right (hb ω).2, max_eq_right (hb ω).1]

section GeneralMain

variable {𝒴 : ℕ → Type*} [∀ n, MeasurableSpace (𝒴 n)]
  (μ : ∀ n, MeasureTheory.Measure (Fin n → 𝒴 n))
  [hProb : ∀ n, MeasureTheory.IsProbabilityMeasure (μ n)]
  (P₀ : ∀ n, Finpartition (Finset.univ : Finset (Fin n)))
  (r : ∀ n, 𝒴 n → ℝ) (k : ∀ n, 𝒴 n → 𝒴 n → ℝ) (δ lam : ℕ → ℝ)
  (hAssump1 : SatisfiesAssump1 r δ) (hAssump2 : SatisfiesAssump2 (fun n ↦ (P₀ n).parts.card))
  (hpos : ∀ᶠ n in Filter.atTop, 0 < δ n ∧ 0 < lam n)
  (hsymm : ∀ n x y, k n x y = k n y x) (hnonneg : ∀ n x y, 0 ≤ k n x y)
  (hr_meas : ∀ n, Measurable (r n)) (hk_meas : ∀ n, Measurable (Function.uncurry (k n)))
  (hnice_prob : ∃ c₁ > 0, ∃ c₂ > 0, ∃ ι₁ > 0, ∃ ι₂ > 0,
    Filter.Tendsto (fun n ↦ (μ n).real (niceSetFin (P₀ n) (k n) (δ n) (lam n) c₁ c₂ ι₁ ι₂)ᶜ)
      Filter.atTop (nhds 0))
include hProb hAssump1 hAssump2 hpos hsymm hnonneg hr_meas hk_meas hnice_prob

/-- Theorem 3.4 (`thm:main`): general BSF clustering consistency in expectation when the
complement of a finite-sample nice set `niceSetFin` has probability tending to `0`. -/
theorem clustering_consistency_general :
    Filter.Tendsto (fun n ↦ ∫ y, bsfMisclusterProb (fun i ↦ r n (y i))
      (fun s t ↦ k n (y s) (y t)) (lam n) (P₀ n) ∂(μ n)) Filter.atTop (nhds 0) := by
  obtain ⟨C₁, hC₁, C₂, hC₂, hr_ev⟩ := (satisfiesAssump1_iff r δ).mp hAssump1
  obtain ⟨c₁, hc₁, c₂, hc₂, ι₁, hι₁, ι₂, hι₂, hprob_lim⟩ := hnice_prob
  obtain ⟨U, hU_nn, hU_lim, hU_ev⟩ :=
    bsfMisclusterProb_le_of_inNiceSetFin_tendsto_zero hAssump2 hC₁ hC₂ hc₁ hc₂ hι₁ hι₂
  have hlim : Tendsto
      (fun n ↦ 1 * (μ n).real (niceSetFin (P₀ n) (k n) (δ n) (lam n) c₁ c₂ ι₁ ι₂)ᶜ + U n)
      atTop (nhds 0) := by
    simpa only [one_mul, add_zero] using (hprob_lim.const_mul 1).add hU_lim
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_ge_atTop 1, hpos, hr_ev] with n hn ⟨hδ, hlam⟩ hr
    have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    exact integral_nonneg fun y ↦
      (bsf_comp_mem_Icc hC₁ hδ hlam (fun x ↦ (hr x).1) (hsymm n) (hnonneg n) (P₀ n) y).1
  · filter_upwards [eventually_ge_atTop 1, hpos, hr_ev, hU_ev] with n hn ⟨hδ, hlam⟩ hr hU
    have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have hb := fun y ↦ bsf_comp_mem_Icc hC₁ hδ hlam (fun x ↦ (hr x).1) (hsymm n) (hnonneg n)
      (P₀ n) y
    exact integral_le_mul_measureReal_compl_add
      (measurableSet_niceSetFin (P₀ n) (hk_meas n) (δ n) (lam n) c₁ c₂ ι₁ ι₂)
      (bsf_comp_measurable (hr_meas n) (hk_meas n) (lam n) (P₀ n)).aestronglyMeasurable (hU_nn n)
      (fun y ↦ (hb y).1) (fun y ↦ (hb y).2)
      (fun y hy ↦ hU (P₀ n) _ _ (δ n) (lam n) rfl hδ hlam (fun i ↦ hr (y i))
        (fun s t ↦ hsymm n (y s) (y t)) (fun s t _ ↦ hnonneg n (y s) (y t))
        ((mem_niceSetFin_iff (P₀ n) (k n) (δ n) (lam n) c₁ c₂ ι₁ ι₂ y).mp hy))

/-- In-probability formulation of Theorem 3.4 (`IsClusteringConsistent`, Definition 3.1 +
Lemma 3.2). -/
theorem isClusteringConsistent_general :
    IsClusteringConsistent μ (fun n y ↦
      bsfMisclusterProb (fun i ↦ r n (y i)) (fun s t ↦ k n (y s) (y t)) (lam n) (P₀ n)) := by
  obtain ⟨C₁, hC₁, _, _, hr_ev⟩ := (satisfiesAssump1_iff r δ).mp hAssump1
  refine isClusteringConsistent_of_expectation_tendsto_zero μ _
    (fun n ↦ bsf_comp_measurable (hr_meas n) (hk_meas n) (lam n) (P₀ n)) ?_
    (clustering_consistency_general μ P₀ r k δ lam hAssump1 hAssump2 hpos hsymm hnonneg
      hr_meas hk_meas hnice_prob)
  filter_upwards [eventually_ge_atTop 1, hpos, hr_ev] with n hn ⟨hδ, hlam⟩ hr y
  have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  exact bsf_comp_mem_Icc hC₁ hδ hlam (fun x ↦ (hr x).1) (hsymm n) (hnonneg n) (P₀ n) y

end GeneralMain

end Theorem34

/-! ### 5. Theorem 3.5 (`thm:main2`) — Gaussian-BSF Clustering Consistency -/

section Theorem35

/-- If `p = o(1 / n ^ 2)`, then `n ^ 2 * p n → 0` as `n → ∞`. -/
theorem tendsto_sq_mul_of_littleO_inv_sq {p : ℕ → ℝ}
    (hp : LittleO p (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * p n) atTop (nhds 0) :=
  (littleO_iff.mp hp).congr' <| eventually_ge_atTop 1 |>.mono fun n hn ↦ by
    have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'; field_simp [hn0]

/-- Joint measurability of `Function.uncurry (gaussianBSFKernel ζ σ d)` when `d` is jointly
measurable. -/
theorem measurable_uncurry_gaussianBSFKernel {𝒴 : Type*} [MeasurableSpace 𝒴] (ζ σ : ℝ)
    {d : 𝒴 → 𝒴 → ℝ} (hd : Measurable (Function.uncurry d)) :
    Measurable (Function.uncurry (gaussianBSFKernel ζ σ d)) := by
  rw [show Function.uncurry (gaussianBSFKernel ζ σ d) =
    fun p : 𝒴 × 𝒴 ↦ ζ * exp (-(Function.uncurry d p ^ 2) / (2 * σ ^ 2)) by ext ⟨x, y⟩; simp]
  exact measurable_const.mul (measurable_exp.comp (((hd.pow_const 2).neg).div_const _))

section GaussianMain

variable {𝒴 : ℕ → Type*} [∀ n, MeasurableSpace (𝒴 n)]
  (μ : ∀ n, MeasureTheory.Measure (Fin n → 𝒴 n))
  [hProb : ∀ n, MeasureTheory.IsProbabilityMeasure (μ n)]
  (P₀ : ∀ n, Finpartition (Finset.univ : Finset (Fin n)))
  (r : ∀ n, 𝒴 n → ℝ) (d : ∀ n, 𝒴 n → 𝒴 n → ℝ) (δ lam ζ σ : ℕ → ℝ)
  (hAssump1 : SatisfiesAssump1 r δ) (hAssump2 : SatisfiesAssump2 (fun n ↦ (P₀ n).parts.card))
  (hpos : ∀ᶠ n in Filter.atTop, 0 < δ n ∧ 0 < lam n ∧ 0 < ζ n ∧ 0 < σ n)
  (hd_symm : ∀ n x y, d n x y = d n y x)
  (hr_meas : ∀ n, Measurable (r n)) (hd_meas : ∀ n, Measurable (Function.uncurry (d n)))
  (htails : ∃ c₁ > 0, ∃ c₂ > 0, ∃ ι₁ > 0, ∃ ι₂ > 0, ∃ pBetween pWithin : ℕ → ℝ,
    (∀ n, 0 ≤ pBetween n) ∧ (∀ n, 0 ≤ pWithin n) ∧
    LittleO pBetween (fun n ↦ 1 / (n : ℝ) ^ 2) ∧ LittleO pWithin (fun n ↦ 1 / (n : ℝ) ^ 2) ∧
    (∀ᶠ n in Filter.atTop, ∀ s t : Fin n, ¬ sameClusterPartition (P₀ n) s t →
      (μ n).real {y | d n (y s) (y t) ^ 2 <
        gaussianThresholdA n (P₀ n).parts.card (δ n) (lam n) (ζ n) (σ n) c₁ ι₁} ≤ pBetween n) ∧
    (∀ᶠ n in Filter.atTop, ∀ s t : Fin n, sameClusterPartition (P₀ n) s t → s ≠ t →
      (μ n).real {y | gaussianThresholdB n (P₀ n).parts.card (δ n) (lam n) (ζ n) (σ n) c₂ ι₂ <
        d n (y s) (y t) ^ 2} ≤ pWithin n))
include hProb hAssump1 hAssump2 hpos hd_symm hr_meas hd_meas htails

/-- Theorem 3.5 (`thm:main2`): clustering consistency in expectation under the Gaussian-BSF
kernel when between-cluster small-distance and within-cluster large-distance pairwise tail
probabilities are `o(1 / n ^ 2)`. -/
theorem clustering_consistency_gaussianBSF :
    Filter.Tendsto (fun n ↦ ∫ y, bsfMisclusterProb (fun i ↦ r n (y i))
      (fun s t ↦ gaussianBSFKernel (ζ n) (σ n) (d n) (y s) (y t)) (lam n) (P₀ n) ∂(μ n))
      Filter.atTop (nhds 0) := by
  obtain ⟨c₁, hc₁, c₂, hc₂, ι₁, hι₁, ι₂, hι₂, pBetween, pWithin,
    hpB_nn, hpW_nn, hpB_o, hpW_o, hB_ev, hW_ev⟩ := htails
  let ζ' : ℕ → ℝ := fun n ↦ if 0 < ζ n then ζ n else 1
  have hζ'_pos : ∀ n, 0 < ζ' n := fun n ↦ by dsimp only [ζ']; split_ifs with h <;> linarith
  let k' : ∀ n, 𝒴 n → 𝒴 n → ℝ := fun n ↦ gaussianBSFKernel (ζ' n) (σ n) (d n)
  have hnice_prob : Tendsto
      (fun n ↦ (μ n).real (niceSetFin (P₀ n) (k' n) (δ n) (lam n) c₁ c₂ ι₁ ι₂)ᶜ)
      atTop (nhds 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      (by simpa only [add_zero] using
        (tendsto_sq_mul_of_littleO_inv_sq hpB_o).add (tendsto_sq_mul_of_littleO_inv_sq hpW_o))
    filter_upwards [eventually_ge_atTop 1, hpos, hB_ev, hW_ev] with n hn ⟨hδ, hlam, hζ, hσ⟩ hB hW
    have hK₀_pos : 0 < (P₀ n).parts.card :=
      Finset.card_pos.mpr ⟨(P₀ n).part ⟨0, by omega⟩, (P₀ n).part_mem.mpr (Finset.mem_univ _)⟩
    rw [show k' n = gaussianBSFKernel (ζ n) (σ n) (d n) by dsimp only [k', ζ']; rw [ite_eq_left hζ],
      niceSetFin_gaussianBSFKernel_eq (P₀ n) (d n) hδ hlam hζ hσ hc₁ hc₂ hι₁ hι₂ hK₀_pos,
      Set.compl_ofPred]
    exact measureReal_pair_bad_event_le_sq (P₀ n) (d n) (hpB_nn n) (hpW_nn n) hB hW
  refine (clustering_consistency_general μ P₀ r k' δ lam hAssump1 hAssump2
    (hpos.mono fun _ hn ↦ ⟨hn.1, hn.2.1⟩)
    (fun n x y ↦ gaussianBSFKernel_symm (ζ' n) (σ n) (hd_symm n) x y)
    (fun n x y ↦ (gaussianBSFKernel_pos (hζ'_pos n) (σ n) (d n) x y).le)
    hr_meas (fun n ↦ measurable_uncurry_gaussianBSFKernel (ζ' n) (σ n) (hd_meas n))
    ⟨c₁, hc₁, c₂, hc₂, ι₁, hι₁, ι₂, hι₂, hnice_prob⟩).congr' ?_
  filter_upwards [hpos] with n ⟨_, _, hζ, _⟩; dsimp only [k', ζ']; rw [ite_eq_left hζ]

/-- In-probability formulation of Theorem 3.5 (`IsClusteringConsistent`). -/
theorem isClusteringConsistent_gaussianBSF :
    IsClusteringConsistent μ (fun n y ↦ bsfMisclusterProb (fun i ↦ r n (y i))
      (fun s t ↦ gaussianBSFKernel (ζ n) (σ n) (d n) (y s) (y t)) (lam n) (P₀ n)) := by
  obtain ⟨C₁, hC₁, _, _, hr_ev⟩ := (satisfiesAssump1_iff r δ).mp hAssump1
  refine isClusteringConsistent_of_expectation_tendsto_zero μ _
    (fun n ↦ bsf_comp_measurable (hr_meas n)
      (measurable_uncurry_gaussianBSFKernel (ζ n) (σ n) (hd_meas n)) (lam n) (P₀ n)) ?_
    (clustering_consistency_gaussianBSF μ P₀ r d δ lam ζ σ hAssump1 hAssump2 hpos hd_symm
      hr_meas hd_meas htails)
  filter_upwards [eventually_ge_atTop 1, hpos, hr_ev] with n hn ⟨hδ, hlam, hζ, _⟩ hr y
  have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  exact bsf_comp_mem_Icc hC₁ hδ hlam (fun x ↦ (hr x).1)
    (fun x₁ x₂ ↦ gaussianBSFKernel_symm (ζ n) (σ n) (hd_symm n) x₁ x₂)
    (fun x₁ x₂ ↦ (gaussianBSFKernel_pos hζ (σ n) (d n) x₁ x₂).le) (P₀ n) y

end GaussianMain

end Theorem35

end Papers.arxiv_2409_19129
