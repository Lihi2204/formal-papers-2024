module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto M. Campos, "First order of the
   renewal covering of the natural numbers", arXiv:2405.05793 (v1),
   https://arxiv.org/abs/2405.05793. Original paper copyright (c) 2024 Alberto M. Campos,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original author is implied. See README.md. -/

public import Papers.arxiv_2405_05793.Model

import PaperLib.Probability.Martingale.Azuma
import Mathlib.Analysis.PSeries
import Papers.arxiv_2405_05793.Concentration
import Papers.arxiv_2405_05793.QuenchedConcentration
import Papers.arxiv_2405_05793.Tightness

/-!
# Uniform-in-Tail Annealed Concentration of the Renewal Covering

This module formalizes `\label{Prop:secondconcentrationgood}` (`\label{sec:Concentration}`,
`main.tex`, lines 565–582) and `\label{eq:Psk-concentration}` (`main.tex`, lines 164–166) of
`arXiv:2405.05793v1`: using predictable logarithmic truncation cutoffs
$B_k = \beta \lambda_k^{-1} \ln k$ ($k \ge 2$) and $B_1 = M_1$, high-probability polynomial
envelope control on $\lambda_k^{-1}$ (`tightness_rpow_neg_inv_lamReal_nat`), and two-sided
Azuma–Hoeffding concentration (`PaperLib.Probability.Martingale.Azuma`) for the stopped
truncated martingale, we prove that for every $\alpha > 1$ and $\varepsilon > 0$ there exists
$n_0 \in \mathbb{N}$ with
$\mathbb{P}(\forall n > n_0,\, |P_n - \sum_{k=1}^n \lambda_k^{-1}| < \sqrt{n^\alpha}) >
1 - \varepsilon$ (`annealed_concentration_P_sub_sum_inv_lamReal_lt`) and its non-strict
counterpart (`annealed_concentration_P_sub_sum_inv_lamReal`).

## Main declarations

* `annealed_concentration_P_sub_sum_inv_lamReal_lt`: strict uniform-in-tail annealed
  concentration (`1 - ε < μ.real {ω | ∀ n > n₀, |P_n(ω) - ∑_{k=1}^n 1 / λ_k(ω)| < √(n^α)}`).
* `annealed_concentration_P_sub_sum_inv_lamReal`: non-strict uniform-in-tail annealed
  concentration (`1 - ε ≤ μ.real {ω | ∀ n > n₀, |P_n(ω) - ∑_{k=1}^n 1 / λ_k(ω)| ≤ √(n^α)}`).

## Source correspondence

* `arXiv:2405.05793v1`, `\label{Prop:secondconcentrationgood}` (`main.tex`, lines 565–582) and
  `\label{eq:Psk-concentration}` (`main.tex`, lines 164–166):
  `annealed_concentration_P_sub_sum_inv_lamReal_lt`,
  `annealed_concentration_P_sub_sum_inv_lamReal`.

## Formalization Notes

* In `main.tex`, `\label{Prop:secondconcentrationgood}` (lines 565–582) omits the quantifiers
  $\forall \varepsilon > 0,\, \exists n_0$ in the statement (supplied on line 163 for
  `\label{eq:Psk-concentration}` and on line 572 in the proof), fixes $\beta = 2$ (whereas, while
  $k^{-\beta} \ln k \cdot \lambda_k^{-1}$ is already summable at $\beta = 2$ by slow variation,
  choosing $\beta$ large enough depending on $\varepsilon$—formalized here with $\beta \ge 3$—makes
  $e \sum_{k \ge 2} k^{-\beta} < \varepsilon / 8$ for small $\varepsilon$ and simplifies comparison
  with a polynomial envelope of $\lambda_k^{-1}$), and contains the reversed inequality typo
  $< 1 - \varepsilon$ at line 580 in place of $> 1 - \varepsilon$ (cf. lines 165 and 568). Both
  `> 1 - ε` (`annealed_concentration_P_sub_sum_inv_lamReal_lt`) and `≥ 1 - ε`
  (`annealed_concentration_P_sub_sum_inv_lamReal`) are proved here under standard Lean axioms.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2405_05793

private lemma sum_range_succ_eq_sum_Icc {α : Type*} [AddCommMonoid α] (g : ℕ → α) (m : ℕ) :
    ∑ i ∈ Finset.range m, g (i + 1) = ∑ k ∈ Finset.Icc 1 m, g k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le m)), ih]

private lemma measureReal_compl_eq_one_sub {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {D : Set Ω} (hD : MeasurableSet D) :
    μ.real Dᶜ = 1 - μ.real D := by
  have hsum : μ.real D + μ.real Dᶜ = 1 := by
    rw [← measureReal_union disjoint_compl_right hD.compl, union_compl_self, probReal_univ]
  linarith

private lemma ofReal_measureReal {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] (s : Set α) : ENNReal.ofReal (μ.real s) = μ s := by
  rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ s)]

private lemma exists_cutoff_param_and_tail_three {p : unitInterval} (hp : p ≠ 0) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (M : ℕ) (β : ℝ), 1 ≤ M ∧ 3 ≤ β ∧
      (shiftedGeometricMeasure p).real {m : ℕ | (M : ℝ) < (m : ℝ)} < ε / 8 ∧
      Real.exp 1 * ∑' k : ℕ, (if 2 ≤ k then (k : ℝ) ^ (-β) else 0) < ε / 8 := by
  have h1p0 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  have h1p1 : 1 - (p : ℝ) < 1 :=
    sub_lt_self 1 (unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hp))
  have hM_lim : Tendsto (fun M : ℕ ↦ (1 - (p : ℝ)) ^ M) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one h1p0 h1p1
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
    (hM_lim.eventually (gt_mem_nhds (by positivity : 0 < ε / 8)))
  let M : ℕ := max 1 M₀
  have hM_tail : (shiftedGeometricMeasure p).real {m : ℕ | (M : ℝ) < (m : ℝ)} < ε / 8 := by
    rw [shiftedGeometricMeasure_real_Ioi_cast hp (Nat.cast_nonneg M), Nat.floor_natCast]
    exact hM₀ M (le_max_right 1 M₀)
  have hsum2 : Summable fun k : ℕ ↦ (k : ℝ) ^ (-2 : ℝ) := by
    simpa only [Real.rpow_neg (Nat.cast_nonneg _)] using
      (Real.summable_nat_rpow_inv.mpr one_lt_two)
  let S₂ : ℝ := ∑' k : ℕ, (k : ℝ) ^ (-2 : ℝ)
  have hpow_lim : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hhalf_lim : Tendsto (fun m : ℕ ↦ Real.exp 1 * S₂ * (1 / 2 : ℝ) ^ m) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hpow_lim
  obtain ⟨m, hm⟩ := eventually_atTop.mp
    (hhalf_lim.eventually (gt_mem_nhds (by positivity : 0 < ε / 8)))
  let β : ℝ := (m : ℝ) + 3
  have hβ3 : 3 ≤ β := by dsimp [β]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hle_term : ∀ k : ℕ,
      (if 2 ≤ k then (k : ℝ) ^ (-β) else 0) ≤ (1 / 2 : ℝ) ^ m * (k : ℝ) ^ (-2 : ℝ) := by
    intro k
    split_ifs with hk
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
      have hk_pos : (0 : ℝ) < k := by positivity
      have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
      have hinv_le : ((k : ℝ) ^ m)⁻¹ ≤ (1 / 2 : ℝ) ^ m := by
        rw [one_div, inv_pow]
        exact inv_anti₀ (pow_pos (by norm_num) m) (pow_le_pow_left₀ (by norm_num) hk2 m)
      have h3_le_2 : (k : ℝ) ^ (-3 : ℝ) ≤ (k : ℝ) ^ (-2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num)
      have hdecomp : (k : ℝ) ^ (-β) = ((k : ℝ) ^ m)⁻¹ * (k : ℝ) ^ (-3 : ℝ) := by
        dsimp only [β]
        rw [neg_add, Real.rpow_add hk_pos, Real.rpow_neg hk_pos.le, Real.rpow_natCast]
      rw [hdecomp]
      exact mul_le_mul hinv_le h3_le_2 (Real.rpow_nonneg hk_pos.le _) (by positivity)
    · positivity
  have hsum_beta : Summable fun k : ℕ ↦ if 2 ≤ k then (k : ℝ) ^ (-β) else 0 :=
    Summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity) hle_term (hsum2.mul_left _)
  have htsum_le :
      ∑' k : ℕ, (if 2 ≤ k then (k : ℝ) ^ (-β) else 0) ≤ (1 / 2 : ℝ) ^ m * S₂ :=
    (hsum_beta.tsum_le_tsum hle_term (hsum2.mul_left _)).trans_eq tsum_mul_left
  refine ⟨M, β, le_max_left 1 M₀, hβ3, hM_tail, ?_⟩
  calc Real.exp 1 * ∑' k : ℕ, (if 2 ≤ k then (k : ℝ) ^ (-β) else 0)
      ≤ Real.exp 1 * ((1 / 2 : ℝ) ^ m * S₂) :=
        mul_le_mul_of_nonneg_left htsum_le (Real.exp_pos 1).le
    _ = Real.exp 1 * S₂ * (1 / 2 : ℝ) ^ m := by ring
    _ < ε / 8 := hm m le_rfl

private lemma summable_exp_neg_rpow {θ : ℝ} (hθ : 0 < θ) :
    Summable fun n : ℕ ↦ 2 * Real.exp (-((n : ℝ) ^ θ)) := by
  let p : ℕ := ⌈2 / θ⌉₊
  have hp_ge : 2 / θ ≤ (p : ℝ) := Nat.le_ceil (2 / θ)
  have h1dp : 1 < θ * (p : ℝ) := by
    have h2 : 2 ≤ (p : ℝ) * θ := (div_le_iff₀ hθ).mp hp_ge
    linarith
  have hsum_p : Summable fun n : ℕ ↦ (n : ℝ) ^ (-(θ * (p : ℝ))) := by
    simpa only [Real.rpow_neg (Nat.cast_nonneg _)] using (Real.summable_nat_rpow_inv.mpr h1dp)
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    ((hsum_p.comp_injective (add_left_injective 1)).mul_left (2 * (Nat.factorial p : ℝ)))
  have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hu_nonneg : 0 ≤ ((n + 1 : ℕ) : ℝ) ^ θ := Real.rpow_nonneg hn_pos.le θ
  have hfact : (((n + 1 : ℕ) : ℝ) ^ θ) ^ p / (Nat.factorial p : ℝ) ≤
      Real.exp (((n + 1 : ℕ) : ℝ) ^ θ) :=
    Real.pow_div_factorial_le_exp (((n + 1 : ℕ) : ℝ) ^ θ) hu_nonneg p
  have hrpow : (((n + 1 : ℕ) : ℝ) ^ θ) ^ p = ((n + 1 : ℕ) : ℝ) ^ (θ * (p : ℝ)) := by
    rw [← Real.rpow_mul_natCast hn_pos.le]
  have hp_fact_pos : (0 : ℝ) < (Nat.factorial p : ℝ) := by positivity
  have hexp_inv : Real.exp (-(((n + 1 : ℕ) : ℝ) ^ θ)) ≤
      (Nat.factorial p : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-(θ * (p : ℝ))) := by
    rw [Real.exp_neg, Real.rpow_neg hn_pos.le, ← hrpow]
    have hpos_pow : 0 < (((n + 1 : ℕ) : ℝ) ^ θ) ^ p := pow_pos (Real.rpow_pos_of_pos hn_pos θ) p
    have hinv' := inv_anti₀ (div_pos hpos_pow hp_fact_pos) hfact
    rw [inv_div, div_eq_mul_inv] at hinv'
    exact hinv'
  calc 2 * Real.exp (-(((n + 1 : ℕ) : ℝ) ^ θ))
      ≤ 2 * ((Nat.factorial p : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-(θ * (p : ℝ)))) :=
        mul_le_mul_of_nonneg_left hexp_inv (by norm_num)
    _ = 2 * (Nat.factorial p : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-(θ * (p : ℝ))) := by ring

private lemma log_le_inv_mul_rpow {x r : ℝ} (hx : 0 < x) (hr : 0 < r) :
    Real.log x ≤ (1 / r) * x ^ r := by
  have h1 : r * Real.log x ≤ x ^ r := by
    rw [← Real.log_rpow hx r]
    linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx r)]
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hr, mul_comm]
  exact h1

private lemma summable_envelope_bias (M₁ k₁ : ℕ) {β γ_exp : ℝ} (hβ : 3 ≤ β)
    (_hγ_pos : 0 ≤ γ_exp) (hγ_le : γ_exp ≤ 1 / 4) :
    Summable fun k : ℕ ↦
      if k = 0 then (0 : ℝ)
      else if k = 1 then Real.exp 1 * (2 + (M₁ : ℝ))
      else Real.exp 1 * (k : ℝ) ^ (-β) * (1 + β * Real.log (k : ℝ)) *
        (if k ≤ k₁ then (2 : ℝ) ^ k else (k : ℝ) ^ γ_exp) := by
  have hsum_p : Summable fun k : ℕ ↦ (k : ℝ) ^ (-(7 / 4 : ℝ)) := by
    simpa only [Real.rpow_neg (Nat.cast_nonneg _)] using
      (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 7 / 4))
  let K : ℕ := k₁ + 2
  let C₀ : ℝ := Real.exp 1 * (1 + β)
  rw [← summable_nat_add_iff K]
  refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_)
    ((hsum_p.comp_injective (add_left_injective K)).mul_left C₀)
  · have hk1 : (1 : ℝ) ≤ ((n + K : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + K)
    have hlog : 0 ≤ Real.log ((n + K : ℕ) : ℝ) := Real.log_nonneg hk1
    have hβ0 : 0 ≤ β := by linarith
    split_ifs <;> positivity
  · have hne0 : n + K ≠ 0 := by dsimp [K]; omega
    have hne1 : n + K ≠ 1 := by dsimp [K]; omega
    have hnot_le : ¬ (n + K ≤ k₁) := by dsimp [K]; omega
    simp only [hne0, hne1, hnot_le, ↓reduceIte]
    have hk_pos : (0 : ℝ) < ((n + K : ℕ) : ℝ) := by positivity
    have hk1 : (1 : ℝ) ≤ ((n + K : ℕ) : ℝ) := by
      exact_mod_cast (by dsimp [K]; omega : 1 ≤ n + K)
    have hlog_le : Real.log ((n + K : ℕ) : ℝ) ≤ ((n + K : ℕ) : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos hk_pos]
    have hlin_le : 1 + β * Real.log ((n + K : ℕ) : ℝ) ≤ (1 + β) * ((n + K : ℕ) : ℝ) := by
      have hβ0 : 0 ≤ β := by linarith
      nlinarith
    have hrpow_β : ((n + K : ℕ) : ℝ) ^ (-β) ≤ ((n + K : ℕ) : ℝ) ^ (-3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hk1 (by linarith)
    have hrpow_γ : ((n + K : ℕ) : ℝ) ^ γ_exp ≤ ((n + K : ℕ) : ℝ) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hk1 hγ_le
    have hlog_nonneg : 0 ≤ Real.log ((n + K : ℕ) : ℝ) := Real.log_nonneg hk1
    have hβ0 : 0 ≤ β := by linarith
    calc Real.exp 1 * ((n + K : ℕ) : ℝ) ^ (-β) *
          (1 + β * Real.log ((n + K : ℕ) : ℝ)) * ((n + K : ℕ) : ℝ) ^ γ_exp
        ≤ Real.exp 1 * ((n + K : ℕ) : ℝ) ^ (-3 : ℝ) *
            ((1 + β) * ((n + K : ℕ) : ℝ)) * ((n + K : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
          refine mul_le_mul ?_ hrpow_γ (by positivity) (by positivity)
          refine mul_le_mul ?_ hlin_le (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left hrpow_β (Real.exp_pos 1).le
      _ = C₀ * (((n + K : ℕ) : ℝ) ^ (-3 : ℝ) * ((n + K : ℕ) : ℝ) ^ (1 : ℝ) *
            ((n + K : ℕ) : ℝ) ^ (1 / 4 : ℝ)) := by
          dsimp only [C₀]
          rw [Real.rpow_one]
          ring
      _ = C₀ * ((n + K : ℕ) : ℝ) ^ (-(7 / 4 : ℝ)) := by
          rw [← Real.rpow_add hk_pos, ← Real.rpow_add hk_pos]
          congr 2
          norm_num

/-- **Uniform-in-tail annealed concentration around `∑_{k=1}^n 1 / λ_k` (strict form)**: for
every renewal covering process `(P_n)_{n ≥ 1}`, every `α > 1`, and every `ε > 0`, there exists
`n₀ : ℕ` such that
`1 - ε < μ.real {ω | ∀ n > n₀, |P_n(ω) - ∑_{k=1}^n 1 / λ_k(ω)| < √(n^α)}`. -/
theorem annealed_concentration_P_sub_sum_inv_lamReal_lt {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Ω → ℕ} {μ : Measure Ω} (hP : IsRenewalCoveringProcess P μ)
    {α ε : ℝ} (hα : 1 < α) (hε : 0 < ε) :
    ∃ n₀ : ℕ, 1 - ε < μ.real {ω | ∀ n > n₀,
      |(P n ω : ℝ) - ∑ k ∈ Finset.Icc 1 n, 1 / lamReal P k ω| <
        Real.sqrt ((n : ℝ) ^ α)} := by
  have := hP.isProbabilityMeasure
  let ε' : ℝ := min (ε / 2) (1 / 2)
  have hε'_pos : 0 < ε' := lt_min (half_pos hε) (by norm_num)
  have hε'_lt : ε' < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  let δ : ℝ := (α - 1) / 2
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  let γ_exp : ℝ := min (1 / 4) (δ / 3)
  have hγ_pos : 0 < γ_exp := lt_min (by norm_num) (by positivity)
  have hγ_le_quarter : γ_exp ≤ 1 / 4 := min_le_left _ _
  have hγ_le_third : γ_exp ≤ δ / 3 := min_le_right _ _
  let p₂ : unitInterval := oneSubInvUnit 2
  have hp₂_coe : (p₂ : ℝ) = 1 / 2 := by
    rw [oneSubInvUnit_coe_of_pos (by omega)]
    norm_num
  have hp₂_ne : p₂ ≠ 0 := by
    intro h0
    have : (p₂ : ℝ) = 0 := by simp [h0]
    linarith
  obtain ⟨M₁, β, hM₁_ge1, hβ_ge3, hM₁_tail, hβ_tail⟩ :=
    exists_cutoff_param_and_tail_three hp₂_ne hε'_pos
  let B : ℕ → Ω → ℝ := fun k ω ↦
    if k = 1 then (M₁ : ℝ)
    else if 2 ≤ k then β / lamReal P k ω * Real.log (k : ℝ) else 0
  have hB_nonneg : ∀ (k : ℕ) (ω : Ω), 0 ≤ B k ω := fun k ω ↦ by
    dsimp only [B]
    split_ifs with hk1 hk2
    · exact Nat.cast_nonneg M₁
    · have hk_one : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
      exact mul_nonneg (div_nonneg (by linarith) (lamReal_nonneg P k ω))
        (Real.log_nonneg hk_one)
    · exact le_rfl
  -- Step 1: Union bound on the predictable truncation event
  let E_trunc : Set Ω := {ω | ∃ k : ℕ, 1 ≤ k ∧ B k ω < ((P (k + 1) ω - P k ω : ℕ) : ℝ)}
  have hE_trunc_lt : μ E_trunc < ENNReal.ofReal (ε' / 4) := by
    let E₁ : Set Ω := {ω | (M₁ : ℝ) < ((P 2 ω - P 1 ω : ℕ) : ℝ)}
    let E₂ : ℕ → Set Ω := fun k ↦
      if 2 ≤ k then
        {ω | β / lamReal P k ω * Real.log (k : ℝ) < ((P (k + 1) ω - P k ω : ℕ) : ℝ)}
      else ∅
    have hsub : E_trunc ⊆ E₁ ∪ ⋃ k : ℕ, E₂ k := by
      intro ω ⟨k, hk1, hkB⟩
      rcases eq_or_lt_of_le hk1 with rfl | hk2
      · left
        simpa only [E₁, B, ↓reduceIte, mem_ofPred_eq] using hkB
      · right
        have hk2' : 2 ≤ k := hk2
        have hkne1 : k ≠ 1 := by omega
        refine mem_iUnion.mpr ⟨k, ?_⟩
        simpa only [E₂, B, hkne1, hk2', ↓reduceIte, mem_ofPred_eq] using hkB
    have hE₁_lt : μ E₁ < ENNReal.ofReal (ε' / 8) := by
      have hE₁_meas : MeasurableSet E₁ := by
        refine measurableSet_lt measurable_const ?_
        exact (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp
          ((hP.measurable 2 (by omega)).sub (hP.measurable 1 le_rfl))
      let F₁ : (Fin 1 → ℕ) → ℕ → ℝ≥0∞ := fun _ m ↦ if (M₁ : ℝ) < (m : ℝ) then 1 else 0
      have hE₁_ind : E₁.indicator (1 : Ω → ℝ≥0∞) =
          fun ω ↦ F₁ (prefixVec P 1 ω) (P 2 ω - P 1 ω) := by
        ext ω
        simp only [E₁, F₁, indicator_apply, mem_ofPred_eq, Pi.one_apply]
      rw [← lintegral_indicator_one hE₁_meas, hE₁_ind, lintegral_prefix_gap_eq hP le_rfl F₁]
      have hae1 : (fun ω ↦
          ∫⁻ m : ℕ, F₁ (prefixVec P 1 ω) m ∂shiftedGeometricMeasure (lam P 1 ω)) =ᵐ[μ]
          fun _ ↦ shiftedGeometricMeasure p₂ {m : ℕ | (M₁ : ℝ) < (m : ℝ)} := by
        filter_upwards [hP.first_ae] with ω h1
        have hlam1 : lam P 1 ω = p₂ := by
          rw [lam_def, lamPrefix_def, Finset.Icc_self, Finset.prod_singleton, h1]
        have hF1 : F₁ (prefixVec P 1 ω) = {m : ℕ | (M₁ : ℝ) < (m : ℝ)}.indicator 1 := by
          ext m
          simp only [F₁, indicator_apply, mem_ofPred_eq, Pi.one_apply]
        rw [hlam1, hF1, lintegral_indicator_one MeasurableSet.of_discrete]
      rw [lintegral_congr_ae hae1, lintegral_const, measure_univ, mul_one, ← ofReal_measureReal]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hM₁_tail
    have hE₂_le : ∀ k : ℕ,
        μ (E₂ k) ≤ ENNReal.ofReal (if 2 ≤ k then Real.exp 1 * (k : ℝ) ^ (-β) else 0) := by
      intro k
      by_cases hk2 : 2 ≤ k
      · simp only [E₂, hk2, ↓reduceIte]
        exact measure_gap_gt_log_le hP (by linarith) (by omega)
      · simp [E₂, hk2]
    have hsum_rpow : Summable fun k : ℕ ↦
        if 2 ≤ k then Real.exp 1 * (k : ℝ) ^ (-β) else 0 := by
      have hsub_sum : Summable fun k : ℕ ↦ if 2 ≤ k then (k : ℝ) ^ (-β) else 0 := by
        have hfull : Summable fun k : ℕ ↦ (k : ℝ) ^ (-β) := by
          simpa only [Real.rpow_neg (Nat.cast_nonneg _)] using
            (Real.summable_nat_rpow_inv.mpr (by linarith : 1 < β))
        exact Summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity)
          (fun k ↦ by split_ifs with hk; exacts [le_rfl, by positivity]) hfull
      simpa only [mul_ite, mul_zero] using hsub_sum.mul_left (Real.exp 1)
    have hE₂_lt : μ (⋃ k : ℕ, E₂ k) < ENNReal.ofReal (ε' / 8) := by
      calc μ (⋃ k : ℕ, E₂ k)
          ≤ ∑' k : ℕ, μ (E₂ k) := measure_iUnion_le E₂
        _ ≤ ∑' k : ℕ, ENNReal.ofReal (if 2 ≤ k then Real.exp 1 * (k : ℝ) ^ (-β) else 0) :=
            tsum_le_tsum hE₂_le
        _ = ENNReal.ofReal (∑' k : ℕ, if 2 ≤ k then Real.exp 1 * (k : ℝ) ^ (-β) else 0) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by split_ifs <;> positivity) hsum_rpow).symm
        _ = ENNReal.ofReal (Real.exp 1 * ∑' k : ℕ, if 2 ≤ k then (k : ℝ) ^ (-β) else 0) := by
            congr 1
            rw [← tsum_mul_left]
            congr 1 with k
            split_ifs <;> ring
        _ < ENNReal.ofReal (ε' / 8) :=
            (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hβ_tail
    calc μ E_trunc
        ≤ μ (E₁ ∪ ⋃ k : ℕ, E₂ k) := measure_mono hsub
      _ ≤ μ E₁ + μ (⋃ k : ℕ, E₂ k) := measure_union_le _ _
      _ < ENNReal.ofReal (ε' / 8) + ENNReal.ofReal (ε' / 8) := ENNReal.add_lt_add hE₁_lt hE₂_lt
      _ = ENNReal.ofReal (ε' / 4) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
  -- Step 2: Polynomial envelope event for 1 / λ_k
  obtain ⟨k₁, hk₁_prob⟩ :=
    tightness_rpow_neg_inv_lamReal_nat hP (by positivity : 0 < ε' / 4) hγ_pos zero_lt_one
  let G_env : Set Ω := {ω | ∀ k > k₁, (k : ℝ) ^ (-γ_exp) * (1 / lamReal P k ω) ≤ 1}
  have hG_env_meas : MeasurableSet G_env := by
    have heq : G_env = ⋂ k : ℕ, ⋂ (_ : k₁ < k),
        {ω | (k : ℝ) ^ (-γ_exp) * (1 / lamReal P k ω) ≤ 1} := by ext ω; simp [G_env]
    rw [heq]
    exact MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_le (measurable_const.mul (measurable_const.div (hP.measurable_lamReal k)))
        measurable_const
  have hG_env_compl : μ G_envᶜ < ENNReal.ofReal (ε' / 4) := by
    rw [← ofReal_measureReal, measureReal_compl_eq_one_sub hG_env_meas]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith [hk₁_prob])
  -- Step 3: Deterministic envelope c_k and stopped truncated martingale X
  let c : ℕ → ℝ := fun k ↦
    if k = 0 then 0
    else if k = 1 then (M₁ : ℝ)
    else β * Real.log (k : ℝ) * (if k ≤ k₁ then (2 : ℝ) ^ k else (k : ℝ) ^ γ_exp)
  have hc_nonneg : ∀ k : ℕ, 0 ≤ c k := fun k ↦ by
    dsimp only [c]
    have hβ0 : 0 ≤ β := by linarith
    split_ifs with h0 h1 hle
    · exact le_rfl
    · exact Nat.cast_nonneg M₁
    · have hlog : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
      positivity
    · have hlog : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
      positivity
  let μ_trunc : ℕ → Ω → ℝ := fun k ω ↦
    ∫ j : ℕ, truncGap (B k ω) j ∂shiftedGeometricMeasure (lam P k ω)
  let H_trunc : ℕ → Ω → ℝ := fun k ω ↦ if B k ω ≤ c k then (1 : ℝ) else 0
  let stepDiff : ℕ → Ω → ℝ := fun m ω ↦
    H_trunc (m + 1) ω *
      (truncGap (B (m + 1) ω) (P (m + 2) ω - P (m + 1) ω) - μ_trunc (m + 1) ω)
  let X : ℕ → Ω → ℝ := fun n ω ↦ ∑ m ∈ Finset.range n, stepDiff m ω
  have hstep_bound : ∀ (m : ℕ) (ω : Ω), |stepDiff m ω| ≤ c (m + 1) := fun m ω ↦ by
    dsimp only [stepDiff, H_trunc]
    split_ifs with hBc
    · rw [one_mul]
      have hB0 : 0 ≤ B (m + 1) ω := hB_nonneg (m + 1) ω
      have hu0 : 0 ≤ truncGap (B (m + 1) ω) (P (m + 2) ω - P (m + 1) ω) :=
        truncGap_nonneg _ _
      have hu1 : truncGap (B (m + 1) ω) (P (m + 2) ω - P (m + 1) ω) ≤ B (m + 1) ω :=
        truncGap_le_self hB0 _
      have hv0 : 0 ≤ μ_trunc (m + 1) ω :=
        integral_nonneg fun j ↦ truncGap_nonneg _ j
      have hv1 : μ_trunc (m + 1) ω ≤ B (m + 1) ω := by
        dsimp only [μ_trunc]
        refine (integral_mono (integrable_truncGap _ _) (integrable_const _)
          fun j ↦ truncGap_le_self hB0 j).trans_eq ?_
        rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    · simp [hc_nonneg (m + 1)]
  have hstep_props : ∀ m : ℕ,
      StronglyMeasurable[prefixFiltration hP (m + 1)] (stepDiff m) ∧
        Integrable (stepDiff m) μ ∧
        μ[stepDiff m | prefixFiltration hP m] =ᵐ[μ] 0 := fun m ↦ by
    let k : ℕ := m + 1
    have hk1 : 1 ≤ k := Nat.succ_pos m
    let B_pref : (Fin k → ℕ) → ℝ := fun v ↦
      if k = 1 then (M₁ : ℝ)
      else if 2 ≤ k then β / (lamPrefix k (extendPrefix v) : ℝ) * Real.log (k : ℝ) else 0
    have hB_eq : ∀ ω : Ω, B_pref (prefixVec P k ω) = B k ω := fun ω ↦ by
      simp only [B_pref, B, lamPrefix_extendPrefix, lamReal_def]
    let μ_pref : (Fin k → ℕ) → ℝ := fun v ↦
      ∫ j : ℕ, truncGap (B_pref v) j ∂shiftedGeometricMeasure (lamPrefix k (extendPrefix v))
    have hμ_eq : ∀ ω : Ω, μ_pref (prefixVec P k ω) = μ_trunc k ω := fun ω ↦ by
      simp only [μ_pref, μ_trunc, hB_eq ω, lamPrefix_extendPrefix]
    let H_pref : (Fin k → ℕ) → ℝ := fun v ↦ if B_pref v ≤ c k then 1 else 0
    have hH_eq : ∀ ω : Ω, H_pref (prefixVec P k ω) = H_trunc k ω := fun ω ↦ by
      simp only [H_pref, H_trunc, hB_eq ω]
    let F : (Fin k → ℕ) → ℕ → ℝ := fun v g ↦
      H_pref v * (truncGap (B_pref v) g - μ_pref v)
    have hF_eq : stepDiff m = fun ω ↦ F (prefixVec P k ω) (P (k + 1) ω - P k ω) := by
      ext ω
      simp only [stepDiff, F, k, hH_eq ω, hB_eq ω, hμ_eq ω]
    have hsm : StronglyMeasurable[prefixFiltration hP (m + 1)] (stepDiff m) := by
      rw [hF_eq]
      exact stronglyMeasurable_step_observable hP m F
    have hint : Integrable (stepDiff m) μ :=
      Integrable.of_bound (hsm.mono ((prefixFiltration hP).le (m + 1))).aestronglyMeasurable
        (c (m + 1)) (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs]
          exact hstep_bound m ω)
    have hint_F : Integrable (fun ω ↦ F (prefixVec P k ω) (P (k + 1) ω - P k ω)) μ := by
      rwa [← hF_eq]
    have hce : μ[stepDiff m | prefixFiltration hP m] =ᵐ[μ] 0 := by
      have hce_raw := condExp_prefix_gap_ae_eq hP hk1 F hint_F
      rw [show k - 1 = m from Nat.add_sub_cancel m 1, ← hF_eq] at hce_raw
      refine hce_raw.trans (Eventually.of_forall fun ω ↦ ?_)
      simp only [F, Pi.zero_apply, hB_eq ω, hμ_eq ω]
      rw [integral_const_mul,
        integral_sub (integrable_truncGap _ _) (integrable_const _),
        integral_const, probReal_univ, smul_eq_mul, one_mul]
      dsimp only [μ_trunc]
      rw [sub_self, mul_zero]
    exact ⟨hsm, hint, hce⟩
  have hX_adp : StronglyAdapted (prefixFiltration hP) X := fun n ↦ by
    have hfn : X n = ∑ m ∈ Finset.range n, stepDiff m := by ext ω; simp [X]
    rw [hfn]
    exact Finset.stronglyMeasurable_sum _ fun m hm ↦
      (hstep_props m).1.mono
        ((prefixFiltration hP).mono (Nat.succ_le_of_lt (Finset.mem_range.mp hm)))
  have hX_int : ∀ n : ℕ, Integrable (X n) μ := fun n ↦ by
    have hfn : X n = ∑ m ∈ Finset.range n, stepDiff m := by ext ω; simp [X]
    rw [hfn]
    exact integrable_finsetSum' _ fun m _ ↦ (hstep_props m).2.1
  have hX_mg : Martingale X (prefixFiltration hP) μ := by
    refine martingale_of_condExp_sub_eq_zero_nat hX_adp hX_int fun m ↦ ?_
    have hdiff : X (m + 1) - X m = stepDiff m := by
      ext ω
      simp [X, Finset.sum_range_succ]
    rw [hdiff]
    exact (hstep_props m).2.2
  let b : ℕ → ℝ≥0 := fun m ↦ ⟨c (m + 1), hc_nonneg (m + 1)⟩
  have hAzuma_two_sided : ∀ (T : ℕ) {t : ℝ}, 0 ≤ t →
      μ.real {ω | t ≤ |X T ω|} ≤
        2 * Real.exp (-t ^ 2 / (2 * ∑ m ∈ Finset.range T, (c (m + 1)) ^ 2)) := by
    intro T t ht
    have hb_bound : ∀ m < T, ∀ᵐ ω ∂μ, |X (m + 1) ω - X m ω| ≤ (b m : ℝ) := fun m _ ↦
      ae_of_all _ fun ω ↦ by
        have hd : X (m + 1) ω - X m ω = stepDiff m ω := by simp [X, Finset.sum_range_succ]
        rw [hd]
        exact hstep_bound m ω
    have hlow := hX_mg.submartingale.measureReal_sub_le_neg_le_exp (b := b) T hb_bound ht
    have hhigh := hX_mg.supermartingale.measureReal_sub_ge_le_exp (b := b) T hb_bound ht
    have hX0 : ∀ ω, X 0 ω = 0 := fun ω ↦ by simp [X]
    have hsub_ev : {ω | t ≤ |X T ω|} ⊆
        {ω | t ≤ X T ω - X 0 ω} ∪ {ω | X T ω - X 0 ω ≤ -t} := fun ω hω ↦ by
      simp only [mem_ofPred_eq, mem_union, hX0 ω, sub_zero, le_abs] at hω ⊢
      rcases hω with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (by linarith)
    have hb_coe : (∑ m ∈ Finset.range T, (b m : ℝ) ^ 2) =
        ∑ m ∈ Finset.range T, (c (m + 1)) ^ 2 := rfl
    rw [← hb_coe]
    calc μ.real {ω | t ≤ |X T ω|}
        ≤ μ.real ({ω | t ≤ X T ω - X 0 ω} ∪ {ω | X T ω - X 0 ω ≤ -t}) :=
          measureReal_mono hsub_ev
      _ ≤ μ.real {ω | t ≤ X T ω - X 0 ω} + μ.real {ω | X T ω - X 0 ω ≤ -t} :=
          measureReal_union_le _ _
      _ ≤ Real.exp (-t ^ 2 / (2 * ∑ m ∈ Finset.range T, (b m : ℝ) ^ 2)) +
            Real.exp (-t ^ 2 / (2 * ∑ m ∈ Finset.range T, (b m : ℝ) ^ 2)) :=
          add_le_add hhigh hlow
      _ = 2 * Real.exp (-t ^ 2 / (2 * ∑ m ∈ Finset.range T, (b m : ℝ) ^ 2)) := (two_mul _).symm
  -- Step 4: Bias bound and variance sum growth
  let a_bias : ℕ → ℝ := fun k ↦
    if k = 0 then 0
    else if k = 1 then Real.exp 1 * (2 + (M₁ : ℝ))
    else Real.exp 1 * (k : ℝ) ^ (-β) * (1 + β * Real.log (k : ℝ)) *
      (if k ≤ k₁ then (2 : ℝ) ^ k else (k : ℝ) ^ γ_exp)
  have hsum_bias : Summable a_bias :=
    summable_envelope_bias M₁ k₁ hβ_ge3 hγ_pos.le hγ_le_quarter
  have ha_bias_nonneg : ∀ k : ℕ, 0 ≤ a_bias k := fun k ↦ by
    dsimp only [a_bias]
    have hβ0 : 0 ≤ β := by linarith
    split_ifs with h0 h1 hle
    · exact le_rfl
    · positivity
    · have hlog : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
      positivity
    · have hlog : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
      positivity
  let C_bias : ℝ := ∑' k : ℕ, a_bias k
  have hC_bias_nonneg : 0 ≤ C_bias := tsum_nonneg ha_bias_nonneg
  let C_init : ℝ := ∑ k ∈ Finset.Icc 1 (max k₁ 1), (c k) ^ 2
  let K_var : ℝ := max 1 (2 * (C_init + (6 * β / δ) ^ 2))
  have hK_var_pos : 0 < K_var := zero_lt_one.trans_le (le_max_left _ _)
  have hc_sum_le : ∀ {n : ℕ}, 2 ≤ n →
      2 * ∑ m ∈ Finset.range (n - 1), (c (m + 1)) ^ 2 ≤ K_var * (n : ℝ) ^ (1 + δ) := by
    intro n hn2
    rw [sum_range_succ_eq_sum_Icc (fun k ↦ (c k) ^ 2) (n - 1)]
    have hn_pos : (0 : ℝ) < n := by positivity
    have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hterm_le : ∀ k ∈ Finset.Icc 1 (n - 1),
        (c k) ^ 2 ≤ (if k ≤ max k₁ 1 then (c k) ^ 2 else 0) +
          (6 * β / δ) ^ 2 * (n : ℝ) ^ δ := fun k hk ↦ by
      by_cases hk_init : k ≤ max k₁ 1
      · simp only [hk_init, ↓reduceIte]
        exact le_add_of_nonneg_right (by positivity)
      · simp only [hk_init, ↓reduceIte, zero_add]
        have hk_gt1 : 1 < k := (le_max_right k₁ 1).trans_lt (lt_of_not_ge hk_init)
        have hk_gt_k₁ : k₁ < k := (le_max_left k₁ 1).trans_lt (lt_of_not_ge hk_init)
        have hk_ne0 : k ≠ 0 := by omega
        have hk_ne1 : k ≠ 1 := by omega
        have hk_not_le : ¬ (k ≤ k₁) := not_le.mpr hk_gt_k₁
        have hk_pos : (0 : ℝ) < k := by positivity
        have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk_gt1.le
        have hkn : (k : ℝ) ≤ n := by
          exact_mod_cast (Finset.mem_Icc.mp hk).2.trans (Nat.sub_le n 1)
        have hck_eq : c k = β * Real.log (k : ℝ) * (k : ℝ) ^ γ_exp := by
          simp [c, hk_ne0, hk_ne1, hk_not_le]
        have hlog_bd : Real.log (k : ℝ) ≤ (6 / δ) * (k : ℝ) ^ (δ / 6) := by
          simpa [one_div_div] using log_le_inv_mul_rpow hk_pos (by positivity : 0 < δ / 6)
        have hγ_bd : (k : ℝ) ^ γ_exp ≤ (k : ℝ) ^ (δ / 3) :=
          Real.rpow_le_rpow_of_exponent_le hk_ge1 hγ_le_third
        have hβ0 : 0 ≤ β := by linarith
        have hlog0 : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg hk_ge1
        have hck_le : c k ≤ (6 * β / δ) * (n : ℝ) ^ (δ / 2) := by
          rw [hck_eq]
          calc β * Real.log (k : ℝ) * (k : ℝ) ^ γ_exp
              ≤ β * ((6 / δ) * (k : ℝ) ^ (δ / 6)) * (k : ℝ) ^ (δ / 3) := by
                refine mul_le_mul (mul_le_mul_of_nonneg_left hlog_bd hβ0) hγ_bd
                  (by positivity) (by positivity)
            _ = (6 * β / δ) * ((k : ℝ) ^ (δ / 6) * (k : ℝ) ^ (δ / 3)) := by ring
            _ = (6 * β / δ) * (k : ℝ) ^ (δ / 2) := by
                rw [← Real.rpow_add hk_pos]
                congr 2
                ring
            _ ≤ (6 * β / δ) * (n : ℝ) ^ (δ / 2) :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow hk_pos.le hkn (by positivity)) (by positivity)
        calc (c k) ^ 2
            ≤ ((6 * β / δ) * (n : ℝ) ^ (δ / 2)) ^ 2 :=
              pow_le_pow_left₀ (hc_nonneg k) hck_le 2
          _ = (6 * β / δ) ^ 2 * ((n : ℝ) ^ (δ / 2)) ^ 2 := by ring
          _ = (6 * β / δ) ^ 2 * (n : ℝ) ^ δ := by
              rw [← Real.rpow_mul_natCast hn_pos.le]
              congr 2
              push_cast
              ring
    have hinit_sum : (∑ k ∈ Finset.Icc 1 (n - 1),
        if k ≤ max k₁ 1 then (c k) ^ 2 else 0) ≤ C_init := by
      rw [← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ sq_nonneg _
      intro k hk
      obtain ⟨hk_mem, hk_le⟩ := Finset.mem_filter.mp hk
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk_mem).1, hk_le⟩
    have hsum1 : ∑ k ∈ Finset.Icc 1 (n - 1), (c k) ^ 2 ≤
        C_init + (n : ℝ) * ((6 * β / δ) ^ 2 * (n : ℝ) ^ δ) := by
      calc ∑ k ∈ Finset.Icc 1 (n - 1), (c k) ^ 2
          ≤ ∑ k ∈ Finset.Icc 1 (n - 1),
              ((if k ≤ max k₁ 1 then (c k) ^ 2 else 0) + (6 * β / δ) ^ 2 * (n : ℝ) ^ δ) :=
            Finset.sum_le_sum hterm_le
        _ = (∑ k ∈ Finset.Icc 1 (n - 1), if k ≤ max k₁ 1 then (c k) ^ 2 else 0) +
              ∑ _k ∈ Finset.Icc 1 (n - 1), (6 * β / δ) ^ 2 * (n : ℝ) ^ δ :=
            Finset.sum_add_distrib
        _ ≤ C_init + ((n - 1 : ℕ) : ℝ) * ((6 * β / δ) ^ 2 * (n : ℝ) ^ δ) := by
            refine add_le_add hinit_sum ?_
            simp [Nat.card_Icc, nsmul_eq_mul]
        _ ≤ C_init + (n : ℝ) * ((6 * β / δ) ^ 2 * (n : ℝ) ^ δ) := by
            refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (by positivity))
            exact_mod_cast Nat.sub_le n 1
    have h1_le_rpow : 1 ≤ (n : ℝ) ^ (1 + δ) :=
      Real.one_le_rpow hn_ge1 (by positivity)
    have hn_mul_rpow : (n : ℝ) * (n : ℝ) ^ δ = (n : ℝ) ^ (1 + δ) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn_pos]
    have hC_init_nonneg : 0 ≤ C_init := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hK_ge : 2 * (C_init + (6 * β / δ) ^ 2) ≤ K_var := le_max_right _ _
    calc 2 * ∑ k ∈ Finset.Icc 1 (n - 1), (c k) ^ 2
        ≤ 2 * (C_init + (6 * β / δ) ^ 2 * ((n : ℝ) * (n : ℝ) ^ δ)) := by linarith
      _ = 2 * C_init * 1 + 2 * (6 * β / δ) ^ 2 * (n : ℝ) ^ (1 + δ) := by
          rw [hn_mul_rpow]
          ring
      _ ≤ 2 * C_init * (n : ℝ) ^ (1 + δ) + 2 * (6 * β / δ) ^ 2 * (n : ℝ) ^ (1 + δ) :=
          add_le_add (mul_le_mul_of_nonneg_left h1_le_rpow (by positivity)) le_rfl
      _ = 2 * (C_init + (6 * β / δ) ^ 2) * (n : ℝ) ^ (1 + δ) := by ring
      _ ≤ K_var * (n : ℝ) ^ (1 + δ) :=
          mul_le_mul_of_nonneg_right hK_ge (Real.rpow_nonneg hn_pos.le _)
  -- Step 5: Choose large threshold n₀ and conclude via Borel-Cantelli tail sum
  have hev_var : ∀ᶠ n : ℕ in atTop, 4 * K_var ≤ (n : ℝ) ^ (δ / 2) :=
    ((tendsto_rpow_atTop (by positivity : 0 < δ / 2)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop (4 * K_var)
  have hev_rem : ∀ᶠ n : ℕ in atTop,
      2 * (C_bias + 4) ≤ (n : ℝ) ^ (α / 2 - 1 / 4) :=
    ((tendsto_rpow_atTop (by linarith : 0 < α / 2 - 1 / 4)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop (2 * (C_bias + 4))
  let f_tail : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (2 * Real.exp (-((n : ℝ) ^ (δ / 2))))
  have hf_sum : Summable fun n : ℕ ↦ 2 * Real.exp (-((n : ℝ) ^ (δ / 2))) :=
    summable_exp_neg_rpow (by positivity : 0 < δ / 2)
  have hf_ne_top : ∑' n : ℕ, f_tail n ≠ ∞ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hf_sum]
    exact ENNReal.ofReal_ne_top
  have hev_tail : ∀ᶠ i : ℕ in atTop, ∑' j : ℕ, f_tail (j + i) < ENNReal.ofReal (ε' / 4) :=
    (ENNReal.tendsto_sum_nat_add f_tail hf_ne_top).eventually
      (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity)))
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (max k₁ 2)).and (hev_var.and (hev_rem.and hev_tail)))
  have hAzuma_step : ∀ n > n₀,
      μ {ω | Real.sqrt ((n : ℝ) ^ α) / 2 ≤ |X (n - 1) ω|} ≤ f_tail n := by
    intro n hn
    obtain ⟨hn_base, hn_var, _, _⟩ := hn₀ n hn.le
    have hn2 : 2 ≤ n := (le_max_right k₁ 2).trans hn_base
    have hn_pos : (0 : ℝ) < n := by positivity
    have hn_rpow_pos : 0 < (n : ℝ) ^ α := Real.rpow_pos_of_pos hn_pos α
    have ht_nonneg : 0 ≤ Real.sqrt ((n : ℝ) ^ α) / 2 := by positivity
    have hden_pos : 0 < 2 * ∑ m ∈ Finset.range (n - 1), (c (m + 1)) ^ 2 := by
      have h0_mem : 0 ∈ Finset.range (n - 1) := Finset.mem_range.mpr (by omega)
      have hc1_pos : 0 < (c 1) ^ 2 := by
        have hc1 : c 1 = (M₁ : ℝ) := by simp [c]
        rw [hc1]
        have hM1_pos : (0 : ℝ) < M₁ := by exact_mod_cast hM₁_ge1
        exact sq_pos_of_pos hM1_pos
      have hsum_pos : 0 < ∑ m ∈ Finset.range (n - 1), (c (m + 1)) ^ 2 :=
        lt_of_lt_of_le hc1_pos
          (Finset.single_le_sum (fun m _ ↦ sq_nonneg (c (m + 1))) h0_mem)
      linarith
    have hexp_le : -(Real.sqrt ((n : ℝ) ^ α) / 2) ^ 2 /
          (2 * ∑ m ∈ Finset.range (n - 1), (c (m + 1)) ^ 2) ≤ -((n : ℝ) ^ (δ / 2)) := by
      rw [div_pow, Real.sq_sqrt hn_rpow_pos.le, show (2 : ℝ) ^ 2 = 4 by norm_num,
        neg_div, neg_le_neg_iff, le_div_iff₀ hden_pos]
      have h1 := hc_sum_le hn2
      calc (n : ℝ) ^ (δ / 2) * (2 * ∑ m ∈ Finset.range (n - 1), (c (m + 1)) ^ 2)
          ≤ (n : ℝ) ^ (δ / 2) * (K_var * (n : ℝ) ^ (1 + δ)) :=
            mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hn_pos.le _)
        _ = K_var * ((n : ℝ) ^ (δ / 2) * (n : ℝ) ^ (1 + δ)) := by ring
        _ ≤ ((n : ℝ) ^ (δ / 2) / 4) * ((n : ℝ) ^ (δ / 2) * (n : ℝ) ^ (1 + δ)) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = ((n : ℝ) ^ (δ / 2) * ((n : ℝ) ^ (δ / 2) * (n : ℝ) ^ (1 + δ))) / 4 := by ring
        _ = (n : ℝ) ^ α / 4 := by
            rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
            congr 2
            dsimp only [δ]
            ring
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ?_
    exact (hAzuma_two_sided (n - 1) ht_nonneg).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by norm_num))
  let E_azuma : Set Ω := {ω | ∃ n > n₀, Real.sqrt ((n : ℝ) ^ α) / 2 ≤ |X (n - 1) ω|}
  have hE_azuma_lt : μ E_azuma < ENNReal.ofReal (ε' / 4) := by
    have hunion : E_azuma = ⋃ j : ℕ,
        {ω | Real.sqrt (((j + (n₀ + 1) : ℕ) : ℝ) ^ α) / 2 ≤ |X ((j + (n₀ + 1)) - 1) ω|} := by
      ext ω
      simp only [E_azuma, mem_ofPred_eq, mem_iUnion]
      refine ⟨fun ⟨n, hn, hω⟩ ↦ ⟨n - (n₀ + 1), by rwa [Nat.sub_add_cancel hn]⟩,
        fun ⟨j, hω⟩ ↦ ⟨j + (n₀ + 1), by omega, hω⟩⟩
    rw [hunion]
    have htail_lt := (hn₀ (n₀ + 1) (Nat.le_succ n₀)).2.2.2
    calc μ (⋃ j : ℕ, {ω |
          Real.sqrt (((j + (n₀ + 1) : ℕ) : ℝ) ^ α) / 2 ≤ |X ((j + (n₀ + 1)) - 1) ω|})
        ≤ ∑' j : ℕ, μ {ω |
            Real.sqrt (((j + (n₀ + 1) : ℕ) : ℝ) ^ α) / 2 ≤ |X ((j + (n₀ + 1)) - 1) ω|} :=
          measure_iUnion_le _
      _ ≤ ∑' j : ℕ, f_tail (j + (n₀ + 1)) :=
          tsum_le_tsum fun j ↦ hAzuma_step (j + (n₀ + 1)) (by omega)
      _ < ENNReal.ofReal (ε' / 4) := htail_lt
  let W₀ : Set Ω := {ω | (∀ k : ℕ, 0 < lamReal P k ω) ∧
    (∀ k : ℕ, (2 : ℝ) ^ (-(k : ℤ)) ≤ lamReal P k ω) ∧ P 1 ω = 2 ∧
    ∀ r ≥ 1, (P r ω : ℝ) - ∑ k ∈ Finset.Icc 1 r, 1 / lamReal P k ω =
      (∑ k ∈ Finset.Icc 1 (r - 1),
        (((P (k + 1) ω - P k ω : ℕ) : ℝ) - 1 / lamReal P k ω)) +
        (2 - 1 / lamReal P r ω)}
  have hW₀_compl : μ W₀ᶜ = 0 :=
    ae_iff.mp (hP.lamReal_pos_ae.and (hP.two_pow_neg_le_lamReal_ae.and
      (hP.first_ae.and (P_sub_sum_inv_lamReal_eq_ae hP))))
  let A : Set Ω := {ω | ∀ n > n₀,
    |(P n ω : ℝ) - ∑ k ∈ Finset.Icc 1 n, 1 / lamReal P k ω| < Real.sqrt ((n : ℝ) ^ α)}
  have hA_meas : MeasurableSet A := measurableSet_forall_abs_P_sub_sum_inv_lamReal_lt hP α n₀
  have hA_compl_sub : Aᶜ ⊆ W₀ᶜ ∪ E_trunc ∪ G_envᶜ ∪ E_azuma := by
    intro ω hωA
    by_cases hW : ω ∈ W₀
    · by_cases htr : ω ∈ E_trunc
      · exact Or.inl (Or.inl (Or.inr htr))
      · by_cases henv : ω ∈ G_env
        · right
          obtain ⟨hposω, hpowω, h1ω, hdecompω⟩ := hW
          have hneω : ∀ k : ℕ, lam P k ω ≠ 0 := fun k h0 ↦ by
            have hp := hposω k
            rw [lamReal_def, h0, Set.Icc.coe_zero] at hp
            exact lt_irrefl 0 hp
          have hinv_pow : ∀ k : ℕ, 1 / lamReal P k ω ≤ (2 : ℝ) ^ k := fun k ↦ by
            have hp2 : (0 : ℝ) < (2 : ℝ) ^ (-(k : ℤ)) := zpow_pos two_pos _
            have hle := one_div_le_one_div_of_le hp2 (hpowω k)
            rwa [one_div ((2 : ℝ) ^ (-(k : ℤ))), ← zpow_neg, neg_neg, zpow_natCast] at hle
          have hinv_env : ∀ k > k₁, 1 / lamReal P k ω ≤ (k : ℝ) ^ γ_exp := fun k hk ↦ by
            have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
            have hmul := mul_le_mul_of_nonneg_left (henv k hk) (Real.rpow_nonneg hk_pos.le γ_exp)
            have hcancel : (k : ℝ) ^ γ_exp * ((k : ℝ) ^ (-γ_exp) * (1 / lamReal P k ω)) =
                1 / lamReal P k ω := by
              calc (k : ℝ) ^ γ_exp * ((k : ℝ) ^ (-γ_exp) * (1 / lamReal P k ω))
                  = ((k : ℝ) ^ γ_exp * (k : ℝ) ^ (-γ_exp)) * (1 / lamReal P k ω) := by ring
                _ = 1 * (1 / lamReal P k ω) := by
                    rw [← Real.rpow_add hk_pos, add_neg_cancel, Real.rpow_zero]
                _ = 1 / lamReal P k ω := one_mul _
            linarith
          have hB_le_c : ∀ k ≥ 1, B k ω ≤ c k := fun k hk1 ↦ by
            rcases eq_or_lt_of_le hk1 with rfl | hk2
            · simp [B, c]
            · have hk2' : 2 ≤ k := hk2
              have hkne0 : k ≠ 0 := by omega
              have hkne1 : k ≠ 1 := by omega
              have hlog0 : 0 ≤ Real.log (k : ℝ) :=
                Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
              have hβ0 : 0 ≤ β := by linarith
              simp only [B, c, hkne0, hkne1, hk2', ↓reduceIte]
              rw [show β / lamReal P k ω * Real.log (k : ℝ) =
                (β * Real.log (k : ℝ)) * (1 / lamReal P k ω) by ring]
              split_ifs with hkle
              · exact mul_le_mul_of_nonneg_left (hinv_pow k) (by positivity)
              · exact mul_le_mul_of_nonneg_left (hinv_env k (lt_of_not_ge hkle)) (by positivity)
          have hbias_term : ∀ k ≥ 1,
              0 ≤ 1 / lamReal P k ω - μ_trunc k ω ∧
                1 / lamReal P k ω - μ_trunc k ω ≤ a_bias k := fun k hk1 ↦ by
            have hd_eq := integral_truncGap_sub_eq (hneω k) (hB_nonneg k ω)
            have hd_nonneg : 0 ≤ 1 / lamReal P k ω - μ_trunc k ω := by
              dsimp only [μ_trunc]
              rw [lamReal_def, hd_eq]
              have hp_pos : 0 < (lam P k ω : ℝ) := by rw [← lamReal_def]; exact hposω k
              exact mul_nonneg (pow_nonneg (sub_nonneg.mpr (lam P k ω).2.2) _) (by positivity)
            refine ⟨hd_nonneg, ?_⟩
            rcases eq_or_lt_of_le hk1 with rfl | hk2
            · have hlam1 : lamReal P 1 ω = 1 / 2 := by
                rw [lamReal_def, lam_def, lamPrefix_def, Finset.Icc_self, Finset.prod_singleton,
                  h1ω, hp₂_coe]
              have habs := abs_integral_truncGap_sub_le (hneω 1) (hB_nonneg 1 ω)
              rw [abs_sub_comm, ← lamReal_def, abs_of_nonneg hd_nonneg] at habs
              have hexp_le1 : Real.exp (-lamReal P 1 ω * B 1 ω) ≤ 1 :=
                Real.exp_le_one_iff.mpr (by
                  have h1 : 0 ≤ lamReal P 1 ω * B 1 ω :=
                    mul_nonneg (lamReal_nonneg P 1 ω) (hB_nonneg 1 ω)
                  linarith)
              have hB1 : B 1 ω = (M₁ : ℝ) := by simp [B]
              have ha1 : a_bias 1 = Real.exp 1 * (2 + (M₁ : ℝ)) := by simp [a_bias]
              rw [ha1]
              refine habs.trans ?_
              rw [hlam1, hB1, show (1 : ℝ) / (1 / 2) = 2 by norm_num]
              calc Real.exp 1 * Real.exp (-(1 / 2 : ℝ) * (M₁ : ℝ)) * (2 + (M₁ : ℝ))
                  ≤ Real.exp 1 * 1 * (2 + (M₁ : ℝ)) := by
                    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                    exact mul_le_mul_of_nonneg_left
                      (by rw [← hlam1, ← hB1]; exact hexp_le1) (Real.exp_pos 1).le
                _ = Real.exp 1 * (2 + (M₁ : ℝ)) := by ring
            · have hk2' : 2 ≤ k := hk2
              have hkne0 : k ≠ 0 := by omega
              have hkne1 : k ≠ 1 := by omega
              have hBk : B k ω = β / (lam P k ω : ℝ) * Real.log (k : ℝ) := by
                simp [B, hkne1, hk2', lamReal_def]
              have hlog_bd := integral_truncGap_log_sub_le (hneω k) (by linarith : 0 ≤ β) hk1
              dsimp only [μ_trunc]
              rw [lamReal_def, hBk]
              refine hlog_bd.trans ?_
              rw [← lamReal_def, show Real.exp 1 * (k : ℝ) ^ (-β) *
                  (1 / lamReal P k ω + β * Real.log (k : ℝ) / lamReal P k ω) =
                Real.exp 1 * (k : ℝ) ^ (-β) * (1 + β * Real.log (k : ℝ)) *
                  (1 / lamReal P k ω) by ring]
              simp only [a_bias, hkne0, hkne1, ↓reduceIte]
              have hlog0 : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk1)
              have hβ0 : 0 ≤ β := by linarith
              split_ifs with hkle
              · exact mul_le_mul_of_nonneg_left (hinv_pow k) (by positivity)
              · exact mul_le_mul_of_nonneg_left (hinv_env k (lt_of_not_ge hkle)) (by positivity)
          simp only [A, mem_compl_iff, mem_ofPred_eq, not_forall, not_lt] at hωA
          obtain ⟨n, hn, hωn⟩ := hωA
          obtain ⟨hn_base, _, hn_rem, _⟩ := hn₀ n hn.le
          have hn2 : 2 ≤ n := (le_max_right k₁ 2).trans hn_base
          have hn1 : 1 ≤ n := by omega
          have hn_gt_k₁ : k₁ < n := by
            have hk₁_le_n₀ : k₁ ≤ n₀ := (le_max_left k₁ 2).trans (hn₀ n₀ le_rfl).1
            omega
          refine ⟨n, hn, ?_⟩
          have hX_eq : X (n - 1) ω =
              ∑ k ∈ Finset.Icc 1 (n - 1),
                (((P (k + 1) ω - P k ω : ℕ) : ℝ) - μ_trunc k ω) := by
            dsimp only [X]
            rw [sum_range_succ_eq_sum_Icc (fun k ↦
              H_trunc k ω * (truncGap (B k ω) (P (k + 1) ω - P k ω) - μ_trunc k ω)) (n - 1)]
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
            have hHk : H_trunc k ω = 1 :=
              ite_eq_left_iff.mpr (fun hnot ↦ absurd (hB_le_c k hk1) hnot)
            have hgap_le : ((P (k + 1) ω - P k ω : ℕ) : ℝ) ≤ B k ω := by
              by_contra hgt
              exact htr ⟨k, hk1, lt_of_not_ge hgt⟩
            rw [hHk, one_mul, truncGap_apply,
              ite_eq_left_iff.mpr (fun hnot ↦ absurd hgap_le hnot)]
          have hbias_le :
              |∑ k ∈ Finset.Icc 1 (n - 1), (1 / lamReal P k ω - μ_trunc k ω)| ≤ C_bias := by
            rw [abs_of_nonneg (Finset.sum_nonneg fun k hk ↦
              (hbias_term k (Finset.mem_Icc.mp hk).1).1)]
            calc ∑ k ∈ Finset.Icc 1 (n - 1), (1 / lamReal P k ω - μ_trunc k ω)
                ≤ ∑ k ∈ Finset.Icc 1 (n - 1), a_bias k :=
                  Finset.sum_le_sum fun k hk ↦ (hbias_term k (Finset.mem_Icc.mp hk).1).2
              _ ≤ C_bias := hsum_bias.sum_le_tsum _ fun k _ ↦ ha_bias_nonneg k
          have hrem_lt : C_bias + |2 - 1 / lamReal P n ω| <
              Real.sqrt ((n : ℝ) ^ α) / 2 := by
            have hn_pos : (0 : ℝ) < n := by positivity
            have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
            have hn_q_ge1 : 1 ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
              Real.one_le_rpow hn_ge1 (by norm_num)
            have hinv_n : 1 / lamReal P n ω ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
              (hinv_env n hn_gt_k₁).trans (Real.rpow_le_rpow_of_exponent_le hn_ge1 hγ_le_quarter)
            have habs_2 : |2 - 1 / lamReal P n ω| ≤ 2 + (n : ℝ) ^ (1 / 4 : ℝ) := by
              have hpos_inv : 0 < 1 / lamReal P n ω := one_div_pos.mpr (hposω n)
              rw [abs_le]
              exact ⟨by linarith, by linarith⟩
            have hsqrt_eq : Real.sqrt ((n : ℝ) ^ α) =
                (n : ℝ) ^ (α / 2 - 1 / 4) * (n : ℝ) ^ (1 / 4 : ℝ) := by
              rw [← Real.rpow_add hn_pos, sub_add_cancel, Real.sqrt_eq_rpow,
                ← Real.rpow_mul hn_pos.le]
              congr 1
              ring
            rw [hsqrt_eq]
            have hmul :=
              mul_le_mul_of_nonneg_right hn_rem (by positivity : 0 ≤ (n : ℝ) ^ (1 / 4 : ℝ))
            nlinarith
          have hrel : (P n ω : ℝ) - ∑ k ∈ Finset.Icc 1 n, 1 / lamReal P k ω =
              X (n - 1) ω - (∑ k ∈ Finset.Icc 1 (n - 1), (1 / lamReal P k ω - μ_trunc k ω)) +
                (2 - 1 / lamReal P n ω) := by
            rw [hdecompω n hn1, hX_eq, ← Finset.sum_sub_distrib]
            have hsum_congr : (∑ k ∈ Finset.Icc 1 (n - 1),
                ((((P (k + 1) ω - P k ω : ℕ) : ℝ) - μ_trunc k ω) -
                  (1 / lamReal P k ω - μ_trunc k ω))) =
                ∑ k ∈ Finset.Icc 1 (n - 1),
                  (((P (k + 1) ω - P k ω : ℕ) : ℝ) - 1 / lamReal P k ω) :=
              Finset.sum_congr rfl fun k _ ↦ by ring
            rw [hsum_congr]
          have htri : |(P n ω : ℝ) - ∑ k ∈ Finset.Icc 1 n, 1 / lamReal P k ω| ≤
              |X (n - 1) ω| +
                |∑ k ∈ Finset.Icc 1 (n - 1), (1 / lamReal P k ω - μ_trunc k ω)| +
                |2 - 1 / lamReal P n ω| := by
            rw [hrel]
            exact (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
          linarith
        · exact Or.inl (Or.inr henv)
    · exact Or.inl (Or.inl (Or.inl hW))
  have hA_compl_le : μ Aᶜ ≤ ENNReal.ofReal ε' := by
    calc μ Aᶜ
        ≤ μ (W₀ᶜ ∪ E_trunc ∪ G_envᶜ ∪ E_azuma) := measure_mono hA_compl_sub
      _ ≤ μ (W₀ᶜ ∪ E_trunc ∪ G_envᶜ) + μ E_azuma := measure_union_le _ _
      _ ≤ (μ (W₀ᶜ ∪ E_trunc) + μ G_envᶜ) + μ E_azuma :=
          add_le_add (measure_union_le _ _) le_rfl
      _ ≤ ((μ W₀ᶜ + μ E_trunc) + μ G_envᶜ) + μ E_azuma :=
          add_le_add (add_le_add (measure_union_le _ _) le_rfl) le_rfl
      _ ≤ ((0 + ENNReal.ofReal (ε' / 4)) + ENNReal.ofReal (ε' / 4)) +
            ENNReal.ofReal (ε' / 4) := by
          rw [hW₀_compl]
          exact add_le_add (add_le_add (add_le_add le_rfl hE_trunc_lt.le) hG_env_compl.le)
            hE_azuma_lt.le
      _ ≤ ENNReal.ofReal ε' := by
          rw [zero_add, ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by linarith)
  have hA_compl_real : μ.real Aᶜ ≤ ε' := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal hε'_pos.le hA_compl_le
  refine ⟨n₀, ?_⟩
  have hcompl_eq : μ.real Aᶜ = 1 - μ.real A := measureReal_compl_eq_one_sub hA_meas
  linarith

/-- **Uniform-in-tail annealed concentration around `∑_{k=1}^n 1 / λ_k` (non-strict form)**: for
every renewal covering process `(P_n)_{n ≥ 1}`, every `α > 1`, and every `ε > 0`, there exists
`n₀ : ℕ` such that
`1 - ε ≤ μ.real {ω | ∀ n > n₀, |P_n(ω) - ∑_{k=1}^n 1 / λ_k(ω)| ≤ √(n^α)}`. -/
theorem annealed_concentration_P_sub_sum_inv_lamReal {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Ω → ℕ} {μ : Measure Ω} (hP : IsRenewalCoveringProcess P μ)
    {α ε : ℝ} (hα : 1 < α) (hε : 0 < ε) :
    ∃ n₀ : ℕ, 1 - ε ≤ μ.real {ω | ∀ n > n₀,
      |(P n ω : ℝ) - ∑ k ∈ Finset.Icc 1 n, 1 / lamReal P k ω| ≤
        Real.sqrt ((n : ℝ) ^ α)} := by
  have := hP.isProbabilityMeasure
  obtain ⟨n₀, hn₀⟩ := annealed_concentration_P_sub_sum_inv_lamReal_lt hP hα hε
  refine ⟨n₀, hn₀.le.trans ?_⟩
  exact measureReal_mono fun _ hω n hn ↦ (hω n hn).le

end Papers.arxiv_2405_05793
