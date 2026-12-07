module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evangelia Dragazi, Shuaiqiang Liu, Antonis
   Papapantoleon, "Improved model-free bounds for multi-asset options using option-implied
   information and deep learning", arXiv:2404.02343 (v1), https://arxiv.org/abs/2404.02343.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_02343.StaircaseCoercivity

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.FinCases

/-!
# 2-Asset Staircase Counterexample and Relaxed Borel Attainment

This module proves that `ceOptimalMeasure` attains
`superhedgingPrice ceMarginals ceOption cePrice ceTarget = 10 / 9` (`ceOptimalMeasure_optimal`),
refutes both `ceOptimalMeasure`-a.e. replication (`ce_not_exists_ae_replicating_strategy`) and
primal attainment (`ce_not_exists_attaining_strategy`) over bounded continuous strategies `C_b(ℝ)`,
constructs an explicit bounded Borel strategy `(ceBorelPsi, 0)` attaining the superhedging price
and replicating `ceTarget` `ceOptimalMeasure`-almost everywhere in the relaxed `L¹(ν)` Borel class
(`ce_exists_measurableStrategy_attaining`), establishes unconditional `L¹(ceOptimalMeasure)`
`ε`-replication over `C_b(ℝ)` (`ce_forall_pos_exists_strategy_integral_abs_sub_lt`), and bundles
the complete counterexample and sharp repair contrast
(`section3_optimalStrategies_counterexample`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2404_02343.ceBorelPsi`,
  `Papers.arxiv_2404_02343.ceBorelPsi_mem_measurableSuperhedgingStrategies`, and
  `Papers.arxiv_2404_02343.ceBorelPsi_cost`: explicit bounded Borel single-asset strategy in
  `measurableSuperhedgingStrategies ceMarginals ceOption ceTarget` with cost `10 / 9`.
* `Papers.arxiv_2404_02343.ceOptimalMeasure_optimal`: dual optimality
  `superhedgingPrice ceMarginals ceOption cePrice ceTarget = 10 / 9` and equality with
  `∫ x, ceTarget x ∂ceOptimalMeasure`.
* `Papers.arxiv_2404_02343.ce_exists_measurableStrategy_attaining` and
  `Papers.arxiv_2404_02343.ce_measurableStrategy_ae_eq_iff_integral_eq`: primal attainment,
  `ceOptimalMeasure`-a.e. replication, and optimality characterization in
  `measurableSuperhedgingStrategies`.
* `Papers.arxiv_2404_02343.ce_not_exists_ae_replicating_strategy` and
  `Papers.arxiv_2404_02343.ce_not_exists_attaining_strategy`: nonexistence of
  `ceOptimalMeasure`-a.e. replicating and primal attaining strategies in
  `superhedgingStrategies ceOption ceTarget` over `C_b(ℝ)`.
* `Papers.arxiv_2404_02343.ce_forall_pos_exists_strategy_integral_abs_sub_lt`: `L¹`
  `ε`-replication over `C_b(ℝ)` holds for every `ε > 0` despite failure at `ε = 0`.
* `Papers.arxiv_2404_02343.section3_optimalStrategies_counterexample`: combined statement of all
  verified hypotheses, `C_b(ℝ)` non-attainment and non-replication, and `L¹(ν)` Borel attainment.

## Source correspondence

Formalizes the counterexample and sharp Borel-class contrast for Section 3 (Proposition 3.1,
lines 775–789) of `main.tex` (`arXiv:2404.02343v1`).

## Formalization Notes

* Section 3 (Proposition 3.1, `arXiv:2404.02343v1`, lines 775–789): Lines 775–776 cite
  Bartl, Kupper, Lux, Papapantoleon, and Eckstein (2022, Proposition 2.8) to assert existence of a
  primal attaining strategy `(ψ⋆, b⋆) ∈ Θ(f)` with `ψ⋆ j ∈ C_b(ℝ)`, and the Proposition on lines
  779–789 states unconditionally that optimality `Φ(f) = ∫ f dμ⋆` implies existence of a
  `μ⋆`-a.e. replicating strategy `(ψ, b) ∈ Θ(f)`. Here `(ceMarginals, ceOption, cePrice, ceTarget)`
  satisfies all standing, no-arbitrage (`ce_not_existsUniformStrongArbitrage`), and coercivity
  (`ce_coercive`) hypotheses while failing both claims over `C_b(ℝ)` and satisfying both in the
  relaxed `L¹(ν)` Borel strategy class of Bartl et al. (2022).
-/

public section

open Filter MeasureTheory
open scoped BoundedContinuousFunction ENNReal Topology

noncomputable section

namespace Papers.arxiv_2404_02343

/-! ### Expected Target Payoff under `ceOptimalMeasure` -/

private lemma ce_tsum_half_pow : (∑' n : ℕ, (1 / 2 : ℝ≥0∞) ^ n) = 2 := by
  rw [ENNReal.tsum_geometric]
  norm_num

private lemma ce_tsum_quarter_pow_real : (∑' k : ℕ, (1 / 4 : ℝ) ^ k) = 4 / 3 := by
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

private lemma ce_tsum_half_pow_real : (∑' n : ℕ, (1 / 2 : ℝ) ^ n) = 2 := by
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

private lemma integral_ceOptimalMeasure_target :
    ∫ x, ceTarget x ∂ceOptimalMeasure = 10 / 9 := by
  let μ₁ : Measure (Fin 2 → ℝ) := Measure.sum fun n : ℕ ↦
    ((1 / 3 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ n) • Measure.dirac ![ceX n, ceY n]
  let μ₂ : Measure (Fin 2 → ℝ) := Measure.sum fun n : ℕ ↦
    ((1 / 6 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ n) • Measure.dirac ![ceX (n + 1), ceY n]
  have hfin₁ : IsFiniteMeasure μ₁ := ⟨by
    simp only [μ₁, Measure.sum_apply _ MeasurableSet.univ, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      mul_one, ENNReal.tsum_mul_left, ce_tsum_half_pow]
    exact ENNReal.mul_lt_top (by norm_num) (by norm_num)⟩
  have hfin₂ : IsFiniteMeasure μ₂ := ⟨by
    simp only [μ₂, Measure.sum_apply _ MeasurableSet.univ, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      mul_one, ENNReal.tsum_mul_left, ce_tsum_half_pow]
    exact ENNReal.mul_lt_top (by norm_num) (by norm_num)⟩
  have hopt_eq : ceOptimalMeasure = μ₁ + μ₂ := ceOptimalMeasure_def
  rw [hopt_eq, integral_add_measure (ceTarget.integrable μ₁) (ceTarget.integrable μ₂)]
  have hi₁ : ∫ x, ceTarget x ∂μ₁ = 2 / 3 := by
    rw [integral_sum_dirac fun n ↦ ENNReal.mul_ne_top (by norm_num) (by norm_num)]
    have hterm : ∀ n : ℕ,
        (((1 / 3 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ n).toReal) • ceTarget ![ceX n, ceY n] =
          (1 / 3 : ℝ) * (1 / 2 : ℝ) ^ n := by
      intro n
      rw [ceTarget_at_diag n, smul_eq_mul, mul_one, ENNReal.toReal_mul, ENNReal.toReal_pow]
      simp
    simp_rw [hterm, tsum_mul_left, ce_tsum_half_pow_real]
    norm_num
  have hi₂ : ∫ x, ceTarget x ∂μ₂ = 4 / 9 := by
    rw [integral_sum_dirac fun n ↦ ENNReal.mul_ne_top (by norm_num) (by norm_num)]
    have hsplit := tsum_even_add_odd
      (f := fun n : ℕ ↦
        (((1 / 6 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ n).toReal) • ceTarget ![ceX (n + 1), ceY n])
    have hsum : Summable fun n : ℕ ↦
        (((1 / 6 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ n).toReal) • ceTarget ![ceX (n + 1), ceY n] := by
      refine Summable.of_norm_bounded (g := fun n : ℕ ↦ (1 / 3 : ℝ) * (1 / 2 : ℝ) ^ n)
        ((summable_geometric_two).mul_left (1 / 3)) fun n ↦ ?_
      rw [Real.norm_eq_abs, smul_eq_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      have hw_eq : (((1 / 6 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ n).toReal) =
          (1 / 6 : ℝ) * (1 / 2 : ℝ) ^ n := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_pow]
        simp
      have hf_le : |ceTarget ![ceX (n + 1), ceY n]| ≤ 2 := by
        rw [ceTarget_at_shift n]
        split_ifs <;> norm_num
      rw [hw_eq]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]
    rw [← hsplit (hsum.comp_injective fun _ _ h ↦ by omega)
      (hsum.comp_injective fun _ _ h ↦ by omega)]
    have heven : (∑' k : ℕ, (((1 / 6 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ (2 * k)).toReal) •
        ceTarget ![ceX (2 * k + 1), ceY (2 * k)]) = 4 / 9 := by
      have hterm : ∀ k : ℕ,
          (((1 / 6 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ (2 * k)).toReal) •
              ceTarget ![ceX (2 * k + 1), ceY (2 * k)] =
            (1 / 3 : ℝ) * (1 / 4 : ℝ) ^ k := by
        intro k
        rw [ceTarget_at_diag_le_even k, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_pow]
        have hpow : (1 / 2 : ℝ) ^ (2 * k) = (1 / 4 : ℝ) ^ k := by rw [pow_mul]; norm_num
        simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
        rw [hpow]
        ring
      simp_rw [hterm, tsum_mul_left, ce_tsum_quarter_pow_real]
      norm_num
    have hodd : (∑' k : ℕ, (((1 / 6 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ (2 * k + 1)).toReal) •
        ceTarget ![ceX (2 * k + 1 + 1), ceY (2 * k + 1)]) = 0 := by
      have hterm : ∀ k : ℕ,
          (((1 / 6 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ (2 * k + 1)).toReal) •
              ceTarget ![ceX (2 * k + 1 + 1), ceY (2 * k + 1)] = 0 := by
        intro k
        rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega, ceTarget_at_diag_le_odd k, smul_zero]
      simp_rw [hterm, tsum_zero]
    rw [heven, hodd, add_zero]
  rw [hi₁, hi₂]
  norm_num

/-! ### Explicit Relaxed Borel Superhedging Certificate `ceBorelPsi` -/

private def ceBorelPsi0 (t : ℝ) : ℝ :=
  4 - ∑' m : ℕ, if t = ceX m then (if Odd m then (2 : ℝ) else 3) else 0

private def ceBorelPsi1 (y : ℝ) : ℝ :=
  4 - ∑' n : ℕ, if y = ceY n then (if Odd n then (5 : ℝ) else 4) else 0

/-- Explicit bounded Borel single-asset legs `ceBorelPsi : Fin 2 → ℝ → ℝ`: `ceBorelPsi 0` takes
values `1` on even `ceX (2 * k)`, `2` on odd `ceX (2 * k + 1)`, and `4` outside `Set.range ceX`,
while `ceBorelPsi 1` takes values `0` on even `ceY (2 * k)`, `-1` on odd `ceY (2 * k + 1)`, and `4`
outside `Set.range ceY`. -/
def ceBorelPsi : Fin 2 → ℝ → ℝ
  | 0 => ceBorelPsi0
  | 1 => ceBorelPsi1

private lemma ceBorelPsi0_at_ceX (m : ℕ) :
    ceBorelPsi0 (ceX m) = if Odd m then 2 else 1 := by
  rw [ceBorelPsi0, tsum_eq_single m]
  · simp only [↓reduceIte]
    split_ifs <;> norm_num
  · intro k hk
    exact ite_eq_right_iff.mpr fun heq ↦ absurd (ceX_inj heq).symm hk

private lemma ceBorelPsi0_of_forall_ne {t : ℝ} (ht : ∀ m : ℕ, t ≠ ceX m) :
    ceBorelPsi0 t = 4 := by
  rw [ceBorelPsi0]
  have hz : ∀ m : ℕ, (if t = ceX m then (if Odd m then (2 : ℝ) else 3) else 0) = 0 :=
    fun m ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (ht m)
  simp_rw [hz, tsum_zero, sub_zero]

/-- On staircase atoms `ceX m`, `ceBorelPsi 0` equals `2` for odd `m` and `1` for even `m`. -/
theorem ceBorelPsi_zero_at_ceX (m : ℕ) :
    ceBorelPsi 0 (ceX m) = if Odd m then 2 else 1 :=
  ceBorelPsi0_at_ceX m

/-- Outside the countable set of staircase atoms `ceX m`, `ceBorelPsi 0` equals `4`. -/
theorem ceBorelPsi_zero_of_forall_ne {t : ℝ} (ht : ∀ m : ℕ, t ≠ ceX m) :
    ceBorelPsi 0 t = 4 :=
  ceBorelPsi0_of_forall_ne ht

private lemma ceBorelPsi0_bounds (t : ℝ) : 1 ≤ ceBorelPsi0 t ∧ ‖ceBorelPsi0 t‖ ≤ 4 := by
  by_cases h : ∃ m : ℕ, t = ceX m
  · obtain ⟨m, rfl⟩ := h
    rw [ceBorelPsi0_at_ceX, Real.norm_eq_abs]
    split_ifs <;> norm_num
  · push Not at h
    rw [ceBorelPsi0_of_forall_ne h, Real.norm_eq_abs]
    norm_num

private lemma ceBorelPsi1_at_ceY (n : ℕ) :
    ceBorelPsi1 (ceY n) = if Odd n then -1 else 0 := by
  rw [ceBorelPsi1, tsum_eq_single n]
  · simp only [↓reduceIte]
    split_ifs <;> norm_num
  · intro k hk
    exact ite_eq_right_iff.mpr fun heq ↦ absurd (ceY_inj heq).symm hk

private lemma ceBorelPsi1_of_forall_ne {y : ℝ} (hy : ∀ n : ℕ, y ≠ ceY n) :
    ceBorelPsi1 y = 4 := by
  rw [ceBorelPsi1]
  have hz : ∀ n : ℕ, (if y = ceY n then (if Odd n then (5 : ℝ) else 4) else 0) = 0 :=
    fun n ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hy n)
  simp_rw [hz, tsum_zero, sub_zero]

/-- On staircase atoms `ceY n`, `ceBorelPsi 1` equals `-1` for odd `n` and `0` for even `n`. -/
theorem ceBorelPsi_one_at_ceY (n : ℕ) :
    ceBorelPsi 1 (ceY n) = if Odd n then -1 else 0 :=
  ceBorelPsi1_at_ceY n

/-- Outside the countable set of staircase atoms `ceY n`, `ceBorelPsi 1` equals `4`. -/
theorem ceBorelPsi_one_of_forall_ne {y : ℝ} (hy : ∀ n : ℕ, y ≠ ceY n) :
    ceBorelPsi 1 y = 4 :=
  ceBorelPsi1_of_forall_ne hy

private lemma ceBorelPsi1_bounds (y : ℝ) : -1 ≤ ceBorelPsi1 y ∧ ‖ceBorelPsi1 y‖ ≤ 4 := by
  by_cases h : ∃ n : ℕ, y = ceY n
  · obtain ⟨n, rfl⟩ := h
    rw [ceBorelPsi1_at_ceY, Real.norm_eq_abs]
    split_ifs <;> norm_num
  · push Not at h
    rw [ceBorelPsi1_of_forall_ne h, Real.norm_eq_abs]
    norm_num

private lemma measurable_ceBorelPsi : ∀ j, Measurable (ceBorelPsi j)
  | 0 => measurable_const.sub (Measurable.tsum fun m ↦
      Measurable.ite (measurableSet_singleton (ceX m)) measurable_const measurable_const)
  | 1 => measurable_const.sub (Measurable.tsum fun n ↦
      Measurable.ite (measurableSet_singleton (ceY n)) measurable_const measurable_const)

private lemma integrable_ceBorelPsi : ∀ j, Integrable (ceBorelPsi j) (ceMarginals j)
  | 0 => Integrable.of_bound (measurable_ceBorelPsi 0).aestronglyMeasurable 4
      (Filter.Eventually.of_forall fun t ↦ (ceBorelPsi0_bounds t).2)
  | 1 => Integrable.of_bound (measurable_ceBorelPsi 1).aestronglyMeasurable 4
      (Filter.Eventually.of_forall fun y ↦ (ceBorelPsi1_bounds y).2)

private lemma ceBorelPsi_eq_at_diag (n : ℕ) :
    ceBorelPsi0 (ceX n) + ceBorelPsi1 (ceY n) = ceTarget ![ceX n, ceY n] := by
  rw [ceBorelPsi0_at_ceX, ceBorelPsi1_at_ceY, ceTarget_at_diag]
  split_ifs <;> norm_num

private lemma ceBorelPsi_eq_at_shift (n : ℕ) :
    ceBorelPsi0 (ceX (n + 1)) + ceBorelPsi1 (ceY n) = ceTarget ![ceX (n + 1), ceY n] := by
  rw [ceBorelPsi0_at_ceX, ceBorelPsi1_at_ceY, ceTarget_at_shift]
  by_cases he : Even n
  · have ho1 : Odd (n + 1) := by obtain ⟨k, hk⟩ := he; exact ⟨k, by omega⟩
    have hno : ¬ Odd n := Nat.not_odd_iff_even.mpr he
    simp [he, ho1, hno]
  · obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp he
    have ho : Odd (2 * k + 1) := ⟨k, rfl⟩
    have hno1 : ¬ Odd (2 * k + 1 + 1) := by rintro ⟨l, hl⟩; omega
    simp [he, ho, hno1]

private lemma ceBorelPsi_superhedges (x : Fin 2 → ℝ) :
    ceTarget x ≤ measurableStrategyPayoff ceOption ceBorelPsi 0 x := by
  simp only [measurableStrategyPayoff_apply, Fin.sum_univ_two, Finset.univ_unique,
    Finset.sum_singleton, Pi.zero_apply, zero_mul, add_zero]
  change ceTarget x ≤ ceBorelPsi0 (x 0) + ceBorelPsi1 (x 1)
  by_cases hx0 : ∃ m : ℕ, x 0 = ceX m
  · obtain ⟨m, hm⟩ := hx0
    by_cases hx1 : ∃ n : ℕ, x 1 = ceY n
    · obtain ⟨n, hn⟩ := hx1
      have hx_eq : x = ![ceX m, ceY n] := by ext j; fin_cases j <;> simp [hm, hn]
      rw [hm, hn, hx_eq]
      rcases eq_or_ne m n with rfl | hmn
      · exact (ceBorelPsi_eq_at_diag m).ge
      · by_cases hms : m = n + 1
        · subst hms
          exact (ceBorelPsi_eq_at_shift n).ge
        · rw [ceTarget_at_off hmn hms, ceBorelPsi0_at_ceX, ceBorelPsi1_at_ceY]
          split_ifs <;> norm_num
    · push Not at hx1
      linarith [ceTarget_le_three x, (ceBorelPsi0_bounds (x 0)).1, ceBorelPsi1_of_forall_ne hx1]
  · push Not at hx0
    linarith [ceTarget_le_three x, ceBorelPsi0_of_forall_ne hx0, (ceBorelPsi1_bounds (x 1)).1]

/-- `(ceBorelPsi, 0)` belongs to `measurableSuperhedgingStrategies ceMarginals ceOption ceTarget`.
-/
theorem ceBorelPsi_mem_measurableSuperhedgingStrategies :
    (ceBorelPsi, (0 : Fin 1 → ℝ)) ∈
      measurableSuperhedgingStrategies ceMarginals ceOption ceTarget :=
  ⟨measurable_ceBorelPsi, integrable_ceBorelPsi, ceBorelPsi_superhedges⟩

private lemma ceBorelPsi_payoff_eq :
    measurableStrategyPayoff ceOption ceBorelPsi 0 =
      fun x : Fin 2 → ℝ ↦ ceBorelPsi 0 (x 0) + ceBorelPsi 1 (x 1) := by
  ext x
  simp [measurableStrategyPayoff_apply, Fin.sum_univ_two]

private lemma integrable_ceBorelPsi_payoff {μ : Measure (Fin 2 → ℝ)}
    (hμ : μ ∈ consistentMeasures ceMarginals ceOption cePrice) :
    Integrable (measurableStrategyPayoff ceOption ceBorelPsi 0) μ := by
  have hm0 : μ.map (Function.eval 0) = ceMarginals 0 := hμ.2.1 0
  have hm1 : μ.map (Function.eval 1) = ceMarginals 1 := hμ.2.1 1
  have hi0 : Integrable (fun x : Fin 2 → ℝ ↦ ceBorelPsi 0 (x 0)) μ := by
    have h : Integrable (ceBorelPsi 0) (μ.map (Function.eval 0)) :=
      hm0.symm ▸ integrable_ceBorelPsi 0
    exact h.comp_measurable (measurable_pi_apply 0)
  have hi1 : Integrable (fun x : Fin 2 → ℝ ↦ ceBorelPsi 1 (x 1)) μ := by
    have h : Integrable (ceBorelPsi 1) (μ.map (Function.eval 1)) :=
      hm1.symm ▸ integrable_ceBorelPsi 1
    exact h.comp_measurable (measurable_pi_apply 1)
  rw [ceBorelPsi_payoff_eq]
  exact hi0.add hi1

private lemma integral_ceBorelPsi_of_consistent {μ : Measure (Fin 2 → ℝ)}
    (hμ : μ ∈ consistentMeasures ceMarginals ceOption cePrice) :
    ∫ x, measurableStrategyPayoff ceOption ceBorelPsi 0 x ∂μ =
      measurableStrategyCost ceMarginals cePrice ceBorelPsi 0 := by
  have hm0 : μ.map (Function.eval 0) = ceMarginals 0 := hμ.2.1 0
  have hm1 : μ.map (Function.eval 1) = ceMarginals 1 := hμ.2.1 1
  have hi0 : Integrable (fun x : Fin 2 → ℝ ↦ ceBorelPsi 0 (x 0)) μ := by
    have h : Integrable (ceBorelPsi 0) (μ.map (Function.eval 0)) :=
      hm0.symm ▸ integrable_ceBorelPsi 0
    exact h.comp_measurable (measurable_pi_apply 0)
  have hi1 : Integrable (fun x : Fin 2 → ℝ ↦ ceBorelPsi 1 (x 1)) μ := by
    have h : Integrable (ceBorelPsi 1) (μ.map (Function.eval 1)) :=
      hm1.symm ▸ integrable_ceBorelPsi 1
    exact h.comp_measurable (measurable_pi_apply 1)
  rw [ceBorelPsi_payoff_eq, integral_add hi0 hi1, measurableStrategyCost_def]
  simp only [Fin.sum_univ_two, Finset.univ_unique, Finset.sum_singleton, Pi.zero_apply, zero_mul,
    add_zero]
  rw [← hm0, ← hm1,
    integral_map (measurable_pi_apply 0).aemeasurable
      (measurable_ceBorelPsi 0).aestronglyMeasurable,
    integral_map (measurable_pi_apply 1).aemeasurable
      (measurable_ceBorelPsi 1).aestronglyMeasurable]

private lemma ceBorelPsi_ae_eq :
    ∀ᵐ x ∂ceOptimalMeasure, measurableStrategyPayoff ceOption ceBorelPsi 0 x = ceTarget x := by
  have hpay_meas : Measurable (measurableStrategyPayoff ceOption ceBorelPsi 0) := by
    rw [ceBorelPsi_payoff_eq]
    exact ((measurable_ceBorelPsi 0).comp (measurable_pi_apply 0)).add
      ((measurable_ceBorelPsi 1).comp (measurable_pi_apply 1))
  let S : Set (Fin 2 → ℝ) :=
    {x : Fin 2 → ℝ | measurableStrategyPayoff ceOption ceBorelPsi 0 x ≠ ceTarget x}
  have hS : MeasurableSet S :=
    (measurableSet_eq_fun hpay_meas ceTarget.continuous.measurable).compl
  rw [ae_iff]
  change ceOptimalMeasure S = 0
  simp only [ceOptimalMeasure_def, add_apply, Measure.sum_apply _ hS, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hS, Set.indicator_apply, Pi.one_apply]
  have hdiag : ∀ n : ℕ, ![ceX n, ceY n] ∉ S := fun n hmem ↦
    hmem (by rw [ceBorelPsi_payoff_eq]; exact ceBorelPsi_eq_at_diag n)
  have hshift : ∀ n : ℕ, ![ceX (n + 1), ceY n] ∉ S := fun n hmem ↦
    hmem (by rw [ceBorelPsi_payoff_eq]; exact ceBorelPsi_eq_at_shift n)
  simp_rw [ite_eq_right_iff.mpr fun h ↦ absurd h (hdiag _),
    ite_eq_right_iff.mpr fun h ↦ absurd h (hshift _), mul_zero, tsum_zero, add_zero]

/-- The Borel superhedging strategy `(ceBorelPsi, 0)` has initial cost `10 / 9`. -/
theorem ceBorelPsi_cost :
    measurableStrategyCost ceMarginals cePrice ceBorelPsi 0 = 10 / 9 :=
  (integral_ceBorelPsi_of_consistent ceOptimalMeasure_mem).symm.trans
    ((integral_congr_ae ceBorelPsi_ae_eq).trans integral_ceOptimalMeasure_target)

/-! ### Dual Optimality of `ceOptimalMeasure` and Borel Primal Attainment -/

private lemma ceTarget_le_of_consistent {μ : Measure (Fin 2 → ℝ)}
    (hμ : μ ∈ consistentMeasures ceMarginals ceOption cePrice) :
    ∫ x, ceTarget x ∂μ ≤ 10 / 9 := by
  have : IsProbabilityMeasure μ := hμ.1
  calc
    ∫ x, ceTarget x ∂μ
      ≤ ∫ x, measurableStrategyPayoff ceOption ceBorelPsi 0 x ∂μ :=
        integral_mono (ceTarget.integrable μ) (integrable_ceBorelPsi_payoff hμ)
          ceBorelPsi_superhedges
    _ = measurableStrategyCost ceMarginals cePrice ceBorelPsi 0 :=
        integral_ceBorelPsi_of_consistent hμ
    _ = 10 / 9 := ceBorelPsi_cost

/-- `ceOptimalMeasure` attains `superhedgingPrice ceMarginals ceOption cePrice ceTarget = 10 / 9`.
-/
theorem ceOptimalMeasure_optimal :
    superhedgingPrice ceMarginals ceOption cePrice ceTarget = 10 / 9 ∧
      superhedgingPrice ceMarginals ceOption cePrice ceTarget =
        ∫ x, ceTarget x ∂ceOptimalMeasure := by
  have hval : ∫ x, ceTarget x ∂ceOptimalMeasure = 10 / 9 := integral_ceOptimalMeasure_target
  have hprice_eq :
      superhedgingPrice ceMarginals ceOption cePrice ceTarget = 10 / 9 := by
    rw [superhedgingPrice_eq_sSup_consistentMeasures (by decide)
      ce_not_existsUniformStrongArbitrage ceTarget]
    refine le_antisymm ?_ ?_
    · refine csSup_le
        ⟨∫ x, ceTarget x ∂ceOptimalMeasure, ceOptimalMeasure, ceOptimalMeasure_mem, rfl⟩ ?_
      rintro _ ⟨μ, hμ, rfl⟩
      exact ceTarget_le_of_consistent hμ
    · rw [← hval]
      obtain ⟨μ_max, hμ_max, hle_max, _⟩ :=
        exists_mem_consistentMeasures_integral_eq_superhedgingPrice (by decide)
          ce_not_existsUniformStrongArbitrage ceTarget
      exact le_csSup ⟨∫ x, ceTarget x ∂μ_max, fun _ ⟨μ, hμ, h⟩ ↦ h ▸ hle_max μ hμ⟩
        ⟨ceOptimalMeasure, ceOptimalMeasure_mem, rfl⟩
  exact ⟨hprice_eq, hprice_eq.trans hval.symm⟩

/-- In the relaxed `L¹(ν)` Borel strategy class `measurableSuperhedgingStrategies`,
`(ceBorelPsi, 0)` both attains `superhedgingPrice ceMarginals ceOption cePrice ceTarget` and
replicates `ceTarget` `ceOptimalMeasure`-almost everywhere. -/
theorem ce_exists_measurableStrategy_attaining :
    ∃ sb ∈ measurableSuperhedgingStrategies ceMarginals ceOption ceTarget,
      measurableStrategyCost ceMarginals cePrice sb.1 sb.2 =
        superhedgingPrice ceMarginals ceOption cePrice ceTarget ∧
      ∀ᵐ x ∂ceOptimalMeasure,
        measurableStrategyPayoff ceOption sb.1 sb.2 x = ceTarget x :=
  ⟨(ceBorelPsi, 0), ceBorelPsi_mem_measurableSuperhedgingStrategies,
    ceBorelPsi_cost.trans ceOptimalMeasure_optimal.1.symm, ceBorelPsi_ae_eq⟩

/-- For any consistent pricing measure `μ₀` in the 2-asset staircase market, `μ₀` attains
`superhedgingPrice ceMarginals ceOption cePrice ceTarget` if and only if there exists a strategy in
`measurableSuperhedgingStrategies ceMarginals ceOption ceTarget` replicating `ceTarget`
`μ₀`-almost everywhere. -/
theorem ce_measurableStrategy_ae_eq_iff_integral_eq {μ₀ : Measure (Fin 2 → ℝ)}
    (hμ : μ₀ ∈ consistentMeasures ceMarginals ceOption cePrice) :
    (∃ sb ∈ measurableSuperhedgingStrategies ceMarginals ceOption ceTarget,
      ∀ᵐ x ∂μ₀, measurableStrategyPayoff ceOption sb.1 sb.2 x = ceTarget x) ↔
      superhedgingPrice ceMarginals ceOption cePrice ceTarget = ∫ x, ceTarget x ∂μ₀ :=
  exists_measurableStrategy_ae_eq_iff_integral_eq (by decide) hμ
    ⟨(ceBorelPsi, 0), ceBorelPsi_mem_measurableSuperhedgingStrategies,
      ceBorelPsi_cost.trans ceOptimalMeasure_optimal.1.symm⟩

/-! ### Non-Replication and Non-Attainment over Bounded Continuous Strategies -/

private lemma psi_jump_of_ae_replicating {ψ : Fin 2 → (ℝ →ᵇ ℝ)} {b : Fin 1 → ℝ}
    (hae : ∀ᵐ x ∂ceOptimalMeasure, strategyPayoff ceOption ψ b x = ceTarget x) :
    ∀ k : ℕ, 2 ≤ k → 1 ≤ ψ 0 (ceX (2 * k + 1)) - ψ 0 (ceX (2 * k + 2)) := by
  have hdiag_eq : ∀ n : ℕ,
      strategyPayoff ceOption ψ b ![ceX n, ceY n] = ceTarget ![ceX n, ceY n] := by
    intro n
    have hpos : ceOptimalMeasure ({![ceX n, ceY n]} : Set (Fin 2 → ℝ)) ≠ 0 := by
      simp only [ceOptimalMeasure_def, add_apply, Measure.sum_apply _ (measurableSet_singleton _),
        FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_apply,
        Set.mem_singleton_iff, Pi.one_apply]
      intro hzero
      have hterm0 : (∑' m : ℕ, ((1 / 3 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ m) *
          (if ![ceX m, ceY m] = ![ceX n, ceY n] then 1 else 0)) = 0 :=
        nonpos_iff_eq_zero.mp (le_of_le_of_eq le_self_add hzero)
      have hn_le : ((1 / 3 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ n) *
          (if ![ceX n, ceY n] = ![ceX n, ceY n] then 1 else 0) ≤ 0 :=
        (le_tsum (fun m : ℕ ↦ ((1 / 3 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ m) *
          (if ![ceX m, ceY m] = ![ceX n, ceY n] then 1 else 0)) n).trans (le_of_eq hterm0)
      simp only [↓reduceIte, mul_one, nonpos_iff_eq_zero] at hn_le
      exact mul_ne_zero (by norm_num) (pow_ne_zero n (by norm_num)) hn_le
    by_contra hneq
    have hnull : ceOptimalMeasure {x : Fin 2 → ℝ | strategyPayoff ceOption ψ b x ≠ ceTarget x} =
        0 := ae_iff.mp hae
    exact hpos (measure_mono_null (fun x hx ↦ by
      rw [Set.mem_singleton_iff] at hx; rwa [Set.mem_ofPred_eq, hx]) hnull)
  have hshift_eq : ∀ n : ℕ,
      strategyPayoff ceOption ψ b ![ceX (n + 1), ceY n] = ceTarget ![ceX (n + 1), ceY n] := by
    intro n
    have hpos : ceOptimalMeasure ({![ceX (n + 1), ceY n]} : Set (Fin 2 → ℝ)) ≠ 0 := by
      simp only [ceOptimalMeasure_def, add_apply, Measure.sum_apply _ (measurableSet_singleton _),
        FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_apply,
        Set.mem_singleton_iff, Pi.one_apply]
      intro hzero
      have hterm0 : (∑' m : ℕ, ((1 / 6 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ m) *
          (if ![ceX (m + 1), ceY m] = ![ceX (n + 1), ceY n] then 1 else 0)) = 0 :=
        nonpos_iff_eq_zero.mp (le_of_le_of_eq le_add_self hzero)
      have hn_le : ((1 / 6 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ n) *
          (if ![ceX (n + 1), ceY n] = ![ceX (n + 1), ceY n] then 1 else 0) ≤ 0 :=
        (le_tsum (fun m : ℕ ↦ ((1 / 6 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ m) *
          (if ![ceX (m + 1), ceY m] = ![ceX (n + 1), ceY n] then 1 else 0)) n).trans
          (le_of_eq hterm0)
      simp only [↓reduceIte, mul_one, nonpos_iff_eq_zero] at hn_le
      exact mul_ne_zero (by norm_num) (pow_ne_zero n (by norm_num)) hn_le
    by_contra hneq
    have hnull : ceOptimalMeasure {x : Fin 2 → ℝ | strategyPayoff ceOption ψ b x ≠ ceTarget x} =
        0 := ae_iff.mp hae
    exact hpos (measure_mono_null (fun x hx ↦ by
      rw [Set.mem_singleton_iff] at hx; rwa [Set.mem_ofPred_eq, hx]) hnull)
  intro k hk
  have hge4 : (4 : ℝ) ≤ ceY (2 * k + 1) := by
    rw [ceY_def]
    exact_mod_cast (by omega : 4 ≤ 2 * k + 1)
  have h1 := hdiag_eq (2 * k + 1)
  have h2 := hshift_eq (2 * k + 1)
  have hop1 : ceOption 0 ![ceX (2 * k + 1), ceY (2 * k + 1)] = 0 :=
    ceOption_eq_zero_of_ge_four (by simpa using hge4)
  have hop2 : ceOption 0 ![ceX (2 * k + 1 + 1), ceY (2 * k + 1)] = 0 :=
    ceOption_eq_zero_of_ge_four (by simpa using hge4)
  simp only [strategyPayoff_apply, Fin.sum_univ_two, Finset.univ_unique, Finset.sum_singleton,
    Matrix.cons_val_zero, Matrix.cons_val_one, ceTarget_at_diag (2 * k + 1)] at h1 h2
  change ψ 0 (ceX (2 * k + 1)) + ψ 1 (ceY (2 * k + 1)) +
      b 0 * ceOption 0 ![ceX (2 * k + 1), ceY (2 * k + 1)] = 1 at h1
  change ψ 0 (ceX (2 * k + 1 + 1)) + ψ 1 (ceY (2 * k + 1)) +
      b 0 * ceOption 0 ![ceX (2 * k + 1 + 1), ceY (2 * k + 1)] =
      ceTarget ![ceX (2 * k + 1 + 1), ceY (2 * k + 1)] at h2
  rw [hop1, mul_zero, add_zero] at h1
  rw [hop2, mul_zero, add_zero, show 2 * k + 1 + 1 = 2 * k + 2 by omega,
    ceTarget_at_diag_le_odd k] at h2
  linarith

/-- Although `ceOptimalMeasure` attains `superhedgingPrice ceMarginals ceOption cePrice ceTarget`,
no bounded continuous superhedging strategy `(ψ, b) ∈ superhedgingStrategies ceOption ceTarget`
replicates `ceTarget` `ceOptimalMeasure`-almost everywhere. -/
theorem ce_not_exists_ae_replicating_strategy :
    ¬ ∃ sb ∈ superhedgingStrategies ceOption ceTarget,
      ∀ᵐ x ∂ceOptimalMeasure, strategyPayoff ceOption sb.1 sb.2 x = ceTarget x := by
  rintro ⟨⟨ψ, b⟩, _, hae⟩
  have hjump := psi_jump_of_ae_replicating hae
  have htend1 : Tendsto (fun k : ℕ ↦ ceX (2 * k + 1)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hsub := hinv.comp (show Tendsto (fun k : ℕ ↦ 2 * k + 2) atTop atTop from
      tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ by omega⟩)
    refine hsub.congr fun k ↦ ?_
    simp [ceX_def, one_div]
    ring
  have htend2 : Tendsto (fun k : ℕ ↦ ceX (2 * k + 2)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hsub := hinv.comp (show Tendsto (fun k : ℕ ↦ 2 * k + 3) atTop atTop from
      tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ by omega⟩)
    refine hsub.congr fun k ↦ ?_
    simp [ceX_def, one_div]
    ring
  have hdiff_tend : Tendsto (fun k : ℕ ↦ ψ 0 (ceX (2 * k + 1)) - ψ 0 (ceX (2 * k + 2)))
      atTop (𝓝 (ψ 0 0 - ψ 0 0)) :=
    ((ψ 0).continuous.continuousAt.tendsto.comp htend1).sub
      ((ψ 0).continuous.continuousAt.tendsto.comp htend2)
  rw [sub_self] at hdiff_tend
  have hge : (1 : ℝ) ≤ 0 :=
    ge_of_tendsto hdiff_tend (eventually_atTop.mpr ⟨2, fun k hk ↦ hjump k hk⟩)
  linarith

/-- No bounded continuous superhedging strategy `(ψ, b) ∈ superhedgingStrategies ceOption ceTarget`
attains `superhedgingPrice ceMarginals ceOption cePrice ceTarget`. -/
theorem ce_not_exists_attaining_strategy :
    ¬ ∃ sb ∈ superhedgingStrategies ceOption ceTarget,
      strategyCost ceMarginals cePrice sb.1 sb.2 =
        superhedgingPrice ceMarginals ceOption cePrice ceTarget := by
  rintro ⟨⟨ψ, b⟩, hsb, hcost⟩
  apply ce_not_exists_ae_replicating_strategy
  exact ⟨(ψ, b), hsb,
    ae_eq_of_strategyCost_eq_integral ceOptimalMeasure_mem hsb
      (hcost.trans ceOptimalMeasure_optimal.2)⟩

/-- Although exact `ceOptimalMeasure`-a.e. replication fails over `C_b(ℝ)`, for every `ε > 0`
there exists a bounded continuous superhedging strategy in
`superhedgingStrategies ceOption ceTarget` whose `L¹(ceOptimalMeasure)` replication error is
strictly less than `ε`. -/
theorem ce_forall_pos_exists_strategy_integral_abs_sub_lt :
    ∀ ε : ℝ, 0 < ε → ∃ sb ∈ superhedgingStrategies ceOption ceTarget,
      ∫ x, |strategyPayoff ceOption sb.1 sb.2 x - ceTarget x| ∂ceOptimalMeasure < ε :=
  (forall_pos_exists_strategy_integral_abs_sub_lt_iff (by decide) ceOptimalMeasure_mem
    ceTarget).mpr ceOptimalMeasure_optimal.2

/-- Combined summary of the 2-asset staircase counterexample: all market consistency,
no-arbitrage, coercivity, and dual optimality hypotheses hold, yet both primal attainment and
`ceOptimalMeasure`-a.e. replication fail over bounded continuous strategies `C_b(ℝ)` while
holding in the relaxed `L¹(ν)` Borel strategy class. -/
theorem section3_optimalStrategies_counterexample :
    ceOptimalMeasure ∈ consistentMeasures ceMarginals ceOption cePrice ∧
      ¬ ExistsUniformStrongArbitrage ceMarginals ceOption cePrice ∧
      (∀ b : Fin 1 → ℝ, b ≠ 0 →
        ∃ μ_pos : Measure (Fin 2 → ℝ), ∃ μ_neg : Measure (Fin 2 → ℝ),
          IsProbabilityMeasure μ_pos ∧ (∀ j, μ_pos.map (Function.eval j) = ceMarginals j) ∧
          IsProbabilityMeasure μ_neg ∧ (∀ j, μ_neg.map (Function.eval j) = ceMarginals j) ∧
          ∫ x, b 0 * ceOption 0 x ∂μ_neg < b 0 * cePrice 0 ∧
          b 0 * cePrice 0 < ∫ x, b 0 * ceOption 0 x ∂μ_pos) ∧
      superhedgingPrice ceMarginals ceOption cePrice ceTarget =
        ∫ x, ceTarget x ∂ceOptimalMeasure ∧
      (¬ ∃ sb ∈ superhedgingStrategies ceOption ceTarget,
        strategyCost ceMarginals cePrice sb.1 sb.2 =
          superhedgingPrice ceMarginals ceOption cePrice ceTarget) ∧
      (¬ ∃ sb ∈ superhedgingStrategies ceOption ceTarget,
        ∀ᵐ x ∂ceOptimalMeasure, strategyPayoff ceOption sb.1 sb.2 x = ceTarget x) ∧
      (∃ sb ∈ measurableSuperhedgingStrategies ceMarginals ceOption ceTarget,
        measurableStrategyCost ceMarginals cePrice sb.1 sb.2 =
          superhedgingPrice ceMarginals ceOption cePrice ceTarget ∧
        ∀ᵐ x ∂ceOptimalMeasure,
          measurableStrategyPayoff ceOption sb.1 sb.2 x = ceTarget x) :=
  ⟨ceOptimalMeasure_mem, ce_not_existsUniformStrongArbitrage, ce_coercive,
    ceOptimalMeasure_optimal.2, ce_not_exists_attaining_strategy,
    ce_not_exists_ae_replicating_strategy, ce_exists_measurableStrategy_attaining⟩

/-- The 2-asset staircase market satisfies `IsDerivativePortfolioCoercive`. -/
theorem ce_isDerivativePortfolioCoercive :
    IsDerivativePortfolioCoercive ceMarginals ceOption cePrice := by
  intro b hb
  obtain ⟨_, μ_neg, _, _, hprob, hmarg, hlt, _⟩ := ce_coercive b hb
  refine ⟨μ_neg, hprob, hmarg, ?_⟩
  simpa only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
    ← integral_const_mul] using hlt

end Papers.arxiv_2404_02343

end
