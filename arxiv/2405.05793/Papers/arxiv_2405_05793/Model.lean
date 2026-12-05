module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto M. Campos, "First order of the
   renewal covering of the natural numbers", arXiv:2405.05793 (v1),
   https://arxiv.org/abs/2405.05793. Original paper copyright (c) 2024 Alberto M. Campos,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original author is implied. See README.md. -/

public import Papers.arxiv_2405_05793.Defs

import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-!
# Renewal Covering Model and Canonical Trajectory Realizations

Parameter bounds, almost-sure sample-path properties, and canonical trajectory-space realizations
for the renewal covering $(P_n)_{n \ge 1}$ of `arXiv:2405.05793v1` (building on
`Papers.arxiv_2405_05793.Defs`).

## Main declarations

* Parameter bounds: `oneSubInvUnit_pos_of_two_le`, `half_le_oneSubInvUnit_of_two_le`,
  `oneSubInvUnit_lt_one_of_pos`, `lamPrefix_coe`, `lamPrefix_coe_of_pos`, `lamPrefix_congr`,
  `lamPrefix_pos`, `lamPrefix_ne_zero`, `two_pow_neg_le_lamPrefix`, `lamReal_nonneg`,
  `lamReal_le_one`, `lamReal_antitone`.
* Process properties: `IsRenewalCoveringProcess.cond_gap_eq_shiftedGeometricMeasure`,
  `prefixVec_eq_iff`, `lamPrefix_extendPrefix`, `IsRenewalCoveringProcess.measurable_prefixVec`,
  `IsRenewalCoveringProcess.measurable_lamReal`, `IsRenewalCoveringProcess.cond_step_fin`,
  `IsRenewalCoveringProcess.strictMono_step_ae`, `IsRenewalCoveringProcess.strictMono_all_ae`,
  `IsRenewalCoveringProcess.strictMonoOn_ae`, `IsRenewalCoveringProcess.ge_succ_ae`,
  `IsRenewalCoveringProcess.two_le_ae`, `IsRenewalCoveringProcess.lamReal_pos_ae`,
  `IsRenewalCoveringProcess.lam_ne_zero_ae`, `IsRenewalCoveringProcess.lamReal_le_half_ae`,
  `IsRenewalCoveringProcess.two_pow_neg_le_lamReal_ae`,
  `IsRenewalCoveringProcess.eq_two_add_sum_gaps_ae`.
* Canonical realizations: `renewalCoveringMeasure` on `ℕ → ℕ`,
  `strictMono_renewalCoveringMeasure_ae`, and `canonicalRenewalCoveringMeasure` on
  `IncreasingNatSeq` (`main.tex`, line 107).

## Formalization Notes

* Line 101 of `main.tex` writes $\prod_{k=1}^j (1 - 1/P_j)$ for $P_j - P_{j-1}$ instead of
  $\prod_{k=1}^{j-1} (1 - 1/P_k)$, and line 109 writes "for each $n > 1$" for the recursion
  starting at $n = 1$ (cf. $P_2 - P_1 \sim \mathrm{Geo}(1 - 1/2)$ on line 94).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2405_05793

/-! ### 1. Deterministic and Random Geometric Parameter Bounds -/

section Parameters

private lemma unitInterval_coe_prod {ι : Type*} (s : Finset ι) (f : ι → unitInterval) :
    ((∏ k ∈ s, f k : unitInterval) : ℝ) = ∏ k ∈ s, (f k : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    rw [Finset.prod_insert hk, Finset.prod_insert hk, Set.Icc.coe_mul, ih]

/-- Positivity of `oneSubInvUnit a` for `a ≥ 2`. -/
theorem oneSubInvUnit_pos_of_two_le {a : ℕ} (ha : 2 ≤ a) :
    0 < (oneSubInvUnit a : ℝ) := by
  rw [oneSubInvUnit_coe_of_pos (by omega)]
  have ha2 : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have ha0 : (0 : ℝ) < a := by linarith
  have hlt : 1 / (a : ℝ) < 1 := by
    rw [div_lt_one ha0]
    linarith
  linarith

/-- Lower bound `1 / 2 ≤ oneSubInvUnit a` for `a ≥ 2`. -/
theorem half_le_oneSubInvUnit_of_two_le {a : ℕ} (ha : 2 ≤ a) :
    (1 / 2 : ℝ) ≤ (oneSubInvUnit a : ℝ) := by
  rw [oneSubInvUnit_coe_of_pos (by omega)]
  have ha2 : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have hle : 1 / (a : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) ha2
  linarith

/-- Strict upper bound `oneSubInvUnit a < 1` for `a ≥ 1`. -/
theorem oneSubInvUnit_lt_one_of_pos {a : ℕ} (ha : 1 ≤ a) :
    (oneSubInvUnit a : ℝ) < 1 := by
  rw [oneSubInvUnit_coe_of_pos ha]
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  linarith [one_div_pos.mpr ha0]

/-- Real coercion of `lamPrefix n a` as a finite product over `[1, n]`. -/
theorem lamPrefix_coe (n : ℕ) (a : ℕ → ℕ) :
    (lamPrefix n a : ℝ) = ∏ k ∈ Finset.Icc 1 n, (oneSubInvUnit (a k) : ℝ) := by
  rw [lamPrefix_def, unitInterval_coe_prod]

/-- Explicit product formula for `(lamPrefix n a : ℝ)` when `1 ≤ a k` on `[1, n]`. -/
theorem lamPrefix_coe_of_pos {n : ℕ} {a : ℕ → ℕ} (ha : ∀ k ∈ Finset.Icc 1 n, 1 ≤ a k) :
    (lamPrefix n a : ℝ) = ∏ k ∈ Finset.Icc 1 n, (1 - 1 / (a k : ℝ)) := by
  rw [lamPrefix_coe]
  exact Finset.prod_congr rfl fun k hk ↦ oneSubInvUnit_coe_of_pos (ha k hk)

/-- Congruence of `lamPrefix n` on sequences agreeing on `[1, n]`. -/
theorem lamPrefix_congr {n : ℕ} {a b : ℕ → ℕ} (h : ∀ k ∈ Finset.Icc 1 n, a k = b k) :
    lamPrefix n a = lamPrefix n b := by
  rw [lamPrefix_def, lamPrefix_def]
  exact Finset.prod_congr rfl fun k hk ↦ by rw [h k hk]

/-- Positivity of `(lamPrefix n a : ℝ)` when `2 ≤ a k` on `[1, n]`. -/
theorem lamPrefix_pos {n : ℕ} {a : ℕ → ℕ} (ha : ∀ k ∈ Finset.Icc 1 n, 2 ≤ a k) :
    0 < (lamPrefix n a : ℝ) := by
  rw [lamPrefix_coe]
  exact Finset.prod_pos fun k hk ↦ oneSubInvUnit_pos_of_two_le (ha k hk)

/-- Non-vanishing of `lamPrefix n a` in `unitInterval` when `2 ≤ a k` on `[1, n]`. -/
theorem lamPrefix_ne_zero {n : ℕ} {a : ℕ → ℕ} (ha : ∀ k ∈ Finset.Icc 1 n, 2 ≤ a k) :
    lamPrefix n a ≠ 0 := by
  intro h0
  have hp := lamPrefix_pos ha
  rw [h0, Set.Icc.coe_zero] at hp
  exact lt_irrefl 0 hp

/-- Exponential lower bound `2 ^ (-n) ≤ lamPrefix n a` when `2 ≤ a k` on `[1, n]`. -/
theorem two_pow_neg_le_lamPrefix {n : ℕ} {a : ℕ → ℕ} (ha : ∀ k ∈ Finset.Icc 1 n, 2 ≤ a k) :
    (2 : ℝ) ^ (-(n : ℤ)) ≤ (lamPrefix n a : ℝ) := by
  rw [lamPrefix_coe]
  calc (2 : ℝ) ^ (-(n : ℤ))
      = ∏ _k ∈ Finset.Icc 1 n, (1 / 2 : ℝ) := by
          rw [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel, zpow_neg, zpow_natCast,
            one_div, inv_pow]
    _ ≤ ∏ k ∈ Finset.Icc 1 n, (oneSubInvUnit (a k) : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num)
            fun k hk ↦ half_le_oneSubInvUnit_of_two_le (ha k hk)

/-- Non-negativity of `lamReal P n ω`. -/
theorem lamReal_nonneg {Ω : Type*} (P : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    0 ≤ lamReal P n ω := by
  rw [lamReal_def]
  exact (lam P n ω).2.1

/-- Upper bound `lamReal P n ω ≤ 1`. -/
theorem lamReal_le_one {Ω : Type*} (P : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    lamReal P n ω ≤ 1 := by
  rw [lamReal_def]
  exact (lam P n ω).2.2

/-- Monotonicity: `n ↦ lamReal P n ω` is antitone on `ℕ`. -/
theorem lamReal_antitone {Ω : Type*} (P : ℕ → Ω → ℕ) (ω : Ω) :
    Antitone (fun n ↦ lamReal P n ω) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  rw [lamReal_succ]
  exact mul_le_of_le_one_right (lamReal_nonneg P n ω) (oneSubInvUnit (P (n + 1) ω)).2.2

end Parameters

/-! ### 2. Renewal Covering Process Properties -/

section ProcessProperties

/-- Conditional probability form matching equation `\label{eq:independentgeogiven}` whenever
the prefix event has positive probability. -/
theorem IsRenewalCoveringProcess.cond_gap_eq_shiftedGeometricMeasure {Ω : Type*}
    [MeasurableSpace Ω] {P : ℕ → Ω → ℕ} {μ : Measure Ω} (hP : IsRenewalCoveringProcess P μ)
    {n : ℕ} (hn : 1 ≤ n) (a : ℕ → ℕ)
    (hpos : μ {ω | ∀ k ∈ Finset.Icc 1 n, P k ω = a k} ≠ 0) (j : ℕ) :
    (μ[| {ω | ∀ k ∈ Finset.Icc 1 n, P k ω = a k}]).real {ω | P (n + 1) ω - P n ω = j} =
      (shiftedGeometricMeasure (lamPrefix n a)).real {j} := by
  have := hP.isProbabilityMeasure
  let A : Set Ω := {ω | ∀ k ∈ Finset.Icc 1 n, P k ω = a k}
  have hA_eq : A = ⋂ k ∈ Finset.Icc 1 n, P k ⁻¹' {a k} := by ext ω; simp [A]
  have hA_meas : MeasurableSet A := by
    rw [hA_eq]
    exact Finset.measurableSet_biInter _ fun k hk ↦
      (hP.measurable k (Finset.mem_Icc.mp hk).1) (measurableSet_singleton (a k))
  have hA_inter : A ∩ {ω | P (n + 1) ω - P n ω = j} =
      {ω | (∀ k ∈ Finset.Icc 1 n, P k ω = a k) ∧ P (n + 1) ω - P n ω = j} := by
    ext ω; simp [A]
  have hA_ne_top : μ A ≠ ∞ := measure_ne_top μ A
  rw [measureReal_def, ProbabilityTheory.cond_apply hA_meas, hA_inter, ENNReal.toReal_mul,
    ENNReal.toReal_inv, hP.cond_step n hn a j, ENNReal.toReal_mul,
    ← mul_assoc, inv_mul_cancel₀ (ENNReal.toReal_ne_zero.mpr ⟨hpos, hA_ne_top⟩), one_mul,
    measureReal_def]

/-- Characterization of `prefixVec P n ω = v` via pointwise agreement on `[1, n]`. -/
theorem prefixVec_eq_iff {Ω : Type*} (P : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) (v : Fin n → ℕ) :
    prefixVec P n ω = v ↔ ∀ k ∈ Finset.Icc 1 n, P k ω = extendPrefix v k := by
  constructor
  · intro hv k hk
    have hk' := Finset.mem_Icc.mp hk
    have hk_lt : k - 1 < n := by omega
    have hidx : (k - 1) + 1 = k := by omega
    rw [extendPrefix_apply v hk'.1 hk'.2]
    simpa [prefixVec_apply, hidx] using congrFun hv ⟨k - 1, hk_lt⟩
  · intro h
    ext i
    have hi : i.1 + 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have h1 := h (i.1 + 1) hi
    rw [extendPrefix_apply v (by omega) (by omega)] at h1
    simpa [prefixVec_apply] using h1

/-- Compatibility of `lamPrefix` with `extendPrefix (prefixVec P n ω)`. -/
theorem lamPrefix_extendPrefix {Ω : Type*} (P : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    lamPrefix n (extendPrefix (prefixVec P n ω)) = lam P n ω := by
  rw [lam_def]
  refine lamPrefix_congr fun k hk ↦ ?_
  have hk' := Finset.mem_Icc.mp hk
  have hidx : (k - 1) + 1 = k := by omega
  rw [extendPrefix_apply _ hk'.1 hk'.2, prefixVec_apply, hidx]

/-- Measurability of the finite prefix vector `prefixVec P n`. -/
theorem IsRenewalCoveringProcess.measurable_prefixVec {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Ω → ℕ} {μ : Measure Ω} (hP : IsRenewalCoveringProcess P μ) (n : ℕ) :
    Measurable (prefixVec P n) := by
  rw [measurable_pi_iff]
  intro i
  simp_rw [prefixVec_apply]
  exact hP.measurable (i.1 + 1) (by omega)

/-- Measurability of the random parameter `lamReal P n`. -/
theorem IsRenewalCoveringProcess.measurable_lamReal {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Ω → ℕ} {μ : Measure Ω} (hP : IsRenewalCoveringProcess P μ) (n : ℕ) :
    Measurable (lamReal P n) := by
  have heq : lamReal P n =
      fun ω ↦ ∏ k ∈ Finset.Icc 1 n, (oneSubInvUnit (P k ω) : ℝ) := by
    ext ω; rw [lamReal_def, lam_def, lamPrefix_coe]
  rw [heq]
  exact Finset.measurable_prod _ fun k hk ↦
    (Measurable.of_discrete (f := fun a : ℕ ↦ (oneSubInvUnit a : ℝ))).comp
      (hP.measurable k (Finset.mem_Icc.mp hk).1)

/-- Conditional step law indexed by finite prefix vectors `v : Fin n → ℕ`. -/
theorem IsRenewalCoveringProcess.cond_step_fin {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Ω → ℕ} {μ : Measure Ω} (hP : IsRenewalCoveringProcess P μ)
    {n : ℕ} (hn : 1 ≤ n) (v : Fin n → ℕ) (j : ℕ) :
    μ {ω | prefixVec P n ω = v ∧ P (n + 1) ω - P n ω = j} =
      μ {ω | prefixVec P n ω = v} * shiftedGeometricMeasure (lamPrefix n (extendPrefix v)) {j} := by
  have hset1 : {ω | prefixVec P n ω = v ∧ P (n + 1) ω - P n ω = j} =
      {ω | (∀ k ∈ Finset.Icc 1 n, P k ω = extendPrefix v k) ∧ P (n + 1) ω - P n ω = j} := by
    ext ω; simp [prefixVec_eq_iff]
  have hset2 : {ω | prefixVec P n ω = v} =
      {ω | ∀ k ∈ Finset.Icc 1 n, P k ω = extendPrefix v k} := by
    ext ω; simp [prefixVec_eq_iff]
  rw [hset1, hset2]
  exact hP.cond_step n hn (extendPrefix v) j

/-- Almost-sure strict increase at step `n` for `n ≥ 1`. -/
theorem IsRenewalCoveringProcess.strictMono_step_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Ω → ℕ} {μ : Measure Ω} (hP : IsRenewalCoveringProcess P μ)
    {n : ℕ} (hn : 1 ≤ n) :
    ∀ᵐ ω ∂μ, P n ω < P (n + 1) ω := by
  have hnull : μ {ω | P (n + 1) ω - P n ω = 0} = 0 := by
    have hpart : {ω | P (n + 1) ω - P n ω = 0} =
        ⋃ v : Fin n → ℕ, {ω | prefixVec P n ω = v ∧ P (n + 1) ω - P n ω = 0} := by
      ext ω; simp
    rw [hpart, measure_iUnion_null_iff]
    intro v
    rw [hP.cond_step_fin hn v 0, shiftedGeometricMeasure_singleton_zero, mul_zero]
  rw [ae_iff]
  have heq : {ω | ¬ P n ω < P (n + 1) ω} = {ω | P (n + 1) ω - P n ω = 0} := by
    ext ω; simp [Nat.sub_eq_zero_iff_le]
  rw [heq]
  exact hnull

/-- Almost-sure strict increase across all steps `n ≥ 1`. -/
theorem IsRenewalCoveringProcess.strictMono_all_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Ω → ℕ} {μ : Measure Ω} (hP : IsRenewalCoveringProcess P μ) :
    ∀ᵐ ω ∂μ, ∀ n ≥ 1, P n ω < P (n + 1) ω := by
  rw [ae_all_iff]
  intro n
  by_cases hn : 1 ≤ n
  · exact (hP.strictMono_step_ae hn).mono fun _ h _ ↦ h
  · exact Eventually.of_forall fun _ h ↦ absurd h hn

/-- Almost-sure strict monotonicity on `{n : ℕ | 1 ≤ n}`. -/
theorem IsRenewalCoveringProcess.strictMonoOn_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Ω → ℕ} {μ : Measure Ω} (hP : IsRenewalCoveringProcess P μ) :
    ∀ᵐ ω ∂μ, ∀ ⦃i j : ℕ⦄, 1 ≤ i → i < j → P i ω < P j ω := by
  filter_upwards [hP.strictMono_all_ae] with ω hω i j hi hij
  induction j, hij using Nat.le_induction with
  | base => exact hω i hi
  | succ k hk ih => exact ih.trans (hω k (hi.trans (Nat.le_of_succ_le hk)))

/-- Almost-sure linear lower bound `n + 1 ≤ P n ω` for all `n ≥ 1`. -/
theorem IsRenewalCoveringProcess.ge_succ_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Ω → ℕ} {μ : Measure Ω} (hP : IsRenewalCoveringProcess P μ) :
    ∀ᵐ ω ∂μ, ∀ n ≥ 1, n + 1 ≤ P n ω := by
  filter_upwards [hP.first_ae, hP.strictMono_all_ae] with ω h1 hstep n hn
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  induction m with
  | zero => simp [h1]
  | succ m ih =>
    have hlt := hstep (m + 1) (by omega)
    have hle := ih (by omega)
    omega

/-- Almost-sure lower bound `2 ≤ P n ω` for all `n ≥ 1`. -/
theorem IsRenewalCoveringProcess.two_le_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Ω → ℕ} {μ : Measure Ω} (hP : IsRenewalCoveringProcess P μ) :
    ∀ᵐ ω ∂μ, ∀ n ≥ 1, 2 ≤ P n ω := by
  filter_upwards [hP.ge_succ_ae] with ω hω n hn
  have := hω n hn
  omega

/-- Almost-sure positivity of `lamReal P n ω` for all `n : ℕ`. -/
theorem IsRenewalCoveringProcess.lamReal_pos_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Ω → ℕ} {μ : Measure Ω} (hP : IsRenewalCoveringProcess P μ) :
    ∀ᵐ ω ∂μ, ∀ n : ℕ, 0 < lamReal P n ω := by
  filter_upwards [hP.two_le_ae] with ω hω n
  rw [lamReal_def, lam_def]
  exact lamPrefix_pos fun k hk ↦ hω k (Finset.mem_Icc.mp hk).1

/-- Almost-sure non-vanishing of `lam P n ω` in `unitInterval` for all `n : ℕ`. -/
theorem IsRenewalCoveringProcess.lam_ne_zero_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Ω → ℕ} {μ : Measure Ω} (hP : IsRenewalCoveringProcess P μ) :
    ∀ᵐ ω ∂μ, ∀ n : ℕ, lam P n ω ≠ 0 := by
  filter_upwards [hP.lamReal_pos_ae] with ω hω n h0
  have hpos := hω n
  rw [lamReal_def, h0, Set.Icc.coe_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Almost-sure upper bound `lamReal P n ω ≤ 1 / 2` for all `n ≥ 1`. -/
theorem IsRenewalCoveringProcess.lamReal_le_half_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Ω → ℕ} {μ : Measure Ω} (hP : IsRenewalCoveringProcess P μ) :
    ∀ᵐ ω ∂μ, ∀ n ≥ 1, lamReal P n ω ≤ 1 / 2 := by
  filter_upwards [hP.first_ae] with ω h1 n hn
  have h1_le : lamReal P 1 ω = 1 / 2 := by
    rw [lamReal_def, lam_def, lamPrefix_coe_of_pos (by
      intro k hk
      have hk1 : k = 1 := by
        have := Finset.mem_Icc.mp hk
        omega
      subst hk1
      rw [h1]
      omega)]
    simp [h1]
    norm_num
  exact (lamReal_antitone P ω hn).trans_eq h1_le

/-- Almost-sure exponential lower bound `2 ^ (-n) ≤ lamReal P n ω` for all `n : ℕ`. -/
theorem IsRenewalCoveringProcess.two_pow_neg_le_lamReal_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Ω → ℕ} {μ : Measure Ω} (hP : IsRenewalCoveringProcess P μ) :
    ∀ᵐ ω ∂μ, ∀ n : ℕ, (2 : ℝ) ^ (-(n : ℤ)) ≤ lamReal P n ω := by
  filter_upwards [hP.two_le_ae] with ω hω n
  rw [lamReal_def, lam_def]
  exact two_pow_neg_le_lamPrefix fun k hk ↦ hω k (Finset.mem_Icc.mp hk).1

/-- Almost-sure telescoping identity `P (n + 1) ω = 2 + ∑ k ∈ Icc 1 n, (P (k + 1) ω - P k ω)`. -/
theorem IsRenewalCoveringProcess.eq_two_add_sum_gaps_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Ω → ℕ} {μ : Measure Ω} (hP : IsRenewalCoveringProcess P μ) :
    ∀ᵐ ω ∂μ, ∀ n : ℕ, P (n + 1) ω = 2 + ∑ k ∈ Finset.Icc 1 n, (P (k + 1) ω - P k ω) := by
  filter_upwards [hP.first_ae, hP.strictMono_all_ae] with ω h1 hstep n
  induction n with
  | zero => simp [h1]
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
    have hlt := hstep (n + 1) (by omega)
    omega

end ProcessProperties

/-! ### 3. Canonical Process Existence and Increasing Sequence Realization -/

section CanonicalExistence

private noncomputable def trajPrefixFactor (n : ℕ) (x : Π _ : Finset.Iic n, ℕ) : unitInterval :=
  ∏ k ∈ Finset.Icc 1 n,
    if hk : k ≤ n then oneSubInvUnit (x ⟨k, Finset.mem_Iic.mpr hk⟩) else 1

private theorem trajPrefixFactor_eq_lamPrefix (n : ℕ) (x : Π _ : Finset.Iic n, ℕ) (a : ℕ → ℕ)
    (hx : ∀ k ∈ Finset.Icc 1 n, ∀ hk : k ∈ Finset.Iic n, x ⟨k, hk⟩ = a k) :
    trajPrefixFactor n x = lamPrefix n a := by
  rw [trajPrefixFactor, lamPrefix_def]
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ n := (Finset.mem_Icc.mp hk).2
  rw [dite_eq_left hk_le, hx k hk (Finset.mem_Iic.mpr hk_le)]

private noncomputable def renewalStepFun (n : ℕ) (x : Π _ : Finset.Iic n, ℕ) : Measure ℕ :=
  if n = 0 then Measure.dirac 2
  else (shiftedGeometricMeasure (trajPrefixFactor n x)).map
    (fun g ↦ x ⟨n, Finset.mem_Iic.mpr le_rfl⟩ + g)

private theorem measurable_renewalStepFun (n : ℕ) : Measurable (renewalStepFun n) :=
  measurable_of_countable _

private noncomputable def renewalKernel (n : ℕ) : Kernel (Π _ : Finset.Iic n, ℕ) ℕ where
  toFun := renewalStepFun n
  measurable' := measurable_renewalStepFun n

private instance instIsMarkovKernelRenewalKernel (n : ℕ) : IsMarkovKernel (renewalKernel n) where
  isProbabilityMeasure x := by
    dsimp [renewalKernel, renewalStepFun]
    split_ifs
    · infer_instance
    · exact (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).2
        inferInstance

/-- Canonical probability measure on `ℕ → ℕ` realizing the renewal covering of the natural
numbers via `ProbabilityTheory.Kernel.trajMeasure`, with initial coordinate `ω 0 = 1` and generator
sequence `(ω 1, ω 2, …)`. -/
noncomputable def renewalCoveringMeasure : Measure (ℕ → ℕ) :=
  Kernel.trajMeasure (Measure.dirac (1 : ℕ)) renewalKernel

/-- `renewalCoveringMeasure` is a probability measure on `ℕ → ℕ`. -/
instance isProbabilityMeasure_renewalCoveringMeasure :
    IsProbabilityMeasure renewalCoveringMeasure := by
  rw [renewalCoveringMeasure]
  infer_instance

/-- The canonical coordinate process `fun n ω ↦ ω n` under `renewalCoveringMeasure` satisfies
`IsRenewalCoveringProcess`. -/
theorem isRenewalCoveringProcess_renewalCoveringMeasure :
    IsRenewalCoveringProcess (fun (n : ℕ) (ω : ℕ → ℕ) ↦ ω n) renewalCoveringMeasure := by
  refine ⟨inferInstance, fun n _ ↦ measurable_pi_apply n, ?_, ?_⟩
  · have hjoint := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
      (X := fun _ ↦ ℕ) (μ₀ := Measure.dirac (1 : ℕ)) (κ := renewalKernel) (a := 0)
    have hE_meas : MeasurableSet {z : (Π _ : Finset.Iic 0, ℕ) × ℕ | z.2 ≠ 2} :=
      MeasurableSet.of_discrete
    have hnull : renewalCoveringMeasure {ω : ℕ → ℕ | ω 1 ≠ 2} = 0 := by
      have hmap : renewalCoveringMeasure {ω : ℕ → ℕ | ω 1 ≠ 2} =
          (renewalCoveringMeasure.map fun x ↦ (Preorder.frestrictLe 0 x, x 1))
            {z : (Π _ : Finset.Iic 0, ℕ) × ℕ | z.2 ≠ 2} := by
        rw [Measure.map_apply (by fun_prop) hE_meas]; rfl
      rw [hmap, renewalCoveringMeasure, ← hjoint, Measure.compProd_apply hE_meas,
        lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hE_meas)]
      refine Eventually.of_forall fun y ↦ ?_
      have hy : renewalKernel 0 y = Measure.dirac 2 := by simp [renewalKernel, renewalStepFun]
      dsimp only; rw [hy]; simp
    rwa [ae_iff]
  · intro n hn a j
    have hjoint := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
      (X := fun _ ↦ ℕ) (μ₀ := Measure.dirac (1 : ℕ)) (κ := renewalKernel) (a := n)
    let A : Set (Π _ : Finset.Iic n, ℕ) :=
      {y | ∀ k ∈ Finset.Icc 1 n, ∀ hk : k ∈ Finset.Iic n, y ⟨k, hk⟩ = a k}
    let E : Set ((Π _ : Finset.Iic n, ℕ) × ℕ) :=
      {z | z.1 ∈ A ∧ z.2 - z.1 ⟨n, Finset.mem_Iic.mpr le_rfl⟩ = j}
    have hA_meas : MeasurableSet A := MeasurableSet.of_discrete
    have hE_meas : MeasurableSet E := MeasurableSet.of_discrete
    have hmap_lhs :
        renewalCoveringMeasure {ω | (∀ k ∈ Finset.Icc 1 n, ω k = a k) ∧ ω (n + 1) - ω n = j} =
          (renewalCoveringMeasure.map (fun ω ↦ (Preorder.frestrictLe n ω, ω (n + 1)))) E := by
      rw [Measure.map_apply (by fun_prop) hE_meas]; congr 1; ext ω
      simp [E, A, Preorder.frestrictLe_apply]
    have hmap_pref :
        renewalCoveringMeasure {ω | ∀ k ∈ Finset.Icc 1 n, ω k = a k} =
          (renewalCoveringMeasure.map (Preorder.frestrictLe n)) A := by
      rw [Measure.map_apply (by fun_prop) hA_meas]; congr 1; ext ω
      simp [A, Preorder.frestrictLe_apply]
    rw [hmap_lhs, hmap_pref, renewalCoveringMeasure, ← hjoint, Measure.compProd_apply hE_meas]
    have hslice : ∀ y : Π _ : Finset.Iic n, ℕ,
        renewalKernel n y (Prod.mk y ⁻¹' E) =
          A.indicator (fun _ ↦ shiftedGeometricMeasure (lamPrefix n a) {j}) y := by
      intro y
      by_cases hy : y ∈ A
      · rw [indicator_of_mem hy]
        have hne : n ≠ 0 := by omega
        have hker : renewalKernel n y = (shiftedGeometricMeasure (trajPrefixFactor n y)).map
            (fun g ↦ y ⟨n, Finset.mem_Iic.mpr le_rfl⟩ + g) := by
          simp [renewalKernel, renewalStepFun, hne]
        have hfac : trajPrefixFactor n y = lamPrefix n a := trajPrefixFactor_eq_lamPrefix n y a hy
        have hset_slice : Prod.mk y ⁻¹' E =
            {z : ℕ | z - y ⟨n, Finset.mem_Iic.mpr le_rfl⟩ = j} := by ext z; simp [E, hy]
        rw [hker, hfac, hset_slice,
          Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
        congr 1; ext g; simp
      · rw [indicator_of_notMem hy]
        have hset_empty : Prod.mk y ⁻¹' E = ∅ := by ext z; simp [E, hy]
        rw [hset_empty, measure_empty]
    simp_rw [hslice]
    rw [lintegral_indicator hA_meas, setLIntegral_const, mul_comm]

private theorem renewalCoveringMeasure_zero_ae :
    ∀ᵐ ω ∂renewalCoveringMeasure, ω 0 = 1 := by
  let f : (ℕ → ℕ) → (Π _ : Finset.Iic 0, ℕ) := Preorder.frestrictLe 0
  have hf : Measurable f := Preorder.measurable_frestrictLe 0
  let S : Set (Π _ : Finset.Iic 0, ℕ) := {y | y ⟨0, Finset.mem_Iic.mpr le_rfl⟩ ≠ 1}
  have hS : MeasurableSet S := MeasurableSet.of_discrete
  have hpre : {ω : ℕ → ℕ | ω 0 ≠ 1} = f ⁻¹' S := by
    ext ω; simp [S, f, Preorder.frestrictLe_apply]
  have hnull : renewalCoveringMeasure {ω : ℕ → ℕ | ω 0 ≠ 1} = 0 := by
    rw [hpre, renewalCoveringMeasure, Kernel.trajMeasure,
      Measure.bind_apply (hf hS) (Kernel.aemeasurable _)]
    have hslice : ∀ x, Kernel.traj renewalKernel 0 x (f ⁻¹' S) = S.indicator 1 x := fun x ↦ by
      rw [← Measure.map_apply hf hS, ← Kernel.map_apply _ hf x,
        Kernel.traj_map_frestrictLe 0 0, Kernel.partialTraj_self 0, Kernel.id_apply,
        Measure.dirac_apply' x hS]
    simp_rw [hslice, lintegral_indicator_one hS]
    let e := MeasurableEquiv.piUnique (fun _ : Finset.Iic (0 : ℕ) ↦ ℕ)
    have hnot : (1 : ℕ) ∉ e.symm ⁻¹' S := by
      intro h
      rw [mem_preimage, MeasurableEquiv.piUnique_symm_apply] at h
      exact h rfl
    rw [Measure.map_apply e.symm.measurable hS, Measure.dirac_apply (1 : ℕ) (e.symm ⁻¹' S),
      indicator_of_notMem hnot]
  rwa [ae_iff]

/-- Almost every sample path under `renewalCoveringMeasure` is strictly increasing on all of `ℕ`. -/
theorem strictMono_renewalCoveringMeasure_ae :
    ∀ᵐ ω ∂renewalCoveringMeasure, StrictMono ω := by
  filter_upwards [renewalCoveringMeasure_zero_ae,
    isRenewalCoveringProcess_renewalCoveringMeasure.first_ae,
    isRenewalCoveringProcess_renewalCoveringMeasure.strictMono_all_ae] with ω h0 h1 hstep
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  cases n with
  | zero =>
    change ω 0 < ω 1
    omega
  | succ m => exact hstep (m + 1) (by omega)

private noncomputable def toIncreasingNatSeqFun (ω : ℕ → ℕ) : ℕ → ℕ :=
  @ite _ (StrictMono ω) (Classical.propDecidable _) ω (fun n ↦ n + 1)

private lemma strictMono_toIncreasingNatSeqFun (ω : ℕ → ℕ) :
    StrictMono (toIncreasingNatSeqFun ω) := by
  by_cases h : StrictMono ω
  · simp [toIncreasingNatSeqFun, h]
  · have heq : toIncreasingNatSeqFun ω = fun n ↦ n + 1 := by
      simp [toIncreasingNatSeqFun, h]
    rw [heq]
    exact fun _ _ hab ↦ Nat.add_lt_add_right hab 1

private noncomputable def toIncreasingNatSeq (ω : ℕ → ℕ) : IncreasingNatSeq :=
  ⟨toIncreasingNatSeqFun ω, strictMono_toIncreasingNatSeqFun ω⟩

private lemma measurableSet_strictMono : MeasurableSet {ω : ℕ → ℕ | StrictMono ω} := by
  have heq : {ω : ℕ → ℕ | StrictMono ω} = ⋂ n : ℕ, {ω : ℕ → ℕ | ω n < ω (n + 1)} := by
    ext ω
    simp only [mem_iInter, mem_ofPred_eq]
    exact ⟨fun h n ↦ h (Nat.lt_succ_self n), fun h ↦ strictMono_nat_of_lt_succ h⟩
  rw [heq]
  refine MeasurableSet.iInter fun n ↦ ?_
  have hsub : {ω : ℕ → ℕ | ω n < ω (n + 1)} =
      (fun ω : ℕ → ℕ ↦ (ω n, ω (n + 1))) ⁻¹' {p : ℕ × ℕ | p.1 < p.2} := rfl
  rw [hsub]
  exact ((measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1))) MeasurableSet.of_discrete

private lemma measurable_toIncreasingNatSeq : Measurable toIncreasingNatSeq := by
  classical
  exact (Measurable.ite measurableSet_strictMono measurable_id measurable_const).subtype_mk

/-- Canonical probability measure on the strictly increasing sequence space `IncreasingNatSeq`
realizing the renewal covering of the natural numbers (`main.tex`, line 107). -/
noncomputable def canonicalRenewalCoveringMeasure : Measure IncreasingNatSeq :=
  renewalCoveringMeasure.map toIncreasingNatSeq

/-- `canonicalRenewalCoveringMeasure` is a probability measure on `IncreasingNatSeq`. -/
instance isProbabilityMeasure_canonicalRenewalCoveringMeasure :
    IsProbabilityMeasure canonicalRenewalCoveringMeasure :=
  (Measure.isProbabilityMeasure_map_iff measurable_toIncreasingNatSeq.aemeasurable).2
    inferInstance

/-- The canonical coordinate process `fun n q ↦ q.1 n` on `IncreasingNatSeq` under
`canonicalRenewalCoveringMeasure` satisfies `IsRenewalCoveringProcess`. -/
theorem isRenewalCoveringProcess_canonicalRenewalCoveringMeasure :
    IsRenewalCoveringProcess (fun (n : ℕ) (q : IncreasingNatSeq) ↦ q.1 n)
      canonicalRenewalCoveringMeasure := by
  refine ⟨inferInstance, fun n _ ↦ (measurable_pi_apply n).comp measurable_subtype_coe, ?_, ?_⟩
  · have hset : MeasurableSet {q : IncreasingNatSeq | q.1 1 = 2} :=
      ((measurable_pi_apply 1).comp measurable_subtype_coe) (measurableSet_singleton 2)
    rw [canonicalRenewalCoveringMeasure,
      ae_map_iff measurable_toIncreasingNatSeq.aemeasurable hset]
    filter_upwards [strictMono_renewalCoveringMeasure_ae,
      isRenewalCoveringProcess_renewalCoveringMeasure.first_ae] with ω hsm h1
    simp [toIncreasingNatSeq, toIncreasingNatSeqFun, hsm, h1]
  · intro n hn a j
    let S₁ : Set IncreasingNatSeq :=
      {q | (∀ k ∈ Finset.Icc 1 n, q.1 k = a k) ∧ q.1 (n + 1) - q.1 n = j}
    let S₂ : Set IncreasingNatSeq := {q | ∀ k ∈ Finset.Icc 1 n, q.1 k = a k}
    have hS₂_meas : MeasurableSet S₂ := by
      have heq : S₂ = ⋂ k ∈ Finset.Icc 1 n, (fun q : IncreasingNatSeq ↦ q.1 k) ⁻¹' {a k} := by
        ext q; simp [S₂]
      rw [heq]
      exact Finset.measurableSet_biInter _ fun k _ ↦
        ((measurable_pi_apply k).comp measurable_subtype_coe) (measurableSet_singleton (a k))
    have hgap_meas : MeasurableSet {q : IncreasingNatSeq | q.1 (n + 1) - q.1 n = j} := by
      have heq : {q : IncreasingNatSeq | q.1 (n + 1) - q.1 n = j} =
          (fun q : IncreasingNatSeq ↦ (q.1 (n + 1), q.1 n)) ⁻¹'
            {p : ℕ × ℕ | p.1 - p.2 = j} := rfl
      rw [heq]
      exact (((measurable_pi_apply (n + 1)).comp measurable_subtype_coe).prodMk
        ((measurable_pi_apply n).comp measurable_subtype_coe)) MeasurableSet.of_discrete
    have hS₁_eq : S₁ = S₂ ∩ {q : IncreasingNatSeq | q.1 (n + 1) - q.1 n = j} := rfl
    have hS₁_meas : MeasurableSet S₁ := hS₁_eq ▸ hS₂_meas.inter hgap_meas
    have hAE₁ : (toIncreasingNatSeq ⁻¹' S₁ : Set (ℕ → ℕ)) =ᵐ[renewalCoveringMeasure]
        {ω | (∀ k ∈ Finset.Icc 1 n, ω k = a k) ∧ ω (n + 1) - ω n = j} := by
      filter_upwards [strictMono_renewalCoveringMeasure_ae] with ω hsm
      simp [S₁, toIncreasingNatSeq, toIncreasingNatSeqFun, hsm]
    have hAE₂ : (toIncreasingNatSeq ⁻¹' S₂ : Set (ℕ → ℕ)) =ᵐ[renewalCoveringMeasure]
        {ω | ∀ k ∈ Finset.Icc 1 n, ω k = a k} := by
      filter_upwards [strictMono_renewalCoveringMeasure_ae] with ω hsm
      simp [S₂, toIncreasingNatSeq, toIncreasingNatSeqFun, hsm]
    change canonicalRenewalCoveringMeasure S₁ =
      canonicalRenewalCoveringMeasure S₂ * shiftedGeometricMeasure (lamPrefix n a) {j}
    rw [canonicalRenewalCoveringMeasure, Measure.map_apply measurable_toIncreasingNatSeq hS₁_meas,
      Measure.map_apply measurable_toIncreasingNatSeq hS₂_meas,
      measure_congr hAE₁, measure_congr hAE₂]
    exact isRenewalCoveringProcess_renewalCoveringMeasure.cond_step n hn a j

end CanonicalExistence

end Papers.arxiv_2405_05793
