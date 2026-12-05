module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Brakensiek, Venkatesan Guruswami,
   "Redundancy Is All You Need (for CSP Sparsification)", arXiv:2411.03451 (v1),
   https://arxiv.org/abs/2411.03451. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2411_03451/README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2411_03451.Decomposition
public import Papers.arxiv_2411_03451.SimpleSparsifier

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimal Code and CSP Sparsifiers via Non-Redundancy (§4.6 & §1)

Formalization of §4.6 (`thm:main-code-precise`) and the main code and CSP sparsification theorems
(`thm:main-code` and `thm:main`) of `arXiv:2411.03451v1` (*Redundancy Is All You Need (for CSP
Sparsification)* by Joshua Brakensiek and Venkatesan Guruswami), proved under standard Lean axioms.

## Source note (`arXiv:2411.03451v1`, §4.6 lines 1022–1099)

In the proof of `thm:main-code-precise` (`redundancy-arxiv-v1.tex`, line 1094), substituting
`λ = 400 log_2^5(4m) / ε^2` into `2 λ NRD(C) log_2^2(4m)` yields `800 NRD(C) log_2^7(4m) / ε^2`
rather than `800 NRD(C) log_2^5(4m) / ε^2` (as established by
`thmMainCodePrecise_line1094_counterexample`). Adjusting the oversampling parameter from
`λ = 100 log_2^3(4m) / ε_0^2` to `λ = 50 log_2^2(4m) / ε_0^2 = 200 log_2^4(4m) / ε^2` gives
`|I| ≤ 400 NRD(C) log_2^6(4m) / ε^2` per recursion level and closes the strong induction cleanly at
`sprCode_le_precise` (`400 NRD(C) log_2^7(4m) / ε^2`). Both `sprCode_isBigO` and `sprCSP_bounds`
preserve all constants and the sharp `log_2^7` polylogarithmic dependence explicitly.

## Main declarations

- `thmMainCodePrecise_line1094_counterexample`: strict violation of the line-1094 exponent step
  for all `m ≥ 1`, `NRD > 0`, and `ε > 0`.
- `sprCode_le_precise` (`thm:main-code-precise`, repaired):
  `SPR(C, ε) ≤ 400 * NRD(C) * log_2^7(4m) / ε^2`.
- `sprCode_isBigO` (`thm:main-code`): uniform explicit bound
  `SPR(C, ε) ≤ 400 * NRD(C) * log_2^7(4m) / ε^2`.
- `sprCSP_bounds` (`thm:main`):
  `NRD(Rᶜ, n) ≤ SPR(R, n, ε) ≤ 400 * NRD(Rᶜ, n) * (r log_2(4n))^7 / ε^2`.
-/

@[expose] public section

namespace Papers.arxiv_2411_03451

open Finset MeasureTheory ProbabilityTheory Real Filter Asymptotics
open scoped BigOperators ENNReal ProbabilityTheory

private lemma two_le_logb_four_mul {x : ℝ} (hx : 1 ≤ x) :
    (2 : ℝ) ≤ Real.logb 2 (4 * x) := by
  have h4 : (2 : ℝ) = Real.logb 2 4 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]; simp
  conv_lhs => rw [h4]
  exact Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) (by linarith)

private lemma eleven_le_logb_four_mul {m : ℕ} (hm : 801 ≤ m) :
    (11 : ℝ) ≤ Real.logb 2 (4 * (m : ℝ)) := by
  have hm_r : (801 : ℝ) ≤ m := by exact_mod_cast hm
  have h11 : (11 : ℝ) = Real.logb 2 2048 := by
    rw [show (2048 : ℝ) = (2 : ℝ) ^ (11 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]; simp
  conv_lhs => rw [h11]
  exact Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) (by linarith)

private lemma logb_four_mul_eq_add_one {m : ℕ} (hm : 1 ≤ m) :
    Real.logb 2 (4 * (m : ℝ)) = Real.logb 2 (2 * (m : ℝ)) + 1 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [show 4 * (m : ℝ) = 2 * (2 * (m : ℝ)) by ring, Real.logb_mul (by norm_num) (by positivity),
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), add_comm]

section Line1094Counterexample

/-- Counterexample to the proof-step inequality on line 1094 of `redundancy-arxiv-v1.tex`
(`arXiv:2411.03451v1`, §4.6): with `λ = 400 log_2^5(4m) / ε^2`, the intermediate bound
`2 λ NRD log_2^2(4m) = 800 NRD log_2^7(4m) / ε^2` strictly exceeds `800 NRD log_2^5(4m) / ε^2`
for every `m ≥ 1`, `NRD > 0`, and `ε > 0`. -/
theorem thmMainCodePrecise_line1094_counterexample {m : ℕ} (hm : 1 ≤ m) {nrd ε : ℝ}
    (hnrd : 0 < nrd) (hε : 0 < ε) :
    let log4m := Real.logb 2 (4 * (m : ℝ))
    let log2m := Real.logb 2 (2 * (m : ℝ))
    let lam := 400 * log4m ^ 5 / ε ^ 2
    nrd * (800 * log2m ^ 6 / (ε ^ 2 * (1 - 1 / log4m) ^ 2) + 800 * log4m ^ 5 / ε ^ 2) <
      800 * nrd * log2m ^ 6 / (ε * (1 - 1 / log4m)) ^ 2 + 2 * lam * nrd * log4m ^ 2 := by
  intro log4m log2m lam
  have hm_real : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hlog4m_ge2 : (2 : ℝ) ≤ log4m := two_le_logb_four_mul hm_real
  have h1 : nrd * (800 * log2m ^ 6 / (ε ^ 2 * (1 - 1 / log4m) ^ 2)) =
      800 * nrd * log2m ^ 6 / (ε * (1 - 1 / log4m)) ^ 2 := by ring
  have hlt : 1 < log4m ^ 2 := by nlinarith
  have hpos : 0 < nrd * (800 * log4m ^ 5 / ε ^ 2) := by positivity
  have h2 : nrd * (800 * log4m ^ 5 / ε ^ 2) < 2 * lam * nrd * log4m ^ 2 := by
    have heq : 2 * lam * nrd * log4m ^ 2 = (nrd * (800 * log4m ^ 5 / ε ^ 2)) * log4m ^ 2 := by
      dsimp only [lam]; ring
    rw [heq]; exact lt_mul_of_one_lt_right hpos hlt
  linarith [mul_add nrd (800 * log2m ^ 6 / (ε ^ 2 * (1 - 1 / log4m) ^ 2))
    (800 * log4m ^ 5 / ε ^ 2)]

end Line1094Counterexample

section MainCodeSparsifier

private lemma log_two_lt_three_fourths' : Real.log 2 < 3 / 4 := by
  have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have h16 : (2 : ℝ) ^ 4 < Real.exp 3 := by
    have hpow : (2.7182818283 : ℝ) ^ 3 < Real.exp 3 := by
      have hp := pow_lt_pow_left₀ he (by norm_num) (by norm_num : 3 ≠ 0)
      rwa [← Real.exp_nat_mul, show ((3 : ℕ) : ℝ) * 1 = 3 by norm_num] at hp
    exact lt_trans (by norm_num) hpow
  have hlog := Real.log_lt_log (by positivity) h16
  rw [Real.log_pow, Real.log_exp] at hlog
  push_cast at hlog
  linarith

private lemma hammingWeight_punctureWord_sub_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I S' : Finset ι) (ω : ↥(Iᶜ) → Bool)
    (hS' : S' = (sampledSubset ω).image Subtype.val) (c : ι → Bool) :
    hammingWeight (punctureWord (sampledSubset ω) (punctureWord Iᶜ c)) =
      hammingWeight (punctureWord S' c) := by
  subst hS'
  rw [hammingWeight_def, hammingWeight_def]
  refine card_bij (fun x _ ↦ ⟨x.1.1, mem_image_of_mem Subtype.val x.2⟩)
    (fun x hx ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h)))
    fun y hy ↦ ?_
  obtain ⟨x, hxS, hx_eq⟩ := mem_image.mp y.2
  refine ⟨⟨x, hxS⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, Subtype.ext hx_eq⟩
  have hy2 := (mem_filter.mp hy).2
  rw [punctureWord_apply] at hy2
  rw [punctureWord_apply, punctureWord_apply, hx_eq]
  exact hy2

private lemma hammingWeight_eq_puncture_compl_add_puncture {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I : Finset ι) (c : ι → Bool) :
    hammingWeight c = hammingWeight (punctureWord Iᶜ c) + hammingWeight (punctureWord I c) := by
  rw [hammingWeight_def, hammingWeight_def, hammingWeight_def]
  have hdisj : Disjoint (Iᶜ.filter fun i ↦ c i = true) (I.filter fun i ↦ c i = true) :=
    Disjoint.mono (filter_subset _ _) (filter_subset _ _) disjoint_compl_left
  have hc_ic : #((Finset.univ : Finset ↥(Iᶜ)).filter fun x ↦ punctureWord Iᶜ c x = true) =
      #(Iᶜ.filter fun i ↦ c i = true) :=
    card_bij (fun x _ ↦ x.1) (fun x hx ↦ mem_filter.mpr ⟨x.2, (mem_filter.mp hx).2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h) fun i hi ↦
        ⟨⟨i, (mem_filter.mp hi).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩, rfl⟩
  have hc_i : #((Finset.univ : Finset ↥I).filter fun x ↦ punctureWord I c x = true) =
      #(I.filter fun i ↦ c i = true) :=
    card_bij (fun x _ ↦ x.1) (fun x hx ↦ mem_filter.mpr ⟨x.2, (mem_filter.mp hx).2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h) fun i hi ↦
        ⟨⟨i, (mem_filter.mp hi).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩, rfl⟩
  rw [hc_ic, hc_i, ← card_union_of_disjoint hdisj]
  congr 1; ext i; simp only [mem_union, mem_filter, mem_univ, mem_compl, true_and]; tauto

private def badCodeSet {ι : Type*} [Fintype ι] [DecidableEq ι] (I : Finset ι) (ε₀ : ℝ)
    (c : ι → Bool) : Set (↥(Iᶜ) → Bool) :=
  {ω | let w := (oneThirdUnit : ℝ)⁻¹ * (hammingWeight (punctureWord (sampledSubset ω)
      (punctureWord Iᶜ c)) : ℝ) + (hammingWeight (punctureWord I c) : ℝ)
    w < (1 - ε₀) * (hammingWeight c : ℝ) ∨ (1 + ε₀) * (hammingWeight c : ℝ) < w}

private lemma prob_layer_prod_lt {m j : ℕ} (hm : 801 ≤ m) (hj : 1 ≤ j)
    {d₀_real ε₀ : ℝ} (hL4_eq_coeff : ε₀ ^ 2 * d₀_real / 9 =
      (100 / 9 : ℝ) * (Real.logb 2 (4 * (m : ℝ))) ^ 3) :
    (m : ℝ) * (2 : ℝ) ^ (6 * (2 : ℝ) ^ j * (Real.logb 2 (4 * (m : ℝ))) ^ 3) *
      (2 * Real.exp (-((999 / 1000 : ℝ) * (2 : ℝ) ^ (j - 1) * (ε₀ ^ 2 * d₀_real / 9)))) <
      1 / (2 * (m : ℝ)) := by
  let L4 : ℝ := Real.logb 2 (4 * (m : ℝ))
  have hm_r : (801 : ℝ) ≤ m := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < m := by linarith
  have hL4_ge11 : 11 ≤ L4 := eleven_le_logb_four_mul hm
  have h2j : (2 : ℝ) ^ j = 2 * (2 : ℝ) ^ (j - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hj]
  have hexp_simpl :
      (2 : ℝ) ^ (6 * (2 : ℝ) ^ j * L4 ^ 3) *
        Real.exp (-((999 / 1000 : ℝ) * (2 : ℝ) ^ (j - 1) * (ε₀ ^ 2 * d₀_real / 9))) =
      Real.exp ((2 : ℝ) ^ (j - 1) * L4 ^ 3 *
        (12 * Real.log 2 - 999 / 1000 * (100 / 9 : ℝ))) := by
    rw [Real.rpow_def_of_pos (by norm_num), ← Real.exp_add]
    congr 1; rw [h2j, hL4_eq_coeff]; ring
  have hrate : 12 * Real.log 2 - 999 / 1000 * (100 / 9 : ℝ) ≤ -2 := by
    linarith [log_two_lt_three_fourths']
  have hlog_ge : 2 * Real.log (2 * (m : ℝ)) < 2 * L4 ^ 3 := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2_le1 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 : Real.log (2 * (m : ℝ)) ≤ Real.log (4 * (m : ℝ)) :=
      Real.log_le_log (by positivity) (by linarith)
    have h2 : Real.log (4 * (m : ℝ)) = Real.log 2 * L4 := by
      dsimp only [L4]; rw [Real.logb]; field_simp [hlog2_pos.ne']
    have hlog_le : Real.log (2 * (m : ℝ)) ≤ L4 := by nlinarith
    have hL4_lt : L4 < L4 ^ 3 := by
      have : 1 < L4 ^ 2 := by nlinarith
      nlinarith
    linarith
  have h2exp : (2 : ℝ) * (m : ℝ) < Real.exp (L4 ^ 3) := by
    have : Real.log (2 * (m : ℝ)) < L4 ^ 3 := by linarith
    calc (2 : ℝ) * (m : ℝ) = Real.exp (Real.log (2 * (m : ℝ))) :=
          (Real.exp_log (by positivity)).symm
      _ < Real.exp (L4 ^ 3) := Real.exp_lt_exp.mpr this
  have h4m2 : (4 : ℝ) * (m : ℝ) ^ 2 < Real.exp (2 * L4 ^ 3) := by
    have hsq := mul_lt_mul' h2exp.le h2exp (by positivity) (by positivity)
    rw [← Real.exp_add, show L4 ^ 3 + L4 ^ 3 = 2 * L4 ^ 3 by ring] at hsq
    linarith
  have hle_exp : Real.exp ((2 : ℝ) ^ (j - 1) * L4 ^ 3 *
        (12 * Real.log 2 - 999 / 1000 * (100 / 9 : ℝ))) ≤ Real.exp (-(2 * L4 ^ 3)) := by
    refine Real.exp_le_exp.mpr ?_
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (j - 1) := one_le_pow₀ (by norm_num)
    have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (j - 1) * L4 ^ 3 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hrate h2
    have h1L : (1 : ℝ) * L4 ^ 3 ≤ (2 : ℝ) ^ (j - 1) * L4 ^ 3 :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    linarith
  have hexp_inv : Real.exp (-(2 * L4 ^ 3)) < 1 / (4 * (m : ℝ) ^ 2) := by
    rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ (by positivity) h4m2
  calc (m : ℝ) * (2 : ℝ) ^ (6 * (2 : ℝ) ^ j * L4 ^ 3) *
        (2 * Real.exp (-((999 / 1000 : ℝ) * (2 : ℝ) ^ (j - 1) * (ε₀ ^ 2 * d₀_real / 9))))
      = 2 * (m : ℝ) * ((2 : ℝ) ^ (6 * (2 : ℝ) ^ j * L4 ^ 3) *
          Real.exp (-((999 / 1000 : ℝ) * (2 : ℝ) ^ (j - 1) * (ε₀ ^ 2 * d₀_real / 9)))) := by ring
    _ = 2 * (m : ℝ) * Real.exp ((2 : ℝ) ^ (j - 1) * L4 ^ 3 *
          (12 * Real.log 2 - 999 / 1000 * (100 / 9 : ℝ))) := by rw [hexp_simpl]
    _ ≤ 2 * (m : ℝ) * Real.exp (-(2 * L4 ^ 3)) :=
        mul_le_mul_of_nonneg_left hle_exp (by positivity)
    _ < 2 * (m : ℝ) * (1 / (4 * (m : ℝ) ^ 2)) :=
        mul_lt_mul_of_pos_left hexp_inv (by positivity)
    _ = 1 / (2 * (m : ℝ)) := by field_simp [hm_pos.ne']; ring

private lemma prob_layer_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m j d₀ : ℕ} (hm : 801 ≤ m) (hj : 1 ≤ j) (I : Finset ι) (C_layer : Finset (ι → Bool))
    {d₀_real ε₀ : ℝ} (hε₀_pos : 0 < ε₀) (hε₀_lt1 : ε₀ < 1)
    (hd0_ge_999 : (999 / 1000 : ℝ) * d₀_real ≤ (d₀ : ℝ))
    (hL4_eq_coeff : ε₀ ^ 2 * d₀_real / 9 = (100 / 9 : ℝ) * (Real.logb 2 (4 * (m : ℝ))) ^ 3)
    (hwt : ∀ c ∈ C_layer, 2 ^ (j - 1) * d₀ < hammingWeight c)
    (hcard : (#(punctureCode Iᶜ C_layer) : ℝ) ≤
      (m : ℝ) * (2 : ℝ) ^ (6 * (2 : ℝ) ^ j * (Real.logb 2 (4 * (m : ℝ))) ^ 3)) :
    (subsetBernoulliMeasure Iᶜ oneThirdUnit).real (⋃ c ∈ C_layer, badCodeSet I ε₀ c) <
      1 / (2 * (m : ℝ)) := by
  let μ := subsetBernoulliMeasure Iᶜ oneThirdUnit
  let Cpunct := punctureCode Iᶜ C_layer
  have hex_rep : ∀ ct ∈ Cpunct, ∃ c ∈ C_layer, punctureWord Iᶜ c = ct ∧
      ∀ c' ∈ C_layer, punctureWord Iᶜ c' = ct → hammingWeight c ≤ hammingWeight c' := by
    intro ct hct
    let F := C_layer.filter fun c ↦ punctureWord Iᶜ c = ct
    have hF_ne : F.Nonempty := by
      obtain ⟨c, hc, rfl⟩ := mem_punctureCode.mp hct
      exact ⟨c, mem_filter.mpr ⟨hc, rfl⟩⟩
    obtain ⟨c, hcF, hmin⟩ := exists_min_image F hammingWeight hF_ne
    exact ⟨c, (mem_filter.mp hcF).1, (mem_filter.mp hcF).2,
      fun c' hc' hEq ↦ hmin c' (mem_filter.mpr ⟨hc', hEq⟩)⟩
  choose rep hrep_mem hrep_punct hrep_min using fun ct : ↥Cpunct ↦ hex_rep ct.1 ct.2
  have hsub_union :
      (⋃ c ∈ C_layer, badCodeSet I ε₀ c) ⊆ ⋃ ct : ↥Cpunct, badCodeSet I ε₀ (rep ct) := by
    intro ω hω
    obtain ⟨c, hc_mem, hc_bad⟩ := Set.mem_iUnion₂.mp hω
    let ct : ↥Cpunct := ⟨punctureWord Iᶜ c, mem_punctureCode.mpr ⟨c, hc_mem, rfl⟩⟩
    refine Set.mem_iUnion.mpr ⟨ct, ?_⟩
    by_contra hnot
    simp only [badCodeSet, Set.mem_ofPred_eq, not_or, not_lt] at hnot hc_bad
    have hpunct_eq : punctureWord Iᶜ c = punctureWord Iᶜ (rep ct) := (hrep_punct ct).symm
    have hS_eq : hammingWeight (punctureWord (sampledSubset ω) (punctureWord Iᶜ c)) =
        hammingWeight (punctureWord (sampledSubset ω) (punctureWord Iᶜ (rep ct))) := by
      rw [hpunct_eq]
    have hsplit_c := hammingWeight_eq_puncture_compl_add_puncture I c
    have hsplit_r := hammingWeight_eq_puncture_compl_add_puncture I (rep ct)
    have hmin_c : (hammingWeight (rep ct) : ℝ) ≤ (hammingWeight c : ℝ) :=
      Nat.cast_le.mpr (hrep_min ct c hc_mem rfl)
    have hIc_eq : hammingWeight (punctureWord Iᶜ c) = hammingWeight (punctureWord Iᶜ (rep ct)) := by
      rw [hpunct_eq]
    have hdiff_I : (hammingWeight (punctureWord I c) : ℝ) =
        (hammingWeight (punctureWord I (rep ct)) : ℝ) +
          ((hammingWeight c : ℝ) - (hammingWeight (rep ct) : ℝ)) := by
      have hc_r : (hammingWeight c : ℝ) = (hammingWeight (punctureWord Iᶜ c) : ℝ) +
          (hammingWeight (punctureWord I c) : ℝ) := by exact_mod_cast hsplit_c
      have hr_r : (hammingWeight (rep ct) : ℝ) = (hammingWeight (punctureWord Iᶜ (rep ct)) : ℝ) +
          (hammingWeight (punctureWord I (rep ct)) : ℝ) := by exact_mod_cast hsplit_r
      have hic_r : (hammingWeight (punctureWord Iᶜ c) : ℝ) =
          (hammingWeight (punctureWord Iᶜ (rep ct)) : ℝ) := by exact_mod_cast hIc_eq
      linarith
    rw [hS_eq, hdiff_I] at hc_bad
    rcases hc_bad with hlt | hlt <;> nlinarith
  have hdisj_I : Disjoint Iᶜ I := disjoint_compl_left
  have huniv_I : Iᶜ ∪ I = Finset.univ := by
    ext x; simp only [mem_union, mem_compl, mem_univ, iff_true]; tauto
  have hprob_rep : ∀ ct : ↥Cpunct, μ.real (badCodeSet I ε₀ (rep ct)) <
      2 * Real.exp (-((999 / 1000 : ℝ) * (2 : ℝ) ^ (j - 1) * (ε₀ ^ 2 * d₀_real / 9))) := by
    intro ct
    have hcher := chernoff_hamming_subsample hdisj_I huniv_I
      (by norm_num : (0 : ℝ) < oneThirdUnit) (rep ct) hε₀_pos hε₀_lt1
    refine hcher.trans_le (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
    have h1 : (2 : ℝ) ^ (j - 1) * (d₀ : ℝ) < (hammingWeight (rep ct) : ℝ) := by
      exact_mod_cast hwt (rep ct) (hrep_mem ct)
    have hwt_ge : (999 / 1000 : ℝ) * (2 : ℝ) ^ (j - 1) * d₀_real ≤
        (hammingWeight (rep ct) : ℝ) := by
      calc (999 / 1000 : ℝ) * (2 : ℝ) ^ (j - 1) * d₀_real
          = (2 : ℝ) ^ (j - 1) * ((999 / 1000 : ℝ) * d₀_real) := by ring
        _ ≤ (2 : ℝ) ^ (j - 1) * (d₀ : ℝ) :=
            mul_le_mul_of_nonneg_left hd0_ge_999 (by positivity)
        _ ≤ (hammingWeight (rep ct) : ℝ) := h1.le
    rw [coe_oneThirdUnit]
    have hdiv : ε₀ ^ 2 * ((999 / 1000 : ℝ) * (2 : ℝ) ^ (j - 1) * d₀_real) * (1 / 3) / 3 ≤
        ε₀ ^ 2 * (hammingWeight (rep ct) : ℝ) * (1 / 3) / 3 := by gcongr
    have hring : ε₀ ^ 2 * ((999 / 1000 : ℝ) * (2 : ℝ) ^ (j - 1) * d₀_real) * (1 / 3) / 3 =
        (999 / 1000 : ℝ) * (2 : ℝ) ^ (j - 1) * (ε₀ ^ 2 * d₀_real / 9) := by ring
    calc -ε₀ ^ 2 * (hammingWeight (rep ct) : ℝ) * (1 / 3) / 3
        = -(ε₀ ^ 2 * (hammingWeight (rep ct) : ℝ) * (1 / 3) / 3) := by ring
      _ ≤ -(ε₀ ^ 2 * ((999 / 1000 : ℝ) * (2 : ℝ) ^ (j - 1) * d₀_real) * (1 / 3) / 3) :=
          neg_le_neg hdiv
      _ = -((999 / 1000 : ℝ) * (2 : ℝ) ^ (j - 1) * (ε₀ ^ 2 * d₀_real / 9)) := by rw [hring]
  have hbound_prod := prob_layer_prod_lt hm hj hL4_eq_coeff
  have hunion_le : μ.real (⋃ c ∈ C_layer, badCodeSet I ε₀ c) ≤
      ∑ ct : ↥Cpunct, μ.real (badCodeSet I ε₀ (rep ct)) :=
    (measureReal_mono hsub_union).trans (measureReal_iUnion_fintype_le _)
  by_cases hCp_ne : Cpunct.Nonempty
  · have : Nonempty ↥Cpunct := hCp_ne.coe_sort
    have hsum_lt : (∑ ct : ↥Cpunct, μ.real (badCodeSet I ε₀ (rep ct))) <
        (#Cpunct : ℝ) * (2 * Real.exp (-((999 / 1000 : ℝ) * (2 : ℝ) ^ (j - 1) *
          (ε₀ ^ 2 * d₀_real / 9)))) := by
      have hlt := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := ↥Cpunct))
        fun ct _ ↦ hprob_rep ct
      simpa [sum_const, nsmul_eq_mul, Fintype.card_coe] using hlt
    exact (hunion_le.trans_lt hsum_lt).trans_le
      ((mul_le_mul_of_nonneg_right hcard (by positivity)).trans hbound_prod.le)
  · have hCpe : Cpunct = ∅ := not_nonempty_iff_eq_empty.mp hCp_ne
    have hem : ∑ ct : ↥Cpunct, μ.real (badCodeSet I ε₀ (rep ct)) = 0 :=
      Finset.sum_eq_zero fun ct _ ↦
        absurd ((Finset.ext_iff.mp hCpe ct.1).mp ct.2) (notMem_empty _)
    rw [hem] at hunion_le
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    exact hunion_le.trans_lt (by positivity)

private lemma step_combine_bounds {m m' nrdC nrdC' sprC w'_card I_card : ℕ}
    {ε : ℝ} (hε0 : 0 < ε) (hm : 801 ≤ m) (hm'_le : 2 * m' ≤ m) (hnrd : nrdC' ≤ nrdC)
    (hspr : (sprC : ℝ) ≤ (w'_card : ℝ) + (I_card : ℝ))
    (hI : (I_card : ℝ) ≤ 400 * (nrdC : ℝ) * (Real.logb 2 (4 * (m : ℝ))) ^ 6 / ε ^ 2)
    (hw' : (w'_card : ℝ) ≤
      400 * (nrdC' : ℝ) * (Real.logb 2 (4 * (m' : ℝ))) ^ 7 /
        (ε - 2 * (ε / (2 * Real.logb 2 (4 * (m : ℝ))))) ^ 2) :
    (sprC : ℝ) ≤ 400 * (nrdC : ℝ) * (Real.logb 2 (4 * (m : ℝ))) ^ 7 / ε ^ 2 := by
  let L4 : ℝ := Real.logb 2 (4 * (m : ℝ))
  let L2 : ℝ := Real.logb 2 (2 * (m : ℝ))
  have hm_pos : 0 < m := by omega
  have hL4_ge11 : 11 ≤ L4 := eleven_le_logb_four_mul hm
  have hL4_eq : L4 = L2 + 1 := logb_four_mul_eq_add_one hm_pos
  have hL2_ge10 : 10 ≤ L2 := by linarith
  let ε' : ℝ := ε - 2 * (ε / (2 * L4))
  have hε'_eq : ε' = ε * (L2 / L4) := by
    dsimp only [ε']; rw [hL4_eq]; field_simp [show L2 + 1 ≠ 0 by linarith]; ring
  have hlogm'_nn : 0 ≤ Real.logb 2 (4 * (m' : ℝ)) := by
    rcases Nat.eq_zero_or_pos m' with hm'0 | hm'_pos
    · rw [show 4 * (m' : ℝ) = 0 by simp [hm'0], Real.logb_zero]
    · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ 4 * m'))
  have hlogm'_le_L2 : Real.logb 2 (4 * (m' : ℝ)) ≤ L2 := by
    rcases Nat.eq_zero_or_pos m' with hm'0 | hm'_pos
    · rw [show 4 * (m' : ℝ) = 0 by simp [hm'0], Real.logb_zero]; linarith
    · have hle : 4 * (m' : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (by omega : 4 * m' ≤ 2 * m)
      exact Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hle
  have hpow7 : (Real.logb 2 (4 * (m' : ℝ))) ^ 7 ≤ L2 ^ 7 :=
    pow_le_pow_left₀ hlogm'_nn hlogm'_le_L2 7
  have hnrd_r : (nrdC' : ℝ) ≤ (nrdC : ℝ) := Nat.cast_le.mpr hnrd
  have hnum : 400 * (nrdC' : ℝ) * (Real.logb 2 (4 * (m' : ℝ))) ^ 7 ≤ 400 * (nrdC : ℝ) * L2 ^ 7 := by
    gcongr
  have hdiv : 400 * (nrdC : ℝ) * L2 ^ 7 / ε' ^ 2 =
      400 * (nrdC : ℝ) * L2 ^ 5 * L4 ^ 2 / ε ^ 2 := by
    rw [hε'_eq]; field_simp [hε0.ne', show L2 ≠ 0 by linarith, show L4 ≠ 0 by linarith]
  have hL2_pow4 : L2 ^ 4 ≤ L4 ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
  have hstep : 400 * (nrdC : ℝ) * L2 ^ 5 * L4 ^ 2 / ε ^ 2 ≤
      400 * (nrdC : ℝ) * L4 ^ 6 * L2 / ε ^ 2 := by
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg ε)
    calc 400 * (nrdC : ℝ) * L2 ^ 5 * L4 ^ 2
        = 400 * (nrdC : ℝ) * L2 ^ 4 * L4 ^ 2 * L2 := by ring
      _ ≤ 400 * (nrdC : ℝ) * L4 ^ 4 * L4 ^ 2 * L2 := by gcongr
      _ = 400 * (nrdC : ℝ) * L4 ^ 6 * L2 := by ring
  have hw'_final : (w'_card : ℝ) ≤ 400 * (nrdC : ℝ) * L4 ^ 6 * L2 / ε ^ 2 :=
    hw'.trans ((div_le_div_of_nonneg_right hnum (sq_nonneg ε')).trans (hdiv ▸ hstep))
  calc (sprC : ℝ)
      ≤ (w'_card : ℝ) + (I_card : ℝ) := hspr
    _ ≤ 400 * (nrdC : ℝ) * L4 ^ 6 * L2 / ε ^ 2 + 400 * (nrdC : ℝ) * L4 ^ 6 / ε ^ 2 :=
        add_le_add hw'_final hI
    _ = 400 * (nrdC : ℝ) * L4 ^ 6 * (L2 + 1) / ε ^ 2 := by ring
    _ = 400 * (nrdC : ℝ) * L4 ^ 7 / ε ^ 2 := by rw [← hL4_eq]; ring

private lemma sprCode_le_precise_seven_aux.{u} :
    ∀ m : ℕ, ∀ {ι : Type u} [Fintype ι], Fintype.card ι = m →
      ∀ (C : Finset (ι → Bool)) {ε : ℝ}, 0 < ε → ε < 1 →
        (sprCode C ε : ℝ) ≤
          400 * (nrdCode C : ℝ) * (Real.logb 2 (4 * (m : ℝ))) ^ 7 / ε ^ 2 := by
  intro m_outer
  induction m_outer using Nat.strong_induction_on with
  | ind m ih_strong =>
    intro ι _ hcard_m C ε hε0 hε1
    classical
    by_cases hnrd0 : nrdCode C = 0
    · have hw0 : IsCodeSparsifier C ε (fun _ ↦ 0) := ⟨fun _ ↦ le_rfl, fun c hc ↦ by
        rw [nrdCode_eq_zero_iff.mp hnrd0 c hc, hammingWeight_zero, codeInner_zero_left]; simp⟩
      have hspr0 : sprCode C ε = 0 :=
        Nat.eq_zero_of_le_zero ((sprCode_le_of_isCodeSparsifier hw0).trans_eq weightSuppCard_zero)
      rw [hspr0, hnrd0, Nat.cast_zero, mul_zero, zero_mul, zero_div]
    · have hnrd_pos : 1 ≤ nrdCode C := Nat.pos_of_ne_zero hnrd0
      have hnrd_real : (1 : ℝ) ≤ nrdCode C := Nat.one_le_cast.mpr hnrd_pos
      have hm_pos : 0 < m := by
        by_contra hm0
        have hm_eq0 : Fintype.card ι = 0 := by omega
        have hnrd_le0 : nrdCode C = 0 := Nat.eq_zero_of_le_zero
          ((nrdCode_le_card C).trans_eq hm_eq0)
        exact hnrd0 hnrd_le0
      have hm_real : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm_pos
      have hlog4m_ge2 : 2 ≤ Real.logb 2 (4 * (m : ℝ)) := two_le_logb_four_mul hm_real
      by_cases hm800 : m ≤ 800
      · have hspr_le : (sprCode C ε : ℝ) ≤ 800 := by
          exact_mod_cast (sprCode_le_card C ε).trans (hcard_m ▸ hm800)
        have hpow_ge : (128 : ℝ) ≤ (Real.logb 2 (4 * (m : ℝ))) ^ 7 := by
          have : (2 : ℝ) ^ 7 ≤ (Real.logb 2 (4 * (m : ℝ))) ^ 7 :=
            pow_le_pow_left₀ (by norm_num) hlog4m_ge2 7
          linarith
        have hnum : (800 : ℝ) ≤ 400 * (nrdCode C : ℝ) * (Real.logb 2 (4 * (m : ℝ))) ^ 7 := by
          have := mul_le_mul (mul_le_mul_of_nonneg_left hnrd_real (by norm_num : (0 : ℝ) ≤ 400))
            hpow_ge (by norm_num) (by positivity)
          linarith
        have hden : ε ^ 2 ≤ 1 := by nlinarith
        refine hspr_le.trans ?_
        rw [le_div_iff₀ (sq_pos_of_pos hε0)]
        nlinarith
      · push Not at hm800
        have hm_ge801 : 801 ≤ m := hm800
        have : Nonempty ι := Fintype.card_pos_iff.mp (hcard_m ▸ hm_pos)
        let L4 : ℝ := Real.logb 2 (4 * (m : ℝ))
        let L2 : ℝ := Real.logb 2 (2 * (m : ℝ))
        have hL4_ge11 : 11 ≤ L4 := eleven_le_logb_four_mul hm_ge801
        have hL4_eq : L4 = L2 + 1 := logb_four_mul_eq_add_one hm_pos
        have hL2_ge10 : 10 ≤ L2 := by linarith
        let ε₀ : ℝ := ε / (2 * L4)
        let lam : ℝ := 200 * L4 ^ 4 / ε ^ 2
        let d₀_real : ℝ := 2 * lam * L4
        let d₀ : ℕ := Nat.floor d₀_real
        have hε₀_pos : 0 < ε₀ := by dsimp only [ε₀]; positivity
        have hε₀_lt : ε₀ ≤ ε / 22 := by
          dsimp only [ε₀]; exact div_le_div_of_nonneg_left hε0.le (by norm_num) (by linarith)
        have hε₀_lt1 : ε₀ < 1 := by linarith
        have hεsq_le1 : ε ^ 2 ≤ 1 := by nlinarith
        have hlam_ge : 200 * 11 ^ 4 ≤ lam := by
          dsimp only [lam]
          have hpow4 : (11 : ℝ) ^ 4 ≤ L4 ^ 4 := pow_le_pow_left₀ (by norm_num) hL4_ge11 4
          have hle1 : 200 * (11 : ℝ) ^ 4 ≤ 200 * L4 ^ 4 := by linarith
          exact hle1.trans (le_div_self (by positivity) (sq_pos_of_pos hε0) hεsq_le1)
        have hlam_ge1 : 1 ≤ lam := by linarith
        have hd0_real_ge : 1000 ≤ d₀_real := by
          calc (1000 : ℝ) ≤ 2 * (200 * 11 ^ 4) * 11 := by norm_num
            _ ≤ 2 * lam * L4 := by gcongr
        have hd0_ge1000 : 1000 ≤ d₀ := Nat.le_floor hd0_real_ge
        have hd0_pos : 1 ≤ d₀ := by omega
        have hd0_real_nn : 0 ≤ d₀_real := by linarith
        have hd0_le_real : (d₀ : ℝ) ≤ d₀_real := Nat.floor_le hd0_real_nn
        have hd0_ge_999 : (999 / 1000 : ℝ) * d₀_real ≤ (d₀ : ℝ) := by
          have h1 : d₀_real < (d₀ : ℝ) + 1 := Nat.lt_floor_add_one d₀_real
          linarith
        let ℓ : ℕ := if m ≤ d₀ then 0 else Nat.ceil (Real.logb 2 ((m : ℝ) / (d₀ : ℝ)))
        have hℓ_add_le : (ℓ : ℝ) + 1 ≤ L4 := by
          by_cases hmd : m ≤ d₀
          · simp only [ℓ, hmd, ↓reduceIte, Nat.cast_zero, zero_add]; linarith
          · push Not at hmd
            simp only [ℓ, show ¬ m ≤ d₀ by omega, ↓reduceIte]
            have hmd_r : (d₀ : ℝ) < (m : ℝ) := by exact_mod_cast hmd
            have hd0_r_pos : (0 : ℝ) < d₀ := by positivity
            have hratio_gt1 : 1 < (m : ℝ) / (d₀ : ℝ) := (one_lt_div hd0_r_pos).mpr hmd_r
            have hlog_pos : 0 < Real.logb 2 ((m : ℝ) / (d₀ : ℝ)) :=
              Real.logb_pos (by norm_num) hratio_gt1
            have hceil_lt : (Nat.ceil (Real.logb 2 ((m : ℝ) / (d₀ : ℝ))) : ℝ) <
                Real.logb 2 ((m : ℝ) / (d₀ : ℝ)) + 1 := Nat.ceil_lt_add_one hlog_pos.le
            have hratio_le_m : (m : ℝ) / (d₀ : ℝ) ≤ (m : ℝ) := by
              exact div_le_self (by positivity) (by exact_mod_cast hd0_pos)
            have hlog_le_m : Real.logb 2 ((m : ℝ) / (d₀ : ℝ)) ≤ Real.logb 2 (m : ℝ) :=
              Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hratio_le_m
            have hlog2m_eq : Real.logb 2 (m : ℝ) + 1 = L2 := by
              dsimp only [L2]; rw [Real.logb_mul (by norm_num) (by positivity),
                Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), add_comm]
            linarith
        let I₀ : Finset ι := codeSupp (codeLe C d₀)
        have hI₀_card : (#I₀ : ℝ) ≤ 2 * lam * (nrdCode C : ℝ) * L4 := by
          calc (#I₀ : ℝ) ≤ ((d₀ * nrdCode C : ℕ) : ℝ) :=
                Nat.cast_le.mpr (card_codeSupp_codeLe_le C d₀)
            _ = (d₀ : ℝ) * (nrdCode C : ℝ) := by push_cast; rfl
            _ ≤ d₀_real * (nrdCode C : ℝ) := mul_le_mul_of_nonneg_right hd0_le_real (by positivity)
            _ = 2 * lam * (nrdCode C : ℝ) * L4 := by dsimp only [d₀_real]; ring
        let Clayer : ℕ → Finset (ι → Bool) := fun j ↦
          C.filter fun c ↦ 2 ^ (j - 1) * d₀ < hammingWeight c ∧ hammingWeight c ≤ 2 ^ j * d₀
        have hex_Ij : ∀ j ∈ Finset.Icc 1 ℓ, ∃ Ij : Finset ι,
            (#Ij : ℝ) ≤ 2 * lam * (nrdCode C : ℝ) * L4 ∧
            (#(punctureCode Ijᶜ (Clayer j)) : ℝ) ≤
              (m : ℝ) * (2 : ℝ) ^ (6 * (2 : ℝ) ^ j * L4 ^ 3) := fun j hj ↦ by
          have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
          have hd_pos : 1 ≤ 2 ^ j * d₀ := Nat.mul_pos (Nat.pow_pos (by omega)) hd0_pos
          obtain ⟨Ij, hIj_card, hCpunct⟩ :=
            exists_puncture_card_le_and_card_punctureCode_le (Clayer j) hd_pos hlam_ge1
          have hsub_le : codeLe (Clayer j) (2 ^ j * d₀) = Clayer j := by
            ext c; simp only [mem_codeLe, Clayer, mem_filter]
            exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.2.2⟩⟩
          rw [hsub_le, hcard_m] at hCpunct
          rw [hcard_m] at hIj_card
          refine ⟨Ij, hIj_card.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (nrdCode_mono (filter_subset _ C)))
              (by positivity)) (by positivity)), hCpunct.trans ?_⟩
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
            (by positivity)
          have hlog2m_le : Real.logb 2 (2 * (m : ℝ)) ≤ L4 := by linarith
          have hlog2m_nn : 0 ≤ Real.logb 2 (2 * (m : ℝ)) := by linarith
          have hd_le_real : ((2 ^ j * d₀ : ℕ) : ℝ) ≤ (2 : ℝ) ^ j * d₀_real := by
            push_cast; exact mul_le_mul_of_nonneg_left hd0_le_real (by positivity)
          calc 3 * ((2 ^ j * d₀ : ℕ) : ℝ) * (Real.logb 2 (2 * (m : ℝ))) ^ 2 / lam
              ≤ 3 * ((2 : ℝ) ^ j * d₀_real) * L4 ^ 2 / lam := by
                have hsq : (Real.logb 2 (2 * (m : ℝ))) ^ 2 ≤ L4 ^ 2 :=
                  pow_le_pow_left₀ hlog2m_nn hlog2m_le 2
                gcongr
            _ = 6 * (2 : ℝ) ^ j * L4 ^ 3 := by
                dsimp only [d₀_real]; field_simp [show lam ≠ 0 by linarith]; ring
        choose Ij hIj_card hIj_punct using fun j : ℕ ↦ fun hj : j ∈ Finset.Icc 1 ℓ ↦
          hex_Ij j hj
        let I : Finset ι := I₀ ∪ (Finset.Icc 1 ℓ).attach.biUnion fun j ↦ Ij j.1 j.2
        have hI_card_bound : (#I : ℝ) ≤ 400 * (nrdCode C : ℝ) * L4 ^ 6 / ε ^ 2 := by
          have hnat : #I ≤ #I₀ + ∑ j ∈ (Finset.Icc 1 ℓ).attach, #(Ij j.1 j.2) :=
            (card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)
          have hreal : (#I : ℝ) ≤
              (#I₀ : ℝ) + ∑ j ∈ (Finset.Icc 1 ℓ).attach, (#(Ij j.1 j.2) : ℝ) := by
            exact_mod_cast hnat
          have hsum_le : ∑ j ∈ (Finset.Icc 1 ℓ).attach, (#(Ij j.1 j.2) : ℝ) ≤
              (ℓ : ℝ) * (2 * lam * (nrdCode C : ℝ) * L4) := by
            calc ∑ j ∈ (Finset.Icc 1 ℓ).attach, (#(Ij j.1 j.2) : ℝ)
                ≤ ∑ _j ∈ (Finset.Icc 1 ℓ).attach, (2 * lam * (nrdCode C : ℝ) * L4) :=
                  sum_le_sum fun j _ ↦ hIj_card j.1 j.2
              _ = (#(Finset.Icc 1 ℓ) : ℝ) * (2 * lam * (nrdCode C : ℝ) * L4) := by
                  rw [sum_const, card_attach, nsmul_eq_mul]
              _ = (ℓ : ℝ) * (2 * lam * (nrdCode C : ℝ) * L4) := by
                  rw [Nat.card_Icc]; simp
          refine hreal.trans ?_
          calc (#I₀ : ℝ) + ∑ j ∈ (Finset.Icc 1 ℓ).attach, (#(Ij j.1 j.2) : ℝ)
              ≤ 2 * lam * (nrdCode C : ℝ) * L4 + (ℓ : ℝ) * (2 * lam * (nrdCode C : ℝ) * L4) :=
                add_le_add hI₀_card hsum_le
            _ = ((ℓ : ℝ) + 1) * (2 * lam * (nrdCode C : ℝ) * L4) := by ring
            _ ≤ L4 * (2 * lam * (nrdCode C : ℝ) * L4) :=
                mul_le_mul_of_nonneg_right hℓ_add_le (by positivity)
            _ = 400 * (nrdCode C : ℝ) * L4 ^ 6 / ε ^ 2 := by dsimp only [lam]; ring
        have hcover : ∀ c ∈ C, c ∈ codeLe C d₀ ∨ ∃ j ∈ Finset.Icc 1 ℓ, c ∈ Clayer j := by
          intro c hc
          by_cases hwt : hammingWeight c ≤ d₀
          · exact Or.inl (mem_codeLe.mpr ⟨hc, hwt⟩)
          · push Not at hwt
            have hwt_le_m : hammingWeight c ≤ m :=
              (hammingWeight_le_card c).trans_eq hcard_m
            have hmd : d₀ < m := lt_of_lt_of_le hwt hwt_le_m
            have hℓ_eq : ℓ = Nat.ceil (Real.logb 2 ((m : ℝ) / (d₀ : ℝ))) := by
              simp [ℓ, show ¬ m ≤ d₀ by omega]
            have hm_le_pow : m ≤ 2 ^ ℓ * d₀ := by
              have hratio_le : (m : ℝ) / (d₀ : ℝ) ≤ (2 : ℝ) ^ ℓ := by
                have hlog_le : Real.logb 2 ((m : ℝ) / (d₀ : ℝ)) ≤ (ℓ : ℝ) := by
                  rw [hℓ_eq]; exact Nat.le_ceil _
                calc (m : ℝ) / (d₀ : ℝ) = (2 : ℝ) ^ Real.logb 2 ((m : ℝ) / (d₀ : ℝ)) :=
                      (Real.rpow_logb (by norm_num) (by norm_num) (by positivity)).symm
                  _ ≤ (2 : ℝ) ^ (ℓ : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog_le
                  _ = (2 : ℝ) ^ ℓ := Real.rpow_natCast 2 ℓ
              have h2 : (m : ℝ) ≤ ((2 ^ ℓ * d₀ : ℕ) : ℝ) := by
                push_cast; exact (div_le_iff₀ (by positivity)).mp hratio_le
              exact_mod_cast h2
            have hℓ_ge1 : 1 ≤ ℓ := by
              rw [hℓ_eq]
              have hgt1 : 1 < (m : ℝ) / (d₀ : ℝ) :=
                (one_lt_div (by positivity)).mpr (by exact_mod_cast hmd)
              exact Nat.ceil_pos.mpr (Real.logb_pos (by norm_num) hgt1)
            let K : Finset ℕ := (Finset.Icc 1 ℓ).filter fun k ↦ hammingWeight c ≤ 2 ^ k * d₀
            have hK_ne : K.Nonempty :=
              ⟨ℓ, mem_filter.mpr ⟨mem_Icc.mpr ⟨hℓ_ge1, le_rfl⟩, hwt_le_m.trans hm_le_pow⟩⟩
            let j := K.min' hK_ne
            have hj_mem : j ∈ Finset.Icc 1 ℓ := (mem_filter.mp (min'_mem K hK_ne)).1
            have hj_le : hammingWeight c ≤ 2 ^ j * d₀ := (mem_filter.mp (min'_mem K hK_ne)).2
            have hj_gt : 2 ^ (j - 1) * d₀ < hammingWeight c := by
              by_cases hj1 : j = 1
              · simpa [hj1] using hwt
              · have hj_prev : j - 1 ∈ Finset.Icc 1 ℓ := by
                  have hcc := mem_Icc.mp hj_mem; exact mem_Icc.mpr ⟨by omega, by omega⟩
                by_contra hle; push Not at hle
                have hmin : j ≤ j - 1 := min'_le K (j - 1) (mem_filter.mpr ⟨hj_prev, hle⟩)
                have hcc := mem_Icc.mp hj_mem; omega
            exact Or.inr ⟨j, hj_mem, mem_filter.mpr ⟨hc, hj_gt, hj_le⟩⟩
        let μ : Measure (↥(Iᶜ) → Bool) := subsetBernoulliMeasure Iᶜ oneThirdUnit
        let badSize : Set (↥(Iᶜ) → Bool) := {ω | (m : ℝ) / 2 < (#(sampledSubset ω) : ℝ)}
        let badUnion : Set (↥(Iᶜ) → Bool) := badSize ∪ ⋃ c ∈ C, badCodeSet I ε₀ c
        have hprob_size : μ.real badSize < 1 / 100 := by
          by_cases hIc : #Iᶜ ≤ m / 2
          · have hempty : badSize = ∅ := by
              ext ω; simp only [badSize, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
                not_lt]
              have hcard_le : (#(sampledSubset ω) : ℝ) ≤ (m : ℝ) / 2 := by
                have h1 : #(sampledSubset ω) ≤ #Iᶜ :=
                  (card_le_univ _).trans_eq (Fintype.card_coe _)
                have h2 : 2 * #(sampledSubset ω) ≤ m := by omega
                have h3 : (2 : ℝ) * (#(sampledSubset ω) : ℝ) ≤ m := by exact_mod_cast h2
                linarith
              exact hcard_le
            rw [hempty, measureReal_empty]; norm_num
          · push Not at hIc
            have hsub : badSize ⊆
                {ω | (Fintype.card ↥(Iᶜ) : ℝ) / 2 < (#(sampledSubset ω) : ℝ)} := fun ω hω ↦ by
              simp only [badSize, Set.mem_ofPred_eq, Fintype.card_coe] at hω ⊢
              have hle : (#Iᶜ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hcard_m ▸ card_le_univ Iᶜ
              linarith
            have hcher := (measureReal_mono hsub).trans
              (chernoff_card_subsample_gt_half_const (ι := ↥(Iᶜ)))
            have hIc_ge401 : (401 : ℝ) ≤ Fintype.card ↥(Iᶜ) := by
              rw [Fintype.card_coe]; exact_mod_cast (by omega : 401 ≤ #Iᶜ)
            have hexp : Real.exp (-(Fintype.card ↥(Iᶜ) : ℝ) / 30) < 1 / 100 := by
              have he2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
              have hpow7 : (100 : ℝ) < Real.exp 7 := by
                have h1 : (2 : ℝ) ^ 7 < (Real.exp 1) ^ 7 :=
                  pow_lt_pow_left₀ he2 (by norm_num) (by norm_num : 7 ≠ 0)
                rw [← Real.exp_nat_mul] at h1
                norm_num at h1; linarith
              have hdiv_lt : (Real.exp 7)⁻¹ < 1 / 100 := by
                rw [one_div]; exact inv_strictAnti₀ (by norm_num) hpow7
              calc Real.exp (-(Fintype.card ↥(Iᶜ) : ℝ) / 30)
                  ≤ Real.exp (-7 : ℝ) := Real.exp_le_exp.mpr (by linarith)
                _ = (Real.exp 7)⁻¹ := Real.exp_neg 7
                _ < 1 / 100 := hdiv_lt
            exact hcher.trans_lt hexp
        have hprob_le : ∀ j ∈ Finset.Icc 1 ℓ,
            μ.real (⋃ c ∈ Clayer j, badCodeSet I ε₀ c) < 1 / (2 * (m : ℝ)) := fun j hj ↦ by
          have hcard_Cpunct : (#(punctureCode Iᶜ (Clayer j)) : ℝ) ≤
              (m : ℝ) * (2 : ℝ) ^ (6 * (2 : ℝ) ^ j * L4 ^ 3) := by
            have hI_sub : Ij j hj ⊆ I :=
              (subset_biUnion_of_mem (u := fun k : Finset.Icc 1 ℓ ↦ Ij k.1 k.2)
                (mem_attach _ ⟨j, hj⟩)).trans subset_union_right
            have hIc_sub : Iᶜ ⊆ (Ij j hj)ᶜ := compl_subset_compl.mpr hI_sub
            let proj : (↥((Ij j hj)ᶜ) → Bool) → (↥(Iᶜ) → Bool) := fun u k ↦ u ⟨k.1, hIc_sub k.2⟩
            have hsub_img : punctureCode Iᶜ (Clayer j) ⊆
                (punctureCode (Ij j hj)ᶜ (Clayer j)).image proj := by
              intro u hu; obtain ⟨c, hc, rfl⟩ := mem_punctureCode.mp hu
              exact mem_image.mpr ⟨punctureWord (Ij j hj)ᶜ c,
                mem_punctureCode.mpr ⟨c, hc, rfl⟩, rfl⟩
            exact (Nat.cast_le.mpr ((card_le_card hsub_img).trans card_image_le)).trans
              (hIj_punct j hj)
          refine prob_layer_le hm_ge801 (mem_Icc.mp hj).1 I (Clayer j) hε₀_pos hε₀_lt1
            hd0_ge_999 ?_ (fun c hc ↦ (mem_filter.mp hc).2.1) hcard_Cpunct
          dsimp only [d₀_real, lam, ε₀, L4]
          field_simp [hε0.ne', show Real.logb 2 (4 * (m : ℝ)) ≠ 0 by linarith]; ring
        have hprob_all : μ.real badUnion < 1 := by
          have hsub_all : badUnion ⊆
              badSize ∪ ⋃ j ∈ Finset.Icc 1 ℓ, ⋃ c ∈ Clayer j, badCodeSet I ε₀ c := by
            intro ω hω
            rcases hω with hs | hc
            · exact Set.mem_union_left _ hs
            · obtain ⟨c, hc_mem, hc_bad⟩ := Set.mem_iUnion₂.mp hc
              rcases hcover c hc_mem with hle | ⟨j, hj, hcj⟩
              · have hsub_I0 : codewordSupp c ⊆ I := fun i hi ↦
                  mem_union_left _ (mem_codeSupp.mpr ⟨c, hle, mem_codewordSupp.mp hi⟩)
                have hwIc0 : hammingWeight (punctureWord Iᶜ c) = 0 := by
                  rw [hammingWeight_eq_zero_iff]; ext x; by_contra hxt
                  have h1 : c x.1 = true := by simpa using hxt
                  exact mem_compl.mp x.2 (hsub_I0 (mem_codewordSupp.mpr h1))
                have hwS0 :
                    hammingWeight (punctureWord (sampledSubset ω) (punctureWord Iᶜ c)) = 0 := by
                  rw [hammingWeight_eq_zero_iff]; ext x
                  exact congrFun (hammingWeight_eq_zero_iff.mp hwIc0) x.1
                have hwI_eq : hammingWeight (punctureWord I c) = hammingWeight c := by
                  rw [hammingWeight_def, hammingWeight_def]
                  exact card_bij (fun x _ ↦ x.1)
                    (fun x hx ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
                    (fun _ _ _ _ h ↦ Subtype.ext h)
                    fun i hi ↦ ⟨⟨i, hsub_I0 (mem_codewordSupp.mpr (mem_filter.mp hi).2)⟩,
                      mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩, rfl⟩
                simp only [badCodeSet, Set.mem_ofPred_eq] at hc_bad
                rw [hwS0, hwI_eq, Nat.cast_zero, mul_zero, zero_add] at hc_bad
                have : (0 : ℝ) ≤ hammingWeight c := Nat.cast_nonneg _
                rcases hc_bad with hlt | hlt <;> nlinarith
              · exact Set.mem_union_right _
                  (Set.mem_biUnion hj (Set.mem_biUnion hcj hc_bad))
          have hle_sum : μ.real badUnion ≤ μ.real badSize +
              ∑ j ∈ Finset.Icc 1 ℓ, μ.real (⋃ c ∈ Clayer j, badCodeSet I ε₀ c) :=
            (measureReal_mono hsub_all).trans
              ((measureReal_union_le _ _).trans
                (add_le_add le_rfl (measureReal_biUnion_finset_le _ _)))
          have hsum_j :
              ∑ j ∈ Finset.Icc 1 ℓ, μ.real (⋃ c ∈ Clayer j, badCodeSet I ε₀ c) ≤ 1 / 2 := by
            by_cases hℓ0 : ℓ = 0
            · simp [hℓ0]
            · have hIcc_ne : (Finset.Icc 1 ℓ).Nonempty := ⟨1, mem_Icc.mpr ⟨by omega, by omega⟩⟩
              have hlt : ∑ j ∈ Finset.Icc 1 ℓ, μ.real (⋃ c ∈ Clayer j, badCodeSet I ε₀ c) <
                  (ℓ : ℝ) * (1 / (2 * (m : ℝ))) := by
                have h := Finset.sum_lt_sum_of_nonempty hIcc_ne hprob_le
                simpa [sum_const, nsmul_eq_mul, Nat.card_Icc] using h
              have hℓ_le_m : (ℓ : ℝ) ≤ m := by
                have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
                have hpow : (2 : ℝ) ^ (m : ℝ) ≥ 4 * (m : ℝ) := by
                  have : 4 * m ≤ 2 ^ m := by
                    have hbase : 4 * 12 ≤ 2 ^ 12 := by norm_num
                    have hm12 : ∀ n, 12 ≤ n → 4 * n ≤ 2 ^ n := by
                      intro n hn
                      induction n, hn using Nat.le_induction with
                      | base => exact hbase
                      | succ k hk ihk => rw [pow_succ']; omega
                    rcases le_or_gt 12 m with h12 | h12 <;> [exact hm12 m h12; omega]
                  simpa [Real.rpow_natCast] using (Nat.cast_le (α := ℝ)).mpr this
                have hL4_le_m : L4 ≤ m := by
                  rw [show L4 = Real.logb 2 (4 * (m : ℝ)) from rfl,
                    Real.logb_le_iff_le_rpow (by norm_num) (by positivity)]
                  exact hpow
                linarith
              have hprod : (ℓ : ℝ) * (1 / (2 * (m : ℝ))) ≤ 1 / 2 := by
                rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
              exact hlt.le.trans hprod
          linarith
        have hgood_ne : (badUnionᶜ : Set (↥(Iᶜ) → Bool)).Nonempty := by
          by_contra hempty
          rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hempty
          have h1 : μ.real badUnion = 1 := by rw [hempty, probReal_univ]
          linarith
        obtain ⟨ω, hω⟩ := hgood_ne
        rw [Set.mem_compl_iff] at hω
        have hω_size : (#(sampledSubset ω) : ℝ) ≤ (m : ℝ) / 2 := by
          by_contra hlt; push Not at hlt; exact hω (Set.mem_union_left _ hlt)
        let S' : Finset ι := (sampledSubset ω).image Subtype.val
        have hS'_sub : S' ⊆ Iᶜ := fun i hi ↦ by
          obtain ⟨x, _, rfl⟩ := mem_image.mp hi; exact x.2
        have hdisj_IS' : Disjoint I S' := disjoint_compl_left.symm.mono_right hS'_sub
        have hS'_card : #S' ≤ m / 2 := by
          have h2 : (2 : ℝ) * (#S' : ℝ) ≤ m := by
            have := (Nat.cast_le.mpr (card_image_le (f := Subtype.val)
              (s := sampledSubset ω))).trans hω_size
            linarith
          have : 2 * #S' ≤ m := by exact_mod_cast h2
          omega
        have hsplit_ι : ∀ c ∈ C,
            (1 - ε₀) * (hammingWeight c : ℝ) ≤
              3 * (hammingWeight (punctureWord S' c) : ℝ) + (hammingWeight (punctureWord I c) : ℝ) ∧
            3 * (hammingWeight (punctureWord S' c) : ℝ) + (hammingWeight (punctureWord I c) : ℝ) ≤
              (1 + ε₀) * (hammingWeight c : ℝ) := fun c hc ↦ by
          have hnot_bad : ω ∉ badCodeSet I ε₀ c := fun hbad ↦
            hω (Set.mem_union_right _ (Set.mem_biUnion hc hbad))
          simp only [badCodeSet, Set.mem_ofPred_eq, not_or, not_lt] at hnot_bad
          have hS_eq := hammingWeight_punctureWord_sub_eq I S' ω rfl c
          have h3 : (oneThirdUnit : ℝ)⁻¹ = 3 := by norm_num [coe_oneThirdUnit]
          rwa [h3, hS_eq] at hnot_bad
        let C' : Finset (↥S' → Bool) := punctureCode S' C
        let ε' : ℝ := ε - 2 * ε₀
        have hε'_pos : 0 < ε' := by dsimp only [ε']; linarith
        have hε'_lt1 : ε' < 1 := by dsimp only [ε']; linarith
        have hcompose : ε₀ + ε' + ε₀ * ε' ≤ ε := by dsimp only [ε']; nlinarith
        let m' : ℕ := #S'
        have hm'_lt : m' < m := lt_of_le_of_lt hS'_card (Nat.div_lt_self hm_pos (by norm_num))
        have hcard_S' : Fintype.card ↥S' = m' := Fintype.card_coe S'
        obtain ⟨w', hw', hcard_w'⟩ := exists_isCodeSparsifier_eq_sprCode C' hε'_pos.le
        have hih : (weightSuppCard w' : ℝ) ≤
            400 * (nrdCode C' : ℝ) * (Real.logb 2 (4 * (m' : ℝ))) ^ 7 / ε' ^ 2 :=
          hcard_w' ▸ ih_strong m' hm'_lt hcard_S' C' hε'_pos hε'_lt1
        have hlift := isCodeSparsifier_lift_split C hdisj_IS' (by norm_num : (0 : ℝ) < 1 / 3)
          hε₀_pos.le hε'_pos.le hε'_lt1.le hcompose
          (by rw [show ((1 / 3 : ℝ)⁻¹) = 3 by norm_num]; exact hsplit_ι) hw'
        have hspr_le : (sprCode C ε : ℝ) ≤ (weightSuppCard w' : ℝ) + (#I : ℝ) := by
          exact_mod_cast (sprCode_le_of_isCodeSparsifier hlift.1).trans hlift.2
        exact step_combine_bounds hε0 hm_ge801 (by omega : 2 * m' ≤ m)
          (nrdCode_punctureCode_le S' C) hspr_le hI_card_bound hih

/-- Main non-linear code sparsification theorem (`thm:main-code-precise`, `arXiv:2411.03451v1`,
§4.6): for every Boolean code `C : Finset (ι → Bool)` on `m = Fintype.card ι` coordinates and
`ε ∈ (0, 1)`, `SPR(C, ε) ≤ 400 * NRD(C) * log_2^7(4m) / ε^2`. -/
theorem sprCode_le_precise {ι : Type*} [Fintype ι]
    (C : Finset (ι → Bool)) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (sprCode C ε : ℝ) ≤
      400 * (nrdCode C : ℝ) * (Real.logb 2 (4 * (Fintype.card ι : ℝ))) ^ 7 / ε ^ 2 :=
  sprCode_le_precise_seven_aux (Fintype.card ι) rfl C hε0 hε1

/-- Theorem 1.1 (`thm:main-code`): uniform explicit bound for all `C : Finset (Fin m → Bool)` and
`ε ∈ (0, 1)`. -/
theorem sprCode_isBigO :
    ∃ K : ℝ, 0 < K ∧ ∀ (m : ℕ) (C : Finset (Fin m → Bool)) {ε : ℝ}, 0 < ε → ε < 1 →
      (sprCode C ε : ℝ) ≤ K * (nrdCode C : ℝ) * (Real.logb 2 (4 * (m : ℝ))) ^ 7 / ε ^ 2 :=
  ⟨400, by norm_num, fun m C _ hε0 hε1 ↦ by
    simpa only [Fintype.card_fin] using sprCode_le_precise C hε0 hε1⟩

/-- Theorem 1.2 (`thm:main`): for every nonempty relation `R : Set (Fin r → D)` with `1 ≤ r`,
`n ≥ 1`, and `ε ∈ (0, 1)`,
`NRD(Rᶜ, n) ≤ SPR(R, n, ε) ≤ 400 * NRD(Rᶜ, n) * (r * log_2(4n))^7 / ε^2`. -/
theorem sprCSP_bounds {r n : ℕ} {D : Type*} [Finite D] (R : Set (Fin r → D))
    (hr : 1 ≤ r) (hn : 1 ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    nrdCSP Rᶜ n ≤ sprCSP R n ε ∧
      (sprCSP R n ε : ℝ) ≤
        400 * (nrdCSP Rᶜ n : ℝ) * ((r : ℝ) * Real.logb 2 (4 * (n : ℝ))) ^ 7 / ε ^ 2 :=
  sprCSP_bounds_of_sprCode_bound R hr hn (by norm_num) hε0 hε1 fun m C _ ↦ by
    simpa only [Fintype.card_fin] using sprCode_le_precise C hε0 hε1

end MainCodeSparsifier

end Papers.arxiv_2411_03451
