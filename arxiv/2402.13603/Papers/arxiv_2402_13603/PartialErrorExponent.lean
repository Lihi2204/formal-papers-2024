module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yixin Wang, Xiao Ma, "Coding Theorems for
   Repetition and Superposition Codes over Binary-Input Output-Symmetric Channels",
   arXiv:2402.13603 (v1), https://arxiv.org/abs/2402.13603v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13603.Defs
public import PaperLib.InformationTheory.ChannelCoding.Basic

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Partial Error Exponent and Gallager List-Error Bounds

Formalization of the Gallager list-error bounds (without pairwise independence across list
entries) and the analytic properties of the partial Gallager function `E_0(p, γ)`, partial error
exponent `E(p, R)`, and Conv-RaS mixed partial error exponent `E(τ, R_3)` from Section IV.B
(Theorem 3) of `arXiv:2402.13603v1`, together with single-letter, uniform-upper-bound, and
segmented specializations for Sections IV.C and IV.D.

## Main declarations

- `gallager_union_power_bound`, `gallager_union_power_sum_rpow`: finite Gallager union-power
  inequalities over arbitrary correlated random lists.
- `gallager_list_error_le_of_upper_bound`: single-letter Gallager list-error bound under any
  per-entry product-form marginal upper bound.
- `gallager_list_error_bernoulli_le_of_gamma`, `gallager_list_error_bernoulli_le`,
  `gallager_list_error_bernoulli_le_exact`: specialization to Bernoulli(`p`) marginals (Eq. 8).
- `gallager_list_error_uniform_upper_le_of_gamma`, `gallager_list_error_uniform_upper_le`:
  specialization to uniform high-weight upper bounds `(1 / 2) * (1 + η)` (Eq. 31).
- `gallager_list_error_segment_le`, `gallager_list_error_segment_bernoulli_le`,
  `gallager_list_error_segment_prefix_suffix_le_of_gamma`,
  `gallager_list_error_segment_prefix_suffix_le`: segmented specializations for Conv-RaS low-weight
  (Eq. 41) and prefix/suffix high-weight (Eq. 47) list bounds.
- `partialGallagerBase_pos`, `partialGallagerBase_le_one`, `partialGallagerE₀_nonneg`,
  `partialGallagerE₀_zero_gamma`, `partialGallagerE₀_zero_p`, `partialGallagerBase_antitone_p`,
  `partialGallagerE₀_mono_p`, `partialErrorExponent_mono_p`, `partialErrorExponent_anti_R`,
  `partialErrorExponent_nonneg`, `continuousOn_partialGallagerE₀_gamma`,
  `hasDerivAt_partialGallagerE₀_gamma_zero`, `hasDerivWithinAt_partialGallagerE₀_gamma_zero`,
  `partialErrorExponent_pos_of_lt`, `convPartialErrorExponent_nonneg`,
  `convPartialErrorExponent_pos_uniform`: analytic properties of `E_0(p, γ)`, `E(p, R)`, and
  uniform positivity of `E(τ, R_3)`.

## Source correspondence

From `arXiv:2402.13603v1`:
- Section IV.B, Theorem 3, Eqs. (8)–(21), and Remark L460.
- Section IV.C, Eq. (31); Section IV.D, Eqs. (41) and (47).

## Formalization Notes

At `p = 1`, `partialGallagerBase W 1 γ` vanishes for `γ > 0` whenever `W 0` and `W 1` have disjoint
supports; analytic properties involving `-log₂` and derivatives in `γ` are stated on `[0, 1)`,
while monotonicity of `partialGallagerBase` in `p` holds on all of `[0, 1]`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Matrix Topology
open InformationTheory

namespace Papers.arxiv_2402_13603

/-! ### Private algebraic and pushforward helpers -/

private lemma sum_zmod2 {M : Type*} [AddCommMonoid M] (f : ZMod 2 → M) :
    ∑ x : ZMod 2, f x = f 0 + f 1 := by
  have heq : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [heq, Finset.sum_pair (by decide)]

private lemma finset_prod_rpow {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) : (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfS : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow hfa (Finset.prod_nonneg hfS), ih hfS]

private lemma sum_toReal_pmf_map_mul {Ω β : Type*} [Fintype Ω] [Fintype β]
    (μ : PMF Ω) (f : Ω → β) (g : β → ℝ) :
    ∑ x : β, (PMF.map f μ x).toReal * g x = ∑ ω : Ω, (μ ω).toReal * g (f ω) := by
  classical
  have hmap : ∀ x : β, (PMF.map f μ x).toReal =
      ∑ ω : Ω, if x = f ω then (μ ω).toReal else 0 := fun x ↦ by
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun ω _ ↦ by
      split_ifs <;> [exact PMF.apply_ne_top μ ω; simp]]
    refine Finset.sum_congr rfl fun ω _ ↦ by split_ifs <;> simp
  simp_rw [hmap, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ ↦ by simp

private lemma toReal_dmcExtend_apply {Y : Type*} {N : ℕ} (W : DiscreteChannel (ZMod 2) Y)
    (x : Fin N → ZMod 2) (y : Fin N → Y) :
    (dmcExtend N W x y).toReal = ∏ j : Fin N, (W (x j) (y j)).toReal := by
  rw [dmcExtend_apply, PMF.pi_apply, ENNReal.toReal_prod]

private lemma list_error_prob_bounds {Y Ω : Type*} [Fintype Y] [Fintype Ω]
    (W : DiscreteChannel (ZMod 2) Y) (μL : PMF Ω) {L N : ℕ}
    (X : Fin L → Ω → (Fin N → ZMod 2)) :
    let P : ℝ := ∑ y : Fin N → Y, (dmcExtend N W 0 y).toReal *
      ∑ ω : Ω, (μL ω).toReal *
        (if ∃ i : Fin L, dmcExtend N W 0 y ≤ dmcExtend N W (X i ω) y then (1 : ℝ) else 0)
    0 ≤ P ∧ P ≤ 1 := by
  refine ⟨Finset.sum_nonneg fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg
    fun ω _ ↦ mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)), ?_⟩
  calc ∑ y : Fin N → Y, (dmcExtend N W 0 y).toReal * ∑ ω : Ω, (μL ω).toReal *
          (if ∃ i : Fin L, dmcExtend N W 0 y ≤ dmcExtend N W (X i ω) y then (1 : ℝ) else 0)
      ≤ ∑ y : Fin N → Y, (dmcExtend N W 0 y).toReal * ∑ ω : Ω, (μL ω).toReal * 1 :=
        Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left
            (by split_ifs <;> norm_num) ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
    _ = 1 := by simp_rw [mul_one, μL.sum_toReal_eq_one, mul_one,
          (dmcExtend N W 0).sum_toReal_eq_one]

/-! ### 1. Gallager union-power inequality and list-error bounds -/

section GallagerListError

/-- Gallager's finite union-power bound for an arbitrary event family on a finite probability
space: `Pr(⋃_{i ∈ S} E_i) ≤ (∑_{i ∈ S} Pr(E_i)) ^ γ` for all `γ ∈ [0, 1]`. -/
theorem gallager_union_power_bound {α ι : Type*} [Fintype α] (μ : PMF α)
    (S : Finset ι) (E : ι → α → Prop) [∀ i, DecidablePred (E i)]
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    ∑ a : α, (μ a).toReal * (if ∃ i ∈ S, E i a then (1 : ℝ) else 0) ≤
      (∑ i ∈ S, ∑ a : α, (μ a).toReal * (if E i a then (1 : ℝ) else 0)) ^ γ := by
  let P : ℝ := ∑ a : α, (μ a).toReal * (if ∃ i ∈ S, E i a then (1 : ℝ) else 0)
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun a _ ↦
    mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)
  have hP1 : P ≤ 1 := by
    calc P ≤ ∑ a : α, (μ a).toReal * 1 := Finset.sum_le_sum fun a _ ↦
          mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) ENNReal.toReal_nonneg
      _ = 1 := by simp [PMF.sum_toReal_eq_one]
  rcases hγ0.eq_or_lt with rfl | hγ_pos
  · simpa [P] using hP1
  · have hP_le_rpow : P ≤ P ^ γ := by
      rcases hP0.eq_or_lt with h0 | hpos
      · rw [← h0, Real.zero_rpow hγ_pos.ne']
      · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos hP1 hγ1
    have hP_le_sum : P ≤ ∑ i ∈ S, ∑ a : α, (μ a).toReal * (if E i a then (1 : ℝ) else 0) := by
      calc P ≤ ∑ a : α, (μ a).toReal * ∑ i ∈ S, (if E i a then (1 : ℝ) else 0) := by
            refine Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            split_ifs with h
            · obtain ⟨i₀, hi₀S, hi₀E⟩ := h
              simpa [hi₀E] using Finset.single_le_sum (fun i _ ↦
                show (0 : ℝ) ≤ if E i a then 1 else 0 by split_ifs <;> norm_num) hi₀S
            · exact Finset.sum_nonneg fun i _ ↦ by split_ifs <;> norm_num
        _ = ∑ i ∈ S, ∑ a : α, (μ a).toReal * (if E i a then (1 : ℝ) else 0) := by
            simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    exact hP_le_rpow.trans (Real.rpow_le_rpow hP0 hP_le_sum hγ_pos.le)

/-- Power-subadditive union bound splitting a finite union across index blocks `S : Finset ι`:
`Pr(⋃_{i ∈ S} E_i) ≤ ∑_{i ∈ S} Pr(E_i) ^ γ` for `0 < γ ≤ 1`. -/
theorem gallager_union_power_sum_rpow {α ι : Type*} [Fintype α] (μ : PMF α)
    (S : Finset ι) (E : ι → α → Prop) [∀ i, DecidablePred (E i)]
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    ∑ a : α, (μ a).toReal * (if ∃ i ∈ S, E i a then (1 : ℝ) else 0) ≤
      ∑ i ∈ S, (∑ a : α, (μ a).toReal * (if E i a then (1 : ℝ) else 0)) ^ γ :=
  (gallager_union_power_bound μ S E hγ0.le hγ1).trans
    (InformationTheory.rpow_sum_le_sum_rpow S
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)) hγ0 hγ1)

private lemma gallager_list_error_pointwise {Y Ω : Type*} [Fintype Ω]
    (W : DiscreteChannel (ZMod 2) Y) (μL : PMF Ω) {L N : ℕ} (X : Fin L → Ω → (Fin N → ZMod 2))
    {C : ℝ} (hC : 0 ≤ C) (q : Fin N → ZMod 2 → ℝ) (hq : ∀ j x, 0 ≤ q j x)
    (hX : ∀ i x, (PMF.map (X i) μL x).toReal ≤ C * ∏ j : Fin N, q j (x j))
    {γ : ℝ} (hγ_pos : 0 < γ) (hγ1 : γ ≤ 1) (y : Fin N → Y) :
    (dmcExtend N W 0 y).toReal *
      ∑ ω : Ω, (μL ω).toReal *
        (if ∃ i : Fin L, dmcExtend N W 0 y ≤ dmcExtend N W (X i ω) y then (1 : ℝ) else 0) ≤
    ((L : ℝ) * C) ^ γ * ∏ j : Fin N, (W 0 (y j)).toReal ^ (1 / (1 + γ)) *
      (q j 0 * (W 0 (y j)).toReal ^ (1 / (1 + γ)) +
        q j 1 * (W 1 (y j)).toReal ^ (1 / (1 + γ))) ^ γ := by
  classical
  let s : ℝ := 1 / (1 + γ)
  have hs_pos : 0 < s := by positivity
  let base : Fin N → ℝ := fun j ↦
    q j 0 * (W 0 (y j)).toReal ^ s + q j 1 * (W 1 (y j)).toReal ^ s
  have hbase_nn : ∀ j, 0 ≤ base j := fun j ↦ add_nonneg
    (mul_nonneg (hq j 0) (Real.rpow_nonneg ENNReal.toReal_nonneg _))
    (mul_nonneg (hq j 1) (Real.rpow_nonneg ENNReal.toReal_nonneg _))
  rcases (ENNReal.toReal_nonneg (a := dmcExtend N W 0 y)).eq_or_lt with hp0 | hp0_pos
  · rw [← hp0, zero_mul]
    exact mul_nonneg (Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg L) hC) _)
      (Finset.prod_nonneg fun j _ ↦ mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
        (Real.rpow_nonneg (hbase_nn j) _))
  · have hw0_pos : ∀ j : Fin N, 0 < (W 0 (y j)).toReal := fun j ↦ by
      by_contra hle
      have h0 : (W 0 (y j)).toReal = 0 := le_antisymm (not_lt.mp hle) ENNReal.toReal_nonneg
      exact hp0_pos.ne'
        (by rw [toReal_dmcExtend_apply]; exact Finset.prod_eq_zero (Finset.mem_univ j) h0)
    let E : Fin L → Ω → Prop := fun i ω ↦ dmcExtend N W 0 y ≤ dmcExtend N W (X i ω) y
    have hP_union : (∑ ω : Ω, (μL ω).toReal * (if ∃ i : Fin L, E i ω then (1 : ℝ) else 0)) ≤
        (∑ i : Fin L, ∑ ω : Ω, (μL ω).toReal * (if E i ω then (1 : ℝ) else 0)) ^ γ := by
      convert gallager_union_power_bound μL Finset.univ E hγ_pos.le hγ1 using 2
      simp only [Finset.mem_univ, true_and]
    let ratio : Fin N → ℝ := fun j ↦ base j / (W 0 (y j)).toReal ^ s
    have hratio_nn : ∀ j, 0 ≤ ratio j := fun j ↦
      div_nonneg (hbase_nn j) (Real.rpow_nonneg (hw0_pos j).le _)
    have hMarkov : ∀ i : Fin L,
        (∑ ω : Ω, (μL ω).toReal * (if E i ω then (1 : ℝ) else 0)) ≤ C * ∏ j : Fin N, ratio j := by
      intro i
      have h1 : (∑ ω : Ω, (μL ω).toReal * (if E i ω then (1 : ℝ) else 0)) ≤
          ∑ ω : Ω, (μL ω).toReal *
            ((dmcExtend N W (X i ω) y).toReal / (dmcExtend N W 0 y).toReal) ^ s := by
        refine Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        split_ifs with hle
        · exact Real.one_le_rpow ((one_le_div hp0_pos).mpr
            (ENNReal.toReal_mono (PMF.apply_ne_top _ _) hle)) hs_pos.le
        · exact Real.rpow_nonneg (div_nonneg ENNReal.toReal_nonneg hp0_pos.le) _
      rw [← sum_toReal_pmf_map_mul μL (X i) (fun x ↦
        ((dmcExtend N W x y).toReal / (dmcExtend N W 0 y).toReal) ^ s)] at h1
      refine h1.trans ((Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_right (hX i x)
        (Real.rpow_nonneg (div_nonneg ENNReal.toReal_nonneg hp0_pos.le) _)).trans_eq ?_)
      have hterm : ∀ x : Fin N → ZMod 2, (C * ∏ j : Fin N, q j (x j)) *
            ((dmcExtend N W x y).toReal / (dmcExtend N W 0 y).toReal) ^ s =
          C * ∏ j : Fin N, q j (x j) * (W (x j) (y j)).toReal ^ s / (W 0 (y j)).toReal ^ s := by
        intro x
        simp_rw [toReal_dmcExtend_apply, Pi.zero_apply]
        rw [← Finset.prod_div_distrib, finset_prod_rpow Finset.univ (fun j _ ↦
          div_nonneg ENNReal.toReal_nonneg (hw0_pos j).le)]
        simp_rw [Real.div_rpow ENNReal.toReal_nonneg (hw0_pos _).le, mul_assoc,
          ← Finset.prod_mul_distrib]
        congr 1; refine Finset.prod_congr rfl fun j _ ↦ by ring
      simp_rw [hterm, ← Finset.mul_sum]
      congr 1
      rw [← Fintype.prod_sum (fun j xj ↦
        q j xj * (W xj (y j)).toReal ^ s / (W 0 (y j)).toReal ^ s)]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [sum_zmod2]; dsimp [ratio, base]; ring
    have hsum_nn : 0 ≤ ∑ i : Fin L, ∑ ω : Ω, (μL ω).toReal * (if E i ω then (1 : ℝ) else 0) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)
    have hsum_i : (∑ i : Fin L, ∑ ω : Ω, (μL ω).toReal * (if E i ω then (1 : ℝ) else 0)) ≤
        ((L : ℝ) * C) * ∏ j : Fin N, ratio j := by
      calc (∑ i : Fin L, ∑ ω : Ω, (μL ω).toReal * (if E i ω then (1 : ℝ) else 0))
          ≤ ∑ _i : Fin L, C * ∏ j : Fin N, ratio j := Finset.sum_le_sum fun i _ ↦ hMarkov i
        _ = ((L : ℝ) * C) * ∏ j : Fin N, ratio j := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_assoc]
    have hrpow : (∑ i : Fin L, ∑ ω : Ω, (μL ω).toReal * (if E i ω then (1 : ℝ) else 0)) ^ γ ≤
        ((L : ℝ) * C) ^ γ * ∏ j : Fin N, base j ^ γ / ((W 0 (y j)).toReal ^ s) ^ γ := by
      calc (∑ i : Fin L, _) ^ γ
          ≤ (((L : ℝ) * C) * ∏ j : Fin N, ratio j) ^ γ :=
            Real.rpow_le_rpow hsum_nn hsum_i hγ_pos.le
        _ = ((L : ℝ) * C) ^ γ * (∏ j : Fin N, ratio j) ^ γ :=
            Real.mul_rpow (mul_nonneg (Nat.cast_nonneg L) hC)
              (Finset.prod_nonneg fun j _ ↦ hratio_nn j)
        _ = ((L : ℝ) * C) ^ γ * ∏ j : Fin N, base j ^ γ / ((W 0 (y j)).toReal ^ s) ^ γ := by
            congr 1; rw [finset_prod_rpow Finset.univ (fun j _ ↦ hratio_nn j)]
            exact Finset.prod_congr rfl fun j _ ↦
              Real.div_rpow (hbase_nn j) (Real.rpow_nonneg (hw0_pos j).le _) γ
    calc (dmcExtend N W 0 y).toReal *
          ∑ ω : Ω, (μL ω).toReal * (if ∃ i : Fin L, E i ω then (1 : ℝ) else 0)
        ≤ (dmcExtend N W 0 y).toReal *
            (((L : ℝ) * C) ^ γ * ∏ j : Fin N, base j ^ γ / ((W 0 (y j)).toReal ^ s) ^ γ) :=
          mul_le_mul_of_nonneg_left (hP_union.trans hrpow) hp0_pos.le
      _ = ((L : ℝ) * C) ^ γ * ∏ j : Fin N, (W 0 (y j)).toReal ^ s * base j ^ γ := by
          simp_rw [toReal_dmcExtend_apply, Pi.zero_apply]
          rw [mul_left_comm, ← Finset.prod_mul_distrib]
          congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
          have h1s : 1 - s * γ = s := by
            have hne : (1 : ℝ) + γ ≠ 0 := by positivity
            dsimp [s]; field_simp; ring
          have hpow : (W 0 (y j)).toReal / ((W 0 (y j)).toReal ^ s) ^ γ =
              (W 0 (y j)).toReal ^ s := by
            rw [← Real.rpow_mul (hw0_pos j).le]
            nth_rw 1 [← Real.rpow_one (W 0 (y j)).toReal]
            rw [← Real.rpow_sub (hw0_pos j), h1s]
          calc (W 0 (y j)).toReal * (base j ^ γ / ((W 0 (y j)).toReal ^ s) ^ γ)
              = ((W 0 (y j)).toReal / ((W 0 (y j)).toReal ^ s) ^ γ) * base j ^ γ := by ring
            _ = (W 0 (y j)).toReal ^ s * base j ^ γ := by rw [hpow]

/-- General single-letter Gallager list-error bound for any possibly correlated random list `X`
whose per-entry marginal distribution `(PMF.map (X i) μL x).toReal` is bounded above by
`C * ∏ j, q j (x j)`. -/
theorem gallager_list_error_le_of_upper_bound {Y Ω : Type*} [Fintype Y] [Fintype Ω]
    (W : DiscreteChannel (ZMod 2) Y) (μL : PMF Ω) {L N : ℕ}
    (X : Fin L → Ω → (Fin N → ZMod 2)) {C : ℝ} (hC : 0 ≤ C)
    (q : Fin N → ZMod 2 → ℝ) (hq : ∀ j x, 0 ≤ q j x)
    (hX : ∀ i x, (PMF.map (X i) μL x).toReal ≤ C * ∏ j : Fin N, q j (x j))
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    ∑ y : Fin N → Y, (dmcExtend N W 0 y).toReal *
      ∑ ω : Ω, (μL ω).toReal *
        (if ∃ i : Fin L, dmcExtend N W 0 y ≤ dmcExtend N W (X i ω) y then (1 : ℝ) else 0) ≤
    ((L : ℝ) * C) ^ γ * ∏ j : Fin N, ∑ yj : Y,
      (W 0 yj).toReal ^ (1 / (1 + γ)) *
        (q j 0 * (W 0 yj).toReal ^ (1 / (1 + γ)) +
          q j 1 * (W 1 yj).toReal ^ (1 / (1 + γ))) ^ γ := by
  rcases hγ0.eq_or_lt with rfl | hγ_pos
  · simp only [Real.rpow_zero, add_zero, div_one, Real.rpow_one, mul_one,
      PMF.sum_toReal_eq_one, Finset.prod_const_one]
    exact (list_error_prob_bounds W μL X).2
  · calc ∑ y : Fin N → Y, (dmcExtend N W 0 y).toReal * ∑ ω : Ω, (μL ω).toReal *
            (if ∃ i : Fin L, dmcExtend N W 0 y ≤ dmcExtend N W (X i ω) y then (1 : ℝ) else 0)
        ≤ ∑ y : Fin N → Y, ((L : ℝ) * C) ^ γ * ∏ j : Fin N,
            (W 0 (y j)).toReal ^ (1 / (1 + γ)) *
              (q j 0 * (W 0 (y j)).toReal ^ (1 / (1 + γ)) +
                q j 1 * (W 1 (y j)).toReal ^ (1 / (1 + γ))) ^ γ :=
          Finset.sum_le_sum fun y _ ↦
            gallager_list_error_pointwise W μL X hC q hq hX hγ_pos hγ1 y
      _ = ((L : ℝ) * C) ^ γ * ∏ j : Fin N, ∑ yj : Y, (W 0 yj).toReal ^ (1 / (1 + γ)) *
            (q j 0 * (W 0 yj).toReal ^ (1 / (1 + γ)) +
              q j 1 * (W 1 yj).toReal ^ (1 / (1 + γ))) ^ γ := by
          rw [← Finset.mul_sum, Fintype.prod_sum]

/-- Fixed-`γ` Gallager list-error bound for Bernoulli(`p`) list marginals. -/
theorem gallager_list_error_bernoulli_le_of_gamma {Y Ω : Type*} [Fintype Y] [Fintype Ω]
    (W : DiscreteChannel (ZMod 2) Y) (μL : PMF Ω) {L N : ℕ}
    (X : Fin L → Ω → (Fin N → ZMod 2)) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hX : ∀ i x, (PMF.map (X i) μL x).toReal ≤
      (PMF.pi (fun _ : Fin N ↦ bernoulliPMF p hp0 hp1) x).toReal)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    ∑ y : Fin N → Y, (dmcExtend N W 0 y).toReal *
      ∑ ω : Ω, (μL ω).toReal *
        (if ∃ i : Fin L, dmcExtend N W 0 y ≤ dmcExtend N W (X i ω) y then (1 : ℝ) else 0) ≤
    (L : ℝ) ^ γ * (partialGallagerBase W p γ) ^ N := by
  let q : Fin N → ZMod 2 → ℝ := fun _ b ↦ (bernoulliPMF p hp0 hp1 b).toReal
  have hX' : ∀ i x, (PMF.map (X i) μL x).toReal ≤ 1 * ∏ j : Fin N, q j (x j) := fun i x ↦ by
    have hpi : (PMF.pi (fun _ : Fin N ↦ bernoulliPMF p hp0 hp1) x).toReal =
        ∏ j : Fin N, q j (x j) := by rw [PMF.pi_apply, ENNReal.toReal_prod]
    rw [one_mul, ← hpi]; exact hX i x
  have hbound := gallager_list_error_le_of_upper_bound W μL X zero_le_one q
    (fun _ _ ↦ ENNReal.toReal_nonneg) hX' hγ0 hγ1
  have hne : (1 : ZMod 2) ≠ 0 := by decide
  have hterm : ∀ j : Fin N, (∑ yj : Y, (W 0 yj).toReal ^ (1 / (1 + γ)) *
        (q j 0 * (W 0 yj).toReal ^ (1 / (1 + γ)) +
          q j 1 * (W 1 yj).toReal ^ (1 / (1 + γ))) ^ γ) = partialGallagerBase W p γ := fun j ↦ by
    rw [partialGallagerBase_def]
    refine Finset.sum_congr rfl fun yj _ ↦ ?_
    dsimp [q]; rw [toReal_bernoulliPMF_apply, toReal_bernoulliPMF_apply]
    simp [hne]
  rw [mul_one, Finset.prod_congr rfl fun j _ ↦ hterm j, Finset.prod_const,
    Finset.card_fin] at hbound
  exact hbound

private lemma rpow_neg_mul_gallager_of_base_le {Y : Type*} [Fintype Y]
    (W : DiscreteChannel (ZMod 2) Y) (p R γ : ℝ) {N : ℕ} {P A : ℝ}
    (hP : P ≤ A ^ γ * (partialGallagerBase W p γ) ^ N)
    (hA0 : 0 ≤ A) (hA : A ≤ (2 : ℝ) ^ ((N : ℝ) * R)) (hγ0 : 0 ≤ γ)
    (hBase0 : 0 ≤ partialGallagerBase W p γ) :
    P ≤ (2 : ℝ) ^ (-(N : ℝ) * (partialGallagerE₀ W p γ - γ * R)) := by
  rcases hBase0.eq_or_lt with h0 | hbase_pos
  · by_cases hN : N = 0
    · subst hN
      have hA' : A ^ γ ≤ 1 := by
        calc A ^ γ ≤ ((2 : ℝ) ^ (((0 : ℕ) : ℝ) * R)) ^ γ := Real.rpow_le_rpow hA0 hA hγ0
          _ = 1 := by simp
      simpa [← h0] using hP.trans (by simpa using hA')
    · rw [← h0, zero_pow hN, mul_zero] at hP
      exact hP.trans (Real.rpow_nonneg zero_le_two _)
  · have hbase_eq : partialGallagerBase W p γ = (2 : ℝ) ^ (-partialGallagerE₀ W p γ) := by
      rw [partialGallagerE₀_def, neg_neg, Real.rpow_logb zero_lt_two (by norm_num) hbase_pos]
    have hpow_N : (partialGallagerBase W p γ) ^ N =
        (2 : ℝ) ^ (-(N : ℝ) * partialGallagerE₀ W p γ) := by
      rw [hbase_eq, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; congr 1; ring
    have hA_rpow : A ^ γ ≤ (2 : ℝ) ^ ((N : ℝ) * (γ * R)) := by
      calc A ^ γ ≤ ((2 : ℝ) ^ ((N : ℝ) * R)) ^ γ := Real.rpow_le_rpow hA0 hA hγ0
        _ = (2 : ℝ) ^ ((N : ℝ) * (γ * R)) := by rw [← Real.rpow_mul zero_le_two]; congr 1; ring
    calc P ≤ A ^ γ * (partialGallagerBase W p γ) ^ N := hP
      _ ≤ (2 : ℝ) ^ ((N : ℝ) * (γ * R)) * (2 : ℝ) ^ (-(N : ℝ) * partialGallagerE₀ W p γ) :=
          mul_le_mul hA_rpow hpow_N.le (pow_nonneg hBase0 N) (Real.rpow_nonneg zero_le_two _)
      _ = (2 : ℝ) ^ (-(N : ℝ) * (partialGallagerE₀ W p γ - γ * R)) := by
          rw [← Real.rpow_add zero_lt_two]; congr 1; ring

private lemma rpow_neg_sSup_of_forall_gamma {P : ℝ} (N : ℕ) (hP0 : 0 ≤ P) (hP1 : P ≤ 1)
    {g : ℝ → ℝ} (hg : ∀ γ ∈ Set.Icc (0 : ℝ) 1, P ≤ (2 : ℝ) ^ (-(N : ℝ) * g γ)) :
    P ≤ (2 : ℝ) ^ (-(N : ℝ) * sSup (g '' Set.Icc (0 : ℝ) 1)) := by
  rcases hP0.eq_or_lt with rfl | hP_pos
  · exact Real.rpow_nonneg zero_le_two _
  · by_cases hN : N = 0
    · subst hN; simpa using hP1
    · have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
      have hsup : sSup (g '' Set.Icc (0 : ℝ) 1) ≤ -Real.logb 2 P / (N : ℝ) := by
        refine csSup_le ⟨g 0, 0, Set.left_mem_Icc.mpr zero_le_one, rfl⟩ ?_
        rintro _ ⟨γ, hγ, rfl⟩
        have h1 := (Real.logb_le_iff_le_rpow one_lt_two hP_pos).mpr (hg γ hγ)
        rw [le_div_iff₀ hN_pos, mul_comm]; linarith
      have hlog : Real.logb 2 P ≤ -(N : ℝ) * sSup (g '' Set.Icc (0 : ℝ) 1) := by
        linarith [(le_div_iff₀' hN_pos).mp hsup]
      exact (Real.logb_le_iff_le_rpow one_lt_two hP_pos).mp hlog

/-- Partial error exponent bound for a list whose entries have Bernoulli(`p`) marginals and
size `L ≤ 2 ^ (N * R)`. -/
theorem gallager_list_error_bernoulli_le {Y Ω : Type*} [Fintype Y] [Fintype Ω]
    (W : DiscreteChannel (ZMod 2) Y) (μL : PMF Ω) {L N : ℕ}
    (X : Fin L → Ω → (Fin N → ZMod 2)) (p R : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hL : (L : ℝ) ≤ (2 : ℝ) ^ ((N : ℝ) * R))
    (hX : ∀ i x, (PMF.map (X i) μL x).toReal ≤
      (PMF.pi (fun _ : Fin N ↦ bernoulliPMF p hp0 hp1) x).toReal) :
    ∑ y : Fin N → Y, (dmcExtend N W 0 y).toReal *
      ∑ ω : Ω, (μL ω).toReal *
        (if ∃ i : Fin L, dmcExtend N W 0 y ≤ dmcExtend N W (X i ω) y then (1 : ℝ) else 0) ≤
    (2 : ℝ) ^ (-(N : ℝ) * partialErrorExponent W p R) := by
  obtain ⟨hP0, hP1⟩ := list_error_prob_bounds W μL X
  rw [partialErrorExponent_def]
  refine rpow_neg_sSup_of_forall_gamma N hP0 hP1 fun γ ⟨hγ0, hγ1⟩ ↦ ?_
  have hbase0 : 0 ≤ partialGallagerBase W p γ := by
    rw [partialGallagerBase_def]
    exact Finset.sum_nonneg fun y _ ↦ mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
      (Real.rpow_nonneg (add_nonneg
        (mul_nonneg (sub_nonneg.mpr hp1) (Real.rpow_nonneg ENNReal.toReal_nonneg _))
        (mul_nonneg hp0 (Real.rpow_nonneg ENNReal.toReal_nonneg _))) _)
  exact rpow_neg_mul_gallager_of_base_le W p R γ
    (gallager_list_error_bernoulli_le_of_gamma W μL X p hp0 hp1 hX hγ0 hγ1)
    (Nat.cast_nonneg L) hL hγ0 hbase0

/-- Exact-rate `R = log₂ L / N` specialization of `gallager_list_error_bernoulli_le`. -/
theorem gallager_list_error_bernoulli_le_exact {Y Ω : Type*} [Fintype Y] [Fintype Ω]
    (W : DiscreteChannel (ZMod 2) Y) (μL : PMF Ω) {L N : ℕ}
    (hL : 0 < L) (hN : 0 < N) (X : Fin L → Ω → (Fin N → ZMod 2))
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hX : ∀ i x, (PMF.map (X i) μL x).toReal ≤
      (PMF.pi (fun _ : Fin N ↦ bernoulliPMF p hp0 hp1) x).toReal) :
    ∑ y : Fin N → Y, (dmcExtend N W 0 y).toReal *
      ∑ ω : Ω, (μL ω).toReal *
        (if ∃ i : Fin L, dmcExtend N W 0 y ≤ dmcExtend N W (X i ω) y then (1 : ℝ) else 0) ≤
    (2 : ℝ) ^ (-(N : ℝ) * partialErrorExponent W p (Real.logb 2 L / N)) := by
  have hLeq : (L : ℝ) ≤ (2 : ℝ) ^ ((N : ℝ) * (Real.logb 2 L / N)) := by
    rw [mul_div_cancel₀ _ (Nat.cast_pos.mpr hN).ne',
      Real.rpow_logb zero_lt_two (by norm_num) (Nat.cast_pos.mpr hL)]
  exact gallager_list_error_bernoulli_le W μL X p (Real.logb 2 L / N) hp0 hp1 hLeq hX

private lemma partialGallagerBase_uniform_upper {Y : Type*} [Fintype Y]
    (W : DiscreteChannel (ZMod 2) Y) {η γ : ℝ} (hη : 0 ≤ η) :
    (∑ yj : Y, (W 0 yj).toReal ^ (1 / (1 + γ)) *
      ((1 / 2 : ℝ) * (1 + η) * (W 0 yj).toReal ^ (1 / (1 + γ)) +
        (1 / 2 : ℝ) * (1 + η) * (W 1 yj).toReal ^ (1 / (1 + γ))) ^ γ) =
      (1 + η) ^ γ * partialGallagerBase W (1 / 2) γ := by
  rw [partialGallagerBase_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun yj _ ↦ ?_
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hnn : 0 ≤ (1 / 2 : ℝ) * (W 0 yj).toReal ^ (1 / (1 + γ)) +
      (1 / 2 : ℝ) * (W 1 yj).toReal ^ (1 / (1 + γ)) := by positivity
  have hfac : (1 / 2 : ℝ) * (1 + η) * (W 0 yj).toReal ^ (1 / (1 + γ)) +
      (1 / 2 : ℝ) * (1 + η) * (W 1 yj).toReal ^ (1 / (1 + γ)) =
      (1 + η) * ((1 / 2 : ℝ) * (W 0 yj).toReal ^ (1 / (1 + γ)) +
        (1 / 2 : ℝ) * (W 1 yj).toReal ^ (1 / (1 + γ))) := by ring
  rw [hhalf, hfac, Real.mul_rpow (by linarith) hnn]
  ring

/-- Fixed-`γ` Gallager list-error bound under uniform per-word probability upper bound
`((1 / 2) * (1 + η)) ^ N`. -/
theorem gallager_list_error_uniform_upper_le_of_gamma {Y Ω : Type*} [Fintype Y] [Fintype Ω]
    (W : DiscreteChannel (ZMod 2) Y) (μL : PMF Ω) {L N : ℕ}
    (X : Fin L → Ω → (Fin N → ZMod 2)) {η : ℝ} (hη : 0 ≤ η)
    (hX : ∀ i x, (PMF.map (X i) μL x).toReal ≤ ((1 / 2 : ℝ) * (1 + η)) ^ N)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    ∑ y : Fin N → Y, (dmcExtend N W 0 y).toReal *
      ∑ ω : Ω, (μL ω).toReal *
        (if ∃ i : Fin L, dmcExtend N W 0 y ≤ dmcExtend N W (X i ω) y then (1 : ℝ) else 0) ≤
    ((L : ℝ) * (1 + η) ^ N) ^ γ * (partialGallagerBase W (1 / 2) γ) ^ N := by
  let q : Fin N → ZMod 2 → ℝ := fun _ _ ↦ (1 / 2 : ℝ) * (1 + η)
  have hX' : ∀ i x, (PMF.map (X i) μL x).toReal ≤ 1 * ∏ j : Fin N, q j (x j) := fun i x ↦ by
    simpa [q, Finset.prod_const, Finset.card_fin] using hX i x
  have hbound := gallager_list_error_le_of_upper_bound W μL X zero_le_one q
    (fun _ _ ↦ by positivity) hX' hγ0 hγ1
  have hterm : ∀ j : Fin N, (∑ yj : Y, (W 0 yj).toReal ^ (1 / (1 + γ)) *
        (q j 0 * (W 0 yj).toReal ^ (1 / (1 + γ)) +
          q j 1 * (W 1 yj).toReal ^ (1 / (1 + γ))) ^ γ) =
      (1 + η) ^ γ * partialGallagerBase W (1 / 2) γ := fun _ ↦
    partialGallagerBase_uniform_upper W hη
  refine hbound.trans_eq ?_
  simp_rw [hterm, Finset.prod_const, Finset.card_fin, mul_pow, mul_one]
  rw [Real.mul_rpow (Nat.cast_nonneg L) (pow_nonneg (by linarith) N),
    ← Real.rpow_natCast (1 + η) N, ← Real.rpow_mul (by linarith), mul_comm (N : ℝ) γ,
    Real.rpow_mul (by linarith), Real.rpow_natCast]
  ring

/-- Partial error exponent bound under uniform per-word upper bound `((1 / 2) * (1 + η)) ^ N` and
list-size condition `L * (1 + η) ^ N ≤ 2 ^ (N * R)`. -/
theorem gallager_list_error_uniform_upper_le {Y Ω : Type*} [Fintype Y] [Fintype Ω]
    (W : DiscreteChannel (ZMod 2) Y) (μL : PMF Ω) {L N : ℕ}
    (X : Fin L → Ω → (Fin N → ZMod 2)) {η R : ℝ} (hη : 0 ≤ η)
    (hL : (L : ℝ) * (1 + η) ^ N ≤ (2 : ℝ) ^ ((N : ℝ) * R))
    (hX : ∀ i x, (PMF.map (X i) μL x).toReal ≤ ((1 / 2 : ℝ) * (1 + η)) ^ N) :
    ∑ y : Fin N → Y, (dmcExtend N W 0 y).toReal *
      ∑ ω : Ω, (μL ω).toReal *
        (if ∃ i : Fin L, dmcExtend N W 0 y ≤ dmcExtend N W (X i ω) y then (1 : ℝ) else 0) ≤
    (2 : ℝ) ^ (-(N : ℝ) * partialErrorExponent W (1 / 2) R) := by
  obtain ⟨hP0, hP1⟩ := list_error_prob_bounds W μL X
  rw [partialErrorExponent_def]
  refine rpow_neg_sSup_of_forall_gamma N hP0 hP1 fun γ ⟨hγ0, hγ1⟩ ↦ ?_
  have hbase0 : 0 ≤ partialGallagerBase W (1 / 2) γ := by
    rw [partialGallagerBase_def]
    exact Finset.sum_nonneg fun y _ ↦ mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
      (Real.rpow_nonneg (add_nonneg
        (mul_nonneg (sub_nonneg.mpr (by norm_num)) (Real.rpow_nonneg ENNReal.toReal_nonneg _))
        (mul_nonneg (by norm_num) (Real.rpow_nonneg ENNReal.toReal_nonneg _))) _)
  exact rpow_neg_mul_gallager_of_base_le W (1 / 2) R γ
    (gallager_list_error_uniform_upper_le_of_gamma W μL X hη hX hγ0 hγ1)
    (mul_nonneg (Nat.cast_nonneg L) (pow_nonneg (by linarith) N)) hL hγ0 hbase0

/-- General segmented Gallager list-error bound across `m + 1` blocks of length `r`. -/
theorem gallager_list_error_segment_le {Y Ω : Type*} [Fintype Y] [Fintype Ω]
    (W : DiscreteChannel (ZMod 2) Y) (μL : PMF Ω) {L m r : ℕ}
    (X : Fin L → Ω → (Fin ((m + 1) * r) → ZMod 2))
    {C : ℝ} (hC : 0 ≤ C) (qSeg : Fin (m + 1) → ZMod 2 → ℝ) (hq : ∀ j x, 0 ≤ qSeg j x)
    (hX : ∀ i x, (PMF.map (X i) μL x).toReal ≤
      C * ∏ j : Fin (m + 1), ∏ a : Fin r, qSeg j (subblockSplit x j a))
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    ∑ y : Fin ((m + 1) * r) → Y, (dmcExtend ((m + 1) * r) W 0 y).toReal *
      ∑ ω : Ω, (μL ω).toReal *
        (if ∃ i : Fin L,
            dmcExtend ((m + 1) * r) W 0 y ≤ dmcExtend ((m + 1) * r) W (X i ω) y
          then (1 : ℝ) else 0) ≤
    ((L : ℝ) * C) ^ γ * ∏ j : Fin (m + 1),
      (∑ yj : Y, (W 0 yj).toReal ^ (1 / (1 + γ)) *
        (qSeg j 0 * (W 0 yj).toReal ^ (1 / (1 + γ)) +
          qSeg j 1 * (W 1 yj).toReal ^ (1 / (1 + γ))) ^ γ) ^ r := by
  let q : Fin ((m + 1) * r) → ZMod 2 → ℝ := fun idx ↦ qSeg (finProdFinEquiv.symm idx).1
  let e := finProdFinEquiv (m := m + 1) (n := r)
  have hX' : ∀ i x, (PMF.map (X i) μL x).toReal ≤
      C * ∏ idx : Fin ((m + 1) * r), q idx (x idx) := fun i x ↦ by
    have hprod : (∏ idx : Fin ((m + 1) * r), q idx (x idx)) =
        ∏ j : Fin (m + 1), ∏ a : Fin r, qSeg j (subblockSplit x j a) := by
      rw [← Equiv.prod_comp e (fun idx : Fin ((m + 1) * r) ↦ q idx (x idx)),
        Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun a _ ↦ ?_
      dsimp [q, e]; rw [finProdFinEquiv.symm_apply_apply, subblockSplit_apply]
    rw [hprod]; exact hX i x
  have hbound := gallager_list_error_le_of_upper_bound W μL X hC q (fun _ b ↦ hq _ b) hX' hγ0 hγ1
  have hprod_rhs :
      (∏ idx : Fin ((m + 1) * r), ∑ yj : Y, (W 0 yj).toReal ^ (1 / (1 + γ)) *
        (q idx 0 * (W 0 yj).toReal ^ (1 / (1 + γ)) +
          q idx 1 * (W 1 yj).toReal ^ (1 / (1 + γ))) ^ γ) =
      ∏ j : Fin (m + 1), (∑ yj : Y, (W 0 yj).toReal ^ (1 / (1 + γ)) *
        (qSeg j 0 * (W 0 yj).toReal ^ (1 / (1 + γ)) +
          qSeg j 1 * (W 1 yj).toReal ^ (1 / (1 + γ))) ^ γ) ^ r := by
    rw [← Equiv.prod_comp e (fun idx : Fin ((m + 1) * r) ↦ ∑ yj : Y,
        (W 0 yj).toReal ^ (1 / (1 + γ)) *
          (q idx 0 * (W 0 yj).toReal ^ (1 / (1 + γ)) +
            q idx 1 * (W 1 yj).toReal ^ (1 / (1 + γ))) ^ γ), Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    dsimp [q, e]; simp_rw [finProdFinEquiv.symm_apply_apply]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hprod_rhs] at hbound
  exact hbound

/-- Segmented Gallager list-error bound for blockwise Bernoulli(`ρ j`) segment distributions. -/
theorem gallager_list_error_segment_bernoulli_le {Y Ω : Type*} [Fintype Y] [Fintype Ω]
    (W : DiscreteChannel (ZMod 2) Y) (μL : PMF Ω) {L m r : ℕ}
    (X : Fin L → Ω → (Fin ((m + 1) * r) → ZMod 2)) {C : ℝ} (hC : 0 ≤ C)
    (ρ : Fin (m + 1) → ℝ) (hρ0 : ∀ j, 0 ≤ ρ j) (hρ1 : ∀ j, ρ j ≤ 1)
    (hX : ∀ i x, (PMF.map (X i) μL x).toReal ≤
      C * ∏ j : Fin (m + 1), ∏ a : Fin r,
        (bernoulliPMF (ρ j) (hρ0 j) (hρ1 j) (subblockSplit x j a)).toReal)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    ∑ y : Fin ((m + 1) * r) → Y, (dmcExtend ((m + 1) * r) W 0 y).toReal *
      ∑ ω : Ω, (μL ω).toReal *
        (if ∃ i : Fin L,
            dmcExtend ((m + 1) * r) W 0 y ≤ dmcExtend ((m + 1) * r) W (X i ω) y
          then (1 : ℝ) else 0) ≤
    ((L : ℝ) * C) ^ γ * ∏ j : Fin (m + 1), (partialGallagerBase W (ρ j) γ) ^ r := by
  let qSeg : Fin (m + 1) → ZMod 2 → ℝ := fun j b ↦ (bernoulliPMF (ρ j) (hρ0 j) (hρ1 j) b).toReal
  have hbound := gallager_list_error_segment_le W μL X hC qSeg
    (fun _ _ ↦ ENNReal.toReal_nonneg) hX hγ0 hγ1
  have hne : (1 : ZMod 2) ≠ 0 := by decide
  have hterm : ∀ j : Fin (m + 1), (∑ yj : Y, (W 0 yj).toReal ^ (1 / (1 + γ)) *
        (qSeg j 0 * (W 0 yj).toReal ^ (1 / (1 + γ)) +
          qSeg j 1 * (W 1 yj).toReal ^ (1 / (1 + γ))) ^ γ) = partialGallagerBase W (ρ j) γ :=
    fun j ↦ by
      rw [partialGallagerBase_def]
      refine Finset.sum_congr rfl fun yj _ ↦ ?_
      dsimp [qSeg]; rw [toReal_bernoulliPMF_apply, toReal_bernoulliPMF_apply]
      simp [hne]
  rw [Finset.prod_congr rfl fun j _ ↦ congrArg (· ^ r) (hterm j)] at hbound
  exact hbound

end GallagerListError

/-! ### 2. Analytic properties of `partialGallagerBase`, `E_0(p, γ)`, and `E(p, R)` -/

section AnalyticProperties

variable {Y : Type*} [Fintype Y]

/-- Nonnegativity of `partialGallagerBase W p γ` for `p ∈ [0, 1]` and `γ ≥ 0`. -/
theorem partialGallagerBase_nonneg (W : DiscreteChannel (ZMod 2) Y) {p γ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (_hγ : 0 ≤ γ) :
    0 ≤ partialGallagerBase W p γ := by
  rw [partialGallagerBase_def]
  exact Finset.sum_nonneg fun y _ ↦ mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
    (Real.rpow_nonneg (add_nonneg
      (mul_nonneg (sub_nonneg.mpr hp1) (Real.rpow_nonneg ENNReal.toReal_nonneg _))
      (mul_nonneg hp0 (Real.rpow_nonneg ENNReal.toReal_nonneg _))) _)

/-- Strict positivity of `partialGallagerBase W p γ` for `p ∈ [0, 1)` and `γ ∈ [0, 1]`. -/
theorem partialGallagerBase_pos (W : DiscreteChannel (ZMod 2) Y) {p γ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1) (_hγ0 : 0 ≤ γ) (_hγ1 : γ ≤ 1) :
    0 < partialGallagerBase W p γ := by
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : Y, 0 < (W 0 y₀).toReal := by
    by_contra h; push Not at h
    have h0 : ∑ y : Y, (W 0 y).toReal = 0 :=
      Finset.sum_eq_zero fun y _ ↦ le_antisymm (h y) ENNReal.toReal_nonneg
    linarith [(W 0).sum_toReal_eq_one]
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hy₀_pos : 0 < (W 0 y₀).toReal ^ (1 / (1 + γ)) *
      ((1 - p) * (W 0 y₀).toReal ^ (1 / (1 + γ)) +
        p * (W 1 y₀).toReal ^ (1 / (1 + γ))) ^ γ := by
    have ha := Real.rpow_pos_of_pos hy₀ (1 / (1 + γ))
    have hb : 0 ≤ p * (W 1 y₀).toReal ^ (1 / (1 + γ)) :=
      mul_nonneg hp0 (Real.rpow_nonneg ENNReal.toReal_nonneg _)
    exact mul_pos ha (Real.rpow_pos_of_pos (by linarith [mul_pos h1p ha]) _)
  rw [partialGallagerBase_def]
  exact lt_of_lt_of_le hy₀_pos (Finset.single_le_sum
    (f := fun y ↦ (W 0 y).toReal ^ (1 / (1 + γ)) *
      ((1 - p) * (W 0 y).toReal ^ (1 / (1 + γ)) +
        p * (W 1 y).toReal ^ (1 / (1 + γ))) ^ γ)
    (fun y _ ↦ mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) (Real.rpow_nonneg
      (add_nonneg (mul_nonneg h1p.le (Real.rpow_nonneg ENNReal.toReal_nonneg _))
        (mul_nonneg hp0 (Real.rpow_nonneg ENNReal.toReal_nonneg _))) _))
    (Finset.mem_univ y₀))

/-- At `γ = 0`, `partialGallagerBase W p 0 = 1`. -/
@[simp] theorem partialGallagerBase_zero_gamma (W : DiscreteChannel (ZMod 2) Y) (p : ℝ) :
    partialGallagerBase W p 0 = 1 := by
  simp [partialGallagerBase_def, (W 0).sum_toReal_eq_one]

/-- At `p = 0`, `partialGallagerBase W 0 γ = 1` for every `γ ≥ 0`. -/
theorem partialGallagerBase_zero_p (W : DiscreteChannel (ZMod 2) Y) {γ : ℝ} (hγ : 0 ≤ γ) :
    partialGallagerBase W 0 γ = 1 := by
  rw [partialGallagerBase_def]
  have hterm : ∀ y : Y, (W 0 y).toReal ^ (1 / (1 + γ)) *
        ((1 - 0) * (W 0 y).toReal ^ (1 / (1 + γ)) +
          0 * (W 1 y).toReal ^ (1 / (1 + γ))) ^ γ = (W 0 y).toReal := fun y ↦ by
    simp only [sub_zero, one_mul, zero_mul, add_zero]
    rw [← Real.rpow_mul ENNReal.toReal_nonneg]
    rcases hγ.eq_or_lt with rfl | hγ_pos
    · simp
    · rcases (ENNReal.toReal_nonneg (a := W 0 y)).eq_or_lt with hy0 | hy_pos
      · rw [← hy0, Real.zero_rpow (by positivity), zero_mul]
      · rw [← Real.rpow_add hy_pos]
        have hexp : 1 / (1 + γ) + 1 / (1 + γ) * γ = 1 := by
          have hne : (1 : ℝ) + γ ≠ 0 := by positivity
          field_simp
        rw [hexp, Real.rpow_one]
  simp_rw [hterm, (W 0).sum_toReal_eq_one]

/-- Upper bound `partialGallagerBase W p γ ≤ 1` for all `p ∈ [0, 1]` and `γ ∈ [0, 1]`. -/
theorem partialGallagerBase_le_one (W : DiscreteChannel (ZMod 2) Y) {p γ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ0 : 0 ≤ γ) (_hγ1 : γ ≤ 1) :
    partialGallagerBase W p γ ≤ 1 := by
  rcases hγ0.eq_or_lt with rfl | hγ_pos
  · simp
  · let s : ℝ := 1 / (1 + γ)
    have hne : (1 : ℝ) + γ ≠ 0 := by positivity
    have hw_sum : 1 / (1 + γ) + γ / (1 + γ) = 1 := by field_simp
    have hterm : ∀ y : Y, (W 0 y).toReal ^ s *
          ((1 - p) * (W 0 y).toReal ^ s + p * (W 1 y).toReal ^ s) ^ γ ≤
        (1 / (1 + γ)) * (W 0 y).toReal +
          (γ / (1 + γ)) * ((1 - p) * (W 0 y).toReal + p * (W 1 y).toReal) := fun y ↦ by
      let a := (W 0 y).toReal; let b := (W 1 y).toReal
      let v := (1 - p) * a ^ s + p * b ^ s
      have ha : 0 ≤ a := ENNReal.toReal_nonneg
      have hb : 0 ≤ b := ENNReal.toReal_nonneg
      have hv : 0 ≤ v := add_nonneg (mul_nonneg (sub_nonneg.mpr hp1) (Real.rpow_nonneg ha _))
        (mul_nonneg hp0 (Real.rpow_nonneg hb _))
      have hyoung := Real.geom_mean_le_arith_mean2_weighted (by positivity) (by positivity)
        ha (Real.rpow_nonneg hv (1 + γ)) hw_sum
      have hlhs : a ^ (1 / (1 + γ)) * (v ^ (1 + γ)) ^ (γ / (1 + γ)) = a ^ s * v ^ γ := by
        congr 1; rw [← Real.rpow_mul hv]; congr 1; field_simp
      have hs1γ : s * (1 + γ) = 1 := by dsimp [s]; field_simp
      have ha_pow : (a ^ s) ^ (1 + γ) = a := by rw [← Real.rpow_mul ha, hs1γ, Real.rpow_one]
      have hb_pow : (b ^ s) ^ (1 + γ) = b := by rw [← Real.rpow_mul hb, hs1γ, Real.rpow_one]
      have hv_le : v ^ (1 + γ) ≤ (1 - p) * a + p * b := by
        simpa [v, smul_eq_mul, ha_pow, hb_pow] using
          (convexOn_rpow (p := 1 + γ) (by linarith)).2
            (Set.mem_Ici.mpr (Real.rpow_nonneg ha s))
            (Set.mem_Ici.mpr (Real.rpow_nonneg hb s))
            (sub_nonneg.mpr hp1) hp0 (sub_add_cancel 1 p)
      calc a ^ s * v ^ γ = a ^ (1 / (1 + γ)) * (v ^ (1 + γ)) ^ (γ / (1 + γ)) := hlhs.symm
        _ ≤ (1 / (1 + γ)) * a + (γ / (1 + γ)) * v ^ (1 + γ) := hyoung
        _ ≤ (1 / (1 + γ)) * a + (γ / (1 + γ)) * ((1 - p) * a + p * b) := by gcongr
    rw [partialGallagerBase_def]
    calc ∑ y : Y, (W 0 y).toReal ^ s *
            ((1 - p) * (W 0 y).toReal ^ s + p * (W 1 y).toReal ^ s) ^ γ
        ≤ ∑ y : Y, ((1 / (1 + γ)) * (W 0 y).toReal +
            (γ / (1 + γ)) * ((1 - p) * (W 0 y).toReal + p * (W 1 y).toReal)) :=
          Finset.sum_le_sum fun y _ ↦ hterm y
      _ = (1 / (1 + γ)) * (∑ y : Y, (W 0 y).toReal) +
            (γ / (1 + γ)) * ((1 - p) * (∑ y : Y, (W 0 y).toReal) +
              p * (∑ y : Y, (W 1 y).toReal)) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
            ← Finset.mul_sum]
      _ = 1 := by rw [(W 0).sum_toReal_eq_one, (W 1).sum_toReal_eq_one]; field_simp; ring

/-- At `γ = 0`, `partialGallagerE₀ W p 0 = 0`. -/
@[simp] theorem partialGallagerE₀_zero_gamma (W : DiscreteChannel (ZMod 2) Y) (p : ℝ) :
    partialGallagerE₀ W p 0 = 0 := by simp [partialGallagerE₀_def]

/-- At `p = 0`, `partialGallagerE₀ W 0 γ = 0` for every `γ ≥ 0`. -/
theorem partialGallagerE₀_zero_p (W : DiscreteChannel (ZMod 2) Y) {γ : ℝ} (hγ : 0 ≤ γ) :
    partialGallagerE₀ W 0 γ = 0 := by
  rw [partialGallagerE₀_def, partialGallagerBase_zero_p W hγ, Real.logb_one, neg_zero]

/-- Nonnegativity of `partialGallagerE₀ W p γ` for `p ∈ [0, 1]` and `γ ∈ [0, 1]`. -/
theorem partialGallagerE₀_nonneg (W : DiscreteChannel (ZMod 2) Y) {p γ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    0 ≤ partialGallagerE₀ W p γ := by
  rw [partialGallagerE₀_def]
  rcases (partialGallagerBase_nonneg W hp0 hp1 hγ0).eq_or_lt with h0 | hpos
  · simp [← h0]
  · linarith [Real.logb_nonpos one_lt_two hpos.le (partialGallagerBase_le_one W hp0 hp1 hγ0 hγ1)]

/-- Concavity of `p ↦ partialGallagerBase W p γ` on `[0, 1]` for `γ ∈ [0, 1]`. -/
theorem partialGallagerBase_concaveOn_p (W : DiscreteChannel (ZMod 2) Y) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun p ↦ partialGallagerBase W p γ) := by
  refine ⟨convex_Icc 0 1, fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, partialGallagerBase_def, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  let u : ℝ := (W 0 y).toReal ^ (1 / (1 + γ))
  let v : ℝ := (W 1 y).toReal ^ (1 / (1 + γ))
  have hu : 0 ≤ u := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hv : 0 ≤ v := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hlin : a * ((1 - p₁) * u + p₁ * v) + b * ((1 - p₂) * u + p₂ * v) =
      (1 - (a * p₁ + b * p₂)) * u + (a * p₁ + b * p₂) * v := by
    calc a * ((1 - p₁) * u + p₁ * v) + b * ((1 - p₂) * u + p₂ * v)
        = (a + b - (a * p₁ + b * p₂)) * u + (a * p₁ + b * p₂) * v := by ring
      _ = (1 - (a * p₁ + b * p₂)) * u + (a * p₁ + b * p₂) * v := by rw [hab]
  have hconc := (Real.concaveOn_rpow hγ0 hγ1).2
    (Set.mem_Ici.mpr (add_nonneg (mul_nonneg (sub_nonneg.mpr hp₁.2) hu) (mul_nonneg hp₁.1 hv)))
    (Set.mem_Ici.mpr (add_nonneg (mul_nonneg (sub_nonneg.mpr hp₂.2) hu) (mul_nonneg hp₂.1 hv)))
    ha hb hab
  simp only [smul_eq_mul, hlin] at hconc
  calc a * (u * ((1 - p₁) * u + p₁ * v) ^ γ) + b * (u * ((1 - p₂) * u + p₂ * v) ^ γ)
      = u * (a * ((1 - p₁) * u + p₁ * v) ^ γ + b * ((1 - p₂) * u + p₂ * v) ^ γ) := by ring
    _ ≤ u * ((1 - (a * p₁ + b * p₂)) * u + (a * p₁ + b * p₂) * v) ^ γ :=
        mul_le_mul_of_nonneg_left hconc hu

/-- Antitonicity of `p ↦ partialGallagerBase W p γ` on `[0, 1]` for `γ ∈ [0, 1]`. -/
theorem partialGallagerBase_antitone_p (W : DiscreteChannel (ZMod 2) Y) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) {p₁ p₂ : ℝ}
    (hp₁0 : 0 ≤ p₁) (hp₁₂ : p₁ ≤ p₂) (hp₂1 : p₂ ≤ 1) :
    partialGallagerBase W p₂ γ ≤ partialGallagerBase W p₁ γ := by
  rcases hγ0.eq_or_lt with rfl | hγ_pos
  · simp
  · let g : ℝ → ℝ := fun p ↦ partialGallagerBase W p γ
    let s : ℝ := 1 / (1 + γ)
    have hs_pos : 0 < s := by positivity
    let S : Finset Y := Finset.univ.filter (fun y : Y ↦ 0 < (W 0 y).toReal)
    have hg_eq : ∀ p : ℝ, g p = ∑ y ∈ S, (W 0 y).toReal ^ s *
        ((1 - p) * (W 0 y).toReal ^ s + p * (W 1 y).toReal ^ s) ^ γ := fun p ↦ by
      rw [show g p = partialGallagerBase W p γ from rfl, partialGallagerBase_def,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : Y ↦ 0 < (W 0 y).toReal)]
      have hzero : (∑ y ∈ Finset.univ.filter (fun y : Y ↦ ¬ 0 < (W 0 y).toReal),
          (W 0 y).toReal ^ (1 / (1 + γ)) * ((1 - p) * (W 0 y).toReal ^ (1 / (1 + γ)) +
            p * (W 1 y).toReal ^ (1 / (1 + γ))) ^ γ) = 0 :=
        Finset.sum_eq_zero fun y hy ↦ by
          have hy0 : (W 0 y).toReal = 0 :=
            le_antisymm (not_lt.mp (Finset.mem_filter.mp hy).2) ENNReal.toReal_nonneg
          rw [hy0, Real.zero_rpow hs_pos.ne', zero_mul]
      rw [hzero, add_zero]
    let d₀ : Y → ℝ := fun y ↦ (W 0 y).toReal ^ s * (γ * ((W 0 y).toReal ^ s) ^ (γ - 1) *
      ((W 1 y).toReal ^ s - (W 0 y).toReal ^ s))
    have hderiv_y : ∀ y ∈ S, HasDerivAt (fun p ↦ (W 0 y).toReal ^ s *
        ((1 - p) * (W 0 y).toReal ^ s + p * (W 1 y).toReal ^ s) ^ γ) (d₀ y) 0 := by
      intro y hy
      have hu_pos : 0 < (W 0 y).toReal ^ s :=
        Real.rpow_pos_of_pos (Finset.mem_filter.mp hy).2 s
      have hid : HasDerivAt (fun p : ℝ ↦ p) 1 0 := hasDerivAt_id 0
      have hlin : HasDerivAt (fun p ↦ (1 - p) * (W 0 y).toReal ^ s + p * (W 1 y).toReal ^ s)
          ((W 1 y).toReal ^ s - (W 0 y).toReal ^ s) 0 := by
        have h2 := ((hid.const_sub 1).mul_const ((W 0 y).toReal ^ s)).fun_add
          (hid.mul_const ((W 1 y).toReal ^ s))
        convert h2 using 1; ring
      have hval0 : (1 - (0 : ℝ)) * (W 0 y).toReal ^ s + 0 * (W 1 y).toReal ^ s =
          (W 0 y).toReal ^ s := by ring
      have hrpow := (Real.hasDerivAt_rpow_const (p := γ)
        (Or.inl (by rw [hval0]; exact hu_pos.ne'))).comp 0 hlin
      rw [hval0] at hrpow
      exact hrpow.const_mul ((W 0 y).toReal ^ s)
    let d : ℝ := ∑ y ∈ S, d₀ y
    have hderiv_g : HasDerivAt g d 0 := by
      rw [show g = fun p ↦ ∑ y ∈ S, (W 0 y).toReal ^ s *
          ((1 - p) * (W 0 y).toReal ^ s + p * (W 1 y).toReal ^ s) ^ γ from funext hg_eq]
      exact HasDerivAt.fun_sum hderiv_y
    have hd_nonpos : d ≤ 0 := by
      have hw_sum : γ * s + s = 1 := by
        have hne : (1 : ℝ) + γ ≠ 0 := by positivity
        dsimp [s]; field_simp; ring
      have hterm_le : ∀ y ∈ S, d₀ y ≤
          γ * (γ * s * (W 0 y).toReal + s * (W 1 y).toReal - (W 0 y).toReal) := by
        intro y hy
        have hy_pos : 0 < (W 0 y).toReal := (Finset.mem_filter.mp hy).2
        have hu_pos : 0 < (W 0 y).toReal ^ s := Real.rpow_pos_of_pos hy_pos s
        have hpow_g : (W 0 y).toReal ^ s * ((W 0 y).toReal ^ s) ^ (γ - 1) =
            ((W 0 y).toReal ^ s) ^ γ := by
          calc (W 0 y).toReal ^ s * ((W 0 y).toReal ^ s) ^ (γ - 1)
              = ((W 0 y).toReal ^ s) ^ (1 : ℝ) * ((W 0 y).toReal ^ s) ^ (γ - 1) := by
                rw [Real.rpow_one]
            _ = ((W 0 y).toReal ^ s) ^ γ := by rw [← Real.rpow_add hu_pos, add_sub_cancel]
        have hpow_1 : ((W 0 y).toReal ^ s) ^ γ * (W 0 y).toReal ^ s = (W 0 y).toReal := by
          rw [← Real.rpow_mul hy_pos.le, ← Real.rpow_add hy_pos]
          have hexp : s * γ + s = 1 := by
            have hne : (1 : ℝ) + γ ≠ 0 := by positivity
            dsimp [s]; field_simp; ring
          rw [hexp, Real.rpow_one]
        have hpow_2 : ((W 0 y).toReal ^ s) ^ γ * (W 1 y).toReal ^ s =
            (W 0 y).toReal ^ (γ * s) * (W 1 y).toReal ^ s := by
          rw [← Real.rpow_mul hy_pos.le, mul_comm s γ]
        have hrew : d₀ y =
            γ * ((W 0 y).toReal ^ (γ * s) * (W 1 y).toReal ^ s - (W 0 y).toReal) := by
          dsimp [d₀]
          calc (W 0 y).toReal ^ s * (γ * ((W 0 y).toReal ^ s) ^ (γ - 1) *
                  ((W 1 y).toReal ^ s - (W 0 y).toReal ^ s))
              = γ * (((W 0 y).toReal ^ s * ((W 0 y).toReal ^ s) ^ (γ - 1)) *
                  ((W 1 y).toReal ^ s - (W 0 y).toReal ^ s)) := by ring
            _ = γ * (((W 0 y).toReal ^ s) ^ γ * (W 1 y).toReal ^ s -
                  ((W 0 y).toReal ^ s) ^ γ * (W 0 y).toReal ^ s) := by rw [hpow_g]; ring
            _ = γ * ((W 0 y).toReal ^ (γ * s) * (W 1 y).toReal ^ s - (W 0 y).toReal) := by
                rw [hpow_1, hpow_2]
        rw [hrew]
        exact mul_le_mul_of_nonneg_left (sub_le_sub_right (Real.geom_mean_le_arith_mean2_weighted
          (by positivity) hs_pos.le ENNReal.toReal_nonneg ENNReal.toReal_nonneg hw_sum) _)
          hγ_pos.le
      have hS0 : ∑ y ∈ S, (W 0 y).toReal = 1 := by
        rw [← (W 0).sum_toReal_eq_one, ← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun y : Y ↦ 0 < (W 0 y).toReal)]
        have hz : (∑ y ∈ Finset.univ.filter (fun y : Y ↦ ¬ 0 < (W 0 y).toReal),
            (W 0 y).toReal) = 0 := Finset.sum_eq_zero fun y hy ↦
          le_antisymm (not_lt.mp (Finset.mem_filter.mp hy).2) ENNReal.toReal_nonneg
        rw [hz, add_zero]
      have hS1 : ∑ y ∈ S, (W 1 y).toReal ≤ 1 :=
        (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg).trans_eq
          (W 1).sum_toReal_eq_one
      calc d ≤ ∑ y ∈ S, γ * (γ * s * (W 0 y).toReal + s * (W 1 y).toReal - (W 0 y).toReal) :=
            Finset.sum_le_sum hterm_le
        _ = γ * (γ * s * 1 + s * (∑ y ∈ S, (W 1 y).toReal) - 1) := by
            simp_rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
              ← Finset.mul_sum, hS0]
        _ ≤ γ * (γ * s * 1 + s * 1 - 1) := by gcongr
        _ = 0 := by rw [mul_one, mul_one, hw_sum, sub_self, mul_zero]
    have hconc := partialGallagerBase_concaveOn_p W hγ_pos.le hγ1
    rcases hp₁₂.eq_or_lt with rfl | hp₁₂_lt
    · exact le_rfl
    · rcases hp₁0.eq_or_lt with rfl | hp₁_pos
      · have hslope := (hconc.slope_le_of_hasDerivAt (Set.left_mem_Icc.mpr zero_le_one)
          ⟨le_trans le_rfl hp₁₂_lt.le, hp₂1⟩ hp₁₂_lt hderiv_g).trans hd_nonpos
        rw [slope_def_field, sub_zero, div_le_iff₀ hp₁₂_lt, zero_mul] at hslope
        linarith
      · have hslope1 := hconc.slope_anti_adjacent (Set.left_mem_Icc.mpr zero_le_one)
          ⟨hp₁0.trans hp₁₂_lt.le, hp₂1⟩ hp₁_pos hp₁₂_lt
        have hslope0 := hconc.slope_le_of_hasDerivAt (Set.left_mem_Icc.mpr zero_le_one)
          ⟨hp₁0, hp₁₂_lt.le.trans hp₂1⟩ hp₁_pos hderiv_g
        rw [slope_def_field] at hslope0
        have hslope := (hslope1.trans hslope0).trans hd_nonpos
        rw [div_le_iff₀ (sub_pos.mpr hp₁₂_lt), zero_mul] at hslope
        linarith

/-- Monotonicity of `p ↦ partialGallagerE₀ W p γ` on `[0, 1)` for `γ ∈ [0, 1]`. -/
theorem partialGallagerE₀_mono_p (W : DiscreteChannel (ZMod 2) Y) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) {p₁ p₂ : ℝ}
    (hp₁0 : 0 ≤ p₁) (hp₁₂ : p₁ ≤ p₂) (hp₂1 : p₂ < 1) :
    partialGallagerE₀ W p₁ γ ≤ partialGallagerE₀ W p₂ γ := by
  rw [partialGallagerE₀_def, partialGallagerE₀_def, neg_le_neg_iff]
  exact Real.logb_le_logb_of_le one_lt_two
    (partialGallagerBase_pos W (hp₁0.trans hp₁₂) hp₂1 hγ0 hγ1)
    (partialGallagerBase_antitone_p W hγ0 hγ1 hp₁0 hp₁₂ hp₂1.le)

/-- Monotonicity of `p ↦ partialGallagerE₀ W p γ` on `[0, 1]` whenever
`0 < partialGallagerBase W p₂ γ`. -/
theorem partialGallagerE₀_mono_p_of_base_pos (W : DiscreteChannel (ZMod 2) Y) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) {p₁ p₂ : ℝ}
    (hp₁0 : 0 ≤ p₁) (hp₁₂ : p₁ ≤ p₂) (hp₂1 : p₂ ≤ 1)
    (hbase : 0 < partialGallagerBase W p₂ γ) :
    partialGallagerE₀ W p₁ γ ≤ partialGallagerE₀ W p₂ γ := by
  rw [partialGallagerE₀_def, partialGallagerE₀_def, neg_le_neg_iff]
  exact Real.logb_le_logb_of_le one_lt_two hbase
    (partialGallagerBase_antitone_p W hγ0 hγ1 hp₁0 hp₁₂ hp₂1)

/-- Continuity of `γ ↦ partialGallagerBase W p γ` on `[0, 1]` for `p ∈ [0, 1)`. -/
theorem continuousOn_partialGallagerBase_gamma (W : DiscreteChannel (ZMod 2) Y) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1) :
    ContinuousOn (fun γ : ℝ ↦ partialGallagerBase W p γ) (Set.Icc (0 : ℝ) 1) := by
  simp_rw [partialGallagerBase_def]
  refine continuousOn_finsetSum Finset.univ fun y _ ↦ ?_
  have hs_cont : ContinuousOn (fun γ : ℝ ↦ 1 / (1 + γ)) (Set.Icc (0 : ℝ) 1) :=
    continuousOn_const.div (continuousOn_const.add continuousOn_id) (fun γ hγ ↦ by linarith [hγ.1])
  rcases (ENNReal.toReal_nonneg (a := W 0 y)).eq_or_lt with ha0 | ha_pos
  · refine (continuousOn_const (c := (0 : ℝ))).congr fun γ hγ ↦ ?_
    have hs_ne : 1 / (1 + γ) ≠ 0 := by have := hγ.1; positivity
    dsimp only; rw [← ha0, Real.zero_rpow hs_ne, zero_mul]
  · have ha_cont : ContinuousOn (fun γ : ℝ ↦ (W 0 y).toReal ^ (1 / (1 + γ))) (Set.Icc 0 1) :=
      continuousOn_const.rpow hs_cont (fun _ _ ↦ Or.inl ha_pos.ne')
    have hb_cont : ContinuousOn (fun γ : ℝ ↦ (W 1 y).toReal ^ (1 / (1 + γ))) (Set.Icc 0 1) := by
      rcases (ENNReal.toReal_nonneg (a := W 1 y)).eq_or_lt with hb0 | hb_pos
      · refine (continuousOn_const (c := (0 : ℝ))).congr fun γ hγ ↦ ?_
        have hs_ne : 1 / (1 + γ) ≠ 0 := by have := hγ.1; positivity
        dsimp only; rw [← hb0, Real.zero_rpow hs_ne]
      · exact continuousOn_const.rpow hs_cont (fun _ _ ↦ Or.inl hb_pos.ne')
    have hinner_ne : ∀ γ ∈ Set.Icc (0 : ℝ) 1, (1 - p) * (W 0 y).toReal ^ (1 / (1 + γ)) +
        p * (W 1 y).toReal ^ (1 / (1 + γ)) ≠ 0 := fun γ _ ↦ by
      have hpow0 := Real.rpow_pos_of_pos ha_pos (1 / (1 + γ))
      have hpow1 : 0 ≤ p * (W 1 y).toReal ^ (1 / (1 + γ)) :=
        mul_nonneg hp0 (Real.rpow_nonneg ENNReal.toReal_nonneg _)
      linarith [mul_pos (sub_pos.mpr hp1) hpow0]
    exact ha_cont.mul (((continuousOn_const.mul ha_cont).add
      (continuousOn_const.mul hb_cont)).rpow continuousOn_id (fun γ hγ ↦ Or.inl (hinner_ne γ hγ)))

/-- Continuity of `γ ↦ partialGallagerE₀ W p γ` on `[0, 1]` for `p ∈ [0, 1)`. -/
theorem continuousOn_partialGallagerE₀_gamma (W : DiscreteChannel (ZMod 2) Y) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1) :
    ContinuousOn (fun γ : ℝ ↦ partialGallagerE₀ W p γ) (Set.Icc (0 : ℝ) 1) := by
  have h_eq : (fun γ : ℝ ↦ partialGallagerE₀ W p γ) =
      fun γ ↦ -(Real.log (partialGallagerBase W p γ) / Real.log 2) := by
    ext γ; rw [partialGallagerE₀_def, Real.logb]
  rw [h_eq]
  exact ((continuousOn_partialGallagerBase_gamma W hp0 hp1).log
    (fun γ hγ ↦ (partialGallagerBase_pos W hp0 hp1 hγ.1 hγ.2).ne')).div_const _ |>.neg

private lemma bddAbove_partialGallagerE₀_sub_mul (W : DiscreteChannel (ZMod 2) Y) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (R : ℝ) :
    BddAbove ((fun γ : ℝ ↦ partialGallagerE₀ W p γ - γ * R) '' Set.Icc (0 : ℝ) 1) := by
  have hR_le : ∀ γ ∈ Set.Icc (0 : ℝ) 1, -(γ * R) ≤ |R| := fun γ hγ ↦ by
    calc -(γ * R) ≤ |-(γ * R)| := le_abs_self _
      _ = γ * |R| := by rw [abs_neg, abs_mul, abs_of_nonneg hγ.1]
      _ ≤ 1 * |R| := mul_le_mul_of_nonneg_right hγ.2 (abs_nonneg R)
      _ = |R| := one_mul _
  rcases hp1.eq_or_lt with rfl | hp1_lt
  · let T : Finset Y := Finset.univ.filter (fun y : Y ↦ 0 < (W 0 y).toReal ∧ 0 < (W 1 y).toReal)
    by_cases hT : T.Nonempty
    · let gT : ℝ → ℝ := fun γ ↦ ∑ y ∈ T,
          (W 0 y).toReal ^ (1 / (1 + γ)) * ((W 1 y).toReal ^ (1 / (1 + γ))) ^ γ
      have hs_cont : ContinuousOn (fun γ : ℝ ↦ 1 / (1 + γ)) (Set.Icc (0 : ℝ) 1) :=
        continuousOn_const.div (continuousOn_const.add continuousOn_id)
          (fun γ hγ ↦ by linarith [hγ.1])
      have hgT_cont : ContinuousOn gT (Set.Icc (0 : ℝ) 1) :=
        continuousOn_finsetSum T fun y hy ↦
          (continuousOn_const.rpow hs_cont (fun _ _ ↦ Or.inl (Finset.mem_filter.mp hy).2.1.ne')).mul
            ((continuousOn_const.rpow hs_cont
              (fun _ _ ↦ Or.inl (Finset.mem_filter.mp hy).2.2.ne')).rpow continuousOn_id
              (fun γ _ ↦ Or.inl (Real.rpow_pos_of_pos (Finset.mem_filter.mp hy).2.2 _).ne'))
      obtain ⟨γ_min, hγ_min_mem, hγ_min⟩ :=
        isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr zero_le_one) hgT_cont
      have hm_pos : 0 < gT γ_min := by
        obtain ⟨y₀, hy₀⟩ := hT
        exact lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos (Finset.mem_filter.mp hy₀).2.1 _)
          (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos (Finset.mem_filter.mp hy₀).2.2 _) _))
          (Finset.single_le_sum (f := fun y ↦ (W 0 y).toReal ^ (1 / (1 + γ_min)) *
            ((W 1 y).toReal ^ (1 / (1 + γ_min))) ^ γ_min) (fun y _ ↦ mul_nonneg
              (Real.rpow_nonneg ENNReal.toReal_nonneg _)
              (Real.rpow_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) _)) hy₀)
      refine ⟨-Real.logb 2 (gT γ_min) + |R|, ?_⟩
      rintro _ ⟨γ, hγ, rfl⟩
      have hbase_ge : gT γ_min ≤ partialGallagerBase W 1 γ := by
        refine (hγ_min hγ).trans ?_
        rw [partialGallagerBase_def]
        exact (Finset.sum_congr rfl fun y _ ↦ by simp).trans_le
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) fun y _ _ ↦
            mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) (Real.rpow_nonneg
              (add_nonneg
                (mul_nonneg (sub_nonneg.mpr le_rfl) (Real.rpow_nonneg ENNReal.toReal_nonneg _))
                (mul_nonneg zero_le_one (Real.rpow_nonneg ENNReal.toReal_nonneg _))) _))
      have hE0_le : partialGallagerE₀ W 1 γ ≤ -Real.logb 2 (gT γ_min) := by
        rw [partialGallagerE₀_def, neg_le_neg_iff]
        exact Real.logb_le_logb_of_le one_lt_two hm_pos hbase_ge
      dsimp only
      linarith [hR_le γ hγ]
    · rw [Finset.not_nonempty_iff_eq_empty] at hT
      refine ⟨|R|, ?_⟩
      rintro _ ⟨γ, hγ, rfl⟩
      have hE0_zero : partialGallagerE₀ W 1 γ = 0 := by
        rcases hγ.1.eq_or_lt with rfl | hγ_pos
        · simp
        · have hbase0 : partialGallagerBase W 1 γ = 0 := by
            rw [partialGallagerBase_def]
            refine Finset.sum_eq_zero fun y _ ↦ ?_
            have hnot : ¬ (0 < (W 0 y).toReal ∧ 0 < (W 1 y).toReal) := fun h ↦ by
              have hyT : y ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ y, h⟩
              rw [hT] at hyT; exact Finset.notMem_empty y hyT
            have hs_ne : 1 / (1 + γ) ≠ 0 := by have := hγ.1; positivity
            rcases not_and_or.mp hnot with h0 | h1
            · rw [le_antisymm (not_lt.mp h0) ENNReal.toReal_nonneg, Real.zero_rpow hs_ne, zero_mul]
            · rw [sub_self, zero_mul, zero_add, one_mul,
                le_antisymm (not_lt.mp h1) ENNReal.toReal_nonneg, Real.zero_rpow hs_ne,
                Real.zero_rpow hγ_pos.ne', mul_zero]
          rw [partialGallagerE₀_def, hbase0, Real.logb_zero, neg_zero]
      dsimp only; rw [hE0_zero, zero_sub]; exact hR_le γ hγ
  · exact (isCompact_Icc.image_of_continuousOn ((continuousOn_partialGallagerE₀_gamma W hp0
      hp1_lt).sub (continuousOn_id.mul continuousOn_const))).bddAbove

private lemma hasDerivAt_const_rpow_inv_one_add {a : ℝ} (ha : 0 < a) :
    HasDerivAt (fun γ : ℝ ↦ a ^ (1 / (1 + γ))) (-(a * Real.log a)) 0 := by
  have hs_deriv : HasDerivAt (fun γ : ℝ ↦ 1 / (1 + γ)) (-1) 0 := by
    have hid : HasDerivAt (fun γ : ℝ ↦ γ) 1 0 := hasDerivAt_id 0
    have hinv := (hid.const_add (1 : ℝ)).fun_inv (by norm_num : (1 : ℝ) + 0 ≠ 0)
    simpa [one_div] using hinv
  have hrew : (fun γ : ℝ ↦ a ^ (1 / (1 + γ))) = fun γ ↦ Real.exp (Real.log a * (1 / (1 + γ))) :=
    funext fun γ ↦ Real.rpow_def_of_pos ha _
  rw [hrew]
  have hd := (hs_deriv.const_mul (Real.log a)).exp
  simpa [mul_comm, Real.exp_log ha] using hd

/-- Derivative of `γ ↦ partialGallagerE₀ W p γ` at `γ = 0` equals `partialMutualInfo₀ W p`
for all `p ∈ [0, 1)`. -/
theorem hasDerivAt_partialGallagerE₀_gamma_zero (W : DiscreteChannel (ZMod 2) Y) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1) :
    HasDerivAt (fun γ : ℝ ↦ partialGallagerE₀ W p γ) (partialMutualInfo₀ W p) 0 := by
  let S : Finset Y := Finset.univ.filter (fun y : Y ↦ 0 < (W 0 y).toReal)
  let gS : ℝ → ℝ := fun γ ↦ ∑ y ∈ S, (W 0 y).toReal ^ (1 / (1 + γ)) *
    ((1 - p) * (W 0 y).toReal ^ (1 / (1 + γ)) + p * (W 1 y).toReal ^ (1 / (1 + γ))) ^ γ
  have h_eq : (fun γ ↦ partialGallagerBase W p γ) =ᶠ[𝓝 (0 : ℝ)] gS := by
    refine Filter.eventually_of_mem (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)) fun γ hγ ↦ ?_
    have h1γ : 0 < 1 + γ := by linarith [Set.mem_Ioi.mp hγ]
    have hs_ne : 1 / (1 + γ) ≠ 0 := by positivity
    dsimp [gS]
    rw [partialGallagerBase_def, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun y : Y ↦ 0 < (W 0 y).toReal)]
    have hz : (∑ y ∈ Finset.univ.filter (fun y : Y ↦ ¬ 0 < (W 0 y).toReal),
        (W 0 y).toReal ^ (1 / (1 + γ)) * ((1 - p) * (W 0 y).toReal ^ (1 / (1 + γ)) +
          p * (W 1 y).toReal ^ (1 / (1 + γ))) ^ γ) = 0 :=
      Finset.sum_eq_zero fun y hy ↦ by
        rw [le_antisymm (not_lt.mp (Finset.mem_filter.mp hy).2) ENNReal.toReal_nonneg,
          Real.zero_rpow hs_ne, zero_mul]
    rw [hz, add_zero]
  have hterm_deriv : ∀ y ∈ S,
      HasDerivAt (fun γ : ℝ ↦ (W 0 y).toReal ^ (1 / (1 + γ)) *
          ((1 - p) * (W 0 y).toReal ^ (1 / (1 + γ)) + p * (W 1 y).toReal ^ (1 / (1 + γ))) ^ γ)
        (-((W 0 y).toReal * Real.log ((W 0 y).toReal /
          ((1 - p) * (W 0 y).toReal + p * (W 1 y).toReal)))) 0 := by
    intro y hy
    have ha_pos : 0 < (W 0 y).toReal := (Finset.mem_filter.mp hy).2
    let a : ℝ := (W 0 y).toReal; let b : ℝ := (W 1 y).toReal
    have hu_deriv := hasDerivAt_const_rpow_inv_one_add ha_pos
    have hv_deriv : ∃ dv : ℝ, HasDerivAt (fun γ : ℝ ↦
        (1 - p) * a ^ (1 / (1 + γ)) + p * b ^ (1 / (1 + γ))) dv 0 := by
      rcases (ENNReal.toReal_nonneg (a := W 1 y)).eq_or_lt with hb0 | hb_pos
      · refine ⟨(1 - p) * (-(a * Real.log a)),
          (hu_deriv.const_mul (1 - p)).congr_of_eventuallyEq ?_⟩
        refine Filter.eventually_of_mem (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)) fun γ hγ ↦ ?_
        have h1γ : 0 < 1 + γ := by linarith [Set.mem_Ioi.mp hγ]
        have hs_ne : 1 / (1 + γ) ≠ 0 := by positivity
        dsimp [b]; rw [← hb0, Real.zero_rpow hs_ne, mul_zero, add_zero]
      · exact ⟨_, (hu_deriv.const_mul (1 - p)).fun_add
          ((hasDerivAt_const_rpow_inv_one_add hb_pos).const_mul p)⟩
    obtain ⟨dv, hv_deriv⟩ := hv_deriv
    let v : ℝ → ℝ := fun γ ↦ (1 - p) * a ^ (1 / (1 + γ)) + p * b ^ (1 / (1 + γ))
    have hv0_eq : v 0 = (1 - p) * a + p * b := by simp [v]
    have hv0_pos : 0 < v 0 := by
      rw [hv0_eq]
      have hpb : 0 ≤ p * b := mul_nonneg hp0 ENNReal.toReal_nonneg
      linarith [mul_pos (sub_pos.mpr hp1) ha_pos]
    have hpow_eq : (fun γ : ℝ ↦ v γ ^ γ) =ᶠ[𝓝 (0 : ℝ)]
        (fun γ ↦ Real.exp (γ * Real.log (v γ))) := by
      filter_upwards [hv_deriv.continuousAt.eventually (lt_mem_nhds hv0_pos)] with γ hγ
      rw [Real.rpow_def_of_pos hγ, mul_comm]
    have hmul_logv : HasDerivAt (fun γ : ℝ ↦ γ * Real.log (v γ)) (Real.log (v 0)) 0 := by
      have hid : HasDerivAt (fun γ : ℝ ↦ γ) 1 0 := hasDerivAt_id 0
      change HasDerivAt v dv 0 at hv_deriv
      simpa using hid.fun_mul (hv_deriv.log hv0_pos.ne')
    have hpow_deriv : HasDerivAt (fun γ : ℝ ↦ v γ ^ γ) (Real.log ((1 - p) * a + p * b)) 0 := by
      have hexp := hmul_logv.exp
      simp only [zero_mul, Real.exp_zero, one_mul, hv0_eq] at hexp
      exact hexp.congr_of_eventuallyEq hpow_eq
    have hprod := hu_deriv.fun_mul hpow_deriv
    have hval_d : -(a * Real.log a) * v 0 ^ (0 : ℝ) +
        a ^ (1 / (1 + (0 : ℝ))) * Real.log ((1 - p) * a + p * b) =
        -(a * Real.log (a / ((1 - p) * a + p * b))) := by
      simp only [Real.rpow_zero, mul_one, add_zero, div_one, Real.rpow_one]
      rw [Real.log_div ha_pos.ne' (hv0_eq ▸ hv0_pos).ne']; ring
    rwa [hval_d] at hprod
  have hg_deriv : HasDerivAt (fun γ ↦ partialGallagerBase W p γ)
      (-(∑ y : Y, (W 0 y).toReal * Real.log ((W 0 y).toReal /
        ((1 - p) * (W 0 y).toReal + p * (W 1 y).toReal)))) 0 := by
    have hsum_eq : (∑ y ∈ S, -((W 0 y).toReal * Real.log ((W 0 y).toReal /
        ((1 - p) * (W 0 y).toReal + p * (W 1 y).toReal)))) =
        -(∑ y : Y, (W 0 y).toReal * Real.log ((W 0 y).toReal /
          ((1 - p) * (W 0 y).toReal + p * (W 1 y).toReal))) := by
      rw [Finset.sum_neg_distrib, neg_inj]
      have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun y : Y ↦ 0 < (W 0 y).toReal)
        (fun y ↦ (W 0 y).toReal * Real.log ((W 0 y).toReal /
          ((1 - p) * (W 0 y).toReal + p * (W 1 y).toReal)))
      have hz : (∑ y ∈ Finset.univ.filter (fun y : Y ↦ ¬ 0 < (W 0 y).toReal),
          (W 0 y).toReal * Real.log ((W 0 y).toReal /
            ((1 - p) * (W 0 y).toReal + p * (W 1 y).toReal))) = 0 :=
        Finset.sum_eq_zero fun y hy ↦ by
          rw [le_antisymm (not_lt.mp (Finset.mem_filter.mp hy).2) ENNReal.toReal_nonneg, zero_mul]
      rw [hz, add_zero] at hsplit
      dsimp [S]; exact hsplit
    exact (hsum_eq ▸ HasDerivAt.fun_sum hterm_deriv).congr_of_eventuallyEq h_eq
  have hlog_deriv := (hg_deriv.log (by simp : partialGallagerBase W p 0 ≠ 0)).neg.div_const
    (Real.log 2)
  have hE0_eq : (fun γ : ℝ ↦ partialGallagerE₀ W p γ) =
      fun γ ↦ -Real.log (partialGallagerBase W p γ) / Real.log 2 :=
    funext fun γ ↦ by rw [partialGallagerE₀_def, Real.logb]; ring
  have hI0_eq : -(-(∑ y : Y, (W 0 y).toReal * Real.log ((W 0 y).toReal /
        ((1 - p) * (W 0 y).toReal + p * (W 1 y).toReal))) / partialGallagerBase W p 0) /
      Real.log 2 = partialMutualInfo₀ W p := by
    rw [partialGallagerBase_zero_gamma, div_one, neg_neg, partialMutualInfo₀_def, Finset.sum_div]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [Real.logb]; ring
  rw [hE0_eq]
  convert hlog_deriv using 1; exact hI0_eq.symm

/-- Right-derivative within `[0, 1]` of `γ ↦ partialGallagerE₀ W p γ` at `γ = 0` equals
`partialMutualInfo₀ W p` for `p ∈ [0, 1)`. -/
theorem hasDerivWithinAt_partialGallagerE₀_gamma_zero (W : DiscreteChannel (ZMod 2) Y) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1) :
    HasDerivWithinAt (fun γ : ℝ ↦ partialGallagerE₀ W p γ) (partialMutualInfo₀ W p)
      (Set.Icc (0 : ℝ) 1) 0 :=
  (hasDerivAt_partialGallagerE₀_gamma_zero W hp0 hp1).hasDerivWithinAt

/-- Nonnegativity of `partialErrorExponent W p R` for `p ∈ [0, 1]`. -/
theorem partialErrorExponent_nonneg (W : DiscreteChannel (ZMod 2) Y) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (R : ℝ) :
    0 ≤ partialErrorExponent W p R := by
  rw [partialErrorExponent_def]
  exact le_csSup (bddAbove_partialGallagerE₀_sub_mul W hp0 hp1 R)
    ⟨0, Set.left_mem_Icc.mpr zero_le_one, by simp⟩

/-- Monotonicity of `p ↦ partialErrorExponent W p R` on `[0, 1)`. -/
theorem partialErrorExponent_mono_p (W : DiscreteChannel (ZMod 2) Y) {p₁ p₂ : ℝ}
    (hp₁0 : 0 ≤ p₁) (hp₁₂ : p₁ ≤ p₂) (hp₂1 : p₂ < 1) (R : ℝ) :
    partialErrorExponent W p₁ R ≤ partialErrorExponent W p₂ R := by
  rw [partialErrorExponent_def, partialErrorExponent_def]
  refine csSup_le ⟨_, 0, Set.left_mem_Icc.mpr zero_le_one, rfl⟩ ?_
  rintro _ ⟨γ, hγ, rfl⟩
  exact le_trans
    (sub_le_sub_right (partialGallagerE₀_mono_p W hγ.1 hγ.2 hp₁0 hp₁₂ hp₂1) (γ * R))
    (le_csSup (bddAbove_partialGallagerE₀_sub_mul W (hp₁0.trans hp₁₂) hp₂1.le R) ⟨γ, hγ, rfl⟩)

/-- Antitonicity of `R ↦ partialErrorExponent W p R` for `p ∈ [0, 1]`. -/
theorem partialErrorExponent_anti_R (W : DiscreteChannel (ZMod 2) Y) {p R₁ R₂ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hR : R₁ ≤ R₂) :
    partialErrorExponent W p R₂ ≤ partialErrorExponent W p R₁ := by
  rw [partialErrorExponent_def, partialErrorExponent_def]
  refine csSup_le ⟨_, 0, Set.left_mem_Icc.mpr zero_le_one, rfl⟩ ?_
  rintro _ ⟨γ, hγ, rfl⟩
  exact le_trans
    (sub_le_sub_left (mul_le_mul_of_nonneg_left hR hγ.1) (partialGallagerE₀ W p γ))
    (le_csSup (bddAbove_partialGallagerE₀_sub_mul W hp0 hp1 R₁) ⟨γ, hγ, rfl⟩)

private lemma exists_nhds_pos_of_hasDerivAt_zero {f : ℝ → ℝ} {d : ℝ}
    (hf0 : f 0 = 0) (hf : HasDerivAt f d 0) (hd : 0 < d) :
    ∃ ε > 0, ∀ γ : ℝ, 0 < γ → γ < ε → 0 < f γ := by
  have htend := hf.tendsto_slope_zero
  rw [hf0] at htend
  have hev : ∀ᶠ γ in 𝓝[>] (0 : ℝ), d / 2 < γ⁻¹ * f γ := by
    have hgt := (htend.eventually (Ioi_mem_nhds (by linarith : d / 2 < d))).filter_mono
      (nhdsWithin_mono 0 (fun _ (hx : _ ∈ Set.Ioi 0) ↦ (Set.mem_Ioi.mp hx).ne'))
    filter_upwards [hgt] with γ hγ
    simpa [smul_eq_mul, sub_zero, zero_add] using hγ
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨ε, hε_pos, fun γ hγ0 hγε ↦ ?_⟩
  have hdist : dist γ 0 < ε := by rwa [Real.dist_eq, sub_zero, abs_of_pos hγ0]
  exact (mul_pos_iff_of_pos_left (inv_pos.mpr hγ0)).mp (lt_trans (half_pos hd) (hε hdist hγ0))

/-- Existence of an interior parameter `γ ∈ (0, 1)` where `E_0(p, γ) - γ R > 0` whenever
`R < I_0(p)` and `p ∈ [0, 1)`. -/
theorem exists_gamma_partialGallagerE₀_sub_mul_pos (W : DiscreteChannel (ZMod 2) Y) {p R : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1) (hR : R < partialMutualInfo₀ W p) :
    ∃ γ ∈ Set.Ioo (0 : ℝ) 1, 0 < partialGallagerE₀ W p γ - γ * R := by
  have hlin : HasDerivAt (fun γ : ℝ ↦ γ * R) R 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const R
  obtain ⟨ε, hε_pos, hε⟩ := exists_nhds_pos_of_hasDerivAt_zero (by simp)
    ((hasDerivAt_partialGallagerE₀_gamma_zero W hp0 hp1).sub hlin) (sub_pos.mpr hR)
  let γ₀ : ℝ := min (1 / 2) (ε / 2)
  exact ⟨γ₀, ⟨lt_min (by norm_num) (half_pos hε_pos),
      lt_of_le_of_lt (min_le_left _ _) (by norm_num)⟩,
    hε γ₀ (lt_min (by norm_num) (half_pos hε_pos))
      (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε_pos))⟩

/-- Strict positivity of `partialErrorExponent W p R` whenever `R < partialMutualInfo₀ W p` and
`p ∈ [0, 1)`. -/
theorem partialErrorExponent_pos_of_lt (W : DiscreteChannel (ZMod 2) Y) {p R : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1) (hR : R < partialMutualInfo₀ W p) :
    0 < partialErrorExponent W p R := by
  obtain ⟨γ, hγ, hpos⟩ := exists_gamma_partialGallagerE₀_sub_mul_pos W hp0 hp1 hR
  rw [partialErrorExponent_def]
  exact lt_of_lt_of_le hpos (le_csSup (bddAbove_partialGallagerE₀_sub_mul W hp0 hp1.le R)
    ⟨γ, ⟨hγ.1.le, hγ.2.le⟩, rfl⟩)

private lemma bddAbove_convPartialErrorExponent (W : DiscreteChannel (ZMod 2) Y) {ρ₁ : ℝ}
    (hρ₁0 : 0 ≤ ρ₁) (hρ₁1 : ρ₁ < 1) (R₃ : ℝ) (τ m : ℕ) :
    BddAbove ((fun γ : ℝ ↦
      (((τ : ℝ) + 1) / ((m : ℝ) + 1)) * partialGallagerE₀ W ρ₁ γ +
        (((m : ℝ) - (τ : ℝ)) / ((m : ℝ) + 1)) *
          (partialGallagerE₀ W (1 / 2) γ - γ * R₃)) '' Set.Icc (0 : ℝ) 1) :=
  (isCompact_Icc.image_of_continuousOn ((continuousOn_const.mul
    (continuousOn_partialGallagerE₀_gamma W hρ₁0 hρ₁1)).add (continuousOn_const.mul
      ((continuousOn_partialGallagerE₀_gamma W (p := 1 / 2) (by norm_num) (by norm_num)).sub
        (continuousOn_id.mul continuousOn_const))))).bddAbove

/-- Nonnegativity of `convPartialErrorExponent W ρ₁ R₃ τ m` for `ρ₁ ∈ [0, 1)`. -/
theorem convPartialErrorExponent_nonneg (W : DiscreteChannel (ZMod 2) Y) {ρ₁ : ℝ}
    (hρ₁0 : 0 ≤ ρ₁) (hρ₁1 : ρ₁ < 1) (R₃ : ℝ) (τ m : ℕ) :
    0 ≤ convPartialErrorExponent W ρ₁ R₃ τ m := by
  rw [convPartialErrorExponent_def]
  exact le_csSup (bddAbove_convPartialErrorExponent W hρ₁0 hρ₁1 R₃ τ m)
    ⟨0, Set.left_mem_Icc.mpr zero_le_one, by simp⟩

/-- Uniform positivity of the Conv-RaS mixed partial error exponent `convPartialErrorExponent`
across all `m` and `τ ≤ m`, with constants `γ₀ ∈ (0, 1)` and `c_* > 0` independent of `τ, m`. -/
theorem convPartialErrorExponent_pos_uniform (W : DiscreteChannel (ZMod 2) Y) {ρ₁ R₃ : ℝ}
    (hρ₁0 : 0 ≤ ρ₁) (hρ₁1 : ρ₁ < 1)
    (hI₁ : 0 < partialMutualInfo₀ W ρ₁) (hR₃ : R₃ < partialMutualInfo₀ W (1 / 2)) :
    ∃ γ₀ ∈ Set.Ioo (0 : ℝ) 1, ∃ c > 0, ∀ (m τ : ℕ), τ ≤ m →
      c ≤ (((τ : ℝ) + 1) / ((m : ℝ) + 1)) * partialGallagerE₀ W ρ₁ γ₀ +
        (((m : ℝ) - (τ : ℝ)) / ((m : ℝ) + 1)) * (partialGallagerE₀ W (1 / 2) γ₀ - γ₀ * R₃) ∧
      c ≤ convPartialErrorExponent W ρ₁ R₃ τ m := by
  let f₁ : ℝ → ℝ := fun γ ↦ partialGallagerE₀ W ρ₁ γ
  let f₂ : ℝ → ℝ := fun γ ↦ partialGallagerE₀ W (1 / 2) γ - γ * R₃
  have hlin : HasDerivAt (fun γ : ℝ ↦ γ * R₃) R₃ 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const R₃
  obtain ⟨ε₁, hε₁_pos, hε₁⟩ := exists_nhds_pos_of_hasDerivAt_zero (by simp)
    (hasDerivAt_partialGallagerE₀_gamma_zero W hρ₁0 hρ₁1) hI₁
  obtain ⟨ε₂, hε₂_pos, hε₂⟩ := exists_nhds_pos_of_hasDerivAt_zero (by simp)
    ((hasDerivAt_partialGallagerE₀_gamma_zero W (p := 1 / 2) (by norm_num) (by norm_num)).sub hlin)
    (sub_pos.mpr hR₃)
  let γ₀ : ℝ := min (1 / 2) (min (ε₁ / 2) (ε₂ / 2))
  have hγ₀_pos : 0 < γ₀ := lt_min (by norm_num) (lt_min (half_pos hε₁_pos) (half_pos hε₂_pos))
  have hγ₀_lt1 : γ₀ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hf₁_pos : 0 < f₁ γ₀ := hε₁ γ₀ hγ₀_pos
    (lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hε₁_pos))
  have hf₂_pos : 0 < f₂ γ₀ := hε₂ γ₀ hγ₀_pos
    (lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (half_lt_self hε₂_pos))
  let c : ℝ := min (f₁ γ₀) (f₂ γ₀)
  refine ⟨γ₀, ⟨hγ₀_pos, hγ₀_lt1⟩, c, lt_min hf₁_pos hf₂_pos, fun m τ hτ ↦ ?_⟩
  let α : ℝ := ((τ : ℝ) + 1) / ((m : ℝ) + 1)
  let β : ℝ := ((m : ℝ) - (τ : ℝ)) / ((m : ℝ) + 1)
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hαβ : α + β = 1 := by
    dsimp [α, β]; rw [← add_div, div_eq_one_iff_eq hm1_pos.ne']; ring
  have hcomb : c ≤ α * f₁ γ₀ + β * f₂ γ₀ := by
    calc c = α * c + β * c := by rw [← add_mul, hαβ, one_mul]
      _ ≤ α * f₁ γ₀ + β * f₂ γ₀ := add_le_add
          (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))
          (mul_le_mul_of_nonneg_left (min_le_right _ _)
            (div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hτ)) hm1_pos.le))
  refine ⟨hcomb, ?_⟩
  rw [convPartialErrorExponent_def]
  exact hcomb.trans (le_csSup (bddAbove_convPartialErrorExponent W hρ₁0 hρ₁1 R₃ τ m)
    ⟨γ₀, ⟨hγ₀_pos.le, hγ₀_lt1.le⟩, rfl⟩)

end AnalyticProperties

section SegmentedConvListError

/-- Segmented prefix/suffix Gallager list-error bound at a fixed `γ ∈ [0, 1]` for Conv-RaS
high-weight error analysis. -/
theorem gallager_list_error_segment_prefix_suffix_le_of_gamma {Y Ω : Type*} [Fintype Y] [Fintype Ω]
    (W : DiscreteChannel (ZMod 2) Y) (μL : PMF Ω) {L m r τ : ℕ} (hτ : τ ≤ m)
    (X : Fin L → Ω → (Fin ((m + 1) * r) → ZMod 2))
    (ρ : Fin (m + 1) → ℝ) (hρ0 : ∀ j, 0 ≤ ρ j) (hρ1 : ∀ j, ρ j ≤ 1)
    {ρ₁ η : ℝ} (hρ₁0 : 0 ≤ ρ₁) (hρ_ge : ∀ j : Fin (m + 1), j.1 ≤ τ → ρ₁ ≤ ρ j)
    (hη : 0 ≤ η)
    (hX : ∀ i x, (PMF.map (X i) μL x).toReal ≤
      ∏ j : Fin (m + 1), if j.1 ≤ τ
        then ∏ a : Fin r, (bernoulliPMF (ρ j) (hρ0 j) (hρ1 j) (subblockSplit x j a)).toReal
        else ((1 / 2 : ℝ) * (1 + η)) ^ r)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    ∑ y : Fin ((m + 1) * r) → Y, (dmcExtend ((m + 1) * r) W 0 y).toReal *
      ∑ ω : Ω, (μL ω).toReal *
        (if ∃ i : Fin L,
            dmcExtend ((m + 1) * r) W 0 y ≤ dmcExtend ((m + 1) * r) W (X i ω) y
          then (1 : ℝ) else 0) ≤
    ((L : ℝ) * (1 + η) ^ ((m - τ) * r)) ^ γ *
      (partialGallagerBase W ρ₁ γ) ^ ((τ + 1) * r) *
      (partialGallagerBase W (1 / 2) γ) ^ ((m - τ) * r) := by
  let qSeg : Fin (m + 1) → ZMod 2 → ℝ := fun j b ↦
    if j.1 ≤ τ then (bernoulliPMF (ρ j) (hρ0 j) (hρ1 j) b).toReal else (1 / 2 : ℝ) * (1 + η)
  have hq : ∀ j b, 0 ≤ qSeg j b := fun j b ↦ by
    dsimp [qSeg]; split_ifs <;> [exact ENNReal.toReal_nonneg; positivity]
  have hX' : ∀ i x, (PMF.map (X i) μL x).toReal ≤
      1 * ∏ j : Fin (m + 1), ∏ a : Fin r, qSeg j (subblockSplit x j a) := fun i x ↦ by
    rw [one_mul]; refine (hX i x).trans_eq (Finset.prod_congr rfl fun j _ ↦ ?_)
    dsimp [qSeg]; split_ifs <;> simp [Finset.prod_const]
  have hbound := gallager_list_error_segment_le W μL X zero_le_one qSeg hq hX' hγ0 hγ1
  let F : Fin (m + 1) → ℝ := fun j ↦ (∑ yj : Y, (W 0 yj).toReal ^ (1 / (1 + γ)) *
    (qSeg j 0 * (W 0 yj).toReal ^ (1 / (1 + γ)) +
      qSeg j 1 * (W 1 yj).toReal ^ (1 / (1 + γ))) ^ γ) ^ r
  have hne : (1 : ZMod 2) ≠ 0 := by decide
  have hF_le : ∀ j : Fin (m + 1), F j ≤ if j.1 ≤ τ then (partialGallagerBase W ρ₁ γ) ^ r
      else ((1 + η) ^ γ * partialGallagerBase W (1 / 2) γ) ^ r := fun j ↦ by
    dsimp [F, qSeg]; split_ifs with hj
    · have hbase_eq : (∑ yj : Y, (W 0 yj).toReal ^ (1 / (1 + γ)) *
          ((bernoulliPMF (ρ j) (hρ0 j) (hρ1 j) 0).toReal * (W 0 yj).toReal ^ (1 / (1 + γ)) +
            (bernoulliPMF (ρ j) (hρ0 j) (hρ1 j) 1).toReal *
              (W 1 yj).toReal ^ (1 / (1 + γ))) ^ γ) = partialGallagerBase W (ρ j) γ := by
        rw [partialGallagerBase_def]; refine Finset.sum_congr rfl fun yj _ ↦ ?_
        rw [toReal_bernoulliPMF_apply, toReal_bernoulliPMF_apply]; simp [hne]
      rw [hbase_eq]
      exact pow_le_pow_left₀ (partialGallagerBase_nonneg W (hρ0 j) (hρ1 j) hγ0)
        (partialGallagerBase_antitone_p W hγ0 hγ1 hρ₁0 (hρ_ge j hj) (hρ1 j)) r
    · rw [partialGallagerBase_uniform_upper W hη]
  have hF_nn : ∀ j : Fin (m + 1), 0 ≤ F j := fun j ↦ pow_nonneg (Finset.sum_nonneg fun yj _ ↦
    mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) (Real.rpow_nonneg (add_nonneg
      (mul_nonneg (hq j 0) (Real.rpow_nonneg ENNReal.toReal_nonneg _))
      (mul_nonneg (hq j 1) (Real.rpow_nonneg ENNReal.toReal_nonneg _))) _)) r
  have hcard_le : (Finset.univ.filter (fun j : Fin (m + 1) ↦ j.1 ≤ τ)).card = τ + 1 := by
    have hbij : Finset.univ.filter (fun j : Fin (m + 1) ↦ j.1 ≤ τ) =
        (Finset.range (τ + 1)).attach.image fun k ↦
          ⟨k.1, Nat.lt_of_lt_of_le (Finset.mem_range.mp k.2) (Nat.succ_le_succ hτ)⟩ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_range]
      exact ⟨fun hj ↦ ⟨j.1, Nat.lt_succ_of_le hj, rfl⟩,
        fun ⟨k, hk, h⟩ ↦ h ▸ Nat.lt_succ_iff.mp hk⟩
    rw [hbij, Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (congrArg Fin.val h)),
      Finset.card_attach, Finset.card_range]
  have hcard_gt : (Finset.univ.filter (fun j : Fin (m + 1) ↦ ¬ j.1 ≤ τ)).card = m - τ := by
    have htot := (Finset.univ : Finset (Fin (m + 1))).card_filter_add_card_filter_not
      (fun j : Fin (m + 1) ↦ j.1 ≤ τ)
    rw [hcard_le, Finset.card_univ, Fintype.card_fin] at htot; omega
  have hprod_le : (∏ j : Fin (m + 1), F j) ≤ (partialGallagerBase W ρ₁ γ) ^ ((τ + 1) * r) *
      ((1 + η) ^ ((m - τ) * r)) ^ γ * (partialGallagerBase W (1 / 2) γ) ^ ((m - τ) * r) := by
    calc ∏ j : Fin (m + 1), F j
        ≤ ∏ j : Fin (m + 1), if j.1 ≤ τ then (partialGallagerBase W ρ₁ γ) ^ r
            else ((1 + η) ^ γ * partialGallagerBase W (1 / 2) γ) ^ r :=
          Finset.prod_le_prod₀ (fun j _ ↦ hF_nn j) (fun j _ ↦ hF_le j)
      _ = (∏ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ j.1 ≤ τ),
              (partialGallagerBase W ρ₁ γ) ^ r) *
            (∏ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ ¬ j.1 ≤ τ),
              ((1 + η) ^ γ * partialGallagerBase W (1 / 2) γ) ^ r) := by
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin (m + 1) ↦ j.1 ≤ τ)]
          congr 1 <;> refine Finset.prod_congr rfl fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]
      _ = ((partialGallagerBase W ρ₁ γ) ^ r) ^ (τ + 1) *
            (((1 + η) ^ γ * partialGallagerBase W (1 / 2) γ) ^ r) ^ (m - τ) := by
          rw [Finset.prod_const, hcard_le, Finset.prod_const, hcard_gt]
      _ = (partialGallagerBase W ρ₁ γ) ^ ((τ + 1) * r) *
            ((1 + η) ^ ((m - τ) * r)) ^ γ * (partialGallagerBase W (1 / 2) γ) ^ ((m - τ) * r) := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul,
            mul_comm r (τ + 1), mul_comm r (m - τ),
            ← Real.rpow_natCast ((1 + η) ^ γ), ← Real.rpow_mul (by linarith),
            mul_comm γ _, Real.rpow_mul (by linarith), Real.rpow_natCast]
          ring
  rw [mul_one] at hbound
  refine hbound.trans ((mul_le_mul_of_nonneg_left hprod_le
    (Real.rpow_nonneg (Nat.cast_nonneg L) _)).trans_eq ?_)
  rw [Real.mul_rpow (Nat.cast_nonneg L) (pow_nonneg (by linarith) _)]; ring

/-- Segmented prefix/suffix Gallager list-error bound using `convPartialErrorExponent`. -/
theorem gallager_list_error_segment_prefix_suffix_le {Y Ω : Type*} [Fintype Y] [Fintype Ω]
    (W : DiscreteChannel (ZMod 2) Y) (μL : PMF Ω) {L m r τ : ℕ} (hτ : τ ≤ m)
    (X : Fin L → Ω → (Fin ((m + 1) * r) → ZMod 2))
    (ρ : Fin (m + 1) → ℝ) (hρ0 : ∀ j, 0 ≤ ρ j) (hρ1 : ∀ j, ρ j ≤ 1)
    {ρ₁ η R₃ : ℝ} (hρ₁0 : 0 ≤ ρ₁) (hρ₁1 : ρ₁ < 1)
    (hρ_ge : ∀ j : Fin (m + 1), j.1 ≤ τ → ρ₁ ≤ ρ j) (hη : 0 ≤ η)
    (hL : (L : ℝ) * (1 + η) ^ ((m - τ) * r) ≤ (2 : ℝ) ^ ((((m - τ) * r : ℕ) : ℝ) * R₃))
    (hX : ∀ i x, (PMF.map (X i) μL x).toReal ≤
      ∏ j : Fin (m + 1), if j.1 ≤ τ
        then ∏ a : Fin r, (bernoulliPMF (ρ j) (hρ0 j) (hρ1 j) (subblockSplit x j a)).toReal
        else ((1 / 2 : ℝ) * (1 + η)) ^ r) :
    ∑ y : Fin ((m + 1) * r) → Y, (dmcExtend ((m + 1) * r) W 0 y).toReal *
      ∑ ω : Ω, (μL ω).toReal *
        (if ∃ i : Fin L,
            dmcExtend ((m + 1) * r) W 0 y ≤ dmcExtend ((m + 1) * r) W (X i ω) y
          then (1 : ℝ) else 0) ≤
    (2 : ℝ) ^ (-((((m + 1) * r : ℕ) : ℝ)) * convPartialErrorExponent W ρ₁ R₃ τ m) := by
  obtain ⟨hP0, hP1⟩ := list_error_prob_bounds W μL X
  rw [convPartialErrorExponent_def]
  refine rpow_neg_sSup_of_forall_gamma ((m + 1) * r) hP0 hP1 fun γ ⟨hγ0, hγ1⟩ ↦ ?_
  have hseg := gallager_list_error_segment_prefix_suffix_le_of_gamma W μL hτ X ρ hρ0 hρ1
    hρ₁0 hρ_ge hη hX hγ0 hγ1
  have hb1 := partialGallagerBase_pos W hρ₁0 hρ₁1 hγ0 hγ1
  have hb2 := partialGallagerBase_pos W (p := 1 / 2) (by norm_num) (by norm_num) hγ0 hγ1
  have hb1_eq : partialGallagerBase W ρ₁ γ = (2 : ℝ) ^ (-partialGallagerE₀ W ρ₁ γ) := by
    rw [partialGallagerE₀_def, neg_neg, Real.rpow_logb zero_lt_two (by norm_num) hb1]
  have hb2_eq : partialGallagerBase W (1 / 2) γ = (2 : ℝ) ^ (-partialGallagerE₀ W (1 / 2) γ) := by
    rw [partialGallagerE₀_def, neg_neg, Real.rpow_logb zero_lt_two (by norm_num) hb2]
  have hL_rpow : ((L : ℝ) * (1 + η) ^ ((m - τ) * r)) ^ γ ≤
      (2 : ℝ) ^ ((((m - τ) * r : ℕ) : ℝ) * (γ * R₃)) := by
    calc ((L : ℝ) * (1 + η) ^ ((m - τ) * r)) ^ γ
        ≤ ((2 : ℝ) ^ ((((m - τ) * r : ℕ) : ℝ) * R₃)) ^ γ :=
          Real.rpow_le_rpow (mul_nonneg (Nat.cast_nonneg L) (pow_nonneg (by linarith) _)) hL hγ0
      _ = (2 : ℝ) ^ ((((m - τ) * r : ℕ) : ℝ) * (γ * R₃)) := by
          rw [← Real.rpow_mul zero_le_two]; congr 1; ring
  have hpow1 : (partialGallagerBase W ρ₁ γ) ^ ((τ + 1) * r) =
      (2 : ℝ) ^ (-((((τ + 1) * r : ℕ) : ℝ)) * partialGallagerE₀ W ρ₁ γ) := by
    rw [hb1_eq, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; congr 1; ring
  have hpow2 : (partialGallagerBase W (1 / 2) γ) ^ ((m - τ) * r) =
      (2 : ℝ) ^ (-((((m - τ) * r : ℕ) : ℝ)) * partialGallagerE₀ W (1 / 2) γ) := by
    rw [hb2_eq, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; congr 1; ring
  have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
  have hτm : ((m - τ : ℕ) : ℝ) = (m : ℝ) - (τ : ℝ) := Nat.cast_sub hτ
  have hexp : (((m - τ) * r : ℕ) : ℝ) * (γ * R₃) +
        (-((((τ + 1) * r : ℕ) : ℝ)) * partialGallagerE₀ W ρ₁ γ) +
        (-((((m - τ) * r : ℕ) : ℝ)) * partialGallagerE₀ W (1 / 2) γ) =
      -((((m + 1) * r : ℕ) : ℝ)) * ((((τ : ℝ) + 1) / ((m : ℝ) + 1)) * partialGallagerE₀ W ρ₁ γ +
        (((m : ℝ) - (τ : ℝ)) / ((m : ℝ) + 1)) * (partialGallagerE₀ W (1 / 2) γ - γ * R₃)) := by
    push_cast [hτm]; field_simp; ring
  refine hseg.trans ((mul_le_mul (mul_le_mul hL_rpow hpow1.le (pow_nonneg hb1.le _)
    (Real.rpow_nonneg zero_le_two _)) hpow2.le (pow_nonneg hb2.le _)
    (mul_nonneg (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg zero_le_two _))).trans_eq ?_)
  rw [← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two, hexp]

end SegmentedConvListError

end Papers.arxiv_2402_13603

end
