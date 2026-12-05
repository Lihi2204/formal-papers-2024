module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Dütting, Federico Fusco, Silvio
   Lattanzi, Ashkan Norouzi-Fard, Morteza Zadimoghaddam, "Consistent Submodular Maximization",
   arXiv:2405.19977, https://arxiv.org/abs/2405.19977. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19977.ChasingLocalOpt
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Approximation Guarantee and Formalization-Note Counterexamples for Chasing-Local-Opt

This module completes Section 5 (`sec:eswapping`) of *Consistent Submodular Maximization*
(`arXiv:2405.19977`) by proving Theorem `thm:eswapping` (the `(φ + 1 + 9ε)`-approximation and
`(⌈(1/ε) log_φ(12/ε)⌉ + 1)`-consistency of `Chasing-Local-Opt`), together with the two public
counterexample theorems documenting the typographical/boundary discrepancies in Claims
`cl:telescopic` (`main.tex:431`) and `cl:local1` (`main.tex:460`) and a concrete non-vacuity
witness.

## Main results

* `Papers.arxiv_2405_19977.chasing_local1_of_not_localOpt`: Claim `cl:local1` unconditionally
  for all `k > 0` and `ε ∈ (0, 1)` whenever `S_t` is not a local optimum.
* `Papers.arxiv_2405_19977.chasing_approx`: Theorem `thm:eswapping` (`(φ + 1 + 9ε)`-approx).
* `Papers.arxiv_2405_19977.chasing_consistent_and_approx`: full combined Theorem `thm:eswapping`.
* `Papers.arxiv_2405_19977.chasing_approx_numerical`: numerical `(2.619 + 9ε)`-approx corollary.
* `Papers.arxiv_2405_19977.counterexample_claim_telescopic_literal`,
  `Papers.arxiv_2405_19977.counterexample_claim_local1_literal`: compiling counterexamples
  supporting `README.md` `## Formalization Notes`.
* `Papers.arxiv_2405_19977.chasing_nonvacuity_witness`: concrete intended-domain witness.
-/

public section

namespace Papers.arxiv_2405_19977

open Cslib.Algorithms.Lean.Submodular

/-! ## Main approximation proof (`thm:eswapping`) -/

section MainTheorem

variable {α : Type*} [DecidableEq α]

/-- Unconditional intermediate inequality of Claim 5.6 (`cl:local2`): if `S_τ` is a local optimum,
then `f(OPT_t) - φ * f(S_τ) ≤ f(I ∪ A)`. -/
theorem chasing_local2_via_union {f : Finset α → ℝ} {k : ℕ} (hk : 0 < k) (hf0 : f ∅ = 0)
    (hmono : Monotone f) (hsub : IsSubmodular f) (ε : ℝ) (stream : List α)
    {τ t : ℕ}
    (hloc : IsLocalOptimum f k (stream.take τ).toFinset (chasingSolAt f k ε stream τ)) :
    optValue f k (stream.take t).toFinset -
        Real.goldenRatio * f (chasingSolAt f k ε stream τ) ≤
      f (chasingInserted stream τ t ∪ chasingVisited f k ε stream τ t) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  set V_τ := (stream.take τ).toFinset
  set V_t := (stream.take t).toFinset
  set S_τ := chasingSolAt f k ε stream τ
  set IA := chasingInserted stream τ t ∪ chasingVisited f k ε stream τ t
  have hS_τ_sub_IA : S_τ ⊆ IA :=
    (chasingSolAt_subset_chasingVisited f k ε stream τ t).trans Finset.subset_union_right
  have hfS_τ_nonneg : 0 ≤ f S_τ := nonneg_of_empty_nonneg_of_monotone hf0.ge hmono S_τ
  have hφk_nonneg : 0 ≤ (Real.goldenRatio / (k : ℝ)) * f S_τ :=
    mul_nonneg (div_nonneg Real.goldenRatio_pos.le hk_pos.le) hfS_τ_nonneg
  rw [sub_le_iff_le_add, optValue_le_iff]
  intro O hO_sub hO_card
  have hO_union : O ∪ IA = (O ∩ V_τ) ∪ IA := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, IA, mem_chasingInserted_iff]
    constructor
    · rintro (hxO | hxIA)
      · by_cases hxτ : x ∈ V_τ
        · exact Or.inl ⟨hxO, hxτ⟩
        · exact Or.inr (Or.inl ⟨hO_sub hxO, hxτ⟩)
      · exact Or.inr hxIA
    · rintro (⟨hxO, _⟩ | hxIA)
      · exact Or.inl hxO
      · exact Or.inr hxIA
  have h1 : f O - f IA ≤ f (IA ∪ (O ∩ V_τ)) - f IA := by
    rw [Finset.union_comm IA (O ∩ V_τ), ← hO_union]
    exact sub_le_sub_right (hmono Finset.subset_union_left) (f IA)
  have h2 : f (IA ∪ (O ∩ V_τ)) - f IA ≤ ∑ x ∈ O ∩ V_τ, marginalGain f IA x := by
    refine (hsub.sub_le_sum_marginalGain_sdiff IA (O ∩ V_τ)).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
      fun x _ _ ↦ marginalGain_nonneg_of_monotone hmono IA x
  have h3 : ∑ x ∈ O ∩ V_τ, marginalGain f IA x ≤ ∑ x ∈ O ∩ V_τ, marginalGain f S_τ x :=
    Finset.sum_le_sum fun x _ ↦ hsub.marginalGain_le_of_monotone hmono x hS_τ_sub_IA
  have h4 : ∑ x ∈ O ∩ V_τ, marginalGain f S_τ x ≤
      ∑ _x ∈ O ∩ V_τ, (Real.goldenRatio / (k : ℝ)) * f S_τ :=
    Finset.sum_le_sum fun x hx ↦ (hloc.apply (Finset.mem_inter.mp hx).2).le
  have hcard_le : ((O ∩ V_τ).card : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast (Finset.card_le_card Finset.inter_subset_left).trans hO_card
  have h5 : ∑ _x ∈ O ∩ V_τ, (Real.goldenRatio / (k : ℝ)) * f S_τ ≤ Real.goldenRatio * f S_τ := by
    rw [Finset.sum_const, nsmul_eq_mul]
    calc
      ((O ∩ V_τ).card : ℝ) * ((Real.goldenRatio / (k : ℝ)) * f S_τ)
          ≤ (k : ℝ) * ((Real.goldenRatio / (k : ℝ)) * f S_τ) :=
            mul_le_mul_of_nonneg_right hcard_le hφk_nonneg
      _ = Real.goldenRatio * f S_τ := by field_simp
  linarith

/-- **Claim 5.6 (`cl:local2`)**: Unconditionally for all `k > 0`, `ε > 0`, and
`τ ≤ t ≤ stream.length` with `t - τ ≤ ⌈ε * k⌉`: if `S_τ` is a local optimum, then
`f(OPT_t) - φ * f(S_τ) ≤ (1 + 4ε) * f(S_t) + ∑_{ℓ=1}^L f(r_ℓ | A_{ℓ-1} \ {r_ℓ})`. -/
theorem chasing_local2 {f : Finset α → ℝ} {k : ℕ} (hk : 0 < k) (hf0 : f ∅ = 0)
    (hmono : Monotone f) (hsub : IsSubmodular f) {ε : ℝ} (hε0 : 0 < ε) (stream : List α)
    {τ t : ℕ} (hτt : τ ≤ t) (ht : t ≤ stream.length)
    (hgap : t - τ ≤ Nat.ceil (ε * (k : ℝ)))
    (hloc : IsLocalOptimum f k (stream.take τ).toFinset (chasingSolAt f k ε stream τ)) :
    optValue f k (stream.take t).toFinset -
        Real.goldenRatio * f (chasingSolAt f k ε stream τ) ≤
      (1 + 4 * ε) * f (chasingSolAt f k ε stream t) +
        chasingRemovedGainSum f (chasingRangeTrace f k ε stream τ t) := by
  by_cases hεk : 1 ≤ ε * (k : ℝ)
  · exact (chasing_local2_via_union hk hf0 hmono hsub ε stream hloc).trans
      (chasing_local1_of_one_le_eps_mul_k hk hf0 hmono hsub hε0 hεk stream hτt ht hgap)
  · push Not at hεk
    have hceil1 : Nat.ceil (ε * (k : ℝ)) = 1 := by
      apply le_antisymm
      · exact Nat.ceil_le.mpr (by exact_mod_cast hεk.le)
      · exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (mul_pos hε0 (Nat.cast_pos.mpr hk))).ne'
    rw [hceil1] at hgap
    by_cases hτ_eq : τ = t
    · subst hτ_eq
      have hopt := optValue_le_of_isLocalOptimum hk hf0 hmono hsub hloc
      have hrem : chasingRemovedGainSum f (chasingRangeTrace f k ε stream τ τ) = 0 := by
        rw [chasingRangeTrace_of_le f k ε stream le_rfl, chasingRemovedGainSum_nil]
      have hfS_nonneg : 0 ≤ f (chasingSolAt f k ε stream τ) :=
        nonneg_of_empty_nonneg_of_monotone hf0.ge hmono _
      rw [hrem, add_zero]
      nlinarith
    · have ht_eq : t = τ + 1 := by omega
      subst ht_eq
      have hτ_lt : τ < stream.length := by omega
      by_cases hpass : (Real.goldenRatio / (k : ℝ)) * f (chasingSolAt f k ε stream τ) ≤
          marginalGain f (chasingSolAt f k ε stream τ) stream[τ]
      · have hrej0 : chasingRejectedGainSum f k ε stream τ (τ + 1) = 0 := by
          rw [chasingRejectedGainSum_succ_of_pass f k ε stream le_rfl hτ_lt hpass,
            chasingRejectedGainSum_of_le f k ε stream le_rfl]
        have h1 := chasing_local2_via_union (t := τ + 1) hk hf0 hmono hsub ε stream hloc
        have h2 := chasing_local1_exact hk hf0 hmono hsub ε stream (Nat.le_succ τ) ht
        rw [hrej0, add_zero] at h2
        have hfS_nonneg : 0 ≤ f (chasingSolAt f k ε stream (τ + 1)) :=
          nonneg_of_empty_nonneg_of_monotone hf0.ge hmono _
        nlinarith
      · push Not at hpass
        have hV_eq : (stream.take (τ + 1)).toFinset =
            insert stream[τ] (stream.take τ).toFinset :=
          toFinset_take_succ stream hτ_lt
        have hloc_next : IsLocalOptimum f k (stream.take (τ + 1)).toFinset
            (chasingSolAt f k ε stream τ) := by
          refine isLocalOptimum_of_forall fun x hx ↦ ?_
          rw [hV_eq] at hx
          rcases Finset.mem_insert.mp hx with rfl | hx_prev
          · exact hpass
          · exact hloc.apply hx_prev
        have hsol_eq : chasingSolAt f k ε stream (τ + 1) = chasingSolAt f k ε stream τ := by
          rw [chasingSolAt_eq_state_solution, chasingStateAt_succ f k ε stream hτ_lt,
            chasingStep_of_fail f k ε _ _ (by rw [← chasingSolAt_eq_state_solution]; exact hpass)]
          dsimp only
          rw [chasingStateAt_seen, ← hV_eq, ← chasingSolAt_eq_state_solution]
          exact chasingInnerLoop_of_localOpt (chasingExtraSwaps ε) hloc_next
        have hopt := optValue_le_of_isLocalOptimum hk hf0 hmono hsub hloc_next
        have hrem_nonneg : 0 ≤ chasingRemovedGainSum f
            (chasingRangeTrace f k ε stream τ (τ + 1)) :=
          chasingRemovedGainSum_nonneg hmono _
        have hfS_nonneg : 0 ≤ f (chasingSolAt f k ε stream τ) :=
          nonneg_of_empty_nonneg_of_monotone hf0.ge hmono _
        rw [hsol_eq]
        nlinarith

private theorem bernoulli_logb_bound {k L : ℕ} (hk : 0 < k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hL : (k : ℝ) * Real.logb Real.goldenRatio (12 / ε) ≤ (L : ℝ)) :
    12 / ε ≤ (1 + (Real.goldenRatio - 1) / (k : ℝ)) ^ L := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hφ_gt1 : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  have hφ_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have h12_gt1 : 1 < 12 / ε := by rw [one_lt_div hε0]; linarith
  have h12_pos : 0 < 12 / ε := by positivity
  set b : ℝ := 1 + (Real.goldenRatio - 1) / (k : ℝ)
  have hstep_nonneg : 0 ≤ (Real.goldenRatio - 1) / (k : ℝ) :=
    div_nonneg (by linarith) hk_pos.le
  have hb_ge1 : 1 ≤ b := by linarith
  have hb_pos : 0 < b := by linarith
  have hbern : Real.goldenRatio ≤ b ^ k := by
    have h := one_add_mul_le_pow (a := (Real.goldenRatio - 1) / (k : ℝ)) (by linarith) k
    have heq : 1 + (k : ℝ) * ((Real.goldenRatio - 1) / (k : ℝ)) = Real.goldenRatio := by
      field_simp
      ring
    rwa [heq] at h
  set y : ℝ := Real.logb Real.goldenRatio (12 / ε)
  have hy_nonneg : 0 ≤ y := Real.logb_nonneg hφ_gt1 h12_gt1.le
  calc
    12 / ε = Real.goldenRatio ^ y :=
      (Real.rpow_logb hφ_pos (ne_of_gt hφ_gt1) h12_pos).symm
    _ ≤ (b ^ (k : ℝ)) ^ y := by
      refine Real.rpow_le_rpow hφ_pos.le ?_ hy_nonneg
      simpa only [Real.rpow_natCast] using hbern
    _ = b ^ ((k : ℝ) * y) := (Real.rpow_mul hb_pos.le (k : ℝ) y).symm
    _ ≤ b ^ (L : ℝ) := Real.rpow_le_rpow_of_exponent_le hb_ge1 hL
    _ = b ^ L := Real.rpow_natCast b L

private theorem chasingRangeTrace_length_ge {f : Finset α → ℝ} {k : ℕ} (ε : ℝ) (stream : List α)
    {τ t : ℕ} (hτt : τ ≤ t) (ht : t ≤ stream.length)
    (hnotloc : ∀ s, τ < s → s ≤ t →
      ¬ IsLocalOptimum f k (stream.take s).toFinset (chasingSolAt f k ε stream s)) :
    (t - τ) * chasingExtraSwaps ε ≤ (chasingRangeTrace f k ε stream τ t).length := by
  induction t with
  | zero =>
    have hτ0 : τ = 0 := by omega
    subst hτ0
    simp
  | succ t ih =>
    by_cases hτ_eq : τ = t + 1
    · subst hτ_eq
      simp
    · have hτ_le : τ ≤ t := by omega
      have ht_lt : t < stream.length := by omega
      have hih := ih hτ_le (by omega) (fun s h1 h2 ↦ hnotloc s h1 (by omega))
      have hnot_top := hnotloc (t + 1) (by omega) le_rfl
      have hV_eq : (stream.take (t + 1)).toFinset =
          insert stream[t] (chasingStateAt f k ε stream t).seen := by
        rw [chasingStateAt_seen]
        exact toFinset_take_succ stream ht_lt
      have hstep_len : chasingExtraSwaps ε ≤
          (chasingStepTrace f k ε (chasingStateAt f k ε stream t) stream[t]).length := by
        have hsol_next : chasingSolAt f k ε stream (t + 1) =
            (chasingStep f k ε (chasingStateAt f k ε stream t) stream[t]).solution := by
          rw [chasingSolAt_eq_state_solution, chasingStateAt_succ f k ε stream ht_lt]
        rw [hsol_next, hV_eq] at hnot_top
        exact chasingStepTrace_length_ge_of_not_localOpt f k ε _ _ hnot_top
      rw [chasingRangeTrace_succ_of_mem f k ε stream hτ_le ht_lt, List.length_append]
      have hsub_nat : t + 1 - τ = (t - τ) + 1 := by omega
      rw [hsub_nat, Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add hih hstep_len

private theorem exists_localOpt_before {f : Finset α → ℝ} {k : ℕ} (hk : 0 < k) (hf0 : f ∅ = 0)
    (hmono : Monotone f) (hsub : IsSubmodular f) (ε : ℝ) (stream : List α)
    {t : ℕ} (ht : t ≤ stream.length)
    (hopt_pos : 0 < optValue f k (stream.take t).toFinset) :
    ∃ u, 1 ≤ u ∧ u ≤ t ∧
      IsLocalOptimum f k (stream.take u).toFinset (chasingSolAt f k ε stream u) := by
  classical
  have hEx_pos : ∃ s, s < t ∧ 0 < f (stream.take (s + 1)).toFinset := by
    obtain ⟨O, hO_sub, _, hO_eq⟩ := exists_optSet f k (stream.take t).toFinset
    have hft_pos : 0 < f (stream.take t).toFinset :=
      lt_of_lt_of_le (hO_eq ▸ hopt_pos) (hmono hO_sub)
    have ht_pos : 0 < t := by
      by_contra h0
      have ht0 : t = 0 := by omega
      subst ht0
      simp [hf0] at hft_pos
    exact ⟨t - 1, by omega, by rwa [Nat.sub_add_cancel ht_pos]⟩
  let s₀ := Nat.find hEx_pos
  have hs₀_spec : s₀ < t ∧ 0 < f (stream.take (s₀ + 1)).toFinset := Nat.find_spec hEx_pos
  have hs₀_lt : s₀ < stream.length := lt_of_lt_of_le hs₀_spec.1 ht
  have hf_prev0 : f (stream.take s₀).toFinset = 0 := by
    have hnonneg : 0 ≤ f (stream.take s₀).toFinset :=
      nonneg_of_empty_nonneg_of_monotone hf0.ge hmono _
    by_cases hs₀0 : s₀ = 0
    · simp [hs₀0, hf0]
    · have hnot : ¬ (s₀ - 1 < t ∧ 0 < f (stream.take (s₀ - 1 + 1)).toFinset) :=
        Nat.find_min hEx_pos (by omega)
      have hle : f (stream.take s₀).toFinset ≤ 0 := by
        by_contra hgt
        push Not at hgt
        exact hnot ⟨by omega, by rwa [Nat.sub_add_cancel (by omega)]⟩
      linarith
  have hV_eq : (stream.take (s₀ + 1)).toFinset =
      insert stream[s₀] (stream.take s₀).toFinset :=
    toFinset_take_succ stream hs₀_lt
  have hsing_pos : 0 < f {stream[s₀]} := by
    have hsubadd : f (stream.take (s₀ + 1)).toFinset ≤
        f {stream[s₀]} + f (stream.take s₀).toFinset := by
      have h := subadditive_of_isSubmodular hf0 hmono hsub {stream[s₀]} (stream.take s₀).toFinset
      rwa [Finset.singleton_union, ← hV_eq] at h
    linarith
  have hfS_prev0 : f (chasingSolAt f k ε stream s₀) = 0 := by
    have hfeas := (chasing_feasible hk hf0 hsub ε stream).apply (show s₀ ≤ stream.length by omega)
    have hsub_s₀ : chasingSolAt f k ε stream s₀ ⊆ (stream.take s₀).toFinset := by
      rw [chasingSolAt_eq_run]
      exact hfeas.subset
    have hle : f (chasingSolAt f k ε stream s₀) ≤ f (stream.take s₀).toFinset := hmono hsub_s₀
    have hge : 0 ≤ f (chasingSolAt f k ε stream s₀) :=
      nonneg_of_empty_nonneg_of_monotone hf0.ge hmono _
    linarith
  have hpass : (Real.goldenRatio / (k : ℝ)) * f (chasingSolAt f k ε stream s₀) ≤
      marginalGain f (chasingSolAt f k ε stream s₀) stream[s₀] := by
    rw [hfS_prev0, mul_zero]
    exact marginalGain_nonneg_of_monotone hmono _ _
  have hS1_pos : 0 < f (minSwap f k (chasingSolAt f k ε stream s₀) stream[s₀]) :=
    lt_of_lt_of_le hsing_pos
      (hmono (Finset.singleton_subset_iff.mpr (mem_minSwap_self f k _ _)))
  have hS1_loc : IsLocalOptimum f k (stream.take (s₀ + 1)).toFinset
      (minSwap f k (chasingSolAt f k ε stream s₀) stream[s₀]) := by
    refine isLocalOptimum_of_forall fun y hy ↦ ?_
    have hpos_rhs : 0 < (Real.goldenRatio / (k : ℝ)) *
        f (minSwap f k (chasingSolAt f k ε stream s₀) stream[s₀]) :=
      mul_pos (div_pos Real.goldenRatio_pos (Nat.cast_pos.mpr hk)) hS1_pos
    rw [hV_eq] at hy
    rcases Finset.mem_insert.mp hy with rfl | hy_prev
    · rw [marginalGain_of_mem (mem_minSwap_self f k _ _)]
      exact hpos_rhs
    · have hy_le :
          marginalGain f (minSwap f k (chasingSolAt f k ε stream s₀) stream[s₀]) y ≤ 0 := by
        have h1 : marginalGain f (minSwap f k (chasingSolAt f k ε stream s₀) stream[s₀]) y ≤
            marginalGain f ∅ y :=
          hsub.marginalGain_le_of_monotone hmono y (Finset.empty_subset _)
        have h2 : marginalGain f ∅ y = f {y} := marginalGain_empty_of_map_empty hf0 y
        have h3 : f {y} ≤ f (stream.take s₀).toFinset :=
          hmono (Finset.singleton_subset_iff.mpr hy_prev)
        linarith
      linarith
  have hsol_eq : chasingSolAt f k ε stream (s₀ + 1) =
      minSwap f k (chasingSolAt f k ε stream s₀) stream[s₀] := by
    rw [chasingSolAt_eq_state_solution, chasingStateAt_succ f k ε stream hs₀_lt,
      chasingStep_of_pass f k ε _ _ (by rw [← chasingSolAt_eq_state_solution]; exact hpass)]
    dsimp only
    rw [chasingStateAt_seen, ← hV_eq, ← chasingSolAt_eq_state_solution]
    exact chasingInnerLoop_of_localOpt (chasingExtraSwaps ε) hS1_loc
  refine ⟨s₀ + 1, by omega, by omega, ?_⟩
  rw [hsol_eq]
  exact hS1_loc

/-- **Claim 5.4 (`cl:local1`) whenever `S_t` is not a local optimum**: for all `k > 0` and
`ε ∈ (0, 1)`, if `S_t` is not a local optimum and `τ = max t' (t - ⌈ε k⌉)` where `t'` is the
last local optimum before `t`, then
`f(I ∪ A) ≤ (1 + 4ε) * f(S_t) + ∑_{ℓ=1}^L f(r_ℓ | A_{ℓ-1} \ {r_ℓ})`. -/
theorem chasing_local1_of_not_localOpt {f : Finset α → ℝ} {k : ℕ} (hk : 0 < k) (hf0 : f ∅ = 0)
    (hmono : Monotone f) (hsub : IsSubmodular f) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (stream : List α) {t' t : ℕ} (ht't : t' < t) (ht : t ≤ stream.length)
    (hnotloc_after : ∀ s, t' < s → s ≤ t →
      ¬ IsLocalOptimum f k (stream.take s).toFinset (chasingSolAt f k ε stream s)) :
    let τ := max t' (t - Nat.ceil (ε * (k : ℝ)))
    f (chasingInserted stream τ t ∪ chasingVisited f k ε stream τ t) ≤
      (1 + 4 * ε) * f (chasingSolAt f k ε stream t) +
        chasingRemovedGainSum f (chasingRangeTrace f k ε stream τ t) := by
  intro τ
  have hτt : τ ≤ t := max_le ht't.le (Nat.sub_le t _)
  have hgap : t - τ ≤ Nat.ceil (ε * (k : ℝ)) := by
    have : t - Nat.ceil (ε * (k : ℝ)) ≤ τ := le_max_right _ _
    omega
  by_cases hεk : 1 ≤ ε * (k : ℝ)
  · exact chasing_local1_of_one_le_eps_mul_k hk hf0 hmono hsub hε0 hεk stream hτt ht hgap
  · push Not at hεk
    have hceil1 : Nat.ceil (ε * (k : ℝ)) = 1 := by
      apply le_antisymm
      · exact Nat.ceil_le.mpr (by exact_mod_cast hεk.le)
      · exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (mul_pos hε0 (Nat.cast_pos.mpr hk))).ne'
    have hτ_eq : τ = t - 1 := by
      simp only [τ, hceil1]
      omega
    have ht_eq : t = τ + 1 := by omega
    have hτ_lt : τ < stream.length := by omega
    have hexact := chasing_local1_exact hk hf0 hmono hsub ε stream hτt ht
    have hfS_nonneg : 0 ≤ f (chasingSolAt f k ε stream t) :=
      nonneg_of_empty_nonneg_of_monotone hf0.ge hmono _
    have hrej_le : chasingRejectedGainSum f k ε stream τ t ≤
        (4 * ε) * f (chasingSolAt f k ε stream t) := by
      by_cases hpass : (Real.goldenRatio / (k : ℝ)) * f (chasingSolAt f k ε stream τ) ≤
          marginalGain f (chasingSolAt f k ε stream τ) stream[τ]
      · have hrej0 : chasingRejectedGainSum f k ε stream τ t = 0 := by
          rw [ht_eq, chasingRejectedGainSum_succ_of_pass f k ε stream le_rfl hτ_lt hpass,
            chasingRejectedGainSum_of_le f k ε stream le_rfl]
        rw [hrej0]
        positivity
      · push Not at hpass
        have hL_ge : chasingExtraSwaps ε ≤ (chasingRangeTrace f k ε stream τ t).length := by
          have h := chasingRangeTrace_length_ge ε stream hτt ht
            (fun s h1 h2 ↦ hnotloc_after s (by omega) h2)
          have h1 : t - τ = 1 := by omega
          simpa only [h1, Nat.one_mul] using h
        have hN_ge : (k : ℝ) * Real.logb Real.goldenRatio (12 / ε) ≤
            ((chasingRangeTrace f k ε stream τ t).length : ℝ) := by
          have hlog_nonneg : 0 ≤ Real.logb Real.goldenRatio (12 / ε) :=
            Real.logb_nonneg Real.one_lt_goldenRatio (by rw [one_le_div hε0]; linarith)
          have h1 : (k : ℝ) ≤ 1 / ε := by
            rw [le_div_iff₀ hε0]
            linarith
          calc
            (k : ℝ) * Real.logb Real.goldenRatio (12 / ε)
                ≤ (1 / ε) * Real.logb Real.goldenRatio (12 / ε) :=
                  mul_le_mul_of_nonneg_right h1 hlog_nonneg
            _ ≤ (chasingExtraSwaps ε : ℝ) := le_chasingExtraSwaps ε
            _ ≤ ((chasingRangeTrace f k ε stream τ t).length : ℝ) := Nat.cast_le.mpr hL_ge
        have hmult := chasing_multiplicative hk hf0 hmono hsub ε stream hτt ht
        have hbern := bernoulli_logb_bound hk hε0 hε1 hN_ge
        have hfS_τ_nonneg : 0 ≤ f (chasingSolAt f k ε stream τ) :=
          nonneg_of_empty_nonneg_of_monotone hf0.ge hmono _
        have h12 : (12 / ε) * f (chasingSolAt f k ε stream τ) ≤
            f (chasingSolAt f k ε stream t) :=
          (mul_le_mul_of_nonneg_right hbern hfS_τ_nonneg).trans hmult
        have hfS_τ_le : f (chasingSolAt f k ε stream τ) ≤
            (ε / 12) * f (chasingSolAt f k ε stream t) := by
          have hmul := mul_le_mul_of_nonneg_left h12 (show 0 ≤ ε / 12 by positivity)
          have hcancel : (ε / 12) * ((12 / ε) * f (chasingSolAt f k ε stream τ)) =
              f (chasingSolAt f k ε stream τ) := by field_simp
          linarith
        have hrej_val : chasingRejectedGainSum f k ε stream τ t =
            marginalGain f (chasingSolAt f k ε stream τ) stream[τ] := by
          rw [ht_eq, chasingRejectedGainSum_succ_of_fail f k ε stream le_rfl hτ_lt hpass,
            chasingRejectedGainSum_of_le f k ε stream le_rfl, zero_add]
        have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have hφk_le2 : Real.goldenRatio / (k : ℝ) ≤ 2 := by
          rw [div_le_iff₀ (Nat.cast_pos.mpr hk)]
          nlinarith [Real.goldenRatio_lt_two]
        rw [hrej_val]
        calc
          marginalGain f (chasingSolAt f k ε stream τ) stream[τ]
              ≤ (Real.goldenRatio / (k : ℝ)) * f (chasingSolAt f k ε stream τ) := hpass.le
          _ ≤ 2 * f (chasingSolAt f k ε stream τ) :=
                mul_le_mul_of_nonneg_right hφk_le2 hfS_τ_nonneg
          _ ≤ 2 * ((ε / 12) * f (chasingSolAt f k ε stream t)) := by linarith
          _ ≤ (4 * ε) * f (chasingSolAt f k ε stream t) := by nlinarith
    linarith

/-- **Theorem 5.2 (`thm:eswapping`), approximation guarantee**: For every `k > 0`, `ε ∈ (0, 1)`,
normalized monotone submodular `f`, and stream, `Chasing-Local-Opt` maintains a
`(φ + 1 + 9ε)`-approximation at every prefix `t = 1, ..., n`. -/
theorem chasing_approx {f : Finset α → ℝ} {k : ℕ} (hk : 0 < k) (hf0 : f ∅ = 0)
    (hmono : Monotone f) (hsub : IsSubmodular f) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (stream : List α) :
    IsApproxOn f k (Real.goldenRatio + 1 + 9 * ε) (chasingLocalOptAlg f k ε).run stream := by
  classical
  refine isApproxOn_of_forall fun t ht1 ht ↦ ?_
  rw [← chasingSolAt_eq_run]
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    have hfS_t_nonneg : 0 ≤ f (chasingSolAt f k ε stream t) :=
      nonneg_of_empty_nonneg_of_monotone hf0.ge hmono _
    -- Case 0: `OPT_t = 0`.
    by_cases hopt0 : optValue f k (stream.take t).toFinset ≤ 0
    · have hcoef_nonneg : 0 ≤ Real.goldenRatio + 1 + 9 * ε := by
        linarith [Real.goldenRatio_pos]
      exact hopt0.trans (mul_nonneg hcoef_nonneg hfS_t_nonneg)
    push Not at hopt0
    -- Case 1: `S_t` is itself a local optimum.
    by_cases hloc_t : IsLocalOptimum f k (stream.take t).toFinset (chasingSolAt f k ε stream t)
    · have hopt := optValue_le_of_isLocalOptimum hk hf0 hmono hsub hloc_t
      nlinarith
    -- Case 2: `S_t` is not a local optimum and `OPT_t > 0`.
    obtain ⟨u₀, hu₀1, hu₀le, hu₀loc⟩ := exists_localOpt_before hk hf0 hmono hsub ε stream ht hopt0
    have hu₀lt : u₀ < t := lt_of_le_of_ne hu₀le fun h ↦ hloc_t (h ▸ hu₀loc)
    let locSet : Finset ℕ := (Finset.range t).filter
      (fun u ↦ IsLocalOptimum f k (stream.take u).toFinset (chasingSolAt f k ε stream u))
    have hlocSet_ne : locSet.Nonempty :=
      ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu₀lt, hu₀loc⟩⟩
    let t' : ℕ := locSet.max' hlocSet_ne
    have ht'_mem := Finset.mem_filter.mp (Finset.max'_mem locSet hlocSet_ne)
    have ht't : t' < t := Finset.mem_range.mp ht'_mem.1
    have ht'_ge1 : 1 ≤ t' := by
      have hu₀_mem : u₀ ∈ locSet :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu₀lt, hu₀loc⟩
      exact hu₀1.trans (Finset.le_max' locSet u₀ hu₀_mem)
    have ht'_loc : IsLocalOptimum f k (stream.take t').toFinset (chasingSolAt f k ε stream t') :=
      ht'_mem.2
    have hnotloc_after : ∀ s, t' < s → s ≤ t →
        ¬ IsLocalOptimum f k (stream.take s).toFinset (chasingSolAt f k ε stream s) := by
      intro s hs1 hs2 hloc_s
      by_cases hst : s = t
      · exact hloc_t (hst ▸ hloc_s)
      · have hs_mem : s ∈ locSet :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hloc_s⟩
        have hle : s ≤ t' := Finset.le_max' locSet s hs_mem
        omega
    let τ : ℕ := max t' (t - Nat.ceil (ε * (k : ℝ)))
    have hτt : τ ≤ t := max_le ht't.le (Nat.sub_le t _)
    have hτ_ge1 : 1 ≤ τ := ht'_ge1.trans (le_max_left _ _)
    have hgap : t - τ ≤ Nat.ceil (ε * (k : ℝ)) := by
      have : t - Nat.ceil (ε * (k : ℝ)) ≤ τ := le_max_right _ _
      omega
    have htel := chasing_telescopic hk hf0 hmono hsub ε stream hτt ht
    have hφ_sq : Real.goldenRatio * (Real.goldenRatio - 1) = 1 := by
      have := Real.goldenRatio_sq
      nlinarith
    -- Subcase 2a: `S_τ` is a local optimum.
    by_cases hloc_τ : IsLocalOptimum f k (stream.take τ).toFinset (chasingSolAt f k ε stream τ)
    · have hloc2 := chasing_local2 hk hf0 hmono hsub hε0 stream hτt ht hgap hloc_τ
      have hφ_tel := mul_le_mul_of_nonneg_left htel Real.goldenRatio_pos.le
      rw [mul_add, ← mul_assoc, hφ_sq, one_mul] at hφ_tel
      nlinarith
    -- Subcase 2b: `S_τ` is not a local optimum.
    · have hτ_gt_t' : t' < τ := lt_of_le_of_ne (le_max_left _ _) fun h ↦ hloc_τ (h ▸ ht'_loc)
      have hτ_eq : τ = t - Nat.ceil (ε * (k : ℝ)) := by
        have hle : t' ≤ t - Nat.ceil (ε * (k : ℝ)) := by
          by_contra hgt
          push Not at hgt
          have : τ = t' := max_eq_left hgt.le
          omega
        exact max_eq_right hle
      have hτ_lt : τ < t := by
        have hceil_pos : 0 < Nat.ceil (ε * (k : ℝ)) :=
          Nat.ceil_pos.mpr (mul_pos hε0 (Nat.cast_pos.mpr hk))
        omega
      have hgap_eq : t - τ = Nat.ceil (ε * (k : ℝ)) := by omega
      have hL_ge : (t - τ) * chasingExtraSwaps ε ≤
          (chasingRangeTrace f k ε stream τ t).length :=
        chasingRangeTrace_length_ge ε stream hτt ht
          (fun s h1 h2 ↦ hnotloc_after s (by omega) h2)
      have hL_real : (k : ℝ) * Real.logb Real.goldenRatio (12 / ε) ≤
          ((chasingRangeTrace f k ε stream τ t).length : ℝ) := by
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
        have hlog_nonneg : 0 ≤ Real.logb Real.goldenRatio (12 / ε) :=
          Real.logb_nonneg Real.one_lt_goldenRatio (by rw [one_le_div hε0]; linarith)
        have hceil1 : ε * (k : ℝ) ≤ ((t - τ : ℕ) : ℝ) := by
          rw [hgap_eq]
          exact Nat.le_ceil _
        have hceil2 : (1 / ε) * Real.logb Real.goldenRatio (12 / ε) ≤
            (chasingExtraSwaps ε : ℝ) :=
          le_chasingExtraSwaps ε
        calc
          (k : ℝ) * Real.logb Real.goldenRatio (12 / ε)
              = (ε * (k : ℝ)) * ((1 / ε) * Real.logb Real.goldenRatio (12 / ε)) := by
                field_simp
          _ ≤ ((t - τ : ℕ) : ℝ) * (chasingExtraSwaps ε : ℝ) :=
                mul_le_mul hceil1 hceil2 (by positivity) (Nat.cast_nonneg _)
          _ = (((t - τ) * chasingExtraSwaps ε : ℕ) : ℝ) := by rw [Nat.cast_mul]
          _ ≤ ((chasingRangeTrace f k ε stream τ t).length : ℝ) := Nat.cast_le.mpr hL_ge
      have hmult := chasing_multiplicative hk hf0 hmono hsub ε stream hτt ht
      have hbern := bernoulli_logb_bound hk hε0 hε1 hL_real
      have hfS_τ_nonneg : 0 ≤ f (chasingSolAt f k ε stream τ) :=
        nonneg_of_empty_nonneg_of_monotone hf0.ge hmono _
      have h12 : (12 / ε) * f (chasingSolAt f k ε stream τ) ≤
          f (chasingSolAt f k ε stream t) :=
        (mul_le_mul_of_nonneg_right hbern hfS_τ_nonneg).trans hmult
      have hih_τ : optValue f k (stream.take τ).toFinset ≤
          (Real.goldenRatio + 1 + 9 * ε) * f (chasingSolAt f k ε stream τ) :=
        ih τ hτ_lt hτ_ge1 (by omega)
      have hopt_τ_le : optValue f k (stream.take τ).toFinset ≤
          ε * f (chasingSolAt f k ε stream t) := by
        have h12_ge : Real.goldenRatio + 1 + 9 * ε ≤ 12 := by
          linarith [Real.goldenRatio_lt_two]
        have h1 : optValue f k (stream.take τ).toFinset ≤
            12 * f (chasingSolAt f k ε stream τ) :=
          hih_τ.trans (mul_le_mul_of_nonneg_right h12_ge hfS_τ_nonneg)
        have h2 : 12 * f (chasingSolAt f k ε stream τ) ≤
            ε * f (chasingSolAt f k ε stream t) := by
          have hm := mul_le_mul_of_nonneg_left h12 hε0.le
          have hcancel : ε * ((12 / ε) * f (chasingSolAt f k ε stream τ)) =
              12 * f (chasingSolAt f k ε stream τ) := by field_simp
          linarith
        exact h1.trans h2
      have hloc1 := chasing_local1_of_not_localOpt hk hf0 hmono hsub hε0 hε1 stream
        ht't ht hnotloc_after
      have hopt_t_le : optValue f k (stream.take t).toFinset ≤
          optValue f k (stream.take τ).toFinset +
            f (chasingInserted stream τ t ∪ chasingVisited f k ε stream τ t) := by
        rw [optValue_le_iff]
        intro O hO_sub hO_card
        have hO_split : O ⊆ (O ∩ (stream.take τ).toFinset) ∪ chasingInserted stream τ t := by
          intro x hx
          by_cases hxτ : x ∈ (stream.take τ).toFinset
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, hxτ⟩)
          · exact Finset.mem_union_right _ (mem_chasingInserted_iff.mpr ⟨hO_sub hx, hxτ⟩)
        have h1 : f O ≤ f (O ∩ (stream.take τ).toFinset) + f (chasingInserted stream τ t) :=
          (hmono hO_split).trans (subadditive_of_isSubmodular hf0 hmono hsub _ _)
        have h2 : f (O ∩ (stream.take τ).toFinset) ≤ optValue f k (stream.take τ).toFinset :=
          le_optValue Finset.inter_subset_right
            ((Finset.card_le_card Finset.inter_subset_left).trans hO_card)
        have h3 : f (chasingInserted stream τ t) ≤
            f (chasingInserted stream τ t ∪ chasingVisited f k ε stream τ t) :=
          hmono Finset.subset_union_left
        linarith
      have hsum_le : chasingRemovedGainSum f (chasingRangeTrace f k ε stream τ t) ≤
          Real.goldenRatio * f (chasingSolAt f k ε stream t) := by
        have hφ_tel := mul_le_mul_of_nonneg_left htel Real.goldenRatio_pos.le
        rw [mul_add, ← mul_assoc, hφ_sq, one_mul] at hφ_tel
        have hnonneg : 0 ≤ Real.goldenRatio * f (chasingSolAt f k ε stream τ) :=
          mul_nonneg Real.goldenRatio_pos.le hfS_τ_nonneg
        linarith
      nlinarith

/-- Numerical bound `Real.goldenRatio < 1.619` (`thm:eswapping`). -/
theorem goldenRatio_lt_1619 : Real.goldenRatio < 1619 / 1000 := by
  have hsqrt5 : Real.sqrt 5 < 2238 / 1000 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hdef : Real.goldenRatio = (1 + Real.sqrt 5) / 2 := rfl
  linarith

/-- **Theorem 5.2 (`thm:eswapping`)**: `Chasing-Local-Opt` is feasible,
`(chasingExtraSwaps ε + 1)`-consistent (`⌈(1/ε) log_φ(12/ε)⌉ + 1`), and maintains a
`(φ + 1 + 9ε)`-approximation for every `k > 0` and `ε ∈ (0, 1)`. -/
theorem chasing_consistent_and_approx {f : Finset α → ℝ} {k : ℕ} (hk : 0 < k) (hf0 : f ∅ = 0)
    (hmono : Monotone f) (hsub : IsSubmodular f) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (stream : List α) :
    IsOnlineFeasible k (chasingLocalOptAlg f k ε).run stream ∧
    IsConsistentOn (chasingExtraSwaps ε + 1) (chasingLocalOptAlg f k ε).run stream ∧
    IsApproxOn f k (Real.goldenRatio + 1 + 9 * ε) (chasingLocalOptAlg f k ε).run stream :=
  ⟨chasing_feasible hk hf0 hsub ε stream,
    chasing_consistent f k ε stream,
    chasing_approx hk hf0 hmono hsub hε0 hε1 stream⟩

/-- Numerical corollary of Theorem `thm:eswapping`: `(2.619 + 9ε)`-approximation. -/
theorem chasing_approx_numerical {f : Finset α → ℝ} {k : ℕ} (hk : 0 < k) (hf0 : f ∅ = 0)
    (hmono : Monotone f) (hsub : IsSubmodular f) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (stream : List α) :
    IsApproxOn f k (2619 / 1000 + 9 * ε) (chasingLocalOptAlg f k ε).run stream := by
  refine isApproxOn_of_forall fun t ht1 ht2 ↦ ?_
  have h := (chasing_approx hk hf0 hmono hsub hε0 hε1 stream).apply ht1 ht2
  have hf_nonneg : 0 ≤ f ((chasingLocalOptAlg f k ε).run (stream.take t)) :=
    nonneg_of_empty_nonneg_of_monotone hf0.ge hmono _
  have hlt := goldenRatio_lt_1619
  nlinarith

end MainTheorem

/-! ## Case-1 formalization-note counterexamples and non-vacuity witness -/

section CounterexamplesAndWitness

/-- **Formalization note counterexample (Claim `cl:telescopic`, `main.tex:431`)**:
The display in `main.tex:431` writes `f(s_ℓ | A_{ℓ-1} - r_ℓ)` instead of `f(r_ℓ | A_{ℓ-1} - r_ℓ)`
(whereas its proof at `main.tex:449` and downstream uses at `main.tex:524,550` use `r_ℓ`).
On the 2-element additive instance with `k = 1`, `w(0) = 1`, `w(1) = 1.62`, `ε = 1/2`, `τ = 1`,
`t = 2`, the literal `s_ℓ` inequality fails (`1.62 < 1 + (φ - 1) * 1.62`). -/
theorem counterexample_claim_telescopic_literal :
    ∃ (f : Finset (Fin 2) → ℝ) (stream : List (Fin 2)) (ε : ℝ),
      0 < ε ∧ ε < 1 ∧ f ∅ = 0 ∧ Monotone f ∧ IsSubmodular f ∧
      let tr := chasingRangeTrace f 1 ε stream 1 2
      let literalRhs := f (chasingSolAt f 1 ε stream 1) +
        (Real.goldenRatio - 1) *
          (tr.map (fun sw ↦ match sw.removed with
            | none => marginalGain f sw.before sw.inserted
            | some r => marginalGain f (sw.before.erase r) sw.inserted)).sum
      f (chasingSolAt f 1 ε stream 2) < literalRhs := by
  classical
  let w : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 162 / 100
  let f : Finset (Fin 2) → ℝ := modularSum w
  let stream : List (Fin 2) := [0, 1]
  have hw_nonneg : ∀ i : Fin 2, 0 ≤ w i := fun i ↦ by fin_cases i <;> norm_num [w]
  have hf0 : f ∅ = 0 := modularSum_empty w
  have hmono : Monotone f := monotone_modularSum hw_nonneg
  have hsub : IsSubmodular f := isSubmodular_modularSum w
  have hf_sing0 : f {0} = 1 := by simp [f, modularSum, w]
  have hf_sing1 : f {1} = 162 / 100 := by simp [f, modularSum, w]
  have hf_pair : f {0, 1} = 262 / 100 := by
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    simp [f, modularSum, w, Finset.sum_pair h01]
    norm_num
  have hφ_lt : Real.goldenRatio < 162 / 100 := by
    have h := goldenRatio_lt_1619
    linarith
  have hφ_gt : (161 / 100 : ℝ) < Real.goldenRatio := by
    have hsqrt5 : (222 / 100 : ℝ) < Real.sqrt 5 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    have hdef : Real.goldenRatio = (1 + Real.sqrt 5) / 2 := rfl
    linarith
  have hS1_loc : IsLocalOptimum f 1 ({0} : Finset (Fin 2)) {0} := by
    refine isLocalOptimum_of_forall fun x hx ↦ ?_
    rw [Finset.mem_singleton.mp hx, marginalGain_of_mem (Finset.mem_singleton_self 0), hf_sing0]
    have := Real.goldenRatio_pos
    linarith
  have hst1 : chasingStateAt f 1 (1 / 2) stream 1 = ⟨{0}, {0}⟩ := by
    rw [chasingStateAt_succ f 1 (1 / 2) stream (by simp [stream]), chasingStateAt_zero]
    have hpass0 : (Real.goldenRatio / ((1 : ℕ) : ℝ)) * f ∅ ≤ marginalGain f ∅ 0 := by
      simp [hf0, marginalGain, hf_sing0]
    have hms0 : minSwap f 1 ∅ 0 = {0} := minSwap_of_card_lt f (by simp) 0
    have hins0 : insert (0 : Fin 2) (∅ : Finset (Fin 2)) = {0} := by simp
    change chasingStep f 1 (1 / 2) ⟨∅, ∅⟩ 0 = ⟨{0}, {0}⟩
    rw [chasingStep_of_pass f 1 (1 / 2) ⟨∅, ∅⟩ 0 hpass0]
    dsimp only
    rw [hins0, hms0, chasingInnerLoop_of_localOpt _ hS1_loc]
  have hS1_eq : chasingSolAt f 1 (1 / 2) stream 1 = {0} := by
    rw [chasingSolAt_eq_state_solution, hst1]
  have hrem0 : minSwapRemoved f 1 ({0} : Finset (Fin 2)) = some 0 :=
    minSwapRemoved_singleton hf0 hsub 0
  have hms1 : minSwap f 1 ({0} : Finset (Fin 2)) 1 = {1} :=
    minSwap_singleton hf0 hsub 0 1
  have hS2_loc : IsLocalOptimum f 1 ({0, 1} : Finset (Fin 2)) {1} := by
    refine isLocalOptimum_of_forall fun x hx ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · have hmg : marginalGain f {1} 0 = 1 := by
        have h01 : insert (0 : Fin 2) ({1} : Finset (Fin 2)) = {0, 1} := rfl
        rw [marginalGain, h01, hf_pair, hf_sing1]
        norm_num
      rw [hmg, hf_sing1]
      simp only [Nat.cast_one, div_one]
      nlinarith
    · rw [marginalGain_of_mem (Finset.mem_singleton_self 1), hf_sing1]
      have := Real.goldenRatio_pos
      positivity
  have hpass1 : (Real.goldenRatio / ((1 : ℕ) : ℝ)) * f {0} ≤ marginalGain f {0} 1 := by
    have hmg : marginalGain f {0} 1 = 162 / 100 := by
      have h10 : insert (1 : Fin 2) ({0} : Finset (Fin 2)) = {0, 1} := by ext x; simp [or_comm]
      rw [marginalGain, h10, hf_pair, hf_sing0]
      norm_num
    rw [hmg, hf_sing0]
    simp only [Nat.cast_one, div_one, mul_one]
    linarith
  have hV2 : insert (1 : Fin 2) ({0} : Finset (Fin 2)) = {0, 1} := by ext x; simp [or_comm]
  have hinner_tr : chasingInnerTrace f 1 ({0, 1} : Finset (Fin 2))
      (chasingExtraSwaps (1 / 2)) {1} = [] :=
    chasingInnerTrace_of_localOpt _ hS2_loc
  have htr : chasingRangeTrace f 1 (1 / 2) stream 1 2 = [⟨{0}, 1, some 0, {1}⟩] := by
    rw [chasingRangeTrace_succ_of_mem f 1 (1 / 2) stream le_rfl (by simp [stream]),
      chasingRangeTrace_of_le f 1 (1 / 2) stream le_rfl, List.nil_append, hst1]
    change chasingStepTrace f 1 (1 / 2) ⟨{0}, {0}⟩ 1 = _
    rw [chasingStepTrace_of_pass f 1 (1 / 2) ⟨{0}, {0}⟩ 1 hpass1]
    dsimp only
    rw [hrem0, hms1, hV2, hinner_tr]
  have hS2_eq : chasingSolAt f 1 (1 / 2) stream 2 = {1} := by
    rw [chasingSolAt_eq_state_solution, chasingStateAt_succ f 1 (1 / 2) stream (by simp [stream]),
      hst1]
    change (chasingStep f 1 (1 / 2) ⟨{0}, {0}⟩ 1).solution = {1}
    rw [chasingStep_of_pass f 1 (1 / 2) ⟨{0}, {0}⟩ 1 hpass1]
    dsimp only
    rw [hms1, hV2, chasingInnerLoop_of_localOpt _ hS2_loc]
  refine ⟨f, stream, 1 / 2, by norm_num, by norm_num, hf0, hmono, hsub, ?_⟩
  dsimp only
  rw [htr, hS1_eq, hS2_eq]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Finset.erase_singleton, marginalGain_empty_of_map_empty hf0, hf_sing0, hf_sing1]
  nlinarith

/-- **Formalization note counterexample (Claim `cl:local1`, `main.tex:460`)**:
When `ε * k < 1` and `S_t` is a local optimum, the literal inequality
`f(I ∪ A) ≤ (1 + 4ε) * f(S_t) + ∑_{ℓ=1}^L f(r_ℓ | A_{ℓ-1} \ {r_ℓ})` fails: the proof at
`main.tex:475` bounds `|I| ≤ ⌈ε k⌉` by `2 ε k`, which requires `ε k ≥ 1`.
On the 2-element additive instance with `k = 1`, `ε = 1/100`, `w(0) = 1`, `w(1) = 3/2`,
`S_1 = S_2 = {0}`, `L = 0`, `f(I ∪ A) = 5/2 > (1 + 4/100) * 1`. -/
theorem counterexample_claim_local1_literal :
    ∃ (f : Finset (Fin 2) → ℝ) (stream : List (Fin 2)) (ε : ℝ),
      0 < ε ∧ ε < 1 ∧ f ∅ = 0 ∧ Monotone f ∧ IsSubmodular f ∧
      IsLocalOptimum f 1 (stream.take 1).toFinset (chasingSolAt f 1 ε stream 1) ∧
      (1 + 4 * ε) * f (chasingSolAt f 1 ε stream 2) +
          chasingRemovedGainSum f (chasingRangeTrace f 1 ε stream 1 2) <
        f (chasingInserted stream 1 2 ∪ chasingVisited f 1 ε stream 1 2) := by
  classical
  let w : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 3 / 2
  let f : Finset (Fin 2) → ℝ := modularSum w
  let stream : List (Fin 2) := [0, 1]
  have hw_nonneg : ∀ i : Fin 2, 0 ≤ w i := fun i ↦ by fin_cases i <;> norm_num [w]
  have hf0 : f ∅ = 0 := modularSum_empty w
  have hmono : Monotone f := monotone_modularSum hw_nonneg
  have hsub : IsSubmodular f := isSubmodular_modularSum w
  have hf_sing0 : f {0} = 1 := by simp [f, modularSum, w]
  have hf_pair : f {0, 1} = 5 / 2 := by
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    simp [f, modularSum, w, Finset.sum_pair h01]
    norm_num
  have hφ_gt : (3 / 2 : ℝ) < Real.goldenRatio := by
    have hsqrt5 : (2 : ℝ) < Real.sqrt 5 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    have hdef : Real.goldenRatio = (1 + Real.sqrt 5) / 2 := rfl
    linarith
  have hS1_loc : IsLocalOptimum f 1 ({0} : Finset (Fin 2)) {0} := by
    refine isLocalOptimum_of_forall fun x hx ↦ ?_
    rw [Finset.mem_singleton.mp hx, marginalGain_of_mem (Finset.mem_singleton_self 0), hf_sing0]
    have := Real.goldenRatio_pos
    linarith
  have hst1 : chasingStateAt f 1 (1 / 100) stream 1 = ⟨{0}, {0}⟩ := by
    rw [chasingStateAt_succ f 1 (1 / 100) stream (by simp [stream]), chasingStateAt_zero]
    have hpass0 : (Real.goldenRatio / ((1 : ℕ) : ℝ)) * f ∅ ≤ marginalGain f ∅ 0 := by
      simp [hf0, marginalGain, hf_sing0]
    have hms0 : minSwap f 1 ∅ 0 = {0} := minSwap_of_card_lt f (by simp) 0
    have hins0 : insert (0 : Fin 2) (∅ : Finset (Fin 2)) = {0} := by simp
    change chasingStep f 1 (1 / 100) ⟨∅, ∅⟩ 0 = ⟨{0}, {0}⟩
    rw [chasingStep_of_pass f 1 (1 / 100) ⟨∅, ∅⟩ 0 hpass0]
    dsimp only
    rw [hins0, hms0, chasingInnerLoop_of_localOpt _ hS1_loc]
  have hS1_eq : chasingSolAt f 1 (1 / 100) stream 1 = {0} := by
    rw [chasingSolAt_eq_state_solution, hst1]
  have hfail1 : marginalGain f {0} 1 < (Real.goldenRatio / ((1 : ℕ) : ℝ)) * f {0} := by
    have hmg : marginalGain f {0} 1 = 3 / 2 := by
      have h10 : insert (1 : Fin 2) ({0} : Finset (Fin 2)) = {0, 1} := by ext x; simp [or_comm]
      rw [marginalGain, h10, hf_pair, hf_sing0]
      norm_num
    rw [hmg, hf_sing0]
    simp only [Nat.cast_one, div_one, mul_one]
    linarith
  have hV2 : insert (1 : Fin 2) ({0} : Finset (Fin 2)) = {0, 1} := by ext x; simp [or_comm]
  have hS2_loc : IsLocalOptimum f 1 ({0, 1} : Finset (Fin 2)) {0} := by
    refine isLocalOptimum_of_forall fun x hx ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · rw [marginalGain_of_mem (Finset.mem_singleton_self 0), hf_sing0]
      have := Real.goldenRatio_pos
      linarith
    · exact hfail1
  have hinner_tr : chasingInnerTrace f 1 ({0, 1} : Finset (Fin 2))
      (chasingExtraSwaps (1 / 100)) {0} = [] :=
    chasingInnerTrace_of_localOpt _ hS2_loc
  have htr : chasingRangeTrace f 1 (1 / 100) stream 1 2 = [] := by
    rw [chasingRangeTrace_succ_of_mem f 1 (1 / 100) stream le_rfl (by simp [stream]),
      chasingRangeTrace_of_le f 1 (1 / 100) stream le_rfl, List.nil_append, hst1]
    change chasingStepTrace f 1 (1 / 100) ⟨{0}, {0}⟩ 1 = []
    rw [chasingStepTrace_of_fail f 1 (1 / 100) ⟨{0}, {0}⟩ 1 hfail1]
    dsimp only
    rw [hV2, hinner_tr]
  have hS2_eq : chasingSolAt f 1 (1 / 100) stream 2 = {0} := by
    rw [chasingSolAt_eq_state_solution, chasingStateAt_succ f 1 (1 / 100) stream (by simp [stream]),
      hst1]
    change (chasingStep f 1 (1 / 100) ⟨{0}, {0}⟩ 1).solution = {0}
    rw [chasingStep_of_fail f 1 (1 / 100) ⟨{0}, {0}⟩ 1 hfail1]
    dsimp only
    rw [hV2, chasingInnerLoop_of_localOpt _ hS2_loc]
  have hIA : chasingInserted stream 1 2 ∪ chasingVisited f 1 (1 / 100) stream 1 2 = {0, 1} := by
    rw [chasingVisited_of_trace_nil f 1 (1 / 100) stream htr, hS1_eq]
    ext x
    simp only [Finset.mem_union, mem_chasingInserted_iff, Finset.mem_insert, Finset.mem_singleton]
    fin_cases x <;> decide
  have htake1 : (stream.take 1).toFinset = ({0} : Finset (Fin 2)) := by
    ext x
    fin_cases x <;> decide
  refine ⟨f, stream, 1 / 100, by norm_num, by norm_num, hf0, hmono, hsub, ?_, ?_⟩
  · rw [htake1, hS1_eq]
    exact hS1_loc
  · rw [htr, hS2_eq, hIA, chasingRemovedGainSum_nil, add_zero, hf_sing0, hf_pair]
    norm_num

/-- Non-vacuity witness for Theorem `thm:eswapping` on a concrete nontrivial coverage instance
with budget `k = 2` and `ε = 1 / 2`. -/
theorem chasing_nonvacuity_witness :
    ∃ (f : Finset (Finset (Fin 4)) → ℝ) (stream : List (Finset (Fin 4))),
      f ∅ = 0 ∧ Monotone f ∧ IsSubmodular f ∧
      IsOnlineFeasible 2 (chasingLocalOptAlg f 2 (1 / 2)).run stream ∧
      IsConsistentOn (chasingExtraSwaps (1 / 2) + 1)
        (chasingLocalOptAlg f 2 (1 / 2)).run stream ∧
      IsApproxOn f 2 (Real.goldenRatio + 1 + 9 * (1 / 2))
        (chasingLocalOptAlg f 2 (1 / 2)).run stream := by
  let f : Finset (Finset (Fin 4)) → ℝ := weightedCoverage id (fun _ : Fin 4 ↦ (1 : ℝ))
  let stream : List (Finset (Fin 4)) := [{0, 1}, {1, 2}, {2, 3}, {0, 3}]
  have hf0 : f ∅ = 0 := weightedCoverage_empty id (fun _ ↦ (1 : ℝ))
  have hmono : Monotone f := monotone_weightedCoverage id (fun _ ↦ zero_le_one)
  have hsub : IsSubmodular f := isSubmodular_weightedCoverage id (fun _ ↦ zero_le_one)
  have hmain := chasing_consistent_and_approx (k := 2) (by omega) hf0 hmono hsub
    (ε := 1 / 2) (by norm_num) (by norm_num) stream
  exact ⟨f, stream, hf0, hmono, hsub, hmain.1, hmain.2.1, hmain.2.2⟩

end CounterexamplesAndWitness

end Papers.arxiv_2405_19977
